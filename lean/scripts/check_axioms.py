"""Cross-check the compiled environment, the source inventory and the assumptions of each proof."""

from collections import Counter
from pathlib import Path
import re

LOG = Path(__file__).resolve().parent.parent / "logs"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def lines(name):
    return (LOG / name).read_text(encoding="utf-8").splitlines()


def registry(filename, authored=None):
    result = {}
    first = {}
    for line in lines(filename):
        n, m, *data = line.split("\t")
        if n in result:
            if (authored is None or n in authored or not n.endswith(".congr_simp")
                    or result[n] == m or first[n] != data):
                raise ValueError(f"Conflicting duplicate in {filename}: {n}")
            # Lean checks the duplicate theorem types and proof bodies before this step.
            print(f"Shared generated helper {n} in {result[n]} and {m}")
            continue
        first[n] = data
        result[n] = m
    return result


def check():
    imported = Counter(lines("imported_modules.txt"))
    if not imported or imported != Counter(lines("modules.txt")):
        raise ValueError("Compiled module list differs from source traversal")
    authored = registry("authored.tsv")
    compiled = registry("compiled.tsv", authored)
    missing = set(authored.items()) - set(compiled.items())
    if not authored or missing:
        raise ValueError(f"Missing or moved compiled proofs {missing}")
    seen = {}
    assumptions = Counter()
    log = lines("VerifyAxioms.log")
    for line in log:
        if m := re.fullmatch(r"'(.+)' depends on axioms: \[([^]]*)\]", line):
            name, vals = m.groups()
            deps = frozenset(vals.split(", ")) if vals else frozenset()
        elif m := re.fullmatch(r"'(.+)' does not depend on any axioms", line):
            name, deps = m[1], frozenset()
        else:
            continue
        if name in seen or not deps <= ALLOWED:
            raise ValueError(f"Unexpected or duplicated result {name} {deps}")
        seen[name] = deps
        assumptions[tuple(sorted(deps))] += 1
    if set(seen) != set(authored):
        raise ValueError(f"Individual checks disagree with source: {set(seen) ^ set(authored)}")
    for line in lines("compiled.tsv"):
        name, _, vals = line.split("\t")
        deps = frozenset(vals.split(",")) if vals else frozenset()
        if not deps <= ALLOWED or (name in seen and deps != seen[name]):
            raise ValueError(f"Environment assumptions disagree for {name}: {deps}")
    if not any(l.startswith("Dependency closure ") for l in log):
        raise ValueError("Dependency graph traversal did not finish")
    (LOG / "theorems.txt").write_text("".join(n + "\n" for n in sorted(compiled)))
    print(f"Imported exactly {len(imported)} project modules")
    print(f"Confirmed all {len(authored)} authored proofs in their original modules")
    for deps, count in sorted(assumptions.items()):
        print(f"  {count} individual proofs with assumptions {list(deps)}")
    print(f"Exporting all {len(compiled)} public theorems from the compiled FrontierB modules")
    print(f"  {len(compiled)-len(authored)} additional generated theorems")
    for n in sorted(set(compiled) - set(authored)):
        print(f"  {compiled[n]}  {n}")


if __name__ == "__main__":
    check()
