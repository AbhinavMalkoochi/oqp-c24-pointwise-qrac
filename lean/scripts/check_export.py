"""Inspect the theorem and axiom records in the exported NDJSON file."""

from collections import Counter
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parent.parent


def check():
    requested = (ROOT / "logs" / "theorems.txt").read_text().splitlines()
    if not requested or len(set(requested)) != len(requested):
        raise ValueError("Missing or duplicated roots")
    requested_names = set(requested)
    names = {0: ""}
    hits = Counter()
    assumptions = set()
    theorem_count = 0
    with (ROOT / "frontier_b_export.ndjson").open("rb") as stream:
        meta = json.loads(next(stream))["meta"]
        if meta["lean"]["version"] != "4.37.1":
            raise ValueError(meta)
        for line in stream:
            if line.startswith(b'{"in":'):
                record = json.loads(line)
                part = record.get("str") or record["num"]
                prefix = names[part["pre"]]
                suffix = str(part["str"] if "str" in part else part["i"])
                names[record["in"]] = (prefix + "." if prefix else "") + suffix
            elif line.startswith(b'{"thm":'):
                thm = json.loads(line)["thm"]
                name = names[thm["name"]]
                if "value" not in thm or "type" not in thm:
                    raise ValueError(f"Incomplete theorem {name}")
                theorem_count += 1
                if name in requested_names:
                    hits[name] += 1
            elif line.startswith(b'{"axiom":'):
                assumptions.add(names[json.loads(line)["axiom"]["name"]])
    if hits != Counter(requested):
        raise ValueError(f"Missing {Counter(requested) - hits}, surplus {hits - Counter(requested)}")
    if assumptions != {"Classical.choice", "propext", "Quot.sound"}:
        raise ValueError(f"Unexpected assumptions {assumptions}")
    print(f"Lean {meta['lean']['version']}, export format {meta['format']['version']}")
    print(f"Theorem records with proof bodies {theorem_count}")
    print(f"Each of the {len(hits)} requested roots occurs exactly once as a theorem")
    print(f"Assumptions {sorted(assumptions)}")


if __name__ == "__main__":
    check()
