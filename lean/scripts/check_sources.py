"""Scan the Lean sources, recover the import graph and enumerate the authored proofs.

The file reference/Challenge.lean is an unmodified upstream statement with placeholder
proofs. It is not imported by the build and is not part of this scan. The inventories used
by the later checks are written to logs/.
"""

from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent.parent
LOG = ROOT / "logs"
MODULES = 179
BANNED = re.compile(
    r"\b(sorry|admit|axiom|native_decide|unsafe|partial|implemented_by|extern|"
    r"ofReduceBool|ofReduceNat|trustCompiler|bv_decide)\b"
)
PRIVATE = re.compile(r"^(?:private|protected|@\[[^]]*\]) *(?:private +)?(?:lemma|theorem) ([\w.']+)", re.M)
IMPORT = re.compile(r"^(?:public\s+)?import\s+([\w.]+)", re.M)
DECL = re.compile(r"^(namespace|section|end|lemma|theorem) ([\w.']+)")
EXPECTED = """
MarkedGame.aligned_bound MarkedGame.bias_ge_cost MarkedGame.bias_ge_inv_sqrt blockBias_integer
blockBias_sq_le clifford_block_bias clifford_block_upper curveNoise_bijOn fixedSlope_cone_lower
fixedSlope_five_gt fixedSlope_four_gt fixedSlope_three_gt golden_ratio_large golden_ratio_small
marked_curve_sub_golden marked_triple_code marked_triple_frequently marked_triple_scaling
memory_jump_3 min_failing_m_eq_two min_failing_m_isLeast min_failing_n_three_m_two
min_failing_nm_at_three_quarters min_failing_nm_at_three_quarters_isLeast
not_pointwiseConjectureAt_3_2_p45 not_pointwiseConjectureAt_4_2_family
not_pointwiseConjectureAt_4_3_p23_25 not_pointwiseConjectureAt_5_2_p34
not_pointwiseConjectureAt_5_4_p10_11 not_pointwiseConjectureAt_6_5_p25_27
not_purePointwiseConjectureAt_3_2_p45 not_purePointwiseConjectureAt_3_3_jump
not_purePointwiseConjectureAt_4_2_family not_purePointwiseConjectureAt_4_3_p23_25
not_purePointwiseConjectureAt_5_2_p34 not_purePointwiseConjectureAt_5_4_p10_11
not_purePointwiseConjectureAt_6_5_p25_27 one_qubit_bias_bound one_sided_filter
one_sided_filter_constant one_sided_filter_error one_sided_filter_scaling
pointwiseConjectureAt_3_2_endpoint pointwiseConjectureAt_lt_two_qubits
pointwiseConjectureAt_one_qubit pointwiseConjectureAt_rank_endpoint
pointwiseConjectureAt_zero_qubits purePointwiseConjectureAt_3_2_endpoint pure_projective_3_2_p45
pure_projective_3_3_jump pure_projective_4_2_family pure_projective_4_3_p23_25
pure_projective_5_2_p34 pure_projective_5_4_p10_11 pure_projective_6_5_p25_27 zero_qubit_bound
mixed_n3_phase_diagram mixed_n4_phase_diagram pointwiseConjectureAt_perfect
PointwiseConjectureAt.of_larger_memory not_pointwiseConjectureAt_3_of_threshold
not_pointwiseConjectureAt_4_of_threshold code_distance_bound conditional_parity_bound
conditional_parity_bound_saved three_saved_bias two_saving_code three_saving_projective
three_saving_attained three_saving_constant universal_word_error_upper worstWordError_le
worstWordError_scaling multiCopy_one_iff multiCopyPure_one_iff
MultiCopyPointwiseConjectureAt.pure not_multiCopyPointwiseConjectureAt_2_28_24
not_multiCopyPurePointwiseConjectureAt_2_103_49 not_multiCopyPointwiseConjectureAt_2_103_49
multiCopy_word_error_upper multiWordObstruction_blur worstMultiWordError_bounds
""".split()


def proofs(module, text):
    scopes = []
    for i, line in enumerate(text.splitlines(), 1):
        if not (m := DECL.match(line)):
            continue
        kind, name = m.groups()
        if kind in ("namespace", "section"):
            scopes.append((kind, name))
        elif kind == "end":
            if not scopes or scopes.pop()[1] != name:
                raise ValueError(f"Unmatched namespace at {module}:{i}")
        else:
            yield ".".join([*(n for k, n in scopes if k == "namespace"), name]), f"{module}\t{i}\t{kind}"
    if scopes:
        raise ValueError(f"Unclosed namespace in {module}")


def write_lines(filename, lines):
    (LOG / filename).write_text("".join(line + "\n" for line in lines), encoding="utf-8")


def check():
    LOG.mkdir(exist_ok=True)
    paths = sorted(ROOT.glob("*.lean"))
    for tree in ("Pure", "Wave2", "Frontier", "FrontierB"):
        paths.extend(sorted((ROOT / tree).rglob("*.lean")))
    sources = {}
    for path in paths:
        text = path.read_text(encoding="utf-8")
        for i, line in enumerate(text.splitlines(), 1):
            if match := BANNED.search(line):
                raise ValueError(f"{path}:{i}: blocked token {match[0]}")
        name = ".".join(path.relative_to(ROOT).with_suffix("").parts)
        if name in sources:
            raise ValueError(f"Duplicate module {name}")
        sources[name] = text
    driver = sources.pop("VerifyAxioms")
    sources.pop("ReplayRoot")
    finished = []
    active = set()

    def visit(name):
        if name in active:
            raise ValueError(f"Cyclic imports at {name}")
        if name in finished:
            return
        active.add(name)
        for dep in IMPORT.findall(sources[name]):
            if dep != "Mathlib":
                visit(dep)
        active.remove(name)
        finished.append(name)

    visit("FrontierB")
    if len(finished) != MODULES:
        raise ValueError(f"Expected {MODULES} modules, found {len(finished)}")
    if extra := sorted(set(sources) - set(finished)):
        raise ValueError(f"Project modules missing from FrontierB imports: {extra}")
    front = [m for m in finished if m.startswith("FrontierB.")]
    if any(line and not IMPORT.fullmatch(line) for line in sources["FrontierB"].splitlines()):
        raise ValueError("Expected an import-only root")
    if set(IMPORT.findall(sources["FrontierB"])) != {"Defs", "Pure", "Wave2", "Frontier", *front}:
        raise ValueError("Root must explicitly import all submodules and the four base roots")
    index = {}
    hidden = []
    for module in front:
        hidden.extend(f"{module}.{n}" for n in PRIVATE.findall(sources[module]))
        for name, location in proofs(module, sources[module]):
            if name in index:
                raise ValueError(f"Duplicate declaration {name}")
            index[name] = location
    required = {"C24." + n for n in EXPECTED}
    if missing := required - set(index):
        raise ValueError(f"Missing main theorems: {sorted(missing)}")
    verified = re.findall(r"^#print axioms ([\w.']+)$", driver, re.M)
    if len(set(verified)) != len(verified) or set(verified) != set(index):
        raise ValueError(f"Incomplete individual checks: {set(index) ^ set(verified)}")
    # Serial replay batches of six to eight modules in topological order.
    count = (len(front) + 7) // 8
    batches = [front[i*len(front)//count:(i+1)*len(front)//count] for i in range(count)]
    if any(not 6 <= len(b) <= 8 for b in batches) or sum(batches, []) != front:
        raise ValueError("Invalid replay schedule")
    write_lines("modules.txt", finished)
    write_lines("frontier_b_modules.txt", front)
    write_lines("batches.txt", (" ".join(b) for b in batches))
    write_lines("authored.tsv", (f"{n}\t{index[n]}" for n in sorted(index)))
    print(f"{len(paths)} Lean sources inspected, 0 blocked-token matches")
    print(f"{len(finished)} project modules, 0 missing from the aggregate")
    print(f"{len(index)} named proofs, {len(required)} main theorems present")
    print(f"{len(hidden)} private helpers, covered by the environment check only: {hidden}")
    print(f"{len(front)} FrontierB submodules, serial batches {list(map(len,batches))}, then root")


if __name__ == "__main__":
    check()
