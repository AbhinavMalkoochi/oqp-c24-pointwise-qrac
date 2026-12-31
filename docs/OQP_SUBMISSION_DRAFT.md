<!-- Draft text for an issue in jpbruneton/open_quantum_problems.
Suggested title: [C24]: Pointwise decoding of quantum random access codes at p > 3/4, for pure states, for smaller memories and for several copies
Replace the commit placeholder before posting. -->

### Catalogue entry

[C24](https://openquantumproblems.com/p/C24)

### Type of contribution

Partial progress

### Result

This contribution addresses the questions that the entry lists as open after the negative answer to Conjecture 1 of H.-H. Lin and R. de Wolf ([arXiv:2506.01903v1](https://arxiv.org/abs/2506.01903v1)). The conjecture was refuted by R. B. Rødgaard (issue #175, 15 December 2026), and that refutation was formalized by B. Kuprel (issue #219, 25 December 2026). Neither the first refutation nor its first formalization is claimed here.

Write `b = 2p − 1` and `ε = 1 − p`. The conjectured bound on every bit error is `2p(1−p)`. All lower bounds below hold against every joint POVM. "Projective" refers only to the separate two-outcome tests.

**Success probability above 3/4, pure states and smaller memories.** For every `1/2 < p < 1`, every `δ > 0` and every `c`, there is a pure `(n, m, p)` code with projective tests and `m + c ≤ n` for which every word measurement errs with probability at least `1/2 − δ` at some bit of some word. So no bound below `1/2` that depends only on `p` is valid.

**Least parameters.** For `1/2 ≤ p ≤ 1` the conjectured bound holds whenever `n < 3` or `m < 2`, and it fails for a pure `(3, 2, 4/5)` code. At `p = 3/4` it holds whenever `n < 5` or `m < 2`, and it fails for a pure `(5, 2)` code.

**Small lengths.** For two bits the optimal guaranteed bias is `max(b/√2, (1 + 1/√2)b − 1/√2)`. The upper branch is attained for `m ≥ 3`. For mixed codes and `1/2 ≤ p < 1`, the bound holds at `n = 3`, `m ≥ 4` if and only if `b ≤ 1/√3`, and at `n = 4`, `m ≥ 5` if and only if `b ≤ 1/2`. At `p = 1` it always holds.

**Best guaranteed error.** For all `m` some word measurement has error at most `(n + 2√(n−1))ε` when `n ≥ 2`, and bias at least `(1 − 4√ε − 2ε)/(1 + 2√(nε))`. The slope of the optimal error at `ε → 0` for fixed `n ≥ 2` lies between `((n−1)² + 1)/(2(n−1))` and `n + 2√(n−1)`. The exact general value remains open.

**Pure and mixed encodings.** They differ already for two bits. For `0 < ε ≤ 10⁻¹²` and `m ≥ 2`, the optimal mixed two-qubit error exceeds the optimal pure `m`-qubit error by at least `ε/24` (`pure(m) + ε/24 ≤ mixed(2)`).

**Several copies.** At `p = 3/4` two copies do not suffice for some mixed `(28, 24)` code and for some pure `(103, 49)` code, against all measurements on the joint space.

All statements above are proved in Lean. The repository also contains exact rational certificates for further results, among them two-copy violations for mixed `(26, 23)` and pure `(101, 48)` codes and mixed violations for 3 to 10 copies at `p = 3/4`. Their reduction to finite checks is a written argument and is not formalized. Additional analytic results are listed separately in `docs/RESULTS.md` with their scope and without full proofs. They are not part of the claim to be verified here.

**Remaining open.** The exact optimal pointwise error for general `(n, m, p)`, the limiting error curve at fixed `n(1−p)`, some intervals of `p` for three bits in two or three qubits, and the critical number of copies when `n(1−p)` is bounded.

### Fixed link to the source

https://github.com/AbhinavMalkoochi/oqp-c24-pointwise-qrac/tree/v1.0.0

Commit: <PINNED_COMMIT_SHA>

### Lean formalization

Lean 4.37.1 with Mathlib v4.37.1. The definitions `IsPOVM`, `IsQRAC`, `bitError`, `bias` and `PointwiseConjectureAt` are byte-identical to those in `Kuprel/oqm-c24` at commit `d1830acbfd03`. The Clifford tools in `lean/Pure/Kuprel.lean` are adapted from the same project under Apache 2.0.

| Statement | Theorem | File |
| --- | --- | --- |
| Collapse for all `1/2 < p < 1`, pure codes, any fixed saving | `C24.pure_projective_coin_flip_collapse_all_p` | `lean/Wave2/Collapse.lean` |
| Least length 3 and least memory 2 | `C24.min_failing_n_three_m_two` | `lean/FrontierB/Minimal.lean` |
| Least length 5 and least memory 2 at `p = 3/4` | `C24.min_failing_nm_at_three_quarters` | `lean/FrontierB/Minimal.lean` |
| Two-bit guarantee and its optimality | `C24.exact_n2_universal`, `C24.exact_n2_tightness` | `lean/Wave2/TwoMain.lean`, `lean/Wave2/TwoTight.lean` |
| Mixed codes on three and four bits | `C24.mixed_n3_phase_diagram`, `C24.mixed_n4_phase_diagram` | `lean/FrontierB/PhaseDiagram.lean` |
| Linear upper bound on the error | `C24.direct_bit_error_upper_bound` | `lean/Frontier/DirectBit.lean` |
| Lower bound on the bias | `C24.one_sided_filter` | `lean/FrontierB/OneSided.lean` |
| Slope at fixed length | `C24.fixed_n_slope_limit`, `C24.fixed_n_slope_sandwich` | `lean/Frontier/LimitingSlope.lean` |
| Pure against mixed codes on two bits | `C24.n2_value_separation` | `lean/Frontier/TwoValues.lean` |
| Two copies, mixed code | `C24.not_multiCopyPointwiseConjectureAt_2_28_24` | `lean/FrontierB/CopyMixed28.lean` |
| Two copies, pure code | `C24.not_multiCopyPurePointwiseConjectureAt_2_103_49` | `lean/FrontierB/CopyPure103.lean` |

The first theorem reads as follows, where `W n` is `Fin n → Bool` and `Op D` is the type of complex matrices indexed by `D`.

```lean
theorem pure_projective_coin_flip_collapse_all_p (p : ℝ) (_hp : 1/2 < p) (hp' : p < 1)
    (ε : ℝ) (he : 0 < ε) (c : ℕ) :
    ∃ n m : ℕ, m+c ≤ n ∧
      ∃ ρ : W n → Op (W m), IsProjectivePureQRAC n m p ρ ∧
        ∀ Q, IsPOVM Q → ∃ x i, (1/2:ℝ)-ε ≤ bitError Q ρ x i
```

### Verification and reproducibility

`./verify.sh --lean-only` builds the library with warnings treated as errors, compares the definitions with the reference file, audits the axioms of every project declaration, replays the `FrontierB` modules with `leanchecker`, and, if `leanexport` and `con-ron` are available, checks an export of the `FrontierB` theorems with that independent kernel. `./verify.sh --python-only` runs the exact certificates with the Python standard library in less than 30 seconds.

Recorded results: 179 modules, 3,419 distinct theorem constants, a dependency closure of 76,122 constants, and no axioms other than `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry`, `native_decide`, `unsafe` or `partial` in the project sources. `con-ron --verified` accepted 64,302 declarations.

### AI-use statement

AI systems drafted the mathematical arguments, the Lean formalizations, the certificates and the documentation, under the direction of Abhinav Malkoochi. Models from separate model families checked the Lean proofs and the mathematics independently of the sessions that produced them. All Lean theorems are checked by the Lean 4.37.1 kernel, replayed by `leanchecker` and verified by `con-ron`. The exact certificates replay in pure Python 3 with the standard library. No human peer review has yet taken place.
