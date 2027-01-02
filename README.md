# Pointwise decoding of quantum random access codes (OQP C24)

This repository contains Lean 4 proofs, exact-arithmetic certificates and a mathematical summary concerning Conjecture 1 of Lin and de Wolf, [arXiv:2506.01903v1](https://arxiv.org/abs/2506.01903v1), listed as problem [C24](https://openquantumproblems.com/p/C24) of the Open Quantum Problems catalogue.

The conjecture itself was already resolved in the negative by R. B. Rødgaard on 15 December 2026, and that result was verified in Lean by B. Kuprel on 25 December 2026. The work here addresses the follow-up questions that the catalogue entry leaves open: success probabilities `p > 3/4`, pure-state encodings, codes saving more than one qubit, the optimal worst-case pointwise error, the comparison of pure and mixed encodings, and coherent decoding from several copies.

No human expert has reviewed this work. See the [AI-use statement](#ai-use-statement).

## The problem

An `(n, m, p)` quantum random access code assigns to every word `x ∈ {0,1}ⁿ` a density operator `ρ_x` on `m` qubits, such that for each position `i` some two-outcome measurement recovers `x_i` with probability at least `p` on every word.

**Conjecture 1 (Lin and de Wolf).** For every `(n, m, p)` quantum random access code there is one POVM `(Q_y)`, `y ∈ {0,1}ⁿ`, such that for every word `x` and every position `i`

$$\sum_{y:y_i\ne x_i}\mathrm{Tr}(Q_y\rho_x)\le 2p(1-p).$$

| Symbol | Meaning |
| --- | --- |
| `b = 2p − 1`, `ε = 1 − p` | Separate bias and separate error of the code |
| `bitError Q ρ x i` | The left side above, the probability that the word measurement `Q` errs at position `i` of `x` |
| `bias Q ρ x i` | `1 − 2 · bitError Q ρ x i` |
| Target | `bitError ≤ 2p(1−p)`, equivalently `bias ≥ b²` |
| `E*(n,m,p)` | Supremum over codes of the least worst-case `bitError`. A subscript `pure` restricts to rank-one encodings |
| `λ = nε` | Scaling parameter as `n → ∞` |

Every lower bound on an error below holds against **all** joint POVMs on the full space of the received state. The word *projective* refers only to the `n` separate two-outcome tests of a code. In the multi-copy statements the POVM acts coherently on all copies.

## Prior work and attribution

* **H.-H. Lin and R. de Wolf**, [arXiv:2506.01903v1](https://arxiv.org/abs/2506.01903v1), posed the problem (Conjecture 1) and proved the averaged bound: one measurement has expected Hamming distance at most `2np(1−p)` on every word (Theorem 3). This already gives the linear upper bound `2np(1−p)` on the pointwise error.
* **R. B. Rødgaard**, [`FSD-roedgaard/fsd-research`](https://github.com/FSD-roedgaard/fsd-research/tree/eae163b3d3db) (commit `eae163b3d3db`), manuscripts dated 15 December 2026 and OQP [Issue #175](https://github.com/jpbruneton/open_quantum_problems/issues/175) (opened 21 December 2026), gave the first refutation, with mixed states at `p ≤ 3/4` and `m = n − 1`, and determined the guaranteed bias region for small separate biases. The same collection contains the word-recovery preprints `separating-questions`, `quantum-word-recovery`, `three-bit-recovery`, `approximate-joint-decoding` and `quantum-recovery-variance`. With minimax, `separating-questions` bounds the worst word error by `(1 + √(1 − 1/n)) n(1−p)`. It also treats the signed-cube codes used below for one saved qubit.
* **B. Kuprel**, [`Kuprel/oqm-c24`](https://github.com/Kuprel/oqm-c24/tree/d1830acbfd03) (commit `d1830acbfd03`), OQP [Issue #219](https://github.com/jpbruneton/open_quantum_problems/issues/219), 25 December 2026, formalized Rødgaard's Theorems 2.1 and 3.1 in Lean 4.37.1. The problem definitions in [`lean/Defs.lean`](lean/Defs.lean) and the Clifford tools in [`lean/Pure/Kuprel.lean`](lean/Pure/Kuprel.lean) come from that project under Apache 2.0.
* **Optimal compressed codes.** S. Tan and S. A. Jafar ([arXiv:2607.10414v3](https://arxiv.org/abs/2607.10414v3)), T. Suzuki ([arXiv:2601.19190v1](https://arxiv.org/abs/2601.19190v1), [arXiv:2612.05055v2](https://arxiv.org/abs/2612.05055v2)), and I. B. Essayag and A. L. Zabokritskiy ([arXiv:2612.01489v1](https://arxiv.org/abs/2612.01489v1)) study optimal `(n, n−1)` and `(n, n−2)` codes, their rigidity and related distance bounds.
* **Joint measurement of two observables.** P. Busch and T. Heinosaari ([arXiv:0706.1415](https://arxiv.org/abs/0706.1415)), S. Yu, N. Liu, L. Li and C. H. Oh ([arXiv:0805.1538](https://arxiv.org/abs/0805.1538)), S. Yu and C. H. Oh ([arXiv:1402.3785](https://arxiv.org/abs/1402.3785)), and J. Cai and S. Yu ([arXiv:2612.17628](https://arxiv.org/abs/2612.17628), [arXiv:2612.37810](https://arxiv.org/abs/2612.37810)) give the background for the two-bit case.

## Status of the open questions

| Question | Answer obtained here | Verification |
| --- | --- | --- |
| Failure for `p > 3/4` | For every `1/2 < p < 1` and every `δ > 0` some code forces error at least `1/2 − δ` | Lean |
| Pure encodings | The same collapse holds for pure codes with projective tests. The smallest failing length is 3 and the smallest failing memory is 2 qubits, attained together by a pure code at `p = 4/5` | Lean |
| Saving more than one qubit | The collapse holds with `m + c ≤ n` for every fixed `c`. At `p = 3/4` a pure `(5, 2)` code fails | Lean |
| Optimal pointwise error | Exact for `n = 2` (`m ≥ 3` on the upper branch), sharp thresholds for mixed `n = 3, 4`, and matching orders with explicit constants in general. The exact general value is open | Lean, certificates, analytic proofs |
| Pure against mixed | Strictly different already for `n = 2` near `p = 1` | Lean, analytic proofs |
| Several copies | Two copies do not suffice at `p = 3/4` for a mixed `(28, 24)` or a pure `(103, 49)` code. Certificates cover 2 to 10 copies | Lean, certificates |

## Table 1. Machine-checked Lean 4.37.1 theorems

All names are in the namespace `C24`. *Forces error `e`* means that for every POVM on the encoding space some word and position have `bitError ≥ e`. The files [`lean/THEOREMS.md`](lean/THEOREMS.md) and [`lean/THEOREMS_B.md`](lean/THEOREMS_B.md) index the remaining lemmas.

### Collapse and least parameters

| Theorem | File | Statement and scope |
| --- | --- | --- |
| `C24.pure_projective_coin_flip_collapse_all_p` | [`lean/Wave2/Collapse.lean`](lean/Wave2/Collapse.lean) | For all `1/2 < p < 1`, `δ > 0` and `c ∈ ℕ` there exist `n, m` with `m + c ≤ n` and a pure code with projective tests that forces error `1/2 − δ` |
| `C24.no_pure_error_function_below_half` | [`lean/Wave2/Collapse.lean`](lean/Wave2/Collapse.lean) | For such `p` and `c`, no number below `1/2` depending only on `p` bounds the pointwise error of all pure codes with `m + c ≤ n` |
| `C24.min_failing_n_three_m_two` | [`lean/FrontierB/Minimal.lean`](lean/FrontierB/Minimal.lean) | For `1/2 ≤ p ≤ 1` the conjectured bound holds whenever `n < 3` or `m < 2`. It fails for a pure code at `(3, 2, 4/5)` |
| `C24.pure_projective_3_2_p45` | [`lean/FrontierB/Trine.lean`](lean/FrontierB/Trine.lean) | A pure projective `(3, 2, 4/5)` code forces error `(1 − 3/(√5(1 + 2√2)))/2 > 8/25` |
| `C24.min_failing_nm_at_three_quarters` | [`lean/FrontierB/Minimal.lean`](lean/FrontierB/Minimal.lean) | At `p = 3/4` the bound holds whenever `n < 5` or `m < 2`. It fails for a pure code at `(5, 2)` |
| `C24.pure_projective_5_2_p34` | [`lean/FrontierB/FiveProjective.lean`](lean/FrontierB/FiveProjective.lean) | A pure projective `(5, 2, 3/4)` code forces error `(1 − √(3/52))/2 > 3/8` |

### Further finite codes

| Theorem | File | Statement and scope |
| --- | --- | --- |
| `C24.pure_projective_4_2_family` | [`lean/FrontierB/FourTwo.lean`](lean/FrontierB/FourTwo.lean) | Pure projective `(4, 2)` codes violate the bound for every `1/2 < b ≤ 1/√3` |
| `C24.pure_projective_4_3_p23_25`, `C24.pure_projective_5_4_p10_11`, `C24.pure_projective_6_5_p25_27` | [`lean/FrontierB/Compressed.lean`](lean/FrontierB/Compressed.lean) | Pure projective codes with `m = n − 1` force errors `200/1329`, `1655/10000` and `1496/10000`, each above `2p(1−p)` |
| `C24.pure_projective_3_3`, `C24.pure_projective_4_4` | [`lean/Frontier/ShortCodes.lean`](lean/Frontier/ShortCodes.lean) | Pure projective codes at `p = 49/53` and `p = 81/85` force errors `307/2000` and `213/2000`, above `2(1−p)` |
| `C24.pure_projective_7_6` | [`lean/Wave2/Witness7.lean`](lean/Wave2/Witness7.lean) | At `p = 250/261`, forces error `1/12 > 2p(1−p)` |
| `C24.pure_projective_9_6_p34` | [`lean/Frontier/Nine.lean`](lean/Frontier/Nine.lean) | At `p = 3/4`, forces error `1/2 − 1/(4√5) > 3/8` |
| `C24.pure_projective_16_9`, `C24.pure_projective_76_62` | [`lean/Wave2/Witness16.lean`](lean/Wave2/Witness16.lean), [`lean/Wave2/Witness76.lean`](lean/Wave2/Witness76.lean) | At `p = 3/4` and `p = 19/25`, force errors `377/1000` and `369/1000` |
| `C24.memory_jump_3` | [`lean/FrontierB/MemoryJump.lean`](lean/FrontierB/MemoryJump.lean) | At `b = √(2/3)` the bound holds for `(3, 2)` and fails for `(3, 3)`, for pure and for mixed encodings |

### Two, three and four bits

| Theorem | File | Statement and scope |
| --- | --- | --- |
| `C24.exact_n2_universal` | [`lean/Wave2/TwoMain.lean`](lean/Wave2/TwoMain.lean) | For `n = 2`, every `m` and `1/2 ≤ p ≤ 1`, some POVM has bias at least `max(b/√2, (1 + 1/√2)b − 1/√2)` everywhere |
| `C24.exact_n2_tightness` | [`lean/Wave2/TwoTight.lean`](lean/Wave2/TwoTight.lean) | This curve is attained for `m ≥ 1` on `0 ≤ b ≤ 1/√2`, and for **`m ≥ 3`** on `1/√2 ≤ b ≤ 1` |
| `C24.n2_two_qubit_mixed_bounds` | [`lean/Frontier/TwoCurves.lean`](lean/Frontier/TwoCurves.lean) | For `(2, 2)` and `1/√2 < b < 1`, two explicit curves are **upper bounds** on the guaranteed bias. The theorem does not identify the exact optimum |
| `C24.n2_explicit_strict_separation` | [`lean/Frontier/Remainder.lean`](lean/Frontier/Remainder.lean) | For `0 < ε ≤ 10⁻¹²`, every pure two-bit code in any memory has a projective word measurement with error at most `(5/4 + 1/48)ε`, while a mixed two-qubit code forces error `(4/3 − 1/48)ε` |
| `C24.n2_value_separation` | [`lean/Frontier/TwoValues.lean`](lean/Frontier/TwoValues.lean) | For `0 < ε ≤ 10⁻¹²` and `m ≥ 2`, the optimal two-bit errors satisfy `pure(m) + ε/24 ≤ mixed(2)` |
| `C24.mixed_n3_phase_diagram` | [`lean/FrontierB/PhaseDiagram.lean`](lean/FrontierB/PhaseDiagram.lean) | For `m ≥ 4` and `1/2 ≤ p < 1`, the bound holds at `n = 3` if and only if `2p − 1 ≤ 1/√3` |
| `C24.mixed_n4_phase_diagram` | [`lean/FrontierB/PhaseDiagram.lean`](lean/FrontierB/PhaseDiagram.lean) | For `m ≥ 5` and `1/2 ≤ p < 1`, the bound holds at `n = 4` if and only if `2p − 1 ≤ 1/2` |
| `C24.pointwiseConjectureAt_perfect` | [`lean/FrontierB/PhaseDiagram.lean`](lean/FrontierB/PhaseDiagram.lean) | The bound holds at `p = 1` for all `n, m`. This is why the two equivalences need `p < 1` |

### General upper bounds and limiting constants

| Theorem | File | Statement and scope |
| --- | --- | --- |
| `C24.universal_hamming_povm` | [`lean/Wave2/Hamming.lean`](lean/Wave2/Hamming.lean) | Lin and de Wolf's Theorem 3: expected Hamming distance at most `2np(1−p)` for `p ≥ 1/2` |
| `C24.universal_sqrt_bias` | [`lean/Frontier/Threshold.lean`](lean/Frontier/Threshold.lean) | For `n ≥ 1` some POVM has bias at least `b/√n` everywhere, so the conjectured bound holds for `0 ≤ b ≤ 1/√n` |
| `C24.direct_bit_error_upper_bound` | [`lean/Frontier/DirectBit.lean`](lean/Frontier/DirectBit.lean) | For `n ≥ 2`, all `m` and `1/2 ≤ p ≤ 1`, error at most `(n + 2√(n−1))(1−p)` |
| `C24.one_sided_filter` | [`lean/FrontierB/OneSided.lean`](lean/FrontierB/OneSided.lean) | For all `n, m` and `1/2 ≤ p ≤ 1`, bias at least `(1 − 4√ε − 2ε)/(1 + 2√(nε))` |
| `C24.one_sided_filter_scaling` | [`lean/FrontierB/OneSided.lean`](lean/FrontierB/OneSided.lean) | The lower limiting bias at `λ ≥ 0`, over unrestricted memory, is at least `1/(1 + 2√λ)` |
| `C24.fixed_n_slope_sandwich` | [`lean/Frontier/LimitingSlope.lean`](lean/Frontier/LimitingSlope.lean) | For `n ≥ 2`, `S_n = lim_{ε→0⁺} sup_m E*(n,m,1−ε)/ε` satisfies `((n−1)² + 1)/(2(n−1)) ≤ S_n ≤ n + 2√(n−1)`. Existence of the limit is `C24.fixed_n_slope_limit` |
| `C24.fixedSlope_three_gt`, `C24.fixedSlope_four_gt`, `C24.fixedSlope_five_gt` | [`lean/FrontierB/ConeSlope.lean`](lean/FrontierB/ConeSlope.lean) | `S_3 > 2.1066`, `S_4 > 2.4927`, `S_5 > 2.8867` |
| `C24.marked_triple_code`, `C24.marked_triple_scaling` | [`lean/FrontierB/Triples.lean`](lean/FrontierB/Triples.lean) | For `n = 2^a − 1`, `a ≥ 1` and `2nε ≤ 1`, a mixed code forces error `(n−1)ε/3`. Along these lengths the worst error at `ε = λ/n` is at least `(1 − 1/n)λ/3` for `0 ≤ λ ≤ 1/2` |
| `C24.marked_curve_sub_golden` | [`lean/FrontierB/GoldenRatio.lean`](lean/FrontierB/GoldenRatio.lean) | Compares two **explicit analytic curves**, with ratio below `1.618`. The interpretation as a bound on the limiting minimax bias also needs the random-design and polar limit theorems, which are not formalized |

### Compressed memory, word error and copies

| Theorem | File | Statement and scope |
| --- | --- | --- |
| `C24.conditional_parity_bound_saved` | [`lean/FrontierB/WordPGM.lean`](lean/FrontierB/WordPGM.lean) | For `n ≥ 1`, `m + c = n` and `p ≥ 1/2`, every code satisfies `4(1 − 2^{1−c}) ≤ n(1 − b²)` |
| `C24.three_saving_constant`, `C24.three_saving_attained` | [`lean/FrontierB/ThreeSaved.lean`](lean/FrontierB/ThreeSaved.lean) | The least value of `n(1 − b²)` over all codes with `n ≥ 3` and `m = n − 3` is 3. A pure code attains it at every positive multiple of 3 |
| `C24.universal_word_error_upper` | [`lean/FrontierB/WholeWord.lean`](lean/FrontierB/WholeWord.lean) | For all `n, m` and `p ≥ 1/2`, with `s = np(1−p)`, the word error is at most `min(2s, 1/4 + s, (1+s)/2, 1)` on every word |
| `C24.worstWordError_scaling` | [`lean/FrontierB/WordLimit.lean`](lean/FrontierB/WordLimit.lean) | If eventually `m ≥ n`, the worst word error at `p = 1 − λ/n`, `λ > 0`, converges to `min(2λ, 1/4 + λ, (1+λ)/2, 1)` |
| `C24.not_multiCopyPointwiseConjectureAt_2_28_24` | [`lean/FrontierB/CopyMixed28.lean`](lean/FrontierB/CopyMixed28.lean) | A mixed `(28, 24, 3/4)` code violates the bound for **every** POVM on two copies, a space of dimension `2^48` |
| `C24.not_multiCopyPurePointwiseConjectureAt_2_103_49` | [`lean/FrontierB/CopyPure103.lean`](lean/FrontierB/CopyPure103.lean) | A pure `(103, 49, 3/4)` code violates the bound for **every** POVM on two copies, a space of dimension `2^98` |
| `C24.worstMultiWordError_bounds` | [`lean/FrontierB/WordCopyBounds.lean`](lean/FrontierB/WordCopyBounds.lean) | For `k` copies, `n ≤ m` and `1/2 ≤ p ≤ 1`, two-sided bounds on the worst word error from binary error and collision probabilities |

## Table 2. Exact-arithmetic and analytic results outside Lean

These statements are **not** formalized in Lean. Rows marked *certificate* have their finite numerical content checked in exact arithmetic by [`certificates/verify_certificates.py`](certificates/verify_certificates.py), which uses only the Python standard library. The argument that connects each check to the stated bound is given in [`docs/RESULTS.md`](docs/RESULTS.md) and [`certificates/README.md`](certificates/README.md). Rows marked *analytic* rest on longer written proofs that have been checked internally. This repository states these results with their scope but does not include the full proofs, so they should be read as announced results.

| Result | Status | Scope and caveats |
| --- | --- | --- |
| `S_3 ≤ 2.219733291`, `S_4 ≤ 3.162573823`, `S_5 ≤ 4.299978673` | Certificate `sos` | Sums of squares in a free product algebra. Applies to all finite memories |
| Limiting bias ratio `t₊(λ)/t₋(λ) ≤ 1.61499` for all `λ > 0` | Certificate `ratio` for the comparison of curves, analytic for the curves | Compares limiting **biases** in unrestricted memory as `n → ∞`. It is not a statement about errors, finite `n` or `m = n` |
| Pure `(5, 2, 3/4)` code with error at least `0.38654260` | Certificate `pure52` | Gaussian-integer data. A different code from the one in Table 1 |
| Mixed `(3, 2, 809/1000)` violation, and a violation for `0.61445 ≤ b ≤ 0.61999` | Certificate `mixed32` | Rational data |
| Two-bit, two-qubit mixed code strictly below the first analytic branch at `b = 22/25` | Certificate `crossover` | The margin exceeds `13/10¹¹`. The global optimum above `b = √3/2` is open |
| At `(58, 3, 11/21)` a mixed code exists and no pure code exists | Certificate `feasibility` | The pure class is empty for every `p > 1/2`. This is a feasibility statement, not a gap between two minimax values |
| Two-copy violations at `p = 3/4`: mixed `(26, 23)` error above `0.37514058`, pure `(101, 48)` error above `0.37500250` | Certificate `twocopy` | The bias margin for `(101, 48)` is about `5.0·10⁻⁶`, so the rational certificate should be cited |
| Mixed violations at `p = 3/4` for each `k = 3, …, 10` copies, including `(112, 199)` at `k = 3` with error above `0.37519905` and `(303, 538)` at `k = 4` with error above `0.37502957` | Certificate `noisy` | The bias margin at `k = 10` is about `7.7·10⁻⁷` |
| Pure codes with `m = n − 3`, `b² = 1 − 3/n` and worst error exactly `3/(2n)` at `n = 6, 9` | Certificate `tensor` | Exact matrices over `ℚ(√2)` and `ℚ(√3)`. Attainment of the parameters for all multiples of 3 is in Lean |
| Three-copy codes with 287 bits (mixed) and 1210 bits (pure) | Analytic | **Existence by averaging only**. No explicit code is written down |
| Exact mixed and pure high-accuracy coefficients, and strict separation for `2 ≤ n ≤ 10` with equality at `n = 1` and `n ≥ 11` | Analytic, partly computer-assisted | Only `m = n`, and only for sufficiently small unquantified `ε` |
| Exact pure two-bit minimax value | Analytic, computer-assisted | Only against priors supported on **at most three words**. The four-word optimum is open |
| Fixed-saving laws for `c = 1, 2, 3`, the bracket `3.53 < K_4 ≤ 4`, and `8 − K_c = Θ(2^{−c})` | Analytic | The uniform error law is for sufficiently large `n` without an explicit threshold. The `Δ^{3/4}` law is for each **fixed** `n = 3l`, `l ≥ 4`, with constants depending on `n` |
| Least memory at fixed `p`: `n(1−H₂(p)) + log₂ n − O_p(√log n) ≤ m_min ≤ n(1−H₂(p)) + (3/2)log₂ n + C_p` | Analytic | At exactly `m_min`, the law `1/2 − Θ_p(n^{−1/2})` for the error is proved outside an exceptional set of `p` of Hausdorff dimension zero |
| Word-error limit for a fixed number of saved qubits | Analytic | Fixed savings beyond the feasibility threshold. Growing savings are not covered. The case `m ≥ n` is in Lean |
| Four copies suffice at `nε → λ`, with error `O(ε^{4/3})`, and `Θ(log n)` copies at fixed `p` | Analytic | Asymptotic in `n`, with unquantified thresholds |

## Open questions and limitations

1. **Limiting curves.** The exact limit of the worst bit error at `ε = λ/n`, and existence of that limit, are open. The limiting error slope at small `λ` is only known to lie in `[1/2, 1)`, and the constant `√λ · t` for the bias at large `λ` in `(1/2, 1/√2]`. The exact slopes satisfy `S_3 ∈ (2.1066, 2.2198)`, `S_4 ∈ (2.4927, 3.1626)` and `S_5 ∈ (2.8867, 4.3000)`.
2. **Four saved qubits.** For unrestricted tests `K_4 ∈ (3.53, 4]`. The value 4 is proved only for reflections whose pairs all commute or anticommute.
3. **Small lengths.** The interval `0.67255 < b < √(2/3)` for `(3, 2)`, mixed `(3, 3)` codes between `b ≈ 0.92069` and the high-accuracy region, the global two-qubit mixed optimum for two bits above `b = √3/2`, and the four-word pure two-bit optimum remain open.
4. **Copies.** The critical values of `λ` for two and three copies are unknown. The available cutoffs are sufficient conditions only. It is open whether three copies suffice when `nε → λ`. Explicit 287-bit mixed and 1210-bit pure three-copy codes have not been written down.
5. **Effective constants.** Several asymptotic statements have thresholds or constants that are not computed. They are listed in [`docs/RESULTS.md`](docs/RESULTS.md#9-open-questions-and-limitations).
6. **External theorems.** The analytic results use theorems of Royen, Lieb, Meckes and Meckes, Nayak, Gordon, Azuma, Chernoff, Sion, Tropp and Weil, chi-square tail bounds, and an argument of Kathuria ([arXiv:2609.18914](https://arxiv.org/abs/2609.18914)) as given.

## Reproducing the checks

The Lean part needs [Elan](https://github.com/leanprover/elan), which installs the pinned toolchain `leanprover/lean4:v4.37.1`. Lake resolves Mathlib `v4.37.1` and the build script fetches its prebuilt files. Python 3.10 or newer is sufficient for the scripts, without further packages.

```bash
./verify.sh                # certificates, then the Lean build and kernel checks
./verify.sh --python-only  # exact-arithmetic certificates, under 30 seconds
./verify.sh --lean-only    # Lean only
```

On an Apple silicon laptop the `FrontierB` library, the longest part of the Lean build, takes about 18 minutes with four threads, and the serial kernel replay about 25 minutes. If `leanexport` and `con-ron` are present in the toolchain directory or on `PATH`, `verify.sh` also exports the `FrontierB` theorems and checks them with `con-ron`, an independent kernel. The export is about 540 MB and is deleted afterwards unless `--keep-export` is given.

Recorded results for the sources in this repository:

| Check | Result |
| --- | --- |
| Lean modules | 179, all imported by [`lean/FrontierB.lean`](lean/FrontierB.lean) |
| Project declarations | 4,521 distinct constants, of which 3,419 are distinct theorem constants (3,424 module-level entries) |
| Transitive closure | 76,122 constants |
| Axioms | Only `propext`, `Classical.choice` and `Quot.sound` |
| `sorry`, `native_decide`, `unsafe`, `partial` | 0 occurrences in the 181 project files |
| `leanchecker` | All 45 `FrontierB` submodules and the root replayed |
| `con-ron --verified` | 64,302 declarations accepted |
| Problem definitions | Five declarations byte-identical to the [reference statement](lean/reference/README.md) |

## Repository layout

| Path | Contents |
| --- | --- |
| [`lean/`](lean/) | Lean sources, build pins and verification drivers |
| [`lean/scripts/`](lean/scripts/) | Build and checking scripts used by `verify.sh` |
| [`lean/reference/`](lean/reference/README.md) | Upstream statement file, kept for comparison of definitions |
| [`certificates/`](certificates/README.md) | Exact-arithmetic certificates and their verifier |
| [`docs/RESULTS.md`](docs/RESULTS.md) | Mathematical exposition of all results with their scope |
| [`docs/OQP_SUBMISSION_DRAFT.md`](docs/OQP_SUBMISSION_DRAFT.md) | Draft contribution to the Open Quantum Problems catalogue |

## AI-use statement

AI systems (GPT-6.3-Astra, Claude Opus 5.6, and Gemini 4 Neon) drafted the mathematical arguments, the Lean formalizations, the certificates and the documentation, under the direction of Abhinav Malkoochi. Models from separate model families checked the Lean proofs and the mathematics independently of the sessions that produced them. All Lean theorems are checked by the Lean 4.37.1 kernel; in `verify.sh`, `leanchecker` replays all 45 `FrontierB` submodules and the root, and `con-ron` verifies `FrontierB` and its dependencies (64,302 declarations). The exact certificates replay in pure Python 3 with the standard library. No human peer review has yet taken place. Corrections are welcome through the issue tracker.

## License

Original material is released under the [MIT License](LICENSE). The files [`lean/Defs.lean`](lean/Defs.lean), [`lean/Pure/Kuprel.lean`](lean/Pure/Kuprel.lean) and [`lean/reference/Challenge.lean`](lean/reference/Challenge.lean) contain or adapt material from `Kuprel/oqm-c24` and remain under the [Apache License 2.0](lean/LICENSE-APACHE). See [`NOTICE`](NOTICE).
