# Exact-arithmetic certificates

`verify_certificates.py` checks the finite numerical content of nine groups of results that are not formalized in Lean. It needs Python 3.10 or newer and no other packages. It is single-threaded and deterministic, and takes about 10 seconds on a recent laptop.

```bash
python3 certificates/verify_certificates.py            # all checks
python3 certificates/verify_certificates.py sos ratio  # selected checks
python3 certificates/verify_certificates.py --list     # names
```

Every accepted comparison is between integers or rational numbers. Square roots are replaced by rational bounds whose direction is checked by squaring. Floating-point numbers appear only in printed text. The exit status is nonzero if any check fails.

The script verifies the finite statements in the second column below. The step from there to the third column is a mathematical argument, outlined in the following sections. The script does not verify that step.

| Check | Exact statement verified | Consequence |
| --- | --- | --- |
| `sos` | Integer sums of squares in a free product algebra, with residual bounds | `S_3 ≤ 2.219733291`, `S_4 ≤ 3.162573823`, `S_5 ≤ 4.299978673` |
| `ratio` | 23,200 rational cells for `0 ≤ u ≤ 40` and a monotone tail | Two explicit bias curves have ratio at most `1.61499` |
| `pure52` | States, tests, prior and dual operator over the Gaussian rationals | Pure `(5,2,3/4)` code with error at least `0.38654260` |
| `mixed32` | Rational states, tests, prior and dual operator | Mixed `(3,2,809/1000)` violation, and a violation for `0.61445 ≤ b ≤ 0.61999` |
| `crossover` | Rational mixed two-qubit code at `b = 22/25` | Bias below `(1−w)/(2−b−w)`, `w = √(1−b²)`, by more than `13/10¹¹` |
| `feasibility` | Two integer inequalities | At 58 bits and 3 qubits a mixed code exists for `p = 11/21`, and no pure code for any `p > 1/2` |
| `twocopy` | 1,130 positive-definiteness tests and rational sums | Two-copy violations at `p = 3/4` for mixed `(26,23)` and pure `(101,48)` codes |
| `noisy` | Rational moment sums for eight parameter sets, and exact enumeration of small cases | Violations at `p = 3/4` for each number of copies from 3 to 10 |
| `tensor` | Matrix identities over `ℚ(√2)` and `ℚ(√3)` | Pure `(6,3)` and `(9,6)` codes with error exactly `3/(2n)` |

## Finite codes: `pure52`, `mixed32`, `crossover`

The data give states `ρ_x`, contractions `A_i`, a prior `w` on pairs `(x, i)` and a Hermitian operator `Y`. The script checks that

1. each `ρ_x` is positive semidefinite with trace one and each `A_i` satisfies `−I ≤ A_i ≤ I`,
2. `x_i Tr(A_i ρ_x) ≥ b` for all `x` and `i`,
3. `Y ≥ Σ w_{xi} x_i y_i ρ_x` for every sign word `y`.

Multiplying (3) by the effect `Q_y`, taking traces and summing over `y` shows that every POVM has bias at most `Tr Y` for some `(x, i)`. A complex matrix `A + iB` is represented by the real block matrix with rows `(A, −B)` and `(B, A)`. Positivity is decided by exact elimination. In `pure52` each state is given by an integer vector, so it has rank one by construction.

## Slopes: `sos`

Let `A_0, …, A_{n−1}` be reflections. Each file contains two families of integer vectors indexed by reduced words in these letters. They define two sums of squares, `P` and `Z`. Averaging `P` over letter permutations and sign changes gives raw effects of a word measurement whose sum `T` is close to the identity on states that all tests decode well. The script expands `T` and a slack polynomial `D` in reduced words, checks that the required normalizations hold exactly, and bounds the remaining terms.

For a unit vector `ψ` with `⟨A_j⟩ ≥ 1 − 2ε`, the deficit `1 − Re⟨w⟩` of a word is a sum over pairs of positions. Each pair of different positions contributes a term that depends only on the enclosed factor of the word and is at most `4ε` in absolute value. Each diagonal term lies between 0 and `2ε`. This gives the function `derivative_cost`. Normalizing the effects by `T^{−1/2}` then yields a POVM with error at most `(√v + 2H)² ε`, where `v` collects the leading coefficient and both residuals and `H` controls `(T − I)ψ`. The argument applies in every finite dimension.

The Young symmetrizers only compress the data. Each block stores columns `c` and represents the amplitudes `Yc`, and the squares are evaluated through the coefficients of `Y*Y` in the group algebra.

## Limiting curves: `ratio`

The lower curve is `1/(1+u)` at `λ = u²/4 + u/(2(1+u))`. The upper curve is `1 − (1 − 1/√3)λ` for `λ ≤ 1`, and the block bound with `k = ⌊2λ⌋ + 2` for `λ ≥ 1`. Both limiting biases are nonincreasing in `λ`. On a cell from `u` to `v` the ratio is therefore at most the upper curve at `u` times `1 + v`. For `u ≥ 40` the squared ratio is at most `49/48` times a rational function that decreases for `u² > 3u + 1`.

The interpretation as a bound on limiting minimax biases uses the two analytic limit theorems described in [`docs/RESULTS.md`](../docs/RESULTS.md#63-limiting-curves).

## Feasibility: `feasibility`

For distinct nonidentity Pauli matrices `P_i` on three qubits, the operators `(I + b Σ x_i P_i)/8` are states if `b²·7·n ≤ 1`, because the sum is traceless with squared Hilbert–Schmidt norm `8n`. At `n = 58` and `b = 1/21` this reads `406 ≤ 441`.

A pure code with positive bias realizes all `2ⁿ` strict sign patterns of `n` Hermitian forms on complex projective space. A critical point count with the multihomogeneous Bézout bound limits the number of patterns to a sum of binomial coefficients times mixed intersection numbers. For dimension 8 and `n = 58` that sum is `261900012013076104 < 2⁵⁸`.

## Two copies: `twocopy`

The first 26 bits are organized by a binary code with labels in `𝔽₂⁵`, and the prior scores one active position for each distinguished word. A code state contains a random cyclic mask of 16 positions. Bits outside the mask are visible, and bits inside are carried by anticommuting Clifford observables. If the active bit is outside the mask, a fair random sign replaces it, so that value carries no information about the bit.

With two copies, the bound is an average over ordered pairs of masks:

* If the common part of two masks loses no rank when any one label is removed, a dual operator independent of the output word reduces to 8 by 8 rational matrices. The script checks 1,130 of them for positive definiteness, after subtracting an allowance for all roundings.
* If the common part has one label whose removal lowers the rank, a closed formula is used.
* If the two masks coincide, the cost is a finite sum over binomial weights.

The pure `(101, 48)` code replaces the random choices by coherent phases that depend on 75 further input bits. After averaging over these bits, the cross terms between different choices vanish or are covered by the same bounds. A term for repeated choices is added.

## Three to ten copies: `noisy`

Each mask includes the active position with probability `α` and any other position with probability `q`, independently for each copy. Positions outside the mask are visible through a noisy report, which is a fair sign at the active position. Relative to a reference distribution without an active position, the density of the visible registers factors into a part from the active position and a part from a parity constraint. A common operator bound for all output words leads to the inequality evaluated in `noisy_bias_fourth`, which bounds the fourth power of the bias by a finite rational sum.

Before evaluating the eight parameter sets, the script enumerates all visible registers at `(k, n) = (1,4), (2,4), (3,3)` and compares the distribution and both second moments with the closed formulas.

## Tensor codes: `tensor`

On `l` bits let `S = S_1 + ⋯ + S_l` be the signed adjacency matrix of the cube, so that `S² = l`, and let `Π = (1 + S/√l)/2`. The code vectors are `√2 Π e_x`. The script checks that the compressed bit observables are multiples of reflections with separate bias `√(1 − 1/l)`, and verifies an explicit sum of squares showing that simultaneous bias cannot exceed `1 − 1/l` on one block. Three blocks give `n = 3l` and `m = n − 3`. The projected signed cube is also used in Rødgaard's work.

## Data files

| File | Contents |
| --- | --- |
| `data/sos_n3.json.gz`, `data/sos_n4.json.gz`, `data/sos_n5.json.gz` | Integer amplitudes for the sums of squares |
| `data/pure_5_2.json` | Integer vectors, tests, weights and dual operator |
| `data/mixed_3_2.json` | Rational states, tests, weights and dual operator |
| `data/two_copy_dual.json` | Integer coefficients of the common dual operators |

The other checks have their parameters in the script. Results without a certificate here are marked as analytic in [`docs/RESULTS.md`](../docs/RESULTS.md).
