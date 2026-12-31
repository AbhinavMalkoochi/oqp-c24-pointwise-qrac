# Results

This document states what is known here about pointwise decoding of quantum random access codes, with the scope of each statement. Labels record how a statement has been checked.

* **[Lean]** The statement is a theorem in [`lean/`](../lean/), checked by the Lean kernel. The theorem name is given.
* **[Certificate]** The finite numerical content is checked in exact arithmetic by [`certificates/verify_certificates.py`](../certificates/verify_certificates.py). The reduction to that finite check is a written argument, summarized here and in [`certificates/README.md`](../certificates/README.md).
* **[Analytic]** The statement rests on a written proof that has been checked internally but is neither formalized nor reproduced in full here. Such statements are announced results and have not been peer reviewed.

## Contents

1. [Conventions and duality](#1-conventions-and-duality)
2. [Least parameters and small codes](#2-least-parameters-and-small-codes)
3. [Collapse at every success probability](#3-collapse-at-every-success-probability)
4. [Two, three and four bits](#4-two-three-and-four-bits)
5. [Compressed memory](#5-compressed-memory)
6. [High accuracy and the scaling limit](#6-high-accuracy-and-the-scaling-limit)
7. [Pure and mixed encodings](#7-pure-and-mixed-encodings)
8. [Several copies](#8-several-copies)
9. [Open questions and limitations](#9-open-questions-and-limitations)

## 1. Conventions and duality

Words are written with signs, $x\in\lbrace 1,-1\rbrace^n$. A code on $D=2^m$ dimensions consists of density operators $\rho_x$ and Hermitian contractions $A_i$ with $x_i\operatorname{Tr}(A_i\rho_x)\ge b$ for every $x$ and $i$, where $b=2p-1$. We write $\varepsilon=1-p$ and $\lambda=n\varepsilon$. A POVM $(Q_y)$ indexed by words has the error and the bias

$$L_{xi}=\sum_{y:y_i\ne x_i}\operatorname{Tr}(Q_y\rho_x),\qquad t_{xi}=1-2L_{xi}.$$

These are `C24.bitError` and `C24.bias` in Lean. The conjectured bound $L_{xi}\le 2p(1-p)$ is equivalent to $t_{xi}\ge b^2$, since $4p(1-p)=1-b^2$.

For a fixed code let $E$ be the minimum over POVMs of $\max_{x,i}L_{xi}$. Then $E^{\ast}(n,m,p)$ is the supremum of $E$ over all codes, and $E^{\ast}_{\mathrm{pure}}(n,m,p)$ is the supremum over codes with rank-one states. The bound of the conjecture *holds* at $(n,m,p)$ if $E^{\ast}\le 2p(1-p)$ or if there is no code. It is a statement about each triple, `C24.PointwiseConjectureAt n m p` in Lean.

**Upper bounds on the bias of a code.** Let $w$ be a probability distribution on pairs $(x,i)$ and let $Y$ be a Hermitian operator with

$$Y\succeq\sum_{x,i}w_{xi}x_iy_i\rho_x\qquad\text{for every } y.$$

Every POVM then has a pair $(x,i)$ with $t_{xi}\le\operatorname{Tr}Y$, by multiplying with $Q_y$, taking traces and summing over $y$. Semidefinite duality shows that the best such bound is exact. All finite lower bounds on errors in this document come from explicit $(w,Y)$, and they apply to every POVM on the full space.

**Two facts used throughout.** Simultaneous bias $b/\sqrt n$ is always possible, so the bound of the conjecture holds for $0\le b\le 1/\sqrt n$. *[Lean: `C24.universal_sqrt_bias`, `C24.pointwiseConjectureAt_sqrt`.]* For $p\ge1/2$ one POVM has expected Hamming distance at most $2np(1-p)$ on every word, which is Theorem 3 of Lin and de Wolf. *[Lean: `C24.universal_hamming_povm`.]* The first fact follows for reflections $A_i$ from the POVM $Q_y=2^{-n-1}(I+n^{-1/2}\sum_iy_iA_i)^2$ and in general by dilation. Rødgaard obtained the guaranteed bias region of this kind earlier.

## 2. Least parameters and small codes

**Theorem 2.1.** For $1/2\le p\le1$ the bound of the conjecture holds whenever $n<3$ or $m<2$, and it fails for a pure code with projective tests at $(n,m,p)=(3,2,4/5)$. *[Lean: `C24.min_failing_n_three_m_two`, `C24.pure_projective_3_2_p45`.]*

The code consists of six qubit states in a plane and two flags. Let $r=1/\sqrt2$, let $P$ be the projection of $\mathbb R^3$ onto $(1,1,1)$ and put $V=\sqrt{3/(2+r^2)}(I-P+rP)$. The rows $v_i$ of $V$ are unit vectors. For the six nonconstant sign triples $x$, the vector $u_x=\frac35V^{-1}x$ is a unit vector and is used as the Bloch vector of a pure qubit state. The tests are the spin observables along $v_i$, so every separate bias equals $3/5$. The two constant words are encoded perfectly in a second qubit block. Weighting the six words uniformly, and each minority position with probability $(1-r)/(2+r)$, makes the weighted operators proportional to the three Pauli matrices. The dual bound is

$$t\le\frac{3}{\sqrt5(1+2\sqrt2)}<\frac{9}{25},\qquad E=\frac12-\frac{3}{2\sqrt5(1+2\sqrt2)}=0.32477911\ldots>\frac{8}{25}.$$

The dual bound is attained. The lower bound on the error is the part stated in Lean. For general $r\in[1/\sqrt2,1)$ the same construction gives violations for every $1/\sqrt3<b\le3/5$. *[Analytic.]*

**Theorem 2.2.** At $p=3/4$ the bound holds whenever $n<5$ or $m<2$, and it fails for a pure code with projective tests at $(n,m)=(5,2)$. That code forces error at least $\frac12(1-\sqrt{3/52})=0.379903\ldots$. *[Lean: `C24.min_failing_nm_at_three_quarters`, `C24.pure_projective_5_2_p34`.]*

A second pure $(5,2,3/4)$ code, with vectors over the Gaussian integers, forces error at least $0.38654260$. *[Certificate `pure52`.]* Rødgaard's mixed $(5,4,3/4)$ code has error exactly $1/2-1/(4\sqrt5)=0.388196\ldots$, and this is the largest possible value for five bits at $p=3/4$ in any memory. *[Lean: `C24.worstError_five_exact`.]*

The memory bound $m\ge2$ in both theorems comes from the fact that a one-qubit code satisfies $b\le1/\sqrt n$. *[Lean: `C24.one_qubit_bias_bound`.]*

**Further explicit pure codes.** All of the following have projective separate tests. The second column is the error forced on every joint POVM.

| $(n,m,p)$ | Error at least | $2p(1-p)$ | Lean theorem |
| --- | --- | --- | --- |
| $(4,3,23/25)$ | $200/1329$ | $0.1472$ | `C24.pure_projective_4_3_p23_25` |
| $(5,4,10/11)$ | $0.1655$ | $0.16529$ | `C24.pure_projective_5_4_p10_11` |
| $(6,5,25/27)$ | $0.1496$ | $0.13717$ | `C24.pure_projective_6_5_p25_27` |
| $(7,6,250/261)$ | $1/12$ | $0.08074$ | `C24.pure_projective_7_6` |
| $(3,3,49/53)$ | $307/2000$ | $0.13955$ | `C24.pure_projective_3_3` |
| $(4,4,81/85)$ | $213/2000$ | $0.08969$ | `C24.pure_projective_4_4` |
| $(9,6,3/4)$ | $1/2-1/(4\sqrt5)$ | $0.375$ | `C24.pure_projective_9_6_p34` |
| $(16,9,3/4)$ | $377/1000$ | $0.375$ | `C24.pure_projective_16_9` |
| $(76,62,19/25)$ | $369/1000$ | $0.3648$ | `C24.pure_projective_76_62` |

Pure projective $(4,2)$ codes violate the bound for every $1/2<b\le1/\sqrt3$. *[Lean: `C24.pure_projective_4_2_family`.]* A mixed code with rational entries violates it at $(3,2,809/1000)$, with error at least $0.31123158$ against $0.309038$. The same states and tests violate the bound for all $0.61445\le b\le0.61999$. *[Certificate `mixed32`.]* For $(3,2)$ there are violations throughout $1/\sqrt3<b\le0.67254$. *[Analytic, computer-assisted.]*

## 3. Collapse at every success probability

**Theorem 3.1.** Let $1/2<p<1$, $\delta>0$ and $c\in\mathbb N$. There are $n,m$ with $m+c\le n$ and a pure $(n,m,p)$ code with projective tests for which every joint POVM has error at least $1/2-\delta$ at some word and position. *[Lean: `C24.pure_projective_coin_flip_collapse_all_p`.]*

Hence no bound below $1/2$ that depends only on $p$ is valid for all codes, even for pure codes that save any prescribed number of qubits. *[Lean: `C24.no_pure_error_function_below_half`.]* This settles the case $p>3/4$, the case of pure encodings and the case $m<n-1$ of the original question negatively. The theorem does not say that every pair $(n,m)$ fails, and at fixed $n$ the error tends to zero as $p\to1$ by the upper bounds in Section 6.

At fixed $p$ the maximal error tends to $1/2$ at the rate $n^{-1/2}$ at every memory rate above the entropy bound. See Section 5.

## 4. Two, three and four bits

### 4.1 Two bits

**Theorem 4.1.** For $n=2$, all $m$ and $1/2\le p\le1$, some POVM has bias at every word and position at least

$$h(b)=\max\left(\frac{b}{\sqrt2},\left(1+\frac1{\sqrt2}\right)b-\frac1{\sqrt2}\right).$$

In particular the bound of the conjecture holds for two bits. The value $h(b)$ is optimal for $m\ge1$ on $0\le b\le1/\sqrt2$ and for $m\ge3$ on $1/\sqrt2\le b\le1$. *[Lean: `C24.exact_n2_universal`, `C24.pointwiseConjectureAt_two`, `C24.exact_n2_tightness`.]*

The restriction $m\ge3$ on the upper branch is necessary. For $1/\sqrt2<b<1$ a code that attains $h(b)$ needs dimension at least 6. *[Analytic.]*

**Two qubits.** Let $w=\sqrt{1-b^2}$ and $f_1(b)=(1-w)/(2-b-w)$. For $1/\sqrt2<b<1$ there are mixed two-qubit codes with bias at most $f_1(b)$, and others with bias at most a second explicit curve $f_2(b)$. *[Lean: `C24.n2_two_qubit_mixed_bounds`. The theorem gives upper bounds on the guaranteed bias and does not claim optimality.]* The value $f_1(b)$ is the exact optimum for $1/\sqrt2\le b\le\sqrt3/2$. *[Analytic, with integer polynomial sign checks.]* Above $\sqrt3/2$ the global optimum is open. Within an explicit family of codes with two Jordan blocks, $f_1$ stops being optimal exactly at

$$b_{\ast}=\sqrt{1-w_{\ast}^2}=0.879614879812\ldots,\qquad 2w_{\ast}^3+6w_{\ast}^2+3w_{\ast}-3=0.$$

*[Analytic.]* At $b=22/25$ a rational code has bias below $f_1(b)$ by more than $13\cdot10^{-11}$. *[Certificate `crossover`.]*

### 4.2 Three and four bits, mixed encodings

**Theorem 4.2.** Let $1/2\le p<1$. For $m\ge4$ the bound holds at $n=3$ if and only if $b\le1/\sqrt3$. For $m\ge5$ it holds at $n=4$ if and only if $b\le1/2$. *[Lean: `C24.mixed_n3_phase_diagram`, `C24.mixed_n4_phase_diagram`.]*

The hypothesis $p<1$ is needed, because at $p=1$ the states of different words are orthogonal and one measurement reads the whole word. *[Lean: `C24.pointwiseConjectureAt_perfect`.]* The memory assumptions also matter. For three bits in three qubits the bound holds again near perfect accuracy, explicitly for $\varepsilon\le1/(4\cdot10^8)$, and for four bits in four qubits it holds for all sufficiently small $\varepsilon$ without an explicit threshold. *[Analytic.]*

**More memory can create a violation.** At $b=\sqrt{2/3}$ the bound holds for $(3,2)$ and fails for $(3,3)$, for pure and for mixed encodings. *[Lean: `C24.memory_jump_3`.]* The positive half is an instance of a general criterion: if $n2^n(1-b^2)\le2(2^n-2^m)$, then the bound holds at $(n,m,p)$. *[Lean: `C24.pointwiseConjectureAt_rank_endpoint`.]*

**No fixed decoder.** For $m\ge4$ there are three projective tests such that, for every $1/\sqrt3<b\le2-\sqrt2$, every joint POVM violates the bound on some three-bit code that these tests decode with bias $b$. *[Lean: `C24.n3_no_state_independent_decoder`.]*

### 4.3 High accuracy with m = n

For $n=2,3,4$ and $k=n-1$, as $\varepsilon\to0$,

$$E^{\ast}(n,n,1-\varepsilon)=\left(1+\frac k3\right)\varepsilon-\frac{2k(k+7)}{27}\varepsilon^{3/2}+o(\varepsilon^{3/2}).$$

The second coefficients are $-16/27$, $-4/3$ and $-20/9$. *[Analytic.]* For four bits the leading term equals that of $2p(1-p)$, so the second term decides that the bound holds there.

## 5. Compressed memory

Let $c=n-m>0$ be the number of saved qubits. The natural quantity is $n(1-b^2)$, and larger savings force it to be larger.

**Theorem 5.1.** For $n\ge1$, $m+c=n$ and $p\ge1/2$ every code satisfies $n(1-b^2)\ge4(1-2^{1-c})$. *[Lean: `C24.conditional_parity_bound_saved`.]* If $S$ is a set of words with pairwise Hamming distance at least $h$, then $2h(\lvert S\rvert-2^m)\le\lvert S\rvert n(1-b^2)$. *[Lean: `C24.code_distance_bound`.]*

**One and two saved qubits.** The largest bias is $\sqrt{1-c/n}$ for $c=1,2$. At this bias every code has $E=c/(2n)$, which equals $2p(1-p)$. *[Analytic.]* Optimal codes, their distance bounds and their rigidity are the subject of Tan and Jafar (arXiv:2607.10414), Suzuki (arXiv:2601.19190, arXiv:2612.05055) and Essayag and Zabokritskiy (arXiv:2612.01489), and the optimal codes should be credited to that literature. The projected signed cube that attains the bound for $c=1$ also appears in Rødgaard's work.

**Three saved qubits.** Every code with $m=n-3$ satisfies $n(1-b^2)\ge3$, and 3 is the least value. *[Lean: `C24.three_saved_bias`, `C24.three_saving_constant`.]* A pure code attains it whenever $n>0$ is divisible by 3. *[Lean: `C24.three_saving_attained`.]* Equality is impossible for other $n$. *[Analytic.]* The attaining codes are tensor products of three projected signed cubes. At $n=6$ and $n=9$ their optimal error is exactly $3/(2n)=2p(1-p)$. *[Certificate `tensor`.]*

**Transition near the maximal bias.** Let $\Delta=\lambda-\lambda_{\min}$ be the distance from the least feasible $\lambda$ for the class in question. For $c=1,2$, and for $c=3$ with $3\mid n$, uniformly over feasible $p$ and for all sufficiently large $n$,

$$E=\Theta\left(\frac1n+\min\left(1,\sqrt{2^n\Delta/n}\right)\right),$$

where $E$ is the maximal error for pure or for mixed codes. In the same range of $n$ the bound of the conjecture fails strictly for every $1/\sqrt n<b<\sqrt{1-c/n}$. No explicit threshold for $n$ is available. For each *fixed* $n=3l$ with $l\ge4$ and $c=3$, the excess over $3/(2n)$ is $\Theta_n(\Delta^{3/4})$ with constants depending on $n$. The lengths 6 and 9 are excluded. *[Analytic.]*

**Fixed savings $c\ge4$.** Let $K_c/4$ be the limit of $\lambda_{\min}$ as $n\to\infty$ at fixed $c$. Then $K_c=c$ for $c\le3$, and $8-K_c=\Theta(2^{-c})$. For four saved qubits $3.53<K_4\le4$. The value 4 is proved only for reflections that pairwise commute or anticommute. *[Analytic.]*

**Growing savings.** For fixed $\lambda\ge2$ the largest possible saving is $(\lfloor\lambda\rfloor-1)\log_2n+O_\lambda(1)$. For fixed $\lambda<2$ it is bounded. *[Analytic.]*

**One qubit above the minimum.** Let $s=\min(n,2^m)$. At every memory at least one qubit above the least feasible one for the class, with absolute constants,

$$E=\Theta(\min(1,s(1-p))).$$

*[Analytic. The proof uses Royen's theorem.]*

**Fixed success probability.** For $1/2<p<1$, with $H_2$ the binary entropy, the least memory satisfies

$$n(1-H_2(p))+\log_2n-O_p(\sqrt{\log n})\le m_{\min}\le n(1-H_2(p))+\tfrac32\log_2n+C_p.$$

The maximal error is $1/2-\Theta_p(n^{-1/2})$ at the upper memory budget, and at every budget at least one qubit above $m_{\min}$. At exactly $m_{\min}$ this is proved for large $n$ only when $p$ lies outside an exceptional set of Hausdorff dimension zero. *[Analytic. The lower bound refines the Nayak and Holevo bounds.]*

**Two qubits.** For $(6,2)$ the largest bias is $1/\sqrt3$, and the bound fails strictly for $1/\sqrt5<b<1/\sqrt3$. *[Analytic.]*

**Small bias.** The limiting laws for $b\to0$ adapt an argument of Kathuria (arXiv:2609.18914). In particular the least memory of a counterexample at length $n$ is $\log_2n+O(1)$. *[Analytic. These proofs have been followed line by line but not derived a second time independently.]*

## 6. High accuracy and the scaling limit

### 6.1 Bounds valid for all parameters

**Theorem 6.1.** For all $n\ge2$, $m$ and $1/2\le p\le1$ some POVM has error at most $(n+2\sqrt{n-1})(1-p)$ at every word and position. *[Lean: `C24.direct_bit_error_upper_bound`.]*

**Theorem 6.2.** For all $n,m$ and $1/2\le p\le1$ some POVM has bias, at every word and position, at least

$$\frac{1-4\sqrt\varepsilon-2\varepsilon}{1+2\sqrt{n\varepsilon}}.$$

*[Lean: `C24.one_sided_filter`.]*

The proof of Theorem 6.2 starts from the pretty good measurement for a prior on words, with signed marginals $B_i$. The differences $D_i=A_i-B_i$ satisfy $\operatorname{Tr}(MD_iMD_i)\le4\varepsilon$ with $M$ the square root of the average state. One can choose non-Hermitian $R_i$ with $R_i+R_i^{\ast}=2D_i$ whose second moment in the average state is no larger. By minimax a single choice works for all words, and $T=\sum_iR_i^{\ast}R_i$ has expectation at most $4n\varepsilon$ in every $\rho_x$. The POVM is a congruence of $(I+u\sum_iy_iR_i)^{\ast}(I+u\sum_iy_iR_i)$ by a function of $T$.

For comparison, Lin and de Wolf's Theorem 3 gives error at most $2np(1-p)$, and Rødgaard's word measurement in `separating-questions` with minimax gives $(1+\sqrt{1-1/n})n(1-p)$. The latter is smaller than $2np(1-p)$ exactly when $p>\frac12(1+\sqrt{1-1/n})$. All three bounds are linear in $\lambda$ at small $\lambda$, with limiting coefficients 1, 2 and 2 respectively.

### 6.2 Fixed length

**Theorem 6.3.** For $n\ge2$ the limit $S_n=\lim_{\varepsilon\to0^+}\sup_mE^{\ast}(n,m,1-\varepsilon)/\varepsilon$ exists and

$$\frac{(n-1)^2+1}{2(n-1)}\le S_n\le n+2\sqrt{n-1}.$$

*[Lean: `C24.fixed_n_slope_limit`, `C24.fixed_n_slope_sandwich`.]*

| $n$ | Lower bound [Lean] | Upper bound [Certificate `sos`] |
| --- | --- | --- |
| 3 | $2.1066$, `C24.fixedSlope_three_gt` | $2.219733291$ |
| 4 | $2.4927$, `C24.fixedSlope_four_gt` | $3.162573823$ |
| 5 | $2.8867$, `C24.fixedSlope_five_gt` | $4.299978673$ |

The upper bounds come from sums of squares in the free product algebra generated by $n$ reflections. They hold in every finite dimension and do not use convergence of a hierarchy. The exact values are open for $n\ge3$.

### 6.3 Limiting curves

This section concerns $n\to\infty$ at fixed $\lambda$.

Let $t_-(\lambda)$ and $t_+(\lambda)$ be the lower and upper limits, as $n\to\infty$ with $\varepsilon=\lambda/n$, of the bias $1-2\sup_mE^{\ast}(n,m,1-\varepsilon)$. Memory is unrestricted in this definition. Existence of a limit is not known.

**Lower curve.** Theorem 6.2 gives $t_-(\lambda)\ge1/(1+2\sqrt\lambda)$. *[Lean: `C24.one_sided_filter_scaling`.]* Using the least favorable prior a second time improves this to

$$t_-(\lambda)\ge\frac1{1+u},\qquad \lambda=\frac{u^2}4+\frac{u}{2(1+u)},\quad u\ge0.$$

*[Analytic.]*

**Upper curve.** For $0\le\lambda\le1$ one has $t_+(\lambda)\le1-(1-1/\sqrt3)\lambda$. For $\lambda\ge1$ put $k=\lfloor2\lambda\rfloor+2$ and $c=2\lambda/(k-1)-1$. Then

$$t_+(\lambda)\le B_k(c)=\frac{\sqrt{k(1-c)+c\cdot[k\text{ odd}]}}{k}.$$

The codes assign to a word a hidden marked position and a block of $k$ Clifford observables with pairwise correlation $c$. The limit uses a random design in which all pairs of positions are covered almost uniformly. *[Analytic. The bound $B_k(c)$ for one block is `C24.clifford_block_bias` in Lean. The random design is not formalized.]*

**Ratio.** The upper curve divided by the lower curve is at most $1.61499$ for all $\lambda\ge0$. *[Certificate `ratio`.]* In Lean, `C24.marked_curve_sub_golden` proves the bound $1.618$ for the two explicit curves. Combined with the two analytic limit theorems this gives $t_+(\lambda)/t_-(\lambda)\le1.61499$, which is below the golden ratio. This compares limiting biases with unrestricted memory. It is not a statement about errors, about finite $n$ or about $m=n$.

**Large $\lambda$.** The explicit bounds are $\frac12\le\liminf\sqrt\lambda t_-(\lambda)$ and $\limsup\sqrt\lambda t_+(\lambda)\le1/\sqrt2$. In terms of the error, the gap $\sqrt\lambda(1/2-E)$ lies asymptotically in $[1/4,1/(2\sqrt2)]$. The lower constant $1/2$ for the bias can be improved strictly, but only by a compactness argument that gives no value. *[Analytic.]* For priors concentrated near one word the exact constant is $1/\sqrt2$. *[Analytic.]*

**Small $\lambda$.** The limiting error divided by $\lambda$ lies in $[1/2,1)$ as $\lambda\to0$, already for pure codes with $m=n$ on the lower side. The strict inequality on the upper side is ineffective. The explicit constant is 1. *[Analytic for $1/2$ and for strictness. Lean: `C24.direct_bit_error_scaling` for the constant 1.]* An explicit mixed family at lengths $n=2^a-1$ forces error $(n-1)\varepsilon/3$ if $2n\varepsilon\le1$. *[Lean: `C24.marked_triple_code`, `C24.marked_triple_scaling`.]*

**Pure codes in $n$ qubits.** For every $\lambda>0$ the limiting bias at $m=n$ is bounded above by a constant strictly smaller than $(1+\lambda)^{-1/2}$. *[Analytic. The proof uses Gordon's theorem.]* For a class of codes built from one marked position and random projections, the limiting error is known exactly at the fixed parameter $1/(1+\lambda)$. *[Analytic.]*

### 6.4 Error of the whole word

Let $W$ be the probability that the output differs from $x$ anywhere, and $s=np(1-p)$.

**Theorem 6.4.** For all $n,m$ and $p\ge1/2$ some POVM has $W\le\min(2s,\frac14+s,\frac{1+s}2,1)$ on every word. If eventually $m\ge n$ and $p=1-\lambda/n$ with $\lambda>0$, the optimal worst word error converges to

$$\min\left(2\lambda,\frac14+\lambda,\frac{1+\lambda}2,1\right).$$

*[Lean: `C24.universal_word_error_upper`, `C24.worstWordError_scaling`.]*

The same limit holds for a fixed number $c$ of saved qubits once $\lambda$ exceeds the feasibility threshold for that $c$. It is not proved for savings that grow with $n$. *[Analytic.]*

## 7. Pure and mixed encodings

**Two bits.** For $0<\varepsilon\le10^{-12}$ every pure two-bit code, in any memory, admits a projective word measurement with error at most $(5/4+1/48)\varepsilon$. A mixed two-qubit code forces error at least $(4/3-1/48)\varepsilon$. *[Lean: `C24.n2_explicit_strict_separation`.]* For $m\ge2$ the optimal errors satisfy $E^{\ast}_{\mathrm{pure}}(2,m,1-\varepsilon)+\varepsilon/24\le E^{\ast}(2,2,1-\varepsilon)$ (so pure and mixed values differ by at least $\varepsilon/24$ for every $m\ge2$). *[Lean: `C24.n2_value_separation`.]* More generally the two values differ for all $1/\sqrt2<b<1$ and $m\ge2$, and agree for $b\le1/\sqrt2$. *[Analytic.]*

The pure two-bit value as $\varepsilon\to0$ is $1.1797359686\ldots\cdot\varepsilon$ to first order, against $\frac43\varepsilon$ for mixed codes in two qubits. The exact pure two-bit value at finite $\varepsilon$ is known only against priors supported on at most three words. The optimum over priors on all four words is open. *[Analytic, computer-assisted.]*

**Small bias.** For $n\ge2$, $b\le1/\sqrt n$ and $m\ge\lfloor n/2\rfloor$ the two values are equal. *[Analytic.]* For every $n\ge2$ there is some $p$ at which they differ. *[Analytic.]*

**High accuracy at $m=n$.** For sufficiently small $\varepsilon$, depending on $n$ and not quantified, mixed codes are strictly harder for $2\le n\le10$, and the two values are equal for $n=1$ and $n\ge11$. For $n=10$ the leading coefficients agree and the difference is of higher order. For $n=3$ and $n=4$ the pure coefficients are $1.5002727703\ldots$ and $1.8855338466\ldots$, compared with $5/3$ and $2$ for mixed codes. *[Analytic, computer-assisted. This applies only to $m=n$.]*

**Feasible lengths.** In dimension $D=2^m\ge2$ the longest mixed code with some positive bias has length $D^2-1$. The longest pure one has length at least $3(D-1)$ and less than $10D$. *[Analytic.]* At $(n,m,p)=(58,3,11/21)$ a mixed code exists, while no pure code in three qubits exists for any $p>1/2$. *[Certificate `feasibility`.]* This is a statement about existence of codes, not a comparison of two error values.

**Saturation at $p=3/4$.** For large $n$ the largest possible error $1/2-1/(4\sqrt n)$ is first attained by mixed codes in $\lfloor n/2\rfloor+1$ qubits and by pure codes in $\lfloor n/2\rfloor+\log_2n+O(1)$ qubits. *[Analytic.]*

**Three bits in two qubits.** For $b$ in some interval ending at $\sqrt{2/3}$ every optimal mixed code is pure, so the two values agree. The width of the interval is not quantified. *[Analytic.]*

## 8. Several copies

The decoder now receives $\rho_x^{\otimes k}$ and may apply any POVM to the joint space of $2^{km}$ dimensions. The bound to be met is still $2p(1-p)$ with the single-copy $p$. In Lean this is `C24.MultiCopyPointwiseConjectureAt k n m p`, which agrees with the original statement for $k=1$ by `C24.multiCopy_one_iff`.

**Theorem 8.1.** At $p=3/4$ two copies do not suffice for some mixed $(28,24)$ code and for some pure $(103,49)$ code. *[Lean: `C24.not_multiCopyPointwiseConjectureAt_2_28_24`, `C24.not_multiCopyPurePointwiseConjectureAt_2_103_49`.]*

Codes with certificates in this repository, all at $p=3/4$ where the target is $0.375$:

| Copies | Class | $(n,m)$ | Error greater than | Check |
| --- | --- | --- | --- | --- |
| 2 | mixed | $(26,23)$ | $0.37514058$ | `twocopy` |
| 2 | pure | $(101,48)$ | $0.37500250$ | `twocopy` |
| 3 | mixed | $(112,199)$ | $0.37519905$ | `noisy` |
| 4 | mixed | $(303,538)$ | $0.37502957$ | `noisy` |
| 5 | mixed | $(719,1275)$ | $0.37502187$ | `noisy` |
| 6 | mixed | $(2080,3686)$ | $0.37501822$ | `noisy` |
| 7 | mixed | $(4824,8547)$ | $0.37500548$ | `noisy` |
| 8 | mixed | $(14681,26009)$ | $0.37500344$ | `noisy` |
| 9 | mixed | $(33507,59360)$ | $0.37500155$ | `noisy` |
| 10 | mixed | $(104207,184609)$ | $0.37500038$ | `noisy` |

Some margins are small. In bias they are about $5.0\cdot10^{-6}$ for $(101,48)$ and $7.7\cdot10^{-7}$ for ten copies, so these rows should be cited together with the exact certificate. The table does not claim minimal lengths.

Other two-copy violations at $p=3/4$ are known for mixed $(40,39)$ and $(41,36)$ codes and for pure $(146,71)$ and $(147,71)$ codes. For three copies there are a mixed $(384,298)$ code, a mixed $(287,224)$ code and a pure $(1210,656)$ code. The last two are existence statements obtained by averaging over binary arrays, and no explicit code has been written down. *[Analytic, with exact numerical bounds not included here.]*

**Fixed $p$.** For fixed $1/2<p<1$ and a fixed error target below $1/2$, the number of copies needed in the worst case is $\Theta(\log n)$ at any fixed memory rate above $1-H_2(p)$. The upper and lower constants differ by a factor less than 4. *[Analytic.]*

**Fixed $n$ and many copies.** Let $D=-\ln(2\sqrt{p(1-p)})$ and $m\ge n$. The maximal error decays with exponent $D$ in $k$ for mixed codes and $2D$ for pure codes. For three bits in two qubits the mixed exponent equals this classical value up to $p=0.87431128\ldots$ and differs above it. *[Analytic.]*

**The regime $n\varepsilon\to\lambda$.** Four copies suffice for large $n$, with error $O_\lambda(\varepsilon^{4/3})$. Two copies fail at $m=n$ for mixed codes if $\lambda\ge14.121877$ and for pure codes if $\lambda>928485$. These cutoffs are sufficient conditions and are not claimed to be sharp. Three copies fail for mixed codes at $m=n$ when $n\varepsilon^2\to\lambda>0.905495$. Whether three copies suffice when $n\varepsilon\to\lambda$ is open. *[Analytic.]*

**Whole-word error with copies.** Let $e_k$ be the error of the optimal test of a fair bit from $k$ observations through a binary symmetric channel with error $1-p$, and let $d_k$ be the error of a vote drawn from the posterior. For $n\le m$ and $1/2\le p\le1$ the optimal worst word error lies between $1-(1-e_k)^n$ and $\min(1,nd_k)$. *[Lean: `C24.worstMultiWordError_bounds`.]* For $2s$ copies with $s$ fixed and $n\varepsilon^s\to0$ the mixed error is asymptotic to $\frac12\binom{2s}{s}n\varepsilon^s$. At $\varepsilon=\lambda/n$ and four copies the mixed error is $3\lambda\varepsilon$ to first order, while the pure error is $O_\lambda(\varepsilon^{4/3})$. *[Analytic.]*

## 9. Open questions and limitations

### Open questions

1. The limiting error curve as $n\to\infty$ at fixed $\lambda=n\varepsilon$, including existence of the limit. The exact small-$\lambda$ slope in $[1/2,1)$, the exact large-$\lambda$ constant for the bias in $(1/2,1/\sqrt2]$, and the slopes $S_n$ for $n\ge3$.
2. The value of $K_4\in(3.53,4]$ for unrestricted tests. A finite code with four saved qubits and total squared prediction error below 4 would show $K_4<4$.
3. For three bits in two qubits, the interval $0.67255<b<\sqrt{2/3}$. For mixed codes with three bits in three qubits, the range between $b\approx0.92069$ and the high-accuracy region where the bound holds. The global two-qubit optimum for two bits above $b=\sqrt3/2$. The pure two-bit optimum against priors on four words.
4. The critical values of $\lambda$ for two and three copies, and whether three copies suffice in the regime $n\varepsilon\to\lambda$. Explicit three-copy codes with 287 bits (mixed) and 1210 bits (pure).
5. Explicit constants. The following are proved without computable values: the threshold on $n$ and the constants in the transition laws of Section 5, some constants for growing savings at integer $\lambda$, the strict improvements over 1 and $1/2$ in Section 6.3, the accuracy threshold for $(4,4)$ in Section 4.2, and the ranges of $\varepsilon$ and $b$ in the comparisons of Section 7.

### Limits of the verification

* Statements marked [Analytic] are not formalized, and this repository does not contain their complete proofs. Most were derived again by hand during checking. The weak-bias laws and parts of the compressed-memory analysis were followed line by line only. The computer-assisted steps for pure high-accuracy coefficients and for three-word priors were replayed and reviewed, but not reimplemented.
* The analytic proofs use the following results as stated in the literature: Royen's Gaussian correlation inequality, Lieb concavity, a concentration theorem of Meckes and Meckes, Nayak's bound, Gordon's comparison theorem, the Azuma and Chernoff inequalities, chi-square tail bounds, Sion's minimax theorem, matrix concentration bounds of Tropp, Weil's character sum bounds, and an argument of Kathuria (arXiv:2609.18914).
* No human expert has reviewed any part of this work.
* No claim of priority is made beyond the comparison with the works cited in the [README](../README.md#prior-work-and-attribution).
