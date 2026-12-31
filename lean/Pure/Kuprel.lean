
/- Adapted excerpts from Kuprel/oqm-c24, Apache 2.0. See LICENSE.
   Clifford, Blocks, Converse, MoreClifford, MoreSigns. Omitted unrelated results. -/

import Defs

/-!
# OQM C24: anticommuting involutions

Every quantum operator in the counterexample is a nonnegative multiple of an operator of the form
`1 + ∑ i, v i • A i`, or of a tensor product of two of them, where the `A i` are Hermitian
involutions of trace zero that anticommute in pairs and `v` is a real vector. (The quantum
operators are the blocks of the states and effects outside the classical flags; see `C24.Blocks`.)
This file proves the four facts about the operators `1 + ∑ i, v i • A i` that the rest of the
package uses:

* `bloch_posSemidef`: the operator is positive semidefinite when `∑ i, v i ^ 2 ≤ 1`;
* `trace_bloch`: its trace is the dimension `d`;
* `trace_bloch_mul`: `Tr ((1 + v·A) (1 + w·A)) = d (1 + v ⬝ w)` in dimension `d`;
* `sum_bloch`: a sum of such operators whose vectors cancel is a multiple of the identity.

The families are the three Pauli matrices `pauli` on one qubit (`pauli_clifford`) and the five
products `X⊗1, Y⊗1, Z⊗X, Z⊗Y, Z⊗Z` on two qubits (`gam_clifford`).
-/

open Matrix
open scoped ComplexOrder Kronecker

noncomputable section

namespace C24

/-- Hermitian involutions of trace zero that anticommute in pairs. -/
structure IsClifford {ι d : Type*} [DecidableEq ι] [Fintype d] [DecidableEq d]
    (A : ι → Matrix d d ℂ) : Prop where
  isHermitian : ∀ i, (A i).IsHermitian
  anticomm : ∀ i j, A i * A j + A j * A i = if i = j then 2 else 0
  trace_eq_zero : ∀ i, (A i).trace = 0

/-- The operator `1 + ∑ i, v i • A i`. -/
def bloch {ι d : Type*} [Fintype ι] [DecidableEq d] (A : ι → Matrix d d ℂ) (v : ι → ℝ) :
    Matrix d d ℂ :=
  1 + ∑ i, v i • A i

section General

variable {ι d : Type*} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d]
  {A : ι → Matrix d d ℂ}

/-- Anticommuting involutions multiply like an orthonormal frame. -/
theorem IsClifford.mul_add_mul (h : IsClifford A) (v w : ι → ℝ) :
    (∑ i, v i • A i) * (∑ i, w i • A i) + (∑ i, w i • A i) * (∑ i, v i • A i) =
      (2 * ∑ i, v i * w i) • (1 : Matrix d d ℂ) := by
  have h1 : (∑ i, v i • A i) * (∑ i, w i • A i) = ∑ i, ∑ j, (v i * w j) • (A i * A j) := by
    rw [Finset.sum_mul_sum]
    simp only [smul_mul_smul_comm]
  have h2 : (∑ i, w i • A i) * (∑ i, v i • A i) = ∑ i, ∑ j, (v i * w j) • (A j * A i) := by
    rw [Finset.sum_mul_sum, Finset.sum_comm]
    simp only [smul_mul_smul_comm, mul_comm (w _)]
  have h3 : (2 : Matrix d d ℂ) = (2 : ℝ) • 1 := by rw [two_smul, one_add_one_eq_two]
  rw [h1, h2, ← Finset.sum_add_distrib]
  simp only [← Finset.sum_add_distrib, ← smul_add, h.anticomm, smul_ite, smul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [h3, Finset.mul_sum, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, mul_comm]

/-- A real combination of anticommuting involutions squares to the squared length of its vector. -/
theorem IsClifford.sq (h : IsClifford A) (v : ι → ℝ) :
    (∑ i, v i • A i) * (∑ i, v i • A i) = (∑ i, v i ^ 2) • (1 : Matrix d d ℂ) := by
  have h1 := h.mul_add_mul v v
  rw [← two_smul ℝ, mul_smul] at h1
  simpa only [pow_two] using smul_right_injective _ (two_ne_zero (α := ℝ)) h1

theorem IsClifford.sum_isHermitian (h : IsClifford A) (v : ι → ℝ) :
    (∑ i, v i • A i).IsHermitian := by
  rw [IsHermitian, conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [conjTranspose_smul, (h.isHermitian i).eq, star_trivial]

theorem IsClifford.trace_sum (h : IsClifford A) (v : ι → ℝ) : (∑ i, v i • A i).trace = 0 := by
  rw [Matrix.trace_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [trace_smul, h.trace_eq_zero, smul_zero]

/-- `1 + v·A` is positive semidefinite for a vector of length at most one, being the sum of
`(1 + v·A)² / 2` and `(1 - |v|²) / 2`. -/
theorem bloch_posSemidef (h : IsClifford A) {v : ι → ℝ} (hv : ∑ i, v i ^ 2 ≤ 1) :
    (bloch A v).PosSemidef := by
  have h1 : bloch A v = (1 / 2 : ℝ) • ((1 + ∑ i, v i • A i)ᴴ * (1 + ∑ i, v i • A i)) +
      ((1 - ∑ i, v i ^ 2) / 2) • 1 := by
    rw [conjTranspose_add, conjTranspose_one, (h.sum_isHermitian v).eq, add_mul, mul_add, mul_add,
      h.sq, one_mul, mul_one, one_mul, bloch]
    module
  rw [h1]
  exact ((posSemidef_conjTranspose_mul_self _).smul (by norm_num)).add
    (PosSemidef.one.smul (by linarith))

theorem trace_bloch (h : IsClifford A) (v : ι → ℝ) :
    (bloch A v).trace = Fintype.card d := by
  rw [bloch, trace_add, trace_one, h.trace_sum, add_zero]

/-- The trace form of two such operators is the euclidean one. -/
theorem trace_bloch_mul (h : IsClifford A) (v w : ι → ℝ) :
    (bloch A v * bloch A w).trace = ((Fintype.card d * (1 + ∑ i, v i * w i) : ℝ) : ℂ) := by
  have h1 := congrArg Matrix.trace (h.mul_add_mul v w)
  rw [trace_add, trace_mul_comm (∑ i, w i • A i), trace_smul, trace_one, Complex.real_smul] at h1
  rw [bloch, bloch, add_mul, mul_add, mul_add, one_mul, mul_one, one_mul, trace_add, trace_add,
    trace_add, h.trace_sum, h.trace_sum, trace_one]
  push_cast at h1 ⊢
  linear_combination h1 / 2

omit [DecidableEq ι] [Fintype d] in
/-- A finite sum of operators `1 + v·A` whose vectors add up to zero. -/
theorem sum_bloch {Y : Type*} [Fintype Y] {v : Y → ι → ℝ} (hv : ∀ i, ∑ y, v y i = 0) :
    ∑ y, bloch A (v y) = (Fintype.card Y : ℝ) • (1 : Matrix d d ℂ) := by
  simp only [bloch]
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  simp only [← Finset.sum_smul, hv, zero_smul, Finset.sum_const_zero, add_zero, Finset.sum_const,
    Finset.card_univ]
  rw [Nat.cast_smul_eq_nsmul]

end General

/-! ## The Pauli matrices and their products -/

/-- The Pauli matrices `X, Y, Z`. -/
def pauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

/-- The Pauli matrices are Hermitian involutions of trace zero that anticommute in pairs. -/
theorem pauli_clifford : IsClifford pauli where
  isHermitian i := by
    fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp [pauli]
  anticomm i j := by
    fin_cases i <;> fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [pauli, Matrix.ofNat_apply] <;> norm_num
  trace_eq_zero i := by fin_cases i <;> simp [pauli, trace_fin_two]

theorem pauli_mul_self (i : Fin 3) : pauli i * pauli i = 1 := by
  have h := pauli_clifford.sq (Pi.single i 1)
  simpa [Pi.single_apply, ite_smul] using h

theorem pauli_mul_comm {i j : Fin 3} (hij : i ≠ j) : pauli i * pauli j = -(pauli j * pauli i) := by
  have h := pauli_clifford.anticomm i j
  rw [ite_eq_right hij] at h
  exact eq_neg_of_add_eq_zero_left h

theorem neg_kron {m n : Type*} (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    (-A) ⊗ₖ B = -(A ⊗ₖ B) := by ext; simp

theorem kron_neg {m n : Type*} (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    A ⊗ₖ (-B) = -(A ⊗ₖ B) := by ext; simp

/-- A direct sum of positive semidefinite matrices is positive semidefinite. -/
theorem fromBlocks_posSemidef {m n : Type*} [Fintype m] [Fintype n] {A : Matrix m m ℂ}
    {D : Matrix n n ℂ} (hA : A.PosSemidef) (hD : D.PosSemidef) :
    (fromBlocks A 0 0 D).PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg (hA.isHermitian.fromBlocks (by simp) hD.isHermitian)
    fun x => ?_
  rw [fromBlocks_mulVec, dotProduct_block]
  simp only [zero_mulVec, add_zero, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr]
  exact add_nonneg (hA.dotProduct_mulVec_nonneg (x ∘ Sum.inl))
    (hD.dotProduct_mulVec_nonneg (x ∘ Sum.inr))

theorem trace_fromBlocks {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m m ℂ)
    (B : Matrix m n ℂ) (C : Matrix n m ℂ) (D : Matrix n n ℂ) :
    (fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [trace, Fintype.sum_sum_type]

/-- Only the diagonal blocks of `Q` matter for the trace against a direct sum. -/
theorem trace_mul_fromBlocks {m n : Type*} [Fintype m] [Fintype n] (Q : Matrix (m ⊕ n) (m ⊕ n) ℂ)
    (A : Matrix m m ℂ) (D : Matrix n n ℂ) :
    (Q * fromBlocks A 0 0 D).trace = (Q.toBlocks₁₁ * A).trace + (Q.toBlocks₂₂ * D).trace := by
  conv_lhs => rw [← fromBlocks_toBlocks Q, fromBlocks_multiply, trace_fromBlocks]
  simp

theorem sum_fromBlocks {Y m n : Type*} [Fintype Y] (A : Y → Matrix m m ℂ) (D : Y → Matrix n n ℂ) :
    ∑ y, fromBlocks (A y) 0 0 (D y) = fromBlocks (∑ y, A y) 0 0 (∑ y, D y) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.sum_apply]

/-- The sign of a bit: `false ↦ 1` and `true ↦ -1`. -/
def sgn (b : Bool) : ℝ := if b then -1 else 1

@[simp] theorem sgn_true : sgn true = -1 := rfl

@[simp] theorem sgn_false : sgn false = 1 := rfl

@[simp] theorem sgn_not (b : Bool) : sgn (!b) = -sgn b := by cases b <;> simp

@[simp] theorem sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by cases b <;> simp

@[simp] theorem sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by rw [pow_two, sgn_mul_self]

open scoped MatrixOrder in
/-- The trace of a product of two positive semidefinite matrices is nonnegative. -/
theorem trace_mul_nonneg {d : Type*} [Fintype d] [DecidableEq d] {A B : Matrix d d ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace.re := by
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  rw [Matrix.star_eq_conjTranspose, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  exact (Complex.le_def.mp (hA.mul_mul_conjTranspose_same C).trace_nonneg).1

section General

variable {ι κ d e : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype d] [DecidableEq d] [Fintype e]
  [DecidableEq e]

omit [Fintype d] [Fintype e] in
theorem two_submatrix (σ : e ≃ d) : (2 : Matrix d d ℂ).submatrix σ σ = 2 := by
  have h1 : (1 + 1 : Matrix d d ℂ).submatrix σ σ = (1 : Matrix d d ℂ).submatrix σ σ +
      (1 : Matrix d d ℂ).submatrix σ σ := rfl
  rw [← one_add_one_eq_two, h1, submatrix_one_equiv, one_add_one_eq_two]

/-- Anticommuting involutions restrict along an injection of the labels. -/
theorem IsClifford.comp {A : ι → Matrix d d ℂ} (h : IsClifford A) {f : κ → ι}
    (hf : Function.Injective f) : IsClifford (A ∘ f) where
  isHermitian k := h.isHermitian (f k)
  anticomm k l := by simp only [Function.comp, h.anticomm, hf.eq_iff]
  trace_eq_zero k := h.trace_eq_zero (f k)

/-- Anticommuting involutions stay so after relabelling the basis. -/
theorem IsClifford.reindex {A : ι → Matrix d d ℂ} (h : IsClifford A) (σ : e ≃ d) :
    IsClifford fun i => (A i).submatrix σ σ where
  isHermitian i := (h.isHermitian i).submatrix σ
  anticomm i j := by
    rw [submatrix_mul_equiv, submatrix_mul_equiv]
    have h1 : (A i * A j).submatrix σ σ + (A j * A i).submatrix σ σ =
        (A i * A j + A j * A i).submatrix σ σ := rfl
    rw [h1, h.anticomm]
    split_ifs
    · exact two_submatrix σ
    · simp
  trace_eq_zero i := by exact (Equiv.sum_comp σ (fun i' => A i i' i')).trans (h.trace_eq_zero i)

/-- From a family on `d`, the family `A i ⊗ Z`, `1 ⊗ X`, `1 ⊗ Y` on `d × Fin 2`. -/
def cliffStep (A : ι → Matrix d d ℂ) : ι ⊕ Fin 2 → Matrix (d × Fin 2) (d × Fin 2) ℂ
  | .inl i => A i ⊗ₖ pauli 2
  | .inr c => 1 ⊗ₖ pauli (Fin.castSucc c)

omit [Fintype d] in
theorem two_kron_one : (2 : Matrix d d ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) = 2 := by
  calc (2 : Matrix d d ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) = (1 + 1 : Matrix d d ℂ) ⊗ₖ 1 := by
        rw [one_add_one_eq_two]
    _ = 2 := by rw [add_kronecker, one_kronecker_one, one_add_one_eq_two]

omit [Fintype d] in
theorem one_kron_two : (1 : Matrix d d ℂ) ⊗ₖ (2 : Matrix (Fin 2) (Fin 2) ℂ) = 2 := by
  calc (1 : Matrix d d ℂ) ⊗ₖ (2 : Matrix (Fin 2) (Fin 2) ℂ) =
        1 ⊗ₖ (1 + 1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        rw [one_add_one_eq_two]
    _ = 2 := by rw [kronecker_add, one_kronecker_one, one_add_one_eq_two]

theorem pauli_two_anticomm (c : Fin 2) :
    pauli 2 * pauli (Fin.castSucc c) + pauli (Fin.castSucc c) * pauli 2 = 0 := by
  have h := pauli_clifford.anticomm 2 (Fin.castSucc c)
  simpa [show (2 : Fin 3) ≠ Fin.castSucc c by fin_cases c <;> decide] using h

/-- The step keeps a family of anticommuting involutions. -/
theorem IsClifford.step {A : ι → Matrix d d ℂ} (h : IsClifford A) : IsClifford (cliffStep A) where
  isHermitian := by
    rintro (i | c)
    · simp [cliffStep, IsHermitian, conjTranspose_kronecker, (h.isHermitian i).eq,
        (pauli_clifford.isHermitian 2).eq]
    · simp [cliffStep, IsHermitian, conjTranspose_kronecker, (pauli_clifford.isHermitian _).eq]
  anticomm := by
    rintro (i | c) (j | c')
    · simp only [cliffStep, ← mul_kronecker_mul, pauli_mul_self, ← add_kronecker, h.anticomm,
        Sum.inl.injEq]
      split_ifs
      · exact two_kron_one
      · simp
    · simp only [cliffStep, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
        ← kronecker_add, pauli_two_anticomm, kronecker_zero, reduceCtorEq, ite_false]
    · simp only [cliffStep, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
        ← kronecker_add, add_comm (pauli (Fin.castSucc c) * pauli 2), pauli_two_anticomm,
        kronecker_zero, reduceCtorEq, ite_false]
    · simp only [cliffStep, ← mul_kronecker_mul, Matrix.mul_one, ← kronecker_add,
        pauli_clifford.anticomm, Fin.castSucc_inj, Sum.inr.injEq]
      split_ifs
      · exact one_kron_two
      · simp
  trace_eq_zero := by
    rintro (i | c)
    · simp [cliffStep, trace_kronecker, pauli_clifford.trace_eq_zero]
    · simp [cliffStep, trace_kronecker, pauli_clifford.trace_eq_zero]

end General

/-- `2r + 3` anticommuting involutions on `2^(r+1)` dimensions. -/
theorem exists_clifford (r : ℕ) : ∃ A : Fin (2 * r + 3) → Matrix (Fin (2 ^ (r + 1)))
    (Fin (2 ^ (r + 1))) ℂ, IsClifford A := by
  induction r with
  | zero =>
    exact ⟨fun i => (pauli (finCongr (by norm_num) i)).submatrix (finCongr (by norm_num))
      (finCongr (by norm_num)), (pauli_clifford.comp (finCongr _).injective).reindex _⟩
  | succ r ih =>
    obtain ⟨A, hA⟩ := ih
    let e1 : Fin (2 * (r + 1) + 3) ≃ Fin (2 * r + 3) ⊕ Fin 2 :=
      (finCongr (by ring)).trans finSumFinEquiv.symm
    let e2 : Fin (2 ^ (r + 1 + 1)) ≃ Fin (2 ^ (r + 1)) × Fin 2 :=
      (finCongr (by ring)).trans finProdFinEquiv.symm
    exact ⟨fun i => (cliffStep A (e1 i)).submatrix e2 e2, (hA.step.comp e1.injective).reindex e2⟩

/-- For `n ≥ 2`, `n` anticommuting involutions on `2^⌊n/2⌋` dimensions. -/
theorem exists_clifford_n {n : ℕ} (hn : 2 ≤ n) : ∃ A : Fin n → Matrix (Fin (2 ^ (n / 2)))
    (Fin (2 ^ (n / 2))) ℂ, IsClifford A := by
  obtain ⟨A, hA⟩ := exists_clifford (n / 2 - 1)
  have h1 : 2 ^ (n / 2) = 2 ^ (n / 2 - 1 + 1) := by congr 1; omega
  have h2 : n ≤ 2 * (n / 2 - 1) + 3 := by omega
  exact ⟨fun i => (A (Fin.castLE h2 i)).submatrix (finCongr h1) (finCongr h1),
    (hA.comp (Fin.castLE_injective h2)).reindex (finCongr h1)⟩

section Bound

variable {ι d : Type*} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d]

omit [DecidableEq ι] in
theorem trace_mul_bloch_re (F : Matrix d d ℂ) (A : ι → Matrix d d ℂ) (v : ι → ℝ) :
    (F * bloch A v).trace.re = F.trace.re + ∑ i, v i * (F * A i).trace.re := by
  simp only [bloch, mul_add, Matrix.mul_one, Finset.mul_sum, Matrix.mul_smul, trace_add, trace_sum,
    trace_smul, Complex.add_re, Complex.re_sum, Complex.smul_re, smul_eq_mul]

/-- For positive semidefinite `F`, anticommuting involutions `Γ` and a real vector `v`,
`∑ j, v j Tr(F Γ_j) ≤ ‖v‖ Tr F`. -/
theorem trace_mul_sum_le {Γ : ι → Matrix d d ℂ} (hΓ : IsClifford Γ) {F : Matrix d d ℂ}
    (hF : F.PosSemidef) (v : ι → ℝ) :
    ∑ j, v j * (F * Γ j).trace.re ≤ √(∑ j, v j ^ 2) * F.trace.re := by
  have hS : 0 ≤ ∑ j, v j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  by_cases hs : √(∑ j, v j ^ 2) = 0
  · have h0 : ∀ j, v j = 0 := by
      intro j
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (v j)).mp
        ((Real.sqrt_eq_zero hS).mp hs) j (Finset.mem_univ _)
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1
    simp [h0]
  · have hs0 : 0 < √(∑ j, v j ^ 2) := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs)
    have hsq : √(∑ j, v j ^ 2) ^ 2 = ∑ j, v j ^ 2 := Real.sq_sqrt hS
    have h1 : (bloch Γ fun j => -v j / √(∑ j, v j ^ 2)).PosSemidef := by
      refine bloch_posSemidef hΓ (le_of_eq ?_)
      simp only [div_pow, neg_sq, ← Finset.sum_div, hsq]
      exact div_self fun h0 => hs (by rw [h0, Real.sqrt_zero])
    have h2 := trace_mul_nonneg hF h1
    rw [trace_mul_bloch_re] at h2
    have h3 : ∑ j, -v j / √(∑ j, v j ^ 2) * (F * Γ j).trace.re =
        -(∑ j, v j * (F * Γ j).trace.re) / √(∑ j, v j ^ 2) := by
      rw [← Finset.sum_neg_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h3, neg_div, ← sub_eq_add_neg, sub_nonneg, div_le_iff₀ hs0] at h2
    linarith

end Bound

variable {n : ℕ}

/-- A function of a word that changes sign when bit `i` is flipped adds up to zero. -/
theorem sum_eq_zero_of_flip_n (i : Fin n) {F : (Fin n → Bool) → ℝ}
    (hF : ∀ y, F (Function.update y i (!y i)) = -F y) : ∑ y, F y = 0 := by
  have hinv : Function.Involutive fun y : Fin n → Bool => Function.update y i (!y i) := fun y => by
    simp
  have h := Equiv.sum_comp hinv.toPerm F
  simp only [Function.Involutive.coe_toPerm, hF, Finset.sum_neg_distrib] at h
  linarith

/-- The signs of one bit cancel over all words. -/
theorem sum_sgn_n (i : Fin n) : ∑ y : Fin n → Bool, sgn (y i) = 0 :=
  sum_eq_zero_of_flip_n i fun y => by simp

/-- The signs of two bits are uncorrelated over all words, unless the bits are the same. -/
theorem sum_sgn_mul_sgn_n (i k : Fin n) :
    ∑ y : Fin n → Bool, sgn (y i) * sgn (y k) = if i = k then 2 ^ n else 0 := by
  split_ifs with h
  · subst h
    simp
  · refine sum_eq_zero_of_flip_n i fun y => ?_
    rw [Function.update_self, Function.update_of_ne (Ne.symm h), sgn_not, neg_mul]

/-- The number of words of `n` bits. -/
theorem card_words : Fintype.card (Fin n → Bool) = 2 ^ n := by simp

theorem one_sub_two_mul_ite (a b : Bool) :
    1 - 2 * (if b ≠ a then (1 : ℝ) else 0) = sgn a * sgn b := by
  cases a <;> cases b <;> norm_num

/-- The outcome probabilities of a measurement on a state of trace one add up to one. -/
theorem sum_trace_mul {ι d : Type*} [Fintype ι] [Fintype d] [DecidableEq d]
    {Q : ι → Matrix d d ℂ} (hQ : ∑ y, Q y = 1) {ρ : Matrix d d ℂ} (hρ : ρ.trace = 1) :
    ∑ y, (Q y * ρ).trace.re = 1 := by
  rw [← Complex.re_sum, ← trace_sum, ← Finset.sum_mul, hQ, Matrix.one_mul, hρ, Complex.one_re]

/-- The bias of a word measurement as a signed sum. -/
theorem bias_eq_sum {d : Type*} [Fintype d] [DecidableEq d]
    {Q ρ : (Fin n → Bool) → Matrix d d ℂ} (hQ : ∑ y, Q y = 1) {x : Fin n → Bool}
    (hρ : (ρ x).trace = 1) (i : Fin n) :
    bias Q ρ x i = ∑ y, sgn (x i) * sgn (y i) * (Q y * ρ x).trace.re := by
  have h1 := sum_trace_mul hQ hρ
  have h2 : bitError Q ρ x i =
      ∑ y, (if y i ≠ x i then (1 : ℝ) else 0) * (Q y * ρ x).trace.re := by
    simp only [bitError, ite_mul, one_mul, zero_mul]
  have h3 : ∀ y, sgn (x i) * sgn (y i) * (Q y * ρ x).trace.re = (Q y * ρ x).trace.re -
      2 * ((if y i ≠ x i then (1 : ℝ) else 0) * (Q y * ρ x).trace.re) := fun y => by
    rw [← one_sub_two_mul_ite (x i) (y i)]
    ring
  rw [bias, h2, Finset.sum_congr rfl fun y _ => h3 y, Finset.sum_sub_distrib, ← Finset.mul_sum, h1]

end C24
end
