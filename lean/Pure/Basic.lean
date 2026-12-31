import Pure.Kuprel
set_option linter.unusedSectionVars false

/-! Finite ensembles are matrices whose columns are the messages. -/
open Matrix
open scoped ComplexOrder
noncomputable section
namespace C24
abbrev W (n : ℕ) := Fin n → Bool
abbrev Op (D : Type) := Matrix D D ℂ
abbrev Bank (D Z : Type) := Matrix D Z ℂ
abbrev Test (Y D : Type) := Y → Op D
variable {D E Z Y T : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  [Fintype Y] [Fintype Z] [Fintype T]

def ket (V : Bank D Z) (z : Z) : Op D := vecMulVec (V.col z) (star (V.col z))
def UnitBank (V : Bank D Z) := ∀ z, (ket V z).trace = 1
def avg (V : Bank D Z) : Op D := V * Vᴴ

@[simp] lemma ket_apply (V : Bank D Z) (z : Z) (a b : D) :
    ket V z a b = V a z * star (V b z) := rfl

lemma ket_psd (V : Bank D Z) (z : Z) : (ket V z).PosSemidef :=
  posSemidef_vecMulVec_self_star _

lemma avg_eq (V : Bank D Z) : avg V = ∑ z, ket V z := by
  ext i j
  simp [avg, Matrix.mul_apply, Matrix.sum_apply]

lemma ket_mul (U : Bank E D) (V : Bank D Z) (z : Z) :
    ket (U * V) z = U * ket V z * Uᴴ := by
  ext i j
  simp only [ket_apply, Matrix.mul_apply, conjTranspose_apply, star_sum, star_mul, Finset.sum_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma avg_mul (U : Bank E D) (V : Bank D Z) :
    avg (U * V) = U * avg V * Uᴴ := by
  simp only [avg, conjTranspose_mul, Matrix.mul_assoc]

lemma UnitBank.mul {U : Bank E D} {V : Bank D Z} (h : UnitBank V) (hu : Uᴴ * U = 1) :
    UnitBank (U * V) := by
  intro z
  rw [ket_mul, trace_mul_comm, ← Matrix.mul_assoc, hu, Matrix.one_mul, h]

def pay (M : Test Y D) (f : Y → ℝ) : Op D := ∑ y, f y • M y
def ev (M : Test Y D) (R : Op D) (f : Y → ℝ) : ℝ := (pay M f * R).trace.re

lemma ev_sum (M : Test Y D) (R : Op D) (f : Y → ℝ) :
    ev M R f = ∑ y, f y * (M y * R).trace.re := by
  simp only [ev, pay, Finset.sum_mul, Matrix.smul_mul, trace_sum, trace_smul, Complex.re_sum,
    Complex.smul_re, smul_eq_mul]

lemma ev_const (M : Test Y D) (hM : IsPOVM M) {R : Op D} (hr : R.trace = 1) (a : ℝ) :
    ev M R (fun _ => a) = a := by
  rw [ev_sum, ← Finset.mul_sum, sum_trace_mul hM.sum_eq_one hr, mul_one]

lemma ev_bound {M : Test Y D} (hm : IsPOVM M) {R : Op D} (hr : R.PosSemidef)
    (f : Y → ℝ) (hf : ∀ y, f y ≤ 1) : ev M R f ≤ R.trace.re := by
  rw [ev_sum]
  calc
    _ ≤ ∑ y, (M y * R).trace.re := Finset.sum_le_sum fun y _ =>
      mul_le_of_le_one_left (trace_mul_nonneg (hm.posSemidef y) hr) (hf y)
    _ = _ := by rw [← Complex.re_sum, ← trace_sum, ← Finset.sum_mul, hm.sum_eq_one, Matrix.one_mul]

lemma ev_avg (M : Test Y D) (V : Bank D Z) (f : Y → ℝ) :
    ev M (avg V) f = ∑ z, ev M (ket V z) f := by
  simp only [ev, avg_eq, Finset.mul_sum, trace_sum, Complex.re_sum]

def send [DecidableEq T] (M : Test Y D) (g : Y → T) : Test T D :=
  fun t => ∑ y, if g y = t then M y else 0

lemma IsPOVM.send [DecidableEq T] {M : Test Y D} (h : IsPOVM M) (g : Y → T) :
    IsPOVM (C24.send M g) where
  posSemidef t := by
    apply posSemidef_sum
    intro y _
    split
    · exact h.posSemidef y
    · exact PosSemidef.zero
  sum_eq_one := by
    unfold C24.send
    rw [Finset.sum_comm]
    simpa using h.sum_eq_one

lemma ev_send [DecidableEq T] (M : Test Y D) (g : Y → T) (R : Op D) (f : T → ℝ) :
    ev (send M g) R f = ev M R (fun y => f (g y)) := by
  have h : pay (send M g) f = pay M (fun y => f (g y)) := by
    unfold pay send
    simp only [Finset.smul_sum]
    rw [Finset.sum_comm]
    simp [smul_ite]
  rw [ev, h, ev]

def repeatTest (T : Type) [Fintype T] (M : Test Y D) : Test (Y × T) D :=
  fun y => (Fintype.card T : ℝ)⁻¹ • M y.1

lemma IsPOVM.repeatTest (T : Type) [Fintype T] [Nonempty T]
    {M : Test Y D} (h : IsPOVM M) : IsPOVM (C24.repeatTest T M) where
  posSemidef y := (h.posSemidef y.1).smul (by positivity)
  sum_eq_one := by
    have ht : (Fintype.card T : ℝ) ≠ 0 := by positivity
    simp only [C24.repeatTest, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ ht, one_smul, h.sum_eq_one]

lemma ev_repeat [Nonempty T] (M : Test Y D) (R : Op D) (f : Y → ℝ) :
    ev (repeatTest T M) R (fun y => f y.1) = ev M R f := by
  have ht : (Fintype.card T : ℝ) ≠ 0 := by positivity
  simp only [ev, pay, repeatTest, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_comm (f _) _, ← mul_assoc,
    mul_inv_cancel₀ ht, one_mul]

lemma ev_repeat_aux (M : Test Y D) (R : Op D) (f : T → ℝ) :
    ev (repeatTest T M) R (fun y => f y.2) = (∑ t, f t) * (Fintype.card T : ℝ)⁻¹ *
      ((∑ y, M y) * R).trace.re := by
  simp only [ev, pay, repeatTest, Fintype.sum_prod_type, ← Finset.sum_smul, smul_smul,
    ← Finset.smul_sum, Matrix.smul_mul, trace_smul, Complex.smul_re, smul_eq_mul, ← Finset.sum_mul]

def pull (U : Bank E D) (M : Test Y E) : Test Y D := fun y => Uᴴ * M y * U

lemma IsPOVM.pull {U : Bank E D} {M : Test Y E} (h : IsPOVM M) (hu : Uᴴ * U = 1) :
    IsPOVM (C24.pull U M) where
  posSemidef y := (h.posSemidef y).conjTranspose_mul_mul_same U
  sum_eq_one := by
    unfold C24.pull
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, h.sum_eq_one, Matrix.mul_one, hu]

lemma ev_pull (U : Bank E D) (M : Test Y E) (R : Op D) (f : Y → ℝ) :
    ev (pull U M) R f = ev M (U * R * Uᴴ) f := by
  simp only [ev_sum, pull, Matrix.mul_assoc]
  apply Finset.sum_congr rfl
  intro y _
  rw [trace_mul_comm Uᴴ, Matrix.mul_assoc, Matrix.mul_assoc]

def joinM (M : Test Y D) (N : Test Y E) : Test Y (D ⊕ E) :=
  fun y => fromBlocks (M y) 0 0 (N y)

lemma IsPOVM.joinM {M : Test Y D} {N : Test Y E} (h : IsPOVM M) (g : IsPOVM N) :
    IsPOVM (C24.joinM M N) where
  posSemidef y := fromBlocks_posSemidef (h.posSemidef y) (g.posSemidef y)
  sum_eq_one := by
    rw [show ∑ y, C24.joinM M N y = _ from sum_fromBlocks M N, h.sum_eq_one, g.sum_eq_one]
    ext (i|i) (j|j) <;> simp [Matrix.one_apply]

lemma ev_blocks (M : Test Y (D ⊕ E)) (R : Op D) (S : Op E) (f : Y → ℝ) :
    ev M (fromBlocks R 0 0 S) f =
      ev (fun y => (M y).toBlocks₁₁) R f + ev (fun y => (M y).toBlocks₂₂) S f := by
  simp only [ev_sum, trace_mul_fromBlocks, Complex.add_re, mul_add, Finset.sum_add_distrib]

lemma ev_join (M : Test Y D) (N : Test Y E) (R : Op D) (S : Op E)
    (A : Bank D E) (B : Bank E D) (f : Y → ℝ) :
    ev (joinM M N) (fromBlocks R A B S) f = ev M R f + ev N S f := by
  simp only [ev_sum, joinM, fromBlocks_multiply, trace_fromBlocks, Matrix.zero_mul, zero_add,
    add_zero, Complex.add_re, mul_add, Finset.sum_add_distrib]

lemma ev_smul (M : Test Y D) (R : Op D) (f : Y → ℝ) (a : ℝ) :
    ev M (a • R) f = a * ev M R f := by
  simp only [ev, Matrix.mul_smul, trace_smul, Complex.smul_re, smul_eq_mul]

lemma ket_cat (V : Bank D Z) (U : Bank E Z) (z : Z) :
    ket (fromRows V U) z = fromBlocks (ket V z) (vecMulVec (V.col z) (star (U.col z)))
      (vecMulVec (U.col z) (star (V.col z))) (ket U z) := by
  ext (i|i) (j|j) <;> rfl

lemma ket_scale (V : Bank D Z) (z : Z) {a : ℝ} (ha : 0 ≤ a) :
    ket (√a • V) z = a • ket V z := by
  ext i j
  simp only [ket_apply, Matrix.smul_apply, star_smul, star_trivial, smul_mul_smul_comm,
    Real.mul_self_sqrt ha]

lemma IsPOVM.left {M : Test Y (D ⊕ E)} (h : IsPOVM M) :
    IsPOVM (fun y => (M y).toBlocks₁₁) where
  posSemidef y := (h.posSemidef y).submatrix Sum.inl
  sum_eq_one := by
    ext i j
    simpa [Matrix.sum_apply, Matrix.one_apply, toBlocks₁₁] using
      congrArg (fun A => A (.inl i) (.inl j)) h.sum_eq_one

lemma IsPOVM.right {M : Test Y (D ⊕ E)} (h : IsPOVM M) :
    IsPOVM (fun y => (M y).toBlocks₂₂) where
  posSemidef y := (h.posSemidef y).submatrix Sum.inr
  sum_eq_one := by
    ext i j
    simpa [Matrix.sum_apply, Matrix.one_apply, toBlocks₂₂] using
      congrArg (fun A => A (.inr i) (.inr j)) h.sum_eq_one

end C24
end
