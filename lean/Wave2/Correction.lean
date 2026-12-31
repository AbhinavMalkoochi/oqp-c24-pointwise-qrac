import Wave2.Residual

/-! The signed square measurement. Its first moments cancel the old marginals
and its zeroth moment is the positive matrix normalized by the filter. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24

variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ} {u : ℝ}
  {M : Test (W n) D} {A X : Fin n → Op D}

def signSum (X : Fin n → Op D) (y : W n) : Op D := ∑ i, sgn (y i) • X i

omit [DecidableEq D] [Fintype D] in
lemma signSum_first (X : Fin n → Op D) (i : Fin n) :
    ∑ y : W n, sgn (y i) • signSum X y = ((2:ℝ)^n) • X i := by
  simp only [signSum,Finset.smul_sum,smul_smul]
  rw [sum_comm]
  simp only [← Finset.sum_smul,sum_sgn_mul_sgn_n,ite_smul,zero_smul,sum_ite_eq,mem_univ,ite_true]

omit [DecidableEq D] [Fintype D] in
lemma signSum_zero (X : Fin n → Op D) :
    ∑ y : W n, signSum X y = 0 := by
  unfold signSum
  rw [sum_comm]
  simp only [← Finset.sum_smul,sum_sgn_n,zero_smul,sum_const_zero]

omit [DecidableEq D] in
lemma signSum_second (X : Fin n → Op D) :
    ∑ y : W n, signSum X y * signSum X y = ((2:ℝ)^n) • energy X := by
  have he (y : W n) : signSum X y * signSum X y =
      ∑ i, (sgn (y i) • signSum X y) * X i := by
    conv_lhs => rhs; unfold signSum
    simp only [Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul]
  simp_rw [he]
  rw [sum_comm]
  simp only [← Finset.sum_mul,signSum_first]
  simp only [Matrix.smul_mul,energy,Finset.smul_sum]

omit [DecidableEq D] in
lemma signSum_third (X : Fin n → Op D) (i : Fin n) :
    ∑ y : W n, sgn (y i) • (signSum X y * signSum X y) = 0 := by
  let e : Equiv.Perm (W n) := Function.Involutive.toPerm (fun y j => !(y j))
    (by intro y; funext j; simp)
  have he (y : W n) : signSum X (e y) = -signSum X y := by
    change signSum X (fun j => !(y j)) = _
    simp [signSum]
  have hh := Equiv.sum_comp e (fun y => sgn (y i) • (signSum X y * signSum X y))
  have hs (y : W n) : sgn (e y i) = -sgn (y i) := sgn_not _
  simp only [he,hs,neg_mul_neg,neg_smul,sum_neg_distrib] at hh
  ext i j
  have h := congrArg (fun A => A i j) hh
  simp only [Matrix.neg_apply] at h
  exact neg_eq_self.mp h

def sqTest (X : Fin n → Op D) (u : ℝ) (y : W n) :=
  ((2:ℝ)^n)⁻¹ • ((1 + u • signSum X y) * (1 + u • signSum X y))

lemma sqTest_expand (X : Fin n → Op D) (u : ℝ) (y : W n) :
    sqTest X u y = ((2:ℝ)^n)⁻¹ • (1 + (2*u) • signSum X y +
      u^2 • (signSum X y * signSum X y)) := by
  unfold sqTest
  rw [add_mul,Matrix.one_mul,mul_add,Matrix.mul_one,smul_mul_smul_comm]
  module

lemma sqTest_sum (X : Fin n → Op D) (u : ℝ) :
    ∑ y, sqTest X u y = 1 + u^2 • energy X := by
  simp only [sqTest_expand,← Finset.smul_sum,sum_add_distrib,signSum_zero,smul_zero,add_zero,
    signSum_second,sum_const,card_univ,card_words,← Nat.cast_smul_eq_nsmul ℝ]
  push_cast
  rw [smul_comm (u^2),← smul_add,inv_smul_smul₀ (by positivity)]

lemma sqTest_marginal (X : Fin n → Op D) (u : ℝ) (i : Fin n) :
    marginal (sqTest X u) i = (2*u) • X i := by
  have he (y : W n) :
      sgn (y i) • sqTest X u y = ((2:ℝ)^n)⁻¹ •
      (sgn (y i) • (1 : Op D) + (2*u) • (sgn (y i) • signSum X y) +
        u^2 • (sgn (y i) • (signSum X y * signSum X y))) := by
    rw [sqTest_expand]
    module
  simp only [marginal,pay,he,← Finset.smul_sum,← Finset.sum_smul,sum_add_distrib,sum_sgn_n,zero_smul,
    signSum_first,signSum_third,smul_zero,zero_add,add_zero]
  rw [smul_comm (2*u),inv_smul_smul₀ (by positivity)]

def raw (A : Fin n → Op D) (M : Test (W n) D) (u : ℝ) (y : W n) :=
  sqTest (residual A M) u y + (2*u) • M y

lemma raw_psd (ha : ∀ i, (A i).IsHermitian) (hm : IsPOVM M) (hu : 0 ≤ u) (y : W n) :
    (raw A M u y).PosSemidef := by
  have hh : (signSum (residual A M) y).IsHermitian :=
    hermSum fun i _ => hermScale ((ha i).sub (hm.marginal_herm i)) _
  exact ((hermSquare (isHermitian_one.add (hermScale hh u))).smul (by positivity)).add
    ((hm.posSemidef y).smul (by positivity))

lemma raw_sum (A : Fin n → Op D) (hm : IsPOVM M) (u : ℝ) :
    ∑ y, raw A M u y = (1+2*u) • (1 : Op D) + u^2 • energy (residual A M) := by
  unfold raw
  rw [sum_add_distrib,sqTest_sum,← Finset.smul_sum,hm.sum_eq_one]
  module

lemma raw_marginal (A : Fin n → Op D) (M : Test (W n) D) (u : ℝ) (i : Fin n) :
    marginal (raw A M u) i = (2*u) • A i := by
  have he : marginal (raw A M u) i = marginal (sqTest (residual A M) u) i +
      (2*u) • marginal M i := by
    simp only [raw,marginal,pay,smul_add,sum_add_distrib,Finset.smul_sum,smul_comm (sgn _)]
  rw [he,sqTest_marginal,residual]
  module

end C24
end
