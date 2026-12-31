import Wave2.Hamming

/-! A quadratic cost bound for correcting all word-measurement marginals. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24

def residualK (n : ℕ) (p : ℝ) : ℝ := 4*n*(1-p)*(1+√(2*p))^2

variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ} {p : ℝ}
  {M : Test (W n) D} {A : Fin n → Op D} {R : W n → Op D}

lemma IsPOVM.marginal_herm (hm : IsPOVM M) (i : Fin n) : (marginal M i).IsHermitian :=
  pay_herm (fun y => (hm.posSemidef y).isHermitian) _

lemma IsPOVM.variance (hm : IsPOVM M) (i : Fin n) :
    (1 - marginal M i * marginal M i).PosSemidef := by
  let B := marginal M i
  let Z (y : W n) := sgn (y i) • (1 : Op D) - B
  have hz (y : W n) : (Z y).IsHermitian :=
    (hermScale isHermitian_one _).sub (hm.marginal_herm i)
  have hsum : ∑ y, Z y * M y * (Z y)ᴴ = 1 - B*B := by
    simp_rw [fun y => (hz y).eq]
    have he (y) : Z y * M y * Z y =
        M y - B*(sgn (y i) • M y) - (sgn (y i) • M y)*B + B*M y*B := by
      simp only [Z,sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
        Matrix.mul_one,smul_smul,sgn_mul_self,one_smul]
      abel
    simp only [he,sum_add_distrib,sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,hm.sum_eq_one,
      Matrix.mul_one]
    change 1 - B*B - B*B + B*B = _
    abel
  rw [← hsum]
  exact posSemidef_sum _ fun y _ => (hm.posSemidef y).mul_mul_conjTranspose_same (Z y)

def cost (X R : Op D) : ℝ := (X * X * R).trace.re

lemma cost_nonneg {X R : Op D} (hx : X.IsHermitian) (hr : R.PosSemidef) : 0 ≤ cost X R :=
  trace_mul_nonneg (hermSquare hx) hr

lemma cost_bit {X S : Op D} (hx : (1-X*X).PosSemidef)
    (hs : S.PosSemidef) (ht : S.trace = 1) (s : Bool) :
    cost (X - sgn s • 1) S ≤ 2*(1 - sgn s * (X*S).trace.re) := by
  have hh := trace_mul_nonneg hx hs
  rw [sub_mul,Matrix.one_mul,trace_sub,ht,Complex.sub_re,Complex.one_re] at hh
  simp only [cost,sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
    Matrix.mul_one,smul_smul,sgn_mul_self,one_smul,trace_sub,trace_smul,Complex.sub_re,
    Complex.smul_re,smul_eq_mul,ht,Complex.one_re]
  linarith

lemma cost_triangle {X Y S : Op D} (hx : X.IsHermitian) (hy : Y.IsHermitian)
    (hs : S.PosSemidef) (s : ℝ) :
    s * cost (X-Y) S ≤ s*(1+s)*cost X S + (1+s)*cost Y S := by
  have h := cost_nonneg ((hermScale hx s).add hy) hs
  simp only [cost,add_mul,mul_add,sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    trace_add,trace_sub,trace_smul,Complex.add_re,Complex.sub_re,Complex.smul_re,
    smul_eq_mul] at h ⊢
  linarith only [h]

def residual (A : Fin n → Op D) (M : Test (W n) D) (i : Fin n) := A i - marginal M i

def energy (X : Fin n → Op D) := ∑ i, X i * X i

omit [DecidableEq D] in
lemma energy_psd {X : Fin n → Op D} (hx : ∀ i, (X i).IsHermitian) :
    (energy X).PosSemidef :=
  posSemidef_sum univ fun i _ => hermSquare (hx i)

lemma Reflections.energy_le (ha : Reflections A R (2*p-1)) (hp : 1/2 ≤ p)
    (hm : IsPOVM M) (x : W n) (hb : (n:ℝ)*(2*p-1)^2 ≤ ∑ i, score x i M (R x)) :
    (energy (residual A M) * R x).trace.re ≤ residualK n p := by
  let s := √(2*p)
  have hs : 0 < s := Real.sqrt_pos.2 (by linarith)
  have hs2 : s^2 = 2*p := Real.sq_sqrt (by linarith)
  obtain ⟨hr,ht⟩ := ha.density x
  have hx (i) : cost (A i - sgn (x i) • 1) (R x) ≤ 4*(1-p) := by
    have hz : (1 - A i * A i).PosSemidef := by rw [ha.square,sub_self]; exact PosSemidef.zero
    exact (cost_bit hz hr ht (x i)).trans (by linarith [ha.bound i x])
  have hy (i) : cost (marginal M i - sgn (x i) • 1) (R x) ≤
      2*(1-score x i M (R x)) := cost_bit (hm.variance i) hr ht (x i)
  have hi (i) : s * cost (residual A M i) (R x) ≤
      s*(1+s)*(4*(1-p)) + (1+s)*(2*(1-score x i M (R x))) := by
    have hh := cost_triangle ((ha.herm i).sub (hermScale isHermitian_one (sgn (x i))))
      ((hm.marginal_herm i).sub (hermScale isHermitian_one (sgn (x i)))) hr s
    rw [sub_sub_sub_cancel_right] at hh
    exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left (hx i) (by positivity))
      (mul_le_mul_of_nonneg_left (hy i) (by positivity)))
  have hsum := sum_le_sum (s := univ) (fun i _ => hi i)
  simp only [← Finset.mul_sum,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one] at hsum
  rw [energy,Finset.sum_mul,trace_sum,Complex.re_sum]
  apply le_of_mul_le_mul_left _ hs
  apply hsum.trans
  have hmain := mul_le_mul_of_nonneg_left hb (show 0 ≤ (1+s)*2 by positivity)
  change _ ≤ s * (4*n*(1-p)*(1+s)^2)
  have he : (n:ℝ) * (s*(1+s)*(4*(1-p))) + (1+s)*(2*((n:ℝ) - n*(2*p-1)^2)) =
      s * (4*n*(1-p)*(1+s)^2) := by
    linear_combination -4 * (n:ℝ) * (1-p)*(1+s)*hs2
  linarith only [he,hmain]

end C24
end
