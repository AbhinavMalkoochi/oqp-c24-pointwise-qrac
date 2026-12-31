import Wave2.RealPair

/-! Hilbert space inequalities for outcome probabilities. These use positivity
only. They apply to complex measurement effects with arbitrary off-diagonals. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24.Frontier
variable {D I : Type} [Fintype D] [DecidableEq D] {M : Op D}

def qf (M : Op D) (v : D → ℂ) := (M * pureV v).trace.re

lemma qf_pos (h : M.PosSemidef) (v : D → ℂ) : 0 ≤ qf M v :=
  trace_mul_nonneg h (pureV_psd v)

omit [DecidableEq D] in
lemma qf_scale (M : Op D) (v : D → ℂ) (r : ℝ) :
    qf M (r • v) = r^2 * qf M v := by
  rw [qf,qf,pureV_scale,Matrix.mul_smul,trace_smul,Complex.smul_re,smul_eq_mul]

omit [DecidableEq D] in
lemma qf_split (M : Op D) (u v : D → ℂ) (r : ℝ) :
    qf M (r • u - v) =
      r^2*qf M u + qf M v - r*(pair u (M *ᵥ v) + pair v (M *ᵥ u)) := by
  rw [qf,qf,qf,pair_trace,pair_trace,pair_trace,sub_eq_add_neg,
    mulVec_add,mulVec_smul,mulVec_neg]
  simp only [← neg_one_smul ℝ v,← neg_one_smul ℝ (M *ᵥ v),add_pair,pair_add,
    pair_scale,scale_pair]
  ring

lemma qf_sum (hm : M.PosSemidef) (S : Finset I) (v : I → D → ℂ) :
    qf M (∑ i ∈ S, v i) ≤ S.card * ∑ i ∈ S, qf M (v i) := by
  have h (i j : I) : pair (v i) (M *ᵥ v j) + pair (v j) (M *ᵥ v i) ≤
      qf M (v i) + qf M (v j) := by
    have he := qf_pos hm ((1:ℝ) • v i - v j)
    rw [qf_split] at he
    linarith only [he]
  have hs := sum_le_sum (s := S) fun i _ => sum_le_sum (s := S) fun j _ => h i j
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← Finset.mul_sum] at hs
  rw [sum_comm (f := fun i j => pair (v j) (M *ᵥ v i))] at hs
  rw [qf,pair_trace,Matrix.mulVec_sum,C24.sum_pair]
  simp_rw [pair_sum]
  linarith only [hs]

/-- A weighted completion of the square. The two dimension-dependent
conditions at a singleton output are scalar rational inequalities. -/
lemma singled_out (hm : M.PosSemidef) (u v : D → ℂ) {a c r b : ℝ}
    (hc : b < c) (hr : b*c*r^2 ≤ a*(c-b)) :
    b * qf M v ≤ a * qf M u + c * qf M (r • u - v) := by
  have hd : 0 < c-b := by linarith
  have h := qf_pos hm ((c*r) • u - (c-b) • v)
  rw [qf_split,qf_scale,mulVec_smul,pair_scale,scale_pair] at h
  rw [qf_split]
  apply le_of_mul_le_mul_left _ hd
  linarith only [h,mul_le_mul_of_nonneg_right hr (qf_pos hm u)]

end C24.Frontier
end
