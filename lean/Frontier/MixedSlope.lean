import Frontier.TwoCurves

/-! The choice φ = arccos(b)/3 gives a removable singularity in the ratio of
the word error to the separate error. Cancelling it gives the exact slope. -/
open Real Filter
open scoped Topology
noncomputable section
namespace C24
namespace Frontier.Two

def factor (c s : ℝ) := 2*(1+c)*c/(1+2*s*c) - 1
def denom (c s : ℝ) := c+s*(2*s*c/(1+2*s*c))
def slope (ε : ℝ) :=
  let φ := arccos (1-2*ε)/3
  let c := cos φ
  let s := sin φ
  (1+factor c s/(2*c+1)^2)/denom c s

lemma slope_limit : Tendsto slope (𝓝 0) (𝓝 (4/3)) := by
  have hc : ContinuousAt slope 0 := by
    unfold slope factor denom
    fun_prop (disch := norm_num)
  have he : slope 0 = 4/3 := by norm_num [slope,factor,denom]
  exact he ▸ hc.tendsto

lemma slope_identity {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε < 1/2) :
    1 - secondCurve (1-2*ε) (arccos (1-2*ε)/3) = 2*ε * slope ε := by
  let b := 1-2*ε
  let φ := arccos b/3
  let c := cos φ
  let s := sin φ
  have hb : 0 < b := by unfold b; linarith
  have hφ : φ ∈ Set.Icc 0 (arccos b) := by
    have h := arccos_nonneg b
    unfold φ
    constructor <;> linarith
  have hc : 0 < c := (angle_data hb hφ).2.1
  have hs : 0 ≤ s := (angle_data hb hφ).1
  have hd : 0 < denom c s := by unfold denom; positivity
  have h3 : 3*φ = arccos b := by unfold φ; ring
  have h2 : arccos b-φ = 2*φ := by linarith only [h3]
  have ht : 1 - b = (1-c)*(2*c+1)^2 := by
    have he := cos_three_mul φ
    rw [h3,cos_arccos (by linarith) (by unfold b; linarith)] at he
    unfold c
    linarith only [he]
  have hu : denom c s - 1 = (1-c)*factor c s := by
    have hz : s^2 + c^2 = 1 := sin_sq_add_cos_sq φ
    unfold denom factor
    field_simp
    linear_combination 2*c*hz
  have hi : secondCurve b φ = b/denom c s := by
    unfold secondCurve
    rw [h2,sin_two_mul]
    rfl
  change 1 - secondCurve b φ = 2*ε * ((1+factor c s/(2*c+1)^2)/denom c s)
  rw [hi,show 2*ε = 1-b by unfold b; ring,mul_div_assoc',
    show 1 - b/denom c s = (denom c s - b)/denom c s by rw [sub_div (denom c s) b,div_self hd.ne']]
  congr 1
  rw [ht,mul_add,mul_one,mul_assoc,mul_div_cancel₀ _ (by positivity : (2*c+1)^2 ≠ 0)]
  linarith only [hu,ht]

lemma near_zero {a : ℝ} (ha : a < 4/3) :
    ∃ δ > 0, ∀ ε : ℝ, 0 < ε → ε < δ → ε < 1/2 ∧ a < slope ε := by
  obtain ⟨d,hd,hd'⟩ := Metric.eventually_nhds_iff.mp (slope_limit.eventually_const_lt ha)
  refine ⟨min d (1/2),by positivity,fun ε he he' => ?_⟩
  obtain ⟨h1,h2⟩ := lt_min_iff.mp he'
  exact ⟨h2,hd' (by rwa [Real.dist_eq,sub_zero,abs_of_pos he])⟩

end Frontier.Two

/-- Every smaller slope holds on a punctured right neighborhood of zero.
The witnesses have binary projective single-bit decoders. -/
theorem n2_two_qubit_mixed_slope (a : ℝ) (ha : a < 4/3) :
    ∃ δ > 0, ∀ ε : ℝ, 0 < ε → ε < δ →
      ∃ ρ, IsQRAC 2 2 (1-ε) ρ ∧ IsProjectiveQRAC 2 2 (1-ε) ρ ∧
        ∀ Q, IsPOVM Q → ∃ x i, a*ε ≤ bitError Q ρ x i := by
  obtain ⟨d,hd,h⟩ := Frontier.Two.near_zero ha
  refine ⟨d,hd,fun ε he he' => ?_⟩
  obtain ⟨hl,hr⟩ := h ε he he'
  have hφ : arccos (1-2*ε)/3 ∈ Set.Icc 0 (arccos (1-2*ε)) := by
    have h0 := arccos_nonneg (1-2*ε)
    constructor <;> linarith
  obtain ⟨ρ,hρ,hj,hm⟩ := Frontier.Two.tilted
    (show 1-2*ε = 2*(1-ε)-1 by ring) (by linarith) (by linarith) hφ
  refine ⟨ρ,hρ,hj,fun Q hQ => ?_⟩
  obtain ⟨x,i,hi⟩ := hm Q hQ
  refine ⟨x,i,?_⟩
  rw [bias] at hi
  linarith only [hi,Frontier.Two.slope_identity he.le hl,mul_lt_mul_of_pos_left hr he]

end C24
end

