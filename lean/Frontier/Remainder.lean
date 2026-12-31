import Frontier.Separation

/-! Explicit remainders at zero. Both sides are uniform in the memory size.
The mixed lower bound uses the interior angle arccos(b)/3. -/
open Real
noncomputable section
namespace C24
namespace Frontier.Two

lemma factor_lower {t c s : ℝ} (ht' : t ≤ 1/100)
    (hc : 1-2*t ≤ c) (hc' : c ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 2*t) :
    3-28*t ≤ factor c s := by
  have hc0 : 0 ≤ c := by linarith
  have hl : 1+2*s*c ≤ 1+4*t := by
    linarith only [hs',mul_le_mul_of_nonneg_left hc' hs]
  rw [factor,le_sub_iff_add_le,le_div_iff₀ (by positivity)]
  have ha := mul_le_mul_of_nonneg_left hl (show 0 ≤ 3-28*t+1 by linarith)
  have hb := mul_le_mul (add_le_add_right hc 1) hc (by linarith) (by linarith)
  linarith only [ha,hb,sq_nonneg t]

lemma ratio_lower {t c s : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/100)
    (hc : 1-2*t ≤ c) (hc' : c ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 2*t) :
    4/3-6*t ≤ (1+factor c s/(2*c+1)^2)/denom c s := by
  have hc0 : 0 < c := by linarith
  have he : 2*s*c/(1+2*s*c) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hd : denom c s ≤ 1+2*t := by
    unfold denom
    linarith only [hc',hs',mul_le_mul_of_nonneg_left he hs]
  have hf := factor_lower ht' hc hc' hs hs'
  have hr : (3-28*t)/9 ≤ factor c s/(2*c+1)^2 :=
    div_le_div₀ (by linarith) hf
      (by positivity) (by nlinarith)
  rw [le_div_iff₀ (by unfold denom; positivity)]
  linarith only [hr,ht,sq_nonneg t,
    mul_le_mul_of_nonneg_left hd (by linarith : 0 ≤ 4/3-6*t)]

lemma slope_lower {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/10000) :
    4/3 - 6*√ε ≤ slope ε := by
  let b := 1-2*ε
  let φ := arccos b / 3
  have hb : 0 < b := by unfold b; linarith
  have hu : b ≤ 1 := by unfold b; linarith
  have ha : φ ∈ Set.Icc 0 (arccos b) := by
    have h := arccos_nonneg b
    unfold φ
    constructor <;> linarith
  have hc := cos_le_cos_of_nonneg_of_le_pi ha.1 (arccos_le_pi b) ha.2
  rw [cos_arccos (by linarith) hu] at hc
  have ht : √ε ≤ 1/100 := sqrt_le_iff.mpr ⟨by norm_num,by norm_num; exact he'⟩
  have ht' := sq_sqrt he.le
  have hs : sin φ ≤ 2*√ε := by
    apply le_of_sq_le_sq _ (by positivity)
    have hj := pow_le_pow_left₀ hb.le hc 2
    unfold b at hj
    linarith only [hj,sin_sq_add_cos_sq φ,ht',sq_nonneg ε]
  have hh : ε ≤ √ε := by nlinarith only [ht,ht',sqrt_nonneg ε]
  exact ratio_lower (sqrt_nonneg ε) ht ((show 1-2*√ε ≤ b by unfold b; linarith).trans hc)
    (cos_le_one φ) (angle_data hb ha).1 hs

end Frontier.Two

namespace Frontier.PurePair

lemma coefficient_upper {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/1000000000000) :
    coefficient ε ≤ 5/4 + 20000*√ε := by
  let t := √ε
  have h0 : 0 ≤ t := sqrt_nonneg ε
  have ht : t ≤ 1/1000000 := sqrt_le_iff.mpr ⟨by norm_num,by norm_num; exact he'⟩
  have hs : scale ε ≤ 2*t := by
    change (1+t)*t ≤ _
    nlinarith only [h0,ht]
  have hs' := scale_pos he
  have sq : t^2 ≤ t/1000000 := by linarith only [mul_le_mul_of_nonneg_right ht h0]
  have hA : allowance (scale ε) ≤ 5/4+19000*t := by
    unfold allowance
    linarith only [hs,h0,sq,pow_le_pow_left₀ hs'.le hs 2]
  have hB : (1+t)^2 ≤ 1+3*t := by linarith only [h0,sq]
  exact (mul_le_mul hA hB (sq_nonneg _) (by positivity)).trans
    (show (5/4+19000*t)*(1+3*t) ≤ 5/4+20000*t by linarith only [h0,sq])

end Frontier.PurePair

/-- Finite estimates with explicit constants in the order ε^(3/2) terms. -/
theorem n2_separation_remainders (ε : ℝ) (he : 0 < ε) (he' : ε ≤ 1/1000000000000) :
    (∀ (m : ℕ) ρ, IsPureQRAC 2 m (1-ε) ρ → ∃ Q, IsProjectivePOVM Q ∧
      ∀ x i, bitError Q ρ x i ≤ (5/4+20000*√ε)*ε) ∧
    (∃ ρ, IsQRAC 2 2 (1-ε) ρ ∧ IsProjectiveQRAC 2 2 (1-ε) ρ ∧
      ∀ Q, IsPOVM Q → ∃ x i, (4/3-6*√ε)*ε ≤ bitError Q ρ x i) := by
  constructor
  · intro m ρ hρ
    obtain ⟨Q,hQ,h⟩ := Frontier.PurePair.finite he (Frontier.PurePair.tiny he he').1 hρ
    have hc := Frontier.PurePair.coefficient_upper he he'
    exact ⟨Q,hQ,fun x i => (h x i).trans (mul_le_mul_of_nonneg_right hc he.le)⟩
  · have hφ : arccos (1-2*ε)/3 ∈ Set.Icc 0 (arccos (1-2*ε)) := by
      have h0 := arccos_nonneg (1-2*ε)
      constructor <;> linarith
    obtain ⟨ρ,hρ,hj,hm⟩ := Frontier.Two.tilted
      (show 1-2*ε = 2*(1-ε)-1 by ring) (by linarith) (by linarith) hφ
    refine ⟨ρ,hρ,hj,fun Q hQ => ?_⟩
    obtain ⟨x,i,hi⟩ := hm Q hQ
    refine ⟨x,i,?_⟩
    have hl := Frontier.Two.slope_lower he (by linarith)
    rw [bias] at hi
    linarith only [hi,Frontier.Two.slope_identity he.le (by linarith),mul_le_mul_of_nonneg_left hl he.le]

/-- A common explicit radius for both halves of the separation. -/
theorem n2_explicit_strict_separation (ε : ℝ) (he : 0 < ε) (he' : ε ≤ 1/1000000000000) :
    (∀ (m : ℕ) ρ, IsPureQRAC 2 m (1-ε) ρ → ∃ Q, IsProjectivePOVM Q ∧
      ∀ x i, bitError Q ρ x i ≤ (5/4+1/48)*ε) ∧
    (∃ ρ, IsQRAC 2 2 (1-ε) ρ ∧ IsProjectiveQRAC 2 2 (1-ε) ρ ∧
      ∀ Q, IsPOVM Q → ∃ x i, (4/3-1/48)*ε ≤ bitError Q ρ x i) := by
  obtain ⟨hp,ρ,hρ,hj,hm⟩ := n2_separation_remainders ε he he'
  have ht : √ε ≤ 1/1000000 := sqrt_le_iff.mpr ⟨by norm_num,by norm_num; exact he'⟩
  refine ⟨fun m σ hσ => ?_,ρ,hρ,hj,fun Q hQ => ?_⟩
  · obtain ⟨Q,hQ,h⟩ := hp m σ hσ
    exact ⟨Q,hQ,fun x i => (h x i).trans (mul_le_mul_of_nonneg_right (by linarith) he.le)⟩
  · obtain ⟨x,i,h⟩ := hm Q hQ
    exact ⟨x,i,(mul_le_mul_of_nonneg_right (by linarith) he.le).trans h⟩

end C24
end
