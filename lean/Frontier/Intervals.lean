import Frontier.FourDual

/-! Two affine mixtures of the four-bit endpoint. The strictly projective
endpoint uses a two-dimensional coin in the matched-edge summand. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24
namespace Frontier.Four
variable {D : Type} [Fintype D] [DecidableEq D] {P : Prop}
def endpoint (C : Coin P D) (u : X) := mix (2/5) (flag C u) (face u)

lemma endpoint_sep (C : Coin P D) : Sep P word (endpoint C) (fun _ _ => 3/5) := by
  apply ((flag_sep C).mix face_sep (a := 2/5) (by norm_num) (by norm_num)).weaken id
  intro u i
  split <;> norm_num

lemma endpoint_cap (C : Coin P D) : cap (endpoint C) (√3/5) :=
  ((flag_cap C).mix face_cap (a := 2/5) (by norm_num) (by norm_num)).mono (by linarith)

lemma sqrt_strict : √(3:ℝ) < 7/4 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

lemma low {b : ℝ} (hb : 1/2 < b) (hb' : b ≤ 3/5) :
    ¬ PointwiseConjectureAt 4 5 ((1+b)/2) := by
  obtain ⟨G,hG⟩ := exists_clifford_n (n := 4) (by decide)
  let a := 10*b-5
  have ha : 0 ≤ a := by unfold a; linarith
  have ha' : a ≤ 1 := by unfold a; linarith
  have hs := (endpoint_sep smallCoin).mix (balanced_sep hG) ha ha'
  have hcap := (endpoint_cap smallCoin).mix (balanced_cap hG) ha ha'
  have he : a*(3/5) + (1-a)*(1/2) = b := by unfold a; ring
  simp only [he] at hs
  obtain ⟨ρ,hρ,_,hQ⟩ := hcap.fit hs (m := 5) (by norm_num [Face,F,Four.J])
  refine mixed_refutation hρ hQ ?_
  have h : 0 < (b-1/2)*(b-(2*√3-3)) :=
    mul_pos (by linarith) (by linarith [sqrt_strict])
  unfold a
  linarith only [h]

lemma high {b : ℝ} (hb : 3/5 < b) (hb' : b < (3-√3)/2) :
    ¬ PointwiseConjectureAt 4 6 ((1+b)/2) := by
  let a := 5/2*(1-b)
  have h1 : b < 1 := by
    have h3 : 1 < √(3:ℝ) := by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num),Real.sqrt_nonneg 3]
    linarith
  have ha : 0 ≤ a := by unfold a; linarith
  have ha' : a ≤ 1 := by unfold a; linarith
  have hs := (endpoint_sep smallCoin).mix (Sep.classical word word id (fun _ => rfl)) ha ha'
  have hcap := (endpoint_cap smallCoin).mix classical_cap ha ha'
  have he : a*(3/5) + (1-a)*1 = b := by unfold a; ring
  simp only [he] at hs
  obtain ⟨ρ,hρ,_,hQ⟩ := hcap.fit hs (m := 6) (by norm_num [Face,F,J,W])
  refine mixed_refutation hρ hQ ?_
  have h := mul_pos (sub_pos.mpr h1) (sub_pos.mpr hb')
  unfold a
  linarith only [h]

end Frontier.Four
open Frontier Frontier.Four

theorem projective_4_5_p45 :
    ∃ ρ : W 4 → Op (W 5), IsQRAC 4 5 (4/5) ρ ∧ IsProjectiveQRAC 4 5 (4/5) ρ ∧
      (∀ Q, IsPOVM Q → ∃ x i, bias Q ρ x i ≤ √3/5) ∧ √(3:ℝ)/5 < 9/25 := by
  obtain ⟨ρ,hρ,hP,hQ⟩ := (endpoint_cap sharpCoin).fit (endpoint_sep sharpCoin)
    (m := 5) (by norm_num [Face,F,Four.J])
  rw [show (1+3/5:ℝ)/2 = 4/5 by norm_num] at hρ hP
  exact ⟨ρ,hρ,hP trivial,hQ,by linarith [sqrt_strict]⟩

theorem n4_disproof_interval :
    (∀ p : ℝ, 3/4 < p → p ≤ 4/5 → ¬ PointwiseConjectureAt 4 5 p) ∧
    (∀ p : ℝ, 4/5 < p → p < (5-√3)/4 → ¬ PointwiseConjectureAt 4 6 p) := by
  constructor
  · intro p hp hq
    have h := low (b := 2*p-1) (by linarith) (by linarith)
    rwa [show (1+(2*p-1))/2 = p by ring] at h
  · intro p hp hq
    have h := high (b := 2*p-1) (by linarith) (by linarith)
    rwa [show (1+(2*p-1))/2 = p by ring] at h

end C24
end
