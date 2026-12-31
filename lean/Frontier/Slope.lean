import Frontier.Simplex
import Frontier.ShortCodes

/-! Classical mixing preserves a lower bound on the error-to-noise ratio
at every finite noise level below the starting point. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24
open Frontier

theorem mix_perfect_endpoint {n : ℕ} {δ ε E : ℝ} {ρ : W n → Op (W n)}
    (h : IsProjectivePureQRAC n n (1-δ) ρ)
    (hl : ∀ Q, IsPOVM Q → ∃ x i, E ≤ bitError Q ρ x i)
    (hε : 0 < ε) (he : ε ≤ δ) :
    ∃ S : W n → Op (W (n+1)), IsQRAC n (n+1) (1-ε) S ∧
      IsProjectiveQRAC n (n+1) (1-ε) S ∧
      ∀ Q, IsPOVM Q → ∃ x i, (E/δ)*ε ≤ bitError Q S x i := by
  let a := ε/δ
  have hd := hε.trans_le he
  have ha : 0 ≤ a := div_nonneg hε.le hd.le
  have ha' : a ≤ 1 := (div_le_one hd).mpr he
  have hsep : Sep True id ρ (fun _ _ => 2*(1-δ)-1) := by
    refine ⟨h.isQRAC.density,fun i => ?_⟩
    obtain ⟨M,hM,hi⟩ := h.decodable i
    refine ⟨M,hM.1,fun _ => hM,fun x => ?_⟩
    rw [id_eq,binary_score hM.1 (h.isQRAC.density x).2]
    linarith only [hi x]
  have hg := hsep.mix (Sep.classical id id id fun _ => rfl) ha ha'
  let R := fun x => mix a (ρ x) (compBasis (W n) x)
  have hR : Sep True id R (fun _ _ => 2*(1-ε)-1) := by
    apply hg.weaken id
    intro x i
    have hex : a*δ = ε := div_mul_cancel₀ _ hd.ne'
    linarith only [hex]
  have hc : Fintype.card (W n ⊕ W n) ≤ 2^(n+1) := by
    rw [Fintype.card_sum,card_words,pow_succ,Nat.mul_two]
  have hb (M : Test (W n) (W n ⊕ W n)) (hm : IsPOVM M) :
      ∃ x i, score x i M (R x) ≤ 1-2*((E/δ)*ε) := by
    obtain ⟨x,i,hi⟩ := hl _ hm.left
    refine ⟨x,i,?_⟩
    rw [show R x = mix a _ _ from rfl,score_mix,score_bias hm.left (h.isQRAC.density x).2,bias]
    have ht := score_le_one hm.right ((basis_povm (W n)).posSemidef x)
      (basis_state x).2 x i
    rw [show E/δ*ε = a*E by unfold a; ring]
    linarith only [mul_le_mul_of_nonneg_left hi ha,
      mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr ha')]
  obtain ⟨S,hS,hP,hq⟩ := hR.fit hc hb
  refine ⟨S,hS,hP trivial,fun Q hQ => ?_⟩
  obtain ⟨x,i,hi⟩ := hq Q hQ
  rw [bias] at hi
  exact ⟨x,i,by linarith only [hi]⟩

open Frontier.Simplex in
theorem fixed_n_slope_lower_bound (n : ℕ) (hn : 2 ≤ n) (ε : ℝ)
    (hε : 0 < ε) (he : ε ≤ 1 / (((n:ℝ)-1)^2+1)) :
    ∃ ρ : W n → Op (W (n+1)), IsQRAC n (n+1) (1-ε) ρ ∧
      IsProjectiveQRAC n (n+1) (1-ε) ρ ∧
      ∀ Q, IsPOVM Q → ∃ x i, ((((n:ℝ)-1)^2+1)/(2*((n:ℝ)-1)))*ε ≤ bitError Q ρ x i := by
  obtain ⟨ρ,hρ,hQ⟩ := endpoint hn
  have hd := dim_pos hn
  have hh : 1 / (2*dim n) / delta n = ((dim n)^2+1)/(2*dim n) := by
    unfold delta
    field_simp
  have H := mix_perfect_endpoint hρ hQ hε he
  rw [hh] at H
  exact H

lemma high_failure {n : ℕ} {p b q : ℝ} {ρ : W n → Op (W n)}
    (h : IsProjectivePureQRAC n n p ρ)
    (hl : ∀ Q, IsPOVM Q → ∃ x i, b ≤ bitError Q ρ x i)
    (hb : 2*(1-p) < b) (hp : p ≤ q) (hq : q < 1) :
    ¬ PointwiseConjectureAt n (n+1) q := by
  have hh : IsProjectivePureQRAC n n (1-(1-p)) ρ := by rwa [sub_sub_cancel]
  obtain ⟨S,hS,_,hQ⟩ := mix_perfect_endpoint hh hl (sub_pos.mpr hq) (by linarith)
  rw [sub_sub_cancel] at hS
  intro hc
  obtain ⟨Q,hq',he⟩ := hc S hS
  obtain ⟨x,i,hi⟩ := hQ Q hq'
  have ht : (2:ℝ) < b/(1-p) := (lt_div_iff₀ (by linarith)).mpr hb
  exact (mul_lt_mul_of_pos_right (show 2*q < b/(1-p) by linarith)
    (sub_pos.mpr hq)).not_ge (hi.trans (he x i))

theorem high_disproof_3 (p : ℝ) (hp : 49/53 ≤ p) (hq : p < 1) :
    ¬ PointwiseConjectureAt 3 4 p := by
  obtain ⟨ρ,hρ,hQ,hb,_⟩ := pure_projective_3_3
  exact high_failure hρ hQ hb hp hq

theorem high_disproof_4 (p : ℝ) (hp : 81/85 ≤ p) (hq : p < 1) :
    ¬ PointwiseConjectureAt 4 5 p := by
  obtain ⟨ρ,hρ,hQ,hb,_⟩ := pure_projective_4_4
  exact high_failure hρ hQ hb hp hq

end C24
end
