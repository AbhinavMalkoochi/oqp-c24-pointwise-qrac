import Frontier.FrameReadout

/-! Dimension-independent finite error estimate. The displayed coefficient
is continuous at zero and has value 5/4 there. -/
open Matrix Finset Filter
open scoped ComplexOrder Matrix.Norms.L2Operator Topology
noncomputable section
namespace C24
namespace Frontier.PurePair
open Allocation

def allowance (t : ℝ) := 5/4 + 9216*t + 165888*t^2
def coefficient (ε : ℝ) := allowance (scale ε) * (1+√ε)^2

lemma entry_bound {L B : Op Vtx} {t : ℝ}
    (h : ‖L-(1+B)‖ ≤ 288*t^2) (hb : ‖B‖ ≤ 8*t)
    (x y : Vtx) (hxy : y ≠ x) :
    ‖L y x‖^2 ≤ ‖B y x‖^2 + 4608*t^3 + 82944*t^4 := by
  have he := (norm_apply_le_l2_opNorm (L-(1+B)) y x).trans h
  simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.one_apply_ne hxy,zero_add] at he
  have ha := (norm_apply_le_l2_opNorm B y x).trans hb
  have hl : ‖L y x‖ ≤ 288*t^2 + ‖B y x‖ :=
    (norm_le_norm_sub_add _ _).trans (add_le_add_left he _)
  linarith only [pow_le_pow_left₀ (norm_nonneg _) hl 2,
    mul_le_mul_of_nonneg_right ha (sq_nonneg t)]

lemma finite {m : ℕ} {ε : ℝ} (he : 0 < ε) (ht : scale ε ≤ 1/32)
    {ρ : W 2 → Op (W m)} (hρ : IsPureQRAC 2 m (1-ε) ρ) :
    ∃ Q, IsProjectivePOVM Q ∧ ∀ x i, bitError Q ρ x i ≤ coefficient ε * ε := by
  obtain ⟨V,hV,h⟩ := inputs hρ
  obtain ⟨g⟩ := h.gram
  obtain ⟨B,he',hb,hb'⟩ := g.split he
  obtain ⟨T,L,hi,hl,hl'⟩ := amplitude V he' hb ht
  have heq : ρ = fun y => ket (T*L) (words.symm y) := by
    rw [hl]
    exact funext fun y => (congrArg ρ (words.apply_symm_apply y)).symm.trans (hV _)
  refine ⟨_,word_pvm hi,fun y i => ?_⟩
  obtain ⟨x,rfl⟩ := words.surjective y
  rw [heq,show words x=word x from rfl,read_error hi]
  have ha := entry_bound hl' hb x _ (opp_ne x)
  have hc := entry_bound hl' hb x _ (adj_ne i x)
  have hs : coefficient ε * ε = allowance (scale ε)*(scale ε)^2 := by
    rw [coefficient,mul_assoc,show (scale ε)^2 = (1+√ε)^2*ε by
      rw [scale,mul_pow,Real.sq_sqrt he.le]]
  rw [hs,allowance]
  linarith only [ha,hc,hb' i x]

lemma coefficient_limit : Tendsto coefficient (𝓝 0) (𝓝 (5/4)) := by
  have hc : ContinuousAt coefficient 0 := by unfold coefficient allowance scale; fun_prop
  have he : coefficient 0 = 5/4 := by norm_num [coefficient,allowance,scale]
  exact he ▸ hc.tendsto

lemma tiny {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/1000000000000) :
    scale ε ≤ 1/32 ∧ coefficient ε ≤ 5/4 + 1/48 := by
  have hu : √ε ≤ 1/1000000 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num; exact he'⟩
  have ht : scale ε ≤ 1/500000 := by
    unfold scale
    exact (mul_le_mul (add_le_add_right hu 1) hu (by positivity) (by norm_num)).trans (by norm_num)
  have ht' := scale_pos he
  have ha : allowance (scale ε) ≤ allowance (1/500000) := by
    unfold allowance
    linarith only [ht,pow_le_pow_left₀ ht'.le ht 2]
  have hb := pow_le_pow_left₀ (by positivity) (add_le_add_right hu 1) 2
  refine ⟨ht.trans (by norm_num),?_⟩
  exact (mul_le_mul ha hb (by positivity) (by norm_num [allowance])).trans (by norm_num [allowance])

end Frontier.PurePair

/-- An explicit uniform radius for the pure half of the strict separation.
The output measurement can itself be chosen projective. -/
theorem n2_pure_finite_bound (ε : ℝ) (he : 0 < ε) (he' : ε ≤ 1/1000000000000)
    (m : ℕ) (ρ : W 2 → Op (W m)) (hρ : IsPureQRAC 2 m (1-ε) ρ) :
    ∃ Q, IsProjectivePOVM Q ∧ ∀ x i, bitError Q ρ x i ≤ (5/4+1/48)*ε := by
  obtain ⟨ht,hc⟩ := Frontier.PurePair.tiny he he'
  obtain ⟨Q,hQ,h⟩ := Frontier.PurePair.finite he ht hρ
  exact ⟨Q,hQ,fun x i => (h x i).trans (mul_le_mul_of_nonneg_right hc he.le)⟩

end C24
end

