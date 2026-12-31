import Frontier.NineDual
import Frontier.NineFiller

/-! The complete six-qubit code, with an explicit isometry identifying
the scored block and its dual after adding the eight filler dimensions. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24
namespace Frontier.Nine
set_option synthInstance.maxSize 512

lemma budget : Fintype.card (Space ⊕ Filler) = 2^6 := by
  norm_num [Space,A,L,B,Filler]

def inclusion := inc (Sum.inl : Space → Space ⊕ Filler)
lemma inclusion_iso : inclusionᴴ * inclusion = 1 := inc_iso Sum.inl_injective

lemma full_dual_identity (F : Family) (y : W 5) :
    ((160:ℝ) • liftR inclusion (delta F y))^2 =
      (5:ℝ) • liftR inclusion sector := by
  have hs : (160:ℝ) • liftR inclusion (delta F y) = liftR inclusion ((160:ℝ) • delta F y) := by
    rw [liftR,liftR,Matrix.mul_smul,Matrix.smul_mul]
  have hh (X : Op Space) : (liftR inclusion X)^2 = liftR inclusion (X^2) := by
    rw [pow_two,pow_two,liftR,liftR]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc inclusionᴴ inclusion,inclusion_iso,Matrix.one_mul]
  rw [hs,hh,dual_identity,liftR,liftR,Matrix.mul_smul,Matrix.smul_mul]

lemma complete_code (e : Edges 5) (F : Family) :
    ∃ R : W 9 → Op (Space ⊕ Filler), Hard id R (3/4) (√5/10) ∧
      ∀ u, R (word e u) = liftR inclusion (code F u) := by
  obtain ⟨T,hT,ht⟩ := (sharp e F).join (word_inj e) fill_sharp
  refine ⟨T,⟨hT,fun M hM => ?_⟩,ht⟩
  obtain ⟨u,i,hi⟩ := (hard F e).bound _ (hM.pull inclusion_iso)
  exact ⟨word e u,i,by rw [ht,score_lift]; exact hi⟩

end Frontier.Nine

open Frontier.Nine in
theorem pure_projective_9_6_p34 :
    ∃ ρ : W 9 → Op (W 6), IsProjectivePureQRAC 9 6 (3/4) ρ ∧
      (∀ Q, IsPOVM Q → ∃ x i, 1/2-1/(4*√5) ≤ bitError Q ρ x i) ∧
      (3/8:ℝ) < 1/2-1/(4*√5) := by
  obtain ⟨e⟩ := greedy_edges (k := 5) (by decide)
  obtain ⟨F⟩ := frames_exist 1
  obtain ⟨T,hT,_⟩ := complete_code e F
  obtain ⟨ρ,hρ,hq⟩ := hT.fit budget.le
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have he : (1-√5/10:ℝ)/2 = 1/2-1/(4*√5) := by
    field_simp
    linarith only [hs]
  rw [he] at hq
  exact ⟨ρ,hρ,hq,by rw [← he]; nlinarith only [hs]⟩

theorem not_purePointwiseConjectureAt_9_6_p34 : ¬ PurePointwiseConjectureAt 9 6 (3/4) := by
  obtain ⟨ρ,hρ,hQ,he⟩ := pure_projective_9_6_p34
  exact Frontier.refutePure hρ hQ (by linarith)

theorem not_pointwiseConjectureAt_9_6_p34 : ¬ PointwiseConjectureAt 9 6 (3/4) :=
  fun h => not_purePointwiseConjectureAt_9_6_p34 h.pure

end C24
end
