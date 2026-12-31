import Frontier.WorstCase

/-! Orthogonal classical mixing at arbitrary memory sizes. This gives the
monotonicity in the noise of the quotient defining the limiting slope. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24
open Frontier
variable {n : ℕ} {ε δ t : ℝ}

lemma errorObstruction.mix (h : errorObstruction n δ t) (he : 0 < ε) (hd : ε ≤ δ) :
    errorObstruction n ε ((t/δ)*ε) := by
  obtain ⟨m,ρ,hρ,hl⟩ := h
  let a := ε/δ
  have hδ := he.trans_le hd
  have ha : 0 ≤ a := div_nonneg he.le hδ.le
  have ha' : a ≤ 1 := (div_le_one hδ).mpr hd
  have hsep : Sep False id ρ (fun _ _ => 2*(1-δ)-1) := by
    refine ⟨hρ.density,fun i => ?_⟩
    obtain ⟨M,hM,hi⟩ := hρ.decodable i
    refine ⟨M,hM,False.elim,fun x => ?_⟩
    rw [id_eq,binary_score hM (hρ.density x).2]
    linarith only [hi x]
  have hg := hsep.mix (Sep.classical id id id fun _ => rfl) ha ha'
  let R := fun x => Frontier.mix a (ρ x) (compBasis (W n) x)
  have hR : Sep False id R (fun _ _ => 2*(1-ε)-1) := by
    apply hg.weaken id
    intro x i
    linarith only [show a*δ = ε from div_mul_cancel₀ _ hδ.ne']
  have hc : Fintype.card (W m ⊕ W n) ≤ 2^(max m n+1) := by
    rw [Fintype.card_sum,card_words,card_words,pow_succ,Nat.mul_two]
    exact Nat.add_le_add (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
      (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  have hb (M : Test (W n) (W m ⊕ W n)) (hm : IsPOVM M) :
      ∃ x i, score x i M (R x) ≤ 1-2*((t/δ)*ε) := by
    obtain ⟨x,i,hi⟩ := hl _ hm.left
    refine ⟨x,i,?_⟩
    rw [show R x = Frontier.mix a _ _ from rfl,score_mix,score_bias hm.left (hρ.density x).2,bias]
    have ht := score_le_one hm.right ((basis_povm (W n)).posSemidef x)
      (basis_state x).2 x i
    rw [show t/δ*ε = a*t by unfold a; ring]
    linarith only [mul_le_mul_of_nonneg_left hi ha,
      mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr ha')]
  obtain ⟨S,hS,_,hQ⟩ := hR.fit hc hb
  refine ⟨_,S,hS,fun Q hQ' => ?_⟩
  obtain ⟨x,i,hi⟩ := hQ Q hQ'
  rw [bias] at hi
  exact ⟨x,i,by linarith only [hi]⟩

theorem worstError_ratio_antitone (hn : 0 < n) (he : 0 < ε) (hd : ε ≤ δ) :
    worstError n δ / δ ≤ worstError n ε / ε := by
  have hδ := he.trans_le hd
  apply (div_le_iff₀ hδ).mpr
  apply csSup_le ⟨0,Noise.nonempty hn hδ.le⟩
  intro t (h : errorObstruction n δ t)
  exact (div_le_iff₀ hδ).mp ((le_div_iff₀ he).mpr (Noise.lower (h.mix he hd)))

theorem worstError_lipschitz (hn : 0 < n) (he : 0 ≤ ε) (hd : ε ≤ δ) (hu : δ ≤ 1/2) :
    0 ≤ worstError n δ - worstError n ε ∧
      worstError n δ - worstError n ε ≤ ((n:ℝ)+2*√((n:ℝ)-1))*(δ-ε) ∧
      (0 < ε → worstError n δ - worstError n ε ≤ (δ-ε)/(2*ε)) := by
  refine ⟨sub_nonneg.mpr (worstError_mono hn he hd),?_⟩
  rcases he.eq_or_lt with h | h
  · subst ε
    simp only [sub_zero,lt_self_iff_false,false_implies,and_true]
    exact (sub_le_self _ (Noise.range hn le_rfl).1).trans (worstError_direct hn hd hu)
  have hδ := h.trans_le hd
  have ha := (div_le_iff₀ hδ).mp (worstError_ratio_antitone hn h hd)
  have hdiff : worstError n δ - worstError n ε ≤ worstError n ε / ε * (δ-ε) := by
    rw [mul_sub,div_mul_cancel₀ _ h.ne']
    exact sub_le_sub ha le_rfl
  have hb := (div_le_iff₀ h).mpr (worstError_direct hn he (hd.trans hu))
  refine ⟨hdiff.trans (mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hd)),fun _ => ?_⟩
  apply hdiff.trans
  rw [show (δ-ε)/(2*ε) = (1/2)/ε*(δ-ε) by ring]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (Noise.range hn he).2 he) (sub_nonneg.mpr hd)

end C24
end
