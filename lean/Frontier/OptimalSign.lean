import Frontier.RankTrace

/-! For an invertible Hermitian objective, every optimal binary effect is
projective. The proof resolves each spectral projection separately. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24.Frontier.PurePair
variable {D : Type} [Fintype D] [DecidableEq D] {P A E : Op D}

lemma zero_block (hp : P.PosSemidef) (hh : E.IsHermitian) (he : E*E=E)
    (ht : (P*E).trace.re = 0) : P*E=0 := by
  have hz : E*P*E=0 := by
    have ha := hp.conjTranspose_mul_mul_same E
    rw [hh.eq] at ha
    exact zero_of_trace ha (by rw [trace_mul_cycle,he,trace_mul_comm]; exact ht)
  obtain ⟨B,hb,h⟩ := square_root hp
  have hi : B*E=0 := conjTranspose_mul_self_eq_zero.mp (by
    rw [conjTranspose_mul,hh.eq,hb.isHermitian.eq,← Matrix.mul_assoc,Matrix.mul_assoc E B B,h,hz])
  rw [← h,Matrix.mul_assoc,hi,Matrix.mul_zero]

theorem optimal_sign (hh : A.IsHermitian) (hi : IsUnit A) (hp : P.PosSemidef)
    (hq : (1-P).PosSemidef)
    (hmax : ∀ L : Op D, L.PosSemidef → (1-L).PosSemidef →
      (L*A).trace.re ≤ (P*A).trace.re) : P*P=P := by
  obtain ⟨s,E,hs,_,hh',he,ha,_,ho⟩ := spectral_resolution hh
  let F (t : ℝ) := if 0 < t then E t else 0
  let L := ∑ t ∈ s, F t
  have hd (t) := psd_of_projection (hh' t) (he t)
  have hl : L.PosSemidef := by
    apply posSemidef_sum
    intro t _
    unfold F
    split
    · exact hd t
    · exact PosSemidef.zero
  have hr : (1-L).PosSemidef := by
    unfold L
    rw [← hs,← sum_sub_distrib]
    apply posSemidef_sum
    intro t _
    unfold F
    split
    · rw [sub_self]; exact PosSemidef.zero
    · rw [sub_zero]; exact hd t
  have hle (t : ℝ) (ht : t ∈ s) : L * E t = F t := by
    unfold L
    rw [Finset.sum_mul,sum_eq_single_of_mem t ht]
    · unfold F
      split
      · exact he t
      · exact Matrix.zero_mul _
    · intro u _ hut
      unfold F
      split
      · exact ho u t hut
      · exact Matrix.zero_mul _
  have hex (B : Op D) : (B*A).trace.re = ∑ t ∈ s, t*(B*E t).trace.re := by
    have h : B*A = ∑ t ∈ s, B*(A*E t) := by
      rw [← Finset.mul_sum,← Finset.mul_sum,hs,Matrix.mul_one]
    rw [h,trace_sum,Complex.re_sum]
    exact sum_congr rfl fun t _ => by
      rw [ha,Matrix.mul_smul,trace_smul,Complex.smul_re,smul_eq_mul]
  have hupper (t : ℝ) (ht : t ∈ s) :
      t*(P*E t).trace.re ≤ t*(L*E t).trace.re := by
    rw [hle t ht]
    unfold F
    split
    · next ht =>
      have hb := trace_mul_nonneg hq (hd t)
      rw [sub_mul,Matrix.one_mul,trace_sub,Complex.sub_re] at hb
      exact mul_le_mul_of_nonneg_left (sub_nonneg.mp hb) ht.le
    · next ht =>
      rw [trace_zero,Complex.zero_re,mul_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt ht) (trace_mul_nonneg hp (hd t))
  have hm := hmax L hl hr
  rw [hex,hex] at hm
  have ht := (Finset.sum_eq_sum_iff_of_le hupper).mp (le_antisymm (sum_le_sum hupper) hm)
  apply hi.mul_right_cancel
  have heq : A = ∑ t ∈ s, t • E t := by
    simp_rw [← ha]
    rw [← Finset.mul_sum,hs,Matrix.mul_one]
  rw [heq,Finset.mul_sum,Finset.mul_sum]
  refine sum_congr rfl fun t hts => ?_
  rw [Matrix.mul_smul,Matrix.mul_smul]
  by_cases hz : t=0
  · simp only [hz,zero_smul]
  have he' := mul_left_cancel₀ hz (ht t hts)
  rw [hle t hts] at he'
  rw [Matrix.mul_assoc]
  unfold F at he'
  split at he'
  · have hu : (1-P)*E t=0 := zero_block hq (hh' t) (he t) (by
      rw [sub_mul,Matrix.one_mul,trace_sub,Complex.sub_re,he',sub_self])
    rw [sub_mul,Matrix.one_mul,sub_eq_zero] at hu
    rw [← hu,← hu]
  · have hu : P*E t=0 := zero_block hp (hh' t) (he t) (by rw [he',trace_zero,Complex.zero_re])
    rw [hu,Matrix.mul_zero]

end C24.Frontier.PurePair
end

