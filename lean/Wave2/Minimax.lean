import Wave2.TwoMain

/-! Minimax over genuine finite POVMs.
No probability normalization of the separating weights is needed. -/
open Matrix Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace C24

variable {D Y X : Type} [Fintype D] [DecidableEq D] [Fintype Y] [Fintype X]

lemma povm_compact : IsCompact {M : Test Y D | IsPOVM M} := by
  have hc : IsClosed {M : Test Y D | IsPOVM M} := by
    have he : {M : Test Y D | IsPOVM M} =
        (⋂ y, {M : Test Y D | (M y).PosSemidef}) ∩ {M | ∑ y, M y = 1} := by
      ext M
      simp only [Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_iInter]
      exact ⟨fun h => ⟨h.posSemidef,h.sum_eq_one⟩,fun h => ⟨h.1,h.2⟩⟩
    rw [he]
    refine IsClosed.inter (isClosed_iInter fun y => ?_) ?_
    · exact (isClosed_setOfPred_posSemidef (n := D) (R := ℂ)).preimage
        (show Continuous (fun M : Test Y D => M y) from continuous_apply y)
    · exact isClosed_eq (continuous_finsetSum _ fun y _ => continuous_apply y) continuous_const
  apply (isCompact_closedBall (0 : Test Y D) 1).of_isClosed_subset hc
  intro M hM
  change IsPOVM M at hM
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by norm_num)]
  intro y
  apply (CStarAlgebra.norm_le_one_iff_of_nonneg _ (hM.posSemidef y).nonneg).mpr
  rw [← hM.sum_eq_one]
  exact single_le_sum (fun z _ => (hM.posSemidef z).nonneg) (mem_univ y)

lemma povm_convex : Convex ℝ {M : Test Y D | IsPOVM M} := by
  intro M hM N hN a b ha hb hab
  change IsPOVM M at hM
  change IsPOVM N at hN
  refine ⟨fun y => ((hM.posSemidef y).smul ha).add ((hN.posSemidef y).smul hb),?_⟩
  simp only [Pi.add_apply,Pi.smul_apply,sum_add_distrib,← Finset.smul_sum,
    hM.sum_eq_one,hN.sum_eq_one,← add_smul,hab,one_smul]

/-- A nonnegative prior achieving every weighted target implies one POVM
meeting the target at every input, by strong separation of its payoff image. -/
theorem povm_minimax (P : Test Y D →ₗ[ℝ] (X → ℝ)) (t : X → ℝ)
    (h : ∀ w : X → ℝ, (∀ x, 0 ≤ w x) → ∃ M, IsPOVM M ∧
      ∑ x, w x * t x ≤ ∑ x, w x * P M x) :
    ∃ M, IsPOVM M ∧ ∀ x, t x ≤ P M x := by
  classical
  by_contra! bad
  have hd : Disjoint (P '' {M : Test Y D | IsPOVM M}) (Set.Ici t) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨M,hM,rfl⟩ ht
    obtain ⟨i,hi⟩ := bad M hM
    exact hi.not_ge (ht i)
  obtain ⟨f,u,v,hu,huv,hv⟩ := geometric_hahn_banach_compact_closed
    (povm_convex.linear_image P) (povm_compact.image P.continuous_of_finiteDimensional)
    (convex_Ici t) isClosed_Ici hd
  let e : X → X → ℝ := fun i => Pi.single i 1
  let w : X → ℝ := fun i => f (e i)
  have hw (i : X) : 0 ≤ w i := by
    by_contra! hneg
    have ht : v < f t := hv t Set.self_mem_Ici
    let a := (f t - v)/(-w i)
    have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr ht.le) (neg_nonneg.mpr hneg.le)
    have hpt : t + a • e i ∈ Set.Ici t := by
      change t ≤ t + a • e i
      intro j
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      apply le_add_of_nonneg_right
      apply mul_nonneg ha
      by_cases hij : j = i <;> simp [e,hij]
    have h1 := hv _ hpt
    rw [map_add,map_smul,smul_eq_mul] at h1
    have h2 : a * (-w i) = f t - v := div_mul_cancel₀ _ (by linarith)
    change v < f t + a * w i at h1
    linarith
  have he (z : X → ℝ) : ∑ i, w i * z i = f z := by
    have hz : (∑ i, z i • e i) = z := by
      funext i
      simp [Finset.sum_apply,e,Pi.single_apply]
    have hf := congrArg f hz
    simpa only [map_sum,map_smul,smul_eq_mul,mul_comm,w] using hf
  obtain ⟨M,hM,hm⟩ := h w hw
  rw [he,he] at hm
  exact (lt_trans (hu _ ⟨M,hM,rfl⟩) (huv.trans (hv t Set.self_mem_Ici))).not_ge hm

variable {n : ℕ}

/-- Total signed bias as a linear function of the joint measurement. -/
def totalBias (R : W n → Op D) : Test (W n) D →ₗ[ℝ] (W n → ℝ) where
  toFun M x := ∑ i, score x i M (R x)
  map_add' M N := by
    funext x
    simp only [Pi.add_apply,score,ev_sum,add_mul,trace_add,Complex.add_re,
      mul_add,sum_add_distrib]
  map_smul' a M := by
    funext x
    simp only [Pi.smul_apply,score,ev_sum,Matrix.smul_mul,trace_smul,Complex.smul_re,
      smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end C24
end
