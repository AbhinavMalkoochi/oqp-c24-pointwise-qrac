import Wave2.Projective

/-! Finite spectral resolutions, including all zero eigenvalues. -/
open Matrix Finset
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace C24
variable {D : Type} [Fintype D] [DecidableEq D]

omit [DecidableEq D] in
lemma hermSquare {A : Op D} (h : A.IsHermitian) : (A * A).PosSemidef := by
  simpa only [h.eq] using posSemidef_conjTranspose_mul_self A

omit [DecidableEq D] in
lemma hermComm {A B : Op D} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (h : A * B = B * A) : (A * B).IsHermitian := by
  rw [IsHermitian,conjTranspose_mul,ha.eq,hb.eq,h]

omit [DecidableEq D] [Fintype D] in
lemma hermScale {A : Op D} (h : A.IsHermitian) (a : ℝ) : (a • A).IsHermitian := by
  rw [IsHermitian,conjTranspose_smul,star_trivial,h.eq]

omit [DecidableEq D] [Fintype D] in
lemma hermSum {I : Type} {A : I → Op D} {s : Finset I} (h : ∀ i ∈ s, (A i).IsHermitian) :
    (∑ i ∈ s, A i).IsHermitian := by
  rw [IsHermitian,conjTranspose_sum]
  exact sum_congr rfl fun i hi => (h i hi).eq

lemma spectral_resolution {A : Op D} (hA : A.IsHermitian) :
    ∃ (s : Finset ℝ) (E : ℝ → Op D),
      (∑ t ∈ s, E t) = 1 ∧
      (∀ t ∈ s, t ∈ spectrum ℝ A) ∧
      (∀ t, (E t).IsHermitian) ∧ (∀ t, E t * E t = E t) ∧
      (∀ t, A * E t = t • E t) ∧
      (∀ B, B * A = A * B → ∀ t, B * E t = E t * B) ∧
      (∀ t u, t ≠ u → E t * E u = 0) := by
  classical
  have hf : (spectrum ℝ A).Finite := by
    rw [hA.spectrum_real_eq_range_eigenvalues]
    exact Set.finite_range _
  let f (t : ℝ) := fun x : ℝ => if t = x then (1 : ℝ) else 0
  let E := fun t => cfc (f t) A
  have hc (g : ℝ → ℝ) : ContinuousOn g (spectrum ℝ A) := hf.continuousOn g
  refine ⟨hf.toFinset,E,?_,fun _ ht => hf.mem_toFinset.mp ht,
    fun t => cfc_predicate (f t) A,fun t => ?_,fun t => ?_,fun B hb t => ?_, fun t u htu => ?_⟩
  · unfold E
    rw [← cfc_sum f A _ (fun _ _ => hc _)]
    calc
      _ = cfc (fun _ : ℝ => (1 : ℝ)) A := by
        apply cfc_congr
        intro t ht
        simp [f,Finset.sum_apply,ht]
      _ = 1 := cfc_const_one ℝ A hA
  · unfold E
    rw [← cfc_mul _ _ _ (hc _) (hc _)]
    apply cfc_congr
    intro x _
    by_cases ht : t = x <;> simp [f,ht]
  · have h : cfc (fun x : ℝ => x) A = A := cfc_id' ℝ A hA
    unfold E
    conv_lhs => lhs; rw [← h]
    rw [← cfc_mul _ _ _ (hc _) (hc _),← cfc_const_mul _ _ _ (hc _)]
    apply cfc_congr
    intro x _
    by_cases ht : t = x <;> simp [f,ht]
  · exact ((show Commute B A from hb).symm.cfc_real (f t)).symm.eq
  · unfold E
    rw [← cfc_mul _ _ _ (hc _) (hc _)]
    calc
      _ = cfc (0 : ℝ → ℝ) A := by
        apply cfc_congr
        intro x _
        by_cases ht : t = x
        · subst x; simp [f,Ne.symm htu]
        · simp [f,ht]
      _ = 0 := cfc_zero ℝ A

lemma psd_spec {A : Op D} (ha : A.PosSemidef) {t : ℝ} (ht : t ∈ spectrum ℝ A) :
    0 ≤ t := by
  rw [ha.isHermitian.spectrum_real_eq_range_eigenvalues] at ht
  obtain ⟨i,rfl⟩ := ht
  exact ha.eigenvalues_nonneg i

end C24
end
