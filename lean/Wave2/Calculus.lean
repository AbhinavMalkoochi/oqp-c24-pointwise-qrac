import Wave2.Spectral

/-! Functional calculus of a finite positive matrix. Each scalar identity is
only required on the nonnegative half line, including zero. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24
variable {D : Type} [Fintype D] [DecidableEq D] {A : Op D}

structure DiagCalc (A : Op D) where
  map : (ℝ → ℝ) → Op D
  one : map (fun _ => 1) = 1
  self : map (fun t => t) = A
  add : ∀ f g, map (fun t => f t + g t) = map f + map g
  sub : ∀ f g, map (fun t => f t - g t) = map f - map g
  mul : ∀ f g, map (fun t => f t * g t) = map f * map g
  scale : ∀ (a : ℝ) f, map (fun t => a * f t) = a • map f
  herm : ∀ f, (map f).IsHermitian
  nonneg : ∀ f, (∀ t, 0 ≤ t → 0 ≤ f t) → (map f).PosSemidef
  eq : ∀ f g, (∀ t, 0 ≤ t → f t = g t) → map f = map g

lemma diagCalc_exists (ha : A.PosSemidef) : Nonempty (DiagCalc A) := by
  classical
  obtain ⟨s,E,hs,hm,he,hee,hv,_,ho⟩ := spectral_resolution ha.isHermitian
  let L (f : ℝ → ℝ) : Op D := ∑ t ∈ s, f t • E t
  refine ⟨L,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [L,one_smul]
  · unfold L
    simp_rw [← hv,← Finset.mul_sum,hs,Matrix.mul_one]
  · intro f g
    simp only [L,add_smul,sum_add_distrib]
  · intro f g
    simp only [L,sub_smul,sum_sub_distrib]
  · intro f g
    unfold L
    rw [Finset.sum_mul]
    refine sum_congr rfl fun t ht => ?_
    rw [Finset.mul_sum,sum_eq_single_of_mem t ht]
    · rw [smul_mul_smul_comm,hee]
    · intro u _ hu
      rw [smul_mul_smul_comm,ho t u (Ne.symm hu),smul_zero]
  · intro a f
    simp only [L,Finset.smul_sum,smul_smul]
  · intro f
    exact hermSum fun t _ => hermScale (he t) _
  · intro f hf
    exact posSemidef_sum s fun t ht =>
      (psd_of_projection (he t) (hee t)).smul (hf t (psd_spec ha (hm t ht)))
  · intro f g h
    exact sum_congr rfl fun t ht => by rw [h t (psd_spec ha (hm t ht))]

/-- Invert H on its support. The complement N is retained explicitly. -/
lemma support_inverse (ha : A.PosSemidef) :
    ∃ C N : Op D, C.IsHermitian ∧ N.PosSemidef ∧ A*C = 1-N ∧ C*A = 1-N ∧
      C*(A*A)*C = 1-N ∧ N*A = 0 := by
  obtain ⟨L⟩ := diagCalc_exists ha
  let f : ℝ → ℝ := fun t => t⁻¹
  let i : ℝ → ℝ := fun t => t
  let g : ℝ → ℝ := fun t => 1 - i t*f t
  have hi : L.map i = A := L.self
  have he : 1 - L.map g = L.map (fun t => i t * f t) := by
    unfold g
    rw [L.sub,L.one,sub_sub_cancel]
  refine ⟨L.map f,L.map g,L.herm _,L.nonneg _ ?_,?_,?_,?_,?_⟩
  · intro t _
    by_cases h : t = 0 <;> simp [g,i,f,h]
  · rw [he,L.mul,hi]
  · conv_lhs => rhs; rw [← hi]
    rw [he,← L.mul]
    exact L.eq _ _ fun t _ => mul_comm _ _
  · conv_lhs => lhs; rhs; rw [← hi]
    rw [he,← L.mul,← L.mul,← L.mul]
    apply L.eq
    intro t _
    by_cases h : t = 0
    · simp [i,f,h]
    · unfold i f
      field_simp
  · conv_lhs => rhs; rw [← hi]
    rw [← L.mul]
    have h : L.map (fun _ => 0) = 0 := by
      simpa only [zero_mul,zero_smul] using L.scale 0 i
    rw [← h]
    apply L.eq
    intro t _
    by_cases ht : t = 0 <;> simp [g,i,f,ht]

end C24
end
