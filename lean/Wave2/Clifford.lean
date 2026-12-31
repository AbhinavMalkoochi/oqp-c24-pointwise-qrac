import Wave2.Projective

/-! Projective readout and signed expectations for a Clifford family. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24
variable {k : ℕ} {D : Type} [Fintype D] [DecidableEq D] {G : Fin k → Op D}

lemma IsClifford.proj_pvm (h : IsClifford G) (j : Fin k) :
    IsProjectivePOVM (proj G j) := by
  have hsq (s : Bool) : proj G j s * proj G j s = proj G j s := by
    rw [proj,smul_mul_smul_comm,add_mul,Matrix.one_mul,mul_add,Matrix.mul_one,
      smul_mul_smul_comm,h.square,sgn_mul_self]
    module
  refine ⟨⟨fun s => psd_of_projection ?_ (hsq s),?_⟩,hsq⟩
  · rw [IsHermitian,proj,conjTranspose_smul,conjTranspose_add,conjTranspose_smul,
      star_trivial,star_trivial,conjTranspose_one,(h.isHermitian j).eq]
  · rw [Fintype.sum_bool,proj,proj,sgn_true,sgn_false]
    module

omit [Fintype D] in
lemma proj_pay (G : Fin k → Op D) (i : Fin k) : pay (proj G i) sgn = G i := by
  rw [pay,Fintype.sum_bool,proj,proj,sgn_true,sgn_false]
  module

lemma IsClifford.bloch_moment (h : IsClifford G) (v : Fin k → ℝ) (i : Fin k) :
    (G i * bloch G v).trace.re = Fintype.card D * v i := by
  have he := trace_bloch_mul h (Pi.single i 1) v
  have hi : bloch G (Pi.single i 1) = 1 + G i := by
    simp [bloch,Pi.single_apply,ite_smul]
  rw [hi,add_mul,Matrix.one_mul,trace_add,trace_bloch h] at he
  have he' := congrArg Complex.re he
  simp [Pi.single_apply,ite_mul] at he'
  linarith

omit [DecidableEq D] in
lemma density_of_pure {R : Op D} (h : state R) : R.PosSemidef ∧ R.trace = 1 := by
  obtain ⟨⟨v,rfl⟩,ht⟩ := h
  exact ⟨posSemidef_vecMulVec_self_star v,ht⟩

lemma score_le_one {n : ℕ} {M : Test (W n) D} (hM : IsPOVM M) {R : Op D}
    (hr : R.PosSemidef) (ht : R.trace = 1) (x : W n) (i : Fin n) :
    score x i M R ≤ 1 := by
  have h := ev_bound hM hr (fun y => sgn (x i) * sgn (y i))
    (fun y => by cases x i <;> cases y i <;> norm_num)
  rw [ht,Complex.one_re,ev_sum] at h
  rw [score,ev_sum,Finset.mul_sum]
  simpa only [mul_assoc] using h

end C24
end
