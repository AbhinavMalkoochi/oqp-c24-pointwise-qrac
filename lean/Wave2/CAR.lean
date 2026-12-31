import Wave2.Wedge

/-! Canonical anticommutation relations for the all-ones vector and for
the orthogonal directions 7eᵢ − ∑ⱼ eⱼ. We keep both vectors unnormalized. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24.Wedge

abbrev create := act false
abbrev remove := act true
def A : Mat := ∑ i, create i
def B : Mat := ∑ i, remove i
def H (i : I) : Mat := (7:ℝ) • create i - A
def J (i : I) : Mat := (7:ℝ) • remove i - B

variable (i : I)

lemma A_adj : Aᴴ = B := by simp only [A,B,create,remove,conjTranspose_sum,act_adjoint,Bool.not_false]
lemma B_adj : Bᴴ = A := by rw [← A_adj,conjTranspose_conjTranspose]
lemma H_adj : (H i)ᴴ = J i := by
  rw [H,J,conjTranspose_sub,conjTranspose_smul,star_trivial,A_adj,create,act_adjoint]; rfl
lemma J_adj : (J i)ᴴ = H i := by rw [← H_adj,conjTranspose_conjTranspose]

lemma create_A : create i * A + A * create i = 0 := by
  rw [A,Finset.mul_sum,Finset.sum_mul,← sum_add_distrib]
  apply sum_eq_zero
  intro j _
  by_cases h : i = j
  · subst j; rw [create,act_twice,zero_add]
  exact act_separate _ _ _ _ h

lemma remove_B : remove i * B + B * remove i = 0 := by
  have h := congrArg Matrix.conjTranspose (create_A i)
  rw [conjTranspose_add,conjTranspose_mul,conjTranspose_mul,create,act_adjoint,A_adj,
    conjTranspose_zero,add_comm] at h
  exact h

lemma create_B : create i * B + B * create i = 1 := by
  rw [B,Finset.mul_sum,Finset.sum_mul,← sum_add_distrib,
    sum_eq_single_of_mem i (mem_univ _)]
  · exact act_both i
  · exact fun j _ h => act_separate _ _ _ _ h.symm

lemma A_remove : A * remove i + remove i * A = 1 := by
  have h := congrArg Matrix.conjTranspose (create_B i)
  rw [conjTranspose_add,conjTranspose_mul,conjTranspose_mul,create,act_adjoint,B_adj,
    conjTranspose_one] at h
  exact h

lemma A_sq : A * A = 0 := by
  have he : A * A + A * A = 0 := by
    calc
      _ = ∑ i, (create i * A + A * create i) := by
        rw [sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum]; rfl
      _ = _ := by simp only [create_A,sum_const_zero]
  ext u v
  apply add_self_eq_zero.mp
  exact congrArg (fun T => T u v) he

lemma B_sq : B * B = 0 := by
  rw [← A_adj,← conjTranspose_mul,A_sq,conjTranspose_zero]

lemma AB : A * B + B * A = (7:ℝ) • (1 : Mat) := by
  calc
    _ = ∑ i, (create i * B + B * create i) := by
      rw [sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum]; rfl
    _ = _ := by
      simp only [create_B,sum_const,card_univ,I,Fintype.card_fin]
      norm_cast

lemma H_sq : H i * H i = 0 := by
  rw [H,sub_mul,mul_sub,mul_sub,smul_mul_smul_comm,Matrix.smul_mul,Matrix.mul_smul,
    A_sq,eq_neg_of_add_eq_zero_left (create_A i),create,act_twice]
  module

lemma J_sq : J i * J i = 0 := by
  rw [← H_adj,← conjTranspose_mul,H_sq,conjTranspose_zero]

lemma HJ : H i * J i + J i * H i = (42:ℝ) • (1 : Mat) := by
  simp only [H,J,sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  rw [eq_sub_of_add_eq (create_B i),eq_sub_of_add_eq (A_remove i),
    eq_sub_of_add_eq AB,create,remove,eq_sub_of_add_eq (act_both i)]
  module

lemma HA : H i * A = -(A * H i) := by
  rw [H,sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,A_sq,
    eq_neg_of_add_eq_zero_left (create_A i)]
  module

lemma HB : H i * B = -(B * H i) := by
  rw [H,sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    eq_sub_of_add_eq (create_B i),eq_sub_of_add_eq AB]
  module

lemma JB : J i * B = -(B * J i) := by
  have h := congrArg Matrix.conjTranspose (HA i)
  rw [conjTranspose_mul,conjTranspose_neg,conjTranspose_mul,A_adj,H_adj] at h
  rw [h,neg_neg]

end C24.Wedge
end
