import Wave2.Grades
import Wave2.RealPair

/-! Orthogonality, contraction lengths, and the two cases of a query. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24.Wedge

variable {k t : ℤ} {u v : V} (i : I) (x : D)

lemma Grade.orthogonal (hu : Grade k u) (hv : Grade t v) (h : k ≠ t) : pair u v = 0 := by
  have he : star u ⬝ᵥ v = 0 := by
    apply sum_eq_zero
    intro y _
    by_cases hy : u y = 0
    · simp [hy]
    have hz : v y = 0 := by
      by_contra he
      exact h ((hu y hy).symm.trans (hv y he))
    rw [hz,mul_zero]
  rw [pair,he,Complex.zero_re]

lemma Grade.size_sum (hu : Grade k u) (hv : Grade t v) (h : k ≠ t) (a b : ℝ) :
    sizeSq (a • u + b • v) = a^2 * sizeSq u + b^2 * sizeSq v := by
  simp only [sizeSq,pair_add,add_pair,pair_scale,scale_pair,
    hu.orthogonal hv h,hv.orthogonal hu h.symm]
  ring

lemma Grade.weighted (hu : Grade k u) (hv : Grade t v) (h : k ≠ t) (a b : ℝ) (g : ℤ → ℝ) :
    pair (a • u + b • v) (level g *ᵥ (a • u + b • v)) =
      g k * a^2 * sizeSq u + g t * b^2 * sizeSq v := by
  simp only [mulVec_add,mulVec_smul,hu.level_act,hv.level_act,pair_add,add_pair,
    pair_scale,scale_pair,hu.orthogonal hv h,hv.orthogonal hu h.symm,sizeSq]
  ring

lemma pair_e (y : D) : pair (e x) (e y) = if x = y then 1 else 0 := by
  by_cases h : x = y
  · subst y; simp [pair,e,dotProduct,Pi.single_apply]
  · simp [pair,e,dotProduct,Pi.single_apply,h,Ne.symm h]

lemma size_e : sizeSq (e x) = 1 := by simp [sizeSq,pair_e]

lemma remove_pair (j : I) : pair (remove i *ᵥ e x) (remove j *ᵥ e x) =
    if i = j then (if x i then 1 else 0) else 0 := by
  have h0 (v : V) : pair 0 v = 0 := by simp [pair]
  have h1 (v : V) : pair v 0 = 0 := by simp [pair]
  rw [remove,act_e,act_e]
  by_cases h : i = j
  · subst j
    cases hx : x i <;> simp [scale_pair,pair_scale,pair_e,parity_sq,h0]
  · have hn := flip_distinct i j x h
    cases hi : x i <;> cases hj : x j <;>
      simp [h,h0,h1,scale_pair,pair_scale,pair_e,hn]

lemma size_B : sizeSq (B *ᵥ e x) = wt x := by
  rw [sizeSq,B,Matrix.sum_mulVec,sum_pair]
  simp only [pair_sum,remove_pair,Fintype.sum_ite_eq,wt,Int.cast_sum]
  apply sum_congr rfl
  intro j _
  cases x j <;> simp

lemma size_P_aux (v : V) :
    sizeSq (P *ᵥ v) = sizeSq v - (7:ℝ)⁻¹ * sizeSq (B *ᵥ v) := by
  rw [size_proj P_herm P_sq,P,vacuum,sub_mulVec,one_mulVec,smul_mulVec,
    ← mulVec_mulVec,pair_sub,pair_scale,pair_adj,A_adj]
  rfl

lemma size_P : sizeSq (P *ᵥ e x) = (7 - (wt x:ℝ))/7 := by
  rw [size_P_aux,size_e,size_B]; ring

structure Absent (i : I) (k : ℤ) (v : V) : Prop where
  grade : Grade k v
  norm : sizeSq v = 1
  contraction : sizeSq (B *ᵥ v) = k
  vacant : remove i *ᵥ v = 0

lemma absent (h : x i = false) : Absent i (wt x) (e x) := by
  refine ⟨Grade.basis x,size_e x,size_B x,?_⟩
  simp [remove,act_e,h]

lemma present (h : x i = true) :
    ∃ u, Absent i (wt x - 1) u ∧ create i *ᵥ u = e x := by
  have hf : flip i x i = false := by simp [h]
  have hw := weight_step i (flip i x) hf
  rw [flip_flip] at hw
  have hp : parity i x ^ 2 = 1 := by rw [pow_two,parity_sq]
  refine ⟨remove i *ᵥ e x,⟨(remove_degree i).map (Grade.basis x),?_,?_,?_⟩,?_⟩
  · rw [remove,act_e,ite_eq_left h,size_scale,hp,size_e,one_mul]
  · rw [remove,act_e,ite_eq_left h,mulVec_smul,size_scale,hp,size_B,one_mul,
      show wt (flip i x) = wt x-1 by omega]
  · rw [mulVec_mulVec,remove,act_twice,zero_mulVec]
  · rw [remove,act_e,ite_eq_left h,mulVec_smul,create,act_e,ite_eq_left hf,
      parity_after _ _ _ le_rfl,flip_flip,smul_smul,parity_sq,one_smul]

end C24.Wedge
end
