import Wave2.Vector

/-! Exterior algebra in the increasing-coordinate wedge basis.
Column x is indexed by its seven occupation bits. The sign counts the
occupied positions strictly before the coordinate being toggled. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24.Wedge

abbrev I := Fin 7
abbrev D := W 7
abbrev V := D → ℂ
abbrev Mat := Op D

def e (x : D) : V := Pi.single x 1
def flip (i : I) (x : D) : D := Function.update x i (!(x i))
def parity (i : I) (x : D) : ℝ := ∏ j ∈ Iio i, sgn (x j)
def wt (x : D) : ℤ := ∑ j, if x j then 1 else 0

variable (i j : I) (x : D)

@[simp] lemma flip_self : flip i x i = !(x i) := Function.update_self _ _ _

lemma flip_other (h : j ≠ i) : flip i x j = x j := Function.update_of_ne h _ _

@[simp] lemma flip_flip : flip i (flip i x) = x := by
  funext k
  by_cases h : k = i
  · subst k; simp
  · simp [flip_other _ _ _ h]

lemma flip_comm (h : i ≠ j) : flip i (flip j x) = flip j (flip i x) := by
  funext k
  by_cases hi : k = i
  · subst k; simp [flip_other _ _ _ h]
  by_cases hj : k = j
  · subst k; simp [flip_other _ _ _ h.symm]
  simp [flip_other _ _ _ hi,flip_other _ _ _ hj]

lemma flip_distinct (h : i ≠ j) : flip i x ≠ flip j x := by
  intro he
  have hh := congrFun he i
  rw [flip_self,flip_other _ _ _ h] at hh
  cases ht : x i <;> simp [ht] at hh

lemma parity_sq : parity i x * parity i x = 1 := by
  rw [parity,← Finset.prod_mul_distrib]
  simp [sgn_mul_self]

lemma parity_before (h : j < i) : parity i (flip j x) = -parity i x := by
  have hj : j ∈ Iio i := mem_Iio.mpr h
  have he : ∏ k ∈ (Iio i).erase j, sgn (flip j x k) =
      ∏ k ∈ (Iio i).erase j, sgn (x k) :=
    prod_congr rfl fun k hk => by rw [flip_other _ _ _ (mem_erase.mp hk).1]
  unfold parity
  rw [← prod_erase_mul _ _ hj,← prod_erase_mul _ (fun k => sgn (x k)) hj,
    he,flip_self,sgn_not,mul_neg]

lemma parity_after (h : i ≤ j) : parity i (flip j x) = parity i x := by
  apply prod_congr rfl
  intro k hk
  rw [flip_other _ _ _ ((mem_Iio.mp hk).trans_le h).ne]

lemma weight_step (h : x i = false) : wt (flip i x) = wt x + 1 := by
  have he : ∑ k ∈ univ.erase i, (if flip i x k then (1:ℤ) else 0) =
      ∑ k ∈ univ.erase i, (if x k then (1:ℤ) else 0) :=
    sum_congr rfl fun k hk => by rw [flip_other _ _ _ (mem_erase.mp hk).1]
  unfold wt
  rw [← sum_erase_add _ _ (mem_univ i),
    ← sum_erase_add _ (fun k => if x k then (1:ℤ) else 0) (mem_univ i),he,flip_self,h]
  simp

lemma weight_bounds : 0 ≤ wt x ∧ wt x ≤ 7 := by
  refine ⟨sum_nonneg fun k _ => by split <;> norm_num,?_⟩
  calc
    _ ≤ ∑ _ : I, (1:ℤ) := sum_le_sum fun k _ => by split <;> norm_num
    _ = _ := by norm_num [I]

/-- At b=false this is exterior multiplication. At b=true it is contraction. -/
def act (b : Bool) (i : I) : Mat :=
  Matrix.of fun y x => if y = flip i x ∧ x i = b then (parity i x : ℂ) else 0

lemma act_e (b : Bool) : act b i *ᵥ e x =
    if x i = b then parity i x • e (flip i x) else 0 := by
  rw [e,mulVec_single_one]
  funext y
  by_cases hx : x i = b <;> by_cases hy : y = flip i x <;>
    simp [act,hx,hy,e,Complex.real_smul]

lemma act_adjoint (b : Bool) : (act b i)ᴴ = act (!b) i := by
  ext y x
  have he : x = flip i y ↔ y = flip i x := by
    constructor <;> intro h <;> rw [h,flip_flip]
  by_cases hy : y = flip i x
  · subst y
    simp only [conjTranspose_apply,act,of_apply,flip_flip,flip_self,parity_after i i x le_rfl]
    cases b <;> cases x i <;> simp
  · simp [act,hy,he]

lemma act_separate (a b : Bool) (h : i ≠ j) :
    act a i * act b j + act b j * act a i = 0 := by
  apply Matrix.ext_of_mulVec_single
  intro u
  change _ *ᵥ e u = (0 : Mat) *ᵥ e u
  rw [add_mulVec,← mulVec_mulVec,← mulVec_mulVec,zero_mulVec,act_e,act_e]
  by_cases hi : u i = a <;> by_cases hj : u j = b <;>
    simp only [hi,hj,ite_true,ite_false,
      mulVec_smul,act_e,flip_other _ _ _ h,flip_other _ _ _ h.symm,mulVec_zero,smul_zero,
      zero_add]
  rw [flip_comm _ _ _ h,smul_smul,smul_smul]
  rcases lt_or_gt_of_ne h with h|h
  · rw [parity_after _ _ _ h.le,parity_before _ _ _ h,mul_neg,mul_comm,neg_smul,add_neg_cancel]
  · rw [parity_before _ _ _ h,parity_after _ _ _ h.le,mul_neg,mul_comm,neg_smul,neg_add_cancel]

lemma act_twice (b : Bool) : act b i * act b i = 0 := by
  apply Matrix.ext_of_mulVec_single
  intro u
  change _ *ᵥ e u = (0 : Mat) *ᵥ e u
  rw [← mulVec_mulVec,act_e,zero_mulVec]
  split
  next h => simp [mulVec_smul,act_e,h]
  next => rw [mulVec_zero]

lemma act_both : act false i * act true i + act true i * act false i = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro u
  change _ *ᵥ e u = (1 : Mat) *ᵥ e u
  rw [add_mulVec,← mulVec_mulVec,← mulVec_mulVec,one_mulVec,act_e,act_e]
  cases hu : u i <;>
    simp [mulVec_smul,act_e,hu,parity_after _ _ _ le_rfl,smul_smul,parity_sq]

end C24.Wedge
end
