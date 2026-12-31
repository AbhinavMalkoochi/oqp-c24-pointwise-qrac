import Wave2.WedgeProjection

/-! Homogeneous vectors and the degree of an operator. Integer grading
also covers the zero vectors obtained by contracting the vacuum. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24.Wedge

def Grade (k : ℤ) (v : V) : Prop := ∀ x, v x ≠ 0 → wt x = k
def Degree (r : ℤ) (M : Mat) : Prop := ∀ x y, M x y ≠ 0 → wt x = wt y + r
def level (g : ℤ → ℝ) : Mat := diagonal (fun x => (g (wt x) : ℂ))

variable {r t k : ℤ} {M N : Mat} {v : V}

lemma Grade.basis (x : D) : Grade (wt x) (e x) := by
  intro y hy
  have hh : y = x := by
    by_contra h
    simp [e,h] at hy
  rw [hh]

lemma Degree.adjoint (hm : Degree r M) : Degree (-r) Mᴴ := by
  intro x y h
  have hn : M y x ≠ 0 := by simpa using h
  rw [hm y x hn]; ring

lemma Degree.one : Degree 0 1 := by
  intro x y h
  by_cases he : x = y
  · simp [he]
  · simp [he] at h

lemma Degree.sub (hm : Degree r M) (hn : Degree r N) : Degree r (M-N) := by
  intro x y h
  by_cases he : M x y = 0
  · exact hn x y (by simpa [he] using h)
  exact hm x y he

lemma Degree.smul (hm : Degree r M) (a : ℝ) : Degree r (a • M) := by
  intro x y h
  apply hm x y
  intro he
  simp [he] at h

lemma Degree.mul (hm : Degree r M) (hn : Degree t N) : Degree (r+t) (M*N) := by
  intro x y h
  rw [Matrix.mul_apply] at h
  obtain ⟨u,_,hu⟩ := exists_ne_zero_of_sum_ne_zero h
  rw [hm x u (left_ne_zero_of_mul hu),hn u y (right_ne_zero_of_mul hu)]
  ring

lemma Degree.sum {f : I → Mat} (h : ∀ i, Degree r (f i)) : Degree r (∑ i, f i) := by
  intro x y he
  rw [Matrix.sum_apply] at he
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero he
  exact h i x y hi

lemma Degree.map (hm : Degree r M) (hv : Grade k v) : Grade (k+r) (M *ᵥ v) := by
  intro x hx
  unfold mulVec dotProduct at hx
  obtain ⟨y,_,hy⟩ := exists_ne_zero_of_sum_ne_zero hx
  rw [hm x y (left_ne_zero_of_mul hy),hv y (right_ne_zero_of_mul hy)]

lemma Degree.preserve (hm : Degree 0 M) (hv : Grade k v) : Grade k (M *ᵥ v) := by
  simpa only [add_zero] using hm.map hv

lemma Degree.comm (hm : Degree 0 M) (g : ℤ → ℝ) : M * level g = level g * M := by
  ext x y
  rw [level,mul_diagonal,diagonal_mul]
  by_cases he : M x y = 0
  · simp [he]
  rw [hm x y he,add_zero,mul_comm]

lemma level_adj (g : ℤ → ℝ) : (level g)ᴴ = level g := by
  rw [level,diagonal_conjTranspose]
  congr 1

lemma Grade.level_act (hv : Grade k v) (g : ℤ → ℝ) : level g *ᵥ v = g k • v := by
  funext x
  rw [level,mulVec_diagonal,Pi.smul_apply,Complex.real_smul]
  by_cases hx : v x = 0
  · simp [hx]
  rw [hv x hx]

lemma create_degree (i : I) : Degree 1 (create i) := by
  intro x y h
  simp only [create,act,of_apply] at h
  split at h
  next he => rw [he.1,weight_step _ _ he.2]
  next => contradiction

lemma remove_degree (i : I) : Degree (-1) (remove i) := by
  simpa only [create,remove,act_adjoint,Bool.not_false] using (create_degree i).adjoint

lemma A_degree : Degree 1 A := Degree.sum create_degree
lemma B_degree : Degree (-1) B := Degree.sum remove_degree
lemma H_degree (i : I) : Degree 1 (H i) := ((create_degree i).smul 7).sub A_degree
lemma J_degree (i : I) : Degree (-1) (J i) := ((remove_degree i).smul 7).sub B_degree
lemma P_degree : Degree 0 P := Degree.one.sub ((A_degree.mul B_degree).smul _)
lemma R_degree (i : I) : Degree 0 (R i) :=
  Degree.one.sub (((H_degree i).mul (J_degree i)).smul _)
lemma K_degree (i : I) : Degree 0 (K i) := (R_degree i).mul P_degree

end C24.Wedge
end
