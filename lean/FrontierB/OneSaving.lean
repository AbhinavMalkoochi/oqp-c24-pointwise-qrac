import Wave2.QubitFiller
import Wave2.Clifford
import FrontierB.Frame

/-! Pure codes of `l` bits in `l-1` qubits with bias `√(1-1/l)`. The words sit
in the rank-half projection `(1+U)/2`, where `U` is a unit combination of the
signed single-bit flips of the cube. Tensor powers save two and three qubits. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24
namespace FrontierB.Saving
variable {l : ℕ}

/-- Flip bit `j`. -/
def turn (j : Fin l) (x : W l) : W l := Function.update x j (!x j)

lemma turn_same (j : Fin l) (x : W l) : turn j x j = !x j := Function.update_self ..
lemma turn_ne {i j : Fin l} (h : i ≠ j) (x : W l) : turn j x i = x i := Function.update_of_ne h ..

lemma turn_turn (j : Fin l) (x : W l) : turn j (turn j x) = x := by
  funext i
  by_cases h : i = j
  · subst i; rw [turn_same,turn_same,Bool.not_not]
  · rw [turn_ne h,turn_ne h]

lemma turn_iff {j : Fin l} {x y : W l} : turn j x = y ↔ turn j y = x :=
  ⟨fun h => h ▸ turn_turn j x,fun h => h ▸ turn_turn j y⟩

lemma turn_comm (i j : Fin l) (x : W l) : turn i (turn j x) = turn j (turn i x) := by
  by_cases h : i = j
  · rw [h]
  funext k
  by_cases hi : k = i
  · subst k; rw [turn_same,turn_ne h,turn_ne h,turn_same]
  · by_cases hj : k = j
    · subst k; rw [turn_ne hi,turn_same,turn_same,turn_ne hi]
    · rw [turn_ne hi,turn_ne hj,turn_ne hj,turn_ne hi]

lemma turn_twice {i j : Fin l} (h : i ≠ j) (x : W l) : turn i (turn j x) ≠ x := by
  intro e
  have := congrFun e i
  rw [turn_same,turn_ne h] at this
  simp at this

/-- The sign of the bits before `j`. -/
def lead (j : Fin l) (x : W l) : ℝ := ∏ k ∈ univ.filter (· < j), sgn (x k)

lemma lead_sq (j : Fin l) (x : W l) : lead j x * lead j x = 1 := by
  simp [lead,← prod_mul_distrib]

lemma lead_turn (i j : Fin l) (x : W l) :
    lead j (turn i x) = (if i < j then -1 else 1) * lead j x := by
  unfold lead
  split_ifs with h
  · have hi : i ∈ univ.filter (· < j) := by simpa using h
    rw [← mul_prod_erase _ _ hi,← mul_prod_erase _ (fun k => sgn (x k)) hi,turn_same,sgn_not]
    rw [neg_one_mul,neg_mul]
    congr 2
    exact prod_congr rfl fun k hk => by rw [turn_ne (ne_of_mem_erase hk)]
  · rw [one_mul]
    refine prod_congr rfl fun k hk => ?_
    rw [turn_ne]
    rintro rfl
    exact h (mem_filter.mp hk).2

/-- Signed flips of the cube. -/
def flip (j : Fin l) : Op (W l) := Matrix.of fun x y => if turn j x = y then (lead j x:ℂ) else 0
/-- The sign of bit `i`. -/
def mark (i : Fin l) : Op (W l) := diagonal fun x => (sgn (x i):ℂ)

lemma flip_mul (j : Fin l) (M : Op (W l)) (x y : W l) :
    (flip j * M) x y = lead j x * M (turn j x) y := by
  simp [Matrix.mul_apply,flip,ite_mul]

lemma flip_flip (i j : Fin l) (x y : W l) : (flip i * flip j) x y =
    if turn j (turn i x) = y then ((lead i x * ((if i < j then -1 else 1) * lead j x):ℝ):ℂ)
      else 0 := by
  rw [flip_mul,flip,Matrix.of_apply,lead_turn]
  split <;> push_cast <;> simp

lemma flip_diag (j : Fin l) (x : W l) : flip j x x = 0 := by
  rw [flip,Matrix.of_apply,ite_eq_right]
  intro h
  have := congrFun h j
  rw [turn_same] at this
  simp at this

lemma flip_clifford : IsClifford (flip (l := l)) := by
  refine ⟨fun j => ?_,fun i j => ?_,fun j => ?_⟩
  · ext x y
    rw [conjTranspose_apply,flip,Matrix.of_apply,Matrix.of_apply]
    by_cases h : turn j x = y
    · rw [ite_eq_left h,ite_eq_left (turn_iff.mp h),← h,lead_turn]
      simp
    · rw [ite_eq_right h,ite_eq_right (fun g => h (turn_iff.mp g)),star_zero]
  · ext x y
    rw [Matrix.add_apply,flip_flip,flip_flip,turn_comm i j]
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl,turn_turn,ite_eq_right (lt_irrefl i),one_mul,lead_sq]
      by_cases h : x = y
      · subst y; simp [Matrix.ofNat_apply]; norm_num
      · simp [Matrix.ofNat_apply,h]
    · rw [ite_eq_right hij,Matrix.zero_apply]
      by_cases g : turn j (turn i x) = y
      swap
      · rw [ite_eq_right g,ite_eq_right g,add_zero]
      rw [ite_eq_left g,ite_eq_left g]
      rcases lt_or_gt_of_ne hij with h | h
      · rw [ite_eq_left h,ite_eq_right h.asymm]; push_cast; ring
      · rw [ite_eq_right h.asymm,ite_eq_left h]; push_cast; ring
  · exact sum_eq_zero fun x _ => flip_diag j x

lemma mark_mul (i : Fin l) (M : Op (W l)) (x y : W l) : (mark i * M) x y = sgn (x i) * M x y := by
  rw [mark,diagonal_mul]
lemma mul_mark (i : Fin l) (M : Op (W l)) (x y : W l) : (M * mark i) x y = M x y * sgn (y i) := by
  rw [mark,mul_diagonal]

lemma mark_sq (i : Fin l) : mark i * mark i = 1 := by
  rw [mark,diagonal_mul_diagonal,← diagonal_one]
  congr 1
  funext x
  rw [← Complex.ofReal_mul,sgn_mul_self,Complex.ofReal_one]

lemma mark_herm (i : Fin l) : (mark i).IsHermitian := by
  rw [IsHermitian,mark,diagonal_conjTranspose]
  exact congrArg diagonal (funext fun x => Complex.conj_ofReal _)

lemma mark_flip (i j : Fin l) : mark i * flip j * mark i = if j = i then -flip i else flip j := by
  ext x y
  rw [mul_mark,mark_mul]
  by_cases h : j = i
  · subst j
    rw [ite_eq_left rfl,Matrix.neg_apply,flip,Matrix.of_apply]
    split_ifs with g
    · rw [← g,turn_same,sgn_not,mul_right_comm,← Complex.ofReal_mul,mul_neg,sgn_mul_self]
      simp
    · simp
  · rw [ite_eq_right h,flip,Matrix.of_apply]
    split_ifs with g
    · rw [← g,turn_ne (Ne.symm h),mul_right_comm,← Complex.ofReal_mul,sgn_mul_self]
      simp
    · simp

variable (v : Fin l → ℝ)
def axis : Op (W l) := ∑ j, v j • flip j
/-- The rank-half projection. -/
def half : Op (W l) := (1/2:ℝ) • (1 + axis v)

lemma axis_mark (i : Fin l) : mark i * axis v * mark i = axis v - (2*v i) • flip i := by
  rw [axis,Finset.mul_sum,Finset.sum_mul]
  simp only [Matrix.mul_smul,Matrix.smul_mul,mark_flip]
  have e (j : Fin l) : v j • (if j = i then -flip i else flip j) =
      v j • flip j - (if j = i then (2*v i) • flip i else 0) := by
    split_ifs with h
    · subst j; module
    · rw [sub_zero]
  simp only [e,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true]

lemma axis_flip (i : Fin l) : axis v * flip i + flip i * axis v = (2*v i) • (1 : Op (W l)) := by
  have h := flip_clifford.mul_add_mul v (Pi.single i 1)
  have e : ∑ j, (Pi.single i 1 : Fin l → ℝ) j • flip j = flip i := by
    simp [Pi.single_apply,ite_smul]
  rw [e] at h
  rw [axis,h]
  simp [Pi.single_apply]

lemma axis_diag (x : W l) : axis v x x = 0 := by
  simp [axis,Matrix.sum_apply,flip_diag]

lemma axis_flip_diag (i : Fin l) (x : W l) : (axis v * flip i) x x = v i := by
  rw [axis,Finset.sum_mul,Matrix.sum_apply,sum_eq_single_of_mem i (mem_univ _)]
  · rw [Matrix.smul_mul,Matrix.smul_apply,flip_flip,turn_turn]
    simp [lead_sq]
  · intro j _ h
    rw [Matrix.smul_mul,Matrix.smul_apply,flip_flip,ite_eq_right (turn_twice h.symm x),smul_zero]

variable {v} (hv : ∑ j, v j^2 = 1)
include hv
lemma axis_sq : axis v * axis v = 1 := by rw [axis,flip_clifford.sq,hv,one_smul]

lemma half_proj : (half v).IsHermitian ∧ half v * half v = half v := by
  refine ⟨hermScale (isHermitian_one.add (flip_clifford.sum_isHermitian v)) _,?_⟩
  rw [half,smul_mul_smul_comm,add_mul,Matrix.one_mul,mul_add,Matrix.mul_one,axis_sq hv]
  module

lemma half_mark (i : Fin l) :
    half v * mark i * half v * mark i * half v = (1-v i^2) • half v := by
  have h1 := axis_sq hv
  have h2 := axis_flip v i
  have h3 : mark i * half v * mark i = half v - v i • flip i := by
    rw [half,Matrix.mul_smul,Matrix.smul_mul,mul_add,add_mul,Matrix.mul_one,mark_sq,axis_mark]
    module
  have h4 : half v * flip i * half v = v i • half v := by
    have e : flip i * axis v = (2*v i) • (1 : Op (W l)) - axis v * flip i := eq_sub_of_add_eq' h2
    have e' : axis v * flip i * axis v = (2*v i) • axis v - flip i := by
      rw [Matrix.mul_assoc,e,mul_sub,Matrix.mul_smul,Matrix.mul_one,← Matrix.mul_assoc,h1,
        Matrix.one_mul]
    rw [half,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,add_mul,Matrix.one_mul,mul_add,
      Matrix.mul_one,add_mul,e',e]
    module
  calc
    _ = half v * (mark i * half v * mark i) * half v := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [h3,mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,h4,(half_proj hv).2,(half_proj hv).2]
      module

lemma half_diag (i : Fin l) (x : W l) :
    (half v * mark i * half v) x x = ((1/2*(sgn (x i)*(1-v i^2)):ℝ):ℂ) := by
  have e : axis v * mark i * axis v = mark i - (2*v i) • (axis v * flip i * mark i) := by
    calc
      _ = axis v * (mark i * axis v * mark i) * mark i := by
        simp only [Matrix.mul_assoc,mark_sq,Matrix.mul_one]
      _ = _ := by
        rw [axis_mark,mul_sub,axis_sq hv,sub_mul,Matrix.one_mul,Matrix.mul_smul,Matrix.smul_mul]
  rw [half,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,add_mul,Matrix.one_mul,mul_add,
    Matrix.mul_one,add_mul,e]
  simp only [Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,mul_mark,mark_mul,axis_diag,
    axis_flip_diag,Complex.real_smul]
  rw [mark,diagonal_apply_eq]
  push_cast
  ring

omit hv in
/-- The one-saving code. -/
theorem one_saving (hl : 2 ≤ l) :
    ∃ R : W l → Op (W (l-1)), Sharp id R ((1+√(1-1/l))/2) := by
  have hl' : (2:ℝ) ≤ l := by exact_mod_cast hl
  let v : Fin l → ℝ := fun _ => √(1/l)
  have hvi (i) : v i^2 = 1/l := Real.sq_sqrt (by positivity)
  have hv : ∑ j, v j^2 = 1 := by
    simp only [hvi,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
  have ha : (0:ℝ) < 1-1/l := by
    have : (1:ℝ)/l ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hl'
    linarith only [this]
  let a := √(1-1/(l:ℝ))
  have ha0 : 0 < a := Real.sqrt_pos.mpr ha
  have ha2 : a^2 = 1-1/l := Real.sq_sqrt ha.le
  obtain ⟨hh,hP⟩ := half_proj hv
  have ht : (half v).trace = (Fintype.card (W (l-1)):ℂ) := by
    obtain ⟨k,rfl⟩ : ∃ k, l = k+1 := ⟨l-1,by omega⟩
    rw [half,trace_smul,trace_add,trace_one,axis,flip_clifford.trace_sum,add_zero,Complex.real_smul]
    simp [W,pow_succ]
    ring
  obtain ⟨V,hV,hVP⟩ := project_frame (E := W (l-1)) hh hP ht
  have hVP' : V * Vᴴ = half v := hVP
  let K : Bank (W (l-1)) (W l) := √(2:ℝ) • Vᴴ
  have hk (B : Op (W (l-1))) (x : W l) : (B * ket K x).trace = 2 * (V * B * Vᴴ) x x := by
    rw [ket_scale _ _ (by norm_num),Matrix.mul_smul,trace_smul,Complex.real_smul]
    congr 1
    have e : ket Vᴴ x = Vᴴ * compBasis (W l) x * V := by
      ext i j
      simp [compBasis,Matrix.mul_apply,diagonal_apply]
    rw [e,← Matrix.mul_assoc,trace_mul_comm,← Matrix.mul_assoc,← Matrix.mul_assoc,
      trace_mul_comm,basis_prob]
  have hu : UnitBank K := by
    intro x
    have h := hk 1 x
    rw [Matrix.one_mul,Matrix.mul_one,hVP'] at h
    rw [h,half,Matrix.smul_apply,Matrix.add_apply,Matrix.one_apply_eq,axis_diag,Complex.real_smul]
    norm_num
  refine ⟨ket K,fun x => hu.state x,fun i => ?_⟩
  let A : Op (W (l-1)) := a⁻¹ • (Vᴴ * mark i * V)
  have hA : A.IsHermitian := by
    apply hermScale
    rw [IsHermitian,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
      (mark_herm i).eq,Matrix.mul_assoc]
  have hAA : A * A = 1 := by
    have e : Vᴴ * mark i * V * (Vᴴ * mark i * V) = (1-v i^2) • (1 : Op (W (l-1))) := by
      calc
        _ = Vᴴ * (half v * mark i * half v * mark i * half v) * V := by
          have h1 : Vᴴ * half v = Vᴴ := by rw [← hVP',← Matrix.mul_assoc,hV,Matrix.one_mul]
          have h2 : half v * V = V := by rw [← hVP',Matrix.mul_assoc,hV,Matrix.mul_one]
          simp only [Matrix.mul_assoc,h2]
          simp only [← Matrix.mul_assoc,h1]
          rw [← hVP']
          simp only [Matrix.mul_assoc]
        _ = _ := by
          rw [half_mark hv,Matrix.mul_smul,Matrix.smul_mul,← hVP',← Matrix.mul_assoc,hV,
            Matrix.one_mul,hV]
    rw [smul_mul_smul_comm,e,smul_smul,hvi i,← ha2]
    rw [show a⁻¹*a⁻¹*a^2 = 1 by field_simp,one_smul]
  refine ⟨Frame.split A,Frame.split_projective hA hAA,fun x => ?_⟩
  refine Frame.split_ok hA hAA (hu x) ?_
  rw [hk]
  have e : V * A * Vᴴ = a⁻¹ • (half v * mark i * half v) := by
    simp only [A,Matrix.mul_smul,Matrix.smul_mul,← hVP',Matrix.mul_assoc]
  rw [e,Matrix.smul_apply,half_diag hv,hvi i,← ha2,id_eq,Complex.real_smul]
  rw [← Complex.ofReal_mul,show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,← Complex.ofReal_mul,Complex.ofReal_re]
  have e2 : sgn (x i) * (2*(a⁻¹*(1/2*(sgn (x i)*a^2)))) = (sgn (x i)*sgn (x i))*(a⁻¹*a^2) := by ring
  rw [e2,sgn_mul_self,show a⁻¹*a^2 = a by field_simp,Real.sqrt_sq ha0.le]
  linarith only

end FrontierB.Saving
open FrontierB.Saving

/-- Two equal blocks save two qubits. -/
theorem two_saving_code {l : ℕ} (hl : 2 ≤ l) :
    ∃ R : W (l+l) → Op (W (l-1) × W (l-1)), Sharp id R ((1+√(1-1/l))/2) := by
  obtain ⟨R,h⟩ := one_saving hl
  exact ⟨_,h.append h⟩

/-- Three equal one-saving blocks attain the three-saving bias bound. -/
theorem three_saving_projective {l : ℕ} (hl : 2 ≤ l) :
    ∃ ρ : W (l+l+l) → Op (W (l+l+l-3)),
      IsProjectivePureQRAC (l+l+l) (l+l+l-3) ((1+√(1-3/((l+l+l:ℕ):ℝ)))/2) ρ := by
  obtain ⟨R,h⟩ := one_saving hl
  have h3 := (h.append h).append h
  have e : (1:ℝ)-3/((l+l+l:ℕ):ℝ) = 1-1/l := by
    have : (l:ℝ) ≠ 0 := by exact_mod_cast (by omega : l ≠ 0)
    push_cast; field_simp; ring
  rw [e]
  refine ⟨_,(h3.relabel (E := W (l+l+l-3)) (Fintype.equivOfCardEq ?_)).toQRAC⟩
  simp only [Fintype.card_prod,W,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,← pow_add]
  congr 1
  omega

end C24
end
