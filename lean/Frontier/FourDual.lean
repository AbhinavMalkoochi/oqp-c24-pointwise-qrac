import Frontier.FourMatching

/-! Exact signed sums for the matching adversary. In each face the
three-dimensional Pauli bound is applied after compressing the POVM. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24.Frontier.Four

abbrev localTest (M : Test (W 4) Face) (l : J) (b : Bool) :=
  pull (tag (l,b)) M

def value (M : Test (W 4) Face) (l d : J) (b : Bool) :=
  ev (localTest M l b) (pauli (axis l d)) (fun y => sgn (y d))

lemma face_pair (M : Test (W 4) Face) (d : J) (a : Bool) :
    ∑ s, score (word ((d,a),s)) d M (face ((d,a),s)) =
      1/3 * ∑ l ∈ univ.erase d, value M l d (mark (d,a) l) := by
  let f : W 4 → ℝ := fun y => sgn (y d)
  have h (s : Bool) : ev M (face ((d,a),s)) f =
      1/3 * ∑ l ∈ univ.erase d,
        ev (localTest M l (mark (d,a) l)) (proj pauli (axis l d) s) f := by
    rw [face,ev_smul]
    congr 1
    simp only [ev,Finset.mul_sum,trace_sum,Complex.re_sum]
    apply sum_congr rfl
    intro l _
    exact (ev_pull _ _ _ _).symm
  rw [Fintype.sum_bool,score,score,self,self,sgn_true,sgn_false,h true,h false]
  simp only [value,← ev_proj,sum_sub_distrib,f]
  ring

lemma erase_ite (d : J) (f : J → ℝ) :
    ∑ l ∈ univ.erase d, f l = ∑ l, if l=d then 0 else f l := by
  rw [← add_sum_erase univ (fun l => if l=d then 0 else f l) (mem_univ d),
    ite_eq_left rfl,zero_add]
  exact sum_congr rfl fun l hl => (ite_eq_right (mem_erase.mp hl).1).symm

lemma rearrange (f : J → J → Bool → ℝ) :
    ∑ d, ∑ a : Bool, ∑ l ∈ univ.erase d, f l d (mark (d,a) l) =
      ∑ l, ∑ a : Bool, ∑ d ∈ univ.erase l, f l d a := by
  simp_rw [erase_ite]
  have he (d : J) : ∑ a, ∑ l, (if l=d then 0 else f l d (mark (d,a) l)) =
      ∑ l, ∑ a, if d=l then 0 else f l d a := by
    rw [sum_comm]
    apply sum_congr rfl
    intro l _
    by_cases h : l=d
    · subst l; simp
    · simp only [ite_eq_right h,ite_eq_right (Ne.symm h),balance]
  simp_rw [he]
  rw [sum_comm]
  exact sum_congr rfl fun l _ => sum_comm

lemma face_local {M : Test (W 4) Face} (hM : IsPOVM M) (l : J) (a : Bool) :
    ∑ d ∈ univ.erase l, value M l d a ≤ 2*√3 := by
  have h := cliff_bound pauli_clifford (hM.pull (tag_iso (l,a)))
    (fun y j => y (l.succAbove j))
  rw [erase_ite,Fin.sum_univ_succAbove _ l,ite_eq_left rfl,zero_add]
  simp only [ite_eq_right (Fin.succAbove_ne l _),value,axis_id]
  rw [mul_comm]
  simpa only [Fintype.card_fin,Nat.cast_ofNat] using h

lemma face_cap : cap face (√3/3) := by
  intro M hM
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,face_pair,← Finset.mul_sum,rearrange]
  have hs := sum_le_sum (s := univ) fun l _ => sum_le_sum (s := univ) fun a _ =>
    face_local hM l a
  simp only [sum_const,card_univ,Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat] at hs
  linarith only [hs]

abbrev Gens := Fin 4 → Op (Fin 4)
def balanced (G : Gens) (u : X) :=
  (1/4:ℝ) • bloch G (fun i => sgn (word u i)/2)

lemma balanced_den {G : Gens} (hG : IsClifford G) (u : X) :
    density (balanced G u) := by
  refine ⟨(bloch_posSemidef hG (by norm_num [div_pow])).smul (by norm_num),?_⟩
  rw [balanced,trace_smul,trace_bloch hG,Complex.real_smul]
  norm_num

lemma balanced_sep {G : Gens} (hG : IsClifford G) {P : Prop} :
    Sep P word (balanced G) (fun _ _ => 1/2) := by
  refine ⟨balanced_den hG,fun i => ⟨_,(hG.proj_pvm i).1,fun _ => hG.proj_pvm i,fun u => ?_⟩⟩
  rw [balanced,ev_smul,ev,proj_pay,hG.bloch_moment]
  cases word u i <;> norm_num

lemma balanced_diff (G : Gens) (d : J) (a : Bool) :
    balanced G ((d,a),false) - balanced G ((d,a),true) = (1/4:ℝ) • G d := by
  rw [balanced,balanced,← smul_sub,bloch,bloch,add_sub_add_left_eq_sub,← sum_sub_distrib]
  congr 1
  rw [sum_eq_single d]
  · rw [self,self,sgn_false,sgn_true]
    module
  · intro j _ hj
    simp [word,hj]
  · simp

lemma balanced_pair (G : Gens) (M : Test (W 4) (Fin 4)) (d : J) (a : Bool) :
    ∑ s, score (word ((d,a),s)) d M (balanced G ((d,a),s)) =
      1/4 * ev M (G d) (fun y => sgn (y d)) := by
  rw [Fintype.sum_bool,score,score,self,self,sgn_true,sgn_false,neg_one_mul,one_mul,add_comm,
    ← sub_eq_add_neg,← ev_smul]
  simp only [ev,← Complex.sub_re,← trace_sub,← Matrix.mul_sub,balanced_diff]

lemma balanced_cap {G : Gens} (hG : IsClifford G) : cap (balanced G) (1/4) := by
  intro M hM
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,balanced_pair,sum_const,card_univ,Fintype.card_bool,
    nsmul_eq_mul,← Finset.mul_sum]
  have hb := cliff_bound hG hM id
  norm_num at hb
  push_cast
  linarith only [hb]

lemma classical_cap : cap (fun u => compBasis (W 4) (word u)) 1 := by
  intro M hM
  have h := sum_le_sum (s := univ) fun u _ => score_le_one hM
    ((basis_povm (W 4)).posSemidef (word u)) (basis_state _).2 (word u) u.1.1
  simpa [X,F,J] using h

end C24.Frontier.Four
end
