import Frontier.CliffordBits

/-! The antipodal matching of the four-cube. On each face, each of the
three transverse directions occurs exactly once. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24.Frontier.Four

abbrev J := Fin 4
abbrev F := J × Bool
abbrev X := F × Bool
abbrev Face := Fin 2 × F

def base : J → W 4 := ![![false,false,false,false], ![false,false,false,true],
  ![false,true,false,false], ![true,true,false,false]]
def mark (e : F) : W 4 := fun i => xor e.2 (base e.1 i)
def word (u : X) : W 4 := fun i => if i=u.1.1 then u.2 else mark u.1 i

lemma self (d : J) (a s : Bool) : word ((d,a),s) d = s := by simp [word]

lemma other (u : X) (i : J) (h : i ≠ u.1.1) : word u i = mark u.1 i :=
  ite_eq_right h

lemma inj : Function.Injective word := by
  have h : ∀ a b : X, word a = word b → a=b := by decide
  exact fun _ _ => h _ _

def index : X ≃ W 4 :=
  Equiv.ofBijective word ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨inj,by norm_num [X,F,J,W]⟩)

def axis (l d : J) : Fin 3 :=
  if h : d.val < l.val then ⟨d.val,by omega⟩ else ⟨d.val-1,by omega⟩

lemma axis_id : ∀ l : J, ∀ j : Fin 3, axis l (l.succAbove j) = j := by decide
lemma axis_inj : ∀ l i j : J, i ≠ l → j ≠ l → axis l i = axis l j → i=j := by decide

lemma balance (d l : J) (f : Bool → ℝ) :
    ∑ a : Bool, f (mark (d,a) l) = ∑ a : Bool, f a := by
  cases h : base d l <;> simp [mark,h,add_comm]

variable {D : Type} [Fintype D] [DecidableEq D] {P : Prop} {R : X → Op D} {b t : ℝ}

def cap (R : X → Op D) (t : ℝ) :=
  ∀ M : Test (W 4) D, IsPOVM M → ∑ u, score (word u) u.1.1 M (R u) ≤ 16*t

lemma cap.fit (hr : Sep P word R (fun _ _ => b)) (hc : cap R t)
    {m : ℕ} (hd : Fintype.card D ≤ 2^m) :
    ∃ ρ : W 4 → Op (W m), IsQRAC 4 m ((1+b)/2) ρ ∧
      (P → IsProjectiveQRAC 4 m ((1+b)/2) ρ) ∧
      ∀ Q, IsPOVM Q → ∃ x i, bias Q ρ x i ≤ t := by
  have hx := hr.changeIndex index.symm
  have hw : word ∘ index.symm = id := funext fun y => index.apply_symm_apply y
  rw [hw] at hx
  have hb : Sep P id (R ∘ index.symm) (fun _ _ => 2*((1+b)/2)-1) := by
    apply hx.weaken id
    intro u i
    simp only [Function.comp_apply]
    linarith
  apply hb.fit hd
  intro M hM
  by_contra! bad
  have h : ∑ _u : X, t < ∑ u, score (word u) u.1.1 M (R u) :=
    sum_lt_sum_of_nonempty univ_nonempty fun u _ => by
      have he := bad (index u) u.1.1
      rw [Function.comp_apply,index.symm_apply_apply] at he
      exact he
  norm_num [X,F,J] at h
  exact (hc M hM).not_gt h

lemma cap.mix {E : Type} [Fintype E] [DecidableEq E] {S : X → Op E} {a u : ℝ}
    (hR : cap R t) (hS : cap S u) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    cap (fun z => mix a (R z) (S z)) (a*t+(1-a)*u) := by
  intro M hM
  simp only [score_mix,sum_add_distrib,← Finset.mul_sum]
  linarith only [mul_le_mul_of_nonneg_left (hR _ hM.left) ha,
    mul_le_mul_of_nonneg_left (hS _ hM.right) (sub_nonneg.mpr ha')]

lemma cap.mono {s : ℝ} (h : cap R t) (ht : t ≤ s) : cap R s :=
  fun M hM => (h M hM).trans (by linarith)

def flag (C : Coin P D) (u : X) := C.flagState u.1

lemma flag_sep (C : Coin P D) :
    Sep P word (flag C) (fun u i => if i=u.1.1 then 0 else 1) :=
  C.flag_sep Prod.fst mark word Prod.fst other

lemma flag_cap (C : Coin P D) : cap (flag C) 0 := by
  intro M _
  rw [Fintype.sum_prod_type]
  simp [flag,score,word]

def faceTest (i : J) (e : F) : Test Bool (Fin 2) :=
  if i=e.1 then det _ e.2 else proj pauli (axis e.1 i)

lemma face_pvm (i : J) : IsProjectivePOVM (flags (faceTest i)) := by
  refine IsProjectivePOVM.flags fun e => ?_
  unfold faceTest
  split
  · exact det_pvm _ _
  · exact pauli_clifford.proj_pvm _

def piece (u : X) (l : J) : Op Face :=
  liftR (tag (l, mark u.1 l)) (proj pauli (axis l u.1.1) u.2)

def face (u : X) : Op Face := (1/3:ℝ) • ∑ l ∈ univ.erase u.1.1, piece u l

lemma piece_den (u : X) (l : J) : density (piece u l) :=
  (proj_density _ _).lift (tag_iso _)

lemma face_den (u : X) : density (face u) := by
  refine ⟨(posSemidef_sum _ fun l _ => (piece_den u l).1).smul (by norm_num),?_⟩
  rw [face,trace_smul,trace_sum]
  simp only [fun l => (piece_den u l).2,sum_const,card_erase_of_mem (mem_univ _),card_univ,
    Fintype.card_fin,nsmul_eq_mul,Complex.real_smul]
  norm_num [J]

lemma piece_ev (u : X) (l i : J) (hl : l ≠ u.1.1) :
    sgn (word u i) * ev (flags (faceTest i)) (piece u l) sgn =
      if i=u.1.1 then 1 else if l=i then 1 else 0 := by
  rw [piece,flags_ev,faceTest]
  by_cases hi : i = u.1.1
  · subst i
    simp [Ne.symm hl,pauli_ev,word]
  rw [other u i hi]
  by_cases hh : i=l
  · subst i
    simp [det_ev (proj_density _ _).2,hl]
  have hh' : axis l i ≠ axis l u.1.1 := fun he => hi (axis_inj l _ _ hh hl.symm he)
  simp [hh,Ne.symm hh,hh',hi,pauli_ev]

lemma face_sep : Sep P word face (fun u i => if i=u.1.1 then 1 else 1/3) := by
  refine ⟨face_den,fun i => ⟨_,(face_pvm i).1,fun _ => face_pvm i,fun u => ?_⟩⟩
  have he : sgn (word u i) * ev (flags (faceTest i)) (face u) sgn =
      1/3 * ∑ l ∈ univ.erase u.1.1,
        (if i=u.1.1 then 1 else if l=i then 1 else 0) := by
    rw [face,ev_smul,mul_left_comm]
    congr 1
    unfold ev
    rw [Finset.mul_sum,trace_sum,Complex.re_sum,Finset.mul_sum]
    exact sum_congr rfl fun l hl => piece_ev u l i (mem_erase.mp hl).1
  rw [he]
  by_cases h : i=u.1.1
  · simp [h,J]
  · simp [h]

end C24.Frontier.Four
end
