import Wave2.Interference

/-! A 416-dimensional coherent code for the distinguished inputs of the
sixteen-bit example. The first sector reports a frame label and seed.
The second sector carries an orthonormal pair in a Clifford eigenspace. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24.Small

abbrev A := Fin 2 × (Fin 5 × W 4)
abbrev B := Fin 4 × W 6
abbrev Space := A ⊕ B
abbrev Input := Fin 5 × Bool × W 4 × W 6 × Fin 2
abbrev Family := Frames 5 2 (Fin 4)

def pack : Fin 2 × W 4 ≃ W 5 :=
  Fintype.equivOfCardEq (by simp [W])

def word (e : Edges 5) : Input → W 16 :=
  fun ⟨j,s,y,z,l⟩ => Fin.append (e.word j s) (Fin.append z (pack (l,y)))

lemma word_injective (e : Edges 5) : Function.Injective (word e) := by
  rintro ⟨j,s,y,z,l⟩ ⟨j',s',y',z',l'⟩ h
  have ha : e.word j s = e.word j' s' := by
    funext i
    simpa only [word,Fin.append_left] using congrFun h (Fin.castAdd 11 i)
  have hz : z = z' := by
    funext i
    simpa only [word,Fin.append_right,Fin.append_left] using
      congrFun h (Fin.natAdd 5 (Fin.castAdd 5 i))
  have hl : pack (l,y) = pack (l',y') := by
    funext i
    simpa only [word,Fin.append_right] using congrFun h (Fin.natAdd 5 (Fin.natAdd 6 i))
  have hj := e.sep _ _ _ _ ha
  subst j'
  have hs : s = s' := by simpa only [e.self] using congrFun ha j
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (pack.injective hl)
  subst s' z'
  rfl

def L (j : Fin 5) (y : W 4) : Bank A (Fin 2) := tag (j,y)
def R (F : Family) (j : Fin 5) (s : Bool) (z : W 6) : Bank B (Fin 2) :=
  tag (D := Fin 4) z * F.V j s

def bank (F : Family) (j : Fin 5) (s : Bool) (y : W 4) (z : W 6) : Bank Space (Fin 2) :=
  √(1/2 : ℝ) • fromRows (L j y) (R F j s z)

def code (F : Family) : Input → Op Space :=
  fun ⟨j,s,y,z,l⟩ => ket (bank F j s y z) l

variable (F : Family) (j : Fin 5) (s : Bool) (y : W 4) (z : W 6) (l : Fin 2)

lemma R_iso : (R F j s z)ᴴ * R F j s z = 1 := by
  rw [R,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (tag (D := Fin 4) z)ᴴ,
    tag_iso,Matrix.one_mul,F.iso]

lemma norm : (ket (bank F j s y z) l).trace = 1 := by
  have ha : (ket (L j y) l).trace = 1 := trace_col (tag_iso (j,y)) l
  have hb : (ket (R F j s z) l).trace = 1 := trace_col (R_iso F j s z) l
  rw [bank,ket_scale _ _ (by norm_num),ket_cat,trace_smul,trace_fromBlocks,ha,hb]
  norm_num [Complex.real_smul]

lemma moment (M : Test Bool A) (N : Test Bool B) :
    ev (joinM M N) (ket (bank F j s y z) l) sgn =
      (1/2 : ℝ) * (ev M (ket (L j y) l) sgn + ev N (ket (R F j s z) l) sgn) := by
  rw [bank,ket_scale _ _ (by norm_num),ev_smul,ket_cat,ev_join]

lemma ev_L (M : Fin 5 × W 4 → Test Bool (Fin 2)) :
    ev (flags M) (ket (L j y) l) sgn = ev (M (j,y)) (ket (1 : Op (Fin 2)) l) sgn := by
  simpa only [Matrix.mul_one,L] using ev_flags M (j,y) (1 : Op (Fin 2)) l sgn

lemma ev_const_bit {D : Type} [Fintype D] [DecidableEq D] {S : Op D} (h : S.trace = 1)
    (t : Bool) : ev (fun b => if t = b then 1 else 0) S sgn = sgn t := by
  cases t <;> simp [ev_sum,h]

lemma ev_fair : ev (proj pauli 0) (ket (1 : Op (Fin 2)) l) sgn = 0 := by
  rw [ev,proj_pay]
  simp only [trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
  fin_cases l <;> simp [pauli]

lemma ev_bit (g : Fin 2 → Bool) : ev (basisBit g) (ket (1 : Op (Fin 2)) l) sgn = sgn (g l) := by
  rw [basisBit,ev_send,ev_sum]
  fin_cases l <;> simp [basis_prob,Matrix.one_apply]

/-- Complement the classical tag. This involution has zero compression
on each individual tag subspace. -/
def swap (a : B) : B := (a.1,fun i => !(a.2 i))
def X : Op B := inc swap
def fair : Test Bool B := proj (fun _ : Fin 1 => X) 0

lemma swap_inv : Function.Involutive swap := by
  intro a
  simp [swap]

lemma X_herm : Xᴴ = X := by
  ext a b
  have he : b = swap a ↔ a = swap b := eq_comm.trans swap_inv.eq_iff
  simp [X,inc,he]

lemma fair_projective : IsProjectivePOVM fair := by
  have hx : X * X = 1 := by
    have h : Xᴴ * X = 1 := inc_iso swap_inv.injective
    rwa [X_herm] at h
  have hs (b : Bool) : fair b * fair b = fair b := by
    rw [fair,proj,smul_mul_smul_comm,add_mul,Matrix.one_mul,mul_add,Matrix.mul_one,
      smul_mul_smul_comm,hx,sgn_mul_self]
    module
  refine ⟨⟨fun b => psd_of_projection ?_ (hs b),?_⟩,hs⟩
  · rw [IsHermitian,fair,proj,conjTranspose_smul,conjTranspose_add,conjTranspose_smul,
      star_trivial,star_trivial,conjTranspose_one,X_herm]
  · rw [Fintype.sum_bool,fair,proj,proj,sgn_true,sgn_false]
    module

lemma fair_ev : ev fair (ket (R F j s z) l) sgn = 0 := by
  have h : (tag (D := Fin 4) z)ᴴ * X * tag (D := Fin 4) z = 0 := by
    rw [tag,inc_pull]
    ext a b
    have hn : z ≠ fun i => !(z i) := by
      intro he
      have hh := congrFun he 0
      cases hz : z 0 <;> simp [hz] at hh
    simp [X,inc,swap,hn]
  rw [R,ket_mul,← ev_pull,ev,pay_pull,fair,proj_pay,h,Matrix.zero_mul,trace_zero,
    Complex.zero_re]

end C24.Small
end
