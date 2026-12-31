import Frontier.Walsh

/-! A coherent bank with forty flag coordinates and sixteen Clifford
coordinates. Kronecker products separate the three majority bits. -/
open Matrix Finset
open scoped ComplexOrder Kronecker
noncomputable section
namespace C24.Frontier.Nine
set_option synthInstance.maxSize 512
abbrev A := Fin 2 × Fin 5
abbrev B := Fin 4
abbrev Space := (A × L) ⊕ (B × L)
abbrev Family := Frames 5 2 B
abbrev Seed := Fin 2 × Z
abbrev Input := Fin 5 × Bool × Seed

def bit : Fin 2 ≃ Bool := Fintype.equivOfCardEq (by norm_num)
def tail (z : Seed) : W 4 := Fin.cons (bit z.1) (suffix z.2)
def word (e : Edges 5) (u : Input) : W 9 := Fin.append (e.word u.1 u.2.1) (tail u.2.2)

lemma tail_inj : Function.Injective tail := by
  rintro ⟨a,z⟩ ⟨a',z'⟩ h
  have ha : bit a = bit a' := by simpa only [tail,Fin.cons_zero] using congrFun h 0
  have hz : suffix z = suffix z' := by
    funext i
    simpa only [tail,Fin.cons_succ] using congrFun h i.succ
  rw [bit.injective ha,suffix_inj hz]

lemma word_inj (e : Edges 5) : Function.Injective (word e) := by
  rintro ⟨i,s,z⟩ ⟨j,t,w⟩ h
  have hi : e.word i s = e.word j t := by
    funext l
    simpa only [word,Fin.append_left] using congrFun h (Fin.castAdd 4 l)
  have ht : tail z = tail w := by
    funext l
    simpa only [word,Fin.append_right] using congrFun h (Fin.natAdd 5 l)
  obtain rfl := e.sep _ _ _ _ hi
  have hh := congrFun hi i
  rw [e.self,e.self] at hh
  rw [hh,tail_inj ht]

variable {D E U V : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]

omit [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E] in
lemma kron_ket (H : Bank D U) (J : Bank E V) (u : U) (v : V) :
    ket (H ⊗ₖ J) (u,v) = ket H u ⊗ₖ ket J v := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp only [ket_apply,kronecker_apply,star_mul']
  ring

def first (M : Test Bool D) (y : Bool) := M y ⊗ₖ (1:Op E)
def last (D : Type) [DecidableEq D] (M : Test Bool E) (y : Bool) := (1:Op D) ⊗ₖ M y

lemma first_pvm {M : Test Bool D} (h : IsProjectivePOVM M) :
    IsProjectivePOVM (first (E := E) M) := by
  refine ⟨⟨fun b => (h.1.posSemidef b).kronecker PosSemidef.one,?_⟩,fun b => ?_⟩
  · rw [Fintype.sum_bool,first,first,← add_kronecker,← Fintype.sum_bool,h.1.sum_eq_one,
      one_kronecker_one]
  · rw [first,← mul_kronecker_mul,h.2,Matrix.one_mul]

lemma last_pvm {M : Test Bool E} (h : IsProjectivePOVM M) :
    IsProjectivePOVM (last D M) := by
  refine ⟨⟨fun b => PosSemidef.one.kronecker (h.1.posSemidef b),?_⟩,fun b => ?_⟩
  · rw [Fintype.sum_bool,last,last,← kronecker_add,← Fintype.sum_bool,h.1.sum_eq_one,
      one_kronecker_one]
  · rw [last,← mul_kronecker_mul,h.2,Matrix.one_mul]

lemma first_ev (M : Test Bool D) (R : Op D) {S : Op E} (hs : S.trace = 1) :
    ev (first M) (R ⊗ₖ S) sgn = ev M R sgn := by
  simp only [ev_sum,first,← mul_kronecker_mul,Matrix.one_mul,trace_kronecker,hs,mul_one]

lemma last_ev (M : Test Bool E) {R : Op D} (hr : R.trace = 1) (S : Op E) :
    ev (last D M) (R ⊗ₖ S) sgn = ev M S sgn := by
  simp only [ev_sum,last,← mul_kronecker_mul,trace_kronecker,hr,one_mul]

def left (j : Fin 5) : Bank A (Fin 2) := tag j
def bank (F : Family) (j : Fin 5) (s : Bool) : Bank Space Seed :=
  √(1/2:ℝ) • fromRows (left j ⊗ₖ low) (F.V j s ⊗ₖ high)
def code (F : Family) (u : Input) := ket (bank F u.1 u.2.1) u.2.2

variable (F : Family) (j : Fin 5) (s : Bool) (a : Fin 2) (z : Z)

lemma left_trace : (ket (left j) a).trace = 1 := trace_col (tag_iso j) a
lemma right_trace : (ket (F.V j s) a).trace = 1 := trace_col (F.iso j s) a

lemma bank_unit : UnitBank (bank F j s) := by
  rintro ⟨a,z⟩
  rw [bank,ket_scale _ _ (by norm_num),ket_cat,kron_ket,kron_ket,trace_smul,trace_fromBlocks,
    trace_kronecker,trace_kronecker,left_trace,right_trace,low_unit z,high_unit z,Complex.real_smul]
  norm_num

lemma moment (M : Test Bool (A × L)) (N : Test Bool (B × L)) :
    ev (joinM M N) (code F (j,s,a,z)) sgn =
      (1/2:ℝ) * (ev M (ket (left j) a ⊗ₖ ket low z) sgn +
        ev N (ket (F.V j s) a ⊗ₖ ket low z) sgn) := by
  change ev _ (ket (bank F j s) (a,z)) _ = _
  rw [bank,ket_scale _ _ (by norm_num),ev_smul,ket_cat,ev_join,kron_ket,kron_ket,same]

end C24.Frontier.Nine
end
