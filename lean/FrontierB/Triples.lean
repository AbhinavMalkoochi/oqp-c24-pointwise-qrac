import FrontierB.Marked
import Frontier.PauliPlane
import Frontier.WorstCase

/-! The marked-triple code. Coordinates are labelled by all nonzero elements of
a group of exponent two, and the mark of a word is its syndrome. On every line
`{i, j, i+j}` and every codeword a qubit trine carries six neighbouring words.
Each wrong unmarked bit costs `1/4`; the marked bit is separately exact. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24
namespace FrontierB.Triples
open Frontier FrontierB.Marked

variable {n : ℕ} {V : Type} [AddCommGroup V]

/-- Coordinates labelled by the nonzero elements of an elementary 2-group. -/
structure Labels (n : ℕ) (V : Type) [AddCommGroup V] where
  lab : Fin n → V
  inj : Function.Injective lab
  ne : ∀ i, lab i ≠ 0
  onto : ∀ v, v ≠ 0 → ∃ i, lab i = v
  two : ∀ v : V, v+v = 0

/-- The word with a single one. -/
def hit (i : Fin n) : W n := fun j => decide (j=i)

namespace Labels
variable (L : Labels n V)

def syn (x : W n) : V := ∑ i, if x i then L.lab i else 0

lemma syn_xor (x y : W n) : L.syn (fun j => x j ^^ y j) = L.syn x+L.syn y := by
  unfold syn
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have h (a b : Bool) : (if a ^^ b then L.lab i else 0) =
      (if a then L.lab i else 0)+if b then L.lab i else 0 := by
    cases a <;> cases b <;> simp [L.two]
  exact h _ _

lemma syn_hit (i : Fin n) : L.syn (hit i) = L.lab i := by simp [syn,hit]

lemma add_ne {i j : Fin n} (h : i ≠ j) : L.lab i+L.lab j ≠ 0 := fun h0 =>
  h (L.inj (add_right_cancel (h0.trans (L.two (L.lab j)).symm)))

abbrev Pair (n : ℕ) := {z : Fin n × Fin n // z.1 ≠ z.2}
abbrev Code := {c : W n // L.syn c = 0}
def Flag := Pair n × L.Code

section
variable [DecidableEq V]
instance : Fintype L.Flag := inferInstanceAs (Fintype (Pair n × L.Code))
instance : DecidableEq L.Flag := inferInstanceAs (DecidableEq (Pair n × L.Code))
end

def third (z : Pair n) : Fin n := (L.onto _ (L.add_ne z.2)).choose
lemma lab_third (z : Pair n) : L.lab (L.third z) = L.lab z.1.1+L.lab z.1.2 :=
  (L.onto _ (L.add_ne z.2)).choose_spec

def pt (z : Pair n) : Fin 3 → Fin n := ![z.1.1,z.1.2,L.third z]

lemma pt_sum (z : Pair n) : L.lab (L.pt z 0)+L.lab (L.pt z 1)+L.lab (L.pt z 2) = 0 := by
  change L.lab z.1.1+L.lab z.1.2+L.lab (L.third z) = 0
  rw [L.lab_third,L.two]

lemma pt_inj (z : Pair n) : Function.Injective (L.pt z) := by
  have h01 : L.pt z 0 ≠ L.pt z 1 := z.2
  have h02 : L.pt z 0 ≠ L.pt z 2 := fun h => L.ne (L.pt z 1) (by
    have := L.pt_sum z
    rw [← h,add_right_comm,L.two,zero_add] at this
    exact this)
  have h12 : L.pt z 1 ≠ L.pt z 2 := fun h => L.ne (L.pt z 0) (by
    have := L.pt_sum z
    rw [← h,add_assoc,L.two,add_zero] at this
    exact this)
  intro r s h
  fin_cases r <;> fin_cases s <;> first
    | rfl
    | exact absurd h h01
    | exact absurd h h02
    | exact absurd h h12
    | exact absurd h h01.symm
    | exact absurd h h02.symm
    | exact absurd h h12.symm

/-- Two points determine the line and its order. -/
lemma pair_ext {z t : Pair n} {r s : Fin 3} (hrs : r ≠ s) (h : L.pt z r = L.pt t r)
    (h' : L.pt z s = L.pt t s) : z = t := by
  have e := (L.pt_sum z).trans (L.pt_sum t).symm
  have key : L.pt z 0 = L.pt t 0 ∧ L.pt z 1 = L.pt t 1 := by
    fin_cases r <;> fin_cases s <;> first
      | exact absurd rfl hrs
      | exact ⟨h,h'⟩
      | exact ⟨h',h⟩
      | (change L.pt z 0 = L.pt t 0 at h; change L.pt z 2 = L.pt t 2 at h'
         rw [h,h',add_left_inj,add_right_inj] at e; exact ⟨h,L.inj e⟩)
      | (change L.pt z 0 = L.pt t 0 at h'; change L.pt z 2 = L.pt t 2 at h
         rw [h,h',add_left_inj,add_right_inj] at e; exact ⟨h',L.inj e⟩)
      | (change L.pt z 1 = L.pt t 1 at h; change L.pt z 2 = L.pt t 2 at h'
         rw [h,h',add_left_inj,add_left_inj] at e; exact ⟨L.inj e,h⟩)
      | (change L.pt z 1 = L.pt t 1 at h'; change L.pt z 2 = L.pt t 2 at h
         rw [h,h',add_left_inj,add_left_inj] at e; exact ⟨L.inj e,h'⟩)
  exact Subtype.ext (Prod.ext key.1 key.2)

/-- The codeword supported on a line. -/
def line (z : Pair n) : W n := fun j => (hit (L.pt z 0) j ^^ hit (L.pt z 1) j) ^^ hit (L.pt z 2) j

lemma syn_line (z : Pair n) : L.syn (L.line z) = 0 := by
  unfold line
  rw [L.syn_xor (fun j => hit (L.pt z 0) j ^^ hit (L.pt z 1) j),L.syn_xor,L.syn_hit,L.syn_hit,
    L.syn_hit,L.pt_sum]

/-- The codeword adjacent to a word of the block. -/
def base (f : L.Flag) (s : Bool) : W n := fun j => f.2.1 j ^^ (s && L.line f.1 j)
lemma syn_base (f : L.Flag) (s : Bool) : L.syn (L.base f s) = 0 := by
  unfold base
  cases s
  · simpa using f.2.2
  · simpa only [Bool.true_and,L.syn_xor,L.syn_line,add_zero] using f.2.2

def word (f : L.Flag) (u : Fin 3 × Bool) : W n :=
  fun j => L.base f u.2 j ^^ hit (L.pt f.1 u.1) j

lemma syn_word (f : L.Flag) (u) : L.syn (L.word f u) = L.lab (L.pt f.1 u.1) := by
  unfold word
  rw [L.syn_xor,L.syn_base,L.syn_hit,zero_add]

lemma word_on (f : L.Flag) (u : Fin 3 × Bool) (r : Fin 3) :
    L.word f u (L.pt f.1 r) = ((f.2.1 (L.pt f.1 r) ^^ u.2) ^^ decide (r=u.1)) := by
  have hh (s : Fin 3) : hit (L.pt f.1 s) (L.pt f.1 r) = decide (r=s) := by
    simp only [hit,(L.pt_inj f.1).eq_iff]
  have hl : L.line f.1 (L.pt f.1 r) = true := by
    simp only [line,hh]
    fin_cases r <;> rfl
  rw [word,base,hl,hh,Bool.and_true]

lemma word_off (f : L.Flag) (u : Fin 3 × Bool) {j : Fin n} (h : ∀ r, L.pt f.1 r ≠ j) :
    L.word f u j = f.2.1 j := by
  have hh (s : Fin 3) : hit (L.pt f.1 s) j = false := by simpa [hit] using (h s).symm
  simp only [word,base,line,hh,Bool.xor_false,Bool.and_false]

/-- A word of the block and one further point determine the flag. -/
lemma flag_ext {f g : L.Flag} {u : Fin 3 × Bool} {r : Fin 3} (hr : r ≠ u.1)
    (h : L.word f u = L.word g u) (h' : L.pt f.1 r = L.pt g.1 r) : f = g := by
  have h0 : L.pt f.1 u.1 = L.pt g.1 u.1 := L.inj (by rw [← L.syn_word,← L.syn_word,h])
  have h1 : f.1 = g.1 := L.pair_ext hr h' h0
  refine Prod.ext h1 (Subtype.ext (funext fun j => ?_))
  have := congrFun h j
  simpa only [word,base,h1,Bool.xor_left_inj] using this

end Labels

/-! ### The qubit trine -/

def dir (r : Fin 3) (l : Fin 3) : ℝ := (if l=r then √(3/2) else 0)-√(3/2)/3

lemma dir_dot (r s : Fin 3) : ∑ l, dir r l*dir s l = if r=s then 1 else -(1/2) := by
  have h : √(3/2:ℝ)*√(3/2) = 3/2 := Real.mul_self_sqrt (by norm_num)
  unfold dir
  generalize √(3/2:ℝ) = a at *
  fin_cases r <;> fin_cases s <;> simp [Fin.sum_univ_three] <;> linarith only [h]

lemma signed_unit (a : ℝ) (ha : a^2 = 1) (r : Fin 3) : ∑ l, (a*dir r l)^2 ≤ 1 := by
  have h := dir_dot r r
  simp only [mul_pow,ha,one_mul]
  simpa only [pow_two,↓reduceIte] using h.le

def tau (u : Fin 3 × Bool) : Op (Fin 2) := ball fun l => sgn u.2*dir u.1 l
def probe (a : Bool) (r : Fin 3) : Test Bool (Fin 2) := fun b => ball fun l => sgn (a ^^ b)*dir r l

lemma tau_density (u) : density (tau u) := ball_den (signed_unit _ (sgn_sq _) _)

lemma ball_sub (v : Fin 3 → ℝ) : ball v-ball (fun l => -v l) = direction pauli v := by
  simp only [ball,bloch,direction,neg_smul,sum_neg_distrib]
  module

lemma probe_povm (a : Bool) (r : Fin 3) : IsPOVM (probe a r) := by
  refine ⟨fun b => (ball_den (signed_unit _ (sgn_sq _) _)).1,?_⟩
  rw [Fintype.sum_bool]
  cases a <;> simp only [probe,ball,bloch,Bool.xor_true,Bool.xor_false,Bool.not_false,
    Bool.not_true,sgn_true,sgn_false,neg_mul,one_mul,neg_smul,sum_neg_distrib] <;> module

lemma probe_ev (a : Bool) (r : Fin 3) (u : Fin 3 × Bool) :
    ev (probe a r) (tau u) sgn = sgn a*sgn u.2*if r=u.1 then 1 else -(1/2) := by
  have hp : pay (probe a r) sgn = sgn a • direction pauli (dir r) := by
    rw [← ball_sub]
    simp only [pay,Fintype.sum_bool,probe]
    cases a <;> simp only [Bool.xor_true,Bool.xor_false,Bool.not_false,
      Bool.not_true,sgn_true,sgn_false,neg_mul,one_mul] <;> module
  rw [ev,hp,← dir_dot,Finset.mul_sum,Matrix.smul_mul,trace_smul,direction,Finset.sum_mul,trace_sum,
    Complex.smul_re,Complex.re_sum,smul_eq_mul,Finset.mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [Matrix.smul_mul,trace_smul,Complex.smul_re,tau,ball,Matrix.mul_smul,trace_smul,
    Complex.smul_re,pauli_clifford.bloch_moment,Fintype.card_fin,smul_eq_mul,smul_eq_mul]
  push_cast
  ring

/-! ### The flagged code -/

section
variable {D J I Y : Type} [Fintype D] [DecidableEq D] [Fintype J] [DecidableEq J] [Fintype Y]

omit [DecidableEq D] in
lemma ev_sums (M : Test Y D) (s : Finset I) (R : I → Op D) (f : Y → ℝ) :
    ev M (∑ i ∈ s, R i) f = ∑ i ∈ s, ev M (R i) f := by
  simp only [ev,Finset.mul_sum,trace_sum,Complex.re_sum]

omit [DecidableEq D] in
lemma ev_plus (M : Test Y D) (R T : Op D) (f : Y → ℝ) :
    ev M (R+T) f = ev M R f+ev M T f := by
  simp only [ev,mul_add,trace_add,Complex.add_re]

lemma ev_tag (M : J → Test Y D) (j : J) (R : Op D) (f : Y → ℝ) :
    ev (flags M) (liftR (tag j) R) f = ev (M j) R f := by
  rw [liftR,← ev_pull]
  have e : pull (tag (D := D) j) (flags M) = M j := by
    funext y
    rw [pull,tag,inc_pull]
    ext a b; simp [flags,blockDiagonal_apply]
  rw [e]

omit [Fintype J] in
lemma lift_psd {R : Op D} (h : R.PosSemidef) (j : J) : (liftR (tag j) R).PosSemidef :=
  h.mul_mul_conjTranspose_same _
end

lemma sum_unique {I : Type} [Fintype I] {P : I → Prop} [DecidablePred P]
    (h : ∀ f g, P f → P g → f = g) : ∑ f, (if P f then (1:ℝ) else 0) ≤ 1 := by
  rw [sum_boole]
  exact_mod_cast card_le_one.mpr fun a ha b hb =>
    h a b (mem_filter.mp ha).2 (mem_filter.mp hb).2

section Code
variable [DecidableEq V] (L : Labels n V)

abbrev Space := Fin 2 × (L.Flag ⊕ W n)

/-- Number of block positions at which a word occurs. -/
def count (x : W n) : ℝ := ∑ f : L.Flag, ∑ u, if L.word f u = x then 1 else 0

lemma count_le (x : W n) : count L x ≤ 6*n := by
  unfold count
  rw [sum_comm]
  have h (u : Fin 3 × Bool) : ∑ f : L.Flag, (if L.word f u = x then (1:ℝ) else 0) ≤ n := by
    have hr : u.1+1 ≠ u.1 := by generalize u.1 = r; fin_cases r <;> decide
    calc
      _ = ∑ f : L.Flag, ∑ j, if L.word f u = x ∧ L.pt f.1 (u.1+1) = j then (1:ℝ) else 0 := by
        refine sum_congr rfl fun f _ => ?_
        by_cases hx : L.word f u = x <;> simp [hx]
      _ = ∑ j, ∑ f : L.Flag, if L.word f u = x ∧ L.pt f.1 (u.1+1) = j then (1:ℝ) else 0 :=
        sum_comm
      _ ≤ ∑ _j : Fin n, (1:ℝ) := sum_le_sum fun j _ => sum_unique fun f g hf hg =>
        L.flag_ext hr (hf.1.trans hg.1.symm) (hf.2.trans hg.2.symm)
      _ = n := by simp
  calc
    _ ≤ ∑ _u : Fin 3 × Bool, (n:ℝ) := sum_le_sum fun u _ => h u
    _ = 6*n := by
      rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul]
      norm_num

/-- Mass `w` on every block position and the rest on a perfect label. -/
def rho (w : ℝ) (x : W n) : Op (Space L) :=
  ∑ f, ∑ u, (if L.word f u = x then w else 0) • liftR (tag (Sum.inl f)) (tau u)+
    (1-w*count L x) • liftR (tag (Sum.inr x)) (tau (0,false))

lemma mass (w : ℝ) (x : W n) :
    ∑ f : L.Flag, ∑ u, (if L.word f u = x then w else 0) = w*count L x := by
  unfold count
  simp only [Finset.mul_sum,mul_ite,mul_one,mul_zero]

lemma rho_density {w : ℝ} (h0 : 0 ≤ w) (h1 : 6*n*w ≤ 1) (x : W n) : density (rho L w x) := by
  have hr : 0 ≤ 1-w*count L x := by
    have := mul_le_mul_of_nonneg_left (count_le L x) h0
    linarith only [this,h1]
  refine ⟨(posSemidef_sum _ fun f _ => posSemidef_sum _ fun u _ =>
    (lift_psd (tau_density u).1 _).smul (by split <;> [exact h0; exact le_rfl])).add
    ((lift_psd (tau_density _).1 _).smul hr),?_⟩
  unfold rho
  simp only [trace_add,trace_sum,trace_smul,trace_lift (tag_iso _),(tau_density _).2,
    Complex.real_smul,mul_one]
  rw [← Complex.ofReal_one]
  simp only [← Complex.ofReal_sum,← Complex.ofReal_add,mass]
  congr 1
  ring

lemma ev_rho {Y : Type} [Fintype Y] (M : Test Y (Space L)) (w : ℝ) (x : W n) (g : Y → ℝ) :
    ev M (rho L w x) g = ∑ f, ∑ u, (if L.word f u = x then w else 0)*
      ev (pull (tag (Sum.inl f)) M) (tau u) g+
      (1-w*count L x)*ev (pull (tag (Sum.inr x)) M) (tau (0,false)) g := by
  simp only [rho,ev_plus,ev_sums,ev_smul,liftR,← ev_pull]

/-! ### Separate decoding -/

open Classical in
def blockTest (f : L.Flag) (j : Fin n) : Test Bool (Fin 2) :=
  if h : ∃ r, L.pt f.1 r = j then probe (!f.2.1 j) h.choose
  else fun b => if f.2.1 j = b then 1 else 0

lemma const_ev {D : Type} [Fintype D] [DecidableEq D] (a : Bool) {R : Op D} (h : R.trace = 1) :
    ev (fun b : Bool => if a = b then (1 : Op D) else 0) R sgn = sgn a := by
  have := binary_score (const_projective (D := D) a).1 h a
  rw [ite_eq_left rfl,Matrix.one_mul,h,Complex.one_re] at this
  cases a <;> simp only [sgn_true,sgn_false] at * <;> linarith only [this]

omit [DecidableEq V] in
lemma blockTest_povm (f : L.Flag) (j : Fin n) : IsPOVM (blockTest L f j) := by
  unfold blockTest
  split
  · exact probe_povm _ _
  · exact (const_projective _).1

omit [DecidableEq V] in
lemma blockTest_ev (f : L.Flag) (j : Fin n) (u : Fin 3 × Bool) :
    1-∑ r, (if r ≠ u.1 ∧ L.pt f.1 r = j then (1/2:ℝ) else 0) ≤
      sgn (L.word f u j)*ev (blockTest L f j) (tau u) sgn := by
  by_cases h : ∃ r, L.pt f.1 r = j
  · obtain ⟨r,rfl⟩ := h
    have he : blockTest L f (L.pt f.1 r) = probe (!f.2.1 (L.pt f.1 r)) r := by
      have hh : ∃ s, L.pt f.1 s = L.pt f.1 r := ⟨r,rfl⟩
      rw [blockTest,dite_eq_left hh,L.pt_inj f.1 hh.choose_spec]
    rw [he,probe_ev,L.word_on]
    simp only [(L.pt_inj f.1).eq_iff]
    have hs : ∑ s, (if s ≠ u.1 ∧ s = r then (1/2:ℝ) else 0) = if r = u.1 then 0 else 1/2 := by
      rw [sum_eq_single r (fun s _ hs => by simp [hs]) (fun h => absurd (mem_univ r) h)]
      by_cases hr : r = u.1 <;> simp [hr]
    rw [hs]
    by_cases hr : r = u.1 <;> cases f.2.1 (L.pt f.1 r) <;> cases u.2 <;> norm_num [hr]
  · have he : blockTest L f j = fun b => if f.2.1 j = b then 1 else 0 := by
      rw [blockTest,dite_eq_right h]
    push Not at h
    rw [he,const_ev _ (tau_density u).2,L.word_off f u h,sgn_mul_self]
    simp [h]

lemma separate {w : ℝ} (h0 : 0 ≤ w) (j : Fin n) :
    ∃ M : Test Bool (Space L), IsPOVM M ∧ ∀ x, 1-6*w ≤ sgn (x j)*ev M (rho L w x) sgn := by
  let T : L.Flag ⊕ W n → Test Bool (Fin 2) :=
    Sum.elim (fun f => blockTest L f j) (fun z b => if z j = b then 1 else 0)
  refine ⟨flags T,flags_povm (by
    rintro (f|z)
    · exact blockTest_povm L f j
    · exact (const_projective _).1),fun x => ?_⟩
  have e : sgn (x j)*ev (flags T) (rho L w x) sgn = ∑ f, ∑ u, (if L.word f u = x then w else 0)*
      (sgn (x j)*ev (blockTest L f j) (tau u) sgn)+(1-w*count L x) := by
    simp only [rho,ev_plus,ev_sums,ev_smul,ev_tag]
    change _*(_+_*ev (fun b => if x j = b then 1 else 0) _ sgn) = _
    rw [const_ev _ (tau_density _).2,mul_add,mul_left_comm _ (1-_),sgn_mul_self,mul_one]
    simp only [Finset.mul_sum,mul_left_comm (sgn (x j))]
    rfl
  have b : ∑ f, ∑ u, (if L.word f u = x then w else 0)*
      (1-∑ r, (if r ≠ u.1 ∧ L.pt f.1 r = j then (1/2:ℝ) else 0)) ≤
      ∑ f, ∑ u, (if L.word f u = x then w else 0)*
        (sgn (x j)*ev (blockTest L f j) (tau u) sgn) := by
    refine sum_le_sum fun f _ => sum_le_sum fun u _ => ?_
    split
    · rename_i h
      subst h
      exact mul_le_mul_of_nonneg_left (blockTest_ev L f j u) h0
    · rw [zero_mul,zero_mul]
  have c : ∑ f, ∑ u, (if L.word f u = x then w else 0)*
      ∑ r, (if r ≠ u.1 ∧ L.pt f.1 r = j then (1/2:ℝ) else 0) ≤ 6*w := by
    have e1 : ∑ f, ∑ u, (if L.word f u = x then w else 0)*
        ∑ r, (if r ≠ u.1 ∧ L.pt f.1 r = j then (1/2:ℝ) else 0) =
        ∑ u : Fin 3 × Bool, ∑ r, (if r ≠ u.1 then w/2 else 0)*
          ∑ f, if L.word f u = x ∧ L.pt f.1 r = j then (1:ℝ) else 0 := by
      simp only [Finset.mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun u _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun r _ => sum_congr rfl fun f _ => ?_
      by_cases h2 : r = u.1 <;> by_cases h3 : L.word f u = x <;>
        by_cases h4 : L.pt f.1 r = j <;> simp [h2,h3,h4,div_eq_mul_inv]
    rw [e1]
    calc
      _ ≤ ∑ u : Fin 3 × Bool, ∑ r, (if r ≠ u.1 then w/2 else 0) := by
        refine sum_le_sum fun u _ => sum_le_sum fun r _ => ?_
        split
        · rename_i h
          exact mul_le_of_le_one_right (by positivity) (sum_unique fun f g hf hg =>
            L.flag_ext h (hf.1.trans hg.1.symm) (hf.2.trans hg.2.symm))
        · rw [zero_mul]
      _ = 6*w := by
        simp only [Fintype.sum_prod_type,Fintype.sum_bool,Fin.sum_univ_three]
        norm_num
        ring
  rw [e]
  simp only [mul_sub,mul_one,sum_sub_distrib,mass] at b
  linarith only [b,c]

/-! ### Joint decoding -/

lemma frame_bound (y : W 3) : √(∑ a, (∑ i, sgn (y i)*dir i a)^2) ≤ 2 := by
  have h := equal_angle (c := -(1/2)) (by norm_num) dir dir_dot y
  rw [ite_eq_left (by decide)] at h
  rw [Real.sqrt_le_iff]
  exact ⟨by norm_num,h.trans (by norm_num)⟩

omit [DecidableEq V] in
/-- The marked scores on a block add up to at most four out of six. -/
lemma block_score (f : L.Flag) {M : Test (W n) (Fin 2)} (hM : IsPOVM M) :
    ∑ u, score (L.word f u) (L.pt f.1 u.1) M (tau u) ≤ 4 := by
  let g (y : W n) : W 3 := fun r => !(f.2.1 (L.pt f.1 r) ^^ y (L.pt f.1 r))
  have hb := block_bound pauli_clifford dir frame_bound (hM.send g)
  have e : ∑ u, score (L.word f u) (L.pt f.1 u.1) M (tau u) =
      ∑ r, ev (send M g) (direction pauli (dir r)) (fun y => sgn (y r)) := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun r _ => ?_
    have hx (a b : Bool) : sgn (!(a ^^ b)) = -sgn a*sgn b := by cases a <;> cases b <;> simp
    have hc : ev (send M g) (direction pauli (dir r)) (fun y => sgn (y r)) =
        -sgn (f.2.1 (L.pt f.1 r))*ev M (direction pauli (dir r)) (fun y => sgn (y (L.pt f.1 r))) := by
      rw [ev_send,ev_sum,ev_sum,Finset.mul_sum]
      exact sum_congr rfl fun y _ => by simp only [g,hx]; ring
    have hd : ev M (direction pauli (dir r)) (fun y => sgn (y (L.pt f.1 r))) =
        ev M (tau (r,false)) (fun y => sgn (y (L.pt f.1 r)))-
        ev M (tau (r,true)) (fun y => sgn (y (L.pt f.1 r))) := by
      rw [← ball_sub]
      simp only [tau,sgn_true,sgn_false,one_mul,neg_mul,ev,Matrix.mul_sub,trace_sub,Complex.sub_re]
    rw [hc,hd,Fintype.sum_bool]
    simp only [score,L.word_on,decide_true]
    cases f.2.1 (L.pt f.1 r) <;> simp <;> ring
  rw [e]
  refine hb.trans_eq ?_
  norm_num

lemma flag_card : (Fintype.card L.Flag : ℝ) = n*(n-1)*Fintype.card L.Code := by
  have h : Fintype.card (Labels.Pair n) = n*n-n := by
    rw [Fintype.card_subtype]
    have := offDiag_card (univ : Finset (Fin n))
    rw [card_univ,Fintype.card_fin] at this
    rw [← this]
    congr 1
    ext z
    simp
  have hf : Fintype.card L.Flag = Fintype.card (Labels.Pair n)*Fintype.card L.Code :=
    Fintype.card_prod _ _
  rw [hf,h,Nat.cast_mul,Nat.cast_sub (Nat.le_mul_self n)]
  push_cast
  ring

/-- The neighbour of a codeword at one coordinate. -/
def near (c : L.Code) (i : Fin n) : W n := fun j => c.1 j ^^ hit i j

lemma joint {w : ℝ} (hn : 0 < n) (h0 : 0 ≤ w) (h1 : 6*n*w ≤ 1) {M : Test (W n) (Space L)}
    (hM : IsPOVM M) : ∃ x i, score x i M (rho L w x) ≤ 1-2*(w*(n-1)) := by
  let N (f : L.Flag) := pull (tag (D := Fin 2) (Sum.inl f : L.Flag ⊕ W n)) M
  have hN (f) : IsPOVM (N f) := hM.pull (tag_iso _)
  let G (f : L.Flag) (u : Fin 3 × Bool) (x : W n) (i : Fin n) := 1-score x i (N f) (tau u)
  have hG (f u x i) : 0 ≤ G f u x i :=
    sub_nonneg.mpr (score_le_one (hN f) (tau_density u).1 (tau_density u).2 x i)
  have hs (x : W n) (i : Fin n) : score x i M (rho L w x) ≤
      1-∑ f, ∑ u, (if L.word f u = x then w else 0)*G f u x i := by
    have hr : 0 ≤ 1-w*count L x := by
      have := mul_le_mul_of_nonneg_left (count_le L x) h0
      linarith only [this,h1]
    have hl := mul_le_mul_of_nonneg_left (score_le_one (hM.pull (tag_iso (D := Fin 2)
      (Sum.inr x : L.Flag ⊕ W n))) (tau_density (0,false)).1 (tau_density (0,false)).2 x i) hr
    have e : score x i M (rho L w x) = ∑ f, ∑ u, (if L.word f u = x then w else 0)*
        score x i (N f) (tau u)+(1-w*count L x)*
          score x i (pull (tag (Sum.inr x)) M) (tau (0,false)) := by
      simp only [score,ev_rho,mul_add,Finset.mul_sum,mul_left_comm (sgn (x i)),N]
    rw [e]
    simp only [G,mul_sub,mul_one,sum_sub_distrib,mass]
    linarith only [hl]
  by_contra! bad
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have : Nonempty L.Code := ⟨⟨fun _ => false,by simp [Labels.syn]⟩⟩
  have ht : ∑ c : L.Code, ∑ i, ∑ f, ∑ u,
      (if L.word f u = near L c i then w else 0)*G f u (near L c i) i <
      ∑ _c : L.Code, ∑ _i : Fin n, 2*(w*((n:ℝ)-1)) :=
    sum_lt_sum_of_nonempty univ_nonempty fun c _ => sum_lt_sum_of_nonempty univ_nonempty
      fun i _ => by linarith only [bad (near L c i) i,hs (near L c i) i]
  have hm : ∑ f : L.Flag, w*∑ u, G f u (L.word f u) (L.pt f.1 u.1) ≤
      ∑ c : L.Code, ∑ i, ∑ f, ∑ u,
        (if L.word f u = near L c i then w else 0)*G f u (near L c i) i := by
    calc
      _ ≤ ∑ f : L.Flag, ∑ u, ∑ p : L.Code × Fin n,
          (if L.word f u = near L p.1 p.2 then w else 0)*G f u (near L p.1 p.2) p.2 := by
        refine sum_le_sum fun f _ => ?_
        rw [Finset.mul_sum]
        refine sum_le_sum fun u _ => ?_
        have h := single_le_sum (s := univ) (f := fun p : L.Code × Fin n =>
          (if L.word f u = near L p.1 p.2 then w else 0)*G f u (near L p.1 p.2) p.2)
          (fun p _ => mul_nonneg (by split <;> [exact h0; exact le_rfl]) (hG _ _ _ _))
          (mem_univ ((⟨L.base f u.2,L.syn_base f u.2⟩ : L.Code),L.pt f.1 u.1))
        refine le_trans (le_of_eq ?_) h
        change _ = (if L.word f u = L.word f u then w else 0)*G f u (L.word f u) _
        rw [ite_eq_left rfl]
      _ = ∑ p : L.Code × Fin n, ∑ f, ∑ u,
          (if L.word f u = near L p.1 p.2 then w else 0)*G f u (near L p.1 p.2) p.2 :=
        (sum_congr rfl fun f _ => sum_comm).trans sum_comm
      _ = _ := Fintype.sum_prod_type _
  have hk : (Fintype.card L.Flag:ℝ)*(w*2) ≤
      ∑ f : L.Flag, w*∑ u, G f u (L.word f u) (L.pt f.1 u.1) := by
    rw [← nsmul_eq_mul,← card_univ,← sum_const]
    refine sum_le_sum fun f _ => mul_le_mul_of_nonneg_left ?_ h0
    have h := block_score L f (hN f)
    simp only [G,sum_sub_distrib,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,
      Fintype.card_bool,nsmul_eq_mul]
    norm_num
    linarith only [h]
  have hf := hk.trans (hm.trans ht.le)
  have hlt := hk.trans_lt (hm.trans_lt ht)
  rw [flag_card] at hlt
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hlt
  exact absurd hlt (by apply not_lt_of_ge; apply le_of_eq; ring)

end Code

/-- Nonzero vectors of `(ℤ/2)^a` label `2^a-1` coordinates. -/
lemma labels (a : ℕ) : Nonempty (Labels (2^a-1) (Fin a → ZMod 2)) := by
  let T := {v : Fin a → ZMod 2 // v ≠ 0}
  have hc : Fintype.card (Fin (2^a-1)) = Fintype.card T := by
    rw [Fintype.card_fin,Fintype.card_subtype_compl,Fintype.card_subtype_eq,Fintype.card_fun,
      ZMod.card,Fintype.card_fin]
  let e := Fintype.equivOfCardEq hc
  exact ⟨⟨fun i => (e i).1,Subtype.val_injective.comp e.injective,fun i => (e i).2,
    fun v hv => ⟨e.symm ⟨v,hv⟩,by rw [e.apply_symm_apply]⟩,
    fun v => by funext i; exact CharTwo.add_self_eq_zero (v i)⟩⟩

end FrontierB.Triples
open Frontier FrontierB.Triples

/-- At length `n = 2^a-1` there is a mixed code with separate error `ε` and
joint error at least `(n-1)ε/3`, for every `ε ≤ 1/(2n)`. -/
theorem marked_triple_code (a : ℕ) (ha : 1 ≤ a) {ε : ℝ} (h0 : 0 ≤ ε)
    (h1 : 2*((2^a-1:ℕ):ℝ)*ε ≤ 1) :
    errorObstruction (2^a-1) ε ((((2^a-1:ℕ):ℝ)-1)*ε/3) := by
  classical
  obtain ⟨L⟩ := labels a
  have hn : 0 < 2^a-1 := by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) ha
    omega
  have hw : 0 ≤ ε/3 := by positivity
  have hw' : 6*((2^a-1:ℕ):ℝ)*(ε/3) ≤ 1 := by linarith only [h1]
  have hs : Sep False id (rho L (ε/3)) (fun _ _ => 2*(1-ε)-1) := by
    refine ⟨rho_density L hw hw',fun j => ?_⟩
    obtain ⟨M,hM,hm⟩ := separate L hw j
    exact ⟨M,hM,False.elim,fun x => le_trans (le_of_eq (by ring)) (hm x)⟩
  obtain ⟨ρ,hρ,_,hQ⟩ := hs.fit (Nat.lt_two_pow_self (n := Fintype.card (Space L))).le
    (fun M hM => joint L hn hw hw' hM)
  refine ⟨_,ρ,hρ,fun Q h => ?_⟩
  obtain ⟨x,i,hi⟩ := hQ Q h
  rw [bias] at hi
  exact ⟨x,i,by linarith only [hi]⟩

/-- The scaling form: at noise `λ/n`, `0 < λ ≤ 1/2`, the worst joint error at
length `n = 2^a-1` is at least `(1-1/n)λ/3`. -/
theorem marked_triple_scaling (a : ℕ) (ha : 1 ≤ a) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1/2) :
    (1-1/((2^a-1:ℕ):ℝ))*lam/3 ≤ worstError (2^a-1) (lam/((2^a-1:ℕ):ℝ)) := by
  have hn : 0 < 2^a-1 := by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) ha
    omega
  have hn' : (0:ℝ) < ((2^a-1:ℕ):ℝ) := by exact_mod_cast hn
  refine le_trans (le_of_eq ?_) (Frontier.Noise.lower (marked_triple_code a ha
    (ε := lam/((2^a-1:ℕ):ℝ)) (by positivity) ?_))
  · generalize ((2^a-1:ℕ):ℝ) = n at *
    field_simp
  · generalize ((2^a-1:ℕ):ℝ) = n at *
    rw [mul_div_assoc',div_le_one hn']
    nlinarith only [h1,hn']

/-- The upper half of Theorem 4: the coefficient `1/3` is reached along
infinitely many lengths. -/
theorem marked_triple_frequently {lam t : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1/2) (ht : t < lam/3) :
    ∃ᶠ n : ℕ in Filter.atTop, t < worstError n (lam/n) := by
  rw [Filter.frequently_atTop]
  intro m
  obtain ⟨k,hk⟩ := exists_nat_gt (lam/(3*(lam/3-t)))
  let a := m+k+1
  have h2 : a+1 ≤ 2^a := Nat.lt_two_pow_self
  have h3 : a ≤ 2^a-1 := by omega
  refine ⟨2^a-1,by omega,lt_of_lt_of_le ?_ (marked_triple_scaling a (by omega) h0.le h1)⟩
  have h4 : (k:ℝ) < ((2^a-1:ℕ):ℝ) := by exact_mod_cast (show k < 2^a-1 by omega)
  have h5 := hk.trans h4
  generalize ((2^a-1:ℕ):ℝ) = n at *
  have h6 : 0 < lam/3-t := by linarith only [ht]
  have hn : 0 < n := lt_trans (by positivity) h5
  rw [div_lt_iff₀ (by positivity)] at h5
  have e : (1-1/n)*lam/3 = lam/3-lam/(3*n) := by field_simp
  have h7 : lam/(3*n) < lam/3-t := by rw [div_lt_iff₀ (by positivity)]; linarith only [h5]
  linarith only [e,h7]

end C24
end
