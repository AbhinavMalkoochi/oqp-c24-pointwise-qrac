import FrontierB.CopyMixed

/-! The mask plan on 28 bits. Labels are binary polynomials of degree below
five with an extra parity row, the first syndrome of bit `j` is its label times
`t` modulo `t^5+t^2+1`, and the masks are the cyclic shifts of one 17-element
set. All finite facts are checked on integer bit masks. -/
open Matrix Finset
noncomputable section
namespace C24
namespace FrontierB.Blind.Masks28

def labels : List ℕ :=
  [47,62,43,57,53,52,48,44,38,34,32,63,51,49,
   61,39,45,41,60,37,40,54,42,50,55,56,46,36]
def sources : List ℕ :=
  [30,25,22,23,15,13,5,24,12,4,0,27,3,7,
   31,14,26,18,29,10,16,9,20,1,11,21,28,8]
def masks : List ℕ :=
  [230799037,193162619,117889783,235779566,203123677,137811899,7188343,14376686,
   28753372,57506744,115013488,230026976,191618497,114801539,229603078,190770701,
   113105947,226211894,183988333,99541211,199082422,129729389,259458778,250482101,
   232528747,196622039,124808623,249617246]
/-- `rows[f]` is the set of coordinates on which the functional `f` is one. -/
def rows : List ℕ :=
  [0,17561629,98605831,82535194,221104563,203829678,147673780,164014761,
   106383503,123515026,62378888,45886357,192577852,175208737,244980283,261218854,
   61110394,45056103,105177981,122624864,243904969,260196820,191441614,174248659,
   99823861,83413224,1289202,18371567,148830534,164954459,222192193,204839516,
   268435455,250873826,169829624,185900261,47330892,64605777,120761675,104420694,
   162051952,144920429,206056567,222549098,75857603,93226718,23455172,7216601,
   207325061,223379352,163257474,145810591,24530486,8238635,76993841,94186796,
   168611594,185022231,267146253,250063888,119604921,103480996,46243262,63595939]

def lab (i : Fin 28) : W 6 := fun t => (labels.getD i 0).testBit t
def src (i : Fin 28) : W 6 := fun t => (sources.getD i 0).testBit t
def mask (S : Fin 28) : Finset (Fin 28) := univ.filter fun i => (masks.getD S 0).testBit i

def par (f u : ℕ) : Bool := (f.testBit 0 && u.testBit 0) ^^ (f.testBit 1 && u.testBit 1) ^^
  (f.testBit 2 && u.testBit 2) ^^ (f.testBit 3 && u.testBit 3) ^^ (f.testBit 4 && u.testBit 4) ^^
  (f.testBit 5 && u.testBit 5)

/-- The functional with bit mask `f`. -/
def fn (f : Fin 64) : Freq 6 := univ.filter fun t => (f:ℕ).testBit t

lemma rows_bit : ∀ (f : Fin 64) (i : Fin 28),
    (rows.getD f 0).testBit i = par f (labels.getD i 0) := by decide +kernel

lemma rows_lt : ∀ f : Fin 64, rows.getD f 0 < 2^28 := by decide +kernel

lemma chi_fn (f : Fin 64) (u : ℕ) :
    chi (fn f) (fun t => u.testBit t) = sgn (par f u) := by
  have h (a b : Bool) : (if a = true then sgn b else 1) = sgn (a && b) := by cases a <;> simp
  have g (a b : Bool) : sgn (a ^^ b) = sgn a * sgn b := by cases a <;> cases b <;> simp
  unfold chi fn par
  rw [prod_filter]
  simp only [h,g,Fin.prod_univ_six]
  rfl

lemma row_fn (f : Fin 64) : row lab (fn f) = univ.filter fun i : Fin 28 => (rows.getD f 0).testBit i := by
  unfold row
  refine filter_congr fun i _ => ?_
  rw [rows_bit]
  change chi (fn f) (fun t => (labels.getD i 0).testBit t) = -1 ↔ _
  rw [chi_fn]
  cases par f (labels.getD i 0)
  · norm_num
  · norm_num

lemma fn_surj (φ : Freq 6) : ∃ f, fn f = φ := by
  have hi : Function.Injective fn := by
    intro f g h
    have hb (t : Fin 6) : (f:ℕ).testBit t = (g:ℕ).testBit t := by
      have := congrArg (fun φ : Freq 6 => t ∈ φ) h
      simpa [fn] using this
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases h6 : i < 6
    · exact hb ⟨i,h6⟩
    · have hp : 2^6 ≤ 2^i := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le f.2 hp),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le g.2 hp)]
  exact ((Fintype.bijective_iff_injective_and_card fn).mpr ⟨hi,by simp [Freq]⟩).2 φ

lemma mem_code (f : Fin 64) (S T i : Fin 28) : i ∈ row lab (fn f) ∩ (mask S ∩ mask T) ↔
    (rows.getD f 0 &&& (masks.getD S 0 &&& masks.getD T 0)).testBit i = true := by
  rw [row_fn]
  simp only [mask,mem_inter,mem_filter,mem_univ,true_and,Nat.testBit_land,Bool.and_eq_true]

lemma code_lt (f : Fin 64) (S T : Fin 28) :
    rows.getD f 0 &&& (masks.getD S 0 &&& masks.getD T 0) < 2^28 :=
  lt_of_le_of_lt Nat.and_le_left (rows_lt f)

lemma full_bits : ∀ S T : Fin 28, ∀ f : Fin 64, f ≠ 0 →
    rows.getD f 0 &&& (masks.getD S 0 &&& masks.getD T 0) ≠ 0 := by decide +kernel

lemma full (S T : Fin 28) : Full lab (mask S ∩ mask T) := by
  intro φ hφ
  obtain ⟨f,rfl⟩ := fn_surj φ
  have hf : f ≠ 0 := by
    rintro rfl
    exact hφ (filter_eq_empty_iff.mpr fun t _ => by simp)
  obtain ⟨i,hi⟩ := Nat.exists_testBit_of_ne_zero (full_bits S T f hf)
  have hi' : i < 28 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (code_lt f S T)
      (Nat.pow_le_pow_right (by norm_num) h))] at hi
    exact Bool.noConfusion hi
  exact ⟨⟨i,hi'⟩,(mem_code f S T ⟨i,hi'⟩).mpr hi⟩

/-- One bit is set. -/
def single (x : ℕ) : Bool := x != 0 && x &&& (x-1) == 0

lemma single_pow : ∀ i : Fin 28, single (2^(i:ℕ)) = true := by decide +kernel

/-- Number of functionals that isolate a bit, counted on bit masks. -/
def isolated (S T : Fin 28) : ℕ :=
  (univ.filter fun f : Fin 64 =>
    single (rows.getD f 0 &&& (masks.getD S 0 &&& masks.getD T 0)) = true).card

lemma loops_le (S T : Fin 28) : loops lab (mask S ∩ mask T) ≤ isolated S T := by
  unfold loops isolated
  refine card_le_card_of_surjOn fn fun φ hφ => ?_
  obtain ⟨f,rfl⟩ := fn_surj φ
  refine ⟨f,?_,rfl⟩
  have h1 := (mem_filter.mp hφ).2
  obtain ⟨i,hi⟩ := card_eq_one.mp h1
  have e : rows.getD f 0 &&& (masks.getD S 0 &&& masks.getD T 0) = 2^(i:ℕ) := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_two_pow,Bool.eq_iff_iff,decide_eq_true_iff]
    by_cases hk : k < 28
    · rw [← mem_code f S T ⟨k,hk⟩,hi,mem_singleton,Fin.ext_iff]
      exact eq_comm
    · have := Nat.testBit_lt_two_pow (lt_of_lt_of_le (code_lt f S T)
        (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hk)))
      rw [this]
      constructor
      · intro h; exact Bool.noConfusion h
      · intro h; omega
  refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _,?_⟩)
  rw [e]; exact single_pow i

lemma size : ∀ S, (mask S).card = 17 := by decide +kernel

lemma isolated_diag : ∀ S, isolated S S = 0 := by decide +kernel

lemma uniq_syndromes : ∀ j k : Fin 28, src j = src k ∨ src j = tar lab src k ∨
    tar lab src j = src k ∨ tar lab src j = tar lab src k → j = k := by decide +kernel

lemma mask_ne : ∀ S T : Fin 28, S ≠ T → 0 < (mask T \ mask S).card := by decide +kernel

lemma meets : ∀ S T : Fin 28, S ≠ T → (mask S ∩ mask T).card = 9 ∨
    (mask S ∩ mask T).card = 10 ∨ (mask S ∩ mask T).card = 11 := by decide +kernel

/-- The verified plan. -/
def plan : Plan 28 6 28 17 where
  lab := lab
  src := src
  mask := mask
  moved := by decide +kernel
  uniq j k x hj hk := by
    apply uniq_syndromes
    rcases hj with h | h <;> rcases hk with h' | h' <;> rw [h] at h' <;> tauto
  full := full
  size := size
  tight S := by
    have h := loops_le S S
    rw [isolated_diag,inter_self] at h
    exact Nat.le_zero.mp h
  apart := mask_ne

/-- Scaled upper bound of one slot, by intersection size and isolated bits. -/
def cost (r t : ℕ) : ℕ :=
  (if r = 17 then 41231057 else if r = 11 then 41581275 else if r = 10 then 41688818
    else if r = 9 then 41804583 else 10^12) + t*9998532

lemma cost_total : ∑ S : Fin 28, ∑ T : Fin 28,
    cost (mask S ∩ mask T).card (isolated S T) ≤ 33186*10^6 := by decide +kernel

/-- Every pair of distinct bits lies in at most eleven masks. -/
lemma pairs_le : ∀ i j : Fin 28, i ≠ j →
    (univ.filter fun S : Fin 28 => i ∈ mask S ∧ j ∈ mask S).card ≤ 11 := by decide +kernel

lemma through : ∀ i : Fin 28, (univ.filter fun S : Fin 28 => i ∈ mask S).card = 17 := by
  decide +kernel

end FrontierB.Blind.Masks28
end C24
end
