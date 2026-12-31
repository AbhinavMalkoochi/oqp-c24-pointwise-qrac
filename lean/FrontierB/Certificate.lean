import FrontierB.Band
import FrontierB.Triangle

/-! A finite integer check for three-bit codes with one real quantum block and
one classical line per word. It verifies positivity, the separate biases and a
dual bound for all eight reported words. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24
namespace FrontierB.Certificate
open Frontier Triangle Band

/-- Unnormalized states `R ⊕ diag H`, signed tests `A/N`, prior `Q`, dual `Z ⊕ diag z`. -/
structure Data where
  d : ℕ
  N : ℤ
  A : List Tri
  Q : List Row
  R : List Tri
  H : List Row
  Z : Tri
  z : Row
  bn : ℤ
  tn : ℤ
  den : ℤ

noncomputable def tot : ℕ → (ℕ → ℤ) → ℤ
  | 0,_ => 0
  | n+1,f => tot n f+f n
lemma tot_eq (n : ℕ) (f : ℕ → ℤ) : tot n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tot,ih,sum_range_succ]

noncomputable def comb : ℕ → (ℕ → ℤ) → (ℕ → Tri) → Tri
  | 0,_,_ => []
  | n+1,c,R => addT (comb n c R) (mulT (c n) (R n))
lemma mat_comb (d n : ℕ) (c : ℕ → ℤ) (R : ℕ → Tri) :
    mat d (comb n c R) = ∑ i ∈ range n, (c i:ℝ) • mat d (R i) := by
  induction n with
  | zero => exact mat_nil d
  | succ n ih => rw [comb,mat_add,ih,mat_mul,sum_range_succ]

noncomputable def scalar : ℕ → ℤ → Tri
  | 0,_ => []
  | d+1,N => [N]::scalar d N
lemma getD_scalar (d : ℕ) (N : ℤ) (i : ℕ) : (scalar d N).getD i [] = if i < d then [N] else [] := by
  induction d generalizing i with
  | zero => simp [scalar]
  | succ d ih => cases i with
    | zero => simp [scalar]
    | succ i => simpa [scalar] using ih i
lemma mat_scalar (d : ℕ) (N : ℤ) : mat d (scalar d N) = (N:ℝ) • 1 := by
  ext i j
  simp only [mat,of_apply,ent,getD_scalar,i.is_lt,j.is_lt,↓reduceIte,Matrix.smul_apply,
    Matrix.one_apply]
  by_cases h : i=j
  · simp [h]
  · have h1 : (i:ℕ) ≠ j := fun e => h (Fin.ext e)
    rcases lt_or_gt_of_ne h1 with h2 | h2
    · obtain ⟨k,hk⟩ : ∃ k, (j:ℕ)-i = k+1 := ⟨j-i-1,by omega⟩
      simp [h,h2.le,hk]
    · obtain ⟨k,hk⟩ : ∃ k, (i:ℕ)-j = k+1 := ⟨i-j-1,by omega⟩
      simp [h,not_le.mpr h2,hk]

def sg (x j : ℕ) : ℤ := if x.testBit j then -1 else 1

namespace Data
variable (C : Data)
def a (j : ℕ) : Tri := C.A.getD j []
def q (x j : ℕ) : ℤ := (C.Q.getD x []).getD j 0
def r (x : ℕ) : Tri := C.R.getD x []
def h (x k : ℕ) : ℤ := (C.H.getD x []).getD k 0
def zz (k : ℕ) : ℤ := C.z.getD k 0
def wt (x : ℕ) : ℤ := tr C.d (C.r x)+tot 8 (C.h x)
def c (x y : ℕ) : ℤ := tot 3 fun j => C.q x j*(sg x j*sg y j)
def total : ℤ := tot 8 fun x => C.wt x*tot 3 (C.q x)

def check : Bool :=
  decide (0 < C.N) && decide (0 < C.den) && decide (0 < C.total) &&
  decide (C.den*(tr C.d C.Z+tot 8 C.zz) ≤ C.tn*C.total) &&
  ((List.range 3).all fun j => psd C.d (addT (scalar C.d C.N) (C.a j)) &&
    psd C.d (addT (scalar C.d C.N) (mulT (-1) (C.a j)))) &&
  ((List.range 8).all fun x => psd C.d (C.r x) && decide (0 < C.wt x) &&
    ((List.range 8).all fun k => decide (0 ≤ C.h x k)) &&
    ((List.range 3).all fun j => decide (0 ≤ C.q x j) &&
      decide (C.bn*(C.N*C.wt x) ≤ C.den*(sg x j*(ip C.d (C.a j) (C.r x)+
        C.N*tot 8 fun k => C.h x k*sg k j))))) &&
  ((List.range 8).all fun y =>
    psd C.d (addT C.Z (mulT (-1) (comb 8 (fun x => C.c x y) C.r))) &&
    ((List.range 8).all fun k => decide (tot 8 (fun x => C.c x y*C.h x k) ≤ C.zz k)))

def word (x : Fin 8) : W 3 := fun j => (x:ℕ).testBit j
def index : Fin 8 ≃ W 3 := Equiv.ofBijective word (by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨by decide,by simp [W]⟩)
def num (y : W 3) : ℕ := index.symm y

lemma num_index (x : Fin 8) : num (index x) = x := by rw [num,Equiv.symm_apply_apply]
lemma num_lt (y : W 3) : num y < 8 := (index.symm y).is_lt
lemma sum_words {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ y : W 3, f (num y) = ∑ x ∈ range 8, f x := by
  rw [← Equiv.sum_comp index,sum_range]
  simp only [num_index]
lemma sign (y : W 3) (j : Fin 3) : sgn (y j) = (sg (num y) j:ℝ) := by
  obtain ⟨x,rfl⟩ := index.surjective y
  rw [num_index]
  change sgn ((x:ℕ).testBit j) = _
  unfold sg sgn
  split <;> simp

def S (y : W 3) : Op (Fin C.d) := (C.wt (num y):ℝ)⁻¹ • mat C.d (C.r (num y))
def lines (y k : W 3) : ℝ := (C.wt (num y):ℝ)⁻¹*C.h (num y) (num k)

/-- Passing the check produces a code with the two stated numbers. -/
theorem code (hC : C.check = true) :
    Code C.S C.lines ((C.bn:ℝ)/C.den) ((C.tn:ℝ)/C.den) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at hC
  obtain ⟨⟨⟨⟨⟨⟨hN,hD⟩,hW⟩,hT⟩,hA⟩,hX⟩,hY⟩ := hC
  have hN' : (0:ℝ) < C.N := by exact_mod_cast hN
  have hD' : (0:ℝ) < C.den := by exact_mod_cast hD
  have hW' : (0:ℝ) < C.total := by exact_mod_cast hW
  have hw (y : W 3) : (0:ℝ) < C.wt (num y) := by exact_mod_cast (hX _ (num_lt y)).1.1.2
  refine ⟨fun y => (mat_psd (hX _ (num_lt y)).1.1.1).smul (inv_nonneg.mpr (hw y).le),
    fun y k => mul_nonneg (inv_nonneg.mpr (hw y).le)
      (by exact_mod_cast (hX _ (num_lt y)).1.2 _ (num_lt k)),fun y => ?_,fun j => ?_,?_⟩
  · have e : ∑ k, C.lines y k = (C.wt (num y):ℝ)⁻¹*(tot 8 (C.h (num y)):ℤ) := by
      simp only [lines,← Finset.mul_sum]
      rw [sum_words fun k => (C.h (num y) k:ℝ),tot_eq,Int.cast_sum]
    rw [e,S,trace_smul,mat_trace,Complex.smul_re,Complex.ofReal_re,smul_eq_mul,← mul_add,
      ← Int.cast_add]
    exact inv_mul_cancel₀ (hw y).ne'
  · let N : Test Bool (Fin C.d) := fun s =>
      (2*C.N:ℝ)⁻¹ • ((C.N:ℝ) • (1:Op (Fin C.d))+sgn s • mat C.d (C.a j))
    have hp := hA j j.is_lt
    have hM : IsPOVM N := by
      refine ⟨fun s => ?_,?_⟩
      · refine PosSemidef.smul ?_ (by positivity)
        cases s
        · have h := mat_psd hp.1
          rw [mat_add,mat_scalar] at h
          simpa using h
        · have h := mat_psd hp.2
          rw [mat_add,mat_scalar,mat_mul] at h
          simpa using h
      · rw [Fintype.sum_bool]
        simp only [N,sgn_true,sgn_false]
        rw [← smul_add,show (C.N:ℝ) • (1:Op (Fin C.d))+(-1:ℝ) • mat C.d (C.a j)+
          ((C.N:ℝ) • 1+(1:ℝ) • mat C.d (C.a j)) = (2*C.N:ℝ) • 1 by module,smul_smul,
          inv_mul_cancel₀ (by positivity),one_smul]
    refine ⟨N,hM,fun y => ?_⟩
    have e1 : pay N sgn = (C.N:ℝ)⁻¹ • mat C.d (C.a j) := by
      rw [pay,Fintype.sum_bool]
      simp only [N,sgn_true,sgn_false]
      rw [show (C.N:ℝ)⁻¹ = (2*C.N:ℝ)⁻¹*2 by field_simp]
      module
    have e2 : ev N (C.S y) sgn =
        (C.N:ℝ)⁻¹*((C.wt (num y):ℝ)⁻¹*(ip C.d (C.a j) (C.r (num y)):ℤ)) := by
      rw [ev,e1,S,Matrix.smul_mul,Matrix.mul_smul,trace_smul,trace_smul,mat_ip,Complex.smul_re,
        Complex.smul_re,Complex.ofReal_re,smul_eq_mul,smul_eq_mul]
    have e3 : ∑ k, C.lines y k*sgn (k j) = (C.wt (num y):ℝ)⁻¹*
        (tot 8 fun k => C.h (num y) k*sg k j:ℤ) := by
      simp only [lines,sign,mul_assoc,← Finset.mul_sum]
      rw [sum_words fun k => (C.h (num y) k:ℝ)*sg k j,tot_eq,Int.cast_sum]
      simp only [Int.cast_mul]
    have hb : (C.bn:ℝ)*(C.N*C.wt (num y)) ≤ C.den*(sg (num y) j*
        ((ip C.d (C.a j) (C.r (num y)):ℤ)+C.N*(tot 8 fun k => C.h (num y) k*sg k j:ℤ))) := by
      exact_mod_cast ((hX _ (num_lt y)).2 j j.is_lt).2
    rw [e2,e3,sign,div_le_iff₀ hD']
    have hw := hw y
    field_simp
    linarith only [hb]
  · refine ⟨fun y j => (C.total:ℝ)⁻¹*(C.wt (num y)*C.q (num y) j),fun y j => ?_,?_,?_⟩
    · have hq : (0:ℝ) ≤ C.q (num y) j := by
        exact_mod_cast ((hX _ (num_lt y)).2 j j.is_lt).1
      exact mul_nonneg (inv_nonneg.mpr hW'.le) (mul_nonneg (hw y).le hq)
    · simp only [← Finset.mul_sum]
      have e (y : W 3) : ∑ j : Fin 3, (C.q (num y) j:ℝ) = (tot 3 (C.q (num y)):ℤ) := by
        rw [tot_eq,sum_range]; push_cast; rfl
      simp only [e]
      rw [sum_words fun x => (C.wt x:ℝ)*(tot 3 (C.q x):ℤ)]
      have ht : (C.total:ℝ) = ∑ x ∈ range 8, (C.wt x:ℝ)*(tot 3 (C.q x):ℤ) := by
        rw [total,tot_eq]; push_cast; rfl
      rw [← ht]
      exact inv_mul_cancel₀ hW'.ne'
    · have ec (x y : W 3) : ∑ j : Fin 3, (C.total:ℝ)⁻¹*(C.wt (num x)*C.q (num x) j)*
          (sgn (x j)*sgn (y j)) = (C.total:ℝ)⁻¹*(C.wt (num x)*(C.c (num x) (num y):ℤ)) := by
        rw [c,tot_eq,sum_range,Int.cast_sum,Finset.mul_sum,Finset.mul_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [sign,sign]
        push_cast
        ring
      have hd := cap_of_dual (S := C.S) (h := C.lines)
        (fun y (j : Fin 3) => (C.total:ℝ)⁻¹*(C.wt (num y)*C.q (num y) j))
        (Z := (C.total:ℝ)⁻¹ • mat C.d C.Z) (z := fun k => (C.total:ℝ)⁻¹*C.zz (num k))
        (fun y => ?_) (fun y k => ?_)
      · intro M hM
        refine (hd M hM).trans ?_
        rw [trace_smul,mat_trace,Complex.smul_re,Complex.ofReal_re,smul_eq_mul,← Finset.mul_sum,
          sum_words fun k => (C.zz k:ℝ),← mul_add,inv_mul_le_iff₀ hW',← mul_div_assoc,
          le_div_iff₀ hD']
        have h : (C.den:ℝ)*((tr C.d C.Z:ℤ)+(tot 8 C.zz:ℤ)) ≤ C.tn*C.total := by exact_mod_cast hT
        rw [tot_eq,Int.cast_sum] at h
        linarith only [h]
      · have hs := (mat_psd (hY _ (num_lt y)).1).smul (inv_nonneg.mpr hW'.le)
        convert hs using 1
        rw [mat_add,mat_mul,mat_comb,smul_add,← sum_words fun x => (C.c x (num y):ℝ) • mat C.d (C.r x),
          Int.cast_neg,Int.cast_one,neg_smul,one_smul,smul_neg,← sub_eq_add_neg]
        congr 1
        rw [Finset.smul_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [ec,S,smul_smul,smul_smul]
        congr 1
        have := (hw x).ne'
        field_simp
      · have hk : ((tot 8 fun x => C.c x (num y)*C.h x (num k):ℤ):ℝ) ≤ C.zz (num k) := by
          exact_mod_cast (hY _ (num_lt y)).2 _ (num_lt k)
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hk (inv_nonneg.mpr hW'.le))
        rw [tot_eq,Int.cast_sum,← sum_words fun x => ((C.c x (num y)*C.h x (num k):ℤ):ℝ),
          Finset.mul_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [ec,lines]
        have := (hw x).ne'
        push_cast
        field_simp

/-- A passing table refutes the three-bit conjecture on an interval of biases. -/
theorem band (hC : C.check = true) {lo hi b : ℝ} {m : ℕ} (hm : C.d+8 ≤ 2^m) (h0 : 0 ≤ lo)
    (h1 : (C.tn:ℝ)/C.den < lo^2) (h2 : hi*(1-(C.bn:ℝ)/C.den) < (C.bn:ℝ)/C.den-(C.tn:ℝ)/C.den)
    (h3 : (C.bn:ℝ)/C.den < 1) (hb : lo ≤ b) (hb' : b ≤ hi) (hb1 : b < 1) :
    ¬ PointwiseConjectureAt 3 m ((1+b)/2) :=
  (C.code hC).interval h0 h1 h3 h2 (by simpa using hm) hb hb' hb1

end Data
end FrontierB.Certificate
end C24
end
