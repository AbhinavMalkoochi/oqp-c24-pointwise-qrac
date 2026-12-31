import Frontier.PauliPlane
import Frontier.Threshold

/-! Exact three-bit probes against state-independent marginal guarantees.
The classical part averages the ends of one cube edge. The signed difference
on its distinguished coordinate is entirely in the two-dimensional block. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24
namespace Frontier
variable {n : ℕ} {D : Type} [Fintype D] [DecidableEq D]

lemma binary_involution {M : Test Bool D} (hm : IsProjectivePOVM M) :
    pay M sgn * pay M sgn = 1 := by
  have hs := hm.1.sum_eq_one
  rw [Fintype.sum_bool,← eq_sub_iff_add_eq] at hs
  have he : pay M sgn = (2:ℝ) • M false - 1 := by
    rw [pay,Fintype.sum_bool,sgn_true,sgn_false,hs]
    module
  rw [he,sub_mul,mul_sub,Matrix.one_mul,Matrix.mul_one,Matrix.smul_mul,Matrix.mul_smul,hm.2]
  module

/-- Achievable bias for every compatible state, with the same measurement. -/
def UniversalAt (A : Fin n → Op D) (b t : ℝ) :=
  ∃ Q : Test (W n) D, IsPOVM Q ∧ ∀ x : W n, ∀ R : Op D, density R →
    (∀ j, b ≤ sgn (x j) * (A j * R).trace.re) → ∀ i, t ≤ score x i Q R

lemma universal_lower (hn : 0 < n) {A : Fin n → Op D}
    (ha : ∀ i, (A i).IsHermitian) (hs : ∀ i, A i * A i = 1) (b : ℝ) :
    UniversalAt A b (b / √(n:ℝ)) := by
  obtain ⟨Q,hQ,h⟩ := square_word_test hn ha hs
  refine ⟨Q,hQ,fun x R _ hx i => ?_⟩
  change _ ≤ sgn (x i) * (marginal Q i * R).trace.re
  rw [h,Matrix.smul_mul,trace_smul,Complex.smul_re,smul_eq_mul]
  apply (div_le_div_of_nonneg_right (hx i) (Real.sqrt_nonneg _)).trans_eq
  ring

namespace Three
abbrev Space := Qubit ⊕ W 3
def test (i : Fin 3) : Test Bool Space := joinM (proj pauli i) (basisBit (fun y => y i))
def obs (i : Fin 3) := pay (test i) sgn
lemma test_sharp (i : Fin 3) : IsProjectivePOVM (test i) :=
  (pauli_clifford.proj_pvm i).joinM (basisBit_projective _)

def word (i : Fin 3) (s : Bool) : W 3 := fun j => if j=i then s else false

def edge (i : Fin 3) := (1/2:ℝ) •
  (compBasis (W 3) (word i false) + compBasis (W 3) (word i true))

def weight (b : ℝ) := 2*(1-b)
def vec (b : ℝ) (i : Fin 3) (s : Bool) : Fin 3 → ℝ :=
  fun j => if j=i then sgn s * (b / weight b) else 1/2

def probe (b : ℝ) (i : Fin 3) (s : Bool) : Op Space :=
  mix (weight b) (ball (vec b i s)) (edge i)

lemma edge_den (i : Fin 3) : density (edge i) := by
  have hd (s) := density_of_pure (basis_state (word i s))
  refine ⟨((hd false).1.add (hd true).1).smul (by norm_num),?_⟩
  rw [edge,trace_smul,trace_add,(hd false).2,(hd true).2,Complex.real_smul]
  norm_num

lemma edge_ev (i j : Fin 3) :
    ev (basisBit (fun y : W 3 => y j)) (edge i) sgn = if j=i then 0 else 1 := by
  let f : W 3 → Bool := fun y => y j
  have he (x : W 3) : ev (basisBit f) (compBasis (W 3) x) sgn = sgn (f x) := by
    have ht := binary_score (basisBit_projective f).1 (basis_state x).2 (f x)
    rw [basis_exact] at ht
    cases h : f x <;> rw [h] at ht <;> simp only [sgn_true,sgn_false] at ht ⊢ <;> linarith
  have ha (A B : Op (W 3)) : ev (basisBit f) (A+B) sgn =
      ev (basisBit f) A sgn + ev (basisBit f) B sgn := by
    rw [ev,ev,ev,mul_add,trace_add,Complex.add_re]
  change ev (basisBit f) _ _ = _
  rw [edge,ev_smul,ha,he,he]
  by_cases h : j=i <;> norm_num [f,word,h]

lemma params {b : ℝ} (hb : 1/√3 < b) (hb' : b ≤ 2-√2) :
    0 < weight b ∧ weight b ≤ 1 ∧ (b/weight b)^2 + 1/2 ≤ 1 := by
  have h2 : 1 < √(2:ℝ) := by norm_num [Real.lt_sqrt]
  have h3 : 1/2 < 1/√(3:ℝ) :=
    one_div_lt_one_div_of_lt (by positivity) (by norm_num [Real.sqrt_lt])
  have hw : 0 < weight b := by unfold weight; linarith
  refine ⟨hw,by unfold weight; linarith,?_⟩
  rw [div_pow,← le_sub_iff_add_le,div_le_iff₀ (by positivity)]
  have he : (2-√2-b)*(2+√2-b) ≥ 0 :=
    mul_nonneg (by linarith) (by linarith)
  unfold weight
  nlinarith only [he,Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

lemma vec_sq (b : ℝ) (i : Fin 3) (s : Bool) :
    (∑ j, vec b i s j ^ 2) = (b/weight b)^2 + 1/2 := by
  have he (j) : vec b i s j ^ 2 =
      (if j=i then (b/weight b)^2 - 1/4 else 0) + 1/4 := by
    by_cases h : j=i <;> simp [vec,h,mul_pow]
    ring
  simp_rw [he]
  rw [sum_add_distrib,sum_ite_eq',sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp
  ring

lemma probe_den {b : ℝ} (hb : 1/√3 < b) (hb' : b ≤ 2-√2) (i : Fin 3) (s : Bool) :
    density (probe b i s) := by
  obtain ⟨hw,hw',hs⟩ := params hb hb'
  exact (ball_den ((vec_sq b i s).trans_le hs)).mix (edge_den i) hw.le hw'

lemma probe_exact {b : ℝ} (hw : 0 < weight b) (i : Fin 3) (s : Bool) (j : Fin 3) :
    sgn (word i s j) * (obs j * probe b i s).trace.re = b := by
  change sgn _ * ev (test j) _ _ = _
  rw [test,probe,mix,ev_join,ev_smul,ev_smul,ball_ev,edge_ev]
  by_cases h : j=i
  · simp only [vec,word,h,↓reduceIte,mul_zero,add_zero,mul_left_comm (weight b) (sgn s),
      mul_div_cancel₀ _ hw.ne',← mul_assoc,sgn_mul_self,one_mul]
  · simp only [word,vec,h,↓reduceIte,sgn_false,weight]
    ring

lemma ball_diff (b : ℝ) (i : Fin 3) :
    ball (vec b i false) - ball (vec b i true) = (b/weight b) • pauli i := by
  rw [ball,ball,← smul_sub,bloch,bloch,add_sub_add_left_eq_sub,← sum_sub_distrib,
    sum_eq_single i]
  · simp only [vec,↓reduceIte,sgn_false,sgn_true]
    module
  · intro j _ hj
    simp [vec,hj]
  · simp

end Three
end Frontier
end C24
end

