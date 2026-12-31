import Frontier.Mixed
import Frontier.Threshold

/-! One qubit cannot carry more than `1/√n` of signed bias, so the pointwise
conjecture holds at memory zero and one for every length and bias. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24
namespace FrontierB.Qubit
variable {n : ℕ} {D : Type} [Fintype D] [DecidableEq D]

/-- The square of a traceless operator in dimension two is a scalar. -/
lemma square_scalar (hd : Fintype.card D = 2) {Z : Op D} (ht : Z.trace = 0) :
    Z * Z = (-Z.det) • (1 : Op D) := by
  have : Nontrivial D := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have h := Matrix.aeval_self_charpoly Z
  rw [Matrix.charpoly_of_card_eq_two (M := Z) hd,ht] at h
  simp only [map_zero,zero_mul,sub_zero,map_add,map_pow,Polynomial.aeval_X,
    Polynomial.aeval_C,Algebra.algebraMap_eq_smul_one] at h
  rw [neg_smul,← pow_two]
  exact eq_neg_of_add_eq_zero_left h

lemma square_state (hd : Fintype.card D = 2) {Z R : Op D} (ht : Z.trace = 0)
    (hr : R.trace = 1) : (Z * Z * R).trace.re = (Z * Z).trace.re / 2 := by
  rw [square_scalar hd ht,Matrix.smul_mul,Matrix.one_mul,trace_smul,trace_smul,hr,trace_one,hd]
  simp only [smul_eq_mul,mul_one,Complex.neg_re,Complex.mul_re,Nat.cast_ofNat,Complex.re_ofNat,
    Complex.im_ofNat,mul_zero,sub_zero]
  ring

def flat (A : Op D) : Op D := A - (A.trace.re/2) • 1

lemma flat_trace (hd : Fintype.card D = 2) {A : Op D} (ha : A.IsHermitian) :
    (flat A).trace = 0 := by
  have hi : A.trace.im = 0 := by
    have h := congrArg Complex.im (Matrix.trace_conjTranspose A)
    rw [ha.eq,Complex.star_def,Complex.conj_im] at h
    linarith
  rw [flat,trace_sub,trace_smul,trace_one,hd]
  apply Complex.ext <;> simp [hi]

lemma flat_herm {A : Op D} (ha : A.IsHermitian) : (flat A).IsHermitian :=
  ha.sub (hermScale isHermitian_one _)

lemma flat_square (hd : Fintype.card D = 2) {A : Op D} (ha : A.IsHermitian)
    (h1 : (1 - A*A).PosSemidef) : (flat A * flat A).trace.re ≤ 2 := by
  have h := (Complex.le_def.mp h1.trace_nonneg).1
  rw [trace_sub,trace_one,hd,Complex.zero_re,Complex.sub_re] at h
  have ht := congrArg Complex.re (flat_trace hd ha)
  have he : flat A * flat A = A * A - (A.trace.re) • A + (A.trace.re^2/4) • 1 := by
    simp only [flat,sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]
    module
  rw [he,trace_add,trace_sub,trace_smul,trace_smul,trace_one,hd]
  simp only [Complex.add_re,Complex.sub_re,Complex.smul_re,smul_eq_mul]
  norm_num at h ⊢
  nlinarith only [h,sq_nonneg A.trace.re]

omit [DecidableEq D] in
lemma signSum_trace {Z : Fin n → Op D} (h : ∀ i, (Z i).trace = 0) (x : W n) :
    (signSum Z x).trace = 0 := by
  simp [signSum,trace_sum,h]

/-- Averaging one completed square over the cube. -/
theorem cap (hn : 0 < n) (hd : Fintype.card D = 2) {A : Fin n → Op D} {R : W n → Op D} {b : ℝ}
    (ha : ∀ i, (A i).IsHermitian) (h1 : ∀ i, (1 - A i * A i).PosSemidef)
    (hr : ∀ x, Frontier.density (R x))
    (hb : ∀ i x, b ≤ sgn (x i) * (A i * R x).trace.re) : b ≤ 1/√(n:ℝ) := by
  let Z := fun i => flat (A i)
  have hz i : (Z i).IsHermitian := flat_herm (ha i)
  have ht i : (Z i).trace = 0 := flat_trace hd (ha i)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hs := Real.sqrt_pos.mpr hn'
  have hs2 : √(n:ℝ)^2 = n := Real.sq_sqrt hn'.le
  let c := fun x : W n => ∑ i, sgn (x i) * ((A i).trace.re/2)
  let q := fun x : W n => (signSum Z x * signSum Z x).trace.re
  have hstep (x : W n) : 2*√(n:ℝ)*(n*b - c x) ≤ q x/2 + n := by
    have hh : (signSum Z x).IsHermitian := hermSum fun i _ => hermScale (hz i) _
    have hp := trace_mul_nonneg (hermSquare (hh.sub (hermScale isHermitian_one √(n:ℝ)))) (hr x).1
    have hl : n*b - c x ≤ (signSum Z x * R x).trace.re := by
      have he : (signSum Z x * R x).trace.re =
          ∑ i, (sgn (x i) * (A i * R x).trace.re - sgn (x i) * ((A i).trace.re/2)) := by
        simp only [signSum,Finset.sum_mul,trace_sum,Complex.re_sum,Matrix.smul_mul,trace_smul,
          Complex.smul_re,smul_eq_mul,Z,flat,sub_mul,Matrix.one_mul,trace_sub,Complex.sub_re,
          (hr x).2,Complex.one_re,mul_one,mul_sub]
      rw [he,sum_sub_distrib]
      refine sub_le_sub_right ?_ _
      simpa using sum_le_sum (s := univ) fun i _ => hb i x
    have hq := square_state hd (signSum_trace ht x) (hr x).2
    simp only [sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,
      trace_sub,trace_smul,(hr x).2,Complex.sub_re,Complex.smul_re,smul_eq_mul,Complex.one_re,
      hq] at hp
    change 0 ≤ q x/2 - _ - _ at hp
    linarith only [hp,mul_le_mul_of_nonneg_left hl hs.le,hs2]
  have hc : ∑ x, c x = 0 := by
    unfold c
    rw [sum_comm]
    simp only [← Finset.sum_mul,sum_sgn_n,zero_mul,sum_const_zero]
  have hq : ∑ x, q x ≤ 2^n * (n*2) := by
    have he : ∑ x, q x = 2^n * ∑ i, (Z i * Z i).trace.re := by
      unfold q
      rw [← Complex.re_sum,← trace_sum,signSum_second,trace_smul,Complex.smul_re,energy,
        trace_sum,Complex.re_sum,smul_eq_mul]
    rw [he]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simpa using sum_le_sum (s := univ) fun i _ => flat_square hd (ha i) (h1 i)
  have hsum := sum_le_sum (s := univ) fun x _ => hstep x
  rw [← Finset.mul_sum,sum_sub_distrib,hc,sum_add_distrib,← Finset.sum_div,sum_const,sum_const,
    card_univ,card_words,nsmul_eq_mul,nsmul_eq_mul] at hsum
  push_cast at hsum
  have h2 : (0:ℝ) < 2^n := by positivity
  have hf : √(n:ℝ)*(n*b) ≤ n := by
    apply le_of_mul_le_mul_left _ h2
    linarith only [hsum,hq]
  rw [le_div_iff₀ hs]
  apply le_of_mul_le_mul_left _ hn'
  linarith only [hf]

lemma contraction {M : Test Bool D} (hM : IsPOVM M) :
    (1 - pay M sgn * pay M sgn).PosSemidef := by
  have h := (hM.send fun (b : Bool) (_ : Fin 1) => b).variance 0
  have he : marginal (send M fun (b : Bool) (_ : Fin 1) => b) 0 = pay M sgn := by
    simp only [marginal,pay,send,Finset.smul_sum]
    rw [sum_comm]
    simp [smul_ite]
  rwa [he] at h

end FrontierB.Qubit
open FrontierB FrontierB.Qubit

/-- The Bloch-sphere bound for arbitrary mixed one-qubit codes and tests. -/
theorem one_qubit_bias_bound (n : ℕ) (hn : 0 < n) (p : ℝ) (ρ : W n → Op (W 1))
    (hρ : IsQRAC n 1 p ρ) : 2*p-1 ≤ 1/√(n:ℝ) := by
  choose M hM hx using hρ.decodable
  apply Qubit.cap (A := fun i => pay (M i) sgn) hn (by simp) (fun i => pay_herm (fun y =>
    ((hM i).posSemidef y).isHermitian) _) (fun i => contraction (hM i)) hρ.density
  intro i x
  have h := binary_score (hM i) (hρ.density x).2 (x i)
  change _ ≤ sgn (x i) * ev (M i) (ρ x) sgn
  linarith only [h,hx i x]

theorem zero_qubit_bound (n : ℕ) (hn : 0 < n) (p : ℝ) (ρ : W n → Op (W 0))
    (hρ : IsQRAC n 0 p ρ) : p ≤ 1/2 := by
  obtain ⟨M,hM,hx⟩ := hρ.decodable ⟨0,hn⟩
  have he : ρ (fun _ => false) = ρ (fun _ => true) := by
    ext a b
    have h (x : W n) : ρ x a b = 1 := by
      have ht : ρ x default default = 1 := by
        have ht := (hρ.density x).2
        rw [trace,Fintype.sum_subsingleton _ default] at ht
        exact ht
      rw [Subsingleton.elim a default,Subsingleton.elim b default]
      exact ht
    rw [h,h]
  have h0 := hx fun _ => false
  have h1 := hx fun _ => true
  have ht := sum_trace_mul hM.sum_eq_one (hρ.density fun _ => true).2
  rw [Fintype.sum_bool] at ht
  rw [he] at h0
  change p ≤ (M false * _).trace.re at h0
  change p ≤ (M true * _).trace.re at h1
  linarith only [h0,h1,ht]

private lemma holds_of_cap {n m : ℕ} {p : ℝ} (hp : 1/2 ≤ p)
    (h : 0 < n → ∀ ρ : W n → Op (W m), IsQRAC n m p ρ → 2*p-1 ≤ 1/√(n:ℝ)) :
    PointwiseConjectureAt n m p := by
  intro ρ hρ
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · exact ⟨fair 0 _,fair_povm,fun _ i => Fin.elim0 i⟩
  · exact pointwiseConjectureAt_sqrt n m hn p hp (h hn ρ hρ) ρ hρ

theorem pointwiseConjectureAt_zero_qubits (n : ℕ) (p : ℝ) (hp : 1/2 ≤ p) :
    PointwiseConjectureAt n 0 p :=
  holds_of_cap hp fun hn ρ hρ => by
    have h := zero_qubit_bound n hn p ρ hρ
    have : (0:ℝ) ≤ 1/√(n:ℝ) := by positivity
    linarith only [h,this]

theorem pointwiseConjectureAt_one_qubit (n : ℕ) (p : ℝ) (hp : 1/2 ≤ p) :
    PointwiseConjectureAt n 1 p :=
  holds_of_cap hp fun hn ρ hρ => one_qubit_bias_bound n hn p ρ hρ

theorem pointwiseConjectureAt_lt_two_qubits (n m : ℕ) (hm : m < 2) (p : ℝ) (hp : 1/2 ≤ p) :
    PointwiseConjectureAt n m p := by
  interval_cases m
  · exact pointwiseConjectureAt_zero_qubits n p hp
  · exact pointwiseConjectureAt_one_qubit n p hp

end C24
end
