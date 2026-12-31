import Wave2.PrettyGood

/-! Weighted binary bounds for a single pretty-good measurement. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24
variable {D : Type} [Fintype D] [DecidableEq D] {n m : ℕ} {p b : ℝ}
  {A : Fin n → Op D} {R : W n → Op D}

/-- A dilation of the input family with sharp signed bit observables. -/
structure Reflections (A : Fin n → Op D) (R : W n → Op D) (b : ℝ) : Prop where
  density : ∀ x, (R x).PosSemidef ∧ (R x).trace = 1
  herm : ∀ i, (A i).IsHermitian
  square : ∀ i, A i * A i = 1
  bound : ∀ i x, b ≤ sgn (x i) * (A i * R x).trace.re

lemma IsQRAC.reflections {ρ : W n → Op (W m)} (hρ : IsQRAC n m p ρ) :
    let U := inc (Sum.inl : W m → W m ⊕ W m)
    ∃ A, Reflections A (fun x => liftR U (ρ x)) (2*p-1) := by
  obtain ⟨A,hA,hAA,h⟩ := simultaneous_reflections (fun x => (hρ.density x).2) hρ.decodable
  intro U
  have hu : Uᴴ * U = 1 := inc_iso Sum.inl_injective
  refine ⟨A,fun x => ⟨(hρ.density x).1.mul_mul_conjTranspose_same U,?_⟩,hA,hAA,h⟩
  rw [liftR,trace_mul_cycle,hu,Matrix.one_mul,(hρ.density x).2]

def marginal (M : Test (W n) D) (i : Fin n) := pay M (fun y => sgn (y i))

omit [DecidableEq D] in
lemma moment (R : W n → Op D) (w : W n → ℝ) (B : Op D) (i : Fin n) :
    (B * marginal (fun x => w x • R x) i).trace.re =
      ∑ x, w x * (sgn (x i) * (B * R x).trace.re) := by
  simp only [marginal,pay,Finset.mul_sum,Matrix.mul_smul,trace_sum,trace_smul,Complex.re_sum,
    Complex.smul_re,smul_eq_mul]
  exact sum_congr rfl fun x _ => by ring

variable (h : Reflections A R b)
include h in
theorem Reflections.weighted (hb : 0 ≤ b) (w : W n → ℝ) (hw : ∀ x, 0 ≤ w x) :
    ∃ M : Test (W n) D, IsPOVM M ∧ ∀ i,
      b^2 * (∑ x, w x) ≤ ∑ x, w x * score x i M (R x) := by
  let U (x : W n) := w x • R x
  obtain ⟨H,hH,h2,M,hM,hm⟩ := pretty_good (U := U) (fun x => (h.density x).1.smul (hw x))
  have tr : (H*H).trace.re = ∑ x, w x := by
    rw [h2,trace_sum,Complex.re_sum]
    exact sum_congr rfl fun x _ => by
      simp only [U,trace_smul,(h.density x).2,Complex.smul_re,smul_eq_mul,Complex.one_re,mul_one]
  refine ⟨M,hM,fun i => ?_⟩
  have he : H * marginal M i * H = marginal U i := by
    rw [marginal,pay_sandwich]
    simp only [hm,marginal]
  have hx : b * (∑ x, w x) ≤ (A i * marginal U i).trace.re := by
    unfold U
    rw [moment,Finset.mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [mul_comm b]
    exact mul_le_mul_of_nonneg_left (h.bound i x) (hw x)
  have hi := pgm_inequality (h.herm i) (h.square i)
    (show (marginal M i).IsHermitian from pay_herm (fun y => (hM.posSemidef y).isHermitian) _)
    hH b
  rw [he,tr] at hi
  have hl : b^2 * (∑ x, w x) ≤ (marginal M i * marginal U i).trace.re := by
    linarith only [hi,mul_le_mul_of_nonneg_left hx hb]
  unfold U at hl
  rw [moment] at hl
  exact hl

include h in
theorem Reflections.hamming (hb : 0 ≤ b) :
    ∃ M : Test (W n) D, IsPOVM M ∧ ∀ x, (n:ℝ)*b^2 ≤ ∑ i, score x i M (R x) := by
  apply povm_minimax (totalBias R) (fun _ => (n:ℝ)*b^2)
  intro w hw
  obtain ⟨M,hM,hm⟩ := h.weighted hb w hw
  refine ⟨M,hM,?_⟩
  change _ ≤ ∑ x, w x * (∑ i, score x i M (R x))
  rw [← sum_mul]
  have hs := sum_le_sum (s := univ) (fun i _ => hm i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_comm] at hs
  simpa only [← Finset.mul_sum,mul_assoc,mul_comm,mul_left_comm] using hs

lemma bitError_nonneg {M : Test (W n) D} (hm : IsPOVM M) (x : W n)
    (hr : (R x).PosSemidef) (i : Fin n) : 0 ≤ bitError M R x i := by
  refine sum_nonneg fun y _ => ?_
  split
  · exact trace_mul_nonneg (hm.posSemidef y) hr
  · exact le_rfl

lemma hamming_errors {M : Test (W n) D} (hm : IsPOVM M) (x : W n) (ht : (R x).trace = 1)
    (h : (n:ℝ)*(2*p-1)^2 ≤ ∑ i, score x i M (R x)) :
    ∑ i, bitError M R x i ≤ 2 * n * p * (1-p) := by
  simp only [score_bias hm ht,bias,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,← Finset.mul_sum] at h
  linarith

theorem universal_hamming_povm (n m : ℕ) (p : ℝ) (hp : 1/2 ≤ p)
    (ρ : W n → Op (W m)) (hρ : IsQRAC n m p ρ) :
    ∃ Q, IsPOVM Q ∧ ∀ x, ∑ i, bitError Q ρ x i ≤ 2*n*p*(1-p) := by
  obtain ⟨A,ha⟩ := hρ.reflections
  obtain ⟨M,hM,hm⟩ := ha.hamming (by linarith)
  let U := inc (Sum.inl : W m → W m ⊕ W m)
  have hu : Uᴴ * U = 1 := inc_iso Sum.inl_injective
  refine ⟨_,hM.pull hu,fun x => hamming_errors (hM.pull hu) x (hρ.density x).2 ?_⟩
  simpa only [score_lift] using hm x

end C24
end
