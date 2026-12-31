import Wave2.TwoUniversal

/-! Universal two-bit result, without any rank or memory-size restriction. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24
variable {D : Type} [Fintype D] [DecidableEq D] {n m : ℕ} {p a d r : ℝ}

/-- The same embedding works for every separate decoder. -/
lemma simultaneous_reflections {ρ : W n → Op D} (hr : ∀ x, (ρ x).trace = 1)
    (hs : ∀ i, ∃ M : Test Bool D, IsPOVM M ∧ ∀ x, p ≤ (M (x i) * ρ x).trace.re) :
    let U := inc (Sum.inl : D → D ⊕ D)
    ∃ A : Fin n → Op (D ⊕ D), (∀ i, (A i).IsHermitian) ∧
      (∀ i, A i * A i = 1) ∧
      ∀ i x, 2*p-1 ≤ sgn (x i) * (A i * liftR U (ρ x)).trace.re := by
  intro U
  choose M hM hx using hs
  choose P hP he using fun i => binary_dilation (hM i)
  refine ⟨fun i => observable (P i),fun i => observable_herm (hP i).1,
    fun i => observable_square (hP i),fun i x => ?_⟩
  have hu : Uᴴ * U = 1 := inc_iso Sum.inl_injective
  have ht : (liftR U (ρ x)).trace = 1 := by
    rw [liftR,trace_mul_cycle,hu,Matrix.one_mul,hr]
  rw [observable_ev,binary_score (hP i).1 ht,pull_prob,he]
  linarith only [hx i x]

namespace Two
variable {A B : Op D} {M : Test Outcomes D}

lemma Guarantee.ev (h : Guarantee M 1 A B a d r)
    {R : Op D} (hp : R.PosSemidef) (ht : R.trace = 1) {s t : Bool}
    (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hx : 2*p-1 ≤ sgn s * (A*R).trace.re)
    (hy : 2*p-1 ≤ sgn t * (B*R).trace.re) :
    (a+d)*(2*p-1) - r ≤ sgn s * C24.ev M R first ∧
    (a+d)*(2*p-1) - r ≤ sgn t * C24.ev M R second := by
  have h1 := trace_mul_nonneg (h s t).1 hp
  have h2 := trace_mul_nonneg (h s t).2 hp
  simp only [add_mul,sub_mul,Matrix.smul_mul,Matrix.one_mul,trace_add,trace_sub,
    trace_smul,ht,Complex.add_re,Complex.sub_re,Complex.smul_re,Complex.one_re,
    smul_eq_mul] at h1 h2
  unfold C24.ev
  constructor
  · linarith only [h1,mul_le_mul_of_nonneg_left hx ha,mul_le_mul_of_nonneg_left hy hd]
  · linarith only [h2,mul_le_mul_of_nonneg_left hy ha,mul_le_mul_of_nonneg_left hx hd]

def word (z : Outcomes) : W 2 := ![z.1,z.2]

lemma two_branch {ρ : W 2 → Op (W m)} (hρ : IsQRAC 2 m p ρ)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hr : 0 ≤ r)
    (hf : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x^2+y^2=1 → Feasible x y a d r) :
    ∃ Q, IsPOVM Q ∧ ∀ x i, (a+d)*(2*p-1) - r ≤ bias Q ρ x i := by
  obtain ⟨A,hA,hAA,hb⟩ := simultaneous_reflections (fun x => (hρ.density x).2) hρ.decodable
  obtain ⟨M,hM,hm⟩ := from_reflections (hA 0) (hA 1) (hAA 0) (hAA 1) hr hf
  let U := inc (Sum.inl : W m → W m ⊕ W m)
  have hu : Uᴴ * U = 1 := inc_iso Sum.inl_injective
  have hQ := (hM.pull hu).send word
  refine ⟨_,hQ,fun x i => ?_⟩
  have ht : (liftR U (ρ x)).trace = 1 := by
    rw [liftR,trace_mul_cycle,hu,Matrix.one_mul,(hρ.density x).2]
  have hs := hm.ev ((hρ.density x).1.mul_mul_conjTranspose_same U) ht ha hd (hb 0 x) (hb 1 x)
  rw [← score_bias hQ (hρ.density x).2,score,ev_send,ev_pull]
  fin_cases i
  · exact hs.1
  · exact hs.2

end Two

theorem exact_n2_universal (m : ℕ) (p : ℝ) (_hp : 1/2 ≤ p) (_hp' : p ≤ 1)
    (ρ : W 2 → Op (W m)) (hρ : IsQRAC 2 m p ρ) :
    ∃ Q, IsPOVM Q ∧ ∀ x i, max ((2*p-1) / √2)
      ((1 + 1/√2) * (2*p-1) - 1/√2) ≤ bias Q ρ x i := by
  by_cases h : ((2*p-1) / √2) ≤ ((1 + 1/√2) * (2*p-1) - 1/√2)
  · rw [max_eq_right h]
    obtain ⟨Q,hQ,hx⟩ := Two.two_branch hρ (show 0 ≤ Two.g+1/2 by linarith [Two.gpos])
      (show 0 ≤ (1:ℝ)/2 by norm_num) Two.gpos.le (fun _ _ => Two.high)
    refine ⟨Q,hQ,fun x i => ?_⟩
    rw [show 1 + 1/√2 = Two.g + 1/2 + 1/2 by unfold Two.g; ring]
    exact hx x i
  · rw [max_eq_left (le_of_not_ge h)]
    obtain ⟨Q,hQ,hx⟩ := Two.two_branch hρ Two.gpos.le le_rfl le_rfl (fun _ _ => Two.low)
    refine ⟨Q,hQ,fun x i => ?_⟩
    convert hx x i using 1
    unfold Two.g
    ring

theorem pointwiseConjectureAt_two (m : ℕ) (p : ℝ) (hp : 1/2 ≤ p) (hp' : p ≤ 1) :
    PointwiseConjectureAt 2 m p := by
  intro ρ hρ
  obtain ⟨Q,hQ,hx⟩ := exact_n2_universal m p hp hp' ρ hρ
  refine ⟨Q,hQ,fun x i => ?_⟩
  have h := hx x i
  rw [bias,max_le_iff] at h
  by_cases hb : 2*p-1 ≤ 1/√2
  · have he : (2*p-1)/√2 = (2*p-1)*(1/√2) := by ring
    nlinarith [h.1,mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ 2*p-1)]
  · nlinarith [h.2,mul_nonneg (by linarith : 0 ≤ 1-(2*p-1))
      (by linarith : 0 ≤ 2*p-1-1/√2)]

end C24
end
