import Wave2.Universal

/-! The degree-two sign measurement on a family of reflections. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24
variable {n m : ℕ} {D : Type} [Fintype D] [DecidableEq D]

lemma square_word_test (hn : 0 < n) {A : Fin n → Op D}
    (ha : ∀ i, (A i).IsHermitian) (hs : ∀ i, A i * A i = 1) :
    ∃ Q : Test (W n) D, IsPOVM Q ∧ ∀ j, marginal Q j = (1 / √(n:ℝ)) • A j := by
  let u := 1/√(n:ℝ)
  have he : energy A = (n:ℝ) • (1:Op D) := by
    simp only [energy,hs,sum_const,card_univ,Fintype.card_fin,Nat.cast_smul_eq_nsmul]
  have hu : u^2 * n = 1 := by
    rw [show u = 1/√(n:ℝ) from rfl,div_pow,one_pow,Real.sq_sqrt (by positivity),
      div_mul_cancel₀ _ (by positivity)]
  let Q : Test (W n) D := fun y => (1/2:ℝ) • sqTest A u y
  refine ⟨Q,⟨fun y => ?_,?_⟩,fun j => ?_⟩
  · have hh : (1+u • signSum A y).IsHermitian :=
      isHermitian_one.add (hermScale (hermSum fun i _ => hermScale (ha i) _) _)
    exact ((hermSquare hh).smul (by positivity : 0 ≤ ((2:ℝ)^n)⁻¹)).smul (by norm_num)
  · unfold Q
    rw [← Finset.smul_sum,sqTest_sum,he,smul_smul,hu]
    module
  · have h : marginal Q j = (1/2:ℝ) • marginal (sqTest A u) j := by
      simp only [Q,marginal,pay,Finset.smul_sum,smul_comm (sgn _)]
    rw [h,sqTest_marginal,smul_smul,show (1/2:ℝ)*(2*u) = u by ring]

theorem universal_sqrt_bias (n m : ℕ) (hn : 0 < n) (p : ℝ)
    (ρ : W n → Op (W m)) (hρ : IsQRAC n m p ρ) :
    ∃ Q, IsPOVM Q ∧ ∀ x i, (2*p-1)/√(n:ℝ) ≤ bias Q ρ x i := by
  obtain ⟨A,hA⟩ := hρ.reflections
  obtain ⟨M,hM,hm⟩ := square_word_test hn hA.herm hA.square
  let U := inc (Sum.inl : W m → W m ⊕ W m)
  have hu : Uᴴ * U = 1 := inc_iso Sum.inl_injective
  refine ⟨_,hM.pull hu,fun x i => ?_⟩
  rw [← score_bias (hM.pull hu) (hρ.density x).2,← score_lift]
  change _ ≤ sgn (x i) * (marginal M i * _).trace.re
  rw [hm,Matrix.smul_mul,trace_smul,Complex.smul_re,smul_eq_mul]
  apply (div_le_div_of_nonneg_right (hA.bound i x) (Real.sqrt_nonneg _)).trans_eq
  ring

theorem pointwiseConjectureAt_sqrt (n m : ℕ) (hn : 0 < n) (p : ℝ)
    (hp : 1/2 ≤ p) (hb : 2*p-1 ≤ 1/√(n:ℝ)) : PointwiseConjectureAt n m p := by
  intro ρ hρ
  obtain ⟨Q,hQ,hx⟩ := universal_sqrt_bias n m hn p ρ hρ
  refine ⟨Q,hQ,fun x i => ?_⟩
  have h := hx x i
  rw [bias,div_eq_mul_one_div] at h
  linarith only [h,mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ 2*p-1)]

theorem pointwiseConjectureAt_four_or_less (n : ℕ) (hn : n ≤ 4) (m : ℕ) :
    PointwiseConjectureAt n m (3/4) := by
  by_cases h : n = 0
  · subst n; exact fun _ _ => ⟨fair 0 _,fair_povm,fun _ i => Fin.elim0 i⟩
  apply pointwiseConjectureAt_sqrt n m (Nat.pos_of_ne_zero h) _ (by norm_num)
  have hh : √(n:ℝ) ≤ 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num; exact_mod_cast hn⟩
  norm_num
  simpa only [one_div] using (one_div_le_one_div_of_le (by positivity) hh)

end C24
end
