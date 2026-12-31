import Wave2.Filter

/-! Universal one-copy pointwise decoding. The same output POVM satisfies
both error estimates and the bias guarantee, including the endpoints. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24

variable {D : Type} [Fintype D] [DecidableEq D] {n m : ℕ} {p b u K : ℝ}
  {A : Fin n → Op D} {R : W n → Op D} {M : Test (W n) D} {G : Op D}

def corrected (A : Fin n → Op D) (M : Test (W n) D) (u : ℝ) (G : Op D) (y : W n) :=
  (1+2*u)⁻¹ • (G * raw A M u y * G)

lemma IsFilter.povm (hf : IsFilter G (energy (residual A M)) u)
    (ha : ∀ i, (A i).IsHermitian) (hm : IsPOVM M) (hu : 0 ≤ u) :
    IsPOVM (corrected A M u G) := by
  refine ⟨fun y => ?_,?_⟩
  · have h := (raw_psd ha hm hu y).mul_mul_conjTranspose_same G
    rw [hf.herm.eq] at h
    exact h.smul (by positivity)
  · unfold corrected
    rw [← Finset.smul_sum,← Finset.sum_mul,← Finset.mul_sum,raw_sum A hm,hf.normalize,
      inv_smul_smul₀ (by positivity)]

lemma corrected_marginal (A : Fin n → Op D) (M : Test (W n) D) (u : ℝ) (G : Op D) (i : Fin n) :
    marginal (corrected A M u G) i = (2*u/(1+2*u)) • (G * A i * G) := by
  have he : marginal (corrected A M u G) i =
      (1+2*u)⁻¹ • (G * marginal (raw A M u) i * G) := by
    rw [marginal,marginal,pay_sandwich]
    simp only [pay,corrected,Finset.smul_sum,smul_comm (sgn _)]
  rw [he,raw_marginal,Matrix.mul_smul,Matrix.smul_mul,smul_smul,← div_eq_inv_mul]

lemma Reflections.correct (hA : Reflections A R b) (hm : IsPOVM M)
    (hb : 0 < b) (hk : 0 < K) (hs : ∀ x, (energy (residual A M) * R x).trace.re ≤ K) :
    ∃ Q : Test (W n) D, IsPOVM Q ∧ ∀ x i, b^2 / (2*(b+√K)) ≤ score x i Q (R x) := by
  let u := b/(2*√K)
  have hu : 0 < u := by unfold u; positivity
  have hU : u^2*K = b^2/4 := by
    unfold u
    rw [div_pow,mul_pow,Real.sq_sqrt hk.le]
    field_simp
    ring
  have hX (i) : (residual A M i).IsHermitian := (hA.herm i).sub (hm.marginal_herm i)
  obtain ⟨G,hf⟩ := filter_exists (energy_psd hX) hu.le
  refine ⟨_,hf.povm hA.herm hm hu.le,fun x i => ?_⟩
  let B := sgn (x i) • A i
  have hh : B.IsHermitian := hermScale (hA.herm i) _
  have h2 : B*B = 1 := by unfold B; rw [smul_mul_smul_comm,sgn_mul_self,one_smul,hA.square]
  have hd : b ≤ (B * R x).trace.re := by
    rw [show B = sgn (x i) • A i from rfl,Matrix.smul_mul,trace_smul,
      Complex.smul_re,smul_eq_mul]
    exact hA.bound i x
  have he := hf.ev hh h2 (hA.density x).1 (hA.density x).2 hb hd (hs x) hU
  have eq : b^2/(2*(b+√K)) = (2*u/(1+2*u))*(b/2) := by
    unfold u
    field_simp
    ring
  rw [eq]
  apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*u/(1+2*u))).trans_eq
  change _ = sgn (x i) * (marginal (corrected A M u G) i * R x).trace.re
  rw [corrected_marginal]
  simp only [B,Matrix.smul_mul,Matrix.mul_smul,trace_smul,Complex.smul_re,smul_eq_mul]
  ring

def pointwiseBias (n : ℕ) (p : ℝ) :=
  (2*p-1)^2 / (2 * ((2*p-1) + √(residualK n p)))

lemma pointwiseBias_nonneg (n : ℕ) (hp : 1/2 ≤ p) : 0 ≤ pointwiseBias n p := by
  unfold pointwiseBias
  have : 0 ≤ 2*p-1 := by linarith
  positivity

lemma pointwiseBias_le_one (n : ℕ) (hp : 1/2 ≤ p) (hp' : p ≤ 1) : pointwiseBias n p ≤ 1 := by
  unfold pointwiseBias
  rcases hp.eq_or_lt with h|h
  · subst p; norm_num
  have hpos : 0 < 2*p-1 := by linarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith [Real.sqrt_nonneg (residualK n p)]

lemma pointwiseBias_constant (n : ℕ) (hp : 3/4 ≤ p) (hp' : p ≤ 1) :
    1 / (48 * √(1 + n*(1-p))) ≤ pointwiseBias n p := by
  let z := (n:ℝ)*(1-p)
  have hz : 0 ≤ z := mul_nonneg (by positivity) (by linarith)
  have hz' : 1 ≤ √(1+z) := by
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 1+z),Real.sqrt_nonneg (1+z)]
  have h2 : √(2*p) ≤ 3/2 := by
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ 2*p)]
  have hk : √(residualK n p) ≤ 5*√(1+z) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    have ha : 4*(1+√(2*p))^2 ≤ 25 := by nlinarith [Real.sqrt_nonneg (2*p)]
    have he : residualK n p = z*(4*(1+√(2*p))^2) := by unfold z residualK; ring
    rw [he]
    linarith only [mul_le_mul_of_nonneg_left ha hz]
  have hb : 0 < 2*p-1 := by linarith
  have hb' : 1/4 ≤ (2*p-1)^2 := by nlinarith
  change 1/(48*√(1+z)) ≤ _
  unfold pointwiseBias
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hb' (show 0 ≤ 48*√(1+z) by positivity),
    hk,hz',hp']

lemma Reflections.joint (hA : Reflections A R (2*p-1)) (hp : 1/2 ≤ p) (hp' : p ≤ 1) :
    ∃ Q : Test (W n) D, IsPOVM Q ∧ ∀ x i,
      max (1-2*(2*n*p*(1-p))) (pointwiseBias n p) ≤ score x i Q (R x) := by
  obtain ⟨M,hM,hm⟩ := hA.hamming (by linarith)
  by_cases h : pointwiseBias n p ≤ 1-2*(2*n*p*(1-p))
  · rw [max_eq_left h]
    refine ⟨M,hM,fun x i => ?_⟩
    obtain ⟨hr,ht⟩ := hA.density x
    have hi := (single_le_sum (fun j _ => bitError_nonneg hM x hr j) (mem_univ i)).trans
      (hamming_errors hM x ht (hm x))
    rw [score_bias hM ht,bias]
    linarith
  rw [max_eq_right (le_of_not_ge h)]
  by_cases hn : n = 0
  · subst n; exact ⟨M,hM,fun _ i => Fin.elim0 i⟩
  have hp1 : p < 1 := by
    by_contra! he
    have e : p = 1 := le_antisymm hp' he
    apply h
    rw [e]
    simpa using pointwiseBias_le_one n (p := 1) (by norm_num) le_rfl
  rcases hp.eq_or_lt with h0|h0
  · refine ⟨fair n D,fair_povm,fun x i => ?_⟩
    rw [score,ev,fair_bit,Matrix.zero_mul,trace_zero,Complex.zero_re,mul_zero]
    subst p
    norm_num [pointwiseBias]
  have hK : 0 < residualK n p := by
    unfold residualK
    have : 0 < 1-p := by linarith
    positivity
  exact hA.correct hM (by linarith) hK (fun x => hA.energy_le hp hM x (hm x))

theorem universal_upper_bound_povm (n m : ℕ) (p : ℝ) (hp : 1/2 ≤ p) (hp' : p ≤ 1)
    (ρ : W n → Op (W m)) (hρ : IsQRAC n m p ρ) :
    ∃ Q, IsPOVM Q ∧ ∀ x i,
      (2*p-1)^2 / (2 * ((2*p-1) + √(residualK n p))) ≤ bias Q ρ x i ∧
      bitError Q ρ x i ≤ min (2*n*p*(1-p)) (1/2) ∧
      bitError Q ρ x i ≤ min (2*n*(1-p)) (1/2) ∧
      (3/4 ≤ p → 1 / (48 * √(1 + n*(1-p))) ≤ bias Q ρ x i ∧
        bitError Q ρ x i ≤ (1 - 1 / (48 * √(1 + n*(1-p)))) / 2) := by
  obtain ⟨A,hA⟩ := hρ.reflections
  obtain ⟨M,hM,hm⟩ := hA.joint hp hp'
  let U := inc (Sum.inl : W m → W m ⊕ W m)
  have hu : Uᴴ * U = 1 := inc_iso Sum.inl_injective
  have hQ := hM.pull hu
  refine ⟨_,hQ,fun x i => ?_⟩
  have h := hm x i
  rw [score_lift,score_bias hQ (hρ.density x).2,max_le_iff] at h
  have h0 := (pointwiseBias_nonneg n hp).trans h.2
  have hlin := h.1
  rw [bias] at hlin h0
  have hv : bitError (pull U M) ρ x i ≤ min (2*n*p*(1-p)) (1/2) :=
    le_min (by linarith) (by linarith)
  refine ⟨h.2,hv,hv.trans (min_le_min ?_ le_rfl),fun h3 => ?_⟩
  · have hn : 0 ≤ 2*(n:ℝ)*(1-p) := mul_nonneg (by positivity) (by linarith)
    linarith only [mul_le_of_le_one_right hn hp']
  · have hhi := (pointwiseBias_constant n h3 hp').trans h.2
    exact ⟨hhi,by rw [bias] at hhi; linarith⟩

end C24
end
