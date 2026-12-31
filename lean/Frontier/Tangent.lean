import Frontier.Variance

/-! A polynomial supporting line for the sharp spectral filter. Multiplying
the slack by the squared gain reduces it to a product of two squares
and a nonnegative term. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24.Frontier

lemma tangent {z c a t K : ℝ} (hz : 0 < z) (hz' : z ≤ 2*c)
    (he : z^2 * (1 + a*t) = 1) (hc : c^2 * (1 + a*K) = 1) :
    c^2 - c^4*a*(t-K) ≤ z*z - 2*((c-z)*(c-z)) := by
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hz)
  have h := mul_nonneg (sq_nonneg (c-z))
    (add_nonneg (sq_nonneg c) (mul_nonneg hz.le (sub_nonneg.mpr hz')))
  linarith only [h,congrArg (fun x => c^4*x) he,congrArg (fun x => z^2*c^2*x) hc]

variable {D : Type} [Fintype D] [DecidableEq D] {S G B R : Op D} {u c K ε : ℝ}

structure SharpFilter (G S : Op D) (u c K : ℝ) : Prop extends IsFilter G S u where
  range : (c^2 • (1:Op D) - (c • (1:Op D)-G)*(c • (1:Op D)-G)).PosSemidef
  lower : (G*G - (2:ℝ) • ((c • (1:Op D)-G)*(c • (1:Op D)-G)) -
    (c^2 • (1:Op D) - (c^4*(u^2/(1+2*u))) • (S-K • (1:Op D)))).PosSemidef

lemma sharpFilter_exists (hs : S.PosSemidef) (hu : 0 ≤ u) (hc : 1 ≤ 2*c)
    (he : c^2 * (1 + u^2/(1+2*u)*K) = 1) : ∃ G, SharpFilter G S u c K := by
  obtain ⟨L⟩ := diagCalc_exists hs
  let e := fun _ : ℝ => (1:ℝ)
  let i := fun t : ℝ => t
  have hi : L.map i = S := L.self
  have h1 : L.map e = 1 := L.one
  have hh (t : ℝ) (ht : 0 ≤ t) : 0 < gain u t ∧ gain u t ≤ 2*c ∧
      gain u t ^ 2 * (1 + u^2/(1+2*u)*t) = 1 := by
    have h : 0 ≤ u^2*t/(1+2*u) := by positivity
    unfold gain
    refine ⟨by positivity,le_trans ?_ hc,?_⟩
    · exact (div_le_iff₀ (by positivity)).mpr (by
        rw [one_mul]; exact Real.one_le_sqrt.mpr (by linarith))
    · rw [div_pow,Real.sq_sqrt (by positivity),one_pow,div_mul_eq_mul_div (u^2) (1+2*u) t,
        div_mul_cancel₀ _ (by positivity)]
  refine ⟨L.map (gain u),⟨L.herm _,?_,?_,?_⟩,?_,?_⟩
  · have h := L.eq (fun t => gain u t * ((1+2*u)*e t + u^2*i t) * gain u t)
      (fun t => (1+2*u)*e t) (by
        intro t ht
        simpa only [e,i,mul_one] using (gain_spec hu ht).1)
    rw [L.mul,L.mul,L.add,L.scale,L.scale,h1,hi] at h
    exact h
  · have h := L.nonneg (fun t => (u^2/4)*i t - (e t-gain u t)*(e t-gain u t))
      (fun t ht => sub_nonneg.mpr (by simpa only [e,i,pow_two] using (gain_spec hu ht).2.1))
    rw [L.sub,L.scale,L.mul,L.sub,h1,hi] at h
    exact h
  · have h := L.nonneg (fun t => 4*e t - (e t+gain u t)*(e t+gain u t))
      (fun t ht => sub_nonneg.mpr (by simpa only [e,mul_one,pow_two] using (gain_spec hu ht).2.2))
    rw [L.sub,L.scale,L.mul,L.add,h1] at h
    exact h
  · have h := L.nonneg (fun t => c^2*e t - (c*e t-gain u t)*(c*e t-gain u t))
      (by
        intro t ht
        simp only [e,mul_one]
        obtain ⟨hz,hz',_⟩ := hh t ht
        nlinarith only [mul_nonneg hz.le (sub_nonneg.mpr hz')])
    rw [L.sub,L.scale,L.mul,L.sub,L.scale,h1] at h
    exact h
  · have h := L.nonneg (fun t => gain u t * gain u t - 2*((c*e t-gain u t)*(c*e t-gain u t)) -
        (c^2*e t - (c^4*(u^2/(1+2*u)))*(i t-K*e t)))
      (by
        intro t ht
        simp only [e,i,mul_one]
        obtain ⟨hz,hz',hz2⟩ := hh t ht
        exact sub_nonneg.mpr (tangent hz hz' hz2 he))
    rw [L.sub,L.sub,L.mul,L.scale,L.mul,L.sub,L.scale,L.sub,L.scale,L.scale,L.sub,L.scale,
      h1,hi] at h
    exact h

lemma SharpFilter.ev (hf : SharpFilter G S u c K) (hb : B.IsHermitian) (h2 : B*B = 1)
    (hr : R.PosSemidef) (ht : R.trace = 1) (hε : 0 < ε) (_hu : 0 ≤ u)
    (h1 : 1-2*ε ≤ (B * R).trace.re) :
    c^2*(1-4*√ε-2*ε) - c^4*(u^2/(1+2*u))*((S*R).trace.re-K) ≤ (G*B*G*R).trace.re := by
  let X := c • (1:Op D)-G
  let Y := (1:Op D)-B
  have hx : X.IsHermitian := (hermScale isHermitian_one _).sub hf.herm
  have hy : Y.IsHermitian := isHermitian_one.sub hb
  have hX : cost X R ≤ c^2 := by
    have h := trace_mul_nonneg hf.range hr
    rw [sub_mul,Matrix.smul_mul,Matrix.one_mul,trace_sub,trace_smul,ht,Complex.sub_re,
      Complex.smul_re,Complex.one_re,smul_eq_mul,mul_one] at h
    exact sub_nonneg.mp h
  have hY : cost Y R ≤ 4*ε := by
    unfold cost Y
    rw [sub_mul,Matrix.one_mul,mul_sub,Matrix.mul_one,h2,sub_mul,sub_mul,sub_mul,
      Matrix.one_mul,trace_sub,trace_sub,trace_sub,ht]
    simp only [Complex.sub_re,Complex.one_re]
    linarith only [h1]
  have hcross : -(4*c^2*√ε) ≤ c*((X*Y*R).trace.re+(Y*X*R).trace.re) := by
    have h := cost_nonneg ((hermScale hx (2*√ε)).add (hermScale hy c)) hr
    simp only [cost,add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,trace_add,trace_smul,
      Complex.add_re,Complex.smul_re,smul_eq_mul] at h
    have hx' := mul_le_mul_of_nonneg_left hX (sq_nonneg (2*√ε))
    have hy' := mul_le_mul_of_nonneg_left hY (sq_nonneg c)
    rw [mul_pow,Real.sq_sqrt hε.le] at hx'
    unfold cost at hx' hy'
    apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr hε)
    linarith only [h,hx',hy',congrArg (fun e => e*(X*X*R).trace.re) (Real.sq_sqrt hε.le),
      congrArg (fun e => e*c^2) (Real.sq_sqrt hε.le)]
  have hpos : (1+B).PosSemidef := by
    have h := hermSquare (isHermitian_one.add hb)
    rw [add_mul,Matrix.one_mul,mul_add,Matrix.mul_one,h2,add_comm B (1:Op D)] at h
    simpa only [← two_smul ℝ (1+B),inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)] using
      h.smul (show (0:ℝ) ≤ (2:ℝ)⁻¹ by norm_num)
  have hdelta : 0 ≤ ((X*(1+B)*X)*R).trace.re := by
    have hs := hpos.mul_mul_conjTranspose_same X
    rw [hx.eq] at hs
    exact trace_mul_nonneg hs hr
  have hl := trace_mul_nonneg hf.lower hr
  change 0 ≤ ((G*G - (2:ℝ) • (X*X) - _) * R).trace.re at hl
  simp only [sub_mul,Matrix.smul_mul,Matrix.one_mul,trace_sub,trace_smul,
    Complex.sub_re,Complex.smul_re,smul_eq_mul,ht,Complex.one_re] at hl
  have hid : G*B*G = G*G - (2:ℝ) • (X*X) + c^2 • (B-1) + c • (X*Y+Y*X) + X*(1+B)*X := by
    simp only [X,Y,sub_mul,mul_sub,add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.one_mul,Matrix.mul_one,Matrix.mul_assoc]
    module
  rw [hid]
  simp only [add_mul,sub_mul,Matrix.smul_mul,Matrix.one_mul,trace_add,trace_sub,trace_smul,
    Complex.add_re,Complex.sub_re,Complex.smul_re,smul_eq_mul,ht,Complex.one_re]
  linarith only [hl,hcross,hdelta,mul_le_mul_of_nonneg_left h1 (sq_nonneg c)]

end C24.Frontier
end
