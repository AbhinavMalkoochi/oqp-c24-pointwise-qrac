import Wave2.Correction

/-! Normalize the corrected measurement by a positive inverse square root. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24

def gain (u t : ℝ) : ℝ := 1/√(1 + u^2*t/(1+2*u))

lemma gain_spec {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    gain u t * ((1+2*u) + u^2*t) * gain u t = 1+2*u ∧
    (1-gain u t)^2 ≤ (u^2/4)*t ∧ (1+gain u t)^2 ≤ 4 := by
  let a := u^2*t/(1+2*u)
  have ha : 0 ≤ a := by unfold a; positivity
  have ha' : a ≤ u^2*t := div_le_self (by positivity) (by linarith)
  let z := √(1+a)
  have hz : 1 ≤ z := by
    have h := Real.sq_sqrt (show 0 ≤ 1+a by positivity)
    unfold z
    nlinarith [Real.sqrt_nonneg (1+a)]
  have hz0 : 0 < z := by linarith
  have hz2 : z^2 = 1+a := Real.sq_sqrt (by positivity)
  change 1/z * _ * (1/z) = _ ∧ (1-1/z)^2 ≤ _ ∧ (1+1/z)^2 ≤ _
  have he : z^2 * (1+2*u) = 1+2*u+u^2*t := by
    rw [hz2,add_mul,one_mul]
    unfold a
    rw [div_mul_cancel₀ _ (by positivity)]
  refine ⟨?_,?_,?_⟩
  · rw [← he]
    field_simp
  · have h1 : (z-1) ≤ a/2 := by nlinarith [sq_nonneg (z-1)]
    have h2 : (1-1/z)^2 = (z-1)^2 / z^2 := by field_simp
    rw [h2,hz2]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [mul_self_le_mul_self (by linarith) h1,mul_le_mul_of_nonneg_right ha' ha]
  · have h1 : 1/z ≤ 1 := (div_le_iff₀ hz0).mpr (by linarith)
    nlinarith [show 0 ≤ 1/z by positivity]

variable {D : Type} [Fintype D] [DecidableEq D] {S G B R : Op D} {u b K : ℝ}

structure IsFilter (G S : Op D) (u : ℝ) : Prop where
  herm : G.IsHermitian
  normalize : G * ((1+2*u) • (1 : Op D) + u^2 • S) * G = (1+2*u) • (1 : Op D)
  change : ((u^2/4) • S - (1-G)*(1-G)).PosSemidef
  bounded : ((4:ℝ) • (1 : Op D) - (1+G)*(1+G)).PosSemidef

lemma filter_exists (hs : S.PosSemidef) (hu : 0 ≤ u) : ∃ G, IsFilter G S u := by
  obtain ⟨L⟩ := diagCalc_exists hs
  let i := fun t : ℝ => t
  let e := fun _ : ℝ => (1:ℝ)
  have hi : L.map i = S := L.self
  have he : L.map e = 1 := L.one
  refine ⟨L.map (gain u),L.herm _,?_,?_,?_⟩
  · have h := L.eq (fun t => gain u t * ((1+2*u)*e t + u^2*i t) * gain u t)
      (fun t => (1+2*u)*e t) (by
        intro t ht
        simpa only [e,i,mul_one] using (gain_spec hu ht).1)
    rw [L.mul,L.mul,L.add,L.scale,L.scale,he,hi] at h
    exact h
  · have h := L.nonneg (fun t => (u^2/4)*i t - (e t-gain u t)*(e t-gain u t))
      (fun t ht => sub_nonneg.mpr (by simpa only [e,i,pow_two] using (gain_spec hu ht).2.1))
    rw [L.sub,L.scale,L.mul,L.sub,he,hi] at h
    exact h
  · have h := L.nonneg (fun t => 4*e t - (e t+gain u t)*(e t+gain u t))
      (fun t ht => sub_nonneg.mpr (by simpa only [e,mul_one,pow_two] using (gain_spec hu ht).2.2))
    rw [L.sub,L.scale,L.mul,L.add,he] at h
    exact h

/-- The symmetrized difference avoids any appeal to a norm inequality. -/
lemma filter_quadratic (hg : G.IsHermitian) (hb : B.IsHermitian) (h2 : B*B = 1)
    (t : ℝ) (hr : R.PosSemidef) :
    2*t*((B*R).trace.re - (G*B*G*R).trace.re) ≤ cost (1-G) R + t^2*cost (1+G) R := by
  let Z := (1-G) - t • (B * (1+G))
  have hh := trace_mul_nonneg (posSemidef_conjTranspose_mul_self Z) hr
  have hz : Zᴴ * Z = (1-G)*(1-G) + t^2 • ((1+G)*(1+G)) -
      (2*t) • (B-G*B*G) := by
    have he : ((1+G)*B)*(B*(1+G)) = (1+G)*(1+G) := by
      rw [← Matrix.mul_assoc,Matrix.mul_assoc (1+G) B B,h2,Matrix.mul_one]
    unfold Z
    rw [conjTranspose_sub,conjTranspose_sub,conjTranspose_one,hg.eq,conjTranspose_smul,
      star_trivial,conjTranspose_mul,conjTranspose_add,conjTranspose_one,hg.eq,hb.eq,
      sub_mul,mul_sub (1-G) (1-G),mul_sub (t • ((1+G)*B)) (1-G),smul_mul_smul_comm,he]
    simp only [Matrix.smul_mul,Matrix.mul_smul,sub_mul,mul_sub,add_mul,mul_add,
      Matrix.one_mul,Matrix.mul_one,Matrix.mul_assoc]
    module
  rw [hz] at hh
  simp only [sub_mul,add_mul,Matrix.smul_mul,trace_sub,trace_add,trace_smul,Complex.sub_re,
    Complex.add_re,Complex.smul_re,smul_eq_mul] at hh
  simp only [cost,sub_mul,add_mul,trace_sub,trace_add,Complex.sub_re,Complex.add_re]
  linarith only [hh]

lemma IsFilter.ev (hf : IsFilter G S u) (hb : B.IsHermitian) (h2 : B*B = 1)
    (hr : R.PosSemidef) (ht : R.trace = 1)
    (hpos : 0 < b) (h1 : b ≤ (B * R).trace.re) (hk : (S * R).trace.re ≤ K)
    (hu : u^2 * K = b^2/4) :
    b/2 ≤ (G*B*G*R).trace.re := by
  have hx : cost (1-G) R ≤ b^2/16 := by
    have hh := trace_mul_nonneg hf.change hr
    rw [sub_mul,Matrix.smul_mul,trace_sub,trace_smul,Complex.sub_re,Complex.smul_re,smul_eq_mul] at hh
    unfold cost
    linarith only [hh,hu,mul_le_mul_of_nonneg_left hk (sq_nonneg u)]
  have hy : cost (1+G) R ≤ 4 := by
    have hh := trace_mul_nonneg hf.bounded hr
    rw [sub_mul,Matrix.smul_mul,Matrix.one_mul,trace_sub,trace_smul,ht,Complex.sub_re,
      Complex.smul_re,Complex.one_re,smul_eq_mul] at hh
    unfold cost
    linarith only [hh]
  have he := filter_quadratic hf.herm hb h2 (b/8) hr
  apply le_of_mul_le_mul_left _ hpos
  linarith only [he,hx,mul_le_mul_of_nonneg_left hy (sq_nonneg (b/8)),
    mul_le_mul_of_nonneg_left h1 hpos.le]

end C24
end
