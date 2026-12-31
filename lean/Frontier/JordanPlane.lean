import Frontier.JordanBasis

/-! An orthonormal basis of a block places its two axes along Z and X,
with nonnegative coefficients. -/
open Matrix Real
open scoped ComplexOrder
noncomputable section
namespace C24.Frontier.Jordan
open Allocation PurePair

lemma canonical {A B : Op Bit} {c s : ℝ}
    (ha : A.IsHermitian) (hb : B.IsHermitian) (haa : A*A=c^2 • 1) (hbb : B*B=s^2 • 1)
    (hat : A.trace=0) (hbt : B.trace=0) (hab : A*B+B*A=0) (hc : 0 ≤ c) (hs : 0 ≤ s) :
    ∃ U : Op Bit, Uᴴ*U=1 ∧ Uᴴ*A*U=c • pauli 2 ∧ Uᴴ*B*U=s • pauli 0 := by
  rcases hc.eq_or_lt with h|h
  · subst c
    have hz : A = 0 := conjTranspose_mul_self_eq_zero.mp (by
      rw [ha.eq,haa,zero_pow (by decide),zero_smul])
    obtain ⟨U,hu,he⟩ := axis_x hb hbb hbt
    exact ⟨U,hu,by rw [hz,Matrix.mul_zero,Matrix.zero_mul,zero_smul],he⟩
  obtain ⟨U,hu,he⟩ := axis_z ha haa hat
  have hv : U*Uᴴ=1 := mul_eq_one_comm.mp hu
  let Y := Uᴴ*B*U
  have hy : Y.IsHermitian := isHermitian_conjTranspose_mul_mul U hb
  have hy2 : Y*Y=s^2 • 1 := by
    unfold Y
    rw [rotate_mul U hv,hbb,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,hu]
  have h0 : (Uᴴ*A*U)*Y+Y*(Uᴴ*A*U)=0 := by
    unfold Y
    rw [rotate_mul U hv,rotate_mul U hv,← add_mul,← mul_add,hab,Matrix.mul_zero,Matrix.zero_mul]
  rw [he,Matrix.smul_mul,Matrix.mul_smul,← smul_add] at h0
  have hxy := (smul_eq_zero.mp h0).resolve_left h.ne'
  obtain ⟨V,hv',hx,hz⟩ := axis_phase hy hy2 hxy hs
  refine ⟨U*V,rotate_iso hu hv',?_,?_⟩
  · rw [rotate_more,he,Matrix.mul_smul,Matrix.smul_mul,hx]
  · rw [rotate_more]
    exact hz

variable {U V E : Op Vtx} {t : ℝ} {T : Bank Vtx Bit}

lemma compress_mul (ht : T*Tᴴ=E) (A B : Op Vtx) (hc : B*E=E*B) :
    (Tᴴ*A*T)*(Tᴴ*B*T) = Tᴴ*(A*B*E)*T := by
  have he : A*B*E=A*E*B := by rw [Matrix.mul_assoc,hc,← Matrix.mul_assoc]
  rw [he,← ht]
  simp only [Matrix.mul_assoc]

structure Plane (U V E : Op Vtx) (T : Bank Vtx Bit) (φ : ℝ) : Prop where
  iso : Tᴴ*T=1
  range : T*Tᴴ=E
  sumAxis : U*T=T*(cos φ • pauli 2)
  diffAxis : V*T=T*(sin φ • pauli 0)

lemma block_plane (h : Balanced U V) (e : Block U V E t) (hr : E.rank=2) :
    ∃ T, Plane U V E T (arccos (√t)) := by
  have htr : E.trace=(Fintype.card Bit:ℂ) := by rw [trace_rank e.idem,hr]; norm_num [Bit]
  obtain ⟨J,hj,hj'⟩ := project_frame e.herm e.idem htr
  let A := Jᴴ*U*J
  let B := Jᴴ*V*J
  have ha : A.IsHermitian := isHermitian_conjTranspose_mul_mul J h.hermU
  have hb : B.IsHermitian := isHermitian_conjTranspose_mul_mul J h.hermV
  have hc : Jᴴ*E*J=1 := by rw [← hj',← Matrix.mul_assoc,hj,Matrix.one_mul,hj]
  have haa : A*A=(√t)^2 • 1 := by
    unfold A
    rw [compress_mul hj' _ _ e.commuteU,e.axisU,Matrix.mul_smul,Matrix.smul_mul,hc,
      Real.sq_sqrt e.mem.1]
  have hbb : B*B=(√(1-t))^2 • 1 := by
    unfold B
    rw [compress_mul hj' _ _ e.commuteV,e.axisV,Matrix.mul_smul,Matrix.smul_mul,hc,
      Real.sq_sqrt (sub_nonneg.mpr e.mem.2)]
  have hat : A.trace=0 := by
    unfold A
    rw [trace_mul_cycle,hj',← e.commuteU,e.trU]
  have hbt : B.trace=0 := by
    unfold B
    rw [trace_mul_cycle,hj',← e.commuteV,e.trV]
  have hab : A*B+B*A=0 := by
    unfold A B
    rw [compress_mul hj' _ _ e.commuteV,compress_mul hj' _ _ e.commuteU,
      ← Matrix.add_mul,← Matrix.mul_add,← add_mul,h.anti,Matrix.zero_mul,
      Matrix.mul_zero,Matrix.zero_mul]
  obtain ⟨W,hw,hu,hv⟩ := canonical ha hb haa hbb hat hbt hab (sqrt_nonneg _) (sqrt_nonneg _)
  let T := J*W
  have hi : Tᴴ*T=1 := by
    unfold T
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Wᴴ Jᴴ J,hj,Matrix.mul_one,hw]
  have ht : T*Tᴴ=E := by
    unfold T
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc J W Wᴴ,mul_eq_one_comm.mp hw,
      Matrix.mul_one,hj']
  have he (D : Op Vtx) (Z : Op Bit) (hD : D*E=E*D) (hZ : Wᴴ*(Jᴴ*D*J)*W=Z) :
      D*T=T*Z := by
    have hm : Tᴴ*D*T=Z := by
      unfold T
      simp only [conjTranspose_mul,Matrix.mul_assoc] at hZ ⊢
      exact hZ
    rw [← hm,← Matrix.mul_assoc T (Tᴴ*D) T,← Matrix.mul_assoc T Tᴴ D,ht,← hD,Matrix.mul_assoc D E T,
      ← ht,Matrix.mul_assoc T Tᴴ T,hi,Matrix.mul_one]
  refine ⟨T,hi,ht,?_,?_⟩
  · rw [cos_arccos (by linarith [sqrt_nonneg t]) (sqrt_le_one.mpr e.mem.2)]
    exact he _ _ e.commuteU hu
  · rw [sin_arccos,Real.sq_sqrt e.mem.1]
    exact he _ _ e.commuteV hv

end C24.Frontier.Jordan
end

