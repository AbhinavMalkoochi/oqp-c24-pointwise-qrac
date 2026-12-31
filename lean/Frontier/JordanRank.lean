import Frontier.JordanSpectrum

/-! A nonzero spectral block has even rank. This also accounts for
classical endpoint lines, which occur in pairs by balance. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24.Frontier.Jordan
open Allocation PurePair
variable {U V E X F : Op Vtx} {t u c : ℝ}

lemma Block.axes (h : Balanced U V) (e : Block U V E t) :
    C24.Two.Axes E (U*E) (V*E) (√t) (√(1-t)) :=
  C24.Two.axes_restrict h.hermU h.hermV h.anti e.herm e.idem e.commuteU e.commuteV
    (by rw [Real.sq_sqrt e.mem.1,e.axisU])
    (by rw [Real.sq_sqrt (sub_nonneg.mpr e.mem.2),e.axisV])

lemma positive_axis (he : E.IsHermitian) (hee : E*E=E)
    (hx : X.IsHermitian) (hxe : X*E=X) (hxx : X*X=c^2 • E) (ht : X.trace=0)
    (hc : 0 < c) :
    ∃ R : Op Vtx, R.IsHermitian ∧ R*R=R ∧ R*E=R ∧
      X=c • ((2:ℝ) • R-E) ∧ E.trace = 2 * R.trace := by
  let Z := c⁻¹ • X
  have hz : Z.IsHermitian := hermScale hx _
  have hze : Z*E=Z := by unfold Z; rw [Matrix.smul_mul,hxe]
  have hez : E*Z=Z := by
    simpa only [conjTranspose_mul,hz.eq,he.eq] using congrArg conjTranspose hze
  have hzz : Z*Z=E := by
    unfold Z
    rw [smul_mul_smul_comm,hxx,smul_smul,show c⁻¹*c⁻¹*c^2=1 by field_simp,one_smul]
  refine ⟨(1/2:ℝ) • (E+Z),hermScale (he.add hz) _,?_,?_,?_,?_⟩
  · rw [smul_mul_smul_comm,add_mul,mul_add,mul_add,hee,hze,hez,hzz]
    module
  · rw [Matrix.smul_mul,add_mul,hee,hze]
  · have hi : (2:ℝ) • (1/2:ℝ) • (E+Z)-E = Z := by module
    rw [hi]
    unfold Z
    rw [smul_smul,mul_inv_cancel₀ hc.ne',one_smul]
  · rw [trace_smul,trace_add,show Z=c⁻¹ • X from rfl,trace_smul,ht,smul_zero,add_zero,
      Complex.real_smul]
    push_cast
    ring

lemma Block.rank_lower (h : Balanced U V) (e : Block U V E t) (hne : E ≠ 0) :
    2 ≤ E.rank := by
  have ha := e.axes h
  have hex : ∃ R : Op Vtx, R*R=R ∧ E.trace=2*R.trace := by
    rcases e.mem.1.eq_or_lt with ht|ht
    · obtain ⟨R,_,hid,_,_,hr⟩ := positive_axis e.herm e.idem ha.hy ha.hye ha.hyy e.trV
        (by rw [← ht]; norm_num)
      exact ⟨R,hid,hr⟩
    · obtain ⟨R,_,hid,_,_,hr⟩ := positive_axis e.herm e.idem ha.hx ha.hxe ha.hxx e.trU
        (Real.sqrt_pos.mpr ht)
      exact ⟨R,hid,hr⟩
  obtain ⟨R,hR,htr⟩ := hex
  have he : E.rank = 2*R.rank := by
    rw [trace_rank e.idem,trace_rank hR] at htr
    exact_mod_cast htr
  have hn : E.rank ≠ 0 := fun heq => hne (zero_of_trace (psd_of_projection e.herm e.idem)
    (by rw [trace_rank e.idem,heq]; norm_num))
  omega

lemma exhaust (h : Balanced U V) (e : Block U V E t) (f : Block U V F u)
    (he : E≠0) (hf : F≠0) (ho : E*F=0) : E+F=1 ∧ E.rank=2 ∧ F.rank=2 := by
  have ho' : F*E=0 := by
    simpa only [conjTranspose_mul,e.herm.eq,f.herm.eq,conjTranspose_zero] using
      congrArg conjTranspose ho
  have hid : (E+F)*(E+F)=E+F := by
    rw [add_mul,mul_add,mul_add,e.idem,f.idem,ho,ho',add_zero,zero_add]
  have hp : (1-(E+F)).PosSemidef := psd_of_projection
    (isHermitian_one.sub (e.herm.add f.herm)) (by
      rw [sub_mul,Matrix.one_mul,mul_sub,Matrix.mul_one,hid,sub_self,sub_zero])
  have ht : (1-(E+F)).trace.re = 4 - (E.rank:ℝ) - (F.rank:ℝ) := by
    rw [trace_sub,trace_add,trace_rank e.idem,trace_rank f.idem,trace_one,Complex.sub_re,
      Complex.add_re,Complex.natCast_re,Complex.natCast_re,Complex.natCast_re]
    norm_num [Vtx]
    ring
  have hl : (E.rank:ℝ)+F.rank ≤ 4 := by
    linarith only [ht,(Complex.nonneg_iff.mp hp.trace_nonneg).1]
  have hl' : E.rank + F.rank ≤ 4 := by exact_mod_cast hl
  have he' := e.rank_lower h he
  have hf' := f.rank_lower h hf
  have h1 : E.rank=2 := by omega
  have h2 : F.rank=2 := by omega
  exact ⟨(sub_eq_zero.mp (zero_of_trace hp (by rw [ht,h1,h2]; norm_num))).symm,h1,h2⟩

end C24.Frontier.Jordan
end

