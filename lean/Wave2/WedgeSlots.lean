import Wave2.WedgeNorm

/-! Exact amplitudes in the two adjacent grades seen by the decoder. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24.Wedge

variable {i : I} {k : ℤ} {v : V} (h : Absent i k v)
include h

lemma Absent.Jv : J i *ᵥ v = -(B *ᵥ v) := by
  rw [J,sub_mulVec,smul_mulVec,h.vacant,smul_zero,zero_sub]

lemma Absent.JBv : J i *ᵥ B *ᵥ v = 0 := by
  rw [mulVec_mulVec,JB,neg_mulVec,← mulVec_mulVec,h.Jv,mulVec_neg,
    mulVec_mulVec,B_sq,zero_mulVec,neg_zero,neg_zero]

lemma Absent.KBv : K i *ᵥ B *ᵥ v = B *ᵥ v := by
  rw [K,← mulVec_mulVec,mulVec_mulVec v P B,PB,R,vacuum,sub_mulVec,one_mulVec,
    smul_mulVec,← mulVec_mulVec,h.JBv,mulVec_zero,smul_zero,sub_zero]

lemma Absent.JPv : J i *ᵥ P *ᵥ v = -(B *ᵥ v) := by
  rw [mulVec_mulVec,← PJ,← mulVec_mulVec,h.Jv,mulVec_neg,mulVec_mulVec,PB]

lemma Absent.size_K : sizeSq (K i *ᵥ v) = (6 - (k:ℝ))/6 := by
  have hP : pair v (P *ᵥ v) = 1 - (7:ℝ)⁻¹ * k := by
    rw [← size_proj P_herm P_sq,size_P_aux,h.norm,h.contraction]
  rw [size_proj (K_herm i) (K_sq i),K_expansion,sub_mulVec,smul_mulVec,
    ← mulVec_mulVec,← mulVec_mulVec,h.JPv,pair_sub,hP,pair_scale,pair_adj,H_adj,h.Jv]
  have he : pair (-(B *ᵥ v)) (-(B *ᵥ v)) = (k:ℝ) := by
    change sizeSq (-(B *ᵥ v)) = _
    simpa only [neg_one_smul,neg_sq,one_pow,one_mul,h.contraction] using
      size_scale (B *ᵥ v) (-1)
  rw [he]; ring

lemma Absent.remove_create : remove i *ᵥ create i *ᵥ v = v := by
  have he : remove i * create i = 1 - create i * remove i :=
    eq_sub_of_add_eq (by rw [add_comm]; exact act_both i)
  rw [mulVec_mulVec,he,sub_mulVec,one_mulVec,← mulVec_mulVec,h.vacant,
    mulVec_zero,sub_zero]

omit h in
lemma KB_create (i : I) (v : V) : K i *ᵥ B *ᵥ create i *ᵥ v = K i *ᵥ v := by
  have he : B * create i = 1 - create i * B :=
    eq_sub_of_add_eq (by rw [add_comm]; exact create_B i)
  rw [mulVec_mulVec v,he,sub_mulVec,one_mulVec,mulVec_sub,mulVec_mulVec,
    ← Matrix.mul_assoc,K_create,Matrix.zero_mul,zero_mulVec,sub_zero]

lemma Absent.JP_create : J i *ᵥ P *ᵥ create i *ᵥ v = (6:ℝ) • K i *ᵥ v := by
  rw [mulVec_mulVec _ (J i) P,← KJ,← mulVec_mulVec,J,sub_mulVec,smul_mulVec,
    h.remove_create,mulVec_sub,mulVec_smul,KB_create]
  module

lemma Absent.JB_create : J i *ᵥ B *ᵥ create i *ᵥ v = (-7:ℝ) • B *ᵥ v := by
  rw [mulVec_mulVec _ (J i) B,JB,neg_mulVec,← mulVec_mulVec,J,sub_mulVec,smul_mulVec,
    h.remove_create,mulVec_sub,mulVec_smul,mulVec_mulVec _ B B,B_sq,zero_mulVec,sub_zero,
    neg_smul]

end C24.Wedge
end
