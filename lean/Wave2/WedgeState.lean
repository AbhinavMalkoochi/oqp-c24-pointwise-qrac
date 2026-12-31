import Wave2.WedgeSlots
import Wave2.WedgeMeter

/-! Physical pure states. We multiply the two branches by √7 together
before their common normalization, so the squared length is exactly Nₖ. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24.Wedge

def raw (k : ℤ) (v : V) := (√7 * c k) • (P *ᵥ v) + d k • (B *ᵥ v)
def ψ (x : D) := √((N (wt x))⁻¹) • raw (wt x) (e x)

variable (i : I) (x : D) {k : ℤ} {v : V}

lemma positive : 0 < N (wt x) := N_pos (weight_bounds x).1 (weight_bounds x).2

lemma size_raw : sizeSq (raw (wt x) (e x)) = N (wt x) := by
  have ha := P_degree.preserve (Grade.basis x)
  have hb := B_degree.map (Grade.basis x)
  rw [raw,ha.size_sum hb (by omega),size_P,size_B,mul_pow,sqrt_seven,N]
  ring

lemma size_ψ : sizeSq (ψ x) = 1 := by
  rw [ψ,size_scale,Real.sq_sqrt (inv_nonneg.mpr (positive x).le),size_raw,
    inv_mul_cancel₀ (positive x).ne']

lemma Pψ : P *ᵥ ψ x = ψ x := by
  rw [ψ,raw,mulVec_smul,mulVec_add,mulVec_smul,mulVec_smul,mulVec_mulVec,
    mulVec_mulVec,P_sq,PB]

lemma expansion (hv : Grade k v) : (Z i)ᴴ *ᵥ raw k v =
    (√7 * c k) • ((√7 * s k) • (K i *ᵥ v) + J i *ᵥ P *ᵥ v) +
    d k • ((√7 * s (k-1)) • (K i *ᵥ B *ᵥ v) + J i *ᵥ B *ᵥ v) := by
  have h1 : S *ᵥ P *ᵥ v = (√7 * s k) • (P *ᵥ v) := (P_degree.preserve hv).level_act _
  have h2 : S *ᵥ B *ᵥ v = (√7 * s (k-1)) • (B *ᵥ v) := (B_degree.map hv).level_act _
  have h3 : K i *ᵥ J i *ᵥ P *ᵥ v = J i *ᵥ P *ᵥ v := by
    rw [mulVec_mulVec _ (K i),KJ,← mulVec_mulVec,mulVec_mulVec _ P,P_sq]
  have h4 : K i *ᵥ J i *ᵥ B *ᵥ v = J i *ᵥ B *ᵥ v := by
    rw [mulVec_mulVec _ (K i),KJ,← mulVec_mulVec,mulVec_mulVec _ P,PB]
  have h5 : K i *ᵥ P *ᵥ v = K i *ᵥ v := by rw [mulVec_mulVec,KP]
  simp only [raw,Z_adj,← mulVec_mulVec,mulVec_add,mulVec_smul,add_mulVec,h1,h2,h3,h4,h5]

lemma absent_amplitude (h : Absent i k v) : (Z i)ᴴ *ᵥ raw k v =
    (7*c k*s k) • (K i *ᵥ v) + (√7*(d k*s (k-1) - c k)) • (B *ᵥ v) := by
  rw [expansion i h.grade,h.JPv,h.KBv,h.JBv]
  have he : √7*c k * (√7*s k) = 7*c k*s k := by
    calc
      _ = (√7:ℝ)^2 * c k * s k := by ring
      _ = _ := by rw [sqrt_seven]
  rw [smul_add,smul_smul,he]
  module

lemma present_amplitude (h : Absent i (k-1) v) : (Z i)ᴴ *ᵥ raw k (create i *ᵥ v) =
    (√7 * (d k * s (k-1) + 6*c k)) • (K i *ᵥ v) + (-7 * d k) • (B *ᵥ v) := by
  have hg : Grade k (create i *ᵥ v) := by
    simpa only [sub_add_cancel] using (create_degree i).map h.grade
  rw [expansion i hg,h.JP_create,h.JB_create,KB_create,mulVec_mulVec _ (K i),K_create,
    zero_mulVec]
  module

lemma meter_eval (v : V) : (meter i * pureV v).trace.re =
    pair ((Z i)ᴴ *ᵥ v) (level weight *ᵥ (Z i)ᴴ *ᵥ v) := by
  rw [pair_trace,meter,← mulVec_mulVec,← mulVec_mulVec,pair_adj]

lemma meter_ψ : (meter i * pureV (ψ x)).trace.re =
    (N (wt x))⁻¹ * (meter i * pureV (raw (wt x) (e x))).trace.re := by
  rw [ψ,pureV_scale,Real.sq_sqrt (inv_nonneg.mpr (positive x).le),
    Matrix.mul_smul,trace_smul,Complex.smul_re,smul_eq_mul]

end C24.Wedge
end
