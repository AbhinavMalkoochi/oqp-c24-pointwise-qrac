import Wave2.WedgeState

/-! Exact readout probabilities for all input words, including the empty
and full wedges. No numerical matrix products enter these bounds. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24.Wedge

variable (i : I) (x : D)

lemma absent_probability (h : x i = false) :
    (meter i * pureV (raw (wt x) (e x))).trace.re = absentYes (wt x) := by
  have hx := absent i x h
  have hu := (K_degree i).preserve hx.grade
  have hv := B_degree.map hx.grade
  rw [meter_eval,absent_amplitude i hx,hu.weighted hv (by omega),hx.size_K,hx.contraction,
    mul_pow (√7:ℝ),sqrt_seven]
  rfl

lemma present_probability (h : x i = true) :
    (meter i * pureV (raw (wt x) (e x))).trace.re = presentYes (wt x) := by
  obtain ⟨v,hv,he⟩ := present i x h
  have hu := (K_degree i).preserve hv.grade
  have hw := B_degree.map hv.grade
  rw [meter_eval,← he,present_amplitude i hv,hu.weighted hw (by omega),hv.size_K,hv.contraction,
    mul_pow (√7:ℝ),sqrt_seven,presentYes,show wt x - 1 + -1 = wt x - 2 by omega]
  push_cast
  ring

lemma false_success (h : x i = false) :
    (meter i * pureV (ψ x)).trace.re ≤ 11/261 := by
  have step := weight_step i x h
  have hb := weight_bounds (flip i x)
  rw [meter_ψ,absent_probability i x h,inv_mul_le_iff₀ (positive x),mul_comm]
  exact absent_bound (weight_bounds x).1 (by omega)

lemma true_success (h : x i = true) :
    250/261 ≤ (meter i * pureV (ψ x)).trace.re := by
  have step := weight_step i (flip i x) (by simp [h])
  rw [flip_flip] at step
  have hb := weight_bounds (flip i x)
  rw [meter_ψ,present_probability i x h,le_inv_mul_iff₀ (positive x),mul_comm]
  exact present_bound (by omega) (weight_bounds x).2

lemma compressed {E : Type} [Fintype E] [DecidableEq E]
    {U : Bank D E} (hu : U * Uᴴ = P) :
    Sharp id (fun x => pureV (Uᴴ *ᵥ ψ x)) (250/261) := by
  have hn (x : D) : (pureV (Uᴴ *ᵥ ψ x)).trace = 1 := by
    rw [size_trace,sizeSq,pair_adj,conjTranspose_conjTranspose,mulVec_mulVec,hu,Pψ]
    change (sizeSq (ψ x) : ℂ) = 1
    rw [size_ψ,Complex.ofReal_one]
  refine ⟨fun x => pureV_state (hn x),fun i => ?_⟩
  let M : Op E := Uᴴ * meter i * U
  have hh : M.IsHermitian := by
    rw [IsHermitian]
    unfold M
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,meter_herm,
      Matrix.mul_assoc]
  have hs : M*M = M := by
    unfold M
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ,hu,← Matrix.mul_assoc P,Pmeter,
      ← Matrix.mul_assoc (meter i),meter_sq]
  refine ⟨yes M,yes_projective hh hs,fun x => ?_⟩
  have hp : (M * pureV (Uᴴ *ᵥ ψ x)).trace.re = (meter i * pureV (ψ x)).trace.re := by
    rw [pair_trace,pair_trace]
    unfold M
    rw [← mulVec_mulVec,mulVec_mulVec _ U Uᴴ,hu,Pψ,← mulVec_mulVec,
      pair_adj Uᴴ,conjTranspose_conjTranspose,mulVec_mulVec _ U Uᴴ,hu,Pψ]
  rw [id_eq,yes]
  cases he : x i
  · rw [ite_eq_right Bool.false_ne_true,sub_mul,Matrix.one_mul,trace_sub,Complex.sub_re,hn,
      Complex.one_re,hp]
    linarith only [false_success i x he]
  · rw [ite_eq_left rfl,hp]
    exact true_success i x he

end C24.Wedge
end
