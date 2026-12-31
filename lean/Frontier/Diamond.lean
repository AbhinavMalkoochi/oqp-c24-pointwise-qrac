import Frontier.PauliPlane

/-! Two support inequalities for the four-outcome qubit measurement.
No symmetry assumption on the individual effects is needed. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24.Frontier.Two
abbrev Out := Test (W 2) Qubit
abbrev States := Bool → Op Qubit
abbrev Space := Qubit ⊕ Qubit

def u {D : Type} [Fintype D] (M : Test (W 2) D) (A : Op D) (i : Fin 2) :=
  ev M A (fun y => sgn (y i))
def diag (M : Out) (J : States) (k : ℝ) :=
  (u M (J false-J true) 0 + u M (J false-J true) 1 +
    k*(u M (J false+J true) 0 - u M (J false+J true) 1))/2
def anti (M : Out) := (u M (pauli 0) 0 - u M (pauli 0) 1)/2
def tilt (s c : ℝ) (b : Bool) := plane s (sgn b * c)

lemma diag_alt (M : Out) (J : States) (k : ℝ) :
    diag M J k =
      (1+k)/2 * (u M (J false) 0 - u M (J true) 1) +
      (1-k)/2 * (u M (J false) 1 - u M (J true) 0) := by
  simp only [diag,u,ev,mul_add,mul_sub,trace_add,trace_sub,Complex.add_re,Complex.sub_re]
  ring

lemma anti_alt (M : Out) :
    anti M = ((u M (proj pauli 0 false) 0 - u M (proj pauli 0 false) 1)
      + (u M (proj pauli 0 true) 1 - u M (proj pauli 0 true) 0))/2 := by
  simp only [anti,u,← ev_proj pauli 0]
  ring

lemma trace_bound {P : Op Qubit} (hp : P.PosSemidef) (i : Fin 3) :
    -(P.trace.re) ≤ (P*pauli i).trace.re ∧ (P*pauli i).trace.re ≤ P.trace.re := by
  have h (s) := trace_mul_nonneg hp ((pauli_clifford.proj_pvm i).1.posSemidef s)
  have h₀ := h false
  have h₁ := h true
  simp only [proj,sgn_true,sgn_false,Matrix.mul_smul,mul_add,Matrix.mul_one,trace_smul,
    trace_add,Complex.smul_re,Complex.add_re,smul_eq_mul] at h₀ h₁
  constructor <;> linarith only [h₀,h₁]

lemma mass {M : Out} (hm : IsPOVM M) : ∑ y, (M y).trace.re = 2 := by
  rw [← Complex.re_sum,← trace_sum,hm.sum_eq_one,trace_one]
  norm_num

lemma diag_z (M : Out) :
    diag M (proj pauli 2) 0 = (u M (pauli 2) 0 + u M (pauli 2) 1)/2 := by
  have he : proj pauli 2 false - proj pauli 2 true = pauli 2 := by
    simp only [proj,sgn_false,sgn_true]
    module
  rw [diag,he,zero_mul,add_zero]

/-- Busch's diamond in the two axial directions. -/
lemma diamond {M : Out} (hm : IsPOVM M) : diag M (proj pauli 2) 0 + anti M ≤ 2 := by
  rw [diag_z,anti]
  conv_rhs => rw [← mass hm]
  simp only [u,ev_sum,← sum_add_distrib,← sum_sub_distrib,sum_div]
  refine sum_le_sum fun y _ => ?_
  obtain ⟨hx,hx'⟩ := trace_bound (hm.posSemidef y) 0
  obtain ⟨hz,hz'⟩ := trace_bound (hm.posSemidef y) 2
  cases y 0 <;> cases y 1 <;> simp only [sgn_false,sgn_true] <;>
    linarith only [hx,hx',hz,hz']

lemma tilt_diff (s c : ℝ) : tilt s c false - tilt s c true = c • pauli 2 := by
  simp only [tilt,plane_eq,sgn_false,sgn_true]
  module

lemma tilt_sum (s c : ℝ) : tilt s c false + tilt s c true = 1 + s • pauli 0 := by
  simp only [tilt,plane_eq,sgn_false,sgn_true]
  module

lemma tilt_dual {M : Out} (hm : IsPOVM M) {c s k : ℝ} (hc : 0 ≤ c)
    (hs : 0 ≤ s) (hk : 0 ≤ k) (he : k*(1+s)=c) :
    diag M (tilt s c) k ≤ 2*c := by
  rw [diag,tilt_diff,tilt_sum]
  conv_rhs => rw [← mass hm,Finset.sum_mul]
  simp only [u,ev_sum,← sum_add_distrib,← sum_sub_distrib,Finset.mul_sum,sum_div,
    Matrix.mul_smul,mul_add,Matrix.mul_one,trace_smul,trace_add,Complex.smul_re,Complex.add_re,
    smul_eq_mul]
  refine sum_le_sum fun y _ => ?_
  obtain ⟨hx,hx'⟩ := trace_bound (hm.posSemidef y) 0
  obtain ⟨hz,hz'⟩ := trace_bound (hm.posSemidef y) 2
  have h0 : 0 ≤ (M y).trace.re := (Complex.le_def.mp (hm.posSemidef y).trace_nonneg).1
  have h1 := congrArg (fun t : ℝ => t*(M y).trace.re) he
  cases y 0 <;> cases y 1 <;> simp only [sgn_false,sgn_true] <;>
    linarith only [mul_le_mul_of_nonneg_left hx (mul_nonneg hk hs),
      mul_le_mul_of_nonneg_left hx' (mul_nonneg hk hs),
      mul_le_mul_of_nonneg_left hz hc,mul_le_mul_of_nonneg_left hz' hc,h1,mul_nonneg hk h0]

lemma z_dual {M : Out} (hm : IsPOVM M) : diag M (proj pauli 2) 0 ≤ 2 := by
  rw [diag_z]
  conv_rhs => rw [← mass hm]
  simp only [u,ev_sum,← sum_add_distrib,sum_div]
  refine sum_le_sum fun y _ => ?_
  obtain ⟨hz,hz'⟩ := trace_bound (hm.posSemidef y) 2
  cases y 0 <;> cases y 1 <;> simp only [sgn_false,sgn_true] <;> linarith only [hz,hz']

end C24.Frontier.Two
end

