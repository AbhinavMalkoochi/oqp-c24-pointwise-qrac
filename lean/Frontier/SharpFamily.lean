import Frontier.BinaryVariance
import Frontier.PauliPlane

/-! A two-dimensional family for the binary variance bound. Both signed
observables are reflections with the same Z and opposite X components.
The positive square root of the state sum has diagonal entries u and v. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24.Frontier.SharpFamily

def diag (u v : ℝ) : Op Qubit := diagonal ![(u:ℂ),(v:ℂ)]
def axis (x z : ℝ) : Op Qubit := x • pauli 0 + z • pauli 2
variable {x z u v : ℝ}

lemma diag_pos (hu : 0 ≤ u) (hv : 0 ≤ v) : (diag u v).PosSemidef := by
  apply posSemidef_diagonal_iff.mpr
  intro i
  fin_cases i <;> simp [hu,hv]

lemma diag_trace (hn : u^2+v^2=1) : (diag u v * diag u v).trace=1 := by
  simp only [diag,diagonal_mul_diagonal,trace_fin_two,diagonal_apply_eq]
  simpa [pow_two] using congrArg Complex.ofReal hn

lemma diag_inv (hu : 0 < u) (hv : 0 < v) :
    diag u v * diag u⁻¹ v⁻¹=1 ∧ diag u⁻¹ v⁻¹ * diag u v=1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [diag,hu.ne',hv.ne']

lemma axis_facts (hx : x^2+z^2=1) :
    (axis x z).IsHermitian ∧ (1+axis x z).PosSemidef ∧ (1-axis x z).PosSemidef ∧
      axis x z * axis x z = 1 := by
  have hm := spin_projective hx
  have he : axis x z = pay (spin x z) sgn := (spin_pay _ _).symm
  have hs := hm.1.sum_eq_one
  rw [Fintype.sum_bool] at hs
  have ha : axis x z = spin x z false - spin x z true := by
    rw [he,pay,Fintype.sum_bool,sgn_true,sgn_false]
    module
  refine ⟨(hermScale (pauli_clifford.isHermitian 0) x).add
    (hermScale (pauli_clifford.isHermitian 2) z),?_,?_,?_⟩
  · rw [← hs,ha]
    convert (hm.1.posSemidef false).add (hm.1.posSemidef false) using 1
    abel
  · rw [← hs,ha]
    convert (hm.1.posSemidef true).add (hm.1.posSemidef true) using 1
    abel
  · rw [axis,add_mul,mul_add,mul_add,smul_mul_smul_comm,smul_mul_smul_comm,
      smul_mul_smul_comm,smul_mul_smul_comm,pauli_mul_self,pauli_mul_self,
      pauli_mul_comm (show (2:Fin 3) ≠ 0 by decide)]
    rw [pow_two,pow_two] at hx
    linear_combination (norm := module) hx • (1:Op Qubit)

lemma moment (hn : u^2+v^2=1) (hx : x^2+z^2=1) :
    (1 - (axis x z * (diag u v * axis (-x) z * diag u v)).trace.re)/2 =
      x^2 * (1+2*u*v)/2 := by
  simp only [trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
  simp [axis,diag,pauli,Complex.real_smul]
  linarith only [hx,congrArg (fun y : ℝ => z^2*y) hn]

lemma energy (hn : u^2+v^2=1) (x z : ℝ) :
    ((diag u v * diag u v)*(axis x z - axis (-x) z)^2).trace.re = 4*x^2 := by
  have he : axis x z - axis (-x) z = (2*x) • pauli 0 := by unfold axis; module
  rw [he,pow_two,smul_mul_smul_comm,pauli_mul_self,Matrix.mul_smul,Matrix.mul_one,
    trace_smul,diag_trace hn,Complex.smul_re,Complex.one_re,smul_eq_mul]
  ring

lemma family (hu : 0 < u) (hv : 0 < v) (hn : u^2+v^2=1) (hx : x^2+z^2=1) :
    ∃ P Q H C A : Op Qubit, P.PosSemidef ∧ Q.PosSemidef ∧ (P+Q).trace=1 ∧
      H.PosSemidef ∧ H*H=P+Q ∧ MoorePenrose H C ∧ H*C=1 ∧ A.IsHermitian ∧
      (1+A).PosSemidef ∧ (1-A).PosSemidef ∧ A*A=1 ∧
      (1 - (A*(P-Q)).trace.re)/2 = x^2*(1+2*u*v)/2 ∧
      ((P+Q)*(A-C*(P-Q)*C)^2).trace.re = 4*x^2 := by
  let H := diag u v
  let C := diag u⁻¹ v⁻¹
  let B := axis (-x) z
  let P := (1/2:ℝ) • (H*(1+B)*H)
  let Q := (1/2:ℝ) • (H*(1-B)*H)
  have hh := diag_pos hu.le hv.le
  have hc := diag_pos (inv_nonneg.mpr hu.le) (inv_nonneg.mpr hv.le)
  obtain ⟨hl,hr⟩ := diag_inv hu hv
  have hpos {X : Op Qubit} (h : X.PosSemidef) : ((1/2:ℝ) • (H*X*H)).PosSemidef := by
    have ha := h.mul_mul_conjTranspose_same H
    rw [show Hᴴ=H from hh.isHermitian.eq] at ha
    exact ha.smul (by norm_num)
  obtain ⟨_,hb,hb',_⟩ := axis_facts (show (-x)^2+z^2=1 by simpa using hx)
  obtain ⟨ha,ha',ha'',ha2⟩ := axis_facts hx
  have hs : P+Q=H*H := by
    unfold P Q
    rw [Matrix.mul_add,Matrix.mul_sub,Matrix.mul_one,Matrix.add_mul,Matrix.sub_mul]
    module
  have hd : P-Q=H*B*H := by
    unfold P Q
    rw [Matrix.mul_add,Matrix.mul_sub,Matrix.mul_one,Matrix.add_mul,Matrix.sub_mul]
    module
  have hm : MoorePenrose H C := ⟨hc.isHermitian,hl.trans hr.symm,
    by rw [show H*C=1 from hl,Matrix.one_mul],by rw [show C*H=1 from hr,Matrix.one_mul]⟩
  refine ⟨P,Q,H,C,axis x z,hpos hb,hpos hb',by rw [hs]; exact diag_trace hn,hh,hs.symm,hm,
    hl,ha,ha',ha'',ha2,by rw [hd]; exact moment hn hx,?_⟩
  rw [hs,hd,← Matrix.mul_assoc C,← Matrix.mul_assoc C,show C*H=1 from hr,Matrix.one_mul,
    Matrix.mul_assoc B,show H*C=1 from hl,Matrix.mul_one]
  exact energy hn x z

end C24.Frontier.SharpFamily
end
