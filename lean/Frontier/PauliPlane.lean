import Frontier.CliffordBits

/-! Pauli states and exact two-direction spin tests on a qubit. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24.Frontier
abbrev Qubit := Fin 2

def ball (v : Fin 3 → ℝ) : Op Qubit := (1/2 : ℝ) • bloch pauli v

lemma ball_den {v : Fin 3 → ℝ} (h : ∑ j, v j ^ 2 ≤ 1) : density (ball v) := by
  refine ⟨(bloch_posSemidef pauli_clifford h).smul (by norm_num),?_⟩
  rw [ball,trace_smul,trace_bloch pauli_clifford,Complex.real_smul]
  norm_num

lemma ball_ev (v : Fin 3 → ℝ) (i : Fin 3) :
    ev (proj pauli i) (ball v) sgn = v i := by
  rw [ball,ev_smul,ev,proj_pay,pauli_clifford.bloch_moment,Fintype.card_fin]
  push_cast
  ring

def plane (x z : ℝ) : Op Qubit := ball ![x,0,z]

lemma plane_eq (x z : ℝ) : plane x z =
    (1/2 : ℝ) • (1 + x • pauli 0 + z • pauli 2) := by
  simp [plane,ball,bloch,Fin.sum_univ_succ,add_assoc]

lemma plane_den {x z : ℝ} (h : x^2 + z^2 ≤ 1) : density (plane x z) :=
  ball_den (by simpa [Fin.sum_univ_succ] using h)

def spin (x z : ℝ) (s : Bool) : Op Qubit := plane (sgn s * x) (sgn s * z)

lemma spin_pay (x z : ℝ) : pay (spin x z) sgn = x • pauli 0 + z • pauli 2 := by
  simp only [pay,Fintype.sum_bool,spin,plane_eq,sgn_true,sgn_false]
  module

lemma spin_projective {x z : ℝ} (h : x^2 + z^2 = 1) :
    IsProjectivePOVM (spin x z) := by
  have hsq (s : Bool) : (sgn s*x)^2 + (sgn s*z)^2 = 1 := by
    simpa only [mul_pow,sgn_sq,one_mul] using h
  refine ⟨⟨fun s => (plane_den (hsq s).le).1,?_⟩,fun s => ?_⟩
  · simp only [Fintype.sum_bool,spin,plane_eq,sgn_true,sgn_false]
    module
  · let v : Fin 3 → ℝ := ![sgn s*x,0,sgn s*z]
    have hv : ∑ j, v j ^ 2 = 1 := by simpa [v,Fin.sum_univ_succ] using hsq s
    change ((1/2:ℝ) • bloch pauli v) * ((1/2:ℝ) • bloch pauli v) =
      (1/2:ℝ) • bloch pauli v
    rw [bloch,Matrix.smul_mul,Matrix.mul_smul,add_mul,Matrix.one_mul,mul_add,Matrix.mul_one,
      pauli_clifford.sq,hv,one_smul]
    module

lemma spin_ev (x z : ℝ) (R : Op Qubit) : ev (spin x z) R sgn =
    x * ev (proj pauli 0) R sgn + z * ev (proj pauli 2) R sgn := by
  simp only [ev,spin_pay,proj_pay,add_mul,Matrix.smul_mul,trace_add,trace_smul,Complex.add_re,
    Complex.smul_re,smul_eq_mul]

lemma spin_plane (x z a c : ℝ) :
    ev (spin x z) (plane a c) sgn = x*a + z*c := by
  rw [spin_ev,plane,ball_ev,ball_ev]
  rfl

lemma spin_x (x z : ℝ) (s : Bool) : ev (spin x z) (proj pauli 0 s) sgn = x * sgn s := by
  rw [spin_ev,pauli_ev,pauli_ev]
  norm_num

lemma spin_z (x z : ℝ) (s : Bool) : ev (spin x z) (proj pauli 2 s) sgn = z * sgn s := by
  rw [spin_ev,pauli_ev,pauli_ev]
  norm_num

end C24.Frontier
end

