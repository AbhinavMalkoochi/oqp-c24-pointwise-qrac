import Frontier.NineBank

/-! Pythagorean qubit with Gaussian-rational amplitudes. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24.Frontier.Nine

def radius : Fin 3 → ℝ := ![204/361,204/361,217/361]
def vector (x : W 3) (i : Fin 3) := sgn (x i)*radius i
def qubit (x : W 3) := (1/2:ℝ) • bloch pauli (vector x)
def gaussian : Fin 2 → ℂ := ![17/19,(6+6*Complex.I)/19]

lemma gaussian_exact : qubit (fun _ => false) = pureV gaussian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [qubit,bloch,vector,radius,pauli,Fin.sum_univ_succ,gaussian,
      Matrix.one_apply,Complex.real_smul] <;>
    apply Complex.ext <;> norm_num [Complex.div_re,Complex.div_im,Complex.normSq_apply]

lemma qubit_pure (x : W 3) : state (qubit x) := by
  apply bloch_pure pauli_clifford
  simp only [vector,mul_pow,sgn_sq,one_mul]
  norm_num [Fin.sum_univ_succ,radius]

lemma qubit_bias (x : W 3) (i : Fin 3) :
    sgn (x i) * ev (proj pauli i) (qubit x) sgn = radius i := by
  rw [qubit,ev_smul,ev,proj_pay,pauli_clifford.bloch_moment]
  cases h : x i <;> simp [vector,h]

lemma qubit_sharp : Sharp id qubit (3/4) := by
  refine ⟨qubit_pure,fun i => ⟨_,pauli_clifford.proj_pvm i,fun x => ?_⟩⟩
  have h := qubit_bias x i
  rw [binary_score (pauli_clifford.proj_pvm i).1 (qubit_pure x).2] at h
  have hr : 1/2 ≤ radius i := by fin_cases i <;> norm_num [radius]
  rw [id_eq]
  linarith

abbrev Filler := (Fin 2 × Fin 2) × Fin 2
def fill : W 9 → Op Filler := productCode (productCode qubit qubit) qubit

lemma fill_sharp : Sharp id fill (3/4) := (qubit_sharp.append qubit_sharp).append qubit_sharp

end C24.Frontier.Nine
end
