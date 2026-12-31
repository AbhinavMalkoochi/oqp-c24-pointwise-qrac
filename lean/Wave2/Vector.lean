import Wave2.Clifford
import Wave2.Assembly

/-! Vector states without a choice of coordinates on an ambient qubit register. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24

def pureV {D : Type} (v : D → ℂ) : Op D := vecMulVec v (star v)

variable {D E I J : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  [Fintype I] [Fintype J]

omit [Fintype D] [DecidableEq D] in
@[simp] lemma pureV_apply (v : D → ℂ) (i j : D) : pureV v i j = v i * star (v j) := rfl

omit [Fintype D] [DecidableEq D] in
lemma pureV_psd (v : D → ℂ) : (pureV v).PosSemidef := posSemidef_vecMulVec_self_star v

lemma pureV_mul (U : Bank E D) (v : D → ℂ) :
    pureV (U *ᵥ v) = liftR U (pureV v) := by
  let B : Bank D Unit := Matrix.of fun i _ => v i
  exact ket_mul U B ()

omit [DecidableEq D] [Fintype D] in
lemma pureV_scale (v : D → ℂ) (a : ℝ) : pureV (a • v) = a^2 • pureV v := by
  ext i j
  simp only [pureV_apply,Pi.smul_apply,star_smul,star_trivial,smul_mul_smul_comm,
    Matrix.smul_apply,pow_two]

omit [DecidableEq D] in
lemma pureV_state {v : D → ℂ} (ht : (pureV v).trace = 1) : state (pureV v) :=
  ⟨⟨v,rfl⟩,ht⟩

omit [DecidableEq E] in
lemma trace_lift {U : Bank E D} (hu : Uᴴ * U = 1) (R : Op D) :
    (liftR U R).trace = R.trace := by
  rw [liftR,trace_mul_cycle,hu,Matrix.one_mul]

omit [DecidableEq E] [Fintype D] in
lemma trace_col {V : Bank E D} (hv : Vᴴ * V = 1) (a : D) :
    (pureV (V.col a)).trace = 1 := by
  have h := congrArg (fun M => M a a) hv
  simpa [trace,Matrix.mul_apply,mul_comm] using h

omit [DecidableEq D] [Fintype E] in
lemma col_inc (f : D → E) (v : D → ℂ) (i : E) :
    (inc f *ᵥ v) i = ∑ j, if i = f j then v j else 0 := by
  simp [mulVec,dotProduct,inc,ite_mul]

omit [Fintype E] in
lemma tag_apply (j : E) (v : D → ℂ) (i : D) (k : E) :
    (tag j *ᵥ v) (i,k) = if k = j then v i else 0 := by
  by_cases h : k = j <;> simp [tag,col_inc,h]

lemma diag_lift (M : Test I E) (U : Bank E D) (v : D → ℂ) (f : I → ℝ) :
    ev M (pureV (U *ᵥ v)) f = ev (pull U M) (pureV v) f := by
  rw [pureV_mul,ev_pull]; rfl

omit [Fintype I] in
lemma flags_pull (M : E → Test I D) (j : E) :
    pull (tag j) (flags M) = M j := by
  funext y
  rw [pull,tag,inc_pull]
  ext a b
  simp [flags,blockDiagonal_apply]

omit [Fintype I] in
lemma flags_prob (M : E → Test I D) (j : E) (v : D → ℂ) (y : I) :
    (flags M y * pureV (tag j *ᵥ v)).trace = (M j y * pureV v).trace := by
  rw [pureV_mul,pull_prob,flags_pull]

omit [DecidableEq D] [Fintype D] [DecidableEq E] [Fintype E] in
lemma prod_state_block (v : D × E → ℂ) (a : E) :
    (pureV v).submatrix (fun i => (i,a)) (fun i => (i,a)) =
      pureV (fun i => v (i,a)) := rfl

omit [DecidableEq D] in
lemma trace_flags (M : E → Op D) (v : D × E → ℂ) :
    (blockDiagonal M * pureV v).trace =
      ∑ j, (M j * pureV (fun i => v (i,j))).trace := by
  simp only [trace,diag_apply,Matrix.mul_apply,Fintype.sum_prod_type,
    blockDiagonal_apply,pureV_apply,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
  rw [sum_comm]

omit [DecidableEq D] [DecidableEq E] in
lemma trace_components (v : D × E → ℂ) :
    (pureV v).trace = ∑ j, (pureV (fun i => v (i,j))).trace := by
  simp only [trace,diag_apply,Fintype.sum_prod_type,pureV_apply]
  rw [sum_comm]

omit [DecidableEq D] [DecidableEq E] [Fintype D] in
lemma pay_pull (M : Test I E) (U : Bank E D) (f : I → ℝ) :
    pay (pull U M) f = Uᴴ * pay M f * U := by
  simp only [pay,pull,Matrix.mul_sum,Matrix.sum_mul,Matrix.smul_mul,Matrix.mul_smul]

omit [DecidableEq D] in
lemma ev_of_sum (M : Test I D) (f : I → ℝ) (R : J → Op D) :
    ∑ j, ev M (R j) f = ev M (∑ j, R j) f := by
  simp only [ev,Finset.mul_sum,trace_sum,Complex.re_sum]

end C24
end
