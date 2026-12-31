import Wave2.CAR

/-! The physical space is the range of P. The auxiliary projection Kᵢ
imposes vacancy of the orthogonal direction Hᵢ as well. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24.Wedge

def vacuum (r : ℝ) (U V : Mat) : Mat := 1 - r⁻¹ • (U*V)

lemma vacancy {r : ℝ} (hr : r ≠ 0) {U V : Mat} (hu : U * U = 0)
    (huv : U*V + V*U = r • (1 : Mat)) : vacuum r U V * U = 0 := by
  rw [vacuum,sub_mul,Matrix.one_mul,Matrix.smul_mul,Matrix.mul_assoc,
    eq_sub_of_add_eq (show V*U + U*V = r • (1 : Mat) by rw [add_comm,huv]),
    mul_sub,Matrix.mul_smul,Matrix.mul_one,← Matrix.mul_assoc,hu,Matrix.zero_mul,
    sub_zero,inv_smul_smul₀ hr,sub_self]

lemma vacancy_sq {r : ℝ} {U V : Mat} (h : vacuum r U V * U = 0) :
    vacuum r U V * vacuum r U V = vacuum r U V := by
  conv_lhs => rhs; unfold vacuum
  rw [mul_sub,Matrix.mul_one,Matrix.mul_smul,← Matrix.mul_assoc,h,Matrix.zero_mul,smul_zero,
    sub_zero]

def P := vacuum 7 A B
def R (i : I) := vacuum 42 (H i) (J i)
def K (i : I) := R i * P
variable (i : I)

lemma P_herm : Pᴴ = P := by
  rw [P,vacuum,conjTranspose_sub,conjTranspose_one,conjTranspose_smul,star_trivial,
    conjTranspose_mul,A_adj,B_adj]

lemma PA : P * A = 0 := vacancy (by norm_num : (7:ℝ) ≠ 0) A_sq AB
lemma PB : P * B = B := by
  rw [P,vacuum,sub_mul,Matrix.one_mul,Matrix.smul_mul,Matrix.mul_assoc,B_sq,Matrix.mul_zero,
    smul_zero,sub_zero]

lemma P_sq : P * P = P := vacancy_sq PA

lemma P_trace : P.trace = 64 := by
  have he := congrArg Matrix.trace AB
  rw [trace_add,trace_mul_comm B A,trace_smul,trace_one] at he
  rw [P,vacuum,trace_sub,trace_one,trace_smul]
  norm_num [D,W,Complex.real_smul] at he ⊢
  linear_combination -(1/14:ℂ) * he

lemma PH : P * H i = H i * P := by
  rw [P,vacuum,sub_mul,mul_sub,Matrix.one_mul,Matrix.mul_one,Matrix.smul_mul,
    Matrix.mul_smul,← Matrix.mul_assoc (H i),HA,Matrix.neg_mul,Matrix.mul_assoc,
    Matrix.mul_assoc,HB,Matrix.mul_neg,neg_neg]

lemma PJ : P * J i = J i * P := by
  have he := congrArg Matrix.conjTranspose (PH i)
  rw [conjTranspose_mul,conjTranspose_mul,P_herm,H_adj] at he
  exact he.symm

lemma R_herm : (R i)ᴴ = R i := by
  rw [R,vacuum,conjTranspose_sub,conjTranspose_one,conjTranspose_smul,star_trivial,
    conjTranspose_mul,H_adj,J_adj]

lemma RH : R i * H i = 0 := vacancy (by norm_num : (42:ℝ) ≠ 0) (H_sq i) (HJ i)
lemma RJ : R i * J i = J i := by
  rw [R,vacuum,sub_mul,Matrix.one_mul,Matrix.smul_mul,Matrix.mul_assoc,J_sq,Matrix.mul_zero,
    smul_zero,sub_zero]

lemma R_sq : R i * R i = R i := vacancy_sq (RH i)

lemma PR : P * R i = R i * P := by
  rw [R,vacuum,mul_sub,sub_mul,Matrix.mul_one,Matrix.one_mul,Matrix.mul_smul,Matrix.smul_mul,
    ← Matrix.mul_assoc P,PH,Matrix.mul_assoc,Matrix.mul_assoc,PJ]

lemma K_herm : (K i)ᴴ = K i := by rw [K,conjTranspose_mul,P_herm,R_herm,PR]
lemma KP : K i * P = K i := by rw [K,Matrix.mul_assoc,P_sq]
lemma PK : P * K i = K i := by rw [K,← Matrix.mul_assoc,PR,Matrix.mul_assoc,P_sq]
lemma K_sq : K i * K i = K i := by
  rw [K,Matrix.mul_assoc,← Matrix.mul_assoc P,PR,Matrix.mul_assoc (R i) P,P_sq,
    ← Matrix.mul_assoc,R_sq]

lemma KH : K i * H i = 0 := by
  rw [K,Matrix.mul_assoc,PH,← Matrix.mul_assoc,RH,Matrix.zero_mul]

lemma JK : J i * K i = 0 := by
  have he := congrArg Matrix.conjTranspose (KH i)
  rwa [conjTranspose_mul,K_herm,H_adj,conjTranspose_zero] at he

lemma KJ : K i * J i = J i * P := by
  rw [K,Matrix.mul_assoc,PJ,← Matrix.mul_assoc,RJ]

lemma KA : K i * A = 0 := by rw [K,Matrix.mul_assoc,PA,Matrix.mul_zero]

lemma K_create : K i * create i = 0 := by
  have he := KH i
  rw [H,mul_sub,Matrix.mul_smul,KA,sub_zero] at he
  exact (smul_eq_zero.mp he).resolve_left (by norm_num)

lemma K_expansion : K i = P - (42:ℝ)⁻¹ • (H i * (J i * P)) := by
  rw [K,R,vacuum,sub_mul,Matrix.one_mul,Matrix.smul_mul,Matrix.mul_assoc]

end C24.Wedge
end
