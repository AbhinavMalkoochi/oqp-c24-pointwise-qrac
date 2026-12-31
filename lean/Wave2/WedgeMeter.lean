import Wave2.Grades
import Wave2.SevenTable

/-! Projective test on the physical range. Z takes a vector in the common
vacuum to the specified superposition of it and its Hᵢ excitation. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24.Wedge

def S := level fun k => √7 * s k
def Z (i : I) := (S + H i) * K i
def meter (i : I) := Z i * level weight * (Z i)ᴴ

variable (i : I)

lemma sqrt_seven : (√7 : ℝ)^2 = 7 := Real.sq_sqrt (by norm_num)
lemma S_adj : Sᴴ = S := level_adj _
lemma PS : P * S = S * P := P_degree.comm _
lemma KS : K i * S = S * K i := (K_degree i).comm _

lemma level_inv : level weight * (S*S + (42:ℝ) • (1 : Mat)) = 1 := by
  ext x y
  rw [S,level,level,diagonal_mul,diagonal_mul_diagonal]
  by_cases he : x = y
  · subst y
    simp only [Matrix.add_apply,diagonal_apply_eq,Matrix.smul_apply,Matrix.one_apply_eq,
      Complex.real_smul,mul_one,← Complex.ofReal_mul,← Complex.ofReal_add]
    norm_cast
    unfold weight
    have hp : 0 < 6 + s (wt x) ^ 2 := by positivity
    field_simp
    nlinarith only [congrArg (fun t : ℝ => t * s (wt x)^2) sqrt_seven]
  · simp [he]

lemma Z_adj : (Z i)ᴴ = K i * (S + J i) := by
  rw [Z,conjTranspose_mul,K_herm,conjTranspose_add,S_adj,H_adj]

lemma ZK : Z i * K i = Z i := by rw [Z,Matrix.mul_assoc,K_sq]

lemma PZ : P * Z i = Z i := by
  rw [Z,← Matrix.mul_assoc,mul_add,PS,PH,← add_mul,Matrix.mul_assoc,PK]

lemma gram : (Z i)ᴴ * Z i = (S*S + (42:ℝ) • (1 : Mat)) * K i := by
  have h1 : K i * (S * S) * K i = S * S * K i := by
    rw [← Matrix.mul_assoc,KS,Matrix.mul_assoc S (K i),KS,Matrix.mul_assoc,
      Matrix.mul_assoc,K_sq,Matrix.mul_assoc]
  have h2 : K i * (S * H i) * K i = 0 := by
    rw [← Matrix.mul_assoc,KS,Matrix.mul_assoc S (K i) (H i),KH,Matrix.mul_zero,Matrix.zero_mul]
  have h3 : K i * (J i * S) * K i = 0 := by
    rw [Matrix.mul_assoc,Matrix.mul_assoc,← KS,← Matrix.mul_assoc (J i),JK,
      Matrix.zero_mul,Matrix.mul_zero]
  have h4 : K i * (J i * H i) * K i = (42:ℝ) • K i := by
    have he : J i * H i = (42:ℝ) • (1 : Mat) - H i * J i :=
      eq_sub_of_add_eq (by rw [add_comm]; exact HJ i)
    rw [he,mul_sub,Matrix.mul_smul,Matrix.mul_one,← Matrix.mul_assoc (K i) (H i),KH,
      Matrix.zero_mul,sub_zero,Matrix.smul_mul,K_sq]
  rw [Z_adj,Z,← Matrix.mul_assoc,Matrix.mul_assoc (K i),add_mul,mul_add,mul_add,
    mul_add,mul_add,mul_add,add_mul,add_mul,add_mul,h1,h2,h3,h4,add_zero,zero_add,
    add_mul,Matrix.smul_mul,Matrix.one_mul]

lemma meter_herm : (meter i)ᴴ = meter i := by
  rw [meter,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,level_adj,
    Matrix.mul_assoc]

lemma meter_sq : meter i * meter i = meter i := by
  have he : Z i * level weight * ((Z i)ᴴ * Z i) = Z i := by
    rw [gram,Matrix.mul_assoc,← Matrix.mul_assoc (level weight),level_inv,Matrix.one_mul,ZK]
  rw [meter,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ (Z i)ᴴ,he]

lemma Pmeter : P * meter i = meter i := by
  rw [meter,← Matrix.mul_assoc,← Matrix.mul_assoc,PZ]

end C24.Wedge
end
