import Frontier.GramSplit

/-! Realize a skew-Hermitian first-order correction by the exact Cayley
transform. The error below is in operator norm. -/
open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator
noncomputable section
namespace C24.Frontier.PurePair
open Allocation
variable {K S : Op Vtx}

lemma norm_half (A : Op Vtx) : ‖(1/2:ℝ) • A‖ = ‖A‖/2 := by
  rw [norm_smul,Real.norm_of_nonneg (by norm_num)]
  ring

lemma unitary_norm (U : Op Vtx) (h : Uᴴ * U = 1) : ‖U‖ = 1 := by
  have hl := l2_opNorm_conjTranspose_mul_self U
  rw [h,norm_one] at hl
  nlinarith [norm_nonneg U]

lemma cayley (hk : Kᴴ = -K) (hn : ‖K‖ < 2) :
    ∃ U : Op Vtx, Uᴴ*U = 1 ∧ U*Uᴴ = 1 ∧
      ‖U - 1‖ ≤ ‖K‖ ∧ ‖U - 1 - K‖ ≤ ‖K‖^2 / 2 := by
  let A := (1/2 : ℝ) • K
  let L := 1-A
  let R := 1+A
  have hA : Aᴴ = -A := by rw [show A = (1/2:ℝ) • K from rfl,conjTranspose_smul,
    star_trivial,hk,smul_neg]
  have hl : Lᴴ = R := by rw [show L=1-A from rfl,conjTranspose_sub,conjTranspose_one,hA,
    sub_neg_eq_add]
  have hr : Rᴴ = L := by rw [← hl,conjTranspose_conjTranspose]
  have he : Rᴴ * R = Lᴴ * L := by
    rw [hl,hr]
    unfold L R
    noncomm_ring
  have hi : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_one_sub_of_norm_lt_one (by rw [show A=(1/2:ℝ) • K from rfl,norm_half]; linarith))
  let U := R * L⁻¹
  have hu : Uᴴ * U = 1 := by
    have hu' : L⁻¹ᴴ * Lᴴ = 1 := by rw [← conjTranspose_mul,mul_nonsing_inv L hi,conjTranspose_one]
    unfold U
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc L⁻¹ᴴ Rᴴ R,he,
      ← Matrix.mul_assoc,hu',Matrix.one_mul,mul_nonsing_inv L hi]
  have h1 : U - 1 = (U+1)*A := by
    have ht : U*L=R := by
      unfold U
      rw [Matrix.mul_assoc,nonsing_inv_mul L hi,Matrix.mul_one]
    unfold L R at ht
    rw [mul_sub,Matrix.mul_one] at ht
    rw [add_mul,Matrix.one_mul]
    linear_combination (norm := abel) ht
  have hb : ‖U-1‖ ≤ ‖K‖ := by
    rw [h1]
    apply (norm_mul_le _ _).trans
    apply (mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)).trans
    rw [unitary_norm _ hu,norm_one,show A=(1/2:ℝ) • K from rfl,norm_half]
    exact le_of_eq (by ring)
  refine ⟨U,hu,mul_eq_one_comm.mp hu,hb,?_⟩
  have h2 : U - 1 - K = (U-1)*A := by
    rw [sub_mul,h1,add_mul,Matrix.one_mul]
    unfold A
    module
  rw [h2]
  apply (norm_mul_le _ _).trans
  apply (mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans
  rw [show A=(1/2:ℝ) • K from rfl,norm_half]
  exact le_of_eq (by ring)

lemma sqrt_norm (hs : S.PosSemidef) : ‖S-1‖ ≤ ‖S*S-1‖ := by
  open scoped MatrixOrder in
    have hh : (S-1)ᴴ = S-1 := (hs.isHermitian.sub isHermitian_one).eq
    have hh' : (S*S-1)ᴴ = S*S-1 := by
      rw [conjTranspose_sub,conjTranspose_mul,hs.isHermitian.eq,conjTranspose_one]
    have hp : (S*S+(S+S)).PosSemidef := (hermSquare hs.isHermitian).add (hs.add hs)
    have hl : (S-1)ᴴ*(S-1) ≤ (S*S-1)ᴴ*(S*S-1) := by
      rw [Matrix.le_iff]
      convert hp.conjTranspose_mul_mul_same (S-1) using 1
      rw [hh,hh']
      noncomm_ring
    have ht := CStarAlgebra.norm_le_norm_of_le_of_nonneg hl
      (posSemidef_conjTranspose_mul_self _).nonneg
    rw [l2_opNorm_conjTranspose_mul_self,l2_opNorm_conjTranspose_mul_self] at ht
    nlinarith only [ht,norm_nonneg (S*S-1)]

lemma sqrt_error (hs : S.PosSemidef) :
    ‖S-1-(1/2:ℝ) • (S*S-1)‖ ≤ ‖S*S-1‖^2/2 := by
  have he : S-1-(1/2:ℝ) • (S*S-1) = -(1/2:ℝ) • ((S-1)*(S-1)) := by
    rw [sub_mul,mul_sub,Matrix.mul_one,Matrix.one_mul]
    module
  rw [he,neg_smul,norm_neg,norm_half]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [sq]
  exact (norm_mul_le _ _).trans (mul_self_le_mul_self (norm_nonneg _) (sqrt_norm hs))

end C24.Frontier.PurePair
end

