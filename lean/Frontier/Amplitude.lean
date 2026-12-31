import Frontier.Cayley

/-! The corrected square root realizes the allocated amplitudes up to a
uniform quadratic error. The bounds hold on all entries at once. -/
open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator
noncomputable section
namespace C24.Frontier.PurePair
open Allocation

lemma correct {S B : Op Vtx} (hs : S.PosSemidef) (he : B+Bᴴ = S*S-1)
    {t : ℝ} (hb : ‖B‖ ≤ 8*t) (ht : t ≤ 1/32) :
    ∃ U : Op Vtx, Uᴴ*U = 1 ∧ U*Uᴴ = 1 ∧ IsUnit S ∧
      ‖U*S - (1+B)‖ ≤ 288*t^2 := by
  let K := (1/2:ℝ) • (B-Bᴴ)
  have hk : Kᴴ = -K := by
    unfold K
    rw [conjTranspose_smul,star_trivial,conjTranspose_sub,conjTranspose_conjTranspose,
      ← neg_sub B Bᴴ,smul_neg]
  have hk' : ‖K‖ ≤ 8*t := by
    unfold K
    rw [norm_half]
    have hn := norm_sub_le B Bᴴ
    rw [l2_opNorm_conjTranspose] at hn
    linarith only [hn,hb]
  have hG : ‖S*S-1‖ ≤ 16*t := by
    rw [← he]
    have hn := norm_add_le B Bᴴ
    rw [l2_opNorm_conjTranspose] at hn
    linarith only [hn,hb]
  have hs' := (sqrt_norm hs).trans hG
  have hi : IsUnit S := by
    have hh : ‖1-S‖ < 1 := by rw [norm_sub_rev]; linarith only [hs',ht]
    simpa only [sub_sub_cancel] using isUnit_one_sub_of_norm_lt_one hh
  obtain ⟨U,hu,hv,hd,hr⟩ := cayley hk (by linarith only [hk',ht])
  refine ⟨U,hu,hv,hi,?_⟩
  have h0 : U*S - (1+B) =
      (U-1)*(S-1) + (U-1-K) + (S-1-(1/2:ℝ) • (S*S-1)) := by
    rw [← he,sub_mul,mul_sub,Matrix.mul_one,Matrix.one_mul]
    unfold K
    module
  rw [h0]
  have h1 : ‖(U-1)*(S-1)‖ ≤ 8*t * (16*t) :=
    (norm_mul_le _ _).trans (mul_le_mul (hd.trans hk') hs' (norm_nonneg _)
      ((norm_nonneg _).trans hk'))
  have h2 : ‖U-1-K‖ ≤ (8*t)^2/2 :=
    hr.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hk' 2) (by norm_num))
  have h3 : ‖S-1-(1/2:ℝ) • (S*S-1)‖ ≤ (16*t)^2/2 :=
    (sqrt_error hs).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hG 2) (by norm_num))
  exact (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add h1 h2)) h3).trans_eq (by ring))

variable {D : Type} [Fintype D] {V : Bank D Vtx} {S : Op Vtx}

lemma normalized_frame {I : Type} [Fintype I] [DecidableEq I]
    {V : Bank D I} {S : Op I} (hs : S.IsHermitian) (he : S*S = Vᴴ*V) (hi : IsUnit S) :
    ∃ T : Bank D I, Tᴴ*T = 1 ∧ T*S = V := by
  have hi' := (isUnit_iff_isUnit_det _).mp hi
  refine ⟨V*S⁻¹,?_,by rw [Matrix.mul_assoc,nonsing_inv_mul S hi',Matrix.mul_one]⟩
  rw [conjTranspose_mul,conjTranspose_nonsing_inv,hs.eq,← Matrix.mul_assoc,
    Matrix.mul_assoc S⁻¹ Vᴴ V,← he,← Matrix.mul_assoc,nonsing_inv_mul S hi',Matrix.one_mul,
    mul_nonsing_inv S hi']

lemma amplitude (V : Bank D Vtx) {B : Op Vtx} (he : B+Bᴴ = Vᴴ*V-1)
    {t : ℝ} (hb : ‖B‖ ≤ 8*t) (ht : t ≤ 1/32) :
    ∃ (T : Bank D Vtx) (L : Op Vtx), Tᴴ*T = 1 ∧ T*L = V ∧
      ‖L - (1+B)‖ ≤ 288*t^2 := by
  obtain ⟨S,hs,he'⟩ := square_root (posSemidef_conjTranspose_mul_self V)
  obtain ⟨U,hu,hv,hi,h⟩ := correct hs (he.trans (by rw [he'])) hb ht
  obtain ⟨T,hT,htv⟩ := normalized_frame hs.isHermitian he' hi
  refine ⟨T*Uᴴ,U*S,?_,?_,h⟩
  · rw [conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,
      Matrix.mul_assoc U Tᴴ T,hT,Matrix.mul_one,hv]
  · rw [← Matrix.mul_assoc,Matrix.mul_assoc T,hu,Matrix.mul_one,htv]

end C24.Frontier.PurePair
end

