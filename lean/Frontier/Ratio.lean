import Wave2.Universal

/-! The global ratio follows by one square, with equality at eight. -/
noncomputable section
namespace C24

theorem ratio_three_global_sandwich (lam : ℝ) (hl : 0 < lam) :
    (1+lam)^(-(1/2:ℝ)) ≤ 3 * max (1-2*lam) (1/(1+2*√(2*lam))) := by
  have hx : 1+2*√(2*lam) ≤ 3*√(1+lam) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    nlinarith only [Real.sq_sqrt (show 0 ≤ 2*lam by positivity),sq_nonneg (√(2*lam)-4)]
  rw [Real.rpow_neg (by positivity),← Real.sqrt_eq_rpow,← one_div]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact hx

theorem ratio_three_equality :
    (1+8:ℝ)^(-(1/2:ℝ)) = 3 * max (1-2*8) (1/(1+2*√(2*8))) := by
  rw [Real.rpow_neg (by norm_num),← Real.sqrt_eq_rpow]
  norm_num

end C24
end
