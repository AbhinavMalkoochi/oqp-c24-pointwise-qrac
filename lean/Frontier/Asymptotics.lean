import Frontier.LimitingSlope

/-! Two limiting comparisons. The length-normalized slope lies between
one half and one asymptotically. The direct error bound approaches λ at
noise λ/n without any restriction on how the memory grows with n. -/
open Filter
open scoped Topology
noncomputable section
namespace C24
namespace Frontier.Noise

lemma limit_bounds {f g h : ℕ → ℝ} {a b : ℝ}
    (hf : Tendsto f atTop (𝓝 a)) (hh : Tendsto h atTop (𝓝 b))
    (hl : f ≤ᶠ[atTop] g) (hu : g ≤ᶠ[atTop] h) :
    a ≤ liminf g atTop ∧ liminf g atTop ≤ limsup g atTop ∧ limsup g atTop ≤ b := by
  have hb := hh.isBoundedUnder_le.mono_le hu
  have ha := hf.isBoundedUnder_ge.mono_ge hl
  refine ⟨?_,liminf_le_limsup hb ha,?_⟩
  · exact hf.liminf_eq.symm.trans_le
      (liminf_le_liminf hl hf.isBoundedUnder_ge hb.isCoboundedUnder_ge)
  · exact (limsup_le_limsup hu ha.isCoboundedUnder_le hh.isBoundedUnder_le).trans_eq hh.limsup_eq

def overhead (n : ℕ) := 1 + 2 / √(n:ℝ)

lemma direct_coefficient (n : ℕ) (hn : 0 < n) :
    (n:ℝ)+2*√((n:ℝ)-1) ≤ overhead n * n := by
  have h : 2/√(n:ℝ) * n = 2*√(n:ℝ) := by
    rw [div_mul_eq_mul_div,div_eq_iff (by positivity : √(n:ℝ) ≠ 0),
      mul_assoc,Real.mul_self_sqrt (by positivity)]
  rw [overhead,add_mul,one_mul,h]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (sub_le_self _ zero_le_one)) (by norm_num))

lemma inv_length : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

lemma overhead_limit : Tendsto overhead atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => (√(n:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  unfold overhead
  simpa only [div_eq_mul_inv,mul_zero,add_zero] using
    ((h.const_mul 2).const_add 1)

lemma lower_coeff {n : ℕ} (hn : 2 ≤ n) :
    (1 - (n:ℝ)⁻¹)/2 ≤ fixedSlope n / n := by
  have hp : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hi : (1 - (n:ℝ)⁻¹)/2 * n = ((n:ℝ)-1)/2 := by
    rw [div_mul_eq_mul_div,sub_mul,one_mul,inv_mul_cancel₀ (by linarith)]
  rw [le_div_iff₀ (by linarith),hi]
  apply le_trans _ (fixed_n_slope_sandwich n hn).1
  rw [le_div_iff₀ (by linarith)]
  linarith

lemma scaled_tends_zero (lam : ℝ) :
    Tendsto (fun n : ℕ => lam / n) atTop (𝓝 0) := by
  simpa only [div_eq_mul_inv,mul_zero] using inv_length.const_mul lam

lemma eventually_valid (lam : ℝ) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ lam / n ≤ 1/2 := by
  filter_upwards [eventually_ge_atTop 2,
    (scaled_tends_zero lam).eventually_lt_const (by norm_num : (0:ℝ) < 1/2)] with n h he
  exact ⟨h,he.le⟩

lemma scaled_upper {n : ℕ} (hn : 0 < n) {lam : ℝ} (hl : 0 ≤ lam) (hu : lam/n ≤ 1/2) :
    worstError n (lam/n) ≤ overhead n * lam := by
  have he : 0 ≤ lam/n := by positivity
  have ht := (worstError_direct hn he hu).trans
    (mul_le_mul_of_nonneg_right (direct_coefficient n hn) he)
  rwa [mul_assoc,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)] at ht

end Frontier.Noise

open Frontier.Noise in
theorem fixed_n_slope_asymptotics :
    let s := fun n : ℕ => fixedSlope n / n
    1/2 ≤ liminf s atTop ∧ liminf s atTop ≤ limsup s atTop ∧ limsup s atTop ≤ 1 := by
  have hl : Tendsto (fun n : ℕ => (1 - (n:ℝ)⁻¹)/2) atTop (𝓝 (1/2)) := by
    simpa only [sub_zero] using ((inv_length.const_sub 1).div_const 2)
  apply limit_bounds hl overhead_limit
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact lower_coeff hn
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact (div_le_iff₀ (by positivity)).mpr
      ((fixed_n_slope_sandwich n hn).2.trans (direct_coefficient n (by omega)))

open Frontier.Noise in
theorem direct_bit_error_scaling (lam : ℝ) (hl : 0 ≤ lam) :
    limsup (fun n : ℕ => worstError n (lam/n)) atTop ≤ lam := by
  have hu : Tendsto (fun n => overhead n * lam) atTop (𝓝 lam) := by
    simpa only [one_mul] using overhead_limit.mul_const lam
  have h0 : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  refine (limit_bounds h0 hu ?_ ?_).2.2
  · filter_upwards [eventually_valid lam] with n h
    exact (Frontier.Noise.range (by omega : 0 < n) (by positivity : 0 ≤ lam / n)).1
  · filter_upwards [eventually_valid lam] with n h
    exact scaled_upper (by omega : 0 < n) hl h.2

end C24
end
