import Frontier.Asymptotics
import Frontier.SharpFilter
import Frontier.Ratio

/-! Combine the two finite bounds and pass to the limit with λ fixed.
The scalar factor-three comparison then applies to a genuine asymptotic
lower bound for the worst-case bias, without assuming it converges. -/
open Filter
open scoped Topology
noncomputable section
namespace C24
namespace Frontier.Noise

def filtered (n : ℕ) (lam : ℝ) :=
  (1 - 4*√(lam/n) - 2*(lam/n))/(1+2*√(2*lam))

lemma scaled_filter {n : ℕ} (hn : 0 < n) {lam : ℝ} (hl : 0 ≤ lam) (hu : lam/n ≤ 1/2) :
    filtered n lam ≤ 1-2*worstError n (lam/n) := by
  have he : 0 ≤ lam/n := by positivity
  suffices worstError n (lam/n) ≤ (1-filtered n lam)/2 by linarith
  rw [worstError_le_iff hn he]
  intro m ρ hρ
  obtain ⟨Q,hQ,hx⟩ := sharp_pgm_variance_and_quadratic_filter n m (1-lam/n)
    (by linarith) (by linarith) ρ hρ
  have hi : 2*(n:ℝ)*(lam/n) = 2*lam := by field_simp
  refine ⟨Q,hQ,fun x i => ?_⟩
  have h : filtered n lam ≤ 1-2*bitError Q ρ x i := by
    simpa only [sub_sub_cancel,hi,bias,filtered] using hx x i
  linarith only [h]

lemma filter_limit (lam : ℝ) :
    Tendsto (fun n => filtered n lam) atTop (𝓝 (1/(1+2*√(2*lam)))) := by
  have h := scaled_tends_zero lam
  simpa only [filtered,Real.sqrt_zero,mul_zero,sub_zero] using
    (((h.sqrt.const_mul 4).const_sub 1).sub (h.const_mul 2)).div_const (1+2*√(2*lam))

end Frontier.Noise

def asymptoticLowerBias (lam : ℝ) :=
  liminf (fun n : ℕ => 1 - 2*worstError n (lam/n)) atTop

open Frontier.Noise in
theorem quadratic_filter_scaling (lam : ℝ) (hl : 0 ≤ lam) :
    max (1-2*lam) (1/(1+2*√(2*lam))) ≤ asymptoticLowerBias lam := by
  have h : Tendsto (fun n => 1-2*(overhead n * lam)) atTop (𝓝 (1-2*lam)) := by
    simpa only [one_mul] using ((overhead_limit.mul_const lam).const_mul 2).const_sub 1
  have h1 : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  refine (limit_bounds (h.max (filter_limit lam)) h1 ?_ ?_).1
  · filter_upwards [eventually_valid lam] with n he
    have hn : 0 < n := by omega
    exact max_le (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left
      (scaled_upper hn hl he.2) (by norm_num))) (scaled_filter hn hl he.2)
  · filter_upwards [eventually_valid lam] with n he
    have hh := (Frontier.Noise.range (by omega : 0 < n) (by positivity : 0 ≤ lam/n)).1
    exact sub_le_self 1 (by positivity)

theorem ratio_three_asymptotic (lam : ℝ) (hl : 0 < lam) :
    (1+lam)^(-(1/2:ℝ)) ≤ 3 * asymptoticLowerBias lam :=
  (ratio_three_global_sandwich lam hl).trans
    (mul_le_mul_of_nonneg_left (quadratic_filter_scaling lam hl.le) (by norm_num))

end C24
end
