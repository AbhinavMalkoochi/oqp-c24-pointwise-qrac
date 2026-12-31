import Frontier.MixedScale

/-! The fixed-length slope exists as a finite real limit. The simplex gives
a lower bound on this limit; the direct bit estimate bounds it above. -/
open Filter
open scoped Topology
noncomputable section
namespace C24

def fixedSlope (n : ℕ) : ℝ :=
  sSup ((fun ε => worstError n ε / ε) '' Set.Ioc 0 (1/2))

namespace Frontier.Noise
variable {n : ℕ} {ε : ℝ}

lemma slopes_nonempty (n : ℕ) :
    ((fun ε => worstError n ε / ε) '' Set.Ioc 0 (1/2)).Nonempty :=
  (Set.nonempty_Ioc.mpr (by norm_num : (0:ℝ) < 1/2)).image _

lemma quotient_bound (hn : 0 < n) :
    ((n:ℝ)+2*√((n:ℝ)-1)) ∈ upperBounds
      ((fun ε => worstError n ε / ε) '' Set.Ioc 0 (1/2)) := by
  rintro _ ⟨δ,⟨hd,hd'⟩,rfl⟩
  exact (div_le_iff₀ hd).mpr (worstError_direct hn hd.le hd')

lemma le_slope (hn : 0 < n) (he : 0 < ε) (he' : ε ≤ 1/2) :
    worstError n ε / ε ≤ fixedSlope n :=
  le_csSup ⟨_,quotient_bound hn⟩ ⟨ε,⟨he,he'⟩,rfl⟩

lemma simplex_lower (hn : 2 ≤ n) :
    (((n:ℝ)-1)^2+1)/(2*((n:ℝ)-1)) ≤ fixedSlope n := by
  let δ := 1/(((n:ℝ)-1)^2+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hu : δ ≤ 1/2 := by
    unfold δ
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  obtain ⟨ρ,hρ,_,hq⟩ := fixed_n_slope_lower_bound n hn δ hδ le_rfl
  exact le_trans ((le_div_iff₀ hδ).mpr (lower ⟨n+1,ρ,hρ,hq⟩))
    (le_slope (by omega) hδ hu)

end Frontier.Noise

open Frontier.Noise in
theorem fixed_n_slope_limit (n : ℕ) (hn : 0 < n) :
    Tendsto (fun ε : ℝ => worstError n ε / ε) (𝓝[>] 0) (𝓝 (fixedSlope n)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨_,⟨δ,hδ,rfl⟩,h⟩ := exists_lt_of_lt_csSup (slopes_nonempty n) ha
    filter_upwards [Ioc_mem_nhdsGT hδ.1] with ε he
    exact h.trans_le (worstError_ratio_antitone hn he.1 he.2)
  · intro a ha
    filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2)] with ε he
    exact (le_slope hn he.1 he.2).trans_lt ha

open Frontier.Noise in
theorem fixed_n_slope_sandwich (n : ℕ) (hn : 2 ≤ n) :
    (((n:ℝ)-1)^2+1)/(2*((n:ℝ)-1)) ≤ fixedSlope n ∧
      fixedSlope n ≤ (n:ℝ)+2*√((n:ℝ)-1) :=
  ⟨simplex_lower hn,csSup_le (slopes_nonempty n) (quotient_bound (by omega))⟩

/-- The rational cones also give exact lower slopes at three and four bits. -/
theorem fixed_small_slopes :
    (307/2000)/(1-49/53) ≤ fixedSlope 3 ∧ (213/2000)/(1-81/85) ≤ fixedSlope 4 := by
  constructor
  · obtain ⟨ρ,hρ,hQ,_,_⟩ := pure_projective_3_3
    have h : errorObstruction 3 (1-49/53) (307/2000) :=
      ⟨3,ρ,by rw [sub_sub_cancel]; exact hρ.isQRAC,hQ⟩
    exact (div_le_div_of_nonneg_right (Frontier.Noise.lower h) (by norm_num)).trans
      (Frontier.Noise.le_slope (by decide) (by norm_num) (by norm_num))
  · obtain ⟨ρ,hρ,hQ,_,_⟩ := pure_projective_4_4
    have h : errorObstruction 4 (1-81/85) (213/2000) :=
      ⟨4,ρ,by rw [sub_sub_cancel]; exact hρ.isQRAC,hQ⟩
    exact (div_le_div_of_nonneg_right (Frontier.Noise.lower h) (by norm_num)).trans
      (Frontier.Noise.le_slope (by decide) (by norm_num) (by norm_num))

end C24
end
