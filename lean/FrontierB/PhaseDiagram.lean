import FrontierB.EdgeCodes
import FrontierB.Star
import FrontierB.ThreeData
import Frontier.Intervals
import Frontier.Threshold

/-! The mixed pointwise conjecture for three bits in at least four qubits and for
four bits in at least five qubits: it holds exactly up to the universal bias
`1/√n`. The endpoint `p = 1` is excluded, where the target error is zero and the
conjecture holds. -/
namespace C24
open FrontierB FrontierB.Certificate

private lemma pow_le {a m : ℕ} (h : a ≤ m) : 2^a ≤ 2^m := Nat.pow_le_pow_right (by decide) h

/-- The eight tables cover `0.597 ≤ b ≤ 0.82`. -/
theorem FrontierB.Certificate.three_middle {m : ℕ} (hm : 4 ≤ m) {b : ℝ} (h : 0.597 ≤ b)
    (h' : b ≤ 0.82) : ¬ PointwiseConjectureAt 3 m ((1+b)/2) := by
  have h16 : 16 ≤ 2^m := pow_le hm
  have h1 : b < 1 := by linarith
  rcases le_total b 0.61 with a | a
  · exact c60.band (lo := 0.597) (hi := 0.61) (by decide +kernel) (le_trans (by decide) h16)
      (by norm_num) (by norm_num [c60]) (by norm_num [c60]) (by norm_num [c60]) h a h1
  rcases le_total b 0.625 with c | c
  · exact c61.band (lo := 0.61) (hi := 0.625) (by decide +kernel) (le_trans (by decide) h16)
      (by norm_num) (by norm_num [c61]) (by norm_num [c61]) (by norm_num [c61]) a c h1
  rcases le_total b 0.647 with a | a
  · exact c63.band (lo := 0.625) (hi := 0.647) (by decide +kernel) (le_trans (by decide) h16)
      (by norm_num) (by norm_num [c63]) (by norm_num [c63]) (by norm_num [c63]) c a h1
  rcases le_total b 0.667 with c | c
  · exact c65.band (lo := 0.647) (hi := 0.667) (by decide +kernel) (le_trans (by decide) h16)
      (by norm_num) (by norm_num [c65]) (by norm_num [c65]) (by norm_num [c65]) a c h1
  rcases le_total b 0.685 with a | a
  · exact c67.band (lo := 0.667) (hi := 0.685) (by decide +kernel) (le_trans (by decide) h16)
      (by norm_num) (by norm_num [c67]) (by norm_num [c67]) (by norm_num [c67]) c a h1
  rcases le_total b 0.71 with c | c
  · exact c69.band (lo := 0.685) (hi := 0.71) (by decide +kernel) (le_trans (by decide) h16)
      (by norm_num) (by norm_num [c69]) (by norm_num [c69]) (by norm_num [c69]) a c h1
  rcases le_total b 0.755 with a | a
  · exact c71.band (lo := 0.71) (hi := 0.755) (by decide +kernel) (le_trans (by decide) h16)
      (by norm_num) (by norm_num [c71]) (by norm_num [c71]) (by norm_num [c71]) c a h1
  · exact c76.band (lo := 0.755) (hi := 0.82) (by decide +kernel) (le_trans (by decide) h16)
      (by norm_num) (by norm_num [c76]) (by norm_num [c76]) (by norm_num [c76]) a h' h1

theorem not_pointwiseConjectureAt_3_of_threshold {m : ℕ} (hm : 4 ≤ m) {p : ℝ} (hp1 : p < 1)
    (h : 1/√3 < 2*p-1) : ¬ PointwiseConjectureAt 3 m p := by
  have h16 : 16 ≤ 2^m := pow_le hm
  obtain ⟨b,hb⟩ : ∃ b, b = 2*p-1 := ⟨_,rfl⟩
  rw [show p = (1+b)/2 by linarith]
  rw [← hb] at h
  have hb0 : 0 < b := lt_trans (by positivity) h
  have h3 : 1 < 3*b^2 := by
    have := pow_lt_pow_left₀ h (by positivity) two_ne_zero
    rw [div_pow,Real.sq_sqrt (by norm_num)] at this
    linarith only [this]
  rcases le_total b 0.597 with a | a
  · exact EdgeCodes.three (le_trans (by decide) h16) hb0 h3 a
  rcases le_total b 0.82 with c | c
  · exact three_middle hm a c
  · exact Star.refute le_rfl (le_trans (by decide) h16) (by nlinarith only [c]) hb0 (by linarith)

/-- Three bits in at least four qubits: the conjecture holds exactly up to `1/√3`. -/
theorem mixed_n3_phase_diagram : ∀ m ≥ 4, ∀ p : ℝ, 1/2 ≤ p → p < 1 →
    (PointwiseConjectureAt 3 m p ↔ 2*p-1 ≤ 1/√3) := by
  intro m hm p hp hp1
  refine ⟨fun h => ?_,fun h => pointwiseConjectureAt_sqrt 3 m (by decide) p hp (by exact_mod_cast h)⟩
  by_contra! hb
  exact not_pointwiseConjectureAt_3_of_threshold hm hp1 hb h

theorem not_pointwiseConjectureAt_4_of_threshold {m : ℕ} (hm : 5 ≤ m) {p : ℝ} (hp : 3/4 < p)
    (hp1 : p < 1) : ¬ PointwiseConjectureAt 4 m p := by
  have h32 : 32 ≤ 2^m := pow_le hm
  rcases le_total p (4/5) with a | a
  · exact fun h => n4_disproof_interval.1 p hp a (h.of_larger_memory hm)
  obtain ⟨b,hb⟩ : ∃ b, b = 2*p-1 := ⟨_,rfl⟩
  have hb1 : 3/5 ≤ b := by linarith
  rw [show p = (1+b)/2 by linarith]
  rcases le_total b 0.89 with c | c
  · exact EdgeCodes.four (le_trans (by decide) h32) (by linarith) (by nlinarith only [hb1]) c
  · exact Star.refute (by decide) (le_trans (by decide) h32) (by nlinarith only [c]) (by linarith)
      (by linarith)

/-- Four bits in at least five qubits: the conjecture holds exactly up to `1/2`. -/
theorem mixed_n4_phase_diagram : ∀ m ≥ 5, ∀ p : ℝ, 1/2 ≤ p → p < 1 →
    (PointwiseConjectureAt 4 m p ↔ 2*p-1 ≤ 1/2) := by
  intro m hm p hp hp1
  refine ⟨fun h => ?_,fun h => pointwiseConjectureAt_sqrt 4 m (by decide) p hp ?_⟩
  · by_contra! hb
    exact not_pointwiseConjectureAt_4_of_threshold hm (by linarith) hp1 h
  · rw [show √((4:ℕ):ℝ) = 2 by
      rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]; norm_num]
    exact h

/-- Why `p < 1` is required: with perfect separate recovery the target is zero and is met. -/
theorem pointwiseConjectureAt_perfect (n m : ℕ) : PointwiseConjectureAt n m 1 := by
  intro ρ hρ
  obtain ⟨Q,hQ,hx⟩ := universal_hamming_povm n m 1 (by norm_num) ρ hρ
  refine ⟨Q,hQ,fun x i => ?_⟩
  have h0 (j : Fin n) : 0 ≤ bitError Q ρ x j := bitError_nonneg hQ x (hρ.density x).1 j
  have h := (Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)).trans (hx x)
  linarith only [h]

end C24
