import Frontier.Tangent
import Frontier.PairPrior

/-! Pointwise guarantee by a linear minimax argument. The spectral support
line is averaged against the word marginal of the adversary's prior. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24
open Frontier

variable {n : ℕ} {D : Type} [Fintype D] [DecidableEq D] {p u c K : ℝ}
  {A : Fin n → Op D} {R : W n → Op D}

lemma Reflections.filtered (h : Reflections A R (2*p-1))
    (hp : p < 1) (hu : 0 ≤ u) (hc : 1 ≤ 2*c)
    (he : c^2 * (1 + u^2/(1+2*u)*(8*n*(1-p))) = 1) :
    ∃ Q, IsPOVM Q ∧ ∀ x i,
      (2*u/(1+2*u)) * (c^2*(1-4*√(1-p)-2*(1-p))) ≤ score x i Q (R x) := by
  apply minimax_pairs
  intro w hw
  let π := fun x => ∑ i, w x i
  have hπ (x) : 0 ≤ π x := sum_nonneg fun i _ => hw x i
  obtain ⟨M,hM,hE⟩ := h.pgm_energy π hπ
  let S := energy (residual A M)
  let K := 8*(n:ℝ)*(1-p)
  have hs : S.PosSemidef := energy_psd fun i => (h.herm i).sub (hM.marginal_herm i)
  obtain ⟨G,hG⟩ := sharpFilter_exists hs hu hc he
  let Q := corrected A M u G
  let v := 2*u/(1+2*u)
  let d := c^2*(1-4*√(1-p)-2*(1-p))
  let e := c^4*(u^2/(1+2*u))
  let F (x) := (S*R x).trace.re
  have hv : 0 ≤ v := by unfold v; positivity
  have hd : 0 ≤ e := by unfold e; positivity
  have hi (x i) : v*(d-e*(F x-K)) ≤ score x i Q (R x) := by
    let B := sgn (x i) • A i
    have hh : B.IsHermitian := hermScale (h.herm i) _
    have h2 : B*B = 1 := by unfold B; rw [smul_mul_smul_comm,sgn_mul_self,one_smul,h.square]
    have hb : 1-2*(1-p) ≤ (B * R x).trace.re := by
      rw [show B = sgn (x i) • A i from rfl,Matrix.smul_mul,trace_smul,
        Complex.smul_re,smul_eq_mul]
      linarith only [h.bound i x]
    have ht := hG.ev hh h2 (h.density x).1 (h.density x).2 (sub_pos.mpr hp) hu hb
    apply (mul_le_mul_of_nonneg_left ht hv).trans_eq
    change _ = sgn (x i) * (marginal Q i * R x).trace.re
    unfold Q
    rw [corrected_marginal]
    simp only [v,B,Matrix.smul_mul,Matrix.mul_smul,trace_smul,Complex.smul_re,smul_eq_mul]
    ring
  refine ⟨Q,hG.toIsFilter.povm h.herm hM hu,?_⟩
  change (∑ x, π x)*(v*d) ≤ ∑ x, ∑ i, w x i*score x i Q (R x)
  calc
    _ ≤ ∑ x, π x*(v*(d-e*(F x-K))) := by
      have haux : ∑ x, π x*F x ≤ K * ∑ x, π x := hE
      have hsum (x) : π x*(v*(d-e*(F x-K))) =
          π x*(v*d) + (v*e)*(K*π x-π x*F x) := by ring
      simp only [hsum,sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,sum_sub_distrib]
      exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg hv hd) (sub_nonneg.mpr haux))
    _ ≤ _ := by
      apply sum_le_sum
      intro x _
      rw [show π x = ∑ i, w x i from rfl,Finset.sum_mul]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hi x i) (hw x i)

lemma Frontier.parameters {a : ℝ} (ha : 0 < a) :
    ∃ u c : ℝ, 0 ≤ u ∧ 1 ≤ 2*c ∧
      c^2 * (1 + u^2/(1+2*u)*(4*a^2)) = 1 ∧
      (2*u/(1+2*u)) * c^2 = 1 / (1+2*a) := by
  let c := √((1+a)/(1+2*a))
  have h : c^2 = (1+a)/(1+2*a) := Real.sq_sqrt (by positivity)
  refine ⟨1/(2*a),c,by positivity,?_,?_,?_⟩
  · have hl : 1/2 ≤ c^2 := by rw [h,le_div_iff₀ (by positivity)]; linarith
    have h0 : 0 ≤ c := Real.sqrt_nonneg _
    nlinarith
  · rw [h]
    field_simp
    ring
  · rw [h]
    field_simp
    ring

theorem sharp_pgm_variance_and_quadratic_filter (n m : ℕ) (p : ℝ) (hp : 1/2 ≤ p)
    (hp' : p ≤ 1) (ρ : W n → Op (W m)) (hρ : IsQRAC n m p ρ) :
    ∃ Q, IsPOVM Q ∧ ∀ x i,
      (1-4*√(1-p)-2*(1-p))/(1+2*√(2*n*(1-p))) ≤ bias Q ρ x i := by
  by_cases hn : n = 0
  · subst n; exact ⟨fair 0 _,fair_povm,fun _ i => Fin.elim0 i⟩
  rcases hp'.eq_or_lt with h|h
  · subst p
    obtain ⟨M,hM,hx⟩ := universal_upper_bound_povm n m 1 hp le_rfl ρ hρ
    refine ⟨M,hM,fun x i => ?_⟩
    have he := (hx x i).2.1
    norm_num at he
    norm_num [bias]
    linarith
  let a := √(2*(n:ℝ)*(1-p))
  have ha : 0 < a := by
    have : 0 < 1-p := by linarith
    unfold a
    positivity
  obtain ⟨u,c,hu,hc,he,hv⟩ := parameters ha
  have hK : 8*(n:ℝ)*(1-p) = 4*a^2 := by
    rw [show a = √(2*(n:ℝ)*(1-p)) from rfl,Real.sq_sqrt
      (mul_nonneg (by positivity) (sub_nonneg.mpr h.le))]
    ring
  apply from_dilation hρ
  intro E _ _ A R hr
  rw [← hK] at he
  obtain ⟨Q,hQ,hx⟩ := hr.filtered h hu hc he
  refine ⟨Q,hQ,fun x i => le_trans (le_of_eq ?_) (hx x i)⟩
  rw [← mul_assoc,hv]
  unfold a
  ring

end C24
end
