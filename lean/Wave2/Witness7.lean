import Wave2.WedgeProbability
import Wave2.SimplexDual

/-! The compressed seven-bit code and its exact rational obstruction. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24

namespace Simplex
variable {D : Type} [Fintype D] [DecidableEq D]

omit [DecidableEq D] in
lemma penalty_sum (Q : Test (W 7) D) (ρ : W 7 → Op D) (i : I) :
    ∑ y, penalty i y (Q y * ρ (hot i)).trace.re =
      ∑ j, cost i j * bitError Q ρ (hot i) j := by
  unfold penalty bitError
  rw [sum_comm]
  simp only [Finset.mul_sum]

attribute [local irreducible] Finset.sum bitError in
lemma obstruction {f : W 7 → D → ℂ} (hf : ∑ i, f (hot i) = 0)
    (hn : ∀ x, (pureV (f x)).trace = 1) {Q : Test (W 7) D} (hq : IsPOVM Q) :
    ∃ x i, (1/12:ℝ) ≤ bitError Q (fun u => pureV (f u)) x i := by
  by_contra! bad
  let ρ := fun u => pureV (f u)
  have hs (i : I) : ∑ y, penalty i y (Q y * ρ (hot i)).trace.re < 1 := by
    rw [penalty_sum]
    calc
      _ < ∑ j, cost i j * (1/12:ℝ) := sum_lt_sum_of_nonempty univ_nonempty fun j _ =>
        mul_lt_mul_of_pos_left (bad (hot i) j) (cost_pos i j)
      _ = _ := by rw [← Finset.sum_mul,cost_total]; norm_num
  have hd (y : W 7) : ∑ i, (Q y * ρ (hot i)).trace.re ≤
      ∑ i, penalty i y (Q y * ρ (hot i)).trace.re :=
    dual (hq.posSemidef y) (v := fun i => f (hot i)) hf y
  have he : ∑ i, ∑ y, (Q y * ρ (hot i)).trace.re ≤
      ∑ i, ∑ y, penalty i y (Q y * ρ (hot i)).trace.re := by
    rw [sum_comm,sum_comm (f := fun i y => penalty i y (Q y * ρ (hot i)).trace.re)]
    exact sum_le_sum fun y _ => hd y
  have h1 (i : I) : ∑ y, (Q y * ρ (hot i)).trace.re = 1 :=
    sum_trace_mul hq.sum_eq_one (hn (hot i))
  simp_rw [h1] at he
  exact (not_lt_of_ge he) (sum_lt_sum_of_nonempty univ_nonempty fun i _ => hs i)

end Simplex

namespace Wedge

def empty : D := fun _ => false

lemma hot_weight (i : I) : wt (Simplex.hot i) = 1 := by
  simp [wt,Simplex.hot]

lemma hot_creation (i : I) : create i *ᵥ e empty = e (Simplex.hot i) := by
  have hf : flip i empty = Simplex.hot i := by
    funext j
    by_cases h : j = i
    · subst j; simp [empty,Simplex.hot]
    · rw [flip_other _ _ _ h]; simp [empty,Simplex.hot,h]
  rw [create,act_e,ite_eq_left (show empty i = false from rfl),hf]
  simp [parity,empty]

lemma hot_zero : ∑ i, ψ (Simplex.hot i) = 0 := by
  have he : ∑ i, e (Simplex.hot i) = A *ᵥ e empty := by
    rw [A,Matrix.sum_mulVec]
    simp only [hot_creation]
  have hc : c 1 = 1 := by norm_num [c]
  have hd : d 1 = 0 := by norm_num [d,c]
  simp only [ψ,hot_weight,raw,hc,hd,zero_smul,add_zero,← Finset.smul_sum,
    ← Matrix.mulVec_sum,he,mulVec_mulVec,PA,zero_mulVec,smul_zero]

end Wedge

theorem pure_projective_7_6 :
    ∃ ρ : W 7 → Op (W 6), IsProjectivePureQRAC 7 6 (250/261) ρ ∧
      (∀ Q, IsPOVM Q → ∃ x i, (1/12:ℝ) ≤ bitError Q ρ x i) ∧
      2 * (250/261:ℝ) * (1 - 250/261) < 1/12 := by
  obtain ⟨U,_,hu⟩ := project_frame (E := W 6) (P := Wedge.P)
    Wedge.P_herm Wedge.P_sq (by norm_num [Wedge.P_trace,W])
  let f (x : W 7) := Uᴴ *ᵥ Wedge.ψ x
  have hh : Sharp id (fun x => pureV (f x)) (250/261) := Wedge.compressed hu
  have hz : ∑ i, f (Simplex.hot i) = 0 := by
    unfold f
    rw [← Matrix.mulVec_sum,Wedge.hot_zero,mulVec_zero]
  exact ⟨_,hh.toQRAC,fun _ hq => Simplex.obstruction hz (fun x => (hh.norm x).2) hq,
    by norm_num⟩

end C24
end
