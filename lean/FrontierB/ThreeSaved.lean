import FrontierB.WordPGM
import FrontierB.OneSaving
import Frontier.Rays

/-! The three-saving class. The parity bound `b² ≤ 1-3/n` is attained by pure
codes whenever `3 ∣ n`, so the least value of `n(1-b²)` is exactly three. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24
open Frontier

/-- Pure attainment of the parity bound at every multiple of three. -/
theorem three_saving_attained (n : ℕ) (hn : 0 < n) (h3 : 3 ∣ n) :
    ∃ ρ : W n → Op (W (n-3)), IsPureQRAC n (n-3) ((1+√(1-3/(n:ℝ)))/2) ρ := by
  obtain ⟨l,rfl⟩ := h3
  by_cases hl : l = 1
  · subst l
    refine ⟨fun _ => compBasis _ default,fun _ => (basis_state _).pure,fun i => ?_⟩
    refine ⟨fun _ => (1/2:ℝ) • 1,⟨fun _ => PosSemidef.one.smul (by norm_num),?_⟩,fun x => ?_⟩
    · rw [Fintype.sum_bool]; module
    · rw [Matrix.smul_mul,Matrix.one_mul,trace_smul,(basis_state _).2,Complex.smul_re]
      norm_num
  · have h := three_saving_projective (l := l) (by omega)
    rw [show l+l+l = 3*l by omega] at h
    obtain ⟨ρ,hρ⟩ := h
    exact ⟨ρ,hρ.isPureQRAC⟩

/-- The exact three-saving constant `K₃ = 3`. -/
theorem three_saving_constant :
    IsLeast {q : ℝ | ∃ (n : ℕ) (p : ℝ) (ρ : W n → Op (W (n-3))), 3 ≤ n ∧ 1/2 ≤ p ∧
      IsQRAC n (n-3) p ρ ∧ q = n*(1-(2*p-1)^2)} 3 := by
  constructor
  · obtain ⟨ρ,hρ⟩ := three_saving_attained 3 (by norm_num) (dvd_refl 3)
    refine ⟨3,_,ρ,le_rfl,?_,hρ.isQRAC,?_⟩ <;> norm_num
  · rintro _ ⟨n,p,ρ,hn,hp,hρ,rfl⟩
    have h := conditional_parity_bound_saved (c := 3) (by omega) (by omega) hρ hp
    norm_num at h ⊢
    exact h

end C24
end
