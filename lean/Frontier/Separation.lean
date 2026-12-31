import Frontier.PureFinite
import Frontier.Memory
import Frontier.MixedSlope

/-! Strict worst-case separation at the same separate-decoding probability.
One choice of the radius works for every number of pure memory qubits. -/
noncomputable section
namespace C24

theorem n2_pure_vs_mixed_strict_separation :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ m : ℕ, 2 ≤ m →
      (∀ ρ, IsPureQRAC 2 m (1-ε) ρ → ∃ Q, IsPOVM Q ∧
        ∀ x i, bitError Q ρ x i ≤ (5/4+1/48)*ε) ∧
      (∃ ρ, IsQRAC 2 2 (1-ε) ρ ∧ ∀ Q, IsPOVM Q →
        ∃ x i, (4/3-1/48)*ε ≤ bitError Q ρ x i) := by
  obtain ⟨d,hd,h⟩ := n2_two_qubit_mixed_slope (4/3-1/48) (by norm_num)
  refine ⟨min d (1/1000000000000),by positivity,fun ε he he' m hm' => ?_⟩
  obtain ⟨hl,hr⟩ := lt_min_iff.mp he'
  obtain ⟨ρ,hρ,_,hm⟩ := h ε he hl
  have hb : 4/5 < 1-2*ε := by linarith
  have hmem := n2_pure_memory_equivalence m hm' _ hb ((5/4+1/48)*ε)
  rw [show (1+(1-2*ε))/2 = 1-ε by ring] at hmem
  refine ⟨hmem.mpr ?_,ρ,hρ,hm⟩
  intro σ hσ
  obtain ⟨Q,hQ,hq⟩ := n2_pure_finite_bound ε he hr.le 2 σ hσ
  exact ⟨Q,hQ.1,hq⟩

/-- An adversarial comparison with a positive ε/24 gap. -/
theorem n2_uniform_strict_gap :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ ρ, IsQRAC 2 2 (1-ε) ρ ∧ ∀ m : ℕ, 2 ≤ m → ∀ σ,
        IsPureQRAC 2 m (1-ε) σ → ∃ Q, IsPOVM Q ∧
          ∀ M, IsPOVM M → ∃ y j, ∀ x i, bitError Q σ x i + ε/24 ≤ bitError M ρ y j := by
  obtain ⟨d,hd,h⟩ := n2_pure_vs_mixed_strict_separation
  refine ⟨d,hd,fun ε he he' => ?_⟩
  obtain ⟨ρ,hρ,hm⟩ := (h ε he he' 2 le_rfl).2
  refine ⟨ρ,hρ,fun m hm' σ hσ => ?_⟩
  obtain ⟨Q,hQ,hq⟩ := (h ε he he' m hm').1 σ hσ
  refine ⟨Q,hQ,fun M hM => ?_⟩
  obtain ⟨y,j,hj⟩ := hm M hM
  exact ⟨y,j,fun x i => by linarith only [hq x i,hj]⟩

end C24
end

