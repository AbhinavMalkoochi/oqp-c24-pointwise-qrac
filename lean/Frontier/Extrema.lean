import Frontier.WorstCase
import Frontier.Five

/-! Least lengths as order-theoretic statements, and the exact error at
the five-bit mixed obstruction. The four-qubit witness already attains
the worst error over arbitrary finite quantum memory. -/
noncomputable section
namespace C24

theorem min_failing_n_isLeast :
    IsLeast {n | ∃ (m : ℕ) (p : ℝ), 1/2 ≤ p ∧ p ≤ 1 ∧ ¬ PointwiseConjectureAt n m p} 3 ∧
    IsLeast {n | ∃ (m : ℕ) (p : ℝ), 1/2 ≤ p ∧ p ≤ 1 ∧ ¬ PurePointwiseConjectureAt n m p} 3 := by
  obtain ⟨h,m,p,hp,hp',hu,hm⟩ := min_failing_n_eq_three
  refine ⟨⟨⟨m,p,hp,hp',hm⟩,?_⟩,⟨⟨m,p,hp,hp',hu⟩,?_⟩⟩
  · rintro n ⟨m,p,hl,hr,hn⟩
    exact le_of_not_gt fun hn' => hn (h n (by omega) m p hl hr)
  · rintro n ⟨m,p,hl,hr,hn⟩
    exact le_of_not_gt fun hn' => hn (h n (by omega) m p hl hr).pure

theorem min_failing_n_at_three_quarters_isLeast :
    IsLeast {n | ∃ m, ¬ PointwiseConjectureAt n m (3/4)} 5 := by
  obtain ⟨h,h'⟩ := min_failing_n_at_three_quarters_eq_five
  refine ⟨⟨4,h'⟩,?_⟩
  rintro n ⟨m,hm⟩
  exact le_of_not_gt fun hn => hm (h n (by omega) m)

theorem worstError_five_exact :
    worstError 5 (1/4) = 1/2-1/(4*√5) ∧
    ∃ ρ, IsQRAC 5 4 (3/4) ρ ∧
      ∀ Q, IsPOVM Q → ∃ x i, worstError 5 (1/4) ≤ bitError Q ρ x i := by
  have ht : 1/2-1/(4*√5:ℝ) = (1-√5/10)/2 := by
    field_simp
    linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  obtain ⟨ρ,hρ,hQ⟩ := mixed_5_4_p34
  have hb (Q) (h : IsPOVM Q) : ∃ x i, (1-√5/10)/2 ≤ bitError Q ρ x i := by
    obtain ⟨x,i,he⟩ := hQ Q h
    rw [bias] at he
    exact ⟨x,i,by linarith only [he]⟩
  have he : worstError 5 (1/4) = (1-√5/10)/2 := by
    apply le_antisymm
    · rw [worstError_le_iff (by decide) (by norm_num)]
      intro m σ hσ
      obtain ⟨Q,hq,hx⟩ := universal_sqrt_bias 5 m (by decide) _ σ hσ
      refine ⟨Q,hq,fun x i => ?_⟩
      have hh := hx x i
      rw [bias,Nat.cast_ofNat,show (2*(1-1/4)-1)/√5 = √(5:ℝ)/10 by
        field_simp; linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]] at hh
      linarith only [hh]
    · exact Frontier.Noise.lower ⟨4,ρ,by norm_num; exact hρ,hb⟩
  rw [ht,he]
  exact ⟨rfl,ρ,hρ,hb⟩

end C24
end
