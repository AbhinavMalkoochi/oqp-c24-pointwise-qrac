import Frontier.Remainder

/-! The numerical error values are infima of the nonnegative uniform
guarantees. A single explicit interval works for every finite memory. -/
noncomputable section
namespace C24

def pureTwoError (m : ℕ) (p : ℝ) :=
  sInf {a : ℝ | 0 ≤ a ∧ PureErrorAt m p a}

def mixedTwoError (m : ℕ) (p : ℝ) :=
  sInf {a : ℝ | 0 ≤ a ∧ ∀ ρ, IsQRAC 2 m p ρ → ∃ Q, IsPOVM Q ∧
    ∀ x i, bitError Q ρ x i ≤ a}

theorem n2_pure_value_equivalence (m : ℕ) (hm : 2 ≤ m) (b : ℝ) (hb : 4/5 < b) :
    pureTwoError m ((1+b)/2) = pureTwoError 2 ((1+b)/2) := by
  unfold pureTwoError
  congr 1
  ext a
  exact and_congr_right fun _ => n2_pure_memory_equivalence m hm b hb a

theorem n2_value_separation (ε : ℝ) (he : 0 < ε) (he' : ε ≤ 1/1000000000000)
    (m : ℕ) (hm : 2 ≤ m) :
    pureTwoError m (1-ε) = pureTwoError 2 (1-ε) ∧
      pureTwoError m (1-ε) ≤ (5/4+1/48)*ε ∧
      (4/3-1/48)*ε ≤ mixedTwoError 2 (1-ε) ∧
      pureTwoError m (1-ε)+ε/24 ≤ mixedTwoError 2 (1-ε) ∧
      pureTwoError m (1-ε) < mixedTwoError 2 (1-ε) := by
  obtain ⟨h,ρ,hρ,_,hQ⟩ := n2_explicit_strict_separation ε he he'
  have hmem := n2_pure_value_equivalence m hm (1-2*ε) (by linarith)
  rw [show (1+(1-2*ε))/2 = 1-ε by ring] at hmem
  have hl : pureTwoError m (1-ε) ≤ (5/4+1/48)*ε := by
    refine csInf_le ⟨0,fun _ ha => ha.1⟩ ⟨by positivity,fun σ hσ => ?_⟩
    obtain ⟨Q,hq,hx⟩ := h m σ hσ
    exact ⟨Q,hq.1,hx⟩
  have hr : (4/3-1/48)*ε ≤ mixedTwoError 2 (1-ε) := by
    have hp : 1/2 ≤ 1-ε := by linarith
    have hp' : 1-ε ≤ 1 := by linarith
    refine le_csInf ⟨2*(1-ε)*(1-(1-ε)),by rw [sub_sub_cancel]; positivity,
      pointwiseConjectureAt_two 2 (1-ε) hp hp'⟩ ?_
    rintro a ⟨_,ha⟩
    obtain ⟨Q,hq,hx⟩ := ha ρ hρ
    obtain ⟨x,i,hi⟩ := hQ Q hq
    exact hi.trans (hx x i)
  exact ⟨hmem,hl,hr,by linarith only [hl,hr],by linarith only [hl,hr,he]⟩

theorem n2_two_qubit_mixed_bounds_explicit (p : ℝ) (hb : 1/√2 < 2*p-1) (hp : p < 1) :
    (∃ ρ, IsQRAC 2 2 p ρ ∧ ∀ Q, IsPOVM Q → ∃ x i, bias Q ρ x i ≤ f_1 (2*p-1)) ∧
    (∃ ρ, IsQRAC 2 2 p ρ ∧ ∀ Q, IsPOVM Q → ∃ x i, bias Q ρ x i ≤ f_2 (2*p-1)) := by
  obtain ⟨⟨ρ,hρ,_,h⟩,σ,hσ,_,g⟩ := n2_two_qubit_mixed_bounds p hb hp
  exact ⟨⟨ρ,hρ,h⟩,σ,hσ,g⟩

end C24
end
