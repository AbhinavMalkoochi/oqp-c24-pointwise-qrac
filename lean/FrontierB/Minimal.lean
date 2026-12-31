import FrontierB.Trine
import FrontierB.FiveProjective
import Frontier.ShortCodes

/-! Smallest numbers of encoded bits and of memory qubits in a counterexample,
over all success probabilities and at `p=3/4`. Each pair of minima is attained
by a single code. -/
namespace C24

/-- No counterexample uses fewer than two qubits; `(3,2,4/5)` uses exactly two. -/
theorem min_failing_m_eq_two :
    (∀ (n m : ℕ) (p : ℝ), 1/2 ≤ p → m < 2 → PointwiseConjectureAt n m p) ∧
      ¬ PurePointwiseConjectureAt 3 2 (4/5) ∧ ¬ PointwiseConjectureAt 3 2 (4/5) :=
  ⟨fun n m p hp hm => pointwiseConjectureAt_lt_two_qubits n m hm p hp,
    not_purePointwiseConjectureAt_3_2_p45,not_pointwiseConjectureAt_3_2_p45⟩

/-- The minima `n = 3` and `m = 2` are attained together. -/
theorem min_failing_n_three_m_two :
    (∀ (n m : ℕ) (p : ℝ), 1/2 ≤ p → p ≤ 1 → n < 3 ∨ m < 2 → PointwiseConjectureAt n m p) ∧
      ¬ PurePointwiseConjectureAt 3 2 (4/5) ∧ ¬ PointwiseConjectureAt 3 2 (4/5) := by
  refine ⟨fun n m p hp hp' h => ?_,min_failing_m_eq_two.2⟩
  rcases h with h | h
  · exact min_failing_n_eq_three.1 n (by omega) m p hp hp'
  · exact min_failing_m_eq_two.1 n m p hp h

theorem min_failing_m_isLeast :
    IsLeast {m | ∃ (n : ℕ) (p : ℝ), 1/2 ≤ p ∧ p ≤ 1 ∧ ¬ PointwiseConjectureAt n m p} 2 ∧
    IsLeast {m | ∃ (n : ℕ) (p : ℝ), 1/2 ≤ p ∧ p ≤ 1 ∧ ¬ PurePointwiseConjectureAt n m p} 2 := by
  obtain ⟨h,hu,hm⟩ := min_failing_m_eq_two
  refine ⟨⟨⟨3,4/5,by norm_num,by norm_num,hm⟩,?_⟩,⟨⟨3,4/5,by norm_num,by norm_num,hu⟩,?_⟩⟩
  · rintro m ⟨n,p,hp,_,hn⟩
    exact le_of_not_gt fun hm => hn (h n m p hp hm)
  · rintro m ⟨n,p,hp,_,hn⟩
    exact le_of_not_gt fun hm => hn (h n m p hp hm).pure

/-- At `p=3/4` the least number of bits is five and the least memory is two
qubits, both attained by the pure projective `(5,2)` code. -/
theorem min_failing_nm_at_three_quarters :
    (∀ n m : ℕ, n < 5 ∨ m < 2 → PointwiseConjectureAt n m (3/4)) ∧
      ¬ PurePointwiseConjectureAt 5 2 (3/4) ∧ ¬ PointwiseConjectureAt 5 2 (3/4) := by
  refine ⟨fun n m h => ?_,not_purePointwiseConjectureAt_5_2_p34,not_pointwiseConjectureAt_5_2_p34⟩
  rcases h with h | h
  · exact pointwiseConjectureAt_four_or_less n (by omega) m
  · exact pointwiseConjectureAt_lt_two_qubits n m h _ (by norm_num)

theorem min_failing_nm_at_three_quarters_isLeast :
    IsLeast {n | ∃ m, ¬ PurePointwiseConjectureAt n m (3/4)} 5 ∧
      IsLeast {m | ∃ n, ¬ PurePointwiseConjectureAt n m (3/4)} 2 := by
  obtain ⟨h,hu,_⟩ := min_failing_nm_at_three_quarters
  refine ⟨⟨⟨2,hu⟩,?_⟩,⟨⟨5,hu⟩,?_⟩⟩
  · rintro n ⟨m,hn⟩
    exact le_of_not_gt fun hk => hn (h n m (.inl hk)).pure
  · rintro m ⟨n,hn⟩
    exact le_of_not_gt fun hk => hn (h n m (.inr hk)).pure

end C24
