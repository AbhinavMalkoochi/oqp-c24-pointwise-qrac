import Frontier.RankOptimal

/-! Rank-(2,2) projective reduction in the strict b > 4/5 regime.
The isometry has exactly the original four-dimensional message span. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24
namespace Frontier.PurePair
open Allocation
variable {D : Type} [Fintype D] [DecidableEq D]
  {S : Op Vtx} {V : Bank D Vtx} {ε : ℝ}

structure Reduced (S : Op Vtx) (ε : ℝ) : Prop where
  invertible : IsUnit S
  norm : ∀ x, (Sᴴ*S) x x = 1
  projective : ∀ i : Bit, ∃ M : Bin, IsProjectivePOVM M ∧ (∀ b, (M b).rank=2) ∧
    ∀ x, 1-ε ≤ (M (word x i) * ket S x).trace.re

lemma Reduced.input (h : Reduced S ε) : Input S ε := by
  refine ⟨h.norm,fun i => ?_⟩
  obtain ⟨M,hm,_,hx⟩ := h.projective i
  exact ⟨M,hm.1,hx⟩

lemma sharp_rank {M : Bin} {i : Bit} (hn : ∀ x, (Sᴴ*S) x x=1)
    (hg : ∀ x y, x ≠ y → ‖(Sᴴ*S) y x‖ < 3/5)
    (hm : IsProjectivePOVM M) (hs : ∀ x, 9/10 < success S i M x) :
    ∀ b, (M b).rank = 2 := by
  have hsum (b : Bool) : M (!b)+M b=1 := by
    have ht := hm.1.sum_eq_one
    rw [Fintype.sum_bool] at ht
    cases b
    · exact ht
    · exact (add_comm _ _).trans ht
  have hl (b) : 2 ≤ (M b).rank := by
    have hq : (1-M b).PosSemidef := by
      rw [← eq_sub_iff_add_eq.mpr (hsum b)]
      exact hm.1.posSemidef _
    have hu := served hn hg (hm.1.posSemidef b) hq i b (by
      intro x hx
      rw [← ket_expect,← hx]
      exact hs x)
    rw [trace_rank (hm.2 b),Complex.natCast_re] at hu
    have hr : (1:ℝ) < (M b).rank := by linarith only [hu]
    exact_mod_cast (show 1 < (M b).rank by exact_mod_cast hr)
  intro b
  have ht := congrArg Matrix.trace (hsum b)
  rw [trace_add,trace_rank (hm.2 _),trace_rank (hm.2 _),trace_one] at ht
  have he : (M (!b)).rank + (M b).rank = 4 := by
    change (↑(M (!b)).rank + ↑(M b).rank : ℂ) = ↑(4:ℕ) at ht
    exact_mod_cast ht
  have h0 := hl b
  have h1 := hl (!b)
  omega

theorem reduce (h : Input V ε) (he : ε < 1/10) :
    ∃ (T : Bank D Vtx) (S : Op Vtx), Tᴴ*T=1 ∧ T*S=V ∧ Reduced S ε := by
  obtain ⟨T,S,ht,hv,hi⟩ := independent h he
  have hsg : Sᴴ*S = Vᴴ*V := by
    rw [← hv,conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Sᴴ Tᴴ,ht,Matrix.mul_one]
  have hn (x) : (Sᴴ*S) x x = 1 := by rw [hsg,h.norm]
  obtain ⟨g⟩ := h.gram
  have hg (x y) (hxy : x ≠ y) : ‖(Sᴴ*S) y x‖ < 3/5 := by
    rw [hsg]
    exact strict_overlap g he _ _ hxy
  refine ⟨T,S,ht,hv,hi,hn,fun i => ?_⟩
  obtain ⟨M,hm,hx⟩ := h.test i
  have hc (x) : 1-ε ≤ success S i (pull T M) x := by
    change 1-ε ≤ (pull T M (word x i) * ket S x).trace.re
    rw [← pull_prob,liftR,← ket_mul,hv]
    exact hx x
  obtain ⟨N,hN,hh⟩ := projective_as_good hi hn (by linarith : 0 ≤ 1-ε) (hm.pull ht) hc
  exact ⟨N,hN,sharp_rank hn hg hN (i:=i) (fun x => lt_of_lt_of_le (by linarith) (hh x)),hh⟩

end Frontier.PurePair

open Frontier.Allocation Frontier.PurePair in
theorem n2_rank_two_reduction (m : ℕ) (b : ℝ) (hb : 4/5 < b)
    (ρ : W 2 → Op (W m)) (hρ : IsPureQRAC 2 m ((1+b)/2) ρ) :
    ∃ (T : Bank (W m) Vtx) (S : Op Vtx), Tᴴ*T=1 ∧
      (∀ x, ρ (word x) = ket (T*S) x) ∧ Reduced S ((1-b)/2) := by
  rw [show (1+b)/2 = 1-(1-b)/2 by ring] at hρ
  obtain ⟨V,hv,h⟩ := inputs hρ
  obtain ⟨T,S,ht,he,hr⟩ := reduce h (by linarith)
  exact ⟨T,S,ht,by rw [he]; exact hv,hr⟩

end C24
end

