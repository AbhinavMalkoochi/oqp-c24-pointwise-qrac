import Frontier.Capacity

/-! Number the four words 00, 01, 10, 11. At each vertex the wrong outputs for
one bit consist of a neighbor and the opposite vertex. -/
open Matrix Finset
noncomputable section
namespace C24.Frontier.Allocation
abbrev Vtx := Fin 4
abbrev Bit := Fin 2
def word : Vtx → W 2 := ![![false,false],![false,true],![true,false],![true,true]]
def words : Vtx ≃ W 2 := Equiv.ofBijective word (by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨by change ∀ ⦃x y : Vtx⦄, word x = word y → x = y; decide,by simp [Vtx,W]⟩)
def adj (i : Bit) : Vtx → Vtx := if i=0 then ![2,3,0,1] else ![1,0,3,2]
def opp : Vtx → Vtx := ![3,2,1,0]
def other : Bit → Bit := ![1,0]

lemma adj_wrong : ∀ i x, word (adj i x) i ≠ word x i := by decide
lemma opp_wrong : ∀ i x, word (opp x) i ≠ word x i := by decide
lemma adj_twice : ∀ i x, adj i (adj i x) = x := by decide
lemma opp_twice : ∀ x, opp (opp x) = x := by decide
lemma adj_ne : ∀ i x, adj i x ≠ x := by decide
lemma opp_ne : ∀ x, opp x ≠ x := by decide
lemma adj_opp : ∀ i x, adj i x ≠ opp x := by decide
lemma errors : ∀ i x y, word y i ≠ word x i ↔ y = adj i x ∨ y = opp x := by decide
lemma other_cases : ∀ i j, j=i ∨ j=other i := by decide

lemma wrong_sum (i : Bit) (x : Vtx) (f : Vtx → ℝ) :
    (∑ y, if word y i ≠ word x i then f y else 0) = f (adj i x)+f (opp x) := by
  rw [← sum_filter]
  have he : univ.filter (fun y => word y i ≠ word x i) = {adj i x,opp x} := by
    ext y
    simp only [Finset.mem_filter,mem_univ,true_and,mem_insert,mem_singleton,errors]
  rw [he,Finset.sum_pair (adj_opp i x)]

/-- One choice of the lighter coordinate works simultaneously at all edges. -/
lemma choose (p : Bit → Vtx → ℝ)
    (h : ∀ x, p 0 x + p 0 (opp x) = p 1 x + p 1 (opp x)) :
    ∃ k, ∀ x, p (other k) x ≤ p k x ∨ p (other k) (adj k x) ≤ p k (adj k x) := by
  have h03 : p 0 0+p 0 3=p 1 0+p 1 3 := h 0
  have h12 : p 0 1+p 0 2=p 1 1+p 1 2 := h 1
  rcases le_total (p 0 0) (p 1 0) with ha|ha <;>
    rcases le_total (p 0 1) (p 1 1) with hb|hb
  · refine ⟨0,fun x => ?_⟩
    fin_cases x <;> simp [other,adj] <;> (first | left; linarith | right; linarith)
  · refine ⟨1,fun x => ?_⟩
    fin_cases x <;> simp [other,adj] <;> (first | left; linarith | right; linarith)
  · refine ⟨1,fun x => ?_⟩
    fin_cases x <;> simp [other,adj] <;> (first | left; linarith | right; linarith)
  · refine ⟨0,fun x => ?_⟩
    fin_cases x <;> simp [other,adj] <;> (first | left; linarith | right; linarith)

theorem two_fifths (p : Bit → Vtx → ℝ) (hp : ∀ i x, p i x ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ x, p 0 x + p 0 (opp x) = p 1 x + p 1 (opp x)) :
    ∃ a : Vtx → ℝ, (∀ x, a x ∈ Set.Icc (0:ℝ) 1) ∧
      (∀ x, a x + a (opp x) = p 0 x + p 0 (opp x)) ∧
      ∀ i x, room (p i x) + room (p i (adj i x)) ≤ space (a x) + space (a (adj i x)) := by
  obtain ⟨k,hk⟩ := choose p h
  refine ⟨fun x => combine (p k x) (p (other k) x),
    fun x => combine_mem (hp _ _) (hp _ _),fun x => ?_,fun i x => ?_⟩
  · fin_cases k <;> simp [other,combine] <;> linarith only [h x]
  · rcases other_cases k i with rfl|rfl
    · exact compensated (hp _ _) (hp _ _) (hp _ _) (hp _ _) (hk x)
    · exact add_le_add (no_loss (hp _ _) (hp _ _)) (no_loss (hp _ _) (hp _ _))

end C24.Frontier.Allocation
end

