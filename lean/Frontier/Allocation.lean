import Frontier.SquareBits

/-! Allocate every complex Gram entry along its own segment. The real
length constraints imply the desired two budgets at each of four inputs. -/
open Real
noncomputable section
namespace C24.Frontier.Allocation

abbrev Table := Vtx → Vtx → ℝ
structure Lengths (e : Table) : Prop where
  nonneg : ∀ x y, 0 ≤ e x y
  symm : ∀ x y, e x y = e y x
  zero : ∀ x, e x x = 0

def share (e d : Table) (x y : Vtx) : ℝ :=
  if x < y then min (e x y) (d x y) else e x y - min (e x y) (d y x)

variable {e d : Table}
lemma share_sum (he : Lengths e) (hd : ∀ x y, 0 ≤ d x y) (x y : Vtx) :
    share e d x y + share e d y x = e x y := by
  unfold share
  rcases lt_trichotomy x y with h|rfl|h
  · rw [ite_eq_left h,ite_eq_right (not_lt.mpr h.le),he.symm x y]
    ring
  · simp [he.zero,min_eq_left (hd _ _)]
  · rw [ite_eq_left h,ite_eq_right (not_lt.mpr h.le),he.symm x y]
    ring

lemma share_pos (he : Lengths e) (hd : ∀ x y, 0 ≤ d x y) (x y : Vtx) :
    0 ≤ share e d x y := by
  unfold share
  split
  · exact le_min (he.nonneg _ _) (hd _ _)
  · exact sub_nonneg.mpr (min_le_left _ _)

lemma share_le (hd : ∀ x y, 0 ≤ d x y) (x y : Vtx) (h : e x y ≤ d x y + d y x) :
    share e d x y ≤ d x y := by
  unfold share
  split
  · exact min_le_right _ _
  · rw [sub_le_comm]
    exact le_min (sub_le_self _ (hd _ _)) (by linarith only [h])

structure Separate (e : Table) (d : Bit → Table) : Prop where
  positive : ∀ i x y, 0 ≤ d i x y
  cover : ∀ i x y, word y i ≠ word x i → e x y ≤ d i x y + d i y x
  budget : ∀ i x, d i x (opp x) ^ 2 + d i x (adj i x) ^ 2 ≤ 1

structure Joint (e a : Table) : Prop where
  positive : ∀ x y, 0 ≤ a x y
  sum : ∀ x y, a x y + a y x = e x y
  budget : ∀ i x, a x (opp x) ^ 2 + a x (adj i x) ^ 2 ≤ 5/4

lemma Joint.le {a : Table} (h : Joint e a) (x y : Vtx) : a x y ≤ e x y :=
  (le_add_of_nonneg_right (h.positive y x)).trans_eq (h.sum x y)

lemma Joint.self {a : Table} (h : Joint e a) (he : Lengths e) (x : Vtx) : a x x = 0 :=
  le_antisymm ((h.le x x).trans_eq (he.zero x)) (h.positive x x)

theorem allocate (he : Lengths e) {d : Bit → Table} (hd : Separate e d) :
    ∃ a, Joint e a := by
  let p (i : Bit) (x : Vtx) := share e (d i) x (opp x)
  have hp (i x) : 0 ≤ p i x := share_pos he (hd.positive i) _ _
  have hsum (i x) : p i x + p i (opp x) = e x (opp x) := by
    unfold p
    rw [opp_twice,share_sum he (hd.positive i)]
  have hbudget (i x) : p i x ^ 2 + d i x (adj i x) ^ 2 ≤ 1 := by
    have hm : p i x ≤ d i x (opp x) :=
      share_le (hd.positive i) _ _ (hd.cover _ _ _ (opp_wrong i x))
    exact (add_le_add_left (pow_le_pow_left₀ (hp i x) hm 2) _).trans (hd.budget i x)
  have hmem (i x) : p i x ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨hp i x,?_⟩
    nlinarith only [hbudget i x,sq_nonneg (d i x (adj i x))]
  have hroom (i x) : d i x (adj i x) ≤ room (p i x) :=
    Real.le_sqrt_of_sq_le (by linarith only [hbudget i x])
  obtain ⟨a,ha,hs,hr⟩ := two_fifths p hmem (fun x => (hsum 0 x).trans (hsum 1 x).symm)
  let f : Table := fun x y => if y=opp x then a x else space (a x)
  have hf (x y) : 0 ≤ f x y := by
    unfold f
    split
    · exact (ha _).1
    · exact Real.sqrt_nonneg _
  have ho (x) : share e f x (opp x) ≤ a x := by
    have hl : e x (opp x) ≤ f x (opp x) + f (opp x) x := by
      simp only [f,opp_twice,↓reduceIte,hs,hsum]
      exact le_rfl
    simpa only [f,↓reduceIte] using share_le hf x (opp x) hl
  have hj (i x) : share e f x (adj i x) ≤ space (a x) := by
    have hh := hroom i (adj i x)
    rw [adj_twice] at hh
    have hl : e x (adj i x) ≤ f x (adj i x) + f (adj i x) x := by
      have hn : x ≠ opp (adj i x) := by
        have h := adj_opp i (adj i x)
        rwa [adj_twice] at h
      simp only [f,adj_opp,hn,↓reduceIte]
      exact (hd.cover _ _ _ (adj_wrong i x)).trans
        ((add_le_add (hroom i x) hh).trans (hr i x))
    simpa only [f,adj_opp,↓reduceIte] using share_le hf x (adj i x) hl
  refine ⟨share e f,share_pos he hf,share_sum he hf,fun i x => ?_⟩
  apply (add_le_add (pow_le_pow_left₀ (share_pos he hf _ _) (ho x) 2)
    (pow_le_pow_left₀ (share_pos he hf _ _) (hj i x) 2)).trans
  rw [space_sq (ha x)]
  exact le_of_eq (by ring)

end C24.Frontier.Allocation
end

