import Wave2

/-! The exact λ = 2/5 scalar argument. All square-root comparisons are
polynomial after one squaring. Inputs are rescaled before this step. -/
open Real
noncomputable section
namespace C24.Frontier.Allocation

def room (x : ℝ) := √(1-x^2)
def space (x : ℝ) := √(5/4-x^2)
def combine (x y : ℝ) := (2*x+3*y)/5

lemma combine_mem {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    combine x y ∈ Set.Icc (0:ℝ) 1 := by
  unfold combine
  constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]

lemma room_sq {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : room x ^ 2 = 1 - x^2 :=
  Real.sq_sqrt (by nlinarith [hx.1,hx.2])

lemma space_sq {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : space x ^ 2 = 5/4 - x^2 :=
  Real.sq_sqrt (by nlinarith [hx.1,hx.2])

lemma room_bounds (x : ℝ) : 1-x^2 ≤ room x ∧ room x ≤ 1 := by
  have hl : 0 ≤ room x := Real.sqrt_nonneg _
  have hu : room x ≤ 1 := sqrt_le_one.mpr (by nlinarith)
  refine ⟨?_,hu⟩
  rcases le_total (1-x^2) 0 with h|h
  · exact h.trans hl
  · have he : room x ^ 2 = 1-x^2 := Real.sq_sqrt h
    nlinarith only [he,hl,hu]

lemma no_loss {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    room y ≤ space (combine x y) := by
  apply Real.le_sqrt_of_sq_le
  have he : ((3*y+2)/5)^2 + (1-y^2) = 5/4-(4*y-3/2)^2/25 := by ring
  have ht : combine x y ≤ (3*y+2)/5 := by unfold combine; linarith only [hx.2]
  have hs := pow_le_pow_left₀ (combine_mem hx hy).1 ht 2
  linarith only [room_sq hy,he,hs,sq_nonneg (4*y-3/2)]

lemma gain {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (h : y ≤ x) : room x + 1/9 ≤ space (combine x y) := by
  apply Real.le_sqrt_of_sq_le
  have ht : combine x y ≤ x := by unfold combine; linarith
  have hs := pow_le_pow_left₀ (combine_mem hx hy).1 ht 2
  linarith only [room_sq hx,hs,(room_bounds x).2]

lemma discriminant (x : ℝ) : 0 < 809/8100 - 12/25*x + 139/225*x^2 := by
  have he : (12/25:ℝ)^2 - 4*(809/8100)*(139/225) = -299/18225 := by norm_num
  linarith only [he,sq_nonneg (2*(139/225)*x-12/25)]

lemma loss {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    room x - 1/9 ≤ space (combine x y) := by
  apply Real.le_sqrt_of_sq_le
  have ht : combine x y ≤ (2*x+3)/5 := by unfold combine; linarith only [hy.2]
  have hs := pow_le_pow_left₀ (combine_mem hx hy).1 ht 2
  linarith only [room_sq hx,hs,(room_bounds x).1,discriminant x]

lemma compensated {x y x' y' : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (hx' : x' ∈ Set.Icc (0:ℝ) 1)
    (hy' : y' ∈ Set.Icc (0:ℝ) 1) (h : y ≤ x ∨ y' ≤ x') :
    room x + room x' ≤ space (combine x y) + space (combine x' y') := by
  rcases h with h|h
  · linarith only [gain hx hy h,loss hx' hy']
  · linarith only [loss hx hy,gain hx' hy' h]

end C24.Frontier.Allocation
end

