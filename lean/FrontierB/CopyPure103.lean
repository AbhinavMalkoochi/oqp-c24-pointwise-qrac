import FrontierB.CopyPure

/-! Two copies of a deterministic pure `(103,49,3/4)` code: the 28-bit mask plan
in coherent form, with 75 suffix bits carrying the phase seed. -/
open Matrix Finset
noncomputable section
namespace C24
namespace FrontierB.Blind

/-- Inactive coefficient on masks containing the active bit. -/
def near : ℝ := √93/68
/-- Inactive coefficient on the other masks. -/
def far : ℝ := √17/17

lemma near_sq : near^2 = 93/4624 := by
  rw [near,div_pow,Real.sq_sqrt (by norm_num)]; norm_num
lemma far_sq : far^2 = 1/17 := by
  rw [far,div_pow,Real.sq_sqrt (by norm_num)]; norm_num
lemma near_nonneg : 0 ≤ near := div_nonneg (Real.sqrt_nonneg _) (by norm_num)
lemma far_nonneg : 0 ≤ far := div_nonneg (Real.sqrt_nonneg _) (by norm_num)
lemma near_lower : 1418/10000 ≤ near :=
  le_of_sq_le_sq (by rw [near_sq]; norm_num) near_nonneg
lemma near_upper : near ≤ 14182/100000 :=
  le_of_sq_le_sq (by rw [near_sq]; norm_num) (by norm_num)
lemma far_lower : 2425/10000 ≤ far :=
  le_of_sq_le_sq (by rw [far_sq]; norm_num) far_nonneg
lemma far_upper : far ≤ 24254/100000 :=
  le_of_sq_le_sq (by rw [far_sq]; norm_num) (by norm_num)

namespace Masks28

lemma pure_value : ∑ S, ∑ T, slotValue near far lab (mask S) (mask T) ≤ 10002/10000*(33186/10) := by
  have h (S T : Fin 28) : slotValue near far lab (mask S) (mask T) ≤
      10002/10000*((cost (mask S ∩ mask T).card (isolated S T):ℝ)/10^7) := by
    have h1 := slot_cost (g := near) (h := far)
      (by norm_num) far_lower far_upper (41806345/10^7) (41690400/10^7) (41582677/10^7)
      (10000181/10^7) (by norm_num) root17
      ((slot_num (L := 28284271/10^7) (H := 28284272/10^7) (a := 63568370/10^7) (b := 20044319/10^7)
        (by norm_num) (by norm_num) (by norm_num) near_lower near_upper (by norm_num)
        far_lower far_upper
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num))
      ((slot_num (L := 26457513/10^7) (H := 26457514/10^7) (a := 61464282/10^7) (b := 21916517/10^7)
        (by norm_num) (by norm_num) (by norm_num) near_lower near_upper (by norm_num)
        far_lower far_upper
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num))
      ((slot_num (L := 24494897/10^7) (H := 24494898/10^7) (a := 59343807/10^7) (b := 23821546/10^7)
        (by norm_num) (by norm_num) (by norm_num) near_lower near_upper (by norm_num)
        far_lower far_upper
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num))
      (by norm_num) S T
    refine h1.trans ?_
    have hc : (mask S ∩ mask T).card = 17 ∨ (mask S ∩ mask T).card = 9 ∨
        (mask S ∩ mask T).card = 10 ∨ (mask S ∩ mask T).card = 11 := by
      by_cases hST : S = T
      · subst T; rw [inter_self]; exact .inl (size S)
      · exact .inr (meets S T hST)
    have h0 : (0:ℝ) ≤ isolated S T := Nat.cast_nonneg _
    unfold cost
    rcases hc with e | e | e | e <;> rw [e] <;> push_cast <;> norm_num <;> linarith only [h0]
  refine (sum_le_sum fun S _ => sum_le_sum fun T _ => h S T).trans ?_
  simp only [← Finset.mul_sum,← sum_div]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [div_le_iff₀ (by norm_num)]
  have := cost_total
  have h' : (∑ S : Fin 28, ∑ T : Fin 28, cost (mask S ∩ mask T).card (isolated S T) : ℝ) ≤
      33186*10^6 := by exact_mod_cast this
  refine h'.trans (by norm_num)

end Masks28
end FrontierB.Blind
open FrontierB.Blind FrontierB.Blind.Masks28

/-- Two coherent copies do not restore the Lin--de Wolf bound even for
deterministic pure encodings, already for 103 bits in 49 qubits. -/
theorem not_multiCopyPurePointwiseConjectureAt_2_103_49 :
    ¬ MultiCopyPurePointwiseConjectureAt 2 103 49 (3/4) := by
  choose A hA using fun S : Fin 28 => axes_exist (mask S) 7 (size S)
  have : Fact (Nat.Prime 3593) := ⟨by norm_num⟩
  refine plan.refute_pure (β := 14/17) (g := near) (h := far) (κ := 2495/10000) (R := 128)
    (Q := 3593) (k := 25) (r := 35) hA (by norm_num) (by norm_num) (by norm_num) (by simp)
    (by norm_num) near_nonneg (near_upper.trans ((by norm_num : (14182/100000:ℝ) ≤ 2425/10000).trans
      far_lower)) (by rw [near_sq]; norm_num) (by rw [far_sq]; norm_num) le_rfl (fun i j => ?_) ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by simp)
  · by_cases hij : i = j
    · subst i
      have := sep_active near far j
      change _ ≤ _ * ∑ S, Plan.val _ _ _ (mask S) j j
      rw [this]; norm_num
    · have := sep_sum near far hij (near_upper.trans
        ((by norm_num : (14182/100000:ℝ) ≤ 2425/10000).trans far_lower))
      change _ ≤ _ * ∑ S, Plan.val _ _ _ (mask S) i j
      refine le_trans ?_ (mul_le_mul_of_nonneg_left this (by norm_num))
      push_cast
      linarith only [near_lower,far_lower]
  · have h1 := pure_value
    have h2 := root17
    change _ * (2*∑ S, ∑ T, slotValue _ _ lab (mask S) (mask T))+_+_ ≤ _
    push_cast
    linarith only [h1,h2]

/-- The same code refutes the mixed statement at `(103,49)`. -/
theorem not_multiCopyPointwiseConjectureAt_2_103_49 :
    ¬ MultiCopyPointwiseConjectureAt 2 103 49 (3/4) :=
  fun h => not_multiCopyPurePointwiseConjectureAt_2_103_49 h.pure

end C24
end
