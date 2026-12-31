import FrontierB.CopyMasks

/-! Two copies of a mixed `(28,24,3/4)` code. The numerical part bounds the
slot values of the mask plan by rational squares. -/
open Matrix Finset
noncomputable section
namespace C24
namespace FrontierB.Blind

/-- A full odd Clifford family on the coordinates of a mask. -/
lemma axes_exist {n : ℕ} (S : Finset (Fin n)) (r : ℕ) (hS : S.card = 2*r+3) :
    ∃ A : Fin n → Op (Fin (2^(r+1))), Axes S A := by
  obtain ⟨G,hG⟩ := exists_clifford r
  let e : S ≃ Fin (2*r+3) := S.equivFinOfCardEq hS
  refine ⟨fun l => if hl : l ∈ S then G (e ⟨l,hl⟩) else 1,?_⟩
  have h := hG.comp e.injective
  convert h using 1
  funext l
  simp

lemma dim_sum {n : ℕ} (g h a : ℝ) (S T : Finset (Fin n)) :
    ∑ j ∈ S, (1+dim g h T j*a)^2 = (S ∩ T).card*(1+g*a)^2+(S \ T).card*(1+h*a)^2 := by
  rw [← sum_filter_add_sum_filter_not S (· ∈ T),filter_mem_eq_inter,filter_notMem_eq_sdiff]
  congr 1
  · rw [sum_congr rfl fun j hj => by rw [dim,ite_eq_left (mem_inter.mp hj).2],sum_const,nsmul_eq_mul]
  · rw [sum_congr rfl fun j hj => by rw [dim,ite_eq_right (mem_sdiff.mp hj).2],sum_const,nsmul_eq_mul]

/-- Rational certificate for the two square roots of a slot. -/
lemma slot_num {g h g₀ g₁ h₀ h₁ r d L H a b : ℝ} (hr : 0 ≤ r) (hd : 0 ≤ d)
    (hg0 : 0 ≤ g₀) (hg : g₀ ≤ g) (hg1 : g ≤ g₁) (hh0 : 0 ≤ h₀) (hh : h₀ ≤ h) (hh1 : h ≤ h₁)
    (hL : 0 ≤ L) (hH : 0 ≤ H) (hL2 : L^2 ≤ d) (hH2 : d ≤ H^2) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hgH : g₁*H ≤ 1) (hhH : h₁*H ≤ 1)
    (h1 : r*(1+g₁*H)^2+d*(1+h₁*H)^2 ≤ a^2) (h2 : r*(1-g₀*L)^2+d*(1-h₀*L)^2 ≤ b^2) :
    √(r*(1+g*√d)^2+d*(1+h*√d)^2)+√(r*(1-g*√d)^2+d*(1-h*√d)^2) ≤ a+b := by
  have q0 := Real.sqrt_nonneg d
  have q1 : L ≤ √d := Real.le_sqrt_of_sq_le hL2
  have q2 : √d ≤ H := Real.sqrt_le_iff.mpr ⟨hH,hH2⟩
  have u1 : g*√d ≤ g₁*H := mul_le_mul hg1 q2 q0 (by linarith)
  have u2 : h*√d ≤ h₁*H := mul_le_mul hh1 q2 q0 (by linarith)
  have l1 : g₀*L ≤ g*√d := mul_le_mul hg q1 hL (by linarith)
  have l2 : h₀*L ≤ h*√d := mul_le_mul hh q1 hL (by linarith)
  have p1 : 0 ≤ g*√d := (mul_nonneg hg0 hL).trans l1
  have p2 : 0 ≤ h*√d := (mul_nonneg hh0 hL).trans l2
  refine add_le_add (Real.sqrt_le_iff.mpr ⟨ha,le_trans ?_ h1⟩) (Real.sqrt_le_iff.mpr ⟨hb,le_trans ?_ h2⟩)
  · gcongr
  · have v1 : 0 ≤ 1-g*√d := by linarith
    have v2 : 0 ≤ 1-h*√d := by linarith
    gcongr

namespace Masks28

/-- All slot values from three rational certificates. -/
lemma slot_cost {g h h₀ h₁ : ℝ} (hh0 : 0 ≤ h₀) (hh : h₀ ≤ h) (hh1 : h ≤ h₁) (w9 w10 w11 z : ℝ) (hz : 0 ≤ z)
    (hs : √17 ≤ 41231057/10000000)
    (h9 : √(9*(1+g*√8)^2+8*(1+h*√8)^2)+√(9*(1-g*√8)^2+8*(1-h*√8)^2) ≤ 2*w9)
    (h10 : √(10*(1+g*√7)^2+7*(1+h*√7)^2)+√(10*(1-g*√7)^2+7*(1-h*√7)^2) ≤ 2*w10)
    (h11 : √(11*(1+g*√6)^2+6*(1+h*√6)^2)+√(11*(1-g*√6)^2+6*(1-h*√6)^2) ≤ 2*w11)
    (hz' : h₁*(41231057/10000000) ≤ z)
    (S T : Fin 28) : slotValue g h lab (mask S) (mask T) ≤
      (if (mask S ∩ mask T).card = 17 then 41231057/10000000 else
        if (mask S ∩ mask T).card = 11 then w11 else if (mask S ∩ mask T).card = 10 then w10
        else w9) + isolated S T*z := by
  have hz0 : 0 ≤ (isolated S T:ℝ)*z := by positivity
  by_cases hST : S = T
  · subst T
    rw [slotValue,ite_eq_left rfl,inter_self,size,ite_eq_left rfl]
    push_cast
    linarith only [hs,hz0]
  have hne : mask S ≠ mask T := by
    intro e
    have := mask_ne S T hST
    rw [e,sdiff_self] at this
    simp at this
  have hc1 : (mask T \ mask S).card = 17-(mask S ∩ mask T).card := by rw [card_sdiff,size]
  have hc2 : (mask S \ mask T).card = 17-(mask S ∩ mask T).card := by
    rw [card_sdiff,size,inter_comm]
  have hneg (a : ℝ) : ∑ j ∈ mask S, (1-dim g h (mask T) j*a)^2 =
      ∑ j ∈ mask S, (1+dim g h (mask T) j*(-a))^2 :=
    sum_congr rfl fun j _ => by ring
  have hloop : (loops lab (mask S ∩ mask T):ℝ)*(h*√17) ≤ isolated S T*z := by
    refine mul_le_mul (by exact_mod_cast loops_le S T) (le_trans ?_ hz') ?_ (Nat.cast_nonneg _)
    · exact mul_le_mul hh1 hs (Real.sqrt_nonneg _) (by linarith)
    · exact mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  rw [slotValue,ite_eq_right hne,hneg,dim_sum,dim_sum,hc1,hc2,size]
  simp only [mul_neg,← sub_eq_add_neg]
  push_cast
  rcases meets S T hST with e | e | e <;> rw [e] <;> norm_num
  · linarith only [h9,hloop]
  · linarith only [h10,hloop]
  · linarith only [h11,hloop]

lemma sep_sum (g h : ℝ) {i j : Fin 28} (hij : i ≠ j) (hgh : g ≤ h) :
    11+6*h+11*g ≤ ∑ S, Plan.val (14/17) g h (mask S) i j := by
  have e (S : Fin 28) : Plan.val (14/17) g h (mask S) i j =
      1-(if i ∈ mask S then 1-h else 0)-(if i ∈ mask S ∧ j ∈ mask S then h-g else 0) := by
    unfold Plan.val dim
    by_cases h1 : i ∈ mask S <;> by_cases h2 : j ∈ mask S <;> simp [h1,h2,hij]
  simp only [e,sum_sub_distrib]
  rw [← sum_filter,← sum_filter,sum_const,sum_const,sum_const,through,card_univ,Fintype.card_fin]
  have h1 : ((univ.filter fun S : Fin 28 => i ∈ mask S ∧ j ∈ mask S).card:ℝ) ≤ 11 := by
    exact_mod_cast pairs_le i j hij
  simp only [nsmul_eq_mul]
  have h2 := mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hgh)
  push_cast
  linarith only [h2]

lemma sep_active (g h : ℝ) (j : Fin 28) : ∑ S, Plan.val (14/17) g h (mask S) j j = 14 := by
  have e (S : Fin 28) : Plan.val (14/17) g h (mask S) j j = if j ∈ mask S then 14/17 else 0 := by
    unfold Plan.val; simp
  simp only [e]
  rw [← sum_filter,sum_const,through]
  norm_num

lemma root17 : √17 ≤ 41231057/10000000 := by
  rw [Real.sqrt_le_left (by norm_num)]; norm_num

lemma mixed_value : ∑ S, ∑ T, slotValue (1418/10000) (2425/10000) lab (mask S) (mask T) ≤
    33186/10 := by
  have h (S T : Fin 28) : slotValue (1418/10000) (2425/10000) lab (mask S) (mask T) ≤
      (cost (mask S ∩ mask T).card (isolated S T):ℝ)/10^7 := by
    have h1 := slot_cost (g := 1418/10000) (h := 2425/10000)
      (by norm_num) le_rfl le_rfl (41804583/10^7) (41688818/10^7) (41581275/10^7)
      (9998532/10^7) (by norm_num) root17
      ((slot_num (g₀ := 1418/10000) (g₁ := 1418/10000) (h₀ := 2425/10000) (h₁ := 2425/10000)
        (L := 28284271/10^7) (H := 28284272/10^7) (a := 63564847/10^7) (b := 20044318/10^7)
        (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl (by norm_num) le_rfl le_rfl
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num))
      ((slot_num (g₀ := 1418/10000) (g₁ := 1418/10000) (h₀ := 2425/10000) (h₁ := 2425/10000)
        (L := 26457513/10^7) (H := 26457514/10^7) (a := 61461119/10^7) (b := 21916516/10^7)
        (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl (by norm_num) le_rfl le_rfl
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num))
      ((slot_num (g₀ := 1418/10000) (g₁ := 1418/10000) (h₀ := 2425/10000) (h₁ := 2425/10000)
        (L := 24494897/10^7) (H := 24494898/10^7) (a := 59341004/10^7) (b := 23821545/10^7)
        (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl (by norm_num) le_rfl le_rfl
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num))
      (by norm_num) S T
    refine h1.trans ?_
    have hc : (mask S ∩ mask T).card = 17 ∨ (mask S ∩ mask T).card = 9 ∨
        (mask S ∩ mask T).card = 10 ∨ (mask S ∩ mask T).card = 11 := by
      by_cases hST : S = T
      · subst T; rw [inter_self]; exact .inl (size S)
      · exact .inr (meets S T hST)
    unfold cost
    rcases hc with e | e | e | e <;> rw [e] <;> push_cast <;> norm_num <;> linarith
  refine (sum_le_sum fun S _ => sum_le_sum fun T _ => h S T).trans ?_
  simp only [← sum_div]
  rw [div_le_iff₀ (by norm_num)]
  have := cost_total
  have h' : (∑ S : Fin 28, ∑ T : Fin 28, cost (mask S ∩ mask T).card (isolated S T) : ℝ) ≤
      33186*10^6 := by exact_mod_cast this
  refine h'.trans (by norm_num)

end Masks28
end FrontierB.Blind
open FrontierB.Blind FrontierB.Blind.Masks28

/-- Two coherent copies do not restore the Lin--de Wolf bound for mixed
encodings of 28 bits into 24 qubits. -/
theorem not_multiCopyPointwiseConjectureAt_2_28_24 :
    ¬ MultiCopyPointwiseConjectureAt 2 28 24 (3/4) := by
  choose A hA using fun S : Fin 28 => axes_exist (mask S) 7 (size S)
  refine plan.refute_mixed (β := 14/17) (g := 1418/10000) (h := 2425/10000) (κ := 249/1000)
    (r := 10) hA (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) le_rfl (fun i j => ?_) ?_ (by norm_num) (by norm_num)
    (by norm_num) (by simp)
  · by_cases hij : i = j
    · subst i
      have := sep_active (1418/10000) (2425/10000) j
      change _ ≤ _ * ∑ S, Plan.val _ _ _ (mask S) j j
      rw [this]; norm_num
    · have := sep_sum (1418/10000) (2425/10000) hij (by norm_num)
      change _ ≤ _ * ∑ S, Plan.val _ _ _ (mask S) i j
      refine le_trans ?_ (mul_le_mul_of_nonneg_left this (by norm_num))
      norm_num
  · have := mixed_value
    change _ * (2*∑ S, ∑ T, slotValue _ _ lab (mask S) (mask T)) ≤ _
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this (by norm_num))
      (by norm_num)).trans ?_
    norm_num

end C24
end
