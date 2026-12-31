import Pure.Fourier

/-! A prior that hides which bit is scored. Every bit `j` has two syndromes
exchanged by flipping `x j`; the words with one of these syndromes carry weight.
In the Fourier basis the weight is a short sum over binary functionals `φ`,
supported on the coordinates `row φ` of the word. -/
open Matrix Finset
noncomputable section
namespace C24
namespace FrontierB.Blind
variable {n q : ℕ} (lab src : Fin n → W q)

/-- Flip one bit. -/
def flip (i : Fin n) (x : W n) : W n := Function.update x i (!x i)

lemma sign_or (b : Bool) : sgn b = 1 ∨ sgn b = -1 := by cases b <;> simp

lemma sgn_inj {a b : Bool} (h : sgn a = sgn b) : a = b := by
  cases a <;> cases b <;> first | rfl | norm_num at h

lemma chi_or {t : ℕ} (a : Freq t) (z : W t) : chi a z = 1 ∨ chi a z = -1 :=
  mul_self_eq_one_iff.mp (chi_sq a z)

lemma prod_or {ι : Type} (s : Finset ι) (f : ι → Bool) :
    ∏ i ∈ s, sgn (f i) = 1 ∨ ∏ i ∈ s, sgn (f i) = -1 := by
  apply mul_self_eq_one_iff.mp
  rw [← prod_mul_distrib]
  exact prod_eq_one fun i _ => sgn_mul_self _

/-- The binary syndrome of a word: the sum of the labels of its ones. -/
def syn (x : W n) : W q := fun t => decide (∏ i, sgn (x i && lab i t) = -1)

lemma sgn_syn (x : W n) (t : Fin q) : sgn (syn lab x t) = ∏ i, sgn (x i && lab i t) := by
  unfold syn
  rcases prod_or univ (fun i => x i && lab i t) with h | h <;> rw [h] <;> norm_num

/-- The coordinates on which the functional `φ` is one. -/
def row (φ : Freq q) : Finset (Fin n) := univ.filter fun i => chi φ (lab i) = -1

lemma chi_syn (φ : Freq q) (x : W n) : chi φ (syn lab x) = chi (row lab φ) x := by
  have h1 : chi φ (syn lab x) = ∏ i, ∏ t ∈ φ, sgn (x i && lab i t) := by
    rw [prod_comm]
    exact prod_congr rfl fun t _ => sgn_syn lab x t
  rw [h1,row,chi,prod_filter]
  refine prod_congr rfl fun i _ => ?_
  cases hx : x i
  · simp
  · simp only [Bool.true_and,sgn_true]
    change chi φ (lab i) = _
    rcases chi_or φ (lab i) with h | h <;> rw [h] <;> norm_num

lemma orth (z a : W q) : ∑ φ : Freq q, chi φ z * chi φ a = if z = a then 2^q else 0 := by
  have h : ∑ φ : Freq q, chi φ z * chi φ a = ∏ t : Fin q, (1+sgn (z t)*sgn (a t)) := by
    rw [Finset.prod_one_add,powerset_univ]
    exact sum_congr rfl fun φ _ => by rw [chi,chi,prod_mul_distrib]
  rw [h]
  split_ifs with hz
  · subst a
    simp only [sgn_mul_self,prod_const,card_univ,Fintype.card_fin]
    norm_num
  · obtain ⟨t,ht⟩ := Function.ne_iff.mp hz
    apply prod_eq_zero (mem_univ t)
    revert ht
    cases z t <;> cases a t <;> simp

/-- The second syndrome of bit `j`. -/
def tar (j : Fin n) : W q := fun t => src j t ^^ lab j t

/-- The words that score bit `j`. -/
def On (j : Fin n) (x : W n) : Prop := syn lab x = src j ∨ syn lab x = tar lab src j

open Classical in
def wt (j : Fin n) (x : W n) : ℝ := if On lab src j x then 2^q/2 else 0

lemma wt_nonneg (j : Fin n) (x : W n) : 0 ≤ wt lab src j x := by
  unfold wt; split <;> positivity

/-- Fourier coefficient of the weight. -/
def coef (j : Fin n) (φ : Freq q) : ℝ := (chi φ (src j)+chi φ (tar lab src j))/2

lemma coef_empty (j : Fin n) : coef lab src j ∅ = 1 := by simp [coef,chi]

lemma coef_sq (j : Fin n) (φ : Freq q) : coef lab src j φ^2 ≤ 1 := by
  unfold coef
  rcases chi_or φ (src j) with h | h <;> rcases chi_or φ (tar lab src j) with h' | h' <;>
    rw [h,h'] <;> norm_num

lemma wt_fourier {j : Fin n} (hj : src j ≠ tar lab src j) (x : W n) :
    wt lab src j x = ∑ φ, coef lab src j φ * chi (row lab φ) x := by
  have h : ∑ φ, coef lab src j φ * chi (row lab φ) x =
      1/2*(∑ φ, chi φ (syn lab x)*chi φ (src j))+
        1/2*(∑ φ, chi φ (syn lab x)*chi φ (tar lab src j)) := by
    rw [Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun φ _ => by rw [← chi_syn,coef]; ring
  rw [h,orth,orth,wt]
  by_cases h1 : syn lab x = src j
  · rw [ite_eq_left (.inl h1),ite_eq_left h1,ite_eq_right (by rw [h1]; exact hj)]
    ring
  · by_cases h2 : syn lab x = tar lab src j
    · rw [ite_eq_left (.inr h2),ite_eq_right h1,ite_eq_left h2]; ring
    · rw [ite_eq_right (by rintro (h | h); exacts [h1 h,h2 h]),ite_eq_right h1,ite_eq_right h2]
      ring

lemma syn_flip (j : Fin n) (x : W n) :
    syn lab (flip j x) = fun t => syn lab x t ^^ lab j t := by
  funext t
  apply sgn_inj
  have h : sgn (syn lab x t ^^ lab j t) = sgn (syn lab x t)*sgn (lab j t) := by
    cases syn lab x t <;> cases lab j t <;> simp
  rw [h,sgn_syn,sgn_syn,← mul_prod_erase _ _ (mem_univ j),
    ← mul_prod_erase _ (fun i => sgn (x i && lab i t)) (mem_univ j)]
  have e : ∏ i ∈ univ.erase j, sgn (flip j x i && lab i t) =
      ∏ i ∈ univ.erase j, sgn (x i && lab i t) :=
    prod_congr rfl fun i hi => by rw [flip,Function.update_of_ne (ne_of_mem_erase hi)]
  rw [e,flip,Function.update_self]
  cases x j <;> cases lab j t <;> simp

lemma on_flip (j : Fin n) (x : W n) : On lab src j (flip j x) ↔ On lab src j x := by
  have h (a b : W q) : (fun t => a t ^^ lab j t) = b ↔ a = fun t => b t ^^ lab j t := by
    constructor <;> intro h <;> funext t <;> have := congrFun h t <;> revert this <;>
      cases a t <;> cases b t <;> cases lab j t <;> simp
  unfold On
  rw [syn_flip,h,h,or_comm]
  have e : (fun t => tar lab src j t ^^ lab j t) = src j := by
    funext t; unfold tar; cases src j t <;> cases lab j t <;> rfl
  rw [e]
  rfl

lemma wt_flip (j : Fin n) (x : W n) : wt lab src j (flip j x) = wt lab src j x := by
  unfold wt
  by_cases h : On lab src j x
  · rw [ite_eq_left h,ite_eq_left ((on_flip lab src j x).mpr h)]
  · rw [ite_eq_right h,ite_eq_right (mt (on_flip lab src j x).mp h)]

lemma wt_update (j : Fin n) (x : W n) (b : Bool) :
    wt lab src j (Function.update x j b) = wt lab src j x := by
  by_cases h : b = x j
  · rw [h,Function.update_eq_self]
  · rw [show b = !x j by revert h; cases b <;> cases x j <;> simp]
    exact wt_flip lab src j x

/-- `H` does not look at the coordinates in `B`. -/
def Inv (B : Finset (Fin n)) (H : W n → ℝ) : Prop := ∀ i ∈ B, ∀ x, H (flip i x) = H x

lemma Inv.sgn_mul {B : Finset (Fin n)} {H : W n → ℝ} (h : Inv B H) {l : Fin n} (hl : l ∉ B) :
    Inv B (fun x => sgn (x l) * H x) := by
  intro i hi x
  dsimp only
  rw [h i hi,flip,Function.update_of_ne (ne_of_mem_of_not_mem hi hl).symm]

lemma kill {B : Finset (Fin n)} {H : W n → ℝ} (h : Inv B H) {a : Freq n} {i : Fin n}
    (hi : i ∈ B) (ha : i ∈ a) : ∑ x, chi a x * H x = 0 := by
  apply sum_eq_zero_of_flip_n i
  intro x
  rw [chi_update,ite_eq_left ha,neg_one_mul]
  have := h i hi x
  rw [flip] at this
  rw [this,neg_mul]

variable {lab src}

/-- Every nonzero functional is visible on `B`. -/
def Full (lab : Fin n → W q) (B : Finset (Fin n)) : Prop :=
  ∀ φ : Freq q, φ ≠ ∅ → (row lab φ ∩ B).Nonempty

lemma wt_mul {j : Fin n} (hj : src j ≠ tar lab src j) (H : W n → ℝ) :
    ∑ x, wt lab src j x * H x = ∑ φ, coef lab src j φ * ∑ x, chi (row lab φ) x * H x := by
  simp only [wt_fourier lab src hj,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun φ _ => sum_congr rfl fun x _ => by ring

/-- Anything that ignores `B` sees the uniform prior. -/
lemma wt_sum {j : Fin n} (hj : src j ≠ tar lab src j) {B : Finset (Fin n)} (hB : Full lab B)
    {H : W n → ℝ} (h : Inv B H) : ∑ x, wt lab src j x * H x = ∑ x, H x := by
  rw [wt_mul hj,sum_eq_single_of_mem ∅ (mem_univ _)]
  · rw [coef_empty,one_mul]
    refine sum_congr rfl fun x _ => ?_
    have e : row lab ∅ = ∅ := by
      unfold row
      exact filter_eq_empty_iff.mpr fun i _ => by simp [chi]; norm_num
    rw [e]; simp [chi]
  · intro φ _ hφ
    obtain ⟨i,hi⟩ := hB φ hφ
    rw [kill h (mem_inter.mp hi).2 (mem_inter.mp hi).1,mul_zero]

/-- The sign of a hidden bit survives only through functionals that see that
bit alone. -/
lemma wt_sum_sgn {j : Fin n} (hj : src j ≠ tar lab src j) {B : Finset (Fin n)}
    {H : W n → ℝ} (h : Inv B H) {l : Fin n} (hl : l ∈ B) :
    ∑ x, wt lab src j x * (sgn (x l) * H x) =
      ∑ φ, if row lab φ ∩ B = {l} then
        coef lab src j φ * ∑ x, chi (toggle l (row lab φ)) x * H x else 0 := by
  rw [wt_mul hj]
  refine sum_congr rfl fun φ _ => ?_
  have e : ∑ x, chi (row lab φ) x * (sgn (x l) * H x) =
      ∑ x, chi (toggle l (row lab φ)) x * H x :=
    sum_congr rfl fun x _ => by rw [chi_toggle]; ring
  rw [e]
  split_ifs with hφ
  · rfl
  suffices h' : ∃ i ∈ B, i ∈ toggle l (row lab φ) by
    obtain ⟨i,hi,hi'⟩ := h'
    rw [kill h hi hi',mul_zero]
  unfold toggle
  by_cases hm : l ∈ row lab φ
  · rw [ite_eq_left hm]
    by_contra! hn
    apply hφ
    ext i
    rw [mem_inter,mem_singleton]
    constructor
    · rintro ⟨h1,h2⟩
      by_contra hne
      exact hn i h2 (mem_erase.mpr ⟨hne,h1⟩)
    · rintro rfl; exact ⟨hm,hl⟩
  · rw [ite_eq_right hm]
    exact ⟨l,hl,mem_insert_self _ _⟩

end FrontierB.Blind
end C24
end
