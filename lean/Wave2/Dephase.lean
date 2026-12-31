import Wave2.Vector

/-! Exact cancellation of all cross terms for a signed family of columns. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24
variable {D A I Y : Type} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]
  [Fintype I] [Fintype Y]

def stacked (v : A → D → ℂ) : D × A → ℂ := fun z => v z.2 z.1

def entryScore (M : Test Y (D × A)) (v : A → D → ℂ) (f : Y → ℝ) (a b : A) : ℝ :=
  ∑ i, ∑ j, (pay M f (i,a) (j,b) * (v b j * star (v a i))).re

omit [DecidableEq D] [DecidableEq A] in
lemma ev_stacked (M : Test Y (D × A)) (v : A → D → ℂ) (f : Y → ℝ) :
    ev M (pureV (stacked v)) f = ∑ a, ∑ b, entryScore M v f a b := by
  simp only [ev,trace,diag_apply,Matrix.mul_apply,Fintype.sum_prod_type_right,
    Complex.re_sum,pureV_apply,stacked,entryScore]
  exact sum_congr rfl fun a _ => sum_comm

lemma entryScore_diag (M : Test Y (D × A)) (v : A → D → ℂ) (f : Y → ℝ) (a : A) :
    entryScore M v f a a = ev (pull (tag a) M) (pureV (v a)) f := by
  rw [ev,pay_pull,tag,inc_pull]
  simp only [entryScore,trace,diag_apply,Matrix.mul_apply,Complex.re_sum,pureV_apply,
    submatrix_apply]

lemma dephase_entries (M : Test Y (D × A)) (v : I → A → D → ℂ) (f : I → Y → ℝ)
    (h : ∀ a b, a ≠ b → ∃ e : Equiv.Perm I, ∀ i,
      f (e i) = f i ∧ v (e i) a = -v i a ∧ v (e i) b = v i b) :
    ∑ i, ev M (pureV (stacked (v i))) (f i) =
      ∑ a, ∑ i, ev (pull (tag a) M) (pureV (v i a)) (f i) := by
  simp_rw [ev_stacked]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm,sum_eq_single a]
  · exact sum_congr rfl fun i _ => entryScore_diag _ _ _ _
  · intro b _ hba
    obtain ⟨e,he⟩ := h a b (Ne.symm hba)
    let F (i : I) := entryScore M (v i) (f i) a b
    have hn (i : I) : F (e i) = -F i := by
      obtain ⟨hf,ha,hb⟩ := he i
      simp only [F,entryScore,hf,ha,hb,Pi.neg_apply,star_neg,mul_neg,Complex.neg_re,
        sum_neg_distrib]
    have H := Equiv.sum_comp e F
    simp only [hn,sum_neg_distrib] at H
    change ∑ i, F i = 0
    linarith
  · simp

def uniformRow (v : A → D → ℂ) : D × A → ℂ :=
  (√((Fintype.card A : ℝ)⁻¹)) • stacked v

omit [DecidableEq D] [DecidableEq A] [Fintype D] in
lemma uniformRow_state (v : A → D → ℂ) :
    pureV (uniformRow v) = (Fintype.card A : ℝ)⁻¹ • pureV (stacked v) := by
  rw [uniformRow,pureV_scale,Real.sq_sqrt (by positivity)]

omit [DecidableEq D] [DecidableEq A] in
lemma uniformRow_norm [Nonempty A] {v : A → D → ℂ} (h : ∀ a, (pureV (v a)).trace = 1) :
    (pureV (uniformRow v)).trace = 1 := by
  rw [uniformRow_state,trace_smul,trace_components]
  simp only [stacked,h,sum_const,card_univ,nsmul_eq_mul,mul_one,Complex.real_smul]
  push_cast
  exact inv_mul_cancel₀ (by positivity)

omit [DecidableEq D] in
lemma uniformRow_good {v : A → D → ℂ} {M : A → Op D}
    (h : ∀ a, 0 ≤ (M a * pureV (v a)).trace.re)
    {p : ℝ} (hp : 2 ≤ (Fintype.card A:ℝ)*(1-p))
    (hA : 0 < Fintype.card A)
    (hg : ∃ a b, ∀ j, j ≠ a → j ≠ b → (M j * pureV (v j)).trace = 1) :
    p ≤ (blockDiagonal M * pureV (uniformRow v)).trace.re := by
  obtain ⟨a,b,hg⟩ := hg
  rw [uniformRow_state,Matrix.mul_smul,trace_smul,trace_flags,Complex.smul_re,
    smul_eq_mul,Complex.re_sum,← div_eq_inv_mul]
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ ∑ j : A, (1 - (if j = a then (1:ℝ) else 0) - (if j = b then 1 else 0)) := by
      rw [sum_sub_distrib,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
      simp only [sum_ite_eq',mem_univ,ite_true]
      linarith
    _ ≤ _ := by
      apply sum_le_sum
      intro j _
      change _ ≤ (M j * pureV (v j)).trace.re
      split_ifs
      · linarith [h j]
      · linarith [h j]
      · linarith [h j]
      · rw [hg j (by assumption) (by assumption),Complex.one_re]; norm_num

end C24
end
