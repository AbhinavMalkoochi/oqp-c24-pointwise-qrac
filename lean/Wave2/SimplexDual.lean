import Wave2.RealPair

/-! A rational dual certificate for the seven singleton inputs. At a
singleton output the slack is a sum of six nonnegative quadratic forms.
Every other word has at least one wrong bit on each singleton input. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24.Simplex
abbrev I := Fin 7
def hot (i : I) : W 7 := fun j => decide (j = i)
def cost (i j : I) : ℝ := if j = i then 6 else 1
def penalty (i : I) (y : W 7) (a : ℝ) : ℝ :=
  ∑ j, cost i j * (if y j ≠ hot i j then a else 0)

variable {D : Type} [Fintype D] [DecidableEq D]

lemma singleton_slack {M : Op D} (hm : M.PosSemidef) {v : I → D → ℂ} (hv : ∑ i, v i = 0)
    (l : I) :
    (M * pureV (v l)).trace.re ≤ 6 * ∑ i ∈ univ.erase l, (M * pureV (v i)).trace.re := by
  have hx : ∑ i ∈ univ.erase l, v i = (-1:ℝ) • v l := by
    rw [sum_erase_eq_sub (mem_univ l),hv,zero_sub,neg_one_smul]
  have he (i : I) : 0 ≤ 36 * pair (v i) (M *ᵥ v i) + 6 * pair (v i) (M *ᵥ v l) +
      6 * pair (v l) (M *ᵥ v i) + pair (v l) (M *ᵥ v l) := by
    have h := trace_mul_nonneg hm (pureV_psd ((6:ℝ) • v i + v l))
    rw [pair_trace,mulVec_add,mulVec_smul] at h
    simp only [pair_add,add_pair,pair_scale,scale_pair] at h
    linarith only [h]
  have hs := sum_nonneg (s := univ.erase l) fun i _ => he i
  simp only [sum_add_distrib,← Finset.mul_sum,sum_const,card_erase_of_mem (mem_univ l),
    card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  rw [← C24.sum_pair,← pair_sum,← Matrix.mulVec_sum,hx,mulVec_smul,scale_pair,
    pair_scale] at hs
  norm_num [I] at hs
  simp only [pair_trace]
  rw [sum_erase_eq_sub (mem_univ l)]
  linarith only [hs]

lemma cost_pos (i j : I) : 0 < cost i j := by unfold cost; split <;> norm_num

lemma cost_total (i : I) : ∑ j, cost i j = 12 := by
  rw [← add_sum_erase _ _ (mem_univ i)]
  have he : ∑ j ∈ univ.erase i, cost i j = ∑ _j ∈ univ.erase i, (1:ℝ) :=
    sum_congr rfl fun j hj => ite_eq_right (mem_erase.mp hj).1
  rw [he,sum_const,card_erase_of_mem (mem_univ i),card_univ]
  norm_num [I,cost]

lemma penalty_nonneg (i : I) (y : W 7) {a : ℝ} (ha : 0 ≤ a) (j : I) :
    0 ≤ cost i j * (if y j ≠ hot i j then a else 0) :=
  mul_nonneg (cost_pos i j).le (by split <;> simp [ha])

lemma penalty_mismatch (i : I) {y : W 7} (hy : y ≠ hot i) {a : ℝ} (ha : 0 ≤ a) :
    a ≤ penalty i y a := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hy
  apply le_trans _ (single_le_sum (fun t _ => penalty_nonneg i y ha t) (mem_univ j))
  rw [ite_eq_left hj]
  exact le_mul_of_one_le_left ha (by unfold cost; split <;> norm_num)

lemma penalty_hot {i l : I} (h : i ≠ l) {a : ℝ} (ha : 0 ≤ a) :
    7 * a ≤ penalty i (hot l) a := by
  have sub : ({i,l} : Finset I) ⊆ univ := subset_univ _
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub fun j _ _ =>
    penalty_nonneg i (hot l) ha j)
  rw [Finset.sum_pair h]
  simp [cost,hot,h,h.symm]
  linarith

lemma dual {M : Op D} (hm : M.PosSemidef) {v : I → D → ℂ} (hv : ∑ i, v i = 0)
    (y : W 7) : ∑ i, (M * pureV (v i)).trace.re ≤
      ∑ i, penalty i y (M * pureV (v i)).trace.re := by
  have hs (i : I) := trace_mul_nonneg hm (pureV_psd (v i))
  by_cases h : ∃ l, y = hot l
  · obtain ⟨l,rfl⟩ := h
    have hp := sum_le_sum (s := univ.erase l) fun i hi =>
      penalty_hot (mem_erase.mp hi).1 (hs i)
    rw [← Finset.mul_sum] at hp
    have h0 : 0 ≤ penalty l (hot l) (M * pureV (v l)).trace.re :=
      sum_nonneg fun j _ => penalty_nonneg _ _ (hs l) j
    rw [← add_sum_erase _ _ (mem_univ l),← add_sum_erase univ (fun i =>
      penalty i (hot l) (M * pureV (v i)).trace.re) (mem_univ l)]
    linarith only [singleton_slack hm hv l,hp,h0]
  · exact sum_le_sum fun i _ => penalty_mismatch i (fun he => h ⟨i,he⟩) (hs i)

end C24.Simplex
end
