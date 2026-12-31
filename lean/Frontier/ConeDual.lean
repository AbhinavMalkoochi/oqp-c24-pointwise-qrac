import Frontier.Quadratic
import Frontier.Rays

/-! A common minimum-error dual on the origin and the singleton words.
The signed matrix on the dual side is expressed in the input projectors.
Positivity reduces to one completion of the square per singleton. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24.Frontier.Cone

variable {n : ℕ} {D : Type} [Fintype D] [DecidableEq D]

def zeroWord (n : ℕ) : W n := fun _ => false
def hot (i : Fin n) : W n := fun j => decide (j=i)
def key : Option (Fin n) → W n
  | none => zeroWord n
  | some i => hot i

lemma key_inj : Function.Injective (key (n := n)) := by
  rintro (_|i) (_|j) h
  · rfl
  · simpa [key,zeroWord,hot] using congrFun h j
  · simpa [key,zeroWord,hot] using congrFun h i
  · have he : i=j := by simpa [key,hot] using (congrFun h i).symm
    rw [he]

structure Cert (n : ℕ) where
  a : ℝ
  b : ℝ
  z : ℝ
  m : ℝ
  f : ℝ
  r : ℝ
  c : ℝ
  hn : 0 < n
  za : a ≤ z
  hz : 0 ≤ z
  hb : 0 < b
  bf : b ≤ f
  fm : f ≤ m
  mass : (n:ℝ) * (z + m + (n-1)*f) = 1
  ori : a*n ≤ (m-b)*r^2
  coeff : c*((n:ℝ)-1) = m+f-b
  sing : (b < c ∧ b*c*r^2 ≤ (z-a)*(c-b)) ∨ (b=c ∧ r=0)

namespace Cert
variable (T : Cert n)

def value := T.a + n*T.b
def weight (i j : Fin n) := if j=i then T.m else T.f
def fp (y : W n) (u : ℝ) := ∑ j, T.z * (if y j ≠ false then u else 0)
def loss (i : Fin n) (y : W n) (v : ℝ) :=
  ∑ j, T.weight i j * (if y j ≠ hot i j then v else 0)

lemma weights (i j : Fin n) : T.b ≤ T.weight i j := by
  unfold weight
  split
  · exact T.bf.trans T.fm
  · exact T.bf

lemma weight_sum (i : Fin n) : ∑ j, T.weight i j = T.m + (n-1)*T.f := by
  rw [← add_sum_erase _ _ (mem_univ i)]
  have he : ∑ j ∈ univ.erase i, T.weight i j = ∑ _j ∈ univ.erase i, T.f :=
    sum_congr rfl fun _ hj => ite_eq_right (mem_erase.mp hj).1
  rw [he,sum_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_sub T.hn,Nat.cast_one]
  simp [weight]

lemma fp_le {y : W n} (hy : y ≠ zeroWord n) {u : ℝ} (hu : 0 ≤ u) :
    T.z * u ≤ T.fp y u := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
  change y i ≠ false at hi
  unfold fp
  apply le_trans _ (single_le_sum (f := fun j => T.z * (if y j ≠ false then u else 0))
    (fun _ _ => mul_nonneg T.hz (by split <;> simp [hu])) (mem_univ i))
  rw [ite_eq_left hi]

lemma loss_pos (i : Fin n) (y : W n) {v : ℝ} (hv : 0 ≤ v) (j : Fin n) :
    0 ≤ T.weight i j * (if y j ≠ hot i j then v else 0) :=
  mul_nonneg (T.hb.le.trans (T.weights i j)) (by split <;> simp [hv])

lemma loss_le (i : Fin n) {y : W n} (hy : y ≠ hot i) {v : ℝ} (hv : 0 ≤ v) :
    T.b*v ≤ T.loss i y v := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hy
  apply le_trans _ (single_le_sum (fun k _ => T.loss_pos i y hv k) (mem_univ j))
  rw [ite_eq_left hj]
  exact mul_le_mul_of_nonneg_right (T.weights i j) hv

lemma loss_hot {i j : Fin n} (h : i ≠ j) {v : ℝ} (hv : 0 ≤ v) :
    (T.m+T.f)*v ≤ T.loss i (hot j) v := by
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ ({i,j} : Finset _))
    fun k _ _ => T.loss_pos i _ hv k)
  rw [Finset.sum_pair h]
  simp [weight,hot,h,h.symm,add_mul]

lemma loss_zero (i : Fin n) (v : ℝ) : T.loss i (zeroWord n) v = T.m*v := by
  unfold loss
  rw [sum_eq_single i]
  · simp [weight,hot,zeroWord]
  · intro j _ hj
    simp [hot,zeroWord,hj]
  · simp

variable {M : Op D} {u : D → ℂ} {v : Fin n → D → ℂ}

lemma origin (hm : M.PosSemidef) (hv : ∑ i, v i = T.r • u) :
    T.a * qf M u + T.b * ∑ i, qf M (v i) ≤ T.m * ∑ i, qf M (v i) := by
  have he := qf_sum hm univ v
  rw [hv,qf_scale,card_univ,Fintype.card_fin] at he
  have hn : 0 < (n:ℝ) := by exact_mod_cast T.hn
  apply le_of_mul_le_mul_left _ hn
  linarith only [mul_le_mul_of_nonneg_right T.ori (qf_pos hm u),
    mul_le_mul_of_nonneg_left he (sub_nonneg.mpr (T.bf.trans T.fm))]

lemma singleton (hm : M.PosSemidef) (hv : ∑ i, v i = T.r • u) (j : Fin n) :
    T.b * qf M (v j) ≤ (T.z - T.a) * qf M u +
      (T.m + T.f - T.b) * ∑ i ∈ univ.erase j, qf M (v i) := by
  have he := qf_sum hm (univ.erase j) v
  rw [sum_erase_eq_sub (mem_univ j),hv,card_erase_of_mem (mem_univ j),card_univ,
    Fintype.card_fin,Nat.cast_sub T.hn,Nat.cast_one] at he
  have hc : 0 ≤ T.c := by
    rcases T.sing with h|h
    · exact T.hb.le.trans h.1.le
    · exact T.hb.le.trans_eq h.1
  have ht : T.b * qf M (v j) ≤ (T.z-T.a)*qf M u + T.c*qf M (T.r • u-v j) := by
    rcases T.sing with h|h
    · exact singled_out hm _ _ h.1 h.2
    · rw [h.2,qf_split,h.1]
      linarith only [mul_nonneg (sub_nonneg.mpr T.za) (qf_pos hm u)]
  rw [← T.coeff,mul_assoc]
  exact ht.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left he hc))

lemma dual (hm : M.PosSemidef) (hv : ∑ i, v i = T.r • u) (y : W n) :
    T.a * qf M u + T.b * ∑ i, qf M (v i) ≤
      T.fp y (qf M u) + ∑ i, T.loss i y (qf M (v i)) := by
  by_cases hy : y = zeroWord n
  · rw [hy]
    simpa only [loss_zero,← Finset.mul_sum,fp,zeroWord,ne_eq,not_true_eq_false,
      ite_false,mul_zero,sum_const_zero,zero_add] using T.origin hm hv
  have h0 := T.fp_le hy (qf_pos hm u)
  by_cases h : ∃ j, y = hot j
  · obtain ⟨j,rfl⟩ := h
    have h1 := sum_le_sum (s := univ.erase j) fun i hi =>
      T.loss_hot (mem_erase.mp hi).1 (qf_pos hm (v i))
    rw [← Finset.mul_sum] at h1
    have h2 : 0 ≤ T.loss j (hot j) (qf M (v j)) :=
      sum_nonneg fun k _ => T.loss_pos j _ (qf_pos hm _) k
    rw [← add_sum_erase _ _ (mem_univ j),← add_sum_erase univ (fun i =>
      T.loss i (hot j) (qf M (v i))) (mem_univ j)]
    linarith only [T.singleton hm hv j,h0,h1,h2]
  · rw [Finset.mul_sum]
    exact add_le_add ((mul_le_mul_of_nonneg_right T.za (qf_pos hm u)).trans h0)
      (sum_le_sum fun i _ => T.loss_le i (fun he => h ⟨i,he⟩) (qf_pos hm (v i)))

end Cert
end C24.Frontier.Cone
end
