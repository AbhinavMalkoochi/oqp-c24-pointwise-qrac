import FrontierB.WordPGM

/-! Whole-word decoding. `wordError` is the probability of missing at least one
bit; `worstWordError n m p` is the largest error that some `(n,m,p)` code
forces on every joint measurement. Four elementary bounds hold for every
code, and finite minimax turns each prior-average statement into one
measurement that works for every word. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24

/-- The probability that a word test misses the word `x`. -/
def wordError {n : ℕ} {D : Type} [Fintype D] (Q ρ : W n → Op D) (x : W n) : ℝ :=
  1 - (Q x * ρ x).trace.re

/-- Some `(n,m,p)` code forces word error at least `t` on every joint test. -/
def wordObstruction (n m : ℕ) (p t : ℝ) : Prop :=
  ∃ ρ : W n → Op (W m), IsQRAC n m p ρ ∧ ∀ Q, IsPOVM Q → ∃ x, t ≤ wordError Q ρ x

/-- The minimax whole-word error, maximized over all `(n,m,p)` codes. -/
def worstWordError (n m : ℕ) (p : ℝ) : ℝ := sSup {t | wordObstruction n m p t}

/-- The four-piece universal bound as a function of `n p (1-p)`. -/
def wordEnvelope (s : ℝ) : ℝ := min (2*s) (min (1/4+s) (min ((1+s)/2) 1))

namespace FrontierB.Word
variable {D : Type} [Fintype D] [DecidableEq D] {n m : ℕ} {p t : ℝ}

/-- Word success as a linear function of the test. -/
def hits (R : W n → Op D) : Test (W n) D →ₗ[ℝ] (W n → ℝ) where
  toFun M x := pr M R x x
  map_add' M N := by
    funext x
    simp only [pr,Pi.add_apply,add_mul,trace_add,Complex.add_re]
  map_smul' a M := by
    funext x
    simp only [pr,Pi.smul_apply,Matrix.smul_mul,trace_smul,Complex.smul_re,smul_eq_mul,
      RingHom.id_apply]

/-- A guarantee for every prior gives one test for every word. -/
lemma word_minimax (R : W n → Op D)
    (h : ∀ w : W n → ℝ, (∀ x, 0 ≤ w x) → ∃ Q, IsPOVM Q ∧
      (1-t)*(∑ x, w x) ≤ ∑ x, w x * pr Q R x x) :
    ∃ Q, IsPOVM Q ∧ ∀ x, wordError Q R x ≤ t := by
  obtain ⟨Q,hQ,hq⟩ := povm_minimax (hits R) (fun _ => 1-t) (fun w hw => by
    obtain ⟨Q,hQ,hq⟩ := h w hw
    exact ⟨Q,hQ,by rw [← sum_mul,mul_comm]; exact hq⟩)
  refine ⟨Q,hQ,fun x => ?_⟩
  have hx : 1-t ≤ (Q x * R x).trace.re := hq x
  rw [wordError]
  linarith only [hx]

lemma dist_one {x y : W n} (h : y ≠ x) : (1:ℝ) ≤ hammingDist y x := by
  exact_mod_cast hammingDist_pos.mpr h

lemma dist_two (x y : W n) :
    3/2+1/2*(psign x*psign y)-(if y=x then 2 else 0) ≤ (hammingDist y x:ℝ) := by
  split_ifs with h
  · subst y; rw [parity_self,hammingDist_self]; norm_num
  rcases parity_or x with hx | hx <;> rcases parity_or y with hy | hy
  · have h2 : (2:ℝ) ≤ hammingDist y x := by exact_mod_cast even_dist (hy.trans hx.symm) h
    rw [hx,hy]; linarith only [h2]
  · have h1 := dist_one h
    rw [hx,hy]; linarith only [h1]
  · have h1 := dist_one h
    rw [hx,hy]; linarith only [h1]
  · have h2 : (2:ℝ) ≤ hammingDist y x := by exact_mod_cast even_dist (hy.trans hx.symm) h
    rw [hx,hy]; linarith only [h2]

variable {ρ : W n → Op (W m)} (hρ : IsQRAC n m p ρ) (hp : 1/2 ≤ p)
include hρ hp

/-- The first two bounds come from the same measurement. -/
lemma prior_word (w : W n → ℝ) (hw : ∀ x, 0 ≤ w x) :
    ∃ Q, IsPOVM Q ∧ (1-2*(n*p*(1-p)))*(∑ x, w x) ≤ ∑ x, w x * pr Q ρ x x ∧
      (1-(1/4+n*p*(1-p)))*(∑ x, w x) ≤ ∑ x, w x * pr Q ρ x x := by
  obtain ⟨Q,hQ,_,hq,hd⟩ := prior_test hρ hp w hw
  have h0 (x y) := pr_nonneg hQ (hρ.density x).1 y
  have h1 (x) := pr_sum hQ (hρ.density x).2
  refine ⟨Q,hQ,?_,?_⟩
  · have h : ∑ x, w x * (1-pr Q ρ x x) ≤
        ∑ x, w x * ∑ y, (hammingDist y x:ℝ) * pr Q ρ x y := by
      refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hw x)
      rw [← h1 x,← sum_erase_eq_sub (mem_univ x)]
      exact (sum_le_sum fun y hy =>
        le_mul_of_one_le_left (h0 x y) (dist_one (ne_of_mem_erase hy))).trans
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ =>
          mul_nonneg (Nat.cast_nonneg _) (h0 x y))
    simp only [mul_sub,mul_one,sum_sub_distrib] at h
    linarith only [h,hd]
  · have h : ∑ x, w x * (3/2+1/2*(∑ y, psign x*psign y*pr Q ρ x y)-2*pr Q ρ x x) ≤
        ∑ x, w x * ∑ y, (hammingDist y x:ℝ) * pr Q ρ x y := by
      refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hw x)
      have e : 3/2+1/2*(∑ y, psign x*psign y*pr Q ρ x y)-2*pr Q ρ x x =
          ∑ y, (3/2+1/2*(psign x*psign y)-(if y=x then 2 else 0))*pr Q ρ x y := by
        simp only [sub_mul,add_mul,sum_sub_distrib,sum_add_distrib,← Finset.mul_sum,h1,ite_mul,
          zero_mul,sum_ite_eq',mem_univ,ite_true,mul_assoc]
        ring
      rw [e]
      exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (dist_two x y) (h0 x y)
    have e : ∑ x, w x * (3/2+1/2*(∑ y, psign x*psign y*pr Q ρ x y)-2*pr Q ρ x x) =
        3/2*(∑ x, w x) + 1/2*(∑ x, w x*∑ y, psign x*psign y*pr Q ρ x y) -
          2*∑ x, w x * pr Q ρ x x := by
      rw [Finset.mul_sum _ _ (3/2:ℝ),Finset.mul_sum _ _ (1/2:ℝ),Finset.mul_sum _ _ (2:ℝ),
        ← sum_add_distrib,← sum_sub_distrib]
      exact sum_congr rfl fun x _ => by ring
    rw [e] at h
    linarith only [h,hq,hd]

/-- A prior on one parity class loses at most half as much. -/
lemma class_word (w : W n → ℝ) (hw : ∀ x, 0 ≤ w x) (s : ℝ)
    (hs : ∀ x, psign x ≠ s → w x = 0) :
    ∃ Q, IsPOVM Q ∧ (1-n*p*(1-p))*(∑ x, w x) ≤ ∑ x, w x * pr Q ρ x x := by
  obtain ⟨Q,hQ,hy,_,hd⟩ := prior_test hρ hp w hw
  have h0 (x y) := pr_nonneg hQ (hρ.density x).1 y
  refine ⟨Q,hQ,?_⟩
  have h : ∑ x, w x * (2*(1-pr Q ρ x x)) ≤
      ∑ x, w x * ∑ y, (hammingDist y x:ℝ) * pr Q ρ x y := by
    refine sum_le_sum fun x _ => ?_
    by_cases hx : w x = 0
    · rw [hx,zero_mul,zero_mul]
    have hx' : psign x = s := by_contra fun h => hx (hs x h)
    refine mul_le_mul_of_nonneg_left ?_ (hw x)
    rw [← pr_sum hQ (hρ.density x).2,← sum_erase_eq_sub (mem_univ x),Finset.mul_sum]
    refine (sum_le_sum fun y hy' => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ =>
        mul_nonneg (Nat.cast_nonneg _) (h0 x y))
    by_cases hp' : psign y = s
    · have h2 : (2:ℝ) ≤ hammingDist y x := by
        exact_mod_cast even_dist (hp'.trans hx'.symm) (ne_of_mem_erase hy')
      exact mul_le_mul_of_nonneg_right h2 (h0 x y)
    · have hz := hy x y
      rw [hs y hp',zero_mul] at hz
      rw [(mul_eq_zero.mp hz).resolve_left hx,mul_zero,mul_zero]
  simp only [mul_sub,mul_one,sum_sub_distrib,← Finset.mul_sum,← sum_mul,mul_left_comm (w _) 2] at h
  linarith only [h,hd]

/-- A fair guess of the parity gives the third bound. -/
lemma coin_word (w : W n → ℝ) (hw : ∀ x, 0 ≤ w x) :
    ∃ Q, IsPOVM Q ∧ (1-(1+n*p*(1-p))/2)*(∑ x, w x) ≤ ∑ x, w x * pr Q ρ x x := by
  classical
  let v (s : ℝ) (x : W n) := if psign x = s then w x else 0
  have hv (s x) : 0 ≤ v s x := by unfold v; split; exacts [hw x,le_rfl]
  have hv' (s x) (h : psign x ≠ s) : v s x = 0 := ite_eq_right h
  obtain ⟨Q,hQ,hq⟩ := class_word hρ hp (v 1) (hv 1) 1 (hv' 1)
  obtain ⟨N,hN,hn⟩ := class_word hρ hp (v (-1)) (hv _) (-1) (hv' _)
  have hvw (x) : v 1 x + v (-1) x = w x := by
    unfold v
    rcases parity_or x with h | h <;> rw [h] <;> norm_num
  have hle (s x) : v s x ≤ w x := by unfold v; split; exacts [le_rfl,hw x]
  refine ⟨_,povm_convex hQ hN (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num),?_⟩
  have e (x) : pr ((1/2:ℝ) • Q + (1/2:ℝ) • N) ρ x x = 1/2*pr Q ρ x x+1/2*pr N ρ x x := by
    simp only [pr,Pi.add_apply,Pi.smul_apply,add_mul,Matrix.smul_mul,trace_add,trace_smul,
      Complex.add_re,Complex.smul_re,smul_eq_mul]
  have h1 : ∑ x, (1/2*(v 1 x*pr Q ρ x x)+1/2*(v (-1) x*pr N ρ x x)) ≤
      ∑ x, w x * pr ((1/2:ℝ) • Q + (1/2:ℝ) • N) ρ x x := by
    refine sum_le_sum fun x _ => ?_
    rw [e]
    linarith only [mul_le_mul_of_nonneg_right (hle 1 x) (pr_nonneg hQ (hρ.density x).1 x),
      mul_le_mul_of_nonneg_right (hle (-1) x) (pr_nonneg hN (hρ.density x).1 x)]
  rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at h1
  have h2 : ∑ x, w x = ∑ x, v 1 x + ∑ x, v (-1) x := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun x _ => (hvw x).symm
  rw [h2]
  linarith only [h1,hq,hn]

end FrontierB.Word
open FrontierB.Word
variable {n m : ℕ} {p : ℝ}

/-- Every `(n,m,p)` code has one joint measurement whose word error is within
the four-piece envelope at every word. -/
theorem universal_word_error_upper {ρ : W n → Op (W m)} (hp : 1/2 ≤ p) (hρ : IsQRAC n m p ρ) :
    ∃ Q, IsPOVM Q ∧ ∀ x, wordError Q ρ x ≤
      min (2*n*p*(1-p)) (min (1/4+n*p*(1-p)) (min ((1+n*p*(1-p))/2) 1)) := by
  have h1 : ∃ Q, IsPOVM Q ∧ ∀ x, wordError Q ρ x ≤ 2*n*p*(1-p) :=
    word_minimax ρ fun w hw => by
      obtain ⟨Q,hQ,h,_⟩ := prior_word hρ hp w hw
      exact ⟨Q,hQ,by linarith only [h]⟩
  have h2 : ∃ Q, IsPOVM Q ∧ ∀ x, wordError Q ρ x ≤ 1/4+n*p*(1-p) :=
    word_minimax ρ fun w hw => by
      obtain ⟨Q,hQ,_,h⟩ := prior_word hρ hp w hw
      exact ⟨Q,hQ,h⟩
  have h3 : ∃ Q, IsPOVM Q ∧ ∀ x, wordError Q ρ x ≤ (1+n*p*(1-p))/2 :=
    word_minimax ρ (coin_word hρ hp)
  have h4 : ∃ Q, IsPOVM Q ∧ ∀ x, wordError Q ρ x ≤ 1 :=
    ⟨_,fair_povm,fun x => sub_le_self _ (pr_nonneg fair_povm (hρ.density x).1 x)⟩
  rcases min_choice (2*n*p*(1-p)) (min (1/4+n*p*(1-p)) (min ((1+n*p*(1-p))/2) 1)) with h | h
  · rwa [h]
  rw [h]
  rcases min_choice (1/4+n*p*(1-p)) (min ((1+n*p*(1-p))/2) 1) with h | h
  · rwa [h]
  rw [h]
  rcases min_choice ((1+n*p*(1-p))/2) 1 with h | h <;> rwa [h]

lemma wordObstruction_le {t : ℝ} (hp : 1/2 ≤ p) (h : wordObstruction n m p t) :
    t ≤ wordEnvelope (n*p*(1-p)) := by
  obtain ⟨ρ,hρ,hQ⟩ := h
  obtain ⟨Q,h,hq⟩ := universal_word_error_upper hp hρ
  obtain ⟨x,hx⟩ := hQ Q h
  refine hx.trans ((hq x).trans_eq ?_)
  rw [wordEnvelope,show 2*(n:ℝ)*p*(1-p) = 2*(n*p*(1-p)) by ring]

lemma wordObstruction_lower {t : ℝ} (hp : 1/2 ≤ p) (h : wordObstruction n m p t) :
    t ≤ worstWordError n m p :=
  le_csSup ⟨_,fun _ => wordObstruction_le hp⟩ h

theorem worstWordError_le (hp : 1/2 ≤ p) (hp1 : p ≤ 1) :
    worstWordError n m p ≤ wordEnvelope (n*p*(1-p)) := by
  refine Real.sSup_le (fun _ => wordObstruction_le hp) ?_
  have h : 0 ≤ (n:ℝ)*p*(1-p) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (by linarith)
  unfold wordEnvelope
  refine le_min (by linarith) (le_min (by linarith) (le_min (by linarith) zero_le_one))

end C24
end
