import FrontierB.MultiCopy

/-! Whole-word decoding from `k` coherent copies. The lower bound stores the
word after independent bit flips; the upper bound compares the pretty-good
measurement with a soft vote over separate tests on the copies. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24
variable {D E F : Type} {k n m : ℕ} {p q a : ℝ}

/-- Likelihood of `l` wrong answers among `k` independent tests of success `p`. -/
def copyLike (k : ℕ) (p : ℝ) (l : ℕ) : ℝ := p^(k-l)*(1-p)^l
/-- Likelihood of the same answers under the opposite bit. -/
def copyFlip (k : ℕ) (p : ℝ) (l : ℕ) : ℝ := p^l*(1-p)^(k-l)

/-- Error of the majority of `k` classical samples with fair ties. -/
def copyError (k : ℕ) (p : ℝ) : ℝ :=
  1/2*∑ l ∈ range (k+1), (k.choose l:ℝ)*min (copyLike k p l) (copyFlip k p l)

/-- Error of the randomized vote drawn from the posterior. -/
def copyCollision (k : ℕ) (p : ℝ) : ℝ :=
  ∑ l ∈ range (k+1), (k.choose l:ℝ)*
    (copyLike k p l*copyFlip k p l/(copyLike k p l+copyFlip k p l))

/-- Some `(n,m,p)` code forces word error at least `t` on every joint test of `k` copies. -/
def multiWordObstruction (k n m : ℕ) (p t : ℝ) : Prop :=
  ∃ ρ : W n → Op (W m), IsQRAC n m p ρ ∧
    ∀ Q, IsPOVM Q → ∃ x, t ≤ wordError Q (multiCopy k ρ) x

/-- The minimax whole-word error of `k` coherent copies, maximized over codes. -/
def worstMultiWordError (k n m : ℕ) (p : ℝ) : ℝ := sSup {t | multiWordObstruction k n m p t}

namespace FrontierB.Copies

/-! ### Products over registers -/

/-- One operator per register. -/
def many (B : Fin k → Bank D E) : Bank (Fin k → D) (Fin k → E) :=
  Matrix.of fun a b => ∏ c, B c (a c) (b c)

lemma tensor_many (A : Op D) : tensorCopy k A = many fun _ => A := rfl

lemma many_mul [Fintype E] (A : Fin k → Bank D E) (B : Fin k → Bank E F) :
    many A * many B = many fun c => A c * B c := by
  classical
  ext a b
  simp only [many,Matrix.of_apply,Matrix.mul_apply,← prod_mul_distrib]
  rw [Finset.prod_univ_sum,Fintype.piFinset_univ]

lemma many_adj (A : Fin k → Bank D E) : (many A)ᴴ = many fun c => (A c)ᴴ := by
  ext a b
  simp [many,conjTranspose_apply,star_prod]

lemma many_trace [Fintype D] (A : Fin k → Op D) : (many A).trace = ∏ c, (A c).trace := by
  classical
  simp only [trace,diag_apply,many,Matrix.of_apply]
  rw [Finset.prod_univ_sum,Fintype.piFinset_univ]

lemma many_one [DecidableEq D] : many (fun _ : Fin k => (1 : Op D)) = 1 := by
  ext a b
  rw [many,Matrix.of_apply,Matrix.one_apply]
  by_cases h : a = b
  · subst h; simp
  · obtain ⟨c,hc⟩ := Function.ne_iff.mp h
    rw [ite_eq_right h]
    exact prod_eq_zero (mem_univ c) (by rw [Matrix.one_apply,ite_eq_right hc])

lemma many_lift [Fintype D] [Fintype E] (U : Bank E D) (A : Op D) :
    tensorCopy k (liftR U A) = liftR (many fun _ => U) (tensorCopy k A) := by
  rw [tensor_many,tensor_many,liftR,liftR,many_mul,many_adj,many_mul]

lemma many_iso [Fintype D] [Fintype E] [DecidableEq D] {U : Bank E D} (h : Uᴴ*U = 1) :
    (many fun _ : Fin k => U)ᴴ * (many fun _ : Fin k => U) = 1 := by
  rw [many_adj,many_mul,h,many_one]

/-! ### Vote counts -/

/-- Number of ones. -/
def ones (o : W k) : ℕ := (univ.filter fun c => o c = true).card

lemma sum_ones (φ : ℕ → ℝ) :
    ∑ o : W k, φ (ones o) = ∑ l ∈ range (k+1), (k.choose l:ℝ)*φ l := by
  let e : W k ≃ Finset (Fin k) := ⟨fun o => univ.filter fun c => o c = true,
    fun s c => decide (c ∈ s),fun o => by funext c; simp,fun s => by ext c; simp⟩
  have h := Finset.sum_powerset_apply_card φ (x := (univ : Finset (Fin k)))
  rw [powerset_univ,card_univ,Fintype.card_fin] at h
  simp only [nsmul_eq_mul] at h
  rw [← h,← e.sum_comp]
  rfl

lemma prod_ones (a b : ℝ) (o : W k) :
    ∏ c, (if o c = true then b else a) = a^(k-ones o)*b^(ones o) := by
  rw [prod_ite,prod_const,prod_const,mul_comm]
  congr 2
  rw [filter_not,card_sdiff_of_subset (filter_subset _ _),card_univ,Fintype.card_fin]; rfl

lemma ones_le (o : W k) : ones o ≤ k :=
  (card_filter_le _ _).trans_eq (by rw [card_univ,Fintype.card_fin])

/-- Expected value of a function of the number of wrong answers. -/
noncomputable def vote : ℕ → (ℕ → ℝ) → ℝ → ℝ
  | 0,φ,_ => φ 0
  | k+1,φ,a => a*vote k φ a+(1-a)*vote k (fun l => φ (l+1)) a

lemma vote_sum (φ : ℕ → ℝ) (a : ℝ) :
    ∑ o : W k, φ (ones o)*∏ c, (if o c = true then 1-a else a) = vote k φ a := by
  induction k generalizing φ with
  | zero => simp [vote,ones]
  | succ k ih =>
    have h0 (o : W k) : ones (Fin.cons false o : W (k+1)) = ones o := by
      unfold ones
      rw [card_filter,card_filter,Fin.sum_univ_succ]
      simp
    have h1 (o : W k) : ones (Fin.cons true o : W (k+1)) = ones o+1 := by
      unfold ones
      rw [card_filter,card_filter,Fin.sum_univ_succ]
      simp [add_comm]
    rw [vote,← ih,← ih,← (Fin.consEquiv fun _ => Bool).sum_comp,Fintype.sum_prod_type,
      Fintype.sum_bool,Finset.mul_sum,Finset.mul_sum,add_comm]
    congr 1
    · refine sum_congr rfl fun o _ => ?_
      change φ (ones (Fin.cons false o : W (k+1)))*_ = _
      rw [h0,Fin.prod_univ_succ]
      simp [Fin.consEquiv]; ring
    · refine sum_congr rfl fun o _ => ?_
      change φ (ones (Fin.cons true o : W (k+1)))*_ = _
      rw [h1,Fin.prod_univ_succ]
      simp [Fin.consEquiv]; ring

lemma vote_le {φ ψ : ℕ → ℝ} (h : ∀ l ≤ k, φ l ≤ ψ l) (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    vote k φ a ≤ vote k ψ a := by
  rw [← vote_sum,← vote_sum]
  refine sum_le_sum fun o _ => mul_le_mul_of_nonneg_right (h _ (ones_le o))
    (prod_nonneg fun c _ => ?_)
  split_ifs <;> linarith

/-- Better tests make decreasing payoffs larger. -/
lemma vote_mono {φ : ℕ → ℝ} (h : ∀ l < k, φ (l+1) ≤ φ l) (h0 : 0 ≤ p) (hpa : p ≤ a) (h1 : a ≤ 1) :
    vote k φ p ≤ vote k φ a := by
  induction k generalizing φ with
  | zero => exact le_rfl
  | succ k ih =>
    have e1 := ih (φ := φ) fun l hl => h l (hl.trans (Nat.lt_succ_self k))
    have e2 := ih (φ := fun l => φ (l+1)) fun l hl => h (l+1) (Nat.succ_lt_succ hl)
    have e3 : vote k (fun l => φ (l+1)) p ≤ vote k φ p :=
      vote_le (fun l hl => h l (Nat.lt_succ_of_le hl)) h0 (hpa.trans h1)
    have e4 := mul_le_mul_of_nonneg_left e1 (h0.trans hpa)
    have e5 := mul_le_mul_of_nonneg_left e2 (sub_nonneg.mpr h1)
    have e6 := mul_nonneg (sub_nonneg.mpr hpa) (sub_nonneg.mpr e3)
    rw [vote,vote]
    linarith only [e4,e5,e6]

lemma vote_eq (φ : ℕ → ℝ) (p : ℝ) :
    vote k φ p = ∑ l ∈ range (k+1), (k.choose l:ℝ)*(copyLike k p l*φ l) := by
  rw [← vote_sum,← sum_ones fun l => copyLike k p l*φ l]
  exact sum_congr rfl fun o _ => by rw [prod_ones,copyLike,mul_comm]

lemma vote_one (a : ℝ) : vote k (fun _ => 1) a = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [vote]; simp only [ih]; ring

lemma like_total (p : ℝ) : ∑ l ∈ range (k+1), (k.choose l:ℝ)*copyLike k p l = 1 := by
  have := vote_eq (k := k) (fun _ => 1) p
  rw [vote_one] at this
  simpa using this.symm

lemma like_reverse {l : ℕ} (hl : l ≤ k) : copyLike k p (k-l) = copyFlip k p l := by
  rw [copyLike,copyFlip,Nat.sub_sub_self hl]
lemma flip_reverse {l : ℕ} (hl : l ≤ k) : copyFlip k p (k-l) = copyLike k p l := by
  rw [copyLike,copyFlip,Nat.sub_sub_self hl]

lemma sum_reverse (φ : ℕ → ℝ) : ∑ l ∈ range (k+1), (k.choose l:ℝ)*φ (k-l) =
    ∑ l ∈ range (k+1), (k.choose l:ℝ)*φ l := by
  rw [← sum_range_reflect (fun l => (k.choose l:ℝ)*φ l)]
  refine sum_congr rfl fun l hl => ?_
  have hl' : l ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hl)
  rw [show k+1-1-l = k-l by omega,Nat.choose_symm hl']

lemma flip_total (p : ℝ) : ∑ l ∈ range (k+1), (k.choose l:ℝ)*copyFlip k p l = 1 := by
  rw [← like_total (k := k) p,← sum_reverse]
  exact sum_congr rfl fun l hl => by
    rw [flip_reverse (Nat.lt_succ_iff.mp (mem_range.mp hl))]

/-- Posterior mean of the sign after `l` wrong answers. -/
def soft (k : ℕ) (p : ℝ) (l : ℕ) : ℝ :=
  (copyLike k p l-copyFlip k p l)/(copyLike k p l+copyFlip k p l)

lemma like_nonneg (h0 : 0 ≤ p) (h1 : p ≤ 1) (l : ℕ) : 0 ≤ copyLike k p l :=
  mul_nonneg (pow_nonneg h0 _) (pow_nonneg (sub_nonneg.mpr h1) _)
lemma flip_nonneg (h0 : 0 ≤ p) (h1 : p ≤ 1) (l : ℕ) : 0 ≤ copyFlip k p l :=
  mul_nonneg (pow_nonneg h0 _) (pow_nonneg (sub_nonneg.mpr h1) _)

lemma soft_reverse {l : ℕ} (hl : l ≤ k) : soft k p (k-l) = -soft k p l := by
  rw [soft,soft,like_reverse hl,flip_reverse hl,← neg_div,neg_sub,add_comm]

lemma soft_le (h0 : 0 ≤ p) (h1 : p ≤ 1) (l : ℕ) : soft k p l ≤ 1 :=
  div_le_one_of_le₀ (by linarith only [flip_nonneg (k := k) h0 h1 l])
    (add_nonneg (like_nonneg h0 h1 l) (flip_nonneg h0 h1 l))

lemma soft_step (h2 : 1/2 ≤ p) (h1 : p ≤ 1) {l : ℕ} (hl : l < k) :
    soft k p (l+1) ≤ soft k p l := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_lt hl
  have e1 : copyLike (l+r+1) p l = p^(r+1)*(1-p)^l := by
    rw [copyLike,show l+r+1-l = r+1 by omega]
  have e2 : copyFlip (l+r+1) p l = p^l*(1-p)^(r+1) := by
    rw [copyFlip,show l+r+1-l = r+1 by omega]
  have e3 : copyLike (l+r+1) p (l+1) = p^r*(1-p)^(l+1) := by
    rw [copyLike,show l+r+1-(l+1) = r by omega]
  have e4 : copyFlip (l+r+1) p (l+1) = p^(l+1)*(1-p)^r := by
    rw [copyFlip,show l+r+1-(l+1) = r by omega]
  have hp : 0 < p := by linarith
  rcases h1.eq_or_lt with rfl | h1
  · rw [soft,soft,e1,e2,e3,e4]
    rcases l with _ | l <;> rcases r with _ | r <;> norm_num
  · have hq : 0 < 1-p := by linarith
    rw [soft,soft,e1,e2,e3,e4,div_le_div_iff₀ (by positivity) (by positivity)]
    have hh : (1-p)^2 ≤ p^2 := pow_le_pow_left₀ hq.le (by linarith) 2
    have h3 : 0 ≤ p^r*(1-p)^r*(p^l*(1-p)^l)*(p^2-(1-p)^2) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hh)
    simp only [pow_succ] at h3 ⊢
    linarith only [h3]

/-- Mean payoff of the soft vote at the guaranteed success. -/
lemma soft_mean (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    vote k (fun l => 2*soft k p l-soft k p l^2) p = 1-2*copyCollision k p := by
  have e1 : ∑ l ∈ range (k+1), (k.choose l:ℝ)*(copyLike k p l*(1-soft k p l)^2) =
      ∑ l ∈ range (k+1), (k.choose l:ℝ)*(copyFlip k p l*(1+soft k p l)^2) := by
    rw [← sum_reverse]
    refine sum_congr rfl fun l hl => ?_
    have hl' := Nat.lt_succ_iff.mp (mem_range.mp hl)
    rw [like_reverse hl',soft_reverse hl',sub_neg_eq_add]
  have e2 (l : ℕ) : copyLike k p l*(1-soft k p l)^2+copyFlip k p l*(1+soft k p l)^2 =
      4*(copyLike k p l*copyFlip k p l/(copyLike k p l+copyFlip k p l)) := by
    have hu := like_nonneg (k := k) h0 h1 l
    have hv := flip_nonneg (k := k) h0 h1 l
    unfold soft
    generalize copyLike k p l = u at *
    generalize copyFlip k p l = v at *
    rcases (add_nonneg hu hv).eq_or_lt with h | h
    · have hu' : u = 0 := by linarith
      have hv' : v = 0 := by linarith
      subst hu'; subst hv'; norm_num
    · field_simp; ring
  have e3 : ∑ l ∈ range (k+1), (k.choose l:ℝ)*(copyLike k p l*(1-soft k p l)^2) =
      2*copyCollision k p := by
    have h : 2*∑ l ∈ range (k+1), (k.choose l:ℝ)*(copyLike k p l*(1-soft k p l)^2) =
        4*copyCollision k p := by
      rw [two_mul]
      nth_rewrite 2 [e1]
      rw [← sum_add_distrib,copyCollision,Finset.mul_sum]
      exact sum_congr rfl fun l _ => by rw [← mul_add,e2]; ring
    linarith only [h]
  rw [vote_eq,← e3]
  have h := like_total (k := k) p
  rw [eq_sub_iff_add_eq,← sum_add_distrib]
  exact (sum_congr rfl fun l _ => by ring).trans h

end FrontierB.Copies
end C24
end
