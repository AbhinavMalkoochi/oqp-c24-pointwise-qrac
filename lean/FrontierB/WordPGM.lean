import Wave2.Hamming
import FrontierB.RankEndpoint

/-! The pretty-good measurement for an arbitrary finite prior, with the three
facts used for whole words: its joint outcome law is symmetric, its parity
correlation is nonnegative, and its mean Hamming distance is at most
`2np(1-p)`. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24
namespace FrontierB.Word
variable {D : Type} [Fintype D] [DecidableEq D] {n m : ℕ} {p b : ℝ}

/-- Probability that the word test `Q` answers `y` on input `x`. -/
def pr (Q R : W n → Op D) (x y : W n) : ℝ := (Q y * R x).trace.re

/-- The sign of the parity of a word. -/
def psign (x : W n) : ℝ := ∏ i, sgn (x i)

lemma parity_mul (x y : W n) : psign x * psign y = (-1)^(hammingDist y x) := by
  unfold psign hammingDist
  rw [← prod_mul_distrib,← prod_const,prod_filter]
  refine prod_congr rfl fun i _ => ?_
  cases x i <;> cases y i <;> simp

lemma parity_self (x : W n) : psign x * psign x = 1 := by
  rw [parity_mul,hammingDist_self,pow_zero]

lemma parity_or (x : W n) : psign x = 1 ∨ psign x = -1 :=
  mul_self_eq_one_iff.mp (parity_self x)

omit [DecidableEq D] in
lemma errors_dist (Q R : W n → Op D) (x : W n) :
    ∑ i, bitError Q R x i = ∑ y, (hammingDist y x:ℝ) * pr Q R x y := by
  simp only [bitError]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  rfl

lemma pr_nonneg {Q R : W n → Op D} (hQ : IsPOVM Q) {x : W n} (hr : (R x).PosSemidef) (y : W n) :
    0 ≤ pr Q R x y := trace_mul_nonneg (hQ.posSemidef y) hr

lemma pr_sum {Q R : W n → Op D} (hQ : IsPOVM Q) {x : W n} (hr : (R x).trace = 1) :
    ∑ y, pr Q R x y = 1 := sum_trace_mul hQ.sum_eq_one hr

/-- The pretty-good measurement together with the square root that produces it. -/
lemma pgm {A : Fin n → Op D} {R : W n → Op D} (h : Reflections A R b) (hb : 0 ≤ b)
    (w : W n → ℝ) (hw : ∀ x, 0 ≤ w x) :
    ∃ (H : Op D) (M : Test (W n) D), H.PosSemidef ∧ IsPOVM M ∧
      (∀ x, H * M x * H = w x • R x) ∧
      ∀ i, b^2 * (∑ x, w x) ≤ ∑ x, w x * score x i M (R x) := by
  let U (x : W n) := w x • R x
  obtain ⟨H,hH,h2,M,hM,hm⟩ := pretty_good (U := U) (fun x => (h.density x).1.smul (hw x))
  have tr : (H*H).trace.re = ∑ x, w x := by
    rw [h2,trace_sum,Complex.re_sum]
    exact sum_congr rfl fun x _ => by
      simp only [U,trace_smul,(h.density x).2,Complex.smul_re,smul_eq_mul,Complex.one_re,mul_one]
  refine ⟨H,M,hH,hM,hm,fun i => ?_⟩
  have he : H * marginal M i * H = marginal U i := by
    rw [marginal,pay_sandwich]
    simp only [hm,marginal]
  have hx : b * (∑ x, w x) ≤ (A i * marginal U i).trace.re := by
    unfold U
    rw [moment,Finset.mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [mul_comm b]
    exact mul_le_mul_of_nonneg_left (h.bound i x) (hw x)
  have hi := pgm_inequality (h.herm i) (h.square i)
    (show (marginal M i).IsHermitian from pay_herm (fun y => (hM.posSemidef y).isHermitian) _)
    hH b
  rw [he,tr] at hi
  have hl : b^2 * (∑ x, w x) ≤ (marginal M i * marginal U i).trace.re := by
    linarith only [hi,mul_le_mul_of_nonneg_left hx hb]
  unfold U at hl
  rw [moment] at hl
  exact hl

omit [DecidableEq D] in
lemma pgm_symm {R M : W n → Op D} {H : Op D} {w : W n → ℝ}
    (h : ∀ x, H * M x * H = w x • R x) (x y : W n) :
    w x * pr M R x y = w y * pr M R y x := by
  have e (x y : W n) : w x * pr M R x y = (M y * (H * M x * H)).trace.re := by
    rw [h,Matrix.mul_smul,trace_smul,Complex.smul_re,smul_eq_mul,pr]
  rw [e,e]
  congr 1
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,trace_mul_comm,← Matrix.mul_assoc,← Matrix.mul_assoc,
    trace_mul_comm]

lemma pgm_parity {R M : W n → Op D} {H : Op D} {w : W n → ℝ} (hH : H.PosSemidef)
    (hM : ∀ x, (M x).IsHermitian) (h : ∀ x, H * M x * H = w x • R x) :
    0 ≤ ∑ x, w x * ∑ y, psign x * psign y * pr M R x y := by
  let P := pay M psign
  have hp : P.IsHermitian := pay_herm hM psign
  have hq := trace_mul_nonneg (hH.mul_mul_conjTranspose_same P) hH
  rw [hp.eq] at hq
  have e : (P*H*P*H).trace.re = ∑ x, w x * ∑ y, psign x * psign y * pr M R x y := by
    have e1 : H*P*H = ∑ x, psign x • w x • R x := by
      rw [pay_sandwich,pay]; simp only [h]
    rw [show P*H*P*H = P*(H*P*H) by simp only [Matrix.mul_assoc],e1]
    simp only [Finset.mul_sum,Matrix.mul_smul,trace_sum,trace_smul,Complex.re_sum,Complex.smul_re,
      smul_eq_mul]
    refine sum_congr rfl fun x _ => ?_
    simp only [P,pay,Finset.sum_mul,Matrix.smul_mul,trace_sum,trace_smul,Complex.re_sum,
      Complex.smul_re,smul_eq_mul,Finset.mul_sum,pr]
    exact sum_congr rfl fun y _ => by ring
  rwa [e] at hq

/-- One measurement per prior, with symmetry, parity and distance control. -/
theorem prior_test {ρ : W n → Op (W m)} (hρ : IsQRAC n m p ρ) (hp : 1/2 ≤ p)
    (w : W n → ℝ) (hw : ∀ x, 0 ≤ w x) :
    ∃ Q, IsPOVM Q ∧ (∀ x y, w x * pr Q ρ x y = w y * pr Q ρ y x) ∧
      0 ≤ ∑ x, w x * ∑ y, psign x * psign y * pr Q ρ x y ∧
      ∑ x, w x * ∑ y, (hammingDist y x:ℝ) * pr Q ρ x y ≤ 2*n*p*(1-p) * ∑ x, w x := by
  obtain ⟨A,ha⟩ := hρ.reflections
  obtain ⟨H,M,hH,hM,hm,hs⟩ := pgm ha (by linarith) w hw
  let U := inc (Sum.inl : W m → W m ⊕ W m)
  have hu : Uᴴ * U = 1 := inc_iso Sum.inl_injective
  have hQ := hM.pull hu
  have e (x y) : pr (pull U M) ρ x y = pr M (fun x => liftR U (ρ x)) x y := by
    rw [pr,pr,pull_prob]
  refine ⟨_,hQ,fun x y => ?_,?_,?_⟩
  · rw [e,e]; exact pgm_symm hm x y
  · simp only [e]; exact pgm_parity hH (fun x => (hM.posSemidef x).isHermitian) hm
  · simp only [← errors_dist]
    have h := sum_le_sum (s := univ) fun i _ => hs i
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_comm] at h
    have e2 : ∑ x, ∑ i, w x * score x i M (liftR U (ρ x)) =
        n * ∑ x, w x - 2 * ∑ x, w x * ∑ i, bitError (pull U M) ρ x i := by
      rw [Finset.mul_sum,Finset.mul_sum,← sum_sub_distrib]
      refine sum_congr rfl fun x _ => ?_
      simp only [score_lift,score_bias hQ (hρ.density x).2,bias]
      rw [← Finset.mul_sum,sum_sub_distrib,← Finset.mul_sum,sum_const,card_univ,Fintype.card_fin,
        nsmul_eq_mul]
      ring
    rw [e2] at h
    linarith only [h]

/-- Total success of any word test is at most the dimension. -/
lemma success_le {Q R : W n → Op D} (hQ : IsPOVM Q)
    (hr : ∀ x, (R x).PosSemidef ∧ (R x).trace = 1) :
    ∑ x, pr Q R x x ≤ Fintype.card D := by
  calc
    _ ≤ ∑ x, (Q x).trace.re := sum_le_sum fun x _ =>
      Endpoint.overlap (hQ.posSemidef x) (hr x).1 (hr x).2
    _ = _ := by rw [← Complex.re_sum,← trace_sum,hQ.sum_eq_one,trace_one,Complex.natCast_re]

end FrontierB.Word
open FrontierB.Word

/-- A set of `M` words at pairwise distance at least `h` forces
`2h(1-2^m/M) ≤ n(1-b²)`, written without division. -/
theorem code_distance_bound {ρ : W n → Op (W m)} (hρ : IsQRAC n m p ρ) (hp : 1/2 ≤ p)
    (S : Finset (W n)) (h : ℕ) (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → h ≤ hammingDist x y) :
    2*h*((S.card:ℝ)-2^m) ≤ S.card*(n*(1-(2*p-1)^2)) := by
  classical
  let w (x : W n) : ℝ := if x ∈ S then 1 else 0
  have hw (x) : 0 ≤ w x := by unfold w; split <;> norm_num
  obtain ⟨Q,hQ,hs,_,hd⟩ := prior_test hρ hp w hw
  have hsum : ∑ x, w x = S.card := by simp [w]
  have h0 (x y) := pr_nonneg hQ (hρ.density x).1 y
  have hrow (x) (hx : x ∈ S) : (h:ℝ)*(1-pr Q ρ x x) ≤ ∑ y, (hammingDist y x:ℝ)*pr Q ρ x y := by
    have e : (h:ℝ)*(1-pr Q ρ x x) = ∑ y, (h:ℝ)*(if y=x then 0 else pr Q ρ x y) := by
      rw [← Finset.mul_sum,← pr_sum hQ (hρ.density x).2,
        ← sum_erase_eq_sub (mem_univ x),← filter_ne',sum_filter]
      simp only [ne_eq,ite_not]
    rw [e]
    refine sum_le_sum fun y _ => ?_
    split_ifs with hy
    · rw [mul_zero]; exact mul_nonneg (Nat.cast_nonneg _) (h0 _ _)
    · by_cases hy' : y ∈ S
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hS y hy' x hx hy) (h0 _ _)
      · have hz := hs x y
        simp only [w,hx,hy',ite_true,ite_false,one_mul,zero_mul] at hz
        rw [hz,mul_zero,mul_zero]
  have h1 : ∑ x, w x * ((h:ℝ)*(1-pr Q ρ x x)) ≤
      ∑ x, w x * ∑ y, (hammingDist y x:ℝ)*pr Q ρ x y := by
    refine sum_le_sum fun x _ => ?_
    by_cases hx : x ∈ S
    · exact mul_le_mul_of_nonneg_left (hrow x hx) (hw x)
    · simp [w,hx]
  have h2 : (h:ℝ)*(S.card-2^m) ≤ ∑ x, w x * ((h:ℝ)*(1-pr Q ρ x x)) := by
    have hc := success_le hQ hρ.density
    have hc' : ∑ x, w x * pr Q ρ x x ≤ 2^m := by
      refine (sum_le_sum fun x _ => ?_).trans (hc.trans_eq (by simp [W]))
      by_cases hx : x ∈ S <;> simp [w,hx,h0]
    have e : ∑ x, w x * ((h:ℝ)*(1-pr Q ρ x x)) = h*(∑ x, w x - ∑ x, w x * pr Q ρ x x) := by
      rw [← sum_sub_distrib,Finset.mul_sum]
      exact sum_congr rfl fun x _ => by ring
    rw [e,hsum]
    exact mul_le_mul_of_nonneg_left (by linarith only [hc']) (Nat.cast_nonneg _)
  rw [hsum] at hd
  linarith only [h1,h2,hd]

namespace FrontierB.Word

lemma parity_card (hn : 0 < n) :
    ((univ.filter fun x : W n => psign x = 1).card : ℝ) = 2^n/2 := by
  have hz : ∑ x : W n, psign x = 0 := by
    apply sum_eq_zero_of_flip_n ⟨0,hn⟩
    intro x
    unfold psign
    rw [← mul_prod_erase _ _ (mem_univ (⟨0,hn⟩ : Fin n)),
      ← mul_prod_erase _ (fun i => sgn (x i)) (mem_univ (⟨0,hn⟩ : Fin n)),Function.update_self,sgn_not]
    rw [neg_mul]
    congr 2
    exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  have h : ∑ x : W n, (1+psign x)/2 = 2^n/2 := by
    rw [← sum_div,sum_add_distrib,hz]; simp [W]
  rw [← h,Finset.card_filter]
  push_cast
  refine sum_congr rfl fun x _ => ?_
  rcases parity_or x with h | h <;> rw [h] <;> norm_num

lemma even_dist {x y : W n} (h : psign x = psign y) (hxy : x ≠ y) : 2 ≤ hammingDist x y := by
  have h1 := parity_mul y x
  rw [h,parity_self] at h1
  have h0 := hammingDist_pos.mpr hxy
  by_contra! h2
  rw [show hammingDist x y = 1 by omega] at h1
  norm_num at h1

end FrontierB.Word

/-- The conditional parity bound at every memory. -/
theorem conditional_parity_bound {ρ : W n → Op (W m)} (hn : 0 < n) (hρ : IsQRAC n m p ρ)
    (hp : 1/2 ≤ p) : 4*(1-2*2^m/2^n) ≤ (n:ℝ)*(1-(2*p-1)^2) := by
  have h := code_distance_bound hρ hp (univ.filter fun x => psign x = 1) 2
    (fun x hx y hy hxy => even_dist
      ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) hxy)
  rw [parity_card hn] at h
  have h2 : (0:ℝ) < 2^n := by positivity
  rw [← mul_le_mul_iff_of_pos_left (show (0:ℝ) < 2^n/2 by positivity)]
  convert h using 1
  field_simp
  push_cast
  ring

/-- The bound in terms of the number `c` of saved qubits. -/
theorem conditional_parity_bound_saved {c : ℕ} {ρ : W n → Op (W m)} (hn : 0 < n)
    (hc : m + c = n) (hρ : IsQRAC n m p ρ) (hp : 1/2 ≤ p) :
    4*(1-(2:ℝ)^(1-(c:ℤ))) ≤ (n:ℝ)*(1-(2*p-1)^2) := by
  convert conditional_parity_bound hn hρ hp using 3
  subst hc
  rw [zpow_sub₀ two_ne_zero,zpow_one,zpow_natCast,pow_add]
  field_simp

/-- Three saved qubits cost bias `b² ≤ 1-3/n`. -/
theorem three_saved_bias {ρ : W n → Op (W (n-3))} (hn : 3 ≤ n)
    (hρ : IsQRAC n (n-3) p ρ) (hp : 1/2 ≤ p) : (2*p-1)^2 ≤ 1-3/n := by
  have h := conditional_parity_bound_saved (c := 3) (by omega) (by omega) hρ hp
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  norm_num at h
  rw [le_sub_comm,div_le_iff₀ hn']
  linarith only [h]

end C24
end
