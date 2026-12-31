import Frontier.Mixed
import Frontier.Memory

/-! Codes made of one quantum block and one classical line per word. A single
weighted cap on all word measurements survives mixing with the perfect classical
code, so one code refutes the conjecture on a whole interval of biases. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24
namespace FrontierB.Band
open Frontier
variable {n m : ℕ} {D Y K : Type} [Fintype D] [DecidableEq D] [Fintype Y]
  [Fintype K] [DecidableEq K]

def line (h : K → ℝ) : Op K := diagonal fun k => (h k:ℂ)

def glue (S : Op D) (h : W n → ℝ) : Op (D ⊕ W n) := fromBlocks S 0 0 (line h)

omit [Fintype K] in
lemma line_psd {h : K → ℝ} (hh : ∀ k, 0 ≤ h k) : (line h).PosSemidef :=
  PosSemidef.diagonal fun k => Complex.zero_le_real.mpr (hh k)

lemma ev_line (M : Test Y K) (h : K → ℝ) (f : Y → ℝ) :
    ev M (line h) f = ∑ y, ∑ k, f y*(h k*(M y k k).re) := by
  rw [ev_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  simp only [trace,diag_apply,line,mul_diagonal,Complex.re_sum,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,mul_comm]

lemma ev_bit (h : K → ℝ) (g : K → Bool) :
    ev (basisBit g) (line h) sgn = ∑ k, h k*sgn (g k) := by
  rw [basisBit,ev_send,ev_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [basis_prob,line,diagonal_apply_eq,Complex.ofReal_re,mul_comm]

/-- Block `S x` and line weights `h x`: separate bias `b` at every bit, and one
weighting of the scores that no word measurement brings above `t`. -/
structure Code (S : W n → Op D) (h : W n → W n → ℝ) (b t : ℝ) : Prop where
  pos : ∀ x, (S x).PosSemidef
  nonneg : ∀ x k, 0 ≤ h x k
  mass : ∀ x, (S x).trace.re + ∑ k, h x k = 1
  sep : ∀ i, ∃ N : Test Bool D, IsPOVM N ∧
    ∀ x, b ≤ sgn (x i) * (ev N (S x) sgn + ∑ k, h x k*sgn (k i))
  cap : ∃ w : W n → Fin n → ℝ, (∀ x i, 0 ≤ w x i) ∧ ∑ x, ∑ i, w x i = 1 ∧
    ∀ M : Test (W n) (D ⊕ W n), IsPOVM M → ∑ x, ∑ i, w x i*score x i M (glue (S x) (h x)) ≤ t

variable {S : W n → Op D} {h : W n → W n → ℝ} {b t : ℝ}

omit [DecidableEq D] in
lemma trace_real {A : Op D} (ha : A.PosSemidef) : A.trace = (A.trace.re:ℂ) :=
  Complex.ext rfl (Complex.le_def.mp ha.trace_nonneg).2.symm

lemma line_trace (h : K → ℝ) : (line h).trace = ((∑ k, h k:ℝ):ℂ) := by
  simp [line,trace]

lemma Code.density (H : Code S h b t) (x : W n) : density (glue (S x) (h x)) := by
  refine ⟨fromBlocks_posSemidef (H.pos x) (line_psd (H.nonneg x)),?_⟩
  rw [glue,trace_fromBlocks,trace_real (H.pos x),line_trace,← Complex.ofReal_add,H.mass,
    Complex.ofReal_one]

lemma Code.toSep (H : Code S h b t) :
    Sep False id (fun x => glue (S x) (h x)) (fun _ _ => b) := by
  refine ⟨H.density,fun i => ?_⟩
  obtain ⟨N,hN,hx⟩ := H.sep i
  refine ⟨joinM N (basisBit fun k => k i),hN.joinM (basisBit_projective _).1,
    False.elim,fun x => ?_⟩
  rw [glue,ev_join,ev_bit]
  exact hx x

/-- A code refutes the conjecture at its own bias. -/
lemma Code.refute (H : Code S h b t) (ht : t < b^2) (hm : Fintype.card D+2^n ≤ 2^m) :
    ¬ PointwiseConjectureAt n m ((1+b)/2) := by
  have hs : Sep False id (fun x => glue (S x) (h x)) (fun _ _ => 2*((1+b)/2)-1) :=
    H.toSep.weaken id fun _ _ => by linarith
  obtain ⟨w,h0,h1,hw⟩ := H.cap
  obtain ⟨ρ,hρ,_,hQ⟩ := hs.fit (m := m) (b := t) (by simpa [W] using hm) (by
    intro M hM
    by_contra! bad
    have hh : ∑ x, ∑ i, w x i*t ≤ ∑ x, ∑ i, w x i*score x i M (glue (S x) (h x)) :=
      sum_le_sum fun x _ => sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (bad x i).le (h0 x i)
    obtain ⟨x,i,hx⟩ : ∃ x i, w x i ≠ 0 := by
      by_contra! hz
      simp [hz] at h1
    have hl : ∑ x, ∑ i, w x i*t < ∑ x, ∑ i, w x i*score x i M (glue (S x) (h x)) := by
      refine sum_lt_sum (fun x _ => sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (bad x i).le (h0 x i)) ⟨x,mem_univ _,?_⟩
      exact sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (bad x i).le (h0 x i))
        ⟨i,mem_univ _,mul_lt_mul_of_pos_left (bad x i) ((h0 x i).lt_of_ne hx.symm)⟩
    simp only [← Finset.sum_mul,h1,one_mul] at hl
    exact (hw M hM).not_gt hl)
  refine mixed_refutation hρ hQ ?_
  rwa [show 2*((1+b)/2)-1 = b by ring]

/-- Weakening of the two numbers. -/
lemma Code.mono (H : Code S h b t) {b' t' : ℝ} (hb : b' ≤ b) (ht : t ≤ t') : Code S h b' t' := by
  refine ⟨H.pos,H.nonneg,H.mass,fun i => ?_,?_⟩
  · obtain ⟨N,hN,hx⟩ := H.sep i
    exact ⟨N,hN,fun x => hb.trans (hx x)⟩
  · obtain ⟨w,h0,h1,hw⟩ := H.cap
    exact ⟨w,h0,h1,fun M hM => (hw M hM).trans ht⟩

omit [Fintype D] [DecidableEq D] in
lemma glue_mix (S : Op D) (g h : W n → ℝ) (a c : ℝ) :
    glue (a • S) (fun k => a*h k+c*g k) = a • glue S h + c • glue (0:Op D) g := by
  ext (i|i) (j|j)
  · simp [glue]
  · simp [glue]
  · simp [glue]
  · by_cases hj : i=j <;> simp [glue,line,hj]

/-- Mixing with the perfect classical code on the same lines. -/
lemma Code.blend (H : Code S h b t) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    Code (fun x => a • S x) (fun x k => a*h x k+(1-a)*if k=x then 1 else 0)
      (a*b+(1-a)) (a*t+(1-a)) := by
  have hz (x : W n) : ∀ k, (0:ℝ) ≤ if k=x then 1 else 0 := fun k => by split <;> norm_num
  refine ⟨fun x => (H.pos x).smul ha,fun x k => add_nonneg (mul_nonneg ha (H.nonneg x k))
    (mul_nonneg (sub_nonneg.mpr ha') (hz x k)),fun x => ?_,fun i => ?_,?_⟩
  · rw [trace_smul,Complex.smul_re,smul_eq_mul,sum_add_distrib,← Finset.mul_sum,
      ← Finset.mul_sum,sum_ite_eq',ite_eq_left (mem_univ _)]
    linear_combination a*H.mass x
  · obtain ⟨N,hN,hx⟩ := H.sep i
    refine ⟨N,hN,fun x => ?_⟩
    have e : ∑ k, (a*h x k+(1-a)*if k=x then 1 else 0)*sgn (k i) =
        a*(∑ k, h x k*sgn (k i))+(1-a)*sgn (x i) := by
      simp only [add_mul,sum_add_distrib,Finset.mul_sum,mul_assoc,ite_mul,one_mul,zero_mul,
        mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]
    rw [ev_smul,e]
    linear_combination a*(hx x) - (1-a)*(sgn_mul_self (x i))
  · obtain ⟨w,h0,h1,hw⟩ := H.cap
    refine ⟨w,h0,h1,fun M hM => ?_⟩
    have e (x : W n) (i : Fin n) : score x i M (glue (a • S x)
        (fun k => a*h x k+(1-a)*if k=x then 1 else 0)) =
        a*score x i M (glue (S x) (h x))+(1-a)*score x i M
          (glue (0:Op D) fun k => if k=x then 1 else 0) := by
      rw [glue_mix (S x) (fun k => if k=x then 1 else 0)]
      simp only [score,ev,Matrix.mul_add,Matrix.mul_smul,trace_add,trace_smul,Complex.add_re,
        Complex.smul_re,smul_eq_mul]
      ring
    have hc (x : W n) (i : Fin n) : score x i M (glue (0:Op D) fun k => if k=x then 1 else 0) ≤ 1 := by
      apply score_le_one hM (fromBlocks_posSemidef PosSemidef.zero (line_psd (hz x)))
      rw [trace_fromBlocks,line_trace]
      simp
    have hs := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun i _ =>
      mul_le_mul_of_nonneg_left (hc x i) (mul_nonneg (sub_nonneg.mpr ha') (h0 x i))
    simp only [mul_one,← Finset.mul_sum,h1] at hs
    simp only [e,mul_add,sum_add_distrib]
    have e1 : ∑ x, ∑ i, w x i*(a*score x i M (glue (S x) (h x))) =
        a*∑ x, ∑ i, w x i*score x i M (glue (S x) (h x)) := by
      simp only [Finset.mul_sum]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    have e2 : ∑ x, ∑ i, w x i*((1-a)*score x i M (glue (0:Op D) fun k => if k=x then 1 else 0)) =
        ∑ x, ∑ i, (1-a)*w x i*score x i M (glue (0:Op D) fun k => if k=x then 1 else 0) :=
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    rw [e1,e2]
    linarith only [hs,mul_le_mul_of_nonneg_left (hw M hM) ha]

/-- One code covers `[lo,hi]`: below its bias by weakening, above it by mixing. -/
theorem Code.interval (H : Code S h b t) {lo hi c : ℝ} (hlo : 0 ≤ lo) (h1 : t < lo^2)
    (hb : b < 1) (h2 : hi*(1-b) < b-t) (hm : Fintype.card D+2^n ≤ 2^m)
    (hc : lo ≤ c) (hc' : c ≤ hi) (hc1 : c < 1) : ¬ PointwiseConjectureAt n m ((1+c)/2) := by
  have hcc : lo^2 ≤ c^2 := pow_le_pow_left₀ hlo hc 2
  rcases le_total c b with h | h
  · exact (H.mono h le_rfl).refute (h1.trans_le hcc) hm
  · have hd : 0 < 1-b := by linarith
    let a := (1-c)/(1-b)
    have ha : a*(1-b) = 1-c := div_mul_cancel₀ _ hd.ne'
    have ha0 : 0 < a := div_pos (by linarith) hd
    have ha1 : a ≤ 1 := (div_le_one hd).mpr (by linarith)
    refine ((H.blend ha0.le ha1).mono (b' := c) (by linarith) le_rfl).refute ?_ hm
    have h3 : c*(1-b) < b-t := (mul_le_mul_of_nonneg_right hc' hd.le).trans_lt h2
    nlinarith only [mul_lt_mul_of_pos_left h3 ha0,ha,congrArg (c*·) ha]

/-- A dual certificate: `Z` and `z` dominate every signed operator. -/
lemma cap_of_dual (w : W n → Fin n → ℝ) {Z : Op D} {z : W n → ℝ}
    (hZ : ∀ y : W n, (Z-∑ x, (∑ i, w x i*(sgn (x i)*sgn (y i))) • S x).PosSemidef)
    (hz : ∀ y k : W n, ∑ x, (∑ i, w x i*(sgn (x i)*sgn (y i)))*h x k ≤ z k)
    (M : Test (W n) (D ⊕ W n)) (hM : IsPOVM M) :
    ∑ x, ∑ i, w x i*score x i M (glue (S x) (h x)) ≤ Z.trace.re+∑ k, z k := by
  let A (y : W n) := (M y).toBlocks₁₁
  let B (y : W n) := (M y).toBlocks₂₂
  let c (x y : W n) := ∑ i, w x i*(sgn (x i)*sgn (y i))
  have hA : IsPOVM A := hM.left
  have hB : IsPOVM B := hM.right
  have e : ∑ x, ∑ i, w x i*score x i M (glue (S x) (h x)) =
      ∑ y, ((A y*∑ x, c x y • S x).trace.re+∑ k, (∑ x, c x y*h x k)*(B y k k).re) := by
    simp only [score,glue,ev_blocks,ev_sum (fun y => (M y).toBlocks₁₁),ev_line]
    simp only [Finset.mul_sum,Finset.sum_mul,trace_sum,Complex.re_sum,Matrix.mul_smul,
      trace_smul,Complex.smul_re,smul_eq_mul,mul_add,sum_add_distrib,c]
    congr 1
    · rw [sum_comm (s := univ (α := W n)) (t := univ (α := W n))]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun y _ => sum_congr rfl fun i _ => by ring
    · have h1 (x : W n) : ∑ i, ∑ y : W n, ∑ k : W n,
          w x i*(sgn (x i)*(sgn (y i)*(h x k*((M y).toBlocks₂₂ k k).re))) =
          ∑ y : W n, ∑ k : W n, ∑ i,
            w x i*(sgn (x i)*sgn (y i))*h x k*(B y k k).re := by
        rw [sum_comm]
        refine sum_congr rfl fun y _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => by ring
      simp only [h1]
      rw [sum_comm]
      exact sum_congr rfl fun y _ => sum_comm
  rw [e]
  have hq (y : W n) : (A y*∑ x, c x y • S x).trace.re ≤ (A y*Z).trace.re := by
    have h := trace_mul_nonneg (hA.posSemidef y) (hZ y)
    rw [mul_sub,trace_sub,Complex.sub_re] at h
    exact sub_nonneg.mp h
  have hr (y : W n) : ∑ k, (∑ x, c x y*h x k)*(B y k k).re ≤ ∑ k, z k*(B y k k).re := by
    refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hz y k) ?_
    exact (Complex.le_def.mp ((hB.posSemidef y).diag_nonneg (i := k))).1
  refine (sum_le_sum fun y _ => add_le_add (hq y) (hr y)).trans_eq ?_
  rw [sum_add_distrib]
  congr 1
  · rw [← Complex.re_sum,← trace_sum,← Finset.sum_mul,hA.sum_eq_one,Matrix.one_mul]
  · rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    have hk := congrArg (fun T : Op (W n) => (T k k).re) hB.sum_eq_one
    simp only [Matrix.sum_apply,Complex.re_sum,Matrix.one_apply_eq,Complex.one_re] at hk
    rw [← Finset.mul_sum,hk,mul_one]

end FrontierB.Band

open Frontier.PurePair in
/-- More memory only makes the conjecture harder to satisfy. -/
theorem PointwiseConjectureAt.of_larger_memory {n m k : ℕ} {p : ℝ} (hk : k ≤ m)
    (h : PointwiseConjectureAt n m p) : PointwiseConjectureAt n k p := by
  intro ρ hρ
  have hc : Fintype.card (W k) ≤ Fintype.card (W m) := by
    rw [card_words,card_words]
    exact Nat.pow_le_pow_right (by decide) hk
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  have he := inc_iso e.injective
  have hh : IsQRAC n m p (fun x => liftR (inc e) (ρ x)) := by
    refine ⟨fun x => ⟨(hρ.density x).1.mul_mul_conjTranspose_same _,
      (trace_lift he _).trans (hρ.density x).2⟩,fun i => ?_⟩
    obtain ⟨M,hm,hx⟩ := hρ.decodable i
    obtain ⟨N,hn,hN⟩ := extend he false hm
    exact ⟨N,hn,fun x => by rw [pull_prob,hN]; exact hx x⟩
  obtain ⟨M,hM,hs⟩ := h _ hh
  exact ⟨_,hM.pull he,fun x i => (error_lift ρ M x i).symm.trans_le (hs x i)⟩

end C24
end
