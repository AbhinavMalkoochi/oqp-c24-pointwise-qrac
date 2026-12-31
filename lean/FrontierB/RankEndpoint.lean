import Frontier.Variance
import Frontier.RankTrace

/-! Equality in the uniform pretty-good measurement at the rank endpoint.
Counting words bounds the total joint bias by `N(n-2)+2d`; the quadratic form
bounds it below by `nNb²`. When these agree the defect vanishes identically, so
the pointwise conjecture holds. In particular it holds for `(3,2)` at
`b = √(2/3)`. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24
namespace FrontierB.Endpoint
open Frontier
variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ} {A B H M R : Op D}

lemma sub_state (hr : R.PosSemidef) (ht : R.trace.re ≤ 1) : (1-R).PosSemidef := by
  have hh := hr.isHermitian
  let d := hh.eigenvalues
  let U : Op D := hh.eigenvectorUnitary
  have hU : U*Uᴴ = 1 := Unitary.coe_mul_star_self hh.eigenvectorUnitary
  have he : R = U*diagonal (fun i => (d i:ℂ))*Uᴴ := by
    have h := hh.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  have hs : ∑ i, d i ≤ 1 := by
    have h := congrArg Complex.re hh.trace_eq_sum_eigenvalues
    rw [Complex.re_sum] at h
    exact h.symm.le.trans ht
  have hd (i) : d i ≤ 1 :=
    (single_le_sum (fun j _ => hr.eigenvalues_nonneg j) (mem_univ i)).trans hs
  have hq : (diagonal (fun i => ((1-d i:ℝ):ℂ))).PosSemidef :=
    PosSemidef.diagonal fun i => by
      change (0:ℂ) ≤ ((1-d i:ℝ):ℂ)
      exact_mod_cast sub_nonneg.mpr (hd i)
  have hf : 1-R = U*diagonal (fun i => ((1-d i:ℝ):ℂ))*Uᴴ := by
    have h1 : diagonal (fun i => ((1-d i:ℝ):ℂ)) = 1-diagonal (fun i => (d i:ℂ)) := by
      rw [← diagonal_one,diagonal_sub]
      congr 1; funext i; push_cast; rfl
    rw [h1,mul_sub,Matrix.mul_one,sub_mul,hU,← he]
  rw [hf]
  exact hq.mul_mul_conjTranspose_same U

lemma binary_contraction {M : Test Bool D} (h : IsPOVM M) :
    (1-pay M sgn*pay M sgn).PosSemidef := by
  have hs := h.sum_eq_one
  rw [Fintype.sum_bool] at hs
  have hf : M false = 1-M true := eq_sub_of_add_eq' hs
  have h1 := (h.posSemidef false).mul_mul_conjTranspose_same (M true)
  have h2 := (h.posSemidef true).mul_mul_conjTranspose_same (M false)
  rw [(h.posSemidef _).isHermitian.eq] at h1 h2
  have he : 1-pay M sgn*pay M sgn =
      (4:ℝ) • (M true*M false*M true + M false*M true*M false) := by
    rw [pay,Fintype.sum_bool,sgn_true,sgn_false,hf]
    simp only [mul_sub,sub_mul,add_mul,mul_add,Matrix.one_mul,Matrix.mul_one,Matrix.smul_mul,
      Matrix.mul_smul]
    module
  rw [he]
  exact (h1.add h2).smul (by norm_num)

/-- A state has overlap at most the trace with a positive operator. -/
lemma overlap (hm : M.PosSemidef) (hr : R.PosSemidef) (ht : R.trace = 1) :
    (M*R).trace.re ≤ M.trace.re := by
  have h1 := sub_state hr (by rw [ht,Complex.one_re])
  have h := trace_mul_nonneg hm h1
  rw [mul_sub,Matrix.mul_one,trace_sub,Complex.sub_re] at h
  linarith only [h]

lemma defect_zero (hz : A.IsHermitian) (hh : H.PosSemidef)
    (h : (A*H*A*H).trace.re ≤ 0) : H*A*H = 0 := by
  obtain ⟨T,hT,ht⟩ := square_root hh
  have he : ((T*A*T)ᴴ*(T*A*T)).trace.re = (A*H*A*H).trace.re := by
    rw [conjTranspose_mul,conjTranspose_mul,hz.eq,hT.isHermitian.eq,← ht]
    have e : T*(A*T)*(T*A*T) = T*(A*(T*T)*A*T) := by simp only [Matrix.mul_assoc]
    rw [e,trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have h0 : ((T*A*T)ᴴ*(T*A*T)).trace.re = 0 :=
    le_antisymm (he ▸ h) (Complex.le_def.mp (posSemidef_conjTranspose_mul_self _).trace_nonneg).1
  have hc := PurePair.zero_of_trace (posSemidef_conjTranspose_mul_self (T*A*T)) h0
  have ha : T*A*T = 0 := conjTranspose_mul_self_eq_zero.mp hc
  rw [← ht]
  calc
    _ = T*(T*A*T)*T := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [ha,Matrix.mul_zero,Matrix.zero_mul]

omit [DecidableEq D] in
lemma expand (A B H : Op D) (b : ℝ) :
    ((B-b • A)*H*(B-b • A)*H).trace.re =
      (B*H*B*H).trace.re - 2*b*(A*H*B*H).trace.re + b^2*(A*H*A*H).trace.re := by
  simp only [sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,trace_sub,trace_smul,Complex.sub_re,
    Complex.smul_re,smul_eq_mul,crossed A B H]
  ring

/-- The number of wrong bits is at least the probability of a wrong word. -/
lemma wrong_word {M R : W n → Op D} (hm : IsPOVM M) {x : W n} (hr : (R x).PosSemidef)
    (ht : (R x).trace = 1) : 1-(M x*R x).trace.re ≤ ∑ i, bitError M R x i := by
  let t (y : W n) := (M y*R x).trace.re
  have h0 (y) : 0 ≤ t y := trace_mul_nonneg (hm.posSemidef y) hr
  have h1 : ∑ y, t y = 1 := sum_trace_mul hm.sum_eq_one ht
  have h2 : 1-t x = ∑ y, if y=x then 0 else t y := by
    have h3 : ∑ y, (if y=x then t y else 0) = t x := by simp
    rw [← h1,← h3,← sum_sub_distrib]
    exact sum_congr rfl fun y _ => by split <;> simp
  change 1-t x ≤ _
  rw [h2]
  unfold bitError
  rw [sum_comm]
  refine sum_le_sum fun y _ => ?_
  split
  · exact sum_nonneg fun i _ => by split; exacts [h0 y,le_rfl]
  · rename_i h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact (ite_eq_left hi).symm.le.trans (single_le_sum (f := fun i => if y i ≠ x i then t y else 0)
      (fun i _ => by split; exacts [h0 y,le_rfl]) (mem_univ i))

end FrontierB.Endpoint
open FrontierB.Endpoint Frontier

/-- The pointwise conjecture holds whenever the claimed separate bias is at
least the rank endpoint `1-(2/n)(1-2^m/2^n)` in square. -/
theorem pointwiseConjectureAt_rank_endpoint (n m : ℕ) (p : ℝ) (hp : 1/2 ≤ p)
    (hb : (n:ℝ)*2^n*(1-(2*p-1)^2) ≤ 2*(2^n-2^m)) : PointwiseConjectureAt n m p := by
  intro ρ hρ
  obtain ⟨H,hH,h2,M,hM,hm⟩ := pretty_good (U := ρ) fun x => (hρ.density x).1
  choose T hT ht using hρ.decodable
  let b := 2*p-1
  have hb0 : 0 ≤ b := by unfold b; linarith only [hp]
  let A (i : Fin n) := pay (T i) sgn
  have hA (i) : (A i).IsHermitian := pay_herm (fun y => ((hT i).posSemidef y).isHermitian) _
  have hA2 (i) : (1-A i*A i).PosSemidef := binary_contraction (hT i)
  have hAb (i x) : b ≤ sgn (x i) * (A i*ρ x).trace.re := by
    have h := binary_score (hT i) (hρ.density x).2 (x i)
    rw [ev] at h
    unfold b A
    linarith only [h,ht i x]
  have hN : ((Fintype.card (W n) : ℕ):ℝ) = 2^n := by simp [W]
  have hd : ((Fintype.card (W m) : ℕ):ℝ) = 2^m := by simp [W]
  have htr : (H*H).trace.re = 2^n := by
    rw [h2,trace_sum,Complex.re_sum,← hN]
    simp only [(hρ.density _).2,Complex.one_re,sum_const,card_univ,nsmul_eq_mul,mul_one]
  have he (i) : H*marginal M i*H = marginal ρ i := by simp only [marginal,pay_sandwich,hm]
  have hmom (X : Op (W m)) (i) : (X*H*marginal M i*H).trace.re =
      ∑ x, sgn (x i)*(X*ρ x).trace.re := by
    have h := moment ρ (fun _ => 1) X i
    simp only [one_smul,one_mul] at h
    rw [← h,show (fun x => ρ x) = ρ from rfl,← he]
    simp only [Matrix.mul_assoc]
  let Z (i) := marginal M i - b • A i
  have hZ (i) : (Z i).IsHermitian := (hM.marginal_herm i).sub (hermScale (hA i) _)
  have hq (i) : 0 ≤ (Z i*H*Z i*H).trace.re := by
    have h := trace_mul_nonneg (hH.mul_mul_conjTranspose_same (Z i)) hH
    rwa [(hZ i).eq] at h
  have hq' (i) : (Z i*H*Z i*H).trace.re ≤ ∑ x, bias M ρ x i - b^2*2^n := by
    have h1 := (comm_pos (hA i) hH.isHermitian).trans (contract_cost (hA2 i) hH.isHermitian)
    have h3 : (2:ℝ)^n*b ≤ (A i*H*marginal M i*H).trace.re := by
      rw [hmom,← hN,← nsmul_eq_mul,← card_univ,← sum_const]
      exact sum_le_sum fun x _ => hAb i x
    have h4 : (marginal M i*H*marginal M i*H).trace.re = ∑ x, bias M ρ x i := by
      rw [hmom]
      exact sum_congr rfl fun x _ => score_bias hM (hρ.density x).2 i
    unfold Z
    rw [expand,h4]
    rw [htr] at h1
    nlinarith only [mul_le_mul_of_nonneg_left h1 (sq_nonneg b),mul_le_mul_of_nonneg_left h3 hb0]
  have htot : ∑ i, ∑ x, bias M ρ x i ≤ 2^n*((n:ℝ)-2)+2*2^m := by
    rw [sum_comm]
    have h1 (x) : ∑ i, bias M ρ x i ≤ (n:ℝ)-2+2*(M x).trace.re := by
      have h := wrong_word hM (hρ.density x).1 (hρ.density x).2
      have h' := overlap (hM.posSemidef x) (hρ.density x).1 (hρ.density x).2
      simp only [bias,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
        ← Finset.mul_sum]
      linarith only [h,h']
    refine (sum_le_sum fun x _ => h1 x).trans_eq ?_
    rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,hN,← Finset.mul_sum,← Complex.re_sum,
      ← trace_sum,hM.sum_eq_one,trace_one,Complex.natCast_re,hd]
  have hs : ∑ i, (Z i*H*Z i*H).trace.re ≤ 0 := by
    refine (sum_le_sum fun i _ => hq' i).trans ?_
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    unfold b
    linarith only [htot,hb]
  have hz (i) : H*Z i*H = 0 := defect_zero (hZ i) hH
    ((single_le_sum (fun j _ => hq j) (mem_univ i)).trans hs)
  refine ⟨M,hM,fun x i => ?_⟩
  have h0 : (Z i*ρ x).trace.re = 0 := by
    rw [← hm x,← Matrix.mul_assoc,← Matrix.mul_assoc,trace_mul_cycle,← Matrix.mul_assoc,hz,
      Matrix.zero_mul,trace_zero,Complex.zero_re]
  have h1 : bias M ρ x i = b*(sgn (x i)*(A i*ρ x).trace.re) := by
    rw [← score_bias hM (hρ.density x).2 i]
    change sgn (x i)*(marginal M i*ρ x).trace.re = _
    unfold Z at h0
    rw [sub_mul,Matrix.smul_mul,trace_sub,trace_smul,Complex.sub_re,Complex.smul_re,smul_eq_mul]
      at h0
    linear_combination sgn (x i)*h0
  have h3 := mul_le_mul_of_nonneg_left (hAb i x) hb0
  rw [← h1,bias] at h3
  unfold b at h3
  linarith only [h3]

theorem pointwiseConjectureAt_3_2_endpoint : PointwiseConjectureAt 3 2 ((1+√(2/3))/2) := by
  refine pointwiseConjectureAt_rank_endpoint 3 2 _ (by linarith only [Real.sqrt_nonneg (2/3:ℝ)]) ?_
  have h : (2*((1+√(2/3:ℝ))/2)-1)^2 = 2/3 := by
    rw [show 2*((1+√(2/3:ℝ))/2)-1 = √(2/3) by ring,Real.sq_sqrt (by norm_num)]
  rw [h]
  norm_num

theorem purePointwiseConjectureAt_3_2_endpoint :
    PurePointwiseConjectureAt 3 2 ((1+√(2/3))/2) := pointwiseConjectureAt_3_2_endpoint.pure

end C24
end
