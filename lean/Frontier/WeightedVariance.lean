import Frontier.BinaryVariance

/-! Coordinate-wise weighted variance on the original memory. The separate
binary measurements can be arbitrary effects. The prior need not be normalized. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24
variable {n : ℕ} {D : Type} [Fintype D] [DecidableEq D] {p : ℝ}

lemma binary_contraction {N : Test Bool D} (h : IsPOVM N) :
    (1-pay N sgn * pay N sgn).PosSemidef := by
  have hs := h.sum_eq_one
  rw [Fintype.sum_bool] at hs
  have he : pay N sgn = N false - N true := by
    rw [pay,Fintype.sum_bool,sgn_true,sgn_false]
    module
  apply Frontier.contraction (pay_herm (fun y => (h.posSemidef y).isHermitian) _)
  · rw [← hs,he]
    convert (h.posSemidef false).add (h.posSemidef false) using 1
    abel
  · rw [← hs,he]
    convert (h.posSemidef true).add (h.posSemidef true) using 1
    abel

theorem sharp_pgm_weighted_variance (ρ : W n → Op D) (hd : ∀ x, (ρ x).PosSemidef ∧ (ρ x).trace=1)
    (N : Fin n → Test Bool D) (hn : ∀ i, IsPOVM (N i))
    (hx : ∀ i x, p ≤ (N i (x i) * ρ x).trace.re)
    (w : W n → ℝ) (hw : ∀ x, 0 ≤ w x) :
    ∃ (H : Op D) (Q : Test (W n) D), H.PosSemidef ∧ H*H = ∑ x, w x • ρ x ∧
      IsPOVM Q ∧ (∀ x, H*Q x*H=w x • ρ x) ∧ ∀ i,
      ∑ x, w x * (ρ x * (pay (N i) sgn - marginal Q i)^2).trace.re ≤
        8*(1-p) * ∑ x, w x := by
  let U := fun x => w x • ρ x
  obtain ⟨H,hH,h2,Q,hQ,hm⟩ := pretty_good (U := U) (fun x => (hd x).1.smul (hw x))
  refine ⟨H,Q,hH,h2,hQ,hm,fun i => ?_⟩
  let A := pay (N i) sgn
  let B := marginal Q i
  have ht : (H*H).trace.re = ∑ x, w x := by
    rw [h2,trace_sum,Complex.re_sum]
    exact sum_congr rfl fun x _ => by
      rw [show U x = w x • ρ x from rfl,trace_smul,Complex.smul_re,(hd x).2,
        Complex.one_re,smul_eq_mul,mul_one]
  have hb : H*B*H=marginal U i := by simp only [B,marginal,pay_sandwich,hm]
  have ha : A.IsHermitian := pay_herm (fun y => ((hn i).posSemidef y).isHermitian) _
  have hs := sharp_pgm_variance ha (binary_contraction (hn i)) (hQ.marginal_herm i)
    (hQ.variance i) hH
  have hl : (∑ x, w x)*(2*p-1) ≤ (A*marginal U i).trace.re := by
    rw [moment,Finset.sum_mul]
    refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hw x)
    change _ ≤ sgn (x i) * ev (N i) (ρ x) sgn
    rw [binary_score (hn i) (hd x).2]
    linarith only [hx i x]
  have he : cost (A-B) (H*H) = ∑ x, w x * (ρ x * (A-B)^2).trace.re := by
    rw [cost,trace_mul_comm,h2,pow_two]
    simp only [U,Finset.sum_mul,Matrix.smul_mul,trace_sum,trace_smul,Complex.re_sum,
      Complex.smul_re,smul_eq_mul]
  change cost (A-B) (H*H) ≤ 8*(((H*H).trace.re - (A*(H*B*H)).trace.re)/2) at hs
  rw [ht,hb,he] at hs
  change ∑ x, w x * (ρ x * (A-B)^2).trace.re ≤ _
  linarith only [hs,hl]

end C24
end
