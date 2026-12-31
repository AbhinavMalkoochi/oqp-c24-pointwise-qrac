import Wave2.Universal

/-! Sharp weighted variance. Adding the commutator square of A+B to
the positive mixed square for A-B gives the factor eight directly. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24
variable {D : Type} [Fintype D] [DecidableEq D] {A B H : Op D}

namespace Frontier

omit [DecidableEq D] in
lemma comm_square (ha : A.IsHermitian) (hh : H.IsHermitian) :
    ((A*H-H*A)ᴴ * (A*H-H*A)).trace.re =
      2 * (cost A (H*H) - (A*H*A*H).trace.re) := by
  have h1 : (H*A*(A*H)).trace = (A*A*(H*H)).trace := by
    rw [Matrix.mul_assoc,trace_mul_comm H]
    simp only [Matrix.mul_assoc]
  have h2 : (A*H*(H*A)).trace = (A*A*(H*H)).trace := by
    rw [← Matrix.mul_assoc,trace_mul_cycle]
    simp only [Matrix.mul_assoc]
  have h3 : (H*A*(H*A)).trace = (A*H*A*H).trace := by
    rw [Matrix.mul_assoc,trace_mul_comm H,← Matrix.mul_assoc]
  rw [conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,ha.eq,hh.eq,sub_mul,mul_sub,
    mul_sub,trace_sub,trace_sub,trace_sub,h1,h2,h3,← Matrix.mul_assoc (A*H) A H]
  simp only [cost,Complex.sub_re]
  ring

omit [DecidableEq D] in
lemma comm_pos (ha : A.IsHermitian) (hh : H.IsHermitian) :
    (A*H*A*H).trace.re ≤ cost A (H*H) := by
  have h := (Complex.le_def.mp
    (posSemidef_conjTranspose_mul_self (A*H-H*A)).trace_nonneg).1
  rw [comm_square ha hh,Complex.zero_re] at h
  linarith

omit [DecidableEq D] in
lemma crossed (A B H : Op D) : (B*H*A*H).trace = (A*H*B*H).trace := by
  rw [Matrix.mul_assoc (B*H),trace_mul_comm,Matrix.mul_assoc (A*H)]

lemma mixed_square (ha : A.IsHermitian) (hb : B.IsHermitian) (hh : H.PosSemidef) :
    2*(A*H*B*H).trace.re ≤ (A*H*A*H).trace.re + (B*H*B*H).trace.re := by
  have he := trace_mul_nonneg (hh.mul_mul_conjTranspose_same (A-B)) hh
  rw [(ha.sub hb).eq] at he
  simp only [sub_mul,mul_sub,trace_sub,Complex.sub_re,crossed A B H] at he
  linarith only [he]

lemma contract_cost (ha : (1-A*A).PosSemidef) (hh : H.IsHermitian) :
    cost A (H*H) ≤ (H*H).trace.re := by
  have he := trace_mul_nonneg ha (hermSquare hh)
  rw [sub_mul,Matrix.one_mul,trace_sub,Complex.sub_re] at he
  exact sub_nonneg.mp he

end Frontier

open Frontier
/-- Weighted mean-square deviation from the PGM marginal. No rank or
normalization assumption is needed. For unit mass the right side is 8e. -/
theorem sharp_pgm_variance (ha : A.IsHermitian) (ha' : (1-A*A).PosSemidef)
    (hb : B.IsHermitian) (hb' : (1-B*B).PosSemidef) (hh : H.PosSemidef) :
    cost (A-B) (H*H) ≤ 8 * (((H*H).trace.re - (A*(H*B*H)).trace.re)/2) := by
  have h1 := comm_pos (ha.add hb) hh.isHermitian
  have h2 := mixed_square ha hb hh
  have h3 := contract_cost ha' hh.isHermitian
  have h4 := contract_cost hb' hh.isHermitian
  rw [← Matrix.mul_assoc A,← Matrix.mul_assoc A H]
  simp only [cost,add_mul,mul_add,sub_mul,mul_sub,trace_add,trace_sub,Complex.add_re,
    Complex.sub_re,crossed A B H] at h1 h3 h4 ⊢
  linarith only [h1,h2,h3,h4]

variable {n : ℕ} {R : W n → Op D} {A : Fin n → Op D} {p : ℝ}

lemma Reflections.pgm_energy (h : Reflections A R (2*p-1))
    (w : W n → ℝ) (hw : ∀ x, 0 ≤ w x) :
    ∃ M : Test (W n) D, IsPOVM M ∧
      ∑ x, w x * (energy (residual A M) * R x).trace.re ≤ 8*n*(1-p)*∑ x, w x := by
  let U := fun x => w x • R x
  obtain ⟨H,hH,h2,M,hM,hm⟩ := pretty_good (U := U) (fun x => (h.density x).1.smul (hw x))
  have htr : (H*H).trace.re = ∑ x, w x := by
    rw [h2,trace_sum,Complex.re_sum]
    exact sum_congr rfl fun x _ => by
      rw [show U x = w x • R x from rfl,trace_smul,Complex.smul_re,(h.density x).2,
        Complex.one_re,smul_eq_mul,mul_one]
  have hi (i : Fin n) : cost (residual A M i) (H*H) ≤ 8*(1-p)*∑ x, w x := by
    have ha : (1-A i*A i).PosSemidef := by rw [h.square,sub_self]; exact PosSemidef.zero
    have he := sharp_pgm_variance (h.herm i) ha (hM.marginal_herm i) (hM.variance i) hH
    have hb : H * marginal M i * H = marginal U i := by
      simp only [marginal,pay_sandwich,hm]
    have hl : (∑ x, w x)*(2*p-1) ≤ (A i * marginal U i).trace.re := by
      rw [moment,Finset.sum_mul]
      exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h.bound i x) (hw x)
    rw [hb,htr] at he
    unfold residual
    linarith only [he,hl]
  refine ⟨M,hM,?_⟩
  have hsum := sum_le_sum (s := univ) fun i _ => hi i
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  have he : ∑ x, w x * (energy (residual A M) * R x).trace.re =
      ∑ i, cost (residual A M i) (H*H) := by
    rw [show ∑ i, cost (residual A M i) (H*H) =
        (energy (residual A M) * (H*H)).trace.re by
          simp only [energy,cost,Finset.sum_mul,trace_sum,Complex.re_sum], h2]
    simp only [U,Finset.mul_sum,Matrix.mul_smul,trace_sum,trace_smul,Complex.re_sum,
      Complex.smul_re,smul_eq_mul]
  rw [he]
  linarith only [hsum]

end C24
end
