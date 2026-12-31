import Frontier.Variance

/-! The binary marginal form of the weighted variance lemma, including
singular S and a separate effect with off-support entries. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24
variable {D : Type} [Fintype D] [DecidableEq D] {P Q A B C H : Op D}

namespace Frontier

structure MoorePenrose (H C : Op D) : Prop where
  herm : C.IsHermitian
  commute : H*C=C*H
  left : H*C*H=H
  right : C*H*C=C

lemma inverse_exists (h : H.PosSemidef) : ∃ C, MoorePenrose H C := by
  obtain ⟨L⟩ := diagCalc_exists h
  let f : ℝ → ℝ := fun x => x⁻¹
  let i : ℝ → ℝ := fun x => x
  have hi : L.map i = H := L.self
  refine ⟨L.map f,L.herm _,?_,?_,?_⟩
  · conv_lhs => lhs; rw [← hi]
    conv_rhs => rhs; rw [← hi]
    rw [← L.mul,← L.mul]
    exact L.eq _ _ fun _ _ => mul_comm _ _
  · have he : L.map i * L.map f * L.map i = L.map i := by
      rw [← L.mul,← L.mul]
      exact L.eq _ _ fun x _ => by simp [i,f]
    rwa [hi] at he
  · conv_lhs => lhs; rhs; rw [← hi]
    rw [← L.mul,← L.mul]
    exact L.eq _ _ fun x _ => by by_cases hh : x=0 <;> simp [i,f,hh]

lemma contraction (ha : A.IsHermitian) (hl : (1+A).PosSemidef) (hr : (1-A).PosSemidef) :
    (1-A*A).PosSemidef := by
  have h := ((hl.mul_mul_conjTranspose_same (1-A)).add
    (hr.mul_mul_conjTranspose_same (1+A))).smul (by norm_num : (0:ℝ) ≤ 1/2)
  rw [(isHermitian_one.sub ha).eq,(isHermitian_one.add ha).eq] at h
  convert h using 1
  simp only [add_mul,mul_add,sub_mul,mul_sub,Matrix.one_mul,Matrix.mul_one]
  module

lemma signed_pgm (hp : P.PosSemidef) (hq : Q.PosSemidef)
    (hh : H.PosSemidef) (hs : H*H=P+Q) (hc : MoorePenrose H C) :
    let B := C*(P-Q)*C
    B.IsHermitian ∧ (1-B*B).PosSemidef ∧ H*B*H=P-Q := by
  let N := 1-H*C
  have hn : N.IsHermitian := isHermitian_one.sub (hermComm hh.isHermitian hc.herm hc.commute)
  have hnh : N*H=0 := by rw [show N=1-H*C from rfl,sub_mul,Matrix.one_mul,hc.left,sub_self]
  have hpN : N.PosSemidef := psd_of_projection hn (by
    conv_lhs => rhs; rw [show N=1-H*C from rfl]
    rw [mul_sub,Matrix.mul_one,← Matrix.mul_assoc,hnh,Matrix.zero_mul,sub_zero])
  let U (s : Bool) := if s then P else Q
  have hu (s) : (U s).PosSemidef := by cases s; exact hq; exact hp
  have hsum : ∑ s, U s=H*H := by rw [Fintype.sum_bool,hs]; rfl
  have hu0 (s) := support_null hu hsum hn hnh s
  have hl : N*(P-Q)=0 := by
    rw [mul_sub,show N*P=0 from (hu0 true).1,show N*Q=0 from (hu0 false).1,sub_zero]
  have hr : (P-Q)*N=0 := by
    rw [sub_mul,show P*N=0 from (hu0 true).2,show Q*N=0 from (hu0 false).2,sub_zero]
  have hc' : C*(P+Q)*C = 1-N := by
    rw [← hs,← Matrix.mul_assoc,← hc.commute,hc.left,show N=1-H*C from rfl,sub_sub_cancel]
  have he : H*C=1-N := (sub_sub_cancel 1 (H*C)).symm
  have hP := hp.mul_mul_conjTranspose_same C
  have hQ := hq.mul_mul_conjTranspose_same C
  rw [hc.herm.eq] at hP hQ
  rw [mul_add,add_mul] at hc'
  intro B
  have hb : B.IsHermitian := by
    have hh' := isHermitian_mul_mul_conjTranspose C (hp.isHermitian.sub hq.isHermitian)
    rw [hc.herm.eq] at hh'
    exact hh'
  refine ⟨hb,contraction hb ?_ ?_,?_⟩
  · convert hpN.add (hP.add hP) using 1
    unfold B
    rw [mul_sub,sub_mul]
    linear_combination (norm := abel) -hc'
  · convert hpN.add (hQ.add hQ) using 1
    unfold B
    rw [mul_sub,sub_mul]
    linear_combination (norm := abel) -hc'
  · unfold B
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,he,Matrix.mul_assoc _ C H,← hc.commute,he,
      sub_mul,Matrix.one_mul,hl,sub_zero,mul_sub,Matrix.mul_one,hr,sub_zero]

end Frontier

open Frontier in
theorem sharp_pgm_binary_variance (hp : P.PosSemidef) (hq : Q.PosSemidef)
    (ht : (P+Q).trace=1) (hh : H.PosSemidef) (hs : H*H=P+Q)
    (hc : MoorePenrose H C) (ha : A.IsHermitian)
    (hl : (1+A).PosSemidef) (hr : (1-A).PosSemidef) :
    let B := C*(P-Q)*C
    ((P+Q)*(A-B)^2).trace.re ≤ 8*((1 - (A*(P-Q)).trace.re)/2) := by
  intro B
  obtain ⟨hb,hb',he⟩ := signed_pgm hp hq hh hs hc
  have ht' := sharp_pgm_variance ha (contraction ha hl hr) hb hb' hh
  rw [cost,he,hs,ht,Complex.one_re] at ht'
  rw [pow_two,trace_mul_comm]
  exact ht'

end C24
end

