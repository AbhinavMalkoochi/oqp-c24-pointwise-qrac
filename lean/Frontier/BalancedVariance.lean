import Frontier.SharpConstant

/-! Symmetrizing the single-qubit examples gives two normalized states of
equal prior probability and equal separate error. The common factor one
half in the prior cancels in the PGM observable. -/
open Matrix
open scoped ComplexOrder
noncomputable section
namespace C24
namespace Frontier.SharpFamily
abbrev PairSpace := Qubit ⊕ Qubit

def blocks (P Q : Op Qubit) : Op PairSpace := fromBlocks P 0 0 Q

lemma blocks_mul (P Q R S : Op Qubit) : blocks P Q * blocks R S = blocks (P*R) (Q*S) := by
  simp [blocks,fromBlocks_multiply]

lemma blocks_sub (P Q R S : Op Qubit) : blocks P Q - blocks R S = blocks (P-R) (Q-S) := by
  simp [blocks,sub_eq_add_neg,fromBlocks_neg,fromBlocks_add]

lemma blocks_tr (P Q : Op Qubit) : (blocks P Q).trace = P.trace+Q.trace :=
  trace_fromBlocks _ _ _ _

lemma reflected {D : Type} [Fintype D] [DecidableEq D] {A : Op D} (h : A.IsHermitian)
    (hs : A*A=1) : ∃ M : Test Bool D, IsProjectivePOVM M ∧ pay M sgn=A := by
  let P := (1/2:ℝ) • (1-A)
  have hp : P.IsHermitian := hermScale (isHermitian_one.sub h) _
  have he : P*P=P := by
    unfold P
    rw [smul_mul_smul_comm,sub_mul,Matrix.one_mul,mul_sub,Matrix.mul_one,hs]
    module
  refine ⟨yes P,yes_projective hp he,?_⟩
  simp only [pay,Fintype.sum_bool,yes,P,sgn_true,sgn_false,↓reduceIte,Bool.false_eq_true]
  module

lemma duplicate {P Q H C A : Op Qubit} (hp : P.PosSemidef) (hq : Q.PosSemidef)
    (ht : (P+Q).trace=1) (hh : H.PosSemidef) (hs : H*H=P+Q)
    (hm : MoorePenrose H C) (hi : H*C=1) (ha : A.IsHermitian) (ha' : A*A=1) :
    ∃ (R : Bool → Op PairSpace) (L K : Op PairSpace) (M : Test Bool PairSpace),
      L.PosSemidef ∧ L*L=R false+R true ∧ MoorePenrose L K ∧ L*K=1 ∧
      IsProjectivePOVM M ∧
      let B := K*(R false-R true)*K
      ∀ s, density (R s) ∧
        1 - (M s * R s).trace.re = (1 - (A*(P-Q)).trace.re)/2 ∧
        (R s*(pay M sgn-B)^2).trace.re = ((P+Q)*(A-C*(P-Q)*C)^2).trace.re := by
  let R (s : Bool) := if s then blocks Q P else blocks P Q
  let L := blocks H H
  let K := blocks C C
  have hl : L*K=1 := by rw [show L = _ from rfl,show K = _ from rfl,blocks_mul,hi]; exact fromBlocks_one
  have hk : K*L=1 := by
    unfold K L
    rw [blocks_mul,← hm.commute,hi]
    exact fromBlocks_one
  have hj : MoorePenrose L K :=
    ⟨hm.herm.fromBlocks (by simp) hm.herm,hl.trans hk.symm,
      by rw [hl,Matrix.one_mul],by rw [hk,Matrix.one_mul]⟩
  have hd (s) : density (R s) := by
    rw [trace_add] at ht
    cases s
    · exact ⟨fromBlocks_posSemidef hp hq,(blocks_tr P Q).trans ht⟩
    · exact ⟨fromBlocks_posSemidef hq hp,(blocks_tr Q P).trans ((add_comm _ _).trans ht)⟩
  have ha2 : blocks A (-A)*blocks A (-A)=1 := by
    rw [blocks_mul,neg_mul_neg,ha']
    exact fromBlocks_one
  obtain ⟨M,hM,hpay⟩ := reflected (ha.fromBlocks (by simp) ha.neg) ha2
  change pay M sgn = blocks A (-A) at hpay
  refine ⟨R,L,K,M,fromBlocks_posSemidef hh hh,?_,hj,hl,hM,?_⟩
  · change blocks H H * blocks H H = blocks P Q + blocks Q P
    rw [blocks_mul,hs]
    simp [blocks,fromBlocks_add,add_comm]
  intro B s
  have hdiff : pay M sgn-B = blocks (A-C*(P-Q)*C) (-(A-C*(P-Q)*C)) := by
    change pay M sgn - blocks C C * (blocks P Q - blocks Q P) * blocks C C = _
    rw [hpay,blocks_sub,blocks_mul,blocks_mul,blocks_sub,← neg_sub P Q,Matrix.mul_neg,
      Matrix.neg_mul,neg_sub_neg,neg_sub]
  refine ⟨hd s,?_,?_⟩
  · have he := binary_score hM.1 (hd s).2 s
    rw [ev,hpay] at he
    cases s <;> simp only [R,↓reduceIte,Bool.false_eq_true,sgn_true,sgn_false,blocks_mul,
      blocks_tr,Matrix.neg_mul,trace_neg,Complex.add_re,Complex.neg_re,Matrix.mul_sub,trace_sub,
      Complex.sub_re] at he ⊢ <;> linarith only [he]
  · rw [hdiff,pow_two,blocks_mul,neg_mul_neg,Matrix.add_mul,trace_add]
    cases s <;> simp [R,blocks_mul,blocks_tr,pow_two,add_comm]

end Frontier.SharpFamily

open Frontier Frontier.SharpFamily in
theorem sharp_pgm_balanced_examples (c δ : ℝ) (hc : c < 8) (hd : 0 < δ) :
    ∃ (ε : ℝ) (R : Bool → Op PairSpace) (H C : Op PairSpace) (M : Test Bool PairSpace),
      0 < ε ∧ ε < δ ∧ H.PosSemidef ∧ H*H=R false+R true ∧ MoorePenrose H C ∧ H*C=1 ∧
      IsProjectivePOVM M ∧
      let B := C*(R false-R true)*C
      ∀ s, density (R s) ∧ 1 - (M s * R s).trace.re = ε ∧
        c*ε < (R s*(pay M sgn-B)^2).trace.re := by
  obtain ⟨P,Q,H,C,A,hp,hq,ht,hh,hs,hm,hi,ha,_,_,ha',hε⟩ :=
    sharp_pgm_variance_examples c δ hc hd
  let ε := (1 - (A*(P-Q)).trace.re)/2
  change 0 < ε ∧ ε < δ ∧ c*ε < ((P+Q)*(A-C*(P-Q)*C)^2).trace.re at hε
  obtain ⟨R,L,K,M,hl,hl',hk,hi',hM,h⟩ := duplicate hp hq ht hh hs hm hi ha ha'
  refine ⟨ε,R,L,K,M,hε.1,hε.2.1,hl,hl',hk,hi',hM,?_⟩
  dsimp only
  intro s
  refine ⟨(h s).1,(h s).2.1,?_⟩
  rw [(h s).2.2]
  exact hε.2.2

end C24
end
