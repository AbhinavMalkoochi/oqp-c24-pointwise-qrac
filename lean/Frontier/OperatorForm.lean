import Frontier.UniversalFailure

/-! The actual matrices in the ten-dimensional example and a qubit-register
statement with fixed projective tests, all words and arbitrary joint POVMs.
The encoding in this last result is chosen after the joint measurement. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24
namespace Frontier
variable {D E : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]

lemma extend_binary {U : Bank E D} (hu : Uᴴ * U = 1) {M : Test Bool D}
    (hM : IsProjectivePOVM M) :
    ∃ N : Test Bool E, IsProjectivePOVM N ∧ pull U N = M := by
  let P := liftR U (M true)
  have hh : P.IsHermitian := ((hM.1.posSemidef true).mul_mul_conjTranspose_same U).isHermitian
  have hs : P*P=P := by
    simp only [P,liftR,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U,hu,Matrix.one_mul,← Matrix.mul_assoc (M true),hM.2]
  have hp : Uᴴ*P*U=M true := by
    simp only [P,liftR,← Matrix.mul_assoc,hu,Matrix.one_mul]
    rw [Matrix.mul_assoc,hu,Matrix.mul_one]
  refine ⟨yes P,yes_projective hh hs,?_⟩
  funext s
  cases s
  · change Uᴴ*(1-P)*U=M false
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,hu,hp,sub_eq_iff_eq_add]
    simpa only [Fintype.sum_bool,add_comm] using hM.1.sum_eq_one.symm
  · exact hp

namespace Three

lemma classical_matrix (i : Fin 3) :
    pay (basisBit (fun y : W 3 => y i)) sgn =
      diagonal (fun y : W 3 => (sgn (y i) : ℂ)) := by
  unfold basisBit pay send
  simp only [Finset.smul_sum]
  rw [sum_comm]
  simp only [smul_ite,smul_zero,sum_ite_eq,mem_univ,↓reduceIte]
  ext x y
  by_cases h : x = y
  · subst y
    simp [compBasis,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul]
  · simp [compBasis,Matrix.sum_apply,Matrix.smul_apply,h]

lemma obs_matrix (i : Fin 3) :
    obs i = fromBlocks (pauli i) 0 0 (diagonal fun y : W 3 => (sgn (y i) : ℂ)) := by
  rw [← proj_pay pauli i,← classical_matrix]
  ext (x|x) (y|y) <;> simp [obs,test,pay,joinM,Matrix.sum_apply,Matrix.smul_apply]

lemma classical_word (x : W 3) : ∃ R : Op Space, density R ∧
    ∀ j, sgn (x j) * ev (test j) R sgn = 1 := by
  have hd : density (compBasis (W 3) x) := density_of_pure (basis_state x)
  refine ⟨_,hd.lift (inc_iso (Sum.inr_injective (α := Qubit))),fun j => ?_⟩
  rw [test,ev_right,binary_score (basisBit_projective _).1 hd.2]
  let f := fun y : W 3 => y j
  change 2 * (basisBit f (f x) * compBasis (W 3) x).trace.re - 1 = 1
  rw [basis_exact]
  norm_num

lemma compatible {b : ℝ} (hb : 1/√3 < b) (hb' : b ≤ 2-√2)
    (Q : Test (W 3) Space) (hQ : IsPOVM Q) :
    ∃ R : W 3 → Op Space, (∀ x, density (R x)) ∧
      (∀ x j, b ≤ sgn (x j) * ev (test j) (R x) sgn) ∧
      ∃ x i, score x i Q (R x) < b^2 := by
  have he := (n3_universal_operator_failure b hb hb').2.2
  have h : ¬ ∀ x : W 3, ∀ S : Op Space, density S →
      (∀ j, b ≤ sgn (x j) * ev (test j) S sgn) → ∀ i, b^2 ≤ score x i Q S :=
    fun h => he ⟨Q,hQ,h⟩
  push Not at h
  obtain ⟨x,S,hs,hx,i,hi⟩ := h
  choose C hC hc using classical_word
  let R (y : W 3) := if y=x then S else C y
  refine ⟨R,fun y => ?_,fun y j => ?_,x,i,by simpa [R] using hi⟩
  · unfold R
    split
    · exact hs
    · exact hC _
  · unfold R
    split
    · next hy => subst y; exact hx j
    · rw [hc]
      linarith [show 1 < √(2:ℝ) by norm_num [Real.lt_sqrt]]

end Three
end Frontier

open Frontier Frontier.Three in
theorem n3_no_state_independent_decoder (m : ℕ) (hm : 4 ≤ m) :
    ∃ T : Fin 3 → Test Bool (W m), (∀ i, IsProjectivePOVM (T i)) ∧
    ∀ b : ℝ, 1/√3 < b → b ≤ 2-√2 → ∀ Q, IsPOVM Q →
      ∃ ρ, IsQRAC 3 m ((1+b)/2) ρ ∧
        (∀ x i, (1+b)/2 ≤ (T i (x i) * ρ x).trace.re) ∧
        ∃ x i, 2*((1+b)/2)*(1-(1+b)/2) < bitError Q ρ x i := by
  have hcard : Fintype.card Space ≤ Fintype.card (W m) := by
    rw [card_words]
    exact (show Fintype.card Space ≤ 2^4 by norm_num [Space,Qubit,W]).trans
      (Nat.pow_le_pow_right (by decide) hm)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard
  let U := inc f
  have hu : Uᴴ*U=1 := inc_iso f.injective
  choose T hT ht using fun i => extend_binary hu (test_sharp i)
  refine ⟨T,hT,fun b hb hb' Q hQ => ?_⟩
  obtain ⟨R,hR,hx,x,i,hi⟩ := compatible hb hb' _ (hQ.pull hu)
  let ρ := fun y => liftR U (R y)
  have hd (y) : density (ρ y) := (hR y).lift hu
  have hs (y j) : (1+b)/2 ≤ (T j (y j) * ρ y).trace.re := by
    rw [show ρ y = liftR U _ from rfl,pull_prob,ht]
    have ht' := binary_score (test_sharp j).1 (hR y).2 (y j)
    linarith only [ht',hx y j]
  refine ⟨ρ,⟨hd,fun j => ⟨_,(hT j).1,fun y => hs y j⟩⟩,hs,x,i,?_⟩
  have h := score_bias (R := ρ) hQ (hd x).2 i
  rw [show ρ x = liftR U _ from rfl,score_lift,bias] at h
  linarith only [h,hi]

end C24
end
