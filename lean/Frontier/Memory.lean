import Frontier.RankReduction

/-! Equality of the attainable uniform pure-state error guarantees at
two qubits and every larger memory, in the repaired high-bias range. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24
namespace Frontier.PurePair
open Allocation
variable {D E Y : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  [Fintype Y] [DecidableEq Y] {T : Bank E D}

lemma extend (ht : Tᴴ*T=1) (z : Y) {M : Test Y D} (hm : IsPOVM M) :
    ∃ N : Test Y E, IsPOVM N ∧ pull T N = M := by
  let N (y) := T*M y*Tᴴ + if y=z then 1-T*Tᴴ else 0
  refine ⟨N,⟨fun y => ?_,?_⟩,?_⟩
  · apply ((hm.posSemidef y).mul_mul_conjTranspose_same T).add
    split
    · exact complement ht
    · exact PosSemidef.zero
  · unfold N
    rw [sum_add_distrib,← Matrix.sum_mul,← Matrix.mul_sum,hm.sum_eq_one,Matrix.mul_one,
      sum_ite_eq',ite_eq_left (mem_univ _),add_sub_cancel]
  · funext y
    have hz : (1-T*Tᴴ)*T=0 := by
      rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,ht,Matrix.mul_one,sub_self]
    unfold pull N
    rw [Matrix.mul_add,Matrix.add_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,ht,
      Matrix.one_mul,Matrix.mul_assoc,ht,Matrix.mul_one,Matrix.mul_assoc]
    split
    · rw [hz,Matrix.mul_zero,add_zero]
    · rw [Matrix.zero_mul,Matrix.mul_zero,add_zero]

omit [DecidableEq D] [DecidableEq E] in
lemma error_lift {n : ℕ} (R : W n → Op D) (M : Test (W n) E) (x : W n) (i : Fin n) :
    bitError M (fun y => liftR T (R y)) x i = bitError (pull T M) R x i := by
  simp only [bitError,pull_prob]

variable {m k : ℕ} {a b : ℝ}

lemma lift_pure {A : Bank (W m) (W k)} (ha : Aᴴ*A=1)
    {ρ : W 2 → Op (W k)} (hρ : IsPureQRAC 2 k a ρ) :
    IsPureQRAC 2 m a (fun y => liftR A (ρ y)) := by
  refine ⟨fun x => ?_,fun i => ?_⟩
  · have h : state (ρ x) := by
      obtain ⟨v,_,hv⟩ := hρ.pure x
      exact ⟨⟨v,hv⟩,(hρ.isQRAC.density _).2⟩
    exact (h.lift ha).pure
  · obtain ⟨M,hm,h⟩ := hρ.decodable i
    obtain ⟨N,hn,he⟩ := extend ha false hm
    exact ⟨N,hn,fun x => by rw [pull_prob,he]; exact h x⟩

lemma compress (hb : 4/5 < b) {ρ : W 2 → Op (W m)} (hρ : IsPureQRAC 2 m ((1+b)/2) ρ) :
    ∃ (A : Bank (W m) (W 2)) (σ : W 2 → Op (W 2)), Aᴴ*A=1 ∧
      IsPureQRAC 2 2 ((1+b)/2) σ ∧ ρ=(fun x => liftR A (σ x)) := by
  obtain ⟨T,S,ht,hv,hs⟩ := n2_rank_two_reduction m b hb ρ hρ
  let U := inc words
  have hu : Uᴴ*U=1 := inc_iso words.injective
  have hu' : U*Uᴴ=1 := by
    have he : Uᴴ = inc words.symm := by
      ext i j
      simp [U,inc,words.eq_symm_apply,eq_comm]
    simpa only [conjTranspose_conjTranspose] using
      (show Uᴴᴴ * Uᴴ = 1 by rw [he,inc_iso words.symm.injective])
  let A := T * Uᴴ
  let σ (x) := ket (U*S) (words.symm x)
  have ha : Aᴴ*A=1 := by
    unfold A
    rw [conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,Matrix.mul_assoc U Tᴴ T,
      ht,Matrix.mul_one,hu']
  have heq : ρ = fun x => liftR A (σ x) := by
    funext x
    obtain ⟨y,rfl⟩ := words.surjective x
    unfold σ
    rw [Equiv.symm_apply_apply,liftR,← ket_mul,show A = T*Uᴴ from rfl,
      ← Matrix.mul_assoc,Matrix.mul_assoc T Uᴴ U,hu,Matrix.mul_one]
    exact hv _
  refine ⟨A,σ,ha,⟨fun x => ?_,fun i => ?_⟩,heq⟩
  · have hh : state (σ x) := by
      refine ⟨⟨(U*S).col (words.symm x),rfl⟩,?_⟩
      unfold σ
      rw [ket_norm,conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Sᴴ Uᴴ U,hu,
        Matrix.mul_one,hs.norm]
    exact hh.pure
  · obtain ⟨M,hm,h⟩ := hρ.decodable i
    refine ⟨_,hm.pull ha,fun x => ?_⟩
    rw [← pull_prob]
    have hi := h x
    rwa [heq] at hi

end Frontier.PurePair

def PureErrorAt (m : ℕ) (p a : ℝ) :=
  ∀ ρ, IsPureQRAC 2 m p ρ → ∃ Q, IsPOVM Q ∧ ∀ x i, bitError Q ρ x i ≤ a

open Frontier.PurePair in
theorem n2_pure_memory_equivalence (m : ℕ) (hm : 2 ≤ m) (b : ℝ) (hb : 4/5 < b) (a : ℝ) :
    PureErrorAt m ((1+b)/2) a ↔ PureErrorAt 2 ((1+b)/2) a := by
  constructor
  · intro h ρ hρ
    have hc : Fintype.card (W 2) ≤ Fintype.card (W m) := by
      rw [card_words,card_words]
      exact Nat.pow_le_pow_right (by decide) hm
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
    have he := inc_iso e.injective
    obtain ⟨M,hM,hs⟩ := h _ (lift_pure he hρ)
    exact ⟨_,hM.pull he,fun x i => (error_lift ρ M x i).symm.trans_le (hs x i)⟩
  · intro h ρ hρ
    obtain ⟨A,σ,ha,hσ,he⟩ := compress hb hρ
    obtain ⟨M,hm,hh⟩ := h _ hσ
    obtain ⟨N,hn,he'⟩ := extend ha (fun _ => false) hm
    exact ⟨N,hn,fun x i => by rw [he,error_lift,he']; exact hh x i⟩

end C24
end

