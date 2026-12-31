import Wave2.Projective

/-! Completing a family of distinguished inputs inside a fixed qubit budget. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24

variable {n m r : ℕ} {b p : ℝ}
variable {D E I J : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]

structure Sharp (x : I → J → Bool) (R : I → Op D) (p : ℝ) : Prop where
  norm : ∀ u, state (R u)
  sep : ∀ i, ∃ M : Test Bool D, IsProjectivePOVM M ∧ ∀ u, p ≤ (M (x u i) * R u).trace.re

structure Hard (x : I → W n) (R : I → Op D) (p b : ℝ) : Prop extends Sharp x R p where
  bound : ∀ M : Test (W n) D, IsPOVM M → ∃ u i, score (x u) i M (R u) ≤ b

lemma Sharp.toQRAC {R : W n → Op (W m)} (h : Sharp id R p) :
    IsProjectivePureQRAC n m p R := ⟨fun u => (h.norm u).pure,h.sep⟩

lemma Sharp.relabel {x : I → J → Bool} {R : I → Op D} (h : Sharp x R p) (e : D ≃ E) :
    Sharp x (fun u => liftR (inc e) (R u)) p := by
  let U := inc e
  have hi : Uᴴ * U = 1 := inc_iso e.injective
  have hu : U * Uᴴ = 1 := by
    have he : Uᴴ = inc e.symm := by
      ext i j
      simp [U,inc,e.eq_symm_apply,eq_comm]
    simpa only [conjTranspose_conjTranspose] using
      (show Uᴴᴴ * Uᴴ = 1 by rw [he,inc_iso e.symm.injective])
  refine ⟨fun u => (h.norm u).lift hi,fun i => ?_⟩
  obtain ⟨M,hM,hx⟩ := h.sep i
  refine ⟨pull Uᴴ M,hM.pull (by rw [conjTranspose_conjTranspose,hu])
    (by rw [conjTranspose_conjTranspose,hi]),fun u => ?_⟩
  rw [pull_prob]
  change p ≤ (pull U (pull Uᴴ M) _ * _).trace.re
  simp only [pull,conjTranspose_conjTranspose,← Matrix.mul_assoc,hi,Matrix.one_mul]
  rw [Matrix.mul_assoc (M _),hi,Matrix.mul_one]
  exact hx u

lemma Sharp.join {x : I → J → Bool} {R : I → Op D} {S : (J → Bool) → Op E}
    (h : Sharp x R p) (hx : Function.Injective x) (f : Sharp id S p) :
    ∃ T : (J → Bool) → Op (D ⊕ E), Sharp id T p ∧
      ∀ u, T (x u) = liftR (inc Sum.inl) (R u) := by
  classical
  let A := inc (Sum.inl : D → D ⊕ E)
  let B := inc (Sum.inr : E → D ⊕ E)
  have ha : Aᴴ * A = 1 := inc_iso Sum.inl_injective
  have hb : Bᴴ * B = 1 := inc_iso Sum.inr_injective
  let T (y : J → Bool) := if hy : ∃ u, x u = y then liftR A (R hy.choose) else liftR B (S y)
  refine ⟨T,⟨fun y => ?_,fun i => ?_⟩,fun u => ?_⟩
  · unfold T
    split
    · exact (h.norm _).lift ha
    · exact (f.norm _).lift hb
  · obtain ⟨M,hM,hm⟩ := h.sep i
    obtain ⟨N,hN,hn⟩ := f.sep i
    refine ⟨joinM M N,hM.joinM hN,fun y => ?_⟩
    unfold T
    split_ifs with hy
    · rw [pull_prob]
      have hleft : pull A (joinM M N) = M := by funext t; unfold A; rw [pull,inc_pull]; rfl
      rw [hleft]
      simpa only [hy.choose_spec,id_eq] using hm hy.choose
    · rw [pull_prob]
      have hright : pull B (joinM M N) = N := by funext t; unfold B; rw [pull,inc_pull]; rfl
      rw [hright]
      exact hn y
  · have he : ∃ v, x v = x u := ⟨u,rfl⟩
    rw [show T (x u) = _ from dite_eq_left he,hx he.choose_spec]

lemma Hard.extend {x : I → W n} {R : I → Op D} {S : W n → Op E}
    (h : Hard x R p b) (hx : Function.Injective x) (f : Sharp id S p) :
    ∃ T : W n → Op (D ⊕ E), Hard id T p b := by
  obtain ⟨T,hT,ht⟩ := h.toSharp.join hx f
  refine ⟨T,hT,fun M hM => ?_⟩
  obtain ⟨u,i,hu⟩ := h.bound _ (hM.pull (inc_iso Sum.inl_injective))
  exact ⟨x u,i,by rw [ht,score_lift]; exact hu⟩

lemma Hard.fit {R : W n → Op D} (h : Hard id R p b) (hc : Fintype.card D ≤ 2^m) :
    ∃ S : W n → Op (W m), IsProjectivePureQRAC n m p S ∧
      ∀ Q, IsPOVM Q → ∃ x i, (1-b)/2 ≤ bitError Q S x i := by
  let E := Fin (2^m - Fintype.card D)
  let e : D ⊕ E ≃ W m := Fintype.equivOfCardEq (by simp [E,W,Nat.add_sub_of_le hc])
  let A := inc (Sum.inl : D → D ⊕ E)
  have ha : Aᴴ * A = 1 := inc_iso Sum.inl_injective
  let T (x : W n) := liftR A (R x)
  have ht : Sharp id T p := by
    refine ⟨fun x => (h.norm x).lift ha,fun i => ?_⟩
    obtain ⟨M,hM,hm⟩ := h.sep i
    let N : Test Bool E := fun y => if false = y then 1 else 0
    have hN : IsProjectivePOVM N := const_projective false
    refine ⟨joinM M N,hM.joinM hN,fun x => ?_⟩
    have hleft : pull A (joinM M N) = M := by funext t; unfold A; rw [pull,inc_pull]; rfl
    unfold T
    rw [pull_prob,hleft]
    exact hm x
  let S := fun x => liftR (inc e) (T x)
  have hs : IsProjectivePureQRAC n m p S := (ht.relabel e).toQRAC
  refine ⟨S,hs,fun Q hQ => ?_⟩
  obtain ⟨x,i,hi⟩ := h.bound _ ((hQ.pull (inc_iso e.injective)).pull ha)
  have hv : score x i Q (S x) ≤ b := by
    rw [show S x = liftR (inc e) (liftR A (R x)) from rfl,score_lift,score_lift]
    exact hi
  rw [score_bias hQ (hs.isQRAC.density x).2,bias] at hv
  exact ⟨x,i,by linarith⟩

lemma ClassicalCode.sharp (h : ClassicalCode n r p) :
    ∃ S : W n → Op (Fin (2^r)), Sharp id S p := by
  obtain ⟨o,ho⟩ := h
  choose d hd ht hb using ho
  let U : Bank (Fin (2^r)) (W n) := Matrix.of fun a x => ↑(√(d x a))
  have e (x a) : ket U x a a = (d x a : ℂ) := by
    simp only [ket_apply,U,of_apply,Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,
      Real.mul_self_sqrt (hd x a)]
  have hu : UnitBank U := by
    intro x
    simp only [trace,diag_apply,e,← Complex.ofReal_sum,ht,Complex.ofReal_one]
  refine ⟨ket U,fun x => hu.state x,fun i => ?_⟩
  let N := basisBit (fun a => o a i)
  have hN : IsProjectivePOVM N := basisBit_projective _
  refine ⟨N,hN,fun x => ?_⟩
  have he := binary_score hN.1 (hu x) (x i)
  unfold N at he ⊢
  rw [basisBit,ev_send,ev_sum] at he
  simp only [basis_prob,e,Complex.ofReal_re] at he
  rw [id_eq,basisBit]
  linarith only [he,hb x i]

lemma Performance.dilate {x : I → W n} {R : I → Op D} (h : Performance x R p b) :
    ∃ S : I → Op (D ⊕ D), Hard x S p b := by
  let U := inc (Sum.inl : D → D ⊕ D)
  have hu : Uᴴ * U = 1 := inc_iso Sum.inl_injective
  refine ⟨fun u => liftR U (R u),⟨fun u => (h.norm u).lift hu,fun i => ?_⟩,fun M hM => ?_⟩
  · obtain ⟨M,hM,hm⟩ := h.sep i
    obtain ⟨P,hP,he⟩ := binary_dilation (hM.send (fun y => y i))
    refine ⟨P,hP,fun u => ?_⟩
    have hs := binary_score (hM.send (fun y => y i)) (h.norm u).2 (x u i)
    rw [ev_send] at hs
    rw [pull_prob,he]
    have hv := hm u
    unfold score at hv
    linarith
  · obtain ⟨u,i,hi⟩ := h.bound _ (hM.pull hu)
    exact ⟨u,i,by rw [score_lift]; exact hi⟩

end C24
end
