import Frontier.Rays

/-! Transport of mixed-state witnesses. The separate guarantee is allowed
to depend on both the input label and the requested coordinate. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24
def IsProjectiveQRAC (n m : ℕ) (p : ℝ) (ρ : W n → Op (W m)) : Prop :=
  (∀ x, (ρ x).PosSemidef ∧ (ρ x).trace = 1) ∧
    ∀ i, ∃ M : Test Bool (W m), IsProjectivePOVM M ∧
      ∀ x, p ≤ (M (x i) * ρ x).trace.re

namespace Frontier
variable {n m : ℕ} {D E I : Type} [Fintype D] [DecidableEq D]
  [Fintype E] [DecidableEq E] {P : Prop} {x : I → W n}
  {R : I → Op D} {S : I → Op E} {f g : I → Fin n → ℝ} {a b p : ℝ}

def density (R : Op D) := R.PosSemidef ∧ R.trace = 1

def mix (a : ℝ) (R : Op D) (S : Op E) : Op (D ⊕ E) :=
  fromBlocks (a • R) 0 0 ((1-a) • S)

omit [DecidableEq D] [DecidableEq E] in
lemma density.mix {R : Op D} {S : Op E} (hr : density R) (hs : density S)
    (ha : 0 ≤ a) (ha' : a ≤ 1) : density (mix a R S) := by
  refine ⟨fromBlocks_posSemidef (hr.1.smul ha) (hs.1.smul (sub_nonneg.mpr ha')) ,?_⟩
  rw [Frontier.mix,trace_fromBlocks,trace_smul,trace_smul,hr.2,hs.2]
  simp [Complex.real_smul]

lemma ev_mix {Y : Type} [Fintype Y] (M : Test Y (D ⊕ E)) (R : Op D) (S : Op E)
    (h : Y → ℝ) (a : ℝ) :
    ev M (mix a R S) h = a * ev (fun y => (M y).toBlocks₁₁) R h +
      (1-a) * ev (fun y => (M y).toBlocks₂₂) S h := by
  rw [mix,ev_blocks,ev_smul,ev_smul]

lemma score_mix (M : Test (W n) (D ⊕ E)) (R : Op D) (S : Op E)
    (x : W n) (i : Fin n) (a : ℝ) :
    score x i M (mix a R S) = a * score x i (fun y => (M y).toBlocks₁₁) R +
      (1-a) * score x i (fun y => (M y).toBlocks₂₂) S := by
  rw [score,ev_mix,score,score]
  ring

structure Sep (P : Prop) (x : I → W n) (R : I → Op D) (f : I → Fin n → ℝ) : Prop where
  den : ∀ u, density (R u)
  sep : ∀ i, ∃ M : Test Bool D, IsPOVM M ∧ (P → IsProjectivePOVM M) ∧
    ∀ u, f u i ≤ sgn (x u i) * ev M (R u) sgn

lemma Sep.weaken (h : Sep P x R f) {Q : Prop} (hp : Q → P) (hf : ∀ u i, g u i ≤ f u i) :
    Sep Q x R g := by
  refine ⟨h.den,fun i => ?_⟩
  obtain ⟨M,hM,hP,hi⟩ := h.sep i
  exact ⟨M,hM,hP ∘ hp,fun u => (hf u i).trans (hi u)⟩

lemma Sep.mix (h : Sep P x R f) (k : Sep P x S g) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    Sep P x (fun u => mix a (R u) (S u)) (fun u i => a*f u i + (1-a)*g u i) := by
  refine ⟨fun u => (h.den u).mix (k.den u) ha ha',fun i => ?_⟩
  obtain ⟨M,hM,hP,hi⟩ := h.sep i
  obtain ⟨N,hN,hQ,hj⟩ := k.sep i
  refine ⟨joinM M N,hM.joinM hN,fun hp => (hP hp).joinM (hQ hp),fun u => ?_⟩
  rw [Frontier.mix,ev_join,ev_smul,ev_smul]
  linarith only [mul_le_mul_of_nonneg_left (hi u) ha,
    mul_le_mul_of_nonneg_left (hj u) (sub_nonneg.mpr ha')]

lemma Sep.classical (x : I → W n) (g : I → D) (o : D → W n) (ho : ∀ i, o (g i) = x i) :
    Sep P x (fun u => compBasis D (g u)) (fun _ _ => 1) := by
  refine ⟨fun _ => density_of_pure (basis_state _),fun i => ?_⟩
  let k := fun d => o d i
  have h := basisBit_projective k
  refine ⟨_,h.1,fun _ => h,fun u => ?_⟩
  rw [← ho u,binary_score h.1 (basis_state _).2]
  change 1 ≤ 2*(basisBit k (k (g u)) * compBasis D (g u)).trace.re-1
  rw [basis_exact]
  norm_num

lemma Sep.ofSharp (h : Sharp x R p) : Sep P x R (fun _ _ => 2*p-1) := by
  refine ⟨fun u => density_of_pure (h.norm u),fun i => ?_⟩
  obtain ⟨M,hM,hi⟩ := h.sep i
  refine ⟨M,hM.1,fun _ => hM,fun u => ?_⟩
  rw [binary_score hM.1 (h.norm u).2]
  linarith only [hi u]

lemma Sep.changeIndex {J : Type} (h : Sep P x R f) (e : J → I) :
    Sep P (x ∘ e) (R ∘ e) (f ∘ e) := by
  refine ⟨fun j => h.den (e j),fun i => ?_⟩
  obtain ⟨M,hM,hP,hi⟩ := h.sep i
  exact ⟨M,hM,hP,fun j => hi (e j)⟩

lemma Sep.fit {R : W n → Op D} (h : Sep P id R (fun _ _ => 2*p-1))
    (hc : Fintype.card D ≤ 2^m)
    (cap : ∀ M, IsPOVM M → ∃ x i, score x i M (R x) ≤ b) :
    ∃ ρ : W n → Op (W m), IsQRAC n m p ρ ∧ (P → IsProjectiveQRAC n m p ρ) ∧
      ∀ Q, IsPOVM Q → ∃ x i, bias Q ρ x i ≤ b := by
  let E := Fin (2^m - Fintype.card D)
  let e : D ⊕ E ≃ W m := Fintype.equivOfCardEq (by simp [E,W,Nat.add_sub_of_le hc])
  let A := inc (Sum.inl : D → D ⊕ E)
  let U := inc e
  have ha : Aᴴ * A = 1 := inc_iso Sum.inl_injective
  have hu : Uᴴ * U = 1 := inc_iso e.injective
  have hv : U * Uᴴ = 1 := by
    have he : Uᴴ = inc e.symm := by ext i j; simp [U,inc,e.eq_symm_apply,eq_comm]
    simpa only [conjTranspose_conjTranspose] using
      (show Uᴴᴴ * Uᴴ = 1 by rw [he,inc_iso e.symm.injective])
  let ρ := fun x => liftR U (liftR A (R x))
  have ht (x) : density (ρ x) := by
    refine ⟨((h.den x).1.mul_mul_conjTranspose_same A).mul_mul_conjTranspose_same U,?_⟩
    rw [show ρ x = _ from rfl,trace_lift hu,trace_lift ha,(h.den x).2]
  have sep (i : Fin n) : ∃ Q : Test Bool (W m), IsPOVM Q ∧ (P → IsProjectivePOVM Q) ∧
      ∀ x, p ≤ (Q (x i) * ρ x).trace.re := by
    obtain ⟨M,hM,hP,hi⟩ := h.sep i
    let N : Test Bool E := fun y => if false = y then 1 else 0
    have hN : IsProjectivePOVM N := const_projective false
    let L := joinM M N
    have hL : IsPOVM L := hM.joinM hN.1
    let Q := pull Uᴴ L
    have hu' : Uᴴᴴ * Uᴴ = 1 := by rw [conjTranspose_conjTranspose,hv]
    have hQ : IsPOVM Q := hL.pull hu'
    have he : pull U Q = L := by
      funext y
      simp only [Q,pull,conjTranspose_conjTranspose,← Matrix.mul_assoc,hu,Matrix.one_mul]
      rw [Matrix.mul_assoc,hu,Matrix.mul_one]
    refine ⟨Q,hQ,fun hp => ((hP hp).joinM hN).pull hu'
      (by rw [conjTranspose_conjTranspose,hu]),fun x => ?_⟩
    have hs := binary_score hQ (ht x).2 (x i)
    have he' : ev Q (ρ x) sgn = ev M (R x) sgn := by
      change ev Q (U * _ * Uᴴ) sgn = _
      rw [← ev_pull,he]
      exact ev_left _ _ _ _
    rw [he'] at hs
    have hx := hi x
    rw [id_eq] at hx
    linarith only [hx,hs]
  refine ⟨ρ,⟨ht,fun i => ?_⟩,fun hp => ⟨ht,fun i => ?_⟩,fun Q hQ => ?_⟩
  · obtain ⟨M,hM,_,hi⟩ := sep i
    exact ⟨M,hM,hi⟩
  · obtain ⟨M,_,hM,hi⟩ := sep i
    exact ⟨M,hM hp,hi⟩
  · obtain ⟨x,i,hi⟩ := cap _ ((hQ.pull hu).pull ha)
    exact ⟨x,i,by rw [← score_bias hQ (ht x).2]; unfold ρ; rw [score_lift,score_lift]; exact hi⟩

lemma mixed_refutation {ρ : W n → Op (W m)} (h : IsQRAC n m p ρ)
    (cap : ∀ Q, IsPOVM Q → ∃ x i, bias Q ρ x i ≤ b)
    (hb : b < (2*p-1)^2) : ¬ PointwiseConjectureAt n m p := by
  intro hc
  obtain ⟨Q,hQ,hx⟩ := hc ρ h
  obtain ⟨x,i,hi⟩ := cap Q hQ
  rw [bias] at hi
  linarith only [hb,hi,hx x i]

end Frontier
end C24
end
