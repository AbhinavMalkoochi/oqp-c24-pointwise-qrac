import Frontier.ConeVectors
import Frontier.ConeBound

/-! The two additional rational rays are decoded in the same ambient space.
The last unused coordinate of that space carries no input. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24.Frontier.Cone

variable {n : ℕ} {D I : Type} [Fintype D] [DecidableEq D] {p r : ℝ}

structure Readout (x : I → W n) (R : I → Op D) (P : Fin n → Op D) (p : ℝ) : Prop where
  norm : ∀ i, state (R i)
  herm : ∀ i, (P i).IsHermitian
  sq : ∀ i, P i * P i = P i
  ok : ∀ i j, p ≤ (yes (P j) (x i j) * R i).trace.re

lemma Readout.sharp {x : I → W n} {R : I → Op D} {P : Fin n → Op D}
    (h : Readout x R P p) : Sharp x R p :=
  ⟨h.norm,fun i => ⟨_,yes_projective (h.herm i) (h.sq i),fun j => h.ok j i⟩⟩

def extra (P B : Op D) (s : Bool) := if s then P+B else P

lemma Readout.grow {x : I → W n} {R : I → Op D} {P : Fin n → Op D}
    (h : Readout x R P p) (hp : p ≤ 1) (y : W n) {B : Op D}
    (hb : state B) (hs : B*B = B) (hR : ∀ i, B * R i = 0) (hP : ∀ i, B * P i = 0) :
    Readout (Option.elim · y x) (Option.elim · B R) (fun i => extra (P i) B (y i)) p := by
  have hh := (density_of_pure hb).1.isHermitian
  refine ⟨?_,?_,?_,?_⟩
  · rintro (_|i)
    · exact hb
    · exact h.norm i
  · intro i
    unfold extra
    split
    · exact (h.herm i).add hh
    · exact h.herm i
  · intro i
    unfold extra
    split
    · rw [add_mul,mul_add,mul_add,h.sq,hP,hs,orth_rev hh (h.herm i) (hP i),add_zero,zero_add]
    · exact h.sq i
  · rintro (_|i) j
    · change p ≤ (yes (extra (P j) B (y j)) (y j) * B).trace.re
      cases y j <;>
        simp [extra,yes,sub_mul,add_mul,orth_rev hh (h.herm j) (hP j),hs,hb.2,hp]
    · change p ≤ (yes (extra (P j) B (y j)) (x i j) * R i).trace.re
      have hi := h.ok i j
      cases hy : y j <;> cases hx : x i j <;>
        simp [extra,yes,sub_mul,add_mul,hR,hx] at hi ⊢ <;> exact hi

namespace Shape
variable (A : Shape n p r)

def core : Option (Fin n) → Op (Space n)
  | none => ray A.uVec A.K
  | some i => ray (A.v i) A.K

def test (i : Fin n) := ray (A.tVec i) A.L

lemma readout : Readout key A.core A.test p := by
  have hn (j) : state (A.core j) := by
    cases j with
    | none => exact ray_state A.hk A.u_self
    | some i => exact ray_state A.hk (A.v_self i)
  refine ⟨hn,fun _ => ray_herm _ _,fun i => ray_proj A.hl (A.t_self i),fun i j => ?_⟩
  apply yes_correct (hn i).2
  cases i with
  | none =>
    change (ray (A.tVec j) A.L * ray A.uVec A.K).trace.re ≤ 1-p
    rw [tVec,uVec,ray_prob (A.line_dot _ _ _ _ _ _),mul_zero,zero_mul,zero_add]
    exact A.hzero
  | some i =>
    simp only [key,hot,core,test,tVec,v,ray_prob (A.line_dot _ _ _ _ _ _),decide_eq_true_eq]
    split
    · exact A.hhit
    · exact A.hmiss

def label (a b : W n) := (fun j : Option (Option (Option (Fin n))) =>
  Option.elim j b (Option.elim · a key))

def full (j : Option (Option (Option (Fin n)))) :=
  Option.elim j (ray A.e 2) (Option.elim · (ray (flat n) n) A.core)

lemma sharp (hp : p ≤ 1) (a b : W n) : Sharp (label a b) A.full p := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt A.o.isLt
  have hf : star (flat n) ⬝ᵥ flat n = ((n:ℝ) : ℂ) := by simpa using flat_self n
  have h := A.readout.grow hp a (ray_state hn hf) (ray_proj hn hf)
    (by rintro (_|i) <;> apply ray_orth <;> exact flat_dot _ _ _)
    (fun _ => ray_orth (flat_dot _ _ _))
  apply Readout.sharp (h.grow hp b (ray_state (by norm_num) A.e_self)
    (ray_proj (by norm_num) A.e_self) ?_ ?_)
  · rintro (_|(_|i))
    · exact orth_rev (ray_herm _ _) (ray_herm _ _) (ray_orth (flat_dot _ _ _))
    · exact ray_orth (A.e_line _ _ _)
    · exact ray_orth (A.e_line _ _ _)
  · intro i
    unfold extra
    split
    · rw [mul_add]
      exact add_eq_zero_iff_eq_neg.mpr (by
        have h1 : ray A.e 2 * A.test i = 0 := ray_orth (A.e_line _ _ _)
        have h2 : ray A.e 2 * ray (flat n) n = 0 :=
          orth_rev (ray_herm _ _) (ray_herm _ _) (ray_orth (flat_dot _ _ _))
        rw [h1,h2,neg_zero])
    · exact ray_orth (A.e_line _ _ _)

lemma witness (T : Cert n) (A : Shape n p T.r) (hp : p ≤ 1) (a b : W n)
    (hi : Function.Injective (label a b)) (hc : n+3 ≤ 2^n) :
    ∃ ρ : W n → Op (W n), IsProjectivePureQRAC n n p ρ ∧
      ∀ Q, IsPOVM Q → ∃ x i, T.value ≤ bitError Q ρ x i := by
  have hh : Hard (label a b) A.full p (1-2*T.value) := by
    refine ⟨A.sharp hp a b,fun M hm => ?_⟩
    rcases T.obstruction hm A.v_sum A.hk (ray_state A.hk A.u_self).2
        (fun i => (ray_state A.hk (A.v_self i)).2) with ⟨j,hj⟩ | ⟨i,j,hj⟩
    · exact ⟨some (some none),j,hj⟩
    · exact ⟨some (some (some i)),j,hj⟩
  have hd : Fintype.card (Space n) +
      (2^n - Fintype.card (Option (Option (Option (Fin n))))) ≤ 2^n := by
    simp only [Space,Fintype.card_sum,Fintype.card_option,Fintype.card_fin]
    omega
  simpa only [show (1-(1-2*T.value))/2 = T.value by ring] using
    (complete (m := n) hh hi hp hd)

end Shape
end C24.Frontier.Cone
end
