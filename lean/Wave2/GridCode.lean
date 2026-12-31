import Wave2.Grid

/-! Each direction reveals all but one coordinate. A Clifford eigenvector
encodes the scored bit inside the hidden coordinate. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24

structure Frames (k d : ℕ) (D : Type) [Fintype D] [DecidableEq D] where
  G : Fin k → Op D
  hg : IsClifford G
  hc : Fintype.card D = 2 * d
  V : Fin k → Bool → Bank D (Fin d)
  iso : ∀ j s, (V j s)ᴴ * V j s = 1
  span : ∀ j s, V j s * (V j s)ᴴ = proj G j s

variable {r k d : ℕ} {D : Type} [Fintype D] [DecidableEq D]

lemma frames_exist (q : ℕ) : Nonempty (Frames (2*q+3) (2^q) (Fin (2^(q+1)))) := by
  obtain ⟨G,hg⟩ := exists_clifford q
  have h : Fintype.card (Fin (2^(q+1))) = 2 * Fintype.card (Fin (2^q)) := by
    rw [Fintype.card_fin,Fintype.card_fin,pow_succ,mul_comm]
  choose V hi hv using hg.frame h
  exact ⟨G,hg,by simpa using h,V,hi,hv⟩

variable (F : Frames k d D)

lemma Frames.hit (j : Fin k) (s : Bool) (l : Fin d) :
    (proj F.G j s * pureV ((F.V j s).col l)).trace = 1 := by
  have h : proj F.G j s * F.V j s = F.V j s := by
    rw [← F.span,Matrix.mul_assoc,F.iso,Matrix.mul_one]
  change (proj F.G j s * ket (F.V j s) l).trace = 1
  have he : proj F.G j s * ket (F.V j s) l = ket (F.V j s) l := by
    ext a b
    simp only [Matrix.mul_apply,ket_apply,← mul_assoc,← sum_mul]
    rw [← Matrix.mul_apply,h]
  rw [he]
  exact trace_col (F.iso j s) l

lemma Frames.energy (j : Fin k) (s : Bool) (l : Fin d) (i : Fin k) :
    (F.G i * pureV ((F.V j s).col l)).trace.re = if i = j then sgn s else 0 := by
  have ho : UnitBank (1 : Op (Fin d)) :=
    fun z => trace_col (V := (1 : Op (Fin d))) (by simp) z
  change (F.G i * ket (F.V j s) l).trace.re = _
  simpa only [Matrix.mul_one] using frame_ev F.hg (F.iso j s) (F.span j s) ho l i

namespace Grid
set_option synthInstance.maxSize 512

abbrev Block (r k d : ℕ) (D : Type) := D × Label r k d
abbrev Space (r k d : ℕ) (D : Type) := Block r k d D × Fin r

variable [NeZero k] [NeZero d]

def component (u : Label r k d) (s : Bool) (a : Fin r) : Block r k d D → ℂ :=
  phase u.2.2 a • (tag (mask a u) *ᵥ (F.V (u.1 a) s).col (u.2.1 a))

def code (v : Input r k d) : Op (Space r k d D) :=
  pureV (uniformRow (component F v.1 v.2))

lemma component_state (u : Label r k d) (s : Bool) (a : Fin r) :
    pureV (component F u s a) = pureV (tag (mask a u) *ᵥ (F.V (u.1 a) s).col (u.2.1 a)) := by
  rw [component,pureV_scale,phase_sq,one_smul]

lemma component_norm (u : Label r k d) (s : Bool) (a : Fin r) :
    (pureV (component F u s a)).trace = 1 := by
  rw [component_state,pureV_mul,trace_lift (tag_iso _)]
  exact trace_col (F.iso (u.1 a) s) (u.2.1 a)

lemma cancel (s : Bool) (a b : Fin r) (hab : a ≠ b) (u : Label r k d) :
    component F (flip a b u) s a = -component F u s a ∧
    component F (flip a b u) s b = component F u s b := by
  unfold component
  rw [mask_flip _ (Or.inl rfl),mask_flip _ (Or.inr rfl)]
  change phase (toggle u.2.2 a b) a • _ = _ ∧ phase (toggle u.2.2 a b) b • _ = _
  rw [toggle_phase,toggle_other _ hab,neg_smul]
  exact ⟨rfl,rfl⟩

def test (i : Query r k d) (a : Fin r) (u : Label r k d) : Test Bool D :=
  match i with
  | .inl j => if maskKey a j = u.1 then proj F.G (j a)
      else fun b => if false = b then 1 else 0
  | .inr v => fun b => if decide (mask a v = u) = b then 1 else 0

lemma test_pvm (i : Query r k d) (a : Fin r) (u : Label r k d) :
    IsProjectivePOVM (test F i a u) := by
  cases i with
  | inl j =>
    simp only [test]
    split
    · exact F.hg.proj_pvm _
    · exact const_projective _
  | inr => exact const_projective _

set_option maxHeartbeats 600000 in
lemma test_good [NeZero r] (i : Query r k d) (u : Label r k d) (s : Bool) :
    ∃ a b, ∀ j : Fin r, j ≠ a → j ≠ b →
      (flags (test F i j) (bits (u,s) i) * pureV (component F u s j)).trace = 1 := by
  have hs (j : Fin r) := trace_col (F.iso (u.1 j) s) (u.2.1 j)
  cases i with
  | inl l =>
    by_cases he : l = u.1
    · subst l
      refine ⟨0,0,fun j _ _ => ?_⟩
      rw [component_state,flags_prob]
      rw [test,mask,bits,ite_eq_left rfl,ite_eq_left rfl]
      exact F.hit (u.1 j) s (u.2.1 j)
    · obtain ⟨a,ha⟩ := key_apart he
      refine ⟨a,a,fun j hj _ => ?_⟩
      rw [component_state,flags_prob]
      rw [test,mask,bits,ite_eq_right he,ite_eq_right (ha j hj),ite_eq_left rfl,Matrix.one_mul]
      exact hs j
  | inr l =>
    by_cases he : l = u
    · subst l
      refine ⟨0,0,fun j _ _ => ?_⟩
      rw [component_state,flags_prob]
      simp only [test,bits,decide_true,ite_true,Matrix.one_mul]
      exact hs j
    · obtain ⟨a,b,hab⟩ := apart he
      refine ⟨a,b,fun j ha hb => ?_⟩
      rw [component_state,flags_prob]
      simp only [test,bits,decide_eq_false he,decide_eq_false (hab j ha hb),ite_true,
        Matrix.one_mul]
      exact hs j

lemma sharp [NeZero r] {p : ℝ} (hp : 2 ≤ (r:ℝ)*(1-p)) :
    Sharp bits (code (r := r) F) p := by
  refine ⟨fun u => pureV_state (uniformRow_norm (component_norm F u.1 u.2)),fun i => ?_⟩
  have hm (a : Fin r) := IsProjectivePOVM.flags (test_pvm F i a)
  refine ⟨flags fun a => flags (test F i a),IsProjectivePOVM.flags hm,?_⟩
  rintro ⟨u,s⟩
  exact uniformRow_good (M := fun a => flags (test F i a) (bits (u,s) i))
    (fun a => trace_mul_nonneg ((hm a).1.posSemidef _) (pureV_psd _))
    (by simpa using hp) (by simp [NeZero.pos]) (test_good F i u s)

end Grid
end C24
end
