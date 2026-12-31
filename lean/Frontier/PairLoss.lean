import Frontier.Subensemble

/-! Express the two subensembles of a word-coordinate PGM as weighted
error probabilities. All the identities also hold for singular priors. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24.Frontier.Bridge
variable {n : ℕ} {D : Type} [Fintype D] [DecidableEq D]
  {M : Test (W n × Fin n) D} {R : W n → Op D}
  {w : W n → Fin n → ℝ} {H : Op D}

def part (M : Test (W n × Fin n) D) (i : Fin n) (f : Fin n → Bool) (s : Bool) : Op D :=
  ∑ z, if z.1 i = s ∧ f z.2 then M z else 0

lemma part_pos (hm : IsPOVM M) (i : Fin n) (f : Fin n → Bool) (s : Bool) :
    (part M i f s).PosSemidef := by
  apply posSemidef_sum
  intro z _
  split
  · exact hm.posSemidef z
  · exact PosSemidef.zero

lemma part_sub (hm : IsPOVM M) (i : Fin n) (f : Fin n → Bool) (s : Bool) :
    (part M i (fun _ => true) s - part M i f s).PosSemidef := by
  rw [part,part,← sum_sub_distrib]
  apply posSemidef_sum
  intro z _
  by_cases hz : z.1 i = s
  · cases f z.2 <;> simp only [hz,and_self,Bool.false_eq_true,and_false,
      ↓reduceIte,sub_zero,sub_self]
    · exact hm.posSemidef _
    · exact PosSemidef.zero
  · simpa [hz] using (PosSemidef.zero : (0:Op D).PosSemidef)

lemma all_part (hm : IsPOVM M) (i : Fin n) :
    part M i (fun _ => true) true = 1 - part M i (fun _ => true) false := by
  rw [eq_sub_iff_add_eq,part,part,← sum_add_distrib,← hm.sum_eq_one]
  exact sum_congr rfl fun z _ => by cases z.1 i <;> simp

def err (P : Op D) (s : Bool) (R : Op D) :=
  ((if s then P else 1-P) * R).trace.re

lemma err_eq (P : Op D) (s : Bool) {U : Op D} (hU : U.trace = 1) :
    err P s U = (1 - sgn s * ((P-(1-P)) * U).trace.re)/2 := by
  cases s <;> simp only [err,sgn_false,sgn_true,Bool.false_eq_true,↓reduceIte,sub_mul,
    Matrix.one_mul,trace_sub,Complex.sub_re,hU,Complex.one_re] <;> ring

lemma err_send (hm : IsPOVM M) (i : Fin n) (x : W n) {U : Op D} (hU : U.trace = 1) :
    err (part M i (fun _ => true) false) (x i) U =
      (1 - score x i (send M Prod.fst) U)/2 := by
  rw [err_eq _ _ hU,score,ev_send,ev,← all_part hm]
  have he : part M i (fun _ => true) false - part M i (fun _ => true) true =
      pay M (fun z => sgn (z.1 i)) := by
    rw [part,part,← sum_sub_distrib,pay]
    exact sum_congr rfl fun z _ => by cases z.1 i <;> simp
  rw [he]

lemma trace_part (hs : ∀ z, H * M z * H = w z.1 z.2 • R z.1)
    (i : Fin n) (f : Fin n → Bool) (s : Bool) (B : Op D) :
    τ H B (part M i f s) = ∑ x, ∑ j,
      if x i = s ∧ f j then w x j * (B * R x).trace.re else 0 := by
  rw [τ,part,Finset.mul_sum,Finset.sum_mul,trace_sum,Complex.re_sum,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => sum_congr rfl fun j _ => ?_
  by_cases he : x i = s ∧ f j
  · simp only [he,and_self,↓reduceIte,Matrix.mul_assoc B H,Matrix.mul_assoc B (H * _),
      hs,Matrix.mul_smul,trace_smul,Complex.smul_re,smul_eq_mul]
  · simp [he]

lemma loss_part (hs : ∀ z, H * M z * H = w z.1 z.2 • R z.1)
    (i : Fin n) (f : Fin n → Bool) (B : Op D) :
    loss H B (part M i f false) (part M i f true) =
      ∑ x, ∑ j, if f j then w x j * err B (x i) (R x) else 0 := by
  rw [loss,trace_part hs,trace_part hs,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun j _ => by cases x i <;> cases f j <;> simp [err]

lemma loss_one (hs : ∀ z, H * M z * H = w z.1 z.2 • R z.1)
    (i : Fin n) (B : Op D) :
    loss H B (part M i (fun j => j == i) false) (part M i (fun j => j == i) true) =
      ∑ x, w x i * err B (x i) (R x) := by
  simp [loss_part hs]

lemma loss_all (hs : ∀ z, H * M z * H = w z.1 z.2 • R z.1)
    (hm : IsPOVM M) (i : Fin n) (B : Op D) :
    loss H B (part M i (fun _ => true) false) (1 - part M i (fun _ => true) false) =
      ∑ x, ∑ j, w x j * err B (x i) (R x) := by
  rw [← all_part hm,loss_part hs]
  simp

end C24.Frontier.Bridge
end

