import Wave2.GridCode

/-! A real dual inequality for the two coherent summands. No discretization
of the word POVM or spectral rounding of a numerical certificate is used. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24

variable {D E I J Y : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  [Fintype I] [Fintype J] [Fintype Y]

def interference (L : Bank D I) (R : Bank E I) : Op (D ⊕ E) :=
  fromBlocks 0 (L * Rᴴ) (R * Lᴴ) 0

omit [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E] in
lemma interference_sub (L : Bank D I) (R T : Bank E I) :
    interference L R - interference L T = interference L (R-T) := by
  rw [interference,interference,interference,conjTranspose_sub,Matrix.mul_sub,Matrix.sub_mul]
  ext (i|i) (j|j) <;> simp

omit [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E] in
lemma interference_sum {K : Type} [Fintype K] (L : J → Bank D I) (R : K → Bank E I) :
    ∑ j, ∑ k, interference (L j) (R k) = interference (∑ j, L j) (∑ k, R k) := by
  unfold interference
  rw [conjTranspose_sum,conjTranspose_sum,Matrix.sum_mul,Matrix.sum_mul]
  ext (i|i) (j|j) <;>
    simp only [Matrix.sum_apply,fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,
      fromBlocks_apply₂₂,Matrix.zero_apply,sum_const_zero,Matrix.mul_sum]
  rw [sum_comm]

omit [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E] in
lemma interference_dual (L : Bank D I) (R : Bank E I) (s : Bool) :
    (fromBlocks ((9:ℝ) • avg L) 0 0 (avg R) -
      (3*sgn s) • interference L R).PosSemidef := by
  let V := fromRows ((-3*sgn s) • L) R
  have he : fromBlocks ((9:ℝ) • avg L) 0 0 (avg R) -
      (3*sgn s) • interference L R = V * Vᴴ := by
    unfold V interference avg
    rw [conjTranspose_fromRows_eq_fromCols_conjTranspose,conjTranspose_smul,star_trivial,
      fromRows_mul_fromCols,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.smul_mul,Matrix.mul_smul]
    have hs : -3*sgn s * (-3*sgn s) = 9 := by cases s <;> norm_num
    rw [hs]
    ext (i|i) (j|j) <;> simp [Matrix.smul_apply]
  rw [he]
  exact posSemidef_self_mul_conjTranspose _

lemma interference_bound (L : Bank D I) (R : Bank E I)
    {M : Test Y (D ⊕ E)} (hm : IsPOVM M) (f : Y → Bool) :
    3 * ev M (interference L R) (fun y => sgn (f y)) ≤
      9 * (avg L).trace.re + (avg R).trace.re := by
  let H : Op (D ⊕ E) := fromBlocks ((9:ℝ) • avg L) 0 0 (avg R)
  have he (y : Y) : 3 * (sgn (f y) * (M y * interference L R).trace.re) ≤
      (M y * H).trace.re := by
    have h := trace_mul_nonneg (hm.posSemidef y) (interference_dual L R (f y))
    rw [mul_sub,Matrix.mul_smul,trace_sub,trace_smul,Complex.sub_re,Complex.smul_re,
      smul_eq_mul] at h
    unfold H
    linarith only [h]
  rw [ev_sum,Finset.mul_sum]
  apply (sum_le_sum (s := univ) fun y _ => he y).trans_eq
  rw [← Complex.re_sum,← trace_sum,← Finset.sum_mul,hm.sum_eq_one,Matrix.one_mul]
  simp only [H,trace_fromBlocks,trace_smul,Complex.add_re,Complex.smul_re,smul_eq_mul]

lemma tag_orthogonal (a b : E) (hab : a ≠ b) :
    (tag (D := D) a)ᴴ * tag (D := D) b = 0 := by
  ext i j
  simp [tag,inc,Matrix.mul_apply,Ne.symm hab]

lemma tag_sum_gram (f : J → E) (hf : Function.Injective f) :
    (∑ j, tag (D := D) (f j))ᴴ * (∑ j, tag (D := D) (f j)) =
      (Fintype.card J : ℝ) • (1 : Op D) := by
  rw [conjTranspose_sum,Matrix.sum_mul]
  calc
    _ = ∑ _j : J, (1 : Op D) := by
      refine sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_sum,sum_eq_single_of_mem j (mem_univ _),tag_iso]
      exact fun k _ h => tag_orthogonal _ _ (hf.ne (Ne.symm h))
    _ = _ := by rw [sum_const,card_univ,Nat.cast_smul_eq_nsmul]

lemma Frames.opposite {k d : ℕ} (F : Frames k d D) (j : Fin k) (s : Bool) :
    (F.V j s)ᴴ * F.V j (!s) = 0 := by
  have hp : proj F.G j s * proj F.G j (!s) = 0 := by
    rw [proj,proj,sgn_not,smul_mul_smul_comm,add_mul,Matrix.one_mul,
      mul_add,Matrix.mul_one,smul_mul_smul_comm,F.hg.square]
    cases s <;> simp only [sgn_true,sgn_false] <;> module
  have he := congrArg (fun T => (F.V j s)ᴴ * T * F.V j (!s)) hp
  simp only [← F.span,Matrix.mul_zero,Matrix.zero_mul,Matrix.mul_assoc] at he
  rw [F.iso,Matrix.mul_one,← Matrix.mul_assoc,F.iso,Matrix.one_mul] at he
  exact he

lemma Frames.diff_gram {k d : ℕ} (F : Frames k d D) (j : Fin k) :
    (F.V j false - F.V j true)ᴴ * (F.V j false - F.V j true) =
      (2:ℝ) • (1 : Op (Fin d)) := by
  rw [conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,F.iso,F.iso]
  have h0 := F.opposite j false
  have h1 := F.opposite j true
  simp only [Bool.not_false,Bool.not_true] at h0 h1
  rw [h0,h1]
  module

end C24
end
