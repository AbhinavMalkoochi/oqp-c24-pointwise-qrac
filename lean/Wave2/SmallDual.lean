import Wave2.SmallBank

/-! The interference cost reduces to two Gram matrices with just two
columns. The remaining diagonal term is a five-generator Clifford sum. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24.Small

variable (F : Family) (j : Fin 5) (s : Bool) (y : W 4) (z : W 6)
  {Y : Type} [Fintype Y]

lemma left_trace : (avg (∑ y, L j y)).trace.re = 32 := by
  have h : Function.Injective (fun y : W 4 => (j,y)) := fun _ _ he => (Prod.mk.inj he).2
  rw [avg,trace_mul_comm]
  unfold L
  rw [tag_sum_gram _ h,trace_smul,trace_one]
  norm_num [W,Complex.smul_re]

def delta (z : W 6) := R F j false z - R F j true z

lemma right_trace : (avg (∑ z, delta F j z)).trace.re = 256 := by
  have hd : (∑ z, delta F j z) =
      (∑ z : W 6, tag (D := Fin 4) z) * (F.V j false - F.V j true) := by
    simp only [delta,R,Matrix.sum_mul,Matrix.mul_sub,sum_sub_distrib]
  rw [hd,avg,trace_mul_comm,conjTranspose_mul,Matrix.mul_assoc,
    ← Matrix.mul_assoc (∑ z : W 6, tag (D := Fin 4) z)ᴴ,
    tag_sum_gram (fun z : W 6 => z) Function.injective_id,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,
    F.diff_gram,trace_smul,trace_smul,trace_one]
  norm_num [W,Complex.smul_re]

lemma cross_cost {M : Test Y Space} (hm : IsPOVM M) (f : Y → Bool) :
    ∑ y, ∑ z, ev M (interference (L j y) (delta F j z)) (fun u => sgn (f u)) ≤
      544 / 3 := by
  simp_rw [ev_of_sum]
  rw [interference_sum]
  have h := interference_bound (∑ y, L j y) (∑ z, delta F j z) hm f
  rw [left_trace,right_trace] at h
  linarith

lemma average : avg (bank F j s y z) = (1/2 : ℝ) •
    (fromBlocks (avg (L j y)) 0 0 (avg (R F j s z)) + interference (L j y) (R F j s z)) := by
  unfold bank avg interference
  rw [conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    Real.mul_self_sqrt (by norm_num),conjTranspose_fromRows_eq_fromCols_conjTranspose,
    fromRows_mul_fromCols,fromBlocks_add,add_zero,zero_add,zero_add,add_zero]

abbrev rightTest (M : Test Y Space) (z : W 6) : Test Y (Fin 4) :=
  pull (tag (D := Fin 4) z) fun u => (M u).toBlocks₂₂

lemma moment_sum (M : Test Y Space) (f : Y → ℝ) :
    ∑ l, ev M (ket (bank F j s y z) l) f =
      (1/2 : ℝ) * (ev (fun u => (M u).toBlocks₁₁) (avg (L j y)) f +
        ev (rightTest M z) (proj F.G j s) f +
        ev M (interference (L j y) (R F j s z)) f) := by
  have ha (U V : Op Space) : ev M (U+V) f = ev M U f + ev M V f := by
    rw [ev,ev,ev,mul_add,trace_add,Complex.add_re]
  have hb : avg (R F j s z) = tag (D := Fin 4) z * proj F.G j s * (tag (D := Fin 4) z)ᴴ := by
    rw [R,avg_mul,← F.span]; rfl
  rw [← ev_avg,average,ev_smul,ha,ev_blocks,hb,rightTest,ev_pull]

lemma paired (M : Test Y Space) (f : Y → ℝ) :
    ∑ l, (ev M (ket (bank F j false y z) l) f - ev M (ket (bank F j true y z) l) f) =
      (1/2 : ℝ) * (ev (rightTest M z) (F.G j) f + ev M (interference (L j y) (delta F j z)) f) := by
  have hs (U V : Op Space) : ev M (U-V) f = ev M U f - ev M V f := by
    rw [ev,ev,ev,mul_sub,trace_sub,Complex.sub_re]
  rw [sum_sub_distrib,moment_sum,moment_sum,← ev_proj,delta,← interference_sub,hs]
  ring

end C24.Small
end
