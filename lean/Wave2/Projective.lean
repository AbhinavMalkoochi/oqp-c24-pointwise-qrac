import Pure

/-! Binary projective decoders and an isometric dilation with a fixed input embedding. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24

def IsProjectivePOVM {Y D : Type*} [Fintype Y] [Fintype D] [DecidableEq D]
    (M : Y → Matrix D D ℂ) : Prop :=
  IsPOVM M ∧ ∀ y, M y * M y = M y

structure IsProjectivePureQRAC (n m : ℕ) (p : ℝ) (ρ : W n → Op (W m)) : Prop where
  pure : ∀ x, IsPureState (ρ x)
  decodable : ∀ i, ∃ M : Test Bool (W m),
    IsProjectivePOVM M ∧ ∀ x, p ≤ (M (x i) * ρ x).trace.re

variable {n m : ℕ} {p : ℝ} {ρ : W n → Op (W m)}
theorem IsProjectivePureQRAC.isPureQRAC (h : IsProjectivePureQRAC n m p ρ) :
    IsPureQRAC n m p ρ := by
  refine ⟨h.pure, fun i => ?_⟩
  obtain ⟨M,hM,hx⟩ := h.decodable i
  exact ⟨M,hM.1,hx⟩

theorem IsProjectivePureQRAC.isQRAC (h : IsProjectivePureQRAC n m p ρ) :
    IsQRAC n m p ρ := h.isPureQRAC.isQRAC

variable {D E Y I : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  [Fintype Y]

lemma IsProjectivePOVM.joinM {M : Test Y D} {N : Test Y E}
    (h : IsProjectivePOVM M) (g : IsProjectivePOVM N) :
    IsProjectivePOVM (C24.joinM M N) := by
  refine ⟨h.1.joinM g.1,fun y => ?_⟩
  simp [C24.joinM,fromBlocks_multiply,h.2,g.2]

lemma IsProjectivePOVM.flags {M : E → Test Y D} (h : ∀ j, IsProjectivePOVM (M j)) :
    IsProjectivePOVM (C24.flags M) := by
  refine ⟨flags_povm fun j => (h j).1, fun y => ?_⟩
  unfold C24.flags
  rw [← blockDiagonal_mul]
  congr 1
  exact funext fun j => (h j).2 y

lemma IsProjectivePOVM.pull {M : Test Y E} (h : IsProjectivePOVM M)
    {U : Bank E D} (hu : Uᴴ * U = 1) (hv : U * Uᴴ = 1) :
    IsProjectivePOVM (C24.pull U M) := by
  refine ⟨h.1.pull hu,fun y => ?_⟩
  simp only [C24.pull,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U Uᴴ,hv,Matrix.one_mul,← Matrix.mul_assoc (M y),h.2]

omit [DecidableEq D] in
lemma psd_of_projection {P : Op D} (hh : P.IsHermitian) (hs : P * P = P) :
    P.PosSemidef := by
  simpa only [hh.eq,hs] using posSemidef_conjTranspose_mul_self P

/-- The true effect is the given projection. -/
def yes (P : Op D) : Test Bool D := fun b => if b then P else 1-P

lemma yes_projective {P : Op D} (hh : P.IsHermitian) (hs : P * P = P) :
    IsProjectivePOVM (yes P) := by
  have hf : (1 - P) * (1 - P) = 1 - P := by
    rw [sub_mul,Matrix.one_mul,mul_sub,Matrix.mul_one,hs,sub_self,sub_zero]
  refine ⟨⟨?_,by simp [yes]⟩,?_⟩
  · rintro (_|_)
    · exact psd_of_projection (isHermitian_one.sub hh) hf
    · exact psd_of_projection hh hs
  · rintro (_|_)
    · exact hf
    · exact hs

omit [DecidableEq D] [DecidableEq E] [Fintype Y] in
lemma pull_prob (M : Test Y E) (U : Bank E D) (R : Op D) (y : Y) :
    (M y * liftR U R).trace = (pull U M y * R).trace := by
  simp only [pull,liftR,Matrix.mul_assoc]
  rw [trace_mul_comm Uᴴ, Matrix.mul_assoc, Matrix.mul_assoc]

lemma square_root {A : Op D} (ha : A.PosSemidef) :
    ∃ T : Op D, T.PosSemidef ∧ T * T = A := by
  open scoped MatrixOrder in
    exact ⟨CFC.sqrt A, Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A),
      CFC.sqrt_mul_sqrt_self A ha.nonneg⟩

/-- Stack the positive square roots of the two effects. The range projection
has blocks E, sqrt(E) sqrt(1-E), its adjoint, and 1-E. -/
theorem binary_dilation {M : Test Bool D} (h : IsPOVM M) :
    ∃ P : Test Bool (D ⊕ D), IsProjectivePOVM P ∧
      pull (inc (Sum.inl : D → D ⊕ D)) P = M := by
  obtain ⟨A,ha,hA⟩ := square_root (h.posSemidef true)
  obtain ⟨B,hb,hB⟩ := square_root (h.posSemidef false)
  have he := h.sum_eq_one
  rw [Fintype.sum_bool] at he
  let V := fromRows A B
  have hv : Vᴴ * V = 1 := by
    unfold V
    rw [conjTranspose_fromRows_eq_fromCols_conjTranspose,
      fromCols_mul_fromRows,ha.isHermitian.eq,hb.isHermitian.eq,hA,hB,he]
  have hs : V * Vᴴ * (V * Vᴴ) = V * Vᴴ := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc V Vᴴ V,hv,Matrix.mul_one]
  let P := yes (V * Vᴴ)
  have hp : IsProjectivePOVM P := yes_projective (posSemidef_self_mul_conjTranspose V).isHermitian hs
  let U := inc (Sum.inl : D → D ⊕ D)
  have ht : pull U P true = M true := by
    change Uᴴ * (V * Vᴴ) * U = _
    unfold U V
    rw [inc_pull,conjTranspose_fromRows_eq_fromCols_conjTranspose,fromRows_mul_fromCols,
      ha.isHermitian.eq,hA]
    rfl
  refine ⟨P,hp,funext fun b => ?_⟩
  cases b
  · have hsum := (hp.1.pull (inc_iso (Sum.inl_injective (α := D) (β := D)))).sum_eq_one
    rw [Fintype.sum_bool,ht,← he] at hsum
    exact add_left_cancel hsum
  · exact ht

lemma binary_score {M : Test Bool D} (hM : IsPOVM M) {R : Op D} (hr : R.trace = 1)
    (s : Bool) :
    sgn s * ev M R sgn = 2 * (M s * R).trace.re - 1 := by
  have he := sum_trace_mul hM.sum_eq_one hr
  rw [Fintype.sum_bool] at he
  cases s <;> simp only [ev_sum,Fintype.sum_bool,sgn_true,sgn_false] <;> linarith

lemma const_projective (s : Bool) :
    IsProjectivePOVM (fun b : Bool => if s = b then (1 : Op D) else 0) := by
  refine ⟨⟨fun b => ?_,by cases s <;> simp⟩, fun b => ?_⟩
  · split
    · exact PosSemidef.one
    · exact PosSemidef.zero
  · dsimp only
    split <;> simp

def basisBit (f : D → Bool) : Test Bool D := send (compBasis D) f

lemma basisBit_projective (f : D → Bool) : IsProjectivePOVM (basisBit f) := by
  refine ⟨(basis_povm D).send f,fun b => ?_⟩
  have he : basisBit f b = diagonal fun a => if f a = b then 1 else 0 := by
    ext i j
    rw [basisBit,send,Matrix.sum_apply,sum_eq_single i]
    · split <;> by_cases h : i = j <;> simp_all [compBasis]
    · intro a _ ha
      split <;> by_cases h : i = j <;> simp_all [compBasis]
    · simp
  rw [he,diagonal_mul_diagonal]
  congr 1
  funext i
  split <;> simp

end C24
end
