import FrontierB.WholeWord

/-! Coherent repeated copies. The receiver holds `ρ x` on each of `k` registers
and may apply any joint measurement to all `k * m` qubits. -/
open Matrix Finset
open scoped ComplexOrder Kronecker
noncomputable section
namespace C24
variable {D E : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  {k n m : ℕ} {p t : ℝ}

/-- The `k`-fold tensor power of an operator. -/
def tensorCopy (k : ℕ) (R : Op D) : Op (Fin k → D) :=
  Matrix.of fun a b => ∏ c, R (a c) (b c)

/-- The `k` registers of `m` qubits are `k * m` qubits. -/
def copyEquiv (k m : ℕ) : (Fin k → W m) ≃ W (k*m) :=
  (Equiv.curry (Fin k) (Fin m) Bool).symm.trans (finProdFinEquiv.arrowCongr (Equiv.refl Bool))

/-- `k` copies of an encoding, as an encoding into `k * m` qubits. -/
def multiCopy (k : ℕ) (ρ : W n → Op (W m)) : W n → Op (W (k*m)) :=
  fun x => (tensorCopy k (ρ x)).submatrix (copyEquiv k m).symm (copyEquiv k m).symm

/-- The Lin--de Wolf statement when the receiver measures `k` copies jointly. -/
def MultiCopyPointwiseConjectureAt (k n m : ℕ) (p : ℝ) : Prop :=
  ∀ ρ : W n → Op (W m), IsQRAC n m p ρ →
    ∃ Q : W n → Op (W (k*m)), IsPOVM Q ∧ ∀ x i, bitError Q (multiCopy k ρ) x i ≤ 2*p*(1-p)

/-- The same statement for deterministic pure encodings. -/
def MultiCopyPurePointwiseConjectureAt (k n m : ℕ) (p : ℝ) : Prop :=
  ∀ ρ : W n → Op (W m), IsPureQRAC n m p ρ →
    ∃ Q : W n → Op (W (k*m)), IsPOVM Q ∧ ∀ x i, bitError Q (multiCopy k ρ) x i ≤ 2*p*(1-p)

theorem MultiCopyPointwiseConjectureAt.pure (h : MultiCopyPointwiseConjectureAt k n m p) :
    MultiCopyPurePointwiseConjectureAt k n m p := fun ρ hρ => h ρ hρ.isQRAC

namespace FrontierB.Copies

omit [DecidableEq D] [DecidableEq E] in
lemma trace_reindex (e : D ≃ E) (Q : Op E) (R : Op D) :
    (Q * R.submatrix e.symm e.symm).trace = (Q.submatrix e e * R).trace := by
  simp only [trace,diag_apply,Matrix.mul_apply,submatrix_apply]
  rw [← e.sum_comp]
  refine sum_congr rfl fun a _ => ?_
  rw [← e.sum_comp]
  simp

lemma povm_reindex {Y : Type} [Fintype Y] {Q : Test Y E} (h : IsPOVM Q) (e : D ≃ E) :
    IsPOVM (fun y => (Q y).submatrix e e) := by
  refine ⟨fun y => (h.posSemidef y).submatrix e,?_⟩
  have := congrArg (fun A : Op E => A.submatrix e e) h.sum_eq_one
  simp only [submatrix_one_equiv] at this
  rw [← this]
  ext a b
  simp [Matrix.sum_apply]

/-- Renaming the basis does not change what a joint test can achieve. -/
lemma achieve_reindex (e : D ≃ E) (R : W n → Op D) (t : ℝ) :
    (∃ Q : W n → Op E, IsPOVM Q ∧
      ∀ x i, bitError Q (fun x => (R x).submatrix e.symm e.symm) x i ≤ t) ↔
    ∃ Q : W n → Op D, IsPOVM Q ∧ ∀ x i, bitError Q R x i ≤ t := by
  constructor
  · rintro ⟨Q,hQ,h⟩
    refine ⟨_,povm_reindex hQ e,fun x i => ?_⟩
    simpa only [bitError,trace_reindex] using h x i
  · rintro ⟨Q,hQ,h⟩
    refine ⟨_,povm_reindex hQ e.symm,fun x i => ?_⟩
    simpa only [bitError,trace_reindex,submatrix_submatrix,e.symm_comp_self,submatrix_id_id] using h x i

/-- Joint tests on the register form and on `k * m` qubits are the same. -/
theorem multi_iff (ρ : W n → Op (W m)) (t : ℝ) :
    (∃ Q : W n → Op (W (k*m)), IsPOVM Q ∧ ∀ x i, bitError Q (multiCopy k ρ) x i ≤ t) ↔
    ∃ Q : W n → Op (Fin k → W m), IsPOVM Q ∧
      ∀ x i, bitError Q (fun x => tensorCopy k (ρ x)) x i ≤ t :=
  achieve_reindex (copyEquiv k m) (fun x => tensorCopy k (ρ x)) t

omit [Fintype D] [DecidableEq D] in
lemma tensor_one (R : Op D) : tensorCopy 1 R =
    R.submatrix (Equiv.funUnique (Fin 1) D) (Equiv.funUnique (Fin 1) D) := by
  ext a b
  simp [tensorCopy]

lemma one_iff (ρ : W n → Op (W m)) (t : ℝ) :
    (∃ Q : W n → Op (W (1*m)), IsPOVM Q ∧ ∀ x i, bitError Q (multiCopy 1 ρ) x i ≤ t) ↔
    ∃ Q : W n → Op (W m), IsPOVM Q ∧ ∀ x i, bitError Q ρ x i ≤ t := by
  rw [multi_iff]
  simp only [tensor_one]
  exact achieve_reindex (Equiv.funUnique (Fin 1) (W m)).symm ρ t

end FrontierB.Copies
open FrontierB.Copies

/-- One copy is the original statement. -/
theorem multiCopy_one_iff :
    MultiCopyPointwiseConjectureAt 1 n m p ↔ PointwiseConjectureAt n m p :=
  forall_congr' fun ρ => imp_congr_right fun _ => one_iff ρ _

theorem multiCopyPure_one_iff :
    MultiCopyPurePointwiseConjectureAt 1 n m p ↔ PurePointwiseConjectureAt n m p :=
  forall_congr' fun ρ => imp_congr_right fun _ => one_iff ρ _

namespace FrontierB.Copies

omit [DecidableEq D] in
lemma tensor_mul (A B : Op D) : tensorCopy k (A*B) = tensorCopy k A * tensorCopy k B := by
  classical
  ext a b
  simp only [tensorCopy,Matrix.of_apply,Matrix.mul_apply,← prod_mul_distrib]
  rw [Finset.prod_univ_sum,Fintype.piFinset_univ]

omit [Fintype D] [DecidableEq D] in
lemma tensor_adj (A : Op D) : tensorCopy k Aᴴ = (tensorCopy k A)ᴴ := by
  ext a b
  simp [tensorCopy,conjTranspose_apply,star_prod]

omit [DecidableEq D] in
lemma tensor_trace (A : Op D) : (tensorCopy k A).trace = A.trace^k := by
  classical
  simp only [trace,diag_apply,tensorCopy,Matrix.of_apply]
  rw [← Fin.prod_const,Finset.prod_univ_sum,Fintype.piFinset_univ]

lemma tensor_psd {A : Op D} (h : A.PosSemidef) : (tensorCopy k A).PosSemidef := by
  obtain ⟨T,hT,ht⟩ := square_root h
  rw [← ht,tensor_mul]
  nth_rewrite 1 [← hT.isHermitian.eq]
  rw [tensor_adj]
  exact posSemidef_conjTranspose_mul_self _

lemma tensor_density {A : Op D} (h : A.PosSemidef ∧ A.trace = 1) :
    (tensorCopy k A).PosSemidef ∧ (tensorCopy k A).trace = 1 :=
  ⟨tensor_psd h.1,by rw [tensor_trace,h.2,one_pow]⟩

/-- Two registers as a pair. -/
def pairEquiv (D : Type) : (Fin 2 → D) ≃ D × D := finTwoArrowEquiv D

omit [Fintype D] [DecidableEq D] in
lemma tensor_two (R : Op D) : tensorCopy 2 R = (R ⊗ₖ R).submatrix (pairEquiv D) (pairEquiv D) := by
  ext a b
  simp [tensorCopy,pairEquiv,Fin.prod_univ_two,kroneckerMap_apply]

lemma two_iff (ρ : W n → Op (W m)) (t : ℝ) :
    (∃ Q : W n → Op (W (2*m)), IsPOVM Q ∧ ∀ x i, bitError Q (multiCopy 2 ρ) x i ≤ t) ↔
    ∃ Q : W n → Op (W m × W m), IsPOVM Q ∧ ∀ x i, bitError Q (fun x => ρ x ⊗ₖ ρ x) x i ≤ t := by
  rw [multi_iff]
  simp only [tensor_two]
  exact achieve_reindex (pairEquiv (W m)).symm (fun x => ρ x ⊗ₖ ρ x) t

/-- A cap on every joint test of two copies of an abstract code survives
placement on qubits. -/
lemma two_cap {b : ℝ} {R : W n → Op D} (hR : ∀ x, (R x).PosSemidef ∧ (R x).trace = 1)
    {T : Bank (W m) D} (hT : Tᴴ*T = 1)
    (cap : ∀ M : Test (W n) (D × D), IsPOVM M → ∃ x i, score x i M (R x ⊗ₖ R x) ≤ b)
    (hb : b < (2*p-1)^2) :
    ¬ ∃ Q : W n → Op (W (2*m)), IsPOVM Q ∧
      ∀ x i, bitError Q (multiCopy 2 fun x => liftR T (R x)) x i ≤ 2*p*(1-p) := by
  rw [two_iff]
  rintro ⟨Q,hQ,h⟩
  have hU : (T ⊗ₖ T)ᴴ * (T ⊗ₖ T) = 1 := by
    rw [conjTranspose_kronecker,← mul_kronecker_mul,hT,one_kronecker_one]
  have e (x) : liftR T (R x) ⊗ₖ liftR T (R x) = liftR (T ⊗ₖ T) (R x ⊗ₖ R x) := by
    simp only [liftR,conjTranspose_kronecker,mul_kronecker_mul]
  obtain ⟨x,i,hx⟩ := cap _ (hQ.pull hU)
  have ht : (liftR (T ⊗ₖ T) (R x ⊗ₖ R x)).trace = 1 := by
    rw [liftR,trace_mul_cycle,hU,Matrix.one_mul,trace_kronecker,(hR x).2,mul_one]
  rw [← score_lift,score_bias (R := fun x => liftR (T ⊗ₖ T) (R x ⊗ₖ R x)) hQ ht,bias] at hx
  have := h x i
  simp only [e] at this
  linarith only [hb,this,hx]

end FrontierB.Copies
end C24
end
