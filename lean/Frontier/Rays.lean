import Wave2

/-! Normalized rank-one matrices and completion of an injectively labelled code.
The input vectors in this module need not have unit norm. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24.Frontier

variable {D : Type} [Fintype D] [DecidableEq D] {n m : ℕ} {k l p b : ℝ}

def ray (v : D → ℂ) (k : ℝ) : Op D := k⁻¹ • pureV v

omit [Fintype D] [DecidableEq D] in
lemma ray_herm (v : D → ℂ) (k : ℝ) : (ray v k).IsHermitian :=
  hermScale (pureV_psd v).isHermitian _

omit [DecidableEq D] in
lemma ray_state {v : D → ℂ} (hk : 0 < k) (hv : star v ⬝ᵥ v = (k : ℂ)) : state (ray v k) := by
  refine ⟨⟨(√k⁻¹ : ℝ) • v,?_⟩,?_⟩
  · change ray v k = pureV _
    rw [pureV_scale, Real.sq_sqrt (by positivity),ray]
  · rw [ray,trace_smul,pureV,trace_vecMulVec,dotProduct_comm,hv,Complex.real_smul]
    norm_cast
    exact inv_mul_cancel₀ hk.ne'

omit [DecidableEq D] in
lemma ray_proj {v : D → ℂ} (hk : 0 < k) (hv : star v ⬝ᵥ v = (k : ℂ)) :
    ray v k * ray v k = ray v k := by
  rw [ray,smul_mul_smul_comm,pureV,vecMulVec_mul_vecMulVec,hv]
  ext a b
  simp only [Matrix.smul_apply,vecMulVec_apply,Pi.smul_apply,smul_eq_mul,Complex.real_smul]
  push_cast
  field_simp

omit [DecidableEq D] in
lemma ray_orth {v w : D → ℂ} (hv : star v ⬝ᵥ w = 0) :
    ray v k * ray w l = 0 := by
  simp only [ray,smul_mul_smul_comm,pureV,vecMulVec_mul_vecMulVec,hv,zero_smul]
  ext i j
  simp

omit [DecidableEq D] in
lemma orth_rev {A B : Op D} (ha : A.IsHermitian) (hb : B.IsHermitian) (h : A*B = 0) :
    B*A = 0 := by
  simpa only [conjTranspose_mul,hb.eq,ha.eq,conjTranspose_zero] using
    congrArg Matrix.conjTranspose h

omit [DecidableEq D] in
lemma ray_prob {v w : D → ℂ} {t : ℝ} (h : star v ⬝ᵥ w = (t : ℂ)) :
    (ray v k * ray w l).trace.re = k⁻¹ * l⁻¹ * t^2 := by
  have h' : star w ⬝ᵥ v = (t:ℂ) := by
    rw [Matrix.star_dotProduct, h, Complex.star_def, Complex.conj_ofReal]
  rw [ray,ray,smul_mul_smul_comm,pureV,pureV,vecMulVec_mul_vecMulVec,h,
    trace_smul,trace_vecMulVec,dotProduct_comm,smul_dotProduct,h']
  simp [pow_two]

lemma yes_correct {P R : Op D} (ht : R.trace = 1) (s : Bool)
    (h : if s then p ≤ (P*R).trace.re else (P*R).trace.re ≤ 1-p) :
    p ≤ (yes P s * R).trace.re := by
  cases s
  · change (P*R).trace.re ≤ 1-p at h
    change p ≤ ((1-P)*R).trace.re
    rw [sub_mul,Matrix.one_mul,trace_sub,ht,Complex.sub_re,Complex.one_re]
    linarith
  · exact h

lemma basis_exact (f : D → Bool) (d : D) :
    (basisBit f (f d) * compBasis D d).trace.re = 1 := by
  rw [basisBit,send,Matrix.sum_mul,trace_sum,Complex.re_sum,sum_eq_single d]
  · simp [compBasis]
  · intro a _ ha
    split
    · rw [basis_prob]
      simp [compBasis,Ne.symm ha]
    · simp
  · simp

lemma basis_state (d : D) : state (compBasis D d) := by
  refine ⟨⟨Pi.single d 1,?_⟩,?_⟩
  · ext i j
    by_cases hi : i = d <;> by_cases hj : j = d <;>
      simp [compBasis,diagonal_apply,vecMulVec_apply,hi,hj] <;> grind
  · simp [compBasis,trace]

/-- Reserve one classical coordinate for each word outside the distinguished set. -/
lemma complete {I : Type} [Fintype I] {x : I → W n} {R : I → Op D}
    (h : Hard x R p b) (hx : Function.Injective x) (hp : p ≤ 1)
    (hc : Fintype.card D + (2^n - Fintype.card I) ≤ 2^m) :
    ∃ ρ : W n → Op (W m), IsProjectivePureQRAC n m p ρ ∧
      ∀ Q, IsPOVM Q → ∃ u i, (1-b)/2 ≤ bitError Q ρ u i := by
  classical
  let f : I ↪ W n := ⟨x,hx⟩
  let E := ↥(Set.range f)ᶜ
  let L := inc (Sum.inl : D → D ⊕ E)
  let R' := inc (Sum.inr : E → D ⊕ E)
  have hl : Lᴴ * L = 1 := inc_iso Sum.inl_injective
  have hr : R'ᴴ * R' = 1 := inc_iso Sum.inr_injective
  let T (y : W n) := if hy : y ∈ Set.range f then liftR L (R hy.choose)
    else liftR R' (compBasis E ⟨y,hy⟩)
  have ht : Sharp id T p := by
    refine ⟨fun y => ?_,fun i => ?_⟩
    · unfold T
      split
      · exact (h.norm _).lift hl
      · exact (basis_state _).lift hr
    obtain ⟨M,hM,hm⟩ := h.sep i
    let g : E → Bool := fun a => a.val i
    refine ⟨joinM M (basisBit g),hM.joinM (basisBit_projective g),fun y => ?_⟩
    unfold T
    split_ifs with hy
    · have hleft : pull L (joinM M (basisBit g)) = M := by
        funext t; unfold L; rw [pull,inc_pull]; rfl
      rw [pull_prob,hleft]
      have eh : x hy.choose = y := hy.choose_spec
      simpa only [eh,id_eq] using hm hy.choose
    · have hright : pull R' (joinM M (basisBit g)) = basisBit g := by
        funext t; unfold R'; rw [pull,inc_pull]; rfl
      rw [pull_prob,hright]
      exact hp.trans_eq (basis_exact g ⟨y,hy⟩).symm
  have hb : Hard id T p b := by
    refine ⟨ht,fun M hM => ?_⟩
    obtain ⟨u,i,hi⟩ := h.bound _ (hM.pull hl)
    have he : x u ∈ Set.range f := ⟨u,rfl⟩
    have eh : T (x u) = liftR L (R u) := by
      unfold T
      rw [dite_eq_left he, f.injective (show f he.choose = f u from he.choose_spec)]
    exact ⟨x u,i,by rw [eh,score_lift]; exact hi⟩
  apply hb.fit
  rw [Fintype.card_sum]
  have he : Fintype.card E = 2^n - Fintype.card I := by
    simp only [E,Fintype.card_compl_set,Fintype.card_range,card_words,W]
  rw [he]
  exact hc

lemma refutePure {ρ : W n → Op (W m)} (h : IsProjectivePureQRAC n m p ρ)
    (hQ : ∀ Q, IsPOVM Q → ∃ x i, b ≤ bitError Q ρ x i)
    (hb : 2*p*(1-p) < b) : ¬ PurePointwiseConjectureAt n m p := by
  intro hc
  obtain ⟨Q,H,hx⟩ := hc ρ h.isPureQRAC
  obtain ⟨x,i,hi⟩ := hQ Q H
  exact (hb.trans_le hi).not_ge (hx x i)

end C24.Frontier
end
