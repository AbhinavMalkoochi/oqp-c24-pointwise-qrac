import FrontierB.CopyMixed28

/-! Coherent mask labels. A pair of quadratic phases over a prime field averages
two copies of a superposition to the symmetrized product of the mixtures, up to
the repeated labels. -/
open Matrix Finset
open scoped ComplexOrder Kronecker
noncomputable section
namespace C24
namespace FrontierB.Blind
variable {C D E Λ : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  [Fintype E] [DecidableEq E] [Fintype Λ] [DecidableEq Λ] {n P : ℕ}

/-- The phase of label `a` under the seed `(v,w)`. -/
def phase [NeZero P] (ℓ : Λ → ZMod P) (v w : ZMod P) (a : Λ) : ℂ :=
  ZMod.stdAddChar (v*ℓ a+w*(ℓ a)^2)

omit [Fintype Λ] [DecidableEq Λ] in
lemma phase_unit [NeZero P] (ℓ : Λ → ZMod P) (v w : ZMod P) (a : Λ) :
    phase ℓ v w a * star (phase ℓ v w a) = 1 := by
  have h : star (phase ℓ v w a) = ZMod.stdAddChar (-(v*ℓ a+w*(ℓ a)^2)) :=
    (AddChar.map_neg_eq_conj _ _).symm
  rw [h,phase,← AddChar.map_add_eq_mul,add_neg_cancel,AddChar.map_zero_eq_one]

omit [Fintype Λ] in
/-- Two power sums determine an unordered pair. -/
lemma phase_sum [Fact P.Prime] (hP : P ≠ 2) {ℓ : Λ → ZMod P} (hℓ : Function.Injective ℓ)
    (a b c d : Λ) :
    ∑ v, ∑ w, phase ℓ v w a * star (phase ℓ v w c) * (phase ℓ v w b * star (phase ℓ v w d)) =
      (P:ℂ)^2*((if a = c ∧ b = d then 1 else 0)+(if a = d ∧ b = c then 1 else 0)-
        (if a = c ∧ b = d ∧ a = b then 1 else 0)) := by
  have hs (v w : ZMod P) (a : Λ) : star (phase ℓ v w a) = ZMod.stdAddChar (-(v*ℓ a+w*(ℓ a)^2)) :=
    (AddChar.map_neg_eq_conj _ _).symm
  have e (v w : ZMod P) : phase ℓ v w a * star (phase ℓ v w c) *
      (phase ℓ v w b * star (phase ℓ v w d)) =
      ZMod.stdAddChar (v*(ℓ a+ℓ b-ℓ c-ℓ d)) *
        ZMod.stdAddChar (w*((ℓ a)^2+(ℓ b)^2-(ℓ c)^2-(ℓ d)^2)) := by
    rw [hs,hs,phase,phase,← AddChar.map_add_eq_mul,← AddChar.map_add_eq_mul,
      ← AddChar.map_add_eq_mul,← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp only [e,← Finset.mul_sum,← Finset.sum_mul]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar P),
    AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar P),ZMod.card]
  have h2 : (2:ZMod P) ≠ 0 := by
    have := (ZMod.natCast_eq_zero_iff 2 P).not.mpr (fun h => hP
      ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h))
    exact_mod_cast this
  by_cases h : (a = c ∧ b = d) ∨ (a = d ∧ b = c)
  · have h0 : ℓ a+ℓ b-ℓ c-ℓ d = 0 := by rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> ring
    have h1 : (ℓ a)^2+(ℓ b)^2-(ℓ c)^2-(ℓ d)^2 = 0 := by
      rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> ring
    rw [ite_eq_left h0,ite_eq_left h1]
    have h3 : ((if a = c ∧ b = d then (1:ℂ) else 0)+(if a = d ∧ b = c then 1 else 0)-
        (if a = c ∧ b = d ∧ a = b then 1 else 0)) = 1 := by
      rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> by_cases hab : a = b
      · subst hab; simp
      · simp [hab]
      · subst hab; simp
      · simp [hab,Ne.symm hab]
    rw [h3]; ring
  · have h3 : ¬ (ℓ a+ℓ b-ℓ c-ℓ d = 0 ∧ (ℓ a)^2+(ℓ b)^2-(ℓ c)^2-(ℓ d)^2 = 0) := by
      rintro ⟨h0,h1⟩
      apply h
      have h4 : (2:ZMod P)*((ℓ a-ℓ c)*(ℓ a-ℓ d)) = 0 := by
        have hb : ℓ b = ℓ c+ℓ d-ℓ a := by linear_combination h0
        rw [hb] at h1
        linear_combination h1
      rcases mul_eq_zero.mp ((mul_eq_zero.mp h4).resolve_left h2) with h5 | h5
      · have h6 := hℓ (sub_eq_zero.mp h5)
        subst h6
        exact .inl ⟨rfl,hℓ (by linear_combination h0)⟩
      · have h6 := hℓ (sub_eq_zero.mp h5)
        subst h6
        exact .inr ⟨rfl,hℓ (by linear_combination h0)⟩
    push Not at h
    have h4 : ((if a = c ∧ b = d then (1:ℂ) else 0)+(if a = d ∧ b = c then 1 else 0)-
        (if a = c ∧ b = d ∧ a = b then 1 else 0)) = 0 := by
      rw [ite_eq_right (fun g => h.1 g.1 g.2),ite_eq_right (fun g => h.2 g.1 g.2),
        ite_eq_right (fun g => h.1 g.1 g.2.1)]
      ring
    rw [h4,mul_zero]
    by_cases h0 : ℓ a+ℓ b-ℓ c-ℓ d = 0
    · rw [ite_eq_right (fun g => h3 ⟨h0,g⟩)]; simp
    · rw [ite_eq_right h0]; simp

/-- The exchange of two registers. -/
def swap (D : Type) [Fintype D] [DecidableEq D] : Op (D × D) :=
  Matrix.of fun a b => if a = b.swap then 1 else 0

omit [Fintype E] [DecidableEq E] in
lemma mul_swap (X : Bank E (D × D)) (a : E) (b : D × D) : (X * swap D) a b = X a b.swap := by
  simp [Matrix.mul_apply,swap]

omit [Fintype E] [DecidableEq E] in
lemma swap_mul (X : Bank (D × D) E) (a : D × D) (b : E) : (swap D * X) a b = X a.swap b := by
  rw [Matrix.mul_apply,sum_eq_single_of_mem a.swap (mem_univ _)]
  · simp [swap]
  · intro c _ hc
    have : a ≠ c.swap := fun e => hc (by rw [e,Prod.swap_swap])
    simp [swap,this]

lemma swap_adj : (swap D)ᴴ = swap D := by
  ext a b
  have : b = a.swap ↔ a = b.swap := ⟨fun h => by rw [h,Prod.swap_swap],fun h => by rw [h,Prod.swap_swap]⟩
  simp only [conjTranspose_apply,swap,Matrix.of_apply,this]
  split <;> simp

lemma swap_sq : swap D * swap D = 1 := by
  ext a b
  rw [swap_mul,swap,Matrix.of_apply,Matrix.one_apply]
  simp [Prod.swap_inj]

lemma swap_kron (X Y : Bank D E) : swap D * (X ⊗ₖ Y) = (Y ⊗ₖ X) * swap E := by
  ext a b
  rw [swap_mul,mul_swap]
  exact mul_comm _ _

lemma swap_trace : (swap D).trace = Fintype.card D := by
  simp only [trace,diag_apply,swap,Matrix.of_apply]
  rw [Fintype.sum_prod_type]
  have h (a b : D) : (if (a,b) = (a,b).swap then (1:ℂ) else 0) = if a = b then 1 else 0 := by
    simp only [Prod.swap,Prod.mk.injEq]
    congr 1
    rw [eq_iff_iff]
    exact ⟨fun h => h.1,fun h => ⟨h,h.symm⟩⟩
  simp only [h]
  simp

/-- The symmetrizer, scaled to be isometric on orthogonal registers. -/
def sym (D : Type) [Fintype D] [DecidableEq D] : Op (D × D) := √(1/2:ℝ) • (1+swap D)

lemma sym_adj : (sym D)ᴴ = sym D := by
  rw [sym,conjTranspose_smul,conjTranspose_add,conjTranspose_one,swap_adj,star_trivial]

lemma sym_sq : sym D * sym D = 1 + swap D := by
  rw [sym,smul_mul_smul_comm,Real.mul_self_sqrt (by norm_num),add_mul,Matrix.one_mul,mul_add,
    Matrix.mul_one,swap_sq]
  module

/-- Symmetrized registers with orthogonal labels are isometric. -/
lemma sym_iso {U V : Bank D E} (hU : Uᴴ*U = 1) (hV : Vᴴ*V = 1) (hUV : Uᴴ*V = 0) :
    (sym D * (U ⊗ₖ V))ᴴ * (sym D * (U ⊗ₖ V)) = 1 := by
  rw [conjTranspose_mul,sym_adj,Matrix.mul_assoc,← Matrix.mul_assoc (sym D),sym_sq,Matrix.add_mul,
    Matrix.one_mul,Matrix.mul_add,swap_kron,← Matrix.mul_assoc _ (V ⊗ₖ U),conjTranspose_kronecker,
    ← mul_kronecker_mul,← mul_kronecker_mul,hU,hV,hUV,zero_kronecker,Matrix.zero_mul,add_zero,
    one_kronecker_one]

/-- Signed payoffs are bounded by the trace. -/
lemma gain_abs {M : W n → Op D} (hM : ∀ y, (M y).PosSemidef) (j : Fin n) {X : Op D}
    (hX : X.PosSemidef) : |gain M j X| ≤ ((∑ y, M y) * X).trace.re := by
  rw [Finset.sum_mul,trace_sum,Complex.re_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
  rw [abs_mul,abs_of_nonneg (trace_mul_nonneg (hM y) hX)]
  have : |sgn (y j)| = 1 := by cases y j <;> simp [sgn]
  rw [this,one_mul]

omit [DecidableEq D] [DecidableEq E] in
lemma gain_pull (M : W n → Op D) (j : Fin n) (U : Bank D E) (X : Op E) :
    gain M j (liftR U X) = gain (pull U M) j X := by
  simp only [gain,pull_prob]

/-- Averaging the phases symmetrizes a sum of products. -/
lemma gain_symmetrize {ι : Type} [Fintype ι] (M : W n → Op (D × D)) (j : Fin n) (τ : ι → Op D) :
    gain M j ((1+swap D) * ((∑ a, τ a) ⊗ₖ (∑ a, τ a))) =
      ∑ a, ∑ b, gain (pull (sym D) M) j (τ a ⊗ₖ τ b) := by
  let X := (∑ a, τ a) ⊗ₖ (∑ a, τ a)
  have h1 : swap D * X = X * swap D := swap_kron _ _
  have h2 : liftR (sym D) X = (1+swap D) * X := by
    have h3 : sym D * X = X * sym D := by
      rw [sym,Matrix.smul_mul,Matrix.mul_smul,add_mul,mul_add,Matrix.one_mul,Matrix.mul_one,h1]
    rw [liftR,sym_adj,h3,Matrix.mul_assoc,sym_sq,add_mul,mul_add,Matrix.one_mul,Matrix.mul_one,h1]
  change gain M j ((1+swap D) * X) = _
  rw [← h2,gain_pull]
  exact gain_kron_sum _ j τ τ

/-- Two copies of a uniform superposition with averaged phases. -/
lemma phase_average [Fact P.Prime] (hP : P ≠ 2) {ℓ : Λ → ZMod P} (hℓ : Function.Injective ℓ)
    (M : W n → Op (D × D)) (j : Fin n) (B : Bank D Λ) :
    ∑ v, ∑ w, gain M j (liftR B (pureV (phase ℓ v w)) ⊗ₖ liftR B (pureV (phase ℓ v w))) =
      (P:ℝ)^2*(gain M j ((1+swap D) * ((B*Bᴴ) ⊗ₖ (B*Bᴴ))) -
        gain (pull (B ⊗ₖ B) M) j (diagonal fun a => if a.1 = a.2 then 1 else 0)) := by
  let Δ : Op (Λ × Λ) := diagonal fun a => if a.1 = a.2 then 1 else 0
  have e : ∑ v, ∑ w, pureV (phase ℓ v w) ⊗ₖ pureV (phase ℓ v w) =
      ((P:ℝ)^2) • (1+swap Λ-Δ) := by
    ext ⟨a,b⟩ ⟨c,d⟩
    simp only [Matrix.sum_apply,kroneckerMap_apply,pureV,vecMulVec_apply,Pi.star_apply]
    rw [phase_sum hP hℓ,Matrix.smul_apply,Matrix.sub_apply,Matrix.add_apply,Matrix.one_apply,swap,
      Matrix.of_apply,Complex.real_smul]
    push_cast
    congr 2
    · simp only [Prod.swap,Prod.mk.injEq]
    · unfold Δ
      rw [diagonal_apply]
      by_cases h : (a,b) = (c,d)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        simp
      · rw [ite_eq_right h,ite_eq_right]
        rintro ⟨rfl,rfl,_⟩; exact h rfl
  have h1 (v w : ZMod P) : gain M j (liftR B (pureV (phase ℓ v w)) ⊗ₖ liftR B (pureV (phase ℓ v w))) =
      gain (pull (B ⊗ₖ B) M) j (pureV (phase ℓ v w) ⊗ₖ pureV (phase ℓ v w)) := gain_lift _ _ _ _ _ _
  simp only [h1,← gain_sum]
  rw [e,gain_smul,sub_eq_add_neg,gain_add,gain_neg,← sub_eq_add_neg]
  congr 2
  rw [← gain_pull]
  congr 1
  rw [liftR,Matrix.mul_add,Matrix.mul_one,← swap_kron,Matrix.add_mul,Matrix.mul_assoc (swap D),
    conjTranspose_kronecker,← mul_kronecker_mul,Matrix.add_mul,Matrix.one_mul]

end FrontierB.Blind
end C24
end
