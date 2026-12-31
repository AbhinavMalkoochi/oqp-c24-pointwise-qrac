import FrontierB.CopySlot

/-! The payoff of an ordered pair of masks. The active sign is fair given every
visible label, also when the active bit was replaced by a random report, so only
terms with exactly one active generator survive. -/
open Matrix Finset
open scoped ComplexOrder Kronecker
noncomputable section
namespace C24
namespace FrontierB.Blind
variable {C : Type} [Fintype C] [DecidableEq C] {n q N : ℕ}

/-- Labels, syndromes and masks with the finite properties used below. -/
structure Plan (n q N s : ℕ) where
  lab : Fin n → W q
  src : Fin n → W q
  mask : Fin N → Finset (Fin n)
  moved : ∀ j, src j ≠ tar lab src j
  uniq : ∀ j k x, On lab src j x → On lab src k x → j = k
  full : ∀ S T, Full lab (mask S ∩ mask T)
  size : ∀ S, (mask S).card = s
  tight : ∀ S, loops lab (mask S) = 0
  apart : ∀ S T, S ≠ T → 0 < (mask T \ mask S).card

/-- Inactive coefficient given whether the mask contains the active bit. -/
def dim (g h : ℝ) (S : Finset (Fin n)) (j : Fin n) : ℝ := if j ∈ S then g else h

/-- The active term. -/
def act (β : ℝ) (S : Finset (Fin n)) (A : Fin n → Op C) (j : Fin n) : Op C :=
  if j ∈ S then β • A j else 0

/-- Unnormalized state of the generator register. -/
def glow (β g h : ℝ) (S : Finset (Fin n)) (A : Fin n → Op C) (j : Fin n) (x : W n) : Op C :=
  rest S A (dim g h S) j x + sgn (x j) • act β S A j

omit [Fintype C] in
lemma rest_update (S : Finset (Fin n)) (A : Fin n → Op C) (c : Fin n → ℝ) (j : Fin n) (x : W n)
    (b : Bool) : rest S A c j (Function.update x j b) = rest S A c j x := by
  unfold rest
  congr 1
  exact sum_congr rfl fun l hl => by rw [Function.update_of_ne (ne_of_mem_erase hl)]

/-- Resampling one bit while remembering its old value. -/
lemma resample (j : Fin n) (F : W n → Bool → ℝ) :
    ∑ x : W n, ∑ f, F (Function.update x j f) (x j) = ∑ v, ∑ s, F v s := by
  rw [← Fintype.sum_prod_type',← Fintype.sum_prod_type']
  let e : W n × Bool → W n × Bool := fun z => (Function.update z.1 j z.2,z.1 j)
  have he : Function.Involutive e := by
    rintro ⟨x,f⟩
    simp [e]
  exact Function.Bijective.sum_comp he.bijective (fun z => F z.1 z.2)

omit [DecidableEq C] in
lemma gain_expand (M : W n → Op (C × C)) (j : Fin n) (R R' P P' : Op C) (s : Bool) :
    sgn s * gain M j ((R+sgn s • P) ⊗ₖ (R'+sgn s • P')) =
      sgn s*(gain M j (R ⊗ₖ R')+gain M j (P ⊗ₖ P')) + (gain M j (P ⊗ₖ R')+gain M j (R ⊗ₖ P')) := by
  have e : (R+sgn s • P) ⊗ₖ (R'+sgn s • P') = R ⊗ₖ R' + P ⊗ₖ P' + sgn s • (P ⊗ₖ R' + R ⊗ₖ P') := by
    rw [add_kronecker,kronecker_add,kronecker_add,smul_kronecker,smul_kronecker,kronecker_smul,
      kronecker_smul,smul_smul,sgn_mul_self,one_smul]
    module
  rw [e,gain_add,gain_add,gain_smul,gain_add,mul_add,← mul_assoc,sgn_mul_self,one_mul]

omit [DecidableEq C] in
lemma gain_zero (M : W n → Op (C × C)) (j : Fin n) : gain M j 0 = 0 := by simp [gain]

variable {lab src : Fin n → W q} {β g h : ℝ}

/-- A family of tests that ignores the coordinates of `S` in its first word and
those of `T` in its second. -/
structure Hides (S T : Finset (Fin n)) (G : W n → W n → W n → Op (C × C)) : Prop where
  left : ∀ j ∈ S, ∀ v w b, G (Function.update v j b) w = G v w
  right : ∀ j ∈ T, ∀ v w b, G v (Function.update w j b) = G v w

omit [Fintype C] [DecidableEq C] in
lemma Hides.diag {S T : Finset (Fin n)} {G : W n → W n → W n → Op (C × C)} (hG : Hides S T G)
    (y : W n) : ∀ i ∈ S ∩ T, ∀ v, G (flip i v) (flip i v) y = G v v y := by
  intro i hi v
  unfold flip
  rw [hG.left i (mem_inter.mp hi).1,hG.right i (mem_inter.mp hi).2]

/-- Payoff of one ordered pair of masks for the active bit `j`. -/
def pairGain (β g h : ℝ) (S T : Finset (Fin n)) (A A' : Fin n → Op C)
    (G : W n → W n → W n → Op (C × C)) (j : Fin n) (x : W n) : ℝ :=
  sgn (x j) * ((1/4:ℝ) * ∑ f, ∑ f', gain (G (Function.update x j f) (Function.update x j f')) j
    (glow β g h S A j x ⊗ₖ glow β g h T A' j x))

/-- What survives of the active sign. -/
def signal (β g h : ℝ) (S T : Finset (Fin n)) (A A' : Fin n → Op C)
    (M : W n → Op (C × C)) (j : Fin n) (v : W n) : ℝ :=
  gain M j (act β S A j ⊗ₖ rest T A' (dim g h T) j v) +
    gain M j (rest S A (dim g h S) j v ⊗ₖ act β T A' j)

/-- If one label is genuine, the two visible words agree. -/
lemma pair_signal {S T : Finset (Fin n)} {A A' : Fin n → Op C}
    {G : W n → W n → W n → Op (C × C)} (hG : Hides S T G) (j : Fin n) :
    ∑ x, wt lab src j x * pairGain β g h S T A A' G j x =
      ∑ v, wt lab src j v * signal β g h S T A A' (G v v) j v := by
  classical
  let X (v : W n) (s : Bool) : ℝ := wt lab src j v * (sgn s * gain (G v v) j
    ((rest S A (dim g h S) j v + sgn s • act β S A j) ⊗ₖ
      (rest T A' (dim g h T) j v + sgn s • act β T A' j)))
  have hX (v) : ∑ s, X v s = 2*(wt lab src j v * signal β g h S T A A' (G v v) j v) := by
    simp only [X,gain_expand,Fintype.sum_bool,sgn_true,sgn_false,signal]
    ring
  have h1 (x : W n) (f : Bool) : X (Function.update x j f) (x j) = wt lab src j x * (sgn (x j) *
      gain (G (Function.update x j f) (Function.update x j f)) j
        (glow β g h S A j x ⊗ₖ glow β g h T A' j x)) := by
    simp only [X,wt_update,rest_update,glow]
  have h2 : ∑ x, ∑ f, X (Function.update x j f) (x j) =
      2*∑ v, wt lab src j v * signal β g h S T A A' (G v v) j v := by
    rw [resample,Finset.mul_sum]
    exact sum_congr rfl fun v _ => hX v
  by_cases hS : j ∈ S
  · have e (x : W n) : wt lab src j x * pairGain β g h S T A A' G j x =
        1/2*∑ f, X (Function.update x j f) (x j) := by
      simp only [h1,pairGain,hG.left j hS,Fintype.sum_bool]
      ring
    simp only [e]
    rw [← Finset.mul_sum,h2]; ring
  by_cases hT : j ∈ T
  · have e (x : W n) : wt lab src j x * pairGain β g h S T A A' G j x =
        1/2*∑ f, X (Function.update x j f) (x j) := by
      simp only [h1,pairGain,hG.right j hT,Fintype.sum_bool]
      ring
    simp only [e]
    rw [← Finset.mul_sum,h2]; ring
  have hs (v) : signal β g h S T A A' (G v v) j v = 0 := by
    rw [signal,act,act,ite_eq_right hS,ite_eq_right hT,zero_kronecker,kronecker_zero,
      gain_zero,add_zero]
  simp only [hs,mul_zero,sum_const_zero]
  apply sum_eq_zero_of_flip_n j
  intro x
  have hw : wt lab src j (Function.update x j (!x j)) = wt lab src j x := wt_update lab src j x _
  have hg (B : Finset (Fin n)) (hB : j ∉ B) (A : Fin n → Op C) :
      glow β g h B A j (Function.update x j (!x j)) = glow β g h B A j x := by
    rw [glow,glow,rest_update,act,ite_eq_right hB,smul_zero,smul_zero]
  rw [hw,pairGain,pairGain,hg S hS,hg T hT,Function.update_self,sgn_not]
  simp only [Function.update_idem]
  ring

omit [DecidableEq C] in
lemma gain_swap (M : W n → Op (C × C)) (j : Fin n) (X Y : Op C) :
    gain M j (X ⊗ₖ Y) = gain (fun y => (M y).submatrix (Equiv.prodComm C C) (Equiv.prodComm C C)) j
      (Y ⊗ₖ X) := by
  unfold gain
  refine sum_congr rfl fun y _ => ?_
  rw [← Copies.trace_reindex]
  have e : (Y ⊗ₖ X).submatrix (Equiv.prodComm C C).symm (Equiv.prodComm C C).symm = X ⊗ₖ Y := by
    ext a b
    exact mul_comm _ _
  rw [e]

/-- Spectral value of one slot. -/
def slotValue (g h : ℝ) (lab : Fin n → W q) (S T : Finset (Fin n)) : ℝ :=
  if S = T then √S.card else
    (√(∑ j ∈ S, (1+dim g h T j*√(T \ S).card)^2)+
      √(∑ j ∈ S, (1-dim g h T j*√(T \ S).card)^2))/2+loops lab (S ∩ T)*(h*√S.card)

lemma slot_value_le (hs : ∀ j, src j ≠ tar lab src j) {S T : Finset (Fin n)}
    (hB : Full lab (S ∩ T)) (hl : loops lab S = 0) (hd : S ≠ T → 0 < (T \ S).card)
    {A A' : Fin n → Op C} (hA : Axes S A) (hA' : Axes T A') (hg : 0 ≤ g) (hgh : g ≤ h)
    {M : W n → W n → Op (C × C)} (hP : ∀ v, IsPOVM (M v))
    (hM : ∀ y, ∀ i ∈ S ∩ T, ∀ v, M (flip i v) y = M v y) :
    ∑ j ∈ S, ∑ v, wt lab src j v * gain (M v) j (A j ⊗ₖ rest T A' (dim g h T) j v) ≤
      2^n*(Fintype.card C*Fintype.card C)*slotValue g h lab S T := by
  unfold slotValue
  split_ifs with h1
  · subst h1
    rw [inter_self] at hB hM
    refine (slot_diag hs hB hl hA A' _ (fun v => (hP v).posSemidef) hM).trans_eq ?_
    have ht (v) : ∑ y, (M v y).trace.re = Fintype.card C*Fintype.card C := by
      rw [← Complex.re_sum,← trace_sum,(hP v).sum_eq_one,trace_one,Complex.natCast_re,
        Fintype.card_prod]
      push_cast; rfl
    simp only [ht,sum_const,card_univ,nsmul_eq_mul]
    simp [W]; ring
  · refine slot_le hs hB hA hA' (hg.trans hgh) (fun j _ => ?_) (hd h1) hP hM
    unfold dim
    split_ifs
    · rwa [abs_of_nonneg hg]
    · rw [abs_of_nonneg (hg.trans hgh)]

/-- The register exchange of a joint family. -/
def turned (M : W n → W n → Op (C × C)) (v y : W n) : Op (C × C) :=
  (M v y).submatrix (Equiv.prodComm C C) (Equiv.prodComm C C)

/-- The two slots of an ordered pair. -/
lemma signal_eq {S T : Finset (Fin n)} {A A' : Fin n → Op C} {M : W n → W n → Op (C × C)} :
    ∑ j, ∑ v, wt lab src j v * signal β g h S T A A' (M v) j v =
      β*∑ j ∈ S, ∑ v, wt lab src j v * gain (M v) j (A j ⊗ₖ rest T A' (dim g h T) j v) +
      β*∑ j ∈ T, ∑ v, wt lab src j v * gain (turned M v) j (A' j ⊗ₖ rest S A (dim g h S) j v) := by
  have f (B : Finset (Fin n)) (F : Fin n → ℝ) : ∑ j ∈ B, F j = ∑ j, if j ∈ B then F j else 0 := by
    rw [← sum_filter]; simp
  rw [f S,f T,Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have a1 (v) : gain (M v) j (act β S A j ⊗ₖ rest T A' (dim g h T) j v) = if j ∈ S then
      β*gain (M v) j (A j ⊗ₖ rest T A' (dim g h T) j v) else 0 := by
    unfold act
    split_ifs
    · rw [smul_kronecker,gain_smul]
    · rw [zero_kronecker,gain_zero]
  have a2 (v) : gain (M v) j (rest S A (dim g h S) j v ⊗ₖ act β T A' j) = if j ∈ T then
      β*gain (turned M v) j (A' j ⊗ₖ rest S A (dim g h S) j v) else 0 := by
    unfold act
    split_ifs
    · rw [kronecker_smul,gain_smul,gain_swap]; rfl
    · rw [kronecker_zero,gain_zero]
  simp only [signal,a1,a2,mul_add,sum_add_distrib]
  congr 1
  · split_ifs
    · rw [Finset.mul_sum]; exact sum_congr rfl fun v _ => by ring
    · simp
  · split_ifs
    · rw [Finset.mul_sum]; exact sum_congr rfl fun v _ => by ring
    · simp

/-- Bound for an ordered pair, summed over the active bit. -/
lemma signal_le (hs : ∀ j, src j ≠ tar lab src j) {S T : Finset (Fin n)}
    (hB : Full lab (S ∩ T)) (hS : loops lab S = 0) (hT : loops lab T = 0)
    (hd : S ≠ T → 0 < (T \ S).card) (hd' : T ≠ S → 0 < (S \ T).card)
    {A A' : Fin n → Op C} (hA : Axes S A) (hA' : Axes T A') (hβ : 0 ≤ β) (hg : 0 ≤ g)
    (hgh : g ≤ h) {M : W n → W n → Op (C × C)} (hP : ∀ v, IsPOVM (M v))
    (hM : ∀ y, ∀ i ∈ S ∩ T, ∀ v, M (flip i v) y = M v y) :
    ∑ j, ∑ v, wt lab src j v * signal β g h S T A A' (M v) j v ≤
      β*(2^n*(Fintype.card C*Fintype.card C)*(slotValue g h lab S T+slotValue g h lab T S)) := by
  have hP' (v) : IsPOVM (turned M v) := Copies.povm_reindex (hP v) _
  have h1 := slot_value_le hs hB hS hd hA hA' hg hgh hP hM
  have h2 := slot_value_le (g := g) (h := h) hs (by rwa [inter_comm]) hT hd' hA' hA hg hgh hP'
    (fun y i hi v => by
      change (M _ y).submatrix _ _ = _
      rw [hM y i (by rwa [inter_comm])]; rfl)
  rw [signal_eq]
  have := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hβ
  linarith only [this]

/-- Bound at coincident masks for a positive family. -/
lemma signal_diag (hs : ∀ j, src j ≠ tar lab src j) {S : Finset (Fin n)}
    (hB : Full lab S) (hS : loops lab S = 0) {A : Fin n → Op C} (hA : Axes S A) (hβ : 0 ≤ β)
    {M : W n → W n → Op (C × C)} (hP : ∀ v y, (M v y).PosSemidef)
    (hM : ∀ y, ∀ i ∈ S, ∀ v, M (flip i v) y = M v y) :
    ∑ j, ∑ v, wt lab src j v * signal β g h S S A A (M v) j v ≤
      β*(2*(√S.card*∑ v, ∑ y, (M v y).trace.re)) := by
  have h1 := slot_diag hs hB hS hA A (dim g h S) hP hM
  have h2 := slot_diag hs hB hS hA A (dim g h S) (M := turned M)
    (fun v y => (hP v y).submatrix _) (fun y i hi v => by
      change (M _ y).submatrix _ _ = _
      rw [hM y i hi]; rfl)
  have ht (v y) : (turned M v y).trace = (M v y).trace := by
    change ∑ a, M v y (Equiv.prodComm C C a) (Equiv.prodComm C C a) = ∑ a, M v y a a
    exact (Equiv.prodComm C C).sum_comp fun a => M v y a a
  simp only [ht] at h2
  rw [signal_eq]
  have := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hβ
  linarith only [this]

end FrontierB.Blind
end C24
end
