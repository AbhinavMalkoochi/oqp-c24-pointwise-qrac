import FrontierB.CopyPhase

/-! Pure suffix words that carry a seed. Two copies of the suffix, averaged over
the words with a given seed, do not depend on the seed: the seed is a list of
parities of three bits, and two copies of a qubit cube only see sign degree two. -/
open Matrix Finset
open scoped ComplexOrder Kronecker
noncomputable section
namespace C24
namespace FrontierB.Blind
variable {D E K U V : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E] [Fintype K]
  [DecidableEq K] [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] {n m : ℕ} {p : ℝ}

/-- Two copies of the suffix, summed over the words with seed `u`. -/
def twin (F : W n → Op D) (κ : W n → U) (u : U) : Op (D × D) :=
  ∑ b, if κ b = u then F b ⊗ₖ F b else 0

/-- A pure projective code whose two-copy average ignores the seed. -/
structure Hidden (F : W n → Op D) (κ : W n → U) (p : ℝ) : Prop where
  sharp : Sharp id F p
  blind : ∀ u u', twin F κ u = twin F κ u'

/-- One qubit cube hides the parity of its three bits. -/
lemma hidden_cube : ∃ F : W 3 → Op (Fin 2), Hidden F (fun b => b 0 ^^ b 1 ^^ b 2) (3/4) := by
  let w (x : W 3) (i : Fin 3) := sgn (x i) * (1 / √3)
  let R (x : W 3) := (1/2:ℝ) • bloch pauli (w x)
  have hn (x) : state (R x) := by
    apply bloch_pure pauli_clifford
    simp [w,mul_pow]
  refine ⟨R,⟨hn,fun i => ⟨proj pauli i,pauli_clifford.proj_pvm i,fun x => ?_⟩⟩,?_⟩
  · have he := binary_score (pauli_clifford.proj_pvm i).1 (hn x).2 (x i)
    have he' : sgn (x i) * ev (proj pauli i) (R x) sgn = 1/√3 := by
      unfold R
      rw [ev_smul,ev,proj_pay,pauli_clifford.bloch_moment]
      cases hx : x i <;> simp [w,hx]
    rw [he'] at he
    have hl : (1:ℝ)/2 ≤ 1/√3 :=
      one_div_le_one_div_of_le (by positivity) (by norm_num [Real.sqrt_le_iff])
    rw [id_eq]
    linarith only [he,hl]
  · let Q (s t u : Bool) : Op (Fin 2) := (1/2:ℝ) • (1 + ((sgn s*(1/√3)) • pauli 0 +
      (sgn t*(1/√3)) • pauli 1 + (sgn u*(1/√3)) • pauli 2))
    have hR (x) : R x = Q (x 0) (x 1) (x 2) := by
      simp only [R,Q,w,bloch,Fin.sum_univ_three]
    let e : Bool × Bool × Bool ≃ W 3 :=
      ⟨fun a => ![a.1,a.2.1,a.2.2],fun x => (x 0,x 1,x 2),fun _ => rfl,
        fun x => by funext i; fin_cases i <;> rfl⟩
    have h1 (u) : twin R (fun b => b 0 ^^ b 1 ^^ b 2) u =
        ∑ r, ∑ s, ∑ t, if (r ^^ s ^^ t) = u then Q r s t ⊗ₖ Q r s t else 0 := by
      unfold twin
      simp only [hR]
      rw [← e.sum_comp]
      simp only [Fintype.sum_prod_type]
      rfl
    have key : twin R (fun b => b 0 ^^ b 1 ^^ b 2) false =
        twin R (fun b => b 0 ^^ b 1 ^^ b 2) true := by
      rw [h1,h1]
      simp only [Fintype.sum_bool,Bool.xor_true,Bool.xor_false,Bool.not_true,Bool.not_false,
        ite_true,ite_false,reduceCtorEq,add_zero,zero_add,Q,sgn_true,sgn_false]
      ext a b
      simp only [Matrix.add_apply,kroneckerMap_apply,Matrix.smul_apply,Complex.real_smul]
      push_cast
      ring
    intro u u'
    cases u <;> cases u' <;> first | rfl | exact key | exact key.symm

omit [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E] in
lemma shuffle (A B : Op D) (X Y : Op E) : (A ⊗ₖ X) ⊗ₖ (B ⊗ₖ Y) =
    ((A ⊗ₖ B) ⊗ₖ (X ⊗ₖ Y)).submatrix (Equiv.prodProdProdComm D E D E)
      (Equiv.prodProdProdComm D E D E) := by
  ext a b
  simp only [kroneckerMap_apply,submatrix_apply,Equiv.prodProdProdComm_apply]
  ring

omit [Fintype U] [Fintype V] in
lemma Hidden.append {F : W n → Op D} {G : W m → Op E} {κ : W n → U} {μ : W m → V}
    (h : Hidden F κ p) (g : Hidden G μ p) : Hidden (productCode F G)
      (fun x => (κ fun i => x (Fin.castAdd m i),μ fun i => x (Fin.natAdd n i))) p := by
  refine ⟨h.sharp.append g.sharp,?_⟩
  have e (u : U × V) : twin (productCode F G)
      (fun x => (κ fun i => x (Fin.castAdd m i),μ fun i => x (Fin.natAdd n i))) u =
      (twin F κ u.1 ⊗ₖ twin G μ u.2).submatrix (Equiv.prodProdProdComm D E D E)
        (Equiv.prodProdProdComm D E D E) := by
    unfold twin
    rw [← (Fin.appendEquiv n m).sum_comp,Fintype.sum_prod_type]
    ext a b
    simp only [Matrix.sum_apply,submatrix_apply,kroneckerMap_apply,Finset.sum_mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    have a1 : (fun i => Fin.append x y (Fin.castAdd m i)) = x := by
      funext i; exact Fin.append_left _ _ _
    have a2 : (fun i => Fin.append x y (Fin.natAdd n i)) = y := by
      funext i; exact Fin.append_right _ _ _
    change (if (κ fun i => Fin.append x y (Fin.castAdd m i),
      μ fun i => Fin.append x y (Fin.natAdd n i)) = u then
      (F (fun i => Fin.append x y (Fin.castAdd m i)) ⊗ₖ
        G (fun i => Fin.append x y (Fin.natAdd n i))) ⊗ₖ
      (F (fun i => Fin.append x y (Fin.castAdd m i)) ⊗ₖ
        G (fun i => Fin.append x y (Fin.natAdd n i))) else 0 : Op _) a b = _
    rw [a1,a2,shuffle]
    by_cases h1 : κ x = u.1 <;> by_cases h2 : μ y = u.2 <;> simp [Prod.ext_iff,h1,h2]
  intro u u'
  rw [e,e,h.blind u.1 u'.1,g.blind u.2 u'.2]

omit [Fintype U] [Fintype V] in
lemma Hidden.relabel {F : W n → Op D} {κ : W n → U} (h : Hidden F κ p) (e : D ≃ E) (f : U ≃ V) :
    Hidden (fun x => liftR (inc e) (F x)) (fun x => f (κ x)) p := by
  refine ⟨h.sharp.relabel e,?_⟩
  have h1 (u : V) : twin (fun x => liftR (inc e) (F x)) (fun x => f (κ x)) u =
      liftR (inc e ⊗ₖ inc e) (twin F κ (f.symm u)) := by
    unfold twin
    rw [liftR,Matrix.mul_sum,Matrix.sum_mul]
    refine sum_congr rfl fun x _ => ?_
    simp only [← f.eq_symm_apply]
    split_ifs
    · simp only [liftR,conjTranspose_kronecker,mul_kronecker_mul]
    · simp
  intro u u'
  rw [h1,h1,h.blind _ (f.symm u')]

/-- `r` qubits store `3r` bits and hide `r` parities from two copies. -/
theorem hidden_seeds (r : ℕ) (hr : 0 < r) : ∃ (F : W (3*r) → Op (Fin (2^r)))
    (κ : W (3*r) → Fin (2^r)), Hidden F κ (3/4) := by
  induction r, hr using Nat.le_induction with
  | base =>
    obtain ⟨F,hF⟩ := hidden_cube
    exact ⟨_,_,hF.relabel (Equiv.refl _) (Fintype.equivOfCardEq (by simp))⟩
  | succ r hr ih =>
    obtain ⟨F,κ,hF⟩ := ih
    obtain ⟨G,hG⟩ := hidden_cube
    exact ⟨_,_,(hF.append hG).relabel (Fintype.equivOfCardEq (by simp [pow_succ]))
      (Fintype.equivOfCardEq (by simp [pow_succ]))⟩

/-- Number of words with a given seed. -/
def hits (κ : W n → U) (u : U) : ℝ := ∑ b, if κ b = u then 1 else 0

omit [Fintype U] in
lemma Hidden.hits_eq {F : W n → Op D} {κ : W n → U} (h : Hidden F κ p) (u u' : U) :
    hits κ u = hits κ u' := by
  have e (u : U) : (twin F κ u).trace.re = hits κ u := by
    unfold twin hits
    rw [trace_sum,Complex.re_sum]
    refine sum_congr rfl fun b _ => ?_
    split_ifs
    · rw [trace_kronecker,(h.sharp.norm b).2]; simp
    · simp
  rw [← e,← e,h.blind u u']

lemma Hidden.hits_pos {F : W n → Op D} {κ : W n → U} (h : Hidden F κ p) (u : U) :
    0 < hits κ u := by
  have h1 : ∑ u, hits κ u = 2^n := by
    unfold hits
    rw [sum_comm]
    simp [W]
  have h2 : ∑ u', hits κ u' = Fintype.card U*hits κ u := by
    rw [sum_congr rfl fun u' _ => h.hits_eq u' u]
    simp
  rw [h2] at h1
  by_contra! hn
  have : (Fintype.card U:ℝ)*hits κ u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hn
  rw [h1] at this
  exact absurd this (not_le.mpr (by positivity))

/-- Append a fixed vector. -/
def dock (E : Type) [DecidableEq E] (f : D → ℂ) : Bank (E × D) E :=
  Matrix.of fun a e => if a.1 = e then f a.2 else 0

omit [Fintype D] [DecidableEq D] in
lemma dock_lift (f : D → ℂ) (X : Op E) : liftR (dock E f) X = X ⊗ₖ pureV f := by
  ext a b
  simp only [liftR,dock,Matrix.mul_apply,Matrix.of_apply,conjTranspose_apply,ite_mul,zero_mul,
    sum_ite_eq,mem_univ,ite_true,kroneckerMap_apply,pureV_apply]
  rw [sum_eq_single_of_mem b.1 (mem_univ _) fun c _ hc => by rw [ite_eq_right (Ne.symm hc)]; simp,
    ite_eq_left rfl]
  ring

omit [DecidableEq D] in
lemma dock_iso {f : D → ℂ} (hf : (pureV f).trace = 1) : (dock E f)ᴴ * dock E f = 1 := by
  have hf' : ∑ d, star (f d) * f d = 1 := by
    rw [← hf]
    exact sum_congr rfl fun d _ => mul_comm _ _
  ext a b
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply]
  simp only [conjTranspose_apply,dock,Matrix.of_apply]
  by_cases h : a = b
  · subst h
    rw [sum_eq_single_of_mem a (mem_univ _) fun c _ hc => by simp [hc],ite_eq_left rfl]
    simpa using hf'
  · rw [ite_eq_right h]
    refine sum_eq_zero fun c _ => sum_eq_zero fun d _ => ?_
    by_cases h1 : c = a
    · rw [ite_eq_right (fun h2 : c = b => h (h1.symm.trans h2)),mul_zero]
    · rw [ite_eq_right h1,star_zero,zero_mul]

/-- The reported prefix. -/
def prefix' (M : Test (W (n+m)) D) : Test (W n) D := fun y => ∑ z, M (Fin.append y z)

lemma prefix_povm {M : Test (W (n+m)) D} (h : IsPOVM M) : IsPOVM (prefix' M) := by
  refine ⟨fun y => posSemidef_sum _ fun z _ => h.posSemidef _,?_⟩
  rw [← h.sum_eq_one,← (Fin.appendEquiv n m).sum_comp,Fintype.sum_prod_type]
  rfl

omit [DecidableEq D] in
lemma prefix_score (M : Test (W (n+m)) D) (x : W n) (b : W m) (j : Fin n) (R : Op D) :
    score (Fin.append x b) (Fin.castAdd m j) M R = score x j (prefix' M) R := by
  classical
  rw [score,score,ev_sum,ev_sum,← (Fin.appendEquiv n m).sum_comp,Fintype.sum_prod_type]
  simp only [Fin.appendEquiv,Equiv.coe_fn_mk,Fin.append_left,prefix',Finset.sum_mul,trace_sum,
    Complex.re_sum,Finset.mul_sum]

/-- A joint test of two suffixed states is, on average over the words with a
given seed, one fixed test of the bare states. -/
theorem Hidden.strip [Nonempty U] {F : W m → Op D} {κ : W m → U} (h : Hidden F κ p)
    {Y : Type} [Fintype Y] {M : Test Y ((E × D) × (E × D))} (hM : IsPOVM M) :
    ∃ N : Test Y (E × E), IsPOVM N ∧ ∀ (u : U) (X Z : Op E) (y : Y),
      ∑ b, (if κ b = u then (M y * ((X ⊗ₖ F b) ⊗ₖ (Z ⊗ₖ F b))).trace.re else 0) =
        hits κ u * (N y * (X ⊗ₖ Z)).trace.re := by
  choose f hf using fun b => (h.sharp.norm b).1
  have hf' (b) : (pureV (f b)).trace = 1 := by
    change (vecMulVec _ _).trace = 1
    rw [← hf]; exact (h.sharp.norm b).2
  obtain ⟨u₀⟩ := ‹Nonempty U›
  have h0 := h.hits_pos u₀
  let J (b) : Bank ((E × D) × (E × D)) (E × E) := dock E (f b) ⊗ₖ dock E (f b)
  have hJ (b) : (J b)ᴴ * J b = 1 := kron_iso (dock_iso (hf' b)) (dock_iso (hf' b))
  have hJ' (b) (X Z : Op E) : (X ⊗ₖ F b) ⊗ₖ (Z ⊗ₖ F b) = liftR (J b) (X ⊗ₖ Z) := by
    have h1 : F b = pureV (f b) := hf b
    rw [h1,← dock_lift,← dock_lift]
    simp only [J,liftR,conjTranspose_kronecker,mul_kronecker_mul]
  let N (y : Y) : Op (E × E) := (hits κ u₀)⁻¹ • ∑ b, if κ b = u₀ then pull (J b) M y else 0
  have hN : IsPOVM N := by
    refine ⟨fun y => (posSemidef_sum _ fun b _ => ?_).smul (inv_nonneg.mpr h0.le),?_⟩
    · split_ifs
      · exact (hM.pull (hJ b)).posSemidef y
      · exact PosSemidef.zero
    · rw [← Finset.smul_sum,sum_comm]
      have e (b) : ∑ y, (if κ b = u₀ then pull (J b) M y else 0) =
          (if κ b = u₀ then (1:ℝ) else 0) • (1 : Op (E × E)) := by
        split_ifs
        · rw [(hM.pull (hJ b)).sum_eq_one,one_smul]
        · simp
      rw [sum_congr rfl fun b _ => e b,← Finset.sum_smul,smul_smul]
      change ((hits κ u₀)⁻¹*hits κ u₀) • _ = _
      rw [inv_mul_cancel₀ h0.ne',one_smul]
  refine ⟨N,hN,fun u X Z y => ?_⟩
  have e1 (u : U) : ∑ b, (if κ b = u then (M y * ((X ⊗ₖ F b) ⊗ₖ (Z ⊗ₖ F b))).trace.re else 0) =
      (M y * ((X ⊗ₖ Z) ⊗ₖ twin F κ u).submatrix (Equiv.prodProdProdComm E D E D)
        (Equiv.prodProdProdComm E D E D)).trace.re := by
    have e2 : ((X ⊗ₖ Z) ⊗ₖ twin F κ u).submatrix (Equiv.prodProdProdComm E D E D)
        (Equiv.prodProdProdComm E D E D) =
        ∑ b, if κ b = u then (X ⊗ₖ F b) ⊗ₖ (Z ⊗ₖ F b) else 0 := by
      ext a b
      simp only [twin,submatrix_apply,kroneckerMap_apply,Matrix.sum_apply,Finset.mul_sum]
      refine sum_congr rfl fun c _ => ?_
      split_ifs
      · rw [shuffle]; rfl
      · simp
    rw [e2,Finset.mul_sum,trace_sum,Complex.re_sum]
    refine sum_congr rfl fun b _ => ?_
    split_ifs <;> simp
  rw [e1,h.blind u u₀,← e1,h.hits_eq u u₀]
  simp only [hJ',pull_prob]
  change _ = _ * (((hits κ u₀)⁻¹ • ∑ b, if κ b = u₀ then pull (J b) M y else 0) * _).trace.re
  rw [Matrix.smul_mul,trace_smul,Complex.smul_re,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ h0.ne',
    one_mul,Finset.sum_mul,trace_sum,Complex.re_sum]
  refine sum_congr rfl fun b _ => ?_
  split_ifs <;> simp

end FrontierB.Blind
end C24
end
