import Pure.Basic
open Finset Matrix
open scoped ComplexOrder
noncomputable section
namespace C24
variable {n r g s : ℕ} {p : ℝ}

/-- A classical distribution to be implemented with square-root amplitudes. -/
def ClassicalCode (n r : ℕ) (p : ℝ) : Prop :=
  ∃ o : Fin (2^r) → W n, ∀ x : W n, ∃ d : Fin (2^r) → ℝ,
    (∀ a, 0 ≤ d a) ∧ (∑ a, d a) = 1 ∧
    ∀ i, 2*p-1 ≤ sgn (x i) * ∑ a, sgn (o a i) * d a

lemma ClassicalCode.of_map {D : Type} [Fintype D] (hc : Fintype.card D = 2^r)
    (o : D → W n) (h : ∀ x : W n, ∃ d : D → ℝ, (∀ a, 0 ≤ d a) ∧ (∑ a, d a) = 1 ∧
      ∀ i, 2*p-1 ≤ sgn (x i) * ∑ a, sgn (o a i) * d a) :
    ClassicalCode n r p := by
  let e : Fin (2^r) ≃ D := Fintype.equivOfCardEq (by rw [Fintype.card_fin,hc])
  refine ⟨o ∘ e,fun x => ?_⟩
  obtain ⟨d,hd,ht,hb⟩ := h x
  exact ⟨d ∘ e,fun a => hd _,(e.sum_comp d).trans ht,fun i => by
    simpa only [Function.comp_apply,e.sum_comp (fun a => sgn (o a i) * d a)] using hb i⟩

def parity (x : W n) : ℝ := ∏ i, sgn (x i)
def flipBit (x : W n) (i : Fin n) : W n := Function.update x i (!x i)
lemma parity_flip (x : W n) (i : Fin n) : parity (flipBit x i) = -parity x := by
  have e : ∏ j ∈ univ.erase i, sgn (flipBit x i j) = ∏ j ∈ univ.erase i, sgn (x j) :=
    prod_congr rfl fun j hj => by rw [flipBit,Function.update_of_ne (mem_erase.mp hj).1]
  unfold parity
  rw [← mul_prod_erase _ _ (mem_univ i), e, ← mul_prod_erase univ (fun j => sgn (x j)) (mem_univ i)]
  simp [flipBit]

lemma parity_pm (x : W n) : parity x = 1 ∨ parity x = -1 := by
  have h : parity x ^ 2 = 1 ^ 2 := by simp [parity,← prod_pow]
  exact sq_eq_sq_iff_eq_or_eq_neg.mp h

def evenWords (n : ℕ) : Finset (W n) := univ.filter fun x => parity x = 1
lemma even_card (s : ℕ) : Fintype.card (evenWords (s+1)) = 2^s := by
  let S := evenWords (s+1)
  have h : S.card = Sᶜ.card := by
    refine card_bij' (fun x _ => flipBit x 0) (fun x _ => flipBit x 0) ?_ ?_ ?_ ?_
    · intro x hx
      simp [S,evenWords] at hx
      simp [S,evenWords,parity_flip,hx]; norm_num
    · intro x hx
      simp [S,evenWords] at hx
      simp [S,evenWords,parity_flip,(parity_pm x).resolve_left hx]
    · simp [flipBit]
    · simp [flipBit]
  have e := card_add_card_compl S
  rw [card_words,pow_succ] at e
  rw [Fintype.card_coe]
  change S.card = _
  omega

lemma parity_group (hs : 1 / ((s:ℝ)+1) ≤ 1-p) : ClassicalCode (s+1) s p := by
  apply ClassicalCode.of_map (even_card s) Subtype.val
  intro x
  let v : Fin (s+1) → evenWords (s+1) := fun j =>
    ⟨if parity x = 1 then x else flipBit x j, by
      split_ifs with h
      · simp [evenWords,h]
      · simp [evenWords,parity_flip,(parity_pm x).resolve_left h]⟩
  let d (a : evenWords (s+1)) : ℝ := ∑ j, if a = v j then 1 / ((s:ℝ)+1) else 0
  refine ⟨d,fun a => sum_nonneg fun j _ => by split <;> positivity,?_,fun i => ?_⟩
  · unfold d
    rw [sum_comm]
    simp [nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)
  have he : ∑ a, sgn (a.val i) * d a =
      ∑ j, sgn ((v j).val i) * (1/((s:ℝ)+1)) := by
    simp only [d,Finset.mul_sum]
    rw [sum_comm]
    simp [mul_ite]
  rw [he,Finset.mul_sum]
  calc
    _ ≤ ∑ j : Fin (s+1), (1/((s:ℝ)+1) - if j = i then 2*(1/((s:ℝ)+1)) else 0) := by
      rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
        Nat.cast_add,Nat.cast_one,mul_one_div_cancel (by positivity)]
      simp only [sum_ite_eq',mem_univ,ite_true]; linarith
    _ ≤ _ := by
      apply sum_le_sum
      intro j _
      by_cases h : j = i
      · subst j
        simp only [v,ite_true]
        split <;> simp [flipBit,← mul_assoc] <;> linarith
      · have e : (v j).val i = x i := by
          simp only [v]
          split <;> simp [flipBit,Function.update_of_ne (Ne.symm h)]
        rw [e,← mul_assoc,sgn_mul_self,one_mul,ite_eq_right h,sub_zero]

lemma ClassicalCode.append {n' r' : ℕ} (h : ClassicalCode n r p)
    (h' : ClassicalCode n' r' p) : ClassicalCode (n+n') (r+r') p := by
  obtain ⟨o,ho⟩ := h
  obtain ⟨u,hu⟩ := h'
  refine ClassicalCode.of_map (D := Fin (2^r) × Fin (2^r')) (by simp [pow_add])
    (fun a => Fin.append (o a.1) (u a.2)) ?_
  intro x
  obtain ⟨d,hd,ht,hb⟩ := ho (x ∘ Fin.castAdd n')
  obtain ⟨f,hf,hg,hc⟩ := hu (x ∘ Fin.natAdd n)
  refine ⟨fun a => d a.1 * f a.2,fun a => mul_nonneg (hd _) (hf _),?_,?_⟩
  · simp only [Fintype.sum_prod_type, ← Finset.mul_sum,hg,mul_one,ht]
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simp only [Fintype.sum_prod_type,Fin.append_left,← mul_assoc,← Finset.mul_sum,hg,mul_one]
    exact hb j
  · intro j
    rw [Fintype.sum_prod_type,sum_comm]
    simp only [Fin.append_right,← Finset.mul_sum,← Finset.sum_mul,ht,one_mul]
    exact hc j

/-- Only the final group absorbs the extra coordinates, with its own larger denominator. -/
lemma parity_groups (hs : 1 / ((s:ℝ)+1) ≤ 1-p) (hn : (g+1)*(s+1) ≤ n) :
    ClassicalCode n (n-(g+1)) p := by
  induction g generalizing n with
  | zero =>
    simp only [zero_add,one_mul] at hn ⊢
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [Nat.succ_sub_one]
    apply parity_group
    apply le_trans _ hs
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast hn
  | succ g ih =>
    rw [Nat.succ_mul] at hn
    have hlen : g+1 ≤ (g+1)*(s+1) := Nat.le_mul_of_pos_right (g+1) (Nat.succ_pos s)
    have h := (parity_group hs).append (ih (n := n-(s+1)) (by omega))
    rwa [show s+1+(n-(s+1)) = n by omega,
      show s + (n-(s+1)-(g+1)) = n-(g+1+1) by omega] at h

def compBasis (D : Type) [DecidableEq D] : Test D D :=
  fun a => diagonal fun b => if a = b then 1 else 0

lemma basis_povm (D : Type) [Fintype D] [DecidableEq D] : IsPOVM (compBasis D) where
  posSemidef a := posSemidef_diagonal_iff.mpr fun b => by
    split <;> simp
  sum_eq_one := by ext i j; by_cases h : i = j <;>
    simp [compBasis,Matrix.sum_apply,Matrix.one_apply,h]

lemma basis_prob {D : Type} [Fintype D] [DecidableEq D] (a : D) (R : Op D) :
    (compBasis D a * R).trace = R a a := by
  simp [compBasis,trace,Matrix.diagonal_mul]

lemma ClassicalCode.pure (h : ClassicalCode n r p) :
    ∃ U : Bank (Fin (2^r)) (W n), UnitBank U ∧
      ∃ M : Test (W n) (Fin (2^r)), IsPOVM M ∧
        ∀ x i, 2*p-1 ≤ sgn (x i) * ev M (ket U x) (fun y => sgn (y i)) := by
  obtain ⟨o,ho⟩ := h
  choose d hd ht hb using ho
  let U : Bank (Fin (2^r)) (W n) := Matrix.of fun a x => ↑(√(d x a))
  have e (x a) : ket U x a a = (d x a : ℂ) := by
    simp only [ket_apply,U,of_apply,Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,
      Real.mul_self_sqrt (hd x a)]
  refine ⟨U,?_, send (compBasis _) o,(basis_povm _).send _,?_⟩
  · intro x
    simp only [trace,diag_apply,e,← Complex.ofReal_sum,ht,Complex.ofReal_one]
  · intro x i
    rw [ev_send,ev_sum]
    simp only [basis_prob,e,Complex.ofReal_re]
    exact hb x i
end C24
end
