import Wave2.Dephase

/-! A coordinate-line design with a finite sign for each ordered pair of directions.
The label query is one-hot. It hides the direction of the scored bit. -/
open Matrix Finset
noncomputable section
namespace C24.Grid

abbrev Key (r k : ℕ) := Fin r → Fin k
abbrev SignTable (r : ℕ) := Fin r × Fin r → Bool
abbrev Label (r k d : ℕ) := Key r k × (Fin r → Fin d) × SignTable r
abbrev Query (r k d : ℕ) := Key r k ⊕ Label r k d
abbrev Input (r k d : ℕ) := Label r k d × Bool

variable {r k d : ℕ}

def bits (v : Input r k d) : Query r k d → Bool
  | .inl j => if j = v.1.1 then v.2 else false
  | .inr u => decide (u = v.1)

lemma bits_injective : Function.Injective (bits (r := r) (k := k) (d := d)) := by
  rintro ⟨u,s⟩ ⟨v,t⟩ h
  have he : u = v := by simpa [bits] using congrFun h (.inr u)
  subst v
  have hs : s = t := by simpa [bits] using congrFun h (.inl u.1)
  rw [hs]

def refresh (u : Label r k d) (a : Fin r) (j : Fin k) (l : Fin d) : Label r k d :=
  (Function.update u.1 a j, Function.update u.2.1 a l, u.2.2)

lemma refresh_sum (a : Fin r) (F : Label r k d → ℝ) :
    ∑ u, ∑ j, ∑ l, F (refresh u a j l) = (k:ℝ) * d * ∑ u, F u := by
  let T := Label r k d × Fin k × Fin d
  let swap : T → T := fun z => (refresh z.1 a z.2.1 z.2.2,z.1.1 a,z.1.2.1 a)
  have hs : Function.Involutive swap := by
    rintro ⟨⟨j,u,t⟩,i,l⟩
    simp [swap,refresh]
  have he := Equiv.sum_comp (hs.toPerm swap) (fun z => F z.1)
  change (∑ z : Label r k d × Fin k × Fin d, F (refresh z.1 a z.2.1 z.2.2)) =
    ∑ z : Label r k d × Fin k × Fin d, F z.1 at he
  simpa only [Fintype.sum_prod_type,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,
    Nat.cast_mul,nsmul_eq_mul,← Finset.mul_sum] using he

def phase (z : SignTable r) (a : Fin r) : ℝ := ∏ b, sgn (z (a,b))

lemma phase_sq (z : SignTable r) (a : Fin r) : phase z a ^ 2 = 1 := by
  simp [phase,← prod_pow]

def toggle (z : SignTable r) (a b : Fin r) :=
  Function.update z (a,b) (!z (a,b))

lemma toggle_phase (z : SignTable r) (a b : Fin r) :
    phase (toggle z a b) a = -phase z a := by
  have he : (∏ j ∈ univ.erase b, sgn (toggle z a b (a,j))) =
      ∏ j ∈ univ.erase b, sgn (z (a,j)) := by
    refine prod_congr rfl fun j hj => ?_
    rw [toggle,Function.update_of_ne (by simp [(mem_erase.mp hj).1])]
  unfold phase
  rw [← mul_prod_erase _ _ (mem_univ b),he,
    ← mul_prod_erase univ (fun j => sgn (z (a,j))) (mem_univ b)]
  simp [toggle]

lemma toggle_other (z : SignTable r) {a b : Fin r} (hab : a ≠ b) :
    phase (toggle z a b) b = phase z b := by
  exact prod_congr rfl fun j _ => by
    rw [toggle,Function.update_of_ne (by simp [Ne.symm hab])]

def flip (a b : Fin r) : Equiv.Perm (Label r k d) :=
  let f : Label r k d → Label r k d := fun u => (u.1,u.2.1,toggle u.2.2 a b)
  (show Function.Involutive f by intro u; simp [f,toggle]).toPerm f

def eraseSign (a : Fin r) (z : SignTable r) : SignTable r :=
  fun t => if t.1 = a ∨ t.2 = a then false else z t

lemma eraseSign_toggle (z : SignTable r) {a b i : Fin r} (h : a = i ∨ b = i) :
    eraseSign i (toggle z a b) = eraseSign i z := by
  funext t
  by_cases ht : t = (a,b)
  · subst t; simp [eraseSign,h]
  · simp [eraseSign,toggle,Function.update_of_ne ht]

variable [NeZero k] [NeZero d]
def maskKey (a : Fin r) (j : Key r k) : Key r k := Function.update j a 0
def mask (a : Fin r) (u : Label r k d) : Label r k d :=
  (maskKey a u.1,Function.update u.2.1 a 0,eraseSign a u.2.2)

lemma mask_flip (u : Label r k d) {a b i : Fin r} (h : a = i ∨ b = i) :
    mask i (flip a b u) = mask i u := by
  change (_,_,eraseSign i (toggle u.2.2 a b)) = _
  rw [eraseSign_toggle _ h]
  rfl

lemma mask_refresh (u : Label r k d) (a : Fin r) (j : Fin k) (l : Fin d) :
    mask a (refresh u a j l) = mask a u := by
  simp [mask,maskKey,refresh]

lemma key_apart {j k' : Key r k} (h : j ≠ k') :
    ∃ i, ∀ a, a ≠ i → maskKey a j ≠ maskKey a k' := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  refine ⟨i,fun a ha he => hi ?_⟩
  simpa [maskKey,Function.update_of_ne (Ne.symm ha)] using congrFun he i

lemma apart {u v : Label r k d} (h : u ≠ v) :
    ∃ i j, ∀ a, a ≠ i → a ≠ j → mask a u ≠ mask a v := by
  by_cases hk : u.1 = v.1
  · by_cases hd : u.2.1 = v.2.1
    · have hz : u.2.2 ≠ v.2.2 := fun he => h (Prod.ext hk (Prod.ext hd he))
      obtain ⟨⟨i,j⟩,hij⟩ := Function.ne_iff.mp hz
      refine ⟨i,j,fun a hi hj he => hij ?_⟩
      have ht := congrFun (Prod.mk.inj (Prod.mk.inj he).2).2 (i,j)
      simpa [eraseSign,Ne.symm hi,Ne.symm hj] using ht
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp hd
      refine ⟨i,i,fun a ha _ he => hi ?_⟩
      have ht := congrFun (Prod.mk.inj (Prod.mk.inj he).2).1 i
      simpa [Function.update_of_ne (Ne.symm ha)] using ht
  · obtain ⟨i,hi⟩ := key_apart hk
    exact ⟨i,i,fun a ha _ he => hi a ha (Prod.mk.inj he).1⟩

end C24.Grid
end
