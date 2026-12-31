import Pure.Kuprel
abbrev C24.WC (n : ℕ) := Fin n → Bool
open Finset
noncomputable section
namespace C24
variable {k t : ℕ}

structure Edges (k : ℕ) where
  word : Fin k → Bool → WC k
  self : ∀ j b, word j b j = b
  other : ∀ j b i, i ≠ j → word j b i = word j false i
  sep : ∀ j l b c, word j b = word l c → j = l

lemma cube_size (hk : 5 ≤ k) : 4 * k < 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ]; omega

/-- Greedy choice. Erase coordinate j on the used endpoints, then reinsert either bit.
At most twice as many vertices as used endpoints are forbidden. -/
theorem greedy_edges (hk : 5 ≤ k) : Nonempty (Edges k) := by
  let edge (w : WC k) (j : Fin k) (b : Bool) := Function.update w j b
  have build (I : Finset (Fin k)) : ∃ f : Fin k → WC k,
      ∀ j ∈ I, ∀ l ∈ I, ∀ b c, edge (f j) j b = edge (f l) l c → j = l := by
    induction I using Finset.induction_on with
    | empty => exact ⟨fun _ _ => false, by simp⟩
    | @insert j I hj ih =>
      obtain ⟨f,hf⟩ := ih
      let used := (I ×ˢ (univ : Finset Bool)).image (fun p => edge (f p.1) p.1 p.2)
      let bad := (used ×ˢ (univ : Finset Bool)).image (fun p => edge p.1 j p.2)
      have hu : used.card ≤ k * 2 := card_image_le.trans (by
        simpa [card_product] using Nat.mul_le_mul_right 2 (card_le_univ I))
      have hb : bad.card < (univ : Finset (WC k)).card := by
        apply card_image_le.trans_lt
        simp only [card_product, card_univ, Fintype.card_bool, WC, card_words]
        have := cube_size hk
        omega
      obtain ⟨w,_,hw⟩ := exists_mem_notMem_of_card_lt_card hb
      have free (l) (hl : l ∈ I) (b c) : edge w j b ≠ edge (f l) l c := by
        intro he
        apply hw
        apply mem_image.mpr
        refine ⟨(edge (f l) l c, w j), mem_product.mpr ⟨?_,mem_univ _⟩, ?_⟩
        · exact mem_image.mpr ⟨(l,c), mem_product.mpr ⟨hl,mem_univ _⟩,rfl⟩
        · change edge (edge (f l) l c) j (w j) = w
          rw [← he]; simp [edge]
      refine ⟨Function.update f j w, ?_⟩
      intro a ha l hl b c he
      rcases mem_insert.mp ha with rfl|ha1 <;> rcases mem_insert.mp hl with rfl|hl1
      · rfl
      · rw [Function.update_self, Function.update_of_ne (ne_of_mem_of_not_mem hl1 hj)] at he
        exact (free _ hl1 _ _ he).elim
      · rw [Function.update_self, Function.update_of_ne (ne_of_mem_of_not_mem ha1 hj)] at he
        exact (free _ ha1 _ _ he.symm).elim
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem ha1 hj),
          Function.update_of_ne (ne_of_mem_of_not_mem hl1 hj)] at he
        exact hf a ha1 l hl1 b c he
  obtain ⟨f,hf⟩ := build univ
  exact ⟨fun j => edge (f j) j, by simp [edge],
    fun j b i hi => by simp [edge, Function.update_of_ne hi],
    fun j l => hf j (mem_univ _) l (mem_univ _)⟩

abbrev Freq (t : ℕ) := Finset (Fin t)
def toggle (i : Fin t) (a : Freq t) := if i ∈ a then a.erase i else insert i a

@[simp] lemma toggle_twice (i : Fin t) (a : Freq t) : toggle i (toggle i a) = a := by
  by_cases hi : i ∈ a <;> simp [toggle,hi]

def good (S : Finset (Freq t)) (i : Fin t) := S.filter fun a => toggle i a ∈ S

lemma delete_bound {S C : Finset (Freq t)} (i : Fin t) :
    (good S i).card ≤ (good (S \ C) i).card + 2 * C.card := by
  calc
    _ ≤ (good (S \ C) i ∪ (C ∪ C.image (toggle i))).card := by
      apply card_le_card
      intro a ha
      obtain ⟨ha,ht⟩ := mem_filter.mp ha
      by_cases hc : a ∈ C
      · exact mem_union_right _ (mem_union_left _ hc)
      by_cases hu : toggle i a ∈ C
      · exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨_,hu,toggle_twice i a⟩))
      exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨ha,hc⟩,mem_sdiff.mpr ⟨ht,hu⟩⟩)
    _ ≤ _ := (card_union_le _ _).trans (Nat.add_le_add_left ((card_union_le _ _).trans
      (by rw [two_mul]; exact Nat.add_le_add_left card_image_le _)) _)

def lower (u t : ℕ) : Finset (Freq t) := univ.filter fun a => a.card ≤ u

lemma halves {u : ℕ} (ht : t = 2*u+1) :
    (lower u t).card = 2^(2*u) ∧ (lower u t)ᶜ.card = 2^(2*u) := by
  have h : (lower u t).card = (lower u t)ᶜ.card := by
    refine card_bij' (fun a _ => aᶜ) (fun a _ => aᶜ) ?_ ?_ ?_ ?_
    · intro a ha
      simp [lower,card_compl] at *
      have := card_le_univ a
      simp at this
      omega
    · intro a ha
      simp [lower,card_compl] at *
      omega
    · simp
    · simp
  have e := card_add_card_compl (lower u t)
  rw [show Fintype.card (Freq t) = 2^t by simp [Freq], ht, pow_succ] at e
  rw [ht] at h ⊢
  omega

lemma half_boundary {u : ℕ} (ht : t = 2*u+1) (i : Fin t) :
    (lower u t).card ≤ (good (lower u t) i).card + u.centralBinom ∧
    (lower u t)ᶜ.card ≤ (good (lower u t)ᶜ i).card + u.centralBinom := by
  let B := powersetCard u (univ.erase i)
  have cb : B.card = u.centralBinom := by
    simp [B,card_powersetCard,ht,Nat.centralBinom]
  have bound (S : Finset (Freq t)) (f : Freq t → Freq t)
      (h : ∀ a ∈ S, toggle i a ∉ S → f a ∈ B) (hf : Function.Injective f) :
      S.card ≤ (good S i).card + u.centralBinom := by
    rw [← card_filter_add_card_filter_not (s := S) (fun a => toggle i a ∈ S), ← cb]
    apply Nat.add_le_add_left
    exact card_le_card_of_injOn f (fun a ha => h a (mem_filter.mp ha).1 (mem_filter.mp ha).2)
      hf.injOn
  constructor
  · apply bound _ id _ Function.injective_id
    intro a ha hb
    simp [lower] at ha hb
    by_cases hi : i ∈ a
    · simp [toggle,hi,card_erase_of_mem] at hb
      omega
    simp [toggle,hi] at hb
    exact mem_powersetCard.mpr ⟨fun j hj => mem_erase.mpr
      ⟨ne_of_mem_of_not_mem hj hi,mem_univ _⟩,by simp; omega⟩
  · apply bound _ (toggle i) _ (Function.Involutive.injective (toggle_twice i))
    intro a ha hb
    simp [lower] at ha hb
    by_cases hi : i ∈ a
    · simp [toggle,hi,card_erase_of_mem] at hb
      rw [toggle,ite_eq_left hi]
      exact mem_powersetCard.mpr ⟨erase_subset_erase _ (subset_univ _),
        by rw [card_erase_of_mem hi]; omega⟩
    simp [toggle,hi] at hb
    omega
end C24
end
