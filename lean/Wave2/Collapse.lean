import Wave2.GridConverse

/-! Arbitrary compression and collapse to coin-flip error for every p < 1. -/
open Matrix Finset
noncomputable section
namespace C24

variable {I J D : Type} [Fintype J] [Fintype D] [DecidableEq D] {p b : ℝ}

/-- The distinguished family can be embedded into longer strings. This incurs
no change in the word-POVM converse. Fill the remaining inputs by parity groups. -/
theorem complete_fragment {x : I → J → Bool} {R : I → Op D} (hx : Function.Injective x)
    (hs : Sharp x R p) (hp : p < 1)
    (hb : ∀ (n : ℕ) (e : J ↪ Fin n) (M : Test (W n) D), IsPOVM M →
      ∃ u j, sgn (x u j) * ev M (R u) (fun y => sgn (y (e j))) ≤ b) (c : ℕ) :
    ∃ n m : ℕ, m+c ≤ n ∧ ∃ ρ : W n → Op (W m), IsProjectivePureQRAC n m p ρ ∧
      ∀ Q, IsPOVM Q → ∃ x i, (1-b)/2 ≤ bitError Q ρ x i := by
  classical
  obtain ⟨l,hl⟩ := exists_nat_gt (1/(1-p))
  have hl' : 1 / ((l:ℝ)+1) ≤ 1-p := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by linarith)] at hl
    linarith
  let n := Fintype.card J + (c+1)*(l+1) + Fintype.card D + c + 1
  let m := n-c
  have hn : (c+1)*(l+1) ≤ n := by unfold n; omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card J ≤ Fintype.card (Fin n) by rw [Fintype.card_fin]; unfold n; omega)
  let word (u : I) (i : Fin n) :=
    if h : ∃ j, e j = i then x u h.choose else false
  have hw (u j) : word u (e j) = x u j := by
    have he : ∃ k, e k = e j := ⟨j,rfl⟩
    rw [show word u (e j) = _ from dite_eq_left he,e.injective he.choose_spec]
  have hwi : Function.Injective word := by
    intro u v he
    apply hx
    funext j
    rw [← hw,he,hw]
  have hhard : Hard word R p b := by
    refine ⟨⟨hs.norm,fun i => ?_⟩,fun M hM => ?_⟩
    · by_cases h : ∃ j, e j = i
      · obtain ⟨j,rfl⟩ := h
        obtain ⟨M,hM,hm⟩ := hs.sep j
        exact ⟨M,hM,fun u => by rw [hw]; exact hm u⟩
      · refine ⟨_,const_projective false,fun u => ?_⟩
        simp [word,h,(hs.norm u).2,hp.le]
    · obtain ⟨u,j,hu⟩ := hb n e M hM
      exact ⟨u,e j,by rw [score,hw]; exact hu⟩
  obtain ⟨S,hS⟩ := (parity_groups hl' hn).sharp
  obtain ⟨T,hT⟩ := hhard.extend hwi hS
  refine ⟨n,m,by unfold m n; omega,hT.fit ?_⟩
  rw [Fintype.card_sum,Fintype.card_fin]
  have hdim : Fintype.card D ≤ 2^(n-(c+1)) :=
    (Nat.lt_two_pow_self (n := Fintype.card D)).le.trans
      (Nat.pow_le_pow_right (by decide) (by unfold n; omega))
  apply (Nat.add_le_add_right hdim _).trans
  rw [← mul_two,← pow_succ,show n-(c+1)+1 = m by unfold m n; omega]

set_option synthInstance.maxSize 512 in
theorem pure_projective_coin_flip_collapse_all_p (p : ℝ) (_hp : 1/2 < p) (hp' : p < 1)
    (ε : ℝ) (he : 0 < ε) (c : ℕ) :
    ∃ n m : ℕ, m+c ≤ n ∧
      ∃ ρ : W n → Op (W m), IsProjectivePureQRAC n m p ρ ∧
        ∀ Q, IsPOVM Q → ∃ x i, (1/2:ℝ)-ε ≤ bitError Q ρ x i := by
  obtain ⟨q,hq,_,_,hs⟩ := big_prefix he 0
  obtain ⟨r,hr⟩ := exists_nat_gt (2/(1-p))
  have hr' : 2 ≤ (r:ℝ)*(1-p) := ((div_lt_iff₀ (by linarith : 0 < 1-p)).mp hr).le
  have hr0 : 0 < (r:ℝ) := lt_trans (by exact div_pos (by norm_num) (by linarith)) hr
  let _ : NeZero r := ⟨by exact_mod_cast hr0.ne'⟩
  obtain ⟨F⟩ := frames_exist q
  apply complete_fragment Grid.bits_injective (Grid.sharp F hr') hp' (b := 2*ε) _ c |>.imp
  · intro n
    rintro ⟨m,hn,ρ,hρ,hQ⟩
    exact ⟨m,hn,ρ,hρ,fun Q h => by
      obtain ⟨x,i,hi⟩ := hQ Q h
      exact ⟨x,i,by linarith only [hi]⟩⟩
  · intro n e M hM
    obtain ⟨u,s,hu⟩ := Grid.converse F hM (fun j y => y (e (.inl j)))
    refine ⟨(u,s),.inl u.1,?_⟩
    simp only [Grid.bits,ite_true]
    exact hu.trans (by linarith only [hs,he])

theorem pure_coin_flip_collapse_all_p (p : ℝ) (hp : 1/2 < p) (hp' : p < 1)
    (ε : ℝ) (he : 0 < ε) (c : ℕ) (_hc : 1 ≤ c) :
    ∃ n m : ℕ, m+c ≤ n ∧ ∃ ρ : W n → Op (W m), IsPureQRAC n m p ρ ∧
      ∀ Q, IsPOVM Q → ∃ x i, 1/2-ε ≤ bitError Q ρ x i := by
  obtain ⟨n,m,hn,ρ,hρ,hQ⟩ := pure_projective_coin_flip_collapse_all_p p hp hp' ε he c
  exact ⟨n,m,hn,ρ,hρ.isPureQRAC,hQ⟩

theorem no_pure_error_function_below_half (p : ℝ) (hp : 1/2 < p) (hp' : p < 1) (c : ℕ) :
    ¬ ∃ f : ℝ → ℝ, f p < 1/2 ∧
      ∀ n m : ℕ, m+c ≤ n → ∀ ρ : W n → Op (W m), IsPureQRAC n m p ρ →
        ∃ Q, IsPOVM Q ∧ ∀ x i, bitError Q ρ x i ≤ f p := by
  rintro ⟨f,hf,hb⟩
  obtain ⟨n,m,hn,ρ,hρ,hQ⟩ := pure_projective_coin_flip_collapse_all_p p hp hp'
    ((1/2 - f p)/2) (by linarith) c
  obtain ⟨Q,hM,hl⟩ := hb n m hn ρ hρ.isPureQRAC
  obtain ⟨x,i,hi⟩ := hQ Q hM
  linarith only [hf,hi,hl x i]

end C24
end
