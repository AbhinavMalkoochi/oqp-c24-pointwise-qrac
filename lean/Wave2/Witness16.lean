import Wave2.SmallReadout
import Wave2.SmallDual
import Wave2.QubitFiller

/-! The rational bound 377/1000 has a strict margin over 3/8. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24
set_option synthInstance.maxSize 512
attribute [local irreducible] score ev bitError Finset.sum
namespace Small

variable (F : Family) {Y : Type} [Fintype Y] {M : Test Y Space}

lemma total (hm : IsPOVM M) (π : Y → W 5) :
    ∑ j, ∑ y, ∑ z, ∑ l, (ev M (ket (bank F j false y z) l) (fun u => sgn (π u j)) -
      ev M (ket (bank F j true y z) l) (fun u => sgn (π u j))) ≤
      1/2 * (16 * (64 * (√5 * 4)) + 5 * (544/3)) := by
  have hc (z : W 6) : ∑ j, ev (rightTest M z) (F.G j) (fun u => sgn (π u j)) ≤ √5 * 4 := by
    simpa only [Fintype.card_fin,Nat.cast_ofNat] using
      cliff_bound F.hg (hm.right.pull (tag_iso (D := Fin 4) z)) π
  have h1 := sum_le_sum (s := univ) (fun z _ => hc z)
  rw [sum_comm] at h1
  have h2 := sum_le_sum (s := univ) (fun j _ => cross_cost F j hm (fun u => π u j))
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,W,Fintype.card_fun,
    Fintype.card_bool,Nat.cast_ofNat,Nat.cast_pow] at h1 h2
  simp only [paired,← Finset.mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    W,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
  linarith only [h1,h2]

lemma hard (e : Edges 5) : Hard (word e) (code F) (3/4) (123/500) := by
  refine ⟨sharp e F,fun M hm => ?_⟩
  by_contra! bad
  let π (u : W 16) (j : Fin 5) := u (Fin.castAdd 11 j)
  have hs (j : Fin 5) (y : W 4) (z : W 6) (l : Fin 2) :
      (2 : ℝ) * (123/500) < ev M (ket (bank F j false y z) l) (fun u => sgn (π u j)) -
        ev M (ket (bank F j true y z) l) (fun u => sgn (π u j)) := by
    have h (s : Bool) := bad (j,s,y,z,l) (Fin.castAdd 11 j)
    simp only [score,word,code,Fin.append_left,e.self] at h
    have h0 := h false
    have h1 := h true
    rw [sgn_false] at h0
    rw [sgn_true] at h1
    unfold π
    linarith
  have hh := (sum_lt_sum_of_nonempty univ_nonempty fun j _ =>
    sum_lt_sum_of_nonempty univ_nonempty fun y _ =>
    sum_lt_sum_of_nonempty univ_nonempty fun z _ =>
    sum_lt_sum_of_nonempty univ_nonempty fun l _ => hs j y z l).trans_le (total F hm π)
  have hu : √5 ≤ (2237/1000 : ℝ) := by
    nlinarith only [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]
  simp only [sum_const,card_univ,nsmul_eq_mul,W,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat] at hh
  linarith only [hh,hu]

end Small

theorem pure_projective_16_9 :
    ∃ ρ : W 16 → Op (W 9), IsProjectivePureQRAC 16 9 (3/4) ρ ∧
      (∀ Q, IsPOVM Q → ∃ x i, (377/1000 : ℝ) ≤ bitError Q ρ x i) ∧
      (∀ Q, IsPOVM Q → ∃ x i, (3/8 : ℝ) < bitError Q ρ x i) := by
  obtain ⟨F⟩ := frames_exist 1
  obtain ⟨e⟩ := greedy_edges (k := 5) (by decide)
  obtain ⟨R,hR⟩ := filler16
  obtain ⟨S,hS⟩ := (Small.hard F e).extend (Small.word_injective e) hR
  obtain ⟨ρ,hρ,hQ⟩ := hS.fit (m := 9) (by norm_num [Small.Space,Small.A,Small.B,W])
  rw [show (1-123/500:ℝ)/2 = 377/1000 by norm_num] at hQ
  refine ⟨ρ,hρ,hQ,fun Q h => ?_⟩
  obtain ⟨x,i,hi⟩ := hQ Q h
  exact ⟨x,i,lt_of_lt_of_le (by norm_num) hi⟩

end C24
end
