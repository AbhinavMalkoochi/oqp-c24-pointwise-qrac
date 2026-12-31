import Frontier.CliffordBits
import Frontier.Threshold

/-! Rødgaard's mixed five-bit obstruction. The edge register occupies
five coordinates and the Clifford state four. A four-dimensional
tensor-product filler handles all remaining inputs. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24.Frontier
variable {n : ℕ} {D E I : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  {P : Prop} {x : I → W n} {R : I → Op D} {S : W n → Op E} {b t : ℝ}

lemma Sep.patch (h : Sep P x R (fun _ _ => b)) (hi : Function.Injective x)
    (g : Sep P id S (fun _ _ => b))
    (hb : ∀ M, IsPOVM M → ∃ u i, score (x u) i M (R u) ≤ t) :
    ∃ T : W n → Op (D ⊕ E), Sep P id T (fun _ _ => b) ∧
      ∀ M, IsPOVM M → ∃ y i, score y i M (T y) ≤ t := by
  classical
  let A := inc (Sum.inl : D → D ⊕ E)
  let B := inc (Sum.inr : E → D ⊕ E)
  have ha : Aᴴ * A = 1 := inc_iso Sum.inl_injective
  have hc : Bᴴ * B = 1 := inc_iso Sum.inr_injective
  let T (y : W n) := if hy : ∃ u, x u = y then liftR A (R hy.choose) else liftR B (S y)
  refine ⟨T,⟨fun y => ?_,fun i => ?_⟩,fun M hM => ?_⟩
  · unfold T
    split
    · exact (h.den _).lift ha
    · exact (g.den _).lift hc
  · obtain ⟨M,hM,hP,hm⟩ := h.sep i
    obtain ⟨N,hN,hQ,hn⟩ := g.sep i
    refine ⟨joinM M N,hM.joinM hN,fun hp => (hP hp).joinM (hQ hp),fun y => ?_⟩
    unfold T
    split_ifs with hy
    · rw [ev_left]
      simpa only [hy.choose_spec,id_eq] using hm hy.choose
    · rw [ev_right]
      exact hn y
  · obtain ⟨u,i,hu⟩ := hb _ (hM.pull ha)
    have hx : ∃ v, x v = x u := ⟨u,rfl⟩
    exact ⟨x u,i,by unfold T; rw [dite_eq_left hx,hi hx.choose_spec,score_lift]; exact hu⟩

namespace Five
abbrev X := Fin 5 × Bool
abbrev Gens := Fin 5 → Op (Fin 4)
abbrev F := Unit × Fin 5

def label (e : Edges 5) (u : X) : W 5 := e.word u.1 u.2

lemma inj (e : Edges 5) : Function.Injective (label e) := by
  rintro ⟨i,s⟩ ⟨j,t⟩ he
  change e.word i s = e.word j t at he
  obtain rfl := e.sep i j s t he
  have hh := congrFun he i
  rw [e.self,e.self] at hh
  rw [hh]

def encode (G : Gens) (u : X) :=
  mix (1/2) (smallCoin.flagState u.1) (axisState G u.1 u.2)

lemma sep (e : Edges 5) {G : Gens} (hG : IsClifford G) :
    Sep False (label e) (encode G) (fun _ _ => 1/2) := by
  have h := smallCoin.flag_sep id (fun j => e.word j false) (label e) Prod.fst
    (fun u i hi => e.other u.1 u.2 i hi)
  have g : Sep False (label e) (fun u => axisState G u.1 u.2)
      (fun u i => if i=u.1 then 1 else 0) := by
    refine ⟨fun _ => axis_den hG _ _,fun i => ⟨_,(hG.proj_pvm i).1,False.elim,fun u => ?_⟩⟩
    rw [axis_ev hG,label]
    split
    · next hi => rw [hi,e.self,sgn_mul_self]
    · rw [mul_zero]
  apply (h.mix g (a := 1/2) (by norm_num) (by norm_num)).weaken id
  intro u i
  simp only [id_eq]
  split <;> norm_num

lemma cap (e : Edges 5) {G : Gens} (hG : IsClifford G)
    (M : Test (W 5) (F ⊕ Fin 4)) (hM : IsPOVM M) :
    ∃ u i, score (label e u) i M (encode G u) ≤ √5/10 := by
  by_contra! bad
  let N := fun y => (M y).toBlocks₂₂
  have hh (i : Fin 5) : 2*(√5/10) < (1/4)*ev N (G i) (fun y => sgn (y i)) := by
    have h₀ := bad (i,false) i
    have h₁ := bad (i,true) i
    simp only [encode,ev_mix,score,label,e.self,sgn_false,sgn_true,axisState,ev_smul,
      Fintype.card_fin,Nat.cast_ofNat] at h₀ h₁
    rw [← ev_proj G i]
    unfold N
    linarith only [h₀,h₁]
  have ht := sum_lt_sum_of_nonempty univ_nonempty fun i _ => hh i
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum] at ht
  have hb := cliff_bound hG hM.right id
  simp only [id_eq,Fintype.card_fin,Nat.cast_ofNat] at hb
  unfold N at ht
  norm_num at ht
  linarith only [ht,hb]

end Five
end C24.Frontier

namespace C24
open Frontier
theorem mixed_5_4_p34 :
    ∃ ρ : W 5 → Op (W 4), IsQRAC 5 4 (3/4) ρ ∧
      ∀ Q, IsPOVM Q → ∃ x i, bias Q ρ x i ≤ √5/10 := by
  obtain ⟨e⟩ := greedy_edges (k := 5) (by decide)
  obtain ⟨G,hG⟩ := exists_clifford 1
  obtain ⟨R,hR⟩ := qubit_three
  obtain ⟨S,hS⟩ := Sharp.shorten (n := 5) (m := 1) (hR.append hR)
  have hs : Sep False id S (fun _ _ => 1/2) := by
    convert Sep.ofSharp (P := False) hS using 1
    norm_num
  obtain ⟨T,hT,ht⟩ := (Five.sep e hG).patch (Five.inj e) hs (Five.cap e hG)
  have h : Sep False id T (fun _ _ => 2*(3/4)-1) := by convert hT using 1; norm_num
  obtain ⟨ρ,hρ,_,hb⟩ := h.fit (m := 4) (p := 3/4) (by norm_num [Five.F]) ht
  exact ⟨ρ,hρ,hb⟩

theorem not_pointwiseConjectureAt_5_4_p34 : ¬ PointwiseConjectureAt 5 4 (3/4) := by
  obtain ⟨ρ,hρ,hQ⟩ := mixed_5_4_p34
  exact mixed_refutation hρ hQ (by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)])

theorem min_failing_n_at_three_quarters_eq_five :
    (∀ n ≤ 4, ∀ m : ℕ, PointwiseConjectureAt n m (3/4)) ∧
      ¬ PointwiseConjectureAt 5 4 (3/4) :=
  ⟨pointwiseConjectureAt_four_or_less,not_pointwiseConjectureAt_5_4_p34⟩
end C24
end
