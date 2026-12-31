import FrontierB.PairSigns

/-! A pure projective `(5,2,3/4)` code on two qubits. Every state is a cut of
five Clifford reflections, every separate test is a reflection, and the joint
bias is at most `√(3/52) < 1/4`. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24
namespace FrontierB.FiveProjective
open Frontier C24.FrontierB.Frame C24.FrontierB.PairSigns

lemma sq40 : √(3/40:ℝ)^2 = 3/40 := Real.sq_sqrt (by norm_num)

variable {D : Type} [Fintype D] [DecidableEq D] {G : Fin 5 → Op D}

def enc (G : Fin 5 → Op D) : Label → Op D := code G (2*√(3/40)) (√(3/40)) (1/2) (2/√3)

lemma unit₁ : 2*(2*√(3/40:ℝ))^2+2*√(3/40:ℝ)^2+(1/2)^2 = 1 := by
  linear_combination 10*sq40
lemma unit₂ : (2/√(3:ℝ))^2*(1-(1/2)^2) = 1 := by
  rw [div_pow,Real.sq_sqrt (by norm_num)]; norm_num

lemma sharp (h : IsClifford G) (hd : Fintype.card D = 4) : Sharp place (enc G) (3/4) := by
  have h30 : √(5/6:ℝ) = 10/3*√(3/40) := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)]
    linear_combination -(100/9)*sq40
  have h6 : √(6:ℝ) = √2*√3 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have h2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have h3 := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  refine ⟨code_state h hd unit₁ unit₂,fun i => ?_⟩
  have ho := tilt_ok h (c := √(5/6)) (d := 1/√6)
    (by rw [Real.sq_sqrt (by norm_num),div_pow,Real.sq_sqrt (by norm_num)]; norm_num) i
  refine ⟨split _,split_projective ho.1 ho.2,fun u => split_ok ho.1 ho.2
    (code_state h hd unit₁ unit₂ u).2 ?_⟩
  rw [separates h hd unit₁ unit₂ (b := 1/2) (by rw [h30]; linear_combination (20/3)*sq40)]
  · split <;> norm_num
  · rw [h30,h6]
    have e : 1/(√2*√3)*(2/√3*(1-(1/2)^2))/√(2:ℝ) = 1/4 := by
      field_simp
      rw [h2]
      norm_num
    rw [e]
    linear_combination (10/3)*sq40

/-- Target bits: a class, one of its two bits, and its label sign. -/
def bit (c t : Bool) : Fin 5 := if c then (if t then 3 else 2) else if t then 1 else 0

lemma gather (h : IsClifford G) (c t : Bool) :
    ∑ s : Bool × Bool × Bool × Bool, sgn (place (c,s) (bit c t)) • enc G (c,s) =
      (8*√(3/40)) • G (bit c t) := by
  have ha (s r : Bool) := average h unit₁ unit₂ c s r
  simp only [Fintype.sum_prod_type]
  cases c <;> cases t <;>
  · simp only [place,bit,Bool.false_eq_true,↓reduceIte,Matrix.cons_val,← Finset.smul_sum]
    simp only [enc,ha]
    simp only [Fintype.sum_bool,sgn_true,sgn_false,Bool.false_eq_true,↓reduceIte]
    module

lemma gather_last (h : IsClifford G) :
    ∑ u : Label, sgn (place u 4) • enc G u = (4:ℝ) • G 4 := by
  have ha (c s r : Bool) := average h unit₁ unit₂ c s r
  have hp (c s t x y : Bool) : place (c,s,t,x,y) 4 = c := by cases c <;> rfl
  simp only [Fintype.sum_prod_type,hp,← Finset.smul_sum]
  simp only [enc,ha]
  simp only [Fintype.sum_bool,sgn_true,sgn_false,Bool.false_eq_true,↓reduceIte]
  module

lemma bound (h : IsClifford G) (hd : Fintype.card D = 4) (M : Test (W 5) D) (hM : IsPOVM M) :
    ∃ u i, score (place u) i M (enc G u) ≤ √(3/52) := by
  by_contra! bad
  let L (i : Fin 5) := ev M (G i) (fun y => sgn (y i))
  have h1 (c t) : 16*√(3/52) < 8*√(3/40)*L (bit c t) := by
    have hs := sum_lt_sum_of_nonempty (univ_nonempty (α := Bool × Bool × Bool × Bool))
      fun s _ => bad (c,s) (bit c t)
    rw [score_sum (fun s => place (c,s)) (fun s => enc G (c,s)) _ M _ rfl,gather h,ev_smul] at hs
    simpa [Fintype.card_prod] using hs
  have h2 : 32*√(3/52) < 4*L 4 := by
    have hs := sum_lt_sum_of_nonempty (univ_nonempty (α := Label)) fun s _ => bad s 4
    rw [score_sum place (enc G) _ M _ rfl,gather_last h,ev_smul] at hs
    simpa [Fintype.card_prod] using hs
  have hw := weighted h hM ![10*√(3/40),10*√(3/40),10*√(3/40),10*√(3/40),3] id
  have hr : √(∑ j, (![10*√(3/40),10*√(3/40),10*√(3/40),10*√(3/40),3]:Fin 5 → ℝ) j^2) =
      26*√(3/52) := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    have h5 := Real.sq_sqrt (show (0:ℝ) ≤ 3/52 by norm_num)
    simp only [Fin.sum_univ_five,Matrix.cons_val]
    linear_combination 400*sq40-676*h5
  rw [hr,hd] at hw
  simp only [Fin.sum_univ_five,Matrix.cons_val,id] at hw
  push_cast at hw
  have a := h1 false false
  have b := h1 false true
  have c := h1 true false
  have d := h1 true true
  simp only [bit,Bool.false_eq_true,↓reduceIte,L] at a b c d h2
  linarith only [hw,a,b,c,d,h2]

end FrontierB.FiveProjective
open FrontierB.FiveProjective

/-- Pure projective `(5,2)` states with every separate bias `1/2`, while each
joint decoder has a word and bit of bias at most `√(3/52) < 1/4`. -/
theorem pure_projective_5_2_p34 :
    ∃ ρ : W 5 → Op (W 2), IsProjectivePureQRAC 5 2 (3/4) ρ ∧
      (∀ Q, IsPOVM Q → ∃ x i, (1-√(3/52))/2 ≤ bitError Q ρ x i) ∧
      (3/8:ℝ) < (1-√(3/52))/2 := by
  obtain ⟨G,hG⟩ := exists_clifford 1
  have hd : Fintype.card (Fin (2^(1+1))) = 4 := rfl
  obtain ⟨ρ,hρ,hQ⟩ := Frontier.complete (m := 2) ⟨sharp hG hd,bound hG hd⟩
    C24.FrontierB.PairSigns.place_inj (by norm_num) (by decide)
  refine ⟨ρ,hρ,hQ,?_⟩
  have h : √(3/52:ℝ) < 1/4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith only [h]

theorem not_purePointwiseConjectureAt_5_2_p34 : ¬ PurePointwiseConjectureAt 5 2 (3/4) := by
  obtain ⟨_,h,hQ,hb⟩ := pure_projective_5_2_p34
  exact Frontier.refutePure h hQ (lt_of_eq_of_lt (by norm_num) hb)

theorem not_pointwiseConjectureAt_5_2_p34 : ¬ PointwiseConjectureAt 5 2 (3/4) :=
  fun h => not_purePointwiseConjectureAt_5_2_p34 h.pure

end C24
end
