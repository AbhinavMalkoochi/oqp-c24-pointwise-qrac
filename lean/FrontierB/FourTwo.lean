import FrontierB.PairSigns

/-! Pure projective `(4,2)` codes for every bias `1/2 < b ≤ 1/√3`. The parity of
the word selects which two bits lie along the first Clifford vector. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24
namespace FrontierB.FourTwo
open Frontier C24.FrontierB.Frame C24.FrontierB.PairSigns

abbrev Lab := Bool × Bool × Bool × Bool

/-- Complete a class and three signs to the four signs of that parity class. -/
def full (u : Lab) : Label := (u.1,u.2.1,u.2.2.1,u.2.2.2,u.1 ^^ u.2.1 ^^ u.2.2.1 ^^ u.2.2.2)
def word (u : Lab) : W 4 := fun i => place (full u) i.castSucc
lemma word_inj : Function.Injective word := by decide

variable {D : Type} [Fintype D] [DecidableEq D] {G : Fin 5 → Op D} {b C a c s : ℝ}

def enc (G : Fin 5 → Op D) (C a : ℝ) (u : Lab) : Op D := code G C a 0 1 (full u)

lemma unit₁ (h : 2*C^2+2*a^2=1) : 2*C^2+2*a^2+(0:ℝ)^2 = 1 := by linarith only [h]
lemma unit₂ : (1:ℝ)^2*(1-(0:ℝ)^2) = 1 := by norm_num

lemma sharp (h : IsClifford G) (hd : Fintype.card D = 4) (h1 : 2*C^2+2*a^2=1) (h2 : c^2+s^2=1)
    (hC : c*C=b) (ha : c*a+s/√2=b) : Sharp word (enc G C a) ((1+b)/2) := by
  refine ⟨fun u => code_state h hd (unit₁ h1) unit₂ _,fun i => ?_⟩
  have ho := tilt_ok h h2 i.castSucc
  refine ⟨split _,split_projective ho.1 ho.2,fun u => split_ok ho.1 ho.2
    (code_state h hd (unit₁ h1) unit₂ _).2 ?_⟩
  have hi : i.castSucc ≠ 4 := by clear ho; revert i; decide
  rw [word,separates h hd (unit₁ h1) unit₂ hC (by rw [← ha]; ring),ite_eq_right hi]
  linarith only

def bit (c t : Bool) : Fin 4 := if c then (if t then 3 else 2) else if t then 1 else 0

/-- The term left when both non-target signs are flipped. -/
def twist (G : Fin 5 → Op D) (a : ℝ) (c : Bool) : Op D :=
  (Complex.I*(a/(2*√2):ℝ)) • ((if c then G 1*G 0 - G 0*G 1 else G 3*G 2 - G 2*G 3) * G 4)

lemma pair (h : IsClifford G) (h1 : 2*C^2+2*a^2=1) (c s t x y : Bool) :
    code G C a 0 1 (c,s,t,x,y) + code G C a 0 1 (c,s,t,!x,!y) =
      (1/2:ℝ) • (1 + (C*sgn s) • G (if c then 2 else 0) + (C*sgn t) • G (if c then 3 else 1)) +
        (sgn x*sgn y) • twist G a c := by
  have hq (i) : G i * G i = 1 := h.square i
  have hq' (i) (X : Op D) : G i * (G i * X) = X := by rw [← Matrix.mul_assoc,hq,Matrix.one_mul]
  have hI (r : ℝ) (X : Op D) : (Complex.I*r) • X = r • (Complex.I • X) := by
    rw [mul_comm,mul_smul]; rfl
  have hn (r : Bool) : sgn (!r) = -sgn r := by cases r <;> simp
  simp only [code_eq h (unit₁ h1) unit₂,twist,hI]
  cases c <;> cases x <;> cases y <;>
  · simp only [fst,snd,lin,Fin.sum_univ_five,Bool.false_eq_true,↓reduceIte,Matrix.cons_val,
      Bool.not_true,Bool.not_false,sgn_true,sgn_false,add_mul,mul_add,sub_mul,Matrix.smul_mul,
      Matrix.mul_smul,Matrix.mul_assoc,hq',zero_mul,zero_smul,Matrix.mul_zero,add_zero]
    module

lemma gather (h : IsClifford G) (h1 : 2*C^2+2*a^2=1) (c t : Bool) :
    ∑ r : Bool × Bool × Bool, sgn (word (c,r) (bit c t)) • enc G C a (c,r) =
      (2*C) • G (bit c t).castSucc := by
  have hp (s r : Bool) : enc G C a (c,s,r,true) + enc G C a (c,s,r,false) = _ :=
    pair h h1 c s r true (!(c ^^ s ^^ r))
  have hw (s r x : Bool) : word (c,s,r,x) (bit c t) = if t then r else s := by
    clear hp; revert c t s r x; decide
  simp only [Fintype.sum_prod_type,hw]
  have he (s r : Bool) : ∑ x, sgn (if t then r else s) • enc G C a (c,s,r,x) =
      sgn (if t then r else s) • (enc G C a (c,s,r,true) + enc G C a (c,s,r,false)) := by
    rw [Fintype.sum_bool,smul_add]
  simp only [he,hp,Fintype.sum_bool]
  cases c <;> cases t <;>
  · simp only [bit,Bool.false_eq_true,↓reduceIte,Bool.xor_true,Bool.xor_false,Bool.not_true,
      Bool.not_false,sgn_true,sgn_false,Fin.castSucc_zero,Fin.reduceCastSucc]
    module

lemma bound (h : IsClifford G) (hd : Fintype.card D = 4) (h1 : 2*C^2+2*a^2=1) (hC : 0 ≤ C)
    (M : Test (W 4) D) (hM : IsPOVM M) :
    ∃ u i, score (word u) i M (enc G C a u) ≤ C/2 := by
  by_contra! bad
  let L (i : Fin 4) := ev M (G i.castSucc) (fun y => sgn (y i))
  have h2 (c t) : 4*C < 2*C*L (bit c t) := by
    have hs := sum_lt_sum_of_nonempty (univ_nonempty (α := Bool × Bool × Bool))
      fun r _ => bad (c,r) (bit c t)
    rw [score_sum (fun r => word (c,r)) (fun r => enc G C a (c,r)) _ M _ rfl,gather h h1,
      ev_smul] at hs
    have h8 : ∑ _r : Bool × Bool × Bool, C/2 = 4*C := by simp [Fintype.card_prod]; ring
    rwa [h8] at hs
  have hw := weighted h hM ![1,1,1,1,0] (fun y => ![y 0,y 1,y 2,y 3,false])
  have hr : √(∑ j, (![1,1,1,1,0]:Fin 5 → ℝ) j^2) = 2 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    simp [Fin.sum_univ_five]
    norm_num
  rw [hr,hd] at hw
  simp only [Fin.sum_univ_five,Matrix.cons_val] at hw
  push_cast at hw
  have x := h2 false false
  have y := h2 false true
  have z := h2 true false
  have w := h2 true true
  simp only [bit,Bool.false_eq_true,↓reduceIte,L,Fin.castSucc_zero,Fin.reduceCastSucc] at x y z w
  have hw' := mul_le_mul_of_nonneg_left hw (show 0 ≤ 2*C by positivity)
  linarith only [hw',x,y,z,w]

end FrontierB.FourTwo
open FrontierB.FourTwo

/-- The tilt sine of the pure projective `(4,2)` code of separate bias `b`. -/
def fourTwoTilt (b : ℝ) : ℝ := (b-√(1-3*b^2))/√2

/-- For `1/2 < b ≤ 1/√3` there are pure projective `(4,2)` states of separate
bias `b` and joint bias at most `b/(2√(1-s²)) < b²`. -/
theorem pure_projective_4_2_family {b : ℝ} (hb : 1/2 < b) (hb' : b ≤ 1/√3) :
    ∃ ρ : W 4 → Op (W 2), IsProjectivePureQRAC 4 2 ((1+b)/2) ρ ∧
      (∀ Q, IsPOVM Q → ∃ x i, (1-b/√(1-fourTwoTilt b^2)/2)/2 ≤ bitError Q ρ x i) ∧
      b/√(1-fourTwoTilt b^2)/2 < b^2 := by
  have h2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have h2p : 0 < √(2:ℝ) := by positivity
  have hb3 : 3*b^2 ≤ 1 := by
    have h := pow_le_pow_left₀ (by linarith) hb' 2
    rw [div_pow,Real.sq_sqrt (by norm_num)] at h
    linarith only [h]
  obtain ⟨r,hr⟩ : ∃ r, r = √(1-3*b^2) := ⟨_,rfl⟩
  have hr2 : r^2 = 1-3*b^2 := by rw [hr,Real.sq_sqrt (by linarith only [hb3])]
  have hr0 : 0 ≤ r := hr ▸ Real.sqrt_nonneg _
  have hrb : r < b := by nlinarith only [hr2,hb,hr0]
  obtain ⟨s,hs⟩ : ∃ s, s = fourTwoTilt b := ⟨_,rfl⟩
  have hs' : √2*s = b-r := by rw [hs,fourTwoTilt,← hr]; field_simp
  have hs2 : 2*s^2 = (b-r)^2 := by rw [← hs',mul_pow,h2]
  have hs0 : 0 < s := by nlinarith only [hs',h2p,hrb]
  have hs1 : s^2 < 1 := by nlinarith only [hs2,hr0,hrb,hb3,hb]
  obtain ⟨c,hc⟩ : ∃ c, c = √(1-s^2) := ⟨_,rfl⟩
  have hc2 : c^2 = 1-s^2 := by rw [hc,Real.sq_sqrt (by linarith only [hs1])]
  have hc0 : 0 < c := by rw [hc]; exact Real.sqrt_pos.mpr (by linarith only [hs1])
  have hst : s/√2 = (b-r)/2 := by
    rw [div_eq_iff h2p.ne']; linear_combination (√2/2)*hs' - (s/2)*h2
  have h1 : 2*(b/c)^2+2*((b-s/√2)/c)^2 = 1 := by
    rw [hst]
    field_simp
    linear_combination -2*hc2 + hs2 + 2*hr2
  obtain ⟨G,hG⟩ := exists_clifford 1
  have hd : Fintype.card (Fin (2^(1+1))) = 4 := rfl
  have hb0 : 0 < b := by linarith only [hb]
  have hh : Hard word (enc G (b/c) ((b-s/√2)/c)) ((1+b)/2) (b/c/2) :=
    ⟨sharp hG hd h1 (c := c) (s := s) (by linarith only [hc2]) (by field_simp) (by field_simp; ring),
      bound hG hd h1 (by positivity)⟩
  obtain ⟨ρ,hρ,hQ⟩ := Frontier.complete (m := 2) hh word_inj (by nlinarith only [hb3,hb]) (by decide)
  rw [← hs,← hc]
  refine ⟨ρ,hρ,hQ,?_⟩
  rw [div_div,div_lt_iff₀ (by positivity)]
  have hk : 1 < 2*b*c := by
    have h3 : 1 < (2*b*c)^2 := by
      have e : (2*b*c)^2 - 1 = (b-r)*(2*b-(1+2*b^2)*(b-r)) := by
        linear_combination 4*b^2*hc2 - 2*b^2*hs2 + hr2
      have h4 : 0 < (b-r)*(2*b-(1+2*b^2)*(b-r)) :=
        mul_pos (by linarith only [hrb]) (by nlinarith only [hb3,hr0,hb0,hrb,mul_pos hb0 hb0])
      linarith only [e,h4]
    nlinarith only [h3,mul_pos hb0 hc0]
  nlinarith only [hk,hb0]

/-- Even the pure conjecture fails for `(4,2)` on an interval of success probabilities. -/
theorem not_purePointwiseConjectureAt_4_2_family {p : ℝ} (hp : 3/4 < p)
    (hp' : p ≤ (1+1/√3)/2) : ¬ PurePointwiseConjectureAt 4 2 p := by
  obtain ⟨_,h,hQ,hb⟩ := pure_projective_4_2_family (b := 2*p-1) (by linarith) (by linarith)
  rw [show (1+(2*p-1))/2 = p by ring] at h
  exact Frontier.refutePure h hQ (by linarith only [hb])

theorem not_pointwiseConjectureAt_4_2_family {p : ℝ} (hp : 3/4 < p) (hp' : p ≤ (1+1/√3)/2) :
    ¬ PointwiseConjectureAt 4 2 p :=
  fun h => not_purePointwiseConjectureAt_4_2_family hp hp' h.pure

end C24
end
