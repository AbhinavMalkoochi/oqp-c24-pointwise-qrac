import FrontierB.RankEndpoint
import Frontier.PairPrior

/-! Marked games: every role has one scored coordinate whose separate test is
exact. Two explicit measurements bound the score below in terms of the number of
coordinates and the average unmarked cost; Clifford blocks bound it above. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24
open Frontier

variable {l : ℕ} {D Y : Type} [Fintype D] [DecidableEq D] [Fintype Y]

/-- A finite marked game with sharp signed tests `A`. -/
structure MarkedGame (l : ℕ) (D Y : Type) [Fintype D] [DecidableEq D] [Fintype Y] where
  test : Fin l → Op D
  herm : ∀ i, (test i).IsHermitian
  square : ∀ i, test i*test i = 1
  state : Y → Op D
  density : ∀ r, (state r).PosSemidef ∧ (state r).trace = 1
  word : Y → W l
  mark : Y → Fin l
  prior : Y → ℝ
  nonneg : ∀ r, 0 ≤ prior r
  total : ∑ r, prior r = 1
  exact : ∀ r, sgn (word r (mark r))*(test (mark r)*state r).trace.re = 1

namespace MarkedGame
variable (G : MarkedGame l D Y)

/-- Expectation of the `j`-th test on a role. -/
def value (r : Y) (j : Fin l) : ℝ := (G.test j*G.state r).trace.re
/-- Average bias of a joint measurement on the marked coordinate. -/
def score (M : Test (W l) D) : ℝ :=
  ∑ r, G.prior r*C24.score (G.word r) (G.mark r) M (G.state r)
/-- Average total separate error over all coordinates. -/
def cost : ℝ := ∑ r, G.prior r*∑ j, (1-sgn (G.word r j)*G.value r j)/2
/-- Roles with the same mark have the same weak sign on every coordinate. -/
def Aligned : Prop := ∀ i j, ∃ s : Bool, ∀ r, G.mark r = i →
  0 ≤ sgn s*(sgn (G.word r i)*G.value r j)
/-- Probability of a mark. -/
def weight (i : Fin l) : ℝ := ∑ r, if G.mark r = i then G.prior r else 0

lemma weight_nonneg (i : Fin l) : 0 ≤ G.weight i :=
  sum_nonneg fun r _ => by split; exacts [G.nonneg r,le_rfl]

lemma weight_sum : ∑ i, G.weight i = 1 := by
  unfold weight
  rw [sum_comm]
  simpa using G.total

lemma by_mark (a : Fin l → ℝ) : ∑ r, G.prior r*a (G.mark r) = ∑ i, a i*G.weight i := by
  unfold weight
  simp only [Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  simp [mul_comm]

/-- The square measurement with a unit vector of coefficients. -/
lemma square_measurement (a : Fin l → ℝ) (ha : ∑ i, a i^2 = 1) :
    ∃ M, IsPOVM M ∧ G.score M = ∑ i, a i*G.weight i := by
  let X (i : Fin l) : Op D := a i • G.test i
  have hX (i) : (X i).IsHermitian := hermScale (G.herm i) _
  let M (y : W l) : Op D := (1/2:ℝ) • sqTest X 1 y
  have hE : energy X = 1 := by
    have e (i) : X i*X i = a i^2 • (1:Op D) := by
      rw [smul_mul_smul_comm,G.square,pow_two]
    simp only [energy,e,← Finset.sum_smul,ha,one_smul]
  have hM : IsPOVM M := by
    refine ⟨fun y => ?_,?_⟩
    · have hs : (signSum X y).IsHermitian := hermSum fun i _ => hermScale (hX i) _
      exact ((hermSquare (isHermitian_one.add (hermScale hs 1))).smul
        (by positivity)).smul (by norm_num)
    · unfold M
      rw [← Finset.smul_sum,sqTest_sum,hE]
      module
  have hm (i) : marginal M i = X i := by
    have h : marginal M i = (1/2:ℝ) • marginal (sqTest X 1) i := by
      simp only [marginal,pay,M,Finset.smul_sum,smul_comm (sgn _)]
    rw [h,sqTest_marginal]
    module
  refine ⟨M,hM,?_⟩
  rw [← G.by_mark a]
  refine sum_congr rfl fun r _ => ?_
  congr 1
  change sgn _*(marginal M (G.mark r)*G.state r).trace.re = _
  rw [hm,Matrix.smul_mul,trace_smul,Complex.smul_re,smul_eq_mul]
  linear_combination a (G.mark r)*G.exact r

/-- Some joint measurement has bias at least `1/√l`, without alignment. -/
theorem bias_ge_inv_sqrt : ∃ M, IsPOVM M ∧ 1/√(l:ℝ) ≤ G.score M := by
  let q := √(∑ i, G.weight i^2)
  have hc : (1:ℝ) ≤ l*∑ i, G.weight i^2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin l))) (f := G.weight)
    simpa [G.weight_sum] using h
  have hl : (0:ℝ) < l := by
    rcases Nat.eq_zero_or_pos l with h|h
    · subst h; norm_num at hc
    · exact_mod_cast h
  have hS : 1/(l:ℝ) ≤ ∑ i, G.weight i^2 := by
    rw [div_le_iff₀ hl]; linarith only [hc]
  have hS0 : 0 < ∑ i, G.weight i^2 := lt_of_lt_of_le (by positivity) hS
  have hq : 0 < q := Real.sqrt_pos.mpr hS0
  have hq2 : q^2 = ∑ i, G.weight i^2 := Real.sq_sqrt hS0.le
  obtain ⟨M,hM,hs⟩ := G.square_measurement (fun i => G.weight i/q) (by
    simp only [div_pow,← Finset.sum_div,← hq2]
    exact div_self (by positivity))
  refine ⟨M,hM,?_⟩
  have he : ∑ i, G.weight i/q*G.weight i = q := by
    have h : ∑ i, G.weight i/q*G.weight i = (∑ i, G.weight i^2)/q := by
      rw [Finset.sum_div]
      exact sum_congr rfl fun i _ => by ring
    rw [h,← hq2]
    field_simp
  rw [hs,he,← Real.sqrt_one,← Real.sqrt_div zero_le_one]
  exact Real.sqrt_le_sqrt hS

/-- Measuring one coordinate and copying it with chosen signs. -/
lemma single_measurement (hG : G.Aligned) (j : Fin l) :
    ∃ M, IsPOVM M ∧ ∑ r, G.prior r*(sgn (G.word r j)*G.value r j) ≤ G.score M := by
  choose s hs using fun i => hG i j
  let P (b : Bool) : Op D := (1/2:ℝ) • (1+sgn b • G.test j)
  have hP : IsPOVM P := by
    refine ⟨fun b => psd_of_projection
      (hermScale (isHermitian_one.add (hermScale (G.herm j) _)) _) ?_,?_⟩
    · unfold P
      rw [smul_mul_smul_comm,add_mul,Matrix.one_mul,mul_add,Matrix.mul_one,smul_mul_smul_comm,
        G.square,sgn_mul_self]
      module
    · simp only [Fintype.sum_bool,P,sgn_true,sgn_false]
      module
  let g (b : Bool) : W l := fun i => b ^^ s i
  refine ⟨send P g,hP.send g,sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ?_ (G.nonneg r)⟩
  have he : C24.score (G.word r) (G.mark r) (send P g) (G.state r) =
      sgn (s (G.mark r))*(sgn (G.word r (G.mark r))*G.value r j) := by
    have hx (b c : Bool) : sgn (b ^^ c) = sgn b*sgn c := by cases b <;> cases c <;> simp
    have hp : pay P (fun b => sgn (g b (G.mark r))) = sgn (s (G.mark r)) • G.test j := by
      simp only [pay,Fintype.sum_bool,g,hx,P,sgn_true,sgn_false]
      module
    rw [C24.score,ev_send,ev,hp,Matrix.smul_mul,trace_smul,Complex.smul_re,smul_eq_mul,value]
    ring
  have h0 := hs (G.mark r) r rfl
  have ha : |sgn (s (G.mark r))*(sgn (G.word r (G.mark r))*G.value r j)| = |G.value r j| := by
    simp only [abs_mul]
    have hb (b : Bool) : |sgn b| = 1 := by cases b <;> simp
    simp only [hb,one_mul]
  have hb : sgn (G.word r j)*G.value r j ≤ |G.value r j| := by
    have h : |sgn (G.word r j)*G.value r j| = |G.value r j| := by
      rw [abs_mul]; cases G.word r j <;> simp
    exact (le_abs_self _).trans_eq h
  rw [he,← abs_of_nonneg h0,ha]
  exact hb

/-- In an aligned game some joint measurement has bias at least `1-2a/l`. -/
theorem bias_ge_cost (hG : G.Aligned) :
    ∃ M, IsPOVM M ∧ 1-2*G.cost/l ≤ G.score M := by
  have hl : 0 < l := by
    by_contra h
    have h0 : l = 0 := by omega
    subst h0
    have := G.weight_sum
    norm_num at this
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  let t (j : Fin l) := ∑ r, G.prior r*(sgn (G.word r j)*G.value r j)
  have hs : ∑ j, t j = l-2*G.cost := by
    have h : ∑ j, t j = ∑ r, G.prior r*(l-2*∑ j, (1-sgn (G.word r j)*G.value r j)/2) := by
      unfold t
      rw [sum_comm]
      refine sum_congr rfl fun r _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.mul_sum]
      have e (j) : 2*((1-sgn (G.word r j)*G.value r j)/2) = 1-sgn (G.word r j)*G.value r j := by
        ring
      simp only [e,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
      ring
    rw [h]
    have e (r) : G.prior r*(l-2*∑ j, (1-sgn (G.word r j)*G.value r j)/2) =
        l*G.prior r-2*(G.prior r*∑ j, (1-sgn (G.word r j)*G.value r j)/2) := by ring
    simp only [e,sum_sub_distrib,← Finset.mul_sum,G.total,mul_one]
    rfl
  have : Nonempty (Fin l) := ⟨⟨0,hl⟩⟩
  obtain ⟨j,_,hj⟩ := exists_le_of_sum_le (s := (univ : Finset (Fin l))) univ_nonempty
    (f := fun _ => 1-2*G.cost/l) (g := t) (by
      rw [hs,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      apply le_of_eq
      field_simp)
  obtain ⟨M,hM,hm⟩ := G.single_measurement hG j
  exact ⟨M,hM,hj.trans hm⟩

lemma cost_nonneg : 0 ≤ G.cost := by
  refine sum_nonneg fun r _ => mul_nonneg (G.nonneg r) (sum_nonneg fun j _ => ?_)
  have hp : (1-sgn (G.word r j) • G.test j).PosSemidef := by
    have h := hermSquare (isHermitian_one.sub (hermScale (G.herm j) (sgn (G.word r j))))
    have e : (1-sgn (G.word r j) • G.test j)*(1-sgn (G.word r j) • G.test j) =
        (2:ℝ) • (1-sgn (G.word r j) • G.test j) := by
      rw [sub_mul,Matrix.one_mul,mul_sub,Matrix.mul_one,smul_mul_smul_comm,G.square,sgn_mul_self]
      module
    rw [e] at h
    simpa only [inv_smul_smul₀ (two_ne_zero' ℝ)] using h.smul (show (0:ℝ) ≤ 2⁻¹ by norm_num)
  have h := trace_mul_nonneg hp (G.density r).1
  rw [sub_mul,Matrix.one_mul,trace_sub,(G.density r).2,Matrix.smul_mul,trace_smul,Complex.sub_re,
    Complex.smul_re,smul_eq_mul,Complex.one_re] at h
  unfold value
  linarith only [h]

/-- Theorem 17: the large-error bound for aligned marked games. -/
theorem aligned_bound (hG : G.Aligned) :
    ∃ M, IsPOVM M ∧ 2/(1+√(1+8*G.cost)) ≤ G.score M := by
  obtain ⟨M,hM,h1⟩ := G.bias_ge_inv_sqrt
  obtain ⟨N,hN,h2⟩ := G.bias_ge_cost hG
  have hl : 0 < l := by
    by_contra h
    have h0 : l = 0 := by omega
    subst h0
    have := G.weight_sum
    norm_num at this
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  let q := √(1+8*G.cost)
  have ha := G.cost_nonneg
  have hq : q^2 = 1+8*G.cost := Real.sq_sqrt (by linarith only [ha])
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  let w := √(l:ℝ)
  have hw : 0 < w := Real.sqrt_pos.mpr hl'
  have hw2 : w^2 = l := Real.sq_sqrt hl'.le
  by_cases h : 2/(1+q) ≤ 1/w
  · exact ⟨M,hM,h.trans h1⟩
  · refine ⟨N,hN,le_trans ?_ h2⟩
    push Not at h
    rw [div_lt_div_iff₀ hw (by positivity)] at h
    have h3 : 1+q < 2*w := by linarith only [h]
    have h4 : (1+q)^2 < 4*l := by rw [← hw2]; nlinarith only [h3,hq0,hw]
    have h5 : 2*G.cost = (q-1)*(q+1)/4 := by linarith only [hq]
    have h6 : 1 ≤ q := by nlinarith only [hq,hq0,ha]
    rw [h5,div_le_iff₀ (by positivity : 0 < 1+q)]
    have h7 : (q-1)*(q+1)/4/l*(1+q) ≤ q-1 := by
      rw [div_mul_eq_mul_div,div_le_iff₀ hl']
      have := mul_le_mul_of_nonneg_left h4.le (sub_nonneg.mpr h6)
      linarith only [this]
    linarith only [h7]

end MarkedGame

/-! ### Equal-angle Clifford blocks -/

namespace FrontierB.Marked
variable {d k : ℕ} {Γ : Fin d → Op D}

/-- The reflection in the direction `v`. -/
def direction (Γ : Fin d → Op D) (v : Fin d → ℝ) : Op D := ∑ a, v a • Γ a

lemma direction_mul (h : IsClifford Γ) (v : Fin d → ℝ) (hv : ∑ a, v a^2 = 1) :
    direction Γ v*direction Γ v = 1 := by
  unfold direction
  rw [h.sq,hv,one_smul]

/-- A word measurement collects at most the largest signed vector sum. -/
lemma block_bound (h : IsClifford Γ) (v : Fin k → Fin d → ℝ) {B : ℝ}
    (hB : ∀ y : W k, √(∑ a, (∑ i, sgn (y i)*v i a)^2) ≤ B)
    {M : Test (W k) D} (hM : IsPOVM M) :
    ∑ i, ev M (direction Γ (v i)) (fun y => sgn (y i)) ≤ B*Fintype.card D := by
  simp only [ev_sum]
  rw [sum_comm]
  calc
    _ = ∑ y, ∑ a, (∑ i, sgn (y i)*v i a)*(M y*Γ a).trace.re := by
      refine sum_congr rfl fun y _ => ?_
      simp only [direction,Finset.mul_sum,Matrix.mul_smul,trace_sum,trace_smul,Complex.re_sum,
        Complex.smul_re,smul_eq_mul,Finset.sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun a _ => sum_congr rfl fun i _ => by ring
    _ ≤ ∑ y, B*(M y).trace.re := by
      refine sum_le_sum fun y _ => (trace_mul_sum_le h (hM.posSemidef y) _).trans ?_
      exact mul_le_mul_of_nonneg_right (hB y)
        (Complex.le_def.mp (hM.posSemidef y).trace_nonneg).1
    _ = _ := by rw [← Finset.mul_sum,← Complex.re_sum,← trace_sum,hM.sum_eq_one,trace_one,
                    Complex.natCast_re]

/-- Signed sums of an equal-angle frame with nonpositive Gram entry. -/
lemma equal_angle {c : ℝ} (hc : c ≤ 0) (v : Fin k → Fin d → ℝ)
    (hv : ∀ i j, ∑ a, v i a*v j a = if i=j then 1 else c) (y : W k) :
    ∑ a, (∑ i, sgn (y i)*v i a)^2 ≤ k*(1-c)+if Odd k then c else 0 := by
  let S := ∑ i, sgn (y i)
  have he : ∑ a, (∑ i, sgn (y i)*v i a)^2 = k*(1-c)+c*S^2 := by
    have h1 : ∑ a, (∑ i, sgn (y i)*v i a)^2 =
        ∑ i, ∑ j, sgn (y i)*sgn (y j)*∑ a, v i a*v j a := by
      have e (a) : (∑ i, sgn (y i)*v i a)^2 =
          ∑ i, ∑ j, sgn (y i)*v i a*(sgn (y j)*v j a) := by rw [pow_two,Finset.sum_mul_sum]
      simp only [e,Finset.mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun a _ => by ring
    have h2 (i j : Fin k) : sgn (y i)*sgn (y j)*(if i=j then 1 else c) =
        c*(sgn (y i)*sgn (y j))+if i=j then 1-c else 0 := by
      split
      · rename_i h; subst h; rw [sgn_mul_self]; ring
      · ring
    rw [h1]
    simp only [hv,h2,sum_add_distrib,sum_ite_eq,mem_univ,↓reduceIte,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum,S,pow_two,Finset.sum_mul]
    ring
  rw [he]
  have ht : c*S^2 ≤ if Odd k then c else 0 := by
    split
    · rename_i ho
      have h1 : 1 ≤ S^2 := by
        have hz : ∃ z : ℤ, S = z ∧ Odd z := by
          obtain ⟨m,hm⟩ := ho
          let t : ℤ := ∑ i, if y i then 1 else 0
          refine ⟨k-2*t,?_,m-t,by rw [hm]; push_cast; ring⟩
          have e (i) : sgn (y i) = 1-2*(if y i then 1 else 0) := by
            cases y i <;> norm_num
          simp only [S,e,sum_sub_distrib,← Finset.mul_sum,sum_const,card_univ,Fintype.card_fin,
            nsmul_eq_mul,mul_one,t]
          push_cast
          rfl
        obtain ⟨z,hz,hz'⟩ := hz
        have h0 : z ≠ 0 := fun h => by subst h; exact absurd hz' (by decide)
        have h2 : 1 ≤ z^2 := by
          have := sq_nonneg z
          have : 0 < z^2 := by positivity
          omega
        rw [hz]
        exact_mod_cast h2
      nlinarith only [h1,hc]
    · exact mul_nonpos_of_nonpos_of_nonneg hc (sq_nonneg _)
  linarith only [ht]

end FrontierB.Marked
open FrontierB.Marked

/-- The finite block estimate of Theorem 3: for `k` unit directions with common
Gram entry `c ≤ 0`, every word measurement has average marked bias at most
`√(k(1-c)+c·1_{k odd})/k` on the block states `(1 ± Γ(vᵢ))/D`. -/
theorem clifford_block_upper {d k : ℕ} (hk : 0 < k) [Nonempty D] {Γ : Fin d → Op D}
    (h : IsClifford Γ) {c : ℝ} (hc : c ≤ 0) (v : Fin k → Fin d → ℝ)
    (hv : ∀ i j, ∑ a, v i a*v j a = if i=j then 1 else c) {M : Test (W k) D} (hM : IsPOVM M) :
    (∑ i, ((Fintype.card D:ℝ)⁻¹*ev M (direction Γ (v i)) (fun y => sgn (y i))))/k ≤
      √(k*(1-c)+if Odd k then c else 0)/k := by
  have hb := block_bound h v (fun y => Real.sqrt_le_sqrt (equal_angle hc v hv y)) hM
  have hD : (0:ℝ) < Fintype.card D := by exact_mod_cast Fintype.card_pos
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  rw [← Finset.mul_sum]
  refine div_le_div_of_nonneg_right ?_ hk'.le
  rw [inv_mul_le_iff₀ hD]
  linarith only [hb]

end C24
end
