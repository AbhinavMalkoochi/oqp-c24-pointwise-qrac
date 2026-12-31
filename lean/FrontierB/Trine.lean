import Frontier.Five
import FrontierB.Qubit

/-! The qubit trine with two classical flags: a pure projective `(3,2,4/5)` code
refuting the pointwise conjecture. In Pauli coordinates every state and every
test axis has the form `P eᵢ - q (1,1,1)`, so one Clifford bound is the dual. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24
namespace FrontierB.Trine
open Frontier

def spike (P q : ℝ) (i j : Fin 3) : ℝ := (if j=i then P else 0) - q

lemma spike_dot (P q P' q' : ℝ) (i j : Fin 3) :
    ∑ l, spike P q i l * spike P' q' j l =
      (if i=j then P*P' else 0) - P*q' - P'*q + 3*q*q' := by
  fin_cases i <;> fin_cases j <;> simp [spike,Fin.sum_univ_three] <;> ring

/-- The label with sign `s`, whose `i`-th bit alone disagrees with the others. -/
def word (u : Fin 3 × Bool) : W 3 := fun j => if j=u.1 then u.2 else !u.2

lemma word_inj : Function.Injective word := by decide

def axis (u : Fin 3 × Bool) (l : Fin 3) : ℝ :=
  sgn u.2 * spike (3*√2/√15) ((√2+1)/√15) u.1 l
def code (u : Fin 3 × Bool) : Op (Fin 2) := (1/2:ℝ) • bloch pauli (axis u)
def dir (i l : Fin 3) : ℝ := spike (3*√2/√15) ((√2-1)/√15) i l
def test (i : Fin 3) (s : Bool) : Op (Fin 2) := (1/2:ℝ) • bloch pauli (fun l => sgn s * dir i l)

lemma two : √(2:ℝ)*√2 = 2 := Real.mul_self_sqrt (by norm_num)
lemma fifteen : √(15:ℝ)*√15 = 15 := Real.mul_self_sqrt (by norm_num)

lemma axis_unit (u : Fin 3 × Bool) : ∑ l, axis u l^2 = 1 := by
  have h := spike_dot (3*√2/√15) ((√2+1)/√15) (3*√2/√15) ((√2+1)/√15) u.1 u.1
  simp only [axis,mul_pow,sgn_sq,one_mul]
  simp only [pow_two,h,↓reduceIte]
  field_simp
  nlinarith only [two,fifteen]

lemma dir_unit (i : Fin 3) : ∑ l, dir i l^2 = 1 := by
  have h := spike_dot (3*√2/√15) ((√2-1)/√15) (3*√2/√15) ((√2-1)/√15) i i
  simp only [dir,pow_two,h,↓reduceIte]
  field_simp
  nlinarith only [two,fifteen]

lemma dir_axis (i j : Fin 3) :
    ∑ l, dir j l * spike (3*√2/√15) ((√2+1)/√15) i l = if j=i then 3/5 else -(3/5) := by
  unfold dir
  rw [spike_dot]
  split
  · field_simp
    nlinarith only [two,fifteen]
  · field_simp
    nlinarith only [two,fifteen]

lemma test_projective (i : Fin 3) : IsProjectivePOVM (test i) := by
  have hs (s : Bool) : ∑ l, (sgn s * dir i l)^2 = 1 := by
    simp only [mul_pow,sgn_sq,one_mul,dir_unit]
  have hq (s : Bool) := bloch_pure pauli_clifford (hs s)
  refine ⟨⟨fun s => (density_of_pure (hq s)).1,?_⟩,fun s => ?_⟩
  · simp only [Fintype.sum_bool,test,bloch,sgn_true,sgn_false,neg_smul,one_mul,sum_neg_distrib,
      neg_mul]
    module
  · unfold test
    rw [smul_mul_smul_comm,bloch,add_mul,Matrix.one_mul,mul_add,Matrix.mul_one,
      pauli_clifford.sq,hs]
    module

lemma test_pay (i : Fin 3) : pay (test i) sgn = ∑ l, dir i l • pauli l := by
  simp only [pay,Fintype.sum_bool,test,bloch,sgn_true,sgn_false,neg_smul,one_mul,sum_neg_distrib,
    neg_mul]
  module

lemma pauli_code (l : Fin 3) (u : Fin 3 × Bool) : (pauli l * code u).trace.re = axis u l := by
  rw [code,Matrix.mul_smul,trace_smul,Complex.smul_re,pauli_clifford.bloch_moment,Fintype.card_fin,
    smul_eq_mul]
  push_cast
  ring

lemma sharp : Sharp word code (4/5) := by
  have hn (u) : state (code u) := bloch_pure pauli_clifford (axis_unit u)
  refine ⟨hn,fun i => ⟨test i,test_projective i,fun u => ?_⟩⟩
  have h := binary_score (test_projective i).1 (hn u).2 (word u i)
  have he : ev (test i) (code u) sgn = sgn u.2 * (if i=u.1 then 3/5 else -(3/5)) := by
    rw [ev,test_pay,← dir_axis,Finset.sum_mul,trace_sum,Complex.re_sum,Finset.mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [Matrix.smul_mul,trace_smul,Complex.smul_re,pauli_code,smul_eq_mul,axis]
    ring
  rw [he] at h
  have hw : sgn (word u i) * (sgn u.2 * (if i=u.1 then 3/5 else -(3/5))) = (3/5:ℝ) := by
    unfold word
    split <;> cases u.2 <;> norm_num
  rw [hw] at h
  linarith only [h]

/-- The best simultaneous bias of the trine. -/
def cap : ℝ := 3/(√5*(1+2*√2))

lemma score_pair (M : Test (W 3) (Fin 2)) (i j : Fin 3) :
    score (word (i,false)) j M (code (i,false)) + score (word (i,true)) j M (code (i,true)) =
      (if j=i then 1 else -1) *
        ∑ l, spike (3*√2/√15) ((√2+1)/√15) i l * ev M (pauli l) (fun y => sgn (y j)) := by
  have hd (f : W 3 → ℝ) : ev M (code (i,false)) f - ev M (code (i,true)) f =
      ∑ l, spike (3*√2/√15) ((√2+1)/√15) i l * ev M (pauli l) f := by
    have he : code (i,false) - code (i,true) =
        ∑ l, spike (3*√2/√15) ((√2+1)/√15) i l • pauli l := by
      simp only [code,bloch,axis,sgn_true,sgn_false,neg_smul,one_mul,sum_neg_distrib,neg_mul]
      module
    simp only [ev]
    rw [← Complex.sub_re,← trace_sub,← mul_sub,he]
    simp only [Finset.mul_sum,Matrix.mul_smul,trace_sum,Complex.re_sum,trace_smul,Complex.smul_re,
      smul_eq_mul]
  rw [← hd]
  unfold score word
  split <;> simp only [Bool.not_false,Bool.not_true,sgn_true,sgn_false] <;> ring

lemma bound (M : Test (W 3) (Fin 2)) (hM : IsPOVM M) :
    ∃ u i, score (word u) i M (code u) ≤ cap := by
  by_contra! bad
  let w (i j : Fin 3) : ℝ := if j=i then 2-√2 else √2+1
  have h2 : √(2:ℝ) < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hw (i j) : 0 < w i j := by unfold w; split <;> linarith [Real.sqrt_nonneg 2]
  have hl : ∑ j, ∑ i, w i j * (2*cap) < ∑ j, ∑ i, w i j *
      (score (word (i,false)) j M (code (i,false)) + score (word (i,true)) j M (code (i,true))) := by
    refine sum_lt_sum_of_nonempty univ_nonempty fun j _ =>
      sum_lt_sum_of_nonempty univ_nonempty fun i _ => mul_lt_mul_of_pos_left ?_ (hw i j)
    linarith only [bad (i,false) j,bad (i,true) j]
  have hr : ∑ j, ∑ i, w i j *
      (score (word (i,false)) j M (code (i,false)) + score (word (i,true)) j M (code (i,true))) =
      9*√2/√15 * ∑ j, ev M (pauli j) (fun y => sgn (y j)) := by
    simp only [score_pair,Fin.sum_univ_three,w,spike]
    simp only [Fin.isValue,Fin.reduceEq,↓reduceIte]
    field_simp
    ring_nf
  have hc := mul_le_mul_of_nonneg_left (cliff_bound pauli_clifford hM id)
    (show 0 ≤ 9*√2/√15 by positivity)
  rw [hr] at hl
  have he : 9*√2/√15*(√((3:ℕ):ℝ)*Fintype.card (Fin 2)) = ∑ j, ∑ i, w i j * (2*cap) := by
    have h15 : √(15:ℝ) = √3*√5 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
    simp only [Fin.sum_univ_three,w,cap,h15,Fintype.card_fin,Nat.cast_ofNat]
    simp only [Fin.isValue,Fin.reduceEq,↓reduceIte]
    field_simp
    nlinarith only [two]
  exact hl.not_ge (hc.trans_eq he)

lemma cap_lt : cap < 9/25 := by
  have h5 : (2236:ℝ)/1000 < √5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : (1414:ℝ)/1000 < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  unfold cap
  rw [div_lt_iff₀ (by positivity)]
  nlinarith only [h5,h2,mul_pos (sub_pos.mpr h5) (sub_pos.mpr h2)]

lemma hard : Hard word code (4/5) cap := ⟨sharp,bound⟩

end FrontierB.Trine
open FrontierB.Trine

/-- Six trine states on a qubit and two orthogonal flags. The best worst error
is at least `(1 - 3/(√5(1+2√2)))/2 ≈ 0.32477`, above `2p(1-p) = 8/25`. -/
theorem pure_projective_3_2_p45 :
    ∃ ρ : W 3 → Op (W 2), IsProjectivePureQRAC 3 2 (4/5) ρ ∧
      (∀ Q, IsPOVM Q → ∃ x i, (1-3/(√5*(1+2*√2)))/2 ≤ bitError Q ρ x i) ∧
      (8/25:ℝ) < (1-3/(√5*(1+2*√2)))/2 := by
  obtain ⟨ρ,hρ,hQ⟩ := Frontier.complete (m := 2) hard word_inj (by norm_num) (by decide)
  refine ⟨ρ,hρ,hQ,?_⟩
  have h : 3/(√5*(1+2*√2)) < (9:ℝ)/25 := cap_lt
  linarith only [h]

theorem not_purePointwiseConjectureAt_3_2_p45 : ¬ PurePointwiseConjectureAt 3 2 (4/5) := by
  obtain ⟨_,h,hQ,hb⟩ := pure_projective_3_2_p45
  exact Frontier.refutePure h hQ (lt_of_eq_of_lt (by norm_num) hb)

theorem not_pointwiseConjectureAt_3_2_p45 : ¬ PointwiseConjectureAt 3 2 (4/5) :=
  fun h => not_purePointwiseConjectureAt_3_2_p45 h.pure

end C24
