import Frontier.PairLoss
import Frontier.PairPrior

/-! The direct bit-error estimate from the two subensembles of the PGM.
Each coordinate pays the full prior once and its own prior once. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24
namespace Frontier.Bridge
variable {n : ℕ} {D : Type} [Fintype D] [DecidableEq D] {p d : ℝ}
  {A : Fin n → Op D} {R : W n → Op D} {M : Test (W n × Fin n) D}
  {w : W n → Fin n → ℝ} {H : Op D}

lemma sharp (h : Reflections A R (2*p-1)) (i : Fin n) :
    ∃ X : Op D, X.IsHermitian ∧ X*X = X ∧ ∀ x, err X (x i) (R x) ≤ 1-p := by
  let X := (1/2 : ℝ) • (1 + A i)
  refine ⟨X,hermScale (isHermitian_one.add (h.herm i)) _,?_,fun x => ?_⟩
  · unfold X
    rw [Matrix.smul_mul,Matrix.mul_smul,add_mul,Matrix.one_mul,mul_add,Matrix.mul_one,h.square]
    module
  · have he : X - (1-X) = A i := by unfold X; module
    rw [err_eq _ _ (h.density x).2,he]
    linarith only [h.bound i x]

lemma selected (h : Reflections A R (2*p-1))
    (hw : ∀ x j, 0 ≤ w x j) (hh : H.PosSemidef) (hm : IsPOVM M)
    (hs : ∀ z, H * M z * H = w z.1 z.2 • R z.1) (hd : 1 ≤ d) (i : Fin n) :
    d * (∑ x, w x i * ((1-score x i (send M Prod.fst) (R x))/2)) ≤
      (d+1) * ((∑ x, ∑ j, w x j)*(1-p)) +
      (d+1)*(d-1) * ((∑ x, w x i)*(1-p)) := by
  obtain ⟨X,hx,hx2,he⟩ := sharp h i
  let f (j : Fin n) := j == i
  let P := part M i (fun _ => true) false
  have hq : (1-P).PosSemidef := (all_part hm i) ▸ part_pos hm i (fun _ => true) true
  have hb : (1-P-part M i f true).PosSemidef := by
    unfold P
    rw [← all_part hm]
    exact part_sub hm i f true
  have ht := split_bound hh (part_pos hm i (fun _ => true) false) hq
    (part_pos hm i f false) (part_pos hm i f true) (part_sub hm i f false) hb hx hx2
    (d-1) (sub_nonneg.mpr hd)
  unfold f at ht
  rw [sub_add_cancel,show d-1+2=d+1 by ring,loss_one hs,loss_one hs,loss_all hs hm] at ht
  simp only [fun x => err_send hm i x (h.density x).2] at ht
  apply ht.trans
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by linarith only [hd]))
    (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by linarith only [hd]) (sub_nonneg.mpr hd)))
  · rw [sum_mul]
    refine sum_le_sum fun x _ => ?_
    rw [sum_mul]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (he x) (hw x j)
  · rw [sum_mul]
    exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (he x) (hw x i)

lemma collect (hn : 2 ≤ n) (h : Reflections A R (2*p-1)) :
    ∃ Q, IsPOVM Q ∧ ∀ x i,
      1-2*((n:ℝ)+2*√((n:ℝ)-1))*(1-p) ≤ score x i Q (R x) := by
  have : NeZero n := ⟨by omega⟩
  let d := √((n:ℝ)-1)
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hd : 1 ≤ d := by
    rw [show d = √((n:ℝ)-1) from rfl,Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  have hd2 : d^2 = (n:ℝ)-1 := Real.sq_sqrt (by linarith)
  apply minimax_pairs
  intro w hw
  let U (z : W n × Fin n) := w z.1 z.2 • R z.1
  obtain ⟨H,hh,_,M,hm,hs⟩ := pretty_good (U := U)
    (fun z => (h.density z.1).1.smul (hw z.1 z.2))
  refine ⟨send M Prod.fst,hm.send _,?_⟩
  have htot := sum_le_sum (s := univ) fun i _ => selected h hw hh hm hs hd i
  rw [← Finset.mul_sum,sum_comm,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,← Finset.mul_sum,← sum_mul,sum_comm (f := fun i x => w x i)] at htot
  have he (a b : ℝ) : a * ((1-b)/2) = (a-a*b)/2 := by ring
  simp only [he,← sum_div,sum_sub_distrib] at htot
  have hi (c : ℝ) : (n:ℝ)*((d+1)*c) + (d+1)*(d-1)*c = d*((n:ℝ)+2*d)*c := by
    linear_combination -c * hd2
  rw [hi] at htot
  apply le_of_mul_le_mul_left _ (show 0 < d by linarith only [hd])
  change d * (_ * (1-2*((n:ℝ)+2*d)*(1-p))) ≤ _
  linarith only [htot]

end Frontier.Bridge

/-- Direct pointwise bound for arbitrary mixed ensembles and binary decoders. -/
theorem direct_bit_error_upper_bound (n m : ℕ) (hn : 2 ≤ n) (p : ℝ)
    (_hp : 1/2 ≤ p) (_hp' : p ≤ 1) (ρ : W n → Op (W m)) (hρ : IsQRAC n m p ρ) :
    ∃ Q, IsPOVM Q ∧ ∀ x i, bitError Q ρ x i ≤
      ((n:ℝ) + 2*Real.sqrt ((n:ℝ)-1)) * (1-p) := by
  obtain ⟨Q,hQ,h⟩ := Frontier.from_dilation hρ
    (b := 1-2*((n:ℝ)+2*√((n:ℝ)-1))*(1-p)) (fun h => Frontier.Bridge.collect hn h)
  refine ⟨Q,hQ,fun x i => ?_⟩
  have hi := h x i
  rw [bias] at hi
  linarith only [hi]

end C24
end

