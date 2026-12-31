import Frontier.ConeReadout

/-! Rational refutations at three and four bits, with the lower endpoint
for the number of encoded bits. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24
namespace Frontier.Cone

def cert3 : Cert 3 where
  a := 2473541/20250000
  b := 317417/30375000
  z := 23/150
  m := 47/300
  f := 7/600
  r := 84/53
  c := 1198927/15187500
  hn := by decide
  za := by norm_num
  hz := by norm_num
  hb := by norm_num
  bf := by norm_num
  fm := by norm_num
  mass := by norm_num
  ori := by norm_num
  coeff := by norm_num
  sing := by left; norm_num

def cert4 : Cert 4 where
  a := 27629/480000
  b := 23491/1920000
  z := 41/400
  m := 11/100
  f := 1/80
  r := 20/13
  c := 211709/5760000
  hn := by decide
  za := by norm_num
  hz := by norm_num
  hb := by norm_num
  bf := by norm_num
  fm := by norm_num
  mass := by norm_num
  ori := by norm_num
  coeff := by norm_num
  sing := by left; norm_num

def data3 : Shape 3 (49/53) cert3.r where
  o := 0
  axis := ![2,1,1]
  aux := ![0,1,-1]
  N := 6
  u := 53
  s := 45
  t := 28
  h := 7
  g := 2
  K := 16854
  L := 318
  ha := by norm_num [dotProduct,Fin.sum_univ_succ]
  he := by norm_num [dotProduct,Fin.sum_univ_succ]
  hae := by norm_num [dotProduct,Fin.sum_univ_succ]
  hu := by norm_num [cert3]
  hk := by norm_num
  hl := by norm_num
  h0 := by norm_num
  h1 := by norm_num
  hT := by norm_num
  hzero := by norm_num
  hhit := by norm_num
  hmiss := by norm_num

def data4 : Shape 4 (81/85) cert4.r where
  o := 0
  axis := ![1,1,1]
  aux := ![1,-1,0]
  N := 3
  u := 13
  s := 6
  t := 5
  h := 9
  g := 4
  K := 507
  L := 1020
  ha := by norm_num [dotProduct,Fin.sum_univ_succ]
  he := by norm_num [dotProduct,Fin.sum_univ_succ]
  hae := by norm_num [dotProduct,Fin.sum_univ_succ]
  hu := by norm_num [cert4]
  hk := by norm_num
  hl := by norm_num
  h0 := by norm_num
  h1 := by norm_num
  hT := by norm_num
  hzero := by norm_num
  hhit := by norm_num
  hmiss := by norm_num

lemma labels {n : ℕ} (a b : W n) (hab : a ≠ b)
    (h : ∀ i, key i ≠ a ∧ key i ≠ b) : Function.Injective (Shape.label a b) := by
  rintro (_|(_|i)) (_|(_|j)) he
  · rfl
  · exact (hab he.symm).elim
  · exact ((h j).2 he.symm).elim
  · exact (hab he).elim
  · rfl
  · exact ((h j).1 he.symm).elim
  · exact ((h i).2 he).elim
  · exact ((h i).1 he).elim
  · exact congrArg (some ∘ some) (key_inj he)

end Frontier.Cone
open Frontier.Cone

theorem pure_projective_3_3 :
    ∃ ρ : W 3 → Op (W 3), IsProjectivePureQRAC 3 3 (49/53) ρ ∧
      (∀ Q, IsPOVM Q → ∃ x i, (307/2000:ℝ) ≤ bitError Q ρ x i) ∧
      2*(1-49/53:ℝ) < 307/2000 ∧ 2*(49/53:ℝ)*(1-49/53) < 307/2000 := by
  have hv : cert3.value = 307/2000 := by norm_num [Cert.value,cert3]
  obtain ⟨ρ,hρ,hq⟩ := Shape.witness cert3 data3 (by norm_num)
    ![true,true,false] ![true,true,true] (labels _ _ (by decide) (by decide)) (by decide)
  rw [hv] at hq
  exact ⟨ρ,hρ,hq,by norm_num⟩

theorem pure_projective_4_4 :
    ∃ ρ : W 4 → Op (W 4), IsProjectivePureQRAC 4 4 (81/85) ρ ∧
      (∀ Q, IsPOVM Q → ∃ x i, (213/2000:ℝ) ≤ bitError Q ρ x i) ∧
      2*(1-81/85:ℝ) < 213/2000 ∧ 2*(81/85:ℝ)*(1-81/85) < 213/2000 := by
  have hv : cert4.value = 213/2000 := by norm_num [Cert.value,cert4]
  obtain ⟨ρ,hρ,hq⟩ := Shape.witness cert4 data4 (by norm_num)
    ![true,true,true,false] ![true,true,true,true] (labels _ _ (by decide) (by decide)) (by decide)
  rw [hv] at hq
  exact ⟨ρ,hρ,hq,by norm_num⟩

theorem not_purePointwiseConjectureAt_3_3 : ¬ PurePointwiseConjectureAt 3 3 (49/53) := by
  obtain ⟨_,h,hq,_,ht⟩ := pure_projective_3_3
  exact Frontier.refutePure h hq ht

theorem not_pointwiseConjectureAt_3_3 : ¬ PointwiseConjectureAt 3 3 (49/53) :=
  fun h => not_purePointwiseConjectureAt_3_3 h.pure

theorem not_purePointwiseConjectureAt_4_4 : ¬ PurePointwiseConjectureAt 4 4 (81/85) := by
  obtain ⟨_,h,hq,_,ht⟩ := pure_projective_4_4
  exact Frontier.refutePure h hq ht

theorem not_pointwiseConjectureAt_4_4 : ¬ PointwiseConjectureAt 4 4 (81/85) :=
  fun h => not_purePointwiseConjectureAt_4_4 h.pure

/-- For one bit the decoder already has the right output alphabet. -/
theorem one_bit_error (m : ℕ) (p : ℝ) (ρ : W 1 → Op (W m)) (h : IsQRAC 1 m p ρ) :
    ∃ Q, IsPOVM Q ∧ ∀ x i, bitError Q ρ x i ≤ 1-p := by
  obtain ⟨M,hM,hx⟩ := h.decodable 0
  let g (s : Bool) : W 1 := fun _ => s
  refine ⟨send M g,hM.send g,fun x i => ?_⟩
  have he := score_bias (R := ρ) (hM.send g) (h.density x).2 i
  rw [score,ev_send,bias] at he
  change sgn (x i) * ev M (ρ x) sgn = _ at he
  rw [binary_score hM (h.density x).2,Subsingleton.elim i (0 : Fin 1)] at he
  rw [Subsingleton.elim i (0 : Fin 1)]
  linarith only [he,hx x]

theorem pointwiseConjectureAt_le_two (n : ℕ) (hn : n ≤ 2)
    (m : ℕ) (p : ℝ) (hp : 1/2 ≤ p) (hp' : p ≤ 1) : PointwiseConjectureAt n m p := by
  interval_cases n
  · exact fun _ _ => ⟨fair 0 _,fair_povm,fun _ i => Fin.elim0 i⟩
  · intro ρ hρ
    obtain ⟨Q,hQ,hx⟩ := one_bit_error m p ρ hρ
    refine ⟨Q,hQ,fun x i => (hx x i).trans ?_⟩
    nlinarith only [mul_nonneg (show 0 ≤ 2*p-1 by linarith) (sub_nonneg.mpr hp')]
  · exact pointwiseConjectureAt_two m p hp hp'

theorem min_failing_n_eq_three :
    (∀ n ≤ 2, ∀ (m : ℕ) (p : ℝ), 1/2 ≤ p → p ≤ 1 → PointwiseConjectureAt n m p) ∧
    (∃ (m : ℕ) (p : ℝ), 1/2 ≤ p ∧ p ≤ 1 ∧ ¬ PurePointwiseConjectureAt 3 m p ∧
      ¬ PointwiseConjectureAt 3 m p) :=
  ⟨pointwiseConjectureAt_le_two,3,49/53,by norm_num,by norm_num,
   not_purePointwiseConjectureAt_3_3,not_pointwiseConjectureAt_3_3⟩

end C24
end
