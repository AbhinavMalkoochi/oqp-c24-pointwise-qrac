import Frontier.UniversalProbe

/-! Matching upper and lower bounds on the state-independent three-bit task. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24
open Frontier
namespace Frontier.Three

lemma signed_pair {b : ℝ} (hw : 0 < weight b) (M : Test (W 3) Space) (i : Fin 3) :
    score (word i false) i M (probe b i false) + score (word i true) i M (probe b i true) =
      b * ev (fun y => (M y).toBlocks₁₁) (pauli i) (fun y => sgn (y i)) := by
  have he (N : Test (W 3) Qubit) (f : W 3 → ℝ) :
      ev N (ball (vec b i false)) f - ev N (ball (vec b i true)) f =
        (b/weight b) * ev N (pauli i) f := by
    rw [← ev_smul,← ball_diff,ev,ev,ev,mul_sub,trace_sub,Complex.sub_re]
  simp only [score,probe,ev_mix,word,↓reduceIte,sgn_false,sgn_true]
  have hh := congrArg (fun r : ℝ => weight b * r)
    (he (fun y => (M y).toBlocks₁₁) (fun y => sgn (y i)))
  rw [← mul_assoc,mul_div_cancel₀ _ hw.ne'] at hh
  linarith only [hh]

lemma upper {b t : ℝ} (hb : 1/√3 < b) (hb' : b ≤ 2-√2)
    (h : UniversalAt obs b t) : t ≤ b / √3 := by
  obtain ⟨M,hm,h⟩ := h
  have hw := (params hb hb').1
  have he (i : Fin 3) (s : Bool) : t ≤ score (word i s) i M (probe b i s) :=
    h _ _ (probe_den hb hb' i s) (fun j => (probe_exact hw i s j).ge) i
  have ht (i : Fin 3) : t+t ≤ b * ev (fun y => (M y).toBlocks₁₁) (pauli i)
      (fun y => sgn (y i)) := (add_le_add (he i false) (he i true)).trans_eq (signed_pair hw M i)
  have hs := sum_le_sum (s := univ) fun i _ => ht i
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum] at hs
  have hb0 : 0 ≤ b := (by positivity : (0:ℝ) ≤ 1/√3).trans hb.le
  have hl := hs.trans (mul_le_mul_of_nonneg_left (cliff_bound pauli_clifford hm.left id) hb0)
  simp only [Fintype.card_fin,Nat.cast_ofNat] at hl
  have hh : b / √3 = b * √3 / 3 := by field_simp; rw [Real.sq_sqrt (by norm_num)]
  rw [hh]
  linarith only [hl]

/-- The rational member of the interval, with exact squared Bloch length. -/
lemma rational_probe (i : Fin 3) (s : Bool) :
    weight (29/50) = 21/25 ∧ vec (29/50) i s i = sgn s * (29/42) ∧
      (∑ j, vec (29/50) i s j ^ 2) = 1723/1764 ∧
      density (probe (29/50) i s) ∧ ∀ j,
        sgn (word i s j) * (obs j * probe (29/50) i s).trace.re = 29/50 := by
  have hb : 1/√3 < (29:ℝ)/50 := by
    rw [div_lt_iff₀ (by positivity),← div_lt_iff₀' (by norm_num)]
    norm_num [Real.lt_sqrt]
  have hb' : (29:ℝ)/50 ≤ 2-√2 := by rw [le_sub_comm]; norm_num [Real.sqrt_le_iff]
  refine ⟨by norm_num [weight],by norm_num [vec,weight],?_,probe_den hb hb' i s,
    probe_exact (params hb hb').1 i s⟩
  rw [vec_sq]
  norm_num [weight]

end Frontier.Three

/-- Optimal uniform bias on Pauli X,Y,Z plus the eight classical words.
The quantifier over compatible states is inside the choice of measurement. -/
theorem n3_universal_operator_failure (b : ℝ) (hb : 1/√3 < b) (hb' : b ≤ 2-√2) :
    IsGreatest {t : ℝ | UniversalAt Three.obs b t} (b/√3) ∧
      b/√3 < b^2 ∧ ¬ UniversalAt Three.obs b (b^2) := by
  have ht : b/√3 < b^2 := by
    rw [div_eq_mul_one_div,sq]
    exact mul_lt_mul_of_pos_left hb ((by positivity : (0:ℝ) < 1/√3).trans hb)
  refine ⟨⟨?_,fun _ h => Three.upper hb hb' h⟩,ht,
    fun h => ht.not_ge (Three.upper hb hb' h)⟩
  have hs (i) := Three.test_sharp i
  have hl := universal_lower (show 0 < 3 by decide)
    (A := Three.obs) (fun i => pay_herm (fun y => ((hs i).1.posSemidef y).isHermitian) _)
    (fun i => binary_involution (hs i)) b
  simpa only [Set.mem_ofPred_eq,Nat.cast_ofNat] using hl

end C24
end

