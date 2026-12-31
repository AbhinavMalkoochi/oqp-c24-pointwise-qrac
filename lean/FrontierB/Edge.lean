import FrontierB.Band

/-! Two sources of block codes: completing a code given on some words, and
matched edges, where one endpoint word is hidden from the bit it differs in. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24
namespace FrontierB.Band
open Frontier
variable {n : ℕ} {D I : Type} [Fintype D] [DecidableEq D] [Fintype I]

lemma score_glue (x : W n) (i : Fin n) (M : Test (W n) (D ⊕ W n)) (S : Op D) (h : W n → ℝ) :
    score x i M (glue S h) = score x i (fun y => (M y).toBlocks₁₁) S +
      sgn (x i)*∑ y, ∑ k, sgn (y i)*(h k*(((M y).toBlocks₂₂ k k).re)) := by
  rw [score,glue,ev_blocks,mul_add,ev_line,score]

/-- Every word outside the given list is sent on its own classical line. -/
lemma complete {x : I → W n} (hx : Function.Injective x) {S : I → Op D} {h : I → W n → ℝ}
    {b t : ℝ} (hb : b ≤ 1) (pos : ∀ u, (S u).PosSemidef) (nonneg : ∀ u k, 0 ≤ h u k)
    (mass : ∀ u, (S u).trace.re+∑ k, h u k = 1)
    (sep : ∀ i, ∃ N : Test Bool D, IsPOVM N ∧
      ∀ u, b ≤ sgn (x u i)*(ev N (S u) sgn+∑ k, h u k*sgn (k i)))
    (cap : ∃ w : I → Fin n → ℝ, (∀ u i, 0 ≤ w u i) ∧ ∑ u, ∑ i, w u i = 1 ∧
      ∀ M : Test (W n) (D ⊕ W n), IsPOVM M →
        ∑ u, ∑ i, w u i*score (x u) i M (glue (S u) (h u)) ≤ t) :
    ∃ S' h', Code (n := n) (D := D) S' h' b t := by
  classical
  let S' : W n → Op D := Function.extend x S 0
  let h' : W n → W n → ℝ := Function.extend x h fun y k => if k=y then 1 else 0
  have s1 (u) : S' (x u) = S u := hx.extend_apply _ _ _
  have h1 (u) : h' (x u) = h u := hx.extend_apply _ _ _
  have s2 (y) (hy : ¬ ∃ u, x u=y) : S' y = 0 := Function.extend_apply' _ _ _ hy
  have h2 (y) (hy : ¬ ∃ u, x u=y) : h' y = fun k => if k=y then 1 else 0 :=
    Function.extend_apply' _ _ _ hy
  refine ⟨S',h',fun y => ?_,fun y k => ?_,fun y => ?_,fun i => ?_,?_⟩
  · by_cases hy : ∃ u, x u=y
    · obtain ⟨u,rfl⟩ := hy; rw [s1]; exact pos u
    · rw [s2 y hy]; exact PosSemidef.zero
  · by_cases hy : ∃ u, x u=y
    · obtain ⟨u,rfl⟩ := hy; rw [h1]; exact nonneg u k
    · rw [h2 y hy]; dsimp only; split <;> norm_num
  · by_cases hy : ∃ u, x u=y
    · obtain ⟨u,rfl⟩ := hy; rw [s1,h1]; exact mass u
    · rw [s2 y hy,h2 y hy]; simp
  · obtain ⟨N,hN,hu⟩ := sep i
    refine ⟨N,hN,fun y => ?_⟩
    by_cases hy : ∃ u, x u=y
    · obtain ⟨u,rfl⟩ := hy; rw [s1,h1]; exact hu u
    · rw [s2 y hy,h2 y hy]
      simp only [ev,Matrix.mul_zero,trace_zero,Complex.zero_re,zero_add,ite_mul,one_mul,zero_mul,
        sum_ite_eq',mem_univ,ite_true,sgn_mul_self]
      exact hb
  · obtain ⟨w,w0,w1,hw⟩ := cap
    have e (F : I → Fin n → ℝ) (y) (hy : ¬ ∃ u, x u=y) : Function.extend x F 0 y = 0 :=
      Function.extend_apply' _ _ _ hy
    refine ⟨Function.extend x w 0,fun y i => ?_,?_,fun M hM => ?_⟩
    · by_cases hy : ∃ u, x u=y
      · obtain ⟨u,rfl⟩ := hy; rw [hx.extend_apply]; exact w0 u i
      · rw [e w y hy]; exact le_rfl
    · rw [← w1]
      refine (Fintype.sum_of_injective x hx _ _ (fun y hy => ?_) fun u => ?_).symm
      · rw [e w y hy]; simp
      · rw [hx.extend_apply]
    · refine le_of_eq_of_le ?_ (hw M hM)
      refine (Fintype.sum_of_injective x hx _ _ (fun y hy => ?_) fun u => ?_).symm
      · rw [e w y hy]; simp
      · rw [hx.extend_apply,s1,h1]

/-- Matched edges. `d u` is the bit where the edge partner `f u` differs from `u`;
the classical part keeps only bias `t` on that bit. -/
theorem edge [Nonempty I] {x : I → W n} (hx : Function.Injective x) {d : I → Fin n} {f : I → I}
    (hf : Function.Involutive f) (hd : ∀ u, d (f u) = d u)
    (hflip : ∀ u, x (f u) (d u) = !x u (d u)) (hother : ∀ u i, i ≠ d u → x (f u) i = x u i)
    {R : I → Op D} (hR : ∀ u, density (R u)) {q r L v t b : ℝ}
    (sep : ∀ i, ∃ N : Test Bool D, IsPOVM N ∧
      ∀ u, (if i=d u then q else r) ≤ sgn (x u i)*ev N (R u) sgn)
    (cap : ∀ M : Test (W n) D, IsPOVM M →
      ∑ u, score (x u) (d u) M (R u) ≤ Fintype.card I*L)
    (hv : 0 ≤ v) (hv' : v ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) (hb : b ≤ 1)
    (h1 : b ≤ v*q+(1-v)*t) (h2 : b ≤ v*r+(1-v)) :
    ∃ S h, Code (n := n) (D := D) S h b (v*L+(1-v)*t) := by
  let h (u : I) (k : W n) : ℝ :=
    (1-v)*((1+t)/2*(if k=x u then 1 else 0)+(1-t)/2*(if k=x (f u) then 1 else 0))
  have hs (u : I) (F : W n → ℝ) : ∑ k, h u k*F k =
      (1-v)*((1+t)/2*F (x u)+(1-t)/2*F (x (f u))) := by
    simp only [h,mul_assoc,add_mul,← Finset.mul_sum,sum_add_distrib,ite_mul,one_mul,zero_mul,
      sum_ite_eq',mem_univ,ite_true]
  have hc : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  refine complete hx (S := fun u => v • R u) (h := h) hb (fun u => (hR u).1.smul hv)
    (fun u k => mul_nonneg (by linarith) (add_nonneg (mul_nonneg (by linarith)
      (by split <;> norm_num)) (mul_nonneg (by linarith) (by split <;> norm_num))))
    (fun u => ?_) (fun i => ?_) ⟨fun u i => if i=d u then (Fintype.card I:ℝ)⁻¹ else 0,
      fun u i => by dsimp only; split <;> positivity,?_,fun M hM => ?_⟩
  · have e := hs u fun _ => 1
    simp only [mul_one] at e
    rw [e,trace_smul,(hR u).2,Complex.smul_re,Complex.one_re,smul_eq_mul]
    ring
  · obtain ⟨N,hN,hu⟩ := sep i
    refine ⟨N,hN,fun u => ?_⟩
    rw [hs u fun k => sgn (k i),ev_smul]
    have hq := mul_le_mul_of_nonneg_left (hu u) hv
    have hss := sgn_mul_self (x u i)
    by_cases hi : i=d u
    · subst hi
      rw [ite_eq_left rfl] at hq
      rw [hflip,sgn_not]
      linear_combination h1+hq-(1-v)*t*hss
    · rw [ite_eq_right hi] at hq
      rw [hother u i hi]
      linear_combination h2+hq-(1-v)*hss
  · simp [hc.ne']
  · let G (i : Fin n) (k : W n) : ℝ := ∑ y, sgn (y i)*((M y).toBlocks₂₂ k k).re
    have hB := hM.right
    have hG (u : I) : sgn (x u (d u))*G (d u) (x u) ≤ 1 := by
      have h0 := score_le_one hB ((basis_povm (W n)).posSemidef (x u)) (basis_state _).2 (x u) (d u)
      rw [score,ev_sum] at h0
      have e (y : W n) : ((M y).toBlocks₂₂*compBasis (W n) (x u)).trace.re =
          ((M y).toBlocks₂₂ (x u) (x u)).re := by rw [trace_mul_comm,basis_prob]
      simpa only [e] using h0
    have e1 (u : I) : score (x u) (d u) M (glue (v • R u) (h u)) =
        v*score (x u) (d u) (fun y => (M y).toBlocks₁₁) (R u) +
        (1-v)*((1+t)/2*(sgn (x u (d u))*G (d u) (x u)) -
          (1-t)/2*(sgn (x (f u) (d (f u)))*G (d (f u)) (x (f u)))) := by
      rw [score_glue]
      have e2 : ∑ y : W n, ∑ k, sgn (y (d u))*(h u k*((M y).toBlocks₂₂ k k).re) =
          ∑ k, h u k*G (d u) k := by
        rw [sum_comm]
        simp only [G,Finset.mul_sum]
        exact sum_congr rfl fun k _ => sum_congr rfl fun y _ => by ring
      rw [e2,hs u (G (d u)),hd,hflip,sgn_not,score,score,ev_smul]
      ring
    simp only [ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true,← Finset.mul_sum,e1,
      sum_add_distrib,sum_sub_distrib]
    rw [show ∑ u, sgn (x (f u) (d (f u)))*G (d (f u)) (x (f u)) =
      ∑ u, sgn (x u (d u))*G (d u) (x u) from
        Equiv.sum_comp hf.toPerm fun u => sgn (x u (d u))*G (d u) (x u)]
    have hg := sum_le_sum (s := univ) fun u _ => hG u
    simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at hg
    have hl := mul_le_mul_of_nonneg_left (cap _ hM.left) hv
    have hr := mul_le_mul_of_nonneg_left hg (mul_nonneg (sub_nonneg.mpr hv') ht)
    rw [inv_mul_le_iff₀ hc]
    linarith only [hl,hr]

end FrontierB.Band
end C24
end
