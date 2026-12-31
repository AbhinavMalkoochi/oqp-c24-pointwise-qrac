import Frontier.PureGram

/-! Split complex entries into conjugate contributions. Rescale every
length by the same factor before applying the scalar lemma. -/
open Matrix Finset
open scoped ComplexOrder Matrix.Norms.L2Operator
noncomputable section
namespace C24.Frontier.PurePair
open Allocation

def scale (ε : ℝ) := (1 + √ε)*√ε

lemma scale_pos {ε : ℝ} (he : 0 < ε) : 0 < scale ε := by unfold scale; positivity

lemma scale_bound {ε : ℝ} (he : 0 ≤ ε) : (1+2*√ε)*ε ≤ scale ε ^ 2 := by
  rw [scale,mul_pow,Real.sq_sqrt he]
  nlinarith only [mul_nonneg he (sq_nonneg (√ε))]

lemma op_bound {B : Op Vtx} {r : ℝ} (hr : 0 ≤ r) (hb : ∀ i j, ‖B i j‖ ≤ r) :
    ‖B‖ ≤ 4*r := by
  apply (l2_opNorm_le_sqrt_card_mul_norm B).trans
  have hc : √((Fintype.card Vtx:ℝ)*Fintype.card Vtx)=4 := by
    norm_num [Vtx,Real.sqrt_eq_iff_mul_self_eq]
  rw [hc]
  exact mul_le_mul_of_nonneg_left ((Matrix.norm_le_iff hr).mpr hb) (by norm_num)

variable {ε : ℝ} {G : Op Vtx}

lemma Data.split (h : Data G ε) (he : 0 < ε) :
    ∃ B : Op Vtx, B+Bᴴ=G-1 ∧ ‖B‖ ≤ 8*scale ε ∧
      ∀ i x, ‖B (opp x) x‖^2 + ‖B (adj i x) x‖^2 ≤ (5/4)*scale ε ^ 2 := by
  let t := scale ε
  have ht : 0 < t := scale_pos he
  let E := G-1
  have hg : G.IsHermitian := by
    have ha := (h.pos 0 true).isHermitian.add (h.pos 0 false).isHermitian
    rwa [show h.K 0 true + h.K 0 false = G from h.sum 0 false] at ha
  have hE : E.IsHermitian := hg.sub isHermitian_one
  have hdiag (x) : E x x = 0 := by simp [E,h.norm]
  have hoff (x y) (hne : x ≠ y) : E y x = G y x := by simp [E,hne.symm]
  let e : Table := fun x y => ‖E y x‖/t
  let d : Bit → Table := fun i x y => ‖h.K i (!(word x i)) y x‖/t
  have hl : Lengths e := by
    refine ⟨fun _ _ => div_nonneg (norm_nonneg _) ht.le,fun x y => ?_,fun x => ?_⟩
    · unfold e
      rw [conj_norm hE]
    · simp [e,hdiag]
  have hd : Separate e d := by
    refine ⟨fun _ _ _ => div_nonneg (norm_nonneg _) ht.le,fun i x y hxy => ?_,fun i x => ?_⟩
    · have hn : x ≠ y := fun k => hxy (by rw [k])
      rw [show e x y = ‖G y x‖/t by unfold e; rw [hoff x y hn]]
      unfold d
      rw [← add_div]
      exact div_le_div_of_nonneg_right (h.cover i x y hxy) ht.le
    · unfold d
      rw [div_pow,div_pow,← add_div,div_le_one (by positivity)]
      exact (h.two_errors i x).trans (scale_bound he.le)
  obtain ⟨a,ha⟩ := allocate hl hd
  let B : Op Vtx := Matrix.of fun y x => (a x y / e x y) • E y x
  have hn (x y : Vtx) : ‖B y x‖ = a x y * t := by
    have h₁ : ‖E y x‖ = e x y * t := (div_mul_cancel₀ _ ht.ne').symm
    by_cases hz : e x y = 0
    · have hh := le_antisymm ((ha.le x y).trans_eq hz) (ha.positive x y)
      simp [B,hh]
    · change ‖(a x y / e x y) • E y x‖ = _
      rw [norm_smul,Real.norm_of_nonneg (div_nonneg (ha.positive _ _) (hl.nonneg _ _)),
        h₁,← mul_assoc,div_mul_cancel₀ _ hz]
  refine ⟨B,?_,?_,fun i x => ?_⟩
  · change B+Bᴴ = E
    ext y x
    simp only [B,Matrix.add_apply,Matrix.of_apply,conjTranspose_apply,star_smul,
      star_trivial,hE.apply,hl.symm y x,← add_smul,← add_div,ha.sum]
    by_cases hz : e x y = 0
    · have h₁ : E y x = 0 := norm_eq_zero.mp (by
        rw [← div_mul_cancel₀ ‖E y x‖ ht.ne']
        exact mul_eq_zero_of_left hz _)
      simp [h₁]
    · rw [div_self hz,one_smul]
  · have hb : ∀ y x, ‖B y x‖ ≤ 2*t := by
      intro y x
      rw [hn]
      apply (mul_le_mul_of_nonneg_right (ha.le x y) ht.le).trans
      rw [show e x y = ‖E y x‖/t from rfl,div_mul_cancel₀ _ ht.ne']
      by_cases hxy : x=y
      · subst y
        rw [hdiag,norm_zero]
        positivity
      · rw [hoff x y hxy]
        apply (h.overlap x y hxy).trans
        unfold t scale
        nlinarith [sq_nonneg (√ε)]
    exact (op_bound (by positivity) hb).trans_eq (by unfold t; ring)
  · rw [hn,hn,mul_pow,mul_pow,← add_mul]
    exact mul_le_mul_of_nonneg_right (ha.budget i x) (sq_nonneg _)

end C24.Frontier.PurePair
end

