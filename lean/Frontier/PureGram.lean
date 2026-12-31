import Frontier.GramEffects
import Frontier.Allocation

/-! Extract the pure Gram matrix and both complementary Gram effects
from the literal challenge definitions. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24.Frontier.PurePair
open Allocation
variable {m : ℕ} {ε : ℝ} {ρ : W 2 → Op (W m)}
  {D : Type} [Fintype D] [DecidableEq D] {V : Bank D Vtx} {G : Op Vtx}

structure Input (V : Bank D Vtx) (ε : ℝ) : Prop where
  norm : ∀ x, (Vᴴ * V) x x = 1
  test : ∀ i : Bit, ∃ M : Test Bool D, IsPOVM M ∧
    ∀ x, 1-ε ≤ (M (word x i) * ket V x).trace.re

lemma inputs (hρ : IsPureQRAC 2 m (1-ε) ρ) :
    ∃ V : Bank (W m) Vtx, (∀ x, ρ (word x) = ket V x) ∧ Input V ε := by
  choose ψ _ he using fun x => hρ.pure (word x)
  let V : Bank (W m) Vtx := Matrix.of fun j x => ψ x j
  have h (x) : ρ (word x) = ket V x := he x
  refine ⟨V,h,fun x => ?_,fun i => ?_⟩
  · rw [← ket_norm,← h,(hρ.isQRAC.density _).2]
  · obtain ⟨M,hm,hs⟩ := hρ.decodable i
    exact ⟨M,hm,fun x => by rw [← h]; exact hs (word x)⟩

structure Data (G : Op Vtx) (ε : ℝ) where
  norm : ∀ x, G x x = 1
  K : Bit → Bool → Op Vtx
  pos : ∀ i b, (K i b).PosSemidef
  sum : ∀ i b, K i (!b) + K i b = G
  err : ∀ i x, (K i (!(word x i)) x x).re ≤ ε

lemma Input.gram (h : Input V ε) : Nonempty (Data (Vᴴ*V) ε) := by
  choose M hm hs using h.test
  let K (i : Bit) (b : Bool) := Vᴴ * M i b * V
  have he (i : Bit) (b : Bool) : K i (!b) + K i b = Vᴴ * V := by
    have hl := (hm i).sum_eq_one
    rw [Fintype.sum_bool] at hl
    have hn : M i (!b) + M i b = 1 := by cases b; exact hl; exact (add_comm _ _).trans hl
    rw [show K i (!b) + K i b = Vᴴ * (M i (!b)+M i b) * V by rw [Matrix.mul_add,Matrix.add_mul],
        hn,Matrix.mul_one]
  refine ⟨h.norm,K,fun i b => ((hm i).posSemidef b).conjTranspose_mul_mul_same V,he,
    fun i x => ?_⟩
  have ht := congrArg (fun A : Op Vtx => (A x x).re) (he i (word x i))
  simp only [Matrix.add_apply,Complex.add_re,h.norm,Complex.one_re] at ht
  have hh := hs i x
  rw [ket_expect] at hh
  change 1-ε ≤ (K i (word x i) x x).re at hh
  linarith only [hh,ht]

namespace Data
variable (h : Data G ε)

lemma comp (i : Bit) (b : Bool) : (G-h.K i b).PosSemidef := by
  rw [← eq_sub_iff_add_eq.mpr (h.sum i b)]
  exact h.pos _ _

lemma wrong (i : Bit) (x y : Vtx) (he : word y i ≠ word x i) :
    h.K i (!(word x i)) + h.K i (!(word y i)) = G := by
  have ht : (!(word y i)) = word x i := by
    cases hy : word y i <;> cases hx : word x i <;> simp_all
  rw [ht,h.sum]

lemma bound (i : Bit) (x y : Vtx) :
    ‖h.K i (!(word x i)) y x‖ ≤ √ε := by
  apply Real.le_sqrt_of_sq_le
  let b := !(word x i)
  have hl := (Complex.nonneg_iff.mp ((h.comp i b).diag_nonneg (i:=y))).1
  rw [Matrix.sub_apply,h.norm,Complex.sub_re,Complex.one_re] at hl
  exact (psd_cs (h.pos i b) x y).trans
    ((mul_le_of_le_one_right (Complex.nonneg_iff.mp (h.pos i b).diag_nonneg).1
      (by linarith only [hl])).trans (h.err i x))

lemma cover (i : Bit) (x y : Vtx) (he : word y i ≠ word x i) :
    ‖G y x‖ ≤ ‖h.K i (!(word x i)) y x‖ + ‖h.K i (!(word y i)) x y‖ := by
  conv_lhs => rw [← h.wrong i x y he,Matrix.add_apply]
  rw [conj_norm (h.pos i (!(word y i))).isHermitian x y]
  exact norm_add_le _ _

include h in
lemma overlap (x y : Vtx) (hne : x ≠ y) : ‖G y x‖ ≤ 2*√ε := by
  have hex : ∃ i, word y i ≠ word x i := by
    by_contra! hh
    exact hne (words.injective (funext fun i => (hh i).symm))
  obtain ⟨i,hi⟩ := hex
  rw [two_mul]
  exact (h.cover i x y hi).trans (add_le_add (h.bound i x y) (h.bound i y x))

lemma two_errors (i : Bit) (x : Vtx) :
    ‖h.K i (!(word x i)) (opp x) x‖^2 + ‖h.K i (!(word x i)) (adj i x) x‖^2 ≤
      (1+2*√ε)*ε := by
  have hb := bessel_pair (h.pos i (!(word x i))) (h.comp i (!(word x i))) x (opp x)
    (adj i x) (h.norm _) (h.norm _) (h.overlap _ _ (adj_opp i x))
  exact hb.trans (mul_le_mul_of_nonneg_left (h.err i x) (by positivity))

end Data
end C24.Frontier.PurePair
end

