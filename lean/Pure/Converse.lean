import Pure.Special
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24
variable {k t : ℕ} {D Y : Type} [Fintype D] [DecidableEq D] [Fintype Y]

lemma cliff_bound {G : Fin k → Op D} (hg : IsClifford G)
    {M : Test Y D} (hm : IsPOVM M) (π : Y → W k) :
    ∑ j, ev M (G j) (fun y => sgn (π y j)) ≤ √(k : ℝ) * Fintype.card D := by
  simp only [ev_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ y, √(k : ℝ) * (M y).trace.re := by
      apply sum_le_sum
      intro y _
      simpa only [sgn_sq,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,
        mul_one] using trace_mul_sum_le hg (hm.posSemidef y) (fun j => sgn (π y j))
    _ = _ := by rw [← Finset.mul_sum,← Complex.re_sum,← trace_sum,hm.sum_eq_one,trace_one,
                    Complex.natCast_re]

lemma ev_proj (G : Fin k → Op D) (j : Fin k) (M : Test Y D) (f : Y → ℝ) :
    ev M (proj G j false) f - ev M (proj G j true) f = ev M (G j) f := by
  have e : proj G j false - proj G j true = G j := by
    simp only [proj,sgn_false,sgn_true]; module
  simp only [ev,← Complex.sub_re,← trace_sub,← Matrix.mul_sub,e]

namespace Scheme
variable (P : Scheme k t D) (a : Mass)

abbrev sharedM (M : Test Y P.Space) := fun y => (M y).toBlocks₂₂.toBlocks₂₂

lemma pair_le {M : Test Y P.Space} (hm : IsPOVM M) (j : Fin k) (f : Y → ℝ)
    (hf : ∀ y, f y ≤ 1) (hl : ∀ y, -f y ≤ 1) :
    ev M (avg (P.special a j false)) f - ev M (avg (P.special a j true)) f ≤
      2 * (2:ℝ)^t * a.h +
        a.w * (2^t / (P.C.card : ℝ)) * ev (P.sharedM M) (P.G j) f := by
  let A := fun y => (M y).toBlocks₁₁
  have bound (s : Bool) (g : Y → ℝ) (hg : ∀ y, g y ≤ 1) :
      ev A (avg (P.first j s)) g ≤ (2:ℝ)^t := by
    rw [ev_avg]
    calc
      _ ≤ ∑ _z : W t, (1:ℝ) := by
        apply sum_le_sum
        intro z _
        simpa only [P.u1 j s z,Complex.one_re] using
          ev_bound hm.left (ket_psd (P.first j s) z) g hg
      _ = _ := by simp [W]
  have h1 := mul_le_mul_of_nonneg_left (bound false f hf) a.h0
  have h2 := mul_le_mul_of_nonneg_left (bound true (fun y => -f y) hl) a.h0
  have neg : ev A (avg (P.first j true)) (fun y => -f y) = -ev A (avg (P.first j true)) f := by
    simp only [ev_sum,neg_mul,sum_neg_distrib]
  rw [neg] at h2
  simp only [P.dephase,ev_blocks,ev_smul]
  rw [← ev_proj P.G j]
  unfold sharedM
  dsimp [A] at h1 h2
  linarith only [h1,h2]

lemma converse (hk : 0 < k) {M : Test Y P.Space} (hm : IsPOVM M) (π : Y → W k) :
    ∃ j s z, sgn s * ev M (ket (P.special a j s) z) (fun y => sgn (π y j)) ≤
      a.h + a.w / √(k:ℝ) := by
  by_contra! bad
  let f := fun j y => sgn (π y j)
  let cap := a.h + a.w / √(k:ℝ)
  let coef := a.w * ((2:ℝ)^t / P.C.card)
  have one (j : Fin k) (s : Bool) :
      (2:ℝ)^t * cap < sgn s * ev M (avg (P.special a j s)) (f j) := by
    rw [ev_avg,Finset.mul_sum]
    calc
      _ = ∑ _z : W t, cap := by simp [W]
      _ < _ := sum_lt_sum_of_nonempty univ_nonempty (fun z _ => bad j s z)
  have both (j : Fin k) :
      2 * (2:ℝ)^t * cap < 2 * (2:ℝ)^t * a.h + coef * ev (P.sharedM M) (P.G j) (f j) := by
    have h := P.pair_le a hm j (f j) (fun y => by unfold f; cases π y j <;> norm_num)
      (fun y => by unfold f; cases π y j <;> norm_num)
    have l := one j false
    have r := one j true
    rw [sgn_false,one_mul] at l
    rw [sgn_true,neg_one_mul] at r
    dsimp [coef]
    linarith only [l,r,h]
  have : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  have h := sum_lt_sum_of_nonempty univ_nonempty (fun j _ => both j)
  rw [sum_add_distrib,← Finset.mul_sum _ _ coef,sum_const,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,nsmul_eq_mul] at h
  have c0 : 0 ≤ coef := mul_nonneg a.w0 (by positivity)
  have r := mul_le_mul_of_nonneg_left (cliff_bound P.hg hm.right.right π) c0
  change coef * (∑ j, ev (P.sharedM M) (P.G j) (f j)) ≤ _ at r
  have hc := P.hc
  have eq : coef * (√(k:ℝ) * Fintype.card D) =
      (k:ℝ) * (2 * (2:ℝ)^t * cap) - k * (2 * (2:ℝ)^t * a.h) := by
    rw [P.dim]
    dsimp [coef,cap]
    push_cast
    field_simp
    ring_nf
    rw [Real.sq_sqrt (by positivity)]
  rw [eq] at r
  linarith only [h,r]
end Scheme
end C24
end
