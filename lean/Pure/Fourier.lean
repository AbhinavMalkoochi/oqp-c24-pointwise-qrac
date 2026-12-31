import Pure.Basic
import Pure.Cube
open Finset Matrix
open scoped ComplexOrder
noncomputable section
namespace C24
variable {t : ℕ}
def chi (a : Freq t) (z : W t) : ℝ := ∏ i ∈ a, sgn (z i)

lemma chi_sq (a : Freq t) (z : W t) : chi a z * chi a z = 1 := by
  simp [chi, ← prod_mul_distrib]

lemma chi_toggle (a : Freq t) (z : W t) (i : Fin t) :
    chi (toggle i a) z = sgn (z i) * chi a z := by
  unfold toggle chi
  split_ifs with h
  · conv_rhs => rhs; rw [← mul_prod_erase _ _ h]
    rw [← mul_assoc,sgn_mul_self,one_mul]
  · rw [prod_insert h]

lemma chi_update (a : Freq t) (z : W t) (i : Fin t) :
    chi a (Function.update z i (!z i)) = (if i ∈ a then -1 else 1) * chi a z := by
  have aux (b : Freq t) (hb : i ∉ b) : chi b (Function.update z i (!z i)) = chi b z :=
    prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hb)]
  by_cases h : i ∈ a
  · have e (x : W t) : chi a x = sgn (x i) * chi (a.erase i) x :=
      (mul_prod_erase a (fun j => sgn (x j)) h).symm
    rw [e,e z,aux _ (notMem_erase _ _),Function.update_self,sgn_not,ite_eq_left h]; ring
  · rw [aux a h,ite_eq_right h,one_mul]

lemma chi_sum (a b : Freq t) :
    ∑ z : W t, chi a z * chi b z = if a = b then 2^t else 0 := by
  split_ifs with h
  · subst b; simp [chi_sq,W]
  obtain ⟨i,hi⟩ : ∃ i, ¬(i ∈ a ↔ i ∈ b) := by
    by_contra! hn; exact h (Finset.ext hn)
  apply sum_eq_zero_of_flip_n i
  intro z
  rw [chi_update,chi_update]
  split_ifs <;> first | tauto | ring

abbrev Part (t : ℕ) := Finset (Freq t)
def wave (S : Part t) : Bank S (W t) := Matrix.of fun a z =>
  ((√(S.card : ℝ))⁻¹ * chi a z : ℝ)

lemma wave_unit {S : Part t} (hs : 0 < S.card) : UnitBank (wave S) := by
  intro z
  have h : (S.card : ℝ) ≠ 0 := by positivity
  have e (a : S) : (ket (wave S) z) a a = ((S.card : ℂ))⁻¹ := by
    simp only [ket_apply,wave,of_apply,Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,
      mul_mul_mul_comm (√(S.card : ℝ))⁻¹ (chi _ _) _ _,chi_sq,mul_one,← mul_inv,
      Real.mul_self_sqrt (Nat.cast_nonneg _),Complex.ofReal_inv, Complex.ofReal_natCast]
  simp only [trace,diag_apply,e,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mul_inv_cancel₀ (show (S.card : ℂ) ≠ 0 by exact_mod_cast h)]

lemma wave_cross (S T : Part t) (a : S) (b : T) :
    (wave S * (wave T)ᴴ) a b =
      (((√(S.card : ℝ))⁻¹ * (√(T.card : ℝ))⁻¹ *
        (if a.val = b.val then 2^t else 0) : ℝ) : ℂ) := by
  rw [← chi_sum, Finset.mul_sum, Complex.ofReal_sum, Matrix.mul_apply]
  apply sum_congr rfl
  intro z _
  simp only [conjTranspose_apply,wave,of_apply,Complex.star_def,Complex.conj_ofReal,
    ← Complex.ofReal_mul]
  congr 1
  ring

lemma wave_disj {S T : Part t} (h : Disjoint S T) : wave S * (wave T)ᴴ = 0 := by
  ext a b
  have ne : a.val ≠ b.val := fun hab => disjoint_left.mp h (hab ▸ a.property) b.property
  simp [wave_cross,ne]

lemma wave_avg (S : Part t) : avg (wave S) =
    ((2 : ℝ)^t / S.card) • (1 : Op S) := by
  ext a b
  rw [avg,wave_cross,← mul_inv,Real.mul_self_sqrt (Nat.cast_nonneg _)]
  by_cases h : a = b
  · subst b; simp [Complex.real_smul,div_eq_mul_inv,mul_comm]
  · simp [h,show a.val ≠ b.val from mt Subtype.ext h]

def fourier (S : Part t) : Test (W t) S :=
  fun z => ((S.card : ℝ) / 2^t) • ket (wave S) z

lemma fourier_povm {S : Part t} (hs : 0 < S.card) : IsPOVM (fourier S) where
  posSemidef z := (ket_psd _ _).smul (by positivity)
  sum_eq_one := by
    unfold fourier
    rw [← Finset.smul_sum,← avg_eq,wave_avg,smul_smul]
    rw [show (S.card : ℝ) / 2^t * (2^t / S.card) = 1 by field_simp,one_smul]

lemma fourier_pay {S : Part t} (hs : 0 < S.card) (i : Fin t) (a b : S) :
    pay (fourier S) (fun z => sgn (z i)) a b =
      if toggle i a.val = b.val then 1 else 0 := by
  have e (z : W t) : (sgn (z i) • fourier S z) a b =
      (((2:ℝ)^t)⁻¹ * (chi (toggle i a.val) z * chi b z) : ℝ) := by
    simp only [fourier,Matrix.smul_apply,ket_apply,wave,of_apply,Complex.star_def,
      Complex.conj_ofReal,Complex.real_smul,← Complex.ofReal_mul,chi_toggle]
    congr 1
    have h := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) S.card)
    field_simp
    rw [h]
  rw [pay,Matrix.sum_apply]
  simp_rw [e]
  rw [← Complex.ofReal_sum,← Finset.mul_sum,chi_sum]
  split <;> simp

lemma fourier_bias {S : Part t} (hs : 0 < S.card) (i : Fin t) (z : W t) :
    sgn (z i) * ev (fourier S) (ket (wave S) z) (fun y => sgn (y i)) =
      (good S i).card / (S.card : ℝ) := by
  have row (a : S) : sgn (z i) * ((pay (fourier S) (fun y => sgn (y i)) *
      ket (wave S) z) a a).re =
      if toggle i a.val ∈ S then (S.card : ℝ)⁻¹ else 0 := by
    rw [ Matrix.mul_apply]
    simp_rw [fourier_pay hs]
    split_ifs with ha
    · rw [sum_eq_single_of_mem (⟨toggle i a.val,ha⟩ : S) (mem_univ _) (by
        intro b _ hb
        rw [ite_eq_right (fun he => hb (Subtype.ext he.symm)),zero_mul])]
      simp only [ite_true,one_mul,ket_apply,wave,of_apply,Complex.star_def,Complex.conj_ofReal,
        ← Complex.ofReal_mul,Complex.ofReal_re,chi_toggle]
      calc
        _ = (sgn (z i) * sgn (z i)) * (chi a.val z * chi a.val z) *
            ((√(S.card : ℝ)) * √(S.card : ℝ))⁻¹ := by rw [mul_inv]; ring
        _ = _ := by rw [chi_sq,sgn_mul_self,Real.mul_self_sqrt (by positivity),one_mul,one_mul]
    · rw [sum_eq_zero (by
        intro b _
        rw [ite_eq_right (fun (he : toggle i a.val = b.val) => ha (he.symm ▸ b.property)),zero_mul])]
      simp
  rw [ev,trace,Complex.re_sum,Finset.mul_sum]
  simp only [diag_apply,row]
  rw [← Finset.sum_subtype S (fun a => Iff.rfl)
    (fun a => if toggle i a ∈ S then (S.card : ℝ)⁻¹ else 0),← sum_filter]
  simp [good,div_eq_mul_inv]
end C24
end
