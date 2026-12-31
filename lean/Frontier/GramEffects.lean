import Frontier.SquareBits

/-! Gram matrices and subeffects. A two-vector estimate proved by completing
a square handles arbitrary binary effects without any rank hypothesis. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24.Frontier.PurePair
open Allocation
variable {D I : Type} [Fintype D] [Fintype I] {K G : Op I}

omit [Fintype I] in
lemma conj_norm (h : G.IsHermitian) (x y : I) : ‖G x y‖ = ‖G y x‖ := by
  rw [← h.apply x y,norm_star]

omit [Fintype I] in
lemma psd_cs (hk : K.PosSemidef) (x y : I) :
    ‖K y x‖^2 ≤ (K x x).re * (K y y).re := by
  have hd := (Complex.nonneg_iff.mp (hk.submatrix ![x,y]).det_nonneg).1
  rw [det_fin_two] at hd
  change 0 ≤ (K x x * K y y - K x y * K y x).re at hd
  rw [← hk.isHermitian.apply x y,mul_comm (star _),Complex.star_def,Complex.mul_conj,
    Complex.sub_re,Complex.ofReal_re,Complex.normSq_eq_norm_sq,Complex.mul_re,
    ← (Complex.nonneg_iff.mp (hk.diag_nonneg (i := x))).2,zero_mul,sub_zero] at hd
  exact sub_nonneg.mp hd

omit [Fintype I] in
lemma ket_expect (V : Bank D I) (A : Op D) (x : I) :
    (A * ket V x).trace = (Vᴴ * A * V) x x := by
  rw [ket,mul_vecMulVec,trace_vecMulVec,Matrix.mul_assoc,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [conjTranspose_apply,mul_comm]
  rfl

omit [Fintype I] in
lemma ket_norm (V : Bank D I) (x : I) :
    (ket V x).trace = (Vᴴ * V) x x := by
  classical
  simpa only [Matrix.one_mul,Matrix.mul_one] using ket_expect V 1 x

omit [Fintype I] in
lemma bessel_form (hk : K.PosSemidef) (hg : (G-K).PosSemidef) (x y z : I)
    (hy : G y y = 1) (hz : G z z = 1) (t : ℝ) :
    0 ≤ t^2 * (K x x).re + (1-2*t) * (‖K y x‖^2+‖K z x‖^2) +
      (star (K y x) * G y z * K z x).re + (star (K z x) * G z y * K y x).re := by
  let f : Fin 3 → I := ![x,y,z]
  let v : Fin 3 → ℂ := ![(t:ℂ),-K y x,-K z x]
  let w : Fin 3 → ℂ := ![0,K y x,K z x]
  have h := add_nonneg ((hk.submatrix f).dotProduct_mulVec_nonneg v)
    ((hg.submatrix f).dotProduct_mulVec_nonneg w)
  have he : star v ⬝ᵥ K.submatrix f f *ᵥ v + star w ⬝ᵥ (G-K).submatrix f f *ᵥ w =
      (t:ℂ)^2 * K x x + (1-2*(t:ℂ))*(K y x*star (K y x)+K z x*star (K z x)) +
        star (K y x)*G y z*K z x + star (K z x)*G z y*K y x := by
    simp [dotProduct,mulVec,v,w,f,Fin.sum_univ_succ,hy,hz,← hk.isHermitian.apply x y,
      ← hk.isHermitian.apply x z]
    ring
  rw [he] at h
  have hr := (Complex.nonneg_iff.mp h).1
  rw [Complex.star_def,Complex.mul_conj,Complex.mul_conj,
    ← Complex.ofReal_pow,← Complex.ofReal_ofNat (n:=2),← Complex.ofReal_mul,
    ← Complex.ofReal_one,← Complex.ofReal_sub,← Complex.ofReal_add,← Complex.ofReal_mul,
    Complex.add_re,Complex.add_re,Complex.add_re,Complex.mul_re,
    Complex.ofReal_im,zero_mul,sub_zero,Complex.ofReal_re,Complex.ofReal_re,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq] at hr
  exact hr

omit [Fintype I] in
lemma bessel_pair (hk : K.PosSemidef) (hg : (G-K).PosSemidef) (x y z : I)
    (hy : G y y = 1) (hz : G z z = 1) {r : ℝ} (hr : ‖G y z‖ ≤ r) :
    ‖K y x‖^2 + ‖K z x‖^2 ≤ (1+r)*(K x x).re := by
  have hG : G.IsHermitian := by simpa only [sub_add_cancel] using hg.isHermitian.add hk.isHermitian
  have hr' := (conj_norm hG z y).trans_le hr
  have ht : 0 ≤ r := (norm_nonneg _).trans hr
  have ha : _ ≤ ‖K y x‖ * r * ‖K z x‖ := (Complex.re_le_norm (star (K y x)*G y z*K z x)).trans
    (by
      rw [norm_mul,norm_mul,norm_star]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr (norm_nonneg _)) (norm_nonneg _))
  have hb : _ ≤ ‖K z x‖ * r * ‖K y x‖ := (Complex.re_le_norm (star (K z x)*G z y*K y x)).trans
    (by
      rw [norm_mul,norm_mul,norm_star]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr' (norm_nonneg _)) (norm_nonneg _))
  apply le_of_mul_le_mul_left _ (show 0 < 1+r by positivity)
  linarith only [bessel_form hk hg x y z hy hz (1+r),ha,hb,
    mul_nonneg ht (sq_nonneg (‖K y x‖-‖K z x‖))]

end C24.Frontier.PurePair
end

