import Frontier.Amplitude

/-! The two-state trace certificate in the repaired dimension argument.
At success greater than 9/10 the overlap is less than 3/5. An effect serving
both vectors must then have trace strictly greater than 3/2. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24.Frontier.PurePair
open Allocation
variable {D I : Type} [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]

lemma trace_rank {P : Op D} (h : P*P=P) : P.trace = (P.rank:ℂ) := by
  let b := Pi.basisFun ℂ D
  have hi : IsIdempotentElem (Matrix.toLin b b P) := by
    change Matrix.toLin b b P ∘ₗ Matrix.toLin b b P = _
    rw [← Matrix.toLin_mul,h]
  have ht := (LinearMap.IsIdempotentElem.isProj_range _ hi).trace
  rw [LinearMap.trace_eq_matrix_trace ℂ b,LinearMap.toMatrix_toLin,
    ← rank_eq_finrank_range_toLin] at ht
  exact ht

lemma zero_of_trace {A : Op D} (ha : A.PosSemidef) (ht : A.trace.re=0) : A = 0 := by
  have h : A.trace = 0 := Complex.ext ht (Complex.nonneg_iff.mp ha.trace_nonneg).2.symm
  obtain ⟨H,hh,he⟩ := square_root ha
  have hz : H = 0 := trace_conjTranspose_mul_self_eq_zero_iff.mp (by
    rw [hh.isHermitian.eq,he,h])
  rw [← he,hz,Matrix.zero_mul]

lemma complement {T : Bank D I} (ht : Tᴴ*T=1) : (1-T*Tᴴ).PosSemidef := by
  have hh := isHermitian_one.sub (posSemidef_self_mul_conjTranspose T).isHermitian
  apply psd_of_projection hh
  rw [sub_mul,Matrix.one_mul,mul_sub,Matrix.mul_one,
    ← Matrix.mul_assoc (T*Tᴴ),Matrix.mul_assoc T Tᴴ T,ht,Matrix.mul_one,sub_self,sub_zero]

lemma trace_compress {P : Op D} (hp : P.PosSemidef) {T : Bank D I} (ht : Tᴴ*T=1) :
    (Tᴴ*P*T).trace.re ≤ P.trace.re := by
  have hh := trace_mul_nonneg (complement ht) hp
  rw [sub_mul,Matrix.one_mul,trace_sub,Complex.sub_re,Matrix.mul_assoc,
    trace_mul_comm T] at hh
  exact sub_nonneg.mp hh

lemma plane_lower {G : Op Bit} (hh : G.IsHermitian) (hn : ∀ x, G x x = 1)
    (hg : ‖G 0 1‖ ≤ 3/5) : (G-(2/5:ℝ) • 1).PosSemidef := by
  let Z := G-1
  have hz : Z.IsHermitian := hh.sub isHermitian_one
  have he : Z*Z = (‖G 0 1‖^2 : ℝ) • (1:Op Bit) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Z,Matrix.mul_apply,Fin.sum_univ_two,hn,← hh.apply 1 0,
        mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.real_smul]
  have ha : (9/25:ℝ)-‖G 0 1‖^2 ≥ 0 := by
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hg 2]
  have hp := ((hermSquare (hz.add (hermScale isHermitian_one (3/5)))).add
    (PosSemidef.one.smul ha)).smul (show (0:ℝ) ≤ 5/6 by norm_num)
  convert hp using 1
  rw [add_mul,mul_add,mul_add,he,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.mul_one,Matrix.one_mul,Matrix.one_mul]
  unfold Z
  module

lemma pair_trace {V : Bank D Bit} (hn : ∀ x, (Vᴴ * V) x x = 1)
    (hg : ‖(Vᴴ * V) 0 1‖ ≤ 3/5)
    {P : Op D} (hp : P.PosSemidef) (hq : (1-P).PosSemidef) :
    (Vᴴ*P*V).trace.re ≤ 6/5 + 2/5 * P.trace.re := by
  let G := Vᴴ*V
  have hG : G.PosSemidef := posSemidef_conjTranspose_mul_self V
  have h0 := plane_lower hG.isHermitian hn hg
  have hd : G.PosDef := by
    simpa only [add_sub_cancel] using
      (PosDef.one.smul (by norm_num : (0:ℝ) < 2/5)).add_posSemidef h0
  obtain ⟨S,hs,he⟩ := square_root hG
  have hi : IsUnit S := isUnit_of_mul_isUnit_left (show IsUnit (S*S) by rw [he]; exact hd.isUnit)
  obtain ⟨T,ht,htv⟩ := normalized_frame hs.isHermitian he hi
  let A := Tᴴ*P*T
  have ha : (1-A).PosSemidef := by
    simpa only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,ht,A] using
      hq.conjTranspose_mul_mul_same T
  have ht' : G.trace = 2 := by simp [trace,G,hn,Bit]
  have hle := trace_mul_nonneg ha h0
  rw [sub_mul,Matrix.one_mul,mul_sub,Matrix.mul_smul,Matrix.mul_one,trace_sub,trace_sub,
    trace_sub,trace_smul,trace_smul,trace_one,ht',Complex.sub_re,Complex.sub_re,Complex.sub_re,
    Complex.smul_re,Complex.smul_re] at hle
  have hz : (Vᴴ*P*V).trace = (A * G).trace := by
    conv_lhs => rw [← htv,conjTranspose_mul,hs.isHermitian.eq,
      Matrix.mul_assoc S,← Matrix.mul_assoc,Matrix.mul_assoc S]
    rw [trace_mul_cycle,he,trace_mul_comm A]
  rw [hz]
  norm_num [Bit] at hle
  have hu : A.trace.re ≤ P.trace.re := trace_compress hp ht
  linarith only [hle,hu]

end C24.Frontier.PurePair
end

