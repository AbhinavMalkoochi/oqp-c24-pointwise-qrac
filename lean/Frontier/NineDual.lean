import Frontier.NineReadout

/-! Averaging over the sixteen suffixes and the exact squared dual on
the Clifford summand. The off-diagonal blocks vanish before testing
against the receiver's effects. -/
open Matrix Finset
open scoped ComplexOrder Kronecker
noncomputable section
namespace C24.Frontier.Nine
set_option synthInstance.maxSize 512

def embed : Op B →ₗ[ℝ] Op Space where
  toFun X := fromBlocks 0 0 0 (X ⊗ₖ (1:Op L))
  map_add' X Y := by rw [fromBlocks_add,add_kronecker,zero_add,zero_add,zero_add]
  map_smul' a X := by
    rw [RingHom.id_apply,fromBlocks_smul,smul_kronecker,smul_zero,smul_zero,smul_zero]

lemma embed_mul (X Y : Op B) : embed X * embed Y = embed (X*Y) := by
  simp only [embed,LinearMap.coe_mk,AddHom.coe_mk,fromBlocks_multiply,Matrix.mul_zero,
    Matrix.zero_mul,zero_add,add_zero,← mul_kronecker_mul,Matrix.one_mul]

lemma embed_psd {X : Op B} (h : X.PosSemidef) : (embed X).PosSemidef :=
  fromBlocks_posSemidef PosSemidef.zero (h.kronecker PosSemidef.one)

def sector := embed 1
lemma sector_trace : sector.trace.re = 16 := by
  change (fromBlocks (0:Op (A × L)) 0 0 ((1:Op B) ⊗ₖ (1:Op L))).trace.re = _
  rw [trace_fromBlocks,trace_zero,zero_add,one_kronecker_one,trace_one,Complex.natCast_re]
  norm_num [B,L]

variable (F : Family) (j : Fin 5) (s : Bool)

lemma average : avg (bank F j s) =
    (1/2:ℝ) • fromBlocks (avg (left j) ⊗ₖ avg low) 0 0 0 + embed (proj F.G j s) := by
  have hl : high * lowᴴ = 0 := by
    simpa only [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_zero] using
      congrArg Matrix.conjTranspose low_high
  rw [bank,avg,conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    Real.mul_self_sqrt (by norm_num),conjTranspose_fromRows_eq_fromCols_conjTranspose,
    fromRows_mul_fromCols,conjTranspose_kronecker,conjTranspose_kronecker]
  simp only [← mul_kronecker_mul,low_high,hl,kronecker_zero,F.span,high_high,
    kronecker_smul,fromBlocks_smul,smul_zero,smul_smul,show (1/2:ℝ)*2=1 by norm_num,one_smul]
  simp only [embed,LinearMap.coe_mk,AddHom.coe_mk,fromBlocks_add,add_zero,zero_add,avg]

lemma difference :
    avg (bank F j false) - avg (bank F j true) = embed (F.G j) := by
  rw [average,average,add_sub_add_left_eq_sub,← map_sub]
  congr 1
  rw [proj,proj,sgn_false,sgn_true]
  module

def rawDelta (y : W 5) := ∑ j, sgn (y j) •
  (avg (bank F j false)-avg (bank F j true))

def delta (y : W 5) := (1/160:ℝ) • rawDelta F y

lemma raw_eq (y : W 5) : rawDelta F y = embed (signSum F.G y) := by
  simp only [rawDelta,difference,signSum,map_sum,map_smul]

lemma raw_square (y : W 5) : rawDelta F y * rawDelta F y = (5:ℝ) • sector := by
  rw [raw_eq,embed_mul,signSum,F.hg.sq]
  simp [sector]

lemma dual_identity (y : W 5) : ((160:ℝ) • delta F y)^2 = (5:ℝ) • sector := by
  rw [delta,smul_smul,show (160:ℝ)*(1/160)=1 by norm_num,one_smul,pow_two,raw_square]

lemma raw_le (y : W 5) : (√(5:ℝ) • sector - rawDelta F y).PosSemidef := by
  have hv : ∑ i : Fin 5, ((-1/√5:ℝ)*sgn (y i))^2 ≤ 1 := by
    norm_num [mul_pow,div_pow]
  have h := (embed_psd (bloch_posSemidef F.hg hv)).smul
    (Real.sqrt_nonneg 5)
  have he : (√(5:ℝ)) • embed (bloch F.G (fun i => (-1/√5:ℝ)*sgn (y i))) =
      √(5:ℝ) • sector - rawDelta F y := by
    rw [raw_eq,bloch,sector,← map_smul,← map_smul,← map_sub]
    congr 1
    rw [smul_add,sub_eq_add_neg,signSum,Finset.smul_sum,← sum_neg_distrib]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [smul_smul,← mul_assoc,show (√(5:ℝ)) * (-1/√5) = -1 by field_simp,neg_one_mul,neg_smul]
  rwa [he] at h

lemma raw_sum (M : Test (W 9) Space) (hM : IsPOVM M) :
    ∑ j, ev M (avg (bank F j false)-avg (bank F j true))
      (fun y => sgn (y (Fin.castAdd 4 j))) ≤ 16 * √5 := by
  let π := fun y : W 9 => fun j : Fin 5 => y (Fin.castAdd 4 j)
  have h (y) : (M y * rawDelta F (π y)).trace.re ≤ √5*(M y * sector).trace.re := by
    have he := trace_mul_nonneg (hM.posSemidef y) (raw_le F (π y))
    rw [mul_sub,Matrix.mul_smul,trace_sub,trace_smul,Complex.sub_re,Complex.smul_re,
      smul_eq_mul] at he
    exact sub_nonneg.mp he
  have hs := sum_le_sum (s := univ) fun y _ => h y
  conv_rhs at hs => rw [← Finset.mul_sum,← Complex.re_sum,← trace_sum,← Finset.sum_mul,
    hM.sum_eq_one,Matrix.one_mul,sector_trace,mul_comm]
  simp only [rawDelta,Finset.mul_sum,Matrix.mul_smul,trace_sum,trace_smul,Complex.re_sum,
    Complex.smul_re,smul_eq_mul,π] at hs
  simp only [ev_sum]
  rw [sum_comm]
  exact hs

attribute [local irreducible] Finset.sum in
lemma hard (e : Edges 5) : Hard (word e) (code F) (3/4) (√5/10) := by
  refine ⟨sharp e F,fun M hM => ?_⟩
  by_contra! bad
  let f := fun (j : Fin 5) (y : W 9) => sgn (y (Fin.castAdd 4 j))
  have he (j : Fin 5) (s : Bool) :
      16*(√5/10) < sgn s * ev M (avg (bank F j s)) (f j) := by
    rw [ev_avg,Finset.mul_sum]
    have h (z : Seed) : √5/10 < sgn s * ev M (ket (bank F j s) z) (f j) := by
      specialize bad (j,s,z) (Fin.castAdd 4 j)
      rw [score,word,Fin.append_left,e.self] at bad
      exact bad
    have hl := sum_lt_sum_of_nonempty univ_nonempty fun z _ => h z
    simpa only [sum_const,card_univ,show Fintype.card Seed = 16 by norm_num [Seed,Z],
      nsmul_eq_mul,Nat.cast_ofNat] using hl
  have ht (j : Fin 5) : 32*(√5/10) <
      ev M (avg (bank F j false) - avg (bank F j true)) (f j) := by
    have h₀ := he j false
    have h₁ := he j true
    rw [sgn_false,one_mul] at h₀
    rw [sgn_true,neg_one_mul] at h₁
    rw [ev,mul_sub,trace_sub,Complex.sub_re]
    unfold ev at h₀ h₁
    linarith
  have hx := sum_lt_sum_of_nonempty univ_nonempty fun j _ => ht j
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hx
  unfold f at hx
  linarith only [hx,raw_sum F M hM]

end C24.Frontier.Nine
end
