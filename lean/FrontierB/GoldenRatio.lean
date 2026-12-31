import FrontierB.Marked

/-! The two scaling curves differ by a factor below `1.618` on the whole
half-line. Below one this is a tangent bound for a cubic; above one the block
curve satisfies `B²(1+2λ) ≤ 49/48` and the rest is a cubic inequality. No
numerical grid is involved. -/
open Matrix Finset
noncomputable section
namespace C24

/-- The noise at which the lower curve equals `1/(1+u)`. -/
def curveNoise (u : ℝ) : ℝ := u^2/4+u/(2*(1+u))

/-- The bias of an equal-angle Clifford block with `k` marks and Gram entry `c`. -/
def blockBias (k : ℕ) (c : ℝ) : ℝ := √(k*(1-c)+if Odd k then c else 0)/k

/-- The finite block estimate `clifford_block_upper` in terms of `blockBias`. -/
theorem clifford_block_bias {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] {d k : ℕ}
    (hk : 0 < k) {Γ : Fin d → Op D} (h : IsClifford Γ) {c : ℝ} (hc : c ≤ 0)
    (v : Fin k → Fin d → ℝ) (hv : ∀ i j, ∑ a, v i a*v j a = if i=j then 1 else c)
    {M : Test (W k) D} (hM : IsPOVM M) :
    (∑ i, ((Fintype.card D:ℝ)⁻¹*
      ev M (FrontierB.Marked.direction Γ (v i)) (fun y => sgn (y i))))/k ≤ blockBias k c :=
  clifford_block_upper hk h hc v hv hM

/-- The number of marks and the Gram entry used at noise `λ`. -/
def blockSize (lam : ℝ) : ℕ := ⌊2*lam⌋₊+2
def blockAngle (lam : ℝ) : ℝ := 2*lam/((blockSize lam:ℝ)-1)-1

/-- The upper scaling curve of the marked constructions. -/
def markedCurve (lam : ℝ) : ℝ :=
  if lam ≤ 1 then 1-(1-1/√3)*lam else blockBias (blockSize lam) (blockAngle lam)

namespace FrontierB.Golden

lemma size_range {lam : ℝ} (h : 1 ≤ lam) :
    4 ≤ blockSize lam ∧ (blockSize lam:ℝ)-2 ≤ 2*lam ∧ 2*lam < blockSize lam-1 := by
  have h1 := Nat.floor_le (show 0 ≤ 2*lam by linarith)
  have h2 := Nat.lt_floor_add_one (2*lam)
  have h3 : 2 ≤ ⌊2*lam⌋₊ := Nat.le_floor (by push_cast; linarith)
  refine ⟨by unfold blockSize; omega,?_,?_⟩ <;> unfold blockSize <;> push_cast <;> linarith

lemma angle_range {lam : ℝ} (h : 1 ≤ lam) :
    blockAngle lam ≤ 0 ∧ 0 ≤ 1+((blockSize lam:ℝ)-1)*blockAngle lam ∧
      1+2*lam = blockSize lam+((blockSize lam:ℝ)-1)*blockAngle lam := by
  obtain ⟨h4,h1,h2⟩ := size_range h
  have hk : (4:ℝ) ≤ blockSize lam := by exact_mod_cast h4
  have hd : 0 < (blockSize lam:ℝ)-1 := by linarith
  have he : ((blockSize lam:ℝ)-1)*blockAngle lam = 2*lam-(blockSize lam-1) := by
    unfold blockAngle
    field_simp
  refine ⟨?_,by linarith only [he,h1],by linarith only [he]⟩
  by_contra! hc
  have := mul_pos hd hc
  linarith only [this,he,h2]

lemma radicand {k : ℕ} {c : ℝ} (hk : 1 ≤ k) (h0 : c ≤ 0) :
    0 ≤ (k:ℝ)*(1-c)+if Odd k then c else 0 := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  split <;> nlinarith only [hk',h0,mul_nonneg (sub_nonneg.mpr hk') (neg_nonneg.mpr h0)]

end FrontierB.Golden
open FrontierB.Golden

/-- Above noise one, `B_k(c)²(1+2λ) ≤ 49/48`. -/
theorem blockBias_sq_le {lam : ℝ} (h : 1 ≤ lam) :
    (blockBias (blockSize lam) (blockAngle lam))^2*(1+2*lam) ≤ 49/48 := by
  obtain ⟨h4,_,_⟩ := size_range h
  obtain ⟨h0,h1,h2⟩ := angle_range h
  have hr := radicand (k := blockSize lam) (by omega) h0
  rw [blockBias,div_pow,Real.sq_sqrt hr,h2]
  rw [h2] at *
  generalize blockAngle lam = c at *
  have hk : (4:ℝ) ≤ blockSize lam := by exact_mod_cast h4
  have hs : (if Odd (blockSize lam) then c else 0) ≤ 0 := by split <;> [exact h0; exact le_rfl]
  generalize (if Odd (blockSize lam) then c else 0) = e at *
  generalize (blockSize lam:ℝ) = k at *
  have hp : 0 ≤ k+(k-1)*c := by linarith only [h1,hk]
  have hc : (-c)*(1+(k-1)*c)*(4*(k-1)) ≤ 1 := by nlinarith only [sq_nonneg (1+2*(k-1)*c)]
  have h5 : (-c)*(1+(k-1)*c) ≤ 1/12 := by
    have h6 : 0 ≤ (-c)*(1+(k-1)*c) := mul_nonneg (neg_nonneg.mpr h0) h1
    nlinarith only [hc,h6,hk]
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have h7 := mul_nonpos_of_nonpos_of_nonneg hs hp
  have h8 := mul_le_mul_of_nonneg_left h5 (by linarith only [hk] : 0 ≤ k)
  nlinarith only [h7,h8,hk]

/-- At integer noise the block bias is `1/√(1+2λ)`. -/
theorem blockBias_integer (l : ℕ) (_h : 1 ≤ l) :
    blockBias (blockSize l) (blockAngle l) = 1/√(1+2*l) := by
  have hs : blockSize l = 2*l+2 := by
    unfold blockSize
    rw [show (2*(l:ℝ)) = ((2*l:ℕ):ℝ) by push_cast; rfl,Nat.floor_natCast]
  have ho : ¬ Odd (2*l+2) := by rw [Nat.not_odd_iff_even]; exact ⟨l+1,by ring⟩
  have hl : (0:ℝ) ≤ l := Nat.cast_nonneg l
  unfold blockBias blockAngle
  rw [hs,ite_eq_right ho]
  have h1 : (0:ℝ) < 1+2*l := by positivity
  have h2 : (0:ℝ) ≤ 2*l+2 := by positivity
  have hc : ((2*l+2:ℕ):ℝ) = 2*l+2 := by push_cast; rfl
  have e : (2*(l:ℝ)+2)*(1-(2*l/((2*l+2)-1)-1))+0 = (2*l+2)^2*(1/(1+2*l)) := by
    rw [show (2*(l:ℝ)+2)-1 = 1+2*l by ring]
    field_simp
    ring
  rw [hc,e,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq h2,Real.sqrt_div zero_le_one,Real.sqrt_one]
  field_simp

/-- The cubic bound below noise one, valid for every `u ≥ 0`. -/
theorem golden_ratio_small {u : ℝ} (hu : 0 ≤ u) :
    (1-(1-1/√3)*curveNoise u)*(1+u) < 1618/1000 := by
  have h3 : 1/√(3:ℝ) < 578/1000 := by
    rw [div_lt_iff₀ (by positivity)]
    have : (1732/1000:ℝ) < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith only [this]
  have he : curveNoise u*(1+u) = (u^3+u^2)/4+u/2 := by
    unfold curveNoise; field_simp; ring
  have hp : 0 ≤ (u^3+u^2)/4+u/2 := by positivity
  have hm := mul_nonneg hp (by linarith only [h3] : 0 ≤ 1-1/√3-422/1000)
  have hq : 1+u-422/1000*((u^3+u^2)/4+u/2) < 1618/1000 := by
    nlinarith only [mul_nonneg hu (sq_nonneg (u-32/25)),sq_nonneg (u-32/25)]
  have e : (1-(1-1/√3)*curveNoise u)*(1+u) = 1+u-(1-1/√3)*((u^3+u^2)/4+u/2) := by
    rw [← he]; ring
  rw [e]
  linarith only [hm,hq]

/-- The block bound above noise one. -/
theorem golden_ratio_large {u : ℝ} (hu : 0 ≤ u) (h : 1 ≤ curveNoise u) :
    blockBias (blockSize (curveNoise u)) (blockAngle (curveNoise u))*(1+u) < 1618/1000 := by
  have hb := blockBias_sq_le h
  have h0 : 0 ≤ blockBias (blockSize (curveNoise u)) (blockAngle (curveNoise u)) := by
    unfold blockBias; positivity
  generalize blockBias (blockSize (curveNoise u)) (blockAngle (curveNoise u)) = B at *
  have he : (1+2*curveNoise u)*(2*(1+u)) = u^3+u^2+4*u+2 := by
    unfold curveNoise; field_simp; ring
  have hq : 49/48*(2*(1+u)^3) < (1618/1000)^2*(u^3+u^2+4*u+2) := by
    nlinarith only [mul_nonneg hu (sq_nonneg (u-33/10)),sq_nonneg (u-33/10),hu]
  have hp : 0 < u^3+u^2+4*u+2 := by positivity
  have h1 : B^2*(u^3+u^2+4*u+2) ≤ 49/48*(2*(1+u)) := by
    rw [← he,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hb (by positivity)
  have h2 : (B*(1+u))^2*(u^3+u^2+4*u+2) < (1618/1000)^2*(u^3+u^2+4*u+2) := by
    have h3 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (1+u))
    have e1 : (B*(1+u))^2*(u^3+u^2+4*u+2) = B^2*(u^3+u^2+4*u+2)*(1+u)^2 := by ring
    have e2 : 49/48*(2*(1+u))*(1+u)^2 = 49/48*(2*(1+u)^3) := by ring
    rw [e1]
    exact (h3.trans_eq e2).trans_lt hq
  exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) (lt_of_mul_lt_mul_right h2 hp.le)

/-- The upper marked curve is below `1.618` times the lower curve `1/(1+u)` at
the same noise, on the entire half-line. -/
theorem marked_curve_sub_golden {u : ℝ} (hu : 0 ≤ u) :
    markedCurve (curveNoise u) < 1618/1000*(1/(1+u)) := by
  have hp : 0 < 1+u := by linarith
  rw [mul_one_div,lt_div_iff₀ hp]
  unfold markedCurve
  split
  · exact golden_ratio_small hu
  · rename_i h
    exact golden_ratio_large hu (not_le.mp h).le

/-- Every nonnegative noise is attained by exactly one `u ≥ 0`. -/
theorem curveNoise_bijOn : Set.BijOn curveNoise (Set.Ici 0) (Set.Ici 0) := by
  have hm : StrictMonoOn curveNoise (Set.Ici 0) := by
    intro a (ha : 0 ≤ a) b (hb : 0 ≤ b) hab
    have h1 : a/(2*(1+a)) < b/(2*(1+b)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hab]
    have h2 : a^2 < b^2 := pow_lt_pow_left₀ hab ha (by norm_num)
    unfold curveNoise
    linarith only [h1,h2]
  refine ⟨fun a (ha : 0 ≤ a) => ?_,hm.injOn,fun y (hy : 0 ≤ y) => ?_⟩
  · change 0 ≤ curveNoise a
    unfold curveNoise; positivity
  · have hc : ContinuousOn (fun u : ℝ => u^2/4+u/(2*(1+u))) (Set.Icc 0 (4*y+4)) := by
      intro x hx
      have h0 : 2*(1+x) ≠ 0 := by have := hx.1; positivity
      have h : ContinuousAt (fun u : ℝ => u^2/4+u/(2*(1+u))) x := by
        fun_prop (disch := assumption)
      exact h.continuousWithinAt
    have hs := intermediate_value_Icc (by linarith : (0:ℝ) ≤ 4*y+4) hc
    have h0 : curveNoise 0 = 0 := by norm_num [curveNoise]
    have h1 : y ≤ curveNoise (4*y+4) := by
      have : 0 ≤ (4*y+4)/(2*(1+(4*y+4))) := by positivity
      unfold curveNoise
      nlinarith only [this,hy]
    obtain ⟨x,hx,he⟩ := hs ⟨h0.le.trans hy,h1⟩
    exact ⟨x,hx.1,he⟩

end C24
end
