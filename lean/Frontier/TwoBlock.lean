import Frontier.Diamond

/-! Two-qubit direct sums. Diagonal words use both blocks. Opposite
words occupy the X axis of the second block. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24.Frontier.Two
variable {q k b c t : ℝ} {J K : States} {M : Test (W 2) Space}

def code (q : ℝ) (J K : States) (x : W 2) : Op Space :=
  if x 0 = x 1 then mix (1-q) (J (x 0)) (K (x 0))
  else mix 0 (proj pauli 2 false) (proj pauli 0 (x 0))

def swing (x : ℝ) (i : Fin 2) := if i=0 then x else -x

lemma swing_sq {x z : ℝ} (h : x^2 + z^2 = 1) (i : Fin 2) :
    swing x i ^ 2 + z^2 = 1 := by unfold swing; split <;> simpa using h

lemma separate (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hj : ∀ s, density (J s)) (hk : ∀ s, density (K s))
    {x z : ℝ} (hx : x^2 + z^2 = 1) (hc : b^2+c^2=1)
    (h : ∀ s i, sgn s * ((1-q) * ev (spin (swing x i) z) (J s) sgn +
      q * ev (spin (swing b i) c) (K s) sgn) = b) :
    Sep True id (code q J K) (fun _ _ => b) := by
  refine ⟨fun y => ?_,fun i => ?_⟩
  · rw [code]
    split
    · exact (hj _).mix (hk _) (sub_nonneg.mpr hq') (by linarith)
    · exact (proj_density _ _).mix (proj_density _ _) le_rfl zero_le_one
  · have hm := (spin_projective (swing_sq hx i)).joinM (spin_projective (swing_sq hc i))
    refine ⟨_,hm.1,fun _ => hm,fun y => ?_⟩
    rw [id_eq,code]
    split
    · next hy =>
      have he : y i = y 0 := by fin_cases i <;> simp [hy]
      rw [he,mix,ev_join,ev_smul,ev_smul,sub_sub_cancel,h]
    · next hy =>
      rw [mix,ev_join,ev_smul,ev_smul,zero_mul,zero_add,sub_zero,one_mul,spin_x]
      fin_cases i <;> cases h₀ : y 0 <;> cases h₁ : y 1 <;>
        simp_all only [Fin.zero_eta,Fin.isValue,Fin.mk_one,swing,one_ne_zero,↓reduceIte,
          sgn_false,sgn_true,Bool.false_eq_true,not_true_eq_false] <;> linarith

abbrev left (M : Test (W 2) Space) : Out := fun y => (M y).toBlocks₁₁
abbrev right (M : Test (W 2) Space) : Out := fun y => (M y).toBlocks₂₂

lemma aligned (h : ∀ x i, t < score x i M (code q J K x)) (hk : 0 ≤ k) (hk' : k ≤ 1) :
    2*t < (1-q)*diag (left M) J k + q*diag (right M) K k := by
  have hf (i) := h (fun _ => false) i
  have ht (i) := h (fun _ => true) i
  simp only [code,↓reduceIte,score,ev_mix,sub_sub_cancel,sgn_false,sgn_true,one_mul,
    neg_one_mul] at hf ht
  have hl := mul_lt_mul_of_pos_left (add_lt_add (hf 0) (ht 1))
    (show 0 < (1+k)/2 by positivity)
  have hr := mul_le_mul_of_nonneg_left (add_lt_add (hf 1) (ht 0)).le
    (show 0 ≤ (1-k)/2 by linarith)
  rw [diag_alt,diag_alt]
  unfold u left right
  linarith only [hl,hr]

lemma opposite (h : ∀ x i, t < score x i M (code q J K x)) :
    2*t < anti (right M) ∧
      2*t < u (right M) (proj pauli 0 true) 1 - u (right M) (proj pauli 0 true) 0 := by
  have h0 (i) := h ![false,true] i
  have h1 (i) := h ![true,false] i
  have ha := h0 0
  have hb := h0 1
  have hc := h1 0
  have hd := h1 1
  rw [anti_alt]
  unfold u right
  simp [code,score,ev_mix] at ha hb hc hd
  constructor <;> linarith only [ha,hb,hc,hd]

lemma first_bound (hq : 0 ≤ q) (hq' : q ≤ 1) (hm : IsPOVM M)
    (he : t*(1+q)=1) :
    ∃ x i, score x i M (code q (proj pauli 2) (proj pauli 2) x) ≤ t := by
  by_contra! h
  have hl := aligned h (le_refl 0) zero_le_one
  have hr := (opposite h).1
  have h1 := mul_le_mul_of_nonneg_left (z_dual hm.left) (sub_nonneg.mpr hq')
  have h2 := mul_le_mul_of_nonneg_left (diamond hm.right) hq
  unfold left right at hl hr
  linarith only [hl,h1,h2,mul_le_mul_of_nonneg_left hr.le hq,he]

lemma second_bound {s : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (hm : IsPOVM M)
    (hc : 0 ≤ c) (hs : 0 ≤ s) (hk : 0 ≤ k) (hk' : k ≤ 1) (he : k*(1+s)=c)
    (ht : t*(1+q*k)=(1-q)*c) :
    ∃ x i, score x i M (code q (tilt s c) (fun _ => proj pauli 0 true) x) ≤ t := by
  by_contra! h
  have hl := aligned h hk hk'
  have hr := (opposite h).2
  have h1 := mul_le_mul_of_nonneg_left (tilt_dual hm.left hc hs hk he) (sub_nonneg.mpr hq')
  rw [diag_alt (right M)] at hl
  unfold left at hl
  linarith only [hl,h1,mul_le_mul_of_nonneg_left hr.le (mul_nonneg hq hk),ht]

end C24.Frontier.Two
end

