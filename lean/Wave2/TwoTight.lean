import Wave2.TwoMain
import Wave2.Clifford

/-! Exact attainment on a qubit and on a six-dimensional direct sum. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24.Two

variable {D E : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  {b t h : ℝ} {m : ℕ}

/-- Converse by averaging over the four inputs and the two queries. -/
structure Extremal (R : W 2 → Op D) (b t : ℝ) : Prop where
  density : ∀ x, (R x).PosSemidef ∧ (R x).trace = 1
  sep : ∀ i, ∃ P : Test Bool D, IsPOVM P ∧ ∀ x,
    b ≤ sgn (x i) * ev P (R x) sgn
  cap : ∀ M : Test (W 2) D, IsPOVM M →
    ∑ i, ∑ x, score x i M (R x) ≤ 8*t

lemma Extremal.fit {R : W 2 → Op D} (hr : Extremal R b t) (hc : Fintype.card D ≤ 2^m)
    {p : ℝ} (hp : b = 2*p-1) :
    ∃ ρ : W 2 → Op (W m), IsQRAC 2 m p ρ ∧
      ∀ Q, IsPOVM Q → ∃ x i, bias Q ρ x i ≤ t := by
  let E := Fin (2^m - Fintype.card D)
  let e : D ⊕ E ≃ W m := Fintype.equivOfCardEq (by simp [E,W,Nat.add_sub_of_le hc])
  let A := inc (Sum.inl : D → D ⊕ E)
  let U := inc e
  have ha : Aᴴ * A = 1 := inc_iso Sum.inl_injective
  have hu : Uᴴ * U = 1 := inc_iso e.injective
  have hv : U * Uᴴ = 1 := by
    have he : Uᴴ = inc e.symm := by ext i j; simp [U,inc,e.eq_symm_apply,eq_comm]
    simpa only [conjTranspose_conjTranspose] using
      (show Uᴴᴴ * Uᴴ = 1 by rw [he,inc_iso e.symm.injective])
  let ρ := fun x => liftR U (liftR A (R x))
  have ht (x) : (ρ x).trace = 1 := by
    unfold ρ liftR
    rw [trace_mul_cycle,hu,Matrix.one_mul,trace_mul_cycle,ha,Matrix.one_mul,(hr.density x).2]
  refine ⟨ρ,⟨fun x => ⟨((hr.density x).1.mul_mul_conjTranspose_same A).mul_mul_conjTranspose_same U,
    ht x⟩, fun i => ?_⟩,fun Q hQ => ?_⟩
  · obtain ⟨P,hP,hs⟩ := hr.sep i
    let N : Test Bool E := fun y => if false = y then 1 else 0
    have hN : IsProjectivePOVM N := const_projective false
    let L := joinM P N
    have hL : IsPOVM L := hP.joinM hN.1
    let M := pull Uᴴ L
    have hM : IsPOVM M := hL.pull (by rw [conjTranspose_conjTranspose,hv])
    have he : pull U M = L := by
      funext y
      simp only [M,pull,conjTranspose_conjTranspose,← Matrix.mul_assoc,hu,Matrix.one_mul]
      rw [Matrix.mul_assoc,hu,Matrix.mul_one]
    refine ⟨M,hM, fun x => ?_⟩
    have h := binary_score hM (ht x) (x i)
    have h' : ev M (ρ x) sgn = ev P (R x) sgn := by
      change ev M (U * _ * Uᴴ) sgn = _
      rw [← ev_pull,he]
      exact ev_left _ _ _ _
    rw [h'] at h
    linarith only [h,hs x,hp]
  · by_contra! bad
    have hlarge : ∑ _i : Fin 2, ∑ _x : W 2, t < ∑ i, ∑ x, score x i Q (ρ x) :=
      sum_lt_sum_of_nonempty univ_nonempty fun i _ =>
        sum_lt_sum_of_nonempty univ_nonempty fun x _ => by
          rw [score_bias hQ (ht x)]
          exact bad x i
    simp only [ρ,score_lift,sum_const,card_univ,card_words,Fintype.card_fin,nsmul_eq_mul] at hlarge
    push_cast at hlarge
    linarith only [hlarge,hr.cap _ ((hQ.pull hu).pull ha)]

lemma Extremal.mix {R : W 2 → Op D} {S : W 2 → Op E} {b' t' : ℝ}
    (hr : Extremal R b t) (hs : Extremal S b' t') (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    Extremal (fun x => fromBlocks (h • R x) 0 0 ((1-h) • S x))
      (h*b+(1-h)*b') (h*t+(1-h)*t') where
  density x := by
    refine ⟨fromBlocks_posSemidef ((hr.density x).1.smul h0)
      ((hs.density x).1.smul (sub_nonneg.mpr h1)),?_⟩
    rw [trace_fromBlocks,trace_smul,trace_smul,(hr.density x).2,(hs.density x).2]
    simp [Complex.real_smul]
  sep i := by
    obtain ⟨P,hP,hp⟩ := hr.sep i
    obtain ⟨Q,hQ,hq⟩ := hs.sep i
    refine ⟨joinM P Q,hP.joinM hQ,fun x => ?_⟩
    rw [ev_join,ev_smul,ev_smul]
    linarith only [mul_le_mul_of_nonneg_left (hp x) h0,
      mul_le_mul_of_nonneg_left (hq x) (sub_nonneg.mpr h1)]
  cap M hM := by
    have he (x i) : score x i M (fromBlocks (h • R x) 0 0 ((1-h) • S x)) =
        h*score x i (fun y => (M y).toBlocks₁₁) (R x) +
        (1-h)*score x i (fun y => (M y).toBlocks₂₂) (S x) := by
      rw [score,ev_blocks,ev_smul,ev_smul,score,score]
      ring
    simp only [he,sum_add_distrib,← Finset.mul_sum]
    linarith only [mul_le_mul_of_nonneg_left (hr.cap _ hM.left) h0,
      mul_le_mul_of_nonneg_left (hs.cap _ hM.right) (sub_nonneg.mpr h1)]

end C24.Two
end

open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24.Two

variable {b : ℝ}

def qubit (G : Fin 2 → Op (Fin 2)) (b : ℝ) (x : W 2) :=
  (1/2:ℝ) • bloch G (fun i => sgn (x i) * b)

lemma signed_qubit (G : Fin 2 → Op (Fin 2)) (b : ℝ) (i : Fin 2) :
    ∑ x : W 2, sgn (x i) • qubit G b x = (2*b) • G i := by
  have he (j : Fin 2) :
      ∑ x : W 2, sgn (x i) * (1/2 * (sgn (x j) * b)) =
      if i = j then 2*b else 0 := by
    calc
      _ = (∑ x : W 2, sgn (x i) * sgn (x j)) * (b/2) := by
        rw [Finset.sum_mul]
        exact sum_congr rfl fun x _ => by ring
      _ = _ := by rw [sum_sgn_mul_sgn_n]; split <;> ring
  simp only [qubit,bloch,smul_add,Finset.smul_sum,smul_smul]
  rw [sum_add_distrib,← Finset.sum_smul,← sum_mul,sum_sgn_n,zero_mul,zero_smul,zero_add,
    sum_comm]
  simp only [← Finset.sum_smul,he,ite_smul,zero_smul,sum_ite_eq,mem_univ,ite_true]

lemma qubit_extremal (hb : 0 ≤ b) (hg : b ≤ g) :
    ∃ R : W 2 → Op (Fin 2), Extremal R b (b*g) := by
  obtain ⟨G,h⟩ := exists_clifford_n (n := 2) (by decide)
  change Fin 2 → Op (Fin 2) at G
  refine ⟨qubit G b,fun x => ?_,fun i => ?_,fun M hM => ?_⟩
  · refine ⟨(bloch_posSemidef h ?_).smul (by norm_num),?_⟩
    · simp only [mul_pow,sgn_sq,one_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      push_cast
      nlinarith [gsq]
    · rw [qubit,trace_smul,trace_bloch h,Complex.real_smul]
      norm_num
  · refine ⟨proj G i,(h.proj_pvm i).1,fun x => ?_⟩
    rw [qubit,ev_smul,ev,proj_pay,h.bloch_moment,Fintype.card_fin]
    cases x i <;> simp
  · have he (i : Fin 2) : ∑ x, score x i M (qubit G b x) =
        2*b * ev M (G i) (fun y => sgn (y i)) := by
      rw [← ev_smul,← signed_qubit]
      simp only [ev,score,Finset.mul_sum,Matrix.mul_smul,trace_sum,trace_smul,Complex.re_sum,
        Complex.smul_re,smul_eq_mul]
    simp_rw [he]
    rw [← Finset.mul_sum]
    have ht := mul_le_mul_of_nonneg_left (cliff_bound h hM id)
      (by positivity : 0 ≤ 2*b)
    apply ht.trans
    rw [Fintype.card_fin]
    push_cast
    have he' : √(2:ℝ) = 2*g := by
      unfold g
      field_simp
      norm_num
    rw [he']
    exact le_of_eq (by ring)

lemma classical_extremal : Extremal (compBasis (W 2)) 1 1 where
  density x := ⟨(basis_povm _).posSemidef x,by simp [compBasis]⟩
  sep i := by
    refine ⟨basisBit (fun y => y i),(basisBit_projective _).1,fun x => ?_⟩
    rw [basisBit,ev_send,ev_sum]
    simp [compBasis,apply_ite Complex.re,mul_ite]
  cap M hM := by
    calc
      _ ≤ ∑ _i : Fin 2, ∑ _x : W 2, (1:ℝ) := by
        exact sum_le_sum fun i _ => sum_le_sum fun x _ =>
          score_le_one hM ((basis_povm _).posSemidef x) (by simp [compBasis]) x i
      _ = _ := by norm_num [W]

/-- Attainment includes the worst-case guarantee and the converse on a single code. -/
def Attained (m : ℕ) (p t : ℝ) : Prop :=
  ∃ ρ : W 2 → Op (W m), IsQRAC 2 m p ρ ∧
    (∃ Q, IsPOVM Q ∧ ∀ x i, t ≤ bias Q ρ x i) ∧
    ∀ Q, IsPOVM Q → ∃ x i, bias Q ρ x i ≤ t

lemma low_attained {m : ℕ} {p : ℝ} (hm : 1 ≤ m) (h0 : 0 ≤ 2*p-1) (h1 : 2*p-1 ≤ g) :
    Attained m p ((2*p-1)/√2) := by
  obtain ⟨R,hR⟩ := qubit_extremal h0 h1
  have hc : Fintype.card (Fin 2) ≤ 2^m := by
    simpa using Nat.pow_le_pow_right (n := 2) (by decide) hm
  obtain ⟨ρ,hρ,hl⟩ := hR.fit hc (p := p) rfl
  obtain ⟨Q,hQ,hx⟩ := exact_n2_universal m p (by linarith) (by linarith [gbounds.2]) ρ hρ
  rw [show (2*p-1)*g = (2*p-1)/√2 by unfold g; ring] at hl
  exact ⟨ρ,hρ,⟨Q,hQ,fun x i => (le_max_left _ _).trans (hx x i)⟩,hl⟩

lemma high_attained {m : ℕ} {p : ℝ} (hm : 3 ≤ m) (h0 : g ≤ 2*p-1) (h1 : 2*p-1 ≤ 1) :
    Attained m p ((1+1/√2)*(2*p-1)-1/√2) := by
  obtain ⟨R,hR⟩ := qubit_extremal gpos.le le_rfl
  let a := (1-(2*p-1))/(1-g)
  have hpos : 0 < 1-g := by linarith [gbounds.2]
  have ha := div_nonneg (sub_nonneg.mpr h1) hpos.le
  have ha' : a ≤ 1 := (div_le_iff₀ hpos).mpr (by linarith)
  have h := hR.mix classical_extremal ha ha'
  have he : a*g+(1-a)*1 = 2*p-1 := by
    unfold a
    field_simp
    ring
  have ht : a*(g*g)+(1-a)*1 = (1+1/√2)*(2*p-1)-1/√2 := by
    change _ = (1+g)*(2*p-1)-g
    linear_combination (1+g)*he
  have hc : Fintype.card (Fin 2 ⊕ W 2) ≤ 2^m := by
    exact le_trans (b := 2^3) (by norm_num [W]) (Nat.pow_le_pow_right (by decide) hm)
  obtain ⟨ρ,hρ,hl⟩ := h.fit hc he
  rw [ht] at hl
  obtain ⟨Q,hQ,hx⟩ := exact_n2_universal m p (by linarith [gpos]) (by linarith) ρ hρ
  exact ⟨ρ,hρ,⟨Q,hQ,fun x i => (le_max_right _ _).trans (hx x i)⟩,hl⟩

end C24.Two

namespace C24

theorem exact_n2_tightness :
    (∀ (m : ℕ) (p : ℝ), 1 ≤ m → 0 ≤ 2*p-1 → 2*p-1 ≤ 1/√2 →
      Two.Attained m p ((2*p-1)/√2)) ∧
    (∀ (m : ℕ) (p : ℝ), 3 ≤ m → 1/√2 ≤ 2*p-1 → 2*p-1 ≤ 1 →
      Two.Attained m p ((1+1/√2)*(2*p-1)-1/√2)) :=
  ⟨fun _ _ => Two.low_attained,fun _ _ => Two.high_attained⟩

end C24
end
