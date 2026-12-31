import Wave2.Vector

/-! Sharp fillers from tensor powers of a pure three-bit, one-qubit code. -/
open Matrix Finset
open scoped ComplexOrder Kronecker
noncomputable section
namespace C24

variable {D E : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  {k n m : ℕ} {p : ℝ}

lemma projective_state {P : Op D} (hp : P.IsHermitian) (hs : P*P=P)
    (ht : P.trace = 1) : state P := by
  obtain ⟨V,_,hv⟩ := project_frame (E := Unit) hp hs (by simpa using ht)
  refine ⟨⟨V.col (),?_⟩,ht⟩
  calc
    P = avg V := hv.symm
    _ = ket V () := by rw [avg_eq,Fintype.sum_unique]
    _ = _ := rfl

lemma bloch_pure {G : Fin k → Op (Fin 2)} (hg : IsClifford G)
    {w : Fin k → ℝ} (hw : ∑ i, w i^2 = 1) : state ((1/2:ℝ) • bloch G w) := by
  apply projective_state
  · exact ((bloch_posSemidef hg hw.le).smul (by norm_num : (0:ℝ) ≤ 1/2)).isHermitian
  · rw [smul_mul_smul_comm,bloch,add_mul,Matrix.one_mul,mul_add,Matrix.mul_one,hg.sq,hw]
    module
  · rw [trace_smul,trace_bloch hg,Complex.real_smul]
    norm_num

lemma qubit_three : ∃ R : W 3 → Op (Fin 2), Sharp id R (3/4) := by
  let w (x : W 3) (i : Fin 3) := sgn (x i) * (1 / √3)
  let R (x : W 3) := (1/2:ℝ) • bloch pauli (w x)
  have hn (x) : state (R x) := by
    apply bloch_pure pauli_clifford
    simp [w,mul_pow]
  refine ⟨R,hn,fun i => ⟨proj pauli i,pauli_clifford.proj_pvm i,fun x => ?_⟩⟩
  have he := binary_score (pauli_clifford.proj_pvm i).1 (hn x).2 (x i)
  have he' : sgn (x i) * ev (proj pauli i) (R x) sgn = 1/√3 := by
    unfold R
    rw [ev_smul,ev,proj_pay,pauli_clifford.bloch_moment]
    cases hx : x i <;> simp [w,hx]
  rw [he'] at he
  have hl : (1:ℝ)/2 ≤ 1/√3 :=
    one_div_le_one_div_of_le (by positivity) (by norm_num [Real.sqrt_le_iff])
  rw [id_eq]
  linarith only [he,hl]

lemma Sharp.append {R : W n → Op D} {S : W m → Op E}
    (h : Sharp id R p) (g : Sharp id S p) : Sharp id (productCode R S) p where
  norm x := (h.norm _).tensor (g.norm _)
  sep i := by
    refine Fin.addCases ?_ ?_ i
    · intro j
      obtain ⟨M,hM,hm⟩ := h.sep j
      refine ⟨fun b => M b ⊗ₖ (1 : Op E),⟨⟨fun b =>
        (hM.1.posSemidef b).kronecker PosSemidef.one,?_⟩,fun b => ?_⟩,fun x => ?_⟩
      · rw [Fintype.sum_bool,← add_kronecker,← Fintype.sum_bool,hM.1.sum_eq_one,one_kronecker_one]
      · rw [← mul_kronecker_mul,hM.2,Matrix.one_mul]
      · rw [id_eq,productCode,← mul_kronecker_mul,Matrix.one_mul,trace_kronecker,
          (g.norm _).2,mul_one]
        exact hm _
    · intro j
      obtain ⟨M,hM,hm⟩ := g.sep j
      refine ⟨fun b => (1 : Op D) ⊗ₖ M b,⟨⟨fun b =>
        PosSemidef.one.kronecker (hM.1.posSemidef b),?_⟩,fun b => ?_⟩,fun x => ?_⟩
      · rw [Fintype.sum_bool,← kronecker_add,← Fintype.sum_bool,hM.1.sum_eq_one,one_kronecker_one]
      · rw [← mul_kronecker_mul,hM.2,Matrix.one_mul]
      · rw [id_eq,productCode,← mul_kronecker_mul,Matrix.one_mul,trace_kronecker,
          (h.norm _).2,one_mul]
        exact hm _

lemma Sharp.shorten {R : W (n+m) → Op D} (h : Sharp id R p) :
    ∃ S : W n → Op D, Sharp id S p := by
  let w (x : W n) := Fin.append x (fun _ : Fin m => false)
  refine ⟨R ∘ w,fun x => h.norm (w x),fun i => ?_⟩
  obtain ⟨M,hM,hm⟩ := h.sep (Fin.castAdd m i)
  refine ⟨M,hM,fun x => ?_⟩
  simpa only [Function.comp_apply,id_eq,w,Fin.append_left] using hm (w x)

lemma filler16 : ∃ R : W 16 → Op (Fin 64), Sharp id R (3/4) := by
  obtain ⟨R,h⟩ := qubit_three
  have h3 := (h.append h).append h
  obtain ⟨S,hS⟩ := Sharp.shorten (n := 16) (m := 2) (h3.append h3)
  exact ⟨_,hS.relabel (Fintype.equivOfCardEq (by norm_num))⟩

end C24
end
