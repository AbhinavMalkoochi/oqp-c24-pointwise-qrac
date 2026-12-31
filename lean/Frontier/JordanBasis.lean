import Frontier.JordanBlocks

/-! Canonical Pauli coordinates for a balanced two-dimensional axis. -/
open Matrix
open scoped ComplexOrder
noncomputable section
namespace C24.Frontier.Jordan
open Allocation
variable {A B : Op Bit} {c s : ℝ}

lemma rotate_mul (U : Op Bit) (hu : U*Uᴴ=1) (A B : Op Bit) :
    (Uᴴ*A*U)*(Uᴴ*B*U)=Uᴴ*(A*B)*U := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U Uᴴ,hu,Matrix.one_mul]

lemma rotate_more (A U V : Op Bit) :
    (U*V)ᴴ*A*(U*V) = Vᴴ*(Uᴴ*A*U)*V := by
  simp only [conjTranspose_mul,Matrix.mul_assoc]

lemma rotate_iso {U V : Op Bit} (hu : Uᴴ*U=1) (hv : Vᴴ*V=1) :
    (U*V)ᴴ*(U*V) = 1 := by
  rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Vᴴ Uᴴ U,hu,Matrix.mul_one,hv]

lemma axis_z (hh : A.IsHermitian) (ha : A*A=c^2 • 1) (ht : A.trace=0) :
    ∃ U : Op Bit, Uᴴ*U=1 ∧ Uᴴ*A*U=c • pauli 2 := by
  let U : Op Bit := hh.eigenvectorUnitary
  let d : Bit → ℂ := RCLike.ofReal ∘ hh.eigenvalues
  have hu : Uᴴ*U=1 := Unitary.coe_star_mul_self hh.eigenvectorUnitary
  have hv : U*Uᴴ=1 := mul_eq_one_comm.mp hu
  have hd : A = U * diagonal d * Uᴴ :=
    hh.spectral_theorem.trans (Unitary.conjStarAlgAut_apply _ _)
  have he : Uᴴ*A*U=diagonal d := by
    rw [hd,← Matrix.mul_assoc,← Matrix.mul_assoc,hu,Matrix.one_mul,Matrix.mul_assoc,hu,
      Matrix.mul_one]
  have hs : diagonal d * diagonal d = c^2 • 1 := by
    rw [← he,rotate_mul U hv,ha,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,hu]
  have htr : d 0 + d 1 = 0 := by
    rw [hd,trace_mul_cycle,hu,Matrix.one_mul,trace_diagonal,Fin.sum_univ_two] at ht
    exact ht
  have h₁ : d 1 = -d 0 := by linear_combination htr
  have h₀ : (d 0)^2 = (c:ℂ)^2 := by
    rw [diagonal_mul_diagonal] at hs
    have h := congrArg (fun P : Op Bit => P 0 0) hs
    simpa [Complex.real_smul,sq] using h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h₀ with h|h
  · refine ⟨U,hu,?_⟩
    rw [he]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pauli,h₁,h,Complex.real_smul]
  · let X := pauli 0
    have hx : Xᴴ*X=1 := by
      unfold X
      rw [(pauli_clifford.isHermitian _).eq,pauli_mul_self]
    refine ⟨U*X,rotate_iso hu hx,?_⟩
    rw [rotate_more,he,show X = pauli 0 from rfl,(pauli_clifford.isHermitian _).eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply,Fin.sum_univ_two] <;>
      simp [pauli,h₁,h,Complex.real_smul]

lemma axis_x (hh : B.IsHermitian) (hb : B*B=s^2 • 1) (ht : B.trace=0) :
    ∃ U : Op Bit, Uᴴ*U=1 ∧ Uᴴ*B*U=s • pauli 0 := by
  obtain ⟨U,hu,he⟩ := axis_z hh hb ht
  let H := (1/√2:ℝ) • (pauli 0 + pauli 2)
  have ha := pauli_mul_comm (show (0:Fin 3) ≠ 2 by decide)
  have hn : (1/√2:ℝ)*(1/√2) = 1/2 := by
    rw [← sq,div_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  have hh' : H.IsHermitian := hermScale
    ((pauli_clifford.isHermitian _).add (pauli_clifford.isHermitian _)) _
  have hi : Hᴴ*H=1 := by
    rw [hh'.eq]
    unfold H
    rw [smul_mul_smul_comm,hn,add_mul,mul_add,mul_add,pauli_mul_self,pauli_mul_self,ha]
    module
  have hx : pauli 2 * H = H * pauli 0 := by
    unfold H
    rw [Matrix.mul_smul,Matrix.smul_mul,mul_add,add_mul,pauli_mul_self,pauli_mul_self,add_comm]
  refine ⟨U*H,rotate_iso hu hi,?_⟩
  rw [rotate_more,he,Matrix.mul_smul Hᴴ,Matrix.smul_mul,Matrix.mul_assoc,hx,
    ← Matrix.mul_assoc,hi,Matrix.one_mul]

lemma axis_phase (hh : B.IsHermitian) (hb : B*B=s^2 • 1) (ha : pauli 2*B+B*pauli 2=0)
    (hs : 0 ≤ s) :
    ∃ U : Op Bit, Uᴴ*U=1 ∧ Uᴴ*pauli 2*U=pauli 2 ∧ Uᴴ*B*U=s • pauli 0 := by
  have h0 : B 0 0=0 := by
    have h := congrArg (fun A : Op Bit => A 0 0) ha
    simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_two] at h
    simpa [pauli,add_self_eq_zero] using h
  have h1 : B 1 1=0 := by
    have h := congrArg (fun A : Op Bit => A 1 1) ha
    simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_two] at h
    simpa [pauli] using h
  let z := B 0 1
  have hc : B 1 0=star z := (hh.apply 1 0).symm
  have hz : z * star z = (s:ℂ)^2 := by
    have h := congrArg (fun A : Op Bit => A 0 0) hb
    simpa [z,Matrix.mul_apply,Fin.sum_univ_two,h0,hc,Complex.real_smul,sq] using h
  have hex : ∃ v : ℂ, v*star v=1 ∧ z = (s:ℂ)*v := by
    rcases hs.eq_or_lt with h|h
    · subst s
      simp at hz
      exact ⟨1,by simp,by simpa using hz⟩
    · have hn : (s:ℂ) ≠ 0 := by exact_mod_cast h.ne'
      refine ⟨z/(s:ℂ),?_,(mul_div_cancel₀ z hn).symm⟩
      rw [star_div₀,Complex.star_def,Complex.conj_ofReal,div_mul_div_comm,← sq]
      exact (div_eq_iff (by positivity)).mpr (by rw [one_mul]; exact hz)
  obtain ⟨v,hv,he⟩ := hex
  let U := diagonal ![v,1]
  have he' : B 0 1=(s:ℂ)*v := he
  have hf : B 1 0=(s:ℂ)*star v := by rw [hc,he,star_mul,Complex.star_def,Complex.conj_ofReal,mul_comm]
  rw [Complex.star_def] at hv
  refine ⟨U,?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [U,pauli,Matrix.mul_apply,Fin.sum_univ_two,h0,h1,he',hf,Complex.real_smul,
      ← mul_assoc,mul_comm] <;> (first | exact hv | linear_combination (s:ℂ) * hv)

end C24.Frontier.Jordan
end

