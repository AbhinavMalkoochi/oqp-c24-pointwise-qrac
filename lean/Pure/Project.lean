import Pure.Basic
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24
set_option linter.unusedSectionVars false
variable {D E Z Y : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  [Fintype Y] [Fintype Z]

def inc (f : E → D) : Bank D E := Matrix.of fun a b => if a = f b then 1 else 0

lemma inc_pull (f : E → D) (A : Op D) : (inc f)ᴴ * A * inc f = A.submatrix f f := by
  ext i j
  simp [Matrix.mul_apply,inc,ite_mul,mul_ite]

lemma inc_iso {f : E → D} (hf : Function.Injective f) : (inc f)ᴴ * inc f = 1 := by
  simpa [submatrix_one f hf] using inc_pull f 1

lemma inc_proj (S : Finset D) (e : E ≃ S) :
    inc (fun a => (e a).val) * (inc (fun a => (e a).val))ᴴ =
      diagonal (fun a => if a ∈ S then (1:ℂ) else 0) := by
  ext i j
  rw [Matrix.mul_apply]
  let g (x : D) : ℂ := (if i = x then 1 else 0) * (if j = x then 1 else 0)
  have h : (∑ a, g (e a).val) = ∑ a ∈ S, g a :=
    (e.sum_comp fun x => g x.val).trans (Finset.sum_subtype S (fun _ => Iff.rfl) g).symm
  simp only [inc,of_apply,conjTranspose_apply,star_ite,star_zero,star_one]
  rw [h]
  by_cases hij : i = j
  · subst j; simp [g]
  · simp [g,hij]

/-- Select an orthonormal frame for the image of a projection. -/
theorem project_frame {P : Op D} (hp : P.IsHermitian) (hs : P * P = P)
    (ht : P.trace = Fintype.card E) : ∃ V : Bank D E, Vᴴ * V = 1 ∧ V * Vᴴ = P := by
  let U : Op D := hp.eigenvectorUnitary
  let d : D → ℂ := RCLike.ofReal ∘ hp.eigenvalues
  have hu : Uᴴ * U = 1 := Unitary.coe_star_mul_self hp.eigenvectorUnitary
  have hd : P = U * diagonal d * Uᴴ := hp.spectral_theorem.trans
    (Unitary.conjStarAlgAut_apply _ _)
  have hh : Uᴴ * P * U = diagonal d := by
    rw [hd, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hu, Matrix.one_mul, Matrix.mul_assoc, hu,
      Matrix.mul_one]
  have idem : diagonal d * diagonal d = diagonal d := by
    calc
      _ = (Uᴴ * P * U) * (Uᴴ * P * U) := by rw [hh]
      _ = Uᴴ * (P * P) * U := by
        have hi : U * Uᴴ = 1 := Unitary.coe_mul_star_self hp.eigenvectorUnitary
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc U Uᴴ, hi, Matrix.one_mul]
      _ = _ := by rw [hs,hh]
  let S := univ.filter fun i => d i = 1
  have hS : (fun i => if i ∈ S then (1:ℂ) else 0) = d := by
    funext i
    rw [diagonal_mul_diagonal] at idem
    have h : d i * d i = d i := by simpa using congrArg (fun A => A i i) idem
    have h' : d i = 0 ∨ d i = 1 :=
      (mul_eq_zero.mp (show d i * (d i - 1) = 0 by rw [mul_sub,h,mul_one,sub_self])).imp_right
        sub_eq_zero.mp
    rcases h' with h'|h' <;> simp [S,h']
  have hc : Fintype.card E = Fintype.card S := by
    rw [hd,trace_mul_cycle,hu,Matrix.one_mul,trace_diagonal,← hS, ← sum_filter] at ht
    simp only [sum_const,nsmul_eq_mul,mul_one] at ht
    rw [Fintype.card_coe]
    simpa using (show Fintype.card E = (univ.filter (· ∈ S)).card by exact_mod_cast ht.symm)
  let e := Fintype.equivOfCardEq hc
  let f := fun a => (e a).val
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  refine ⟨U * inc f, ?_, ?_⟩
  · rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ,hu,Matrix.one_mul,inc_iso hf]
  · rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc U,inc_proj S e,hS,←hd]

variable {k : ℕ} {G : Fin k → Op D}

def proj (G : Fin k → Op D) (j : Fin k) (s : Bool) : Op D :=
  (1/2:ℝ) • (1 + sgn s • G j)

lemma IsClifford.square (hg : IsClifford G) (j : Fin k) : G j * G j = 1 := by
  simpa [Pi.single_apply,ite_smul] using hg.sq (Pi.single j 1)

lemma IsClifford.frame (hg : IsClifford G) (hc : Fintype.card D = 2 * Fintype.card E)
    (j : Fin k) (s : Bool) :
    ∃ V : Bank D E, Vᴴ * V = 1 ∧ V * Vᴴ = proj G j s := by
  apply project_frame
  · rw [IsHermitian,proj,conjTranspose_smul,conjTranspose_add,conjTranspose_smul,star_trivial,
      star_trivial,conjTranspose_one,(hg.isHermitian j).eq]
  · rw [proj,smul_mul_smul_comm,add_mul,Matrix.one_mul,mul_add,Matrix.mul_one,
      smul_mul_smul_comm,hg.square,sgn_mul_self]; module
  · rw [proj,trace_smul,trace_add,trace_one,trace_smul,hg.trace_eq_zero,smul_zero,add_zero,
      hc,Complex.real_smul]
    push_cast; ring

lemma frame_moment {V : Bank D E} (hg : IsClifford G) {j : Fin k} {s : Bool}
    (hi : Vᴴ * V = 1) (hv : V * Vᴴ = proj G j s) (i : Fin k) :
    Vᴴ * G i * V = if i = j then sgn s • 1 else 0 := by
  have eig : G j * V = sgn s • V := by
    have a : proj G j s * V = V := by rw [← hv,Matrix.mul_assoc,hi,Matrix.mul_one]
    have b : G j * proj G j s = sgn s • proj G j s := by
      rw [proj,Matrix.mul_smul,mul_add,Matrix.mul_one,Matrix.mul_smul,hg.square]
      cases s <;> simp only [sgn_false,sgn_true] <;> module
    calc G j * V = G j * (proj G j s * V) := by rw [a]
      _ = _ := by rw [← Matrix.mul_assoc,b,Matrix.smul_mul,a]
  have eig' : Vᴴ * G j = sgn s • Vᴴ := by
    simpa only [conjTranspose_mul,conjTranspose_smul,star_trivial,(hg.isHermitian j).eq]
      using congrArg Matrix.conjTranspose eig
  split_ifs with h
  · rw [h,Matrix.mul_assoc,eig,Matrix.mul_smul,hi]
  have ha : G i * G j + G j * G i = 0 := by rw [hg.anticomm,ite_eq_right h]
  have e := congrArg (fun X => Vᴴ * X * V) ha
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_zero,Matrix.zero_mul] at e
  rw [Matrix.mul_assoc Vᴴ (G i * G j),Matrix.mul_assoc (G i),eig,
    ← Matrix.mul_assoc Vᴴ (G j),eig',Matrix.smul_mul,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.mul_smul,← Matrix.mul_assoc,← two_smul ℝ,smul_smul] at e
  exact (smul_eq_zero.mp e).resolve_left (by cases s <;> norm_num)

lemma frame_ev {V : Bank D E} (hg : IsClifford G) {j : Fin k} {s : Bool}
    (hi : Vᴴ * V = 1) (hv : V * Vᴴ = proj G j s)
    {U : Bank E Z} (hu : UnitBank U) (z : Z) (i : Fin k) :
    (G i * ket (V * U) z).trace.re = if i = j then sgn s else 0 := by
  rw [ket_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,trace_mul_cycle,
    ← Matrix.mul_assoc,frame_moment hg hi hv]
  split <;> simp [trace_smul,hu z]
end C24
end
