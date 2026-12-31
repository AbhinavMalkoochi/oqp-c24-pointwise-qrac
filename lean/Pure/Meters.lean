import Pure.Project
import Pure.Fourier
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24
set_option linter.unusedSectionVars false
variable {k t : ℕ} {D J Y Z : Type} [Fintype D] [DecidableEq D] [Fintype J] [DecidableEq J]
    [Fintype Y] [Fintype Z]

def tag (j : J) : Bank (D × J) D := inc (fun x => (x,j))

lemma tag_iso (j : J) : (tag (D := D) j)ᴴ * tag (D := D) j = 1 :=
  inc_iso (fun _ _ h => (Prod.mk.inj h).1)

def flags (M : J → Test Y D) : Test Y (D × J) :=
  fun y => blockDiagonal fun j => M j y

open scoped MatrixOrder in
lemma flags_povm {M : J → Test Y D} (h : ∀ j, IsPOVM (M j)) : IsPOVM (flags M) where
  posSemidef y := by
    have e : ∀ j, ∃ C : Op D, M j y = Cᴴ * C :=
      fun j => CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ((h j).posSemidef y).nonneg
    choose C hc using e
    unfold flags
    simp_rw [hc,blockDiagonal_mul,← blockDiagonal_conjTranspose]
    exact posSemidef_conjTranspose_mul_self _
  sum_eq_one := by
    ext ⟨a,j⟩ ⟨b,l⟩
    by_cases he : j = l
    · subst l
      simpa [Matrix.sum_apply,flags,blockDiagonal_apply,Matrix.one_apply] using
        congrArg (fun A => A a b) (h j).sum_eq_one
    · simp [flags, Matrix.sum_apply,blockDiagonal_apply,he]

lemma ev_flags (M : J → Test Y D) (j : J) (V : Bank D Z) (z : Z) (f : Y → ℝ) :
    ev (flags M) (ket (tag (D := D) j * V) z) f = ev (M j) (ket V z) f := by
  rw [ket_mul,←ev_pull]
  have e : pull (tag (D := D) j) (flags M) = M j := by
    funext y
    rw [pull,tag,inc_pull]
    ext a b; simp [flags,blockDiagonal_apply]
  rw [e]

def gammaTest (G : Fin k → Op D) (g : Fin k → ℝ) : Test (W k) D :=
  fun y => ((2:ℝ)^k)⁻¹ • bloch G (fun i => sgn (y i) * g i)

lemma gamma_povm {G : Fin k → Op D} (hg : IsClifford G) {g : Fin k → ℝ}
    (h : ∑ i, g i ^ 2 ≤ 1) : IsPOVM (gammaTest G g) where
  posSemidef y := (bloch_posSemidef hg (by simpa only [mul_pow,sgn_sq,one_mul] using h :
      ∑ i, (sgn (y i) * g i)^2 ≤ 1)).smul (by positivity)
  sum_eq_one := by
    have hh : ∀ i, ∑ y : W k, sgn (y i) * g i = 0 := fun i => by
      rw [← sum_mul,sum_sgn_n,zero_mul]
    unfold gammaTest
    rw [← Finset.smul_sum,sum_bloch (A := G) (v := fun (y : W k) i => sgn (y i) * g i) hh,smul_smul]
    simp [W]

lemma gamma_pay (G : Fin k → Op D) (g : Fin k → ℝ) (i : Fin k) :
    pay (gammaTest G g) (fun y => sgn (y i)) = g i • G i := by
  have aux (j : Fin k) :
      ∑ y : W k, sgn (y i) * (((2:ℝ)^k)⁻¹ * (sgn (y j) * g j)) =
        if j = i then g j else 0 := by
    calc
      _ = ((2:ℝ)^k)⁻¹ * (∑ y : W k, sgn (y i) * sgn (y j)) * g j := by
        rw [Finset.mul_sum,Finset.sum_mul]
        exact sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [sum_sgn_mul_sgn_n]; by_cases he : i = j <;> simp [Ne.symm, *]
  simp only [pay,gammaTest,bloch,smul_add,Finset.smul_sum,smul_smul]
  rw [Finset.sum_add_distrib,← Finset.sum_smul,← Finset.sum_mul,sum_sgn_n,zero_mul,zero_smul,
    zero_add,Finset.sum_comm]
  simp only [← Finset.sum_smul,aux,ite_smul,zero_smul,sum_ite_eq',mem_univ,ite_true]

abbrev Pair (k t : ℕ) := W k × W t
def pbit (i : Fin k) (y : Pair k t) := sgn (y.1 i)
def zbit (i : Fin t) (y : Pair k t) := sgn (y.2 i)

def fullTest (e : Edges k) (S : Part t) : Test (Pair k t) (S × (Fin k × Bool)) :=
  flags (fun j => send (fourier S) (fun z => (e.word j.1 j.2,z)))

def missTest (e : Edges k) (S : Part t) : Test (Pair k t) (S × Fin k) :=
  flags (fun j => send (repeatTest Bool (fourier S)) (fun p => (e.word j p.2,p.1)))

lemma full_povm (e : Edges k) {S : Part t} (hs : 0 < S.card) : IsPOVM (fullTest e S) :=
  flags_povm fun _ => (fourier_povm hs).send _

lemma miss_povm (e : Edges k) {S : Part t} (hs : 0 < S.card) : IsPOVM (missTest e S) :=
  flags_povm fun _ => ((fourier_povm hs).repeatTest Bool).send _

lemma full_prefix (e : Edges k) {S : Part t} (hs : 0 < S.card)
    (j : Fin k) (s : Bool) (z : W t) (i : Fin k) :
    ev (fullTest e S) (ket (tag (D := S) (j,s) * wave S) z) (pbit i) = sgn (e.word j s i) := by
  rw [fullTest,ev_flags,ev_send]
  exact ev_const _ (fourier_povm hs) (wave_unit hs z) (sgn (e.word j s i))

lemma miss_prefix (e : Edges k) {S : Part t} (hs : 0 < S.card)
    (j : Fin k) (s : Bool) (z : W t) (i : Fin k) :
    ev (missTest e S) (ket (tag (D := S) j * wave S) z) (pbit i) =
      if i = j then 0 else sgn (e.word j s i) := by
  rw [missTest,ev_flags,ev_send]
  change ev (repeatTest Bool (fourier S)) _ (fun p => sgn (e.word j p.2 i)) = _
  rw [ev_repeat_aux _ _ (fun b => sgn (e.word j b i)),(fourier_povm hs).sum_eq_one,
    Matrix.one_mul,wave_unit hs,Fintype.sum_bool]
  split_ifs with h
  · simp [h,e.self]
  · rw [e.other _ true i h,e.other _ s i h]; simp; ring

lemma full_suffix (e : Edges k) (S : Part t)
    (j : Fin k) (s : Bool) (z : W t) (i : Fin t) :
    ev (fullTest e S) (ket (tag (D := S) (j,s) * wave S) z) (zbit i) =
      ev (fourier S) (ket (wave S) z) (fun y => sgn (y i)) := by
  rw [fullTest,ev_flags,ev_send]; rfl

lemma miss_suffix (e : Edges k) (S : Part t)
    (j : Fin k) (z : W t) (i : Fin t) :
    ev (missTest e S) (ket (tag (D := S) j * wave S) z) (zbit i) =
      ev (fourier S) (ket (wave S) z) (fun y => sgn (y i)) := by
  rw [missTest,ev_flags,ev_send]
  exact ev_repeat (T := Bool) (fourier S) _ (fun y => sgn (y i))

lemma gamma_prefix {G : Fin k → Op D} (hg : IsClifford G) {j : Fin k} {s : Bool}
    {V : Bank D J} (hi : Vᴴ * V = 1) (hv : V * Vᴴ = proj G j s)
    {U : Bank J (W t)} (hu : UnitBank U) (z : W t) (i : Fin k) (g : Fin k → ℝ) :
    ev (repeatTest (W t) (gammaTest G g)) (ket (V * U) z) (pbit i) =
       g i * (if i = j then sgn s else 0) := by
  rw [show pbit (t := t) i = (fun y : Pair k t => sgn (y.1 i)) by rfl,
    ev_repeat (T := W t) (gammaTest G g) _ (fun y => sgn (y i)),ev,gamma_pay,Matrix.smul_mul,trace_smul,
    Complex.smul_re,smul_eq_mul,frame_ev hg hi hv hu]

lemma gamma_suffix (M : Test (W k) D) (R : Op D) (i : Fin t) :
    ev (repeatTest (W t) M) R (zbit i) = 0 := by
  unfold zbit
  rw [ev_repeat_aux M R (fun y : W t => sgn (y i)),sum_sgn_n,zero_mul,zero_mul]
end C24
end
