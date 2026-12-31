import Pure.Meters
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24
set_option linter.unusedSectionVars false
variable {k t : ℕ} {D : Type} [Fintype D] [DecidableEq D]

structure Scheme (k t : ℕ) (D : Type) [Fintype D] [DecidableEq D] where
  e : Edges k
  G : Fin k → Op D
  hg : IsClifford G
  A : Part t
  L : Part t
  C : Part t
  ha : 0 < A.card
  hl : 0 < L.card
  hc : 0 < C.card
  al : Disjoint A L
  ac : Disjoint A C
  lc : Disjoint L C
  dim : Fintype.card D = 2 * C.card
  V : Fin k → Bool → Bank D C
  iso : ∀ j s, (V j s)ᴴ * V j s = 1
  span : ∀ j s, V j s * (V j s)ᴴ = proj G j s

structure Mass where
  h : ℝ
  w : ℝ
  h0 : 0 ≤ h
  w0 : 0 ≤ w
  total : h + w + w = 1

namespace Scheme
variable (P : Scheme k t D) (a : Mass)
abbrev Space := (P.A × (Fin k × Bool)) ⊕ (P.L × Fin k) ⊕ D

def first (j : Fin k) (s : Bool) := tag (D := P.A) (j,s) * wave P.A
def second (j : Fin k) := tag (D := P.L) j * wave P.L
def third (j : Fin k) (s : Bool) := P.V j s * wave P.C
def special (j : Fin k) (s : Bool) : Bank P.Space (W t) :=
  fromRows (√a.h • P.first j s) (fromRows (√a.w • P.second j) (√a.w • P.third j s))

lemma u1 (j : Fin k) (s : Bool) : UnitBank (P.first j s) :=
  (wave_unit P.ha).mul (tag_iso _)
lemma u2 (j : Fin k) : UnitBank (P.second j) :=
  (wave_unit P.hl).mul (tag_iso _)
lemma u3 (j : Fin k) (s : Bool) : UnitBank (P.third j s) :=
  (wave_unit P.hc).mul (P.iso j s)

lemma unit (j : Fin k) (s : Bool) : UnitBank (P.special a j s) := by
  intro z
  rw [special,ket_cat,trace_fromBlocks,ket_cat,trace_fromBlocks,ket_scale _ _ a.h0,
      ket_scale _ _ a.w0,ket_scale _ _ a.w0,trace_smul,trace_smul,trace_smul,
      P.u1,P.u2,P.u3,Complex.real_smul,Complex.real_smul]
  simpa [add_assoc] using congrArg Complex.ofReal a.total

def meter (g : Fin k → ℝ) : Test (Pair k t) P.Space :=
  joinM (fullTest P.e P.A) (joinM (missTest P.e P.L) (repeatTest (W t) (gammaTest P.G g)))

lemma valid {g : Fin k → ℝ} (h : ∑ i, g i ^ 2 ≤ 1) : IsPOVM (P.meter g) :=
  (full_povm P.e P.ha).joinM ((miss_povm P.e P.hl).joinM
    ((gamma_povm P.hg h).repeatTest (W t)))

lemma meter_ev (g : Fin k → ℝ) (j : Fin k) (s : Bool) (z : W t) (f : Pair k t → ℝ) :
    ev (P.meter g) (ket (P.special a j s) z) f =
    a.h * ev (fullTest P.e P.A) (ket (P.first j s) z) f +
    (a.w * ev (missTest P.e P.L) (ket (P.second j) z) f +
    a.w * ev (repeatTest (W t) (gammaTest P.G g)) (ket (P.third j s) z) f) := by
  rw [meter,special,ket_cat,ev_join,ket_cat,ev_join,ket_scale _ _ a.h0,
    ket_scale _ _ a.w0,ket_scale _ _ a.w0,ev_smul,ev_smul,ev_smul]

lemma pre (g : Fin k → ℝ) (j : Fin k) (s : Bool) (z : W t) (i : Fin k) :
    sgn (P.e.word j s i) * ev (P.meter g) (ket (P.special a j s) z) (pbit i) =
      if i = j then a.h + a.w * g i else a.h + a.w := by
  rw [meter_ev,first,second,third,full_prefix _ P.ha,miss_prefix _ P.hl j s,
      gamma_prefix P.hg (P.iso j s) (P.span j s) (wave_unit P.hc)]
  split_ifs with h
  · rw [h,P.e.self]
    cases s <;> simp; ring
  · cases P.e.word j s i <;> simp; ring

lemma suf (g : Fin k → ℝ) (j : Fin k) (s : Bool) (z : W t) (i : Fin t) :
    sgn (z i) * ev (P.meter g) (ket (P.special a j s) z) (zbit i) =
    a.h * ((good P.A i).card / (P.A.card : ℝ)) +
    a.w * ((good P.L i).card / (P.L.card : ℝ)) := by
  rw [meter_ev,first,second,full_suffix,miss_suffix,gamma_suffix,mul_zero,add_zero,
    mul_add,mul_left_comm (sgn _),mul_left_comm (sgn _) a.w,fourier_bias P.ha,fourier_bias P.hl]

lemma cross {E F : Type} {S T : Part t} (h : Disjoint S T)
    (U : Bank E S) (V : Bank F T) (a b : ℝ) :
    (a • (U * wave S)) * (b • (V * wave T))ᴴ = 0 := by
  rw [conjTranspose_smul,conjTranspose_mul,Matrix.smul_mul,Matrix.mul_smul,
    ← Matrix.mul_assoc,Matrix.mul_assoc U,wave_disj h]
  simp

lemma scaled_avg {E : Type} (M : Bank E (W t)) {a : ℝ} (ha : 0 ≤ a) :
    (√a • M) * (√a • M)ᴴ = a • avg M := by
  rw [conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    Real.mul_self_sqrt ha,avg]

/-- The sum over genuine suffixes dephases all three pairs of summands. -/
lemma dephase (j : Fin k) (s : Bool) : avg (P.special a j s) =
    fromBlocks (a.h • avg (P.first j s)) 0 0 (fromBlocks (a.w • avg (P.second j)) 0 0
      (a.w • (((2:ℝ)^t / P.C.card) • proj P.G j s))) := by
  have e : avg (P.third j s) = ((2:ℝ)^t / P.C.card) • proj P.G j s := by
    rw [third,avg_mul,wave_avg,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,P.span]
  rw [avg,special,conjTranspose_fromRows_eq_fromCols_conjTranspose,fromRows_mul_fromCols,
    conjTranspose_fromRows_eq_fromCols_conjTranspose,fromRows_mul_fromCols,
    Matrix.mul_fromCols,Matrix.fromRows_mul,scaled_avg _ a.h0,scaled_avg _ a.w0,
    scaled_avg _ a.w0,e]
  simp only [first,second,third,cross P.al,cross P.ac,cross P.lc,cross P.al.symm,
    cross P.ac.symm,cross P.lc.symm,fromCols_zero,fromRows_zero]
end Scheme
end C24
end
