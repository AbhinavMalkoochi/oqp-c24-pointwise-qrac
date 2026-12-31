import Frontier.Mixed

/-! Common single-bit building blocks for the endpoint constructions. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24.Frontier

variable {k : ℕ} {D E : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  {G : Fin k → Op D}
def det (D : Type) [DecidableEq D] (s : Bool) : Test Bool D :=
  fun b => if s=b then 1 else 0

lemma det_pvm (D : Type) [Fintype D] [DecidableEq D] (s : Bool) :
    IsProjectivePOVM (det D s) := const_projective s

lemma det_ev {R : Op D} (ht : R.trace = 1) (s : Bool) :
    ev (det D s) R sgn = sgn s := by
  cases s <;> simp [ev_sum,det,ht]

lemma flags_ev (M : E → Test Bool D) (j : E) (R : Op D) :
    ev (flags M) (liftR (tag j) R) sgn = ev (M j) R sgn := by
  rw [liftR,← ev_pull,flags_pull]

omit [DecidableEq E] in
lemma density.lift {R : Op D} {U : Bank E D} (h : density R) (hi : Uᴴ * U = 1) :
    density (liftR U R) := by
  exact ⟨h.1.mul_mul_conjTranspose_same U,(trace_lift hi _).trans h.2⟩

lemma proj_trace (hG : IsClifford G) (i : Fin k) (s : Bool) :
    (proj G i s).trace = (1/2:ℂ) * (Fintype.card D) := by
  rw [proj,trace_smul,trace_add,trace_one,trace_smul,hG.trace_eq_zero]
  simp [Complex.real_smul]

lemma proj_ev (hG : IsClifford G) (i j : Fin k) (s : Bool) :
    ev (proj G i) (proj G j s) sgn =
      (Fintype.card D:ℝ)/2 * (if i=j then sgn s else 0) := by
  have he : proj G j s = (1/2:ℝ) • bloch G (Pi.single j (sgn s)) := by
    simp [proj,bloch,Pi.single_apply,ite_smul]
  rw [he,ev_smul,ev,proj_pay,hG.bloch_moment,Pi.single_apply]
  split <;> ring

lemma proj_density (i : Fin 3) (s : Bool) : density (proj pauli i s) :=
  ⟨(pauli_clifford.proj_pvm i).1.posSemidef s,by rw [proj_trace pauli_clifford]; norm_num⟩

lemma pauli_ev (i j : Fin 3) (s : Bool) :
    ev (proj pauli i) (proj pauli j s) sgn = if i=j then sgn s else 0 := by
  rw [proj_ev pauli_clifford,Fintype.card_fin]
  norm_num

structure Coin (P : Prop) (D : Type) [Fintype D] [DecidableEq D] where
  R : Op D
  M : Test Bool D
  den : density R
  valid : IsPOVM M
  sharp : P → IsProjectivePOVM M
  fair : ev M R sgn = 0

def smallCoin : Coin False Unit where
  R := 1
  M := fun _ => (1/2:ℝ) • (1:Op Unit)
  den := ⟨PosSemidef.one,by simp⟩
  valid := ⟨fun _ => PosSemidef.one.smul (by norm_num),by rw [Fintype.sum_bool]; module⟩
  sharp := False.elim
  fair := by simp [ev_sum]

def sharpCoin : Coin True (Fin 2) where
  R := proj pauli 0 false
  M := proj pauli 1
  den := proj_density _ _
  valid := (pauli_clifford.proj_pvm 1).1
  sharp := fun _ => pauli_clifford.proj_pvm 1
  fair := by rw [pauli_ev]; norm_num

variable {P : Prop}
namespace Coin
variable (C : Coin P D) (d : E → Fin k) (q : E → W k)

def flagState (e : E) := liftR (tag e) C.R
def flagTest (i : Fin k) (e : E) : Test Bool D :=
  if i=d e then C.M else det D (q e i)

lemma flag_sep {I : Type} (x : I → W k) (f : I → E)
    (ho : ∀ u i, i ≠ d (f u) → x u i = q (f u) i) :
    Sep P x (C.flagState ∘ f) (fun u i => if i=d (f u) then 0 else 1) := by
  have hM (i e) : IsPOVM (C.flagTest d q i e) := by
    unfold flagTest
    split
    · exact C.valid
    · exact (det_pvm _ _).1
  refine ⟨fun _ => C.den.lift (tag_iso _),fun i =>
    ⟨_,flags_povm (hM i),fun h => IsProjectivePOVM.flags ?_,fun u => ?_⟩⟩
  · intro e
    unfold flagTest
    split
    · exact C.sharp h
    · exact det_pvm _ _
  · rw [Function.comp_apply,flagState,flags_ev,flagTest]
    split
    · rw [C.fair,mul_zero]
    · next h => rw [det_ev C.den.2,ho u i h,sgn_mul_self]

end Coin

def axisState (G : Fin k → Op D) (i : Fin k) (s : Bool) :=
  (2/(Fintype.card D:ℝ)) • proj G i s

lemma axis_den [Nonempty D] (hG : IsClifford G) (i : Fin k) (s : Bool) :
    density (axisState G i s) := by
  refine ⟨((hG.proj_pvm i).1.posSemidef s).smul (by positivity),?_⟩
  rw [axisState,trace_smul,proj_trace hG,Complex.real_smul]
  push_cast
  have h : (Fintype.card D:ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

lemma axis_ev [Nonempty D] (hG : IsClifford G) (i j : Fin k) (s : Bool) :
    ev (proj G i) (axisState G j s) sgn = if i=j then sgn s else 0 := by
  rw [axisState,ev_smul,proj_ev hG,← mul_assoc]
  have h : (2:ℝ)/Fintype.card D * (Fintype.card D/2) = 1 := by field_simp
  rw [h,one_mul]

end C24.Frontier
end
