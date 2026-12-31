module

public import Mathlib

/- Definitions reproduced from Kuprel/oqm-c24, Challenge.lean, Apache 2.0. -/
open Matrix
open scoped ComplexOrder

@[expose] public noncomputable section

namespace C24

/-- A measurement (POVM) with outcomes in `ι`: positive semidefinite effects that sum to one. -/
structure IsPOVM {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n] (M : ι → Matrix n n ℂ) :
    Prop where
  posSemidef : ∀ y, (M y).PosSemidef
  sum_eq_one : ∑ y, M y = 1

/-- `ρ` is an `(n, m, p)` quantum random access code: each word `x` of `n` bits is encoded in a
density operator `ρ x` on `m` qubits, and for each `i` some two-outcome measurement recovers `x i`
with probability at least `p` on every `x`. -/
structure IsQRAC (n m : ℕ) (p : ℝ)
    (ρ : (Fin n → Bool) → Matrix (Fin m → Bool) (Fin m → Bool) ℂ) : Prop where
  density : ∀ x, (ρ x).PosSemidef ∧ (ρ x).trace = 1
  decodable : ∀ i, ∃ M : Bool → Matrix (Fin m → Bool) (Fin m → Bool) ℂ,
    IsPOVM M ∧ ∀ x, p ≤ (M (x i) * ρ x).trace.re

/-- The probability that the measurement `Q` of a whole word gets bit `i` wrong on input `x`:
the sum of `Tr(Q_y ρ_x)` over the words `y` with `y i ≠ x i`. -/
def bitError {n : ℕ} {d : Type*} [Fintype d] (Q ρ : (Fin n → Bool) → Matrix d d ℂ)
    (x : Fin n → Bool) (i : Fin n) : ℝ :=
  ∑ y, if y i ≠ x i then (Q y * ρ x).trace.re else 0

/-- The bias `b_{xi}(Q) = 1 - 2 L_{xi}(Q)` of the word measurement `Q` at bit `i` of the word `x`,
where `L_{xi}(Q) = bitError Q ρ x i` is the probability of getting that bit wrong (Rødgaard,
Section 1: "Its error and bias are `L_{xi}(Q) = ∑_{y : y_i ≠ x_i} tr(Q_y ρ_x)`,
`b_{xi}(Q) = 1 - 2 L_{xi}(Q)`"). -/
def bias {n : ℕ} {d : Type*} [Fintype d] (Q ρ : (Fin n → Bool) → Matrix d d ℂ)
    (x : Fin n → Bool) (i : Fin n) : ℝ :=
  1 - 2 * bitError Q ρ x i

/-- Conjecture 1 of Lin and de Wolf at fixed `n`, `m` and `p`: every `(n, m, p)` code has a single
word measurement whose error is at most `2p(1-p)` at every bit of every word. `PointwiseConjecture`
of `C24.Defs` is this statement for all `n`, `m` and all `p ≥ 1/2`
(`C24.pointwiseConjecture_iff`). -/
def PointwiseConjectureAt (n m : ℕ) (p : ℝ) : Prop :=
  ∀ ρ : (Fin n → Bool) → Matrix (Fin m → Bool) (Fin m → Bool) ℂ, IsQRAC n m p ρ →
    ∃ Q : (Fin n → Bool) → Matrix (Fin m → Bool) (Fin m → Bool) ℂ,
      IsPOVM Q ∧ ∀ x i, bitError Q ρ x i ≤ 2 * p * (1 - p)

/-- A normalized vector, with the receiver obtaining its entire rank-one state. -/
def IsPureState {m : ℕ} (ρ : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) : Prop :=
  ∃ ψ : (Fin m → Bool) → ℂ, (∑ a, ‖ψ a‖ ^ 2 = 1) ∧
    ρ = Matrix.of (fun a b => ψ a * star (ψ b))

structure IsPureQRAC (n m : ℕ) (p : ℝ)
    (ρ : (Fin n → Bool) → Matrix (Fin m → Bool) (Fin m → Bool) ℂ) : Prop where
  pure : ∀ x, IsPureState (ρ x)
  decodable : ∀ i, ∃ M : Bool → Matrix (Fin m → Bool) (Fin m → Bool) ℂ,
    IsPOVM M ∧ ∀ x, p ≤ (M (x i) * ρ x).trace.re

def PurePointwiseConjectureAt (n m : ℕ) (p : ℝ) : Prop :=
  ∀ ρ : (Fin n → Bool) → Matrix (Fin m → Bool) (Fin m → Bool) ℂ, IsPureQRAC n m p ρ →
    ∃ Q : (Fin n → Bool) → Matrix (Fin m → Bool) (Fin m → Bool) ℂ,
      IsPOVM Q ∧ ∀ x i, bitError Q ρ x i ≤ 2 * p * (1 - p)

theorem pure_trace {D : Type} [Fintype D] (v : D → ℂ) :
    (vecMulVec v (star v)).trace = ((∑ a, ‖v a‖ ^ 2 : ℝ) : ℂ) := by
  simp only [trace, diag_apply, vecMulVec_apply, Pi.star_apply, Complex.star_def,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_sum]

theorem IsPureState.density {m : ℕ} {ρ : Matrix (Fin m → Bool) (Fin m → Bool) ℂ}
    (h : IsPureState ρ) : ρ.PosSemidef ∧ ρ.trace = 1 := by
  obtain ⟨v, hv, rfl⟩ := h
  exact ⟨posSemidef_vecMulVec_self_star v, (pure_trace v).trans (by rw [hv, Complex.ofReal_one])⟩

theorem IsPureQRAC.isQRAC {n m : ℕ} {p : ℝ}
    {ρ : (Fin n → Bool) → Matrix (Fin m → Bool) (Fin m → Bool) ℂ}
    (h : IsPureQRAC n m p ρ) : IsQRAC n m p ρ :=
  ⟨fun x => (h.pure x).density, h.decodable⟩

theorem PointwiseConjectureAt.pure {n m : ℕ} {p : ℝ}
    (h : PointwiseConjectureAt n m p) : PurePointwiseConjectureAt n m p :=
  fun ρ hρ => h ρ hρ.isQRAC

end C24
