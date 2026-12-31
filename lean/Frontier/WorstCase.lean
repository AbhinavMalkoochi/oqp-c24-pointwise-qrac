import Frontier.DirectBit
import Frontier.Slope

/-! A precise worst-case error over every finite qubit memory. The outer
supremum need not be attained. Each fixed encoding has a best POVM. -/
open Matrix Finset
open scoped ComplexOrder Matrix.Norms.L2Operator
noncomputable section
namespace C24
open Frontier
variable {n m : ℕ} {ε δ t : ℝ}

def errorObstruction (n : ℕ) (ε t : ℝ) : Prop :=
  ∃ (m : ℕ) (ρ : W n → Op (W m)), IsQRAC n m (1-ε) ρ ∧
    ∀ Q, IsPOVM Q → ∃ x i, t ≤ bitError Q ρ x i

def worstError (n : ℕ) (ε : ℝ) : ℝ := sSup {t | errorObstruction n ε t}

namespace Frontier.Noise

lemma best_measurement (hn : 0 < n) {ρ : W n → Op (W m)}
    (hρ : IsQRAC n m (1-ε) ρ) :
    ∃ a : ℝ, errorObstruction n ε a ∧ ∃ Q, IsPOVM Q ∧ ∀ x i, bitError Q ρ x i ≤ a := by
  let : NeZero n := ⟨hn.ne'⟩
  let f (z : W n × Fin n) (Q : Test (W n) (W m)) := (1-pairScore ρ Q z)/2
  have hf (z) : Continuous (f z) := by
    have hc := (continuous_apply z).comp (pairScore ρ).continuous_of_finiteDimensional
    exact (continuous_const.sub hc).div_const _
  let F := univ.sup' univ_nonempty f
  have hc : Continuous F := Continuous.finset_sup' univ_nonempty (fun z _ => hf z)
  obtain ⟨Q,hQ,hmin⟩ := povm_compact.exists_isMinOn ⟨_,fair_povm⟩ hc.continuousOn
  have he (z) (M : Test (W n) (W m)) (hM : IsPOVM M) :
      f z M = bitError M ρ z.1 z.2 := by
    change (1-score z.1 z.2 M (ρ z.1))/2 = _
    rw [score_bias hM (hρ.density _).2,bias]
    ring
  refine ⟨F Q,⟨m,ρ,hρ,fun M hM => ?_⟩,Q,hQ,fun x i => ?_⟩
  · obtain ⟨z,_,hz⟩ := exists_mem_eq_sup' univ_nonempty (fun z => f z M)
    have h : F Q ≤ F M := hmin hM
    rw [show F M = _ from Finset.sup'_apply univ_nonempty f M,hz,he z M hM] at h
    exact ⟨z.1,z.2,h⟩
  · have h : f (x,i) Q ≤ F Q := (le_sup' f (mem_univ (x,i))) Q
    rwa [he _ _ hQ] at h

lemma nonempty (hn : 0 < n) (he : 0 ≤ ε) : errorObstruction n ε 0 := by
  have hd (x : W n) : density (compBasis (W n) x) := density_of_pure (basis_state x)
  refine ⟨n,compBasis (W n),⟨hd,fun i => ?_⟩,fun Q hQ => ?_⟩
  · let f := fun y : W n => y i
    exact ⟨_,(basisBit_projective f).1,fun x =>
      (sub_le_self _ he).trans_eq (basis_exact f x).symm⟩
  · exact ⟨default,⟨0,hn⟩,bitError_nonneg hQ _ (hd _).1 _⟩

lemma fair_bound (h : errorObstruction n ε t) : t ≤ 1/2 := by
  obtain ⟨m,ρ,hρ,hm⟩ := h
  obtain ⟨x,i,hi⟩ := hm _ fair_povm
  have he := score_bias (R := ρ) fair_povm (hρ.density x).2 i
  rw [score,ev,fair_bit,Matrix.zero_mul,trace_zero,Complex.zero_re,mul_zero,bias] at he
  linarith only [he,hi]

lemma bounded (n : ℕ) (ε : ℝ) : BddAbove {t | errorObstruction n ε t} :=
  ⟨1/2,fun _ h => fair_bound h⟩

lemma lower (h : errorObstruction n ε t) : t ≤ worstError n ε := le_csSup (bounded n ε) h

lemma range (hn : 0 < n) (he : 0 ≤ ε) : 0 ≤ worstError n ε ∧ worstError n ε ≤ 1/2 :=
  ⟨lower (nonempty hn he),csSup_le ⟨0,nonempty hn he⟩ (fun _ h => fair_bound h)⟩

end Frontier.Noise

open Frontier.Noise in
theorem worstError_le_iff (hn : 0 < n) (he : 0 ≤ ε) :
    worstError n ε ≤ t ↔ ∀ (m : ℕ) ρ, IsQRAC n m (1-ε) ρ →
      ∃ Q, IsPOVM Q ∧ ∀ x i, bitError Q ρ x i ≤ t := by
  constructor
  · intro h m ρ hρ
    obtain ⟨a,ha,Q,hQ,hq⟩ := best_measurement hn hρ
    exact ⟨Q,hQ,fun x i => (hq x i).trans ((Noise.lower ha).trans h)⟩
  · intro h
    apply csSup_le ⟨0,nonempty hn he⟩
    rintro a ⟨m,ρ,hρ,hm⟩
    obtain ⟨Q,hQ,hq⟩ := h m ρ hρ
    obtain ⟨x,i,hi⟩ := hm Q hQ
    exact hi.trans (hq x i)

theorem worstError_direct (hn : 0 < n) (he : 0 ≤ ε) (he' : ε ≤ 1/2) :
    worstError n ε ≤ ((n:ℝ)+2*√((n:ℝ)-1))*ε := by
  rw [worstError_le_iff hn he]
  intro m ρ hρ
  by_cases h : n=1
  · subst n
    simpa using one_bit_error m (1-ε) ρ hρ
  simpa only [sub_sub_cancel] using
    direct_bit_error_upper_bound n m (by omega) _ (by linarith) (by linarith) ρ hρ

theorem worstError_mono (hn : 0 < n) (he : 0 ≤ ε) (hd : ε ≤ δ) :
    worstError n ε ≤ worstError n δ := by
  rw [worstError_le_iff hn he]
  intro m ρ hρ
  apply (worstError_le_iff hn (he.trans hd)).mp le_rfl m ρ
  refine ⟨hρ.density,fun i => ?_⟩
  obtain ⟨M,hM,hx⟩ := hρ.decodable i
  exact ⟨M,hM,fun x => (sub_le_sub_left hd _).trans (hx x)⟩

end C24
end
