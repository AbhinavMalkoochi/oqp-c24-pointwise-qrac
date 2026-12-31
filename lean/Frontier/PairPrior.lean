import Wave2.Universal

/-! A prior on word-coordinate pairs allows a single separation argument
for the pointwise estimates. The weights need not sum to one. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24.Frontier
variable {n : ℕ} {D : Type} [Fintype D] [DecidableEq D]

def pairScore (R : W n → Op D) : Test (W n) D →ₗ[ℝ] (W n × Fin n → ℝ) where
  toFun M xi := score xi.1 xi.2 M (R xi.1)
  map_add' M N := by
    funext xi
    simp only [Pi.add_apply,score,ev_sum,add_mul,trace_add,Complex.add_re,
      mul_add,sum_add_distrib]
  map_smul' a M := by
    funext xi
    simp only [Pi.smul_apply,score,ev_sum,Matrix.smul_mul,trace_smul,Complex.smul_re,
      smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact sum_congr rfl fun _ _ => by ring

lemma minimax_pairs (R : W n → Op D) (b : ℝ)
    (h : ∀ w : W n → Fin n → ℝ, (∀ x i, 0 ≤ w x i) →
      ∃ M, IsPOVM M ∧ (∑ x, ∑ i, w x i)*b ≤ ∑ x, ∑ i, w x i*score x i M (R x)) :
    ∃ M, IsPOVM M ∧ ∀ x i, b ≤ score x i M (R x) := by
  have hh (w : W n × Fin n → ℝ) (hw : ∀ z, 0 ≤ w z) :
      ∃ M, IsPOVM M ∧ ∑ z, w z*b ≤ ∑ z, w z*pairScore R M z := by
    obtain ⟨M,hM,he⟩ := h (fun x i => w (x,i)) (fun _ _ => hw _)
    refine ⟨M,hM,?_⟩
    rw [← Finset.sum_mul,Fintype.sum_prod_type,Fintype.sum_prod_type]
    exact he
  obtain ⟨M,hM,hm⟩ := povm_minimax (pairScore R) (fun _ => b) hh
  exact ⟨M,hM,fun x i => hm (x,i)⟩

lemma from_dilation {m : ℕ} {ρ : W n → Op (W m)} {p b : ℝ} (hρ : IsQRAC n m p ρ)
    (h : ∀ {E : Type} [Fintype E] [DecidableEq E] {A : Fin n → Op E} {R : W n → Op E},
      Reflections A R (2*p-1) → ∃ Q, IsPOVM Q ∧ ∀ x i, b ≤ score x i Q (R x)) :
    ∃ Q, IsPOVM Q ∧ ∀ x i, b ≤ bias Q ρ x i := by
  obtain ⟨A,hA⟩ := hρ.reflections
  obtain ⟨M,hM,hm⟩ := h hA
  let U := inc (Sum.inl : W m → W m ⊕ W m)
  have hu : Uᴴ * U = 1 := inc_iso Sum.inl_injective
  refine ⟨_,hM.pull hu,fun x i => ?_⟩
  rw [← score_bias (hM.pull hu) (hρ.density x).2,← score_lift]
  exact hm x i

end C24.Frontier
end
