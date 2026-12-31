import Frontier.SharpFamily

/-! Optimality of eight in the weighted binary variance inequality, even
for a single qubit, an invertible sum and a projective separate decoder. -/
open Matrix
open scoped ComplexOrder
noncomputable section
namespace C24
open Frontier

namespace Frontier.SharpFamily
variable {c δ : ℝ}

lemma parameters (hc : c < 8) (hd : 0 < δ) :
    ∃ u v x z : ℝ, 0 < u ∧ 0 < v ∧ u^2+v^2=1 ∧ x^2+z^2=1 ∧
    0 < x^2*(1+2*u*v)/2 ∧ x^2*(1+2*u*v)/2 < δ ∧
    c * (x^2*(1+2*u*v)/2) < 4*x^2 := by
  let k := max 0 c
  have hk : k < 8 := max_lt (by norm_num) hc
  have hk0 : 0 ≤ k := le_max_left _ _
  let v := (8-k)/32
  let u := √(1-v^2)
  let x := min (1/2) (δ/2)
  let z := √(1-x^2)
  have hv : 0 < v := by unfold v; linarith
  have hv' : v ≤ 1/4 := by unfold v; linarith
  have hu : 0 < u := Real.sqrt_pos.mpr (by nlinarith)
  have hn : u^2+v^2=1 := by rw [show u = _ from rfl,Real.sq_sqrt (by nlinarith)]; ring
  have hx : 0 < x := by unfold x; positivity
  have hx' : x ≤ 1/2 := min_le_left _ _
  have hx'' : x ≤ δ/2 := min_le_right _ _
  have hz : x^2+z^2=1 := by rw [show z = _ from rfl,Real.sq_sqrt (by nlinarith)]; ring
  have huv : 1+2*u*v ≤ 2 := by nlinarith only [sq_nonneg (u-v),hn]
  refine ⟨u,v,x,z,hu,hv,hn,hz,by positivity,?_,?_⟩
  · have h := mul_le_mul_of_nonneg_left huv (sq_nonneg x)
    linarith only [h,mul_le_mul_of_nonneg_right hx' hx.le,hx'',hd]
  · have hu' : u ≤ 1 := by nlinarith only [hn,sq_nonneg v]
    have hkv : k*(u*v) ≤ 8*v :=
      mul_le_mul hk.le (mul_le_of_le_one_left hv.le hu') (by positivity) (by norm_num)
    have he : c*(1+2*u*v) < 8 := by
      have h := mul_le_mul_of_nonneg_right (show c ≤ k from le_max_right _ _)
        (by positivity : 0 ≤ 1+2*u*v)
      linarith only [h,hkv,hk,show v=(8-k)/32 from rfl]
    linarith only [mul_lt_mul_of_pos_left he (by positivity : 0 < x^2)]

end Frontier.SharpFamily

/-- Every smaller constant fails at arbitrarily small positive binary error.
Here the Moore–Penrose inverse is an ordinary inverse. -/
theorem sharp_pgm_variance_examples (c δ : ℝ) (hc : c < 8) (hd : 0 < δ) :
    ∃ P Q H C A : Op (Fin 2), P.PosSemidef ∧ Q.PosSemidef ∧ (P+Q).trace=1 ∧
      H.PosSemidef ∧ H*H=P+Q ∧ MoorePenrose H C ∧ H*C=1 ∧ A.IsHermitian ∧
      (1+A).PosSemidef ∧ (1-A).PosSemidef ∧ A*A=1 ∧
      let e := (1 - (A*(P-Q)).trace.re)/2
      0 < e ∧ e < δ ∧ c*e < ((P+Q)*(A-C*(P-Q)*C)^2).trace.re := by
  obtain ⟨u,v,x,z,hu,hv,hn,hx,h1,h2,h3⟩ := SharpFamily.parameters hc hd
  obtain ⟨P,Q,H,C,A,hp,hq,ht,hh,hs,hm,hi,ha,hl,hr,ha',he,h⟩ :=
    SharpFamily.family hu hv hn hx
  refine ⟨P,Q,H,C,A,hp,hq,ht,hh,hs,hm,hi,ha,hl,hr,ha',?_⟩
  dsimp only
  rw [he,h]
  exact ⟨h1,h2,h3⟩

/-- Optimal constant in the normalized binary lemma, already in dimension two. -/
theorem sharp_pgm_variance_constant (δ : ℝ) (hd : 0 < δ) :
    IsLeast {c : ℝ | ∀ P Q H C A : Op (Fin 2), P.PosSemidef → Q.PosSemidef →
      (P+Q).trace=1 → H.PosSemidef → H*H=P+Q → MoorePenrose H C → A.IsHermitian →
      (1+A).PosSemidef → (1-A).PosSemidef →
      let e := (1 - (A*(P-Q)).trace.re)/2
      0 < e → e < δ → ((P+Q)*(A-C*(P-Q)*C)^2).trace.re ≤ c*e} 8 := by
  refine ⟨fun P Q H C A hp hq ht hh hs hm ha hl hr _ _ =>
    sharp_pgm_binary_variance hp hq ht hh hs hm ha hl hr,?_⟩
  intro c h
  by_contra! hc
  obtain ⟨P,Q,H,C,A,hp,hq,ht,hh,hs,hm,_,ha,hl,hr,_,he,he',hbad⟩ :=
    sharp_pgm_variance_examples c δ hc hd
  exact hbad.not_ge (h P Q H C A hp hq ht hh hs hm ha hl hr he he')

end C24
end
