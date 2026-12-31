import Frontier.JordanRank

/-! Two distinct blocks are forced by the success on equal and opposite
bit pairs. Each has dimension two and their sum is the identity. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24.Frontier.Jordan
open Allocation PurePair

variable {U V R S : Op Vtx} {b : ℝ}

lemma peak (h : U.IsHermitian) (hr : R.PosSemidef) (hR : R.trace=1)
    (hb : 0 ≤ b) (hu : b ≤ (U*R).trace.re)
    {s : Finset ℝ} {E : ℝ → Op Vtx} (hs : ∑ t ∈ s, E t=1)
    (he : ∀ t ∈ s, (E t).PosSemidef) (f : ℝ → ℝ)
    (hv : ∀ t ∈ s, U*U*E t = f t • E t) :
    ∃ t ∈ s, b^2 ≤ f t ∧ E t ≠ 0 := by
  have h1 : b^2 ≤ (U*U*R).trace.re := by
    have hl := trace_mul_nonneg (hermSquare (h.sub (hermScale isHermitian_one b))) hr
    simp only [sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.one_mul,
      trace_sub,trace_smul,hR,Complex.sub_re,Complex.smul_re,Complex.one_re,smul_eq_mul] at hl
    linarith only [hl,mul_le_mul_of_nonneg_left hu hb]
  let a := fun t => (E t * R).trace.re
  have h0 : ∑ t ∈ s, a t = 1 := by
    unfold a
    rw [← Complex.re_sum,← trace_sum,← Finset.sum_mul,hs,Matrix.one_mul,hR,Complex.one_re]
  have h2 : ∑ t ∈ s, f t*a t = (U*U*R).trace.re := by
    have hi : ∑ t ∈ s, f t • E t = U*U := by
      rw [sum_congr rfl (fun t ht => (hv t ht).symm),← Finset.mul_sum,hs,Matrix.mul_one]
    conv_rhs => rw [← hi,Finset.sum_mul,trace_sum,Complex.re_sum]
    exact sum_congr rfl (fun t _ => by
      rw [Matrix.smul_mul,trace_smul,Complex.smul_re,smul_eq_mul])
  by_contra! bad
  have hl (t) (ht : t ∈ s) : f t * a t ≤ b^2 * a t := by
    rcases le_total (f t) (b^2) with h|h
    · exact mul_le_mul_of_nonneg_right h (trace_mul_nonneg (he t ht) hr)
    · simp [a,bad t ht h]
  have hm : ∑ t ∈ s, f t*a t = ∑ t ∈ s, b^2*a t := by
    apply le_antisymm (sum_le_sum hl)
    rw [h2,← Finset.mul_sum,h0,mul_one]
    exact h1
  have hz : ∑ t ∈ s, a t = 0 := by
    apply sum_eq_zero
    intro t ht
    by_contra hh
    have hi := mul_right_cancel₀ hh ((sum_eq_sum_iff_of_le hl).mp hm t ht)
    exact hh (by simp [a,bad t ht hi.ge])
  linarith only [h0,hz]

structure Split (U V E F : Op Vtx) (t u b : ℝ) : Prop where
  high : Block U V E t
  low : Block U V F u
  range : b^2 ≤ t ∧ b^2 ≤ 1-u
  orth : E*F=0
  total : E+F=1
  rankHigh : E.rank=2
  rankLow : F.rank=2

lemma decompose (h : Balanced U V) (hb : 4/5 < b)
    (hu : ∃ R : Op Vtx, R.PosSemidef ∧ R.trace=1 ∧ b ≤ (U*R).trace.re)
    (hv : ∃ R : Op Vtx, R.PosSemidef ∧ R.trace=1 ∧ b ≤ (V*R).trace.re) :
    ∃ E F t u, Split U V E F t u b := by
  obtain ⟨s,P,hs,hp,ho⟩ := blocks h
  have he (t) (ht : t ∈ s) := psd_of_projection (hp t ht).herm (hp t ht).idem
  obtain ⟨R,hr,hR,hi⟩ := hu
  obtain ⟨T,ht,hT,hj⟩ := hv
  obtain ⟨r,hr',hi',hn⟩ := peak h.hermU hr hR (by linarith) hi hs he id
    (fun t h => (hp t h).axisU)
  obtain ⟨t,ht',hj',hm⟩ := peak h.hermV ht hT (by linarith) hj hs he (fun a => 1-a)
    (fun a h => (hp a h).axisV)
  change b^2 ≤ r at hi'
  have hne : r ≠ t := by nlinarith
  obtain ⟨h₁,h₂,h₃⟩ := exhaust h (hp _ hr') (hp _ ht') hn hm (ho r t hne)
  exact ⟨P r,P t,r,t,hp _ hr',hp _ ht',⟨hi',hj'⟩,ho _ _ hne,h₁,h₂,h₃⟩

lemma readouts (hs : Reduced S ((1-b)/2)) (hb : 4/5 < b) :
    ∃ (M N : Bin) (E F : Op Vtx) (t u : ℝ),
      IsProjectivePOVM M ∧ IsProjectivePOVM N ∧
      (∀ x, (1+b)/2 ≤ (M (word x 0) * ket S x).trace.re) ∧
      (∀ x, (1+b)/2 ≤ (N (word x 1) * ket S x).trace.re) ∧
      let U := (1/2:ℝ) • (observable M + observable N)
      let V := (1/2:ℝ) • (observable M - observable N)
      Balanced U V ∧ Split U V E F t u b := by
  obtain ⟨M,hm,hmm,hx⟩ := hs.projective 0
  obtain ⟨N,hn,hnn,hy⟩ := hs.projective 1
  let U := (1/2:ℝ) • (observable M + observable N)
  let V := (1/2:ℝ) • (observable M - observable N)
  have h := balanced hm hn hmm hnn
  change Balanced U V at h
  have ht (x) : (ket S x).trace=1 := (ket_norm S x).trans (hs.norm x)
  have hi (x) := binary_score hm.1 (ht x) (word x 0)
  have hj (x) := binary_score hn.1 (ht x) (word x 1)
  have hu : b ≤ (U*ket S 0).trace.re := by
    unfold U
    rw [Matrix.smul_mul,add_mul,trace_smul,trace_add,Complex.smul_re,
      Complex.add_re,smul_eq_mul,observable_ev,observable_ev]
    have h0 : word 0 0=false := rfl
    have h1 : word 0 1=false := rfl
    have h2 := hi 0
    have h3 := hj 0
    rw [h0,sgn_false] at h2
    rw [h1,sgn_false] at h3
    have h4 := hx 0
    have h5 := hy 0
    rw [h0] at h4
    rw [h1] at h5
    linarith only [h2,h3,h4,h5]
  have hv : b ≤ (V*ket S 1).trace.re := by
    unfold V
    rw [Matrix.smul_mul,sub_mul,trace_smul,trace_sub,Complex.smul_re,Complex.sub_re,
      smul_eq_mul,observable_ev,observable_ev]
    have h0 : word 1 0=false := rfl
    have h1 : word 1 1=true := rfl
    have h2 := hi 1
    have h3 := hj 1
    rw [h0,sgn_false] at h2
    rw [h1,sgn_true] at h3
    have h4 := hx 1
    have h5 := hy 1
    rw [h0] at h4
    rw [h1] at h5
    linarith only [h2,h3,h4,h5]
  obtain ⟨E,F,t,u,hd⟩ := decompose h hb ⟨_,ket_psd _ _,ht _,hu⟩ ⟨_,ket_psd _ _,ht _,hv⟩
  rw [show (1+b)/2=1-(1-b)/2 by ring]
  exact ⟨M,N,E,F,t,u,hm,hn,hx,hy,h,hd⟩

end C24.Frontier.Jordan
end

