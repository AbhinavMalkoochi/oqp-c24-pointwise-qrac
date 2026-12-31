import Frontier.JordanPlane

/-! The repaired rank and angle statement for the two pure bit decoders.
The two displayed isometries have orthogonal ranges summing to the whole
four-dimensional span, so the formula includes the commuting endpoints. -/
open Matrix Real
open scoped ComplexOrder
noncomputable section
namespace C24
namespace Frontier.Jordan
open Allocation PurePair

def Normal (M N : Bin) (T : Bank Vtx Bit) (φ : ℝ) : Prop :=
  observable M*T = T*(cos φ • pauli 2 + sin φ • pauli 0) ∧
  observable N*T = T*(cos φ • pauli 2 - sin φ • pauli 0)

lemma normal {M N : Bin} {E : Op Vtx} {T : Bank Vtx Bit} {φ : ℝ}
    (h : Plane ((1/2:ℝ) • (observable M + observable N))
      ((1/2:ℝ) • (observable M - observable N)) E T φ) :
    Normal M N T φ := by
  have hu := h.sumAxis
  have hv := h.diffAxis
  rw [Matrix.smul_mul,Matrix.add_mul] at hu
  rw [Matrix.smul_mul,Matrix.sub_mul] at hv
  unfold Normal
  rw [Matrix.mul_add,Matrix.mul_sub,← hu,← hv]
  constructor <;> module

structure Planes (M N : Bin) (b : ℝ) (T L : Bank Vtx Bit) (φ ψ : ℝ) : Prop where
  angle : 0 ≤ φ ∧ φ ≤ arccos b ∧ arccos b < arcsin b ∧ arcsin b ≤ ψ ∧ ψ ≤ π/2
  iso₁ : Tᴴ*T=1
  iso₂ : Lᴴ*L=1
  orthogonal : Tᴴ*L=0
  complete : T*Tᴴ + L*Lᴴ = 1
  first : Normal M N T φ
  second : Normal M N L ψ

lemma angle_gap {b : ℝ} (hb : 4/5 < b) (hb' : b ≤ 1) : arccos b < arcsin b := by
  have h : sin (arccos b) < b := by
    rw [sin_arccos,Real.sqrt_lt' (by linarith)]
    nlinarith
  have hl := arcsin_lt_arcsin (neg_one_le_sin _) h hb'
  rw [arcsin_sin (by linarith [arccos_nonneg b,Real.pi_pos])
    (arccos_le_pi_div_two.mpr (by linarith))] at hl
  exact hl

lemma planes {S : Op Vtx} {b : ℝ} (hs : Reduced S ((1-b)/2)) (hb : 4/5 < b) :
    ∃ (M N : Bin) (T L : Bank Vtx Bit) (φ ψ : ℝ),
      IsProjectivePOVM M ∧ IsProjectivePOVM N ∧
      (∀ s, (M s).rank=2) ∧ (∀ s, (N s).rank=2) ∧
      (∀ x, (1+b)/2 ≤ (M (word x 0) * ket S x).trace.re) ∧
      (∀ x, (1+b)/2 ≤ (N (word x 1) * ket S x).trace.re) ∧ Planes M N b T L φ ψ := by
  obtain ⟨M,N,E,F,t,u,hm,hn,hx,hy,h,he⟩ := readouts hs hb
  obtain ⟨T,ht⟩ := block_plane h he.high he.rankHigh
  obtain ⟨L,hl⟩ := block_plane h he.low he.rankLow
  obtain ⟨g⟩ := hs.input.gram
  have hg := strict_overlap g (by linarith)
  have hrm := sharp_rank hs.norm hg hm (i:=0)
    (fun x => lt_of_lt_of_le (by linarith : (9:ℝ)/10 < (1+b)/2) (hx x))
  have hrn := sharp_rank hs.norm hg hn (i:=1)
    (fun x => lt_of_lt_of_le (by linarith : (9:ℝ)/10 < (1+b)/2) (hy x))
  refine ⟨M,N,T,L,arccos (√t),arccos (√u),hm,hn,hrm,hrn,hx,hy,
    ?_,ht.iso,hl.iso,?_,?_,normal ht,normal hl⟩
  · have hi : arccos (√u) ≤ π/2 := arccos_le_pi_div_two.mpr (sqrt_nonneg _)
    refine ⟨arccos_nonneg _,arccos_le_arccos (le_sqrt_of_sq_le he.range.1),
      angle_gap hb (by nlinarith only [he.range.1,he.high.mem.2,hb]),?_,hi⟩
    have hu : b ≤ sin (arccos (√u)) := by
      rw [sin_arccos,Real.sq_sqrt he.low.mem.1]
      exact le_sqrt_of_sq_le he.range.2
    exact (arcsin_le_arcsin hu).trans_eq (arcsin_sin
      (by linarith [Real.pi_pos,arccos_nonneg (√u)]) hi)
  · have ho : Tᴴ*(E*F)*L=0 := by rw [he.orth,Matrix.mul_zero,Matrix.zero_mul]
    rw [← ht.range,← hl.range,← Matrix.mul_assoc Tᴴ (T*Tᴴ) (L*Lᴴ),
      ← Matrix.mul_assoc Tᴴ T Tᴴ,ht.iso,Matrix.one_mul,
      Matrix.mul_assoc Tᴴ (L*Lᴴ) L,Matrix.mul_assoc L Lᴴ L,hl.iso,Matrix.mul_one] at ho
    exact ho
  · rw [ht.range,hl.range,he.total]

end Frontier.Jordan

open Frontier.Allocation Frontier.PurePair Frontier.Jordan in
theorem n2_pure_jordan_reduction (m : ℕ) (b : ℝ) (hb : 4/5 < b)
    (ρ : W 2 → Op (W m)) (hρ : IsPureQRAC 2 m ((1+b)/2) ρ) :
    ∃ (V : Bank (W m) Vtx) (S : Op Vtx) (M N : Bin) (T L : Bank Vtx Bit) (φ ψ : ℝ),
      Vᴴ*V=1 ∧ IsUnit S ∧ (∀ x, ρ (word x) = ket (V*S) x) ∧
      IsProjectivePOVM M ∧ IsProjectivePOVM N ∧
      (∀ s, (M s).rank=2) ∧ (∀ s, (N s).rank=2) ∧
      (∀ x, (1+b)/2 ≤ (M (word x 0) * ket S x).trace.re) ∧
      (∀ x, (1+b)/2 ≤ (N (word x 1) * ket S x).trace.re) ∧ Planes M N b T L φ ψ := by
  obtain ⟨V,S,hv,hx,hs⟩ := n2_rank_two_reduction m b hb ρ hρ
  obtain ⟨M,N,T,L,φ,ψ,h⟩ := planes hs hb
  exact ⟨V,S,M,N,T,L,φ,ψ,hv,hs.invertible,hx,h⟩

end C24
end

