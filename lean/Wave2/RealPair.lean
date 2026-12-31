import Wave2.Vector

/-! The real part of the Hermitian inner product, in coordinates. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24

variable {D E I : Type} [Fintype D] [Fintype E]

def pair (u v : D → ℂ) : ℝ := (star u ⬝ᵥ v).re
def sizeSq (v : D → ℂ) := pair v v

lemma pair_swap (u v : D → ℂ) : pair u v = pair v u := by
  rw [pair,pair,Matrix.star_dotProduct,Complex.star_def,Complex.conj_re]

lemma pair_add (u v w : D → ℂ) : pair u (v+w) = pair u v + pair u w := by
  rw [pair,pair,pair,dotProduct_add,Complex.add_re]

lemma add_pair (u v w : D → ℂ) : pair (v+w) u = pair v u + pair w u := by
  rw [pair_swap,pair_add,pair_swap u v,pair_swap u w]

lemma pair_sub (u v w : D → ℂ) : pair u (v-w) = pair u v - pair u w := by
  rw [pair,pair,pair,dotProduct_sub,Complex.sub_re]

lemma pair_scale (u v : D → ℂ) (a : ℝ) : pair u (a • v) = a * pair u v := by
  rw [pair,pair,dotProduct_smul,Complex.smul_re,smul_eq_mul]

lemma scale_pair (u v : D → ℂ) (a : ℝ) : pair (a • v) u = a * pair v u := by
  rw [pair_swap,pair_scale,pair_swap]

lemma pair_sum (u : D → ℂ) (f : I → D → ℂ) (s : Finset I) :
    pair u (∑ i ∈ s, f i) = ∑ i ∈ s, pair u (f i) := by
  simp only [pair,dotProduct_sum,Complex.re_sum]

lemma sum_pair (u : D → ℂ) (f : I → D → ℂ) (s : Finset I) :
    pair (∑ i ∈ s, f i) u = ∑ i ∈ s, pair (f i) u := by
  rw [pair_swap,pair_sum]
  exact sum_congr rfl fun _ _ => pair_swap _ _

lemma pair_adj (M : Bank E D) (v : E → ℂ) (w : D → ℂ) :
    pair v (M *ᵥ w) = pair (Mᴴ *ᵥ v) w := by
  rw [pair,pair,dotProduct_mulVec,star_mulVec,conjTranspose_conjTranspose]

lemma pair_trace (M : Op D) (v : D → ℂ) : (M * pureV v).trace.re = pair v (M *ᵥ v) := by
  rw [pair,pureV,mul_vecMulVec,trace_vecMulVec,dotProduct_comm]

lemma size_scale (v : D → ℂ) (a : ℝ) : sizeSq (a • v) = a^2 * sizeSq v := by
  rw [sizeSq,scale_pair,pair_scale,sizeSq,pow_two,mul_assoc]

lemma size_trace (v : D → ℂ) : (pureV v).trace = (sizeSq v : ℂ) := by
  rw [pureV,trace_vecMulVec,dotProduct_comm,sizeSq,pair]
  exact (Complex.conj_eq_iff_re.mp (Matrix.star_dotProduct v v).symm).symm

lemma size_proj {M : Op D} (hh : Mᴴ = M) (hs : M*M = M) (v : D → ℂ) :
    sizeSq (M *ᵥ v) = pair v (M *ᵥ v) := by
  rw [sizeSq,pair_adj,hh,mulVec_mulVec,hs,pair_swap]

lemma size_iso [DecidableEq D] {M : Bank E D} (hi : Mᴴ * M = 1) (v : D → ℂ) :
    sizeSq (M *ᵥ v) = sizeSq v := by
  rw [sizeSq,pair_adj,mulVec_mulVec,hi,one_mulVec,sizeSq]

end C24
end
