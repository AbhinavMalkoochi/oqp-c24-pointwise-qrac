import Frontier.RankDimension
import Frontier.PositivePrior
import Frontier.OptimalSign

/-! Optimal separate decoders on the span of the messages. A positive prior
gives an invertible signed objective. Compactness removes the perturbation. -/
open Matrix Finset
open scoped ComplexOrder Matrix.Norms.L2Operator
noncomputable section
namespace C24.Frontier.PurePair
open Allocation
variable {S : Op Vtx} {i : Bit} {w : Vtx → ℝ} {M : Bin}

def success (S : Op Vtx) (i : Bit) : Reward where
  toFun N x := (N (word x i) * ket S x).trace.re
  map_add' N L := by
    funext x
    simp only [Pi.add_apply,add_mul,trace_add,Complex.add_re]
  map_smul' c N := by
    funext x
    simp only [Pi.smul_apply,Matrix.smul_mul,trace_smul,Complex.smul_re,RingHom.id_apply]

lemma comp_false (hm : IsPOVM M) : M false = 1-M true := by
  have ht := hm.sum_eq_one
  rw [Fintype.sum_bool,add_comm] at ht
  exact eq_sub_iff_add_eq.mpr ht

lemma optimal_projective (hs : IsUnit S) (hm : IsPOVM M) (hw : ∀ x, 0 < w x)
    (hmax : ∀ L, IsPOVM L →
      ∑ x, w x * success S i L x ≤ ∑ x, w x * success S i M x) :
    IsProjectivePOVM M := by
  let d (x : Vtx) := if word x i then w x else -w x
  let D := diagonal fun x => (d x : ℂ)
  let A := S*D*Sᴴ
  have hh : A.IsHermitian := by
    apply isHermitian_mul_mul_conjTranspose
    apply IsHermitian.ext
    intro x y
    by_cases h : x=y
    · subst y; simp [D]
    · simp [D,h,Ne.symm h]
  have hd : IsUnit D := isUnit_diagonal.mpr (Pi.isUnit_iff.mpr (fun x =>
    isUnit_iff_ne_zero.mpr (by
      have hl : d x ≠ 0 := by unfold d; split <;> simp [(hw x).ne']
      exact_mod_cast hl)))
  have hi : IsUnit A := (hs.mul hd).mul ((isUnit_conjTranspose _).mpr hs)
  let offset := ∑ x, if word x i then 0 else w x*(ket S x).trace.re
  have he (N : Bin) (hn : IsPOVM N) :
      ∑ x, w x * success S i N x = (N true * A).trace.re + offset := by
    have ht : (N true * A).trace = (Sᴴ * N true * S * D).trace := by
      unfold A
      rw [← Matrix.mul_assoc,trace_mul_cycle,Matrix.mul_assoc Sᴴ (N true),
        ← Matrix.mul_assoc (N true),← Matrix.mul_assoc,← Matrix.mul_assoc]
    rw [ht,trace,Complex.re_sum]
    unfold offset
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    change w x * (N (word x i) * ket S x).trace.re = _
    rw [diag_apply,show D = diagonal (fun x => (d x:ℂ)) from rfl,mul_diagonal,
      Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,mul_zero,sub_zero,← ket_expect]
    unfold d
    cases word x i <;> simp only [Bool.false_eq_true,↓reduceIte,comp_false hn,
      sub_mul,Matrix.one_mul,trace_sub,Complex.sub_re] <;> ring
  have hp : M true*M true = M true := by
    apply optimal_sign hh hi (hm.posSemidef true) (by rw [← comp_false hm]; exact hm.posSemidef _)
    intro L hl hl'
    have hn : IsPOVM (yes L) := by
      refine ⟨fun b => ?_,by simp [yes]⟩
      cases b
      · exact hl'
      · exact hl
    have ht := hmax (yes L) hn
    rw [he _ hn,he _ hm] at ht
    exact le_of_add_le_add_right ht
  have heq : M = yes (M true) := by
    funext s
    cases s
    · exact comp_false hm
    · rfl
  exact heq.symm ▸ yes_projective (hm.posSemidef true).isHermitian hp

lemma projective_compact : IsCompact {M : Bin | IsProjectivePOVM M} := by
  have he : {M : Bin | IsProjectivePOVM M} =
      {M : Bin | IsPOVM M} ∩ ⋂ s, {M : Bin | M s * M s = M s} := by
    ext M
    simp only [Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_iInter,IsProjectivePOVM]
  rw [he]
  exact povm_compact.inter_right (isClosed_iInter (fun s =>
    isClosed_eq ((continuous_apply s).mul (continuous_apply s)) (continuous_apply s)))

lemma projective_as_good (hs : IsUnit S) (hn : ∀ x, (Sᴴ*S) x x = 1)
    {a : ℝ} (ha : 0 ≤ a) (hm : IsPOVM M) (h : ∀ x, a ≤ success S i M x) :
    ∃ N, IsProjectivePOVM N ∧ ∀ x, a ≤ success S i N x := by
  let P := success S i
  have hu (N) (hN : IsPOVM N) (x) : P N x ≤ 1 := by
    have ht := sum_trace_mul hN.sum_eq_one ((ket_norm S x).trans (hn x))
    exact (single_le_sum (s:=univ) (f:=fun b => (N b * ket S x).trace.re)
      (fun b _ => trace_mul_nonneg (hN.posSemidef b) (ket_psd _ _)) (mem_univ (word x i))).trans_eq ht
  obtain ⟨N,hN,hopt⟩ := projective_compact.exists_isMaxOn
    ⟨_,const_projective true⟩ (least_cont P).continuousOn
  refine ⟨N,hN,fun x => ?_⟩
  apply le_trans _ (Finset.inf'_le (P N) (mem_univ x))
  change a ≤ least P N
  by_contra! hb
  let δ := (a - least P N)/8
  have hd : 0 < δ := by unfold δ; linarith
  obtain ⟨L,hL,hgood,w,hw,hmax⟩ := near_optimal P hm h ha hu hd
  have hp := optimal_projective hs hL hw hmax
  have ht : a-4*δ ≤ least P L := Finset.le_inf' _ _ (fun y _ => hgood y)
  have hy : a-4*δ ≤ least P N := ht.trans (hopt hp)
  unfold δ at hy
  linarith

end C24.Frontier.PurePair
end

