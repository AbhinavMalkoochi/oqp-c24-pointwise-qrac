import Frontier.RankReduction

/-! Spectral blocks of the squared half-sum of the two reflections.
Global balance of the two readouts forces both restricted axes to be
traceless, even on the endpoint blocks. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24.Frontier.Jordan
open Allocation PurePair

structure Balanced (U V : Op Vtx) : Prop where
  hermU : U.IsHermitian
  hermV : V.IsHermitian
  sum : U*U+V*V=1
  anti : U*V+V*U=0
  trU : U.trace=0
  trV : V.trace=0

structure Block (U V E : Op Vtx) (t : ℝ) : Prop where
  herm : E.IsHermitian
  idem : E*E=E
  mem : t ∈ Set.Icc (0:ℝ) 1
  commuteU : U*E=E*U
  commuteV : V*E=E*V
  axisU : U*U*E=t • E
  axisV : V*V*E=(1-t) • E
  trU : (U*E).trace=0
  trV : (V*E).trace=0

variable {U V E : Op Vtx} {t : ℝ}

lemma balanced {M N : Bin} (hm : IsProjectivePOVM M) (hn : IsProjectivePOVM N)
    (hmm : ∀ b, (M b).rank=2) (hnn : ∀ b, (N b).rank=2) :
    Balanced ((1/2:ℝ) • (observable M + observable N))
      ((1/2:ℝ) • (observable M - observable N)) := by
  have tr (P : Bin) (hp : IsProjectivePOVM P) (hr : ∀ b, (P b).rank=2) :
      (observable P).trace=0 := by
    rw [observable,trace_sub,trace_rank (hp.2 _),trace_rank (hp.2 _),hr,hr,sub_self]
  have hx := observable_herm hm.1
  have hy := observable_herm hn.1
  refine ⟨hermScale (hx.add hy) _,hermScale (hx.sub hy) _,?_,?_,?_,?_⟩
  · simp only [smul_mul_smul_comm,add_mul,mul_add,sub_mul,mul_sub,observable_square hm,
      observable_square hn]
    module
  · simp only [smul_mul_smul_comm,add_mul,mul_add,sub_mul,mul_sub,observable_square hm,
      observable_square hn]
    module
  · rw [trace_smul,trace_add,tr _ hm hmm,tr _ hn hnn,add_zero,smul_zero]
  · rw [trace_smul,trace_sub,tr _ hm hmm,tr _ hn hnn,sub_zero,smul_zero]

lemma anti_trace (ha : U*V+V*U=0) (hc : V*E=E*V) (hv : V*V*E=t • E) (ht : t ≠ 0) :
    (U*E).trace = 0 := by
  have h : (U*V*(V*E)).trace + (V*U*(V*E)).trace = 0 := by
    rw [← trace_add,← add_mul,ha,Matrix.zero_mul,trace_zero]
  have h' : (V*U*(V*E)).trace = (U*V*(V*E)).trace := by
    conv_lhs => rw [Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc,Matrix.mul_assoc V E V,
      ← hc]
    simp only [Matrix.mul_assoc]
  rw [h',Matrix.mul_assoc U V,← Matrix.mul_assoc V V,hv,Matrix.mul_smul,trace_smul] at h
  exact (smul_eq_zero.mp ((add_self_eq_zero.mp h))).resolve_left ht

lemma last_trace {s : Finset ℝ} {P : ℝ → Op Vtx} (hs : ∑ r ∈ s, P r = 1)
    (hu : U.trace=0) (ht : t ∈ s) (h : ∀ r ∈ s, r≠t → (U*P r).trace=0) :
    (U*P t).trace=0 := by
  have h0 : ∑ r ∈ s, (U*P r).trace=0 := by
    rw [← trace_sum,← Finset.mul_sum,hs,Matrix.mul_one,hu]
  rwa [sum_eq_single_of_mem t ht h] at h0

lemma blocks (h : Balanced U V) :
    ∃ (s : Finset ℝ) (P : ℝ → Op Vtx), (∑ t ∈ s, P t)=1 ∧
      (∀ t ∈ s, Block U V (P t) t) ∧ ∀ t u, t ≠ u → P t * P u = 0 := by
  obtain ⟨s,P,hs,hm,hp,hpp,he,hc,ho⟩ := spectral_resolution (hermSquare h.hermU).isHermitian
  have hv : V*V=1-U*U := eq_sub_of_add_eq (by rw [add_comm,h.sum])
  have hu : U*U=1-V*V := eq_sub_of_add_eq h.sum
  have hcu (r) := hc U (by rw [Matrix.mul_assoc]) r
  have hcv (r) := hc V (by rw [hu,mul_sub,sub_mul,Matrix.mul_one,Matrix.one_mul,Matrix.mul_assoc]) r
  have he' (r) : V*V*P r=(1-r) • P r := by
    rw [hv,sub_mul,Matrix.one_mul,he,sub_smul,one_smul]
  refine ⟨s,P,hs,fun r hr => ?_,ho⟩
  have hl : 0 ≤ r := psd_spec (hermSquare h.hermU) (hm _ hr)
  have hh : 1-r ∈ spectrum ℝ (V*V) := by
    rw [hv,spectrum.mem_iff,map_sub,map_one]
    intro hunit
    apply spectrum.mem_iff.mp (hm r hr)
    convert hunit.neg using 1
    abel
  have ht := psd_spec (hermSquare h.hermV) hh
  refine ⟨hp _,hpp _,⟨hl,sub_nonneg.mp ht⟩,hcu _,hcv _,he _,he' _,?_,?_⟩
  · by_cases hz : 1-r = 0
    · exact last_trace hs h.trU hr (fun u _ hn =>
        anti_trace h.anti (hcv _) (he' _) (by intro heq; exact hn (by linarith)))
    · exact anti_trace h.anti (hcv _) (he' _) hz
  · have hanti : V*U+U*V=0 := by rw [add_comm,h.anti]
    by_cases hz : r = 0
    · subst r
      exact last_trace hs h.trV hr (fun u _ hn => anti_trace hanti (hcu _) (he _) hn)
    · exact anti_trace hanti (hcu _) (he _) hz

end C24.Frontier.Jordan
end

