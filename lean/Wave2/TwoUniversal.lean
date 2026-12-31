import Wave2.TwoOperator

open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24

variable {D : Type} [Fintype D] [DecidableEq D]
def observable (P : Test Bool D) : Op D := P false - P true

lemma observable_herm {P : Test Bool D} (h : IsPOVM P) :
    (observable P).IsHermitian :=
  (h.posSemidef false).isHermitian.sub (h.posSemidef true).isHermitian

lemma observable_square {P : Test Bool D} (h : IsProjectivePOVM P) :
    observable P * observable P = 1 := by
  have hs := h.1.sum_eq_one
  rw [Fintype.sum_bool] at hs
  have he : observable P = 1 - (2:ℝ) • P true := by
    unfold observable
    rw [← hs]
    module
  rw [he,sub_mul,Matrix.one_mul,mul_sub,Matrix.mul_one,smul_mul_smul_comm,h.2]
  module

omit [DecidableEq D] in
lemma observable_ev (P : Test Bool D) (R : Op D) :
    (observable P * R).trace.re = ev P R sgn := by
  simp [ev,pay,observable,sub_eq_add_neg,add_comm]

namespace Two
variable {A B : Op D} {a d r : ℝ}

lemma sum_guarantees {s : Finset ℝ} {E : ℝ → Op D} (hs : ∑ t ∈ s, E t = 1)
    (hlocal : ∀ t ∈ s, ∃ M : Test Outcomes D, (∀ z, (M z).PosSemidef) ∧
      (∑ z, M z) = E t ∧ Guarantee M (E t) (A*E t) (B*E t) a d r) :
    ∃ M : Test Outcomes D, IsPOVM M ∧ Guarantee M 1 A B a d r := by
  classical
  choose! M hm hn hg using hlocal
  let N : Test Outcomes D := fun z => ∑ t ∈ s, M t z
  have pay_add (f : Outcomes → ℝ) : ∑ t ∈ s, pay (M t) f = pay N f := by
    unfold pay N
    rw [Finset.sum_comm]
    simp only [Finset.smul_sum]
  refine ⟨N,⟨fun z => posSemidef_sum s fun t ht => hm t ht z,?_⟩,fun i j => ?_⟩
  · unfold N
    rw [Finset.sum_comm]
    exact (sum_congr rfl hn).trans hs
  · have hp := posSemidef_sum (s := s) fun t ht => (hg t ht i j).1
    have hq := posSemidef_sum (s := s) fun t ht => (hg t ht i j).2
    simp only [sum_sub_distrib,sum_add_distrib,← Finset.smul_sum,
      ← Finset.mul_sum,hs,Matrix.mul_one,pay_add] at hp hq
    exact ⟨hp,hq⟩

lemma from_reflections (ha : A.IsHermitian) (hb : B.IsHermitian)
    (haa : A*A = 1) (hbb : B*B = 1) (hr : 0 ≤ r)
    (hf : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x^2+y^2=1 → Feasible x y a d r) :
    ∃ M : Test Outcomes D, IsPOVM M ∧ Guarantee M 1 A B a d r := by
  let U := (1/2:ℝ) • (A+B)
  let V := (1/2:ℝ) • (A-B)
  have hu := hermScale (ha.add hb) (1/2)
  have hv := hermScale (ha.sub hb) (1/2)
  have huv : U*V + V*U = 0 := by
    unfold U V
    simp only [smul_mul_smul_comm,add_mul,sub_mul,mul_add,mul_sub,haa,hbb]
    module
  have hsum : U*U + V*V = 1 := by
    unfold U V
    simp only [smul_mul_smul_comm,add_mul,sub_mul,mul_add,mul_sub,haa,hbb]
    module
  have hx : (U*U).PosSemidef := hermSquare hu
  have hy : (V*V).PosSemidef := hermSquare hv
  obtain ⟨s,E,hs,hmem,he,hee,hval,hcomm,_⟩ := spectral_resolution hx.isHermitian
  apply sum_guarantees hs
  intro t ht
  have hxe := hcomm U (by rw [Matrix.mul_assoc]) t
  have hve := hcomm V (by
    have h : U*U = 1 - V*V := eq_sub_of_add_eq hsum
    rw [h,mul_sub,sub_mul,Matrix.mul_one,Matrix.one_mul,Matrix.mul_assoc]) t
  have hyt : V*V*E t = (1-t) • E t := by
    rw [show V*V = 1-U*U from eq_sub_of_add_eq (by rw [add_comm,hsum]),
      sub_mul,Matrix.one_mul,hval,sub_smul,one_smul]
  have ht0 := psd_spec hx (hmem t ht)
  have ht1 : 0 ≤ 1-t := by
    have hspec : 1-t ∈ spectrum ℝ (V*V) := by
      rw [show V*V = 1-U*U from eq_sub_of_add_eq (by rw [add_comm,hsum])]
      rw [spectrum.mem_iff,map_sub,map_one]
      intro hunit
      apply spectrum.mem_iff.mp (hmem t ht)
      convert hunit.neg using 1
      abel
    exact psd_spec hy hspec
  have hrx := Real.sq_sqrt ht0
  have hry := Real.sq_sqrt ht1
  have tiles := axes_restrict (x := √t) (y := √(1-t)) hu hv huv (he t) (hee t) hxe hve
    (by rw [hrx,hval]) (by rw [hry,hyt])
  have hm := tiles.measure (hf _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (by linarith)) hr
  rwa [← add_mul,← sub_mul,show U+V = A by unfold U V; module,
    show U-V = B by unfold U V; module] at hm

end Two
end C24
end
