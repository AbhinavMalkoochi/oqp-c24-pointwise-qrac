import Frontier.RankTrace

/-! The dimension threshold in the repaired rank argument is b > 4/5.
All compression takes place inside the span of the four messages. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24.Frontier.PurePair
open Allocation
variable {D : Type} [Fintype D] [DecidableEq D] {V : Bank D Vtx}
  {G : Op Vtx} {ε : ℝ}

lemma am_gm_effect {K : Op Vtx} (hk : K.PosSemidef) (x y : Vtx) :
    6*‖K y x‖ ≤ 9*(K x x).re + (K y y).re := by
  have hn : 0 ≤ 9*(K x x).re+(K y y).re :=
    add_nonneg (mul_nonneg (by norm_num) (Complex.nonneg_iff.mp hk.diag_nonneg).1)
      (Complex.nonneg_iff.mp hk.diag_nonneg).1
  apply (sq_le_sq₀ (by positivity) hn).mp
  linarith only [psd_cs hk x y,sq_nonneg (9*(K x x).re-(K y y).re)]

lemma strict_overlap (h : Data G ε) (he : ε < 1/10) (x y : Vtx) (hxy : x ≠ y) :
    ‖G y x‖ < 3/5 := by
  have hex : ∃ i, word y i ≠ word x i := by
    by_contra! hh
    exact hxy (words.injective (funext fun i => (hh i).symm))
  obtain ⟨i,hi⟩ := hex
  have hs (z) := congrArg (fun A : Op Vtx => (A z z).re) (h.wrong i x y hi)
  simp only [Matrix.add_apply,Complex.add_re,h.norm,Complex.one_re] at hs
  linarith only [h.cover i x y hi,hs x,hs y,h.err i x,h.err i y,he,
    am_gm_effect (h.pos i (!(word x i))) x y,am_gm_effect (h.pos i (!(word y i))) y x]

lemma pair_of_bit : ∀ i : Bit, ∀ b : Bool,
    ∃ x y, x ≠ y ∧ word x i = b ∧ word y i = b := by decide

lemma served {P : Op D} (hn : ∀ x, (Vᴴ * V) x x = 1)
    (hg : ∀ x y, x ≠ y → ‖(Vᴴ*V) y x‖ < 3/5)
    (hp : P.PosSemidef) (hq : (1-P).PosSemidef)
    (i : Bit) (b : Bool) (hs : ∀ x, word x i = b → 9/10 < ((Vᴴ*P*V) x x).re) :
    3/2 < P.trace.re := by
  obtain ⟨x,y,hxy,hx,hy⟩ := pair_of_bit i b
  let f : Bit → Vtx := ![x,y]
  let W := V * inc f
  have hf : Wᴴ*W = (Vᴴ*V).submatrix f f := by
    unfold W
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc (inc f)ᴴ Vᴴ V,inc_pull]
  have hW : Wᴴ*P*W = (Vᴴ*P*V).submatrix f f := by
    unfold W
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc (inc f)ᴴ Vᴴ P,
      Matrix.mul_assoc (inc f)ᴴ (Vᴴ*P) V,inc_pull]
  have hl := pair_trace (V := W) (by intro j; rw [hf,submatrix_apply,hn])
    (by rw [hf]; exact (hg y x hxy.symm).le) hp hq
  rw [hW,trace,Fin.sum_univ_two] at hl
  change ((Vᴴ*P*V) x x+(Vᴴ*P*V) y y).re ≤ _ at hl
  rw [Complex.add_re] at hl
  linarith only [hl,hs x hx,hs y hy]

lemma independent (h : Input V ε) (he : ε < 1/10) :
    ∃ (T : Bank D Vtx) (S : Op Vtx), Tᴴ*T=1 ∧ T*S=V ∧ IsUnit S := by
  obtain ⟨g⟩ := h.gram
  obtain ⟨S,hs,he'⟩ := square_root (posSemidef_conjTranspose_mul_self V)
  obtain ⟨C,N,hc,hn,hsc,hcs,hc2,hns⟩ := support_inverse hs
  let T := V*C
  have ht : Tᴴ*T = 1-N := by
    rw [show T=V*C from rfl,conjTranspose_mul,hc.eq,← Matrix.mul_assoc,Matrix.mul_assoc C Vᴴ V,
      ← he',hc2]
  have hsn : S*N=0 := by
    simpa only [conjTranspose_mul,hs.isHermitian.eq,hn.isHermitian.eq,conjTranspose_zero]
      using congrArg conjTranspose hns
  have hvn : V*N=0 := conjTranspose_mul_self_eq_zero.mp (by
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Nᴴ Vᴴ V,← he',
      Matrix.mul_assoc,Matrix.mul_assoc,hsn,Matrix.mul_zero,Matrix.mul_zero])
  have htv : T*S=V := by
    rw [show T=V*C from rfl,Matrix.mul_assoc,hcs,Matrix.mul_sub,Matrix.mul_one,hvn,sub_zero]
  have hsg : Sᴴ*S=Vᴴ*V := by rw [hs.isHermitian.eq,he']
  obtain ⟨M,hm,hM⟩ := h.test 0
  let P (b : Bool) := Tᴴ * M b * T
  have hp (b) : (P b).PosSemidef := (hm.posSemidef b).conjTranspose_mul_mul_same T
  have hsum (b : Bool) : P (!b) + P b = 1-N := by
    have ha := hm.sum_eq_one
    rw [Fintype.sum_bool] at ha
    have hb : M (!b)+M b = 1 := by cases b; exact ha; exact (add_comm _ _).trans ha
    unfold P
    rw [← Matrix.add_mul,← Matrix.mul_add,hb,Matrix.mul_one,ht]
  have htrace (b : Bool) : 3/2 < (P b).trace.re := by
    have hq : (1-P b).PosSemidef := by
      have hl : 1-P b = P (!b) + N := by
        linear_combination (norm := abel) -(hsum b)
      rw [hl]
      exact (hp _).add hn
    apply served (V := S) (by intro x; rw [hsg,h.norm])
      (by intro x y hxy; rw [hsg]; exact strict_overlap g he _ _ hxy) (hp b) hq 0 b
    intro x hx
    have hx' := hM x
    rw [hx,ket_expect,← htv,conjTranspose_mul] at hx'
    unfold P
    simp only [Matrix.mul_assoc] at hx' ⊢
    linarith only [he,hx']
  have hid : N*N=N := by
    have heq : N = 1-S*C := by rw [hsc,sub_sub_cancel]
    conv_lhs => rhs; rw [heq]
    rw [mul_sub,Matrix.mul_one,← Matrix.mul_assoc,hns,Matrix.zero_mul,sub_zero]
  have htr := congrArg (fun A : Op Vtx => A.trace.re) (hsum false)
  simp only [trace_add,trace_sub,trace_one,trace_rank hid,Complex.add_re,Complex.sub_re,
    Complex.natCast_re,Fintype.card_fin,Vtx,Bool.not_false,Nat.cast_ofNat] at htr
  norm_num at htr
  have hz : (N.rank:ℝ) < 1 := by linarith only [htr,htrace true,htrace false]
  have hn0 : N=0 := by
    have hl : N.rank < 1 := by exact_mod_cast hz
    exact zero_of_trace hn (by rw [trace_rank hid,Nat.lt_one_iff.mp hl]; norm_num)
  rw [hn0,sub_zero] at ht hsc
  exact ⟨T,S,ht,htv,IsUnit.of_mul_eq_one C hsc⟩

end C24.Frontier.PurePair
end

