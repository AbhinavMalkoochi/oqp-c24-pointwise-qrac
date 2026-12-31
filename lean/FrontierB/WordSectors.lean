import FrontierB.WholeWord
import FrontierB.OneSaving
import Pure.Fourier
import Frontier.Memory

/-! Active codes for the whole-word lower bound. A sector on `r` bits has
separate bias `b` and lets no joint test succeed on more than a fraction `s`
of the words on average. Sectors mix on orthogonal spaces, and any sector can
be completed to a code of all `r+k` bit words by a nearly orthogonal filler. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24
namespace FrontierB.Word
open Frontier
variable {D E : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  {r k n m : ℕ} {p a b c s t : ℝ}

/-- Place any code on enough qubits. -/
lemma place {R : W n → Op D} (hR : ∀ x, density (R x))
    (hs : ∀ i, ∃ M : Test Bool D, IsPOVM M ∧ ∀ x, p ≤ (M (x i) * R x).trace.re)
    (hc : Fintype.card D ≤ 2^m) :
    ∃ T : Bank (W m) D, Tᴴ*T = 1 ∧ IsQRAC n m p (fun x => liftR T (R x)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := D) (β := W m) (by simpa [W] using hc)
  have ht : (inc e)ᴴ * inc e = 1 := inc_iso e.injective
  refine ⟨inc e,ht,fun x => ⟨(hR x).1.mul_mul_conjTranspose_same _,
    (trace_lift ht _).trans (hR x).2⟩,fun i => ?_⟩
  obtain ⟨M,hM,hm⟩ := hs i
  obtain ⟨N,hN,hn⟩ := PurePair.extend ht false hM
  exact ⟨N,hN,fun x => by rw [pull_prob,hn]; exact hm x⟩

structure Sector (R : W r → Op D) (b s : ℝ) : Prop where
  den : ∀ x, density (R x)
  sep : ∀ i, ∃ M : Test Bool D, IsPOVM M ∧ ∀ x, b ≤ sgn (x i) * ev M (R x) sgn
  hit : ∀ Q, IsPOVM Q → ∑ x, pr Q R x x ≤ s*2^r

lemma Sector.mix {R : W r → Op D} {S : W r → Op E} (h : Sector R b s) (g : Sector S c t)
    (ha : 0 ≤ a) (ha' : a ≤ 1) :
    Sector (fun x => mix a (R x) (S x)) (a*b+(1-a)*c) (a*s+(1-a)*t) := by
  have h1 := sub_nonneg.mpr ha'
  refine ⟨fun x => (h.den x).mix (g.den x) ha ha',fun i => ?_,fun Q hQ => ?_⟩
  · obtain ⟨M,hM,hm⟩ := h.sep i
    obtain ⟨N,hN,hn⟩ := g.sep i
    refine ⟨joinM M N,hM.joinM hN,fun x => ?_⟩
    rw [Frontier.mix,ev_join,ev_smul,ev_smul]
    linarith only [mul_le_mul_of_nonneg_left (hm x) ha,mul_le_mul_of_nonneg_left (hn x) h1]
  · have e (x : W r) : pr Q (fun x => Frontier.mix a (R x) (S x)) x x =
        a*pr (fun y => (Q y).toBlocks₁₁) R x x+(1-a)*pr (fun y => (Q y).toBlocks₂₂) S x x := by
      simp only [pr,Frontier.mix,trace_mul_fromBlocks,Matrix.mul_smul,trace_smul,Complex.add_re,
        Complex.smul_re,smul_eq_mul]
    simp only [e,sum_add_distrib,← Finset.mul_sum]
    linarith only [mul_le_mul_of_nonneg_left (h.hit _ hQ.left) ha,
      mul_le_mul_of_nonneg_left (g.hit _ hQ.right) h1]

/-- Pure projective codes: the success is at most the dimension ratio. -/
lemma Sector.of_sharp {R : W r → Op D} (h : Sharp id R p) (hd : (Fintype.card D:ℝ) ≤ s*2^r) :
    Sector R (2*p-1) s := by
  have h1 (x) : density (R x) := density_of_pure (h.norm x)
  refine ⟨h1,fun i => ?_,fun Q hQ => (success_le hQ h1).trans hd⟩
  obtain ⟨M,hM,hm⟩ := h.sep i
  refine ⟨M,hM.1,fun x => ?_⟩
  rw [binary_score hM.1 (h1 x).2]
  have := hm x
  rw [id_eq] at this
  linarith only [this]

lemma perfect_sector (r : ℕ) : Sector (compBasis (W r)) 1 1 := by
  have h : Sharp id (compBasis (W r)) 1 := by
    refine ⟨basis_state,fun i => ⟨_,basisBit_projective (fun x => x i),fun x => ?_⟩⟩
    exact (basis_exact (fun x : W r => x i) x).ge
  have h' := Sector.of_sharp (s := 1) h (by simp [W])
  norm_num at h'
  exact h'

/-- A uniformly random bit is flipped. -/
def noisy (r : ℕ) (x : W r) : Op (W r) := (1/r:ℝ) • ∑ j, compBasis (W r) (Saving.turn j x)

lemma noisy_sector (hr : 0 < r) : Sector (noisy r) (1-2/r) (1/r) := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hb (d : W r) := density_of_pure (basis_state d)
  refine ⟨fun x => ⟨(posSemidef_sum _ fun j _ => (hb _).1).smul (by positivity),?_⟩,
    fun i => ?_,fun Q hQ => ?_⟩
  · rw [noisy,trace_smul,trace_sum]
    simp only [(hb _).2,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    rw [Complex.real_smul]
    push_cast
    exact one_div_mul_cancel (by exact_mod_cast hr.ne')
  · refine ⟨_,(basisBit_projective (fun x : W r => x i)).1,fun x => ?_⟩
    have e (j : Fin r) : sgn (x i) * ev (basisBit fun x : W r => x i)
        (compBasis (W r) (Saving.turn j x)) sgn = if j = i then -1 else 1 := by
      have h := binary_score (basisBit_projective (fun x : W r => x i)).1
        (hb (Saving.turn j x)).2 (Saving.turn j x i)
      rw [basis_exact (fun x : W r => x i)] at h
      split_ifs with hj
      · subst j; rw [Saving.turn_same,sgn_not] at h; linarith only [h]
      · rw [Saving.turn_ne (Ne.symm hj)] at h; linarith only [h]
    have e' : sgn (x i) * ev (basisBit fun x : W r => x i) (noisy r x) sgn =
        (1/r:ℝ)*∑ j, sgn (x i) * ev (basisBit fun x : W r => x i)
          (compBasis (W r) (Saving.turn j x)) sgn := by
      rw [noisy,ev_smul,← Finset.mul_sum]
      simp only [ev,Finset.mul_sum,trace_sum,Complex.re_sum]
      ring_nf
    rw [e']
    simp only [e]
    have e2 : ∑ j : Fin r, (if j = i then (-1:ℝ) else 1) = r-2 := by
      have (j : Fin r) : (if j = i then (-1:ℝ) else 1) = 1-(if j = i then 2 else 0) := by
        split <;> norm_num
      simp only [this,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true]
      simp
    rw [e2]
    apply le_of_eq
    field_simp
  · have e (x : W r) : pr Q (noisy r) x x ≤ (1/r:ℝ)*(Q x).trace.re := by
      rw [pr,noisy,Matrix.mul_smul,trace_smul,Complex.smul_re,smul_eq_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Finset.mul_sum,trace_sum,Complex.re_sum]
      simp only [trace_mul_comm (Q x),basis_prob]
      have hi : Function.Injective fun j => Saving.turn j x := by
        intro i j h
        by_contra hne
        have := congrFun h i
        simp only [Saving.turn_same,Saving.turn_ne hne] at this
        simp at this
      rw [← sum_image (s := univ) (f := fun y => (Q x y y).re) (hi.injOn),trace,Complex.re_sum]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ =>
        (Complex.le_def.mp (hQ.posSemidef x).diag_nonneg).1
    refine (sum_le_sum fun x _ => e x).trans_eq ?_
    rw [← Finset.mul_sum,← Complex.re_sum,← trace_sum,hQ.sum_eq_one,trace_one,Complex.natCast_re]
    simp [W]

/-- Success on a word is no better than success on any function of it. -/
lemma word_to_bit {Y Z : Type} [Fintype Y] [DecidableEq Z] {M : Test Y D} (hM : IsPOVM M)
    {R : Op D} (hR : R.PosSemidef) (f : Y → Z) (y : Y) :
    (M y * R).trace.re ≤ (send M f (f y) * R).trace.re := by
  rw [send,Finset.sum_mul,trace_sum,Complex.re_sum]
  have h (z : Y) : 0 ≤ ((if f z = f y then M z else 0) * R).trace.re := by
    split
    · exact trace_mul_nonneg (hM.posSemidef z) hR
    · simp
  have h' := single_le_sum (fun z _ => h z) (mem_univ y)
  simpa using h'

/-- Completion by a filler with word success `|S|/2^(r+k)`. -/
theorem Sector.obstruction {R : W r → Op D} (h : Sector R b s) (S : Finset (Freq (r+k)))
    (hS : 0 < S.card) (hc : Fintype.card D + S.card ≤ 2^m) (hb : 2*p-1 ≤ b) (hp : p ≤ 1)
    (hf : p ≤ S.card/2^(r+k)) : wordObstruction (r+k) m p (1-s) := by
  classical
  let head (x : W (r+k)) : W r := fun i => x (Fin.castAdd k i)
  let tail (x : W (r+k)) : W k := fun i => x (Fin.natAdd r i)
  let A := inc (Sum.inl : D → D ⊕ S)
  let B := inc (Sum.inr : S → D ⊕ S)
  have hA : Aᴴ*A = 1 := inc_iso Sum.inl_injective
  have hB : Bᴴ*B = 1 := inc_iso Sum.inr_injective
  let T (x : W (r+k)) : Op (D ⊕ S) :=
    if tail x = fun _ => false then liftR A (R (head x)) else liftR B (ket (wave S) x)
  have hw (x) : density (ket (wave S) x) := ⟨ket_psd _ _,wave_unit hS x⟩
  have hT (x) : density (T x) := by
    unfold T
    split
    · exact ⟨(h.den _).1.mul_mul_conjTranspose_same A,(trace_lift hA _).trans (h.den _).2⟩
    · exact ⟨(hw _).1.mul_mul_conjTranspose_same B,(trace_lift hB _).trans (hw _).2⟩
  have left (M : Test Bool D) (N : Test Bool S) : pull A (joinM M N) = M := by
    funext t; unfold A; rw [pull,inc_pull]; rfl
  have right (M : Test Bool D) (N : Test Bool S) : pull B (joinM M N) = N := by
    funext t; unfold B; rw [pull,inc_pull]; rfl
  have fill (x : W (r+k)) (i) : p ≤ (send (fourier S) (fun y => y i) (x i) *
      ket (wave S) x).trace.re := by
    refine hf.trans (le_trans (le_of_eq ?_)
      (word_to_bit (fourier_povm hS) (hw x).1 (fun y => y i) x))
    have hk : ket (wave S) x * ket (wave S) x = ket (wave S) x := by
      have := (hw x).2
      rw [ket,trace_vecMulVec] at this
      rw [ket,vecMulVec_mul_vecMulVec,dotProduct_comm,this,one_smul]
    rw [fourier,Matrix.smul_mul,hk,trace_smul,(hw x).2,Complex.smul_re,smul_eq_mul,
      Complex.one_re,mul_one]
  have hsep (i) : ∃ M : Test Bool (D ⊕ S), IsPOVM M ∧ ∀ x, p ≤ (M (x i) * T x).trace.re := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · obtain ⟨M,hM,hm⟩ := h.sep i
      refine ⟨joinM M (send (fourier S) fun y => y (Fin.castAdd k i)),
        hM.joinM ((fourier_povm hS).send _),fun x => ?_⟩
      unfold T
      split_ifs with hx
      · rw [pull_prob,left]
        have h1 := binary_score hM (h.den (head x)).2 (head x i)
        have h2 := hm (head x)
        change p ≤ (M (head x i) * _).trace.re
        linarith only [h1,h2,hb]
      · rw [pull_prob,right]; exact fill x _
    · refine ⟨joinM (fun y => if false = y then 1 else 0)
        (send (fourier S) fun y => y (Fin.natAdd r i)),
        (const_projective false).1.joinM ((fourier_povm hS).send _),fun x => ?_⟩
      unfold T
      split_ifs with hx
      · rw [pull_prob,left,show x (Fin.natAdd r i) = false from congrFun hx i,ite_eq_left rfl,
          Matrix.one_mul,(h.den _).2]
        exact hp
      · rw [pull_prob,right]; exact fill x _
  obtain ⟨U,hU,hρ⟩ := place hT hsep (by simpa using hc)
  refine ⟨_,hρ,fun Q hQ => ?_⟩
  let N : Test (W (r+k)) D := pull A (pull U Q)
  have hN : IsPOVM N := (hQ.pull hU).pull hA
  have ht := h.hit _ (hN.send head)
  obtain ⟨a,_,ha⟩ := exists_le_of_sum_le (s := univ) univ_nonempty
    (show ∑ x : W r, pr (send N head) R x x ≤ ∑ _x : W r, s by
      rw [sum_const,card_univ,nsmul_eq_mul]
      simpa [W,mul_comm] using ht)
  let x : W (r+k) := Fin.append a (fun _ => false)
  have h1 : head x = a := by funext i; exact Fin.append_left _ _ _
  have h2 : tail x = fun _ => false := by funext i; exact Fin.append_right _ _ _
  refine ⟨x,?_⟩
  have h3 : T x = liftR A (R a) := by unfold T; rw [ite_eq_left h2,h1]
  have h4 := word_to_bit hN (h.den a).1 head x
  rw [h1] at h4
  rw [wordError,pull_prob,h3,pull_prob]
  change s ≥ (send N head a * R a).trace.re at ha
  change 1-s ≤ 1-(N x * R a).trace.re
  linarith only [ha,h4]

end FrontierB.Word
end C24
end
