import FrontierB.WordCopies
import FrontierB.WordSectors
import FrontierB.Frame

/-! The finite whole-word bracket for `k` coherent copies:
`1-(1-e_k)^n ≤ W_k ≤ min 1 (n d_k)`. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24
namespace FrontierB.Copies
open Word Frontier
variable {D E : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  {k n m : ℕ} {p a t : ℝ}

/-! ### Upper bound -/

lemma split_mul {A : Op D} (hA : A*A = 1) (s t : Bool) :
    Frame.split A s * Frame.split A t = if s = t then Frame.split A s else 0 := by
  unfold Frame.split
  rw [smul_mul_smul_comm,add_mul,mul_add,mul_add,Matrix.one_mul,Matrix.one_mul,Matrix.mul_one,
    smul_mul_smul_comm,hA]
  cases s <;> cases t <;> simp only [sgn_true,sgn_false,ite_true,ite_false,reduceCtorEq] <;> module

/-- Observable of a scored vote over separate tests on the copies. -/
def ballot (A : Op D) (φ : ℕ → ℝ) : Op (Fin k → D) :=
  ∑ o : W k, φ (ones o) • many fun c => Frame.split A (o c)

omit [Fintype D] in
lemma ballot_herm {A : Op D} (hA : A.IsHermitian) (φ : ℕ → ℝ) :
    (ballot (k := k) A φ).IsHermitian := by
  have h (s) : (Frame.split A s)ᴴ = Frame.split A s := by
    rw [Frame.split,conjTranspose_smul,conjTranspose_add,conjTranspose_one,conjTranspose_smul,
      hA.eq,star_trivial,star_trivial]
  rw [IsHermitian,ballot,conjTranspose_sum]
  exact sum_congr rfl fun o _ => by
    rw [conjTranspose_smul,star_trivial,many_adj]; simp only [h]

lemma ballot_sq {A : Op D} (hA : A*A = 1) (φ : ℕ → ℝ) :
    ballot (k := k) A φ * ballot A φ = ballot A fun l => φ l^2 := by
  have h (o o' : W k) : (many fun c => Frame.split A (o c)) * (many fun c => Frame.split A (o' c)) =
      if o = o' then many fun c => Frame.split A (o c) else 0 := by
    rw [many_mul]
    simp only [split_mul hA]
    split_ifs with ho
    · subst ho; simp only [ite_true]
    · obtain ⟨c,hc⟩ := Function.ne_iff.mp ho
      ext a b
      refine prod_eq_zero (mem_univ c) ?_
      dsimp only
      rw [ite_eq_right hc]; rfl
  unfold ballot
  rw [Finset.sum_mul]
  refine sum_congr rfl fun o _ => ?_
  rw [Finset.mul_sum,sum_eq_single_of_mem o (mem_univ _)]
  · rw [smul_mul_smul_comm,h,ite_eq_left rfl,← pow_two]
  · intro o' _ ho
    rw [smul_mul_smul_comm,h,ite_eq_right (Ne.symm ho),smul_zero]

omit [DecidableEq D] in
lemma trace_real {A B : Op D} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A*B).trace = ((A*B).trace.re : ℂ) := by
  have h : star (A*B).trace = (A*B).trace := by
    rw [← trace_conjTranspose,conjTranspose_mul,hA.eq,hB.eq,trace_mul_comm]
  exact (Complex.conj_eq_iff_re.mp h).symm

lemma vote_congr {φ ψ : ℕ → ℝ} (h : ∀ l ≤ k, φ l = ψ l) : vote k φ a = vote k ψ a := by
  rw [← vote_sum,← vote_sum]
  exact sum_congr rfl fun o _ => by rw [h _ (ones_le o)]

/-- A scored vote sees the number of wrong answers. -/
lemma ballot_value {A R : Op D} (hA : A.IsHermitian) (hR : density R) (φ : ℕ → ℝ) (b : Bool) :
    (ballot (k := k) A φ * tensorCopy k R).trace.re =
      vote k (fun l => φ (if b = true then k-l else l)) ((1+sgn b*(A*R).trace.re)/2) := by
  let t := (1+sgn b*(A*R).trace.re)/2
  have hs (s) : (Frame.split A s * R).trace = ((if s = b then t else 1-t : ℝ) : ℂ) := by
    have h1 : (Frame.split A s * R).trace = (((1+sgn s*(A*R).trace.re)/2 : ℝ) : ℂ) := by
      rw [Frame.split,Matrix.smul_mul,add_mul,Matrix.one_mul,Matrix.smul_mul,trace_smul,trace_add,
        trace_smul,hR.2,trace_real hA hR.1.isHermitian]
      simp only [Complex.real_smul,Complex.ofReal_re]
      push_cast; ring
    rw [h1]
    congr 1
    unfold t
    cases s <;> cases b <;> simp <;> ring
  have h2 : (ballot (k := k) A φ * tensorCopy k R).trace.re =
      ∑ o : W k, φ (ones o)*∏ c, (if o c = b then t else 1-t) := by
    rw [ballot,Finset.sum_mul,trace_sum,Complex.re_sum]
    refine sum_congr rfl fun o _ => ?_
    rw [Matrix.smul_mul,trace_smul,Complex.smul_re,smul_eq_mul,tensor_many,many_mul,many_trace]
    simp only [hs]
    rw [← Complex.ofReal_prod,Complex.ofReal_re]
  rw [h2]
  change _ = vote k _ t
  cases b
  · rw [← vote_sum]
    refine sum_congr rfl fun o _ => ?_
    simp only [Bool.false_eq_true,ite_false]
    congr 1
    exact prod_congr rfl fun c _ => by cases o c <;> simp
  · rw [← vote_sum]
    let e : W k ≃ W k := ⟨fun o c => !o c,fun o c => !o c,fun o => by funext c; simp,
      fun o => by funext c; simp⟩
    rw [← e.sum_comp]
    refine sum_congr rfl fun o _ => ?_
    have h3 : ones (e o) = k-ones o := by
      have h4 : univ.filter (fun c => e o c = true) = univ \ univ.filter (fun c => o c = true) := by
        ext c; simp [e]
      unfold ones
      rw [h4,card_sdiff_of_subset (filter_subset _ _),card_univ,Fintype.card_fin]
    rw [h3]
    simp only [ite_true]
    congr 1
    exact prod_congr rfl fun c _ => by
      change (if (!o c) = true then t else 1-t) = _
      cases o c <;> simp

/-- The pretty-good readout beats every real predictor in mean square. -/
lemma predictor {F B H : Op D} (hF : F.IsHermitian) (hB : B.IsHermitian) (hH : H.PosSemidef) :
    2*(F*(H*B*H)).trace.re-(F*F*(H*H)).trace.re ≤ (B*(H*B*H)).trace.re := by
  have hZ : (B-F).IsHermitian := hB.sub hF
  have h1 := trace_mul_nonneg (hH.mul_mul_conjTranspose_same (B-F)) hH
  rw [hZ.eq] at h1
  have h2 := (Complex.le_def.mp (posSemidef_conjTranspose_mul_self (F*H-H*F)).trace_nonneg).1
  rw [conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,hF.eq,hH.isHermitian.eq] at h2
  have a1 : (B*H*F*H).trace = (F*H*B*H).trace := by
    rw [Matrix.mul_assoc (B*H),trace_mul_comm,Matrix.mul_assoc (F*H)]
  have a2 : (H*F*(F*H)).trace = (F*F*(H*H)).trace := by
    rw [Matrix.mul_assoc H F,trace_mul_comm H]; simp only [Matrix.mul_assoc]
  have a3 : (F*H*(H*F)).trace = (F*F*(H*H)).trace := by
    rw [← Matrix.mul_assoc (F*H) H F,trace_mul_comm _ F]; simp only [Matrix.mul_assoc]
  have a4 : (H*F*(H*F)).trace = (F*H*F*H).trace := by
    rw [Matrix.mul_assoc H F,trace_mul_comm H]; simp only [Matrix.mul_assoc]
  have a5 : (F*H*(F*H)).trace = (F*H*F*H).trace := by simp only [Matrix.mul_assoc]
  simp only [sub_mul,mul_sub,trace_sub,Complex.sub_re] at h1 h2
  rw [a1] at h1
  rw [a2,a3,a4,a5] at h2
  have b1 : (F*(H*B*H)).trace = (F*H*B*H).trace := by simp only [Matrix.mul_assoc]
  have b2 : (B*(H*B*H)).trace = (B*H*B*H).trace := by simp only [Matrix.mul_assoc]
  rw [b1,b2]
  simp only [Complex.zero_re] at h2
  linarith only [h1,h2]

/-- One test per prior, compared with one real predictor per bit. -/
lemma prior_predictor {F : Fin n → Op D} (hF : ∀ i, (F i).IsHermitian) {R : W n → Op D}
    (hR : ∀ x, density (R x)) (w : W n → ℝ) (hw : ∀ x, 0 ≤ w x) :
    ∃ M : Test (W n) D, IsPOVM M ∧ ∀ i,
      ∑ x, w x*(2*(sgn (x i)*(F i*R x).trace.re)-(F i*F i*R x).trace.re) ≤
        ∑ x, w x*score x i M (R x) := by
  let U (x : W n) := w x • R x
  obtain ⟨H,hH,h2,M,hM,hm⟩ := pretty_good (U := U) (fun x => (hR x).1.smul (hw x))
  refine ⟨M,hM,fun i => ?_⟩
  have he : H * marginal M i * H = marginal U i := by
    rw [marginal,pay_sandwich]
    simp only [hm,marginal]
  have hi := predictor (hF i)
    (show (marginal M i).IsHermitian from pay_herm (fun y => (hM.posSemidef y).isHermitian) _) hH
  rw [he,h2] at hi
  unfold U at hi
  rw [moment,moment] at hi
  have h3 : (F i*F i*∑ x, w x • R x).trace.re = ∑ x, w x*(F i*F i*R x).trace.re := by
    simp only [Finset.mul_sum,Matrix.mul_smul,trace_sum,trace_smul,Complex.re_sum,Complex.smul_re,
      smul_eq_mul]
  rw [h3] at hi
  refine le_trans (le_of_eq ?_) hi
  rw [Finset.mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun x _ => by ring

lemma collision_nonneg (h0 : 0 ≤ p) (h1 : p ≤ 1) : 0 ≤ copyCollision k p :=
  sum_nonneg fun l _ => mul_nonneg (Nat.cast_nonneg _) (div_nonneg
    (mul_nonneg (like_nonneg h0 h1 l) (flip_nonneg h0 h1 l))
    (add_nonneg (like_nonneg h0 h1 l) (flip_nonneg h0 h1 l)))

lemma soft_payoff (h2 : 1/2 ≤ p) (h1 : p ≤ 1) (hpa : p ≤ a) (ha : a ≤ 1) :
    1-2*copyCollision k p ≤ vote k (fun l => 2*soft k p l-soft k p l^2) a := by
  have h0 : 0 ≤ p := by linarith
  rw [← soft_mean h0 h1]
  refine vote_mono (fun l hl => ?_) h0 hpa ha
  have e1 := soft_step h2 h1 hl
  have e2 := soft_le (k := k) h0 h1 l
  nlinarith only [mul_nonneg (sub_nonneg.mpr e1) (sub_nonneg.mpr e2),sq_nonneg (soft k p l-soft k p (l+1))]

/-- For every prior the word error of one joint test is at most `n d_k`. -/
lemma copies_prior {ρ : W n → Op (W m)} (hρ : IsQRAC n m p ρ) (h2 : 1/2 ≤ p) (h1 : p ≤ 1)
    (w : W n → ℝ) (hw : ∀ x, 0 ≤ w x) :
    ∃ Q : Test (W n) (Fin k → W m), IsPOVM Q ∧
      (1-n*copyCollision k p)*(∑ x, w x) ≤ ∑ x, w x*pr Q (fun x => tensorCopy k (ρ x)) x x := by
  obtain ⟨A,hA⟩ := hρ.reflections
  let U := inc (Sum.inl : W m → W m ⊕ W m)
  have hu : Uᴴ*U = 1 := inc_iso Sum.inl_injective
  let R (x : W n) := tensorCopy k (liftR U (ρ x))
  have hR (x) : density (R x) := tensor_density (hA.density x)
  obtain ⟨M,hM,hm⟩ := prior_predictor (F := fun i => ballot (k := k) (A i) (soft k p))
    (fun i => ballot_herm (hA.herm i) _) hR w hw
  let T : Bank (Fin k → W m ⊕ W m) (Fin k → W m) := many fun _ => U
  have hT : Tᴴ*T = 1 := many_iso hu
  have hQ := hM.pull hT
  have hd (x) : density (tensorCopy k (ρ x)) := tensor_density (hρ.density x)
  refine ⟨_,hQ,?_⟩
  have e1 (x : W n) (i : Fin n) : 1-2*copyCollision k p ≤
      2*(sgn (x i)*(ballot (k := k) (A i) (soft k p)*R x).trace.re)-
        (ballot (k := k) (A i) (soft k p)*ballot (k := k) (A i) (soft k p)*R x).trace.re := by
    let a := (1+sgn (x i)*(A i*liftR U (ρ x)).trace.re)/2
    have ha : p ≤ a := by
      have := hA.bound i x
      change _ ≤ sgn (x i)*(A i*liftR U (ρ x)).trace.re at this
      unfold a; linarith only [this]
    have ha1 : a ≤ 1 := by
      have h3 := binary_score (Frame.split_projective (hA.herm i) (hA.square i)).1
        (hA.density x).2 (x i)
      have h4 := trace_mul_nonneg ((Frame.split_projective (hA.herm i) (hA.square i)).1.posSemidef
        (!x i)) (hA.density x).1
      have h5 := sum_trace_mul
        (Frame.split_projective (hA.herm i) (hA.square i)).1.sum_eq_one (hA.density x).2
      rw [ev,Frame.split_pay] at h3
      have h6 : (Frame.split (A i) (x i)*liftR U (ρ x)).trace.re+
          (Frame.split (A i) (!x i)*liftR U (ρ x)).trace.re = 1 := by
        rw [Fintype.sum_bool] at h5
        cases x i
        · rw [add_comm]; exact h5
        · exact h5
      unfold a
      change _*(A i*liftR U (ρ x)).trace.re = _ at h3
      linarith only [h3,h4,h6]
    rw [ballot_sq (hA.square i)]
    have h3 := ballot_value (k := k) (hA.herm i) (hA.density x) (soft k p) (x i)
    have h4 := ballot_value (k := k) (hA.herm i) (hA.density x) (fun l => soft k p l^2) (x i)
    change (_*R x).trace.re = vote k _ a at h3 h4
    rw [h3,h4]
    have h5 : sgn (x i)*vote k (fun l => soft k p (if x i = true then k-l else l)) a =
        vote k (soft k p) a := by
      cases x i
      · simp
      · have : vote k (fun l => soft k p (k-l)) a = vote k (fun l => -soft k p l) a :=
          vote_congr fun l hl => soft_reverse hl
        simp only [ite_true,this]
        rw [← vote_sum,← vote_sum,Finset.mul_sum]
        exact sum_congr rfl fun o _ => by rw [sgn_true]; ring
    have h6 : vote k (fun l => soft k p (if x i = true then k-l else l)^2) a =
        vote k (fun l => soft k p l^2) a := by
      refine vote_congr fun l hl => ?_
      split_ifs
      · rw [soft_reverse hl,neg_sq]
      · rfl
    rw [h5,h6]
    refine (soft_payoff h2 h1 ha ha1).trans_eq ?_
    rw [← vote_sum,← vote_sum,← vote_sum,Finset.mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun o _ => by ring
  have e2 (i : Fin n) : ∑ x, w x*bitError (pull T M) (fun x => tensorCopy k (ρ x)) x i ≤
      copyCollision k p*∑ x, w x := by
    have h3 := (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (e1 x i) (hw x)).trans (hm i)
    have h4 (x) : score x i M (R x) =
        1-2*bitError (pull T M) (fun x => tensorCopy k (ρ x)) x i := by
      have : R x = liftR T (tensorCopy k (ρ x)) := many_lift _ _
      rw [this,score_lift,score_bias (R := fun x => tensorCopy k (ρ x)) hQ (hd x).2,bias]
    simp only [h4,mul_sub,mul_one,sum_sub_distrib,mul_left_comm (w _) 2,← Finset.mul_sum,
      ← Finset.sum_mul] at h3
    linarith only [h3]
  have e3 (x : W n) : 1-pr (pull T M) (fun x => tensorCopy k (ρ x)) x x ≤
      ∑ i, bitError (pull T M) (fun x => tensorCopy k (ρ x)) x i := by
    rw [errors_dist,← pr_sum hQ (R := fun x => tensorCopy k (ρ x)) (x := x) (hd x).2,
      ← sum_erase_eq_sub (mem_univ x)]
    have h0 (y) := pr_nonneg hQ (R := fun x => tensorCopy k (ρ x)) (x := x) (hd x).1 y
    exact (sum_le_sum fun y hy =>
      le_mul_of_one_le_left (h0 y) (dist_one (ne_of_mem_erase hy))).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ =>
        mul_nonneg (Nat.cast_nonneg _) (h0 y))
  have h3 := sum_le_sum (s := univ) fun x _ => mul_le_mul_of_nonneg_left (e3 x) (hw x)
  have h4 := sum_le_sum (s := univ) fun i _ => e2 i
  simp only [Finset.mul_sum] at h3
  rw [sum_comm] at h3
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h4
  have h5 := h3.trans h4
  simp only [mul_sub,mul_one,sum_sub_distrib] at h5
  linarith only [h5]

/-! ### Lower bound -/

/-- The word after independent flips of probability `1-p`. -/
def blur (p : ℝ) (x : W n) : Op (W n) :=
  diagonal fun a => ((∏ i, if a i = x i then p else 1-p : ℝ) : ℂ)

lemma sum_words (f : Fin n → Bool → ℝ) : ∑ a : W n, ∏ i, f i (a i) = ∏ i, ∑ b, f i b := by
  rw [Finset.prod_univ_sum,Fintype.piFinset_univ]

lemma blur_density (h0 : 0 ≤ p) (h1 : p ≤ 1) (x : W n) : density (blur p x) := by
  constructor
  · refine posSemidef_diagonal_iff.mpr fun a => ?_
    have : 0 ≤ ∏ i, (if a i = x i then p else 1-p) :=
      prod_nonneg fun i _ => by split_ifs <;> linarith
    exact_mod_cast this
  · rw [blur,trace_diagonal,← Complex.ofReal_sum,sum_words fun i b => if b = x i then p else 1-p]
    have (i : Fin n) : ∑ b, (if b = x i then p else 1-p) = 1 := by
      rw [Fintype.sum_bool]; cases x i <;> simp
    rw [prod_congr rfl fun i _ => this i,prod_const_one,Complex.ofReal_one]

lemma blur_sep (i : Fin n) : ∃ M : Test Bool (W n), IsPOVM M ∧
    ∀ x, p ≤ (M (x i) * blur p x).trace.re := by
  let M (b : Bool) : Op (W n) := diagonal fun a => if a i = b then 1 else 0
  refine ⟨M,⟨fun b => posSemidef_diagonal_iff.mpr fun a => by split_ifs <;> simp,?_⟩,fun x => ?_⟩
  · rw [Fintype.sum_bool]
    ext a b
    simp only [M,Matrix.add_apply,diagonal_apply,Matrix.one_apply]
    by_cases h : a = b
    · subst b; cases a i <;> simp
    · simp [h]
  · let f (j : Fin n) (b : Bool) : ℝ :=
      (if b = x j then p else 1-p)*(if j = i then (if b = x j then 1 else 0) else 1)
    have e : (M (x i) * blur p x).trace.re = ∑ a : W n, ∏ j, f j (a j) := by
      rw [blur,diagonal_mul_diagonal,trace_diagonal,Complex.re_sum]
      refine sum_congr rfl fun a _ => ?_
      unfold f
      rw [prod_mul_distrib,Fintype.prod_ite_eq']
      split_ifs
      · rw [one_mul,mul_one,Complex.ofReal_re]
      · simp
    rw [e,sum_words]
    have hf (j) : ∑ b, f j b = if j = i then p else 1 := by
      unfold f
      rw [Fintype.sum_bool]
      by_cases hj : j = i <;> cases x j <;> simp [hj]
    simp only [hf,Fintype.prod_ite_eq']
    exact le_rfl

omit [Fintype D] in
lemma tensor_diagonal (d : D → ℝ) : tensorCopy k (diagonal fun a => (d a : ℂ)) =
    diagonal fun a => ((∏ c, d (a c) : ℝ) : ℂ) := by
  ext a b
  rw [tensorCopy,Matrix.of_apply,diagonal_apply]
  split_ifs with h
  · subst h; simp
  · obtain ⟨c,hc⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ c) (by rw [diagonal_apply,ite_eq_right hc])

/-- Total weight of the better hypothesis over all samples of one bit. -/
lemma best_total (p : ℝ) :
    ∑ o : W k, max (copyLike k p (ones o)) (copyFlip k p (ones o)) = 2*(1-copyError k p) := by
  rw [sum_ones fun l => max (copyLike k p l) (copyFlip k p l)]
  have h1 := like_total (k := k) p
  have h2 := flip_total (k := k) p
  have h3 : ∑ l ∈ range (k+1), (k.choose l:ℝ)*max (copyLike k p l) (copyFlip k p l) =
      ∑ l ∈ range (k+1), (k.choose l:ℝ)*copyLike k p l+
        ∑ l ∈ range (k+1), (k.choose l:ℝ)*copyFlip k p l-
        ∑ l ∈ range (k+1), (k.choose l:ℝ)*min (copyLike k p l) (copyFlip k p l) := by
    rw [← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun l _ => ?_
    rw [← mul_add,← mul_sub,← max_add_min (copyLike k p l) (copyFlip k p l),add_sub_cancel_right]
  rw [h3,h1,h2,copyError]
  ring

/-- Coordinatewise majority is optimal for the blurred word. -/
lemma blur_cap (h0 : 0 ≤ p) (h1 : p ≤ 1) {M : Test (W n) (Fin k → W n)} (hM : IsPOVM M) :
    ∃ x, (M x * tensorCopy k (blur p x)).trace.re ≤ (1-copyError k p)^n := by
  let mx (o : W k) : ℝ := max (copyLike k p (ones o)) (copyFlip k p (ones o))
  let L (x : W n) (a : Fin k → W n) : ℝ := ∏ c, ∏ i, if a c i = x i then p else 1-p
  have hL (x a) : L x a ≤ ∏ i, mx fun c => a c i := by
    unfold L
    rw [prod_comm]
    refine prod_le_prod₀ (fun i _ => prod_nonneg fun c _ => by split_ifs <;> linarith) fun i _ => ?_
    cases x i
    · refine le_trans (le_of_eq ?_) (le_max_left _ _)
      rw [copyLike,← prod_ones]
      exact prod_congr rfl fun c _ => by cases a c i <;> simp
    · refine le_trans (le_of_eq ?_) (le_max_right _ _)
      rw [copyFlip,mul_comm,← prod_ones]
  have e (x) : (M x * tensorCopy k (blur p x)).trace.re = ∑ a, (M x a a).re*L x a := by
    rw [blur,tensor_diagonal,trace,Complex.re_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [diag_apply,mul_diagonal,Complex.re_mul_ofReal]
  have hd (x a) : 0 ≤ (M x a a).re := (Complex.le_def.mp (hM.posSemidef x).diag_nonneg).1
  have ht (a) : ∑ x, (M x a a).re = 1 := by
    have := congrArg (fun X : Op (Fin k → W n) => (X a a).re) hM.sum_eq_one
    simpa [Matrix.sum_apply] using this
  have hs : ∑ x, (M x * tensorCopy k (blur p x)).trace.re ≤ (2*(1-copyError k p))^n := by
    simp only [e]
    calc
      _ ≤ ∑ x, ∑ a, (M x a a).re*∏ i, mx fun c => a c i :=
        sum_le_sum fun x _ => sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hL x a) (hd x a)
      _ = ∑ a : Fin k → W n, ∏ i, mx fun c => a c i := by
        rw [sum_comm]
        exact sum_congr rfl fun a _ => by rw [← Finset.sum_mul,ht,one_mul]
      _ = ∑ a : Fin n → W k, ∏ i, mx (a i) :=
        (Equiv.piComm fun (_ : Fin k) (_ : Fin n) => Bool).sum_comp fun a => ∏ i, mx (a i)
      _ = ∏ _i : Fin n, ∑ o, mx o := by rw [Finset.prod_univ_sum,Fintype.piFinset_univ]
      _ = _ := by rw [prod_const,card_univ,Fintype.card_fin,best_total]
  obtain ⟨x,-,hx⟩ := exists_le_of_sum_le (s := (univ : Finset (W n)))
    (g := fun _ => (1-copyError k p)^n) univ_nonempty (hs.trans_eq (by
      rw [sum_const,card_univ,nsmul_eq_mul,mul_pow]; simp [W]))
  exact ⟨x,hx⟩

end FrontierB.Copies
open FrontierB.Copies FrontierB.Word
variable {k n m : ℕ} {p : ℝ}

/-- `k` coherent copies of any code have one joint test of word error at most `n d_k`. -/
theorem multiCopy_word_error_upper {ρ : W n → Op (W m)} (hρ : IsQRAC n m p ρ) (hp : 1/2 ≤ p)
    (hp1 : p ≤ 1) : ∃ Q, IsPOVM Q ∧
      ∀ x, wordError Q (multiCopy k ρ) x ≤ min 1 (n*copyCollision k p) := by
  rcases min_choice (1:ℝ) (n*copyCollision k p) with h | h
  · rw [h]
    refine ⟨_,fair_povm,fun x => sub_le_self _ (trace_mul_nonneg (fair_povm.posSemidef x) ?_)⟩
    exact (tensor_psd (hρ.density x).1).submatrix _
  · rw [h]
    obtain ⟨Q,hQ,hq⟩ := word_minimax (fun x => tensorCopy k (ρ x))
      (copies_prior (k := k) hρ hp hp1)
    refine ⟨_,povm_reindex hQ (copyEquiv k m).symm,fun x => ?_⟩
    have h1 := hq x
    rw [wordError] at h1 ⊢
    unfold multiCopy
    rwa [trace_reindex,submatrix_submatrix,(copyEquiv k m).symm_comp_self,submatrix_id_id]

/-- Independently flipped bits force word error `1-(1-e_k)^n` on `k` copies. -/
theorem multiWordObstruction_blur (h0 : 0 ≤ p) (hp1 : p ≤ 1) (hm : n ≤ m) :
    multiWordObstruction k n m p (1-(1-copyError k p)^n) := by
  obtain ⟨T,hT,hρ⟩ := place (m := m) (blur_density (n := n) h0 hp1) blur_sep (by
    simpa [W] using Nat.pow_le_pow_right (by norm_num : 0 < 2) hm)
  refine ⟨_,hρ,fun Q hQ => ?_⟩
  obtain ⟨x,hx⟩ := blur_cap h0 hp1
    ((povm_reindex hQ (copyEquiv k m)).pull (many_iso (k := k) hT))
  refine ⟨x,?_⟩
  rw [wordError]
  unfold multiCopy
  rw [trace_reindex,many_lift,pull_prob]
  exact sub_le_sub_left hx 1

lemma multiWordObstruction_le {t : ℝ} (hp : 1/2 ≤ p) (hp1 : p ≤ 1)
    (h : multiWordObstruction k n m p t) : t ≤ min 1 (n*copyCollision k p) := by
  obtain ⟨ρ,hρ,hQ⟩ := h
  obtain ⟨Q,h,hq⟩ := multiCopy_word_error_upper (k := k) hρ hp hp1
  obtain ⟨x,hx⟩ := hQ Q h
  exact hx.trans (hq x)

/-- The finite `k`-copy whole-word bracket at every length, memory and success. -/
theorem worstMultiWordError_bounds (k : ℕ) (hp : 1/2 ≤ p) (hp1 : p ≤ 1) (hm : n ≤ m) :
    1-(1-copyError k p)^n ≤ worstMultiWordError k n m p ∧
      worstMultiWordError k n m p ≤ min 1 (n*copyCollision k p) := by
  refine ⟨le_csSup ⟨_,fun _ => multiWordObstruction_le hp hp1⟩
    (multiWordObstruction_blur (by linarith) hp1 hm),?_⟩
  exact Real.sSup_le (fun _ => multiWordObstruction_le hp hp1)
    (le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) (collision_nonneg (by linarith) hp1)))

end C24
end
