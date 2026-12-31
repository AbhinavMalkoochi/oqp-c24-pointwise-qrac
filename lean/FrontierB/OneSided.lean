import FrontierB.RankEndpoint
import Frontier.SharpFilter
import Frontier.ScalingFilter

/-! The one-sided filter. The skew-Hermitian part of a correction is free, and
choosing it in the eigenbasis of the average state halves the variance of the
symmetric correction. The resulting guarantee has `4nε` in place of `8nε`. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24
namespace FrontierB.OneSided
open Frontier FrontierB.Endpoint
variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ} {A X Y : Fin n → Op D} {H : Op D}
  {M : Test (W n) D} {u : ℝ}

/-- The weights of the least one-sided amplitude. -/
def share (a b : ℝ) : ℝ := if a^2+b^2 = 0 then 1 else 2*a^2/(a^2+b^2)

lemma share_add (a b : ℝ) : share a b + share b a = 2 := by
  unfold share
  rw [add_comm (b^2)]
  split
  · norm_num
  · rename_i h
    field_simp

lemma share_cost {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    b^2*(share a b)^2+a^2*(share b a)^2 ≤ 2*(a*b) := by
  unfold share
  rw [add_comm (b^2)]
  split
  · rename_i h
    have h1 : a = 0 := by nlinarith only [h,sq_nonneg a,sq_nonneg b]
    have h2 : b = 0 := by nlinarith only [h,sq_nonneg a,sq_nonneg b]
    rw [h1,h2]; norm_num
  · rename_i h
    have hp : 0 < a^2+b^2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
    have e : b^2*(2*a^2/(a^2+b^2))^2+a^2*(2*b^2/(a^2+b^2))^2 = 4*(a^2*b^2)/(a^2+b^2) := by
      field_simp
      ring
    rw [e,div_le_iff₀ hp]
    nlinarith only [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (a-b))]

/-- Diagonal form of the one-sided amplitude. -/
lemma diagonal_amplitude {h : D → ℝ} (hh : ∀ i, 0 ≤ h i) {Z : Op D} (hz : Z.IsHermitian) :
    ∃ X : Op D, X+Xᴴ = (2:ℝ) • Z ∧
      (Xᴴ*X*(diagonal (fun i => (h i:ℂ))*diagonal (fun i => (h i:ℂ)))).trace.re ≤
        (Z*diagonal (fun i => (h i:ℂ))*Z*diagonal (fun i => (h i:ℂ))).trace.re := by
  have hc (i j) : star (Z j i) = Z i j := congrFun (congrFun hz i) j
  let X : Op D := Matrix.of fun i j => (share (h i) (h j):ℂ)*Z i j
  have hx (i j) : X i j = (share (h i) (h j):ℂ)*Z i j := rfl
  refine ⟨X,?_,?_⟩
  · ext i j
    have hs : (share (h i) (h j):ℂ)+share (h j) (h i) = 2 := by exact_mod_cast share_add _ _
    simp only [Matrix.add_apply,conjTranspose_apply,hx,star_mul',hc,Complex.star_def,
      Complex.conj_ofReal,Matrix.smul_apply,Complex.real_smul]
    push_cast
    linear_combination Z i j*hs
  · let q (i j : D) := Complex.normSq (Z i j)
    have hq (i j) : q i j = q j i := by
      unfold q
      rw [← hc i j,Complex.star_def,Complex.normSq_conj]
    have h1 : (Xᴴ*X*(diagonal (fun i => (h i:ℂ))*diagonal (fun i => (h i:ℂ)))).trace.re =
        ∑ j, ∑ i, h j^2*(share (h i) (h j))^2*q i j := by
      rw [diagonal_mul_diagonal]
      simp only [trace,diag_apply,mul_diagonal,Complex.re_sum]
      simp only [Matrix.mul_apply,Complex.re_sum,Finset.sum_mul,conjTranspose_apply]
      refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
      have e : star (X i j)*X i j*((h j:ℂ)*h j) =
          ((h j^2*(share (h i) (h j))^2*q i j:ℝ):ℂ) := by
        simp only [hx,star_mul',Complex.star_def,Complex.conj_ofReal]
        have hm := Complex.normSq_eq_conj_mul_self (z := Z i j)
        push_cast
        unfold q
        rw [hm]
        ring
      rw [e,Complex.ofReal_re]
    have h2 : (Z*diagonal (fun i => (h i:ℂ))*Z*diagonal (fun i => (h i:ℂ))).trace.re =
        ∑ j, ∑ i, h i*h j*q i j := by
      simp only [trace,diag_apply,mul_diagonal,Complex.re_sum]
      simp only [Matrix.mul_apply (M := Z*_),mul_diagonal,Complex.re_sum,Finset.sum_mul]
      refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
      have e : Z j i*h i*Z i j*h j = ((h i*h j*q i j:ℝ):ℂ) := by
        have hm := Complex.normSq_eq_conj_mul_self (z := Z i j)
        rw [← hc j i,Complex.star_def]
        push_cast
        unfold q
        rw [hm]
        ring
      rw [e,Complex.ofReal_re]
    have h3 : ∑ j, ∑ i, h j^2*(share (h i) (h j))^2*q i j =
        ∑ j, ∑ i, h i^2*(share (h j) (h i))^2*q i j := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hq]
    have h4 : 2*(∑ j, ∑ i, h j^2*(share (h i) (h j))^2*q i j) ≤
        2*(∑ j, ∑ i, h i*h j*q i j) := by
      conv_lhs => rw [two_mul]; rhs; rw [h3]
      rw [← sum_add_distrib,Finset.mul_sum]
      refine sum_le_sum fun j _ => ?_
      rw [← sum_add_distrib,Finset.mul_sum]
      refine sum_le_sum fun i _ => ?_
      have hs := mul_le_mul_of_nonneg_right (share_cost (hh i) (hh j))
        (Complex.normSq_nonneg (Z i j))
      change _ ≤ 2*(h i*h j*Complex.normSq (Z i j))
      unfold q
      linarith only [hs]
    rw [h1,h2]
    linarith only [h4]

/-- A Hermitian operator is the Hermitian part of an amplitude of variance at
most `Tr(HZHZ)` in the unnormalized state `H²`. -/
lemma amplitude (hh : H.PosSemidef) {Z : Op D} (hz : Z.IsHermitian) :
    ∃ X : Op D, X+Xᴴ = (2:ℝ) • Z ∧ (Xᴴ*X*(H*H)).trace.re ≤ (Z*H*Z*H).trace.re := by
  let U : Op D := hh.isHermitian.eigenvectorUnitary
  let h := hh.isHermitian.eigenvalues
  let Δ : Op D := diagonal fun i => (h i:ℂ)
  have hU : Uᴴ*U = 1 := Unitary.coe_star_mul_self hh.isHermitian.eigenvectorUnitary
  have hV : U*Uᴴ = 1 := Unitary.coe_mul_star_self hh.isHermitian.eigenvectorUnitary
  have hd : H = U*Δ*Uᴴ := by
    have hs := hh.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    exact hs
  have hz' : (Uᴴ*Z*U).IsHermitian := by
    rw [IsHermitian,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,hz.eq,
      Matrix.mul_assoc]
  obtain ⟨X,hX,hc⟩ := diagonal_amplitude (fun i => hh.eigenvalues_nonneg i) hz'
  have hl (P Q : Op D) : U*P*Uᴴ*(U*Q*Uᴴ) = U*(P*Q)*Uᴴ := by
    calc
      _ = U*P*(Uᴴ*U)*Q*Uᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU,Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have ht (P : Op D) : (U*P*Uᴴ).trace = P.trace := by
    rw [trace_mul_cycle,hU,Matrix.one_mul]
  have hzz : Z = U*(Uᴴ*Z*U)*Uᴴ := by
    calc
      _ = (U*Uᴴ)*Z*(U*Uᴴ) := by rw [hV,Matrix.one_mul,Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hs : (U*X*Uᴴ)ᴴ = U*Xᴴ*Uᴴ := by
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  refine ⟨U*X*Uᴴ,?_,?_⟩
  · rw [hs,← add_mul,← mul_add,hX,Matrix.mul_smul,Matrix.smul_mul,← hzz]
  · rw [hs]
    have e1 : U*Xᴴ*Uᴴ*(U*X*Uᴴ)*(H*H) = U*(Xᴴ*X*(Δ*Δ))*Uᴴ := by
      rw [hd,hl,hl,hl]
    have e2 : Z*H*Z*H = U*((Uᴴ*Z*U)*Δ*(Uᴴ*Z*U)*Δ)*Uᴴ := by
      conv_lhs => rw [hzz,hd]
      rw [hl,hl,hl]
    rw [e1,e2,ht,ht]
    exact hc

/-! ### The non-Hermitian square measurement -/

def cross (X : Fin n → Op D) : Op D := ∑ i, (X i)ᴴ*X i

omit [DecidableEq D] in
lemma cross_psd (X : Fin n → Op D) : (cross X).PosSemidef :=
  posSemidef_sum _ fun _ _ => posSemidef_conjTranspose_mul_self _

omit [Fintype D] [DecidableEq D] in
lemma signSum_star (X : Fin n → Op D) (y : W n) :
    (signSum X y)ᴴ = signSum (fun i => (X i)ᴴ) y := by
  simp [signSum,conjTranspose_sum,conjTranspose_smul]

omit [DecidableEq D] in
lemma second (X Y : Fin n → Op D) :
    ∑ y : W n, signSum X y*signSum Y y = ((2:ℝ)^n) • ∑ i, X i*Y i := by
  have he (y : W n) : signSum X y*signSum Y y = ∑ i, (sgn (y i) • signSum X y)*Y i := by
    conv_lhs => rhs; unfold signSum
    simp only [Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul]
  simp_rw [he]
  rw [sum_comm]
  simp only [← Finset.sum_mul,signSum_first]
  simp only [Matrix.smul_mul,Finset.smul_sum]

omit [DecidableEq D] in
lemma third (X Y : Fin n → Op D) (i : Fin n) :
    ∑ y : W n, sgn (y i) • (signSum X y*signSum Y y) = 0 := by
  let e : Equiv.Perm (W n) := Function.Involutive.toPerm (fun y j => !(y j))
    (by intro y; funext j; simp)
  have he (Z : Fin n → Op D) (y : W n) : signSum Z (e y) = -signSum Z y := by
    change signSum Z (fun j => !(y j)) = _
    simp [signSum]
  have hh := Equiv.sum_comp e (fun y => sgn (y i) • (signSum X y*signSum Y y))
  have hs (y : W n) : sgn (e y i) = -sgn (y i) := sgn_not _
  simp only [he,hs,neg_mul_neg,neg_smul,sum_neg_distrib] at hh
  ext a b
  have h := congrArg (fun A => A a b) hh
  simp only [Matrix.neg_apply] at h
  exact neg_eq_self.mp h

def test (X : Fin n → Op D) (u : ℝ) (y : W n) : Op D :=
  ((2:ℝ)^n)⁻¹ • ((1+u • signSum X y)ᴴ*(1+u • signSum X y))

lemma test_expand (X : Fin n → Op D) (u : ℝ) (y : W n) :
    test X u y = ((2:ℝ)^n)⁻¹ • (1 + u • signSum (fun i => X i+(X i)ᴴ) y +
      u^2 • (signSum (fun i => (X i)ᴴ) y*signSum X y)) := by
  have he : signSum (fun i => X i+(X i)ᴴ) y = signSum X y+signSum (fun i => (X i)ᴴ) y := by
    simp only [signSum,smul_add,sum_add_distrib]
  unfold test
  rw [conjTranspose_add,conjTranspose_one,conjTranspose_smul,star_trivial,signSum_star,he,add_mul,
    Matrix.one_mul,mul_add,Matrix.mul_one,smul_mul_smul_comm]
  module

lemma test_sum (X : Fin n → Op D) (u : ℝ) : ∑ y, test X u y = 1 + u^2 • cross X := by
  simp only [test_expand,← Finset.smul_sum,sum_add_distrib,signSum_zero,smul_zero,add_zero,
    second,sum_const,card_univ,card_words,← Nat.cast_smul_eq_nsmul ℝ]
  push_cast
  rw [smul_comm (u^2),← smul_add,inv_smul_smul₀ (by positivity)]
  rfl

lemma test_marginal (X : Fin n → Op D) (u : ℝ) (i : Fin n) :
    marginal (test X u) i = u • (X i+(X i)ᴴ) := by
  have he (y : W n) : sgn (y i) • test X u y = ((2:ℝ)^n)⁻¹ •
      (sgn (y i) • (1:Op D) + u • (sgn (y i) • signSum (fun i => X i+(X i)ᴴ) y) +
        u^2 • (sgn (y i) • (signSum (fun i => (X i)ᴴ) y*signSum X y))) := by
    rw [test_expand]
    module
  simp only [marginal,pay,he,← Finset.smul_sum,← Finset.sum_smul,sum_add_distrib,sum_sgn_n,
    zero_smul,signSum_first,third,smul_zero,zero_add,add_zero]
  rw [smul_comm u,inv_smul_smul₀ (by positivity)]

/-- Normalize the square measurement together with the original one. -/
def decode (X : Fin n → Op D) (M : Test (W n) D) (u : ℝ) (G : Op D) (y : W n) : Op D :=
  (1+2*u)⁻¹ • (G*(test X u y+(2*u) • M y)*G)

variable {G : Op D}

lemma decode_povm (hf : IsFilter G (cross X) u) (hm : IsPOVM M) (hu : 0 ≤ u) :
    IsPOVM (decode X M u G) := by
  refine ⟨fun y => ?_,?_⟩
  · have ht : (test X u y).PosSemidef :=
      (posSemidef_conjTranspose_mul_self _).smul (by positivity)
    have h := (ht.add ((hm.posSemidef y).smul (show 0 ≤ 2*u by positivity))).mul_mul_conjTranspose_same G
    rw [hf.herm.eq] at h
    exact h.smul (by positivity)
  · have hs : ∑ y, (test X u y+(2*u) • M y) = (1+2*u) • (1:Op D)+u^2 • cross X := by
      rw [sum_add_distrib,test_sum,← Finset.smul_sum,hm.sum_eq_one]
      module
    unfold decode
    rw [← Finset.smul_sum,← Finset.sum_mul,← Finset.mul_sum,hs,hf.normalize,
      inv_smul_smul₀ (by positivity)]

lemma decode_marginal {i : Fin n} (hX : X i+(X i)ᴴ = (2:ℝ) • residual A M i) :
    marginal (decode X M u G) i = (2*u/(1+2*u)) • (G*A i*G) := by
  have h1 : marginal (fun y => test X u y+(2*u) • M y) i = (2*u) • A i := by
    have h : marginal (fun y => test X u y+(2*u) • M y) i =
        marginal (test X u) i+(2*u) • marginal M i := by
      simp only [marginal,pay,smul_add,sum_add_distrib,Finset.smul_sum,smul_comm (sgn _)]
    rw [h,test_marginal,hX,residual]
    module
  have he : marginal (decode X M u G) i =
      (1+2*u)⁻¹ • (G*marginal (fun y => test X u y+(2*u) • M y) i*G) := by
    rw [marginal,marginal,pay_sandwich]
    simp only [pay,decode,Finset.smul_sum,smul_comm (sgn _)]
  rw [he,h1,Matrix.mul_smul,Matrix.smul_mul,smul_smul,← div_eq_inv_mul]

variable {R : W n → Op D} {p c : ℝ}

/-- The least amplitudes have average variance at most `4n(1-p)`. -/
lemma variance (h : Reflections A R (2*p-1)) (w : W n → ℝ) (hw : ∀ x, 0 ≤ w x) :
    ∃ (M : Test (W n) D) (X : Fin n → Op D), IsPOVM M ∧
      (∀ i, X i+(X i)ᴴ = (2:ℝ) • residual A M i) ∧
      ∑ x, w x*(cross X*R x).trace.re ≤ 4*n*(1-p)*∑ x, w x := by
  let U := fun x => w x • R x
  obtain ⟨H,hH,h2,M,hM,hm⟩ := pretty_good (U := U) (fun x => (h.density x).1.smul (hw x))
  have htr : (H*H).trace.re = ∑ x, w x := by
    rw [h2,trace_sum,Complex.re_sum]
    exact sum_congr rfl fun x _ => by
      rw [show U x = w x • R x from rfl,trace_smul,Complex.smul_re,(h.density x).2,
        Complex.one_re,smul_eq_mul,mul_one]
  have hres (i) : (residual A M i).IsHermitian := (h.herm i).sub (hM.marginal_herm i)
  choose X hX hc using fun i => amplitude hH (hres i)
  refine ⟨M,X,hM,hX,?_⟩
  have hi (i : Fin n) : ((X i)ᴴ*X i*(H*H)).trace.re ≤ 4*(1-p)*∑ x, w x := by
    have ha : (1-A i*A i).PosSemidef := by rw [h.square,sub_self]; exact PosSemidef.zero
    have h1 := (comm_pos (h.herm i) hH.isHermitian).trans (contract_cost ha hH.isHermitian)
    have h3 := (comm_pos (hM.marginal_herm i) hH.isHermitian).trans
      (contract_cost (hM.variance i) hH.isHermitian)
    have hb : H*marginal M i*H = marginal U i := by simp only [marginal,pay_sandwich,hm]
    have hl : (∑ x, w x)*(2*p-1) ≤ (A i*H*marginal M i*H).trace.re := by
      have he : A i*H*marginal M i*H = A i*marginal U i := by
        rw [← hb]; simp only [Matrix.mul_assoc]
      rw [he,moment,Finset.sum_mul]
      exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h.bound i x) (hw x)
    have he := expand (marginal M i) (A i) H 1
    rw [one_smul,crossed (A i) (marginal M i) H] at he
    refine (hc i).trans ?_
    unfold residual
    rw [he]
    rw [htr] at h1 h3
    linarith only [h1,h3,hl]
  have hsum := sum_le_sum (s := univ) fun i _ => hi i
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  have he : ∑ x, w x*(cross X*R x).trace.re = ∑ i, ((X i)ᴴ*X i*(H*H)).trace.re := by
    rw [show ∑ i, ((X i)ᴴ*X i*(H*H)).trace.re = (cross X*(H*H)).trace.re by
      simp only [cross,Finset.sum_mul,trace_sum,Complex.re_sum],h2]
    simp only [U,Finset.mul_sum,Matrix.mul_smul,trace_sum,trace_smul,Complex.re_sum,
      Complex.smul_re,smul_eq_mul]
  rw [he]
  linarith only [hsum]

lemma filtered (h : Reflections A R (2*p-1)) (hp : p < 1) (hu : 0 ≤ u) (hc : 1 ≤ 2*c)
    (he : c^2*(1+u^2/(1+2*u)*(4*n*(1-p))) = 1) :
    ∃ Q, IsPOVM Q ∧ ∀ x i,
      (2*u/(1+2*u))*(c^2*(1-4*√(1-p)-2*(1-p))) ≤ score x i Q (R x) := by
  apply minimax_pairs
  intro w hw
  let π := fun x => ∑ i, w x i
  have hπ (x) : 0 ≤ π x := sum_nonneg fun i _ => hw x i
  obtain ⟨M,X,hM,hX,hE⟩ := variance h π hπ
  let K := 4*(n:ℝ)*(1-p)
  obtain ⟨G,hG⟩ := sharpFilter_exists (cross_psd X) hu hc he
  let Q := decode X M u G
  let v := 2*u/(1+2*u)
  let d := c^2*(1-4*√(1-p)-2*(1-p))
  let e := c^4*(u^2/(1+2*u))
  let F (x) := (cross X*R x).trace.re
  have hv : 0 ≤ v := by unfold v; positivity
  have hd : 0 ≤ e := by unfold e; positivity
  have hi (x i) : v*(d-e*(F x-K)) ≤ score x i Q (R x) := by
    let B := sgn (x i) • A i
    have hh : B.IsHermitian := hermScale (h.herm i) _
    have h2 : B*B = 1 := by unfold B; rw [smul_mul_smul_comm,sgn_mul_self,one_smul,h.square]
    have hb : 1-2*(1-p) ≤ (B*R x).trace.re := by
      rw [show B = sgn (x i) • A i from rfl,Matrix.smul_mul,trace_smul,
        Complex.smul_re,smul_eq_mul]
      linarith only [h.bound i x]
    have ht := hG.ev hh h2 (h.density x).1 (h.density x).2 (sub_pos.mpr hp) hu hb
    apply (mul_le_mul_of_nonneg_left ht hv).trans_eq
    change _ = sgn (x i)*(marginal Q i*R x).trace.re
    unfold Q
    rw [decode_marginal (hX i)]
    simp only [v,B,Matrix.smul_mul,Matrix.mul_smul,trace_smul,Complex.smul_re,smul_eq_mul]
    ring
  refine ⟨Q,decode_povm hG.toIsFilter hM hu,?_⟩
  change (∑ x, π x)*(v*d) ≤ ∑ x, ∑ i, w x i*score x i Q (R x)
  calc
    _ ≤ ∑ x, π x*(v*(d-e*(F x-K))) := by
      have haux : ∑ x, π x*F x ≤ K*∑ x, π x := hE
      have hsum (x) : π x*(v*(d-e*(F x-K))) = π x*(v*d)+(v*e)*(K*π x-π x*F x) := by ring
      simp only [hsum,sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,sum_sub_distrib]
      exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg hv hd) (sub_nonneg.mpr haux))
    _ ≤ _ := by
      apply sum_le_sum
      intro x _
      rw [show π x = ∑ i, w x i from rfl,Finset.sum_mul]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hi x i) (hw x i)

end FrontierB.OneSided
open Frontier FrontierB.OneSided

/-- One joint measurement of bias `(1-4√(1-p)-2(1-p))/(1+2√(n(1-p)))` for every
mixed code, with no restriction on the memory. -/
theorem one_sided_filter (n m : ℕ) (p : ℝ) (hp : 1/2 ≤ p) (hp' : p ≤ 1)
    (ρ : W n → Op (W m)) (hρ : IsQRAC n m p ρ) :
    ∃ Q, IsPOVM Q ∧ ∀ x i,
      (1-4*√(1-p)-2*(1-p))/(1+2*√(n*(1-p))) ≤ bias Q ρ x i := by
  by_cases hn : n = 0
  · subst n; exact ⟨fair 0 _,fair_povm,fun _ i => Fin.elim0 i⟩
  rcases hp'.eq_or_lt with h|h
  · subst p
    obtain ⟨M,hM,hx⟩ := universal_upper_bound_povm n m 1 hp le_rfl ρ hρ
    refine ⟨M,hM,fun x i => ?_⟩
    have he := (hx x i).2.1
    norm_num at he
    norm_num [bias]
    linarith
  let a := √((n:ℝ)*(1-p))
  have ha : 0 < a := by
    have : 0 < 1-p := by linarith
    have : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    unfold a
    positivity
  obtain ⟨u,c,hu,hc,he,hv⟩ := parameters ha
  have hK : 4*(n:ℝ)*(1-p) = 4*a^2 := by
    rw [show a = √((n:ℝ)*(1-p)) from rfl,Real.sq_sqrt
      (mul_nonneg (by positivity) (sub_nonneg.mpr h.le))]
    ring
  apply from_dilation hρ
  intro E _ _ A R hr
  rw [← hK] at he
  obtain ⟨Q,hQ,hx⟩ := filtered hr h hu hc he
  refine ⟨Q,hQ,fun x i => (hx x i).trans' (le_of_eq ?_)⟩
  rw [← mul_assoc,hv]
  ring

/-- The same bound in terms of the separate error `ε`. -/
theorem one_sided_filter_error (n m : ℕ) (_hn : 1 ≤ n) (ε : ℝ) (he : 0 < ε) (he' : ε ≤ 1/2)
    (ρ : W n → Op (W m)) (hρ : IsQRAC n m (1-ε) ρ) :
    ∃ Q, IsPOVM Q ∧ ∀ x i, (1-4*√ε-2*ε)/(1+2*√(n*ε)) ≤ bias Q ρ x i := by
  simpa only [sub_sub_cancel] using
    one_sided_filter n m (1-ε) (by linarith) (by linarith) ρ hρ

open Filter Topology Frontier.Noise in
/-- Scaling form at `ε=λ/n`: the limiting bias is at least `1/(1+2√λ)`. -/
theorem one_sided_filter_scaling (lam : ℝ) (hl : 0 ≤ lam) :
    1/(1+2*√lam) ≤ asymptoticLowerBias lam := by
  let f (n : ℕ) := (1-4*√(lam/n)-2*(lam/n))/(1+2*√lam)
  have hf : Tendsto f atTop (𝓝 (1/(1+2*√lam))) := by
    have h := scaled_tends_zero lam
    simpa only [f,Real.sqrt_zero,mul_zero,sub_zero] using
      (((h.sqrt.const_mul 4).const_sub 1).sub (h.const_mul 2)).div_const (1+2*√lam)
  refine (limit_bounds hf (tendsto_const_nhds (x := (1:ℝ))) ?_ ?_).1
  · filter_upwards [eventually_valid lam] with n he
    have hn : 0 < n := by omega
    have h0 : 0 ≤ lam/n := by positivity
    suffices worstError n (lam/n) ≤ (1-f n)/2 by linarith
    rw [worstError_le_iff hn h0]
    intro m ρ hρ
    obtain ⟨Q,hQ,hx⟩ := one_sided_filter n m (1-lam/n)
      (by linarith only [he.2]) (by linarith only [h0]) ρ hρ
    have hi : (n:ℝ)*(lam/n) = lam := by field_simp
    refine ⟨Q,hQ,fun x i => ?_⟩
    have h : f n ≤ 1-2*bitError Q ρ x i := by
      simpa only [sub_sub_cancel,hi,bias,f] using hx x i
    linarith only [h]
  · filter_upwards [eventually_valid lam] with n he
    have hh := (Frontier.Noise.range (by omega : 0 < n) (by positivity : 0 ≤ lam/n)).1
    exact sub_le_self 1 (by positivity)

open Filter Topology in
/-- After rescaling by `√λ` the lower constant tends to `1/2`. -/
theorem one_sided_filter_constant :
    Tendsto (fun lam : ℝ => √lam*(1/(1+2*√lam))) atTop (𝓝 (1/2)) := by
  have h : Tendsto (fun lam : ℝ => 1/((√lam)⁻¹+2)) atTop (𝓝 (1/(0+2))) :=
    tendsto_const_nhds.div ((tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).add_const 2)
      (by norm_num)
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with lam hl
  have : 0 < √lam := Real.sqrt_pos.mpr hl
  field_simp

end C24
end
