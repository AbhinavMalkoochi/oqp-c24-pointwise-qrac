import Pure.Converse
import Pure.Transport

/-! # Pure-state pointwise QRAC obstruction

The special inputs determine the lower bound even for coherent measurements.
The score of the constructed joint decoder is at least the smaller of the separate
bias and the converse cap. This yields exact minimax error for the finite example.

The proofs below assemble the code, select parameters, prove tensor stability,
and conclude with the public statements.
-/

/-! ## Assembly, dimension and suffix estimates -/


open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24
variable {k t u q c s : ℕ} {D : Type} [Fintype D] [DecidableEq D] {p : ℝ}

def cap (a : Mass) (k : ℕ) := a.h + a.w / √(k:ℝ)

namespace Scheme
variable (P : Scheme k t D) (a : Mass)

abbrev Label (k t : ℕ) := Fin k × Bool × W t
def input (v : Label k t) : W (k+t) := Fin.append (P.e.word v.1 v.2.1) v.2.2

lemma input_inj : Function.Injective P.input := by
  rintro ⟨j,s,z⟩ ⟨l,b,y⟩ h
  have hp : P.e.word j s = P.e.word l b := by
    funext i
    simpa only [input,Fin.append_left] using congrFun h (Fin.castAdd t i)
  have hz : z = y := by
    funext i
    simpa only [input,Fin.append_right] using congrFun h (Fin.natAdd k i)
  have hj := P.e.sep _ _ _ _ hp
  subst l
  have hs : s = b := by simpa only [P.e.self] using congrFun hp j
  rw [hs,hz]

def message (v : Label k t) : Op P.Space := ket (P.special a v.1 v.2.1) v.2.2
def read (g : Fin k → ℝ) := send (P.meter g) (fun y => Fin.append y.1 y.2)

lemma read_pre (g : Fin k → ℝ) (v : Label k t) (i : Fin k) :
    score (P.input v) (Fin.castAdd t i) (P.read g) (P.message a v) =
      if i = v.1 then a.h + a.w * g i else a.h + a.w := by
  rw [score,read,ev_send,input,Fin.append_left]
  simp only [Fin.append_left]
  exact P.pre a g v.1 v.2.1 v.2.2 i

def suffixOK (p : ℝ) := ∀ i, 2*p-1 ≤
    a.h * ((good P.A i).card / (P.A.card : ℝ)) +
    a.w * ((good P.L i).card / (P.L.card : ℝ))

lemma read_suf (g : Fin k → ℝ) (v : Label k t) (i : Fin t) (h : P.suffixOK a p) :
    2*p-1 ≤ score (P.input v) (Fin.natAdd k i) (P.read g) (P.message a v) := by
  rw [score,read,ev_send,input,Fin.append_right]
  simp only [Fin.append_right]
  exact (h i).trans_eq (P.suf a g v.1 v.2.1 v.2.2 i).symm

lemma performance (hk : 0 < k) (hp : 2*p-1 ≤ a.h + a.w) (hs : P.suffixOK a p) :
    Performance P.input (P.message a) p (cap a k) where
  norm v := (P.unit a v.1 v.2.1).state v.2.2
  sep i := by
    refine Fin.addCases ?_ ?_ i
    · intro j
      refine ⟨P.read (Pi.single j 1), (P.valid (g := Pi.single j 1)
        (by simp [Pi.single_apply])).send _,fun v => ?_⟩
      rw [read_pre,Pi.single_eq_same,mul_one,ite_self]
      exact hp
    · intro j
      exact ⟨P.read 0,(P.valid (g := 0) (by simp)).send _,fun v => P.read_suf a 0 v j hs⟩
  joint := by
    let g : Fin k → ℝ := fun _ => 1 / √(k:ℝ)
    have hg : ∑ i, g i ^ 2 ≤ 1 := by
      simp [g,show (k:ℝ) ≠ 0 by positivity]
    refine ⟨P.read g,(P.valid hg).send _,fun v i => ?_⟩
    refine Fin.addCases ?_ ?_ i
    · intro j
      rw [read_pre]
      split
      · simpa only [cap,g,← mul_div_assoc,mul_one] using min_le_right (2*p-1) (cap a k)
      · exact (min_le_left _ _).trans hp
    · exact fun j => (min_le_left _ _).trans (P.read_suf a g v j hs)
  bound M hm := by
    obtain ⟨j,b,z,h⟩ := P.converse a hk hm (fun y i => y (Fin.castAdd t i))
    refine ⟨(j,b,z),Fin.castAdd t j,?_⟩
    simp only [score,input,Fin.append_left,P.e.self,message]
    exact h
end Scheme

def loss (u r : ℕ) : ℝ :=
  ((u.centralBinom : ℝ) + 2*r) / (2:ℝ)^(2*u)

/-- The lower numerator must be nonnegative before replacing the smaller denominator. -/
lemma suffix_ratio {S : Part t} {r : ℕ} (hS : 0 < S.card)
    (hM : S.card ≤ 2^(2*u)) (i : Fin t)
    (hg : 2^(2*u) ≤ (good S i).card + u.centralBinom + 2*r)
    (hn : 0 ≤ (2:ℝ)^(2*u) * (1 - (u.centralBinom:ℝ) / (2:ℝ)^(2*u)) - 2*r) :
    1 - loss u r ≤ (good S i).card / (S.card : ℝ) := by
  have hp : 0 < (2:ℝ)^(2*u) := by positivity
  have e : 1 - loss u r = ((2:ℝ)^(2*u) - u.centralBinom - 2*r) / (2:ℝ)^(2*u) := by
    unfold loss
    field_simp; ring
  rw [mul_sub,mul_one,mul_div_cancel₀ _ hp.ne'] at hn
  rw [e]
  apply (div_le_div_of_nonneg_left hn (by positivity : 0 < (S.card : ℝ))
    (by exact_mod_cast hM : (S.card : ℝ) ≤ (2:ℝ)^(2*u))).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  have ha : (2:ℝ)^(2*u) ≤ (good S i).card + (u.centralBinom:ℝ) + 2*r := by exact_mod_cast hg
  linarith

lemma scheme_exists (hk : k = 2*q+3) (hk5 : 5 ≤ k) (ht : t = 2*u+1)
    (hsize : 2^q < 2^(2*u)) (a : Mass)
    (hn : 0 ≤ (2:ℝ)^(2*u) * (1 - (u.centralBinom:ℝ) / (2:ℝ)^(2*u)) - 2*(2:ℝ)^q)
    (hb : 2*p-1 ≤ (a.h+a.w) * (1 - loss u (2^q))) :
    ∃ P : Scheme k t (Fin (2^(q+1))), P.suffixOK a p ∧
      Fintype.card P.Space ≤ (3*k+1)*2^(2*u) := by
  obtain ⟨e⟩ := greedy_edges hk5
  obtain ⟨G,hg⟩ := exists_clifford q
  subst k
  obtain ⟨hm,hd⟩ := halves ht
  obtain ⟨C,hc,hcr⟩ := exists_subset_card_eq (s := lower u t) (n := 2^q) (by omega)
  let A := lower u t \ C
  let L := (lower u t)ᶜ
  have ac : A.card + C.card = (lower u t).card := card_sdiff_add_card_eq_card hc
  have ha : 0 < A.card := by omega
  have hl : 0 < L.card := by rw [show L.card = _ from hd]; positivity
  have dim : Fintype.card (Fin (2^(q+1))) = 2 * Fintype.card C := by
    rw [Fintype.card_fin,Fintype.card_coe,hcr,pow_succ,mul_comm]
  choose V hi hv using hg.frame dim
  let P : Scheme (2*q+3) t (Fin (2^(q+1))) := {
    e := e, G := G, hg := hg, A := A, L := L, C := C, ha := ha, hl := hl,
    hc := by rw [hcr]; positivity
    al := disjoint_left.mpr fun _ h h' => (mem_compl.mp h') (mem_sdiff.mp h).1
    ac := disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2
    lc := disjoint_left.mpr fun _ h h' => (mem_compl.mp h) (hc h')
    dim := by simpa using dim
    V := V, iso := hi, span := hv }
  refine ⟨P,fun i => ?_,?_⟩
  · obtain ⟨h1,h2⟩ := half_boundary ht i
    have del := delete_bound (S := lower u t) (C := C) i
    change (good (lower u t) i).card ≤ (good A i).card + 2*C.card at del
    have hn' : 0 ≤ (2:ℝ)^(2*u) * (1 - (u.centralBinom:ℝ)/(2:ℝ)^(2*u)) -
        2*(↑(2^q : ℕ):ℝ) := by push_cast; exact hn
    apply hb.trans
    rw [add_mul]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (suffix_ratio ha (by omega) i (by omega) hn') a.h0)
      (mul_le_mul_of_nonneg_left (suffix_ratio hl hd.le i (by unfold L; omega) hn') a.w0)
  · simp only [Scheme.Space,Fintype.card_sum,Fintype.card_prod,Fintype.card_coe,
      Fintype.card_fin,Fintype.card_bool]
    change A.card * ((2*q+3)*2) + (L.card * (2*q+3) + 2^(q+1)) ≤ _
    rw [show L.card = _ from hd,pow_succ]
    have hu : 2*2^q ≤ 2^(2*u) := by
      rw [mul_comm,← pow_succ]
      exact Nat.pow_le_pow_right (by decide) (Nat.lt_of_not_ge fun h =>
        hsize.not_ge (Nat.pow_le_pow_right (by decide) h))
    calc
      _ ≤ 2^(2*u)*((2*q+3)*2) + (2^(2*u)*(2*q+3)+2^(2*u)) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.add_le_add_left (by omega) _)
      _ = _ := by ring

theorem construct (hk : k = 2*q+3) (hk5 : 5 ≤ k) (ht : t = 2*u+1)
    (hsize : 2^q < 2^(2*u)) (a : Mass)
    (hp : 2*p-1 ≤ a.h+a.w)
    (hn : 0 ≤ (2:ℝ)^(2*u) * (1 - (u.centralBinom:ℝ) / (2:ℝ)^(2*u)) - 2*(2:ℝ)^q)
    (hb : 2*p-1 ≤ (a.h+a.w) * (1 - loss u (2^q)))
    (hs : 1 / ((s:ℝ)+1) ≤ 1-p) (hl : (c+1)*(s+1) ≤ k+t)
    (hck : c ≤ k) (hc : 3*k+1 ≤ 2^(k-c)) :
    ∃ R : W (k+t) → Op (W (k+t-c)), Performance id R p (cap a k) := by
  obtain ⟨P,hP,hd⟩ := scheme_exists hk hk5 ht hsize a hn hb
  obtain ⟨R,hR⟩ := (P.performance a (by omega) hp hP).extend P.input_inj (parity_groups hs hl)
  let _ : DecidableEq P.Space := inferInstance
  apply hR.fit
  rw [Fintype.card_sum,Fintype.card_fin]
  have h : Fintype.card P.Space ≤ 2^(k+t-(c+1)) := by
    apply hd.trans
    rw [show k+t-(c+1) = k-c+2*u by omega,pow_add]
    exact Nat.mul_le_mul_right _ hc
  apply (Nat.add_le_add_right h _).trans
  rw [← mul_two,← pow_succ,show k+t-(c+1)+1 = k+t-c by omega]
end C24
end

/-! ## Choosing the prefix and suffix lengths -/

open Matrix Finset
noncomputable section
namespace C24

/-- An elementary bound sufficient for the limit, independent of Stirling's formula. -/
theorem middle_bound (u : ℕ) :
    ((u:ℝ)+1) * (u.centralBinom:ℝ)^2 ≤ ((2:ℝ)^(2*u))^2 := by
  induction u with
  | zero => norm_num
  | succ u ih =>
    have h : ((u:ℝ)+1) * (u.succ.centralBinom:ℝ) =
        2 * (2*(u:ℝ)+1) * (u.centralBinom:ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ u
    push_cast
    rw [Nat.mul_succ,pow_add]
    apply le_of_mul_le_mul_left _ (show 0 < ((u:ℝ)+1)^2 by positivity)
    calc
      _ = ((u:ℝ)+1+1) * (((u:ℝ)+1) * (u.succ.centralBinom:ℝ))^2 := by ring
      _ = ((u:ℝ)+1+1) * (2 * (2*(u:ℝ)+1))^2 * (u.centralBinom:ℝ)^2 := by rw [h]; ring
      _ ≤ (((u:ℝ)+1)^2 * 16 * ((u:ℝ)+1)) * (u.centralBinom:ℝ)^2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        nlinarith [Nat.cast_nonneg (α := ℝ) u]
      _ ≤ ((u:ℝ)+1)^2 * 16 * ((2:ℝ)^(2*u))^2 := by
        rw [mul_assoc _ ((u:ℝ)+1)]
        exact mul_le_mul_of_nonneg_left ih (by positivity)
      _ = _ := by ring

lemma small_loss {δ : ℝ} (hδ : 0 < δ) (r u : ℕ)
    (hu : (2/δ)^2 ≤ (u:ℝ)) (hr : 4*(r:ℝ)/δ ≤ (u:ℝ)) :
    loss u r ≤ δ := by
  let M : ℝ := 2^(2*u)
  have hp : 0 < M := by unfold M; positivity
  have hM : (u:ℝ) ≤ M := by
    have h : u ≤ 2^(2*u) := (Nat.lt_two_pow_self (n := u)).le.trans
      (Nat.pow_le_pow_right (by decide) (by omega))
    unfold M
    exact_mod_cast h
  have hc : 2 * (u.centralBinom:ℝ) ≤ δ * M := by
    have h1 := mul_le_mul_of_nonneg_right
      (hu.trans (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)))
      (sq_nonneg (u.centralBinom:ℝ))
    have h2 : ((2/δ) * (u.centralBinom:ℝ))^2 ≤ M^2 := by
      rw [mul_pow]; exact h1.trans (middle_bound u)
    have h3 := le_of_sq_le_sq h2 hp.le
    rw [div_mul_eq_mul_div,div_le_iff₀ hδ,mul_comm M] at h3
    exact h3
  have he := hr.trans hM
  rw [div_le_iff₀ hδ,mul_comm M] at he
  unfold loss
  apply (div_le_iff₀ hp).mpr
  change _ ≤ δ*M
  linarith

lemma loss_pos {u q : ℕ} (h : loss u (2^q) ≤ 1) :
    0 ≤ (2:ℝ)^(2*u) * (1 - (u.centralBinom:ℝ) / (2:ℝ)^(2*u)) - 2*(2:ℝ)^q := by
  have hm : 0 < (2:ℝ)^(2*u) := by positivity
  unfold loss at h
  rw [div_le_iff₀ hm,one_mul] at h
  push_cast at h
  rw [mul_sub,mul_one,mul_div_cancel₀ _ hm.ne']
  linarith

lemma big_prefix {ε : ℝ} (he : 0 < ε) (c : ℕ) :
    ∃ q : ℕ, 5 ≤ 2*q+3 ∧ c ≤ 2*q+3 ∧ 3*(2*q+3)+1 ≤ 2^(2*q+3-c) ∧
      1 / √((↑(2*q+3 : ℕ)):ℝ) ≤ ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((1/ε)^2)
  let q := n+c+5
  have hq : 5 ≤ q := by unfold q; omega
  have hqc : c ≤ q := by unfold q; omega
  refine ⟨q,by omega,by omega,?_,?_⟩
  · have h := cube_size hq
    apply le_trans _ (Nat.pow_le_pow_right (n := 2) (i := q+3) (by decide) (by omega))
    rw [pow_add]; norm_num; omega
  · have h : 1/ε < √((↑(2*q+3 : ℕ)):ℝ) :=
      (Real.lt_sqrt (by positivity)).mpr
        (hn.trans_le (by exact_mod_cast (show n ≤ 2*q+3 by unfold q; omega)))
    rw [div_lt_iff₀ he] at h
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact h.le

lemma big_suffix (B b : ℝ) (hB : 0 < B) (hb : b < B) (q N : ℕ) :
    ∃ u : ℕ, 2^q < 2^(2*u) ∧ N ≤ 2*u+1 ∧ loss u (2^q) ≤ 1 ∧
      b ≤ B * (1 - loss u (2^q)) := by
  let δ := min 1 ((B-b) / B)
  have hd : 0 < δ := lt_min (by norm_num) (div_pos (sub_pos.mpr hb) hB)
  obtain ⟨n,hn⟩ := exists_nat_gt ((2/δ)^2)
  obtain ⟨m,hm⟩ := exists_nat_gt (4*(↑(2^q : ℕ) : ℝ)/δ)
  let u := n+m+q+N+1
  have hl := small_loss hd (2^q) u
    (hn.le.trans (by exact_mod_cast (show n ≤ u by unfold u; omega)))
    (hm.le.trans (by exact_mod_cast (show m ≤ u by unfold u; omega)))
  refine ⟨u,Nat.pow_lt_pow_right (by decide) (by unfold u; omega),
    by unfold u; omega,hl.trans (min_le_left _ _),?_⟩
  have h := (le_div_iff₀ hB).mp (hl.trans (min_le_right _ _))
  linarith

lemma all_parameters {p ε : ℝ} (hp : 1/2 < p) (hp1 : p < 1) (he : 0 < ε) (c : ℕ) :
    ∃ n m : ℕ, m+c ≤ n ∧ ∃ b : ℝ, b ≤ 1 - 2 * (min (1/2) (2*(1-p)) - ε) ∧
      ∃ R : W n → Op (W m), Performance id R p b := by
  let b := 2*p-1
  let L := max b (1/2)
  have hL : L < 1 := max_lt (by unfold b; linarith) (by norm_num)
  obtain ⟨B,hB,hBe⟩ := exists_between (lt_min hL (show L < L+ε/2 by linarith))
  have hb : b < B := (le_max_left _ _).trans_lt hB
  have hhalf : 1/2 < B := (le_max_right _ _).trans_lt hB
  have h1 := (lt_min_iff.mp hBe).1
  have he' := (lt_min_iff.mp hBe).2
  let a : Mass := ⟨2*B-1,1-B,by linarith,by linarith,by ring⟩
  obtain ⟨s,hs⟩ := exists_nat_gt (1/(1-p))
  have hsg : 1 / ((s:ℝ)+1) ≤ 1-p := by
    rw [div_lt_iff₀ (by linarith)] at hs
    rw [div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨q,hk,hc,hfit,hq⟩ := big_prefix he c
  obtain ⟨u,hu,hf,hl,hbu⟩ := big_suffix B b (by linarith) hb q ((c+1)*(s+1))
  let k := 2*q+3
  let t := 2*u+1
  have hw : a.h + a.w = B := by unfold a; simp; ring
  have cap_le : cap a k ≤ 1 - 2 * (min (1/2) (2*(1-p)) - ε) := by
    have h : a.w / √(k:ℝ) ≤ ε :=
      (div_le_div_of_nonneg_right (show a.w ≤ 1 by dsimp [a]; linarith)
        (Real.sqrt_nonneg _)).trans hq
    have hL' : L ≤ 1 - min (1/2) (2*(1-p)) := by
      exact max_le (by unfold b; linarith [min_le_right (1/2:ℝ) (2*(1-p))])
        (by linarith [min_le_left (1/2:ℝ) (2*(1-p))])
    unfold cap
    have hh : a.h = 2*B-1 := rfl
    linarith only [he',h,hL',hh]
  refine ⟨k+t,k+t-c,by unfold k t; omega,cap a k,cap_le,?_⟩
  apply construct (k := k) (t := t) (q := q) (u := u) (s := s) rfl hk rfl hu a
    (by rw [hw]; exact hb.le) (loss_pos hl) _ hsg _ hc hfit
  · rw [hw]; exact hbu
  · unfold k t; omega
end C24
end

/-! ## Tensor products and ancillary compression -/

open Matrix Finset
open scoped Kronecker ComplexOrder
noncomputable section
namespace C24
set_option linter.unusedSectionVars false
variable {D E : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
    {n m r s : ℕ} {p b : ℝ}

lemma state.tensor {R : Op D} {S : Op E} (h : state R) (g : state S) :
    state (R ⊗ₖ S) := by
  refine ⟨?_,by rw [trace_kronecker,h.2,g.2,one_mul]⟩
  obtain ⟨u,rfl⟩ := h.1
  obtain ⟨v,rfl⟩ := g.1
  refine ⟨fun a => u a.1 * v a.2,?_⟩
  ext ⟨i,j⟩ ⟨l,k⟩
  simp only [kronecker_apply,vecMulVec_apply,Pi.star_apply,star_mul]
  ring

/-- Fix the right input. A joint POVM on the product pulls back along this isometry. -/
lemma state.ancilla {S : Op E} (h : state S) (D : Type) [Fintype D] [DecidableEq D] :
    ∃ U : Bank (D × E) D, Uᴴ * U = 1 ∧ ∀ R : Op D, liftR U R = R ⊗ₖ S := by
  obtain ⟨⟨v,rfl⟩,ht⟩ := h
  let U : Bank (D × E) D := Matrix.of fun a i => if a.1 = i then v a.2 else 0
  refine ⟨U,?_,?_⟩
  · ext i j
    simp only [Matrix.mul_apply,Fintype.sum_prod_type,conjTranspose_apply,U,of_apply,
      star_ite,star_zero,ite_mul,mul_ite,Finset.sum_ite_irrel,Matrix.one_apply]
    simp only [trace,diag_apply,vecMulVec_apply,Pi.star_apply] at ht
    simp only [Complex.star_def] at ht
    by_cases e : i = j
    · subst j; simp [mul_comm,ht]
    · simp [e, Ne.symm e]
  · intro R
    ext ⟨i,j⟩ ⟨k,l⟩
    simp [liftR,Matrix.mul_apply,U,ite_mul,mul_ite,vecMulVec_apply]
    ring

def tensorTest (M : Test (W n) D) (N : Test (W m) E) : Test (W n × W m) (D × E) :=
  fun y => M y.1 ⊗ₖ N y.2

lemma IsPOVM.tensor {M : Test (W n) D} {N : Test (W m) E}
    (h : IsPOVM M) (g : IsPOVM N) : IsPOVM (tensorTest M N) where
  posSemidef y := (h.posSemidef _).kronecker (g.posSemidef _)
  sum_eq_one := by
    have e : ∑ y, tensorTest M N y = (∑ i, M i) ⊗ₖ (∑ j, N j) := by
      ext ⟨i,j⟩ ⟨a,b⟩
      simp only [tensorTest,Fintype.sum_prod_type,Matrix.sum_apply,kronecker_apply,
        Finset.sum_mul_sum]
    rw [e,h.sum_eq_one,g.sum_eq_one,one_kronecker_one]

def prodMeter (M : Test (W n) D) (N : Test (W m) E) :=
  send (tensorTest M N) (fun y => Fin.append y.1 y.2)

lemma prod_left (M : Test (W n) D) {N : Test (W m) E} (hN : IsPOVM N)
    (x : W (n+m)) (i : Fin n) (R : Op D) {S : Op E} (hS : state S) :
    score x (Fin.castAdd m i) (prodMeter M N) (R ⊗ₖ S) =
      score (x ∘ Fin.castAdd m) i M R := by
  rw [score,prodMeter,ev_send,score]
  simp only [Fin.append_left,Function.comp_apply,ev_sum,Fintype.sum_prod_type,tensorTest,
    ← mul_kronecker_mul,trace_kronecker,← Finset.mul_sum,← Complex.re_sum,
    ← trace_sum,← Finset.sum_mul,hN.sum_eq_one,Matrix.one_mul,hS.2,mul_one]

lemma prod_right {M : Test (W n) D} (hM : IsPOVM M) (N : Test (W m) E)
    (x : W (n+m)) (i : Fin m) {R : Op D} (hR : state R) (S : Op E) :
    score x (Fin.natAdd n i) (prodMeter M N) (R ⊗ₖ S) =
      score (x ∘ Fin.natAdd n) i N S := by
  rw [score,prodMeter,ev_send,score,ev_sum,Fintype.sum_prod_type,sum_comm]
  simp only [Fin.append_right,Function.comp_apply,ev_sum,tensorTest,← mul_kronecker_mul,
    trace_kronecker,← Finset.mul_sum,← Complex.re_sum,← Finset.sum_mul,
    ← trace_sum,hM.sum_eq_one,hR.2,one_mul]

def productCode (R : W n → Op D) (S : W m → Op E) (x : W (n+m)) : Op (D × E) :=
  R (x ∘ Fin.castAdd m) ⊗ₖ S (x ∘ Fin.natAdd n)

lemma Performance.tensor {R : W n → Op D} {S : W m → Op E}
    (h : Performance id R p b) (g : Performance id S p b) :
    Performance id (productCode R S) p b where
  norm x := (h.norm _).tensor (g.norm _)
  sep i := by
    refine Fin.addCases ?_ ?_ i
    · intro j
      obtain ⟨M,hm,hb⟩ := h.sep j
      obtain ⟨N,hn,_⟩ := g.joint
      exact ⟨prodMeter M N,(hm.tensor hn).send _,fun x => by
        rw [id_eq,productCode,prod_left M hn _ _ _ (g.norm _)]
        exact hb _⟩
    · intro j
      obtain ⟨M,hm,_⟩ := h.joint
      obtain ⟨N,hn,hb⟩ := g.sep j
      exact ⟨prodMeter M N,(hm.tensor hn).send _,fun x => by
        rw [id_eq,productCode,prod_right hm N _ _ (h.norm _)]
        exact hb _⟩
  joint := by
    obtain ⟨M,hm,hb⟩ := h.joint
    obtain ⟨N,hn,hc⟩ := g.joint
    refine ⟨prodMeter M N,(hm.tensor hn).send _,fun x i => ?_⟩
    refine Fin.addCases ?_ ?_ i
    · intro j
      rw [id_eq,productCode,prod_left M hn _ _ _ (g.norm _)]
      exact hb _ _
    · intro j
      rw [id_eq,productCode,prod_right hm N _ _ (h.norm _)]
      exact hc _ _
  bound M hm := by
    let z : W m := fun _ => false
    obtain ⟨U,hu,he⟩ := (g.norm z).ancilla D
    obtain ⟨x,i,hi⟩ := h.bound _ ((hm.pull hu).send (fun y => y ∘ Fin.castAdd m))
    have e1 : Fin.append x z ∘ Fin.castAdd m = x := funext (Fin.append_left x z)
    have e2 : Fin.append x z ∘ Fin.natAdd n = z := funext (Fin.append_right x z)
    refine ⟨Fin.append x z,Fin.castAdd m i,?_⟩
    rw [score,ev_send] at hi
    rw [id_eq,productCode,e1,e2,← he,score_lift,score,Fin.append_left]
    exact hi

def packEquiv (r s : ℕ) : W r × W s ≃ W (r+s) :=
  Fintype.equivOfCardEq (by simp [W,pow_add])

/-- The original length plus L additional copies. Use the ordinary natural-number
recursor for both lengths and codes. -/
def copies (n : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) n (fun _ a => a+n)

lemma copies_step (n L : ℕ) : copies n (L+1) = copies n L + n := rfl

lemma copies_eq (n L : ℕ) : copies n L = n*(L+1) := by
  induction L with
  | zero => simp [copies]
  | succ L h => rw [copies_step,h,Nat.mul_succ n (L+1)]

/-- L additional copies, with computational-basis labels repacked at each step. -/
def powerCode (R : W n → Op (W m)) : (L : ℕ) → W (copies n L) → Op (W (copies m L)) :=
  Nat.rec (motive := fun L => W (copies n L) → Op (W (copies m L))) R
    (fun L T x => liftR (inc (packEquiv (copies m L) m)) (productCode T R x))

lemma Performance.power {R : W n → Op (W m)} (h : Performance id R p b) (L : ℕ) :
    Performance id (powerCode R L) p b := by
  induction L with
  | zero => exact h
  | succ L ih => exact (ih.tensor h).changeBasis (packEquiv _ _)
end C24
end

/-! ## The main theorems -/

open Matrix Finset
noncomputable section
namespace C24
variable {n m : ℕ} {p b : ℝ}

lemma Performance.lower {R : W n → Op (W m)} (h : Performance id R p b)
    (M : Test (W n) (W m)) (hm : IsPOVM M) :
    ∃ x i, (1-b)/2 ≤ bitError M R x i := by
  obtain ⟨x,i,hx⟩ := h.bound M hm
  rw [id_eq,score_bias hm (h.norm x).2,bias] at hx
  exact ⟨x,i,by linarith⟩

lemma Performance.upper {R : W n → Op (W m)} (h : Performance id R p b)
    (hb : b ≤ 2*p-1) :
    ∃ M : Test (W n) (W m), IsPOVM M ∧ ∀ x i, bitError M R x i ≤ (1-b)/2 := by
  obtain ⟨M,hm,hx⟩ := h.joint
  refine ⟨M,hm,fun x i => ?_⟩
  have hh := hx x i
  rw [id_eq,score_bias hm (h.norm x).2,bias,min_eq_right hb] at hh
  linarith

lemma middle25 : Nat.centralBinom 25 = 126410606437752 := by
  rw [Nat.centralBinom,Nat.choose_eq_factorial_div_factorial (by decide)]
  norm_num [Nat.factorial]

/-- The finite witness has 25 prefix and 51 suffix bits, a 4096-dimensional
common summand and fifteen parity groups of sizes 5 through 6. -/
theorem finite_performance :
    ∃ R : W 76 → Op (W 62), Performance id R (19/25) (131/500) := by
  let a : Mass := ⟨18/100,41/100,by norm_num,by norm_num,by norm_num⟩
  have h : cap a 25 = 131/500 := by
    have e : √(25:ℝ) = 5 := by norm_num
    norm_num [cap,a,e]
  rw [← h]
  exact construct (k := 25) (q := 11) (t := 51) (u := 25) (s := 4) (c := 14)
    (p := 19/25) rfl (by decide) rfl (by decide) a (by norm_num [a])
    (by norm_num [middle25]) (by norm_num [middle25,loss,a]) (by norm_num)
    (by decide) (by decide) (by decide)

theorem pure_witness_76_62 :
    ∃ ρ : (Fin 76 → Bool) → Matrix (Fin 62 → Bool) (Fin 62 → Bool) ℂ,
      IsPureQRAC 76 62 (19/25) ρ ∧
      (∀ Q, IsPOVM Q → ∃ x i, (369/1000 : ℝ) ≤ bitError Q ρ x i) ∧
      (∃ Q, IsPOVM Q ∧ ∀ x i, bitError Q ρ x i ≤ (369/1000 : ℝ)) ∧
      2 * (19/25 : ℝ) * (1 - 19/25) < 369/1000 := by
  obtain ⟨R,h⟩ := finite_performance
  refine ⟨R,h.toPure,?_,?_,by norm_num⟩
  · rw [show (369/1000:ℝ) = (1-131/500)/2 by norm_num]
    exact h.lower
  · rw [show (369/1000:ℝ) = (1-131/500)/2 by norm_num]
    exact h.upper (by norm_num)

lemma failure {R : W n → Op (W m)} {d : ℝ} (h : IsPureQRAC n m p R)
    (hc : ∀ Q, IsPOVM Q → ∃ x i, d ≤ bitError Q R x i) (hd : 2*p*(1-p) < d) :
    ¬ PurePointwiseConjectureAt n m p ∧ ¬ PointwiseConjectureAt n m p := by
  have hbad : ¬ PurePointwiseConjectureAt n m p := by
    intro he
    obtain ⟨M,hm,hx⟩ := he R h
    obtain ⟨x,i,hi⟩ := hc M hm
    exact hd.not_ge (hi.trans (hx x i))
  exact ⟨hbad,fun he => hbad he.pure⟩

theorem pure_witness_failure :
    ¬ PurePointwiseConjectureAt 76 62 (19/25) ∧ ¬ PointwiseConjectureAt 76 62 (19/25) := by
  obtain ⟨_,h,hc,_,hd⟩ := pure_witness_76_62
  exact failure h hc hd

theorem pure_all_p_obstruction (p : ℝ) (hp : 1/2 < p ∧ p < 1)
    (ε : ℝ) (he : 0 < ε) (c : ℕ) :
    ∃ n m : ℕ, m+c ≤ n ∧
      ∃ ρ : (Fin n → Bool) → Matrix (Fin m → Bool) (Fin m → Bool) ℂ,
        IsPureQRAC n m p ρ ∧
        ∀ Q, IsPOVM Q → ∃ x i, min (1/2 : ℝ) (2*(1-p)) - ε ≤ bitError Q ρ x i := by
  obtain ⟨n,m,hn,b,hb,R,hR⟩ := all_parameters hp.1 hp.2 he c
  refine ⟨n,m,hn,R,hR.toPure,fun Q hQ => ?_⟩
  obtain ⟨x,i,hi⟩ := hR.lower Q hQ
  exact ⟨x,i,by linarith only [hi,hb]⟩

theorem pure_pointwise_fails_all_p (p : ℝ) (hp : 1/2 < p ∧ p < 1)
    (c : ℕ) :
    ∃ n m : ℕ, m+c ≤ n ∧ ¬ PurePointwiseConjectureAt n m p ∧
      ¬ PointwiseConjectureAt n m p := by
  let d := min (1/2:ℝ) (2*(1-p))
  have h : 2*p*(1-p) < d := by
    apply lt_min
    · nlinarith [sq_pos_of_pos (sub_pos.mpr hp.1)]
    · nlinarith [sq_pos_of_pos (sub_pos.mpr hp.2)]
  obtain ⟨n,m,hn,R,hR,hQ⟩ := pure_all_p_obstruction p hp ((d-2*p*(1-p))/2)
    (by linarith) c
  exact ⟨n,m,hn,failure hR hQ (by unfold d at *; linarith)⟩
end C24
end

namespace C24

/-- One fixed choice of the 76-bit code witnesses every positive repetition count.
The converse applies even when all copies are measured coherently together. -/
theorem pure_linear_savings :
    ∃ R : W 76 → Op (W 62), IsPureQRAC 76 62 (19/25) R ∧
    ∀ L : ℕ, 0 < L →
      62*L + 14*L = 76*L ∧
      ∃ ρ : W (76*L) → Op (W (62*L)), IsPureQRAC (76*L) (62*L) (19/25) ρ ∧
      (∀ Q, IsPOVM Q → ∃ x i, (369/1000 : ℝ) ≤ bitError Q ρ x i) ∧
      (∃ Q, IsPOVM Q ∧ ∀ x i, bitError Q ρ x i ≤ (369/1000 : ℝ)) ∧
      HEq ρ (powerCode R (L-1)) := by
  obtain ⟨R,h⟩ := finite_performance
  refine ⟨R,h.toPure,fun L hL => ⟨by omega,?_⟩⟩
  cases L with
  | zero => omega
  | succ L =>
    rw [← copies_eq,← copies_eq]
    have hc := h.power L
    refine ⟨_,hc.toPure,?_,?_,HEq.rfl⟩
    · rw [show (369/1000:ℝ) = (1-131/500)/2 by norm_num]
      exact hc.lower
    · rw [show (369/1000:ℝ) = (1-131/500)/2 by norm_num]
      exact hc.upper (by norm_num)
end C24
