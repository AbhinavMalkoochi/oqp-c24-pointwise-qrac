import FrontierB.CopyPrior
import FrontierB.MultiCopy
import FrontierB.Frame

/-! One slot of the two-copy payoff. The active generator sits on the first
register and the second register supplies the visible signs. All bounds are
spectral majorants that do not depend on the reported word. -/
open Matrix Finset
open scoped ComplexOrder Kronecker
noncomputable section
namespace C24
namespace FrontierB.Blind
variable {C E : Type} [Fintype C] [DecidableEq C] [Fintype E] [DecidableEq E] {n q : ℕ}

/-- The generators attached to the coordinates of a mask. -/
abbrev Axes (S : Finset (Fin n)) (A : Fin n → Op C) : Prop := IsClifford fun l : S => A l

lemma axis_sq {S : Finset (Fin n)} {A : Fin n → Op C} (hA : Axes S A) {l : Fin n} (hl : l ∈ S) :
    A l * A l = 1 := by
  have h := hA.sq (Pi.single ⟨l,hl⟩ 1)
  simpa [Pi.single_apply,ite_smul] using h

/-- Signed payoff of an operator family against `X`, scored at bit `j`. -/
def gain (M : W n → Op E) (j : Fin n) (X : Op E) : ℝ := ∑ y, sgn (y j) * (M y * X).trace.re

omit [DecidableEq E] in
lemma gain_add (M : W n → Op E) (j : Fin n) (X Y : Op E) :
    gain M j (X+Y) = gain M j X + gain M j Y := by
  simp only [gain,mul_add,trace_add,Complex.add_re,sum_add_distrib]
omit [DecidableEq E] in
lemma gain_smul (M : W n → Op E) (j : Fin n) (a : ℝ) (X : Op E) :
    gain M j (a • X) = a * gain M j X := by
  simp only [gain,Matrix.mul_smul,trace_smul,Complex.smul_re,smul_eq_mul,Finset.mul_sum]
  exact sum_congr rfl fun y _ => by ring
omit [DecidableEq E] in
lemma gain_sum {ι : Type} (s : Finset ι) (M : W n → Op E) (j : Fin n) (X : ι → Op E) :
    gain M j (∑ i ∈ s, X i) = ∑ i ∈ s, gain M j (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gain]
  | insert a s ha ih => rw [sum_insert ha,sum_insert ha,gain_add,ih]
omit [DecidableEq E] in
lemma gain_neg (M : W n → Op E) (j : Fin n) (X : Op E) : gain M j (-X) = -gain M j X := by
  have := gain_smul M j (-1) X
  rwa [neg_one_smul,neg_one_mul] at this

lemma kron_clifford {S : Finset (Fin n)} {A : Fin n → Op C} (hA : Axes S A) {L : Op E}
    (hL : L.IsHermitian) (hLL : L*L = 1) : IsClifford fun l : S => A l ⊗ₖ L := by
  refine ⟨fun i => ?_,fun i j => ?_,fun i => ?_⟩
  · rw [IsHermitian,conjTranspose_kronecker,(hA.isHermitian i).eq,hL.eq]
  · rw [← mul_kronecker_mul,← mul_kronecker_mul,hLL,← add_kronecker,hA.anticomm]
    split_ifs
    · rw [show (2:Op C) = (2:ℝ) • 1 by rw [two_smul,one_add_one_eq_two],smul_kronecker,
        one_kronecker_one,two_smul,one_add_one_eq_two]
    · exact zero_kronecker _
  · rw [trace_kronecker,hA.trace_eq_zero,zero_mul]

/-- Clifford majorant with a common involution on the other register. -/
lemma plain_bound {S : Finset (Fin n)} {A : Fin n → Op C} (hA : Axes S A) {L : Op E}
    (hL : L.IsHermitian) (hLL : L*L = 1) {M : W n → Op (C × E)} (hM : ∀ y, (M y).PosSemidef)
    (c : Fin n → ℝ) :
    ∑ j ∈ S, c j * gain M j (A j ⊗ₖ L) ≤ √(∑ j ∈ S, c j^2) * ∑ y, (M y).trace.re := by
  have h := fun y => trace_mul_sum_le (kron_clifford hA hL hLL) (hM y)
    (fun j : S => c j * sgn (y j))
  simp only [mul_pow,sgn_sq,mul_one] at h
  have h2 := sum_le_sum (s := univ) fun y _ => h y
  rw [sum_comm,← Finset.mul_sum] at h2
  rw [← sum_coe_sort S,← sum_coe_sort S (fun j => c j^2)]
  convert h2 using 2 with j
  rw [gain,Finset.mul_sum]
  exact sum_congr rfl fun y _ => by ring

/-- Two eigenvalues of the visible axis on the other register. -/
lemma split_bound {S : Finset (Fin n)} {A : Fin n → Op C} (hA : Axes S A) {L : Op E}
    (hL : L.IsHermitian) (hLL : L*L = 1) (hL0 : L.trace = 0)
    {M : W n → Op (C × E)} (hM : IsPOVM M) (c : Fin n → ℝ) :
    ∑ j ∈ S, gain M j (A j ⊗ₖ (1+c j • L)) ≤
      (√(∑ j ∈ S, (1+c j)^2)+√(∑ j ∈ S, (1-c j)^2))/2*(Fintype.card C*Fintype.card E) := by
  let P (s : Bool) : Op E := Frame.split L s
  have hP := Frame.split_projective hL hLL
  have hp (s) : (P s).IsHermitian := (hP.1.posSemidef s).isHermitian
  let K (s : Bool) (y : W n) : Op (C × E) := (1 ⊗ₖ P s) * M y * (1 ⊗ₖ P s)
  have hh (s) : ((1 : Op C) ⊗ₖ P s)ᴴ = 1 ⊗ₖ P s := by
    rw [conjTranspose_kronecker,conjTranspose_one,(hp s).eq]
  have hK (s y) : (K s y).PosSemidef := by
    have := (hM.posSemidef y).mul_mul_conjTranspose_same ((1 : Op C) ⊗ₖ P s)
    rwa [hh] at this
  have hpp (s) : ((1 : Op C) ⊗ₖ P s) * (1 ⊗ₖ P s) = 1 ⊗ₖ P s := by
    rw [← mul_kronecker_mul,Matrix.one_mul,hP.2]
  have e1 (s j) : gain (K s) j (A j ⊗ₖ (1 : Op E)) = gain M j (A j ⊗ₖ P s) := by
    unfold gain
    refine sum_congr rfl fun y _ => ?_
    congr 2
    change ((1 ⊗ₖ P s) * M y * (1 ⊗ₖ P s) * (A j ⊗ₖ 1)).trace = _
    rw [Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc,Matrix.mul_assoc]
    congr 2
    rw [← mul_kronecker_mul,← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul,Matrix.one_mul,
      hP.2]
  have ht (s) : ∑ y, (K s y).trace.re = Fintype.card C*Fintype.card E/2 := by
    have : ∑ y, (K s y).trace.re = ((1 : Op C) ⊗ₖ P s).trace.re := by
      have h1 (y) : (K s y).trace = (M y * (1 ⊗ₖ P s)).trace := by
        change ((1 ⊗ₖ P s) * M y * (1 ⊗ₖ P s)).trace = _
        rw [trace_mul_cycle,hpp,trace_mul_comm]
      simp only [h1]
      rw [← Complex.re_sum,← trace_sum,← Finset.sum_mul,hM.sum_eq_one,Matrix.one_mul]
    rw [this,trace_kronecker,trace_one]
    have h2 : (P s).trace = ((Fintype.card E/2 : ℝ):ℂ) := by
      change (Frame.split L s).trace = _
      rw [Frame.split,trace_smul,trace_add,trace_one,trace_smul,hL0,Complex.real_smul]
      push_cast; simp; ring
    rw [h2,← Complex.ofReal_natCast,← Complex.ofReal_mul,Complex.ofReal_re]
    ring
  have e2 (j) : gain M j (A j ⊗ₖ (1+c j • L)) =
      (1+c j)*gain (K false) j (A j ⊗ₖ 1) + (1-c j)*gain (K true) j (A j ⊗ₖ 1) := by
    rw [e1,e1,← gain_smul,← gain_smul,← gain_add,← kronecker_smul,← kronecker_smul,← kronecker_add]
    congr 2
    change _ = (1+c j) • Frame.split L false + (1-c j) • Frame.split L true
    rw [Frame.split,Frame.split,sgn_true,sgn_false]
    module
  simp only [e2,sum_add_distrib]
  have h1 := plain_bound hA (isHermitian_one (n := E) (α := ℂ)) (Matrix.one_mul 1) (hK false)
    (fun j => 1+c j)
  have h2 := plain_bound hA (isHermitian_one (n := E) (α := ℂ)) (Matrix.one_mul 1) (hK true)
    (fun j => 1-c j)
  rw [ht] at h1 h2
  linarith only [h1,h2]

variable {lab src : Fin n → W q}

/-- Inactive part of the second register seen by the active bit `j`. -/
def rest (T : Finset (Fin n)) (A : Fin n → Op E) (c : Fin n → ℝ) (j : Fin n) (v : W n) : Op E :=
  1 + ∑ l ∈ T.erase j, (c j * sgn (v l)) • A l

/-- The visible axis. -/
def seen (S T : Finset (Fin n)) (A : Fin n → Op E) (v : W n) : Op E :=
  ∑ l ∈ T \ S, sgn (v l) • A l

omit [Fintype E] in
lemma rest_split {S T : Finset (Fin n)} (A : Fin n → Op E) (c : Fin n → ℝ) {j : Fin n}
    (hj : j ∈ S) (v : W n) :
    rest T A c j v = (1 + c j • seen S T A v) +
      ∑ l ∈ S ∩ T, (if l = j then 0 else c j * sgn (v l)) • A l := by
  have e : T.erase j = (T \ S) ∪ ((S ∩ T).erase j) := by
    ext l
    simp only [mem_erase,mem_union,mem_sdiff,mem_inter]
    constructor
    · rintro ⟨h1,h2⟩; by_cases h : l ∈ S <;> simp [h,h1,h2]
    · rintro (⟨h1,h2⟩ | ⟨h1,h2,h3⟩)
      · exact ⟨fun h => h2 (h ▸ hj),h1⟩
      · exact ⟨h1,h3⟩
  have hd : Disjoint (T \ S) ((S ∩ T).erase j) :=
    disjoint_left.mpr fun l h1 h2 => (mem_sdiff.mp h1).2 (mem_inter.mp (mem_of_mem_erase h2)).1
  rw [rest,e,sum_union hd,seen,Finset.smul_sum,← add_assoc]
  congr 1
  · simp only [smul_smul]
  · rw [← filter_ne',sum_filter]
    refine sum_congr rfl fun l _ => ?_
    by_cases h : l = j <;> simp [h]

omit [DecidableEq C] in
/-- The second register loses every hidden sign except isolated ones. -/
lemma slot_reduce {S T : Finset (Fin n)} (hs : ∀ j, src j ≠ tar lab src j)
    (hB : Full lab (S ∩ T)) (A : Fin n → Op C) (A' : Fin n → Op E) (c : Fin n → ℝ)
    {M : W n → W n → Op (C × E)} (hM : ∀ y, ∀ i ∈ S ∩ T, ∀ v, M (flip i v) y = M v y) :
    ∑ j ∈ S, ∑ v, wt lab src j v * gain (M v) j (A j ⊗ₖ rest T A' c j v) =
      ∑ v, ∑ j ∈ S, gain (M v) j (A j ⊗ₖ (1+c j • seen S T A' v)) +
      ∑ φ, ∑ l ∈ S ∩ T, if row lab φ ∩ (S ∩ T) = {l} then
        ∑ v, ∑ j ∈ S, (if l = j then 0 else c j*coef lab src j φ*chi (toggle l (row lab φ)) v) *
          gain (M v) j (A j ⊗ₖ A' l) else 0 := by
  have hinv (j : Fin n) (X : Op (C × E)) : Inv (S ∩ T) (fun v => gain (M v) j X) := by
    intro i hi v
    simp only [gain,hM _ i hi]
  have h1 (j) (hj : j ∈ S) : ∑ v, wt lab src j v * gain (M v) j (A j ⊗ₖ rest T A' c j v) =
      ∑ v, gain (M v) j (A j ⊗ₖ (1+c j • seen S T A' v)) +
      ∑ l ∈ S ∩ T, ∑ φ, if row lab φ ∩ (S ∩ T) = {l} then
        ∑ v, (if l = j then 0 else c j*coef lab src j φ*chi (toggle l (row lab φ)) v) *
          gain (M v) j (A j ⊗ₖ A' l) else 0 := by
    have h2 : Inv (S ∩ T) (fun v => gain (M v) j (A j ⊗ₖ (1+c j • seen S T A' v))) := by
      have e (v) : gain (M v) j (A j ⊗ₖ (1+c j • seen S T A' v)) =
          gain (M v) j (A j ⊗ₖ 1) + ∑ l ∈ T \ S, c j*(sgn (v l)*gain (M v) j (A j ⊗ₖ A' l)) := by
        rw [kronecker_add,gain_add,kronecker_smul,gain_smul,seen]
        congr 1
        have e' : A j ⊗ₖ (∑ l ∈ T \ S, sgn (v l) • A' l) =
            ∑ l ∈ T \ S, sgn (v l) • (A j ⊗ₖ A' l) := by
          ext a b
          simp only [kroneckerMap_apply,Matrix.sum_apply,Finset.mul_sum,Matrix.smul_apply,
            Complex.real_smul]
          exact sum_congr rfl fun l _ => by ring
        rw [e',gain_sum,Finset.mul_sum]
        exact sum_congr rfl fun l _ => by rw [gain_smul]
      intro i hi v
      dsimp only
      rw [e,e]
      congr 1
      · exact hinv j _ i hi v
      refine sum_congr rfl fun l hl => ?_
      congr 1
      refine (hinv j (A j ⊗ₖ A' l)).sgn_mul (l := l) ?_ i hi v
      exact fun h => (mem_sdiff.mp hl).2 (mem_inter.mp h).1
    have e (v) : wt lab src j v * gain (M v) j (A j ⊗ₖ rest T A' c j v) =
        wt lab src j v * gain (M v) j (A j ⊗ₖ (1+c j • seen S T A' v)) +
        ∑ l ∈ S ∩ T, (if l = j then 0 else c j) *
          (wt lab src j v * (sgn (v l) * gain (M v) j (A j ⊗ₖ A' l))) := by
      rw [rest_split A' c hj,kronecker_add,gain_add,mul_add]
      congr 1
      have e' : A j ⊗ₖ (∑ l ∈ S ∩ T, (if l = j then 0 else c j * sgn (v l)) • A' l) =
          ∑ l ∈ S ∩ T, (if l = j then 0 else c j * sgn (v l)) • (A j ⊗ₖ A' l) := by
        ext a b
        simp only [kroneckerMap_apply,Matrix.sum_apply,Finset.mul_sum,Matrix.smul_apply,
          Complex.real_smul]
        exact sum_congr rfl fun l _ => by ring
      rw [e',gain_sum,Finset.mul_sum]
      refine sum_congr rfl fun l _ => ?_
      rw [gain_smul]
      split_ifs <;> ring
    simp only [e,sum_add_distrib]
    rw [wt_sum (hs j) hB h2,sum_comm]
    congr 1
    refine sum_congr rfl fun l hl => ?_
    rw [← Finset.mul_sum,wt_sum_sgn (hs j) (hinv j _) hl,Finset.mul_sum]
    refine sum_congr rfl fun φ _ => ?_
    by_cases h4 : row lab φ ∩ (S ∩ T) = {l}
    · rw [ite_eq_left h4,ite_eq_left h4,Finset.mul_sum,Finset.mul_sum]
      refine sum_congr rfl fun v _ => ?_
      split_ifs <;> ring
    · rw [ite_eq_right h4,ite_eq_right h4,mul_zero]
  rw [sum_congr rfl h1,sum_add_distrib,sum_comm]
  congr 1
  rw [sum_comm' (t' := S ∩ T) (s' := fun _ => S) (by simp)]
  rw [sum_comm (s := univ) (t := S ∩ T)]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun φ _ => ?_
  split_ifs with h3
  · rw [sum_comm]
  · exact sum_const_zero

/-- Number of functionals that isolate a single hidden bit. -/
def loops (lab : Fin n → W q) (B : Finset (Fin n)) : ℕ :=
  (univ.filter fun φ : Freq q => (row lab φ ∩ B).card = 1).card

lemma loops_sum (B : Finset (Fin n)) (a : ℝ) :
    ∑ φ, ∑ l ∈ B, (if row lab φ ∩ B = {l} then a else 0) = loops lab B * a := by
  rw [loops,card_filter]
  push_cast
  rw [Finset.sum_mul]
  refine sum_congr rfl fun φ _ => ?_
  by_cases h : (row lab φ ∩ B).card = 1
  · obtain ⟨l,hl⟩ := card_eq_one.mp h
    have hm : l ∈ B := (mem_inter.mp (hl ▸ mem_singleton_self l)).2
    simp only [hl,singleton_inj,card_singleton,ite_true,one_mul]
    rw [sum_ite_eq,ite_eq_left hm]
  · rw [ite_eq_right h,zero_mul]
    refine sum_eq_zero fun l _ => ite_eq_right ?_
    intro hl; exact h (by rw [hl,card_singleton])

lemma isolated_le {S T : Finset (Fin n)} {A : Fin n → Op C} {A' : Fin n → Op E} (hA : Axes S A)
    (hA' : Axes T A') {c : Fin n → ℝ} {h : ℝ} (h0 : 0 ≤ h) (hc : ∀ j ∈ S, |c j| ≤ h)
    {M : W n → W n → Op (C × E)} (hM : ∀ v, IsPOVM (M v)) :
    ∑ φ, ∑ l ∈ S ∩ T, (if row lab φ ∩ (S ∩ T) = {l} then
        ∑ v, ∑ j ∈ S, (if l = j then 0 else c j*coef lab src j φ*chi (toggle l (row lab φ)) v) *
          gain (M v) j (A j ⊗ₖ A' l) else 0) ≤
      loops lab (S ∩ T) * (2^n*(h*√S.card*(Fintype.card C*Fintype.card E))) := by
  rw [← loops_sum]
  refine sum_le_sum fun φ _ => sum_le_sum fun l hl => ?_
  split_ifs with hφ
  swap
  · exact le_rfl
  have hT : l ∈ T := (mem_inter.mp hl).2
  have hv (v : W n) : ∑ j ∈ S, (if l = j then 0 else
      c j*coef lab src j φ*chi (toggle l (row lab φ)) v) * gain (M v) j (A j ⊗ₖ A' l) ≤
      h*√S.card*(Fintype.card C*Fintype.card E) := by
    refine (plain_bound hA (hA'.isHermitian ⟨l,hT⟩) (axis_sq hA' hT)
      (hM v).posSemidef _).trans ?_
    have ht : ∑ y, (M v y).trace.re = Fintype.card C*Fintype.card E := by
      rw [← Complex.re_sum,← trace_sum,(hM v).sum_eq_one,trace_one,Complex.natCast_re,
        Fintype.card_prod]
      push_cast; rfl
    rw [ht]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    have : ∀ j ∈ S, (if l = j then 0 else c j*coef lab src j φ*chi (toggle l (row lab φ)) v)^2 ≤
        h^2 := by
      intro j hj
      split_ifs
      · simpa using sq_nonneg h
      · rw [mul_pow,mul_pow,pow_two (chi _ _),chi_sq,mul_one]
        have h1 : c j^2 ≤ h^2 := sq_le_sq' (neg_le_of_abs_le (hc j hj)) (le_of_abs_le (hc j hj))
        calc
          _ ≤ h^2*1 := mul_le_mul h1 (coef_sq lab src j φ) (sq_nonneg _) (sq_nonneg _)
          _ = _ := mul_one _
    refine (sum_le_sum this).trans_eq ?_
    rw [sum_const,nsmul_eq_mul,mul_comm]
  refine (sum_le_sum fun v _ => hv v).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  simp [W]

lemma seen_sq {S T : Finset (Fin n)} {A : Fin n → Op E} (hA : Axes T A) (v : W n) :
    (seen S T A v).IsHermitian ∧ seen S T A v * seen S T A v = ((T \ S).card:ℝ) • 1 ∧
      (seen S T A v).trace = 0 := by
  let u (l : T) : ℝ := if (l:Fin n) ∈ S then 0 else sgn (v l)
  have e : seen S T A v = ∑ l : T, u l • A l := by
    rw [seen,← filter_notMem_eq_sdiff,sum_filter,← sum_coe_sort T]
    refine sum_congr rfl fun l _ => ?_
    unfold u; by_cases h : (l:Fin n) ∈ S <;> simp [h]
  rw [e]
  refine ⟨hA.sum_isHermitian u,?_,hA.trace_sum u⟩
  rw [hA.sq]
  congr 1
  rw [← filter_notMem_eq_sdiff,card_filter,← sum_coe_sort T (fun l => if l ∉ S then 1 else 0)]
  push_cast
  refine sum_congr rfl fun l _ => ?_
  unfold u; by_cases h : (l:Fin n) ∈ S <;> simp [h]

/-- The slot bound at distinct masks. -/
theorem slot_le {S T : Finset (Fin n)} (hs : ∀ j, src j ≠ tar lab src j)
    (hB : Full lab (S ∩ T)) {A : Fin n → Op C} {A' : Fin n → Op E} (hA : Axes S A)
    (hA' : Axes T A') {c : Fin n → ℝ} {h : ℝ} (h0 : 0 ≤ h) (hc : ∀ j ∈ S, |c j| ≤ h)
    (hd : 0 < (T \ S).card) {M : W n → W n → Op (C × E)} (hP : ∀ v, IsPOVM (M v))
    (hM : ∀ y, ∀ i ∈ S ∩ T, ∀ v, M (flip i v) y = M v y) :
    ∑ j ∈ S, ∑ v, wt lab src j v * gain (M v) j (A j ⊗ₖ rest T A' c j v) ≤
      2^n*(Fintype.card C*Fintype.card E)*
        ((√(∑ j ∈ S, (1+c j*√(T \ S).card)^2)+√(∑ j ∈ S, (1-c j*√(T \ S).card)^2))/2+
          loops lab (S ∩ T)*(h*√S.card)) := by
  rw [slot_reduce hs hB A A' c hM]
  have hd' : (0:ℝ) < (T \ S).card := by exact_mod_cast hd
  let a := √((T \ S).card:ℝ)
  have ha : 0 < a := Real.sqrt_pos.mpr hd'
  have ha2 : a*a = (T \ S).card := Real.mul_self_sqrt hd'.le
  have h1 (v : W n) : ∑ j ∈ S, gain (M v) j (A j ⊗ₖ (1+c j • seen S T A' v)) ≤
      (√(∑ j ∈ S, (1+c j*a)^2)+√(∑ j ∈ S, (1-c j*a)^2))/2*(Fintype.card C*Fintype.card E) := by
    obtain ⟨g1,g2,g3⟩ := seen_sq (S := S) hA' v
    have g4 := split_bound hA (L := a⁻¹ • seen S T A' v) (hermScale g1 _)
      (by rw [smul_mul_smul_comm,g2,smul_smul,← ha2,show a⁻¹*a⁻¹*(a*a) = 1 by field_simp,one_smul])
      (by rw [trace_smul,g3,smul_zero]) (hP v) (fun j => c j*a)
    simpa only [smul_smul,mul_assoc,mul_inv_cancel₀ ha.ne',mul_one] using g4
  have h2 := sum_le_sum (s := univ) fun v _ => h1 v
  rw [sum_const,card_univ,nsmul_eq_mul,show ((Fintype.card (W n):ℕ):ℝ) = 2^n by simp [W]] at h2
  have h3 := isolated_le (lab := lab) (src := src) hA hA' h0 hc hP
  linarith only [h2,h3]

/-- The slot bound at coincident masks, for an arbitrary positive family. -/
theorem slot_diag {S : Finset (Fin n)} (hs : ∀ j, src j ≠ tar lab src j)
    (hB : Full lab S) (h0 : loops lab S = 0) {A : Fin n → Op C} (hA : Axes S A)
    (A' : Fin n → Op E) (c : Fin n → ℝ) {M : W n → W n → Op (C × E)}
    (hP : ∀ v y, (M v y).PosSemidef) (hM : ∀ y, ∀ i ∈ S, ∀ v, M (flip i v) y = M v y) :
    ∑ j ∈ S, ∑ v, wt lab src j v * gain (M v) j (A j ⊗ₖ rest S A' c j v) ≤
      √S.card * ∑ v, ∑ y, (M v y).trace.re := by
  have hi : S ∩ S = S := inter_self S
  rw [slot_reduce hs (by rwa [hi]) A A' c (by rwa [hi])]
  have h1 : ∑ φ, ∑ l ∈ S ∩ S, (if row lab φ ∩ (S ∩ S) = {l} then
        ∑ v, ∑ j ∈ S, (if l = j then 0 else c j*coef lab src j φ*chi (toggle l (row lab φ)) v) *
          gain (M v) j (A j ⊗ₖ A' l) else 0) = 0 := by
    refine sum_eq_zero fun φ _ => sum_eq_zero fun l _ => ite_eq_right ?_
    intro hl
    rw [loops,card_eq_zero,filter_eq_empty_iff] at h0
    exact h0 (mem_univ φ) (by rw [← hi,hl,card_singleton])
  rw [h1,add_zero,Finset.mul_sum]
  refine sum_le_sum fun v _ => ?_
  have h2 := plain_bound hA (isHermitian_one (n := E) (α := ℂ)) (Matrix.one_mul 1) (hP v) (fun _ => 1)
  simpa [seen] using h2

end FrontierB.Blind
end C24
end
