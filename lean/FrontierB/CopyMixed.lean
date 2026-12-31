import FrontierB.CopyPair
import Wave2.QubitFiller
import Frontier.CliffordBits
import FrontierB.WordSectors

/-! Mixed codes built from a mask plan, and their two-copy obstruction. -/
open Matrix Finset
open scoped ComplexOrder Kronecker
noncomputable section
namespace C24
namespace FrontierB.Blind
open Frontier
variable {C D E : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype E]
  [DecidableEq E] {n q N s : ℕ} {β g h p : ℝ}

/-- Three bits per qubit at success `3/4`. -/
lemma cube_code (r : ℕ) (hr : 0 < r) (hn : n ≤ 3*r) :
    ∃ R : W n → Op (Fin (2^r)), Sharp id R (3/4) := by
  have h : ∃ R : W (3*r) → Op (Fin (2^r)), Sharp id R (3/4) := by
    clear hn
    induction r, hr using Nat.le_induction with
    | base => exact qubit_three
    | succ r hr ih =>
      obtain ⟨R,hR⟩ := ih
      obtain ⟨S,hS⟩ := qubit_three
      exact ⟨_,(hR.append hS).relabel (Fintype.equivOfCardEq (by simp [pow_succ]))⟩
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hn
  rw [hm] at h
  obtain ⟨R,hR⟩ := h
  exact hR.shorten

lemma moment_any {ι : Type} [Fintype ι] [DecidableEq ι] {G : ι → Op C} (h : IsClifford G)
    (v : ι → ℝ) (i : ι) : (G i * bloch G v).trace.re = Fintype.card C * v i := by
  have he := trace_bloch_mul h (Pi.single i 1) v
  have hi : bloch G (Pi.single i 1) = 1 + G i := by simp [bloch,Pi.single_apply,ite_smul]
  rw [hi,add_mul,Matrix.one_mul,trace_add,trace_bloch h] at he
  have he' := congrArg Complex.re he
  simp [Pi.single_apply,ite_mul] at he'
  linarith

/-- Signed coefficients of the generator register. -/
def amp (β g h : ℝ) (S : Finset (Fin n)) (j : Fin n) (x : W n) (l : Fin n) : ℝ :=
  (if l = j then β else dim g h S j) * sgn (x l)

omit [Fintype C] in
lemma glow_bloch (S : Finset (Fin n)) (A : Fin n → Op C) (j : Fin n) (x : W n) :
    glow β g h S A j x = bloch (fun l : S => A l) (fun l => amp β g h S j x l) := by
  rw [bloch,sum_coe_sort S (fun l => amp β g h S j x l • A l),glow,rest,add_assoc]
  congr 1
  by_cases hj : j ∈ S
  · rw [← sum_erase_add _ _ hj,act,ite_eq_left hj,smul_smul,amp,ite_eq_left rfl,mul_comm β]
    congr 1
    exact sum_congr rfl fun l hl => by rw [amp,ite_eq_right (ne_of_mem_erase hl)]
  · rw [act,ite_eq_right hj,smul_zero,add_zero,erase_eq_of_notMem hj]
    refine sum_congr rfl fun l hl => ?_
    rw [amp,ite_eq_right (ne_of_mem_of_not_mem hl hj)]

lemma glow_psd {S : Finset (Fin n)} {A : Fin n → Op C} (hA : Axes S A)
    (h1 : β^2+((S.card:ℝ)-1)*g^2 ≤ 1) (h2 : S.card*h^2 ≤ 1) (j : Fin n) (x : W n) :
    (glow β g h S A j x).PosSemidef := by
  rw [glow_bloch]
  apply bloch_posSemidef hA
  rw [sum_coe_sort S (fun l => amp β g h S j x l^2)]
  simp only [amp,mul_pow,sgn_sq,mul_one]
  by_cases hj : j ∈ S
  · rw [← add_sum_erase _ _ hj,ite_eq_left rfl]
    have e : ∑ l ∈ S.erase j, (if l = j then β else dim g h S j)^2 = ((S.card:ℝ)-1)*g^2 := by
      rw [sum_congr rfl fun l hl => by rw [ite_eq_right (ne_of_mem_erase hl),dim,ite_eq_left hj],
        sum_const,nsmul_eq_mul,card_erase_of_mem hj,Nat.cast_sub (card_pos.mpr ⟨j,hj⟩),Nat.cast_one]
    rwa [e]
  · have e : ∑ l ∈ S, (if l = j then β else dim g h S j)^2 = S.card*h^2 := by
      rw [sum_congr rfl fun l hl => by
        rw [ite_eq_right (ne_of_mem_of_not_mem hl hj),dim,ite_eq_right hj],sum_const,nsmul_eq_mul]
    rwa [e]

lemma glow_trace {S : Finset (Fin n)} {A : Fin n → Op C} (hA : Axes S A) (j : Fin n) (x : W n) :
    (glow β g h S A j x).trace = Fintype.card C := by
  rw [glow_bloch,trace_bloch hA]

lemma glow_axis {S : Finset (Fin n)} {A : Fin n → Op C} (hA : Axes S A) {i : Fin n} (hi : i ∈ S)
    (j : Fin n) (x : W n) :
    (A i * glow β g h S A j x).trace.re = Fintype.card C * amp β g h S j x i := by
  rw [glow_bloch]; exact moment_any hA _ ⟨i,hi⟩

namespace Plan
variable (P : Plan n q N s)

/-- Mask label together with the classical report outside the mask. -/
abbrev Reg := Σ S : Fin N, (↥(P.mask S)ᶜ → Bool)

def loc (S : Fin N) (x : W n) : P.Reg := ⟨S,fun i => x i⟩

lemma loc_update {S : Fin N} {j : Fin n} (hj : j ∈ P.mask S) (x : W n) (b : Bool) :
    P.loc S (Function.update x j b) = P.loc S x := by
  unfold loc
  congr 1
  funext i
  exact Function.update_of_ne (fun e => mem_compl.mp i.2 (by rw [e]; exact hj)) _ _

lemma card_reg : Fintype.card P.Reg = N*2^(n-s) := by
  have hc (S : Fin N) : Fintype.card (↥(P.mask S)ᶜ → Bool) = 2^(n-s) := by
    rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,card_compl,Fintype.card_fin,P.size]
  rw [Fintype.card_sigma]
  simp only [hc,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]

/-- Separate bias contributed by one mask. -/
def val (β g h : ℝ) (S : Finset (Fin n)) (i j : Fin n) : ℝ :=
  if i ∈ S then (if i = j then β else dim g h S j) else if i = j then 0 else 1

variable (A : Fin N → Fin n → Op C)

/-- The distinguished mixed state with active bit `j`. -/
def hard (β g h : ℝ) (j : Fin n) (x : W n) : Op (C × P.Reg) :=
  ((N:ℝ)*Fintype.card C)⁻¹ • ∑ S : Fin N, (1/2:ℝ) • ∑ f : Bool,
    liftR (tag (P.loc S (Function.update x j f))) (glow β g h (P.mask S) (A S) j x)

/-- The separate test of bit `i`. -/
def meter (i : Fin n) : Test Bool (C × P.Reg) :=
  flags fun e : P.Reg => if hi : i ∈ P.mask e.1 then Frame.split (A e.1 i)
    else det C (e.2 ⟨i,mem_compl.mpr hi⟩)

variable {A} (hA : ∀ S, Axes (P.mask S) (A S))
include hA

lemma meter_povm (i : Fin n) : IsProjectivePOVM (P.meter A i) := by
  apply IsProjectivePOVM.flags
  intro e
  split_ifs with hi
  · exact Frame.split_projective ((hA e.1).isHermitian ⟨i,hi⟩) (axis_sq (hA e.1) hi)
  · exact det_pvm _ _

lemma hard_density [Nonempty C] (hN : 0 < N) (h1 : β^2+((s:ℝ)-1)*g^2 ≤ 1) (h2 : s*h^2 ≤ 1)
    (j : Fin n) (x : W n) : density (P.hard A β g h j x) := by
  have hg (S) : (glow β g h (P.mask S) (A S) j x).PosSemidef :=
    glow_psd (hA S) (by rwa [P.size]) (by rwa [P.size]) j x
  refine ⟨(posSemidef_sum _ fun S _ => (posSemidef_sum _ fun f _ =>
    (hg S).mul_mul_conjTranspose_same _).smul (by norm_num)).smul (by positivity),?_⟩
  have hN' : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hC : (Fintype.card C:ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [hard,trace_smul,trace_sum,trace_lift (tag_iso _),glow_trace (hA _),sum_const,card_univ,
    Fintype.card_bool,Fintype.card_fin,Complex.real_smul,nsmul_eq_mul]
  push_cast
  field_simp

lemma hard_sep [Nonempty C] (hN : 0 < N) (i j : Fin n) (x : W n) :
    sgn (x i) * ev (P.meter A i) (P.hard A β g h j x) sgn =
      (N:ℝ)⁻¹ * ∑ S, val β g h (P.mask S) i j := by
  have hC : (0:ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  have e1 (S : Fin N) (y : W n) : ev (P.meter A i)
      (liftR (tag (P.loc S y)) (glow β g h (P.mask S) (A S) j x)) sgn =
      Fintype.card C * (if i ∈ P.mask S then amp β g h (P.mask S) j x i else sgn (y i)) := by
    rw [meter,flags_ev]
    change ev (if hi : i ∈ P.mask S then Frame.split (A S i) else det C (y i)) _ sgn = _
    split_ifs with hi
    · rw [ev,Frame.split_pay,glow_axis (hA S) hi]
    · have h : ev (det C (y i)) (glow β g h (P.mask S) (A S) j x) sgn =
          sgn (y i) * (glow β g h (P.mask S) (A S) j x).trace.re := by
        cases y i <;> simp [ev_sum,Frontier.det]
      rw [h,glow_trace (hA S),Complex.natCast_re,mul_comm]
  have e2 (S : Fin N) : sgn (x i) * ((1/2:ℝ) * ∑ f, ev (P.meter A i)
      (liftR (tag (P.loc S (Function.update x j f))) (glow β g h (P.mask S) (A S) j x)) sgn) =
      Fintype.card C * val β g h (P.mask S) i j := by
    simp only [e1,Fintype.sum_bool,val]
    by_cases hi : i ∈ P.mask S
    · simp only [hi,ite_true,amp]
      linear_combination (Fintype.card C:ℝ)*(if i = j then β else dim g h (P.mask S) j)*
        sgn_mul_self (x i)
    · simp only [hi,ite_false]
      by_cases hj : i = j
      · subst i; simp
      · simp only [Function.update_of_ne hj,hj,ite_false]
        linear_combination (Fintype.card C:ℝ)*sgn_mul_self (x i)
  have e3 : ev (P.meter A i) (P.hard A β g h j x) sgn = ((N:ℝ)*Fintype.card C)⁻¹ *
      ∑ S, (1/2:ℝ) * ∑ f, ev (P.meter A i)
        (liftR (tag (P.loc S (Function.update x j f))) (glow β g h (P.mask S) (A S) j x)) sgn := by
    rw [hard,ev_smul]
    simp only [ev,Finset.mul_sum,trace_sum,Complex.re_sum,Matrix.mul_smul,trace_smul,
      Complex.smul_re,smul_eq_mul]
  rw [e3,mul_left_comm,Finset.mul_sum,sum_congr rfl fun S _ => e2 S,← Finset.mul_sum]
  have : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp

end Plan

omit [DecidableEq C] [DecidableEq D] in
lemma gain_kron_sum {ι κ : Type} [Fintype ι] [Fintype κ] (M : W n → Op (C × D)) (j : Fin n)
    (X : ι → Op C) (Y : κ → Op D) :
    gain M j ((∑ a, X a) ⊗ₖ (∑ b, Y b)) = ∑ a, ∑ b, gain M j (X a ⊗ₖ Y b) := by
  have e : (∑ a, X a) ⊗ₖ (∑ b, Y b) = ∑ a, ∑ b, X a ⊗ₖ Y b := by
    ext u v
    simp only [kroneckerMap_apply,Matrix.sum_apply,Finset.sum_mul_sum]
  rw [e,gain_sum]
  exact sum_congr rfl fun a _ => gain_sum _ _ _ _

omit [DecidableEq C] [DecidableEq D] [DecidableEq E] in
lemma gain_lift (M : W n → Op (C × E)) (j : Fin n) (U : Bank C D) (V : Bank E D) (X Y : Op D) :
    gain M j (liftR U X ⊗ₖ liftR V Y) = gain (pull (U ⊗ₖ V) M) j (X ⊗ₖ Y) := by
  have e : liftR U X ⊗ₖ liftR V Y = liftR (U ⊗ₖ V) (X ⊗ₖ Y) := by
    simp only [liftR,conjTranspose_kronecker,mul_kronecker_mul]
  simp only [gain,e,pull_prob]

omit [DecidableEq C] [Fintype D] [DecidableEq E] in
lemma kron_iso {U : Bank C D} {V : Bank E D} (hU : Uᴴ*U = 1) (hV : Vᴴ*V = 1) :
    (U ⊗ₖ V)ᴴ * (U ⊗ₖ V) = 1 := by
  rw [conjTranspose_kronecker,← mul_kronecker_mul,hU,hV,one_kronecker_one]

omit [DecidableEq C] in
lemma score_gain (M : W n → Op C) (x : W n) (j : Fin n) (R : Op C) :
    score x j M R = sgn (x j) * gain M j R := by classical rw [score,ev_sum,gain]

omit [DecidableEq D] [DecidableEq E] in
lemma score_lift_two (M : Test (W n) (E × E)) (x : W n) (j : Fin n) (U : Bank E D) (X : Op D) :
    score x j M (liftR U X ⊗ₖ liftR U X) = score x j (pull (U ⊗ₖ U) M) (X ⊗ₖ X) := by
  rw [score_gain,gain_lift,score_gain]

/-- If the weighted score is small on average, some scored word has small score. -/
lemma Plan.pick (P : Plan n q N s) (hn : 0 < n) (hN : 0 < N) {κ : ℝ} {F : Fin n → W n → ℝ}
    (hF : ∑ j, ∑ x, wt P.lab P.src j x * F j x ≤ κ*(n*2^n)) :
    ∃ j x, On P.lab P.src j x ∧ F j x ≤ κ := by
  by_contra! bad
  have h1 (j : Fin n) : ∑ x, wt P.lab P.src j x = 2^n := by
    have := wt_sum (P.moved j) (P.full ⟨0,hN⟩ ⟨0,hN⟩) (H := fun _ => 1) (fun _ _ _ => rfl)
    simpa [W] using this
  have h2 (j : Fin n) : κ*2^n < ∑ x, wt P.lab P.src j x * F j x := by
    rw [← h1 j,Finset.mul_sum]
    have hle (x) : κ * wt P.lab P.src j x ≤ wt P.lab P.src j x * F j x := by
      by_cases hx : On P.lab P.src j x
      · rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (bad j x hx).le (wt_nonneg _ _ _ _)
      · unfold wt; rw [ite_eq_right hx,mul_zero,zero_mul]
    obtain ⟨x,hx⟩ : ∃ x, On P.lab P.src j x := by
      by_contra! hno
      have h3 : ∑ x, wt P.lab P.src j x = 0 :=
        sum_eq_zero fun x _ => by unfold wt; exact ite_eq_right (hno x)
      rw [h1] at h3
      exact absurd h3 (by positivity)
    refine sum_lt_sum (fun x _ => hle x) ⟨x,mem_univ _,?_⟩
    rw [mul_comm]
    refine mul_lt_mul_of_pos_left (bad j x hx) ?_
    unfold wt; rw [ite_eq_left hx]; positivity
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have h3 := sum_lt_sum_of_nonempty (s := univ) univ_nonempty fun j _ => h2 j
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h3
  linarith only [h3,hF]

/-- Total scored payoff of any joint test of two distinguished states. -/
lemma Plan.hard_total [Nonempty C] (P : Plan n q N s) {A : Fin N → Fin n → Op C}
    (hA : ∀ S, Axes (P.mask S) (A S)) (hN : 0 < N) (hβ : 0 ≤ β) (hg : 0 ≤ g) (hgh : g ≤ h)
    {M : W n → Op ((C × P.Reg) × (C × P.Reg))} (hM : IsPOVM M) :
    ∑ j, ∑ x, wt P.lab P.src j x * score x j M (P.hard A β g h j x ⊗ₖ P.hard A β g h j x) ≤
      β*2^n/N^2*(2*∑ S, ∑ T, slotValue g h P.lab (P.mask S) (P.mask T)) := by
  let G (S T : Fin N) (v w : W n) : W n → Op (C × C) :=
    pull (tag (P.loc S v) ⊗ₖ tag (P.loc T w)) M
  have hG (S T v w) : IsPOVM (G S T v w) := hM.pull (kron_iso (tag_iso _) (tag_iso _))
  have hide (S T) : Hides (P.mask S) (P.mask T) (G S T) :=
    ⟨fun j hj v w b => by change pull _ M = _; rw [P.loc_update hj],
     fun j hj v w b => by change pull _ M = _; rw [P.loc_update hj]⟩
  have hC : (0:ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have e1 (j x) : score x j M (P.hard A β g h j x ⊗ₖ P.hard A β g h j x) =
      (((N:ℝ)*Fintype.card C)⁻¹)^2 * ∑ S, ∑ T,
        pairGain β g h (P.mask S) (P.mask T) (A S) (A T) (G S T) j x := by
    rw [score_gain,Plan.hard,smul_kronecker,kronecker_smul,gain_smul,gain_smul,gain_kron_sum]
    simp only [smul_kronecker,kronecker_smul,gain_smul,gain_kron_sum,gain_lift,pairGain]
    simp only [← Finset.mul_sum]
    ring
  have e2 : ∑ j, ∑ x, wt P.lab P.src j x *
      score x j M (P.hard A β g h j x ⊗ₖ P.hard A β g h j x) =
      (((N:ℝ)*Fintype.card C)⁻¹)^2 * ∑ S, ∑ T, ∑ j, ∑ x, wt P.lab P.src j x *
        pairGain β g h (P.mask S) (P.mask T) (A S) (A T) (G S T) j x := by
    simp only [e1,mul_left_comm (wt _ _ _ _),← Finset.mul_sum]
    congr 1
    simp only [Finset.mul_sum]
    rw [sum_congr rfl fun j _ => sum_comm,sum_comm]
    refine sum_congr rfl fun S _ => ?_
    rw [sum_congr rfl fun j _ => sum_congr rfl fun x _ => rfl,
      sum_congr rfl fun j _ => sum_comm,sum_comm]
  have h3 (S T : Fin N) : ∑ j, ∑ x, wt P.lab P.src j x *
        pairGain β g h (P.mask S) (P.mask T) (A S) (A T) (G S T) j x ≤
      β*(2^n*(Fintype.card C*Fintype.card C)*(slotValue g h P.lab (P.mask S) (P.mask T)+
        slotValue g h P.lab (P.mask T) (P.mask S))) := by
    simp only [pair_signal (hide S T)]
    exact signal_le P.moved (P.full S T) (P.tight S) (P.tight T)
      (fun hne => P.apart S T fun e => hne (by rw [e]))
      (fun hne => P.apart T S fun e => hne (by rw [e])) (hA S) (hA T) hβ hg hgh
      (fun v => hG S T v v) (fun y => (hide S T).diag y)
  rw [e2]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun S _ => sum_le_sum fun T _ => h3 S T)
    (by positivity)).trans_eq ?_
  simp only [← Finset.mul_sum,sum_add_distrib]
  rw [sum_comm (f := fun S T => slotValue g h P.lab (P.mask T) (P.mask S))]
  field_simp
  ring

/-- Two copies of a mask-plan code violate the bound for some word. -/
theorem Plan.refute_mixed {m r : ℕ} {κ : ℝ} [Nonempty C] (P : Plan n q N s)
    {A : Fin N → Fin n → Op C}
    (hA : ∀ S, Axes (P.mask S) (A S)) (hn : 0 < n) (hN : 0 < N) (hβ : 0 ≤ β) (hg : 0 ≤ g)
    (hgh : g ≤ h) (h1 : β^2+((s:ℝ)-1)*g^2 ≤ 1) (h2 : s*h^2 ≤ 1) (hp : p ≤ 3/4)
    (hsep : ∀ i j, 2*p-1 ≤ (N:ℝ)⁻¹ * ∑ S, Plan.val β g h (P.mask S) i j)
    (hval : β/N^2*(2*∑ S, ∑ T, slotValue g h P.lab (P.mask S) (P.mask T)) ≤ κ*n)
    (hκ : κ < (2*p-1)^2) (hr : 0 < r) (hnr : n ≤ 3*r)
    (hm : Fintype.card C*(N*2^(n-s))+2^r ≤ 2^m) :
    ¬ MultiCopyPointwiseConjectureAt 2 n m p := by
  have (x : W n) : Decidable (∃ j, On P.lab P.src j x) := Classical.propDecidable _
  obtain ⟨F,hF⟩ := cube_code (n := n) r hr hnr
  let L := inc (Sum.inl : C × P.Reg → (C × P.Reg) ⊕ Fin (2^r))
  let K := inc (Sum.inr : Fin (2^r) → (C × P.Reg) ⊕ Fin (2^r))
  have hL : Lᴴ*L = 1 := inc_iso Sum.inl_injective
  have hK : Kᴴ*K = 1 := inc_iso Sum.inr_injective
  let R (x : W n) : Op ((C × P.Reg) ⊕ Fin (2^r)) :=
    if hx : ∃ j, On P.lab P.src j x then liftR L (P.hard A β g h hx.choose x) else liftR K (F x)
  have hR (j x) (hx : On P.lab P.src j x) : R x = liftR L (P.hard A β g h j x) := by
    have he : ∃ j, On P.lab P.src j x := ⟨j,hx⟩
    unfold R
    rw [dite_eq_left he,P.uniq _ _ _ he.choose_spec hx]
  have hden (x) : density (R x) := by
    unfold R
    split_ifs with hx
    · exact (P.hard_density hA hN h1 h2 _ x).lift hL
    · exact density.lift (density_of_pure (hF.norm x)) hK
  have hdec (i) : ∃ M : Test Bool ((C × P.Reg) ⊕ Fin (2^r)), IsPOVM M ∧
      ∀ x, p ≤ (M (x i) * R x).trace.re := by
    obtain ⟨M,hM,hm⟩ := hF.sep i
    refine ⟨joinM (P.meter A i) M,(P.meter_povm hA i).1.joinM hM.1,fun x => ?_⟩
    have a1 : pull L (joinM (P.meter A i) M) = P.meter A i := by
      funext t; unfold L; rw [pull,inc_pull]; rfl
    have a2 : pull K (joinM (P.meter A i) M) = M := by
      funext t; unfold K; rw [pull,inc_pull]; rfl
    unfold R
    split_ifs with hx
    · rw [pull_prob,a1]
      have b1 := binary_score (P.meter_povm hA i).1 (P.hard_density hA hN h1 h2 hx.choose x).2 (x i)
      rw [P.hard_sep hA hN] at b1
      linarith only [b1,hsep i hx.choose]
    · rw [pull_prob,a2]; exact hp.trans (hm x)
  obtain ⟨T,hT,hρ⟩ := Word.place (m := m) hden hdec (by
    rw [Fintype.card_sum,Fintype.card_prod,P.card_reg,Fintype.card_fin]; exact hm)
  intro hc
  refine Copies.two_cap (b := κ) hden hT (fun M hM => ?_) hκ (hc _ hρ)
  let : DecidableEq (C × P.Reg) := instDecidableEqProd
  have hM' : IsPOVM (pull (L ⊗ₖ L) M) := by
    convert hM.pull (kron_iso hL hL)
  have ht := P.hard_total hA hN hβ hg hgh hM'
  obtain ⟨j,x,hx,hle⟩ := P.pick hn hN (κ := κ) (ht.trans (by
    have := mul_le_mul_of_nonneg_right hval (show (0:ℝ) ≤ 2^n by positivity)
    refine le_trans (le_of_eq ?_) (this.trans_eq ?_) <;> ring))
  refine ⟨x,j,?_⟩
  rw [hR j x hx]
  exact (score_lift_two M x j L _).trans_le hle

end FrontierB.Blind
end C24
end
