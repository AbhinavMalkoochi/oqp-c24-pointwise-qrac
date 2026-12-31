import FrontierB.CopyCoherent

/-! Two copies of a coherent mask code. After the seed is averaged, distinct
masks give the mixed payoff behind a symmetrizer, and coincident masks cost a
relative `1/|C|` more. Repeated basis labels cost at most their total weight. -/
open Matrix Finset
open scoped ComplexOrder Kronecker
noncomputable section
namespace C24
namespace FrontierB.Blind
open Frontier
variable {C D E : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype E]
  [DecidableEq E] {n q N s R Q : ℕ} {β g h p : ℝ}

lemma four_comm {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    (f : I → J → K → L → ℝ) :
    ∑ i, ∑ j, ∑ k, ∑ l, f i j k l = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l :=
  calc
    _ = ∑ i, ∑ k, ∑ j, ∑ l, f i j k l := sum_congr rfl fun _ _ => sum_comm
    _ = ∑ k, ∑ i, ∑ j, ∑ l, f i j k l := sum_comm
    _ = ∑ k, ∑ i, ∑ l, ∑ j, f i j k l :=
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_congr rfl fun _ _ => sum_comm

omit [Fintype C] [DecidableEq C] [DecidableEq D] [DecidableEq E] in
lemma pull_pull (M : Test (W n) D) (U : Bank D E) (T : Bank E C) :
    pull T (pull U M) = pull (U*T) M := by
  funext y
  simp only [pull,conjTranspose_mul,Matrix.mul_assoc]

omit [Fintype E] [DecidableEq E] in
lemma pull_total {M : Test (W n) D} (hM : IsPOVM M) (U : Bank D E) :
    ∑ y, pull U M y = Uᴴ*U := by
  simp only [pull]
  rw [← Matrix.sum_mul,← Matrix.mul_sum,hM.sum_eq_one,Matrix.mul_one]

namespace Plan
variable (P : Plan n q N s) (M : Test (W n) ((C × P.Reg) × (C × P.Reg)))

/-- The test met by an ordered pair of masks. -/
def met (S T : Fin N) (v w : W n) : Test (W n) (C × C) :=
  pull (sym (C × P.Reg) * (tag (D := C) (P.loc S v) ⊗ₖ tag (D := C) (P.loc T w))) M

lemma met_hides (S T : Fin N) : Hides (P.mask S) (P.mask T) (P.met M S T) :=
  ⟨fun j hj v w b => by unfold met; rw [P.loc_update hj],
   fun j hj v w b => by unfold met; rw [P.loc_update hj]⟩

lemma met_gain (S T : Fin N) (v w : W n) (j : Fin n) (X Y : Op C) :
    gain (P.met M S T v w) j (X ⊗ₖ Y) = gain (pull (sym (C × P.Reg)) M) j
      (liftR (tag (P.loc S v)) X ⊗ₖ liftR (tag (P.loc T w)) Y) := by
  rw [gain_lift,pull_pull]; rfl

variable (A : Fin N → Fin n → Op C)

/-- Scored payoff of an ordered pair of masks, summed over the seed sign. -/
def pairPure (β g h : ℝ) (S T : Fin N) (j : Fin n) (x : W n) : ℝ :=
  sgn (x j) * ∑ ζ, gain (pull (sym (C × P.Reg)) M) j
    (liftR (P.reg (C := C) j x ζ S) ((1/2:ℝ) • glow β g h (P.mask S) (A S) j x) ⊗ₖ
      liftR (P.reg (C := C) j x ζ T) ((1/2:ℝ) • glow β g h (P.mask T) (A T) j x))

omit [Fintype C] in
lemma glow_flip {B : Finset (Fin n)} (F : Fin n → Op C) {j : Fin n} (hB : j ∉ B) (x : W n)
    (b : Bool) : glow β g h B F j (Function.update x j b) = glow β g h B F j x := by
  rw [glow,glow,rest_update,act,ite_eq_right hB,smul_zero,smul_zero]

/-- The seed sign acts as the random report. -/
lemma pairPure_sum (S T : Fin N) (j : Fin n) :
    ∑ x, wt P.lab P.src j x * P.pairPure M A β g h S T j x =
      1/2*∑ x, wt P.lab P.src j x *
        pairGain β g h (P.mask S) (P.mask T) (A S) (A T) (P.met M S T) j x := by
  have half (U : Bank (C × P.Reg) C) (X : Op C) : liftR U ((1/2:ℝ) • X) = (1/2:ℝ) • liftR U X := by
    rw [liftR,Matrix.mul_smul,Matrix.smul_mul]; rfl
  let L := pull (sym (C × P.Reg)) M
  have e0 (x : W n) : P.pairPure M A β g h S T j x = sgn (x j) * (1/4*∑ ζ, gain L j
      (liftR (P.reg (C := C) j x ζ S) (glow β g h (P.mask S) (A S) j x) ⊗ₖ
        liftR (P.reg (C := C) j x ζ T) (glow β g h (P.mask T) (A T) j x))) := by
    unfold pairPure
    simp only [half,smul_kronecker,kronecker_smul,gain_smul,← Finset.mul_sum]
    ring
  by_cases hS : j ∈ P.mask S
  · rw [Finset.mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [e0,pairGain]
    simp only [met_gain,P.loc_update hS,P.reg_const hS]
    have h1 := P.reg_avg j x T (glow β g h (P.mask T) (A T) j x)
    simp only [Fintype.sum_bool] at h1 ⊢
    simp only [← gain_add,← kronecker_add]
    rw [h1,← two_smul ℝ,kronecker_smul,gain_smul]
    ring
  by_cases hT : j ∈ P.mask T
  · rw [Finset.mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [e0,pairGain]
    simp only [met_gain,P.loc_update hT,P.reg_const hT]
    have h1 := P.reg_avg j x S (glow β g h (P.mask S) (A S) j x)
    simp only [Fintype.sum_bool] at h1 ⊢
    have h2 (X Y Z : Op (C × P.Reg)) :
        gain L j (X ⊗ₖ Z) + gain L j (Y ⊗ₖ Z) = gain L j ((X+Y) ⊗ₖ Z) := by
      rw [add_kronecker,gain_add]
    rw [h2,h1,← h2]
    ring
  · have hs (v) : signal β g h (P.mask S) (P.mask T) (A S) (A T) (P.met M S T v v) j v = 0 := by
      rw [signal,act,act,ite_eq_right hS,ite_eq_right hT,zero_kronecker,kronecker_zero,
        gain_zero,add_zero]
    rw [pair_signal (P.met_hides M S T)]
    simp only [hs,mul_zero,sum_const_zero]
    apply sum_eq_zero_of_flip_n j
    intro x
    have hw : wt P.lab P.src j (Function.update x j (!x j)) = wt P.lab P.src j x :=
      wt_update P.lab P.src j x _
    rw [hw,e0,e0]
    simp only [glow_flip _ hS,glow_flip _ hT,P.reg_flip hS,P.reg_flip hT,Function.update_self,
      sgn_not]
    ring

variable {M A} (hM : IsPOVM M) (hA : ∀ S, Axes (P.mask S) (A S))
include hM hA

lemma pair_total (hβ : 0 ≤ β) (hg : 0 ≤ g) (hgh : g ≤ h) (S T : Fin N) :
    ∑ j, ∑ x, wt P.lab P.src j x *
        pairGain β g h (P.mask S) (P.mask T) (A S) (A T) (P.met M S T) j x ≤
      β*(2^n*(Fintype.card C*Fintype.card C)*(slotValue g h P.lab (P.mask S) (P.mask T)+
        slotValue g h P.lab (P.mask T) (P.mask S))) +
      if S = T then β*(2^n*(2*√s*Fintype.card C)) else 0 := by
  simp only [pair_signal (P.met_hides M S T)]
  by_cases hST : S = T
  · subst T
    have hfull : Full P.lab (P.mask S) := by simpa using P.full S S
    refine (signal_diag P.moved hfull (P.tight S) (hA S) hβ (M := fun v => P.met M S S v v)
      (fun v y => ?_) (fun y i hi v => (P.met_hides M S S).diag y i (by simpa using hi) v)).trans ?_
    · exact (hM.posSemidef y).conjTranspose_mul_mul_same _
    · have ht (v : W n) : ∑ y, (P.met M S S v v y).trace.re =
          Fintype.card C*Fintype.card C+Fintype.card C := by
        rw [← Complex.re_sum,← trace_sum]
        unfold met
        rw [pull_total hM]
        have hi := tag_iso (D := C) (P.loc S v)
        have e : (sym (C × P.Reg) * (tag (D := C) (P.loc S v) ⊗ₖ tag (D := C) (P.loc S v)))ᴴ *
            (sym (C × P.Reg) * (tag (D := C) (P.loc S v) ⊗ₖ tag (D := C) (P.loc S v))) =
            1+swap C := by
          rw [conjTranspose_mul,sym_adj,Matrix.mul_assoc,← Matrix.mul_assoc (sym _),sym_sq,
            Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,swap_kron,← Matrix.mul_assoc,
            conjTranspose_kronecker,← mul_kronecker_mul,hi,one_kronecker_one,Matrix.one_mul]
        rw [e,trace_add,trace_one,swap_trace,Fintype.card_prod]
        push_cast
        simp
      simp only [ht,sum_const,card_univ,nsmul_eq_mul,ite_true]
      rw [slotValue,ite_eq_left rfl,P.size]
      have hW : ((Fintype.card (W n):ℕ):ℝ) = 2^n := by simp [W]
      rw [hW]
      exact le_of_eq (by ring)
  · rw [ite_eq_right hST,add_zero]
    refine signal_le P.moved (P.full S T) (P.tight S) (P.tight T)
      (fun hne => P.apart S T hST) (fun hne => P.apart T S (Ne.symm hST)) (hA S) (hA T) hβ hg hgh
      (M := fun v => P.met M S T v v) (fun v => ?_) (fun y => (P.met_hides M S T).diag y)
    exact hM.pull (sym_iso (tag_iso _) (tag_iso _) (tag_orthogonal _ _ (P.loc_mask hST _ _)))

variable {V : Fin n → W n → Fin N → Bank C (Fin R)} (hV : P.Frames β g h A V)
include hV

omit hA in
/-- The seed average at one word. -/
lemma coherent_score [Fact Q.Prime] (hQ : Q ≠ 2) {ℓ : Fin N × Fin R → ZMod Q}
    (hℓ : Function.Injective ℓ) (j : Fin n) (x : W n) :
    ∑ z, score x j M (P.coherent V ℓ j x z ⊗ₖ P.coherent V ℓ j x z) ≤
      (((N:ℝ)*R)⁻¹)^2*(Q:ℝ)^2*(∑ S, ∑ T, P.pairPure M A β g h S T j x+2*((N:ℝ)*R)) := by
  let a : ℝ := ((N:ℝ)*R)⁻¹
  let B (ζ : Bool) := P.cols V j x ζ
  let Δ : Op ((Fin N × Fin R) × (Fin N × Fin R)) := diagonal fun a => if a.1 = a.2 then 1 else 0
  have h1 (v w : ZMod Q) (ζ : Bool) : score x j M
      (P.coherent V ℓ j x (v,w,ζ) ⊗ₖ P.coherent V ℓ j x (v,w,ζ)) = a^2*(sgn (x j)*gain M j
        (liftR (B ζ) (pureV (phase ℓ v w)) ⊗ₖ liftR (B ζ) (pureV (phase ℓ v w)))) := by
    rw [score_gain,coherent,smul_kronecker,kronecker_smul,gain_smul,gain_smul]
    ring
  have h2 (ζ : Bool) : -sgn (x j)*gain (pull (B ζ ⊗ₖ B ζ) M) j Δ ≤ (N:ℝ)*R := by
    have hi := P.cols_iso hV j x ζ
    have hp := hM.pull (kron_iso hi hi)
    have hΔ : Δ.PosSemidef := by
      apply posSemidef_diagonal_iff.mpr
      intro c; split_ifs <;> simp
    have h3 := gain_abs hp.posSemidef j hΔ
    rw [hp.sum_eq_one,Matrix.one_mul] at h3
    have h4 : Δ.trace.re = (N:ℝ)*R := by
      rw [trace_diagonal,Fintype.sum_prod_type]
      simp
    rw [h4] at h3
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    have : |-sgn (x j)| = 1 := by cases x j <;> simp
    rw [this,one_mul]; exact h3
  have h5 (ζ : Bool) : ∑ v, ∑ w, score x j M
      (P.coherent V ℓ j x (v,w,ζ) ⊗ₖ P.coherent V ℓ j x (v,w,ζ)) ≤ a^2*(Q:ℝ)^2*
      (sgn (x j)*(∑ S, ∑ T, gain (pull (sym (C × P.Reg)) M) j
        (liftR (P.reg (C := C) j x ζ S) ((1/2:ℝ) • glow β g h (P.mask S) (A S) j x) ⊗ₖ
          liftR (P.reg (C := C) j x ζ T) ((1/2:ℝ) • glow β g h (P.mask T) (A T) j x)))+
        (N:ℝ)*R) := by
    simp only [h1,← Finset.mul_sum]
    rw [phase_average hQ hℓ]
    have h6 := P.cols_avg hV j x ζ
    change B ζ * (B ζ)ᴴ = _ at h6
    rw [h6,gain_symmetrize]
    have h7 := mul_le_mul_of_nonneg_left (h2 ζ) (show 0 ≤ a^2*(Q:ℝ)^2 by positivity)
    linarith only [h7]
  have h8 : ∑ z, score x j M (P.coherent V ℓ j x z ⊗ₖ P.coherent V ℓ j x z) =
      ∑ ζ, ∑ v, ∑ w, score x j M
        (P.coherent V ℓ j x (v,w,ζ) ⊗ₖ P.coherent V ℓ j x (v,w,ζ)) := by
    simp only [Fintype.sum_prod_type,Fintype.sum_bool,sum_add_distrib]
  rw [h8]
  refine (sum_le_sum fun ζ _ => h5 ζ).trans_eq ?_
  unfold pairPure
  simp only [Fintype.sum_bool,Finset.mul_sum,sum_add_distrib,mul_add]
  ring

/-- Total payoff of the coherent states over the prior and every seed. -/
theorem coherent_total [Fact Q.Prime] (hQ : Q ≠ 2) {ℓ : Fin N × Fin R → ZMod Q}
    (hℓ : Function.Injective ℓ) (hN : 0 < N) (hR : 0 < R) (hC : Fintype.card C = 2*R)
    (hβ : 0 ≤ β) (hg : 0 ≤ g) (hgh : g ≤ h) :
    ∑ j, ∑ x, wt P.lab P.src j x *
        ∑ z, score x j M (P.coherent V ℓ j x z ⊗ₖ P.coherent V ℓ j x z) ≤
      2*(Q:ℝ)^2*2^n*(β/N^2*(2*∑ S, ∑ T, slotValue g h P.lab (P.mask S) (P.mask T))+
        β*√s/(N*R)+n/(N*R)) := by
  let a : ℝ := (((N:ℝ)*R)⁻¹)^2*(Q:ℝ)^2
  have ha : 0 ≤ a := by positivity
  have hw (j : Fin n) : ∑ x, wt P.lab P.src j x = 2^n := by
    have := wt_sum (P.moved j) (P.full ⟨0,hN⟩ ⟨0,hN⟩) (H := fun _ => 1) (fun _ _ _ => rfl)
    simpa [W] using this
  have h1 : ∑ j, ∑ x, wt P.lab P.src j x *
        ∑ z, score x j M (P.coherent V ℓ j x z ⊗ₖ P.coherent V ℓ j x z) ≤
      ∑ j, ∑ x, wt P.lab P.src j x *
        (a*(∑ S, ∑ T, P.pairPure M A β g h S T j x+2*((N:ℝ)*R))) :=
    sum_le_sum fun j _ => sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      (P.coherent_score hM hV hQ hℓ j x) (wt_nonneg _ _ _ _)
  have h2 : ∑ j, ∑ x, wt P.lab P.src j x *
        (a*(∑ S, ∑ T, P.pairPure M A β g h S T j x+2*((N:ℝ)*R))) =
      a*(∑ S, ∑ T, ∑ j, ∑ x, wt P.lab P.src j x * P.pairPure M A β g h S T j x+
        2*((N:ℝ)*R)*(n*2^n)) := by
    have e (j x) : wt P.lab P.src j x *
        (a*(∑ S, ∑ T, P.pairPure M A β g h S T j x+2*((N:ℝ)*R))) =
        a*(∑ S, ∑ T, wt P.lab P.src j x * P.pairPure M A β g h S T j x)+
          a*(2*((N:ℝ)*R))*wt P.lab P.src j x := by
      simp only [← Finset.mul_sum]; ring
    simp only [e,sum_add_distrib,← Finset.mul_sum,hw,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul]
    rw [mul_add]
    congr 1
    · congr 1
      refine Eq.trans ?_ (four_comm fun j x S T =>
        wt P.lab P.src j x * P.pairPure M A β g h S T j x)
      simp only [Finset.mul_sum]
    · ring
  have h3 : ∑ S, ∑ T, ∑ j, ∑ x, wt P.lab P.src j x * P.pairPure M A β g h S T j x ≤
      ∑ S, ∑ T, 1/2*(β*(2^n*(Fintype.card C*Fintype.card C)*
        (slotValue g h P.lab (P.mask S) (P.mask T)+slotValue g h P.lab (P.mask T) (P.mask S))) +
      if S = T then β*(2^n*(2*√s*Fintype.card C)) else 0) := by
    refine sum_le_sum fun S _ => sum_le_sum fun T _ => ?_
    simp only [P.pairPure_sum M A S T]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (P.pair_total hM hA hβ hg hgh S T) (by norm_num)
  refine h1.trans (h2.trans_le ?_)
  refine (mul_le_mul_of_nonneg_left (add_le_add_left h3 _) ha).trans_eq ?_
  simp only [← Finset.mul_sum,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  rw [sum_comm (f := fun S T => slotValue g h P.lab (P.mask T) (P.mask S)),hC]
  have hN' : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hR' : (R:ℝ) ≠ 0 := by exact_mod_cast hR.ne'
  unfold a
  push_cast
  field_simp
  ring

omit hM hA hV

/-- Two copies of a deterministic pure mask code violate the bound for some word. -/
theorem refute_pure [Nonempty C] [Fact Q.Prime] {m r k : ℕ} {κ : ℝ}
    (hA : ∀ S, Axes (P.mask S) (A S))
    (hn : 0 < n) (hN : 0 < N) (hR : 0 < R) (hC : Fintype.card C = 2*R) (hβ : 0 ≤ β) (hg : 0 ≤ g)
    (hgh : g ≤ h) (h1 : β^2+((s:ℝ)-1)*g^2 = 1) (h2 : s*h^2 = 1) (hp : p ≤ 3/4)
    (hsep : ∀ i j, 2*p-1 ≤ (N:ℝ)⁻¹ * ∑ S, val β g h (P.mask S) i j)
    (hval : β/N^2*(2*∑ S, ∑ T, slotValue g h P.lab (P.mask S) (P.mask T))+
      β*√s/(N*R)+n/(N*R) ≤ κ*n)
    (hκ : κ < (2*p-1)^2) (hQ : Q ≠ 2) (hQN : N*R ≤ Q) (hk : 0 < k) (hQk : Q*(Q*2) ≤ 2^k)
    (hr : 0 < r) (hnr : n+3*k ≤ 3*r)
    (hm : Fintype.card C*(N*2^(n-s))*2^k+2^r ≤ 2^m) :
    ¬ MultiCopyPurePointwiseConjectureAt 2 (n+3*k) m p := by
  have (x : W n) : Decidable (∃ j, On P.lab P.src j x) := Classical.propDecidable _
  let : DecidableEq (C × P.Reg) := instDecidableEqProd
  obtain ⟨F,κ',hF⟩ := hidden_seeds k hk
  obtain ⟨G,hG⟩ := cube_code (n := n+3*k) r hr hnr
  obtain ⟨ℓ⟩ := Function.Embedding.nonempty_of_card_le (α := Fin N × Fin R) (β := ZMod Q)
    (by rw [ZMod.card]; simpa using hQN)
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le (α := ZMod Q × ZMod Q × Bool)
    (β := Fin (2^k)) (by simpa [ZMod.card] using hQk)
  let dec : Fin (2^k) → ZMod Q × ZMod Q × Bool := Function.invFun ι
  have hdec (z) : dec (ι z) = z := Function.leftInverse_invFun ι.injective z
  choose V hV using fun (j : Fin n) (x : W n) (S : Fin N) => half_frame (hA S) hC
    (by rw [P.size]; exact h1) (by rw [P.size]; exact h2) j x
  have hV' : P.Frames β g h A V := hV
  let ψ (j : Fin n) (x : W n) (z) : Op (C × P.Reg) := P.coherent V ℓ j x z
  have hψ (j x z) : state (ψ j x z) := P.coherent_state hV' hN hR ℓ j x z
  let lft (z : W (n+3*k)) : W n := fun i => z (Fin.castAdd (3*k) i)
  let rgt (z : W (n+3*k)) : W (3*k) := fun i => z (Fin.natAdd n i)
  let B := (C × P.Reg) × Fin (2^k)
  let L := inc (Sum.inl : B → B ⊕ Fin (2^r))
  let K := inc (Sum.inr : Fin (2^r) → B ⊕ Fin (2^r))
  have hL : Lᴴ*L = 1 := inc_iso Sum.inl_injective
  have hK : Kᴴ*K = 1 := inc_iso Sum.inr_injective
  let X (z : W (n+3*k)) (j : Fin n) : Op B := ψ j (lft z) (dec (κ' (rgt z))) ⊗ₖ F (rgt z)
  let T (z : W (n+3*k)) : Op (B ⊕ Fin (2^r)) :=
    if hz : ∃ j, On P.lab P.src j (lft z) then liftR L (X z hz.choose) else liftR K (G z)
  have hT (j z) (hz : On P.lab P.src j (lft z)) : T z = liftR L (X z j) := by
    have he : ∃ j, On P.lab P.src j (lft z) := ⟨j,hz⟩
    unfold T
    rw [dite_eq_left he,P.uniq _ _ _ he.choose_spec hz]
  have hst (z) : state (T z) := by
    unfold T
    split_ifs with hz
    · exact ((hψ _ _ _).tensor (hF.sharp.norm _)).lift hL
    · exact (hG.norm z).lift hK
  have hden (z) : density (T z) := density_of_pure (hst z)
  have join (i) (M : Test Bool B) (hM : IsPOVM M)
      (hMs : ∀ z j, p ≤ (M (z i) * X z j).trace.re) :
      ∃ M : Test Bool (B ⊕ Fin (2^r)), IsPOVM M ∧ ∀ z, p ≤ (M (z i) * T z).trace.re := by
    obtain ⟨M',hM',hm'⟩ := hG.sep i
    refine ⟨joinM M M',hM.joinM hM'.1,fun z => ?_⟩
    have a1 : pull L (joinM M M') = M := by
      funext t; unfold L; rw [pull,inc_pull]; rfl
    have a2 : pull K (joinM M M') = M' := by
      funext t; unfold K; rw [pull,inc_pull]; rfl
    unfold T
    split_ifs with hz
    · rw [pull_prob,a1]; exact hMs z _
    · rw [pull_prob,a2]; exact hp.trans (hm' z)
  have hsepT (i) : ∃ M : Test Bool (B ⊕ Fin (2^r)), IsPOVM M ∧
      ∀ z, p ≤ (M (z i) * T z).trace.re := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · have hM := P.meter_povm hA i
      refine join _ (fun b => P.meter A i b ⊗ₖ 1) ⟨fun b =>
        (hM.1.posSemidef b).kronecker PosSemidef.one,?_⟩ fun z j => ?_
      · rw [Fintype.sum_bool,← add_kronecker,← Fintype.sum_bool,hM.1.sum_eq_one,one_kronecker_one]
      · unfold X
        rw [← mul_kronecker_mul,Matrix.one_mul,trace_kronecker,(hF.sharp.norm _).2,mul_one]
        have b1 := binary_score hM.1 (hψ j (lft z) (dec (κ' (rgt z)))).2 (lft z i)
        unfold ψ at b1
        rw [P.coherent_sep hV' hA hN hR] at b1
        change p ≤ (P.meter A i (lft z i) * P.coherent V ℓ j (lft z) _).trace.re
        linarith only [b1,hsep i j]
    · obtain ⟨M,hM,hm⟩ := hF.sharp.sep i
      refine join _ (fun b => (1 : Op (C × P.Reg)) ⊗ₖ M b) ⟨fun b =>
        PosSemidef.one.kronecker (hM.1.posSemidef b),?_⟩ fun z j => ?_
      · rw [Fintype.sum_bool,← kronecker_add,← Fintype.sum_bool,hM.1.sum_eq_one,one_kronecker_one]
      · unfold X
        rw [← mul_kronecker_mul,Matrix.one_mul,trace_kronecker,(hψ _ _ _).2,one_mul]
        exact hp.trans (hm (rgt z))
  obtain ⟨U,hU,hρ⟩ := Word.place (m := m) hden hsepT (by
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,P.card_reg,Fintype.card_fin,
      Fintype.card_fin]
    exact hm)
  intro hc
  refine Copies.two_cap (b := κ) hden hU (fun M hM => ?_) hκ
    (hc _ ⟨fun z => ((hst z).lift hU).pure,hρ.decodable⟩)
  have hM1 : IsPOVM (pull (L ⊗ₖ L) M) := by
    convert hM.pull (kron_iso hL hL)
  obtain ⟨M0,hM0,hstrip⟩ := hF.strip (prefix_povm hM1)
  have ht := P.coherent_total hM0 hA hV' hQ ℓ.injective hN hR hC hβ hg hgh
  have hQ0 : (0:ℝ) < Q := by exact_mod_cast (Fact.out : Q.Prime).pos
  let c : ℝ := 2*(Q:ℝ)^2
  have hc0 : 0 < c := by positivity
  obtain ⟨j,x,hx,hle⟩ := P.pick hn hN (κ := κ)
    (F := fun j x => c⁻¹*∑ z, score x j M0 (ψ j x z ⊗ₖ ψ j x z)) (by
      simp only [mul_left_comm _ c⁻¹,← Finset.mul_sum]
      rw [inv_mul_le_iff₀ hc0]
      refine ht.trans ?_
      have := mul_le_mul_of_nonneg_left hval (show 0 ≤ 2*(Q:ℝ)^2*2^n by positivity)
      refine this.trans_eq ?_
      unfold c; ring)
  rw [inv_mul_le_iff₀ hc0] at hle
  obtain ⟨z,-,hz⟩ : ∃ z ∈ (univ : Finset (ZMod Q × ZMod Q × Bool)),
      score x j M0 (ψ j x z ⊗ₖ ψ j x z) ≤ κ := by
    refine exists_le_of_sum_le ⟨(0,0,false),mem_univ _⟩ (hle.trans_eq ?_)
    rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_prod,ZMod.card,Fintype.card_bool,
      nsmul_eq_mul]
    unfold c; push_cast; ring
  obtain ⟨b,hb,hbz⟩ : ∃ b, κ' b = ι z ∧ score x j (prefix' (pull (L ⊗ₖ L) M))
      ((ψ j x z ⊗ₖ F b) ⊗ₖ (ψ j x z ⊗ₖ F b)) ≤ κ := by
    by_contra! bad
    have e1 : ∑ b, (if κ' b = ι z then score x j (prefix' (pull (L ⊗ₖ L) M))
        ((ψ j x z ⊗ₖ F b) ⊗ₖ (ψ j x z ⊗ₖ F b)) else 0) =
        hits κ' (ι z)*score x j M0 (ψ j x z ⊗ₖ ψ j x z) := by
      have e2 (b) : (if κ' b = ι z then score x j (prefix' (pull (L ⊗ₖ L) M))
          ((ψ j x z ⊗ₖ F b) ⊗ₖ (ψ j x z ⊗ₖ F b)) else 0) = ∑ y, sgn (x j)*(sgn (y j)*
            (if κ' b = ι z then (prefix' (pull (L ⊗ₖ L) M) y *
              ((ψ j x z ⊗ₖ F b) ⊗ₖ (ψ j x z ⊗ₖ F b))).trace.re else 0)) := by
        split_ifs
        · rw [score_gain,gain,Finset.mul_sum]
        · simp
      simp only [e2]
      rw [sum_comm]
      simp only [← Finset.mul_sum,hstrip]
      rw [score_gain,gain,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
      exact sum_congr rfl fun y _ => by ring
    have h0 := hF.hits_pos (ι z)
    have e3 : 0 < ∑ b, (if κ' b = ι z then score x j (prefix' (pull (L ⊗ₖ L) M))
        ((ψ j x z ⊗ₖ F b) ⊗ₖ (ψ j x z ⊗ₖ F b))-κ else 0) := by
      refine sum_pos' (fun b _ => ?_) ?_
      · split_ifs with hb
        · exact (sub_pos.mpr (bad b hb)).le
        · exact le_rfl
      · obtain ⟨b,hb⟩ : ∃ b, κ' b = ι z := by
          by_contra! hno
          have : hits κ' (ι z) = 0 := sum_eq_zero fun b _ => ite_eq_right (hno b)
          exact h0.ne' this
        exact ⟨b,mem_univ _,by rw [ite_eq_left hb]; exact sub_pos.mpr (bad b hb)⟩
    have e4 : ∑ b, (if κ' b = ι z then score x j (prefix' (pull (L ⊗ₖ L) M))
        ((ψ j x z ⊗ₖ F b) ⊗ₖ (ψ j x z ⊗ₖ F b))-κ else 0) =
        hits κ' (ι z)*score x j M0 (ψ j x z ⊗ₖ ψ j x z)-hits κ' (ι z)*κ := by
      rw [← e1,hits,Finset.sum_mul,← sum_sub_distrib]
      exact sum_congr rfl fun b _ => by split_ifs <;> ring
    rw [e4] at e3
    linarith only [e3,mul_le_mul_of_nonneg_left hz h0.le]
  have hl : lft (Fin.append x b) = x := by funext i; exact Fin.append_left _ _ _
  have hr' : rgt (Fin.append x b) = b := by funext i; exact Fin.append_right _ _ _
  refine ⟨Fin.append x b,Fin.castAdd (3*k) j,?_⟩
  rw [hT j _ (by rw [hl]; exact hx)]
  refine (score_lift_two M _ _ L _).trans_le ?_
  rw [prefix_score]
  unfold X
  rw [hl,hr',hb,hdec]
  exact hbz

end Plan
end FrontierB.Blind
end C24
end
