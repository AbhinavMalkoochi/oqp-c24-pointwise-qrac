import FrontierB.CopySuffix

/-! Coherent mask states. The masks and the basis labels of the generator
register are superposed with quadratic phases, and a bit outside the mask is
replaced by a qubit whose sign is part of the seed. -/
open Matrix Finset
open scoped ComplexOrder Kronecker
noncomputable section
namespace C24
namespace FrontierB.Blind
open Frontier
variable {C D E K : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype E]
  [DecidableEq E] [Fintype K] [DecidableEq K] {n q N s R Q : ℕ} {β g h p : ℝ}

/-- The generator state is uniform on half of the register. -/
lemma half_frame {S : Finset (Fin n)} {A : Fin n → Op C} (hA : Axes S A)
    (hR : Fintype.card C = 2*R) (h1 : β^2+((S.card:ℝ)-1)*g^2 = 1) (h2 : S.card*h^2 = 1)
    (j : Fin n) (x : W n) :
    ∃ V : Bank C (Fin R), Vᴴ*V = 1 ∧ V*Vᴴ = (1/2:ℝ) • glow β g h S A j x := by
  have hs : ∑ l : S, amp β g h S j x l^2 = 1 := by
    rw [sum_coe_sort S (fun l => amp β g h S j x l^2)]
    simp only [amp,mul_pow,sgn_sq,mul_one]
    by_cases hj : j ∈ S
    · rw [← add_sum_erase _ _ hj,ite_eq_left rfl,
        sum_congr rfl fun l hl => by rw [ite_eq_right (ne_of_mem_erase hl),dim,ite_eq_left hj],
        sum_const,nsmul_eq_mul,card_erase_of_mem hj,Nat.cast_sub (card_pos.mpr ⟨j,hj⟩),Nat.cast_one]
      exact h1
    · rw [sum_congr rfl fun l hl => by
        rw [ite_eq_right (ne_of_mem_of_not_mem hl hj),dim,ite_eq_right hj],sum_const,nsmul_eq_mul]
      exact h2
  apply project_frame
  · exact ((glow_psd hA h1.le h2.le j x).smul (by norm_num : (0:ℝ) ≤ 1/2)).isHermitian
  · rw [smul_mul_smul_comm,glow_bloch,bloch,add_mul,Matrix.one_mul,mul_add,Matrix.mul_one,hA.sq,hs]
    module
  · rw [trace_smul,glow_trace hA,hR,Fintype.card_fin,Complex.real_smul]
    push_cast; ring

/-- Every vector of that half has the same value on each generator. -/
lemma half_axis {S : Finset (Fin n)} {A : Fin n → Op C} (hA : Axes S A) {j : Fin n} {x : W n}
    {V : Bank C (Fin R)} (hV : Vᴴ*V = 1) (hV' : V*Vᴴ = (1/2:ℝ) • glow β g h S A j x)
    {i : Fin n} (hi : i ∈ S) : Vᴴ*A i*V = amp β g h S j x i • 1 := by
  let c (l : S) : ℝ := amp β g h S j x l
  let X : Op C := ∑ l : S, c l • A l
  have hg : glow β g h S A j x = 1+X := glow_bloch S A j x
  have hX : Xᴴ = X := (hA.sum_isHermitian c).eq
  have e1 : X*V = V := by
    have h1 : (V*Vᴴ)*V = V := by rw [Matrix.mul_assoc,hV,Matrix.mul_one]
    rw [hV',hg,Matrix.smul_mul,Matrix.add_mul,Matrix.one_mul] at h1
    calc
      X*V = (2:ℝ) • ((1/2:ℝ) • (V+X*V)) - V := by module
      _ = V := by rw [h1]; module
  have e2 : Vᴴ*X = Vᴴ := by
    have := congrArg conjTranspose e1
    rwa [conjTranspose_mul,hX] at this
  have e3 : A i*X+X*A i = (2*c ⟨i,hi⟩) • 1 := by
    unfold X
    rw [Finset.mul_sum,Finset.sum_mul,← sum_add_distrib,sum_eq_single_of_mem ⟨i,hi⟩ (mem_univ _)]
    · rw [Matrix.mul_smul,Matrix.smul_mul,axis_sq hA hi]; module
    · intro l _ hl
      have := hA.anticomm ⟨i,hi⟩ l
      rw [ite_eq_right (Ne.symm hl)] at this
      rw [Matrix.mul_smul,Matrix.smul_mul,← smul_add,this,smul_zero]
  have e4 := congrArg (fun Z => Vᴴ*Z*V) e3
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,hV] at e4
  rw [Matrix.mul_assoc Vᴴ (A i * X),Matrix.mul_assoc (A i),e1,← Matrix.mul_assoc Vᴴ X,e2,
    ← Matrix.mul_assoc] at e4
  calc
    _ = (1/2:ℝ) • (Vᴴ*A i*V+Vᴴ*A i*V) := by module
    _ = _ := by rw [e4]; module

lemma tag_block (F : K → Op C) (r r' : K) :
    (tag (D := C) r)ᴴ * blockDiagonal F * tag (D := C) r' = if r = r' then F r else 0 := by
  ext a b
  rw [Matrix.mul_apply]
  simp only [tag,inc,Matrix.mul_apply,Matrix.of_apply,conjTranspose_apply,blockDiagonal_apply]
  rw [sum_eq_single_of_mem (b,r') (mem_univ _) fun c _ hc => by rw [ite_eq_right hc,mul_zero],
    sum_eq_single_of_mem (a,r) (mem_univ _) fun c _ hc => by rw [ite_eq_right hc]; simp]
  split_ifs <;> simp_all

/-- Columns of several frames side by side. -/
def weave {κ : Type} (U : κ → Bank E D) : Bank E (κ × D) := Matrix.of fun a z => U z.1 a z.2

omit [DecidableEq E] [Fintype D] [DecidableEq D] in
lemma weave_gram {κ : Type} (U : κ → Bank E D) (X : Op E) (z z' : κ × D) :
    ((weave U)ᴴ * X * weave U) z z' = ((U z.1)ᴴ * X * U z'.1) z.2 z'.2 := rfl

omit [Fintype E] [DecidableEq E] [DecidableEq D] in
lemma weave_avg {κ : Type} [Fintype κ] (U : κ → Bank E D) :
    weave U * (weave U)ᴴ = ∑ c, U c * (U c)ᴴ := by
  ext a b
  simp only [Matrix.mul_apply,Matrix.sum_apply,Fintype.sum_prod_type]
  rfl

namespace Plan
variable (P : Plan n q N s)

lemma loc_mask {S T : Fin N} (hST : S ≠ T) (x y : W n) : P.loc S x ≠ P.loc T y :=
  fun e => hST (congrArg Sigma.fst e)

lemma loc_ne {S : Fin N} {j : Fin n} (hj : j ∉ P.mask S) (x : W n) :
    P.loc S (Function.update x j false) ≠ P.loc S (Function.update x j true) := by
  intro e
  have h1 := congrFun (eq_of_heq (Sigma.mk.inj e).2) ⟨j,mem_compl.mpr hj⟩
  simp at h1

/-- Outside register of a mask with seed sign `ζ`. -/
def reg (j : Fin n) (x : W n) (ζ : Bool) (S : Fin N) : Bank (C × P.Reg) C :=
  if j ∈ P.mask S then tag (P.loc S x) else √(1/2:ℝ) •
    (tag (P.loc S (Function.update x j false))+sgn ζ • tag (P.loc S (Function.update x j true)))

/-- What a block test sees of one mask. -/
def view (F : P.Reg → Op C) (j : Fin n) (x : W n) (S : Fin N) : Op C :=
  if j ∈ P.mask S then F (P.loc S x) else (1/2:ℝ) •
    (F (P.loc S (Function.update x j false))+F (P.loc S (Function.update x j true)))

lemma reg_block (F : P.Reg → Op C) (j : Fin n) (x : W n) (ζ : Bool) (S T : Fin N) :
    (P.reg (C := C) j x ζ S)ᴴ * blockDiagonal F * P.reg (C := C) j x ζ T = if S = T then P.view F j x S else 0 := by
  have h2 : √(1/2:ℝ)*√(1/2) = 1/2 := Real.mul_self_sqrt (by norm_num)
  by_cases hST : S = T
  · subst T
    rw [ite_eq_left rfl]
    unfold reg view
    by_cases hj : j ∈ P.mask S
    · rw [ite_eq_left hj,ite_eq_left hj,tag_block,ite_eq_left rfl]
    · simp only [hj,ite_false,conjTranspose_smul,conjTranspose_add,star_trivial,Matrix.smul_mul,
        Matrix.mul_smul,Matrix.add_mul,Matrix.mul_add,tag_block,P.loc_ne hj x,(P.loc_ne hj x).symm,
        ite_true,smul_zero,add_zero,zero_add,smul_add,smul_smul]
      rw [show √(1/2:ℝ)*sgn ζ*(√(1/2)*sgn ζ) = √(1/2:ℝ)*√(1/2)*(sgn ζ*sgn ζ) by ring,
        sgn_mul_self,mul_one,h2]
  · rw [ite_eq_right hST]
    have h0 (y z : W n) : (tag (D := C) (P.loc S y))ᴴ * blockDiagonal F * tag (D := C) (P.loc T z) = 0 := by
      rw [tag_block,ite_eq_right (P.loc_mask hST _ _)]
    unfold reg
    split_ifs <;> simp only [conjTranspose_smul,conjTranspose_add,star_trivial,Matrix.smul_mul,
      Matrix.mul_smul,Matrix.add_mul,Matrix.mul_add,h0,smul_zero,add_zero]

lemma reg_gram (j : Fin n) (x : W n) (ζ : Bool) (S T : Fin N) :
    (P.reg (C := C) j x ζ S)ᴴ * P.reg (C := C) j x ζ T = if S = T then 1 else 0 := by
  have h1 := P.reg_block (C := C) (fun _ => 1) j x ζ S T
  have h2 : blockDiagonal (fun _ : P.Reg => (1 : Op C)) = 1 := blockDiagonal_one
  rw [h2,Matrix.mul_one] at h1
  rw [h1]
  congr 1
  unfold view
  split_ifs
  · rfl
  · module

/-- Averaging the seed sign gives the random report. -/
lemma reg_avg (j : Fin n) (x : W n) (S : Fin N) (X : Op C) :
    ∑ ζ, liftR (P.reg (C := C) j x ζ S) X =
      ∑ f, liftR (tag (P.loc S (Function.update x j f))) X := by
  have h2 : √(1/2:ℝ)*√(1/2) = 1/2 := Real.mul_self_sqrt (by norm_num)
  by_cases hj : j ∈ P.mask S
  · simp only [reg,hj,ite_true,P.loc_update hj]
  · simp only [reg,hj,ite_false,Fintype.sum_bool,liftR,conjTranspose_smul,conjTranspose_add,
      star_trivial,Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.mul_add,sgn_true,sgn_false,
      smul_add,smul_smul]
    simp only [mul_one,mul_neg,neg_mul,neg_neg,h2]
    module

omit [Fintype C] in
lemma reg_const {S : Fin N} {j : Fin n} (hj : j ∈ P.mask S) (x : W n) (ζ : Bool) :
    P.reg (C := C) j x ζ S = tag (P.loc S x) := ite_eq_left hj

omit [Fintype C] in
lemma reg_flip {S : Fin N} {j : Fin n} (hj : j ∉ P.mask S) (x : W n) (ζ b : Bool) :
    P.reg (C := C) j (Function.update x j b) ζ S = P.reg (C := C) j x ζ S := by
  simp only [reg,hj,ite_false,Function.update_idem]

/-- Chosen half frames of every mask. -/
def Frames (β g h : ℝ) (A : Fin N → Fin n → Op C)
    (V : Fin n → W n → Fin N → Bank C (Fin R)) : Prop :=
  ∀ j x S, (V j x S)ᴴ*V j x S = 1 ∧
    V j x S*(V j x S)ᴴ = (1/2:ℝ) • glow β g h (P.mask S) (A S) j x

variable {A : Fin N → Fin n → Op C} (V : Fin n → W n → Fin N → Bank C (Fin R))

/-- All superposed columns. -/
def cols (j : Fin n) (x : W n) (ζ : Bool) : Bank (C × P.Reg) (Fin N × Fin R) :=
  weave fun S => P.reg (C := C) j x ζ S * V j x S

/-- The coherent state with seed `(v,w,ζ)`. -/
def coherent [NeZero Q] (ℓ : Fin N × Fin R → ZMod Q) (j : Fin n) (x : W n)
    (z : ZMod Q × ZMod Q × Bool) : Op (C × P.Reg) :=
  ((N:ℝ)*R)⁻¹ • liftR (P.cols V j x z.2.2) (pureV (phase ℓ z.1 z.2.1))

variable {V} (hV : P.Frames β g h A V)
include hV

omit hV in
lemma cols_block (F : P.Reg → Op C) (e : Fin N → ℝ) (j : Fin n) (x : W n) (ζ : Bool)
    (he : ∀ S, (V j x S)ᴴ * P.view F j x S * V j x S = e S • 1) :
    (P.cols V j x ζ)ᴴ * blockDiagonal F * P.cols V j x ζ = diagonal fun z => (e z.1 : ℂ) := by
  ext ⟨S,a⟩ ⟨T,b⟩
  rw [cols,weave_gram]
  dsimp only
  have h1 : (P.reg (C := C) j x ζ S * V j x S)ᴴ * blockDiagonal F *
      (P.reg (C := C) j x ζ T * V j x T) = (V j x S)ᴴ *
        ((P.reg (C := C) j x ζ S)ᴴ * blockDiagonal F * P.reg (C := C) j x ζ T) * V j x T := by
    simp only [conjTranspose_mul,Matrix.mul_assoc]
  rw [h1,P.reg_block,diagonal_apply]
  by_cases hST : S = T
  · subst T
    rw [ite_eq_left rfl,he,Matrix.smul_apply,Matrix.one_apply]
    by_cases hab : a = b <;> simp [hab]
  · rw [ite_eq_right hST,Matrix.mul_zero,Matrix.zero_mul,ite_eq_right (by simp [hST])]
    rfl

lemma cols_iso (j : Fin n) (x : W n) (ζ : Bool) :
    (P.cols V j x ζ)ᴴ * P.cols V j x ζ = 1 := by
  have h1 := P.cols_block (fun _ => 1) (fun _ => 1) j x ζ fun S => by
    have : P.view (fun _ => (1 : Op C)) j x S = 1 := by
      unfold view
      split_ifs
      · rfl
      · module
    rw [this,Matrix.mul_one,(hV j x S).1,one_smul]
  have h2 : blockDiagonal (fun _ : P.Reg => (1 : Op C)) = 1 := blockDiagonal_one
  rw [h2,Matrix.mul_one] at h1
  rw [h1]
  simp

lemma cols_avg (j : Fin n) (x : W n) (ζ : Bool) : P.cols V j x ζ * (P.cols V j x ζ)ᴴ =
    ∑ S, liftR (P.reg (C := C) j x ζ S) ((1/2:ℝ) • glow β g h (P.mask S) (A S) j x) := by
  rw [cols,weave_avg]
  refine sum_congr rfl fun S _ => ?_
  rw [← (hV j x S).2]
  rw [liftR,conjTranspose_mul]
  simp only [Matrix.mul_assoc]

lemma coherent_state [NeZero Q] (hN : 0 < N) (hR : 0 < R) (ℓ : Fin N × Fin R → ZMod Q) (j : Fin n)
    (x : W n) (z : ZMod Q × ZMod Q × Bool) : state (P.coherent V ℓ j x z) := by
  have hc : (0:ℝ) < (N:ℝ)*R := by positivity
  have e : P.coherent V ℓ j x z =
      pureV (√(((N:ℝ)*R)⁻¹) • (P.cols V j x z.2.2 *ᵥ phase ℓ z.1 z.2.1)) := by
    rw [pureV_scale,pureV_mul,Real.sq_sqrt (by positivity)]; rfl
  rw [e]
  apply pureV_state
  rw [← e,coherent,trace_smul,trace_lift (P.cols_iso hV j x _)]
  have h1 : (pureV (phase ℓ z.1 z.2.1)).trace = ((N:ℝ)*R:ℝ) := by
    simp only [trace,diag_apply,pureV_apply,phase_unit]
    simp
  rw [h1,Complex.real_smul,← Complex.ofReal_mul,inv_mul_cancel₀ hc.ne',Complex.ofReal_one]

/-- The separate tests of the mixed code work at every phase. -/
lemma coherent_sep [NeZero Q] (hA : ∀ S, Axes (P.mask S) (A S)) (hN : 0 < N) (hR : 0 < R)
    (ℓ : Fin N × Fin R → ZMod Q) (i j : Fin n) (x : W n) (z : ZMod Q × ZMod Q × Bool) :
    sgn (x i) * ev (P.meter A i) (P.coherent V ℓ j x z) sgn =
      (N:ℝ)⁻¹ * ∑ S, val β g h (P.mask S) i j := by
  let F (r : P.Reg) : Op C := if hi : i ∈ P.mask r.1 then A r.1 i
    else sgn (r.2 ⟨i,mem_compl.mpr hi⟩) • 1
  have h1 : pay (P.meter A i) sgn = blockDiagonal F := by
    have h6 (r : P.Reg) : pay (if hi : i ∈ P.mask r.1 then Frame.split (A r.1 i)
        else det C (r.2 ⟨i,mem_compl.mpr hi⟩)) sgn = F r := by
      by_cases hi : i ∈ P.mask r.1
      · rw [dite_eq_left hi,Frame.split_pay]
        unfold F; rw [dite_eq_left hi]
      · rw [dite_eq_right hi]
        unfold F; rw [dite_eq_right hi]
        rw [pay,Fintype.sum_bool]
        cases r.2 ⟨i,mem_compl.mpr hi⟩ <;> simp [Frontier.det]
    ext ⟨a,r⟩ ⟨b,t⟩
    rw [blockDiagonal_apply]
    simp only [← h6]
    simp only [pay,Matrix.sum_apply,Matrix.smul_apply,meter,flags,blockDiagonal_apply]
    by_cases hrt : r = t
    · simp only [hrt,ite_true]
    · simp only [hrt,ite_false,smul_zero,sum_const_zero]
  have hF1 {S} (hi : i ∈ P.mask S) (y : W n) : F (P.loc S y) = A S i := dite_eq_left hi
  have hF2 {S} (hi : i ∉ P.mask S) (y : W n) : F (P.loc S y) = sgn (y i) • 1 := dite_eq_right hi
  have h3 := P.cols_block F (fun S => sgn (x i)*val β g h (P.mask S) i j) j x z.2.2 fun S => by
    by_cases hi : i ∈ P.mask S
    · have : P.view F j x S = A S i := by
        unfold view; simp only [hF1 hi]
        split_ifs
        · rfl
        · module
      rw [this,half_axis (hA S) (hV j x S).1 (hV j x S).2 hi,amp,val,ite_eq_left hi,mul_comm]
    · have : P.view F j x S = (sgn (x i)*val β g h (P.mask S) i j) • 1 := by
        unfold view; simp only [hF2 hi,val,hi,ite_false]
        by_cases hij : i = j
        · subst i
          simp [hi]
        · simp only [Function.update_of_ne hij,hij,ite_false,mul_one]
          split_ifs
          · rfl
          · module
      rw [this,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,(hV j x S).1]
  have h4 : ev (P.meter A i) (P.coherent V ℓ j x z) sgn =
      ((N:ℝ)*R)⁻¹*∑ z : Fin N × Fin R, sgn (x i)*val β g h (P.mask z.1) i j := by
    rw [ev,h1,coherent,Matrix.mul_smul,trace_smul,Complex.smul_re,smul_eq_mul]
    congr 1
    have h5 (X : Op (C × P.Reg)) (U : Bank (C × P.Reg) (Fin N × Fin R)) (Y : Op (Fin N × Fin R)) :
        (X*liftR U Y).trace = ((Uᴴ*X*U)*Y).trace := by
      rw [liftR,← Matrix.mul_assoc,← Matrix.mul_assoc,trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [h5,h3,trace,Complex.re_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [diag_apply,diagonal_mul,pureV_apply,phase_unit,mul_one,Complex.ofReal_re]
  have hN' : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hR' : (R:ℝ) ≠ 0 := by exact_mod_cast hR.ne'
  rw [h4,Fintype.sum_prod_type]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← Finset.mul_sum,← Finset.mul_sum]
  field_simp
  linear_combination (∑ S, val β g h (P.mask S) i j)*sgn_mul_self (x i)

end Plan
end FrontierB.Blind
end C24
end
