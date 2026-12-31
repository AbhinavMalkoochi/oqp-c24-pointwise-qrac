import Frontier.Variance

/-! A positive quadratic form on matrices for two subeffects. Weighted
completions of squares replace norm estimates, also at zero weight. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24.Frontier.Bridge
variable {D : Type} [Fintype D] [DecidableEq D] {A B C H X Y Z : Op D}

def φ (A B X : Op D) := (A*(X*B*Xᴴ)).trace.re
def τ (H A B : Op D) := (A*H*B*H).trace.re

lemma pos (ha : A.PosSemidef) (hb : B.PosSemidef) (X : Op D) :
    0 ≤ φ A B X := trace_mul_nonneg ha (hb.mul_mul_conjTranspose_same X)

omit [DecidableEq D] in
lemma swap (A B X : Op D) : φ A B X = φ B A Xᴴ := by
  rw [φ,φ,conjTranspose_conjTranspose]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc (A*X),trace_mul_comm,← Matrix.mul_assoc]

omit [DecidableEq D] in
lemma sub (A B C X : Op D) : φ (A-C) B X = φ A B X - φ C B X := by
  rw [φ,φ,φ,sub_mul,trace_sub,Complex.sub_re]

omit [DecidableEq D] in
lemma add (A B C X : Op D) : φ (A+C) B X = φ A B X + φ C B X := by
  rw [φ,φ,φ,add_mul,trace_add,Complex.add_re]

lemma first_mono (ha : (C-A).PosSemidef) (hb : B.PosSemidef) (X : Op D) :
    φ A B X ≤ φ C B X := by
  have h := pos ha hb X
  rwa [sub,sub_nonneg] at h

lemma last_mono (ha : A.PosSemidef) (hb : (C-B).PosSemidef) (X : Op D) :
    φ A B X ≤ φ A C X := by
  rw [swap,swap A C]
  exact first_mono hb ha _

omit [DecidableEq D] in
lemma herm (hh : H.IsHermitian) (A B : Op D) : φ A B H = τ H A B := by
  rw [φ,hh.eq,τ,← Matrix.mul_assoc,← Matrix.mul_assoc]

omit [DecidableEq D] in
lemma symm (H A B : Op D) : τ H A B = τ H B A := by rw [τ,τ,crossed A B H]

lemma tau_pos (hH : H.IsHermitian) (ha : A.PosSemidef) (hb : B.PosSemidef) :
    0 ≤ τ H A B := by rw [← herm hH]; exact pos ha hb _

omit [DecidableEq D] in
lemma tau_add (H A B C : Op D) : τ H (A+B) C = τ H A C + τ H B C := by
  simp only [τ,add_mul,trace_add,Complex.add_re]

omit [DecidableEq D] in
lemma tau_add' (H A B C : Op D) : τ H A (B+C) = τ H A B + τ H A C := by
  simp only [τ,mul_add,add_mul,trace_add,Complex.add_re]

omit [DecidableEq D] in
lemma tau_sub (H A B C : Op D) : τ H (A-B) C = τ H A C - τ H B C := by
  simp only [τ,sub_mul,trace_sub,Complex.sub_re]

omit [DecidableEq D] in
lemma tau_sub' (H A B C : Op D) : τ H A (B-C) = τ H A B - τ H A C := by
  simp only [τ,mul_sub,sub_mul,trace_sub,Complex.sub_re]

lemma tau_square (hH : H.PosSemidef) (ha : A.IsHermitian) : 0 ≤ τ H A A := by
  have h := trace_mul_nonneg (hH.mul_mul_conjTranspose_same A) hH
  rwa [ha.eq] at h

lemma phi_pair (ha : A.PosSemidef) (hb : B.PosSemidef) (X Y : Op D) :
    φ A B (X+Y) ≤ 2*(φ A B X + φ A B Y) := by
  have h := pos ha hb (X-Y)
  simp only [φ,conjTranspose_add,conjTranspose_sub,add_mul,mul_add,sub_mul,mul_sub,
    trace_add,trace_sub,Complex.add_re,Complex.sub_re] at h ⊢
  linarith only [h]

lemma phi_weight (ha : A.PosSemidef) (hb : B.PosSemidef) (Z U : Op D) (a : ℝ) :
    a*φ A B (Z+U) ≤ (a+2)*φ A B Z + (a+a^2/2)*φ A B U := by
  have h := pos ha hb ((2:ℝ) • Z - a • U)
  simp only [φ,conjTranspose_add,conjTranspose_sub,conjTranspose_smul,star_trivial,
    add_mul,mul_add,sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,trace_smul,
    trace_add,trace_sub,Complex.add_re,Complex.sub_re,Complex.smul_re,smul_eq_mul] at h ⊢
  linarith only [h]

lemma off_diag (ha : A.PosSemidef) (hb : B.PosSemidef) (hab : (1-(A+B)).PosSemidef)
    (hz : Zᴴ = -Z) : 2 * φ A B Z ≤ φ 1 1 Z := by
  have hs : φ B A Z = φ A B Z := by
    rw [swap,hz]
    simp [φ]
  have ht := (first_mono hab (ha.add hb) Z).trans (last_mono PosSemidef.one hab Z)
  rw [add,swap A,swap B,add,add,← swap,← swap,← swap,← swap] at ht
  linarith only [ht,hs,pos ha ha Z,pos hb hb Z]

lemma comm (hh : H.IsHermitian) (hx : X.IsHermitian) (hx2 : X*X = X) :
    φ 1 1 (H*X-X*H) = 2 * τ H X (1-X) := by
  rw [φ,Matrix.one_mul,Matrix.mul_one,trace_mul_comm,comm_square hh hx,tau_sub',τ,τ,
    cost,hx2,Matrix.mul_one]
  have he : (H*X*H*X).trace = (X*H*X*H).trace := by
    rw [trace_mul_cycle,← Matrix.mul_assoc]
  rw [he,trace_mul_comm (H*H) X,Matrix.mul_assoc X H H]

lemma project (hh : H.IsHermitian) (hx : X.IsHermitian) (hx2 : X*X = X) (A : Op D) :
    φ A 1 (H*X) = τ H A X := by
  rw [φ,τ,Matrix.mul_one,conjTranspose_mul,hh.eq,hx.eq,← Matrix.mul_assoc (H*X) X H,
    Matrix.mul_assoc H X X,hx2]
  simp only [Matrix.mul_assoc]

/-- The commutator split of the PGM cross term, with no inverses. -/
lemma bridge (ha : A.PosSemidef) (hb : B.PosSemidef) (hab : (1-(A+B)).PosSemidef)
    (hh : H.IsHermitian) (hx : X.IsHermitian) (hx2 : X*X = X)
    (a : ℝ) (ha' : 0 ≤ a) :
    a * τ H A B ≤ (a+2) * τ H X (1-X) +
      (a+2)*a * (τ H (1-X) A + τ H X B) := by
  let Z := H*X-X*H
  let U := H*(1-X)
  let V := X*H
  have hz : Zᴴ = -Z := by
    rw [show Z = H*X-X*H from rfl,conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,
      hh.eq,hx.eq,neg_sub]
  have hi : Z+(U+V) = H := by
    unfold Z U V
    rw [mul_sub,Matrix.mul_one]
    abel
  have h0 := off_diag ha hb hab hz
  rw [show Z = H*X-X*H from rfl,comm hh hx hx2] at h0
  have h1 : φ A B U ≤ τ H (1-X) A := by
    have hbo : (1-B).PosSemidef := by
      convert hab.add ha using 1
      abel
    apply (last_mono ha hbo U).trans_eq
    rw [symm H (1-X),project hh (isHermitian_one.sub hx)]
    rw [sub_mul,Matrix.one_mul,mul_sub,Matrix.mul_one,hx2,sub_self,sub_zero]
  have h2 : φ A B V ≤ τ H X B := by
    have hao : (1-A).PosSemidef := by
      rw [add_comm A B] at hab
      convert hab.add hb using 1
      abel
    apply (first_mono hao hb V).trans_eq
    rw [swap,show Vᴴ = H*X by rw [show V=X*H from rfl,conjTranspose_mul,hx.eq,hh.eq],
      project hh hx hx2,symm]
  have h3 := (phi_pair ha hb U V).trans
    (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by norm_num))
  have ht := phi_weight ha hb Z (U+V) a
  rw [hi,herm hh] at ht
  unfold Z at ht
  linarith only [ht,mul_le_mul_of_nonneg_left h0 (show 0 ≤ a+2 by positivity),
    mul_le_mul_of_nonneg_left h3 (show 0 ≤ a+a^2/2 by positivity)]

end C24.Frontier.Bridge
end
