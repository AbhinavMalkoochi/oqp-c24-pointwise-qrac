import Frontier.Rays

/-! Integer coordinates for the two small codes. We keep three coordinates
for the axis and its orthogonal rational filler, and n for the simplex. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24.Frontier.Cone

variable {n : ℕ}
abbrev Space (n : ℕ) := Fin n ⊕ Fin 3

def spike (i : Fin n) (j : Fin n) : ℝ := (if j=i then (n:ℝ) else 0) - 1

lemma spike_sum (j : Fin n) : ∑ i, spike i j = 0 := by
  simp [spike,sum_sub_distrib]

lemma spike_dot (i j : Fin n) :
    ∑ l, spike i l * spike j l = (if i=j then (n:ℝ)^2 else 0) - n := by
  simp only [spike,sub_mul,mul_sub,one_mul,mul_one,sum_sub_distrib,ite_mul,zero_mul,
    sum_ite_eq',mem_univ,ite_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  split <;> ring

def coord (i : Fin n) (s : ℝ) (a : Fin 3 → ℝ) : Space n → ℂ :=
  Sum.elim (fun j => ↑(s*spike i j)) (fun j => ↑(a j))

def flat (n : ℕ) : Space n → ℂ := Sum.elim (fun _ => 1) (fun _ => 0)

lemma coord_dot (i j : Fin n) (s t : ℝ) (a d : Fin 3 → ℝ) :
    star (coord i s a) ⬝ᵥ coord j t d =
      ((s*t*((if i=j then (n:ℝ)^2 else 0) - n) + a ⬝ᵥ d : ℝ) : ℂ) := by
  rw [← spike_dot, Finset.mul_sum]
  simp only [dotProduct,coord,Fintype.sum_sum_type,Pi.star_apply,Sum.elim_inl,Sum.elim_inr,
    Complex.star_def,map_mul,Complex.conj_ofReal,Complex.ofReal_add,Complex.ofReal_sum,Complex.ofReal_mul]
  congr 1
  refine sum_congr rfl fun l _ => ?_
  ring

lemma flat_dot (i : Fin n) (s : ℝ) (a : Fin 3 → ℝ) :
    star (flat n) ⬝ᵥ coord i s a = 0 := by
  have he : ∑ j, spike i j = 0 := by simp [spike,sum_sub_distrib]
  simp [dotProduct,Fintype.sum_sum_type,flat,coord,← Finset.mul_sum,
    ← Complex.ofReal_sum,he]

lemma flat_self (n : ℕ) : star (flat n) ⬝ᵥ flat n = (n:ℂ) := by
  simp [dotProduct,Fintype.sum_sum_type,flat]

structure Shape (n : ℕ) (p r : ℝ) where
  o : Fin n
  axis : Fin 3 → ℝ
  aux : Fin 3 → ℝ
  N : ℝ
  u : ℝ
  s : ℝ
  t : ℝ
  h : ℝ
  g : ℝ
  K : ℝ
  L : ℝ
  ha : axis ⬝ᵥ axis = N
  he : aux ⬝ᵥ aux = 2
  hae : aux ⬝ᵥ axis = 0
  hu : (n:ℝ)*t = r*u
  hk : 0 < K
  hl : 0 < L
  h0 : u*u*N = K
  h1 : s*s*((n:ℝ)^2-n)+t*t*N = K
  hT : h*h*((n:ℝ)^2-n)+g*g*N = L
  hzero : L⁻¹*K⁻¹*(g*u*N)^2 ≤ 1-p
  hhit : p ≤ L⁻¹*K⁻¹*(h*s*((n:ℝ)^2-n)+g*t*N)^2
  hmiss : L⁻¹*K⁻¹*(h*s*(0-(n:ℝ))+g*t*N)^2 ≤ 1-p

namespace Shape
variable {p r : ℝ} (A : Shape n p r)

def line (i : Fin n) (s t : ℝ) := coord i s (t • A.axis)
def e := coord A.o 0 A.aux
def uVec := A.line A.o 0 A.u
def v (i : Fin n) := A.line i A.s A.t
def tVec (i : Fin n) := A.line i A.h A.g

lemma line_dot (i j : Fin n) (s t h g : ℝ) :
    star (A.line i s t) ⬝ᵥ A.line j h g =
      ((s*h*((if i=j then (n:ℝ)^2 else 0) - n) + t*g*A.N : ℝ) : ℂ) := by
  rw [line,line,coord_dot,smul_dotProduct,dotProduct_smul,A.ha,smul_eq_mul,
    smul_eq_mul,← mul_assoc]

lemma e_line (i : Fin n) (s t : ℝ) : star A.e ⬝ᵥ A.line i s t = 0 := by
  rw [e,line,coord_dot,dotProduct_smul,A.hae]
  simp

lemma e_self : star A.e ⬝ᵥ A.e = ((2:ℝ) : ℂ) := by
  rw [e,coord_dot,A.he]
  simp

lemma u_self : star A.uVec ⬝ᵥ A.uVec = (A.K : ℂ) := by
  rw [uVec,line_dot,zero_mul,zero_mul,zero_add,A.h0]

lemma v_self (i : Fin n) : star (A.v i) ⬝ᵥ A.v i = (A.K : ℂ) := by
  rw [v,line_dot,ite_eq_left rfl,A.h1]

lemma t_self (i : Fin n) : star (A.tVec i) ⬝ᵥ A.tVec i = (A.L : ℂ) := by
  rw [tVec,line_dot,ite_eq_left rfl,A.hT]

lemma v_sum : ∑ i, A.v i = r • A.uVec := by
  funext j
  cases j with
  | inl j =>
    simp only [Finset.sum_apply,v,line,coord,Sum.elim_inl,← Complex.ofReal_sum,
      ← Finset.mul_sum,spike_sum,mul_zero,Complex.ofReal_zero,Pi.smul_apply,uVec,zero_mul,smul_zero]
  | inr j =>
    simp only [Finset.sum_apply,v,line,coord,Sum.elim_inr,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,Pi.smul_apply,smul_eq_mul,Complex.real_smul,uVec]
    have h := congrArg Complex.ofReal A.hu
    push_cast at h ⊢
    rw [← mul_assoc,h,mul_assoc]

end Shape
end C24.Frontier.Cone
end
