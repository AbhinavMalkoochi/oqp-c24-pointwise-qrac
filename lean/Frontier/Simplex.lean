import Frontier.ConeVectors
import Frontier.ConeBound
import Frontier.Mixed

/-! Projective regular simplex endpoint, with the orthogonal all-ones
direction serving both as the zero input and as the decoder tilt. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24.Frontier.Simplex
open Cone

variable {n : ℕ}
def dim (n : ℕ) : ℝ := (n:ℝ)-1
def delta (n : ℕ) : ℝ := 1 / ((dim n)^2+1)
def beta (n : ℕ) : ℝ := 1 / (2*n*dim n)

lemma dim_one (hn : 2 ≤ n) : 1 ≤ dim n := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  unfold dim
  linarith

lemma dim_pos (hn : 2 ≤ n) : 0 < dim n := lt_of_lt_of_le zero_lt_one (dim_one hn)

lemma beta_pos (hn : 2 ≤ n) : 0 < beta n := by
  have h : 0 < n := by omega
  have hd := dim_pos hn
  unfold beta
  positivity

def simplexCert (hn : 2 ≤ n) : Cert n where
  a := 0
  b := beta n
  z := 0
  m := dim n * beta n
  f := beta n
  r := 0
  c := beta n
  hn := by omega
  za := le_rfl
  hz := le_rfl
  hb := beta_pos hn
  bf := le_rfl
  fm := le_mul_of_one_le_left (beta_pos hn).le (dim_one hn)
  mass := by
    have hd := dim_pos hn
    have hn' : 0 < n := by omega
    change (n:ℝ) * (0 + dim n * beta n + dim n * beta n) = 1
    unfold beta
    field_simp
    ring
  ori := by simp
  coeff := by unfold dim; ring
  sing := Or.inr ⟨rfl,rfl⟩

lemma value (hn : 2 ≤ n) : (simplexCert hn).value = 1/(2*dim n) := by
  have hn' : 0 < n := by omega
  have hd := dim_pos hn
  simp only [Cert.value,simplexCert,beta,zero_add]
  field_simp

def u (n : ℕ) : Fin n → ℂ := fun _ => ↑(√(dim n))
def v (i : Fin n) : Fin n → ℂ := fun j => ↑(spike i j)
def t (i : Fin n) := u n + dim n • v i
def K (n : ℕ) : ℝ := n*dim n
def L (n : ℕ) : ℝ := K n*(dim n^2+1)

lemma kpos (hn : 2 ≤ n) : 0 < K n := by
  have hn' : 0 < n := by omega
  have hd := dim_pos hn
  unfold K
  positivity

lemma lpos (hn : 2 ≤ n) : 0 < L n := by
  have hk := kpos hn
  unfold L
  positivity

lemma u_self (hn : 2 ≤ n) : star (u n) ⬝ᵥ u n = (K n : ℂ) := by
  simp only [u,dotProduct,Pi.star_apply,Complex.star_def,Complex.conj_ofReal,
    sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,K,Complex.ofReal_mul,Complex.ofReal_natCast]
  rw [← Complex.ofReal_mul,Real.mul_self_sqrt (dim_pos hn).le]

lemma u_v (i : Fin n) : star (u n) ⬝ᵥ v i = 0 := by
  have h : ∑ j, spike i j = 0 := by simp [spike,sum_sub_distrib]
  simp [u,v,dotProduct,← Finset.mul_sum,← Complex.ofReal_sum,h]

lemma v_u (i : Fin n) : star (v i) ⬝ᵥ u n = 0 := by
  rw [Matrix.star_dotProduct,u_v,star_zero]

lemma v_v (i j : Fin n) :
    star (v i) ⬝ᵥ v j = ((if i=j then K n else -(n:ℝ)) : ℂ) := by
  simp only [v,dotProduct,Pi.star_apply,Complex.star_def,Complex.conj_ofReal,
    ← Complex.ofReal_mul,← Complex.ofReal_sum]
  rw [spike_dot]
  split <;> simp [K,dim]
  ring

lemma v_self (i : Fin n) : star (v i) ⬝ᵥ v i = (K n : ℂ) := by rw [v_v,ite_eq_left rfl]

lemma v_sum (hn : 2 ≤ n) : ∑ i, v (n := n) i = (simplexCert hn).r • u n := by
  funext j
  simp only [v,Finset.sum_apply,← Complex.ofReal_sum,spike_sum,Complex.ofReal_zero,
    simplexCert,zero_smul,Pi.zero_apply]

lemma t_u (hn : 2 ≤ n) (i : Fin n) : star (t i) ⬝ᵥ u n = (K n : ℂ) := by
  rw [t,star_add,add_dotProduct,u_self hn,star_smul,smul_dotProduct,v_u,smul_zero,add_zero]

lemma t_v (i j : Fin n) :
    star (t i) ⬝ᵥ v j = ((dim n * (if i=j then K n else -(n:ℝ)) : ℝ) : ℂ) := by
  rw [t,star_add,add_dotProduct,u_v,star_smul,smul_dotProduct,v_v,zero_add,star_trivial,
    Complex.real_smul]
  split <;> simp

lemma t_self (hn : 2 ≤ n) (i : Fin n) : star (t i) ⬝ᵥ t i = (L n : ℂ) := by
  conv_lhs => rhs; unfold t
  rw [dotProduct_add,t_u hn,dotProduct_smul,t_v,ite_eq_left rfl,Complex.real_smul]
  unfold L
  push_cast
  ring

def code : Option (Fin n) → Op (Fin n)
  | none => ray (u n) (K n)
  | some i => ray (v i) (K n)

lemma hard (hn : 2 ≤ n) : Hard key (code (n := n)) (1-delta n) (1-2*(simplexCert hn).value) := by
  have hk := kpos hn
  have hl := lpos hn
  have hu := ray_state hk (u_self hn)
  have hv := fun i => ray_state hk (v_self i)
  have hd (x : Option (Fin n)) : state (code x) := by
    cases x with
    | none => exact hu
    | some i => exact hv i
  refine ⟨⟨hd,fun i => ?_⟩,fun M hm => ?_⟩
  · refine ⟨_,yes_projective (ray_herm _ _) (ray_proj hl (t_self hn i)),fun x => ?_⟩
    apply yes_correct (hd x).2
    cases x with
    | none =>
      change (ray (t i) (L n) * ray (u n) (K n)).trace.re ≤ 1-(1-delta n)
      rw [ray_prob (t_u hn i),sub_sub_cancel]
      unfold L delta
      field_simp
      exact le_rfl
    | some j =>
      simp only [key,hot,code,ray_prob (t_v i j),decide_eq_true_eq]
      split
      · unfold L delta
        field_simp
        nlinarith
      · rw [sub_sub_cancel]
        have h : dim n * -(n:ℝ) = -K n := by unfold K; ring
        rw [h,neg_sq]
        unfold L delta
        field_simp
        exact le_rfl
  · rcases (simplexCert hn).obstruction hm (v_sum hn) hk hu.2 (fun i => (hv i).2) with
      ⟨j,hj⟩ | ⟨i,j,hj⟩
    · exact ⟨none,j,hj⟩
    · exact ⟨some i,j,hj⟩

theorem endpoint (hn : 2 ≤ n) :
    ∃ ρ : W n → Op (W n), IsProjectivePureQRAC n n (1-delta n) ρ ∧
      ∀ Q, IsPOVM Q → ∃ x i, 1/(2*dim n) ≤ bitError Q ρ x i := by
  have hc : Fintype.card (Fin n) + (2^n - Fintype.card (Option (Fin n))) ≤ 2^n := by
    simp only [Fintype.card_fin,Fintype.card_option]
    have h := Nat.lt_two_pow_self (n := n)
    omega
  have hh : 1-delta n ≤ 1 := sub_le_self _ (by unfold delta; positivity)
  simpa only [show (1-(1-2*(simplexCert hn).value))/2 = 1/(2*dim n) by rw [value]; ring]
    using complete (m := n) (hard hn) key_inj hh hc

end C24.Frontier.Simplex
end
