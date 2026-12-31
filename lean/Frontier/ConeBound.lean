import Frontier.ConeDual

/-! Turn the per-outcome slack into a bound against every coherent word POVM. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24.Frontier.Cone.Cert
variable {n : ℕ} {D : Type} [Fintype D] [DecidableEq D] {k : ℝ}
  {M : Test (W n) D} (T : Cert n)

def error (M : Test (W n) D) (R : Op D) (x : W n) (j : Fin n) :=
  ∑ y, if y j ≠ x j then (M y * R).trace.re else 0

lemma error_score (hm : IsPOVM M) {R : Op D} (hr : R.trace = 1) (x : W n) (j : Fin n) :
    score x j M R = 1 - 2 * error M R x j :=
  score_bias (R := fun _ => R) (x := x) hm hr j

omit [DecidableEq D] in
lemma fp_sum (M : Test (W n) D) (R : Op D) :
    ∑ y, T.fp y (M y * R).trace.re = ∑ j, T.z * error M R (zeroWord n) j := by
  unfold fp error zeroWord
  rw [sum_comm]
  simp only [Finset.mul_sum]

omit [DecidableEq D] in
lemma loss_sum (M : Test (W n) D) (R : Op D) (i : Fin n) :
    ∑ y, T.loss i y (M y * R).trace.re =
      ∑ j, T.weight i j * error M R (hot i) j := by
  unfold loss error
  rw [sum_comm]
  simp only [Finset.mul_sum]

omit [DecidableEq D] in
lemma prob (M : Op D) (u : D → ℂ) : (M * ray u k).trace.re = k⁻¹*qf M u := by
  rw [ray,Matrix.mul_smul,trace_smul,Complex.smul_re,smul_eq_mul,qf]

lemma dual_ray {A : Op D} (ha : A.PosSemidef) {u : D → ℂ} {v : Fin n → D → ℂ}
    (hv : ∑ i, v i = T.r • u) (hk : 0 < k) (y : W n) :
    T.a * (A * ray u k).trace.re + T.b * ∑ i, (A * ray (v i) k).trace.re ≤
      T.fp y (A * ray u k).trace.re + ∑ i, T.loss i y (A * ray (v i) k).trace.re := by
  have hf (v : ℝ) : T.fp y (k⁻¹*v) = k⁻¹*T.fp y v := by
    rw [fp,fp,Finset.mul_sum]
    refine sum_congr rfl fun j _ => ?_
    split <;> ring
  have hl (i : Fin n) (v : ℝ) : T.loss i y (k⁻¹*v) = k⁻¹*T.loss i y v := by
    rw [loss,loss,Finset.mul_sum]
    refine sum_congr rfl fun j _ => ?_
    split <;> ring
  simp only [prob,hf,hl,← Finset.mul_sum]
  linarith only [mul_le_mul_of_nonneg_left (T.dual ha hv y) (inv_nonneg.mpr hk.le)]

attribute [local irreducible] Finset.sum error in
lemma obstruction (hm : IsPOVM M) {u : D → ℂ} {v : Fin n → D → ℂ}
    (hv : ∑ i, v i = T.r • u) (hk : 0 < k)
    (hu : (ray u k).trace = 1) (ht : ∀ i, (ray (v i) k).trace = 1) :
    (∃ j, score (zeroWord n) j M (ray u k) ≤ 1-2*T.value) ∨
    (∃ i j, score (hot i) j M (ray (v i) k) ≤ 1-2*T.value) := by
  by_contra! bad
  have : NeZero n := ⟨T.hn.ne'⟩
  have h0 : ∑ y, T.fp y (M y * ray u k).trace.re ≤ n*(T.z*T.value) := by
    rw [fp_sum]
    calc
      _ ≤ ∑ _j : Fin n, T.z*T.value := by
        refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ T.hz
        have h := bad.1 j
        rw [error_score hm hu] at h
        linarith only [h]
      _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have h1 (i : Fin n) : ∑ y, T.loss i y (M y * ray (v i) k).trace.re <
      (T.m+(n-1)*T.f)*T.value := by
    rw [loss_sum]
    calc
      _ < ∑ j, T.weight i j*T.value := by
        refine sum_lt_sum_of_nonempty univ_nonempty fun j _ =>
          mul_lt_mul_of_pos_left ?_ (T.hb.trans_le (T.weights i j))
        have h := bad.2 i j
        rw [error_score hm (ht i)] at h
        linarith only [h]
      _ = _ := by rw [← Finset.sum_mul,T.weight_sum]
  have hl := sum_lt_sum_of_nonempty univ_nonempty fun i _ => h1 i
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hl
  have hd := sum_le_sum (s := univ) fun y _ => T.dual_ray (hm.posSemidef y) hv hk y
  rw [sum_add_distrib,sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    sum_trace_mul hm.sum_eq_one hu,sum_comm,
    sum_comm (f := fun y i => T.loss i y (M y * ray (v i) k).trace.re)] at hd
  simp_rw [fun i => sum_trace_mul hm.sum_eq_one (ht i)] at hd
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,mul_one] at hd
  have he : (n:ℝ)*(T.z*T.value) + n*((T.m+(n-1)*T.f)*T.value) = T.a+T.b*n := by
    rw [← mul_add,← add_mul,← mul_assoc,← add_assoc,T.mass,one_mul,value,mul_comm T.b]
  linarith only [h0,hl,hd,he]

end C24.Frontier.Cone.Cert
end
