import Frontier.TwoBlock

/-! The two exact two-qubit bounds. The second optimum is taken on a closed
interval, including both endpoint values of the mixing parameter. -/
open Matrix Finset Real
open scoped ComplexOrder
noncomputable section
namespace C24

def f_1 (b : ℝ) := (1 - √(1-b^2)) / (2-b-√(1-b^2))
def secondCurve (b φ : ℝ) := b /
  (cos φ + sin φ * (sin (arccos b - φ) / (1+sin (arccos b - φ))))
def f_2 (b : ℝ) := sInf (secondCurve b '' Set.Icc 0 (arccos b))

def TwoWitness (p t : ℝ) := ∃ ρ, IsQRAC 2 2 p ρ ∧ IsProjectiveQRAC 2 2 p ρ ∧
  ∀ Q, IsPOVM Q → ∃ x i, bias Q ρ x i ≤ t

namespace Frontier.Two
variable {p b φ : ℝ}

lemma fit {q t : ℝ} {J K : States} (hp : b = 2*p-1)
    (h : Sep True id (code q J K) (fun _ _ => b))
    (hc : ∀ M, IsPOVM M → ∃ x i, score x i M (code q J K x) ≤ t) :
    TwoWitness p t := by
  rw [hp] at h
  obtain ⟨ρ,hρ,hj,hm⟩ := h.fit (m := 2) (by simp [Space,Qubit]) hc
  exact ⟨ρ,hρ,hj trivial,hm⟩

lemma first (hp : b = 2*p-1) (hb : 1/√2 < b) (hb' : b ≤ 1) :
    TwoWitness p (f_1 b) := by
  have hb0 : 0 < b := (by positivity : (0:ℝ) < 1/√2).trans hb
  let c := √(1-b^2)
  have hc : b^2 + c^2 = 1 := by
    rw [show c = _ from rfl,Real.sq_sqrt (by nlinarith)]
    ring
  have hl : c < b := by
    have h2 := pow_lt_pow_left₀ hb (by positivity) (show 2 ≠ 0 by decide)
    rw [div_pow,one_pow,Real.sq_sqrt (by norm_num)] at h2
    nlinarith
  let q := (1-b)/(1-c)
  have hq : 0 ≤ q := div_nonneg (by linarith) (by linarith)
  have hq' : q ≤ 1 := (div_le_one (by linarith : 0 < 1-c)).mpr (by linarith)
  have hi : q*(1-c)=1-b := div_mul_cancel₀ _ (by linarith)
  have ht : f_1 b * (1+q) = 1 := by
    change (1-c)/(2-b-c)*(1+q)=1
    rw [div_mul_eq_mul_div,div_eq_iff (by linarith : 2-b-c ≠ 0)]
    linarith only [hi]
  apply fit hp _ (fun _ hm => first_bound hq hq' hm ht)
  refine separate hq hq' (proj_density 2) (proj_density 2)
    (show (0:ℝ)^2 + 1^2=1 by norm_num) hc (fun s _ => ?_)
  rw [spin_z,spin_z]
  cases s <;> simp only [sgn_true,sgn_false] <;> linarith only [hi]

lemma angle_data (hb : 0 < b) (hφ : φ ∈ Set.Icc 0 (arccos b)) :
    0 ≤ sin φ ∧ 0 < cos φ ∧ 0 ≤ sin (arccos b-φ) ∧ 0 < cos (arccos b-φ) := by
  have ha := arccos_lt_pi_div_two.mpr hb
  obtain ⟨hl,hu⟩ := hφ
  exact ⟨sin_nonneg_of_nonneg_of_le_pi hl (by linarith [pi_pos]),
    cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],by linarith⟩,
    sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos]),
    cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],by linarith⟩⟩

lemma attained (hb : 0 < b) : ∃ φ ∈ Set.Icc 0 (arccos b), f_2 b = secondCurve b φ ∧
    ∀ ψ ∈ Set.Icc 0 (arccos b), f_2 b ≤ secondCurve b ψ := by
  have hf : ContinuousOn (secondCurve b) (Set.Icc 0 (arccos b)) := by
    intro φ hφ
    obtain ⟨hy,hx,hs,_⟩ := angle_data hb hφ
    apply ContinuousAt.continuousWithinAt
    unfold secondCurve
    fun_prop (disch := positivity)
  obtain ⟨φ,hφ,hmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (arccos_nonneg b)) hf
  have hm : IsLeast (secondCurve b '' Set.Icc 0 (arccos b)) (secondCurve b φ) := by
    refine ⟨Set.mem_image_of_mem _ hφ,?_⟩
    rintro _ ⟨ψ,hψ,rfl⟩
    exact hmin hψ
  exact ⟨φ,hφ,hm.csInf_eq,fun ψ hψ => hm.csInf_eq.trans_le (hmin hψ)⟩

lemma tilted (hp : b = 2*p-1) (hb : 0 < b) (hb' : b ≤ 1) (hφ : φ ∈ Set.Icc 0 (arccos b)) :
    TwoWitness p (secondCurve b φ) := by
  let θ := arccos b-φ
  let c := cos θ
  let s := sin θ
  let x := cos φ
  let y := sin φ
  have ha : 0 ≤ y ∧ 0 < x ∧ 0 ≤ s ∧ 0 < c := angle_data hb hφ
  obtain ⟨hy,hx,hs,hc⟩ := ha
  have he : c*x-s*y=b := by
    rw [show c*x-s*y = cos (θ+φ) from (cos_add θ φ).symm,
      show θ+φ = arccos b from sub_add_cancel _ _,cos_arccos (by linarith) hb']
  let q := (s*y)/(c*x)
  let k := c/(1+s)
  have hq : 0 ≤ q := by unfold q; positivity
  have hq' : q ≤ 1 := (div_le_one (show 0 < c*x by positivity)).mpr (by linarith)
  have hk : 0 ≤ k := by unfold k; positivity
  have hk' : k ≤ 1 :=
    (div_le_one (show 0 < 1+s by positivity)).mpr ((cos_le_one θ).trans (by linarith))
  have hq2 : q*(c*x)=s*y := div_mul_cancel₀ _ (by positivity)
  have hk2 : k*(1+s)=c := div_mul_cancel₀ _ (by positivity)
  have h1 : (1-q)*c*x=b := by linarith only [he,hq2]
  have h2 : (1-q)*s*y=q*b := by linear_combination q * he - hq2
  have ht : secondCurve b φ * (1+q*k)=(1-q)*c := by
    change b/(x+y*(s/(1+s))) * (1+q*k) = (1-q)*c
    rw [div_mul_eq_mul_div,div_eq_iff (by positivity : x+y*(s/(1+s)) ≠ 0)]
    have hh : (1-q)*c*(y*(s/(1+s))) = q*b*k := by
      rw [← hk2]
      field_simp
      linear_combination k * h2
    linarith only [h1,hh]
  apply fit hp _ (fun _ hm => second_bound hq hq' hm hc.le hs hk hk' hk2 ht)
  have htilt (a) : density (tilt s c a) := by
    apply plane_den
    rw [mul_pow,sgn_sq,one_mul]
    exact (sin_sq_add_cos_sq θ).le
  have hd : b^2 + (√(1-b^2))^2=1 := by rw [Real.sq_sqrt (by nlinarith)]; ring
  refine separate hq hq' htilt (fun _ => proj_density 0 true) (sin_sq_add_cos_sq φ) hd ?_
  intro a i
  rw [tilt,spin_plane,spin_x]
  change sgn a * ((1-q) * (swing y i*s + x*(sgn a*c)) +
    q*(swing b i*sgn true)) = b
  cases a <;> fin_cases i <;> simp [swing] <;> linarith only [h1,h2]

end Frontier.Two

theorem n2_two_qubit_mixed_bounds (p : ℝ) (hb : 1/√2 < 2*p-1) (hp : p < 1) :
    TwoWitness p (f_1 (2*p-1)) ∧ TwoWitness p (f_2 (2*p-1)) := by
  have h : 0 < 2*p-1 := (by positivity : (0:ℝ) < 1/√2).trans hb
  obtain ⟨φ,hφ,he,_⟩ := Frontier.Two.attained h
  rw [he]
  exact ⟨Frontier.Two.first rfl hb (by linarith),
    Frontier.Two.tilted rfl h (by linarith) hφ⟩

end C24
end

