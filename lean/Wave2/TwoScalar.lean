import Wave2.Projective

/-! Scalar feasibility on a two-observable block. -/
noncomputable section
namespace C24.Two

def g : ℝ := 1 / √2
lemma gpos : 0 < g := by unfold g; positivity
lemma gsq : g^2 = 1/2 := by norm_num [g]
lemma gbounds : 7/10 < g ∧ g < 71/100 := by
  constructor <;> nlinarith [gpos,gsq]

def Feasible (x y a d r : ℝ) : Prop :=
  ∃ w u v : ℝ, 0 ≤ w ∧ w ≤ 1 ∧
    u^2*x^2 ≤ w^2 ∧ v^2*y^2 ≤ (1-w)^2 ∧
    (u-(a+d))^2*x^2 + (v-(a-d))^2*y^2 ≤ r^2 ∧
    (u-(a-d))^2*x^2 + (v-(a+d))^2*y^2 ≤ r^2

variable {x y a d r : ℝ}
lemma Feasible.swap (h : Feasible x y a d r) : Feasible y x a d r := by
  obtain ⟨w,u,v,h0,h1,hu,hv,hp,hm⟩ := h
  refine ⟨1-w,v,u,by linarith,by linarith,hv,by simpa using hu,?_,?_⟩
  · rwa [add_comm]
  · rwa [add_comm]

lemma low (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x^2+y^2=1) : Feasible x y g 0 0 := by
  have h : g * (x+y) ≤ 1 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow,gsq]
    nlinarith [sq_nonneg (x-y)]
  have hy' := mul_nonneg gpos.le hy
  refine ⟨g*x,g,g,mul_nonneg gpos.le hx,by linarith,by rw [mul_pow],?_,?_,?_⟩
  · rw [← mul_pow]
    exact pow_le_pow_left₀ hy' (by linarith) _
  · simp
  · simp

/-- Symmetric reduction to the weights on the normalized axes. -/
lemma of_weight {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1)
    (hx : x = 0 → w = 0) (hy : y = 0 → 1 - w = 0)
    (hp : (w-(a+d)*x)^2 + (1-w-(a-d)*y)^2 ≤ r^2)
    (hm : (w-(a-d)*x)^2 + (1-w-(a+d)*y)^2 ≤ r^2) :
    Feasible x y a d r := by
  have ux : w/x*x = w := by
    by_cases h : x = 0
    · simp [h,hx h]
    exact div_mul_cancel₀ _ h
  have vy : (1-w)/y*y = 1-w := by
    by_cases h : y = 0
    · rw [hy h]; simp
    exact div_mul_cancel₀ _ h
  refine ⟨w,w/x,(1-w)/y,hw,hw',?_,?_,?_,?_⟩ <;>
    simp only [← mul_pow,sub_mul,ux,vy] <;> linarith only [hp,hm]

lemma interior (hx : y ≤ x) (hs : x^2+y^2=1) (hlo : 1 ≤ x+y)
    (hhi : g*(x+y) ≤ 1) (hd : (1+g)*(x-y) ≤ 1) :
    let w := (1 + (1+g)*(x-y))/2
    (w-(1+g)*x)^2 + (1-w-g*y)^2 ≤ g^2 ∧
    (w-g*x)^2 + (1-w-(1+g)*y)^2 ≤ g^2 := by
  dsimp
  have hb : x-y ≤ 3/5 := by nlinarith [gbounds.1]
  have hu : x+y ≤ 2*g := by
    linarith only [mul_le_mul_of_nonneg_left hhi gpos.le, congrArg (fun t => t*(x+y)) gsq]
  have hv : 2*g*(x-y) - (1+2*g)*(x+y) + 2*g ≤ 0 := by
    linarith only [hlo,mul_le_mul_of_nonneg_left hb gpos.le,
      mul_le_mul_of_nonneg_left hlo gpos.le,gbounds.2]
  have hmain := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu) hv
  have haux := mul_nonneg (sub_nonneg.mpr hhi) (sub_nonneg.mpr hx)
  have he :
      4 * (((1 + (1+g)*(x-y))/2-g*x)^2 + (1-(1+(1+g)*(x-y))/2-(1+g)*y)^2 - g^2)
      = (2*g-(x+y)) * (2*g*(x-y) - (1+2*g)*(x+y) + 2*g) := by
    ring_nf
    rw [gsq]
    linarith only [hs]
  constructor
  · linarith only [he,hmain,haux]
  · linarith only [he,hmain]

lemma clipped (hy : 0 ≤ y) (hxy : y ≤ x) (hs : x^2+y^2=1)
    (hd : 1 ≤ (1+g)*(x-y)) :
    (1-(1+g)*x)^2 + (0-g*y)^2 ≤ g^2 ∧
    (1-g*x)^2 + (0-(1+g)*y)^2 ≤ g^2 := by
  have hx : 0 ≤ x := hy.trans hxy
  have hx1 : x ≤ 1 := by nlinarith
  have hdist : 29/50 ≤ x-y := by nlinarith [gbounds.2]
  have hx2 : 14/15 ≤ x := by
    by_contra! h
    have ha : y < 14/15 - 29/50 := by linarith
    nlinarith
  have hh := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx1)
    (show 0 ≤ (1+2*g)*x - 1 by nlinarith [gbounds.1])
  have he : (1-(1+g)*x)^2 + (0-g*y)^2 - g^2 = (x-1)*((1+2*g)*x-1) := by
    linear_combination g^2 * hs
  have hf : (1-g*x)^2 + (0-(1+g)*y)^2 - g^2 = 1+(1+2*g)*y^2-2*g*x := by
    linear_combination g^2 * hs
  constructor
  · linarith
  · have hl : y^2 ≤ 29/225 := by nlinarith
    have hl' : (1+2*g)*y^2 ≤ (1+2*g)*(29/225) :=
      mul_le_mul_of_nonneg_left hl (by linarith [gpos])
    nlinarith [gbounds.1]

lemma high_ordered (hy : 0 ≤ y) (hxy : y ≤ x) (hs : x^2+y^2=1) :
    Feasible x y (g+1/2) (1/2) g := by
  have hx : 0 < x := by nlinarith
  have he : g + 1/2 + 1/2 = 1+g := by ring
  have he' : g + 1/2 - 1/2 = g := by ring
  by_cases hd : (1+g)*(x-y) ≤ 1
  · have hyp : y ≠ 0 := by
      rintro rfl
      have : x = 1 := by nlinarith
      nlinarith [gpos]
    have hhi : g*(x+y) ≤ 1 := by
      apply le_of_sq_le_sq _ (by norm_num)
      rw [mul_pow,gsq]
      nlinarith [sq_nonneg (x-y)]
    have hi := interior hxy hs (by nlinarith [mul_nonneg hx.le hy]) hhi hd
    apply of_weight (w := (1+(1+g)*(x-y))/2) (by nlinarith [gpos])
      (by linarith) (fun h => (hx.ne' h).elim) (fun h => (hyp h).elim)
    · rw [he,he']; exact hi.1
    · rw [he,he']; exact hi.2
  · have hi := clipped hy hxy hs (le_of_not_ge hd)
    apply of_weight (w := 1) (by norm_num) le_rfl (fun h => (hx.ne' h).elim)
      (fun _ => sub_self _)
    · rw [he,he',sub_self]; exact hi.1
    · rw [he,he',sub_self]; exact hi.2

lemma high (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x^2+y^2=1) :
    Feasible x y (g+1/2) (1/2) g := by
  rcases le_total y x with h|h
  · exact high_ordered hy h hs
  · exact (high_ordered hx h (by linarith)).swap

end C24.Two
end
