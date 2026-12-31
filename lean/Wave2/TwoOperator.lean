import Wave2.TwoScalar
import Wave2.Spectral

/-! The two-bit measurement is assembled over spectral projections of (A+B)²/4. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24.Two
variable {D : Type} [Fintype D] [DecidableEq D]
variable {X Y E U V A B : Op D} {x y a d r : ℝ}

lemma radius {H : Op D} {c : ℝ} (he : E.IsHermitian) (hee : E * E = E)
    (hh : H.IsHermitian) (hhe : H * E = H) (h2 : H * H = c • E)
    (hc : 0 ≤ c) (hr : 0 ≤ r) (hcr : c ≤ r^2) :
    (r • E + H).PosSemidef := by
  rcases hr.eq_or_lt with h|h
  · subst r
    have hz : c = 0 := by linarith
    have hm : H = 0 := conjTranspose_mul_self_eq_zero.mp (by rw [hh.eq,h2,hz,zero_smul])
    simpa only [hm,zero_smul,add_zero] using (PosSemidef.zero : (0 : Op D).PosSemidef)
  have heh : E * H = H := by
    simpa only [conjTranspose_mul,hh.eq,he.eq] using congrArg conjTranspose hhe
  have hi : r • E + H =
      (2*r)⁻¹ • ((r • E + H) * (r • E + H) + (r^2-c) • E) := by
    apply (eq_inv_smul_iff₀ (by positivity : (2*r) ≠ 0)).mpr
    simp only [add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,hee,heh,hhe,h2]
    module
  rw [hi]
  exact ((hermSquare ((hermScale he r).add hh)).add
    ((psd_of_projection he hee).smul (sub_nonneg.mpr hcr))).smul (by positivity)

structure Axes (E X Y : Op D) (x y : ℝ) : Prop where
  he : E.IsHermitian
  hee : E * E = E
  hx : X.IsHermitian
  hy : Y.IsHermitian
  hxe : X * E = X
  hye : Y * E = Y
  hxx : X * X = x^2 • E
  hyy : Y * Y = y^2 • E
  hxy : X * Y + Y * X = 0

lemma Axes.positive (h : Axes E X Y x y) {u v : ℝ}
    (hr : 0 ≤ r) (hb : u^2*x^2 + v^2*y^2 ≤ r^2) :
    (r • E + (u • X + v • Y)).PosSemidef := by
  apply radius h.he h.hee ((hermScale h.hx u).add (hermScale h.hy v)) _ _ (by positivity) hr hb
  · simp only [add_mul,Matrix.smul_mul,h.hxe,h.hye]
  · simp only [add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,h.hxx,h.hyy]
    rw [show Y * X = -(X * Y) from eq_neg_of_add_eq_zero_left (by rw [add_comm,h.hxy])]
    module

lemma axes_restrict (hu : U.IsHermitian) (hv : V.IsHermitian) (huv : U*V + V*U = 0)
    (he : E.IsHermitian) (hee : E*E = E)
    (hue : U*E = E*U) (hve : V*E = E*V)
    (hxx : U*U*E = x^2 • E) (hyy : V*V*E = y^2 • E) :
    Axes E (U*E) (V*E) x y := by
  refine ⟨he,hee,hermComm hu he hue,hermComm hv he hve,?_,?_,?_,?_,?_⟩
  · rw [Matrix.mul_assoc,hee]
  · rw [Matrix.mul_assoc,hee]
  · rw [← Matrix.mul_assoc,Matrix.mul_assoc U E U,← hue,← Matrix.mul_assoc,
      Matrix.mul_assoc _ E E,hee,hxx]
  · rw [← Matrix.mul_assoc,Matrix.mul_assoc V E V,← hve,← Matrix.mul_assoc,
      Matrix.mul_assoc _ E E,hee,hyy]
  · simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc E V,← Matrix.mul_assoc E U,← hve,← hue,
      Matrix.mul_assoc V E E,Matrix.mul_assoc U E E,hee,← Matrix.mul_assoc,
      ← Matrix.mul_assoc,← add_mul,huv,Matrix.zero_mul]

abbrev Outcomes := Bool × Bool
def first : Outcomes → ℝ := fun z => sgn z.1
def second : Outcomes → ℝ := fun z => sgn z.2

/-- The sign inequality for a possibly subnormalized measurement. -/
def Guarantee (M : Test Outcomes D) (E A B : Op D) (a d r : ℝ) : Prop :=
  ∀ s t : Bool,
    (r • E + sgn s • pay M first - (a * sgn s) • A - (d * sgn t) • B).PosSemidef ∧
    (r • E + sgn t • pay M second - (a * sgn t) • B - (d * sgn s) • A).PosSemidef

def localTest (E X Y : Op D) (w u v : ℝ) : Test Outcomes D :=
  fun z => (1/2 : ℝ) • (if z.1 = z.2 then w • E + (sgn z.1*u) • X
    else (1-w) • E + (sgn z.1*v) • Y)

omit [Fintype D] [DecidableEq D] in
lemma local_sum (E X Y : Op D) (w u v : ℝ) :
    ∑ z, localTest E X Y w u v z = E := by
  simp [Fintype.sum_prod_type,localTest]
  module

omit [Fintype D] [DecidableEq D] in
lemma local_pay (E X Y : Op D) (w u v : ℝ) :
    pay (localTest E X Y w u v) first = u • X + v • Y ∧
    pay (localTest E X Y w u v) second = u • X - v • Y := by
  constructor <;> simp [pay,Fintype.sum_prod_type,localTest,first,second] <;> module

lemma Axes.measure (h : Axes E X Y x y) (hf : Feasible x y a d r) (hr : 0 ≤ r) :
    ∃ M : Test Outcomes D, (∀ z, (M z).PosSemidef) ∧ ∑ z, M z = E ∧
      Guarantee M E (X+Y) (X-Y) a d r := by
  obtain ⟨w,u,v,hw,hw',hu,hv,hp,hm⟩ := hf
  refine ⟨localTest E X Y w u v,?_,local_sum _ _ _ _ _ _,?_⟩
  · intro z
    unfold localTest
    apply PosSemidef.smul _ (by norm_num)
    split
    · simpa only [zero_smul,add_zero] using h.positive (u := sgn z.1*u) (v := 0)
        hw (by simp [mul_pow,hu])
    · simpa only [zero_smul,zero_add] using h.positive (u := 0) (v := sgn z.1*v)
        (sub_nonneg.mpr hw') (by simp [mul_pow,hv])
  · obtain ⟨pf,ps⟩ := local_pay E X Y w u v
    intro s t
    rw [pf,ps]
    constructor
    · by_cases ht : s = t
      · subst t
        convert h.positive (u := sgn s * (u-(a+d))) (v := sgn s * (v-(a-d))) hr
          (by simpa only [mul_pow,sgn_sq,one_mul] using hp) using 1
        module
      · have he : sgn t = -sgn s := by cases s <;> cases t <;> simp_all
        rw [he]
        convert h.positive (u := sgn s * (u-(a-d))) (v := sgn s * (v-(a+d))) hr
          (by simpa only [mul_pow,sgn_sq,one_mul] using hm) using 1
        module
    · by_cases ht : s = t
      · subst s
        convert h.positive (u := sgn t * (u-(a+d))) (v := -(sgn t * (v-(a-d)))) hr
          (by simpa only [neg_sq,mul_pow,sgn_sq,one_mul] using hp) using 1
        module
      · have he : sgn s = -sgn t := by cases s <;> cases t <;> simp_all
        rw [he]
        convert h.positive (u := sgn t * (u-(a-d))) (v := -(sgn t * (v-(a+d)))) hr
          (by simpa only [neg_sq,mul_pow,sgn_sq,one_mul] using hm) using 1
        module

end C24.Two
end
