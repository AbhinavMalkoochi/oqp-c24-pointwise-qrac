import Frontier.Five

/-! Pure two-qubit states cut out by two commuting products of five Clifford
reflections. All expectations follow from the vanishing of odd three-fold
traces and the four-fold trace expansion. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24.FrontierB.Frame

variable {D : Type} [Fintype D] [DecidableEq D] {G : Fin 5 → Op D}

def lin (G : Fin 5 → Op D) (u : Fin 5 → ℝ) : Op D := ∑ i, u i • G i
def dot (u v : Fin 5 → ℝ) : ℝ := ∑ i, u i * v i

omit [Fintype D] [DecidableEq D] in
lemma lin_single (G : Fin 5 → Op D) (i : Fin 5) : lin G (Pi.single i 1) = G i := by
  simp [lin,Pi.single_apply,ite_smul]

omit [Fintype D] [DecidableEq D] in
lemma lin_add (G : Fin 5 → Op D) (u v : Fin 5 → ℝ) : lin G (u+v) = lin G u + lin G v := by
  simp [lin,add_smul,sum_add_distrib]

omit [Fintype D] [DecidableEq D] in
lemma lin_smul (G : Fin 5 → Op D) (r : ℝ) (v : Fin 5 → ℝ) : lin G (r • v) = r • lin G v := by
  simp [lin,mul_smul,Finset.smul_sum]

variable (h : IsClifford G)
include h

lemma flip (u v : Fin 5 → ℝ) :
    lin G u * lin G v = (2*dot u v) • (1:Op D) - lin G v * lin G u :=
  eq_sub_of_add_eq (h.mul_add_mul u v)

lemma sq (u : Fin 5 → ℝ) : lin G u * lin G u = (dot u u) • (1:Op D) := by
  simpa only [lin,dot,pow_two] using h.sq u

lemma herm (u : Fin 5 → ℝ) : (lin G u).IsHermitian := h.sum_isHermitian u

lemma tr1 (u : Fin 5 → ℝ) : (lin G u).trace = 0 := h.trace_sum u

lemma tr2 (u v : Fin 5 → ℝ) :
    (lin G u * lin G v).trace = ((dot u v * Fintype.card D : ℝ) : ℂ) := by
  have e := congrArg trace (flip h u v)
  rw [trace_sub,trace_mul_comm (lin G v),trace_smul,trace_one,Complex.real_smul] at e
  push_cast at e ⊢
  linear_combination e/2

/-- With five generators some generator avoids any three given indices. -/
lemma tr3 (i j k : Fin 5) : (G i * G j * G k).trace = 0 := by
  obtain ⟨l,hi,hj,hk⟩ : ∃ l : Fin 5, l ≠ i ∧ l ≠ j ∧ l ≠ k := by revert i j k; decide
  have ha (m : Fin 5) (hm : l ≠ m) : G l * G m = -(G m * G l) := by
    have he := h.anticomm l m
    rw [ite_eq_right hm] at he
    exact eq_neg_of_add_eq_zero_left he
  have hs : G l * G l = 1 := h.square l
  have e : G l * (G i * G j * G k) * G l = -(G i * G j * G k) := by
    calc
      _ = (G l * G i) * G j * G k * G l := by simp only [Matrix.mul_assoc]
      _ = -(G i * (G l * G j) * G k * G l) := by
        rw [ha i hi]; simp only [neg_mul,Matrix.mul_assoc]
      _ = G i * G j * (G l * G k) * G l := by
        rw [ha j hj]; simp only [neg_mul,mul_neg,neg_neg,Matrix.mul_assoc]
      _ = -(G i * G j * G k * (G l * G l)) := by
        rw [ha k hk]; simp only [neg_mul,mul_neg,Matrix.mul_assoc]
      _ = _ := by rw [hs,Matrix.mul_one]
  have ht := congrArg trace e
  rw [trace_mul_comm,← Matrix.mul_assoc,hs,Matrix.one_mul,trace_neg] at ht
  exact self_eq_neg.mp ht

lemma trace3 (u v w : Fin 5 → ℝ) : (lin G u * lin G v * lin G w).trace = 0 := by
  simp only [lin,Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,trace_sum,
    trace_smul,tr3 h,smul_zero,sum_const_zero]

lemma trace4 (a b c d : Fin 5 → ℝ) : (lin G a * lin G b * lin G c * lin G d).trace =
    (((dot a b * dot c d - dot a c * dot b d + dot a d * dot b c) * Fintype.card D : ℝ) : ℂ) := by
  have e : lin G a * lin G b * lin G c * lin G d =
      (2*dot a b) • (lin G c * lin G d) - (2*dot a c) • (lin G b * lin G d) +
        (2*dot a d) • (lin G b * lin G c) - lin G b * lin G c * lin G d * lin G a := by
    have h1 := flip h a b
    have h2 := flip h a c
    have h3 := flip h a d
    calc
      _ = ((2*dot a b) • (1:Op D) - lin G b * lin G a) * lin G c * lin G d := by rw [← h1]
      _ = (2*dot a b) • (lin G c * lin G d) - lin G b * (lin G a * lin G c) * lin G d := by
        simp only [sub_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_assoc]
      _ = (2*dot a b) • (lin G c * lin G d) - (2*dot a c) • (lin G b * lin G d) +
          lin G b * lin G c * (lin G a * lin G d) := by
        rw [h2]
        simp only [sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_one,
          Matrix.mul_assoc]
        abel
      _ = _ := by
        rw [h3]
        simp only [mul_sub,Matrix.mul_smul,Matrix.mul_one,Matrix.mul_assoc]
        abel
  have ht := congrArg trace e
  have hc : (lin G b * lin G c * lin G d * lin G a).trace =
      (lin G a * lin G b * lin G c * lin G d).trace := by
    rw [trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [trace_sub,trace_add,trace_sub,trace_smul,trace_smul,trace_smul,tr2 h,tr2 h,tr2 h,hc] at ht
  simp only [Complex.real_smul] at ht
  push_cast at ht ⊢
  linear_combination ht/2

omit h in
lemma dot_comm (u v : Fin 5 → ℝ) : dot u v = dot v u := by
  simp only [dot,mul_comm]

lemma anti {u v : Fin 5 → ℝ} (huv : dot u v = 0) : lin G u * lin G v = -(lin G v * lin G u) := by
  rw [flip h,huv,mul_zero,zero_smul,zero_sub]

/-- The product `i G(v) G(w)`. -/
def pairOp (G : Fin 5 → Op D) (v w : Fin 5 → ℝ) : Op D := Complex.I • (lin G v * lin G w)

lemma pair_herm {v w : Fin 5 → ℝ} (hvw : dot v w = 0) : (pairOp G v w).IsHermitian := by
  rw [IsHermitian,pairOp,conjTranspose_smul,conjTranspose_mul,(herm h v).eq,(herm h w).eq,
    anti h (dot_comm w v ▸ hvw),Complex.star_def,Complex.conj_I,smul_neg,neg_smul,neg_neg]

lemma pair_sq {v w : Fin 5 → ℝ} (hv : dot v v = 1) (hw : dot w w = 1) (hvw : dot v w = 0) :
    pairOp G v w * pairOp G v w = 1 := by
  have e : lin G v * lin G w * (lin G v * lin G w) = -1 := by
    calc
      _ = lin G v * (lin G w * lin G v) * lin G w := by simp only [Matrix.mul_assoc]
      _ = -(lin G v * lin G v * (lin G w * lin G w)) := by
        rw [anti h (dot_comm w v ▸ hvw)]
        simp only [mul_neg,neg_mul,Matrix.mul_assoc]
      _ = -1 := by rw [sq h,sq h,hv,hw,one_smul,Matrix.one_mul]
  rw [pairOp,smul_mul_smul_comm,e,Complex.I_mul_I,neg_smul,one_smul,neg_neg]

structure Ortho (u v w : Fin 5 → ℝ) : Prop where
  uu : dot u u = 1
  vv : dot v v = 1
  ww : dot w w = 1
  uv : dot u v = 0
  uw : dot u w = 0
  vw : dot v w = 0

def cut (G : Fin 5 → Op D) (u v w : Fin 5 → ℝ) : Op D :=
  (1/4:ℝ) • ((1+lin G u) * (1+pairOp G v w))

variable {u v w : Fin 5 → ℝ} (o : Ortho u v w)
include o

lemma commute : lin G u * pairOp G v w = pairOp G v w * lin G u := by
  rw [pairOp,Matrix.mul_smul,Matrix.smul_mul]
  congr 1
  rw [← Matrix.mul_assoc,anti h o.uv,neg_mul,Matrix.mul_assoc,anti h o.uw,mul_neg,neg_neg,
    Matrix.mul_assoc]

lemma cut_state (hd : Fintype.card D = 4) : state (cut G u v w) := by
  have hc := commute h o
  have h1 : lin G u * lin G u = 1 := by rw [sq h,o.uu,one_smul]
  have h2 := pair_sq h o.vv o.ww o.vw
  have hp : (1+lin G u) * (1+pairOp G v w) = (1+pairOp G v w) * (1+lin G u) := by
    simp only [add_mul,mul_add,Matrix.one_mul,Matrix.mul_one,hc]
    abel
  apply projective_state
  · apply hermScale
    rw [IsHermitian,conjTranspose_mul,(isHermitian_one.add (herm h u)).eq,
      (isHermitian_one.add (pair_herm h o.vw)).eq,hp]
  · have e1 : (1+lin G u) * (1+lin G u) = (2:ℝ) • (1+lin G u) := by
      rw [add_mul,Matrix.one_mul,mul_add,Matrix.mul_one,h1]; module
    have e2 : (1+pairOp G v w) * (1+pairOp G v w) = (2:ℝ) • (1+pairOp G v w) := by
      rw [add_mul,Matrix.one_mul,mul_add,Matrix.mul_one,h2]; module
    rw [cut,smul_mul_smul_comm]
    have e : (1+lin G u) * (1+pairOp G v w) * ((1+lin G u) * (1+pairOp G v w)) =
        (4:ℝ) • ((1+lin G u) * (1+pairOp G v w)) := by
      calc
        _ = (1+lin G u) * ((1+pairOp G v w) * (1+lin G u)) * (1+pairOp G v w) := by
          simp only [Matrix.mul_assoc]
        _ = (1+lin G u) * (1+lin G u) * ((1+pairOp G v w) * (1+pairOp G v w)) := by
          rw [← hp]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [e1,e2,smul_mul_smul_comm]; norm_num
    rw [e]
    module
  · rw [cut,trace_smul,add_mul,Matrix.one_mul,mul_add,Matrix.mul_one,trace_add,trace_add,trace_add,
      trace_one,tr1 h,pairOp,Matrix.mul_smul,trace_smul,trace_smul,tr2 h,← Matrix.mul_assoc,
      trace3 h,o.vw,hd]
    norm_num [Complex.real_smul]

lemma exp_lin (hd : Fintype.card D = 4) (g : Fin 5 → ℝ) :
    (lin G g * cut G u v w).trace.re = dot u g := by
  have e : lin G g * cut G u v w = (1/4:ℝ) • (lin G g + lin G g * lin G u +
      Complex.I • (lin G g * lin G v * lin G w) +
      Complex.I • (lin G g * lin G u * lin G v * lin G w)) := by
    simp only [cut,pairOp,Matrix.mul_smul,mul_add,add_mul,Matrix.one_mul,Matrix.mul_one,
      Matrix.mul_assoc,smul_add]
    abel
  rw [e,trace_smul,trace_add,trace_add,trace_add,trace_smul,trace_smul,tr1 h,tr2 h,trace3 h,
    trace4 h,o.vw,o.uw,o.uv,hd,dot_comm g u]
  simp
  ring

/-- The second kind of expectation, when `w` lies in the span of `e` and `u`. -/
lemma exp_pair (hd : Fintype.card D = 4) {g e : Fin 5 → ℝ} (hge : dot g e = 0) (he : dot e e = 1)
    {α β : ℝ} (hw : w = α • e + β • u) :
    (pairOp G g e * cut G u v w).trace.re = dot g v * dot e w - dot g w * dot e v := by
  have h5 : (lin G g * lin G e * lin G u * lin G v * lin G w).trace = 0 := by
    have hee : lin G e * lin G e = 1 := by rw [sq h,he,one_smul]
    have huu : lin G u * lin G u = 1 := by rw [sq h,o.uu,one_smul]
    have t1 : (lin G g * lin G e * lin G u * lin G v * lin G e).trace = 0 := by
      have e1 : (lin G g * lin G e * lin G u * lin G v * lin G e).trace =
          (lin G e * lin G g * lin G e * lin G u * lin G v).trace := by
        rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
      rw [e1,anti h (dot_comm e g ▸ hge),neg_mul,Matrix.mul_assoc (lin G g),hee,Matrix.mul_one,
        neg_mul,neg_mul,trace_neg,trace3 h,neg_zero]
    have t2 : (lin G g * lin G e * lin G u * lin G v * lin G u).trace = 0 := by
      have e2 : lin G g * lin G e * lin G u * lin G v * lin G u =
          -(lin G g * lin G e * lin G v) := by
        rw [Matrix.mul_assoc _ (lin G u),anti h o.uv,mul_neg,neg_mul,← Matrix.mul_assoc,
          Matrix.mul_assoc _ (lin G u),huu,Matrix.mul_one]
      rw [e2,trace_neg,trace3 h,neg_zero]
    rw [hw,lin_add,lin_smul,lin_smul,mul_add,Matrix.mul_smul,Matrix.mul_smul,trace_add,trace_smul,
      trace_smul,t1,t2,smul_zero,smul_zero,add_zero]
  have hII (X : Op D) : Complex.I • Complex.I • X = -X := by
    rw [smul_smul,Complex.I_mul_I,neg_smul,one_smul]
  have e : pairOp G g e * cut G u v w = (1/4:ℝ) • (Complex.I • (lin G g * lin G e) +
      Complex.I • (lin G g * lin G e * lin G u) - lin G g * lin G e * lin G v * lin G w -
      lin G g * lin G e * lin G u * lin G v * lin G w) := by
    simp only [cut,pairOp,Matrix.mul_smul,Matrix.smul_mul,mul_add,add_mul,Matrix.one_mul,
      Matrix.mul_one,Matrix.mul_assoc,smul_add,hII]
    module
  rw [e,trace_smul,trace_sub,trace_sub,trace_add,trace_smul,trace_smul,tr2 h,trace3 h,trace4 h,h5,
    hge,hd]
  simp
  ring

omit o in
/-- Separate reflections in the plane of `G(g)` and `i G(g) G(e)`. -/
lemma tilt_sq {g e : Fin 5 → ℝ} (hg : dot g g = 1) (he : dot e e = 1) (hge : dot g e = 0)
    {c s : ℝ} (hcs : c^2+s^2=1) :
    (c • lin G g + s • pairOp G g e) * (c • lin G g + s • pairOp G g e) = 1 := by
  have h1 : lin G g * lin G g = 1 := by rw [sq h,hg,one_smul]
  have h2 := pair_sq h hg he hge
  have h3 : lin G g * pairOp G g e + pairOp G g e * lin G g = 0 := by
    have h4 : lin G g * lin G e * lin G g = -(lin G g * (lin G g * lin G e)) := by
      rw [Matrix.mul_assoc,anti h (u := e) (v := g) (by rw [dot_comm,hge]),mul_neg]
    rw [pairOp,Matrix.mul_smul,Matrix.smul_mul,← smul_add,h4,add_neg_cancel,smul_zero]
  have e' : (c • lin G g + s • pairOp G g e) * (c • lin G g + s • pairOp G g e) =
      c^2 • (lin G g * lin G g) + s^2 • (pairOp G g e * pairOp G g e) +
        (c*s) • (lin G g * pairOp G g e + pairOp G g e * lin G g) := by
    simp only [add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul]
    module
  rw [e',h1,h2,h3,smul_zero,add_zero,← add_smul,hcs,one_smul]

omit h o in
/-- Binary tests of a Hermitian reflection. -/
def split (A : Op D) (s : Bool) : Op D := (1/2:ℝ) • (1 + sgn s • A)

omit h o in
lemma split_projective {A : Op D} (ha : A.IsHermitian) (hs : A*A = 1) :
    IsProjectivePOVM (split A) := by
  have hq (s : Bool) : split A s * split A s = split A s := by
    rw [split,smul_mul_smul_comm,add_mul,Matrix.one_mul,mul_add,Matrix.mul_one,
      smul_mul_smul_comm,hs,sgn_mul_self]
    module
  refine ⟨⟨fun s => psd_of_projection
    (hermScale (isHermitian_one.add (hermScale ha _)) _) (hq s),?_⟩,hq⟩
  rw [Fintype.sum_bool,split,split,sgn_true,sgn_false]
  module

omit h o [Fintype D] in
lemma split_pay (A : Op D) : pay (split A) sgn = A := by
  rw [pay,Fintype.sum_bool,split,split,sgn_true,sgn_false]
  module

omit h o in
lemma split_ok {A R : Op D} (ha : A.IsHermitian) (hs : A*A = 1) (hr : R.trace = 1) {s : Bool}
    {p : ℝ} (hp : 2*p-1 ≤ sgn s * (A*R).trace.re) : p ≤ (split A s * R).trace.re := by
  have hh := binary_score (split_projective ha hs).1 hr s
  rw [ev,split_pay] at hh
  linarith only [hh,hp]

omit h o in
/-- Weighted version of the Clifford bound. -/
lemma weighted {k : ℕ} {G : Fin k → Op D} (hG : IsClifford G) {Y : Type} [Fintype Y]
    {M : Test Y D} (hM : IsPOVM M) (c : Fin k → ℝ) (f : Y → W k) :
    ∑ j, c j * ev M (G j) (fun y => sgn (f y j)) ≤ √(∑ j, c j^2) * Fintype.card D := by
  simp only [ev_sum,Finset.mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ y, √(∑ j, c j^2) * (M y).trace.re := by
      refine sum_le_sum fun y _ => ?_
      have hh := trace_mul_sum_le hG (hM.posSemidef y) (fun j => c j * sgn (f y j))
      simp only [mul_pow,sgn_sq,mul_one] at hh
      simpa only [mul_assoc] using hh
    _ = _ := by rw [← Finset.mul_sum,← Complex.re_sum,← trace_sum,hM.sum_eq_one,trace_one,
                    Complex.natCast_re]

end C24.FrontierB.Frame
end
