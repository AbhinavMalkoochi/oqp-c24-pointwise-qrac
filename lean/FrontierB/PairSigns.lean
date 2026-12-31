import FrontierB.Frame

/-! The common sign pattern of the two- and four-target pure codes. The last
direction is `e`; two bits form the target pair and the other two carry the
second Clifford vector. Averaging the latter signs leaves the first vector. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24.FrontierB.PairSigns
open C24.FrontierB.Frame

abbrev Label := Bool × Bool × Bool × Bool × Bool

/-- Bits: class, two target signs, two other signs, placed in the word order. -/
def place (u : Label) : W 5 :=
  if u.1 then ![u.2.2.2.1,u.2.2.2.2,u.2.1,u.2.2.1,u.1]
  else ![u.2.1,u.2.2.1,u.2.2.2.1,u.2.2.2.2,u.1]

lemma place_inj : Function.Injective place := by decide

def fst (C a z : ℝ) (u : Label) : Fin 5 → ℝ :=
  if u.1 then ![a*sgn u.2.2.2.1,a*sgn u.2.2.2.2,C*sgn u.2.1,C*sgn u.2.2.1,z*sgn u.1]
  else ![C*sgn u.2.1,C*sgn u.2.2.1,a*sgn u.2.2.2.1,a*sgn u.2.2.2.2,z*sgn u.1]

def snd (u : Label) : Fin 5 → ℝ :=
  if u.1 then ![sgn u.2.2.2.1/√2,-sgn u.2.2.2.2/√2,0,0,0]
  else ![0,0,sgn u.2.2.2.1/√2,-sgn u.2.2.2.2/√2,0]

def last : Fin 5 → ℝ := Pi.single 4 1

/-- The unit vector completing the frame when the class sign has weight `z`. -/
def thd (C a z k : ℝ) (u : Label) : Fin 5 → ℝ := k • last + (-(k*z*sgn u.1)) • fst C a z u

lemma dot5 (u v : Fin 5 → ℝ) : dot u v = u 0*v 0+u 1*v 1+u 2*v 2+u 3*v 3+u 4*v 4 := by
  simp [dot,Fin.sum_univ_five]

lemma half : (1/√(2:ℝ))^2 = 1/2 := by rw [div_pow,Real.sq_sqrt (by norm_num)]; norm_num

variable {C a z k : ℝ}

lemma ortho (h1 : 2*C^2+2*a^2+z^2 = 1) (h2 : k^2*(1-z^2) = 1) (u : Label) :
    Ortho (fst C a z u) (snd u) (thd C a z k u) := by
  have hu : dot (fst C a z u) (fst C a z u) = 1 := by
    rw [dot5]
    rcases u with ⟨_|_,s,t,x,y⟩ <;> cases s <;> cases t <;> cases x <;> cases y <;>
      simp [fst] <;> linarith only [h1]
  have hv : dot (snd u) (snd u) = 1 := by
    rw [dot5]
    have h := half
    rcases u with ⟨_|_,s,t,x,y⟩ <;> cases x <;> cases y <;>
      simp [snd] <;> norm_num [div_eq_mul_inv,mul_pow,← pow_two] at h ⊢
  have huv : dot (fst C a z u) (snd u) = 0 := by
    rw [dot5]
    rcases u with ⟨_|_,s,t,x,y⟩ <;> cases x <;> cases y <;> simp [snd,fst] <;> ring
  have hl : dot (fst C a z u) last = z*sgn u.1 := by
    rw [dot5]
    rcases u with ⟨_|_,s,t,x,y⟩ <;> simp [fst,last]
  have hvl : dot (snd u) last = 0 := by
    rw [dot5]
    rcases u with ⟨_|_,s,t,x,y⟩ <;> simp [snd,last]
  have hll : dot last last = 1 := by rw [dot5]; simp [last]
  have hadd (v x y : Fin 5 → ℝ) (r s : ℝ) : dot v (r • x + s • y) = r*dot v x + s*dot v y := by
    simp only [dot5,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring
  have hadd' (v x y : Fin 5 → ℝ) (r s : ℝ) : dot (r • x + s • y) v = r*dot x v + s*dot y v := by
    simp only [dot5,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring
  have hs : sgn u.1^2 = 1 := sgn_sq _
  refine ⟨hu,hv,?_,huv,?_,?_⟩
  · unfold thd
    rw [hadd,hadd',hadd',hu,hl,dot_comm last (fst C a z u),hl,hll]
    linear_combination h2 + (-k^2*z^2)*hs
  · unfold thd
    rw [hadd,hu,hl]
    ring
  · unfold thd
    rw [hadd,hvl,dot_comm (snd u),huv]
    ring

variable {D : Type} [Fintype D] [DecidableEq D] {G : Fin 5 → Op D}

def code (G : Fin 5 → Op D) (C a z k : ℝ) (u : Label) : Op D :=
  cut G (fst C a z u) (snd u) (thd C a z k u)

/-- Remove the quadratic and cubic terms in the first vector. -/
lemma code_eq (h : IsClifford G) (h1 : 2*C^2+2*a^2+z^2 = 1) (h2 : k^2*(1-z^2) = 1) (u : Label) :
    code G C a z k u = (1/4:ℝ) • (1 + lin G (fst C a z u) + (Complex.I*k) •
      (lin G (snd u) * G 4 + lin G (fst C a z u) * lin G (snd u) * G 4 +
        (z*sgn u.1) • (lin G (snd u) - lin G (snd u) * lin G (fst C a z u)))) := by
  have o := ortho h1 h2 u
  have e4 : lin G last = G 4 := lin_single G 4
  have h3 : lin G (fst C a z u) * lin G (snd u) * lin G (fst C a z u) = -lin G (snd u) := by
    rw [anti h o.uv,neg_mul,Matrix.mul_assoc,sq h,o.uu,one_smul,Matrix.mul_one]
  have hw : lin G (thd C a z k u) = k • G 4 + (-(k*z*sgn u.1)) • lin G (fst C a z u) := by
    rw [thd,lin_add,lin_smul,lin_smul,e4]
  have hI (r : ℝ) (X : Op D) : (Complex.I*r) • X = Complex.I • (r • X) := by
    rw [mul_smul]; rfl
  rw [code,cut,pairOp,hw,hI]
  congr 1
  simp only [add_mul,mul_add,Matrix.one_mul,Matrix.mul_one,Matrix.mul_smul,
    ← Matrix.mul_assoc,h3,smul_add,smul_sub,smul_neg]
  module

/-- The part surviving the average over the two non-target signs. -/
lemma average (h : IsClifford G) (h1 : 2*C^2+2*a^2+z^2 = 1) (h2 : k^2*(1-z^2) = 1)
    (c s t : Bool) :
    ∑ x : Bool, ∑ y : Bool, code G C a z k (c,s,t,x,y) =
      1 + (C*sgn s) • G (if c then 2 else 0) + (C*sgn t) • G (if c then 3 else 1) +
        (z*sgn c) • G 4 := by
  have hq (i) : G i * G i = 1 := h.square i
  simp only [code_eq h h1 h2,Fintype.sum_bool]
  cases c <;>
  · simp only [fst,snd,lin,Fin.sum_univ_five,Bool.false_eq_true,↓reduceIte,Matrix.cons_val,
      sgn_true,sgn_false,add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc,hq,
      zero_smul,add_zero,zero_add,smul_smul]
    module

def side : Fin 5 → ℝ := ![1,-1,1,-1,0]

/-- The reflections deciding the five bits. -/
def tilt (G : Fin 5 → Op D) (c d : ℝ) (i : Fin 5) : Op D :=
  if i=4 then G 4 else c • lin G (Pi.single i 1) + (d*side i) • pairOp G (Pi.single i 1) last

lemma dot_single (i : Fin 5) (u : Fin 5 → ℝ) : dot u (Pi.single i 1) = u i := by
  simp [dot,Pi.single_apply]

lemma tilt_ok (h : IsClifford G) {c d : ℝ} (hcd : c^2+d^2=1) (i : Fin 5) :
    (tilt G c d i).IsHermitian ∧ tilt G c d i * tilt G c d i = 1 := by
  unfold tilt
  split
  · exact ⟨h.isHermitian 4,h.square 4⟩
  rename_i hi
  have hs : side i^2 = 1 := by
    revert hi
    fin_cases i <;> simp [side]
  have h1 : dot (Pi.single i 1) (Pi.single i 1) = 1 := by rw [dot_single]; simp
  have h2 : dot (Pi.single i 1) last = 0 := by rw [last,dot_single]; simp [Ne.symm hi]
  exact ⟨(hermScale (herm h _) _).add (hermScale (pair_herm h h2) _),
    tilt_sq h h1 (by rw [last,dot_single]; simp) h2 (by rw [mul_pow,hs,mul_one,hcd])⟩

lemma code_state (h : IsClifford G) (hd : Fintype.card D = 4) (h1 : 2*C^2+2*a^2+z^2 = 1)
    (h2 : k^2*(1-z^2) = 1) (u : Label) : state (code G C a z k u) :=
  cut_state h (ortho h1 h2 u) hd

lemma separates (h : IsClifford G) (hd : Fintype.card D = 4) (h1 : 2*C^2+2*a^2+z^2 = 1)
    (h2 : k^2*(1-z^2) = 1) {c d b : ℝ} (hC : c*C = b) (ha : c*a+d*(k*(1-z^2))/√2 = b)
    (u : Label) (i : Fin 5) :
    sgn (place u i) * (tilt G c d i * code G C a z k u).trace.re = if i=4 then z else b := by
  have o := ortho h1 h2 u
  unfold tilt
  split
  · rename_i hi
    subst hi
    have e4 : G 4 = lin G (Pi.single 4 1) := (lin_single G 4).symm
    rw [e4,code,exp_lin h o hd,dot_single]
    rcases u with ⟨_|_,s,t,x,y⟩ <;> simp [fst,place]
  rename_i hi
  have h3 : dot (Pi.single i 1) last = 0 := by rw [last,dot_single]; simp [Ne.symm hi]
  rw [code,add_mul,Matrix.smul_mul,Matrix.smul_mul,trace_add,trace_smul,trace_smul,Complex.add_re,
    Complex.smul_re,Complex.smul_re,exp_lin h o hd,
    exp_pair h o hd h3 (by rw [last,dot_single]; simp) rfl,dot_comm _ (snd u),dot_comm last (snd u),
    dot_single,dot_single]
  have hl : dot last (thd C a z k u) = k*(1-z^2) := by
    rw [dot_comm,last,dot_single]
    have hs : sgn u.1^2 = 1 := sgn_sq _
    have hf : fst C a z u 4 = z*sgn u.1 := by
      rcases u with ⟨_|_,s,t,x,y⟩ <;> simp [fst]
    simp only [thd,last,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.single_eq_same,hf]
    linear_combination (-(k*z^2))*hs
  have hv : snd u 4 = 0 := by rcases u with ⟨_|_,s,t,x,y⟩ <;> simp [snd]
  rw [last,dot_single,hv,← last,hl]
  simp only [smul_eq_mul,mul_zero,sub_zero]
  have hq (s : Bool) : sgn s * sgn s = 1 := sgn_mul_self s
  rcases u with ⟨_|_,s,t,x,y⟩ <;> fin_cases i <;>
    first
    | exact absurd rfl hi
    | (simp only [fst,snd,place,side]
       simp
       first
       | linear_combination hC + (c*C)*hq s
       | linear_combination hC + (c*C)*hq t
       | linear_combination ha + (c*a+d*(k*(1-z^2))/√2)*hq x
       | linear_combination ha + (c*a+d*(k*(1-z^2))/√2)*hq y)

omit [DecidableEq D] in
/-- A finite family of scores is one expectation. -/
lemma score_sum {n : ℕ} {I : Type} [Fintype I] (x : I → W n) (R : I → Op D) (i : Fin n)
    (M : Test (W n) D) (f : W n → ℝ) (hf : f = fun y => sgn (y i)) :
    ∑ u, score (x u) i M (R u) = ev M (∑ u, sgn (x u i) • R u) f := by
  subst hf
  simp only [score,ev,Finset.mul_sum,Matrix.mul_smul,trace_sum,Complex.re_sum,trace_smul,
    Complex.smul_re,smul_eq_mul]

end C24.FrontierB.PairSigns
end
