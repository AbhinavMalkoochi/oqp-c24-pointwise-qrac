import Wave2.Universal

/-! Exact positivity of integer symmetric matrices. A matrix is stored as the list
of its upper triangular rows. Elimination multiplies by the pivot, so every step
stays in the integers and the test is an evaluation in the kernel. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24.FrontierB.Triangle

abbrev Row := List ℤ
abbrev Tri := List Row

noncomputable def addR : Row → Row → Row
  | [],b => b
  | a,[] => a
  | x::a,y::b => (x+y)::addR a b
noncomputable def addT : Tri → Tri → Tri
  | [],b => b
  | a,[] => a
  | x::a,y::b => addR x y::addT a b
def mulR (c : ℤ) (a : Row) : Row := a.map (c*·)
def mulT (c : ℤ) (a : Tri) : Tri := a.map (mulR c)
/-- The triangle of `r rᵀ`. -/
noncomputable def outer : Row → Tri
  | [] => []
  | x::r => mulR x (x::r)::outer r

/-- `d` steps of elimination with no negative pivot. -/
noncomputable def psd : ℕ → Tri → Bool
  | 0,_ => true
  | d+1,T =>
    let r := T.headD []
    let a := r.headD 0
    if 0 < a then psd d (addT (mulT a T.tail) (mulT (-1) (outer r.tail)))
    else a == 0 && r.tail.all (· == 0) && psd d T.tail

def ent (T : Tri) (i j : ℕ) : ℤ :=
  if i ≤ j then (T.getD i []).getD (j-i) 0 else (T.getD j []).getD (i-j) 0

def lin (d : ℕ) (r : Row) (v : ℕ → ℝ) : ℝ := ∑ i ∈ range d, (r.getD i 0:ℝ)*v i
noncomputable def quad : ℕ → Tri → (ℕ → ℝ) → ℝ
  | 0,_,_ => 0
  | d+1,T,v => ((T.headD []).headD 0:ℝ)*v 0^2 + 2*v 0*lin d (T.headD []).tail (fun i => v (i+1)) +
      quad d T.tail (fun i => v (i+1))

lemma getD_addR (a b : Row) (i : ℕ) : (addR a b).getD i 0 = a.getD i 0+b.getD i 0 := by
  induction a generalizing b i with
  | nil => simp [addR]
  | cons x a ih =>
    cases b with
    | nil => simp [addR]
    | cons y b => cases i with
      | zero => simp [addR]
      | succ i => simpa [addR] using ih b i

lemma getD_mulR (c : ℤ) (a : Row) (i : ℕ) : (mulR c a).getD i 0 = c*a.getD i 0 := by
  induction a generalizing i with
  | nil => simp [mulR]
  | cons x a ih => cases i with
    | zero => simp [mulR]
    | succ i => simpa [mulR] using ih i

lemma getD_addT (a b : Tri) (i : ℕ) : (addT a b).getD i [] = addR (a.getD i []) (b.getD i []) := by
  have h0 (r : Row) : addR r [] = r := by cases r <;> rfl
  induction a generalizing b i with
  | nil => simp [addT,addR]
  | cons x a ih =>
    cases b with
    | nil => simp [addT,h0]
    | cons y b => cases i with
      | zero => simp [addT]
      | succ i => simpa [addT] using ih b i

lemma getD_mulT (c : ℤ) (a : Tri) (i : ℕ) : (mulT c a).getD i [] = mulR c (a.getD i []) := by
  induction a generalizing i with
  | nil => simp [mulT,mulR]
  | cons x a ih => cases i with
    | zero => simp [mulT]
    | succ i => simpa [mulT] using ih i

lemma ent_add (a b : Tri) (i j : ℕ) : ent (addT a b) i j = ent a i j+ent b i j := by
  unfold ent
  split <;> rw [getD_addT,getD_addR]
lemma ent_mul (c : ℤ) (a : Tri) (i j : ℕ) : ent (mulT c a) i j = c*ent a i j := by
  unfold ent
  split <;> rw [getD_mulT,getD_mulR]
lemma ent_comm (T : Tri) (i j : ℕ) : ent T i j = ent T j i := by
  unfold ent
  rcases lt_trichotomy i j with h | h | h
  · rw [ite_eq_left h.le,ite_eq_right h.not_ge]
  · rw [h]
  · rw [ite_eq_right h.not_ge,ite_eq_left h.le]

lemma ent_zero (T : Tri) (j : ℕ) : ent T 0 j = (T.headD []).getD j 0 := by
  cases T <;> simp [ent]
lemma ent_succ (T : Tri) (i j : ℕ) : ent T (i+1) (j+1) = ent T.tail i j := by
  cases T <;> simp [ent]
lemma getD_tail (r : Row) (i : ℕ) : r.tail.getD i 0 = r.getD (i+1) 0 := by cases r <;> simp
lemma headD_getD (r : Row) : r.headD 0 = r.getD 0 0 := by cases r <;> simp

/-- The form of the matrix with these entries. -/
lemma quad_eq (d : ℕ) (T : Tri) (v : ℕ → ℝ) :
    quad d T v = ∑ i ∈ range d, ∑ j ∈ range d, (ent T i j:ℝ)*(v i*v j) := by
  induction d generalizing T v with
  | zero => simp [quad]
  | succ d ih =>
    rw [quad,ih,sum_range_succ' _ d,sum_range_succ']
    simp only [sum_range_succ' _ d,ent_succ,sum_add_distrib]
    have h1 : ∑ j ∈ range d, (ent T 0 (j+1):ℝ)*(v 0*v (j+1)) =
        v 0*lin d (T.headD []).tail (fun i => v (i+1)) := by
      rw [lin,Finset.mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [ent_zero,getD_tail]
      ring
    have h2 : ∑ j ∈ range d, (ent T (j+1) 0:ℝ)*(v (j+1)*v 0) =
        v 0*lin d (T.headD []).tail (fun i => v (i+1)) := by
      rw [← h1]
      exact sum_congr rfl fun j _ => by rw [ent_comm]; ring
    rw [h1,h2,ent_zero,headD_getD]
    ring

lemma quad_add (d : ℕ) (a b : Tri) (v : ℕ → ℝ) : quad d (addT a b) v = quad d a v+quad d b v := by
  simp only [quad_eq,ent_add,Int.cast_add,add_mul,sum_add_distrib]
lemma quad_mul (d : ℕ) (c : ℤ) (a : Tri) (v : ℕ → ℝ) : quad d (mulT c a) v = c*quad d a v := by
  simp only [quad_eq,ent_mul,Int.cast_mul,mul_assoc,Finset.mul_sum]

lemma lin_succ (d : ℕ) (r : Row) (v : ℕ → ℝ) :
    lin (d+1) r v = (r.headD 0:ℝ)*v 0+lin d r.tail (fun i => v (i+1)) := by
  rw [lin,sum_range_succ',add_comm,headD_getD]
  simp only [lin,getD_tail]

lemma quad_outer (d : ℕ) (r : Row) (v : ℕ → ℝ) : quad d (outer r) v = lin d r v^2 := by
  induction d generalizing r v with
  | zero => simp [quad,lin]
  | succ d ih =>
    cases r with
    | nil =>
      have h : outer [] = outer ([]:Row).tail := rfl
      rw [quad,lin_succ]
      simp only [outer,List.headD_nil,List.tail_nil]
      rw [show ([]:Tri) = outer [] from rfl,ih]
      simp [lin]
    | cons x r =>
      rw [quad,lin_succ]
      simp only [outer,List.headD_cons,List.tail_cons,ih,mulR,List.map_cons]
      have h : lin d (List.map (fun y => x*y) r) (fun i => v (i+1)) =
          x*lin d r (fun i => v (i+1)) := by
        have e := getD_mulR x r
        unfold mulR at e
        simp only [lin,e,Int.cast_mul,mul_assoc,Finset.mul_sum]
      rw [h]
      push_cast
      ring

lemma psd_quad (d : ℕ) (T : Tri) (h : psd d T = true) (v : ℕ → ℝ) : 0 ≤ quad d T v := by
  induction d generalizing T v with
  | zero => exact le_rfl
  | succ d ih =>
    unfold psd at h
    simp only at h
    split at h
    · next ha =>
      have hs := ih _ h (fun i => v (i+1))
      rw [quad_add,quad_mul,quad_mul,quad_outer] at hs
      have ha' : (0:ℝ) < (T.headD []).headD 0 := by exact_mod_cast ha
      refine nonneg_of_mul_nonneg_right (b := quad (d+1) T v) ?_ ha'
      rw [quad]
      push_cast at hs
      nlinarith only [hs,sq_nonneg (((T.headD []).headD 0:ℝ)*v 0+
        lin d (T.headD []).tail (fun i => v (i+1)))]
    · simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
      obtain ⟨⟨h0,hr⟩,h⟩ := h
      have hl : lin d (T.headD []).tail (fun i => v (i+1)) = 0 := by
        refine sum_eq_zero fun i _ => ?_
        have he : (T.headD []).tail.getD i 0 = 0 := by
          by_cases hi : i < (T.headD []).tail.length
          · rw [List.getD_eq_getElem _ _ hi]
            exact hr _ (List.getElem_mem hi)
          · exact List.getD_eq_default _ _ (not_lt.mp hi)
        rw [he,Int.cast_zero,zero_mul]
      rw [quad,h0,hl]
      simpa using ih _ h _

/-- The complex matrix of a triangle. -/
def mat (d : ℕ) (T : Tri) : Op (Fin d) := Matrix.of fun i j => (ent T i j:ℂ)

lemma mat_add (d : ℕ) (a b : Tri) : mat d (addT a b) = mat d a+mat d b := by
  ext i j; simp [mat,ent_add]
lemma mat_mul (d : ℕ) (c : ℤ) (a : Tri) : mat d (mulT c a) = (c:ℝ) • mat d a := by
  ext i j; simp [mat,ent_mul]
lemma mat_nil (d : ℕ) : mat d [] = 0 := by ext i j; simp [mat,ent]

theorem mat_psd {d : ℕ} {T : Tri} (h : psd d T = true) : (mat d T).PosSemidef := by
  let M : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => (ent T i j:ℝ)
  have hM : M.PosSemidef := by
    refine .of_dotProduct_mulVec_nonneg (by ext i j; simp [M,ent_comm T i j]) fun x => ?_
    let v : ℕ → ℝ := fun i => if h : i < d then x ⟨i,h⟩ else 0
    have hq := psd_quad d T h v
    rw [quad_eq,sum_range] at hq
    simp only [sum_range] at hq
    convert hq using 1
    simp only [dotProduct,mulVec,Pi.star_apply,star_trivial,Finset.mul_sum,M,of_apply,v,Fin.is_lt,
      ↓reduceDIte]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  open scoped MatrixOrder in
    obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.nonneg
    have he : mat d T = (B.map Complex.ofReal)ᴴ*B.map Complex.ofReal := by
      ext i j
      have hij := congrArg (fun A => A i j) hB
      simp only [M,of_apply,star_eq_conjTranspose,Matrix.mul_apply,conjTranspose_apply,star_trivial] at hij
      simp only [mat,of_apply,Matrix.mul_apply,conjTranspose_apply,map_apply,Complex.star_def,
        Complex.conj_ofReal]
      exact_mod_cast congrArg Complex.ofReal hij
    rw [he]
    exact posSemidef_conjTranspose_mul_self _

/-- Trace and inner product, by recursion on the size. -/
noncomputable def tr : ℕ → Tri → ℤ
  | 0,_ => 0
  | d+1,T => (T.headD []).headD 0+tr d T.tail
noncomputable def dotR : ℕ → Row → Row → ℤ
  | 0,_,_ => 0
  | d+1,a,b => a.headD 0*b.headD 0+dotR d a.tail b.tail
noncomputable def ip : ℕ → Tri → Tri → ℤ
  | 0,_,_ => 0
  | d+1,S,T => (S.headD []).headD 0*(T.headD []).headD 0+
      2*dotR d (S.headD []).tail (T.headD []).tail+ip d S.tail T.tail

lemma tr_eq (d : ℕ) (T : Tri) : tr d T = ∑ i ∈ range d, ent T i i := by
  induction d generalizing T with
  | zero => rfl
  | succ d ih => rw [tr,ih,sum_range_succ',add_comm,ent_zero,headD_getD]; simp only [ent_succ]
lemma dotR_eq (d : ℕ) (a b : Row) : dotR d a b = ∑ i ∈ range d, a.getD i 0*b.getD i 0 := by
  induction d generalizing a b with
  | zero => rfl
  | succ d ih =>
    rw [dotR,ih,sum_range_succ',add_comm,headD_getD,headD_getD]
    simp only [getD_tail]
lemma ip_eq (d : ℕ) (S T : Tri) : ip d S T = ∑ i ∈ range d, ∑ j ∈ range d, ent S i j*ent T i j := by
  induction d generalizing S T with
  | zero => rfl
  | succ d ih =>
    rw [ip,ih,dotR_eq,sum_range_succ' _ d,sum_range_succ']
    simp only [sum_range_succ' _ d,ent_succ,sum_add_distrib]
    have h2 : ∑ i ∈ range d, ent S (i+1) 0*ent T (i+1) 0 =
        ∑ i ∈ range d, ent S 0 (i+1)*ent T 0 (i+1) :=
      sum_congr rfl fun i _ => by rw [ent_comm S,ent_comm T]
    rw [h2]
    simp only [ent_zero,headD_getD,getD_tail]
    ring

lemma mat_trace (d : ℕ) (T : Tri) : (mat d T).trace = ((tr d T:ℝ):ℂ) := by
  rw [tr_eq,sum_range]
  simp [trace,mat]
lemma mat_ip (d : ℕ) (S T : Tri) : (mat d S*mat d T).trace = ((ip d S T:ℝ):ℂ) := by
  rw [ip_eq,sum_range]
  simp only [sum_range,trace,diag_apply,Matrix.mul_apply,mat,of_apply]
  push_cast
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [ent_comm T]

end C24.FrontierB.Triangle
end
