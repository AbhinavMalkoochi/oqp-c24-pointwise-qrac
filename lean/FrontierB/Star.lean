import FrontierB.Edge
import Frontier.ConeVectors
import Frontier.CliffordBits

/-! Three leaves around the zero word. The code uses three dimensions besides one
line per word and refutes the conjecture for every bias above `√(2/3)`. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24
namespace FrontierB.Star
open Frontier Band
variable {n m : ℕ} {D : Type} [Fintype D] [DecidableEq D]

lemma cap {x : Option (Fin 3) → W n} {R : Option (Fin 3) → Op D} (hd : ∀ u, density (R u))
    {g : ℝ} (hg : 0 ≤ g) (e : Fin 3 → Fin n) (hz : ∀ i, x none (e i) = false)
    (hl : ∀ i, x (some i) (e i) = true) (hs : (∑ i, R (some i)-g • R none).PosSemidef)
    (M : Test (W n) D) (hM : IsPOVM M) :
    g*(∑ i, score (x none) (e i) M (R none))+∑ i, score (x (some i)) (e i) M (R (some i)) ≤
      3*(1+g)-2*g := by
  let t (y : W n) := (M y*R none).trace.re
  let s (i : Fin 3) (y : W n) := (M y*R (some i)).trace.re
  have ht (y) : 0 ≤ t y := trace_mul_nonneg (hM.posSemidef y) (hd none).1
  have hs0 (i y) : 0 ≤ s i y := trace_mul_nonneg (hM.posSemidef y) (hd (some i)).1
  have ht1 : ∑ y, t y = 1 := sum_trace_mul hM.sum_eq_one (hd none).2
  have hs1 (i) : ∑ y, s i y = 1 := sum_trace_mul hM.sum_eq_one (hd (some i)).2
  have hq (y) : g*t y ≤ ∑ i, s i y := by
    have h := trace_mul_nonneg (hM.posSemidef y) hs
    rw [mul_sub,trace_sub,Complex.sub_re,Matrix.mul_smul,trace_smul,Complex.smul_re,smul_eq_mul,
      Finset.mul_sum,trace_sum,Complex.re_sum] at h
    exact sub_nonneg.mp h
  have hy (y) : g*(∑ i, sgn (y (e i))*t y) - ∑ i, sgn (y (e i))*s i y ≤
      3*(g*t y) + ∑ i, s i y - 2*(g*t y) := by
    have a := hq y
    have b := mul_nonneg hg (ht y)
    have c := hs0 0 y
    have d := hs0 1 y
    have f := hs0 2 y
    simp only [Fin.sum_univ_three] at a ⊢
    cases y (e 0) <;> cases y (e 1) <;> cases y (e 2) <;> simp only [sgn_true,sgn_false] <;>
      linarith only [a,b,c,d,f]
  have hsum := sum_le_sum (s := univ) fun y _ => hy y
  have e1 : ∑ y, (g*(∑ i, sgn (y (e i))*t y) - ∑ i, sgn (y (e i))*s i y) =
      g*(∑ i, score (x none) (e i) M (R none)) +
        ∑ i, score (x (some i)) (e i) M (R (some i)) := by
    have f1 (i) : score (x none) (e i) M (R none) = ∑ y, sgn (y (e i))*t y := by
      rw [score,hz,sgn_false,one_mul,ev_sum]
    have f2 (i) : score (x (some i)) (e i) M (R (some i)) = -∑ y, sgn (y (e i))*s i y := by
      rw [score,hl,sgn_true,neg_one_mul,ev_sum]
    simp only [f1,f2,sum_neg_distrib]
    rw [sum_sub_distrib,← Finset.mul_sum,sum_comm,sum_comm (f := fun y i => sgn (y (e i))*s i y)]
    ring
  have e2 : ∑ y, (3*(g*t y) + ∑ i, s i y - 2*(g*t y)) = 3*(1+g)-2*g := by
    rw [sum_sub_distrib,sum_add_distrib,sum_comm]
    simp only [← Finset.mul_sum,ht1,hs1,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    ring
  rwa [e1,e2] at hsum

/-- `P eᵢ + q (1,1,1)`. -/
def vec (P q : ℝ) (i : Fin 3) : Fin 3 → ℂ := fun j => (((if j=i then P else 0)+q:ℝ):ℂ)
def one : Fin 3 → ℂ := fun _ => ((1/√3:ℝ):ℂ)

lemma vec_dot (P q P' q' : ℝ) (i j : Fin 3) : star (vec P q i) ⬝ᵥ vec P' q' j =
    (((if i=j then P*P' else 0)+P*q'+q*P'+3*(q*q'):ℝ):ℂ) := by
  fin_cases i <;> fin_cases j <;> simp [vec,dotProduct,Fin.sum_univ_three] <;> ring
lemma three : √(3:ℝ)*√3 = 3 := Real.mul_self_sqrt (by norm_num)
lemma one_dot : star one ⬝ᵥ one = ((1:ℝ):ℂ) := by
  simp only [one,dotProduct,Pi.star_apply,Complex.star_def,Complex.conj_ofReal,Fin.sum_univ_three,
    ← Complex.ofReal_mul,← Complex.ofReal_add]
  congr 1
  field_simp
  nlinarith only [three]
lemma vec_one (P q : ℝ) (i : Fin 3) : star (vec P q i) ⬝ᵥ one = (((P+3*q)/√3:ℝ):ℂ) := by
  simp only [vec,one,dotProduct,Pi.star_apply,Complex.star_def,Complex.conj_ofReal,
    ← Complex.ofReal_mul,← Complex.ofReal_sum]
  congr 1
  rw [← Finset.sum_mul,sum_add_distrib]
  simp
  ring

/-- Pure states: `one` for the centre, `leaf` for the leaves. -/
def leafP (b : ℝ) : ℝ := b*√(3/2)
def leafQ (b : ℝ) : ℝ := (√(1-b^2)*√3-b*√(3/2))/3

/-- Weighted vectors with sum `r u` dominate `u`. -/
lemma dual {v : Fin 3 → Fin 3 → ℂ} {u : Fin 3 → ℂ} {r : ℝ} (h : ∑ i, v i = (r:ℂ) • u) :
    (∑ i, ray (v i) 1-(r^2/3) • ray u 1).PosSemidef := by
  have hd (i j : Fin 3) := pureV_psd (v i-v j)
  have hs := ((hd 0 1).add ((hd 0 2).add (hd 1 2))).smul (show (0:ℝ) ≤ 1/3 by norm_num)
  convert hs using 1
  have hu : (r^2/3) • ray u 1 = (1/3:ℝ) • pureV (∑ i, v i) := by
    rw [h]
    ext a c
    simp [ray,pureV,vecMulVec_apply,Complex.real_smul]
    ring
  rw [hu]
  ext a c
  simp only [ray,Fin.sum_univ_three,pureV,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,
    vecMulVec_apply,Pi.star_apply,Pi.add_apply,Pi.sub_apply,star_add,star_sub,Complex.real_smul]
  push_cast
  ring

variable {b s c d : ℝ}
def codeP (P q : ℝ) : Option (Fin 3) → Op (Fin 3)
  | none => ray one 1
  | some i => ray (vec P q i) 1

/-- Words: zero, and one set bit among the first three. -/
def word (e : Fin 3 → Fin n) : Option (Fin 3) → W n
  | none => fun _ => false
  | some i => fun j => decide (j=e i)

lemma word_inj {e : Fin 3 → Fin n} (he : Function.Injective e) :
    Function.Injective (word e) := by
  rintro (_|i) (_|j) h
  · rfl
  · simpa [word] using congrFun h (e j)
  · simpa [word] using congrFun h (e i)
  · have := congrFun h (e i)
    simp only [word,decide_true] at this
    exact congrArg some (he (of_decide_eq_true this.symm))

/-- The star code with leaf amplitude `d` in the plane, `s` on the axis, and test
vectors with components `c` in the plane and `a` on the axis. -/
lemma star_code (hn : 3 ≤ n) {a : ℝ} (hcs : d^2+s^2 = 1) (hac : c^2+a^2 = 1)
    (hb1 : b ≤ 1) (hz : b ≤ 1-2*a^2) (hl : b ≤ 2*(a*s+c*d)^2-1) (ho : b ≤ 1-2*(a*s-c*d/2)^2) :
    ∃ S h, Code (n := n) (D := Fin 3) S h b (1-2*(3*s^2/(3*(1+3*s^2)))) := by
  have h32 : √(3/2:ℝ)*√(3/2) = 3/2 := Real.mul_self_sqrt (by norm_num)
  have h3 := three
  let e : Fin 3 → Fin n := fun i => ⟨i,by omega⟩
  have he : Function.Injective e := fun i j h => Fin.ext (by simpa [e] using congrArg Fin.val h)
  let P (d : ℝ) := d*√(3/2)
  let q (d s : ℝ) := (s*√3-d*√(3/2))/3
  have ax (d s : ℝ) : (P d+3*q d s)/√3 = s := by
    have : √(3:ℝ) ≠ 0 := by positivity
    simp only [P,q]; field_simp; ring
  have dot (d s d' s' : ℝ) (i j : Fin 3) :
      (if i=j then P d*P d' else 0)+P d*q d' s'+q d s*P d'+3*(q d s*q d' s') =
        s*s'+d*d'*(if i=j then 1 else -(1/2)) := by
    simp only [P,q]
    split
    · linear_combination d*d'*(2/3)*h32+s*s'/3*h3
    · linear_combination -d*d'/3*h32+s*s'/3*h3
  let R := codeP (P d) (q d s)
  have hu : state (ray one 1) := ray_state one_pos (by simpa using one_dot)
  have hself (d s : ℝ) (h : d^2+s^2=1) (i : Fin 3) :
      star (vec (P d) (q d s) i) ⬝ᵥ vec (P d) (q d s) i = ((1:ℝ):ℂ) := by
    rw [vec_dot,dot,ite_eq_left rfl]
    congr 1
    linarith only [h]
  have hv (i : Fin 3) : state (ray (vec (P d) (q d s) i) 1) := ray_state one_pos (hself d s hcs i)
  have hR (u) : state (R u) := by cases u with | none => exact hu | some i => exact hv i
  have hden (u) : density (R u) := density_of_pure (hR u)
  let T (i : Fin 3) : Op (Fin 3) := ray (vec (P c) (q c a) i) 1
  have hT (i) : IsProjectivePOVM (yes (T i)) :=
    yes_projective (ray_herm _ _) (ray_proj one_pos (hself c a hac i))
  have hw0 (j) : word e none j = false := rfl
  refine complete (word_inj he) (S := R) (h := fun _ _ => 0) hb1 (fun u => (hden u).1)
    (fun _ _ => le_rfl) (fun u => by simp [(hden u).2]) (fun j => ?_) ?_
  · by_cases hj : ∃ i, e i=j
    · obtain ⟨i,rfl⟩ := hj
      refine ⟨yes (T i),(hT i).1,fun u => ?_⟩
      simp only [zero_mul,sum_const_zero,add_zero]
      rw [binary_score (hT i).1 (hR u).2]
      have hh : (1+b)/2 ≤ (yes (T i) (word e u (e i))*R u).trace.re := by
        apply yes_correct (hR u).2
        cases u with
        | none =>
          change (ray _ 1*ray one 1).trace.re ≤ _
          rw [ray_prob (vec_one _ _ i),ax]
          linarith only [hz]
        | some k =>
          have hk : word e (some k) (e i) = decide (i=k) := by simp [word,he.eq_iff]
          rw [hk]
          have hp : (T i*R (some k)).trace.re = (a*s+c*d*(if i=k then 1 else -(1/2)))^2 := by
            change (ray (vec (P c) (q c a) i) 1*ray (vec (P d) (q d s) k) 1).trace.re = _
            rw [ray_prob (vec_dot _ _ _ _ i k),dot]
            ring
          by_cases h : i=k
          · simp only [h,decide_true,↓reduceIte] at hp ⊢
            rw [hp]
            linarith only [hl]
          · simp only [h,decide_false,Bool.false_eq_true,↓reduceIte] at hp ⊢
            rw [hp]
            linarith only [ho]
      linarith only [hh]
    · refine ⟨det _ false,(det_pvm _ _).1,fun u => ?_⟩
      have hh : word e u j = false := by
        cases u with
        | none => rfl
        | some i => simpa [word] using fun h => hj ⟨i,h.symm⟩
      rw [hh,det_ev (hR u).2]
      simpa using hb1
  · let g := 3*s^2
    have hg : 0 ≤ g := by positivity
    have hsum : ∑ i, vec (P d) (q d s) i = ((3*s:ℝ):ℂ) • one := by
      funext j
      simp only [vec,one,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,← Complex.ofReal_sum,
        ← Complex.ofReal_mul]
      congr 1
      rw [sum_add_distrib]
      simp only [sum_ite_eq,mem_univ,ite_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      have := ax d s
      rw [div_eq_iff (by positivity)] at this
      push_cast
      rw [this]
      field_simp
      linear_combination s*h3
    have hD := dual hsum
    rw [show (3*s)^2/3 = g by ring] at hD
    refine ⟨fun u j => if ∃ i, e i=j ∧ (u=none ∨ u=some i) then
      (if u=none then g else 1)/(3*(1+g)) else 0,fun u j => ?_,?_,fun M hM => ?_⟩
    · dsimp only
      split
      · split <;> positivity
      · exact le_rfl
    all_goals
      have hsm (F : Option (Fin 3) → Fin n → ℝ) :
          ∑ u, ∑ j, (if ∃ i, e i=j ∧ (u=none ∨ u=some i) then
            (if u=none then g else 1)/(3*(1+g)) else 0)*F u j =
          (g*(∑ i, F none (e i))+∑ i, F (some i) (e i))/(3*(1+g)) := by
        have h0 : ∑ j, (if ∃ i, e i=j ∧ ((none:Option (Fin 3))=none ∨ none=some i) then
            (if (none:Option (Fin 3))=none then g else 1)/(3*(1+g)) else 0)*F none j =
            g/(3*(1+g))*∑ i, F none (e i) := by
          rw [Finset.mul_sum]
          refine (Fintype.sum_of_injective e he _ _ (fun j hj => ?_) fun i => ?_).symm
          · rw [ite_eq_right (fun ⟨i,hi,_⟩ => hj ⟨i,hi⟩),zero_mul]
          · rw [ite_eq_left ⟨i,rfl,.inl rfl⟩,ite_eq_left rfl]
        have h1 (k : Fin 3) : ∑ j, (if ∃ i, e i=j ∧ (some k=none ∨ some k=some i) then
            (if some k=none then g else 1)/(3*(1+g)) else 0)*F (some k) j =
            1/(3*(1+g))*F (some k) (e k) := by
          rw [sum_eq_single (e k)]
          · rw [ite_eq_left ⟨k,rfl,.inr rfl⟩,ite_eq_right (by simp)]
          · intro j _ hj
            rw [ite_eq_right,zero_mul]
            rintro ⟨i,hi,h|h⟩
            · simp at h
            · rw [Option.some.injEq] at h
              exact hj (by rw [h,hi])
          · simp
        rw [Fintype.sum_option,h0]
        simp only [h1,← Finset.mul_sum]
        ring
    · have := hsm fun _ _ => 1
      simp only [mul_one] at this
      rw [this]
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      push_cast
      field_simp
      ring
    · rw [hsm fun u j => score (word e u) j M (glue (R u) fun _ => 0)]
      have hgl (u j) : score (word e u) j M (glue (R u) fun _ => 0) =
          score (word e u) j (fun y => (M y).toBlocks₁₁) (R u) := by rw [score_glue]; simp
      simp only [hgl]
      rw [div_le_iff₀ (by positivity)]
      have h := cap hden hg e (fun i => hw0 _) (fun i => by simp [word]) hD _ hM.left
      refine h.trans_eq ?_
      simp only [g]
      field_simp

lemma base (hn : 3 ≤ n) (hb : 2/3 ≤ b) (hb1 : b ≤ 23/27) :
    ∃ S h, Code (n := n) (D := Fin 3) S h b (1-2*(3*(1-b^2)/(3*(1+3*(1-b^2))))) := by
  let a := √((1-b)/2)
  let c := √((1+b)/2)
  have ha2 : a^2 = (1-b)/2 := Real.sq_sqrt (by linarith)
  have hc2 : c^2 = (1+b)/2 := Real.sq_sqrt (by linarith)
  have hs : (2*a*c)^2 = 1-b^2 := by rw [mul_pow,mul_pow,ha2,hc2]; ring
  have h1 : a*(2*a*c)+c*b = c := by linear_combination 2*c*ha2
  have h2 : a*(2*a*c)-c*b/2 = c*(1-3*b/2) := by linear_combination 2*c*ha2
  obtain ⟨S,h,H⟩ := star_code (b := b) (d := b) (s := 2*a*c) (c := c) (a := a) hn
    (by rw [hs]; ring) (by rw [ha2,hc2]; ring) (by linarith) (by rw [ha2]; linarith)
    (by rw [h1,hc2]; linarith) (by
      rw [h2,mul_pow,hc2]
      have h3 : (3*b/2-1)^2 ≤ (5/18)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      nlinarith only [mul_le_mul_of_nonneg_left h3 (show 0 ≤ 1+b by linarith),hb1])
  rw [hs] at H
  exact ⟨S,h,H⟩

/-- The star refutes the conjecture on `√(2/3) < b < 1`. -/
theorem refute (hn : 3 ≤ n) (hm : 3+2^n ≤ 2^m) (hb : 2 < 3*b^2) (hb0 : 0 < b) (hb1 : b < 1) :
    ¬ PointwiseConjectureAt n m ((1+b)/2) := by
  by_cases h : b ≤ 23/27
  · obtain ⟨S,g,H⟩ := base hn (by nlinarith only [hb,hb0]) h
    refine H.refute ?_ (by simpa using hm)
    have h1 : 0 < 1-b^2 := by nlinarith only [hb0,hb1]
    have h2 : (1-b^2)/2 < 3*(1-b^2)/(3*(1+3*(1-b^2))) := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
      nlinarith only [mul_pos h1 (show 0 < 3*b^2-2 by linarith)]
    linarith only [h2]
  · obtain ⟨S,g,H⟩ := base (b := 23/27) hn (by norm_num) le_rfl
    exact H.interval (lo := 23/27) (hi := 1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by simpa using hm) (not_le.mp h).le hb1.le hb1

end FrontierB.Star
end C24
end
