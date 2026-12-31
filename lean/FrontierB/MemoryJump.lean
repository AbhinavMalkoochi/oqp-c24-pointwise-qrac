import Frontier.Mixed
import FrontierB.RankEndpoint

/-! A third qubit breaks the conjecture at `p = (1+√(2/3))/2`. Six states on a
four-dimensional space come from two orthogonal integer vectors and a phase
rotation of order three; the constant words use two further dimensions. All
overlaps are rational. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24
namespace FrontierB.Jump
open Frontier

def ω : ℂ := ⟨-1/2,√3/2⟩
def phase (i : Fin 3) : Fin 4 → ℂ :=
  ![![1,1,1,1],![1,ω,1,star ω],![1,star ω,1,ω]] i

/-- An integer vector turned by the `i`-th phase. -/
def turn (x : Fin 4 → ℝ) (i : Fin 3) : Fin 4 → ℂ := fun a => (x a:ℂ)*phase i a

def base (s : Bool) : Fin 4 → ℝ := if s then ![9,10,0,8] else ![0,-8,9,10]
def testX : Fin 4 → ℝ := ![1,1,-5,4]
def testY : Fin 4 → ℝ := ![59,121,104,85]

lemma three : √(3:ℝ)*√3 = 3 := Real.mul_self_sqrt (by norm_num)

lemma omega_unit : star ω*ω = 1 := by
  apply Complex.ext
  · simp [ω]; linear_combination (1/4)*three
  · simp [ω]; ring

lemma turn_dot (x y : Fin 4 → ℝ) (i : Fin 3) :
    star (turn x i) ⬝ᵥ turn y i = ((∑ a, x a*y a:ℝ):ℂ) := by
  have h := omega_unit
  have h' : ω*star ω = 1 := by rw [mul_comm,h]
  simp only [dotProduct,turn,Pi.star_apply,star_mul',Complex.star_def,Complex.conj_ofReal,
    Fin.sum_univ_four]
  rw [Complex.star_def] at h h'
  fin_cases i <;> simp [phase]
  · linear_combination ((x 1:ℂ)*y 1+x 3*y 3)*h
  · linear_combination ((x 1:ℂ)*y 1+x 3*y 3)*h

/-- Squared overlap for two different phases. -/
lemma turn_cross (x y : Fin 4 → ℝ) {i j : Fin 3} (hij : i ≠ j) :
    Complex.normSq (star (turn x i) ⬝ᵥ turn y j) =
      (x 0*y 0+x 2*y 2-(x 1*y 1+x 3*y 3)/2)^2+3/4*(x 1*y 1-x 3*y 3)^2 := by
  have h2 := three
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hij
    | (simp [dotProduct,turn,phase,Fin.sum_univ_four,Complex.normSq_apply,ω]
       ring_nf
       simp only [show √(3:ℝ)^2 = 3 by rw [pow_two,h2],show √(3:ℝ)^4 = 9 by
         rw [show √(3:ℝ)^4 = (√3*√3)^2 by ring,h2]; norm_num]
       ring)

lemma overlap_sq {D : Type} [Fintype D] (v w : D → ℂ) (k l : ℝ) :
    (ray v k*ray w l).trace.re = k⁻¹*l⁻¹*Complex.normSq (star v ⬝ᵥ w) := by
  have h' : star w ⬝ᵥ v = star (star v ⬝ᵥ w) := by rw [Matrix.star_dotProduct]
  rw [ray,ray,smul_mul_smul_comm,pureV,pureV,vecMulVec_mul_vecMulVec,trace_smul,trace_vecMulVec,
    dotProduct_comm,smul_dotProduct,h',smul_eq_mul,Complex.star_def,Complex.mul_conj,
    Complex.smul_re,Complex.ofReal_re,smul_eq_mul]

def word (u : Fin 3 × Bool) : W 3 := fun j => if j=u.1 then u.2 else !u.2
lemma word_inj : Function.Injective word := by decide

def code (u : Fin 3 × Bool) : Op (Fin 4) := ray (turn (base u.2) u.1) 245
def test (j : Fin 3) : Op (Fin 4) := ray (turn testX j) 43 + ray (turn testY j) 36163

lemma code_state (u) : state (code u) := by
  refine ray_state (by norm_num) ?_
  rw [turn_dot]
  rcases u with ⟨i,_|_⟩ <;> simp [base,Fin.sum_univ_four] <;> norm_num

lemma test_projective (j) : IsProjectivePOVM (yes (test j)) := by
  have h1 : star (turn testX j) ⬝ᵥ turn testX j = ((43:ℝ):ℂ) := by
    rw [turn_dot]; congr 1; simp [testX,Fin.sum_univ_four]; norm_num
  have h2 : star (turn testY j) ⬝ᵥ turn testY j = ((36163:ℝ):ℂ) := by
    rw [turn_dot]; congr 1; simp [testY,Fin.sum_univ_four]; norm_num
  have h3 : star (turn testX j) ⬝ᵥ turn testY j = 0 := by
    rw [turn_dot,← Complex.ofReal_zero]; congr 1; simp [testX,testY,Fin.sum_univ_four]; norm_num
  have h4 : ray (turn testX j) 43 * ray (turn testY j) 36163 = 0 := ray_orth h3
  have h5 := orth_rev (ray_herm _ _) (ray_herm _ _) h4
  refine yes_projective ((ray_herm _ _).add (ray_herm _ _)) ?_
  rw [test,add_mul,mul_add,mul_add,h4,h5,ray_proj (by norm_num) h1,ray_proj (by norm_num) h2,
    add_zero,zero_add]

lemma root : √(2/3:ℝ) ≤ 7237429/8859935 := by
  rw [Real.sqrt_le_left (by norm_num)]; norm_num

lemma sharp : Sharp word code ((1+√(2/3))/2) := by
  refine ⟨code_state,fun j => ⟨yes (test j),test_projective j,fun u => ?_⟩⟩
  have hr := root
  apply yes_correct (code_state u).2
  have he : (test j*code u).trace.re = (43:ℝ)⁻¹*245⁻¹*
      Complex.normSq (star (turn testX j) ⬝ᵥ turn (base u.2) u.1) +
      (36163:ℝ)⁻¹*245⁻¹*Complex.normSq (star (turn testY j) ⬝ᵥ turn (base u.2) u.1) := by
    rw [test,add_mul,trace_add,Complex.add_re,code,overlap_sq,overlap_sq]
  rw [he]
  generalize √(2/3:ℝ) = r at hr
  rcases u with ⟨i,s⟩
  by_cases h : j=i
  · subst h
    simp only [turn_dot,Complex.normSq_ofReal,word,↓reduceIte]
    cases s <;> simp [testX,testY,base,Fin.sum_univ_four] <;> linarith only [hr]
  · simp only [turn_cross _ _ h,word,h,↓reduceIte]
    cases s <;> simp [testX,testY,base] <;> linarith only [hr]

def height : Fin 4 → ℝ := ![78/5,392/25,78/5,392/25]
/-- The dual diagonal, dominating every guessed combination. -/
def dom : Op (Fin 4) := (2/245:ℝ) • diagonal fun a => ((height a^2:ℝ):ℂ)

def diff (i : Fin 3) : Op (Fin 4) := code (i,true) - code (i,false)

lemma below (s : Bool) (i : Fin 3) :
    (diagonal (fun a => ((height a^2:ℝ):ℂ)) - pureV (turn (base s) i)).PosSemidef := by
  let H : Op (Fin 4) := diagonal fun a => (height a:ℂ)
  let z : Fin 4 → ℂ := fun a => ((height a)⁻¹:ℝ)*turn (base s) i a
  have hh : Hᴴ = H := by
    simp [H,diagonal_conjTranspose]
  have hn (a) : height a ≠ 0 := by fin_cases a <;> norm_num [height]
  have ht : (pureV z).trace.re ≤ 1 := by
    have e : (pureV z).trace.re = ∑ a, (height a)⁻¹^2*(base s a)^2*Complex.normSq (phase i a) := by
      rw [pureV,trace_vecMulVec,dotProduct,Complex.re_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [Pi.star_apply,Complex.star_def,Complex.mul_conj,Complex.ofReal_re]
      simp only [z,turn,Complex.normSq_mul,Complex.normSq_ofReal]
      ring
    have hp (a) : Complex.normSq (phase i a) = 1 := by
      have h := three
      fin_cases i <;> fin_cases a <;> simp [phase,ω,Complex.normSq_apply] <;>
        linear_combination (1/4)*h
    rw [e]
    simp only [hp,Fin.sum_univ_four]
    cases s <;> norm_num [height,base]
  have hq := (FrontierB.Endpoint.sub_state (pureV_psd z) ht).mul_mul_conjTranspose_same H
  rw [hh] at hq
  convert hq using 1
  rw [mul_sub,Matrix.mul_one,sub_mul,diagonal_mul_diagonal]
  congr 1
  · congr 1; funext a; push_cast; ring
  · ext a b
    have ha : (height a:ℂ) ≠ 0 := by exact_mod_cast hn a
    have hb : (height b:ℂ) ≠ 0 := by exact_mod_cast hn b
    simp only [H,mul_diagonal,diagonal_mul,pureV,vecMulVec_apply,Pi.star_apply,z,star_mul',
      Complex.star_def,Complex.conj_ofReal]
    push_cast
    field_simp

lemma dom_diff (s : Bool) (i : Fin 3) : (dom - (2*sgn s) • diff i).PosSemidef := by
  have h := ((below (!s) i).add (pureV_psd (turn (base s) i))).smul
    (show (0:ℝ) ≤ 2/245 by norm_num)
  convert h using 1
  unfold dom diff code ray
  cases s <;> simp only [Bool.not_true,Bool.not_false,sgn_true,sgn_false] <;> module

lemma total : ∑ i, diff i =
    (3/245:ℝ) • diagonal (fun a => (((![81,36,-81,-36]:Fin 4 → ℝ) a:ℝ):ℂ)) := by
  have h := three
  have h1 : ω*star ω = 1 := by rw [mul_comm,omega_unit]
  have h2 : star ω = -1-ω := by
    apply Complex.ext
    · simp [ω]; norm_num
    · simp [ω]
  have h3 : ω*ω = -1-ω := by
    rw [h2] at h1
    linear_combination -h1
  ext a b
  simp only [diff,code,ray,pureV,Fin.sum_univ_three,Matrix.add_apply,Matrix.sub_apply,
    Matrix.smul_apply,vecMulVec_apply,Pi.star_apply,turn,star_mul',Complex.real_smul,
    Complex.star_def,Complex.conj_ofReal]
  rw [Complex.star_def] at h2
  fin_cases a <;> fin_cases b <;>
    simp [phase,base,h2] <;> ring_nf <;>
    simp only [show ω^2 = -1-ω by rw [pow_two,h3]] <;> ring

lemma dom_total (s : Bool) : (dom - (2*sgn s) • ∑ i, diff i).PosSemidef := by
  rw [total]
  have h : dom - (2*sgn s) • ((3/245:ℝ) •
      diagonal (fun a => (((![81,36,-81,-36]:Fin 4 → ℝ) a:ℝ):ℂ))) =
      diagonal (fun a => ((2/245*height a^2-2*sgn s*(3/245)*
        (![81,36,-81,-36]:Fin 4 → ℝ) a:ℝ):ℂ)) := by
    ext a b
    by_cases hab : a=b
    · subst hab
      simp [dom]
      ring
    · simp [dom,hab]
  rw [h]
  refine PosSemidef.diagonal fun a => ?_
  change (0:ℂ) ≤ ((_:ℝ):ℂ)
  have : (0:ℝ) ≤ 2/245*height a^2-2*sgn s*(3/245)*(![81,36,-81,-36]:Fin 4 → ℝ) a := by
    fin_cases a <;> cases s <;> norm_num [height]
  exact_mod_cast this

/-- The operator collected by a guessed word. -/
def guess (y : W 3) : Op (Fin 4) := ∑ i, (∑ j, if j=i then 0 else sgn (y j)) • diff i

lemma guess_le (y : W 3) : (dom - guess y).PosSemidef := by
  have ht (s) := dom_total s
  have hd (s i) := dom_diff s i
  have h (y0 y1 y2 : Bool) (hy : y = ![y0,y1,y2]) : (dom - guess y).PosSemidef := by
    subst hy
    simp only [Fin.sum_univ_three] at ht
    cases y0 <;> cases y1 <;> cases y2
    · convert ht false using 2; simp [guess,Fin.sum_univ_three]; module
    · convert hd false 2 using 2; simp [guess,Fin.sum_univ_three]; module
    · convert hd false 1 using 2; simp [guess,Fin.sum_univ_three]; module
    · convert hd true 0 using 2; simp [guess,Fin.sum_univ_three]; module
    · convert hd false 0 using 2; simp [guess,Fin.sum_univ_three]; module
    · convert hd true 1 using 2; simp [guess,Fin.sum_univ_three]; module
    · convert hd true 2 using 2; simp [guess,Fin.sum_univ_three]; module
    · convert ht true using 2; simp [guess,Fin.sum_univ_three]; module
  exact h (y 0) (y 1) (y 2) (by funext i; fin_cases i <;> rfl)

lemma bound (M : Test (W 3) (Fin 4)) (hM : IsPOVM M) :
    ∃ u i, score (word u) i M (code u) ≤ 6659/10000 := by
  by_contra! bad
  have h1 : ∑ u : Fin 3 × Bool, ∑ j : Fin 3, (if j=u.1 then 0 else (6659/10000:ℝ)) <
      ∑ u : Fin 3 × Bool, ∑ j, (if j=u.1 then 0 else score (word u) j M (code u)) := by
    refine sum_lt_sum_of_nonempty univ_nonempty fun u _ => ?_
    refine sum_lt_sum (fun j _ => by split; exacts [le_rfl,(bad u j).le]) ?_
    obtain ⟨j,hj⟩ := exists_ne u.1
    exact ⟨j,mem_univ _,by simp only [hj,↓reduceIte]; exact bad u j⟩
  have h2 : ∑ u : Fin 3 × Bool, ∑ j, (if j=u.1 then 0 else score (word u) j M (code u)) =
      ∑ y, (M y*guess y).trace.re := by
    have hl (i j : Fin 3) (hj : j ≠ i) : score (word (i,true)) j M (code (i,true)) +
        score (word (i,false)) j M (code (i,false)) = ∑ y, sgn (y j)*(M y*diff i).trace.re := by
      simp only [score,word,hj,↓reduceIte,Bool.not_true,Bool.not_false,sgn_true,sgn_false,ev_sum,
        diff,mul_sub,trace_sub,Complex.sub_re,sum_sub_distrib]
      ring
    have hg (y) : (M y*guess y).trace.re =
        ∑ i, ∑ j, if j=i then 0 else sgn (y j)*(M y*diff i).trace.re := by
      simp only [guess,Finset.mul_sum,Matrix.mul_smul,trace_sum,trace_smul,Complex.re_sum,
        Complex.smul_re,smul_eq_mul,Finset.sum_mul,ite_mul,zero_mul]
    simp only [hg]
    rw [Fintype.sum_prod_type,sum_comm (s := univ (α := W 3))]
    refine sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool,← sum_add_distrib,sum_comm (s := univ (α := W 3))]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : j=i
    · simp [hj]
    · simp only [hj,↓reduceIte]; exact hl i j hj
  have h3 : ∑ y, (M y*guess y).trace.re ≤ dom.trace.re := by
    have h (y) : (M y*guess y).trace.re ≤ (M y*dom).trace.re := by
      have h := trace_mul_nonneg (hM.posSemidef y) (guess_le y)
      rw [mul_sub,trace_sub,Complex.sub_re] at h
      linarith only [h]
    refine (sum_le_sum fun y _ => h y).trans_eq ?_
    rw [← Complex.re_sum,← trace_sum,← Finset.sum_mul,hM.sum_eq_one,Matrix.one_mul]
  have h4 : dom.trace.re < 12*(6659/10000) := by
    simp [dom,trace,Fin.sum_univ_four,height]
    norm_num
  rw [h2] at h1
  simp [Fintype.sum_prod_type,Fin.sum_univ_three] at h1
  linarith only [h1,h3,h4]

end FrontierB.Jump
open FrontierB.Jump

theorem pure_projective_3_3_jump :
    ∃ ρ : W 3 → Op (W 3), IsProjectivePureQRAC 3 3 ((1+√(2/3))/2) ρ ∧
      ∀ Q, IsPOVM Q → ∃ x i, (3341/20000:ℝ) ≤ bitError Q ρ x i := by
  have hp : (1+√(2/3:ℝ))/2 ≤ 1 := by linarith only [root]
  obtain ⟨ρ,hρ,hQ⟩ := Frontier.complete (m := 3) ⟨sharp,bound⟩ word_inj hp (by decide)
  exact ⟨ρ,hρ,fun Q h => by
    obtain ⟨x,i,hi⟩ := hQ Q h
    exact ⟨x,i,le_of_eq_of_le (by norm_num) hi⟩⟩

theorem not_purePointwiseConjectureAt_3_3_jump :
    ¬ PurePointwiseConjectureAt 3 3 ((1+√(2/3))/2) := by
  obtain ⟨_,h,hQ⟩ := pure_projective_3_3_jump
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2/3 by norm_num)
  exact Frontier.refutePure h hQ (by linarith only [hs])

/-- At one success probability the conjecture holds with two qubits and fails with
three, for pure and for mixed codes. -/
theorem memory_jump_3 :
    (PointwiseConjectureAt 3 2 ((1+√(2/3))/2) ∧ PurePointwiseConjectureAt 3 2 ((1+√(2/3))/2)) ∧
      ¬ PointwiseConjectureAt 3 3 ((1+√(2/3))/2) ∧
      ¬ PurePointwiseConjectureAt 3 3 ((1+√(2/3))/2) :=
  ⟨⟨pointwiseConjectureAt_3_2_endpoint,purePointwiseConjectureAt_3_2_endpoint⟩,
    fun h => not_purePointwiseConjectureAt_3_3_jump h.pure,not_purePointwiseConjectureAt_3_3_jump⟩

end C24
end
