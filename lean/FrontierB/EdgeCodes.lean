import FrontierB.Edge
import Frontier.FourDual

/-! Matched edges in three and four bits. The quantum block is one qubit for three
bits, and one qubit on each of the eight facets of the cube for four bits. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24
namespace FrontierB.EdgeCodes
open Frontier Band
variable {m : ℕ} {b σ k : ℝ}

lemma pauli_half (v : Fin 3 → ℝ) (i : Fin 3) :
    ev (proj pauli i) ((1/2:ℝ) • bloch pauli v) sgn = v i := by
  rw [ev_smul,ev,proj_pay,pauli_clifford.bloch_moment]
  norm_num
  ring

lemma half_density {v : Fin 3 → ℝ} (h : ∑ i, v i^2 ≤ 1) :
    density ((1/2:ℝ) • bloch pauli v) := by
  refine ⟨(bloch_posSemidef pauli_clifford h).smul (by norm_num),?_⟩
  rw [trace_smul,trace_bloch pauli_clifford,Complex.real_smul]
  norm_num

/-! ### Three bits -/

/-- Sign `s` at `j`, a set bit after it and a zero bit before it. -/
def cyc (u : Fin 3 × Bool) : W 3 := fun i => if i=u.1 then u.2 else decide (i=u.1+1)
lemma cyc_inj : Function.Injective cyc := by decide
def cycAxis (k σ : ℝ) (u : Fin 3 × Bool) (i : Fin 3) : ℝ :=
  σ*(sgn (cyc u i)*(if i=u.1 then k else 1/2))
def qubit (k σ : ℝ) (u : Fin 3 × Bool) : Op (Fin 2) := (1/2:ℝ) • bloch pauli (cycAxis k σ u)

lemma sum_cyc (hk : 2*k^2 = 1) (hs : σ^2 ≤ 1) (u : Fin 3 × Bool) : ∑ i, cycAxis k σ u i^2 ≤ 1 := by
  have e : ∑ i, cycAxis k σ u i^2 = σ^2 := by
    obtain ⟨j,s⟩ := u
    simp only [cycAxis,mul_pow,sgn_sq,one_mul]
    fin_cases j <;> simp [Fin.sum_univ_three] <;> linear_combination σ^2/2*hk
  rw [e]; exact hs

lemma three_code (hk0 : 0 ≤ k) (hk : 2*k^2 = 1) (hs : 0 ≤ σ) (hs1 : σ ≤ 1) {v t : ℝ} (hv : 0 ≤ v)
    (hv' : v ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) (hb : b ≤ 1) (h1 : b ≤ v*(σ*k)+(1-v)*t)
    (h2 : b ≤ v*(σ/2)+(1-v)) :
    ∃ S h, Code (n := 3) (D := Fin 2) S h b (v*(σ*k*√3/3)+(1-v)*t) := by
  refine edge cyc_inj (d := Prod.fst) (f := fun u => (u.1,!u.2)) (fun u => by simp)
    (fun _ => rfl) (fun u => by simp [cyc]) (fun u i hi => by simp [cyc,hi])
    (R := qubit k σ) (fun u => half_density (sum_cyc hk (by nlinarith only [hs,hs1]) u))
    (q := σ*k) (r := σ/2) (fun i => ⟨_,(pauli_clifford.proj_pvm i).1,fun u => ?_⟩)
    (fun M hM => ?_) hv hv' ht ht' hb h1 h2
  · rw [qubit,pauli_half,cycAxis]
    have h := sgn_mul_self (cyc u i)
    split <;> apply le_of_eq
    · linear_combination -σ*k*h
    · linear_combination -σ/2*h
  · have hp (j : Fin 3) : ∑ s, score (cyc (j,s)) j M (qubit k σ (j,s)) =
        σ*k*ev M (pauli j) (fun y => sgn (y j)) := by
      have e : qubit k σ (j,false)-qubit k σ (j,true) = (σ*k) • pauli j := by
        rw [qubit,qubit,← smul_sub,bloch,bloch,add_sub_add_left_eq_sub,← sum_sub_distrib,
          sum_eq_single j]
        · simp only [cycAxis,cyc,↓reduceIte,sgn_true,sgn_false]
          module
        · intro i _ hi
          simp [cycAxis,cyc,hi]
        · simp
      rw [← ev_smul,← e,Fintype.sum_bool,score,score]
      simp only [cyc,↓reduceIte,sgn_true,sgn_false,ev,Matrix.mul_sub,trace_sub,Complex.sub_re]
      ring
    rw [Fintype.sum_prod_type]
    simp only [hp,← Finset.mul_sum]
    have h := cliff_bound pauli_clifford hM id
    simp only [id_eq,Nat.cast_ofNat,Fintype.card_fin] at h
    have h' := mul_le_mul_of_nonneg_left h (mul_nonneg hs hk0)
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    push_cast
    linarith only [h']

lemma root_half : ∃ k : ℝ, 7/10 < k ∧ k < 3/4 ∧ 2*k^2 = 1 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 1/2 by norm_num)
  have h0 := Real.sqrt_nonneg (1/2:ℝ)
  exact ⟨√(1/2),by nlinarith only [h,h0],by nlinarith only [h,h0],by linarith only [h]⟩

lemma root_three : (1.732:ℝ) < √3 ∧ √(3:ℝ) < 1.7321 :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num),(Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

lemma low_cap (hb : 0 < b) (h : 1 < 3*b^2) : b*√3/3 < b^2 := by
  have h3 := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have h1 : √3 < 3*b := (Real.sqrt_lt' (by positivity)).mpr (by linarith only [h])
  nlinarith only [mul_lt_mul_of_pos_left h1 hb]

/-- The matched edges cover the range from the universal threshold up to `0.597`. -/
theorem three (hm : 2+2^3 ≤ 2^m) (hb0 : 0 < b) (h3 : 1 < 3*b^2) (hb : b ≤ 0.597) :
    ¬ PointwiseConjectureAt 3 m ((1+b)/2) := by
  obtain ⟨k,k0,k1,hk⟩ := root_half
  have hd : Fintype.card (Fin 2)+2^3 ≤ 2^m := by simpa using hm
  have hb2 : 1/2 < b := by nlinarith only [hb0,h3]
  by_cases h : b*(1+k) ≤ 1
  · have hv : 0 < 1/2+k := by linarith
    obtain ⟨S,g,H⟩ := three_code (b := b) (σ := b*(1+k)) (v := 1/(1/2+k)) (t := 0)
      (by linarith) hk (by positivity) h (by positivity) ((div_le_one hv).mpr (by linarith))
      le_rfl zero_le_one (by linarith) (by
        apply le_of_eq
        field_simp
        linear_combination -b*hk) (by
        rw [one_div,← sub_nonneg]
        have e : (1/2+k)⁻¹*(b*(1+k)/2)+(1-(1/2+k)⁻¹)-b =
            (1/2+k)⁻¹*((k-1/2)-b*k/2) := by field_simp; ring
        rw [e]
        refine mul_nonneg (by positivity) (nonneg_of_mul_nonneg_right (a := 1+k) ?_ (by linarith))
        have e' : (1+k)*(k-1/2-b*k/2) = k/2*(1-b*(1+k)) := by linear_combination hk/2
        rw [e']
        exact mul_nonneg (by linarith) (by linarith))
    refine H.refute ?_ hd
    have e : 1/(1/2+k)*(b*(1+k)*k*√3/3)+(1-1/(1/2+k))*0 = b*√3/3 := by
      field_simp
      linear_combination b*√3*hk
    rw [e]
    exact low_cap hb0 h3
  · have h' := not_le.mp h
    have hw : 0 < 1-2*(1-b) := by linarith
    have hbk : b*(2*k^2) = b := by rw [hk,mul_one]
    obtain ⟨S,g,H⟩ := three_code (b := b) (σ := 1) (v := 2*(1-b))
      (t := (b-2*(1-b)*k)/(1-2*(1-b))) (by linarith) hk zero_le_one le_rfl (by linarith)
      (by linarith) (div_nonneg (by
        nlinarith only [mul_lt_mul_of_pos_left h' (show 0 < 2*k by linarith),hbk]) hw.le)
      ((div_le_one hw).mpr (by nlinarith only [hb,k0])) (by linarith)
      (by rw [mul_div_cancel₀ _ hw.ne']; linarith) (by linarith)
    refine H.refute ?_ hd
    rw [mul_div_cancel₀ _ hw.ne']
    have h4 : b < 2*k*(1-√3/3) := by
      have := root_three
      have h5 : (0.70710:ℝ) < k := by nlinarith only [hk,k0]
      nlinarith only [this.1,this.2,h5,hb]
    nlinarith only [mul_lt_mul_of_pos_left h4 (show 0 < 1-b by linarith)]

/-! ### Four bits -/
open Frontier.Four

def facetAxis (k σ : ℝ) (u : X) (l : Four.J) (i : Fin 3) : ℝ :=
  σ*(if i=axis l u.1.1 then sgn u.2*k else sgn (mark u.1 (l.succAbove i))/2)
def facetPiece (k σ : ℝ) (u : X) (l : Four.J) : Op Face :=
  liftR (tag (l,mark u.1 l)) ((1/2:ℝ) • bloch pauli (facetAxis k σ u l))
def facet (k σ : ℝ) (u : X) : Op Face := (1/3:ℝ) • ∑ l ∈ univ.erase u.1.1, facetPiece k σ u l

lemma sum_facet (hk : 2*k^2 = 1) (hs : σ^2 ≤ 1) (u : X) (l : Four.J) :
    ∑ i, facetAxis k σ u l i^2 ≤ 1 := by
  have e : ∑ i, facetAxis k σ u l i^2 = σ^2 := by
    have h (i : Fin 3) : facetAxis k σ u l i^2 =
        σ^2*(1/4)+(if i=axis l u.1.1 then σ^2*(1/4) else 0) := by
      unfold facetAxis
      split
      · rw [mul_pow,mul_pow,sgn_sq]; linear_combination σ^2/2*hk
      · rw [mul_pow,div_pow,sgn_sq]; ring
    simp only [h,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,sum_ite_eq',mem_univ,
      ite_true,nsmul_eq_mul]
    push_cast
    ring
  rw [e]; exact hs

lemma facet_den (hk : 2*k^2 = 1) (hs : σ^2 ≤ 1) (u : X) : density (facet k σ u) := by
  have hp (l : Four.J) : density (facetPiece k σ u l) := (half_density (sum_facet hk hs u l)).lift (tag_iso _)
  refine ⟨(posSemidef_sum _ fun l _ => (hp l).1).smul (by norm_num),?_⟩
  rw [facet,trace_smul,trace_sum]
  simp only [fun l => (hp l).2,sum_const,card_erase_of_mem (mem_univ _),card_univ,
    Fintype.card_fin,nsmul_eq_mul,Complex.real_smul]
  norm_num [Four.J]

lemma succ_axis : ∀ l i : Four.J, i ≠ l → l.succAbove (axis l i) = i := by decide

lemma facetPiece_ev (hk : 2*k^2 = 1) (hs : σ^2 ≤ 1) (u : X) (l i : Four.J) (hl : l ≠ u.1.1) :
    sgn (word u i)*ev (flags (faceTest i)) (facetPiece k σ u l) sgn =
      if i=u.1.1 then σ*k else if l=i then 1 else σ/2 := by
  rw [facetPiece,flags_ev,faceTest]
  by_cases hi : i=u.1.1
  · subst i
    simp only [Ne.symm hl,↓reduceIte,pauli_half,facetAxis,word]
    linear_combination σ*k*sgn_mul_self u.2
  rw [Four.other u i hi]
  by_cases hh : i=l
  · subst i
    simp only [↓reduceIte,det_ev (half_density (sum_facet hk hs u l)).2,hl,sgn_mul_self]
  have hh' : axis l i ≠ axis l u.1.1 := fun he => hi (axis_inj l _ _ hh hl.symm he)
  simp only [hh,Ne.symm hh,hi,↓reduceIte,pauli_half,facetAxis,hh',succ_axis l i hh]
  linear_combination σ/2*sgn_mul_self (mark u.1 i)

lemma facet_sep (hk : 2*k^2 = 1) (hs : σ^2 ≤ 1) (u : X) (i : Four.J) :
    sgn (word u i)*ev (flags (faceTest i)) (facet k σ u) sgn =
      if i=u.1.1 then σ*k else (1+σ)/3 := by
  have he : sgn (word u i)*ev (flags (faceTest i)) (facet k σ u) sgn =
      1/3*∑ l ∈ univ.erase u.1.1, (if i=u.1.1 then σ*k else if l=i then 1 else σ/2) := by
    rw [facet,ev_smul,mul_left_comm]
    congr 1
    unfold ev
    rw [Finset.mul_sum,trace_sum,Complex.re_sum,Finset.mul_sum]
    exact sum_congr rfl fun l hl => facetPiece_ev hk hs u l i (mem_erase.mp hl).1
  rw [he]
  by_cases h : i=u.1.1
  · simp [h,Four.J]
  · have e (l : Four.J) : (if l=i then (1:ℝ) else σ/2) = σ/2+(if l=i then 1-σ/2 else 0) := by
      split <;> ring
    simp only [h,↓reduceIte,e,sum_add_distrib,sum_const,card_erase_of_mem (mem_univ _),card_univ,
      Fintype.card_fin,nsmul_eq_mul,sum_ite_eq',mem_erase,ne_eq,not_false_eq_true,mem_univ,and_self]
    norm_num [Four.J]
    ring

lemma facet_diff (e : F) : facet k σ (e,false)-facet k σ (e,true) =
    (σ*k) • (face (e,false)-face (e,true)) := by
  have h (l : Four.J) : facetPiece k σ (e,false) l-facetPiece k σ (e,true) l =
      (σ*k) • (piece (e,false) l-piece (e,true) l) := by
    have h1 : (1/2:ℝ) • bloch pauli (facetAxis k σ (e,false) l) -
        (1/2:ℝ) • bloch pauli (facetAxis k σ (e,true) l) = (σ*k) • pauli (axis l e.1) := by
      rw [← smul_sub,bloch,bloch,add_sub_add_left_eq_sub,← sum_sub_distrib,
        sum_eq_single (axis l e.1)]
      · simp only [facetAxis,↓reduceIte,sgn_true,sgn_false]
        module
      · intro i _ hi
        simp [facetAxis,hi]
      · simp
    have h2 : proj pauli (axis l e.1) false-proj pauli (axis l e.1) true = pauli (axis l e.1) := by
      simp only [proj,sgn_false,sgn_true]; module
    simp only [facetPiece,piece,liftR]
    rw [← Matrix.sub_mul,← Matrix.mul_sub,h1,← Matrix.sub_mul,← Matrix.mul_sub,h2,
      Matrix.mul_smul,Matrix.smul_mul]
  simp only [facet,face,← smul_sub,← sum_sub_distrib,h,← Finset.smul_sum]
  module

lemma facet_cap (hs : 0 ≤ σ) (hk0 : 0 ≤ k) (M : Test (W 4) Face) (hM : IsPOVM M) :
    ∑ u, score (word u) u.1.1 M (facet k σ u) ≤ 16*(σ*k*√3/3) := by
  have hp (R : X → Op Face) (e : F) : ∑ s, score (word (e,s)) e.1 M (R (e,s)) =
      ev M (R (e,false)-R (e,true)) (fun y => sgn (y e.1)) := by
    rw [Fintype.sum_bool,score,score]
    simp only [word,↓reduceIte,sgn_true,sgn_false,ev,Matrix.mul_sub,trace_sub,Complex.sub_re]
    ring
  have h := face_cap M hM
  rw [Fintype.sum_prod_type] at h ⊢
  simp only [hp,facet_diff,ev_smul,← Finset.mul_sum] at h ⊢
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg hs hk0)]

lemma four_code (hk0 : 0 ≤ k) (hk : 2*k^2 = 1) (hs : 0 ≤ σ) (hs1 : σ ≤ 1) {v t : ℝ} (hv : 0 ≤ v)
    (hv' : v ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) (hb : b ≤ 1) (h1 : b ≤ v*(σ*k)+(1-v)*t)
    (h2 : b ≤ v*((1+σ)/3)+(1-v)) :
    ∃ S h, Code (n := 4) (D := Face) S h b (v*(σ*k*√3/3)+(1-v)*t) := by
  have hs2 : σ^2 ≤ 1 := by nlinarith only [hs,hs1]
  refine edge (I := X) Four.inj (d := fun u => u.1.1) (f := fun u => (u.1,!u.2))
    (fun u => by simp) (fun _ => rfl) (fun u => by simp [word]) (fun u i hi => by simp [word,hi])
    (R := facet k σ) (facet_den hk hs2) (q := σ*k) (r := (1+σ)/3)
    (fun i => ⟨_,(face_pvm i).1,fun u => (facet_sep hk hs2 u i).ge⟩)
    (fun M hM => ?_) hv hv' ht ht' hb h1 h2
  have h := facet_cap hs hk0 M hM
  simpa [X,F,Four.J] using h

/-- The facet code covers `1/√3 < b ≤ 0.89`. -/
theorem four (hm : 16+2^4 ≤ 2^m) (hb0 : 0 < b) (h3 : 1 < 3*b^2) (hb : b ≤ 0.89) :
    ¬ PointwiseConjectureAt 4 m ((1+b)/2) := by
  obtain ⟨k,k0,k1,hk⟩ := root_half
  have hd : Fintype.card Face+2^4 ≤ 2^m := by simpa [Face,F,Four.J] using hm
  by_cases h : b*(3*k+1) ≤ 3*k
  · have hv : 0 < 3*k+1 := by linarith
    have hk' : 0 < 3*k := by linarith
    obtain ⟨S,g,H⟩ := four_code (b := b) (σ := b*(3*k+1)/(3*k)) (v := 3/(3*k+1)) (t := 0)
      (by linarith) hk (by positivity) ((div_le_one hk').mpr h) (by positivity)
      ((div_le_one hv).mpr (by linarith)) le_rfl zero_le_one (by linarith)
      (by apply le_of_eq; field_simp; ring) (by
        rw [← sub_nonneg]
        have e : 3/(3*k+1)*((1+b*(3*k+1)/(3*k))/3)+(1-3/(3*k+1))-b =
            (3*k-b*(3*k+1))*(3*k-1)/(3*k*(3*k+1)) := by field_simp; ring
        rw [e]
        exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity))
    refine H.refute ?_ hd
    have e : 3/(3*k+1)*(b*(3*k+1)/(3*k)*k*√3/3)+(1-3/(3*k+1))*0 = b*√3/3 := by
      field_simp
      ring
    rw [e]
    exact low_cap hb0 h3
  · have h' := not_le.mp h
    have hb2 : 2/3 < b := by nlinarith only [h',k0]
    have hw : 0 < 1-3*(1-b) := by linarith
    obtain ⟨S,g,H⟩ := four_code (b := b) (σ := 1) (v := 3*(1-b))
      (t := (b-3*(1-b)*k)/(1-3*(1-b))) (by linarith) hk zero_le_one le_rfl (by linarith)
      (by linarith) (div_nonneg (by linarith) hw.le)
      ((div_le_one hw).mpr (by nlinarith only [hb,k0])) (by linarith)
      (by rw [mul_div_cancel₀ _ hw.ne']; linarith) (by linarith)
    refine H.refute ?_ hd
    rw [mul_div_cancel₀ _ hw.ne']
    have h4 : b < 3*k*(1-√3/3) := by
      have := root_three
      have h5 : (0.70710:ℝ) < k := by nlinarith only [hk,k0]
      nlinarith only [this.1,this.2,h5,hb]
    nlinarith only [mul_lt_mul_of_pos_left h4 (show 0 < 1-b by linarith)]

end FrontierB.EdgeCodes
end C24
end
