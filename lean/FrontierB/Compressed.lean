import Frontier.Mixed
import FrontierB.TableData

/-! Compressed pure projective codes with one classical bit fewer than the
number of encoded bits. Four words `0`, `e₁`, `e₂`, `e₃` form a star of
integer vectors whose dual is a sum of squares; the other words only have to be
separately decodable. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24
namespace FrontierB.Table
open Frontier
variable {D E I J : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  {n m : ℕ} {p b g : ℝ}

/-- If the three leaves dominate `g` times the centre, some error is at least
`g/(3(1+g))`. -/
lemma star_bound {x : I → W n} {R : I → Op D} (hd : ∀ u, density (R u)) (hg : 0 ≤ g)
    (e : Fin 3 → Fin n) (z : I) (l : Fin 3 → I) (hz : ∀ i, x z (e i) = false)
    (hl : ∀ i, x (l i) (e i) = true) (hs : (∑ i, R (l i) - g • R z).PosSemidef)
    (M : Test (W n) D) (hM : IsPOVM M) :
    ∃ u i, score (x u) i M (R u) ≤ 1-2*(g/(3*(1+g))) := by
  by_contra! bad
  have h1 : 3*(1+g)*(1-2*(g/(3*(1+g)))) = 3*(1+g)-2*g := by field_simp
  have h2 : 3*(1+g)*(1-2*(g/(3*(1+g)))) <
      g*(∑ i, score (x z) (e i) M (R z)) + ∑ i, score (x (l i)) (e i) M (R (l i)) := by
    have ha : ∑ _i : Fin 3, (1-2*(g/(3*(1+g)))) < ∑ i, score (x (l i)) (e i) M (R (l i)) :=
      sum_lt_sum_of_nonempty univ_nonempty fun i _ => bad (l i) (e i)
    have hb : ∑ _i : Fin 3, (1-2*(g/(3*(1+g)))) ≤ ∑ i, score (x z) (e i) M (R z) :=
      sum_le_sum fun i _ => (bad z (e i)).le
    have hb' := mul_le_mul_of_nonneg_left hb hg
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at ha hb'
    linarith only [ha,hb']
  let t (y : W n) := (M y*R z).trace.re
  let s (i : Fin 3) (y : W n) := (M y*R (l i)).trace.re
  have ht (y) : 0 ≤ t y := trace_mul_nonneg (hM.posSemidef y) (hd z).1
  have hs0 (i y) : 0 ≤ s i y := trace_mul_nonneg (hM.posSemidef y) (hd (l i)).1
  have ht1 : ∑ y, t y = 1 := sum_trace_mul hM.sum_eq_one (hd z).2
  have hs1 (i) : ∑ y, s i y = 1 := sum_trace_mul hM.sum_eq_one (hd (l i)).2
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
      g*(∑ i, score (x z) (e i) M (R z)) + ∑ i, score (x (l i)) (e i) M (R (l i)) := by
    have f1 (i) : score (x z) (e i) M (R z) = ∑ y, sgn (y (e i))*t y := by
      rw [score,hz,sgn_false,one_mul,ev_sum]
    have f2 (i) : score (x (l i)) (e i) M (R (l i)) = -∑ y, sgn (y (e i))*s i y := by
      rw [score,hl,sgn_true,neg_one_mul,ev_sum]
    simp only [f1,f2,sum_neg_distrib]
    rw [sum_sub_distrib,← Finset.mul_sum,sum_comm,sum_comm (f := fun y i => sgn (y (e i))*s i y)]
    ring
  have e2 : ∑ y, (3*(g*t y) + ∑ i, s i y - 2*(g*t y)) = 3*(1+g)-2*g := by
    rw [sum_sub_distrib,sum_add_distrib,sum_comm]
    simp only [← Finset.mul_sum,ht1,hs1,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    ring
  rw [e1,e2] at hsum
  linarith only [h1,h2,hsum]

omit [Fintype D] [DecidableEq D] in
/-- Equal-norm vectors with sum `r u` dominate `u`. -/
lemma star_dual {v : Fin 3 → D → ℂ} {u : D → ℂ} {r k K : ℝ} (hk : 0 < k) (hK : 0 < K)
    (h : ∑ i, v i = (r:ℂ) • u) :
    (∑ i, ray (v i) K - (r^2*k/(3*K)) • ray u k).PosSemidef := by
  have hd (i j : Fin 3) := pureV_psd (v i-v j)
  have hs := ((hd 0 1).add ((hd 0 2).add (hd 1 2))).smul (show 0 ≤ (3*K)⁻¹ by positivity)
  convert hs using 1
  have hu : pureV ((r:ℂ) • u) = r^2 • pureV u := by
    ext a c
    simp [pureV,vecMulVec_apply,Complex.real_smul]
    ring
  have hr : (r^2*k/(3*K)) • ray u k = (3*K)⁻¹ • pureV (∑ i, v i) := by
    rw [h,hu,ray,smul_smul,smul_smul]
    congr 1
    field_simp
  rw [hr]
  ext a c
  simp only [ray,Fin.sum_univ_three,pureV,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,
    vecMulVec_apply,Pi.star_apply,Pi.add_apply,Pi.sub_apply,star_add,star_sub,Complex.real_smul]
  push_cast
  field_simp
  ring

/-- Two disjoint label sets on orthogonal spaces. -/
lemma sharp_sum {x : I → W n} {y : J → W n} {R : I → Op D} {S : J → Op E}
    (h : Sharp x R p) (f : Sharp y S p) :
    Sharp (Sum.elim x y) (Sum.elim (fun u => liftR (inc Sum.inl) (R u))
      (fun u => liftR (inc Sum.inr) (S u))) p := by
  have ha : (inc (Sum.inl : D → D ⊕ E))ᴴ * inc (Sum.inl : D → D ⊕ E) = 1 := inc_iso Sum.inl_injective
  have hb : (inc (Sum.inr : E → D ⊕ E))ᴴ * inc (Sum.inr : E → D ⊕ E) = 1 := inc_iso Sum.inr_injective
  refine ⟨?_,fun i => ?_⟩
  · rintro (u|u)
    · exact (h.norm _).lift ha
    · exact (f.norm _).lift hb
  · obtain ⟨M,hM,hm⟩ := h.sep i
    obtain ⟨N,hN,hn⟩ := f.sep i
    refine ⟨joinM M N,hM.joinM hN,?_⟩
    rintro (u|u)
    · simp only [Sum.elim_inl]
      rw [pull_prob]
      have hleft : pull (inc Sum.inl) (joinM M N) = M := by funext t; rw [pull,inc_pull]; rfl
      rw [hleft]
      exact hm u
    · simp only [Sum.elim_inr]
      rw [pull_prob]
      have hright : pull (inc Sum.inr) (joinM M N) = N := by funext t; rw [pull,inc_pull]; rfl
      rw [hright]
      exact hn u

lemma hard_sum {x : I → W n} {y : J → W n} {R : I → Op D} {S : J → Op E}
    (h : Hard x R p b) (f : Sharp y S p) :
    Hard (Sum.elim x y) (Sum.elim (fun u => liftR (inc Sum.inl) (R u))
      (fun u => liftR (inc Sum.inr) (S u))) p b := by
  refine ⟨sharp_sum h.toSharp f,fun M hM => ?_⟩
  obtain ⟨u,i,hi⟩ := h.bound _ (hM.pull (inc_iso Sum.inl_injective))
  exact ⟨.inl u,i,by simp only [Sum.elim_inl]; rw [score_lift]; exact hi⟩

/-- A code listing every word once, placed on qubits. -/
lemma place_code [Fintype I] {x : I → W n} {R : I → Op D} {err : ℝ} (h : Hard x R p (1-2*err))
    (hx : Function.Injective x) (hc : Fintype.card I = 2^n) (hD : Fintype.card D ≤ 2^m) :
    ∃ ρ : W n → Op (W m), IsProjectivePureQRAC n m p ρ ∧
      ∀ Q, IsPOVM Q → ∃ u i, err ≤ bitError Q ρ u i := by
  let e := Equiv.ofBijective x
    ((Fintype.bijective_iff_injective_and_card x).mpr ⟨hx,by simp [hc,W]⟩)
  have he (y) : x (e.symm y) = y := e.apply_symm_apply y
  have hh : Hard id (fun y => R (e.symm y)) p (1-2*err) := by
    refine ⟨⟨fun y => h.norm _,fun i => ?_⟩,fun M hM => ?_⟩
    · obtain ⟨M,hM,hm⟩ := h.sep i
      exact ⟨M,hM,fun y => by simpa only [he,id_eq] using hm (e.symm y)⟩
    · obtain ⟨u,i,hi⟩ := h.bound M hM
      refine ⟨x u,i,?_⟩
      rwa [id_eq,show e.symm (x u) = u from e.symm_apply_apply u]
  obtain ⟨ρ,hρ,hQ⟩ := hh.fit hD
  refine ⟨ρ,hρ,fun Q h => ?_⟩
  obtain ⟨u,i,hi⟩ := hQ Q h
  exact ⟨u,i,by linarith only [hi]⟩

/-- A table whose first four rows are the star `(1,1,1)`, `(A,-1,-1)`, … -/
lemma table_hard {num den : ℤ} {n d N : ℕ} {rows : List (List ℤ)} {words : List ℕ}
    {tests : List Reader} {err : ℝ} (hd : 0 < den) (hn : 3 ≤ n) (hN : 4 ≤ N) (A : ℤ)
    (hp : (num/den:ℝ) = p) (hb : err ≤ ((A-2)^2/(A^2+2):ℝ)/(3*(1+(A-2)^2/(A^2+2))))
    (h : passes num den n d N rows words tests = true)
    (h0 : ∀ i : Fin 3, (words.getD 0 0).testBit i = false)
    (h1 : ∀ i : Fin 3, (words.getD (i+1) 0).testBit i = true)
    (hz : dotZ (rows.getD 0 []) (rows.getD 0 []) = 3)
    (hr : ∀ i : Fin 3, dotZ (rows.getD (i+1) []) (rows.getD (i+1) []) = A^2+2)
    (hv : ∀ a : Fin d, ∑ i : Fin 3, (rows.getD (i+1) []).getD a 0 =
      (A-2)*(rows.getD 0 []).getD a 0) :
    Hard (fun x : Fin N => wordOf n words x) (fun x : Fin N => codeOf d rows x) p (1-2*err) := by
  have hs := sharp hd (by omega) (by omega) h
  rw [hp] at hs
  have hq := star_dual (v := fun i : Fin 3 => vecOf d (rows.getD (i+1) []))
    (u := vecOf d (rows.getD 0 [])) (r := (A:ℝ)-2) (k := 3) (K := (A:ℝ)^2+2) (by norm_num)
    (by positivity) (by
      funext a
      have h := congrArg (Int.cast (R := ℂ)) (hv a)
      push_cast at h
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,vecOf,Complex.ofReal_sub,
        Complex.ofReal_intCast,Complex.ofReal_ofNat] using h)
  have hk : ((A:ℝ)-2)^2*3/(3*((A:ℝ)^2+2)) = (A-2)^2/(A^2+2) := by field_simp
  rw [hk] at hq
  have he (i : Fin 3) : codeOf d rows ((i:ℕ)+1) =
      ray (vecOf d (rows.getD (i+1) [])) ((A:ℝ)^2+2) := by
    rw [codeOf,hr]; push_cast; rfl
  have hf : codeOf d rows 0 = ray (vecOf d (rows.getD 0 [])) 3 := by
    rw [codeOf,hz]; norm_num
  refine ⟨hs,fun M hM => ?_⟩
  obtain ⟨u,i,hi⟩ := star_bound
    (x := fun x : Fin N => wordOf n words x) (R := fun x : Fin N => codeOf d rows x)
    (g := ((A:ℝ)-2)^2/((A:ℝ)^2+2)) (fun u => density_of_pure (hs.norm u)) (by positivity)
    (fun i => ⟨i,by omega⟩) ⟨0,by omega⟩ (fun i => ⟨i+1,by omega⟩) h0 h1
    (by simpa only [he,hf] using hq) M hM
  exact ⟨u,i,hi.trans (by linarith only [hb])⟩

lemma four_hard : Hard (fun x : Fin 16 => wordOf 4 fourWords x)
    (fun x : Fin 16 => codeOf 8 fourRows x) (23/25) (1-2*(200/1329)) :=
  table_hard (num := 23) (den := 25) (tests := fourTests) (by norm_num) (by norm_num)
    (by norm_num) 22 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma star_hard : Hard (fun x : Fin 4 => wordOf 5 starWords x)
    (fun x : Fin 4 => codeOf 3 starRows x) (10/11) (1-2*(1655/10000)) :=
  table_hard (num := 10) (den := 11) (tests := starTests) (by norm_num) (by norm_num)
    (by norm_num) 300 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma filler_sharp : Sharp (fun x : Fin 28 => wordOf 5 fillerWords x)
    (fun x : Fin 28 => codeOf 13 fillerRows x) (10/11) := by
  have h := sharp (num := 10) (den := 11) (n := 5) (d := 13) (N := 28) (rows := fillerRows)
    (words := fillerWords) (tests := fillerTests) (by norm_num) (by norm_num)
    (by norm_num) (by decide +kernel)
  convert h using 1

/-- The sixth bit is classical and constant on each copy of the table. -/
lemma five_hard : Hard (fun x : Fin 32 => wordOf 6 fiveWords x)
    (fun x : Fin 32 => codeOf 16 fiveRows x) (25/27) (1-2*(1496/10000)) :=
  table_hard (num := 25) (den := 27) (tests := fiveTests) (by norm_num) (by norm_num)
    (by norm_num) 21 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma five_copy : Sharp (fun x : Fin 32 => wordOf 6 (fiveWords.map (· + 32)) x)
    (fun x : Fin 32 => codeOf 16 fiveRows x) (25/27) := by
  have h := sharp (num := 25) (den := 27) (n := 6) (d := 16) (N := 32) (rows := fiveRows)
    (words := (fiveWords.map (· + 32))) (tests := (fiveTests ++ [⟨[],0,false⟩])) (by norm_num) (by norm_num)
    (by norm_num) (by decide +kernel)
  convert h using 1

end FrontierB.Table
open FrontierB.Table

/-- Pure projective states of four bits in three qubits. -/
theorem pure_projective_4_3_p23_25 :
    ∃ ρ : W 4 → Op (W 3), IsProjectivePureQRAC 4 3 (23/25) ρ ∧
      (∀ Q, IsPOVM Q → ∃ x i, (200/1329:ℝ) ≤ bitError Q ρ x i) ∧
      2*(23/25:ℝ)*(1-23/25) < 200/1329 := by
  obtain ⟨ρ,hρ,hQ⟩ := place_code (m := 3) four_hard (by decide +kernel) (by simp) (by simp)
  exact ⟨ρ,hρ,hQ,by norm_num⟩

/-- Pure projective states of five bits in four qubits. -/
theorem pure_projective_5_4_p10_11 :
    ∃ ρ : W 5 → Op (W 4), IsProjectivePureQRAC 5 4 (10/11) ρ ∧
      (∀ Q, IsPOVM Q → ∃ x i, (1655/10000:ℝ) ≤ bitError Q ρ x i) ∧
      2*(10/11:ℝ)*(1-10/11) < 1655/10000 := by
  obtain ⟨ρ,hρ,hQ⟩ := place_code (m := 4) (hard_sum star_hard filler_sharp)
    (by decide +kernel) (by simp) (by simp)
  exact ⟨ρ,hρ,hQ,by norm_num⟩

/-- Pure projective states of six bits in five qubits. -/
theorem pure_projective_6_5_p25_27 :
    ∃ ρ : W 6 → Op (W 5), IsProjectivePureQRAC 6 5 (25/27) ρ ∧
      (∀ Q, IsPOVM Q → ∃ x i, (1496/10000:ℝ) ≤ bitError Q ρ x i) ∧
      2*(25/27:ℝ)*(1-25/27) < 1496/10000 := by
  obtain ⟨ρ,hρ,hQ⟩ := place_code (m := 5) (hard_sum five_hard five_copy)
    (by decide +kernel) (by simp) (by simp)
  exact ⟨ρ,hρ,hQ,by norm_num⟩

theorem not_purePointwiseConjectureAt_4_3_p23_25 :
    ¬ PurePointwiseConjectureAt 4 3 (23/25) := by
  obtain ⟨_,h,hQ,hb⟩ := pure_projective_4_3_p23_25
  exact Frontier.refutePure h hQ hb

theorem not_pointwiseConjectureAt_4_3_p23_25 : ¬ PointwiseConjectureAt 4 3 (23/25) :=
  fun h => not_purePointwiseConjectureAt_4_3_p23_25 h.pure

theorem not_purePointwiseConjectureAt_5_4_p10_11 :
    ¬ PurePointwiseConjectureAt 5 4 (10/11) := by
  obtain ⟨_,h,hQ,hb⟩ := pure_projective_5_4_p10_11
  exact Frontier.refutePure h hQ hb

theorem not_pointwiseConjectureAt_5_4_p10_11 : ¬ PointwiseConjectureAt 5 4 (10/11) :=
  fun h => not_purePointwiseConjectureAt_5_4_p10_11 h.pure

theorem not_purePointwiseConjectureAt_6_5_p25_27 :
    ¬ PurePointwiseConjectureAt 6 5 (25/27) := by
  obtain ⟨_,h,hQ,hb⟩ := pure_projective_6_5_p25_27
  exact Frontier.refutePure h hQ hb

theorem not_pointwiseConjectureAt_6_5_p25_27 : ¬ PointwiseConjectureAt 6 5 (25/27) :=
  fun h => not_purePointwiseConjectureAt_6_5_p25_27 h.pure

end C24
end
