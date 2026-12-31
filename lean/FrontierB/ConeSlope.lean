import Frontier.ConeReadout
import Frontier.LimitingSlope

/-! Fixed-length slopes from a dilution that depends on the codeword. The zero
word and the one-hot words have different separate errors on the cone, so each
is mixed with its perfect classical state by the amount that makes its error
exactly `ε`. The common dual is then used with unequal error requirements. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24
namespace FrontierB.ConeSlope
open Frontier Frontier.Cone
variable {n : ℕ} {D E I : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]

/-- The common dual with separate requirements on the two orbits. -/
lemma weighted (T : Cert n) {k e₀ e₁ s : ℝ} {M : Test (W n) D} (hm : IsPOVM M)
    {u : D → ℂ} {v : Fin n → D → ℂ} (hv : ∑ i, v i = T.r • u) (hk : 0 < k)
    (hu : (ray u k).trace = 1) (ht : ∀ i, (ray (v i) k).trace = 1)
    (hs : s*(n*T.z*e₀+n*(T.m+(n-1)*T.f)*e₁) = T.value) :
    (∃ j, s*e₀ ≤ Cert.error M (ray u k) (zeroWord n) j) ∨
      ∃ i j, s*e₁ ≤ Cert.error M (ray (v i) k) (hot i) j := by
  by_contra! bad
  have : NeZero n := ⟨T.hn.ne'⟩
  have h0 : ∑ y, T.fp y (M y*ray u k).trace.re ≤ n*(T.z*(s*e₀)) := by
    rw [T.fp_sum]
    calc
      _ ≤ ∑ _j : Fin n, T.z*(s*e₀) :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (bad.1 j).le T.hz
      _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have h1 (i : Fin n) : ∑ y, T.loss i y (M y*ray (v i) k).trace.re <
      (T.m+(n-1)*T.f)*(s*e₁) := by
    rw [T.loss_sum,← T.weight_sum i,Finset.sum_mul]
    exact sum_lt_sum_of_nonempty univ_nonempty fun j _ =>
      mul_lt_mul_of_pos_left (bad.2 i j) (T.hb.trans_le (T.weights i j))
  have hl := sum_lt_sum_of_nonempty univ_nonempty fun i (_ : i ∈ univ) => h1 i
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hl
  have hd := sum_le_sum (s := univ) fun y _ => T.dual_ray (hm.posSemidef y) hv hk y
  rw [sum_add_distrib,sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    sum_trace_mul hm.sum_eq_one hu,sum_comm,
    sum_comm (f := fun y i => T.loss i y (M y*ray (v i) k).trace.re)] at hd
  simp_rw [fun i => sum_trace_mul hm.sum_eq_one (ht i)] at hd
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,mul_one] at hd
  rw [Cert.value] at hs
  linarith only [h0,hl,hd,hs]

/-- Mixing proportions may depend on the word. -/
lemma sep_varied {x : I → W n} {R : I → Op D} {S : I → Op E} {f g : I → Fin n → ℝ}
    (h : Sep False x R f) (k : Sep False x S g) {a : I → ℝ} (ha : ∀ u, 0 ≤ a u)
    (ha' : ∀ u, a u ≤ 1) :
    Sep False x (fun u => mix (a u) (R u) (S u))
      (fun u i => a u*f u i+(1-a u)*g u i) := by
  refine ⟨fun u => (h.den u).mix (k.den u) (ha u) (ha' u),fun i => ?_⟩
  obtain ⟨M,hM,_,hi⟩ := h.sep i
  obtain ⟨N,hN,_,hj⟩ := k.sep i
  refine ⟨joinM M N,hM.joinM hN,False.elim,fun u => ?_⟩
  rw [Frontier.mix,ev_join,ev_smul,ev_smul]
  linarith only [mul_le_mul_of_nonneg_left (hi u) (ha u),
    mul_le_mul_of_nonneg_left (hj u) (sub_nonneg.mpr (ha' u))]

/-- The core data: an orthogonal test family, its two separate errors, and the
sum relation of the dual. -/
lemma obstruction (T : Cert n) {k e₀ e₁ s : ℝ} {u : D → ℂ} {v : Fin n → D → ℂ}
    (hv : ∑ i, v i = T.r • u) (hk : 0 < k) (hu : state (ray u k)) (ht : ∀ i, state (ray (v i) k))
    (hs : s*(n*T.z*e₀+n*(T.m+(n-1)*T.f)*e₁) = T.value)
    {P : Fin n → Op D} (hP : ∀ i, (P i).IsHermitian ∧ P i*P i = P i)
    (h0 : ∀ j, (P j*ray u k).trace.re ≤ e₀)
    (h1 : ∀ i j, if i=j then 1-e₁ ≤ (P j*ray (v i) k).trace.re else
      (P j*ray (v i) k).trace.re ≤ e₁)
    (he0 : 0 < e₀) (he1 : 0 < e₁) {ε : ℝ} (hε : 0 < ε) (hε0 : ε ≤ e₀) (hε1 : ε ≤ e₁) :
    errorObstruction n ε (s*ε) := by
  classical
  have hn : 0 < n := T.hn
  let C (y : W n) : Op D := if h : ∃ i, y = hot i then ray (v h.choose) k else ray u k
  let a (y : W n) : ℝ := if y = zeroWord n then ε/e₀ else if ∃ i, y = hot i then ε/e₁ else 0
  let f (y : W n) (_ : Fin n) : ℝ :=
    if y = zeroWord n then 1-2*e₀ else if ∃ i, y = hot i then 1-2*e₁ else -1
  have hot_ne (i : Fin n) : hot i ≠ zeroWord n := fun h => by
    have := key_inj (a₁ := some i) (a₂ := none) h
    cases this
  have hC0 : C (zeroWord n) = ray u k := dite_eq_right fun ⟨i,hi⟩ => hot_ne i hi.symm
  have hC1 (i) : C (hot i) = ray (v i) k := by
    have h : ∃ j, hot i = hot j := ⟨i,rfl⟩
    have hh : i = h.choose := Option.some.inj (key_inj (a₁ := some i) (a₂ := some h.choose)
      h.choose_spec)
    rw [show C (hot i) = ray (v h.choose) k from dite_eq_left h,← hh]
  have hC (y) : state (C y) := by
    unfold C
    split
    · exact ht _
    · exact hu
  have ha0 : a (zeroWord n) = ε/e₀ := ite_eq_left rfl
  have ha1 (i) : a (hot i) = ε/e₁ := by
    unfold a
    rw [ite_eq_right (hot_ne i),ite_eq_left ⟨i,rfl⟩]
  have ha (y) : 0 ≤ a y := by unfold a; split_ifs <;> positivity
  have ha' (y) : a y ≤ 1 := by
    unfold a
    split_ifs
    · exact (div_le_one he0).mpr hε0
    · exact (div_le_one he1).mpr hε1
    · exact zero_le_one
  have hsep : Sep False id C f := by
    refine ⟨fun y => density_of_pure (hC y),fun j => ?_⟩
    have hp := yes_projective (hP j).1 (hP j).2
    refine ⟨_,hp.1,False.elim,fun y => ?_⟩
    rw [id_eq,binary_score hp.1 (hC y).2]
    by_cases h : y = zeroWord n
    · subst h
      have hh := yes_correct (p := 1-e₀) hu.2 false (by simpa using h0 j)
      rw [hC0,show f (zeroWord n) j = 1-2*e₀ from ite_eq_left rfl]
      change _ ≤ 2*(yes (P j) false*ray u k).trace.re-1
      linarith only [hh]
    by_cases h' : ∃ i, y = hot i
    · obtain ⟨i,rfl⟩ := h'
      have hf : f (hot i) j = 1-2*e₁ := by
        unfold f
        rw [ite_eq_right (hot_ne i),ite_eq_left ⟨i,rfl⟩]
      have hh := yes_correct (P := P j) (p := 1-e₁) (ht i).2 (hot i j) (by
        have h := h1 i j
        by_cases hij : i=j
        · subst hij; simpa [hot] using h
        · simpa [hot,hij,Ne.symm hij] using h)
      rw [hC1,hf]
      linarith only [hh]
    · have hf : f y j = -1 := by unfold f; rw [ite_eq_right h,ite_eq_right h']
      rw [hf]
      have := trace_mul_nonneg (hp.1.posSemidef (y j)) (density_of_pure (hC y)).1
      linarith only [this]
  have hg := sep_varied hsep (Sep.classical id id id fun _ => rfl) ha ha'
  let R := fun y => mix (a y) (C y) (compBasis (W n) y)
  have hR : Sep False id R (fun _ _ => 2*(1-ε)-1) := by
    apply hg.weaken id
    intro y i
    by_cases h : y = zeroWord n
    · subst h
      have e : ε/e₀*e₀ = ε := div_mul_cancel₀ _ he0.ne'
      rw [ha0,show f (zeroWord n) i = 1-2*e₀ from ite_eq_left rfl]
      linarith only [e]
    by_cases h' : ∃ i, y = hot i
    · obtain ⟨j,rfl⟩ := h'
      have e : ε/e₁*e₁ = ε := div_mul_cancel₀ _ he1.ne'
      have hf : f (hot j) i = 1-2*e₁ := by
        unfold f
        rw [ite_eq_right (hot_ne j),ite_eq_left ⟨j,rfl⟩]
      rw [ha1,hf]
      linarith only [e]
    · have hz : a y = 0 := by unfold a; rw [ite_eq_right h,ite_eq_right h']
      rw [hz]
      linarith only [hε]
  have hb (M : Test (W n) (D ⊕ W n)) (hm : IsPOVM M) :
      ∃ x i, score x i M (R x) ≤ 1-2*(s*ε) := by
    have key (y : W n) (i : Fin n) (e : ℝ) (he : 0 < e) (hy : a y = ε/e)
        (hl : s*e ≤ Cert.error (fun z => (M z).toBlocks₁₁) (C y) y i) :
        score y i M (R y) ≤ 1-2*(s*ε) := by
      rw [show R y = mix (a y) _ _ from rfl,score_mix,
        Cert.error_score hm.left (hC y).2]
      have ht := score_le_one hm.right ((basis_povm (W n)).posSemidef y) (basis_state y).2 y i
      have h2 := mul_le_mul_of_nonneg_left hl (ha y)
      have h3 : a y*(s*e) = s*ε := by rw [hy]; field_simp
      linarith only [h2,h3,mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr (ha' y))]
    rcases weighted T hm.left hv hk hu.2 (fun i => (ht i).2) hs with ⟨j,hj⟩ | ⟨i,j,hj⟩
    · exact ⟨_,j,key _ j e₀ he0 ha0 (by rw [hC0]; exact hj)⟩
    · exact ⟨_,j,key _ j e₁ he1 (ha1 i) (by rw [hC1]; exact hj)⟩
  obtain ⟨m,hm⟩ : ∃ m, Fintype.card (D ⊕ W n) ≤ 2^m :=
    ⟨_,(Nat.lt_two_pow_self).le⟩
  obtain ⟨ρ,hρ,_,hQ⟩ := hR.fit hm hb
  refine ⟨m,ρ,hρ,fun Q hQ' => ?_⟩
  obtain ⟨x,i,hi⟩ := hQ Q hQ'
  rw [bias] at hi
  exact ⟨x,i,by linarith only [hi]⟩

/-! ### The optimized cone -/

/-- The slope of the diluted cone with parameters `t`, `r` and `d=n-1`. -/
def coneSlope (n : ℕ) (t r : ℝ) : ℝ :=
  let d := (n:ℝ)-1
  let q := (t+1/d)/(1+t)
  (1+t^2)*(q^2+r/d)/(n*q^2*((1+r^2/d)/(1-r))*t^2+(1+r)*(q-t)^2)

/-- The dual weights, normalized to total mass one. -/
def weights (n : ℕ) (hn : 2 ≤ n) (q r : ℝ) (hq : 0 < q) (h0 : 0 < r) (h1 : r < 1) : Cert n :=
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < (n:ℝ)-1 := by linarith
  have hr : 0 < 1-r := by linarith
  let d := (n:ℝ)-1
  let c := q^2/(1+q^2)
  let κ : ℝ := (n*(c*((1+r^2/d)/(1-r))+1/n+(n-1)*(r/(n*d))))⁻¹
  have hκ : 0 < κ := by unfold κ c d; positivity
  { a := κ*(c*(1-r/d))
    b := κ*(r/(n*d))
    z := κ*(c*((1+r^2/d)/(1-r)))
    m := κ*(1/n)
    f := κ*(r/(n*d))
    r := n*q/√(1+q^2)
    c := κ*(1/(n*d))
    hn := by omega
    za := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by unfold c; positivity)) hκ.le
      have h2 : 1 ≤ (1+r^2/d)/(1-r) := by
        rw [le_div_iff₀ hr]
        have : 0 ≤ r^2/d := by unfold d; positivity
        linarith only [this,h0]
      have : 0 ≤ r/d := by unfold d; positivity
      linarith only [h2,this]
    hz := by unfold c d; positivity
    hb := by unfold d; positivity
    bf := le_rfl
    fm := by
      refine mul_le_mul_of_nonneg_left ?_ hκ.le
      have : (1:ℝ) ≤ d := by unfold d; linarith only [hn']
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [this,h1,h0,hn']
    mass := by
      have : (n:ℝ)*(c*((1+r^2/d)/(1-r))+1/n+(n-1)*(r/(n*d))) ≠ 0 := by
        unfold c d; positivity
      calc
        _ = κ*(n*(c*((1+r^2/d)/(1-r))+1/n+(n-1)*(r/(n*d)))) := by ring
        _ = 1 := inv_mul_cancel₀ this
    ori := by
      have hs : √(1+q^2)^2 = 1+q^2 := Real.sq_sqrt (by positivity)
      apply le_of_eq
      rw [div_pow,hs]
      unfold c
      field_simp
    coeff := by
      change κ*(1/(n*d))*d = _
      have hd' : d ≠ 0 := hd.ne'
      field_simp
      ring
    sing := by
      left
      have hs : √(1+q^2)^2 = 1+q^2 := Real.sq_sqrt (by positivity)
      refine ⟨mul_lt_mul_of_pos_left ?_ hκ,le_of_eq ?_⟩
      · exact div_lt_div_of_pos_right h1 (by unfold d; positivity)
      · rw [div_pow,hs]
        have hd' : d ≠ 0 := hd.ne'
        have hnd : (n:ℝ) = d+1 := by unfold d; ring
        unfold c
        rw [hnd]
        field_simp
        ring }

theorem cone_slope (n : ℕ) (hn : 3 ≤ n) (t r : ℝ) (ht : 0 < t) (ht' : ((n:ℝ)-1)*t^2 < 1)
    (h0 : 0 < r) (h1 : r < 1) : coneSlope n t r ≤ fixedSlope n := by
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  let d := (n:ℝ)-1
  have hd : 0 < d := by unfold d; linarith only [hn']
  have hr : 0 < 1-r := by linarith only [h1]
  let q := (t+1/d)/(1+t)
  have hq : 0 < q := by unfold q; positivity
  have hqt : 0 < q-t := by
    have e : q-t = (1-d*t^2)/(d*(1+t)) := by unfold q; field_simp; ring
    rw [e]
    exact div_pos (by unfold d; linarith only [ht']) (by positivity)
  have hmiss : t*q-1/d = t-q := by
    have : q*(1+t) = t+1/d := div_mul_cancel₀ _ (by positivity)
    linarith only [this]
  let T := weights n (by omega) q r hq h0 h1
  have hK : 0 < 1+q^2 := by positivity
  have hL : 0 < 1+t^2 := by positivity
  let s := 1/√(n*d)
  have hs2 : s*s = 1/(n*d) := by
    unfold s
    rw [div_mul_div_comm,Real.mul_self_sqrt (by positivity),one_mul]
  have hnd : (n:ℝ)^2-n = n*d := by unfold d; ring
  have hsn : s*s*((n:ℝ)^2-n) = 1 := by rw [hs2,hnd]; field_simp
  have hu : √(1+q^2)*√(1+q^2) = 1+q^2 := Real.mul_self_sqrt hK.le
  let A : Shape n 0 T.r :=
    { o := ⟨0,by omega⟩
      axis := ![1,0,0]
      aux := ![0,1,1]
      N := 1
      u := √(1+q^2)
      s := s
      t := q
      h := s
      g := t
      K := 1+q^2
      L := 1+t^2
      ha := by norm_num [dotProduct,Fin.sum_univ_succ]
      he := by norm_num [dotProduct,Fin.sum_univ_succ]
      hae := by norm_num [dotProduct,Fin.sum_univ_succ]
      hu := by
        change (n:ℝ)*q = n*q/√(1+q^2)*√(1+q^2)
        rw [div_mul_cancel₀ _ (Real.sqrt_pos.mpr hK).ne']
      hk := hK
      hl := hL
      h0 := by rw [mul_one,hu]
      h1 := by rw [hsn]; ring
      hT := by rw [hsn]; ring
      hzero := by
        rw [mul_one,mul_pow,pow_two √(1+q^2),hu,sub_zero,← mul_inv,inv_mul_le_iff₀ (by positivity)]
        nlinarith only [hK]
      hhit := by positivity
      hmiss := by
        have e : s*s*(0-(n:ℝ))+t*q*1 = t-q := by
          rw [hs2,← hmiss]; field_simp; ring
        rw [e,sub_zero,← mul_inv,inv_mul_le_iff₀ (by positivity)]
        nlinarith only [sq_nonneg (1+t*q)] }
  let e₀ := t^2/(1+t^2)
  let e₁ := (q-t)^2/((1+t^2)*(1+q^2))
  have he0 : 0 < e₀ := by unfold e₀; positivity
  have he1 : 0 < e₁ := by unfold e₁; positivity
  have hP (i) : (A.test i).IsHermitian ∧ A.test i*A.test i = A.test i :=
    ⟨ray_herm _ _,ray_proj A.hl (A.t_self i)⟩
  have p0 (j) : (A.test j*ray A.uVec A.K).trace.re ≤ e₀ := by
    apply le_of_eq
    rw [Shape.test,Shape.tVec,Shape.uVec,ray_prob (A.line_dot _ _ _ _ _ _),mul_zero,zero_mul,
      zero_add]
    change (1+t^2)⁻¹*(1+q^2)⁻¹*(t*√(1+q^2)*1)^2 = t^2/(1+t^2)
    rw [mul_one,mul_pow,pow_two √(1+q^2),hu]
    field_simp
  have p1 (i j : Fin n) : if i=j then 1-e₁ ≤ (A.test j*ray (A.v i) A.K).trace.re else
      (A.test j*ray (A.v i) A.K).trace.re ≤ e₁ := by
    have hh : (A.test j*ray (A.v i) A.K).trace.re = (1+t^2)⁻¹*(1+q^2)⁻¹*
        (s*s*((if j=i then (n:ℝ)^2 else 0)-n)+t*q*1)^2 := by
      rw [Shape.test,Shape.tVec,Shape.v,ray_prob (A.line_dot _ _ _ _ _ _)]
    rw [hh]
    split
    · rename_i h
      rw [ite_eq_left h.symm,hsn]
      apply le_of_eq
      change 1-(q-t)^2/((1+t^2)*(1+q^2)) = _
      field_simp
      ring
    · rename_i h
      rw [ite_eq_right (Ne.symm h)]
      apply le_of_eq
      have e : s*s*(0-(n:ℝ))+t*q*1 = t-q := by
        rw [hs2,← hmiss]; field_simp; ring
      rw [e]
      change _ = (q-t)^2/((1+t^2)*(1+q^2))
      field_simp
      ring
  let G := n*q^2*((1+r^2/d)/(1-r))*t^2+(1+r)*(q-t)^2
  have hG : 0 < G := by unfold G; positivity
  have hval : coneSlope n t r*(n*T.z*e₀+n*(T.m+(n-1)*T.f)*e₁) = T.value := by
    change (1+t^2)*(q^2+r/d)/G*_ = _
    let c := q^2/(1+q^2)
    let κ : ℝ := (n*(c*((1+r^2/d)/(1-r))+1/n+(n-1)*(r/(n*d))))⁻¹
    change (1+t^2)*(q^2+r/d)/G*(n*(κ*(c*((1+r^2/d)/(1-r))))*e₀+
      n*(κ*(1/n)+d*(κ*(r/(n*d))))*e₁) = κ*(c*(1-r/d))+n*(κ*(r/(n*d)))
    have e1 : n*(κ*(c*((1+r^2/d)/(1-r))))*e₀+n*(κ*(1/n)+d*(κ*(r/(n*d))))*e₁ =
        κ*(G/((1+t^2)*(1+q^2))) := by
      unfold c e₀ e₁ G
      field_simp
    have e2 : κ*(c*(1-r/d))+n*(κ*(r/(n*d))) = κ*((q^2+r/d)/(1+q^2)) := by
      unfold c
      field_simp
      ring
    rw [e1,e2]
    field_simp
  let ε := min e₀ e₁
  have hε : 0 < ε := lt_min he0 he1
  have hh : ε ≤ 1/2 := by
    refine (min_le_left _ _).trans ?_
    unfold e₀
    rw [div_le_iff₀ hL]
    have : t^2 < 1 := by
      have hd2 : 1 ≤ (n:ℝ)-1 := by linarith only [hn']
      nlinarith only [ht',hd2,sq_nonneg t]
    linarith only [this]
  have ho := obstruction T A.v_sum A.hk (ray_state A.hk A.u_self)
    (fun i => ray_state A.hk (A.v_self i)) hval hP p0 p1 he0 he1 hε (min_le_left _ _)
    (min_le_right _ _)
  exact ((le_div_iff₀ hε).mpr (Frontier.Noise.lower ho)).trans
    (Frontier.Noise.le_slope (by omega) hε hh)

end FrontierB.ConeSlope
open FrontierB.ConeSlope

/-- Lower bound on the limiting slope for every length and all cone parameters. -/
theorem fixedSlope_cone_lower (n : ℕ) (hn : 3 ≤ n) (t r : ℝ) (ht : 0 < t)
    (ht' : ((n:ℝ)-1)*t^2 < 1) (h0 : 0 < r) (h1 : r < 1) :
    (1+t^2)*(((t+1/((n:ℝ)-1))/(1+t))^2+r/((n:ℝ)-1)) /
      (n*((t+1/((n:ℝ)-1))/(1+t))^2*((1+r^2/((n:ℝ)-1))/(1-r))*t^2 +
        (1+r)*((t+1/((n:ℝ)-1))/(1+t)-t)^2) ≤ fixedSlope n :=
  cone_slope n hn t r ht ht' h0 h1

theorem fixedSlope_three_gt : 21066/10000 < fixedSlope 3 := by
  refine lt_of_lt_of_le ?_ (fixedSlope_cone_lower 3 (by norm_num) (2736/10000) (1806/10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  norm_num

theorem fixedSlope_four_gt : 24927/10000 < fixedSlope 4 := by
  refine lt_of_lt_of_le ?_ (fixedSlope_cone_lower 4 (by norm_num) (1961/10000) (3247/10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  norm_num

theorem fixedSlope_five_gt : 28867/10000 < fixedSlope 5 := by
  refine lt_of_lt_of_le ?_ (fixedSlope_cone_lower 5 (by norm_num) (1463/10000) (4450/10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  norm_num

end C24
end
