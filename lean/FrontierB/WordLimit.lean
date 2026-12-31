import FrontierB.WordSectors

/-! The exact scaling limit of the worst whole-word error at `p = 1-λ/n`. The
four sectors have limiting points `(0,0)`, `(1/4,1/2)`, `(1/2,3/4)`, `(1,1)` in
the plane of `(n q, word error)`, and the envelope is their concave hull. -/
open Matrix Finset Filter Topology
open scoped ComplexOrder
noncomputable section
namespace C24
namespace FrontierB.Word
open Frontier

/-- Number of idle bits. -/
def idle (n : ℕ) : ℕ := 2*Nat.log 2 n + 3
/-- Half the number of active bits. -/
def active (n : ℕ) : ℕ := (n - idle n)/2

lemma idle_ratio : Tendsto (fun n : ℕ => ((idle n:ℝ)+1)/n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => (4:ℝ)/n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat 4
  have h3 := (h1.const_mul (2/Real.log 2)).add h2
  rw [mul_zero,add_zero] at h3
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) h3
  have h := Real.natLog_le_logb n 2
  rw [Real.logb,Nat.cast_ofNat] at h
  have e : 2/Real.log 2*(Real.log n/n)+4/n = (2*(Real.log n/Real.log 2)+4)/n := by ring
  rw [e]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  unfold idle
  push_cast
  linarith only [h]

lemma active_ratio : Tendsto (fun n : ℕ => ((active n + active n : ℕ):ℝ)/n) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub idle_ratio
  rw [sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    rw [le_div_iff₀ hn',sub_mul,div_mul_cancel₀ _ hn'.ne',one_mul]
    have h : n ≤ active n + active n + (idle n + 1) := by unfold active; omega
    have h' : (n:ℝ) ≤ (active n + active n : ℕ) + (idle n + 1) := by exact_mod_cast h
    linarith only [h']
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    rw [div_le_one hn']
    exact_mod_cast (show active n + active n ≤ n by unfold active; omega)

lemma active_top : Tendsto active atTop atTop := by
  have h : Tendsto (fun n : ℕ => ((active n + active n : ℕ):ℝ)/n*n) atTop atTop :=
    active_ratio.pos_mul_atTop one_pos tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ => ((active n + active n : ℕ):ℝ)) atTop atTop := by
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_mul_cancel₀ _ (by exact_mod_cast hn.ne')
  rw [tendsto_natCast_atTop_iff] at h1
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [tendsto_atTop.mp h1 (b+b)] with n hn
  omega

lemma idle_small {lam : ℝ} (hl : 0 < lam) : ∀ᶠ n : ℕ in atTop,
    active n + active n + 1 < n ∧ (2:ℝ)^(active n + active n + 1)/2^n ≤ lam/n := by
  have hidle : ∀ᶠ n : ℕ in atTop, idle n < n := by
    have h := idle_ratio.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))
    filter_upwards [h,eventually_gt_atTop 0] with n hn h0
    rw [div_lt_one (by exact_mod_cast h0)] at hn
    exact_mod_cast (lt_add_one _).trans hn
  filter_upwards [hidle,eventually_ge_atTop (Nat.ceil (1/lam)),eventually_gt_atTop 0] with n hi hn h0
  have hn' : (0:ℝ) < n := by exact_mod_cast h0
  refine ⟨by unfold active at *; unfold idle at *; omega,?_⟩
  have h1 : active n + active n + 1 + (Nat.log 2 n + 1 + (Nat.log 2 n + 1)) ≤ n := by
    unfold active idle at *; omega
  have h2 : (n:ℝ) ≤ 2^(Nat.log 2 n + 1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num) n).le
  have h3 : (2:ℝ)^(active n + active n + 1)*(n*n) ≤ 2^n := by
    calc
      _ ≤ (2:ℝ)^(active n + active n + 1)*(2^(Nat.log 2 n + 1)*2^(Nat.log 2 n + 1)) := by gcongr
      _ = 2^(active n + active n + 1 + (Nat.log 2 n + 1 + (Nat.log 2 n + 1))) := by
        rw [pow_add _ (active n + active n + 1),pow_add _ (Nat.log 2 n + 1)]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) h1
  have h4 : 1 ≤ lam*n := by
    have := (Nat.ceil_le.mp hn)
    rwa [div_le_iff₀ hl,mul_comm] at this
  rw [div_le_div_iff₀ (by positivity) hn']
  have h5 : 0 ≤ (2:ℝ)^(active n + active n + 1)*n := by positivity
  nlinarith only [mul_le_mul_of_nonneg_left h3 hl.le,mul_le_mul_of_nonneg_left h4 h5]

/-- A family of sectors whose error scale tends to `μ` and success to `σ`. -/
def Family (μ σ : ℝ) : Prop := ∃ b s : ℕ → ℝ,
  Tendsto (fun l : ℕ => ((l+l:ℕ):ℝ)*(1-b l)/2) atTop (𝓝 μ) ∧ Tendsto s atTop (𝓝 σ) ∧
  ∀ᶠ l : ℕ in atTop, ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (R : W (l+l) → Op D),
    Fintype.card D ≤ 2^(l+l) ∧ Sector R (b l) (s l)

/-- Mixtures of two families are forced errors once `λ` exceeds their scale. -/
lemma Family.lower {μ σ ν τ a lam ε : ℝ} (F : Family μ σ) (G : Family ν τ) (ha : 0 ≤ a)
    (ha' : a ≤ 1) (h0 : 0 < lam) (h : a*μ+(1-a)*ν < lam) (he : 0 < ε) {m : ℕ → ℕ}
    (hm : ∀ᶠ n in atTop, n ≤ m n) :
    ∀ᶠ n : ℕ in atTop, 1-(a*σ+(1-a)*τ)-ε ≤ worstWordError n (m n) (1-lam/n) := by
  obtain ⟨b,s,hb,hs,hF⟩ := F
  obtain ⟨c,t,hc,ht,hG⟩ := G
  have hbias : Tendsto (fun n : ℕ => (((active n+active n:ℕ):ℝ)/n)⁻¹*
      (a*(((active n+active n:ℕ):ℝ)*(1-b (active n))/2)+
        (1-a)*(((active n+active n:ℕ):ℝ)*(1-c (active n))/2))) atTop
      (𝓝 (1⁻¹*(a*μ+(1-a)*ν))) :=
    (active_ratio.inv₀ one_ne_zero).mul
      (((hb.comp active_top).const_mul a).add ((hc.comp active_top).const_mul (1-a)))
  rw [inv_one,one_mul] at hbias
  have hsucc : Tendsto (fun n => a*s (active n)+(1-a)*t (active n)) atTop (𝓝 (a*σ+(1-a)*τ)) :=
    ((hs.comp active_top).const_mul a).add ((ht.comp active_top).const_mul (1-a))
  filter_upwards [hm,hbias.eventually (gt_mem_nhds h),
    hsucc.eventually (gt_mem_nhds (lt_add_of_pos_right _ he)),active_top.eventually hF,
    active_top.eventually hG,active_top.eventually (eventually_gt_atTop 0),idle_small h0,
    eventually_ge_atTop (Nat.ceil (2*lam)),eventually_gt_atTop 0]
    with n hmn h1 h2 h3 h4 h5 h6 h7 h8
  obtain ⟨D,_,_,R,hD,hR⟩ := h3
  obtain ⟨E,_,_,S,hE,hS⟩ := h4
  have hn' : (0:ℝ) < n := by exact_mod_cast h8
  obtain ⟨k,hk⟩ : ∃ k, active n + active n + k = n := ⟨n-(active n + active n),by omega⟩
  have hr' : (0:ℝ) < ((active n + active n:ℕ):ℝ) := by exact_mod_cast (by omega)
  have hmix := hR.mix hS ha ha'
  have hbias' : 2*(1-lam/n)-1 ≤ a*b (active n)+(1-a)*c (active n) := by
    have e : (((active n+active n:ℕ):ℝ)/n)⁻¹*
      (a*(((active n+active n:ℕ):ℝ)*(1-b (active n))/2)+
        (1-a)*(((active n+active n:ℕ):ℝ)*(1-c (active n))/2)) =
        n*(1-(a*b (active n)+(1-a)*c (active n)))/2 := by
      field_simp
      ring
    rw [e] at h1
    have h9 : 1-(a*b (active n)+(1-a)*c (active n)) ≤ 2*(lam/n) := by
      rw [← mul_div_assoc,le_div_iff₀ hn']
      linarith only [h1]
    linarith only [h9]
  have hpow : 2^(active n + active n + 1) < 2^(active n+active n+k) :=
    pow_lt_pow_right₀ (by norm_num) (by omega)
  obtain ⟨T,hT⟩ : ∃ T : Finset (Freq (active n + active n + k)),
      T.card = 2^(active n+active n+k)-2^(active n+active n+1) := by
    obtain ⟨T,_,hT⟩ := exists_subset_card_eq (s := (univ : Finset (Freq (active n+active n+k))))
      (n := 2^(active n+active n+k)-2^(active n+active n+1)) (by simp)
    exact ⟨T,hT⟩
  have h9 := (Nat.ceil_le.mp h7)
  have hlam : lam/n ≤ 1/2 := by rw [div_le_iff₀ hn']; linarith only [h9]
  have ho := hmix.obstruction (p := 1-lam/n) (m := m n) T (by rw [hT]; omega) (by
      rw [hT,Fintype.card_sum]
      have h10 : 2^n ≤ 2^(m n) := Nat.pow_le_pow_right (by norm_num) hmn
      rw [hk] at hpow ⊢
      rw [pow_succ] at hpow ⊢
      omega) hbias' (sub_le_self _ (by positivity)) (by
      rw [hT,Nat.cast_sub hpow.le,sub_div]
      push_cast
      rw [div_self (by positivity),hk]
      linarith only [h6.2])
  rw [hk] at ho
  have := wordObstruction_lower (by linarith only [hlam]) ho
  linarith only [this,h2]

lemma root_scale {c : ℝ} (hc : 0 < c) {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) :
    Tendsto (fun l => f l*(1-√(1-c/f l))/2) atTop (𝓝 (c/4)) := by
  have h1 : Tendsto (fun l => c/f l) atTop (𝓝 0) := hf.const_div_atTop c
  have h2 : Tendsto (fun l => c/(2*(1+√(1-c/f l)))) atTop (𝓝 (c/(2*(1+√(1-0))))) := by
    refine tendsto_const_nhds.div ((tendsto_const_nhds.add
      ((Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.sub h1))).const_mul 2) ?_
    positivity
  rw [sub_zero,Real.sqrt_one,show c/(2*(1+1)) = c/4 by ring] at h2
  refine h2.congr' ?_
  filter_upwards [hf.eventually_ge_atTop c] with l hl
  have h0 : 0 < f l := hc.trans_le hl
  have h3 : 0 ≤ 1-c/f l := sub_nonneg.mpr ((div_le_one h0).mpr hl)
  have h4 := Real.sq_sqrt h3
  have h5 := Real.sqrt_nonneg (1-c/f l)
  rw [div_eq_iff (by positivity)]
  have h6 : f l*(c/f l) = c := by field_simp
  linear_combination (f l)*h4-h6

lemma double_top : Tendsto (fun l : ℕ => ((l+l:ℕ):ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun l => Nat.le_add_left l l) tendsto_id)

lemma family_zero : Family 0 1 := by
  refine ⟨fun _ => 1,fun _ => 1,by simp,tendsto_const_nhds,Eventually.of_forall fun l => ?_⟩
  exact ⟨W (l+l),inferInstance,inferInstance,_,by simp [W],perfect_sector _⟩

lemma family_one : Family (1/4) (1/2) := by
  refine ⟨fun l => √(1-1/((l+l:ℕ):ℝ)),fun _ => 1/2,root_scale one_pos double_top,
    tendsto_const_nhds,?_⟩
  filter_upwards [eventually_ge_atTop 1] with l hl
  obtain ⟨R,hR⟩ := Saving.one_saving (l := l+l) (by omega)
  refine ⟨W (l+l-1),inferInstance,inferInstance,R,?_,?_⟩
  · simpa [W] using Nat.pow_le_pow_right (n := 2) (by norm_num) (Nat.sub_le (l+l) 1)
  have h := Sector.of_sharp (s := 1/2) hR (by
    obtain ⟨k,hk⟩ : ∃ k, l+l = k+1 := ⟨l+l-1,by omega⟩
    rw [hk]
    simp only [W,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.add_sub_cancel]
    push_cast
    rw [pow_succ]
    linarith only)
  convert h using 1
  ring

lemma family_two : Family (1/2) (1/4) := by
  have hr : Tendsto (fun l : ℕ => ((l+l:ℕ):ℝ)*(1-√(1-1/(l:ℝ)))/2) atTop (𝓝 (1/2)) := by
    have h := root_scale two_pos double_top
    rw [show (2:ℝ)/4 = 1/2 by norm_num] at h
    refine h.congr fun l => ?_
    have e : (2:ℝ)/((l+l:ℕ):ℝ) = 1/l := by
      push_cast
      rw [← two_mul,div_mul_eq_div_div,div_self two_ne_zero]
    rw [e]
  refine ⟨fun l => √(1-1/(l:ℝ)),fun _ => 1/4,hr,tendsto_const_nhds,?_⟩
  filter_upwards [eventually_ge_atTop 2] with l hl
  obtain ⟨R,hR⟩ := two_saving_code hl
  obtain ⟨k,rfl⟩ : ∃ k, l = k+1 := ⟨l-1,by omega⟩
  refine ⟨W (k+1-1) × W (k+1-1),inferInstance,inferInstance,R,?_,?_⟩
  · rw [Fintype.card_prod,pow_add]
    simp only [W,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.add_sub_cancel]
    gcongr <;> omega
  have h := Sector.of_sharp (s := 1/4) hR (by
    rw [Fintype.card_prod]
    simp only [W,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.add_sub_cancel]
    push_cast
    apply le_of_eq
    ring)
  convert h using 1
  ring

lemma family_three : Family 1 0 := by
  refine ⟨fun l => 1-2/((l+l:ℕ):ℝ),fun l => 1/((l+l:ℕ):ℝ),?_,double_top.const_div_atTop 1,?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with l hl
    have : ((l+l:ℕ):ℝ) ≠ 0 := by exact_mod_cast (by omega : l+l ≠ 0)
    field_simp
    ring
  · filter_upwards [eventually_gt_atTop 0] with l hl
    exact ⟨W (l+l),inferInstance,inferInstance,_,by simp [W],noisy_sector (by omega)⟩

lemma envelope_mono {s t : ℝ} (h : s ≤ t) : wordEnvelope s ≤ wordEnvelope t := by
  unfold wordEnvelope
  exact min_le_min (by linarith) (min_le_min (by linarith) (min_le_min (by linarith) le_rfl))

end FrontierB.Word
open FrontierB.Word

/-- Whole-word scaling law: at `p = 1-λ/n` and any memory `m ≥ n`, the worst
minimax word error tends to `min(2λ, 1/4+λ, (1+λ)/2, 1)`. -/
theorem worstWordError_scaling {lam : ℝ} (h0 : 0 < lam) {m : ℕ → ℕ}
    (hm : ∀ᶠ n in atTop, n ≤ m n) :
    Tendsto (fun n : ℕ => worstWordError n (m n) (1-lam/n)) atTop
      (𝓝 (min (2*lam) (min (1/4+lam) (min ((1+lam)/2) 1)))) := by
  change Tendsto _ _ (𝓝 (wordEnvelope lam))
  rw [Metric.tendsto_atTop']
  suffices h : ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      wordEnvelope lam-3*ε ≤ worstWordError n (m n) (1-lam/n) by
    intro ε hε
    have hu : ∀ᶠ n : ℕ in atTop, worstWordError n (m n) (1-lam/n) ≤ wordEnvelope lam := by
      filter_upwards [eventually_ge_atTop (Nat.ceil (2*lam)),eventually_gt_atTop 0] with n h7 h8
      have hn' : (0:ℝ) < n := by exact_mod_cast h8
      have h9 := (Nat.ceil_le.mp h7)
      have hlam : lam/n ≤ 1/2 := by rw [div_le_iff₀ hn']; linarith only [h9]
      have hq : 0 ≤ lam/n := by positivity
      refine (worstWordError_le (by linarith only [hlam]) (by linarith only [hq])).trans
        (envelope_mono ?_)
      have e : (n:ℝ)*(1-lam/n)*(1-(1-lam/n)) = lam*(1-lam/n) := by field_simp; ring
      rw [e]
      exact mul_le_of_le_one_right h0.le (by linarith only [hq])
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hu.and (h (ε/6) (by positivity)))
    refine ⟨N,fun n hn => ?_⟩
    obtain ⟨h1,h2⟩ := hN n (le_of_lt hn)
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith only [h1,h2,hε]
  intro ε hε
  let η := min ε ((min lam 1)/2)
  have hmin : 0 < min lam 1 := lt_min h0 one_pos
  have hη : 0 < η := lt_min hε (by positivity)
  have hηε : η ≤ ε := min_le_left _ _
  have hη' : η ≤ (min lam 1)/2 := min_le_right _ _
  let u := min lam 1 - η
  have hu0 : 0 < u := by change 0 < min lam 1 - η; linarith only [hη',hmin]
  have hul : u < lam := by change min lam 1 - η < lam; linarith only [min_le_left lam 1,hη]
  have hu1 : u ≤ 1 := by change min lam 1 - η ≤ 1; linarith only [min_le_right lam 1,hη]
  have e1 : wordEnvelope lam ≤ 2*lam := min_le_left _ _
  have e2 : wordEnvelope lam ≤ 1/4+lam := (min_le_right _ _).trans (min_le_left _ _)
  have e3 : wordEnvelope lam ≤ (1+lam)/2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have e4 : wordEnvelope lam ≤ 1 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hcases : u = lam-η ∨ u = 1-η := by
    rcases min_choice lam 1 with h | h
    · exact .inl (by change min lam 1 - η = _; rw [h])
    · exact .inr (by change min lam 1 - η = _; rw [h])
  rcases le_total u (1/4) with h1 | h1
  · filter_upwards [family_zero.lower family_one (a := 1-4*u) (by linarith) (by linarith) h0
      (by linarith) hε hm] with n hn
    rcases hcases with h | h <;> linarith
  rcases le_total u (1/2) with h2 | h2
  · filter_upwards [family_one.lower family_two (a := 2-4*u) (by linarith) (by linarith) h0
      (by linarith) hε hm] with n hn
    rcases hcases with h | h <;> linarith
  · filter_upwards [family_two.lower family_three (a := 2-2*u) (by linarith) (by linarith) h0
      (by linarith) hε hm] with n hn
    rcases hcases with h | h <;> linarith

end C24
end
