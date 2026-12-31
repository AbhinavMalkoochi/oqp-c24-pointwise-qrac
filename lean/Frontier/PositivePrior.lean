import Frontier.SquareBits

/-! A strictly positive supporting prior. Adding a small multiple of the
total score to each score places each perturbed coordinate vector in the
open positive orthant. This avoids a kernel in the optimal sign operator. -/
open Matrix Finset
open scoped ComplexOrder Matrix.Norms.L2Operator
noncomputable section
namespace C24.Frontier.PurePair
open Allocation
abbrev Bin := Test Bool Vtx
abbrev Reward := Bin →ₗ[ℝ] (Vtx → ℝ)

def least (P : Reward) (M : Bin) := univ.inf' univ_nonempty (P M)

lemma least_cont (P : Reward) : Continuous (least P) := by
  let f (x : Vtx) (M : Bin) := P M x
  have he : least P = univ.inf' univ_nonempty f := by
    funext M
    rw [Finset.inf'_apply]
    rfl
  rw [he]
  exact Continuous.finset_inf' _ (fun i _ =>
    (continuous_apply i).comp P.continuous_of_finiteDimensional)

def bump (δ : ℝ) : (Vtx → ℝ) →ₗ[ℝ] (Vtx → ℝ) where
  toFun v x := v x + δ * ∑ y, v y
  map_add' v w := by
    funext x
    simp only [Pi.add_apply,sum_add_distrib]
    ring
  map_smul' c v := by
    funext x
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,← Finset.mul_sum]
    ring

lemma supporting {P : Reward} {δ : ℝ} (hd : 0 < δ) {M : Bin} (hm : IsPOVM M)
    (h : IsMaxOn (least ((bump δ).comp P)) {N | IsPOVM N} M) :
    ∃ w : Vtx → ℝ, (∀ x, 0 < w x) ∧ ∀ N, IsPOVM N →
      ∑ x, w x * P N x ≤ ∑ x, w x * P M x := by
  let F := (bump δ).comp P
  let U := ⋂ x : Vtx, {v : Vtx → ℝ | least F M < v x}
  have hu : Convex ℝ U := convex_iInter fun x =>
    convex_halfSpace_gt (f := fun v : Vtx → ℝ => v x) ⟨fun _ _ => rfl,fun _ _ => rfl⟩ _
  have ho : IsOpen U := isOpen_iInter_of_finite fun x =>
    isOpen_lt continuous_const (continuous_apply x)
  have hdj : Disjoint U (F '' {N | IsPOVM N}) := by
    apply Set.disjoint_left.mpr
    rintro _ hv ⟨N,hN,rfl⟩
    have hl : least F M < least F N :=
      (Finset.lt_inf'_iff _).mpr (fun i _ => Set.mem_iInter.mp hv i)
    exact hl.not_ge (h hN)
  obtain ⟨f,u,hf,hg⟩ := geometric_hahn_banach_open hu ho (povm_convex.linear_image F) hdj
  let e (x : Vtx) : Vtx → ℝ := Pi.single x 1
  let w (x) := -f (bump δ (e x))
  have hu' (N) (hN : IsPOVM N) : u ≤ f (F N) := hg _ ⟨N,hN,rfl⟩
  have ha (x : Vtx) (a : ℝ) (ha' : 0 < a) : f (F M) - a * w x < u := by
    have hv : F M + a • bump δ (e x) ∈ U := by
      apply Set.mem_iInter.mpr
      intro y
      have he : 0 < bump δ (e x) y := by
        change 0 < e x y + δ * ∑ z, e x z
        have he : ∑ z, e x z = 1 := by simp [e,Pi.single_apply]
        rw [he,mul_one]
        exact add_pos_of_nonneg_of_pos (by simp [e,Pi.single_apply]; split <;> norm_num) hd
      exact (Finset.inf'_le (F M) (mem_univ y)).trans_lt
        (lt_add_of_pos_right _ (mul_pos ha' he))
    have hl := hf _ hv
    rw [map_add,map_smul,smul_eq_mul] at hl
    unfold w
    linarith only [hl]
  have hw (x) : 0 < w x := by linarith only [ha x 1 one_pos,hu' M hm]
  have ht : f (F M) ≤ u := by
    by_contra! hneg
    let a := (f (F M)-u)/w 0
    have ha' : 0 < a := div_pos (by linarith) (hw _)
    have he : a*w 0 = f (F M)-u := div_mul_cancel₀ _ (hw _).ne'
    linarith only [ha 0 a ha',he]
  have he (N) : ∑ x, w x * P N x = -f (F N) := by
    have hsum : ∑ x, P N x • e x = P N := by
      funext y
      simp [Finset.sum_apply,e,Pi.single_apply]
    have ht' := congrArg (fun v => f (bump δ v)) hsum
    simpa only [F,LinearMap.comp_apply,map_sum,map_smul,smul_eq_mul,mul_comm,w,
      neg_mul,mul_neg,sum_neg_distrib] using congrArg Neg.neg ht'
  refine ⟨w,hw,fun N hN => ?_⟩
  rw [he,he]
  exact neg_le_neg (ht.trans (hu' N hN))

lemma near_optimal (P : Reward) {a : ℝ} {N : Bin} (hn : IsPOVM N)
    (ha : ∀ x, a ≤ P N x) (ha' : 0 ≤ a) (hu : ∀ M, IsPOVM M → ∀ x, P M x ≤ 1)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ M, IsPOVM M ∧ (∀ x, a-4*δ ≤ P M x) ∧
      ∃ w : Vtx → ℝ, (∀ x, 0 < w x) ∧ ∀ L, IsPOVM L →
        ∑ x, w x * P L x ≤ ∑ x, w x * P M x := by
  let F := (bump δ).comp P
  obtain ⟨M,hm,hmax⟩ := povm_compact.exists_isMaxOn ⟨N,hn⟩ (least_cont F).continuousOn
  refine ⟨M,hm,fun x => ?_,supporting hd hm hmax⟩
  have hl : a ≤ least F N := Finset.le_inf' _ _ (fun i _ =>
    (ha i).trans (le_add_of_nonneg_right
      (mul_nonneg hd.le (sum_nonneg (s:=univ) (fun j _ => ha'.trans (ha j))))))
  have hh : a ≤ P M x + δ * ∑ y, P M y :=
    (hl.trans (hmax hn)).trans (Finset.inf'_le (F M) (mem_univ x))
  have ht := sum_le_sum (s:=univ) fun y _ => hu M hm y
  norm_num [Vtx] at ht
  linarith only [hh,mul_le_mul_of_nonneg_left ht hd.le]

end C24.Frontier.PurePair
end

