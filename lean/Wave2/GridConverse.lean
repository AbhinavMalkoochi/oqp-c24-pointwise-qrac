import Wave2.GridCode

/-! A uniform average over the actual input words removes every off-diagonal
block. Resampling the missing slot gives one complete Clifford ensemble. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24.Grid
set_option synthInstance.maxSize 512

variable {r k d : ℕ} [NeZero k] [NeZero d] {D Y : Type}
  [Fintype D] [DecidableEq D] [Fintype Y]
variable (F : Frames k d D)

lemma grid_average (M : Test Y (Space r k d D)) (s : Bool) (f : Key r k → Y → ℝ) :
    ∑ u : Label r k d, ev M (code F (u,s)) (f u.1) =
      (r:ℝ)⁻¹ * ∑ a, ∑ u : Label r k d, ev (pull (tag a) M)
        (pureV (component F u s a)) (f u.1) := by
  simp only [code,uniformRow_state,ev_smul,Fintype.card_fin,← Finset.mul_sum]
  congr 1
  apply dephase_entries M (fun u : Label r k d => component F u s) (fun u => f u.1)
  exact fun a b hab => ⟨flip a b,fun u => ⟨rfl,cancel F s a b hab u⟩⟩

def diff (M : Test Y (Block r k d D)) (a : Fin r) (π : Key r k → Y → Bool)
    (u : Label r k d) : ℝ :=
  ev M (pureV (component F u false a)) (fun y => sgn (π u.1 y)) -
  ev M (pureV (component F u true a)) (fun y => sgn (π u.1 y))

lemma slice (M : Test Y (Block r k d D)) (a : Fin r) (π : Key r k → Y → Bool)
    (u : Label r k d) (j : Fin k) :
    ∑ l, diff F M a π (refresh u a j l) =
      ev (pull (tag (mask a u)) M) (F.G j) (fun y => sgn (π (Function.update u.1 a j) y)) := by
  simp only [diff,component_state,diag_lift,mask_refresh]
  simp only [refresh,Function.update_self]
  rw [sum_sub_distrib,ev_of_sum,ev_of_sum]
  have hs (s : Bool) : (∑ l, pureV ((F.V j s).col l)) = proj F.G j s :=
    (avg_eq (F.V j s)).symm.trans (F.span j s)
  rw [hs,hs,ev_proj]

lemma dir_bound {M : Test Y (Block r k d D)} (hM : IsPOVM M)
    (a : Fin r) (π : Key r k → Y → Bool) :
    ∑ u, diff F M a π u ≤ (Fintype.card (Label r k d) : ℝ) * (2 / √(k : ℝ)) := by
  have hk : 0 < k := NeZero.pos _
  have hd : 0 < d := NeZero.pos _
  have hs (u : Label r k d) : ∑ j, ∑ l, diff F M a π (refresh u a j l) ≤
      √(k:ℝ) * Fintype.card D := by
    simp_rw [slice]
    exact cliff_bound F.hg (hM.pull (tag_iso (mask a u)))
      (fun y j => π (Function.update u.1 a j) y)
  have hh := sum_le_sum (s := univ) (fun u _ => hs u)
  rw [refresh_sum,sum_const,card_univ,nsmul_eq_mul,F.hc] at hh
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (k:ℝ) * d)
  apply hh.trans_eq
  push_cast
  field_simp
  ring_nf
  rw [Real.sq_sqrt (by positivity)]

lemma converse [NeZero r] {M : Test Y (Space r k d D)} (hM : IsPOVM M)
    (π : Key r k → Y → Bool) :
    ∃ u : Label r k d, ∃ s, sgn s * ev M (code F (u,s)) (fun y => sgn (π u.1 y))
      ≤ 1 / √(k:ℝ) := by
  by_contra! bad
  let count : ℝ := Fintype.card (Label r k d)
  let f (j : Key r k) (y : Y) := sgn (π j y)
  have he (s : Bool) : count * (1 / √(k:ℝ)) <
      sgn s * ((r:ℝ)⁻¹ * ∑ a, ∑ u : Label r k d, ev (pull (tag a) M)
        (pureV (component F u s a)) (f u.1)) := by
    rw [← grid_average,Finset.mul_sum]
    calc
      _ = ∑ _u : Label r k d, (1 / √(k:ℝ)) := by rw [sum_const,card_univ,nsmul_eq_mul]
      _ < _ := sum_lt_sum_of_nonempty univ_nonempty fun u _ => bad u s
  have h1 := he false
  have h2 := he true
  rw [sgn_false,one_mul] at h1
  rw [sgn_true,neg_one_mul] at h2
  have hr : 0 < r := NeZero.pos _
  have ht : (r:ℝ)⁻¹ * (∑ a, ∑ u, diff F (pull (tag a) M) a π u) ≤ count * (2/√(k:ℝ)) := by
    rw [← div_eq_inv_mul,div_le_iff₀ (by positivity),mul_comm _ (r:ℝ)]
    calc
      _ ≤ ∑ _a : Fin r, count * (2/√(k:ℝ)) :=
        sum_le_sum fun a _ => dir_bound F (hM.pull (tag_iso a)) a π
      _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp only [diff,sum_sub_distrib] at ht
  unfold f at h1 h2
  rw [show (2:ℝ)/√(k:ℝ) = 1/√(k:ℝ) + 1/√(k:ℝ) by ring, mul_add, mul_sub,
    sub_eq_add_neg] at ht
  exact ht.not_gt (add_lt_add h1 h2)

end C24.Grid
end
