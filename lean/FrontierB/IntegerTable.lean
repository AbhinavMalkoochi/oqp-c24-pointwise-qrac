import Frontier.Rays

/-! Exact readout of integer vectors by products of integer reflections. Every
test is a coordinate projection conjugated by reflections `1-2wwᵀ/|w|²`, so it is
an orthogonal projection whatever the integers are. Success is an inequality
between integers, checked by the kernel. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24
namespace FrontierB.Table
open Frontier

/-- Reflections, the number of selected coordinates, and the bit they announce. -/
structure Reader where
  refl : List (List ℤ)
  rank : ℕ
  pos : Bool

def dotZ (a b : List ℤ) : ℤ := (List.zipWith (· * ·) a b).sum
/-- The reflection of `v` in `w`, scaled by `|w|²`. -/
def bounce (w v : List ℤ) : List ℤ :=
  let n := dotZ w w
  let c := 2*dotZ w v
  List.zipWith (fun a b => n*b-c*a) w v

/-- Integer form of `num/den ≤` probability of reading `s`. -/
noncomputable def good (num den : ℤ) (r : ℕ) (pos s : Bool) (d : ℕ) : List (List ℤ) → List ℤ → Bool
  | [],v =>
    let a := dotZ (v.take r) (v.take r)
    let b := dotZ (v.drop r) (v.drop r)
    v.length == d && decide (0 < a+b) &&
      decide (num*(a+b) ≤ den*(if s=pos then a else b))
  | w::ws,v => w.length == d && v.length == d && decide (0 < dotZ w w) &&
      good num den r pos s d ws (bounce w v)

variable {d : ℕ}
def vecOf (d : ℕ) (l : List ℤ) : Fin d → ℂ := fun a => ((l.getD a 0:ℤ):ℂ)

lemma dot_sum (a b : List ℤ) (ha : a.length=d) (hb : b.length=d) :
    dotZ a b = ∑ i : Fin d, a.getD i 0*b.getD i 0 := by
  induction d generalizing a b with
  | zero => simp [dotZ,List.length_eq_zero_iff.mp ha]
  | succ d ih =>
    obtain ⟨x,a,rfl⟩ := List.exists_cons_of_length_eq_add_one ha
    obtain ⟨y,b,rfl⟩ := List.exists_cons_of_length_eq_add_one hb
    rw [Fin.sum_univ_succ]
    have h := ih a b (by simpa using ha) (by simpa using hb)
    simp only [dotZ,List.zipWith_cons_cons,List.sum_cons] at h ⊢
    rw [h]
    simp

lemma star_dot (a b : List ℤ) (ha : a.length=d) (hb : b.length=d) :
    star (vecOf d a) ⬝ᵥ vecOf d b = ((dotZ a b:ℝ):ℂ) := by
  rw [dot_sum a b ha hb]
  simp [dotProduct,vecOf]

lemma bounce_length (w v : List ℤ) (hw : w.length=d) (hv : v.length=d) :
    (bounce w v).length=d := by simp [bounce,hw,hv]

lemma bounce_vec (w v : List ℤ) (hw : w.length=d) (hv : v.length=d) :
    vecOf d (bounce w v) =
      (dotZ w w:ℂ) • vecOf d v - (2*dotZ w v:ℂ) • vecOf d w := by
  funext i
  have h1 : (i:ℕ) < w.length := hw ▸ i.2
  have h2 : (i:ℕ) < v.length := hv ▸ i.2
  simp [vecOf,bounce,h1,h2]

/-- The normalized reflection. -/
def mirror (d : ℕ) (w : List ℤ) : Op (Fin d) := 1 - (2:ℝ) • ray (vecOf d w) (dotZ w w)

lemma mirror_herm (w : List ℤ) : (mirror d w).IsHermitian :=
  isHermitian_one.sub (hermScale (ray_herm _ _) _)

lemma mirror_sq (w : List ℤ) (hw : w.length=d) (hp : 0 < dotZ w w) :
    mirror d w*mirror d w = 1 := by
  have h := ray_proj (k := (dotZ w w:ℝ)) (by exact_mod_cast hp) (star_dot w w hw hw)
  rw [mirror,sub_mul,mul_sub,mul_sub,Matrix.one_mul,Matrix.one_mul,Matrix.mul_one,
    smul_mul_smul_comm,h]
  module

lemma mirror_vec (w v : List ℤ) (hw : w.length=d) (hv : v.length=d) (hp : 0 < dotZ w w) :
    mirror d w *ᵥ vecOf d v = ((dotZ w w:ℝ)⁻¹:ℝ) • vecOf d (bounce w v) := by
  have hc : (dotZ w w:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [bounce_vec w v hw hv,mirror,sub_mulVec,one_mulVec,smul_mulVec,ray,smul_mulVec,pureV,
    vecMulVec_mulVec,star_dot w v hw hv]
  funext i
  simp only [Pi.sub_apply,Pi.smul_apply,Complex.real_smul,smul_eq_mul,MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op]
  push_cast
  field_simp

def chop (r : ℕ) : Op (Fin d) := diagonal fun i => if (i:ℕ) < r then 1 else 0
noncomputable def proj (d r : ℕ) : List (List ℤ) → Op (Fin d)
  | [] => chop r
  | w::ws => mirror d w*proj d r ws*mirror d w

lemma proj_herm (r : ℕ) (ws : List (List ℤ)) : (proj d r ws).IsHermitian := by
  induction ws with
  | nil =>
    rw [proj,chop,IsHermitian,diagonal_conjTranspose]
    congr 1
    funext i
    simp only [Pi.star_apply]
    split <;> simp
  | cons w ws ih =>
    rw [proj,IsHermitian,conjTranspose_mul,conjTranspose_mul,ih.eq,(mirror_herm w).eq,
      Matrix.mul_assoc]

lemma proj_sq (r : ℕ) (ws : List (List ℤ))
    (h : ∀ w ∈ ws, w.length=d ∧ 0 < dotZ w w) : proj d r ws*proj d r ws = proj d r ws := by
  induction ws with
  | nil =>
    rw [proj,chop,diagonal_mul_diagonal]
    congr 1
    funext i
    split <;> simp
  | cons w ws ih =>
    have hw := h w (by simp)
    have hs := ih fun v hv => h v (by simp [hv])
    have hm := mirror_sq w hw.1 hw.2
    calc
      _ = mirror d w*(proj d r ws*(mirror d w*mirror d w)*proj d r ws)*mirror d w := by
        rw [proj]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hm,Matrix.mul_one,hs,proj]

/-- Conjugation of a state by a reflection. -/
lemma mirror_ray (w v : List ℤ) (hw : w.length=d) (hv : v.length=d) (hp : 0 < dotZ w w)
    (k : ℝ) : mirror d w*ray (vecOf d v) k*mirror d w =
      ray (vecOf d (bounce w v)) ((dotZ w w:ℝ)^2*k) := by
  have h : mirror d w*pureV (vecOf d v)*mirror d w = pureV (mirror d w *ᵥ vecOf d v) := by
    rw [pureV,pureV,mul_vecMulVec,vecMulVec_mul,star_mulVec,(mirror_herm w).eq]
  rw [ray,Matrix.mul_smul,Matrix.smul_mul,h,mirror_vec w v hw hv hp,pureV_scale,ray,smul_smul]
  congr 1
  rw [mul_inv,inv_pow,mul_comm]

lemma bounce_norm (w v : List ℤ) (hw : w.length=d) (hv : v.length=d) :
    dotZ (bounce w v) (bounce w v) = (dotZ w w)^2*dotZ v v := by
  have h1 := dot_sum _ _ (bounce_length w v hw hv) (bounce_length w v hw hv)
  have he (i : Fin d) : (bounce w v).getD i 0 =
      dotZ w w*v.getD i 0-2*dotZ w v*w.getD i 0 := by
    have h1 : (i:ℕ) < w.length := hw ▸ i.2
    have h2 : (i:ℕ) < v.length := hv ▸ i.2
    simp [bounce,h1,h2]
  rw [h1]
  simp only [he]
  have e : ∑ i : Fin d, (dotZ w w*v.getD i 0-2*dotZ w v*w.getD i 0)*
      (dotZ w w*v.getD i 0-2*dotZ w v*w.getD i 0) =
      (dotZ w w)^2*(∑ i : Fin d, v.getD i 0*v.getD i 0) -
      4*dotZ w w*dotZ w v*(∑ i : Fin d, w.getD i 0*v.getD i 0) +
      4*(dotZ w v)^2*(∑ i : Fin d, w.getD i 0*w.getD i 0) := by
    simp only [Finset.mul_sum,← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [e,← dot_sum v v hv hv,← dot_sum w v hw hv,← dot_sum w w hw hw]
  ring

lemma split_dot (v : List ℤ) (r : ℕ) (hv : v.length=d) :
    dotZ (v.take r) (v.take r) = ∑ i : Fin d, (if (i:ℕ)<r then v.getD i 0*v.getD i 0 else 0) ∧
    dotZ (v.take r) (v.take r)+dotZ (v.drop r) (v.drop r) = dotZ v v := by
  constructor
  · induction v generalizing d r with
    | nil => subst hv; simp [dotZ]
    | cons a v ih =>
      subst hv
      rw [show (a::v).length = v.length+1 from rfl,Fin.sum_univ_succ]
      cases r with
      | zero => simp [dotZ]
      | succ r =>
        have h := ih r rfl
        simp only [dotZ,List.take_succ_cons,List.zipWith_cons_cons,List.sum_cons] at h ⊢
        rw [h]
        simp
  · induction v generalizing d r with
    | nil => simp [dotZ]
    | cons a v ih =>
      cases r with
      | zero => simp [dotZ]
      | succ r =>
        have h := ih r rfl
        simp only [dotZ,List.take_succ_cons,List.drop_succ_cons,List.zipWith_cons_cons,
          List.sum_cons] at h ⊢
        linarith only [h]

lemma chop_prob (v : List ℤ) (r : ℕ) (hv : v.length=d) :
    (chop (d := d) r*ray (vecOf d v) (dotZ v v)).trace.re =
      (dotZ v v:ℝ)⁻¹*dotZ (v.take r) (v.take r) := by
  rw [(split_dot v r hv).1,ray,Matrix.mul_smul,trace_smul,Complex.smul_re,smul_eq_mul]
  congr 1
  simp only [trace,chop,diag_apply,diagonal_mul,pureV,vecMulVec_apply,vecOf,Pi.star_apply]
  rw [Complex.re_sum]
  push_cast
  refine sum_congr rfl fun i _ => ?_
  split <;> simp

/-- The integer check bounds the exact success probability. -/
lemma good_sound {num den : ℤ} {r : ℕ} {pos s : Bool} (hd : 0 < den) (ws : List (List ℤ))
    (v : List ℤ) (h : good num den r pos s d ws v = true) :
    v.length=d ∧ 0 < dotZ v v ∧ (∀ w ∈ ws, w.length=d ∧ 0 < dotZ w w) ∧
      (num/den:ℝ) ≤ (yes (proj d r ws) (decide (s=pos))*ray (vecOf d v) (dotZ v v)).trace.re := by
  induction ws generalizing v with
  | nil =>
    simp only [good,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    obtain ⟨⟨hv,h0⟩,h1⟩ := h
    have hs := (split_dot v r hv).2
    rw [hs] at h0 h1
    refine ⟨hv,h0,by simp,?_⟩
    have h0' : (0:ℝ) < dotZ v v := by exact_mod_cast h0
    have hd' : (0:ℝ) < den := by exact_mod_cast hd
    have hs' : (dotZ (v.take r) (v.take r):ℝ)+dotZ (v.drop r) (v.drop r) = dotZ v v := by
      exact_mod_cast hs
    have ht := (ray_state h0' (star_dot v v hv hv)).2
    apply yes_correct ht
    have h1' : (num:ℝ)*dotZ v v ≤ den*(if s=pos then dotZ (v.take r) (v.take r)
        else dotZ (v.drop r) (v.drop r):ℤ) := by exact_mod_cast h1
    rw [proj,chop_prob v r hv]
    by_cases hq : s=pos
    · simp only [hq,decide_true,↓reduceIte] at h1' ⊢
      rw [inv_mul_eq_div,div_le_div_iff₀ hd' h0']
      linarith only [h1']
    · simp only [hq,decide_false,Bool.false_eq_true,↓reduceIte] at h1' ⊢
      rw [inv_mul_eq_div,le_sub_iff_add_le,div_add_div _ _ h0'.ne' hd'.ne',div_le_one (by positivity)]
      nlinarith only [h1',hs',hd']
  | cons w ws ih =>
    simp only [good,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    obtain ⟨⟨⟨hw,hv⟩,hp⟩,h⟩ := h
    obtain ⟨_,h2,h3,h4⟩ := ih _ h
    rw [bounce_norm w v hw hv] at h2 h4
    have hv0 : 0 < dotZ v v := pos_of_mul_pos_right h2 (sq_nonneg _)
    refine ⟨hv,hv0,by simpa [hw,hp] using h3,h4.trans_eq ?_⟩
    push_cast
    rw [← mirror_ray w v hw hv hp,← Matrix.mul_assoc,← Matrix.mul_assoc]
    have hm := mirror_sq w hw hp
    have hy : yes (proj d r (w::ws)) (decide (s=pos)) =
        mirror d w*yes (proj d r ws) (decide (s=pos))*mirror d w := by
      cases decide (s=pos)
      · change 1-proj d r (w::ws) = mirror d w*(1-proj d r ws)*mirror d w
        rw [mul_sub,Matrix.mul_one,sub_mul,hm,proj]
      · rfl
    rw [hy,trace_mul_comm,← Matrix.mul_assoc,← Matrix.mul_assoc]

def codeOf (d : ℕ) (rows : List (List ℤ)) (x : ℕ) : Op (Fin d) :=
  ray (vecOf d (rows.getD x [])) (dotZ (rows.getD x []) (rows.getD x []))
def wordOf (n : ℕ) (words : List ℕ) (x : ℕ) : W n := fun i => (words.getD x 0).testBit i

/-- The finite check of a table. -/
def passes (num den : ℤ) (n d N : ℕ) (rows : List (List ℤ)) (words : List ℕ)
    (tests : List Reader) : Bool :=
  (List.range n).all fun i => (List.range N).all fun x =>
    let t := tests.getD i ⟨[],0,true⟩
    good num den t.rank t.pos ((words.getD x 0).testBit i) d t.refl (rows.getD x [])

theorem sharp {num den : ℤ} {n d N : ℕ} {rows : List (List ℤ)} {words : List ℕ}
    {tests : List Reader} (hd : 0 < den) (hn : 0 < n) (hN : 0 < N)
    (h : passes num den n d N rows words tests = true) :
    Sharp (fun x : Fin N => wordOf n words x) (fun x : Fin N => codeOf d rows x) (num/den) := by
  have hg (i : Fin n) (x : Fin N) := good_sound hd _ _
    (List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_range.mpr i.2)) x
      (List.mem_range.mpr x.2))
  refine ⟨fun x => ?_,fun i => ?_⟩
  · obtain ⟨h1,h2,_⟩ := hg ⟨0,hn⟩ x
    exact ray_state (by exact_mod_cast h2) (star_dot _ _ h1 h1)
  · let t := tests.getD i ⟨[],0,true⟩
    have hp := yes_projective (proj_herm (d := d) t.rank t.refl)
      (proj_sq _ _ (hg i ⟨0,hN⟩).2.2.1)
    refine ⟨fun s => yes (proj d t.rank t.refl) (decide (s=t.pos)),⟨⟨fun s => hp.1.posSemidef _,?_⟩,
      fun s => hp.2 _⟩,fun x => (hg i x).2.2.2⟩
    have hs := hp.1.sum_eq_one
    rw [Fintype.sum_bool] at hs ⊢
    cases t.pos <;> simp only [decide_true,Bool.false_eq_true,Bool.true_eq_false,decide_false]
    · rw [add_comm]; exact hs
    · exact hs

end FrontierB.Table
end C24
end
