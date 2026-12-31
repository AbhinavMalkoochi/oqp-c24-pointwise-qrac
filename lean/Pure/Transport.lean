import Pure.Filler
import Pure.Project
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24
set_option linter.unusedSectionVars false
variable {D E Y I : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
    [Fintype Y] {n m : ℕ} {p b : ℝ}

def state (R : Op D) := (∃ v : D → ℂ, R = vecMulVec v (star v)) ∧ R.trace = 1
lemma UnitBank.state {Z : Type} {U : Bank D Z} (h : UnitBank U) (z : Z) :
    C24.state (ket U z) := ⟨⟨_,rfl⟩,h z⟩

def liftR (U : Bank E D) (R : Op D) := U * R * Uᴴ
lemma state.lift {U : Bank E D} {R : Op D} (h : state R) (hu : Uᴴ * U = 1) :
    state (liftR U R) := by
  obtain ⟨⟨v,rfl⟩,ht⟩ := h
  let V : Bank D Unit := Matrix.of fun i _ => v i
  have hv : UnitBank V := fun _ => ht
  change state (U * ket V () * Uᴴ)
  rw [← ket_mul]
  exact (hv.mul hu).state ()

def score (x : W n) (i : Fin n) (M : Test (W n) D) (R : Op D) :=
  sgn (x i) * ev M R (fun y => sgn (y i))

/-- A separate decoder can return a word, of which only the requested bit is scored. -/
structure Performance (x : I → W n) (R : I → Op D) (p b : ℝ) : Prop where
  norm : ∀ u, state (R u)
  sep : ∀ i, ∃ M : Test (W n) D, IsPOVM M ∧ ∀ u, 2*p-1 ≤ score (x u) i M (R u)
  joint : ∃ M : Test (W n) D, IsPOVM M ∧ ∀ u i, min (2*p-1) b ≤ score (x u) i M (R u)
  bound : ∀ M : Test (W n) D, IsPOVM M → ∃ u i, score (x u) i M (R u) ≤ b

lemma score_lift (x : W n) (i : Fin n) (M : Test (W n) E) (U : Bank E D) (R : Op D) :
    score x i M (liftR U R) = score x i (pull U M) R := by
  rw [score,score,ev_pull]; rfl

lemma ev_left (M : Test Y D) (N : Test Y E) (R : Op D) (f : Y → ℝ) :
    ev (joinM M N) (liftR (inc (Sum.inl : D → D ⊕ E)) R) f = ev M R f := by
  rw [liftR,←ev_pull]
  have h : pull (inc Sum.inl) (joinM M N) = M := by
    funext y
    rw [pull,inc_pull]
    rfl
  rw [h]

lemma ev_right (M : Test Y D) (N : Test Y E) (R : Op E) (f : Y → ℝ) :
    ev (joinM M N) (liftR (inc (Sum.inr : E → D ⊕ E)) R) f = ev N R f := by
  rw [liftR,←ev_pull]
  have h : pull (inc Sum.inr) (joinM M N) = N := by
    funext y
    rw [pull,inc_pull]
    rfl
  rw [h]

lemma Performance.extend {x : I → W n} {R : I → Op D} (h : Performance x R p b)
    (hx : Function.Injective x) {r : ℕ} (hc : ClassicalCode n r p) :
    ∃ S : W n → Op (D ⊕ Fin (2^r)), Performance id S p b := by
  classical
  obtain ⟨U,hu,N,hn,hb⟩ := hc.pure
  let A := inc (Sum.inl : D → D ⊕ Fin (2^r))
  let B := inc (Sum.inr : Fin (2^r) → D ⊕ Fin (2^r))
  have ha : Aᴴ * A = 1 := inc_iso Sum.inl_injective
  have hd : Bᴴ * B = 1 := inc_iso Sum.inr_injective
  let S (y : W n) := if hy : ∃ u, x u = y then liftR A (R hy.choose) else liftR B (ket U y)
  have special (u : I) : S (x u) = liftR A (R u) := by
    have he : ∃ v, x v = x u := ⟨u,rfl⟩
    rw [show S (x u) = _ from dite_eq_left he,hx he.choose_spec]
  have readout (M : Test (W n) D) (i : Fin n) (v : ℝ) (hv : v ≤ 2*p-1)
      (hm : ∀ u, v ≤ score (x u) i M (R u)) (y : W n) :
      v ≤ score y i (joinM M N) (S y) := by
    unfold S
    split_ifs with hy
    · rw [score,ev_left]
      have hv := hm hy.choose
      rw [hy.choose_spec] at hv
      exact hv
    · rw [score,ev_right]
      exact hv.trans (hb y i)
  refine ⟨S,?_,?_,?_,?_⟩
  · intro y
    unfold S
    split
    · exact (h.norm _).lift ha
    · exact (hu.state _).lift hd
  · intro i
    obtain ⟨M,hm,hs⟩ := h.sep i
    exact ⟨_,hm.joinM hn,readout M i _ le_rfl hs⟩
  · obtain ⟨M,hm,hs⟩ := h.joint
    exact ⟨_,hm.joinM hn,fun y i => readout M i _ (min_le_left _ _) (fun u => hs u i) y⟩
  · intro M hm
    obtain ⟨u,i,hi⟩ := h.bound _ (hm.pull ha)
    exact ⟨x u,i,by rw [special,score_lift]; exact hi⟩

/-- On the unused subspace return a uniform random word. Each queried marginal is fair. -/
def fair (n : ℕ) (D : Type) [DecidableEq D] : Test (W n) D :=
  fun _ => ((2:ℝ)^n)⁻¹ • 1
lemma fair_povm : IsPOVM (fair n D) where
  posSemidef _ := PosSemidef.one.smul (by positivity)
  sum_eq_one := by
    simp only [fair,sum_const,card_univ,card_words,← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
    push_cast
    rw [mul_inv_cancel₀ (by positivity),one_smul]

lemma fair_bit (i : Fin n) : pay (fair n D) (fun y => sgn (y i)) = 0 := by
  unfold pay fair
  rw [← Finset.sum_smul,sum_sgn_n,zero_smul]

lemma Performance.pad {R : W n → Op D} (h : Performance id R p b) (E : Type)
    [Fintype E] [DecidableEq E] :
    ∃ S : W n → Op (D ⊕ E), Performance id S p b := by
  let A := inc (Sum.inl : D → D ⊕ E)
  have ha : Aᴴ * A = 1 := inc_iso Sum.inl_injective
  refine ⟨fun x => liftR A (R x),fun x => (h.norm x).lift ha,?_,?_,?_⟩
  · intro i
    obtain ⟨M,hm,hb⟩ := h.sep i
    exact ⟨_,hm.joinM (fair_povm (D := E)), fun x => by rw [score,ev_left]; exact hb x⟩
  · obtain ⟨M,hm,hb⟩ := h.joint
    exact ⟨_,hm.joinM (fair_povm (D := E)), fun x i => by rw [score,ev_left]; exact hb x i⟩
  · intro M hm
    obtain ⟨x,i,hi⟩ := h.bound _ (hm.pull ha)
    exact ⟨x,i,by rw [score_lift]; exact hi⟩

lemma Performance.changeBasis {R : W n → Op D} (h : Performance id R p b) (e : D ≃ E) :
    Performance id (fun x => liftR (inc e) (R x)) p b := by
  let A := inc e
  have ha : Aᴴ * A = 1 := inc_iso e.injective
  have ht : A * Aᴴ = 1 := by
    have he : Aᴴ = inc e.symm := by
      ext i j
      simp [A,inc,e.eq_symm_apply,eq_comm]
    simpa only [conjTranspose_conjTranspose] using
      (show Aᴴᴴ * Aᴴ = 1 by rw [he,inc_iso e.symm.injective])
  have he (M : Test (W n) D) (x : W n) (i : Fin n) :
      score x i (pull Aᴴ M) (liftR A (R x)) = score x i M (R x) := by
    rw [score_lift]
    have e' : pull A (pull Aᴴ M) = M := by
      funext y
      simp only [pull,conjTranspose_conjTranspose,← Matrix.mul_assoc,ha,Matrix.one_mul]
      rw [Matrix.mul_assoc,ha,Matrix.mul_one]
    rw [e']
  refine ⟨fun x => (h.norm x).lift ha,?_,?_,?_⟩
  · intro i
    obtain ⟨M,hm,hb⟩ := h.sep i
    exact ⟨_,hm.pull (U := Aᴴ) (by rw [conjTranspose_conjTranspose,ht]),
      fun x => by rw [id_eq,he]; exact hb x⟩
  · obtain ⟨M,hm,hb⟩ := h.joint
    exact ⟨_,hm.pull (U := Aᴴ) (by rw [conjTranspose_conjTranspose,ht]),
      fun x i => by rw [id_eq,he]; exact hb x i⟩
  · intro M hm
    obtain ⟨x,i,hi⟩ := h.bound _ (hm.pull ha)
    exact ⟨x,i,by rw [score_lift]; exact hi⟩

lemma Performance.relabel {R : W n → Op D} (h : Performance id R p b) (e : D ≃ E) :
    ∃ S : W n → Op E, Performance id S p b := by
  exact ⟨_,h.changeBasis e⟩

lemma state.pure {R : Op (W m)} (h : state R) : IsPureState R := by
  obtain ⟨⟨v,rfl⟩,ht⟩ := h
  rw [pure_trace] at ht
  exact ⟨v,by exact_mod_cast ht,rfl⟩

lemma score_bias {R : W n → Op D} {M : Test (W n) D} (h : IsPOVM M)
    {x : W n} (hr : (R x).trace = 1) (i : Fin n) :
    score x i M (R x) = bias M R x i := by
  rw [score,ev_sum,Finset.mul_sum,bias_eq_sum h.sum_eq_one hr]
  simp only [mul_assoc]

lemma Performance.toPure {R : W n → Op (W m)} (h : Performance id R p b) :
    IsPureQRAC n m p R := by
  refine ⟨fun x => (h.norm x).pure,fun i => ?_⟩
  obtain ⟨M,hm,hb⟩ := h.sep i
  let N := send M (fun y => y i)
  have hn : IsPOVM N := hm.send _
  refine ⟨N,hn,fun x => ?_⟩
  have hs : 2*p-1 ≤ sgn (x i) * ev N (R x) sgn := by
    rw [show N = send M (fun y => y i) by rfl,ev_send]
    exact hb x
  rw [ev_sum,Fintype.sum_bool,sgn_true,sgn_false] at hs
  have ht := sum_trace_mul hn.sum_eq_one (h.norm x).2
  rw [Fintype.sum_bool] at ht
  cases he : x i <;> rw [he] at hs <;> simp only [sgn_true,sgn_false] at hs <;> linarith

theorem Performance.fit {R : W n → Op D} (h : Performance id R p b)
    (hc : Fintype.card D ≤ 2^m) :
    ∃ S : W n → Op (W m), Performance id S p b := by
  obtain ⟨S,hs⟩ := h.pad (Fin (2^m - Fintype.card D))
  exact hs.relabel (Fintype.equivOfCardEq (by simp [W,Nat.add_sub_of_le hc]))
end C24
end
