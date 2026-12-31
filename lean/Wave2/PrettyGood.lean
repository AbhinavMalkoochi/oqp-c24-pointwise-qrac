import Wave2.Minimax
import Wave2.Calculus

/-! A pretty-good measurement for possibly singular priors. The weighted
bias bound follows by expanding a nonnegative quadratic form. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24

variable {D Y : Type} [Fintype D] [DecidableEq D] [Fintype Y]
  {H N A B : Op D} {U : Y → Op D}

lemma support_null (hU : ∀ y, (U y).PosSemidef) (hs : ∑ y, U y = H*H)
    (hn : N.IsHermitian) (hnh : N * H = 0) (y : Y) :
    N * U y = 0 ∧ U y * N = 0 := by
  open scoped MatrixOrder in
    have hpos (z : Y) := (hU z).mul_mul_conjTranspose_same N
    have he : ∑ z, N * U z * Nᴴ = 0 := by
      rw [← Finset.sum_mul,← Finset.mul_sum,hs,← Matrix.mul_assoc,hnh,Matrix.zero_mul,Matrix.zero_mul]
    have hz : N * U y * Nᴴ = 0 :=
      le_antisymm ((single_le_sum (fun z _ => (hpos z).nonneg) (mem_univ y)).trans_eq he)
        (hpos y).nonneg
    obtain ⟨L,hL,hll⟩ := square_root (hU y)
    have hnl : N * L = 0 := self_mul_conjTranspose_eq_zero.mp (by
      rw [conjTranspose_mul,hL.isHermitian.eq,← Matrix.mul_assoc,Matrix.mul_assoc N L L,hll,hz])
    have hn' : N * U y = 0 := by rw [← hll,← Matrix.mul_assoc,hnl,Matrix.zero_mul]
    exact ⟨hn',by simpa only [conjTranspose_mul,(hU y).isHermitian.eq,hn.eq,conjTranspose_zero]
      using congrArg conjTranspose hn'⟩

lemma pretty_good [Nonempty Y] (hU : ∀ y, (U y).PosSemidef) :
    ∃ H : Op D, H.PosSemidef ∧ H*H = ∑ y, U y ∧
    ∃ M : Test Y D, IsPOVM M ∧ ∀ y, H * M y * H = U y := by
  obtain ⟨H,hH,hh⟩ := square_root (posSemidef_sum univ (fun y _ => hU y))
  obtain ⟨C,N,hC,hN,hac,hca,hi,hn⟩ := support_inverse hH
  let t := (Fintype.card Y : ℝ)⁻¹
  let M : Test Y D := fun y => C * U y * C + t • N
  refine ⟨H,hH,hh,M,⟨fun y => ?_,?_⟩,fun y => ?_⟩
  · have hp := (hU y).mul_mul_conjTranspose_same C
    rw [hC.eq] at hp
    exact hp.add (hN.smul (by unfold t; positivity))
  · unfold M t
    rw [sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,← hh,hi,sum_const,card_univ,
      ← Nat.cast_smul_eq_nsmul ℝ,smul_smul,mul_inv_cancel₀ (by positivity),one_smul,sub_add_cancel]
  · obtain ⟨h1,h2⟩ := support_null hU hh.symm hN.isHermitian hn y
    unfold M
    rw [mul_add,add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc H N,hn,Matrix.mul_zero,
      smul_zero,add_zero,← Matrix.mul_assoc,← Matrix.mul_assoc,hac,sub_mul,Matrix.one_mul,
      h1,sub_zero,Matrix.mul_assoc,hca,mul_sub,Matrix.mul_one,h2,sub_zero]

omit [Fintype D] [DecidableEq D] in
lemma pay_herm (h : ∀ y, (U y).IsHermitian) (f : Y → ℝ) : (pay U f).IsHermitian :=
  hermSum fun y _ => hermScale (h y) _

omit [DecidableEq D] in
lemma pay_sandwich (U : Test Y D) (H : Op D) (f : Y → ℝ) :
    H * pay U f * H = pay (fun y => H * U y * H) f := by
  simp only [pay,Finset.mul_sum,Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul]

omit [DecidableEq D] in
lemma trace_square_nonneg {A : Op D} (ha : A.IsHermitian) :
    0 ≤ (A * A).trace.re :=
  (Complex.le_def.mp (hermSquare ha).trace_nonneg).1

lemma reflect_trace (ha : A.IsHermitian) (hA : A*A = 1) (hh : H.IsHermitian) :
    (A * H * A * H).trace.re ≤ (H * H).trace.re := by
  have hm : (A*H*A).IsHermitian := by
    rw [IsHermitian,conjTranspose_mul,conjTranspose_mul,ha.eq,hh.eq,Matrix.mul_assoc]
  have he : (A*H*A*(A*H*A)).trace = (H*H).trace := by
    have he' : A*H*A*(A*H*A) = A*(H*H)*A := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc A A,hA,Matrix.one_mul]
    rw [he',trace_mul_cycle,hA,Matrix.one_mul]
  have hp := trace_square_nonneg (hh.sub hm)
  rw [sub_mul,mul_sub,mul_sub,trace_sub,trace_sub,trace_sub,he,trace_mul_comm H (A*H*A),
    Complex.sub_re,Complex.sub_re,Complex.sub_re] at hp
  linarith

/-- Completion of the square for the binary coarse-graining. -/
lemma pgm_inequality (ha : A.IsHermitian) (hA : A*A = 1)
    (hb : B.IsHermitian) (hh : H.PosSemidef) (b : ℝ) :
    2*b*(A*(H*B*H)).trace.re - b^2*(H*H).trace.re ≤ (B*(H*B*H)).trace.re := by
  let Z := B - b • A
  have hz : Z.IsHermitian := hb.sub (hermScale ha _)
  have hp := trace_mul_nonneg (hh.mul_mul_conjTranspose_same Z) hh
  rw [hz.eq] at hp
  unfold Z at hp
  have he : (B*H*A*H).trace = (A*H*B*H).trace := by
    rw [Matrix.mul_assoc (B*H),trace_mul_comm,Matrix.mul_assoc (A*H)]
  simp only [sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,trace_sub,trace_smul,
    Complex.sub_re,Complex.smul_re,smul_eq_mul,he] at hp
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc A H,← Matrix.mul_assoc B,← Matrix.mul_assoc B H]
  linarith only [hp,mul_le_mul_of_nonneg_left (reflect_trace ha hA hh.isHermitian) (sq_nonneg b)]

end C24
end
