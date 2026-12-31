import Frontier.Amplitude

/-! A projective readout of the four orthonormal columns. The orthogonal
complement is included in the first outcome. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24.Frontier.PurePair
open Allocation
variable {D : Type} [Fintype D] [DecidableEq D] {T : Bank D Vtx}

def rest (T : Bank D Vtx) := 1 - T*Tᴴ
def read (T : Bank D Vtx) (y : Vtx) :=
  T * compBasis Vtx y * Tᴴ + if y=0 then rest T else 0

lemma read_pvm (ht : Tᴴ*T=1) : IsProjectivePOVM (read T) := by
  have h1 : (rest T).IsHermitian := isHermitian_one.sub (posSemidef_self_mul_conjTranspose T).isHermitian
  have h2 : rest T * T = 0 := by
    rw [rest,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,ht,Matrix.mul_one,sub_self]
  have h3 : Tᴴ * rest T = 0 := by
    rw [rest,Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,ht,Matrix.one_mul,sub_self]
  have h4 : rest T * rest T = rest T := by
    conv_lhs => rhs; rw [rest]
    rw [mul_sub,Matrix.mul_one,← Matrix.mul_assoc,h2,Matrix.zero_mul,sub_zero]
  have h5 (y) : compBasis Vtx y * compBasis Vtx y = compBasis Vtx y := by
    rw [compBasis,diagonal_mul_diagonal]
    congr 1
    funext i
    split <;> simp
  refine ⟨⟨fun y => ?_,?_⟩,fun y => ?_⟩
  · apply (((basis_povm Vtx).posSemidef y).mul_mul_conjTranspose_same T).add
    split
    · exact psd_of_projection h1 h4
    · exact PosSemidef.zero
  · unfold read
    rw [sum_add_distrib,← Matrix.sum_mul,← Matrix.mul_sum,(basis_povm _).sum_eq_one,
      Matrix.mul_one,sum_ite_eq',ite_eq_left (mem_univ _),rest,add_sub_cancel]
  · let P := T * compBasis Vtx y * Tᴴ
    have hp : P*P=P := by
      unfold P
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Tᴴ T,ht,Matrix.one_mul,← Matrix.mul_assoc (compBasis Vtx y),h5]
    have hl : P * rest T = 0 := by
      unfold P
      rw [Matrix.mul_assoc,h3,Matrix.mul_zero]
    have hr : rest T * P = 0 := by
      unfold P
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,h2,Matrix.zero_mul,Matrix.zero_mul]
    change (P+if y=0 then rest T else 0)*(P+if y=0 then rest T else 0) = _
    unfold read
    split
    · rw [add_mul,mul_add,mul_add,hp,hl,hr,h4,add_zero,zero_add]
    · simpa only [add_zero] using hp

lemma read_prob (ht : Tᴴ*T=1) (L : Op Vtx) (x y : Vtx) :
    (read T y * ket (T*L) x).trace.re = ‖L y x‖^2 := by
  have he : Tᴴ * read T y * T = compBasis Vtx y := by
    have h2 : rest T * T = 0 := by
      rw [rest,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,ht,Matrix.mul_one,sub_self]
    rw [read,Matrix.mul_add,Matrix.add_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,ht,
      Matrix.one_mul,Matrix.mul_assoc,ht,Matrix.mul_one,Matrix.mul_assoc]
    split
    · rw [h2,Matrix.mul_zero,add_zero]
    · rw [Matrix.zero_mul,Matrix.mul_zero,add_zero]
  rw [ket_mul,← show liftR T (ket L x) = T * ket L x * Tᴴ from rfl,pull_prob (read T),pull,he,
    basis_prob,ket_apply,Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

lemma read_error (ht : Tᴴ*T=1) (L : Op Vtx) (x : Vtx) (i : Bit) :
    bitError (read T ∘ words.symm) (fun y => ket (T*L) (words.symm y)) (word x) i =
      ‖L (opp x) x‖^2 + ‖L (adj i x) x‖^2 := by
  rw [bitError,← words.sum_comp]
  change (∑ y, if words y i ≠ words x i then
    (read T (words.symm (words y)) * ket (T*L) (words.symm (words x))).trace.re else 0) = _
  simp only [Equiv.symm_apply_apply,read_prob ht]
  exact (wrong_sum i x (fun y => ‖L y x‖^2)).trans (add_comm _ _)

lemma word_pvm (ht : Tᴴ*T=1) : IsProjectivePOVM (read T ∘ words.symm) := by
  obtain ⟨hm,hp⟩ := read_pvm ht
  exact ⟨⟨fun _ => hm.posSemidef _,(words.symm.sum_comp _).trans hm.sum_eq_one⟩,fun _ => hp _⟩

end C24.Frontier.PurePair
end

