import Wave2.SmallBank

/-! In each binary query exactly one sector gives the right bit with
certainty. The other sector has zero signed expectation. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24.Small

variable (e : Edges 5) (F : Family)

def first (i : Fin 5) (a : Fin 5 × W 4) : Test Bool (Fin 2) :=
  if i = a.1 then proj pauli 0 else fun b => if e.word a.1 false i = b then 1 else 0

lemma first_pvm (i : Fin 5) (a : Fin 5 × W 4) : IsProjectivePOVM (first e i a) := by
  unfold first
  split
  · exact pauli_clifford.proj_pvm 0
  · exact const_projective _

lemma ev_first (i j : Fin 5) (s : Bool) (y : W 4) (z : W 6) (l : Fin 2) :
    ev (joinM (flags (first e i)) (flags fun _ : W 6 => proj F.G i))
      (ket (bank F j s y z) l) sgn = 1/2 * sgn (e.word j s i) := by
  rw [moment,ev_L,R,ev_flags]
  have he : ev (proj F.G i) (ket (F.V j s) l) sgn =
      if i = j then sgn s else 0 := by
    rw [ev,proj_pay]
    exact F.energy j s l i
  rw [he]
  by_cases h : i = j
  · subst i
    simp only [first,ite_true,ev_fair,zero_add,e.self]
  · have ht : (ket (1 : Op (Fin 2)) l).trace = 1 :=
      trace_col (V := (1 : Op (Fin 2))) (by simp) l
    simp only [first,ite_eq_right h,ev_const_bit ht,add_zero,e.other j s i h]

def middle (i : Fin 6) (z : W 6) : Test Bool (Fin 4) :=
  fun b => if z i = b then 1 else 0

lemma ev_middle (i : Fin 6) (j : Fin 5) (s : Bool) (y : W 4) (z : W 6) (l : Fin 2) :
    ev (joinM (flags fun _ : Fin 5 × W 4 => proj pauli 0) (flags (middle i)))
      (ket (bank F j s y z) l) sgn = 1/2 * sgn (z i) := by
  rw [moment,ev_L,ev_fair,zero_add,R,ev_flags]
  exact congrArg (fun t : ℝ => 1/2 * t) (ev_const_bit (S := ket (F.V j s) l)
    (trace_col (F.iso j s) l) (z i))

def last (i : Fin 5) (a : Fin 5 × W 4) : Test Bool (Fin 2) :=
  basisBit fun l => pack (l,a.2) i

lemma ev_last (i j : Fin 5) (s : Bool) (y : W 4) (z : W 6) (l : Fin 2) :
    ev (joinM (flags (last i)) fair)
      (ket (bank F j s y z) l) sgn = 1/2 * sgn (pack (l,y) i) := by
  rw [moment,ev_L,last,ev_bit,fair_ev,add_zero]

lemma readout (i : Fin 16) :
    ∃ M : Test Bool Space, IsProjectivePOVM M ∧
      ∀ u, ev M (code F u) sgn = 1/2 * sgn (word e u i) := by
  induction i using Fin.addCases (m := 5) (n := 6+5) with
  | left i =>
    refine ⟨_,(IsProjectivePOVM.flags (first_pvm e i)).joinM
      (IsProjectivePOVM.flags fun _ : W 6 => F.hg.proj_pvm i),?_⟩
    rintro ⟨j,s,y,z,l⟩
    rw [code,ev_first,word,Fin.append_left]
  | right i =>
    induction i using Fin.addCases (m := 6) (n := 5) with
    | left i =>
      have h (z : W 6) : IsProjectivePOVM (middle i z) := const_projective _
      refine ⟨_,(IsProjectivePOVM.flags fun _ : Fin 5 × W 4 =>
        pauli_clifford.proj_pvm 0).joinM (IsProjectivePOVM.flags h),?_⟩
      rintro ⟨j,s,y,z,l⟩
      rw [code,ev_middle,word,Fin.append_right,Fin.append_left]
    | right i =>
      have h (a : Fin 5 × W 4) : IsProjectivePOVM (last i a) := basisBit_projective _
      refine ⟨_,(IsProjectivePOVM.flags h).joinM fair_projective,?_⟩
      rintro ⟨j,s,y,z,l⟩
      rw [code,ev_last,word,Fin.append_right,Fin.append_right]

lemma sharp : Sharp (word e) (code F) (3/4) := by
  have hn : ∀ u, state (code F u) := by
    rintro ⟨j,s,y,z,l⟩
    exact ⟨⟨_,rfl⟩,norm F j s y z l⟩
  refine ⟨hn,fun i => ?_⟩
  obtain ⟨M,hm,he⟩ := readout e F i
  refine ⟨M,hm,fun u => ?_⟩
  have h := binary_score hm.1 (hn u).2 (word e u i)
  rw [he,mul_left_comm,sgn_mul_self] at h
  linarith

end C24.Small
end
