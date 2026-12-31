import Frontier.NineBank

/-! Nine binary projective measurements on the special block. -/
open Matrix Finset
open scoped ComplexOrder Kronecker
noncomputable section
namespace C24.Frontier.Nine
set_option synthInstance.maxSize 512
variable (e : Edges 5) (F : Family) (i j : Fin 5) (s : Bool) (a : Fin 2) (z : Z)

def pre (j : Fin 5) : Test Bool (Fin 2) :=
  if i=j then proj pauli 0 else det (Fin 2) (e.word j false i)

lemma pre_valid : IsProjectivePOVM (flags (pre e i)) := by
  refine IsProjectivePOVM.flags fun j => ?_
  unfold pre
  split
  · exact pauli_clifford.proj_pvm 0
  · exact det_pvm _ _

lemma basis_ket : ket (1:Op (Fin 2)) a = compBasis (Fin 2) a := by
  ext i j
  by_cases hi : i=a <;> by_cases hj : j=a <;>
    simp [ket_apply,compBasis,diagonal_apply,hi,hj] <;> grind

lemma left_pre :
    ev (flags (pre e i)) (ket (left j) a) sgn =
      if i=j then 0 else sgn (e.word j false i) := by
  rw [← Matrix.mul_one (left j),left,ev_flags,basis_ket,pre]
  split
  · rw [ev,proj_pay,trace_mul_comm,basis_prob]
    fin_cases a <;> norm_num [pauli]
  · rw [det_ev (basis_state _).2]

def top := joinM (first (E := L) (flags (pre e i))) (first (E := L) (proj F.G i))

lemma top_valid : IsProjectivePOVM (top e F i) :=
  (first_pvm (pre_valid e i)).joinM (first_pvm (F.hg.proj_pvm i))

lemma top_ev :
    sgn (e.word j s i) * ev (top e F i) (code F (j,s,a,z)) sgn = 1/2 := by
  have he : ev (proj F.G i) (ket (F.V j s) a) sgn = if i=j then sgn s else 0 := by
    rw [ev,proj_pay]
    exact F.energy j s a i
  rw [top,moment,first_ev _ _ (low_unit z),first_ev _ _ (low_unit z),left_pre,he]
  by_cases h : i=j
  · subst i
    rw [e.self,ite_eq_left rfl,ite_eq_left rfl,zero_add,mul_left_comm,sgn_mul_self,mul_one]
  · rw [e.other j s i h,ite_eq_right h,ite_eq_right h,add_zero,mul_left_comm,sgn_mul_self,mul_one]

def bitTest := basisBit (fun x : A => bit x.1)
def middle := joinM (first (E := L) bitTest) (last B (meter 0))

lemma middle_valid : IsProjectivePOVM middle :=
  (first_pvm (basisBit_projective _)).joinM (last_pvm (meter_pvm 0))

lemma middle_ev : sgn (bit a) * ev middle (code F (j,s,a,z)) sgn = 1/2 := by
  have hk : ket (left j) a = compBasis A (a,j) := by
    ext ⟨i,k⟩ ⟨l,t⟩
    simp only [ket_apply,left,tag,inc,of_apply,compBasis,diagonal_apply,Prod.mk.injEq,
      star_ite,star_one,star_zero]
    split_ifs <;> simp <;> grind
  have h := binary_score (basisBit_projective (fun x : A => bit x.1)).1 (basis_state (a,j)).2 (bit a)
  have he : (bitTest (bit a) * compBasis A (a,j)).trace.re = 1 :=
    basis_exact (fun x : A => bit x.1) (a,j)
  change sgn _ * ev bitTest _ sgn = _ at h
  rw [middle,moment,first_ev _ _ (low_unit z),last_ev _ (right_trace F j s a),meter_zero,hk,
    add_zero,mul_left_comm]
  unfold bitTest at he h ⊢
  linarith only [h,he]

def bottom (k : Fin 3) := joinM (last A (meter k.succ)) (last B (meter k.succ))

lemma bottom_valid (k : Fin 3) : IsProjectivePOVM (bottom k) :=
  (last_pvm (meter_pvm _)).joinM (last_pvm (meter_pvm _))

lemma bottom_ev (k : Fin 3) :
    sgn (suffix z k) * ev (bottom k) (code F (j,s,a,z)) sgn = 1/2 := by
  rw [bottom,moment,last_ev _ (left_trace j a),last_ev _ (right_trace F j s a),meter_ev]
  cases suffix z k <;> norm_num

lemma exact_reads (l : Fin 9) :
    ∃ M : Test Bool Space, IsProjectivePOVM M ∧
      ∀ u, sgn (word e u l)*ev M (code F u) sgn = 1/2 := by
  refine Fin.addCases (m := 5) (n := 4) ?_ ?_ l
  · intro i
    refine ⟨_,top_valid e F i,?_⟩
    rintro ⟨j,s,a,z⟩
    rw [word,Fin.append_left]
    exact top_ev e F i j s a z
  · intro k
    refine Fin.cases ?_ ?_ k
    · refine ⟨_,middle_valid,?_⟩
      rintro ⟨j,s,a,z⟩
      rw [word,Fin.append_right,tail,Fin.cons_zero]
      exact middle_ev F j s a z
    · intro i
      refine ⟨_,bottom_valid i,?_⟩
      rintro ⟨j,s,a,z⟩
      rw [word,Fin.append_right,tail,Fin.cons_succ]
      exact bottom_ev F j s a z i

lemma sharp : Sharp (word e) (code F) (3/4) := by
  have hn (u : Input) : state (code F u) := (bank_unit F _ _).state _
  refine ⟨hn,fun i => ?_⟩
  obtain ⟨M,hM,hm⟩ := exact_reads e F i
  refine ⟨M,hM,fun u => ?_⟩
  have hh := hm u
  rw [binary_score hM.1 (hn u).2] at hh
  linarith

end C24.Frontier.Nine
end
