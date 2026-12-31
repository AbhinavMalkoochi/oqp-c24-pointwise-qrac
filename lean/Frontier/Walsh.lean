import Frontier.CliffordBits

/-! Majority partition on three Fourier frequencies. The fourth suffix bit
indexes the two frame columns, giving the two copies of the low-weight
sector and the shifted pair of high-weight sectors. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24.Frontier.Nine

abbrev Z := Bool × Bool × Bool
abbrev L := Fin 4
def suffix (z : Z) : W 3 := ![z.1,z.2.1,z.2.2]

lemma suffix_inj : Function.Injective suffix := by
  have h : ∀ a b : Z, suffix a = suffix b → a=b := by decide
  exact fun _ _ => h _ _

def low : Bank L Z := Matrix.of fun i z =>
  ((![1,sgn z.1,sgn z.2.1,sgn z.2.2] i / 2 : ℝ) : ℂ)
def high : Bank L Z := Matrix.of fun i z => ((sgn z.1 * sgn z.2.1 * sgn z.2.2 : ℝ) : ℂ)*low i z

lemma flat (z : Z) (a : L) : low a z * star (low a z) = 1/4 := by
  fin_cases a <;> simp [low,div_mul_div_comm,← Complex.ofReal_mul] <;> norm_num

lemma same (z : Z) : ket high z = ket low z := by
  ext i j
  simp only [ket_apply,high,of_apply,star_mul',Complex.star_def,Complex.conj_ofReal]
  rw [mul_mul_mul_comm,← Complex.ofReal_mul,mul_mul_mul_comm,sgn_mul_self,
    mul_mul_mul_comm,sgn_mul_self,sgn_mul_self]
  simp

lemma low_unit : UnitBank low := by
  intro z
  simp only [trace,diag_apply,ket_apply,flat,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num [L]

lemma high_unit : UnitBank high := by
  intro z
  rw [same]
  exact low_unit z

set_option maxHeartbeats 1800000 in
lemma low_high : low * highᴴ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply,Fintype.sum_prod_type,high,low]

set_option maxHeartbeats 1800000 in
lemma high_high : high * highᴴ = (2:ℝ) • (1:Op L) := by
  have hh : high * highᴴ = low * lowᴴ := by
    change avg high = avg low
    simp only [avg_eq,same]
  rw [hh]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply,Fintype.sum_prod_type,low,Matrix.one_apply,Complex.real_smul]

def flip : L → Op L :=
  ![!![1,0,0,0; 0,1,0,0; 0,0,-1,0; 0,0,0,-1],
    !![0,1,0,0; 1,0,0,0; 0,0,1,0; 0,0,0,-1],
    !![0,0,1,0; 0,1,0,0; 1,0,0,0; 0,0,0,-1],
    !![0,0,0,1; 0,1,0,0; 0,0,-1,0; 1,0,0,0]]

set_option maxHeartbeats 1500000 in
lemma flip_herm (i : L) : (flip i).IsHermitian := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp [flip]

set_option maxHeartbeats 2200000 in
lemma flip_sq (i : L) : flip i * flip i = 1 := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    norm_num [flip,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply]

def meter (i : L) := proj flip i

lemma meter_pvm (i : L) : IsProjectivePOVM (meter i) := by
  have hsq (s : Bool) : proj flip i s * proj flip i s = proj flip i s := by
    rw [proj,smul_mul_smul_comm,add_mul,Matrix.one_mul,mul_add,Matrix.mul_one,
      smul_mul_smul_comm,flip_sq,sgn_mul_self]
    module
  refine ⟨⟨fun s => psd_of_projection ?_ (hsq s),?_⟩,hsq⟩
  · rw [IsHermitian,meter,proj,conjTranspose_smul,conjTranspose_add,conjTranspose_smul,
      star_trivial,star_trivial,conjTranspose_one,(flip_herm i).eq]
  · rw [Fintype.sum_bool,meter,proj,proj,sgn_true,sgn_false]
    module

lemma meter_zero (z : Z) : ev (meter 0) (ket low z) sgn = 0 := by
  rw [meter,ev,proj_pay]
  simp only [trace,diag_apply,Matrix.mul_apply,Fin.sum_univ_succ]
  norm_num [flip,ket_apply,low]
  ring_nf
  norm_num

set_option maxHeartbeats 1500000 in
lemma meter_ev (z : Z) (i : Fin 3) : ev (meter i.succ) (ket low z) sgn = sgn (suffix z i)/2 := by
  rw [meter,ev,proj_pay]
  simp only [trace,diag_apply,Matrix.mul_apply,Fin.sum_univ_succ]
  fin_cases i <;> norm_num [flip,ket_apply,flat] <;>
    norm_num [low,suffix] <;> ring_nf <;> norm_num

end C24.Frontier.Nine
end
