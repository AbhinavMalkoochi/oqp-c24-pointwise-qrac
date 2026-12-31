import Frontier.Bridge

/-! The selected words at one coordinate need not carry all the prior.
The two residual effects retain the savings from this missing mass. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace C24.Frontier.Bridge
variable {D : Type} [Fintype D] [DecidableEq D] {A B P H X : Op D}

/-- Total and selected bit losses for a single pair of complementary effects. -/
def loss (H X A B : Op D) := τ H (1-X) A + τ H X B

lemma split_bound (hh : H.PosSemidef) (hp : P.PosSemidef) (hq : (1-P).PosSemidef)
    (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hc : (P-A).PosSemidef) (hd : (1-P-B).PosSemidef)
    (hx : X.IsHermitian) (hx2 : X*X = X) (a : ℝ) (ha' : 0 ≤ a) :
    (a+1) * loss H P A B ≤ (a+2) * loss H X P (1-P) +
      (a+2)*a * loss H X A B := by
  have hab : (1-(A+B)).PosSemidef := by
    convert hc.add hd using 1
    abel
  have h1 : τ H P (1-P) + τ H X (1-X) ≤ loss H X P (1-P) := by
    have ht := tau_square hh (hp.isHermitian.sub hx)
    rw [tau_sub,tau_sub',tau_sub',symm H X P] at ht
    rw [loss,tau_sub,tau_sub',tau_sub',tau_sub',symm H 1 P,symm H X P]
    linarith only [ht]
  have h2 : loss H P A B ≤ 2 * τ H P (1-P) := by
    have h := tau_pos hh.isHermitian hq hc
    have h' := tau_pos hh.isHermitian hp hd
    rw [tau_sub',symm H (1-P) P] at h
    rw [tau_sub'] at h'
    unfold loss
    linarith only [h,h']
  have h3 : loss H P A B ≤ τ H P (1-P) + τ H A B := by
    have h := tau_pos hh.isHermitian hc hd
    rw [tau_sub,tau_sub',tau_sub' H A (1-P) B,symm H A (1-P)] at h
    unfold loss
    linarith only [h]
  have h4 : a * loss H P A B ≤ a * loss H X P (1-P) +
      2 * τ H X (1-X) + (a+2)*a * loss H X A B := by
    unfold loss at *
    linarith only [mul_le_mul_of_nonneg_left h3 ha',mul_le_mul_of_nonneg_left h1 ha',
      bridge ha hb hab hh.isHermitian hx hx2 a ha']
  linarith only [h4,h1,h2]

end C24.Frontier.Bridge
end

