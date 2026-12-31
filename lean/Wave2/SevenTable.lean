import Wave2.Wedge

/-! Exact scalar data for the seven-bit code. These entries are in the
ordinary orthonormal wedge basis. The two outcome inequalities are checked
by rational arithmetic for the seven possible weights of the other bits. -/
noncomputable section
namespace C24.Wedge

def c (k : ℤ) : ℝ :=
  if k = 0 then 1 else if k = 1 then 1 else if k = 2 then 8 else
  if k = 3 then 32 else if k = 4 then 31 else if k = 5 then 7 else 0

def d (k : ℤ) : ℝ := c (7-k)

def s (k : ℤ) : ℝ :=
  if k = 1 then 3/10 else if k = 2 then 7/20 else
  if k = 3 then 7/20 else if k = 4 then 3/10 else 0

def N (k : ℤ) : ℝ := (7-k) * c k ^ 2 + k * d k ^ 2
def weight (k : ℤ) : ℝ := (7 * (6 + s k ^ 2))⁻¹

def absentYes (k : ℤ) : ℝ :=
  weight k * (7 * c k * s k)^2 * ((6-k)/6) +
  weight (k-1) * (7 * (d k * s (k-1) - c k)^2) * k

def presentYes (k : ℤ) : ℝ :=
  weight (k-1) * (7 * (d k * s (k-1) + 6*c k)^2) * ((7-k)/6) +
  weight (k-2) * (-7 * d k)^2 * (k-1)

lemma N_pos {k : ℤ} (hl : 0 ≤ k) (hu : k ≤ 7) : 0 < N k := by
  interval_cases k <;> norm_num [N,d,c]

lemma absent_bound {k : ℤ} (hl : 0 ≤ k) (hu : k ≤ 6) :
    absentYes k ≤ (11/261) * N k := by
  interval_cases k <;> norm_num [absentYes,N,d,c,weight,s]

lemma present_bound {k : ℤ} (hl : 1 ≤ k) (hu : k ≤ 7) :
    (250/261) * N k ≤ presentYes k := by
  interval_cases k <;> norm_num [presentYes,N,d,c,weight,s]

end C24.Wedge
end
