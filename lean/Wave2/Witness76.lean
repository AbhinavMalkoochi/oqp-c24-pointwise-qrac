import Wave2.Assembly

/-! Dilation is confined to the special summand. The parity filler is already sharp. -/
open Matrix Finset
noncomputable section
namespace C24

theorem pure_projective_76_62 :
    ∃ ρ : W 76 → Op (W 62), IsProjectivePureQRAC 76 62 (19/25) ρ ∧
      (∀ Q, IsPOVM Q → ∃ x i, (369/1000 : ℝ) ≤ bitError Q ρ x i) ∧
      2 * (19/25 : ℝ) * (1 - 19/25) < 369/1000 := by
  let a : Mass := ⟨18/100,41/100,by norm_num,by norm_num,by norm_num⟩
  obtain ⟨P,hP,hd⟩ := scheme_exists (k := 25) (q := 11) (t := 51) (u := 25)
    (p := 19/25) rfl (by decide) rfl (by decide) a
    (by norm_num [middle25]) (by norm_num [middle25,loss,a])
  let _ : DecidableEq P.Space := inferInstance
  obtain ⟨R,hR⟩ := (P.performance a (by decide) (by norm_num [a]) hP).dilate
  obtain ⟨S,hS⟩ := (parity_groups (s := 4) (g := 14) (n := 76) (p := 19/25)
    (by norm_num) (by decide)).sharp
  obtain ⟨T,hT⟩ := hR.extend P.input_inj hS
  have hc : cap a 25 = 131/500 := by
    have e : √(25:ℝ) = 5 := by norm_num
    norm_num [cap,a,e]
  obtain ⟨ρ,hρ,hQ⟩ := hT.fit (m := 62) (by
    rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin]
    exact (Nat.add_le_add_right (Nat.add_le_add hd hd) _).trans (by decide))
  rw [hc,show (1-131/500:ℝ)/2 = 369/1000 by norm_num] at hQ
  exact ⟨ρ,hρ,hQ,by norm_num⟩

end C24
end
