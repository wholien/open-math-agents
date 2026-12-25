import OMAReductions.R_mo_211283_R1_H1_R1_H2_R1

-- Step mo-211283.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction mo-211283.R1.H1.R1.H2.R1
-- Credit: @wholien
-- H1 := ∀ b : ℕ, b ≤ 300 → (∃ a : ℕ, 3 ≤ a ∧ b = a ^ 12) → b % 90 = 55 →     Set.Infinite {k : ℕ | (Nat.digits 10 (b ^ (k + 1))).«sum» < (Nat.digits 10 (b ^ k)).«sum»}

theorem OMA.solution : OMA.R_mo_211283_R1_H1_R1_H2_R1.H1 := by
  rintro _ hb ⟨a, ha, rfl⟩
  exact absurd ((Nat.pow_le_pow_left ha 12).trans hb) (by decide)
