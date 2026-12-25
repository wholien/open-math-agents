import OMAReductions.R_OeisA103151_conjecture_R1_H1_R1_H1_R1

-- Credit: @wholien
set_option maxRecDepth 5000 in
private theorem smallPrime : ∀ m ≤ 401, 101 ≤ m → m % 2 = 1 → 3 ∣ m →
    ([5, 7, 11, 13].any fun r : ℕ => decide ((3 * m - 2 * r).Prime ∨ ((3 * m - r) / 2).Prime)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_OeisA103151_conjecture_R1_H1_R1_H1_R1.H1 := by
  intro m lo hi odd _ h3 avoid
  obtain ⟨r, hr, h⟩ := List.any_eq_true.mp (smallPrime m hi lo odd h3)
  have valid : ∀ r ∈ [5, 7, 11, 13], r ≤ 97 ∧ Nat.Prime r ∧ r ≠ 2 := by decide
  obtain ⟨le, hp, hne⟩ := valid r hr
  obtain ⟨h₁, h₂⟩ := avoid r le hp hne
  exact False.elim ((of_decide_eq_true h).elim h₁ h₂)
