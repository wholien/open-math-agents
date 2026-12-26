import OMAReductions.R_OeisA245212_conjecture_R2_H2_R2_H2_R2_H1_R1_H2_R1

-- Credit: @wholien. The divisor-sum equality fails for every odd m from 3 to 299.
open ArithmeticFunction

set_option maxRecDepth 8192 in
theorem OMA.solution : OMA.R_OeisA245212_conjecture_R2_H2_R2_H2_R2_H1_R1_H2_R1.H1 := by
  have cert : ∀ i : Fin 149, let m := 2 * i.val + 3
      (∑ d ∈ m.divisors, d * d.divisors.card) + (∑ d ∈ m.divisors, d) ≠
        2 * (m * m.divisors.card) := by decide +kernel
  intro m bound odd lo _ _ _ _ _ _
  rw [sigma_one_apply, sigma_zero_apply]
  obtain ⟨k, hk⟩ := odd
  obtain ⟨i, rfl⟩ : ∃ i : Fin 149, m = 2 * i.val + 3 := ⟨⟨k-1, by omega⟩, by simp; omega⟩
  exact cert i
