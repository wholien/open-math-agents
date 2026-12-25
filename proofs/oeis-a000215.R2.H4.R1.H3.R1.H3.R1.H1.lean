import OMAReductions.R_oeis_a000215_R2_H4_R1_H3_R1_H3_R1

-- Step oeis-a000215.R2.H4.R1.H3.R1.H3.R1.H1: hypothesis H1 of reduction oeis-a000215.R2.H4.R1.H3.R1.H3.R1
-- Credit: @wholien
-- H1 := ∀ x : ℕ, 4 < x → x ≤ 304 → 16 ∣ x → ¬ (x - 1).Prime →     (¬ ∃ s : ℕ, x = 2 ^ s) →     (∀ p k : ℕ, p.Prime → p ≠ 2 → k ≠ 0 → x = 16 * p ^ k →       (p = 3 ∧ (k % 4 = 0 ∨ k % 16 = 8 ∨ k % 256 = 64)) ∨ (p = 13 ∧ k % 4 = 2) ∨       (p = 43 ∧ (k % 8 = 4 ∨ k % 256 = 192)) ∨ (p = 193 ∧ k % 8 = 2) ∨       (p = 241 ∧ k % 4 = 1) ∨ (p = 643 ∧ k % 16 = 4)) →     (∀ p k : ℕ, p.Prime → p ≠ 2 → k ≠ 0 → x = 32 * p ^ k →       (p = 3 ∧ (k % 4 = 1 ∨ k % 16 = 10 ∨ k % 256 = 16 ∨ k % 65536 = 51200)) ∨       (p = 11 ∧ k % 65536 = 14336) ∨ (p = 43 ∧ (k % 8 = 5 ∨ k % 256 = 240)) ∨       (p = 331 ∧ k % 65536 = 14336) ∨ (p = 643 ∧ k % 16 = 5) ∨ (p = 715827883 ∧ k % 32 = 5)) →     (∀ m : ℕ, m ∣ x ^ 2 + 1 → m < 2 ^ (m.primeFactors.lcm fun q => x.gcd (q - 1))) → (¬ (∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ k ≠ 0 ∧ x = 16 * p ^ k)) → (¬ (∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ k ≠ 0 ∧ x = 32 * p ^ k)) →     ¬ (x ^ 4 - 1 ∣ 2 ^ x - 1)

theorem OMA.solution : OMA.R_oeis_a000215_R2_H4_R1_H3_R1_H3_R1.H1 := by
  intro x hx hi hd _ hpow _ _ _ _ _
  have check : ∀ i : Fin 20, let n := 16*i.val;
      4 < n → n ≠ 16 → n ≠ 256 → ¬ (n^4-1 ∣ 2^n-1) := by decide +kernel
  obtain ⟨i,rfl⟩ := hd
  exact check ⟨i, by omega⟩ hx (fun h => hpow ⟨4,h⟩) (fun h => hpow ⟨8,h⟩)
