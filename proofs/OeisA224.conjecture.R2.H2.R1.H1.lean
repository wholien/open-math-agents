import OMAReductions.R_OeisA224_conjecture_R2_H2_R1

-- Step OeisA224.conjecture.R2.H2.R1.H1: hypothesis H1 of reduction OeisA224.conjecture.R2.H2.R1
-- Credit: @wholien
-- H1 := ∀ n k : ℕ, n ≤ 300 → 2 ≤ n → Odd n → ¬ n.Prime → IsPrimePow (a n-1) →     4 < k → n.Coprime k → ((k*(2*a n-1))^2 ≡ k*(k-4) [MOD n^2]) →     n^2 ≠ a n*(a n-1)*k+1

open OeisA224

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem residues : ∀ n : Fin 301, 2 ≤ n.val → n.val % 2 = 1 →
    ¬ n.val.Prime → (n.val ^ 2 - 1) % (a n.val * (a n.val - 1)) ≠ 0 := by
  decide +kernel

theorem OMA.solution : OMA.R_OeisA224_conjecture_R2_H2_R1.H1 := by
  intro n k hn h₂ ho hc _ _ _ _ he
  apply residues ⟨n, by omega⟩ h₂ (Nat.odd_iff.mp ho) hc
  change (n ^ 2 - 1) % (a n * (a n - 1)) = 0
  rw [he, Nat.add_sub_cancel, Nat.mul_mod_right]
