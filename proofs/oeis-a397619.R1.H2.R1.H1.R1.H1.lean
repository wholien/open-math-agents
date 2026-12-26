import OMAReductions.R_oeis_a397619_R1_H2_R1_H1_R1

-- Step oeis-a397619.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a397619.R1.H2.R1.H1.R1
-- Credit: @wholien
-- H1 := ∀ n : ℕ, n ≤ 300 → 5000 < 2*n+1 → ∀ a b : ℕ, a < n → b < n → a ≠ b →     ∃ (v : ℕ) (l : List ℕ), (v=2*a+1 ∨ v=2*b+1) ∧       (l++[v]).Perm (List.range (2*n)) ∧ (l++[v]).IsChain (fun a b : ℕ => Nat.Prime (a.succ*b.succ+1))

theorem OMA.solution : OMA.R_oeis_a397619_R1_H2_R1_H1_R1.H1 := by
  intro n hi lo
  omega
