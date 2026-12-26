import OMAReductions.R_oeis_a276464_R1_H1_R1_H2_R1

-- Credit: @wholien
-- The last two binary digits are both 1 on the entire progression 6n + 4.
private theorem adjacent (n : ℕ) :
    Nat.fib (6*n+4) &&& (2 * Nat.fib (6*n+4)) ≠ 0 := by
  have residue : Nat.fib (6*n+4) % 4 = 3 := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [show 6*(n+1)+4 = 5+(6*n+4)+1 by omega, Nat.fib_add,
        show Nat.fib 5 = 5 by decide, show Nat.fib (5+1) = 8 by decide]
      omega
  intro eq
  have h : (Nat.fib (6*n+4) &&& (2 * Nat.fib (6*n+4))).testBit 1 = true := by
    rw [Nat.testBit_and, Bool.and_eq_true]
    simp only [Nat.testBit_eq_decide_div_mod_eq, pow_one, decide_eq_true_eq]
    omega
  rw [eq] at h
  contradiction

theorem OMA.solution : OMA.R_oeis_a276464_R1_H1_R1_H2_R1.H1 := by
  intro k _ hk
  rw [show 2*k = 6*166666+4 by omega]
  exact adjacent 166666
