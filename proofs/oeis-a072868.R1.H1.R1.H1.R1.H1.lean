import OMAReductions.R_oeis_a072868_R1_H1_R1_H1_R1

open ArithmeticFunction

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a072868_R1_H1_R1_H1_R1.H1 := by
  intro k s hk _ hodd _ hs
  rw [← hs]
  have check : ∀ i : Fin 150, let n := 2 * i.val + 1
                              sigma 1 (sigma 1 n - n) ≠ n := by decide +kernel
  obtain ⟨i, rfl⟩ := hodd
  exact check ⟨i, by omega⟩
