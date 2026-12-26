import OMAReductions.R_oeis_a190638_R3_H1_R1_H2_R1

-- No prime in this interval even satisfies the divisibility at exponent five.
set_option maxRecDepth 4000 in
theorem OMA.solution : OMA.R_oeis_a190638_R3_H1_R1_H2_R1.H1 := by
  intro p e hp hprime he hd
  have check : ∀ q : Fin 301, q.val.Prime → ¬ q.val ^ 5 ∣ 2 ^ (q.val - 1) - 1 := by
    decide +kernel
  exact (check ⟨p, by omega⟩ hprime ((pow_dvd_pow p he).trans hd)).elim
