import OMAReductions.R_oeis_a056851_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a056851_R1_H2_R1_H1_R1.H1 := by
  intro n k hn _ _ h128 h9 h5
  -- Only 63 survives the first two congruences, and it is 3 modulo 5.
  have : n = 63 := by omega
  omega
