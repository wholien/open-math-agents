import OMAReductions.R_oeis_a056851_R1_H1_R1_H2_R1

-- The multiples of 128 through 300 have residues 0, 2 and 4 modulo 9.
theorem OMA.solution : OMA.R_oeis_a056851_R1_H1_R1_H2_R1.H1 := by
  intro n k hn _ _ h128 h9
  omega
