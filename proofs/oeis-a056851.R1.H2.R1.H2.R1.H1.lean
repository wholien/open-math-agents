import OMAReductions.R_oeis_a056851_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a056851_R1_H2_R1_H2_R1.H1 := by
  intro n k hn _ _ h128 h9 h5 _
  have candidates : n = 1 ∨ n = 127 := by
    clear * - hn h128 h9
    omega
  have : n = 1 := candidates.resolve_right (by omega)
  subst n
  simpa using (Nat.factorial_pos k).ne'.symm
