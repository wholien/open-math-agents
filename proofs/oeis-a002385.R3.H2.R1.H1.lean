import OMAReductions.R_oeis_a002385_R3_H2_R1

-- Credit: @wholien
theorem OMA.solution : OMA.R_oeis_a002385_R3_H2_R1.H1 := by
  intro p m g hp _ _ hg hd hgap
  have hlen : (Nat.digits 10 p).length ≤ 3 :=
    (Nat.digits_length_le_iff (by decide : 1 < 10) p).2 (by omega)
  omega
