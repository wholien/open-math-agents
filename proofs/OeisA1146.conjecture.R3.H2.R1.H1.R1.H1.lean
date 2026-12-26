import OMAReductions.R_OeisA1146_conjecture_R3_H2_R1_H1_R1

-- The only candidates in this range are 16 and 256, both with odd part one.
set_option maxRecDepth 4000 in
theorem OMA.solution : OMA.R_OeisA1146_conjecture_R3_H2_R1_H1_R1.H1 := by
  intro k q hk hlo hd _ _ hnc
  have check : ∀ i : Fin 301, 1 < i.val → i.val ^ 4 - 1 ∣ 2 ^ i.val - 1 →
      ordCompl[2] i.val = 1 := by decide +kernel
  have h : ordCompl[2] k = 1 := check ⟨k, by omega⟩ hlo hd
  exact (hnc (by simp [h])).elim
