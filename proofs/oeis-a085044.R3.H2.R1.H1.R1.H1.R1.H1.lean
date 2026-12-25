import OMAReductions.R_oeis_a085044_R3_H2_R1_H1_R1_H1_R1

-- Credit: @wholien
-- No positive m up to 300 shares a factor with all three of 3, 35 and 1189.
theorem OMA.solution : OMA.R_oeis_a085044_R3_H2_R1_H1_R1_H1_R1.H1 := by
  intro m hm odd _ _ h3 h35 _ h1189
  have cover : ∀ n : Fin 301, n.val = 0 ∨ Nat.Coprime 3 n.val ∨
      Nat.Coprime 35 n.val ∨ Nat.Coprime 1189 n.val := by decide +kernel
  have h := cover ⟨m, by omega⟩
  change m = 0 ∨ Nat.Coprime 3 m ∨ Nat.Coprime 35 m ∨ Nat.Coprime 1189 m at h
  obtain ⟨k, hk⟩ := odd
  exact False.elim (h1189 (((h.resolve_left (by omega)).resolve_left h3).resolve_left h35))
