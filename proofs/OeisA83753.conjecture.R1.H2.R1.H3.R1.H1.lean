import OMAReductions.R_OeisA83753_conjecture_R1_H2_R1_H3_R1

open OeisA83753

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_OeisA83753_conjecture_R1_H2_R1_H3_R1.H1 := by
  intro x e hx hlo he _
  have checks : ∀ i : Fin 200,
      ¬ IsDecimalPalindrome ((101 + i.val) ^ 6) ∧
      ¬ IsDecimalPalindrome ((101 + i.val) ^ 8) ∧
      ¬ IsDecimalPalindrome ((101 + i.val) ^ 9) := by decide +kernel
  have h := checks ⟨x - 101, by omega⟩
  dsimp only at h
  rw [show 101 + (x - 101) = x by omega] at h
  rcases he with rfl | rfl | rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2
