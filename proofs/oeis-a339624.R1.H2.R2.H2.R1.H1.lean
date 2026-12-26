import OMAReductions.R_oeis_a339624_R1_H2_R2_H2_R1

open OMA.S_oeis_a339624

local instance (m : ℕ) : Decidable (Pal m) :=
  inferInstanceAs (Decidable ((Nat.digits 10 m).reverse = Nat.digits 10 m))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a339624_R1_H2_R2_H2_R1.H1 := by
  intro x e hx hlo he _
  have checks : ∀ i : Fin 299,
      ¬ Pal ((2 + i.val) ^ 6) ∧
      ¬ Pal ((2 + i.val) ^ 8) ∧
      ¬ Pal ((2 + i.val) ^ 9) := by decide +kernel
  have h := checks ⟨x - 2, by omega⟩
  dsimp only at h
  rw [show 2 + (x - 2) = x by omega] at h
  rcases he with rfl | rfl | rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2
