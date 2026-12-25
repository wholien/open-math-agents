import OMAReductions.R_oeis_a230668_R1_H2_R1_H1_R1

-- Credit: @wholien
open OMA.S_oeis_a230668

private theorem exclude : ∀ k < 16, 0 < k → ¬ Good (20 * k + 5) := by
  unfold Good
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a230668_R1_H2_R1_H1_R1.H1 := by
  intro m lo hi residue good
  exact (exclude (m / 20) (by omega) (by omega) (by rwa [show 20 * (m / 20) + 5 = m by omega])).elim
