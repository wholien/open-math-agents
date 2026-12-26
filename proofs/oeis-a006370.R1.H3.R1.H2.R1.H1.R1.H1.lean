import OMAReductions.R_oeis_a006370_R1_H3_R1_H2_R1_H1_R1

-- Credit: @wholien. Each of the five small residues descends even without the mask.
open OMA.S_oeis_a006370

set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_oeis_a006370_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro n hn h _
  simp only [Nat.mod_eq_of_lt (show n < 8192 by omega), List.mem_cons, List.not_mem_nil, or_false] at h
  have cases : n = 27 ∨ n = 91 ∨ n = 155 ∨ n = 251 ∨ n = 283 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl
  · exact ⟨96, by decide +kernel⟩
  · exact ⟨73, by decide +kernel⟩
  · exact ⟨65, by decide +kernel⟩
  · exact ⟨44, by decide +kernel⟩
  · exact ⟨39, by decide +kernel⟩
