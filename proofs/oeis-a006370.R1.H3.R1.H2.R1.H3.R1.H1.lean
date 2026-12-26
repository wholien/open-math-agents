import OMAReductions.R_oeis_a006370_R1_H3_R1_H2_R1_H3_R1

-- Credit: @wholien. Check every representative, without the bit mask or the bound 300.
open OMA.S_oeis_a006370

private theorem descent (n : ℕ) (h : n ∈ ([3931, 4123, 4187, 4347, 4379, 4635, 4699, 4763, 4891, 5147, 5211, 5403, 5659, 5915, 6139, 6171, 6235, 6395] : List ℕ)) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨39, by decide +kernel⟩
  · exact ⟨44, by decide +kernel⟩
  · exact ⟨24, by decide +kernel⟩
  · exact ⟨81, by decide +kernel⟩
  · exact ⟨26, by decide +kernel⟩
  · exact ⟨26, by decide +kernel⟩
  · exact ⟨34, by decide +kernel⟩
  · exact ⟨39, by decide +kernel⟩
  · exact ⟨75, by decide +kernel⟩
  · exact ⟨57, by decide +kernel⟩
  · exact ⟨32, by decide +kernel⟩
  · exact ⟨34, by decide +kernel⟩
  · exact ⟨34, by decide +kernel⟩
  · exact ⟨63, by decide +kernel⟩
  · exact ⟨29, by decide +kernel⟩
  · exact ⟨94, by decide +kernel⟩
  · exact ⟨32, by decide +kernel⟩
  · exact ⟨86, by decide +kernel⟩

theorem OMA.solution : OMA.R_oeis_a006370_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro n hn h _
  rw [Nat.mod_eq_of_lt (by omega : n < 8192)] at h
  exact descent n h
