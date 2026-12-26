import OMAReductions.R_oeis_a006370_R1_H3_R1_H2_R1_H1_R1

-- Credit: @wholien. Check every representative, without the bit mask or the bound 300.
open OMA.S_oeis_a006370

private theorem descent (n : ℕ) (h : n ∈ ([27, 91, 155, 251, 283, 411, 603, 667, 763, 795, 859, 1051, 1115, 1179, 1275, 1307, 1627, 1691] : List ℕ)) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨96, by decide +kernel⟩
  · exact ⟨73, by decide +kernel⟩
  · exact ⟨65, by decide +kernel⟩
  · exact ⟨44, by decide +kernel⟩
  · exact ⟨39, by decide +kernel⟩
  · exact ⟨24, by decide +kernel⟩
  · exact ⟨26, by decide +kernel⟩
  · exact ⟨39, by decide +kernel⟩
  · exact ⟨32, by decide +kernel⟩
  · exact ⟨44, by decide +kernel⟩
  · exact ⟨26, by decide +kernel⟩
  · exact ⟨39, by decide +kernel⟩
  · exact ⟨37, by decide +kernel⟩
  · exact ⟨26, by decide +kernel⟩
  · exact ⟨24, by decide +kernel⟩
  · exact ⟨55, by decide +kernel⟩
  · exact ⟨26, by decide +kernel⟩
  · exact ⟨29, by decide +kernel⟩

theorem OMA.solution : OMA.R_oeis_a006370_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro n hn h _
  rw [Nat.mod_eq_of_lt (by omega : n < 8192)] at h
  exact descent n h
