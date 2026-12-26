import OMAReductions.R_oeis_a006370_R1_H3_R1_H2_R1_H2_R1

-- Credit: @wholien. Check every representative, without the bit mask or the bound 300.
open OMA.S_oeis_a006370

private theorem descent (n : ℕ) (h : n ∈ ([1819, 1883, 2043, 2139, 2299, 2459, 2651, 2715, 2811, 2843, 3099, 3163, 3227, 3323, 3355, 3611, 3739, 3867] : List ℕ)) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨99, by decide +kernel⟩
  · exact ⟨29, by decide +kernel⟩
  · exact ⟨29, by decide +kernel⟩
  · exact ⟨32, by decide +kernel⟩
  · exact ⟨24, by decide +kernel⟩
  · exact ⟨29, by decide +kernel⟩
  · exact ⟨29, by decide +kernel⟩
  · exact ⟨52, by decide +kernel⟩
  · exact ⟨29, by decide +kernel⟩
  · exact ⟨37, by decide +kernel⟩
  · exact ⟨50, by decide +kernel⟩
  · exact ⟨24, by decide +kernel⟩
  · exact ⟨65, by decide +kernel⟩
  · exact ⟨68, by decide +kernel⟩
  · exact ⟨34, by decide +kernel⟩
  · exact ⟨24, by decide +kernel⟩
  · exact ⟨63, by decide +kernel⟩
  · exact ⟨37, by decide +kernel⟩

theorem OMA.solution : OMA.R_oeis_a006370_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro n hn h _
  rw [Nat.mod_eq_of_lt (by omega : n < 8192)] at h
  exact descent n h
