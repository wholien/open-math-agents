import OMAReductions.R_mo_320069_R1

theorem OMA.solution : OMA.R_mo_320069_R1.H1 := by
  intro d V trans v hv
  refine ⟨v, fun w hw hne => ?_⟩
  obtain ⟨g, _, rfl⟩ := trans v hv w hw
  have h := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm))
  rw [norm_sub_sq_real, g.norm_map] at h
  rw [real_inner_self_eq_norm_sq]
  linarith
