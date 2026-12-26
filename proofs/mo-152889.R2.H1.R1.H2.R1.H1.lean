import OMAReductions.R_mo_152889_R2_H1_R1_H2_R1

-- Credit: @wholien
open OMA.S_mo_152889

theorem OMA.solution : OMA.R_mo_152889_R2_H1_R1_H2_R1.H1 := by
  rintro n hn ⟨k, hk⟩ _ _
  have hneg : n < 0 := by omega
  constructor <;> rintro ⟨x, y, z, h⟩ <;> exfalso
  · unfold Q₁ at h
    nlinarith only [hneg, h, sq_nonneg (x + y), sq_nonneg (y + z),
      sq_nonneg (z + x), sq_nonneg x, sq_nonneg y, sq_nonneg z]
  · unfold Q₂ at h
    nlinarith only [hneg, h, sq_nonneg (x + y), sq_nonneg (y + z),
      sq_nonneg (z + x), sq_nonneg x, sq_nonneg y, sq_nonneg z]
