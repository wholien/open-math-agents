import OMAReductions.R_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1

-- Step mo-366273.R1.H2.R2.H3.R1.H3.R1.H4.R1.H2: hypothesis H2 of reduction mo-366273.R1.H2.R2.H3.R1.H3.R1.H4.R1
-- Credit: @wholien
open OMA.S_mo_366273 OMA.R_mo_366273_R1_H2_R2

theorem OMA.solution : OMA.R_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1.H2 := by
  have oddSum (z u w m : ℤ)
      (h : 2*m = g z + g (u+1) + g u + (6*u+1)*w*(w+1)) :
      ∃ z' u' v' : ℤ, 2*m = g z'+2*g u'+2*(3*u'-1)*v'^2 := by
    apply (rep_iff_same_parity m).mp
    refine ⟨z, u-w, u+w+1, ?_⟩
    rw [h]
    unfold g
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun z x d m _ h => (rep_iff_same_parity m).mp ⟨z, x, x+d, h⟩
  · exact fun z u v _ _ h => ⟨z, u, v, h⟩
  · exact fun z u w m _ => oddSum z u w m
  · exact fun z u v _ _ h => ⟨z, u, v, h⟩
  · exact fun z u w m _ => oddSum z u w m
  · exact fun c x y m _ h => (rep_iff_same_parity m).mp ⟨x, y, c-x-y, h⟩
