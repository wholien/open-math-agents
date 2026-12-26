import OMAReductions.R_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1

-- Step mo-366273.R1.H2.R2.H3.R1.H3.R1.H4.R1.H3: hypothesis H3 of reduction mo-366273.R1.H2.R2.H3.R1.H3.R1.H4.R1
-- Credit: @wholien
open OMA.S_mo_366273 OMA.R_mo_366273_R1_H2_R2

-- The quadratic shift kills degree six. The three coefficient conditions
-- cancel degrees five, four and three, leaving exactly the stated quadratic.
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1.H3 := by
  constructor
  · intro u c q a z0 z1 v0 v1 v2 T w m hc hw h5 h4 h3 hm
    refine ⟨z0 + z1*T - a*c*T^2, u, w, ?_⟩
    rw [hm, hc, show c*q^2*a^3*w^2 = a^3*c*(q*w)^2 by ring, hw]
    unfold g
    linear_combination -a^2*c^2*T^5*h5 - a*c*T^4*h4 - T^3*h3
  · intro u c q a z0 z1 v0 v1 v2 T w m hc hw h5 h4 h3 hm
    apply (rep_iff_same_parity m).mp
    refine ⟨z0 + z1*T - a*c*T^2, u-w, u+w+1, ?_⟩
    apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
    rw [show 4*(2*m) = 8*m by ring, hm]
    have hpair : 4*(g (u-w)+g (u+w+1)) = 4*g (u+1)+4*g u-(6*u+1) +
        (6*u+1)*(2*w+1)^2 := by unfold g; ring
    rw [add_assoc (g _) (g (u-w)), mul_add 4 (g (z0 + z1*T - a*c*T^2)), hpair,
      hc, show c*q^2*a^3*(2*w+1)^2 = a^3*c*(q*(2*w+1))^2 by ring, hw]
    unfold g
    linear_combination -4*a^2*c^2*T^5*h5 - a*c*T^4*h4 - 2*T^3*h3
