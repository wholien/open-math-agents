import OMAReductions.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1

-- Credit: @wholien
set_option maxHeartbeats 1500000 in
theorem OMA.solution : OMA.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro u v w k q c d A B s R tq tc E hd hm he
  have hs : A + d*s = 4*R := by
    dsimp only [s, R, d]
    push_cast
    ring
  have hE : E = 7776 * (E / 7776) := (Int.mul_ediv_cancel' hd).symm
  have ht : 4 * ((tc - tq) / 4) = tc - tq := by unfold tc tq; omega
  have hc : 1 + 8 * tc = ((2 * c + 1 : ℕ) : ℤ) ^ 2 := by
    have h : 2 * tc = (c : ℤ) * (c + 1) := by
      have hdiv : 2 ∣ c * (c + 1) := by
        rcases Nat.even_or_odd c with ⟨a, ha⟩ | ⟨a, ha⟩
        · exact dvd_mul_of_dvd_left (by omega) _
        · exact dvd_mul_of_dvd_right (by omega) _
      unfold tc
      exact_mod_cast Nat.mul_div_cancel' hdiv
    push_cast
    linear_combination 4 * h
  -- Keep the high-degree expressions opaque while expanding the shift.
  unfold E at hE he
  clear hd hm
  clear_value R s d A B tc tq
  linear_combination 7776 * he + hE + 1944 * B^3 * ht + 243 * B^3 * hc +
    (1944*k*(A + d*s + 4*R) + 314928*d*k^2) * hs
