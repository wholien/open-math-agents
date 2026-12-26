import OMAReductions.R_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @wholien

theorem OMA.solution : OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro p hp h5 t P
  let χ := quadraticChar (ZMod p)
  have h2 : (2 : ZMod p) ≠ 0 := by
    simpa using (show ((2 : ℕ) : ZMod p) ≠ 0 by
      rw [Ne, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have h3 : (3 : ZMod p) ≠ 0 := by
    simpa using (show ((3 : ℕ) : ZMod p) ≠ 0 by
      rw [Ne, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  let c := fun r : ZMod p => (-3 * r ^ 2, 2 * r ^ 3)
  let inv := fun z : ZMod p × ZMod p => -3 * z.2 / (2 * z.1)
  have left : Function.LeftInverse inv c := by
    intro r
    by_cases hr : r = 0
    · simp [inv, c, hr]
    · dsimp [inv, c]; field_simp <;> ring
  -- The cubic factors as (x-r)²(x+2r); only x=r is missing from a full linear sum.
  have trace (r : ZMod p) : t (c r).1 (c r).2 = -χ (3*r) := by
    have point (x : ZMod p) : χ (x^3 + (c r).1 * x + (c r).2) =
        χ (x+2*r) - if x = r then χ (3*r) else 0 := by
      rw [show x^3 + (c r).1 * x + (c r).2 = (x-r)^2*(x+2*r) by dsimp [c]; ring, map_mul]
      by_cases hx : x = r
      · subst x; rw [show r+2*r = 3*r by ring]; simp [χ]
      · rw [if_neg hx, sub_zero, quadraticChar_sq_one' (sub_ne_zero.mpr hx), one_mul]
    have zero : ∑ x, χ (x+2*r) = 0 := by
      calc
        _ = ∑ x, χ x := Fintype.sum_equiv (Equiv.addRight (2*r)) _ _ (fun _ => rfl)
        _ = 0 := quadraticChar_sum_zero (by rw [ZMod.ringChar_zmod_n]; omega)
    change ∑ x, χ (x^3 + (c r).1 * x + (c r).2) = _
    simp_rw [point, Finset.sum_sub_distrib, zero]
    simp
  let S := Finset.univ.filter (fun z : ZMod p × ZMod p => 4*z.1^3+27*z.2^2 = 0)
  have param : ∑ r, P (t (c r).1 (c r).2) = ∑ z ∈ S, P (t z.1 z.2) := by
    refine Finset.sum_bij (fun r _ => c r) ?_ (fun _ _ _ _ h => left.injective h) ?_ (fun _ _ => rfl)
    · intro r _; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, c]; ring
    · rintro ⟨a,b⟩ hab
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hab
      refine ⟨inv (a,b), Finset.mem_univ _, ?_⟩
      by_cases ha : a = 0
      · have hb : b = 0 := by
          have h27 : (27 : ZMod p) ≠ 0 := by rw [show (27 : ZMod p) = 3^3 by ring]; exact pow_ne_zero _ h3
          simpa [ha, h27] using hab
        simp [inv, c, ha, hb]
      · have e : -3 * (inv (a,b))^2 = a := by
          dsimp [inv]; field_simp; linear_combination -hab
        refine Prod.ext e ?_
        change 2 * (inv (a,b))^3 = b
        apply mul_left_cancel₀ (neg_ne_zero.mpr h3)
        calc
          _ = 2 * a * inv (a,b) := by linear_combination 2 * inv (a,b) * e
          _ = _ := by dsimp [inv]; field_simp
  have value (r : ZMod p) : P (t (c r).1 (c r).2) =
      P 1 + if r = 0 then P 0 - P 1 else 0 := by
    rw [trace]
    by_cases hr : r = 0
    · simp [hr, χ]
    · rw [if_neg hr, add_zero]
      rcases sq_eq_one_iff.mp (quadraticChar_sq_one (mul_ne_zero h3 hr)) with h|h <;>
        simp [χ, h, P]
  rw [← Fintype.sum_prod_type' (fun a b : ZMod p => if 4*a^3+27*b^2 = 0 then P (t a b) else 0)]
  rw [← Finset.sum_filter, ← param]
  simp_rw [value, Finset.sum_add_distrib]
  simp [ZMod.card, P]
  ring
