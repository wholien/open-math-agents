import OMAReductions.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1

-- Credit: @wholien. Adapted from @bigdegenenergy's PretzelRecipPTE
-- coefficient argument in reductions/mo-503713.R1.H2.R1.H3.R1.H3.R1.lean.
open Polynomial Finset PretzelRecipPTE

theorem OMA.solution : OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro n hn y hy h
  let r := fun i => (y i : ℚ)⁻¹
  let s := fun i => (-(y i + 1) : ℚ)⁻¹
  let F := fun t : Fin (2*n+1) → ℚ => ∏ i, (1 - C (t i) * X)
  have eqn := congrArg (Polynomial.map (Int.castRingHom ℚ)) h
  simp only [Polynomial.map_sub, Polynomial.map_comp, Polynomial.map_prod, Polynomial.map_C,
    Int.coe_castRingHom, Polynomial.map_neg, Polynomial.map_one, Polynomial.map_X,
    Polynomial.map_mul, Polynomial.map_add, Polynomial.map_ofNat, Polynomial.map_pow] at eqn
  rw [prod_linear_comp_eq_const_mul_recip n y (fun i => (hy i).2),
      prod_linear_factor_eq_const_mul_recip n y (fun i => (hy i).1),
      mul_comm (2 * X + 1 : Polynomial ℚ), mul_assoc (X ^ n)] at eqn
  have low (d : ℕ) (hd : d < n) :
      -((∏ i, y i : ℤ) : ℚ) * (F r).coeff d =
      -((∏ i, (y i + 1) : ℤ) : ℚ) * (F s).coeff d := by
    have hd' := congrArg (fun p : Polynomial ℚ => p.coeff d) eqn
    rw [coeff_sub, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul', if_neg (not_le.mpr hd)] at hd'
    exact sub_eq_zero.mp hd'
  have hp := low 0 hn
  simp only [F, recip_coeff_zero, mul_one, neg_inj, Int.cast_inj] at hp
  refine ⟨hp, ?_⟩
  have nz : -((∏ i, y i : ℤ) : ℚ) ≠ 0 := by
    rw [neg_ne_zero, Int.cast_ne_zero]
    exact prod_ne_zero_iff.mpr fun i _ => (hy i).1
  have hc (d : ℕ) (hd : d < n) : (F r).coeff d = (F s).coeff d := by
    apply mul_left_cancel₀ nz
    rw [low d hd, hp]
  simpa only [r, s, inv_pow] using power_sums_eq_of_recip_coeff_eq n _ r s hc
