import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @wholien
open Polynomial NumberField

private lemma no_sqrt (m : ℤ) (hs : Squarefree m) (hm : m ≠ -3)
    (x : AdjoinRoot (X ^ 2 - C (m : ℚ))) : x^2 ≠ -3 := by
  intro h
  let A := QuadraticAlgebra ℚ (m : ℚ) 0
  let g := AdjoinRoot.lift (f := X ^ 2 - C (m : ℚ)) (algebraMap ℚ A)
    (⟨0, 1⟩ : QuadraticAlgebra ℚ (m : ℚ) 0) (by
      rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero, QuadraticAlgebra.algebraMap_eq]
      simp [pow_two, A])
  have he : g x * g x = algebraMap ℚ A (-3) := by
    rw [← map_mul, ← pow_two, h, map_neg, map_neg, map_ofNat, map_ofNat]
  generalize g x = y at he
  obtain ⟨u,v⟩ := y
  simp only [A, QuadraticAlgebra.ext_iff, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul, QuadraticAlgebra.algebraMap_eq] at he
  change u*u + (m : ℚ)*v*v = -3 ∧ u*v + v*u + 0*v*v = 0 at he
  have hv : v ≠ 0 := by intro hv; rw [hv] at he; nlinarith [he.1]
  have hu : u = 0 := (mul_eq_zero.mp (show u*v = 0 by linarith [he.2])).resolve_right hv
  have heq : (m : ℚ)*v*v = -3 := by rw [hu] at he; linarith [he.1]
  have sq : IsSquare (m * (-3)) := by
    rw [← Rat.isSquare_intCast_iff]
    refine ⟨(m : ℚ)*v, ?_⟩
    push_cast
    linear_combination -(m : ℚ) * heq
  obtain ⟨w,hw⟩ := sq
  have hd : m ∣ w := (hs.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
    (by rw [pow_two, ← hw]; exact dvd_mul_right _ _)
  obtain ⟨r, rfl⟩ := hd
  have hr : -3 = m * r^2 := mul_left_cancel₀ hs.ne_zero (by rw [hw]; ring)
  have h3 : Squarefree (3 : ℤ) := (by norm_num : Prime (3 : ℤ)).squarefree
  have hu : IsUnit r := h3 r (by rw [← pow_two]; exact ⟨-m, by nlinarith [hr]⟩)
  rcases Int.isUnit_iff.mp hu with rfl | rfl <;> norm_num at hr <;> omega

private lemma cube_surj (K : Type) [Field K] [NumberField K] (h : ∀ x : K, x^2 ≠ -3)
    (ζ : (𝓞 K)ˣ) (hζ : ζ ∈ NumberField.Units.torsion K) : ∃ w : (𝓞 K)ˣ, w^3 = ζ := by
  let G := NumberField.Units.torsion K
  have hker (u : G) (hu : u^3 = 1) : u = 1 := by
    let x : K := u.val.val.val
    have hx : x^3 = 1 := congrArg (fun a : G => a.val.val.val) hu
    have hp : (x - 1)*(x^2 + x + 1) = 0 := by linear_combination hx
    rcases mul_eq_zero.mp hp with h1 | h2
    · exact Subtype.ext (Units.ext (Subtype.ext (sub_eq_zero.mp h1)))
    · exact (h (2*x+1) (by linear_combination 4*h2)).elim
  have hinj : Function.Injective (fun u : G => u^3) := by
    intro u v huv
    exact div_eq_one.mp (hker (u/v) (by rw [div_pow]; exact div_eq_one.mpr huv))
  obtain ⟨w,hw⟩ := Finite.surjective_of_injective hinj (⟨ζ,hζ⟩ : G)
  exact ⟨w.val, congrArg Subtype.val hw⟩

theorem OMA.solution : OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1.H1 := by
  intro m hs _ hm hirr
  let : Fact (Irreducible (X ^ 2 - C (m : ℚ))) := ⟨hirr⟩
  exact cube_surj (AdjoinRoot (X ^ 2 - C (m : ℚ))) (no_sqrt m hs hm)
