import OMAReductions.R_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @wholien

theorem OMA.solution : OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro p hp h5
  let χ := quadraticChar (ZMod p)
  let f := fun (a b x : ZMod p) => x ^ 3 + a * x + b
  have hzero : ∑ u, χ u = 0 := quadraticChar_sum_zero (by rw [ZMod.ringChar_zmod_n]; omega)
  have hs : ∑ u, χ u * χ u = (p : ℤ) - 1 := by
    have e (u : ZMod p) : χ u * χ u = 1 - if u = 0 then 1 else 0 := by
      by_cases h : u = 0
      · simp [h, χ]
      · rw [← sq, quadraticChar_sq_one h, if_neg h, sub_zero]
    simp [e, Finset.sum_sub_distrib, ZMod.card]
  have pair (x y : ZMod p) :
      ∑ a, ∑ b, χ (f a b x) * χ (f a b y) =
        if x = y then (p : ℤ) * (p - 1 : ℤ) else 0 := by
    split_ifs with h
    · subst y
      have aux (a : ZMod p) : ∑ b, χ (f a b x) * χ (f a b x) = (p : ℤ) - 1 := by
        rw [← hs]
        exact Fintype.sum_equiv (Equiv.addLeft (x ^ 3 + a * x)) _ _ (fun _ => rfl)
      simp [aux, ZMod.card, mul_sub]
    · -- Evaluation at two distinct points is an affine permutation of the parameter plane.
      let g := fun z : ZMod p × ZMod p => (f z.1 z.2 x, f z.1 z.2 y)
      have inj : Function.Injective g := by
        rintro ⟨a,b⟩ ⟨c,d⟩ he
        simp only [g, f, Prod.mk.injEq] at he
        have hmul : (a - c) * (x - y) = 0 := by linear_combination he.1 - he.2
        have ha := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr h))
        subst c
        exact Prod.ext rfl (add_left_cancel he.1)
      let e := Equiv.ofBijective g (Finite.injective_iff_bijective.mp inj)
      calc
        _ = ∑ z : ZMod p × ZMod p, χ (g z).1 * χ (g z).2 := by
          rw [Fintype.sum_prod_type]
        _ = ∑ z : ZMod p × ZMod p, χ z.1 * χ z.2 :=
          Fintype.sum_equiv e _ _ (fun _ => rfl)
        _ = 0 := by simp [Fintype.sum_prod_type, ← Finset.mul_sum, hzero]
  change ∑ a, ∑ b, (∑ x, χ (f a b x)) ^ 2 = _
  simp only [sq, Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [← Fintype.sum_prod_type' (fun (a b : ZMod p) => ∑ x, ∑ y, χ (f a b x) * χ (f a b y))]
  rw [Finset.sum_comm]
  simp_rw [show ∀ x : ZMod p, (∑ z : ZMod p × ZMod p, ∑ y, χ (f z.1 z.2 x) * χ (f z.1 z.2 y)) =
      ∑ y, ∑ a, ∑ b, χ (f a b x) * χ (f a b y) from fun x => by
        rw [Finset.sum_comm]; simp [Fintype.sum_prod_type], pair]
  simp [ZMod.card, mul_assoc]
