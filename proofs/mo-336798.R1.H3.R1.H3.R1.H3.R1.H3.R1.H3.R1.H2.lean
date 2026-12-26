import OMAReductions.R_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1

-- Credit: @wholien
open Finset

theorem OMA.solution : OMA.R_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro n m H hm hn sign diag symm star rigid
  have sq (i j : Fin n) : H i j * H i j = 1 := by
    rcases sign i j with h | h <;> rw [h] <;> norm_num
  refine ⟨hm, hn, sign, diag, symm, ?_, ?_, ?_, rigid⟩
  · intro x
    simpa only [sq, one_mul, diag, mul_one] using star x x x
  · intro x y hxy
    -- Otherwise swapping the two identical rows and columns preserves H.
    obtain ⟨z, hz⟩ : ∃ z, H x z ≠ H y z := by
      by_contra! heq
      have hs (i j : Fin n) : H (Equiv.swap x y i) j = H i j := by
        by_cases hx : i = x
        · subst i; rw [Equiv.swap_apply_left, heq]
        by_cases hy : i = y
        · subst i; rw [Equiv.swap_apply_right, heq]
        rw [Equiv.swap_apply_of_ne_of_ne hx hy]
      have h := rigid (Equiv.swap x y) (fun i j => by rw [hs, symm, hs, symm]) x
      exact hxy ((Equiv.swap_apply_left x y).symm.trans h).symm
    -- Multiplying rows by row z makes them eigenvectors with distinct eigenvalues.
    let f (i j : Fin n) := H i j * H z j
    have eig (i j : Fin n) : ∑ v, f i v * H j v = 4*m*H i z * f i j := by
      unfold f
      rw [star, symm j i]
      ring
    have he : (4*m*H x z - 4*m*H y z) * (∑ j, f x j * f y j) = 0 := by
      rw [sub_mul, sub_eq_zero, mul_sum, mul_sum]
      simp_rw [mul_left_comm (4*m*H y z) (f x _), ← mul_assoc (4*m*H x z), ← eig,
        sum_mul, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro b _
      rw [symm b a]
      ring
    rw [← mul_sub] at he
    have h := (mul_eq_zero.mp he).resolve_left (mul_ne_zero (mul_ne_zero (by decide) hm) (sub_ne_zero.mpr hz))
    convert h using 1
    apply sum_congr rfl
    intro j _
    unfold f
    rw [mul_mul_mul_comm, sq, mul_one]
  · intro x y z _ _ _ hx hy
    rw [star, hx, hy, symm z x]
    ring
