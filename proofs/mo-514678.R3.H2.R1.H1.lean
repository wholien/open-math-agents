import OMAReductions.R_mo_514678_R3_H2_R1

-- Credit: @wholien
open Finset

theorem OMA.solution : OMA.R_mo_514678_R3_H2_R1.H1 := by
  intro A U w
  have erase (z : ℤ) : (U.erase z).powerset = U.powerset.filter (z ∉ ·) := by
    ext B
    simp only [mem_powerset, mem_filter, Finset.subset_iff, mem_erase]
    grind
  have diff (B : Finset ℤ) : A \ B = A.filter (· ∉ B) := by ext; simp
  simp_rw [erase, diff, sum_filter, mul_sum, mul_ite, mul_zero]
  exact sum_comm
