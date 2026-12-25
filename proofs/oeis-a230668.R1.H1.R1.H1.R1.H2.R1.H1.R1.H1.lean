import OMAReductions.R_oeis_a230668_R1_H1_R1_H1_R1_H2_R1_H1_R1

-- Step oeis-a230668.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a230668.R1.H1.R1.H1.R1.H2.R1.H1.R1
-- Credit: @wholien
-- H1 := ∀ m : ℕ, 50040 ≤ m → m ≤ 51040 → m % 180 = 83 →     (∀ i < 5, ∀ po ∈ ([(7, 3), (9, 6), (11, 10), (13, 12), (17, 8), (19, 18), (23, 11),         (25, 20), (29, 28), (31, 5), (37, 36), (41, 20), (43, 14), (47, 23),         (49, 21), (53, 52), (59, 58), (61, 60), (67, 66), (71, 35), (73, 9),         (79, 39), (83, 82), (89, 11), (97, 48), (101, 100), (103, 51), (107, 106),         (109, 36), (113, 28), (121, 110), (125, 100), (127, 7)] : List (ℕ × ℕ)),       po.1 ∣ m + 2 * i → 2 ^ ((m + 2 * i - 1) % po.2) % po.1 = 1) →     ¬ ∀ i : ℕ, i < 5 → Good (m + 2 * i)

theorem OMA.solution : OMA.R_oeis_a230668_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro m lo hi hr sieve _
  have cases : m = 50123 ∨ m = 50303 ∨ m = 50483 ∨ m = 50663 ∨
      m = 50843 ∨ m = 51023 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
  · have := sieve 1 (by decide) (25, 20) (by decide) (by decide)
    norm_num at this
  · have := sieve 0 (by decide) (11, 10) (by decide) (by decide)
    norm_num at this
  · have := sieve 0 (by decide) (19, 18) (by decide) (by decide)
    norm_num at this
  · have := sieve 0 (by decide) (29, 28) (by decide) (by decide)
    norm_num at this
  · have := sieve 0 (by decide) (13, 12) (by decide) (by decide)
    norm_num at this
  · have := sieve 0 (by decide) (7, 3) (by decide) (by decide)
    norm_num at this
