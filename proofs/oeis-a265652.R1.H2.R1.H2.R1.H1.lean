import OMAReductions.R_oeis_a265652_R1_H2_R1_H2_R1

/- Adapted from @gabrielmontufar's anchor and factorial test in reduction
   oeis-a265652.R1.H2.R1 (#207012). For these even inputs 19 anchors suffice. -/

private theorem prime_of_trial {q : ℕ} (hmin : 2 ≤ q) (hmax : q < 73 * 73)
    (h : q.Coprime (72 : ℕ).factorial) : q.Prime := by
  refine Nat.prime_def_le_sqrt.2 ⟨hmin, ?_⟩
  intro d hd hdsqrt hdiv
  have hlimit : Nat.sqrt q < 73 := Nat.sqrt_lt.2 hmax
  have hdf : d ∣ (72 : ℕ).factorial := Nat.dvd_factorial (by omega) (by omega)
  have hgcd := Nat.dvd_gcd hdiv hdf
  rw [h.gcd_eq_one] at hgcd
  exact (by omega : d ≠ 1) (Nat.dvd_one.mp hgcd)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a265652_R1_H2_R1_H2_R1.H1 := by
  intro m hlo hhi heven hnone _
  exfalso
  apply hnone
  let anchors : List (ℕ × ℕ) := [(1, 1), (2, 3), (4, 7), (8, 15), (9, 13),
    (16, 31), (18, 39), (32, 63), (36, 91), (49, 57), (50, 93), (64, 127),
    (72, 195), (81, 121), (98, 171), (100, 217), (121, 133), (128, 255), (144, 403)]
  have sums : ∀ a ∈ anchors, (∑ d ∈ a.1.divisors, d) = a.2 := by decide +kernel
  have covered : ∀ i : Fin 500, ∃ a ∈ anchors,
      let v := 4248 + 2 * i.val
      let q := v - a.2
      q.Coprime (72 : ℕ).factorial ∧ q.Coprime a.1 ∧ 1 ≤ a.1 ∧ a.1 ≤ q ∧
        2 ≤ q ∧ q < 73 * 73 ∧ q + a.2 = v := by decide +kernel
  let i : Fin 500 := ⟨(m - 4248) / 2, by omega⟩
  have hm : 4248 + 2 * i.val = m := by dsimp [i]; omega
  obtain ⟨a, ha, h⟩ := covered i
  dsimp only at h
  rw [hm] at h
  obtain ⟨ht, hc, hk, hle, hmin, hmax, hs⟩ := h
  have hp := prime_of_trial hmin hmax ht
  refine ⟨m - a.2, a.1, hk, hle, hc, ?_⟩
  rw [sums a ha, hp.divisors, Finset.sum_pair hp.ne_one.symm]
  omega
