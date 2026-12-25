import OMAReductions.R_oeis_a107360_R1_H3_R1_H1_R1

open OMA.S_oeis_a107360 OMA.R_oeis_a107360_R1_H3_R1

-- Only proper divisors are needed, not primality certificates for them.
private def factors : List ℕ :=
  [223,431,439,2687,11447,2550183799,745988807,5625767248687,18121,
   852133201,150287,43441,13821503,164504919713,15193,18287,1504073,
   22000409,15242475217,1121297,9623]

set_option maxHeartbeats 4000000 in
private theorem sieve : ∀ i : Fin 301, let p := i.val + 6;
    p % 3 = 1 → p.Prime →
    (∃ k ∈ List.range 10, p = 2^k+1 ∨ p+1 = 2^k ∨ p = 4^k+3 ∨ p+3 = 4^k) ∨
    ∃ d ∈ factors, d ∣ 2^p-1 ∧ d ≠ 1 ∧ d ≠ 2^p-1 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a107360_R1_H3_R1_H1_R1.H1 := by
  intro p hp hi prime hres hna
  have hs := sieve ⟨p-6, by omega⟩
  simp only [Nat.sub_add_cancel hp] at hs
  rcases hs hres prime with ⟨k, _, hk⟩ | ⟨d, _, hd, h1, hne⟩
  · exact (hna ⟨k, hk⟩).elim
  -- Recover the required prime and its order as in @William7743's certificate_iff.
  have ho := prime.odd_of_ne_two (by omega)
  obtain ⟨q,hq,hq3,hsq,h4⟩ := small_witness hp prime ho
    (Or.inl (Nat.not_prime_of_dvd_of_ne hd h1 hne))
  obtain ⟨hord, hdvd⟩ := orderOf_four_eq_and_two_mul_dvd prime ho hq hq3 h4
  have hpos := Nat.le_of_dvd (by omega : 0 < q-1) hdvd
  have hne' : q ≠ 2*p+1 := by
    rintro rfl
    exact Nat.not_prime_of_dvd_of_ne (by omega : 3 ∣ 2*p+1) (by decide) (by omega) hq
  exact ⟨q,hq,by omega,hdvd,hsq,hord⟩
