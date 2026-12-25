import OMAReductions.R_oeis_a107360_R1_H3_R1_H2_R1

open OMA.S_oeis_a107360 OMA.R_oeis_a107360_R1_H3_R1

-- For p = 107 the Mersenne number is prime; use the other candidate.
private def factors : List ℕ :=
  [2351,179951,228479,7432339208719,2349023,7487,23671,13822297,643,1097,1193,297371]

set_option maxHeartbeats 4000000 in
private theorem sieve : ∀ i : Fin 301, let p := i.val + 6;
    p % 3 = 2 → p.Prime → ¬ (2*p+1).Prime →
    (∃ k ∈ List.range 10, p = 2^k+1 ∨ p+1 = 2^k ∨ p = 4^k+3 ∨ p+3 = 4^k) ∨
    ∃ d ∈ factors, d ≠ 1 ∧ ((d ∣ 2^p-1 ∧ d ≠ 2^p-1) ∨
      (d ∣ (2^p+1)/3 ∧ d ≠ (2^p+1)/3)) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a107360_R1_H3_R1_H2_R1.H1 := by
  intro p hp hi prime hres hcomp hna
  have hs := sieve ⟨p-6, by omega⟩
  simp only [Nat.sub_add_cancel hp] at hs
  rcases hs hres prime hcomp with ⟨k, _, hk⟩ | ⟨d, _, h1, hd⟩
  · exact (hna ⟨k, hk⟩).elim
  -- Recover the prime and its order as in @William7743's certificate_iff.
  have ho := prime.odd_of_ne_two (by omega)
  obtain ⟨q,hq,hq3,hsq,h4⟩ := small_witness hp prime ho
    (hd.imp (fun h => Nat.not_prime_of_dvd_of_ne h.1 h1 h.2)
      (fun h => Nat.not_prime_of_dvd_of_ne h.1 h1 h.2))
  obtain ⟨hord, hdvd⟩ := orderOf_four_eq_and_two_mul_dvd prime ho hq hq3 h4
  have hpos := Nat.le_of_dvd (by omega : 0 < q-1) hdvd
  have hne : q ≠ 2*p+1 := fun e => hcomp (e ▸ hq)
  exact ⟨q,hq,by omega,hdvd,hsq,hord⟩
