import OMAReductions.R_mo_495190_R1_H1_R1_H2_R1

-- Step mo-495190.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction mo-495190.R1.H1.R1.H2.R1
-- Credit: @wholien
-- H1 := ∀ p : ℕ, p ≤ 300 → p.Prime → Odd p →     ∃ q : ℕ, q.Prime ∧ q < p ^ 2 ∧ orderOf (q : ZMod (p ^ 2)) = (p ^ 2).totient

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_mo_495190_R1_H1_R1_H2_R1.H1 := by
  have table : ∀ a : Fin 301, 2 < a.val → a.val.Prime →
      let m := a.val * (a.val - 1)
      let n := a.val ^ 2
      ∃ q ∈ ([2,3,5,7,11,19,43] : List ℕ), q.Prime ∧ q < n ∧ q^m % n = 1 % n ∧
        ∀ d ∈ m.primeFactors, q^(m/d) % n ≠ 1 % n := by
    decide +kernel
  intro p h hp odd
  obtain ⟨q,_,hq,lt,full,proper⟩ := table ⟨p,by omega⟩
    (show 2 < p by obtain ⟨k,hk⟩ := odd; have := hp.two_le; omega) hp
  refine ⟨q,hq,lt,?_⟩
  rw [Nat.totient_prime_pow_succ hp 1, pow_one]
  have pos : 0 < p * (p-1) := Nat.mul_pos hp.pos (by have := hp.two_le; omega)
  apply orderOf_eq_of_pow_and_pow_div_prime pos
  · simpa using (ZMod.natCast_eq_natCast_iff' (q^(p*(p-1))) 1 (p^2)).mpr full
  · intro d hd dvd
    have mem := Nat.mem_primeFactors.mpr ⟨hd,dvd,pos.ne'⟩
    simpa using mt (ZMod.natCast_eq_natCast_iff' (q^(p*(p-1)/d)) 1 (p^2)).mp (proper d mem)
