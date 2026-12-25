import OMAReductions.R_oeis_a060324_R2_H1_R1_H4_R1

-- The entry at (i,j) supplies q for n = 11002 + 2*(25*i+j).
private def witnesses : List (List ℕ) := [
  [13, 11, 11, 2, 2, 5, 5, 31, 2, 13, 3, 2, 31, 2, 3, 5, 37, 2, 2, 2, 23, 11, 13, 23, 2],
  [3, 2, 41, 5, 2, 19, 2, 3, 2, 3, 5, 7, 7, 5, 13, 5, 59, 13, 3, 23, 11, 31, 2, 5, 7],
  [23, 2, 2, 53, 2, 23, 5, 2, 2, 2, 13, 17, 2, 43, 3, 5, 7, 3, 2, 7, 5, 5, 19, 13, 17],
  [13, 2, 3, 5, 2, 3, 11, 17, 2, 11, 3, 2, 17, 2, 5, 29, 5, 29, 2, 2, 23, 2, 2, 5, 2],
  [5, 167, 2, 2, 2, 5, 2, 2, 5, 3, 3, 5, 13, 47, 7, 3, 11, 13, 2, 3, 41, 41, 3, 7, 2],
  [3, 5, 2, 2, 5, 13, 2, 2, 5, 2, 5, 7, 2, 29, 3, 3, 2, 2, 2, 11, 5, 5, 13, 2, 11],
  [11, 2, 11, 2, 11, 3, 2, 3, 29, 47, 5, 5, 11, 5, 3, 13, 37, 3, 7, 2, 41, 2, 13, 5, 5],
  [5, 2, 7, 5, 3, 5, 7, 17, 5, 5, 11, 29, 2, 17, 5, 13, 11, 2, 13, 17, 5, 7, 11, 7, 3],
  [29, 2, 2, 3, 13, 11, 5, 11, 2, 2, 5, 5, 23, 2, 13, 11, 2, 17, 2, 2, 3, 17, 2, 5, 5],
  [5, 2, 2, 37, 11, 5, 7, 3, 2, 5, 3, 2, 7, 7, 2, 5, 5, 2, 5, 2, 29, 5, 2, 59, 2],
  [5, 2, 11, 23, 23, 11, 7, 11, 7, 5, 23, 5, 3, 2, 2, 5, 5, 2, 2, 5, 23, 2, 3, 7, 2],
  [23, 7, 2, 2, 2, 5, 5, 13, 2, 3, 5, 2, 17, 5, 2, 3, 7, 2, 2, 5, 13, 2, 7, 37, 3],
  [41, 5, 17, 7, 3, 3, 2, 2, 3, 7, 19, 2, 2, 2, 5, 13, 41, 29, 2, 2, 3, 7, 19, 3, 2],
  [5, 2, 11, 7, 3, 11, 11, 3, 13, 3, 3, 17, 2, 5, 5, 3, 2, 7, 3, 2, 23, 2, 11, 13, 2],
  [3, 2, 2, 3, 2, 5, 2, 13, 2, 2, 11, 2, 17, 13, 3, 29, 2, 7, 17, 5, 5, 71, 7, 5, 17],
  [11, 17, 2, 7, 2, 5, 2, 23, 5, 5, 3, 17, 2, 3, 2, 23, 19, 3, 2, 13, 23, 2, 11, 2, 7],
  [3, 5, 7, 2, 11, 13, 11, 2, 7, 3, 3, 19, 3, 17, 5, 5, 11, 2, 3, 5, 43, 2, 2, 2, 29],
  [3, 37, 7, 2, 11, 5, 2, 2, 2, 17, 13, 29, 23, 23, 11, 3, 7, 3, 5, 5, 13, 5, 73, 3, 3],
  [5, 7, 3, 19, 2, 5, 5, 2, 2, 2, 11, 2, 11, 3, 11, 13, 2, 3, 17, 13, 41, 2, 2, 3, 5],
  [3, 47, 19, 103, 2, 23, 11, 2, 5, 17, 23, 5, 3, 2, 5, 13, 2, 11, 2, 2, 13, 5, 17, 2, 2]]
-- Factorial criterion adapted from @QYshen-0521 (#204342).


private theorem gcd_iff {q m : ℕ} (hm : 2 ≤ m) (lo : m < q) (hi : q ≤ m ^ 2) :
    q.gcd (Nat.factorial m) = 1 ↔ q.Prime := by
  constructor
  · intro hc
    by_contra hn
    have hs := Nat.minFac_sq_le_self (by omega : 0 < q) hn
    have hl := (Nat.minFac_prime (by omega : q ≠ 1)).two_le
    have hq : q.minFac ≤ m := by nlinarith
    have hh := Nat.dvd_gcd (Nat.minFac_dvd q) (Nat.dvd_factorial (by omega) hq)
    rw [hc] at hh
    have := Nat.dvd_one.mp hh
    omega
  · intro hp
    exact hp.coprime_iff_not_dvd.mpr (fun h => lo.not_ge (hp.dvd_factorial.mp h))


set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a060324_R2_H1_R1_H4_R1.H1 := by
  have table : ∀ i : Fin 20, ∀ j : Fin 25,
      let q := (witnesses.getD i.val []).getD j.val 0
      let p := (11002 + 2*(25*i.val+j.val))*(q+1)-1
      q.Prime ∧ 4000 < p ∧ p ≤ 4000^2 ∧ p.gcd (Nat.factorial 4000) = 1 := by
    decide +kernel
  rintro n lo hi ⟨k,hk⟩
  let i : Fin 20 := ⟨(k-5501)/25, by omega⟩
  let j : Fin 25 := ⟨(k-5501)%25, by omega⟩
  have e : 11002 + 2*(25*i.val+j.val) = n := by dsimp [i,j]; omega
  have h := table i j
  dsimp only at h
  rw [e] at h
  exact ⟨_,h.1,(gcd_iff (by decide) h.2.1 h.2.2.1).mp h.2.2.2⟩
