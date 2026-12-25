import OMAReductions.R_oeis_a234429_R1_H2_R1_H2_R1_H1_R1

-- Credit: @wholien
open OMA.S_oeis_a234429

-- A prime one more than a product of powers of 2, 5 and 7 needs only
-- three proper-exponent checks in Lucas's criterion.
private def mp (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | k+1, x, n => ((if n%2 = 0 then 1 else x) * mp p k (x*x%p) (n/2)) % p

private lemma mp_eq (p k x n : ℕ) (h : n < 2^k) :
    (mp p k x n : ZMod p) = (x : ZMod p)^n := by
  induction k generalizing x n with
  | zero => simp [show n = 0 by simpa using h, mp]
  | succ k ih =>
    rw [pow_succ] at h
    rw [mp, ZMod.natCast_mod, Nat.cast_mul, ih _ _ (by omega), ZMod.natCast_mod,
      Nat.cast_mul, ← sq, ← pow_mul]
    split
    · rw [Nat.cast_one, one_mul, show 2*(n/2) = n by omega]
    · rw [← pow_succ', show 2*(n/2)+1 = n by omega]

private def cert (p x : ℕ) : Prop :=
  p - 1 < 2^200 ∧ mp p 200 x (p-1) = 1 ∧
  mp p 200 x ((p-1)/2) % p ≠ 1 % p ∧ mp p 200 x ((p-1)/5) % p ≠ 1 % p ∧
  mp p 200 x ((p-1)/7) % p ≠ 1 % p

private lemma prime (p a b c x : ℕ) (e : p-1 = 2^a*5^b*7^c) (h : cert p x) : p.Prime := by
  obtain ⟨bound, full, h2, h5, h7⟩ := h
  apply lucas_primality p (x : ZMod p)
  · rw [← mp_eq p 200 x _ bound, full, Nat.cast_one]
  intro q hq hd
  rw [← mp_eq p 200 x _ (lt_of_le_of_lt (Nat.div_le_self _ _) bound),
    ← Nat.cast_one (R := ZMod p), ne_eq, ZMod.natCast_eq_natCast_iff']
  rw [e, hq.dvd_mul, hq.dvd_mul] at hd
  rcases hd with (d|d)|d
  · rw [show q = 2 from (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp (hq.dvd_of_dvd_pow d)]
    exact h2
  · rw [show q = 5 from (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp (hq.dvd_of_dvd_pow d)]
    exact h5
  · rw [show q = 7 from (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp (hq.dvd_of_dvd_pow d)]
    exact h7

private def data : ℕ → ℕ × ℕ × ℕ × ℕ
  | 0 => (4,22,3,3)
  | 1 => (1,23,1,7)
  | 2 => (55,5,1,3)
  | 3 => (3,31,1,3)
  | 4 => (44,12,4,3)
  | 5 => (3,37,1,3)
  | 6 => (67,17,1,6)
  | 7 => (75,13,1,3)
  | 8 => (36,64,1,11)
  | 9 => (13,53,1,3)
  | 10 => (102,10,1,6)
  | 11 => (106,6,2,6)
  | 12 => (106,18,2,3)
  | 13 => (23,59,3,3)
  | 14 => (100,24,2,6)
  | 15 => (4,60,2,3)
  | _ => (148,8,1,15)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private lemma checked : ∀ i < 17,
    let d := data i
    let p := 2^d.1 * 5^d.2.1 * 7^d.2.2.1 + 1
    cert p d.2.2.2 ∧ digitSum (p^2) = 121+18*i := by
  unfold cert digitSum
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a234429_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro m lo hi r
  let i := (m-112)/18
  have h := checked i (by unfold i; omega)
  refine ⟨121+18*i, by unfold i; omega, by unfold i; omega, by omega, ?_⟩
  exact ⟨_, prime _ (data i).1 (data i).2.1 (data i).2.2.1 _ rfl h.1, h.2⟩
