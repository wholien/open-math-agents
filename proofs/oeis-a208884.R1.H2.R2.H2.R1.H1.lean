import OMAReductions.R_oeis_a208884_R1_H2_R2_H2_R1
import Mathlib

-- Credit: @wholien. Adapted the bounded odd-part evaluator of @alienouur
-- (#369799) and the odd-index step of @science-prince (#347733).
-- Replay only odd indices, stopping at the preimages for the 52 composites.
-- The last target, 305, needs j = 512857.
namespace CompositeOrbit
open OMA.S_oeis_a208884

def od : ℕ → ℕ → ℕ
  | 0, x => x
  | f + 1, x => if x % 2 = 0 then od f (x / 2) else x

theorem oddPart_odd (x : ℕ) (h : x % 2 = 1) : oddPart x = x := by
  have : padicValNat 2 x = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
  simp [oddPart, this]

theorem oddPart_two_mul (y : ℕ) (hy : y ≠ 0) : oddPart (2 * y) = oddPart y := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h : padicValNat 2 (2 * y) = padicValNat 2 y + 1 := by
    rw [padicValNat.mul (by norm_num) hy, padicValNat_self]; omega
  unfold oddPart
  rw [h, pow_succ, mul_comm (2 ^ padicValNat 2 y) 2]
  exact Nat.mul_div_mul_left _ _ (by norm_num)

theorem od_spec : ∀ (f x : ℕ), x ≠ 0 → od f x % 2 = 1 → oddPart x = od f x := by
  intro f
  induction f with
  | zero => intro x _ h; simp only [od] at h ⊢; exact oddPart_odd x h
  | succ f ih =>
    intro x hx h
    by_cases he : x % 2 = 0
    · simp only [od, he, if_true] at h ⊢
      have hx2 : x = 2 * (x / 2) := by omega
      rw [← ih (x / 2) (by omega) h]
      conv_lhs => rw [hx2]
      exact oddPart_two_mul _ (by omega)
    · simp only [od, he, if_false] at h ⊢
      exact oddPart_odd x h

private lemma oddPart_of_odd {x : ℕ} (hx : Odd x) : oddPart x = x := by
  have hnd : ¬ 2 ∣ x := fun hd => Nat.not_even_iff_odd.mpr hx (even_iff_two_dvd.mpr hd)
  simp [oddPart, padicValNat.eq_zero_of_not_dvd hnd]

private lemma odd_oddPart {x : ℕ} (hx : 0 < x) : Odd (oddPart x) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hdiv : 2 ^ padicValNat 2 x ∣ x := pow_padicValNat_dvd
  have hne : ¬ 2 ∣ oddPart x := by
    intro h2
    have hmul : 2 ^ (padicValNat 2 x + 1) ∣ x := by
      have hx' : x = 2 ^ padicValNat 2 x * oddPart x := (Nat.mul_div_cancel' hdiv).symm
      rw [pow_succ]
      conv_rhs => rw [hx']
      exact Nat.mul_dvd_mul_left _ h2
    have hle := (padicValNat_dvd_iff_le (Nat.ne_of_gt hx)).mp hmul
    omega
  exact Nat.not_even_iff_odd.mp (fun he => hne (even_iff_two_dvd.mp he))

private lemma a_pos_and_odd (n : ℕ) : 0 < a n ∧ Odd (a n) := by
  induction n with
  | zero => exact ⟨by decide, by decide⟩
  | succ k ih =>
    cases k with
    | zero => exact ⟨by decide, by decide⟩
    | succ r =>
      have hpos : 0 < a (r + 1) + (r + 2) := by
        have := ih.1
        omega
      have hodd : Odd (oddPart (a (r + 1) + (r + 2))) := odd_oddPart hpos
      have hpos' : 0 < oddPart (a (r + 1) + (r + 2)) := by
        obtain ⟨t, ht⟩ := hodd; omega
      exact ⟨hpos', hodd⟩

private lemma a_even_step {j : ℕ} (hj : 1 ≤ j) : a (2 * j) = a (2 * j - 1) + 2 * j := by
  have heq : 2 * j = (2 * j - 2) + 2 := by omega
  have heq1 : (2 * j - 2) + 1 = 2 * j - 1 := by omega
  have hdef : a (2 * j) = oddPart (a (2 * j - 1) + 2 * j) := by
    rw [heq]
    change oddPart (a ((2 * j - 2) + 1) + ((2 * j - 2) + 2)) = _
    rw [heq1, ← heq]
  rw [hdef]
  have hodd_prev : Odd (a (2 * j - 1)) := (a_pos_and_odd (2 * j - 1)).2
  have hodd_sum : Odd (a (2 * j - 1) + 2 * j) := by
    obtain ⟨t, ht⟩ := hodd_prev
    exact ⟨t + j, by omega⟩
  exact oddPart_of_odd hodd_sum

private lemma a_odd_step {j : ℕ} (hj : 1 ≤ j) :
    a (2 * j + 1) = oddPart (a (2 * j - 1) + 4 * j + 1) := by
  have heq : 2 * j + 1 = (2 * j - 1) + 2 := by omega
  have heq1 : (2 * j - 1) + 1 = 2 * j := by omega
  have hdef : a (2 * j + 1) = oddPart (a (2 * j) + (2 * j + 1)) := by
    rw [heq]; change oddPart (a ((2 * j - 1) + 1) + ((2 * j - 1) + 2)) = _; rw [heq1]
  rw [hdef, a_even_step hj]
  congr 1
  omega

def run (T : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | f + 1, x =>
    match od 24 (x + 4 * (T - f) + 1) with
    | 0 => 0
    | y + 1 => if y % 2 = 0 then run T f (y + 1) else 0

theorem run_spec (T : ℕ) : ∀ f x, f ≤ T → a (2 * (T - f) + 1) = x → run T f x ≠ 0 →
    a (2 * T + 1) = run T f x := by
  intro f
  induction f with
  | zero => intro x _ h _; simpa [run] using h
  | succ f ih =>
    intro x hf h hr
    unfold run at hr ⊢
    cases hod : od 24 (x + 4 * (T - f) + 1) with
    | zero => simp [hod] at hr
    | succ y =>
      by_cases hy : y % 2 = 0
      · simp only [hod, hy, if_true] at hr ⊢
        apply ih _ (by omega) _ hr
        rw [a_odd_step (by omega), show 2 * (T - f) - 1 = 2 * (T - (f + 1)) + 1 by omega, h]
        rw [od_spec 24 _ (by omega) (by rw [hod]; omega), hod]
      · simp [hod, hy] at hr

theorem chain (S T f x v : ℕ) (hS : S + f = T) (h : a (2 * S + 1) = x)
    (hr : run T f x = v) (hv : v ≠ 0) : a (2 * T + 1) = v := by
  rw [← hr]
  apply run_spec T f x (by omega) _ (by rw [hr]; exact hv)
  rwa [show T - f = S by omega]

theorem c0 : a (2 * 0 + 1) = 1 := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c81 : a (2 * 81 + 1) = 289 := by
  exact chain 0 81 81 1 289 (by decide) c0 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c82 : a (2 * 82 + 1) = 309 := by
  exact chain 81 82 1 289 309 (by decide) c81 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c83 : a (2 * 83 + 1) = 321 := by
  exact chain 82 83 1 309 321 (by decide) c82 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c89 : a (2 * 89 + 1) = 321 := by
  exact chain 83 89 6 321 321 (by decide) c83 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c91 : a (2 * 91 + 1) = 353 := by
  exact chain 89 91 2 321 353 (by decide) c89 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c139 : a (2 * 139 + 1) = 129 := by
  exact chain 91 139 48 353 129 (by decide) c91 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c148 : a (2 * 148 + 1) = 389 := by
  exact chain 139 148 9 129 389 (by decide) c139 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c155 : a (2 * 155 + 1) = 145 := by
  exact chain 148 155 7 389 145 (by decide) c148 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c162 : a (2 * 162 + 1) = 237 := by
  exact chain 155 162 7 145 237 (by decide) c155 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c174 : a (2 * 174 + 1) = 37 := by
  exact chain 162 174 12 237 37 (by decide) c162 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c175 : a (2 * 175 + 1) = 369 := by
  exact chain 174 175 1 37 369 (by decide) c174 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c194 : a (2 * 194 + 1) = 317 := by
  exact chain 175 194 19 369 317 (by decide) c175 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c200 : a (2 * 200 + 1) = 655 := by
  exact chain 194 200 6 317 655 (by decide) c194 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c207 : a (2 * 207 + 1) = 337 := by
  exact chain 200 207 7 655 337 (by decide) c200 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c215 : a (2 * 215 + 1) = 193 := by
  exact chain 207 215 8 337 193 (by decide) c207 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c217 : a (2 * 217 + 1) = 699 := by
  exact chain 215 217 2 193 699 (by decide) c215 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c231 : a (2 * 231 + 1) = 81 := by
  exact chain 217 231 14 699 81 (by decide) c217 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c236 : a (2 * 236 + 1) = 77 := by
  exact chain 231 236 5 81 77 (by decide) c231 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c242 : a (2 * 242 + 1) = 359 := by
  exact chain 236 242 6 77 359 (by decide) c236 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c258 : a (2 * 258 + 1) = 823 := by
  exact chain 242 258 16 359 823 (by decide) c242 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c265 : a (2 * 265 + 1) = 891 := by
  exact chain 258 265 7 823 891 (by decide) c258 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c273 : a (2 * 273 + 1) = 523 := by
  exact chain 265 273 8 891 523 (by decide) c265 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c277 : a (2 * 277 + 1) = 1019 := by
  exact chain 273 277 4 523 1019 (by decide) c273 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c286 : a (2 * 286 + 1) = 29 := by
  exact chain 277 286 9 1019 29 (by decide) c277 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c289 : a (2 * 289 + 1) = 507 := by
  exact chain 286 289 3 29 507 (by decide) c286 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c295 : a (2 * 295 + 1) = 531 := by
  exact chain 289 295 6 507 531 (by decide) c289 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c308 : a (2 * 308 + 1) = 655 := by
  exact chain 295 308 13 531 655 (by decide) c295 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c315 : a (2 * 315 + 1) = 1059 := by
  exact chain 308 315 7 655 1059 (by decide) c308 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c342 : a (2 * 342 + 1) = 1015 := by
  exact chain 315 342 27 1059 1015 (by decide) c315 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c346 : a (2 * 346 + 1) = 711 := by
  exact chain 342 346 4 1015 711 (by decide) c342 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c365 : a (2 * 365 + 1) = 43 := by
  exact chain 346 365 19 711 43 (by decide) c346 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c396 : a (2 * 396 + 1) = 671 := by
  exact chain 365 396 31 43 671 (by decide) c365 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c442 : a (2 * 442 + 1) = 231 := by
  exact chain 396 442 46 671 231 (by decide) c396 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c452 : a (2 * 452 + 1) = 431 := by
  exact chain 442 452 10 231 431 (by decide) c442 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c550 : a (2 * 550 + 1) = 1675 := by
  exact chain 452 550 98 431 1675 (by decide) c452 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c568 : a (2 * 568 + 1) = 1219 := by
  exact chain 550 568 18 1675 1219 (by decide) c550 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c735 : a (2 * 735 + 1) = 807 := by
  exact chain 568 735 167 1219 807 (by decide) c568 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c844 : a (2 * 844 + 1) = 979 := by
  exact chain 735 844 109 807 979 (by decide) c735 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c1010 : a (2 * 1010 + 1) = 379 := by
  exact chain 844 1010 166 979 379 (by decide) c844 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c1323 : a (2 * 1323 + 1) = 1951 := by
  exact chain 1010 1323 313 379 1951 (by decide) c1010 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c1726 : a (2 * 1726 + 1) = 723 := by
  exact chain 1323 1726 403 1951 723 (by decide) c1323 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c1837 : a (2 * 1837 + 1) = 4071 := by
  exact chain 1726 1837 111 723 4071 (by decide) c1726 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c2019 : a (2 * 2019 + 1) = 6031 := by
  exact chain 1837 2019 182 4071 6031 (by decide) c1837 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c2401 : a (2 * 2401 + 1) = 2583 := by
  exact chain 2019 2401 382 6031 2583 (by decide) c2019 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c2414 : a (2 * 2414 + 1) = 5731 := by
  exact chain 2401 2414 13 2583 5731 (by decide) c2401 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c4002 : a (2 * 4002 + 1) = 2323 := by
  have c2926 := chain 2414 2926 512 5731 2295 (by decide) c2414 (by decide +kernel) (by decide)
  have c3438 := chain 2926 3438 512 2295 391 (by decide) c2926 (by decide +kernel) (by decide)
  have c3950 := chain 3438 3950 512 391 4079 (by decide) c3438 (by decide +kernel) (by decide)
  exact chain 3950 4002 52 4079 2323 (by decide) c3950 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c5929 : a (2 * 5929 + 1) = 9367 := by
  have c4514 := chain 4002 4514 512 2323 1515 (by decide) c4002 (by decide +kernel) (by decide)
  have c5026 := chain 4514 5026 512 1515 1895 (by decide) c4514 (by decide +kernel) (by decide)
  have c5538 := chain 5026 5538 512 1895 18611 (by decide) c5026 (by decide +kernel) (by decide)
  exact chain 5538 5929 391 18611 9367 (by decide) c5538 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c6860 : a (2 * 6860 + 1) = 4363 := by
  have c6441 := chain 5929 6441 512 9367 9329 (by decide) c5929 (by decide +kernel) (by decide)
  exact chain 6441 6860 419 9329 4363 (by decide) c6441 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c7093 : a (2 * 7093 + 1) = 24487 := by
  exact chain 6860 7093 233 4363 24487 (by decide) c6860 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c8060 : a (2 * 8060 + 1) = 22155 := by
  have c7605 := chain 7093 7605 512 24487 14247 (by decide) c7093 (by decide +kernel) (by decide)
  exact chain 7605 8060 455 14247 22155 (by decide) c7605 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c10339 : a (2 * 10339 + 1) = 239 := by
  have c8572 := chain 8060 8572 512 22155 3269 (by decide) c8060 (by decide +kernel) (by decide)
  have c9084 := chain 8572 9084 512 3269 30525 (by decide) c8572 (by decide +kernel) (by decide)
  have c9596 := chain 9084 9596 512 30525 16703 (by decide) c9084 (by decide +kernel) (by decide)
  have c10108 := chain 9596 10108 512 16703 30677 (by decide) c9596 (by decide +kernel) (by decide)
  exact chain 10108 10339 231 30677 239 (by decide) c10108 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c26723 : a (2 * 26723 + 1) = 83623 := by
  have c10851 := chain 10339 10851 512 239 8789 (by decide) c10339 (by decide +kernel) (by decide)
  have c11363 := chain 10851 11363 512 8789 40125 (by decide) c10851 (by decide +kernel) (by decide)
  have c11875 := chain 11363 11875 512 40125 10637 (by decide) c11363 (by decide +kernel) (by decide)
  have c12387 := chain 11875 12387 512 10637 35261 (by decide) c11875 (by decide +kernel) (by decide)
  have c12899 := chain 12387 12899 512 35261 13565 (by decide) c12387 (by decide +kernel) (by decide)
  have c13411 := chain 12899 13411 512 13565 11689 (by decide) c12899 (by decide +kernel) (by decide)
  have c13923 := chain 13411 13923 512 11689 43011 (by decide) c13411 (by decide +kernel) (by decide)
  have c14435 := chain 13923 14435 512 43011 2645 (by decide) c13923 (by decide +kernel) (by decide)
  have c14947 := chain 14435 14947 512 2645 11243 (by decide) c14435 (by decide +kernel) (by decide)
  have c15459 := chain 14947 15459 512 11243 48557 (by decide) c14947 (by decide +kernel) (by decide)
  have c15971 := chain 15459 15971 512 48557 32577 (by decide) c15459 (by decide +kernel) (by decide)
  have c16483 := chain 15971 16483 512 32577 41935 (by decide) c15971 (by decide +kernel) (by decide)
  have c16995 := chain 16483 16995 512 41935 48337 (by decide) c16483 (by decide +kernel) (by decide)
  have c17507 := chain 16995 17507 512 48337 46719 (by decide) c16995 (by decide +kernel) (by decide)
  have c18019 := chain 17507 18019 512 46719 55891 (by decide) c17507 (by decide +kernel) (by decide)
  have c18531 := chain 18019 18531 512 55891 45805 (by decide) c18019 (by decide +kernel) (by decide)
  have c19043 := chain 18531 19043 512 45805 44455 (by decide) c18531 (by decide +kernel) (by decide)
  have c19555 := chain 19043 19555 512 44455 75603 (by decide) c19043 (by decide +kernel) (by decide)
  have c20067 := chain 19555 20067 512 75603 48367 (by decide) c19555 (by decide +kernel) (by decide)
  have c20579 := chain 20067 20579 512 48367 1137 (by decide) c20067 (by decide +kernel) (by decide)
  have c21091 := chain 20579 21091 512 1137 49241 (by decide) c20579 (by decide +kernel) (by decide)
  have c21603 := chain 21091 21603 512 49241 44643 (by decide) c21091 (by decide +kernel) (by decide)
  have c22115 := chain 21603 22115 512 44643 47887 (by decide) c21603 (by decide +kernel) (by decide)
  have c22627 := chain 22115 22627 512 47887 78245 (by decide) c22115 (by decide +kernel) (by decide)
  have c23139 := chain 22627 23139 512 78245 79747 (by decide) c22627 (by decide +kernel) (by decide)
  have c23651 := chain 23139 23651 512 79747 88463 (by decide) c23139 (by decide +kernel) (by decide)
  have c24163 := chain 23651 24163 512 88463 16027 (by decide) c23651 (by decide +kernel) (by decide)
  have c24675 := chain 24163 24675 512 16027 63079 (by decide) c24163 (by decide +kernel) (by decide)
  have c25187 := chain 24675 25187 512 63079 4135 (by decide) c24675 (by decide +kernel) (by decide)
  have c25699 := chain 25187 25699 512 4135 43399 (by decide) c25187 (by decide +kernel) (by decide)
  have c26211 := chain 25699 26211 512 43399 85133 (by decide) c25699 (by decide +kernel) (by decide)
  exact chain 26211 26723 512 85133 83623 (by decide) c26211 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c43107 : a (2 * 43107 + 1) = 153591 := by
  have c27235 := chain 26723 27235 512 83623 61491 (by decide) c26723 (by decide +kernel) (by decide)
  have c27747 := chain 27235 27747 512 61491 56183 (by decide) c27235 (by decide +kernel) (by decide)
  have c28259 := chain 27747 28259 512 56183 29713 (by decide) c27747 (by decide +kernel) (by decide)
  have c28771 := chain 28259 28771 512 29713 51807 (by decide) c28259 (by decide +kernel) (by decide)
  have c29283 := chain 28771 29283 512 51807 16721 (by decide) c28771 (by decide +kernel) (by decide)
  have c29795 := chain 29283 29795 512 16721 39559 (by decide) c29283 (by decide +kernel) (by decide)
  have c30307 := chain 29795 30307 512 39559 96659 (by decide) c29795 (by decide +kernel) (by decide)
  have c30819 := chain 30307 30819 512 96659 57561 (by decide) c30307 (by decide +kernel) (by decide)
  have c31331 := chain 30819 31331 512 57561 13405 (by decide) c30819 (by decide +kernel) (by decide)
  have c31843 := chain 31331 31843 512 13405 34211 (by decide) c31331 (by decide +kernel) (by decide)
  have c32355 := chain 31843 32355 512 34211 55753 (by decide) c31843 (by decide +kernel) (by decide)
  have c32867 := chain 32355 32867 512 55753 129797 (by decide) c32355 (by decide +kernel) (by decide)
  have c33379 := chain 32867 33379 512 129797 68713 (by decide) c32867 (by decide +kernel) (by decide)
  have c33891 := chain 33379 33891 512 68713 99399 (by decide) c33379 (by decide +kernel) (by decide)
  have c34403 := chain 33891 34403 512 99399 48835 (by decide) c33891 (by decide +kernel) (by decide)
  have c34915 := chain 34403 34915 512 48835 136705 (by decide) c34403 (by decide +kernel) (by decide)
  have c35427 := chain 34915 35427 512 136705 129511 (by decide) c34915 (by decide +kernel) (by decide)
  have c35939 := chain 35427 35939 512 129511 86559 (by decide) c35427 (by decide +kernel) (by decide)
  have c36451 := chain 35939 36451 512 86559 52773 (by decide) c35939 (by decide +kernel) (by decide)
  have c36963 := chain 36451 36963 512 52773 85679 (by decide) c36451 (by decide +kernel) (by decide)
  have c37475 := chain 36963 37475 512 85679 2253 (by decide) c36963 (by decide +kernel) (by decide)
  have c37987 := chain 37475 37987 512 2253 121923 (by decide) c37475 (by decide +kernel) (by decide)
  have c38499 := chain 37987 38499 512 121923 99871 (by decide) c37987 (by decide +kernel) (by decide)
  have c39011 := chain 38499 39011 512 99871 67815 (by decide) c38499 (by decide +kernel) (by decide)
  have c39523 := chain 39011 39523 512 67815 153993 (by decide) c39011 (by decide +kernel) (by decide)
  have c40035 := chain 39523 40035 512 153993 2051 (by decide) c39523 (by decide +kernel) (by decide)
  have c40547 := chain 40035 40547 512 2051 5995 (by decide) c40035 (by decide +kernel) (by decide)
  have c41059 := chain 40547 41059 512 5995 79041 (by decide) c40547 (by decide +kernel) (by decide)
  have c41571 := chain 41059 41571 512 79041 6877 (by decide) c41059 (by decide +kernel) (by decide)
  have c42083 := chain 41571 42083 512 6877 71021 (by decide) c41571 (by decide +kernel) (by decide)
  have c42595 := chain 42083 42595 512 71021 52937 (by decide) c42083 (by decide +kernel) (by decide)
  exact chain 42595 43107 512 52937 153591 (by decide) c42595 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c59491 : a (2 * 59491 + 1) = 74703 := by
  have c43619 := chain 43107 43619 512 153591 83003 (by decide) c43107 (by decide +kernel) (by decide)
  have c44131 := chain 43619 44131 512 83003 141899 (by decide) c43619 (by decide +kernel) (by decide)
  have c44643 := chain 44131 44643 512 141899 11237 (by decide) c44131 (by decide +kernel) (by decide)
  have c45155 := chain 44643 45155 512 11237 77857 (by decide) c44643 (by decide +kernel) (by decide)
  have c45667 := chain 45155 45667 512 77857 142373 (by decide) c45155 (by decide +kernel) (by decide)
  have c46179 := chain 45667 46179 512 142373 169023 (by decide) c45667 (by decide +kernel) (by decide)
  have c46691 := chain 46179 46691 512 169023 80323 (by decide) c46179 (by decide +kernel) (by decide)
  have c47203 := chain 46691 47203 512 80323 17369 (by decide) c46691 (by decide +kernel) (by decide)
  have c47715 := chain 47203 47715 512 17369 60793 (by decide) c47203 (by decide +kernel) (by decide)
  have c48227 := chain 47715 48227 512 60793 26615 (by decide) c47715 (by decide +kernel) (by decide)
  have c48739 := chain 48227 48739 512 26615 190617 (by decide) c48227 (by decide +kernel) (by decide)
  have c49251 := chain 48739 49251 512 190617 168355 (by decide) c48739 (by decide +kernel) (by decide)
  have c49763 := chain 49251 49763 512 168355 170641 (by decide) c49251 (by decide +kernel) (by decide)
  have c50275 := chain 49763 50275 512 170641 175025 (by decide) c49763 (by decide +kernel) (by decide)
  have c50787 := chain 50275 50787 512 175025 89807 (by decide) c50275 (by decide +kernel) (by decide)
  have c51299 := chain 50787 51299 512 89807 193937 (by decide) c50787 (by decide +kernel) (by decide)
  have c51811 := chain 51299 51811 512 193937 178417 (by decide) c51299 (by decide +kernel) (by decide)
  have c52323 := chain 51811 52323 512 178417 43935 (by decide) c51811 (by decide +kernel) (by decide)
  have c52835 := chain 52323 52835 512 43935 178519 (by decide) c52323 (by decide +kernel) (by decide)
  have c53347 := chain 52835 53347 512 178519 2651 (by decide) c52835 (by decide +kernel) (by decide)
  have c53859 := chain 53347 53859 512 2651 199559 (by decide) c53347 (by decide +kernel) (by decide)
  have c54371 := chain 53859 54371 512 199559 64131 (by decide) c53859 (by decide +kernel) (by decide)
  have c54883 := chain 54371 54883 512 64131 23957 (by decide) c54371 (by decide +kernel) (by decide)
  have c55395 := chain 54883 55395 512 23957 127795 (by decide) c54883 (by decide +kernel) (by decide)
  have c55907 := chain 55395 55907 512 127795 148839 (by decide) c55395 (by decide +kernel) (by decide)
  have c56419 := chain 55907 56419 512 148839 218337 (by decide) c55907 (by decide +kernel) (by decide)
  have c56931 := chain 56419 56931 512 218337 127021 (by decide) c56419 (by decide +kernel) (by decide)
  have c57443 := chain 56931 57443 512 127021 180421 (by decide) c56931 (by decide +kernel) (by decide)
  have c57955 := chain 57443 57955 512 180421 5837 (by decide) c57443 (by decide +kernel) (by decide)
  have c58467 := chain 57955 58467 512 5837 25347 (by decide) c57955 (by decide +kernel) (by decide)
  have c58979 := chain 58467 58979 512 25347 19823 (by decide) c58467 (by decide +kernel) (by decide)
  exact chain 58979 59491 512 19823 74703 (by decide) c58979 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c75875 : a (2 * 75875 + 1) = 237519 := by
  have c60003 := chain 59491 60003 512 74703 81043 (by decide) c59491 (by decide +kernel) (by decide)
  have c60515 := chain 60003 60515 512 81043 71355 (by decide) c60003 (by decide +kernel) (by decide)
  have c61027 := chain 60515 61027 512 71355 231517 (by decide) c60515 (by decide +kernel) (by decide)
  have c61539 := chain 61027 61539 512 231517 128061 (by decide) c61027 (by decide +kernel) (by decide)
  have c62051 := chain 61539 62051 512 128061 182917 (by decide) c61539 (by decide +kernel) (by decide)
  have c62563 := chain 62051 62563 512 182917 153227 (by decide) c62051 (by decide +kernel) (by decide)
  have c63075 := chain 62563 63075 512 153227 224027 (by decide) c62563 (by decide +kernel) (by decide)
  have c63587 := chain 63075 63587 512 224027 189325 (by decide) c63075 (by decide +kernel) (by decide)
  have c64099 := chain 63587 64099 512 189325 214931 (by decide) c63587 (by decide +kernel) (by decide)
  have c64611 := chain 64099 64611 512 214931 148111 (by decide) c64099 (by decide +kernel) (by decide)
  have c65123 := chain 64611 65123 512 148111 30809 (by decide) c64611 (by decide +kernel) (by decide)
  have c65635 := chain 65123 65635 512 30809 38637 (by decide) c65123 (by decide +kernel) (by decide)
  have c66147 := chain 65635 66147 512 38637 212203 (by decide) c65635 (by decide +kernel) (by decide)
  have c66659 := chain 66147 66659 512 212203 197517 (by decide) c66147 (by decide +kernel) (by decide)
  have c67171 := chain 66659 67171 512 197517 63305 (by decide) c66659 (by decide +kernel) (by decide)
  have c67683 := chain 67171 67683 512 63305 79231 (by decide) c67171 (by decide +kernel) (by decide)
  have c68195 := chain 67683 68195 512 79231 166555 (by decide) c67683 (by decide +kernel) (by decide)
  have c68707 := chain 68195 68707 512 166555 234177 (by decide) c68195 (by decide +kernel) (by decide)
  have c69219 := chain 68707 69219 512 234177 168483 (by decide) c68707 (by decide +kernel) (by decide)
  have c69731 := chain 69219 69731 512 168483 74745 (by decide) c69219 (by decide +kernel) (by decide)
  have c70243 := chain 69731 70243 512 74745 269829 (by decide) c69731 (by decide +kernel) (by decide)
  have c70755 := chain 70243 70755 512 269829 25855 (by decide) c70243 (by decide +kernel) (by decide)
  have c71267 := chain 70755 71267 512 25855 118231 (by decide) c70755 (by decide +kernel) (by decide)
  have c71779 := chain 71267 71779 512 118231 158443 (by decide) c71267 (by decide +kernel) (by decide)
  have c72291 := chain 71779 72291 512 158443 151271 (by decide) c71779 (by decide +kernel) (by decide)
  have c72803 := chain 72291 72803 512 151271 211747 (by decide) c72291 (by decide +kernel) (by decide)
  have c73315 := chain 72803 73315 512 211747 195403 (by decide) c72803 (by decide +kernel) (by decide)
  have c73827 := chain 73315 73827 512 195403 226395 (by decide) c73315 (by decide +kernel) (by decide)
  have c74339 := chain 73827 74339 512 226395 93497 (by decide) c73827 (by decide +kernel) (by decide)
  have c74851 := chain 74339 74851 512 93497 136611 (by decide) c74339 (by decide +kernel) (by decide)
  have c75363 := chain 74851 75363 512 136611 261111 (by decide) c74851 (by decide +kernel) (by decide)
  exact chain 75363 75875 512 261111 237519 (by decide) c75363 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c92259 : a (2 * 92259 + 1) = 12989 := by
  have c76387 := chain 75875 76387 512 237519 37129 (by decide) c75875 (by decide +kernel) (by decide)
  have c76899 := chain 76387 76899 512 37129 274181 (by decide) c76387 (by decide +kernel) (by decide)
  have c77411 := chain 76899 77411 512 274181 211779 (by decide) c76899 (by decide +kernel) (by decide)
  have c77923 := chain 77411 77923 512 211779 66841 (by decide) c77411 (by decide +kernel) (by decide)
  have c78435 := chain 77923 78435 512 66841 151993 (by decide) c77923 (by decide +kernel) (by decide)
  have c78947 := chain 78435 78947 512 151993 105133 (by decide) c78435 (by decide +kernel) (by decide)
  have c79459 := chain 78947 79459 512 105133 138525 (by decide) c78947 (by decide +kernel) (by decide)
  have c79971 := chain 79459 79971 512 138525 288873 (by decide) c79459 (by decide +kernel) (by decide)
  have c80483 := chain 79971 80483 512 288873 207147 (by decide) c79971 (by decide +kernel) (by decide)
  have c80995 := chain 80483 80995 512 207147 2089 (by decide) c80483 (by decide +kernel) (by decide)
  have c81507 := chain 80995 81507 512 2089 14881 (by decide) c80995 (by decide +kernel) (by decide)
  have c82019 := chain 81507 82019 512 14881 234589 (by decide) c81507 (by decide +kernel) (by decide)
  have c82531 := chain 82019 82531 512 234589 269935 (by decide) c82019 (by decide +kernel) (by decide)
  have c83043 := chain 82531 83043 512 269935 202567 (by decide) c82531 (by decide +kernel) (by decide)
  have c83555 := chain 83043 83555 512 202567 290981 (by decide) c83043 (by decide +kernel) (by decide)
  have c84067 := chain 83555 84067 512 290981 248221 (by decide) c83555 (by decide +kernel) (by decide)
  have c84579 := chain 84067 84579 512 248221 199049 (by decide) c84067 (by decide +kernel) (by decide)
  have c85091 := chain 84579 85091 512 199049 108915 (by decide) c84579 (by decide +kernel) (by decide)
  have c85603 := chain 85091 85603 512 108915 181781 (by decide) c85091 (by decide +kernel) (by decide)
  have c86115 := chain 85603 86115 512 181781 204983 (by decide) c85603 (by decide +kernel) (by decide)
  have c86627 := chain 86115 86627 512 204983 214565 (by decide) c86115 (by decide +kernel) (by decide)
  have c87139 := chain 86627 87139 512 214565 103023 (by decide) c86627 (by decide +kernel) (by decide)
  have c87651 := chain 87139 87651 512 103023 284073 (by decide) c87139 (by decide +kernel) (by decide)
  have c88163 := chain 87651 88163 512 284073 299827 (by decide) c87651 (by decide +kernel) (by decide)
  have c88675 := chain 88163 88675 512 299827 216467 (by decide) c88163 (by decide +kernel) (by decide)
  have c89187 := chain 88675 89187 512 216467 234889 (by decide) c88675 (by decide +kernel) (by decide)
  have c89699 := chain 89187 89699 512 234889 299911 (by decide) c89187 (by decide +kernel) (by decide)
  have c90211 := chain 89699 90211 512 299911 252305 (by decide) c89699 (by decide +kernel) (by decide)
  have c90723 := chain 90211 90723 512 252305 322073 (by decide) c90211 (by decide +kernel) (by decide)
  have c91235 := chain 90723 91235 512 322073 333313 (by decide) c90723 (by decide +kernel) (by decide)
  have c91747 := chain 91235 91747 512 333313 117355 (by decide) c91235 (by decide +kernel) (by decide)
  exact chain 91747 92259 512 117355 12989 (by decide) c91747 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c108643 : a (2 * 108643 + 1) = 426471 := by
  have c92771 := chain 92259 92771 512 12989 4899 (by decide) c92259 (by decide +kernel) (by decide)
  have c93283 := chain 92771 93283 512 4899 192043 (by decide) c92771 (by decide +kernel) (by decide)
  have c93795 := chain 93283 93795 512 192043 349521 (by decide) c93283 (by decide +kernel) (by decide)
  have c94307 := chain 93795 94307 512 349521 351911 (by decide) c93795 (by decide +kernel) (by decide)
  have c94819 := chain 94307 94819 512 351911 103881 (by decide) c94307 (by decide +kernel) (by decide)
  have c95331 := chain 94819 95331 512 103881 317425 (by decide) c94819 (by decide +kernel) (by decide)
  have c95843 := chain 95331 95843 512 317425 349895 (by decide) c95331 (by decide +kernel) (by decide)
  have c96355 := chain 95843 96355 512 349895 186813 (by decide) c95843 (by decide +kernel) (by decide)
  have c96867 := chain 96355 96867 512 186813 23151 (by decide) c96355 (by decide +kernel) (by decide)
  have c97379 := chain 96867 97379 512 23151 137827 (by decide) c96867 (by decide +kernel) (by decide)
  have c97891 := chain 97379 97891 512 137827 299279 (by decide) c97379 (by decide +kernel) (by decide)
  have c98403 := chain 97891 98403 512 299279 82395 (by decide) c97891 (by decide +kernel) (by decide)
  have c98915 := chain 98403 98915 512 82395 291533 (by decide) c98403 (by decide +kernel) (by decide)
  have c99427 := chain 98915 99427 512 291533 23513 (by decide) c98915 (by decide +kernel) (by decide)
  have c99939 := chain 99427 99939 512 23513 245355 (by decide) c99427 (by decide +kernel) (by decide)
  have c100451 := chain 99939 100451 512 245355 56151 (by decide) c99939 (by decide +kernel) (by decide)
  have c100963 := chain 100451 100963 512 56151 101967 (by decide) c100451 (by decide +kernel) (by decide)
  have c101475 := chain 100963 101475 512 101967 175989 (by decide) c100963 (by decide +kernel) (by decide)
  have c101987 := chain 101475 101987 512 175989 246065 (by decide) c101475 (by decide +kernel) (by decide)
  have c102499 := chain 101987 102499 512 246065 193143 (by decide) c101987 (by decide +kernel) (by decide)
  have c103011 := chain 102499 103011 512 193143 133961 (by decide) c102499 (by decide +kernel) (by decide)
  have c103523 := chain 103011 103523 512 133961 146397 (by decide) c103011 (by decide +kernel) (by decide)
  have c104035 := chain 103523 104035 512 146397 120045 (by decide) c103523 (by decide +kernel) (by decide)
  have c104547 := chain 104035 104547 512 120045 51631 (by decide) c104035 (by decide +kernel) (by decide)
  have c105059 := chain 104547 105059 512 51631 34795 (by decide) c104547 (by decide +kernel) (by decide)
  have c105571 := chain 105059 105571 512 34795 186811 (by decide) c105059 (by decide +kernel) (by decide)
  have c106083 := chain 105571 106083 512 186811 410387 (by decide) c105571 (by decide +kernel) (by decide)
  have c106595 := chain 106083 106595 512 410387 305805 (by decide) c106083 (by decide +kernel) (by decide)
  have c107107 := chain 106595 107107 512 305805 139493 (by decide) c106595 (by decide +kernel) (by decide)
  have c107619 := chain 107107 107619 512 139493 241709 (by decide) c107107 (by decide +kernel) (by decide)
  have c108131 := chain 107619 108131 512 241709 294877 (by decide) c107619 (by decide +kernel) (by decide)
  exact chain 108131 108643 512 294877 426471 (by decide) c108131 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c125027 : a (2 * 125027 + 1) = 408795 := by
  have c109155 := chain 108643 109155 512 426471 242101 (by decide) c108643 (by decide +kernel) (by decide)
  have c109667 := chain 109155 109667 512 242101 51409 (by decide) c109155 (by decide +kernel) (by decide)
  have c110179 := chain 109667 110179 512 51409 139531 (by decide) c109667 (by decide +kernel) (by decide)
  have c110691 := chain 110179 110691 512 139531 148027 (by decide) c110179 (by decide +kernel) (by decide)
  have c111203 := chain 110691 111203 512 148027 181081 (by decide) c110691 (by decide +kernel) (by decide)
  have c111715 := chain 111203 111715 512 181081 197317 (by decide) c111203 (by decide +kernel) (by decide)
  have c112227 := chain 111715 112227 512 197317 324009 (by decide) c111715 (by decide +kernel) (by decide)
  have c112739 := chain 112227 112739 512 324009 323325 (by decide) c112227 (by decide +kernel) (by decide)
  have c113251 := chain 112739 113251 512 323325 24299 (by decide) c112739 (by decide +kernel) (by decide)
  have c113763 := chain 113251 113763 512 24299 392087 (by decide) c113251 (by decide +kernel) (by decide)
  have c114275 := chain 113763 114275 512 392087 350969 (by decide) c113763 (by decide +kernel) (by decide)
  have c114787 := chain 114275 114787 512 350969 73377 (by decide) c114275 (by decide +kernel) (by decide)
  have c115299 := chain 114787 115299 512 73377 107641 (by decide) c114787 (by decide +kernel) (by decide)
  have c115811 := chain 115299 115811 512 107641 347873 (by decide) c115299 (by decide +kernel) (by decide)
  have c116323 := chain 115811 116323 512 347873 218077 (by decide) c115811 (by decide +kernel) (by decide)
  have c116835 := chain 116323 116835 512 218077 77991 (by decide) c116323 (by decide +kernel) (by decide)
  have c117347 := chain 116835 117347 512 77991 72747 (by decide) c116835 (by decide +kernel) (by decide)
  have c117859 := chain 117347 117859 512 72747 68177 (by decide) c117347 (by decide +kernel) (by decide)
  have c118371 := chain 117859 118371 512 68177 443495 (by decide) c117859 (by decide +kernel) (by decide)
  have c118883 := chain 118371 118883 512 443495 330779 (by decide) c118371 (by decide +kernel) (by decide)
  have c119395 := chain 118883 119395 512 330779 173645 (by decide) c118883 (by decide +kernel) (by decide)
  have c119907 := chain 119395 119907 512 173645 391829 (by decide) c119395 (by decide +kernel) (by decide)
  have c120419 := chain 119907 120419 512 391829 348075 (by decide) c119907 (by decide +kernel) (by decide)
  have c120931 := chain 120419 120931 512 348075 157779 (by decide) c120419 (by decide +kernel) (by decide)
  have c121443 := chain 120931 121443 512 157779 425517 (by decide) c120931 (by decide +kernel) (by decide)
  have c121955 := chain 121443 121955 512 425517 368035 (by decide) c121443 (by decide +kernel) (by decide)
  have c122467 := chain 121955 122467 512 368035 79283 (by decide) c121955 (by decide +kernel) (by decide)
  have c122979 := chain 122467 122979 512 79283 457123 (by decide) c122467 (by decide +kernel) (by decide)
  have c123491 := chain 122979 123491 512 457123 308215 (by decide) c122979 (by decide +kernel) (by decide)
  have c124003 := chain 123491 124003 512 308215 358939 (by decide) c123491 (by decide +kernel) (by decide)
  have c124515 := chain 124003 124515 512 358939 476905 (by decide) c124003 (by decide +kernel) (by decide)
  exact chain 124515 125027 512 476905 408795 (by decide) c124515 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c141411 : a (2 * 141411 + 1) = 531591 := by
  have c125539 := chain 125027 125539 512 408795 366119 (by decide) c125027 (by decide +kernel) (by decide)
  have c126051 := chain 125539 126051 512 366119 413263 (by decide) c125539 (by decide +kernel) (by decide)
  have c126563 := chain 126051 126563 512 413263 493959 (by decide) c126051 (by decide +kernel) (by decide)
  have c127075 := chain 126563 127075 512 493959 2559 (by decide) c126563 (by decide +kernel) (by decide)
  have c127587 := chain 127075 127587 512 2559 4995 (by decide) c127075 (by decide +kernel) (by decide)
  have c128099 := chain 127587 128099 512 4995 70087 (by decide) c127587 (by decide +kernel) (by decide)
  have c128611 := chain 128099 128611 512 70087 397869 (by decide) c128099 (by decide +kernel) (by decide)
  have c129123 := chain 128611 129123 512 397869 183643 (by decide) c128611 (by decide +kernel) (by decide)
  have c129635 := chain 129123 129635 512 183643 136125 (by decide) c129123 (by decide +kernel) (by decide)
  have c130147 := chain 129635 130147 512 136125 199709 (by decide) c129635 (by decide +kernel) (by decide)
  have c130659 := chain 130147 130659 512 199709 422143 (by decide) c130147 (by decide +kernel) (by decide)
  have c131171 := chain 130659 131171 512 422143 334809 (by decide) c130659 (by decide +kernel) (by decide)
  have c131683 := chain 131171 131683 512 334809 358415 (by decide) c131171 (by decide +kernel) (by decide)
  have c132195 := chain 131683 132195 512 358415 82537 (by decide) c131683 (by decide +kernel) (by decide)
  have c132707 := chain 132195 132707 512 82537 123363 (by decide) c132195 (by decide +kernel) (by decide)
  have c133219 := chain 132707 133219 512 123363 507105 (by decide) c132707 (by decide +kernel) (by decide)
  have c133731 := chain 133219 133731 512 507105 436329 (by decide) c133219 (by decide +kernel) (by decide)
  have c134243 := chain 133731 134243 512 436329 450809 (by decide) c133731 (by decide +kernel) (by decide)
  have c134755 := chain 134243 134755 512 450809 516807 (by decide) c134243 (by decide +kernel) (by decide)
  have c135267 := chain 134755 135267 512 516807 355553 (by decide) c134755 (by decide +kernel) (by decide)
  have c135779 := chain 135267 135779 512 355553 336699 (by decide) c135267 (by decide +kernel) (by decide)
  have c136291 := chain 135779 136291 512 336699 351545 (by decide) c135779 (by decide +kernel) (by decide)
  have c136803 := chain 136291 136803 512 351545 214553 (by decide) c136291 (by decide +kernel) (by decide)
  have c137315 := chain 136803 137315 512 214553 88715 (by decide) c136803 (by decide +kernel) (by decide)
  have c137827 := chain 137315 137827 512 88715 350761 (by decide) c137315 (by decide +kernel) (by decide)
  have c138339 := chain 137827 138339 512 350761 126219 (by decide) c137827 (by decide +kernel) (by decide)
  have c138851 := chain 138339 138851 512 126219 55477 (by decide) c138339 (by decide +kernel) (by decide)
  have c139363 := chain 138851 139363 512 55477 290907 (by decide) c138851 (by decide +kernel) (by decide)
  have c139875 := chain 139363 139875 512 290907 519605 (by decide) c139363 (by decide +kernel) (by decide)
  have c140387 := chain 139875 140387 512 519605 527525 (by decide) c139875 (by decide +kernel) (by decide)
  have c140899 := chain 140387 140899 512 527525 145093 (by decide) c140387 (by decide +kernel) (by decide)
  exact chain 140899 141411 512 145093 531591 (by decide) c140899 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c157795 : a (2 * 157795 + 1) = 385037 := by
  have c141923 := chain 141411 141923 512 531591 326505 (by decide) c141411 (by decide +kernel) (by decide)
  have c142435 := chain 141923 142435 512 326505 43455 (by decide) c141923 (by decide +kernel) (by decide)
  have c142947 := chain 142435 142947 512 43455 61193 (by decide) c142435 (by decide +kernel) (by decide)
  have c143459 := chain 142947 143459 512 61193 21935 (by decide) c142947 (by decide +kernel) (by decide)
  have c143971 := chain 143459 143971 512 21935 162263 (by decide) c143459 (by decide +kernel) (by decide)
  have c144483 := chain 143971 144483 512 162263 363127 (by decide) c143971 (by decide +kernel) (by decide)
  have c144995 := chain 144483 144995 512 363127 237627 (by decide) c144483 (by decide +kernel) (by decide)
  have c145507 := chain 144995 145507 512 237627 365991 (by decide) c144995 (by decide +kernel) (by decide)
  have c146019 := chain 145507 146019 512 365991 323247 (by decide) c145507 (by decide +kernel) (by decide)
  have c146531 := chain 146019 146531 512 323247 192189 (by decide) c146019 (by decide +kernel) (by decide)
  have c147043 := chain 146531 147043 512 192189 522141 (by decide) c146531 (by decide +kernel) (by decide)
  have c147555 := chain 147043 147555 512 522141 571685 (by decide) c147043 (by decide +kernel) (by decide)
  have c148067 := chain 147555 148067 512 571685 31201 (by decide) c147555 (by decide +kernel) (by decide)
  have c148579 := chain 148067 148579 512 31201 426629 (by decide) c148067 (by decide +kernel) (by decide)
  have c149091 := chain 148579 149091 512 426629 564407 (by decide) c148579 (by decide +kernel) (by decide)
  have c149603 := chain 149091 149603 512 564407 212959 (by decide) c149091 (by decide +kernel) (by decide)
  have c150115 := chain 149603 150115 512 212959 279833 (by decide) c149603 (by decide +kernel) (by decide)
  have c150627 := chain 150115 150627 512 279833 259541 (by decide) c150115 (by decide +kernel) (by decide)
  have c151139 := chain 150627 151139 512 259541 560615 (by decide) c150627 (by decide +kernel) (by decide)
  have c151651 := chain 151139 151651 512 560615 208447 (by decide) c151139 (by decide +kernel) (by decide)
  have c152163 := chain 151651 152163 512 208447 288393 (by decide) c151651 (by decide +kernel) (by decide)
  have c152675 := chain 152163 152675 512 288393 418717 (by decide) c152163 (by decide +kernel) (by decide)
  have c153187 := chain 152675 153187 512 418717 288723 (by decide) c152675 (by decide +kernel) (by decide)
  have c153699 := chain 153187 153699 512 288723 172199 (by decide) c153187 (by decide +kernel) (by decide)
  have c154211 := chain 153699 154211 512 172199 117933 (by decide) c153699 (by decide +kernel) (by decide)
  have c154723 := chain 154211 154723 512 117933 158763 (by decide) c154211 (by decide +kernel) (by decide)
  have c155235 := chain 154723 155235 512 158763 312055 (by decide) c154723 (by decide +kernel) (by decide)
  have c155747 := chain 155235 155747 512 312055 4027 (by decide) c155235 (by decide +kernel) (by decide)
  have c156259 := chain 155747 156259 512 4027 204307 (by decide) c155747 (by decide +kernel) (by decide)
  have c156771 := chain 156259 156771 512 204307 331353 (by decide) c156259 (by decide +kernel) (by decide)
  have c157283 := chain 156771 157283 512 331353 335309 (by decide) c156771 (by decide +kernel) (by decide)
  exact chain 157283 157795 512 335309 385037 (by decide) c157283 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c174179 : a (2 * 174179 + 1) = 220295 := by
  have c158307 := chain 157795 158307 512 385037 611805 (by decide) c157795 (by decide +kernel) (by decide)
  have c158819 := chain 158307 158819 512 611805 140397 (by decide) c158307 (by decide +kernel) (by decide)
  have c159331 := chain 158819 159331 512 140397 363697 (by decide) c158819 (by decide +kernel) (by decide)
  have c159843 := chain 159331 159843 512 363697 31509 (by decide) c159331 (by decide +kernel) (by decide)
  have c160355 := chain 159843 160355 512 31509 255487 (by decide) c159843 (by decide +kernel) (by decide)
  have c160867 := chain 160355 160867 512 255487 388387 (by decide) c160355 (by decide +kernel) (by decide)
  have c161379 := chain 160867 161379 512 388387 627243 (by decide) c160867 (by decide +kernel) (by decide)
  have c161891 := chain 161379 161891 512 627243 606001 (by decide) c161379 (by decide +kernel) (by decide)
  have c162403 := chain 161891 162403 512 606001 96149 (by decide) c161891 (by decide +kernel) (by decide)
  have c162915 := chain 162403 162915 512 96149 232365 (by decide) c162403 (by decide +kernel) (by decide)
  have c163427 := chain 162915 163427 512 232365 323717 (by decide) c162915 (by decide +kernel) (by decide)
  have c163939 := chain 163427 163939 512 323717 116249 (by decide) c163427 (by decide +kernel) (by decide)
  have c164451 := chain 163939 164451 512 116249 549103 (by decide) c163939 (by decide +kernel) (by decide)
  have c164963 := chain 164451 164963 512 549103 646865 (by decide) c164451 (by decide +kernel) (by decide)
  have c165475 := chain 164963 165475 512 646865 153437 (by decide) c164963 (by decide +kernel) (by decide)
  have c165987 := chain 165475 165987 512 153437 120315 (by decide) c165475 (by decide +kernel) (by decide)
  have c166499 := chain 165987 166499 512 120315 163747 (by decide) c165987 (by decide +kernel) (by decide)
  have c167011 := chain 166499 167011 512 163747 585401 (by decide) c166499 (by decide +kernel) (by decide)
  have c167523 := chain 167011 167523 512 585401 474403 (by decide) c167011 (by decide +kernel) (by decide)
  have c168035 := chain 167523 168035 512 474403 336477 (by decide) c167523 (by decide +kernel) (by decide)
  have c168547 := chain 168035 168547 512 336477 570023 (by decide) c168035 (by decide +kernel) (by decide)
  have c169059 := chain 168547 169059 512 570023 165245 (by decide) c168547 (by decide +kernel) (by decide)
  have c169571 := chain 169059 169571 512 165245 128743 (by decide) c169059 (by decide +kernel) (by decide)
  have c170083 := chain 169571 170083 512 128743 628563 (by decide) c169571 (by decide +kernel) (by decide)
  have c170595 := chain 170083 170595 512 628563 202743 (by decide) c170083 (by decide +kernel) (by decide)
  have c171107 := chain 170595 171107 512 202743 591443 (by decide) c170595 (by decide +kernel) (by decide)
  have c171619 := chain 171107 171619 512 591443 572857 (by decide) c171107 (by decide +kernel) (by decide)
  have c172131 := chain 171619 172131 512 572857 540561 (by decide) c171619 (by decide +kernel) (by decide)
  have c172643 := chain 172131 172643 512 540561 628389 (by decide) c172131 (by decide +kernel) (by decide)
  have c173155 := chain 172643 173155 512 628389 607743 (by decide) c172643 (by decide +kernel) (by decide)
  have c173667 := chain 173155 173667 512 607743 360433 (by decide) c173155 (by decide +kernel) (by decide)
  exact chain 173667 174179 512 360433 220295 (by decide) c173667 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c190563 : a (2 * 190563 + 1) = 728591 := by
  have c174691 := chain 174179 174691 512 220295 645523 (by decide) c174179 (by decide +kernel) (by decide)
  have c175203 := chain 174691 175203 512 645523 356507 (by decide) c174691 (by decide +kernel) (by decide)
  have c175715 := chain 175203 175715 512 356507 281557 (by decide) c175203 (by decide +kernel) (by decide)
  have c176227 := chain 175715 176227 512 281557 37629 (by decide) c175715 (by decide +kernel) (by decide)
  have c176739 := chain 176227 176739 512 37629 240245 (by decide) c176227 (by decide +kernel) (by decide)
  have c177251 := chain 176739 177251 512 240245 181675 (by decide) c176739 (by decide +kernel) (by decide)
  have c177763 := chain 177251 177763 512 181675 224249 (by decide) c177251 (by decide +kernel) (by decide)
  have c178275 := chain 177763 178275 512 224249 525033 (by decide) c177763 (by decide +kernel) (by decide)
  have c178787 := chain 178275 178787 512 525033 672275 (by decide) c178275 (by decide +kernel) (by decide)
  have c179299 := chain 178787 179299 512 672275 141323 (by decide) c178787 (by decide +kernel) (by decide)
  have c179811 := chain 179299 179811 512 141323 545003 (by decide) c179299 (by decide +kernel) (by decide)
  have c180323 := chain 179811 180323 512 545003 542059 (by decide) c179811 (by decide +kernel) (by decide)
  have c180835 := chain 180323 180835 512 542059 301083 (by decide) c180323 (by decide +kernel) (by decide)
  have c181347 := chain 180835 181347 512 301083 174117 (by decide) c180835 (by decide +kernel) (by decide)
  have c181859 := chain 181347 181859 512 174117 53475 (by decide) c181347 (by decide +kernel) (by decide)
  have c182371 := chain 181859 182371 512 53475 71293 (by decide) c181859 (by decide +kernel) (by decide)
  have c182883 := chain 182371 182883 512 71293 590749 (by decide) c182371 (by decide +kernel) (by decide)
  have c183395 := chain 182883 183395 512 590749 619495 (by decide) c182883 (by decide +kernel) (by decide)
  have c183907 := chain 183395 183907 512 619495 496135 (by decide) c183395 (by decide +kernel) (by decide)
  have c184419 := chain 183907 184419 512 496135 573115 (by decide) c183907 (by decide +kernel) (by decide)
  have c184931 := chain 184419 184931 512 573115 361481 (by decide) c184419 (by decide +kernel) (by decide)
  have c185443 := chain 184931 185443 512 361481 188379 (by decide) c184931 (by decide +kernel) (by decide)
  have c185955 := chain 185443 185955 512 188379 183269 (by decide) c185443 (by decide +kernel) (by decide)
  have c186467 := chain 185955 186467 512 183269 536953 (by decide) c185955 (by decide +kernel) (by decide)
  have c186979 := chain 186467 186979 512 536953 34199 (by decide) c186467 (by decide +kernel) (by decide)
  have c187491 := chain 186979 187491 512 34199 96501 (by decide) c186979 (by decide +kernel) (by decide)
  have c188003 := chain 187491 188003 512 96501 220317 (by decide) c187491 (by decide +kernel) (by decide)
  have c188515 := chain 188003 188515 512 220317 9707 (by decide) c188003 (by decide +kernel) (by decide)
  have c189027 := chain 188515 189027 512 9707 628353 (by decide) c188515 (by decide +kernel) (by decide)
  have c189539 := chain 189027 189539 512 628353 567075 (by decide) c189027 (by decide +kernel) (by decide)
  have c190051 := chain 189539 190051 512 567075 466097 (by decide) c189539 (by decide +kernel) (by decide)
  exact chain 190051 190563 512 466097 728591 (by decide) c190051 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c206947 : a (2 * 206947 + 1) = 389175 := by
  have c191075 := chain 190563 191075 512 728591 46993 (by decide) c190563 (by decide +kernel) (by decide)
  have c191587 := chain 191075 191587 512 46993 12721 (by decide) c191075 (by decide +kernel) (by decide)
  have c192099 := chain 191587 192099 512 12721 602919 (by decide) c191587 (by decide +kernel) (by decide)
  have c192611 := chain 192099 192611 512 602919 414441 (by decide) c192099 (by decide +kernel) (by decide)
  have c193123 := chain 192611 193123 512 414441 667539 (by decide) c192611 (by decide +kernel) (by decide)
  have c193635 := chain 193123 193635 512 667539 703693 (by decide) c193123 (by decide +kernel) (by decide)
  have c194147 := chain 193635 194147 512 703693 720811 (by decide) c193635 (by decide +kernel) (by decide)
  have c194659 := chain 194147 194659 512 720811 562227 (by decide) c194147 (by decide +kernel) (by decide)
  have c195171 := chain 194659 195171 512 562227 190317 (by decide) c194659 (by decide +kernel) (by decide)
  have c195683 := chain 195171 195683 512 190317 409871 (by decide) c195171 (by decide +kernel) (by decide)
  have c196195 := chain 195683 196195 512 409871 72949 (by decide) c195683 (by decide +kernel) (by decide)
  have c196707 := chain 196195 196707 512 72949 192215 (by decide) c196195 (by decide +kernel) (by decide)
  have c197219 := chain 196707 197219 512 192215 396569 (by decide) c196707 (by decide +kernel) (by decide)
  have c197731 := chain 197219 197731 512 396569 697079 (by decide) c197219 (by decide +kernel) (by decide)
  have c198243 := chain 197731 198243 512 697079 134969 (by decide) c197731 (by decide +kernel) (by decide)
  have c198755 := chain 198243 198755 512 134969 555615 (by decide) c198243 (by decide +kernel) (by decide)
  have c199267 := chain 198755 199267 512 555615 394589 (by decide) c198755 (by decide +kernel) (by decide)
  have c199779 := chain 199267 199779 512 394589 524105 (by decide) c199267 (by decide +kernel) (by decide)
  have c200291 := chain 199779 200291 512 524105 125467 (by decide) c199779 (by decide +kernel) (by decide)
  have c200803 := chain 200291 200803 512 125467 648787 (by decide) c200291 (by decide +kernel) (by decide)
  have c201315 := chain 200803 201315 512 648787 326917 (by decide) c200803 (by decide +kernel) (by decide)
  have c201827 := chain 201315 201827 512 326917 690867 (by decide) c201315 (by decide +kernel) (by decide)
  have c202339 := chain 201827 202339 512 690867 524455 (by decide) c201827 (by decide +kernel) (by decide)
  have c202851 := chain 202339 202851 512 524455 390043 (by decide) c202339 (by decide +kernel) (by decide)
  have c203363 := chain 202851 203363 512 390043 655763 (by decide) c202851 (by decide +kernel) (by decide)
  have c203875 := chain 203363 203875 512 655763 38505 (by decide) c203363 (by decide +kernel) (by decide)
  have c204387 := chain 203875 204387 512 38505 47385 (by decide) c203875 (by decide +kernel) (by decide)
  have c204899 := chain 204387 204899 512 47385 651259 (by decide) c204387 (by decide +kernel) (by decide)
  have c205411 := chain 204899 205411 512 651259 280649 (by decide) c204899 (by decide +kernel) (by decide)
  have c205923 := chain 205411 205923 512 280649 564971 (by decide) c205411 (by decide +kernel) (by decide)
  have c206435 := chain 205923 206435 512 564971 665107 (by decide) c205923 (by decide +kernel) (by decide)
  exact chain 206435 206947 512 665107 389175 (by decide) c206435 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c223331 : a (2 * 223331 + 1) = 5989 := by
  have c207459 := chain 206947 207459 512 389175 571847 (by decide) c206947 (by decide +kernel) (by decide)
  have c207971 := chain 207459 207971 512 571847 139913 (by decide) c207459 (by decide +kernel) (by decide)
  have c208483 := chain 207971 208483 512 139913 350959 (by decide) c207971 (by decide +kernel) (by decide)
  have c208995 := chain 208483 208995 512 350959 656439 (by decide) c208483 (by decide +kernel) (by decide)
  have c209507 := chain 208995 209507 512 656439 350655 (by decide) c208995 (by decide +kernel) (by decide)
  have c210019 := chain 209507 210019 512 350655 375297 (by decide) c209507 (by decide +kernel) (by decide)
  have c210531 := chain 210019 210531 512 375297 261427 (by decide) c210019 (by decide +kernel) (by decide)
  have c211043 := chain 210531 211043 512 261427 159371 (by decide) c210531 (by decide +kernel) (by decide)
  have c211555 := chain 211043 211555 512 159371 213065 (by decide) c211043 (by decide +kernel) (by decide)
  have c212067 := chain 211555 212067 512 213065 597157 (by decide) c211555 (by decide +kernel) (by decide)
  have c212579 := chain 212067 212579 512 597157 189715 (by decide) c212067 (by decide +kernel) (by decide)
  have c213091 := chain 212579 213091 512 189715 53587 (by decide) c212579 (by decide +kernel) (by decide)
  have c213603 := chain 213091 213603 512 53587 35989 (by decide) c213091 (by decide +kernel) (by decide)
  have c214115 := chain 213603 214115 512 35989 793361 (by decide) c213603 (by decide +kernel) (by decide)
  have c214627 := chain 214115 214627 512 793361 368329 (by decide) c214115 (by decide +kernel) (by decide)
  have c215139 := chain 214627 215139 512 368329 762373 (by decide) c214627 (by decide +kernel) (by decide)
  have c215651 := chain 215139 215651 512 762373 111447 (by decide) c215139 (by decide +kernel) (by decide)
  have c216163 := chain 215651 216163 512 111447 178875 (by decide) c215651 (by decide +kernel) (by decide)
  have c216675 := chain 216163 216675 512 178875 446903 (by decide) c216163 (by decide +kernel) (by decide)
  have c217187 := chain 216675 217187 512 446903 867813 (by decide) c216675 (by decide +kernel) (by decide)
  have c217699 := chain 217187 217699 512 867813 271009 (by decide) c217187 (by decide +kernel) (by decide)
  have c218211 := chain 217699 218211 512 271009 109081 (by decide) c217699 (by decide +kernel) (by decide)
  have c218723 := chain 218211 218723 512 109081 717073 (by decide) c218211 (by decide +kernel) (by decide)
  have c219235 := chain 218723 219235 512 717073 285397 (by decide) c218723 (by decide +kernel) (by decide)
  have c219747 := chain 219235 219747 512 285397 853671 (by decide) c219235 (by decide +kernel) (by decide)
  have c220259 := chain 219747 220259 512 853671 176275 (by decide) c219747 (by decide +kernel) (by decide)
  have c220771 := chain 220259 220771 512 176275 820743 (by decide) c220259 (by decide +kernel) (by decide)
  have c221283 := chain 220771 221283 512 820743 272919 (by decide) c220771 (by decide +kernel) (by decide)
  have c221795 := chain 221283 221795 512 272919 525609 (by decide) c221283 (by decide +kernel) (by decide)
  have c222307 := chain 221795 222307 512 525609 487627 (by decide) c221795 (by decide +kernel) (by decide)
  have c222819 := chain 222307 222819 512 487627 383217 (by decide) c222307 (by decide +kernel) (by decide)
  exact chain 222819 223331 512 383217 5989 (by decide) c222819 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c239715 : a (2 * 239715 + 1) = 756765 := by
  have c223843 := chain 223331 223843 512 5989 801275 (by decide) c223331 (by decide +kernel) (by decide)
  have c224355 := chain 223843 224355 512 801275 223605 (by decide) c223843 (by decide +kernel) (by decide)
  have c224867 := chain 224355 224867 512 223605 636419 (by decide) c224355 (by decide +kernel) (by decide)
  have c225379 := chain 224867 225379 512 636419 177719 (by decide) c224867 (by decide +kernel) (by decide)
  have c225891 := chain 225379 225891 512 177719 294185 (by decide) c225379 (by decide +kernel) (by decide)
  have c226403 := chain 225891 226403 512 294185 53833 (by decide) c225891 (by decide +kernel) (by decide)
  have c226915 := chain 226403 226915 512 53833 339519 (by decide) c226403 (by decide +kernel) (by decide)
  have c227427 := chain 226915 227427 512 339519 304073 (by decide) c226915 (by decide +kernel) (by decide)
  have c227939 := chain 227427 227939 512 304073 205203 (by decide) c227427 (by decide +kernel) (by decide)
  have c228451 := chain 227939 228451 512 205203 223111 (by decide) c227939 (by decide +kernel) (by decide)
  have c228963 := chain 228451 228963 512 223111 122415 (by decide) c228451 (by decide +kernel) (by decide)
  have c229475 := chain 228963 229475 512 122415 664049 (by decide) c228963 (by decide +kernel) (by decide)
  have c229987 := chain 229475 229987 512 664049 338189 (by decide) c229475 (by decide +kernel) (by decide)
  have c230499 := chain 229987 230499 512 338189 128847 (by decide) c229987 (by decide +kernel) (by decide)
  have c231011 := chain 230499 231011 512 128847 570951 (by decide) c230499 (by decide +kernel) (by decide)
  have c231523 := chain 231011 231523 512 570951 863607 (by decide) c231011 (by decide +kernel) (by decide)
  have c232035 := chain 231523 232035 512 863607 785071 (by decide) c231523 (by decide +kernel) (by decide)
  have c232547 := chain 232035 232547 512 785071 23263 (by decide) c232035 (by decide +kernel) (by decide)
  have c233059 := chain 232547 233059 512 23263 307891 (by decide) c232547 (by decide +kernel) (by decide)
  have c233571 := chain 233059 233571 512 307891 378293 (by decide) c233059 (by decide +kernel) (by decide)
  have c234083 := chain 233571 234083 512 378293 341509 (by decide) c233571 (by decide +kernel) (by decide)
  have c234595 := chain 234083 234595 512 341509 732125 (by decide) c234083 (by decide +kernel) (by decide)
  have c235107 := chain 234595 235107 512 732125 548529 (by decide) c234595 (by decide +kernel) (by decide)
  have c235619 := chain 235107 235619 512 548529 889945 (by decide) c235107 (by decide +kernel) (by decide)
  have c236131 := chain 235619 236131 512 889945 371033 (by decide) c235619 (by decide +kernel) (by decide)
  have c236643 := chain 236131 236643 512 371033 852457 (by decide) c236131 (by decide +kernel) (by decide)
  have c237155 := chain 236643 237155 512 852457 57641 (by decide) c236643 (by decide +kernel) (by decide)
  have c237667 := chain 237155 237667 512 57641 463307 (by decide) c237155 (by decide +kernel) (by decide)
  have c238179 := chain 237667 238179 512 463307 290295 (by decide) c237667 (by decide +kernel) (by decide)
  have c238691 := chain 238179 238691 512 290295 498637 (by decide) c238179 (by decide +kernel) (by decide)
  have c239203 := chain 238691 239203 512 498637 389283 (by decide) c238691 (by decide +kernel) (by decide)
  exact chain 239203 239715 512 389283 756765 (by decide) c239203 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c256099 : a (2 * 256099 + 1) = 376535 := by
  have c240227 := chain 239715 240227 512 756765 659927 (by decide) c239715 (by decide +kernel) (by decide)
  have c240739 := chain 240227 240739 512 659927 534733 (by decide) c240227 (by decide +kernel) (by decide)
  have c241251 := chain 240739 241251 512 534733 124085 (by decide) c240739 (by decide +kernel) (by decide)
  have c241763 := chain 241251 241763 512 124085 787135 (by decide) c241251 (by decide +kernel) (by decide)
  have c242275 := chain 241763 242275 512 787135 395947 (by decide) c241763 (by decide +kernel) (by decide)
  have c242787 := chain 242275 242787 512 395947 301665 (by decide) c242275 (by decide +kernel) (by decide)
  have c243299 := chain 242787 243299 512 301665 681349 (by decide) c242787 (by decide +kernel) (by decide)
  have c243811 := chain 243299 243811 512 681349 833201 (by decide) c243299 (by decide +kernel) (by decide)
  have c244323 := chain 243811 244323 512 833201 492321 (by decide) c243811 (by decide +kernel) (by decide)
  have c244835 := chain 244323 244835 512 492321 670869 (by decide) c244323 (by decide +kernel) (by decide)
  have c245347 := chain 244835 245347 512 670869 159105 (by decide) c244835 (by decide +kernel) (by decide)
  have c245859 := chain 245347 245859 512 159105 197981 (by decide) c245347 (by decide +kernel) (by decide)
  have c246371 := chain 245859 246371 512 197981 4111 (by decide) c245859 (by decide +kernel) (by decide)
  have c246883 := chain 246371 246883 512 4111 153313 (by decide) c246371 (by decide +kernel) (by decide)
  have c247395 := chain 246883 247395 512 153313 152595 (by decide) c246883 (by decide +kernel) (by decide)
  have c247907 := chain 247395 247907 512 152595 632127 (by decide) c247395 (by decide +kernel) (by decide)
  have c248419 := chain 247907 248419 512 632127 197903 (by decide) c247907 (by decide +kernel) (by decide)
  have c248931 := chain 248419 248931 512 197903 459695 (by decide) c248419 (by decide +kernel) (by decide)
  have c249443 := chain 248931 249443 512 459695 222309 (by decide) c248931 (by decide +kernel) (by decide)
  have c249955 := chain 249443 249955 512 222309 837037 (by decide) c249443 (by decide +kernel) (by decide)
  have c250467 := chain 249955 250467 512 837037 627487 (by decide) c249955 (by decide +kernel) (by decide)
  have c250979 := chain 250467 250979 512 627487 935179 (by decide) c250467 (by decide +kernel) (by decide)
  have c251491 := chain 250979 251491 512 935179 564041 (by decide) c250979 (by decide +kernel) (by decide)
  have c252003 := chain 251491 252003 512 564041 453759 (by decide) c251491 (by decide +kernel) (by decide)
  have c252515 := chain 252003 252515 512 453759 413669 (by decide) c252003 (by decide +kernel) (by decide)
  have c253027 := chain 252515 253027 512 413669 427755 (by decide) c252515 (by decide +kernel) (by decide)
  have c253539 := chain 253027 253539 512 427755 472821 (by decide) c253027 (by decide +kernel) (by decide)
  have c254051 := chain 253539 254051 512 472821 241601 (by decide) c253539 (by decide +kernel) (by decide)
  have c254563 := chain 254051 254563 512 241601 554827 (by decide) c254051 (by decide +kernel) (by decide)
  have c255075 := chain 254563 255075 512 554827 121099 (by decide) c254563 (by decide +kernel) (by decide)
  have c255587 := chain 255075 255587 512 121099 107343 (by decide) c255075 (by decide +kernel) (by decide)
  exact chain 255587 256099 512 107343 376535 (by decide) c255587 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c272483 : a (2 * 272483 + 1) = 947301 := by
  have c256611 := chain 256099 256611 512 376535 256545 (by decide) c256099 (by decide +kernel) (by decide)
  have c257123 := chain 256611 257123 512 256545 99479 (by decide) c256611 (by decide +kernel) (by decide)
  have c257635 := chain 257123 257635 512 99479 251083 (by decide) c257123 (by decide +kernel) (by decide)
  have c258147 := chain 257635 258147 512 251083 75639 (by decide) c257635 (by decide +kernel) (by decide)
  have c258659 := chain 258147 258659 512 75639 163707 (by decide) c258147 (by decide +kernel) (by decide)
  have c259171 := chain 258659 259171 512 163707 464913 (by decide) c258659 (by decide +kernel) (by decide)
  have c259683 := chain 259171 259683 512 464913 840495 (by decide) c259171 (by decide +kernel) (by decide)
  have c260195 := chain 259683 260195 512 840495 248989 (by decide) c259683 (by decide +kernel) (by decide)
  have c260707 := chain 260195 260707 512 248989 247991 (by decide) c260195 (by decide +kernel) (by decide)
  have c261219 := chain 260707 261219 512 247991 670791 (by decide) c260707 (by decide +kernel) (by decide)
  have c261731 := chain 261219 261731 512 670791 493873 (by decide) c261219 (by decide +kernel) (by decide)
  have c262243 := chain 261731 262243 512 493873 420611 (by decide) c261731 (by decide +kernel) (by decide)
  have c262755 := chain 262243 262755 512 420611 287525 (by decide) c262243 (by decide +kernel) (by decide)
  have c263267 := chain 262755 263267 512 287525 733799 (by decide) c262755 (by decide +kernel) (by decide)
  have c263779 := chain 263267 263779 512 733799 1009035 (by decide) c263267 (by decide +kernel) (by decide)
  have c264291 := chain 263779 264291 512 1009035 868185 (by decide) c263779 (by decide +kernel) (by decide)
  have c264803 := chain 264291 264803 512 868185 939403 (by decide) c264291 (by decide +kernel) (by decide)
  have c265315 := chain 264803 265315 512 939403 77775 (by decide) c264803 (by decide +kernel) (by decide)
  have c265827 := chain 265315 265827 512 77775 32881 (by decide) c265315 (by decide +kernel) (by decide)
  have c266339 := chain 265827 266339 512 32881 983373 (by decide) c265827 (by decide +kernel) (by decide)
  have c266851 := chain 266339 266851 512 983373 925311 (by decide) c266339 (by decide +kernel) (by decide)
  have c267363 := chain 266851 267363 512 925311 481321 (by decide) c266851 (by decide +kernel) (by decide)
  have c267875 := chain 267363 267875 512 481321 554559 (by decide) c267363 (by decide +kernel) (by decide)
  have c268387 := chain 267875 268387 512 554559 611969 (by decide) c267875 (by decide +kernel) (by decide)
  have c268899 := chain 268387 268899 512 611969 527661 (by decide) c268387 (by decide +kernel) (by decide)
  have c269411 := chain 268899 269411 512 527661 359655 (by decide) c268899 (by decide +kernel) (by decide)
  have c269923 := chain 269411 269923 512 359655 488001 (by decide) c269411 (by decide +kernel) (by decide)
  have c270435 := chain 269923 270435 512 488001 729475 (by decide) c269923 (by decide +kernel) (by decide)
  have c270947 := chain 270435 270947 512 729475 571723 (by decide) c270435 (by decide +kernel) (by decide)
  have c271459 := chain 270947 271459 512 571723 863681 (by decide) c270947 (by decide +kernel) (by decide)
  have c271971 := chain 271459 271971 512 863681 845355 (by decide) c271459 (by decide +kernel) (by decide)
  exact chain 271971 272483 512 845355 947301 (by decide) c271971 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c288867 : a (2 * 288867 + 1) = 873457 := by
  have c272995 := chain 272483 272995 512 947301 999865 (by decide) c272483 (by decide +kernel) (by decide)
  have c273507 := chain 272995 273507 512 999865 414363 (by decide) c272995 (by decide +kernel) (by decide)
  have c274019 := chain 273507 274019 512 414363 470917 (by decide) c273507 (by decide +kernel) (by decide)
  have c274531 := chain 274019 274531 512 470917 207731 (by decide) c274019 (by decide +kernel) (by decide)
  have c275043 := chain 274531 275043 512 207731 578055 (by decide) c274531 (by decide +kernel) (by decide)
  have c275555 := chain 275043 275555 512 578055 76053 (by decide) c275043 (by decide +kernel) (by decide)
  have c276067 := chain 275555 276067 512 76053 711085 (by decide) c275555 (by decide +kernel) (by decide)
  have c276579 := chain 276067 276579 512 711085 994807 (by decide) c276067 (by decide +kernel) (by decide)
  have c277091 := chain 276579 277091 512 994807 1051539 (by decide) c276579 (by decide +kernel) (by decide)
  have c277603 := chain 277091 277603 512 1051539 852423 (by decide) c277091 (by decide +kernel) (by decide)
  have c278115 := chain 277603 278115 512 852423 349323 (by decide) c277603 (by decide +kernel) (by decide)
  have c278627 := chain 278115 278627 512 349323 352773 (by decide) c278115 (by decide +kernel) (by decide)
  have c279139 := chain 278627 279139 512 352773 655545 (by decide) c278627 (by decide +kernel) (by decide)
  have c279651 := chain 279139 279651 512 655545 164161 (by decide) c279139 (by decide +kernel) (by decide)
  have c280163 := chain 279651 280163 512 164161 554025 (by decide) c279651 (by decide +kernel) (by decide)
  have c280675 := chain 280163 280675 512 554025 972833 (by decide) c280163 (by decide +kernel) (by decide)
  have c281187 := chain 280675 281187 512 972833 472135 (by decide) c280675 (by decide +kernel) (by decide)
  have c281699 := chain 281187 281699 512 472135 255367 (by decide) c281187 (by decide +kernel) (by decide)
  have c282211 := chain 281699 282211 512 255367 533475 (by decide) c281699 (by decide +kernel) (by decide)
  have c282723 := chain 282211 282723 512 533475 1126613 (by decide) c282211 (by decide +kernel) (by decide)
  have c283235 := chain 282723 283235 512 1126613 359559 (by decide) c282723 (by decide +kernel) (by decide)
  have c283747 := chain 283235 283747 512 359559 113367 (by decide) c283235 (by decide +kernel) (by decide)
  have c284259 := chain 283747 284259 512 113367 867399 (by decide) c283747 (by decide +kernel) (by decide)
  have c284771 := chain 284259 284771 512 867399 933551 (by decide) c284259 (by decide +kernel) (by decide)
  have c285283 := chain 284771 285283 512 933551 5693 (by decide) c284771 (by decide +kernel) (by decide)
  have c285795 := chain 285283 285795 512 5693 217453 (by decide) c285283 (by decide +kernel) (by decide)
  have c286307 := chain 285795 286307 512 217453 748727 (by decide) c285795 (by decide +kernel) (by decide)
  have c286819 := chain 286307 286819 512 748727 782527 (by decide) c286307 (by decide +kernel) (by decide)
  have c287331 := chain 286819 287331 512 782527 240923 (by decide) c286819 (by decide +kernel) (by decide)
  have c287843 := chain 287331 287843 512 240923 549877 (by decide) c287331 (by decide +kernel) (by decide)
  have c288355 := chain 287843 288355 512 549877 992111 (by decide) c287843 (by decide +kernel) (by decide)
  exact chain 288355 288867 512 992111 873457 (by decide) c288355 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c305251 : a (2 * 305251 + 1) = 890577 := by
  have c289379 := chain 288867 289379 512 873457 800875 (by decide) c288867 (by decide +kernel) (by decide)
  have c289891 := chain 289379 289891 512 800875 403007 (by decide) c289379 (by decide +kernel) (by decide)
  have c290403 := chain 289891 290403 512 403007 116557 (by decide) c289891 (by decide +kernel) (by decide)
  have c290915 := chain 290403 290915 512 116557 930007 (by decide) c290403 (by decide +kernel) (by decide)
  have c291427 := chain 290915 291427 512 930007 154461 (by decide) c290915 (by decide +kernel) (by decide)
  have c291939 := chain 291427 291939 512 154461 625303 (by decide) c291427 (by decide +kernel) (by decide)
  have c292451 := chain 291939 292451 512 625303 951463 (by decide) c291939 (by decide +kernel) (by decide)
  have c292963 := chain 292451 292963 512 951463 312125 (by decide) c292451 (by decide +kernel) (by decide)
  have c293475 := chain 292963 293475 512 312125 986565 (by decide) c292963 (by decide +kernel) (by decide)
  have c293987 := chain 293475 293987 512 986565 14715 (by decide) c293475 (by decide +kernel) (by decide)
  have c294499 := chain 293987 294499 512 14715 912171 (by decide) c293987 (by decide +kernel) (by decide)
  have c295011 := chain 294499 295011 512 912171 556549 (by decide) c294499 (by decide +kernel) (by decide)
  have c295523 := chain 295011 295523 512 556549 543467 (by decide) c295011 (by decide +kernel) (by decide)
  have c296035 := chain 295523 296035 512 543467 583537 (by decide) c295523 (by decide +kernel) (by decide)
  have c296547 := chain 296035 296547 512 583537 411243 (by decide) c296035 (by decide +kernel) (by decide)
  have c297059 := chain 296547 297059 512 411243 751881 (by decide) c296547 (by decide +kernel) (by decide)
  have c297571 := chain 297059 297571 512 751881 241559 (by decide) c297059 (by decide +kernel) (by decide)
  have c298083 := chain 297571 298083 512 241559 44173 (by decide) c297571 (by decide +kernel) (by decide)
  have c298595 := chain 298083 298595 512 44173 597649 (by decide) c298083 (by decide +kernel) (by decide)
  have c299107 := chain 298595 299107 512 597649 235865 (by decide) c298595 (by decide +kernel) (by decide)
  have c299619 := chain 299107 299619 512 235865 887709 (by decide) c299107 (by decide +kernel) (by decide)
  have c300131 := chain 299619 300131 512 887709 1158461 (by decide) c299619 (by decide +kernel) (by decide)
  have c300643 := chain 300131 300643 512 1158461 1114095 (by decide) c300131 (by decide +kernel) (by decide)
  have c301155 := chain 300643 301155 512 1114095 657015 (by decide) c300643 (by decide +kernel) (by decide)
  have c301667 := chain 301155 301667 512 657015 457779 (by decide) c301155 (by decide +kernel) (by decide)
  have c302179 := chain 301667 302179 512 457779 961353 (by decide) c301667 (by decide +kernel) (by decide)
  have c302691 := chain 302179 302691 512 961353 683683 (by decide) c302179 (by decide +kernel) (by decide)
  have c303203 := chain 302691 303203 512 683683 1131525 (by decide) c302691 (by decide +kernel) (by decide)
  have c303715 := chain 303203 303715 512 1131525 1144945 (by decide) c303203 (by decide +kernel) (by decide)
  have c304227 := chain 303715 304227 512 1144945 87133 (by decide) c303715 (by decide +kernel) (by decide)
  have c304739 := chain 304227 304739 512 87133 1100499 (by decide) c304227 (by decide +kernel) (by decide)
  exact chain 304739 305251 512 1100499 890577 (by decide) c304739 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c321635 : a (2 * 321635 + 1) = 1122893 := by
  have c305763 := chain 305251 305763 512 890577 790039 (by decide) c305251 (by decide +kernel) (by decide)
  have c306275 := chain 305763 306275 512 790039 741837 (by decide) c305763 (by decide +kernel) (by decide)
  have c306787 := chain 306275 306787 512 741837 827835 (by decide) c306275 (by decide +kernel) (by decide)
  have c307299 := chain 306787 307299 512 827835 82497 (by decide) c306787 (by decide +kernel) (by decide)
  have c307811 := chain 307299 307811 512 82497 1124775 (by decide) c307299 (by decide +kernel) (by decide)
  have c308323 := chain 307811 308323 512 1124775 781117 (by decide) c307811 (by decide +kernel) (by decide)
  have c308835 := chain 308323 308835 512 781117 1013407 (by decide) c308323 (by decide +kernel) (by decide)
  have c309347 := chain 308835 309347 512 1013407 753619 (by decide) c308835 (by decide +kernel) (by decide)
  have c309859 := chain 309347 309859 512 753619 270993 (by decide) c309347 (by decide +kernel) (by decide)
  have c310371 := chain 309859 310371 512 270993 677027 (by decide) c309859 (by decide +kernel) (by decide)
  have c310883 := chain 310371 310883 512 677027 405847 (by decide) c310371 (by decide +kernel) (by decide)
  have c311395 := chain 310883 311395 512 405847 487693 (by decide) c310883 (by decide +kernel) (by decide)
  have c311907 := chain 311395 311907 512 487693 202043 (by decide) c311395 (by decide +kernel) (by decide)
  have c312419 := chain 311907 312419 512 202043 285843 (by decide) c311907 (by decide +kernel) (by decide)
  have c312931 := chain 312419 312931 512 285843 248981 (by decide) c312419 (by decide +kernel) (by decide)
  have c313443 := chain 312931 313443 512 248981 905519 (by decide) c312931 (by decide +kernel) (by decide)
  have c313955 := chain 313443 313955 512 905519 1084583 (by decide) c313443 (by decide +kernel) (by decide)
  have c314467 := chain 313955 314467 512 1084583 577761 (by decide) c313955 (by decide +kernel) (by decide)
  have c314979 := chain 314467 314979 512 577761 121637 (by decide) c314467 (by decide +kernel) (by decide)
  have c315491 := chain 314979 315491 512 121637 797851 (by decide) c314979 (by decide +kernel) (by decide)
  have c316003 := chain 315491 316003 512 797851 239873 (by decide) c315491 (by decide +kernel) (by decide)
  have c316515 := chain 316003 316515 512 239873 164927 (by decide) c316003 (by decide +kernel) (by decide)
  have c317027 := chain 316515 317027 512 164927 730207 (by decide) c316515 (by decide +kernel) (by decide)
  have c317539 := chain 317027 317539 512 730207 595315 (by decide) c317027 (by decide +kernel) (by decide)
  have c318051 := chain 317539 318051 512 595315 1232593 (by decide) c317539 (by decide +kernel) (by decide)
  have c318563 := chain 318051 318563 512 1232593 1008691 (by decide) c318051 (by decide +kernel) (by decide)
  have c319075 := chain 318563 319075 512 1008691 980263 (by decide) c318563 (by decide +kernel) (by decide)
  have c319587 := chain 319075 319587 512 980263 244587 (by decide) c319075 (by decide +kernel) (by decide)
  have c320099 := chain 319587 320099 512 244587 1104615 (by decide) c319587 (by decide +kernel) (by decide)
  have c320611 := chain 320099 320611 512 1104615 322405 (by decide) c320099 (by decide +kernel) (by decide)
  have c321123 := chain 320611 321123 512 322405 778677 (by decide) c320611 (by decide +kernel) (by decide)
  exact chain 321123 321635 512 778677 1122893 (by decide) c321123 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c338019 : a (2 * 338019 + 1) = 406929 := by
  have c322147 := chain 321635 322147 512 1122893 8343 (by decide) c321635 (by decide +kernel) (by decide)
  have c322659 := chain 322147 322659 512 8343 1049339 (by decide) c322147 (by decide +kernel) (by decide)
  have c323171 := chain 322659 323171 512 1049339 574003 (by decide) c322659 (by decide +kernel) (by decide)
  have c323683 := chain 323171 323683 512 574003 817503 (by decide) c323171 (by decide +kernel) (by decide)
  have c324195 := chain 323683 324195 512 817503 1259397 (by decide) c323683 (by decide +kernel) (by decide)
  have c324707 := chain 324195 324707 512 1259397 569747 (by decide) c324195 (by decide +kernel) (by decide)
  have c325219 := chain 324707 325219 512 569747 10801 (by decide) c324707 (by decide +kernel) (by decide)
  have c325731 := chain 325219 325731 512 10801 462579 (by decide) c325219 (by decide +kernel) (by decide)
  have c326243 := chain 325731 326243 512 462579 67965 (by decide) c325731 (by decide +kernel) (by decide)
  have c326755 := chain 326243 326755 512 67965 629559 (by decide) c326243 (by decide +kernel) (by decide)
  have c327267 := chain 326755 327267 512 629559 236819 (by decide) c326755 (by decide +kernel) (by decide)
  have c327779 := chain 327267 327779 512 236819 436957 (by decide) c327267 (by decide +kernel) (by decide)
  have c328291 := chain 327779 328291 512 436957 473061 (by decide) c327779 (by decide +kernel) (by decide)
  have c328803 := chain 328291 328803 512 473061 719703 (by decide) c328291 (by decide +kernel) (by decide)
  have c329315 := chain 328803 329315 512 719703 747705 (by decide) c328803 (by decide +kernel) (by decide)
  have c329827 := chain 329315 329827 512 747705 1230307 (by decide) c329315 (by decide +kernel) (by decide)
  have c330339 := chain 329827 330339 512 1230307 922323 (by decide) c329827 (by decide +kernel) (by decide)
  have c330851 := chain 330339 330851 512 922323 418345 (by decide) c330339 (by decide +kernel) (by decide)
  have c331363 := chain 330851 331363 512 418345 1123313 (by decide) c330851 (by decide +kernel) (by decide)
  have c331875 := chain 331363 331875 512 1123313 1002611 (by decide) c331363 (by decide +kernel) (by decide)
  have c332387 := chain 331875 332387 512 1002611 179983 (by decide) c331875 (by decide +kernel) (by decide)
  have c332899 := chain 332387 332899 512 179983 1116385 (by decide) c332387 (by decide +kernel) (by decide)
  have c333411 := chain 332899 333411 512 1116385 436845 (by decide) c332899 (by decide +kernel) (by decide)
  have c333923 := chain 333411 333923 512 436845 908363 (by decide) c333411 (by decide +kernel) (by decide)
  have c334435 := chain 333923 334435 512 908363 862243 (by decide) c333923 (by decide +kernel) (by decide)
  have c334947 := chain 334435 334947 512 862243 724163 (by decide) c334435 (by decide +kernel) (by decide)
  have c335459 := chain 334947 335459 512 724163 323321 (by decide) c334947 (by decide +kernel) (by decide)
  have c335971 := chain 335459 335971 512 323321 953417 (by decide) c335459 (by decide +kernel) (by decide)
  have c336483 := chain 335971 336483 512 953417 172947 (by decide) c335971 (by decide +kernel) (by decide)
  have c336995 := chain 336483 336995 512 172947 883591 (by decide) c336483 (by decide +kernel) (by decide)
  have c337507 := chain 336995 337507 512 883591 97737 (by decide) c336995 (by decide +kernel) (by decide)
  exact chain 337507 338019 512 97737 406929 (by decide) c337507 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c354403 : a (2 * 354403 + 1) = 1386921 := by
  have c338531 := chain 338019 338531 512 406929 1144153 (by decide) c338019 (by decide +kernel) (by decide)
  have c339043 := chain 338531 339043 512 1144153 1163309 (by decide) c338531 (by decide +kernel) (by decide)
  have c339555 := chain 339043 339555 512 1163309 1076093 (by decide) c339043 (by decide +kernel) (by decide)
  have c340067 := chain 339555 340067 512 1076093 795149 (by decide) c339555 (by decide +kernel) (by decide)
  have c340579 := chain 340067 340579 512 795149 988415 (by decide) c340067 (by decide +kernel) (by decide)
  have c341091 := chain 340579 341091 512 988415 1031907 (by decide) c340579 (by decide +kernel) (by decide)
  have c341603 := chain 341091 341603 512 1031907 1212181 (by decide) c341091 (by decide +kernel) (by decide)
  have c342115 := chain 341603 342115 512 1212181 172893 (by decide) c341603 (by decide +kernel) (by decide)
  have c342627 := chain 342115 342627 512 172893 727291 (by decide) c342115 (by decide +kernel) (by decide)
  have c343139 := chain 342627 343139 512 727291 860965 (by decide) c342627 (by decide +kernel) (by decide)
  have c343651 := chain 343139 343651 512 860965 151055 (by decide) c343139 (by decide +kernel) (by decide)
  have c344163 := chain 343651 344163 512 151055 125041 (by decide) c343651 (by decide +kernel) (by decide)
  have c344675 := chain 344163 344675 512 125041 1148933 (by decide) c344163 (by decide +kernel) (by decide)
  have c345187 := chain 344675 345187 512 1148933 857463 (by decide) c344675 (by decide +kernel) (by decide)
  have c345699 := chain 345187 345699 512 857463 923039 (by decide) c345187 (by decide +kernel) (by decide)
  have c346211 := chain 345699 346211 512 923039 814323 (by decide) c345699 (by decide +kernel) (by decide)
  have c346723 := chain 346211 346723 512 814323 1366189 (by decide) c346211 (by decide +kernel) (by decide)
  have c347235 := chain 346723 347235 512 1366189 1306819 (by decide) c346723 (by decide +kernel) (by decide)
  have c347747 := chain 347235 347747 512 1306819 714539 (by decide) c347235 (by decide +kernel) (by decide)
  have c348259 := chain 347747 348259 512 714539 1020845 (by decide) c347747 (by decide +kernel) (by decide)
  have c348771 := chain 348259 348771 512 1020845 127259 (by decide) c348259 (by decide +kernel) (by decide)
  have c349283 := chain 348771 349283 512 127259 217179 (by decide) c348771 (by decide +kernel) (by decide)
  have c349795 := chain 349283 349795 512 217179 742051 (by decide) c349283 (by decide +kernel) (by decide)
  have c350307 := chain 349795 350307 512 742051 1107481 (by decide) c349795 (by decide +kernel) (by decide)
  have c350819 := chain 350307 350819 512 1107481 306457 (by decide) c350307 (by decide +kernel) (by decide)
  have c351331 := chain 350819 351331 512 306457 206579 (by decide) c350819 (by decide +kernel) (by decide)
  have c351843 := chain 351331 351843 512 206579 144661 (by decide) c351331 (by decide +kernel) (by decide)
  have c352355 := chain 351843 352355 512 144661 832025 (by decide) c351843 (by decide +kernel) (by decide)
  have c352867 := chain 352355 352867 512 832025 897419 (by decide) c352355 (by decide +kernel) (by decide)
  have c353379 := chain 352867 353379 512 897419 1335799 (by decide) c352867 (by decide +kernel) (by decide)
  have c353891 := chain 353379 353891 512 1335799 499649 (by decide) c353379 (by decide +kernel) (by decide)
  exact chain 353891 354403 512 499649 1386921 (by decide) c353891 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c370787 : a (2 * 370787 + 1) = 999193 := by
  have c354915 := chain 354403 354915 512 1386921 408651 (by decide) c354403 (by decide +kernel) (by decide)
  have c355427 := chain 354915 355427 512 408651 278091 (by decide) c354915 (by decide +kernel) (by decide)
  have c355939 := chain 355427 355939 512 278091 955101 (by decide) c355427 (by decide +kernel) (by decide)
  have c356451 := chain 355939 356451 512 955101 1216769 (by decide) c355939 (by decide +kernel) (by decide)
  have c356963 := chain 356451 356963 512 1216769 373891 (by decide) c356451 (by decide +kernel) (by decide)
  have c357475 := chain 356963 357475 512 373891 665035 (by decide) c356963 (by decide +kernel) (by decide)
  have c357987 := chain 357475 357987 512 665035 401991 (by decide) c357475 (by decide +kernel) (by decide)
  have c358499 := chain 357987 358499 512 401991 423779 (by decide) c357987 (by decide +kernel) (by decide)
  have c359011 := chain 358499 359011 512 423779 123497 (by decide) c358499 (by decide +kernel) (by decide)
  have c359523 := chain 359011 359523 512 123497 339943 (by decide) c359011 (by decide +kernel) (by decide)
  have c360035 := chain 359523 360035 512 339943 703337 (by decide) c359523 (by decide +kernel) (by decide)
  have c360547 := chain 360035 360547 512 703337 572271 (by decide) c360035 (by decide +kernel) (by decide)
  have c361059 := chain 360547 361059 512 572271 788593 (by decide) c360547 (by decide +kernel) (by decide)
  have c361571 := chain 361059 361571 512 788593 1170565 (by decide) c361059 (by decide +kernel) (by decide)
  have c362083 := chain 361571 362083 512 1170565 383337 (by decide) c361571 (by decide +kernel) (by decide)
  have c362595 := chain 362083 362595 512 383337 630405 (by decide) c362083 (by decide +kernel) (by decide)
  have c363107 := chain 362595 363107 512 630405 1264235 (by decide) c362595 (by decide +kernel) (by decide)
  have c363619 := chain 363107 363619 512 1264235 706035 (by decide) c363107 (by decide +kernel) (by decide)
  have c364131 := chain 363619 364131 512 706035 763681 (by decide) c363619 (by decide +kernel) (by decide)
  have c364643 := chain 364131 364643 512 763681 1372237 (by decide) c364131 (by decide +kernel) (by decide)
  have c365155 := chain 364643 365155 512 1372237 327153 (by decide) c364643 (by decide +kernel) (by decide)
  have c365667 := chain 365155 365667 512 327153 125663 (by decide) c365155 (by decide +kernel) (by decide)
  have c366179 := chain 365667 366179 512 125663 447535 (by decide) c365667 (by decide +kernel) (by decide)
  have c366691 := chain 366179 366691 512 447535 85029 (by decide) c366179 (by decide +kernel) (by decide)
  have c367203 := chain 366691 367203 512 85029 1412853 (by decide) c366691 (by decide +kernel) (by decide)
  have c367715 := chain 367203 367715 512 1412853 1027889 (by decide) c367203 (by decide +kernel) (by decide)
  have c368227 := chain 367715 368227 512 1027889 1172829 (by decide) c367715 (by decide +kernel) (by decide)
  have c368739 := chain 368227 368739 512 1172829 96749 (by decide) c368227 (by decide +kernel) (by decide)
  have c369251 := chain 368739 369251 512 96749 1288673 (by decide) c368739 (by decide +kernel) (by decide)
  have c369763 := chain 369251 369763 512 1288673 781707 (by decide) c369251 (by decide +kernel) (by decide)
  have c370275 := chain 369763 370275 512 781707 890501 (by decide) c369763 (by decide +kernel) (by decide)
  exact chain 370275 370787 512 890501 999193 (by decide) c370275 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c387171 : a (2 * 387171 + 1) = 638973 := by
  have c371299 := chain 370787 371299 512 999193 980455 (by decide) c370787 (by decide +kernel) (by decide)
  have c371811 := chain 371299 371811 512 980455 1207307 (by decide) c371299 (by decide +kernel) (by decide)
  have c372323 := chain 371811 372323 512 1207307 1017931 (by decide) c371811 (by decide +kernel) (by decide)
  have c372835 := chain 372323 372835 512 1017931 142911 (by decide) c372323 (by decide +kernel) (by decide)
  have c373347 := chain 372835 373347 512 142911 331093 (by decide) c372835 (by decide +kernel) (by decide)
  have c373859 := chain 373347 373859 512 331093 1283563 (by decide) c373347 (by decide +kernel) (by decide)
  have c374371 := chain 373859 374371 512 1283563 1257987 (by decide) c373859 (by decide +kernel) (by decide)
  have c374883 := chain 374371 374883 512 1257987 1254083 (by decide) c374371 (by decide +kernel) (by decide)
  have c375395 := chain 374883 375395 512 1254083 883109 (by decide) c374883 (by decide +kernel) (by decide)
  have c375907 := chain 375395 375907 512 883109 1418581 (by decide) c375395 (by decide +kernel) (by decide)
  have c376419 := chain 375907 376419 512 1418581 38669 (by decide) c375907 (by decide +kernel) (by decide)
  have c376931 := chain 376419 376931 512 38669 960867 (by decide) c376419 (by decide +kernel) (by decide)
  have c377443 := chain 376931 377443 512 960867 1416525 (by decide) c376931 (by decide +kernel) (by decide)
  have c377955 := chain 377443 377955 512 1416525 752513 (by decide) c377443 (by decide +kernel) (by decide)
  have c378467 := chain 377955 378467 512 752513 1438787 (by decide) c377955 (by decide +kernel) (by decide)
  have c378979 := chain 378467 378979 512 1438787 1480061 (by decide) c378467 (by decide +kernel) (by decide)
  have c379491 := chain 378979 379491 512 1480061 1056323 (by decide) c378979 (by decide +kernel) (by decide)
  have c380003 := chain 379491 380003 512 1056323 189035 (by decide) c379491 (by decide +kernel) (by decide)
  have c380515 := chain 380003 380515 512 189035 1272447 (by decide) c380003 (by decide +kernel) (by decide)
  have c381027 := chain 380515 381027 512 1272447 751689 (by decide) c380515 (by decide +kernel) (by decide)
  have c381539 := chain 381027 381539 512 751689 912083 (by decide) c381027 (by decide +kernel) (by decide)
  have c382051 := chain 381539 382051 512 912083 615129 (by decide) c381539 (by decide +kernel) (by decide)
  have c382563 := chain 382051 382563 512 615129 1178099 (by decide) c382051 (by decide +kernel) (by decide)
  have c383075 := chain 382563 383075 512 1178099 1146995 (by decide) c382563 (by decide +kernel) (by decide)
  have c383587 := chain 383075 383587 512 1146995 270195 (by decide) c383075 (by decide +kernel) (by decide)
  have c384099 := chain 383587 384099 512 270195 252593 (by decide) c383587 (by decide +kernel) (by decide)
  have c384611 := chain 384099 384611 512 252593 227001 (by decide) c384099 (by decide +kernel) (by decide)
  have c385123 := chain 384611 385123 512 227001 1450577 (by decide) c384611 (by decide +kernel) (by decide)
  have c385635 := chain 385123 385635 512 1450577 897833 (by decide) c385123 (by decide +kernel) (by decide)
  have c386147 := chain 385635 386147 512 897833 845699 (by decide) c385635 (by decide +kernel) (by decide)
  have c386659 := chain 386147 386659 512 845699 373083 (by decide) c386147 (by decide +kernel) (by decide)
  exact chain 386659 387171 512 373083 638973 (by decide) c386659 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c403555 : a (2 * 403555 + 1) = 1612731 := by
  have c387683 := chain 387171 387683 512 638973 1158517 (by decide) c387171 (by decide +kernel) (by decide)
  have c388195 := chain 387683 388195 512 1158517 592827 (by decide) c387683 (by decide +kernel) (by decide)
  have c388707 := chain 388195 388707 512 592827 1372949 (by decide) c388195 (by decide +kernel) (by decide)
  have c389219 := chain 388707 389219 512 1372949 227609 (by decide) c388707 (by decide +kernel) (by decide)
  have c389731 := chain 389219 389731 512 227609 164217 (by decide) c389219 (by decide +kernel) (by decide)
  have c390243 := chain 389731 390243 512 164217 1131583 (by decide) c389731 (by decide +kernel) (by decide)
  have c390755 := chain 390243 390755 512 1131583 1127967 (by decide) c390243 (by decide +kernel) (by decide)
  have c391267 := chain 390755 391267 512 1127967 462935 (by decide) c390755 (by decide +kernel) (by decide)
  have c391779 := chain 391267 391779 512 462935 272157 (by decide) c391267 (by decide +kernel) (by decide)
  have c392291 := chain 391779 392291 512 272157 816953 (by decide) c391779 (by decide +kernel) (by decide)
  have c392803 := chain 392291 392803 512 816953 816419 (by decide) c392291 (by decide +kernel) (by decide)
  have c393315 := chain 392803 393315 512 816419 1162475 (by decide) c392803 (by decide +kernel) (by decide)
  have c393827 := chain 393315 393827 512 1162475 1070549 (by decide) c393315 (by decide +kernel) (by decide)
  have c394339 := chain 393827 394339 512 1070549 253135 (by decide) c393827 (by decide +kernel) (by decide)
  have c394851 := chain 394339 394851 512 253135 1024885 (by decide) c394339 (by decide +kernel) (by decide)
  have c395363 := chain 394851 395363 512 1024885 794167 (by decide) c394851 (by decide +kernel) (by decide)
  have c395875 := chain 395363 395875 512 794167 233423 (by decide) c395363 (by decide +kernel) (by decide)
  have c396387 := chain 395875 396387 512 233423 83705 (by decide) c395875 (by decide +kernel) (by decide)
  have c396899 := chain 396387 396899 512 83705 944525 (by decide) c396387 (by decide +kernel) (by decide)
  have c397411 := chain 396899 397411 512 944525 743923 (by decide) c396899 (by decide +kernel) (by decide)
  have c397923 := chain 397411 397923 512 743923 855233 (by decide) c397411 (by decide +kernel) (by decide)
  have c398435 := chain 397923 398435 512 855233 404849 (by decide) c397923 (by decide +kernel) (by decide)
  have c398947 := chain 398435 398947 512 404849 179707 (by decide) c398435 (by decide +kernel) (by decide)
  have c399459 := chain 398947 399459 512 179707 775985 (by decide) c398947 (by decide +kernel) (by decide)
  have c399971 := chain 399459 399971 512 775985 241273 (by decide) c399459 (by decide +kernel) (by decide)
  have c400483 := chain 399971 400483 512 241273 751819 (by decide) c399971 (by decide +kernel) (by decide)
  have c400995 := chain 400483 400995 512 751819 356201 (by decide) c400483 (by decide +kernel) (by decide)
  have c401507 := chain 400995 401507 512 356201 673857 (by decide) c400995 (by decide +kernel) (by decide)
  have c402019 := chain 401507 402019 512 673857 706359 (by decide) c401507 (by decide +kernel) (by decide)
  have c402531 := chain 402019 402531 512 706359 350523 (by decide) c402019 (by decide +kernel) (by decide)
  have c403043 := chain 402531 403043 512 350523 825641 (by decide) c402531 (by decide +kernel) (by decide)
  exact chain 403043 403555 512 825641 1612731 (by decide) c403043 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c419939 : a (2 * 419939 + 1) = 243525 := by
  have c404067 := chain 403555 404067 512 1612731 1134039 (by decide) c403555 (by decide +kernel) (by decide)
  have c404579 := chain 404067 404579 512 1134039 840665 (by decide) c404067 (by decide +kernel) (by decide)
  have c405091 := chain 404579 405091 512 840665 752707 (by decide) c404579 (by decide +kernel) (by decide)
  have c405603 := chain 405091 405603 512 752707 421971 (by decide) c405091 (by decide +kernel) (by decide)
  have c406115 := chain 405603 406115 512 421971 906275 (by decide) c405603 (by decide +kernel) (by decide)
  have c406627 := chain 406115 406627 512 906275 29597 (by decide) c406115 (by decide +kernel) (by decide)
  have c407139 := chain 406627 407139 512 29597 322323 (by decide) c406627 (by decide +kernel) (by decide)
  have c407651 := chain 407139 407651 512 322323 245895 (by decide) c407139 (by decide +kernel) (by decide)
  have c408163 := chain 407651 408163 512 245895 1306323 (by decide) c407651 (by decide +kernel) (by decide)
  have c408675 := chain 408163 408675 512 1306323 89681 (by decide) c408163 (by decide +kernel) (by decide)
  have c409187 := chain 408675 409187 512 89681 1097175 (by decide) c408675 (by decide +kernel) (by decide)
  have c409699 := chain 409187 409699 512 1097175 1337913 (by decide) c409187 (by decide +kernel) (by decide)
  have c410211 := chain 409699 410211 512 1337913 262191 (by decide) c409699 (by decide +kernel) (by decide)
  have c410723 := chain 410211 410723 512 262191 646685 (by decide) c410211 (by decide +kernel) (by decide)
  have c411235 := chain 410723 411235 512 646685 1463675 (by decide) c410723 (by decide +kernel) (by decide)
  have c411747 := chain 411235 411747 512 1463675 469535 (by decide) c411235 (by decide +kernel) (by decide)
  have c412259 := chain 411747 412259 512 469535 476449 (by decide) c411747 (by decide +kernel) (by decide)
  have c412771 := chain 412259 412771 512 476449 1424733 (by decide) c412259 (by decide +kernel) (by decide)
  have c413283 := chain 412771 413283 512 1424733 991969 (by decide) c412771 (by decide +kernel) (by decide)
  have c413795 := chain 413283 413795 512 991969 1248469 (by decide) c413283 (by decide +kernel) (by decide)
  have c414307 := chain 413795 414307 512 1248469 152033 (by decide) c413795 (by decide +kernel) (by decide)
  have c414819 := chain 414307 414819 512 152033 658003 (by decide) c414307 (by decide +kernel) (by decide)
  have c415331 := chain 414819 415331 512 658003 953721 (by decide) c414819 (by decide +kernel) (by decide)
  have c415843 := chain 415331 415843 512 953721 612927 (by decide) c415331 (by decide +kernel) (by decide)
  have c416355 := chain 415843 416355 512 612927 804787 (by decide) c415843 (by decide +kernel) (by decide)
  have c416867 := chain 416355 416867 512 804787 228187 (by decide) c416355 (by decide +kernel) (by decide)
  have c417379 := chain 416867 417379 512 228187 281461 (by decide) c416867 (by decide +kernel) (by decide)
  have c417891 := chain 417379 417891 512 281461 11589 (by decide) c417379 (by decide +kernel) (by decide)
  have c418403 := chain 417891 418403 512 11589 581015 (by decide) c417891 (by decide +kernel) (by decide)
  have c418915 := chain 418403 418915 512 581015 52575 (by decide) c418403 (by decide +kernel) (by decide)
  have c419427 := chain 418915 419427 512 52575 1537753 (by decide) c418915 (by decide +kernel) (by decide)
  exact chain 419427 419939 512 1537753 243525 (by decide) c419427 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c436323 : a (2 * 436323 + 1) = 1277519 := by
  have c420451 := chain 419939 420451 512 243525 638923 (by decide) c419939 (by decide +kernel) (by decide)
  have c420963 := chain 420451 420963 512 638923 987783 (by decide) c420451 (by decide +kernel) (by decide)
  have c421475 := chain 420963 421475 512 987783 1437051 (by decide) c420963 (by decide +kernel) (by decide)
  have c421987 := chain 421475 421987 512 1437051 1201293 (by decide) c421475 (by decide +kernel) (by decide)
  have c422499 := chain 421987 422499 512 1201293 1362153 (by decide) c421987 (by decide +kernel) (by decide)
  have c423011 := chain 422499 423011 512 1362153 1608135 (by decide) c422499 (by decide +kernel) (by decide)
  have c423523 := chain 423011 423523 512 1608135 1071291 (by decide) c423011 (by decide +kernel) (by decide)
  have c424035 := chain 423523 424035 512 1071291 690563 (by decide) c423523 (by decide +kernel) (by decide)
  have c424547 := chain 424035 424547 512 690563 560247 (by decide) c424035 (by decide +kernel) (by decide)
  have c425059 := chain 424547 425059 512 560247 309583 (by decide) c424547 (by decide +kernel) (by decide)
  have c425571 := chain 425059 425571 512 309583 1371565 (by decide) c425059 (by decide +kernel) (by decide)
  have c426083 := chain 425571 426083 512 1371565 1113101 (by decide) c425571 (by decide +kernel) (by decide)
  have c426595 := chain 426083 426595 512 1113101 568821 (by decide) c426083 (by decide +kernel) (by decide)
  have c427107 := chain 426595 427107 512 568821 281277 (by decide) c426595 (by decide +kernel) (by decide)
  have c427619 := chain 427107 427619 512 281277 1046973 (by decide) c427107 (by decide +kernel) (by decide)
  have c428131 := chain 427619 428131 512 1046973 1296983 (by decide) c427619 (by decide +kernel) (by decide)
  have c428643 := chain 428131 428643 512 1296983 52775 (by decide) c428131 (by decide +kernel) (by decide)
  have c429155 := chain 428643 429155 512 52775 845839 (by decide) c428643 (by decide +kernel) (by decide)
  have c429667 := chain 429155 429667 512 845839 1550549 (by decide) c429155 (by decide +kernel) (by decide)
  have c430179 := chain 429667 430179 512 1550549 35957 (by decide) c429667 (by decide +kernel) (by decide)
  have c430691 := chain 430179 430691 512 35957 1017015 (by decide) c430179 (by decide +kernel) (by decide)
  have c431203 := chain 430691 431203 512 1017015 417035 (by decide) c430691 (by decide +kernel) (by decide)
  have c431715 := chain 431203 431715 512 417035 1251477 (by decide) c431203 (by decide +kernel) (by decide)
  have c432227 := chain 431715 432227 512 1251477 1133615 (by decide) c431715 (by decide +kernel) (by decide)
  have c432739 := chain 432227 432739 512 1133615 981143 (by decide) c432227 (by decide +kernel) (by decide)
  have c433251 := chain 432739 433251 512 981143 1395513 (by decide) c432739 (by decide +kernel) (by decide)
  have c433763 := chain 433251 433763 512 1395513 1409375 (by decide) c433251 (by decide +kernel) (by decide)
  have c434275 := chain 433763 434275 512 1409375 1349385 (by decide) c433763 (by decide +kernel) (by decide)
  have c434787 := chain 434275 434787 512 1349385 771561 (by decide) c434275 (by decide +kernel) (by decide)
  have c435299 := chain 434787 435299 512 771561 1108441 (by decide) c434787 (by decide +kernel) (by decide)
  have c435811 := chain 435299 435811 512 1108441 248035 (by decide) c435299 (by decide +kernel) (by decide)
  exact chain 435811 436323 512 248035 1277519 (by decide) c435811 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c452707 : a (2 * 452707 + 1) = 1201095 := by
  have c436835 := chain 436323 436835 512 1277519 1015799 (by decide) c436323 (by decide +kernel) (by decide)
  have c437347 := chain 436835 437347 512 1015799 1201273 (by decide) c436835 (by decide +kernel) (by decide)
  have c437859 := chain 437347 437859 512 1201273 1512889 (by decide) c437347 (by decide +kernel) (by decide)
  have c438371 := chain 437859 438371 512 1512889 354213 (by decide) c437859 (by decide +kernel) (by decide)
  have c438883 := chain 438371 438883 512 354213 1278033 (by decide) c438371 (by decide +kernel) (by decide)
  have c439395 := chain 438883 439395 512 1278033 189055 (by decide) c438883 (by decide +kernel) (by decide)
  have c439907 := chain 439395 439907 512 189055 849235 (by decide) c439395 (by decide +kernel) (by decide)
  have c440419 := chain 439907 440419 512 849235 534389 (by decide) c439907 (by decide +kernel) (by decide)
  have c440931 := chain 440419 440931 512 534389 1374859 (by decide) c440419 (by decide +kernel) (by decide)
  have c441443 := chain 440931 441443 512 1374859 344901 (by decide) c440931 (by decide +kernel) (by decide)
  have c441955 := chain 441443 441955 512 344901 1566795 (by decide) c441443 (by decide +kernel) (by decide)
  have c442467 := chain 441955 442467 512 1566795 728127 (by decide) c441955 (by decide +kernel) (by decide)
  have c442979 := chain 442467 442979 512 728127 1367051 (by decide) c442467 (by decide +kernel) (by decide)
  have c443491 := chain 442979 443491 512 1367051 936581 (by decide) c442979 (by decide +kernel) (by decide)
  have c444003 := chain 443491 444003 512 936581 1576919 (by decide) c443491 (by decide +kernel) (by decide)
  have c444515 := chain 444003 444515 512 1576919 492841 (by decide) c444003 (by decide +kernel) (by decide)
  have c445027 := chain 444515 445027 512 492841 606397 (by decide) c444515 (by decide +kernel) (by decide)
  have c445539 := chain 445027 445539 512 606397 228415 (by decide) c445027 (by decide +kernel) (by decide)
  have c446051 := chain 445539 446051 512 228415 1609675 (by decide) c445539 (by decide +kernel) (by decide)
  have c446563 := chain 446051 446563 512 1609675 106105 (by decide) c446051 (by decide +kernel) (by decide)
  have c447075 := chain 446563 447075 512 106105 726347 (by decide) c446563 (by decide +kernel) (by decide)
  have c447587 := chain 447075 447587 512 726347 429929 (by decide) c447075 (by decide +kernel) (by decide)
  have c448099 := chain 447587 448099 512 429929 218321 (by decide) c447587 (by decide +kernel) (by decide)
  have c448611 := chain 448099 448611 512 218321 466807 (by decide) c448099 (by decide +kernel) (by decide)
  have c449123 := chain 448611 449123 512 466807 734375 (by decide) c448611 (by decide +kernel) (by decide)
  have c449635 := chain 449123 449635 512 734375 709453 (by decide) c449123 (by decide +kernel) (by decide)
  have c450147 := chain 449635 450147 512 709453 1208077 (by decide) c449635 (by decide +kernel) (by decide)
  have c450659 := chain 450147 450659 512 1208077 1097923 (by decide) c450147 (by decide +kernel) (by decide)
  have c451171 := chain 450659 451171 512 1097923 493613 (by decide) c450659 (by decide +kernel) (by decide)
  have c451683 := chain 451171 451683 512 493613 687385 (by decide) c451171 (by decide +kernel) (by decide)
  have c452195 := chain 451683 452195 512 687385 1565175 (by decide) c451683 (by decide +kernel) (by decide)
  exact chain 452195 452707 512 1565175 1201095 (by decide) c452195 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c469091 : a (2 * 469091 + 1) = 490345 := by
  have c453219 := chain 452707 453219 512 1201095 1420751 (by decide) c452707 (by decide +kernel) (by decide)
  have c453731 := chain 453219 453731 512 1420751 926053 (by decide) c453219 (by decide +kernel) (by decide)
  have c454243 := chain 453731 454243 512 926053 836777 (by decide) c453731 (by decide +kernel) (by decide)
  have c454755 := chain 454243 454755 512 836777 1455173 (by decide) c454243 (by decide +kernel) (by decide)
  have c455267 := chain 454755 455267 512 1455173 1124205 (by decide) c454755 (by decide +kernel) (by decide)
  have c455779 := chain 455267 455779 512 1124205 791071 (by decide) c455267 (by decide +kernel) (by decide)
  have c456291 := chain 455779 456291 512 791071 1225239 (by decide) c455779 (by decide +kernel) (by decide)
  have c456803 := chain 456291 456803 512 1225239 1025983 (by decide) c456291 (by decide +kernel) (by decide)
  have c457315 := chain 456803 457315 512 1025983 705855 (by decide) c456803 (by decide +kernel) (by decide)
  have c457827 := chain 457315 457827 512 705855 1225265 (by decide) c457315 (by decide +kernel) (by decide)
  have c458339 := chain 457827 458339 512 1225265 491777 (by decide) c457827 (by decide +kernel) (by decide)
  have c458851 := chain 458339 458851 512 491777 1592053 (by decide) c458339 (by decide +kernel) (by decide)
  have c459363 := chain 458851 459363 512 1592053 423567 (by decide) c458851 (by decide +kernel) (by decide)
  have c459875 := chain 459363 459875 512 423567 297911 (by decide) c459363 (by decide +kernel) (by decide)
  have c460387 := chain 459875 460387 512 297911 848455 (by decide) c459875 (by decide +kernel) (by decide)
  have c460899 := chain 460387 460899 512 848455 1420929 (by decide) c460387 (by decide +kernel) (by decide)
  have c461411 := chain 460899 461411 512 1420929 571579 (by decide) c460899 (by decide +kernel) (by decide)
  have c461923 := chain 461411 461923 512 571579 1658071 (by decide) c461411 (by decide +kernel) (by decide)
  have c462435 := chain 461923 462435 512 1658071 330497 (by decide) c461923 (by decide +kernel) (by decide)
  have c462947 := chain 462435 462947 512 330497 1796279 (by decide) c462435 (by decide +kernel) (by decide)
  have c463459 := chain 462947 463459 512 1796279 812117 (by decide) c462947 (by decide +kernel) (by decide)
  have c463971 := chain 463459 463971 512 812117 379885 (by decide) c463459 (by decide +kernel) (by decide)
  have c464483 := chain 463971 464483 512 379885 1522819 (by decide) c463971 (by decide +kernel) (by decide)
  have c464995 := chain 464483 464995 512 1522819 340497 (by decide) c464483 (by decide +kernel) (by decide)
  have c465507 := chain 464995 465507 512 340497 495423 (by decide) c464995 (by decide +kernel) (by decide)
  have c466019 := chain 465507 466019 512 495423 124211 (by decide) c465507 (by decide +kernel) (by decide)
  have c466531 := chain 466019 466531 512 124211 930601 (by decide) c466019 (by decide +kernel) (by decide)
  have c467043 := chain 466531 467043 512 930601 707177 (by decide) c466531 (by decide +kernel) (by decide)
  have c467555 := chain 467043 467555 512 707177 221079 (by decide) c467043 (by decide +kernel) (by decide)
  have c468067 := chain 467555 468067 512 221079 638075 (by decide) c467555 (by decide +kernel) (by decide)
  have c468579 := chain 468067 468579 512 638075 1784677 (by decide) c468067 (by decide +kernel) (by decide)
  exact chain 468579 469091 512 1784677 490345 (by decide) c468579 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c485475 : a (2 * 485475 + 1) = 1152399 := by
  have c469603 := chain 469091 469603 512 490345 1442435 (by decide) c469091 (by decide +kernel) (by decide)
  have c470115 := chain 469603 470115 512 1442435 1339479 (by decide) c469603 (by decide +kernel) (by decide)
  have c470627 := chain 470115 470627 512 1339479 1258309 (by decide) c470115 (by decide +kernel) (by decide)
  have c471139 := chain 470627 471139 512 1258309 1349833 (by decide) c470627 (by decide +kernel) (by decide)
  have c471651 := chain 471139 471651 512 1349833 1456197 (by decide) c471139 (by decide +kernel) (by decide)
  have c472163 := chain 471651 472163 512 1456197 133203 (by decide) c471651 (by decide +kernel) (by decide)
  have c472675 := chain 472163 472675 512 133203 1765757 (by decide) c472163 (by decide +kernel) (by decide)
  have c473187 := chain 472675 473187 512 1765757 1874939 (by decide) c472675 (by decide +kernel) (by decide)
  have c473699 := chain 473187 473699 512 1874939 1553309 (by decide) c473187 (by decide +kernel) (by decide)
  have c474211 := chain 473699 474211 512 1553309 1076223 (by decide) c473699 (by decide +kernel) (by decide)
  have c474723 := chain 474211 474723 512 1076223 950909 (by decide) c474211 (by decide +kernel) (by decide)
  have c475235 := chain 474723 475235 512 950909 1141841 (by decide) c474723 (by decide +kernel) (by decide)
  have c475747 := chain 475235 475747 512 1141841 303727 (by decide) c475235 (by decide +kernel) (by decide)
  have c476259 := chain 475747 476259 512 303727 279317 (by decide) c475747 (by decide +kernel) (by decide)
  have c476771 := chain 476259 476771 512 279317 1799459 (by decide) c476259 (by decide +kernel) (by decide)
  have c477283 := chain 476771 477283 512 1799459 1825431 (by decide) c476771 (by decide +kernel) (by decide)
  have c477795 := chain 477283 477795 512 1825431 451201 (by decide) c477283 (by decide +kernel) (by decide)
  have c478307 := chain 477795 478307 512 451201 240385 (by decide) c477795 (by decide +kernel) (by decide)
  have c478819 := chain 478307 478819 512 240385 982649 (by decide) c478307 (by decide +kernel) (by decide)
  have c479331 := chain 478819 479331 512 982649 1828497 (by decide) c478819 (by decide +kernel) (by decide)
  have c479843 := chain 479331 479843 512 1828497 1336661 (by decide) c479331 (by decide +kernel) (by decide)
  have c480355 := chain 479843 480355 512 1336661 47897 (by decide) c479843 (by decide +kernel) (by decide)
  have c480867 := chain 480355 480867 512 47897 1072957 (by decide) c480355 (by decide +kernel) (by decide)
  have c481379 := chain 480867 481379 512 1072957 18777 (by decide) c480867 (by decide +kernel) (by decide)
  have c481891 := chain 481379 481891 512 18777 1195391 (by decide) c481379 (by decide +kernel) (by decide)
  have c482403 := chain 481891 482403 512 1195391 144307 (by decide) c481891 (by decide +kernel) (by decide)
  have c482915 := chain 482403 482915 512 144307 1658409 (by decide) c482403 (by decide +kernel) (by decide)
  have c483427 := chain 482915 483427 512 1658409 526325 (by decide) c482915 (by decide +kernel) (by decide)
  have c483939 := chain 483427 483939 512 526325 1768551 (by decide) c483427 (by decide +kernel) (by decide)
  have c484451 := chain 483939 484451 512 1768551 1028887 (by decide) c483939 (by decide +kernel) (by decide)
  have c484963 := chain 484451 484963 512 1028887 351623 (by decide) c484451 (by decide +kernel) (by decide)
  exact chain 484963 485475 512 351623 1152399 (by decide) c484963 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c501859 : a (2 * 501859 + 1) = 746705 := by
  have c485987 := chain 485475 485987 512 1152399 1672475 (by decide) c485475 (by decide +kernel) (by decide)
  have c486499 := chain 485987 486499 512 1672475 661449 (by decide) c485987 (by decide +kernel) (by decide)
  have c487011 := chain 486499 487011 512 661449 1321489 (by decide) c486499 (by decide +kernel) (by decide)
  have c487523 := chain 487011 487523 512 1321489 1914009 (by decide) c487011 (by decide +kernel) (by decide)
  have c488035 := chain 487523 488035 512 1914009 1405851 (by decide) c487523 (by decide +kernel) (by decide)
  have c488547 := chain 488035 488547 512 1405851 55185 (by decide) c488035 (by decide +kernel) (by decide)
  have c489059 := chain 488547 489059 512 55185 1663575 (by decide) c488547 (by decide +kernel) (by decide)
  have c489571 := chain 489059 489571 512 1663575 1153131 (by decide) c489059 (by decide +kernel) (by decide)
  have c490083 := chain 489571 490083 512 1153131 976617 (by decide) c489571 (by decide +kernel) (by decide)
  have c490595 := chain 490083 490595 512 976617 1088875 (by decide) c490083 (by decide +kernel) (by decide)
  have c491107 := chain 490595 491107 512 1088875 733705 (by decide) c490595 (by decide +kernel) (by decide)
  have c491619 := chain 491107 491619 512 733705 88493 (by decide) c491107 (by decide +kernel) (by decide)
  have c492131 := chain 491619 492131 512 88493 657555 (by decide) c491619 (by decide +kernel) (by decide)
  have c492643 := chain 492131 492643 512 657555 1335625 (by decide) c492131 (by decide +kernel) (by decide)
  have c493155 := chain 492643 493155 512 1335625 410257 (by decide) c492643 (by decide +kernel) (by decide)
  have c493667 := chain 493155 493667 512 410257 556235 (by decide) c493155 (by decide +kernel) (by decide)
  have c494179 := chain 493667 494179 512 556235 1323689 (by decide) c493667 (by decide +kernel) (by decide)
  have c494691 := chain 494179 494691 512 1323689 629733 (by decide) c494179 (by decide +kernel) (by decide)
  have c495203 := chain 494691 495203 512 629733 1702515 (by decide) c494691 (by decide +kernel) (by decide)
  have c495715 := chain 495203 495715 512 1702515 1226253 (by decide) c495203 (by decide +kernel) (by decide)
  have c496227 := chain 495715 496227 512 1226253 601303 (by decide) c495715 (by decide +kernel) (by decide)
  have c496739 := chain 496227 496739 512 601303 1133639 (by decide) c496227 (by decide +kernel) (by decide)
  have c497251 := chain 496739 497251 512 1133639 1535493 (by decide) c496739 (by decide +kernel) (by decide)
  have c497763 := chain 497251 497763 512 1535493 441647 (by decide) c497251 (by decide +kernel) (by decide)
  have c498275 := chain 497763 498275 512 441647 7847 (by decide) c497763 (by decide +kernel) (by decide)
  have c498787 := chain 498275 498787 512 7847 1246131 (by decide) c498275 (by decide +kernel) (by decide)
  have c499299 := chain 498787 499299 512 1246131 805443 (by decide) c498787 (by decide +kernel) (by decide)
  have c499811 := chain 499299 499811 512 805443 224285 (by decide) c499299 (by decide +kernel) (by decide)
  have c500323 := chain 499811 500323 512 224285 1559011 (by decide) c499811 (by decide +kernel) (by decide)
  have c500835 := chain 500323 500835 512 1559011 11627 (by decide) c500323 (by decide +kernel) (by decide)
  have c501347 := chain 500835 501347 512 11627 987093 (by decide) c500835 (by decide +kernel) (by decide)
  exact chain 501347 501859 512 987093 746705 (by decide) c501347 (by decide +kernel) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem c512856 : a (2 * 512856 + 1) = 447131 := by
  have c502371 := chain 501859 502371 512 746705 304429 (by decide) c501859 (by decide +kernel) (by decide)
  have c502883 := chain 502371 502883 512 304429 93 (by decide) c502371 (by decide +kernel) (by decide)
  have c503395 := chain 502883 503395 512 93 652745 (by decide) c502883 (by decide +kernel) (by decide)
  have c503907 := chain 503395 503907 512 652745 1988803 (by decide) c503395 (by decide +kernel) (by decide)
  have c504419 := chain 503907 504419 512 1988803 592135 (by decide) c503907 (by decide +kernel) (by decide)
  have c504931 := chain 504419 504931 512 592135 294751 (by decide) c504419 (by decide +kernel) (by decide)
  have c505443 := chain 504931 505443 512 294751 1630207 (by decide) c504931 (by decide +kernel) (by decide)
  have c505955 := chain 505443 505955 512 1630207 1198483 (by decide) c505443 (by decide +kernel) (by decide)
  have c506467 := chain 505955 506467 512 1198483 844941 (by decide) c505955 (by decide +kernel) (by decide)
  have c506979 := chain 506467 506979 512 844941 1451049 (by decide) c506467 (by decide +kernel) (by decide)
  have c507491 := chain 506979 507491 512 1451049 1830351 (by decide) c506979 (by decide +kernel) (by decide)
  have c508003 := chain 507491 508003 512 1830351 135925 (by decide) c507491 (by decide +kernel) (by decide)
  have c508515 := chain 508003 508515 512 135925 1197167 (by decide) c508003 (by decide +kernel) (by decide)
  have c509027 := chain 508515 509027 512 1197167 201985 (by decide) c508515 (by decide +kernel) (by decide)
  have c509539 := chain 509027 509539 512 201985 87373 (by decide) c509027 (by decide +kernel) (by decide)
  have c510051 := chain 509539 510051 512 87373 866909 (by decide) c509539 (by decide +kernel) (by decide)
  have c510563 := chain 510051 510563 512 866909 1254753 (by decide) c510051 (by decide +kernel) (by decide)
  have c511075 := chain 510563 511075 512 1254753 1638425 (by decide) c510563 (by decide +kernel) (by decide)
  have c511587 := chain 511075 511587 512 1638425 925173 (by decide) c511075 (by decide +kernel) (by decide)
  have c512099 := chain 511587 512099 512 925173 517727 (by decide) c511587 (by decide +kernel) (by decide)
  have c512611 := chain 512099 512611 512 517727 1161085 (by decide) c512099 (by decide +kernel) (by decide)
  exact chain 512611 512856 245 1161085 447131 (by decide) c512611 (by decide +kernel) (by decide)
end CompositeOrbit
open CompositeOrbit

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a208884_R1_H2_R2_H2_R1.H1 := by
  intro m lo hi np residue
  obtain ⟨i, hi', rfl⟩ : ∃ i : ℕ, i ≤ 74 ∧ m = 305 + 4 * i := ⟨(m - 305) / 4, by omega, by omega⟩
  interval_cases i
  · exact ⟨512857, 13, by decide, by decide, by rw [show (2 * 512857 - 1 : ℕ) = 2 * 512856 + 1 by decide, c512856]; decide⟩
  · exact ⟨82, 1, by decide, by decide, by rw [show (2 * 82 - 1 : ℕ) = 2 * 81 + 1 by decide, c81]; decide⟩
  · exact absurd (by norm_num) np
  · exact absurd (by norm_num) np
  · exact ⟨83, 1, by decide, by decide, by rw [show (2 * 83 - 1 : ℕ) = 2 * 82 + 1 by decide, c82]; decide⟩
  · exact ⟨10340, 7, by decide, by decide, by rw [show (2 * 10340 - 1 : ℕ) = 2 * 10339 + 1 by decide, c10339]; decide⟩
  · exact ⟨84, 1, by decide, by decide, by rw [show (2 * 84 - 1 : ℕ) = 2 * 83 + 1 by decide, c83]; decide⟩
  · exact ⟨243, 2, by decide, by decide, by rw [show (2 * 243 - 1 : ℕ) = 2 * 242 + 1 by decide, c242]; decide⟩
  · exact absurd (by norm_num) np
  · exact ⟨90, 1, by decide, by decide, by rw [show (2 * 90 - 1 : ℕ) = 2 * 89 + 1 by decide, c89]; decide⟩
  · exact ⟨140, 1, by decide, by decide, by rw [show (2 * 140 - 1 : ℕ) = 2 * 139 + 1 by decide, c139]; decide⟩
  · exact absurd (by norm_num) np
  · exact absurd (by norm_num) np
  · exact ⟨1838, 5, by decide, by decide, by rw [show (2 * 1838 - 1 : ℕ) = 2 * 1837 + 1 by decide, c1837]; decide⟩
  · exact ⟨92, 1, by decide, by decide, by rw [show (2 * 92 - 1 : ℕ) = 2 * 91 + 1 by decide, c91]; decide⟩
  · exact ⟨201, 2, by decide, by decide, by rw [show (2 * 201 - 1 : ℕ) = 2 * 200 + 1 by decide, c200]; decide⟩
  · exact ⟨175, 1, by decide, by decide, by rw [show (2 * 175 - 1 : ℕ) = 2 * 174 + 1 by decide, c174]; decide⟩
  · exact absurd (by norm_num) np
  · exact ⟨366, 2, by decide, by decide, by rw [show (2 * 366 - 1 : ℕ) = 2 * 365 + 1 by decide, c365]; decide⟩
  · exact ⟨2402, 5, by decide, by decide, by rw [show (2 * 2402 - 1 : ℕ) = 2 * 2401 + 1 by decide, c2401]; decide⟩
  · exact ⟨156, 1, by decide, by decide, by rw [show (2 * 156 - 1 : ℕ) = 2 * 155 + 1 by decide, c155]; decide⟩
  · exact absurd (by norm_num) np
  · exact ⟨218, 2, by decide, by decide, by rw [show (2 * 218 - 1 : ℕ) = 2 * 217 + 1 by decide, c217]; decide⟩
  · exact absurd (by norm_num) np
  · exact absurd (by norm_num) np
  · exact ⟨274, 2, by decide, by decide, by rw [show (2 * 274 - 1 : ℕ) = 2 * 273 + 1 by decide, c273]; decide⟩
  · exact absurd (by norm_num) np
  · exact ⟨7094, 7, by decide, by decide, by rw [show (2 * 7094 - 1 : ℕ) = 2 * 7093 + 1 by decide, c7093]; decide⟩
  · exact ⟨290, 2, by decide, by decide, by rw [show (2 * 290 - 1 : ℕ) = 2 * 289 + 1 by decide, c289]; decide⟩
  · exact absurd (by norm_num) np
  · exact ⟨8061, 7, by decide, by decide, by rw [show (2 * 8061 - 1 : ℕ) = 2 * 8060 + 1 by decide, c8060]; decide⟩
  · exact ⟨296, 2, by decide, by decide, by rw [show (2 * 296 - 1 : ℕ) = 2 * 295 + 1 by decide, c295]; decide⟩
  · exact absurd (by norm_num) np
  · exact ⟨569, 3, by decide, by decide, by rw [show (2 * 569 - 1 : ℕ) = 2 * 568 + 1 by decide, c568]; decide⟩
  · exact ⟨2020, 5, by decide, by decide, by rw [show (2 * 2020 - 1 : ℕ) = 2 * 2019 + 1 by decide, c2019]; decide⟩
  · exact ⟨163, 1, by decide, by decide, by rw [show (2 * 163 - 1 : ℕ) = 2 * 162 + 1 by decide, c162]; decide⟩
  · exact absurd (by norm_num) np
  · exact ⟨1324, 4, by decide, by decide, by rw [show (2 * 1324 - 1 : ℕ) = 2 * 1323 + 1 by decide, c1323]; decide⟩
  · exact absurd (by norm_num) np
  · exact absurd (by norm_num) np
  · exact ⟨259, 2, by decide, by decide, by rw [show (2 * 259 - 1 : ℕ) = 2 * 258 + 1 by decide, c258]; decide⟩
  · exact ⟨736, 3, by decide, by decide, by rw [show (2 * 736 - 1 : ℕ) = 2 * 735 + 1 by decide, c735]; decide⟩
  · exact ⟨309, 2, by decide, by decide, by rw [show (2 * 309 - 1 : ℕ) = 2 * 308 + 1 by decide, c308]; decide⟩
  · exact ⟨1727, 4, by decide, by decide, by rw [show (2 * 1727 - 1 : ℕ) = 2 * 1726 + 1 by decide, c1726]; decide⟩
  · exact ⟨2415, 5, by decide, by decide, by rw [show (2 * 2415 - 1 : ℕ) = 2 * 2414 + 1 by decide, c2414]; decide⟩
  · exact ⟨551, 3, by decide, by decide, by rw [show (2 * 551 - 1 : ℕ) = 2 * 550 + 1 by decide, c550]; decide⟩
  · exact ⟨266, 2, by decide, by decide, by rw [show (2 * 266 - 1 : ℕ) = 2 * 265 + 1 by decide, c265]; decide⟩
  · exact ⟨149, 1, by decide, by decide, by rw [show (2 * 149 - 1 : ℕ) = 2 * 148 + 1 by decide, c148]; decide⟩
  · exact ⟨6861, 6, by decide, by decide, by rw [show (2 * 6861 - 1 : ℕ) = 2 * 6860 + 1 by decide, c6860]; decide⟩
  · exact ⟨443, 2, by decide, by decide, by rw [show (2 * 443 - 1 : ℕ) = 2 * 442 + 1 by decide, c442]; decide⟩
  · exact ⟨232, 1, by decide, by decide, by rw [show (2 * 232 - 1 : ℕ) = 2 * 231 + 1 by decide, c231]; decide⟩
  · exact absurd (by norm_num) np
  · exact ⟨237, 1, by decide, by decide, by rw [show (2 * 237 - 1 : ℕ) = 2 * 236 + 1 by decide, c236]; decide⟩
  · exact ⟨5930, 6, by decide, by decide, by rw [show (2 * 5930 - 1 : ℕ) = 2 * 5929 + 1 by decide, c5929]; decide⟩
  · exact absurd (by norm_num) np
  · exact ⟨347, 2, by decide, by decide, by rw [show (2 * 347 - 1 : ℕ) = 2 * 346 + 1 by decide, c346]; decide⟩
  · exact ⟨216, 1, by decide, by decide, by rw [show (2 * 216 - 1 : ℕ) = 2 * 215 + 1 by decide, c215]; decide⟩
  · exact ⟨278, 2, by decide, by decide, by rw [show (2 * 278 - 1 : ℕ) = 2 * 277 + 1 by decide, c277]; decide⟩
  · exact ⟨176, 1, by decide, by decide, by rw [show (2 * 176 - 1 : ℕ) = 2 * 175 + 1 by decide, c175]; decide⟩
  · exact absurd (by norm_num) np
  · exact ⟨845, 3, by decide, by decide, by rw [show (2 * 845 - 1 : ℕ) = 2 * 844 + 1 by decide, c844]; decide⟩
  · exact ⟨195, 1, by decide, by decide, by rw [show (2 * 195 - 1 : ℕ) = 2 * 194 + 1 by decide, c194]; decide⟩
  · exact ⟨1011, 3, by decide, by decide, by rw [show (2 * 1011 - 1 : ℕ) = 2 * 1010 + 1 by decide, c1010]; decide⟩
  · exact absurd (by norm_num) np
  · exact ⟨453, 2, by decide, by decide, by rw [show (2 * 453 - 1 : ℕ) = 2 * 452 + 1 by decide, c452]; decide⟩
  · exact ⟨397, 2, by decide, by decide, by rw [show (2 * 397 - 1 : ℕ) = 2 * 396 + 1 by decide, c396]; decide⟩
  · exact absurd (by norm_num) np
  · exact ⟨4003, 5, by decide, by decide, by rw [show (2 * 4003 - 1 : ℕ) = 2 * 4002 + 1 by decide, c4002]; decide⟩
  · exact absurd (by norm_num) np
  · exact ⟨316, 2, by decide, by decide, by rw [show (2 * 316 - 1 : ℕ) = 2 * 315 + 1 by decide, c315]; decide⟩
  · exact ⟨208, 1, by decide, by decide, by rw [show (2 * 208 - 1 : ℕ) = 2 * 207 + 1 by decide, c207]; decide⟩
  · exact ⟨287, 1, by decide, by decide, by rw [show (2 * 287 - 1 : ℕ) = 2 * 286 + 1 by decide, c286]; decide⟩
  · exact absurd (by norm_num) np
  · exact ⟨343, 2, by decide, by decide, by rw [show (2 * 343 - 1 : ℕ) = 2 * 342 + 1 by decide, c342]; decide⟩
  · exact absurd (by norm_num) np
