import OMAReductions.R_oeis_a325638_R1_H2_R1_H2_R1

-- Credit: @wholien
open OMA.S_oeis_a325638 Finset

private theorem cl_zero (f a : ℕ) : cl f a 0 = 0 := by
  induction f generalizing a with
  | zero => rfl
  | succ f ih => simp [cl, ih]

-- For b ≥ 2 the shifted tail has a bit above a's leading bit.
-- XOR with either 0 or a cannot cancel it.
private theorem lower (f a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hf : b ≤ f) :
    a ≤ cl f a b := by
  induction f generalizing a b with
  | zero => omega
  | succ f ih =>
    by_cases h : b = 1
    · subst b; simp [cl, cl_zero]
    have ht := ih (2*a) (b/2) (by omega) (by omega) (by omega)
    have ha' : a < 2 ^ (a.log2 + 1) := Nat.lt_log2_self
    have hpow := Nat.log2_self_le ha.ne'
    rw [cl]
    by_contra! bad
    have hs : (if b % 2 = 1 then a else 0) < 2 ^ (a.log2 + 1) := by split <;> omega
    have hx := Nat.xor_lt_two_pow hs (bad.trans ha')
    rw [Nat.xor_xor_cancel_left, pow_succ] at hx
    omega

private def subtotal (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => subtotal m n + if m % n = 0 then n else 0

private theorem subtotal_eq (m n : ℕ) :
    subtotal m n = ∑ d ∈ range n, if d ∣ m then d else 0 := by
  induction n with
  | zero => simp [subtotal]
  | succ n ih => simp only [subtotal, ih, sum_range_succ, Nat.dvd_iff_mod_eq_zero]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem deficient : (List.range 150).all (fun i =>
    let m := 2*i+1
    decide (subtotal m (m+1) < 2*m)) = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a325638_R1_H2_R1_H2_R1.H1 := by
  intro m k hm hp ho _ hk
  obtain ⟨i, rfl⟩ := ho
  have hs := List.all_eq_true.mp deficient i (List.mem_range.mpr (by omega))
  have h : subtotal (2*i+1) (2*i+1+1) < 2*(2*i+1) := of_decide_eq_true hs
  rw [subtotal_eq, ← sum_filter, Nat.filter_dvd_eq_divisors hp.ne'] at h
  exact (h.trans_le (lower k _ k (by omega) (by omega) le_rfl)).ne'
