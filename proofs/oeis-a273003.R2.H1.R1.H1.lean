import OMAReductions.R_oeis_a273003_R2_H1_R1

-- Credit: @wholien. Adapted from @KoaOkano's oeis-a273003.R2.H2.R1.H1.
open OMA.S_oeis_a273003

-- Comparison from the units digit onward suffices to find an inversion.
private def check : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, x =>
    if x < 10 then true else decide (x % 10 ≤ (x/10) % 10) && check k (x/10)

private theorem ordered (k x : ℕ) (h : List.Pairwise (fun a b : ℕ => a ≤ b) (Nat.digits 10 x)) :
    check k x = true := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [check]
    split
    · rfl
    · rw [Nat.digits_def' (by decide) (by omega : 0 < x), List.pairwise_cons] at h
      have hx : (x/10)%10 ∈ Nat.digits 10 (x/10) := by
        rw [Nat.digits_def' (by decide) (by omega : 0 < x / 10)]
        exact List.mem_cons_self
      rw [Bool.and_eq_true]
      exact ⟨decide_eq_true (h.1 _ hx), ih _ h.2⟩

private def collect : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | k+1, i, x, y =>
    (!(decide (355 < i) && check 18 x)) && collect k (i+1) y (x+y)

private theorem covers (k i n : ℕ)
    (h : collect k i (Nat.fib i) (Nat.fib (i+1)) = true)
    (hl : i ≤ n) (hu : n < i + k) (hg : 355 < n) :
    ¬ IsDescendingDigits (Nat.fib n) := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    rw [collect, Bool.and_eq_true, ← Nat.fib_add_two] at h
    by_cases e : i = n
    · subst i
      intro h'
      unfold IsDescendingDigits at h'
      rw [List.pairwise_reverse] at h'
      have ht := ordered 18 _ h'
      simp [hg,ht] at h
    · exact ih _ h.2 (by omega) (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem table : collect 656 0 0 1 = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a273003_R2_H1_R1.H1 := by
  intro n hl hu _
  exact covers 656 0 n table (by omega) (by omega) hl
