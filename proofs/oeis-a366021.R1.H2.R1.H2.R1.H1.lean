import OMAReductions.R_oeis_a366021_R1_H2_R1_H2_R1

-- Credit: @wholien
open OMA.S_oeis_a366021 OMA.R_oeis_a366021_R1

-- The mask represents exactly the values used in the current prefix.
private def eligible (l : List ℕ) (mask m : ℕ) : Bool :=
  !mask.testBit m && decide (0 < m) && decide (1 < Nat.gcd m (l.getLastD 0)) &&
    decide (m < l.length + 1 → 1 < Nat.gcd m (l.getD (l.length - m) 0))

private def firstHit (p : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, i => i
  | n+1, i => if p i then i else firstHit p n (i+1)

private theorem first_le (p : ℕ → Bool) {m : ℕ} (hm : p m = true) (n i : ℕ)
    (hi : i ≤ m) : firstHit p n i ≤ m := by
  induction n generalizing i with
  | zero => exact hi
  | succ n ih =>
    rw [firstHit]
    split
    · exact hi
    · exact ih _ (lt_of_le_of_ne hi (by rintro rfl; contradiction))

private def checkPrefix : ℕ → List ℕ → ℕ → Bool
  | 0, _, mask => (List.range 301).all fun m =>
      mask.testBit m || decide (m ≤ 10) || decide m.Prime
  | n+1, l, mask =>
    let x := firstHit (eligible l mask) 323 0
    eligible l mask x && checkPrefix n (l ++ [x]) (mask ||| 2^x)

private theorem sound (n k mask : ℕ) (hk : 2 ≤ k)
    (hm : ∀ j, mask.testBit j = true ↔ j ∈ pre k)
    (hc : checkPrefix n (pre k) mask = true) (m : ℕ) (lo : 10 < m) (hi : m ≤ 300)
    (hp : ¬m.Prime) : ∃ i, a i = m := by
  induction n generalizing k mask with
  | zero =>
    rw [checkPrefix, List.all_eq_true] at hc
    have h := hc m (List.mem_range.mpr (by omega))
    simp [hm, hp, not_le.mpr lo] at h
    clear hm hc hk
    induction k with
    | zero => simp [pre] at h
    | succ k ih =>
      rw [pre_succ, List.mem_append, List.mem_singleton] at h
      exact h.elim ih fun e => ⟨k, e.symm⟩
  | succ n ih =>
    let p := eligible (pre k) mask
    let x := firstHit p 323 0
    change (p x && checkPrefix n (pre k ++ [x]) (mask ||| 2^x)) = true at hc
    rw [Bool.and_eq_true] at hc
    obtain ⟨hx, tail⟩ := hc
    have spec (j : ℕ) : p j = true ↔ 0 < j ∧ j ∉ pre k ∧
        1 < Nat.gcd j ((pre k).getLastD 0) ∧
        (j < (pre k).length + 1 → 1 < Nat.gcd j ((pre k).getD ((pre k).length - j) 0)) := by
      simp only [p, eligible, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        ← Bool.not_eq_true, hm]
      tauto
    have eq : a k = x := by
      have h0 : pre k ≠ [] := by intro e; have := pre_length k; rw [e] at this; simp at this; omega
      have h1 : pre k ≠ [1] := by intro e; have := pre_length k; rw [e] at this; simp at this; omega
      unfold a OMA.S_oeis_a366021.next
      rw [if_neg h0, if_neg h1]
      exact IsLeast.csInf_eq ⟨(spec x).mp hx, fun j hj => first_le p ((spec j).mpr hj) 323 0 (Nat.zero_le _)⟩
    apply ih (k+1) (mask ||| 2^x) (by omega)
    · intro j
      simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq,
        hm, pre_succ, eq, List.mem_append, List.mem_singleton, eq_comm (a := x)]
    · rwa [pre_succ, eq]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verified : checkPrefix 254 [1,2] 6 = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a366021_R1_H2_R1_H2_R1.H1 := by
  intro N hN _ _ m lo hi hp
  have start : pre 2 = [1,2] := by simp [pre, OMA.S_oeis_a366021.next]
  refine sound 254 2 6 (by decide) ?_ (by rw [start]; exact verified) m lo (by omega) hp
  intro j
  rw [start, show 6 = (2^1 ||| 2^2 : ℕ) by decide]
  simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq,
    List.mem_cons, List.not_mem_nil, or_false]
  omega
