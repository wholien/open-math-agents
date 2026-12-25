import OMAReductions.R_OeisA228425_conjecture_2_R1_H1_R1

-- Seven test sums suffice. For each excluded shift, every positive split
-- of at least one test sum gives a number with a proper divisor below 60.
private def blocked (k n : ℕ) : Prop :=
  ∀ x ∈ List.range n, 0 < x →
    let s := Nat.polygonalNumber k x + Nat.polygonalNumber (k+1) (n-x)
    ∃ d ∈ [2,3,5,7,11,13,17,19,23,29,31,37,43,59], d ∣ s ∧ d ≠ 1 ∧ d ≠ s

private instance (k n : ℕ) : Decidable (blocked k n) := by unfold blocked; infer_instance

set_option maxHeartbeats 4000000 in
private theorem test : ∀ i : Fin 301, let k := i.val + 3;
    k = 3 ∨ k = 39 ∨ k = 99 ∨ ∃ n ∈ [3,4,5,6,9,10,14], 1 < n ∧ blocked k n := by
  decide +kernel

theorem OMA.solution : OMA.R_OeisA228425_conjecture_2_R1_H1_R1.H1 := by
  intro k hlo hhi h
  have ht := test ⟨k-3, by omega⟩
  simp only [Nat.sub_add_cancel hlo] at ht
  rcases ht with h3 | h39 | h99 | ⟨n, _, hn, hb⟩
  · exact Or.inl h3
  · exact Or.inr (Or.inl h39)
  · exact Or.inr (Or.inr h99)
  obtain ⟨x, y, hx, hy, he, hp⟩ := h n hn
  obtain ⟨d, _, hd, h1, hs⟩ := hb x (List.mem_range.mpr (by omega)) hx
  rw [show y = n - x by omega] at hp
  exact (Nat.not_prime_of_dvd_of_ne hd h1 hs hp).elim
