import OMAReductions.R_mo_152946_R1_H1_R1_H1_R1
-- Credit: @wholien. Invariant set from our MO 152946 proof in #369994.
open OMA.S_mo_152946 (f)

private def extra : List ℕ := [324, 405, 432, 448, 480, 864, 1024, 2160, 5120]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem closed (m : ℕ) (hm : m ≤ 300 ∨ m ∈ extra) :
    f m ≤ 300 ∨ f m ∈ extra := by
  rcases hm with h | h
  · exact (by decide +kernel : ∀ i : Fin 301, f i.val ≤ 300 ∨ f i.val ∈ extra) ⟨m, Nat.lt_succ_of_le h⟩
  · exact (by decide +kernel : ∀ i ∈ extra, f i ≤ 300 ∨ f i ∈ extra) m h

set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_mo_152946_R1_H1_R1_H1_R1.H1 := by
  intro n hn h
  have hb (k : ℕ) : f^[k] n ≤ 5120 := by
    have hk : f^[k] n ≤ 300 ∨ f^[k] n ∈ extra := by
      induction k with
      | zero => exact Or.inl hn
      | succ k ih => rw [Function.iterate_succ_apply']; exact closed _ ih
    exact hk.elim (fun h => h.trans (by decide))
      (fun h => (by decide : ∀ m ∈ extra, m ≤ 5120) _ h)
  obtain ⟨k, _, p, _, q, hq, hbig, _⟩ := h 5120
  exact (hbig.not_ge ((Nat.le_of_mem_primeFactors hq).trans (hb k))).elim
