import OMAReductions.R_mo_152946_R2_H2_R1

-- Step mo-152946.R2.H2.R1.H1: hypothesis H1 of reduction mo-152946.R2.H2.R1
-- Credit: @wholien
-- H1 := ∀ n : ℕ, n ≤ 300 → (∀ p : ℕ, ∃ E : ℕ, ∀ k : ℕ, (f^[k] n).factorization p ≤ E) →     ∃ S : Finset ℕ, ∀ k : ℕ, (f^[k] n).primeFactors ⊆ S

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
theorem OMA.solution : OMA.R_mo_152946_R2_H2_R1.H1 := by
  intro n hn _
  refine ⟨(Finset.range 301 ∪ extra.toFinset).biUnion Nat.primeFactors, ?_⟩
  intro k
  have hk : f^[k] n ≤ 300 ∨ f^[k] n ∈ extra := by
    induction k with
    | zero => exact Or.inl hn
    | succ k ih => rw [Function.iterate_succ_apply']; exact closed _ ih
  intro p hp
  refine Finset.mem_biUnion.mpr ⟨f^[k] n, ?_, hp⟩
  rw [Finset.mem_union, Finset.mem_range, List.mem_toFinset]
  exact hk.imp_left Nat.lt_succ_of_le
