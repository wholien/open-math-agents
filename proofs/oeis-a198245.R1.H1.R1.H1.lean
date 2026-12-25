import OMAReductions.R_oeis_a198245_R1_H1_R1

open OMA.S_oeis_a198245 Finset

private def quarter (n : ℕ) : ℕ → ZMod n
  | 0 => 0
  | j+1 => quarter n j + if (j+1).Coprime n then (((j+1 : ℕ) : ZMod n)⁻¹)^2 else 0

private theorem quarter_eq (n k : ℕ) : quarter n k =
    ∑ j ∈ (Icc 1 k).filter (fun j => j.Coprime n), ((j : ZMod n)⁻¹)^2 := by
  rw [sum_filter]
  induction k with
  | zero => simp [quarter]
  | succ k ih => rw [quarter, sum_Icc_succ_top (by omega), ih]

-- Use factorial quotients rather than expanding Pascal's recursion.
private def row (xs : List ℤ) (m : ℕ) : ℕ → ℤ
  | 0 => 0
  | j+1 => row xs m j + (↑(m.factorial / ((2*j).factorial * (m-2*j).factorial)) : ℤ) * xs.getD j 0

private theorem row_eq (xs : List ℤ) (m k : ℕ) (hk : 2*k ≤ m) :
    row xs m k = ∑ j ∈ range k, (↑(m.choose (2*j)) : ℤ) * xs.getD j 0 := by
  induction k with
  | zero => simp [row]
  | succ k ih => rw [row, sum_range_succ, ih (by omega), Nat.choose_eq_factorial_div_factorial (by omega : 2*k ≤ m)]

private def table : ℕ → List ℤ
  | 0 => [1]
  | k+1 => table k ++ [-row (table k) (2*(k+1)) (k+1)]

private theorem table_eq (k : ℕ) : eulerTable k = table k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [eulerTable, table, ih, row_eq _ _ _ (le_refl _)]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem sieve : ∀ k : Fin 150, let n := 47 + 2*k.val;
    quarter n (n/4) = 0 → n = 149 ∨ n = 241 := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem OMA.solution : OMA.R_oeis_a198245_R1_H1_R1.H1 := by
  rintro n hlo hhi ⟨k, hk⟩ h
  rw [← quarter_eq] at h
  have he : n = 47 + 2 * (⟨k-23, by omega⟩ : Fin 150).val := by simp; omega
  have hn : n = 149 ∨ n = 241 := by
    rw [he] at h ⊢
    exact sieve _ h
  refine ⟨n, ?_, by omega, dvd_refl _, ?_⟩
  · rcases hn with rfl | rfl <;> norm_num
  · unfold eulerE
    rw [table_eq]
    rcases hn with rfl | rfl <;> decide +kernel
