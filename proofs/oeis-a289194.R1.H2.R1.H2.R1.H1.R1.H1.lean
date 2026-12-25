import OMAReductions.R_oeis_a289194_R1_H2_R1_H2_R1_H1_R1

-- Step oeis-a289194.R1.H2.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a289194.R1.H2.R1.H2.R1.H1.R1
-- Credit: @wholien
-- H1 := ∀ d : ℕ, d ≤ 300 → (∃ a b : ℕ, 0 < b ∧ b < a ∧ a &&& b = 0 ∧     d = 4*(Nat.ofDigits (4:ℕ) (Nat.digits 2 a)-Nat.ofDigits (4:ℕ) (Nat.digits 2 b))+1) →     (∀ k : ℕ, 6≤k → d+3≠8*2^k) →     ∃ t : ℕ, 0<t ∧ NoIsolatedOne (d*t) ∧ (NoIsolatedOne t ∨ NoIsolatedOne (5*t))

open OMA.S_oeis_a289194

private def paired (x : ℕ) : Bool :=
  x &&& ((x >>> 1) ||| (x <<< 1)) == x

private theorem sound {x : ℕ} (h : paired x = true) : NoIsolatedOne x := by
  intro i hi
  have e := congrArg (fun n : ℕ => n.testBit i) (eq_of_beq h)
  simpa [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight, hi, Nat.add_comm 1, Nat.succ_le_iff] using e

private theorem cover : ∀ k : Fin 75,
    [3,7,11,15,23,27,31,39,51,63,111,127,159,231,627].any (fun t : ℕ =>
      decide (0 < t) && paired ((4 * k.val + 1) * t) && (paired t || paired (5 * t))) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a289194_R1_H2_R1_H2_R1_H1_R1.H1 := by
  rintro d hd ⟨a, b, _, _, _, rfl⟩ _
  let k := Nat.ofDigits (4:ℕ) (Nat.digits 2 a) - Nat.ofDigits (4:ℕ) (Nat.digits 2 b)
  obtain ⟨t, _, ht⟩ := List.any_eq_true.mp (cover ⟨k, by unfold k; omega⟩)
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ht
  exact ⟨t, ht.1.1, sound ht.1.2, ht.2.imp sound sound⟩
