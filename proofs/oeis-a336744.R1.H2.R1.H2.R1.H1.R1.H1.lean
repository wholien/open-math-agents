import OMAReductions.R_oeis_a336744_R1_H2_R1_H2_R1_H1_R1

-- Credit: @wholien
open OMA.S_oeis_a336744

-- Each entry gives a base, a nontrivial periodic point and a return time.
private def cycles : List (ℕ × ℕ × ℕ) :=
  [(16,169,6), (20,289,26), (36,89,2), (40,145,8), (56,1156,2),
   (84,1733,2), (116,9685,2), (120,5476,8), (124,8586,2), (156,1924,2),
   (160,10601,6), (176,32381,2), (180,16613,2), (184,5200,4), (204,5525,10),
   (224,11912,3), (240,72665,3), (256,21520,2), (260,5317,2), (264,16388,3),
   (284,14368,2), (300,42440,3)]

private theorem checked : cycles.all (fun c => decide
    (c.2.1 ≠ 1 ∧ 1 ≤ c.2.1 ∧ 1 ≤ c.2.2 ∧ (Ssq c.1)^[c.2.2] c.2.1 = c.2.1)) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_oeis_a336744_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro b lo hi hd hp h8 h15 h24 h42 _
  have hcpr := hp.coprime_factorial_of_lt (show b < b ^ 2 + 1 by nlinarith)
  have cover : ∀ i : Fin 77, let a := 4 * i.val
      6 ≤ a → (a ^ 2 + 1).Coprime a.factorial → a % 17 ≠ 8 → a % 17 ≠ 15 →
      a % 53 ≠ 24 → a % 53 ≠ 42 → a ∈ cycles.map Prod.fst := by
    decide +kernel
  obtain ⟨i, rfl⟩ := hd
  obtain ⟨⟨a, m, t⟩, hc, he⟩ := List.mem_map.mp
    (cover ⟨i, by omega⟩ lo hcpr h8 h15 h24 h42)
  change a = 4 * i at he
  subst a
  obtain ⟨hne, hm, ht, hr⟩ := of_decide_eq_true (List.all_eq_true.mp checked _ hc)
  exact ⟨m, hne, hm, t, ht, hr⟩
