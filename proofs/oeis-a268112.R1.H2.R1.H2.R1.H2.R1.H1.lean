import OMAReductions.R_oeis_a268112_R1_H2_R1_H2_R1_H2_R1

-- Credit: @wholien
open Finset

-- Keep the denominator (n!)² rather than reducing at each addition.
private def frac : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | n + 1 =>
    let z := frac n
    (z.1 * (n + 1)^2 + z.2, z.2 * (n + 1)^2)

private lemma frac_spec (n : ℕ) : 0 < (frac n).2 ∧
    ∑ i ∈ Icc 1 n, ((i : ℚ)^2)⁻¹ = ((frac n).1 : ℚ) / (frac n).2 := by
  induction n with
  | zero => simp [frac]
  | succ n ih =>
    obtain ⟨h, e⟩ := ih
    rw [sum_Icc_succ_top (by omega), e, frac]
    dsimp only
    constructor
    · positivity
    · push_cast
      field_simp

set_option maxRecDepth 4096 in
private theorem checked : ∀ p : Fin 301, 11 ≤ p.val → p.val.Prime →
    ¬ p.val ^ 3 ∣ (frac (p.val - 1)).1 := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a268112_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p hp hprime hlow _ _ h
  obtain ⟨hd, e⟩ := frac_spec (p - 1)
  rw [e, Rat.natCast_div_eq_divInt] at h
  have hn := h.trans (Rat.num_dvd _ (Int.ofNat_ne_zero.mpr hd.ne'))
  apply checked ⟨p, by omega⟩ hlow hprime
  exact_mod_cast hn
