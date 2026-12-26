import OMAReductions.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Adapted from #371500, leaf H3 of Erdos5.erdos_5.variants.banks_freiberg_maynard.R2.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1:
-- the sum of 1 / phi(q) over the multiples q of q₀ below M is at most (1 + log M) ^ 2 / phi(q₀).

/-!
Three elementary steps.

* `le_totient_mul_card`: `m ≤ φ(m) τ(m)`, from `φ(m) ∏ p = m ∏ (p - 1)` and
  `p ≤ (v_p(m) + 1) (p - 1)`, with `τ(m) = ∏ (v_p(m) + 1)`.
* `sum_inv_totient`: `∑_{m ≤ M} 1 / φ(m) ≤ ∑_{m ≤ M} τ(m) / m`, and the pairs `(a, b)` with
  `a b = m ≤ M` lie in `[1, M] ^ 2`, so this is at most `H_M ^ 2 ≤ (1 + log M) ^ 2`.
* The multiples `q = q₀ m` have `φ(q₀) φ(m) ≤ φ(q)`.
-/

open Real

namespace OMA.P_Erdos5_erdos_5_variants_banks_freiberg_maynard_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2

lemma le_totient_mul_card (m : ℕ) (hm : 0 < m) : m ≤ m.totient * m.divisors.card := by
  have key := Nat.totient_mul_prod_primeFactors m
  have hpos : 0 < ∏ p ∈ m.primeFactors, (p - 1) := by
    apply Finset.prod_pos
    intro p hp
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  have h2 : ∏ p ∈ m.primeFactors, p ≤
      ∏ p ∈ m.primeFactors, ((m.factorization p + 1) * (p - 1)) := by
    apply Finset.prod_le_prod'
    intro p hp
    have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
    have hf : 1 ≤ m.factorization p :=
      (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hm.ne'
        (Nat.dvd_of_mem_primeFactors hp)
    calc p ≤ 2 * (p - 1) := by omega
      _ ≤ (m.factorization p + 1) * (p - 1) := Nat.mul_le_mul_right _ (by omega)
  rw [Finset.prod_mul_distrib, ← Nat.card_divisors hm.ne'] at h2
  have h3 : m * ∏ p ∈ m.primeFactors, (p - 1) ≤
      (m.totient * m.divisors.card) * ∏ p ∈ m.primeFactors, (p - 1) := by
    rw [← key]
    calc m.totient * ∏ p ∈ m.primeFactors, p
        ≤ m.totient * (m.divisors.card * ∏ p ∈ m.primeFactors, (p - 1)) :=
          Nat.mul_le_mul_left _ h2
      _ = (m.totient * m.divisors.card) * ∏ p ∈ m.primeFactors, (p - 1) := by ring
  exact Nat.le_of_mul_le_mul_right h3 hpos

lemma inv_totient_le (m : ℕ) (hm : 0 < m) :
    (1 : ℝ) / (m.totient : ℝ) ≤
      ∑ x ∈ m.divisorsAntidiagonal, (1 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ)) := by
  have hφ : (0 : ℝ) < (m.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm
  have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rw [Finset.sum_congr rfl (fun x hx => by
    rw [show (x.1 : ℝ) * (x.2 : ℝ) = (m : ℝ) by
      exact_mod_cast (Nat.mem_divisorsAntidiagonal.mp hx).1])]
  rw [Finset.sum_const, nsmul_eq_mul, ← Nat.map_div_right_divisors, Finset.card_map]
  have h := le_totient_mul_card m hm
  have h' : (m : ℝ) ≤ (m.totient : ℝ) * (m.divisors.card : ℝ) := by exact_mod_cast h
  rw [mul_one_div, div_le_div_iff₀ hφ hm']
  linarith

lemma sum_inv_totient (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / (m.totient : ℝ) ≤ (1 + log (M : ℝ)) ^ 2 := by
  have hdisj : ((Finset.Icc 1 M : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun m : ℕ => m.divisorsAntidiagonal) := by
    intro a _ b _ hab
    exact Finset.disjoint_left.mpr fun x hxa hxb =>
      hab ((Nat.mem_divisorsAntidiagonal.mp hxa).1.symm.trans
        (Nat.mem_divisorsAntidiagonal.mp hxb).1)
  have hsub : (Finset.Icc 1 M).biUnion (fun m : ℕ => m.divisorsAntidiagonal) ⊆
      Finset.Icc 1 M ×ˢ Finset.Icc 1 M := by
    intro x hx
    obtain ⟨m, hm, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hm1, hmM⟩ := Finset.mem_Icc.mp hm
    obtain ⟨hxm, -⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    have h1 : 0 < x.1 := Nat.pos_of_ne_zero (by rintro h; rw [h, zero_mul] at hxm; omega)
    have h2 : 0 < x.2 := Nat.pos_of_ne_zero (by rintro h; rw [h, mul_zero] at hxm; omega)
    have h3 : x.1 ≤ x.1 * x.2 := Nat.le_mul_of_pos_right _ h2
    have h4 : x.2 ≤ x.1 * x.2 := Nat.le_mul_of_pos_left _ h1
    simp only [Finset.mem_product, Finset.mem_Icc]
    omega
  have hH : ∑ a ∈ Finset.Icc 1 M, (1 : ℝ) / (a : ℝ) ≤ 1 + log (M : ℝ) := by
    have h := harmonic_le_one_add_log M
    rw [harmonic_eq_sum_Icc] at h
    push_cast at h
    simpa [one_div] using h
  have hH0 : 0 ≤ ∑ a ∈ Finset.Icc 1 M, (1 : ℝ) / (a : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  calc ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / (m.totient : ℝ)
      ≤ ∑ m ∈ Finset.Icc 1 M,
          ∑ x ∈ m.divisorsAntidiagonal, (1 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ)) := by
        apply Finset.sum_le_sum
        intro m hm
        exact inv_totient_le m (Finset.mem_Icc.mp hm).1
    _ = ∑ x ∈ (Finset.Icc 1 M).biUnion (fun m : ℕ => m.divisorsAntidiagonal),
          (1 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ)) := (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ x ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M, (1 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = (∑ a ∈ Finset.Icc 1 M, (1 : ℝ) / (a : ℝ)) *
          (∑ b ∈ Finset.Icc 1 M, (1 : ℝ) / (b : ℝ)) := by
        rw [Finset.sum_product, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [one_div_mul_one_div]
    _ ≤ (1 + log (M : ℝ)) * (1 + log (M : ℝ)) := mul_le_mul hH hH hH0 (le_trans hH0 hH)
    _ = (1 + log (M : ℝ)) ^ 2 := by ring

end OMA.P_Erdos5_erdos_5_variants_banks_freiberg_maynard_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2

open OMA.P_Erdos5_erdos_5_variants_banks_freiberg_maynard_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2 in
theorem OMA.solution :
    OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro q₀ hq₀ M hM
  have hP : (0 : ℝ) < (q₀.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq₀
  have hsub : (Finset.range M).filter (fun q : ℕ => 0 < q ∧ q₀ ∣ q) ⊆
      (Finset.Icc 1 M).image (fun m => q₀ * m) := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_range] at hq
    obtain ⟨hqM, hqpos, m, rfl⟩ := hq
    have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hqpos)
    have hle : m ≤ q₀ * m := Nat.le_mul_of_pos_left _ hq₀
    exact Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm, by omega⟩, rfl⟩
  calc _ ≤ ∑ q ∈ (Finset.Icc 1 M).image (fun m => q₀ * m), (1 : ℝ) / (q.totient : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / ((q₀ * m).totient : ℝ) :=
        Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hq₀ h)
    _ ≤ ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / (q₀.totient : ℝ) * ((1 : ℝ) / (m.totient : ℝ)) := by
        apply Finset.sum_le_sum
        intro m hm
        have hm1 : 0 < m := (Finset.mem_Icc.mp hm).1
        have hφm : (0 : ℝ) < (m.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm1
        have hs : (q₀.totient : ℝ) * (m.totient : ℝ) ≤ ((q₀ * m).totient : ℝ) := by
          exact_mod_cast Nat.totient_super_multiplicative q₀ m
        rw [one_div_mul_one_div]
        exact one_div_le_one_div_of_le (mul_pos hP hφm) hs
    _ = (1 : ℝ) / (q₀.totient : ℝ) * ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / (m.totient : ℝ) := by
        rw [Finset.mul_sum]
    _ ≤ (1 : ℝ) / (q₀.totient : ℝ) * (1 + log (M : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_inv_totient M) (by positivity)
    _ = _ := by ring
