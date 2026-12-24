import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @wholien (retargeting the identical H1 only)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/93cac91747567365bacfc5d6673a35c27bb9ab88/proofs/RiemannZetaMoments.moment_isEquiv-83.R1.H1.lean
-- Step RiemannZetaMoments.moment_isEquiv-83.R1.H1: hypothesis H1 of reduction RiemannZetaMoments.moment_isEquiv-83.R1
-- Credit: @jarrettbranch
-- H1 := let D : ℝ → ℂ := fun t =>     ∑ n ∈ Finset.Icc 1 ⌊t / (2 * Real.pi)⌋₊,       ((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) * (n : ℂ) ^ (-(1 / 2 : ℂ) - Complex.I * (t : ℂ))   let M : ℝ → ℂ := fun t =>     D t + (Complex.Gammaℝ (1 / 2 - Complex.I * (t : ℂ)) /       Complex.Gammaℝ (1 / 2 + Complex.I * (t : ℂ))) ^ 2 * star (D t)   (∀ T : ℝ, 0 ≤ T → IntervalIntegrable (fun t : ℝ => ‖M t‖ ^ 2) volume 0 T) ∧   (∀ T : ℝ, 0 ≤ T →     IntervalIntegrable (fun t : ℝ => ‖riemannZeta (1 / 2 + Complex.I * (t : ℂ)) ^ 2 - M t‖ ^ 2)       volume 0 T) ∧   (fun T : ℝ => ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + Complex.I * (t : ℂ)) ^ 2 - M t‖ ^ 2)     =o[atTop] fun T : ℝ => T * Real.log T ^ 4

/-! Proof of H1 (mean-square smoothed approximate functional equation for ζ²).

Assembled from the component files of this proof (all compiled standalone, clean axioms):
* C1 (sharp vs smooth cutoff in mean square). Its section "Elementary Harmonic, Square-Root, and
  Divisor Bounds", the `dirTerm` identities and the off-diagonal argument of `offDiag_sum_bound` are
  copied from `proofs/RiemannZetaMoments.moment_isEquiv-83.R1.H2.R1.H1.lean` (itself copied from the
  merged proof `proofs/RiemannZetaMoments.moment_isEquiv-83.R1.H2.lean`; credit to its author).
  The model definitions (`chi2`, `dirTerm`, `dirPoly`, `modelM`) and their integrability lemmas are
  copied from Section 2 of that same file (same credit).
* B4 (dual line), which contains verbatim:
  - B2 (growth of ζ in a strip), vendoring the explicit vertical Stirling formula from
    `proofs/DirichletDivisorProblem.divisor_error_hardy.lean` (HardyOmegaFC.Vendor.Stirling), the
    Euler–Maclaurin representation of ζ (PrimeNumberTheoremAnd port; Copyright the
    PrimeNumberTheoremAnd contributors, Apache License 2.0) and bounds from
    `proofs/DensityHypothesis.guth_maynard_zero_density.R2.H1.lean`, and `zeta_eq_chi_mul` /
    `norm_cos_le_exp_im` adapted from `proofs/DirichletDivisorProblem.divisor_error_hardy.lean` and
    `proofs/DirichletDivisorProblem.dirichlet_divisor_problem.R1.H1.R1.H1.lean`;
  - B5 (the ratio χ(s-w)/χ(s)), with the digamma series and Stirling bound for the digamma
    function copied verbatim from `proofs/DirichletCharacter.distinct_prop_lt.R1.H2.lean`, which
    derives from Zeta23 (Copyright 2026 Anthropic, PBC, Apache License 2.0);
  - A (Gaussian Mellin kernel).
* B1 + B3 (contour shift and right line), beyond its verbatim copy of A.
Detailed credits are kept in the per-section comments below. The final section `H1Asm` glues the
pointwise smoothed AFE (B1, B3, B4) with the mean square bound (C1). -/

/-!
# C1: sharp vs smooth moving-cutoff Dirichlet polynomial in mean square

`E t = ∑ₙ W(2πn/t) d(n) n^{-1/2-it}` with `W = 1_{y ≤ 1} - V`, `V(y) = ½ erfc(½ log y)`.
We prove `∫_{2π}^T ‖E‖² = o(T log⁴ T)` (in fact `O(T log³ T)`).

Method: writing `V(y) = ∫ φ(x) 1[log y ≤ x] dx` with the Gaussian density `φ`, one gets
`E_N(t) = ∫ φ(x) Δ(x,t) dx` where `Δ(x,t)` is a Dirichlet polynomial whose `n`-th term is
supported on `t ∈ [2πn·min(1,e^{-x}), 2πn·max(1,e^{-x}))`. Cauchy–Schwarz, Fubini and a
mean value bound for such interval-cut polynomials (diagonal `Σ d(n)²`, off-diagonal
via the shifted divisor sum bound) give the result.

The section "Elementary Harmonic, Square-Root, and Divisor Bounds" below is copied unchanged from
`proofs/RiemannZetaMoments.moment_isEquiv-83.R1.H2.R1.H1.lean` (itself copied from the merged
proof `proofs/RiemannZetaMoments.moment_isEquiv-83.R1.H2.lean`; credit to its author), as are
the `dirTerm` identities (renamed for `a`) and the off-diagonal summation argument of
`offDiag_sum_bound` (adapted in `offDiag_comb`).
-/

namespace C1

open Complex Filter Real Asymptotics MeasureTheory ArithmeticFunction Finset Set
open scoped BigOperators Topology ComplexConjugate

/- ### Section 1: Elementary Harmonic, Square-Root, and Divisor Bounds -/

private abbrev divFn (n : ℕ) : ℝ := ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ)

private lemma divFn_nonneg (n : ℕ) : 0 ≤ divFn n := Nat.cast_nonneg _

private lemma divFn_eq_card_divisors (n : ℕ) : divFn n = (n.divisors.card : ℝ) := by
  simp [divFn, ArithmeticFunction.sigma_apply]

private lemma harmonic_Icc_le (M : ℕ) (hM : 1 ≤ M) :
    ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ≤ Real.log (M : ℝ) + 1 := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
      have hexp : (m : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.exp (-(1 : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
        have h1 := Real.add_one_le_exp (-(1 : ℝ) / ((m + 1 : ℕ) : ℝ))
        have heq : -(1 : ℝ) / ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) / ((m + 1 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        linarith
      have hlog := Real.log_le_log (div_pos hm_pos hm1_pos) hexp
      rw [Real.log_div hm_pos.ne' hm1_pos.ne', Real.log_exp, neg_div] at hlog
      linarith
    linarith

private lemma harmonic_Icc_le_max (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ≤ Real.log (max (M : ℝ) 1) + 1 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · have hmax : max (M : ℝ) 1 = (M : ℝ) := max_eq_left (by exact_mod_cast hM)
    rw [hmax]
    exact harmonic_Icc_le M hM

private lemma inv_sq_sum_le_two (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · suffices h : ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 - 1 / (N : ℝ) by
      have : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
      linarith
    induction N, hN using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
        rw [div_sub_div _ _ hm_pos.ne' hm1_pos.ne', div_le_div_iff₀ (sq_pos_of_pos hm1_pos)
          (mul_pos hm_pos hm1_pos)]
        push_cast
        nlinarith
      linarith

private lemma inv_sqrt_sum_le (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / Real.sqrt (k : ℝ) ≤ 2 * Real.sqrt (M : ℝ) := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hm1_pos : (0 : ℝ) < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hsum_pos : (0 : ℝ) < Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ) := by positivity
    have hsq : (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) *
        (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) = 1 := by
      have h1 : Real.sqrt ((m + 1 : ℕ) : ℝ) ^ 2 = ((m + 1 : ℕ) : ℝ) :=
        Real.sq_sqrt (by positivity)
      have h2 : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (by positivity)
      push_cast at h1 ⊢
      nlinarith
    have hle_sqrt : Real.sqrt (m : ℝ) ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ m)
    have hstep : (1 : ℝ) / Real.sqrt ((m + 1 : ℕ) : ℝ) ≤
        2 * Real.sqrt ((m + 1 : ℕ) : ℝ) - 2 * Real.sqrt (m : ℝ) := by
      rw [div_le_iff₀ hm1_pos]
      have h2 : (2 * Real.sqrt ((m + 1 : ℕ) : ℝ) - 2 * Real.sqrt (m : ℝ)) *
          (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) = 2 := by linarith
      have h3 : Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ) ≤
          2 * Real.sqrt ((m + 1 : ℕ) : ℝ) := by linarith
      have hdiff_nn : 0 ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ) := sub_nonneg.mpr hle_sqrt
      nlinarith
    linarith

private lemma sum_divFn_eq_double_sum {N : ℕ} (f : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 1 N, divFn n * f n =
      ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N / a), f (a * b) := by
  have h1 : ∀ n ∈ Finset.Icc 1 N,
      divFn n * f n = ∑ a ∈ n.divisors, f n := by
    intro n _
    rw [divFn_eq_card_divisors, Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_congr rfl h1, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij (fun p => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
  · intro ⟨n, a⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
    rcases hp with ⟨⟨hn1, hnN⟩, ⟨ha_dvd, hn0⟩⟩
    have ha1 : 1 ≤ a := Nat.pos_of_dvd_of_pos ha_dvd (by omega)
    have haN : a ≤ N := le_trans (Nat.le_of_dvd (by omega) ha_dvd) hnN
    have hb1 : 1 ≤ n / a := Nat.div_pos (Nat.le_of_dvd (by omega) ha_dvd) ha1
    have hbN : n / a ≤ N / a := Nat.div_le_div_right hnN
    exact ⟨⟨ha1, haN⟩, ⟨hb1, hbN⟩⟩
  · intro ⟨n₁, a₁⟩ hp₁ ⟨n₂, a₂⟩ hp₂ heq
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp₁ hp₂
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    rcases heq with ⟨ha, hdiv⟩
    subst ha
    have hmul₁ : a₁ * (n₁ / a₁) = n₁ := Nat.mul_div_cancel' hp₁.2.1
    have hmul₂ : a₁ * (n₂ / a₁) = n₂ := Nat.mul_div_cancel' hp₂.2.1
    have hn : n₁ = n₂ := by rw [← hmul₁, ← hmul₂, hdiv]
    subst hn
    rfl
  · intro ⟨a, b⟩ hp
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨ha1, haN⟩, ⟨hb1, hbN⟩⟩
    have hab1 : 1 ≤ a * b := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega))
    have habN : a * b ≤ N := by
      calc a * b ≤ a * (N / a) := Nat.mul_le_mul_left a hbN
        _ ≤ N := Nat.mul_div_le N a
    refine ⟨⟨a * b, a⟩, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
      exact ⟨⟨hab1, habN⟩, ⟨dvd_mul_right a b, by omega⟩⟩
    · simp [Nat.mul_div_cancel_left b (by omega : 0 < a)]
  · intro ⟨n, a⟩ hp
    simp only [Finset.mem_sigma, Nat.mem_divisors] at hp
    dsimp only
    rw [Nat.mul_div_cancel' hp.2.1]

private lemma sum_divFn_div_sqrt_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, divFn n / Real.sqrt (n : ℝ) ≤
      2 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ) + 1) := by
  have hrw : ∑ n ∈ Finset.Icc 1 N, divFn n / Real.sqrt (n : ℝ) =
      ∑ n ∈ Finset.Icc 1 N, divFn n * ((Real.sqrt (n : ℝ))⁻¹) := by
    refine Finset.sum_congr rfl fun n _ => by ring
  rw [hrw, sum_divFn_eq_double_sum]
  calc ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N / a), (Real.sqrt ((a * b : ℕ) : ℝ))⁻¹
      = ∑ a ∈ Finset.Icc 1 N, (1 / Real.sqrt (a : ℝ)) *
          ∑ b ∈ Finset.Icc 1 (N / a), (1 : ℝ) / Real.sqrt (b : ℝ) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg a)]
        ring
    _ ≤ ∑ a ∈ Finset.Icc 1 N, (1 / Real.sqrt (a : ℝ)) * (2 * Real.sqrt ((N / a : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum fun a _ => ?_
        exact mul_le_mul_of_nonneg_left (inv_sqrt_sum_le (N / a)) (by positivity)
    _ ≤ ∑ a ∈ Finset.Icc 1 N, (1 / Real.sqrt (a : ℝ)) * (2 * Real.sqrt ((N : ℝ) / (a : ℝ))) := by
        refine Finset.sum_le_sum fun a _ => ?_
        gcongr
        exact Nat.cast_div_le
    _ = 2 * Real.sqrt (N : ℝ) * ∑ a ∈ Finset.Icc 1 N, (1 : ℝ) / (a : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a ha => ?_
        have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by exact (Finset.mem_Icc.mp ha).1)
        rw [Real.sqrt_div (Nat.cast_nonneg N)]
        have hsq : Real.sqrt (a : ℝ) ^ 2 = (a : ℝ) := Real.sq_sqrt ha_pos.le
        have hne : Real.sqrt (a : ℝ) ≠ 0 := (Real.sqrt_pos.mpr ha_pos).ne'
        field_simp [hne, ha_pos.ne']
        exact hsq.symm
    _ ≤ 2 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ) + 1) := by
        exact mul_le_mul_of_nonneg_left (harmonic_Icc_le N hN) (by positivity)

private lemma sum_divFn_le {M : ℕ} (hM : 1 ≤ M) :
    ∑ n ∈ Finset.Icc 1 M, divFn n ≤ (M : ℝ) * (Real.log (M : ℝ) + 1) := by
  have hrw : ∑ n ∈ Finset.Icc 1 M, divFn n = ∑ n ∈ Finset.Icc 1 M, divFn n * 1 := by simp
  rw [hrw, sum_divFn_eq_double_sum]
  calc ∑ a ∈ Finset.Icc 1 M, ∑ _b ∈ Finset.Icc 1 (M / a), (1 : ℝ)
      = ∑ a ∈ Finset.Icc 1 M, ((M / a : ℕ) : ℝ) := by
        refine Finset.sum_congr rfl fun a _ => by simp
    _ ≤ ∑ a ∈ Finset.Icc 1 M, (M : ℝ) / (a : ℝ) :=
        Finset.sum_le_sum fun a _ => Nat.cast_div_le
    _ = (M : ℝ) * ∑ a ∈ Finset.Icc 1 M, (1 : ℝ) / (a : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
    _ ≤ (M : ℝ) * (Real.log (M : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (harmonic_Icc_le M hM) (Nat.cast_nonneg M)

private lemma divFn_le_two_mul_small_divisors {x R : ℕ} (hx : 1 ≤ x) (hR : Nat.sqrt x ≤ R) :
    divFn x ≤ 2 * ∑ a ∈ Finset.Icc 1 R, if a ∣ x then (1 : ℝ) else 0 := by
  rw [divFn_eq_card_divisors]
  set sLo := x.divisors.filter (fun a => a ≤ Nat.sqrt x)
  set sHi := x.divisors.filter (fun a => ¬ (a ≤ Nat.sqrt x))
  have hcard_add : x.divisors.card = sLo.card + sHi.card := by
    rw [← Finset.card_filter_add_card_filter_not (p := fun a => a ≤ Nat.sqrt x)]
  have hhi_le : sHi.card ≤ sLo.card := by
    refine Finset.card_le_card_of_injOn (fun a => x / a) ?_ ?_
    · intro a ha
      simp only [Finset.mem_coe, sHi, sLo, Finset.mem_filter, Nat.mem_divisors] at ha ⊢
      rcases ha with ⟨⟨ha_dvd, hx0⟩, hgt⟩
      have hgt' : Nat.sqrt x < a := Nat.lt_of_not_ge hgt
      have hdiv_dvd : x / a ∣ x := Nat.div_dvd_of_dvd ha_dvd
      refine ⟨⟨hdiv_dvd, hx0⟩, ?_⟩
      by_contra hle
      have hgt2 : Nat.sqrt x < x / a := Nat.lt_of_not_ge hle
      have hprod : (Nat.sqrt x + 1) * (Nat.sqrt x + 1) ≤ a * (x / a) :=
        Nat.mul_le_mul hgt' hgt2
      rw [Nat.mul_div_cancel' ha_dvd] at hprod
      have hlt := Nat.lt_succ_sqrt x
      rw [Nat.succ_eq_add_one] at hlt
      omega
    · intro a₁ ha₁ a₂ ha₂ heq
      dsimp only at heq
      simp only [Finset.mem_coe, sHi, Finset.mem_filter, Nat.mem_divisors] at ha₁ ha₂
      have h1 : a₁ * (x / a₁) = x := Nat.mul_div_cancel' ha₁.1.1
      have h2 : a₂ * (x / a₂) = x := Nat.mul_div_cancel' ha₂.1.1
      have hpos : 0 < x / a₁ := Nat.div_pos (Nat.le_of_dvd (by omega) ha₁.1.1)
        (Nat.pos_of_dvd_of_pos ha₁.1.1 (by omega))
      rw [heq] at h1
      exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < x / a₂) (h1.trans h2.symm)
  have hlo_sub : sLo ⊆ (Finset.Icc 1 R).filter (fun a => a ∣ x) := by
    intro a ha
    simp only [sLo, Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc] at ha ⊢
    exact ⟨⟨Nat.pos_of_dvd_of_pos ha.1.1 (by omega), ha.2.trans hR⟩, ha.1.1⟩
  have hcard_le : x.divisors.card ≤ 2 * ((Finset.Icc 1 R).filter (fun a => a ∣ x)).card := by
    have hsub := Finset.card_le_card hlo_sub
    omega
  have hrw : (((Finset.Icc 1 R).filter (fun a => a ∣ x)).card : ℝ) =
      ∑ a ∈ Finset.Icc 1 R, if a ∣ x then (1 : ℝ) else 0 := by
    simp [Finset.sum_boole]
  rw [← hrw]
  exact_mod_cast hcard_le

private lemma divFn_le_two_sqrt {x : ℕ} (hx : 1 ≤ x) :
    divFn x ≤ 2 * Real.sqrt (x : ℝ) := by
  have h1 := divFn_le_two_mul_small_divisors hx le_rfl
  have h2 : (∑ a ∈ Finset.Icc 1 (Nat.sqrt x), if a ∣ x then (1 : ℝ) else 0) ≤
      (Nat.sqrt x : ℝ) := by
    calc (∑ a ∈ Finset.Icc 1 (Nat.sqrt x), if a ∣ x then (1 : ℝ) else 0)
        ≤ ∑ _a ∈ Finset.Icc 1 (Nat.sqrt x), (1 : ℝ) := by
          refine Finset.sum_le_sum fun a _ => ?_
          split_ifs <;> norm_num
      _ = (Nat.sqrt x : ℝ) := by simp
  have h3 : (Nat.sqrt x : ℝ) ≤ Real.sqrt (x : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
    exact_mod_cast Nat.sqrt_le x
  linarith

private lemma card_shifted_congruence_le {N k a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (((Finset.Icc 1 N).filter (fun m => a ∣ m ∧ b ∣ m + k)).card : ℝ) ≤
      if Nat.gcd a b ∣ k then (N : ℝ) * (Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ)) + 1 else 0 := by
  set S := (Finset.Icc 1 N).filter (fun m => a ∣ m ∧ b ∣ m + k)
  by_cases hg : Nat.gcd a b ∣ k
  · rw [if_pos hg]
    by_cases hS : S.Nonempty
    · set m₀ := S.min' hS
      have hm₀ : m₀ ∈ S := Finset.min'_mem S hS
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hm₀
      set L := Nat.lcm a b
      have hL_pos : 0 < L := Nat.lcm_pos (by omega) (by omega)
      have hcard : S.card ≤ N / L + 1 := by
        have hcard_range : (Finset.range (N / L + 1)).card = N / L + 1 := Finset.card_range _
        rw [← hcard_range]
        refine Finset.card_le_card_of_injOn (fun m => (m - m₀) / L) ?_ ?_
        · intro m hm
          have hm' := hm
          simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_Icc] at hm'
          have hle : m₀ ≤ m := Finset.min'_le S m (Finset.mem_coe.mp hm)
          simp only [Finset.mem_coe, Finset.mem_range]
          have hsub_le : m - m₀ ≤ N := by omega
          exact Nat.lt_succ_of_le (Nat.div_le_div_right hsub_le)
        · intro m₁ hm₁ m₂ hm₂ heq
          have h1 := hm₁; have h2 := hm₂
          simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_Icc] at h1 h2
          have hle₁ : m₀ ≤ m₁ := Finset.min'_le S m₁ (Finset.mem_coe.mp hm₁)
          have hle₂ : m₀ ≤ m₂ := Finset.min'_le S m₂ (Finset.mem_coe.mp hm₂)
          have hdvd₁ : L ∣ m₁ - m₀ := by
            refine Nat.lcm_dvd (Nat.dvd_sub h1.2.1 hm₀.2.1) ?_
            have hsub : m₁ + k - (m₀ + k) = m₁ - m₀ := by omega
            rw [← hsub]
            exact Nat.dvd_sub h1.2.2 hm₀.2.2
          have hdvd₂ : L ∣ m₂ - m₀ := by
            refine Nat.lcm_dvd (Nat.dvd_sub h2.2.1 hm₀.2.1) ?_
            have hsub : m₂ + k - (m₀ + k) = m₂ - m₀ := by omega
            rw [← hsub]
            exact Nat.dvd_sub h2.2.2 hm₀.2.2
          have hmul₁ : L * ((m₁ - m₀) / L) = m₁ - m₀ := Nat.mul_div_cancel' hdvd₁
          have hmul₂ : L * ((m₂ - m₀) / L) = m₂ - m₀ := Nat.mul_div_cancel' hdvd₂
          dsimp only at heq
          have hdiff : m₁ - m₀ = m₂ - m₀ := by rw [← hmul₁, ← hmul₂, heq]
          omega
      have hgl : (Nat.gcd a b : ℝ) * (L : ℝ) = (a : ℝ) * (b : ℝ) := by
        exact_mod_cast Nat.gcd_mul_lcm a b
      have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
      have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
      have hL_posR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
      have hdiv_le : ((N / L : ℕ) : ℝ) ≤ (N : ℝ) * (Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ)) := by
        calc ((N / L : ℕ) : ℝ) ≤ (N : ℝ) / (L : ℝ) := Nat.cast_div_le
          _ = (N : ℝ) * (Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ)) := by
              rw [← hgl]
              field_simp [hL_posR.ne', (Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left b (by omega))).ne']
      have hcast : (S.card : ℝ) ≤ ((N / L : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
      simp
      positivity
  · rw [if_neg hg]
    have hempty : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro m hm
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hm
      have h1 : Nat.gcd a b ∣ m := dvd_trans (Nat.gcd_dvd_left a b) hm.2.1
      have h2 : Nat.gcd a b ∣ m + k := dvd_trans (Nat.gcd_dvd_right a b) hm.2.2
      exact hg ((Nat.dvd_add_right h1).mp h2)
    rw [hempty]
    simp

private lemma sum_le_sum_of_injOn {α β : Type*} [DecidableEq β]
    {s : Finset α} {t : Finset β} {f : α → ℝ} {g : β → ℝ} (e : α → β)
    (he_maps : ∀ a ∈ s, f a ≠ 0 → e a ∈ t)
    (he_inj : ∀ a₁ ∈ s, f a₁ ≠ 0 → ∀ a₂ ∈ s, f a₂ ≠ 0 → e a₁ = e a₂ → a₁ = a₂)
    (hg_nn : ∀ b ∈ t, 0 ≤ g b)
    (hfg : ∀ a ∈ s, f a ≠ 0 → f a ≤ g (e a)) :
    ∑ a ∈ s, f a ≤ ∑ b ∈ t, g b := by
  classical
  set s' := s.filter (fun a => f a ≠ 0)
  have h1 : ∑ a ∈ s, f a = ∑ a ∈ s', f a :=
    (Finset.sum_filter_of_ne (fun _ _ h => h)).symm
  rw [h1]
  have h2 : ∑ a ∈ s', f a ≤ ∑ a ∈ s', g (e a) :=
    Finset.sum_le_sum fun a ha => hfg a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
  have h3 : ∑ a ∈ s', g (e a) = ∑ b ∈ s'.image e, g b := by
    rw [Finset.sum_image]
    intro a₁ ha₁ a₂ ha₂ heq
    exact he_inj a₁ (Finset.mem_filter.mp ha₁).1 (Finset.mem_filter.mp ha₁).2
      a₂ (Finset.mem_filter.mp ha₂).1 (Finset.mem_filter.mp ha₂).2 heq
  have hsub : s'.image e ⊆ t := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
    exact he_maps a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
  exact h2.trans (h3.le.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun b hb _ => hg_nn b hb))

private lemma shifted_divFn_fixed_k_le {N k : ℕ} (hN : 1 ≤ N) (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    ∑ m ∈ Finset.Icc 1 N, divFn m * divFn (m + k) ≤
      8 * (N : ℝ) + 4 * (N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 *
        ∑ g ∈ k.divisors, (1 : ℝ) / (g : ℝ) := by
  set R := Nat.sqrt (2 * N)
  have h1 : ∑ m ∈ Finset.Icc 1 N, divFn m * divFn (m + k) ≤
      ∑ m ∈ Finset.Icc 1 N,
        (2 * ∑ a ∈ Finset.Icc 1 R, if a ∣ m then (1 : ℝ) else 0) *
        (2 * ∑ b ∈ Finset.Icc 1 R, if b ∣ m + k then (1 : ℝ) else 0) := by
    refine Finset.sum_le_sum fun m hm => ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmN : m ≤ N := (Finset.mem_Icc.mp hm).2
    refine mul_le_mul ?_ ?_ (divFn_nonneg _) (by positivity)
    · exact divFn_le_two_mul_small_divisors hm1 (Nat.sqrt_le_sqrt (by omega))
    · exact divFn_le_two_mul_small_divisors (by omega) (Nat.sqrt_le_sqrt (by omega))
  have h2 : ∑ m ∈ Finset.Icc 1 N,
        (2 * ∑ a ∈ Finset.Icc 1 R, if a ∣ m then (1 : ℝ) else 0) *
        (2 * ∑ b ∈ Finset.Icc 1 R, if b ∣ m + k then (1 : ℝ) else 0) =
      4 * ∑ a ∈ Finset.Icc 1 R, ∑ b ∈ Finset.Icc 1 R,
        (((Finset.Icc 1 N).filter (fun m => a ∣ m ∧ b ∣ m + k)).card : ℝ) := by
    have hre : ∀ m ∈ Finset.Icc 1 N,
        (2 * ∑ a ∈ Finset.Icc 1 R, if a ∣ m then (1 : ℝ) else 0) *
        (2 * ∑ b ∈ Finset.Icc 1 R, if b ∣ m + k then (1 : ℝ) else 0) =
        4 * ∑ a ∈ Finset.Icc 1 R, ∑ b ∈ Finset.Icc 1 R,
          if a ∣ m ∧ b ∣ m + k then (1 : ℝ) else 0 := by
      intro m _
      rw [show (2 * ∑ a ∈ Finset.Icc 1 R, if a ∣ m then (1 : ℝ) else 0) *
          (2 * ∑ b ∈ Finset.Icc 1 R, if b ∣ m + k then (1 : ℝ) else 0) =
          4 * ((∑ a ∈ Finset.Icc 1 R, if a ∣ m then (1 : ℝ) else 0) *
            (∑ b ∈ Finset.Icc 1 R, if b ∣ m + k then (1 : ℝ) else 0)) by ring]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases ha : a ∣ m <;> by_cases hb : b ∣ m + k <;> simp [ha, hb]
    rw [Finset.sum_congr rfl hre, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [Finset.sum_boole]
  have h3 : ∑ a ∈ Finset.Icc 1 R, ∑ b ∈ Finset.Icc 1 R,
        (((Finset.Icc 1 N).filter (fun m => a ∣ m ∧ b ∣ m + k)).card : ℝ) ≤
      2 * (N : ℝ) + (N : ℝ) * ∑ a ∈ Finset.Icc 1 R, ∑ b ∈ Finset.Icc 1 R,
        if Nat.gcd a b ∣ k then (Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ)) else 0 := by
    calc ∑ a ∈ Finset.Icc 1 R, ∑ b ∈ Finset.Icc 1 R,
            (((Finset.Icc 1 N).filter (fun m => a ∣ m ∧ b ∣ m + k)).card : ℝ)
        ≤ ∑ a ∈ Finset.Icc 1 R, ∑ b ∈ Finset.Icc 1 R,
            (if Nat.gcd a b ∣ k then (N : ℝ) * (Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ)) + 1 else 0) := by
          refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => ?_
          exact card_shifted_congruence_le (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp hb).1
      _ ≤ ∑ a ∈ Finset.Icc 1 R, ∑ b ∈ Finset.Icc 1 R,
            ((1 : ℝ) + (N : ℝ) * (if Nat.gcd a b ∣ k then (Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ)) else 0)) := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          split_ifs
          · ring_nf; exact le_rfl
          · norm_num
      _ = (R : ℝ) ^ 2 + (N : ℝ) * ∑ a ∈ Finset.Icc 1 R, ∑ b ∈ Finset.Icc 1 R,
            if Nat.gcd a b ∣ k then (Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ)) else 0 := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc]
          simp [sq]
      _ ≤ 2 * (N : ℝ) + (N : ℝ) * ∑ a ∈ Finset.Icc 1 R, ∑ b ∈ Finset.Icc 1 R,
            if Nat.gcd a b ∣ k then (Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ)) else 0 := by
          gcongr
          have hRsq : R * R ≤ 2 * N := Nat.sqrt_le (2 * N)
          have hRsq' : (R : ℝ) ^ 2 ≤ 2 * (N : ℝ) := by
            rw [sq]; exact_mod_cast hRsq
          exact hRsq'
  have h4 : ∑ a ∈ Finset.Icc 1 R, ∑ b ∈ Finset.Icc 1 R,
        (if Nat.gcd a b ∣ k then (Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ)) else 0) ≤
      (Real.log (2 * (N : ℝ)) + 1) ^ 2 * ∑ g ∈ k.divisors, (1 : ℝ) / (g : ℝ) := by
    set P := ((Finset.Icc 1 R) ×ˢ (Finset.Icc 1 R)).filter (fun p => Nat.gcd p.1 p.2 ∣ k)
    set Q := k.divisors ×ˢ ((Finset.Icc 1 R) ×ˢ (Finset.Icc 1 R))
    have hLHS : ∑ a ∈ Finset.Icc 1 R, ∑ b ∈ Finset.Icc 1 R,
          (if Nat.gcd a b ∣ k then (Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ)) else 0) =
        ∑ p ∈ P, (Nat.gcd p.1 p.2 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ)) := by
      rw [← Finset.sum_product', Finset.sum_filter]
    have hRHS : ∑ q ∈ Q, ((1 : ℝ) / (q.1 : ℝ)) * ((1 : ℝ) / (q.2.1 : ℝ)) * ((1 : ℝ) / (q.2.2 : ℝ)) =
        (∑ a' ∈ Finset.Icc 1 R, (1 : ℝ) / (a' : ℝ)) ^ 2 *
          ∑ g ∈ k.divisors, (1 : ℝ) / (g : ℝ) := by
      rw [Finset.sum_product]
      simp_rw [Finset.sum_product, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    have hinj : ∑ p ∈ P, (Nat.gcd p.1 p.2 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ)) ≤
        ∑ q ∈ Q, ((1 : ℝ) / (q.1 : ℝ)) * ((1 : ℝ) / (q.2.1 : ℝ)) * ((1 : ℝ) / (q.2.2 : ℝ)) := by
      refine sum_le_sum_of_injOn (fun p => (Nat.gcd p.1 p.2, (p.1 / Nat.gcd p.1 p.2, p.2 / Nat.gcd p.1 p.2))) ?_ ?_ ?_ ?_
      · intro p hp _
        simp only [P, Q, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
          Nat.mem_divisors] at hp ⊢
        rcases hp with ⟨⟨⟨ha1, haR⟩, ⟨hb1, hbR⟩⟩, hgk⟩
        have hg_pos : 0 < Nat.gcd p.1 p.2 := Nat.gcd_pos_of_pos_left p.2 (by omega)
        have ha_div1 : 1 ≤ p.1 / Nat.gcd p.1 p.2 :=
          Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left p.1 p.2)) hg_pos
        have hb_div1 : 1 ≤ p.2 / Nat.gcd p.1 p.2 :=
          Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right p.1 p.2)) hg_pos
        exact ⟨⟨hgk, by omega⟩, ⟨⟨ha_div1, Nat.div_le_self p.1 _ |>.trans haR⟩,
          ⟨hb_div1, Nat.div_le_self p.2 _ |>.trans hbR⟩⟩⟩
      · intro p₁ hp₁ _ p₂ hp₂ _ heq
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨hg, ha', hb'⟩
        have h1a : Nat.gcd p₁.1 p₁.2 * (p₁.1 / Nat.gcd p₁.1 p₁.2) = p₁.1 :=
          Nat.mul_div_cancel' (Nat.gcd_dvd_left p₁.1 p₁.2)
        have h2a : Nat.gcd p₂.1 p₂.2 * (p₂.1 / Nat.gcd p₂.1 p₂.2) = p₂.1 :=
          Nat.mul_div_cancel' (Nat.gcd_dvd_left p₂.1 p₂.2)
        have h1b : Nat.gcd p₁.1 p₁.2 * (p₁.2 / Nat.gcd p₁.1 p₁.2) = p₁.2 :=
          Nat.mul_div_cancel' (Nat.gcd_dvd_right p₁.1 p₁.2)
        have h2b : Nat.gcd p₂.1 p₂.2 * (p₂.2 / Nat.gcd p₂.1 p₂.2) = p₂.2 :=
          Nat.mul_div_cancel' (Nat.gcd_dvd_right p₂.1 p₂.2)
        ext
        · rw [← h1a, ← h2a, ha', hg]
        · rw [← h1b, ← h2b, hb', hg]
      · intro q _
        positivity
      · intro p hp _
        simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
        have hg_pos : (0 : ℝ) < (Nat.gcd p.1 p.2 : ℝ) :=
          Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left p.2 (by omega))
        have ha_eq : (p.1 : ℝ) = (Nat.gcd p.1 p.2 : ℝ) * ((p.1 / Nat.gcd p.1 p.2 : ℕ) : ℝ) := by
          exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left p.1 p.2)).symm
        have hb_eq : (p.2 : ℝ) = (Nat.gcd p.1 p.2 : ℝ) * ((p.2 / Nat.gcd p.1 p.2 : ℕ) : ℝ) := by
          exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right p.1 p.2)).symm
        have ha'_ne : ((p.1 / Nat.gcd p.1 p.2 : ℕ) : ℝ) ≠ 0 := by
          have : 0 < p.1 / Nat.gcd p.1 p.2 :=
            Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left p.1 p.2))
              (Nat.gcd_pos_of_pos_left p.2 (by omega))
          positivity
        have hb'_ne : ((p.2 / Nat.gcd p.1 p.2 : ℕ) : ℝ) ≠ 0 := by
          have : 0 < p.2 / Nat.gcd p.1 p.2 :=
            Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right p.1 p.2))
              (Nat.gcd_pos_of_pos_left p.2 (by omega))
          positivity
        dsimp only
        rw [ha_eq, hb_eq]
        field_simp [hg_pos.ne', ha'_ne, hb'_ne]
        exact le_rfl
    rw [hLHS]
    refine hinj.trans ?_
    rw [hRHS]
    have hH_le : ∑ a' ∈ Finset.Icc 1 R, (1 : ℝ) / (a' : ℝ) ≤ Real.log (2 * (N : ℝ)) + 1 := by
      refine (harmonic_Icc_le_max R).trans ?_
      have hR_le : max (R : ℝ) 1 ≤ 2 * (N : ℝ) := by
        apply max_le
        · exact_mod_cast Nat.sqrt_le_self (2 * N)
        · have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          linarith
      have hmax_pos : (0 : ℝ) < max (R : ℝ) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      linarith [Real.log_le_log hmax_pos hR_le]
    have hH_nn : 0 ≤ ∑ a' ∈ Finset.Icc 1 R, (1 : ℝ) / (a' : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hg_nn : 0 ≤ ∑ g ∈ k.divisors, (1 : ℝ) / (g : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hH_nn hH_le 2) hg_nn
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  nlinarith

private lemma sum_inv_divisors_weighted_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, ((1 : ℝ) / (k : ℝ)) * ∑ g ∈ k.divisors, (1 : ℝ) / (g : ℝ) ≤
      2 * (Real.log (N : ℝ) + 1) := by
  have h1 : ∑ k ∈ Finset.Icc 1 N, ((1 : ℝ) / (k : ℝ)) * ∑ g ∈ k.divisors, (1 : ℝ) / (g : ℝ) =
      ∑ g ∈ Finset.Icc 1 N, ∑ r ∈ Finset.Icc 1 (N / g),
        ((1 : ℝ) / ((g * r : ℕ) : ℝ)) * ((1 : ℝ) / (g : ℝ)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij (fun p => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
    · intro ⟨k, g⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
      rcases hp with ⟨⟨hk1, hkN⟩, ⟨hg_dvd, hk0⟩⟩
      have hg1 : 1 ≤ g := Nat.pos_of_dvd_of_pos hg_dvd (by omega)
      have hgN : g ≤ N := le_trans (Nat.le_of_dvd (by omega) hg_dvd) hkN
      exact ⟨⟨hg1, hgN⟩, ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hg_dvd) hg1, Nat.div_le_div_right hkN⟩⟩
    · intro ⟨k₁, g₁⟩ hp₁ ⟨k₂, g₂⟩ hp₂ heq
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp₁ hp₂
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      rcases heq with ⟨hg, hdiv⟩
      subst hg
      have hk : k₁ = k₂ := by
        rw [← Nat.mul_div_cancel' hp₁.2.1, ← Nat.mul_div_cancel' hp₂.2.1, hdiv]
      subst hk
      rfl
    · intro ⟨g, r⟩ hp
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc] at hp
      rcases hp with ⟨⟨hg1, hgN⟩, ⟨hr1, hrN⟩⟩
      have hgr1 : 1 ≤ g * r := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega))
      have hgrN : g * r ≤ N := (Nat.mul_le_mul_left g hrN).trans (Nat.mul_div_le N g)
      refine ⟨⟨g * r, g⟩, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
        exact ⟨⟨hgr1, hgrN⟩, ⟨dvd_mul_right g r, by omega⟩⟩
      · simp [Nat.mul_div_cancel_left r (by omega : 0 < g)]
    · intro ⟨k, g⟩ hp
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hp
      dsimp only
      rw [Nat.mul_div_cancel' hp.2.1]
  rw [h1]
  calc ∑ g ∈ Finset.Icc 1 N, ∑ r ∈ Finset.Icc 1 (N / g),
          ((1 : ℝ) / ((g * r : ℕ) : ℝ)) * ((1 : ℝ) / (g : ℝ))
      = ∑ g ∈ Finset.Icc 1 N, ((1 : ℝ) / (g : ℝ) ^ 2) *
          ∑ r ∈ Finset.Icc 1 (N / g), (1 : ℝ) / (r : ℝ) := by
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Nat.cast_mul]; ring
    _ ≤ ∑ g ∈ Finset.Icc 1 N, ((1 : ℝ) / (g : ℝ) ^ 2) * (Real.log (N : ℝ) + 1) := by
        refine Finset.sum_le_sum fun g hg => ?_
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (harmonic_Icc_le_max (N / g)).trans ?_
        have hle : max ((N / g : ℕ) : ℝ) 1 ≤ (N : ℝ) := by
          apply max_le
          · exact_mod_cast Nat.div_le_self N g
          · exact_mod_cast hN
        have hpos : (0 : ℝ) < max ((N / g : ℕ) : ℝ) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
        linarith [Real.log_le_log hpos hle]
    _ = (∑ g ∈ Finset.Icc 1 N, (1 : ℝ) / (g : ℝ) ^ 2) * (Real.log (N : ℝ) + 1) := by
        rw [Finset.sum_mul]
    _ ≤ 2 * (Real.log (N : ℝ) + 1) := by
        have hlog_nn : 0 ≤ Real.log (N : ℝ) + 1 := by
          have := Real.log_nonneg (show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN)
          linarith
        exact mul_le_mul_of_nonneg_right (inv_sq_sum_le_two N) hlog_nn

private lemma shifted_divFn_sum_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, ((1 : ℝ) / (k : ℝ)) * ∑ m ∈ Finset.Icc 1 N, divFn m * divFn (m + k) ≤
      16 * (N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 3 := by
  have hlog_ge1 : 1 ≤ Real.log (2 * (N : ℝ)) + 1 := by
    have : (1 : ℝ) ≤ 2 * (N : ℝ) := by
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    linarith [Real.log_nonneg this]
  have hlogN_le : Real.log (N : ℝ) + 1 ≤ Real.log (2 * (N : ℝ)) + 1 := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    linarith [Real.log_le_log hN_pos (show (N : ℝ) ≤ 2 * (N : ℝ) by linarith)]
  calc ∑ k ∈ Finset.Icc 1 N, ((1 : ℝ) / (k : ℝ)) * ∑ m ∈ Finset.Icc 1 N, divFn m * divFn (m + k)
      ≤ ∑ k ∈ Finset.Icc 1 N, ((1 : ℝ) / (k : ℝ)) *
          (8 * (N : ℝ) + 4 * (N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 *
            ∑ g ∈ k.divisors, (1 : ℝ) / (g : ℝ)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' := Finset.mem_Icc.mp hk
        exact mul_le_mul_of_nonneg_left (shifted_divFn_fixed_k_le hN hk'.1 hk'.2) (by positivity)
    _ = 8 * (N : ℝ) * (∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ)) +
        4 * (N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 *
          (∑ k ∈ Finset.Icc 1 N, ((1 : ℝ) / (k : ℝ)) * ∑ g ∈ k.divisors, (1 : ℝ) / (g : ℝ)) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
    _ ≤ 8 * (N : ℝ) * (Real.log (N : ℝ) + 1) +
        4 * (N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (2 * (Real.log (N : ℝ) + 1)) := by
        gcongr
        · exact harmonic_Icc_le N hN
        · exact sum_inv_divisors_weighted_le hN
    _ ≤ 16 * (N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 3 := by
        have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
        set L := Real.log (2 * (N : ℝ)) + 1
        have hL_ge1 : 1 ≤ L := hlog_ge1
        have hL_sq : 1 ≤ L ^ 2 := by nlinarith
        have hL_le3 : L ≤ L ^ 3 := by nlinarith
        have hA : 8 * (N : ℝ) * (Real.log (N : ℝ) + 1) ≤ 8 * (N : ℝ) * L ^ 3 := by
          have h1 : Real.log (N : ℝ) + 1 ≤ L ^ 3 := hlogN_le.trans hL_le3
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
        have hB : 4 * (N : ℝ) * L ^ 2 * (2 * (Real.log (N : ℝ) + 1)) ≤ 8 * (N : ℝ) * L ^ 3 := by
          have h1 : 8 * (N : ℝ) * L ^ 2 * (Real.log (N : ℝ) + 1) ≤ 8 * (N : ℝ) * L ^ 2 * L :=
            mul_le_mul_of_nonneg_left hlogN_le (by positivity)
          linarith [show 4 * (N : ℝ) * L ^ 2 * (2 * (Real.log (N : ℝ) + 1)) =
            8 * (N : ℝ) * L ^ 2 * (Real.log (N : ℝ) + 1) by ring,
            show 8 * (N : ℝ) * L ^ 2 * L = 8 * (N : ℝ) * L ^ 3 by ring]
        linarith


/- ### Section 2: Definitions and the Gaussian kernel -/

noncomputable def V (y : ℝ) : ℝ :=
  (1 / (2 * Real.sqrt Real.pi)) * ∫ u in Set.Ioi (0:ℝ), Real.exp (-(Real.log y + u) ^ 2 / 4)
noncomputable def W (y : ℝ) : ℝ := (if y ≤ 1 then 1 else 0) - V y
noncomputable def a (n : ℕ) (t : ℝ) : ℂ :=
  ((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) * (n : ℂ) ^ (-(1/2 : ℂ) - Complex.I * t)
noncomputable def E (t : ℝ) : ℂ := ∑' n : ℕ, (W (2 * Real.pi * n / t) : ℂ) * a n t

/-- Gaussian probability density `e^{-x²/4}/(2√π)`. -/
private noncomputable def phi (x : ℝ) : ℝ := Real.exp (-x ^ 2 / 4) / (2 * Real.sqrt Real.pi)

private lemma sqrt_pi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos

private lemma phi_nonneg (x : ℝ) : 0 ≤ phi x := by
  have := sqrt_pi_pos
  unfold phi; positivity

private lemma continuous_phi : Continuous phi := by unfold phi; fun_prop

private lemma integrable_gauss4 : Integrable (fun x : ℝ => Real.exp (-x ^ 2 / 4)) := by
  have h := integrable_exp_neg_mul_sq (b := (1/4 : ℝ)) (by norm_num)
  exact h.congr (Eventually.of_forall fun x => congrArg Real.exp (by ring))

private lemma integral_gauss4 : ∫ x : ℝ, Real.exp (-x ^ 2 / 4) = 2 * Real.sqrt Real.pi := by
  have h := integral_gaussian (1/4 : ℝ)
  have h1 : (fun x : ℝ => Real.exp (-x ^ 2 / 4)) = fun x => Real.exp (-(1/4) * x ^ 2) := by
    funext x; congr 1; ring
  rw [h1, h, show Real.pi / (1/4) = 2 ^ 2 * Real.pi by ring, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]

private lemma integrable_phi : Integrable phi := by
  unfold phi; exact integrable_gauss4.div_const _

private lemma integral_phi : ∫ x, phi x = 1 := by
  have := sqrt_pi_pos
  unfold phi; rw [integral_div, integral_gauss4]; field_simp

private lemma integral_Ioi_shift (g : ℝ → ℝ) (s : ℝ) :
    ∫ u in Set.Ioi (0:ℝ), g (s + u) = ∫ x in Set.Ioi s, g x := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_right_eq_self (μ := volume) (fun x => (Set.Ioi s).indicator g x) s]
  congr 1; funext u
  by_cases hu : 0 < u
  · rw [Set.indicator_of_mem (show u ∈ Set.Ioi (0:ℝ) from hu),
      Set.indicator_of_mem (show u + s ∈ Set.Ioi s by simp [hu]), add_comm]
  · rw [Set.indicator_of_notMem (show u ∉ Set.Ioi (0:ℝ) from hu),
      Set.indicator_of_notMem (show u + s ∉ Set.Ioi s by simpa using hu)]

private lemma V_eq (y : ℝ) : V y = ∫ x in Set.Ioi (Real.log y), phi x := by
  unfold V phi
  have h := integral_Ioi_shift (fun x => Real.exp (-x ^ 2 / 4)) (Real.log y)
  rw [integral_div, h]
  ring

private lemma V_nonneg (y : ℝ) : 0 ≤ V y := by
  rw [V_eq]; exact setIntegral_nonneg measurableSet_Ioi (fun x _ => phi_nonneg x)

private lemma V_le_one (y : ℝ) : V y ≤ 1 := by
  rw [V_eq, ← integral_phi]
  exact setIntegral_le_integral integrable_phi (Eventually.of_forall phi_nonneg)

private lemma abs_W_le_one (y : ℝ) : |W y| ≤ 1 := by
  unfold W; have h0 := V_nonneg y; have h1 := V_le_one y
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

/-- Gaussian tail bound `V(y) ≤ e^{-(log y)²/4}` for `y ≥ 1`. -/
private lemma V_le_exp {y : ℝ} (hy : 1 ≤ y) : V y ≤ Real.exp (-(Real.log y) ^ 2 / 4) := by
  unfold V
  have hA0 : 0 ≤ Real.log y := Real.log_nonneg hy
  have hmono : ∫ u in Set.Ioi (0:ℝ), Real.exp (-(Real.log y + u) ^ 2 / 4) ≤
      ∫ u in Set.Ioi (0:ℝ), Real.exp (-(Real.log y) ^ 2 / 4) * Real.exp (-u ^ 2 / 4) := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun u => (Real.exp_pos _).le)
      (integrable_gauss4.integrableOn.const_mul _) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu => ?_)
    show Real.exp _ ≤ Real.exp _ * Real.exp _
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have hu' : 0 < u := hu
    nlinarith [mul_nonneg hA0 hu'.le]
  have hI : ∫ u in Set.Ioi (0:ℝ), Real.exp (-u ^ 2 / 4) ≤ 2 * Real.sqrt Real.pi := by
    rw [← integral_gauss4]
    exact setIntegral_le_integral integrable_gauss4
      (Eventually.of_forall fun u => (Real.exp_pos _).le)
  rw [integral_const_mul] at hmono
  have hpos := sqrt_pi_pos
  calc 1 / (2 * Real.sqrt Real.pi) * ∫ u in Set.Ioi (0:ℝ), Real.exp (-(Real.log y + u) ^ 2 / 4)
      ≤ 1 / (2 * Real.sqrt Real.pi) *
          (Real.exp (-(Real.log y) ^ 2 / 4) * (2 * Real.sqrt Real.pi)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hmono.trans (mul_le_mul_of_nonneg_left hI (Real.exp_pos _).le)
    _ = Real.exp (-(Real.log y) ^ 2 / 4) := by field_simp

private lemma V_le_inv_cube {y : ℝ} (hy : Real.exp 12 ≤ y) : V y ≤ 1 / y ^ 3 := by
  have hy0 : 0 < y := lt_of_lt_of_le (Real.exp_pos _) hy
  have hy1 : 1 ≤ y := (Real.one_le_exp (by norm_num)).trans hy
  refine (V_le_exp hy1).trans ?_
  have hA : 12 ≤ Real.log y := (Real.le_log_iff_exp_le hy0).2 hy
  have h1 : Real.exp (-(Real.log y) ^ 2 / 4) ≤ Real.exp (-(3 * Real.log y)) :=
    Real.exp_le_exp.2 (by nlinarith)
  have h2 : Real.exp (-(3 * Real.log y)) = 1 / y ^ 3 := by
    rw [Real.exp_neg, show (3 * Real.log y) = ((3:ℕ):ℝ) * Real.log y by norm_num,
      Real.exp_nat_mul, Real.exp_log hy0, one_div]
  linarith

private lemma antitone_tail : Antitone (fun s : ℝ => ∫ x in Set.Ioi s, phi x) := by
  intro s s' hss'
  exact setIntegral_mono_set integrable_phi.integrableOn
    (Eventually.of_forall fun x => phi_nonneg x) (Set.Ioi_subset_Ioi hss').eventuallyLE

private lemma measurable_V : Measurable V := by
  have : V = (fun s : ℝ => ∫ x in Set.Ioi s, phi x) ∘ Real.log := by funext y; exact V_eq y
  rw [this]; exact antitone_tail.measurable.comp Real.measurable_log

private lemma measurable_W : Measurable W := by
  unfold W
  exact (Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
    measurable_const).sub measurable_V

/-- The `n`-th coefficient of the representation `W(2πn/t) = ∫ φ(x) cc n x t dx`. -/
private noncomputable def cc (n : ℕ) (x t : ℝ) : ℝ :=
  (if 2 * Real.pi * n ≤ t then 1 else 0) - (if 2 * Real.pi * n * Real.exp (-x) ≤ t then 1 else 0)

private lemma abs_cc_le (n : ℕ) (x t : ℝ) : |cc n x t| ≤ 1 := by
  unfold cc; split_ifs <;> norm_num

private lemma measurable_cc_joint (n : ℕ) : Measurable (fun p : ℝ × ℝ => cc n p.2 p.1) := by
  unfold cc
  refine Measurable.sub ?_ ?_
  · exact Measurable.ite (measurableSet_le measurable_const measurable_fst) measurable_const
      measurable_const
  · exact Measurable.ite (measurableSet_le
      (by fun_prop : Continuous fun p : ℝ × ℝ => 2 * Real.pi * n * Real.exp (-p.2)).measurable
      measurable_fst) measurable_const measurable_const

private lemma measurable_cc (n : ℕ) (t : ℝ) : Measurable (fun x => cc n x t) :=
  (measurable_cc_joint n).comp (measurable_const.prodMk measurable_id)

private lemma integrable_phi_cc (n : ℕ) (t : ℝ) : Integrable (fun x => phi x * cc n x t) := by
  refine integrable_phi.mono' ?_ (Eventually.of_forall fun x => ?_)
  · exact (continuous_phi.measurable.mul (measurable_cc n t)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (phi_nonneg x)]
    exact mul_le_of_le_one_right (phi_nonneg x) (abs_cc_le n x t)

private lemma integral_phi_cc {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    ∫ x, phi x * cc n x t = W (2 * Real.pi * n / t) := by
  have hn0 : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hy : 0 < 2 * Real.pi * n / t := by positivity
  obtain ⟨s, hs⟩ : ∃ s, s = Real.log (2 * Real.pi * n / t) := ⟨_, rfl⟩
  have hiff : ∀ x, (2 * Real.pi * n * Real.exp (-x) ≤ t ↔ s ≤ x) := by
    intro x
    rw [hs, Real.log_le_iff_le_exp hy, div_le_iff₀ ht, Real.exp_neg, ← div_eq_mul_inv,
      div_le_iff₀ (Real.exp_pos x), mul_comm t]
  have hfun : (fun x => phi x * cc n x t) =
      fun x => (if 2 * Real.pi * n ≤ t then 1 else 0) * phi x - (Set.Ici s).indicator phi x := by
    funext x
    unfold cc
    by_cases hx : s ≤ x
    · rw [Set.indicator_of_mem (show x ∈ Set.Ici s from hx), if_pos ((hiff x).2 hx)]; ring
    · rw [Set.indicator_of_notMem (show x ∉ Set.Ici s from hx),
        if_neg (fun h => hx ((hiff x).1 h))]; ring
  rw [hfun, integral_sub (integrable_phi.const_mul _) (integrable_phi.indicator measurableSet_Ici),
    integral_const_mul, integral_phi, integral_indicator measurableSet_Ici,
    integral_Ici_eq_integral_Ioi, hs, ← V_eq]
  unfold W
  by_cases h : 2 * Real.pi * n ≤ t
  · rw [if_pos h, if_pos ((div_le_one ht).2 h)]; ring
  · rw [if_neg h, if_neg (fun h' => h ((div_le_one ht).1 h'))]; ring

/- ### Section 3: the Dirichlet coefficients `a n t` (identities from `dirTerm` in the source) -/

private lemma a_zero (t : ℝ) : a 0 t = 0 := by simp [a]

private lemma a_eq_exp {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    a n t = ((divFn n / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ((Real.log (n : ℝ) * t : ℝ) : ℂ)) := by
  unfold a
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlogn : Complex.log (n : ℂ) = ((Real.log (n : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log hn_pos.le]
  rw [Complex.cpow_def_of_ne_zero hn_ne, hlogn]
  have hexp_arg : ((Real.log (n : ℝ) : ℝ) : ℂ) * (-(1 / 2 : ℂ) - Complex.I * (t : ℂ)) =
      (((-(1 / 2 : ℝ) * Real.log (n : ℝ) : ℝ) : ℂ) +
        (-Complex.I * ((Real.log (n : ℝ) * t : ℝ) : ℂ))) := by
    push_cast; ring
  rw [hexp_arg, Complex.exp_add, ← Complex.ofReal_exp]
  have hsqrt : Real.exp (-(1 / 2 : ℝ) * Real.log (n : ℝ)) = (Real.sqrt (n : ℝ))⁻¹ := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hn_pos, ← Real.exp_neg]
    congr 1; ring
  rw [hsqrt]
  push_cast
  ring

private lemma continuous_a (n : ℕ) : Continuous (a n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : a 0 = fun _ => 0 := funext a_zero
    rw [this]; exact continuous_const
  · rw [show a n = _ from funext (a_eq_exp hn)]; fun_prop

private lemma norm_a_le (n : ℕ) (t : ℝ) : ‖a n t‖ ≤ divFn n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [a_zero]
  · rw [a_eq_exp hn, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1' : ∀ r : ℝ, ‖Complex.exp (-Complex.I * (r : ℂ))‖ = 1 := fun r => by
      rw [Complex.norm_exp]; simp
    have h1 : ‖Complex.exp (-Complex.I * ((Real.log (n : ℝ) * t : ℝ) : ℂ))‖ = 1 := h1' _
    rw [h1, mul_one, abs_of_nonneg (by positivity)]
    have hs : 1 ≤ Real.sqrt (n:ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hn)
    exact div_le_self (divFn_nonneg n) hs

private lemma divFn_le_self (n : ℕ) : divFn n ≤ n := by
  rw [divFn_eq_card_divisors]; exact_mod_cast Nat.card_divisors_le_self n

private lemma a_mul_star {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (t : ℝ) :
    a m t * star (a n t) =
      ((divFn m * divFn n / Real.sqrt ((m * n : ℕ) : ℝ) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((Real.log (n : ℝ) - Real.log (m : ℝ)) * t : ℝ) : ℂ)) := by
  rw [a_eq_exp hm, a_eq_exp hn, star_mul', Complex.star_def, Complex.conj_ofReal,
    ← Complex.exp_conj]
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
  have hexp : Complex.exp (-Complex.I * ((Real.log (m : ℝ) * t : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((Real.log (n : ℝ) * t : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (((Real.log (n : ℝ) - Real.log (m : ℝ)) * t : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  rw [show ((divFn m / Real.sqrt (m : ℝ) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ((Real.log (m : ℝ) * t : ℝ) : ℂ)) *
      (((divFn n / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((Real.log (n : ℝ) * t : ℝ) : ℂ))) =
      (((divFn m / Real.sqrt (m : ℝ)) * (divFn n / Real.sqrt (n : ℝ)) : ℝ) : ℂ) *
        (Complex.exp (-Complex.I * ((Real.log (m : ℝ) * t : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((Real.log (n : ℝ) * t : ℝ) : ℂ))) by push_cast; ring]
  rw [hexp, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg m)]
  congr 1; push_cast; ring

private lemma a_mul_a {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (t : ℝ) :
    a m t * a n t =
      ((divFn m * divFn n / Real.sqrt ((m * n : ℕ) : ℝ) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((Real.log ((m * n : ℕ) : ℝ) * t : ℝ) : ℂ)) := by
  rw [a_eq_exp hm, a_eq_exp hn]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp : Complex.exp (-Complex.I * ((Real.log (m : ℝ) * t : ℝ) : ℂ)) *
      Complex.exp (-Complex.I * ((Real.log (n : ℝ) * t : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * ((Real.log ((m * n : ℕ) : ℝ) * t : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, Nat.cast_mul, Real.log_mul hm_pos.ne' hn_pos.ne']
    congr 1; push_cast; ring
  rw [show ((divFn m / Real.sqrt (m : ℝ) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ((Real.log (m : ℝ) * t : ℝ) : ℂ)) *
      (((divFn n / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((Real.log (n : ℝ) * t : ℝ) : ℂ))) =
      (((divFn m / Real.sqrt (m : ℝ)) * (divFn n / Real.sqrt (n : ℝ)) : ℝ) : ℂ) *
        (Complex.exp (-Complex.I * ((Real.log (m : ℝ) * t : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * ((Real.log (n : ℝ) * t : ℝ) : ℂ))) by push_cast; ring]
  rw [hexp, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg m)]
  congr 1; push_cast; ring

private lemma a_diag_re {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    (a n t * star (a n t)).re = divFn n ^ 2 / (n : ℝ) := by
  rw [a_mul_star hn hn t]
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  simp only [sub_self, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
    Complex.ofReal_re]
  rw [Nat.cast_mul, Real.sqrt_mul_self hn_nn, sq]
private lemma intervalIntegrable_finsetSum' {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → ℝ → E) {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [intervalIntegrable_const]
  | insert i s hi ih =>
    have hsum_eq : (fun t => ∑ j ∈ insert i s, f j t) = fun t => f i t + ∑ j ∈ s, f j t := by
      ext t; exact Finset.sum_insert hi
    rw [hsum_eq]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))


/- ### Section 4: Off-diagonal and diagonal divisor sums -/

/-- The off-diagonal pair weight `d(m)d(n)/√(mn) · 2/|log(n/m)|`. -/
private noncomputable def Xmn (m n : ℕ) : ℝ :=
  divFn m * divFn n / Real.sqrt ((m * n : ℕ) : ℝ) * (2 / |Real.log (n : ℝ) - Real.log (m : ℝ)|)

private lemma Xmn_symm (m n : ℕ) : Xmn m n = Xmn n m := by
  unfold Xmn; rw [abs_sub_comm, Nat.mul_comm, mul_comm (divFn m)]

/-- Pair bound, extracted from `offDiag_sum_bound` in the source file. -/
private lemma Xmn_pair {m n : ℕ} (hm1 : 1 ≤ m) (hlt : m < n) :
    Xmn m n ≤
      (if 2 * m ≤ n then 4 * (divFn m / Real.sqrt (m : ℝ)) * (divFn n / Real.sqrt (n : ℝ)) else 0) +
      (if n < 2 * m then 4 * divFn m * divFn n / ((n - m : ℕ) : ℝ) else 0) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) - Real.log (m : ℝ) :=
    sub_pos.mpr (Real.log_lt_log hm_pos (by exact_mod_cast hlt))
  unfold Xmn
  rw [abs_of_pos hlog_pos]
  by_cases h2m : 2 * m ≤ n
  · simp only [if_pos h2m, if_neg (by omega : ¬ n < 2 * m), add_zero]
    have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) - Real.log (m : ℝ) := by
      rw [← Real.log_div hn_pos.ne' hm_pos.ne']
      have h1 : (2 : ℝ) ≤ (n : ℝ) / (m : ℝ) := by
        rw [le_div_iff₀ hm_pos]; exact_mod_cast h2m
      linarith [Real.log_le_log two_pos h1, Real.log_two_gt_d9]
    have hfrac : 2 / (Real.log (n : ℝ) - Real.log (m : ℝ)) ≤ 4 := by
      rw [div_le_iff₀ hlog_pos]; linarith
    rw [Nat.cast_mul, Real.sqrt_mul hm_pos.le]
    calc (divFn m * divFn n / (Real.sqrt (m : ℝ) * Real.sqrt (n : ℝ))) *
          (2 / (Real.log (n : ℝ) - Real.log (m : ℝ)))
        ≤ (divFn m * divFn n / (Real.sqrt (m : ℝ) * Real.sqrt (n : ℝ))) * 4 :=
          mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = 4 * (divFn m / Real.sqrt (m : ℝ)) * (divFn n / Real.sqrt (n : ℝ)) := by ring
  · have hlt2m : n < 2 * m := by omega
    simp only [if_neg h2m, if_pos hlt2m, zero_add]
    set k : ℕ := n - m
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hkm : k < m := by omega
    have hn_eq : (n : ℝ) = (m : ℝ) + (k : ℝ) := by
      have : n = m + k := by omega
      exact_mod_cast this
    have hlog_ge : (k : ℝ) / (2 * (m : ℝ)) ≤ Real.log (n : ℝ) - Real.log (m : ℝ) := by
      rw [← Real.log_div hn_pos.ne' hm_pos.ne', hn_eq, add_div, div_self hm_pos.ne']
      set x : ℝ := (k : ℝ) / (m : ℝ)
      have hx_le1 : x ≤ 1 := by dsimp [x]; rw [div_le_one hm_pos]; exact_mod_cast hkm.le
      have hx_nn : 0 ≤ x := by positivity
      have hexp : 1 / (1 + x) ≤ Real.exp (-(x / (1 + x))) := by
        have h := Real.add_one_le_exp (-(x / (1 + x)))
        have heq : -(x / (1 + x)) + 1 = 1 / (1 + x) := by
          field_simp [show (1 + x) ≠ 0 by linarith]; ring
        linarith
      have hlog := Real.log_le_log (by positivity : 0 < 1 / (1 + x)) hexp
      rw [Real.log_div one_ne_zero (by linarith : 1 + x ≠ 0), Real.log_one, zero_sub,
        Real.log_exp] at hlog
      have h2 : x / 2 ≤ x / (1 + x) := by
        rw [div_le_div_iff₀ two_pos (by linarith : 0 < 1 + x)]; nlinarith
      dsimp [x] at h2 ⊢
      linarith [show (k : ℝ) / (m : ℝ) / 2 = (k : ℝ) / (2 * (m : ℝ)) by ring]
    have hfrac : 2 / (Real.log (n : ℝ) - Real.log (m : ℝ)) ≤ 4 * (m : ℝ) / (k : ℝ) := by
      calc 2 / (Real.log (n : ℝ) - Real.log (m : ℝ))
          ≤ 2 / ((k : ℝ) / (2 * (m : ℝ))) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hlog_ge
        _ = 4 * (m : ℝ) / (k : ℝ) := by field_simp [hk_pos.ne', hm_pos.ne']; ring
    have hsqrt_ge : (m : ℝ) ≤ Real.sqrt ((m * n : ℕ) : ℝ) := by
      rw [Real.le_sqrt hm_pos.le (by positivity)]
      have : m * m ≤ m * n := Nat.mul_le_mul_left m hlt.le
      rw [sq]; exact_mod_cast this
    calc (divFn m * divFn n / Real.sqrt ((m * n : ℕ) : ℝ)) *
          (2 / (Real.log (n : ℝ) - Real.log (m : ℝ)))
        ≤ (divFn m * divFn n / (m : ℝ)) * (4 * (m : ℝ) / (k : ℝ)) := by
          refine mul_le_mul ?_ hfrac (by positivity) (by positivity)
          exact div_le_div_of_nonneg_left (mul_nonneg (divFn_nonneg m) (divFn_nonneg n))
            hm_pos hsqrt_ge
      _ = 4 * divFn m * divFn n / (k : ℝ) := by field_simp [hm_pos.ne', hk_pos.ne']

private lemma offDiag_comb {M : ℕ} (hM : 1 ≤ M) :
    ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 M, (if m ≠ n then Xmn m n else 0) ≤
      160 * (M : ℝ) * (Real.log (2 * (M : ℝ)) + 1) ^ 3 := by
  have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hsplit : ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 M, (if m ≠ n then Xmn m n else 0) =
      (∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 M, if m < n then Xmn m n else 0) +
      (∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 M, if n < m then Xmn m n else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · simp [hlt, hlt.ne, hlt.not_gt]
    · simp
    · simp [hgt, hgt.ne', hgt.not_gt]
  have hswap : (∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 M, if n < m then Xmn m n else 0) =
      ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 M, if m < n then Xmn m n else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    rw [Xmn_symm]
  have hsum_le : ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 M,
        (if m < n then
          Xmn m n
        else 0) ≤
      (4 * (∑ n ∈ Finset.Icc 1 M, divFn n / Real.sqrt (n : ℝ)) ^ 2) +
      (4 * ∑ k ∈ Finset.Icc 1 M, ((1 : ℝ) / (k : ℝ)) * ∑ m ∈ Finset.Icc 1 M, divFn m * divFn (m + k)) := by
    have hstep1 : ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 M,
          (if m < n then
            Xmn m n
          else 0) ≤
        (∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 M,
          4 * (divFn m / Real.sqrt (m : ℝ)) * (divFn n / Real.sqrt (n : ℝ))) +
        (∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 M,
          if m < n ∧ n < 2 * m then 4 * divFn m * divFn n / ((n - m : ℕ) : ℝ) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun m hm => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun n hn => ?_
      by_cases hlt : m < n
      · rw [if_pos hlt]
        refine (Xmn_pair (Finset.mem_Icc.mp hm).1 hlt).trans ?_
        apply add_le_add
        · split_ifs
          · exact le_rfl
          · positivity
        · by_cases h2 : n < 2 * m
          · simp [hlt, h2]
          · simp [hlt, h2]
      · rw [if_neg hlt]
        have hnot : ¬ (m < n ∧ n < 2 * m) := fun h => hlt h.1
        rw [if_neg hnot, add_zero]
        positivity
    refine hstep1.trans (add_le_add ?_ ?_)
    · have heq : ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 M,
          4 * (divFn m / Real.sqrt (m : ℝ)) * (divFn n / Real.sqrt (n : ℝ)) =
          4 * (∑ n ∈ Finset.Icc 1 M, divFn n / Real.sqrt (n : ℝ)) ^ 2 := by
        simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
        ring
      exact le_of_eq heq
    · -- Reindex (m, n) with m < n < 2m to (k, m) with k = n - m ∈ Icc 1 N
      rw [← Finset.sum_product']
      have hRHS : 4 * ∑ k ∈ Finset.Icc 1 M, ((1 : ℝ) / (k : ℝ)) *
            ∑ m ∈ Finset.Icc 1 M, divFn m * divFn (m + k) =
          ∑ p ∈ (Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M),
            4 * divFn p.2 * divFn (p.2 + p.1) / (p.1 : ℝ) := by
        rw [Finset.sum_product, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by ring
      rw [hRHS]
      refine sum_le_sum_of_injOn (fun p => (p.2 - p.1, p.1)) ?_ ?_ ?_ ?_
      · intro p hp hne
        simp only [Finset.mem_product, Finset.mem_Icc] at hp ⊢
        have hcond : p.1 < p.2 ∧ p.2 < 2 * p.1 := by
          by_contra hc; simp [hc] at hne
        exact ⟨⟨by omega, by omega⟩, hp.1⟩
      · intro p₁ _ hne₁ p₂ _ hne₂ heq
        have hc₁ : p₁.1 < p₁.2 ∧ p₁.2 < 2 * p₁.1 := by
          by_contra hc; simp [hc] at hne₁
        have hc₂ : p₂.1 < p₂.2 ∧ p₂.2 < 2 * p₂.1 := by
          by_contra hc; simp [hc] at hne₂
        simp only [Prod.mk.injEq] at heq
        ext <;> omega
      · intro p _
        positivity
      · intro p _ hne
        have hc : p.1 < p.2 ∧ p.2 < 2 * p.1 := by
          by_contra hc; simp [hc] at hne
        rw [if_pos hc]
        dsimp only
        rw [Nat.add_sub_of_le hc.1.le]
  have hlog_ge1 : 1 ≤ Real.log (2 * (M : ℝ)) + 1 := by
    have : (1 : ℝ) ≤ 2 * (M : ℝ) := by
      have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      linarith
    linarith [Real.log_nonneg this]
  have hlogN_le : Real.log (M : ℝ) + 1 ≤ Real.log (2 * (M : ℝ)) + 1 := by
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    linarith [Real.log_le_log hM_pos (show (M : ℝ) ≤ 2 * (M : ℝ) by linarith)]
  have hb1 : (∑ n ∈ Finset.Icc 1 M, divFn n / Real.sqrt (n : ℝ)) ^ 2 ≤
      4 * (M : ℝ) * (Real.log (2 * (M : ℝ)) + 1) ^ 2 := by
    have h1 := sum_divFn_div_sqrt_le hM
    have hnn : 0 ≤ ∑ n ∈ Finset.Icc 1 M, divFn n / Real.sqrt (n : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have h2 : ∑ n ∈ Finset.Icc 1 M, divFn n / Real.sqrt (n : ℝ) ≤
        2 * Real.sqrt (M : ℝ) * (Real.log (2 * (M : ℝ)) + 1) := by
      refine h1.trans (mul_le_mul_of_nonneg_left hlogN_le (by positivity))
    calc (∑ n ∈ Finset.Icc 1 M, divFn n / Real.sqrt (n : ℝ)) ^ 2
        ≤ (2 * Real.sqrt (M : ℝ) * (Real.log (2 * (M : ℝ)) + 1)) ^ 2 :=
          pow_le_pow_left₀ hnn h2 2
      _ = 4 * (Real.sqrt (M : ℝ) ^ 2) * (Real.log (2 * (M : ℝ)) + 1) ^ 2 := by ring
      _ = 4 * (M : ℝ) * (Real.log (2 * (M : ℝ)) + 1) ^ 2 := by rw [Real.sq_sqrt hM_nn]
  have hb2 := shifted_divFn_sum_le hM
  have hL2 : (M : ℝ) * (Real.log (2 * (M : ℝ)) + 1) ^ 2 ≤
      (M : ℝ) * (Real.log (2 * (M : ℝ)) + 1) ^ 3 := by
    apply mul_le_mul_of_nonneg_left _ hM_nn
    nlinarith [mul_nonneg (sq_nonneg (Real.log (2 * (M : ℝ)) + 1)) (sub_nonneg.2 hlog_ge1)]
  rw [hsplit, hswap]
  linarith [hsum_le, hb1, hb2]

private lemma divFn_mul_le (m n : ℕ) : divFn (m * n) ≤ divFn m * divFn n := by
  rw [divFn_eq_card_divisors, divFn_eq_card_divisors, divFn_eq_card_divisors, Nat.divisors_mul]
  exact_mod_cast Finset.card_mul_le

private lemma sum_divFn_div_le {M : ℕ} (hM : 1 ≤ M) :
    ∑ n ∈ Finset.Icc 1 M, divFn n / (n : ℝ) ≤ (Real.log M + 1) ^ 2 := by
  have hlogM : 0 ≤ Real.log (M : ℝ) + 1 := by
    have := Real.log_nonneg (show (1:ℝ) ≤ M by exact_mod_cast hM); linarith
  have h := sum_divFn_eq_double_sum (N := M) (fun n => 1 / (n : ℝ))
  have hrw : ∑ n ∈ Finset.Icc 1 M, divFn n / (n : ℝ) =
      ∑ n ∈ Finset.Icc 1 M, divFn n * (1 / (n : ℝ)) := by
    refine Finset.sum_congr rfl fun n _ => by ring
  rw [hrw, h]
  calc ∑ a ∈ Finset.Icc 1 M, ∑ b ∈ Finset.Icc 1 (M / a), 1 / ((a * b : ℕ) : ℝ)
      = ∑ a ∈ Finset.Icc 1 M, (1 / (a : ℝ)) * ∑ b ∈ Finset.Icc 1 (M / a), 1 / (b : ℝ) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
        push_cast; rw [one_div_mul_one_div]
    _ ≤ ∑ a ∈ Finset.Icc 1 M, (1 / (a : ℝ)) * (Real.log M + 1) := by
        refine Finset.sum_le_sum fun a ha => ?_
        have ha1 := (Finset.mem_Icc.mp ha)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hMa : 1 ≤ M / a := (Nat.one_le_div_iff (by omega)).2 ha1.2
        refine (harmonic_Icc_le _ hMa).trans ?_
        have : Real.log ((M / a : ℕ) : ℝ) ≤ Real.log M :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < M / a))
            (by exact_mod_cast Nat.div_le_self M a)
        linarith
    _ = (∑ a ∈ Finset.Icc 1 M, 1 / (a : ℝ)) * (Real.log M + 1) := by rw [Finset.sum_mul]
    _ ≤ (Real.log M + 1) * (Real.log M + 1) :=
        mul_le_mul_of_nonneg_right (harmonic_Icc_le M hM) hlogM
    _ = (Real.log M + 1) ^ 2 := by ring

/-- `Σ_{n ≤ M} d(n)² ≤ M (log M + 1)³`. -/
private lemma sum_divFn_sq_le {M : ℕ} (hM : 1 ≤ M) :
    ∑ n ∈ Finset.Icc 1 M, divFn n ^ 2 ≤ (M : ℝ) * (Real.log M + 1) ^ 3 := by
  have hlogM : 0 ≤ Real.log (M:ℝ) := Real.log_nonneg (by exact_mod_cast hM)
  have h := sum_divFn_eq_double_sum (N := M) (fun n => divFn n)
  have hrw : ∑ n ∈ Finset.Icc 1 M, divFn n ^ 2 = ∑ n ∈ Finset.Icc 1 M, divFn n * divFn n := by
    refine Finset.sum_congr rfl fun n _ => by ring
  rw [hrw, h]
  calc ∑ a ∈ Finset.Icc 1 M, ∑ b ∈ Finset.Icc 1 (M / a), divFn (a * b)
      ≤ ∑ a ∈ Finset.Icc 1 M, ∑ b ∈ Finset.Icc 1 (M / a), divFn a * divFn b :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => divFn_mul_le a b
    _ = ∑ a ∈ Finset.Icc 1 M, divFn a * ∑ b ∈ Finset.Icc 1 (M / a), divFn b := by
        refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ a ∈ Finset.Icc 1 M, divFn a * ((M : ℝ) / a * (Real.log M + 1)) := by
        refine Finset.sum_le_sum fun a ha => ?_
        have ha1 := Finset.mem_Icc.mp ha
        apply mul_le_mul_of_nonneg_left _ (divFn_nonneg a)
        have hMa : 1 ≤ M / a := (Nat.one_le_div_iff (by omega)).2 ha1.2
        refine (sum_divFn_le hMa).trans ?_
        have h1 : ((M / a : ℕ) : ℝ) ≤ (M : ℝ) / a := Nat.cast_div_le
        have h2 : Real.log ((M / a : ℕ) : ℝ) ≤ Real.log M :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < M / a))
            (by exact_mod_cast Nat.div_le_self M a)
        have h3 : 0 ≤ Real.log ((M / a : ℕ) : ℝ) + 1 := by
          have := Real.log_nonneg (show (1:ℝ) ≤ ((M / a : ℕ):ℝ) by exact_mod_cast hMa); linarith
        calc ((M / a : ℕ) : ℝ) * (Real.log ((M / a : ℕ) : ℝ) + 1)
            ≤ (M : ℝ) / a * (Real.log ((M / a : ℕ) : ℝ) + 1) := mul_le_mul_of_nonneg_right h1 h3
          _ ≤ (M : ℝ) / a * (Real.log M + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (M : ℝ) * (Real.log M + 1) * ∑ a ∈ Finset.Icc 1 M, divFn a / a := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
    _ ≤ (M : ℝ) * (Real.log M + 1) * (Real.log M + 1) ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_divFn_div_le hM) (by positivity)
    _ = (M : ℝ) * (Real.log M + 1) ^ 3 := by ring

/- ### Section 5: Mean value bound for Dirichlet polynomials with interval cut-offs -/

private lemma integral_indicator_Ico {g : ℝ → ℝ} {L T p q : ℝ} (hLT : L ≤ T) :
    ∫ t in L..T, (Set.Ico p q).indicator g t =
      if max L p ≤ min T q then ∫ t in (max L p)..(min T q), g t else 0 := by
  rw [intervalIntegral.integral_of_le hLT, setIntegral_indicator measurableSet_Ico]
  have hset : (Set.Ioc L T ∩ Set.Ico p q : Set ℝ) =ᵐ[volume]
      (Set.Ioc (max L p) (min T q) : Set ℝ) := by
    have h1 : (Set.Ioc L T ∩ Set.Ico p q : Set ℝ) =ᵐ[volume] (Set.Ico L T ∩ Set.Ico p q : Set ℝ) :=
      (Ico_ae_eq_Ioc (a := L) (b := T)).symm.inter (EventuallyEq.refl _ _)
    rw [Set.Ico_inter_Ico] at h1
    exact h1.trans Ico_ae_eq_Ioc
  rw [setIntegral_congr_set hset]
  split_ifs with h
  · rw [intervalIntegral.integral_of_le h]
  · rw [Set.Ioc_eq_empty (fun h' => h h'.le)]; simp

private lemma abs_integral_cos_le {ω : ℝ} (hω : ω ≠ 0) (u v : ℝ) :
    |∫ t in u..v, Real.cos (ω * t)| ≤ 2 / |ω| := by
  rw [intervalIntegral.integral_comp_mul_left Real.cos hω, integral_cos, smul_eq_mul, abs_mul,
    abs_inv, div_eq_mul_inv, mul_comm 2]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 (abs_nonneg ω))
  rw [abs_le]; constructor <;> linarith [Real.neg_one_le_sin (ω * v), Real.sin_le_one (ω * v),
    Real.neg_one_le_sin (ω * u), Real.sin_le_one (ω * u)]

private lemma abs_integral_indicator_cos_le {ω c : ℝ} (hω : ω ≠ 0) (hc : 0 ≤ c) {L T p q : ℝ}
    (hLT : L ≤ T) :
    |∫ t in L..T, (Set.Ico p q).indicator (fun t => c * Real.cos (ω * t)) t| ≤ c * (2 / |ω|) := by
  rw [integral_indicator_Ico hLT]
  split_ifs
  · rw [intervalIntegral.integral_const_mul, abs_mul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (abs_integral_cos_le hω _ _) hc
  · rw [abs_zero]; positivity

private lemma integral_indicator_const_le {c : ℝ} (hc : 0 ≤ c) {L T p q : ℝ} (hLT : L ≤ T) :
    ∫ t in L..T, (Set.Ico p q).indicator (fun _ => c) t ≤ c * max (q - p) 0 := by
  rw [integral_indicator_Ico hLT]
  split_ifs with h
  · rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    apply mul_le_mul_of_nonneg_left _ hc
    have : min T q - max L p ≤ q - p := by
      have := min_le_right T q; have := le_max_right L p; linarith
    exact this.trans (le_max_left _ _)
  · exact mul_nonneg hc (le_max_right _ _)

private lemma indicator_mul_star_re (S S' : Set ℝ) (f g : ℝ → ℂ) (t : ℝ) :
    (S.indicator f t * star (S'.indicator g t)).re =
      (S ∩ S').indicator (fun s => (f s * star (g s)).re) t := by
  by_cases h : t ∈ S <;> by_cases h' : t ∈ S' <;> simp [h, h']

private lemma norm_sq_eq_mul_star_re (z : ℂ) : ‖z‖ ^ 2 = (z * star z).re := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.mul_re]
  simp

/-- Dirichlet polynomial whose `n`-th term is cut to `t ∈ [2πnα, 2πnβ)`. -/
private noncomputable def F (α β : ℝ) (M : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 M, (Set.Ico (2 * Real.pi * n * α) (2 * Real.pi * n * β)).indicator (a n) t

private lemma a_mul_star_re {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (s : ℝ) :
    (a m s * star (a n s)).re = divFn m * divFn n / Real.sqrt ((m * n : ℕ) : ℝ) *
      Real.cos ((Real.log (n : ℝ) - Real.log (m : ℝ)) * s) := by
  have key : ∀ r θ : ℝ, ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))).re = r * Real.cos θ :=
    fun r θ => by rw [Complex.re_ofReal_mul, Complex.exp_re]; simp
  rw [a_mul_star hm hn s]; exact key _ _

private lemma MV_indicator {α β : ℝ} (hαβ : α ≤ β) {M : ℕ} (hM : 1 ≤ M) {L T : ℝ}
    (hLT : L ≤ T) :
    ∫ t in L..T, ‖F α β M t‖ ^ 2 ≤
      2 * Real.pi * (β - α) * ∑ n ∈ Finset.Icc 1 M, divFn n ^ 2 +
        160 * (M : ℝ) * (Real.log (2 * (M : ℝ)) + 1) ^ 3 := by
  have hexp : (fun t => ‖F α β M t‖ ^ 2) = fun t => ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 M,
      (Set.Ico (2 * Real.pi * m * α) (2 * Real.pi * m * β) ∩
        Set.Ico (2 * Real.pi * n * α) (2 * Real.pi * n * β)).indicator
        (fun s => (a m s * star (a n s)).re) t := by
    funext t
    rw [norm_sq_eq_mul_star_re, F, star_sum, Finset.sum_mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    exact indicator_mul_star_re _ _ _ _ t
  have hII : ∀ (S : Set ℝ), MeasurableSet S → ∀ (g : ℝ → ℝ), Continuous g →
      IntervalIntegrable (S.indicator g) volume L T := by
    intro S hS g hg
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hLT]
    exact (hg.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator hS
  have hcont : ∀ m n, Continuous (fun s => (a m s * star (a n s)).re) := fun m n =>
    Complex.continuous_re.comp ((continuous_a m).mul (continuous_star.comp (continuous_a n)))
  rw [hexp, intervalIntegral.integral_finsetSum (fun m _ => intervalIntegrable_finsetSum' _ _
    (fun n _ => hII _ (measurableSet_Ico.inter measurableSet_Ico) _ (hcont m n)))]
  have hpair : ∀ m ∈ Finset.Icc 1 M, ∀ n ∈ Finset.Icc 1 M,
      ∫ t in L..T, (Set.Ico (2 * Real.pi * m * α) (2 * Real.pi * m * β) ∩
        Set.Ico (2 * Real.pi * n * α) (2 * Real.pi * n * β)).indicator
        (fun s => (a m s * star (a n s)).re) t ≤
      (if m = n then 2 * Real.pi * (β - α) * divFn n ^ 2 else 0) +
        (if m ≠ n then Xmn m n else 0) := by
    intro m hm n hn
    have hm1 := (Finset.mem_Icc.mp hm).1
    have hn1 := (Finset.mem_Icc.mp hn).1
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    by_cases hmn : m = n
    · subst hmn
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, add_zero, Set.inter_self]
      have hg : (fun s => (a m s * star (a m s)).re) = fun _ => divFn m ^ 2 / (m : ℝ) :=
        funext (a_diag_re hm1)
      rw [hg]
      refine (integral_indicator_const_le (by positivity) hLT).trans (le_of_eq ?_)
      have hnn : 0 ≤ 2 * Real.pi * m * (β - α) :=
        mul_nonneg (by positivity) (sub_nonneg.2 hαβ)
      rw [max_eq_left (by linarith)]
      field_simp
    · simp only [ne_eq, hmn, not_false_eq_true, ↓reduceIte, zero_add]
      have hω : Real.log (n : ℝ) - Real.log (m : ℝ) ≠ 0 := by
        intro h
        have : Real.log (n : ℝ) = Real.log (m : ℝ) := by linarith
        have := Real.log_injOn_pos (Set.mem_Ioi.2 hn_pos) (Set.mem_Ioi.2 hm_pos) this
        exact hmn (by exact_mod_cast this.symm)
      have hg : (fun s => (a m s * star (a n s)).re) = fun s =>
          divFn m * divFn n / Real.sqrt ((m * n : ℕ) : ℝ) *
            Real.cos ((Real.log (n : ℝ) - Real.log (m : ℝ)) * s) := funext (a_mul_star_re hm1 hn1)
      rw [hg, Set.Ico_inter_Ico]
      exact (le_abs_self _).trans (abs_integral_indicator_cos_le hω
        (div_nonneg (mul_nonneg (divFn_nonneg m) (divFn_nonneg n)) (Real.sqrt_nonneg _)) hLT)
  have hrow : ∀ m ∈ Finset.Icc 1 M, ∫ t in L..T, ∑ n ∈ Finset.Icc 1 M,
      (Set.Ico (2 * Real.pi * m * α) (2 * Real.pi * m * β) ∩
        Set.Ico (2 * Real.pi * n * α) (2 * Real.pi * n * β)).indicator
        (fun s => (a m s * star (a n s)).re) t ≤
      ∑ n ∈ Finset.Icc 1 M, ((if m = n then 2 * Real.pi * (β - α) * divFn n ^ 2 else 0) +
        (if m ≠ n then Xmn m n else 0)) := by
    intro m hm
    rw [intervalIntegral.integral_finsetSum (fun n _ =>
      hII _ (measurableSet_Ico.inter measurableSet_Ico) _ (hcont m n))]
    exact Finset.sum_le_sum fun n hn => hpair m hm n hn
  refine (Finset.sum_le_sum hrow).trans ?_
  simp only [Finset.sum_add_distrib]
  have hdiag : ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 M,
      (if m = n then 2 * Real.pi * (β - α) * divFn n ^ 2 else 0) =
      2 * Real.pi * (β - α) * ∑ n ∈ Finset.Icc 1 M, divFn n ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.sum_ite_eq]
    simp [hm]
  rw [hdiag]
  linarith [offDiag_comb hM]


/- ### Section 6: The representation `E_N(t) = ∫ φ(x) Δ(x,t) dx` and Cauchy–Schwarz -/

private noncomputable def term (n : ℕ) (t : ℝ) : ℂ := (W (2 * Real.pi * n / t) : ℂ) * a n t

private noncomputable def EN (N : ℕ) (t : ℝ) : ℂ := ∑ n ∈ Finset.range (N + 1), term n t

private noncomputable def Del (N : ℕ) (x t : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (N + 1), ((cc n x t : ℝ) : ℂ) * a n t

private noncomputable def Bd (N : ℕ) : ℝ := ∑ n ∈ Finset.range (N + 1), divFn n

private lemma norm_Del_le (N : ℕ) (x t : ℝ) : ‖Del N x t‖ ≤ Bd N := by
  unfold Del Bd
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc |cc n x t| * ‖a n t‖ ≤ 1 * divFn n :=
        mul_le_mul (abs_cc_le n x t) (norm_a_le n t) (norm_nonneg _) zero_le_one
    _ = divFn n := one_mul _

private lemma norm_EN_le (N : ℕ) (t : ℝ) : ‖EN N t‖ ≤ Bd N := by
  unfold EN Bd term
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc |W (2 * Real.pi * n / t)| * ‖a n t‖ ≤ 1 * divFn n :=
        mul_le_mul (abs_W_le_one _) (norm_a_le n t) (norm_nonneg _) zero_le_one
    _ = divFn n := one_mul _

private lemma measurable_Del_joint (N : ℕ) : Measurable (fun p : ℝ × ℝ => Del N p.2 p.1) := by
  unfold Del
  refine Finset.measurable_sum _ fun n _ => ?_
  exact (Complex.measurable_ofReal.comp (measurable_cc_joint n)).mul
    ((continuous_a n).measurable.comp measurable_fst)

private lemma measurable_Del (N : ℕ) (t : ℝ) : Measurable (fun x => Del N x t) := by
  unfold Del
  exact Finset.measurable_sum _ fun n _ =>
    (Complex.measurable_ofReal.comp (measurable_cc n t)).mul measurable_const

private lemma measurable_term (n : ℕ) : Measurable (term n) := by
  unfold term
  exact (Complex.measurable_ofReal.comp (measurable_W.comp
    (measurable_const.div measurable_id))).mul (continuous_a n).measurable

private lemma measurable_EN (N : ℕ) : Measurable (EN N) := by
  unfold EN
  exact Finset.measurable_sum _ fun n _ => measurable_term n

private lemma EN_eq_integral (N : ℕ) {t : ℝ} (ht : 0 < t) :
    EN N t = ∫ x, ((phi x : ℝ) : ℂ) * Del N x t := by
  have hterm : ∀ n ∈ Finset.range (N + 1),
      Integrable (fun x => ((phi x : ℝ) : ℂ) * (((cc n x t : ℝ) : ℂ) * a n t)) := by
    intro n _
    have := (Complex.ofRealCLM.integrable_comp (integrable_phi_cc n t)).mul_const (a n t)
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only [Complex.ofRealCLM_apply]; push_cast; ring
  have hfun : (fun x => ((phi x : ℝ) : ℂ) * Del N x t) = fun x => ∑ n ∈ Finset.range (N + 1),
      ((phi x : ℝ) : ℂ) * (((cc n x t : ℝ) : ℂ) * a n t) := by
    funext x; unfold Del; rw [Finset.mul_sum]
  rw [hfun, integral_finsetSum _ hterm]
  unfold EN
  refine Finset.sum_congr rfl fun n _ => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [term, a_zero]
  · have h1 : (fun x => ((phi x : ℝ) : ℂ) * (((cc n x t : ℝ) : ℂ) * a n t)) =
        fun x => ((phi x * cc n x t : ℝ) : ℂ) * a n t := by
      funext x; push_cast; ring
    rw [h1, integral_mul_const, integral_complex_ofReal, integral_phi_cc hn ht]
    rfl

/-- Cauchy–Schwarz against the probability density `φ`. -/
private lemma norm_EN_sq_le (N : ℕ) {t : ℝ} (ht : 0 < t) :
    ‖EN N t‖ ^ 2 ≤ ∫ x, phi x * ‖Del N x t‖ ^ 2 := by
  have hDm : Measurable (fun x => ‖Del N x t‖) := (measurable_Del N t).norm
  have hi1 : Integrable (fun x => phi x * ‖Del N x t‖) := by
    refine (integrable_phi.mul_const (Bd N)).mono'
      (continuous_phi.measurable.mul hDm).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (phi_nonneg x) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left (norm_Del_le N x t) (phi_nonneg x)
  have hi2 : Integrable (fun x => phi x * ‖Del N x t‖ ^ 2) := by
    refine (integrable_phi.mul_const (Bd N ^ 2)).mono'
      (continuous_phi.measurable.mul (hDm.pow_const 2)).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (phi_nonneg x) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_Del_le N x t) 2)
      (phi_nonneg x)
  obtain ⟨c, hc⟩ : ∃ c, c = ∫ x, phi x * ‖Del N x t‖ := ⟨_, rfl⟩
  have hEN : ‖EN N t‖ ≤ c := by
    rw [EN_eq_integral N ht, hc]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    congr 1; funext x
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (phi_nonneg x)]
  have hvar : 0 ≤ ∫ x, phi x * (‖Del N x t‖ - c) ^ 2 :=
    integral_nonneg fun x => mul_nonneg (phi_nonneg x) (sq_nonneg _)
  have hexpand : ∫ x, phi x * (‖Del N x t‖ - c) ^ 2 = (∫ x, phi x * ‖Del N x t‖ ^ 2) - c ^ 2 := by
    have h1 : (fun x => phi x * (‖Del N x t‖ - c) ^ 2) = fun x =>
        (phi x * ‖Del N x t‖ ^ 2 - 2 * c * (phi x * ‖Del N x t‖)) + c ^ 2 * phi x := by
      funext x; ring
    have hi3 : Integrable (fun x => phi x * ‖Del N x t‖ ^ 2 - 2 * c * (phi x * ‖Del N x t‖)) :=
      hi2.sub (hi1.const_mul _)
    rw [h1, integral_add hi3 (integrable_phi.const_mul _),
      integral_sub hi2 (hi1.const_mul _), integral_const_mul, integral_const_mul, integral_phi, ← hc]
    ring
  have : ‖EN N t‖ ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hEN 2
  linarith

/- ### Section 7: `Δ(x,·)` is an interval-cut Dirichlet polynomial -/

private noncomputable def al (x : ℝ) : ℝ := min 1 (Real.exp (-x))
private noncomputable def be (x : ℝ) : ℝ := max 1 (Real.exp (-x))

private lemma al_pos (x : ℝ) : 0 < al x := lt_min one_pos (Real.exp_pos _)
private lemma al_le_be (x : ℝ) : al x ≤ be x := min_le_max

private lemma ite_sub_ite_eq (p q t : ℝ) (hpq : p ≤ q) :
    ((if p ≤ t then (1:ℝ) else 0) - (if q ≤ t then 1 else 0)) =
      (Set.Ico p q).indicator (fun _ => (1:ℝ)) t := by
  rcases le_or_gt p t with h1 | h1 <;> rcases le_or_gt q t with h2 | h2
  · rw [if_pos h1, if_pos h2, Set.indicator_of_notMem (fun h => (not_lt.2 h2) h.2)]; norm_num
  · rw [if_pos h1, if_neg (not_le.2 h2), Set.indicator_of_mem (show t ∈ Set.Ico p q from ⟨h1, h2⟩)]; norm_num
  · exfalso; linarith
  · rw [if_neg (not_le.2 h1), if_neg (not_le.2 h2),
      Set.indicator_of_notMem (fun h => (not_le.2 h1) h.1)]; norm_num

private lemma ind_mul (S : Set ℝ) (f : ℝ → ℂ) (t : ℝ) :
    ((S.indicator (fun _ => (1:ℝ)) t : ℝ) : ℂ) * f t = S.indicator f t := by
  by_cases h : t ∈ S <;> simp [h]

private lemma cc_mul_a (n : ℕ) (x t : ℝ) :
    ((cc n x t : ℝ) : ℂ) * a n t = (if x ≤ 0 then (1:ℂ) else -1) *
      (Set.Ico (2 * Real.pi * n * al x) (2 * Real.pi * n * be x)).indicator (a n) t := by
  have hp : 0 ≤ 2 * Real.pi * n := by positivity
  unfold cc al be
  by_cases hx : x ≤ 0
  · have he : 1 ≤ Real.exp (-x) := Real.one_le_exp (by linarith)
    rw [if_pos hx, min_eq_left he, max_eq_right he, mul_one, one_mul,
      ite_sub_ite_eq _ _ t (le_mul_of_one_le_right hp he), ind_mul]
  · have he : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    rw [if_neg hx, min_eq_right he, max_eq_left he, mul_one,
      show ((if 2 * Real.pi * n ≤ t then (1:ℝ) else 0) -
          (if 2 * Real.pi * n * Real.exp (-x) ≤ t then 1 else 0)) =
        -((if 2 * Real.pi * n * Real.exp (-x) ≤ t then (1:ℝ) else 0) -
          (if 2 * Real.pi * n ≤ t then 1 else 0)) by ring,
      ite_sub_ite_eq _ _ t (mul_le_of_le_one_right hp he), Complex.ofReal_neg, neg_mul, ind_mul,
      neg_one_mul]

private lemma norm_Del_eq_F (N : ℕ) (x : ℝ) {T t : ℝ} (htT : t ≤ T) :
    ‖Del N x t‖ = ‖F (al x) (be x) (min N ⌊T / (2 * Real.pi * al x)⌋₊) t‖ := by
  have hsum : Del N x t = (if x ≤ 0 then (1:ℂ) else -1) * ∑ n ∈ Finset.range (N + 1),
      (Set.Ico (2 * Real.pi * n * al x) (2 * Real.pi * n * be x)).indicator (a n) t := by
    unfold Del; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => cc_mul_a n x t
  have hσ : ‖(if x ≤ 0 then (1:ℂ) else -1)‖ = 1 := by split_ifs <;> simp
  rw [hsum, norm_mul, hσ, one_mul]
  congr 1
  unfold F
  symm
  apply Finset.sum_subset
  · intro n hn
    simp only [Finset.mem_Icc] at hn
    simp only [Finset.mem_range]
    have := min_le_left N ⌊T / (2 * Real.pi * al x)⌋₊
    omega
  · intro n hn hn'
    simp only [Finset.mem_range] at hn
    simp only [Finset.mem_Icc, not_and_or, not_le] at hn'
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp
    · have hK : ⌊T / (2 * Real.pi * al x)⌋₊ < n := by omega
      have hK' := (Nat.floor_lt' (by omega)).1 hK
      have hα := al_pos x
      rw [div_lt_iff₀ (by positivity)] at hK'
      exact Set.indicator_of_notMem (fun h => by
        have := h.1
        nlinarith) _

/-- Mean square of `Δ(x,·)` over `[2π, T]`. -/
private lemma Del_sq_bound (N : ℕ) (x : ℝ) {T : ℝ} (hT : 2 * Real.pi ≤ T) :
    ∫ t in (2 * Real.pi)..T, ‖Del N x t‖ ^ 2 ≤
      27 * Real.exp (5 * |x|) * (T * (Real.log T + 1) ^ 3) := by
  set M := min N ⌊T / (2 * Real.pi * al x)⌋₊ with hMdef
  have hcongr : ∫ t in (2 * Real.pi)..T, ‖Del N x t‖ ^ 2 =
      ∫ t in (2 * Real.pi)..T, ‖F (al x) (be x) M t‖ ^ 2 := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hT] at ht
    rw [norm_Del_eq_F N x ht.2]
  rw [hcongr]
  have hT1 : 1 ≤ T := by linarith [Real.pi_gt_three]
  have hT0 : 0 < T := by linarith
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg hT1
  have hu1 : 1 ≤ Real.exp |x| := Real.one_le_exp (abs_nonneg x)
  have hRHS0 : 0 ≤ 27 * Real.exp (5 * |x|) * (T * (Real.log T + 1) ^ 3) := by positivity
  rcases Nat.eq_zero_or_pos M with hM0 | hMpos
  · calc ∫ t in (2 * Real.pi)..T, ‖F (al x) (be x) M t‖ ^ 2 = 0 := by simp [F, hM0]
      _ ≤ _ := hRHS0
  · refine (MV_indicator (al_le_be x) hMpos hT).trans ?_
    have hsq := sum_divFn_sq_le hMpos
    have hαpos := al_pos x
    set u := Real.exp |x| with hu
    set ℓ := Real.log T + 1 with hℓ
    set m : ℝ := (M : ℝ) with hm
    have hm1 : 1 ≤ m := by rw [hm]; exact_mod_cast hMpos
    have hαu : 1 ≤ al x * u := by
      unfold al
      rcases min_choice 1 (Real.exp (-x)) with h | h <;> rw [h]
      · linarith
      · rw [hu, ← Real.exp_add]; exact Real.one_le_exp (by linarith [le_abs_self x])
    have hβα : be x - al x ≤ u := by
      have : be x ≤ u := max_le hu1 (Real.exp_le_exp.2 (neg_le_abs x))
      linarith
    have hmK : m ≤ T * u / (2 * Real.pi) := by
      have h1 : m ≤ (⌊T / (2 * Real.pi * al x)⌋₊ : ℝ) := by
        rw [hm]; exact_mod_cast min_le_right _ _
      have h2 : (⌊T / (2 * Real.pi * al x)⌋₊ : ℝ) ≤ T / (2 * Real.pi * al x) :=
        Nat.floor_le (by positivity)
      have h3 : T / (2 * Real.pi * al x) ≤ T * u / (2 * Real.pi) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have := mul_le_mul_of_nonneg_left hαu (by positivity : 0 ≤ T * (2 * Real.pi))
        nlinarith
      linarith
    have hL' : Real.log (2 * m) + 1 ≤ ℓ * u := by
      have h2m : 2 * m ≤ T * u := by
        have : T * u / (2 * Real.pi) ≤ T * u / 2 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith [Real.pi_gt_three])
        linarith
      have hlog : Real.log (2 * m) ≤ Real.log T + |x| := by
        have := Real.log_le_log (by positivity) h2m
        rwa [Real.log_mul hT0.ne' (by positivity), hu, Real.log_exp] at this
      have hux : |x| + 1 ≤ u := Real.add_one_le_exp |x|
      have hℓ1 : 1 ≤ ℓ := by rw [hℓ]; linarith
      nlinarith [mul_le_mul_of_nonneg_left hux (by linarith : (0:ℝ) ≤ ℓ),
        mul_le_mul_of_nonneg_right hℓ1 (abs_nonneg x)]
    have hL'1 : 1 ≤ Real.log (2 * m) + 1 := by
      have := Real.log_nonneg (show (1:ℝ) ≤ 2 * m by linarith); linarith
    have hsq' : ∑ n ∈ Finset.Icc 1 M, divFn n ^ 2 ≤ m * (Real.log (2 * m) + 1) ^ 3 := by
      refine hsq.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
      refine pow_le_pow_left₀ ?_ ?_ 3
      · have := Real.log_nonneg (show (1:ℝ) ≤ m by linarith); linarith
      · have := Real.log_le_log (by linarith) (show m ≤ 2 * m by linarith); linarith
    have hcube : (Real.log (2 * m) + 1) ^ 3 ≤ (ℓ * u) ^ 3 := pow_le_pow_left₀ (by linarith) hL' 3
    have hsum0 : 0 ≤ ∑ n ∈ Finset.Icc 1 M, divFn n ^ 2 :=
      Finset.sum_nonneg fun n _ => sq_nonneg _
    have h80 : u + 80 / Real.pi ≤ 27 * u := by
      have : 80 / Real.pi ≤ 26 := by
        rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_d2]
      linarith
    have hℓ0 : 0 ≤ ℓ := by rw [hℓ]; linarith
    calc 2 * Real.pi * (be x - al x) * ∑ n ∈ Finset.Icc 1 M, divFn n ^ 2 +
          160 * m * (Real.log (2 * m) + 1) ^ 3
        ≤ 2 * Real.pi * u * (m * (Real.log (2 * m) + 1) ^ 3) +
          160 * m * (Real.log (2 * m) + 1) ^ 3 := by
          gcongr
      _ = (2 * Real.pi * u + 160) * m * (Real.log (2 * m) + 1) ^ 3 := by ring
      _ ≤ (2 * Real.pi * u + 160) * (T * u / (2 * Real.pi)) * (ℓ * u) ^ 3 := by
          gcongr
      _ = (u + 80 / Real.pi) * (u ^ 4 * T * ℓ ^ 3) := by
          field_simp; ring
      _ ≤ (27 * u) * (u ^ 4 * T * ℓ ^ 3) := mul_le_mul_of_nonneg_right h80 (by positivity)
      _ = 27 * Real.exp (5 * |x|) * (T * ℓ ^ 3) := by
          rw [show 5 * |x| = ((5:ℕ):ℝ) * |x| by norm_num, Real.exp_nat_mul, ← hu]; ring

/- ### Section 8: Fubini -/

private lemma fubini_step (N : ℕ) {T : ℝ} (hT : 2 * Real.pi ≤ T) :
    IntervalIntegrable (fun t => ∫ x, phi x * ‖Del N x t‖ ^ 2) volume (2 * Real.pi) T ∧
    ∫ t in (2 * Real.pi)..T, ∫ x, phi x * ‖Del N x t‖ ^ 2 =
      ∫ x, phi x * ∫ t in (2 * Real.pi)..T, ‖Del N x t‖ ^ 2 ∧
    Integrable (fun x => phi x * ∫ t in (2 * Real.pi)..T, ‖Del N x t‖ ^ 2) := by
  have hle : 2 * Real.pi ≤ T := hT
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ioc (2 * Real.pi) T)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  let f : ℝ → ℝ → ℝ := fun t x => phi x * ‖Del N x t‖ ^ 2
  have hmeas : Measurable (Function.uncurry f) := by
    have h1 : Measurable (fun p : ℝ × ℝ => phi p.2) := continuous_phi.measurable.comp measurable_snd
    have h2 : Measurable (fun p : ℝ × ℝ => ‖Del N p.2 p.1‖ ^ 2) :=
      ((measurable_Del_joint N).norm).pow_const 2
    exact h1.mul h2
  have hint : Integrable (Function.uncurry f)
      ((volume.restrict (Set.Ioc (2 * Real.pi) T)).prod volume) := by
    have hb : Integrable (fun p : ℝ × ℝ => (Bd N ^ 2) * phi p.2)
        ((volume.restrict (Set.Ioc (2 * Real.pi) T)).prod volume) :=
      (integrable_const (Bd N ^ 2)).mul_prod integrable_phi
    refine hb.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    show ‖phi p.2 * ‖Del N p.2 p.1‖ ^ 2‖ ≤ Bd N ^ 2 * phi p.2
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (phi_nonneg _) (sq_nonneg _)), mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (norm_Del_le N _ _) 2)
      (phi_nonneg _)
  have hswap := integral_integral_swap hint
  have hL := hint.integral_prod_left
  have hR := hint.integral_prod_right
  have hinner : ∀ x, ∫ t in Set.Ioc (2 * Real.pi) T, f t x =
      phi x * ∫ t in (2 * Real.pi)..T, ‖Del N x t‖ ^ 2 := by
    intro x
    rw [intervalIntegral.integral_of_le hle]
    exact integral_const_mul _ _
  refine ⟨?_, ?_, ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
    exact hL
  · rw [intervalIntegral.integral_of_le hle]
    refine hswap.trans ?_
    exact integral_congr_ae (Eventually.of_forall hinner)
  · exact hR.congr (Eventually.of_forall hinner)

/- ### Section 9: Truncation of the tail `n > N` -/

private lemma sum_inv_sq_tail {N : ℕ} (hN : 1 ≤ N) :
    ∑' k : ℕ, 1 / ((k : ℝ) + N + 1) ^ 2 ≤ 1 / (N : ℝ) := by
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  have key : ∀ K : ℕ, ∑ k ∈ Finset.range K, 1 / ((k : ℝ) + N + 1) ^ 2 ≤
      1 / (N : ℝ) - 1 / ((K : ℝ) + N) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ]
      have hp : (0:ℝ) < (K:ℝ) + N := by positivity
      have h1 : 1 / ((K : ℝ) + N + 1) ^ 2 ≤ 1 / ((K : ℝ) + N) - 1 / (((K + 1 : ℕ) : ℝ) + N) := by
        have e : 1 / ((K : ℝ) + N) - 1 / (((K + 1 : ℕ) : ℝ) + N) =
            1 / (((K : ℝ) + N) * ((K : ℝ) + N + 1)) := by
          push_cast; field_simp; ring
        rw [e]
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith
      linarith
  refine Real.tsum_le_of_sum_range_le (fun k => by positivity) fun K => ?_
  have hK : 0 ≤ 1 / ((K : ℝ) + N) := by positivity
  linarith [key K]

private lemma term_bound {T t : ℝ} (ht0 : 0 < t) (htT : t ≤ T) {n : ℕ}
    (hn : Real.exp 12 * T ≤ n) : ‖term n t‖ ≤ T ^ 3 / (n : ℝ) ^ 2 := by
  have hT0 : 0 < T := lt_of_lt_of_le ht0 htT
  have hn0 : (0:ℝ) < n := lt_of_lt_of_le (by positivity) hn
  have hy : Real.exp 12 ≤ 2 * Real.pi * n / t := by
    rw [le_div_iff₀ ht0]
    have h1 : Real.exp 12 * t ≤ Real.exp 12 * T := mul_le_mul_of_nonneg_left htT (Real.exp_pos _).le
    have h2 : (n:ℝ) ≤ 2 * Real.pi * n := by nlinarith [Real.pi_gt_three]
    linarith
  have hy1 : 1 < 2 * Real.pi * n / t :=
    lt_of_lt_of_le (by linarith [Real.add_one_le_exp (12:ℝ)] : (1:ℝ) < Real.exp 12) hy
  have hW : W (2 * Real.pi * n / t) = -V (2 * Real.pi * n / t) := by
    unfold W; rw [if_neg (not_le.2 hy1)]; ring
  unfold term
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hW, abs_neg, abs_of_nonneg (V_nonneg _)]
  have hV := V_le_inv_cube hy
  have ha : ‖a n t‖ ≤ n := (norm_a_le n t).trans (divFn_le_self n)
  calc V (2 * Real.pi * n / t) * ‖a n t‖ ≤ 1 / (2 * Real.pi * n / t) ^ 3 * n :=
        mul_le_mul hV ha (norm_nonneg _) (by positivity)
    _ = t ^ 3 / ((2 * Real.pi) ^ 3 * (n:ℝ) ^ 2) := by field_simp
    _ ≤ T ^ 3 / (n:ℝ) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : t ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ ht0.le htT 3
        have h2 : (1:ℝ) ≤ (2 * Real.pi) ^ 3 := one_le_pow₀ (by linarith [Real.pi_gt_three])
        calc t ^ 3 * (n:ℝ) ^ 2 ≤ T ^ 3 * (n:ℝ) ^ 2 := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ ≤ T ^ 3 * ((2 * Real.pi) ^ 3 * (n:ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) h2) (by positivity)

private lemma E_split {T : ℝ} (hT1 : 1 ≤ T) {t : ℝ} (ht0 : 0 < t) (htT : t ≤ T) :
    Summable (fun n => term n t) ∧ ‖E t - EN ⌈Real.exp 12 * T ^ 3⌉₊ t‖ ≤ 1 := by
  set N := ⌈Real.exp 12 * T ^ 3⌉₊ with hN
  have hT0 : 0 < T := by linarith
  have hNge : Real.exp 12 * T ^ 3 ≤ N := Nat.le_ceil _
  have hT3 : T ≤ T ^ 3 := by
    nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ hT1 : (1:ℝ) ≤ T ^ 2) hT0.le]
  have hN1 : 1 ≤ N := by
    have : (1:ℝ) ≤ N := le_trans
      (one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by norm_num)) (one_le_pow₀ hT1)) hNge
    exact_mod_cast this
  have hNT3 : T ^ 3 ≤ N :=
    le_trans (le_mul_of_one_le_left (by positivity) (Real.one_le_exp (by norm_num))) hNge
  have hbound : ∀ k : ℕ, ‖term (k + (N + 1)) t‖ ≤ T ^ 3 * (1 / ((k : ℝ) + N + 1) ^ 2) := by
    intro k
    have hk : Real.exp 12 * T ≤ ((k + (N + 1) : ℕ) : ℝ) := by
      push_cast
      have : Real.exp 12 * T ≤ Real.exp 12 * T ^ 3 :=
        mul_le_mul_of_nonneg_left hT3 (Real.exp_pos _).le
      have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    refine (term_bound ht0 htT hk).trans (le_of_eq ?_)
    push_cast; ring
  have hgs : Summable (fun k : ℕ => T ^ 3 * (1 / ((k : ℝ) + N + 1) ^ 2)) := by
    refine Summable.mul_left _ ?_
    have := (summable_nat_add_iff (N + 1)).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    refine this.congr fun k => ?_
    push_cast; ring
  have hts : Summable (fun k => term (k + (N + 1)) t) := Summable.of_norm_bounded hgs hbound
  have hs : Summable (fun n => term n t) := (summable_nat_add_iff (N + 1)).1 hts
  refine ⟨hs, ?_⟩
  have hE : E t = ∑' n, term n t := rfl
  have hEN : EN N t = ∑ n ∈ Finset.range (N + 1), term n t := rfl
  have heq : E t - EN N t = ∑' k, term (k + (N + 1)) t := by
    rw [hE, hEN, ← hs.sum_add_tsum_nat_add (N + 1)]; ring
  have hns : Summable (fun k => ‖term (k + (N + 1)) t‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hgs
  rw [heq]
  calc ‖∑' k, term (k + (N + 1)) t‖ ≤ ∑' k, ‖term (k + (N + 1)) t‖ := norm_tsum_le_tsum_norm hns
    _ ≤ ∑' k : ℕ, T ^ 3 * (1 / ((k : ℝ) + N + 1) ^ 2) := Summable.tsum_le_tsum hbound hns hgs
    _ = T ^ 3 * ∑' k : ℕ, 1 / ((k : ℝ) + N + 1) ^ 2 := tsum_mul_left
    _ ≤ T ^ 3 * (1 / (N : ℝ)) := mul_le_mul_of_nonneg_left (sum_inv_sq_tail hN1) (by positivity)
    _ ≤ 1 := by
        rw [mul_one_div, div_le_one (by positivity)]; exact hNT3

/- ### Section 10: Assembly -/

private noncomputable def Kc : ℝ := ∫ x, phi x * (27 * Real.exp (5 * |x|))

private lemma integrable_phi_exp : Integrable (fun x => phi x * (27 * Real.exp (5 * |x|))) := by
  have key : ∀ x : ℝ, Real.exp (-x ^ 2 / 4) * Real.exp (5 * |x|) ≤
      Real.exp 25 * (Real.exp (-(x - 10) ^ 2 / 4) + Real.exp (-(x + 10) ^ 2 / 4)) := by
    intro x
    rw [← Real.exp_add, mul_add, ← Real.exp_add, ← Real.exp_add]
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
      have : -x ^ 2 / 4 + 5 * x = 25 + -(x - 10) ^ 2 / 4 := by ring
      rw [this]; linarith [Real.exp_pos (25 + -(x + 10) ^ 2 / 4)]
    · rw [abs_of_nonpos hx]
      have : -x ^ 2 / 4 + 5 * -x = 25 + -(x + 10) ^ 2 / 4 := by ring
      rw [this]; linarith [Real.exp_pos (25 + -(x - 10) ^ 2 / 4)]
  have hg : Integrable (fun x => 27 / (2 * Real.sqrt Real.pi) * (Real.exp 25 *
      (Real.exp (-(x - 10) ^ 2 / 4) + Real.exp (-(x + 10) ^ 2 / 4)))) :=
    (((integrable_gauss4.comp_sub_right 10).add (integrable_gauss4.comp_add_right 10)).const_mul
      _).const_mul _
  have hcont : Continuous (fun x => phi x * (27 * Real.exp (5 * |x|))) :=
    continuous_phi.mul (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_abs)))
  refine hg.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  have hpos := sqrt_pi_pos
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (phi_nonneg x) (by positivity))]
  unfold phi
  have h := key x
  calc Real.exp (-x ^ 2 / 4) / (2 * Real.sqrt Real.pi) * (27 * Real.exp (5 * |x|))
      = 27 / (2 * Real.sqrt Real.pi) * (Real.exp (-x ^ 2 / 4) * Real.exp (5 * |x|)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

private lemma Kc_nonneg : 0 ≤ Kc :=
  integral_nonneg fun x => mul_nonneg (phi_nonneg x) (by positivity)

private lemma main_bound {T : ℝ} (hT : 2 * Real.pi ≤ T) :
    IntervalIntegrable (fun t => ‖E t‖ ^ 2) volume (2 * Real.pi) T ∧
    ∫ t in (2 * Real.pi)..T, ‖E t‖ ^ 2 ≤ 2 * Kc * (T * (Real.log T + 1) ^ 3) + 2 * T := by
  have hT1 : 1 ≤ T := by linarith [Real.pi_gt_three]
  have h2pi : 0 < 2 * Real.pi := by positivity
  set N := ⌈Real.exp 12 * T ^ 3⌉₊ with hN
  have hmem : ∀ t ∈ Set.Ioc (2 * Real.pi) T, 0 < t ∧ t ≤ T :=
    fun t ht => ⟨by linarith [ht.1], ht.2⟩
  have hEm : AEStronglyMeasurable E (volume.restrict (Set.Ioc (2 * Real.pi) T)) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun k t => ∑ n ∈ Finset.range k, term n t)
      (fun k => (Finset.measurable_sum _ fun n _ => measurable_term n).aestronglyMeasurable) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => ?_)
    obtain ⟨h0, h1⟩ := hmem t ht
    exact (E_split hT1 h0 h1).1.hasSum.tendsto_sum_nat
  have hdecomp : ∀ t, ‖E t‖ ≤ ‖EN N t‖ + ‖E t - EN N t‖ := fun t => by
    calc ‖E t‖ = ‖EN N t + (E t - EN N t)‖ := by congr 1; ring
      _ ≤ _ := norm_add_le _ _
  have hEb : ∀ t ∈ Set.Ioc (2 * Real.pi) T, ‖E t‖ ≤ Bd N + 1 := by
    intro t ht
    obtain ⟨h0, h1⟩ := hmem t ht
    linarith [(E_split hT1 h0 h1).2, norm_EN_le N t, hdecomp t]
  have hInt : IntervalIntegrable (fun t => ‖E t‖ ^ 2) volume (2 * Real.pi) T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    refine IntegrableOn.of_bound measure_Ioc_lt_top (hEm.norm.pow 2) ((Bd N + 1) ^ 2) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hEb t ht) 2
  refine ⟨hInt, ?_⟩
  have hENint : IntervalIntegrable (fun t => ‖EN N t‖ ^ 2) volume (2 * Real.pi) T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    refine IntegrableOn.of_bound measure_Ioc_lt_top
      ((measurable_EN N).norm.pow_const 2).aestronglyMeasurable (Bd N ^ 2)
      (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_EN_le N t) 2
  obtain ⟨hFint, hFeq, hFint2⟩ := fubini_step N hT
  have hi : ∫ t in (2 * Real.pi)..T, ‖E t‖ ^ 2 ≤
      ∫ t in (2 * Real.pi)..T, (2 * ‖EN N t‖ ^ 2 + 2) := by
    refine intervalIntegral.integral_mono_on hT hInt
      ((hENint.const_mul 2).add intervalIntegrable_const) fun t ht => ?_
    have h0 : 0 < t := by linarith [ht.1]
    have h2 := (E_split hT1 h0 ht.2).2
    have h4 : ‖E t‖ ^ 2 ≤ (‖EN N t‖ + ‖E t - EN N t‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hdecomp t) 2
    nlinarith [sq_nonneg (‖EN N t‖ - ‖E t - EN N t‖), norm_nonneg (E t - EN N t)]
  have hii : ∫ t in (2 * Real.pi)..T, (2 * ‖EN N t‖ ^ 2 + 2) =
      2 * (∫ t in (2 * Real.pi)..T, ‖EN N t‖ ^ 2) + 2 * (T - 2 * Real.pi) := by
    rw [intervalIntegral.integral_add (hENint.const_mul 2) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hiii : ∫ t in (2 * Real.pi)..T, ‖EN N t‖ ^ 2 ≤
      ∫ t in (2 * Real.pi)..T, ∫ x, phi x * ‖Del N x t‖ ^ 2 :=
    intervalIntegral.integral_mono_on hT hENint hFint fun t ht =>
      norm_EN_sq_le N (by linarith [ht.1])
  have hv : ∫ x, phi x * ∫ t in (2 * Real.pi)..T, ‖Del N x t‖ ^ 2 ≤
      Kc * (T * (Real.log T + 1) ^ 3) := by
    unfold Kc
    rw [← integral_mul_const]
    refine integral_mono hFint2 (integrable_phi_exp.mul_const _) fun x => ?_
    show phi x * ∫ t in (2 * Real.pi)..T, ‖Del N x t‖ ^ 2 ≤
      phi x * (27 * Real.exp (5 * |x|)) * (T * (Real.log T + 1) ^ 3)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (Del_sq_bound N x hT) (phi_nonneg x)
  rw [hFeq] at hiii
  have hpi : 0 ≤ 2 * Real.pi := h2pi.le
  linarith

theorem C1_meanSquare :
    (∀ T : ℝ, 2 * Real.pi ≤ T →
      IntervalIntegrable (fun t => ‖E t‖ ^ 2) MeasureTheory.volume (2 * Real.pi) T) ∧
    (fun T : ℝ => ∫ t in (2 * Real.pi)..T, ‖E t‖ ^ 2) =o[Filter.atTop]
      (fun T : ℝ => T * Real.log T ^ 4) := by
  refine ⟨fun T hT => (main_bound hT).1, ?_⟩
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hK := Kc_nonneg
  filter_upwards [eventually_ge_atTop (max (2 * Real.pi) (Real.exp (max 1 ((16 * Kc + 2) / c))))]
    with T hT
  have hT2 : 2 * Real.pi ≤ T := le_of_max_le_left hT
  have hTR : Real.exp (max 1 ((16 * Kc + 2) / c)) ≤ T := le_of_max_le_right hT
  have hT0 : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hTR
  have hlog : max 1 ((16 * Kc + 2) / c) ≤ Real.log T := (Real.le_log_iff_exp_le hT0).2 hTR
  have hL1 : 1 ≤ Real.log T := le_trans (le_max_left _ _) hlog
  have hLc : (16 * Kc + 2) / c ≤ Real.log T := le_trans (le_max_right _ _) hlog
  obtain ⟨_, hb⟩ := main_bound hT2
  have hnn : 0 ≤ ∫ t in (2 * Real.pi)..T, ‖E t‖ ^ 2 :=
    intervalIntegral.integral_nonneg hT2 (fun t _ => sq_nonneg _)
  show ‖∫ t in (2 * Real.pi)..T, ‖E t‖ ^ 2‖ ≤ c * ‖T * Real.log T ^ 4‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn,
    abs_of_nonneg (mul_nonneg hT0.le (by positivity))]
  have h1 : (Real.log T + 1) ^ 3 ≤ 8 * Real.log T ^ 3 := by
    have := pow_le_pow_left₀ (by linarith) (show Real.log T + 1 ≤ 2 * Real.log T by linarith) 3
    linarith [show (2 * Real.log T) ^ 3 = 8 * Real.log T ^ 3 by ring]
  have h2 : 16 * Kc + 2 ≤ Real.log T * c := (div_le_iff₀ hc).1 hLc
  have h3 : 1 ≤ Real.log T ^ 3 := one_le_pow₀ hL1
  calc ∫ t in (2 * Real.pi)..T, ‖E t‖ ^ 2 ≤ 2 * Kc * (T * (Real.log T + 1) ^ 3) + 2 * T := hb
    _ ≤ 2 * Kc * (T * (8 * Real.log T ^ 3)) + 2 * T * Real.log T ^ 3 := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hT0.le) (by positivity)
        · exact le_mul_of_one_le_right (by positivity) h3
    _ = T * Real.log T ^ 3 * (16 * Kc + 2) := by ring
    _ ≤ T * Real.log T ^ 3 * (Real.log T * c) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg hT0.le (by positivity))
    _ = c * (T * Real.log T ^ 4) := by ring


/- ### Model definitions and integrability lemmas, copied (with `private` dropped and
  a few unused lemmas omitted) from `proofs/RiemannZetaMoments.moment_isEquiv-83.R1.H2.R1.H1.lean`
  (Section 2 there; itself from the merged proof `proofs/RiemannZetaMoments.moment_isEquiv-83.R1.H2.lean`;
  credit to its author). -/

/- ### Section 2: Model Definitions, Unimodularity, and Indicator Integrals -/

noncomputable def chi2 (t : ℝ) : ℂ :=
  (Complex.Gammaℝ (1 / 2 - Complex.I * (t : ℂ)) /
    Complex.Gammaℝ (1 / 2 + Complex.I * (t : ℂ))) ^ 2

noncomputable def dirTerm (n : ℕ) (t : ℝ) : ℂ :=
  ((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) * (n : ℂ) ^ (-(1 / 2 : ℂ) - Complex.I * (t : ℂ))

noncomputable def dirPoly (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊t / (2 * Real.pi)⌋₊, dirTerm n t

noncomputable def modelM (t : ℝ) : ℂ :=
  dirPoly t + chi2 t * star (dirPoly t)

lemma cpow_ofReal_pos_conj {r : ℝ} (hr : 0 < r) (z : ℂ) :
    star ((r : ℂ) ^ z) = (r : ℂ) ^ (star z) := by
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [Complex.cpow_def_of_ne_zero hr0, Complex.cpow_def_of_ne_zero hr0,
    Complex.star_def, ← Complex.exp_conj, map_mul, ← Complex.ofReal_log hr.le,
    Complex.conj_ofReal]

lemma Gammaℝ_conj (s : ℂ) :
    star (Complex.Gammaℝ s) = Complex.Gammaℝ (star s) := by
  rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def, star_mul',
    cpow_ofReal_pos_conj Real.pi_pos, Complex.star_def, ← Complex.Gamma_conj]
  simp only [map_div₀, map_neg, map_ofNat]

lemma Gammaℝ_half_add_I_ne_zero (t : ℝ) :
    Complex.Gammaℝ (1 / 2 + Complex.I * (t : ℂ)) ≠ 0 := by
  apply Complex.Gammaℝ_ne_zero_of_re_pos
  simp

lemma Gammaℝ_half_sub_I_ne_zero (t : ℝ) :
    Complex.Gammaℝ (1 / 2 - Complex.I * (t : ℂ)) ≠ 0 := by
  apply Complex.Gammaℝ_ne_zero_of_re_pos
  simp

lemma Gammaℝ_half_sub_eq_star (t : ℝ) :
    Complex.Gammaℝ (1 / 2 - Complex.I * (t : ℂ)) =
      star (Complex.Gammaℝ (1 / 2 + Complex.I * (t : ℂ))) := by
  rw [Gammaℝ_conj]
  congr 1
  simp [sub_eq_add_neg]

lemma norm_chi2 (t : ℝ) : ‖chi2 t‖ = 1 := by
  unfold chi2
  rw [norm_pow, norm_div, Gammaℝ_half_sub_eq_star, norm_star,
    div_self (norm_ne_zero_iff.mpr (Gammaℝ_half_add_I_ne_zero t)), one_pow]

lemma continuous_Gammaℝ_half_add_I :
    Continuous (fun t : ℝ => Complex.Gammaℝ (1 / 2 + Complex.I * (t : ℂ))) := by
  have h1 : Continuous (fun t : ℝ => (1 / 2 : ℂ) + Complex.I * (t : ℂ)) := by fun_prop
  unfold Complex.Gammaℝ
  refine Continuous.mul ?_ ?_
  · refine Continuous.const_cpow ?_ (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    fun_prop
  · rw [continuous_iff_continuousAt]
    intro t
    have hre : (0 : ℝ) < (((1 / 2 : ℂ) + Complex.I * (t : ℂ)) / 2).re := by
      simp
    have hne : ∀ m : ℕ, ((1 / 2 : ℂ) + Complex.I * (t : ℂ)) / 2 ≠ -m := by
      intro m heq
      have := congrArg Complex.re heq
      simp at this
      linarith
    exact ContinuousAt.comp (g := Complex.Gamma) (Complex.continuousAt_Gamma _ hne)
      (by fun_prop : ContinuousAt (fun u : ℝ => ((1 / 2 : ℂ) + Complex.I * (u : ℂ)) / 2) t)

lemma continuous_chi2 : Continuous chi2 := by
  have hadd := continuous_Gammaℝ_half_add_I
  have hsub : Continuous (fun t : ℝ => Complex.Gammaℝ (1 / 2 - Complex.I * (t : ℂ))) := by
    have : (fun t : ℝ => Complex.Gammaℝ (1 / 2 - Complex.I * (t : ℂ))) =
        fun t : ℝ => star (Complex.Gammaℝ (1 / 2 + Complex.I * (t : ℂ))) :=
      funext Gammaℝ_half_sub_eq_star
    rw [this]
    exact continuous_star.comp hadd
  unfold chi2
  exact (hsub.div hadd Gammaℝ_half_add_I_ne_zero).pow 2

lemma norm_sq_modelM (t : ℝ) :
    ‖modelM t‖ ^ 2 = 2 * ‖dirPoly t‖ ^ 2 + 2 * (star (chi2 t) * dirPoly t ^ 2).re := by
  unfold modelM
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_mul,
    show star (dirPoly t) = (starRingEnd ℂ) (dirPoly t) from rfl, Complex.normSq_conj,
    Complex.normSq_eq_norm_sq (chi2 t), norm_chi2, one_pow, one_mul,
    Complex.normSq_eq_norm_sq (dirPoly t)]
  have hcross : dirPoly t * (starRingEnd ℂ) (chi2 t * (starRingEnd ℂ) (dirPoly t)) =
      star (chi2 t) * dirPoly t ^ 2 := by
    simp only [map_mul, Complex.star_def, starRingEnd_self_apply]
    ring
  rw [hcross]
  ring

lemma dirTerm_eq_exp {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    dirTerm n t = ((divFn n / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ((Real.log (n : ℝ) * t : ℝ) : ℂ)) := by
  unfold dirTerm
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlogn : Complex.log (n : ℂ) = ((Real.log (n : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log hn_pos.le]
  rw [Complex.cpow_def_of_ne_zero hn_ne, hlogn]
  have hexp_arg : ((Real.log (n : ℝ) : ℝ) : ℂ) * (-(1 / 2 : ℂ) - Complex.I * (t : ℂ)) =
      (((-(1 / 2 : ℝ) * Real.log (n : ℝ) : ℝ) : ℂ) +
        (-Complex.I * ((Real.log (n : ℝ) * t : ℝ) : ℂ))) := by
    push_cast; ring
  rw [hexp_arg, Complex.exp_add, ← Complex.ofReal_exp]
  have hsqrt : Real.exp (-(1 / 2 : ℝ) * Real.log (n : ℝ)) = (Real.sqrt (n : ℝ))⁻¹ := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hn_pos, ← Real.exp_neg]
    congr 1; ring
  rw [hsqrt]
  push_cast
  ring

lemma continuous_dirTerm {n : ℕ} (hn : 1 ≤ n) : Continuous (dirTerm n) := by
  have heq : dirTerm n = fun t : ℝ => ((divFn n / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ((Real.log (n : ℝ) * t : ℝ) : ℂ)) :=
    funext (dirTerm_eq_exp hn)
  rw [heq]
  fun_prop

lemma dirTerm_mul_star {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (t : ℝ) :
    dirTerm m t * star (dirTerm n t) =
      ((divFn m * divFn n / Real.sqrt ((m * n : ℕ) : ℝ) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((Real.log (n : ℝ) - Real.log (m : ℝ)) * t : ℝ) : ℂ)) := by
  rw [dirTerm_eq_exp hm, dirTerm_eq_exp hn, star_mul', Complex.star_def, Complex.conj_ofReal,
    ← Complex.exp_conj]
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
  have hexp : Complex.exp (-Complex.I * ((Real.log (m : ℝ) * t : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((Real.log (n : ℝ) * t : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (((Real.log (n : ℝ) - Real.log (m : ℝ)) * t : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  rw [show ((divFn m / Real.sqrt (m : ℝ) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ((Real.log (m : ℝ) * t : ℝ) : ℂ)) *
      (((divFn n / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((Real.log (n : ℝ) * t : ℝ) : ℂ))) =
      (((divFn m / Real.sqrt (m : ℝ)) * (divFn n / Real.sqrt (n : ℝ)) : ℝ) : ℂ) *
        (Complex.exp (-Complex.I * ((Real.log (m : ℝ) * t : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((Real.log (n : ℝ) * t : ℝ) : ℂ))) by push_cast; ring]
  rw [hexp, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg m)]
  congr 1; push_cast; ring

lemma dirTerm_mul_dirTerm {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (t : ℝ) :
    dirTerm m t * dirTerm n t =
      ((divFn m * divFn n / Real.sqrt ((m * n : ℕ) : ℝ) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((Real.log ((m * n : ℕ) : ℝ) * t : ℝ) : ℂ)) := by
  rw [dirTerm_eq_exp hm, dirTerm_eq_exp hn]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp : Complex.exp (-Complex.I * ((Real.log (m : ℝ) * t : ℝ) : ℂ)) *
      Complex.exp (-Complex.I * ((Real.log (n : ℝ) * t : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * ((Real.log ((m * n : ℕ) : ℝ) * t : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, Nat.cast_mul, Real.log_mul hm_pos.ne' hn_pos.ne']
    congr 1; push_cast; ring
  rw [show ((divFn m / Real.sqrt (m : ℝ) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ((Real.log (m : ℝ) * t : ℝ) : ℂ)) *
      (((divFn n / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((Real.log (n : ℝ) * t : ℝ) : ℂ))) =
      (((divFn m / Real.sqrt (m : ℝ)) * (divFn n / Real.sqrt (n : ℝ)) : ℝ) : ℂ) *
        (Complex.exp (-Complex.I * ((Real.log (m : ℝ) * t : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * ((Real.log (n : ℝ) * t : ℝ) : ℂ))) by push_cast; ring]
  rw [hexp, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg m)]
  congr 1; push_cast; ring

lemma intervalIntegrable_indicator_Ici {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Continuous f) (a c T : ℝ) (hcT : c ≤ T) :
    IntervalIntegrable (Set.indicator (Set.Ici a) f) volume c T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hcT]
  exact (hf.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator
    measurableSet_Ici

lemma dirPoly_eq_sum_indicator {T t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    dirPoly t = ∑ n ∈ Finset.Icc 1 ⌊T / (2 * Real.pi)⌋₊,
      Set.indicator (Set.Ici (2 * Real.pi * (n : ℝ))) (dirTerm n) t := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hsub : Finset.Icc 1 ⌊t / (2 * Real.pi)⌋₊ ⊆ Finset.Icc 1 ⌊T / (2 * Real.pi)⌋₊ := by
    intro n hn
    rw [Finset.mem_Icc] at hn ⊢
    exact ⟨hn.1, hn.2.trans (Nat.floor_mono (div_le_div_of_nonneg_right htT h2pi.le))⟩
  unfold dirPoly
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun n hn => ?_
    have hn2 : n ≤ ⌊t / (2 * Real.pi)⌋₊ := (Finset.mem_Icc.mp hn).2
    have hle : (n : ℝ) ≤ t / (2 * Real.pi) := (Nat.le_floor_iff (div_nonneg ht0 h2pi.le)).mp hn2
    have hmem : t ∈ Set.Ici (2 * Real.pi * (n : ℝ)) := by
      rw [Set.mem_Ici]
      have := (le_div_iff₀ h2pi).mp hle
      linarith
    rw [Set.indicator_of_mem hmem]
  · intro n _ hnot
    have hgt : ⌊t / (2 * Real.pi)⌋₊ < n := by
      simp only [Finset.mem_Icc, not_and_or, not_le] at hnot
      rcases hnot with h1 | h2
      · exfalso; have := (Finset.mem_Icc.mp ‹_›).1; omega
      · exact h2
    have hnotmem : t ∉ Set.Ici (2 * Real.pi * (n : ℝ)) := by
      rw [Set.mem_Ici, not_le]
      have hlt : t / (2 * Real.pi) < (n : ℝ) :=
        lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast hgt)
      have := (div_lt_iff₀ h2pi).mp hlt
      linarith
    rw [Set.indicator_of_notMem hnotmem]

lemma indicator_Ici_mul_indicator_Ici {a b : ℝ} (f g : ℝ → ℂ) (t : ℝ) :
    Set.indicator (Set.Ici a) f t * Set.indicator (Set.Ici b) g t =
      Set.indicator (Set.Ici (max a b)) (fun u => f u * g u) t := by
  by_cases ha : a ≤ t <;> by_cases hb : b ≤ t
  · have hmax : max a b ≤ t := max_le ha hb
    simp [Set.indicator, Set.mem_Ici, ha, hb, hmax]
  · have hmax : ¬ (max a b ≤ t) := fun h => hb ((le_max_right a b).trans h)
    simp [Set.indicator, Set.mem_Ici, ha, hb, hmax]
  · have hmax : ¬ (max a b ≤ t) := fun h => ha ((le_max_left a b).trans h)
    simp [Set.indicator, Set.mem_Ici, ha, hb, hmax]
  · have hmax : ¬ (max a b ≤ t) := fun h => ha ((le_max_left a b).trans h)
    simp [Set.indicator, Set.mem_Ici, ha, hb, hmax]

lemma intervalIntegrable_dirPoly {c T : ℝ} (hc0 : 0 ≤ c) (hcT : c ≤ T) :
    IntervalIntegrable dirPoly volume c T := by
  set N := ⌊T / (2 * Real.pi)⌋₊
  have hsum : IntervalIntegrable
      (fun t => ∑ n ∈ Finset.Icc 1 N, Set.indicator (Set.Ici (2 * Real.pi * (n : ℝ))) (dirTerm n) t)
      volume c T := by
    refine intervalIntegrable_finsetSum' (Finset.Icc 1 N) _ fun n hn => ?_
    exact intervalIntegrable_indicator_Ici (continuous_dirTerm (Finset.mem_Icc.mp hn).1) _ c T hcT
  refine hsum.congr_ae (MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc fun t ht => ?_)
  rw [Set.uIoc_of_le hcT] at ht
  exact (dirPoly_eq_sum_indicator (hc0.trans ht.1.le) ht.2).symm

lemma intervalIntegrable_norm_sq_dirPoly {c T : ℝ} (hc0 : 0 ≤ c) (hcT : c ≤ T) :
    IntervalIntegrable (fun t => ‖dirPoly t‖ ^ 2) volume c T := by
  set N := ⌊T / (2 * Real.pi)⌋₊
  have hsum : IntervalIntegrable
      (fun t => ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        Set.indicator (Set.Ici (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ))))
          (fun u => (dirTerm m u * star (dirTerm n u)).re) t) volume c T := by
    refine intervalIntegrable_finsetSum' (Finset.Icc 1 N) _ fun m hm =>
      intervalIntegrable_finsetSum' (Finset.Icc 1 N) _ fun n hn => ?_
    have hcont : Continuous (fun u => (dirTerm m u * star (dirTerm n u)).re) :=
      Complex.continuous_re.comp ((continuous_dirTerm (Finset.mem_Icc.mp hm).1).mul
        (continuous_star.comp (continuous_dirTerm (Finset.mem_Icc.mp hn).1)))
    exact intervalIntegrable_indicator_Ici hcont _ c T hcT
  refine hsum.congr_ae (MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc fun t ht => ?_)
  rw [Set.uIoc_of_le hcT] at ht
  dsimp only
  have hD := dirPoly_eq_sum_indicator (hc0.trans ht.1.le) ht.2
  rw [norm_sq_eq_mul_star_re, hD, star_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  have hstar : star (Set.indicator (Set.Ici (2 * Real.pi * (n : ℝ))) (dirTerm n) t) =
      Set.indicator (Set.Ici (2 * Real.pi * (n : ℝ))) (fun u => star (dirTerm n u)) t := by
    by_cases h : t ∈ Set.Ici (2 * Real.pi * (n : ℝ)) <;> simp [Set.indicator, h]
  rw [hstar, indicator_Ici_mul_indicator_Ici]
  by_cases h : t ∈ Set.Ici (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ))) <;>
    simp [Set.indicator, h]

lemma intervalIntegrable_cross {c T : ℝ} (hc0 : 0 ≤ c) (hcT : c ≤ T) :
    IntervalIntegrable (fun t => (star (chi2 t) * dirPoly t ^ 2).re) volume c T := by
  set N := ⌊T / (2 * Real.pi)⌋₊
  have hsum : IntervalIntegrable
      (fun t => ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        Set.indicator (Set.Ici (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ))))
          (fun u => (star (chi2 u) * (dirTerm m u * dirTerm n u)).re) t) volume c T := by
    refine intervalIntegrable_finsetSum' (Finset.Icc 1 N) _ fun m hm =>
      intervalIntegrable_finsetSum' (Finset.Icc 1 N) _ fun n hn => ?_
    have hcont : Continuous (fun u => (star (chi2 u) * (dirTerm m u * dirTerm n u)).re) :=
      Complex.continuous_re.comp ((continuous_star.comp continuous_chi2).mul
        ((continuous_dirTerm (Finset.mem_Icc.mp hm).1).mul
          (continuous_dirTerm (Finset.mem_Icc.mp hn).1)))
    exact intervalIntegrable_indicator_Ici hcont _ c T hcT
  refine hsum.congr_ae (MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc fun t ht => ?_)
  rw [Set.uIoc_of_le hcT] at ht
  dsimp only
  have hD := dirPoly_eq_sum_indicator (hc0.trans ht.1.le) ht.2
  rw [hD, sq, Finset.sum_mul, Finset.mul_sum]
  simp_rw [Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  rw [indicator_Ici_mul_indicator_Ici]
  by_cases h : t ∈ Set.Ici (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ))) <;>
    simp [Set.indicator, h]

/- ### Exports for the H1 assembly -/

theorem E_summable {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ => (W (2 * Real.pi * n / t) : ℂ) * a n t) :=
  (E_split (T := max 1 t) (le_max_left _ _) ht (le_max_right _ _)).1

theorem a_zero' (t : ℝ) : a 0 t = 0 := a_zero t


end C1

/- ===== B4.lean (contains A.lean, B2.lean, B5.lean verbatim) and B1.lean beyond A ===== -/
section AFEComponents

-- ===== copied from B2.lean =====

/-! B2: polynomial growth of ζ in the strip -3 ≤ Re z ≤ 4, |Im z| ≥ 1.
Vendored pieces (copied verbatim):
* explicit vertical Stirling formula: proofs/DirichletDivisorProblem.divisor_error_hardy.lean (lines 1020-1368, HardyOmegaFC.Vendor.Stirling);
* Euler–Maclaurin representation of ζ (PrimeNumberTheoremAnd port) and the bounds
  norm_riemannZeta_le_of_re_pos / norm_riemannZeta_sub_one_le: proofs/DensityHypothesis.guth_maynard_zero_density.R2.H1.lean (lines 1069-1969);
* zeta_eq_chi_mul / norm_cos_le_exp_im adapted from proofs/DirichletDivisorProblem.divisor_error_hardy.lean and DirichletDivisorProblem.dirichlet_divisor_problem.R1.H1.R1.H1.lean. -/

-- ===== from HardyOmegaFC.Vendor.HeatFlowStirling =====
section

/-!
# Heat-flow D4d-2: an explicit vertical Stirling bound, uniform in the real part

HB (arXiv:2610.12803, main.tex:300-319, eq. (vertical-stirling)): for `v₀ = |Im z| > 1`,

  `Γ(z) = exp((z − 1/2) Log z − z + ½ log(2π) + θ(z))`,   `|θ(z)| < 1/(12(v₀ − 1))`,

uniformly in `Re z`, including its unbounded negative tail. HB get `θ` from fourth-order Euler-Maclaurin
on `Re z > 0` and continue it analytically. Here no continuation is needed:

* `θ(z) := 1/(12z) + Σ_{k≥0} h(z+k)`, where `g(w) = (w + 1/2)(Log(w+1) − Log w) − 1` (Gudermann's term)
  and `h(w) = g(w) − (1/(12w) − 1/(12(w+1))) = −(1/3) ∫₀¹ B₃(u)/(w+u)³ du` (`hT_eq_integral`, by an explicit
  antiderivative), so `θ = Σ g(z+k)` (third-order Euler-Maclaurin, one interval at a time).
* `|B₃| ≤ 1/16` on `[0,1]` and `∫ ((a+u)² + v²)^{−3/2} du` telescopes through `φ_v(s) = s/(v²√(s²+v²))`, so
  `‖θ(z)‖ ≤ 1/(12|v|) + 1/(24v²)` for every `z` with `v = Im z ≠ 0` (`norm_theta_le`), which is
  `< 1/(12(|v| − 1))` once `|v| > 1` (`norm_theta_lt`, HB's displayed bound).
* `Γ(z) = exp(...)` (`Gamma_eq_exp`) for every `z` off the real axis: summation by parts turns Euler's limit
  `Γ(z) = lim n^z n!/∏_{j≤n}(z+j)` (Mathlib `GammaSeq_tendsto_Gamma`) into the partial sums of `θ`, plus
  `log n! − (n+1/2) log n + n → ½ log(2π)` (Mathlib's Stirling) and `(z+n+1/2)(Log(z+n) − log n) → z`.

HB's intermediate display `|θ| ≤ 1/(12v₀) + (1/360 + π/240)/v₀³` (fourth order) is NOT proved here; only the
conclusion `|θ| < 1/(12(v₀ − 1))` that HB carry forward, and the weaker-by-one-order `1/(12|v|) + 1/(24v²)`.
`θ` here is a function (not just an existential), equal to HB's `θ` on the upper half-plane by uniqueness of
the continued `log Γ` branch, but that identification is not stated. `vertical_stirling` is HB's statement.

No hypotheses. Imports Mathlib only.
-/

open Complex Filter Topology Set MeasureTheory intervalIntegral
open scoped Real Nat

namespace HardyOmegaFC.Vendor.Stirling

/-- The third Bernoulli polynomial `B₃(u) = u³ − 3u²/2 + u/2`. -/
noncomputable def B3 (u : ℝ) : ℝ := u ^ 3 - 3 / 2 * u ^ 2 + 1 / 2 * u

lemma abs_B3_le {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : |B3 u| ≤ 1 / 16 := by
  unfold B3
  have h01 := mul_nonneg h0 (sub_nonneg.2 h1)
  rw [abs_le]; constructor <;>
    nlinarith [mul_nonneg h01 (sq_nonneg (u - 1 / 2)), sq_nonneg (u - 1 / 2), mul_nonneg h0 h01,
      mul_nonneg (sub_nonneg.2 h1) h01]

/-- Gudermann's term `g(w) = (w + 1/2)(Log(w+1) − Log w) − 1`. -/
noncomputable def gT (w : ℂ) : ℂ := (w + 1 / 2) * (log (w + 1) - log w) - 1

/-- `g(w)` minus its telescoping main part `1/(12w) − 1/(12(w+1))`. -/
noncomputable def hT (w : ℂ) : ℂ := gT w - (1 / (12 * w) - 1 / (12 * (w + 1)))

lemma slit {w : ℂ} (hw : w.im ≠ 0) (u : ℝ) : w + u ∈ slitPlane := by
  rw [mem_slitPlane_iff]; right; simpa using hw

lemma ne0 {w : ℂ} (hw : w.im ≠ 0) (u : ℝ) : w + (u : ℂ) ≠ 0 := slitPlane_ne_zero (slit hw u)

/-- An antiderivative of `B₃(u)/(w+u)³` in `t = u`. -/
noncomputable def prim (w t : ℂ) : ℂ :=
  t + (-3 * (w + 1 / 2)) * log (w + t) - (3 * w ^ 2 + 3 * w + 1 / 2) * (w + t)⁻¹
    + (w * (w + 1) * (w + 1 / 2) / 2) * ((w + t) ^ 2)⁻¹

lemma hasDerivAt_prim {w : ℂ} (hw : w.im ≠ 0) (u : ℝ) :
    HasDerivAt (fun u : ℝ => prim w u) ((B3 u : ℂ) / (w + u) ^ 3) u := by
  have h0 := ne0 hw u
  have hl : HasDerivAt (fun t : ℂ => w + t) 1 (u : ℂ) := (hasDerivAt_id _).const_add w
  have h2 := (hl.clog (slit hw u)).const_mul (-3 * (w + 1 / 2))
  have h3 := (hl.inv h0).const_mul (3 * w ^ 2 + 3 * w + 1 / 2)
  have h4 := ((hl.pow 2).inv (pow_ne_zero 2 h0)).const_mul (w * (w + 1) * (w + 1 / 2) / 2)
  have H := (((hasDerivAt_id (u : ℂ)).add h2).sub h3).add h4
  have H' := H.comp_ofReal
  convert H' using 1
  · funext y; simp only [prim, Pi.add_apply, Pi.sub_apply, Pi.inv_apply, Pi.pow_apply, id]
  · simp only [B3, Pi.pow_apply]; push_cast; field_simp; ring

lemma continuous_integrand {w : ℂ} (hw : w.im ≠ 0) :
    Continuous fun u : ℝ => (B3 u : ℂ) / (w + u) ^ 3 := by
  refine Continuous.div ?_ (by fun_prop) (fun u => pow_ne_zero 3 (ne0 hw u))
  unfold B3; push_cast; fun_prop

lemma hT_eq_integral {w : ℂ} (hw : w.im ≠ 0) :
    hT w = -(1 / 3) * ∫ u in (0 : ℝ)..1, (B3 u : ℂ) / (w + u) ^ 3 := by
  rw [integral_eq_sub_of_hasDerivAt (fun u _ => hasDerivAt_prim hw u)
    ((continuous_integrand hw).intervalIntegrable _ _)]
  have hw0 : w ≠ 0 := by simpa using ne0 hw 0
  have hw1 : w + 1 ≠ 0 := by simpa using ne0 hw 1
  simp only [hT, gT, prim, ofReal_one, ofReal_zero, add_zero]
  field_simp
  ring

/-- `φ_v(s) = s / (v² √(s² + v²))`, an antiderivative of `(s² + v²)^{-3/2}`. -/
noncomputable def phi (v s : ℝ) : ℝ := s / (v ^ 2 * √(s ^ 2 + v ^ 2))

lemma hasDerivAt_phi {v : ℝ} (hv : v ≠ 0) (s : ℝ) :
    HasDerivAt (phi v) (1 / ((s ^ 2 + v ^ 2) * √(s ^ 2 + v ^ 2))) s := by
  have hq : 0 < s ^ 2 + v ^ 2 := by positivity
  have hr : 0 < √(s ^ 2 + v ^ 2) := Real.sqrt_pos.2 hq
  have hs : HasDerivAt (fun s : ℝ => s ^ 2 + v ^ 2) (2 * s) s := by
    simpa using (hasDerivAt_pow 2 s).add_const (v ^ 2)
  have H := (hasDerivAt_id s).div ((hs.sqrt hq.ne').const_mul (v ^ 2))
    (by positivity)
  have hsq := Real.sq_sqrt hq.le
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
  · symm
    simp only [id]
    rw [div_eq_div_iff (by positivity) (by positivity)]
    field_simp
    rw [hsq]; ring
  all_goals simp [phi]

lemma abs_phi_le {v : ℝ} (hv : v ≠ 0) (s : ℝ) : |phi v s| ≤ 1 / v ^ 2 := by
  have hq : 0 < s ^ 2 + v ^ 2 := by positivity
  have hr : 0 < √(s ^ 2 + v ^ 2) := Real.sqrt_pos.2 hq
  have hv2 : 0 < v ^ 2 := by positivity
  have habs : |s| ≤ √(s ^ 2 + v ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  rw [phi, abs_div, abs_of_pos (by positivity : 0 < v ^ 2 * √(s ^ 2 + v ^ 2)), div_le_div_iff₀
    (by positivity) hv2]
  nlinarith

lemma norm_integrand_le {w : ℂ} (hw : w.im ≠ 0) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ‖(B3 u : ℂ) / (w + u) ^ 3‖ ≤ 1 / 16 * (1 / (((w.re + u) ^ 2 + w.im ^ 2)
      * √((w.re + u) ^ 2 + w.im ^ 2))) := by
  have hq : 0 < (w.re + u) ^ 2 + w.im ^ 2 := by positivity
  have hn : ‖w + (u : ℂ)‖ = √((w.re + u) ^ 2 + w.im ^ 2) := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]; simp
  have hcube : ‖w + (u : ℂ)‖ ^ 3 = ((w.re + u) ^ 2 + w.im ^ 2) * √((w.re + u) ^ 2 + w.im ^ 2) := by
    rw [hn, pow_succ, Real.sq_sqrt hq.le]
  rw [norm_div, norm_pow, hcube, Complex.norm_real, Real.norm_eq_abs, div_eq_mul_one_div (|B3 u|)]
  gcongr
  exact abs_B3_le hu.1 hu.2

/-- The per-term bound `‖h(w)‖ ≤ (φ_v(a+1) − φ_v(a))/48`, `a = Re w`, `v = Im w`. -/
lemma norm_hT_le {w : ℂ} (hw : w.im ≠ 0) :
    ‖hT w‖ ≤ 1 / 48 * (phi w.im (w.re + 1) - phi w.im w.re) := by
  rw [hT_eq_integral hw, norm_mul]
  have hb : ∀ u : ℝ, 0 < (w.re + u) ^ 2 + w.im ^ 2 := fun u => by positivity
  have hcont : Continuous fun u : ℝ => 1 / (((w.re + u) ^ 2 + w.im ^ 2) * √((w.re + u) ^ 2 + w.im ^ 2)) := by
    refine Continuous.div continuous_const (by fun_prop) (fun u => ?_)
    have := hb u; positivity
  have hI : ∫ u in (0 : ℝ)..1, 1 / (((w.re + u) ^ 2 + w.im ^ 2) * √((w.re + u) ^ 2 + w.im ^ 2))
      = phi w.im (w.re + 1) - phi w.im w.re := by
    rw [integral_eq_sub_of_hasDerivAt (f := fun u => phi w.im (w.re + u))
      (fun u _ => ((hasDerivAt_phi hw (w.re + u)).comp u ((hasDerivAt_id u).const_add w.re)).congr_deriv
        (by simp)) (hcont.intervalIntegrable _ _)]
    simp
  calc ‖-(1 / 3 : ℂ)‖ * ‖∫ u in (0 : ℝ)..1, (B3 u : ℂ) / (w + u) ^ 3‖
      ≤ 1 / 3 * ∫ u in (0 : ℝ)..1, ‖(B3 u : ℂ) / (w + u) ^ 3‖ := by
        gcongr
        · norm_num
        · exact intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ 1 / 3 * ∫ u in (0 : ℝ)..1, 1 / 16 * (1 / (((w.re + u) ^ 2 + w.im ^ 2)
          * √((w.re + u) ^ 2 + w.im ^ 2))) := by
        gcongr
        refine intervalIntegral.integral_mono_on zero_le_one
          ((continuous_integrand hw).norm.intervalIntegrable _ _)
          ((hcont.const_mul _).intervalIntegrable _ _) (fun u hu => norm_integrand_le hw hu)
    _ = 1 / 48 * (phi w.im (w.re + 1) - phi w.im w.re) := by
        rw [intervalIntegral.integral_const_mul, hI]; ring

lemma norm_hT_add_le {z : ℂ} (hz : z.im ≠ 0) (k : ℕ) :
    ‖hT (z + k)‖ ≤ 1 / 48 * (phi z.im (z.re + (k + 1 : ℕ)) - phi z.im (z.re + k)) := by
  have hw : (z + k).im ≠ 0 := by simpa using hz
  have := norm_hT_le hw
  simp only [add_re, natCast_re, add_im, natCast_im, add_zero] at this
  push_cast; convert this using 3; ring_nf

lemma sum_norm_hT_le {z : ℂ} (hz : z.im ≠ 0) (n : ℕ) :
    ∑ k ∈ Finset.range n, ‖hT (z + k)‖ ≤ 1 / (24 * z.im ^ 2) := by
  calc ∑ k ∈ Finset.range n, ‖hT (z + k)‖
      ≤ ∑ k ∈ Finset.range n, 1 / 48 * (phi z.im (z.re + (k + 1 : ℕ)) - phi z.im (z.re + k)) :=
        Finset.sum_le_sum fun k _ => norm_hT_add_le hz k
    _ = 1 / 48 * (phi z.im (z.re + n) - phi z.im (z.re + (0 : ℕ))) := by
        rw [← Finset.mul_sum, Finset.sum_range_sub (fun k : ℕ => phi z.im (z.re + k))]
    _ ≤ 1 / 48 * (1 / z.im ^ 2 + 1 / z.im ^ 2) := by
        have h1 := abs_phi_le hz (z.re + n)
        have h2 := abs_phi_le hz (z.re + (0 : ℕ))
        rw [abs_le] at h1 h2
        gcongr; linarith
    _ = 1 / (24 * z.im ^ 2) := by
        have : z.im ^ 2 ≠ 0 := by positivity
        field_simp; ring

lemma summable_hT {z : ℂ} (hz : z.im ≠ 0) : Summable fun k : ℕ => hT (z + k) :=
  Summable.of_norm (summable_of_sum_range_le (fun _ => norm_nonneg _) (sum_norm_hT_le hz))

lemma norm_tsum_hT_le {z : ℂ} (hz : z.im ≠ 0) : ‖∑' k : ℕ, hT (z + k)‖ ≤ 1 / (24 * z.im ^ 2) :=
  (norm_tsum_le_tsum_norm (summable_of_sum_range_le (fun _ => norm_nonneg _) (sum_norm_hT_le hz))).trans
    (Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) (sum_norm_hT_le hz))

/-- The Stirling remainder `θ(z) = 1/(12z) + Σ_{k≥0} h(z+k)` (equal to Gudermann's series `Σ g(z+k)`). -/
noncomputable def theta (z : ℂ) : ℂ := 1 / (12 * z) + ∑' k : ℕ, hT (z + k)

/-- Explicit bound, every real part: `‖θ(z)‖ ≤ 1/(12|Im z|) + 1/(24 (Im z)²)`. -/
theorem norm_theta_le {z : ℂ} (hz : z.im ≠ 0) :
    ‖theta z‖ ≤ 1 / (12 * |z.im|) + 1 / (24 * z.im ^ 2) := by
  have hz0 : z ≠ 0 := fun h => hz (by simp [h])
  refine (norm_add_le _ _).trans (add_le_add ?_ (norm_tsum_hT_le hz))
  rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat]
  gcongr
  exact Complex.abs_im_le_norm z

/-- HB main.tex (eq:vertical-stirling): `‖θ(z)‖ < 1/(12(v₀ − 1))` for `v₀ = |Im z| > 1`. -/
theorem norm_theta_lt {z : ℂ} (hz : 1 < |z.im|) : ‖theta z‖ < 1 / (12 * (|z.im| - 1)) := by
  have hz0 : z.im ≠ 0 := fun h => by simp [h] at hz; linarith
  refine (norm_theta_le hz0).trans_lt ?_
  set v := |z.im| with hv
  have hsq : z.im ^ 2 = v ^ 2 := (sq_abs _).symm
  rw [hsq]
  have hv1 : 0 < v - 1 := by linarith
  have hv0 : 0 < v := by linarith
  rw [div_add_div _ _ (by positivity) (by positivity), div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos hv0 hv1, mul_pos (mul_pos hv0 hv0) hv1]

/-! ### `Γ(z) = exp((z − 1/2) Log z − z + log(2π)/2 + θ(z))` from Euler's limit -/

/-- Summation by parts: `Σ_{j≤n} Log(z+j) = (z+n+1/2) Log(z+n) − (z−1/2) Log z − n − Σ_{k<n} g(z+k)`. -/
lemma sum_log_eq (z : ℂ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), log (z + j) =
      (z + n + 1 / 2) * log (z + n) - (z - 1 / 2) * log z - n - ∑ k ∈ Finset.range n, gT (z + k) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, gT]
    push_cast
    rw [add_assoc z (n : ℂ) 1]
    ring

lemma GammaSeq_eq_exp {z : ℂ} (hz : z.im ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    GammaSeq z n = cexp (z * (Real.log n : ℂ) + (Real.log (n ! : ℕ) : ℂ)
      - ∑ j ∈ Finset.range (n + 1), log (z + j)) := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hj : ∀ j : ℕ, z + j ≠ 0 := fun j => by simpa using ne0 hz j
  rw [GammaSeq, exp_sub, exp_add, exp_sum, cpow_def_of_ne_zero hn', natCast_log, natCast_log,
    exp_log (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n))]
  congr 1
  · rw [mul_comm z]
  · exact Finset.prod_congr rfl fun j _ => (exp_log (hj j)).symm

/-- `log n! − (n + 1/2) log n + n → log(2π)/2` (Mathlib's Stirling). -/
lemma tendsto_log_factorial :
    Tendsto (fun n : ℕ => Real.log (n ! : ℕ) - (n + 1 / 2) * Real.log n + n) atTop
      (𝓝 (Real.log (2 * π) / 2)) := by
  have h := ((Real.continuousAt_log (by positivity : √π ≠ 0)).tendsto.comp
    Stirling.tendsto_stirlingSeq_sqrt_pi).add_const (1 / 2 * Real.log 2)
  have hlim : Real.log √π + 1 / 2 * Real.log 2 = Real.log (2 * π) / 2 := by
    rw [Real.log_sqrt (by positivity), Real.log_mul (by norm_num) (by positivity)]; ring
  rw [hlim] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [Function.comp, Stirling.log_stirlingSeq_formula]
  rw [Real.log_mul (by norm_num) hn0.ne', Real.log_div hn0.ne' (Real.exp_pos 1).ne', Real.log_exp]
  ring

/-- `(z + n + 1/2)(Log(z+n) − log n) → z`. -/
lemma tendsto_log_shift {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (fun n : ℕ => (z + n + 1 / 2) * (log (z + n) - (Real.log n : ℂ))) atTop (𝓝 z) := by
  have hz0 : z ≠ 0 := by simpa using ne0 hz 0
  have hu : Tendsto (fun n : ℕ => z / n) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_const_div_atTop_nhds_zero_nat z, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_ne_zero hz0 (Nat.cast_ne_zero.2 (by omega))
  have hd : HasDerivAt log 1 1 := by
    simpa using hasDerivAt_log (by simp : (1 : ℂ) ∈ slitPlane)
  have hs := hd.tendsto_slope_zero.comp hu
  have hc : Tendsto (fun n : ℕ => z + z * (z + 1 / 2) * (1 / (n : ℂ))) atTop (𝓝 z) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (1 : ℂ)).const_mul (z * (z + 1 / 2)) |>.const_add z
  have := hc.mul hs
  rw [mul_one] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h1 : (1 : ℂ) + z / n ≠ 0 := by
    have := ne0 hz n
    contrapose! this
    have : z + n = n * (1 + z / n) := by field_simp; ring
    simp_all
  have hsplit : log (z + n) = (Real.log n : ℂ) + log (1 + z / n) := by
    rw [← log_ofReal_mul hn0 h1]; congr 1; push_cast; field_simp; ring
  simp only [Function.comp, log_one, sub_zero, smul_eq_mul, hsplit, add_sub_cancel_left]
  field_simp
  ring

/-- The partial Gudermann sums converge to `θ(z)`. -/
lemma tendsto_sum_gT {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, gT (z + k)) atTop (𝓝 (theta z)) := by
  have hj : ∀ j : ℕ, z + j ≠ 0 := fun j => by simpa using ne0 hz j
  have hf : Tendsto (fun n : ℕ => 1 / (12 * (z + n))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (z / n + 1)⁻¹ * (1 / (n : ℂ)) / 12) atTop (𝓝 ((0 + 1)⁻¹ * 0 / 12)) :=
      ((((tendsto_const_div_atTop_nhds_zero_nat z).add_const 1).inv₀ (by norm_num)).mul
        (tendsto_const_div_atTop_nhds_zero_nat (1 : ℂ))).div_const 12
    simp only [zero_add, inv_one, mul_zero, zero_div] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have h2 : z / n + 1 ≠ 0 := by
      intro h; apply hj n; field_simp at h; linear_combination h
    field_simp
  have hS := (summable_hT hz).hasSum.tendsto_sum_nat
  have := ((hf.const_sub (1 / (12 * z))).add hS)
  simp only [sub_zero] at this
  refine this.congr' (Eventually.of_forall fun n => ?_)
  have hg : ∀ k : ℕ, gT (z + (k : ℂ)) = (1 / (12 * (z + (k : ℂ))) - 1 / (12 * (z + ((k + 1 : ℕ) : ℂ))))
      + hT (z + (k : ℂ)) := by
    intro k; simp only [hT]; push_cast; rw [add_assoc]; ring
  have hsum : ∑ k ∈ Finset.range n, gT (z + (k : ℂ)) = (1 / (12 * z) - 1 / (12 * (z + (n : ℂ))))
      + ∑ k ∈ Finset.range n, hT (z + (k : ℂ)) := by
    rw [Finset.sum_congr rfl (fun k _ => hg k), Finset.sum_add_distrib,
      Finset.sum_range_sub' (fun k : ℕ => 1 / (12 * (z + (k : ℂ))))]
    simp
  exact hsum.symm

/-- **Stirling's formula with the Gudermann remainder**, valid for every `z` off the real axis:
`Γ(z) = exp((z − 1/2) Log z − z + log(2π)/2 + θ(z))`. -/
theorem Gamma_eq_exp {z : ℂ} (hz : z.im ≠ 0) :
    Gamma z = cexp ((z - 1 / 2) * log z - z + (Real.log (2 * π) / 2 : ℝ) + theta z) := by
  have hE : Tendsto (fun n : ℕ => (z - 1 / 2) * log z + ∑ k ∈ Finset.range n, gT (z + k)
      + ((Real.log (n ! : ℕ) - (n + 1 / 2) * Real.log n + n : ℝ) : ℂ)
      - (z + n + 1 / 2) * (log (z + n) - (Real.log n : ℂ))) atTop
      (𝓝 ((z - 1 / 2) * log z + theta z + ((Real.log (2 * π) / 2 : ℝ) : ℂ) - z)) :=
    ((((tendsto_sum_gT hz).const_add _).add
      ((continuous_ofReal.tendsto _).comp tendsto_log_factorial)).sub (tendsto_log_shift hz))
  have hG : Tendsto (GammaSeq z) atTop
      (𝓝 (cexp ((z - 1 / 2) * log z + theta z + ((Real.log (2 * π) / 2 : ℝ) : ℂ) - z))) := by
    refine ((continuous_exp.tendsto _).comp hE).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [GammaSeq_eq_exp hz (by omega), Function.comp, sum_log_eq]
    congr 1
    push_cast
    ring
  rw [tendsto_nhds_unique (GammaSeq_tendsto_Gamma z) hG]
  congr 1
  ring

/-- HB arXiv:2610.12803 main.tex:300-319, eq. (vertical-stirling), in the form it is used: for
`v₀ = |Im z| > 1` and every real part, `Γ(z) = exp((z − 1/2) Log z − z + log(2π)/2 + θ)` with
`|θ| < 1/(12(v₀ − 1))`. -/
theorem vertical_stirling {z : ℂ} (hz : 1 < |z.im|) :
    ∃ θ : ℂ, ‖θ‖ < 1 / (12 * (|z.im| - 1)) ∧
      Gamma z = cexp ((z - 1 / 2) * log z - z + (Real.log (2 * π) / 2 : ℝ) + θ) := by
  have hz0 : z.im ≠ 0 := fun h => by simp [h] at hz; linarith
  exact ⟨theta z, norm_theta_lt hz, Gamma_eq_exp hz0⟩

end HardyOmegaFC.Vendor.Stirling

end
-- ===== end HardyOmegaFC.Vendor.HeatFlowStirling =====


/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 6a380f0c4658c04a420a9eb00b1ed62a1e3fde01 (tag v4.32.2), file
PrimeNumberTheoremAnd/Auxiliary.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Local modifications: none besides this header (upstream has no blueprint annotations
or intra-project imports in this file).
Re-ported from the
v4.29.0 port (commit 10e1218932db7e2432aa5881d750acb819e91f19) when the project
moved to Lean v4.32.2 / Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
Modified 2026 by Anthropic PBC.
-/
section
namespace Complex

end Complex

lemma DifferentiableAt.comp_ofReal {e : ℂ → ℂ} {z : ℝ} (hf : DifferentiableAt ℂ e z) :
    DifferentiableAt ℝ (fun x : ℝ ↦ e x) z :=
  hf.hasDerivAt.comp_ofReal.differentiableAt

lemma deriv.comp_ofReal {e : ℂ → ℂ} {z : ℝ} (hf : DifferentiableAt ℂ e z) :
    deriv (fun x : ℝ ↦ e x) z = deriv e z :=
  hf.hasDerivAt.comp_ofReal.deriv

lemma Differentiable.comp_ofReal {e : ℂ → ℂ} (h : Differentiable ℂ e) :
    Differentiable ℝ (fun x : ℝ ↦ e x) :=
  fun _ ↦ h.differentiableAt.comp_ofReal

end
/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 6a380f0c4658c04a420a9eb00b1ed62a1e3fde01 (tag v4.32.2), file
PrimeNumberTheoremAnd/ResidueCalcOnRectangles.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Local modifications: removed the Architect blueprint tooling (import Architect,
blueprint_comment blocks, @[blueprint ...] attributes) and redirected intra-project
imports to Zeta23.FromPNTPlus.*.
Re-ported from the
v4.29.0 port (commit 10e1218932db7e2432aa5881d750acb819e91f19) when the project
moved to Lean v4.32.2 / Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
Modified 2026 by Anthropic PBC.
-/

abbrev HolomorphicOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : ℂ → E) (s : Set ℂ) := DifferentiableOn ℂ f s

/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 6a380f0c4658c04a420a9eb00b1ed62a1e3fde01 (tag v4.32.2), file
PrimeNumberTheoremAnd/EulerMaclaurin.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Local modifications: none (verbatim copy).
New in the v4.32.2 port set: upstream split this file's content (the first-order
Euler–Maclaurin section: B1 ... sum_eq_integral_add_integral_deriv) out of
PrimeNumberTheoremAnd/Mertens.lean, where our original v4.29.0 port carried it
inside Zeta23/FromPNTPlus/Mertens.lean; that file now imports this one instead.
Added when the project moved to Lean v4.32.2 / Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
Modified 2026 by Anthropic PBC.
-/
section
open Finset Interval MeasureTheory

variable {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜} {a b : ℝ}

noncomputable def B1 (x : ℝ) : ℝ := x - ⌊x⌋₊ - 1 / 2

lemma abs_B1_le_half {x : ℝ} (hx : 0 ≤ x) : |B1 x| ≤ 1 / 2 := by
  unfold B1
  refine abs_le.mpr ⟨?_, ?_⟩
  · grind [Nat.floor_le hx]
  · grind [Nat.lt_succ_floor x]

lemma integral_deriv_mul_add_const (c : 𝕜) (hab : a ≤ b) (h_int : IntervalIntegrable (deriv f) volume a b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t) :
    ∫ t in a..b, (t + c) * deriv f t = (b + c) * f b - (a + c) * f a - ∫ t in a..b, f t := by
  rw [← Set.uIcc_of_le hab] at hf_diff
  have : ∀ t ∈ [[a, b]], HasDerivAt (fun (t : ℝ) ↦ t + c) 1 t := by
    intro t ht
    simp only [hasDerivAt_add_const_iff]
    convert! ContinuousLinearMap.hasDerivAt (RCLike.ofRealCLM (K := 𝕜)) using 1
    simp
  replace hf_diff := fun t ht ↦ (hf_diff t ht).hasDerivAt
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul this hf_diff (by simp) h_int]
  simp

lemma intervalIntegrable_deriv_mul_B1 (ha : 0 ≤ a) (hab : a ≤ b) (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    IntervalIntegrable (fun t ↦ deriv f t * B1 t) volume a b := by
  refine IntervalIntegrable.continuousOn_mul ?_ h_cont
  rw [intervalIntegrable_iff']
  apply MeasureTheory.Measure.integrableOn_of_bounded (by simp) (by unfold B1; fun_prop) (M := 1 / 2)
  filter_upwards [self_mem_ae_restrict (by measurability)] with x hx
  rw [Set.uIcc_of_le hab, Set.mem_Icc] at hx
  norm_cast
  exact abs_B1_le_half (by linarith)

lemma integral_deriv_mul_floor_add_one (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t) (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    ∫ t in a..b, deriv f t * (⌊t⌋₊ + 1) = (b + 1 / 2) * f b - (a + 1 / 2) * f a - (∫ t in a..b, f t) - ∫ t in a..b, deriv f t * B1 t := by
  calc
  _ = ∫ t in a..b, (deriv f t * (t + 1 / 2) -deriv f t * B1 t) := by
    congr
    ext
    simp only [B1]
    push_cast
    ring
  _ = (∫ t in a..b, deriv f t * (t + 1 / 2)) - ∫ t in a..b, deriv f t * B1 t := by
    exact intervalIntegral.integral_sub (ContinuousOn.intervalIntegrable (by fun_prop)) (intervalIntegrable_deriv_mul_B1 ha hab h_cont)
  _ = _ := by
    conv => lhs; arg 1; arg 1; ext; rw [mul_comm]
    rw [integral_deriv_mul_add_const _ hab h_cont.intervalIntegrable hf_diff]

theorem sum_eq_integral_add_integral_deriv (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k =
      f a * B1 a - f b * B1 b + (∫ t in a..b, f t) + ∫ t in a..b, deriv f t * B1 t  := by
  have := sum_mul_eq_sub_sub_integral_mul (fun _ ↦ 1) ha hab hf_diff (Set.uIcc_of_le hab ▸ h_cont).integrableOn_Icc
  simp only [mul_one, sum_const, Nat.card_Icc, tsub_zero, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one] at this
  rw [this, ← intervalIntegral.integral_of_le hab]
  rw [integral_deriv_mul_floor_add_one ha hab hf_diff h_cont]
  unfold B1
  push_cast
  ring

end

/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 6a380f0c4658c04a420a9eb00b1ed62a1e3fde01 (tag v4.32.2), file
PrimeNumberTheoremAnd/ZetaBounds.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Local modifications: removed the Architect blueprint tooling (import Architect,
blueprint_comment blocks, @[blueprint ...] attributes), redirected intra-project
imports to Zeta23.FromPNTPlus.*, and added a (name := ...) tag to the local notation.
Re-ported from the
v4.29.0 port (commit 10e1218932db7e2432aa5881d750acb819e91f19) when the project
moved to Lean v4.32.2 / Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
Modified 2026 by Anthropic PBC.
-/
section
open Complex Topology Filter Interval Set Asymptotics

lemma div_cpow_eq_cpow_neg (a x s : ℂ) : a / x ^ s = a * x ^ (-s) := by
  rw [div_eq_mul_inv, cpow_neg]

lemma div_rpow_eq_rpow_neg (a x s : ℝ) (hx : 0 ≤ x) : a / x ^ s = a * x ^ (-s) := by
  rw [div_eq_mul_inv, Real.rpow_neg hx]

noncomputable def riemannZeta0 (N : ℕ) (s : ℂ) : ℂ :=
  (∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ s) +
  (- N ^ (1 - s)) / (1 - s) + (- N ^ (-s)) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (s + 1)

lemma riemannZeta0_apply (N : ℕ) (s : ℂ) : riemannZeta0 N s =
    (∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ s) +
    ((- N ^ (1 - s)) / (1 - s) + (- N ^ (-s)) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1))) := by
  simp_rw [riemannZeta0, div_cpow_eq_cpow_neg]; ring

lemma Real.differentiableAt_cpow_const_of_ne (s : ℂ) {x : ℝ} (xpos : 0 < x) :
    DifferentiableAt ℝ (fun (x : ℝ) ↦ (x : ℂ) ^ s) x := by
  apply DifferentiableAt.comp_ofReal (e := fun z ↦ z ^ s)
  apply DifferentiableAt.cpow (by simp) (by simp) (by simp [xpos])

lemma Complex.one_div_cpow_eq {s : ℂ} {x : ℝ} (x_ne : x ≠ 0) :
    1 / (x : ℂ) ^ s = (x : ℂ) ^ (-s) := by
  refine (eq_one_div_of_mul_eq_one_left ?_).symm
  rw [← cpow_add _ _ <| mod_cast x_ne, neg_add_cancel, cpow_zero]

lemma sum_eq_int_deriv {φ : ℝ → ℂ} {a b : ℝ} (apos : 0 ≤ a) (a_lt_b : a < b)
    (φDiff : ∀ x ∈ [[a, b]], HasDerivAt φ (deriv φ x) x)
    (derivφCont : ContinuousOn (deriv φ) [[a, b]]) :
    ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, φ n =
      (∫ x in a..b, φ x) + (⌊b⌋₊ + 1 / 2 - b) * φ b - (⌊a⌋₊ + 1 / 2 - a) * φ a
        - ∫ x in a..b, (⌊x⌋ + 1 / 2 - x) * deriv φ x := by
  rw [uIcc_of_le a_lt_b.le] at φDiff
  convert sum_eq_integral_add_integral_deriv apos a_lt_b.le (fun t ht ↦ (φDiff t ht).differentiableAt) derivφCont using 1
  unfold B1
  push_cast
  suffices ∫ (x : ℝ) in a..b, (↑⌊x⌋ + 1 / 2 - ↑x) * deriv φ x = -∫ (t : ℝ) in a..b, deriv φ t * (↑t - ↑⌊t⌋₊ - 1 / 2) by
    rw [this]
    ring_nf!
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le a_lt_b.le, mem_Icc] at hx
  rw [← Int.natCast_floor_eq_floor (by linarith)]
  norm_cast
  push_cast
  ring

lemma xpos_of_uIcc {a b : ℕ} (ha : a ∈ Ioo 0 b) {x : ℝ} (x_in : x ∈ [[(a : ℝ), b]]) :
    0 < x := by
  rw [uIcc_of_le (by exact_mod_cast ha.2.le), mem_Icc] at x_in
  linarith [(by exact_mod_cast ha.1 : (0 : ℝ) < a)]

lemma ZetaSum_aux1₁ {a b : ℕ} {s : ℂ} (s_ne_one : s ≠ 1) (ha : a ∈ Ioo 0 b) :
    (∫ (x : ℝ) in a..b, 1 / (x : ℂ) ^ s) =
    (b ^ (1 - s) - a ^ (1 - s)) / (1 - s) := by
  convert integral_cpow (a := a) (b := b) (r := -s) ?_ using 1
  · refine intervalIntegral.integral_congr fun x hx ↦ one_div_cpow_eq ?_
    exact (xpos_of_uIcc ha hx).ne'
  · norm_cast; ring_nf
  · right; refine ⟨(by grind), ?_⟩
    exact fun hx ↦ (lt_self_iff_false 0).mp <| xpos_of_uIcc ha hx

lemma ZetaSum_aux1φDiff {s : ℂ} {x : ℝ} (xpos : 0 < x) :
    HasDerivAt (fun (t : ℝ) ↦ 1 / (t : ℂ) ^ s) (deriv (fun (t : ℝ) ↦ 1 / (t : ℂ) ^ s) x) x := by
  exact hasDerivAt_deriv_iff.mpr <|
    DifferentiableAt.div (differentiableAt_const _)
      (Real.differentiableAt_cpow_const_of_ne s xpos) (by simp [cpow_eq_zero_iff, xpos.ne'])

lemma ZetaSum_aux1φderiv {s : ℂ} (s_ne_zero : s ≠ 0) {x : ℝ} (xpos : 0 < x) :
    deriv (fun (t : ℝ) ↦ 1 / (t : ℂ) ^ s) x = (fun (x : ℝ) ↦ -s * (x : ℂ) ^ (-(s + 1))) x := by
  let r := -s - 1
  have r_add1_ne_zero : r + 1 ≠ 0 := fun hr ↦ by simp [neg_ne_zero.mpr s_ne_zero, r] at hr
  have r_ne_neg1 : r ≠ -1 := fun hr ↦ (hr ▸ r_add1_ne_zero) <| by norm_num
  have hasDeriv := hasDerivAt_ofReal_cpow_const' xpos.ne' r_ne_neg1
  have := hasDeriv.deriv ▸ deriv_const_mul (-s) (hasDeriv).differentiableAt
  convert! this using 2
  · ext y
    by_cases y_zero : (y : ℂ) = 0
    · simp only [y_zero, ne_eq, s_ne_zero, not_false_eq_true, zero_cpow, div_zero,
      r_add1_ne_zero, zero_div, mul_zero]
    · have : (y : ℂ) ^ s ≠ 0 := fun hy ↦ y_zero ((cpow_eq_zero_iff _ _).mp hy).1
      simp only [one_div, sub_add_cancel, cpow_neg, neg_mul, r]
      field_simp
  · simp only [r]
    ring_nf

lemma ZetaSum_aux1derivφCont {s : ℂ} (s_ne_zero : s ≠ 0) {a b : ℕ} (ha : a ∈ Ioo 0 b) :
    ContinuousOn (deriv (fun (t : ℝ) ↦ 1 / (t : ℂ) ^ s)) [[a, b]] := by
  have : EqOn _ (fun (t : ℝ) ↦ -s * (t : ℂ) ^ (-(s + 1))) [[a, b]] :=
    fun x hx ↦ ZetaSum_aux1φderiv s_ne_zero <| xpos_of_uIcc ha hx
  refine continuous_ofReal.continuousOn.cpow_const ?_ |>.const_smul (c := -s) |>.congr this
  exact fun x hx ↦ ofReal_mem_slitPlane.mpr <| xpos_of_uIcc ha hx

lemma ZetaSum_aux1 {a b : ℕ} {s : ℂ} (s_ne_one : s ≠ 1) (s_ne_zero : s ≠ 0) (ha : a ∈ Ioo 0 b) :
    ∑ n ∈ Finset.Ioc a b, 1 / (n : ℂ) ^ s =
    (b ^ (1 - s) - a ^ (1 - s)) / (1 - s) + 1 / 2 * (1 / b ^ (s)) - 1 / 2 * (1 / a ^ s)
      + s * ∫ x in a..b, (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)) := by
  let φ := fun (x : ℝ) ↦ 1 / (x : ℂ) ^ s
  let φ' := fun (x : ℝ) ↦ -s * (x : ℂ) ^ (-(s + 1))
  have xpos : ∀ x ∈ [[(a : ℝ), b]], 0 < x := fun x hx ↦ xpos_of_uIcc ha hx
  have φDiff : ∀ x ∈ [[(a : ℝ), b]], HasDerivAt φ (deriv φ x) x :=
    fun x hx ↦ ZetaSum_aux1φDiff (xpos x hx)
  have φderiv : ∀ x ∈ [[(a : ℝ), b]], deriv φ x = φ' x := by
    exact fun x hx ↦ ZetaSum_aux1φderiv s_ne_zero (xpos x hx)
  have derivφCont : ContinuousOn (deriv φ) [[a, b]] := ZetaSum_aux1derivφCont s_ne_zero ha
  convert sum_eq_int_deriv (by linarith) (by exact_mod_cast ha.2) φDiff derivφCont using 1
  · congr <;> simp only [Nat.floor_natCast]
  · rw [Nat.floor_natCast, Nat.floor_natCast, ← intervalIntegral.integral_const_mul]
    simp_rw [mul_div, ← mul_div, φ, ZetaSum_aux1₁ s_ne_one ha]
    conv => rhs; rw [sub_eq_add_neg]
    congr; any_goals norm_cast; simp only [one_div, add_sub_cancel_left]
    rw [← intervalIntegral.integral_neg, intervalIntegral.integral_congr]
    simp only [φ, one_div] at φderiv
    intro x hx; simp_rw [φderiv x hx, φ']; ring_nf

lemma ZetaSum_aux1_1' {a b x : ℝ} (apos : 0 < a) (hx : x ∈ Icc a b) : 0 < x :=
  lt_of_lt_of_le apos hx.1

lemma ZetaSum_aux1_1 {a b x : ℝ} (apos : 0 < a) (a_lt_b : a < b) (hx : x ∈ [[a, b]]) : 0 < x :=
  lt_of_lt_of_le apos (uIcc_of_le a_lt_b.le ▸ hx).1

lemma ZetaSum_aux1_2 {a b : ℝ} {c : ℝ} (apos : 0 < a) (a_lt_b : a < b)
    (h : c ≠ 0 ∧ 0 ∉ [[a, b]]) :
    ∫ (x : ℝ) in a..b, 1 / x ^ (c+1) = (a ^ (-c) - b ^ (-c)) / c := by
  rw [(by ring : (a ^ (-c) - b ^ (-c)) / c = (b ^ (-c) - a ^ (-c)) / (-c))]
  have := integral_rpow (a := a) (b := b) (r := -c-1) (Or.inr ⟨by simp [h.1], h.2⟩)
  simp only [sub_add_cancel] at this
  rw [← this]
  apply intervalIntegral.integral_congr
  intro x hx
  have : 0 ≤ x := (ZetaSum_aux1_1 apos a_lt_b hx).le
  simp [div_rpow_eq_rpow_neg _ _ _ this, sub_eq_add_neg, add_comm]

lemma ZetaSum_aux1_3 (x : ℝ) : ‖(⌊x⌋ + 1/2 - x)‖ ≤ 1/2 :=
  abs_le.mpr ⟨(by linarith [Int.lt_floor_add_one x]), (by linarith [Int.floor_le x])⟩

lemma ZetaSum_aux1_4' (x : ℝ) (hx : 0 < x) (s : ℂ) :
      ‖(⌊x⌋ + 1 / 2 - (x : ℝ)) / (x : ℂ) ^ (s + 1)‖ =
      ‖⌊x⌋ + 1 / 2 - x‖ / x ^ ((s + 1).re) := by
  simp_rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx, ← norm_real]
  simp

lemma ZetaSum_aux1_4 {a b : ℝ} (apos : 0 < a) (a_lt_b : a < b) {s : ℂ} :
  ∫ (x : ℝ) in a..b, ‖(↑⌊x⌋ + (1 : ℝ) / 2 - ↑x) / (x : ℂ) ^ (s + 1)‖ =
    ∫ (x : ℝ) in a..b, |⌊x⌋ + 1 / 2 - x| / x ^ (s + 1).re := by
  apply intervalIntegral.integral_congr
  exact fun x hx ↦ ZetaSum_aux1_4' x (ZetaSum_aux1_1 apos a_lt_b hx) s

lemma ZetaSum_aux1_5a {a b : ℝ} (apos : 0 < a) {s : ℂ} (x : ℝ)
  (h : x ∈ Icc a b) : |↑⌊x⌋ + 1 / 2 - x| / x ^ (s.re + 1) ≤ 1 / x ^ (s.re + 1) := by
  apply div_le_div_of_nonneg_right _ _
  · exact le_trans (ZetaSum_aux1_3 x) (by norm_num)
  · apply Real.rpow_nonneg <| le_of_lt (ZetaSum_aux1_1' apos h)

lemma ZetaSum_aux1_5b {a b : ℝ} (apos : 0 < a) (a_lt_b : a < b) {s : ℂ} (σpos : 0 < s.re) :
  IntervalIntegrable (fun u ↦ 1 / u ^ (s.re + 1)) MeasureTheory.volume a b := by
  refine continuousOn_const.div ?_ ?_ |>.intervalIntegrable_of_Icc (le_of_lt a_lt_b)
  · exact continuousOn_id.rpow_const fun x hx ↦ Or.inl (ne_of_gt <| ZetaSum_aux1_1' apos hx)
  · exact fun x hx h ↦ by rw [Real.rpow_eq_zero] at h <;> linarith [ZetaSum_aux1_1' apos hx]

open MeasureTheory

lemma measurable_floor_add_half_sub : Measurable fun (u : ℝ) ↦ ↑⌊u⌋ + 1 / 2 - u := by
  refine Measurable.add ?_ measurable_const |>.sub measurable_id
  exact Measurable.comp (by exact fun _ _ ↦ trivial) Int.measurable_floor

open MeasureTheory

lemma ZetaSum_aux1_5c {a b : ℝ} {s : ℂ} :
    let g : ℝ → ℝ := fun u ↦ |↑⌊u⌋ + 1 / 2 - u| / u ^ (s.re + 1);
    AEStronglyMeasurable g
      (Measure.restrict volume (Ι a b)) := by
  intro
  refine (Measurable.div ?_ <| measurable_id.pow_const _).aestronglyMeasurable
  exact _root_.continuous_abs.measurable.comp measurable_floor_add_half_sub

lemma ZetaSum_aux1_5d {a b : ℝ} (apos : 0 < a) (a_lt_b : a < b) {s : ℂ} (σpos : 0 < s.re) :
  IntervalIntegrable (fun u ↦ |↑⌊u⌋ + 1 / 2 - u| / u ^ (s.re + 1)) MeasureTheory.volume a b := by
  set g : ℝ → ℝ := (fun u ↦ |↑⌊u⌋ + 1 / 2 - u| / u ^ (s.re + 1))
  apply ZetaSum_aux1_5b apos a_lt_b σpos |>.mono_fun ZetaSum_aux1_5c ?_
  filter_upwards with x
  simp only [Real.norm_eq_abs, one_div, norm_inv, abs_div, _root_.abs_abs]
  conv => rw [div_eq_mul_inv, ← one_div]; rhs; rw [← one_mul |x ^ (s.re + 1)|⁻¹]
  refine mul_le_mul ?_ (le_refl _) (by simp) <| by norm_num
  exact le_trans (ZetaSum_aux1_3 x) <| by norm_num

lemma ZetaSum_aux1_5 {a b : ℝ} (apos : 0 < a) (a_lt_b : a < b) {s : ℂ} (σpos : 0 < s.re) :
  ∫ (x : ℝ) in a..b, |⌊x⌋ + 1 / 2 - x| / x ^ (s.re + 1) ≤
    ∫ (x : ℝ) in a..b, 1 / x ^ (s.re + 1) := by
  apply intervalIntegral.integral_mono_on (le_of_lt a_lt_b) ?_ ?_
  · exact ZetaSum_aux1_5a apos
  · exact ZetaSum_aux1_5d apos a_lt_b σpos
  · exact ZetaSum_aux1_5b apos a_lt_b σpos

lemma ZetaBnd_aux1a {a b : ℝ} (apos : 0 < a) (a_lt_b : a < b) {s : ℂ} (σpos : 0 < s.re) :
    ∫ x in a..b, ‖(⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (s + 1)‖ ≤
      (a ^ (-s.re) - b ^ (-s.re)) / s.re := by
  calc
    _ = ∫ x in a..b, |(⌊x⌋ + 1 / 2 - x)| / x ^ (s+1).re := ZetaSum_aux1_4 apos a_lt_b
    _ ≤ ∫ x in a..b, 1 / x ^ (s.re + 1) := ZetaSum_aux1_5 apos a_lt_b σpos
    _ = (a ^ (-s.re) - b ^ (-s.re)) / s.re := ?_
  refine ZetaSum_aux1_2 (c := s.re) apos a_lt_b ⟨ne_of_gt σpos, ?_⟩
  exact fun h ↦ (lt_self_iff_false 0).mp <| ZetaSum_aux1_1 apos a_lt_b h

lemma Finset.Ioc_eq_Ico (M N : ℕ) : Finset.Ioc N M = Finset.Ico (N + 1) (M + 1) := by
  ext a; simp only [Finset.mem_Ioc, Finset.mem_Ico]; constructor <;> intro ⟨h₁, h₂⟩ <;> omega

lemma finsetSum_tendsto_tsum {N : ℕ} {f : ℕ → ℂ} (hf : Summable f) :
    Tendsto (fun (k : ℕ) ↦ ∑ n ∈ Finset.Ico N k, f n) atTop (𝓝 (∑' (n : ℕ), f (n + N))) := by
  have := Summable.hasSum_iff_tendsto_nat hf (m := ∑' (n : ℕ), f n) |>.mp hf.hasSum
  have const := tendsto_const_nhds (α := ℕ) (x := ∑ i ∈ Finset.range N, f i) (f := atTop)
  have := Filter.Tendsto.sub this const
  rw [← hf.sum_add_tsum_nat_add N, add_comm, add_sub_cancel_right] at this
  apply this.congr'
  filter_upwards [Filter.mem_atTop (N + 1)]
  intro M hM
  rw [Finset.sum_Ico_eq_sub]
  linarith

lemma Complex.cpow_tendsto {s : ℂ} (s_re_gt : 1 < s.re) :
    Tendsto (fun (x : ℕ) ↦ (x : ℂ) ^ (1 - s)) atTop (𝓝 0) := by
  have one_sub_s_re_ne : (1 - s).re ≠ 0 := by simp only [sub_re, one_re]; linarith
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [Complex.norm_natCast_cpow_of_re_ne_zero _ (one_sub_s_re_ne)]
  rw [(by simp only [sub_re, one_re, neg_sub] : (1 - s).re = - (s - 1).re)]
  apply (tendsto_rpow_neg_atTop _).comp tendsto_natCast_atTop_atTop; simp [s_re_gt]

lemma Complex.cpow_inv_tendsto {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun (x : ℕ) ↦ ((x : ℂ) ^ s)⁻¹) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_inv, Complex.norm_natCast_cpow_of_re_ne_zero _ <| ne_of_gt hs]
  apply Filter.Tendsto.inv_tendsto_atTop
  exact (tendsto_rpow_atTop hs).comp tendsto_natCast_atTop_atTop

lemma ZetaSum_aux2a : ∃ C, ∀ (x : ℝ), ‖⌊x⌋ + 1 / 2 - x‖ ≤ C := by
  use 1 / 2; exact ZetaSum_aux1_3

lemma ZetaSum_aux3 {N : ℕ} {s : ℂ} (s_re_gt : 1 < s.re) :
    Tendsto (fun k ↦ ∑ n ∈ Finset.Ioc N k, 1 / (n : ℂ) ^ s) atTop
    (𝓝 (∑' (n : ℕ), 1 / (n + N + 1 : ℂ) ^ s)) := by
  let f := fun (n : ℕ) ↦ 1 / (n : ℂ) ^ s
  have hf := summable_one_div_nat_cpow.mpr s_re_gt
  simp_rw [Finset.Ioc_eq_Ico]
  convert finsetSum_tendsto_tsum (f := fun n ↦ f (n + 1)) (N := N) ?_ using 1
  · ext k
    rw [Finset.sum_Ico_add']
  · congr; ext n; simp only [one_div, Nat.cast_add, Nat.cast_one, f]
  · rwa [summable_nat_add_iff (k := 1)]

lemma integrableOn_of_Zeta0_fun {N : ℕ} (N_pos : 0 < N) {s : ℂ} (s_re_gt : 0 < s.re) :
    MeasureTheory.IntegrableOn (fun (x : ℝ) ↦ (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1))) (Ioi N)
    MeasureTheory.volume := by
  obtain ⟨c, hc⟩ := ZetaSum_aux2a
  apply MeasureTheory.Integrable.bdd_mul (c := c) ?_ ?_
  · apply MeasureTheory.ae_of_all
    convert hc; simp only [← Complex.norm_real]; simp
  · apply integrableOn_Ioi_cpow_iff (by positivity) |>.mpr (by simp [s_re_gt])
  · refine Measurable.add ?_ measurable_const |>.sub (by fun_prop) |>.aestronglyMeasurable
    exact Measurable.comp (by exact fun _ _ ↦ trivial) Int.measurable_floor

lemma ZetaSum_aux2 {N : ℕ} (N_pos : 0 < N) {s : ℂ} (s_re_gt : 1 < s.re) :
    ∑' (n : ℕ), 1 / (n + N + 1 : ℂ) ^ s =
    (- N ^ (1 - s)) / (1 - s) - N ^ (-s) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)) := by
  have s_ne_zero : s ≠ 0 := fun hs ↦ by linarith [zero_re ▸ hs ▸ s_re_gt]
  have s_ne_one : s ≠ 1 := fun hs ↦ (lt_self_iff_false _).mp <| one_re ▸ hs ▸ s_re_gt
  apply tendsto_nhds_unique (X := ℂ) (Y := ℕ) (l := atTop)
    (f := fun k ↦ ((k : ℂ) ^ (1 - s) - (N : ℂ) ^ (1 - s)) / (1 - s) +
      1 / 2 * (1 / ↑k ^ s) - 1 / 2 * (1 / ↑N ^ s)
      + s * ∫ (x : ℝ) in (N : ℝ)..k, (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)))
    (b := (- N ^ (1 - s)) / (1 - s) - N ^ (-s) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)))
  · apply Filter.Tendsto.congr'
      (f₁ := fun (k : ℕ) ↦ ∑ n ∈ Finset.Ioc N k, 1 / (n : ℂ) ^ s) (l₁ := atTop)
    · apply Filter.eventually_atTop.mpr
      use N + 1
      intro k hk
      exact ZetaSum_aux1 (a := N) (b := k) s_ne_one s_ne_zero ⟨N_pos, hk⟩
    · exact ZetaSum_aux3 s_re_gt
  · apply (Tendsto.sub ?_ ?_).add (Tendsto.const_mul _ ?_)
    · rw [(by ring : -↑N ^ (1 - s) / (1 - s) = (0 - ↑N ^ (1 - s)) / (1 - s) + 0)]
      apply cpow_tendsto s_re_gt |>.sub_const _ |>.div_const _ |>.add
      simp_rw [mul_comm_div, one_mul, one_div, (by congr; ring : 𝓝 (0 : ℂ) = 𝓝 ((0 : ℂ) / 2))]
      apply Tendsto.div_const <| cpow_inv_tendsto (by positivity)
    · simp_rw [mul_comm_div, one_mul, one_div, cpow_neg]; exact tendsto_const_nhds
    · exact MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a := N)
        (b := (fun (n : ℕ) ↦ (n : ℝ)))
        (integrableOn_of_Zeta0_fun N_pos <| by positivity) tendsto_natCast_atTop_atTop

open MeasureTheory

lemma ZetaBnd_aux1b (N : ℕ) (Npos : 1 ≤ N) {σ t : ℝ} (σpos : 0 < σ) :
    ‖∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ ((σ + t * I) + 1)‖
    ≤ N ^ (-σ) / σ := by
  apply le_trans (by apply norm_integral_le_integral_norm)
  apply le_of_tendsto (x := atTop (α := ℝ)) (f := fun (t : ℝ) ↦ ∫ (x : ℝ) in N..t,
    ‖(⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (σ + t * I + 1)‖) ?_ ?_
  · apply intervalIntegral_tendsto_integral_Ioi (μ := volume) (l := atTop) (b := id)
      (f := fun (x : ℝ) ↦ ‖(⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (σ + t * I + 1)‖) N ?_ ?_ |>.congr' ?_
    · filter_upwards [Filter.mem_atTop ((N : ℝ))]
      intro u hu
      simp only [id_eq, intervalIntegral.integral_of_le hu, norm_div]
      apply setIntegral_congr_fun (by simp)
      intro x hx; beta_reduce
      iterate 2 (rw [norm_cpow_eq_rpow_re_of_pos (by linarith [hx.1])])
      simp
    · apply IntegrableOn.integrable ?_ |>.norm
      convert! integrableOn_of_Zeta0_fun (s := σ + t * I) Npos (by simp [σpos]) using 1
      simp_rw [div_eq_mul_inv, cpow_neg]
    · exact fun ⦃_⦄ a ↦ a
  · filter_upwards [mem_atTop (N + 1 : ℝ)] with t ht
    have : (N ^ (-σ) - t ^ (-σ)) / σ ≤ N ^ (-σ) / σ :=
      div_le_div_iff_of_pos_right σpos |>.mpr (by simp [Real.rpow_nonneg (by linarith)])
    apply le_trans ?_ this
    convert! ZetaBnd_aux1a (a := N) (b := t) (by positivity) (by linarith) ?_ <;> simp [σpos]

lemma isOpen_aux : IsOpen {z : ℂ | z ≠ 1 ∧ 0 < z.re} := by
  refine IsOpen.inter isOpen_ne ?_
  exact isOpen_lt (g := fun (z : ℂ) ↦ z.re) (by continuity) (by continuity)

open MeasureTheory

lemma integrable_log_over_pow {r : ℝ} (rneg : r < 0) {N : ℕ} (Npos : 0 < N) :
    IntegrableOn (fun (x : ℝ) ↦ ‖x ^ (r - 1)‖ * ‖Real.log x‖) <| Ioi N := by
  apply IntegrableOn.mono_set (hst := Set.Ioi_subset_Ici <| le_refl (N : ℝ))
  apply LocallyIntegrableOn.integrableOn_of_isBigO_atTop (g := fun x ↦ x ^ (r / 2 - 1))
  · apply ContinuousOn.abs ?_ |>.mul ?_ |>.locallyIntegrableOn (by simp)
    · apply ContinuousOn.rpow (by fun_prop) (by fun_prop)
      intro x hx; left; contrapose! Npos with h; exact_mod_cast h ▸ mem_Ici.mp hx
    · apply continuous_id.continuousOn.log ?_ |>.abs
      intro x hx; simp only [id_eq]; contrapose! Npos with h; exact_mod_cast h ▸ mem_Ici.mp hx
  · have := isLittleO_log_rpow_atTop (r := -r / 2) (by linarith) |>.isBigO
    rw [Asymptotics.isBigO_iff_eventually, Filter.eventually_atTop] at this
    obtain ⟨C, hC⟩ := this
    have hh := hC C (by simp)
    rw [Asymptotics.isBigO_atTop_iff_eventually_exists]
    have := Filter.eventually_atTop.mp hh
    obtain ⟨x₀, hx₀ ⟩ := this
    filter_upwards [hh, Filter.mem_atTop x₀, Filter.mem_atTop 1]
    intro x hx x_gt x_pos
    use C
    intro y hy
    simp only [norm_mul, Real.norm_eq_abs, _root_.abs_abs]
    simp only [Real.norm_eq_abs] at hx
    have y_pos : 0 < y := by linarith
    have : y ^ (r / 2 - 1) = y ^ (r - 1) * y ^ (-r / 2) := by
      rw [← Real.rpow_add y_pos]; ring_nf
    rw [this, abs_mul]
    have y_gt : y ≥ x₀ := by linarith
    have := hx₀ y y_gt
    simp only [Real.norm_eq_abs] at this
    rw [← mul_assoc, mul_comm C, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hbc := this) (a := |y ^ (r - 1)|) (ha := by simp)
  · have := integrableOn_Ioi_rpow_iff (s := r / 2 - 1) (t := N) (by simp [Npos]) |>.mpr
      (by linarith [rneg])
    exact integrableOn_Ioi_iff_integrableAtFilter_atTop_nhdsWithin.mp this |>.1

open MeasureTheory

lemma integrableOn_of_Zeta0_fun_log {N : ℕ} (Npos : 0 < N) {s : ℂ} (s_re_gt : 0 < s.re) :
    IntegrableOn (fun (x : ℝ) ↦ (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)) * (-Real.log x)) (Ioi N)
    volume := by
  simp_rw [mul_assoc]
  obtain ⟨c, hc⟩ := ZetaSum_aux2a
  apply Integrable.bdd_mul (c := c) ?_ ?_ ?_
  · simp only [neg_add_rev, mul_neg, add_comm, ← sub_eq_add_neg]
    apply integrable_norm_iff ?_ |>.mp ?_ |>.neg
    · apply ContinuousOn.mul ?_ ?_ |>.aestronglyMeasurable (by simp)
      · intro x hx
        apply ContinuousWithinAt.cpow ?_ continuous_const.continuousWithinAt ?_
        · exact RCLike.continuous_ofReal.continuousWithinAt
        · simp only [ofReal_mem_slitPlane]; linarith [mem_Ioi.mp hx]
      · apply RCLike.continuous_ofReal.continuousOn.comp ?_ (mapsTo_image _ _)
        refine continuous_id.continuousOn.log ?_
        intro x hx; simp only [id_eq]; linarith [mem_Ioi.mp hx]
    · simp only [norm_mul, norm_real]
      have := integrable_log_over_pow (r := -s.re) (by linarith) Npos
      apply IntegrableOn.congr_fun this ?_ (by simp)
      intro x hx
      simp only [mul_eq_mul_right_iff, norm_eq_zero, Real.log_eq_zero]
      left
      have xpos : 0 < x := by linarith [mem_Ioi.mp hx]
      simp [norm_cpow_eq_rpow_re_of_pos xpos, Real.abs_rpow_of_nonneg xpos.le,
        abs_eq_self.mpr xpos.le]
  · apply Measurable.add ?_ measurable_const |>.sub (by fun_prop) |>.aestronglyMeasurable
    exact Measurable.comp (fun _ _ ↦ trivial) Int.measurable_floor
  · apply MeasureTheory.ae_of_all
    convert hc with _ x; simp only [← Complex.norm_real]; simp

open MeasureTheory

lemma hasDerivAt_Zeta0Integral {N : ℕ} (Npos : 0 < N) {s : ℂ} (hs : s ∈ {s | 0 < s.re}) :
  HasDerivAt (fun z ↦ ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-z - 1))
    (∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (- s - 1) * (- Real.log x)) s := by
  simp only [mem_setOf_eq] at hs
  set f : ℝ → ℂ := fun x ↦ (⌊x⌋ : ℂ) + 1 / 2 - x
  set F : ℂ → ℝ → ℂ := fun s x ↦ (x : ℂ) ^ (- s - 1) * f x
  set F' : ℂ → ℝ → ℂ := fun s x ↦ (x : ℂ) ^ (- s - 1) * (- Real.log x) * f x
  set ε := s.re / 2
  have ε_pos : 0 < ε := by aesop
  set bound : ℝ → ℝ := fun x ↦ |x ^ (- s.re / 2 - 1)| * |Real.log x|
  let μ : Measure ℝ := volume.restrict (Ioi (N : ℝ))
  have hF_meas : ∀ᶠ (z : ℂ) in 𝓝 s, AEStronglyMeasurable (F z) μ := by
    have : {z : ℂ | 0 < z.re} ∈ 𝓝 s := by
      rw [mem_nhds_iff]
      refine ⟨{z | 0 < z.re}, fun ⦃a⦄ a ↦ a, isOpen_lt continuous_const Complex.continuous_re, hs⟩
    filter_upwards [this] with z hz
    convert! integrableOn_of_Zeta0_fun Npos hz |>.aestronglyMeasurable using 1
    simp only [F, f]; ext x; ring_nf
  have hF_int : Integrable (F s) μ := by
    convert! integrableOn_of_Zeta0_fun Npos hs |>.integrable using 1
    simp only [F, f]; ext x; ring_nf
  have hF'_meas : AEStronglyMeasurable (F' s) μ := by
    convert! integrableOn_of_Zeta0_fun_log Npos hs |>.aestronglyMeasurable using 1
    simp only [F', f]; ext x; ring_nf
  have IoiSubIoi1 : (Ioi (N : ℝ)) ⊆ {x | 1 < x} :=
      fun x hx ↦ lt_of_le_of_lt (by simp only [Nat.one_le_cast]; omega) <| mem_Ioi.mp hx
  have measSetIoi1 : MeasurableSet {x : ℝ | 1 < x} := (isOpen_lt' 1).measurableSet
  have h_bound1 :
    ∀ᵐ (x : ℝ) ∂volume.restrict {x | 1 < x}, ∀ z ∈ Metric.ball s ε, ‖F' z x‖ ≤ bound x := by
    filter_upwards [self_mem_ae_restrict measSetIoi1] with x hx
    intro z hz
    simp only [F', f, bound]
    calc _ = ‖(x : ℂ) ^ (-z - 1)‖ * ‖-(Real.log x)‖ * ‖(⌊x⌋ + 1 / 2 - x)‖ := by
            simp only [mul_neg, one_div, neg_mul, norm_neg, norm_mul, norm_real, Real.norm_eq_abs,
              ← (by simp : (((⌊x⌋ + 2⁻¹ - x) : ℝ) : ℂ) = (⌊x⌋ : ℂ) + 2⁻¹ - ↑x),
              Complex.norm_real]
         _ = ‖x ^ (-z.re - 1)‖ * ‖-(Real.log x)‖ * ‖(⌊x⌋ + 1 / 2 - x)‖ := ?_
         _ = |x ^ (-z.re - 1)| * |(Real.log x)| * |(⌊x⌋ + 1 / 2 - x)| := by simp
         _ ≤ _ := ?_
    · congr! 2
      simp only [Real.norm_eq_abs, norm_cpow_eq_rpow_re_of_pos (by linarith),
        sub_re, neg_re, one_re]
      apply abs_eq_self.mpr ?_ |>.symm
      positivity
    · rw [mul_comm, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right ?_ <| abs_nonneg _
      simp only [Metric.mem_ball, ε, Complex.dist_eq] at hz
      apply le_trans (b := 1 * |x ^ (-z.re - 1)|)
      · apply mul_le_mul_of_nonneg_right (le_trans (ZetaSum_aux1_3 _) (by norm_num)) <| abs_nonneg _
      · simp_rw [one_mul, Real.abs_rpow_of_nonneg (by linarith : 0 ≤ x)]
        apply Real.rpow_le_rpow_of_exponent_le <| le_abs.mpr (by left; exact hx.le)
        have := abs_le.mp <| le_trans (abs_re_le_norm (z-s)) hz.le
        simp only [sub_re, neg_le_sub_iff_le_add, tsub_le_iff_right] at this
        linarith [this.1]
  have h_bound : ∀ᵐ x ∂μ, ∀ z ∈ Metric.ball s ε, ‖F' z x‖ ≤ bound x := by
    apply ae_restrict_of_ae_restrict_of_subset IoiSubIoi1
    exact h_bound1
  have bound_integrable : Integrable bound μ := by
    simp only [bound]
    convert! integrable_log_over_pow (r := -s.re / 2) (by linarith) Npos using 0
  have h_diff : ∀ᵐ x ∂μ, ∀ z ∈ Metric.ball s ε, HasDerivAt (fun w ↦ F w x) (F' z x) z := by
    simp only [F, F', f]
    apply ae_restrict_of_ae_restrict_of_subset IoiSubIoi1
    filter_upwards [h_bound1, self_mem_ae_restrict measSetIoi1] with x _ one_lt_x
    intro z hz
    convert! HasDerivAt.mul_const (c := fun (w : ℂ) ↦ (x : ℂ) ^ (-w-1))
      (c' := (x : ℂ) ^ (-z-1) * -Real.log x) (d := (⌊x⌋ : ℝ) + 1 / 2 - x) ?_ using 1
    convert! HasDerivAt.comp (h := fun w ↦ -w-1) (h' := -1) (h₂ := fun w ↦ x ^ w)
      (h₂' := x ^ (-z-1) * Real.log x) (x := z) ?_ ?_ using 0
    · simp only [mul_neg, mul_one]; congr! 2
    · convert! HasDerivAt.const_cpow (c := (x : ℂ)) (f := fun w ↦ w) (f' := 1) (x := -z-1)
        (hasDerivAt_id _) ?_ using 1
      · simp only [mul_one, mul_eq_mul_left_iff, cpow_eq_zero_iff, ofReal_eq_zero, ne_eq]
        left
        rw [Complex.ofReal_log]
        linarith
      · right
        intro h
        simp only [Metric.mem_ball, ε, Complex.dist_eq,
          neg_eq_iff_eq_neg.mp <| sub_eq_zero.mp h] at hz
        have := (abs_le.mp <| le_trans (abs_re_le_norm (-1-s)) hz.le).1
        simp only [sub_re, neg_re, one_re, neg_le_sub_iff_le_add, le_neg_add_iff_add_le] at this
        linarith
    · apply hasDerivAt_id _ |>.neg |>.sub_const
  convert! (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') (x₀ := s)
    (s := Metric.ball s ε) (bound := bound) (μ := μ) (Metric.ball_mem_nhds s ε_pos)
    hF_meas hF_int hF'_meas h_bound bound_integrable h_diff).2 using 3
  · ext a; simp only [one_div, F, f]; ring_nf
  · simp only [one_div, mul_neg, neg_mul, neg_inj, F', f]; ring_nf

noncomputable def riemannZeta0' (N : ℕ) (s : ℂ) : ℂ :=
    ∑ n ∈ Finset.range (N + 1), -1 / (n : ℂ) ^ s * Real.log n +
    (-N ^ (1 - s) / (1 - s) ^ 2 + Real.log N * N ^ (1 - s) / (1 - s)) +
    Real.log N * N ^ (-s) / 2 +
    (1 * (∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (- s - 1)) +
    s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (- s - 1) * (- Real.log x))

lemma HasDerivAt_neg_cpow_over2 {N : ℕ} (Npos : 0 < N) (s : ℂ) :
    HasDerivAt (fun x : ℂ ↦ -(N : ℂ) ^ (-x) / 2) (-((- Real.log N) * (N : ℂ) ^ (-s)) / 2) s := by
  convert! hasDerivAt_neg' s |>.const_cpow (c := N) (by aesop) |>.neg |>.div_const _ using 1
  simp [mul_comm]

lemma HasDerivAt_cpow_over_var (N : ℕ) {z : ℂ} (z_ne_zero : z ≠ 0) :
    HasDerivAt (fun z ↦ -(N : ℂ) ^ z / z)
      (((N : ℂ) ^ z / z ^ 2) - (Real.log N * N ^ z / z)) z := by
  simp_rw [div_eq_mul_inv]
  convert! HasDerivAt.mul (c := fun z ↦ - (N : ℂ) ^ z) (d := fun z ↦ z⁻¹)
    (c' := - (N : ℂ) ^ z * Real.log N)
    (d' := - (z ^ 2)⁻¹) ?_ ?_ using 1
  · simp only [natCast_log, neg_mul, mul_neg, neg_neg]
    ring_nf
  · simp only [natCast_log, neg_mul]
    apply HasDerivAt.neg
    convert! HasDerivAt.const_cpow (c := (N : ℂ)) (f := id) (f' := 1) (x := z) (hasDerivAt_id z)
      (by simp [z_ne_zero]) using 1
    simp only [id_eq, mul_one]
  · exact hasDerivAt_inv z_ne_zero

lemma HasDerivAtZeta0 {N : ℕ} (Npos : 0 < N) {s : ℂ} (reS_pos : 0 < s.re) (s_ne_one : s ≠ 1) :
    HasDerivAt (riemannZeta0 N) (riemannZeta0' N s) s := by
  unfold riemannZeta0 riemannZeta0'
  apply HasDerivAt.fun_sum ?_ |>.add ?_ |>.add ?_ |>.add ?_
  · intro n _
    convert! hasDerivAt_neg' s |>.const_cpow (c := n) (by aesop) using 1
    all_goals (ring_nf; simp [cpow_neg])
  · convert! HasDerivAt.comp (h₂ := fun z ↦ -(N : ℂ) ^ z / z) (h := fun z ↦ 1 - z) (h' := -1)
      (h₂' := ((N : ℂ) ^ (1 - s) / (1 - s) ^ 2 - Real.log (N : ℝ) * (N : ℂ) ^ (1 - s) / (1 - s)))
      (x := s) ?_ ?_ using 1
    · ring_nf
    · exact HasDerivAt_cpow_over_var N (by rw [sub_ne_zero]; exact s_ne_one.symm)
    · convert! hasDerivAt_const s _ |>.sub (hasDerivAt_id _) using 1; simp
  · convert! HasDerivAt_neg_cpow_over2 Npos s using 1; simp only [natCast_log, neg_mul, neg_neg]
  · simp_rw [div_cpow_eq_cpow_neg, neg_add, ← sub_eq_add_neg]
    convert! hasDerivAt_id s |>.mul <| hasDerivAt_Zeta0Integral Npos reS_pos using 1

lemma HolomorphicOn_riemannZeta0 {N : ℕ} (N_pos : 0 < N) :
    HolomorphicOn (riemannZeta0 N) {s : ℂ | s ≠ 1 ∧ 0 < s.re} :=
  fun _ ⟨hs₁, hs₂⟩ ↦ (HasDerivAtZeta0 N_pos hs₂ hs₁).differentiableAt.differentiableWithinAt

lemma HolomorphicOn_riemannZeta :
    HolomorphicOn riemannZeta {s : ℂ | s ≠ 1} := by
  intro z hz
  simp only [mem_setOf_eq] at hz
  exact (differentiableAt_riemannZeta hz).differentiableWithinAt

lemma isPathConnected_aux : IsPathConnected {z : ℂ | z ≠ 1 ∧ 0 < z.re} := by
  use (2 : ℂ)
  constructor
  · simp
  intro w hw; simp only [ne_eq, mem_setOf_eq] at hw
  by_cases w_im : w.im = 0
  · apply JoinedIn.trans (y := 1 + I)
    · let f : ℝ → ℂ := fun t ↦ (1 + I) * t + 2 * (1 - t)
      have cont : Continuous f := by continuity
      apply JoinedIn.ofLine cont.continuousOn (by simp [f]) (by simp [f])
      simp only [unitInterval, ne_eq, image_subset_iff, preimage_setOf_eq, add_re, mul_re, one_re,
        I_re, add_zero, ofReal_re, one_mul, add_im, one_im, I_im, zero_add, ofReal_im, mul_zero,
        sub_zero, re_ofNat, sub_re, im_ofNat, sub_im, sub_self, f]
      intro x hx; simp only [mem_Icc] at hx
      refine ⟨?_, by linarith⟩
      intro h
      rw [Complex.ext_iff] at h; simp [(by apply And.right; simpa [w_im] using h : x = 0)] at h
    · let f : ℝ → ℂ := fun t ↦ w * t + (1 + I) * (1 - t)
      have cont : Continuous f := by continuity
      apply JoinedIn.ofLine cont.continuousOn (by simp [f]) (by simp [f])
      simp only [unitInterval, ne_eq, image_subset_iff, preimage_setOf_eq, add_re, mul_re,
        ofReal_re, ofReal_im, mul_zero, sub_zero, one_re, I_re, add_zero, sub_re, one_mul, add_im,
        one_im, I_im, zero_add, sub_im, sub_self, f]
      intro x hx; simp only [mem_Icc] at hx
      simp only [mem_setOf_eq]
      constructor
      · intro h
        refine hw.1 ?_
        rw [Complex.ext_iff] at h
        have : x = 1 := by linarith [(by apply And.right; simpa [w_im] using h : 1 - x = 0)]
        rw [Complex.ext_iff, one_re, one_im]; exact ⟨by simpa [this, w_im] using h, w_im⟩
      · by_cases hxx : x = 0
        · simp only [hxx]; linarith
        · have : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hxx)
          have : 0 ≤ 1 - x := by linarith
          have := hw.2
          positivity
  · let f : ℝ → ℂ := fun t ↦ w * t + 2 * (1 - t)
    have cont : Continuous f := by continuity
    apply JoinedIn.ofLine cont.continuousOn (by simp [f]) (by simp [f])
    simp only [unitInterval, ne_eq, image_subset_iff, preimage_setOf_eq, add_re, mul_re, ofReal_re,
      ofReal_im, mul_zero, sub_zero, re_ofNat, sub_re, one_re, im_ofNat, sub_im, one_im, sub_self,
      f]
    intro x hx; simp only [mem_Icc] at hx
    constructor
    · intro h
      rw [Complex.ext_iff] at h;
      simp [(by apply And.right; simpa [w_im] using h : x = 0)] at h
    · by_cases hxx : x = 0
      · simp only [hxx]; linarith
      · have : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hxx)
        have : 0 ≤ 1 - x := by linarith
        have := hw.2
        positivity

lemma Zeta0EqZeta {N : ℕ} (N_pos : 0 < N) {s : ℂ} (reS_pos : 0 < s.re) (s_ne_one : s ≠ 1) :
    riemannZeta0 N s = riemannZeta s := by
  let f := riemannZeta
  let g := riemannZeta0 N
  let U := {z : ℂ | z ≠ 1 ∧ 0 < z.re}
  have f_an : AnalyticOnNhd ℂ f U := by
    apply (HolomorphicOn_riemannZeta.analyticOnNhd isOpen_ne).mono
    simp only [ne_eq, setOf_subset_setOf, and_imp, U]
    exact fun a ha _ ↦ ha
  have g_an : AnalyticOnNhd ℂ g U := (HolomorphicOn_riemannZeta0 N_pos).analyticOnNhd isOpen_aux
  have preconU : IsPreconnected U := by
    apply IsConnected.isPreconnected
    apply (IsOpen.isConnected_iff_isPathConnected isOpen_aux).mpr isPathConnected_aux
  have h2 : (2 : ℂ) ∈ U := by simp [U]
  have s_mem : s ∈ U := by simp [U, reS_pos, s_ne_one]
  convert (AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq f_an g_an preconU h2 ?_ s_mem).symm
  have u_mem : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) := by
    apply mem_nhds_iff.mpr
    use {z : ℂ | 1 < z.re}
    simp only [setOf_subset_setOf, imp_self, forall_const, mem_setOf_eq, re_ofNat,
      Nat.one_lt_ofNat, and_true, true_and]
    exact isOpen_lt (by continuity) (by continuity)
  filter_upwards [u_mem]
  intro z hz
  simp only [f,g, zeta_eq_tsum_one_div_nat_cpow hz, riemannZeta0_apply]
  nth_rewrite 2 [neg_div]
  rw [← sub_eq_add_neg, ← ZetaSum_aux2 N_pos hz,
    ← (summable_one_div_nat_cpow.mpr hz).sum_add_tsum_nat_add (N + 1)]
  norm_cast

open MeasureTheory

open MeasureTheory

open MeasureTheory

open MeasureTheory

end

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
section
open Complex Set MeasureTheory Real

noncomputable section

namespace Zeta23

namespace RvM

theorem norm_riemannZeta_le_of_re_pos {s : ℂ} (hσ : 0 < s.re) (hs : s ≠ 1) :
    ‖riemannZeta s‖ ≤ 1 / 2 + 1 / ‖1 - s‖ + ‖s‖ / s.re := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hσ
  have hint := ZetaBnd_aux1b 1 le_rfl (σ := s.re) (t := s.im) hσ
  rw [re_add_im] at hint
  simp only [Nat.cast_one, Real.one_rpow] at hint
  rw [← Zeta0EqZeta (N := 1) one_pos hσ hs]
  simp only [riemannZeta0, Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero,
    Complex.zero_cpow hs0, Nat.cast_one, Complex.one_cpow, div_one, div_zero, zero_add]
  set J := ∫ x in Ioi (1 : ℝ), ((⌊x⌋ : ℂ) + 1 / 2 - x) / (x : ℂ) ^ (s + 1) with hJ
  calc ‖(1 : ℂ) + -1 / (1 - s) + -1 / 2 + s * J‖
      = ‖(1 / 2 : ℂ) + -(1 / (1 - s)) + s * J‖ := by ring_nf
    _ ≤ ‖(1 / 2 : ℂ)‖ + ‖-(1 / (1 - s))‖ + ‖s * J‖ := norm_add₃_le
    _ = 1 / 2 + 1 / ‖1 - s‖ + ‖s‖ * ‖J‖ := by
        simp [norm_neg]
    _ ≤ 1 / 2 + 1 / ‖1 - s‖ + ‖s‖ * (1 / s.re) := by gcongr
    _ = 1 / 2 + 1 / ‖1 - s‖ + ‖s‖ / s.re := by ring

theorem zeta_growth_right_at (s : ℂ) (hσ : (0.15 : ℝ) ≤ s.re) (h1 : 1 ≤ ‖s - 1‖) :
    ‖riemannZeta s‖ ≤ 20 / 3 * (|s.im| + 3) ^ (1 : ℝ) := by
  rw [Real.rpow_one]
  have hσpos : 0 < s.re := by linarith
  have hs1 : s ≠ 1 := by
    rintro rfl
    norm_num at h1
  have h := norm_riemannZeta_le_of_re_pos hσpos hs1
  have h1' : 1 / ‖1 - s‖ ≤ 1 := by
    rw [norm_sub_rev] at h1
    rw [div_le_one (by linarith)]
    exact h1
  have hσ' : (3 : ℝ) / 20 ≤ s.re := by
    have := hσ; norm_num at this ⊢; linarith
  have h2 : ‖s‖ / s.re ≤ 1 + 20 / 3 * |s.im| := by
    have hn : ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_pos hσpos] at hn
    calc ‖s‖ / s.re ≤ (s.re + |s.im|) / s.re := by gcongr
      _ = 1 + |s.im| / s.re := by field_simp
      _ ≤ 1 + |s.im| / (3 / 20) := by gcongr
      _ = 1 + 20 / 3 * |s.im| := by ring
  have ht : 0 ≤ |s.im| := abs_nonneg _
  linarith [h, h1', h2, ht]

theorem zeta_growth_right :
    ∃ A C : ℝ, 0 < C ∧ ∀ s : ℂ, (0.15 : ℝ) ≤ s.re → 1 ≤ ‖s - 1‖ →
      ‖riemannZeta s‖ ≤ C * (|s.im| + 3) ^ A :=
  ⟨1, 20 / 3, by norm_num, zeta_growth_right_at⟩

theorem norm_riemannZeta_sub_one_le {s : ℂ} (hs : 2 ≤ s.re) :
    ‖riemannZeta s - 1‖ ≤ Real.pi ^ 2 / 6 - 1 := by
  have hs1 : 1 < s.re := by linarith
  
  set f : ℕ → ℂ := fun n => 1 / ((n : ℂ) + 1) ^ s with hf
  have hsum : Summable f := by
    have h0 := Complex.summable_one_div_nat_cpow.mpr hs1
    have := (summable_nat_add_iff 1).mpr h0
    simpa [f] using this
  have hzeta : riemannZeta s = ∑' n, f n := zeta_eq_tsum_one_div_nat_add_one_cpow hs1
  have hf0 : f 0 = 1 := by simp [f]
  have hsplit : riemannZeta s - 1 = ∑' n, f (n + 1) := by
    rw [hzeta, hsum.tsum_eq_zero_add, hf0]; ring
  
  have hle : ∀ n : ℕ, ‖f (n + 1)‖ ≤ 1 / ((n : ℝ) + 2) ^ 2 := by
    intro n
    have hpos : 0 < n + 2 := by omega
    have hf1 : f (n + 1) = 1 / ((n + 2 : ℕ) : ℂ) ^ s := by
      simp only [f]
      congr 2
      push_cast
      ring
    rw [hf1, norm_div, norm_one, Complex.norm_natCast_cpow_of_pos hpos]
    have hbase : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast hpos
    have hpow : ((n + 2 : ℕ) : ℝ) ^ (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ s.re :=
      Real.rpow_le_rpow_of_exponent_le hbase hs
    rw [Real.rpow_two] at hpow
    have h2pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) ^ 2 := by positivity
    calc 1 / ((n + 2 : ℕ) : ℝ) ^ s.re ≤ 1 / ((n + 2 : ℕ) : ℝ) ^ 2 :=
          one_div_le_one_div_of_le h2pos hpow
      _ = 1 / ((n : ℝ) + 2) ^ 2 := by push_cast; ring
  have htwo : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 2) ^ 2) (Real.pi ^ 2 / 6 - 1) := by
    have h := (hasSum_nat_add_iff' 2).mpr hasSum_zeta_two
    norm_num [Finset.sum_range_succ] at h
    exact h.congr_fun fun n => by ring
  rw [hsplit]
  have hsum' : Summable (fun n => f (n + 1)) := (summable_nat_add_iff 1).mpr hsum
  calc ‖∑' n, f (n + 1)‖ ≤ ∑' n, ‖f (n + 1)‖ := norm_tsum_le_tsum_norm hsum'.norm
    _ ≤ ∑' n : ℕ, 1 / ((n : ℝ) + 2) ^ 2 := hsum'.norm.tsum_le_tsum hle htwo.summable
    _ = Real.pi ^ 2 / 6 - 1 := htwo.tsum_eq

theorem norm_riemannZeta_ge_of_two_le_re {s : ℂ} (hs : 2 ≤ s.re) :
    2 - Real.pi ^ 2 / 6 ≤ ‖riemannZeta s‖ := by
  have h := norm_riemannZeta_sub_one_le hs
  have h' : ‖(1 : ℂ)‖ - ‖1 - riemannZeta s‖ ≤ ‖riemannZeta s‖ := by
    simpa using norm_sub_norm_le (1 : ℂ) (1 - riemannZeta s)
  rw [norm_sub_rev] at h'
  simp only [norm_one] at h'
  linarith

lemma one_third_lt_two_sub_pi_sq_div_six : (1 / 3 : ℝ) < 2 - Real.pi ^ 2 / 6 := by
  have := Real.pi_lt_d2
  nlinarith [Real.pi_pos]

theorem zeta_lower_bound_two : ∀ t : ℝ, (1 / 3 : ℝ) ≤ ‖riemannZeta (2 + t * I)‖ := by
  intro t
  have h := norm_riemannZeta_ge_of_two_le_re (s := 2 + t * I) (by simp)
  linarith [one_third_lt_two_sub_pi_sq_div_six]

end RvM
end Zeta23

end
end

/-! ## The strip bound -/
section
open Complex
open scoped Real

namespace B2

/-- The functional-equation factor in Mathlib's normalisation (from
`DirichletDivisorProblem.divisor_error_hardy.lean`, `HardyD2.chi`). -/
noncomputable def chi (s : ℂ) : ℂ :=
  2 * (2 * π) ^ (s - 1) * Gamma (1 - s) * cos (π * (1 - s) / 2)

/-- `ζ(s) = χ(s) ζ(1 − s)` off the real axis (copied from `HardyD2.zeta_eq_chi_mul`). -/
theorem zeta_eq_chi_mul {s : ℂ} (hs : s.im ≠ 0) : riemannZeta s = chi s * riemannZeta (1 - s) := by
  have h1 : ∀ n : ℕ, (1 - s) ≠ -(n : ℂ) := by
    intro n h
    apply hs
    have := congrArg Complex.im h
    simpa using this
  have h2 : (1 - s) ≠ 1 := by
    intro h
    apply hs
    have : s = 0 := by linear_combination -h
    simp [this]
  have := riemannZeta_one_sub h1 h2
  rw [sub_sub_cancel] at this
  rw [this, chi, neg_sub]

lemma norm_cos_le_exp_im (w : ℂ) : ‖Complex.cos w‖ ≤ Real.exp |w.im| := by
  rw [Complex.cos, norm_div, Complex.norm_ofNat]
  have h1 : ‖Complex.exp (w * I)‖ ≤ Real.exp |w.im| := by
    rw [Complex.norm_exp]; simp [neg_le_abs]
  have h2 : ‖Complex.exp (-w * I)‖ ≤ Real.exp |w.im| := by
    rw [Complex.norm_exp]; simp [le_abs_self]
  have htri := norm_add_le (Complex.exp (w * I)) (Complex.exp (-w * I))
  linarith

/-- For `Re s ≥ 0`: `Im s · arg s ≥ |Im s| π/2 − (π/2) Re s` (Jordan's inequality). -/
lemma im_mul_arg_ge {s : ℂ} (hs : 0 ≤ s.re) (hs0 : s ≠ 0) :
    |s.im| * (π / 2) - (π / 2) * s.re ≤ s.im * arg s := by
  have habs : |arg s| ≤ π / 2 := abs_arg_le_pi_div_two_iff.mpr hs
  have hsign : s.im * arg s = |s.im| * |arg s| := by
    rw [← abs_mul]; symm; apply abs_of_nonneg
    rcases le_or_gt 0 s.im with h | h
    · exact mul_nonneg h (arg_nonneg_iff.mpr h)
    · exact mul_nonneg_of_nonpos_of_nonpos h.le (arg_neg_iff.mpr h).le
  set φ := π / 2 - |arg s| with hφ
  have hφ0 : 0 ≤ φ := by linarith
  have hφ1 : φ ≤ π / 2 := by linarith [abs_nonneg (arg s)]
  have hsin : Real.sin φ = s.re / ‖s‖ := by
    rw [hφ, Real.sin_pi_div_two_sub, Real.cos_abs, cos_arg hs0]
  have hjordan := Real.mul_le_sin hφ0 hφ1
  have hnorm : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  have hpi := Real.pi_pos
  have hφle : φ ≤ π / 2 * (s.re / ‖s‖) := by
    rw [← hsin]
    calc φ = π / 2 * (2 / π * φ) := by field_simp
      _ ≤ π / 2 * Real.sin φ := by gcongr
  have him : |s.im| ≤ ‖s‖ := Complex.abs_im_le_norm s
  have h2 : |s.im| * φ ≤ π / 2 * s.re := by
    calc |s.im| * φ ≤ ‖s‖ * (π / 2 * (s.re / ‖s‖)) := mul_le_mul him hφle hφ0 hnorm.le
      _ = π / 2 * s.re := by field_simp
  rw [hsign]
  have : |arg s| = π / 2 - φ := by rw [hφ]; ring
  rw [this, mul_sub]
  linarith

/-- Upper bound for `Γ` on vertical lines, `0 ≤ Re s ≤ 4`, `|Im s| ≥ 2`, from the vertical Stirling
formula. -/
lemma norm_Gamma_le {s : ℂ} (hσ0 : 0 ≤ s.re) (hσ1 : s.re ≤ 4) (ht : 2 ≤ |s.im|) :
    ‖Gamma s‖ ≤ Real.exp (4 * π) * ‖s‖ ^ (s.re - 1 / 2) * Real.exp (-(π * |s.im| / 2)) := by
  obtain ⟨θ, hθ, hG⟩ := HardyOmegaFC.Vendor.Stirling.vertical_stirling (z := s) (by linarith)
  have hs0 : s ≠ 0 := by intro h; rw [h] at ht; simp at ht; linarith
  have hn : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  rw [hG, Complex.norm_exp]
  have hre : ((s - 1 / 2) * log s - s + ((Real.log (2 * π) / 2 : ℝ) : ℂ) + θ).re
      = (s.re - 1 / 2) * Real.log ‖s‖ - s.im * arg s - s.re + Real.log (2 * π) / 2 + θ.re := by
    simp [Complex.mul_re, Complex.log_re, Complex.log_im]
  rw [hre, Real.rpow_def_of_pos hn, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have harg := im_mul_arg_ge hσ0 hs0
  have hθre : θ.re ≤ 1 := by
    have h1 : θ.re ≤ ‖θ‖ := le_trans (le_abs_self _) (Complex.abs_re_le_norm θ)
    have h2 : 1 / (12 * (|s.im| - 1)) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    linarith
  have hlog2pi : Real.log (2 * π) ≤ 2 * π := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < 2 * π); linarith
  have hpi := Real.pi_gt_three
  have hre4 : π / 2 * s.re ≤ π / 2 * 4 := by gcongr
  linarith

lemma norm_chi_le {z : ℂ} (hz0 : -3 ≤ z.re) (hz1 : z.re ≤ 1) (ht : 2 ≤ |z.im|) :
    ‖chi z‖ ≤ 2 * Real.exp (4 * π) * ‖1 - z‖ ^ ((1 - z).re - 1 / 2) := by
  have hs0 : 0 ≤ (1 - z).re := by simp; linarith
  have hs1 : (1 - z).re ≤ 4 := by simp; linarith
  have hsim : |(1 - z).im| = |z.im| := by simp [abs_neg]
  have hG := norm_Gamma_le hs0 hs1 (by rw [hsim]; exact ht)
  rw [hsim] at hG
  have hcos : ‖cos (π * (1 - z) / 2)‖ ≤ Real.exp (π * |z.im| / 2) := by
    refine (norm_cos_le_exp_im _).trans (le_of_eq ?_)
    congr 1
    have him : (↑π * (1 - z) / 2 : ℂ).im = π / 2 * (-z.im) := by
      have : (↑π * (1 - z) / 2 : ℂ) = ((π / 2 : ℝ) : ℂ) * (1 - z) := by push_cast; ring
      rw [this, Complex.im_ofReal_mul]; simp
    rw [him, abs_mul, abs_neg, abs_of_pos (by positivity : (0:ℝ) < π / 2)]; ring
  have hpow : ‖(2 * (π : ℂ)) ^ (z - 1)‖ ≤ 1 := by
    have : (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) := by push_cast; ring
    rw [this, norm_cpow_eq_rpow_re_of_pos (by positivity)]
    apply Real.rpow_le_one_of_one_le_of_nonpos
    · nlinarith [Real.pi_gt_three]
    · simp; linarith
  unfold chi
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
  calc 2 * ‖(2 * (π : ℂ)) ^ (z - 1)‖ * ‖Gamma (1 - z)‖ * ‖cos (π * (1 - z) / 2)‖
      ≤ 2 * 1 * (Real.exp (4 * π) * ‖1 - z‖ ^ ((1 - z).re - 1 / 2) *
          Real.exp (-(π * |z.im| / 2))) * Real.exp (π * |z.im| / 2) := by gcongr
    _ = 2 * Real.exp (4 * π) * ‖1 - z‖ ^ ((1 - z).re - 1 / 2) *
          (Real.exp (-(π * |z.im| / 2)) * Real.exp (π * |z.im| / 2)) := by ring
    _ = _ := by rw [← Real.exp_add]; simp

/-- Right part of the strip (Euler–Maclaurin with `N = 1`). -/
lemma bound_right {z : ℂ} (hz0 : 1 / 4 ≤ z.re) (hz1 : z.re ≤ 4) (ht : 1 ≤ |z.im|) :
    ‖riemannZeta z‖ ≤ 22 * |z.im| := by
  have hz1' : z ≠ 1 := by intro h; rw [h] at ht; simp at ht; linarith
  have h := Zeta23.RvM.norm_riemannZeta_le_of_re_pos (by linarith) hz1'
  have h1 : |z.im| ≤ ‖1 - z‖ := by
    have := Complex.abs_im_le_norm (1 - z); simpa [abs_neg] using this
  have h2 : 1 / ‖1 - z‖ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h3 : ‖z‖ / z.re ≤ 4 * ‖z‖ := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (norm_nonneg z) (by linarith : (0:ℝ) ≤ 4 * z.re - 1)]
  have h4 : ‖z‖ ≤ z.re + |z.im| := by
    have := Complex.norm_le_abs_re_add_abs_im z; rwa [abs_of_pos (by linarith)] at this
  linarith

lemma bound_far {s : ℂ} (hs : 2 ≤ s.re) : ‖riemannZeta s‖ ≤ 3 := by
  have h := Zeta23.RvM.norm_riemannZeta_sub_one_le hs
  have h' : ‖riemannZeta s‖ ≤ ‖riemannZeta s - 1‖ + 1 := by
    have := norm_sub_norm_le (riemannZeta s) 1; simp at this; linarith
  have hpi : Real.pi ^ 2 / 6 - 1 ≤ 2 := by nlinarith [Real.pi_le_four, Real.pi_pos]
  linarith

/-- Left part of the strip via the functional equation. -/
lemma bound_left {z : ℂ} (hz0 : -3 ≤ z.re) (hz1 : z.re ≤ 1 / 4) (ht : 2 ≤ |z.im|) :
    ‖riemannZeta z‖ ≤ 1200 * Real.exp (4 * π) * |z.im| ^ 4 := by
  have hz0' : z.im ≠ 0 := by intro h; rw [h] at ht; simp at ht; linarith
  rw [zeta_eq_chi_mul hz0', norm_mul]
  have hchi := norm_chi_le hz0 (by linarith) ht
  set w := 1 - z with hw
  have hwre : w.re = 1 - z.re := by simp [hw]
  have hwim : |w.im| = |z.im| := by simp [hw, abs_neg]
  have hn1 : |z.im| ≤ ‖w‖ := hwim ▸ Complex.abs_im_le_norm w
  have hn2 : ‖w‖ ≤ 3 * |z.im| := by
    have := Complex.norm_le_abs_re_add_abs_im w
    rw [hwim, abs_of_pos (by linarith)] at this; linarith
  have hw1 : 1 ≤ ‖w‖ := by linarith
  have hE := Real.exp_pos (4 * π)
  have ht0 : 0 ≤ |z.im| := abs_nonneg _
  rcases le_or_gt 2 w.re with hσ | hσ
  · have hζ := bound_far hσ
    have hp : ‖w‖ ^ (w.re - 1 / 2) ≤ (3 * |z.im|) ^ 4 := by
      calc ‖w‖ ^ (w.re - 1 / 2) ≤ ‖w‖ ^ ((4 : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hw1 (by push_cast; linarith)
        _ = ‖w‖ ^ 4 := Real.rpow_natCast _ _
        _ ≤ (3 * |z.im|) ^ 4 := pow_le_pow_left₀ (by positivity) hn2 4
    calc ‖chi z‖ * ‖riemannZeta w‖ ≤ (2 * Real.exp (4 * π) * (3 * |z.im|) ^ 4) * 3 :=
          mul_le_mul (hchi.trans (by gcongr)) hζ (norm_nonneg _) (by positivity)
      _ = 486 * Real.exp (4 * π) * |z.im| ^ 4 := by ring
      _ ≤ 1200 * Real.exp (4 * π) * |z.im| ^ 4 := by gcongr; norm_num
  · have hζ := bound_right (z := w) (by linarith) (by linarith) (by rw [hwim]; linarith)
    rw [hwim] at hζ
    have hp : ‖w‖ ^ (w.re - 1 / 2) ≤ (3 * |z.im|) ^ 3 := by
      calc ‖w‖ ^ (w.re - 1 / 2) ≤ ‖w‖ ^ ((3 : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hw1 (by push_cast; linarith)
        _ = ‖w‖ ^ 3 := Real.rpow_natCast _ _
        _ ≤ (3 * |z.im|) ^ 3 := pow_le_pow_left₀ (by positivity) hn2 3
    calc ‖chi z‖ * ‖riemannZeta w‖ ≤ (2 * Real.exp (4 * π) * (3 * |z.im|) ^ 3) * (22 * |z.im|) :=
          mul_le_mul (hchi.trans (by gcongr)) hζ (norm_nonneg _) (by positivity)
      _ = 1188 * Real.exp (4 * π) * |z.im| ^ 4 := by ring
      _ ≤ 1200 * Real.exp (4 * π) * |z.im| ^ 4 := by gcongr; norm_num

/-- Compact part `1 ≤ |Im z| ≤ 2`. -/
lemma bound_compact : ∃ M : ℝ, ∀ z : ℂ, -3 ≤ z.re → z.re ≤ 4 → 1 ≤ |z.im| → |z.im| ≤ 2 →
    ‖riemannZeta z‖ ≤ M := by
  let K : Set ℂ := (Set.Icc (-3:ℝ) 4 ×ℂ Set.Icc 1 2) ∪ (Set.Icc (-3:ℝ) 4 ×ℂ Set.Icc (-2) (-1))
  have hK : IsCompact K :=
    (isCompact_Icc.reProdIm isCompact_Icc).union (isCompact_Icc.reProdIm isCompact_Icc)
  have hcont : ContinuousOn riemannZeta K := by
    intro z hz
    refine (differentiableAt_riemannZeta ?_).continuousAt.continuousWithinAt
    rintro rfl
    rcases hz with hz | hz <;> have := (Complex.mem_reProdIm.mp hz).2 <;> simp at this <;> linarith
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont
  refine ⟨M, fun z h0 h1 h2 h3 => hM z ?_⟩
  rcases le_or_gt 0 z.im with h | h
  · left; rw [abs_of_nonneg h] at h2 h3; exact Complex.mem_reProdIm.mpr ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩
  · right; rw [abs_of_neg h] at h2 h3
    exact Complex.mem_reProdIm.mpr ⟨⟨h0, h1⟩, ⟨by linarith, by linarith⟩⟩

end B2

/-- Polynomial growth of `ζ` in the vertical strip `-3 ≤ Re z ≤ 4`, `|Im z| ≥ 1`. -/
theorem zeta_strip_bound : ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, -3 ≤ z.re → z.re ≤ 4 → 1 ≤ |z.im| →
    ‖riemannZeta z‖ ≤ C * |z.im| ^ 4 := by
  obtain ⟨M, hM⟩ := B2.bound_compact
  refine ⟨|M| + 22 + 1200 * Real.exp (4 * π), by positivity, fun z h0 h1 ht => ?_⟩
  have ht4 : 1 ≤ |z.im| ^ 4 := one_le_pow₀ ht
  have hE := Real.exp_pos (4 * π)
  have hM0 := abs_nonneg M
  have h4 : |z.im| ≤ |z.im| ^ 4 := by
    calc |z.im| = |z.im| ^ 1 := (pow_one _).symm
      _ ≤ |z.im| ^ 4 := pow_le_pow_right₀ ht (by norm_num)
  have hpos : 0 ≤ |z.im| ^ 4 := by positivity
  have key : ‖riemannZeta z‖ ≤ |M| * |z.im| ^ 4 ∨ ‖riemannZeta z‖ ≤ 22 * |z.im| ^ 4 ∨
      ‖riemannZeta z‖ ≤ 1200 * Real.exp (4 * π) * |z.im| ^ 4 := by
    rcases le_or_gt |z.im| 2 with h2 | h2
    · left
      calc ‖riemannZeta z‖ ≤ M := hM z h0 h1 ht h2
        _ ≤ |M| := le_abs_self M
        _ ≤ |M| * |z.im| ^ 4 := le_mul_of_one_le_right hM0 ht4
    rcases le_or_gt (1 / 4) z.re with h3 | h3
    · right; left; exact (B2.bound_right h3 h1 ht).trans (by gcongr)
    · right; right; exact B2.bound_left h0 h3.le h2.le
  rcases key with h | h | h <;> nlinarith [mul_nonneg hM0 hpos, mul_nonneg hE.le hpos]

end


-- ===== copied from B5.lean =====

/-!
# B5: the ratio χ(s - w) / χ(s) for s = 1/2 + it

The digamma series and the complex Stirling bound for the digamma function (sections
`Zeta23.DigammaSeries` and `Zeta23.StirlingVert`, up to `digamma_stirling`) are copied verbatim from
`proofs/DirichletCharacter.distinct_prop_lt.R1.H2.lean` (open-math-agents), which in turn derives
from Zeta23 (Copyright 2026 Anthropic, PBC, Apache License 2.0).
-/

open Filter Topology

/- Module Zeta23.GammaFacts.Series -/
section
noncomputable section

namespace Zeta23

namespace DigammaSeries

open Complex Filter Topology

def wTerm (n : ℕ) (z : ℂ) : ℂ := (1 + z / (n + 1)) * Complex.exp (-(z / (n + 1))) - 1

set_option maxHeartbeats 1600000 in
lemma one_add_wTerm (n : ℕ) (z : ℂ) :
    1 + wTerm n z = (1 + z / (n + 1)) * Complex.exp (-(z / (n + 1))) := by
  unfold wTerm
  ring

set_option maxHeartbeats 1600000 in
lemma norm_natCast_add_one (n : ℕ) : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
  rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real]
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]

set_option maxHeartbeats 1600000 in
lemma norm_wTerm_le {z : ℂ} {n : ℕ} (h : ‖z‖ ≤ (n : ℝ) + 1) :
    ‖wTerm n z‖ ≤ 3 * (‖z‖ / ((n : ℝ) + 1)) ^ 2 := by
  set w : ℂ := z / ((n : ℂ) + 1) with hwdef
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hwnorm : ‖w‖ = ‖z‖ / ((n : ℝ) + 1) := by
    rw [hwdef, norm_div, norm_natCast_add_one]
  have hwn : ‖w‖ ≤ 1 := by
    rw [hwnorm, div_le_one hn1]
    exact h
  have hr : ‖Complex.exp (-w) - 1 + w‖ ≤ ‖w‖ ^ 2 := by
    have hx : ‖(-w : ℂ)‖ ≤ 1 := by rwa [norm_neg]
    have h2 := norm_exp_sub_one_sub_id_le hx
    rw [norm_neg] at h2
    calc ‖Complex.exp (-w) - 1 + w‖ = ‖Complex.exp (-w) - 1 - (-w)‖ := by ring_nf
      _ ≤ ‖w‖ ^ 2 := h2
  have hident : wTerm n z = (Complex.exp (-w) - 1 + w) - w ^ 2
      + w * (Complex.exp (-w) - 1 + w) := by
    unfold wTerm
    ring
  have hnw2 : ‖(w : ℂ) ^ 2‖ = ‖w‖ ^ 2 := norm_pow _ _
  calc ‖wTerm n z‖
      ≤ ‖(Complex.exp (-w) - 1 + w) - w ^ 2‖ + ‖w * (Complex.exp (-w) - 1 + w)‖ := by
        rw [hident]
        exact norm_add_le _ _
    _ ≤ (‖w‖ ^ 2 + ‖w‖ ^ 2) + ‖w‖ * ‖w‖ ^ 2 := by
        have h1 : ‖(Complex.exp (-w) - 1 + w) - w ^ 2‖ ≤ ‖w‖ ^ 2 + ‖w‖ ^ 2 := by
          calc ‖(Complex.exp (-w) - 1 + w) - w ^ 2‖
              ≤ ‖Complex.exp (-w) - 1 + w‖ + ‖(w : ℂ) ^ 2‖ := norm_sub_le _ _
            _ ≤ ‖w‖ ^ 2 + ‖w‖ ^ 2 := by
                rw [hnw2]
                exact add_le_add hr le_rfl

        have h2 : ‖w * (Complex.exp (-w) - 1 + w)‖ ≤ ‖w‖ * ‖w‖ ^ 2 := by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left hr (norm_nonneg _)
        linarith
    _ ≤ 3 * ‖w‖ ^ 2 := by nlinarith [norm_nonneg w, hwn, sq_nonneg ‖w‖]
    _ = 3 * (‖z‖ / ((n : ℝ) + 1)) ^ 2 := by rw [hwnorm]

set_option maxHeartbeats 1600000 in
lemma summable_wBound (R : ℝ) : Summable (fun n : ℕ => 3 * (R / ((n : ℝ) + 1)) ^ 2) := by
  have h1 : Summable (fun n : ℕ => (((n : ℝ) + 1) ^ 2)⁻¹) := by
    have h2 : Summable (fun n : ℕ => (((n : ℝ)) ^ 2)⁻¹) := by
      have := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
      have heq : (fun n : ℕ => ((n : ℝ) ^ (2 : ℝ))⁻¹) = fun n : ℕ => (((n : ℝ)) ^ 2)⁻¹ := by
        funext n
        rw [show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rwa [heq] at this
    have := (summable_nat_add_iff 1).mpr h2
    simpa [add_comm] using this
  have h3 : (fun n : ℕ => 3 * (R / ((n : ℝ) + 1)) ^ 2)
      = fun n : ℕ => (3 * R ^ 2) * ((((n : ℝ) + 1) ^ 2)⁻¹) := by
    funext n
    rw [div_pow]
    ring
  rw [h3]
  exact h1.mul_left _

set_option maxHeartbeats 1600000 in
lemma summable_norm_wTerm (z : ℂ) : Summable (fun n => ‖wTerm n z‖) := by
  refine (summable_wBound ‖z‖).of_norm_bounded_eventually ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [Filter.eventually_ge_atTop ⌈‖z‖⌉₊] with n hn
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  refine norm_wTerm_le ?_
  calc ‖z‖ ≤ (⌈‖z‖⌉₊ : ℝ) := Nat.le_ceil _
    _ ≤ (n : ℝ) := by exact_mod_cast hn
    _ ≤ (n : ℝ) + 1 := by linarith

set_option maxHeartbeats 1600000 in
lemma multipliable_one_add_wTerm (z : ℂ) : Multipliable fun n => 1 + wTerm n z :=
  Complex.multipliable_one_add_of_summable ((summable_norm_wTerm z).of_norm)

set_option maxHeartbeats 1600000 in
lemma harmonic_cast_eq (N : ℕ) :
    ((harmonic N : ℚ) : ℝ) = ∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1) := by
  rw [harmonic]
  push_cast
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [one_div]

set_option maxHeartbeats 1600000 in
lemma inv_gammaSeq_eq {z : ℂ} (_hz : z ∈ Complex.integerComplement) {N : ℕ} (hN : 1 ≤ N) :
    (Complex.GammaSeq z N)⁻¹
      = z * Complex.exp ((((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1))
            - Real.log N : ℝ) : ℂ) * z)
          * ∏ n ∈ Finset.range N, (1 + wTerm n z) := by
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN

  have hprod : ∏ n ∈ Finset.range N, (1 + wTerm n z)
      = (∏ n ∈ Finset.range N, (1 + z / ((n : ℂ) + 1)))
          * Complex.exp (-(∑ m ∈ Finset.range N, z / ((m : ℂ) + 1))) := by
    calc ∏ n ∈ Finset.range N, (1 + wTerm n z)
        = ∏ n ∈ Finset.range N, (1 + z / ((n : ℂ) + 1))
            * Complex.exp (-(z / ((n : ℂ) + 1))) :=
          Finset.prod_congr rfl fun n _ => one_add_wTerm n z
      _ = (∏ n ∈ Finset.range N, (1 + z / ((n : ℂ) + 1)))
            * ∏ n ∈ Finset.range N, Complex.exp (-(z / ((n : ℂ) + 1))) :=
          Finset.prod_mul_distrib
      _ = (∏ n ∈ Finset.range N, (1 + z / ((n : ℂ) + 1)))
            * Complex.exp (∑ n ∈ Finset.range N, -(z / ((n : ℂ) + 1))) := by
          rw [Complex.exp_sum]
      _ = _ := by rw [← Finset.sum_neg_distrib]

  have hfact_ne : ((N.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hNz : ((N : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcpow : (N : ℂ) ^ z = Complex.exp (((Real.log N : ℝ) : ℂ) * z) := by
    rw [Complex.cpow_def_of_ne_zero hNz]
    congr 2
    rw [show ((N : ℂ)) = (((N : ℝ) : ℝ) : ℂ) by push_cast; ring]
    exact (Complex.ofReal_log hNR.le).symm
  have hdenom : ∏ j ∈ Finset.range (N + 1), (z + (j : ℂ))
      = z * ∏ n ∈ Finset.range N, (z + ((n : ℂ) + 1)) := by
    rw [Finset.prod_range_succ']
    rw [Nat.cast_zero, add_zero, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun n _ => ?_
    push_cast
    ring
  have hfactprod : ((N.factorial : ℕ) : ℂ) = ∏ n ∈ Finset.range N, ((n : ℂ) + 1) := by
    rw [show N.factorial = ∏ n ∈ Finset.range N, (n + 1) from
      (Finset.prod_range_add_one_eq_factorial N).symm]
    push_cast
    rfl
  have hfrac : ∏ n ∈ Finset.range N, (1 + z / ((n : ℂ) + 1))
      = (∏ n ∈ Finset.range N, (z + ((n : ℂ) + 1))) / ((N.factorial : ℕ) : ℂ) := by
    have h1 : ∀ n ∈ Finset.range N, (1 + z / ((n : ℂ) + 1))
        = (z + ((n : ℂ) + 1)) / ((n : ℂ) + 1) := by
      intro n _
      have hne : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
      field_simp
      ring
    rw [Finset.prod_congr rfl h1, Finset.prod_div_distrib, hfactprod]
  have hsumcast : (((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1)) : ℝ) : ℂ)
      = ∑ m ∈ Finset.range N, 1 / ((m : ℂ) + 1) := by
    push_cast
    rfl
  have hzsum : ∑ m ∈ Finset.range N, z / ((m : ℂ) + 1)
      = z * ∑ m ∈ Finset.range N, 1 / ((m : ℂ) + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring

  rw [Complex.GammaSeq, hprod, hfrac, hdenom, hcpow, hzsum, ← hsumcast]
  rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub]
  set A : ℂ := ∏ n ∈ Finset.range N, (z + ((n : ℂ) + 1)) with hA
  set E1 : ℂ := Complex.exp ((((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1)) : ℝ) : ℂ) * z)
    with hE1
  set E2 : ℂ := Complex.exp (((Real.log N : ℝ) : ℂ) * z) with hE2
  have hE1ne : E1 ≠ 0 := Complex.exp_ne_zero _
  have hE2ne : E2 ≠ 0 := Complex.exp_ne_zero _
  have hexpneg : Complex.exp (-(z * (((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1)) : ℝ) : ℂ)))
      = E1⁻¹ := by
    rw [hE1, ← Complex.exp_neg]
    congr 1
    ring
  rw [hexpneg]
  field_simp

set_option maxHeartbeats 1600000 in
theorem inv_gamma_eq_prod {z : ℂ} (hz : z ∈ Complex.integerComplement) :
    (Complex.Gamma z)⁻¹
      = z * Complex.exp ((Real.eulerMascheroniConstant : ℂ) * z)
          * ∏' n : ℕ, (1 + wTerm n z) := by
  have hzero : ∀ m : ℕ, z ≠ -(m : ℂ) := by
    intro m h
    exact hz ⟨-(m : ℤ), by push_cast; rw [h]⟩
  have hL : Tendsto (fun N => (Complex.GammaSeq z N)⁻¹) atTop (𝓝 ((Complex.Gamma z)⁻¹)) :=
    (Complex.GammaSeq_tendsto_Gamma z).inv₀ (Complex.Gamma_ne_zero hzero)
  have hhar : Tendsto (fun N : ℕ =>
      ((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1)) - Real.log N : ℝ))
      atTop (𝓝 Real.eulerMascheroniConstant) := by
    refine Real.tendsto_harmonic_sub_log.congr fun n => ?_
    rw [harmonic_cast_eq]
  have hexp : Tendsto (fun N : ℕ => Complex.exp
      ((((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1)) - Real.log N : ℝ) : ℂ) * z))
      atTop (𝓝 (Complex.exp ((Real.eulerMascheroniConstant : ℂ) * z))) := by
    have h2 : Tendsto (fun N : ℕ =>
        ((((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1)) - Real.log N : ℝ) : ℂ)))
        atTop (𝓝 ((Real.eulerMascheroniConstant : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp hhar
    exact (Complex.continuous_exp.tendsto _).comp (h2.mul_const z)
  have hP : Tendsto (fun N => ∏ n ∈ Finset.range N, (1 + wTerm n z)) atTop
      (𝓝 (∏' n : ℕ, (1 + wTerm n z))) :=
    (multipliable_one_add_wTerm z).hasProd.tendsto_prod_nat
  have hRHS : Tendsto (fun N : ℕ => z * Complex.exp
      ((((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1)) - Real.log N : ℝ) : ℂ) * z)
      * ∏ n ∈ Finset.range N, (1 + wTerm n z)) atTop
      (𝓝 (z * Complex.exp ((Real.eulerMascheroniConstant : ℂ) * z)
        * ∏' n : ℕ, (1 + wTerm n z))) :=
    (tendsto_const_nhds.mul hexp).mul hP
  have heq : ∀ᶠ N in atTop, (Complex.GammaSeq z N)⁻¹
      = z * Complex.exp
        ((((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1)) - Real.log N : ℝ) : ℂ) * z)
      * ∏ n ∈ Finset.range N, (1 + wTerm n z) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    exact inv_gammaSeq_eq hz hN
  exact tendsto_nhds_unique (hL.congr' heq) hRHS

set_option maxHeartbeats 1600000 in
lemma logDeriv_one_add_wTerm {z : ℂ} (hz : z ∈ Complex.integerComplement) (n : ℕ) :
    logDeriv (fun s => 1 + wTerm n s) z = 1 / (z + n + 1) - 1 / ((n : ℂ) + 1) := by
  have hn1 : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
  have hzn : z + ((n : ℂ) + 1) ≠ 0 := by
    have := Complex.integerComplement_add_ne_zero hz ((n : ℤ) + 1)
    push_cast at this ⊢
    convert this using 2
  have hzn' : z + (n : ℂ) + 1 ≠ 0 := by
    rw [add_assoc]
    exact hzn
  have hfun : (fun s => 1 + wTerm n s)
      = fun s : ℂ => (1 + s / ((n : ℂ) + 1)) * Complex.exp (-(s / ((n : ℂ) + 1))) := by
    funext s
    exact one_add_wTerm n s
  rw [hfun]
  have h1z : (1 + z / ((n : ℂ) + 1)) ≠ 0 := by
    intro h
    apply hzn
    have h2 := congrArg (fun t => t * ((n : ℂ) + 1)) h
    simp only [add_mul, one_mul, zero_mul] at h2
    rw [div_mul_cancel₀ _ hn1] at h2
    rw [← h2]
    ring
  have hd1 : HasDerivAt (fun s : ℂ => 1 + s / ((n : ℂ) + 1)) (1 / ((n : ℂ) + 1)) z := by
    have h3 := ((hasDerivAt_id z).div_const ((n : ℂ) + 1)).const_add 1
    simpa [one_div] using h3
  have hd2 : HasDerivAt (fun s : ℂ => Complex.exp (-(s / ((n : ℂ) + 1))))
      (-(1 / ((n : ℂ) + 1)) * Complex.exp (-(z / ((n : ℂ) + 1)))) z := by
    have hlin : HasDerivAt (fun s : ℂ => -(s / ((n : ℂ) + 1))) (-(1 / ((n : ℂ) + 1))) z := by
      exact ((hasDerivAt_id z).div_const ((n : ℂ) + 1)).neg
    have h5 := hlin.cexp
    simpa [mul_comm] using h5
  have hprod : HasDerivAt
      (fun s : ℂ => (1 + s / ((n : ℂ) + 1)) * Complex.exp (-(s / ((n : ℂ) + 1))))
      (1 / ((n : ℂ) + 1) * Complex.exp (-(z / ((n : ℂ) + 1)))
        + (1 + z / ((n : ℂ) + 1)) * (-(1 / ((n : ℂ) + 1)) * Complex.exp (-(z / ((n : ℂ) + 1))))) z :=
    hd1.mul hd2
  unfold logDeriv
  rw [Pi.div_apply, hprod.deriv]
  have hexpne : Complex.exp (-(z / ((n : ℂ) + 1))) ≠ 0 := Complex.exp_ne_zero _
  have h3 : (1 : ℂ) + (n : ℂ) + z ≠ 0 := by
    intro h
    apply hzn'
    linear_combination h
  field_simp [h3]
  have h4 : ((1 : ℂ) + (n : ℂ) + z) * ((1 + (n : ℂ) + z)⁻¹) = 1 := mul_inv_cancel₀ h3
  linear_combination (-z) * h4

set_option maxHeartbeats 1600000 in
theorem summable_digamma_series {z : ℂ} (hz : z ∈ Complex.integerComplement) :
    Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) - 1 / (z + n + 1)) := by
  refine Summable.of_norm ?_
  refine Summable.of_norm_bounded_eventually
    (g := fun n : ℕ => 2 * ‖z‖ * ((((n : ℝ) + 1) ^ 2)⁻¹)) ?_ ?_
  · have h1 : Summable (fun n : ℕ => (((n : ℝ) + 1) ^ 2)⁻¹) := by
      have h2 : Summable (fun n : ℕ => (((n : ℝ)) ^ 2)⁻¹) := by
        have h3 := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
        have heq : (fun n : ℕ => ((n : ℝ) ^ (2 : ℝ))⁻¹) = fun n : ℕ => (((n : ℝ)) ^ 2)⁻¹ := by
          funext n
          rw [show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        rwa [heq] at h3
      have h4 := (summable_nat_add_iff 1).mpr h2
      simpa [add_comm] using h4
    exact h1.mul_left _
  · rw [Nat.cofinite_eq_atTop]
    filter_upwards [Filter.eventually_ge_atTop ⌈2 * ‖z‖⌉₊] with n hn
    have hn1 : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
    have hzn : z + ((n : ℂ) + 1) ≠ 0 := by
      have := Complex.integerComplement_add_ne_zero hz ((n : ℤ) + 1)
      push_cast at this ⊢
      convert this using 2
    have hzn' : z + (n : ℂ) + 1 ≠ 0 := by
      rw [add_assoc]
      exact hzn
    have hident : 1 / ((n : ℂ) + 1) - 1 / (z + n + 1)
        = z / (((n : ℂ) + 1) * (z + n + 1)) := by
      field_simp
      ring
    have h2n : 2 * ‖z‖ ≤ (n : ℝ) := by
      calc 2 * ‖z‖ ≤ (⌈2 * ‖z‖⌉₊ : ℝ) := Nat.le_ceil _
        _ ≤ (n : ℝ) := by exact_mod_cast hn
    have hlow : ((n : ℝ) + 1) / 2 ≤ ‖z + (n : ℂ) + 1‖ := by
      have h1 : ‖((n : ℂ) + 1)‖ - ‖z‖ ≤ ‖z + (n : ℂ) + 1‖ := by
        have h2 := norm_sub_le (z + (n : ℂ) + 1) z
        have h3 : (z + (n : ℂ) + 1) - z = ((n : ℂ) + 1) := by ring
        rw [h3] at h2
        linarith
      rw [norm_natCast_add_one] at h1
      linarith [norm_nonneg z]
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), hident, norm_div, norm_mul,
      norm_natCast_add_one]
    calc ‖z‖ / (((n : ℝ) + 1) * ‖z + (n : ℂ) + 1‖)
        ≤ ‖z‖ / (((n : ℝ) + 1) * (((n : ℝ) + 1) / 2)) := by
          gcongr
      _ = 2 * ‖z‖ * ((((n : ℝ) + 1) ^ 2)⁻¹) := by
          field_simp

set_option maxHeartbeats 1600000 in
theorem hasSum_digamma_series {z : ℂ} (hz : z ∈ Complex.integerComplement) :
    HasSum (fun n : ℕ => 1 / ((n : ℂ) + 1) - 1 / (z + n + 1))
      (Complex.digamma z + (Real.eulerMascheroniConstant : ℂ) + 1 / z) := by
  set γc : ℂ := ((Real.eulerMascheroniConstant : ℝ) : ℂ) with hγc
  have hz0 : z ≠ 0 := Complex.integerComplement.ne_zero hz
  have hzero : ∀ m : ℕ, z ≠ -(m : ℂ) := by
    intro m h
    exact hz ⟨-(m : ℤ), by push_cast; rw [h]⟩
  have hΓne : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero hzero
  have hopenZ : IsOpen Complex.integerComplement := isOpen_compl_range_intCast
  set U : Set ℂ := Metric.ball (0 : ℂ) (‖z‖ + 1) with hU
  have hUopen : IsOpen U := Metric.isOpen_ball
  have hzU : z ∈ U := by
    rw [hU, Metric.mem_ball, dist_zero_right]
    linarith [norm_nonneg z]
  have htend : MultipliableLocallyUniformlyOn (fun n (s : ℂ) => 1 + wTerm n s) U := by
    refine Summable.multipliableLocallyUniformlyOn_nat_one_add hUopen
      (summable_wBound (‖z‖ + 1)) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop ⌈‖z‖ + 1⌉₊] with n hn x hx
      have hx1 : ‖x‖ ≤ ‖z‖ + 1 := by
        rw [hU, Metric.mem_ball, dist_zero_right] at hx
        linarith
      have hn1 : ‖z‖ + 1 ≤ (n : ℝ) + 1 := by
        calc ‖z‖ + 1 ≤ (⌈‖z‖ + 1⌉₊ : ℝ) := Nat.le_ceil _
          _ ≤ (n : ℝ) := by exact_mod_cast hn
          _ ≤ (n : ℝ) + 1 := by linarith
      calc ‖wTerm n x‖ ≤ 3 * (‖x‖ / ((n : ℝ) + 1)) ^ 2 :=
            norm_wTerm_le (le_trans hx1 hn1)
        _ ≤ 3 * ((‖z‖ + 1) / ((n : ℝ) + 1)) ^ 2 := by
            gcongr
    · intro n
      have hc : Continuous (wTerm n) := by
        unfold wTerm
        fun_prop
      exact hc.continuousOn
  have hfne : ∀ n : ℕ, (fun s : ℂ => 1 + wTerm n s) z ≠ 0 := by
    intro n
    have hn1 : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
    have hzn : z + ((n : ℂ) + 1) ≠ 0 := by
      have := Complex.integerComplement_add_ne_zero hz ((n : ℤ) + 1)
      push_cast at this ⊢
      convert this using 2
    simp only [one_add_wTerm]
    apply mul_ne_zero _ (Complex.exp_ne_zero _)
    intro h
    apply hzn
    have h2 := congrArg (fun t => t * ((n : ℂ) + 1)) h
    simp only [add_mul, one_mul, zero_mul] at h2
    rw [div_mul_cancel₀ _ hn1] at h2
    rw [← h2]
    ring
  have hgne : z * Complex.exp (γc * z) ≠ 0 := mul_ne_zero hz0 (Complex.exp_ne_zero _)
  have hPne : (∏' n : ℕ, (1 + wTerm n z)) ≠ 0 := by
    intro h
    have h2 := inv_gamma_eq_prod hz
    rw [← hγc, h, mul_zero] at h2
    exact inv_ne_zero hΓne h2
  have hsummable : Summable fun n : ℕ => logDeriv (fun s => 1 + wTerm n s) z := by
    have hcongr : (fun n : ℕ => logDeriv (fun s => 1 + wTerm n s) z)
        = fun n : ℕ => -(1 / ((n : ℂ) + 1) - 1 / (z + n + 1)) := by
      funext n
      rw [logDeriv_one_add_wTerm hz n]
      ring
    rw [hcongr]
    exact (summable_digamma_series hz).neg
  have hlogP : logDeriv (fun s => ∏' n : ℕ, (1 + wTerm n s)) z
      = ∑' n : ℕ, logDeriv (fun s => 1 + wTerm n s) z := by
    refine logDeriv_tprod_eq_tsum hUopen hzU hfne ?_ hsummable htend hPne
    intro n
    have hd : Differentiable ℂ fun s : ℂ => 1 + wTerm n s := by
      unfold wTerm
      fun_prop
    exact hd.differentiableOn
  have hgdiff : Differentiable ℂ fun s : ℂ => s * Complex.exp (γc * s) := by
    fun_prop
  have hPdiff : DifferentiableAt ℂ (fun s => ∏' n : ℕ, (1 + wTerm n s)) z := by
    have hev : (fun s : ℂ => (Complex.Gamma s)⁻¹ / (s * Complex.exp (γc * s)))
        =ᶠ[nhds z] (fun s => ∏' n : ℕ, (1 + wTerm n s)) := by
      filter_upwards [hopenZ.mem_nhds hz] with s hs
      have h2 := inv_gamma_eq_prod hs
      rw [← hγc] at h2
      have hsne : s * Complex.exp (γc * s) ≠ 0 :=
        mul_ne_zero (Complex.integerComplement.ne_zero hs) (Complex.exp_ne_zero _)
      rw [h2]
      exact mul_div_cancel_left₀ _ hsne
    have hd : DifferentiableAt ℂ
        (fun s : ℂ => (Complex.Gamma s)⁻¹ / (s * Complex.exp (γc * s))) z := by
      refine DifferentiableAt.div ?_ (hgdiff z) hgne
      exact Complex.differentiable_one_div_Gamma z
    exact hd.congr_of_eventuallyEq hev.symm
  have hldinv : logDeriv (fun s => (Complex.Gamma s)⁻¹) z = -Complex.digamma z := by
    have h1 : logDeriv ((·⁻¹) ∘ Complex.Gamma) z
        = logDeriv (·⁻¹) (Complex.Gamma z) * deriv Complex.Gamma z := by
      refine logDeriv_comp ?_ (Complex.differentiableAt_Gamma z hzero)
      exact differentiableAt_inv hΓne
    rw [show (fun s => (Complex.Gamma s)⁻¹) = (·⁻¹) ∘ Complex.Gamma from rfl, h1, logDeriv_inv]
    rw [Complex.digamma_def, logDeriv_apply]
    field_simp
  have hev2 : (fun s => (Complex.Gamma s)⁻¹)
      =ᶠ[nhds z] fun s => (s * Complex.exp (γc * s)) * ∏' n : ℕ, (1 + wTerm n s) := by
    filter_upwards [hopenZ.mem_nhds hz] with s hs
    have h2 := inv_gamma_eq_prod hs
    rw [← hγc] at h2
    rw [h2]
  have hlogeq : logDeriv (fun s => (Complex.Gamma s)⁻¹) z
      = logDeriv (fun s => (s * Complex.exp (γc * s)) * ∏' n : ℕ, (1 + wTerm n s)) z := by
    unfold logDeriv
    rw [Pi.div_apply, Pi.div_apply, hev2.deriv_eq, hev2.eq_of_nhds]
  have hmul : logDeriv (fun s => (s * Complex.exp (γc * s)) * ∏' n : ℕ, (1 + wTerm n s)) z
      = logDeriv (fun s : ℂ => s * Complex.exp (γc * s)) z
        + logDeriv (fun s => ∏' n : ℕ, (1 + wTerm n s)) z :=
    logDeriv_mul z hgne hPne (hgdiff z) hPdiff
  have hldg : logDeriv (fun s : ℂ => s * Complex.exp (γc * s)) z = 1 / z + γc := by
    have hder : HasDerivAt (fun s : ℂ => s * Complex.exp (γc * s))
        (1 * Complex.exp (γc * z) + z * (γc * Complex.exp (γc * z))) z := by
      have h1 : HasDerivAt (fun s : ℂ => Complex.exp (γc * s)) (γc * Complex.exp (γc * z)) z := by
        have hlin : HasDerivAt (fun s : ℂ => γc * s) γc z := by
          simpa using (hasDerivAt_id z).const_mul γc
        have h5 := hlin.cexp
        simpa [mul_comm] using h5
      exact (hasDerivAt_id z).mul h1
    unfold logDeriv
    rw [Pi.div_apply, hder.deriv]
    have he : Complex.exp (γc * z) ≠ 0 := Complex.exp_ne_zero _
    field_simp
  have hmain : -Complex.digamma z
      = (1 / z + γc) + ∑' n : ℕ, logDeriv (fun s => 1 + wTerm n s) z := by
    rw [← hldinv, hlogeq, hmul, hldg, hlogP]
  have htsum : ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (z + n + 1))
      = Complex.digamma z + γc + 1 / z := by
    have h1 : ∑' n : ℕ, logDeriv (fun s => 1 + wTerm n s) z
        = ∑' n : ℕ, -(1 / ((n : ℂ) + 1) - 1 / (z + n + 1)) := by
      congr 1
      funext n
      rw [logDeriv_one_add_wTerm hz n]
      ring
    rw [h1, tsum_neg] at hmain
    linear_combination hmain
  have h := (summable_digamma_series hz).hasSum
  rwa [htsum] at h

end DigammaSeries

end Zeta23

end
end

/- Module Zeta23.GammaFacts.StirlingVert -/
section
noncomputable section

namespace Zeta23

namespace StirlingVert

open Complex Filter Topology MeasureTheory intervalIntegral Set

set_option maxHeartbeats 1600000 in
theorem intervalIntegral_mul_const_C (c : ℂ) (f : ℝ → ℂ) (a b : ℝ) :
    ∫ x in a..b, f x * c = (∫ x in a..b, f x) * c :=
  intervalIntegral.integral_mul_const c f

set_option maxHeartbeats 1600000 in
theorem abs_im_le_norm_add {w : ℂ} (x : ℝ) : |w.im| ≤ ‖(x : ℂ) + w‖ := by
  have := Complex.abs_im_le_norm ((x : ℂ) + w)
  simpa using this

set_option maxHeartbeats 1600000 in
theorem re_add_pos {w : ℂ} (hw : 0 < w.re) {x : ℝ} (hx : 0 ≤ x) : 0 < ((x : ℂ) + w).re := by
  simp; linarith

set_option maxHeartbeats 1600000 in
theorem add_mem_slitPlane {w : ℂ} (hw : 0 < w.re) {x : ℝ} (hx : 0 ≤ x) :
    (x : ℂ) + w ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (re_add_pos hw hx))

set_option maxHeartbeats 1600000 in
theorem add_ne_zero {w : ℂ} (hw : 0 < w.re) {x : ℝ} (hx : 0 ≤ x) : (x : ℂ) + w ≠ 0 :=
  fun h => by have := re_add_pos hw hx; rw [h] at this; simp at this

set_option maxHeartbeats 1600000 in
theorem hasDerivAt_log_add {w : ℂ} (hw : 0 < w.re) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (fun y : ℝ => Complex.log ((y : ℂ) + w)) (((x : ℂ) + w)⁻¹) x := by
  have h1 : HasDerivAt (fun z : ℂ => Complex.log (z + w)) (((x : ℂ) + w)⁻¹) (x : ℂ) := by
    have := (Complex.hasDerivAt_log (add_mem_slitPlane hw hx)).comp (x : ℂ)
      ((hasDerivAt_id (x : ℂ)).add_const w)
    simpa [Function.comp_def] using this
  exact h1.comp_ofReal

set_option maxHeartbeats 1600000 in
theorem integral_inv_add_eq_log_sub {w : ℂ} (hw : 0 < w.re) {m : ℝ} (hm : 0 ≤ m) :
    ∫ x in m..(m + 1), ((x : ℂ) + w)⁻¹
      = Complex.log (((m + 1 : ℝ) : ℂ) + w) - Complex.log ((m : ℂ) + w) := by
  have hcont : ContinuousOn (fun x : ℝ => ((x : ℂ) + w)⁻¹) (uIcc m (m + 1)) := by
    apply ContinuousOn.inv₀ (by fun_prop)
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    exact add_ne_zero hw (by linarith [hx.1])
  rw [integral_eq_sub_of_hasDerivAt (f := fun y : ℝ => Complex.log ((y : ℂ) + w))
    (fun x hx => by
      rw [uIcc_of_le (by linarith)] at hx
      exact hasDerivAt_log_add hw (by linarith [hx.1]))
    (hcont.intervalIntegrable)]

set_option maxHeartbeats 1600000 in
theorem inv_add_expand {w : ℂ} {x m : ℝ} (hxw : (x : ℂ) + w ≠ 0) (hmw : (m : ℂ) + w ≠ 0) :
    ((x : ℂ) + w)⁻¹
      = ((m : ℂ) + w)⁻¹ - ((x - m : ℝ) : ℂ) / ((m : ℂ) + w) ^ 2
        + ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w)) := by
  field_simp
  push_cast
  ring

def eps (w : ℂ) (m : ℝ) : ℂ :=
  ∫ x in m..(m + 1), ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))

set_option maxHeartbeats 1600000 in
theorem integral_inv_add_eq {w : ℂ} (hw : 0 < w.re) {m : ℝ} (hm : 0 ≤ m) :
    ∫ x in m..(m + 1), ((x : ℂ) + w)⁻¹
      = ((m : ℂ) + w)⁻¹ - (1 / 2 : ℂ) / ((m : ℂ) + w) ^ 2 + eps w m := by
  have hmw := add_ne_zero hw hm
  have hcongr : ∫ x in m..(m + 1), ((x : ℂ) + w)⁻¹ = ∫ x in m..(m + 1),
      (((m : ℂ) + w)⁻¹ - ((x - m : ℝ) : ℂ) / ((m : ℂ) + w) ^ 2
        + ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))) := by
    apply integral_congr
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    exact inv_add_expand (add_ne_zero hw (by linarith [hx.1])) hmw
  rw [hcongr]
  have hI : ∀ {f : ℝ → ℂ}, Continuous f → IntervalIntegrable f volume m (m + 1) :=
    fun hf => hf.intervalIntegrable _ _
  have hR : IntervalIntegrable (fun x : ℝ =>
      ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))) volume m (m + 1) := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    exact mul_ne_zero (pow_ne_zero _ hmw) (add_ne_zero hw (by linarith [hx.1]))
  have hmid : ∫ x in m..(m + 1), ((x - m : ℝ) : ℂ) / ((m : ℂ) + w) ^ 2
      = ((1 / 2 : ℝ) : ℂ) * ((((m : ℂ) + w) ^ 2)⁻¹) := by
    have e : (fun x : ℝ => ((x - m : ℝ) : ℂ) / ((m : ℂ) + w) ^ 2)
        = fun x : ℝ => ((x - m : ℝ) : ℂ) * ((((m : ℂ) + w) ^ 2)⁻¹) := by
      funext x; rw [div_eq_mul_inv]
    rw [e, intervalIntegral_mul_const_C, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_comp_sub_right (fun u : ℝ => u) m]
    simp only [sub_self, add_sub_cancel_left, integral_id]
    norm_num
  rw [integral_add ((hI (by fun_prop)).sub (hI (by fun_prop))) hR,
    integral_sub (hI (by fun_prop)) (hI (by fun_prop)), intervalIntegral.integral_const, hmid,
    show m + 1 - m = (1 : ℝ) by ring, one_smul]
  unfold eps
  push_cast
  ring

set_option maxHeartbeats 1600000 in
theorem norm_eps_le {w : ℂ} (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) {m : ℝ} (hm : 0 ≤ m) :
    ‖eps w m‖ ≤ 1 / (3 * ‖(m : ℂ) + w‖ ^ 2 * |w.im|) := by
  have hmw := add_ne_zero hw hm
  have hM : 0 < ‖(m : ℂ) + w‖ := norm_pos_iff.mpr hmw
  have ht0 : 0 < |w.im| := by linarith
  unfold eps
  calc ‖∫ x in m..(m + 1), ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))‖
      ≤ ∫ x in m..(m + 1), ‖((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by linarith)
    _ ≤ ∫ x in m..(m + 1), (x - m) ^ 2 / (‖(m : ℂ) + w‖ ^ 2 * |w.im|) := by
        apply intervalIntegral.integral_mono_on (by linarith)
        · refine (ContinuousOn.intervalIntegrable ?_).norm
          apply ContinuousOn.div (by fun_prop) (by fun_prop)
          intro x hx
          rw [uIcc_of_le (by linarith)] at hx
          exact mul_ne_zero (pow_ne_zero _ hmw) (add_ne_zero hw (by linarith [hx.1]))
        · exact (by fun_prop : Continuous fun x : ℝ => (x - m) ^ 2 / (‖(m : ℂ) + w‖ ^ 2 * |w.im|))
            |>.intervalIntegrable _ _
        · intro x hx
          have hx0 : 0 ≤ x := by linarith [hx.1]
          have hxw : |w.im| ≤ ‖(x : ℂ) + w‖ := abs_im_le_norm_add x
          rw [norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
            sq_abs]
          apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_left hxw (by positivity)
    _ = 1 / (3 * ‖(m : ℂ) + w‖ ^ 2 * |w.im|) := by
        rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_right (fun u : ℝ => u ^ 2) m]
        simp only [sub_self, add_sub_cancel_left, integral_pow]
        norm_num
        field_simp

section Seq

variable {w : ℂ}

set_option maxHeartbeats 1600000 in
theorem natp1_re_pos (hw : 0 < w.re) (n : ℕ) : 0 < ((n : ℂ) + 1 + w).re := by
  simp; positivity

set_option maxHeartbeats 1600000 in
theorem natp1_ne_zero (hw : 0 < w.re) (n : ℕ) : (n : ℂ) + 1 + w ≠ 0 := fun h => by
  have := natp1_re_pos hw n; rw [h] at this; simp at this

set_option maxHeartbeats 1600000 in
theorem natp1_le_norm (hw : 0 < w.re) (n : ℕ) : (n : ℝ) + 1 ≤ ‖(n : ℂ) + 1 + w‖ := by
  have h := Complex.re_le_norm ((n : ℂ) + 1 + w)
  simp at h; linarith

set_option maxHeartbeats 1600000 in
theorem inv_natp1_eq (hw : 0 < w.re) (n : ℕ) :
    ((n : ℂ) + 1 + w)⁻¹
      = (Complex.log (((n + 1 : ℕ) : ℂ) + 1 + w) - Complex.log ((n : ℂ) + 1 + w))
        + (1 / 2 : ℂ) / ((n : ℂ) + 1 + w) ^ 2 - eps w ((n : ℝ) + 1) := by
  have hm : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  have h1 := integral_inv_add_eq hw hm
  have h2 := integral_inv_add_eq_log_sub hw hm
  rw [h2] at h1
  have e1 : ((((n : ℝ) + 1 : ℝ)) : ℂ) + w = (n : ℂ) + 1 + w := by push_cast; ring
  have e2 : ((((n : ℝ) + 1 + 1 : ℝ)) : ℂ) + w = ((n + 1 : ℕ) : ℂ) + 1 + w := by push_cast; ring
  rw [e1, e2] at h1
  linear_combination (-1 : ℂ) * h1

def rho (w : ℂ) (n : ℕ) : ℂ := 1 / (((n : ℂ) + 1 + w) ^ 2 * ((n : ℂ) + 2 + w))

set_option maxHeartbeats 1600000 in
theorem inv_natp1_sq_eq (hw : 0 < w.re) (n : ℕ) :
    1 / ((n : ℂ) + 1 + w) ^ 2
      = (((n : ℂ) + 1 + w)⁻¹ - (((n + 1 : ℕ) : ℂ) + 1 + w)⁻¹) + rho w n := by
  have h1 := natp1_ne_zero hw n
  have h2 := natp1_ne_zero hw (n + 1)
  have e : ((n + 1 : ℕ) : ℂ) + 1 + w = (n : ℂ) + 2 + w := by push_cast; ring
  rw [e] at h2 ⊢
  unfold rho
  field_simp
  ring

set_option maxHeartbeats 1600000 in
theorem norm_rho_le (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) (n : ℕ) :
    ‖rho w n‖ ≤ 1 / (‖(n : ℂ) + 1 + w‖ ^ 2 * |w.im|) := by
  have h1 := natp1_ne_zero hw n
  have hn2 : |w.im| ≤ ‖(n : ℂ) + 2 + w‖ := by
    have := Complex.abs_im_le_norm ((n : ℂ) + 2 + w); simpa using this
  have ht0 : 0 < |w.im| := by linarith
  unfold rho
  rw [norm_div, norm_one, norm_mul, norm_pow]
  apply div_le_div_of_nonneg_left zero_le_one (by positivity)
  exact mul_le_mul_of_nonneg_left hn2 (by positivity)

set_option maxHeartbeats 1600000 in
theorem norm_eps_natp1_le (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) (n : ℕ) :
    ‖eps w ((n : ℝ) + 1)‖ ≤ 1 / (3 * ‖(n : ℂ) + 1 + w‖ ^ 2 * |w.im|) := by
  have := norm_eps_le hw ht (m := (n : ℝ) + 1) (by positivity)
  rw [show ((((n : ℝ) + 1 : ℝ)) : ℂ) + w = (n : ℂ) + 1 + w by push_cast; ring] at this
  exact this

set_option maxHeartbeats 1600000 in
theorem partial_sum_eq (hw : 0 < w.re) (N : ℕ) :
    ∑ n ∈ Finset.range N, (1 / ((n : ℂ) + 1) - 1 / (w + n + 1))
      = (∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1))
        - (Complex.log ((N : ℂ) + 1 + w) - Complex.log ((0 : ℕ) + 1 + w : ℂ))
        - (1 / 2 : ℂ) * (((0 : ℕ) + 1 + w : ℂ)⁻¹ - ((N : ℂ) + 1 + w)⁻¹
            + ∑ n ∈ Finset.range N, rho w n)
        + ∑ n ∈ Finset.range N, eps w ((n : ℝ) + 1) := by
  rw [Finset.sum_sub_distrib]
  have hterm : ∀ n ∈ Finset.range N, (1 : ℂ) / (w + n + 1)
      = (Complex.log (((n + 1 : ℕ) : ℂ) + 1 + w) - Complex.log ((n : ℂ) + 1 + w))
        + (1 / 2 : ℂ) * ((((n : ℂ) + 1 + w)⁻¹ - (((n + 1 : ℕ) : ℂ) + 1 + w)⁻¹) + rho w n)
        - eps w ((n : ℝ) + 1) := by
    intro n _
    have A := inv_natp1_eq hw n
    have B := inv_natp1_sq_eq hw n
    rw [show (1 : ℂ) / (w + n + 1) = ((n : ℂ) + 1 + w)⁻¹ by rw [one_div]; ring_nf]
    linear_combination A + (1 / 2 : ℂ) * B
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_range_sub (fun n => Complex.log ((n : ℂ) + 1 + w)) N, ← Finset.mul_sum,
    Finset.sum_add_distrib, Finset.sum_range_sub' (fun n => ((n : ℂ) + 1 + w)⁻¹) N]
  push_cast
  ring

set_option maxHeartbeats 1600000 in
theorem norm_sq_natp1_ge (hw : 0 < w.re) (n : ℕ) :
    ((n : ℝ) + 1) ^ 2 + w.im ^ 2 ≤ ‖(n : ℂ) + 1 + w‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hre : ((n : ℂ) + 1 + w).re = (n : ℝ) + 1 + w.re := by simp
  have him : ((n : ℂ) + 1 + w).im = w.im := by simp
  rw [hre, him]
  nlinarith

set_option maxHeartbeats 1600000 in
theorem inv_norm_sq_le_telescope (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) (n : ℕ) :
    1 / ‖(n : ℂ) + 1 + w‖ ^ 2 ≤ 2 * (1 / ((n : ℝ) + |w.im|) - 1 / ((n : ℝ) + 1 + |w.im|)) := by
  have h1 := norm_sq_natp1_ge hw n
  have ht0 : 0 < |w.im| := by linarith
  have hpos : 0 < ((n : ℝ) + 1) ^ 2 + w.im ^ 2 := by positivity
  have htele : 1 / ((n : ℝ) + |w.im|) - 1 / ((n : ℝ) + 1 + |w.im|)
      = 1 / (((n : ℝ) + |w.im|) * ((n : ℝ) + 1 + |w.im|)) := by
    field_simp; ring
  rw [htele]
  have hsq : w.im ^ 2 = |w.im| ^ 2 := (sq_abs _).symm
  calc 1 / ‖(n : ℂ) + 1 + w‖ ^ 2 ≤ 1 / (((n : ℝ) + 1) ^ 2 + w.im ^ 2) :=
        div_le_div_of_nonneg_left zero_le_one hpos h1
    _ ≤ 2 * (1 / (((n : ℝ) + |w.im|) * ((n : ℝ) + 1 + |w.im|))) := by
        rw [hsq, ← div_eq_mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg ((n : ℝ) + 1 - |w.im|)]

set_option maxHeartbeats 1600000 in
theorem sum_inv_norm_sq_le (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) (N : ℕ) :
    ∑ n ∈ Finset.range N, 1 / ‖(n : ℂ) + 1 + w‖ ^ 2 ≤ 2 / |w.im| := by
  have ht0 : 0 < |w.im| := by linarith
  calc ∑ n ∈ Finset.range N, 1 / ‖(n : ℂ) + 1 + w‖ ^ 2
      ≤ ∑ n ∈ Finset.range N, 2 * (1 / ((n : ℝ) + |w.im|) - 1 / ((n : ℝ) + 1 + |w.im|)) :=
        Finset.sum_le_sum fun n _ => inv_norm_sq_le_telescope hw ht n
    _ = 2 * (1 / |w.im| - 1 / ((N : ℝ) + |w.im|)) := by
        rw [← Finset.mul_sum, Finset.sum_congr rfl (fun (i : ℕ) _ => by
          rw [show ((i : ℝ) + 1 + |w.im|) = (((i + 1 : ℕ) : ℝ) + |w.im|) by push_cast; ring]),
          Finset.sum_range_sub' (fun n : ℕ => 1 / ((n : ℝ) + |w.im|)) N]
        push_cast
        ring
    _ ≤ 2 / |w.im| := by
        have : 0 ≤ 1 / ((N : ℝ) + |w.im|) := by positivity
        rw [div_eq_mul_one_div 2]
        linarith

set_option maxHeartbeats 1600000 in
theorem summable_inv_norm_sq (hw : 0 < w.re) :
    Summable (fun n : ℕ => 1 / ‖(n : ℂ) + 1 + w‖ ^ 2) := by
  have hs : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
    have := (Real.summable_one_div_nat_pow.mpr one_lt_two)
    exact_mod_cast (summable_nat_add_iff 1).mpr this
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hs
  exact div_le_div_of_nonneg_left zero_le_one (by positivity)
    (pow_le_pow_left₀ (by positivity) (natp1_le_norm hw n) 2)

set_option maxHeartbeats 1600000 in
theorem summable_rho (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) : Summable (rho w) := by
  refine Summable.of_norm_bounded ((summable_inv_norm_sq hw).mul_left (1 / |w.im|)) fun n => ?_
  refine le_trans (norm_rho_le hw ht n) (le_of_eq ?_)
  field_simp

set_option maxHeartbeats 1600000 in
theorem summable_eps (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) :
    Summable (fun n : ℕ => eps w ((n : ℝ) + 1)) := by
  refine Summable.of_norm_bounded ((summable_inv_norm_sq hw).mul_left (1 / (3 * |w.im|)))
    fun n => ?_
  refine le_trans (norm_eps_natp1_le hw ht n) (le_of_eq ?_)
  field_simp

set_option maxHeartbeats 1600000 in
theorem summable_norm_rho (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) : Summable (fun n => ‖rho w n‖) := by
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
    ((summable_inv_norm_sq hw).mul_left (1 / |w.im|))
  refine le_trans (norm_rho_le hw ht n) (le_of_eq ?_)
  field_simp

set_option maxHeartbeats 1600000 in
theorem summable_norm_eps (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) :
    Summable (fun n : ℕ => ‖eps w ((n : ℝ) + 1)‖) := by
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
    ((summable_inv_norm_sq hw).mul_left (1 / (3 * |w.im|)))
  refine le_trans (norm_eps_natp1_le hw ht n) (le_of_eq ?_)
  field_simp

set_option maxHeartbeats 1600000 in
theorem tsum_inv_norm_sq_le (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) :
    ∑' n : ℕ, 1 / ‖(n : ℂ) + 1 + w‖ ^ 2 ≤ 2 / |w.im| :=
  Real.tsum_le_of_sum_range_le (fun n => by positivity) (sum_inv_norm_sq_le hw ht)

set_option maxHeartbeats 1600000 in
theorem norm_tsum_rho_le (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) :
    ‖∑' n, rho w n‖ ≤ 2 / w.im ^ 2 := by
  have ht0 : 0 < |w.im| := by linarith
  have hS := tsum_inv_norm_sq_le hw ht
  calc ‖∑' n, rho w n‖ ≤ ∑' n, ‖rho w n‖ := norm_tsum_le_tsum_norm (summable_norm_rho hw ht)
    _ ≤ ∑' n : ℕ, (1 / |w.im|) * (1 / ‖(n : ℂ) + 1 + w‖ ^ 2) := by
        refine Summable.tsum_le_tsum (fun n => ?_) (summable_norm_rho hw ht)
          ((summable_inv_norm_sq hw).mul_left _)
        refine le_trans (norm_rho_le hw ht n) (le_of_eq ?_)
        field_simp
    _ = (1 / |w.im|) * ∑' n : ℕ, 1 / ‖(n : ℂ) + 1 + w‖ ^ 2 := tsum_mul_left
    _ ≤ (1 / |w.im|) * (2 / |w.im|) := by gcongr
    _ = 2 / w.im ^ 2 := by rw [← sq_abs]; field_simp

set_option maxHeartbeats 1600000 in
theorem norm_tsum_eps_le (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) :
    ‖∑' n : ℕ, eps w ((n : ℝ) + 1)‖ ≤ (2 / 3) / w.im ^ 2 := by
  have ht0 : 0 < |w.im| := by linarith
  have hS := tsum_inv_norm_sq_le hw ht
  calc ‖∑' n : ℕ, eps w ((n : ℝ) + 1)‖ ≤ ∑' n : ℕ, ‖eps w ((n : ℝ) + 1)‖ :=
        norm_tsum_le_tsum_norm (summable_norm_eps hw ht)
    _ ≤ ∑' n : ℕ, (1 / (3 * |w.im|)) * (1 / ‖(n : ℂ) + 1 + w‖ ^ 2) := by
        refine Summable.tsum_le_tsum (fun n => ?_) (summable_norm_eps hw ht)
          ((summable_inv_norm_sq hw).mul_left _)
        refine le_trans (norm_eps_natp1_le hw ht n) (le_of_eq ?_)
        field_simp
    _ = (1 / (3 * |w.im|)) * ∑' n : ℕ, 1 / ‖(n : ℂ) + 1 + w‖ ^ 2 := tsum_mul_left
    _ ≤ (1 / (3 * |w.im|)) * (2 / |w.im|) := by gcongr
    _ = (2 / 3) / w.im ^ 2 := by rw [← sq_abs]; field_simp

set_option maxHeartbeats 1600000 in
theorem tendsto_harmonic_sub_clog (hw : 0 < w.re) :
    Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1))
      - Complex.log ((N : ℂ) + 1 + w)) atTop (𝓝 (Real.eulerMascheroniConstant : ℂ)) := by

  have hdecomp : ∀ N : ℕ, (∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1))
      - Complex.log ((N : ℂ) + 1 + w)
      = (((harmonic N : ℚ) : ℝ) - Real.log ((N : ℝ) + 1) : ℝ)
        - Complex.log (1 + w / ((N : ℂ) + 1)) := by
    intro N
    have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hN1 : (N : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero N
    have hq' : 1 + w / ((N : ℂ) + 1) = ((N : ℂ) + 1 + w) / ((N : ℂ) + 1) := by
      field_simp
    have hq : 1 + w / ((N : ℂ) + 1) ≠ 0 := by
      rw [hq']; exact div_ne_zero (natp1_ne_zero hw N) hN1
    have hlog : Complex.log ((N : ℂ) + 1 + w)
        = Real.log ((N : ℝ) + 1) + Complex.log (1 + w / ((N : ℂ) + 1)) := by
      rw [← Complex.log_ofReal_mul hN hq, hq']
      congr 1
      push_cast
      field_simp
    rw [hlog, Zeta23.DigammaSeries.harmonic_cast_eq]
    push_cast
    ring
  simp_rw [hdecomp]
  have h1 : Tendsto (fun N : ℕ => ((((harmonic N : ℚ) : ℝ) - Real.log ((N : ℝ) + 1) : ℝ) : ℂ))
      atTop (𝓝 (Real.eulerMascheroniConstant : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp Real.tendsto_harmonic_sub_log_add_one
  have h2 : Tendsto (fun N : ℕ => Complex.log (1 + w / ((N : ℂ) + 1))) atTop (𝓝 0) := by
    have hq : Tendsto (fun N : ℕ => w / ((N : ℂ) + 1)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have : (fun N : ℕ => ‖w / ((N : ℂ) + 1)‖) = fun N : ℕ => ‖w‖ * (1 / ((N : ℝ) + 1)) := by
        funext N
        rw [norm_div, show ((N : ℂ) + 1) = (((N : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        ring
      rw [this]
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ‖w‖
    have hcont : ContinuousAt Complex.log 1 := continuousAt_clog (by simp)
    have := hcont.tendsto.comp (by simpa using hq.const_add 1)
    simpa [Function.comp_def] using this
  simpa using h1.sub h2

set_option maxHeartbeats 1600000 in
theorem tendsto_inv_natp1 (hw : 0 < w.re) :
    Tendsto (fun N : ℕ => ((N : ℂ) + 1 + w)⁻¹) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun N => norm_nonneg _) (fun N => ?_)
  rw [norm_inv]
  have h := natp1_le_norm hw N
  have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  rw [inv_eq_one_div]
  exact one_div_le_one_div_of_le hpos h

set_option maxHeartbeats 1600000 in
theorem digamma_eq (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) :
    Complex.digamma w = Complex.log (1 + w) - 1 / w - (1 / 2 : ℂ) * (1 + w)⁻¹
      - (1 / 2 : ℂ) * (∑' n, rho w n) + ∑' n : ℕ, eps w ((n : ℝ) + 1) := by
  have hmem : w ∈ Complex.integerComplement := by
    rintro ⟨k, hk⟩
    have := congrArg Complex.im hk
    simp at this
    rw [← this] at ht; simp at ht; linarith
  have hL := (Zeta23.DigammaSeries.hasSum_digamma_series hmem).tendsto_sum_nat

  have hR : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (1 / ((n : ℂ) + 1) - 1 / (w + n + 1)))
      atTop (𝓝 ((Real.eulerMascheroniConstant : ℂ) + Complex.log (1 + w)
        - (1 / 2 : ℂ) * ((1 + w)⁻¹ - 0 + ∑' n, rho w n) + ∑' n : ℕ, eps w ((n : ℝ) + 1))) := by
    have e : ∀ N : ℕ, ∑ n ∈ Finset.range N, (1 / ((n : ℂ) + 1) - 1 / (w + n + 1))
        = ((∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1)) - Complex.log ((N : ℂ) + 1 + w))
          + Complex.log (1 + w)
          - (1 / 2 : ℂ) * ((1 + w)⁻¹ - ((N : ℂ) + 1 + w)⁻¹ + ∑ n ∈ Finset.range N, rho w n)
          + ∑ n ∈ Finset.range N, eps w ((n : ℝ) + 1) := by
      intro N
      rw [partial_sum_eq hw N]
      push_cast
      ring
    simp_rw [e]
    refine (((tendsto_harmonic_sub_clog hw).add tendsto_const_nhds).sub
      (((tendsto_const_nhds.sub (tendsto_inv_natp1 hw)).add
        (summable_rho hw ht).hasSum.tendsto_sum_nat).const_mul _)).add
      (summable_eps hw ht).hasSum.tendsto_sum_nat
  have := tendsto_nhds_unique hL hR
  rw [sub_zero] at this
  linear_combination this

set_option maxHeartbeats 1600000 in
theorem log_one_add_sub_log (hw : 0 < w.re) :
    Complex.log (1 + w) - Complex.log w = w⁻¹ - (1 / 2 : ℂ) / w ^ 2 + eps w 0 := by
  have h1 := integral_inv_add_eq hw (m := 0) le_rfl
  have h2 := integral_inv_add_eq_log_sub hw (m := 0) le_rfl
  rw [h2] at h1
  simpa [add_comm] using h1

set_option maxHeartbeats 1600000 in
theorem norm_eps_zero_le (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) : ‖eps w 0‖ ≤ (1 / 3) / |w.im| ^ 3 := by
  have h := norm_eps_le hw ht (m := 0) le_rfl
  have ht0 : 0 < |w.im| := by linarith
  have hw' : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
  simp only [Complex.ofReal_zero, zero_add] at h
  calc ‖eps w 0‖ ≤ 1 / (3 * ‖w‖ ^ 2 * |w.im|) := h
    _ ≤ 1 / (3 * |w.im| ^ 2 * |w.im|) := by
        apply div_le_div_of_nonneg_left zero_le_one (by positivity)
        gcongr
    _ = (1 / 3) / |w.im| ^ 3 := by field_simp

set_option maxHeartbeats 1600000 in
theorem digamma_stirling (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) :
    ‖Complex.digamma w - Complex.log w + (1 / 2 : ℂ) / w‖ ≤ 3 / w.im ^ 2 := by
  have hw0 : w ≠ 0 := fun h => by rw [h] at hw; simp at hw
  have h1w : 1 + w ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have ht0 : 0 < |w.im| := by linarith
  have hwn : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
  have h1wn : |w.im| ≤ ‖1 + w‖ := by have := Complex.abs_im_le_norm (1 + w); simpa using this
  have hid := digamma_eq hw ht
  have hlog := log_one_add_sub_log hw

  have key : Complex.digamma w - Complex.log w + (1 / 2 : ℂ) / w
      = -(1 / 2 : ℂ) / (w ^ 2 * (1 + w)) + eps w 0
        - (1 / 2 : ℂ) * (∑' n, rho w n) + ∑' n : ℕ, eps w ((n : ℝ) + 1) := by
    rw [hid, show Complex.log (1 + w) = Complex.log w + (w⁻¹ - (1 / 2 : ℂ) / w ^ 2 + eps w 0) by
      rw [← hlog]; ring]
    field_simp
    ring
  rw [key]
  have hsq : |w.im| ^ 2 = w.im ^ 2 := sq_abs _
  have b1 : ‖-(1 / 2 : ℂ) / (w ^ 2 * (1 + w))‖ ≤ (1 / 2) / w.im ^ 2 := by
    rw [norm_div, norm_neg, norm_mul, norm_pow]
    have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [this, ← hsq]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    have h1 : 1 ≤ ‖1 + w‖ := le_trans (by simp; linarith) (Complex.re_le_norm (1 + w))
    calc |w.im| ^ 2 = |w.im| ^ 2 * 1 := (mul_one _).symm
      _ ≤ ‖w‖ ^ 2 * ‖1 + w‖ := by gcongr
  have b2 : ‖eps w 0‖ ≤ (2 / 3) / w.im ^ 2 := by
    refine le_trans (norm_eps_zero_le hw ht) ?_
    rw [← hsq, div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : |w.im| ^ 3 = |w.im| ^ 2 * |w.im| := by ring
    rw [h3]
    have : 0 < |w.im| ^ 2 := by positivity
    nlinarith
  have b3 : ‖(1 / 2 : ℂ) * ∑' n, rho w n‖ ≤ 1 / w.im ^ 2 := by
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    have h := mul_le_mul_of_nonneg_left (norm_tsum_rho_le hw ht) (by norm_num : (0:ℝ) ≤ 1 / 2)
    calc 1 / 2 * ‖∑' n, rho w n‖ ≤ 1 / 2 * (2 / w.im ^ 2) := h
      _ = 1 / w.im ^ 2 := by ring
  have b4 := norm_tsum_eps_le hw ht
  calc ‖-(1 / 2 : ℂ) / (w ^ 2 * (1 + w)) + eps w 0 - (1 / 2 : ℂ) * ∑' n, rho w n
        + ∑' n : ℕ, eps w ((n : ℝ) + 1)‖
      ≤ ‖-(1 / 2 : ℂ) / (w ^ 2 * (1 + w))‖ + ‖eps w 0‖ + ‖(1 / 2 : ℂ) * ∑' n, rho w n‖
        + ‖∑' n : ℕ, eps w ((n : ℝ) + 1)‖ := by
        have s1 := norm_add_le (-(1 / 2 : ℂ) / (w ^ 2 * (1 + w)) + eps w 0 - (1 / 2 : ℂ) * ∑' n, rho w n)
          (∑' n : ℕ, eps w ((n : ℝ) + 1))
        have s2 := norm_sub_le (-(1 / 2 : ℂ) / (w ^ 2 * (1 + w)) + eps w 0) ((1 / 2 : ℂ) * ∑' n, rho w n)
        have s3 := norm_add_le (-(1 / 2 : ℂ) / (w ^ 2 * (1 + w))) (eps w 0)
        linarith
    _ ≤ (1 / 2) / w.im ^ 2 + (2 / 3) / w.im ^ 2 + 1 / w.im ^ 2 + (2 / 3) / w.im ^ 2 := by
        gcongr
    _ ≤ 3 / w.im ^ 2 := by
        have hpos : 0 < w.im ^ 2 := by rw [← hsq]; positivity
        rw [show (1 / 2) / w.im ^ 2 + (2 / 3) / w.im ^ 2 + 1 / w.im ^ 2 + (2 / 3) / w.im ^ 2
          = (17 / 6) / w.im ^ 2 by ring]
        apply div_le_div_of_nonneg_right _ hpos.le
        norm_num

end Seq

end StirlingVert

end Zeta23

end
end

/-! ## The χ-ratio estimate -/

noncomputable def chi (z : ℂ) : ℂ := Complex.Gammaℝ (1 - z) / Complex.Gammaℝ z

namespace B5

open Complex Set

/-- logarithmic derivative of `chi`. -/
noncomputable def Dchi (z : ℂ) : ℂ :=
  Complex.log (Real.pi : ℂ) - digamma ((1 - z) / 2) / 2 - digamma (z / 2) / 2

lemma not_negNat_of_im {p : ℂ} (h : p.im ≠ 0) : ∀ m : ℕ, p ≠ -(m : ℂ) :=
  fun m hm => h (by rw [hm]; simp)

lemma deriv_Gamma_eq {p : ℂ} (hp : ∀ m : ℕ, p ≠ -(m : ℂ)) :
    deriv Gamma p = digamma p * Gamma p := by
  rw [digamma_def, logDeriv_apply, div_mul_cancel₀ _ (Gamma_ne_zero hp)]

lemma Gammaℝ_ne_zero_of_im {z : ℂ} (hz : z.im ≠ 0) : Gammaℝ z ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.mp h
  apply hz
  rw [hn]
  simp

set_option maxHeartbeats 1600000 in
lemma hasDerivAt_Gammaℝ' {z : ℂ} (hz : ∀ m : ℕ, z / 2 ≠ -(m : ℂ)) :
    HasDerivAt Gammaℝ
      (Gammaℝ z * (-(Complex.log (Real.pi : ℂ)) / 2 + digamma (z / 2) / 2)) z := by
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h1 : HasDerivAt (fun s : ℂ => (Real.pi : ℂ) ^ (-s / 2))
      ((Real.pi : ℂ) ^ (-z / 2) * Complex.log (Real.pi : ℂ) * (-1 / 2)) z := by
    have hlin : HasDerivAt (fun s : ℂ => -s / 2) (-1 / 2) z := (hasDerivAt_neg' z).div_const 2
    exact hlin.const_cpow (c := (Real.pi : ℂ)) (Or.inl hπ)
  have h2 : HasDerivAt (fun s : ℂ => Gamma (s / 2)) (deriv Gamma (z / 2) * (1 / 2)) z :=
    (differentiableAt_Gamma _ hz).hasDerivAt.comp z ((hasDerivAt_id' z).div_const (2 : ℂ))
  have h3 : HasDerivAt (fun s : ℂ => (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2))
      (Gammaℝ z * (-(Complex.log (Real.pi : ℂ)) / 2 + digamma (z / 2) / 2)) z := by
    refine (h1.mul h2).congr_deriv ?_
    rw [deriv_Gamma_eq hz, Gammaℝ_def]
    ring
  exact h3

set_option maxHeartbeats 1600000 in
lemma hasDerivAt_chi {z : ℂ} (hz : z.im ≠ 0) : HasDerivAt chi (chi z * Dchi z) z := by
  have hA : ∀ m : ℕ, (1 - z) / 2 ≠ -(m : ℂ) := not_negNat_of_im (by simp [hz])
  have hB : ∀ m : ℕ, z / 2 ≠ -(m : ℂ) := not_negNat_of_im (by simp [hz])
  have hG1 := (hasDerivAt_Gammaℝ' hA).comp z ((hasDerivAt_id' z).const_sub 1)
  have hG2 := hasDerivAt_Gammaℝ' hB
  have hne : Gammaℝ z ≠ 0 := Gammaℝ_ne_zero_of_im hz
  have h := hG1.div hG2 hne
  refine h.congr_deriv ?_
  simp only [Function.comp_apply, chi, Dchi]
  field_simp
  ring

set_option maxHeartbeats 1600000 in
lemma norm_chi_half (t : ℝ) : ‖chi (1 / 2 + I * t)‖ = 1 := by
  have hs : 1 - (1 / 2 + I * (t : ℂ)) = (starRingEnd ℂ) (1 / 2 + I * t) := by
    apply Complex.ext <;> norm_num
  have hpos : 0 < (1 / 2 + I * (t : ℂ)).re := by norm_num
  have hne := Gammaℝ_ne_zero_of_re_pos hpos
  have key : ∀ x : ℂ, ‖Gammaℝ ((starRingEnd ℂ) x)‖ = ‖Gammaℝ x‖ := by
    intro x
    rw [Gammaℝ_def, Gammaℝ_def, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
      norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    have e2 : (starRingEnd ℂ) x / 2 = (starRingEnd ℂ) (x / 2) := by rw [map_div₀, map_ofNat]
    have e3 : (-(starRingEnd ℂ) x / 2).re = (-x / 2).re := by simp
    rw [e3, e2, Gamma_conj, Complex.norm_conj]
  unfold chi
  rw [hs, norm_div, key, div_self (norm_ne_zero_iff.mpr hne)]

set_option maxHeartbeats 1600000 in
lemma norm_log_sub_log_le {a b : ℂ} (him : a.im = b.im) {c : ℝ} (hc : 0 < c)
    (hca : c ≤ |a.im|) : ‖Complex.log a - Complex.log b‖ ≤ |a.re - b.re| / c := by
  have hgim : ∀ r : ℝ, (b + (r : ℂ) * (a - b)).im = a.im := by
    intro r; simp [him]
  have hslit : ∀ r : ℝ, b + (r : ℂ) * (a - b) ∈ slitPlane := by
    intro r
    refine mem_slitPlane_iff.mpr (Or.inr ?_)
    rw [hgim]
    intro h
    rw [h] at hca
    simp at hca
    linarith
  have hd : ∀ r : ℝ, HasDerivAt (fun r : ℝ => Complex.log (b + (r : ℂ) * (a - b)))
      ((b + (r : ℂ) * (a - b))⁻¹ * (a - b)) r := by
    intro r
    have h0 : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 r := by
      simpa using (hasDerivAt_id r).ofReal_comp
    have hg : HasDerivAt (fun r : ℝ => b + (r : ℂ) * (a - b)) (a - b) r := by
      simpa using (h0.mul_const (a - b)).const_add b
    exact (Complex.hasDerivAt_log (hslit r)).comp r hg
  have hab : ‖a - b‖ = |a.re - b.re| := by
    have : a - b = ((a.re - b.re : ℝ) : ℂ) := by apply Complex.ext <;> simp [him]
    rw [this, Complex.norm_real, Real.norm_eq_abs]
  have hbound : ∀ r : ℝ, ‖(b + (r : ℂ) * (a - b))⁻¹ * (a - b)‖ ≤ |a.re - b.re| / c := by
    intro r
    rw [norm_mul, norm_inv, hab, inv_mul_eq_div]
    have h1 : c ≤ ‖b + (r : ℂ) * (a - b)‖ :=
      le_trans hca (by rw [← hgim r]; exact abs_im_le_norm _)
    exact div_le_div_of_nonneg_left (abs_nonneg _) hc h1
  have := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun r : ℝ => Complex.log (b + (r : ℂ) * (a - b))) (a := 0) (b := 1)
    (fun x _ => (hd x).hasDerivWithinAt) (fun x _ => hbound x) 1 (by simp)
  have e1 : b + ((1 : ℝ) : ℂ) * (a - b) = a := by push_cast; ring
  have e0 : b + ((0 : ℝ) : ℂ) * (a - b) = b := by push_cast; ring
  simp only [e1, e0, sub_zero, mul_one] at this
  exact this

set_option maxHeartbeats 1600000 in
lemma psi_est {p : ℂ} (hre : -3 / 4 ≤ p.re) (him : 1 / 2 ≤ |p.im|) :
    ‖digamma p - Complex.log (p + 1)‖ ≤ 8 / |p.im| := by
  have hY : 0 < |p.im| := by linarith
  have hp : ∀ m : ℕ, p ≠ -(m : ℂ) :=
    not_negNat_of_im (by intro h; rw [h] at him; simp at him; linarith)
  have hrec := digamma_apply_add_one p hp
  have hst := Zeta23.StirlingVert.digamma_stirling (w := p + 1) (by simp; linarith)
    (by simpa using him)
  have him1 : (p + 1).im = p.im := by simp
  rw [him1] at hst
  have hpn : |p.im| ≤ ‖p‖ := abs_im_le_norm p
  have hp1n : |p.im| ≤ ‖p + 1‖ := by have := abs_im_le_norm (p + 1); rwa [him1] at this
  have e : digamma p - Complex.log (p + 1)
      = (digamma (p + 1) - Complex.log (p + 1) + (1 / 2 : ℂ) / (p + 1))
        - (1 / 2 : ℂ) / (p + 1) - p⁻¹ := by rw [hrec]; ring
  rw [e]
  have b1 : ‖(1 / 2 : ℂ) / (p + 1)‖ ≤ (1 / 2) / |p.im| := by
    rw [norm_div]
    have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [this]
    exact div_le_div_of_nonneg_left (by norm_num) hY hp1n
  have b2 : ‖p⁻¹‖ ≤ |p.im|⁻¹ := by rw [norm_inv]; exact inv_anti₀ hY hpn
  have hsq : 0 < p.im ^ 2 := by rw [← sq_abs]; exact pow_pos hY 2
  have b3 : 3 / p.im ^ 2 ≤ 6 / |p.im| := by
    rw [div_le_div_iff₀ hsq hY]
    nlinarith [sq_abs p.im]
  calc ‖digamma (p + 1) - Complex.log (p + 1) + (1 / 2 : ℂ) / (p + 1)
        - (1 / 2 : ℂ) / (p + 1) - p⁻¹‖
      ≤ ‖digamma (p + 1) - Complex.log (p + 1) + (1 / 2 : ℂ) / (p + 1)‖
        + ‖(1 / 2 : ℂ) / (p + 1)‖ + ‖p⁻¹‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ 6 / |p.im| + (1 / 2) / |p.im| + |p.im|⁻¹ := add_le_add (add_le_add (hst.trans b3) b1) b2
    _ = (15 / 2) * |p.im|⁻¹ := by ring
    _ ≤ 8 * |p.im|⁻¹ := mul_le_mul_of_nonneg_right (by norm_num) (inv_nonneg.mpr hY.le)
    _ = 8 / |p.im| := by ring

set_option maxHeartbeats 1600000 in
lemma Dchi_est {t : ℝ} (ht : 2 ≤ t) {z : ℂ} (hx1 : -3 / 2 ≤ z.re) (hx2 : z.re ≤ 5 / 2)
    (hy : t / 2 ≤ z.im) :
    ‖Dchi z + (Real.log (t / (2 * Real.pi)) : ℂ) - (Real.log (t / z.im) : ℂ)‖ ≤ 44 / t := by
  have htpos : 0 < t := by linarith
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℝ, Y = z.im / 2 := ⟨_, rfl⟩
  have hY4 : t / 4 ≤ Y := by rw [hYdef]; linarith
  have hYpos : 0 < Y := by linarith
  have hY1 : 1 / 2 ≤ Y := by linarith
  have hpre : -3 / 4 ≤ (z / 2).re := by simp; linarith
  have hpim : (z / 2).im = Y := by simp [hYdef]
  have hqre : -3 / 4 ≤ ((1 - z) / 2).re := by simp; linarith
  have hqim : ((1 - z) / 2).im = -Y := by simp [hYdef]; ring
  have hp := psi_est hpre (by rw [hpim, abs_of_pos hYpos]; exact hY1)
  have hq := psi_est hqre (by rw [hqim, abs_neg, abs_of_pos hYpos]; exact hY1)
  rw [hpim, abs_of_pos hYpos] at hp
  rw [hqim, abs_neg, abs_of_pos hYpos] at hq
  have lp := norm_log_sub_log_le (a := z / 2 + 1) (b := (Y : ℂ) * I) (by simp [hYdef]) hYpos
    (by rw [show (z / 2 + 1).im = Y by simp [hYdef], abs_of_pos hYpos])
  have lp' : ‖Complex.log (z / 2 + 1) - Complex.log ((Y : ℂ) * I)‖ ≤ (9 / 4) / Y :=
    lp.trans (div_le_div_of_nonneg_right (by rw [abs_le]; constructor <;> simp <;> linarith)
      hYpos.le)
  have lq := norm_log_sub_log_le (a := (1 - z) / 2 + 1) (b := (Y : ℂ) * (-I))
    (by simp [hYdef]; ring) hYpos
    (by rw [show ((1 - z) / 2 + 1).im = -Y by simp [hYdef]; ring, abs_neg, abs_of_pos hYpos])
  have lq' : ‖Complex.log ((1 - z) / 2 + 1) - Complex.log ((Y : ℂ) * (-I))‖ ≤ (9 / 4) / Y :=
    lq.trans (div_le_div_of_nonneg_right (by rw [abs_le]; constructor <;> simp <;> linarith)
      hYpos.le)
  have logsum : Complex.log ((Y : ℂ) * I) + Complex.log ((Y : ℂ) * (-I))
      = 2 * ((Real.log Y : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [Complex.log_re, abs_of_pos hYpos, two_mul]
    · rw [Complex.add_im, Complex.log_im, Complex.log_im, Complex.arg_real_mul _ hYpos,
        Complex.arg_real_mul _ hYpos, Complex.arg_I, Complex.arg_neg_I]
      simp
  have hzim : z.im = 2 * Y := by rw [hYdef]; ring
  have hreal : Real.log Real.pi + Real.log (t / (2 * Real.pi)) - Real.log Y
      - Real.log (t / z.im) = 0 := by
    rw [hzim, Real.log_div (x := t) (y := 2 * Real.pi) htpos.ne' (by positivity),
      Real.log_div (x := t) (y := 2 * Y) htpos.ne' (by positivity),
      Real.log_mul (x := 2) (y := Real.pi) (by norm_num) Real.pi_ne_zero,
      Real.log_mul (x := 2) (y := Y) (by norm_num) hYpos.ne']
    ring
  have hlogpi : Complex.log (Real.pi : ℂ) = ((Real.log Real.pi : ℝ) : ℂ) :=
    (Complex.ofReal_log Real.pi_pos.le).symm
  have hr : ((Real.log Real.pi + Real.log (t / (2 * Real.pi)) - Real.log Y
      - Real.log (t / z.im) : ℝ) : ℂ) = 0 := by rw [hreal]; simp
  push_cast at hr
  have key : Dchi z + (Real.log (t / (2 * Real.pi)) : ℂ) - (Real.log (t / z.im) : ℂ)
      = (-(1 / 2 : ℂ)) * (digamma ((1 - z) / 2) - Complex.log ((1 - z) / 2 + 1))
        + (-(1 / 2 : ℂ)) * (Complex.log ((1 - z) / 2 + 1) - Complex.log ((Y : ℂ) * (-I)))
        + (-(1 / 2 : ℂ)) * (digamma (z / 2) - Complex.log (z / 2 + 1))
        + (-(1 / 2 : ℂ)) * (Complex.log (z / 2 + 1) - Complex.log ((Y : ℂ) * I)) := by
    unfold Dchi
    rw [hlogpi]
    linear_combination hr - (1 / 2 : ℂ) * logsum
  rw [key]
  have hh : ‖-(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  calc _ ≤ ‖(-(1 / 2 : ℂ)) * (digamma ((1 - z) / 2) - Complex.log ((1 - z) / 2 + 1))‖
        + ‖(-(1 / 2 : ℂ)) * (Complex.log ((1 - z) / 2 + 1) - Complex.log ((Y : ℂ) * (-I)))‖
        + ‖(-(1 / 2 : ℂ)) * (digamma (z / 2) - Complex.log (z / 2 + 1))‖
        + ‖(-(1 / 2 : ℂ)) * (Complex.log (z / 2 + 1) - Complex.log ((Y : ℂ) * I))‖ :=
        (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    _ = 1 / 2 * ‖digamma ((1 - z) / 2) - Complex.log ((1 - z) / 2 + 1)‖
        + 1 / 2 * ‖Complex.log ((1 - z) / 2 + 1) - Complex.log ((Y : ℂ) * (-I))‖
        + 1 / 2 * ‖digamma (z / 2) - Complex.log (z / 2 + 1)‖
        + 1 / 2 * ‖Complex.log (z / 2 + 1) - Complex.log ((Y : ℂ) * I)‖ := by
        rw [norm_mul, norm_mul, norm_mul, norm_mul, hh]
    _ ≤ 1 / 2 * (8 / Y) + 1 / 2 * ((9 / 4) / Y) + 1 / 2 * (8 / Y) + 1 / 2 * ((9 / 4) / Y) := by
        gcongr
    _ = (41 / 4) / Y := by ring
    _ ≤ 44 / t := by
        rw [div_le_div_iff₀ hYpos htpos]
        nlinarith

set_option maxHeartbeats 1600000 in
lemma abs_log_div_le {t y : ℝ} (ht : 0 < t) (hy : t / 2 ≤ y) :
    |Real.log (t / y)| ≤ 2 * |t - y| / t := by
  have hy0 : 0 < y := by linarith
  rw [abs_le]
  constructor
  · have h1 : Real.log (y / t) ≤ y / t - 1 := Real.log_le_sub_one_of_pos (div_pos hy0 ht)
    have h2 : Real.log (t / y) = -Real.log (y / t) := by rw [← Real.log_inv, inv_div]
    rw [h2]
    have h3 : y / t - 1 ≤ 2 * |t - y| / t := by
      rw [div_sub_one ht.ne', div_le_div_iff_of_pos_right ht]
      linarith [neg_le_abs (t - y), abs_nonneg (t - y)]
    linarith
  · have h1 : Real.log (t / y) ≤ t / y - 1 := Real.log_le_sub_one_of_pos (div_pos ht hy0)
    have h3 : t / y - 1 ≤ 2 * |t - y| / t := by
      rw [div_sub_one hy0.ne', div_le_div_iff₀ hy0 ht]
      nlinarith [mul_nonneg (sub_nonneg.mpr (le_abs_self (t - y))) ht.le,
        mul_nonneg (abs_nonneg (t - y)) (by linarith : (0 : ℝ) ≤ 2 * y - t)]
    linarith

noncomputable def phiF (s w : ℂ) (L : ℝ) (u : ℝ) : ℂ :=
  chi (s - (u : ℂ) * w) * Complex.exp (-((u : ℂ) * w * L))

noncomputable def aF (s w : ℂ) (L : ℝ) (u : ℝ) : ℂ :=
  -w * (Dchi (s - (u : ℂ) * w) + L)

set_option maxHeartbeats 1600000 in
lemma hasDerivAt_phiF (s w : ℂ) (L u : ℝ) (hz : (s - (u : ℂ) * w).im ≠ 0) :
    HasDerivAt (phiF s w L) (phiF s w L u * aF s w L u) u := by
  have h0 : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 u := by
    simpa using (hasDerivAt_id u).ofReal_comp
  have hz' : HasDerivAt (fun u : ℝ => s - (u : ℂ) * w) (-w) u := by
    simpa using (h0.mul_const w).const_sub s
  have hc := (hasDerivAt_chi hz).comp u hz'
  have he : HasDerivAt (fun u : ℝ => Complex.exp (-((u : ℂ) * w * L)))
      (Complex.exp (-((u : ℂ) * w * L)) * (-(w * L))) u := by
    have h1 := (h0.mul_const (-(w * (L : ℂ)))).cexp
    have hf : (fun u : ℝ => Complex.exp (-((u : ℂ) * w * L)))
        = fun y : ℝ => Complex.exp ((y : ℂ) * -(w * (L : ℂ))) := by
      funext y; congr 1; ring
    rw [hf]
    refine h1.congr_deriv ?_
    rw [show (u : ℂ) * -(w * (L : ℂ)) = -((u : ℂ) * w * L) by ring]
    ring
  have h := hc.mul he
  unfold phiF aF
  refine h.congr_deriv ?_
  simp only [Function.comp_apply]
  ring

set_option maxHeartbeats 1600000 in
lemma gronwall_re {f a : ℝ → ℂ} {M : ℝ} (hM0 : 0 ≤ M)
    (hd : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt f (f u * a u) u)
    (hM : ∀ u ∈ Icc (0 : ℝ) 1, (a u).re ≤ M) :
    ∀ u ∈ Icc (0 : ℝ) 1, ‖f u‖ ≤ ‖f 0‖ * Real.exp M := by
  intro u hu
  let G : ℝ → ℝ := fun x => ((f x).re * (f x).re + (f x).im * (f x).im) * Real.exp (-(2 * M * x))
  have hG : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt G ((2 * (a x).re - 2 * M)
      * ((f x).re * (f x).re + (f x).im * (f x).im) * Real.exp (-(2 * M * x))) x := by
    intro x hx
    have hre : HasDerivAt (fun y => (f y).re) ((f x * a x).re) x := by
      have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hd x hx)
      exact this
    have him : HasDerivAt (fun y => (f y).im) ((f x * a x).im) x := by
      have := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hd x hx)
      exact this
    have hexp : HasDerivAt (fun y : ℝ => Real.exp (-(2 * M * y)))
        (Real.exp (-(2 * M * x)) * (-(2 * M * 1))) x :=
      ((hasDerivAt_id' x).const_mul (2 * M)).neg.exp
    have h := ((hre.mul hre).add (him.mul him)).mul hexp
    refine h.congr_deriv ?_
    simp only [Complex.mul_re, Complex.mul_im, Pi.add_apply, Pi.mul_apply]
    ring
  have hanti : AntitoneOn G (Icc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (fun x hx => (hG x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hG x (interior_subset hx)).hasDerivWithinAt) (fun x hx => ?_)
    have h1 := hM x (interior_subset hx)
    have hN : 0 ≤ (f x).re * (f x).re + (f x).im * (f x).im :=
      add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hN)
      (Real.exp_pos _).le
  have hGu := hanti ⟨le_refl (0 : ℝ), zero_le_one⟩ hu hu.1
  have h1 : ‖f u‖ ^ 2 * Real.exp (-(2 * M * u)) ≤ ‖f 0‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simpa [G] using hGu
  have e1 : Real.exp (-(2 * M * u)) * Real.exp (2 * M * u) = 1 := by
    rw [← Real.exp_add]; simp
  have e2 : Real.exp (2 * M * u) ≤ Real.exp M ^ 2 := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith [hu.1, hu.2]
  have h2 : ‖f u‖ ^ 2 ≤ (‖f 0‖ * Real.exp M) ^ 2 := by
    calc ‖f u‖ ^ 2 = ‖f u‖ ^ 2 * Real.exp (-(2 * M * u)) * Real.exp (2 * M * u) := by
          rw [mul_assoc, e1, mul_one]
      _ ≤ ‖f 0‖ ^ 2 * Real.exp M ^ 2 :=
          mul_le_mul h1 e2 (Real.exp_pos _).le (sq_nonneg _)
      _ = (‖f 0‖ * Real.exp M) ^ 2 := by ring
  have hb : 0 ≤ ‖f 0‖ * Real.exp M := by positivity
  nlinarith [norm_nonneg (f u)]

end B5

open B5 Complex Set in
set_option maxHeartbeats 3200000 in
theorem chi_ratio : ∃ C t₀ : ℝ, 0 < C ∧ ∀ t : ℝ, t₀ ≤ t → ∀ w : ℂ, |w.re| ≤ 2 → |w.im| ≤ t / 2 →
    ‖chi (1/2 + Complex.I * t - w) - chi (1/2 + Complex.I * t) * ((t / (2 * Real.pi) : ℝ) : ℂ) ^ w‖
      ≤ C * (1 + ‖w‖) ^ 2 / t * (t / (2 * Real.pi)) ^ w.re := by
  refine ⟨44 * Real.exp 72, 2, by positivity, ?_⟩
  intro t ht w hwre hwim
  have htpos : 0 < t := by linarith
  have hT : 0 < t / (2 * Real.pi) := by positivity
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s = 1 / 2 + I * t := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log (t / (2 * Real.pi)) := ⟨_, rfl⟩
  rw [← hs]
  have hzre : ∀ u : ℝ, (s - (u : ℂ) * w).re = 1 / 2 - u * w.re := by intro u; simp [hs]
  have hzim : ∀ u : ℝ, (s - (u : ℂ) * w).im = t - u * w.im := by intro u; simp [hs]
  have huwim : ∀ u ∈ Icc (0 : ℝ) 1, |u * w.im| ≤ |w.im| := by
    intro u hu
    rw [abs_mul, abs_of_nonneg hu.1]
    nlinarith [abs_nonneg w.im, hu.2]
  have huwre : ∀ u ∈ Icc (0 : ℝ) 1, |u * w.re| ≤ |w.re| := by
    intro u hu
    rw [abs_mul, abs_of_nonneg hu.1]
    nlinarith [abs_nonneg w.re, hu.2]
  have hy1 : ∀ u ∈ Icc (0 : ℝ) 1, t / 2 ≤ (s - (u : ℂ) * w).im := by
    intro u hu
    rw [hzim]
    have := huwim u hu
    have := le_abs_self (u * w.im)
    linarith
  have hx1 : ∀ u ∈ Icc (0 : ℝ) 1, -3 / 2 ≤ (s - (u : ℂ) * w).re := by
    intro u hu
    rw [hzre]
    have := huwre u hu
    have := le_abs_self (u * w.re)
    linarith
  have hx2 : ∀ u ∈ Icc (0 : ℝ) 1, (s - (u : ℂ) * w).re ≤ 5 / 2 := by
    intro u hu
    rw [hzre]
    have := huwre u hu
    have := neg_abs_le (u * w.re)
    linarith
  have hderiv : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt (phiF s w L) (phiF s w L u * aF s w L u) u :=
    fun u hu => hasDerivAt_phiF s w L u (by have := hy1 u hu; intro h; rw [h] at this; linarith)
  have hnw : ‖w‖ ≤ 2 + t / 2 := by
    have := Complex.norm_le_abs_re_add_abs_im w
    linarith
  have ha : ∀ u ∈ Icc (0 : ℝ) 1,
      ‖aF s w L u‖ ≤ 44 * (1 + ‖w‖) ^ 2 / t ∧ (aF s w L u).re ≤ 72 := by
    intro u hu
    have hE := Dchi_est ht (hx1 u hu) (hx2 u hu) (hy1 u hu)
    rw [← hL] at hE
    have hy1' := hy1 u hu
    have hty0 : t - (s - (u : ℂ) * w).im = u * w.im := by rw [hzim]; ring
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (s - (u : ℂ) * w).im := ⟨_, rfl⟩
    rw [← hy] at hE hy1' hty0
    obtain ⟨E, hEdef⟩ : ∃ E : ℂ,
        E = Dchi (s - (u : ℂ) * w) + (L : ℂ) - ((Real.log (t / y) : ℝ) : ℂ) := ⟨_, rfl⟩
    rw [← hEdef] at hE
    have haeq : aF s w L u = -w * (((Real.log (t / y) : ℝ) : ℂ) + E) := by
      rw [hEdef]; unfold aF; ring
    have hty : |t - y| ≤ ‖w‖ := by
      rw [hty0]
      exact (huwim u hu).trans (abs_im_le_norm w)
    have hℓ : |Real.log (t / y)| ≤ 2 * ‖w‖ / t := by
      refine (abs_log_div_le htpos hy1').trans ?_
      gcongr
    constructor
    · have h1 : ‖((Real.log (t / y) : ℝ) : ℂ) + E‖ ≤ 2 * ‖w‖ / t + 44 / t := by
        refine (norm_add_le _ _).trans ?_
        rw [Complex.norm_real, Real.norm_eq_abs]
        linarith
      calc ‖aF s w L u‖ = ‖w‖ * ‖((Real.log (t / y) : ℝ) : ℂ) + E‖ := by
            rw [haeq, norm_mul, norm_neg]
        _ ≤ ‖w‖ * (2 * ‖w‖ / t + 44 / t) := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
        _ = (2 * ‖w‖ ^ 2 + 44 * ‖w‖) * (1 / t) := by ring
        _ ≤ (44 * (1 + ‖w‖) ^ 2) * (1 / t) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            nlinarith [norm_nonneg w]
        _ = 44 * (1 + ‖w‖) ^ 2 / t := by ring
    · have hre : (aF s w L u).re = -(w.re * Real.log (t / y)) - (w * E).re := by
        rw [haeq, show -w * (((Real.log (t / y) : ℝ) : ℂ) + E)
          = -(w * ((Real.log (t / y) : ℝ) : ℂ)) - w * E by ring, Complex.sub_re, Complex.neg_re,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      have b1 : -(w.re * Real.log (t / y)) ≤ 2 * (2 * ‖w‖ / t) := by
        have h := neg_abs_le (w.re * Real.log (t / y))
        rw [abs_mul] at h
        have := mul_le_mul hwre hℓ (abs_nonneg _) (by norm_num)
        linarith
      have b2 : -(w * E).re ≤ ‖w‖ * (44 / t) := by
        have h := neg_abs_le (w * E).re
        have h2 := Complex.abs_re_le_norm (w * E)
        rw [norm_mul] at h2
        have := mul_le_mul_of_nonneg_left hE (norm_nonneg w)
        linarith
      have h3 : 2 * (2 * ‖w‖ / t) + ‖w‖ * (44 / t) = 48 * ‖w‖ / t := by ring
      have h4 : 48 * ‖w‖ / t ≤ 72 := by
        rw [div_le_iff₀ htpos]
        nlinarith
      rw [hre]
      linarith
  have hN0 : ‖phiF s w L 0‖ = 1 := by
    have : phiF s w L 0 = chi s := by simp [phiF]
    rw [this, hs]
    exact norm_chi_half t
  have hφb : ∀ u ∈ Icc (0 : ℝ) 1, ‖phiF s w L u‖ ≤ Real.exp 72 := by
    intro u hu
    have := gronwall_re (by norm_num) hderiv (fun u hu => (ha u hu).2) u hu
    rwa [hN0, one_mul] at this
  have hdiff := norm_image_sub_le_of_norm_deriv_le_segment' (f := phiF s w L) (a := 0) (b := 1)
    (C := Real.exp 72 * (44 * (1 + ‖w‖) ^ 2 / t))
    (fun x hx => (hderiv x hx).hasDerivWithinAt)
    (fun x hx => by
      rw [norm_mul]
      exact mul_le_mul (hφb x (Ico_subset_Icc_self hx)) (ha x (Ico_subset_Icc_self hx)).1
        (norm_nonneg _) (Real.exp_pos _).le) 1 (by simp)
  have hcp : (((t / (2 * Real.pi) : ℝ) : ℂ)) ^ w = Complex.exp (w * L) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hT.ne'),
      ← Complex.ofReal_log hT.le, ← hL, mul_comm]
  have hrel : chi (s - w) - chi s * (((t / (2 * Real.pi) : ℝ) : ℂ)) ^ w
      = (phiF s w L 1 - phiF s w L 0) * Complex.exp (w * L) := by
    have hexp : Complex.exp (-(w * L)) * Complex.exp (w * L) = 1 := by
      rw [← Complex.exp_add]; simp
    rw [hcp]
    unfold phiF
    simp only [Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul, sub_zero, neg_zero,
      Complex.exp_zero, mul_one]
    linear_combination (-(chi (s - w))) * hexp
  have hnorm_e : ‖Complex.exp (w * L)‖ = (t / (2 * Real.pi)) ^ w.re := by
    rw [Complex.norm_exp, Real.rpow_def_of_pos hT, ← hL, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, mul_comm]
  calc ‖chi (s - w) - chi s * (((t / (2 * Real.pi) : ℝ) : ℂ)) ^ w‖
      = ‖phiF s w L 1 - phiF s w L 0‖ * (t / (2 * Real.pi)) ^ w.re := by
        rw [hrel, norm_mul, hnorm_e]
    _ ≤ (Real.exp 72 * (44 * (1 + ‖w‖) ^ 2 / t) * (1 - 0)) * (t / (2 * Real.pi)) ^ w.re :=
        mul_le_mul_of_nonneg_right hdiff (Real.rpow_nonneg hT.le _)
    _ = 44 * Real.exp 72 * (1 + ‖w‖) ^ 2 / t * (t / (2 * Real.pi)) ^ w.re := by ring


-- ===== copied from A.lean =====

open Real MeasureTheory Complex

namespace AFE

/-- The Gaussian line integral: for every real `c` and `L`,
`∫ v, exp((c+iv)²) · exp(-(c+iv) L) dv = √π · exp(-L²/4)`. -/
theorem gauss_line (c L : ℝ) :
    ∫ v : ℝ, Complex.exp (((c : ℂ) + v * I) ^ 2 - ((c : ℂ) + v * I) * L) =
      (Real.sqrt π : ℂ) * Complex.exp (-(L : ℂ) ^ 2 / 4) := by
  have key : ∀ v : ℝ, ((c : ℂ) + v * I) ^ 2 - ((c : ℂ) + v * I) * L =
      (-1 : ℂ) * (v : ℂ) ^ 2 + (I * (2 * c - L)) * v + (c ^ 2 - c * L) := by
    intro v
    ring_nf
    rw [I_sq]
    ring
  simp_rw [key]
  rw [integral_cexp_quadratic (by norm_num : ((-1 : ℂ)).re < 0)]
  have h1 : ((π : ℂ) / -(-1 : ℂ)) ^ (1 / 2 : ℂ) = (Real.sqrt π : ℂ) := by
    rw [neg_neg, div_one, Real.sqrt_eq_rpow, Complex.ofReal_cpow (le_of_lt Real.pi_pos)]
    norm_num
  rw [h1]
  congr 1
  congr 1
  ring_nf
  rw [I_sq]
  ring

/-- `1/w` as a Laplace integral when `Re w > 0`. -/
theorem inv_eq_laplace {w : ℂ} (hw : 0 < w.re) :
    ∫ u : ℝ in Set.Ioi 0, Complex.exp (-w * u) = 1 / w := by
  have h := integral_exp_mul_complex_Ioi (a := -w) (by simp; linarith) 0
  have hw0 : w ≠ 0 := by intro h0; rw [h0] at hw; simp at hw
  rw [h]
  simp

theorem norm_integrand (c v L u : ℝ) :
    ‖Complex.exp (((c : ℂ) + v * I) ^ 2 - ((c : ℂ) + v * I) * ((L + u : ℝ) : ℂ))‖ =
      Real.exp (c ^ 2 - c * L) * Real.exp (-v ^ 2) * Real.exp (-c * u) := by
  rw [Complex.norm_exp, ← Real.exp_add, ← Real.exp_add]
  congr 1
  simp [sq, Complex.mul_re, Complex.add_re, Complex.sub_re]
  ring

theorem integrable_prod_integrand {c : ℝ} (hc : 0 < c) (L : ℝ) :
    Integrable (fun p : ℝ × ℝ => Complex.exp (((c : ℂ) + p.1 * I) ^ 2 -
      ((c : ℂ) + p.1 * I) * ((L + p.2 : ℝ) : ℂ))) (volume.prod (volume.restrict (Set.Ioi 0))) := by
  have hf : Integrable (fun v : ℝ => (Real.exp (c ^ 2 - c * L) * Real.exp (-v ^ 2) : ℝ)) volume := by
    have := (integrable_exp_neg_mul_sq (b := 1) one_pos).const_mul (Real.exp (c ^ 2 - c * L))
    simpa using this
  have hg : Integrable (fun u : ℝ => Real.exp (-c * u)) (volume.restrict (Set.Ioi 0)) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hprod := hf.mul_prod hg
  refine hprod.mono' ?_ ?_
  · refine (Continuous.aestronglyMeasurable ?_)
    fun_prop
  · refine Filter.Eventually.of_forall (fun p => ?_)
    rw [norm_integrand]

/-- Mellin transform of the Gaussian kernel, right of the pole. -/
theorem mellin_pos {c : ℝ} (hc : 0 < c) (L : ℝ) :
    ∫ v : ℝ, Complex.exp (((c : ℂ) + v * I) ^ 2 - ((c : ℂ) + v * I) * L) / ((c : ℂ) + v * I) =
      (Real.sqrt π : ℂ) * ∫ u : ℝ in Set.Ioi 0, Complex.exp (-((L + u : ℝ) : ℂ) ^ 2 / 4) := by
  have step1 : ∀ v : ℝ, Complex.exp (((c : ℂ) + v * I) ^ 2 - ((c : ℂ) + v * I) * L) /
      ((c : ℂ) + v * I) = ∫ u : ℝ in Set.Ioi 0,
        Complex.exp (((c : ℂ) + v * I) ^ 2 - ((c : ℂ) + v * I) * ((L + u : ℝ) : ℂ)) := by
    intro v
    have hre : 0 < ((c : ℂ) + v * I).re := by simp; exact hc
    rw [div_eq_mul_one_div, ← inv_eq_laplace hre, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun u => ?_))
    simp only
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [step1]
  rw [integral_integral_swap (integrable_prod_integrand hc L)]
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun u => ?_))
  simp only
  rw [gauss_line c (L + u)]

/-- `1/w` as a Laplace integral when `Re w < 0`. -/
theorem inv_eq_laplace_neg {w : ℂ} (hw : w.re < 0) :
    ∫ u : ℝ in Set.Ioi 0, Complex.exp (w * u) = -(1 / w) := by
  have h := integral_exp_mul_complex_Ioi (a := w) hw 0
  rw [h]
  simp [neg_div]

theorem norm_integrand_neg (c v L u : ℝ) :
    ‖Complex.exp (((c : ℂ) + v * I) ^ 2 - ((c : ℂ) + v * I) * ((L - u : ℝ) : ℂ))‖ =
      Real.exp (c ^ 2 - c * L) * Real.exp (-v ^ 2) * Real.exp (c * u) := by
  rw [Complex.norm_exp, ← Real.exp_add, ← Real.exp_add]
  congr 1
  simp [sq, Complex.mul_re, Complex.add_re, Complex.sub_re]
  ring

theorem integrable_prod_integrand_neg {c : ℝ} (hc : c < 0) (L : ℝ) :
    Integrable (fun p : ℝ × ℝ => Complex.exp (((c : ℂ) + p.1 * I) ^ 2 -
      ((c : ℂ) + p.1 * I) * ((L - p.2 : ℝ) : ℂ))) (volume.prod (volume.restrict (Set.Ioi 0))) := by
  have hf : Integrable (fun v : ℝ => (Real.exp (c ^ 2 - c * L) * Real.exp (-v ^ 2) : ℝ)) volume := by
    have := (integrable_exp_neg_mul_sq (b := 1) one_pos).const_mul (Real.exp (c ^ 2 - c * L))
    simpa using this
  have hg : Integrable (fun u : ℝ => Real.exp (c * u)) (volume.restrict (Set.Ioi 0)) :=
    integrableOn_exp_mul_Ioi hc 0
  have hprod := hf.mul_prod hg
  refine hprod.mono' ?_ ?_
  · refine (Continuous.aestronglyMeasurable ?_)
    fun_prop
  · refine Filter.Eventually.of_forall (fun p => ?_)
    rw [norm_integrand_neg]

/-- Mellin transform of the Gaussian kernel, left of the pole. -/
theorem mellin_neg {c : ℝ} (hc : c < 0) (L : ℝ) :
    ∫ v : ℝ, Complex.exp (((c : ℂ) + v * I) ^ 2 - ((c : ℂ) + v * I) * L) / ((c : ℂ) + v * I) =
      -((Real.sqrt π : ℂ) * ∫ u : ℝ in Set.Ioi 0, Complex.exp (-((L - u : ℝ) : ℂ) ^ 2 / 4)) := by
  have step1 : ∀ v : ℝ, Complex.exp (((c : ℂ) + v * I) ^ 2 - ((c : ℂ) + v * I) * L) /
      ((c : ℂ) + v * I) = -∫ u : ℝ in Set.Ioi 0,
        Complex.exp (((c : ℂ) + v * I) ^ 2 - ((c : ℂ) + v * I) * ((L - u : ℝ) : ℂ)) := by
    intro v
    have hre : ((c : ℂ) + v * I).re < 0 := by simp; exact hc
    rw [div_eq_mul_one_div, show (1 / ((c : ℂ) + v * I)) =
      -∫ u : ℝ in Set.Ioi 0, Complex.exp (((c : ℂ) + v * I) * u) by
        rw [inv_eq_laplace_neg hre, neg_neg]]
    rw [mul_neg, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall (fun u => ?_))
    simp only
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [step1]
  rw [integral_neg, integral_integral_swap (integrable_prod_integrand_neg hc L)]
  rw [← integral_const_mul]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall (fun u => ?_))
  simp only
  rw [gauss_line c (L - u)]

theorem integrable_shift_gauss (L : ℝ) :
    Integrable (fun x : ℝ => Complex.exp (-((L + x : ℝ) : ℂ) ^ 2 / 4)) := by
  have hf : Integrable (fun x : ℝ => Complex.exp (-(1 / 4 : ℂ) * (x : ℂ) ^ 2)) :=
    integrable_cexp_neg_mul_sq (by norm_num)
  have := hf.comp_add_left L
  refine this.congr (Filter.Eventually.of_forall (fun x => ?_))
  push_cast
  ring_nf

theorem gauss_split (L : ℝ) :
    (∫ u : ℝ in Set.Ioi 0, Complex.exp (-((L + u : ℝ) : ℂ) ^ 2 / 4)) +
      (∫ u : ℝ in Set.Ioi 0, Complex.exp (-((L - u : ℝ) : ℂ) ^ 2 / 4)) =
      2 * (Real.sqrt π : ℂ) := by
  set h : ℝ → ℂ := fun x => Complex.exp (-((L + x : ℝ) : ℂ) ^ 2 / 4) with hh
  have h2 : (∫ u : ℝ in Set.Ioi 0, Complex.exp (-((L - u : ℝ) : ℂ) ^ 2 / 4)) =
      ∫ u : ℝ in Set.Iic 0, h u := by
    have key := integral_comp_neg_Ioi (E := ℂ) 0 h
    rw [neg_zero] at key
    rw [← key]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun u => ?_))
    simp [hh, sub_eq_add_neg]
  have hi := integrable_shift_gauss L
  rw [h2, add_comm, intervalIntegral.integral_Iic_add_Ioi hi.integrableOn hi.integrableOn]
  have htrans : ∫ x : ℝ, h x = ∫ x : ℝ, Complex.exp (-(1 / 4 : ℂ) * (x : ℂ) ^ 2) := by
    rw [show (fun x : ℝ => h x) = fun x : ℝ => (fun y : ℝ => Complex.exp (-(1 / 4 : ℂ) * (y : ℂ) ^ 2)) (L + x) by
      funext x; simp only [hh]; congr 1; push_cast; ring]
    exact integral_add_left_eq_self (fun y : ℝ => Complex.exp (-(1 / 4 : ℂ) * (y : ℂ) ^ 2)) L
  rw [htrans, integral_gaussian_complex (by norm_num)]
  rw [show (π : ℂ) / (1 / 4) = ((4 * π : ℝ) : ℂ) by push_cast; ring]
  rw [show ((1 / 2 : ℂ)) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring]
  rw [← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num),
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)]
  push_cast
  ring

/-- **The jump across the pole.** For `c > 0 > c'`, the two line integrals differ by `2π`. -/
theorem mellin_jump {c c' : ℝ} (hc : 0 < c) (hc' : c' < 0) (L : ℝ) :
    (∫ v : ℝ, Complex.exp (((c : ℂ) + v * I) ^ 2 - ((c : ℂ) + v * I) * L) / ((c : ℂ) + v * I)) -
      (∫ v : ℝ, Complex.exp (((c' : ℂ) + v * I) ^ 2 - ((c' : ℂ) + v * I) * L) /
        ((c' : ℂ) + v * I)) = 2 * π := by
  rw [mellin_pos hc, mellin_neg hc', sub_neg_eq_add, ← mul_add, gauss_split]
  rw [← mul_assoc, mul_comm (Real.sqrt π : ℂ) 2, mul_assoc, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (le_of_lt Real.pi_pos)]

end AFE


-- ===== B4: left line / dual sum =====
open Complex Real MeasureTheory Set Filter Topology

-- ===== B4 =====
namespace B4

lemma one_add_pow_le {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : (1 + x) ^ n ≤ 2 ^ n * (1 + x ^ n) := by
  rcases le_total x 1 with h | h
  · calc (1 + x) ^ n ≤ 2 ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
      _ ≤ 2 ^ n * (1 + x ^ n) := by
        have : 0 ≤ x ^ n := pow_nonneg hx n
        nlinarith [pow_pos (by norm_num : (0:ℝ) < 2) n]
  · calc (1 + x) ^ n ≤ (2 * x) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
      _ = 2 ^ n * x ^ n := mul_pow _ _ _
      _ ≤ 2 ^ n * (1 + x ^ n) := by gcongr; linarith

lemma integrable_poly_gauss (n : ℕ) :
    Integrable (fun v : ℝ => (1 + |v|) ^ n * Real.exp (-v ^ 2)) := by
  have h1 : Integrable (fun v : ℝ => v ^ ((n : ℕ) : ℝ) * Real.exp (-1 * v ^ 2)) :=
    integrable_rpow_mul_exp_neg_mul_sq one_pos (by have := n.cast_nonneg (α := ℝ); linarith)
  simp_rw [Real.rpow_natCast, neg_one_mul] at h1
  have h0 : Integrable (fun v : ℝ => Real.exp (-1 * v ^ 2)) := integrable_exp_neg_mul_sq one_pos
  simp_rw [neg_one_mul] at h0
  have h := (h0.add h1.norm).const_mul (2 ^ n)
  refine h.mono' (by fun_prop) (Eventually.of_forall (fun v => ?_))
  have he : 0 < Real.exp (-v ^ 2) := Real.exp_pos _
  show ‖(1 + |v|) ^ n * Real.exp (-v ^ 2)‖ ≤ 2 ^ n * (Real.exp (-v ^ 2) + ‖v ^ n * Real.exp (-v ^ 2)‖)
  rw [Real.norm_of_nonneg (by positivity), norm_mul, norm_pow, Real.norm_eq_abs,
    Real.norm_of_nonneg he.le]
  have := one_add_pow_le (abs_nonneg v) n
  calc (1 + |v|) ^ n * Real.exp (-v ^ 2) ≤ (2 ^ n * (1 + |v| ^ n)) * Real.exp (-v ^ 2) := by gcongr
    _ = _ := by ring

/-! ### Bounds for ζ -/

lemma zeta_bound_left : ∃ A : ℝ, 0 < A ∧ ∀ z : ℂ, -2 ≤ z.re → z.re ≤ -1/4 →
    ‖riemannZeta z‖ ≤ A * (1 + |z.im|) ^ 4 := by
  obtain ⟨C, hC, hCb⟩ := zeta_strip_bound
  let K : Set ℂ := Set.Icc (-2:ℝ) (-1/4) ×ℂ Set.Icc (-1) 1
  have hK : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hcont : ContinuousOn riemannZeta K := by
    intro z hz
    refine (differentiableAt_riemannZeta ?_).continuousAt.continuousWithinAt
    rintro rfl
    have := (Complex.mem_reProdIm.mp hz).1
    simp only [Complex.one_re, Set.mem_Icc] at this
    linarith [this.2]
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont
  refine ⟨C + |M| + 1, by positivity, fun z h0 h1 => ?_⟩
  have hp : 1 ≤ (1 + |z.im|) ^ 4 := one_le_pow₀ (by linarith [abs_nonneg z.im])
  have hM0 := abs_nonneg M
  rcases le_or_gt 1 |z.im| with h | h
  · have h3 := hCb z (by linarith) (by linarith) h
    have h2 : |z.im| ^ 4 ≤ (1 + |z.im|) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) (by linarith) 4
    have h4 : C * |z.im| ^ 4 ≤ C * (1 + |z.im|) ^ 4 := mul_le_mul_of_nonneg_left h2 hC.le
    have h5 : 0 ≤ (|M| + 1) * (1 + |z.im|) ^ 4 := by positivity
    nlinarith
  · have h3 := hM z (Complex.mem_reProdIm.mpr ⟨⟨h0, h1⟩, abs_le.mp h.le⟩)
    have h4 : 0 ≤ C * (1 + |z.im|) ^ 4 := by positivity
    have h5 : |M| + 1 ≤ (|M| + 1) * (1 + |z.im|) ^ 4 := le_mul_of_one_le_right (by positivity) hp
    nlinarith [le_abs_self M]

/-- `ζ(5/4)`-type constant. -/
noncomputable def Zc : ℝ := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ (5/4 : ℝ)

lemma summable_Zc : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ (5/4 : ℝ)) := by
  have := (Real.summable_one_div_nat_add_rpow 1 (5/4)).mpr (by norm_num)
  refine this.congr (fun n => ?_)
  rw [abs_of_pos (by positivity)]

lemma Zc_nonneg : 0 ≤ Zc := tsum_nonneg (fun n => by positivity)

lemma zeta_bound_right {z : ℂ} (hz : z.re = 5/4) : ‖riemannZeta z‖ ≤ Zc := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by rw [hz]; norm_num)]
  have hn : ∀ n : ℕ, ‖1 / ((n:ℂ) + 1) ^ z‖ = 1 / ((n:ℝ) + 1) ^ (5/4:ℝ) := by
    intro n
    rw [norm_div, norm_one, show ((n:ℂ) + 1) = (((n:ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
      norm_cpow_eq_rpow_re_of_pos (by positivity), hz]
  have hs : Summable (fun n : ℕ => ‖1 / ((n:ℂ) + 1) ^ z‖) := by
    simp_rw [hn]; exact summable_Zc
  calc _ ≤ ∑' n : ℕ, ‖1 / ((n:ℂ) + 1) ^ z‖ := norm_tsum_le_tsum_norm hs
    _ = Zc := by simp_rw [hn]; rfl

/-! ### Functional equation in the `Gammaℝ` form -/

lemma zeta_fe {z : ℂ} (hz0 : z ≠ 0) (hre : z.re < 1) :
    riemannZeta z = chi z * riemannZeta (1 - z) := by
  have h1 : (1 - z) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hG : Gammaℝ (1 - z) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  rw [riemannZeta_def_of_ne_zero hz0, riemannZeta_def_of_ne_zero h1,
    completedRiemannZeta_one_sub, chi, div_mul_div_comm, mul_comm (Gammaℝ (1 - z)),
    mul_div_mul_right _ _ hG]

/-! ### Dirichlet series of `ζ²` -/

lemma zeta_sq_hasSum {z : ℂ} (hz : 1 < z.re) :
    HasSum (fun n : ℕ => LSeries.term (fun n => ((ArithmeticFunction.sigma 0 n : ℕ) : ℂ)) z n)
      (riemannZeta z ^ 2) := by
  have hζ : LSeriesHasSum (fun n => ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) :
      ArithmeticFunction ℂ) n) z (riemannZeta z) := by
    have := ArithmeticFunction.LSeriesHasSum_zeta hz
    convert this using 2 with n
    simp [ArithmeticFunction.natCoe_apply]
  have h := ArithmeticFunction.LSeriesHasSum_mul hζ hζ
  have hs : (ArithmeticFunction.zeta * ArithmeticFunction.zeta : ArithmeticFunction ℕ) =
      ArithmeticFunction.sigma 0 := by
    rw [← ArithmeticFunction.zeta_mul_pow_eq_sigma, ArithmeticFunction.pow_zero_eq_zeta]
  rw [← ArithmeticFunction.natCoe_mul, hs] at h
  simp only [ArithmeticFunction.natCoe_apply] at h
  rw [sq]
  exact h

/-! ### Shifting a vertical line integral -/

lemma shift_line {f : ℂ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → DifferentiableAt ℂ f z)
    (ha : Integrable (fun y : ℝ => f (a + y * I))) (hb : Integrable (fun y : ℝ => f (b + y * I)))
    (g : ℝ → ℝ) (hg : Tendsto g atTop (𝓝 0))
    (hbd : ∀ x y : ℝ, a ≤ x → x ≤ b → ‖f (x + y * I)‖ ≤ g |y|) :
    ∫ y : ℝ, f (a + y * I) = ∫ y : ℝ, f (b + y * I) := by
  have key : ∀ T : ℝ, (∫ x : ℝ in a..b, f (x + ((-T : ℝ) : ℂ) * I)) -
      (∫ x : ℝ in a..b, f (x + (T : ℂ) * I)) +
      I • (∫ y : ℝ in (-T)..T, f (b + y * I)) - I • (∫ y : ℝ in (-T)..T, f (a + y * I)) = 0 := by
    intro T
    have := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f ⟨a, -T⟩ ⟨b, T⟩ ?_
    · simpa using this
    · intro z hz
      rw [Complex.mem_reProdIm] at hz
      have h1 := hz.1
      rw [Set.uIcc_of_le hab] at h1
      exact (hd z h1.1 h1.2).differentiableWithinAt
  have hH : ∀ y : ℝ → ℝ, (∀ T, |y T| = |T|) →
      Tendsto (fun T => ∫ x : ℝ in a..b, f (x + (y T : ℂ) * I)) atTop (𝓝 0) := by
    intro y hy
    have hlim : Tendsto (fun T : ℝ => g |T| * |b - a|) atTop (𝓝 0) := by
      have := (hg.comp (tendsto_abs_atTop_atTop)).mul_const |b - a|
      simpa using this
    refine squeeze_zero_norm (fun T => ?_) hlim
    refine intervalIntegral.norm_integral_le_of_norm_le_const (fun x hx => ?_)
    rw [Set.uIoc_of_le hab] at hx
    rw [← hy T]
    exact hbd x (y T) hx.1.le hx.2
  have hA := intervalIntegral_tendsto_integral ha tendsto_neg_atTop_atBot tendsto_id
  have hB := intervalIntegral_tendsto_integral hb tendsto_neg_atTop_atBot tendsto_id
  have hlim := (((hH (fun T => -T) (fun T => abs_neg T)).sub (hH id (fun T => rfl))).add
    (hB.const_smul I)).sub (hA.const_smul I)
  have h0 : Tendsto (fun _ : ℝ => (0:ℂ)) atTop
      (𝓝 ((0:ℂ) - 0 + I • (∫ y : ℝ, f (b + y * I)) - I • (∫ y : ℝ, f (a + y * I)))) := by
    refine hlim.congr (fun T => ?_)
    exact key T
  have := tendsto_nhds_unique h0 tendsto_const_nhds
  simp only [sub_self, zero_add, smul_eq_mul] at this
  have h2 : I * ((∫ y : ℝ, f (b + y * I)) - ∫ y : ℝ, f (a + y * I)) = 0 := by
    rw [mul_sub]; exact this
  rcases mul_eq_zero.mp h2 with h | h
  · exact absurd h I_ne_zero
  · exact (sub_eq_zero.mp h).symm

/-! ### Set-up -/

noncomputable def sP (t : ℝ) : ℂ := 1 / 2 + I * t
noncomputable def XP (t : ℝ) : ℝ := t / (2 * π)
noncomputable def wl (v : ℝ) : ℂ := ((-3/4 : ℝ) : ℂ) + v * I

/-- `F(w) = ζ(s+w)² X^w e^{w²} / w`, `s = 1/2 + it`, `X = t/2π`. -/
noncomputable def Fz (t : ℝ) (w : ℂ) : ℂ :=
  riemannZeta ((1 / 2 + I * t) + w) ^ 2 * (((t / (2 * π) : ℝ)) : ℂ) ^ w * Complex.exp (w ^ 2) / w

/-- `V(y) = (1/(2√π)) ∫_0^∞ exp(-(log y + u)²/4) du`. -/
noncomputable def Vf (y : ℝ) : ℝ :=
  (1 / (2 * Real.sqrt π)) * ∫ u in Set.Ioi (0:ℝ), Real.exp (-(Real.log y + u) ^ 2 / 4)

lemma Fz_eq (t : ℝ) (w : ℂ) :
    Fz t w = riemannZeta (sP t + w) ^ 2 * ((XP t : ℝ) : ℂ) ^ w * Complex.exp (w ^ 2) / w := rfl

@[simp] lemma sP_re (t : ℝ) : (sP t).re = 1/2 := by simp [sP]
@[simp] lemma sP_im (t : ℝ) : (sP t).im = t := by simp [sP]
@[simp] lemma wl_re (v : ℝ) : (wl v).re = -3/4 := by simp [wl]
@[simp] lemma wl_im (v : ℝ) : (wl v).im = v := by simp [wl]

lemma XP_pos {t : ℝ} (ht : 0 < t) : 0 < XP t := by unfold XP; positivity
lemma XP_one_le {t : ℝ} (ht : 2 * π ≤ t) : 1 ≤ XP t := by
  unfold XP; rw [le_div_iff₀ (by positivity)]; linarith
lemma XP_le {t : ℝ} (ht : 0 ≤ t) : XP t ≤ t := by
  unfold XP; rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_gt_three]

lemma wl_ne (v : ℝ) : wl v ≠ 0 := by
  intro h; have := congrArg Complex.re h; norm_num [wl] at this

lemma norm_wl_ge (v : ℝ) : 3/4 ≤ ‖wl v‖ := by
  have := Complex.abs_re_le_norm (wl v)
  rw [wl_re] at this; norm_num at this; linarith

lemma norm_wl_le (v : ℝ) : ‖wl v‖ ≤ 3/4 + |v| := by
  have := Complex.norm_le_abs_re_add_abs_im (wl v)
  rw [wl_re, wl_im] at this; norm_num at this; linarith

lemma norm_exp_sq (w : ℂ) : ‖Complex.exp (w ^ 2)‖ = Real.exp (w.re ^ 2 - w.im ^ 2) := by
  rw [Complex.norm_exp]; congr 1; simp [sq]

lemma norm_exp_wl_sq (v : ℝ) :
    ‖Complex.exp (wl v ^ 2)‖ = Real.exp (9/16) * Real.exp (-v ^ 2) := by
  rw [norm_exp_sq, ← Real.exp_add, wl_re, wl_im]; congr 1; ring

lemma norm_X_cpow {t : ℝ} (ht : 0 < t) (w : ℂ) :
    ‖((XP t : ℝ) : ℂ) ^ w‖ = (XP t) ^ w.re :=
  norm_cpow_eq_rpow_re_of_pos (XP_pos ht) w

lemma cont_line {f : ℂ → ℂ} {c : ℝ} (h : ∀ v : ℝ, DifferentiableAt ℂ f (c + v * I)) :
    Continuous (fun v : ℝ => f (c + v * I)) :=
  continuous_iff_continuousAt.2 fun v =>
    ContinuousAt.comp (g := f) (h v).continuousAt (by fun_prop)


lemma integrable_gauss : Integrable (fun v : ℝ => Real.exp (-v ^ 2)) := by
  have h0 : Integrable (fun v : ℝ => Real.exp (-1 * v ^ 2)) := integrable_exp_neg_mul_sq one_pos
  simpa only [neg_one_mul] using h0

lemma tendsto_poly_gauss (n : ℕ) :
    Tendsto (fun y : ℝ => (1 + y) ^ n * Real.exp (-y ^ 2)) atTop (𝓝 0) := by
  have h := (tendsto_pow_mul_exp_neg_atTop_nhds_zero n).const_mul (2 ^ n)
  rw [mul_zero] at h
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with y hy
    positivity
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with y hy
    calc (1 + y) ^ n * Real.exp (-y ^ 2) ≤ (2 * y) ^ n * Real.exp (-y) := by
          gcongr
          · linarith
          · nlinarith
      _ = 2 ^ n * (y ^ n * Real.exp (-y)) := by ring

/-! ### `F` on the strip `-2 ≤ Re w ≤ -3/4` -/

lemma Fz_diff {t : ℝ} (ht : 0 < t) {w : ℂ} (hw : w.re ≤ -3/4) : DifferentiableAt ℂ (Fz t) w := by
  have hX : (((t / (2 * π) : ℝ)) : ℂ) ≠ 0 := by
    have : t / (2 * π) ≠ 0 := by positivity
    exact_mod_cast this
  have hw0 : w ≠ 0 := by rintro rfl; norm_num at hw
  have h1 : (1 / 2 + I * t) + w ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hz : DifferentiableAt ℂ (fun w => riemannZeta ((1 / 2 + I * t) + w)) w :=
    (differentiableAt_riemannZeta h1).comp w ((differentiableAt_const _).add differentiableAt_id)
  exact (((hz.pow 2).mul (differentiableAt_id.const_cpow (Or.inl hX))).mul
    ((differentiableAt_id.pow 2).cexp)).div differentiableAt_id hw0

lemma Fz_bound {A : ℝ} (hAb : ∀ z : ℂ, -2 ≤ z.re → z.re ≤ -1/4 →
      ‖riemannZeta z‖ ≤ A * (1 + |z.im|) ^ 4)
    {t : ℝ} (ht : 2 * π ≤ t) {w : ℂ} (h0 : -2 ≤ w.re) (h1 : w.re ≤ -3/4) :
    ‖Fz t w‖ ≤ A ^ 2 * Real.exp 4 * (4/3) * (1 + t) ^ 8 *
      ((1 + |w.im|) ^ 8 * Real.exp (-w.im ^ 2)) := by
  have htp : 0 < t := by linarith [Real.pi_pos]
  have hX1 := XP_one_le ht
  rw [Fz_eq]
  have hz := hAb (sP t + w) (by simp; linarith) (by simp; linarith)
  have him : (sP t + w).im = t + w.im := by simp
  rw [him] at hz
  rw [norm_div, norm_mul, norm_mul, norm_pow, norm_exp_sq, norm_X_cpow htp]
  have hXp : (XP t) ^ w.re ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1 (by linarith)
  have hexp : Real.exp (w.re ^ 2 - w.im ^ 2) ≤ Real.exp 4 * Real.exp (-w.im ^ 2) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith
  have hw : 3/4 ≤ ‖w‖ := by
    have := Complex.abs_re_le_norm w; rw [abs_of_neg (by linarith)] at this; linarith
  have hpoly : (1 + |t + w.im|) ^ 4 ≤ (1 + t) ^ 4 * (1 + |w.im|) ^ 4 := by
    rw [← mul_pow]; apply pow_le_pow_left₀ (by positivity)
    have := abs_add_le t w.im; rw [abs_of_pos htp] at this; nlinarith [abs_nonneg w.im]
  have hzz : ‖riemannZeta (sP t + w)‖ ^ 2 ≤ A ^ 2 * ((1 + t) ^ 8 * (1 + |w.im|) ^ 8) := by
    have hA0 : 0 ≤ A * (1 + |t + w.im|) ^ 4 := (norm_nonneg _).trans hz
    have hA : 0 ≤ A := by
      by_contra hneg; push_neg at hneg
      have : 0 < (1 + |t + w.im|) ^ 4 := by positivity
      nlinarith
    calc ‖riemannZeta (sP t + w)‖ ^ 2 ≤ (A * (1 + |t + w.im|) ^ 4) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hz 2
      _ ≤ (A * ((1 + t) ^ 4 * (1 + |w.im|) ^ 4)) ^ 2 := by gcongr
      _ = A ^ 2 * ((1 + t) ^ 8 * (1 + |w.im|) ^ 8) := by ring
  rw [div_le_iff₀ (by linarith)]
  calc ‖riemannZeta (sP t + w)‖ ^ 2 * XP t ^ w.re * Real.exp (w.re ^ 2 - w.im ^ 2)
      ≤ (A ^ 2 * ((1 + t) ^ 8 * (1 + |w.im|) ^ 8)) * 1 *
          (Real.exp 4 * Real.exp (-w.im ^ 2)) := by gcongr
    _ = (A ^ 2 * Real.exp 4 * (4/3) * (1 + t) ^ 8 *
          ((1 + |w.im|) ^ 8 * Real.exp (-w.im ^ 2))) * (3/4) := by ring
    _ ≤ _ := by gcongr

lemma Fz_integrable {A : ℝ} (hAb : ∀ z : ℂ, -2 ≤ z.re → z.re ≤ -1/4 →
      ‖riemannZeta z‖ ≤ A * (1 + |z.im|) ^ 4)
    {t : ℝ} (ht : 2 * π ≤ t) {c : ℝ} (h0 : -2 ≤ c) (h1 : c ≤ -3/4) :
    Integrable (fun v : ℝ => Fz t (c + v * I)) := by
  have htp : 0 < t := by linarith [Real.pi_pos]
  refine ((integrable_poly_gauss 8).const_mul (A ^ 2 * Real.exp 4 * (4/3) * (1 + t) ^ 8)).mono'
    (cont_line (fun v => Fz_diff htp (by simp; linarith))).aestronglyMeasurable
    (Eventually.of_forall (fun v => ?_))
  have := Fz_bound hAb ht (w := c + v * I) (by simp; linarith) (by simp; linarith)
  have e1 : ((c : ℂ) + v * I).im = v := by simp
  rw [e1] at this
  exact this.trans (le_of_eq (by ring))

lemma shift_Fz {A : ℝ} (hAb : ∀ z : ℂ, -2 ≤ z.re → z.re ≤ -1/4 →
      ‖riemannZeta z‖ ≤ A * (1 + |z.im|) ^ 4)
    {t : ℝ} (ht : 2 * π ≤ t) :
    ∫ v : ℝ, Fz t (((-2 : ℝ) : ℂ) + v * I) = ∫ v : ℝ, Fz t (wl v) := by
  have htp : 0 < t := by linarith [Real.pi_pos]
  refine shift_line (by norm_num) (fun z _ h1 => Fz_diff htp h1)
    (Fz_integrable hAb ht le_rfl (by norm_num)) (Fz_integrable hAb ht (by norm_num) le_rfl)
    (fun y => A ^ 2 * Real.exp 4 * (4/3) * (1 + t) ^ 8 * ((1 + y) ^ 8 * Real.exp (-y ^ 2)))
    ?_ ?_
  · have := (tendsto_poly_gauss 8).const_mul (A ^ 2 * Real.exp 4 * (4/3) * (1 + t) ^ 8)
    rw [mul_zero] at this
    exact this
  · intro x y h0 h1
    have := Fz_bound hAb ht (w := x + y * I) (by simpa using h0) (by simpa using h1)
    have e1 : ((x : ℂ) + y * I).im = y := by simp
    rw [e1] at this
    simpa only [sq_abs] using this

/-! ### The main term and its Dirichlet series expansion on `Re w = -3/4` -/

/-- main term: `χ(s)² ζ(1-s-w)² X^{-w} e^{w²}/w`. -/
noncomputable def Mw (t : ℝ) (w : ℂ) : ℂ :=
  chi (sP t) ^ 2 * riemannZeta (1 - (sP t + w)) ^ 2 * ((XP t : ℝ) : ℂ) ^ (-w) *
    Complex.exp (w ^ 2) / w

/-- the `n`-th term of the expansion. -/
noncomputable def Tw (t : ℝ) (n : ℕ) (w : ℂ) : ℂ :=
  ((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) * (n : ℂ) ^ (sP t - 1) *
    ((n : ℂ) ^ w * ((XP t : ℝ) : ℂ) ^ (-w) * Complex.exp (w ^ 2) / w)

lemma Mw_eq_tsum (t : ℝ) (v : ℝ) :
    Mw t (wl v) = chi (sP t) ^ 2 * ∑' n : ℕ, Tw t n (wl v) := by
  have hre : 1 < (1 - (sP t + wl v)).re := by simp; norm_num
  have hS := (zeta_sq_hasSum hre).tsum_eq
  have e : Mw t (wl v) = chi (sP t) ^ 2 * (riemannZeta (1 - (sP t + wl v)) ^ 2 *
      (((XP t : ℝ) : ℂ) ^ (-wl v) * Complex.exp (wl v ^ 2) / wl v)) := by
    unfold Mw; ring
  rw [e, ← hS, ← tsum_mul_right]
  congr 1
  refine tsum_congr (fun n => ?_)
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Tw, LSeries.term_zero]
  · have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [LSeries.term_of_ne_zero hn, show 1 - (sP t + wl v) = -((sP t - 1) + wl v) by ring,
      cpow_neg, cpow_add _ _ hn', div_inv_eq_mul]
    unfold Tw
    ring

lemma Tw_diff (t : ℝ) (ht : 0 < t) (n : ℕ) {w : ℂ} (hw0 : w ≠ 0) :
    DifferentiableAt ℂ (Tw t n) w := by
  have hX : ((XP t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (XP_pos ht).ne'
  exact (differentiableAt_const _).mul
    ((((differentiableAt_id.const_cpow (Or.inr hw0)).mul
      ((differentiableAt_id.neg).const_cpow (Or.inl hX))).mul
      ((differentiableAt_id.pow 2).cexp)).div differentiableAt_id hw0)

lemma Mw_diff (t : ℝ) (ht : 0 < t) {w : ℂ} (hw : w.re = -3/4) :
    DifferentiableAt ℂ (Mw t) w := by
  have hX : ((XP t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (XP_pos ht).ne'
  have hw0 : w ≠ 0 := by rintro rfl; norm_num at hw
  have h1 : 1 - (sP t + w) ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp [hw] at this; norm_num at this
  have hz : DifferentiableAt ℂ (fun w => riemannZeta (1 - (sP t + w))) w :=
    (differentiableAt_riemannZeta h1).comp w
      ((differentiableAt_const _).sub ((differentiableAt_const _).add differentiableAt_id))
  exact ((((differentiableAt_const _).mul (hz.pow 2)).mul
    ((differentiableAt_id.neg).const_cpow (Or.inl hX))).mul
    ((differentiableAt_id.pow 2).cexp)).div differentiableAt_id hw0

lemma norm_negwl_re (v : ℝ) : (-wl v).re = 3/4 := by simp; norm_num

lemma norm_Tw_le {t : ℝ} (ht : 0 < t) (n : ℕ) (v : ℝ) :
    ‖Tw t n (wl v)‖ ≤ ‖LSeries.term (fun n => ((ArithmeticFunction.sigma 0 n : ℕ) : ℂ)) (5/4) n‖ *
      (XP t ^ (3/4 : ℝ) * Real.exp (9/16) * (4/3)) * Real.exp (-v ^ 2) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Tw]
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn
  have hnr : (0:ℝ) < n := Nat.cast_pos.mpr hnpos
  rw [LSeries.norm_term_eq, if_neg hn]
  unfold Tw
  rw [norm_mul, norm_mul, norm_div, norm_mul, norm_mul, norm_natCast_cpow_of_pos hnpos,
    norm_natCast_cpow_of_pos hnpos, norm_X_cpow ht, norm_exp_wl_sq, norm_negwl_re, wl_re,
    Complex.norm_natCast]
  have hXp := XP_pos ht
  have hre1 : (sP t - 1).re = -1/2 := by simp; norm_num
  have hre2 : ((5/4 : ℂ)).re = 5/4 := by norm_num
  rw [hre1, hre2]
  have hnn : (n : ℝ) ^ (-1/2 : ℝ) * (n : ℝ) ^ (-3/4 : ℝ) = 1 / (n : ℝ) ^ (5/4 : ℝ) := by
    rw [← Real.rpow_add hnr, show (-1/2 : ℝ) + -3/4 = -(5/4) by norm_num, Real.rpow_neg hnr.le,
      one_div]
  have hw := norm_wl_ge v
  set σn : ℝ := ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ)
  calc σn * (n : ℝ) ^ (-1/2 : ℝ) * ((n : ℝ) ^ (-3/4 : ℝ) * XP t ^ (3/4 : ℝ) *
        (Real.exp (9/16) * Real.exp (-v ^ 2)) / ‖wl v‖)
      = σn * ((n : ℝ) ^ (-1/2 : ℝ) * (n : ℝ) ^ (-3/4 : ℝ)) * XP t ^ (3/4 : ℝ) *
        Real.exp (9/16) * Real.exp (-v ^ 2) / ‖wl v‖ := by ring
    _ = σn * (1 / (n : ℝ) ^ (5/4 : ℝ)) * XP t ^ (3/4 : ℝ) *
        Real.exp (9/16) * Real.exp (-v ^ 2) / ‖wl v‖ := by rw [hnn]
    _ ≤ σn * (1 / (n : ℝ) ^ (5/4 : ℝ)) * XP t ^ (3/4 : ℝ) *
        Real.exp (9/16) * Real.exp (-v ^ 2) / (3/4) := by gcongr
    _ = _ := by ring

lemma Tw_integrable {t : ℝ} (ht : 0 < t) (n : ℕ) : Integrable (fun v : ℝ => Tw t n (wl v)) := by
  refine (integrable_gauss.const_mul
    (‖LSeries.term (fun n => ((ArithmeticFunction.sigma 0 n : ℕ) : ℂ)) (5/4) n‖ *
      (XP t ^ (3/4 : ℝ) * Real.exp (9/16) * (4/3)))).mono'
    (cont_line (c := -3/4) (fun v => Tw_diff t ht n (wl_ne v))).aestronglyMeasurable
    (Eventually.of_forall (fun v => ?_))
  exact norm_Tw_le ht n v

lemma summable_term_sigma :
    Summable (fun n : ℕ =>
      ‖LSeries.term (fun n => ((ArithmeticFunction.sigma 0 n : ℕ) : ℂ)) (5/4) n‖) :=
  summable_norm_iff.mpr (zeta_sq_hasSum (by norm_num)).summable

lemma integral_Mw {t : ℝ} (ht : 0 < t) :
    ∫ v : ℝ, Mw t (wl v) = chi (sP t) ^ 2 * ∑' n : ℕ, ∫ v : ℝ, Tw t n (wl v) := by
  have hsum : Summable (fun n : ℕ => ∫ v : ℝ, ‖Tw t n (wl v)‖) := by
    set K : ℝ := XP t ^ (3/4 : ℝ) * Real.exp (9/16) * (4/3)
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg (fun v => norm_nonneg _))
      (fun n => ?_) ((summable_term_sigma.mul_right K).mul_right (∫ v : ℝ, Real.exp (-v ^ 2)))
    calc ∫ v : ℝ, ‖Tw t n (wl v)‖ ≤ ∫ v : ℝ,
          (‖LSeries.term (fun n => ((ArithmeticFunction.sigma 0 n : ℕ) : ℂ)) (5/4) n‖ * K) *
            Real.exp (-v ^ 2) :=
          integral_mono (Tw_integrable ht n).norm (integrable_gauss.const_mul _)
            (fun v => norm_Tw_le ht n v)
      _ = _ := integral_const_mul _ _
  simp_rw [Mw_eq_tsum]
  rw [integral_const_mul,
    ← integral_tsum_of_summable_integral_norm (fun n => Tw_integrable ht n) hsum]

lemma integral_Tw {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : n ≠ 0) :
    ∫ v : ℝ, Tw t n (wl v) = ((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) * (n : ℂ) ^ (sP t - 1) *
      (-((Real.sqrt π : ℂ) * ∫ u : ℝ in Set.Ioi 0,
        Complex.exp (-((Real.log (XP t) - Real.log n - u : ℝ) : ℂ) ^ 2 / 4))) := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hX : ((XP t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (XP_pos ht).ne'
  unfold Tw
  rw [integral_const_mul, ← AFE.mellin_neg (c := -3/4) (by norm_num)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall (fun v => ?_))
  simp only [wl]
  congr 1
  rw [cpow_def_of_ne_zero hn', cpow_def_of_ne_zero hX, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  rw [← Complex.ofReal_natCast n, ← Complex.ofReal_log (Nat.cast_nonneg n),
    ← Complex.ofReal_log (XP_pos ht).le]
  push_cast
  ring

lemma Tw_value {t : ℝ} (ht : 0 < t) (n : ℕ) :
    -(1 / (2 * (π : ℂ))) * ∫ v : ℝ, Tw t n (wl v) =
      ((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) * (n : ℂ) ^ (sP t - 1) *
        (Vf (n / XP t) : ℂ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Tw]
  rw [integral_Tw ht hn]
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hJ : (∫ u : ℝ in Set.Ioi 0,
        Complex.exp (-((Real.log (XP t) - Real.log n - u : ℝ) : ℂ) ^ 2 / 4)) =
      ((∫ u : ℝ in Set.Ioi 0, Real.exp (-(Real.log (n / XP t) + u) ^ 2 / 4) : ℝ) : ℂ) := by
    refine Eq.trans ?_ integral_ofReal
    refine integral_congr_ae (Eventually.of_forall (fun u => ?_))
    rw [Real.log_div hnr (XP_pos ht).ne']
    show _ = ((Real.exp _ : ℝ) : ℂ)
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [hJ, Vf]
  have hpi : (π : ℂ) = (Real.sqrt π : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  have hs0 : (Real.sqrt π : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [hpi]
  push_cast
  field_simp

/-! ### The pointwise error bound -/

lemma norm_Mw_le {t : ℝ} (ht : 0 < t) (v : ℝ) :
    ‖Mw t (wl v)‖ ≤ Zc ^ 2 * XP t ^ (3/4 : ℝ) * Real.exp (9/16) * (4/3) * Real.exp (-v ^ 2) := by
  have hchis : ‖chi (sP t)‖ = 1 := B5.norm_chi_half t
  have hζ : ‖riemannZeta (1 - (sP t + wl v))‖ ≤ Zc := zeta_bound_right (by simp; norm_num)
  unfold Mw
  rw [norm_div, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, hchis, norm_X_cpow ht,
    norm_exp_wl_sq, norm_negwl_re]
  have hw := norm_wl_ge v
  have hXp := XP_pos ht
  calc 1 ^ 2 * ‖riemannZeta (1 - (sP t + wl v))‖ ^ 2 * XP t ^ (3/4 : ℝ) *
        (Real.exp (9/16) * Real.exp (-v ^ 2)) / ‖wl v‖
      ≤ 1 ^ 2 * Zc ^ 2 * XP t ^ (3/4 : ℝ) * (Real.exp (9/16) * Real.exp (-v ^ 2)) / (3/4) := by
        gcongr
    _ = _ := by ring

lemma Mw_integrable {t : ℝ} (ht : 0 < t) : Integrable (fun v : ℝ => Mw t (wl v)) := by
  refine (integrable_gauss.const_mul _).mono'
    (cont_line (c := -3/4) (fun v => Mw_diff t ht (wl_re v))).aestronglyMeasurable
    (Eventually.of_forall (fun v => norm_Mw_le ht v))


lemma err_bound : ∃ K t₁ : ℝ, 0 ≤ K ∧ 2 * π ≤ t₁ ∧ ∀ t : ℝ, t₁ ≤ t → ∀ v : ℝ,
    ‖Fz t (wl v) - Mw t (wl v)‖ ≤ K * ((1 + |v|) ^ 16 * Real.exp (-v ^ 2)) := by
  obtain ⟨A, hA, hAb⟩ := zeta_bound_left
  obtain ⟨Cχ, tχ, hCχ, hχ⟩ := chi_ratio
  have hZ := Zc_nonneg
  set E9 := Real.exp (9/16) with hE9
  have hE9p : 0 < E9 := Real.exp_pos _
  set K1 := 4 * Cχ * (4 * Cχ + 2) * Zc ^ 2 * E9 * (4/3) with hK1
  set K2 := A ^ 2 * Real.exp 4 * (4/3) * 2 ^ 8 + 2 * Zc ^ 2 * E9 * (4/3) with hK2
  have hK1p : 0 ≤ K1 := by positivity
  have hK2p : 0 ≤ K2 := by positivity
  refine ⟨K1 + K2, max tχ (2 * π), by positivity, le_max_right _ _, fun t ht v => ?_⟩
  have ht2 : 2 * π ≤ t := le_trans (le_max_right _ _) ht
  have htχ : tχ ≤ t := le_trans (le_max_left _ _) ht
  have htp : 0 < t := by linarith [Real.pi_pos]
  have ht1 : 1 ≤ t := by linarith [Real.pi_gt_three]
  have hX1 := XP_one_le ht2
  have hXp := XP_pos htp
  have hXt := XP_le htp.le
  set P := 1 + |v| with hPdef
  have hP : 1 ≤ P := by simp [hPdef]
  set ev := Real.exp (-v ^ 2) with hev
  have hevp : 0 < ev := Real.exp_pos _
  have hP16 : 0 ≤ P ^ 16 * ev := by positivity
  have hY : XP t ^ (3/4 : ℝ) ≤ XP t := by
    calc XP t ^ (3/4 : ℝ) ≤ XP t ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
      _ = XP t := Real.rpow_one _
  have hYp : 0 < XP t ^ (3/4 : ℝ) := Real.rpow_pos_of_pos hXp _
  have hW1 := norm_wl_ge v
  have hW2 := norm_wl_le v
  have hE := norm_exp_wl_sq v
  rcases le_or_gt |v| (t / 2) with hv | hv
  · -- near range: use the χ-ratio estimate
    have hz0 : sP t + wl v ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; norm_num at this
    have hzre : (sP t + wl v).re < 1 := by simp; norm_num
    have hFE := zeta_fe hz0 hzre
    have hζ : ‖riemannZeta (1 - (sP t + wl v))‖ ≤ Zc := zeta_bound_right (by simp; norm_num)
    have hXc : ((XP t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hXp.ne'
    have hXX : ((XP t : ℝ) : ℂ) ^ (-wl v) * ((XP t : ℝ) : ℂ) ^ (wl v) = 1 := by
      rw [← cpow_add _ _ hXc]; simp
    have hchis : ‖chi (sP t)‖ = 1 := B5.norm_chi_half t
    have hcr0 := hχ t htχ (-wl v) (by rw [norm_negwl_re]; norm_num)
      (by rw [neg_im, wl_im, abs_neg]; exact hv)
    rw [sub_neg_eq_add, norm_neg, norm_negwl_re] at hcr0
    have hcr : ‖chi (sP t + wl v) - chi (sP t) * ((XP t : ℝ) : ℂ) ^ (-wl v)‖ ≤
        Cχ * (1 + ‖wl v‖) ^ 2 / t * XP t ^ (3/4 : ℝ) := hcr0
    set a := chi (sP t + wl v) with ha
    set b := chi (sP t) * ((XP t : ℝ) : ℂ) ^ (-wl v) with hb
    set ζ1 := riemannZeta (1 - (sP t + wl v)) with hζ1
    have hbn : ‖b‖ = XP t ^ (3/4 : ℝ) := by
      rw [hb, norm_mul, hchis, norm_X_cpow htp, norm_negwl_re, one_mul]
    have hdiff : Fz t (wl v) - Mw t (wl v) =
        (a - b) * (a + b) * ((XP t : ℝ) : ℂ) ^ (wl v) * ζ1 ^ 2 * Complex.exp (wl v ^ 2) / wl v := by
      rw [Fz_eq, hFE]
      unfold Mw
      rw [← hζ1, hb]
      linear_combination (chi (sP t) ^ 2 * ((XP t : ℝ) : ℂ) ^ (-wl v) * ζ1 ^ 2 *
        Complex.exp (wl v ^ 2) / wl v) * hXX
    have hapb : ‖a + b‖ ≤ ‖a - b‖ + 2 * ‖b‖ := by
      have : a + b = (a - b) + 2 * b := by ring
      rw [this]
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_mul, Complex.norm_ofNat]
    set D := Cχ * (1 + ‖wl v‖) ^ 2 / t with hD
    have hDp : 0 ≤ D := by positivity
    have hw2 : (1 + ‖wl v‖) ^ 2 ≤ 4 * P ^ 2 := by
      have h0 : 0 ≤ 1 + ‖wl v‖ := by positivity
      have h1 : 1 + ‖wl v‖ ≤ 2 * P := by rw [hPdef]; linarith [abs_nonneg v]
      calc (1 + ‖wl v‖) ^ 2 ≤ (2 * P) ^ 2 := pow_le_pow_left₀ h0 h1 2
        _ = 4 * P ^ 2 := by ring
    have hDle : D ≤ 4 * Cχ * P ^ 2 := by
      rw [hD, div_le_iff₀ htp]
      calc Cχ * (1 + ‖wl v‖) ^ 2 ≤ Cχ * (4 * P ^ 2) := by gcongr
        _ = 4 * Cχ * P ^ 2 * 1 := by ring
        _ ≤ 4 * Cχ * P ^ 2 * t := by gcongr
    have hDY : D * XP t ^ (3/4 : ℝ) ≤ 4 * Cχ * P ^ 2 := by
      have : D * XP t ^ (3/4 : ℝ) = Cχ * (1 + ‖wl v‖) ^ 2 * (XP t ^ (3/4 : ℝ) / t) := by
        rw [hD]; ring
      rw [this]
      have h3 : XP t ^ (3/4 : ℝ) / t ≤ 1 := by
        rw [div_le_one htp]; linarith
      calc Cχ * (1 + ‖wl v‖) ^ 2 * (XP t ^ (3/4 : ℝ) / t) ≤ Cχ * (4 * P ^ 2) * 1 := by
            gcongr
        _ = 4 * Cχ * P ^ 2 := by ring
    have hYY : XP t ^ (3/4 : ℝ) * XP t ^ (wl v).re = 1 := by
      rw [wl_re, ← Real.rpow_add hXp]; norm_num
    have hpoly : (4 * Cχ * P ^ 2) * (4 * Cχ * P ^ 2 + 2) ≤ 4 * Cχ * (4 * Cχ + 2) * P ^ 16 := by
      have h1 : P ^ 2 ≤ P ^ 4 := pow_le_pow_right₀ hP (by norm_num)
      have h2 : P ^ 4 ≤ P ^ 16 := pow_le_pow_right₀ hP (by norm_num)
      have h3 : 1 ≤ P ^ 2 := one_le_pow₀ hP
      have e : (4 * Cχ * P ^ 2) * (4 * Cχ * P ^ 2 + 2) = 4 * Cχ * (4 * Cχ * P ^ 4 + 2 * P ^ 2) := by
        ring
      rw [e]
      have h4 : 4 * Cχ * P ^ 4 ≤ 4 * Cχ * P ^ 16 := mul_le_mul_of_nonneg_left h2 (by positivity)
      have h5 : 2 * P ^ 2 ≤ 2 * P ^ 16 := by linarith
      have : 4 * Cχ * P ^ 4 + 2 * P ^ 2 ≤ (4 * Cχ + 2) * P ^ 16 := by
        rw [add_mul]; linarith
      calc 4 * Cχ * (4 * Cχ * P ^ 4 + 2 * P ^ 2) ≤ 4 * Cχ * ((4 * Cχ + 2) * P ^ 16) := by gcongr
        _ = _ := by ring
    rw [hdiff, norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_X_cpow htp, hE]
    have habD : ‖a - b‖ ≤ D * XP t ^ (3/4 : ℝ) := hcr
    have hapb' : ‖a + b‖ ≤ D * XP t ^ (3/4 : ℝ) + 2 * XP t ^ (3/4 : ℝ) := by
      linarith [hapb, habD, hbn]
    calc ‖a - b‖ * ‖a + b‖ * XP t ^ (wl v).re * ‖ζ1‖ ^ 2 * (E9 * ev) / ‖wl v‖
        ≤ (D * XP t ^ (3/4 : ℝ)) * (D * XP t ^ (3/4 : ℝ) + 2 * XP t ^ (3/4 : ℝ)) *
            XP t ^ (wl v).re * Zc ^ 2 * (E9 * ev) / (3/4) := by
          gcongr
      _ = (D * XP t ^ (3/4 : ℝ)) * (D + 2) * (XP t ^ (3/4 : ℝ) * XP t ^ (wl v).re) * Zc ^ 2 *
            E9 * ev * (4/3) := by ring
      _ ≤ (4 * Cχ * P ^ 2) * (4 * Cχ * P ^ 2 + 2) * 1 * Zc ^ 2 * E9 * ev * (4/3) := by
          rw [hYY]; gcongr
      _ ≤ (4 * Cχ * (4 * Cχ + 2) * P ^ 16) * 1 * Zc ^ 2 * E9 * ev * (4/3) := by gcongr
      _ = K1 * (P ^ 16 * ev) := by rw [hK1]; ring
      _ ≤ (K1 + K2) * (P ^ 16 * ev) := by linarith [mul_nonneg hK2p hP16, add_mul K1 K2 (P ^ 16 * ev)]
  · -- far range: crude bounds
    have hF := Fz_bound hAb ht2 (w := wl v) (by simp; norm_num) (by simp)
    rw [wl_im] at hF
    have hM := norm_Mw_le htp v
    have h1t : (1 + t) ^ 8 ≤ 2 ^ 8 * P ^ 8 := by
      have h0 : 0 ≤ 1 + t := by linarith
      have h1 : 1 + t ≤ 2 * P := by rw [hPdef]; linarith
      calc (1 + t) ^ 8 ≤ (2 * P) ^ 8 := pow_le_pow_left₀ h0 h1 8
        _ = 2 ^ 8 * P ^ 8 := by ring
    have hF' : ‖Fz t (wl v)‖ ≤ A ^ 2 * Real.exp 4 * (4/3) * 2 ^ 8 * (P ^ 16 * ev) := by
      calc ‖Fz t (wl v)‖ ≤ A ^ 2 * Real.exp 4 * (4/3) * (1 + t) ^ 8 * (P ^ 8 * ev) := hF
        _ ≤ A ^ 2 * Real.exp 4 * (4/3) * (2 ^ 8 * P ^ 8) * (P ^ 8 * ev) := by gcongr
        _ = _ := by ring
    have hYv : XP t ^ (3/4 : ℝ) ≤ 2 * P ^ 16 := by
      have h1 : P ≤ P ^ 16 := by
        calc P = P ^ 1 := (pow_one P).symm
          _ ≤ P ^ 16 := pow_le_pow_right₀ hP (by norm_num)
      rw [hPdef] at h1 ⊢
      linarith [abs_nonneg v]
    have hM' : ‖Mw t (wl v)‖ ≤ 2 * Zc ^ 2 * E9 * (4/3) * (P ^ 16 * ev) := by
      calc ‖Mw t (wl v)‖ ≤ Zc ^ 2 * XP t ^ (3/4 : ℝ) * E9 * (4/3) * ev := hM
        _ ≤ Zc ^ 2 * (2 * P ^ 16) * E9 * (4/3) * ev := by gcongr
        _ = _ := by ring
    calc ‖Fz t (wl v) - Mw t (wl v)‖ ≤ ‖Fz t (wl v)‖ + ‖Mw t (wl v)‖ := norm_sub_le _ _
      _ ≤ K2 * (P ^ 16 * ev) := by rw [hK2, add_mul]; linarith
      _ ≤ (K1 + K2) * (P ^ 16 * ev) := by linarith [mul_nonneg hK1p hP16, add_mul K1 K2 (P ^ 16 * ev)]

/-! ### The theorem -/

theorem dual_line_Fz : ∃ C t₀ : ℝ, ∀ t : ℝ, t₀ ≤ t →
    Integrable (fun v : ℝ => Fz t (-2 + v * I)) ∧
    ‖-(1 / (2 * (π : ℂ))) * (∫ v : ℝ, Fz t (-2 + v * I)) -
      chi (1 / 2 + I * t) ^ 2 * ∑' n : ℕ, ((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) *
        (n : ℂ) ^ ((1 / 2 + I * t) - 1) * (Vf (n / (t / (2 * π))) : ℂ)‖ ≤ C := by
  obtain ⟨K, t₁, hK, ht₁, hErr⟩ := err_bound
  obtain ⟨A, hA, hAb⟩ := zeta_bound_left
  set G := ∫ v : ℝ, (1 + |v|) ^ 16 * Real.exp (-v ^ 2) with hG
  refine ⟨1 / (2 * π) * (K * G), t₁, fun t ht => ?_⟩
  have ht2 : 2 * π ≤ t := le_trans ht₁ ht
  have htp : 0 < t := by linarith [Real.pi_pos]
  have e2 : ((-2 : ℝ) : ℂ) = -2 := by push_cast; ring
  rw [← e2]
  refine ⟨Fz_integrable hAb ht2 le_rfl (by norm_num), ?_⟩
  rw [shift_Fz hAb ht2]
  have hFi : Integrable (fun v : ℝ => Fz t (wl v)) :=
    Fz_integrable hAb ht2 (c := -3/4) (by norm_num) le_rfl
  have hMi := Mw_integrable htp
  have hsplit : ∫ v : ℝ, Fz t (wl v) =
      (∫ v : ℝ, (Fz t (wl v) - Mw t (wl v))) + ∫ v : ℝ, Mw t (wl v) := by
    rw [integral_sub hFi hMi]; ring
  have hMval : -(1 / (2 * (π : ℂ))) * ∫ v : ℝ, Mw t (wl v) =
      chi (1 / 2 + I * t) ^ 2 * ∑' n : ℕ, ((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) *
        (n : ℂ) ^ ((1 / 2 + I * t) - 1) * (Vf (n / (t / (2 * π))) : ℂ) := by
    rw [integral_Mw htp, mul_left_comm, ← tsum_mul_left]
    congr 1
    refine tsum_congr (fun n => ?_)
    exact Tw_value htp n
  rw [hsplit, mul_add, hMval, add_sub_cancel_right, norm_mul]
  have hc : ‖-(1 / (2 * (π : ℂ)))‖ = 1 / (2 * π) := by
    rw [norm_neg, norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [hc]
  have hgi : Integrable (fun v : ℝ => K * ((1 + |v|) ^ 16 * Real.exp (-v ^ 2))) :=
    (integrable_poly_gauss 16).const_mul K
  have hbd : ‖∫ v : ℝ, (Fz t (wl v) - Mw t (wl v))‖ ≤ K * G := by
    rw [hG, ← integral_const_mul]
    exact norm_integral_le_of_norm_le hgi (Eventually.of_forall (fun v => hErr t ht v))
  gcongr

end B4

open B4 in
/-- **B4 (left line / dual sum).** With `s = 1/2 + it`, `X = t/2π`,
`F(w) = ζ(s+w)² X^w e^{w²}/w` and `V(y) = (1/(2√π)) ∫_0^∞ e^{-(log y + u)²/4} du`:
for `t ≥ t₀` the line integral of `F` over `Re w = -2` is integrable and
`‖-(1/2π) ∫ F(-2+iv) dv - χ(s)² Σ d(n) n^{s-1} V(n/X)‖ ≤ C` (a uniform constant). -/
theorem dual_line : ∃ C t₀ : ℝ, ∀ t : ℝ, t₀ ≤ t →
    Integrable (fun v : ℝ => riemannZeta ((1 / 2 + I * t) + (-2 + v * I)) ^ 2 *
      (((t / (2 * π) : ℝ)) : ℂ) ^ (-2 + v * I) * Complex.exp ((-2 + v * I) ^ 2) / (-2 + v * I)) ∧
    ‖-(1 / (2 * (π : ℂ))) * (∫ v : ℝ, riemannZeta ((1 / 2 + I * t) + (-2 + v * I)) ^ 2 *
      (((t / (2 * π) : ℝ)) : ℂ) ^ (-2 + v * I) * Complex.exp ((-2 + v * I) ^ 2) / (-2 + v * I)) -
      chi (1 / 2 + I * t) ^ 2 * ∑' n : ℕ, ((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) *
        (n : ℂ) ^ ((1 / 2 + I * t) - 1) *
        (((1 / (2 * Real.sqrt π)) * ∫ u in Set.Ioi (0:ℝ),
          Real.exp (-(Real.log (n / (t / (2 * π))) + u) ^ 2 / 4) : ℝ) : ℂ)‖ ≤ C :=
  dual_line_Fz



/- ===== B1.lean (lines after its verbatim copy of A.lean) ===== -/

/-! # B1 (contour shift) and B3 (right line) -/

namespace AFE

open Filter Topology Set

/-! ## Elementary inequalities -/

lemma pow6_le_exp {x : ℝ} (hx : 0 ≤ x) : x ^ 6 ≤ 720 * Real.exp x := by
  have h := Real.pow_div_factorial_le_exp _ hx 6
  rw [show Nat.factorial 6 = 720 from rfl] at h
  have h720 : ((720 : ℕ) : ℝ) = 720 := by norm_num
  rw [h720, div_le_iff₀ (by norm_num)] at h
  linarith

lemma t12_bound {t : ℝ} (ht : 10 ≤ t) :
    t ^ 12 * Real.exp (-(t - 1) ^ 2) ≤ 2949120 * Real.exp (-t ^ 2 / 4) := by
  have h := pow6_le_exp (x := t ^ 2 / 4) (by positivity)
  have h' : (t ^ 2 / 4) ^ 6 = t ^ 12 / 4096 := by ring
  rw [h'] at h
  have h1 : t ^ 12 ≤ 2949120 * Real.exp (t ^ 2 / 4) := by linarith
  have h2 : Real.exp (t ^ 2 / 4) * Real.exp (-(t - 1) ^ 2) ≤ Real.exp (-t ^ 2 / 4) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ t - 4) (by linarith : (0:ℝ) ≤ t)]
  calc t ^ 12 * Real.exp (-(t - 1) ^ 2)
      ≤ 2949120 * Real.exp (t ^ 2 / 4) * Real.exp (-(t - 1) ^ 2) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = 2949120 * (Real.exp (t ^ 2 / 4) * Real.exp (-(t - 1) ^ 2)) := by ring
    _ ≤ 2949120 * Real.exp (-t ^ 2 / 4) := mul_le_mul_of_nonneg_left h2 (by norm_num)

lemma rpow_le_sum {X u : ℝ} (hX : 0 < X) (hu1 : -2 ≤ u) (hu2 : u ≤ 2) :
    X ^ u ≤ X ^ (-2:ℝ) + X ^ (2:ℝ) := by
  rcases le_total 1 X with h | h
  · have := Real.rpow_le_rpow_of_exponent_le h hu2
    linarith [Real.rpow_pos_of_pos hX (-2:ℝ)]
  · have := Real.rpow_le_rpow_of_exponent_ge hX h hu1
    linarith [Real.rpow_pos_of_pos hX (2:ℝ)]

lemma norm_cexp_sq (w : ℂ) : ‖Complex.exp (w ^ 2)‖ = Real.exp (w.re ^ 2 - w.im ^ 2) := by
  rw [Complex.norm_exp]
  congr 1
  simp [sq]

lemma poly_bound (M C t v : ℝ) (hM : 0 ≤ M) (hC : 0 ≤ C) :
    (M + C * |t + v| ^ 6) ^ 2 * Real.exp (-v ^ 2) ≤
      (M + 720 * C * Real.exp |t|) ^ 2 * Real.exp 2 * Real.exp (-(1/2) * v ^ 2) := by
  have h1 : |t + v| ^ 6 ≤ 720 * Real.exp |t| * Real.exp |v| := by
    have := pow6_le_exp (add_nonneg (abs_nonneg t) (abs_nonneg v))
    rw [Real.exp_add] at this
    calc |t + v| ^ 6 ≤ (|t| + |v|) ^ 6 := pow_le_pow_left₀ (abs_nonneg _) (abs_add_le t v) 6
      _ ≤ _ := by linarith
  have hev : 1 ≤ Real.exp |v| := Real.one_le_exp (abs_nonneg v)
  have h2 : M + C * |t + v| ^ 6 ≤ (M + 720 * C * Real.exp |t|) * Real.exp |v| := by
    have : C * |t + v| ^ 6 ≤ C * (720 * Real.exp |t| * Real.exp |v|) :=
      mul_le_mul_of_nonneg_left h1 hC
    nlinarith [mul_le_mul_of_nonneg_left hev hM]
  have h3 : (M + C * |t + v| ^ 6) ^ 2 ≤
      (M + 720 * C * Real.exp |t|) ^ 2 * Real.exp (2 * |v|) := by
    have h0 : 0 ≤ M + C * |t + v| ^ 6 := by positivity
    have he : Real.exp (2 * |v|) = Real.exp |v| ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
    calc _ ≤ ((M + 720 * C * Real.exp |t|) * Real.exp |v|) ^ 2 := pow_le_pow_left₀ h0 h2 2
      _ = _ := by rw [he]; ring
  have h4 : Real.exp (2 * |v|) * Real.exp (-v ^ 2) ≤ Real.exp 2 * Real.exp (-(1/2) * v ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [sq_abs v, sq_nonneg (|v| - 2)]
  calc _ ≤ (M + 720 * C * Real.exp |t|) ^ 2 * Real.exp (2 * |v|) * Real.exp (-v ^ 2) :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = (M + 720 * C * Real.exp |t|) ^ 2 * (Real.exp (2 * |v|) * Real.exp (-v ^ 2)) := by ring
    _ ≤ (M + 720 * C * Real.exp |t|) ^ 2 * (Real.exp 2 * Real.exp (-(1/2) * v ^ 2)) :=
        mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
    _ = _ := by ring

/-! ## The functions -/

/-- `g(w) = ζ(s+w)² X^w`. -/
noncomputable def gfun (s : ℂ) (X : ℝ) (w : ℂ) : ℂ := riemannZeta (s + w) ^ 2 * (X : ℂ) ^ w

/-- `F(w) = ζ(s+w)² X^w exp(w²) / w`. -/
noncomputable def Ffun (s : ℂ) (X : ℝ) (w : ℂ) : ℂ :=
  riemannZeta (s + w) ^ 2 * (X : ℂ) ^ w * Complex.exp (w ^ 2) / w

/-- `H(w) = (g(w) - g(0))/w · exp(w²)`, the part of `F` without the pole at `0`. -/
noncomputable def Hfun (s : ℂ) (X : ℝ) (w : ℂ) : ℂ := dslope (gfun s X) 0 w * Complex.exp (w ^ 2)

lemma F_eq (s : ℂ) (X : ℝ) {w : ℂ} (hw : w ≠ 0) :
    Ffun s X w = Hfun s X w + riemannZeta s ^ 2 * (Complex.exp (w ^ 2) / w) := by
  unfold Ffun Hfun
  rw [dslope_of_ne _ hw, slope_def_field]
  simp only [gfun, add_zero, Complex.cpow_zero, mul_one, sub_zero]
  ring

lemma g_diffAt (s : ℂ) {X : ℝ} (hX : 0 < X) {w : ℂ} (hw : s + w ≠ 1) :
    DifferentiableAt ℂ (gfun s X) w := by
  have hX' : (X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
  have h1 : DifferentiableAt ℂ (fun w => riemannZeta (s + w)) w :=
    (differentiableAt_riemannZeta hw).comp w ((differentiableAt_const s).add differentiableAt_id)
  show DifferentiableAt ℂ (fun w => riemannZeta (s + w) ^ 2 * (X : ℂ) ^ w) w
  exact (h1.pow 2).mul (differentiableAt_id.const_cpow (Or.inl hX'))

lemma H_diffAt (s : ℂ) {X : ℝ} (hX : 0 < X) (hs : s ≠ 1) {w : ℂ} (hw : s + w ≠ 1) :
    DifferentiableAt ℂ (Hfun s X) w := by
  have hU : IsOpen {w : ℂ | s + w ≠ 1} := isOpen_ne_fun (by fun_prop) (by fun_prop)
  have h0 : (0 : ℂ) ∈ {w : ℂ | s + w ≠ 1} := by simpa using hs
  have hg : DifferentiableOn ℂ (gfun s X) {w : ℂ | s + w ≠ 1} :=
    fun w hw => (g_diffAt s hX hw).differentiableWithinAt
  have hd := (differentiableOn_dslope (hU.mem_nhds h0)).2 hg
  have h1 := (hd w hw).differentiableAt (hU.mem_nhds hw)
  have h2 : DifferentiableAt ℂ (fun w : ℂ => Complex.exp (w ^ 2)) w := by fun_prop
  exact h1.mul h2

lemma H_bound (s : ℂ) {X : ℝ} (hX : 0 < X) {w : ℂ} (hw : 1 ≤ |w.im|) :
    ‖Hfun s X w‖ ≤ (‖riemannZeta (s + w)‖ ^ 2 * X ^ w.re + ‖riemannZeta s‖ ^ 2) *
      Real.exp (w.re ^ 2 - w.im ^ 2) := by
  have hw0 : w ≠ 0 := by
    intro h; rw [h, Complex.zero_im, abs_zero] at hw; linarith
  have hnw : 1 ≤ ‖w‖ := hw.trans (Complex.abs_im_le_norm w)
  unfold Hfun
  rw [dslope_of_ne _ hw0, slope_def_field, sub_zero, norm_mul, norm_div, norm_cexp_sq]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  have hnum : ‖gfun s X w - gfun s X 0‖ ≤
      ‖riemannZeta (s + w)‖ ^ 2 * X ^ w.re + ‖riemannZeta s‖ ^ 2 := by
    refine (norm_sub_le _ _).trans (le_of_eq ?_)
    simp [gfun, Complex.norm_cpow_eq_rpow_re_of_pos hX]
  calc ‖gfun s X w - gfun s X 0‖ / ‖w‖ ≤ ‖gfun s X w - gfun s X 0‖ / 1 :=
        div_le_div_of_nonneg_left (norm_nonneg _) one_pos hnw
    _ ≤ _ := by rw [div_one]; exact hnum

lemma seg_bound {s : ℂ} {t X Mb C : ℝ} (ht : 2 ≤ t) (hX : 0 < X) {w : ℂ}
    (hre1 : -2 ≤ w.re) (hre2 : w.re ≤ 2) (him : t - 1 ≤ |w.im|)
    (hz : ‖riemannZeta (s + w)‖ ≤ Mb) (hzs : ‖riemannZeta s‖ ≤ C * t ^ 6) :
    ‖Hfun s X w‖ ≤ (Mb ^ 2 * (X ^ (-2:ℝ) + X ^ (2:ℝ)) + C ^ 2 * t ^ 12) *
      (Real.exp 4 * Real.exp (-(t - 1) ^ 2)) := by
  have him1 : 1 ≤ |w.im| := by linarith
  have h := H_bound s hX him1
  have h1 : ‖riemannZeta (s + w)‖ ^ 2 * X ^ w.re ≤ Mb ^ 2 * (X ^ (-2:ℝ) + X ^ (2:ℝ)) :=
    mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz 2) (rpow_le_sum hX hre1 hre2)
      (Real.rpow_nonneg hX.le _) (sq_nonneg _)
  have h2 : ‖riemannZeta s‖ ^ 2 ≤ C ^ 2 * t ^ 12 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hzs 2
    calc _ ≤ (C * t ^ 6) ^ 2 := this
      _ = _ := by ring
  have h3 : Real.exp (w.re ^ 2 - w.im ^ 2) ≤ Real.exp 4 * Real.exp (-(t - 1) ^ 2) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have : (t - 1) ^ 2 ≤ w.im ^ 2 := by
      have := pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ t - 1) him 2
      rwa [sq_abs] at this
    nlinarith
  calc ‖Hfun s X w‖ ≤ _ := h
    _ ≤ (Mb ^ 2 * (X ^ (-2:ℝ) + X ^ (2:ℝ)) + C ^ 2 * t ^ 12) *
        (Real.exp 4 * Real.exp (-(t - 1) ^ 2)) :=
      mul_le_mul (by linarith) h3 (Real.exp_pos _).le (by positivity)

/-! ## Bounds for ζ on vertical segments / lines -/

lemma zeta_bdd_segment (sig : ℝ) (hsig : sig ≠ 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, |y| ≤ 1 → ‖riemannZeta (sig + y * I)‖ ≤ M := by
  have hc : ContinuousOn (fun y : ℝ => riemannZeta (sig + y * I)) (Set.Icc (-1) 1) := by
    intro y _
    apply ContinuousAt.continuousWithinAt
    have hne : (sig : ℂ) + y * I ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this; exact hsig this
    exact (differentiableAt_riemannZeta hne).continuousAt.comp
      (f := fun y : ℝ => (sig : ℂ) + y * I) (by fun_prop)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨max M 0, le_max_right _ _, fun y hy => (hM y ?_).trans (le_max_left _ _)⟩
  exact ⟨by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩

lemma zeta_line_bound {C : ℝ} (hC : 0 < C)
    (hg : ∀ z : ℂ, -3 ≤ z.re → z.re ≤ 4 → 1 ≤ |z.im| → ‖riemannZeta z‖ ≤ C * |z.im| ^ 6)
    (sig : ℝ) (hsig : sig ≠ 1) (h1 : -3 ≤ sig) (h2 : sig ≤ 4) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, ‖riemannZeta (sig + y * I)‖ ≤ M + C * |y| ^ 6 := by
  obtain ⟨M, hM0, hM⟩ := zeta_bdd_segment sig hsig
  refine ⟨M, hM0, fun y => ?_⟩
  have hCy : 0 ≤ C * |y| ^ 6 := by positivity
  rcases le_or_gt |y| 1 with hy | hy
  · linarith [hM y hy]
  · have hre : ((sig : ℂ) + y * I).re = sig := by simp
    have him : ((sig : ℂ) + y * I).im = y := by simp
    have := hg (sig + y * I) (by rw [hre]; exact h1) (by rw [hre]; exact h2)
      (by rw [him]; exact hy.le)
    rw [him] at this
    linarith

/-! ## Integrability on the vertical lines -/

lemma norm_F (s : ℂ) {X : ℝ} (hX : 0 < X) (w : ℂ) :
    ‖Ffun s X w‖ = ‖riemannZeta (s + w)‖ ^ 2 * X ^ w.re * Real.exp (w.re ^ 2 - w.im ^ 2) / ‖w‖ := by
  unfold Ffun
  rw [norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos hX, norm_cexp_sq]

lemma F_line_continuous {t X c : ℝ} (hX : 0 < X) (hc0 : c ≠ 0) (hc1 : c ≠ 1/2) :
    Continuous (fun v : ℝ => Ffun ((1/2 : ℂ) + t * I) X (c + v * I)) := by
  have hX' : (X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
  rw [continuous_iff_continuousAt]
  intro v
  have hw : ((c : ℂ) + v * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; exact hc0 this
  have hs1 : (1/2 : ℂ) + t * I + (c + v * I) ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; apply hc1; linarith
  unfold Ffun
  have hl : Continuous (fun v : ℝ => (c : ℂ) + v * I) := by fun_prop
  apply ContinuousAt.div _ hl.continuousAt hw
  apply ContinuousAt.mul
  apply ContinuousAt.mul
  · apply ContinuousAt.pow
    exact (differentiableAt_riemannZeta hs1).continuousAt.comp
      (f := fun v : ℝ => (1/2 : ℂ) + t * I + (c + v * I)) (by fun_prop)
  · exact ContinuousAt.const_cpow hl.continuousAt (Or.inl hX')
  · exact (Complex.continuous_exp.comp (hl.pow 2)).continuousAt

lemma F_line_integrable {C : ℝ} (hC : 0 < C)
    (hg : ∀ z : ℂ, -3 ≤ z.re → z.re ≤ 4 → 1 ≤ |z.im| → ‖riemannZeta z‖ ≤ C * |z.im| ^ 6)
    (t : ℝ) {X : ℝ} (hX : 0 < X) {c : ℝ} (hc : c = 2 ∨ c = -2) :
    Integrable (fun v : ℝ => Ffun ((1/2 : ℂ) + t * I) X (c + v * I)) := by
  have hc0 : c ≠ 0 := by rcases hc with h | h <;> rw [h] <;> norm_num
  have hc1 : c ≠ 1/2 := by rcases hc with h | h <;> rw [h] <;> norm_num
  have habs : |c| = 2 := by rcases hc with h | h <;> rw [h] <;> norm_num
  obtain ⟨M, hM0, hM⟩ := zeta_line_bound hC hg (1/2 + c) (by intro h; apply hc1; linarith)
    (by rcases hc with h | h <;> rw [h] <;> norm_num) (by rcases hc with h | h <;> rw [h] <;> norm_num)
  have hint : Integrable (fun v : ℝ => (X ^ c * Real.exp (c ^ 2) / 2) *
      ((M + 720 * C * Real.exp |t|) ^ 2 * Real.exp 2 * Real.exp (-(1/2) * v ^ 2))) :=
    ((integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)).const_mul
      ((M + 720 * C * Real.exp |t|) ^ 2 * Real.exp 2)).const_mul _
  refine hint.mono' (F_line_continuous hX hc0 hc1).aestronglyMeasurable
    (Eventually.of_forall fun v => ?_)
  have hre : ((c : ℂ) + v * I).re = c := by simp
  have him : ((c : ℂ) + v * I).im = v := by simp
  have hz : ‖riemannZeta ((1/2 : ℂ) + t * I + (c + v * I))‖ ≤ M + C * |t + v| ^ 6 := by
    have := hM (t + v)
    have he : ((1/2 + c : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * I = (1/2 : ℂ) + t * I + (c + v * I) := by
      push_cast; ring
    rw [he] at this; exact this
  have hw2 : 2 ≤ ‖(c : ℂ) + v * I‖ := by
    have := Complex.abs_re_le_norm ((c : ℂ) + v * I); rw [hre, habs] at this; exact this
  have hpb := poly_bound M C t v hM0 hC.le
  rw [norm_F _ hX, hre, him]
  have hXc : 0 < X ^ c := Real.rpow_pos_of_pos hX c
  have hz2 : ‖riemannZeta ((1/2 : ℂ) + t * I + (c + v * I))‖ ^ 2 ≤ (M + C * |t + v| ^ 6) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hz 2
  have hexp : Real.exp (c ^ 2 - v ^ 2) = Real.exp (c ^ 2) * Real.exp (-v ^ 2) := by
    rw [← Real.exp_add]; ring_nf
  rw [hexp]
  calc ‖riemannZeta ((1/2 : ℂ) + t * I + (c + v * I))‖ ^ 2 * X ^ c *
        (Real.exp (c ^ 2) * Real.exp (-v ^ 2)) / ‖(c : ℂ) + v * I‖
      ≤ (M + C * |t + v| ^ 6) ^ 2 * X ^ c * (Real.exp (c ^ 2) * Real.exp (-v ^ 2)) / 2 := by
        apply div_le_div₀ (by positivity) _ (by norm_num) hw2
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hz2 hXc.le) (by positivity)
    _ = (X ^ c * Real.exp (c ^ 2) / 2) * ((M + C * |t + v| ^ 6) ^ 2 * Real.exp (-v ^ 2)) := by ring
    _ ≤ (X ^ c * Real.exp (c ^ 2) / 2) *
        ((M + 720 * C * Real.exp |t|) ^ 2 * Real.exp 2 * Real.exp (-(1/2) * v ^ 2)) :=
        mul_le_mul_of_nonneg_left hpb (by positivity)

lemma E_line_integrable {c : ℝ} (hc : c ≠ 0) :
    Integrable (fun v : ℝ => Complex.exp (((c:ℂ) + v * I) ^ 2) / ((c:ℂ) + v * I)) := by
  have hw : ∀ v : ℝ, (c:ℂ) + v * I ≠ 0 := by
    intro v h; have := congrArg Complex.re h; simp at this; exact hc this
  have hint : Integrable (fun v : ℝ => (Real.exp (c ^ 2) / |c|) * Real.exp (-1 * v ^ 2)) :=
    (integrable_exp_neg_mul_sq one_pos).const_mul _
  refine hint.mono' ?_ (Eventually.of_forall fun v => ?_)
  · exact (Continuous.div (by fun_prop) (by fun_prop) hw).aestronglyMeasurable
  · have hre : ((c : ℂ) + v * I).re = c := by simp
    have him : ((c : ℂ) + v * I).im = v := by simp
    rw [norm_div, norm_cexp_sq, hre, him]
    have hn : |c| ≤ ‖(c:ℂ) + v * I‖ := by
      have := Complex.abs_re_le_norm ((c:ℂ) + v * I); rwa [hre] at this
    have hcpos : 0 < |c| := abs_pos.mpr hc
    calc Real.exp (c ^ 2 - v ^ 2) / ‖(c:ℂ) + v * I‖ ≤ Real.exp (c ^ 2 - v ^ 2) / |c| :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le hcpos hn
      _ = _ := by rw [show c ^ 2 - v ^ 2 = c ^ 2 + (-1 * v ^ 2) by ring, Real.exp_add]; ring

lemma H_line_integrable {C : ℝ} (hC : 0 < C)
    (hg : ∀ z : ℂ, -3 ≤ z.re → z.re ≤ 4 → 1 ≤ |z.im| → ‖riemannZeta z‖ ≤ C * |z.im| ^ 6)
    (t : ℝ) {X : ℝ} (hX : 0 < X) {c : ℝ} (hc : c = 2 ∨ c = -2) :
    Integrable (fun v : ℝ => Hfun ((1/2 : ℂ) + t * I) X (c + v * I)) := by
  have hc0 : c ≠ 0 := by rcases hc with h | h <;> rw [h] <;> norm_num
  refine ((F_line_integrable hC hg t hX hc).sub ((E_line_integrable hc0).const_mul
    (riemannZeta ((1/2 : ℂ) + t * I) ^ 2))).congr (Eventually.of_forall fun v => ?_)
  have hw : (c:ℂ) + v * I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; exact hc0 this
  simp only [Pi.sub_apply]
  rw [F_eq _ X hw]
  ring

/-! ## Decay of horizontal integrals -/

lemma H_horiz_decay {C : ℝ} (hC : 0 < C)
    (hg : ∀ z : ℂ, -3 ≤ z.re → z.re ≤ 4 → 1 ≤ |z.im| → ‖riemannZeta z‖ ≤ C * |z.im| ^ 6)
    (t : ℝ) {X : ℝ} (hX : 0 < X) :
    Tendsto (fun T : ℝ => ∫ x in (-2:ℝ)..2, Hfun ((1/2 : ℂ) + t * I) X (x + T * I))
      (cocompact ℝ) (𝓝 0) := by
  have hZ0 : 0 ≤ ‖riemannZeta ((1/2 : ℂ) + t * I)‖ ^ 2 := sq_nonneg _
  have hP0 : 0 ≤ X ^ (-2:ℝ) + X ^ (2:ℝ) := by positivity
  obtain ⟨Q, hQ0, hQ⟩ : ∃ Q : ℝ, 0 ≤ Q ∧ Q = 720 * C * Real.exp |t| := ⟨_, by positivity, rfl⟩
  obtain ⟨K, hK0, hK⟩ : ∃ K : ℝ, 0 ≤ K ∧ K = (Q ^ 2 * (X ^ (-2:ℝ) + X ^ (2:ℝ)) +
      ‖riemannZeta ((1/2 : ℂ) + t * I)‖ ^ 2) * Real.exp 4 * Real.exp 2 := ⟨_, by positivity, rfl⟩
  have hpt : ∀ T : ℝ, |t| + 1 ≤ |T| → ∀ x : ℝ, -2 ≤ x → x ≤ 2 →
      ‖Hfun ((1/2 : ℂ) + t * I) X (x + T * I)‖ ≤ K * Real.exp (-(1/2) * T ^ 2) := by
    intro T hT x hx1 hx2
    have hre : ((x : ℂ) + T * I).re = x := by simp
    have him : ((x : ℂ) + T * I).im = T := by simp
    have hT1 : 1 ≤ |((x : ℂ) + T * I).im| := by rw [him]; linarith [abs_nonneg t]
    have hb := H_bound ((1/2 : ℂ) + t * I) hX hT1
    rw [hre, him] at hb
    have htT : 1 ≤ |t + T| := by
      have h := abs_add_le (t + T) (-t)
      rw [abs_neg, show t + T + -t = T by ring] at h
      linarith
    have hzre : ((1/2 : ℂ) + t * I + ((x : ℂ) + T * I)).re = 1/2 + x := by norm_num
    have hzim : ((1/2 : ℂ) + t * I + ((x : ℂ) + T * I)).im = t + T := by norm_num
    have hz := hg _ (by rw [hzre]; linarith) (by rw [hzre]; linarith) (by rw [hzim]; exact htT)
    rw [hzim] at hz
    have h6 : |t + T| ^ 6 ≤ 720 * Real.exp |t| * Real.exp |T| := by
      have := pow6_le_exp (abs_nonneg (t + T))
      have h2 : Real.exp |t + T| ≤ Real.exp |t| * Real.exp |T| := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (abs_add_le t T)
      linarith
    have hzQ : ‖riemannZeta ((1/2 : ℂ) + t * I + ((x : ℂ) + T * I))‖ ≤ Q * Real.exp |T| := by
      have := mul_le_mul_of_nonneg_left h6 hC.le
      rw [hQ]; linarith
    have hz2 : ‖riemannZeta ((1/2 : ℂ) + t * I + ((x : ℂ) + T * I))‖ ^ 2 ≤
        Q ^ 2 * Real.exp (2 * |T|) := by
      have := pow_le_pow_left₀ (norm_nonneg _) hzQ 2
      have he : Real.exp (2 * |T|) = Real.exp |T| ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
      rw [he]
      calc _ ≤ (Q * Real.exp |T|) ^ 2 := this
        _ = _ := by ring
    have hXx := rpow_le_sum hX hx1 hx2
    have hE1 : 1 ≤ Real.exp (2 * |T|) := Real.one_le_exp (by positivity)
    have hnum : ‖riemannZeta ((1/2 : ℂ) + t * I + ((x : ℂ) + T * I))‖ ^ 2 * X ^ x +
        ‖riemannZeta ((1/2 : ℂ) + t * I)‖ ^ 2 ≤
        (Q ^ 2 * (X ^ (-2:ℝ) + X ^ (2:ℝ)) + ‖riemannZeta ((1/2 : ℂ) + t * I)‖ ^ 2) *
          Real.exp (2 * |T|) := by
      have h1 : ‖riemannZeta ((1/2 : ℂ) + t * I + ((x : ℂ) + T * I))‖ ^ 2 * X ^ x ≤
          Q ^ 2 * Real.exp (2 * |T|) * (X ^ (-2:ℝ) + X ^ (2:ℝ)) :=
        mul_le_mul hz2 hXx (Real.rpow_nonneg hX.le _) (by positivity)
      linarith [mul_le_mul_of_nonneg_left hE1 hZ0]
    have hex : Real.exp (x ^ 2 - T ^ 2) ≤ Real.exp 4 * Real.exp (-T ^ 2) := by
      have hx4 : x ^ 2 ≤ 2 ^ 2 := sq_le_sq' (by linarith) hx2
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; linarith
    have hfin : Real.exp (2 * |T|) * Real.exp (-T ^ 2) ≤ Real.exp 2 * Real.exp (-(1/2) * T ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.mpr
      linarith [sq_abs T, sq_nonneg (|T| - 2)]
    calc _ ≤ _ := hb
      _ ≤ ((Q ^ 2 * (X ^ (-2:ℝ) + X ^ (2:ℝ)) + ‖riemannZeta ((1/2 : ℂ) + t * I)‖ ^ 2) *
            Real.exp (2 * |T|)) * (Real.exp 4 * Real.exp (-T ^ 2)) :=
          mul_le_mul hnum hex (Real.exp_pos _).le (by positivity)
      _ = (Q ^ 2 * (X ^ (-2:ℝ) + X ^ (2:ℝ)) + ‖riemannZeta ((1/2 : ℂ) + t * I)‖ ^ 2) *
            Real.exp 4 * (Real.exp (2 * |T|) * Real.exp (-T ^ 2)) := mul_mul_mul_comm _ _ _ _
      _ ≤ (Q ^ 2 * (X ^ (-2:ℝ) + X ^ (2:ℝ)) + ‖riemannZeta ((1/2 : ℂ) + t * I)‖ ^ 2) *
            Real.exp 4 * (Real.exp 2 * Real.exp (-(1/2) * T ^ 2)) :=
          mul_le_mul_of_nonneg_left hfin (by positivity)
      _ = K * Real.exp (-(1/2) * T ^ 2) := by rw [hK, ← mul_assoc]
  have hev : ∀ᶠ T : ℝ in cocompact ℝ, |t| + 1 ≤ ‖T‖ :=
    tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop _)
  have hlim : Tendsto (fun T : ℝ => 4 * K * Real.exp (-(1/2) * T ^ 2)) (cocompact ℝ) (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => -(1/2) * T ^ 2) (cocompact ℝ) atBot := by
      have h2 : Tendsto (fun T : ℝ => ‖T‖ ^ 2 * (1/2)) (cocompact ℝ) atTop :=
        ((tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cocompact_atTop).atTop_mul_const
          (by norm_num)
      refine (tendsto_neg_atTop_atBot.comp h2).congr (fun T => ?_)
      simp only [Function.comp_apply, Real.norm_eq_abs, sq_abs]
      ring
    have := (Real.tendsto_exp_atBot.comp h1).const_mul (4 * K)
    rw [mul_zero] at this
    exact this
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hev] with T hT
  rw [Real.norm_eq_abs] at hT
  have h4 : |(2:ℝ) - (-2)| = 4 := by norm_num
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-2:ℝ)) (b := 2)
    (f := fun x : ℝ => Hfun ((1/2 : ℂ) + t * I) X (x + T * I))
    (C := K * Real.exp (-(1/2) * T ^ 2)) (fun x hx => by
      rw [Set.uIoc_of_le (by norm_num)] at hx
      exact hpt T hT x hx.1.le hx.2)
  rw [h4] at this
  linarith

/-! ## The strip identity (rectangle Cauchy + limits) -/

theorem strip_identity (f : ℂ → ℂ) (p a b : ℝ) (hb : b < p) (ha : p < a)
    (hdiff : ∀ w : ℂ, w.im ≠ p → DifferentiableAt ℂ f w)
    (hR : Integrable (fun v : ℝ => f ((2:ℝ) + v * I)))
    (hL : Integrable (fun v : ℝ => f ((-2:ℝ) + v * I)))
    (htop : Tendsto (fun T : ℝ => ∫ x in (-2:ℝ)..2, f (x + T * I)) atTop (𝓝 0))
    (hbot : Tendsto (fun T : ℝ => ∫ x in (-2:ℝ)..2, f (x + T * I)) atBot (𝓝 0)) :
    I * ((∫ v : ℝ, f ((2:ℝ) + v * I)) - ∫ v : ℝ, f ((-2:ℝ) + v * I)) =
      (∫ x in (-2:ℝ)..2, f (x + b * I)) - (∫ x in (-2:ℝ)..2, f (x + a * I)) +
        I * ∫ y in b..a, (f ((2:ℝ) + y * I) - f ((-2:ℝ) + y * I)) := by
  obtain ⟨D, hD⟩ : ∃ D : ℝ → ℂ, D = fun y : ℝ => f ((2:ℝ) + y * I) - f ((-2:ℝ) + y * I) := ⟨_, rfl⟩
  have hDi : Integrable D := by rw [hD]; exact hR.sub hL
  have hrect : ∀ y0 y1 : ℝ, y0 ≤ y1 → (y1 < p ∨ p < y0) →
      I * ∫ y in y0..y1, D y =
        (∫ x in (-2:ℝ)..2, f (x + y1 * I)) - ∫ x in (-2:ℝ)..2, f (x + y0 * I) := by
    intro y0 y1 hy hp
    have hC := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f ⟨-2, y0⟩ ⟨2, y1⟩
      (by
        intro w hw
        have h2 : w.im ∈ Set.uIcc y0 y1 := hw.2
        rw [Set.uIcc_of_le hy] at h2
        apply (hdiff w _).differentiableWithinAt
        rcases hp with hp | hp
        · exact ne_of_lt (by linarith [h2.2])
        · exact ne_of_gt (by linarith [h2.1]))
    dsimp only at hC
    have hR' : IntervalIntegrable (fun y : ℝ => f ((2:ℝ) + y * I)) volume y0 y1 :=
      hR.intervalIntegrable
    have hL' : IntervalIntegrable (fun y : ℝ => f ((-2:ℝ) + y * I)) volume y0 y1 :=
      hL.intervalIntegrable
    rw [hD, intervalIntegral.integral_sub hR' hL']
    rw [smul_eq_mul, smul_eq_mul] at hC
    linear_combination hC
  have hup : I * ∫ y in Set.Ioi a, D y = -(∫ x in (-2:ℝ)..2, f (x + a * I)) := by
    have h1 : Tendsto (fun T : ℝ => I * ∫ y in a..T, D y) atTop
        (𝓝 (I * ∫ y in Set.Ioi a, D y)) :=
      (intervalIntegral_tendsto_integral_Ioi a hDi.integrableOn tendsto_id).const_mul I
    have h2 : Tendsto (fun T : ℝ => I * ∫ y in a..T, D y) atTop
        (𝓝 (0 - ∫ x in (-2:ℝ)..2, f (x + a * I))) := by
      refine (htop.sub_const _).congr' ?_
      filter_upwards [eventually_ge_atTop a] with T hT
      exact (hrect a T hT (Or.inr ha)).symm
    rw [tendsto_nhds_unique h1 h2, zero_sub]
  have hdown : I * ∫ y in Set.Iic b, D y = ∫ x in (-2:ℝ)..2, f (x + b * I) := by
    have h1 : Tendsto (fun T : ℝ => I * ∫ y in T..b, D y) atBot
        (𝓝 (I * ∫ y in Set.Iic b, D y)) :=
      (intervalIntegral_tendsto_integral_Iic b hDi.integrableOn tendsto_id).const_mul I
    have h2 : Tendsto (fun T : ℝ => I * ∫ y in T..b, D y) atBot
        (𝓝 ((∫ x in (-2:ℝ)..2, f (x + b * I)) - 0)) := by
      refine (hbot.const_sub _).congr' ?_
      filter_upwards [eventually_le_atBot b] with T hT
      exact (hrect T b hT (Or.inl hb)).symm
    rw [tendsto_nhds_unique h1 h2, sub_zero]
  have hsplit : ∫ v : ℝ, D v =
      (∫ y in Set.Iic b, D y) + (∫ y in b..a, D y) + ∫ y in Set.Ioi a, D y := by
    rw [← intervalIntegral.integral_Iic_add_Ioi hDi.integrableOn hDi.integrableOn (b := a),
      ← intervalIntegral.integral_Iic_sub_Iic hDi.integrableOn hDi.integrableOn (a := b) (b := a)]
    ring
  have hsub : (∫ v : ℝ, f ((2:ℝ) + v * I)) - ∫ v : ℝ, f ((-2:ℝ) + v * I) = ∫ v : ℝ, D v := by
    rw [hD]; exact (integral_sub hR hL).symm
  have hmid : (∫ y in b..a, (f ((2:ℝ) + y * I) - f ((-2:ℝ) + y * I))) = ∫ y in b..a, D y := by
    rw [hD]
  rw [hsub, hsplit, hmid, mul_add, mul_add, hup, hdown]
  ring

end AFE

namespace AFE

open Filter Topology Set

/-! ## B1: the contour shift -/

lemma final_aux {Mb C t P : ℝ} (ht : 10 ≤ t) (hP0 : 0 ≤ P) :
    2 * ((Mb ^ 2 * P + C ^ 2 * t ^ 12) * (Real.exp 4 * Real.exp (-(t - 1) ^ 2))) ≤
      2 * (Mb ^ 2 + C ^ 2) * Real.exp 4 * 2949120 * (P + 1) * Real.exp (-t ^ 2 / 4) := by
  have h1t : 1 ≤ t ^ 12 := one_le_pow₀ (by linarith)
  have hA : Mb ^ 2 * P + C ^ 2 * t ^ 12 ≤ (Mb ^ 2 + C ^ 2) * (P + 1) * t ^ 12 := by
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg Mb) hP0) (sub_nonneg.2 h1t),
      mul_nonneg (sq_nonneg Mb) (by linarith : (0:ℝ) ≤ t ^ 12),
      mul_nonneg (mul_nonneg (sq_nonneg C) hP0) (by linarith : (0:ℝ) ≤ t ^ 12)]
  have ht12 := t12_bound ht
  have hE : 0 ≤ Real.exp 4 * Real.exp (-(t - 1) ^ 2) := by positivity
  have hK : 0 ≤ 2 * (Mb ^ 2 + C ^ 2) * Real.exp 4 * (P + 1) := by positivity
  calc 2 * ((Mb ^ 2 * P + C ^ 2 * t ^ 12) * (Real.exp 4 * Real.exp (-(t - 1) ^ 2)))
      ≤ 2 * (((Mb ^ 2 + C ^ 2) * (P + 1) * t ^ 12) * (Real.exp 4 * Real.exp (-(t - 1) ^ 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA hE) (by norm_num)
    _ = 2 * (Mb ^ 2 + C ^ 2) * Real.exp 4 * (P + 1) * (t ^ 12 * Real.exp (-(t - 1) ^ 2)) := by
        ring
    _ ≤ 2 * (Mb ^ 2 + C ^ 2) * Real.exp 4 * (P + 1) * (2949120 * Real.exp (-t ^ 2 / 4)) :=
        mul_le_mul_of_nonneg_left ht12 hK
    _ = _ := by ring

theorem B1_aux
    (hgrowth : ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, -3 ≤ z.re → z.re ≤ 4 → 1 ≤ |z.im| →
      ‖riemannZeta z‖ ≤ C * |z.im| ^ 6) :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, 10 ≤ t → ∀ X : ℝ, 0 < X →
      Integrable (fun v : ℝ => Ffun ((1/2 : ℂ) + t * I) X ((2:ℝ) + v * I)) ∧
      Integrable (fun v : ℝ => Ffun ((1/2 : ℂ) + t * I) X ((-2:ℝ) + v * I)) ∧
      ‖(1 / (2 * π : ℂ)) * ((∫ v : ℝ, Ffun ((1/2 : ℂ) + t * I) X ((2:ℝ) + v * I)) -
          ∫ v : ℝ, Ffun ((1/2 : ℂ) + t * I) X ((-2:ℝ) + v * I)) -
          riemannZeta ((1/2 : ℂ) + t * I) ^ 2‖ ≤
        K * (X⁻¹ ^ 2 + X ^ 2 + 1) * Real.exp (-t ^ 2 / 4) := by
  obtain ⟨C, hC, hg⟩ := hgrowth
  obtain ⟨MR, hMR0, hMR⟩ := zeta_bdd_segment (1/2 + 2) (by norm_num)
  obtain ⟨ML, hML0, hML⟩ := zeta_bdd_segment (1/2 + -2) (by norm_num)
  have hMb0 : 0 ≤ C + MR + ML := by positivity
  refine ⟨2 * ((C + MR + ML) ^ 2 + C ^ 2) * Real.exp 4 * 2949120, by positivity,
    fun t ht X hX => ?_⟩
  have hFR := F_line_integrable hC hg t hX (c := 2) (Or.inl rfl)
  have hFL := F_line_integrable hC hg t hX (c := -2) (Or.inr rfl)
  refine ⟨hFR, hFL, ?_⟩
  have hHR := H_line_integrable hC hg t hX (c := 2) (Or.inl rfl)
  have hHL := H_line_integrable hC hg t hX (c := -2) (Or.inr rfl)
  have hER := E_line_integrable (c := 2) (by norm_num)
  have hEL := E_line_integrable (c := -2) (by norm_num)
  have hdecay := H_horiz_decay hC hg t hX
  set s : ℂ := (1/2 : ℂ) + t * I with hs
  have hsre : s.re = 1/2 := by rw [hs]; norm_num
  have hsim : s.im = t := by rw [hs]; simp
  have hs1 : s ≠ 1 := by
    intro h; have := congrArg Complex.im h; rw [hsim] at this; simp at this; linarith
  -- decomposition `F = H + ζ(s)² exp(w²)/w` on the lines
  have hdec : ∀ c : ℝ, c ≠ 0 → Integrable (fun v : ℝ => Hfun s X (c + v * I)) →
      Integrable (fun v : ℝ => Complex.exp (((c:ℂ) + v * I) ^ 2) / ((c:ℂ) + v * I)) →
      ∫ v : ℝ, Ffun s X (c + v * I) = (∫ v : ℝ, Hfun s X (c + v * I)) +
        riemannZeta s ^ 2 * ∫ v : ℝ, Complex.exp (((c:ℂ) + v * I) ^ 2) / ((c:ℂ) + v * I) := by
    intro c hc hH hE
    rw [← integral_const_mul, ← integral_add hH (hE.const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    have hw : (c:ℂ) + v * I ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; exact hc this
    exact F_eq s X hw
  have hFR' := hdec 2 (by norm_num) hHR hER
  have hFL' := hdec (-2) (by norm_num) hHL hEL
  -- the jump of the `exp(w²)/w` integrals
  have hj := mellin_jump (c := 2) (c' := -2) (by norm_num) (by norm_num) 0
  simp only [Complex.ofReal_zero, mul_zero, sub_zero] at hj
  -- the strip identity for `H`
  have hdiff : ∀ w : ℂ, w.im ≠ -t → DifferentiableAt ℂ (Hfun s X) w := by
    intro w hw
    apply H_diffAt s hX hs1
    intro h; have := congrArg Complex.im h; rw [Complex.add_im, hsim] at this; simp at this
    apply hw; linarith
  have hstrip := strip_identity (Hfun s X) (-t) (-t + 1) (-t - 1) (by linarith) (by linarith)
    hdiff hHR hHL (hdecay.mono_left atTop_le_cocompact) (hdecay.mono_left atBot_le_cocompact)
  -- bounds
  have hzs : ‖riemannZeta s‖ ≤ C * t ^ 6 := by
    have := hg s (by rw [hsre]; norm_num) (by rw [hsre]; norm_num)
      (by rw [hsim, abs_of_pos (by linarith)]; linarith)
    rwa [hsim, abs_of_pos (by linarith : (0:ℝ) < t)] at this
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ((C + MR + ML) ^ 2 * (X ^ (-2:ℝ) + X ^ (2:ℝ)) + C ^ 2 * t ^ 12) *
      (Real.exp 4 * Real.exp (-(t - 1) ^ 2)) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hhor : ∀ y : ℝ, (y = -t + 1 ∨ y = -t - 1) →
      ‖∫ x in (-2:ℝ)..2, Hfun s X (x + y * I)‖ ≤ B * 4 := by
    intro y hy
    have h4 : |(2:ℝ) - (-2)| = 4 := by norm_num
    rw [← h4]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [Set.uIoc_of_le (by norm_num)] at hx
    have hwre : ((x:ℂ) + y * I).re = x := by simp
    have hwim : ((x:ℂ) + y * I).im = y := by simp
    have hzre : (s + ((x:ℂ) + y * I)).re = 1/2 + x := by rw [Complex.add_re, hsre, hwre]
    have hzim : (s + ((x:ℂ) + y * I)).im = t + y := by rw [Complex.add_im, hsim, hwim]
    have htY : |t + y| = 1 := by
      rcases hy with h | h
      · rw [h, show t + (-t + 1) = (1:ℝ) by ring]; norm_num
      · rw [h, show t + (-t - 1) = (-1:ℝ) by ring]; norm_num
    have hz : ‖riemannZeta (s + ((x:ℂ) + y * I))‖ ≤ C + MR + ML := by
      have := hg _ (by rw [hzre]; linarith [hx.1]) (by rw [hzre]; linarith [hx.2])
        (by rw [hzim, htY])
      rw [hzim, htY, one_pow, mul_one] at this
      linarith
    have hyabs : t - 1 ≤ |y| := by
      rcases hy with h | h
      · rw [h, abs_of_neg (by linarith)]; linarith
      · rw [h, abs_of_neg (by linarith)]; linarith
    rw [hB]
    exact seg_bound (by linarith) hX (by rw [hwre]; linarith [hx.1]) (by rw [hwre]; linarith [hx.2])
      (by rw [hwim]; exact hyabs) hz hzs
  have hvert : ∀ y ∈ Set.uIoc (-t - 1) (-t + 1),
      ‖Hfun s X ((2:ℝ) + y * I) - Hfun s X ((-2:ℝ) + y * I)‖ ≤ 2 * B := by
    intro y hy
    rw [Set.uIoc_of_le (by linarith)] at hy
    have hty : |t + y| ≤ 1 := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hyabs : t - 1 ≤ |y| := by rw [abs_of_neg (by linarith [hy.2])]; linarith [hy.2]
    have hR : ‖Hfun s X ((2:ℝ) + y * I)‖ ≤ B := by
      have he : s + (((2:ℝ):ℂ) + y * I) = ((1/2 + 2 : ℝ) : ℂ) + ((t + y : ℝ) : ℂ) * I := by
        rw [hs]; push_cast; ring
      have hz : ‖riemannZeta (s + (((2:ℝ):ℂ) + y * I))‖ ≤ C + MR + ML := by
        rw [he]; linarith [hMR (t + y) hty]
      have hre : (((2:ℝ):ℂ) + y * I).re = 2 := by simp
      have him : (((2:ℝ):ℂ) + y * I).im = y := by simp
      rw [hB]
      exact seg_bound (by linarith) hX (by rw [hre]; norm_num) (by rw [hre])
        (by rw [him]; exact hyabs) hz hzs
    have hL : ‖Hfun s X ((-2:ℝ) + y * I)‖ ≤ B := by
      have he : s + (((-2:ℝ):ℂ) + y * I) = ((1/2 + -2 : ℝ) : ℂ) + ((t + y : ℝ) : ℂ) * I := by
        rw [hs]; push_cast; ring
      have hz : ‖riemannZeta (s + (((-2:ℝ):ℂ) + y * I))‖ ≤ C + MR + ML := by
        rw [he]; linarith [hML (t + y) hty]
      have hre : (((-2:ℝ):ℂ) + y * I).re = -2 := by simp
      have him : (((-2:ℝ):ℂ) + y * I).im = y := by simp
      rw [hB]
      exact seg_bound (by linarith) hX (by rw [hre]) (by rw [hre]; norm_num)
        (by rw [him]; exact hyabs) hz hzs
    calc _ ≤ ‖Hfun s X ((2:ℝ) + y * I)‖ + ‖Hfun s X ((-2:ℝ) + y * I)‖ := norm_sub_le _ _
      _ ≤ B + B := add_le_add hR hL
      _ = 2 * B := by ring
  have hmid : ‖∫ y in (-t - 1)..(-t + 1),
      (Hfun s X ((2:ℝ) + y * I) - Hfun s X ((-2:ℝ) + y * I))‖ ≤ 2 * B * 2 := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const hvert
    rwa [show |(-t + 1) - (-t - 1)| = 2 by
      rw [show (-t + 1) - (-t - 1) = (2:ℝ) by ring]; norm_num] at this
  have hdiffH : ‖(∫ v : ℝ, Hfun s X ((2:ℝ) + v * I)) - ∫ v : ℝ, Hfun s X ((-2:ℝ) + v * I)‖ ≤
      12 * B := by
    have h1 : ‖(∫ v : ℝ, Hfun s X ((2:ℝ) + v * I)) - ∫ v : ℝ, Hfun s X ((-2:ℝ) + v * I)‖ =
        ‖I * ((∫ v : ℝ, Hfun s X ((2:ℝ) + v * I)) - ∫ v : ℝ, Hfun s X ((-2:ℝ) + v * I))‖ := by
      rw [norm_mul, Complex.norm_I, one_mul]
    rw [h1, hstrip]
    have hb := hhor (-t - 1) (Or.inr rfl)
    have ha := hhor (-t + 1) (Or.inl rfl)
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul]
    have hsub := norm_sub_le (∫ x in (-2:ℝ)..2, Hfun s X (x + ((-t - 1 : ℝ) : ℂ) * I))
      (∫ x in (-2:ℝ)..2, Hfun s X (x + ((-t + 1 : ℝ) : ℂ) * I))
    linarith
  -- identify the remainder
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hReq : (1 / (2 * π : ℂ)) * ((∫ v : ℝ, Ffun s X ((2:ℝ) + v * I)) -
        ∫ v : ℝ, Ffun s X ((-2:ℝ) + v * I)) - riemannZeta s ^ 2 =
      (1 / (2 * π : ℂ)) * ((∫ v : ℝ, Hfun s X ((2:ℝ) + v * I)) -
        ∫ v : ℝ, Hfun s X ((-2:ℝ) + v * I)) := by
    rw [hFR', hFL']
    have hE2 := eq_add_of_sub_eq hj
    rw [hE2]
    have h2π : (1 / (2 * π : ℂ)) * (2 * π) = 1 := by field_simp
    linear_combination riemannZeta s ^ 2 * h2π
  rw [hReq]
  have hn : ‖(1 / (2 * π : ℂ))‖ = 1 / (2 * π) := by
    rw [show (1 / (2 * π : ℂ)) = ((1 / (2 * π) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [norm_mul, hn]
  have hstep1 : 1 / (2 * π) * ‖(∫ v : ℝ, Hfun s X ((2:ℝ) + v * I)) -
      ∫ v : ℝ, Hfun s X ((-2:ℝ) + v * I)‖ ≤ 2 * B := by
    have h1 := mul_le_mul_of_nonneg_left hdiffH (by positivity : (0:ℝ) ≤ 1 / (2 * π))
    have h2 : 1 / (2 * π) * (12 * B) ≤ 2 * B := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
      nlinarith [Real.pi_gt_three]
    linarith
  refine hstep1.trans ?_
  have hP : X ^ (-2:ℝ) + X ^ (2:ℝ) = X⁻¹ ^ 2 + X ^ 2 := by
    rw [Real.rpow_neg hX.le, Real.rpow_two, inv_pow]
  rw [hB, hP]
  exact final_aux ht (by positivity)

/-- **B1 (contour shift).** -/
theorem B1_contour_shift
    (hgrowth : ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, -3 ≤ z.re → z.re ≤ 4 → 1 ≤ |z.im| →
      ‖riemannZeta z‖ ≤ C * |z.im| ^ 6) :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, 10 ≤ t → ∀ X : ℝ, 0 < X →
      Integrable (fun v : ℝ => riemannZeta ((1/2 : ℂ) + t * I + (2 + v * I)) ^ 2 *
        (X : ℂ) ^ (2 + v * I) * Complex.exp ((2 + v * I) ^ 2) / (2 + v * I)) ∧
      Integrable (fun v : ℝ => riemannZeta ((1/2 : ℂ) + t * I + (-2 + v * I)) ^ 2 *
        (X : ℂ) ^ (-2 + v * I) * Complex.exp ((-2 + v * I) ^ 2) / (-2 + v * I)) ∧
      ‖(1 / (2 * π : ℂ)) *
          ((∫ v : ℝ, riemannZeta ((1/2 : ℂ) + t * I + (2 + v * I)) ^ 2 *
              (X : ℂ) ^ (2 + v * I) * Complex.exp ((2 + v * I) ^ 2) / (2 + v * I)) -
            ∫ v : ℝ, riemannZeta ((1/2 : ℂ) + t * I + (-2 + v * I)) ^ 2 *
              (X : ℂ) ^ (-2 + v * I) * Complex.exp ((-2 + v * I) ^ 2) / (-2 + v * I)) -
          riemannZeta ((1/2 : ℂ) + t * I) ^ 2‖ ≤
        K * (X⁻¹ ^ 2 + X ^ 2 + 1) * Real.exp (-t ^ 2 / 4) := by
  obtain ⟨K, hK, h⟩ := B1_aux hgrowth
  refine ⟨K, hK, fun t ht X hX => ?_⟩
  have := h t ht X hX
  simpa only [Ffun, Complex.ofReal_ofNat, Complex.ofReal_neg] using this

/-! ## B3: the right line -/

lemma zeta_sq_tsum {z : ℂ} (hz : 1 < z.re) :
    riemannZeta z ^ 2 = ∑' n : ℕ, (ArithmeticFunction.sigma 0 n : ℂ) * (n : ℂ) ^ (-z) := by
  have hs : LSeriesSummable (fun n => ((ArithmeticFunction.zeta n : ℕ) : ℂ)) z :=
    ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hz
  have hconv : LSeries.convolution (fun n => ((ArithmeticFunction.zeta n : ℕ) : ℂ))
      (fun n => ((ArithmeticFunction.zeta n : ℕ) : ℂ)) =
      fun n => ((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) := by
    have h1 : (fun n => ((ArithmeticFunction.zeta n : ℕ) : ℂ)) =
        ⇑((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) := by
      funext n; exact ArithmeticFunction.natCoe_apply.symm
    have h2 : (ArithmeticFunction.sigma 0 : ArithmeticFunction ℕ) =
        ArithmeticFunction.zeta * ArithmeticFunction.zeta := by
      rw [← ArithmeticFunction.zeta_mul_pow_eq_sigma, ArithmeticFunction.pow_zero_eq_zeta]
    rw [h1, ArithmeticFunction.coe_mul, ← ArithmeticFunction.natCoe_mul, ← h2]
    funext n
    exact ArithmeticFunction.natCoe_apply
  rw [← ArithmeticFunction.LSeries_zeta_eq_riemannZeta hz, sq, ← LSeries_convolution' hs hs, hconv]
  unfold LSeries
  refine tsum_congr fun n => ?_
  rw [LSeries.term_def₀ (by simp)]

/-- The smoothing weight `V(y) = (1/(2√π)) ∫_0^∞ exp(-(log y + u)²/4) du`. -/
noncomputable def Vfun (y : ℝ) : ℝ :=
  (1 / (2 * Real.sqrt π)) * ∫ u in Set.Ioi 0, Real.exp (-(Real.log y + u) ^ 2 / 4)

theorem B3_aux (t : ℝ) {X : ℝ} (hX : 0 < X) :
    (1 / (2 * π : ℂ)) * ∫ v : ℝ, Ffun ((1/2 : ℂ) + t * I) X ((2:ℝ) + v * I) =
      ∑' n : ℕ, (ArithmeticFunction.sigma 0 n : ℂ) * (n : ℂ) ^ (-((1/2 : ℂ) + t * I)) *
        (Vfun (n / X) : ℂ) := by
  set s : ℂ := (1/2 : ℂ) + t * I with hs
  have hX0 : (X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
  have hw0 : ∀ v : ℝ, (((2:ℝ):ℂ) + v * I) ≠ 0 := by
    intro v h; have := congrArg Complex.re h; simp at this
  have hre : ∀ v : ℝ, (s + (((2:ℝ):ℂ) + v * I)).re = 5/2 := by intro v; rw [hs]; norm_num
  -- the kernel
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℂ, φ = fun v : ℝ => (X : ℂ) ^ (((2:ℝ):ℂ) + v * I) *
      Complex.exp ((((2:ℝ):ℂ) + v * I) ^ 2) / (((2:ℝ):ℂ) + v * I) := ⟨_, rfl⟩
  have hφc : Continuous φ := by
    have hl : Continuous (fun v : ℝ => ((2:ℝ):ℂ) + v * I) := by fun_prop
    rw [hφ]
    exact ((hl.const_cpow (Or.inl hX0)).mul (Complex.continuous_exp.comp (hl.pow 2))).div hl hw0
  have hφn : ∀ v : ℝ, ‖φ v‖ ≤ (X ^ (2:ℝ) * Real.exp 4 / 2) * Real.exp (-1 * v ^ 2) := by
    intro v
    rw [hφ]
    simp only
    rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX, norm_cexp_sq]
    have hr : (((2:ℝ):ℂ) + v * I).re = 2 := by simp
    have hi : (((2:ℝ):ℂ) + v * I).im = v := by simp
    rw [hr, hi]
    have hn : 2 ≤ ‖((2:ℝ):ℂ) + v * I‖ := by
      have := Complex.abs_re_le_norm (((2:ℝ):ℂ) + v * I); rw [hr, abs_two] at this; exact this
    have hX2 : 0 < X ^ (2:ℝ) := Real.rpow_pos_of_pos hX _
    calc X ^ (2:ℝ) * Real.exp (2 ^ 2 - v ^ 2) / ‖((2:ℝ):ℂ) + v * I‖
        ≤ X ^ (2:ℝ) * Real.exp (2 ^ 2 - v ^ 2) / 2 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hn
      _ = _ := by rw [show (2:ℝ) ^ 2 - v ^ 2 = 4 + (-1 * v ^ 2) by ring, Real.exp_add]; ring
  have hφi : Integrable φ :=
    ((integrable_exp_neg_mul_sq one_pos).const_mul (X ^ (2:ℝ) * Real.exp 4 / 2)).mono'
      hφc.aestronglyMeasurable (Eventually.of_forall hφn)
  -- the terms
  obtain ⟨fn, hfn⟩ : ∃ fn : ℕ → ℝ → ℂ, fn = fun (n : ℕ) (v : ℝ) => (ArithmeticFunction.sigma 0 n : ℂ) *
      (n : ℂ) ^ (-(s + (((2:ℝ):ℂ) + v * I))) * φ v := ⟨_, rfl⟩
  have hpt : ∀ v : ℝ, Ffun s X (((2:ℝ):ℂ) + v * I) = ∑' n, fn n v := by
    intro v
    have h1 : 1 < (s + (((2:ℝ):ℂ) + v * I)).re := by rw [hre]; norm_num
    have : Ffun s X (((2:ℝ):ℂ) + v * I) = riemannZeta (s + (((2:ℝ):ℂ) + v * I)) ^ 2 * φ v := by
      simp only [Ffun, hφ]; ring
    rw [this, zeta_sq_tsum h1, ← tsum_mul_right, hfn]
  have hnorm : ∀ n : ℕ, ∀ v : ℝ, ‖fn n v‖ =
      ((ArithmeticFunction.sigma 0 n : ℝ) * (n : ℝ) ^ (-(5/2) : ℝ)) * ‖φ v‖ := by
    intro n v
    simp only [hfn]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [norm_mul, norm_mul, Complex.norm_natCast_cpow_of_pos hn, Complex.neg_re, hre v,
        Complex.norm_natCast]
  have hfc : ∀ n : ℕ, Continuous (fn n) := by
    intro n
    rw [hfn]
    simp only
    have hl : Continuous (fun v : ℝ => -(s + (((2:ℝ):ℂ) + v * I))) := by fun_prop
    refine (continuous_const.mul (hl.const_cpow (Or.inr fun v => ?_))).mul hφc
    intro h; have := congrArg Complex.re h; rw [Complex.neg_re, hre v] at this; norm_num at this
  have hfi : ∀ n, Integrable (fn n) := fun n =>
    (hφi.norm.const_mul ((ArithmeticFunction.sigma 0 n : ℝ) * (n : ℝ) ^ (-(5/2) : ℝ))).mono'
      (hfc n).aestronglyMeasurable (Eventually.of_forall fun v => le_of_eq (hnorm n v))
  have hsumm : Summable (fun n : ℕ => (ArithmeticFunction.sigma 0 n : ℝ) *
      (n : ℝ) ^ (-(5/2) : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      (Real.summable_nat_rpow.mpr (by norm_num : (-(3/2) : ℝ) < -1))
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [ArithmeticFunction.map_zero, Nat.cast_zero, zero_mul]
      positivity
    · have h1 : (ArithmeticFunction.sigma 0 n : ℝ) ≤ n := by
        have := Nat.card_divisors_le_self n
        rw [← ArithmeticFunction.sigma_zero_apply] at this
        exact_mod_cast this
      have hn' : (0:ℝ) < n := by exact_mod_cast hn
      rw [show (-(3/2) : ℝ) = 1 + (-(5/2)) by norm_num, Real.rpow_add hn', Real.rpow_one]
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hsum2 : Summable (fun n => ∫ v, ‖fn n v‖) := by
    have : (fun n => ∫ v, ‖fn n v‖) = fun n => ((ArithmeticFunction.sigma 0 n : ℝ) *
        (n : ℝ) ^ (-(5/2) : ℝ)) * ∫ v, ‖φ v‖ := by
      funext n; simp_rw [hnorm n]; exact integral_const_mul _ _
    rw [this]; exact hsumm.mul_right _
  have hswap : ∫ v, ∑' n, fn n v = ∑' n, ∫ v, fn n v :=
    (integral_tsum_of_summable_integral_norm hfi hsum2).symm
  -- the scalar
  have hsc : (1 / (2 * π : ℂ)) * (Real.sqrt π : ℂ) = ((1 / (2 * Real.sqrt π) : ℝ) : ℂ) := by
    have hs0 : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hs0' : (Real.sqrt π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0
    have hsq : (π : ℂ) = (Real.sqrt π : ℂ) * (Real.sqrt π : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
    rw [hsq]; push_cast; field_simp
  -- each term
  have hterm : ∀ n : ℕ, (1 / (2 * π : ℂ)) * ∫ v, fn n v =
      (ArithmeticFunction.sigma 0 n : ℂ) * (n : ℂ) ^ (-s) * (Vfun (n / X) : ℂ) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hfn]
    · have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      obtain ⟨Lg, hL⟩ : ∃ Lg : ℝ, Lg = Real.log ((n : ℝ) / X) := ⟨_, rfl⟩
      have hLe : (Lg : ℂ) = (Real.log n : ℂ) - (Real.log X : ℂ) := by
        rw [hL, Real.log_div hnR hX.ne']; push_cast; ring
      have hfn' : ∀ v : ℝ, fn n v = ((ArithmeticFunction.sigma 0 n : ℂ) * (n : ℂ) ^ (-s)) *
          (Complex.exp ((((2:ℝ):ℂ) + v * I) ^ 2 - (((2:ℝ):ℂ) + v * I) * Lg) /
            (((2:ℝ):ℂ) + v * I)) := by
        intro v
        simp only [hfn, hφ]
        rw [hLe, neg_add, Complex.cpow_add _ _ hn0,
          Complex.cpow_def_of_ne_zero hn0 (-(((2:ℝ):ℂ) + v * I)),
          Complex.cpow_def_of_ne_zero hX0, ← Complex.natCast_log, ← Complex.ofReal_log hX.le]
        rw [show (((2:ℝ):ℂ) + v * I) ^ 2 - (((2:ℝ):ℂ) + v * I) *
            ((Real.log n : ℂ) - (Real.log X : ℂ)) =
            (Real.log n : ℂ) * (-(((2:ℝ):ℂ) + v * I)) +
              ((Real.log X : ℂ) * (((2:ℝ):ℂ) + v * I) + (((2:ℝ):ℂ) + v * I) ^ 2) by ring]
        rw [Complex.exp_add, Complex.exp_add]
        ring
      have hC : ∫ u in Set.Ioi (0:ℝ), Complex.exp (-((Lg + u : ℝ) : ℂ) ^ 2 / 4) =
          ((∫ u in Set.Ioi (0:ℝ), Real.exp (-(Lg + u) ^ 2 / 4) : ℝ) : ℂ) := by
        rw [← integral_complex_ofReal]
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        simp only
        push_cast
        try ring_nf
      calc (1 / (2 * π : ℂ)) * ∫ v, fn n v
          = (1 / (2 * π : ℂ)) * (((ArithmeticFunction.sigma 0 n : ℂ) * (n : ℂ) ^ (-s)) *
              ∫ v : ℝ, Complex.exp ((((2:ℝ):ℂ) + v * I) ^ 2 - (((2:ℝ):ℂ) + v * I) * Lg) /
                (((2:ℝ):ℂ) + v * I)) := by
            simp_rw [hfn']; rw [integral_const_mul]
        _ = (1 / (2 * π : ℂ)) * (((ArithmeticFunction.sigma 0 n : ℂ) * (n : ℂ) ^ (-s)) *
              ((Real.sqrt π : ℂ) * ∫ u : ℝ in Set.Ioi 0,
                Complex.exp (-((Lg + u : ℝ) : ℂ) ^ 2 / 4))) := by
            rw [mellin_pos (by norm_num : (0:ℝ) < 2) Lg]
        _ = ((ArithmeticFunction.sigma 0 n : ℂ) * (n : ℂ) ^ (-s)) *
              (((1 / (2 * π : ℂ)) * (Real.sqrt π : ℂ)) *
                ∫ u : ℝ in Set.Ioi 0, Complex.exp (-((Lg + u : ℝ) : ℂ) ^ 2 / 4)) := by ring
        _ = _ := by
            rw [hsc, hC, Vfun, ← hL]
            push_cast
            ring
  calc (1 / (2 * π : ℂ)) * ∫ v : ℝ, Ffun s X (((2:ℝ):ℂ) + v * I)
      = (1 / (2 * π : ℂ)) * ∫ v : ℝ, ∑' n, fn n v := by simp_rw [hpt]
    _ = (1 / (2 * π : ℂ)) * ∑' n, ∫ v : ℝ, fn n v := by rw [hswap]
    _ = ∑' n, (1 / (2 * π : ℂ)) * ∫ v : ℝ, fn n v := by rw [tsum_mul_left]
    _ = _ := tsum_congr hterm

/-- **B3 (right line).** -/
theorem B3_right_line (t : ℝ) {X : ℝ} (hX : 0 < X) :
    (1 / (2 * π : ℂ)) * ∫ v : ℝ, riemannZeta ((1/2 : ℂ) + t * I + (2 + v * I)) ^ 2 *
        (X : ℂ) ^ (2 + v * I) * Complex.exp ((2 + v * I) ^ 2) / (2 + v * I) =
      ∑' n : ℕ, (ArithmeticFunction.sigma 0 n : ℂ) * (n : ℂ) ^ (-((1/2 : ℂ) + t * I)) *
        (Vfun (n / X) : ℂ) := by
  have h := B3_aux t hX
  simpa only [Ffun, Complex.ofReal_ofNat] using h

end AFE


end AFEComponents


/- ===== Assembly of H1: pointwise smoothed AFE (B1 + B3 + B4) plus the mean square of
the sharp-minus-smooth difference (C1). ===== -/

namespace H1Asm

open Complex Filter Real Asymptotics MeasureTheory Set Topology

/-- The smoothed Dirichlet polynomial `D_V(t) = ∑ d(n) n^{-1/2-it} V(2πn/t)`. -/
noncomputable def DV (t : ℝ) : ℂ := ∑' n : ℕ, (C1.V (2 * π * n / t) : ℂ) * C1.a n t

lemma star_natCast_cpow (n : ℕ) (z : ℂ) : star ((n : ℂ) ^ z) = (n : ℂ) ^ (star z) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · by_cases hz : z = 0
    · simp [hz]
    · have hz' : star z ≠ 0 := by rwa [ne_eq, star_eq_zero]
      rw [Nat.cast_zero, Complex.zero_cpow hz, star_zero, Complex.zero_cpow hz']
  · have := C1.cpow_ofReal_pos_conj (r := (n : ℝ)) (by exact_mod_cast hn) z
    simpa using this

lemma rem_le {t : ℝ} (ht : 10 ≤ t) :
    ((t / (2 * π))⁻¹ ^ 2 + (t / (2 * π)) ^ 2 + 1) * Real.exp (-t ^ 2 / 4) ≤ 6 := by
  have hpi := Real.pi_gt_three
  have hpi4 := Real.pi_le_four
  have h2pi : 0 < 2 * π := by positivity
  set X := t / (2 * π) with hX
  have hX1 : 1 ≤ X := by rw [hX, le_div_iff₀ h2pi]; linarith
  have hXt : X ≤ t := by rw [hX]; exact div_le_self (by linarith) (by linarith)
  have hinv : X⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hX1)
  set e := Real.exp (-t ^ 2 / 4) with he
  have he0 : 0 < e := Real.exp_pos _
  have he1 : e ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hexp : Real.exp (t ^ 2 / 4) * e = 1 := by
    rw [he, ← Real.exp_add, show t ^ 2 / 4 + -t ^ 2 / 4 = 0 by ring, Real.exp_zero]
  have hadd := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (t ^ 2 / 4)) he0.le
  have hte : t ^ 2 * e ≤ 4 := by nlinarith
  have hX2 : X ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by linarith) hXt 2
  have h1 := mul_le_mul_of_nonneg_right hinv he0.le
  have h2 := mul_le_mul_of_nonneg_right hX2 he0.le
  have : (X⁻¹ ^ 2 + X ^ 2 + 1) * e = X⁻¹ ^ 2 * e + X ^ 2 * e + e := by ring
  linarith

lemma combine {z A2 Am R S c : ℂ} {r1 r2 : ℝ} (h1 : ‖c * (A2 - Am) - z‖ ≤ r1)
    (h3 : c * A2 = R) (h4 : ‖(-c) * Am - S‖ ≤ r2) : ‖z - R - S‖ ≤ r1 + r2 := by
  have : z - R - S = -(c * (A2 - Am) - z) + ((-c) * Am - S) := by rw [← h3]; ring
  rw [this]
  calc _ ≤ ‖-(c * (A2 - Am) - z)‖ + ‖(-c) * Am - S‖ := norm_add_le _ _
    _ ≤ r1 + r2 := by rw [norm_neg]; linarith

/-- **B6 (pointwise smoothed AFE).** -/
theorem B6 : ∃ C t₀ : ℝ, 10 ≤ t₀ ∧ ∀ t : ℝ, t₀ ≤ t →
    ‖riemannZeta (1 / 2 + I * t) ^ 2 - DV t - chi (1 / 2 + I * t) ^ 2 * star (DV t)‖ ≤ C := by
  have hgrowth : ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, -3 ≤ z.re → z.re ≤ 4 → 1 ≤ |z.im| →
      ‖riemannZeta z‖ ≤ C * |z.im| ^ 6 := by
    obtain ⟨C, hC, h⟩ := zeta_strip_bound
    exact ⟨C, hC, fun z h1 h2 h3 => (h z h1 h2 h3).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h3 (by norm_num)) hC.le)⟩
  obtain ⟨K, hK, hB1⟩ := AFE.B1_contour_shift hgrowth
  obtain ⟨C4, t4, hB4⟩ := dual_line
  refine ⟨K * 6 + C4, max t4 10, le_max_right _ _, fun t ht => ?_⟩
  have ht10 : 10 ≤ t := le_trans (le_max_right _ _) ht
  have ht4 : t4 ≤ t := le_trans (le_max_left _ _) ht
  have htp : 0 < t := by linarith
  have hX : 0 < t / (2 * π) := by positivity
  obtain ⟨-, -, h1⟩ := hB1 t ht10 (t / (2 * π)) hX
  have h3 := AFE.B3_right_line t hX
  obtain ⟨-, h4⟩ := hB4 t ht4
  have es : (1 / 2 + I * (t : ℂ)) = (1 / 2 : ℂ) + t * I := by ring
  have hv : ∀ n : ℕ, (n : ℝ) / (t / (2 * π)) = 2 * π * n / t := by
    intro n; field_simp
  have hR : ∀ n : ℕ, (ArithmeticFunction.sigma 0 n : ℂ) * (n : ℂ) ^ (-((1 / 2 : ℂ) + t * I)) *
      (AFE.Vfun (n / (t / (2 * π))) : ℂ) = (C1.V (2 * π * n / t) : ℂ) * C1.a n t := by
    intro n
    rw [hv n, show -((1 / 2 : ℂ) + t * I) = -(1 / 2 : ℂ) - I * t by ring]
    show _ = _ * (((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) * (n : ℂ) ^ (-(1/2 : ℂ) - I * t))
    rw [show AFE.Vfun (2 * π * n / t) = C1.V (2 * π * n / t) from rfl]
    push_cast; ring
  simp only [hR] at h3
  rw [es] at h4
  have hz : star (-(1 / 2 : ℂ) - I * t) = (1 / 2 : ℂ) + t * I - 1 := by
    apply Complex.ext <;> simp <;> norm_num
  have hS : ∀ n : ℕ, ((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) *
      (n : ℂ) ^ ((1 / 2 : ℂ) + t * I - 1) *
      (((1 / (2 * Real.sqrt π)) * ∫ u in Set.Ioi (0:ℝ),
          Real.exp (-(Real.log (n / (t / (2 * π))) + u) ^ 2 / 4) : ℝ) : ℂ) =
      star ((C1.V (2 * π * n / t) : ℂ) * C1.a n t) := by
    intro n
    rw [hv n, show ((1 / (2 * Real.sqrt π)) * ∫ u in Set.Ioi (0:ℝ),
          Real.exp (-(Real.log (2 * π * n / t) + u) ^ 2 / 4)) = C1.V (2 * π * n / t) from rfl]
    simp only [C1.a, star_mul', star_natCast_cpow, hz, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_natCast]
    ring
  simp only [hS] at h4
  rw [← tsum_star] at h4
  have h3' : (1 / (2 * π : ℂ)) * _ = DV t := h3
  have h4' : ‖-(1 / (2 * (π : ℂ))) * _ - chi ((1 / 2 : ℂ) + t * I) ^ 2 * star (DV t)‖ ≤ C4 := h4
  rw [es]
  refine (combine h1 h3' h4').trans ?_
  have := rem_le ht10
  have : K * ((t / (2 * π))⁻¹ ^ 2 + (t / (2 * π)) ^ 2 + 1) * Real.exp (-t ^ 2 / 4) ≤ K * 6 := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left this hK.le
  linarith

lemma chi_sq_eq (t : ℝ) : chi (1 / 2 + I * t) ^ 2 = C1.chi2 t := by
  rw [chi, C1.chi2, show (1 : ℂ) - (1 / 2 + I * t) = 1 / 2 - I * t by ring]

lemma ind_vanish {t : ℝ} (ht : 0 < t) (n : ℕ) (hn : n ∉ Finset.Icc 1 ⌊t / (2 * π)⌋₊) :
    ((if 2 * π * n / t ≤ 1 then 1 else 0 : ℝ) : ℂ) * C1.a n t = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp [C1.a_zero']
  have h2pi : 0 < 2 * π := by positivity
  have hgt : ⌊t / (2 * π)⌋₊ < n := by
    simp only [Finset.mem_Icc, not_and_or, not_le] at hn
    rcases hn with h | h
    · omega
    · exact h
  have hlt : t / (2 * π) < (n : ℝ) :=
    lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast hgt)
  have : ¬ (2 * π * n / t ≤ 1) := by
    rw [not_le, lt_div_iff₀ ht, one_mul]
    rw [div_lt_iff₀ h2pi] at hlt; linarith
  rw [if_neg this]; simp

lemma sharp_eq {t : ℝ} (ht : 0 < t) :
    C1.dirPoly t = ∑' n : ℕ, ((if 2 * π * n / t ≤ 1 then 1 else 0 : ℝ) : ℂ) * C1.a n t := by
  have h2pi : 0 < 2 * π := by positivity
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌊t / (2 * π)⌋₊) (fun n hn => ind_vanish ht n hn)]
  unfold C1.dirPoly
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn2 : n ≤ ⌊t / (2 * π)⌋₊ := (Finset.mem_Icc.mp hn).2
  have hle : (n : ℝ) ≤ t / (2 * π) := (Nat.le_floor_iff (div_nonneg ht.le h2pi.le)).mp hn2
  have : 2 * π * n / t ≤ 1 := by
    rw [div_le_iff₀ ht, one_mul]; rw [le_div_iff₀ h2pi] at hle; linarith
  rw [if_pos this]
  simp only [Complex.ofReal_one, one_mul]
  rfl

lemma DV_eq {t : ℝ} (ht : 0 < t) : DV t = C1.dirPoly t - C1.E t := by
  have hs1 : Summable (fun n : ℕ => ((if 2 * π * n / t ≤ 1 then 1 else 0 : ℝ) : ℂ) * C1.a n t) :=
    summable_of_ne_finset_zero (s := Finset.Icc 1 ⌊t / (2 * π)⌋₊) (fun n hn => ind_vanish ht n hn)
  have hE := C1.E_summable ht
  rw [sharp_eq ht, C1.E, ← hs1.tsum_sub hE, DV]
  refine tsum_congr fun n => ?_
  rw [C1.W, Complex.ofReal_sub]; ring

/-- Pointwise: `‖ζ² - M‖² ≤ 2C² + 8‖E‖²` for large `t`. -/
theorem pointwise : ∃ C t₁ : ℝ, 2 * π ≤ t₁ ∧ ∀ t : ℝ, t₁ ≤ t →
    ‖riemannZeta (1 / 2 + I * t) ^ 2 - C1.modelM t‖ ^ 2 ≤ 2 * C ^ 2 + 8 * ‖C1.E t‖ ^ 2 := by
  obtain ⟨C, t₀, ht₀, hB⟩ := B6
  have hpi4 := Real.pi_le_four
  refine ⟨C, max t₀ (2 * π), le_max_right _ _, fun t ht => ?_⟩
  have htt : t₀ ≤ t := le_trans (le_max_left _ _) ht
  have htp : 0 < t := by linarith
  have hb := hB t htt
  have hC : 0 ≤ C := le_trans (norm_nonneg _) hb
  rw [chi_sq_eq, DV_eq htp] at hb
  have hM : riemannZeta (1 / 2 + I * t) ^ 2 - C1.modelM t =
      (riemannZeta (1 / 2 + I * t) ^ 2 - (C1.dirPoly t - C1.E t) -
        C1.chi2 t * star (C1.dirPoly t - C1.E t)) - C1.E t - C1.chi2 t * star (C1.E t) := by
    unfold C1.modelM; rw [star_sub]; ring
  have hn : ‖riemannZeta (1 / 2 + I * t) ^ 2 - C1.modelM t‖ ≤ C + 2 * ‖C1.E t‖ := by
    rw [hM]
    calc _ ≤ ‖riemannZeta (1 / 2 + I * t) ^ 2 - (C1.dirPoly t - C1.E t) -
          C1.chi2 t * star (C1.dirPoly t - C1.E t) - C1.E t‖ + ‖C1.chi2 t * star (C1.E t)‖ :=
          norm_sub_le _ _
      _ ≤ (‖riemannZeta (1 / 2 + I * t) ^ 2 - (C1.dirPoly t - C1.E t) -
          C1.chi2 t * star (C1.dirPoly t - C1.E t)‖ + ‖C1.E t‖) + ‖C1.chi2 t * star (C1.E t)‖ := by
          gcongr; exact norm_sub_le _ _
      _ ≤ C + 2 * ‖C1.E t‖ := by
          rw [norm_mul, C1.norm_chi2, norm_star]; linarith
  have h0 := norm_nonneg (riemannZeta (1 / 2 + I * t) ^ 2 - C1.modelM t)
  have hE0 := norm_nonneg (C1.E t)
  nlinarith [sq_nonneg (C - 2 * ‖C1.E t‖)]

lemma continuous_zeta_sq : Continuous (fun t : ℝ => riemannZeta (1 / 2 + I * t) ^ 2) := by
  refine Continuous.pow ?_ 2
  rw [continuous_iff_continuousAt]
  intro t
  have hne : (1 / 2 + I * t : ℂ) ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this
  exact ContinuousAt.comp (g := riemannZeta) (differentiableAt_riemannZeta hne).continuousAt
    (by fun_prop)

lemma intInt_modelM {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun t : ℝ => ‖C1.modelM t‖ ^ 2) volume 0 T := by
  have h1 := (C1.intervalIntegrable_norm_sq_dirPoly le_rfl hT).const_mul 2
  have h2 := (C1.intervalIntegrable_cross le_rfl hT).const_mul 2
  have := h1.add h2
  refine this.congr_ae (Eventually.of_forall fun t => ?_)
  simp only [Pi.add_apply]
  rw [C1.norm_sq_modelM]

lemma intInt_err {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun t : ℝ => ‖riemannZeta (1 / 2 + I * t) ^ 2 - C1.modelM t‖ ^ 2)
      volume 0 T := by
  have hZ : IntervalIntegrable (fun t : ℝ => 2 * ‖riemannZeta (1 / 2 + I * t) ^ 2‖ ^ 2 +
      2 * ‖C1.modelM t‖ ^ 2) volume 0 T :=
    (((continuous_zeta_sq.norm.pow 2).const_mul 2).intervalIntegrable 0 T).add
      ((intInt_modelM hT).const_mul 2)
  rw [intervalIntegrable_iff] at hZ ⊢
  have hD := (C1.intervalIntegrable_dirPoly le_rfl hT)
  rw [intervalIntegrable_iff] at hD
  have hDm := hD.aestronglyMeasurable
  have hMm : AEStronglyMeasurable C1.modelM (volume.restrict (Set.uIoc 0 T)) := by
    unfold C1.modelM
    exact hDm.add (C1.continuous_chi2.aestronglyMeasurable.mul
      (continuous_star.comp_aestronglyMeasurable hDm))
  refine hZ.mono' ((continuous_zeta_sq.aestronglyMeasurable.sub hMm).norm.pow 2)
    (Eventually.of_forall fun t => ?_)
  simp only [Real.norm_eq_abs, abs_pow, abs_norm]
  have := norm_sub_le (riemannZeta (1 / 2 + I * t) ^ 2) (C1.modelM t)
  nlinarith [norm_nonneg (riemannZeta (1 / 2 + I * t) ^ 2 - C1.modelM t),
    sq_nonneg (‖riemannZeta (1 / 2 + I * t) ^ 2‖ - ‖C1.modelM t‖),
    norm_nonneg (riemannZeta (1 / 2 + I * t) ^ 2), norm_nonneg (C1.modelM t)]

theorem H1_main :
    (∀ T : ℝ, 0 ≤ T → IntervalIntegrable (fun t : ℝ => ‖C1.modelM t‖ ^ 2) volume 0 T) ∧
    (∀ T : ℝ, 0 ≤ T →
      IntervalIntegrable (fun t : ℝ => ‖riemannZeta (1 / 2 + I * t) ^ 2 - C1.modelM t‖ ^ 2)
        volume 0 T) ∧
    (fun T : ℝ => ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + I * t) ^ 2 - C1.modelM t‖ ^ 2)
      =o[atTop] fun T : ℝ => T * Real.log T ^ 4 := by
  refine ⟨fun T hT => intInt_modelM hT, fun T hT => intInt_err hT, ?_⟩
  obtain ⟨C, t₁, ht₁, hpt⟩ := pointwise
  obtain ⟨hEint, hEo⟩ := C1.C1_meanSquare
  have h2pi : 0 < 2 * π := by positivity
  have ht₁0 : 0 ≤ t₁ := by linarith
  set g : ℝ → ℝ := fun t => ‖riemannZeta (1 / 2 + I * t) ^ 2 - C1.modelM t‖ ^ 2 with hg
  set G : ℝ → ℝ := fun T => ∫ t in (2 * π)..T, ‖C1.E t‖ ^ 2 with hG
  set A : ℝ := ∫ t in (0:ℝ)..t₁, g t with hA
  -- the main estimate
  have key : ∀ T : ℝ, t₁ ≤ T → ∫ t in (0:ℝ)..T, g t ≤ A + 2 * C ^ 2 * T + 8 * G T := by
    intro T hT
    have hT0 : 0 ≤ T := le_trans ht₁0 hT
    have hgi : IntervalIntegrable g volume 0 T := intInt_err hT0
    have hg1 : IntervalIntegrable g volume 0 t₁ :=
      hgi.mono_set (Set.uIcc_subset_uIcc (Set.left_mem_uIcc) (Set.mem_uIcc.2 (Or.inl ⟨ht₁0, hT⟩)))
    have hg2 : IntervalIntegrable g volume t₁ T :=
      hgi.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc.2 (Or.inl ⟨ht₁0, hT⟩)) Set.right_mem_uIcc)
    have hEi : IntervalIntegrable (fun t => ‖C1.E t‖ ^ 2) volume (2 * π) T :=
      hEint T (le_trans ht₁ hT)
    have hE1 : IntervalIntegrable (fun t => ‖C1.E t‖ ^ 2) volume (2 * π) t₁ :=
      hEi.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
        (Set.mem_uIcc.2 (Or.inl ⟨ht₁, hT⟩)))
    have hE2 : IntervalIntegrable (fun t => ‖C1.E t‖ ^ 2) volume t₁ T :=
      hEi.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc.2 (Or.inl ⟨ht₁, hT⟩)) Set.right_mem_uIcc)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hg1 hg2
    have hEsplit := intervalIntegral.integral_add_adjacent_intervals hE1 hE2
    have hEnn : 0 ≤ ∫ t in (2 * π)..t₁, ‖C1.E t‖ ^ 2 :=
      intervalIntegral.integral_nonneg ht₁ (fun t _ => sq_nonneg _)
    have hmono : ∫ t in t₁..T, g t ≤ ∫ t in t₁..T, (2 * C ^ 2 + 8 * ‖C1.E t‖ ^ 2) :=
      intervalIntegral.integral_mono_on hT hg2 (intervalIntegrable_const.add (hE2.const_mul 8))
        (fun t ht => hpt t ht.1)
    have hval : ∫ t in t₁..T, (2 * C ^ 2 + 8 * ‖C1.E t‖ ^ 2) =
        (T - t₁) * (2 * C ^ 2) + 8 * ∫ t in t₁..T, ‖C1.E t‖ ^ 2 := by
      rw [intervalIntegral.integral_add intervalIntegrable_const (hE2.const_mul 8),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
    have hGT : G T = (∫ t in (2 * π)..t₁, ‖C1.E t‖ ^ 2) + ∫ t in t₁..T, ‖C1.E t‖ ^ 2 :=
      hEsplit.symm
    rw [← hsplit]
    nlinarith [sq_nonneg C]
  have hlog4 : Tendsto (fun T : ℝ => Real.log T ^ 4) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (4:ℕ) ≠ 0)).comp Real.tendsto_log_atTop
  rw [isLittleO_iff]
  intro c hc
  have hGc := (isLittleO_iff.1 hEo) (c := c / 16) (by positivity)
  set B : ℝ := |A| + 2 * C ^ 2 with hB
  have hB0 : 0 ≤ B := by positivity
  have hL := hlog4.eventually_ge_atTop (2 * B / c)
  filter_upwards [hGc, hL, eventually_ge_atTop (max t₁ 1)] with T hGT hLT hT
  have hT1 : t₁ ≤ T := le_trans (le_max_left _ _) hT
  have hT1' : 1 ≤ T := le_trans (le_max_right _ _) hT
  have hT0 : 0 ≤ T := by linarith
  have hk := key T hT1
  have hnn : 0 ≤ ∫ t in (0:ℝ)..T, g t := intervalIntegral.integral_nonneg hT0 (fun t _ => sq_nonneg _)
  have hlog0 : 0 ≤ Real.log T ^ 4 := by positivity
  show ‖∫ t in (0:ℝ)..T, g t‖ ≤ c * ‖T * Real.log T ^ 4‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn, abs_of_nonneg (mul_nonneg hT0 hlog0)]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hT0 hlog0)] at hGT
  have hGle : G T ≤ c / 16 * (T * Real.log T ^ 4) := le_trans (le_abs_self _) hGT
  have hAB : A + 2 * C ^ 2 * T ≤ B * T := by
    have : A ≤ |A| * T := le_trans (le_abs_self A) (le_mul_of_one_le_right (abs_nonneg A) hT1')
    rw [hB]; nlinarith
  have hBc : 2 * B ≤ c * Real.log T ^ 4 := by
    rw [div_le_iff₀ hc] at hLT; linarith
  have hBT : B * T ≤ c / 2 * (T * Real.log T ^ 4) := by nlinarith
  nlinarith

end H1Asm

theorem OMA.solution : OMA.R_DensityHypothesis_guth_maynard_zero_density_R1_H3_R1_H2_R1.H1 := H1Asm.H1_main
