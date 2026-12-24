import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R1_H3_R1_H4_R1
import Mathlib

-- Step DensityHypothesis.guth_maynard_zero_density.R1.H3.R1.H4.R1.H2:
-- Discrete mean value theorem for Dirichlet polynomials.
-- Credit: @wholien

namespace OMA.Proof_GuthMaynard_H2

open Finset Real Complex intervalIntegral

private lemma sum_inv_sq_le_sub (K : ℕ) (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 - 1 / (K : ℝ) := by
  induction K with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk
      norm_num
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      have hih := ih hk1
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : k + 1 ∉ Finset.Icc 1 k := by
        simp only [Finset.mem_Icc]
        omega
      rw [hIcc, Finset.sum_insert hnotmem]
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      have hstep : (1 : ℝ) / (((k + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
        push_cast
        rw [div_sub_div _ _ hkpos.ne' (by positivity)]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith

private lemma sum_inv_sq_le_two (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 := by
  rcases eq_or_ne K 0 with rfl | hK
  · simp
  · have hK1 : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr hK
    have h := sum_inv_sq_le_sub K hK1
    have hpos : (0 : ℝ) < 1 / (K : ℝ) := by positivity
    linarith

private lemma sum_inv_sub_sq_le_four (N m : ℕ) :
    ∑ n ∈ (Finset.Icc 1 N).erase m, (1 : ℝ) / (((m : ℝ) - (n : ℝ)) ^ 2) ≤ 4 := by
  set S := (Finset.Icc 1 N).erase m
  have hsplit :
      ∑ n ∈ S, (1 : ℝ) / (((m : ℝ) - (n : ℝ)) ^ 2) =
        (∑ n ∈ S.filter (· < m), (1 : ℝ) / (((m : ℝ) - (n : ℝ)) ^ 2)) +
        (∑ n ∈ S.filter (fun n => ¬ n < m), (1 : ℝ) / (((m : ℝ) - (n : ℝ)) ^ 2)) := by
    rw [Finset.sum_filter_add_sum_filter_not]
  rw [hsplit]
  have h1 : ∑ n ∈ S.filter (· < m), (1 : ℝ) / (((m : ℝ) - (n : ℝ)) ^ 2) ≤ 2 := by
    have heq :
        ∑ n ∈ S.filter (· < m), (1 : ℝ) / (((m : ℝ) - (n : ℝ)) ^ 2) =
          ∑ k ∈ (S.filter (· < m)).image (fun n => m - n), (1 : ℝ) / ((k : ℝ) ^ 2) := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun n hn => ?_
        have hlt : n < m := (Finset.mem_filter.mp hn).2
        rw [Nat.cast_sub hlt.le]
      · intro a ha b hb hab
        dsimp only at hab
        have ha' : a < m := (Finset.mem_filter.mp ha).2
        have hb' : b < m := (Finset.mem_filter.mp hb).2
        omega
    rw [heq]
    have hsub : (S.filter (· < m)).image (fun n => m - n) ⊆ Finset.Icc 1 m := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩
      have hlt : n < m := (Finset.mem_filter.mp hn).2
      rw [Finset.mem_Icc]
      omega
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
      (sum_inv_sq_le_two m)
  have h2 : ∑ n ∈ S.filter (fun n => ¬ n < m), (1 : ℝ) / (((m : ℝ) - (n : ℝ)) ^ 2) ≤ 2 := by
    have heq :
        ∑ n ∈ S.filter (fun n => ¬ n < m), (1 : ℝ) / (((m : ℝ) - (n : ℝ)) ^ 2) =
          ∑ k ∈ (S.filter (fun n => ¬ n < m)).image (fun n => n - m), (1 : ℝ) / ((k : ℝ) ^ 2) := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun n hn => ?_
        have hne : n ≠ m := (Finset.mem_erase.mp (Finset.mem_filter.mp hn).1).1
        have hge : ¬ n < m := (Finset.mem_filter.mp hn).2
        have hlt : m < n := by omega
        rw [Nat.cast_sub hlt.le]
        have hsq : ((m : ℝ) - (n : ℝ)) ^ 2 = ((n : ℝ) - (m : ℝ)) ^ 2 := by ring
        rw [hsq]
      · intro a ha b hb hab
        dsimp only at hab
        have ha1 : a ≠ m := (Finset.mem_erase.mp (Finset.mem_filter.mp ha).1).1
        have ha2 : ¬ a < m := (Finset.mem_filter.mp ha).2
        have hb1 : b ≠ m := (Finset.mem_erase.mp (Finset.mem_filter.mp hb).1).1
        have hb2 : ¬ b < m := (Finset.mem_filter.mp hb).2
        omega
    rw [heq]
    have hsub : (S.filter (fun n => ¬ n < m)).image (fun n => n - m) ⊆ Finset.Icc 1 N := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩
      have hmem : n ∈ S := (Finset.mem_filter.mp hn).1
      have hne : n ≠ m := (Finset.mem_erase.mp hmem).1
      have hleN : n ≤ N := (Finset.mem_Icc.mp (Finset.mem_erase.mp hmem).2).2
      have hge : ¬ n < m := (Finset.mem_filter.mp hn).2
      rw [Finset.mem_Icc]
      omega
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
      (sum_inv_sq_le_two N)
  linarith

private lemma abs_log_sub_ge_aux {N m n : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N)
    (hn1 : 1 ≤ n) (hnm : n ≤ m) :
    ((m : ℝ) - (n : ℝ)) / (N : ℝ) ≤ Real.log (m : ℝ) - Real.log (n : ℝ) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (hm1.trans hmN)
  have hmleN : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmN
  have hnlem : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
  have hlog : Real.log ((n : ℝ) / (m : ℝ)) ≤ (n : ℝ) / (m : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hnpos hmpos)
  rw [Real.log_div hnpos.ne' hmpos.ne'] at hlog
  have h1 : ((m : ℝ) - (n : ℝ)) / (m : ℝ) ≤ Real.log (m : ℝ) - Real.log (n : ℝ) := by
    have : ((m : ℝ) - (n : ℝ)) / (m : ℝ) = 1 - (n : ℝ) / (m : ℝ) := by
      field_simp [hmpos.ne']
    linarith
  have h2 : ((m : ℝ) - (n : ℝ)) / (N : ℝ) ≤ ((m : ℝ) - (n : ℝ)) / (m : ℝ) := by
    exact div_le_div_of_nonneg_left (by linarith) hmpos hmleN
  exact h2.trans h1

private lemma abs_log_sub_ge {N m n : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N)
    (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    |(m : ℝ) - (n : ℝ)| / (N : ℝ) ≤ |Real.log (m : ℝ) - Real.log (n : ℝ)| := by
  rcases le_total n m with hnm | hmn
  · have h1 : 0 ≤ (m : ℝ) - (n : ℝ) := by
      have : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
      linarith
    rw [abs_of_nonneg h1]
    exact (abs_log_sub_ge_aux hm1 hmN hn1 hnm).trans (le_abs_self _)
  · have h1 : 0 ≤ (n : ℝ) - (m : ℝ) := by
      have : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
      linarith
    rw [abs_sub_comm (m : ℝ) (n : ℝ), abs_of_nonneg h1, abs_sub_comm (Real.log (m : ℝ))]
    exact (abs_log_sub_ge_aux hn1 hnN hm1 hmn).trans (le_abs_self _)

private lemma integral_triangle_sin (L ξ : ℝ) :
    ∫ u in (-L)..L, (1 - |u| / L) * Real.sin (ξ * u) = 0 := by
  have hcont : Continuous (fun u : ℝ => (1 - |u| / L) * Real.sin (ξ * u)) := by
    fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-L) 0) (hcont.intervalIntegrable 0 L)]
  have hneg :
      ∫ u in (-L)..(0 : ℝ), (1 - |u| / L) * Real.sin (ξ * u) =
        -(∫ u in (0 : ℝ)..L, (1 - |u| / L) * Real.sin (ξ * u)) := by
    have hsub := intervalIntegral.integral_comp_neg
      (f := fun u : ℝ => (1 - |u| / L) * Real.sin (ξ * u)) (a := (0 : ℝ)) (b := L)
    simp only [neg_zero] at hsub
    rw [← hsub, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [abs_neg, mul_neg, Real.sin_neg, mul_neg]
  linarith

private lemma integral_triangle_cos_eq (L ξ : ℝ) (hL : 0 < L) :
    ∫ u in (-L)..L, (1 - |u| / L) * Real.cos (ξ * u) =
      2 * ∫ u in (0 : ℝ)..L, (1 - u / L) * Real.cos (ξ * u) := by
  have hcont : Continuous (fun u : ℝ => (1 - |u| / L) * Real.cos (ξ * u)) := by
    fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-L) 0) (hcont.intervalIntegrable 0 L)]
  have hneg :
      ∫ u in (-L)..(0 : ℝ), (1 - |u| / L) * Real.cos (ξ * u) =
        ∫ u in (0 : ℝ)..L, (1 - |u| / L) * Real.cos (ξ * u) := by
    have hsub := intervalIntegral.integral_comp_neg
      (f := fun u : ℝ => (1 - |u| / L) * Real.cos (ξ * u)) (a := (0 : ℝ)) (b := L)
    simp only [neg_zero] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [abs_neg, mul_neg, Real.cos_neg]
  have hpos :
      ∫ u in (0 : ℝ)..L, (1 - |u| / L) * Real.cos (ξ * u) =
        ∫ u in (0 : ℝ)..L, (1 - u / L) * Real.cos (ξ * u) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le hL.le] at hu
    rw [abs_of_nonneg hu.1]
  linarith

private lemma integral_triangle_cos_zero (L : ℝ) (hL : 0 < L) :
    ∫ u in (-L)..L, (1 - |u| / L) * Real.cos (0 * u) = L := by
  rw [integral_triangle_cos_eq L 0 hL]
  have hF : ∀ u ∈ Set.uIcc (0 : ℝ) L,
      HasDerivAt (fun x : ℝ => x - x ^ 2 / (2 * L)) ((1 - u / L) * Real.cos (0 * u)) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ => x) 1 u := hasDerivAt_id u
    have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / (2 * L)) (2 * u ^ (2 - 1) / (2 * L)) u :=
      (hasDerivAt_pow 2 u).div_const (2 * L)
    refine (h1.fun_sub h2).congr_deriv ?_
    simp only [zero_mul, Real.cos_zero, mul_one]
    have hpow : u ^ (2 - 1) = u := by norm_num
    rw [hpow]
    field_simp [hL.ne']
  have hint : IntervalIntegrable (fun u : ℝ => (1 - u / L) * Real.cos (0 * u))
      MeasureTheory.volume 0 L := (by fun_prop : Continuous _).intervalIntegrable 0 L
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  field_simp [hL.ne']
  ring

private lemma integral_triangle_cos_ne (L ξ : ℝ) (hL : 0 < L) (hξ : ξ ≠ 0) :
    ∫ u in (-L)..L, (1 - |u| / L) * Real.cos (ξ * u) =
      2 * (1 - Real.cos (ξ * L)) / (L * ξ ^ 2) := by
  rw [integral_triangle_cos_eq L ξ hL]
  let F : ℝ → ℝ := fun u =>
    (1 - u / L) * (Real.sin (ξ * u) / ξ) - Real.cos (ξ * u) / (L * ξ ^ 2)
  have hF : ∀ u ∈ Set.uIcc (0 : ℝ) L,
      HasDerivAt F ((1 - u / L) * Real.cos (ξ * u)) u := by
    intro u _
    have hlin : HasDerivAt (fun x : ℝ => 1 - x / L) (0 - 1 / L) u :=
      (hasDerivAt_const u (1 : ℝ)).fun_sub ((hasDerivAt_id u).div_const L)
    have hmul : HasDerivAt (fun x : ℝ => ξ * x) (ξ * 1) u :=
      (hasDerivAt_id u).const_mul ξ
    have hsin : HasDerivAt (fun x : ℝ => Real.sin (ξ * x) / ξ)
        (Real.cos (ξ * u) * (ξ * 1) / ξ) u :=
      (hmul.sin).div_const ξ
    have hcos : HasDerivAt (fun x : ℝ => Real.cos (ξ * x) / (L * ξ ^ 2))
        (-Real.sin (ξ * u) * (ξ * 1) / (L * ξ ^ 2)) u :=
      (hmul.cos).div_const (L * ξ ^ 2)
    refine ((hlin.fun_mul hsin).fun_sub hcos).congr_deriv ?_
    field_simp [hL.ne', hξ]
    ring
  have hint : IntervalIntegrable (fun u : ℝ => (1 - u / L) * Real.cos (ξ * u))
      MeasureTheory.volume 0 L := (by fun_prop : Continuous _).intervalIntegrable 0 L
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  dsimp only [F]
  rw [div_self hL.ne', sub_self, zero_mul, zero_sub, mul_zero, Real.sin_zero, Real.cos_zero]
  field_simp [hL.ne', hξ]
  ring

private lemma abs_integral_triangle_cos_le (L ξ : ℝ) (hL : 0 < L) (hξ : ξ ≠ 0) :
    |∫ u in (-L)..L, (1 - |u| / L) * Real.cos (ξ * u)| ≤ 4 / (L * ξ ^ 2) := by
  rw [integral_triangle_cos_ne L ξ hL hξ]
  have hden : 0 < L * ξ ^ 2 := mul_pos hL (sq_pos_of_ne_zero hξ)
  have hcos_lo : -1 ≤ Real.cos (ξ * L) := Real.neg_one_le_cos _
  have hcos_hi : Real.cos (ξ * L) ≤ 1 := Real.cos_le_one _
  have hnum_nn : 0 ≤ 2 * (1 - Real.cos (ξ * L)) := by linarith
  rw [abs_of_nonneg (div_nonneg hnum_nn hden.le)]
  exact div_le_div_of_nonneg_right (by linarith) hden.le

private lemma cpow_neg_I_mul_eq_exp {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    (n : ℂ) ^ (-(Complex.I * (x : ℂ))) =
      Complex.exp (-(Complex.I * ((x * Real.log (n : ℝ) : ℝ) : ℂ))) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hnpos.ne'
  rw [Complex.cpow_def_of_ne_zero hnC]
  congr 1
  have hlog : Complex.log (n : ℂ) = ((Real.log (n : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log hnpos.le]
  rw [hlog]
  push_cast
  ring

private lemma norm_cpow_neg_I_mul {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    ‖(n : ℂ) ^ (-(Complex.I * (x : ℂ)))‖ = 1 := by
  rw [cpow_neg_I_mul_eq_exp hn x]
  have h : -(Complex.I * ((x * Real.log (n : ℝ) : ℝ) : ℂ)) =
      ((-(x * Real.log (n : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma re_mul_exp_neg_I (z : ℂ) (θ : ℝ) :
    (z * Complex.exp (-(Complex.I * (θ : ℂ)))).re =
      z.re * Real.cos θ + z.im * Real.sin θ := by
  have h : -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_mul_I]
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re,
    Complex.sin_ofReal_im, Real.cos_neg, Real.sin_neg]
  ring

private lemma norm_sq_dirichlet_eq_double_sum (N : ℕ) (a : ℕ → ℂ) (u : ℝ) :
    ‖∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-(Complex.I * (u : ℂ)))‖ ^ 2 =
      ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        ((a m * starRingEnd ℂ (a n)).re * Real.cos ((Real.log (m : ℝ) - Real.log (n : ℝ)) * u) +
         (a m * starRingEnd ℂ (a n)).im * Real.sin ((Real.log (m : ℝ) - Real.log (n : ℝ)) * u)) := by
  set S : ℂ := ∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-(Complex.I * (u : ℂ)))
  have hnorm : ‖S‖ ^ 2 = (S * starRingEnd ℂ S).re := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hnorm]
  dsimp only [S]
  rw [map_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => ?_
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  rw [map_mul, cpow_neg_I_mul_eq_exp hm1 u, cpow_neg_I_mul_eq_exp hn1 u]
  rw [← Complex.exp_conj]
  have hconj :
      (starRingEnd ℂ) (-(Complex.I * ((u * Real.log (n : ℝ) : ℝ) : ℂ))) =
        Complex.I * ((u * Real.log (n : ℝ) : ℝ) : ℂ) := by
    simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_neg]
  rw [hconj]
  have hprod :
      a m * Complex.exp (-(Complex.I * ((u * Real.log (m : ℝ) : ℝ) : ℂ))) *
          ((starRingEnd ℂ) (a n) * Complex.exp (Complex.I * ((u * Real.log (n : ℝ) : ℝ) : ℂ))) =
        (a m * (starRingEnd ℂ) (a n)) *
          Complex.exp (-(Complex.I * ((((Real.log (m : ℝ) - Real.log (n : ℝ)) * u : ℝ) : ℂ)))) := by
    have hexp :
        Complex.exp (-(Complex.I * ((u * Real.log (m : ℝ) : ℝ) : ℂ))) *
            Complex.exp (Complex.I * ((u * Real.log (n : ℝ) : ℝ) : ℂ)) =
          Complex.exp (-(Complex.I * ((((Real.log (m : ℝ) - Real.log (n : ℝ)) * u : ℝ) : ℂ)))) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc
      a m * Complex.exp (-(Complex.I * ((u * Real.log (m : ℝ) : ℝ) : ℂ))) *
          ((starRingEnd ℂ) (a n) * Complex.exp (Complex.I * ((u * Real.log (n : ℝ) : ℝ) : ℂ)))
        = (a m * (starRingEnd ℂ) (a n)) *
            (Complex.exp (-(Complex.I * ((u * Real.log (m : ℝ) : ℝ) : ℂ))) *
              Complex.exp (Complex.I * ((u * Real.log (n : ℝ) : ℝ) : ℂ))) := by ring
      _ = (a m * (starRingEnd ℂ) (a n)) *
            Complex.exp (-(Complex.I * ((((Real.log (m : ℝ) - Real.log (n : ℝ)) * u : ℝ) : ℂ)))) := by
          rw [hexp]
  rw [hprod, re_mul_exp_neg_I]

private lemma continuous_dirichlet (N : ℕ) (a : ℕ → ℂ) :
    Continuous (fun t : ℝ => ∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))) := by
  refine continuous_finsetSum _ fun n hn => ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have heq :
      (fun t : ℝ => a n * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))) =
        fun t : ℝ => a n * Complex.exp (-(Complex.I * ((t * Real.log (n : ℝ) : ℝ) : ℂ))) := by
    funext t
    rw [cpow_neg_I_mul_eq_exp hn1 t]
  rw [heq]
  fun_prop

private lemma continuous_mvt_centered (N : ℕ) (a : ℕ → ℂ) (M : ℝ) (hM : 0 < M) :
    ∫ u in (-M / 2)..(M / 2),
        ‖∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-(Complex.I * (u : ℂ)))‖ ^ 2 ≤
      34 * (M + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  by_cases hN0 : N = 0
  · subst hN0
    simp
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN0
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  set L : ℝ := M + (N : ℝ)
  have hL : 0 < L := by positivity
  let S : ℝ → ℝ := fun u => ‖∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-(Complex.I * (u : ℂ)))‖ ^ 2
  have hScont : Continuous S := (continuous_dirichlet N a).norm.pow 2
  have hwScont : Continuous (fun u : ℝ => (1 - |u| / L) * S u) := by
    have : Continuous (fun u : ℝ => 1 - |u| / L) := by fun_prop
    exact this.mul hScont
  have hhalf_le : (1 / 2 : ℝ) * (∫ u in (-M / 2)..(M / 2), S u) ≤
      ∫ u in (-L)..L, (1 - |u| / L) * S u := by
    have h1 :
        (1 / 2 : ℝ) * (∫ u in (-M / 2)..(M / 2), S u) ≤
          ∫ u in (-M / 2)..(M / 2), (1 - |u| / L) * S u := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by linarith)
        ((hScont.const_mul (1 / 2 : ℝ)).intervalIntegrable _ _)
        (hwScont.intervalIntegrable _ _) fun u hu => ?_
      have habs : |u| ≤ M / 2 := abs_le.mpr ⟨by linarith [hu.1], hu.2⟩
      have hdiv : |u| / L ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hL (by norm_num : (0 : ℝ) < 2)]
        linarith
      have hSn : 0 ≤ S u := sq_nonneg _
      nlinarith
    have h2 :
        ∫ u in (-M / 2)..(M / 2), (1 - |u| / L) * S u ≤
          ∫ u in (-L)..L, (1 - |u| / L) * S u := by
      have hleft : 0 ≤ ∫ u in (-L)..(-M / 2), (1 - |u| / L) * S u := by
        refine intervalIntegral.integral_nonneg (by linarith) fun u hu => ?_
        have habs : |u| ≤ L := abs_le.mpr ⟨hu.1, by linarith [hu.2]⟩
        have hw : 0 ≤ 1 - |u| / L := by
          rw [sub_nonneg, div_le_one hL]
          exact habs
        exact mul_nonneg hw (sq_nonneg _)
      have hright : 0 ≤ ∫ u in (M / 2)..L, (1 - |u| / L) * S u := by
        refine intervalIntegral.integral_nonneg (by linarith) fun u hu => ?_
        have habs : |u| ≤ L := abs_le.mpr ⟨by linarith [hu.1], hu.2⟩
        have hw : 0 ≤ 1 - |u| / L := by
          rw [sub_nonneg, div_le_one hL]
          exact habs
        exact mul_nonneg hw (sq_nonneg _)
      have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
        (hwScont.intervalIntegrable (μ := MeasureTheory.volume) (-L) (-M / 2))
        (hwScont.intervalIntegrable (μ := MeasureTheory.volume) (-M / 2) (M / 2))
      have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
        (hwScont.intervalIntegrable (μ := MeasureTheory.volume) (-L) (M / 2))
        (hwScont.intervalIntegrable (μ := MeasureTheory.volume) (M / 2) L)
      linarith
    exact h1.trans h2
  have hexpand :
      ∫ u in (-L)..L, (1 - |u| / L) * S u =
        ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          (a m * starRingEnd ℂ (a n)).re *
            (∫ u in (-L)..L, (1 - |u| / L) * Real.cos ((Real.log (m : ℝ) - Real.log (n : ℝ)) * u)) := by
    have hfun :
        (fun u : ℝ => (1 - |u| / L) * S u) =
          fun u : ℝ => ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
            ((a m * starRingEnd ℂ (a n)).re *
                ((1 - |u| / L) * Real.cos ((Real.log (m : ℝ) - Real.log (n : ℝ)) * u)) +
             (a m * starRingEnd ℂ (a n)).im *
                ((1 - |u| / L) * Real.sin ((Real.log (m : ℝ) - Real.log (n : ℝ)) * u))) := by
      funext u
      dsimp only [S]
      rw [norm_sq_dirichlet_eq_double_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      ring
    rw [hfun, intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun n _ => ?_
        have hc1 : Continuous (fun u : ℝ =>
            (a m * starRingEnd ℂ (a n)).re *
              ((1 - |u| / L) * Real.cos ((Real.log (m : ℝ) - Real.log (n : ℝ)) * u))) := by
          fun_prop
        have hc2 : Continuous (fun u : ℝ =>
            (a m * starRingEnd ℂ (a n)).im *
              ((1 - |u| / L) * Real.sin ((Real.log (m : ℝ) - Real.log (n : ℝ)) * u))) := by
          fun_prop
        rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        rw [integral_triangle_sin, mul_zero, add_zero]
      · intro n _
        exact (by fun_prop : Continuous _).intervalIntegrable _ _
    · intro m _
      exact (by fun_prop : Continuous _).intervalIntegrable _ _
  let K : ℕ → ℕ → ℝ := fun m n =>
    |∫ u in (-L)..L, (1 - |u| / L) * Real.cos ((Real.log (m : ℝ) - Real.log (n : ℝ)) * u)|
  have hKsym : ∀ m n, K m n = K n m := by
    intro m n
    dsimp only [K]
    congr 1
    refine intervalIntegral.integral_congr fun u _ => ?_
    have : (Real.log (m : ℝ) - Real.log (n : ℝ)) * u =
        -((Real.log (n : ℝ) - Real.log (m : ℝ)) * u) := by ring
    rw [this, Real.cos_neg]
  have hschur :
      ∫ u in (-L)..L, (1 - |u| / L) * S u ≤
        ∑ m ∈ Finset.Icc 1 N, ‖a m‖ ^ 2 * (∑ n ∈ Finset.Icc 1 N, K m n) := by
    rw [hexpand]
    have hstep1 :
        ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
            (a m * starRingEnd ℂ (a n)).re *
              (∫ u in (-L)..L, (1 - |u| / L) * Real.cos ((Real.log (m : ℝ) - Real.log (n : ℝ)) * u)) ≤
          ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
            ((‖a m‖ ^ 2 + ‖a n‖ ^ 2) / 2) * K m n := by
      refine Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun n _ => ?_
      have hre : |(a m * starRingEnd ℂ (a n)).re| ≤ ‖a m‖ * ‖a n‖ := by
        calc
          |(a m * starRingEnd ℂ (a n)).re| ≤ ‖a m * starRingEnd ℂ (a n)‖ :=
            Complex.abs_re_le_norm _
          _ = ‖a m‖ * ‖a n‖ := by rw [norm_mul, Complex.norm_conj]
      have hamgm : ‖a m‖ * ‖a n‖ ≤ (‖a m‖ ^ 2 + ‖a n‖ ^ 2) / 2 := by
        nlinarith [sq_nonneg (‖a m‖ - ‖a n‖)]
      calc
        (a m * starRingEnd ℂ (a n)).re *
            (∫ u in (-L)..L, (1 - |u| / L) * Real.cos ((Real.log (m : ℝ) - Real.log (n : ℝ)) * u))
          ≤ |(a m * starRingEnd ℂ (a n)).re *
              (∫ u in (-L)..L, (1 - |u| / L) * Real.cos ((Real.log (m : ℝ) - Real.log (n : ℝ)) * u))| :=
            le_abs_self _
        _ = |(a m * starRingEnd ℂ (a n)).re| * K m n := abs_mul _ _
        _ ≤ (‖a m‖ * ‖a n‖) * K m n := mul_le_mul_of_nonneg_right hre (abs_nonneg _)
        _ ≤ ((‖a m‖ ^ 2 + ‖a n‖ ^ 2) / 2) * K m n :=
            mul_le_mul_of_nonneg_right hamgm (abs_nonneg _)
    have hstep2 :
        ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
            ((‖a m‖ ^ 2 + ‖a n‖ ^ 2) / 2) * K m n =
          ∑ m ∈ Finset.Icc 1 N, ‖a m‖ ^ 2 * (∑ n ∈ Finset.Icc 1 N, K m n) := by
      have hsplit :
          ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
              ((‖a m‖ ^ 2 + ‖a n‖ ^ 2) / 2) * K m n =
            (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, (‖a m‖ ^ 2 / 2) * K m n) +
            (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, (‖a n‖ ^ 2 / 2) * K m n) := by
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
        ring
      rw [hsplit]
      have hswap :
          ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, (‖a n‖ ^ 2 / 2) * K m n =
            ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, (‖a m‖ ^ 2 / 2) * K m n := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
        rw [hKsym n m]
      rw [hswap]
      simp_rw [← Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      ring
    linarith
  have hrow : ∀ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, K m n ≤ 17 * L := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmN : m ≤ N := (Finset.mem_Icc.mp hm).2
    rw [← Finset.add_sum_erase _ _ hm]
    have hdiag : K m m = L := by
      dsimp only [K]
      rw [sub_self, integral_triangle_cos_zero L hL, abs_of_pos hL]
    have hoff : ∑ n ∈ (Finset.Icc 1 N).erase m, K m n ≤ 16 * (N : ℝ) := by
      have h1 :
          ∑ n ∈ (Finset.Icc 1 N).erase m, K m n ≤
            ∑ n ∈ (Finset.Icc 1 N).erase m,
              (4 * (N : ℝ) ^ 2 / L) * ((1 : ℝ) / (((m : ℝ) - (n : ℝ)) ^ 2)) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hne : n ≠ m := (Finset.mem_erase.mp hn).1
        have hnIcc : n ∈ Finset.Icc 1 N := (Finset.mem_erase.mp hn).2
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnIcc).1
        have hnN : n ≤ N := (Finset.mem_Icc.mp hnIcc).2
        have hdiff_ne : (m : ℝ) - (n : ℝ) ≠ 0 := by
          intro h
          have : (m : ℝ) = (n : ℝ) := sub_eq_zero.mp h
          exact hne (Nat.cast_injective this).symm
        have hlog_ge : |(m : ℝ) - (n : ℝ)| / (N : ℝ) ≤ |Real.log (m : ℝ) - Real.log (n : ℝ)| :=
          abs_log_sub_ge hm1 hmN hn1 hnN
        have hlog_pos : 0 < |Real.log (m : ℝ) - Real.log (n : ℝ)| := by
          have : 0 < |(m : ℝ) - (n : ℝ)| / (N : ℝ) := div_pos (abs_pos.mpr hdiff_ne) hNpos
          linarith
        have hξne : Real.log (m : ℝ) - Real.log (n : ℝ) ≠ 0 := abs_pos.mp hlog_pos
        have hKle : K m n ≤ 4 / (L * (Real.log (m : ℝ) - Real.log (n : ℝ)) ^ 2) :=
          abs_integral_triangle_cos_le L _ hL hξne
        have hsq_ge : (((m : ℝ) - (n : ℝ)) / (N : ℝ)) ^ 2 ≤
            (Real.log (m : ℝ) - Real.log (n : ℝ)) ^ 2 := by
          have hsq1 : (|(m : ℝ) - (n : ℝ)| / (N : ℝ)) ^ 2 ≤
              (|Real.log (m : ℝ) - Real.log (n : ℝ)|) ^ 2 := by
            nlinarith [div_nonneg (abs_nonneg ((m : ℝ) - (n : ℝ))) hNpos.le]
          simpa [div_pow, sq_abs] using hsq1
        have hsq_pos : 0 < (((m : ℝ) - (n : ℝ)) / (N : ℝ)) ^ 2 :=
          sq_pos_of_ne_zero (div_ne_zero hdiff_ne hNpos.ne')
        have hstep :
            4 / (L * (Real.log (m : ℝ) - Real.log (n : ℝ)) ^ 2) ≤
              4 / (L * (((m : ℝ) - (n : ℝ)) / (N : ℝ)) ^ 2) := by
          exact div_le_div_of_nonneg_left (by norm_num) (mul_pos hL hsq_pos)
            (mul_le_mul_of_nonneg_left hsq_ge hL.le)
        have hsimp :
            4 / (L * (((m : ℝ) - (n : ℝ)) / (N : ℝ)) ^ 2) =
              (4 * (N : ℝ) ^ 2 / L) * ((1 : ℝ) / (((m : ℝ) - (n : ℝ)) ^ 2)) := by
          field_simp [hL.ne', hNpos.ne', hdiff_ne]
        exact hKle.trans (hstep.trans hsimp.le)
      have h2 :
          ∑ n ∈ (Finset.Icc 1 N).erase m,
              (4 * (N : ℝ) ^ 2 / L) * ((1 : ℝ) / (((m : ℝ) - (n : ℝ)) ^ 2)) ≤
            (4 * (N : ℝ) ^ 2 / L) * 4 := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_inv_sub_sq_le_four N m) (by positivity)
      have h3 : (4 * (N : ℝ) ^ 2 / L) * 4 ≤ 16 * (N : ℝ) := by
        have hNL : (N : ℝ) ≤ L := by dsimp [L]; linarith
        rw [div_mul_eq_mul_div, div_le_iff₀ hL]
        nlinarith
      exact h1.trans (h2.trans h3)
    rw [hdiag]
    have hNL : (N : ℝ) ≤ L := by dsimp [L]; linarith
    linarith
  have hfinal :
      ∑ m ∈ Finset.Icc 1 N, ‖a m‖ ^ 2 * (∑ n ∈ Finset.Icc 1 N, K m n) ≤
        17 * L * ∑ m ∈ Finset.Icc 1 N, ‖a m‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    rw [mul_comm (17 * L)]
    exact mul_le_mul_of_nonneg_left (hrow m hm) (sq_nonneg _)
  have hcombined :
      (1 / 2 : ℝ) * (∫ u in (-M / 2)..(M / 2), S u) ≤
        17 * L * ∑ m ∈ Finset.Icc 1 N, ‖a m‖ ^ 2 :=
    hhalf_le.trans (hschur.trans hfinal)
  dsimp only [S, L] at hcombined ⊢
  linarith

private lemma continuous_mvt (N : ℕ) (a : ℕ → ℂ) (A M : ℝ) (hM : 0 < M) :
    ∫ t in A..(A + M),
        ‖∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ^ 2 ≤
      34 * (M + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  set c : ℝ := A + M / 2
  let a' : ℕ → ℂ := fun n => a n * (n : ℂ) ^ (-(Complex.I * (c : ℂ)))
  have hshift :
      ∫ t in A..(A + M),
          ‖∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ^ 2 =
        ∫ u in (-M / 2)..(M / 2),
          ‖∑ n ∈ Finset.Icc 1 N, a' n * (n : ℂ) ^ (-(Complex.I * (u : ℂ)))‖ ^ 2 := by
    have hcomp := intervalIntegral.integral_comp_add_right
      (f := fun t : ℝ => ‖∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ^ 2)
      c (a := -M / 2) (b := M / 2)
    have hlo : -M / 2 + c = A := by dsimp [c]; ring
    have hhi : M / 2 + c = A + M := by dsimp [c]; ring
    rw [hlo, hhi] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun u _ => ?_
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    dsimp only [a']
    rw [cpow_neg_I_mul_eq_exp hn1 (u + c), cpow_neg_I_mul_eq_exp hn1 c, cpow_neg_I_mul_eq_exp hn1 u]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hshift]
  have hnorm_eq : ∑ n ∈ Finset.Icc 1 N, ‖a' n‖ ^ 2 = ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    dsimp only [a']
    rw [norm_mul, norm_cpow_neg_I_mul hn1 c, mul_one]
  rw [← hnorm_eq]
  exact continuous_mvt_centered N a' M hM

private lemma hasDerivAt_dirichlet_re_im (N : ℕ) (b : ℕ → ℂ) (u : ℝ) :
    let S : ℝ → ℂ := fun t => ∑ n ∈ Finset.Icc 1 N, b n * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))
    let S' : ℝ → ℂ := fun t => ∑ n ∈ Finset.Icc 1 N,
      (b n * (-(Complex.I * ((Real.log (n : ℝ) : ℝ) : ℂ)))) * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))
    HasDerivAt (fun t : ℝ => (S t).re) (S' u).re u ∧
    HasDerivAt (fun t : ℝ => (S t).im) (S' u).im u := by
  dsimp only
  have hterm : ∀ n ∈ Finset.Icc 1 N,
      HasDerivAt (fun t : ℝ => (b n * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))).re)
        (((b n * (-(Complex.I * ((Real.log (n : ℝ) : ℝ) : ℂ)))) *
          (n : ℂ) ^ (-(Complex.I * (u : ℂ)))).re) u ∧
      HasDerivAt (fun t : ℝ => (b n * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))).im)
        (((b n * (-(Complex.I * ((Real.log (n : ℝ) : ℝ) : ℂ)))) *
          (n : ℂ) ^ (-(Complex.I * (u : ℂ)))).im) u := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hre_fun :
        (fun t : ℝ => (b n * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))).re) =
          fun t : ℝ => (b n).re * Real.cos (t * Real.log (n : ℝ)) +
            (b n).im * Real.sin (t * Real.log (n : ℝ)) := by
      funext t
      rw [cpow_neg_I_mul_eq_exp hn1 t, re_mul_exp_neg_I]
    have him_fun :
        (fun t : ℝ => (b n * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))).im) =
          fun t : ℝ => (b n).im * Real.cos (t * Real.log (n : ℝ)) -
            (b n).re * Real.sin (t * Real.log (n : ℝ)) := by
      funext t
      rw [cpow_neg_I_mul_eq_exp hn1 t]
      have h : -(Complex.I * ((t * Real.log (n : ℝ) : ℝ) : ℂ)) =
          ((-(t * Real.log (n : ℝ)) : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [h, Complex.exp_mul_I]
      simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.I_re, Complex.I_im,
        Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re,
        Complex.sin_ofReal_im, Real.cos_neg, Real.sin_neg]
      ring
    have harg : HasDerivAt (fun t : ℝ => t * Real.log (n : ℝ)) (1 * Real.log (n : ℝ)) u :=
      (hasDerivAt_id u).mul_const (Real.log (n : ℝ))
    constructor
    · rw [hre_fun]
      have hd := ((harg.cos).const_mul (b n).re).fun_add ((harg.sin).const_mul (b n).im)
      refine hd.congr_deriv ?_
      rw [cpow_neg_I_mul_eq_exp hn1 u, re_mul_exp_neg_I]
      simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    · rw [him_fun]
      have hd := ((harg.cos).const_mul (b n).im).fun_sub ((harg.sin).const_mul (b n).re)
      refine hd.congr_deriv ?_
      rw [cpow_neg_I_mul_eq_exp hn1 u]
      have h : -(Complex.I * ((u * Real.log (n : ℝ) : ℝ) : ℂ)) =
          ((-(u * Real.log (n : ℝ)) : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [h, Complex.exp_mul_I]
      simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
        Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
        Complex.sin_ofReal_re, Complex.sin_ofReal_im, Real.cos_neg, Real.sin_neg]
      ring
  constructor
  · have heq : (fun t : ℝ => (∑ n ∈ Finset.Icc 1 N, b n * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))).re) =
        fun t : ℝ => ∑ n ∈ Finset.Icc 1 N, (b n * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))).re := by
      funext t
      exact Complex.re_sum _ _
    rw [heq, Complex.re_sum]
    exact HasDerivAt.fun_sum fun n hn => (hterm n hn).1
  · have heq : (fun t : ℝ => (∑ n ∈ Finset.Icc 1 N, b n * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))).im) =
        fun t : ℝ => ∑ n ∈ Finset.Icc 1 N, (b n * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))).im := by
      funext t
      exact Complex.im_sum _ _
    rw [heq, Complex.im_sum]
    exact HasDerivAt.fun_sum fun n hn => (hterm n hn).2

private lemma gallagher_pointwise (N : ℕ) (b : ℕ → ℂ) (x α : ℝ) (hα : 0 < α) :
    let S : ℝ → ℂ := fun t => ∑ n ∈ Finset.Icc 1 N, b n * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))
    let S' : ℝ → ℂ := fun t => ∑ n ∈ Finset.Icc 1 N,
      (b n * (-(Complex.I * ((Real.log (n : ℝ) : ℝ) : ℂ)))) * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))
    ‖S x‖ ^ 2 ≤
      (1 + α) * (∫ t in (x - 1 / 2)..(x + 1 / 2), ‖S t‖ ^ 2) +
        α⁻¹ * (∫ t in (x - 1 / 2)..(x + 1 / 2), ‖S' t‖ ^ 2) := by
  dsimp only
  let S : ℝ → ℂ := fun t => ∑ n ∈ Finset.Icc 1 N, b n * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))
  let S' : ℝ → ℂ := fun t => ∑ n ∈ Finset.Icc 1 N,
    (b n * (-(Complex.I * ((Real.log (n : ℝ) : ℝ) : ℂ)))) * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))
  let g : ℝ → ℝ := fun t => ‖S t‖ ^ 2
  let h : ℝ → ℝ := fun t => ‖S' t‖ ^ 2
  let g' : ℝ → ℝ := fun t => 2 * (S t).re * (S' t).re + 2 * (S t).im * (S' t).im
  have hg_eq : ∀ t, g t = (S t).re ^ 2 + (S t).im ^ 2 := by
    intro t
    dsimp only [g]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hh_eq : ∀ t, h t = (S' t).re ^ 2 + (S' t).im ^ 2 := by
    intro t
    dsimp only [h]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hScont : Continuous S := continuous_dirichlet N b
  have hS'cont : Continuous S' := continuous_dirichlet N _
  have hgcont : Continuous g := hScont.norm.pow 2
  have hhcont : Continuous h := hS'cont.norm.pow 2
  have hg'cont : Continuous g' := by
    dsimp only [g']
    have h1 : Continuous (fun t => (S t).re) := Complex.continuous_re.comp hScont
    have h2 : Continuous (fun t => (S t).im) := Complex.continuous_im.comp hScont
    have h3 : Continuous (fun t => (S' t).re) := Complex.continuous_re.comp hS'cont
    have h4 : Continuous (fun t => (S' t).im) := Complex.continuous_im.comp hS'cont
    fun_prop
  have hderiv : ∀ u : ℝ, HasDerivAt g (g' u) u := by
    intro u
    have hfun : g = fun t => (S t).re ^ 2 + (S t).im ^ 2 := funext hg_eq
    rw [hfun]
    have hd := hasDerivAt_dirichlet_re_im N b u
    have h1 := hd.1.pow 2
    have h2 := hd.2.pow 2
    refine (h1.fun_add h2).congr_deriv ?_
    dsimp only [g']
    ring
  have hbound : ∀ u : ℝ, |g' u| ≤ α * g u + α⁻¹ * h u := by
    intro u
    rw [hg_eq u, hh_eq u]
    dsimp only [g']
    have hmul : α * (α⁻¹ * ((S' u).re ^ 2 + (S' u).im ^ 2)) = (S' u).re ^ 2 + (S' u).im ^ 2 := by
      field_simp [hα.ne']
    rw [abs_le]
    constructor
    · nlinarith [sq_nonneg (α * (S u).re + (S' u).re), sq_nonneg (α * (S u).im + (S' u).im), hmul]
    · nlinarith [sq_nonneg (α * (S u).re - (S' u).re), sq_nonneg (α * (S u).im - (S' u).im), hmul]
  let B : ℝ := ∫ u in (x - 1 / 2)..(x + 1 / 2), (α * g u + α⁻¹ * h u)
  have hBcont : Continuous (fun u => α * g u + α⁻¹ * h u) :=
    (hgcont.const_mul α).add (hhcont.const_mul α⁻¹)
  have hBnn : ∀ u, 0 ≤ α * g u + α⁻¹ * h u := fun u =>
    add_nonneg (mul_nonneg hα.le (sq_nonneg _)) (mul_nonneg (inv_nonneg.mpr hα.le) (sq_nonneg _))
  have hpt : ∀ t ∈ Set.Icc (x - 1 / 2) (x + 1 / 2), g x ≤ g t + B := by
    intro t ht
    have hdiff_le : g x - g t ≤ B := by
      rcases le_total t x with htx | hxt
      · have hftc : g x - g t = ∫ u in t..x, g' u :=
          (intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun u _ => hderiv u) (hg'cont.intervalIntegrable t x)).symm
        rw [hftc]
        have h1 : ∫ u in t..x, g' u ≤ ∫ u in t..x, (α * g u + α⁻¹ * h u) :=
          intervalIntegral.integral_mono_on htx (hg'cont.intervalIntegrable _ _)
            (hBcont.intervalIntegrable _ _) fun u _ => (le_abs_self _).trans (hbound u)
        have h2 : ∫ u in t..x, (α * g u + α⁻¹ * h u) ≤ B := by
          have hl : 0 ≤ ∫ u in (x - 1 / 2)..t, (α * g u + α⁻¹ * h u) :=
            intervalIntegral.integral_nonneg ht.1 fun u _ => hBnn u
          have hr : 0 ≤ ∫ u in x..(x + 1 / 2), (α * g u + α⁻¹ * h u) :=
            intervalIntegral.integral_nonneg (by linarith) fun u _ => hBnn u
          have hs1 := intervalIntegral.integral_add_adjacent_intervals
            (hBcont.intervalIntegrable (μ := MeasureTheory.volume) (x - 1 / 2) t)
            (hBcont.intervalIntegrable (μ := MeasureTheory.volume) t x)
          have hs2 := intervalIntegral.integral_add_adjacent_intervals
            (hBcont.intervalIntegrable (μ := MeasureTheory.volume) (x - 1 / 2) x)
            (hBcont.intervalIntegrable (μ := MeasureTheory.volume) x (x + 1 / 2))
          dsimp only [B]
          linarith
        exact h1.trans h2
      · have hftc : g t - g x = ∫ u in x..t, g' u :=
          (intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun u _ => hderiv u) (hg'cont.intervalIntegrable x t)).symm
        have hneg : g x - g t = ∫ u in x..t, (-g' u) := by
          rw [intervalIntegral.integral_neg, ← hftc]
          ring
        rw [hneg]
        have h1 : ∫ u in x..t, (-g' u) ≤ ∫ u in x..t, (α * g u + α⁻¹ * h u) :=
          intervalIntegral.integral_mono_on hxt (hg'cont.neg.intervalIntegrable _ _)
            (hBcont.intervalIntegrable _ _) fun u _ => (neg_le_abs _).trans (hbound u)
        have h2 : ∫ u in x..t, (α * g u + α⁻¹ * h u) ≤ B := by
          have hl : 0 ≤ ∫ u in (x - 1 / 2)..x, (α * g u + α⁻¹ * h u) :=
            intervalIntegral.integral_nonneg (by linarith) fun u _ => hBnn u
          have hr : 0 ≤ ∫ u in t..(x + 1 / 2), (α * g u + α⁻¹ * h u) :=
            intervalIntegral.integral_nonneg ht.2 fun u _ => hBnn u
          have hs1 := intervalIntegral.integral_add_adjacent_intervals
            (hBcont.intervalIntegrable (μ := MeasureTheory.volume) (x - 1 / 2) x)
            (hBcont.intervalIntegrable (μ := MeasureTheory.volume) x t)
          have hs2 := intervalIntegral.integral_add_adjacent_intervals
            (hBcont.intervalIntegrable (μ := MeasureTheory.volume) (x - 1 / 2) t)
            (hBcont.intervalIntegrable (μ := MeasureTheory.volume) t (x + 1 / 2))
          dsimp only [B]
          linarith
        exact h1.trans h2
    linarith
  have hint_le :
      ∫ t in (x - 1 / 2)..(x + 1 / 2), g x ≤ ∫ t in (x - 1 / 2)..(x + 1 / 2), (g t + B) :=
    intervalIntegral.integral_mono_on (by linarith)
      (continuous_const.intervalIntegrable _ _)
      ((hgcont.add continuous_const).intervalIntegrable _ _) hpt
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add
    (hgcont.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_const] at hint_le
  have hlen : (x + 1 / 2) - (x - 1 / 2) = 1 := by ring
  rw [hlen, smul_eq_mul, one_mul, smul_eq_mul, one_mul] at hint_le
  have hBsplit :
      B = α * (∫ u in (x - 1 / 2)..(x + 1 / 2), g u) +
        α⁻¹ * (∫ u in (x - 1 / 2)..(x + 1 / 2), h u) := by
    dsimp only [B]
    rw [intervalIntegral.integral_add
      ((hgcont.const_mul α).intervalIntegrable _ _)
      ((hhcont.const_mul α⁻¹).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [hBsplit] at hint_le
  dsimp only [g, h] at hint_le
  linarith

private lemma sum_integral_le_integral_aux
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_nn : ∀ t, 0 ≤ f t) :
    ∀ (k : ℕ) (P : Finset ℝ), P.card = k →
      ∀ (A B : ℝ), A ≤ B →
        (∀ x ∈ P, A + 1 / 2 ≤ x ∧ x ≤ B - 1 / 2) →
        (∀ x ∈ P, ∀ y ∈ P, x ≠ y → 1 ≤ |x - y|) →
        ∑ x ∈ P, ∫ t in (x - 1 / 2)..(x + 1 / 2), f t ≤ ∫ t in A..B, f t := by
  intro k
  induction k with
  | zero =>
    intro P hP A B hAB _ _
    rw [Finset.card_eq_zero.mp hP, Finset.sum_empty]
    exact intervalIntegral.integral_nonneg hAB fun t _ => hf_nn t
  | succ k ih =>
    intro P hP A B hAB hmem hsep
    have hPne : P.Nonempty := Finset.card_pos.mp (by omega)
    let m : ℝ := P.max' hPne
    have hmP : m ∈ P := Finset.max'_mem P hPne
    have hm_bounds := hmem m hmP
    let Q : Finset ℝ := P.erase m
    have hQcard : Q.card = k := by
      dsimp only [Q]
      rw [Finset.card_erase_of_mem hmP]
      omega
    have hAm : A ≤ m - 1 / 2 := by linarith [hm_bounds.1]
    have hmB : m + 1 / 2 ≤ B := by linarith [hm_bounds.2]
    have hQmem : ∀ y ∈ Q, A + 1 / 2 ≤ y ∧ y ≤ (m - 1 / 2) - 1 / 2 := by
      intro y hy
      have hyP : y ∈ P := (Finset.mem_erase.mp hy).2
      have hyne : y ≠ m := (Finset.mem_erase.mp hy).1
      have hyle : y ≤ m := Finset.le_max' P y hyP
      have hsep_ym : 1 ≤ |m - y| := hsep m hmP y hyP hyne.symm
      rw [abs_of_nonneg (by linarith)] at hsep_ym
      exact ⟨(hmem y hyP).1, by linarith⟩
    have hQsep : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → 1 ≤ |x - y| := fun x hx y hy hxy =>
      hsep x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy
    have hQle := ih Q hQcard A (m - 1 / 2) hAm hQmem hQsep
    rw [← Finset.add_sum_erase _ _ hmP]
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (μ := MeasureTheory.volume) A (m - 1 / 2))
      (hf_cont.intervalIntegrable (μ := MeasureTheory.volume) (m - 1 / 2) (m + 1 / 2))
    have htail : 0 ≤ ∫ t in (m + 1 / 2)..B, f t :=
      intervalIntegral.integral_nonneg hmB fun t _ => hf_nn t
    have hadj2 := intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (μ := MeasureTheory.volume) A (m + 1 / 2))
      (hf_cont.intervalIntegrable (μ := MeasureTheory.volume) (m + 1 / 2) B)
    linarith

end OMA.Proof_GuthMaynard_H2

theorem OMA.solution :
    OMA.R_DensityHypothesis_guth_maynard_zero_density_R1_H3_R1_H4_R1.H2 := by
  refine ⟨300, by norm_num, ?_⟩
  intro N b T₀ T P hT hP_mem hP_sep
  let S : ℝ → ℂ := fun t => ∑ n ∈ Finset.Icc 1 N, b n * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))
  let c : ℕ → ℂ := fun n => b n * (-(Complex.I * ((Real.log (n : ℝ) : ℝ) : ℂ)))
  let S' : ℝ → ℂ := fun t => ∑ n ∈ Finset.Icc 1 N, c n * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))
  set α : ℝ := Real.log ((N : ℝ) + 2)
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hα_ge : (1 / 2 : ℝ) < α := by
    have hle : (2 : ℝ) ≤ (N : ℝ) + 2 := by
      have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      linarith
    have hlogle : Real.log 2 ≤ Real.log ((N : ℝ) + 2) :=
      Real.log_le_log (by norm_num) hle
    exact hlog2.trans_le hlogle
  have hα_pos : 0 < α := by linarith
  have hsum_pt :
      ∑ x ∈ P, ‖S x‖ ^ 2 ≤
        (1 + α) * (∑ x ∈ P, ∫ t in (x - 1 / 2)..(x + 1 / 2), ‖S t‖ ^ 2) +
          α⁻¹ * (∑ x ∈ P, ∫ t in (x - 1 / 2)..(x + 1 / 2), ‖S' t‖ ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    exact OMA.Proof_GuthMaynard_H2.gallagher_pointwise N b x α hα_pos
  have hP_bounds : ∀ x ∈ P,
      (T₀ - 1 / 2) + 1 / 2 ≤ x ∧ x ≤ (T₀ + T + 1 / 2) - 1 / 2 := by
    intro x hx
    have h := hP_mem x hx
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hAB : T₀ - 1 / 2 ≤ T₀ + T + 1 / 2 := by linarith
  have hS_cont : Continuous (fun t : ℝ => ‖S t‖ ^ 2) :=
    (OMA.Proof_GuthMaynard_H2.continuous_dirichlet N b).norm.pow 2
  have hS'_cont : Continuous (fun t : ℝ => ‖S' t‖ ^ 2) :=
    (OMA.Proof_GuthMaynard_H2.continuous_dirichlet N c).norm.pow 2
  have hint_S :
      ∑ x ∈ P, ∫ t in (x - 1 / 2)..(x + 1 / 2), ‖S t‖ ^ 2 ≤
        ∫ t in (T₀ - 1 / 2)..(T₀ + T + 1 / 2), ‖S t‖ ^ 2 :=
    OMA.Proof_GuthMaynard_H2.sum_integral_le_integral_aux
      hS_cont (fun _ => sq_nonneg _) P.card P rfl _ _ hAB hP_bounds hP_sep
  have hint_S' :
      ∑ x ∈ P, ∫ t in (x - 1 / 2)..(x + 1 / 2), ‖S' t‖ ^ 2 ≤
        ∫ t in (T₀ - 1 / 2)..(T₀ + T + 1 / 2), ‖S' t‖ ^ 2 :=
    OMA.Proof_GuthMaynard_H2.sum_integral_le_integral_aux
      hS'_cont (fun _ => sq_nonneg _) P.card P rfl _ _ hAB hP_bounds hP_sep
  have hend : T₀ + T + 1 / 2 = (T₀ - 1 / 2) + (T + 1) := by ring
  have hmvt_S :
      ∫ t in (T₀ - 1 / 2)..(T₀ + T + 1 / 2), ‖S t‖ ^ 2 ≤
        34 * ((T + 1) + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2 := by
    rw [hend]
    exact OMA.Proof_GuthMaynard_H2.continuous_mvt N b (T₀ - 1 / 2) (T + 1) (by linarith)
  have hmvt_S' :
      ∫ t in (T₀ - 1 / 2)..(T₀ + T + 1 / 2), ‖S' t‖ ^ 2 ≤
        34 * ((T + 1) + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖c n‖ ^ 2 := by
    rw [hend]
    exact OMA.Proof_GuthMaynard_H2.continuous_mvt N c (T₀ - 1 / 2) (T + 1) (by linarith)
  have hc_sum :
      ∑ n ∈ Finset.Icc 1 N, ‖c n‖ ^ 2 ≤ α ^ 2 * ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    have hlog_le : Real.log (n : ℝ) ≤ α := by
      have : (n : ℝ) ≤ (N : ℝ) + 2 := by
        have : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnN
        linarith
      exact Real.log_le_log hnpos this
    have hcnorm : ‖c n‖ = ‖b n‖ * Real.log (n : ℝ) := by
      dsimp only [c]
      rw [norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog_nn]
    rw [hcnorm, mul_pow]
    have hsq : Real.log (n : ℝ) ^ 2 ≤ α ^ 2 := by nlinarith
    have hbn : 0 ≤ ‖b n‖ ^ 2 := sq_nonneg _
    nlinarith
  set Bsum : ℝ := ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2
  have hBsum_nn : 0 ≤ Bsum := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hTN_le : (T + 1) + (N : ℝ) ≤ 2 * (T + (N : ℝ)) := by linarith
  have hTN_pos : 0 ≤ T + (N : ℝ) := by positivity
  have hmvt_S2 :
      ∑ x ∈ P, ∫ t in (x - 1 / 2)..(x + 1 / 2), ‖S t‖ ^ 2 ≤ 68 * (T + (N : ℝ)) * Bsum := by
    have h1 := hint_S.trans hmvt_S
    have h2 : 34 * ((T + 1) + (N : ℝ)) * Bsum ≤ 68 * (T + (N : ℝ)) * Bsum := by nlinarith
    exact h1.trans h2
  have hmvt_S'2 :
      ∑ x ∈ P, ∫ t in (x - 1 / 2)..(x + 1 / 2), ‖S' t‖ ^ 2 ≤
        68 * (T + (N : ℝ)) * (α ^ 2 * Bsum) := by
    have h1 := hint_S'.trans hmvt_S'
    have h2 :
        34 * ((T + 1) + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖c n‖ ^ 2 ≤
          34 * ((T + 1) + (N : ℝ)) * (α ^ 2 * Bsum) :=
      mul_le_mul_of_nonneg_left hc_sum (by positivity)
    have h3 :
        34 * ((T + 1) + (N : ℝ)) * (α ^ 2 * Bsum) ≤ 68 * (T + (N : ℝ)) * (α ^ 2 * Bsum) := by
      have : 0 ≤ α ^ 2 * Bsum := mul_nonneg (sq_nonneg _) hBsum_nn
      nlinarith
    exact h1.trans (h2.trans h3)
  have hterm1 :
      (1 + α) * (∑ x ∈ P, ∫ t in (x - 1 / 2)..(x + 1 / 2), ‖S t‖ ^ 2) ≤
        204 * (T + (N : ℝ)) * α * Bsum := by
    have h1 :
        (1 + α) * (∑ x ∈ P, ∫ t in (x - 1 / 2)..(x + 1 / 2), ‖S t‖ ^ 2) ≤
          (1 + α) * (68 * (T + (N : ℝ)) * Bsum) :=
      mul_le_mul_of_nonneg_left hmvt_S2 (by linarith)
    have h2 : (1 + α) * (68 * (T + (N : ℝ)) * Bsum) ≤ 204 * (T + (N : ℝ)) * α * Bsum := by
      have h1a : 1 + α ≤ 3 * α := by linarith
      have hpos : 0 ≤ 68 * (T + (N : ℝ)) * Bsum := by positivity
      nlinarith
    exact h1.trans h2
  have hterm2 :
      α⁻¹ * (∑ x ∈ P, ∫ t in (x - 1 / 2)..(x + 1 / 2), ‖S' t‖ ^ 2) ≤
        68 * (T + (N : ℝ)) * α * Bsum := by
    have h1 :
        α⁻¹ * (∑ x ∈ P, ∫ t in (x - 1 / 2)..(x + 1 / 2), ‖S' t‖ ^ 2) ≤
          α⁻¹ * (68 * (T + (N : ℝ)) * (α ^ 2 * Bsum)) :=
      mul_le_mul_of_nonneg_left hmvt_S'2 (inv_nonneg.mpr hα_pos.le)
    have h2 : α⁻¹ * (68 * (T + (N : ℝ)) * (α ^ 2 * Bsum)) = 68 * (T + (N : ℝ)) * α * Bsum := by
      field_simp [hα_pos.ne']
    linarith
  have hfinal : ∑ x ∈ P, ‖S x‖ ^ 2 ≤ 300 * (T + (N : ℝ)) * α * Bsum := by
    have hpos : 0 ≤ (T + (N : ℝ)) * α * Bsum := by positivity
    linarith
  exact hfinal
