import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1

/- Fourier and Hilbert estimates adapted from the merged DensityHypothesis.guth_maynard_zero_density.R2.H2.R1 reduction, based on S. McColm (github.com/smccolm/Lean, 6e2d10c6c225, MIT-0). We extend the summation range to (0,N] to allow arbitrary real endpoints. -/
section
open Complex Set Finset
open scoped BigOperators Interval ComplexConjugate
private lemma sum_sq_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have h_CS := Finset.sum_mul_sq_le_sq_mul_sq s f (fun _ => 1)
  have h_sum_one : ∑ _i ∈ s, (1 : ℝ) ^ 2 = (s.card : ℝ) := by
    simp only [one_pow, sum_const, nsmul_eq_mul, mul_one]
  have h_sum_f : ∑ i ∈ s, f i * 1 = ∑ i ∈ s, f i := by
    apply Finset.sum_congr rfl
    intro x _
    rw [mul_one]
  rw [h_sum_f, h_sum_one, mul_comm] at h_CS
  exact h_CS

private lemma integral_cexp_int (k : ℤ) :
    (∫ x : ℝ in 0..2 * Real.pi,
      Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) =
      if k = 0 then (2 * Real.pi : ℝ) else 0 := by
  by_cases hk : k = 0
  · subst k
    simp
  · simp only [hk, if_false]
    have hc : Complex.I * (k : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    rw [integral_exp_mul_complex hc]
    have hcexp :
        Complex.exp (Complex.I * (k : ℂ) * (((2 * Real.pi : ℝ) : ℂ))) = 1 := by
      rw [show Complex.I * (k : ℂ) * (((2 * Real.pi : ℝ) : ℂ)) =
          (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [hcexp]
    simp

private lemma integral_conj_fourier_term_mul_fourier_term (a b : ℂ) (n m : ℤ) :
    (∫ x : ℝ in 0..2 * Real.pi,
      conj (a * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))) *
        (b * Complex.exp (Complex.I * (m : ℂ) * (x : ℂ)))) =
      if n = m then (2 * Real.pi : ℝ) * (conj a * b) else 0 := by
  have hfun : ∀ x : ℝ,
      conj (a * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))) *
          (b * Complex.exp (Complex.I * (m : ℂ) * (x : ℂ))) =
        (conj a * b) * Complex.exp (Complex.I * ((m - n : ℤ) : ℂ) * (x : ℂ)) := by
    intro x
    rw [map_mul, ← Complex.exp_conj]
    simp only [map_mul, conj_I, map_intCast, conj_ofReal, neg_mul]
    rw [show (conj a * Complex.exp (-(Complex.I * (n : ℂ) * (x : ℂ)))) *
          (b * Complex.exp (Complex.I * (m : ℂ) * (x : ℂ))) =
        (conj a * b) * (Complex.exp (-(Complex.I * (n : ℂ) * (x : ℂ))) *
          Complex.exp (Complex.I * (m : ℂ) * (x : ℂ))) by ring]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring_nf
  simp_rw [hfun]
  rw [intervalIntegral.integral_const_mul (conj a * b)]
  rw [integral_cexp_int (m - n)]
  by_cases hnm : n = m
  · subst m
    simp
    ring
  · have hsub : m - n ≠ 0 := sub_ne_zero.mpr (Ne.symm hnm)
    simp [hnm, hsub]

private lemma integral_norm_sq_trigPoly (s : Finset ℤ) (a : ℤ → ℂ) :
    (∫ x : ℝ in 0..2 * Real.pi,
      ‖∑ n ∈ s, a n * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))‖ ^ 2) =
      2 * Real.pi * ∑ n ∈ s, ‖a n‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  have hpoint : ∀ x : ℝ,
      ((‖∑ n ∈ s, a n * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ s, ∑ n ∈ s,
          conj (a n * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))) *
            (a m * Complex.exp (Complex.I * (m : ℂ) * (x : ℂ))) := by
    intro x
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    simp only [map_sum, Finset.sum_mul, Finset.mul_sum]
  simp_rw [hpoint]
  rw [intervalIntegral.integral_finsetSum]
  · calc
      (∑ m ∈ s, ∫ x : ℝ in 0..2 * Real.pi, ∑ n ∈ s,
          conj (a n * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))) *
            (a m * Complex.exp (Complex.I * (m : ℂ) * (x : ℂ)))) =
          ∑ m ∈ s, ∑ n ∈ s, ∫ x : ℝ in 0..2 * Real.pi,
            conj (a n * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))) *
              (a m * Complex.exp (Complex.I * (m : ℂ) * (x : ℂ))) := by
        apply Finset.sum_congr rfl
        intro m _hm
        exact intervalIntegral.integral_finsetSum (fun n _hn => by
          apply Continuous.intervalIntegrable
          fun_prop)
      _ = (2 * Real.pi : ℝ) * ∑ n ∈ s, conj (a n) * a n := by
        simp_rw [integral_conj_fourier_term_mul_fourier_term]
        simp [Finset.mul_sum]
      _ = ↑(2 * Real.pi * ∑ n ∈ s, ‖a n‖ ^ 2) := by
        push_cast
        congr 1
        apply Finset.sum_congr rfl
        intro n _hn
        rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_eq_conj_mul_self]
  · intro m _hm
    apply Continuous.intervalIntegrable
    fun_prop

private lemma integral_sawtooth_cexp (k : ℤ) (hk : k ≠ 0) :
    (∫ x : ℝ in 0..2 * Real.pi,
      ((Real.pi - x : ℝ) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) =
      2 * Real.pi * Complex.I / (k : ℂ) := by
  let c : ℂ := Complex.I * (k : ℂ)
  have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
  let v : ℝ → ℂ := fun x => Complex.exp (c * (x : ℂ)) / c
  have hv : ∀ x : ℝ, HasDerivAt v (Complex.exp (c * (x : ℂ))) x := by
    intro x
    dsimp [v]
    have h1 : HasDerivAt (fun y : ℝ => c * (y : ℂ)) (c * 1) x :=
      ((hasDerivAt_id x).ofReal_comp).const_mul c
    have h2 : HasDerivAt (fun y : ℝ => Complex.exp (c * (y : ℂ))) (Complex.exp (c * (x : ℂ)) * (c * 1)) x :=
      (Complex.hasDerivAt_exp (c * (x : ℂ))).comp x h1
    exact (h2.div_const c).congr_deriv (by field_simp [hc])
  have hu : ∀ x : ℝ, HasDerivAt (fun y : ℝ => ((Real.pi - y : ℝ) : ℂ)) (-1) x := by
    intro x
    exact (((hasDerivAt_const x Real.pi).sub (hasDerivAt_id x)).ofReal_comp).congr_deriv (by norm_num)
  have hu' : IntervalIntegrable (fun _ : ℝ => (-1 : ℂ)) MeasureTheory.volume 0
      (2 * Real.pi) := continuous_const.intervalIntegrable _ _
  have hv' : IntervalIntegrable (fun y : ℝ => Complex.exp (c * (y : ℂ)))
      MeasureTheory.volume 0 (2 * Real.pi) := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := (0 : ℝ)) (b := 2 * Real.pi)
    (u := fun y : ℝ => ((Real.pi - y : ℝ) : ℂ))
    (u' := fun _ => (-1 : ℂ)) (v := v)
    (v' := fun y => Complex.exp (c * (y : ℂ)))
    (fun x _ => hu x) (fun x _ => hv x) hu' hv'
  change (∫ x : ℝ in 0..2 * Real.pi,
      ((Real.pi - x : ℝ) : ℂ) * Complex.exp (c * (x : ℂ))) = _
  rw [show (∫ x : ℝ in 0..2 * Real.pi,
      ((Real.pi - x : ℝ) : ℂ) * Complex.exp (c * (x : ℂ))) = _ by
        simpa only using hparts]
  have hcexp : Complex.exp (c * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    dsimp [c]
    rw [show Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
        (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I k
  have hv0 : v 0 = 1 / c := by simp [v]
  have hv2 : v (2 * Real.pi) = 1 / c := by
    change Complex.exp (c * (((2 * Real.pi : ℝ) : ℂ))) / c = 1 / c
    rw [hcexp]
  have hvint : (∫ x : ℝ in 0..2 * Real.pi, v x) = 0 := by
    simp only [v, div_eq_mul_inv]
    rw [intervalIntegral.integral_mul_const c⁻¹
      (fun x : ℝ => Complex.exp (c * (x : ℂ))), integral_exp_mul_complex hc, hcexp]
    simp
  have hterm : (∫ x : ℝ in 0..2 * Real.pi, (-1 : ℂ) * v x) = 0 := by
    rw [intervalIntegral.integral_const_mul (-1 : ℂ) v, hvint, mul_zero]
  rw [hv0, hv2, hterm, sub_zero]
  dsimp [c]
  field_simp
  rw [Complex.I_sq]
  push_cast
  ring_nf

private lemma integral_sawtooth_cexp_all (k : ℤ) :
    (∫ x : ℝ in 0..2 * Real.pi,
      ((Real.pi - x : ℝ) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) =
      if k = 0 then 0 else 2 * Real.pi * Complex.I / (k : ℂ) := by
  by_cases hk : k = 0
  · subst k
    simp
    simp_rw [← Complex.ofReal_sub]
    rw [intervalIntegral.integral_ofReal]
    norm_cast
    rw [intervalIntegral.integral_sub (f := fun _ : ℝ => Real.pi) (g := fun x : ℝ => x)
      (continuous_const.intervalIntegrable 0 (2 * Real.pi))
      (continuous_id.intervalIntegrable 0 (2 * Real.pi))]
    simp
    ring_nf
  · simpa only [hk, if_false] using integral_sawtooth_cexp k hk

private lemma integral_sawtooth_conj_fourier_mul_fourier (a b : ℂ) (n m : ℤ) :
    (∫ x : ℝ in 0..2 * Real.pi,
      ((Real.pi - x : ℝ) : ℂ) *
        (conj (a * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))) *
          (b * Complex.exp (Complex.I * (m : ℂ) * (x : ℂ))))) =
      if n = m then 0 else
        2 * Real.pi * Complex.I * (conj a * b / ((m - n : ℤ) : ℂ)) := by
  have hfourier : ∀ x : ℝ,
      conj (a * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))) *
          (b * Complex.exp (Complex.I * (m : ℂ) * (x : ℂ))) =
        (conj a * b) * Complex.exp (Complex.I * ((m - n : ℤ) : ℂ) * (x : ℂ)) := by
    intro x
    rw [map_mul, ← Complex.exp_conj]
    simp only [map_mul, conj_I, map_intCast, conj_ofReal, neg_mul]
    rw [show (conj a * Complex.exp (-(Complex.I * (n : ℂ) * (x : ℂ)))) *
          (b * Complex.exp (Complex.I * (m : ℂ) * (x : ℂ))) =
        (conj a * b) * (Complex.exp (-(Complex.I * (n : ℂ) * (x : ℂ))) *
          Complex.exp (Complex.I * (m : ℂ) * (x : ℂ))) by ring]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring_nf
  simp_rw [hfourier]
  calc
    (∫ x : ℝ in 0..2 * Real.pi,
      ((Real.pi - x : ℝ) : ℂ) * ((conj a * b) *
        Complex.exp (Complex.I * ((m - n : ℤ) : ℂ) * (x : ℂ)))) =
        ∫ x : ℝ in 0..2 * Real.pi, (conj a * b) *
          (((Real.pi - x : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((m - n : ℤ) : ℂ) * (x : ℂ))) := by
      apply intervalIntegral.integral_congr
      intro x _hx
      ring
    _ = (conj a * b) * (∫ x : ℝ in 0..2 * Real.pi,
        ((Real.pi - x : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((m - n : ℤ) : ℂ) * (x : ℂ))) :=
      intervalIntegral.integral_const_mul (conj a * b) _
    _ = if n = m then 0 else
        2 * Real.pi * Complex.I * (conj a * b / ((m - n : ℤ) : ℂ)) := by
      rw [integral_sawtooth_cexp_all]
      by_cases hnm : n = m
      · simp [hnm]
      · have hsub : m - n ≠ 0 := sub_ne_zero.mpr (Ne.symm hnm)
        simp only [hnm, if_false, hsub]
        ring

private theorem hilbertForm_norm_le (s : Finset ℤ) (a b : ℤ → ℂ) :
    ‖∑ m ∈ s, ∑ n ∈ s,
      if n = m then (0 : ℂ) else conj (a n) * b m / ((m - n : ℤ) : ℂ)‖ ≤
      Real.pi * ((∑ n ∈ s, ‖a n‖ ^ 2) + ∑ n ∈ s, ‖b n‖ ^ 2) := by
  let trigA : ℝ → ℂ := fun x => ∑ n ∈ s, a n * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))
  let trigB : ℝ → ℂ := fun x => ∑ n ∈ s, b n * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))
  let H : ℂ := ∑ m ∈ s, ∑ n ∈ s,
    if n = m then (0 : ℂ) else conj (a n) * b m / ((m - n : ℤ) : ℂ)
  let F : ℝ → ℂ := fun x => ((Real.pi - x : ℝ) : ℂ) * (conj (trigA x) * trigB x)
  let G : ℝ → ℝ := fun x => Real.pi * (‖trigA x‖ ^ 2 + ‖trigB x‖ ^ 2)
  have htwoPi : 0 ≤ 2 * Real.pi := by positivity
  have haCont : Continuous trigA := by dsimp [trigA]; fun_prop
  have hbCont : Continuous trigB := by dsimp [trigB]; fun_prop
  have hFcont : Continuous F := by dsimp [F]; fun_prop (disch := aesop)
  have hGcont : Continuous G := by dsimp [G]; fun_prop (disch := aesop)
  have hIdent : (∫ x : ℝ in 0..2 * Real.pi, F x) = 2 * Real.pi * Complex.I * H := by
    have hexpand : ∀ x : ℝ, F x = ∑ m ∈ s, ∑ n ∈ s,
        ((Real.pi - x : ℝ) : ℂ) *
          (conj (a n * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))) *
            (b m * Complex.exp (Complex.I * (m : ℂ) * (x : ℂ)))) := by
      intro x
      dsimp [F, trigA, trigB]
      simp only [map_sum, Finset.sum_mul, Finset.mul_sum]
    simp_rw [hexpand]
    rw [intervalIntegral.integral_finsetSum]
    · calc
        (∑ m ∈ s, ∫ x : ℝ in 0..2 * Real.pi, ∑ n ∈ s,
            ((Real.pi - x : ℝ) : ℂ) *
              (conj (a n * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))) *
                (b m * Complex.exp (Complex.I * (m : ℂ) * (x : ℂ))))) =
            ∑ m ∈ s, ∑ n ∈ s, ∫ x : ℝ in 0..2 * Real.pi,
              ((Real.pi - x : ℝ) : ℂ) *
                (conj (a n * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))) *
                  (b m * Complex.exp (Complex.I * (m : ℂ) * (x : ℂ)))) := by
          apply Finset.sum_congr rfl
          intro m _hm
          exact intervalIntegral.integral_finsetSum (fun n _hn => by
            apply Continuous.intervalIntegrable
            fun_prop)
        _ = 2 * Real.pi * Complex.I * H := by
          simp_rw [integral_sawtooth_conj_fourier_mul_fourier]
          dsimp [H]
          simp only [Finset.mul_sum, mul_ite, mul_zero]
    · intro m _hm
      apply Continuous.intervalIntegrable
      fun_prop
  have hNormIntegral : ‖∫ x : ℝ in 0..2 * Real.pi, F x‖ ≤
      ∫ x : ℝ in 0..2 * Real.pi, ‖F x‖ :=
    intervalIntegral.norm_integral_le_integral_norm htwoPi
  have hPointwiseIntegral : (∫ x : ℝ in 0..2 * Real.pi, ‖F x‖) ≤
      ∫ x : ℝ in 0..2 * Real.pi, G x := by
    apply intervalIntegral.integral_mono_on htwoPi
      (hFcont.norm.intervalIntegrable 0 (2 * Real.pi))
      (hGcont.intervalIntegrable 0 (2 * Real.pi))
    intro x hx
    have hpi : 0 ≤ Real.pi := Real.pi_pos.le
    have hw : |Real.pi - x| ≤ Real.pi := by
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2]
    have huv : ‖trigA x‖ * ‖trigB x‖ ≤ ‖trigA x‖ ^ 2 + ‖trigB x‖ ^ 2 := by
      nlinarith [sq_nonneg (‖trigA x‖ - ‖trigB x‖)]
    dsimp [F, G]
    calc
      ‖((Real.pi - x : ℝ) : ℂ) * (conj (trigA x) * trigB x)‖ =
          |Real.pi - x| * (‖trigA x‖ * ‖trigB x‖) := by
        simp only [norm_mul, norm_conj, norm_real, Real.norm_eq_abs]
      _ ≤ Real.pi * (‖trigA x‖ * ‖trigB x‖) :=
        mul_le_mul_of_nonneg_right hw (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ ≤ Real.pi * (‖trigA x‖ ^ 2 + ‖trigB x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left huv hpi
  have hGIntegral : (∫ x : ℝ in 0..2 * Real.pi, G x) =
      2 * Real.pi * Real.pi * ((∑ n ∈ s, ‖a n‖ ^ 2) + ∑ n ∈ s, ‖b n‖ ^ 2) := by
    dsimp [G]
    have haInt : IntervalIntegrable (fun x : ℝ => ‖trigA x‖ ^ 2) MeasureTheory.volume 0 (2 * Real.pi) :=
      (Continuous.pow haCont.norm 2).intervalIntegrable 0 (2 * Real.pi)
    have hbInt : IntervalIntegrable (fun x : ℝ => ‖trigB x‖ ^ 2) MeasureTheory.volume 0 (2 * Real.pi) :=
      (Continuous.pow hbCont.norm 2).intervalIntegrable 0 (2 * Real.pi)
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add haInt hbInt]
    dsimp [trigA, trigB]
    rw [integral_norm_sq_trigPoly, integral_norm_sq_trigPoly]
    ring
  have hScaled : 2 * Real.pi * ‖H‖ ≤
      2 * Real.pi * Real.pi * ((∑ n ∈ s, ‖a n‖ ^ 2) + ∑ n ∈ s, ‖b n‖ ^ 2) := by
    calc
      2 * Real.pi * ‖H‖ = ‖∫ x : ℝ in 0..2 * Real.pi, F x‖ := by
        rw [hIdent]
        simp only [norm_mul, norm_real, Real.norm_eq_abs, norm_I]
        have hnormTwo : ‖(2 : ℂ)‖ = 2 := by norm_num
        rw [hnormTwo, abs_of_pos Real.pi_pos]
        ring
      _ ≤ ∫ x : ℝ in 0..2 * Real.pi, ‖F x‖ := hNormIntegral
      _ ≤ ∫ x : ℝ in 0..2 * Real.pi, G x := hPointwiseIntegral
      _ = _ := hGIntegral
  have hpiPos : 0 < Real.pi := Real.pi_pos
  dsimp [H] at hScaled
  nlinarith

private theorem nat_hilbertForm_norm_le (s : Finset ℕ) (a b : ℕ → ℂ) :
    ‖∑ m ∈ s, ∑ n ∈ s, if n = m then (0 : ℂ) else
        conj (a n) * b m / (((m : ℤ) - (n : ℤ) : ℤ) : ℂ)‖ ≤
      Real.pi * ((∑ n ∈ s, ‖a n‖ ^ 2) + ∑ n ∈ s, ‖b n‖ ^ 2) := by
  let sz : Finset ℤ := s.image (fun n : ℕ => (n : ℤ))
  let az : ℤ → ℂ := fun z => if 0 ≤ z then a z.toNat else 0
  let bz : ℤ → ℂ := fun z => if 0 ≤ z then b z.toNat else 0
  have h := hilbertForm_norm_le sz az bz
  simpa [sz, az, bz] using h

private lemma abs_inv_log_sub_sub_div_le_one {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxy : x ≠ y) :
    |(Real.log y - Real.log x)⁻¹ - x / (y - x)| ≤ 1 := by
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · let d := y - x
    have hd : 0 < d := sub_pos.mpr hlt
    have hr : 0 < y / x := div_pos hy hx
    have hlog : Real.log y - Real.log x = Real.log (y / x) := by
      rw [Real.log_div hy.ne' hx.ne']
    have hLpos : 0 < Real.log (y / x) := Real.log_pos ((one_lt_div hx).2 hlt)
    have hLower : d / y ≤ Real.log (y / x) := by
      have := Real.one_sub_inv_le_log_of_pos hr
      dsimp [d]
      convert this using 1; field_simp
    have hUpper : Real.log (y / x) ≤ d / x := by
      have := Real.log_le_sub_one_of_pos hr
      dsimp [d]
      convert this using 1; field_simp
    have hInvLower : x / d ≤ (Real.log (y / x))⁻¹ := by
      calc
        x / d = (d / x)⁻¹ := by rw [inv_div]
        _ ≤ (Real.log (y / x))⁻¹ := inv_anti₀ hLpos hUpper
    have hInvUpper : (Real.log (y / x))⁻¹ ≤ y / d := by
      calc
        (Real.log (y / x))⁻¹ ≤ (d / y)⁻¹ := inv_anti₀ (div_pos hd hy) hLower
        _ = y / d := by rw [inv_div]
    rw [hlog, abs_le]
    have hyd : y / d = x / d + 1 := by
      have hone : (1 : ℝ) = d / d := (div_self hd.ne').symm
      rw [hone, ← add_div]
      dsimp [d]
      ring
    constructor <;> linarith
  · let d := x - y
    have hd : 0 < d := sub_pos.mpr hgt
    have hr : 0 < x / y := div_pos hx hy
    have hlog : Real.log y - Real.log x = -Real.log (x / y) := by
      rw [Real.log_div hx.ne' hy.ne']
      ring
    have hLpos : 0 < Real.log (x / y) := Real.log_pos ((one_lt_div hy).2 hgt)
    have hLower : d / x ≤ Real.log (x / y) := by
      have := Real.one_sub_inv_le_log_of_pos hr
      dsimp [d]
      convert this using 1; field_simp
    have hUpper : Real.log (x / y) ≤ d / y := by
      have := Real.log_le_sub_one_of_pos hr
      dsimp [d]
      convert this using 1; field_simp
    have hInvLower : y / d ≤ (Real.log (x / y))⁻¹ := by
      calc
        y / d = (d / y)⁻¹ := by rw [inv_div]
        _ ≤ (Real.log (x / y))⁻¹ := inv_anti₀ hLpos hUpper
    have hInvUpper : (Real.log (x / y))⁻¹ ≤ x / d := by
      calc
        (Real.log (x / y))⁻¹ ≤ (d / x)⁻¹ := inv_anti₀ (div_pos hd hx) hLower
        _ = x / d := by rw [inv_div]
    have hyx : y - x = -d := by dsimp [d]; ring
    have hxd : x / d = y / d + 1 := by
      have hone : (1 : ℝ) = d / d := (div_self hd.ne').symm
      rw [hone, ← add_div]
      dsimp [d]
      ring
    rw [hlog, inv_neg, hyx, div_neg, abs_le]
    constructor <;> linarith

private lemma norm_complex_log_kernel_error_le_one {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hnm : n ≠ m) :
    ‖(((Real.log m - Real.log n)⁻¹ : ℝ) : ℂ) -
        (n : ℂ) / (((m : ℤ) - (n : ℤ) : ℤ) : ℂ)‖ ≤ 1 := by
  have hreal := abs_inv_log_sub_sub_div_le_one
    (show (0 : ℝ) < n by exact_mod_cast hn)
    (show (0 : ℝ) < m by exact_mod_cast hm)
    (by exact_mod_cast hnm)
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_intCast]
  rw [← Complex.ofReal_div, ← Complex.ofReal_sub]
  rw [Complex.norm_real, Real.norm_eq_abs]
  norm_cast at hreal ⊢

private theorem logHilbertQuad_norm_le (N : ℕ) (a : ℕ → ℂ) (hN : 0 < N) :
    ‖∑ m ∈ Finset.Ioc 0 N, ∑ n ∈ Finset.Ioc 0 N,
      if n = m then (0 : ℂ) else
        conj (a n) * a m / (((Real.log m - Real.log n : ℝ) : ℂ))‖ ≤
      (5 * Real.pi + 1) * (N : ℝ) *
        ∑ n ∈ Finset.Ioc 0 N, ‖a n‖ ^ 2 := by
  let s := Finset.Ioc 0 N
  let mainQ : ℂ := ∑ m ∈ s, ∑ n ∈ s,
    if n = m then 0 else conj (a n) * a m * (n : ℂ) / (((m : ℤ) - (n : ℤ) : ℤ) : ℂ)
  let errQ : ℂ := ∑ m ∈ s, ∑ n ∈ s,
    if n = m then 0 else conj (a n) * a m *
      (((((Real.log m - Real.log n)⁻¹ : ℝ) : ℂ)) -
        (n : ℂ) / (((m : ℤ) - (n : ℤ) : ℤ) : ℂ))
  have hSplit :
      (∑ m ∈ s, ∑ n ∈ s, if n = m then (0 : ℂ) else
        conj (a n) * a m / (((Real.log m - Real.log n : ℝ) : ℂ))) = mainQ + errQ := by
    dsimp [mainQ, errQ]
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m _hm
    apply Finset.sum_congr rfl
    intro n _hn
    by_cases hnm : n = m
    · simp [hnm]
    · simp only [hnm, if_false, div_eq_mul_inv, ← Complex.ofReal_inv]
      ring
  have hErr : ‖errQ‖ ≤ (N : ℝ) * ∑ n ∈ s, ‖a n‖ ^ 2 := by
    have hterm : ∀ m ∈ s, ∀ n ∈ s,
        ‖if n = m then (0 : ℂ) else conj (a n) * a m *
          (((((Real.log m - Real.log n)⁻¹ : ℝ) : ℂ)) -
            (n : ℂ) / (((m : ℤ) - (n : ℤ) : ℤ) : ℂ))‖ ≤
          ‖a n‖ * ‖a m‖ := by
      intro m hm n hn
      by_cases hnm : n = m
      · simp [hnm, mul_nonneg]
      · simp only [hnm, if_false, norm_mul, norm_conj]
        have hnPos : 0 < n := (Finset.mem_Ioc.mp hn).1
        have hmPos : 0 < m := (Finset.mem_Ioc.mp hm).1
        have hk := norm_complex_log_kernel_error_le_one hnPos hmPos hnm
        exact (mul_le_mul_of_nonneg_left hk
          (mul_nonneg (norm_nonneg (a n)) (norm_nonneg (a m)))).trans_eq (mul_one _)
    calc
      ‖errQ‖ ≤ ∑ m ∈ s, ∑ n ∈ s, ‖a n‖ * ‖a m‖ :=
        norm_sum_le_of_le s (fun m hm => norm_sum_le_of_le s (fun n hn => hterm m hm n hn))
      _ = (∑ n ∈ s, ‖a n‖) ^ 2 := by rw [pow_two]; simp only [Finset.mul_sum, Finset.sum_mul]
      _ ≤ (s.card : ℝ) * ∑ n ∈ s, ‖a n‖ ^ 2 := sum_sq_le_card_mul_sum_sq s (fun n => ‖a n‖)
      _ = (N : ℝ) * ∑ n ∈ s, ‖a n‖ ^ 2 := by
        have hcard : s.card = N := by dsimp [s]; simp
        rw [hcard]
  let sc : ℕ → ℂ := fun n => (n : ℂ) / (N : ℂ) * a n
  have hMain : ‖mainQ‖ ≤ (5 * Real.pi) * (N : ℝ) * ∑ n ∈ s, ‖a n‖ ^ 2 := by
    let H : ℂ := ∑ m ∈ s, ∑ n ∈ s,
      if n = m then 0 else conj (sc n) * a m / (((m : ℤ) - (n : ℤ) : ℤ) : ℂ)
    have hEq : mainQ = (N : ℂ) * H := by
      dsimp [mainQ, H, sc]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _hm
      apply Finset.sum_congr rfl
      intro n _hn
      by_cases hnm : n = m
      · simp [hnm]
      · simp only [hnm, if_false, map_mul, map_div₀, map_natCast]
        have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
        field_simp
    have hHilbert := nat_hilbertForm_norm_le s sc a
    have hScL2 : (∑ n ∈ s, ‖sc n‖ ^ 2) ≤ 4 * ∑ n ∈ s, ‖a n‖ ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro n hn
      have hNR : (0 : ℝ) < N := by exact_mod_cast hN
      have hnUpper : (n : ℝ) ≤ 2 * N := by have hnN := (Finset.mem_Ioc.mp hn).2; exact_mod_cast (show n ≤ 2*N by omega)
      have hratio : (n : ℝ) / (N : ℝ) ≤ 2 := by rw [div_le_iff₀ hNR]; nlinarith
      have hratioNonneg : 0 ≤ (n : ℝ) / (N : ℝ) := by positivity
      have hnormRatio : ‖(n : ℂ) / (N : ℂ)‖ = (n : ℝ) / (N : ℝ) := by
        rw [norm_div, Complex.norm_natCast, Complex.norm_natCast]
      dsimp [sc]
      rw [norm_mul, hnormRatio]
      have hrsq : ((n : ℝ) / (N : ℝ)) ^ 2 ≤ 4 := by nlinarith
      calc
        ((n : ℝ) / (N : ℝ) * ‖a n‖) ^ 2 = ((n : ℝ) / (N : ℝ)) ^ 2 * ‖a n‖ ^ 2 := by ring
        _ ≤ 4 * ‖a n‖ ^ 2 := mul_le_mul_of_nonneg_right hrsq (sq_nonneg ‖a n‖)
    have hH : ‖H‖ ≤ 5 * Real.pi * ∑ n ∈ s, ‖a n‖ ^ 2 := by
      calc
        ‖H‖ ≤ Real.pi * ((∑ n ∈ s, ‖sc n‖ ^ 2) + ∑ n ∈ s, ‖a n‖ ^ 2) := hHilbert
        _ ≤ Real.pi * (4 * (∑ n ∈ s, ‖a n‖ ^ 2) + ∑ n ∈ s, ‖a n‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add hScL2 le_rfl) Real.pi_pos.le
        _ = 5 * Real.pi * ∑ n ∈ s, ‖a n‖ ^ 2 := by ring
    rw [hEq, norm_mul, Complex.norm_natCast]
    calc
      (N : ℝ) * ‖H‖ ≤ (N : ℝ) * (5 * Real.pi * ∑ n ∈ s, ‖a n‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg N)
      _ = (5 * Real.pi) * (N : ℝ) * ∑ n ∈ s, ‖a n‖ ^ 2 := by ring
  change ‖∑ m ∈ s, ∑ n ∈ s, _‖ ≤ (5 * Real.pi + 1) * (N : ℝ) * ∑ n ∈ s, ‖a n‖ ^ 2
  rw [hSplit]
  calc
    ‖mainQ + errQ‖ ≤ ‖mainQ‖ + ‖errQ‖ := norm_add_le _ _
    _ ≤ (5 * Real.pi) * (N : ℝ) * ∑ n ∈ s, ‖a n‖ ^ 2 +
        (N : ℝ) * ∑ n ∈ s, ‖a n‖ ^ 2 := add_le_add hMain hErr
    _ = (5 * Real.pi + 1) * (N : ℝ) * ∑ n ∈ s, ‖a n‖ ^ 2 := by ring

private lemma integral_conj_dirichlet_term_mul_dirichlet_term
    (T : ℝ) (a : ℕ → ℂ) {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    (∫ t : ℝ in 0..T,
      conj (a n * Complex.exp (-(Complex.I * (t : ℂ) * (Real.log n : ℂ)))) *
        (a m * Complex.exp (-(Complex.I * (t : ℂ) * (Real.log m : ℂ))))) =
      if n = m then (T : ℂ) * (conj (a n) * a n) else
        Complex.I *
          (conj (a n * Complex.exp (-(Complex.I * (T : ℂ) * (Real.log n : ℂ)))) *
            (a m * Complex.exp (-(Complex.I * (T : ℂ) * (Real.log m : ℂ)))) -
              conj (a n) * a m) /
            ((Real.log m - Real.log n : ℝ) : ℂ) := by
  by_cases hnm : n = m
  · subst m
    simp only [if_pos]
    have hpoint : ∀ t : ℝ,
        conj (a n * Complex.exp (-(Complex.I * (t : ℂ) * (Real.log n : ℂ)))) *
          (a n * Complex.exp (-(Complex.I * (t : ℂ) * (Real.log n : ℂ)))) =
        conj (a n) * a n := by
      intro t
      rw [map_mul, ← Complex.exp_conj]
      simp only [map_neg, map_mul, conj_I, conj_ofReal]
      rw [show -(-Complex.I * (t : ℂ) * (Real.log n : ℂ)) =
          Complex.I * (t : ℂ) * (Real.log n : ℂ) by ring]
      rw [show conj (a n) * Complex.exp (Complex.I * (t : ℂ) * (Real.log n : ℂ)) *
          (a n * Complex.exp (-(Complex.I * (t : ℂ) * (Real.log n : ℂ)))) =
        (conj (a n) * a n) *
          (Complex.exp (Complex.I * (t : ℂ) * (Real.log n : ℂ)) *
            Complex.exp (-(Complex.I * (t : ℂ) * (Real.log n : ℂ)))) by ring]
      rw [show Complex.exp (Complex.I * (t : ℂ) * (Real.log n : ℂ)) *
          Complex.exp (-(Complex.I * (t : ℂ) * (Real.log n : ℂ))) = 1 by
        rw [← Complex.exp_add]; simp]
      simp
    simp_rw [hpoint]
    rw [intervalIntegral.integral_const, sub_zero]
    exact Complex.real_smul
  · simp only [if_neg hnm]
    have hlogne : Real.log n - Real.log m ≠ 0 := by
      rw [sub_ne_zero]
      exact ne_of_apply_ne Real.exp (by
        simpa [Real.exp_log (show (0 : ℝ) < n by exact_mod_cast hn),
          Real.exp_log (show (0 : ℝ) < m by exact_mod_cast hm)] using hnm)
    let c : ℂ := Complex.I * ((Real.log n - Real.log m : ℝ) : ℂ)
    have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hlogne)
    have hpoint : ∀ t : ℝ,
        conj (a n * Complex.exp (-(Complex.I * (t : ℂ) * (Real.log n : ℂ)))) *
          (a m * Complex.exp (-(Complex.I * (t : ℂ) * (Real.log m : ℂ)))) =
        (conj (a n) * a m) * Complex.exp (c * (t : ℂ)) := by
      intro t
      rw [map_mul, ← Complex.exp_conj]
      simp only [map_neg, map_mul, conj_I, conj_ofReal]
      rw [show -(-Complex.I * (t : ℂ) * (Real.log n : ℂ)) =
          Complex.I * (t : ℂ) * (Real.log n : ℂ) by ring]
      rw [show conj (a n) * Complex.exp (Complex.I * (t : ℂ) * (Real.log n : ℂ)) *
          (a m * Complex.exp (-(Complex.I * (t : ℂ) * (Real.log m : ℂ)))) =
        (conj (a n) * a m) *
          (Complex.exp (Complex.I * (t : ℂ) * (Real.log n : ℂ)) *
            Complex.exp (-(Complex.I * (t : ℂ) * (Real.log m : ℂ)))) by ring]
      rw [← Complex.exp_add]
      congr 1
      dsimp [c]
      push_cast
      ring_nf
    simp_rw [hpoint]
    rw [intervalIntegral.integral_const_mul (conj (a n) * a m), integral_exp_mul_complex hc]
    dsimp [c]
    simp only [mul_zero, Complex.exp_zero]
    have hdiff : (((Real.log m - Real.log n : ℝ) : ℂ)) =
        -(((Real.log n - Real.log m : ℝ) : ℂ)) := by push_cast; ring
    rw [hdiff, div_neg]
    have hdC : (((Real.log n - Real.log m : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast hlogne
    field_simp [hdC, Complex.I_ne_zero]
    rw [Complex.I_sq]
    ring

private theorem integral_norm_sq_dirichletTime_le (N : ℕ) (T : ℝ) (a : ℕ → ℂ)
    (hN : 0 < N) (hT : 0 ≤ T) :
    (∫ t : ℝ in 0..T,
      ‖∑ n ∈ Finset.Ioc 0 N,
        a n * Complex.exp (-(Complex.I * (t : ℂ) * (Real.log n : ℂ)))‖ ^ 2) ≤
      (T + 2 * (5 * Real.pi + 1) * (N : ℝ)) *
        ∑ n ∈ Finset.Ioc 0 N, ‖a n‖ ^ 2 := by
  let s := Finset.Ioc 0 N
  let dirT : ℝ → ℂ := fun t =>
    ∑ n ∈ s, a n * Complex.exp (-(Complex.I * (t : ℂ) * (Real.log n : ℂ)))
  let tw : ℕ → ℂ := fun n =>
    a n * Complex.exp (-(Complex.I * (T : ℂ) * (Real.log n : ℂ)))
  let quad : (ℕ → ℂ) → ℂ := fun c =>
    ∑ m ∈ s, ∑ n ∈ s, if n = m then 0 else
      conj (c n) * c m / (((Real.log m - Real.log n : ℝ) : ℂ))
  let S : ℝ := ∑ n ∈ s, ‖a n‖ ^ 2
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hcast : (((∫ t : ℝ in 0..T, ‖dirT t‖ ^ 2) : ℝ) : ℂ) =
      (T : ℂ) * (∑ n ∈ s, conj (a n) * a n) + Complex.I * (quad tw - quad a) := by
    rw [← intervalIntegral.integral_ofReal]
    have hpoint : ∀ t : ℝ, ((‖dirT t‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ s, ∑ n ∈ s,
          conj (a n * Complex.exp (-(Complex.I * (t : ℂ) * (Real.log n : ℂ)))) *
            (a m * Complex.exp (-(Complex.I * (t : ℂ) * (Real.log m : ℂ)))) := by
      intro t
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
      dsimp [dirT]
      simp only [map_sum, Finset.sum_mul, Finset.mul_sum]
    simp_rw [hpoint]
    rw [intervalIntegral.integral_finsetSum]
    · rw [show (∑ m ∈ s, ∫ t : ℝ in 0..T, ∑ n ∈ s,
          conj (a n * Complex.exp (-(Complex.I * (t : ℂ) * (Real.log n : ℂ)))) *
            (a m * Complex.exp (-(Complex.I * (t : ℂ) * (Real.log m : ℂ))))) =
          ∑ m ∈ s, ∑ n ∈ s, ∫ t : ℝ in 0..T,
            conj (a n * Complex.exp (-(Complex.I * (t : ℂ) * (Real.log n : ℂ)))) *
              (a m * Complex.exp (-(Complex.I * (t : ℂ) * (Real.log m : ℂ)))) by
        apply Finset.sum_congr rfl
        intro m _hm
        exact intervalIntegral.integral_finsetSum (fun n _hn => by
          apply Continuous.intervalIntegrable
          fun_prop)]
      rw [show (∑ m ∈ s, ∑ n ∈ s, ∫ t : ℝ in 0..T,
          conj (a n * Complex.exp (-(Complex.I * (t : ℂ) * (Real.log n : ℂ)))) *
            (a m * Complex.exp (-(Complex.I * (t : ℂ) * (Real.log m : ℂ))))) =
          ∑ m ∈ s, ∑ n ∈ s, (
            (if n = m then (T : ℂ) * (conj (a n) * a n) else 0) +
            (if n = m then 0 else Complex.I * (conj (tw n) * tw m) /
              ((Real.log m - Real.log n : ℝ) : ℂ)) -
            (if n = m then 0 else Complex.I * (conj (a n) * a m) /
              ((Real.log m - Real.log n : ℝ) : ℂ))) by
        apply Finset.sum_congr rfl
        intro m hm
        apply Finset.sum_congr rfl
        intro n hn
        rw [integral_conj_dirichlet_term_mul_dirichlet_term T a
          ((Finset.mem_Ioc.mp hn).1)
          ((Finset.mem_Ioc.mp hm).1)]
        dsimp [tw]
        by_cases hnm : n = m
        · simp [hnm]
        · simp [hnm]; ring]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, quad,
        Finset.mul_sum, mul_sub]
      have hdiag : (∑ m ∈ s, ∑ n ∈ s, if n = m then (T : ℂ) * (conj (a n) * a n) else 0) =
          ∑ m ∈ s, (T : ℂ) * (conj (a m) * a m) := by
        apply Finset.sum_congr rfl
        intro m hm
        calc
          (∑ n ∈ s, if n = m then (T : ℂ) * (conj (a n) * a n) else 0) =
              ∑ n ∈ s, if n = m then (T : ℂ) * (conj (a m) * a m) else 0 := by
            apply Finset.sum_congr rfl
            intro n _hn
            by_cases hnm : n = m <;> simp [hnm]
          _ = (T : ℂ) * (conj (a m) * a m) := by simp [hm]
      rw [hdiag]
      simp only [mul_ite]
      ring_nf
    · intro m _hm
      apply Continuous.intervalIntegrable
      fun_prop
  have hdiag : ‖(T : ℂ) * ∑ n ∈ s, conj (a n) * a n‖ = T * S := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hT]
    have hsum : (∑ n ∈ s, conj (a n) * a n) = (S : ℂ) := by
      dsimp [S]
      push_cast
      apply Finset.sum_congr rfl
      intro n _hn
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      exact map_pow Complex.ofRealHom ‖a n‖ 2
    rw [hsum, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hS]
  have htwist : ∑ n ∈ s, ‖tw n‖ ^ 2 = S := by
    dsimp [S, tw]
    apply Finset.sum_congr rfl
    intro n _hn
    rw [norm_mul, Complex.norm_exp]
    have hre : (-(Complex.I * (T : ℂ) * (Real.log n : ℂ))).re = 0 := by
      simp only [Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hre, Real.exp_zero, mul_one]
  have hoff : ‖Complex.I * (quad tw - quad a)‖ ≤ 2 * (5 * Real.pi + 1) * (N : ℝ) * S := by
    rw [norm_mul, Complex.norm_I, one_mul]
    calc
      ‖quad tw - quad a‖ ≤ ‖quad tw‖ + ‖quad a‖ := norm_sub_le _ _
      _ ≤ (5 * Real.pi + 1) * (N : ℝ) * S + (5 * Real.pi + 1) * (N : ℝ) * S :=
        add_le_add (by simpa [quad, s, htwist] using logHilbertQuad_norm_le N tw hN)
          (by simpa [quad, s, S] using logHilbertQuad_norm_le N a hN)
      _ = 2 * (5 * Real.pi + 1) * (N : ℝ) * S := by ring
  let L : ℝ := ∫ t : ℝ in 0..T, ‖dirT t‖ ^ 2
  change L ≤ (T + 2 * (5 * Real.pi + 1) * (N : ℝ)) * S
  calc
    L ≤ |L| := le_abs_self L
    _ = ‖(L : ℂ)‖ := (Complex.norm_real L).symm
    _ = ‖(T : ℂ) * (∑ n ∈ s, conj (a n) * a n) + Complex.I * (quad tw - quad a)‖ := by
      dsimp [L]
      rw [hcast]
    _ ≤ ‖(T : ℂ) * ∑ n ∈ s, conj (a n) * a n‖ + ‖Complex.I * (quad tw - quad a)‖ :=
      norm_add_le _ _
    _ ≤ T * S + 2 * (5 * Real.pi + 1) * (N : ℝ) * S := add_le_add (le_of_eq hdiag) hoff
    _ = (T + 2 * (5 * Real.pi + 1) * (N : ℝ)) * S := by ring

private lemma nat_cpow_neg_mul_I_eq (n : ℕ) (t : ℝ) (hn : 0 < n) :
    (n : ℂ) ^ (-(t : ℂ) * Complex.I) =
      Complex.exp (-(Complex.I * (t : ℂ) * (Real.log n : ℂ))) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn.ne')]
  rw [← Complex.natCast_log]
  congr 1
  ring

end
open scoped BigOperators Interval
theorem OMA.solution : OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by

  refine ⟨4 * (1 + 4 * (5 * Real.pi + 1)), by positivity, ?_⟩
  intro X h hX hh a ha D T hT
  have hx : 0 < X := by linarith
  have ht : 0 < T := hx.trans_le hT
  have hh' : 0 < h := by linarith
  let N := ⌊2 * X⌋₊
  have hN : 0 < N := Nat.floor_pos.mpr (by linarith)
  have hNX : (N : ℝ) ≤ 2 * X := Nat.floor_le (by positivity)
  let S := Finset.Icc ⌈X⌉₊ N
  have sub : S ⊆ Finset.Ioc 0 N := by
    intro n hn
    obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp hn
    exact Finset.mem_Ioc.mpr ⟨(Nat.ceil_pos.mpr hx).trans_le hl, hr⟩
  -- Translate any interval of length T by twisting the supported coefficients.
  have band (u : ℝ) : (∫ t in u..T + u, ‖D t‖ ^ 2) ≤
      (T + 2 * (5 * Real.pi + 1) * N) * (2 / X) := by
    let b : ℕ → ℂ := fun n => if n ∈ S then a n / (n : ℂ) *
      Complex.exp (-(Complex.I * (u : ℂ) * (Real.log n : ℂ))) else 0
    have eq (t : ℝ) : D (t + u) = ∑ n ∈ Finset.Ioc 0 N, b n *
        Complex.exp (-(Complex.I * (t : ℂ) * (Real.log n : ℂ))) := by
      rw [← Finset.sum_subset sub (fun n _ hn => by simp [b, hn])]
      apply Finset.sum_congr rfl
      intro n hn
      change n ∈ S at hn
      have hn' := (Finset.mem_Ioc.mp (sub hn)).1
      have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn'.ne'
      rw [show -(1 + ((t + u : ℝ) : ℂ) * Complex.I) =
        (-1 : ℂ) + -((t + u : ℝ) : ℂ) * Complex.I by ring,
        Complex.cpow_add _ _ hn0, Complex.cpow_neg, Complex.cpow_one,
        nat_cpow_neg_mul_I_eq n (t + u) hn']
      simp only [b, if_pos hn, div_eq_mul_inv, Complex.ofReal_add, mul_assoc, ← Complex.exp_add]
      ring_nf
    have energy : ∑ n ∈ Finset.Ioc 0 N, ‖b n‖ ^ 2 ≤ 2 / X := by
      calc
        _ ≤ ∑ _n ∈ Finset.Ioc 0 N, (1 / X) ^ 2 := by
          apply Finset.sum_le_sum
          intro n _
          apply pow_le_pow_left₀ (norm_nonneg _)
          by_cases hn : n ∈ S
          · have hxn : X ≤ (n : ℝ) := (Nat.le_ceil X).trans
              (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).1)
            simp only [b, if_pos hn, norm_mul, norm_div, Complex.norm_natCast,
              Complex.norm_exp, Complex.neg_re, Complex.mul_re, Complex.mul_im,
              Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
              zero_mul, mul_zero, sub_zero, neg_zero, Real.exp_zero, mul_one]
            exact div_le_div₀ zero_le_one (ha n) hx hxn
          · simp [b, hn, hx.le]
        _ = (N : ℝ) * (1 / X) ^ 2 := by simp [nsmul_eq_mul]
        _ ≤ (2 * X) * (1 / X) ^ 2 := by gcongr
        _ = 2 / X := by field_simp
    have hm := integral_norm_sq_dirichletTime_le N T b hN ht.le
    simp_rw [← eq] at hm
    rw [intervalIntegral.integral_comp_add_right (fun x => ‖D x‖ ^ 2) u, zero_add] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left energy (by positivity))
  have pos := band T
  have neg := band (-(2 * T))
  rw [← two_mul] at pos
  rw [show T + -(2 * T) = -T by ring] at neg
  have hNT : (N : ℝ) ≤ 2 * T := hNX.trans (by linarith)
  refine (mul_le_mul_of_nonneg_left (add_le_add pos neg) (by positivity : 0 ≤ X / (h * T))).trans ?_
  calc
    _ ≤ X / (h * T) * ((T + 2 * (5 * Real.pi + 1) * (2 * T)) * (2 / X) +
        (T + 2 * (5 * Real.pi + 1) * (2 * T)) * (2 / X)) := by gcongr
    _ = _ := by field_simp; ring
