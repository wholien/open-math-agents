import OMAReductions.R_mo_25661_R1_H1_R1
import Mathlib

-- Credit: @wholien
open Finset

/- For a positive sum of radicals equal to one, each conjugate of a term has
the same modulus. The real parts can only sum to one if every term is fixed. -/
private lemma rational_terms (s : Finset ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i)
    (h : ∑ i ∈ s, x i = 1) (d : ℕ) (hd : 0 < d)
    (hp : ∀ i, ∃ q : ℚ, (x i) ^ d = q) (j : ℕ) (hj : j ∈ s) :
    ∃ q : ℚ, (q : ℝ) = x j := by
  let K := algebraicClosure ℚ ℂ
  let : IsAlgClosure ℚ K := algebraicClosure.isAlgClosure ℚ ℂ
  let : IsGalois ℚ K := IsGalois.mk
  let y : ℕ → K := fun i => ⟨x i, by
    apply mem_algebraicClosure_iff.mpr
    apply IsAlgebraic.of_pow hd
    obtain ⟨q, hq⟩ := hp i
    rw [← Complex.ofReal_pow, hq, Complex.ofReal_ratCast]
    exact isAlgebraic_algebraMap (A := ℂ) q⟩
  have hy : ∑ i ∈ s, y i = 1 := by
    apply K.val.injective
    rw [map_sum, map_one]
    change ∑ i ∈ s, (x i : ℂ) = 1
    exact_mod_cast h
  suffices y j ∈ Set.range (algebraMap ℚ K) by
    obtain ⟨q, hq⟩ := this
    refine ⟨q, Complex.ofReal_injective ?_⟩
    simpa using congrArg K.val hq
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
  intro σ
  let z (i : ℕ) := K.val (σ (y i))
  have hz (i : ℕ) : ‖z i‖ = x i := by
    obtain ⟨q, hq⟩ := hp i
    have hi : y i ^ d = algebraMap ℚ K q := by
      apply K.val.injective
      simp [y, ← Complex.ofReal_pow, hq]
    apply (pow_left_inj₀ (norm_nonneg _) (hx i) hd.ne').mp
    rw [← norm_pow, show z i ^ d = (x i : ℂ) ^ d from by
      unfold z
      rw [← map_pow, ← map_pow, hi, AlgEquiv.commutes, ← hi, map_pow]; rfl]
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hx i)]
  have hre : (z j).re = x j := by
    have hs : ∑ i ∈ s, z i = 1 := by
      unfold z
      rw [← map_sum, ← map_sum, hy, map_one, map_one]
    refine (sum_eq_sum_iff_of_le (s := s) (f := fun i => (z i).re) (g := x)
      (fun i _ => (Complex.re_le_norm _).trans_eq (hz i))).mp ?_ j hj
    rw [← Complex.re_sum, hs, h, Complex.one_re]
  apply K.val.injective
  change z j = (x j : ℂ)
  exact Complex.ext hre (Complex.abs_re_eq_norm.mp (by rw [hre, abs_of_nonneg (hx j), hz]))

/- For fixed exponent e, carry the sum for 1,...,m-1 to the next test. -/
private def scan (e : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n+1, m, s => (s != m^e) && scan e n (m+1) (s + m^e)

private lemma scan_sound (e n m t : ℕ) (hm : 1 ≤ m) (ht : m ≤ t) (hu : t < m+n)
    (h : scan e n m (∑ a ∈ range (m-1), (a+1)^e) = true) :
    ∑ a ∈ range (t-1), (a+1)^e ≠ t^e := by
  induction n generalizing m with
  | zero => omega
  | succ n ih =>
    simp only [scan, Bool.and_eq_true, bne_iff_ne] at h
    rcases ht.eq_or_lt with rfl | lt
    · exact h.1
    apply ih (m+1) (by omega) lt (by omega)
    rw [show m+1-1 = (m-1)+1 by omega, sum_range_succ, Nat.sub_add_cancel hm]
    exact h.2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private lemma checked : (List.range 298).all (fun i => scan (i+2) 300 1 0) = true := by
  decide +kernel

private lemma exponent_integral {m : ℕ} (hm : 4 ≤ m) {k : ℝ}
    (h : (∑ a ∈ range (m-1), ((a : ℝ)+1)^k) = (m : ℝ)^k)
    (n d : ℕ) (hd : 0 < d) (hk : k * d = n) : ∃ e : ℕ, k = e := by
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  let x (a : ℕ) := ((a : ℝ)+1)^k / (m : ℝ)^k
  have hs : ∑ a ∈ range (m-1), x a = 1 := by
    unfold x
    rw [← sum_div, h, div_self (by positivity)]
  have hp (i : ℕ) : ∃ q : ℚ, x i ^ d = q := by
    refine ⟨((i : ℚ)+1)^n / (m : ℚ)^n, ?_⟩
    unfold x
    rw [div_pow, ← Real.rpow_mul_natCast (by positivity), ← Real.rpow_mul_natCast hm0.le, hk]
    simp
  have ht := rational_terms _ x (fun i => by unfold x; positivity) hs d hd hp
  obtain ⟨q, hq⟩ := ht 0 (mem_range.mpr (by omega))
  obtain ⟨r, hr⟩ := ht 1 (mem_range.mpr (by omega))
  have rat : ¬ Irrational ((2 : ℝ)^k) := by
    intro irr
    apply irr
    refine ⟨r/q, ?_⟩
    rw [Rat.cast_div, hr, hq]
    simp only [x, Nat.cast_zero, Nat.cast_one, zero_add, one_add_one_eq_two, Real.one_rpow]
    field_simp
  have hdiv : d ∣ n := by
    by_contra bad
    apply rat
    apply irrational_nrt_of_n_not_dvd_multiplicity d (m := (2 : ℤ)^n) (by positivity) 2
    · rw [← Real.rpow_mul_natCast (by norm_num), hk]; simp
    · change multiplicity (2 : ℤ) (2 ^ n) % d ≠ 0
      rw [multiplicity_pow_self_of_prime (show Prime (2 : ℤ) by norm_num)]
      exact fun he => bad (Nat.dvd_of_mod_eq_zero he)
  obtain ⟨e, rfl⟩ := hdiv
  refine ⟨e, mul_right_cancel₀ (show (d : ℝ) ≠ 0 by positivity) ?_⟩
  rw [hk, Nat.cast_mul, mul_comm]

theorem OMA.solution : OMA.R_mo_25661_R1_H1_R1.H1 := by
  intro m hmax hm k hk h r hr hr1 he
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hk' := (div_eq_iff hm0.ne').mp he
  have hklt : k < m := by
    rw [hk']
    exact mul_lt_of_lt_one_left hm0 (by exact_mod_cast hr1)
  obtain ⟨e, rfl⟩ := exponent_integral hm h (r.num.natAbs * m) r.den r.den_pos (by
    rw [hk', Rat.cast_def, Nat.cast_mul, Nat.cast_natAbs, abs_of_pos (Rat.num_pos.mpr hr)]
    have hd : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_ne_zero
    field_simp)
  have he2 : 1 < e := by exact_mod_cast hk
  have hem : e < m := by exact_mod_cast hklt
  have hc := List.all_eq_true.mp checked (e-2) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel he2] at hc
  apply scan_sound e 300 1 m (by decide) (by omega) (by omega) (by simpa using hc)
  change (∑ a ∈ range (m-1), ((a : ℝ)+1)^(e : ℝ)) = (m : ℝ)^(e : ℝ) at h
  simp only [Real.rpow_natCast] at h
  exact_mod_cast h
