import OMAReductions.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1

/-
Proof of `Bugeaud32.adamczewski_faverjon.R1.H2.R1.H1.R1.H3`:
algebraic independence of bounded-coefficient power series in disjoint variables
on the open unit polydisc `(-1, 1)^ι`.

We reduce to `ι = Fin n` and induct on `n`. At the inductive step `n + 1`, we split
off the last pair of variables `(z_last, y_last)`, expand each `MvPolynomial (Fin 2) ℚ`
coefficient as a 1D formal power series over `ℚ` converging absolutely on `(-1, 1)`,
apply 1D power series uniqueness to each fixed `z' ∈ (-1, 1)^n` to get rational
polynomial relations in `n` variables for every power series degree `m`, conclude they
vanish by the induction hypothesis, and finish via 1-variable transcendence for the
last coordinate.
-/

-- Step Bugeaud32.adamczewski_faverjon.R1.H2.R1.H1.R1.H3: hypothesis H3 of reduction Bugeaud32.adamczewski_faverjon.R1.H2.R1.H1.R1
-- Credit: @wholien

section Bugeaud32H3

open Finset

private lemma summable_norm_antidiagonal_mul {f g : ℕ → ℝ}
    (hf : Summable fun n => ‖f n‖) (hg : Summable fun n => ‖g n‖) :
    Summable fun n => ‖∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, f kl.1 * g kl.2‖ := by
  have hbound : Summable fun n =>
      ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, ‖f kl.1‖ * ‖g kl.2‖ := by
    refine summable_of_sum_le (c := (∑' k, ‖f k‖) * (∑' l, ‖g l‖))
      (fun n => Finset.sum_nonneg fun kl _ => by positivity) (fun s => ?_)
    let N := s.sup id
    have hs_sub : s ⊆ Finset.range (N + 1) := by
      intro n hn
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))
    have h1 :
        ∑ n ∈ s, ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, ‖f kl.1‖ * ‖g kl.2‖ ≤
          ∑ n ∈ Finset.range (N + 1),
            ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, ‖f kl.1‖ * ‖g kl.2‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun n _ _ =>
        Finset.sum_nonneg fun kl _ => by positivity
    have h2 :
        ∑ n ∈ Finset.range (N + 1),
            ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, ‖f kl.1‖ * ‖g kl.2‖ ≤
          ∑ kl ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1), ‖f kl.1‖ * ‖g kl.2‖ := by
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun kl _ _ => by positivity)
        intro kl hkl
        rcases Finset.mem_biUnion.mp hkl with ⟨n, hn, hkl_n⟩
        have hsum : kl.1 + kl.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hkl_n
        have hn' := Finset.mem_range.mp hn
        exact Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
      · intro n₁ _ n₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro kl h1 h2
        have e1 : kl.1 + kl.2 = n₁ := Finset.HasAntidiagonal.mem_antidiagonal.mp h1
        have e2 : kl.1 + kl.2 = n₂ := Finset.HasAntidiagonal.mem_antidiagonal.mp h2
        exact hne (e1.symm.trans e2)
    have h3 :
        ∑ kl ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1), ‖f kl.1‖ * ‖g kl.2‖ =
          (∑ k ∈ Finset.range (N + 1), ‖f k‖) * (∑ l ∈ Finset.range (N + 1), ‖g l‖) := by
      rw [Finset.sum_product, Finset.sum_mul_sum]
    have h4 :
        (∑ k ∈ Finset.range (N + 1), ‖f k‖) * (∑ l ∈ Finset.range (N + 1), ‖g l‖) ≤
          (∑' k, ‖f k‖) * (∑' l, ‖g l‖) := by
      refine mul_le_mul
        (hf.sum_le_tsum (Finset.range (N + 1)) fun k _ => norm_nonneg _)
        (hg.sum_le_tsum (Finset.range (N + 1)) fun l _ => norm_nonneg _)
        (Finset.sum_nonneg fun l _ => norm_nonneg _)
        (tsum_nonneg fun k => norm_nonneg _)
    linarith
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hbound
  calc
    ‖∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, f kl.1 * g kl.2‖
        ≤ ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, ‖f kl.1 * g kl.2‖ := norm_sum_le _ _
    _ = ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, ‖f kl.1‖ * ‖g kl.2‖ := by
        refine Finset.sum_congr rfl fun kl _ => norm_mul _ _

private lemma eval_eq_tsum_powerSeries (b : ℕ → ℕ) (B : ℕ) (hb : ∀ k, b k ≤ B) :
    let f : ℝ → ℝ := fun t => ∑' k : ℕ, (b k : ℝ) * t ^ k
    let Φ : MvPolynomial (Fin 2) ℚ →+* PowerSeries ℚ :=
      MvPolynomial.eval₂Hom PowerSeries.C ![PowerSeries.X, PowerSeries.mk fun k => (b k : ℚ)]
    ∀ (R : MvPolynomial (Fin 2) ℚ) (t : ℝ), |t| < 1 →
      Summable (fun m : ℕ => ‖((PowerSeries.coeff m (Φ R) : ℚ) : ℝ) * t ^ m‖) ∧
      (∑' m : ℕ, ((PowerSeries.coeff m (Φ R) : ℚ) : ℝ) * t ^ m) =
        MvPolynomial.aeval ![t, f t] R := by
  intro f Φ R
  have hmul : ∀ (φ ψ : PowerSeries ℚ) (v w : ℝ) (t : ℝ),
      Summable (fun m : ℕ => ‖((PowerSeries.coeff m φ : ℚ) : ℝ) * t ^ m‖) →
      (∑' m : ℕ, ((PowerSeries.coeff m φ : ℚ) : ℝ) * t ^ m) = v →
      Summable (fun m : ℕ => ‖((PowerSeries.coeff m ψ : ℚ) : ℝ) * t ^ m‖) →
      (∑' m : ℕ, ((PowerSeries.coeff m ψ : ℚ) : ℝ) * t ^ m) = w →
      Summable (fun m : ℕ => ‖((PowerSeries.coeff m (φ * ψ) : ℚ) : ℝ) * t ^ m‖) ∧
      (∑' m : ℕ, ((PowerSeries.coeff m (φ * ψ) : ℚ) : ℝ) * t ^ m) = v * w := by
    intro φ ψ v w t hφs hφe hψs hψe
    have hcoeff : ∀ m : ℕ,
        ((PowerSeries.coeff m (φ * ψ) : ℚ) : ℝ) * t ^ m =
          ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal m,
            (((PowerSeries.coeff kl.1 φ : ℚ) : ℝ) * t ^ kl.1) *
              (((PowerSeries.coeff kl.2 ψ : ℚ) : ℝ) * t ^ kl.2) := by
      intro m
      rw [PowerSeries.coeff_mul, Rat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun kl hkl => ?_
      have hadd : kl.1 + kl.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hkl
      rw [Rat.cast_mul, ← hadd, pow_add]
      ring
    have h1 := summable_norm_antidiagonal_mul hφs hψs
    have h2 := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hφs hψs
    refine ⟨h1.congr fun m => congrArg norm (hcoeff m).symm, ?_⟩
    rw [tsum_congr hcoeff, ← h2, hφe, hψe]
  induction R using MvPolynomial.induction_on with
  | C q =>
    intro t _
    have hterm : ∀ m : ℕ, ((PowerSeries.coeff m (Φ (MvPolynomial.C q)) : ℚ) : ℝ) * t ^ m =
        if m = 0 then (q : ℝ) else 0 := by
      intro m
      simp only [Φ, MvPolynomial.eval₂Hom_C, PowerSeries.coeff_C]
      split_ifs with hm
      · subst hm; simp
      · simp
    refine ⟨?_, ?_⟩
    · refine summable_of_ne_finset_zero (s := {0}) fun m hm => ?_
      have hm0 : m ≠ 0 := by simpa using hm
      rw [hterm m, if_neg hm0, norm_zero]
    · simp_rw [hterm]
      rw [tsum_eq_single 0 (fun m hm => if_neg hm)]
      simp
  | add P Q ihP ihQ =>
    intro t ht
    obtain ⟨hPs, hPe⟩ := ihP t ht
    obtain ⟨hQs, hQe⟩ := ihQ t ht
    have hterm : ∀ m : ℕ,
        ((PowerSeries.coeff m (Φ (P + Q)) : ℚ) : ℝ) * t ^ m =
          ((PowerSeries.coeff m (Φ P) : ℚ) : ℝ) * t ^ m +
            ((PowerSeries.coeff m (Φ Q) : ℚ) : ℝ) * t ^ m := by
      intro m
      rw [map_add, map_add, Rat.cast_add, add_mul]
    simp_rw [hterm]
    refine ⟨?_, ?_⟩
    · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun m => norm_add_le _ _) (hPs.add hQs)
    · rw [hPs.of_norm.tsum_add hQs.of_norm, hPe, hQe, map_add]
  | mul_X P i ihP =>
    intro t ht
    obtain ⟨hPs, hPe⟩ := ihP t ht
    rw [map_mul, map_mul]
    refine hmul (Φ P) (Φ (MvPolynomial.X i)) (MvPolynomial.aeval ![t, f t] P)
      (MvPolynomial.aeval ![t, f t] (MvPolynomial.X i)) t hPs hPe ?_ ?_
    · fin_cases i
      · refine summable_of_ne_finset_zero (s := {1}) fun m hm => ?_
        have hm1 : m ≠ 1 := by simpa using hm
        simp [Φ, MvPolynomial.eval₂Hom_X', PowerSeries.coeff_X, hm1]
      · have hgeo : Summable (fun m : ℕ => (B : ℝ) * |t| ^ m) :=
          (summable_geometric_of_lt_one (abs_nonneg t) ht).mul_left (B : ℝ)
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hgeo
        have hX1 : Φ (MvPolynomial.X ⟨1, by omega⟩) = PowerSeries.mk fun k => (b k : ℚ) := by
          simp [Φ, MvPolynomial.eval₂Hom_X']
        rw [hX1, PowerSeries.coeff_mk, Rat.cast_natCast, norm_mul, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_pow, Nat.abs_cast]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb m) (pow_nonneg (abs_nonneg t) m)
    · fin_cases i
      · have hX0 : Φ (MvPolynomial.X ⟨0, by omega⟩) = PowerSeries.X := by
          simp [Φ, MvPolynomial.eval₂Hom_X']
        have hterm : ∀ m : ℕ,
            ((PowerSeries.coeff m (Φ (MvPolynomial.X ⟨0, by omega⟩)) : ℚ) : ℝ) * t ^ m =
              if m = 1 then t else 0 := by
          intro m
          rw [hX0, PowerSeries.coeff_X]
          split_ifs with hm
          · subst hm; simp
          · simp
        simp_rw [hterm]
        rw [tsum_eq_single 1 (fun m hm => if_neg hm), if_pos rfl, MvPolynomial.aeval_X]
        rfl
      · have hX1 : Φ (MvPolynomial.X ⟨1, by omega⟩) = PowerSeries.mk fun k => (b k : ℚ) := by
          simp [Φ, MvPolynomial.eval₂Hom_X']
        have hae1 :
            MvPolynomial.aeval ![t, f t] (MvPolynomial.X (⟨1, by omega⟩ : Fin 2) : MvPolynomial (Fin 2) ℚ) =
              f t := by
          simp [MvPolynomial.aeval_X]
        rw [hX1, hae1]
        simp [f, PowerSeries.coeff_mk]

private lemma powerSeries_eq_zero_of_tsum_eq_zero :
    ∀ (m : ℕ) (c : ℕ → ℝ),
      (∀ t : ℝ, |t| < 1 → Summable fun k => ‖c k * t ^ k‖) →
      (∀ t : ℝ, |t| < 1 → (∑' k : ℕ, c k * t ^ k) = 0) →
      c m = 0 := by
  intro m
  induction m with
  | zero =>
    intro c _ h0
    have h := h0 0 (by norm_num)
    rw [tsum_eq_single 0] at h
    · simpa using h
    · intro k hk
      simp [zero_pow hk]
  | succ m ih =>
    intro c hs h0
    have hc0 : c 0 = 0 := by
      have h := h0 0 (by norm_num)
      rw [tsum_eq_single 0] at h
      · simpa using h
      · intro k hk
        simp [zero_pow hk]
    let c' : ℕ → ℝ := fun k => c (k + 1)
    have hs' : ∀ t : ℝ, |t| < 1 → Summable fun k => ‖c' k * t ^ k‖ := by
      intro t ht
      by_cases ht0 : t = 0
      · subst ht0
        refine summable_of_ne_finset_zero (s := {0}) fun k hk => ?_
        have hk0 : k ≠ 0 := by simpa using hk
        simp [zero_pow hk0]
      · have hshift : Summable fun k => ‖c (k + 1) * t ^ (k + 1)‖ :=
          (hs t ht).comp_injective Nat.succ_injective
        have heq : (fun k => ‖c' k * t ^ k‖) = fun k => ‖t‖⁻¹ * ‖c (k + 1) * t ^ (k + 1)‖ := by
          ext k
          simp only [c', Real.norm_eq_abs, pow_succ, ← mul_assoc, abs_mul]
          have htabs : |t| ≠ 0 := abs_ne_zero.mpr ht0
          field_simp [htabs]
        rw [heq]
        exact hshift.mul_left ‖t‖⁻¹
    have h0_ne : ∀ t : ℝ, |t| < 1 → t ≠ 0 → (∑' k : ℕ, c' k * t ^ k) = 0 := by
      intro t ht ht0
      have h := h0 t ht
      rw [(hs t ht).of_norm.tsum_eq_zero_add, hc0, zero_mul, zero_add] at h
      have hpull : (∑' k : ℕ, c (k + 1) * t ^ (k + 1)) = t * ∑' k : ℕ, c' k * t ^ k := by
        rw [← tsum_mul_left]
        refine tsum_congr fun k => ?_
        dsimp [c']
        rw [pow_succ]
        ring
      rw [hpull] at h
      exact (mul_eq_zero.mp h).resolve_left ht0
    have hc'0 : c' 0 = 0 := by
      have hhalf : Summable fun k => ‖c' (k + 1) * (1 / 2 : ℝ) ^ k‖ := by
        have h1 : Summable fun k => ‖c' (k + 1) * (1 / 2 : ℝ) ^ (k + 1)‖ :=
          (hs' (1 / 2) (by norm_num)).comp_injective Nat.succ_injective
        have heq : (fun k => ‖c' (k + 1) * (1 / 2 : ℝ) ^ k‖) =
            fun k => (2 : ℝ) * ‖c' (k + 1) * (1 / 2 : ℝ) ^ (k + 1)‖ := by
          ext k
          rw [pow_succ, ← mul_assoc, norm_mul (c' (k + 1) * (1 / 2 : ℝ) ^ k) (1 / 2 : ℝ),
            show ‖(1 / 2 : ℝ)‖ = 1 / 2 by norm_num]
          ring
        rw [heq]
        exact h1.mul_left 2
      set K : ℝ := ∑' k : ℕ, ‖c' (k + 1) * (1 / 2 : ℝ) ^ k‖
      have hK_nonneg : 0 ≤ K := tsum_nonneg fun _ => norm_nonneg _
      have hbound : ∀ t : ℝ, 0 < t → t ≤ 1 / 2 → ‖c' 0‖ ≤ t * K := by
        intro t ht_pos ht_le
        have ht_abs : |t| < 1 := by
          rw [abs_of_pos ht_pos]
          linarith
        have hsum := h0_ne t ht_abs (ne_of_gt ht_pos)
        rw [(hs' t ht_abs).of_norm.tsum_eq_zero_add] at hsum
        simp only [pow_zero, mul_one] at hsum
        have heq : c' 0 = -(∑' k : ℕ, c' (k + 1) * t ^ (k + 1)) := eq_neg_of_add_eq_zero_left hsum
        have hs_tail : Summable fun k => ‖c' (k + 1) * t ^ (k + 1)‖ :=
          (hs' t ht_abs).comp_injective Nat.succ_injective
        have hle1 : ‖c' 0‖ ≤ ∑' k : ℕ, ‖c' (k + 1) * t ^ (k + 1)‖ := by
          rw [heq, norm_neg]
          exact norm_tsum_le_tsum_norm hs_tail
        have hle2 : (∑' k : ℕ, ‖c' (k + 1) * t ^ (k + 1)‖) ≤
            ∑' k : ℕ, t * ‖c' (k + 1) * (1 / 2 : ℝ) ^ k‖ := by
          refine hs_tail.tsum_le_tsum (fun k => ?_) (hhalf.mul_left t)
          rw [pow_succ, ← mul_assoc, norm_mul, norm_mul, norm_mul,
            Real.norm_of_nonneg (le_of_lt ht_pos)]
          have hp : ‖t ^ k‖ ≤ ‖(1 / 2 : ℝ) ^ k‖ := by
            rw [Real.norm_of_nonneg (pow_nonneg (le_of_lt ht_pos) k),
              Real.norm_of_nonneg (pow_nonneg (by norm_num) k)]
            exact pow_le_pow_left₀ (le_of_lt ht_pos) ht_le k
          have hmul_le := mul_le_mul_of_nonneg_left hp (norm_nonneg (c' (k + 1)))
          have hmul_le2 := mul_le_mul_of_nonneg_left hmul_le (le_of_lt ht_pos)
          linarith
        rw [tsum_mul_left] at hle2
        exact hle1.trans hle2
      by_contra hne
      have hpos : 0 < ‖c' 0‖ := norm_pos_iff.mpr hne
      let t : ℝ := min (1 / 2) (‖c' 0‖ / (2 * (K + 1)))
      have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
      have ht_le : t ≤ 1 / 2 := min_le_left _ _
      have ht_le2 : t ≤ ‖c' 0‖ / (2 * (K + 1)) := min_le_right _ _
      have hb := hbound t ht_pos ht_le
      have hstrict : t * K < ‖c' 0‖ := by
        have h1 : t * K ≤ (‖c' 0‖ / (2 * (K + 1))) * K :=
          mul_le_mul_of_nonneg_right ht_le2 hK_nonneg
        have h2 : (‖c' 0‖ / (2 * (K + 1))) * K < ‖c' 0‖ := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith
        exact lt_of_le_of_lt h1 h2
      linarith
    have h0' : ∀ t : ℝ, |t| < 1 → (∑' k : ℕ, c' k * t ^ k) = 0 := by
      intro t ht
      by_cases ht0 : t = 0
      · subst ht0
        rw [tsum_eq_single 0]
        · simpa using hc'0
        · intro k hk
          simp [zero_pow hk]
      · exact h0_ne t ht ht0
    exact ih c' hs' h0'

private lemma aeval_eq_eval₂Hom_sumRingEquiv {S₁ S₂ : Type} (g₁ : S₁ → ℝ) (g₂ : S₂ → ℝ)
    (P : MvPolynomial (S₁ ⊕ S₂) ℚ) :
    MvPolynomial.aeval (Sum.elim g₁ g₂) P =
      MvPolynomial.eval₂Hom (MvPolynomial.aeval g₂ : MvPolynomial S₂ ℚ →ₐ[ℚ] ℝ).toRingHom g₁
        (MvPolynomial.sumRingEquiv ℚ S₁ S₂ P) := by
  induction P using MvPolynomial.induction_on with
  | C q =>
    simp [MvPolynomial.sumRingEquiv_C]
  | add P Q ihP ihQ =>
    simp [map_add, ihP, ihQ]
  | mul_X P s ihP =>
    cases s with
    | inl s₁ =>
      simp [map_mul, MvPolynomial.sumRingEquiv_X_inl, ihP]
    | inr s₂ =>
      simp [map_mul, MvPolynomial.sumRingEquiv_X_inr, ihP]

private def splitFinSuccEquiv (n : ℕ) :
    (Fin (n + 1) ⊕ Fin (n + 1)) ≃ (Fin n ⊕ Fin n) ⊕ Fin 2 where
  toFun
    | Sum.inl i => Fin.lastCases (Sum.inr 0) (fun j => Sum.inl (Sum.inl j)) i
    | Sum.inr i => Fin.lastCases (Sum.inr 1) (fun j => Sum.inl (Sum.inr j)) i
  invFun
    | Sum.inl (Sum.inl j) => Sum.inl j.castSucc
    | Sum.inl (Sum.inr j) => Sum.inr j.castSucc
    | Sum.inr ⟨0, _⟩ => Sum.inl (Fin.last n)
    | Sum.inr ⟨1, _⟩ => Sum.inr (Fin.last n)
  left_inv x := by
    rcases x with i | i <;> refine Fin.lastCases ?_ ?_ i <;> simp
  right_inv y := by
    rcases y with (j | j) | k
    · simp
    · simp
    · fin_cases k <;> simp

private lemma main_fin :
    ∀ (n : ℕ) (a : Fin n → ℕ → ℕ),
      let F := fun i (z : ℝ) => ∑' k : ℕ, (a i k : ℝ) * z ^ k
      (∀ i, ∃ B : ℕ, ∀ k, a i k ≤ B) →
      (∀ i, ∀ R : MvPolynomial (Fin 2) ℚ,
        (∀ z : ℝ, |z| < 1 → MvPolynomial.aeval ![z, F i z] R = 0) → R = 0) →
      ∀ Q : MvPolynomial (Fin n ⊕ Fin n) ℚ,
        (∀ z : Fin n → ℝ, (∀ i, |z i| < 1) →
          MvPolynomial.aeval (Sum.elim z (fun i => F i (z i))) Q = 0) →
        Q = 0 := by
  intro n
  induction n with
  | zero =>
    intro a F _ _ Q hQ
    have h0 := hQ Fin.elim0 (fun i => Fin.elim0 i)
    rw [MvPolynomial.eq_C_of_isEmpty Q] at h0 ⊢
    rw [MvPolynomial.aeval_C] at h0
    have hc : MvPolynomial.coeff 0 Q = 0 := by
      simpa using h0
    rw [hc, map_zero]
  | succ n ih =>
    intro a F hB htrans Q hQ
    let e := splitFinSuccEquiv n
    let P : MvPolynomial (Fin n ⊕ Fin n) (MvPolynomial (Fin 2) ℚ) :=
      MvPolynomial.sumRingEquiv ℚ (Fin n ⊕ Fin n) (Fin 2) (MvPolynomial.rename e Q)
    obtain ⟨B_last, hB_last⟩ := hB (Fin.last n)
    let Φ : MvPolynomial (Fin 2) ℚ →+* PowerSeries ℚ :=
      MvPolynomial.eval₂Hom PowerSeries.C
        ![PowerSeries.X, PowerSeries.mk fun k => (a (Fin.last n) k : ℚ)]
    let Qm : ℕ → MvPolynomial (Fin n ⊕ Fin n) ℚ := fun m =>
      ∑ μ ∈ P.support,
        MvPolynomial.monomial μ (PowerSeries.coeff m (Φ (MvPolynomial.coeff μ P)))
    have hQm_zero_eval : ∀ (m : ℕ) (z' : Fin n → ℝ), (∀ j, |z' j| < 1) →
        MvPolynomial.aeval (Sum.elim z' (fun j => F j.castSucc (z' j))) (Qm m) = 0 := by
      intro m z' hz'
      let g₁ : Fin n ⊕ Fin n → ℝ := Sum.elim z' (fun j => F j.castSucc (z' j))
      let w : ((Fin n ⊕ Fin n) →₀ ℕ) → ℝ := fun μ => ∏ s ∈ μ.support, g₁ s ^ μ s
      have hQm_eval : ∀ k : ℕ, MvPolynomial.aeval g₁ (Qm k) =
          ∑ μ ∈ P.support, ((PowerSeries.coeff k (Φ (MvPolynomial.coeff μ P)) : ℚ) : ℝ) * w μ := by
        intro k
        dsimp [Qm]
        rw [map_sum]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [MvPolynomial.aeval_monomial, Finsupp.prod]
        rfl
      have htsum_eq : ∀ t : ℝ, |t| < 1 →
          Summable (fun k : ℕ => ‖MvPolynomial.aeval g₁ (Qm k) * t ^ k‖) ∧
          (∑' k : ℕ, MvPolynomial.aeval g₁ (Qm k) * t ^ k) = 0 := by
        intro t ht
        have hterm : ∀ k : ℕ, MvPolynomial.aeval g₁ (Qm k) * t ^ k =
            ∑ μ ∈ P.support,
              w μ * (((PowerSeries.coeff k (Φ (MvPolynomial.coeff μ P)) : ℚ) : ℝ) * t ^ k) := by
          intro k
          rw [hQm_eval k, Finset.sum_mul]
          refine Finset.sum_congr rfl fun μ _ => by ring
        have hμ_conv : ∀ μ ∈ P.support,
            Summable (fun k : ℕ =>
              ‖w μ * (((PowerSeries.coeff k (Φ (MvPolynomial.coeff μ P)) : ℚ) : ℝ) * t ^ k)‖) ∧
            (∑' k : ℕ, w μ * (((PowerSeries.coeff k (Φ (MvPolynomial.coeff μ P)) : ℚ) : ℝ) * t ^ k)) =
              w μ * MvPolynomial.aeval ![t, F (Fin.last n) t] (MvPolynomial.coeff μ P) := by
          intro μ _
          obtain ⟨hsμ, heμ⟩ :=
            eval_eq_tsum_powerSeries (a (Fin.last n)) B_last hB_last (MvPolynomial.coeff μ P) t ht
          refine ⟨?_, ?_⟩
          · simp_rw [norm_mul (w μ)]
            exact hsμ.mul_left ‖w μ‖
          · rw [tsum_mul_left, heμ]
        refine ⟨?_, ?_⟩
        · simp_rw [hterm]
          refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
            (fun k => norm_sum_le _ _) ?_
          exact summable_sum fun μ hμ => (hμ_conv μ hμ).1
        · simp_rw [hterm]
          rw [Summable.tsum_finsetSum (fun μ hμ => (hμ_conv μ hμ).1.of_norm)]
          have hsum_eq :
              (∑ μ ∈ P.support, ∑' k : ℕ,
                w μ * (((PowerSeries.coeff k (Φ (MvPolynomial.coeff μ P)) : ℚ) : ℝ) * t ^ k)) =
              ∑ μ ∈ P.support,
                MvPolynomial.aeval ![t, F (Fin.last n) t] (MvPolynomial.coeff μ P) * w μ := by
            refine Finset.sum_congr rfl fun μ hμ => ?_
            rw [(hμ_conv μ hμ).2, mul_comm]
          rw [hsum_eq]
          let z : Fin (n + 1) → ℝ := Fin.snoc z' t
          have hz : ∀ i : Fin (n + 1), |z i| < 1 := by
            intro i
            refine Fin.lastCases ?_ ?_ i
            · simpa [z] using ht
            · intro j; simpa [z] using hz' j
          have hQ0 := hQ z hz
          let g₂ : Fin 2 → ℝ := ![t, F (Fin.last n) t]
          have hcomp : Sum.elim g₁ g₂ ∘ e = Sum.elim z (fun i => F i (z i)) := by
            ext x
            rcases x with i | i <;> refine Fin.lastCases ?_ ?_ i
            · simp [e, splitFinSuccEquiv, g₂, z]
            · intro j; simp [e, splitFinSuccEquiv, g₁, z]
            · simp [e, splitFinSuccEquiv, g₂, z]
            · intro j; simp [e, splitFinSuccEquiv, g₁, z]
          let ev := MvPolynomial.eval₂Hom
            (MvPolynomial.aeval g₂ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] ℝ).toRingHom g₁
          have hevalP : ev P = 0 := by
            have h1 := aeval_eq_eval₂Hom_sumRingEquiv g₁ g₂ (MvPolynomial.rename e Q)
            rw [MvPolynomial.aeval_rename, hcomp] at h1
            exact h1.symm.trans hQ0
          have hP_as : ev P =
              ∑ μ ∈ P.support, MvPolynomial.aeval g₂ (MvPolynomial.coeff μ P) * w μ := by
            conv_lhs => rw [MvPolynomial.as_sum P]
            rw [map_sum]
            refine Finset.sum_congr rfl fun μ _ => ?_
            simp only [ev, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial, Finsupp.prod]
            rfl
          rw [← hP_as]
          exact hevalP
      exact powerSeries_eq_zero_of_tsum_eq_zero m
        (fun k => MvPolynomial.aeval g₁ (Qm k))
        (fun t ht => (htsum_eq t ht).1)
        (fun t ht => (htsum_eq t ht).2)
    have hQm_zero : ∀ m : ℕ, Qm m = 0 := fun m =>
      ih (fun j => a j.castSucc)
        (fun j => hB j.castSucc)
        (fun j => htrans j.castSucc)
        (Qm m) (hQm_zero_eval m)
    have hP_zero : P = 0 := by
      refine MvPolynomial.ext _ _ fun μ => ?_
      rw [MvPolynomial.coeff_zero]
      by_cases hμ : μ ∈ P.support
      · refine htrans (Fin.last n) (MvPolynomial.coeff μ P) fun t ht => ?_
        obtain ⟨_, he⟩ :=
          eval_eq_tsum_powerSeries (a (Fin.last n)) B_last hB_last (MvPolynomial.coeff μ P) t ht
        rw [← he]
        have hcoeff0 : ∀ m : ℕ, PowerSeries.coeff m (Φ (MvPolynomial.coeff μ P)) = 0 := by
          intro m
          have hm0 := congrArg (MvPolynomial.coeff μ) (hQm_zero m)
          simp only [Qm, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
            MvPolynomial.coeff_zero] at hm0
          rw [Finset.sum_eq_single μ] at hm0
          · simpa using hm0
          · intro ν _ hν; simp [hν]
          · intro hnot; exact absurd hμ hnot
        have hzero : ∀ m : ℕ,
            ((PowerSeries.coeff m (Φ (MvPolynomial.coeff μ P)) : ℚ) : ℝ) * t ^ m = 0 := by
          intro m
          rw [hcoeff0 m]
          simp
        change (∑' m : ℕ, ((PowerSeries.coeff m (Φ (MvPolynomial.coeff μ P)) : ℚ) : ℝ) * t ^ m) = 0
        rw [tsum_congr hzero, tsum_zero]
      · exact MvPolynomial.notMem_support_iff.mp hμ
    have hren_zero : MvPolynomial.rename e Q = 0 :=
      (MvPolynomial.sumRingEquiv ℚ (Fin n ⊕ Fin n) (Fin 2)).injective (by simpa [P] using hP_zero)
    exact MvPolynomial.rename_injective e e.injective (by simpa using hren_zero)

end Bugeaud32H3

theorem OMA.solution : OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1.H3 := by
  intro ι _ a F hB htrans Q hQ
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let eSum : (ι ⊕ ι) ≃ (Fin (Fintype.card ι) ⊕ Fin (Fintype.card ι)) := Equiv.sumCongr e e
  let a' : Fin (Fintype.card ι) → ℕ → ℕ := fun j => a (e.symm j)
  have hQ' : MvPolynomial.rename eSum Q = 0 := by
    refine main_fin (Fintype.card ι) a' (fun j => hB (e.symm j)) (fun j => htrans (e.symm j))
      (MvPolynomial.rename eSum Q) fun z hz => ?_
    rw [MvPolynomial.aeval_rename]
    have hcomp : Sum.elim z (fun j => ∑' k : ℕ, (a' j k : ℝ) * z j ^ k) ∘ eSum =
        Sum.elim (z ∘ e) (fun i => F i (z (e i))) := by
      ext x
      rcases x with i | i
      · simp [eSum]
      · simp [eSum, a', F]
    rw [hcomp]
    exact hQ (z ∘ e) fun i => hz (e i)
  exact MvPolynomial.rename_injective eSum eSum.injective (by simpa using hQ')
