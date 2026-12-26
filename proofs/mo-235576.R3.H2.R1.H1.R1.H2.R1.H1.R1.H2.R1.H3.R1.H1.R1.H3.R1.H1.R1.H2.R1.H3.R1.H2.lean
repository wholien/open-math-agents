import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @jacobtop-tcg, @wholien
/- The factorization and geometric estimates are adapted from #364250.
For first primes 101, 149, the infinite geometric upper bound leaves only
2224 possible tuples. Since 3 is a nonsquare modulo 10303 = σ(101²),
101 occurs at least twice, so we retain five terms at that prime. -/

open ArithmeticFunction

private lemma self_le_sigma_one {n : ℕ} (hn : n ≠ 0) : n ≤ sigma 1 n := by
  rw [ArithmeticFunction.sigma_apply]
  simp only [pow_one]
  exact Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_rfl, hn⟩)

private lemma geom_sum_step {p : ℕ} (hp : 1 ≤ p) :
    ∀ k : ℕ, (p - 1) * (∑ i ∈ Finset.range k, p ^ i) + 1 = p ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, add_assoc, add_comm ((p - 1) * p ^ k) 1, ← add_assoc, ih]
    rw [pow_succ']; zify [hp]; ring

private lemma sigma_p2e_upper {p e : ℕ} (hp : p.Prime) :
    (p - 1) * sigma 1 (p ^ (2 * e)) ≤ p * p ^ (2 * e) := by
  rw [sigma_one_apply_prime_pow hp]
  have h := geom_sum_step hp.one_le (2 * e + 1)
  rw [pow_succ'] at h
  omega

private lemma up_mono {p e M : ℕ} (hp : p.Prime) (hM1 : 1 < M) (hMp : M ≤ p) :
    (M - 1) * sigma 1 (p ^ (2 * e)) ≤ M * p ^ (2 * e) := by
  have hsub : (M - 1) * p ≤ M * (p - 1) := by
    zify [le_of_lt hM1, le_of_lt (lt_of_lt_of_le hM1 hMp)]; linarith
  have hsig := sigma_p2e_upper (e := e) hp
  have hMpos : 0 < p - 1 := Nat.sub_pos_of_lt (lt_of_lt_of_le hM1 hMp)
  have hmul : (M - 1) * sigma 1 (p ^ (2 * e)) * (p - 1) ≤ M * p ^ (2 * e) * (p - 1) := by
    calc (M - 1) * sigma 1 (p ^ (2 * e)) * (p - 1)
        = (M - 1) * ((p - 1) * sigma 1 (p ^ (2 * e))) := by ring
      _ ≤ (M - 1) * (p * p ^ (2 * e)) := Nat.mul_le_mul_left _ hsig
      _ = ((M - 1) * p) * p ^ (2 * e) := by ring
      _ ≤ (M * (p - 1)) * p ^ (2 * e) := Nat.mul_le_mul_right _ hsub
      _ = M * p ^ (2 * e) * (p - 1) := by ring
  exact Nat.le_of_mul_le_mul_right hmul hMpos

private lemma up_step {N0 D0 B0 S0 num den B1 S1 : ℕ}
    (h0 : D0 * S0 ≤ N0 * B0) (h1 : den * S1 ≤ num * B1) :
    (D0 * den) * (S0 * S1) ≤ (N0 * num) * (B0 * B1) := by
  calc (D0 * den) * (S0 * S1) = (D0 * S0) * (den * S1) := by ring
    _ ≤ (N0 * B0) * (num * B1) := Nat.mul_le_mul h0 h1
    _ = (N0 * num) * (B0 * B1) := by ring

private lemma factor_m6 {m p1 p2 p3 p4 p5 p6 : ℕ} (hm0 : m ≠ 0)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (h45 : p4 < p5) (h56 : p5 < p6)
    (hpf : m.primeFactors = {p1, p2, p3, p4, p5, p6}) :
    m ^ 2 = p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
      p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
      p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6) ∧
    sigma 1 (m ^ 2) = sigma 1 (p1 ^ (2 * m.factorization p1)) *
      sigma 1 (p2 ^ (2 * m.factorization p2)) * sigma 1 (p3 ^ (2 * m.factorization p3)) *
      sigma 1 (p4 ^ (2 * m.factorization p4)) * sigma 1 (p5 ^ (2 * m.factorization p5)) *
      sigma 1 (p6 ^ (2 * m.factorization p6)) := by
  have hm_eq : m = p1 ^ m.factorization p1 * p2 ^ m.factorization p2 *
      p3 ^ m.factorization p3 * p4 ^ m.factorization p4 *
      p5 ^ m.factorization p5 * p6 ^ m.factorization p6 := by
    have hfac : m = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
      (Nat.prod_factorization_pow_eq_self hm0).symm
    have hn1 : p1 ∉ ({p2, p3, p4, p5, p6} : Finset ℕ) := by simp; omega
    have hn2 : p2 ∉ ({p3, p4, p5, p6} : Finset ℕ) := by simp; omega
    have hn3 : p3 ∉ ({p4, p5, p6} : Finset ℕ) := by simp; omega
    have hn4 : p4 ∉ ({p5, p6} : Finset ℕ) := by simp; omega
    have hn5 : p5 ∉ ({p6} : Finset ℕ) := by simp; omega
    rw [hpf, Finset.prod_insert hn1, Finset.prod_insert hn2, Finset.prod_insert hn3,
      Finset.prod_insert hn4, Finset.prod_insert hn5, Finset.prod_singleton] at hfac
    simpa [mul_assoc] using hfac
  have hmsq : m ^ 2 = p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
      p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
      p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6) := by
    conv_lhs => rw [hm_eq]
    simp only [mul_pow, ← pow_mul, mul_comm _ 2]
  have hcop : ∀ {a b : ℕ}, a.Prime → b.Prime → a < b → ∀ x y, Nat.Coprime (a ^ x) (b ^ y) :=
    fun ha hb hlt x y => ((ha.coprime_iff_not_dvd.mpr
      (fun hd => by have := (Nat.prime_dvd_prime_iff_eq ha hb).mp hd; omega)).pow x y)
  have h13 := h12.trans h23; have h14 := h13.trans h34; have h15 := h14.trans h45; have h16 := h15.trans h56
  have h24 := h23.trans h34; have h25 := h24.trans h45; have h26 := h25.trans h56
  have h35 := h34.trans h45; have h36 := h35.trans h56
  have h46 := h45.trans h56
  have c1 : Nat.Coprime (p1 ^ (2 * m.factorization p1))
      (p2 ^ (2 * m.factorization p2) * p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
       p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6)) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (hcop hp1 hp2 h12 _ _) (hcop hp1 hp3 h13 _ _)) (hcop hp1 hp4 h14 _ _)) (hcop hp1 hp5 h15 _ _))
      (hcop hp1 hp6 h16 _ _)
  have c2 : Nat.Coprime (p2 ^ (2 * m.factorization p2))
      (p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
       p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6)) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (hcop hp2 hp3 h23 _ _) (hcop hp2 hp4 h24 _ _)) (hcop hp2 hp5 h25 _ _))
      (hcop hp2 hp6 h26 _ _)
  have c3 : Nat.Coprime (p3 ^ (2 * m.factorization p3))
      (p4 ^ (2 * m.factorization p4) * p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6)) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (hcop hp3 hp4 h34 _ _) (hcop hp3 hp5 h35 _ _)) (hcop hp3 hp6 h36 _ _)
  have c4 : Nat.Coprime (p4 ^ (2 * m.factorization p4))
      (p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6)) :=
    Nat.Coprime.mul_right (hcop hp4 hp5 h45 _ _) (hcop hp4 hp6 h46 _ _)
  have c5 : Nat.Coprime (p5 ^ (2 * m.factorization p5)) (p6 ^ (2 * m.factorization p6)) :=
    hcop hp5 hp6 h56 _ _
  refine ⟨hmsq, ?_⟩
  rw [hmsq]
  simp only [mul_assoc]
  rw [isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c1),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c2),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c3),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c4),
    isMultiplicative_sigma.map_mul_of_coprime c5]

private lemma elim_upper27 {m N D : ℕ} (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hm0 : m ≠ 0) (hDm : D < m ^ 2)
    (hU : D * sigma 1 (m ^ 2) ≤ N * m ^ 2) (hND : 26 * N < 27 * D) : False := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  have hm1 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm_pos
  have hsig_ge : m ^ 2 ≤ sigma 1 (m ^ 2) := self_le_sigma_one (pow_ne_zero 2 hm0)
  have h27m : 1 ≤ 27 * m ^ 2 := Nat.mul_pos (by norm_num) hm1
  have h27 : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1 := by
    zify [hm1, hsig_ge, h27m] at heq ⊢; linarith only [heq]
  have h1 : D * (26 * sigma 1 (m ^ 2)) ≤ 26 * N * m ^ 2 := by linarith only [hU]
  have h2 : 26 * N * m ^ 2 + m ^ 2 ≤ 27 * D * m ^ 2 := by
    calc 26 * N * m ^ 2 + m ^ 2 = (26 * N + 1) * m ^ 2 := by ring
      _ ≤ 27 * D * m ^ 2 := Nat.mul_le_mul_right (m ^ 2) hND
  have h3 : D * (26 * sigma 1 (m ^ 2)) + D = 27 * D * m ^ 2 := by
    rw [h27]; zify [h27m]; ring
  linarith only [h1, h2, h3, hDm]

private lemma elim_upper_m6 {m p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (h45 : p4 < p5) (h56 : p5 < p6)
    (hpf : m.primeFactors = {p1, p2, p3, p4, p5, p6})
    (hq1 : 1 < q1) (hq2 : 1 < q2) (hq3 : 1 < q3) (hq4 : 1 < q4) (hq5 : 1 < q5) (hq6 : 1 < q6)
    (hle1 : q1 ≤ p1) (hle2 : q2 ≤ p2) (hle3 : q3 ≤ p3) (hle4 : q4 ≤ p4) (hle5 : q5 ≤ p5) (hle6 : q6 ≤ p6)
    (hrat : 26 * (q1 * q2 * q3 * q4 * q5 * q6) <
      27 * ((q1 - 1) * (q2 - 1) * (q3 - 1) * (q4 - 1) * (q5 - 1) * (q6 - 1))) :
    False := by
  obtain ⟨hmsq, hs0⟩ := factor_m6 hm0 hp1 hp2 hp3 hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
  have hm_ge : ∀ {p : ℕ}, p.Prime → p ∈ m.primeFactors → 1 ≤ m.factorization p := fun hp hm =>
    (hp.dvd_iff_one_le_factorization hm0).mp (Nat.dvd_of_mem_primeFactors hm)
  have he1 := hm_ge hp1 (by rw [hpf]; simp)
  have he2 := hm_ge hp2 (by rw [hpf]; simp)
  have he3 := hm_ge hp3 (by rw [hpf]; simp)
  have he4 := hm_ge hp4 (by rw [hpf]; simp)
  have he5 := hm_ge hp5 (by rw [hpf]; simp)
  have he6 := hm_ge hp6 (by rw [hpf]; simp)
  have hu1 := up_mono (e := m.factorization p1) hp1 hq1 hle1
  have hu2 := up_mono (e := m.factorization p2) hp2 hq2 hle2
  have hu3 := up_mono (e := m.factorization p3) hp3 hq3 hle3
  have hu4 := up_mono (e := m.factorization p4) hp4 hq4 hle4
  have hu5 := up_mono (e := m.factorization p5) hp5 hq5 hle5
  have hu6 := up_mono (e := m.factorization p6) hp6 hq6 hle6
  have hU := up_step (up_step (up_step (up_step (up_step hu1 hu2) hu3) hu4) hu5) hu6
  rw [← hmsq, ← hs0] at hU
  have h1p : q1 - 1 < p1 ^ (2 * m.factorization p1) :=
    lt_of_lt_of_le (Nat.sub_lt (by omega) zero_lt_one)
      (le_trans hle1 (Nat.le_self_pow (by linarith only [he1]) p1))
  have h2p : q2 - 1 ≤ p2 ^ (2 * m.factorization p2) :=
    le_trans (Nat.sub_le q2 1) (le_trans hle2 (Nat.le_self_pow (by linarith only [he2]) p2))
  have h3p : q3 - 1 ≤ p3 ^ (2 * m.factorization p3) :=
    le_trans (Nat.sub_le q3 1) (le_trans hle3 (Nat.le_self_pow (by linarith only [he3]) p3))
  have h4p : q4 - 1 ≤ p4 ^ (2 * m.factorization p4) :=
    le_trans (Nat.sub_le q4 1) (le_trans hle4 (Nat.le_self_pow (by linarith only [he4]) p4))
  have h5p : q5 - 1 ≤ p5 ^ (2 * m.factorization p5) :=
    le_trans (Nat.sub_le q5 1) (le_trans hle5 (Nat.le_self_pow (by linarith only [he5]) p5))
  have h6p : q6 - 1 ≤ p6 ^ (2 * m.factorization p6) :=
    le_trans (Nat.sub_le q6 1) (le_trans hle6 (Nat.le_self_pow (by linarith only [he6]) p6))
  have hDm : (q1 - 1) * (q2 - 1) * (q3 - 1) * (q4 - 1) * (q5 - 1) * (q6 - 1) < m ^ 2 := by
    rw [hmsq]
    exact Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le
      (Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le
        (Nat.mul_lt_mul_of_lt_of_le h1p h2p (pow_pos hp2.pos _))
        h3p (pow_pos hp3.pos _)) h4p (pow_pos hp4.pos _)) h5p (pow_pos hp5.pos _))
      h6p (pow_pos hp6.pos _)
  exact elim_upper27 heq hm0 hDm hU hrat

private lemma omega6_decompose {m : ℕ} (_hm0 : m ≠ 0) (hcard : m.primeFactors.card = 6) :
    ∃ p1 p2 p3 p4 p5 p6 : ℕ,
      p1 < p2 ∧ p2 < p3 ∧ p3 < p4 ∧ p4 < p5 ∧ p5 < p6 ∧
      p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p4.Prime ∧ p5.Prime ∧ p6.Prime ∧
      p1 ∣ m ∧ p2 ∣ m ∧ p3 ∣ m ∧ p4 ∣ m ∧ p5 ∣ m ∧ p6 ∣ m ∧
      m.primeFactors = ({p1, p2, p3, p4, p5, p6} : Finset ℕ) := by
  set L := m.primeFactors.sort (· ≤ ·)
  have hlen : L.length = 6 := by rw [Finset.length_sort, hcard]
  have hnd0 : L.Nodup := m.primeFactors.sort_nodup (· ≤ ·)
  have hsorted : L.Pairwise (· ≤ ·) := m.primeFactors.pairwise_sort (· ≤ ·)
  rcases hL : L with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | ⟨p6, t⟩⟩⟩⟩⟩⟩ <;>
    rw [hL] at hlen hnd0 hsorted <;> simp only [List.length_nil, List.length_cons] at hlen <;>
    try (exfalso; linarith only [hlen])
  have ht : t = [] := List.length_eq_zero_iff.mp (by omega)
  subst ht
  have h12 : p1 < p2 := lt_of_le_of_ne ((List.pairwise_cons.mp hsorted).1 p2 (by simp))
    (fun h => (List.nodup_cons.mp hnd0).1 (by simp [h]))
  have h23 : p2 < p3 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 p3 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).1 (by simp [h]))
  have h34 : p3 < p4 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).1 p4 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).2).1 (by simp [h]))
  have h45 : p4 < p5 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).2).1 p5 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).2).2).1 (by simp [h]))
  have h56 : p5 < p6 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).2).2).1 p6 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).2).2).2).1 (by simp [h]))
  have hmem : ∀ q, q ∈ ({p1, p2, p3, p4, p5, p6} : Finset ℕ) ↔ q ∈ m.primeFactors := by
    intro q
    have hs : q ∈ m.primeFactors ↔ q ∈ [p1, p2, p3, p4, p5, p6] := by
      rw [← hL]; exact (Finset.mem_sort (r := (· ≤ ·))).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
    exact hs.symm
  have hpf_eq : m.primeFactors = ({p1, p2, p3, p4, p5, p6} : Finset ℕ) :=
    Finset.ext fun q => (hmem q).symm
  have hpr : ∀ q ∈ ({p1, p2, p3, p4, p5, p6} : Finset ℕ), q.Prime ∧ q ∣ m := fun q hq =>
    ⟨Nat.prime_of_mem_primeFactors ((hmem q).mp hq), Nat.dvd_of_mem_primeFactors ((hmem q).mp hq)⟩
  have h1 := hpr p1 (by simp); have h2 := hpr p2 (by simp); have h3 := hpr p3 (by simp)
  have h4 := hpr p4 (by simp); have h5 := hpr p5 (by simp); have h6 := hpr p6 (by simp)
  exact ⟨p1, p2, p3, p4, p5, p6, h12, h23, h34, h45, h56,
    h1.1, h2.1, h3.1, h4.1, h5.1, h6.1, h1.2, h2.2, h3.2, h4.2, h5.2, h6.2, hpf_eq⟩

private lemma sigma_p2e_lower {p e k : ℕ} (hp : p.Prime) (hek : k ≤ e) :
    (∑ i ∈ Finset.range (2 * k + 1), p ^ i) * p ^ (2 * e) ≤
      p ^ (2 * k) * sigma 1 (p ^ (2 * e)) := by
  rw [sigma_one_apply_prime_pow hp]
  let f : ℕ → ℕ := fun i => p ^ i
  have h2k : 2 * k ≤ 2 * e := by omega
  have hsplit : ∑ i ∈ Finset.range (2 * e + 1), f i =
      (∑ i ∈ Finset.range (2 * e - 2 * k), f i) +
      ∑ j ∈ Finset.range (2 * k + 1), f ((2 * e - 2 * k) + j) := by
    rw [← Finset.sum_range_add f (2 * e - 2 * k) (2 * k + 1),
      show (2 * e - 2 * k) + (2 * k + 1) = 2 * e + 1 by omega]
  change (∑ i ∈ Finset.range (2 * k + 1), f i) * p ^ (2 * e) ≤
    p ^ (2 * k) * ∑ i ∈ Finset.range (2 * e + 1), f i
  rw [hsplit, Finset.sum_mul, mul_add]
  refine le_trans ?_ (Nat.le_add_left _ _)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hle : j ≤ 2 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  dsimp [f]
  have hp1 : p ^ j * p ^ (2 * e) = p ^ (2 * k) * p ^ ((2 * e - 2 * k) + j) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  exact hp1.le

private lemma lo_mono {p e N : ℕ} (hp : p.Prime) (he1 : 1 ≤ e) (hpN : p ≤ N) :
    (N ^ 2 + N + 1) * p ^ (2 * e) ≤ N ^ 2 * sigma 1 (p ^ (2 * e)) := by
  have h := sigma_p2e_lower hp he1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  have hpow : (1 + p + p ^ 2) * p ^ (2 * e) ≤ p ^ 2 * sigma 1 (p ^ (2 * e)) := by
    simpa [Nat.zero_add, pow_zero, pow_one, add_assoc] using h
  have hineq : (N ^ 2 + N + 1) * p ^ 2 ≤ N ^ 2 * (1 + p + p ^ 2) := by
    have a1 : N * p ^ 2 ≤ N ^ 2 * p := by
      calc N * p ^ 2 = (N * p) * p := by ring
        _ ≤ (N * N) * p := Nat.mul_le_mul_right p (Nat.mul_le_mul_left N hpN)
        _ = N ^ 2 * p := by ring
    have a2 : p ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left hpN 2
    linarith only [a1, a2]
  have hmul : (N ^ 2 + N + 1) * p ^ (2 * e) * p ^ 2 ≤ N ^ 2 * sigma 1 (p ^ (2 * e)) * p ^ 2 := by
    calc (N ^ 2 + N + 1) * p ^ (2 * e) * p ^ 2
        = ((N ^ 2 + N + 1) * p ^ 2) * p ^ (2 * e) := by ring
      _ ≤ (N ^ 2 * (1 + p + p ^ 2)) * p ^ (2 * e) := Nat.mul_le_mul_right _ hineq
      _ = N ^ 2 * ((1 + p + p ^ 2) * p ^ (2 * e)) := by ring
      _ ≤ N ^ 2 * (p ^ 2 * sigma 1 (p ^ (2 * e))) := Nat.mul_le_mul_left _ hpow
      _ = N ^ 2 * sigma 1 (p ^ (2 * e)) * p ^ 2 := by ring
  exact Nat.le_of_mul_le_mul_right hmul (pow_pos hp.pos 2)

private lemma lo_step {N0 D0 B0 S0 num den B1 S1 : ℕ}
    (h0 : N0 * B0 ≤ D0 * S0) (h1 : num * B1 ≤ den * S1) :
    (N0 * num) * (B0 * B1) ≤ (D0 * den) * (S0 * S1) := by
  calc (N0 * num) * (B0 * B1) = (N0 * B0) * (num * B1) := by ring
    _ ≤ (D0 * S0) * (den * S1) := Nat.mul_le_mul h0 h1
    _ = (D0 * den) * (S0 * S1) := by ring

private lemma elim_lower27 {m N D : ℕ} (hD : 0 < D) (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hm0 : m ≠ 0) (hL : N * m ^ 2 ≤ D * sigma 1 (m ^ 2)) (hND : 27 * D ≤ 26 * N) : False := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  have hm1 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm_pos
  have hsig_ge : m ^ 2 ≤ sigma 1 (m ^ 2) := self_le_sigma_one (pow_ne_zero 2 hm0)
  have h27m : 1 ≤ 27 * m ^ 2 := Nat.mul_pos (by norm_num) hm1
  have h27 : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1 := by
    zify [hm1, hsig_ge, h27m] at heq ⊢; linarith only [heq]
  have hlt : 26 * sigma 1 (m ^ 2) < 27 * m ^ 2 := by
    zify [h27m] at h27 ⊢; linarith only [h27]
  have h1 : 26 * N * m ^ 2 ≤ D * (26 * sigma 1 (m ^ 2)) := by linarith only [hL]
  have h2 : D * (26 * sigma 1 (m ^ 2)) < D * (27 * m ^ 2) := Nat.mul_lt_mul_of_pos_left hlt hD
  have h3 : 27 * D * m ^ 2 ≤ 26 * N * m ^ 2 := Nat.mul_le_mul_right (m ^ 2) hND
  linarith only [h1, h2, h3]

private lemma close_lo_m6 {m p1 p2 p3 p4 p5 p6 n1 d1 n2 d2 n3 d3 n4 d4 n5 d5 n6 d6 : ℕ}
    (hm0 : m ≠ 0) (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (hpf : m.primeFactors = {p1, p2, p3, p4, p5, p6})
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hd3 : 0 < d3) (hd4 : 0 < d4) (hd5 : 0 < d5) (hd6 : 0 < d6)
    (hl1 : n1 * p1 ^ (2 * m.factorization p1) ≤ d1 * sigma 1 (p1 ^ (2 * m.factorization p1)))
    (hl2 : n2 * p2 ^ (2 * m.factorization p2) ≤ d2 * sigma 1 (p2 ^ (2 * m.factorization p2)))
    (hl3 : n3 * p3 ^ (2 * m.factorization p3) ≤ d3 * sigma 1 (p3 ^ (2 * m.factorization p3)))
    (hl4 : n4 * p4 ^ (2 * m.factorization p4) ≤ d4 * sigma 1 (p4 ^ (2 * m.factorization p4)))
    (hl5 : n5 * p5 ^ (2 * m.factorization p5) ≤ d5 * sigma 1 (p5 ^ (2 * m.factorization p5)))
    (hl6 : n6 * p6 ^ (2 * m.factorization p6) ≤ d6 * sigma 1 (p6 ^ (2 * m.factorization p6)))
    (hrat : 27 * (d1 * d2 * d3 * d4 * d5 * d6) ≤ 26 * (n1 * n2 * n3 * n4 * n5 * n6)) : False := by
  obtain ⟨hmsq, hs0⟩ := factor_m6 hm0 hp1 hp2 hp3 hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
  have hL := lo_step (lo_step (lo_step (lo_step (lo_step hl1 hl2) hl3) hl4) hl5) hl6
  rw [← hmsq, ← hs0] at hL
  have hD : 0 < d1 * d2 * d3 * d4 * d5 * d6 := by positivity
  exact elim_lower27 hD heq hm0 hL hrat

private lemma dvd_sigma_of_factorization_eq {m p q k : ℕ} (hm0 : m ≠ 0) (hp : p.Prime)
    (hfa : m.factorization p = k) (hq : q ∣ sigma 1 (p ^ (2 * k))) : q ∣ sigma 1 (m ^ 2) := by
  let r := m / p ^ k
  have hmr : m = p ^ k * r := by
    dsimp [r]; rw [← hfa]; exact (Nat.mul_div_cancel' (Nat.ordProj_dvd m p)).symm
  have hpnd : ¬ p ∣ r := by simpa [r, hfa] using Nat.not_dvd_ordCompl hp hm0
  have hcop2 : Nat.Coprime (p ^ (2 * k)) (r ^ 2) := by
    convert (Nat.Coprime.pow_left k (hp.coprime_iff_not_dvd.mpr hpnd)).pow 2 2 using 1; ring
  have hmsq : m ^ 2 = p ^ (2 * k) * r ^ 2 := by rw [hmr]; ring
  rw [hmsq, isMultiplicative_sigma.map_mul_of_coprime hcop2]
  exact dvd_mul_of_dvd_left hq _

private lemma lo_of_ge_2 {m p : ℕ} (hp : p.Prime) (he : 2 ≤ m.factorization p) :
    (p^4+p^3+p^2+p+1) * p ^ (2 * m.factorization p) ≤ p ^ 4 * sigma 1 (p ^ (2 * m.factorization p)) := by
  have h := sigma_p2e_lower hp he
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  linarith only [h]

set_option maxHeartbeats 11000000 in
theorem OMA.solution : OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro m hodd hc6 hge hp1d hgt1 hle_old hm3 hm7 _h841 _h6889 hs_e
    hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 _h13 _h4 heq
  have hm0 : m ≠ 0 := by rintro rfl; simp at hodd
  obtain ⟨p1, p2, p3, p4, p5, p6, h12, h23, h34, h45, h56,
    hp1, hp2, hp3, hp4, hp5, hp6, h1d, h2d, h3d, h4d, h5d, h6d, hpf⟩ :=
    omega6_decompose hm0 hc6
  have hmem_p : ∀ {x : ℕ}, x.Prime → x ∣ m → x ∈ ({p1, p2, p3, p4, p5, p6} : Finset ℕ) := by
    intro x hxp hxd; rw [← hpf]; exact Nat.mem_primeFactors.mpr ⟨hxp, hxd, hm0⟩
  have hp1_eq : p1 = 101 := by
    have hm1 := hmem_p (by norm_num) hp1d
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1
    have hle : p1 ≤ 101 := by rcases hm1 with h | h | h | h | h | h <;> linarith only [h, h12, h23, h34, h45, h56]
    exact le_antisymm hle (hge p1 hp1 h1d)
  have hp2_lo : 149 ≤ p2 := hgt1 p2 hp2 h2d (by omega)
  have hp2_hi : p2 ≤ 149 := by
    obtain ⟨q, hqp, hqd, hgtq, hqhi⟩ := hle_old
    have hqm := hmem_p hqp hqd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
    rcases hqm with h | h | h | h | h | h <;> linarith only [h, hgtq, hqhi, hp1_eq, h23, h34, h45, h56]
  have hp2_eq : p2 = 149 := le_antisymm hp2_hi hp2_lo
  have upper (x y z w : ℕ) (hx : 1 < x) (hy : 1 < y) (hz : 1 < z) (hw : 1 < w)
      (h : 26 * (101 * 149 * x * y * z * w) < 27 * ((101-1) * (149-1) * (x-1) * (y-1) * (z-1) * (w-1)))
      (h3 : x ≤ p3) (h4 : y ≤ p4) (h5 : z ≤ p5) (h6 : w ≤ p6) : False :=
    elim_upper_m6 (q1 := 101) (q2 := 149) hm0 heq hp1 hp2 hp3 hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hx hy hz hw hp1_eq.ge hp2_eq.ge h3 h4 h5 h6 h
  have he : 2 ≤ m.factorization p1 := by
    have hpos := (hp1.dvd_iff_one_le_factorization hm0).mp h1d
    by_contra! h
    have hone : m.factorization p1 = 1 := by omega
    have hn : (3 : ZMod 10303) ^ 5151 ≠ 1 := by
      have step (a n r : ℕ) (h : a ^ n % 10303 = r) : (a : ZMod 10303) ^ n = r := by
        rw [← Nat.cast_pow, ← ZMod.natCast_mod, h]
      rw [show 5151 = 101 * 51 by decide, pow_mul]
      have h1 := step 3 101 245 (by decide)
      have h2 := step 245 51 10302 (by decide)
      simp only [Nat.cast_ofNat] at h1 h2
      rw [h1, h2]
      decide
    apply hs_e 10303 (by norm_num) (by decide) hn
    apply dvd_sigma_of_factorization_eq hm0 hp1 hone
    rw [sigma_one_apply_prime_pow hp1, hp1_eq]
    norm_num [Finset.sum_range_succ]
  have he2 : 2 ≤ m.factorization p2 :=
    (hp2.pow_dvd_iff_le_factorization hm0).mp (hm7 p2 hp2 h2d (by rw [hp2_eq]; decide))
  have lower (x y z w : ℕ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hw : 0 < w)
      (h : 27 * (101^4 * 149^4 * x^2 * y^2 * z^2 * w^2) ≤ 26 *
        ((101^4+101^3+101^2+101+1) * (149^4+149^3+149^2+149+1) * (x^2+x+1) * (y^2+y+1) * (z^2+z+1) * (w^2+w+1)))
      (h3 : p3 ≤ x) (h4 : p4 ≤ y) (h5 : p5 ≤ z) (h6 : p6 ≤ w) : False := by
    have pos {p : ℕ} (hp : p.Prime) (hd : p ∣ m) := (hp.dvd_iff_one_le_factorization hm0).mp hd
    exact close_lo_m6 hm0 heq hp1 hp2 hp3 hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) (by positivity) (by positivity) (by positivity) (by positivity)
      (show (101^4+101^3+101^2+101+1) * p1 ^ (2 * m.factorization p1) ≤ 101^4 * sigma 1 (p1 ^ (2 * m.factorization p1)) by simpa only [hp1_eq] using lo_of_ge_2 hp1 he) (show (149^4+149^3+149^2+149+1) * p2 ^ (2 * m.factorization p2) ≤ 149^4 * sigma 1 (p2 ^ (2 * m.factorization p2)) by simpa only [hp2_eq] using lo_of_ge_2 hp2 he2)
      (lo_mono hp3 (pos hp3 h3d) h3) (lo_mono hp4 (pos hp4 h4d) h4)
      (lo_mono hp5 (pos hp5 h5d) h5) (lo_mono hp6 (pos hp6 h6d) h6) h
  have strict (x y z w : ℕ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hw : 0 < w)
      (r3 : x % 3 = 1) (r5 : z % 3 = 1) (h : 27 * (101^4 * 149^4 * x^4 * y^2 * z^4 * w^2) ≤ 26 *
        ((101^4+101^3+101^2+101+1) * (149^4+149^3+149^2+149+1) * (x^4+x^3+x^2+x+1) * (y^2+y+1) * (z^4+z^3+z^2+z+1) * (w^2+w+1)))
      (h3 : p3 = x) (h4 : p4 ≤ y) (h5 : p5 = z) (h6 : p6 ≤ w) : False := by
    have pos {p : ℕ} (hp : p.Prime) (hd : p ∣ m) := (hp.dvd_iff_one_le_factorization hm0).mp hd
    have he3 : 2 ≤ m.factorization p3 := (hp3.pow_dvd_iff_le_factorization hm0).mp (hm3 p3 hp3 h3d (by rw [h3]; exact r3))
    have he5 : 2 ≤ m.factorization p5 := (hp5.pow_dvd_iff_le_factorization hm0).mp (hm3 p5 hp5 h5d (by rw [h5]; exact r5))
    exact close_lo_m6 hm0 heq hp1 hp2 hp3 hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) (by positivity) (by positivity) (by positivity) (by positivity)
      (show (101^4+101^3+101^2+101+1) * p1 ^ (2 * m.factorization p1) ≤ 101^4 * sigma 1 (p1 ^ (2 * m.factorization p1)) by simpa only [hp1_eq] using lo_of_ge_2 hp1 he) (show (149^4+149^3+149^2+149+1) * p2 ^ (2 * m.factorization p2) ≤ 149^4 * sigma 1 (p2 ^ (2 * m.factorization p2)) by simpa only [hp2_eq] using lo_of_ge_2 hp2 he2)
      (show (x^4+x^3+x^2+x+1) * p3 ^ (2 * m.factorization p3) ≤ x^4 * sigma 1 (p3 ^ (2 * m.factorization p3)) by simpa only [h3] using lo_of_ge_2 hp3 he3) (lo_mono hp4 (pos hp4 h4d) h4)
      (show (z^4+z^3+z^2+z+1) * p5 ^ (2 * m.factorization p5) ≤ z^4 * sigma 1 (p5 ^ (2 * m.factorization p5)) by simpa only [h5] using lo_of_ge_2 hp5 he5) (lo_mono hp6 (pos hp6 h6d) h6) h
  have gap149 {q : ℕ} (hq : q.Prime) (lt : 149 < q) : 151 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap151 {q : ℕ} (hq : q.Prime) (lt : 151 < q) : 157 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap157 {q : ℕ} (hq : q.Prime) (lt : 157 < q) : 163 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap163 {q : ℕ} (hq : q.Prime) (lt : 163 < q) : 167 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap167 {q : ℕ} (hq : q.Prime) (lt : 167 < q) : 173 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap173 {q : ℕ} (hq : q.Prime) (lt : 173 < q) : 179 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap179 {q : ℕ} (hq : q.Prime) (lt : 179 < q) : 181 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap181 {q : ℕ} (hq : q.Prime) (lt : 181 < q) : 191 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap191 {q : ℕ} (hq : q.Prime) (lt : 191 < q) : 193 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap193 {q : ℕ} (hq : q.Prime) (lt : 193 < q) : 197 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap197 {q : ℕ} (hq : q.Prime) (lt : 197 < q) : 199 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap199 {q : ℕ} (hq : q.Prime) (lt : 199 < q) : 211 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap211 {q : ℕ} (hq : q.Prime) (lt : 211 < q) : 223 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap223 {q : ℕ} (hq : q.Prime) (lt : 223 < q) : 227 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap227 {q : ℕ} (hq : q.Prime) (lt : 227 < q) : 229 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap229 {q : ℕ} (hq : q.Prime) (lt : 229 < q) : 233 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap233 {q : ℕ} (hq : q.Prime) (lt : 233 < q) : 239 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap239 {q : ℕ} (hq : q.Prime) (lt : 239 < q) : 241 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap241 {q : ℕ} (hq : q.Prime) (lt : 241 < q) : 251 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap251 {q : ℕ} (hq : q.Prime) (lt : 251 < q) : 257 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap257 {q : ℕ} (hq : q.Prime) (lt : 257 < q) : 263 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap263 {q : ℕ} (hq : q.Prime) (lt : 263 < q) : 269 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap269 {q : ℕ} (hq : q.Prime) (lt : 269 < q) : 271 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap271 {q : ℕ} (hq : q.Prime) (lt : 271 < q) : 277 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap277 {q : ℕ} (hq : q.Prime) (lt : 277 < q) : 281 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap281 {q : ℕ} (hq : q.Prime) (lt : 281 < q) : 283 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap283 {q : ℕ} (hq : q.Prime) (lt : 283 < q) : 293 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap293 {q : ℕ} (hq : q.Prime) (lt : 293 < q) : 307 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap311 {q : ℕ} (hq : q.Prime) (lt : 311 < q) : 313 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap313 {q : ℕ} (hq : q.Prime) (lt : 313 < q) : 317 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap317 {q : ℕ} (hq : q.Prime) (lt : 317 < q) : 331 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap331 {q : ℕ} (hq : q.Prime) (lt : 331 < q) : 337 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap337 {q : ℕ} (hq : q.Prime) (lt : 337 < q) : 347 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap349 {q : ℕ} (hq : q.Prime) (lt : 349 < q) : 353 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap353 {q : ℕ} (hq : q.Prime) (lt : 353 < q) : 359 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap359 {q : ℕ} (hq : q.Prime) (lt : 359 < q) : 367 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap367 {q : ℕ} (hq : q.Prime) (lt : 367 < q) : 373 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap373 {q : ℕ} (hq : q.Prime) (lt : 373 < q) : 379 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap383 {q : ℕ} (hq : q.Prime) (lt : 383 < q) : 389 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap397 {q : ℕ} (hq : q.Prime) (lt : 397 < q) : 401 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap401 {q : ℕ} (hq : q.Prime) (lt : 401 < q) : 409 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap409 {q : ℕ} (hq : q.Prime) (lt : 409 < q) : 419 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap443 {q : ℕ} (hq : q.Prime) (lt : 443 < q) : 449 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap449 {q : ℕ} (hq : q.Prime) (lt : 449 < q) : 457 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap491 {q : ℕ} (hq : q.Prime) (lt : 491 < q) : 499 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap523 {q : ℕ} (hq : q.Prime) (lt : 523 < q) : 541 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  by_cases cut3 : 191 ≤ p3
  · have cut4 := gap191 hp4 (lt_of_le_of_lt cut3 h34)
    have cut5 := gap193 hp5 (lt_of_le_of_lt cut4 h45)
    have cut6 := gap197 hp6 (lt_of_le_of_lt cut5 h56)
    exact upper 191 193 197 199 (by decide) (by decide) (by decide) (by decide) (by decide)
      cut3 cut4 cut5 cut6
  have le151 := gap149 hp3 (lt_of_eq_of_lt hp2_eq.symm h23)
  by_cases eq3 : p3 = 151
  · by_cases cut4 : 199 ≤ p4
    · have cut5 := gap199 hp5 (lt_of_le_of_lt cut4 h45)
      have cut6 := gap211 hp6 (lt_of_le_of_lt cut5 h56)
      exact upper 151 199 211 223 (by decide) (by decide) (by decide) (by decide) (by decide)
        eq3.ge cut4 cut5 cut6
    have le157 := gap151 hp4 (lt_of_eq_of_lt eq3.symm h34)
    by_cases eq4 : p4 = 157
    · by_cases cut5 : 251 ≤ p5
      · have cut6 := gap251 hp6 (lt_of_le_of_lt cut5 h56)
        exact upper 151 157 251 257 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.ge eq4.ge cut5 cut6
      have le163 := gap157 hp5 (lt_of_eq_of_lt eq4.symm h45)
      by_cases eq5 : p5 = 163
      · by_cases h : p6 ≤ 523
        · exact lower 151 157 163 523 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 151 157 163 541 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap523 hp6 (lt_of_not_ge h))
      have gt163 := lt_of_le_of_ne le163 (Ne.symm eq5)
      have le167 := gap163 hp5 gt163
      by_cases eq5 : p5 = 167
      · by_cases h : p6 ≤ 491
        · exact lower 151 157 167 491 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 151 157 167 499 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap491 hp6 (lt_of_not_ge h))
      have gt167 := lt_of_le_of_ne le167 (Ne.symm eq5)
      have le173 := gap167 hp5 gt167
      by_cases eq5 : p5 = 173
      · by_cases h : p6 ≤ 449
        · exact lower 151 157 173 449 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 151 157 173 457 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap449 hp6 (lt_of_not_ge h))
      have gt173 := lt_of_le_of_ne le173 (Ne.symm eq5)
      have le179 := gap173 hp5 gt173
      by_cases eq5 : p5 = 179
      · by_cases h : p6 ≤ 409
        · exact lower 151 157 179 409 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 151 157 179 419 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap409 hp6 (lt_of_not_ge h))
      have gt179 := lt_of_le_of_ne le179 (Ne.symm eq5)
      have le181 := gap179 hp5 gt179
      by_cases eq5 : p5 = 181
      · by_cases h : p6 ≤ 401
        · exact lower 151 157 181 401 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 151 157 181 409 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap401 hp6 (lt_of_not_ge h))
      have gt181 := lt_of_le_of_ne le181 (Ne.symm eq5)
      have le191 := gap181 hp5 gt181
      by_cases eq5 : p5 = 191
      · by_cases h : p6 ≤ 359
        · exact lower 151 157 191 359 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 151 157 191 367 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap359 hp6 (lt_of_not_ge h))
      have gt191 := lt_of_le_of_ne le191 (Ne.symm eq5)
      have le193 := gap191 hp5 gt191
      by_cases eq5 : p5 = 193
      · by_cases h : p6 ≤ 353
        · exact lower 151 157 193 353 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 151 157 193 359 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap353 hp6 (lt_of_not_ge h))
      have gt193 := lt_of_le_of_ne le193 (Ne.symm eq5)
      have le197 := gap193 hp5 gt193
      by_cases eq5 : p5 = 197
      · by_cases h : p6 ≤ 337
        · exact lower 151 157 197 337 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 151 157 197 347 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap337 hp6 (lt_of_not_ge h))
      have gt197 := lt_of_le_of_ne le197 (Ne.symm eq5)
      have le199 := gap197 hp5 gt197
      by_cases eq5 : p5 = 199
      · by_cases h : p6 ≤ 331
        · exact lower 151 157 199 331 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 151 157 199 337 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap331 hp6 (lt_of_not_ge h))
      have gt199 := lt_of_le_of_ne le199 (Ne.symm eq5)
      have le211 := gap199 hp5 gt199
      by_cases eq5 : p5 = 211
      · by_cases h : p6 ≤ 293
        · exact lower 151 157 211 293 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 151 157 211 307 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap293 hp6 (lt_of_not_ge h))
      have gt211 := lt_of_le_of_ne le211 (Ne.symm eq5)
      have le223 := gap211 hp5 gt211
      by_cases eq5 : p5 = 223
      · by_cases h : p6 ≤ 283
        · exact lower 151 157 223 283 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 151 157 223 293 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap283 hp6 (lt_of_not_ge h))
      have gt223 := lt_of_le_of_ne le223 (Ne.symm eq5)
      have le227 := gap223 hp5 gt223
      by_cases eq5 : p5 = 227
      · by_cases h : p6 ≤ 277
        · exact lower 151 157 227 277 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 151 157 227 281 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap277 hp6 (lt_of_not_ge h))
      have gt227 := lt_of_le_of_ne le227 (Ne.symm eq5)
      have le229 := gap227 hp5 gt227
      by_cases eq5 : p5 = 229
      · by_cases h : p6 ≤ 271
        · exact lower 151 157 229 271 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 151 157 229 277 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap271 hp6 (lt_of_not_ge h))
      have gt229 := lt_of_le_of_ne le229 (Ne.symm eq5)
      have le233 := gap229 hp5 gt229
      by_cases eq5 : p5 = 233
      · by_cases h : p6 ≤ 269
        · exact lower 151 157 233 269 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 151 157 233 271 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap269 hp6 (lt_of_not_ge h))
      have gt233 := lt_of_le_of_ne le233 (Ne.symm eq5)
      have le239 := gap233 hp5 gt233
      by_cases eq5 : p5 = 239
      · by_cases h : p6 ≤ 257
        · exact lower 151 157 239 257 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 151 157 239 263 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap257 hp6 (lt_of_not_ge h))
      have gt239 := lt_of_le_of_ne le239 (Ne.symm eq5)
      have le241 := gap239 hp5 gt239
      have eq5 : p5 = 241 := le_antisymm (le_of_not_gt fun h => cut5 (gap241 hp5 h)) le241
      by_cases h : p6 ≤ 257
      · exact lower 151 157 241 257 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.le eq4.le eq5.le h
      · exact upper 151 157 241 263 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.ge eq4.ge eq5.ge (gap257 hp6 (lt_of_not_ge h))
    have gt157 := lt_of_le_of_ne le157 (Ne.symm eq4)
    have le163 := gap157 hp4 gt157
    by_cases eq4 : p4 = 163
    · by_cases cut5 : 241 ≤ p5
      · have cut6 := gap241 hp6 (lt_of_le_of_lt cut5 h56)
        exact upper 151 163 241 251 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.ge eq4.ge cut5 cut6
      have le167 := gap163 hp5 (lt_of_eq_of_lt eq4.symm h45)
      by_cases eq5 : p5 = 167
      · by_cases h : p6 ≤ 443
        · exact lower 151 163 167 443 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 151 163 167 449 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap443 hp6 (lt_of_not_ge h))
      have gt167 := lt_of_le_of_ne le167 (Ne.symm eq5)
      have le173 := gap167 hp5 gt167
      by_cases eq5 : p5 = 173
      · by_cases h : p6 ≤ 401
        · exact lower 151 163 173 401 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 151 163 173 409 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap401 hp6 (lt_of_not_ge h))
      have gt173 := lt_of_le_of_ne le173 (Ne.symm eq5)
      have le179 := gap173 hp5 gt173
      by_cases eq5 : p5 = 179
      · by_cases h : p6 ≤ 373
        · exact lower 151 163 179 373 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 151 163 179 379 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap373 hp6 (lt_of_not_ge h))
      have gt179 := lt_of_le_of_ne le179 (Ne.symm eq5)
      have le181 := gap179 hp5 gt179
      by_cases eq5 : p5 = 181
      · by_cases h : p6 ≤ 367
        · exact lower 151 163 181 367 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 151 163 181 373 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap367 hp6 (lt_of_not_ge h))
      have gt181 := lt_of_le_of_ne le181 (Ne.symm eq5)
      have le191 := gap181 hp5 gt181
      by_cases eq5 : p5 = 191
      · by_cases h : p6 ≤ 331
        · exact lower 151 163 191 331 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 151 163 191 337 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap331 hp6 (lt_of_not_ge h))
      have gt191 := lt_of_le_of_ne le191 (Ne.symm eq5)
      have le193 := gap191 hp5 gt191
      by_cases eq5 : p5 = 193
      · by_cases h : p6 ≤ 317
        · exact lower 151 163 193 317 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 151 163 193 331 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap317 hp6 (lt_of_not_ge h))
      have gt193 := lt_of_le_of_ne le193 (Ne.symm eq5)
      have le197 := gap193 hp5 gt193
      by_cases eq5 : p5 = 197
      · by_cases h : p6 ≤ 313
        · exact lower 151 163 197 313 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 151 163 197 317 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap313 hp6 (lt_of_not_ge h))
      have gt197 := lt_of_le_of_ne le197 (Ne.symm eq5)
      have le199 := gap197 hp5 gt197
      by_cases eq5 : p5 = 199
      · by_cases h : p6 ≤ 311
        · exact lower 151 163 199 311 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 151 163 199 313 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap311 hp6 (lt_of_not_ge h))
      have gt199 := lt_of_le_of_ne le199 (Ne.symm eq5)
      have le211 := gap199 hp5 gt199
      by_cases eq5 : p5 = 211
      · by_cases h : p6 ≤ 283
        · exact lower 151 163 211 283 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 151 163 211 293 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap283 hp6 (lt_of_not_ge h))
      have gt211 := lt_of_le_of_ne le211 (Ne.symm eq5)
      have le223 := gap211 hp5 gt211
      by_cases eq5 : p5 = 223
      · by_cases h : p6 ≤ 263
        · exact lower 151 163 223 263 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 151 163 223 269 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap263 hp6 (lt_of_not_ge h))
      have gt223 := lt_of_le_of_ne le223 (Ne.symm eq5)
      have le227 := gap223 hp5 gt223
      by_cases eq5 : p5 = 227
      · by_cases h : p6 ≤ 257
        · exact lower 151 163 227 257 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 151 163 227 263 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap257 hp6 (lt_of_not_ge h))
      have gt227 := lt_of_le_of_ne le227 (Ne.symm eq5)
      have le229 := gap227 hp5 gt227
      by_cases eq5 : p5 = 229
      · by_cases h : p6 ≤ 257
        · exact lower 151 163 229 257 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 151 163 229 263 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap257 hp6 (lt_of_not_ge h))
      have gt229 := lt_of_le_of_ne le229 (Ne.symm eq5)
      have le233 := gap229 hp5 gt229
      by_cases eq5 : p5 = 233
      · by_cases h : p6 ≤ 251
        · exact lower 151 163 233 251 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 151 163 233 257 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap251 hp6 (lt_of_not_ge h))
      have gt233 := lt_of_le_of_ne le233 (Ne.symm eq5)
      have le239 := gap233 hp5 gt233
      have eq5 : p5 = 239 := le_antisymm (le_of_not_gt fun h => cut5 (gap239 hp5 h)) le239
      by_cases h : p6 ≤ 241
      · exact lower 151 163 239 241 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.le eq4.le eq5.le h
      · exact upper 151 163 239 251 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.ge eq4.ge eq5.ge (gap241 hp6 (lt_of_not_ge h))
    have gt163 := lt_of_le_of_ne le163 (Ne.symm eq4)
    have le167 := gap163 hp4 gt163
    by_cases eq4 : p4 = 167
    · by_cases cut5 : 239 ≤ p5
      · have cut6 := gap239 hp6 (lt_of_le_of_lt cut5 h56)
        exact upper 151 167 239 241 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.ge eq4.ge cut5 cut6
      have le173 := gap167 hp5 (lt_of_eq_of_lt eq4.symm h45)
      by_cases eq5 : p5 = 173
      · by_cases h : p6 ≤ 383
        · exact lower 151 167 173 383 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 151 167 173 389 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap383 hp6 (lt_of_not_ge h))
      have gt173 := lt_of_le_of_ne le173 (Ne.symm eq5)
      have le179 := gap173 hp5 gt173
      by_cases eq5 : p5 = 179
      · by_cases h : p6 ≤ 353
        · exact lower 151 167 179 353 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 151 167 179 359 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap353 hp6 (lt_of_not_ge h))
      have gt179 := lt_of_le_of_ne le179 (Ne.symm eq5)
      have le181 := gap179 hp5 gt179
      by_cases eq5 : p5 = 181
      · by_cases h : p6 ≤ 349
        · exact lower 151 167 181 349 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 151 167 181 353 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap349 hp6 (lt_of_not_ge h))
      have gt181 := lt_of_le_of_ne le181 (Ne.symm eq5)
      have le191 := gap181 hp5 gt181
      by_cases eq5 : p5 = 191
      · by_cases h : p6 ≤ 317
        · exact lower 151 167 191 317 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 151 167 191 331 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap317 hp6 (lt_of_not_ge h))
      have gt191 := lt_of_le_of_ne le191 (Ne.symm eq5)
      have le193 := gap191 hp5 gt191
      by_cases eq5 : p5 = 193
      · by_cases h : p6 ≤ 311
        · exact lower 151 167 193 311 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 151 167 193 313 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap311 hp6 (lt_of_not_ge h))
      have gt193 := lt_of_le_of_ne le193 (Ne.symm eq5)
      have le197 := gap193 hp5 gt193
      by_cases eq5 : p5 = 197
      · by_cases h : p6 ≤ 293
        · exact lower 151 167 197 293 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 151 167 197 307 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap293 hp6 (lt_of_not_ge h))
      have gt197 := lt_of_le_of_ne le197 (Ne.symm eq5)
      have le199 := gap197 hp5 gt197
      by_cases eq5 : p5 = 199
      · by_cases h : p6 ≤ 293
        · exact lower 151 167 199 293 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 151 167 199 307 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap293 hp6 (lt_of_not_ge h))
      have gt199 := lt_of_le_of_ne le199 (Ne.symm eq5)
      have le211 := gap199 hp5 gt199
      by_cases eq5 : p5 = 211
      · by_cases h : p6 ≤ 271
        · exact lower 151 167 211 271 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 151 167 211 277 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap271 hp6 (lt_of_not_ge h))
      have gt211 := lt_of_le_of_ne le211 (Ne.symm eq5)
      have le223 := gap211 hp5 gt211
      by_cases eq5 : p5 = 223
      · by_cases h : p6 ≤ 251
        · exact lower 151 167 223 251 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 151 167 223 257 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap251 hp6 (lt_of_not_ge h))
      have gt223 := lt_of_le_of_ne le223 (Ne.symm eq5)
      have le227 := gap223 hp5 gt223
      by_cases eq5 : p5 = 227
      · by_cases h : p6 ≤ 251
        · exact lower 151 167 227 251 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 151 167 227 257 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap251 hp6 (lt_of_not_ge h))
      have gt227 := lt_of_le_of_ne le227 (Ne.symm eq5)
      have le229 := gap227 hp5 gt227
      by_cases eq5 : p5 = 229
      · by_cases h : p6 ≤ 241
        · exact lower 151 167 229 241 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 151 167 229 251 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap241 hp6 (lt_of_not_ge h))
      have gt229 := lt_of_le_of_ne le229 (Ne.symm eq5)
      have le233 := gap229 hp5 gt229
      have eq5 : p5 = 233 := le_antisymm (le_of_not_gt fun h => cut5 (gap233 hp5 h)) le233
      by_cases h : p6 ≤ 241
      · exact lower 151 167 233 241 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.le eq4.le eq5.le h
      · exact upper 151 167 233 251 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.ge eq4.ge eq5.ge (gap241 hp6 (lt_of_not_ge h))
    have gt167 := lt_of_le_of_ne le167 (Ne.symm eq4)
    have le173 := gap167 hp4 gt167
    by_cases eq4 : p4 = 173
    · by_cases cut5 : 233 ≤ p5
      · have cut6 := gap233 hp6 (lt_of_le_of_lt cut5 h56)
        exact upper 151 173 233 239 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.ge eq4.ge cut5 cut6
      have le179 := gap173 hp5 (lt_of_eq_of_lt eq4.symm h45)
      by_cases eq5 : p5 = 179
      · by_cases h : p6 ≤ 331
        · exact lower 151 173 179 331 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 151 173 179 337 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap331 hp6 (lt_of_not_ge h))
      have gt179 := lt_of_le_of_ne le179 (Ne.symm eq5)
      have le181 := gap179 hp5 gt179
      by_cases eq5 : p5 = 181
      · by_cases h : p6 ≤ 317
        · exact lower 151 173 181 317 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 151 173 181 331 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap317 hp6 (lt_of_not_ge h))
      have gt181 := lt_of_le_of_ne le181 (Ne.symm eq5)
      have le191 := gap181 hp5 gt181
      by_cases eq5 : p5 = 191
      · by_cases h : p6 ≤ 293
        · exact lower 151 173 191 293 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 151 173 191 307 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap293 hp6 (lt_of_not_ge h))
      have gt191 := lt_of_le_of_ne le191 (Ne.symm eq5)
      have le193 := gap191 hp5 gt191
      by_cases eq5 : p5 = 193
      · by_cases h : p6 ≤ 283
        · exact lower 151 173 193 283 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 151 173 193 293 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap283 hp6 (lt_of_not_ge h))
      have gt193 := lt_of_le_of_ne le193 (Ne.symm eq5)
      have le197 := gap193 hp5 gt193
      by_cases eq5 : p5 = 197
      · by_cases h : p6 ≤ 283
        · exact lower 151 173 197 283 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 151 173 197 293 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap283 hp6 (lt_of_not_ge h))
      have gt197 := lt_of_le_of_ne le197 (Ne.symm eq5)
      have le199 := gap197 hp5 gt197
      by_cases eq5 : p5 = 199
      · by_cases h : p6 ≤ 277
        · exact lower 151 173 199 277 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 151 173 199 281 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap277 hp6 (lt_of_not_ge h))
      have gt199 := lt_of_le_of_ne le199 (Ne.symm eq5)
      have le211 := gap199 hp5 gt199
      by_cases eq5 : p5 = 211
      · by_cases h : p6 ≤ 257
        · exact lower 151 173 211 257 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 151 173 211 263 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap257 hp6 (lt_of_not_ge h))
      have gt211 := lt_of_le_of_ne le211 (Ne.symm eq5)
      have le223 := gap211 hp5 gt211
      by_cases eq5 : p5 = 223
      · by_cases h : p6 ≤ 241
        · exact lower 151 173 223 241 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 151 173 223 251 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap241 hp6 (lt_of_not_ge h))
      have gt223 := lt_of_le_of_ne le223 (Ne.symm eq5)
      have le227 := gap223 hp5 gt223
      by_cases eq5 : p5 = 227
      · by_cases h : p6 ≤ 233
        · exact lower 151 173 227 233 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 151 173 227 239 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap233 hp6 (lt_of_not_ge h))
      have gt227 := lt_of_le_of_ne le227 (Ne.symm eq5)
      have le229 := gap227 hp5 gt227
      have eq5 : p5 = 229 := le_antisymm (le_of_not_gt fun h => cut5 (gap229 hp5 h)) le229
      by_cases h : p6 ≤ 233
      · exact lower 151 173 229 233 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.le eq4.le eq5.le h
      · exact upper 151 173 229 239 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.ge eq4.ge eq5.ge (gap233 hp6 (lt_of_not_ge h))
    have gt173 := lt_of_le_of_ne le173 (Ne.symm eq4)
    have le179 := gap173 hp4 gt173
    by_cases eq4 : p4 = 179
    · by_cases cut5 : 227 ≤ p5
      · have cut6 := gap227 hp6 (lt_of_le_of_lt cut5 h56)
        exact upper 151 179 227 229 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.ge eq4.ge cut5 cut6
      have le181 := gap179 hp5 (lt_of_eq_of_lt eq4.symm h45)
      by_cases eq5 : p5 = 181
      · by_cases h : p6 ≤ 293
        · exact lower 151 179 181 293 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 151 179 181 307 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap293 hp6 (lt_of_not_ge h))
      have gt181 := lt_of_le_of_ne le181 (Ne.symm eq5)
      have le191 := gap181 hp5 gt181
      by_cases eq5 : p5 = 191
      · by_cases h : p6 ≤ 281
        · exact lower 151 179 191 281 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 151 179 191 283 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap281 hp6 (lt_of_not_ge h))
      have gt191 := lt_of_le_of_ne le191 (Ne.symm eq5)
      have le193 := gap191 hp5 gt191
      by_cases eq5 : p5 = 193
      · by_cases h : p6 ≤ 277
        · exact lower 151 179 193 277 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 151 179 193 281 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap277 hp6 (lt_of_not_ge h))
      have gt193 := lt_of_le_of_ne le193 (Ne.symm eq5)
      have le197 := gap193 hp5 gt193
      by_cases eq5 : p5 = 197
      · by_cases h : p6 ≤ 269
        · exact lower 151 179 197 269 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 151 179 197 271 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap269 hp6 (lt_of_not_ge h))
      have gt197 := lt_of_le_of_ne le197 (Ne.symm eq5)
      have le199 := gap197 hp5 gt197
      by_cases eq5 : p5 = 199
      · by_cases h : p6 ≤ 263
        · exact lower 151 179 199 263 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 151 179 199 269 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap263 hp6 (lt_of_not_ge h))
      have gt199 := lt_of_le_of_ne le199 (Ne.symm eq5)
      have le211 := gap199 hp5 gt199
      by_cases eq5 : p5 = 211
      · by_cases h : p6 ≤ 241
        · exact lower 151 179 211 241 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 151 179 211 251 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap241 hp6 (lt_of_not_ge h))
      have gt211 := lt_of_le_of_ne le211 (Ne.symm eq5)
      have le223 := gap211 hp5 gt211
      have eq5 : p5 = 223 := le_antisymm (le_of_not_gt fun h => cut5 (gap223 hp5 h)) le223
      by_cases h : p6 ≤ 229
      · exact lower 151 179 223 229 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.le eq4.le eq5.le h
      · exact upper 151 179 223 233 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.ge eq4.ge eq5.ge (gap229 hp6 (lt_of_not_ge h))
    have gt179 := lt_of_le_of_ne le179 (Ne.symm eq4)
    have le181 := gap179 hp4 gt179
    by_cases eq4 : p4 = 181
    · by_cases cut5 : 227 ≤ p5
      · have cut6 := gap227 hp6 (lt_of_le_of_lt cut5 h56)
        exact upper 151 181 227 229 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.ge eq4.ge cut5 cut6
      have le191 := gap181 hp5 (lt_of_eq_of_lt eq4.symm h45)
      by_cases eq5 : p5 = 191
      · by_cases h : p6 ≤ 271
        · exact lower 151 181 191 271 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 151 181 191 277 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap271 hp6 (lt_of_not_ge h))
      have gt191 := lt_of_le_of_ne le191 (Ne.symm eq5)
      have le193 := gap191 hp5 gt191
      by_cases eq5 : p5 = 193
      · by_cases h : p6 ≤ 271
        · exact lower 151 181 193 271 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 151 181 193 277 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap271 hp6 (lt_of_not_ge h))
      have gt193 := lt_of_le_of_ne le193 (Ne.symm eq5)
      have le197 := gap193 hp5 gt193
      by_cases eq5 : p5 = 197
      · by_cases h : p6 ≤ 263
        · exact lower 151 181 197 263 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 151 181 197 269 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap263 hp6 (lt_of_not_ge h))
      have gt197 := lt_of_le_of_ne le197 (Ne.symm eq5)
      have le199 := gap197 hp5 gt197
      by_cases eq5 : p5 = 199
      · by_cases h : p6 ≤ 257
        · exact lower 151 181 199 257 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 151 181 199 263 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap257 hp6 (lt_of_not_ge h))
      have gt199 := lt_of_le_of_ne le199 (Ne.symm eq5)
      have le211 := gap199 hp5 gt199
      by_cases eq5 : p5 = 211
      · by_cases h : p6 ≤ 241
        · exact lower 151 181 211 241 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 151 181 211 251 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap241 hp6 (lt_of_not_ge h))
      have gt211 := lt_of_le_of_ne le211 (Ne.symm eq5)
      have le223 := gap211 hp5 gt211
      have eq5 : p5 = 223 := le_antisymm (le_of_not_gt fun h => cut5 (gap223 hp5 h)) le223
      by_cases h : p6 ≤ 227
      · exact lower 151 181 223 227 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.le eq4.le eq5.le h
      · exact upper 151 181 223 229 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.ge eq4.ge eq5.ge (gap227 hp6 (lt_of_not_ge h))
    have gt181 := lt_of_le_of_ne le181 (Ne.symm eq4)
    have le191 := gap181 hp4 gt181
    by_cases eq4 : p4 = 191
    · by_cases cut5 : 223 ≤ p5
      · have cut6 := gap223 hp6 (lt_of_le_of_lt cut5 h56)
        exact upper 151 191 223 227 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.ge eq4.ge cut5 cut6
      have le193 := gap191 hp5 (lt_of_eq_of_lt eq4.symm h45)
      by_cases eq5 : p5 = 193
      · by_cases h : p6 ≤ 251
        · exact lower 151 191 193 251 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 151 191 193 257 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap251 hp6 (lt_of_not_ge h))
      have gt193 := lt_of_le_of_ne le193 (Ne.symm eq5)
      have le197 := gap193 hp5 gt193
      by_cases eq5 : p5 = 197
      · by_cases h : p6 ≤ 241
        · exact lower 151 191 197 241 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 151 191 197 251 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap241 hp6 (lt_of_not_ge h))
      have gt197 := lt_of_le_of_ne le197 (Ne.symm eq5)
      have le199 := gap197 hp5 gt197
      by_cases eq5 : p5 = 199
      · by_cases h : p6 ≤ 241
        · exact lower 151 191 199 241 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 151 191 199 251 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap241 hp6 (lt_of_not_ge h))
      have gt199 := lt_of_le_of_ne le199 (Ne.symm eq5)
      have le211 := gap199 hp5 gt199
      have eq5 : p5 = 211 := le_antisymm (le_of_not_gt fun h => cut5 (gap211 hp5 h)) le211
      by_cases h : p6 ≤ 227
      · exact lower 151 191 211 227 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.le eq4.le eq5.le h
      · exact upper 151 191 211 229 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.ge eq4.ge eq5.ge (gap227 hp6 (lt_of_not_ge h))
    have gt191 := lt_of_le_of_ne le191 (Ne.symm eq4)
    have le193 := gap191 hp4 gt191
    by_cases eq4 : p4 = 193
    · by_cases cut5 : 223 ≤ p5
      · have cut6 := gap223 hp6 (lt_of_le_of_lt cut5 h56)
        exact upper 151 193 223 227 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.ge eq4.ge cut5 cut6
      have le197 := gap193 hp5 (lt_of_eq_of_lt eq4.symm h45)
      by_cases eq5 : p5 = 197
      · by_cases h : p6 ≤ 241
        · exact lower 151 193 197 241 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 151 193 197 251 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap241 hp6 (lt_of_not_ge h))
      have gt197 := lt_of_le_of_ne le197 (Ne.symm eq5)
      have le199 := gap197 hp5 gt197
      by_cases eq5 : p5 = 199
      · by_cases h : p6 ≤ 239
        · exact lower 151 193 199 239 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 151 193 199 241 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap239 hp6 (lt_of_not_ge h))
      have gt199 := lt_of_le_of_ne le199 (Ne.symm eq5)
      have le211 := gap199 hp5 gt199
      have eq5 : p5 = 211 := le_antisymm (le_of_not_gt fun h => cut5 (gap211 hp5 h)) le211
      by_cases h : p6 ≤ 223
      · exact lower 151 193 211 223 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.le eq4.le eq5.le h
      · exact upper 151 193 211 227 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.ge eq4.ge eq5.ge (gap223 hp6 (lt_of_not_ge h))
    have gt193 := lt_of_le_of_ne le193 (Ne.symm eq4)
    have le197 := gap193 hp4 gt193
    have eq4 : p4 = 197 := le_antisymm (le_of_not_gt fun h => cut4 (gap197 hp4 h)) le197
    by_cases cut5 : 211 ≤ p5
    · have cut6 := gap211 hp6 (lt_of_le_of_lt cut5 h56)
      exact upper 151 197 211 223 (by decide) (by decide) (by decide) (by decide) (by decide)
        eq3.ge eq4.ge cut5 cut6
    have le199 := gap197 hp5 (lt_of_eq_of_lt eq4.symm h45)
    have eq5 : p5 = 199 := le_antisymm (le_of_not_gt fun h => cut5 (gap199 hp5 h)) le199
    by_cases h : p6 ≤ 233
    · exact lower 151 197 199 233 (by decide) (by decide) (by decide) (by decide) (by decide)
        eq3.le eq4.le eq5.le h
    · exact upper 151 197 199 239 (by decide) (by decide) (by decide) (by decide) (by decide)
        eq3.ge eq4.ge eq5.ge (gap233 hp6 (lt_of_not_ge h))
  have gt151 := lt_of_le_of_ne le151 (Ne.symm eq3)
  have le157 := gap151 hp3 gt151
  by_cases eq3 : p3 = 157
  · by_cases cut4 : 199 ≤ p4
    · have cut5 := gap199 hp5 (lt_of_le_of_lt cut4 h45)
      have cut6 := gap211 hp6 (lt_of_le_of_lt cut5 h56)
      exact upper 157 199 211 223 (by decide) (by decide) (by decide) (by decide) (by decide)
        eq3.ge cut4 cut5 cut6
    have le163 := gap157 hp4 (lt_of_eq_of_lt eq3.symm h34)
    by_cases eq4 : p4 = 163
    · by_cases cut5 : 233 ≤ p5
      · have cut6 := gap233 hp6 (lt_of_le_of_lt cut5 h56)
        exact upper 157 163 233 239 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.ge eq4.ge cut5 cut6
      have le167 := gap163 hp5 (lt_of_eq_of_lt eq4.symm h45)
      by_cases eq5 : p5 = 167
      · by_cases h : p6 ≤ 397
        · exact lower 157 163 167 397 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 157 163 167 401 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap397 hp6 (lt_of_not_ge h))
      have gt167 := lt_of_le_of_ne le167 (Ne.symm eq5)
      have le173 := gap167 hp5 gt167
      by_cases eq5 : p5 = 173
      · by_cases h : p6 ≤ 367
        · exact lower 157 163 173 367 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 157 163 173 373 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap367 hp6 (lt_of_not_ge h))
      have gt173 := lt_of_le_of_ne le173 (Ne.symm eq5)
      have le179 := gap173 hp5 gt173
      by_cases eq5 : p5 = 179
      · by_cases h : p6 ≤ 337
        · exact lower 157 163 179 337 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 157 163 179 347 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap337 hp6 (lt_of_not_ge h))
      have gt179 := lt_of_le_of_ne le179 (Ne.symm eq5)
      have le181 := gap179 hp5 gt179
      by_cases eq5 : p5 = 181
      · by_cases h : p6 ≤ 331
        · exact lower 157 163 181 331 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 157 163 181 337 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap331 hp6 (lt_of_not_ge h))
      have gt181 := lt_of_le_of_ne le181 (Ne.symm eq5)
      have le191 := gap181 hp5 gt181
      by_cases eq5 : p5 = 191
      · by_cases h : p6 ≤ 293
        · exact lower 157 163 191 293 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 157 163 191 307 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap293 hp6 (lt_of_not_ge h))
      have gt191 := lt_of_le_of_ne le191 (Ne.symm eq5)
      have le193 := gap191 hp5 gt191
      by_cases eq5 : p5 = 193
      · by_cases h : p6 ≤ 293
        · exact lower 157 163 193 293 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 157 163 193 307 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap293 hp6 (lt_of_not_ge h))
      have gt193 := lt_of_le_of_ne le193 (Ne.symm eq5)
      have le197 := gap193 hp5 gt193
      by_cases eq5 : p5 = 197
      · by_cases h : p6 ≤ 283
        · exact lower 157 163 197 283 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 157 163 197 293 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap283 hp6 (lt_of_not_ge h))
      have gt197 := lt_of_le_of_ne le197 (Ne.symm eq5)
      have le199 := gap197 hp5 gt197
      by_cases eq5 : p5 = 199
      · by_cases h : p6 ≤ 283
        · exact lower 157 163 199 283 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 157 163 199 293 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap283 hp6 (lt_of_not_ge h))
      have gt199 := lt_of_le_of_ne le199 (Ne.symm eq5)
      have le211 := gap199 hp5 gt199
      by_cases eq5 : p5 = 211
      · by_cases h : p6 ≤ 263
        · exact lower 157 163 211 263 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 157 163 211 269 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap263 hp6 (lt_of_not_ge h))
      have gt211 := lt_of_le_of_ne le211 (Ne.symm eq5)
      have le223 := gap211 hp5 gt211
      by_cases eq5 : p5 = 223
      · by_cases h : p6 ≤ 241
        · exact lower 157 163 223 241 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 157 163 223 251 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap241 hp6 (lt_of_not_ge h))
      have gt223 := lt_of_le_of_ne le223 (Ne.symm eq5)
      have le227 := gap223 hp5 gt223
      by_cases eq5 : p5 = 227
      · by_cases h : p6 ≤ 241
        · exact lower 157 163 227 241 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 157 163 227 251 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap241 hp6 (lt_of_not_ge h))
      have gt227 := lt_of_le_of_ne le227 (Ne.symm eq5)
      have le229 := gap227 hp5 gt227
      have eq5 : p5 = 229 := le_antisymm (le_of_not_gt fun h => cut5 (gap229 hp5 h)) le229
      by_cases h : p6 ≤ 241
      · exact lower 157 163 229 241 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.le eq4.le eq5.le h
      · exact upper 157 163 229 251 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.ge eq4.ge eq5.ge (gap241 hp6 (lt_of_not_ge h))
    have gt163 := lt_of_le_of_ne le163 (Ne.symm eq4)
    have le167 := gap163 hp4 gt163
    by_cases eq4 : p4 = 167
    · by_cases cut5 : 233 ≤ p5
      · have cut6 := gap233 hp6 (lt_of_le_of_lt cut5 h56)
        exact upper 157 167 233 239 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.ge eq4.ge cut5 cut6
      have le173 := gap167 hp5 (lt_of_eq_of_lt eq4.symm h45)
      by_cases eq5 : p5 = 173
      · by_cases h : p6 ≤ 349
        · exact lower 157 167 173 349 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 157 167 173 353 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap349 hp6 (lt_of_not_ge h))
      have gt173 := lt_of_le_of_ne le173 (Ne.symm eq5)
      have le179 := gap173 hp5 gt173
      by_cases eq5 : p5 = 179
      · by_cases h : p6 ≤ 317
        · exact lower 157 167 179 317 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 157 167 179 331 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap317 hp6 (lt_of_not_ge h))
      have gt179 := lt_of_le_of_ne le179 (Ne.symm eq5)
      have le181 := gap179 hp5 gt179
      by_cases eq5 : p5 = 181
      · by_cases h : p6 ≤ 317
        · exact lower 157 167 181 317 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 157 167 181 331 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap317 hp6 (lt_of_not_ge h))
      have gt181 := lt_of_le_of_ne le181 (Ne.symm eq5)
      have le191 := gap181 hp5 gt181
      by_cases eq5 : p5 = 191
      · by_cases h : p6 ≤ 293
        · exact lower 157 167 191 293 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 157 167 191 307 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap293 hp6 (lt_of_not_ge h))
      have gt191 := lt_of_le_of_ne le191 (Ne.symm eq5)
      have le193 := gap191 hp5 gt191
      by_cases eq5 : p5 = 193
      · by_cases h : p6 ≤ 283
        · exact lower 157 167 193 283 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 157 167 193 293 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap283 hp6 (lt_of_not_ge h))
      have gt193 := lt_of_le_of_ne le193 (Ne.symm eq5)
      have le197 := gap193 hp5 gt193
      by_cases eq5 : p5 = 197
      · by_cases h : p6 ≤ 277
        · exact lower 157 167 197 277 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 157 167 197 281 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap277 hp6 (lt_of_not_ge h))
      have gt197 := lt_of_le_of_ne le197 (Ne.symm eq5)
      have le199 := gap197 hp5 gt197
      by_cases eq5 : p5 = 199
      · by_cases h : p6 ≤ 271
        · exact lower 157 167 199 271 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 157 167 199 277 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap271 hp6 (lt_of_not_ge h))
      have gt199 := lt_of_le_of_ne le199 (Ne.symm eq5)
      have le211 := gap199 hp5 gt199
      by_cases eq5 : p5 = 211
      · by_cases h : p6 ≤ 251
        · exact lower 157 167 211 251 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 157 167 211 257 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap251 hp6 (lt_of_not_ge h))
      have gt211 := lt_of_le_of_ne le211 (Ne.symm eq5)
      have le223 := gap211 hp5 gt211
      by_cases eq5 : p5 = 223
      · by_cases h : p6 ≤ 239
        · exact lower 157 167 223 239 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 157 167 223 241 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap239 hp6 (lt_of_not_ge h))
      have gt223 := lt_of_le_of_ne le223 (Ne.symm eq5)
      have le227 := gap223 hp5 gt223
      by_cases eq5 : p5 = 227
      · by_cases h : p6 ≤ 233
        · exact lower 157 167 227 233 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 157 167 227 239 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap233 hp6 (lt_of_not_ge h))
      have gt227 := lt_of_le_of_ne le227 (Ne.symm eq5)
      have le229 := gap227 hp5 gt227
      have eq5 : p5 = 229 := le_antisymm (le_of_not_gt fun h => cut5 (gap229 hp5 h)) le229
      by_cases h : p6 ≤ 233
      · exact lower 157 167 229 233 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.le eq4.le eq5.le h
      · exact upper 157 167 229 239 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.ge eq4.ge eq5.ge (gap233 hp6 (lt_of_not_ge h))
    have gt167 := lt_of_le_of_ne le167 (Ne.symm eq4)
    have le173 := gap167 hp4 gt167
    by_cases eq4 : p4 = 173
    · by_cases cut5 : 227 ≤ p5
      · have cut6 := gap227 hp6 (lt_of_le_of_lt cut5 h56)
        exact upper 157 173 227 229 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.ge eq4.ge cut5 cut6
      have le179 := gap173 hp5 (lt_of_eq_of_lt eq4.symm h45)
      by_cases eq5 : p5 = 179
      · by_cases h : p6 ≤ 293
        · exact lower 157 173 179 293 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 157 173 179 307 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap293 hp6 (lt_of_not_ge h))
      have gt179 := lt_of_le_of_ne le179 (Ne.symm eq5)
      have le181 := gap179 hp5 gt179
      by_cases eq5 : p5 = 181
      · by_cases h : p6 ≤ 293
        · exact lower 157 173 181 293 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 157 173 181 307 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap293 hp6 (lt_of_not_ge h))
      have gt181 := lt_of_le_of_ne le181 (Ne.symm eq5)
      have le191 := gap181 hp5 gt181
      by_cases eq5 : p5 = 191
      · by_cases h : p6 ≤ 271
        · exact lower 157 173 191 271 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 157 173 191 277 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap271 hp6 (lt_of_not_ge h))
      have gt191 := lt_of_le_of_ne le191 (Ne.symm eq5)
      have le193 := gap191 hp5 gt191
      by_cases eq5 : p5 = 193
      · by_cases h : p6 ≤ 271
        · exact lower 157 173 193 271 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 157 173 193 277 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap271 hp6 (lt_of_not_ge h))
      have gt193 := lt_of_le_of_ne le193 (Ne.symm eq5)
      have le197 := gap193 hp5 gt193
      by_cases eq5 : p5 = 197
      · by_cases h : p6 ≤ 263
        · exact lower 157 173 197 263 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 157 173 197 269 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap263 hp6 (lt_of_not_ge h))
      have gt197 := lt_of_le_of_ne le197 (Ne.symm eq5)
      have le199 := gap197 hp5 gt197
      by_cases eq5 : p5 = 199
      · by_cases h : p6 ≤ 257
        · exact lower 157 173 199 257 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 157 173 199 263 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap257 hp6 (lt_of_not_ge h))
      have gt199 := lt_of_le_of_ne le199 (Ne.symm eq5)
      have le211 := gap199 hp5 gt199
      by_cases eq5 : p5 = 211
      · by_cases h : p6 ≤ 241
        · exact lower 157 173 211 241 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 157 173 211 251 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap241 hp6 (lt_of_not_ge h))
      have gt211 := lt_of_le_of_ne le211 (Ne.symm eq5)
      have le223 := gap211 hp5 gt211
      have eq5 : p5 = 223 := le_antisymm (le_of_not_gt fun h => cut5 (gap223 hp5 h)) le223
      by_cases h : p6 ≤ 229
      · exact lower 157 173 223 229 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.le eq4.le eq5.le h
      · exact upper 157 173 223 233 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.ge eq4.ge eq5.ge (gap229 hp6 (lt_of_not_ge h))
    have gt173 := lt_of_le_of_ne le173 (Ne.symm eq4)
    have le179 := gap173 hp4 gt173
    by_cases eq4 : p4 = 179
    · by_cases cut5 : 223 ≤ p5
      · have cut6 := gap223 hp6 (lt_of_le_of_lt cut5 h56)
        exact upper 157 179 223 227 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.ge eq4.ge cut5 cut6
      have le181 := gap179 hp5 (lt_of_eq_of_lt eq4.symm h45)
      by_cases eq5 : p5 = 181
      · by_cases h : p6 ≤ 283
        · exact lower 157 179 181 283 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 157 179 181 293 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap283 hp6 (lt_of_not_ge h))
      have gt181 := lt_of_le_of_ne le181 (Ne.symm eq5)
      have le191 := gap181 hp5 gt181
      by_cases eq5 : p5 = 191
      · by_cases h : p6 ≤ 257
        · exact lower 157 179 191 257 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 157 179 191 263 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap257 hp6 (lt_of_not_ge h))
      have gt191 := lt_of_le_of_ne le191 (Ne.symm eq5)
      have le193 := gap191 hp5 gt191
      by_cases eq5 : p5 = 193
      · by_cases h : p6 ≤ 257
        · exact lower 157 179 193 257 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 157 179 193 263 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap257 hp6 (lt_of_not_ge h))
      have gt193 := lt_of_le_of_ne le193 (Ne.symm eq5)
      have le197 := gap193 hp5 gt193
      by_cases eq5 : p5 = 197
      · by_cases h : p6 ≤ 251
        · exact lower 157 179 197 251 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 157 179 197 257 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap251 hp6 (lt_of_not_ge h))
      have gt197 := lt_of_le_of_ne le197 (Ne.symm eq5)
      have le199 := gap197 hp5 gt197
      by_cases eq5 : p5 = 199
      · by_cases h : p6 ≤ 241
        · exact lower 157 179 199 241 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 157 179 199 251 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap241 hp6 (lt_of_not_ge h))
      have gt199 := lt_of_le_of_ne le199 (Ne.symm eq5)
      have le211 := gap199 hp5 gt199
      have eq5 : p5 = 211 := le_antisymm (le_of_not_gt fun h => cut5 (gap211 hp5 h)) le211
      by_cases h : p6 ≤ 229
      · exact lower 157 179 211 229 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.le eq4.le eq5.le h
      · exact upper 157 179 211 233 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.ge eq4.ge eq5.ge (gap229 hp6 (lt_of_not_ge h))
    have gt179 := lt_of_le_of_ne le179 (Ne.symm eq4)
    have le181 := gap179 hp4 gt179
    by_cases eq4 : p4 = 181
    · by_cases cut5 : 223 ≤ p5
      · have cut6 := gap223 hp6 (lt_of_le_of_lt cut5 h56)
        exact upper 157 181 223 227 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.ge eq4.ge cut5 cut6
      have le191 := gap181 hp5 (lt_of_eq_of_lt eq4.symm h45)
      by_cases eq5 : p5 = 191
      · by_cases h : p6 ≤ 257
        · exact lower 157 181 191 257 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 157 181 191 263 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap257 hp6 (lt_of_not_ge h))
      have gt191 := lt_of_le_of_ne le191 (Ne.symm eq5)
      have le193 := gap191 hp5 gt191
      by_cases eq5 : p5 = 193
      · by_cases h : p6 ≤ 251
        · exact lower 157 181 193 251 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 157 181 193 257 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap251 hp6 (lt_of_not_ge h))
      have gt193 := lt_of_le_of_ne le193 (Ne.symm eq5)
      have le197 := gap193 hp5 gt193
      by_cases eq5 : p5 = 197
      · by_cases h : p6 ≤ 241
        · exact lower 157 181 197 241 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 157 181 197 251 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap241 hp6 (lt_of_not_ge h))
      have gt197 := lt_of_le_of_ne le197 (Ne.symm eq5)
      have le199 := gap197 hp5 gt197
      by_cases eq5 : p5 = 199
      · by_cases h : p6 ≤ 241
        · exact lower 157 181 199 241 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 157 181 199 251 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap241 hp6 (lt_of_not_ge h))
      have gt199 := lt_of_le_of_ne le199 (Ne.symm eq5)
      have le211 := gap199 hp5 gt199
      have eq5 : p5 = 211 := le_antisymm (le_of_not_gt fun h => cut5 (gap211 hp5 h)) le211
      by_cases h : p6 ≤ 229
      · exact lower 157 181 211 229 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.le eq4.le eq5.le h
      · exact upper 157 181 211 233 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.ge eq4.ge eq5.ge (gap229 hp6 (lt_of_not_ge h))
    have gt181 := lt_of_le_of_ne le181 (Ne.symm eq4)
    have le191 := gap181 hp4 gt181
    by_cases eq4 : p4 = 191
    · by_cases cut5 : 211 ≤ p5
      · have cut6 := gap211 hp6 (lt_of_le_of_lt cut5 h56)
        exact upper 157 191 211 223 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.ge eq4.ge cut5 cut6
      have le193 := gap191 hp5 (lt_of_eq_of_lt eq4.symm h45)
      by_cases eq5 : p5 = 193
      · by_cases h : p6 ≤ 233
        · exact lower 157 191 193 233 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 157 191 193 239 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap233 hp6 (lt_of_not_ge h))
      have gt193 := lt_of_le_of_ne le193 (Ne.symm eq5)
      have le197 := gap193 hp5 gt193
      by_cases eq5 : p5 = 197
      · by_cases h : p6 ≤ 229
        · exact lower 157 191 197 229 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 157 191 197 233 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap229 hp6 (lt_of_not_ge h))
      have gt197 := lt_of_le_of_ne le197 (Ne.symm eq5)
      have le199 := gap197 hp5 gt197
      have eq5 : p5 = 199 := le_antisymm (le_of_not_gt fun h => cut5 (gap199 hp5 h)) le199
      by_cases h : p6 ≤ 227
      · exact lower 157 191 199 227 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.le eq4.le eq5.le h
      · exact upper 157 191 199 229 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.ge eq4.ge eq5.ge (gap227 hp6 (lt_of_not_ge h))
    have gt191 := lt_of_le_of_ne le191 (Ne.symm eq4)
    have le193 := gap191 hp4 gt191
    by_cases eq4 : p4 = 193
    · by_cases cut5 : 211 ≤ p5
      · have cut6 := gap211 hp6 (lt_of_le_of_lt cut5 h56)
        exact upper 157 193 211 223 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.ge eq4.ge cut5 cut6
      have le197 := gap193 hp5 (lt_of_eq_of_lt eq4.symm h45)
      by_cases eq5 : p5 = 197
      · by_cases h : p6 ≤ 227
        · exact lower 157 193 197 227 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 157 193 197 229 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap227 hp6 (lt_of_not_ge h))
      have gt197 := lt_of_le_of_ne le197 (Ne.symm eq5)
      have le199 := gap197 hp5 gt197
      have eq5 : p5 = 199 := le_antisymm (le_of_not_gt fun h => cut5 (gap199 hp5 h)) le199
      by_cases h : p6 ≤ 223
      · exact lower 157 193 199 223 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.le eq4.le eq5.le h
      · exact upper 157 193 199 227 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.ge eq4.ge eq5.ge (gap223 hp6 (lt_of_not_ge h))
    have gt193 := lt_of_le_of_ne le193 (Ne.symm eq4)
    have le197 := gap193 hp4 gt193
    have eq4 : p4 = 197 := le_antisymm (le_of_not_gt fun h => cut4 (gap197 hp4 h)) le197
    by_cases cut5 : 211 ≤ p5
    · have cut6 := gap211 hp6 (lt_of_le_of_lt cut5 h56)
      exact upper 157 197 211 223 (by decide) (by decide) (by decide) (by decide) (by decide)
        eq3.ge eq4.ge cut5 cut6
    have le199 := gap197 hp5 (lt_of_eq_of_lt eq4.symm h45)
    have eq5 : p5 = 199 := le_antisymm (le_of_not_gt fun h => cut5 (gap199 hp5 h)) le199
    by_cases h : p6 ≤ 211
    · exact lower 157 197 199 211 (by decide) (by decide) (by decide) (by decide) (by decide)
        eq3.le eq4.le eq5.le h
    · exact upper 157 197 199 223 (by decide) (by decide) (by decide) (by decide) (by decide)
        eq3.ge eq4.ge eq5.ge (gap211 hp6 (lt_of_not_ge h))
  have gt157 := lt_of_le_of_ne le157 (Ne.symm eq3)
  have le163 := gap157 hp3 gt157
  by_cases eq3 : p3 = 163
  · by_cases cut4 : 197 ≤ p4
    · have cut5 := gap197 hp5 (lt_of_le_of_lt cut4 h45)
      have cut6 := gap199 hp6 (lt_of_le_of_lt cut5 h56)
      exact upper 163 197 199 211 (by decide) (by decide) (by decide) (by decide) (by decide)
        eq3.ge cut4 cut5 cut6
    have le167 := gap163 hp4 (lt_of_eq_of_lt eq3.symm h34)
    by_cases eq4 : p4 = 167
    · by_cases cut5 : 227 ≤ p5
      · have cut6 := gap227 hp6 (lt_of_le_of_lt cut5 h56)
        exact upper 163 167 227 229 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.ge eq4.ge cut5 cut6
      have le173 := gap167 hp5 (lt_of_eq_of_lt eq4.symm h45)
      by_cases eq5 : p5 = 173
      · by_cases h : p6 ≤ 317
        · exact lower 163 167 173 317 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 163 167 173 331 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap317 hp6 (lt_of_not_ge h))
      have gt173 := lt_of_le_of_ne le173 (Ne.symm eq5)
      have le179 := gap173 hp5 gt173
      by_cases eq5 : p5 = 179
      · by_cases h : p6 ≤ 293
        · exact lower 163 167 179 293 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 163 167 179 307 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap293 hp6 (lt_of_not_ge h))
      have gt179 := lt_of_le_of_ne le179 (Ne.symm eq5)
      have le181 := gap179 hp5 gt179
      by_cases eq5 : p5 = 181
      · by_cases h : p6 ≤ 293
        · exact lower 163 167 181 293 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 163 167 181 307 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap293 hp6 (lt_of_not_ge h))
      have gt181 := lt_of_le_of_ne le181 (Ne.symm eq5)
      have le191 := gap181 hp5 gt181
      by_cases eq5 : p5 = 191
      · by_cases h : p6 ≤ 271
        · exact lower 163 167 191 271 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 163 167 191 277 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap271 hp6 (lt_of_not_ge h))
      have gt191 := lt_of_le_of_ne le191 (Ne.symm eq5)
      have le193 := gap191 hp5 gt191
      by_cases eq5 : p5 = 193
      · by_cases h : p6 ≤ 269
        · exact lower 163 167 193 269 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 163 167 193 271 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap269 hp6 (lt_of_not_ge h))
      have gt193 := lt_of_le_of_ne le193 (Ne.symm eq5)
      have le197 := gap193 hp5 gt193
      by_cases eq5 : p5 = 197
      · by_cases h : p6 ≤ 263
        · exact lower 163 167 197 263 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 163 167 197 269 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap263 hp6 (lt_of_not_ge h))
      have gt197 := lt_of_le_of_ne le197 (Ne.symm eq5)
      have le199 := gap197 hp5 gt197
      by_cases eq5 : p5 = 199
      · by_cases h : p6 ≤ 257
        · exact lower 163 167 199 257 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 163 167 199 263 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap257 hp6 (lt_of_not_ge h))
      have gt199 := lt_of_le_of_ne le199 (Ne.symm eq5)
      have le211 := gap199 hp5 gt199
      by_cases eq5 : p5 = 211
      · by_cases h : p6 ≤ 241
        · exact lower 163 167 211 241 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 163 167 211 251 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap241 hp6 (lt_of_not_ge h))
      have gt211 := lt_of_le_of_ne le211 (Ne.symm eq5)
      have le223 := gap211 hp5 gt211
      have eq5 : p5 = 223 := le_antisymm (le_of_not_gt fun h => cut5 (gap223 hp5 h)) le223
      by_cases h : p6 ≤ 227
      · exact lower 163 167 223 227 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.le eq4.le eq5.le h
      · exact upper 163 167 223 229 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.ge eq4.ge eq5.ge (gap227 hp6 (lt_of_not_ge h))
    have gt167 := lt_of_le_of_ne le167 (Ne.symm eq4)
    have le173 := gap167 hp4 gt167
    by_cases eq4 : p4 = 173
    · by_cases cut5 : 223 ≤ p5
      · have cut6 := gap223 hp6 (lt_of_le_of_lt cut5 h56)
        exact upper 163 173 223 227 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.ge eq4.ge cut5 cut6
      have le179 := gap173 hp5 (lt_of_eq_of_lt eq4.symm h45)
      by_cases eq5 : p5 = 179
      · by_cases h : p6 ≤ 283
        · exact lower 163 173 179 283 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 163 173 179 293 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap283 hp6 (lt_of_not_ge h))
      have gt179 := lt_of_le_of_ne le179 (Ne.symm eq5)
      have le181 := gap179 hp5 gt179
      by_cases eq5 : p5 = 181
      · by_cases h : p6 ≤ 281
        · exact strict 163 173 181 281 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3 eq4.le eq5 h
        · exact upper 163 173 181 283 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap281 hp6 (lt_of_not_ge h))
      have gt181 := lt_of_le_of_ne le181 (Ne.symm eq5)
      have le191 := gap181 hp5 gt181
      by_cases eq5 : p5 = 191
      · by_cases h : p6 ≤ 257
        · exact lower 163 173 191 257 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 163 173 191 263 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap257 hp6 (lt_of_not_ge h))
      have gt191 := lt_of_le_of_ne le191 (Ne.symm eq5)
      have le193 := gap191 hp5 gt191
      by_cases eq5 : p5 = 193
      · by_cases h : p6 ≤ 251
        · exact lower 163 173 193 251 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 163 173 193 257 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap251 hp6 (lt_of_not_ge h))
      have gt193 := lt_of_le_of_ne le193 (Ne.symm eq5)
      have le197 := gap193 hp5 gt193
      by_cases eq5 : p5 = 197
      · by_cases h : p6 ≤ 241
        · exact lower 163 173 197 241 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 163 173 197 251 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap241 hp6 (lt_of_not_ge h))
      have gt197 := lt_of_le_of_ne le197 (Ne.symm eq5)
      have le199 := gap197 hp5 gt197
      by_cases eq5 : p5 = 199
      · by_cases h : p6 ≤ 241
        · exact lower 163 173 199 241 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 163 173 199 251 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap241 hp6 (lt_of_not_ge h))
      have gt199 := lt_of_le_of_ne le199 (Ne.symm eq5)
      have le211 := gap199 hp5 gt199
      have eq5 : p5 = 211 := le_antisymm (le_of_not_gt fun h => cut5 (gap211 hp5 h)) le211
      by_cases h : p6 ≤ 229
      · exact lower 163 173 211 229 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.le eq4.le eq5.le h
      · exact upper 163 173 211 233 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.ge eq4.ge eq5.ge (gap229 hp6 (lt_of_not_ge h))
    have gt173 := lt_of_le_of_ne le173 (Ne.symm eq4)
    have le179 := gap173 hp4 gt173
    by_cases eq4 : p4 = 179
    · by_cases cut5 : 211 ≤ p5
      · have cut6 := gap211 hp6 (lt_of_le_of_lt cut5 h56)
        exact upper 163 179 211 223 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.ge eq4.ge cut5 cut6
      have le181 := gap179 hp5 (lt_of_eq_of_lt eq4.symm h45)
      by_cases eq5 : p5 = 181
      · by_cases h : p6 ≤ 263
        · exact lower 163 179 181 263 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 163 179 181 269 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap263 hp6 (lt_of_not_ge h))
      have gt181 := lt_of_le_of_ne le181 (Ne.symm eq5)
      have le191 := gap181 hp5 gt181
      by_cases eq5 : p5 = 191
      · by_cases h : p6 ≤ 241
        · exact lower 163 179 191 241 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 163 179 191 251 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap241 hp6 (lt_of_not_ge h))
      have gt191 := lt_of_le_of_ne le191 (Ne.symm eq5)
      have le193 := gap191 hp5 gt191
      by_cases eq5 : p5 = 193
      · by_cases h : p6 ≤ 241
        · exact lower 163 179 193 241 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 163 179 193 251 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap241 hp6 (lt_of_not_ge h))
      have gt193 := lt_of_le_of_ne le193 (Ne.symm eq5)
      have le197 := gap193 hp5 gt193
      by_cases eq5 : p5 = 197
      · by_cases h : p6 ≤ 233
        · exact lower 163 179 197 233 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 163 179 197 239 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap233 hp6 (lt_of_not_ge h))
      have gt197 := lt_of_le_of_ne le197 (Ne.symm eq5)
      have le199 := gap197 hp5 gt197
      have eq5 : p5 = 199 := le_antisymm (le_of_not_gt fun h => cut5 (gap199 hp5 h)) le199
      by_cases h : p6 ≤ 233
      · exact lower 163 179 199 233 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.le eq4.le eq5.le h
      · exact upper 163 179 199 239 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.ge eq4.ge eq5.ge (gap233 hp6 (lt_of_not_ge h))
    have gt179 := lt_of_le_of_ne le179 (Ne.symm eq4)
    have le181 := gap179 hp4 gt179
    by_cases eq4 : p4 = 181
    · by_cases cut5 : 211 ≤ p5
      · have cut6 := gap211 hp6 (lt_of_le_of_lt cut5 h56)
        exact upper 163 181 211 223 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.ge eq4.ge cut5 cut6
      have le191 := gap181 hp5 (lt_of_eq_of_lt eq4.symm h45)
      by_cases eq5 : p5 = 191
      · by_cases h : p6 ≤ 241
        · exact lower 163 181 191 241 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 163 181 191 251 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap241 hp6 (lt_of_not_ge h))
      have gt191 := lt_of_le_of_ne le191 (Ne.symm eq5)
      have le193 := gap191 hp5 gt191
      by_cases eq5 : p5 = 193
      · by_cases h : p6 ≤ 239
        · exact lower 163 181 193 239 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 163 181 193 241 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap239 hp6 (lt_of_not_ge h))
      have gt193 := lt_of_le_of_ne le193 (Ne.symm eq5)
      have le197 := gap193 hp5 gt193
      by_cases eq5 : p5 = 197
      · by_cases h : p6 ≤ 233
        · exact lower 163 181 197 233 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 163 181 197 239 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap233 hp6 (lt_of_not_ge h))
      have gt197 := lt_of_le_of_ne le197 (Ne.symm eq5)
      have le199 := gap197 hp5 gt197
      have eq5 : p5 = 199 := le_antisymm (le_of_not_gt fun h => cut5 (gap199 hp5 h)) le199
      by_cases h : p6 ≤ 229
      · exact lower 163 181 199 229 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.le eq4.le eq5.le h
      · exact upper 163 181 199 233 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.ge eq4.ge eq5.ge (gap229 hp6 (lt_of_not_ge h))
    have gt181 := lt_of_le_of_ne le181 (Ne.symm eq4)
    have le191 := gap181 hp4 gt181
    by_cases eq4 : p4 = 191
    · by_cases cut5 : 211 ≤ p5
      · have cut6 := gap211 hp6 (lt_of_le_of_lt cut5 h56)
        exact upper 163 191 211 223 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.ge eq4.ge cut5 cut6
      have le193 := gap191 hp5 (lt_of_eq_of_lt eq4.symm h45)
      by_cases eq5 : p5 = 193
      · by_cases h : p6 ≤ 223
        · exact lower 163 191 193 223 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 163 191 193 227 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap223 hp6 (lt_of_not_ge h))
      have gt193 := lt_of_le_of_ne le193 (Ne.symm eq5)
      have le197 := gap193 hp5 gt193
      by_cases eq5 : p5 = 197
      · by_cases h : p6 ≤ 211
        · exact lower 163 191 197 211 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 163 191 197 223 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap211 hp6 (lt_of_not_ge h))
      have gt197 := lt_of_le_of_ne le197 (Ne.symm eq5)
      have le199 := gap197 hp5 gt197
      have eq5 : p5 = 199 := le_antisymm (le_of_not_gt fun h => cut5 (gap199 hp5 h)) le199
      by_cases h : p6 ≤ 211
      · exact lower 163 191 199 211 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.le eq4.le eq5.le h
      · exact upper 163 191 199 223 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.ge eq4.ge eq5.ge (gap211 hp6 (lt_of_not_ge h))
    have gt191 := lt_of_le_of_ne le191 (Ne.symm eq4)
    have le193 := gap191 hp4 gt191
    have eq4 : p4 = 193 := le_antisymm (le_of_not_gt fun h => cut4 (gap193 hp4 h)) le193
    by_cases cut5 : 211 ≤ p5
    · have cut6 := gap211 hp6 (lt_of_le_of_lt cut5 h56)
      exact upper 163 193 211 223 (by decide) (by decide) (by decide) (by decide) (by decide)
        eq3.ge eq4.ge cut5 cut6
    have le197 := gap193 hp5 (lt_of_eq_of_lt eq4.symm h45)
    by_cases eq5 : p5 = 197
    · by_cases h : p6 ≤ 211
      · exact lower 163 193 197 211 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.le eq4.le eq5.le h
      · exact upper 163 193 197 223 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.ge eq4.ge eq5.ge (gap211 hp6 (lt_of_not_ge h))
    have gt197 := lt_of_le_of_ne le197 (Ne.symm eq5)
    have le199 := gap197 hp5 gt197
    have eq5 : p5 = 199 := le_antisymm (le_of_not_gt fun h => cut5 (gap199 hp5 h)) le199
    by_cases h : p6 ≤ 211
    · exact lower 163 193 199 211 (by decide) (by decide) (by decide) (by decide) (by decide)
        eq3.le eq4.le eq5.le h
    · exact upper 163 193 199 223 (by decide) (by decide) (by decide) (by decide) (by decide)
        eq3.ge eq4.ge eq5.ge (gap211 hp6 (lt_of_not_ge h))
  have gt163 := lt_of_le_of_ne le163 (Ne.symm eq3)
  have le167 := gap163 hp3 gt163
  by_cases eq3 : p3 = 167
  · by_cases cut4 : 197 ≤ p4
    · have cut5 := gap197 hp5 (lt_of_le_of_lt cut4 h45)
      have cut6 := gap199 hp6 (lt_of_le_of_lt cut5 h56)
      exact upper 167 197 199 211 (by decide) (by decide) (by decide) (by decide) (by decide)
        eq3.ge cut4 cut5 cut6
    have le173 := gap167 hp4 (lt_of_eq_of_lt eq3.symm h34)
    by_cases eq4 : p4 = 173
    · by_cases cut5 : 211 ≤ p5
      · have cut6 := gap211 hp6 (lt_of_le_of_lt cut5 h56)
        exact upper 167 173 211 223 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.ge eq4.ge cut5 cut6
      have le179 := gap173 hp5 (lt_of_eq_of_lt eq4.symm h45)
      by_cases eq5 : p5 = 179
      · by_cases h : p6 ≤ 271
        · exact lower 167 173 179 271 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 167 173 179 277 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap271 hp6 (lt_of_not_ge h))
      have gt179 := lt_of_le_of_ne le179 (Ne.symm eq5)
      have le181 := gap179 hp5 gt179
      by_cases eq5 : p5 = 181
      · by_cases h : p6 ≤ 269
        · exact lower 167 173 181 269 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 167 173 181 271 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap269 hp6 (lt_of_not_ge h))
      have gt181 := lt_of_le_of_ne le181 (Ne.symm eq5)
      have le191 := gap181 hp5 gt181
      by_cases eq5 : p5 = 191
      · by_cases h : p6 ≤ 241
        · exact lower 167 173 191 241 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 167 173 191 251 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap241 hp6 (lt_of_not_ge h))
      have gt191 := lt_of_le_of_ne le191 (Ne.symm eq5)
      have le193 := gap191 hp5 gt191
      by_cases eq5 : p5 = 193
      · by_cases h : p6 ≤ 241
        · exact lower 167 173 193 241 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 167 173 193 251 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap241 hp6 (lt_of_not_ge h))
      have gt193 := lt_of_le_of_ne le193 (Ne.symm eq5)
      have le197 := gap193 hp5 gt193
      by_cases eq5 : p5 = 197
      · by_cases h : p6 ≤ 239
        · exact lower 167 173 197 239 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 167 173 197 241 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap239 hp6 (lt_of_not_ge h))
      have gt197 := lt_of_le_of_ne le197 (Ne.symm eq5)
      have le199 := gap197 hp5 gt197
      have eq5 : p5 = 199 := le_antisymm (le_of_not_gt fun h => cut5 (gap199 hp5 h)) le199
      by_cases h : p6 ≤ 233
      · exact lower 167 173 199 233 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.le eq4.le eq5.le h
      · exact upper 167 173 199 239 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.ge eq4.ge eq5.ge (gap233 hp6 (lt_of_not_ge h))
    have gt173 := lt_of_le_of_ne le173 (Ne.symm eq4)
    have le179 := gap173 hp4 gt173
    by_cases eq4 : p4 = 179
    · by_cases cut5 : 211 ≤ p5
      · have cut6 := gap211 hp6 (lt_of_le_of_lt cut5 h56)
        exact upper 167 179 211 223 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.ge eq4.ge cut5 cut6
      have le181 := gap179 hp5 (lt_of_eq_of_lt eq4.symm h45)
      by_cases eq5 : p5 = 181
      · by_cases h : p6 ≤ 251
        · exact lower 167 179 181 251 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 167 179 181 257 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap251 hp6 (lt_of_not_ge h))
      have gt181 := lt_of_le_of_ne le181 (Ne.symm eq5)
      have le191 := gap181 hp5 gt181
      by_cases eq5 : p5 = 191
      · by_cases h : p6 ≤ 233
        · exact lower 167 179 191 233 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 167 179 191 239 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap233 hp6 (lt_of_not_ge h))
      have gt191 := lt_of_le_of_ne le191 (Ne.symm eq5)
      have le193 := gap191 hp5 gt191
      by_cases eq5 : p5 = 193
      · by_cases h : p6 ≤ 233
        · exact lower 167 179 193 233 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 167 179 193 239 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap233 hp6 (lt_of_not_ge h))
      have gt193 := lt_of_le_of_ne le193 (Ne.symm eq5)
      have le197 := gap193 hp5 gt193
      by_cases eq5 : p5 = 197
      · by_cases h : p6 ≤ 229
        · exact lower 167 179 197 229 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 167 179 197 233 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap229 hp6 (lt_of_not_ge h))
      have gt197 := lt_of_le_of_ne le197 (Ne.symm eq5)
      have le199 := gap197 hp5 gt197
      have eq5 : p5 = 199 := le_antisymm (le_of_not_gt fun h => cut5 (gap199 hp5 h)) le199
      by_cases h : p6 ≤ 227
      · exact lower 167 179 199 227 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.le eq4.le eq5.le h
      · exact upper 167 179 199 229 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.ge eq4.ge eq5.ge (gap227 hp6 (lt_of_not_ge h))
    have gt179 := lt_of_le_of_ne le179 (Ne.symm eq4)
    have le181 := gap179 hp4 gt179
    by_cases eq4 : p4 = 181
    · by_cases cut5 : 211 ≤ p5
      · have cut6 := gap211 hp6 (lt_of_le_of_lt cut5 h56)
        exact upper 167 181 211 223 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.ge eq4.ge cut5 cut6
      have le191 := gap181 hp5 (lt_of_eq_of_lt eq4.symm h45)
      by_cases eq5 : p5 = 191
      · by_cases h : p6 ≤ 233
        · exact lower 167 181 191 233 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 167 181 191 239 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap233 hp6 (lt_of_not_ge h))
      have gt191 := lt_of_le_of_ne le191 (Ne.symm eq5)
      have le193 := gap191 hp5 gt191
      by_cases eq5 : p5 = 193
      · by_cases h : p6 ≤ 229
        · exact lower 167 181 193 229 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 167 181 193 233 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap229 hp6 (lt_of_not_ge h))
      have gt193 := lt_of_le_of_ne le193 (Ne.symm eq5)
      have le197 := gap193 hp5 gt193
      by_cases eq5 : p5 = 197
      · by_cases h : p6 ≤ 223
        · exact lower 167 181 197 223 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 167 181 197 227 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap223 hp6 (lt_of_not_ge h))
      have gt197 := lt_of_le_of_ne le197 (Ne.symm eq5)
      have le199 := gap197 hp5 gt197
      have eq5 : p5 = 199 := le_antisymm (le_of_not_gt fun h => cut5 (gap199 hp5 h)) le199
      by_cases h : p6 ≤ 223
      · exact lower 167 181 199 223 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.le eq4.le eq5.le h
      · exact upper 167 181 199 227 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.ge eq4.ge eq5.ge (gap223 hp6 (lt_of_not_ge h))
    have gt181 := lt_of_le_of_ne le181 (Ne.symm eq4)
    have le191 := gap181 hp4 gt181
    by_cases eq4 : p4 = 191
    · by_cases cut5 : 199 ≤ p5
      · have cut6 := gap199 hp6 (lt_of_le_of_lt cut5 h56)
        exact upper 167 191 199 211 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.ge eq4.ge cut5 cut6
      have le193 := gap191 hp5 (lt_of_eq_of_lt eq4.symm h45)
      by_cases eq5 : p5 = 193
      · by_cases h : p6 ≤ 211
        · exact lower 167 191 193 211 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 167 191 193 223 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap211 hp6 (lt_of_not_ge h))
      have gt193 := lt_of_le_of_ne le193 (Ne.symm eq5)
      have le197 := gap193 hp5 gt193
      have eq5 : p5 = 197 := le_antisymm (le_of_not_gt fun h => cut5 (gap197 hp5 h)) le197
      by_cases h : p6 ≤ 211
      · exact lower 167 191 197 211 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.le eq4.le eq5.le h
      · exact upper 167 191 197 223 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.ge eq4.ge eq5.ge (gap211 hp6 (lt_of_not_ge h))
    have gt191 := lt_of_le_of_ne le191 (Ne.symm eq4)
    have le193 := gap191 hp4 gt191
    have eq4 : p4 = 193 := le_antisymm (le_of_not_gt fun h => cut4 (gap193 hp4 h)) le193
    by_cases cut5 : 199 ≤ p5
    · have cut6 := gap199 hp6 (lt_of_le_of_lt cut5 h56)
      exact upper 167 193 199 211 (by decide) (by decide) (by decide) (by decide) (by decide)
        eq3.ge eq4.ge cut5 cut6
    have le197 := gap193 hp5 (lt_of_eq_of_lt eq4.symm h45)
    have eq5 : p5 = 197 := le_antisymm (le_of_not_gt fun h => cut5 (gap197 hp5 h)) le197
    by_cases h : p6 ≤ 199
    · exact lower 167 193 197 199 (by decide) (by decide) (by decide) (by decide) (by decide)
        eq3.le eq4.le eq5.le h
    · exact upper 167 193 197 211 (by decide) (by decide) (by decide) (by decide) (by decide)
        eq3.ge eq4.ge eq5.ge (gap199 hp6 (lt_of_not_ge h))
  have gt167 := lt_of_le_of_ne le167 (Ne.symm eq3)
  have le173 := gap167 hp3 gt167
  by_cases eq3 : p3 = 173
  · by_cases cut4 : 197 ≤ p4
    · have cut5 := gap197 hp5 (lt_of_le_of_lt cut4 h45)
      have cut6 := gap199 hp6 (lt_of_le_of_lt cut5 h56)
      exact upper 173 197 199 211 (by decide) (by decide) (by decide) (by decide) (by decide)
        eq3.ge cut4 cut5 cut6
    have le179 := gap173 hp4 (lt_of_eq_of_lt eq3.symm h34)
    by_cases eq4 : p4 = 179
    · by_cases cut5 : 211 ≤ p5
      · have cut6 := gap211 hp6 (lt_of_le_of_lt cut5 h56)
        exact upper 173 179 211 223 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.ge eq4.ge cut5 cut6
      have le181 := gap179 hp5 (lt_of_eq_of_lt eq4.symm h45)
      by_cases eq5 : p5 = 181
      · by_cases h : p6 ≤ 241
        · exact lower 173 179 181 241 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 173 179 181 251 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap241 hp6 (lt_of_not_ge h))
      have gt181 := lt_of_le_of_ne le181 (Ne.symm eq5)
      have le191 := gap181 hp5 gt181
      by_cases eq5 : p5 = 191
      · by_cases h : p6 ≤ 227
        · exact lower 173 179 191 227 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 173 179 191 229 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap227 hp6 (lt_of_not_ge h))
      have gt191 := lt_of_le_of_ne le191 (Ne.symm eq5)
      have le193 := gap191 hp5 gt191
      by_cases eq5 : p5 = 193
      · by_cases h : p6 ≤ 223
        · exact lower 173 179 193 223 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 173 179 193 227 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap223 hp6 (lt_of_not_ge h))
      have gt193 := lt_of_le_of_ne le193 (Ne.symm eq5)
      have le197 := gap193 hp5 gt193
      by_cases eq5 : p5 = 197
      · by_cases h : p6 ≤ 211
        · exact lower 173 179 197 211 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 173 179 197 223 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap211 hp6 (lt_of_not_ge h))
      have gt197 := lt_of_le_of_ne le197 (Ne.symm eq5)
      have le199 := gap197 hp5 gt197
      have eq5 : p5 = 199 := le_antisymm (le_of_not_gt fun h => cut5 (gap199 hp5 h)) le199
      by_cases h : p6 ≤ 211
      · exact lower 173 179 199 211 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.le eq4.le eq5.le h
      · exact upper 173 179 199 223 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.ge eq4.ge eq5.ge (gap211 hp6 (lt_of_not_ge h))
    have gt179 := lt_of_le_of_ne le179 (Ne.symm eq4)
    have le181 := gap179 hp4 gt179
    by_cases eq4 : p4 = 181
    · by_cases cut5 : 211 ≤ p5
      · have cut6 := gap211 hp6 (lt_of_le_of_lt cut5 h56)
        exact upper 173 181 211 223 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.ge eq4.ge cut5 cut6
      have le191 := gap181 hp5 (lt_of_eq_of_lt eq4.symm h45)
      by_cases eq5 : p5 = 191
      · by_cases h : p6 ≤ 223
        · exact lower 173 181 191 223 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 173 181 191 227 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap223 hp6 (lt_of_not_ge h))
      have gt191 := lt_of_le_of_ne le191 (Ne.symm eq5)
      have le193 := gap191 hp5 gt191
      by_cases eq5 : p5 = 193
      · by_cases h : p6 ≤ 211
        · exact lower 173 181 193 211 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 173 181 193 223 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap211 hp6 (lt_of_not_ge h))
      have gt193 := lt_of_le_of_ne le193 (Ne.symm eq5)
      have le197 := gap193 hp5 gt193
      by_cases eq5 : p5 = 197
      · by_cases h : p6 ≤ 211
        · exact lower 173 181 197 211 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 173 181 197 223 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap211 hp6 (lt_of_not_ge h))
      have gt197 := lt_of_le_of_ne le197 (Ne.symm eq5)
      have le199 := gap197 hp5 gt197
      have eq5 : p5 = 199 := le_antisymm (le_of_not_gt fun h => cut5 (gap199 hp5 h)) le199
      by_cases h : p6 ≤ 211
      · exact lower 173 181 199 211 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.le eq4.le eq5.le h
      · exact upper 173 181 199 223 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.ge eq4.ge eq5.ge (gap211 hp6 (lt_of_not_ge h))
    have gt181 := lt_of_le_of_ne le181 (Ne.symm eq4)
    have le191 := gap181 hp4 gt181
    by_cases eq4 : p4 = 191
    · by_cases cut5 : 199 ≤ p5
      · have cut6 := gap199 hp6 (lt_of_le_of_lt cut5 h56)
        exact upper 173 191 199 211 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.ge eq4.ge cut5 cut6
      have le193 := gap191 hp5 (lt_of_eq_of_lt eq4.symm h45)
      by_cases eq5 : p5 = 193
      · by_cases h : p6 ≤ 199
        · exact lower 173 191 193 199 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 173 191 193 211 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap199 hp6 (lt_of_not_ge h))
      have gt193 := lt_of_le_of_ne le193 (Ne.symm eq5)
      have le197 := gap193 hp5 gt193
      have eq5 : p5 = 197 := le_antisymm (le_of_not_gt fun h => cut5 (gap197 hp5 h)) le197
      by_cases h : p6 ≤ 199
      · exact lower 173 191 197 199 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.le eq4.le eq5.le h
      · exact upper 173 191 197 211 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.ge eq4.ge eq5.ge (gap199 hp6 (lt_of_not_ge h))
    have gt191 := lt_of_le_of_ne le191 (Ne.symm eq4)
    have le193 := gap191 hp4 gt191
    have eq4 : p4 = 193 := le_antisymm (le_of_not_gt fun h => cut4 (gap193 hp4 h)) le193
    by_cases cut5 : 199 ≤ p5
    · have cut6 := gap199 hp6 (lt_of_le_of_lt cut5 h56)
      exact upper 173 193 199 211 (by decide) (by decide) (by decide) (by decide) (by decide)
        eq3.ge eq4.ge cut5 cut6
    have le197 := gap193 hp5 (lt_of_eq_of_lt eq4.symm h45)
    have eq5 : p5 = 197 := le_antisymm (le_of_not_gt fun h => cut5 (gap197 hp5 h)) le197
    by_cases h : p6 ≤ 199
    · exact lower 173 193 197 199 (by decide) (by decide) (by decide) (by decide) (by decide)
        eq3.le eq4.le eq5.le h
    · exact upper 173 193 197 211 (by decide) (by decide) (by decide) (by decide) (by decide)
        eq3.ge eq4.ge eq5.ge (gap199 hp6 (lt_of_not_ge h))
  have gt173 := lt_of_le_of_ne le173 (Ne.symm eq3)
  have le179 := gap173 hp3 gt173
  by_cases eq3 : p3 = 179
  · by_cases cut4 : 193 ≤ p4
    · have cut5 := gap193 hp5 (lt_of_le_of_lt cut4 h45)
      have cut6 := gap197 hp6 (lt_of_le_of_lt cut5 h56)
      exact upper 179 193 197 199 (by decide) (by decide) (by decide) (by decide) (by decide)
        eq3.ge cut4 cut5 cut6
    have le181 := gap179 hp4 (lt_of_eq_of_lt eq3.symm h34)
    by_cases eq4 : p4 = 181
    · by_cases cut5 : 199 ≤ p5
      · have cut6 := gap199 hp6 (lt_of_le_of_lt cut5 h56)
        exact upper 179 181 199 211 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.ge eq4.ge cut5 cut6
      have le191 := gap181 hp5 (lt_of_eq_of_lt eq4.symm h45)
      by_cases eq5 : p5 = 191
      · by_cases h : p6 ≤ 211
        · exact lower 179 181 191 211 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 179 181 191 223 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap211 hp6 (lt_of_not_ge h))
      have gt191 := lt_of_le_of_ne le191 (Ne.symm eq5)
      have le193 := gap191 hp5 gt191
      by_cases eq5 : p5 = 193
      · by_cases h : p6 ≤ 211
        · exact lower 179 181 193 211 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.le eq4.le eq5.le h
        · exact upper 179 181 193 223 (by decide) (by decide) (by decide) (by decide) (by decide)
            eq3.ge eq4.ge eq5.ge (gap211 hp6 (lt_of_not_ge h))
      have gt193 := lt_of_le_of_ne le193 (Ne.symm eq5)
      have le197 := gap193 hp5 gt193
      have eq5 : p5 = 197 := le_antisymm (le_of_not_gt fun h => cut5 (gap197 hp5 h)) le197
      by_cases h : p6 ≤ 199
      · exact lower 179 181 197 199 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.le eq4.le eq5.le h
      · exact upper 179 181 197 211 (by decide) (by decide) (by decide) (by decide) (by decide)
          eq3.ge eq4.ge eq5.ge (gap199 hp6 (lt_of_not_ge h))
    have gt181 := lt_of_le_of_ne le181 (Ne.symm eq4)
    have le191 := gap181 hp4 gt181
    have eq4 : p4 = 191 := le_antisymm (le_of_not_gt fun h => cut4 (gap191 hp4 h)) le191
    by_cases cut5 : 197 ≤ p5
    · have cut6 := gap197 hp6 (lt_of_le_of_lt cut5 h56)
      exact upper 179 191 197 199 (by decide) (by decide) (by decide) (by decide) (by decide)
        eq3.ge eq4.ge cut5 cut6
    have le193 := gap191 hp5 (lt_of_eq_of_lt eq4.symm h45)
    have eq5 : p5 = 193 := le_antisymm (le_of_not_gt fun h => cut5 (gap193 hp5 h)) le193
    by_cases h : p6 ≤ 199
    · exact lower 179 191 193 199 (by decide) (by decide) (by decide) (by decide) (by decide)
        eq3.le eq4.le eq5.le h
    · exact upper 179 191 193 211 (by decide) (by decide) (by decide) (by decide) (by decide)
        eq3.ge eq4.ge eq5.ge (gap199 hp6 (lt_of_not_ge h))
  have gt179 := lt_of_le_of_ne le179 (Ne.symm eq3)
  have le181 := gap179 hp3 gt179
  have eq3 : p3 = 181 := le_antisymm (le_of_not_gt fun h => cut3 (gap181 hp3 h)) le181
  by_cases cut4 : 193 ≤ p4
  · have cut5 := gap193 hp5 (lt_of_le_of_lt cut4 h45)
    have cut6 := gap197 hp6 (lt_of_le_of_lt cut5 h56)
    exact upper 181 193 197 199 (by decide) (by decide) (by decide) (by decide) (by decide)
      eq3.ge cut4 cut5 cut6
  have le191 := gap181 hp4 (lt_of_eq_of_lt eq3.symm h34)
  have eq4 : p4 = 191 := le_antisymm (le_of_not_gt fun h => cut4 (gap191 hp4 h)) le191
  by_cases cut5 : 197 ≤ p5
  · have cut6 := gap197 hp6 (lt_of_le_of_lt cut5 h56)
    exact upper 181 191 197 199 (by decide) (by decide) (by decide) (by decide) (by decide)
      eq3.ge eq4.ge cut5 cut6
  have le193 := gap191 hp5 (lt_of_eq_of_lt eq4.symm h45)
  have eq5 : p5 = 193 := le_antisymm (le_of_not_gt fun h => cut5 (gap193 hp5 h)) le193
  by_cases h : p6 ≤ 197
  · exact lower 181 191 193 197 (by decide) (by decide) (by decide) (by decide) (by decide)
      eq3.le eq4.le eq5.le h
  · exact upper 181 191 193 199 (by decide) (by decide) (by decide) (by decide) (by decide)
      eq3.ge eq4.ge eq5.ge (gap197 hp6 (lt_of_not_ge h))
