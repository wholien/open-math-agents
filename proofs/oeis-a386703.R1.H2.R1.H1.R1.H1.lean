import OMAReductions.R_oeis_a386703_R1_H2_R1_H1_R1

-- Credit: @wholien. Adapted the Newton inversion checker from @cenyejinxi.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/338434
-- Credit: connoranderson for the integral partition convolutions and the
-- carry and row lemmas from oeis-a386703.R1.H3.R1 (commit cf01bc1bb460).
-- Here the packed coefficients are computed by Newton inversion in Lean.

namespace A386
open PowerSeries PowerSeries.WithPiTopology Finset OMA.S_oeis_a386703
theorem prod_eq_one :
    (PowerSeries.mk fun n => (p n : ℤ)) * pentagonalSeries ℤ = 1 := by
  have h1 : (PowerSeries.mk fun n => (p n : ℤ)) =
      ∏' i, ∑' j : ℕ, (X ^ ((i + 1) * j) : ℤ⟦X⟧) := by
    have := Nat.Partition.powerSeriesMk_card_restricted_eq_tprod ℤ (fun _ => True)
    simpa [Nat.Partition.restricted, p] using this
  have hm : Multipliable (fun i : ℕ => ∑' j : ℕ, (X ^ ((i + 1) * j) : ℤ⟦X⟧)) := by
    simpa using Nat.Partition.multipliable_powerSeriesMk_card_restricted ℤ (fun _ => True)
  rw [← tprod_one_sub_X_pow, h1, ← hm.tprod_mul (multipliable_one_sub_X_pow _)]
  have h2 : ∀ i : ℕ, (∑' j : ℕ, (X ^ ((i + 1) * j) : ℤ⟦X⟧)) * (1 - X ^ (i + 1)) = 1 := by
    intro i
    have := tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (R := ℤ)
      (f := (X ^ (i+1) : ℤ⟦X⟧)) (by simp)
    simpa [pow_mul] using this
  simp_rw [h2]
  exact tprod_one


theorem expanded_product :
    (PowerSeries.mk fun n => (q n : ℤ)) * pentagonalSeries ℤ =
      (pentagonalSeries ℤ).expand 2 (by decide) := by
  let e := PowerSeries.expand (R := ℤ) 2 (by decide)
  have cont : Continuous e := by
    rw [continuous_iff_continuousAt]
    intro x
    apply (tendsto_iff_coeff_tendsto ℤ _ _ _).mpr
    intro d
    change Filter.Tendsto (fun z : ℤ⟦X⟧ => (z.expand 2 (by decide)).coeff d) _
      (nhds ((x.expand 2 (by decide)).coeff d))
    simp only [PowerSeries.coeff_expand]
    split
    · exact (continuous_coeff ℤ _).continuousAt
    · exact tendsto_const_nhds
  have hp := Nat.Partition.hasProd_powerSeriesMk_card_countRestricted ℤ (m := 2) (by decide)
  simp_rw [Nat.Partition.countRestricted_two] at hp
  have he := hasProd_one_sub_X_pow ℤ
  have prod := hp.mul he
  have exp := he.map e.toMonoidHom cont
  apply prod.unique
  apply exp.congr_fun
  intro i
  change (∑ j ∈ range 2, (X : ℤ⟦X⟧)^((i+1)*j)) * (1-X^(i+1)) =
    e (1 - X^(i+1))
  simp only [sum_range_succ,sum_range_zero,zero_add,mul_zero,pow_zero,mul_one,
    e,map_sub,map_one,map_pow,expand_X]
  ring


def T : List (ℕ × ℤ) :=
  ((List.range 29).map fun i => (i : ℤ) - 14).map fun k => (pentagonal k, (Int.negOnePow k : ℤ))

def row (f : ℕ → ℤ) (n : ℕ) : ℤ := (T.map fun z => if z.1 ≤ n then z.2 * f (n - z.1) else 0).sum

def S (R : List (ℕ × ℤ)) (n : ℕ) : ℤ := (R.map fun z => if z.1 = n then z.2 else 0).sum

def D : List (ℕ × ℤ) := T.map fun z => (2 * z.1, -z.2)

lemma pent_bound {k : ℤ} {n : ℕ} (hk : pentagonal k ≤ n) (hn : n ≤ 307) :
    k ∈ Finset.Icc (-14 : ℤ) 14 := by
  have h : (pentagonal k : ℤ) ≤ 307 := by exact_mod_cast hk.trans hn
  have eq := two_mul_natCast_pentagonal k
  apply Finset.mem_Icc.mpr
  constructor <;> by_contra! bad
  · nlinarith [sq_nonneg (k+14)]
  · nlinarith [sq_nonneg (k-14)]

lemma sparse (f : ℕ → ℤ) (n : ℕ) (hn : n ≤ 307) :
    coeff n (pentagonalSeries ℤ * mk f) = row f n := by
  rw [coeff_mul, show row f n = ∑ k ∈ Icc (-14 : ℤ) 14,
    if pentagonal k ≤ n then (Int.negOnePow k : ℤ) * f (n - pentagonal k) else 0 from rfl, ← sum_filter]
  symm
  apply sum_of_injOn (fun k => (pentagonal k, n - pentagonal k))
  · intro a _ b _ h
    exact pentagonal_injective (congrArg Prod.fst h)
  · intro k hk
    simp at hk ⊢
    omega
  · rintro ⟨i, j⟩ hij hne
    refine mul_eq_zero_of_left (coeff_pentagonalSeries_eq_zero ℤ ?_) _
    rintro ⟨k, rfl⟩
    rw [HasAntidiagonal.mem_antidiagonal] at hij
    exact hne ⟨k, mem_filter.2 ⟨pent_bound (by omega) hn, by omega⟩, Prod.ext rfl (by dsimp; omega)⟩
  · intro k _
    simp only [coeff_pentagonalSeries_pentagonal, coeff_mk, Int.cast_id]

lemma uniq (f g : ℕ → ℤ) (n : ℕ) (hn : n ≤ 307)
    (h : ∀ n ≤ 307, row f n = coeff n (pentagonalSeries ℤ * mk g)) : f n = g n := by
  have e (F : ℕ → ℤ) : mk F = mk (fun n => (p n : ℤ)) * (pentagonalSeries ℤ * mk F) := by
    rw [← mul_assoc, prod_eq_one, one_mul]
  rw [← coeff_mk n f, ← coeff_mk n g, e f, e g, coeff_mul, coeff_mul]
  exact sum_congr rfl fun x hx => by
    rw [sparse f x.2 ((HasAntidiagonal.antidiagonal.snd_le hx).trans hn),
      h x.2 ((HasAntidiagonal.antidiagonal.snd_le hx).trans hn)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma from_table (u v : ℕ → ℤ) (hu : ∀ n ≤ 307, row u n + S [(0,-1)] n = 0)
    (hv : ∀ n ≤ 307, row v n + S D n = 0) (n : ℕ) (hn : n ≤ 307) : u n = p n ∧ v n = q n := by
  have K : ∀ n ≤ 307, S D n = -(if 2 ∣ n then row (fun i => if i = 0 then 1 else 0) (n/2) else 0) := by
    decide +kernel
  constructor
  · refine uniq u (fun n => (p n : ℤ)) n hn fun n hn => ?_
    rw [mul_comm, prod_eq_one, coeff_one, eq_neg_of_add_eq_zero_left (hu n hn)]
    rcases n with _ | n <;> simp [S]
  · refine uniq v (fun n => (q n : ℤ)) n hn fun n hn => ?_
    rw [mul_comm, expanded_product, coeff_expand, ← mul_one (pentagonalSeries ℤ),
      ← show mk (fun i => if i = 0 then (1:ℤ) else 0) = 1 by ext; simp [coeff_one],
      sparse _ (n/2) (by omega)]
    rw [eq_neg_of_add_eq_zero_left (hv n hn), K n hn, neg_neg]

lemma shift_digit (x B d n : ℕ) (hb : 0<B) :
    x*B^d / B^n % B = if d≤n then x/B^(n-d) % B else 0 := by
  split
  next h =>
    rw [show B^n=B^(n-d)*B^d by rw [←pow_add]; congr 1; omega,
      Nat.mul_div_mul_right x _ (Nat.pow_pos hb)]
  next h =>
    obtain ⟨l,rfl⟩ : ∃ l, d=n+1+l := ⟨d-(n+1),by omega⟩
    rw [show B^(n+1+l)=B^(l+1)*B^n by rw [←pow_add]; congr 1; omega,
      ←Nat.mul_assoc,Nat.mul_div_cancel _ (Nat.pow_pos hb),pow_succ,←Nat.mul_assoc,
      Nat.mul_mod_left]

lemma mono (B i n : ℕ) (hb : 1 < B) : B^i / B^n % B = if i = n then 1 else 0 := by
  rcases lt_trichotomy i n with lt | rfl | gt
  · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right hb lt),Nat.zero_mod,if_neg lt.ne]
  · rw [Nat.div_self (Nat.pow_pos (by omega)),Nat.mod_eq_of_lt hb,if_pos rfl]
  · obtain ⟨j,eq⟩ : ∃ j, i = j+1+n := ⟨i-(n+1),by omega⟩
    rw [if_neg gt.ne',eq,pow_add,Nat.mul_div_cancel _ (Nat.pow_pos (by omega)),pow_succ,Nat.mul_mod_left]

theorem packed_zeros (L : List (ℕ × ℤ)) (B N : ℕ) (hb : 0 < B)
    (div : (B : ℤ)^(N+1) ∣ (L.map (fun z => z.2 * (z.1 : ℤ))).sum)
    (bound : ∀ i ≤ N, |(L.map (fun z => z.2 * ((z.1 / B^i % B : ℕ) : ℤ))).sum| < (B : ℤ)) :
    ∀ i ≤ N, (L.map (fun z => z.2 * ((z.1 / B^i % B : ℕ) : ℤ))).sum = 0 := by
  let value (T : List (ℕ × ℤ)) := (T.map (fun z => z.2 * (z.1 : ℤ))).sum
  let digit (i : ℕ) (T : List (ℕ × ℤ)) :=
    (T.map (fun z => z.2 * ((z.1 / B^i % B : ℕ) : ℤ))).sum
  let lower (T : List (ℕ × ℤ)) := T.map (fun z => (z.1 / B, z.2))
  have split (T : List (ℕ × ℤ)) : value T = digit 0 T + B * value (lower T) := by
    induction T with
    | nil => simp [value, digit, lower]
    | cons z T ih =>
      have part : (z.1 : ℤ) = (z.1 % B : ℕ) + (B : ℤ)*(z.1 / B : ℕ) := by
        exact_mod_cast (Nat.mod_add_div z.1 B).symm
      change z.2 * (z.1 : ℤ) + value T =
        (z.2 * ((z.1 / B^0 % B : ℕ) : ℤ) + digit 0 T) +
        B * (z.2 * ((z.1 / B : ℕ) : ℤ) + value (lower T))
      simp only [pow_zero, Nat.div_one, ih]
      linear_combination z.2 * part
  have shifted (T : List (ℕ × ℤ)) (i : ℕ) : digit i (lower T) = digit (i+1) T := by
    simp only [digit, lower, List.map_map, Function.comp_def, Nat.div_div_eq_div_mul, pow_succ']
  have strip {T : List (ℕ × ℤ)} {m : ℕ} (h : (B : ℤ)^(m+1) ∣ value T)
      (small : |digit 0 T| < (B : ℤ)) : digit 0 T = 0 ∧ (B : ℤ)^m ∣ value (lower T) := by
    obtain ⟨t, ht⟩ := h
    have d : (B : ℤ) ∣ digit 0 T := by
      refine ⟨(B : ℤ)^m*t - value (lower T), ?_⟩
      rw [pow_succ'] at ht
      linear_combination ht - split T
    have zero : digit 0 T = 0 := by
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d
      rw [← Int.ofNat_lt, Int.natCast_natAbs, Int.natCast_natAbs, abs_of_nonneg (by positivity : (0:ℤ) ≤ B)]
      exact small
    refine ⟨zero, t, ?_⟩
    apply mul_left_cancel₀ (show (B : ℤ) ≠ 0 by exact_mod_cast hb.ne')
    rw [pow_succ'] at ht
    rw [split T, zero, zero_add] at ht
    linear_combination ht
  change (B : ℤ)^(N+1) ∣ value L at div
  change ∀ i ≤ N, |digit i L| < (B : ℤ) at bound
  change ∀ i ≤ N, digit i L = 0
  induction N generalizing L with
  | zero =>
    intro i hi
    obtain rfl : i = 0 := by omega
    exact (strip div (bound 0 (by omega))).1
  | succ N ih =>
    obtain ⟨zero, rest⟩ := strip div (bound 0 (by omega))
    intro i hi
    cases i with
    | zero => exact zero
    | succ i =>
      rw [← shifted]
      exact ih (lower L) rest (fun j hj => by rw [shifted]; exact bound _ (by omega)) _ (by omega)
lemma sum_magnitude (L : List (ℕ × ℤ)) (B i m : ℕ)
    (h : ∀ z ∈ L, z.1 / B^i % B ≤ m ∧ |z.2| ≤ 1) :
    |(L.map (fun z => z.2 * ((z.1 / B^i % B : ℕ) : ℤ))).sum| ≤ (L.length : ℤ)*m := by
  induction L with
  | nil => simp
  | cons z zs ih =>
    obtain ⟨hz,hw⟩ := h z (by simp)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg (by positivity : (0 : ℤ) ≤ (z.1 / B^i % B : ℕ))]
    have hz' : ((z.1 / B^i % B : ℕ) : ℤ) ≤ m := by exact_mod_cast hz
    nlinarith [mul_le_mul_of_nonneg_right hw (by positivity : (0 : ℤ) ≤ (z.1 / B^i % B : ℕ))]

lemma packed_rows (R : List (ℕ × ℤ)) (B X m : ℕ) (hb : 1 < B) (hm : 0 < m)
    (size : (T.length + R.length) * m < B) (hR : ∀ z ∈ T ++ R, |z.2| ≤ 1)
    (caps : ∀ i ≤ 307, X / B^i % B ≤ m)
    (div : (B:ℤ)^(307+1) ∣ (((T.map fun z => (X*B^z.1, z.2)) ++ R.map fun z => (B^z.1, z.2)).map
      fun z => z.2*(z.1:ℤ)).sum)
    (n : ℕ) (hn : n ≤ 307) : row (fun i => (X/B^i%B : ℕ)) n + S R n = 0 := by
  have h := packed_zeros _ B 307 (by omega) div (fun i hi => (sum_magnitude _ B i m fun z hz => by
    simp only [List.mem_append, List.mem_map] at hz
    rcases hz with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · refine ⟨?_, hR a (by simp [ha])⟩
      dsimp only
      rw [shift_digit _ _ _ _ (by omega)]
      split
      · exact caps _ (by omega)
      · omega
    · refine ⟨?_, hR a (by simp [ha])⟩
      dsimp only
      rw [mono B _ _ hb]
      split <;> omega).trans_lt (by simp; exact_mod_cast size)) n hn
  simp only [List.map_append, List.sum_append, List.map_map] at h
  convert h using 2
  · unfold row
    congr 1
    apply List.map_congr_left
    intro z _
    simp only [Function.comp, shift_digit _ _ _ _ (by omega : 0 < B)]
    split <;> simp
  · unfold S
    congr 1
    apply List.map_congr_left
    intro z _
    simp only [Function.comp, mono B _ _ hb]
    split <;> simp

def B : ℕ := 2^64

def ev (s : ℕ) : ℤ := (T.map fun z => z.2 * ((B^(s*z.1) : ℕ) : ℤ)).sum

def P (s : ℕ) : ℕ :=
  (ev s * (fun x => x * (2 - ev 1 * x) % ((B^308 : ℕ) : ℤ))^[9] 1 % ((B^308 : ℕ) : ℤ)).toNat

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem verified (n : ℕ) (h8 : 7 < n) (hn : n ≤ 307) : (q n : ℤ) ≠ 0 ∧ ¬(q n : ℤ) ∣ (p n : ℤ) := by
  have t : ∀ n ≤ 307, P 0/B^n%B ≤ 2^56 ∧ P 2/B^n%B ≤ 2^56 ∧
      (7 < n → ((P 2/B^n%B : ℕ) : ℤ) ≠ 0 ∧ ¬((P 2/B^n%B : ℕ) : ℤ) ∣ ((P 0/B^n%B : ℕ) : ℤ)) := by
    decide +kernel
  obtain ⟨h1, h2⟩ := from_table _ _
    (packed_rows [(0,-1)] B (P 0) (2^56) (by decide +kernel) (by decide) (by decide +kernel)
      (by decide +kernel) (fun i hi => (t i hi).1) (by decide +kernel))
    (packed_rows D B (P 2) (2^56) (by decide +kernel) (by decide) (by decide +kernel)
      (by decide +kernel) (fun i hi => (t i hi).2.1) (by decide +kernel)) n hn
  rw [← h1, ← h2]
  exact (t n hn).2.2 h8

end A386

open OMA.S_oeis_a386703

theorem OMA.solution : OMA.R_oeis_a386703_R1_H2_R1_H1_R1.H1 := by
  intro n hn hi residue even
  obtain ⟨hq, hnd⟩ := A386.verified n hn hi
  have hq0 : q n ≠ 0 := by exact_mod_cast hq
  have hp0 : p n ≠ 0 := (Fintype.card_pos (α := Nat.Partition n)).ne'
  have htwo : (q n).factorization 2 ≤ (p n).factorization 2 := by
    have a : ¬ 2 ≤ (q n).factorization 2 := by
      rw [← Nat.prime_two.pow_dvd_iff_le_factorization hq0]
      norm_num
      omega
    have b : 1 ≤ (p n).factorization 2 := by
      rw [← Nat.prime_two.pow_dvd_iff_le_factorization hp0, pow_one]
      exact even_iff_two_dvd.mp even
    omega
  by_contra! h
  apply hnd
  apply Int.natCast_dvd_natCast.mpr
  apply (Nat.factorization_le_iff_dvd hq0 hp0).mp
  intro ℓ
  by_cases hp : ℓ.Prime
  · by_cases he : ℓ = 2
    · exact he.symm ▸ htwo
    · exact h ℓ hp he
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
