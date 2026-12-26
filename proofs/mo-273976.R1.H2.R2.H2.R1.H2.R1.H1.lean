import OMAReductions.R_mo_273976_R1_H2_R2_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy, @wholien
-- Pratt verifier adapted from @bigdegenenergy's
-- proofs/mo-239499.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.lean.
-- Factor candidates from Table 2- of the Cunningham Project:
-- https://homes.cerias.purdue.edu/~ssw/cun/pmain1126a.txt
-- Each product, primality claim and square exclusion is checked below.
namespace Mersenne273976

private def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 1
  | fuel + 1, b, e, m =>
    if e == 0 then 1 % m
    else
      let half := powModFuel fuel b (e / 2) m
      let sq := (half * half) % m
      if e % 2 == 1 then (sq * (b % m)) % m else sq

private theorem powModFuel_zmod (fuel b e m : ℕ) (he : e < 2 ^ fuel) :
    ((powModFuel fuel b e m : ℕ) : ZMod m) = (b : ZMod m) ^ e := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e = 0 := by omega
    subst he0
    simp [powModFuel]
  | succ fuel ih =>
    unfold powModFuel
    by_cases h0 : e = 0
    · subst h0
      simp [ZMod.natCast_mod]
    · have hbeq : (e == 0) = false := beq_false_of_ne h0
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hlt : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      have ih' := ih (e / 2) hlt
      by_cases hodd : e % 2 = 1
      · have hmod1 : (e % 2 == 1) = true := beq_iff_eq.mpr hodd
        simp only [hmod1, ↓reduceIte, ZMod.natCast_mod, Nat.cast_mul, ih']
        rw [← pow_add, ← pow_succ, show e / 2 + e / 2 + 1 = e by omega]
      · have hmod0 : (e % 2 == 1) = false := beq_false_of_ne hodd
        simp only [hmod0, Bool.false_eq_true, ↓reduceIte, ZMod.natCast_mod, Nat.cast_mul, ih']
        rw [← pow_add, show e / 2 + e / 2 = e by omega]

private def powListProd (L : List (ℕ × ℕ)) : ℕ :=
  (L.map (fun x => x.1 ^ x.2)).prod

private theorem prime_mem_powList {q : ℕ} (hq : q.Prime) (L : List (ℕ × ℕ))
    (hL : ∀ x ∈ L, x.1.Prime) (hd : q ∣ powListProd L) : ∃ x ∈ L, q = x.1 := by
  induction L with
  | nil =>
    exact (hq.not_dvd_one hd).elim
  | cons x xs ih =>
    simp only [powListProd, List.map_cons, List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · have hqx : q ∣ x.1 := hq.dvd_of_dvd_pow h
      have hx : x.1.Prime := hL x (by simp)
      exact ⟨x, by simp, (Nat.prime_dvd_prime_iff_eq hq hx).mp hqx⟩
    · obtain ⟨y, hy, hqy⟩ := ih (fun z hz => hL z (by simp [hz])) h
      exact ⟨y, by simp [hy], hqy⟩

private theorem prime_of_pratt (fuel p a : ℕ) (L : List (ℕ × ℕ))
    (hp1 : 1 < p) (hfuel : p - 1 < 2 ^ fuel)
    (hprod : powListProd L = p - 1)
    (hL : ∀ x ∈ L, x.1.Prime)
    (hfermat : powModFuel fuel a (p - 1) p % p = 1)
    (hcheck : L.all (fun x => powModFuel fuel a ((p - 1) / x.1) p % p != 1) = true) :
    p.Prime := by
  apply lucas_primality p (a : ZMod p)
  · rw [← powModFuel_zmod fuel a (p - 1) p hfuel]
    simpa using (ZMod.natCast_eq_natCast_iff _ 1 _).mpr (by rw [Nat.ModEq, hfermat, Nat.mod_eq_of_lt hp1])
  · intro q hq hqdvd
    obtain ⟨x, hx, rfl⟩ := prime_mem_powList hq L hL (hprod ▸ hqdvd)
    rw [List.all_eq_true] at hcheck
    have hne := hcheck x hx
    simp only [bne_iff_ne, ne_eq] at hne
    intro h1
    have hqlt : (p - 1) / x.1 < 2 ^ fuel := lt_of_le_of_lt (Nat.div_le_self _ _) hfuel
    have hz := powModFuel_zmod fuel a ((p - 1) / x.1) p hqlt
    rw [h1] at hz
    have hmodEq := (ZMod.natCast_eq_natCast_iff _ 1 _).mp (by simpa using hz)
    rw [Nat.ModEq, Nat.mod_eq_of_lt hp1] at hmodEq
    exact hne hmodEq


private theorem nextP {p e : ℕ} {xs : List (ℕ × ℕ)} (hp : p.Prime)
    (hx : ∀ x ∈ xs, x.1.Prime) : ∀ x ∈ (p,e) :: xs, x.1.Prime := by
  intro x h
  rcases List.mem_cons.mp h with rfl | h
  · exact hp
  · exact hx x h

private theorem endP : ∀ x ∈ ([] : List (ℕ × ℕ)), x.1.Prime := by simp

private theorem noSquare (n : ℕ) (L : List (ℕ × ℕ))
    (hp : ∀ x ∈ L, x.1.Prime) (he : powListProd L = 2 ^ n - 1)
    (hc : L.all (fun x => decide (¬ x.1 ^ 2 ∣ 2 ^ n - 1)) = true) :
    ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ 2 ^ n - 1 := by
  intro p h hd
  have h' : p ∣ powListProd L := he.symm ▸ dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hd
  obtain ⟨x, hx, rfl⟩ := prime_mem_powList h L hp h'
  exact of_decide_eq_true (List.all_eq_true.mp hc x hx) hd

private theorem p2 : Nat.Prime 2 := by norm_num
private theorem p3 : Nat.Prime 3 := by norm_num
private theorem p5 : Nat.Prime 5 := by norm_num
private theorem p7 : Nat.Prime 7 := by norm_num
private theorem p11 : Nat.Prime 11 := by norm_num
private theorem p13 : Nat.Prime 13 := by norm_num
private theorem p17 : Nat.Prime 17 := by norm_num
private theorem p19 : Nat.Prime 19 := by norm_num
private theorem p23 : Nat.Prime 23 := by norm_num
private theorem p29 : Nat.Prime 29 := by norm_num
private theorem p31 : Nat.Prime 31 := by norm_num
private theorem p37 : Nat.Prime 37 := by norm_num
private theorem p41 : Nat.Prime 41 := by norm_num
private theorem p43 : Nat.Prime 43 := by norm_num
private theorem p47 : Nat.Prime 47 := by norm_num
private theorem p53 : Nat.Prime 53 := by norm_num
private theorem p59 : Nat.Prime 59 := by norm_num
private theorem p61 : Nat.Prime 61 := by norm_num
private theorem p67 : Nat.Prime 67 := by norm_num
private theorem p71 : Nat.Prime 71 := by norm_num
private theorem p73 : Nat.Prime 73 := by norm_num
private theorem p79 : Nat.Prime 79 := by norm_num
private theorem p83 : Nat.Prime 83 := by norm_num
private theorem p89 : Nat.Prime 89 := by norm_num
private theorem p97 : Nat.Prime 97 := by norm_num
private theorem p127 : Nat.Prime 127 :=
  prime_of_pratt 7 _ 3 [(2, 1), (3, 2), (7, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p7 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p8191 : Nat.Prime 8191 :=
  prime_of_pratt 13 _ 17 [(2, 1), (3, 2), (5, 1), (7, 1), (13, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p7 (nextP p13 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p257 : Nat.Prime 257 :=
  prime_of_pratt 9 _ 3 [(2, 8)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (endP)) (by decide +kernel) (by decide +kernel)

private theorem p131071 : Nat.Prime 131071 :=
  prime_of_pratt 17 _ 3 [(2, 1), (3, 1), (5, 1), (17, 1), (257, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p17 (nextP p257 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p524287 : Nat.Prime 524287 :=
  prime_of_pratt 19 _ 3 [(2, 1), (3, 3), (7, 1), (19, 1), (73, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p7 (nextP p19 (nextP p73 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p178481 : Nat.Prime 178481 :=
  prime_of_pratt 18 _ 3 [(2, 4), (5, 1), (23, 1), (97, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p23 (nextP p97 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p233 : Nat.Prime 233 :=
  prime_of_pratt 8 _ 3 [(2, 3), (29, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p29 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p1103 : Nat.Prime 1103 :=
  prime_of_pratt 11 _ 5 [(2, 1), (19, 1), (29, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p19 (nextP p29 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p2089 : Nat.Prime 2089 :=
  prime_of_pratt 12 _ 7 [(2, 3), (3, 2), (29, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p29 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p151 : Nat.Prime 151 :=
  prime_of_pratt 8 _ 6 [(2, 1), (3, 1), (5, 2)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p331 : Nat.Prime 331 :=
  prime_of_pratt 9 _ 3 [(2, 1), (3, 1), (5, 1), (11, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p11 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p2147483647 : Nat.Prime 2147483647 :=
  prime_of_pratt 31 _ 7 [(2, 1), (3, 2), (7, 1), (11, 1), (31, 1), (151, 1), (331, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p7 (nextP p11 (nextP p31 (nextP p151 (nextP p331 (endP)))))))) (by decide +kernel) (by decide +kernel)

private theorem p223 : Nat.Prime 223 :=
  prime_of_pratt 8 _ 3 [(2, 1), (3, 1), (37, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p37 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p167 : Nat.Prime 167 :=
  prime_of_pratt 8 _ 5 [(2, 1), (83, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p83 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p173 : Nat.Prime 173 :=
  prime_of_pratt 8 _ 2 [(2, 2), (43, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p43 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p1039 : Nat.Prime 1039 :=
  prime_of_pratt 11 _ 3 [(2, 1), (3, 1), (173, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p173 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p616318177 : Nat.Prime 616318177 :=
  prime_of_pratt 30 _ 5 [(2, 5), (3, 1), (37, 1), (167, 1), (1039, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p37 (nextP p167 (nextP p1039 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p163 : Nat.Prime 163 :=
  prime_of_pratt 8 _ 2 [(2, 1), (3, 4)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p13367 : Nat.Prime 13367 :=
  prime_of_pratt 14 _ 5 [(2, 1), (41, 1), (163, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p41 (nextP p163 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p8501 : Nat.Prime 8501 :=
  prime_of_pratt 14 _ 7 [(2, 2), (5, 3), (17, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p17 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p164511353 : Nat.Prime 164511353 :=
  prime_of_pratt 28 _ 3 [(2, 3), (41, 1), (59, 1), (8501, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p41 (nextP p59 (nextP p8501 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p431 : Nat.Prime 431 :=
  prime_of_pratt 9 _ 7 [(2, 1), (5, 1), (43, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p43 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p113 : Nat.Prime 113 :=
  prime_of_pratt 7 _ 3 [(2, 4), (7, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p7 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p9719 : Nat.Prime 9719 :=
  prime_of_pratt 14 _ 17 [(2, 1), (43, 1), (113, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p43 (nextP p113 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p2713 : Nat.Prime 2713 :=
  prime_of_pratt 12 _ 5 [(2, 3), (3, 1), (113, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p113 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p2099863 : Nat.Prime 2099863 :=
  prime_of_pratt 22 _ 3 [(2, 1), (3, 2), (43, 1), (2713, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p43 (nextP p2713 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p2351 : Nat.Prime 2351 :=
  prime_of_pratt 12 _ 13 [(2, 1), (5, 2), (47, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p47 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p4513 : Nat.Prime 4513 :=
  prime_of_pratt 13 _ 7 [(2, 5), (3, 1), (47, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p47 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p569 : Nat.Prime 569 :=
  prime_of_pratt 10 _ 3 [(2, 3), (71, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p71 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p13264529 : Nat.Prime 13264529 :=
  prime_of_pratt 24 _ 3 [(2, 4), (31, 1), (47, 1), (569, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p31 (nextP p47 (nextP p569 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p6361 : Nat.Prime 6361 :=
  prime_of_pratt 13 _ 19 [(2, 3), (3, 1), (5, 1), (53, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p53 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p131 : Nat.Prime 131 :=
  prime_of_pratt 8 _ 2 [(2, 1), (5, 1), (13, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p13 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p69431 : Nat.Prime 69431 :=
  prime_of_pratt 17 _ 13 [(2, 1), (5, 1), (53, 1), (131, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p53 (nextP p131 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p20394401 : Nat.Prime 20394401 :=
  prime_of_pratt 25 _ 3 [(2, 5), (5, 2), (13, 1), (37, 1), (53, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p13 (nextP p37 (nextP p53 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p179951 : Nat.Prime 179951 :=
  prime_of_pratt 18 _ 7 [(2, 1), (5, 2), (59, 1), (61, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p59 (nextP p61 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p421 : Nat.Prime 421 :=
  prime_of_pratt 9 _ 2 [(2, 2), (3, 1), (5, 1), (7, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p7 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p617 : Nat.Prime 617 :=
  prime_of_pratt 10 _ 3 [(2, 3), (7, 1), (11, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p7 (nextP p11 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p8060489 : Nat.Prime 8060489 :=
  prime_of_pratt 23 _ 3 [(2, 3), (23, 1), (71, 1), (617, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p23 (nextP p71 (nextP p617 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p3203431780337 : Nat.Prime 3203431780337 :=
  prime_of_pratt 42 _ 3 [(2, 4), (59, 1), (421, 1), (8060489, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p59 (nextP p421 (nextP p8060489 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p1321 : Nat.Prime 1321 :=
  prime_of_pratt 11 _ 13 [(2, 3), (3, 1), (5, 1), (11, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p11 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p2305843009213693951 : Nat.Prime 2305843009213693951 :=
  prime_of_pratt 61 _ 37 [(2, 1), (3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (31, 1), (41, 1), (61, 1), (151, 1), (331, 1), (1321, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p7 (nextP p11 (nextP p13 (nextP p31 (nextP p41 (nextP p61 (nextP p151 (nextP p331 (nextP p1321 (endP))))))))))))) (by decide +kernel) (by decide +kernel)

private theorem p2677 : Nat.Prime 2677 :=
  prime_of_pratt 12 _ 2 [(2, 2), (3, 1), (223, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p223 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p193707721 : Nat.Prime 193707721 :=
  prime_of_pratt 28 _ 59 [(2, 3), (3, 3), (5, 1), (67, 1), (2677, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p67 (nextP p2677 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p2551 : Nat.Prime 2551 :=
  prime_of_pratt 12 _ 6 [(2, 1), (3, 1), (5, 2), (17, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p17 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p1423 : Nat.Prime 1423 :=
  prime_of_pratt 11 _ 3 [(2, 1), (3, 2), (79, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p79 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p8539 : Nat.Prime 8539 :=
  prime_of_pratt 14 _ 2 [(2, 1), (3, 1), (1423, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p1423 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p761838257287 : Nat.Prime 761838257287 :=
  prime_of_pratt 40 _ 3 [(2, 1), (3, 2), (29, 1), (67, 1), (2551, 1), (8539, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p29 (nextP p67 (nextP p2551 (nextP p8539 (endP))))))) (by decide +kernel) (by decide +kernel)

private theorem p1609 : Nat.Prime 1609 :=
  prime_of_pratt 11 _ 7 [(2, 3), (3, 1), (67, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p67 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p228479 : Nat.Prime 228479 :=
  prime_of_pratt 18 _ 11 [(2, 1), (71, 1), (1609, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p71 (nextP p1609 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p4273 : Nat.Prime 4273 :=
  prime_of_pratt 13 _ 5 [(2, 4), (3, 1), (89, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p89 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p17093 : Nat.Prime 17093 :=
  prime_of_pratt 15 _ 2 [(2, 2), (4273, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p4273 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p48544121 : Nat.Prime 48544121 :=
  prime_of_pratt 26 _ 3 [(2, 3), (5, 1), (71, 1), (17093, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p71 (nextP p17093 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p7349 : Nat.Prime 7349 :=
  prime_of_pratt 13 _ 2 [(2, 2), (11, 1), (167, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p11 (nextP p167 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p212885833 : Nat.Prime 212885833 :=
  prime_of_pratt 28 _ 11 [(2, 3), (3, 1), (17, 1), (71, 1), (7349, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p17 (nextP p71 (nextP p7349 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p439 : Nat.Prime 439 :=
  prime_of_pratt 9 _ 15 [(2, 1), (3, 1), (73, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p73 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p787 : Nat.Prime 787 :=
  prime_of_pratt 10 _ 2 [(2, 1), (3, 1), (131, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p131 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p2298041 : Nat.Prime 2298041 :=
  prime_of_pratt 22 _ 13 [(2, 3), (5, 1), (73, 1), (787, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p73 (nextP p787 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p263 : Nat.Prime 263 :=
  prime_of_pratt 9 _ 5 [(2, 1), (131, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p131 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p105465631 : Nat.Prime 105465631 :=
  prime_of_pratt 27 _ 3 [(2, 1), (3, 1), (5, 1), (263, 1), (13367, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p263 (nextP p13367 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p9361973132609 : Nat.Prime 9361973132609 :=
  prime_of_pratt 44 _ 3 [(2, 6), (19, 1), (73, 1), (105465631, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p19 (nextP p73 (nextP p105465631 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p2687 : Nat.Prime 2687 :=
  prime_of_pratt 12 _ 5 [(2, 1), (17, 1), (79, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p17 (nextP p79 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p60889 : Nat.Prime 60889 :=
  prime_of_pratt 16 _ 21 [(2, 3), (3, 1), (43, 1), (59, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p43 (nextP p59 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p202029703 : Nat.Prime 202029703 :=
  prime_of_pratt 28 _ 3 [(2, 1), (3, 1), (7, 1), (79, 1), (60889, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p7 (nextP p79 (nextP p60889 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p821 : Nat.Prime 821 :=
  prime_of_pratt 10 _ 2 [(2, 2), (5, 1), (41, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p41 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p11177 : Nat.Prime 11177 :=
  prime_of_pratt 14 _ 3 [(2, 3), (11, 1), (127, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p11 (nextP p127 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p8583937 : Nat.Prime 8583937 :=
  prime_of_pratt 24 _ 7 [(2, 8), (3, 1), (11177, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p11177 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p1113491139767 : Nat.Prime 1113491139767 :=
  prime_of_pratt 41 _ 5 [(2, 1), (79, 1), (821, 1), (8583937, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p79 (nextP p821 (nextP p8583937 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p191 : Nat.Prime 191 :=
  prime_of_pratt 8 _ 19 [(2, 1), (5, 1), (19, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p19 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p383 : Nat.Prime 383 :=
  prime_of_pratt 9 _ 5 [(2, 1), (191, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p191 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p4049 : Nat.Prime 4049 :=
  prime_of_pratt 12 _ 3 [(2, 4), (11, 1), (23, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p11 (nextP p23 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p379 : Nat.Prime 379 :=
  prime_of_pratt 9 _ 2 [(2, 1), (3, 3), (7, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p7 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p4481 : Nat.Prime 4481 :=
  prime_of_pratt 13 _ 3 [(2, 7), (5, 1), (7, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p7 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p8963 : Nat.Prime 8963 :=
  prime_of_pratt 14 _ 2 [(2, 1), (4481, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p4481 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p19628971 : Nat.Prime 19628971 :=
  prime_of_pratt 25 _ 2 [(2, 1), (3, 1), (5, 1), (73, 1), (8963, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p73 (nextP p8963 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p2812085643403 : Nat.Prime 2812085643403 :=
  prime_of_pratt 42 _ 3 [(2, 1), (3, 3), (7, 1), (379, 1), (19628971, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p7 (nextP p379 (nextP p19628971 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p11248342573613 : Nat.Prime 11248342573613 :=
  prime_of_pratt 44 _ 2 [(2, 2), (2812085643403, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p2812085643403 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p57912614113275649087721 : Nat.Prime 57912614113275649087721 :=
  prime_of_pratt 76 _ 6 [(2, 3), (5, 1), (83, 1), (383, 1), (4049, 1), (11248342573613, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p83 (nextP p383 (nextP p4049 (nextP p11248342573613 (endP))))))) (by decide +kernel) (by decide +kernel)

private theorem p353 : Nat.Prime 353 :=
  prime_of_pratt 9 _ 3 [(2, 5), (11, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p11 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p397 : Nat.Prime 397 :=
  prime_of_pratt 9 _ 5 [(2, 2), (3, 2), (11, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p11 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p683 : Nat.Prime 683 :=
  prime_of_pratt 10 _ 5 [(2, 1), (11, 1), (31, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p11 (nextP p31 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p2113 : Nat.Prime 2113 :=
  prime_of_pratt 12 _ 5 [(2, 6), (3, 1), (11, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p11 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p239 : Nat.Prime 239 :=
  prime_of_pratt 8 _ 7 [(2, 1), (7, 1), (17, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p7 (nextP p17 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p1913 : Nat.Prime 1913 :=
  prime_of_pratt 11 _ 3 [(2, 3), (239, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p239 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p1451 : Nat.Prime 1451 :=
  prime_of_pratt 11 _ 2 [(2, 1), (5, 2), (29, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p29 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p8707 : Nat.Prime 8707 :=
  prime_of_pratt 14 _ 5 [(2, 1), (3, 1), (1451, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p1451 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p2931542417 : Nat.Prime 2931542417 :=
  prime_of_pratt 32 _ 3 [(2, 4), (11, 1), (1913, 1), (8707, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p11 (nextP p1913 (nextP p8707 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p618970019642690137449562111 : Nat.Prime 618970019642690137449562111 :=
  prime_of_pratt 89 _ 3 [(2, 1), (3, 1), (5, 1), (17, 1), (23, 1), (89, 1), (353, 1), (397, 1), (683, 1), (2113, 1), (2931542417, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p17 (nextP p23 (nextP p89 (nextP p353 (nextP p397 (nextP p683 (nextP p2113 (nextP p2931542417 (endP)))))))))))) (by decide +kernel) (by decide +kernel)

private theorem p11447 : Nat.Prime 11447 :=
  prime_of_pratt 14 _ 5 [(2, 1), (59, 1), (97, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p59 (nextP p97 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p1297 : Nat.Prime 1297 :=
  prime_of_pratt 11 _ 10 [(2, 4), (3, 4)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p12959 : Nat.Prime 12959 :=
  prime_of_pratt 14 _ 7 [(2, 1), (11, 1), (19, 1), (31, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p11 (nextP p19 (nextP p31 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p224968241 : Nat.Prime 224968241 :=
  prime_of_pratt 28 _ 6 [(2, 4), (5, 1), (7, 1), (31, 1), (12959, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p7 (nextP p31 (nextP p12959 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p179 : Nat.Prime 179 :=
  prime_of_pratt 8 _ 2 [(2, 1), (89, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p89 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p311 : Nat.Prime 311 :=
  prime_of_pratt 9 _ 17 [(2, 1), (5, 1), (31, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p31 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p3415403 : Nat.Prime 3415403 :=
  prime_of_pratt 22 _ 2 [(2, 1), (17, 2), (19, 1), (311, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p17 (nextP p19 (nextP p311 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p6113571371 : Nat.Prime 6113571371 :=
  prime_of_pratt 33 _ 2 [(2, 1), (5, 1), (179, 1), (3415403, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p179 (nextP p3415403 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p13753593975618284111 : Nat.Prime 13753593975618284111 :=
  prime_of_pratt 64 _ 11 [(2, 1), (5, 1), (224968241, 1), (6113571371, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p224968241 (nextP p6113571371 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p13842607235828485645766393 : Nat.Prime 13842607235828485645766393 :=
  prime_of_pratt 84 _ 3 [(2, 3), (97, 1), (1297, 1), (13753593975618284111, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p97 (nextP p1297 (nextP p13753593975618284111 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p101 : Nat.Prime 101 :=
  prime_of_pratt 7 _ 2 [(2, 2), (5, 2)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p1223 : Nat.Prime 1223 :=
  prime_of_pratt 11 _ 5 [(2, 1), (13, 1), (47, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p13 (nextP p47 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p44029 : Nat.Prime 44029 :=
  prime_of_pratt 16 _ 6 [(2, 2), (3, 2), (1223, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p1223 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p139 : Nat.Prime 139 :=
  prime_of_pratt 8 _ 2 [(2, 1), (3, 1), (23, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p23 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p278557 : Nat.Prime 278557 :=
  prime_of_pratt 19 _ 2 [(2, 2), (3, 1), (139, 1), (167, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p139 (nextP p167 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p7432339208719 : Nat.Prime 7432339208719 :=
  prime_of_pratt 43 _ 3 [(2, 1), (3, 1), (101, 1), (44029, 1), (278557, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p101 (nextP p44029 (nextP p278557 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p283 : Nat.Prime 283 :=
  prime_of_pratt 9 _ 3 [(2, 1), (3, 1), (47, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p47 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p79241 : Nat.Prime 79241 :=
  prime_of_pratt 17 _ 3 [(2, 3), (5, 1), (7, 1), (283, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p7 (nextP p283 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p271 : Nat.Prime 271 :=
  prime_of_pratt 9 _ 6 [(2, 1), (3, 3), (5, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p1627 : Nat.Prime 1627 :=
  prime_of_pratt 11 _ 3 [(2, 1), (3, 1), (271, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p271 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p195241 : Nat.Prime 195241 :=
  prime_of_pratt 18 _ 11 [(2, 3), (3, 1), (5, 1), (1627, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p1627 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p295985357 : Nat.Prime 295985357 :=
  prime_of_pratt 29 _ 2 [(2, 2), (379, 1), (195241, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p379 (nextP p195241 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p341117531003194129 : Nat.Prime 341117531003194129 :=
  prime_of_pratt 59 _ 13 [(2, 4), (3, 2), (101, 1), (79241, 1), (295985357, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p101 (nextP p79241 (nextP p295985357 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p103 : Nat.Prime 103 :=
  prime_of_pratt 7 _ 5 [(2, 1), (3, 1), (17, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p17 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p599 : Nat.Prime 599 :=
  prime_of_pratt 10 _ 7 [(2, 1), (13, 1), (23, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p13 (nextP p23 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p2550183799 : Nat.Prime 2550183799 :=
  prime_of_pratt 32 _ 11 [(2, 1), (3, 1), (83, 2), (103, 1), (599, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p83 (nextP p103 (nextP p599 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p149 : Nat.Prime 149 :=
  prime_of_pratt 8 _ 2 [(2, 2), (37, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p37 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p4657 : Nat.Prime 4657 :=
  prime_of_pratt 13 _ 15 [(2, 4), (3, 1), (97, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p97 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p71429 : Nat.Prime 71429 :=
  prime_of_pratt 17 _ 2 [(2, 2), (7, 1), (2551, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p7 (nextP p2551 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p7451 : Nat.Prime 7451 :=
  prime_of_pratt 13 _ 2 [(2, 1), (5, 2), (149, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p149 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p5409427 : Nat.Prime 5409427 :=
  prime_of_pratt 23 _ 3 [(2, 1), (3, 1), (11, 2), (7451, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p11 (nextP p7451 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p32456563 : Nat.Prime 32456563 :=
  prime_of_pratt 25 _ 3 [(2, 1), (3, 1), (5409427, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5409427 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p3976656429941438590393 : Nat.Prime 3976656429941438590393 :=
  prime_of_pratt 72 _ 5 [(2, 3), (3, 1), (103, 1), (149, 1), (4657, 1), (71429, 1), (32456563, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p103 (nextP p149 (nextP p4657 (nextP p71429 (nextP p32456563 (endP)))))))) (by decide +kernel) (by decide +kernel)

private theorem p107 : Nat.Prime 107 :=
  prime_of_pratt 7 _ 2 [(2, 1), (53, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p53 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p137 : Nat.Prime 137 :=
  prime_of_pratt 8 _ 3 [(2, 3), (17, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p17 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p1097 : Nat.Prime 1097 :=
  prime_of_pratt 11 _ 3 [(2, 3), (137, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p137 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p67254877 : Nat.Prime 67254877 :=
  prime_of_pratt 27 _ 2 [(2, 2), (3, 2), (13, 1), (131, 1), (1097, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p13 (nextP p131 (nextP p1097 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p28059810762433 : Nat.Prime 28059810762433 :=
  prime_of_pratt 45 _ 5 [(2, 6), (3, 1), (41, 1), (53, 1), (67254877, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p41 (nextP p53 (nextP p67254877 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p162259276829213363391578010288127 : Nat.Prime 162259276829213363391578010288127 :=
  prime_of_pratt 107 _ 3 [(2, 1), (3, 1), (107, 1), (6361, 1), (69431, 1), (20394401, 1), (28059810762433, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p107 (nextP p6361 (nextP p69431 (nextP p20394401 (nextP p28059810762433 (endP)))))))) (by decide +kernel) (by decide +kernel)

private theorem p109 : Nat.Prime 109 :=
  prime_of_pratt 7 _ 6 [(2, 2), (3, 3)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p31981 : Nat.Prime 31981 :=
  prime_of_pratt 15 _ 6 [(2, 2), (3, 1), (5, 1), (13, 1), (41, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p13 (nextP p41 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p745988807 : Nat.Prime 745988807 :=
  prime_of_pratt 30 _ 5 [(2, 1), (107, 1), (109, 1), (31981, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p107 (nextP p109 (nextP p31981 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p227 : Nat.Prime 227 :=
  prime_of_pratt 8 _ 2 [(2, 1), (113, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p113 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p13049 : Nat.Prime 13049 :=
  prime_of_pratt 14 _ 3 [(2, 3), (7, 1), (233, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p7 (nextP p233 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p26099 : Nat.Prime 26099 :=
  prime_of_pratt 15 _ 2 [(2, 1), (13049, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p13049 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p521981 : Nat.Prime 521981 :=
  prime_of_pratt 19 _ 2 [(2, 2), (5, 1), (26099, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p26099 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p88736771 : Nat.Prime 88736771 :=
  prime_of_pratt 27 _ 2 [(2, 1), (5, 1), (17, 1), (521981, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p17 (nextP p521981 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p5895671065241 : Nat.Prime 5895671065241 :=
  prime_of_pratt 43 _ 6 [(2, 3), (5, 1), (11, 1), (151, 1), (88736771, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p11 (nextP p151 (nextP p88736771 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p11791342130483 : Nat.Prime 11791342130483 :=
  prime_of_pratt 44 _ 2 [(2, 1), (5895671065241, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5895671065241 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p16910977804748891839 : Nat.Prime 16910977804748891839 :=
  prime_of_pratt 64 _ 3 [(2, 1), (3, 5), (13, 1), (227, 1), (11791342130483, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p13 (nextP p227 (nextP p11791342130483 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p870035986098720987332873 : Nat.Prime 870035986098720987332873 :=
  prime_of_pratt 80 _ 3 [(2, 3), (59, 1), (109, 1), (16910977804748891839, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p59 (nextP p109 (nextP p16910977804748891839 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p3391 : Nat.Prime 3391 :=
  prime_of_pratt 12 _ 3 [(2, 1), (3, 1), (5, 1), (113, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p113 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p23279 : Nat.Prime 23279 :=
  prime_of_pratt 15 _ 7 [(2, 1), (103, 1), (113, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p103 (nextP p113 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p65993 : Nat.Prime 65993 :=
  prime_of_pratt 17 _ 3 [(2, 3), (73, 1), (113, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p73 (nextP p113 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p1868569 : Nat.Prime 1868569 :=
  prime_of_pratt 21 _ 11 [(2, 3), (3, 1), (13, 1), (53, 1), (113, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p13 (nextP p53 (nextP p113 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p181 : Nat.Prime 181 :=
  prime_of_pratt 8 _ 2 [(2, 2), (3, 2), (5, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p6451 : Nat.Prime 6451 :=
  prime_of_pratt 13 _ 3 [(2, 1), (3, 1), (5, 2), (43, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p43 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p838631 : Nat.Prime 838631 :=
  prime_of_pratt 20 _ 31 [(2, 1), (5, 1), (13, 1), (6451, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p13 (nextP p6451 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p122440127 : Nat.Prime 122440127 :=
  prime_of_pratt 27 _ 5 [(2, 1), (73, 1), (838631, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p73 (nextP p838631 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p1066818132868207 : Nat.Prime 1066818132868207 :=
  prime_of_pratt 50 _ 5 [(2, 1), (3, 1), (71, 1), (113, 1), (181, 1), (122440127, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p71 (nextP p113 (nextP p181 (nextP p122440127 (endP))))))) (by decide +kernel) (by decide +kernel)

private theorem p337 : Nat.Prime 337 :=
  prime_of_pratt 9 _ 10 [(2, 4), (3, 1), (7, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p7 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p5419 : Nat.Prime 5419 :=
  prime_of_pratt 13 _ 3 [(2, 1), (3, 2), (7, 1), (43, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p7 (nextP p43 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p1289 : Nat.Prime 1289 :=
  prime_of_pratt 11 _ 6 [(2, 3), (7, 1), (23, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p7 (nextP p23 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p649657 : Nat.Prime 649657 :=
  prime_of_pratt 20 _ 5 [(2, 3), (3, 2), (7, 1), (1289, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p7 (nextP p1289 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p92737 : Nat.Prime 92737 :=
  prime_of_pratt 17 _ 5 [(2, 6), (3, 2), (7, 1), (23, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p7 (nextP p23 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p174763 : Nat.Prime 174763 :=
  prime_of_pratt 18 _ 17 [(2, 1), (3, 2), (7, 1), (19, 1), (73, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p7 (nextP p19 (nextP p73 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p699053 : Nat.Prime 699053 :=
  prime_of_pratt 20 _ 2 [(2, 2), (174763, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p174763 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p77158673929 : Nat.Prime 77158673929 :=
  prime_of_pratt 37 _ 11 [(2, 3), (3, 3), (7, 1), (73, 1), (699053, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p7 (nextP p73 (nextP p699053 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p170141183460469231731687303715884105727 : Nat.Prime 170141183460469231731687303715884105727 :=
  prime_of_pratt 127 _ 43 [(2, 1), (3, 3), (7, 2), (19, 1), (43, 1), (73, 1), (127, 1), (337, 1), (5419, 1), (649657, 1), (92737, 1), (77158673929, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p7 (nextP p19 (nextP p43 (nextP p73 (nextP p127 (nextP p337 (nextP p5419 (nextP p649657 (nextP p92737 (nextP p77158673929 (endP))))))))))))) (by decide +kernel) (by decide +kernel)

private theorem p877 : Nat.Prime 877 :=
  prime_of_pratt 10 _ 2 [(2, 2), (3, 1), (73, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p73 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p12329 : Nat.Prime 12329 :=
  prime_of_pratt 14 _ 3 [(2, 3), (23, 1), (67, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p23 (nextP p67 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p64875199 : Nat.Prime 64875199 :=
  prime_of_pratt 26 _ 3 [(2, 1), (3, 1), (877, 1), (12329, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p877 (nextP p12329 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p5077 : Nat.Prime 5077 :=
  prime_of_pratt 13 _ 2 [(2, 2), (3, 3), (47, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p47 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p1238789 : Nat.Prime 1238789 :=
  prime_of_pratt 21 _ 2 [(2, 2), (61, 1), (5077, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p61 (nextP p5077 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p1777 : Nat.Prime 1777 :=
  prime_of_pratt 11 _ 5 [(2, 4), (3, 1), (37, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p37 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p7109 : Nat.Prime 7109 :=
  prime_of_pratt 13 _ 2 [(2, 2), (1777, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p1777 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p227489 : Nat.Prime 227489 :=
  prime_of_pratt 18 _ 3 [(2, 5), (7109, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p7109 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p114282372716711 : Nat.Prime 114282372716711 :=
  prime_of_pratt 47 _ 11 [(2, 1), (5, 1), (11, 1), (23, 1), (29, 1), (41, 1), (167, 1), (227489, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p11 (nextP p23 (nextP p29 (nextP p41 (nextP p167 (nextP p227489 (endP))))))))) (by decide +kernel) (by decide +kernel)

private theorem p4114641232003272535381657 : Nat.Prime 4114641232003272535381657 :=
  prime_of_pratt 82 _ 10 [(2, 3), (3, 1), (7, 1), (173, 1), (1238789, 1), (114282372716711, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p7 (nextP p173 (nextP p1238789 (nextP p114282372716711 (endP))))))) (by decide +kernel) (by decide +kernel)

private theorem p10350794431055162386718619237468234569 : Nat.Prime 10350794431055162386718619237468234569 :=
  prime_of_pratt 123 _ 3 [(2, 3), (37, 1), (131, 1), (64875199, 1), (4114641232003272535381657, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p37 (nextP p131 (nextP p64875199 (nextP p4114641232003272535381657 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p8779 : Nat.Prime 8779 :=
  prime_of_pratt 14 _ 11 [(2, 1), (3, 1), (7, 1), (11, 1), (19, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p7 (nextP p11 (nextP p19 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p59497 : Nat.Prime 59497 :=
  prime_of_pratt 16 _ 15 [(2, 3), (3, 1), (37, 1), (67, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p37 (nextP p67 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p6994333 : Nat.Prime 6994333 :=
  prime_of_pratt 23 _ 6 [(2, 2), (3, 2), (37, 1), (59, 1), (89, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p37 (nextP p59 (nextP p89 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p27977333 : Nat.Prime 27977333 :=
  prime_of_pratt 25 _ 2 [(2, 2), (6994333, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p6994333 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p32032215596496435569 : Nat.Prime 32032215596496435569 :=
  prime_of_pratt 65 _ 3 [(2, 4), (137, 1), (8779, 1), (59497, 1), (27977333, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p137 (nextP p8779 (nextP p59497 (nextP p27977333 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p157 : Nat.Prime 157 :=
  prime_of_pratt 8 _ 5 [(2, 2), (3, 1), (13, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p13 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p1571 : Nat.Prime 1571 :=
  prime_of_pratt 11 _ 2 [(2, 1), (5, 1), (157, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p157 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p483869 : Nat.Prime 483869 :=
  prime_of_pratt 19 _ 2 [(2, 2), (7, 1), (11, 1), (1571, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p7 (nextP p11 (nextP p1571 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p195677 : Nat.Prime 195677 :=
  prime_of_pratt 18 _ 2 [(2, 2), (13, 1), (53, 1), (71, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p13 (nextP p53 (nextP p71 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p397073 : Nat.Prime 397073 :=
  prime_of_pratt 19 _ 3 [(2, 4), (13, 1), (23, 1), (83, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p13 (nextP p23 (nextP p83 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p104827273 : Nat.Prime 104827273 :=
  prime_of_pratt 27 _ 5 [(2, 3), (3, 1), (11, 1), (397073, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p11 (nextP p397073 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p41024572597643 : Nat.Prime 41024572597643 :=
  prime_of_pratt 46 _ 2 [(2, 1), (195677, 1), (104827273, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p195677 (nextP p104827273 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p5439042183600204290159 : Nat.Prime 5439042183600204290159 :=
  prime_of_pratt 73 _ 11 [(2, 1), (137, 1), (483869, 1), (41024572597643, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p137 (nextP p483869 (nextP p41024572597643 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p193 : Nat.Prime 193 :=
  prime_of_pratt 8 _ 5 [(2, 6), (3, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p457 : Nat.Prime 457 :=
  prime_of_pratt 9 _ 13 [(2, 3), (3, 1), (19, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p19 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p5625767248687 : Nat.Prime 5625767248687 :=
  prime_of_pratt 43 _ 3 [(2, 1), (3, 2), (13, 1), (37, 1), (53, 1), (139, 1), (193, 1), (457, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p13 (nextP p37 (nextP p53 (nextP p139 (nextP p193 (nextP p457 (endP))))))))) (by decide +kernel) (by decide +kernel)

private theorem p2857 : Nat.Prime 2857 :=
  prime_of_pratt 12 _ 11 [(2, 3), (3, 1), (7, 1), (17, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p7 (nextP p17 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p28571 : Nat.Prime 28571 :=
  prime_of_pratt 15 _ 2 [(2, 1), (5, 1), (2857, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p2857 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p4285651 : Nat.Prime 4285651 :=
  prime_of_pratt 23 _ 2 [(2, 1), (3, 1), (5, 2), (28571, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p28571 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p22247 : Nat.Prime 22247 :=
  prime_of_pratt 15 _ 5 [(2, 1), (7, 2), (227, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p7 (nextP p227 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p1973 : Nat.Prime 1973 :=
  prime_of_pratt 11 _ 2 [(2, 2), (17, 1), (29, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p17 (nextP p29 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p168513931 : Nat.Prime 168513931 :=
  prime_of_pratt 28 _ 2 [(2, 1), (3, 2), (5, 1), (13, 1), (73, 1), (1973, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p13 (nextP p73 (nextP p1973 (endP))))))) (by decide +kernel) (by decide +kernel)

private theorem p19254501516307153 : Nat.Prime 19254501516307153 :=
  prime_of_pratt 55 _ 5 [(2, 4), (3, 1), (107, 1), (22247, 1), (168513931, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p107 (nextP p22247 (nextP p168513931 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p123876132205208335762278423601 : Nat.Prime 123876132205208335762278423601 :=
  prime_of_pratt 97 _ 7 [(2, 4), (3, 3), (5, 2), (139, 1), (4285651, 1), (19254501516307153, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p139 (nextP p4285651 (nextP p19254501516307153 (endP))))))) (by decide +kernel) (by decide +kernel)

private theorem p307 : Nat.Prime 307 :=
  prime_of_pratt 9 _ 5 [(2, 1), (3, 2), (17, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p17 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p317 : Nat.Prime 317 :=
  prime_of_pratt 9 _ 2 [(2, 2), (79, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p79 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p344263 : Nat.Prime 344263 :=
  prime_of_pratt 19 _ 6 [(2, 1), (3, 1), (181, 1), (317, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p181 (nextP p317 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p7175817973 : Nat.Prime 7175817973 :=
  prime_of_pratt 33 _ 2 [(2, 2), (3, 3), (193, 1), (344263, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p193 (nextP p344263 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p37888318897441 : Nat.Prime 37888318897441 :=
  prime_of_pratt 46 _ 14 [(2, 5), (3, 1), (5, 1), (11, 1), (7175817973, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p11 (nextP p7175817973 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p86656268566282183151 : Nat.Prime 86656268566282183151 :=
  prime_of_pratt 67 _ 11 [(2, 1), (5, 2), (149, 1), (307, 1), (37888318897441, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p149 (nextP p307 (nextP p37888318897441 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p7673 : Nat.Prime 7673 :=
  prime_of_pratt 13 _ 3 [(2, 3), (7, 1), (137, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p7 (nextP p137 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p3581 : Nat.Prime 3581 :=
  prime_of_pratt 12 _ 2 [(2, 2), (5, 1), (179, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p179 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p21487 : Nat.Prime 21487 :=
  prime_of_pratt 15 _ 3 [(2, 1), (3, 1), (3581, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p3581 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p174775259 : Nat.Prime 174775259 :=
  prime_of_pratt 28 _ 2 [(2, 1), (7, 2), (83, 1), (21487, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p7 (nextP p83 (nextP p21487 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p3145954663 : Nat.Prime 3145954663 :=
  prime_of_pratt 32 _ 3 [(2, 1), (3, 2), (174775259, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p174775259 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p572381836983566689 : Nat.Prime 572381836983566689 :=
  prime_of_pratt 59 _ 11 [(2, 5), (3, 1), (13, 1), (19, 1), (7673, 1), (3145954663, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p13 (nextP p19 (nextP p7673 (nextP p3145954663 (endP))))))) (by decide +kernel) (by decide +kernel)

private theorem p8235109336690846723986161 : Nat.Prime 8235109336690846723986161 :=
  prime_of_pratt 83 _ 15 [(2, 4), (5, 1), (17, 1), (71, 1), (149, 1), (572381836983566689, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p17 (nextP p71 (nextP p149 (nextP p572381836983566689 (endP))))))) (by decide +kernel) (by decide +kernel)

private theorem p18121 : Nat.Prime 18121 :=
  prime_of_pratt 15 _ 23 [(2, 3), (3, 1), (5, 1), (151, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p151 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p55871 : Nat.Prime 55871 :=
  prime_of_pratt 16 _ 7 [(2, 1), (5, 1), (37, 1), (151, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p37 (nextP p151 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p165799 : Nat.Prime 165799 :=
  prime_of_pratt 18 _ 7 [(2, 1), (3, 2), (61, 1), (151, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p61 (nextP p151 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p2332951 : Nat.Prime 2332951 :=
  prime_of_pratt 22 _ 21 [(2, 1), (3, 1), (5, 2), (103, 1), (151, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p103 (nextP p151 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p1123 : Nat.Prime 1123 :=
  prime_of_pratt 11 _ 2 [(2, 1), (3, 1), (11, 1), (17, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p11 (nextP p17 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p4703 : Nat.Prime 4703 :=
  prime_of_pratt 13 _ 5 [(2, 1), (2351, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p2351 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p1033 : Nat.Prime 1033 :=
  prime_of_pratt 11 _ 5 [(2, 3), (3, 1), (43, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p43 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p196271 : Nat.Prime 196271 :=
  prime_of_pratt 18 _ 11 [(2, 1), (5, 1), (19, 1), (1033, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p19 (nextP p1033 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p77537251093 : Nat.Prime 77537251093 :=
  prime_of_pratt 37 _ 22 [(2, 2), (3, 1), (7, 1), (4703, 1), (196271, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p7 (nextP p4703 (nextP p196271 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p13009975360894471 : Nat.Prime 13009975360894471 :=
  prime_of_pratt 54 _ 3 [(2, 1), (3, 1), (5, 1), (7, 1), (17, 1), (47, 1), (77537251093, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p7 (nextP p17 (nextP p47 (nextP p77537251093 (endP)))))))) (by decide +kernel) (by decide +kernel)

private theorem p7289088383388253664437433 : Nat.Prime 7289088383388253664437433 :=
  prime_of_pratt 83 _ 3 [(2, 3), (7, 1), (59, 1), (151, 1), (1123, 1), (13009975360894471, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p7 (nextP p59 (nextP p151 (nextP p1123 (nextP p13009975360894471 (endP))))))) (by decide +kernel) (by decide +kernel)

private theorem p4523 : Nat.Prime 4523 :=
  prime_of_pratt 13 _ 5 [(2, 1), (7, 1), (17, 1), (19, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p7 (nextP p17 (nextP p19 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p852133201 : Nat.Prime 852133201 :=
  prime_of_pratt 30 _ 17 [(2, 4), (3, 1), (5, 2), (157, 1), (4523, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p157 (nextP p4523 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p5688127 : Nat.Prime 5688127 :=
  prime_of_pratt 23 _ 3 [(2, 1), (3, 2), (43, 1), (7349, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p43 (nextP p7349 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p193396319 : Nat.Prime 193396319 :=
  prime_of_pratt 28 _ 7 [(2, 1), (17, 1), (5688127, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p17 (nextP p5688127 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p60726444167 : Nat.Prime 60726444167 :=
  prime_of_pratt 36 _ 5 [(2, 1), (157, 1), (193396319, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p157 (nextP p193396319 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p5431 : Nat.Prime 5431 :=
  prime_of_pratt 13 _ 3 [(2, 1), (3, 1), (5, 1), (181, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p181 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p3911 : Nat.Prime 3911 :=
  prime_of_pratt 12 _ 13 [(2, 1), (5, 1), (17, 1), (23, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p17 (nextP p23 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p242483 : Nat.Prime 242483 :=
  prime_of_pratt 18 _ 2 [(2, 1), (31, 1), (3911, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p31 (nextP p3911 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p1654058017289 : Nat.Prime 1654058017289 :=
  prime_of_pratt 41 _ 3 [(2, 3), (157, 1), (5431, 1), (242483, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p157 (nextP p5431 (nextP p242483 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p199 : Nat.Prime 199 :=
  prime_of_pratt 8 _ 3 [(2, 1), (3, 2), (11, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p11 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p11953 : Nat.Prime 11953 :=
  prime_of_pratt 14 _ 5 [(2, 4), (3, 2), (83, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p83 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p158138191 : Nat.Prime 158138191 :=
  prime_of_pratt 28 _ 6 [(2, 1), (3, 3), (5, 1), (7, 2), (11953, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p7 (nextP p11953 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p2134387368610417 : Nat.Prime 2134387368610417 :=
  prime_of_pratt 51 _ 11 [(2, 4), (3, 3), (157, 1), (199, 1), (158138191, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p157 (nextP p199 (nextP p158138191 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p461 : Nat.Prime 461 :=
  prime_of_pratt 9 _ 2 [(2, 2), (5, 1), (23, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p23 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p150287 : Nat.Prime 150287 :=
  prime_of_pratt 18 _ 5 [(2, 1), (163, 1), (461, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p163 (nextP p461 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p704161 : Nat.Prime 704161 :=
  prime_of_pratt 20 _ 19 [(2, 5), (3, 3), (5, 1), (163, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p163 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p251 : Nat.Prime 251 :=
  prime_of_pratt 8 _ 6 [(2, 1), (5, 3)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p503 : Nat.Prime 503 :=
  prime_of_pratt 9 _ 5 [(2, 1), (251, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p251 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p6037 : Nat.Prime 6037 :=
  prime_of_pratt 13 _ 5 [(2, 2), (3, 1), (503, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p503 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p110211473 : Nat.Prime 110211473 :=
  prime_of_pratt 27 _ 3 [(2, 4), (7, 1), (163, 1), (6037, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p7 (nextP p163 (nextP p6037 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p10061 : Nat.Prime 10061 :=
  prime_of_pratt 14 _ 3 [(2, 2), (5, 1), (503, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p503 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p27669118297 : Nat.Prime 27669118297 :=
  prime_of_pratt 35 _ 11 [(2, 3), (3, 1), (19, 1), (37, 1), (163, 1), (10061, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p19 (nextP p37 (nextP p163 (nextP p10061 (endP))))))) (by decide +kernel) (by decide +kernel)

private theorem p51341 : Nat.Prime 51341 :=
  prime_of_pratt 16 _ 2 [(2, 2), (5, 1), (17, 1), (151, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p17 (nextP p151 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p22392890561 : Nat.Prime 22392890561 :=
  prime_of_pratt 35 _ 3 [(2, 6), (5, 1), (29, 1), (47, 1), (51341, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p29 (nextP p47 (nextP p51341 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p36230454570129675721 : Nat.Prime 36230454570129675721 :=
  prime_of_pratt 65 _ 7 [(2, 3), (3, 1), (5, 1), (163, 1), (181, 1), (457, 1), (22392890561, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p163 (nextP p181 (nextP p457 (nextP p22392890561 (endP)))))))) (by decide +kernel) (by decide +kernel)

private theorem p541 : Nat.Prime 541 :=
  prime_of_pratt 10 _ 2 [(2, 2), (3, 3), (5, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p2349023 : Nat.Prime 2349023 :=
  prime_of_pratt 22 _ 5 [(2, 1), (13, 1), (167, 1), (541, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p13 (nextP p167 (nextP p541 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p1171 : Nat.Prime 1171 :=
  prime_of_pratt 11 _ 2 [(2, 1), (3, 2), (5, 1), (13, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p13 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p7541 : Nat.Prime 7541 :=
  prime_of_pratt 13 _ 2 [(2, 2), (5, 1), (13, 1), (29, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p13 (nextP p29 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p17661023 : Nat.Prime 17661023 :=
  prime_of_pratt 25 _ 5 [(2, 1), (1171, 1), (7541, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p1171 (nextP p7541 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p211932277 : Nat.Prime 211932277 :=
  prime_of_pratt 28 _ 5 [(2, 2), (3, 1), (17661023, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p17661023 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p11491 : Nat.Prime 11491 :=
  prime_of_pratt 14 _ 3 [(2, 1), (3, 1), (5, 1), (383, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p383 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p432589 : Nat.Prime 432589 :=
  prime_of_pratt 19 _ 2 [(2, 2), (3, 1), (13, 1), (47, 1), (59, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p13 (nextP p47 (nextP p59 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p1730357 : Nat.Prime 1730357 :=
  prime_of_pratt 21 _ 2 [(2, 2), (432589, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p432589 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p3469 : Nat.Prime 3469 :=
  prime_of_pratt 12 _ 2 [(2, 2), (3, 1), (17, 2)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p17 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p71593 : Nat.Prime 71593 :=
  prime_of_pratt 17 _ 5 [(2, 3), (3, 1), (19, 1), (157, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p19 (nextP p157 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p2633 : Nat.Prime 2633 :=
  prime_of_pratt 12 _ 3 [(2, 3), (7, 1), (47, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p7 (nextP p47 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p147449 : Nat.Prime 147449 :=
  prime_of_pratt 18 _ 3 [(2, 3), (7, 1), (2633, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p7 (nextP p2633 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p25707142489064167 : Nat.Prime 25707142489064167 :=
  prime_of_pratt 55 _ 5 [(2, 1), (3, 3), (13, 1), (3469, 1), (71593, 1), (147449, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p13 (nextP p3469 (nextP p71593 (nextP p147449 (endP))))))) (by decide +kernel) (by decide +kernel)

private theorem p172768293618482115228229856003 : Nat.Prime 172768293618482115228229856003 :=
  prime_of_pratt 98 _ 2 [(2, 1), (13, 2), (11491, 1), (1730357, 1), (25707142489064167, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p13 (nextP p11491 (nextP p1730357 (nextP p25707142489064167 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p79638304766856507377778616296087448490695649 : Nat.Prime 79638304766856507377778616296087448490695649 :=
  prime_of_pratt 146 _ 3 [(2, 5), (11, 1), (37, 1), (167, 1), (211932277, 1), (172768293618482115228229856003, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p11 (nextP p37 (nextP p167 (nextP p211932277 (nextP p172768293618482115228229856003 (endP))))))) (by decide +kernel) (by decide +kernel)

private theorem p730753 : Nat.Prime 730753 :=
  prime_of_pratt 20 _ 5 [(2, 7), (3, 1), (11, 1), (173, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p11 (nextP p173 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p229 : Nat.Prime 229 :=
  prime_of_pratt 8 _ 6 [(2, 2), (3, 1), (19, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p19 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p1505447 : Nat.Prime 1505447 :=
  prime_of_pratt 21 _ 5 [(2, 1), (19, 1), (173, 1), (229, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p19 (nextP p173 (nextP p229 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p3181 : Nat.Prime 3181 :=
  prime_of_pratt 12 _ 7 [(2, 2), (3, 1), (5, 1), (53, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p53 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p487 : Nat.Prime 487 :=
  prime_of_pratt 9 _ 3 [(2, 1), (3, 5)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p37987 : Nat.Prime 37987 :=
  prime_of_pratt 16 _ 5 [(2, 1), (3, 1), (13, 1), (487, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p13 (nextP p487 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p1676281 : Nat.Prime 1676281 :=
  prime_of_pratt 21 _ 7 [(2, 3), (3, 1), (5, 1), (61, 1), (229, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p61 (nextP p229 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p70084436712553223 : Nat.Prime 70084436712553223 :=
  prime_of_pratt 56 _ 5 [(2, 1), (173, 1), (3181, 1), (37987, 1), (1676281, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p173 (nextP p3181 (nextP p37987 (nextP p1676281 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p1049 : Nat.Prime 1049 :=
  prime_of_pratt 11 _ 3 [(2, 3), (131, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p131 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p179299534877 : Nat.Prime 179299534877 :=
  prime_of_pratt 38 _ 2 [(2, 2), (7, 1), (11, 1), (53, 1), (73, 1), (379, 1), (397, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p7 (nextP p11 (nextP p53 (nextP p73 (nextP p379 (nextP p397 (endP)))))))) (by decide +kernel) (by decide +kernel)

private theorem p155285743288572277679887 : Nat.Prime 155285743288572277679887 :=
  prime_of_pratt 78 _ 7 [(2, 1), (3, 1), (7, 1), (37, 2), (83, 1), (173, 1), (1049, 1), (179299534877, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p7 (nextP p37 (nextP p83 (nextP p173 (nextP p1049 (nextP p179299534877 (endP))))))))) (by decide +kernel) (by decide +kernel)

private theorem p359 : Nat.Prime 359 :=
  prime_of_pratt 9 _ 7 [(2, 1), (179, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p179 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p1433 : Nat.Prime 1433 :=
  prime_of_pratt 11 _ 3 [(2, 3), (179, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p179 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p643 : Nat.Prime 643 :=
  prime_of_pratt 10 _ 11 [(2, 1), (3, 1), (107, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p107 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p919 : Nat.Prime 919 :=
  prime_of_pratt 10 _ 7 [(2, 1), (3, 3), (17, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p17 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p241 : Nat.Prime 241 :=
  prime_of_pratt 8 _ 7 [(2, 4), (3, 1), (5, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p2411 : Nat.Prime 2411 :=
  prime_of_pratt 12 _ 6 [(2, 1), (5, 1), (241, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p241 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p43399 : Nat.Prime 43399 :=
  prime_of_pratt 16 _ 13 [(2, 1), (3, 2), (2411, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p2411 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p773 : Nat.Prime 773 :=
  prime_of_pratt 10 _ 2 [(2, 2), (193, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p193 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p1071379 : Nat.Prime 1071379 :=
  prime_of_pratt 21 _ 2 [(2, 1), (3, 2), (7, 1), (11, 1), (773, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p7 (nextP p11 (nextP p773 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p553873 : Nat.Prime 553873 :=
  prime_of_pratt 20 _ 7 [(2, 4), (3, 1), (11, 1), (1049, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p11 (nextP p1049 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p23262667 : Nat.Prime 23262667 :=
  prime_of_pratt 25 _ 2 [(2, 1), (3, 1), (7, 1), (553873, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p7 (nextP p553873 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p293 : Nat.Prime 293 :=
  prime_of_pratt 9 _ 2 [(2, 2), (73, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p73 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p587 : Nat.Prime 587 :=
  prime_of_pratt 10 _ 2 [(2, 1), (293, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p293 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p11467 : Nat.Prime 11467 :=
  prime_of_pratt 14 _ 5 [(2, 1), (3, 2), (7, 2), (13, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p7 (nextP p13 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p329227890301 : Nat.Prime 329227890301 :=
  prime_of_pratt 39 _ 2 [(2, 2), (3, 2), (5, 2), (19, 1), (23, 1), (73, 1), (11467, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p19 (nextP p23 (nextP p73 (nextP p11467 (endP)))))))) (by decide +kernel) (by decide +kernel)

private theorem p1159540629640123 : Nat.Prime 1159540629640123 :=
  prime_of_pratt 51 _ 2 [(2, 1), (3, 1), (587, 1), (329227890301, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p587 (nextP p329227890301 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p1489459109360039866456940197095433721664951999121 : Nat.Prime 1489459109360039866456940197095433721664951999121 :=
  prime_of_pratt 161 _ 19 [(2, 4), (3, 1), (5, 1), (7, 1), (41, 1), (163, 1), (179, 1), (643, 1), (919, 1), (43399, 1), (1071379, 1), (23262667, 1), (1159540629640123, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p7 (nextP p41 (nextP p163 (nextP p179 (nextP p643 (nextP p919 (nextP p43399 (nextP p1071379 (nextP p23262667 (nextP p1159540629640123 (endP)))))))))))))) (by decide +kernel) (by decide +kernel)

private theorem p43441 : Nat.Prime 43441 :=
  prime_of_pratt 16 _ 11 [(2, 4), (3, 1), (5, 1), (181, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p181 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p1164193 : Nat.Prime 1164193 :=
  prime_of_pratt 21 _ 5 [(2, 5), (3, 1), (67, 1), (181, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p67 (nextP p181 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p7648337 : Nat.Prime 7648337 :=
  prime_of_pratt 23 _ 3 [(2, 4), (19, 1), (139, 1), (181, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p19 (nextP p139 (nextP p181 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p7043 : Nat.Prime 7043 :=
  prime_of_pratt 13 _ 2 [(2, 1), (7, 1), (503, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p7 (nextP p503 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p14087 : Nat.Prime 14087 :=
  prime_of_pratt 14 _ 5 [(2, 1), (7043, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p7043 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p253567 : Nat.Prime 253567 :=
  prime_of_pratt 18 _ 5 [(2, 1), (3, 2), (14087, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p14087 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p367 : Nat.Prime 367 :=
  prime_of_pratt 9 _ 6 [(2, 1), (3, 1), (61, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p61 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p2293751 : Nat.Prime 2293751 :=
  prime_of_pratt 22 _ 11 [(2, 1), (5, 5), (367, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p367 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p719 : Nat.Prime 719 :=
  prime_of_pratt 10 _ 11 [(2, 1), (359, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p359 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p135173 : Nat.Prime 135173 :=
  prime_of_pratt 18 _ 2 [(2, 2), (47, 1), (719, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p47 (nextP p719 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p811039 : Nat.Prime 811039 :=
  prime_of_pratt 20 _ 3 [(2, 1), (3, 1), (135173, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p135173 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p281 : Nat.Prime 281 :=
  prime_of_pratt 9 _ 3 [(2, 3), (5, 1), (7, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p7 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p563 : Nat.Prime 563 :=
  prime_of_pratt 10 _ 2 [(2, 1), (281, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p281 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p7883 : Nat.Prime 7883 :=
  prime_of_pratt 13 _ 2 [(2, 1), (7, 1), (563, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p7 (nextP p563 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p15767 : Nat.Prime 15767 :=
  prime_of_pratt 14 _ 5 [(2, 1), (7883, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p7883 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p94603 : Nat.Prime 94603 :=
  prime_of_pratt 17 _ 5 [(2, 1), (3, 1), (15767, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p15767 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p32910082955041 : Nat.Prime 32910082955041 :=
  prime_of_pratt 45 _ 7 [(2, 5), (3, 1), (5, 1), (61, 1), (109, 2), (94603, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p61 (nextP p109 (nextP p94603 (endP))))))) (by decide +kernel) (by decide +kernel)

private theorem p4377829335516737914555053958986007 : Nat.Prime 4377829335516737914555053958986007 :=
  prime_of_pratt 112 _ 5 [(2, 1), (3, 1), (47, 1), (253567, 1), (2293751, 1), (811039, 1), (32910082955041, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p47 (nextP p253567 (nextP p2293751 (nextP p811039 (nextP p32910082955041 (endP)))))))) (by decide +kernel) (by decide +kernel)

private theorem p7923871097285295625344647665764672671 : Nat.Prime 7923871097285295625344647665764672671 :=
  prime_of_pratt 123 _ 11 [(2, 1), (5, 1), (181, 1), (4377829335516737914555053958986007, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p181 (nextP p4377829335516737914555053958986007 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p757 : Nat.Prime 757 :=
  prime_of_pratt 10 _ 2 [(2, 2), (3, 3), (7, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p7 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p7068569257 : Nat.Prime 7068569257 :=
  prime_of_pratt 33 _ 5 [(2, 3), (3, 2), (7, 1), (97, 1), (191, 1), (757, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p7 (nextP p97 (nextP p191 (nextP p757 (endP))))))) (by decide +kernel) (by decide +kernel)

private theorem p9901 : Nat.Prime 9901 :=
  prime_of_pratt 14 _ 2 [(2, 2), (3, 2), (5, 2), (11, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p11 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p217823 : Nat.Prime 217823 :=
  prime_of_pratt 18 _ 5 [(2, 1), (11, 1), (9901, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p11 (nextP p9901 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p435647 : Nat.Prime 435647 :=
  prime_of_pratt 19 _ 5 [(2, 1), (217823, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p217823 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p2613883 : Nat.Prime 2613883 :=
  prime_of_pratt 22 _ 5 [(2, 1), (3, 1), (435647, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p435647 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p39940132241 : Nat.Prime 39940132241 :=
  prime_of_pratt 36 _ 3 [(2, 4), (5, 1), (191, 1), (2613883, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p191 (nextP p2613883 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p7297 : Nat.Prime 7297 :=
  prime_of_pratt 13 _ 5 [(2, 7), (3, 1), (19, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p19 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p332584516519201 : Nat.Prime 332584516519201 :=
  prime_of_pratt 49 _ 13 [(2, 5), (3, 2), (5, 2), (11, 1), (23, 1), (131, 1), (191, 1), (7297, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p11 (nextP p23 (nextP p131 (nextP p191 (nextP p7297 (endP))))))))) (by decide +kernel) (by decide +kernel)

private theorem p1871 : Nat.Prime 1871 :=
  prime_of_pratt 11 _ 14 [(2, 1), (5, 1), (11, 1), (17, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p11 (nextP p17 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p22453 : Nat.Prime 22453 :=
  prime_of_pratt 15 _ 5 [(2, 2), (3, 1), (1871, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p1871 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p1032839 : Nat.Prime 1032839 :=
  prime_of_pratt 20 _ 11 [(2, 1), (23, 1), (22453, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p23 (nextP p22453 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p2973161 : Nat.Prime 2973161 :=
  prime_of_pratt 22 _ 15 [(2, 3), (5, 1), (239, 1), (311, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p239 (nextP p311 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p594632201 : Nat.Prime 594632201 :=
  prime_of_pratt 30 _ 3 [(2, 3), (5, 2), (2973161, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p2973161 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p87274497124602996457 : Nat.Prime 87274497124602996457 :=
  prime_of_pratt 67 _ 5 [(2, 3), (3, 1), (31, 1), (191, 1), (1032839, 1), (594632201, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p31 (nextP p191 (nextP p1032839 (nextP p594632201 (endP))))))) (by decide +kernel) (by decide +kernel)

private theorem p13821503 : Nat.Prime 13821503 :=
  prime_of_pratt 24 _ 5 [(2, 1), (61, 1), (193, 1), (587, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p61 (nextP p193 (nextP p587 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p211 : Nat.Prime 211 :=
  prime_of_pratt 8 _ 2 [(2, 1), (3, 1), (5, 1), (7, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p7 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p661 : Nat.Prime 661 :=
  prime_of_pratt 10 _ 2 [(2, 2), (3, 1), (5, 1), (11, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p11 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p1394711 : Nat.Prime 1394711 :=
  prime_of_pratt 21 _ 26 [(2, 1), (5, 1), (211, 1), (661, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p211 (nextP p661 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p761 : Nat.Prime 761 :=
  prime_of_pratt 10 _ 6 [(2, 3), (5, 1), (19, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p19 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p101089 : Nat.Prime 101089 :=
  prime_of_pratt 17 _ 31 [(2, 5), (3, 5), (13, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p13 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p1817825866271 : Nat.Prime 1817825866271 :=
  prime_of_pratt 41 _ 7 [(2, 1), (5, 1), (17, 1), (139, 1), (761, 1), (101089, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p17 (nextP p139 (nextP p761 (nextP p101089 (endP))))))) (by decide +kernel) (by decide +kernel)

private theorem p61654440233248340616559 : Nat.Prime 61654440233248340616559 :=
  prime_of_pratt 76 _ 7 [(2, 1), (3, 2), (7, 1), (193, 1), (1394711, 1), (1817825866271, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p7 (nextP p193 (nextP p1394711 (nextP p1817825866271 (endP))))))) (by decide +kernel) (by decide +kernel)

private theorem p13267 : Nat.Prime 13267 :=
  prime_of_pratt 14 _ 3 [(2, 1), (3, 2), (11, 1), (67, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p11 (nextP p67 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p1357028363 : Nat.Prime 1357028363 :=
  prime_of_pratt 31 _ 2 [(2, 1), (199, 1), (257, 1), (13267, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p199 (nextP p257 (nextP p13267 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p3541 : Nat.Prime 3541 :=
  prime_of_pratt 12 _ 7 [(2, 2), (3, 1), (5, 1), (59, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p59 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p7649 : Nat.Prime 7649 :=
  prime_of_pratt 13 _ 3 [(2, 5), (239, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p239 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p15299 : Nat.Prime 15299 :=
  prime_of_pratt 14 _ 2 [(2, 1), (7649, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p7649 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p22795511 : Nat.Prime 22795511 :=
  prime_of_pratt 25 _ 7 [(2, 1), (5, 1), (149, 1), (15299, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p149 (nextP p15299 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p45591023 : Nat.Prime 45591023 :=
  prime_of_pratt 26 _ 5 [(2, 1), (22795511, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p22795511 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p461066392337209 : Nat.Prime 461066392337209 :=
  prime_of_pratt 49 _ 11 [(2, 3), (3, 1), (7, 1), (17, 1), (3541, 1), (45591023, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p7 (nextP p17 (nextP p3541 (nextP p45591023 (endP))))))) (by decide +kernel) (by decide +kernel)

private theorem p14732265321145317331353282383 : Nat.Prime 14732265321145317331353282383 :=
  prime_of_pratt 94 _ 5 [(2, 1), (61, 1), (193, 1), (1357028363, 1), (461066392337209, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p61 (nextP p193 (nextP p1357028363 (nextP p461066392337209 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p197 : Nat.Prime 197 :=
  prime_of_pratt 8 _ 2 [(2, 2), (7, 2)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p7 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p7487 : Nat.Prime 7487 :=
  prime_of_pratt 13 _ 5 [(2, 1), (19, 1), (197, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p19 (nextP p197 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p433 : Nat.Prime 433 :=
  prime_of_pratt 9 _ 5 [(2, 4), (3, 3)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p1193 : Nat.Prime 1193 :=
  prime_of_pratt 11 _ 3 [(2, 3), (149, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p149 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p1579 : Nat.Prime 1579 :=
  prime_of_pratt 11 _ 3 [(2, 1), (3, 1), (263, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p263 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p911 : Nat.Prime 911 :=
  prime_of_pratt 10 _ 17 [(2, 1), (5, 1), (7, 1), (13, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p7 (nextP p13 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p2399 : Nat.Prime 2399 :=
  prime_of_pratt 12 _ 11 [(2, 1), (11, 1), (109, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p11 (nextP p109 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p4799 : Nat.Prime 4799 :=
  prime_of_pratt 13 _ 7 [(2, 1), (2399, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p2399 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p67187 : Nat.Prime 67187 :=
  prime_of_pratt 17 _ 2 [(2, 1), (7, 1), (4799, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p7 (nextP p4799 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p1468976569 : Nat.Prime 1468976569 :=
  prime_of_pratt 31 _ 13 [(2, 3), (3, 1), (911, 1), (67187, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p911 (nextP p67187 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p5875906277 : Nat.Prime 5875906277 :=
  prime_of_pratt 33 _ 2 [(2, 2), (1468976569, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p1468976569 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p577 : Nat.Prime 577 :=
  prime_of_pratt 10 _ 5 [(2, 6), (3, 2)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p5641 : Nat.Prime 5641 :=
  prime_of_pratt 13 _ 14 [(2, 3), (3, 1), (5, 1), (47, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p47 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p756209897 : Nat.Prime 756209897 :=
  prime_of_pratt 30 _ 3 [(2, 3), (13, 1), (1289, 1), (5641, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p13 (nextP p1289 (nextP p5641 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p11783 : Nat.Prime 11783 :=
  prime_of_pratt 14 _ 5 [(2, 1), (43, 1), (137, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p43 (nextP p137 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p164963 : Nat.Prime 164963 :=
  prime_of_pratt 18 _ 2 [(2, 1), (7, 1), (11783, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p7 (nextP p11783 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p314953 : Nat.Prime 314953 :=
  prime_of_pratt 19 _ 13 [(2, 3), (3, 1), (11, 1), (1193, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p11 (nextP p1193 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p203459639 : Nat.Prime 203459639 :=
  prime_of_pratt 28 _ 11 [(2, 1), (17, 1), (19, 1), (314953, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p17 (nextP p19 (nextP p314953 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p1006899372850711 : Nat.Prime 1006899372850711 :=
  prime_of_pratt 50 _ 7 [(2, 1), (3, 1), (5, 1), (164963, 1), (203459639, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p164963 (nextP p203459639 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p5272122424631112473919174709 : Nat.Prime 5272122424631112473919174709 :=
  prime_of_pratt 93 _ 6 [(2, 2), (3, 1), (577, 1), (756209897, 1), (1006899372850711, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p577 (nextP p756209897 (nextP p1006899372850711 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p443986517867884505878629378943727 : Nat.Prime 443986517867884505878629378943727 :=
  prime_of_pratt 109 _ 7 [(2, 1), (13, 1), (41, 1), (79, 1), (5272122424631112473919174709, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p13 (nextP p41 (nextP p79 (nextP p5272122424631112473919174709 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p26828803997912886929710867041891989490486893845712448833 : Nat.Prime 26828803997912886929710867041891989490486893845712448833 :=
  prime_of_pratt 185 _ 3 [(2, 6), (197, 1), (433, 1), (1193, 1), (1579, 1), (5875906277, 1), (443986517867884505878629378943727, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p197 (nextP p433 (nextP p1193 (nextP p1579 (nextP p5875906277 (nextP p443986517867884505878629378943727 (endP)))))))) (by decide +kernel) (by decide +kernel)

private theorem p5333 : Nat.Prime 5333 :=
  prime_of_pratt 13 _ 2 [(2, 2), (31, 1), (43, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p31 (nextP p43 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p3690437 : Nat.Prime 3690437 :=
  prime_of_pratt 22 _ 2 [(2, 2), (173, 1), (5333, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p173 (nextP p5333 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p164504919713 : Nat.Prime 164504919713 :=
  prime_of_pratt 38 _ 3 [(2, 5), (7, 1), (199, 1), (3690437, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p7 (nextP p199 (nextP p3690437 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p63691 : Nat.Prime 63691 :=
  prime_of_pratt 16 _ 15 [(2, 1), (3, 1), (5, 1), (11, 1), (193, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p11 (nextP p193 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p66863 : Nat.Prime 66863 :=
  prime_of_pratt 17 _ 5 [(2, 1), (101, 1), (331, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p101 (nextP p331 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p349 : Nat.Prime 349 :=
  prime_of_pratt 9 _ 2 [(2, 2), (3, 1), (29, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p29 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p1021 : Nat.Prime 1021 :=
  prime_of_pratt 10 _ 10 [(2, 2), (3, 1), (5, 1), (17, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p17 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p3361 : Nat.Prime 3361 :=
  prime_of_pratt 12 _ 22 [(2, 5), (3, 1), (5, 1), (7, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p7 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p20407993 : Nat.Prime 20407993 :=
  prime_of_pratt 25 _ 5 [(2, 3), (3, 1), (11, 1), (23, 1), (3361, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p11 (nextP p23 (nextP p3361 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p443 : Nat.Prime 443 :=
  prime_of_pratt 9 _ 2 [(2, 1), (13, 1), (17, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p13 (nextP p17 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p887 : Nat.Prime 887 :=
  prime_of_pratt 10 _ 5 [(2, 1), (443, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p443 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p2729 : Nat.Prime 2729 :=
  prime_of_pratt 12 _ 3 [(2, 3), (11, 1), (31, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p11 (nextP p31 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p1201 : Nat.Prime 1201 :=
  prime_of_pratt 11 _ 11 [(2, 4), (3, 1), (5, 2)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p12011 : Nat.Prime 12011 :=
  prime_of_pratt 14 _ 2 [(2, 1), (5, 1), (1201, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p1201 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p86743 : Nat.Prime 86743 :=
  prime_of_pratt 17 _ 3 [(2, 1), (3, 2), (61, 1), (79, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p61 (nextP p79 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p4684123 : Nat.Prime 4684123 :=
  prime_of_pratt 23 _ 3 [(2, 1), (3, 3), (86743, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p86743 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p112522002707 : Nat.Prime 112522002707 :=
  prime_of_pratt 37 _ 2 [(2, 1), (12011, 1), (4684123, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p12011 (nextP p4684123 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p544746695517252923 : Nat.Prime 544746695517252923 :=
  prime_of_pratt 59 _ 2 [(2, 1), (887, 1), (2729, 1), (112522002707, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p887 (nextP p2729 (nextP p112522002707 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p10894933910345058461 : Nat.Prime 10894933910345058461 :=
  prime_of_pratt 64 _ 3 [(2, 2), (5, 1), (544746695517252923, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p544746695517252923 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p21789867820690116923 : Nat.Prime 21789867820690116923 :=
  prime_of_pratt 65 _ 2 [(2, 1), (10894933910345058461, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p10894933910345058461 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p950730248890788022133396044477987 : Nat.Prime 950730248890788022133396044477987 :=
  prime_of_pratt 110 _ 2 [(2, 1), (3, 1), (349, 1), (1021, 1), (20407993, 1), (21789867820690116923, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p349 (nextP p1021 (nextP p20407993 (nextP p21789867820690116923 (endP))))))) (by decide +kernel) (by decide +kernel)

private theorem p4884164093883941177660049098586324302977543600799 : Nat.Prime 4884164093883941177660049098586324302977543600799 :=
  prime_of_pratt 162 _ 7 [(2, 1), (7, 1), (199, 1), (433, 1), (63691, 1), (66863, 1), (950730248890788022133396044477987, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p7 (nextP p199 (nextP p433 (nextP p63691 (nextP p66863 (nextP p950730248890788022133396044477987 (endP)))))))) (by decide +kernel) (by decide +kernel)

private theorem p15193 : Nat.Prime 15193 :=
  prime_of_pratt 14 _ 5 [(2, 3), (3, 2), (211, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p211 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p9311 : Nat.Prime 9311 :=
  prime_of_pratt 14 _ 7 [(2, 1), (5, 1), (7, 2), (19, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p7 (nextP p19 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p353819 : Nat.Prime 353819 :=
  prime_of_pratt 19 _ 2 [(2, 1), (19, 1), (9311, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p19 (nextP p9311 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p593 : Nat.Prime 593 :=
  prime_of_pratt 10 _ 3 [(2, 4), (37, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p37 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p36767 : Nat.Prime 36767 :=
  prime_of_pratt 16 _ 5 [(2, 1), (31, 1), (593, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p31 (nextP p593 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p504590309 : Nat.Prime 504590309 :=
  prime_of_pratt 29 _ 2 [(2, 2), (47, 1), (73, 1), (36767, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p47 (nextP p73 (nextP p36767 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p1009180619 : Nat.Prime 1009180619 :=
  prime_of_pratt 30 _ 2 [(2, 1), (504590309, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p504590309 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p20183612381 : Nat.Prime 20183612381 :=
  prime_of_pratt 35 _ 2 [(2, 2), (5, 1), (1009180619, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p1009180619 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p60272956433838849161 : Nat.Prime 60272956433838849161 :=
  prime_of_pratt 66 _ 3 [(2, 3), (5, 1), (211, 1), (353819, 1), (20183612381, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p211 (nextP p353819 (nextP p20183612381 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p9547 : Nat.Prime 9547 :=
  prime_of_pratt 14 _ 2 [(2, 1), (3, 1), (37, 1), (43, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p37 (nextP p43 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p38189 : Nat.Prime 38189 :=
  prime_of_pratt 16 _ 2 [(2, 2), (9547, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p9547 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p47889007 : Nat.Prime 47889007 :=
  prime_of_pratt 26 _ 3 [(2, 1), (3, 1), (11, 1), (19, 1), (38189, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p11 (nextP p19 (nextP p38189 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p15516038269 : Nat.Prime 15516038269 :=
  prime_of_pratt 34 _ 2 [(2, 2), (3, 4), (47889007, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p47889007 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p4157 : Nat.Prime 4157 :=
  prime_of_pratt 13 _ 2 [(2, 2), (1039, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p1039 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p1429 : Nat.Prime 1429 :=
  prime_of_pratt 11 _ 6 [(2, 2), (3, 1), (7, 1), (17, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p7 (nextP p17 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p3635377 : Nat.Prime 3635377 :=
  prime_of_pratt 22 _ 13 [(2, 4), (3, 1), (53, 1), (1429, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p53 (nextP p1429 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p1390328121389 : Nat.Prime 1390328121389 :=
  prime_of_pratt 41 _ 3 [(2, 2), (23, 1), (4157, 1), (3635377, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p23 (nextP p4157 (nextP p3635377 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p15739 : Nat.Prime 15739 :=
  prime_of_pratt 14 _ 2 [(2, 1), (3, 1), (43, 1), (61, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p43 (nextP p61 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p15401 : Nat.Prime 15401 :=
  prime_of_pratt 14 _ 6 [(2, 3), (5, 2), (7, 1), (11, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p7 (nextP p11 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p30803 : Nat.Prime 30803 :=
  prime_of_pratt 15 _ 2 [(2, 1), (15401, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p15401 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p10669663641337 : Nat.Prime 10669663641337 :=
  prime_of_pratt 44 _ 5 [(2, 3), (3, 1), (7, 1), (131, 1), (15739, 1), (30803, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p7 (nextP p131 (nextP p15739 (nextP p30803 (endP))))))) (by decide +kernel) (by decide +kernel)

private theorem p3593875704495823757388199894268773153439 : Nat.Prime 3593875704495823757388199894268773153439 :=
  prime_of_pratt 132 _ 7 [(2, 1), (37, 1), (211, 1), (15516038269, 1), (1390328121389, 1), (10669663641337, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p37 (nextP p211 (nextP p15516038269 (nextP p1390328121389 (nextP p10669663641337 (endP))))))) (by decide +kernel) (by decide +kernel)

private theorem p18287 : Nat.Prime 18287 :=
  prime_of_pratt 15 _ 5 [(2, 1), (41, 1), (223, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p41 (nextP p223 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p196687 : Nat.Prime 196687 :=
  prime_of_pratt 18 _ 3 [(2, 1), (3, 2), (7, 2), (223, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p7 (nextP p223 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p1466449 : Nat.Prime 1466449 :=
  prime_of_pratt 21 _ 7 [(2, 4), (3, 1), (137, 1), (223, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p137 (nextP p223 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p2916841 : Nat.Prime 2916841 :=
  prime_of_pratt 22 _ 13 [(2, 3), (3, 1), (5, 1), (109, 1), (223, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p109 (nextP p223 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p411743 : Nat.Prime 411743 :=
  prime_of_pratt 19 _ 10 [(2, 1), (29, 1), (31, 1), (229, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p29 (nextP p31 (nextP p229 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p1609403 : Nat.Prime 1609403 :=
  prime_of_pratt 21 _ 2 [(2, 1), (23, 1), (59, 1), (593, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p23 (nextP p59 (nextP p593 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p3402277943 : Nat.Prime 3402277943 :=
  prime_of_pratt 32 _ 5 [(2, 1), (7, 1), (151, 1), (1609403, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p7 (nextP p151 (nextP p1609403 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p1469495262398780123809 : Nat.Prime 1469495262398780123809 :=
  prime_of_pratt 71 _ 17 [(2, 5), (3, 1), (7, 2), (223, 1), (411743, 1), (3402277943, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p7 (nextP p223 (nextP p411743 (nextP p3402277943 (endP))))))) (by decide +kernel) (by decide +kernel)

private theorem p463 : Nat.Prime 463 :=
  prime_of_pratt 9 _ 3 [(2, 1), (3, 1), (7, 1), (11, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p7 (nextP p11 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p613 : Nat.Prime 613 :=
  prime_of_pratt 10 _ 2 [(2, 2), (3, 2), (17, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p17 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p217003 : Nat.Prime 217003 :=
  prime_of_pratt 18 _ 3 [(2, 1), (3, 1), (59, 1), (613, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p59 (nextP p613 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p1764234391 : Nat.Prime 1764234391 :=
  prime_of_pratt 31 _ 3 [(2, 1), (3, 1), (5, 1), (271, 1), (217003, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p271 (nextP p217003 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p34741861125639557 : Nat.Prime 34741861125639557 :=
  prime_of_pratt 55 _ 13 [(2, 2), (7, 3), (31, 1), (463, 1), (1764234391, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p7 (nextP p31 (nextP p463 (nextP p1764234391 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p36131535570665139281 : Nat.Prime 36131535570665139281 :=
  prime_of_pratt 65 _ 3 [(2, 4), (5, 1), (13, 1), (34741861125639557, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p13 (nextP p34741861125639557 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p596242599987116128415063 : Nat.Prime 596242599987116128415063 :=
  prime_of_pratt 79 _ 5 [(2, 1), (37, 1), (223, 1), (36131535570665139281, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p37 (nextP p223 (nextP p36131535570665139281 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p7812551 : Nat.Prime 7812551 :=
  prime_of_pratt 23 _ 13 [(2, 1), (5, 2), (37, 1), (41, 1), (103, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p37 (nextP p41 (nextP p103 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p1218757957 : Nat.Prime 1218757957 :=
  prime_of_pratt 31 _ 5 [(2, 2), (3, 1), (13, 1), (7812551, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p13 (nextP p7812551 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p26986333437777017 : Nat.Prime 26986333437777017 :=
  prime_of_pratt 55 _ 3 [(2, 3), (89, 1), (137, 1), (227, 1), (1218757957, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p89 (nextP p137 (nextP p227 (nextP p1218757957 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p2417 : Nat.Prime 2417 :=
  prime_of_pratt 12 _ 3 [(2, 4), (151, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p151 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p269 : Nat.Prime 269 :=
  prime_of_pratt 9 _ 2 [(2, 2), (67, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p67 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p51339727 : Nat.Prime 51339727 :=
  prime_of_pratt 26 _ 3 [(2, 1), (3, 2), (23, 1), (269, 1), (461, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p23 (nextP p269 (nextP p461 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p1232153449 : Nat.Prime 1232153449 :=
  prime_of_pratt 31 _ 11 [(2, 3), (3, 1), (51339727, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p51339727 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p89343446586991 : Nat.Prime 89343446586991 :=
  prime_of_pratt 47 _ 7 [(2, 1), (3, 1), (5, 1), (2417, 1), (1232153449, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p2417 (nextP p1232153449 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p7307 : Nat.Prime 7307 :=
  prime_of_pratt 13 _ 2 [(2, 1), (13, 1), (281, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p13 (nextP p281 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p24517 : Nat.Prime 24517 :=
  prime_of_pratt 15 _ 5 [(2, 2), (3, 3), (227, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p227 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p58471012932973 : Nat.Prime 58471012932973 :=
  prime_of_pratt 46 _ 2 [(2, 2), (3, 1), (59, 1), (461, 1), (7307, 1), (24517, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p59 (nextP p461 (nextP p7307 (nextP p24517 (endP))))))) (by decide +kernel) (by decide +kernel)

private theorem p857 : Nat.Prime 857 :=
  prime_of_pratt 10 _ 3 [(2, 3), (107, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p107 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p15427 : Nat.Prime 15427 :=
  prime_of_pratt 14 _ 2 [(2, 1), (3, 2), (857, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p857 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p225299 : Nat.Prime 225299 :=
  prime_of_pratt 18 _ 2 [(2, 1), (127, 1), (887, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p127 (nextP p887 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p11627230793 : Nat.Prime 11627230793 :=
  prime_of_pratt 34 _ 3 [(2, 3), (6451, 1), (225299, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p6451 (nextP p225299 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p358746578887223 : Nat.Prime 358746578887223 :=
  prime_of_pratt 49 _ 5 [(2, 1), (15427, 1), (11627230793, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p15427 (nextP p11627230793 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p629288275613239038714753119371 : Nat.Prime 629288275613239038714753119371 :=
  prime_of_pratt 99 _ 2 [(2, 1), (3, 1), (5, 1), (58471012932973, 1), (358746578887223, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p58471012932973 (nextP p358746578887223 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p79290322727268118878058893040747 : Nat.Prime 79290322727268118878058893040747 :=
  prime_of_pratt 106 _ 3 [(2, 1), (3, 2), (7, 1), (629288275613239038714753119371, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p7 (nextP p629288275613239038714753119371 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p7992177738205979626491506950867720953545660121688631 : Nat.Prime 7992177738205979626491506950867720953545660121688631 :=
  prime_of_pratt 173 _ 7 [(2, 1), (5, 1), (7, 1), (71, 1), (227, 1), (89343446586991, 1), (79290322727268118878058893040747, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p7 (nextP p71 (nextP p227 (nextP p89343446586991 (nextP p79290322727268118878058893040747 (endP)))))))) (by decide +kernel) (by decide +kernel)

private theorem p1504073 : Nat.Prime 1504073 :=
  prime_of_pratt 21 _ 3 [(2, 3), (229, 1), (821, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p229 (nextP p821 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p20492753 : Nat.Prime 20492753 :=
  prime_of_pratt 25 _ 3 [(2, 4), (7, 1), (17, 1), (47, 1), (229, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p7 (nextP p17 (nextP p47 (nextP p229 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p2861 : Nat.Prime 2861 :=
  prime_of_pratt 12 _ 2 [(2, 2), (5, 1), (11, 1), (13, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p11 (nextP p13 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p809 : Nat.Prime 809 :=
  prime_of_pratt 10 _ 3 [(2, 3), (101, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p101 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p6473 : Nat.Prime 6473 :=
  prime_of_pratt 13 _ 3 [(2, 3), (809, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p809 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p1097821317841 : Nat.Prime 1097821317841 :=
  prime_of_pratt 40 _ 14 [(2, 4), (3, 1), (5, 1), (13, 1), (19, 1), (2861, 1), (6473, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p13 (nextP p19 (nextP p2861 (nextP p6473 (endP)))))))) (by decide +kernel) (by decide +kernel)

private theorem p59833457464970183 : Nat.Prime 59833457464970183 :=
  prime_of_pratt 56 _ 5 [(2, 1), (7, 1), (17, 1), (229, 1), (1097821317841, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p7 (nextP p17 (nextP p229 (nextP p1097821317841 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p27644251 : Nat.Prime 27644251 :=
  prime_of_pratt 25 _ 2 [(2, 1), (3, 1), (5, 3), (29, 1), (31, 1), (41, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p29 (nextP p31 (nextP p41 (endP))))))) (by decide +kernel) (by decide +kernel)

private theorem p136421 : Nat.Prime 136421 :=
  prime_of_pratt 18 _ 3 [(2, 2), (5, 1), (19, 1), (359, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p19 (nextP p359 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p19917467 : Nat.Prime 19917467 :=
  prime_of_pratt 25 _ 2 [(2, 1), (73, 1), (136421, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p73 (nextP p136421 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p16481 : Nat.Prime 16481 :=
  prime_of_pratt 15 _ 6 [(2, 5), (5, 1), (103, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p103 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p197773 : Nat.Prime 197773 :=
  prime_of_pratt 18 _ 2 [(2, 2), (3, 1), (16481, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p16481 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p677 : Nat.Prime 677 :=
  prime_of_pratt 10 _ 2 [(2, 2), (13, 2)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p13 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p5417 : Nat.Prime 5417 :=
  prime_of_pratt 13 _ 3 [(2, 3), (677, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p677 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p2220971 : Nat.Prime 2220971 :=
  prime_of_pratt 22 _ 6 [(2, 1), (5, 1), (41, 1), (5417, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p41 (nextP p5417 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p1199324341 : Nat.Prime 1199324341 :=
  prime_of_pratt 31 _ 2 [(2, 2), (3, 3), (5, 1), (2220971, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p2220971 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p4618440943201902735074770153 : Nat.Prime 4618440943201902735074770153 :=
  prime_of_pratt 92 _ 5 [(2, 3), (3, 1), (7, 1), (11, 1), (23, 2), (19917467, 1), (197773, 1), (1199324341, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p7 (nextP p11 (nextP p23 (nextP p19917467 (nextP p197773 (nextP p1199324341 (endP))))))))) (by decide +kernel) (by decide +kernel)

private theorem p467795120187583723534280000348743236593 : Nat.Prime 467795120187583723534280000348743236593 :=
  prime_of_pratt 129 _ 3 [(2, 4), (229, 1), (27644251, 1), (4618440943201902735074770153, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p229 (nextP p27644251 (nextP p4618440943201902735074770153 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p1399 : Nat.Prime 1399 :=
  prime_of_pratt 11 _ 13 [(2, 1), (3, 1), (233, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p233 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p135607 : Nat.Prime 135607 :=
  prime_of_pratt 18 _ 3 [(2, 1), (3, 1), (97, 1), (233, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p97 (nextP p233 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p622577 : Nat.Prime 622577 :=
  prime_of_pratt 20 _ 3 [(2, 4), (167, 1), (233, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p167 (nextP p233 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p1147621 : Nat.Prime 1147621 :=
  prime_of_pratt 21 _ 6 [(2, 2), (3, 1), (5, 1), (31, 1), (617, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p31 (nextP p617 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p445789 : Nat.Prime 445789 :=
  prime_of_pratt 19 _ 10 [(2, 2), (3, 2), (7, 1), (29, 1), (61, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p7 (nextP p29 (nextP p61 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p313 : Nat.Prime 313 :=
  prime_of_pratt 9 _ 10 [(2, 3), (3, 1), (13, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p13 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p4133 : Nat.Prime 4133 :=
  prime_of_pratt 13 _ 2 [(2, 2), (1033, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p1033 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p340721180537 : Nat.Prime 340721180537 :=
  prime_of_pratt 39 _ 3 [(2, 3), (11, 1), (41, 1), (73, 1), (313, 1), (4133, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p11 (nextP p41 (nextP p73 (nextP p313 (nextP p4133 (endP))))))) (by decide +kernel) (by decide +kernel)

private theorem p1087 : Nat.Prime 1087 :=
  prime_of_pratt 11 _ 3 [(2, 1), (3, 1), (181, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p181 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p18401 : Nat.Prime 18401 :=
  prime_of_pratt 15 _ 3 [(2, 5), (5, 2), (23, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p23 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p772843 : Nat.Prime 772843 :=
  prime_of_pratt 20 _ 2 [(2, 1), (3, 1), (7, 1), (18401, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p7 (nextP p18401 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p1362421 : Nat.Prime 1362421 :=
  prime_of_pratt 21 _ 10 [(2, 2), (3, 4), (5, 1), (29, 2)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p29 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p1886207025941644529 : Nat.Prime 1886207025941644529 :=
  prime_of_pratt 61 _ 3 [(2, 4), (103, 1), (1087, 1), (772843, 1), (1362421, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p103 (nextP p1087 (nextP p772843 (nextP p1362421 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p22502449819483819230971 : Nat.Prime 22502449819483819230971 :=
  prime_of_pratt 75 _ 2 [(2, 1), (5, 1), (1193, 1), (1886207025941644529, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p1193 (nextP p1886207025941644529 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p1729586057112292441473210838016372059864829552367799 : Nat.Prime 1729586057112292441473210838016372059864829552367799 :=
  prime_of_pratt 171 _ 3 [(2, 1), (3, 2), (11, 1), (17, 1), (131, 1), (1147621, 1), (445789, 1), (340721180537, 1), (22502449819483819230971, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p11 (nextP p17 (nextP p131 (nextP p1147621 (nextP p445789 (nextP p340721180537 (nextP p22502449819483819230971 (endP)))))))))) (by decide +kernel) (by decide +kernel)

private theorem p116868129879077600270344856324766260085066532853492178431 : Nat.Prime 116868129879077600270344856324766260085066532853492178431 :=
  prime_of_pratt 187 _ 11 [(2, 1), (5, 1), (29, 1), (233, 1), (1729586057112292441473210838016372059864829552367799, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p29 (nextP p233 (nextP p1729586057112292441473210838016372059864829552367799 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p479 : Nat.Prime 479 :=
  prime_of_pratt 9 _ 13 [(2, 1), (239, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p239 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p5737 : Nat.Prime 5737 :=
  prime_of_pratt 13 _ 5 [(2, 3), (3, 1), (239, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p239 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p176383 : Nat.Prime 176383 :=
  prime_of_pratt 18 _ 3 [(2, 1), (3, 2), (41, 1), (239, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p41 (nextP p239 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p2503 : Nat.Prime 2503 :=
  prime_of_pratt 12 _ 3 [(2, 1), (3, 2), (139, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p139 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p134000609 : Nat.Prime 134000609 :=
  prime_of_pratt 27 _ 11 [(2, 5), (7, 1), (239, 1), (2503, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p7 (nextP p239 (nextP p2503 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p4327 : Nat.Prime 4327 :=
  prime_of_pratt 13 _ 3 [(2, 1), (3, 1), (7, 1), (103, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p7 (nextP p103 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p1753 : Nat.Prime 1753 :=
  prime_of_pratt 11 _ 7 [(2, 3), (3, 1), (73, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p73 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p7013 : Nat.Prime 7013 :=
  prime_of_pratt 13 _ 2 [(2, 2), (1753, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p1753 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p546214519 : Nat.Prime 546214519 :=
  prime_of_pratt 30 _ 3 [(2, 1), (3, 2), (4327, 1), (7013, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p4327 (nextP p7013 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p19273 : Nat.Prime 19273 :=
  prime_of_pratt 15 _ 5 [(2, 3), (3, 1), (11, 1), (73, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p11 (nextP p73 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p36643 : Nat.Prime 36643 :=
  prime_of_pratt 16 _ 3 [(2, 1), (3, 1), (31, 1), (197, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p31 (nextP p197 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p1889 : Nat.Prime 1889 :=
  prime_of_pratt 11 _ 3 [(2, 5), (59, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p59 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p3779 : Nat.Prime 3779 :=
  prime_of_pratt 12 _ 2 [(2, 1), (1889, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p1889 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p7559 : Nat.Prime 7559 :=
  prime_of_pratt 13 _ 13 [(2, 1), (3779, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3779 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p18617 : Nat.Prime 18617 :=
  prime_of_pratt 15 _ 3 [(2, 3), (13, 1), (179, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p13 (nextP p179 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p1867 : Nat.Prime 1867 :=
  prime_of_pratt 11 _ 2 [(2, 1), (3, 1), (311, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p311 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p67213 : Nat.Prime 67213 :=
  prime_of_pratt 17 _ 2 [(2, 2), (3, 2), (1867, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p1867 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p45046959157 : Nat.Prime 45046959157 :=
  prime_of_pratt 36 _ 2 [(2, 2), (3, 2), (18617, 1), (67213, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p18617 (nextP p67213 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p27240797141421041 : Nat.Prime 27240797141421041 :=
  prime_of_pratt 55 _ 3 [(2, 4), (5, 1), (7559, 1), (45046959157, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p7559 (nextP p45046959157 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p54645039065690608247 : Nat.Prime 54645039065690608247 :=
  prime_of_pratt 66 _ 5 [(2, 1), (17, 1), (59, 1), (27240797141421041, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p17 (nextP p59 (nextP p27240797141421041 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p161135893658601063335775999629882191 : Nat.Prime 161135893658601063335775999629882191 :=
  prime_of_pratt 117 _ 3 [(2, 1), (3, 1), (5, 1), (7, 1), (59, 1), (337, 1), (19273, 1), (36643, 1), (54645039065690608247, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p7 (nextP p59 (nextP p337 (nextP p19273 (nextP p36643 (nextP p54645039065690608247 (endP)))))))))) (by decide +kernel) (by decide +kernel)

private theorem p7110008717824458123105014279253754096863768062879 : Nat.Prime 7110008717824458123105014279253754096863768062879 :=
  prime_of_pratt 163 _ 7 [(2, 1), (13, 2), (239, 1), (546214519, 1), (161135893658601063335775999629882191, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p13 (nextP p239 (nextP p546214519 (nextP p161135893658601063335775999629882191 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p11411 : Nat.Prime 11411 :=
  prime_of_pratt 14 _ 7 [(2, 1), (5, 1), (7, 1), (163, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p7 (nextP p163 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p22000409 : Nat.Prime 22000409 :=
  prime_of_pratt 25 _ 3 [(2, 3), (241, 1), (11411, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p241 (nextP p11411 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p1061 : Nat.Prime 1061 :=
  prime_of_pratt 11 _ 2 [(2, 2), (5, 1), (53, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p53 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p21221 : Nat.Prime 21221 :=
  prime_of_pratt 15 _ 2 [(2, 2), (5, 1), (1061, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p1061 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p6737 : Nat.Prime 6737 :=
  prime_of_pratt 13 _ 3 [(2, 4), (421, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p421 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p6949 : Nat.Prime 6949 :=
  prime_of_pratt 13 _ 2 [(2, 2), (3, 2), (193, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p193 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p93630827 : Nat.Prime 93630827 :=
  prime_of_pratt 27 _ 2 [(2, 1), (6737, 1), (6949, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p6737 (nextP p6949 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p547 : Nat.Prime 547 :=
  prime_of_pratt 10 _ 2 [(2, 1), (3, 1), (7, 1), (13, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p7 (nextP p13 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p540437 : Nat.Prime 540437 :=
  prime_of_pratt 20 _ 2 [(2, 2), (13, 1), (19, 1), (547, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p13 (nextP p19 (nextP p547 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p3242623 : Nat.Prime 3242623 :=
  prime_of_pratt 22 _ 3 [(2, 1), (3, 1), (540437, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p540437 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p8223291929 : Nat.Prime 8223291929 :=
  prime_of_pratt 33 _ 3 [(2, 3), (317, 1), (3242623, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p317 (nextP p3242623 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p1874910559813 : Nat.Prime 1874910559813 :=
  prime_of_pratt 41 _ 2 [(2, 2), (3, 1), (19, 1), (8223291929, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p19 (nextP p8223291929 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p11249463358879 : Nat.Prime 11249463358879 :=
  prime_of_pratt 44 _ 6 [(2, 1), (3, 1), (1874910559813, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p1874910559813 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p26012211786441160350193369 : Nat.Prime 26012211786441160350193369 :=
  prime_of_pratt 85 _ 19 [(2, 3), (3, 2), (7, 3), (93630827, 1), (11249463358879, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p7 (nextP p93630827 (nextP p11249463358879 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p401 : Nat.Prime 401 :=
  prime_of_pratt 9 _ 3 [(2, 4), (5, 2)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p34487 : Nat.Prime 34487 :=
  prime_of_pratt 16 _ 5 [(2, 1), (43, 1), (401, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p43 (nextP p401 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p607 : Nat.Prime 607 :=
  prime_of_pratt 10 _ 3 [(2, 1), (3, 1), (101, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p101 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p54631 : Nat.Prime 54631 :=
  prime_of_pratt 16 _ 6 [(2, 1), (3, 2), (5, 1), (607, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p607 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p1063 : Nat.Prime 1063 :=
  prime_of_pratt 11 _ 3 [(2, 1), (3, 2), (59, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p59 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p195593 : Nat.Prime 195593 :=
  prime_of_pratt 18 _ 3 [(2, 3), (23, 1), (1063, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p23 (nextP p1063 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p6042277 : Nat.Prime 6042277 :=
  prime_of_pratt 23 _ 2 [(2, 2), (3, 4), (17, 1), (1097, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p17 (nextP p1097 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p24169109 : Nat.Prime 24169109 :=
  prime_of_pratt 25 _ 2 [(2, 2), (6042277, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p6042277 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p156941 : Nat.Prime 156941 :=
  prime_of_pratt 18 _ 2 [(2, 2), (5, 1), (7, 1), (19, 1), (59, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p7 (nextP p19 (nextP p59 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p37038077 : Nat.Prime 37038077 :=
  prime_of_pratt 26 _ 2 [(2, 2), (59, 1), (156941, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p59 (nextP p156941 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p603681734184069586580090396931991 : Nat.Prime 603681734184069586580090396931991 :=
  prime_of_pratt 109 _ 21 [(2, 1), (3, 1), (5, 1), (61, 1), (34487, 1), (54631, 1), (195593, 1), (24169109, 1), (37038077, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p61 (nextP p34487 (nextP p54631 (nextP p195593 (nextP p24169109 (nextP p37038077 (endP)))))))))) (by decide +kernel) (by decide +kernel)

private theorem p160619474372352289412737508720216839225805656328990879953332340439 : Nat.Prime 160619474372352289412737508720216839225805656328990879953332340439 :=
  prime_of_pratt 217 _ 7 [(2, 1), (241, 1), (21221, 1), (26012211786441160350193369, 1), (603681734184069586580090396931991, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p241 (nextP p21221 (nextP p26012211786441160350193369 (nextP p603681734184069586580090396931991 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p54217 : Nat.Prime 54217 :=
  prime_of_pratt 16 _ 5 [(2, 3), (3, 3), (251, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p251 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p5881 : Nat.Prime 5881 :=
  prime_of_pratt 13 _ 31 [(2, 3), (3, 1), (5, 1), (7, 2)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p7 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p235241 : Nat.Prime 235241 :=
  prime_of_pratt 18 _ 3 [(2, 3), (5, 1), (5881, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p5881 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p127973 : Nat.Prime 127973 :=
  prime_of_pratt 17 _ 2 [(2, 2), (13, 1), (23, 1), (107, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p13 (nextP p23 (nextP p107 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p16124599 : Nat.Prime 16124599 :=
  prime_of_pratt 24 _ 3 [(2, 1), (3, 2), (7, 1), (127973, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p7 (nextP p127973 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p386990377 : Nat.Prime 386990377 :=
  prime_of_pratt 29 _ 5 [(2, 3), (3, 1), (16124599, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p16124599 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p301852494061 : Nat.Prime 301852494061 :=
  prime_of_pratt 39 _ 2 [(2, 2), (3, 1), (5, 1), (13, 1), (386990377, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p13 (nextP p386990377 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p178230287214063289511 : Nat.Prime 178230287214063289511 :=
  prime_of_pratt 68 _ 11 [(2, 1), (5, 1), (251, 1), (235241, 1), (301852494061, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p251 (nextP p235241 (nextP p301852494061 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p1901 : Nat.Prime 1901 :=
  prime_of_pratt 11 _ 2 [(2, 2), (5, 2), (19, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p19 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p582689 : Nat.Prime 582689 :=
  prime_of_pratt 20 _ 3 [(2, 5), (131, 1), (139, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p131 (nextP p139 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p64095791 : Nat.Prime 64095791 :=
  prime_of_pratt 26 _ 7 [(2, 1), (5, 1), (11, 1), (582689, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p11 (nextP p582689 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p7181151156516637 : Nat.Prime 7181151156516637 :=
  prime_of_pratt 53 _ 2 [(2, 2), (3, 3), (13, 1), (199, 1), (401, 1), (64095791, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p13 (nextP p199 (nextP p401 (nextP p64095791 (endP))))))) (by decide +kernel) (by decide +kernel)

private theorem p61676882198695257501367 : Nat.Prime 61676882198695257501367 :=
  prime_of_pratt 76 _ 5 [(2, 1), (3, 2), (251, 1), (1901, 1), (7181151156516637, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p251 (nextP p1901 (nextP p7181151156516637 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p40429 : Nat.Prime 40429 :=
  prime_of_pratt 16 _ 14 [(2, 2), (3, 2), (1123, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p1123 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p2678551 : Nat.Prime 2678551 :=
  prime_of_pratt 22 _ 3 [(2, 1), (3, 1), (5, 2), (7, 1), (2551, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p7 (nextP p2551 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p219647 : Nat.Prime 219647 :=
  prime_of_pratt 18 _ 15 [(2, 1), (7, 1), (29, 1), (541, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p7 (nextP p29 (nextP p541 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p51397399 : Nat.Prime 51397399 :=
  prime_of_pratt 26 _ 3 [(2, 1), (3, 2), (13, 1), (219647, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p13 (nextP p219647 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p200371782507468343957 : Nat.Prime 200371782507468343957 :=
  prime_of_pratt 68 _ 2 [(2, 2), (3, 2), (40429, 1), (2678551, 1), (51397399, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p40429 (nextP p2678551 (nextP p51397399 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p12070396178249893039969681 : Nat.Prime 12070396178249893039969681 :=
  prime_of_pratt 84 _ 13 [(2, 4), (3, 1), (5, 1), (251, 1), (200371782507468343957, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p251 (nextP p200371782507468343957 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p2328563701 : Nat.Prime 2328563701 :=
  prime_of_pratt 32 _ 2 [(2, 2), (3, 4), (5, 2), (23, 1), (29, 1), (431, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p23 (nextP p29 (nextP p431 (endP))))))) (by decide +kernel) (by decide +kernel)

private theorem p535006138814359 : Nat.Prime 535006138814359 :=
  prime_of_pratt 49 _ 3 [(2, 1), (3, 1), (149, 1), (257, 1), (2328563701, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p149 (nextP p257 (nextP p2328563701 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p7001 : Nat.Prime 7001 :=
  prime_of_pratt 13 _ 3 [(2, 3), (5, 3), (7, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p7 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p1050151 : Nat.Prime 1050151 :=
  prime_of_pratt 21 _ 7 [(2, 1), (3, 1), (5, 2), (7001, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p7001 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p9931 : Nat.Prime 9931 :=
  prime_of_pratt 14 _ 10 [(2, 1), (3, 1), (5, 1), (331, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p331 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p119173 : Nat.Prime 119173 :=
  prime_of_pratt 17 _ 2 [(2, 2), (3, 1), (9931, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p9931 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p1155685395246619182673033 : Nat.Prime 1155685395246619182673033 :=
  prime_of_pratt 80 _ 5 [(2, 3), (3, 2), (19, 2), (47, 1), (67, 1), (257, 1), (439, 1), (1050151, 1), (119173, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p19 (nextP p47 (nextP p67 (nextP p257 (nextP p439 (nextP p1050151 (nextP p119173 (endP)))))))))) (by decide +kernel) (by decide +kernel)

private theorem p3433 : Nat.Prime 3433 :=
  prime_of_pratt 12 _ 5 [(2, 3), (3, 1), (11, 1), (13, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p11 (nextP p13 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p347 : Nat.Prime 347 :=
  prime_of_pratt 9 _ 2 [(2, 1), (173, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p173 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p6247 : Nat.Prime 6247 :=
  prime_of_pratt 13 _ 5 [(2, 1), (3, 2), (347, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p347 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p691 : Nat.Prime 691 :=
  prime_of_pratt 10 _ 3 [(2, 1), (3, 1), (5, 1), (23, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p23 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p251257 : Nat.Prime 251257 :=
  prime_of_pratt 18 _ 7 [(2, 3), (3, 1), (19, 2), (29, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p19 (nextP p29 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p137737 : Nat.Prime 137737 :=
  prime_of_pratt 18 _ 5 [(2, 3), (3, 2), (1913, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p1913 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p171895777 : Nat.Prime 171895777 :=
  prime_of_pratt 28 _ 5 [(2, 5), (3, 1), (13, 1), (137737, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p13 (nextP p137737 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p764248624543 : Nat.Prime 764248624543 :=
  prime_of_pratt 40 _ 3 [(2, 1), (3, 2), (13, 1), (19, 1), (171895777, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p13 (nextP p19 (nextP p171895777 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p202251981553113810728084071 : Nat.Prime 202251981553113810728084071 :=
  prime_of_pratt 88 _ 3 [(2, 1), (3, 1), (5, 1), (11, 1), (31, 1), (149, 1), (691, 1), (251257, 1), (764248624543, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p11 (nextP p31 (nextP p149 (nextP p691 (nextP p251257 (nextP p764248624543 (endP)))))))))) (by decide +kernel) (by decide +kernel)

private theorem p374550598501810936581776630096313181393 : Nat.Prime 374550598501810936581776630096313181393 :=
  prime_of_pratt 129 _ 5 [(2, 4), (3, 1), (7, 1), (257, 1), (3433, 1), (6247, 1), (202251981553113810728084071, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p7 (nextP p257 (nextP p3433 (nextP p6247 (nextP p202251981553113810728084071 (endP)))))))) (by decide +kernel) (by decide +kernel)

private theorem p23671 : Nat.Prime 23671 :=
  prime_of_pratt 15 _ 3 [(2, 1), (3, 2), (5, 1), (263, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p263 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p3527 : Nat.Prime 3527 :=
  prime_of_pratt 12 _ 5 [(2, 1), (41, 1), (43, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p41 (nextP p43 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p1373 : Nat.Prime 1373 :=
  prime_of_pratt 11 _ 2 [(2, 2), (7, 3)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p7 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p16477 : Nat.Prime 16477 :=
  prime_of_pratt 15 _ 2 [(2, 2), (3, 1), (1373, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p1373 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p13572264529177 : Nat.Prime 13572264529177 :=
  prime_of_pratt 44 _ 5 [(2, 3), (3, 1), (37, 1), (263, 1), (3527, 1), (16477, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p37 (nextP p263 (nextP p3527 (nextP p16477 (endP))))))) (by decide +kernel) (by decide +kernel)

private theorem p6883 : Nat.Prime 6883 :=
  prime_of_pratt 13 _ 2 [(2, 1), (3, 1), (31, 1), (37, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p31 (nextP p37 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p3785651 : Nat.Prime 3785651 :=
  prime_of_pratt 22 _ 7 [(2, 1), (5, 2), (11, 1), (6883, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p11 (nextP p6883 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p7571303 : Nat.Prime 7571303 :=
  prime_of_pratt 23 _ 5 [(2, 1), (3785651, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3785651 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p196853879 : Nat.Prime 196853879 :=
  prime_of_pratt 28 _ 19 [(2, 1), (13, 1), (7571303, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p13 (nextP p7571303 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p13921 : Nat.Prime 13921 :=
  prime_of_pratt 14 _ 7 [(2, 5), (3, 1), (5, 1), (29, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p29 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p53299 : Nat.Prime 53299 :=
  prime_of_pratt 16 _ 2 [(2, 1), (3, 4), (7, 1), (47, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p7 (nextP p47 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p592096352443 : Nat.Prime 592096352443 :=
  prime_of_pratt 40 _ 2 [(2, 1), (3, 1), (7, 1), (19, 1), (13921, 1), (53299, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p7 (nextP p19 (nextP p13921 (nextP p53299 (endP))))))) (by decide +kernel) (by decide +kernel)

private theorem p120226360536848498024035943 : Nat.Prime 120226360536848498024035943 :=
  prime_of_pratt 87 _ 5 [(2, 1), (37, 1), (53, 1), (263, 1), (196853879, 1), (592096352443, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p37 (nextP p53 (nextP p263 (nextP p196853879 (nextP p592096352443 (endP))))))) (by decide +kernel) (by decide +kernel)

private theorem p22769 : Nat.Prime 22769 :=
  prime_of_pratt 15 _ 3 [(2, 4), (1423, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p1423 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p617189 : Nat.Prime 617189 :=
  prime_of_pratt 20 _ 2 [(2, 2), (11, 1), (13, 2), (83, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p11 (nextP p13 (nextP p83 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p172213 : Nat.Prime 172213 :=
  prime_of_pratt 18 _ 6 [(2, 2), (3, 1), (113, 1), (127, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p113 (nextP p127 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p880352857 : Nat.Prime 880352857 :=
  prime_of_pratt 30 _ 5 [(2, 3), (3, 2), (71, 1), (172213, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p71 (nextP p172213 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p183113394257 : Nat.Prime 183113394257 :=
  prime_of_pratt 38 _ 3 [(2, 4), (13, 1), (880352857, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p13 (nextP p880352857 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p23436039308327890533011 : Nat.Prime 23436039308327890533011 :=
  prime_of_pratt 75 _ 6 [(2, 1), (5, 1), (89, 1), (233, 1), (617189, 1), (183113394257, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p89 (nextP p233 (nextP p617189 (nextP p183113394257 (endP))))))) (by decide +kernel) (by decide +kernel)

private theorem p383725126655170964501315730676446647 : Nat.Prime 383725126655170964501315730676446647 :=
  prime_of_pratt 119 _ 5 [(2, 1), (13, 1), (103, 1), (263, 1), (1021, 1), (22769, 1), (23436039308327890533011, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p13 (nextP p103 (nextP p263 (nextP p1021 (nextP p22769 (nextP p23436039308327890533011 (endP)))))))) (by decide +kernel) (by decide +kernel)

private theorem p2141 : Nat.Prime 2141 :=
  prime_of_pratt 12 _ 2 [(2, 2), (5, 1), (107, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p107 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p13822297 : Nat.Prime 13822297 :=
  prime_of_pratt 24 _ 5 [(2, 3), (3, 1), (269, 1), (2141, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p269 (nextP p2141 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p1931 : Nat.Prime 1931 :=
  prime_of_pratt 11 _ 2 [(2, 1), (5, 1), (193, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p193 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p23173 : Nat.Prime 23173 :=
  prime_of_pratt 15 _ 5 [(2, 2), (3, 1), (1931, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p1931 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p68821 : Nat.Prime 68821 :=
  prime_of_pratt 17 _ 14 [(2, 2), (3, 1), (5, 1), (31, 1), (37, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p31 (nextP p37 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p1514063 : Nat.Prime 1514063 :=
  prime_of_pratt 21 _ 10 [(2, 1), (11, 1), (68821, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p11 (nextP p68821 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p48221 : Nat.Prime 48221 :=
  prime_of_pratt 16 _ 2 [(2, 2), (5, 1), (2411, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p2411 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p261936473 : Nat.Prime 261936473 :=
  prime_of_pratt 28 _ 3 [(2, 3), (7, 1), (97, 1), (48221, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p7 (nextP p97 (nextP p48221 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p690425252357051 : Nat.Prime 690425252357051 :=
  prime_of_pratt 50 _ 2 [(2, 1), (5, 2), (7, 1), (17, 1), (443, 1), (261936473, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p7 (nextP p17 (nextP p443 (nextP p261936473 (endP))))))) (by decide +kernel) (by decide +kernel)

private theorem p1425581775963810620189 : Nat.Prime 1425581775963810620189 :=
  prime_of_pratt 71 _ 2 [(2, 2), (11, 1), (167, 1), (281, 1), (690425252357051, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p11 (nextP p167 (nextP p281 (nextP p690425252357051 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p2851163551927621240379 : Nat.Prime 2851163551927621240379 :=
  prime_of_pratt 72 _ 2 [(2, 1), (1425581775963810620189, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p1425581775963810620189 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p3677 : Nat.Prime 3677 :=
  prime_of_pratt 12 _ 2 [(2, 2), (919, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p919 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p601 : Nat.Prime 601 :=
  prime_of_pratt 10 _ 7 [(2, 3), (3, 1), (5, 2)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p1553 : Nat.Prime 1553 :=
  prime_of_pratt 11 _ 3 [(2, 4), (97, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p97 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p5325712219 : Nat.Prime 5325712219 :=
  prime_of_pratt 33 _ 2 [(2, 1), (3, 2), (317, 1), (601, 1), (1553, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p317 (nextP p601 (nextP p1553 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p307451 : Nat.Prime 307451 :=
  prime_of_pratt 19 _ 7 [(2, 1), (5, 2), (11, 1), (13, 1), (43, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p11 (nextP p13 (nextP p43 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p659 : Nat.Prime 659 :=
  prime_of_pratt 10 _ 2 [(2, 1), (7, 1), (47, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p7 (nextP p47 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p1319 : Nat.Prime 1319 :=
  prime_of_pratt 11 _ 13 [(2, 1), (659, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p659 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p21647 : Nat.Prime 21647 :=
  prime_of_pratt 15 _ 5 [(2, 1), (79, 1), (137, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p79 (nextP p137 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p628152647 : Nat.Prime 628152647 :=
  prime_of_pratt 30 _ 5 [(2, 1), (11, 1), (1319, 1), (21647, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p11 (nextP p1319 (nextP p21647 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p285054211381848373 : Nat.Prime 285054211381848373 :=
  prime_of_pratt 58 _ 2 [(2, 2), (3, 2), (41, 1), (307451, 1), (628152647, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p41 (nextP p307451 (nextP p628152647 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p770331882906061372919508154795663 : Nat.Prime 770331882906061372919508154795663 :=
  prime_of_pratt 110 _ 12 [(2, 1), (3, 1), (23, 1), (3677, 1), (5325712219, 1), (285054211381848373, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p23 (nextP p3677 (nextP p5325712219 (nextP p285054211381848373 (endP))))))) (by decide +kernel) (by decide +kernel)

private theorem p68625988504811774259364670661552948915363901845035416371912463477873783063 : Nat.Prime 68625988504811774259364670661552948915363901845035416371912463477873783063 :=
  prime_of_pratt 246 _ 3 [(2, 1), (3, 1), (11, 1), (103, 1), (269, 1), (487, 1), (23173, 1), (1514063, 1), (2851163551927621240379, 1), (770331882906061372919508154795663, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p11 (nextP p103 (nextP p269 (nextP p487 (nextP p23173 (nextP p1514063 (nextP p2851163551927621240379 (nextP p770331882906061372919508154795663 (endP))))))))))) (by decide +kernel) (by decide +kernel)

private theorem p5527 : Nat.Prime 5527 :=
  prime_of_pratt 13 _ 5 [(2, 1), (3, 2), (307, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p307 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p22109 : Nat.Prime 22109 :=
  prime_of_pratt 15 _ 2 [(2, 2), (5527, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5527 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p15242475217 : Nat.Prime 15242475217 :=
  prime_of_pratt 34 _ 11 [(2, 4), (3, 1), (53, 1), (271, 1), (22109, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p53 (nextP p271 (nextP p22109 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p727183 : Nat.Prime 727183 :=
  prime_of_pratt 20 _ 3 [(2, 1), (3, 2), (71, 1), (569, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p71 (nextP p569 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p3407 : Nat.Prime 3407 :=
  prime_of_pratt 12 _ 5 [(2, 1), (13, 1), (131, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p13 (nextP p131 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p436097 : Nat.Prime 436097 :=
  prime_of_pratt 19 _ 3 [(2, 7), (3407, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3407 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p4663 : Nat.Prime 4663 :=
  prime_of_pratt 13 _ 3 [(2, 1), (3, 2), (7, 1), (37, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p7 (nextP p37 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p214499 : Nat.Prime 214499 :=
  prime_of_pratt 18 _ 2 [(2, 1), (23, 1), (4663, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p23 (nextP p4663 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p29401 : Nat.Prime 29401 :=
  prime_of_pratt 15 _ 13 [(2, 3), (3, 1), (5, 2), (7, 2)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p7 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p491 : Nat.Prime 491 :=
  prime_of_pratt 9 _ 2 [(2, 1), (5, 1), (7, 2)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p7 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p804259 : Nat.Prime 804259 :=
  prime_of_pratt 20 _ 2 [(2, 1), (3, 2), (7, 1), (13, 1), (491, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p7 (nextP p13 (nextP p491 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p106451721241 : Nat.Prime 106451721241 :=
  prime_of_pratt 37 _ 7 [(2, 3), (3, 1), (5, 1), (1103, 1), (804259, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p1103 (nextP p804259 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p3307 : Nat.Prime 3307 :=
  prime_of_pratt 12 _ 2 [(2, 1), (3, 1), (19, 1), (29, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p19 (nextP p29 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p13229 : Nat.Prime 13229 :=
  prime_of_pratt 14 _ 2 [(2, 2), (3307, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3307 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p70431197 : Nat.Prime 70431197 :=
  prime_of_pratt 27 _ 2 [(2, 2), (11, 3), (13229, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p11 (nextP p13229 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p5347 : Nat.Prime 5347 :=
  prime_of_pratt 13 _ 3 [(2, 1), (3, 5), (11, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p11 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p326562679 : Nat.Prime 326562679 :=
  prime_of_pratt 29 _ 3 [(2, 1), (3, 4), (13, 1), (29, 1), (5347, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p13 (nextP p29 (nextP p5347 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p146953205551 : Nat.Prime 146953205551 :=
  prime_of_pratt 38 _ 3 [(2, 1), (3, 2), (5, 2), (326562679, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p326562679 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p5653 : Nat.Prime 5653 :=
  prime_of_pratt 13 _ 5 [(2, 2), (3, 2), (157, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p157 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p3163 : Nat.Prime 3163 :=
  prime_of_pratt 12 _ 3 [(2, 1), (3, 1), (17, 1), (31, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p17 (nextP p31 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p75913 : Nat.Prime 75913 :=
  prime_of_pratt 17 _ 5 [(2, 3), (3, 1), (3163, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p3163 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p18023719939 : Nat.Prime 18023719939 :=
  prime_of_pratt 35 _ 2 [(2, 1), (3, 1), (7, 1), (5653, 1), (75913, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p7 (nextP p5653 (nextP p75913 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p38174238830803 : Nat.Prime 38174238830803 :=
  prime_of_pratt 46 _ 3 [(2, 1), (3, 1), (353, 1), (18023719939, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p353 (nextP p18023719939 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p790213628135575388966168143142483 : Nat.Prime 790213628135575388966168143142483 :=
  prime_of_pratt 110 _ 2 [(2, 1), (70431197, 1), (146953205551, 1), (38174238830803, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p70431197 (nextP p146953205551 (nextP p38174238830803 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p450122470065779747569067591270642666322821996987747 : Nat.Prime 450122470065779747569067591270642666322821996987747 :=
  prime_of_pratt 169 _ 2 [(2, 1), (7, 1), (13, 1), (29401, 1), (106451721241, 1), (790213628135575388966168143142483, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p7 (nextP p13 (nextP p29401 (nextP p106451721241 (nextP p790213628135575388966168143142483 (endP))))))) (by decide +kernel) (by decide +kernel)

private theorem p248927757868131890277330541567820045256364273970773286542188386932989391 : Nat.Prime 248927757868131890277330541567820045256364273970773286542188386932989391 :=
  prime_of_pratt 238 _ 7 [(2, 1), (3, 1), (5, 1), (271, 1), (727183, 1), (436097, 1), (214499, 1), (450122470065779747569067591270642666322821996987747, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p271 (nextP p727183 (nextP p436097 (nextP p214499 (nextP p450122470065779747569067591270642666322821996987747 (endP))))))))) (by decide +kernel) (by decide +kernel)

private theorem p277 : Nat.Prime 277 :=
  prime_of_pratt 9 _ 5 [(2, 2), (3, 1), (23, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p23 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p1121297 : Nat.Prime 1121297 :=
  prime_of_pratt 21 _ 3 [(2, 4), (11, 1), (23, 1), (277, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p11 (nextP p23 (nextP p277 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p2971 : Nat.Prime 2971 :=
  prime_of_pratt 12 _ 10 [(2, 1), (3, 3), (5, 1), (11, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p11 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p1619 : Nat.Prime 1619 :=
  prime_of_pratt 11 _ 2 [(2, 1), (809, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p809 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p12953 : Nat.Prime 12953 :=
  prime_of_pratt 14 _ 3 [(2, 3), (1619, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p1619 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p351856975891 : Nat.Prime 351856975891 :=
  prime_of_pratt 39 _ 10 [(2, 1), (3, 1), (5, 1), (7, 2), (17, 1), (1087, 1), (12953, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p7 (nextP p17 (nextP p1087 (nextP p12953 (endP)))))))) (by decide +kernel) (by decide +kernel)

private theorem p3079 : Nat.Prime 3079 :=
  prime_of_pratt 12 _ 6 [(2, 1), (3, 4), (19, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p19 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p653 : Nat.Prime 653 :=
  prime_of_pratt 10 _ 2 [(2, 2), (163, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p163 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p1307 : Nat.Prime 1307 :=
  prime_of_pratt 11 _ 2 [(2, 1), (653, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p653 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p10457 : Nat.Prime 10457 :=
  prime_of_pratt 14 _ 3 [(2, 3), (1307, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p1307 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p104147 : Nat.Prime 104147 :=
  prime_of_pratt 17 _ 2 [(2, 1), (7, 1), (43, 1), (173, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p7 (nextP p43 (nextP p173 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p33532316861411 : Nat.Prime 33532316861411 :=
  prime_of_pratt 45 _ 6 [(2, 1), (5, 1), (3079, 1), (10457, 1), (104147, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p3079 (nextP p10457 (nextP p104147 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p8047756046738641 : Nat.Prime 8047756046738641 :=
  prime_of_pratt 53 _ 22 [(2, 4), (3, 1), (5, 1), (33532316861411, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p33532316861411 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p31133636305610209482201109050392404721 : Nat.Prime 31133636305610209482201109050392404721 :=
  prime_of_pratt 125 _ 3 [(2, 4), (5, 1), (167, 1), (277, 1), (2971, 1), (351856975891, 1), (8047756046738641, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p167 (nextP p277 (nextP p2971 (nextP p351856975891 (nextP p8047756046738641 (endP)))))))) (by decide +kernel) (by decide +kernel)

private theorem p11777 : Nat.Prime 11777 :=
  prime_of_pratt 14 _ 3 [(2, 9), (23, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p23 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p70663 : Nat.Prime 70663 :=
  prime_of_pratt 17 _ 3 [(2, 1), (3, 1), (11777, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p11777 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p13469 : Nat.Prime 13469 :=
  prime_of_pratt 14 _ 2 [(2, 2), (7, 1), (13, 1), (37, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p7 (nextP p13 (nextP p37 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p1406443 : Nat.Prime 1406443 :=
  prime_of_pratt 21 _ 19 [(2, 1), (3, 1), (29, 1), (59, 1), (137, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p29 (nextP p59 (nextP p137 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p5625773 : Nat.Prime 5625773 :=
  prime_of_pratt 23 _ 2 [(2, 2), (1406443, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p1406443 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p56411628646189 : Nat.Prime 56411628646189 :=
  prime_of_pratt 46 _ 2 [(2, 2), (3, 1), (23, 1), (47, 1), (773, 1), (5625773, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p23 (nextP p47 (nextP p773 (nextP p5625773 (endP))))))) (by decide +kernel) (by decide +kernel)

private theorem p564116286461891 : Nat.Prime 564116286461891 :=
  prime_of_pratt 50 _ 2 [(2, 1), (5, 1), (56411628646189, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p56411628646189 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p4384198955124524473801 : Nat.Prime 4384198955124524473801 :=
  prime_of_pratt 72 _ 13 [(2, 3), (3, 1), (5, 2), (12953, 1), (564116286461891, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p12953 (nextP p564116286461891 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p43841989551245244738011 : Nat.Prime 43841989551245244738011 :=
  prime_of_pratt 76 _ 2 [(2, 1), (5, 1), (4384198955124524473801, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p4384198955124524473801 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p258642397682386324202806329643 : Nat.Prime 258642397682386324202806329643 :=
  prime_of_pratt 98 _ 2 [(2, 1), (3, 1), (73, 1), (13469, 1), (43841989551245244738011, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p73 (nextP p13469 (nextP p43841989551245244738011 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p6955979459776540052280934851589652278783 : Nat.Prime 6955979459776540052280934851589652278783 :=
  prime_of_pratt 133 _ 5 [(2, 1), (3, 1), (229, 1), (277, 1), (70663, 1), (258642397682386324202806329643, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p229 (nextP p277 (nextP p70663 (nextP p258642397682386324202806329643 (endP))))))) (by decide +kernel) (by decide +kernel)

private theorem p80929 : Nat.Prime 80929 :=
  prime_of_pratt 17 _ 19 [(2, 5), (3, 2), (281, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p281 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p2347 : Nat.Prime 2347 :=
  prime_of_pratt 12 _ 3 [(2, 1), (3, 1), (17, 1), (23, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p17 (nextP p23 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p8597 : Nat.Prime 8597 :=
  prime_of_pratt 14 _ 2 [(2, 2), (7, 1), (307, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p7 (nextP p307 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p68777 : Nat.Prime 68777 :=
  prime_of_pratt 17 _ 3 [(2, 3), (8597, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p8597 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p219881 : Nat.Prime 219881 :=
  prime_of_pratt 18 _ 3 [(2, 3), (5, 1), (23, 1), (239, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p23 (nextP p239 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p1759049 : Nat.Prime 1759049 :=
  prime_of_pratt 21 _ 3 [(2, 3), (219881, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p219881 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p523 : Nat.Prime 523 :=
  prime_of_pratt 10 _ 2 [(2, 1), (3, 2), (29, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p29 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p2437 : Nat.Prime 2437 :=
  prime_of_pratt 12 _ 2 [(2, 2), (3, 1), (7, 1), (29, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p7 (nextP p29 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p1973971 : Nat.Prime 1973971 :=
  prime_of_pratt 21 _ 2 [(2, 1), (3, 4), (5, 1), (2437, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p2437 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p2129 : Nat.Prime 2129 :=
  prime_of_pratt 12 _ 3 [(2, 4), (7, 1), (19, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p7 (nextP p19 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p195869 : Nat.Prime 195869 :=
  prime_of_pratt 18 _ 2 [(2, 2), (23, 1), (2129, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p23 (nextP p2129 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p1566953 : Nat.Prime 1566953 :=
  prime_of_pratt 21 _ 3 [(2, 3), (195869, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p195869 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p103418899 : Nat.Prime 103418899 :=
  prime_of_pratt 27 _ 2 [(2, 1), (3, 1), (11, 1), (1566953, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p11 (nextP p1566953 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p5689 : Nat.Prime 5689 :=
  prime_of_pratt 13 _ 11 [(2, 3), (3, 2), (79, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p79 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p78610603 : Nat.Prime 78610603 :=
  prime_of_pratt 27 _ 2 [(2, 1), (3, 1), (7, 2), (47, 1), (5689, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p7 (nextP p47 (nextP p5689 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p2311 : Nat.Prime 2311 :=
  prime_of_pratt 12 _ 3 [(2, 1), (3, 1), (5, 1), (7, 1), (11, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p7 (nextP p11 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p6803 : Nat.Prime 6803 :=
  prime_of_pratt 13 _ 2 [(2, 1), (19, 1), (179, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p19 (nextP p179 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p217697 : Nat.Prime 217697 :=
  prime_of_pratt 18 _ 3 [(2, 5), (6803, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p6803 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p10061955341 : Nat.Prime 10061955341 :=
  prime_of_pratt 34 _ 2 [(2, 2), (5, 1), (2311, 1), (217697, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p2311 (nextP p217697 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p1051 : Nat.Prime 1051 :=
  prime_of_pratt 11 _ 7 [(2, 1), (3, 1), (5, 2), (7, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p7 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p39181 : Nat.Prime 39181 :=
  prime_of_pratt 16 _ 6 [(2, 2), (3, 1), (5, 1), (653, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p653 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p5682733879 : Nat.Prime 5682733879 :=
  prime_of_pratt 33 _ 3 [(2, 1), (3, 1), (23, 1), (1051, 1), (39181, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p23 (nextP p1051 (nextP p39181 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p11308640419211 : Nat.Prime 11308640419211 :=
  prime_of_pratt 44 _ 2 [(2, 1), (5, 1), (199, 1), (5682733879, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p199 (nextP p5682733879 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p553257939931590624501532668312914957 : Nat.Prime 553257939931590624501532668312914957 :=
  prime_of_pratt 119 _ 2 [(2, 2), (7, 1), (47, 2), (78610603, 1), (10061955341, 1), (11308640419211, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p7 (nextP p47 (nextP p78610603 (nextP p10061955341 (nextP p11308640419211 (endP))))))) (by decide +kernel) (by decide +kernel)

private theorem p15240167076536751024694444599422873325979053977669207503 : Nat.Prime 15240167076536751024694444599422873325979053977669207503 :=
  prime_of_pratt 184 _ 3 [(2, 1), (3, 1), (43, 1), (523, 1), (1973971, 1), (103418899, 1), (553257939931590624501532668312914957, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p43 (nextP p523 (nextP p1973971 (nextP p103418899 (nextP p553257939931590624501532668312914957 (endP)))))))) (by decide +kernel) (by decide +kernel)

private theorem p87284905765345803271973974704721461974939706536426506321457765011277461 : Nat.Prime 87284905765345803271973974704721461974939706536426506321457765011277461 :=
  prime_of_pratt 236 _ 2 [(2, 2), (3, 2), (5, 1), (263, 1), (68777, 1), (1759049, 1), (15240167076536751024694444599422873325979053977669207503, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p263 (nextP p68777 (nextP p1759049 (nextP p15240167076536751024694444599422873325979053977669207503 (endP)))))))) (by decide +kernel) (by decide +kernel)

private theorem p48009215293052652841860443273079338843737271906291675944391068955229998769420319 : Nat.Prime 48009215293052652841860443273079338843737271906291675944391068955229998769420319 :=
  prime_of_pratt 265 _ 13 [(2, 1), (3, 1), (139, 1), (281, 1), (2347, 1), (87284905765345803271973974704721461974939706536426506321457765011277461, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p139 (nextP p281 (nextP p2347 (nextP p87284905765345803271973974704721461974939706536426506321457765011277461 (endP))))))) (by decide +kernel) (by decide +kernel)

private theorem p9623 : Nat.Prime 9623 :=
  prime_of_pratt 14 _ 5 [(2, 1), (17, 1), (283, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p17 (nextP p283 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p947 : Nat.Prime 947 :=
  prime_of_pratt 10 _ 2 [(2, 1), (11, 1), (43, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p11 (nextP p43 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p15973 : Nat.Prime 15973 :=
  prime_of_pratt 14 _ 7 [(2, 2), (3, 1), (11, 3)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p11 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p30252863 : Nat.Prime 30252863 :=
  prime_of_pratt 25 _ 5 [(2, 1), (947, 1), (15973, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p947 (nextP p15973 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p68492481833 : Nat.Prime 68492481833 :=
  prime_of_pratt 36 _ 3 [(2, 3), (283, 1), (30252863, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p283 (nextP p30252863 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p2749 : Nat.Prime 2749 :=
  prime_of_pratt 12 _ 6 [(2, 2), (3, 1), (229, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p229 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p20707 : Nat.Prime 20707 :=
  prime_of_pratt 15 _ 5 [(2, 1), (3, 1), (7, 1), (17, 1), (29, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p7 (nextP p17 (nextP p29 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p8443 : Nat.Prime 8443 :=
  prime_of_pratt 14 _ 2 [(2, 1), (3, 2), (7, 1), (67, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p7 (nextP p67 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p33773 : Nat.Prime 33773 :=
  prime_of_pratt 16 _ 2 [(2, 2), (8443, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p8443 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p67547 : Nat.Prime 67547 :=
  prime_of_pratt 17 _ 2 [(2, 1), (33773, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p33773 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p5076240679 : Nat.Prime 5076240679 :=
  prime_of_pratt 33 _ 3 [(2, 1), (3, 4), (19, 1), (29, 2), (37, 1), (53, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p19 (nextP p29 (nextP p37 (nextP p53 (endP))))))) (by decide +kernel) (by decide +kernel)

private theorem p389 : Nat.Prime 389 :=
  prime_of_pratt 9 _ 2 [(2, 2), (97, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p97 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p2011 : Nat.Prime 2011 :=
  prime_of_pratt 11 _ 3 [(2, 1), (3, 1), (5, 1), (67, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p67 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p241321 : Nat.Prime 241321 :=
  prime_of_pratt 18 _ 13 [(2, 3), (3, 1), (5, 1), (2011, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p2011 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p2753 : Nat.Prime 2753 :=
  prime_of_pratt 12 _ 3 [(2, 6), (43, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p43 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p14009 : Nat.Prime 14009 :=
  prime_of_pratt 14 _ 3 [(2, 3), (17, 1), (103, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p17 (nextP p103 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p68648863061 : Nat.Prime 68648863061 :=
  prime_of_pratt 36 _ 2 [(2, 2), (5, 1), (89, 1), (2753, 1), (14009, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p89 (nextP p2753 (nextP p14009 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p25777337511949012037 : Nat.Prime 25777337511949012037 :=
  prime_of_pratt 65 _ 2 [(2, 2), (389, 1), (241321, 1), (68648863061, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p389 (nextP p241321 (nextP p68648863061 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p1805701 : Nat.Prime 1805701 :=
  prime_of_pratt 21 _ 2 [(2, 2), (3, 1), (5, 2), (13, 1), (463, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p13 (nextP p463 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p3923 : Nat.Prime 3923 :=
  prime_of_pratt 12 _ 2 [(2, 1), (37, 1), (53, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p37 (nextP p53 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p23539 : Nat.Prime 23539 :=
  prime_of_pratt 15 _ 2 [(2, 1), (3, 1), (3923, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p3923 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p114823243 : Nat.Prime 114823243 :=
  prime_of_pratt 27 _ 3 [(2, 1), (3, 2), (271, 1), (23539, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p271 (nextP p23539 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p1163 : Nat.Prime 1163 :=
  prime_of_pratt 11 _ 5 [(2, 1), (7, 1), (83, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p7 (nextP p83 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p19259281 : Nat.Prime 19259281 :=
  prime_of_pratt 25 _ 13 [(2, 4), (3, 2), (5, 1), (23, 1), (1163, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p23 (nextP p1163 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p15972603400715763525533 : Nat.Prime 15972603400715763525533 :=
  prime_of_pratt 74 _ 2 [(2, 2), (1805701, 1), (114823243, 1), (19259281, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p1805701 (nextP p114823243 (nextP p19259281 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p88933936781827038585290501052663704749595737 : Nat.Prime 88933936781827038585290501052663704749595737 :=
  prime_of_pratt 146 _ 5 [(2, 3), (3, 3), (25777337511949012037, 1), (15972603400715763525533, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p25777337511949012037 (nextP p15972603400715763525533 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p23579543011798993222850893929565870383844167873851502677311057483194673 : Nat.Prime 23579543011798993222850893929565870383844167873851502677311057483194673 :=
  prime_of_pratt 234 _ 5 [(2, 4), (3, 1), (283, 1), (2749, 1), (20707, 1), (67547, 1), (5076240679, 1), (88933936781827038585290501052663704749595737, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p283 (nextP p2749 (nextP p20707 (nextP p67547 (nextP p5076240679 (nextP p88933936781827038585290501052663704749595737 (endP))))))))) (by decide +kernel) (by decide +kernel)

private theorem p5449 : Nat.Prime 5449 :=
  prime_of_pratt 13 _ 7 [(2, 3), (3, 1), (227, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p227 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p56377 : Nat.Prime 56377 :=
  prime_of_pratt 16 _ 5 [(2, 3), (3, 5), (29, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p29 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p493649414941 : Nat.Prime 493649414941 :=
  prime_of_pratt 39 _ 6 [(2, 2), (3, 1), (5, 1), (11, 1), (13267, 1), (56377, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p11 (nextP p13267 (nextP p56377 (endP))))))) (by decide +kernel) (by decide +kernel)

private theorem p40122362455616221971122353 : Nat.Prime 40122362455616221971122353 :=
  prime_of_pratt 86 _ 13 [(2, 4), (3, 1), (7, 1), (127, 1), (293, 1), (1193, 1), (5449, 1), (493649414941, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p7 (nextP p127 (nextP p293 (nextP p1193 (nextP p5449 (nextP p493649414941 (endP))))))))) (by decide +kernel) (by decide +kernel)

private theorem p9601 : Nat.Prime 9601 :=
  prime_of_pratt 14 _ 13 [(2, 7), (3, 1), (5, 2)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p15217 : Nat.Prime 15217 :=
  prime_of_pratt 14 _ 10 [(2, 4), (3, 1), (317, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p317 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p243473 : Nat.Prime 243473 :=
  prime_of_pratt 18 _ 3 [(2, 4), (15217, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p15217 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p631568963 : Nat.Prime 631568963 :=
  prime_of_pratt 30 _ 2 [(2, 1), (1297, 1), (243473, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p1297 (nextP p243473 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p447001 : Nat.Prime 447001 :=
  prime_of_pratt 19 _ 17 [(2, 3), (3, 1), (5, 3), (149, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p149 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p17628825439 : Nat.Prime 17628825439 :=
  prime_of_pratt 35 _ 6 [(2, 1), (3, 2), (7, 1), (313, 1), (447001, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p7 (nextP p313 (nextP p447001 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p6691 : Nat.Prime 6691 :=
  prime_of_pratt 13 _ 2 [(2, 1), (3, 1), (5, 1), (223, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p223 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p35317 : Nat.Prime 35317 :=
  prime_of_pratt 16 _ 5 [(2, 2), (3, 4), (109, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p109 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p19141 : Nat.Prime 19141 :=
  prime_of_pratt 15 _ 2 [(2, 2), (3, 1), (5, 1), (11, 1), (29, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p11 (nextP p29 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p229693 : Nat.Prime 229693 :=
  prime_of_pratt 18 _ 2 [(2, 2), (3, 1), (19141, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p19141 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p5191723315841 : Nat.Prime 5191723315841 :=
  prime_of_pratt 43 _ 3 [(2, 7), (5, 1), (35317, 1), (229693, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p35317 (nextP p229693 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p15493068035006290427 : Nat.Prime 15493068035006290427 :=
  prime_of_pratt 64 _ 2 [(2, 1), (223, 1), (6691, 1), (5191723315841, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p223 (nextP p6691 (nextP p5191723315841 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p14780386905396001067359 : Nat.Prime 14780386905396001067359 :=
  prime_of_pratt 74 _ 6 [(2, 1), (3, 2), (53, 1), (15493068035006290427, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p53 (nextP p15493068035006290427 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p180442244586967378942555625699 : Nat.Prime 180442244586967378942555625699 :=
  prime_of_pratt 98 _ 2 [(2, 1), (13, 2), (19, 1), (1901, 1), (14780386905396001067359, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p13 (nextP p19 (nextP p1901 (nextP p14780386905396001067359 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p192885174091227010763880464843388499197750316600779431 : Nat.Prime 192885174091227010763880464843388499197750316600779431 :=
  prime_of_pratt 178 _ 13 [(2, 1), (5, 1), (9601, 1), (631568963, 1), (17628825439, 1), (180442244586967378942555625699, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p9601 (nextP p631568963 (nextP p17628825439 (nextP p180442244586967378942555625699 (endP))))))) (by decide +kernel) (by decide +kernel)

private theorem p396645227028138890415611220710757921643910743103031701971222447 : Nat.Prime 396645227028138890415611220710757921643910743103031701971222447 :=
  prime_of_pratt 208 _ 3 [(2, 1), (3, 2), (13, 1), (89, 1), (293, 1), (337, 1), (192885174091227010763880464843388499197750316600779431, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p13 (nextP p89 (nextP p293 (nextP p337 (nextP p192885174091227010763880464843388499197750316600779431 (endP)))))))) (by decide +kernel) (by decide +kernel)

private theorem m3 : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ 2 ^ 3 - 1 :=
  noSquare 3 [(7, 1)] (nextP p7 (endP)) (by decide +kernel) (by decide +kernel)

private theorem m5 : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ 2 ^ 5 - 1 :=
  noSquare 5 [(31, 1)] (nextP p31 (endP)) (by decide +kernel) (by decide +kernel)

private theorem m7 : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ 2 ^ 7 - 1 :=
  noSquare 7 [(127, 1)] (nextP p127 (endP)) (by decide +kernel) (by decide +kernel)

private theorem m11 : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ 2 ^ 11 - 1 :=
  noSquare 11 [(23, 1), (89, 1)] (nextP p23 (nextP p89 (endP))) (by decide +kernel) (by decide +kernel)

private theorem m13 : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ 2 ^ 13 - 1 :=
  noSquare 13 [(8191, 1)] (nextP p8191 (endP)) (by decide +kernel) (by decide +kernel)

private theorem m17 : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ 2 ^ 17 - 1 :=
  noSquare 17 [(131071, 1)] (nextP p131071 (endP)) (by decide +kernel) (by decide +kernel)

private theorem m19 : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ 2 ^ 19 - 1 :=
  noSquare 19 [(524287, 1)] (nextP p524287 (endP)) (by decide +kernel) (by decide +kernel)

private theorem m23 : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ 2 ^ 23 - 1 :=
  noSquare 23 [(47, 1), (178481, 1)] (nextP p47 (nextP p178481 (endP))) (by decide +kernel) (by decide +kernel)

private theorem m29 : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ 2 ^ 29 - 1 :=
  noSquare 29 [(233, 1), (1103, 1), (2089, 1)] (nextP p233 (nextP p1103 (nextP p2089 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem m31 : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ 2 ^ 31 - 1 :=
  noSquare 31 [(2147483647, 1)] (nextP p2147483647 (endP)) (by decide +kernel) (by decide +kernel)

private theorem m37 : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ 2 ^ 37 - 1 :=
  noSquare 37 [(223, 1), (616318177, 1)] (nextP p223 (nextP p616318177 (endP))) (by decide +kernel) (by decide +kernel)

private theorem m41 : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ 2 ^ 41 - 1 :=
  noSquare 41 [(13367, 1), (164511353, 1)] (nextP p13367 (nextP p164511353 (endP))) (by decide +kernel) (by decide +kernel)

private theorem m43 : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ 2 ^ 43 - 1 :=
  noSquare 43 [(431, 1), (9719, 1), (2099863, 1)] (nextP p431 (nextP p9719 (nextP p2099863 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem m47 : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ 2 ^ 47 - 1 :=
  noSquare 47 [(2351, 1), (4513, 1), (13264529, 1)] (nextP p2351 (nextP p4513 (nextP p13264529 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem m53 : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ 2 ^ 53 - 1 :=
  noSquare 53 [(6361, 1), (69431, 1), (20394401, 1)] (nextP p6361 (nextP p69431 (nextP p20394401 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem m59 : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ 2 ^ 59 - 1 :=
  noSquare 59 [(179951, 1), (3203431780337, 1)] (nextP p179951 (nextP p3203431780337 (endP))) (by decide +kernel) (by decide +kernel)

private theorem m61 : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ 2 ^ 61 - 1 :=
  noSquare 61 [(2305843009213693951, 1)] (nextP p2305843009213693951 (endP)) (by decide +kernel) (by decide +kernel)

private theorem m67 : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ 2 ^ 67 - 1 :=
  noSquare 67 [(193707721, 1), (761838257287, 1)] (nextP p193707721 (nextP p761838257287 (endP))) (by decide +kernel) (by decide +kernel)

private theorem m71 : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ 2 ^ 71 - 1 :=
  noSquare 71 [(228479, 1), (48544121, 1), (212885833, 1)] (nextP p228479 (nextP p48544121 (nextP p212885833 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem m73 : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ 2 ^ 73 - 1 :=
  noSquare 73 [(439, 1), (2298041, 1), (9361973132609, 1)] (nextP p439 (nextP p2298041 (nextP p9361973132609 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem m79 : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ 2 ^ 79 - 1 :=
  noSquare 79 [(2687, 1), (202029703, 1), (1113491139767, 1)] (nextP p2687 (nextP p202029703 (nextP p1113491139767 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem m83 : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ 2 ^ 83 - 1 :=
  noSquare 83 [(167, 1), (57912614113275649087721, 1)] (nextP p167 (nextP p57912614113275649087721 (endP))) (by decide +kernel) (by decide +kernel)

private theorem m89 : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ 2 ^ 89 - 1 :=
  noSquare 89 [(618970019642690137449562111, 1)] (nextP p618970019642690137449562111 (endP)) (by decide +kernel) (by decide +kernel)

private theorem m97 : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ 2 ^ 97 - 1 :=
  noSquare 97 [(11447, 1), (13842607235828485645766393, 1)] (nextP p11447 (nextP p13842607235828485645766393 (endP))) (by decide +kernel) (by decide +kernel)

private theorem m101 : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ 2 ^ 101 - 1 :=
  noSquare 101 [(7432339208719, 1), (341117531003194129, 1)] (nextP p7432339208719 (nextP p341117531003194129 (endP))) (by decide +kernel) (by decide +kernel)

private theorem m103 : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ 2 ^ 103 - 1 :=
  noSquare 103 [(2550183799, 1), (3976656429941438590393, 1)] (nextP p2550183799 (nextP p3976656429941438590393 (endP))) (by decide +kernel) (by decide +kernel)

private theorem m107 : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ 2 ^ 107 - 1 :=
  noSquare 107 [(162259276829213363391578010288127, 1)] (nextP p162259276829213363391578010288127 (endP)) (by decide +kernel) (by decide +kernel)

private theorem m109 : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ 2 ^ 109 - 1 :=
  noSquare 109 [(745988807, 1), (870035986098720987332873, 1)] (nextP p745988807 (nextP p870035986098720987332873 (endP))) (by decide +kernel) (by decide +kernel)

private theorem m113 : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ 2 ^ 113 - 1 :=
  noSquare 113 [(3391, 1), (23279, 1), (65993, 1), (1868569, 1), (1066818132868207, 1)] (nextP p3391 (nextP p23279 (nextP p65993 (nextP p1868569 (nextP p1066818132868207 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem m127 : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ 2 ^ 127 - 1 :=
  noSquare 127 [(170141183460469231731687303715884105727, 1)] (nextP p170141183460469231731687303715884105727 (endP)) (by decide +kernel) (by decide +kernel)

private theorem m131 : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ 2 ^ 131 - 1 :=
  noSquare 131 [(263, 1), (10350794431055162386718619237468234569, 1)] (nextP p263 (nextP p10350794431055162386718619237468234569 (endP))) (by decide +kernel) (by decide +kernel)

private theorem m137 : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ 2 ^ 137 - 1 :=
  noSquare 137 [(32032215596496435569, 1), (5439042183600204290159, 1)] (nextP p32032215596496435569 (nextP p5439042183600204290159 (endP))) (by decide +kernel) (by decide +kernel)

private theorem m139 : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ 2 ^ 139 - 1 :=
  noSquare 139 [(5625767248687, 1), (123876132205208335762278423601, 1)] (nextP p5625767248687 (nextP p123876132205208335762278423601 (endP))) (by decide +kernel) (by decide +kernel)

private theorem m149 : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ 2 ^ 149 - 1 :=
  noSquare 149 [(86656268566282183151, 1), (8235109336690846723986161, 1)] (nextP p86656268566282183151 (nextP p8235109336690846723986161 (endP))) (by decide +kernel) (by decide +kernel)

private theorem m151 : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ 2 ^ 151 - 1 :=
  noSquare 151 [(18121, 1), (55871, 1), (165799, 1), (2332951, 1), (7289088383388253664437433, 1)] (nextP p18121 (nextP p55871 (nextP p165799 (nextP p2332951 (nextP p7289088383388253664437433 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem m157 : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ 2 ^ 157 - 1 :=
  noSquare 157 [(852133201, 1), (60726444167, 1), (1654058017289, 1), (2134387368610417, 1)] (nextP p852133201 (nextP p60726444167 (nextP p1654058017289 (nextP p2134387368610417 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem m163 : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ 2 ^ 163 - 1 :=
  noSquare 163 [(150287, 1), (704161, 1), (110211473, 1), (27669118297, 1), (36230454570129675721, 1)] (nextP p150287 (nextP p704161 (nextP p110211473 (nextP p27669118297 (nextP p36230454570129675721 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem m167 : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ 2 ^ 167 - 1 :=
  noSquare 167 [(2349023, 1), (79638304766856507377778616296087448490695649, 1)] (nextP p2349023 (nextP p79638304766856507377778616296087448490695649 (endP))) (by decide +kernel) (by decide +kernel)

private theorem m173 : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ 2 ^ 173 - 1 :=
  noSquare 173 [(730753, 1), (1505447, 1), (70084436712553223, 1), (155285743288572277679887, 1)] (nextP p730753 (nextP p1505447 (nextP p70084436712553223 (nextP p155285743288572277679887 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem m179 : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ 2 ^ 179 - 1 :=
  noSquare 179 [(359, 1), (1433, 1), (1489459109360039866456940197095433721664951999121, 1)] (nextP p359 (nextP p1433 (nextP p1489459109360039866456940197095433721664951999121 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem m181 : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ 2 ^ 181 - 1 :=
  noSquare 181 [(43441, 1), (1164193, 1), (7648337, 1), (7923871097285295625344647665764672671, 1)] (nextP p43441 (nextP p1164193 (nextP p7648337 (nextP p7923871097285295625344647665764672671 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem m191 : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ 2 ^ 191 - 1 :=
  noSquare 191 [(383, 1), (7068569257, 1), (39940132241, 1), (332584516519201, 1), (87274497124602996457, 1)] (nextP p383 (nextP p7068569257 (nextP p39940132241 (nextP p332584516519201 (nextP p87274497124602996457 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem m193 : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ 2 ^ 193 - 1 :=
  noSquare 193 [(13821503, 1), (61654440233248340616559, 1), (14732265321145317331353282383, 1)] (nextP p13821503 (nextP p61654440233248340616559 (nextP p14732265321145317331353282383 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem m197 : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ 2 ^ 197 - 1 :=
  noSquare 197 [(7487, 1), (26828803997912886929710867041891989490486893845712448833, 1)] (nextP p7487 (nextP p26828803997912886929710867041891989490486893845712448833 (endP))) (by decide +kernel) (by decide +kernel)

private theorem m199 : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ 2 ^ 199 - 1 :=
  noSquare 199 [(164504919713, 1), (4884164093883941177660049098586324302977543600799, 1)] (nextP p164504919713 (nextP p4884164093883941177660049098586324302977543600799 (endP))) (by decide +kernel) (by decide +kernel)

private theorem m211 : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ 2 ^ 211 - 1 :=
  noSquare 211 [(15193, 1), (60272956433838849161, 1), (3593875704495823757388199894268773153439, 1)] (nextP p15193 (nextP p60272956433838849161 (nextP p3593875704495823757388199894268773153439 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem m223 : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ 2 ^ 223 - 1 :=
  noSquare 223 [(18287, 1), (196687, 1), (1466449, 1), (2916841, 1), (1469495262398780123809, 1), (596242599987116128415063, 1)] (nextP p18287 (nextP p196687 (nextP p1466449 (nextP p2916841 (nextP p1469495262398780123809 (nextP p596242599987116128415063 (endP))))))) (by decide +kernel) (by decide +kernel)

private theorem m227 : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ 2 ^ 227 - 1 :=
  noSquare 227 [(26986333437777017, 1), (7992177738205979626491506950867720953545660121688631, 1)] (nextP p26986333437777017 (nextP p7992177738205979626491506950867720953545660121688631 (endP))) (by decide +kernel) (by decide +kernel)

private theorem m229 : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ 2 ^ 229 - 1 :=
  noSquare 229 [(1504073, 1), (20492753, 1), (59833457464970183, 1), (467795120187583723534280000348743236593, 1)] (nextP p1504073 (nextP p20492753 (nextP p59833457464970183 (nextP p467795120187583723534280000348743236593 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem m233 : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ 2 ^ 233 - 1 :=
  noSquare 233 [(1399, 1), (135607, 1), (622577, 1), (116868129879077600270344856324766260085066532853492178431, 1)] (nextP p1399 (nextP p135607 (nextP p622577 (nextP p116868129879077600270344856324766260085066532853492178431 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem m239 : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ 2 ^ 239 - 1 :=
  noSquare 239 [(479, 1), (1913, 1), (5737, 1), (176383, 1), (134000609, 1), (7110008717824458123105014279253754096863768062879, 1)] (nextP p479 (nextP p1913 (nextP p5737 (nextP p176383 (nextP p134000609 (nextP p7110008717824458123105014279253754096863768062879 (endP))))))) (by decide +kernel) (by decide +kernel)

private theorem m241 : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ 2 ^ 241 - 1 :=
  noSquare 241 [(22000409, 1), (160619474372352289412737508720216839225805656328990879953332340439, 1)] (nextP p22000409 (nextP p160619474372352289412737508720216839225805656328990879953332340439 (endP))) (by decide +kernel) (by decide +kernel)

private theorem m251 : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ 2 ^ 251 - 1 :=
  noSquare 251 [(503, 1), (54217, 1), (178230287214063289511, 1), (61676882198695257501367, 1), (12070396178249893039969681, 1)] (nextP p503 (nextP p54217 (nextP p178230287214063289511 (nextP p61676882198695257501367 (nextP p12070396178249893039969681 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem m257 : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ 2 ^ 257 - 1 :=
  noSquare 257 [(535006138814359, 1), (1155685395246619182673033, 1), (374550598501810936581776630096313181393, 1)] (nextP p535006138814359 (nextP p1155685395246619182673033 (nextP p374550598501810936581776630096313181393 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem m263 : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ 2 ^ 263 - 1 :=
  noSquare 263 [(23671, 1), (13572264529177, 1), (120226360536848498024035943, 1), (383725126655170964501315730676446647, 1)] (nextP p23671 (nextP p13572264529177 (nextP p120226360536848498024035943 (nextP p383725126655170964501315730676446647 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem m269 : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ 2 ^ 269 - 1 :=
  noSquare 269 [(13822297, 1), (68625988504811774259364670661552948915363901845035416371912463477873783063, 1)] (nextP p13822297 (nextP p68625988504811774259364670661552948915363901845035416371912463477873783063 (endP))) (by decide +kernel) (by decide +kernel)

private theorem m271 : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ 2 ^ 271 - 1 :=
  noSquare 271 [(15242475217, 1), (248927757868131890277330541567820045256364273970773286542188386932989391, 1)] (nextP p15242475217 (nextP p248927757868131890277330541567820045256364273970773286542188386932989391 (endP))) (by decide +kernel) (by decide +kernel)

private theorem m277 : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ 2 ^ 277 - 1 :=
  noSquare 277 [(1121297, 1), (31133636305610209482201109050392404721, 1), (6955979459776540052280934851589652278783, 1)] (nextP p1121297 (nextP p31133636305610209482201109050392404721 (nextP p6955979459776540052280934851589652278783 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem m281 : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ 2 ^ 281 - 1 :=
  noSquare 281 [(80929, 1), (48009215293052652841860443273079338843737271906291675944391068955229998769420319, 1)] (nextP p80929 (nextP p48009215293052652841860443273079338843737271906291675944391068955229998769420319 (endP))) (by decide +kernel) (by decide +kernel)

private theorem m283 : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ 2 ^ 283 - 1 :=
  noSquare 283 [(9623, 1), (68492481833, 1), (23579543011798993222850893929565870383844167873851502677311057483194673, 1)] (nextP p9623 (nextP p68492481833 (nextP p23579543011798993222850893929565870383844167873851502677311057483194673 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem m293 : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ 2 ^ 293 - 1 :=
  noSquare 293 [(40122362455616221971122353, 1), (396645227028138890415611220710757921643910743103031701971222447, 1)] (nextP p40122362455616221971122353 (nextP p396645227028138890415611220710757921643910743103031701971222447 (endP))) (by decide +kernel) (by decide +kernel)

end Mersenne273976

open Mersenne273976

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_mo_273976_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro n q p hn hp hlo _ hprime _ _ _ _ hord hd
  have hsq : p ^ 2 ∣ 2 ^ n - 1 := dvd_trans (pow_dvd_pow p (by omega : 2 ≤ orderOf (p : ZMod q))) hd
  let exps : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293]
  have table : (List.range 301).all (fun k => decide (k.Prime → 3 ≤ k → k ∈ exps)) = true := by
    unfold exps
    decide +kernel
  have hmem : n ∈ exps := of_decide_eq_true (List.all_eq_true.mp table n (List.mem_range.mpr (by omega))) hp hlo
  simp only [exps, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact m3 p hprime hsq
  · exact m5 p hprime hsq
  · exact m7 p hprime hsq
  · exact m11 p hprime hsq
  · exact m13 p hprime hsq
  · exact m17 p hprime hsq
  · exact m19 p hprime hsq
  · exact m23 p hprime hsq
  · exact m29 p hprime hsq
  · exact m31 p hprime hsq
  · exact m37 p hprime hsq
  · exact m41 p hprime hsq
  · exact m43 p hprime hsq
  · exact m47 p hprime hsq
  · exact m53 p hprime hsq
  · exact m59 p hprime hsq
  · exact m61 p hprime hsq
  · exact m67 p hprime hsq
  · exact m71 p hprime hsq
  · exact m73 p hprime hsq
  · exact m79 p hprime hsq
  · exact m83 p hprime hsq
  · exact m89 p hprime hsq
  · exact m97 p hprime hsq
  · exact m101 p hprime hsq
  · exact m103 p hprime hsq
  · exact m107 p hprime hsq
  · exact m109 p hprime hsq
  · exact m113 p hprime hsq
  · exact m127 p hprime hsq
  · exact m131 p hprime hsq
  · exact m137 p hprime hsq
  · exact m139 p hprime hsq
  · exact m149 p hprime hsq
  · exact m151 p hprime hsq
  · exact m157 p hprime hsq
  · exact m163 p hprime hsq
  · exact m167 p hprime hsq
  · exact m173 p hprime hsq
  · exact m179 p hprime hsq
  · exact m181 p hprime hsq
  · exact m191 p hprime hsq
  · exact m193 p hprime hsq
  · exact m197 p hprime hsq
  · exact m199 p hprime hsq
  · exact m211 p hprime hsq
  · exact m223 p hprime hsq
  · exact m227 p hprime hsq
  · exact m229 p hprime hsq
  · exact m233 p hprime hsq
  · exact m239 p hprime hsq
  · exact m241 p hprime hsq
  · exact m251 p hprime hsq
  · exact m257 p hprime hsq
  · exact m263 p hprime hsq
  · exact m269 p hprime hsq
  · exact m271 p hprime hsq
  · exact m277 p hprime hsq
  · exact m281 p hprime hsq
  · exact m283 p hprime hsq
  · exact m293 p hprime hsq
