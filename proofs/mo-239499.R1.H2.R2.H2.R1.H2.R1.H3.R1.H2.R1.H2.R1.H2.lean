import OMAReductions.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy, @wholien
-- Pratt verifier adapted from @bigdegenenergy's
-- proofs/mo-239499.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.lean.
-- Factor candidates: Cunningham Project table 2+, rows 746L and 746M.
-- https://homes.cerias.purdue.edu/~ssw/cun/pmain1126a.txt
namespace OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2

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
private theorem p41 : Nat.Prime 41 := by norm_num
private theorem p43 : Nat.Prime 43 := by norm_num
private theorem p47 : Nat.Prime 47 := by norm_num
private theorem p53 : Nat.Prime 53 := by norm_num
private theorem p59 : Nat.Prime 59 := by norm_num
private theorem p67 : Nat.Prime 67 := by norm_num
private theorem p73 : Nat.Prime 73 := by norm_num
private theorem p83 : Nat.Prime 83 := by norm_num
private theorem p97 : Nat.Prime 97 := by norm_num
private theorem p373 : Nat.Prime 373 :=
  prime_of_pratt 9 _ 2 [(2, 2), (3, 1), (31, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p31 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p1493 : Nat.Prime 1493 :=
  prime_of_pratt 11 _ 2 [(2, 2), (373, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p373 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p137 : Nat.Prime 137 :=
  prime_of_pratt 8 _ 3 [(2, 3), (17, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p17 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p163 : Nat.Prime 163 :=
  prime_of_pratt 8 _ 2 [(2, 1), (3, 4)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p653 : Nat.Prime 653 :=
  prime_of_pratt 10 _ 2 [(2, 2), (163, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p163 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p167 : Nat.Prime 167 :=
  prime_of_pratt 8 _ 5 [(2, 1), (83, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p83 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p2339 : Nat.Prime 2339 :=
  prime_of_pratt 12 _ 2 [(2, 1), (7, 1), (167, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p7 (nextP p167 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p3494467 : Nat.Prime 3494467 :=
  prime_of_pratt 22 _ 2 [(2, 1), (3, 2), (83, 1), (2339, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p83 (nextP p2339 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p6996402304983061 : Nat.Prime 6996402304983061 :=
  prime_of_pratt 53 _ 6 [(2, 2), (3, 1), (5, 1), (137, 1), (373, 1), (653, 1), (3494467, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p137 (nextP p373 (nextP p653 (nextP p3494467 (endP)))))))) (by decide +kernel) (by decide +kernel)

private theorem p6491 : Nat.Prime 6491 :=
  prime_of_pratt 13 _ 2 [(2, 1), (5, 1), (11, 1), (59, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p11 (nextP p59 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p10856405213 : Nat.Prime 10856405213 :=
  prime_of_pratt 34 _ 3 [(2, 2), (19, 1), (59, 1), (373, 1), (6491, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p19 (nextP p59 (nextP p373 (nextP p6491 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p613 : Nat.Prime 613 :=
  prime_of_pratt 10 _ 2 [(2, 2), (3, 2), (17, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p17 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p941 : Nat.Prime 941 :=
  prime_of_pratt 10 _ 2 [(2, 2), (5, 1), (47, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p47 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p5647 : Nat.Prime 5647 :=
  prime_of_pratt 13 _ 3 [(2, 1), (3, 1), (941, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p941 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p7165601 : Nat.Prime 7165601 :=
  prime_of_pratt 23 _ 15 [(2, 5), (5, 2), (13, 2), (53, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p13 (nextP p53 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p14331203 : Nat.Prime 14331203 :=
  prime_of_pratt 24 _ 2 [(2, 1), (7165601, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p7165601 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p1951 : Nat.Prime 1951 :=
  prime_of_pratt 11 _ 3 [(2, 1), (3, 1), (5, 2), (13, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p13 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p897461 : Nat.Prime 897461 :=
  prime_of_pratt 20 _ 2 [(2, 2), (5, 1), (23, 1), (1951, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p23 (nextP p1951 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p51446783102333 : Nat.Prime 51446783102333 :=
  prime_of_pratt 46 _ 2 [(2, 2), (14331203, 1), (897461, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p14331203 (nextP p897461 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p3187 : Nat.Prime 3187 :=
  prime_of_pratt 12 _ 2 [(2, 1), (3, 3), (59, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p59 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p81001 : Nat.Prime 81001 :=
  prime_of_pratt 17 _ 11 [(2, 3), (3, 4), (5, 3)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p44773 : Nat.Prime 44773 :=
  prime_of_pratt 16 _ 5 [(2, 2), (3, 1), (7, 1), (13, 1), (41, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p7 (nextP p13 (nextP p41 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p10075715921 : Nat.Prime 10075715921 :=
  prime_of_pratt 34 _ 6 [(2, 4), (5, 1), (29, 1), (97, 1), (44773, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p29 (nextP p97 (nextP p44773 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p157 : Nat.Prime 157 :=
  prime_of_pratt 8 _ 5 [(2, 2), (3, 1), (13, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p13 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p293 : Nat.Prime 293 :=
  prime_of_pratt 9 _ 2 [(2, 2), (73, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p73 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p9871 : Nat.Prime 9871 :=
  prime_of_pratt 14 _ 3 [(2, 1), (3, 1), (5, 1), (7, 1), (47, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p7 (nextP p47 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p1265955751 : Nat.Prime 1265955751 :=
  prime_of_pratt 31 _ 14 [(2, 1), (3, 3), (5, 3), (19, 1), (9871, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p19 (nextP p9871 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p349411383010507 : Nat.Prime 349411383010507 :=
  prime_of_pratt 49 _ 2 [(2, 1), (3, 1), (157, 1), (293, 1), (1265955751, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p157 (nextP p293 (nextP p1265955751 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p103 : Nat.Prime 103 :=
  prime_of_pratt 7 _ 5 [(2, 1), (3, 1), (17, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p17 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p877 : Nat.Prime 877 :=
  prime_of_pratt 10 _ 2 [(2, 2), (3, 1), (73, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p73 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p23761 : Nat.Prime 23761 :=
  prime_of_pratt 15 _ 7 [(2, 4), (3, 3), (5, 1), (11, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p11 (endP))))) (by decide +kernel) (by decide +kernel)

private theorem p173 : Nat.Prime 173 :=
  prime_of_pratt 8 _ 2 [(2, 2), (43, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p43 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p347 : Nat.Prime 347 :=
  prime_of_pratt 9 _ 2 [(2, 1), (173, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p173 (endP))) (by decide +kernel) (by decide +kernel)

private theorem p181 : Nat.Prime 181 :=
  prime_of_pratt 8 _ 2 [(2, 2), (3, 2), (5, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p1053421 : Nat.Prime 1053421 :=
  prime_of_pratt 21 _ 6 [(2, 2), (3, 1), (5, 1), (97, 1), (181, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (nextP p97 (nextP p181 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p13757 : Nat.Prime 13757 :=
  prime_of_pratt 14 _ 2 [(2, 2), (19, 1), (181, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p19 (nextP p181 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p751 : Nat.Prime 751 :=
  prime_of_pratt 10 _ 3 [(2, 1), (3, 1), (5, 3)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p5 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p4507 : Nat.Prime 4507 :=
  prime_of_pratt 13 _ 2 [(2, 1), (3, 1), (751, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p751 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p27043 : Nat.Prime 27043 :=
  prime_of_pratt 15 _ 2 [(2, 1), (3, 1), (4507, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p4507 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p2976244409 : Nat.Prime 2976244409 :=
  prime_of_pratt 32 _ 3 [(2, 3), (13757, 1), (27043, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p13757 (nextP p27043 (endP)))) (by decide +kernel) (by decide +kernel)

private theorem p298092192941655663743 : Nat.Prime 298092192941655663743 :=
  prime_of_pratt 69 _ 5 [(2, 1), (137, 1), (347, 1), (1053421, 1), (2976244409, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p137 (nextP p347 (nextP p1053421 (nextP p2976244409 (endP)))))) (by decide +kernel) (by decide +kernel)

private theorem p1103959148965448509169614606248578773 : Nat.Prime 1103959148965448509169614606248578773 :=
  prime_of_pratt 120 _ 6 [(2, 2), (3, 2), (7, 1), (41, 1), (103, 1), (167, 1), (877, 1), (23761, 1), (298092192941655663743, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p7 (nextP p41 (nextP p103 (nextP p167 (nextP p877 (nextP p23761 (nextP p298092192941655663743 (endP)))))))))) (by decide +kernel) (by decide +kernel)

private theorem p117504538593074400427737928388882587654502667373845200897650126031087933453 : Nat.Prime 117504538593074400427737928388882587654502667373845200897650126031087933453 :=
  prime_of_pratt 247 _ 2 [(2, 2), (19, 1), (23, 1), (67, 1), (3187, 1), (81001, 1), (10075715921, 1), (349411383010507, 1), (1103959148965448509169614606248578773, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p19 (nextP p23 (nextP p67 (nextP p3187 (nextP p81001 (nextP p10075715921 (nextP p349411383010507 (nextP p1103959148965448509169614606248578773 (endP)))))))))) (by decide +kernel) (by decide +kernel)

private theorem p35993126664437718810407630916759088734323436637974385714486768965109218225994573424912131172711081 : Nat.Prime 35993126664437718810407630916759088734323436637974385714486768965109218225994573424912131172711081 :=
  prime_of_pratt 325 _ 3 [(2, 3), (5, 1), (43, 1), (613, 1), (5647, 1), (51446783102333, 1), (117504538593074400427737928388882587654502667373845200897650126031087933453, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p5 (nextP p43 (nextP p613 (nextP p5647 (nextP p51446783102333 (nextP p117504538593074400427737928388882587654502667373845200897650126031087933453 (endP)))))))) (by decide +kernel) (by decide +kernel)

private theorem p1772157584450255523349230115817550492923148726307306855038470556766117468575068817148973690419602784117 : Nat.Prime 1772157584450255523349230115817550492923148726307306855038470556766117468575068817148973690419602784117 :=
  prime_of_pratt 340 _ 6 [(2, 2), (3, 1), (11, 1), (373, 1), (35993126664437718810407630916759088734323436637974385714486768965109218225994573424912131172711081, 1)]
    (by decide) (by decide) (by decide +kernel)
    (nextP p2 (nextP p3 (nextP p11 (nextP p373 (nextP p35993126664437718810407630916759088734323436637974385714486768965109218225994573424912131172711081 (endP)))))) (by decide +kernel) (by decide +kernel)

end OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2
open OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2

theorem OMA.solution : OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro r hr h8
  have avoid (p : ℕ) (hp : p.Prime) (h : p % 8 ≠ 1) (hd : r ∣ p) : False :=
    h ((Nat.prime_dvd_prime_iff_eq hr hp).mp hd ▸ h8)
  constructor
  · intro hd
    rw [show 2^373 - 2^187 + 1 = 5 * (1493 * (6996402304983061 * 368369611799940446768423995249736531020438623110694148118590026541052243923101573202476429301)) by decide +kernel] at hd
    rcases hr.dvd_mul.mp hd with a|hd
    · exact (avoid 5 (by norm_num) (by decide) a).elim
    rcases hr.dvd_mul.mp hd with a|hd
    · exact (avoid _ p1493 (by decide) a).elim
    rcases hr.dvd_mul.mp hd with a|hd
    · exact (avoid _ p6996402304983061 (by decide) a).elim
    exact hd
  · intro hd
    rw [show 2^373 + 2^187 + 1 = 10856405213 * 1772157584450255523349230115817550492923148726307306855038470556766117468575068817148973690419602784117 by decide +kernel] at hd
    exact (hr.dvd_mul.mp hd).elim (avoid _ p10856405213 (by decide))
      (avoid _ p1772157584450255523349230115817550492923148726307306855038470556766117468575068817148973690419602784117 (by decide))
