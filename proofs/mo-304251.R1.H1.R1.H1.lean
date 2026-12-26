import OMAReductions.R_mo_304251_R1_H1_R1

-- Step mo-304251.R1.H1.R1.H1: hypothesis H1 of reduction mo-304251.R1.H1.R1
-- Credit: @wholien
-- H1 := ∀ k m : ℕ, k ≤ 300 → 10 ≤ k → Even k → ¬ Nat.Prime (k - 1) →     k + 5 ≤ m → 2 * (m + 1) ^ 2 < k ^ 4 →     6 ∣ Nat.choose (k + m + 1) (2 * k + 1) →     (m - k) * (m + k + 2) ∣ Nat.descFactorial (3 * k + 1) k →     OMA.S_mo_304251.racahSum k m ≠ 0

open Finset

-- Coefficients in the shifted square basis of the parent reduction. We cancel
-- the common positive falling factorial before doing any modular arithmetic.
private def oddProd (k r : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => oddProd k r i * (2*k + 2*(r+i) + 3)

private def coeffR (k r : ℕ) : ℕ :=
  let d := k / 2
  k.descFactorial (2*r) * (d.descFactorial (d-r))^3 * 2^(d-r) * oddProd k r (d-r)

private def shiftR (k i : ℕ) := (k + 1 + i)^2

private def valueR (k n x : ℕ) : ℤ :=
  ∑ r ∈ range n, (coeffR k r : ℤ) * ∏ i ∈ range r, ((shiftR k i : ℤ) - x)

private lemma oddProd_cast (k r n : ℕ) : (oddProd k r n : ℤ) =
    ∏ i ∈ range n, (2 * (k : ℤ) + 2 * ((r : ℤ) + i) + 3) := by
  induction n with
  | zero => simp [oddProd]
  | succ n ih => simp [oddProd, prod_range_succ, ih]

-- Descending Horner order. Each pair stores a coefficient and a shift.
private def rowR (k p : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | i+1 => (coeffR k i % p, shiftR k i + p) :: rowR k p i

private def evalR (p x : ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], z => z
  | (a,b) :: rest, z => evalR p x rest ((a + (b - x)*z) % p)

private lemma evalR_spec (k p x n : ℕ) (hx : x < p) (z : ℕ) :
    (evalR p x (rowR k p n) z : ZMod p) = (valueR k n x : ZMod p) +
      z * ∏ i ∈ range n, ((shiftR k i : ZMod p) - x) := by
  induction n generalizing z with
  | zero => simp [rowR, evalR, valueR]
  | succ n ih =>
    rw [rowR, evalR, ih, ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_mod,
      Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self]
    simp only [valueR, sum_range_succ, prod_range_succ, Int.cast_add, Int.cast_mul,
      Int.cast_prod, Int.cast_sub, Int.cast_natCast]
    ring

private def testR (k p : ℕ) : Bool :=
  (List.range (p/2+1)).all fun i => evalR p (i^2 % p) (rowR k p (k/2+1)) 0 % p != 0

private lemma testR_spec (k p : ℕ) (hp : 0 < p) (h : testR k p) (m : ℕ) :
    valueR k (k/2+1) ((m+1)^2) ≠ 0 := by
  intro hz
  let y := (m+1) % p
  have hy : y < p := Nat.mod_lt _ hp
  let i := min y (p-y)
  have hi : i < p/2+1 := by unfold i; omega
  have he : ((i^2 % p : ℕ) : ZMod p) = (((m+1)^2 : ℕ) : ZMod p) := by
    rw [ZMod.natCast_mod, Nat.cast_pow, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    have hcast : (y : ZMod p) = m + 1 := by simp [y]
    unfold i
    rcases le_total y (p-y) with hle | hle
    · rw [min_eq_left hle, hcast]
    · rw [min_eq_right hle, Nat.cast_sub hy.le, ZMod.natCast_self, hcast]; ring
  have hc : (valueR k (k/2+1) (i^2 % p) : ZMod p) = 0 := by
    have H := congrArg (fun z : ℤ => (z : ZMod p)) hz
    simp only [valueR, Int.cast_sum, Int.cast_mul, Int.cast_prod, Int.cast_sub,
      Int.cast_natCast, Int.cast_zero, he] at H ⊢
    exact H
  have ht := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  have hd := evalR_spec k p (i^2 % p) (k/2+1) (Nat.mod_lt _ hp) 0
  rw [hc, Nat.cast_zero, zero_mul, add_zero, ZMod.natCast_eq_zero_iff] at hd
  simp [Nat.mod_eq_zero_of_dvd hd] at ht

private def tableR : List (ℕ × ℕ) := [
  (10,37), (16,59), (22,73), (26,83), (28,97), (34,109),
  (36,73), (40,131), (46,157), (50,167), (52,167), (56,173),
  (58,179), (64,199), (66,223), (70,227), (76,233), (78,157),
  (82,257), (86,263), (88,281), (92,311), (94,293), (96,293),
  (100,307), (106,331), (112,353), (116,353), (118,359), (120,241),
  (122,373), (124,379), (126,383), (130,397), (134,419), (136,419),
  (142,431), (144,439), (146,443), (148,449), (154,467), (156,487),
  (160,491), (162,491), (166,509), (170,521), (172,563), (176,541),
  (178,541), (184,557), (186,373), (188,593), (190,577), (196,601),
  (202,613), (204,409), (206,643), (208,631), (210,641), (214,647),
  (216,433), (218,661), (220,673), (222,673), (226,743), (232,701),
  (236,719), (238,727), (244,739), (246,743), (248,751), (250,757),
  (254,769), (256,773), (260,787), (262,797), (266,809), (268,827),
  (274,839), (276,857), (280,853), (286,863), (288,577), (290,907),
  (292,881), (296,911), (298,911), (300,601)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private lemma verifiedR : (tableR.all fun b => testR b.1 b.2) = true := by
  simp only [tableR, List.all_cons, Bool.and_eq_true, List.all_nil]
  repeat' first | apply And.intro | decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private lemma has_row (k : ℕ) (hk : k ≤ 300) (hl : 10 ≤ k) (he : Even k)
    (hn : ¬ (k-1).Prime) : ∃ p, 0 < p ∧ testR k p := by
  have cover : ∀ j : Fin 301, 10 ≤ j.val → j.val % 2 = 0 → ¬ (j.val-1).Prime →
      tableR.any (fun b => b.1 == j.val && 0 < b.2) = true := by decide +kernel
  obtain ⟨⟨a,p⟩,hmem,h⟩ := List.any_eq_true.mp
    (cover ⟨k,by omega⟩ hl (Nat.even_iff.mp he) hn)
  change (a == k && decide (0 < p)) = true at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨rfl,hp⟩ := h
  exact ⟨p,hp,List.all_eq_true.mp verifiedR (a,p) hmem⟩

theorem OMA.solution : OMA.R_mo_304251_R1_H1_R1.H1 := by
  intro k m hk hl he hn hm _ _ _ hz
  obtain ⟨p,hp,ht⟩ := has_row k hk hl he hn
  have eq := OMA.R_mo_304251_R1.scaled_residual_eq_basis_sum k m (by omega) (by omega)
  rw [OMA.R_mo_304251_R1.residual_eq_zero_of_racahSum_eq_zero k m (by omega) hz, mul_zero] at eq
  have hv : ((3*k+1).descFactorial k : ℤ) * valueR k (k/2+1) ((m+1)^2) = 0 := by
    rw [valueR, mul_sum, eq]
    apply sum_congr rfl
    intro r _
    have hprod : (∏ i ∈ range r, ((shiftR k i : ℤ) - ((m : ℤ)+1)^2)) =
        (-1 : ℤ)^r * ∏ i ∈ range r, (((m : ℤ)+1)^2 - ((k : ℤ)+1+i)^2) := by
      rw [show (-1 : ℤ)^r = ∏ _i ∈ range r, (-1 : ℤ) by simp, ← prod_mul_distrib]
      apply prod_congr rfl
      intro i _
      simp only [shiftR, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
      ring
    simp only [coeffR, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one,
      Nat.cast_ofNat, oddProd_cast, hprod]
    ring
  have hpos : 0 < ((3*k+1).descFactorial k : ℤ) := by
    exact_mod_cast (Nat.descFactorial_pos.mpr (show k ≤ 3*k+1 by omega))
  exact testR_spec k p hp ht m ((mul_eq_zero.mp hv).resolve_left hpos.ne')
