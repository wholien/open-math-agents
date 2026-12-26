import OMAReductions.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1

-- Step mo-337954.R1.H2.R1.H2.R1.H3.R1.H3.R1.H3.R1.H3.R1.H2: hypothesis H2 of reduction mo-337954.R1.H2.R1.H2.R1.H3.R1.H3.R1.H3.R1.H3.R1
-- Credit: @wholien
-- H2 := ∀ (u v' w j : ℤ) (r c : ℕ),     let q : ℕ := 6 * r     let v : ℤ := 3 * v'     let d : ℤ := ((6 * q + 1 : ℕ) : ℤ)     let A : ℤ := u ^ 2 - 3 * v * w     let B : ℤ := 3 * w ^ 2 - u * v     let Bp : ℤ := w ^ 2 - u * v'     let s0 : ℤ :=       4 * (54 * (q : ℤ) ^ 2 + 9 * (q : ℤ) + 1) * B -         (1 - 6 * (q : ℤ) + 36 * (q : ℤ) ^ 2 - 216 * (q : ℤ) ^ 3) * A     let R0 : ℤ := d * (54 * (q : ℤ) ^ 2 + 9 * (q : ℤ) + 1) * B + 324 * (q : ℤ) ^ 4 * A     let R0p : ℤ :=       d * (1944 * (r : ℤ) ^ 2 + 54 * (r : ℤ) + 1) * Bp + 139968 * (r : ℤ) ^ 4 * A     let tq : ℤ := ((q * (q + 1) / 2 + 2 * q : ℕ) : ℤ)     let tc : ℤ := ((c * (c + 1) / 2 : ℕ) : ℤ)     let C256 : ℤ :=       ((5103 * r ^ 3 + 4104 * r ^ 2 + 297 * (r * (r + 1) / 2) + 1 : ℕ) : ℤ)     let defect : ℤ :=       4 * (u ^ 3 - 9 * w ^ 3) + 12 * A ^ 2 * s0 + 12 * A * d * s0 ^ 2 + 4 * d ^ 2 * s0 ^ 3 -         B ^ 3 * (d ^ 2 + 243 + 1944 * tq)     (1679616 : ℤ) ∣ defect →     243 * d * (defect / 1679616) = R0p ^ 3 - Bp ^ 3 * C256 →     (c * (c + 1) / 2) % 32 = (18 * r ^ 2 + 15 * r) % 32 →     (R0p + 81 * d * j) ^ 3 = Bp ^ 3 * (C256 + 243 * d * ((tc - tq) / 32)) →     defect / 7776 + 4 * R0 ^ 2 * (6 * j) + 162 * R0 * d * (6 * j) ^ 2 +       2187 * d ^ 2 * (6 * j) ^ 3 = B ^ 3 * ((tc - tq) / 4)

private lemma liftShift (d x b j C a t : ℤ) (hd : d ≠ 0)
    (h : 243 * d * a = x ^ 3 - b ^ 3 * C)
    (hc : (x + 81 * d * j) ^ 3 = b ^ 3 * (C + 243 * d * t)) :
    216 * a + 4 * (3 * x) ^ 2 * (6 * j) + 162 * (3 * x) * d * (6 * j) ^ 2 +
      2187 * d ^ 2 * (6 * j) ^ 3 = (3 * b) ^ 3 * (8 * t) := by
  apply mul_left_cancel₀ (show 243 * d ≠ 0 by exact mul_ne_zero (by decide) hd)
  linear_combination 216 * h + 216 * hc

theorem OMA.solution : OMA.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro u v' w j r c q v d A B Bp s0 R0 R0p tq tc C256 defect hdiv hbase hmod hc
  have hb : B = 3 * Bp := by unfold B Bp v; ring
  have hx : R0 = 3 * R0p := by
    unfold R0 R0p
    rw [hb]
    unfold q
    push_cast
    ring
  have ht : q * (q + 1) / 2 + 2 * q = 18 * r ^ 2 + 15 * r := by
    unfold q
    rw [show 6 * r * (6 * r + 1) = 2 * (18 * r ^ 2 + 3 * r) by ring,
      Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    ring
  have ht' : (tc - tq) / 4 = 8 * ((tc - tq) / 32) := by
    unfold tq tc
    rw [ht]
    omega
  have ha : defect / 7776 = 216 * (defect / 1679616) := by
    have := Int.mul_ediv_cancel' hdiv
    omega
  rw [ha, hx, hb, ht']
  exact liftShift d R0p Bp j C256 _ _ (by unfold d; positivity) hbase hc
