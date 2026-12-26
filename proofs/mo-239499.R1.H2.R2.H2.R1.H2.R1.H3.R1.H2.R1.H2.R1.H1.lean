import OMAReductions.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1

-- Credit: @bigdegenenergy, @wholien
namespace OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1
private def powMod (a e m : ℕ) : ℕ :=
  if _ : e = 0 then 1 % m
  else
    let half := powMod a (e / 2) m
    let sq := (half * half) % m
    if e % 2 = 0 then sq else (sq * a) % m
termination_by e
decreasing_by omega

private theorem powMod_eq (a e m : ℕ) : powMod a e m = a ^ e % m := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    rw [powMod]
    split_ifs with h0 hev
    · simp [h0]
    · have hlt : e / 2 < e := by omega
      rw [ih (e / 2) hlt]
      have he : e = e / 2 + e / 2 := by omega
      conv_rhs => rw [he, pow_add]
      simp only [Nat.mul_mod, Nat.mod_mod]
    · have hlt : e / 2 < e := by omega
      rw [ih (e / 2) hlt]
      have he : e = e / 2 + e / 2 + 1 := by omega
      conv_rhs => rw [he, pow_add, pow_add, pow_one]
      simp only [Nat.mul_mod, Nat.mod_mod]

-- A preliminary order test leaves only three possible (c,d) pairs.
private def blocked (c m : ℕ) : Bool :=
  let a := powMod 2 m c + 1
  let b := powMod 2 ((m+1)/2) c
  ((a+b)%c != 0 && a%c != b) || (c == 157 && (m == 1261 || m == 3783))

private def test (c j : ℕ) : Bool :=
  let k := (8*c-1)/j
  let t := (k-j)^2 + 12
  let d := t/16
  c ≤ 45 || j == 0 || k < j || j*k+1 != 8*c ||
    (t % 32 == 16 && ((powMod 2 (2*d) c + 1)%c != 0 ||
      (List.range (d/368+1)).all fun q => q == 0 || d%q != 0 || blocked c (d/q)))

set_option maxHeartbeats 4000000 in
private theorem table : (List.range 199).all (fun i =>
    (List.range 113).all (test (8*i+5))) = true := by decide +kernel

private theorem screen (c m j k : ℕ) (hc : c % 8 = 5) (hc' : 45 < c) (hc'' : c ≤ 1589)
    (hm : 367 < m) (ho : m % 2 = 1) (hjk : j*k+1 = 8*c) (hle : j ≤ k)
    (hd : ((4*m : ℕ) : ℤ) ∣ ((j:ℤ)-k)^2 + 12) (hp : c ∣ 2^(2*m)+1) : blocked c m := by
  have hj : 0 < j := by by_contra! h; rw [show j = 0 by omega, zero_mul] at hjk; omega
  have hj' : j < 113 := by nlinarith
  have ht := List.all_eq_true.mp table (c/8) (List.mem_range.mpr (by omega))
  rw [show 8*(c/8)+5 = c by omega] at ht
  have h := List.all_eq_true.mp ht j (List.mem_range.mpr hj')
  have hk : (8*c-1)/j = k := by rw [show 8*c-1 = j*k by omega, Nat.mul_div_cancel_left _ hj]
  simp [test, hk, hj.ne', not_lt.mpr hle, hjk, not_le.mpr hc'] at h
  let t := (k-j)^2+12
  let d := t/16
  have ht' : t%32 = 16 := h.1
  have hmt : m ∣ t := by
    have h' : 4*m ∣ t := by
      apply Int.ofNat_dvd.mp
      unfold t
      rw [Nat.cast_add, Nat.cast_pow, Nat.cast_sub hle, ← neg_sub (j:ℤ) k, neg_sq]
      exact hd
    exact dvd_trans (dvd_mul_left _ _) h'
  have oddm : Odd m := Nat.odd_iff.mpr ho
  have hmd : m ∣ d := by
    apply ((Nat.coprime_two_right.mpr oddm).pow_right 4).dvd_of_dvd_mul_left
    rw [show 2^4*d = t by unfold d; omega]
    exact hmt
  obtain ⟨q,hq⟩ := hmd
  have od : Odd d := Nat.odd_iff.mpr (by unfold d; omega)
  have oq : Odd q := (Nat.odd_mul.mp (hq ▸ od : Odd (m*q))).2
  have hdv : c ∣ 2^(2*d)+1 := by
    rw [hq, ← mul_assoc, pow_mul]
    exact hp.trans (by simpa using oq.nat_add_dvd_pow_add_pow (2^(2*m)) 1)
  have hq0 : q ≠ 0 := by obtain ⟨r,hr⟩ := oq; omega
  have hq' : q < d/368+1 := Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by decide)).mpr (by nlinarith))
  rcases h.2 with hbad|hall
  · rw [powMod_eq] at hbad
    exact False.elim (hbad (by simpa [Nat.add_mod] using Nat.dvd_iff_mod_eq_zero.mp hdv))
  · have hv := hall q (Nat.le_of_lt_succ hq')
    change (q = 0 ∨ ¬ d % q = 0) ∨ blocked c (d/q) = true at hv
    simpa [hq0, hq, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hq0)] using hv

private lemma lastCases (m n : ℕ) (ε : ℤ) (hm : m = 1261 ∨ m = 3783)
    (hε : ε = 1 ∨ ε = -1)
    (he : (2:ℤ)^m + ε*2^((m+1)/2)+1 = 157*(4+(n:ℤ)^2)) : False := by
  let i : Fin 37 := ⟨n%37, Nat.mod_lt _ (by decide)⟩
  have hn : Int.ModEq 37 n i.val := by
    unfold Int.ModEq
    change (n:ℤ) % 37 = (↑(n % 37) : ℤ) % 37
    norm_cast
    simp
  have hh : ∀ x : Fin 37, ((2:ℤ)^m + ε*2^((m+1)/2)+1) % 37 ≠ (157*(4+(x.val:ℤ)^2))%37 := by
    rcases hm with rfl|rfl <;> rcases hε with rfl|rfl <;> decide +kernel
  apply hh i
  rw [he]
  exact ((hn.pow 2).add_left 4).mul_left 157

end OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1
open OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro m n c j k ε hm ho _ _ hc hc' hc'' _ _ hs he hjk hd
  have hε : ε = 1 ∨ ε = -1 := by exact sq_eq_one_iff.mp hs
  have hp : c ∣ 2^(2*m)+1 := by
    apply Int.ofNat_dvd.mp
    push_cast
    refine ⟨(4+(n:ℤ)^2)*(2^m - ε*2^((m+1)/2)+1), ?_⟩
    rw [← mul_assoc, ← he, mul_comm 2 m, pow_mul]
    have hx : ((2:ℤ)^((m+1)/2))^2 = 2^m*2 := by
      rw [← pow_mul, show (m+1)/2*2 = m+1 by omega, pow_succ]
    linear_combination ((2:ℤ)^((m+1)/2))^2 * hs + hx
  have hb : blocked c m := by
    rcases le_total j k with hl|hl
    · exact screen c m j k hc hc' hc'' hm ho hjk hl hd hp
    · rw [← neg_sub (k:ℤ) j, neg_sq] at hd
      exact screen c m k j hc hc' hc'' hm ho (by rwa [mul_comm]) hl hd hp
  simp only [blocked, powMod_eq, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hb
  rcases hb with ⟨h1,h2⟩|⟨rfl,hm'⟩
  · rcases hε with rfl|rfl
    · have eq : 2^m+1+2^((m+1)/2) = c*(4+n^2) := by
        zify; linear_combination he
      apply h1
      simpa only [Nat.add_mod, Nat.mod_mod, Nat.mul_mod_right] using congrArg (· % c) eq
    · have eq : 2^m+1 = 2^((m+1)/2)+c*(4+n^2) := by
        zify; linear_combination he
      apply h2
      simpa [Nat.add_mod, Nat.mod_mod] using congrArg (· % c) eq
  · exact lastCases m n ε hm' hε he
