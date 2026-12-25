import OMAReductions.R_oeis_a137996_R1_H1_R1_H2_R2_H1_R1

-- Each 16-bit entry packs two distinct triangular indices, low byte first.
private def table : ℕ := 0x160100000000191600000000190a000000002e22000000004625000000003d0100000000220100000000220d000000000d0100000000251600000000250d00000000160100000000310d000000000d0a00000000160a000000002e0d000000002e0a00000000190d00000000220a00000000220a000000005216000000000d0a000000001901000000000a01000000006d5e00000000160100000000460d000000000a01000000000d01000000001916000000002501000000002522000000000a0100000000310a00000000160a00000000160d000000000d0100000000000000000000190d000000002216000000003d0d000000000a01000000000a0100000000220100000000520a000000003a2e000000002e0a000000000d0a000000002219000000003122000000000d0100000000190100000000190d000000000a01000000002216000000002e01000000000a0100000000312e00000000250a00000000000000000000251600000000220d000000000a0100000000191600000000191600000000250100000000220d000000000a01000000000d0a000000004625000000002e2500000000310100000000190a000000002e1900000000190a000000003d16000000001601000000000d0100000000252200000000251600000000250d000000000d01000000004931000000000a01000000001916000000003a1600000000160a000000000d0a000000001916000000005e4600000000250d00000000310d00000000190100000000190a000000002219000000002501000000000a0100000000190a000000002219000000002519000000003a16000000002519000000000d01000000003d0d000000002516000000001601000000000d0100000000554900000000220a00000000160a000000003d1600000000160d000000000d0a00000000160d00000000000000000000250d000000005531000000000a01000000000a0100000000220a000000003a25000000000a01000000002e2200000000160d000000000000000000003d25000000001901000000000d0100000000190100000000190a000000002501000000003d0d00000000190d000000000d0a00000000463100000000251600000000220d000000000d0a000000000a0100000000190a00000000160d000000001916000000000a0100000000190a00000000160a00000000160d000000000a01000000001901000000002201000000005216000000002e0d000000000a01000000003101000000001601000000002216000000001601000000002e0a00000000312e000000002219000000002216000000000d01000000003a2500000000190d000000003d3a000000003119000000000d0100000000310a0000

private def good (n i : ℕ) : Bool :=
  let m := n-i*(i+1)/2
  decide (i ≤ n ∧ 2 ≤ m ∧ m.gcd (Nat.factorial 91) = 1)

set_option maxHeartbeats 8000000 in
private theorem cert : ∀ j : Fin 500, let n := 8002+2*j.val;
    let y := n.sqrt-3;
    86 ≤ y ∧ y ≤ 91 ∧ n.sqrt ≤ 94 ∧ 8*n ≤ 9*y^2 ∧ y+n.sqrt.sqrt/3 ≤ n.sqrt ∧
    (3 ∣ n → n ≠ 8316 → n ≠ 8128 → n ≠ 8256 → n ≠ 8646 → n ≠ 8778 →
      let t := table >>> (16*j.val)
      let i := t % 256
      let k := t / 256 % 256
      i ≠ k ∧ good n i = true ∧ good n k = true) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a137996_R1_H1_R1_H2_R2_H1_R1.H1 := by
  classical
  intro n lo hi even h3 nt
  obtain ⟨a, ha⟩ := even
  have hc := cert ⟨a-4001, by omega⟩
  dsimp only at hc
  rw [show 8002+2*(a-4001) = n by omega] at hc
  obtain ⟨yl,yu,ns,h1,h2,hc⟩ := hc
  let y := n.sqrt-3
  refine ⟨y,h1,h2,?_⟩
  let S := (Finset.Ioc y n.sqrt).filter fun q => q.Prime ∧
      ∃ x : ℕ, 8*n+1 ≡ x^2 [MOD q]
  let T := (Finset.range (n+1)).filter fun i =>
    2 ≤ n-i*(i+1)/2 ∧ y < (n-i*(i+1)/2).minFac
  change S.card < T.card
  have hsub : S ⊆ {89} := by
    intro q hq
    obtain ⟨hm,hp⟩ := Finset.mem_filter.mp hq
    obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hm
    have small : ∀ j : Fin 8, (87+j.val).Prime → 87+j.val = 89 := by decide +kernel
    have hs := small ⟨q-87, by unfold y at hl; omega⟩
    simp only [show 87+(q-87) = q by unfold y at hl; omega] at hs
    exact Finset.mem_singleton.mpr (hs hp.1)
  have mem (i : ℕ) (h : good n i = true) : i ∈ T := by
    simp only [good, decide_eq_true_eq] at h
    obtain ⟨hlo,hm,hg⟩ := h
    change (n-i*(i+1)/2).Coprime (Nat.factorial 91) at hg
    rw [Nat.coprime_factorial_iff (by omega : n-i*(i+1)/2 ≠ 1)] at hg
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hm,lt_of_le_of_lt yu hg⟩
  by_cases he : n = 8316
  · subst he
    have hempty : S = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro q hq
      have eq := Finset.mem_singleton.mp (hsub hq)
      subst q
      obtain ⟨x,hx⟩ := (Finset.mem_filter.mp hq).2.2
      have bad : ∀ i : Fin 89, (8*8316+1) % 89 ≠ i.val^2 % 89 := by decide +kernel
      apply bad ⟨x%89, Nat.mod_lt _ (by decide)⟩
      change (8*8316+1) % 89 = x^2 % 89 at hx
      exact hx.trans (Nat.pow_mod x 2 89)
    rw [hempty, Finset.card_empty]
    exact Finset.card_pos.mpr ⟨94, mem 94 (by decide +kernel)⟩
  have hn := hc h3 he (by have := nt 127; omega) (by have := nt 128; omega)
    (by have := nt 131; omega) (by have := nt 132; omega)
  have pair (i k : ℕ) (h : i ≠ k ∧ good n i = true ∧ good n k = true) : 1 < T.card := by
    exact Finset.one_lt_card.mpr ⟨i,mem i h.2.1,k,mem k h.2.2,h.1⟩
  exact lt_of_le_of_lt ((Finset.card_le_card hsub).trans_eq (Finset.card_singleton _))
    (pair _ _ hn)
