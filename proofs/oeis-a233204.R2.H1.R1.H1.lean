import OMAReductions.R_oeis_a233204_R2_H1_R1

-- Ranks adapted from @SkylerIreland, proofs/oeis-a246810.R1.H1.lean.
-- Extended from @KoaOkano’s sibling proof oeis-a233204.R2.H2.R1.H1.


def wheel : ℕ := 0x5628da9dc960ba04d0efe0e71eb66ae0eba4032ef99e0395b390ee5e47e07a4ef89bfde0cf710a6253453c89dc1c94a0baf8bd26ea7e578b6e70f7efc204c57ddd1c844822ed27a0d951b8869713edaed299fc113ca07505dbb7ffb44bb7595a33890b6db909ead3b0964431f97e673668cac0000000000000000000000000000000000000000000

theorem wheel_eq : wheel = Nat.factorial 179 := by decide +kernel

def flag (n : ℕ) : ℕ :=
  if n ≤ 179 then if n.Prime then 1 else 0
  else if n.gcd wheel = 1 then 1 else 0

theorem flag_eq (n : ℕ) (hn : n < 180^2) :
    flag n = if n.Prime then 1 else 0 := by
  by_cases h : n ≤ 179
  · simp only [flag, if_pos h]
  · have eqv : n.Coprime wheel ↔ n.Prime := by
      rw [wheel_eq, Nat.coprime_factorial_iff (by omega : n ≠ 1)]
      constructor
      · intro hmin
        by_contra hnp
        have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
        have hle : 180^2 ≤ n.minFac^2 := Nat.pow_le_pow_left (by omega) 2
        omega
      · intro hp
        simpa [hp.minFac_eq] using (show 179 < n by omega)
    simp only [flag, if_neg h]
    change (if n.Coprime wheel then 1 else 0) = _
    simp only [eqv]

def countInterval (base : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => countInterval base k + flag (base+k)

theorem count_add_interval (base k : ℕ) (h : base+k ≤ 180^2) :
    Nat.count Nat.Prime (base+k) = Nat.count Nat.Prime base + countInterval base k := by
  induction k with
  | zero => simp [countInterval]
  | succ k ih =>
    rw [Nat.add_succ, Nat.count_succ, ih (by omega), countInterval,
      flag_eq _ (by omega), Nat.add_assoc]

/- Each word packs 64 consecutive primes, least-significant field first. -/
def primeAtBlock : ℕ → ℕ
  | 0 => 0x26e04cc092811b02320454087810d020e040407d80f101de03a407280e301be034c06380c5018202fc05a80b3015a029c051809d012e02540458089010601fc038806d00d6019c032806100b2014c0278049008e010c01e803b006a00bc0158029004a007c00e801700260044006800b000e00140018002
  | 1 => 0x59e0b1415e82b305560a94150829505260a341438283050209dc135826904ca097c12c825704a2092c120823b047208cc1168223043a082c10481fd03ee07cc0f581e703be074c0e781cd039207040dd81b7036206bc0d281a3033206440c6818502fe05ec0ba816f02ce05840ae815b02a2052c09e8139
  | 2 => 0x916120423f846908c6117422a844f08921114221843f085a109c212841b0832103c204840707fa0fec1fa83f107ca0f7c1eb83d107960f1c1dc83b3075a0ea41d08397071e0e2c1bb837306e20db41af835b06b20d541a3833d06760cdc19a832b06520c74189830506020be417a82ef05ce0b8c16e82d7
  | 3 => 0xca6193432486470c8218f4317862b0c46187c30b86110c1a181c2fd85f30bce176c2ea85d10b9e172c2e485bf0b6616b42d585a70b3e16642ca85930b1e16042bb85650aba155c2a8852f0a52149c28d85170a2a144428585090a0613fc27e84eb09c2135426784cd098e130425e84b10952128c24e8493
  | 4 => 0x1f3c3e687c90f861eec3da879f0f3a1e343c587790ee61db43b087570eaa1d443a7874b0e8a1cdc393871f0e261c2437e86fb0dee1bc436f86d90da61b3436286bb0d721ab435186a10d3a1a14341867f0cf2199432d8655
  | _ => 0

def primeAt (j : ℕ) : ℕ :=
  (primeAtBlock (j/64) >>> (15*(j%64))) % 32768

def Step (j : ℕ) : Prop :=
  let p := primeAt j
  let q := primeAt (j+1)
  p < q ∧ q < 180^2 ∧ flag p = 1 ∧ flag q = 1 ∧
    countInterval p (q-p) = 1

private instance (j : ℕ) : Decidable (Step j) := by
  unfold Step
  infer_instance

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
theorem steps : ∀ i : Fin 302, Step i.val := by decide +kernel

theorem prime_count (i : ℕ) (hi : i ≤ 302) :
    Nat.count Nat.Prime (primeAt i) = i := by
  induction i with
  | zero => decide +kernel
  | succ i ih =>
    obtain ⟨hlt, hq, _, _, hgap⟩ := steps ⟨i, by omega⟩
    change primeAt i < primeAt (i+1) at hlt
    change primeAt (i+1) < 180^2 at hq
    change countInterval (primeAt i) (primeAt (i+1)-primeAt i) = 1 at hgap
    have hadd := Nat.add_sub_of_le hlt.le
    have h := count_add_interval (primeAt i) (primeAt (i+1)-primeAt i) (by omega)
    rw [hadd, hgap, ih (by omega)] at h
    exact h

theorem nth_eq (j : ℕ) (hj : j < 302) :
    Nat.nth Nat.Prime j = primeAt j := by
  obtain ⟨hlt, hq, hp, _, _⟩ := steps ⟨j, hj⟩
  change primeAt j < primeAt (j+1) at hlt
  change primeAt (j+1) < 180^2 at hq
  change flag (primeAt j) = 1 at hp
  have hprime : (primeAt j).Prime := by
    by_contra hn
    simp [flag_eq _ (hlt.trans hq), hn] at hp
  have hc := prime_count j hj.le
  simpa only [hc] using Nat.nth_count hprime

-- Four bits per n store k; the largest required exponent is 13.
private def exponent (n : ℕ) : ℕ :=
  (0x3003002000030a050220000000400900000000003000060002000005040000042002000000003004020003030000000200004004300200000004000b90007200008006000700020002000000000830000030400000023000300006400002000030000402000200002000004900400000000000d00200050600023000003000220000020003000005000002020000204000002000000 >>> (4*n)) % 16

private def certified (p : ℕ) : Prop :=
  if p ≤ 1500 then flag p = 1 else p < 1501^2 ∧ p.gcd (Nat.factorial 1500) = 1

private instance (p : ℕ) : Decidable (certified p) := by unfold certified; infer_instance

private theorem certified_prime (p : ℕ) (h : certified p) : p.Prime := by
  unfold certified at h
  split at h
  · by_contra hn
    simp [flag_eq _ (by omega : p < 180^2), hn] at h
  · obtain ⟨hl, hg⟩ := h
    change p.Coprime (Nat.factorial 1500) at hg
    rw [Nat.coprime_factorial_iff (by omega : p ≠ 1)] at hg
    by_contra hn
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < p) hn
    have hle : 1501^2 ≤ p.minFac^2 := Nat.pow_le_pow_left (by omega) 2
    omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem witnesses : ∀ i : Fin 300, let n := i.val + 4; let k := exponent n;
    primeAt (n-2) % 5 = 1 → 0 < k ∧ 2*k < n ∧ certified (2^k * primeAt (n-k-1) + 3) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a233204_R2_H1_R1.H1 := by
  intro n hn hi h
  rw [nth_eq (n-2) (by omega)] at h
  have hw := witnesses ⟨n-4, by omega⟩
  simp only [Nat.sub_add_cancel (show 4 ≤ n by omega)] at hw
  obtain ⟨hk, hlt, hp⟩ := hw h
  refine ⟨exponent n, n - exponent n, hk, by omega, by omega, ?_⟩
  rw [nth_eq _ (by omega)]
  exact certified_prime _ hp
