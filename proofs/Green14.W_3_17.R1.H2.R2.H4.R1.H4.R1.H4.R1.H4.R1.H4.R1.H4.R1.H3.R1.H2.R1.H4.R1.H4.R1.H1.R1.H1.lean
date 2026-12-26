import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @wholien. New branching certificates using @bigdegenenergy's
-- 279-cell checker, based on Michael Siebert's bit-parallel propagation.
namespace Mirror279
variable {e : Nat}

/-- Colourings (true = red) whose cells in `[e, 278 - e]` agree with their mirrors. -/
def Sym (e N : Nat) (c : Nat → Bool) : Prop :=
  N = 279 ∧ ∀ x, e ≤ x → x < 279 - e → c x = c (278 - x)
def Goal (e N : Nat) (c : Nat → Bool) : Prop :=
  (∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 16) * d < N ∧
    ∀ t : Fin 17, t.val ≤ (if b then 2 else 16) → c (a + t.val * d) = b) ∨ ¬ Sym e N c
def Bit (m i : Nat) : Prop := m.testBit i = true
@[simp] lemma bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp [Bit, Nat.add_comm]
lemma bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]
lemma shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
lemma pow_dbl (n : Nat) : 2 ^ (560 * 2 ^ (n + 1)) = 2 ^ (560 * 2 ^ n) * 2 ^ (560 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]
lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]
lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]
lemma testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; simp [Nat.testBit_xor]
lemma testBit_shl' (a k i : Nat) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]
def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1
@[simp] lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
def joinBits (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)
lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit a i
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp [hi, hnot]
lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i - k) := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit b (i - k)
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ i < k := Nat.not_lt_of_ge hi
  simp [hi, hnot]
def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 560 n))
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 560 n = 560 * 2 ^ n := by
  change 560 <<< n = 560 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 560) : tiles n m < 2 ^ (560 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (560 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 560 * (2 ^ n * 2) = 560 * 2 ^ n + 560 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 560) (hj : j < 2 ^ n) (hx : x < 560) :
    Bit (tiles n m) (560 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 560 * j + x < 560 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 560 * 2 ^ n ≤ 560 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (560 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 560 * j + x - 560 * 2 ^ n = 560 * (j - 2 ^ n) + x by omega]
      exact ih hh
def AtBit (j m x : Nat) : Prop := Bit m (560 * j + x)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 560 → ¬ AtBit j m x
lemma low_lt_512 {N : Nat} (hN : N ≤ 279) : low N < 2 ^ 560 := by
  change (1 <<< N) - 1 < 2 ^ 560
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 279 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 279 < 2 ^ 560 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega
lemma masked_M (N g : Nat) (hN : N ≤ 279) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hhi).mp h)
  omega
lemma masked_and_M {N g m : Nat} (hN : N ≤ 279) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2
lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1
lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 279) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN
lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 279) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 281)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (560 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 281)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 560 * j + x - k = 560 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 560 * (j' + 1) + x - k = 560 * j' + (560 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (560 + x - k) (by omega) (by omega) (by omega) hb)
def force3 (M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (shR1 M d r) (shR1 M d2 r))
                   (shL1 M d (Nat.land r (shR1 M d2 r))))
          (shL1 M d2 (Nat.land r (shR1 M d r)))
lemma force3_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : 2 * d ≤ 281)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 (tiles g (low N)) d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨ha, hb⟩ := bit_and.mp h1
      obtain ⟨hx1, hr1⟩ := shR1_at hN hj hx (by omega) hmr ha
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj hx hd' hmr hb
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn; left
        refine ⟨true, x, d, hd, by change x + 2 * d < N; exact hx2, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using hcx
        · simpa [ht1] using fr _ hx1 hr1
        · simpa [ht2, Nat.mul_comm] using fr _ hx2 hr2
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left hmr) h2
      obtain ⟨hr0, hb2⟩ := bit_and.mp h'
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj (by omega) hd' hmr hb2
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn; left
        refine ⟨true, x - d, d, hd, by change x - d + 2 * d < N; omega, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using fr _ (by omega) hr0
        · simpa [ht1, show x - d + d = x by omega] using hcx
        · simpa [ht2] using fr _ hx2 hr2
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd' (masked_and_left hmr) h3
    obtain ⟨hr0, hb1⟩ := bit_and.mp h'
    obtain ⟨hx1, hr1⟩ := shR1_at hN hj (by omega) (by omega) hmr hb1
    cases hcx : c x with
    | false => rfl
    | true =>
      exfalso; apply hn; left
      refine ⟨true, x - 2 * d, d, hd, by change x - 2 * d + 2 * d < N; omega, ?_⟩
      intro t ht; change t.val ≤ 2 at ht
      rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
      · simpa [ht0] using fr _ (by omega) hr0
      · simpa [ht1, show x - 2 * d + d = x - 2 * d + d by rfl] using fr _ hx1 hr1
      · simpa [ht2, show x - 2 * d + 2 * d = x by omega] using hcx
def Run (N : Nat) (c : Nat → Bool) (j d p r : Nat) : Prop :=
  ∀ x, x < N → AtBit j r x → x + (p - 1) * d < N ∧ ∀ t < p, c (x + t * d) = false
lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro x hx hb; refine ⟨by simpa using hx, fun t ht => ?_⟩
  have : t = 0 := by omega
  simpa [this] using fb x hx hb
lemma run_join {N c j g d p q a b} (hN : N ≤ 279) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 281) (hmb : Masked N g b)
    (ha : Run N c j d p a) (hb : Run N c j d q b) :
    Run N c j d (p + q) (Nat.land a (shR1 (tiles g (low N)) (p * d) b)) := by
  intro x hx h
  obtain ⟨ha0, hb0⟩ := bit_and.mp h
  obtain ⟨hpa, hca⟩ := ha x hx ha0
  obtain ⟨hxp, hbb⟩ := shR1_at hN hj hx hpd hmb hb0
  obtain ⟨hqb, hcb⟩ := hb (x + p * d) hxp hbb
  refine ⟨?_, fun t ht => ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · exact hca t hlt
  · have := hcb (t - p) (by omega)
    rwa [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at this
def Need (N : Nat) (c : Nat → Bool) (j d p s : Nat) : Prop :=
  ∀ x, x < N → AtBit j s x → x + (p - 1) * d < N ∧ ∃ t < p, c (x + t * d) = true
lemma st15_need {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 17) :
    Need N c j d 17 (shR1 (tiles g (low N)) (16 * d) (tiles g (low N))) := by
  intro x hx h
  obtain ⟨hx1, _⟩ := shR1_at hN hj hx (by omega) (masked_M N g hN) h
  refine ⟨hx1, ?_⟩
  by_contra hno
  push Not at hno
  apply hn; left
  refine ⟨false, x, d, hd, by simpa using hx1, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))
lemma need_left {N : Nat} (hN : N ≤ 279) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 281) (hmr : Masked N g r)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d q r) :
    Need N c j d p (Nat.land st (shR1 (tiles g (low N)) (p * d) r)) := by
  intro x hx h
  obtain ⟨hst, hsr⟩ := bit_and.mp h
  obtain ⟨hx1, t, ht, hct⟩ := hs x hx hst
  obtain ⟨hxp, hrx⟩ := shR1_at hN hj hx hpd hmr hsr
  obtain ⟨_, hcr⟩ := hr (x + p * d) hxp hrx
  refine ⟨?_, ?_⟩
  · have hmul : (p - 1) * d ≤ (p + q - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  by_cases hlt : t < p
  · exact ⟨t, hlt, hct⟩
  · have hf := hcr (t - p) (by omega)
    rw [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at hf
    rw [hf] at hct
    exact False.elim (Bool.noConfusion hct)
lemma need_right {N : Nat} (hN : N ≤ 279) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 281) (hmst : Masked N g st)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d p r) :
    Need N c j d q (shL1 (tiles g (low N)) (p * d) (Nat.land st r)) := by
  intro x hx h
  obtain ⟨hpx, hsr⟩ := shL1_at hN hj hx hpd (masked_and_left hmst) h
  obtain ⟨hst, hrr⟩ := bit_and.mp hsr
  obtain ⟨hx1, t, ht, hct⟩ := hs (x - p * d) (by omega) hst
  obtain ⟨_, hcr⟩ := hr (x - p * d) (by omega) hrr
  refine ⟨?_, ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · have hf := hcr t hlt; rw [hf] at hct; exact False.elim (Bool.noConfusion hct)
  · refine ⟨t - p, by omega, ?_⟩
    have ht_eq : x + (t - p) * d = x - p * d + t * d := by
      have hp1 : p + (t - p) = t := by omega
      calc x + (t - p) * d
        _ = (x - p * d + p * d) + (t - p) * d := by rw [Nat.sub_add_cancel hpx]
        _ = x - p * d + (p + (t - p)) * d := by rw [Nat.add_assoc, ← Nat.add_mul]
        _ = x - p * d + t * d := by rw [hp1]
    rwa [ht_eq]
lemma need_or {N c j d p a b} (ha : Need N c j d p a) (hb : Need N c j d p b) :
    Need N c j d p (Nat.lor a b) :=
  fun x hx h => (bit_or.mp h).elim (ha x hx) (hb x hx)
lemma force2_ok {N : Nat} (hN : N ≤ 279) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 281) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 2 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.land st (shR1 (tiles g (low N)) d b)) (shL1 (tiles g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := shR1_at hN hj hx hd hmb br
    have hf1 := fb _ hx1 bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simpa using hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, hsb⟩ := shL1_at hN hj hx hd (masked_and_left hmst) h2
    obtain ⟨bst, bb⟩ := bit_and.mp hsb
    obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
    have hf0 := fb _ (by omega) bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
lemma need_one {N c j d s} (hs : Need N c j d 1 s) : Fact N c true j s := by
  intro x hx h
  obtain ⟨_, t, ht, hct⟩ := hs x hx h
  have ht0 : t = 0 := by omega
  simpa [ht0] using hct
def force15 (M d b : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let d16 := 16 * d
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let b16 := Nat.land b8 (shR1 M d8 b8)
  let st17 := shR1 M d16 M
  let f1 := shL1 M d16 (Nat.land st17 b16)
  let st16 := Nat.land st17 (shR1 M d16 b)
  let st8 := Nat.lor (Nat.land st16 (shR1 M d8 b8)) (shL1 M d8 (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  Nat.lor f1 (Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b)))
lemma force15_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 17)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M (2 * d) b2)
  let b8 := Nat.land b4 (shR1 M (4 * d) b4)
  let b16 := Nat.land b8 (shR1 M (8 * d) b8)
  let st17 := shR1 M (16 * d) M
  let st16 := Nat.land st17 (shR1 M (16 * d) b)
  let st8 := Nat.lor (Nat.land st16 (shR1 M (8 * d) b8)) (shL1 M (8 * d) (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M (4 * d) b4)) (shL1 M (4 * d) (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M (2 * d) b2)) (shL1 M (2 * d) (Nat.land st4 b2))
  have hr1 : Run N c j d 1 b := run1_ok fb
  have hr2 : Run N c j d 2 b2 := by
    simpa [b2, Nat.one_mul] using run_join hN (p := 1) (q := 1) hj (by decide) (by decide) (by omega) hmb hr1 hr1
  have hmb2 : Masked N g b2 := masked_and_left hmb
  have hr4 : Run N c j d 4 b4 :=
    run_join hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 hr2 hr2
  have hmb4 : Masked N g b4 := masked_and_left hmb2
  have hr8 : Run N c j d 8 b8 :=
    run_join hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 hr4 hr4
  have hmb8 : Masked N g b8 := masked_and_left hmb4
  have hr16 : Run N c j d 16 b16 :=
    run_join hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hmb8 hr8 hr8
  have h17 : Need N c j d 17 st17 := st15_need hN hj hn hd hd'
  have hm17 : Masked N g st17 := masked_shR1 hN
  have h1 : Need N c j d 1 (shL1 M (16 * d) (Nat.land st17 b16)) :=
    need_right hN (p := 16) (q := 1) hj (by decide) (by decide) (by omega) hm17 h17 hr16
  have h16 : Need N c j d 16 st16 :=
    need_left hN (p := 16) (q := 1) hj (by decide) (by decide) (by omega) hmb h17 hr1
  have hm16 : Masked N g st16 := masked_and_left hm17
  have h8 : Need N c j d 8 st8 := need_or
    (need_left hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hmb8 h16 hr8)
    (need_right hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hm16 h16 hr8)
  have hm8 : Masked N g st8 := masked_or (masked_and_left hm16) (masked_shL1 hN)
  have h4 : Need N c j d 4 st4 := need_or
    (need_left hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 h8 hr4)
    (need_right hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hm8 h8 hr4)
  have hm4 : Masked N g st4 := masked_or (masked_and_left hm8) (masked_shL1 hN)
  have h2 : Need N c j d 2 st2 := need_or
    (need_left hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 h4 hr2)
    (need_right hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hm4 h4 hr2)
  have hm2 : Masked N g st2 := masked_or (masked_and_left hm4) (masked_shL1 hN)
  exact fact_or (need_one h1) (force2_ok hN hj (by omega) hm2 hmb h2 fb)
def two15At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let d16 := 16 * d
  let b2 := Nat.land b (shR1 M d b)
  let u2 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let t2 := Nat.land u (shR1 M d u)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let u4 := Nat.lor (Nat.land u2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u2))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t2))) (Nat.land u2 (shR1 M d2 u2))
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u8 := Nat.lor (Nat.land u4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u4))
  let t8 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t4))) (Nat.land u4 (shR1 M d4 u4))
  let u16 := Nat.lor (Nat.land u8 (shR1 M d8 b8)) (Nat.land b8 (shR1 M d8 u8))
  let t16 := Nat.lor (Nat.lor (Nat.land t8 (shR1 M d8 b8)) (Nat.land b8 (shR1 M d8 t8))) (Nat.land u8 (shR1 M d8 u8))
  let r := Nat.lor (Nat.land t16 (shR1 M d16 b)) (Nat.land u16 (shR1 M d16 u))
  let m1 := Nat.lor r (shL1 M d r)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m8 := Nat.lor m4 (shL1 M d8 m4)
  Nat.land u (Nat.lor m8 (shL1 M d16 r))
def gatherAcc (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => gatherAcc f n (Nat.lor acc (f (Nat.add n 1)))
lemma gatherAcc_fact {N c b j} {f : Nat → Nat} :
    ∀ n acc, (∀ d, 0 < d → d ≤ n → Fact N c b j (f d)) → Fact N c b j acc →
      Fact N c b j (gatherAcc f n acc)
  | 0, _, _, ha => ha
  | n + 1, acc, hf, ha =>
    gatherAcc_fact n (Nat.lor acc (f (n + 1)))
      (fun d hd1 hdn => hf d hd1 (Nat.le_succ_of_le hdn))
      (fact_or ha (hf (n + 1) (Nat.succ_pos n) (Nat.le_refl _)))
lemma two15At_sub {M u b d i} (h : Bit (two15At M u b d) i) : Bit u i :=
  (bit_and.mp h).1
lemma gatherAcc_two15_sub {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (gatherAcc (fun d => two15At M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc two15At_sub) h
/-- Exchange the bit blocks of length `k` selected by the pattern `p` in each lane. -/
def step (e g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let r0 := Nat.land s.1 M
  let b := Nat.land (gatherAcc (fun d => force3 M d r0) 139 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 17 r0) M
  (r, b)
def advance (e g M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance e g M n (step e g M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (560 * 2 ^ g) ∧ s.2 < 2 ^ (560 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step e g (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let r0 := Nat.land s.1 M
  have fr0 : Fact N c true j r0 := fact_and_left fr
  have hmr0 : Masked N g r0 := masked_and_M hN
  let b := Nat.land (gatherAcc (fun d => force3 M d r0) 139 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 139 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr0 fr0) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 17 r0) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 17 r0
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr0
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance e g (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step e g (tiles g (low N)) s) (step_sound hN hj hn hs)
def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))
lemma diffuse_bit : ∀ n m i, Bit (diffuse n m) i ↔ ∃ y < 2 ^ n, Bit m (i + y)
  | 0, m, i => by
    constructor
    · intro h; exact ⟨0, by decide, by simpa [diffuse] using h⟩
    · rintro ⟨y, hy, h⟩; have hy0 : y = 0 := by omega
      subst hy0; exact h
  | n + 1, m, i => by
    rw [diffuse]
    rw [bit_or, bit_down, shl_eq, one_mul, diffuse_bit n m i, diffuse_bit n m (i + 2 ^ n)]
    constructor
    · rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
      · exact ⟨y, lt_of_lt_of_le hy (Nat.le_mul_of_pos_right _ (by decide)), h⟩
      · refine ⟨2 ^ n + y, ?_, ?_⟩
        · rw [Nat.pow_succ, Nat.mul_two]; omega
        · rwa [← Nat.add_assoc]
    · rintro ⟨y, hy, h⟩
      rw [Nat.pow_succ, Nat.mul_two] at hy
      by_cases hlt : y < 2 ^ n
      · exact Or.inl ⟨y, hlt, h⟩
      · refine Or.inr ⟨y - 2 ^ n, by omega, ?_⟩
        rwa [Nat.add_assoc, Nat.add_sub_of_le (by omega)]
lemma succ_testBit_uniq : ∀ (y n z : Nat), y < z →
    (n + 1).testBit y = true → (n + 1).testBit z = n.testBit z
  | 0, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · rcases Nat.mod_two_eq_zero_or_one n with hm | hm
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hodd : n + 1 = 2 * (n / 2 + 1) := by omega
        rw [hodd] at hy
        simp [Nat.testBit_zero] at hy
  | y + 1, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · by_cases heven : n % 2 = 0
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hno : n = 2 * (n / 2) + 1 := by omega
        have hsucc : n + 1 = 2 * (n / 2 + 1) := by omega
        have hdiv1 : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        have hdiv2 : (2 * (n / 2 + 1)) / 2 = n / 2 + 1 := by omega
        rw [hsucc, hno] at hy ⊢
        simp only [Nat.testBit_succ, hdiv1, hdiv2] at hy ⊢
        exact succ_testBit_uniq y (n / 2) z' (by omega) hy
lemma xor_sub_one_uniq {x xg y z : Nat} (hxg : 1 ≤ xg)
    (hxy : ∀ i, Bit x i → Bit xg i) (hyz : y < z)
    (hy : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) y)
    (hz : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) z) : False := by
  have hxgy : xg.testBit y = true := hxy y (bit_and.mp hy).1
  have hxorz : (xg ^^^ (xg - 1)).testBit z = true := (bit_and.mp hz).2
  rw [Nat.testBit_xor] at hxorz
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hxg
  rw [hn, show n + 1 - 1 = n by omega] at hxorz
  rw [hn] at hxgy
  have heq := succ_testBit_uniq y n z hyz hxgy
  rw [heq] at hxorz
  simp at hxorz
lemma testBit_eq_zero_div (x i : Nat) : x.testBit i = (x / 2 ^ i).testBit 0 := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
lemma testBit_zero_add_two_mul (x y : Nat) : (x + 2 * y).testBit 0 = x.testBit 0 := by
  simp [Nat.testBit_zero]
lemma eq_testBit_add_pow {S a b : Nat} (ha : a < 2 ^ S) :
    a + b * 2 ^ S = Nat.lor a (Nat.shiftLeft b S) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_lor', testBit_shl']
  by_cases hi : i < S
  · simp only [Nat.not_le_of_gt hi, decide_false, Bool.false_and, Bool.or_false]
    have hpowS : 2 ^ S = 2 ^ (S - i) * 2 ^ i := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hdiv : (a + b * 2 ^ S) / 2 ^ i = a / 2 ^ i + b * 2 ^ (S - i) := by
      rw [hpowS, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
    have hpow : 2 ^ (S - i) = 2 * 2 ^ (S - i - 1) := by
      calc 2 ^ (S - i) = 2 ^ (1 + (S - i - 1)) := by congr 1; omega
        _ = 2 * 2 ^ (S - i - 1) := by rw [Nat.pow_add, Nat.pow_one]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div a, hdiv, hpow,
        Nat.mul_left_comm b 2 _, testBit_zero_add_two_mul]
  · have hle : S ≤ i := by omega
    have hzero : a.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hle))
    simp only [hle, decide_true, Bool.true_and, hzero, Bool.false_or]
    have hdivS : (a + b * 2 ^ S) / 2 ^ S = b := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div b]
    conv_lhs => rw [show i = S + (i - S) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, hdivS]
lemma lor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.lor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.lor a1 b1 + Nat.lor a2 b2 * 2 ^ S := by
  have hor_lt : Nat.lor a1 b1 < 2 ^ S := Nat.or_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_lor', testBit_shl']
  by_cases hi : S ≤ i <;> simp [hi, Bool.or_assoc, Bool.or_left_comm]
lemma land_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.land (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.land a1 b1 + Nat.land a2 b2 * 2 ^ S := by
  have hand_lt : Nat.land a1 b1 < 2 ^ S := lt_of_le_of_lt Nat.and_le_left ha1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hand_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_land', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]
lemma xor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.xor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.xor a1 b1 + Nat.xor a2 b2 * 2 ^ S := by
  have hxor_lt : Nat.xor a1 b1 < 2 ^ S := Nat.xor_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hxor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_xor', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]
lemma sub_split {K a1 a2 b1 b2 : Nat} (hle1 : b1 ≤ a1) (hle2 : b2 ≤ a2) :
    Nat.sub (a1 + a2 * K) (b1 + b2 * K) = Nat.sub a1 b1 + Nat.sub a2 b2 * K := by
  change (a1 + a2 * K) - (b1 + b2 * K) = (a1 - b1) + (a2 - b2) * K
  zify [hle1, hle2, show b1 + b2 * K ≤ a1 + a2 * K by exact Nat.add_le_add hle1 (Nat.mul_le_mul_right K hle2)]
  ring
lemma le_lor_right (x b : Nat) : b ≤ Nat.lor x b := by
  induction b using Nat.strongRecOn generalizing x with
  | ind b ih =>
    by_cases hb0 : b = 0
    · subst hb0; exact Nat.zero_le _
    · have hdiv : (Nat.lor x b) / 2 = Nat.lor (x / 2) (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [← Nat.testBit_succ, testBit_lor', testBit_lor', Nat.testBit_succ, Nat.testBit_succ]
      have hmod_le : b % 2 ≤ (Nat.lor x b) % 2 := by
        rcases Nat.mod_two_eq_zero_or_one b with hbm | hbm
        · omega
        · have h0 : b.testBit 0 = true := by simp [Nat.testBit_zero, hbm]
          have h0' : (Nat.lor x b).testBit 0 = true := by rw [testBit_lor', h0, Bool.or_true]
          have hm1 : (Nat.lor x b) % 2 = 1 := by
            rw [Nat.testBit_zero] at h0'
            exact of_decide_eq_true h0'
          omega
      have hrec := ih (b / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hb0) (by decide)) (x / 2)
      omega
lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 279) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (560 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 279) < 2 ^ (560 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (560 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (560 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 279)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 279)) (560 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 279) + tiles n (Nat.shiftLeft 1 279) * 2 ^ (560 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)
def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 279)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))
lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1
lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (560 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (560 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (560 * 2 ^ n)) * 2 ^ (560 * 2 ^ n) := by
  set S := 560 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 279) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 279) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 279)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 279)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 279)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 279)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 279))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 279)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 279))) (tiles n 1)) < 2 ^ S :=
    Nat.xor_lt_two_pow hxg1 hsub_lt
  unfold firstPerLane
  dsimp only
  rw [tiles, tiles, tiles_shift_eq]
  conv_lhs =>
    rw [← eq_testBit_add_pow hgd, ← eq_testBit_add_pow ht1, hxeq]
    rw [lor_split hx1 hgd, sub_split hle1 hle2, xor_split hxg1 hsub_lt, land_split hx1 hxor_lt]
lemma bit_lt_bound {a k i : Nat} (ha : a < 2 ^ k) (hb : Bit a i) : i < k := by
  by_contra h
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega : k ≤ i)))
  rw [Bit, this] at hb
  exact Bool.noConfusion hb
lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 560) (hx : x < 2 ^ (560 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 279) := by
      have : 1 ≤ Nat.shiftLeft 1 279 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 279)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 560 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (560 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 560 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (560 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 560 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 560 * j := Nat.mul_le_mul_left 560 (by omega)
      have hle : S ≤ 560 * j + y := by omega
      have hle2 : S ≤ 560 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 560 * j + y - S = 560 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 560 * j + z - S = 560 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'
lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 279 < 2 ^ (560 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, shl_eq, one_mul, Nat.pow_zero, Nat.mul_one]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 560 * 2 ^ n
    have h1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    rw [tiles, tiles_shift_eq]
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) S) = tiles n 1 + tiles n 1 * 2 ^ S from
      (eq_testBit_add_pow h1).symm]
    rw [shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 279), ← Nat.mul_assoc,
        ← shl_eq (tiles n 1) 279, pow_dbl]
    have hprod : (tiles n 1).shiftLeft 279 + (tiles n 1).shiftLeft 279 * 2 ^ S < 2 ^ S + (2 ^ S - 1) * 2 ^ S := by
      apply Nat.add_lt_add_of_lt_of_le ih
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ih)
    have hpos : 1 ≤ 2 ^ S := Nat.two_pow_pos S
    calc (tiles n 1).shiftLeft 279 + (tiles n 1).shiftLeft 279 * 2 ^ S
      _ < 2 ^ S + (2 ^ S - 1) * 2 ^ S := hprod
      _ = 2 ^ S * 2 ^ S := by rw [Nat.sub_mul, Nat.one_mul]; have := Nat.le_mul_of_pos_left (2 ^ S) hpos; omega
lemma le_of_sub_bits {a b : Nat} (h : ∀ i, Bit a i → Bit b i) : a ≤ b := by
  induction b using Nat.binaryRec generalizing a with
  | zero =>
    have ha0 : a = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      have : ¬ Bit a i := fun ha => by have := h i ha; simp [Bit] at this
      simp [Bit] at this; simp [this]
    simp [ha0]
  | bit odd b' ih =>
    have hdiv : ∀ i, Bit (a / 2) i → Bit b' i := fun i ha => by
      have ha1 : Bit a (i + 1) := by simp [Bit, Nat.testBit_succ]; exact ha
      have hb1 := h (i + 1) ha1
      have hdiv_bit : Nat.bit odd b' / 2 = b' := by
        cases odd
        · simp [Nat.bit]
        · simp [Nat.bit]; omega
      simp only [Bit, Nat.testBit_succ, hdiv_bit] at hb1
      exact hb1
    have hle : a / 2 ≤ b' := ih hdiv
    have h0 : a % 2 ≤ if odd then 1 else 0 := by
      by_cases ha0 : a % 2 = 0
      · simp [ha0]
      · have hbit0 : Bit a 0 := by simp [Bit, Nat.testBit_zero]; omega
        have hb0 := h 0 hbit0
        cases odd <;> simp [Bit, Nat.bit, Nat.testBit_zero] at hb0 ⊢ <;> omega
    have hbeq : Nat.bit odd b' = 2 * b' + if odd then 1 else 0 := by
      cases odd <;> simp [Nat.bit]
    rw [hbeq]
    omega
lemma bit_shl_sub_self : ∀ (g h j x : Nat),
    (∀ i, Bit h i → Bit (tiles g 1) i) → j < 2 ^ g → x < 279 →
    (Bit (Nat.sub (Nat.shiftLeft h 279) h) (560 * j + x) ↔ Bit h (560 * j))
  | 0, h, j, x, hh, hj, hx => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    have hle1 : h ≤ 1 := le_of_sub_bits hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simp [Bit]
    · have hsub : Nat.sub (Nat.shiftLeft 1 279) 1 = low 279 := rfl
      rw [hsub, bit_low]
      exact ⟨fun _ => by change Nat.testBit 1 0 = true; decide, fun _ => by simpa using hx⟩
  | n + 1, h, j, x, hh, hj, hx => by
    set S := 560 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (560 * 2 ^ (n + 1)) := tiles_bound (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt : h < 2 ^ (560 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
    let h1 := h % 2 ^ S
    let h2 := h / 2 ^ S
    have hheq : h = h1 + h2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
    have hh1_sub : ∀ i, Bit h1 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h % 2 ^ S).testBit i = true) at hi
      rw [Nat.testBit_mod_two_pow] at hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      have htile := hh i hi.2
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact hL
      · exact False.elim (Nat.not_lt_of_le (bit_up.mp hR).1 hi.1)
    have hh2_sub : ∀ i, Bit h2 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h / 2 ^ S).testBit i = true) at hi
      rw [← Nat.shiftRight_eq_div_pow] at hi
      have hbi : Bit h (i + S) := bit_down.mp hi
      have htile := hh (i + S) hbi
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact False.elim (Nat.not_lt_of_le (by omega : S ≤ i + S) (bit_lt_bound ht1lt hL))
      · obtain ⟨_, hb⟩ := bit_up.mp hR
        simpa [S, show i + 560 * 2 ^ n - 560 * 2 ^ n = i by omega] using hb
    have h1le_sh : h1 ≤ Nat.shiftLeft h1 279 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h2le_sh : h2 ≤ Nat.shiftLeft h2 279 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h1sh_lt : Nat.shiftLeft h1 279 < 2 ^ S := by
      have h1le : h1 ≤ tiles n 1 := le_of_sub_bits hh1_sub
      have hmul : h1 * 2 ^ 279 ≤ tiles n 1 * 2 ^ 279 := Nat.mul_le_mul_right _ h1le
      rw [← shl_eq, ← shl_eq] at hmul
      exact lt_of_le_of_lt hmul (tiles_one_shl218_lt n)
    have hsub_eq : Nat.sub (Nat.shiftLeft h 279) h =
        Nat.sub (Nat.shiftLeft h1 279) h1 + Nat.sub (Nat.shiftLeft h2 279) h2 * 2 ^ S := by
      have hsh_eq : Nat.shiftLeft h 279 = Nat.shiftLeft h1 279 + Nat.shiftLeft h2 279 * 2 ^ S := by
        rw [hheq, shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 279), ← Nat.mul_assoc,
            ← shl_eq h1 279, ← shl_eq h2 279]
      rw [hsh_eq, hheq]
      exact sub_split h1le_sh h2le_sh
    have h1sub_lt : Nat.sub (Nat.shiftLeft h1 279) h1 < 2 ^ S := lt_of_le_of_lt (Nat.sub_le _ _) h1sh_lt
    rw [hsub_eq, eq_testBit_add_pow h1sub_lt]
    by_cases hjn : j < 2 ^ n
    · have hltS : 560 * j + x < S := by omega
      have h0ltS : 560 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 279) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 279) h2) S)) (560 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 279) h1) (560 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (560 * j) ↔ Bit h1 (560 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 560 * j := Nat.mul_le_mul_left 560 (by omega)
      have hleS : S ≤ 560 * j + x := by omega
      have h0leS : S ≤ 560 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 279) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 279) h2) S)) (560 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 279) h2) (560 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 279) h1) (560 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 560 * j + x - S = 560 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (560 * j) ↔ Bit h2 (560 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (560 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 560 * j - S = 560 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h2 (j - 2 ^ n) x hh2_sub hj2 hx
def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 17 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 9 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 279) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))
lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 17 0
  have hu_sub : ∀ k, Bit u k → Bit M k := fun _ hk => (bit_and.mp hk).1
  have hp_sub : ∀ k, Bit pool2 k → Bit M k := fun k hk =>
    hu_sub k (gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) hk)
  rcases bit_or.mp h with hm2 | hmu
  · exact hp_sub i (firstPerLane_sub hm2)
  · exact hu_sub i (firstPerLane_sub (bit_and.mp hmu).1)
lemma pickMask_props {N g : Nat} (hN : N ≤ 279) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (560 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 17 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 9 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 279) has2
  have hMlt : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  have hu_lt : u < 2 ^ (560 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) h)
  have hp_lt : pool2 < 2 ^ (560 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (560 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (560 * j)
  · have hf_y : Bit full2 (560 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (560 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (560 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (560 * j + y) = true from hmy, show full2.testBit (560 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (560 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (560 * j + z) = true from hmz, show full2.testBit (560 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 512, ¬ Bit m2 (560 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 9 m2 (560 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 560)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz
def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 560 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma splitLanes_sound {N g : Nat} (hN : N ≤ 279) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (560 * 2 ^ g)) (h2lt : s.2 < 2 ^ (560 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 560 * 2 ^ g
  have hoff : Nat.shiftLeft 560 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g)) < 2 ^ (560 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 560 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g)) < 2 ^ (560 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 560 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 560 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 560 * k := Nat.mul_le_mul_left 560 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 560 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 560 * k + x - off = 560 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 560 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 560 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 560 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (560 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 560 * (j + 2 ^ g) + x - off = 560 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 560 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (560 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 560 * (j + 2 ^ g) + x - off = 560 * j + x by rw [Nat.mul_add]; omega]
    exact bit_or
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  by_cases hex : ∃ p < N, AtBit j mask p
  · obtain ⟨p, hp, hmp⟩ := hex
    cases hcp : c p with
    | true =>
      refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
        · exact fr x hx hs1x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
      · intro x hx hx2
        exact fb x hx ((h_lo_2 x hx).mp hx2)
    | false =>
      refine ⟨j + 2 ^ g, Or.inr rfl, by rw [Nat.pow_succ, Nat.mul_two]; omega, ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        exact fr x hx ((h_hi_1 x hx).mp hx1)
      · intro x hx hx2
        rcases (h_hi_2 x hx).mp hx2 with hs2x | hmx
        · exact fb x hx hs2x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
  · refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
    · intro x hx hx1
      rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
      · exact fr x hx hs1x
      · exact False.elim (hex ⟨x, hx, hmx⟩)
    · intro x hx hx2
      exact fb x hx ((h_lo_2 x hx).mp hx2)
structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat
def leaf (s : Nat × Nat) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩
def collect : Nat → Nat → (Nat × Nat) → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true => leaf s (Nat.shiftRight code 1)
    | false =>
      let p := Nat.land (Nat.shiftRight code 1) 511
      let bit := Nat.shiftLeft 1 p
      let l := collect h (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 560 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩
lemma collect_cover {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} :
    ∀ h code (s : Nat × Nat), Fact N c true 0 s.1 → Fact N c false 0 s.2 →
      0 < (collect h code s).size ∧
      ∃ j < (collect h code s).size, Fact N c true j (collect h code s).red ∧ Fact N c false j (collect h code s).blue
  | 0, code, s, fr, fb => by
    simp only [collect, leaf]
    exact ⟨by decide, 0, by decide, fr, fb⟩
  | h + 1, code, s, fr, fb => by
    rw [collect]
    cases hb0 : Nat.beq (Nat.land code 1) 0
    · dsimp only
      let p := Nat.land (Nat.shiftRight code 1) 511
      let bit := Nat.shiftLeft 1 p
      have hbit_uniq : ∀ x, Bit bit x → x = p := by
        intro x hx
        obtain ⟨hle, hb1⟩ := bit_up.mp hx
        have : x - p = 0 := by
          cases hd : x - p with
          | zero => rfl
          | succ m =>
            have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
            simp [Nat.testBit_succ] at hb1'
        omega
      let l := collect h (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 560 * j + x < 560 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 560 * j + x < 560 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 560 * l.size ≤ 560 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 560 * (l.size + j) + x - 560 * l.size = 560 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 560 * l.size ≤ 560 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 560 * (l.size + j) + x - 560 * l.size = 560 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩
def ClosedState (e N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal e N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (560 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (560 * off))) (560 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 560 * (k + off) - 560 * off = 560 * k by rw [Nat.mul_add]; omega]
lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e N s := by
  intro c hn fr fb
  have hbit_uniq : ∀ x, Bit (Nat.shiftLeft 1 p) x → x = p := by
    intro x hx
    obtain ⟨hle, hb1⟩ := bit_up.mp hx
    have : x - p = 0 := by
      cases hd : x - p with
      | zero => rfl
      | succ m =>
        have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
        simp [Nat.testBit_succ] at hb1'
    omega
  cases hcp : c p with
  | true =>
    exact h1 c hn (fun x hx h => (bit_or.mp h).elim (fr x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp)) fb
  | false =>
    exact h2 c hn fr (fun x hx h => (bit_or.mp h).elim (fb x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp))


lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e 279 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e 279 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e 279 s :=
  branch p h1 h2

lemma one_bit {p x : Nat} (h : Bit (Nat.shiftLeft 1 p) x) : x = p := by
  obtain ⟨hle, hb1⟩ := bit_up.mp h
  have : x - p = 0 := by
    cases hd : x - p with
    | zero => rfl
    | succ m =>
      have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
      simp [Nat.testBit_succ] at hb1'
  omega
lemma fact_bit {c : Nat → Bool} {v : Bool} {a p : Nat} (ha : Fact 279 c v 0 a) (hp : c p = v) :
    Fact 279 c v 0 (Nat.lor a (Nat.shiftLeft 1 p)) := by
  intro x hx h
  rcases bit_or.mp h with h | h
  · exact ha x hx h
  · have hxp : x = p := one_bit (by simpa using h)
    rw [hxp]; exact hp
lemma fact_zero {c : Nat → Bool} {v : Bool} : Fact 279 c v 0 0 := by
  intro x _ h
  simp [AtBit, Bit] at h
/-- An avoiding colouring whose pairs inside the pair `(139 - q, 139 + q)` are equal. -/
lemma not_goal {c : Nat → Bool} {q : Nat}
    (hs : ∀ i : Nat, i < q → c (139 - i) = c (139 + i))
    (havoid : ∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) : ¬ Goal (140 - q) 279 c := by
  rintro (⟨b, a, d, hd, hbd, hap⟩ | hns)
  · refine havoid b a d hd hbd fun t ht => hap ⟨t, ?_⟩ ht
    cases b <;> simp at ht <;> omega
  · apply hns
    refine ⟨rfl, fun x hx1 hx2 => ?_⟩
    by_cases hx : x ≤ 139
    · have h := hs (139 - x) (by omega)
      rwa [show 139 - (139 - x) = x by omega, show 139 + (139 - x) = 278 - x by omega] at h
    · have h := hs (x - 139) (by omega)
      rw [show 139 - (x - 139) = 278 - x by omega, show 139 + (x - 139) = x by omega] at h
      exact h.symm

def prescribed (c : Nat → Bool) (l : List (Nat × Bool)) : Prop :=
  ∀ p ∈ l, c p.1 = p.2

def mask (b : Bool) : List (Nat × Bool) → Nat
  | [] => 0
  | (p, v) :: rest => if v = b then Nat.lor (mask b rest) (Nat.shiftLeft 1 p) else mask b rest

theorem mask_fact {c : Nat → Bool} {l : List (Nat × Bool)} (hl : prescribed c l) (b : Bool) :
    Fact 279 c b 0 (mask b l) := by
  induction l with
  | nil => exact fact_zero
  | cons head tail ih =>
    obtain ⟨p, v⟩ := head
    have hTail : prescribed c tail := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    by_cases he : v = b
    · have hp : c p = b := (hl (p, v) (List.mem_cons_self ..)).trans he
      simpa only [mask, if_pos he] using fact_bit (ih hTail) hp
    · simpa only [mask, if_neg he] using ih hTail

theorem close_prescribed {c : Nat → Bool} {l : List (Nat × Bool)} (hl : prescribed c l)
    (hn : ¬ Goal e 279 c) (hc : ClosedState e 279 (mask true l, mask false l)) : False :=
  hc c hn (mask_fact hl true) (mask_fact hl false)

theorem opposite {x y : Bool} (h : x ≠ y) : y = !x := by
  cases x <;> cases y <;> simp_all


-- Each table entry is a cell number or two child indices.
private structure Lanes where
  count : Nat
  red : Nat
  blue : Nat

private def compact : Nat → Nat → (Nat × Nat) → Lanes
  | 0, a, s =>
    match Nat.beq a 0 with
    | true => ⟨0, 0, 0⟩
    | false => ⟨1, s.1, s.2⟩
  | g + 1, a, s =>
    match Nat.beq a 0 with
    | true => ⟨0, 0, 0⟩
    | false =>
      let off := Nat.shiftLeft 560 g
      let keep := low off
      let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
      let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
      ⟨Nat.add l.count r.count, joinBits (Nat.mul 560 l.count) l.red r.red,
        joinBits (Nat.mul 560 l.count) l.blue r.blue⟩

private lemma nonzero_mask {a i : Nat} (h : Bit a i) : Nat.beq a 0 = false := by
  cases e : Nat.beq a 0 with
  | false => rfl
  | true =>
    have hz := Nat.beq_eq.mp e
    simp [hz, Bit] at h

private lemma compact_cover {c : Nat → Bool} :
    ∀ (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → Bit a (560 * j) →
      Fact 279 c true j s.1 → Fact 279 c false j s.2 →
      ∃ k < (compact g a s).count, Fact 279 c true k (compact g a s).red ∧
        Fact 279 c false k (compact g a s).blue := by
  intro g
  induction g with
  | zero =>
    intro a s j hj ha hr hb
    rw [compact, nonzero_mask ha]
    exact ⟨j, by simpa using hj, hr, hb⟩
  | succ g ih =>
    intro a s j hj ha hr hb
    let off := Nat.shiftLeft 560 g
    let keep := low off
    let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
    let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
    have hoff : off = 560 * 2 ^ g := tiles_shift_eq g
    rw [compact, nonzero_mask ha]
    change ∃ k < l.count + r.count, Fact 279 c true k (joinBits (560*l.count) l.red r.red) ∧
      Fact 279 c false k (joinBits (560*l.count) l.blue r.blue)
    by_cases hleft : j < 2 ^ g
    · have ha' : Bit (Nat.land a keep) (560*j) := bit_and.mpr ⟨ha, bit_low.mpr (by omega)⟩
      obtain ⟨k,hk,hfr,hfb⟩ :=
        ih _ (Nat.land s.1 keep, Nat.land s.2 keep) j hleft ha' (fact_and_left hr) (fact_and_left hb)
      change k < l.count at hk
      refine ⟨k, by omega, ?_, ?_⟩
      · intro x hx h
        exact hfr x hx ((join_lo (by omega : 560*k+x < 560*l.count)).mp h)
      · intro x hx h
        exact hfb x hx ((join_lo (by omega : 560*k+x < 560*l.count)).mp h)
    · let j' := j - 2 ^ g
      have hj' : j' < 2 ^ g := by
        rw [Nat.pow_succ] at hj
        dsimp [j']
        omega
      have hshift (x : Nat) : 560*j' + x + off = 560*j + x := by
        dsimp [j']
        omega
      have ha' : Bit (Nat.shiftRight a off) (560*j') :=
        bit_down.mpr (by simpa only [Nat.add_zero] using (hshift 0).symm ▸ ha)
      have shiftFact {v : Bool} {m : Nat} (hf : Fact 279 c v j m) :
          Fact 279 c v j' (Nat.shiftRight m off) := by
        intro x hx h
        have hx' := bit_down.mp h
        change Bit m (560*j'+x+off) at hx'
        rw [hshift] at hx'
        exact hf x hx hx'
      obtain ⟨k,hk,hfr,hfb⟩ := ih _ (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off) j' hj' ha'
        (shiftFact hr) (shiftFact hb)
      change k < r.count at hk
      refine ⟨l.count+k, by omega, ?_, ?_⟩
      · intro x hx h
        have hc := (join_hi (by omega : 560*l.count ≤ 560*(l.count+k)+x)).mp h
        exact hfr x hx (by
          change Bit r.red (560*(l.count+k)+x-560*l.count) at hc
          rwa [show 560*(l.count+k)+x-560*l.count = 560*k+x by omega] at hc)
      · intro x hx h
        have hc := (join_hi (by omega : 560*l.count ≤ 560*(l.count+k)+x)).mp h
        exact hfb x hx (by
          change Bit r.blue (560*(l.count+k)+x-560*l.count) at hc
          rwa [show 560*(l.count+k)+x-560*l.count = 560*k+x by omega] at hc)

private def width (n : Nat) : Nat :=
  match Nat.ble n 1 with
  | true => 0
  | false => Nat.succ (Nat.log2 (Nat.sub n 1))

private lemma width_ge (n : Nat) : n ≤ 2 ^ width n := by
  by_cases hn : n ≤ 1
  · simpa [width, Nat.ble_eq.mpr hn] using hn
  · have hn' : Nat.ble n 1 = false := by
      cases h : Nat.ble n 1
      · rfl
      · exact False.elim (hn (Nat.ble_eq.mp h))
    have hlt := (Nat.log2_lt (n := n-1) (by omega)).mp (Nat.lt_succ_self (n-1).log2)
    simpa [width, hn'] using (show n ≤ 2 ^ ((n-1).log2+1) by omega)

private def active (g n : Nat) : Nat := Nat.land (tiles g 1) (low (Nat.mul 560 n))

private lemma active_bit {g n j : Nat} (hj : j < 2 ^ g) (hn : j < n) :
    Bit (active g n) (560*j) := by
  refine bit_and.mpr ⟨?_, bit_low.mpr (Nat.mul_lt_mul_of_pos_left hn (by decide : 0 < 560))⟩
  exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 560)).mpr
    (by simp [Bit] : Bit 1 0)

private def unresolved (a : Nat) (s : Nat × Nat) : Nat :=
  Nat.land a (Nat.xor a (diffuse 9 (Nat.land s.1 s.2)))

private lemma unresolved_bit {g j c a s} (hj : j < 2 ^ g) (hs : StateOk 279 g j c s)
    (ha : Bit a (560 * j)) : Bit (unresolved a s) (560 * j) := by
  apply bit_and.mpr
  refine ⟨ha, ?_⟩
  unfold Bit
  rw [testBit_xor', show a.testBit (560 * j) = true from ha]
  cases eq : (diffuse 9 (Nat.land s.1 s.2)).testBit (560 * j) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨x, hx, hb⟩ := (diffuse_bit 9 (Nat.land s.1 s.2) (560 * j)).mp eq
    obtain ⟨hr, hb⟩ := bit_and.mp hb
    have hlt : x < 279 := by
      by_contra! h
      exact hs.2.2.1 j x hj h (by omega) hr
    exact Bool.noConfusion ((hs.1 x hlt hr).symm.trans (hs.2.1 x hlt hb))

private def clipped (g : Nat) (r b : Nat) : Nat × Nat :=
  let M := tiles g (low 279)
  (Nat.land r M, Nat.land b M)

private lemma clip_sound {c : Nat → Bool} {g j r b : Nat}
    (hr : Fact 279 c true j r) (hb : Fact 279 c false j b) :
    StateOk 279 g j c (clipped g r b) := by
  have hM := tiles_bound g (low_lt_512 (by decide : 279 ≤ 279))
  exact ⟨fact_and_left hr, fact_and_left hb, masked_and_M (by decide),
    masked_and_M (by decide), land_lt_of_lt hM, land_lt_of_lt hM⟩

private def trail (e : Nat) : List Nat → Nat → Nat → (Nat × Nat) → Bool
  | [], _, _, _ => false
  | fuel :: tail, g, a, s =>
    let t := advance e g (tiles g (low 279)) fuel s
    let a' := unresolved a t
    match Nat.beq a' 0 with
    | true => true
    | false =>
      let z := compact g a' t
      let g' := width z.count
      let u := active g' z.count
      trail e tail (Nat.add g' 1) (Nat.lor u (Nat.shiftLeft u (Nat.shiftLeft 560 g')))
        (splitLanes g' (tiles g' (low 279)) (clipped g' z.red z.blue))

private lemma trail_sound {c : Nat → Bool} (hn : ¬ Goal e 279 c) :
    ∀ (rounds : List Nat) (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → StateOk 279 g j c s → Bit a (560 * j) →
      trail e rounds g a s = true → False := by
  intro rounds
  induction rounds with
  | nil =>
    intro g a s j hj hs ha h
    simp [trail] at h
  | cons fuel rounds ih =>
    intro g a s j hj hs ha h
    let t := advance e g (tiles g (low 279)) fuel s
    let a' := unresolved a t
    let z := compact g a' t
    let g' := width z.count
    let u := active g' z.count
    have ht : StateOk 279 g j c t := advance_sound (by decide) hj hn fuel s hs
    have ha' : Bit a' (560 * j) := unresolved_bit hj ht ha
    obtain ⟨k, hk, hfr, hfb⟩ := compact_cover g a' t j hj ha' ht.1 ht.2.1
    change k < z.count at hk
    have hk' : k < 2 ^ g' := lt_of_lt_of_le hk (width_ge z.count)
    have hclip : StateOk 279 g' k c (clipped g' z.red z.blue) := clip_sound hfr hfb
    obtain ⟨k', hk'', hbound, hst⟩ :=
      splitLanes_sound (by decide) hk' hclip hclip.2.2.1 hclip.2.2.2.1
        hclip.2.2.2.2.1 hclip.2.2.2.2.2
    have hact := active_step hk'' (active_bit hk' hk)
    rw [← tiles_shift_eq] at hact
    change (match Nat.beq a' 0 with | true => true | false => _) = true at h
    rw [nonzero_mask ha'] at h
    exact ih _ _ _ _ hbound hst hact h

private def rejectFast (e g h code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add h 1) code s
  (Nat.ble z.size (Nat.shiftLeft 1 g)) &&
    trail e [3, 2, 2, 2, 2, 6] g (active g z.size) (clipped g z.red z.blue)

private lemma rejectFast_sound {g h code : Nat} {s : Nat × Nat}
    (hchk : rejectFast e g h code s = true) : ClosedState e 279 s := by
  intro c hn fr fb
  obtain ⟨hz, htrail⟩ := Bool.and_eq_true_iff.mp hchk
  let z := collect (h + 1) code s
  have hsize : z.size ≤ 2 ^ g := by
    have hshift : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hz
    simpa [Nat.shiftLeft_eq] using hshift
  obtain ⟨_, j, hj, hfr, hfb⟩ :=
    collect_cover (by decide : 279 ≤ 279) (h+1) code s fr fb
  change j < z.size at hj
  have hj' : j < 2 ^ g := lt_of_lt_of_le hj hsize
  exact trail_sound hn [3, 2, 2, 2, 2, 6] _ _ _ j hj' (clip_sound hfr hfb) (active_bit hj' hj) htrail


private theorem pk (g h code : Nat) {e : Nat} {s : Nat × Nat}
    (hok : rejectFast e g h code s = true := by decide +kernel) :
    ClosedState e 279 s := rejectFast_sound hok

set_option maxHeartbeats 0 in
private def part1 : ClosedState 140 279 (0x4040010140001000000000000000000000000000, 0x7e0000000000000000000000000000000000) :=
  br 82 (br 149 (pk 8 13 0x1471524e45d94b39c54c54cb09715dd0f0b8ace0c2598dd16756cdf06b12a31cd28a914b272738738e8b0a6f857cdf0ab272544b084fcb29be2eca5ae2738ef2e5630cab2219551c2a55f2a6cc861ca39536e49c8c395366585036b823a2c281f63cd7755c37d5b0e757ca0b32ba839cbbab651caf8c98df2de0fa2a44c93ad48cd9772ce57d990cf9752deaf86f98d2de64d532c6c2838c5d8739be2eeb7abe12e30c5d8cc9be64c30d6f56d955c53103e85689b26452c55c9b976538b8a6673832cc726e2dc999e63ec5944fca9ae25842a4ab1312ec5449b04519231cf31f66f9c216e2cc7d9371630a9a626f8b0a823ecef0ab963195504ef04798632c61cab9372ccdf1572c2304fb43d3b) (pk 9 16 0x6f84f8738b09566f94b26e7b89d9f616d3dd2f0e71ee9181be6bada0621f6c9ac60b937d3b43c5dca78b694f6145d52f26e15630c65a7612f1be27ce30f72766186f9967d8166b38299c62dce71313dd2319914f5950f2a429c658bb97152caf8afaa61322ce539c21f61395bd672beb1839d4b1872c67d87d96554d4f0fb1652c64c5431712c6918658fb53c5d4bb87dac60fb5d44ca9ea9a1e0e343c29cb194f48d2f0bb9f62ee53cf34dcc709314554c54d4f28216e16e53d8538c2c2b785594758ca5859d61177514cf153304fb0ab0a92a25c4b096529ea19531f630a56c5c85b8ab1f6b787daa65853b43c514166c2a7661c4ed4f1532c62ee54c664a9acaa78c88c99675dca3a8a4ecfb4dc58c5454f2a632a2cd3b14529e4ece315718228a5d9f69785d47d953282988af9631f60c916eb0a829d8ad8bbace3ec3ed850c70fb5bd650baaa6b195117552d4f48cef1770dcaa6e085ddb9352715850fb0fb07d88abbb0a1f6e0843d2306399e7d8a99e6a7b121a93ec79a620cb1f6a98798fb4c43ec32c7da461963cd5353d990918f357c1967dab61f61f65dce10fb4c55313152c59c5c87db522de54c37cb961437c53b2ab1ae20d750c5bc5c8f4ae20c73ed3958c196638cc9530c73ed2315311e296639e6a7aca07d9c21a93ed635c473599199595610931062b4244b30e72ee2e2a38b3ad654cc71821732c6a38b0ad65dca99960ab37c7da661652b654c9992e18e2dcdf0c119232c638b75bcf35153f)) (br 74 (br 70 (pk 7 10 0x322276b886f8ab12330cb9030c61584584b9694624b8861b52256e885504d95625661972c281945cae227e5c430cb9555310c11994dc3dc54d91332998a9a76262aa8d6899b0a1ee98836cbf4fc1249793327e60ae20c136d5113f58545) (br 34 (pk 8 13 0x2ec10cdb0db57c176738dd2643dc2ce638a8a1a9199e17631cf312b21a544d28b8aea21aaa89990f0ca744a9b0a2aa21e4cd8521a54d4f30c2e2d49a51ad614aa87185d8e326686b2a6b8274c307bbb286867aa26940c36b5a90c31c6cab0a1b61b6c58598b19862ed0d5553b061a1a31c186a9b0a16f2fc36cab96b17b2d64ad6731c18eca864d6f48c99867ae286aea0f331d554c44ec2cc9faa63529883dd3b5442cc5fc738f34cc33d2f0b31e69fae213b30c3cd3727eb08c8879a8e5ac3cd710a89b63cd3310d1be3cc778688b895130cf74ec352b8819e7dae2ec859a7e2252f65545) (pk 9 16 0xc11932ce9f86f8689ee9982e53f19e3052f07ba5ea889b834a664fd610e8899a8ab0b4a0816c42e57115b2a6266b89515145c5310a98a993b1eeb89515145c531265851c1086a461e69fb1250412b24686b520924ad411c1625750c71231864ec9d13b2665c857d3116f4ed0d0bb17230c2ce6fa7695861891873a565c867923435635c448c2ace30cf08f30cdb0a7a4663861a56a883dc2c667a5e0a74c5330b19f69fae227656c44985266a8a8a19e34a638f316f4ac39d0d2722563bc719392e431c2ecf313f25e434cf0dd1e661867972a784b8ab11221a67862cccae221e6d92b0f7434c310f0cf1062acef2ec3cc4bcc319e598778892e53b0b38ab1727b86d8fb1e903566577326979330af1729f89789daa244a8a4086d8959861867985d895986374811a51850dd1a46146f8aa618d7059d995d4b8891aaa9898e282256618c2a762824ec6919930a092aaa625583ec999233329885d9310d2b88b89395550d0d71be1ce998598890b317660a5e12f64458d711716653f1512661869d9ee15e4cc9d9e6a2932ca856e0500535c2ac2ad632e45dc619994c4304958958ef4ec4acb9544352b186e8c165466458da9071c0a6659535c1a2b18618cf53cb90558b9186775990ca98aea12b5444adf512b2e2ca8b319535c16633c5dc7b986a89221ce33ca7891873a56619330ab344b905cae254d316143ba9886b53f1532761f6cab22266ccb0a0b93dc2ee2fc5c9ee9983ccfb4fc3ed2f5c427677861ae226ec2aa226630d615145d))) (br 162 (pk 9 17 0xdf1662442cc32c652a4608194db15621a0c628ca92fc6881a9824681e6aa9632a6c88c88c9b2a59cb58688a38e72a56309b54d711716643840320d5ad5c4b5ac24e8b89c516b054ac6b8b2a326326c8858d710af5eda90a9665652b42bc55cb31822ac332ab8544452b4cf08d1de2a4d70af1572cc59ccf37c65465456ae2664b68b69955441a2d6ac2322448d296f1b63bc688ccb4e55cb5868844b2a56b0a32a2dac885b4976647d56156c3245c8b895a679ee9d84e8234d6b0aa8836c6e56b6b41f59904eb5a68ac219e6fcc989f9853cc6e45ed6130a9db221771774fcfb01a9a2798469910ad6a5610e31830df1672b4cf3ec37cf3665654dc61459d3b2e2166bb89d8ab26c7756117f1771362ee26cad5c457ca9aea585c90c31a22e4664b08a984da7eb88d127427eb891a6f8d696d0d1585a51610ad1ad5dd7152c37c738b88549961be59815ab0a7e5f8c10db39d770bab221ae3dcb3ae217e39c6bb32545530b31ee9d9f60b72b4608286af94f3dc6f860a6e6d8cc9612e211a3e8c113a08a569a279a6611a1de11a7daee58c5bcb189d65454ccaaea5b436c26c5cd3f13f5dcfb59430c5d8bd8ad2cc5cca996b15a274688b34fc1764c8ad33c36c5989d30436c5d86d9be2a637c5d9f67786187da7e2ee2b4b319e7bae209d1142dc2dcb31de12e2fc4ecb38b3176619f6bb899854cb297e7da7e12e28660c618b30452ec0d4a91227d8152579f64ecad33d990db1823241de5993a0625688d5452f) (pk 9 16 0x21a05a548b910d3220fab89853842a56d0c30c32a4608b91711226ea6277431c5b8c10a21f618e9193228648d5f03498e3128699e3cc53c182b18fa21a48848833d631f4a9040a562563e8c1152b69862e21322450d18e2c650c718912da549ae2c630c5f89913f04c9b63125499e5686155314f4fcf718e3cc5dcad8ad4ace10f715f07d33cb1a4618637d2b2e41861766bb320e154d7112f1c23dab885b8c30c335d99434384368868fa2248d12310f1e66b8a990d30c3cc6191a6883e8618ef4ac33c2e273ac6919721de31c9f833d9934456c225894342dc32ccf2e41bca59772e25845c4f71e62c2624b8a567095a2aaca2ca2cab086884c89fae25947d1ba245bd05488a152624b8aca322272584b89522b64dcdb0979527b8f312f17139c2a4f748c246548a9947246658c94fc8d0c8952186868434455c436d3b10d13f5c4224a92349d38430ac489dae202d345c50b88b1a464fc53cef234650c491a5c5652e4704115711723742e4114a90b913f674deae24682a48d775311711512e2408c4971262244609c613b114c4971272868918b89a25c8228e10229c2c8848d0d382c495118b5c411462d711a725c224a91be9d84fd714c49d0810aa344dd65555)))

set_option maxHeartbeats 0 in
private def part2 : ClosedState 140 279 (0x4040010140000010000000000000000000000000, 0x7e0000001000000000000000000000000000) :=
  br 90 (br 112 (pk 8 12 0x62434d8100c5811c43c98e4fc14a2b446aa21d622c0c4c7166c0a561d612f27e35c7baa6584b305c96139c4fcdf4ac1361887512b12b52c3cc959be3c8e49611c4c75c44cc568a7056a7e29c6bc568a73dd230df09b1be35d5304d8ea63a1606a1764cc638b0a7e738df4aca90a98df4bc31cf70f32169b8d689bb2a216b28fa2ea6b442d952745bcb38731674dc4e8b923437c75a5616f654654711951f446835c4acdf1ee3c9720f76543ddd9275711dd35a2aa46965584d1) (br 92 (pk 8 15 0x7589e37c604ef0ef077aca1deca89a352a89120e754c252758d731c3ad2b0afb2a7790a1e42ea7789d84acc713b256779be2caa58f215539c6f8759de4686b835c979d659873a562ca1ceca9de42837c094ef1f43bc790739de428778124b32145bc6f8f2c281d65990a1a96047d0f2b283ab8842cb289a0eb48c9590b0156b442ca9aca3e83ac9f0252745d1650eb174654492140e43ac5d1831048d1b90a78fa09242b2a0cf15675937067a5e2ac5ccef48c9582356742d6512b2ca615756645d4144654491bd6641d6ccaca3e87796f095b2a614aa9be52c37d651e4594aa8d6b0a2caec90a0723b2b29550df09a3c91ab88778a5b5a112468765991aeb2ac26883bc73b0213b3dc739991231ee248a79716b47d0999711f4a50ef0d6b6a664b88fa0859bec28924685d5631e50d) (pk 9 15 0x1664ac4ad751cd0a9b3235d6509d5557113b153165664ef0ef1d695853c7111263b0a04535a758778d706f91e3bc979d6468fa9ad15e4e9a21864ec332469ae00a35c26c6baaa1be53d751d50d021a699413bc7b8df4ec3bc3bc6fa1aa78cc93f0f31a613b1158928230c7384b8df1996050b43442cc735c1de4d8859ae68b2a0ef35c3bc599d61ae9489d0ba967256c097112f29e02a53cd70d7585ad0d710b2569b86b8a78d759c3ad75664a08b786bb32b8b2a0b335c35d611d1554b891a14329ec0823c9785d956758758f335d99594d10948b1953604f3045b029992f0ab8b325cb1897b02858d68738df1ae3dd9530c33c91839d236544cc918755d448d5553c3bc7b87b8ef181554750308ab92e6b8619de0cf554f76553b434166998998df42c53c9584b9ae0f66f8ef30c2ac67830d553bc56c998cf37d3b2a47d09b13f1294bcb30c753c9d8598c735c13e3bc6381e4eb2cc1e42081898e6bb3229e0f2758479aee886b8604d731c25e7596694b0a25631c598639be13e195664b09de08a638cc9292664acb33ac3bcc2a762521567787998e6bae229e0ef29e479be14319623d4f39c18e3c86112915642c7d35ca90b593b2161e6999ae2764cc91a9e2564ec4ccd75c439c7784193353c9d8288105711841ec8935d85434a5))) (br 82 (br 134 (pk 8 12 0x14e678b098131c1e45d89992e2bc1e4c73cc58cb58c0a6627e4cc4cc610af9574cc973ccd70ad94b2a6c08b38b5961384504c48c395b6054f48c35c5ad610d7624c094142c584c096328230d2b39c504b18bbac22ce31660cb9aca27e2e6ccac2a2854d3315b4bd810d72c2624c08a78a14cc514c48a294b2b654d814dcf30f32c22e6c09634acdf0610a728228265829d3330c2be332ada667992e31c2ac9d83e996548c094525e2b628459c509862ad330a9a8a659be26e739ee14519915b296c0a9e4ed3713b4bc5c431c58d5b296a793b48cef) (br 84 (pk 7 11 0x14529e2d64cc1644fc9b1764cc54ccb53c5146385987d264c339c32c3dd330ef1369d8a397317326c658c31854ed0b1630b39969da566f82cd3b0352a627687996156998cc9571ce50463a166b8a99890c4a7eb086593f2661a839c59a7e3e86381689d2c273a560220fa4e96113342d230bb0991534ccb33dce1) (pk 9 21 0x4cc6f94b3ac34a584a59d69186f85f9d685857cf708b2d630d2f0610f71ae99887932504a31411ce43cbb0f7132664214af1292c25c4614b08b0b4acc9d652d3f2cc6242b5812a206dc6d5150b1ee3ac918c1aa62a6a898909f8dab0965123312246a8b2a505ad0a18b39be30c54c2eea99be6ba1606f0d72ce6f8c354c186a195342c9f9d626e4fcf30e704d8bb39d4f1e60fe26ca08c33ad23664544c08dd16b39c5cc58d6737c30e5ad5335c618c09510292c6b3897a162169f9d61424dca793f3cc59c2e42ec79a9e4c84d8b330c374a748d850598d709730c59c6b9be758458a708b39c798eb0e730d2309b1ba35c6fa1eb898e16116631c076369326181326386393a739ba0c2544ad8185852b6b387d1421672ae14263986b19be1be79842c2ac30285972c297137c26e274479be79a7604cd812bc6144597673851d810bb132738539e66382c9710276a3b02312a891e59c50b0a6f9c21722ec6184d8ab91e1364e84dac215327c39d5f276142a39726f84e95e2be4fca08c32fc1cc5c93f2cc54c1ccb1abe142a38509e61e6618a395f504c73ad2b16f0758b250575038b02b281ae3ad81595291670595bc50561161282b284bc6d5144acc4941655ad0b3b022ec5bc5d89594ec38d2875aca05232d670cb1863ccd753c54c2e41865c91e1c43ea763cc959be07637ca78d72764c8594eb276a0833c59a761767992b2460b950c9d8c3a4625654c5da822ce4ec959be758b2cc89192b0399d65bc308bb1ae618228d726411e196b3a760c3106b39d63cc3ac57d3b13b58d2b37c32c758f305c8c73ac48ccb59d4f61461c6b86b93228a5bc5d94b0b3947296918a3a560c22ed2f3ac6b98611e196878b38b3ab658c35d3b4bc1864793b4acdf5c4ef))) (br 66 (br 92 (pk 8 12 0xa993f39c958ef0ab1761567589f8d70d73acc71ad0312762762be75ae2ca831aca959be1ae3dc35ca19d625e918614e713b3acb3256b58778c29991854eceb0aa9de9193f53c1ae9f8ca9d61d695a660d22ce5acaab72372ee834db928ad689d9431d61d69190b0ef1d695b2a2161d695aca0ef4ec614678c29954eceb0f74cc4ed2b0b684bccf594eb48c3acb68b38d75950b6646e43acaa848ceb16f4ed95195515c901535a51448cdeaaa59424642dd937a4ad95604054ec9bd1ae2ce35c9d89f8b38d737d0b37aca89d933515995c42e2aa827e9190b66565584d1) (pk 9 16 0x1de10b4dcd10df1de4d87795b16751c958559296544bd553ac344778778cf26c31c54cd11de75a9e2a201937c3746fa1e1a27b80c9de13b614664d153c0df0b49986f92329e638ab6645c5293ac31cd765448c25e59c32a61d2b25e6f94f66437d293ac2a4cc9aeb2ada18e48c79824a7e26e778a09a215a2464d8cf077b2a6f8579ba13654c2c657a6e584d14ec58c3dd330c742c31cf310b27c36ca30d12165b8798db266504ab0ab10f21667899a7e549ae2566546a56518155459c95953344a08b29a906898ecaae22aab09d63482287795213716f56cb3b02688a39993164a485ae211e3bc9f8c09a2a78548b19672a29b8859566b8cc868ae22ac5c5293ac50c225231e62e229e4d8cca7e2cc53cef1414ac604b09a275826e578b3156c08790b36644bc54d0f15342ca935d65054b022ca584d11955c5551f425e7590f0a19d685801685b325c4664b89d636a04902c9718512f664ab35c1146d44bb0a5c4559363020d742c4bd331e6cc87581592eb897e08a654655850315c4ad36c1f49989b09735c5c46558543c392b586ba667382ad3315e7b82ce9782b5710d6a5ec0aa61712b53f4cceb13b3ccb30f30f335c286c08a998553ceb10f1ae27e35c54cb1a5e759be638cc86ba1e13635d2f0592a21e6c28a1b32a79de15a26e55c999362666b835d3329e8781aeb5a161ae999ce0cf26c878d737c779521a62862e29995e0af17eb88b898557c2bc5da7609b18b306a1aca13b724b69656042b4a38569472ceccae2979d613a2bc9b82eceb4bcef16d2ca1654dd811435c4f31332864ec26d5315f3064ed6106ba661ae9d9435c50f34545)) (br 58 (pk 9 18 0x4350b1371530dd31c86a16c3831c9f9e61522e63cca998e859be28630279854dc12e230286a16b5886a8230236c54cb0ae22c24dc558a9a16548b88a930286a6627e26e778a892935c48c9b8b793759454cd712331c35cef66426e6b8c4a1e32c99863a46548302519e64bc36d33175163604ad8ef199165604db48d0d53c1b654cf310d1612a4a99ee0af2a6a79de10b2a4df4ec33c61c9996b4fc2a486a6e17e50cb1853b0e5ac999ce1474fc4355b37c4bc5c4b5a7e2b6332584b8a7e6f8a1856d3f37c5c56b39c9b13314309792e166548c14ccdb0a731c2a6548c737cd704d95231c28c638af09fb3212f665671675c53336c2a656cc095136d4f0db09b31cdf43c29c4cc979532cc27e5384b9426d8c7032da328633c4cd5b36c434b318e579ee2761ee4bcdf0a921a32d4f3bc4cc1be9b8ada66266a7b023023bc5946b90b2766f84da9e0d756c35d3f2a699b3279a8a1a12ca216184aa965624092baac215b37ca78a799513aba89994f1671be8592f51456c8592f0df4ad656050d0c7296372aa96312f59437d5b28e54cd48aa8eeaea694b2ac215e37c998c5a7e2ea5955362431c624e71be95826c598fa29eaa8275552a64a4b0a1636d230a7aa629e29ea9a6e2a65853309496629caaa462469d9ee548a5897a6650c698a58a1a5e6d95b19e37415e6b92f2cc5144e86f93354ca90dd19e25e5988b147654b58a59be638a996118b554b29950c98b3b92caa8a9f86fa562162a4638b09b6555230a71520db296a29612cc639eeb89c2392282b295525225e17e778a9a561a1514ba894b2ab586d85684d8bf1ae5ccdb27ea2a66b88a193b2460b2778c727e2161424bcc71de18e5952b37c26c5f8ab1432b44bc64cbaaa64fcb325699941664eb) (br 170 (pk 8 14 0x3125443eafc8fc91a1b942c9d95209191a594a958427617e9181f45d42ca9624a89c21521a25c49d09b0df10d3dcc30c321a0b33dcd1384434b09ae12f274b09d634ac394f2344346e9a134ab2b0210d5c44dca91a72164dc38454b1254442c9fae21522b66250d0f75c53b1d64e84e84ec9d5c4dd6542764dc9798729ec28d105491ab09511b913f1be3ac858fa075a5e4fdc90351de4fdb904503561dd513f6f48d5c44fc604d1774392978f70c36e4a8b8a1372744350b30a5441d6a38a1a7e3dd7165545) (br 86 (pk 7 13 0xef2a43acd10eab0a0c41d6fa8c21de5488a12f1e63dc77ae2e28d088590f60453da92523026a57107786a3cc61d0b04521675b32b282664ed510eb1b631ca79336044507587d1159908593b266c0a1a1d628e4fd0b07986a99ae22b66649b8c0a1e6880d47d04da164cce70678d2708ef2a595) (pk 9 22 0x1e6b88124f71ce0e67989b0d31b630cdf0012ed990bb1a60da29c2e6b3b326d86d81e9ee166799a2c08578f70af3cc7901b5ad36d5115303d32a6884cc85b2a868b08f25448906d0f36643c96212935ca986da7e1be2b654c9f9b6878b89de5489f8a89de0c28687658134421e2da6d8ef5c43bd0d304252b28858eb5c4a110d17112f30cdb033d711ad2cab09b687836cd739c05a879de5486a2163ac1e90a4a71860c4609b61e630cb319912f604035610af61429d713bc0dac08658bf13f29c490623050d06d95e1826b86d986286878ef2a42cc0d2225ad6046042cd711246647918227e2e26d8b89de548fa0b31b41e6c0b321161882dcf31de3c8618ef2a42fc5d9d6688d486d8d1664332c29d913b1c230c5f8b71621c24a4c193b2cc4ecaf0af3064eceb59c224224a9b0ab78c18999831c24a5ad0db0b7345f556c2ce6890d5ad811d934221ad4850d0f0df42c798199d6ccaca0b23bc4ec37d3f0f34cd0d10f34421eaf8eb1333cc9db32b08d69330d721e688979de1ce2667b8f31de5984ecef09b344eb0d32de61c3ac779be33268a7e1d64fd6b06f875b461ce3cc75a66166b5b923727a4ecb02c2ae20c3614614db54415e858b08af1864ecdb03516130a9f9c23444ec619de5488a46854cb095737c50ce70e72a41146589b26e2fcdb04513663859cb89b639d0f0db06d88a538cb17e7b8b98db1a231c9b9e606a3ccef1a101a8c73cc4350b1dec09512246645f89b90f2a4216c096143453cef1371994cc5850f3455b0798ef05126c5cb3219659c0d54321e3dc778f35c40d41140d5716b40d56b5853f17112f2e25f81cc454fc1168589b28653c1159531c2e2979de0f74cc5b4c08a19675c52f344eb0f31de1955c4eb3049d))))))

set_option maxHeartbeats 0 in
private def part3 : ClosedState 140 279 (0x4040010140000100000000000000000000000000, 0x7e0000001010000000000000000000000000) :=
  br 156 (pk 9 17 0x3723e8759bd067aee5cb8a16aee85dc8d6343bc4bcbba9e25e27e4357735c4bcbb92330c57c9192f05c8fac989192f38ceb0450bdc224e8639372de5dcb53859504bd6b097956b39d632633cd70eb1ba2a6a3897a9e708bd96f0bdaeecc8e32064342c4558959c6434eb0f32ee5bce107196f51c38d2f1474dc86ac616b16a81838d2f56c38ceb2ee2ee87a9eca891825e759da2345dcd732a02a5dc758b1a464ac53d952e4956943acbb8758f4aeee8856c75a5e06abb8919776e4ed069aa633abbbea0979d64284696aee88782a87d96a3bc818eb4bc5ed23655556046c458c208725912e438c2ee678eb1625c90a177154102d89725ab2a3ea1d61625c824838daf2e4951e90cf2e4b56b42544bc8512f3ac51d6319917215e3ac5c90a1d63ccb517743d4f0bbb5e48d556558105c91a071102ca8dab5a1724696a70b0a0978aaca8798428b515a63824824912558e36043cc6640aa9b88908231c104ab2d59503cd3715434cb18f32a631c8513716e2cc5591a2a40b74dcf30892ac224cf2d58135c152c0858d531c632a758aa61838d9502c45b19e75b322ee33c5dc40ccf35d810ef1ae0bf18c58cc2967143664c099e7590a16714e758d71811993bc59cdf33cb52e46046c46d456c2064c99e568148b92358115458c1e6248e223440831ceb6543adb10a1bb215b2ce9b80a4dd51c3ed2f1c42e48d604b5385650b11810eb664b90918cf38c2c4eb181162264b92b440c758d717213227429e588d714f332644b96148944e8959912e4896544bc4bcc70c735c48c858e316e12f3acb12e5652156d) (br 204 (br 90 (pk 6 10 0x10a6f4174f28ca90ac09612ea10ac2824d0324642c40c9190b1440648159400a0fac0b2a5d4c2814e6f8f2b28a39652344095611a2c435c5588d2e4a9) (br 84 (pk 8 15 0x4bc618b313b2be15e9fac21862cd770ab13330c4cc56cc30ab24c2d0423685f8b313b2ac43c9990330c8d0ed0b9a7e6d86b99e2c46189b8cf12f26e5986d9be2e616676a7e7d90f0bb0ae12e718712b40592bcdb07930c9d0cf1be35a6d8ad8cf3b41f46184dd8313725e679b62ce4cc21d3f28e54c51d713b42bc678cb1be9d9f63685d8b32061852ccad90330c8d114106a78a797112313f2066baca3e84d94f1ae24635d655b42cc33cbf02296602d2bccf0bb99e9f8b995b2a618e4dca192f28eb296d264fb0d715e77a8a0da2ccc091a13b0ef5148d2e4851c12ce2ee48d4f1772ce57d710a7b2aba8ba87d0420856545d11a5c86d8c316207d36c5d4e32e22e2d688a2c25dcc293f13f5c48d51495) (pk 9 18 0x4dc40ced123286778819be17718e778f330c21640c79a6e27ea983ea1a31cd706996620610325cdb2bc37cbb0f730c25c59869976798b10698973ccad1710da1e48d07d90f206206799864e8479372b64fc6789d18527e4dc2bccf0af274fb14f2a657c9d98509d4fc67a060b725c1f44ea0633cdf0d713733c37d3f3cc550af2b61a69f8cf0999832765c4af1532ecfb1e627e33d033b54509bb2a26648d812da41231c5dc7d2e2195614b3879aca54c63b025b4d715b2ce5c4b683b4732da435854ec4fca1836cad9734fca1aca173286b28c2ace9789992f60ca99470b396d2bd3b04cc972bc56ca193b33c2bcb73dc2be21ab2a6e4cc2ed3b3cc12f2cc9b0db2f66b85955f2a651cb3ae22ce25ecab0a81a8a42853d7506b8aab8848d4f0ab167614baab6246a98dd1850af1be2b69b8c76545560411eb78ab0c35c453c61aea3e837d6709f9be27e798afa06c286fae22e2ee8a99672e2d68ee98527e46a8a4a8614972e22661de71867a063ac40d373b42042c4ed1c63ac27c589be2759503b5451ae30c2b4cf40c95877a4613f48c30c46a067581ed0310333cdf08d1da85aca1be58423437e0aac2d68286b0b5ab88725770bbacec0b4a0d717750d5b09d9232ee3add959c56c37c7937ab8b2a30253c144e8aee514005955d45dc54c469b9604a28758afa062cec0b2ac292a0eb3dc13241a061d69186f89b12a264408bf42c3dc778a78ef2044ec2cc4b92338c7787193b3dc8d2dc4fc2fd470b31672fd2f02da7e4bc55d0b33c16697a762462069b891a5e21648ca18b312325ccf38c2fc28e7598b046b0a9da062769590b37cb1214b9))) (pk 9 17 0xe28ed10d654b78a9ad60ba655751772ea1434bc9db2aa28468ed13a1261443ac778fa0a23ac3ac7d2ac2ac8105d28e1f4064812ea147174a9881614e118516f3848d2d41ecc28bbaea216ca89da564a848c29da72deca83bcd72dc8513b1ee3bc7186f8e31d652ccf0a19d64ec2dc61a06234768aa0f64aa8ab8842ccf0a7a8e4ecb593309b18e5dd0f0eb48c950759560d7234e12d43ac778b721434eaa876aea04f614a28ed5c429ec281ec95515ad6bc3845dca291a12e3bc758919332dc8505d11a5a94e1955141743bc8d08d384b510a698708b3b2a5d52b604234d689d9770d32eec0876ae2aa8758856945dcc0aea3025c47689d977143296b8b5aa2ac23ba65440ced1951da5bcb5b9232ad88c29955d41e56d0b7bf26c46c4b7b8a0551e4de9776140f22e9775d45d5632dab886d4791c96942d5755841744e8779da12e10325d8523419ec29770e348c4cc4e9d62ce2063ad950055d43ac59d232661123ac91ac65ad850a3b0a5d5716bc5dc38c77a462ce7586d56765465575058a465dda560c34a75a564a84ad951850eb654b10979d61c621a7599e2e8c291a42837d951c22142ac4989f19e2541449d10a2e84bceb051051554c29c24696ac080bafaac210327eb091a2c20324ec2e88d5c49d1610fa2344eb02181275950da8ef2bc4681aec0b2a3e826d955b42fc2cc8d2e48508d2ea09d605950c319e2ac6b8638d742c42c4d1752163e86786197e2c638c6f8d72ac5d05dd614fc8d2e49509b11a1962066f87795630a4697236a08ab087b8c0b2a3e8269b513f5848d384b52a5b9))

set_option maxHeartbeats 0 in
private def part4 : ClosedState 140 279 (0x4040010140004000000000000000000000000000, 0x7e0000001110000000000000000000000000) :=
  br 148 (pk 8 15 0x1d635c1d56d08798621e42c5d9ae528c086b94a708605710a55942a652ada30230e528db8b28cb5bd6729612a0a512a7d8cb59d0f26e4bd4f1533023ec12aa9852986879ae2a657c6054f2161855b45fc6b9435c52f3ac294614b5384c70a532a0a531d650a558414a7584a9e643cd70758d21be3ac7994aa78204a50579665a8c72c270a7e0ca2e2204c31991815c4509ae0ca284eb1c21c212360499182c2826c991d642859d230b195e9b8a9a1e32ab8961254db) (pk 9 16 0xb2831ca50da60414f19581102b2b5a2ca1b627616ab2b029b840c958d71f6a88a7947604c70ecb022146d0c30858fb544c720585098aea27618e618d7061295510bb8ca1ed195471dd69429ec28bbaa2da9756049514b1be16537d4725e4fc6b81144110a71471452aea4e85280eaea1c235d6532a3024f8559b614a4a8e28e2aea4e84ad512056f04a98230a5d4a5b0212b2055131d7115309136c43c54ca531c5dc14aba89bb0aa98b395b0caa1ea1aca11e2bc6185290331d476042b431cd70b513a618818a398e2ca1b454c9530c186a98c735d810af0b530c910a988113a6184d97e33c19e81a7e1360d726d0308184288a165651bd10ac09753ecc72954f0fb0652a62ac5988798e6b8a981698e37cc3053d231a31ae54d0b31c5bc2ccdf4aca55b43160195bd5b12b01931c6dabeca85cc39d2b65436c51d0353cad9536042ce55cc70c315f2ae639532956d0c72461ce95895a061be5bd5b095ade09248cc757c5bd5710313a14140cc753d754c5990a8b2a0ca302b295535a368294e1063ad60c131d4f5b4cab0a2ca18ec28490c22566155109d55429e654eb2765a90229e1226089797e33c294d70a514e28e7d8818eb1512954f1ae638b0a7e31630aa99612769592ac484bc9f9f637c0ca2c9992da284d70cc932618d69c22464accc895ada18e4fc95822b32b294a1221f66c4e112b5b4c084c89b92f17e7095a12f2061e6a79324284c84c97e2ec2fc679c62ac2fd3727e10e05a678ab1c208a4c98e1f63ac13222986958b3295851531534ac6649b8208e131c5984dce14ad810891326640c7104449aec08818c709270aca5a8285ed5541aed6831d4714f4dc918bba1e4ada52a21221c613263840cd74dc33d0f2464ad816146055525539)

set_option maxHeartbeats 0 in
private def part5 : ClosedState 140 279 (0x4040010140000001000000000000000000000000, 0x7e0000005110000000000000000000000000) :=
  br 196 (pk 9 20 0x738d72a42e80d74c4a91852e25c91aaa82e5852e23028683e83e8b953c0d56d2a565036a060dab29713b429c5f8b7196346678719ce3626b84f8eb1ae9f876a560c338c678a79ce35c17e819d6638148ba9863b4ca9de1fd59c7792b015164e6836b0a0ef605956b431c76854d0338c3b4619de4ec07d59cca93a75830d032666bae214f2ae6785f9ae14e77a1a02a2da2d653c768dac28678819c631c57cd70e30f335c6d5c459435c758759c6a79574352912b0cf15743d3113719e9d89995309b9f66390f206a7840ccf14f2ae52c638cf30c4dcfb3bc2ae21665a662ae7d8679862d652c6395f10327e5bc9b99ea79ce1c626e4ec31d6d06555c4dd533ec1845d49b8ca81821ce74cc57caba166b831c872be4a4679da5494a0ed0b453d290348a10fa6d8cb1de2067184395f32a1843e82bdfd554a9a6210e9d84fc592ee13f2a67d98e6b820c22c30a9e718cf19613138c7d27618e6b94a14a76952296266af852b2a16b2bd551554ec31cd716b32a296b2a52b88ea1ce13a3a84d8c31ce5884791a1b633c014e71952c43a88d1f414f0c4651a5434a50a3b2a5c4434654d75d4c2a520821d632a54d3139c1ce209ae19e4889891a448678c30b710b30ce312320638c6b8c33bc48c758ca9032566188592b1f4e70959c6998a79550fa0de6b91a5c92a091594529312ea2eab786109d0d71943bc738a51f439c6b91a0fa4ed295c41866b87790b26e678ca8738ba948891621724692a07d6545885c91a07d654a5434b5) (br 148 (br 90 (pk 6 10 0x2060eb1533b50324409e7594a1da3084682841d3ac11a30c30cb335c678fa1ae52ae22e22641f4b111a30252a1a18e302174469d60e7604435751f40a2ba8b124495) (br 74 (pk 8 14 0x21eb194f38c40c186ad9de206799ae28e53ceb07784a73860c251226d853d676d41ce7d8c312f43430cdb0e719536d6f0d71b6b5b4a0eb4bc59c3426d8e754d0f51442c2ed632ce18e4fca5097176ca8b788790b56c42d672bed484fd632be5ac58d9568421ead9670b59ae59c30cb5ab6818b38738eb58cb598e0f335c7389154c6bc489f5091654db605851a113f04c8c3515a9362605950db1b1352604d71d63a83c8990c23425494aba83a8a52c60caaf89fad630c3ac33c6dac659c3cc6d93230c53b5a30228a3a848ce31d652aea0992c6d689790f604264b59721d63cca56144bc73873a7e1866d89d8879c624642ce71b6b38d78db27e3ad5b65571) (pk 9 15 0xa791a6c43bca78db382c086c48d015062c0b0a0af1c6a78a79ae3ac29e48b621d635d814341726b9812dab8835c35db51f4308991815c4a91655d412f3bc63b025d4b682cc0e6369de468ad61436c30cef13a2b47688d5c43eca59b109782a13a6db025b4ba876854d9327e3cca59b603a4bca59deb887580bcfb03125e468ad3bc284db614650e31b618143ced11a35c5946b45d1321de2967191a32952a28594e30c335c10e678e308735cef0cf1ae4f86b98e17e172678799ae19623c3ccd71373ecef0ed1d635d3f05f9ae63b0a1373bc40d670a721e4dc59cef0a131ce30f30f33bc9f8c735c2ec6a5652da05226e778329ae31d8170440c4fceb063a5e718799aeb88da0b19c6a785c8a7ba2685850ef1d60c738c75a9eca86b8e30fb29e75852ce30e358c0cca79d6d8831d4f0e31ae978638ef4dd8159432a77858d472be6b877a5eb8a1a29e30c0327d8c335c658189f537a33aa29751f57340d595061b2a1de4347d68431c58cc35c41e46138c5c433cba8fa2e25d4679570d4ed2a4a500d097a8ac086a41a5816c56506bada29e3bc7687694a2ee1b6639aec09520a931cbb89f92f065a06a386d9de7587594a1633ec3ec85aee0fb36cc70db5acd75c475))) (br 92 (pk 8 16 0x1c50ed5c45497517727613631c95b02262ba8738ed27613a758639aeb885d4cab021de30a194349ce35c76ae2548b88538bb1d6614a89813bd0d2941d62e877b2a1de33ced0a5434b50a59321533bc639ae27643c918eb0eb2e285885a6e678ca95109d90e266cab021334ed7138c950290cf1aeb88778ba0ef30c7d0cb12b39c2349d9de25631ceb1c62844ccd710318e4fc9586393f514265656b428a738679d61ce33c9585098e718639aeb88da2ca1c6b884acc32662e8718ef29e4cc690c30d236831c678da1a4ed2a429e2fccf1ae2062fc6b8cb3bd0d13f0c094f1ae8192327e02a95aca0d62846b8c09330c5850c7099a06062639c607d30c6b9de28a76ae21de12b61ce713b35c20667a9e4cca919440c3ac7785d4ef1941ae528fa2357108d434b5042c99614ba9952be5c440c48c819de14a7599e1de31cd714329648c7792b29e4cc614ba8e69335c4ca8ba8fa528c2971234e3255a9) (pk 9 17 0x16a1e652c3aa8a29e02a6b9370f30f336c3ccc7514ba829c650778ca31cd71425286b8ea368b18778c336c1bcd714f1b632a9889890312f604d70c285d39c42cd7294c704ecef6543e8544d727652a6e0c331c5c4f31812be4ecb893109b296619b6a292a09d92e14e818bb0da528a892a2d45d453cbbaa25c45c42d42d5714ec979de0ef2956535c5c413c67aea594514515712a24a9b68686384e87d36c738d714b23405a3e9dd38a2e246885aea1ce3bc718719361f618e6d80ec858fa296469c66184c86d99e39c0ba679c657d4f09b2ee28e5dd7118e0fa57d4f35d651941dec087d8e71c63bd4506d88731c4e84399538c51c77a8a9893b1371de40c605771032164bcc735c7509f92f2ce52caf9b6186778d68e7604ba873b0a0e74c40c24cb0a06d8ba21e778e7515716540e342d451d4276a2898b0a0ef296a2ae24692a26e5949793329e30286887a5607542c254c331c1d4348610a798e2ae53ce31ae2566586b8cb30c650d709d1ae9f865a563e85d4b88ca10b31d45254e710d26e1ce6588789d17553ce310d35c694a28a2aea28a4e93707538c651452ea06530d711324a9de5283ecc70a2ae23a8f69451450d4a53b4a9)))

set_option maxHeartbeats 0 in
private def part6 : ClosedState 140 279 (0x4040010140000000000000000000000000000000, 0x7e0000005111000000000000000000000000) :=
  br 112 (br 90 (br 184 (pk 8 13 0x54c9f8c72de3bac08d08818a99f652854c67a7e3dc58d23206b0853902ba840c9594a0a731c816142de958b18818a562db10f709a194a90a9604206468a89021da234a955461476835d03295750430a931c54c26d5b40c166206549be39d2b097aa651c615771fd30ac08a38c74c57515b13617e39d2b054abe63895aa2cab925c84e93f030d8118135d0313f4ad6f06b943604a898e1ce27e598b798b17552c4da0631c40ca89025c85f8559ae17230c6b98b40c958a194b0b30bf39d2b15f40c59c818e7286918f731ca9048c81aea54ac2d48a89551422063289f9232563e89192b0d740c8d18532a4ec0652b1857244ad5120462c40c7daea3161035bd852eaaf881a965944fca59231f6206c5aaa10248c7d86385f9ee3d83eddb175614b28ca2ce3ed83256a99612a589) (pk 9 15 0xb2a0616540d3715131c1c40d44916f26e2ca6b895986328398b307935c124a88798a3a0648c978e25398e9c814b120f70643c87d90b1e603259a7e14e2cc4885998633c0d44fc3cc4da8e57c911471e4d740c53c42d6716611659c7931d2913f14715f33d030d7166234610619223888198e0c735c1ce9593f09b40c8d2e41be316818c7342949511e4310949ee216296598991721f65953910b0993ec0649c966312b099e9f826e5bcc594f6a4c898959462429c9ba52ba83cac2818a78e70545393ad2f04f1767b93713f3cc0c4594791852ca9c89caa285829d2f16150ca393713953c98a06638c2863a6e1ad6a4d89910b9625652c2959021564cc5d8ab92e4c46184d94f2665f89d95b0ab2944ccb318555c989ee1ce37ca393116515725c55cb32626ba160bf39c1225f9ee918b289b92909b2eea9aea352b08479292c25f89b9291326787d9614cc584584e707f3dc3eccf48c5dc5c9372521774a457d3733d0b4fc0ab59c25e5989b39d231571755546a5652c61a959543075165285530bdb122ea98ace0cac0a166384a57515a3024ecb30ba8ba1e4268538ca5c89dac214208b39c9b166618af8a795f33c54d3f16602e4a44c49faa6c684ed290b34dc6f0ba94a2445393616633c9dac26b891801a919660ea4db0606a3d859c790ea5386b85399e29e918ca0a751c6254f28654d3131d030a59ce18ea395b18b2ee18631d8116f27ec88c0b12b28738df0c3595614aca9)) (br 170 (pk 9 16 0x584b395318b2a6b88b8a7e0bf1142a62292e1964490d0c340c7b8a781a97e9f91a2e24fc3dc306638f748c9f89a27e2464fcc72241141149193f5c423581181654352743ec4dd0327e67408a7d8ed5d462ceab4a2ee10b3ec9193b2d6869536443dc3b5230d70b092e678cb40c53c6fa1a54d8114b2de0a1a8a584b799e8186798e3dc5bcb5a4619e18e6f8ed4fd711d45d45d4b5b2221662c9dae229ec084fd910cf60425e7dae2ee89d9770bbb4218b3ed3f5c5c510b07d94f4fd0310b27e5f8858f72066191a328c28a887d4340645dc9d92327e2462ced8891aa2604c74349d1c126e2164bc918f754c32d3f0890e326eca871b8a4e89d93727e0bf3dd230cb40c8d091891aee60436d3b58448c97865a06718bb87da7e40d3709b97e27e37ccb54c2a6604c58a5a628587694f48c48c54c67a9e29e98a06638bb87e5773ec0153b09d99e31d030cf19631d234347503eccf37c4dc859b619642d5313752c126659530cb42d3f0df2ee62c1d58118663853d3f18e9186398527e18e9881750d2c267a0632952c48e08a993a13740c32d3f081b2a4e830c39ccb54c6056f26e4689b97b09bb2ab28a994f1535dce0b120cf40c3b523604751232ee6346843dd232eec084b93f594652a489410b2fc48ccb26e3295209204530c6595240b0a9c81898910221648c9fae20921ae188189394fc598154315c41e48123430227e32ae23e8ca93a12309fa06dc91a3225c5c52ca548fa9893ba0faca965434b9) (br 162 (pk 9 16 0x9d89dade1ae3ec52ac610d5dc30a52aa6ba8c2ada28e30a65412e859b62966382dccf1470cf4ed8540d67086aeeb78529473426142fc37ca3a16bbaa6206684295855b5810a3aa62ce50cc70bf15a3b58512f05da5e7d830d2f05957d031032b4b307d8ea3b4cf0cb1972fc27c6385697e0ea76ace2ce1da67a062a630a5d56717533c5d433ec9aa65f9f69f873865a7e1aea385f8cf0b751c1ec67a7e7d94ab883ed6726e2ee5c4c71572762be99a1a1be2ce5c4ba9961677bc2b5712fc294ba8b199e2ce5f8738cb99e2fd710cf5acfb4fc5bc37d5f26e1f63b43b55f2d69fa06b081b4c719132a818988ca2be39c5b432d973461cee4a8e32e7253f25e5281edf513f58440c1b4a55c41d6528b2d683d84fced13f25e52ae26542942628183694a3c840c8d15a2623c86218e4ec40d4f10b54d816e58518509f94ab880a4a51e42a6c8885ae2031c79294654555c5032c2e48ca8caae2216c2aa2408362c2ae25d4c09dd09d09d605952ca062644b28614a3b620f2e4863a5eb895114f26e26e8582ab92c094a8684bca3b0258498835c291642c2c19570f44cc5d0cf0291da3687388d2662e82eb9281839a8194a20646965194a902eca526e639ee5c81646386393a2b5810d8b22408a9854d6742c654a59653261ce32aa3ab66442eaa3876abed0a06548768a9a5e53c2b65493a2e4b2b5a1ee3ac2ce61a060df2ce5298e36c3ac858978469ae818f31b63dd3b0468a10308a9654ad15319e52a060ed40cc751c36d4f61435c244cf16e2fc638a1025ca540cc897217e244ad16b1da163684fb19142ca903ed0307168450876972c28d0952ba85686d9752a5654fd29) (br 58 (pk 9 17 0x1812a4196204a95c40ed0d71968192b2a5811cd585a50e29954fc868b3867a8e246a990d60448c196999235dc0150d58468c31d7705f8c72958b0e718b4fc62ccea8e31c9d06598e33c8110b06b48c1f69fac61333ec7b9235dd615c43ec59cbda4627e59cad99542c07231d4740c4fc86b2260421abbac206517e54835c5f9526450d26431c86836ce30e72742646f8ed31c4fc328a51dab0952b8b52ba8c08638f70cf42c296c88e326e26e4ac9fac27d831c40ae2ca856d0353ca959460457d711670ed585a512f14b62cb78bba6e2de1f69ba7e1ee2ae8598e09b19e32d4f29657d0316b1672ee18ec5a962deafae21e129453c48d811da685dd36a102fa8658c730618e978638cb51cb39811f55dd7154c37c4cc91891aeeaf881a9e55ca9a1aba8958cf0c227e43595081a7ea7aca0da29456831d6132a2163168187d9034dcb783b5dd3eaa9aea12b1f5652a448c53c249811812a565059923206678e697e24663831ca9285754348962459c32c48cbf34ac089190b5841be658c70af8c2244c097e28432c5f95a13f0cb435912c22eec0952b284dc910df16e10b37ccb0791026393a13f1b627e858a995b32a5ac76a465f84fd0b16748cc716320613f39d23216659521f652aea948d88a7865952ca92b0a9256256cab0254433c6386d0c728419e3695a27e2565f8cf13f31ca9032cfb204684679772a5d559539) (br 178 (pk 9 16 0x1912b245851810bf1850d10d092244a102a8cf4344095a36225e4fc9115b27ee0853db10550f753d81614784d89022061f65b81889fa9e143435811226786f94f32c27c18448a1a5f84098e5287850d2852909fa9e2861e6a7b2a5d426e3ed630f318ea7b0a18e2dc50d9529ec89611423c85bc9f99633c1c4c708199e32a62cc720427e18e958b20c76c4d4902d689f85d8cf40c9582c98ec2831c36863902528618fa5086d8cb19e0ca4bc9f89f99e754810db2564fc4bc9f8b313740c958de1864d977614ad4e41244886d5850c75c58106d0aa32a614a54e49901903142c0c50325612453c7919531228e54c32855256d8a7214a56ca785298e54c598ada56c0894840c81256d49912c2ea86153936260432ac09a9295ad014a6fb52d88ca86f92f1ee42c9580e9dad4b02b884bc95b6235226e4adb107d6558108b1d653c15436b021d653cc88f252a1a5c88192b15b14b27e8592b37c4dc868a393725e8192b27e7d89f86793f40d4f05f95a216bb8bba7e9c854c9f89f9ee2d662d03644b08e09a536a615814a46143eb121464ac59d0b0b70a327e6583097e7d8639033b42e59505c8cb18e81a9e07d64c21ac9b02256b6886b2a27e19e31d0353d890610fa0fa4087d8bf18e328769952e53909f9f62a637c6383e93f6550b0b715f296678c740d29294a9) (br 186 (pk 8 15 0x4515b5c4a9062d712a49d0659520a92249d6245b52917277413f2e453cc710338c5dd37624c08735896a4d09611031f62aec8961302685291910e4aa61232e4a78264b954d816e468420663932204e88b96a42a457c97a060f2604c70c0a066443b5a113f09ba8e6f832ca913f2fcfb6e5534a42cc818a78b3aa64a448c948ca20431081a52308599222063ec37d5f2ae206a78d183ee05724d0aa654b12c2813e39cb5a0617e85853d3f48c40c40a5e19631c0649d1021be2165f8c713a205b9342a995214f102a98f2e08818f72b6584a594732a5dc20654a620dac08166b38e348c60c9183d8cf4fc4fd473ec34659c6bac60cac5a060e71c61ee548b348c68cc5a065cb7218e09d3ec35d0318e54862d031032a456d812e4b0b522962462ce81aa672452c0c553604206b395f0f71f618e9787da8e30ab39811675dd532a5895c4a5) (pk 9 17 0x1956a44a5a131216f2a458d2f1892dea7b822be252312b786b972a38afa5e272a7b0a06d40c205293121124e448c94840d4f4e4796144c835cb392f37c4c95263838cafa726245ac9d98937c30ac4a8e9585c854b1234294aa614712353ca91236b41b41da919525dd6713728e9583cc759234a40d4bb8612a45c8919a10512e494a9686858ccb0992e451d5b06b97232d4f0768df2cc62cd08ed2a432c59a722645b44c972a985ac94ace2522d681a9e1da1564c96d54cc70918c725ea78658612a453c5397286831ce726e56c2e5474ad850b935a252c281656731c56d2b02fd232662469482e8612a448cb953c1be53c97a52ada1acab0213316b2de9793740c9589b8b793948c48c59caf9892de9784b98918957d371894ed0313900a9dac4aa61e614e7389c89db126fa56c289d92325642c6f8bb881a9e2566f9722a627648d4f6250d5440df42c2fcab9f61f676a7e1ce3ec57cdf4ac0fb5dc724b90e4aeec4a7e4adad2051772763c8e695286ac221a2a26388194727e4ac052a3881a763dc1b52b37c7a46c4c0b92b58918a8a064ac9908182a2069f9da5c857cb3881a7ed8876aa2c4832c54cfb1941964acdf1da5c95228e4bc284998993022a87388218f1ee2a9020f41032562a8638625cb520ba07d724b92a4064c0891933256a88c998b06fa5640d5f2a58965571))))))) (br 92 (br 105 (pk 9 17 0x29c3bc40c618df595990c0aca1743ad2b0df3bd7102065399e2e82e9813121beccaca8681b4c306d2c40cc992b46645885d0514349d0b116e16e868ef2564ec48c959031de2064c9862ca4ac39d0d5ac8d0c34cc3bc0c4819ce1ce1ce779562e20b2778f7264594514988eb39c810812065889f92b189272868b28fa12b6042493926426495aa219e28e1f445a061ce9592338c39c679233ac4ecf75ac30a8785984ecb32c44c45985d01d5942cc8d5c41326788d164092558990492da4eccf00ab62588da818a39712a27144684c8b1654b2a5605d54c4dc95aca0da469de1372349884fc85a8a0bab19312ac5b8b193733d0d37c1746e437dc5614234c2ae26542e2ca8169d69582dcf718537c58a1a9990a2ca346ba84e98e3463ad2b1452aa18e988ad92b05ba8e989ce35d030e72e21710c3132c29ce818594e74ad6b02d0591741646046d2341b4c28b8a7e33d6508d2ca958c286ba7e062aa93113b30cef37c2053319430c274e7042862062738b893733c5d4c33bc3bc8b0a98621222a63ac998778f71d6b890a224ab0ab122679662e26387b8619de262154329ce1aeb29320f7614778779d627e4c44c5031de738779864689b92b2a6544554a8a7233254c9ca622a230a9c86182b8c365446a62778f70c34ec31c144b8a561de618ab19e75902143604055ad1392244882449cb2a4087789893b3dc6f8af9672d635c545632627386f93330c8d434b5) (br 113 (br 149 (pk 8 16 0xbf2e218e12e31d510c72c6b89020e75c458c8107394712e618df18e2e82e8d2164a913b2c606fabeccada27657d616941644ecb18ca98e50877957014ae2a38b6abe988af9660bf0540b2638a96558b61456cc28af8a58a3ab657d710614df57cabb3298837c632ae166af9d6352b18759630c18a5ae26184395f31d31195750ef2b62cc0bc54c6155f37c599d62ae57cb8ac6b28294ab1623ac5c45382dc58a626f8eb31c851472ae57c2ea61873ad657d630ef4ec95) (pk 9 17 0xc294a2b6a7852ada4ec514b18e71868784ed5b2d685852a6226253d2308594a48ced10b04ba1e6f82dc850bb1524c4a54cc14ab09da016a5e7b92314509d15252a1e619661d60c65288702552f3acb704a9d655887a6228e10e2546b4b295e738a391621e2c60b658ceb51c2fc57a5e152a593b29c10ea2857a621ce595631452623acafa8616319d4b0974ec68c9da5e7685aceb1455545ad3116558c2c55b1551672ac59d4509f0952aceb4bc2cab38198b113e2554752c59caf82e95627d3b37c5ac5acbdace2ea988bdaaa0df5ad2f1312aa9d84ba86a799e12e4eca396b13728e53857cb5a66262294a739c57c9b84f84f91a9d82953b29c12aaf93b4ccb705ad47276538b593b53ccf35c53c27c4c4a51312ac5884f8a516267a8e19e2c49994f43c5b996818a58818979567593112916e17115e919da27643cdf32c0bf1564a9da29c53c5d49da464dc9714f05b48c979d66787b8ab96d09b5952f14f43c43c2552325ee68b18bb0ad9672acb19d61ee3ad2315324687aea619de04b37c4382398621ea78bdac62c6ce80b443a1e14e81861a16c582a69495f43cd710f04392937c4a4a71868594210f3b46053718615357cc086bada30d0b25c37c294a70379022544b9da12a61966206206b5885a9615e57d4307b14343c39d0b58c5aca58a5966186a1ada25ea799e2be0d65546b9be1ae5384f8a71be418a12860aa254cc8b713930c40cb890609d2c4bf4bc55c57d47095063252528b71865084a89f12f294bf42ceb0589be0ca10e529da50c2ce58cba82cb2a2ea2157151c1be528529daafa160b119e6f8c315f50ca7a1e9882c4a712f30c2e2aa94325e768b58679860ca2a6529da98833c5894e14a4a4594caae261ada3161526596b1d62aa594ba96d52c52c654af96550c5bca5aaa2ea57d313bc5b4af92954d4f48cc7)) (br 107 (pk 9 16 0x17b2ec6393f0c30cb1daaf92f15b54d0f0a9a5e7ba8611625c5545a8cf2ec16656cdf2ac618a18cb03d8a53b41bcb52cc4c47345554f1b41b49930c264558931520993bcc30991853b437cc307b15630cb52cd5343c126558554b09cd1b42d49930c61c294c354cf70c30ab2a632c2d62645192a10628c5494a11a294b530cf74353b0619be04a89e1865a891312769662a69f810a98abe5acad92f13115b2626f9370852da59aa62629f89fac215125ca78bbab60b52a452aa62b610f5dd530a5584b330cf715b2c609756c558bb2cc14e558cb4fce74cc1da2723b427c559be9f8146ad9632ac58d4f0a1b2a33cb53bc2cca189f12663a5e0854bc528d284f8ab37d3f0852d654d0d4cceb04e55f3ac3b49703795f3b47397616a12e14a5a9da8782944b8afa629996b13117632c56c989561164f84c4832dcdf13b30a3ca5a86053b156529da5485985296a5ac215330bb8c62ae41855ac604304f5dcb1a8e618c497154c6045cd712c6132b58b8aa22a2af9532ae999be39d0d1290530bb54cdf1430a958c2942ea4a932a9851d535c4ed09730cc742c0f687853a7619631c20c9d94ea3811627c478652da9994357c0c66f856d9957d473ac31656c56d534fc54d37046ab6a390b0a114a16646a7609628e85859a762bc51c9d946244990758a54eca709d8eb54c11a75abe9996e1472765387793b28e594b096a28e13e9f85296a2fd6b13b189214b2a9e6785b4b78ef2ce2d6b0a7618ea7854c4316d53cb0a6609731d4730c143294bb152132174b505529e5acca85384c8a9a1e5d85ac9928c5494a30e5aca7aca2a64a43e92a2c830eb896a32a4dc58d4729c56c614adabe54cb295153c50c5c44916d31230ab8ace5456b16d16d54c5456b0caa8ab8a6642857c9b8a994625c4cca92942e29996b1510a7132b8b2a428caaaa18154cb584c83294a235712d58d13f1714cd6139d03) (br 101 (pk 9 17 0xb389f90f53c2a443d2b30c25c2ed2b09d10f2ecb30530c32a64fcab143194a94cc4fc31c9fa464cc4fd0f08f1394fc6155f21e9588682a90221a21a2a94a14b2045d18521e5548d4c4a796a14a7343dc87aea19e4ec295310e750caaa9e15258c58d0f0b1a62958b193b33cb53bc434296a7833cef30d230589062dc11aa3986818a3a560b73dc27c599ce99848cef1ee2e227e8689f84b8a511aaf8bf4ac999ce21a10d2950333cb53ac5c46b4a9095aca19e2845d15427c3293a05d0c4678ab0ab11259817459986778c709891e0f62764b98633ca901515619e3c86193a2850d2d439c33cc49394c4598949311e43284184e93119e3c8650cf1f5710c70c33bc2cc664c2a629588592b2766b443c98887a8ab893a2ec2cccf1b41ee2b8879032164ac678f212b1f4890790b88f24e89990f2764ac5b5312245d13109717633c291b462c238ca5486784e84ea8e858af8f74cc3ac4c49d17695a1a52827c7792b1b43bc9593f2a42667589712b39c550148620f25987d0652a428e85a1a2ce9594a1661d64ad0d10f2664aca7895a765496a46823443c818a11b4a52c4df0e70af9d65c42d45286558c4c48731c4fcb313f17e0790871b4a50ca1025a89892e2625d9ce958c0873ac64ec59d3137c554a1852a622969d81eac64e41b4b88294574c52b3bc02aa28b29026644fd7106b0c4a8e4fd55142c28b18c709fa8a4c4235635c45159915425c2cc988c18ab10e3689737c2ec4b99e2fc25cc716e528a389b06514213646ae214a63851d6314f1dea596113131c812d50306d28e58c5c53117e2dc408594b89432629f93e0794c44b84b8ca1025a8584c096359cd495116e5298e2625993b42ced) (br 103 (br 119 (pk 7 12 0x14b0e758c2d4eb29e2b62ac2cab194f1d65aa8e3c65c41b5470eb29eafa86055ac65d85d486ac65145ed4f40c1392d5633ad2f0ab14b5545d55b0b357c18e29654986b682aced08b296638639612964e4b558c40c4342dd3126d4f0a718610d2aaa78c317121a5a8b6186585633ad2309f18628e29c7695620617640caa96f53c4bc919da4b82ccbb15b2be8194b2ae58c2ec61ade5844bcb19d65aa7616a2cd37) (pk 9 18 0xaf214b30919662c6819762fc54428a63ace15e166b38fab58558bb12323c204b314b0b348c15e57d7150d311232fcb5015a8658c5aca382d5710b55ac55a86818b1a4605a9528189752ca726e0bb48c4fca1841ace132a88cc87d16abd85a8b156c5acb295f52c0cca897681a9e17652c2c6a1a1e123296598bf09728ead8bd95b296a7a0661826c52cc70b097158c58d5b4fd0b1632e62c62c6b9a7e1396ed471632e610e41a961634fca596609716ab3a762da2c69f82547b09530d471874ec4ecb356c13f59c8308356ca593b53d0337c4ec2d53f25e045906918cc8d28df2c6b38b593b4c4aa80bcb1a462be9d91e818ab83d93b40c0bcc196348d0d04899948d3f53c27eb895518159416ab3ad630c5c429e3e8b896a818b59714fc0f6819574356350c53c1bea593b16b50c55432ad28369713326face58ca1a8e33227647858d233065ac9dace2ea98955286a7a062d660c585630a2aceb98b5a9e554a18a29832c62aa116b8a86858a195502f53c59d6348c5ba7e2ea60cb18b1a7e2d6a793b0e7156a18ab8b59434fd0b053c97294554b88a7b0258c8548c294b5434a70a7a461be979362be16a9794f0a70a52d445a7e0a769448d0b434bf3ac4ec296b38b59952a25546a4b7aca2deb8a8611e52d5b12f2e2598b8ac22d62ac598bf2b652c2a2408a90812e6b8a86a2856ca5ae215e56d4717150d3105aace336348c325e9d8a28b52ca2a45f8b3b0a06b20cb58bf286bd8bb2b64ec6b4af93b52d4f40c5cc56ca5ace29618ea395f4c49d82a259d6b27656c5d4b597f52d0353c5cca7a7e9186393b1832c63062dd73171296296b996351c4fd4f276538ad91e2fc51c5c56550c58c0bd4f17e16320c4d8a791e638a78b0ac69f94348c58c37cb18bf18150d031434fd2f3aced)) (br 99 (pk 9 18 0xa190309517e10d14a988972cd0b10f1063bc5f97602a2aeca895167294ba85dd852cab1a560be0830af2cd6760440dc91674e4a8ad62e2604a88790aa2e20aac0951294554605851942a41a450c5c4afa563694a2ca2a8a18cad482a4a54e450d2912b2c62cca181fae20da319293ac21c605710caace2dca50bf2060831d62cd6748d554c43bc9b8c58b32621034dd0b13150c50ceb29426e859431d632a8a7685ac59ca896d52c302b7824a963b49b176918554b398b2d64c8aa88f0c616b6045ad510bb6649948c3b4a39530875ad3140c0b7194ed16357c435293ad4f0a1a161512724c85d10d2949b0a52ec17677820939204b310d0990f65ac1ed2340d4f09c89210276842c6529531042cb1a862cc959292042cca53acb50972622cc26c26c5d84d8bb21c94a9e9182dab38b6a9e91a961512cea792f0b8a6287a8616750c4a4b33ac59c4e8b3047ac62cc2553126454c5a887897194ab96521d2b30c16653cb68a783faa62cd8b0b35ac26cb590f4c5030528af8992e2b994e12f5cca5822d534c49f97e85854c2cd712beb1810630d672aea396b052b023b43b44cae22d553163166afa621669fa5614e20c2fd0b27e0a51fc1fc294b12fc59c54d5f252a78ef4bc316a381f84e8a512a5b89f57d2b3acdf) (pk 9 18 0x27e4343b45285dc57d2f28e52a1a31628e25c950ab1da294a91169f8528b895f2d62e2ad851ace0ba2ce529522a645a7e2e22e6a38b8a963025c5530a557d0d4c4b6a1616e2ad0f1de2c254c858558afa165284197325c5856b29614a2be594b71cead8978a595b39d4f0aaa1614aa58b78872da16e29652ae213359cab54c39c5889f956b5a62818b396b0a351ca59570851da1325285296aa9899abe958588a516e28e55897857cb8929164e712a1ce5284e8a510a0394bc952c418c59cafa662be59d2f15f254b705c463214528af92f254ab40c26c28e3194a0a551cab13f2dc4fc4fc539562ca57cb729e81831a66868a98358ab4bcef03b8a392a7383b94a19521446851cafa1a528a395f2c24a96e1162c24a962959d617e2960da2964aa8e16d4ecad89da96a784ed310368951754c4aaa8ead93602e89516ab3a6653c4c50f0970953ad2f2fd0304da9e0d656ca784d94f3dd3301ca962ce56cb1a8e858a797710b56d2f4344cc2d42d53b18d4bd0307f09b0ab59d3313b40d0f1770b6956a992f3dcb30eb2b61564d85aa961ee1b4234074b52653b05286d4ec2aceb4bc11e2ae555311669da1e7786355b296584133615312c65b41fcadaeaa996b2760ef4c56f09daa6878152b69614ecb5aae30a6542a4b50ab32aba8c28ca9995d5712760435c49d9d60cc8da2a4a55b5470b394a2ccb18a59473ad654acc3))))))) (br 88 (pk 7 12 0x36c9517e31c428b51812c25282ccdb15f40c448850c098e52a8a4fc30c5dc9193f31c18cdb07d10a17e2066394aa2871a7610a2d44c4154c72549966409255455b2a24451c97b020ca92ac0a62122a78528c31232be6d952c4828e7192f21e33252b4a19940d9506f92a2ce54d81152aa8548798c70a52042a6979c62aceb59539) (br 84 (br 162 (pk 9 16 0xa9a1e276778779122ee1531467d9de5282f8b8a669f825e42c7525c2ccef1332166f825cdb38c42c890ab0ab93725e5988592f25cdb26c40c16451c8f42ca515316b15612e6d9533ec266a9a166b97e1de21e39c7796637c276778949531de599ae10b0ab3bcd7294bb10f21612e978949711532158510b08736d7701d55325c2a62fd0b156599ae11257810e27ca99f66ba7e17316650c6ba1627e7d877857d0f1f62f685b0a7184bca996b0a7b726a5831536658540ca531c326cc8bd8bdb32b29472d64ec2c6578b59669f89d8578b99432ec2cd3f3ed2f0b99851635c53f1631c60de2acb31362fcdb43c664b080387381a92e53889166578478b317e2244894a8199e13b5dc3ed53035216639030870971422e8778e7204266878df2064a44091a18e32259487133286b88878d71be9d8ab8aba1e40d29114b30a3a0642d5b12f21e1f625c52c9d8a31f44bcb317e8199e067a8618b615532768789d86baa631d2f26642c2cd03294c3) (pk 9 15 0x26ce312a2d42eed2ac20c76042449516a0279666f8a39c62066794adc87189516a2ca52a7232a6145a89190329529137049a7e31c9b9f61292e27daa618ea185c4db09154d3313318e5c414aaf97154d0b052ae22e2b089f9852e2dc87b5654e45c52958c252ad8c28245856644a52f54c54c5c4a750c1d54707dab630aa9a66c09ae1de1c6918948df04b8d27197e12a4fc25d0333c2146047510312948c951124fcc70a98e325c31c8913733c36c9496b28654d3f13f4ccd70778c7034b0a9492a2d4c309b0890ea7d8bb2be16e4bc3ecb590e57c2eca584392a26c47a46718c307d0a59c6b388f37c17e38d032864fc9b99e2be4fc779ae21e48ca9a5252a9e14a4a4a5881a9e2eeb386e4a51b64ac5dc56c9197759d99654215b52a61ae1862accf1a91a430c6792b2956107b026ce31ae5298642d7109504b92a678719531291a4c30df1992e26b88199e52b0a1532c26b8a5961035294cf2d41c6c09715553b)) (pk 7 11 0xaa65448835d5532a9881c8a532a09298b0a32a2aa989021e418ebb86248912232aa88d68916049512b15313165448aaa3160a531ceb594814e435ca986789c85c5951541558135c6653b1530a99ce4e4c71332166b839d230af40ccf4c49513b0e731c244989a6409321955d435d7130218e37ac286baea18131c891532061e40d46b8c0912ba88a30a5d4812941e66b83ccd74fc50ca58d31965850324529))))

set_option maxHeartbeats 0 in
private def part7 : ClosedState 140 279 (0x4040010140000000000000000000000000000000, 0x7e0000005110000000000000000000000000) :=
  br 96 part5 part6

set_option maxHeartbeats 0 in
private def part8 : ClosedState 140 279 (0x4040010140000000000000000000000000000000, 0x7e0000001110000000000000000000000000) :=
  br 110 part4 part7

set_option maxHeartbeats 0 in
private def part9 : ClosedState 140 279 (0x4040010140000000000000000000000000000000, 0x7e0000001010000000000000000000000000) :=
  br 104 part3 part8

set_option maxHeartbeats 0 in
private def part10 : ClosedState 140 279 (0x4040010140000000000000000000000000000000, 0x7e0000001000000000000000000000000000) :=
  br 100 part2 part9

set_option maxHeartbeats 0 in
private def part11 : ClosedState 140 279 (0x4040010140000000000000000000000000000000, 0x7e0000000000000000000000000000000000) :=
  br 108 part1 part10

end Mirror279
open Mirror279

set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1.H1 := by
  intro c hc ha
  obtain ⟨F,hF,hq⟩ := hc
  rw [List.mem_singleton] at hF
  subst F
  have hs : ∀ i : ℕ, i < 0 → c (139 - i) = c (139 + i) := by intro i hi; omega
  exact close_prescribed hq (not_goal hs ha) part11
