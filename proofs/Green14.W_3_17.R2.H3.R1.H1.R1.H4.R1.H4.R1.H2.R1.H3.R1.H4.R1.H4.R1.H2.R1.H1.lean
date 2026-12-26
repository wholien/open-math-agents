import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @wholien. New certificates using @bigdegenenergy's 279-cell
-- verifier, adapted from Michael Siebert's bit-parallel propagation.
namespace Pair279

def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 16) * d < N ∧
    ∀ t : Fin 17, t.val ≤ (if b then 2 else 16) → c (a + t.val * d) = b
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
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : 2 * d ≤ 281)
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
        exfalso; apply hn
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
        exfalso; apply hn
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
      exfalso; apply hn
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
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 17) :
    Need N c j d 17 (shR1 (tiles g (low N)) (16 * d) (tiles g (low N))) := by
  intro x hx h
  obtain ⟨hx1, _⟩ := shR1_at hN hj hx (by omega) (masked_M N g hN) h
  refine ⟨hx1, ?_⟩
  by_contra hno
  push Not at hno
  apply hn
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
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 17)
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
def step (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 139 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 17 s.1) M
  (r, b)
def advance (M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance M n (step M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (560 * 2 ^ g) ∧ s.2 < 2 ^ (560 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, hmr, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 139 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 139 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr fr) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 17 s.1) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 17 s.1
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step (tiles g (low N)) s) (step_sound hN hj hn hs)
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
def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (560 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (560 * off))) (560 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 560 * (k + off) - 560 * off = 560 * k by rw [Nat.mul_add]; omega]
lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState N s := by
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
    (h1 : ClosedState 279 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 279 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 279 s :=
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
lemma not_goal {c : Nat → Bool}
    (havoid : ∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) : ¬ Goal 279 c := by
  rintro ⟨b, a, d, hd, hbd, hap⟩
  refine havoid b a d hd hbd fun t ht => hap ⟨t, ?_⟩ ht
  cases b <;> simp at ht <;> omega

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

lemma right_blue {c : Nat → Bool} {k : Nat} (hk : 0 < k) (h0 : c 128 = true)
    (hne : ∀ j : ℕ, j < k → c (128 + j) ≠ c (150 - j)) : c 150 = false := by
  have h := hne 0 hk
  simp only [Nat.add_zero, Nat.sub_zero, h0] at h
  cases hr : c 150 <;> simp_all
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

private def trail : List Nat → Nat → Nat → (Nat × Nat) → Bool
  | [], _, _, _ => false
  | fuel :: tail, g, a, s =>
    let t := advance (tiles g (low 279)) fuel s
    let a' := unresolved a t
    match Nat.beq a' 0 with
    | true => true
    | false =>
      let z := compact g a' t
      let g' := width z.count
      let u := active g' z.count
      trail tail (Nat.add g' 1) (Nat.lor u (Nat.shiftLeft u (Nat.shiftLeft 560 g')))
        (splitLanes g' (tiles g' (low 279)) (clipped g' z.red z.blue))

private lemma trail_sound {c : Nat → Bool} (hn : ¬ Goal 279 c) :
    ∀ (rounds : List Nat) (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → StateOk 279 g j c s → Bit a (560 * j) →
      trail rounds g a s = true → False := by
  intro rounds
  induction rounds with
  | nil =>
    intro g a s j hj hs ha h
    simp [trail] at h
  | cons fuel rounds ih =>
    intro g a s j hj hs ha h
    let t := advance (tiles g (low 279)) fuel s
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

private def rejectFast (g h code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add h 1) code s
  (Nat.ble z.size (Nat.shiftLeft 1 g)) &&
    trail [3, 2, 2, 6] g (active g z.size) (clipped g z.red z.blue)

private lemma rejectFast_sound {g h code : Nat} {s : Nat × Nat}
    (hchk : rejectFast g h code s = true) : ClosedState 279 s := by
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
  exact trail_sound hn [3, 2, 2, 6] _ _ _ j hj' (clip_sound hfr hfb) (active_bit hj' hj) htrail


private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h code s = true := by decide +kernel) :
    ClosedState 279 s := rejectFast_sound hok


lemma finish {c : Nat → Bool} {l : List (Nat × Bool)} (hl : prescribed c l)
    (hn : ¬ Goal 279 c) (ha : c 129 = true) (hb : c 149 = true)
    (hc : c 128 = true) (hd : c 150 = false)
    (h : ClosedState 279 (mask true ((129,true)::(149,true)::(128,true)::l),
      mask false ((150,false)::l))) : False :=
  h c hn (fact_bit (fact_bit (fact_bit (mask_fact hl true) hc) hb) ha)
    (fact_bit (mask_fact hl false) hd)

set_option maxHeartbeats 0 in
private theorem part1 : ClosedState 279 (0x22000300000000000000000000000000000000, 0x88c0808808880080000000000000000000000000) :=
  br 163 (br 167 (br 121 (br 166 (pk 6 9 0xe92c4b28a49aa1aa698868bc9fa0872c4d3051a2a18ac488a9aa7087e8e130661ceb1673355d19131219ad186a8868279aa3a4c1061312ba829caf34d930c521a3a4444cd61d69) (br 138 (pk 7 10 0x1aa384355192da326698bb85798a4643a46a8bd34c88ad21d219a3a43a4b109d354c50bd1c12b6be96d34d751591195dc758518ac9c26c80dd59043a32b285a4fd2c4d30a33555d0698649d2b282849d0cb334274568c93a4d5544192698d91aa3a42845a8a50e9324588d533549) (pk 8 15 0x2cea084c5751752fac48d50eb504fd1671a52bec18d29792c2c98d6b0e30664d7d1890a119a6aaea86873c5d5410cb91e334d560cd183f5750cd355875b40cd5f4e91ad18aba8fd074afa1aa3a57543421c1a23548f322324cd05191e434e961c3a55f032a1a70c604c49851192827e8749894359359d65175015aea7e8614fd0c51d2b2a2207959cba86a99a3a50d07ea826246a8a09891aa86b0619a3a5a30e907b434d18fe2da5d464d51172848ba8fd34c60d195bc2ce8886256d167334b2859cd31d6335755046242c5850d90bd34cbbaea9880bc732ee3121316559359c6ec16593564544e90e9073355754356908717d1426a8284868ed62436565444384314cd17d16160c2f217aea6aa920be2c42c4af4655d))) (br 166 (br 180 (pk 6 10 0x658868e11d2196beb4610611e36419ce908f385b30e119a1c2bc8709d2658a361c1a6478669d211e70ace1a21fa28c669aa23a698e91791d259c2bcc5312758519ab30e30ec488e8d50d53a4d338593) (pk 8 15 0x2be59c57c6a5870fd334e905eb0664ceb189322322d983d903b7632c705a71ab6142859156c0eec898932ab38625491c36a43f4d29895c4ac8478ed1d63a4614cb57d8311d1d66241fa758c4b22b2864ab2c986a4fd18a26c69cd31a757c1927e95f232644755895843122f82a99a19a748d59d6b283a4cb1ab13651ae2c38ac83a4fd175625712ca1fa62474ac21876ac32d8357d8148421c284a30a359c28ccd017189434b39862ce584155893541d4658869fa0653f423cbd1ba59cd3232090b125e4fd0a111d23cb39a66a859cd5314f1047b6604f162354cd60c6243358359cfb1871a611e5e55f18959c444cd3b4264284c919a196af8868cd26c1545e98a758c09712fa3025c4bea2a3545f5c10c92e22faaca1a2321892bd7d2e2628ac9830c89aac3af2159454d30c4b2613a09d17c47b0613ac4b9e34d673855d)) (br 116 (br 138 (pk 6 12 0x6e97d1bb2a2ac8229620b62a2d68afaca152618b144426c5d4b497d57c5f4c510934cd5051aea1422e4568d5132c9827b4e1111ed5f0b8aea193485653f46999230261432eb4afa1926ecbe8d5544e1) (pk 8 13 0x10952457c644c4aa230e34ea485689b11ea89869086b469db31896acc1971545410ccb2630eb08b0b12242b794104c4991955d5910baa42648baa8204abeaa211e11e625211215d55f16131257cb38558c91aa2fa5eb26187322ba8ca8bd64cc4ade6eaca16a09928c14d953123262658509b3760a6265930ad13251aca648c395130a15a2d56519a76861813664ac2b297a2a217a30a70ad20b8ad25eaea98832a254c319332a5e8cd193161324bcad2ba965504fd061c79212b48668e79a330638a3846ab266ad8506e9da0f65f46e97a30a624c38b795f6acc310919a26cd55d444461d7515f6241ddbb0ab17ac9acaa88c38618bd3f430d8907905f326354c4ad20b915466992b2830cbd1aa595514850d)) (br 112 (pk 8 13 0x10904532259cbc847a92ae8be99119a0dd65567544366b3ad208f474334564c507d322694b497d59d1532c1aa518cd2b21593556d1831891936556703cb06b6a3a30a64430a62ace19a2cea88c2ab286ad214630c2ce61b8612a6882cb021492d24a8c1b0a624474c323c136e1826cc323c23cd135470c3548e91e5aaba2de0d53345b56754411eb3aba2de2babb8c3565154445a405764d6750433ebe869b2a19359d854c4192664bcb061426682496907916a3259959d5d17115d2f22f2b697d0a30576158916d5045e4d560c6dce1865cc2946c188e98564d67544fd) (br 117 (pk 7 11 0x161222bb98707b05f61c67041b4eaf82a47b16722a648caa8217a1fa649820c954421aa8b7669d1160c3041e5112823343349f07b22a19a2ca2cab38a1484335413f4c90832c413e0ce66aa2222608c5017c788c9544cd3f4bd64c4542cea88568a50352c40b49f484ed09b165484374d58fe282242509790fd4c49f1831212c46f2f4cb) (br 118 (br 136 (pk 6 9 0x21c5d55f2da5845d4c396d2bebc85ab121823359115f5240f2a08a09aa14a6e82c8c50a53741e4d560c0a2dc8b2975504504d5099375671a71462825e89f1c32a4a48c533551) (pk 8 17 0x1ba59c06e344c528c58826dad04d23a6288f2ca2ca68a422f21a611e28c9b484628e58b3abeb28326f1af214ac48be9911ba294264a31c114655a123343ecc954430c34c2acc51369081589918326ca31621f666ac2212334315210c31652fa086bca1233575524d51792ce314594629672f2a8834c8f0ad1725e466aa2ba869d5115126c1e4c509b09934ca8a3a15123cbc9671ad315610893352132c2f23242e4cb545410951463067d8c5051b4ab38c90b9312312be8b3992b08269655e4354658c49795d46e4c182e4f16256719a2ea2eab2992a88b78548c95d4224b38c498a5e55d0c9544132c98b3ac210ec48c99955e4afaca1751e4548b39926185e593065624a894a0aa544cd484192ba965504fd06156754531)) (br 120 (pk 7 11 0x669b23451d1622eaa08868a885c99a8e88ea8234cbd11d282344699921ba2f46498205088f5d43f4b108f4851d1ba6584c9692f21960614848f34c57c484c50cb0ad15e2f4b391e69aba19215e34d7917954412a3a95f5a437659d51464326bc8264af0a130c62b123340d2ca83ab12b0a423065b45b5670bd5a5413f4d5) (pk 8 12 0x2ce888b3814ca10668f630d67544c90c4ace0a7146b39925284a84c8c359c8c9aa2fa5b4b2850aea31260d675041461f46e5670869675d4c2ac235a11522442b2aae9922ea14ac48144af5846555d355212622be5bc624afaba1f728cdd8474ab17ac1aa217a444c10528e21511e4d39362c24745289b28cd50ca94614666866a824c4fd167312356c2832ebaaa2868648c30952f45247e9aaae9150c52323327e98915d1fabb827b2e17a61417aa8a1a4544446a88c8c52f55d60ca306ad695dc28d8706a946454334334c90d52f55d05f2ad836ec4542f43f4d5575a7364fb)))))))) (br 87 (br 117 (pk 8 12 0xbb9e629a57c444bd0548f66487e9c227a1c284850a8279ace13e0fd1e4454f316e3d81326e8d11123d87096e618be05321c14cc90d990e3cc6285496e3d87086e8f610e2847087b2dcc31dc2dc2624e8a10a12645283f5411e4e103f5411323442be2dc872d5672c4cb009e2f96e1c265b5e1af18760cb70f63b9360933f43745dd111ec1267087087b2c59306f0fd0f6589962e63565ccc98f629a4f45dd6724c1e49e8fd0de419e60e132c1ec1bc833cc59cc35bca7) (br 110 (pk 7 12 0x3ee2bab388ca3a11d254464a34241ec6083d9aa23251986167354a686a8be5e88a859cd10b36055d11d186a883c94b27a2a22a252c1e56f584a31112cec99aa19a0995855108aa223555d282658b093115934428cc330205759c619815754d3841dc2da6499a0c3604a680c8c92a2a08aea7a708625514c4fd083126112284a30648b3a9a1fab78f61e2519862f45bc19cfd1467083c8a532ca7) (br 112 (br 166 (pk 7 14 0x2f2e18fd05f18930666c2522fb3e32d67564455810791922bab38335491fa5457b1515e419a34cfb8c89891a6b3ad216745466a9614659d515b431459cd50035a457d5156432428c9514ac09a20d1434284ac9aa12a1a223c509aaae8142b3aa27e8b09590a1605152642545a45b815c793548a9421fa334274d51511aa5080aca14548f0a31dc25423cd52ccc307ea7a0e6518c88335511fa21a8aadac3898b26196b38a89155cca7) (br 126 (pk 8 13 0xc0af2c18cd0c298366428c5e4956243b6cc96f64d670cd1691cf57567584079354a10832d2102b68b91365a85e45707516a3555d0952c4669862de19230d6714a53a522f65ccb798320f0f311d64d6767c60cb096d1cf2f660cbe8d2b1232460cc4adab3abaa0816aaeb122162de50ad2584624b496f2f6b38b38858a15742d40d567142295696053d0b38a610626c5c96a32a618b398329d3117b35e05f6cc5b54114ec18ae96d2622f25751d0d135432a508c930c5b54159d51) (br 176 (pk 8 14 0x9486283c9aa868b3a2a10a3542c4a0b06282a5ada04d455591676043547dcb394664c19566d672dd1d16d2b25745b5690b32cec0a7a1f702929d83053beec98278628eed1aee3220c909162484b26b386cd0960c3146580be94b9ec19675dc33428cb3a3a192bbade16e6145a8c19671623351560416e4a8599aa314324424d518aae8328c4b4a8a9851835f45f50d5445bcc298152c2ba312d290b6053d6bc4345653d065aa20bea593d6bc474b494b59d5f) (pk 8 16 0x1e49d28424c4c95931259825a920c52740da4a9660de508b50a1335291410509aa085674264508b3354674955041425f5296255d094abaa58196379aa0a514284b1229c29c1426a88567435589505690cd4c42b26a9895450d1810bd2c467c575810bbadec9ab210e1466aaa28a8714cea821915bcd52da2da33e5ab121aa3345b42ccd52d56915d0b7b26aca2a16a22a575896053d0c490b0a930c68ad2186a88a48bc8caace5b551474524b50751952542146449547430c64861942668bd1ef06f03796d274669429488f079344d50bc8bc9b559d1d2d55d08f08f142518b48a125457460d6d5445b46055d186aca2a16d3028a8435853225c467d6f0a133a69423d8959c2526aada6055d4f511)))) (pk 8 15 0x2f0a3242334a508e946334c30fd324056478629966986591910b095624b48b0a324785349914d5a48c9422be2bebd96f08f34c8c9662f65bcafaf22d253457d7905711e6885899629a5851959c3f42eaae8bc8b358428567475770fd08f5342d261a7a0c323d4b1292be6241e4518d15356718a2ce588535673356d08eb3e57cb086f4ae847b3e57d795349e82f45e54d574c50d132a1a2b4869a420e2ae96159d5903c8b3946628d32820f223d490cd58415ab09190ad34d1d424d514107d3f432d7719d0d997959d5f0b546422a4a56711e62ab20ad5448c8b782c5af15b2c2478b4aceae8b393a13ab69191af11ea48ac8a35440ac58a2a62a121fa354144455093141dc6293132c478648c50c524ca734cf3)))) (br 175 (br 117 (pk 8 17 0x325830e7a9a524284d69214f4ae8669891fa5e5510869f64f4585155645bcbc87eabab6886a122de066bda3a5b8eb8d48a8915645bf1b75cce58a58a5a3a13eb9b66322c3aae2f23a42648e8c491d3b5750bd0b7474b532c1a4748bc8f67984755119f30c78c485730370173ed8312602e27ac19365b827b4e11d6cc1895457532ab9aae2e62ca5249e8b717cf30ed1ab5749480ba9232aa88a4983474cb6bc30c4240a6279f6d5861cbd0d5aa276827af19da3f8d593e65827820c4f196a5b4e0cb3b48485a82b48316a02e5baca1ec5f3cc1da454b28aca3a10d6444255900f5249f6cc45456551292b9aaecb8a88e7b6616ebd9831732f610973cc1884af65b8594b73cc5f07b0671263f82787d8a89095ec7b73c5342c5591892ca2f88a9515cc0ddb33cc8316523a29adf8c0876aa2b998332d67) (br 121 (pk 6 9 0x524162398b9564454ae96d1490ed5343f9627083b8574d501759468cb10d55d47691e848698ae8a68d5086aba58ab22b21895655d0d35a53d384534162688ed2743b5750e161ccd025b12167575190768d5575214259f) (br 101 (pk 7 16 0x1215749e9da2ae6e86a8909da1da52d9f05d4f45f0990d194b58467d3d29208f68c5e58357452cc1ace544ed0529da6e90e1ba16a6a83f8c52ce10e2cc274a88c52e4a4a3a7699a0ed8c1b669085ca962969e8cd4749b1d21562f46a8e956430eae866a3a08f22211e7eaba0796cc748cd55c30a3a8bd01f93a6a84794a2ba52cab17d9f09d03bada6541faaea3a429511692a25290e33e314334a893d42c23cd508719a4f51d26ce1) (br 91 (pk 7 12 0x574ac9570598be122254d10cd2d48488485845f59d1d0b90fd29a438d316658b6623a0ee29abd997312ac8e798960c5753d26c274868b0847a9a668d50575574548686a84aa2a3354d564564585692ba9e8949512c22a2a6ace618fb061a2a05d4cd3ec434324cd30d150cd05f4b4b468a8cd30d4d1694f55918917a2d21e45a5b35940a25a5652faa89590d51952c259d590c352515424e9) (br 112 (pk 8 14 0x1b3346ae8e911d3f44556105890e15d21c931666cc354454e9079534c36ac42c52d1d11d27a5842754d1d2454c30ae9aa4d9a61b35ec02452b0221630d59544355090c0a9a19a59c42ce1859a1a8886696727a7eaba186b784d850986a8b9e18745433434d675742f2b395919aa889e861aa2b08a5843869a964d8bd89ea961dc57423d4b59d9f3665451118102798660515212047a2a61aa274824c4f1150c0a96a683387914b24c172b39a6ae8b3a7a1a930c7490d1262955123c5349488699f2ceae93d0d5544833f5a710b15d29aa5885ab20715ec0f24785348f30da30775cccb80e64996a09517c47986668b496219f474c38d316926c61a966a82852929a33447469a967e82b2a8a2a17d455093a557) (br 116 (pk 6 11 0x8a93d1751aa2d4cd0b4834aa2868339511820f655cc9151182a68479a68a8b79694f4c30d51ad2ceba886afa015334b38d5b020f6d9aca3663125f50d0549da0ed144bd1aa375655445d55929202f8e2274d545509) (br 118 (pk 7 11 0x14c698b08fd30c2c2a593d26c1bdb307767c2c27e8cfaea0e60d35e4fd1912ce88aba17530c186b3b66a891e32a2f2605b31971855ed750bcabacf85f56152d5705891e27a2527e9862c24f459d4d52c4742cc618b92c45354b55d6d04191123c30c3ec9b18a1aa59aae2ea0ce8894b149252abada6682c48f08f5445b52908f04a91e6a98319a59d6115d06148433e5b4ca9366a8309822e4588cd55d09) (pk 8 17 0x18232aa68c51fa05f3f4c90bc84384849e95a2f4c323d1d2b22cc15ab0a12314d30a598706f5448f0b3ab212aa8b9e142584ac8acaa232a688771663ed5703cb3e55c5f064b0a366bc94d0b3584b48d7a962a252c5a52159c584b4a7a2ea52c52d675b461447490aea1f6242b3a9a2f20e259d5d2cc534d127aac9860f61861867d91e27a10ab6830c4f11e8e966668ac8b3ac22c25b55711d18a0ee30c2faaeaea126a8cf9a709b186ab8ae93d3c419c5c8ab95a34419c186c2aae59a3a2a258435557424d90b32ce2ce7d868ada1f614d3c4c3212608d983c45f6bcb38848ab0f61321bcb31f626da73542cc296b68caab26183ba12061936ac99f10e7d85980b9f666aae10e55c55d510ab335110c91f629a4f4c33f4dd)))))))) (br 183 (br 187 (pk 8 14 0xb099b03699ac18644dbaf6296252b099166c06666959242d1aae0ed1e45d4b107f334cb0708e65183b49b0bc9365eceb1111d63fb2635609e485a317b3acf304755734c30ecd96e0c334c60cba96e1755741faffada11d1d65bac2d5bee3565edbf07087e2626582799f10e3a490aaed182ddf704f64c6599f0cb52c7f1dc322614e10abb36b68548cb183078a42475612f27e815d290bd6ac26d835b460c55d4b19522a518aba3a70828dcf3cca70ccb3e594c39750ed159384948574e10e14a5111d21295b57566c1f68c84756164439ecdada2c279b062825a46c42224e9096fccdadabdbbe2f89085ba525944a48e90b1d216e0ed1ba8e9463cd2158446439e8e9191c24a561161504384485191194a55d2f2cd81786692157434ab28c2abaab8668d6866a42d290b585a305f23a212708454b76244548ea3205e4741bce10cd464c487088e9753f5855758315752daf) (br 117 (br 79 (pk 7 11 0x1d2a88eb8be0608f64447493603f0dc0fca8a222a2748bec989495d09b296d783f45f1bc66c0ad7b30d5701993d0de6fc8e8f62f23343091d0ae3980c26491d6bc35e6485a99a4f58326cb705baa20fd17d5d05f1ba4c8528c11652f24c4fd0bcb2a4c5510855b4ed32c60c3351107b1792628881fab2c98644ac94b66cc9aae1293f4152e78f608660c5b0fe2221e49b32ca7) (br 55 (pk 7 10 0xa894b1653cc830e115d284529962ae32c7688e8cb3842f4f319b196438298730bd1ec2d4cb2dc5f0769061d2618618fd1c23146596e3b86883da22384644ac97b17b52d5709e9c27980b173d2160c0bd1da3159b1fd4b32ca7) (pk 8 15 0xae7e8a5aae13665826d5704d8a66590e2420622a453aa21961fa7493a136848c096d09b3f4c390e5e8a88e91673f41522983a5af26d9317b2da574a88ad14b3f474aae0e914c5cd5721cc9000ca755c2a4439967088a8b99673f4ab98613a2ca4c83d866a825e8505bf3844383d94e798ae8b513216a3b88481d89e23a3c96707e9423a43c8645816bcb98abb364398612a12a7d86696a1d22422a4fd32433464a521fa1d22ce4a9f60a65a97a32a2f51d1ec284264790bd2d43345a8990b6aeaa09653f428413cfb4542ead7a7a10e3846bd932f68e93616a0aa2d43c9322440f2c193627a4543f4baa82474a11ccb70b38ee1671dce90170bdace2f86e91129c7b058ace21c17c7b0dd29d930c916717c325090531ec2e67e83f4531e43247730c0f6b39a72e22ce4c9293ecb70790ba8f243859428250aa2274872f421ce10990129fa439622ce2ea264792dc2f45894e6580b8b735e04f20ca73cc7f))) (br 207 (pk 8 15 0x26422a3c5912f25d5591152ea2ba5d5794241fc70a3a5b44c434c84aba19652cabada0948fb42460d1d575757ac57423cfd191047a3abc8b6ab2ba89498107708f5759155c2daf583bb0aa58ba98560c1d42963bb4ebd83b874a125659383c5b405c74a220d3674f315d1091c206eac9d241e34cf364c56427c61ae2ab878d1113123a4259311d0c36543b461ae2ab8eed1817d7d16d08f574ac88e95d2b2bca221d2282dc884a52c48cd83b4c34a43a5595d44445a5310e156417d891595d4cb05645f38466829850ab2849e62b24c48e8acb46abbbe1a65d455c68cf31934755d6bc3f43a5991c330421c479a60dd09d385890629c2888c4ab213a3128887e9828e9090949863748a842d5d4743a5095d59b069de333a7e8624ac94138444529025bc6d3b3211d3f4749313040f130c8f34c45509037ada332ac8c11a612a22af1894b3a849e6bd874890a621753b51d0bd8d33a50964d67) (br 97 (br 247 (pk 7 11 0x9e8368caaa29891d1295b45cd670e90c2aa2b383848f18559d4b13d2ceaeb4e08e9c23a56906757b475510e12ceae8548dd13d2962968a9c2b6a2232222a385810fd0a33851d0e10dd68478ada0b523c29d0d1f621274b4630230e2cd6d52c384c08d08f15b5735840a4478a31a61a642c3fbee23a4c45756d77c30eb6a9605316e848a8adab9aea14b322bd81fda75cd57) (pk 8 15 0xeca70d52cc4384d8fe14e2f6b381dd670fed38f610b1dc5387e8bdada5645f1af27ca311523a3f4b68acae65ec485a306987f29da71a35c45b434cfd0fd3552955c3f42168e9091210613f49e9322f43f5293544a49890918130a21c3f4abb2a8e869c7517a1a72aeb6a522bad5aea7691e2dc6245450d1955048a85a8b4b0a2ceba8625694f53104da822eaa88b097345423d3d564e91151aa17d1bd32acd866c4b52c1b53d3f4284284d522a27a474b54443f45a53d22a7491e2d266cb993d13d6140f2478a8b0a8884a9d206e96d59c6695942c3f44d80491e4e9aa159274274c9454a30d5074b228a8325611512c2b3a3a2b2166b4a7a169336b393d3f4b70e90c9564ae8aea524c48e8355c530a4554b55ce1)) (pk 7 10 0x3a4659cf60c5b46dd9d07096e3a5575ec3f474b262f860cc99da3067d87f076b261da65956384a70c50a513d26433487474544aba620cd3550913d34c5644f4bd1093b4424d53a43a4ac93d14160c2844f4b50e916d3f54121c5650b3848f))))) (br 79 (br 207 (pk 8 15 0x42c7e8b4a620a6bc87e9d22ba5a4fb0d915d37452ced16942c749460eb574574ed2166586c8659da2f674ab61772fa0fd81d6d61ccc8dcb660aa19a768e956d571210fb5a4a5876ab61193ec3f4888629d2b48b496d2b2a594614b5044f4ed32c484282748eb1154256964c3347485e8b693122a474830bd26ceb14904f4c45d4bea3a4c88a91d4243f44d98618a1795b48ea9232a0beb8a6276aaecb87e9110c1af246405cc51a68e869a120bc9fa659d62423ac3363ac9b1961d6ae875a2aa48759950cb5251d29a21a4746d43b5795345c4c894932a5e484aea98aae1aa32e748354c520c2625743b54d55c9b0990ed4748a9412ba65ab6d78c28bc94d55cb48508cd5b43345a51d1575651918a4240ea3986a8ad30cd305a99a13234c628bab068e84da12306196ada4219a1a648418451a928485b59547433469a62ab9da08656cab94d1da22a3046286a9a6ac8ad854a1a455093a48f) (br 117 (pk 8 13 0x2dc26c3f4830ed32d2104d8fa30c5b915312b08a48ed0bd3a47e8a4a223260fb2f4b70ed32d611113021daa49795c430c648ed0ed2e2455815cc182b08a09d22c2434b711d1613b4cb60d510b28c0ac2659832eea58338654fd32c10e659360be32cb70fb0fd26c3f42d4cd2dc1c45e4fd1622dccb60c2f22d86596ebbaba11d65c948265310cd574fd0fd0e94548691d0e9425510c90c33343883b46199a7e8388fd3a45f0710fd3b4cb0c30611867483d9965b8cb99b1295cc13d311b361c5d5911310b54a48a9093a49b08e9fa3125c53152d57) (pk 8 16 0x296136ae8d1aae0176aca5bb61f332c32dbb01752c3e6caaae0d323c5849094b32c2ea6ed9514d5e5573c40fab09653742c46e9f6d98374cb0f1292abb2e0dd59423d5d02a9da4d890aae0dd3b43b55d1363021dabc8c099aabb66c986e487157654788a0b2ead87e83249b06132d611e23646e86e9f6c186cd871751875355b2961d216a6e85cd4d14d3c48e80acfd374c31210f13f4154c514b2e2699da0e96d56555c65439ea69570fb5d57310d2e6b2aa2988594a4b6620330c2e47db66b0864d6507dacaa89153a420c8587493615d66cc307b08734c748348ba85ea1a3548a9d24d86a8f120db355c55c788d5090aca4348a9413a55b16115122a748439f6c1a122c21da624334fd2320f65b86281b8f62dc8307b26d2103645f10632cf10179fa196629da1924444650937469aba11d59422266abaa5847476b020be3c4a5062a420ed17d1d1754c4fd07885e3a52955d77))) (br 112 (pk 8 16 0x11d11129a475811310c316ab68b6a8229a8e9fa2324f45b54110d0ca96a9eb122ce5b42d5290b693a9e9aa0e6354d3066886a3a3c88e94234c1e4474a49426a82653d17952459d1d2d5110c8a1a524bc8d1b0659c2f24ea3a604354d35344745a8f191d1e4474b393d34cfd5745b4b38b6967534144698444b93325084e8b92d48caba2ba16a588ad986aca2a1963cc0de2d51d4444c48e97d62421a61a9a0f378c6291d0d523a888368b118a474474c35347932622a27a5a8f19aa22a355a1292474d35a4474694be81e56d4c45b5293f410a8e8ed11d2f428ccd0588f21324e98a1291e4186fa94221abe9aa17d354b50553327eaba1aa4c465d1d1310d98aa19a5aa3ac3ad22322325f55d2d2565150749313f45347e9aa2b65f51d34d570b1115564314588314b13552906a906106b4a8217d5ece90c8aba2f2ac8bca92292be8e955d09) (pk 8 17 0x1091860991cca09090fd07529a569866987e8a32ae0a14a54d17a090acea693d564182c49693320aa2f5792821462aebc969534254ac97915933290860ad215d5d4564c155d0b0b4a9a8c81645649e9322f4c313d0ea568b334d1d07e8aa668949490611a68e834c512924a557424d5069a526444a5410d53c4445491291292827e894949444cd051b123125c899199302bc8bc97b1993f42641bccb5d50b0fe314254d3474524a08a49324a5090952ce04c9fa60d891815e55d29215b575091674c521051a520f24a4cd0cd0c5484372ba96d2e2a4a1230262430ac4ab60ea624beaf20eab685f52119aa4a3a14618a588d311d3353155ced14d22a274608c511534c0b93f4b11573b5310b8aae4342926aa2a849d218a34c3b4284d509d2eaa0862ab26687e8699da988628ed02445189d354c523234d5d0b69aa57515424f3))))))) (br 112 (br 166 (br 180 (pk 6 14 0xc521a316b3862b120ae5acc586f2ce538af80cd6714219a6290d2be18a435a32ecc482b94ec38428c594eb183f8cb058a2a7484789b354539a630e36e21ac398b21c62dbf0e957dab) (pk 8 16 0xa360c09ccd2be0b169c66ae20c5474588d50d961428d8959c292c9850b9e57c10a6258b3262be192625cf60d672bc684bc8a497934e435833462c459c519861b25242857935421a518c1b2ac48d486aafa2c266ab6c3821d713260b890a508e69a562c1424eab6306565931711713146a99ad3832c62487186d9b0e17969c162bc996afb561aa0fe6581a94e196ac8caace698df8c4b4e18556c2b637b7e1591bd8d5ac30ab5ace1d20e9354cd2ce29c28c668c4afaadb0e1521aa5895b16729cd355c47426cfd1aa0a13f48f1190cb10d444d908f15e32c5d9fa63460c2555d21d670c51aa0996ac282645ab624fd2c4324284d9058941294cb0510d90f6428a54440a28c8d92226286c949354cd05118a3541dc23dab0254d4fd3a563)) (br 116 (pk 7 12 0xc49572c6296be8bb8b5989615692a22d265458cb550432a7e8d28beac6849691410bc9a562461b0a38a2bed59aaa8a1a28258464c285710875845c55f6ac504bea961323325bd6155c3b46e8fd2d610a6a9310fd2be5f4ab828cfd1522e56b30d511930b11422a8810a15dcd58d5ac6544644bbaae84a6a13a34c5dc4346eab21fab88c3081186b094b10955d350322beac24445f5570b95acc354515) (br 136 (pk 8 12 0x8a8b4847b120aa30cc4afa14e5c4c18c35b5510cb1ad2ee05e61ada435591672323565a8f49ab0cb60cd505dd1d11d60d9915f6ac6646cb0e2da196be9792cea8a2aae8b09572c65b43144a8bea96186669b50a5a3ab6aa20dd19a6145a8d5284614768c296a16a6a91e0511422d4d51dabcaba08523c214c52f210aaead2a48334b50d965458d850cd5f4a4866ab22d604e654bba1a1852145accd167254334c50b8ace5aa3a0a92541e4b518a58d7d5a43b4075b5149374ac8475951992d2be8bc9991ad3646656907f6cc665cf5dc950c99a760c59d772b2c28618a5ae203a2f24ab06176ac852cb39fa0e2564bb5dcb557531) (br 106 (pk 8 16 0x17822ad21465a56108e9fa2d2be84e8d2ad2c4aa20d94555923219a162ab837425544b48c49572d2a58498a5b122121bac1884aee5a561084ab621268866976ababaa48694bc85ead62f2be9852da13a5e46956b2dac18cd2b230a5b44759559d510849621ab584b599a2da5856758c3127e87e8d95854b037ace04ed58326bcacebbad2a08ab8abaa22aeae8ae857b564a8c1864c9d5643656102f2123265ad7906cad613ab086cadec18644bc850b1a6956b565510fd179584585772b2ae81790916f5655728c584848d596158c704acaae2b25855d2c42ee5bd5752d35) (br 126 (br 160 (pk 6 12 0x1edab0cfa6a588b68b7b2a668cc9a50d918608323c8719a3325f4956556709526a312ad97d1355acb686c850989655830d9334254b6acea889a97d2da356c496152c654648b3b4a33e2eeb3b2614e5dd611775ad69) (pk 8 15 0x4542545ab12356b48be82c8c96145bd675842c28a8b897d474c4aa214b1e46685ab1a356356c48c397731a2ced28cd55c1bd63614634ccafa2d6ca8c485c4c4b4a8e821d6b0b16258516707729c1dd775f45dc61cc59932eeb3b2ab48b394b35a1934758305aaf230acc85aad2be85c9695c42eeb385ab06caaba16b09559cae86651d60c60d7d6542d2be8e69912fa5a589615514c429c29c29d1d1ec1ec9b2ee07d64458407d2e4791832fa5c4a11b2325514740f6d599906c942c3aba0fa04eb59860c9142aeaee518b18c898d1a9615710658f6be98115d06f6ad770b930e302ae8aeafaaba961525e46a4bc8f214ebe8b503baba22460c604cc8268f2ae94b5e4a102915d1e4296bc83e8c092a55d5d284b92c535)) (pk 8 14 0x1570ab9b2a584c5571316c42d5891795856913117a3340f25085a58952c1745a561334c554452452551151504315313b40a919ab494b5043353111d08550427407cc514a30a43b12a8a1a0951a22d5890b958455cbbad22c260d1911d312a88478a115115ea58b109125452cb50b53b42d4cd5245e4be9591b15dc5dd574c55d060cb9162b0a2a1835bc5756d1515acab8b799752c1c55918b0a335ac195958452c2f4c194b1b2a8a829a8334b48cc9572c65a4668665572d2c290a2622aea58b1149334c50b4b0a29262ac28e8315570c52d2b08b08518b1314768cd5241872c2a58cd315191193742c4668bbaae98aba17706c946a584257756557159146322282acaa23656b0c8946146629591b2b0a6a0aca6aab85dc555ac55c5a54b0c52ce5882aaee36561454cb)))))) (br 121 (br 166 (pk 7 14 0x18b2ce30ead835565302c1811c9305e4fd474578eb0d121c68d5f60c1bc438d356c3f460d5f3342328e8bc82ba3231667d896fc3448705788f73c6cd8708cb0e3d6c1926af8499a6b3aba13e2bc699870d3316af83f8749820af1bcd30e971c21469acedf8c58b5aea0de698c9b8e59c11c6989f61ca75a43223347486c8e95ac3a4c98b594e6088e9a60aeb3b7e1463a45d474a1a3342957d0a12fa3358756d57) (br 152 (br 105 (pk 7 12 0x14e12a5583e92601ea08d195b59412a4c8a921c6485e85ea3a0bd2fc7486495a19253a6a1921827685f97ab2876832b1215eb289f23a0771c4b1315c111d1752fc748c910e15a2f47e8ed1ad2ea8e83c8c9595511670452fc43959192aeb2a08e8ee49824c2723c2fc5894e19206924c589fa4397217e0c51249306292a5588705f98a4082bc5c8873f4b108f0de0de0d2bb84292656cbf1625e84a88732569) (pk 8 13 0x1412ba1572fd35157296628ad96b16b312b39655441c418a5c9fa30a59551334162c18629da2a2b285fa6a2a25d4b49712b25043156533415a76992758528cd0a114b0452caa88ababa5a47919a628184cd2a452c56c539463342eeb495d30688817ca51832eeb385294213e294cd5c419ab4a827e8cb81781793ead83bb0609e5385195717a575591592ca13e5955d254196605752ae09f28c5d5415c54b4d4d90c886296b312be8c954426465c3f84c89f5acad8c92b46443256b3b42d64f97a312312b8a961da2f5574d4e9)) (br 154 (br 116 (pk 7 16 0x6a8122224d53125587b0610f64785690e09e61c9f5bc05b1844395aa8843aae18a0fe56843aae3b83e8ad05102f6246c8ad5441dd870bf10eab9460ae2fc1321385440f24c5955f23c2a48708f19616a6293e5c84a8c118a093264b519213e5e84789f2b4eb) (pk 8 15 0x21c21cb90b517e4785c98a1091e427c2d51d13a18a5797e1823248707f14e23a2a493095296558af1920c956c871dc47443824c9110e17a5797e312acb2a11e0761dc1dc4797e49809c9329c56c0965f926439726988c8434795443121426094a30657a9614aab8c497902f284649595744342bd5d1cf0cb60cad856db75d40966288f0418de578a55bc13af1aba0c924d572fdc1052dbf01915d4240aca569c0ac848159823f452b0e0af11d6f32ebc81f4579422321e42bca13149d0ad15e294c928cd503ba960910be29c4e94214e629460c51dc2321e45398a23a2745694251a120f225423a3c8bc92a5084e9465287881e47e87e92a4f9425c9b2047972a58bf07d324eb)) (br 160 (br 180 (pk 7 12 0x2a43245e95e3ac5d410e39aa20e6b68b6aee66823c5f97a0955dcc91872a2424e91d61923acd10569a66a8b59773350d0b10591755dcbd1b205e5e4d54745e4b38870bd192162254ba967354af0731a2364365773340f261d9f2962eeba9673acfd) (pk 8 15 0x3346c9790d95943348eaea15a3b58903f9e25d56d05d51d365190771e2364704af1751b25c9a6187344698d5039aea6c82742b177306ba9d613e192ba99a7e8244bd0493b42ce4e8baaf20f2568cb079146509b217e1faca84e94614600e4395a6885686997a00f10e69a3a2ca10a69a1a1a21a25f9da5c81e46f10e5784f84c96534417e7e8138933b4c907e97e5e8594ad3a4eb1250b93b4434ba9653a46883bec598d0a9645252ea4085c8e91925681cc7f1fa6c99a0f2156518114732fc28cc183782bb0652dbf0a327caf0ad334d554430a5a8d50d55b43a421cd32325c874aca31223a15a6250d3543b565544324b68d3165312a88334d9474324d55d509)) (br 164 (pk 7 11 0x1592c42b4c90c1192698324ad3a416c529b21d216a58874992364cd04914a0aa0aa4258332eb68ad95a33417d564ba95b01b8eec1a123355d354624ac94b02f10e6084786098a55c18a51a960a317e6285f94aa89a203c98a518018aeab22a2c1af26a855d4b079142ac9b20b621ccd47429c64821d1d2fc474cd1d219a19a88a961d2ab81dca8a122a2668c95d421c1ccb517d2ca60cafa1216a7582c8ba98a668c9574ed) (br 105 (pk 7 13 0x5092607f1f4ab14e21c12c1dcb105e0772b65f8d111e43b8232e5dc13e2a4bf14e0925688f19618a17b4a17e43ad216767cc38c498756c5a4dfade29c192b49895dcaf03304944351d1dcbf0bd23a479262b60bf12c9321cb9) (br 172 (pk 7 12 0x7955c345894745445786a9828a8c48b7b162a2cba4a0d15dc544608ad91ecbb7618b6b4528929a2177312c1b6618b5dcad98357c57c2d49f65c9d0cb9572c28a9115e43345795f165544c48668af1892de31269d8b544312a8abe928e20a513e2c4cd125324314a89893a42948a91d05d1753128eaa26c8fe16249454460460551494d10b48e61425449294a3165dcaf35519) (br 168 (pk 8 12 0xd52ba0ae1d165d752d28e8c095d08eb2ebaa221aa22a1b2baa3a0cb4751160c5a419a8aa2219a7691d0fd344748bc9691d26aafa0a5192d388898d053b4ec587eb063162bec3aea8e829dbb11d71c9f5c414e6fdb71b737eb780adcb04729c7bd6f61c645830830a53345e8569da3446a8559d205559c7499208327c2e4ba911334748c9365975942946c8314cb3b4264888274bf324172328c93b474a4a14a6a8c398b30609d354194d12fc59c8747589) (pk 8 14 0x314cb11935410e7e8adabe13a629a2322306b0868b12222304c49b25a413aab86c84e9a2c48c4ac21b2b498a0f23f8688ba9650a1324eb0c91b28a81e4c509d5d425455cc4aca312629a28ea32ae8c0824d1d1b23246ab121fabe8578cbaea1aa1aa579755f42bc1926caeac4ad20ce11ec38e59a75bc69d5b18b30e56d7d5842fa629192da5dc6c862aba2bac4808aadb2e59c56c46462cd91d2cbaee08a3f5d110e119154c95d4154355190c5664ae87e8a519a2e4d90c53a46486cc55625870c92bd6505a47f18156c1926cb2eba8cf8cfb160ae6259716556d8757d25))))))))) (br 117 (br 97 (pk 8 15 0x9a8e924a2f4a68748bb18729c9f18b30e3781fd4b0e94d5770655bf65cb78a6ace39e0eea5aee3d82fabe14116702399a3a47eac6a6898aba4547f038b2e464a683d8de22a3742a4e90ce3f8ee29a0ea7e82b932232378334431fc3348a8c124a19a59d4d14c19aa686f1eca769c4540668f252d413f4750d1264265191a30d162c494668e958cb3a9a0fd09c58cb3a9adf83a94d1873a46f0654e91d45045d8712643354d27c2b2d39612923b432e5ca6a19a62cd196330e59d4d57c8f0570de262538a491e5340dd72c4d5893460be5e8acb4ecb823dcb5bd4b19f14d69c67dbf09a9651356545eb7e69d9758d57) (br 94 (pk 8 14 0xe91313243254d0749fa26266a8212e588648079e22c6cb9676fc3a432432425dbb2d2baa96bb89a8a6936af80fec9b6e65c2ca5dabe2f85895e29657cb294118b5dc2c43f5410aea22bb906095374af24c1d233817ce91ec3a403c831cf16f6dcc394e2ca504972ee07e9621425fac6346bb8fe1835343a4a5a6aaf9963784c4cd1d25bca587494d60c4c426ac99d244492b2e57c5741fd4b5dc65cbb8a69250a69d22f8fb17edd8b6874a6a2fd9319c2c42c4908cd24a5347d17528249461d4d28449426a3f92e7487e85fa6a989964f8138a59631bc05c334fd29a1622ca6685d8933a45fb2613556465d6f09361d4b27c08e5bd4b5dd57) (br 100 (pk 8 15 0x1ba4947e89704e8fe24ad39362bc4947e8e90ac8ae2babb94126404edfa9a29a4542e4334a149474822982d39260fe24c4845bce926426c49b0612660d4d1671410dd624ae9314443f4595353a4928b38c1ac6a68ae09920c03ce90569d25349b001e5c9d22c6a69363fb4e0e924c5d82894b26c24cb39252bc52c7f5dc68ca89630a589e09ea6b4eaf8f626a0ad4d48a9d24449892501515d2ec9929a4f815c52c7480d94b5bc13cbb02724c26cbf265bf1351620e95bcbf69c64c5bd4b5dc2dea58928fd19317e5d9324f817c6fc3db4e5d89f53557) (pk 8 17 0x18250460d3121a2be6683f4d10b49fa4647d8529421f62855f18b27ccd5341fc57d49057d6934474a9a8a8c492124a1511d45dd5752407532cbf19aa089894107ea82524549514441e45952130452c66a4a4982b5350b8a62112a09fa0b94d5610b955cb109892132c1a45f9823f452c5fa4a2422ea52c908fd1ef61c52d571bc296df8b0a422baca16131404e258139729a96215732c5754914b494585215dc990890cd0b95d4cb1714449285dd4b55c1f4b089a94b55c888fd14b4945d5212649f0588bf2a4152304bf6243c4baa921a715ca499a18373460d612da5c460d7505759c6ad870cb19a59cb11932ceb2a4219130e59d8904c996bc949574326c48baacaab83358718719aae95727d4d01732e59c4d43346ad89535a70c514a1761223f94b222588165630991626296715c0fa9a94d27ccb57ced)))) (br 118 (br 166 (br 174 (pk 5 10 0xbc97d04899658861cd35944845185f5a72ae698649fa2f29a86a84391eaf86495f59cc30329fa314cd) (pk 8 14 0x7915b31660c32dab57cc49650c29862d664d6534c326ca9a72be2ca538259912c221ab6843ace13e69cfb0cb57d83053b6619369cd30cb57dab0afb562be5b46299aadb0e07769c68c47abe14e146adb0e62c0eaadad618a18a57cd5005594a506a97631252aceba861461d6509711e26cd54843ecb586e94e29247aea2d61a626c54a42304304588a93f4e90351f6444c68fd59c1e2374a90990c513690838890936132629a21526e8b38c532d890b59854845d4790c5374a089095f3c54929426ac0830eb29a60f2374c54847884c8d298518a749fa988548fb2ce0f22fc6a4c9165152749fa057524b298a1d2354b2861b020f132d49222af99ab189a898b1a3f65d5790fd5942422cb122ce63436661af259459d8913e538908c11a624201e4c46198234d6b0e907daca90ac61a703c625631892f2d9ace149302b199adf8c68be9fa3c430d750d3946908cd56d57)) (br 160 (br 165 (pk 6 11 0x530c5b56688b919a10d6acd5067189545110b90b95442fccd3a459c0f6449316246484d9d27e826ccd175494748c4ac208e1f4988669d27e9462921875d4b0af20a5624544b959c988668b93a4cb) (br 168 (pk 8 13 0x24a1927e88885ca4a614cd0d51fa2d662c64a4ac88186c8ade5e43557d061a6a5f4c6ad617ab29d218b2f46485cb721652f57d0388e597acbad60a51aa848b919212e2d62e4ad0cd152619d215a1926a85e9963a42fc65972bcb4eba85d48706f1b964cbd37e316b58618d980940564cc8aea1fac582c83f98b30d8569d670c298b59c1e4fd06d1a762ce90fb10961423c3345c9d2c38748c962c34ecb8d3b16b3aea1d218d65d7518b59d6b5c41547e8b69852ca8886585e4d51d29a865d8b5956b1091d2324b697905914e0cb0bc8765c2e4648569d25e5a75d58305c9d23aaba8ba98559c24ad38849d24065ad750eab4e6156721c3163f53531a21ac28c2aeac182e48703a972658fd10917274ae2222324848e92ad89) (pk 8 17 0x13501491eba9892c21a69896709b08734c64cc49714d460c34ad3b26356cb8349a66257505ca6a34d653a41d40627498b2ca559aa3122e4b082c4bd14a6bcbc82b49b2e41fd675d46684782e5750b959cf10b6b5615259cb93352500f1561f64d85f8b3956699aa0d21891bd65c2b9525c8635711913566dcea8d3b2e59d750c4aeabe8ba96b59509175334e902f4a91495b57544421c584cd0811a730cb3b520cd154ba9650cd16b30ca966421c0ea3cb5a6441a5670348eaba9650cc8f25acb08d3aea14a5d4f160c14ad3ae22f454af2152294294bf0ad16a2945490ec48668b5aca2f4c917d0c35941f4584cd5d4e93f563))) (br 152 (br 136 (pk 4 6 0x31452c3c86299a7e82c4b505f90e102b88bd3355d) (br 126 (pk 7 14 0x16259c3529a8d3899614790ad0b16646085e8b108526417c9d0991e58518a7487486297759cb90791852e4cd5c434a608d2b326046056b5f41a60a25c8bd1893a5351350f1625850cb19a3a4265890629d2ca858d796157d5442d4348890f116a5c8d583bafa0876659517d5c4d30589725f455d713355d) (pk 8 13 0x316b7a4258c5bcca9a6604132388c51212922a98d0851ba5f46297aa8865c2731a04ec08c9b0e59c324c6aa22c65457d62460cb886250917169d632960dd192c48c1ac61835bcc4acaa8a6a0c51a63051d29214b177322848c15c5350c8a6a1ba64417cd318ab8aba0b7a12c88748ca9a637e62a42326b3aca3341d2644326ca98559d890991a3644c298d0e9172324bd090b46caacaa8aae2e22caab807ac618670410e485c1594ca9a619132c635570c158c5bcb198d3a5350c69890cb6b43758306935a624c69d29a865cd498b6446b4668e9604be98910963464ce796760d6503151d2ca1e2c499610a37a635653a5955456b))) (br 164 (br 136 (pk 6 9 0x2ca15f5b457d6558c315570c51aa1ba528c31d219630ccd5441e46e9510a9049544c308f163314b6861aa266aea2a23045a8a89863355d) (pk 8 16 0x3a8074c50dd544a50c51ad5449a81bca361ccb89f04b146b2890aee162bea123343549a83489916227cc50b15f4314b1ae20972ba62979594bb85e49b183314a515118a669962fa30e102c1aca34c19ca5abe4d4212d38c1b124d4af91e1934845f55d0dd54464ca8ac6342594bb85fafa5c4afa12334c50299aa30c668c18cd654304c48c1a6a51b162a23340bcc13ed610c2843aca3c4c083556d42466ac618a3544742fd35195594ad0a56246186a99aa886280d9aa15b54467d972ee8482acd530c66aeab58354990a930c32c3e90e15ab88478544093149a890852aea5749a9320e25dc9a90e30e65c18abaad618abbae2518ba8cb82d4cb5e4294c5484314cd6547daae2ee624625510af992b283a8c131a545351511712eeab8cb9771935acb89515d4be89095159509121334e9)) (br 154 (br 132 (pk 7 12 0xa896304c98a1465f89b60c1dc5195611eaf8588a30f23265bc17643b0e39604ec4b2e27c61d5f23c28c3c98a6586bcbc8c532c704d503044b32c6aac618a11e2b462996a8ad63120ab62579193594b88d396b04396a03ad3b120276257158c57c25c1e45bd915d5652e22ca2b56b055625513a45dc6256b2de3a2cb8d52c63243559f0e88c12eeb89513a42e428c6256516f5c4e964557) (pk 8 14 0x1125ac7e862a4a16a2c42d55d18ad482acd504e9635d4ae932b084e96b10d30452cc51ba6a55104a90e2fc51844a1a0dd264fb0b5315890a717e2c4a58609ba548ab8fb092aeab095d14b12a12a2fcab9f6a899213e2d4648b11633722446e43ecab03eb062aca317ea89aa132314588b532d7907b0b11e41e4518b13c41ecb501949d182438039462c41fc4f8b11e4788fa1e22c43c8b5314002288adb0e2e2a583284d9922fd6316309f15ab88f210e548911652c262413e7eb0e5a83a81d44524c3d87e93e60815c57c970872b5651832e257c5e8990a91825693e0fd2643a8c3992c4aa27497214e35458c37437571544e91bf10e17152d771ec6146e874b1217ab28625755c42e274a96574a30df95f1911711e5513a48f07307e8e67485c98229c57c3045c4790ad182648dd3a5515ac1aa3e81e40aecc9fa1725a85c982b88c3ac22ea2f430571544e915137e5dcfb55cc3)) (pk 8 13 0x345890658feb390d189314664c29890c4b16be86299a152312594fd2beb3ac20c9624354196b3acab08608d516732d750ba8b0abe595670650cd5f4355751ba62854b121965f5790c3312186335653a5110d39d20c33a46aaea3325e457ce95850d5445c459c629460d2658c28628cd575a71a73a4614c38c3b125c4c195f18315f306a8b4e34e57d670a31aa32c62828d653a4cd58428c5e41dd895745c4304c3866b2e51acaaba420fa1a6548cd0d31fa57ce903e87a2be74b223241a65484399acc872c6495f3f58916d18b3f417a7e992316be85cabe0f159d8958443462cb918b30e645991913a42ea519920f12e47483a4b9325890b91d20e919d8919230218ac48e932d5f54525)))))) (br 116 (br 106 (pk 8 13 0x3755915f1bab2862469a1aa08434beaa2136b78d5ac617608abe82c471434095632642faa896357c2f2a896f1c11515ac51a1a5584f96316f2c65595f2b42244082ad6f5e45bd632f535055a1a2ae115645a710d6249b16b08f1365a85089b27c454ad09f2645acab34c356d38b5a921ab69d2557c5bc2b97707d27c1ec5188a9631a6b59561a62eab5abe05e58c5044489b3641f4b52f53516905daea1892ed6326c09a478285a712155cb5ab669856d57025356b1a6aa6986242136a49251632ea356b4a9a0aa2f42f4c309d21a30cab0c327c054ad544cd) (br 100 (pk 8 16 0x1369086ea6a09b1a69084d9353050d07f0b5ade55d350b5a6a8685ad4926a5685acd326a5a4ab8abb0ea6a2a29a4552504d9460be24c4f81547056f4d4a6aae69c04b544655691f52509a89e0be4d55113530492946508a083aa6a494b10a88fe28c4f83284facaa084d89f1469a95a7e8a085ad414345651501544f58c6254b2de61c3f5574d44345047d001565252d443454434d594543f45ea4a0f1435410a115725c5895f1512ca4c81e5872d41fc55c970f62f2544545652644f8fa03c8be7e8c396a12a2d5154345d48a80d86187b1fc4faa2568b1842aa213e7897a9a9723160622caa88c12f412426cc126a6e827cdd535311250531694945a4b1aca14228c4f8bd5d5410a314227c8aa9a2c61862925349b17ed3830d4d5ad5f051a821464549288911524a5098628210e1fca4aca56931544cd) (br 94 (br 166 (pk 6 11 0xd59832b630656c9b15765458d8509f3149a85e469dab12156d7530a12eb283a8ab92a98869cb3aea2b6c396910d58c92abe13e37eb1a6a6184380792a6144f96509d1875948892557ccd) (br 154 (pk 8 14 0x2ca34ebb9871820b6a58b797d2d61365f5655443ecb28588a8aca43ac62fa002c595f0730fd585870ea8d232a73d875bc0e2cb800b6e5bd6b08f376a581c49f17d67c21d6b09b61c3c57709f5842d6438479822b6a8adeab8608cab7e57d6330c5dc27c6517e13e508b5a8210e284bc830b0e152b19fa0c310ca582f961282b19e218625c4989f17e6c84c44315a0a26c84287eb22152beaca06e3deb5a821fa09a23c970872ae50821c695acc3544b90afb2e32eb58beb0e32e356b88568d95ad4116b10d504c8816d915f5650b108765c1ed771d10f65e46109b0f65c821ccb6ad6f0f10b95f46945a97d5946ac316d3aeaa08be9411f621a5cad6b1821c5b0b88cb6ccc99590cb5ac9f37e59413643ade5dc5956355d09) (pk 8 12 0x58c26c608a916f26442aa23142a5410444c32b20e23357d1712fac296554461c4e90918518564c25d651655ad515050d0b89865940975856548434eb182199530a3155104318a654c2ad22ce296be8bead2322c288504e84e2d2be9951d12c6275852d462ae29882d4cd0b51875a5952a215a254012b1b2a1a72ceb18b1ad298861c9b03528403c4392a24c4f99aba8569612d621a66acaa09fa37658c2eaafab21fa57c62aca186376b2aa23aa10eb19870d927417558c24d87334fd0b912e30d5150525))) (br 136 (pk 6 11 0x4f8408ad594868af89f5341854105128218a57c814942b4b514d4c4194b2866a822d42ea0ca2b424499595513741525a813d41335250668fe2a51529a6188694d22a314b1) (br 88 (pk 7 11 0x9a8fa01d4d45acd3534284a08b94344342de3ea6a1634d54104f4941a4a084ba624941548a93524a3e91e2e44c457d350b1b565a54d0fb2d2a092a7e81a41d4c2a627e869a6a0d3535152b41f447823d7d4d48a8624b085095f1f53505516923d4104d13210e4a87d0431d5313f4096245350d356458d41434b5) (br 154 (pk 8 14 0x548a58b927c2ee594b92640be4382f93e2c64c9ba2ee21c4f8439765685d8ad2ac376cb8a5aee37eb78f619527c1764f9320fa12a2b5512c6438cf80bb0eaf91e03e952304fd21a0e24c8ab0c10b9544870871223043c89b0872044c9ba15121cad28c02c609771992fa6dc5c5cf65c5d4509792fa6fd6f05ca1a182069264b93f42decb8c109964462d8d2b427cdd54415a43812b7e57c23cc158d6b07d0b58fadd83e8b515a3745c44557d30edd8ddaee4c8bb86e932388608ddaee0b915a374398c165cbbb662a256c67cd7ade332305975ac8705c90e2fadfac6ab8c5833b0e0f661cb5ac637e35eb598755d4d) (pk 8 17 0x928a885aa4a7e90d0a8a62524dd11521a22a6eab22d6356ba96519a1463565d4a1152594fd0a12fa62c169284fd61c2b4d3454928434950289fa15269a2a0a11a68a95a1fa6e932a681791d400f58cbc8ea56821c752542c65e4752a41d4be932ba8d28508a958cbc8205631324ab2a2d234ebe96b04f264b50b19795c4124b516b2a458c99594fd0d32d60a13f4b2ac62c64c8b2aa28684c82a4a13f428458c992d458ccd4942b46e8cd0d5aea594fd0ad19a5ad6953541))))))) (br 120 (br 106 (pk 8 13 0x2ee15c584b4ac60ee62cc92ce2ce544aca321fa18956c3f583575210629562fa584c4b0657d49028cbd5445656917558ca58ac8a591e6988e9890b15e46c8518b50cd2c47505792a192518b12964c84a8991b25e9faa08b695d1695dc5a57d15b356af8b3a829284c95f0a117a57dab05589f2ec55ca53ec0de3b8559512ba7d89b60c65cd39850795ac5b55d0c95bcabab215618a32c2845793208f1ec5797a1f6558a4abeb18c92c455c6284185791e15e658c36ad4b0ab09b324a34d464c5acc995d59c15a588aface18627ccd61c14a26d2116215a26ccd58c13eba866b0e16211e66ac6d58c88478c569c6ad871492f2624c88bc8c694a588d09912d6908cd55c146c497d0b15e55d003ca52c466ac6ad8bc857b121464d93519a2ea18a18ab095f61c61d67484176378cb11e1965789b05715e1f64d88f3356360d4d) (br 100 (pk 6 9 0xa099a19a9280f9250f2518528528cd4945194e25421a3d8335413f45052515f534ad09f0fd2e415aab85e829a96484fd18b2ae929362ae5ac2549f156539a60b53f428c5754b494494494a5534d1) (pk 8 16 0x1d41f456d4d30a508d10452e425cb10588ea5041fcad8c0b0a2c4b3a9a344ad0abaea0ea51819499075504fd3740caba99a14223a6e9822621b214e375413f415a8c89904d8a1334d91a212156cd5946a68c1294504474c12d428421c8f14657c47468afa0792b41d4518a50a552cd119a14a334d950459c294d11b21b266a9a92821cb916214b284534a53642a26acb7932356a583b9820872641d4c12ae534a33753513126a1860424a88511e5c8c50428750994d4a090e0fe27c9514b4849b095131474589412b42b232ea59211628e812c7f2b22de2ad4b03517258a6a65898847a6a25458982162162ada9a07d2ce31457428caca6a98996054aea989191592329a9820a948421d5913515218a8c946a69ba33447446414aa884d99a8e8a894b0aeb7e15d605772c24aa6a0be2b44d83eca52ce4a8cd504fd11d13513e5184f95f3354d364bd))) (br 110 (br 126 (pk 8 16 0x88858d714c426c4a828ac6595410a32969a8d595b09f334b38ad946a689aabe6c8b28a894a34e28d8b11113a29a528a708728d674640246acd196f21c5358d03f90e2a2a0b4e08765c698a72deb38ab8988aea221ab5d54169d4b18126224c2bc2bd3514b4544990e14e4e94d13e5193223258461c69d8b30a57cc18c2b12a8828d5159415eae83d8a30448f602659ca3295891a72d62b6519860a361c5c55d0a35d49f0cd0cd17eb1aca04256d5753460420c5dd6b2bc5acab9862ee1ec5dc1750bca121c0b49929a6182b8c327c529462ae175284a352c264bf4d42941b4624daae2ba81385690e264b8aca1429a83a9a714259c69c09d650875d4cd17eb1859d752caa5a826486495f0a113e2ba51a9a09e28c4f93221a312264afa6a23208617e4e932a092105faae1e4204648b382a992c4a42a694a05517e21a284a3324242a6a322ea2fc5bd6713528c992bcd5) (pk 7 11 0x4485756f3244d4bd0d59923562ecc1b12312b6864a6a09f57426aaeb0618ad5946a686c95d0a4ac65741fd155b458caeabe15a2ec4f83f9562b259cc31752f5510a8a9262a220431362a4bd02f32426cc3304574a894d15d2ea136a08aea6a5349514159c2ac4e8a507b0ea2645e93623a0ae60d512ba9a94d28cd5)) (pk 8 14 0x1ecaf8b498a4343151513522a29a4d4a504e9467e87e84d94a29a5185347f1ec146a6956669921fa1565bc424bb0955046f00d9565f87e87e8c51365d93e5e8ac8c92be192ae8ad17a2c630665d755acab8584ababaa48a8a820953f417c1ec10c6f2540b49f1671ab5a41bd5728d4d294176a684d95f29417c7b15f2321834654d2accd35405f2f414251ae27e86aa9214612e2644f94217a58c950d1595411632d617626c7f0a30531fdab5345dc65d6b2ae356518ae94d14d55d594d4c3))))))))

set_option maxHeartbeats 0 in
private theorem part2 : ClosedState 279 (0xa0000300000010002000000000000000000000, 0x2042002002090002000000000000000000000000) :=
  br 119 (br 122 (br 103 (pk 7 13 0xa296a16a18a4596e264608368b70a28da4a485182b685f563042a969a83e97309752d4525215f31d512b429ab18215090d158d450c715f58c2faa28f8b695141c5b4848849820ba6c8f11072da2b4788c118e2ea2b4d952ca682dcb52da0b510cad29aa28b68af95a29a60aa29283f8b70f131c4d54f0d953458c4955f5451d) (pk 8 15 0x4dd590fd5042b47e83c92ea591b1352da849851251faa883f5253043653114b12558c4757504baf61a263aa230458cfd53434416484a968385b4a891f4d41747ea8a296182a895928a9288d951474544aca6223e0b714ea89454954d14b06f58c58c8b1515ac2a28e94d53c5ad4515114b29a6c8cb98215132e4b8c75152535452c23e8da8a49452c5b54524a848928b5294306788afaa228a8f8a89454954d1092a2839a211d544a29c6bf89894d0b5282a284dd3528a5b5090569631595157718216321458d45535250e0ac629aafa3a0992828f853d514740f45dc2554d364364c149429a0824ba4aa29aa14d364535450a89e28e9c63b825cf128a1a27e8514d12d4b9)) (br 126 (br 92 (pk 6 8 0x11d11f1652144d8485690df6156354437c38ec2a8e94837d634d43445d8538a59a24b8b491f29623ea888eac63165cd3f37d45) (pk 8 14 0xb98c3abea4860cbaabea694708b5942bea6a3616b60c47d5f2ee18abe83e8d52be30eb991613625c63a361aa0d55ccdf534136a48d91c76140865e4be9be3657507322d475a431665c62d832eeb486fa8e0de5dc10a615973065dd5f037ad660c4d8af98362cbbad2a4894830abe1aa2f2306c59beb4a9a2e62be5a5775953f0f10c5b062fa2faba96551c37c638b285959131c8fb16b5ad214d71c8386a4d55a421c30ec8965534645691a73229fb160df27ec58e6afaa21792cabb89a824ad2a886a8629a237c14e6fad2a68a6a7eb18b1863ad62ee25c354c7504314a70a73ec3545384e8a93ec0fa274891f66893613a54418e8dad2112b184e9635dc52c9708b0b98dbac6b49be2ee7d94a8f8b49512c616916958d711632a4a54941165297727e5445f4b98b9aee4fd6b17f58c28e4596b24a28e3ecd514716b22c21ca3aa232e60c65d8b4fc6dd6337d6947545)) (br 92 (pk 8 16 0x37cc38705655a4afa42242a382ed2150c9f812e9092a0df5d4a514718b5ac254fb0bb57c4fc0766fad23ed65215510cf0972b44c85449915a52825ccf08b544853c419e0ee5d8a792e428b708516925c9f9be1be32c544852945ac3ec8fad2242b2866453dad1995ad6907d4fd512b5450cf2b22cab48565211975a53116550c5642eeb2ad2a38b49654fc214b485e485775452d41965a85a8b75f44c4e90b493f095514b5474c516911d01f5dd17325ca8a3a6fa8a1be0fa50c37c9747483a4223e07247cad2da2425a45e53f1f95151d2d4d504c8da2b48f91d03129615a1322b54b2d509163085474f116306d1be84825cdf16347cad084aca58c3555908b1e2b0a3aa286a8bea3a30a56aa29a8bd) (br 132 (br 154 (pk 7 11 0x2fe50417a1ba960372b54505449d264284851961475d4a28b195164cad2944dca59820fb2745ea620963ec3ed930c28c24b852c4b304989be16325c5381e44ca965442e642a8a6284c8cb1822be196a2a3a5285141e55131c032a59632d460825c350a113c4194a08e3045f2b4cf) (br 162 (pk 8 12 0x2a4df16a2fab686787dada4a418e67afa568695592964dcbe8fb2745a45645293a0d20d21843294a5681f47113a14a14a4b95a0b525cb73441b4688be9470b9aee4b95203f2a46904b9965281b4b52b4cf314584ac8bb96314706892ebb985564b082a462aca196315592c267ae62ee37c32c29c5b84b9965a84b98a2b4cf5f459464d591592c2544a799e7d8b98b998b4fc0f6458c75ac12e9f95a19133ad68d686d254a5052b326c81f4cb0972b4cc99e33e5f433d591975ad855a51d) (pk 8 14 0x17730e076b4857d1b0df5a5590cf2d2b08b08294b51b20baa525289517d594df5a5470c994a2eab69652c241d4304b85d4df294b280392a3156908741c57c32d690d914a214ad0a9314cf5441beaf8af82dccf2d46c85a9855a559129594315514fc2fab48b188e96d0bd0d15f44b8c165c294608c55956953c2f45b49d03e95a274df1691822b44e86085ead2b69b2a582f54b0c15b45dd650c71295b56950c0f65b40f66c97a11d25cad5a41dc7885c4ad23ab498513a5285288741d5105d85385394a6f9655a460cb296a1996246755116d5844745eaca6ca7e0a70a531d690c558c2a456aa216a2522945f483852ad2564b51f44a4ad52c5b42d4ad1512953f33d25))) (br 152 (pk 7 17 0x4fca39be0dea788b02e9be908c38c728e53c9490a16337ca395908553c9517a1ee6285d465085314d90baa8e16b62c5ad1b06f5f54918716b65c6958b07d38cbea9e5a8a785486d2424c8a792a0bba9eb48b196b54485032d4f5a42f5592d4f1046cdf53c294c0a9251c1ee6f878a8e0072d5495a459467aa27d88d951038ac6214f10f114b364c55342fa2f2b186cadaa583651d1f6a8a6a0e931545) (br 162 (br 77 (pk 8 12 0x2b4a69514940860b25383ea8e2848fae68e825d9904b8f2b185384ba9e097355635442ee5cd2529e4e8ee2a217d60cdf8a723eb18508bb99725c9a94d0dbb066fccba4aa588d91d0639aa51c3551f34465c58ce9495735fc2dc53c9d06c9aa23a494316b0ae64ea9a1b22d45481b8f21aa8d8a793a529f615a2d40f4c719725c12cbe85697d5d42da528d158c14b02aa29284b8d904332619710d7329eba85b977044b26a7a3606953d511b716e29c4957758d1d5a42745b8971612e62d2c18b48b8af2b1a4a19658c58d730bbae62eec58a397760d694753f) (br 142 (br 180 (pk 8 14 0x6fc92ab211f3dc37dc760c65d651650bf94e14ecb99f60d3f0b510e16e4281f5972c45456101bb161be3dc8731d6b1971ad326b98788a916ac187351c1ac5ccc294a1bf60d3f1834943dcc197d5e41641f4c716118571ca75ad630a935a2a219ebcafa1eeb5863aca2d618ac9a8e10e25c12e2cb720a91f462962cba9e1db5ccb18e32fa2c6c98c994a0a51b2cc94e2fe52467c112e5b5ecc9733160fac997b1752363dd975ac5d4664c1ac64fd250cbaf646cc9a9e16e4946789294a2ec67ca93ed77) (pk 8 14 0xe9511515842fe5dcd1196ac8bd9750df6141f5931935dc1a2bbaca2ee4fcc2ad658475cb09652c616abb8ac96149427ebbad63b8ac8b296337e688b0a4a2eeb5afe0f75dc16e8d98b59413f1a2bbaf2b184b8ad09732c429252942dc5f33d730eb9aa0949e2bb8b5b0abf8628bb96a196528ad29e2c69299ebe8b094913a10e274d10bb97d53c0fa6a8df5645dd65294344a78a893a2ec69ce394307351c5854f37d4d17707b564a894f0a71ee564a533cfb)) (pk 8 12 0x638418cb2d42d26384a9b2a686c95a00152c53cfb274344545412ee1ee28e6f9f68f83e80fcd1534002c293a0c256a420ae3dc3644e94e1a253c9717701bc8b2b43dce93ec53d4b0fb4dd211650233ed1f314564a88bcac69a8679731f618e5dd690baaeea583482e96a0df22ca90218d23c81e47d32d7d1690971695dd631732c65a53f0971412d2639375454d1511be2a21144a9b226e2864b88721433cc72b40c22f8bea9e07b03425ce910abf8fb27525))) (br 142 (br 159 (pk 7 14 0xfe0bbabea48c5975564b50a4aca33210a4babe149164509366c865d8b19728e316c185b4855dcb2a921beac81f52516a06b26cb187bb166f9520a762c46d771472140b712d8b0d62849b365690c3b165e4b59470a51b258c35492ad2a68378d51a52ea65ca396a364b4ab27884d84b9832ca62d5f0850d571c10aaf99b3065e42156b19737c2158706ca4a1ee6f9876e46e4a762c0fac1860d5f62c9b5a551) (br 168 (pk 8 13 0x6aac60fab58b5af62866c852961068b22b188f8871752fee385edc118100d3457f58c3025ec1cdc331c5ecdf17f61d8b57c1765ed5f28e7da9a30e2f6ed84dab210e19760cdf71c71ccb839b0ec585942a57d2c24d9c751c38e6f8a906ab226383547d06f98e1aa7b94a1be53b16b58be9750bd65c2f63d9975ac6b431d6b312594beb262b25acc48cb81bb26b2841aea2eac397d62d4f052af25ac25cc50a90549be7b8229aa315a514f0a529e644df5942ecb581b94a9281e86d34a53ac6b48a7858d5f31c18e92ad22b457cb498a29e26a6943888524ab184958b5a465c24ca798eaf94a67834521073136344c719e5a507) (br 180 (pk 8 12 0x22d790d53ec5e4b285b854b0ec5961183354df24a03d494b28b08b2af28d8bcaeaaf818b294a92c26f878961495630a11a562cb08a698a0f29286b54d5e41e45f4c5ab2cb870db712118ac9864d870d91be7bb161933dc5f58758d6553c5ccc9822cf116ac38788a91612d5c70a91592c25a8d95dc2eaac8c9a9a5854f0548f22c25a8d926d470d91870c746c2b45488b664be94a14a14a6c98a12e04d90a6f8429166c9aa2e638a448be96d66c38cb117361c2d6cb94718760c8b16b2ee0debe8be97721cf71973068d857d8b29e5dd652d549) (pk 8 13 0x364314d11be14a7d8bb8bb98361d5f19e1a22c26f97b30e1165dd651595d41a2499830bb19e594c1aeaafa9a0d5564af94d15f1812daa6b0e2b219eaf96b5d4b0a8634637cb5862ac259467a8e1593ecb09652be2da5843ed6561d4f1772ca0963ed5f19e2e6548528ac9aa788d91610c2b0eaf96b19e19e6c8638c560549175159534365490c55842427dacaa7a362e62be0b55e5352ea594b0aee14a2a4294f109718e116539b2484cf16153c16e5cd2118119e6c81f4350e2214306689aa494f153563)))) (pk 7 13 0x1b21773ec25d5f2d230e0c2af8608f70c15dc284c75a4d54844dca585eaa29a8e883eb7a1425d4a08baabe142b48c55b43c4152ba8c73057d0209b231cbd1871bd58c6a4d0ad2a68b496d1591975a4bd2d45443156d0f15f46854d27525)))))))) (br 113 (br 91 (pk 7 12 0x908bb040a7e1eea396a16a1f6a39822424e84287907910a5d87d9460fe29aa28a6a4257c9d06a9895a4c10850851432a290842ad2514fb2829890e17a434274a70bb152688548c1146146a290e28208686e5a8a95a42a45da8a3ea2612a3541fd150ad5142152106a9454743552122a242454bd28cb90851460fa548258f72d416c5a8a3304f5) (br 84 (pk 8 15 0x6c84a88b0a32fc28c9f1dc53caf8b1aa29b81b9110472a24854f145090a8a534a1a9e6fa8e2621ac1fc4297e29e28a5fa6e06e5144354f10d33d471311962146082d8a08dd58d6705f222a380febb8fb4c4bf1dca516924a0d65f8cf947514484a694522a2042944a54551ccd1210d39be28d0d0a5a1a5288510d51414a6f90f4d4274609213748aa624386682643716a3b8a2866aa21a21f44a8850792d452ad2a384550f29a2742821ba8e4dc9f0bb93222c5e5372fc10d03d0f21d130770bd24a0ee5147d21cf503aa1a454296b48a58a6ad2a785a531454a514f0c14a4a091533453ca894d3d4f7) (br 63 (br 123 (pk 7 13 0x1452822829f88a9210372eeb4a9e29a29a5e41bcb0a9eb494158c4c46f94f0cb4342c6d194f4554b14b0372fe29c5a4875ac4c4334989f62fea597d0f95145b56953c2d26cac61371935a54f06fad2b196b4540f28a8dd2c61f63756b4855105290e17d5ad1d0b516d2ca8ea9623ab18438bea9e2fea59635444dc1dd4b4542caa59633d535) (br 155 (pk 6 8 0x3363d4b787aa961252e429ccd1eab1864c5f5634543a5251eaa78bb9630a753c1b4454454b52b45e9723d5350a79be0b52e4668f558d5f) (br 83 (pk 8 14 0x52c2fea5a7e1313645a8078fa116668f503d96a5cac61432963c4b914b282524475514447d90e1e25045fd4b53c2a22181b9ba11117d3505f5ac1722fa86066a22092b48b917d4b14b1329f81b93f0c58bea5b3e2a23ec544a18569bab485d45bc92ada2d2a899a3c44c49d52c870f12823722ca1babfb96a586e8458a8b96a5ad2a7b2e29a2d637d510dd4fc2e49904756d53407e669311e2475510a195a3ec5ca8a3d4870bea8a21ea18a28f55045055158c4445c858c7b0dd64d6953d67077121094aeaa5afe0b52b4b905aa4a15a32c2e4194cd50c795a4364284cd00096a9aac603752c086a599a9f8528cd27577) (pk 8 12 0x988b5aee1514c54f0cd58c4c4788b9061334bf0f519e3344746684295f43d3f10d19ab185c8af99a5f8114bf27421aa085fad617eb1ace3b8b695f2c6274434584534fb3347aace1ba4c4928a1ad21695d45a54f45422a458928fb275450851ba2742b4cd0b791d5a4a5a621f622a569315155110f2c621a07e6ea8a10aa786ea8223a08664d751212d264d4f10f58d430529ba02a668a6969475512beb39be2c61f6a294f0dd50453c878429f6505512be19a275772fc87)))) (br 56 (br 123 (pk 6 10 0x14b14521c4344746f8a3514a51ea14616aa5a2a1be3ec608f50fb28a08e62c375975a4a590e1610d95958729616b62cc99895a54f04700f0475ac03d650956256958c5a44dca345551) (pk 8 13 0x334518b50cd14328c570b50b516c458ee02f8f27a87d27c294505130a2a6abb8a780794f294aface14a0ae66a6e5f84d40ae2955108b5154f51c51428caf99a9b9be07d47449453d4b2c229a14d58ca7a4a6c858c89aca53d453341f4669ea19a37c5d94a0c11312d45d843cc144c7d10f1be1066081dc7d9065a94a10f3046c9ea9a84fcb50b5176a282ec5f0ee07e11c0eeb085aa962f94f22c00c75c878b64999a14517c17ccd16a3046f94f0a79824994aa194e24a222454cd05a4cd1e23046d50c52d350899162625d853c898cd22d5f2fc3e45651526224a608cd149286169474475313049a9151b4df1351432968a88a95115f4d51308b3d452458d4d0368a218442a8666a1e1f62865d87d8bf0fb43ccd0851162d629451c98916a884288b0cb90aa89f66fa8a0cd0fb59d4311519a0ad14a4282c881335511151e4df28c87)) (pk 5 9 0x67c3c467a8a11d58c1af53c37d31544a308aa623c54521c1b22d4a70b533d13067946514f5))))) (br 111 (br 126 (br 177 (pk 8 15 0xe08e0a5227e375411250408c28aaa20614a412d1553457ca5853a7e3ae2dcb38a594ea6a3a2de2fa8f8a69a729c14a63ace2dc5453751447c5f4c1a6e0fe6381fcc7116538358cf9b72fa8f98316e2fa08621454b069b81a47f1731126fcc729c9b0431bf59c4a53716e0ae26e4db062a25342caa6a528f8418a10a5a1a458459bd1b4a733459c514a8a6e2dc3351f2bc31c5b852aa252c9f85348714d59c5b97e01352ca698716e4d860d672960daa68b3aa24fca74756904d88694ea09514442a21169293550c03aa1852843916a88a894b69ca704394a5f4b9853a8623ea8ace2d22d22d2b2935514205514dc2045951f0ad4d42d256973514b71674fcb9) (br 162 (br 87 (pk 6 9 0x1b23e27e7d83ec811431ad6708905f2e68f8572dc1d20864d84d972cb847d8b59c97035af62f6b384543d5bd3716710d4dc3a486bde0be1ac5884346d28c1acb908516e25c5c93639826d1f4a547) (pk 8 13 0x639250538fe31c5493a1d20be2848712e0e610e59cfb0a3a3eb494e45821d4712e29d3f11f14e23e0625398ea884e8a91160d1102b3947534524b294d27eb98b2a9610e2ce4b8b704318b59d7518b54451ccb8b74fc33e59ca591654462c58a7e538ba89f8da22c5497eb4a3a10621c21ca93ae15275d69076d6929c9f0a708714e5294d006ad28a91607e2045bc7d9414948e843a3e0fa116b48fb29d51059c8121c71d470852dc5a45894e9f99a17362c5ccb2a8e2d22c425c8559c18565cba9435a54b1471020fb62d1f26aa885b89710e2c53f2e45a4a18cb89bad2a58868fb51c3ed6f0538b71c73063453717d0c5886b498e69d6f0a70beade63a8623aa3aa21022dc51c5b90a10e5480688ea8e4ba7e21e081534fb2749b)) (pk 8 15 0xed470a152422d4b125544136538c723e29226d4128613647d4716952c50448569544a514914154452521374102b4a2a2ce31c6e82b8d92e65f8c38b726c47d47039a421215a51529d4d15f1675042dc52ca749457d154fc5944a49aa8e32657d4904db4a30e15e4db0a30a33abc8bcaceba96507d11f14e4b8b284b94ec385f85294e3548b0972bd495a42f2322c5abe2da49407d6516724a03eb2ade15abe8b797d3543066391f14e1bd5956f19157c5d56762d695440d6b28b984d8cbb16a88c5aeab4a962de28e29d6b306306b380994962c2f262d495cc136ce8a896962ca1a960ae12e12eb38d608e59c5b97eafa7e09d21c5791514b2e657c579aa0b4ace4fc5a54b21c3984395e5f8e08fb17b13f62d6926c3160da5298552c0da329f62521674a4a55a4a75351d))) (br 91 (br 177 (pk 8 13 0x608cd0d1514a693f09aade9b84dc1b27eaf90f08783653f49422c40a2a6693113f15f45431d3542423e30a3ae08668848254a7335250a18c59434c4345452b412a8f85393666a2a053a4a4a49f99aa68b2894a9a5142fc7f0953dc5449f8a6b0e53a3ab48355510854949a90f06a92e0855a51d5142cab490f15f21ea193f28a0d55a4a2a3a8a815c8f8f708b29d450151fc29d0f334b90cd0cd29c3354105723a29d3f44433457857066ace3f8848cd0792545f08b29ccf) (br 87 (pk 6 12 0x17226c514a13540162ce3d88710617cb904510a22a3a82045905f1d54705f47c9b33401917c1ec37a3a2043e89710e0cf474833444740b23a861222a383788e90d17d1f26cb505f0a310d3eca10b528a51c3ed1f26c9d) (br 77 (pk 8 14 0x2e62a2849450d51590d94941cd453344c46383d90a1cc2044fcb51841bc3d9b28e817d311f25688e93f11d2628882f9f64e83e8364890d9286514b51432551d0a2a621027c85a8be11571c7b1826683ec1f18e4e85eb785ed6f30612ec783def5af613229a4fdbf5cc16ca693563cc18be1f62624543b6e0a3ab485cd0d1db45559084af6a2b2e26a515370868f621a4d4c117323aa68b7a2ae3a8e0ea24a3e82622f87c92522a4fc4f04f16c792b40920a91510d4843d8929150154348e91116c9511514726a455310fb2d222a2e82790e02a3da3a51421a10e8ead223a88a7e5a8278099f64449d29c115475691f628ac184261350c20c594a4a3a212a284c5453ec4d5415bc5048e9350d113aa294d5cd1f) (br 57 (pk 7 11 0x6f11d4fc454a0851844a8a485733dc26e8a85098222547071c592e4508ae19a3f866856884a1a4549a97207f2b51d17c27e8a92505f4d45151d08915c0c462c8893a4247f2fc2224e888a62316444316b0ad28e8164cd21a454b90ad13a8488e8b94d4a7) (pk 8 13 0x13a17c2d4d10688be4a8a70950972b44e829c8e92a0792644b95a04a8f25187f2745f0971824c429d3f1f50904fc8b2b41fc11c3f9165f85cc9f8ae4a8888a30b519e26220ca32545f11129ccd0bf0149460ae3dc8686e4188e866a4a07512d0d04495a215151fc1fca712e2861469f85199a2124dd1509713f3354517cb908f88e13a3d89f89515a2f8b78ad12a4184e84549d1fcbf07908105b13c9f96a02a4449d29c13a7d82f95a24243ca291f1151fcbf05924a27422cad16a0b60b64589d254a73344fc7c866a4213f1f266a8a11d2b5151454d42fc852e45a45bd4728612aa88a194745417d0d1514d45bc5d5671355454515930e59d4d0a728612aa8829d694545a50d15122a4354529ac5a6210a26a9889895914543456543454284c10539824542d220a7eed95f42487))))) (br 84 (br 102 (pk 8 17 0x27e328ae1fc0967b93e2ea5349d08329a4382689d0711fca505c41ba8e4dc1c4c711f21ca190f05d4a49fa8a252a6867822a7e304a6a4a508284571f60a78b25945ed4d03750d4712121a146b292529a9b8be2ea142a89432be142a69251ee444504a2890aa250caf9253ec8725406e2c653c7f31c11ca292500f28aa88639511fc5bc3fabe438458948fe9b97e24223a08692ade0ea102928474432d45d4a88a89f6a2b2e0794348e83ca4a5144e9511254247f1210b5474a294d47c424a794519329a262374528c176cb993f5a428a988dd0a290e528c11454fcfb1692522d2544b0a3a88a8e28653447c3a81f8928e2438328868e24447f29429a3f9ba12911c7b31c5943052502121ea294d4dc9b) (br 90 (pk 7 11 0x20d4524a0831f42925153f21d1d01502fa3a4392a21a51446c7b815c711eeb1a3a04ba360fa7ba3aa799603e84ba7ea2a4a24a51465c5b4a7a8e98a1a07b5a47c93101b1621ad3f02fb0e53c1f453c7b65c236cb8fe2d28f92e0590214a4dfad20869882f9934fd4702cad24c4c74749b) (br 146 (pk 6 11 0x1fc638d90611b2a784b9971373ed450c14249d0fb09b18e1975a47d90e8e9092540fecb90928a53cb38a294f4dc26cc70b1867a9e6585a4a292160c5a47f26c97095364a5) (br 142 (pk 8 14 0xa885789b5a4715610690f70c728a4c8fa0d627c27c7b1065781b8c726c650251b22c2a283eaa29a8908871213ec4c84b85191121c21cfb3440dc4380fc7f3dc8301bb4a28a8482fa421bc2124b853d693dc7b04320ccb01c47f21cbf0a88fe0ba1e45f29e1212d23f8908f2444971c525228e3128f8c230e908308fb5148700e9112d23f82e86121c53c7b31c9b29428e3f81fc4721c5d45a47bad610e9f8d60f712c0227b94a0d65790613228c59c28cf7294cb0c72ce28c1fca52fc2941ac174a521c0fe5298e4d90a28a02631c9b17528a65851c6515129465cb79472a29aa221510f9514871ee7d93a1f61631aca7803cd104753ccf22206e7d8fa1f6528a59690dd50ca79670cb9ba4b8be149484a894522229e4fc27e23aa231653c4fd852ea162a2b2e026afad24388884382db2e06b77d475a45a4c726c95) (br 110 (pk 8 13 0x2942126a2a2d38a894610e58ca784b83f90e31cb3aa229e51cbe84a8af14aa8a3e11b2954d16529a1655a49514a8685bd514d53102bc7b94aa6814652a9a98a42163236b582ea7e0fe25c4e8fb14f0de13a3d88532c5f8a79060e213a7d83f97e20c8729403f1ac0d61b8f627e42830906a38a19970430d67d90e0de1c42f859c7d1ac970428b29b95e0be4fc17d971420a55ec4fc4b8b990ecba3614a90936a282957d28214752c2c2a39f616d51c4fcb5aa233a21c4bb2ea08504594dc53c5aca7a8e25c9b83e93709b25c3ec8765d7d51425c53ca193f4c451cbd8c884d92e1f643b2e09717d4351410e5197b19719351d450a331d5159509) (pk 7 10 0x3ec7526a9889aa120fb4fd450cf29e06d4c458cb2a824d5090d2b121365954d14b17e26d315a450ca5836a8e1895a4b68d289b5954f06d4252102fa8226420d4d07128e59c419960ba0c2a689926c28c4182e90e5fa8a52865d690fb1cb5a42eacb8a39f6a29360a30dc6253106d29e9084d8fb19ea294a16b27e57cfb42495)))))) (br 77 (br 99 (br 136 (pk 6 9 0xb4a1a086a4a528a89ba24a8a99a2fa2f212ac5abe18357cb4a9e11b5a54902cb162c24d50d52c52d4747426ad394914b53c5a4a594f51d31) (br 180 (pk 8 13 0x29498a1228e3162cac9a9e14a66851d092b29485a86e87b3354118729e30e30ea7a8e98a1a23e23e66a9a15a46c564cd18b08694aaca1230e51ca7841aa298a2a28619a60c2d466a3e4a487ac61a2294948ac96f50c4a56d42429c9b8aca8e53d1b115175292528d15454503d12a07f294b514f454a28a294f2de2f6a3b260c1a3642884a2a28e53cb51243263c87b2be6681d83e9aa454a28c9ab214e4a80b9612242b45d49506b3547903b33a0f2228950a716472d310ad3165bd1f295514743043d864db707b6fc7f19315119a475870d0b8ea794e2da50c564b6929334545450a52965151d5bd25) (pk 8 15 0x3aa2a14e9286e9210c116aa585aac65d44d407cad04d21447ca5544545254746148e91f013ca729458d1f53460c47d1b056abea8a2a2424548e9ba6684d48e90d294494cd0a50cd15aa88024a556515115375090a8a8a23a13a4a5451594248a9891094d467d4314b0dd58d5129c0a54944954309d4d5090cd5640dc024a5252a283749488e8eade135424a28dfa3a2b29ba8e28a28aa5a3eeb8b19c70590254554f14b2c62c69b8609092622625a8d6df838e108a8a9e1511ad634745050919ac1814a3051d11d3354b07f21a3356347c3048a9315bc4c4a28344511824c452ade02625d1f75c4b))) (br 155 (pk 8 12 0x7d53cac851d291215642b2b4857c37425414342a2668b08295715450909d1632d2af84eaa2ac8b196516548464d51062d9729d6953d250568b90d15a5090b4a12668be8bd97d17929cc1aa22beb2a9e51d1511521a0b52945c92553c375590971470b92b44ea2a305094d457c29c5ecafa2a18951d6953d4d18314e584374a6a9e0b946c29d8358c2b4094dd06c94a3986e90a848868dd125334af01083a03a7d93a15a2de2dec599a0213e406cdd13acb85cb0214e5286e8af0fb274d10c5b2e2e497544434528849f614a434b94d545) (br 75 (pk 8 16 0xc421ca5000af643c9d0e0862454b507d0214742428ea2a434a283e91d2d44748506f0d64e8b210f27427e6e90a4086c8b51151b20b25a88eaf643c16cc395f75d970b50a496a2c88160c026a59210e9b82cba3e258cb91f18729c6c94511d11d535150c388623a61ca7494454a2a1a29a0c28e821a4a428c39150358e28685f59723e61ca3a3a5a86e82861da4a24a8a88aa8a568a28fa22a424a50870875143d8ad0fa5a9a211551428a438e9214815a44245451d11d60c1e49891d143424a7086a6201d3642248551415aa28afa2a494624afa1a8483c8af96221253a3acb85d48aa122a2a288aa6252462464d514754725421a3c8046928f25681ac79354448810ad0248d68488e9351123c92a1121121cc3d92a5a81fc1648f8d68e8ad214b90dd21a2e421421ca51a20872d49547443446c9f88aad258c954c511) (br 83 (br 92 (pk 6 9 0x3e43448494a0ba43442423ab490f454455352b47909a9152b40550d0a54744488691d1ecb512522a23a23a7d9310454347b1151d4cd) (br 136 (pk 6 10 0x9d04f96a02a4a8a493a8e821a4a45443c6e8529b224a294cd0ea23a29e9293a4556d14b29e0dd505634d4454335690ba99a2968e9b243d51) (br 125 (pk 7 13 0x9542446c61d434342944a89d1bf2625a8908bdad2a4890a868e88e9414949a80fc60a3a0a51e4278953344ea9a28e5bc8d8398a542451cb093aa281b94d0211652551d06686e38ea3a8a4d45bd255444349280a99a2ca494d90b793aa28869252d53f) (pk 8 14 0x1151211212b51d121115424609ba06087e1ec590652b43e99a1153344d47c8ac9654fd1d2d413c6682245f16c2b45283d99a6c82957348414b7949d5140126fd1d28a52cb50cd43dd705682a0f65289501092a3347bc3495a1311eca53640ca6e80dca28baa62474ad454212cb94a1252b4529b210965ccd1fc0fa07e1f4cd494594ac94d07b1124fca6aea015334834342b286853d251252c4cd12a1255c44c5472b431666a9a8a87c92514d454434cd04f2941c43d884aa24aa3a3c85282ca1a23e4c4868d08fa8e88e8868710fa668be87d286434a54946e9821591310a38e2ac9455d428e0a80a89e41a1a21a30ec5a2a28614aa789fa8a9285ecb688352ca28b6a9253c60c66d6f2f62f6dfa8e27e52462d4f61d1d2d569)))) (br 163 (br 67 (pk 7 11 0xa5052a1a668535751094c48ea2a2ca2124743c9aa23a434a530453ca68aca2a03727e4a46b474851510cd13a424dd14b2ea8693516f16f5cd151fc2864a8d10cd23a53c53d314345651514b4d4b508e90a304474b50c3a3a4c4a7aa22de61ca7a8622a2145a884a861ba335511845f42b466aa25ca4213a5d468d3f08486e9a8b48fb54545) (br 35 (pk 7 13 0x17156410d2127e26a4fd0928a29e514dd28228646c53c355590cd504565290731822d457a62868215591752a26685f5754c457a2a1aa3354d08523608917caf1750d14249fada02165c6893f306a8a8a0812b43e8568cd2145a8449aa16a4aa3ab486e8568d53642a298865d453749d04f8fe4249490a0b213a2f99a3041ec275311825a8a28a2ae69f9f61612a28e85bd694c450464d6953d11) (pk 8 14 0x4c3a59308497527e64d0d1d2326a1ae619a2242d46f60c5bc21ac79435cc2a2b7b2611d54447484adac18cd8849592da322df8b6bb60c11cc84b3ebd83c94d1094d44c4b5296c78df898b1eb984fc8a9354247bd1d60ddf17c2245d4eb8425155cc474565152a23daf623a23a3d852b0a37498a962d22b2949512965148dbb617376d3f0b4bb627e564434daad251573306c98869451d75647d98305f52d9f65c34a86874b2e0590ec60ba61064740e6aca1a4d4a28bea9aeb8e088933e29ac79f614d2247b346282c185d4b28bea2a5146851d021182a68609437bd6964d4f))) (pk 8 13 0x265f97327e2925cca5a4214b71cb514b212cf8668b558c1ba4284fc9514f27cb510f2746b0908c22d406c5a97216d52423a5f8b2b16a884544750d695bc2a28e8a1a1a10a50d1510d48412aa196a8f8054cd0434743350d16f0432b2a194f4542868aa3e0ad494224d5037294c108114a14a47d1d22a11510cdd1151d48509d131131544cd0dd42450d1517526a2b253d1567c49457c495435d4262a1a2a1752be8a92518b3265bd1d5443a6a5892a862824757342464cb9a36b48fe16953ca593f26206201b4fd1d22a68810d4746110c4c47c9151fc9f044886274952d4374055151693342a2b797323627e1026e8c219a3a90a2d22863ed3f2365a89d51597)))))) (br 63 (br 154 (pk 8 14 0x21e13aa28a7a2a222b1851aa214e22a2224dd630ad16a3c89d03122a7b8509b23684187d81d9ee5687d886a225391622210d1425451129cc72945ac1b57b043a8a69c17dc728eb996f2be17b53c29ca290e3dd4b05f98e222538a59eeb185acc9a9e58c52c7d90ea8a3a11529c2b53704395a458a5843d3121cb18a38369472b5151e44741e4ad10aa89722de21c284f70a11f6538b798e0b929c970a5a9e544b182fade14b2b50d0992753110d04b2b451c9b94615f2a25685290a5ca2a12e51c6381fac617c644a533d09) (br 175 (pk 7 12 0x236238375512126584e8cbaa21ba43492a1216a5c8688dd2a224a544b91ac970a7aea2d262d51151067af6a798b25d6709d16921c454d107d37458ca88e615a4184289d2fc4344e94a2c62742844e97e6688e96514306b1a2a8a2a1a2928a502594a14ab497e8498e15a4244e8cd1630cd18542465d755a50d0848b919aa8a2a21a454dd0cd53537) (br 168 (pk 8 14 0x528c08a547c4c4444cd052a828486150911b05d2ca5f5095ac114d10d119a3644282794633ca5514dd0bf1712c6212ba87c9712cac58b48359729b84dcb943cad1112742de399630c75ac688db82ba62439ba0ae5ecba9672de58c3dc538c72cec585c890a621065d547102be820456b160e915ab896553c2b440ac69b99a8a85d452a621a28a859ca5b16242529812c666a9a0452b4334a519336e326b79672f639611b694a297d64c65d7b53c1eec9ac614a0d67b8a72ce65d8b5a418e52859453b4e14ecbb161975a4bda9e1692956352c2b4375090f20ad22ccd1cb29a4e8cb96708751c853ed1d0d907917229e58c4dd71424ad13a14e2d28a8cf05094e5299a0c72954d14d1f632e2956947525) (br 161 (pk 8 13 0x2d48a8a50870591935a4a73343267da3a1c751c5cd9767c21c53b160ad21c528528a596a3651d0a523a928ac8b3a3a535150870588218da4387c91524a4f94e31ccd1e45142b51516f59c33417d1517559ca794e2422ea53d1551c8b11524a0beb394708790e67ca79f64e8b28b28a50a13754523a0a15651511549432c5651523a4949708a97215945453d651732b2a2852897495691f6538454a28a52ca494b7ad2638195752ca4745bcb28b9ab28aa8e848a6866852a124956906b33c35edf84944b12522a5cb1eb3831d416dd63) (pk 8 17 0x1250871f64e817c8716929c8b1472967b81b91f1ee33d6316924228a0ba90a1a18e8a886a4aa78cb96f1155ac504a6ace21aa38a3a9610d0b22ea568bf21c24a454a727c790bf115444534929f64e87d85bc8729a5aca594f29c21ca7ace14a53453d1551c8b1290c721eb38505110c75a4a758c14aa68679692824a50d1692b215aa6a2a7b99a2d2534484dd06688686915043a1a43c43cfb22228a8a93a08714a868a2a2a45821d2122a5a421d4708752cf70bead21694354110d52c33d4d58d310f714b14a2d50d17529e15aa2a2a29614a45a4a5c8988438b3aea22c7bad20a73dc3dd6952422a7b9472cea68be85a97d1991eebdad2a785a88b0c596a53d7513a10e2faa79eea585a54d1311b25a54b58d1d02e4754342fac297119718e51d6b1a243545065da928e42a3a2c62caa394f10d5651516329e12e33d4b49509))))) (br 56 (br 175 (pk 7 15 0x61c8a871c49143454a7812465a3a4344252522acbad204722a8e9af11553c5296a43c2a2438474b52bc504a89354241cc5aa9e15e3592e14f0b11ba578d60b54fca094f11d5448790eb386e8b514a22a4945ec7da6a0d26ca129b85088692a1a26e811d6f20c254bf0a78fa6782194a6380d89288315c24a4198e0ae0475bc8304904331cbf21ccd) (br 154 (pk 7 12 0xf296222b18c11592c68a94511554429e2385183e9f652cf70791964b81cc6d1f65383ecb5146544a290e8e84384446d21e658e916310f5644354f45421e428398a73dc21467ac6a283c88554423a3084199e6094a2ea5441ba4dca34546044dca505fa3a42a8a0f711528c889965a95e14a12e538bf0a595a29c52cd90528c263b8221a0da2fca5151296294ad28c2827b85692e31c17c5294e67833ca53ed09) (br 168 (pk 8 16 0x10227e4a8a518e8484a99a18762cbe84290298831ccd44412a4b8a510a13f614688a50572541cc65cb595e1833ec8723e04b5a421cbf0f720c6794a429ba073374d905ad3f3ec29ccf0dd2fa262c084194a8f99aa286684c467462d89424ad14f28612e2f87331615921d310d12bcdd02b90e3dc538c588729e6399ab48142a388f94e0e65bcc7334124608af043942254cd3757d02395a28a5785184198e66a6e0ad2950f45427e2e24b84b99e1a25295a14e31c254ad10219e6c99a9282fad2a9e12e19a294a762c10a8a9251aa0c5aca4291525449057a8e0927b86886887362c97084b16334a75ec3741ee5685690e10e4b90a1062fc278439a25282158b0b08e612e2f8a54249509510e6694632e3443dccf0873e4538b198b29e29ea39671f91120e6568fc996cb801d0929d69052a1228e2d25399abea8a0851cc12e399ba14e668d53651d) (pk 8 15 0x2122124756f0a316a5a48aa3e22a16552c929152d44c4565150cb434425255a419a2d4830dd2fa65a8a21a115424215453744544254547ca310d16a2b29291d1652d6a294f3ed9716922a1312125680e9ba32c4c45f5151d751492a9e2b28eb2e33c9700d94523ab783ed451ac15e3592eb38a78ac857a622941aaba96542466a1a4741ba518bead20af5cc2fa578a7aea1ba84ad2aca2aa382d50d0b522a28a678fb4741e46083689f96a8e83096945492821cb5514a513f14a5142b4608a54944c4b284aab28a88aa3a8481f87da8a0a28a88691510d514928b210d5a49506d28a494a08849635940cd4f22c2c6368b506d22c8304354522a4948b08794a14a3690e13f68c951cc2ca066a79162d99a5385182d83094522a3994a16314e4188733445421d45035a9ea388a830a8a4956f1450c149418515083334a7424c7)))) (pk 7 12 0xa787d86c9baa285ecfb5442e6538f758c16a3686ea8a1baa88fa16a28c53caca6222a2625aac65440dc8e8b59f6a290e26e13712e4eaa208310a50a2a28e3749b8a39371aa3755128c4342fcd51baa28514cb2d4af0370372845f8a71631f44b812d43163504a386caa206e4285f9aae089b8a0a622a24b9462a27d8af88533d09))))))) (br 116 (br 99 (br 152 (pk 6 10 0x29e26466aa22366080425a96e21ea19510beaa26ea8a29e28aa0a9a29e1433345649d2d5150898dd5142f5510dd45535) (pk 8 13 0x9a5a826cc15444e892a9a1e29a8c0a1a1826e8064b5181274b58dd4544944842249a96a868d513a1e23544ea9a2426e81a50d29a6051553c16e5991507722a0c2869352d40c4a8a822825c4be84eab2534a8a4a23e1babfa9e0c23f4a78b191b2d43f5255a413a869350773f408a868282448fa7ead228224a4e8d553426a8683b89d3f51502d13a50c9a8b4886a827e9ba57a8a14743437545061061151514dd16323ea686a98528a59a8230a151594dd030ad2a281847b534514ac94d13a2b440a2aa787e9451411492827e9452cc2551520e5a801caf29a544a7850951061275150a1040a8a3c9512cd2533430453515115097514b70b307d5acb494929a1ba2d462c668b55a458c6b4b39715a545504fd08899a3f43354d06e9695040b26ead60713754f5141cc4d83356953d15544083ba253c7d0855655122a0f25ac5354f0dd505454d513)) (br 123 (pk 7 11 0x2624541f66e85999aa28a28cd0b34547f08d8529ba2d62947d93a2b54515909d2945ca2a0af2ec2bca797951453d31534c512104e98a15a5c8cd5143342cc5a4af172a2a1a16a8a96e21a0fea889894d15a37486a8a16a4c412ca545535) (br 101 (pk 8 16 0x8a82c9415149b08689d2d4314bd2942d45e97209714a1dcc50592422eea2a4a0592d460a6a2622d62a2a0a8a0851851518222a909ba18a18a7891509b484608068fea686e83b8b529e628164c54541dd4d07728a28a90a4a0b22d416515115534445251fc9d089838ab2494565352d42d5451454841649d0a396a13a374771fd0d0a2a9a24a4e90d204af09718a1aa4554d113099454909ba1e2868bd1820c22429291307710e3f93a4f8428c509b1dc4084e93e21a2d41dca293a0ee988fe10d13aa291312514d1c5831512622e47f25d0f0a51213742950d0451364e8c12fc35451c9885152525c12ea2a1a2265e96a099454545251832de242b980da4a50545274b7) (br 95 (pk 8 15 0x2649294b1154fca084d8b72a22367e8a894129a4584854d3ec27eb1858c7752c5ec9083f8b75a45a5635342d2b294d545253342d2868a8a4a24a8a819aa8a4a08b335151c441c9b0459725b88a98a4d55907d9262de47caf17634a4385298a17624a578c55ec2647da6a09d0b7b2657ae62b447c0625888523e4391610a22cb30cd0fb46c0fe3b95aa889288b01f859274a53156704524a5042bd4d2921711147c9411b54955103710d2927eaf624a6285da6a9b87c84595a3ae3ec4d93a5ba8a29a3745149aad626aa08a29353ed3105b19a5445457b0dd5145148a92517d2ca5345452557c22a5792513abb8fe09d16c3f93613a06a3b88b0a287f274a5136628514774d45142f44e88b09d294c50dd95e214668a69452747f4dd4f) (pk 7 12 0x24a5142145349299a077214dd1fc1c535077022912535453f44dcac85149d53cc50af28a19a3f8214893f462a1e26a18aac8214dd08531410a6293aa283fa621fa5c93e242169535251511761165a85bc9b27429a458810fd314534534fd18a4e8b299a0f93344e96a57a8a10222c28a5796a15e60ab209d2a2a29354c4b7))))) (br 120 (br 103 (br 102 (pk 5 6 0x3d4929070c71160c703d5129c494539072be5f83d8851072fc7f) (pk 8 16 0x14904ba12548810cb0cb30427c57ca8a0e0e2b098a9a8578a096a0c525ccb03895e097515352644d4c13d426a7a9090a5b6aa78628a92e2a2a4a09728c2a258cb90b9071315094d46d04d1f634483820ca320e528a282e94f295250bc8c514e878949452a2929eaa689a8d114e09e04d1c49708328c28cd12bc2a41454947b0771454944f9960ae1e4a32bcc512a29a1594842d454ac629a9f81c5350d12a5452642a44243dc833145f94617e6094a0a5264495350cb314b94340f617c518890fa15e4b96a16a428518830b514a4b9a21463dc4b87a8ee4a85297e06d254304a5052a6a5a94e03595e27eaf96a2140da3e92a24a016658851253d41f4954d44706d14326a5a8f50f627e514929511514d48504ca8e25c638f50a32d4d1068aa24344fc3455f26a5a9962fc7f07f0971f4458b508496a658214772fc2ea7d92526a0771164c8a3294952a51d)) (br 104 (pk 8 16 0x2bc0a24c89311221a4948e8a8a8a5287e97214d1360d67e9aa4384594e2263f492a0e5f829c4758326c2c28e8a32242b429c12c02430aa24d8a94747a8569514940c2a2a1a0d65194a15a2124d8a28a549428c494a295a86826c1eca909b2b5453f56904343d8991d54515a0a947428caf0a9544a508e912294d501e9512952511324a152519eaa682594d1513f492a0e6383a8d50a3a7e5a8a182b93628d0d0b51464e88e85a4971092b5451453551f0a292e15a9282b9ea8784397e24a2f428a4948e88926cb51252747a94e152544a692541ccb) (br 101 (pk 7 10 0x5342b42d50d51410c9a89a93a14e5f89a9ee13a00529cb526d1d14544c4c49289a853aa28e84b8f713518a53a9a7a8be8bea8a13f2bc5a551474544a1a9a23e23e8394d4d41444484e8ad41c4b91f26c0a895a53c9751441d3529a20e25d25314d5) (br 108 (pk 7 12 0x358929ea0d6494474929fa528cd1310d68989292a29e494474990f524a3887a91d0a5514a690d0cd14a929fa07b2953529c5349a81893553c11d11f184a52b44a94e14a4c44a90d264294335612a20a55454d0a55a52526c3345285492a314bb07f14d1fa2a5251160e25393526229a1251c55f125077214a69fa6688e93121a1fa2a54518a8984c82651d21a4c4c726cbf) (pk 8 14 0x4f8f71452122bc8998a17d1c4524928be943514334a4a9a44cad1251594744954d28a3f449484aa229216aa294113553c504a2a1215a20e0fa52a12a88a08a2a12b4b0616a16a9290907d0b51aca51511324945a90941c16ab4925224930fd26a4945685a94a23a4249298223a44ade23a26a514b51454241dca2a82182a7a3e4d98e2b2544424a7a4a2ce53c15ab3aa28e8a686395aa284281fa0e212264c726c2b40da3ba9a41cc50a50bca9a11626422aa28e8a488f97718eb9a8a7e88e94f12529e47cc71732de47d7708ea3e60892a9a09d425074d4bf))))) (br 108 (br 125 (pk 7 13 0x182264a714526a1fc304a72fc1453149a8e610a3f9ee10d1fc9293533c1dc5088512622c142a78fe24a5483984e83990a3f8fd1871dc33ca698753c4947e8a95dcbf02faa215a3f80d4929427e94e14e21a3f8a93dccd0991820e629a4d47f3dc514a692510f4d4214a933ca50951323049b) (br 123 (pk 8 14 0x15a0ea4286598a0c54745eaa20c14dca0a6a0b208e4d4ad14e504b703314254418a4c54b2d2a7852d350991426289d29c1fc5498e2c6514b48514c55acb30b30329455a4a72dc1baa286e91d16911d2d259a8a1665b4b2a62628514dd062ad28e8d55441663c9374d45442d2568bd2cc5a4a72825ba123983693513103726e9a95a0fe6e8a085dd6d51412ca8a9a8f8988dd29a8d8638b1ae61322b25b42a5750c55954f16aa5a3a7a831cad084a622126e84ca3e3b87a89ba6a0ee4287b06b264a111f13a2a24c836942538b183595a0c20ee8490a5985683b8755144d48e92126429c9d07712a15a4587f2ccc509918a2542143d48e9325983b9965494a11629c4242ca8491d2147f1522d61ea84941073126274a72dccd) (br 126 (pk 6 11 0x1b94e26c4442945094e6680de544a3aea0d659d650772d2a28a8a6aa08a097e898bf8bfa9a0ad5e5490775141dc538a88e097729d1315128d410790a550c1dc51a8251464d51494f5) (br 122 (pk 8 15 0x2588e94d2a444d3528e15a3f85ba82060a968e82283fa6a568a891533403770d5128aa6a4a06d19a5088a9351355144d55113e26a5083487926cad07707526c2b4dd294354568a29311c411ca2a6a4a89a8b728d0900b03519a388608ad1790f630442460a6247c7726c01e3487311f2241a49b1fca7026a4a00b2b50914e0258f24c8af84998e25d0903b95a5a84b9161254d45350f29c710369351e41e4a396a18e5452505446b2625681b98118e51c528a899a50a12146458135251350f621509116598fe13217c0b63b87f07f17ca11091325985a94e19a4596e6784b82384c8fe0b24c41fc470e24b85bc5f28a5456728e6782a2988e22a22cc7f17321e628408314791dc9b29c474a689283994ea882ccad4245451b2dccb) (pk 7 13 0xa7945494458a69451ba1fc1425b87f5a4a70dd15a4748a94507322a5153708e8bd15a4596e2d23142b53522a514a744c27c4749b86f4732dc8b08a95a28a4e8a692a5399a0bd29c608d50cd17a0e64e96e4d8544a695a14e6e892826cad073314a70a704f26cb54742dc26c628988c52b4a744c47c0ee4948e8dd26c4494e529960ad11616a5b84585848b2dca7334cf))))) (br 106 (br 123 (pk 8 13 0x5042651509912a848609761c125c2956932c21cfb0e0a2a424504bb14532c7d853d1528a1ea9b9412122126588e9a86e8909351772428e8fa06d20c714b18ee0460eea792e5289088eaa214f1dd452e413c3b89f07d2741dc850a793a418a784b8ee4595e2121e4508cb83787753c27eb990a5181cc7726410a3081f93217d0f50311cc7751429e3baa24d5091510dd53d2125c14a8e8bea124841245147d2bc1dc5f5092424b8a1274cb31432c1722c820d69255090ad2d44fc579161721967c8970b541d410c13ecb7) (pk 7 14 0x4e9450bf4845a41f459d6d2d2b180fd632fc1f53505d4c75054d07d2d22fc28cb48bf17146d4105793a09d1b4bf345453f421cfb14916f29610f12d63146a08a09a211d3f41fa3b8a3504a78519a2a884d451a8253c2cc519a2a284da4a0792cc2cd253341475453504753c92982282514255510cd0a88d65681e94a3049b1452da0ee5145895a9a84a8ad2dc51a1221e07d214368dd5141b4514dd424314a332cf5)) (br 126 (pk 8 14 0xa70d1454a08568b18bba36142ba8f5504cd03f1ea264888a3a6a05b1cf62cb69470c5aca5d56754460c60d6526a5d42143e9262ea4d4bb58c0ca51c52aea2e60c2c5acab4a820ca17558c625511655a5415351309b15e5245940e24d8af5f5511b11460fa5348915ab480bd1b2ce5cc46c5c5511a229d695ac0c4a88b99470af4345cd1b28c1ccb597328e59c0c4b98528a12bd0d17b2e68dad2a0a8a21a1465a42cd1b50414624c59c891064dc439a20be2648da82578868a726c166a08b49751a2a680caa21765acb79731632de9ba8a3151311123628a8688f82e94a5399a5f84f81b57709f0ee21c5448911b215452bcfb) (br 125 (pk 8 13 0x2948722206b4dc274474a90fe1371fccd1dc0fe1d88e89b8d6548548ee4390a30421c578c127c1242154514630429e378484852bc2148714a5481dc5345dd452bc51469214254a33149a9ee29c5143b8438fe10a10a484870731fca90a9304b31450b5aa22d6295452142de5ac8514a908bb11d07d5449f94f2a4254a28a88fe2a4cd1430773149a8308a290a28a485091094fc4fc3d9ee54aee28a2a28e8a50a548415cb98ad3340d6a2952b38a18528a790a54a8e29ccf) (br 123 (br 154 (pk 6 12 0x8e8b198231658cb582657d2ea5848fa9e5042a408e3e8c59ea2f6b194f2b2b583897660aa210e146578568c229e2bc15ea7a625649908729d150a503745545) (br 98 (pk 7 12 0x309460c2264a906f2145141fd3f0a3262484a914525c5149d166848424a90852746914514542453c908b089fa62485092a44241dc852ec4e8fa02c8c2a28bb02ca8a518a294d48453c1fcb4aa24845d54d2a40623e54514d4849d2942a250810810aa2196a2b2e28a528429452ec0faa88cb9692faa2ad603083fad2378b4ab2658b482c9061dca353caf) (pk 8 15 0xaf12e514518215452949f803c872c65d84248aad2212a2ad611d2845a48ea3e2d23e85a5ad4c45949ba8aa785184246d28a5787d14a4c8b194f29a1af1856750914f47d4516b23e7a84299aa082848524245453ca094620e668a0886856afaa2ad62ca5144e8ac94545433ccd4fc19a4292129415e2954b08751c19a52ac619e33423e8e8bea621f47a8cd13423e638a719a52a9e2f623647d4f2c6a08c59414fc294848b4a3a10e8a839a8a29c29ccd5ad511fc12aa897519a2fa7a8108851150a52146f0bb28c10a5d8a50bb28c8312112147c5083e83794a98996a78a794d2c252453d150a78a78e633a57a3a06e4fd3116b29e52aa24c832c5e8b1b12316b28a78cb12e2ed7d01cd875945bcb5aea296b69610651752957d475510bda9e1460a32957d544a593f4c412a295514850911b21a1755953119a0cb14a2a2428a359509504a9))) (pk 8 14 0x65cc1830a3e658578cd33c544668baa6a2ce2365f8cf515410a526a32e226208b124221d450b49522261132a497514514cd33c7d05699a538d108e9525240e260a6a5141f4bfa9e15a5ac1dd590a1aca14aa8a6207aa2a120811bc544cd28a0921361fcad28a84a821151822949b0fe53841d7f34460c5441068d952688688a515150ca284c57d17d514a9424a30c122a0ae8485895215e454848fe115214548c1131424a30bf9520fe84a8a1365399614d29e5ad5104c9468a88999a15a284a28d107f07f12e5683890a2955105783f98e25d410568e2a8abe8493533cf5))))))))))

set_option maxHeartbeats 0 in
private theorem part3 : ClosedState 279 (0x8022000300000000000000000000000000000000, 0x8c0808808880080000000000000000000000000) :=
  br 95 (br 171 (br 83 (pk 7 12 0xa8831a762a22a224cb92f47c88686c91d3e4214518d90671466587307e80632c872f42847c8d91964f8b38a888e95a57494a1a3365cc2e4534bba1a4d85c8bfa1a459b213601f26d0d32cb73ac2a4a89492ba142544b919d14d17f574c54a43f4528544d34741cc67424cc54a4cd0c92e57517333623a424544cd0932e4176338a333621ceb69d673b43e4b28888fd31469ca896559c4746254d1671112f551434dd) (br 93 (br 106 (pk 8 17 0x434a69513a42524548696a494394a89da18a464a8a9e528699192e48e83388f11928ccd1511322924e4949252d42766884696a728ac9630a55344c9f64d853c991192a29d872a5216715c81c79cbc8c52a2b59674ec01753ca51721da66ac6d386982f9322729d89da52c783153b132bb847815ac6af8688b508e3ec9b24c0ae629252325442a2748a89da9d8b68a8a1a3b457d5d2e45451d17f19500f4ec03d6369c3ed8f0e957c57d77334274a68afa4a2a2a785a9ca31e5ccfb26c630a69362e4544cd1f23742e4669da172252668ed23c9f099119534928e9aa24746f) (pk 7 12 0xd38e91622ca7c91523a3945945b5390cc8b2a89da0629792a2594c93ac335150c937424aba89c9722a21929299a76ac21752c2172ae8374eb5342645c8eb29a4ed513b417276992868688394eb3e42746684c98a18a7499215f08d34457cc904114a629d62be234549721f210e1fd770ba8e95dd5f09f0c11d2bb9a6051926bb89f314cd3b529)) (br 73 (br 243 (pk 7 13 0x2e4a48144ed3247c84748ca76336a89aa5342ba1586a9ca3e5290690fb3e42f43f4ed1a6bb90e13b394b7086a9e604bc82f29d9aa3e5a72be129634cc886919199694b6b46bb87cac61d74ec4348c96d5dc53cbb8fb6ec655635fc232b097f66d590cdbb60fb33407672a4abb866ada04d9aa4a4e51ba3cd0912529a0b9284bbb46a78494d512553c6e8b69f2b1b2216e376bf8b897f66d67) (pk 8 14 0x394b685e55929a544cc9222b2534b29513322a21baac88ca9aa794a2a216357ce51ba2b2544f31da848888acaca13667d6d2ce2b2ba8c984645769c5358f53c53d6315d1a12ca3b5255dccd14d2762eacd95f31e1795657747457c07cbd11d0a12ce6a88e967344f30b1a72564b28f939449459d3915f544ed2e457c2be6a89da9a7287e9ba16532663ccda3a16568cc799b54447457d5d29ea69e615f574a68baaa276a1a1462ca9d94f2b23e46e8af8dd0dd2ba3f5390a7acaa89e608d192102a899a424ed5845b4c78d2b365347e8b68bb851ada59ccd1721aa849da18a564565631096444656739529)) (pk 7 9 0x1795345346eab20d9644c98669090ed58d8f59416a6e8a89da8e8728ed23a1e6acaee0bd3a47c8334e93cc424dd028cc92ee929093b56105b87caa28a834d6508d545252721252dcd90f9394544668bb94623a16121d6333e5dccb3b4b9)))) (br 91 (br 117 (br 83 (pk 7 12 0x444551592eeae91d195534628474a0b4e17ac18ac95d5fc136aeaee868ac94d24a0ad585410b288a0528e8bd5740ecb995d28c2f421ca6aca2b22b286a3a1725854122d670b0a4a4f459cbd1722222cea88bd43417ab08a8a1aa68314bd08e90a2ce928c516a4e88e8bd0550d209e3b8a88f2a6a1a21a5c91609d11c29a4e98a2de5dd0d26cd905e88e0ce4756702397a2ce8ea1a08e0ca36eb782f4675dd0d26ccb) (br 63 (pk 8 16 0x4343645a4c5494425590b91252748684c89498a4745849cb16d5aba524356d3827aeeb18ed90957c2ee0dafe2b2534588f90fd21aa085c90d5dc32c7e93d23acd8a090962d6703701b3f41fa1ba8221a8481b81dac692ade0e532c43408c9d3646f0b91734a45cd0d06c9324956f1291f213a2e6869b23794634e0c558577037346346bbade0c25ccb385bd2532541014262a4a64a121425346f1cc4945e54d11d1893155d0795642f43a4c90baa82668d912525262ac61793155f1411752a2575251254f4494494cd1928e857462551494c55bc16f2751d1ab3f4928af95915f364504cd4341928e90914d494c56dc584a0802ae62ea3159b0b10655048488498ac5834886a82594589723a623ab197318d27a10969c58a3acd85050d62d6f59c8b) (pk 8 12 0x37832d1119247477030a4a0c28480ddf718c2785f08696a21a24a4e9b2379360870dc15d28474a4a424c91cc09a8688e92528208aa888ea3257c9d08d15f2d47c8ae90d0415b4425512f4cb0b6ace3a43624ea3a6481154107923a928f2aba669160c95bc5bc9f11e0534f34945a99a29a2e42d50d36401b0ac9d32418a2145a83a815a4a03ea093a6c8d289293a58ccd0fd16d18a3a48e8fd274c95bc9b00f0dbbee09b5e4474c969d6f06cb4e2b213d23a6cb4eb797309291d365771bca312504f5611414343896a16568c575834943cd4d3343f457406e628e95bc2e6b7ace92860c9d424c91cc57))) (br 121 (pk 7 12 0x1922cc5e577041ace9d8cd88e8fd64c136acb460b523abc8b34ec434398ac97216a84866854a1a3f57760c571670850494357710d16606a6292219a2d2628953045dcfd0cd1594744753b1360be4396a1fa1728e8b3a765180f817c371cc9724c2d29285aab214a1968a832d5f49462a1222a2d29294d4ece90668664b5475771252d20cd74cb54ec23a335771fc01b68c68d9b1cc4385748a8a8a3a3997705759d3b5bcd3) (br 116 (pk 7 14 0x27a4541fd630fd264a082b9a7282928a48b48fd58c2169e86cb465a8534b28e558c595775042de302634b4abebba4a6685e8a09255dc26c49486ad257cb3859d1562c524afaee16b03d630a88a22a22c6929412ad6f15c434545251fc85a121675bc1caa08a0aa28685956708d0fea493916f5451507f1392d2afa4a16735458c7f5353b) (pk 8 15 0x1591634f456424cab1791795456f13d2d292a3a1b22fe2ba2be92aee2fec5a1224a668bc95f2a23a6ac9651835b460d8b2fe16631641ace9d81486f1250de558b30d39aa1aa9486aa1a4d8534d121a2d4a50d92ca5b40d56713b136868158d92cd090b311e26c23c3e49b1252cc9110924a5dca333423c0dc9b039aba1f24d92227426cd91fa13a5197219a4240dcae892a122ea445595dc5dc60d252fe59c50462cc28c59935e44d8b499aae8aeaa288a761295ac4f4ae9414943e4b514127a6c8fd58d6f15c4944a4830612cc494ab14a10d05e86e94a4a6683e5252e44e4235254247f0c59aa4a45b4869a22225945650d2d4282868b3a52928355691b25041b2d38d1abe928508c521a5a9361b215d35423c0dd6758d2508693d244518fd344b907f0370451ab57cb184299b59d694942ca9490d3445199a1695740ed6d2ca1b2598518b54e42dab48ae8b3ad2af963062a525e9514950924ce5)))) (br 83 (pk 8 15 0x10e5dc4f8c50c54a45c835820c559fa2b82ba2e4ab3f57713e33869d8f0d3b1e5e81391a34e2b83147ea522e49309d42c1fa468315291724990b5dca301705c8ce7e82524999a1265c9466884389499a698c68c116a2ac156a794a216146a8a121460635744fa522523f4ab334cb10d03fa2215e9c8c121a338294ed0cd2ac869961022724e90d28c5dc5888694a0c9434cd1567e9ba026c514ecfb1961461252ac498a3334848464fd2a228cb91ba5e81a4434cd1a70ae4d8fd28c6599224a125474a31961ba454910ab196669f26c87e98b0fd2a28683f50d3746c8264d109c98a21a7e808aa21524e4dd0c512a6c97a24a4f4494d93e4a30590432f428c3b45ea5250810d891da1fa544bd434cb0a89da3f46e85b48d1f2668d913b29a4f46e8cd09d11d1da4c9f2518ae2a21323f88c811c7f1d358da705e88e1fa58ace45822cbb97a3e41025ea1a4d90e3763645d86e8e626c26ccb27ceb) (br 75 (br 121 (pk 7 11 0x34407cfd0b913210a688ed34d771a72a234d67084b4e0575dda357c34e658869a63f8036bf83f59f57c2cc868b090d57c474a91fabb9a22fe1661427eaee1fa19f0dda757cd507f3a5ab04d9aa136748659da1a306c4249b1093a4574d15645dc332258e628c498bc93632c0e20d8cfb4e14106cb4865abebb806c2f04b2b25a57726cd547583) (pk 8 17 0x1f62bc3ec9b0ed42c0c672ad224442cfd0d511d3b4d105d8c642c4882ec8d10b2f49b1190fb2347e8bd2e44f9b22ee14d53c05d3b2ee07124cd129434e7e87f07f5dc5497218a2da60c53d675450912917216753c2d4633562a24642e4fd0915349314d2ee0c64d9766a81b9251727c848842418cb924cd52f4e50e503b98a488fd1191fa5c85d93604880c972499f65e8c911d3e4d90544d509291532426cd50d52f4b953c264768bd424e90e905c9fa6c93e10d53c7c82ce1b9aa29e5dca50a79aa5c9da8594628253c848f90a09721412e51d139424ed0b910b2d41724e9fa2122e44244b1fc3245e8859613b47e87e9150fd5854f0b917a849d234e1fc5d884a1a7290e27ccb0d30749721727297629e2c674b061fa1aa28c570d61fc698c61462c65c90905cac66582954f2127485c9a6858588d116332c32d090d119652803d0b0d315caf88594a424e905797660ce559c8f)) (br 179 (br 133 (pk 7 14 0x6082d50d32c18b28c7eaa25342d468a82528a087e8c117728ca9192668669610ad5442d466a825c85fcd51652c2a0a121822d42a4504b529484828d411895342ac6499a7e9ba066a8276876a7a7c85687e969504304b4a9a1cf544544ed1fa2c69e97216a3b45354f094aea59541334849d205710d0bd504e9334848a09723e4d9) (br 183 (br 67 (pk 7 10 0xed1ca3a458cfd0669da394544e964c19a7e8889ca3a43b4d31d64782ed4f0488fe0feac9695442eab18768a0aeac9876b06b68494a098353cfd16d3accb02f17315e4ec6f035b860563f474c633dec9870c2b18d2ac65b06a78c993b34cf3) (pk 8 14 0x3f4671ba0ce6c84758311d244064649720e919c66ac612504d3b2ac3643f48e992758318fd27679811e2ba79a9e6dd832e61dacd879b261092c2362a88728e90c53cd590e53623f4494d95041b2a098952c2ac23d251513a47e8478c495d2acf360d4f0ed2b21da34d5d0f35b43b51d02b1dacd8504e960d3b14f1855049d99b15d1f2c18e1858b0666c8f0649915046249db8666c23d833cceb0e51b21d63946c9fa0c62d47e87e9b26a8628fd3a469ac6d38ae0e618b306a78c195e2ba3b474a765183a5831091d2c596327634c8f0e1b0610966caf1a611a34d3b3cc1b170d8317f17178d8b0730a50d51da3751d11d3647eb060fd3b4424d958c504ae88c9b29db4e338e1851b061aab18518519ca34d3b0a310932caf1dc6f)) (br 193 (br 67 (pk 6 11 0xab0669fa768f90729222a2748334ed23a7eb4e1d2665930668a79fa768488fd39474ad619a3e43f42d47e99a768af9d247857ced32c0dceb10d1096cc3626886eb1221ac685496a0d67ea9e3acf3) (br 43 (pk 8 15 0x19d3b11918aa789d94f2c45649c96906691a53d510529022e4668d946453cfd08f57cd508e93b0c553cab14d354dd06aa762a25c8308d53345a462d512be849d219a172102669d26486682bd415b406d150cd4f43751d24a58c16a728e924a19a6ca9e7c83e48f14d15d1253f4b9324eb0379a22e43f4a096916a0deac82d559374af0ab14101b3445a8e66690901b1bb5a41e50bccd15e7e8ac96957d7716506aa3a33475c6e95ea8828d1d06f21270c6e95e334c510d23a3a46e94d2a42a46296a15e3345c8578e61acfd53c28c1723593211e588c93acf3) (pk 7 13 0x196768b10cd3e46e8d90f910d172728ed1633f4ab0519fa146759e614f28c374494e50dd3f4748ae9da18d3b474a9e5580d82cc373f4ac8d38359523f54f3cd7701b9e60d53cd770f33ac386b5b16af80bd1d05185e4758b2ee53c3f5631763649d8728f32bc6f0a315601e498d91e6172324799d629e0470dca798a1e6d98238758f36cd6d0634657707297610929aa793b3b417c579e63787997757c77))) (br 93 (pk 8 14 0x77084bf6334e90d53942522b81b45769c0fe9dabe7682b9b20aebf82b8bb87497764d4f0a6b4e9d94611a2ac334a68e50c53a54f0668ae6cc2ace94ec1da2babe122378af95e478af94f15e16317c6f32c544748e50f91da668af0dd0949da668fe0ed64c9d9463765cc57ce95a404e8c8b5abe1bc7c9b2338325772be1393b4518ae14f3b48f3ac2e45451d0e908b132658fe0d316b23aaf9965a8478cb3ac1d23f9691d619f6ccc991e11e0b53b4b90cd4a4cb3e41fcb48eb32487) (br 73 (pk 8 14 0x3682b99a76894843876abec599b14f6bce50b91f26c87685881b4373b4575fc4a43143b561252dd94b13923a3b44a49cadac58b08cca3229edb95175c5ac395192a2cd823453cc514f544ed06f3e5d31772da464a887682ba325459b04a56d5dc394a6a9ee98ee51814aa09090a5535a70a51bc3ce6990e1aa19a4258b57c1ca2526698a32662d5116334c81c698de0953ce474a6b16af8c68b521ced23c69c9d8af0571392824eda733e34e645935b43546950d24a594a685099a2d215cb915e69824ad3a9e1bc870a7b4e66d510d501b5dc425a757c53c0aedd815b36bb8a78a69395accd9a638ea88cf8a69395ad5f79cf3) (pk 7 13 0xc214276869ced3746c86b0eb0eb1da668379b2458409661da23aa78468ce3e429e5c8675dc282a7866a9a2c2bb8749611610e92e5a70d9434c90b93e45703394a2bc6f28c03c338338d30675b57706757c12c544668b53b4728669590ed424544eb58412cb9a1a0c63943b6318994343711d19a4246e8b19d22bc584eb22c870b0a1a2bc6f32c19c698c5abe14a28c598d315c8f)))))) (br 67 (br 121 (pk 7 12 0x15d49456949334584c90b1141252584585493341422ac7f32ced16116f2cc5650d37429ec1854ade24c2d468cb4b062bab793668869c7f1521b326c2d5590d1baea7b061c753cb5adec482ba649d615d43416aae9da6686691d34452cdd0d106b3b419a3450d2f275ac21a2a79fa115564a48d3a9e0d64356115d2d20aeac8868fd2e45d47e8ed4a43a4ac93b5844743f54153dd303f49b38ec98ae99b5ac16926d1d1293f5a35bcd3) (pk 8 16 0x1b5250cd3946349c9ba02f334e9125141252668e91ca374fd0928dd2eceb1250bd1da6689c9ba1da7491905515d1f67585592915d584ed1a2374fd0fd1ba3a50b6ec1dac68e9216c98749a70e95843f4af82cb465cd0d06f0e953dab05a90919a7482850d3ac728949f2318668dd03b3ac729362ac34e0d83b5d358c2be948fd6ac2f59b0e905a4e94955f1ad2f2ae8b290d1795755968c1563f8319935e4356c49d2a7ade07615d74d6f0dbb466ec57d6f19c1fa748529ca2de5c8748c943408e179561fa7686e05e57874a9ec18768d3092abe3b4699d219234d0d2ec2945090d1ba1fa434e942ccb0dd12519a161334fd3b439405ced34c37437472ada07499a769a65d83f434c7e97a728699d22ea5943a5610fd574ed5bc3165249c8cd3b4524e942d6b)) (br 51 (br 133 (pk 4 8 0x1093a42d63a4355392c228509089334ed) (br 93 (pk 6 9 0x474344ed06f1320553546e94a2ba1fcb48869d6588748dd1d64f93602313b26cd51ba0a52343347f3b439415c4f9da75ada1d3634136334d51722acd90ed3ac374528749aa3b40cc9f32d5f) (br 63 (pk 6 9 0xfd2121f22ba5e9d6252212b78ab3942c428c6f156768928fd1251f27287987ea4a7582b95f1fa2ba559da6684e884ade102c58409662ba45432d0919a3f50d0e91fa559ba15d2121ca92abe4643f4ab0ab3e4d9) (br 213 (pk 6 10 0x378dd32c798308e60ed3346c93e1d20e932d691b2418928ac9f61bc799462cc3b46e88c8f936468c3f4584ed37428cd13cc6b) (br 183 (pk 8 14 0x2c629ec18a78ed1d21d27288c9f6c996b31629617aae81bd5d2b2595110a95ac62c599ba31a564a58a7b0668c60cd1abe1a2375893cc57ce92442b2574b0b2611d15d8b1612a414206ebc8ed1f6c98e9b062c2c5ada2b217aae8dd464a315f3121469296b1830d11252f2afb46798929d2b486e8d195e57439474a4a58c1baae8e9059aba7699a2f21a2768769aa8e9fa23a29ec18c9b163464755f1692825d48ea3223a7e84a9191fa1f6afa22115584ae85e55d0cd504b49fa07aaf97a23a24a4755f3e4d9) (pk 8 16 0xed6dc3f5bb0ab64c2d2af9d21d61427e9692921faa799306f6dc5745748c8fd674748dbabed188cba62be1e63b4bfb6e64d796644944954f1b35742ac6aa321725481acbcaba2baa79fa1722bace8aeaf2b6b4e06b334688509aa2da58caf9da15d5e4e50ed06597a7e9d29483f4e91da3942acd51b21fa3a4768d91bcb306c9365a431a7984d9753ac3cd695b433469c444cd5745756314153cfd03cdb768d5f4341695656d0cd574185752be13b355390bf93628d1114f3f4354af9d21a22be5e9d615209f1a33355d29e7e95f3b58b)))))) (br 121 (pk 6 11 0xd66e8848ed32c0d62ba9285c9613f4eb0fd32c1fc8e9ba355ab11d0da132488fd048abe4e82746328c2948e9ba4980866a8dd1d6d98d98dab46afb061ba4344351d0fd06b1424c9722bcd3) (pk 8 15 0xd91a61da748ae93b0e95650d0f91d23b475869a76b081b8769ca948212629ca1f26e886886a3a2e4d30f936421a728d1815b3e9d805cd50c53a4294849da9489d8d305296a2dac68c6d385c9b22acbb069b8e1e705cae95969c29ef9b6e66c05c474d368d6f0f91d223a424ed0fd4a50b5ac3062b89d9291aa4f84ecd5252498b9876b065586ed8333647423ad59fa2323f4d90ab1f26e8548fd3a413a559ca14a47457824ce546415c8e9fa6a8c603318c0dce98573f42527e9d21324247c9ba0ae6c8e50c9a9e056e99da172498f999f34e23a6dd930931fadd9732ac7f0e90a52c22e49c9da8594609d122294e50473ac7690b028cfd2e43b48a9254243f4eb3a43544c8a51fa3ac10c5d8de1da85a1a0863ac9f0748fe1da4350b2accb))))))))) (br 117 (br 100 (br 92 (pk 7 11 0x10a1675749d0ad1e426c59c17426d7707559d5d27424c4d97a518e90aba4a7a8928b08b29512644642c91628e4d81b816ace0ae4c8be51826d253a426cb13f42c62c258d670a315d60d8b1d292859d611d2a08544e926ccd) (br 148 (pk 7 11 0x2b2176ab86283e97a2a5751571570b5504b2aea13a74a4a13a3054d0bba8e2f251c534a1077314a305509905726c51aca282a68e13a426c11623a8215718551c9b2d4b13f41ec18ab689509f0628eebb9655d52508b07b28462c494a1077314a30550498aa304428fa2ea5b46596a589faae85d4b28fa16f0fc2ca23b5ea087e94916162cb519501b04724ccbb1692817c5918b2d49516529a2ca535253a4cd) (pk 8 14 0x4749d09b334674b112a2a2222ae84e8b9aba5184092a2c57903513a1325184949d254274b128417c1023b9422ca4aace1c126cb38a8aea2c4c504e90e2ba5440a4b68aeac6b3a4a3143f4f50b68f5504b132c2c67e9d21eaac8a68fd10e28cd797f32e30e036b19512be56461daf15965c5657f5bc02c93a30e4daa218959d5d4941364e9fa141494e91592ce61c61c9b5345f62c59416aae8c54642d4b38e90b50655e415aca8a35bd750732f23a417c65aceb2a8210a28226ccd12a2b262a9a0ee1ab1f43b9262a22e2ba98a0362a2498d3af2146629361021fa58c2ed7759ccb49561))) (br 102 (br 90 (pk 7 10 0x5c4b4959175504564a08475632c4494891113855d0ad2d25645651d16949423d4120459c5d48f1d211a2c51907b2b227c564b10aca222f5654f423288a4ab08204f507a89e4d83d5491635d45d4b0abe478278499360f929c3e48f21c7ab162c65cca39d20279e67a98a94857d3d0b4abe2beaea3a13d1c44383151d574caab22222ba58a5215d2b2c591d5050d) (br 60 (pk 8 13 0x21c10e88a5219560c67565057564a3851d59187595610c58b22e2385610b2ac2c3ace9e84d88884a96518ac3ac20aa5cca3888b0e94a9a2e24ecac826d8b2751d1950e14f4ac8b2aa2165276a89594750d0d2886aeeb08b88c5b2aa88a8aca151274a50bbac2595290910b8a226b4b2ac21e694a9a1bb18b5c55129a8ea4a07e2c6d78b08b793a2e56721a29aa48318a38bb2b4594a695227c5f0a38fa07e3950d08688e474475636bc2f93614d59c5349d2522e424a8ea1a5384589b1720f62745854d11158cad23d41) (pk 8 16 0x2521fa4a565129394628244c55341fc4f84e96117258c9b22c534306c597229a7481597f32e5bcdb82b85f2fe08e4999762c5c806d5129a749360be2ce3f8b3976658948949572c2595a116153460d8b23c2d2a698a1515bd1d4945340b292894ac213aa89590a95358b092a223e43f4b28f513b494b959c2e4548f923c494444a6b160f647a3a29a494c529c252ef96129a32c2f85e94e2e4214584cb1252e5671291673cca68b3ac21caae91e2ca534b09473a541))) (br 101 (pk 8 15 0x1412ce5944642f49d04ea825aaea2823c8a09d21753948c859c875445d4e93f40b396a2c575504f5053aea39eb38798bd04c93a74aa217aaea4a2d217a394929422b224a5785e96d2c6baace3a4444708b10b1624285591d24e8ae8b523d3d1690692b24244c9ca2ea5753d10924a132a09d213a424b104cab22b25e93d1621a15045dd253a48d0a72da6049e8b6aa22f2ac9090f34943a5411e451c588c491d11d19557d594f4928564e51d2a096a8681ece510d2f44245a81e4b53947aab221a0fe534c50f33d4b115d08d494434b54f42843f48693d01b564a396a4942d4bb947504e94a42c457ce90b550419462aa217a314749fa17a3a4564c55342be2be5e96a9e8b486c8c50b52f5670bd4f5255844942a2929d21ea3f4b10a09093a4424424c52c4a114109d4947e8e50bba4a424435411fc505471e4b9) (pk 8 16 0x129594b69250929d2284bd094a72071284b08abaa28684893907b03d93a538992841ec729391e4394b15342a25094d474749c211d44428c5aa4a2f4284e51ea3144f4e911118b142ba9571ea316728b79414945fc284a70a159d4d0acade183545251592cea68f20fa23a3d48d0a6a4a5082c8709425aa7a24a534e92740b528d2502f8bd1c25a9254f5610888521c2b088eaca05210a538a15342ca8e9790a7444b0814a9aac84749d18a189494b5111234544929420522a21366291a39e1c2a89252854d28c5943855d0c48a257c8e8bd2d53d0bd0bd2d454525125534e94344344953d0e12843d48d2e4d9)))) (br 121 (br 108 (pk 7 11 0x148f50be5fc7487a8f9282a3813ccd27a69c5656124c57cac93d17365c3f54776c2b2474ab0e15841727482ac3f51cb0936d98234cd0cd09359c51a3a1674752509311d0f5345590934941e466a8269cb90b91c22be66859ccd3f42be59cd599a92ac216128c312ac8aeaf25845f05e457565975bd770b3a3a08564541189282ac9510b3aba1d2a89592745342be314cd1892deb3a4ab08a381f82f946b39590c50a39161e4b3334494e92e53b) (br 116 (pk 7 12 0x5345351527a27a5a87c88a9c221c21d792d616aa0ab214133416a4e4e114918715a5a99a8a8b2a4abb8ac86689d32c2a2669c22d22d22ad5916a0ad614c68a316aa08a88b28b5504cb1828680d82955133525424504282c2aa22f2324b282d50d0b533559272525151652d292851d0d5353b) (br 105 (pk 7 11 0x10d11e0b91a2b38b108b3353b04f99abb8ed9971776fc2ea4f4fd0fd55c2b4911dc2bc564b3a76479260e119a4f4ad08e8f505f3357715e6580cd5912915e4a89d8af2c465c872842becb91e3f82343c85d56733419ac390e1674a4776cc13cc997f2ce5787a9155dc5841dc7aa529da8e2b259c2f88f1671cc4061195615959c530fd0fe4a4b49470f522aac8334570cd66d67068ace2fa760fe33665c5f5dd6f) (br 104 (br 183 (pk 6 9 0xc895914717c5649e91d5fc1ea668bc8f528ca38a085ab121fab0847b8651d6703c946324504b51413d5594ec51cac81f94618333451ca317c05717d5965d77) (pk 8 14 0x6c2b23350d13c2c413ccd5dc07c8715606e06e559061291660f28699a5fc244cb827afeac8bfa7a2d49b02f45b1562767e90d28c4345849490d59c4753d2d41565985aa1a06e2ad673345f13b1fa1974ecb50cd19759ca923c74c4785f03f0bebb84797f16a4d85459105f2ee3324a486a76b385a85aa1aac84a53b05f434a30a893618923d5f0cd08f2d5674f59715c6440ae5999a2c418abbab22d228c5b4b55046249d8c4ab2a88ac89499aa6816ab494d4a4f50cd13b5443d54d3f42fe59d6d15d17f5a5590f50ab2d5814f5470fd1472b25a52917228e17d0d02b87e0de8680dc3399a1bc439660911cc7e8868f52d404622ccd15c8f0558ae21a668bed98928234ce98d08d334f54a44e47e85995f494b91292822823c8a9182212504b50cd5650d5dd83)) (pk 8 12 0x1471e413a2283aa822f47aab20854348a83fa9a05922a294af284b107f15e9e81a47c94d14d4747914d16f4744a95e0a123abb83ca762cc1bc9b28c132509626284244aa8215eb484a9525347a85dd572a22ae15d4d4542cc4382cc8b151264a33f4c90b311e29a3e8bb8b118a4755d0b4a1a2ae8ea1215e474a6a8211606e4541fc51a3a8484d8a692aa09561462145049529a454c933447427a479360fd26cc905bc8f09b5849ca2a2ce5251d314b5))))) (br 101 (br 116 (pk 7 12 0x1360e522abc94110b5ac13cbc94126d590870870b2bb6a0a1a10e8a8c0a4a8484c94112929210d4a4b518d1faa099a22a7085a50d1392928aa1227221ab48c09752d26685daae92aee08b2fe9494910b5844a5770b7aca0fea685d969355250171b2252b98a6ac2a084c8459fa4549e89e8b79891fcd38b2aae928d88b78d931292a825c8b08c6a2a2de7e87eaf2504e10bd2de3123851509cabe5a52542563) (br 108 (pk 7 9 0x3850d29a0d53d44e87c8f53148699a23a43413ca14f45045050904cab2504e103e9aa23a7c8a087e915282559c266aee10b59c454e10bb23a1f22ce6a9c20fe5c859ce15853d02f9aa102354b09413e40fc6a94107f2ace133563) (br 114 (pk 8 17 0x282594a68a695d38416ab28b4aba8496304cb0216659d775d42c6ef83b95d2eabb85dddf346ab9a71a723c42d6718d2eacb8a6a8eac8928a0ac62ca575751152ba22ab59755656f0af12224a7e8b3aae16632eb19770853025b4165631412ba69d7759c848fe2d22baabab25c83d9751772ea2cea695e1295dc1ed5913270850a12868b29410d11392eaa0ab20b1ab23555d08a8995650d115272b694109b53428ebb8a0ac67e9c22165dc505630e1aba2deb686aa1aaca123c80ddbb06a86e5257f2d65d4a682488f11a6284788d2ec5045dcb1a4a5acb38b594129a3150b07551c911772ea21a2ee58cbaa525256b0cbb1a1111f5775042825a5630c6aba50577494495091fc2322795129a13623cbb08d125212b18bfaee4347f0d151d573345b42d4b5ab21473845bd6d0aead22d5592bc5b4ac8a121a4d84959715929ab386c47f1fa2d5a715d3025656f58d3d) (br 112 (pk 8 16 0x7b214114a50a55040ea4e8a543458d4d0d32ba2641fcaf16d51c7c977454272949ea1fa5dcc69091472bd1d0f52ec28e64caf0af15d355093022522baa087ea9ab18b4858488ad2868b495d272504fd22abb8f22522c2a0886a9a07b63409d1e57755c7ca2a0b593957451d4d5a4574a3aae6a84e9eaac87e81f46f2ec3d4628fe2842ec8f03aa1a3f45285283b93a3f48e88e9728a8f521c0771bc508a68f523ab49764d8b790d08f51c434424c51ea3f8a691d5a426c5c89d09b1728688f141284fd2bcb10655615a4434d515d4441aa86aae21a1aaae9510d5504fd1574545a42c5292823554d15f11503722a3f88a90ebb88e8d50fd4556315e6983085356951c2148a94e28223c3e90d22a3f82bcbb8fe629566688e8209615a42c4fd055ade2de8683547923c5095e21a2849b0fd1ad23a354b315d284534aeace2ceb096958d3d) (pk 7 11 0x2ca2ba858f92822822525389f5dc51caf0bbb6a2bc4e87e92e2eea3829859aeeb784e9590dc8b234ebbace16f5dcb305b23cb921c2d6948af0cb91e2165c87cadeb1a7a16957413c7e93a11e26c5789e92228e324fd13a5881163eac6292bb95d09116f3f5410b19775a426cbbaae92909334d5))))) (br 116 (pk 7 10 0x434d51475341aa58a4a0f945458d3d07eac62ca9d9162a24c85a50d5043f4504b110d0552c53b494b903eb162d255d630bb4ec525770ad28e5a82b5690ad3f408165d636342b47eaee51d4106a8aa2ca9da4a6685047507f5349e8b1866a1a4f4d506689563458cb08b09625dcfd28e8a88a85858915a51d3d2d4e1) (br 108 (pk 6 9 0x1660fe282ac9723e42826a8355413f48a90d1151ca3554d049a2a0a13550d0a15355938416a16a539c20ba8e8f509109314e0d5284b5384384b90b93d58b0b09c2292cb83b8b79661c2b0bae0f25356758d3d) (br 122 (br 158 (pk 7 14 0x30e1f96f01fb2eb182aad61876d58b0c11aaa48c59632fe35462c5a853b1ab5ab22ca2d2598a11253554d1631fa29ab48b559c3442d6c68d5534355491395644e4a4859d8d564b520419757d250bb344970bd1672d26aaba07335547) (br 102 (pk 7 13 0x8c8aea4a53494855c48a4a6a851d573e43e5410635253542bcacade15a11e5a89294d3452915d17158cb596f5041aaa0aee2f84e851d674a423cb929c564a685acc5a161fd291aa1a2408ad1191aaae9470a69fa51d4108c94121c3f47f5dcb3) (pk 8 15 0xc3aae5fc6645352908f564c0ace10b282d38505bb65c5355905d4fd505670458fa5742b44b95d2ec5a4574fd24cd502f90a282b39720d55642ea7e8c8abaa0adeb18495692ba252b294d15d50431ab28bc96f57451d4d5653b1692525bc504284d52522e451c53829d291fcb35d414177cd50a39fa5ad2959d7702983642c17cbb0b51fa4995e163163535670970de598cb85e8a6a163e5670fd0b39faa094d0b9494b31fc61ccb9591592ba2d45756959c931590fd4a44e94ec58e196b2ae5343f45e8e507297a1fa5ab6aba8344e516a275590b325c5d4a6a8e1223f43f8ac815ace09d59d0b23c31a5a55929a1c2ae94ec584785d55d3f459d255bc494b38a087eaee2eeb3aba11aa38ae9772ceab85753917755d592e487))) (br 114 (pk 8 16 0x354c0b660e61664384394d24d8b0a0aba282a6ac60be34424c950948fe59894a8ebb82f86a9392d44e54113253421d0d06f10e2544e54109d264b307d21a534d156417c1cd8b18b15d58c05c5096a6a8f94f4354868ad0a08fe036439665888685592a0ee3547ca7a03f8c614c5a92a21a438479a2ac86a90d2c4af1b11fa55c1aa2ca7a1fa5a4495570850928b22deaea82b381655f4f563129042a72282baad234658d575642444a817d694e4384fd12955d771250a1264599625c824ce10f2122264b10499aa14117c7916f21c2bcb12845bcd103f8a232e55cb78be5c85c83f94165c06d6f14d51cb304f0535bc09d0d15d2825bc5f1a20fe5bc55d472cc24414d572e5594ec1245680dc9296324cb78a697651c8f14708f15c58966222494a68b78ad10e51cb316302b51c8f24470cb48434b350414d4d111162928fe1761fc18c51cb321c1aa92ac64ec1f57755ccd) (br 158 (pk 6 10 0x3f8584651422f51514d27216243450a2ac682789c89d0ea254b13f4334c2ad20b222cb196f17630e166b4aba0e6a39aa15e0ca6dccbb1628429c4a4a12c458d1d0bb28e0ae51ca1354b5) (pk 8 14 0x6142eeae8bbac29c82b853b0a1425a8ca92a9484a9511871cf2c2c5ade51c32a02eb4b16b6a8214151c51c498ab9722cd5d09da8e4a9aa14e3440d25392a252a38d55341a4ca94d1895446554106901a9696554125415c498bb3550d1772c22cc4e4214d5191584bb9fa0fe0fe4ab1a1614e4b545410a28894a9a474282aea1a0fd13c0fa2b9472ccd50509195349ca2a0ee3548a96a5882f84797951c17c06cb55bc5c8a3966166a683f8bd1aa07d104ae8a39425aa2a1692142e4d522a86ab22824342551d22a14123d4d047a9216a9484782f9761675047f28ea68a09293f416a1aa3a2823250d2b410a255410591692552918b05690aa08b15340b22d2a6b168e8a885aac28a80a9511955048ea1a5388e87e94d0fd29a8e8a68b7ac251d412545bca39aa2323f5152cccd)))))))))

set_option maxHeartbeats 0 in
private theorem part4 : ClosedState 279 (0x20000000000a0000300000010000000080000000000000000, 0x2042002002080082082002002000000000000000) :=
  br 119 (br 101 (pk 7 11 0x161474f10f523a8488881cd5113f2a278a3a15a5049f8b0a9692825d4b0e3544f53ac3d49891f098a6a5056313146c4248ea7e0f115d252d46745093116a29a6a8609313b453d2548415a4589710923e6f8759472d412e2c25aa3a6a82d4eb057474474e3495690b528e0da789770b19e24fcbb92e1e25f88f93129a2362d5770733ac3acf124aa587b84da7e13a28492aeeb98295090c294abc96b0973545dd2508e9aa494b55a545) (br 99 (pk 8 14 0x15210a5289d0ed1ea608568a113226288860a423982fc9d0a12a412a274a8abe51d1d1450fd4747a9a21753f5410a5a6a474a296a182848789690951bc474a89091094855f04c8b53f490a96399d61323a450874874aee4b8668a79fa30a6f8992944743351b11d5454d07892e29a5455f066a42a59d62126088491f1a725c294a28cd5dc2ca8d84bac614a4dd515342fc0a54b4c43d4849822588f9310f53042645a9d64dc7701d0d647c50835aa20d11ac514a89d24b8890e94c4b916319a3849886687e8b546d452120c22245a90928e8ead22ea5445056314153c182a58a0aa228474a6a4c45a51d4449b) (br 113 (pk 6 9 0x529310d63260422f8a514b4c48b0330d622ceb11d2621692c68e823a4a2820615a5255dceb137514bf0f10b2a964952128a28a47461d255a46f8b48bf22ca7) (br 83 (pk 6 11 0x14d28a28ac584e84e94a7d84fccd04337cbf1632521948e879d452361fa4e99329410cc10c9b0e5f8928fd28a30e5fa7e458f38c397e4c42fcc394b4fc73) (pk 8 17 0x1c42184b93a1da50825c532e4284c103ec6b296a39d628e57c08d731cc30475875975182182b295104328ab4b162d28d8ba840a4a28a8e89a982b98c5862d2552d3f08da7eaf94f02193f475870971f628ab9b4e2d25ccc38a8817db75a4fb296a393624a1824956907ea6a0762c2c38df04e8764ba4aa583c5255043c48ea9210224a4e8c11fa37c2be7892ea885a478a3a3d23c5254fc58c9fa8a0c212e2dac3852d2928a9fa4a17a27e8e8a8a6a5150909aabe6f8e62c653c7e8eb1ab5cc474b194f0b1a3a4c56911d2a20f14753f06b282b19d6c38669094dc8b11d08ea4ab188e81494b25c6fa9e23a42406e928c39f64244599a37d690a4a3a5442044b8df30ea58184f10433564e84b8aeb18b48548c11253357713a23a494f14fceb16329e5cc4949f89292ebb8494974dd4526cbf))))) (br 77 (br 99 (br 167 (pk 7 11 0x9eb18154519bac38519111451875454113528a03e0fa4c587544f125c3f425cd5a8a092a88a093528a23aa89e2374bf0c11ba1824c4ed13116d454e10c13c4284334e11da1a278aeea58b186690921a768a29091652c2a8963384514a693521a78a6e0d51d2608dd1213020fabaa9a2ea8a8ba9155442a28a88aa9ac38359154dc52c15ccd5dd5f) (br 155 (pk 7 9 0x3eac652451499145344166668375515145d49a9450dd545093b45445a8d105d4245448a8d157cf50d12421a25150919a434f111b11b16a455690991b31da2d51b51403ea08c0a6a09ea2ac60ed46c8a9111321a251aa20a34d428d45424e1) (br 95 (pk 7 14 0xb321a2ca0e29a9453ac788c28fd0b94d45a4a8935514e90fd22a5148885e9d2354504a29ba4c82cc86a8a28a1152156914923a455113ac474869e2688a4866a825146ac3f4868cd504a28b90a09125156958c474a28608b613a4d45a51d0892e4a28d6a588a84e8894745944490d3345cabe08629a899455ccdf0cd23a1664c55115151425c989727686e8ed01d4d414213a359be1ba4c8d55442e4b497351509) (br 143 (pk 7 10 0x11b11d61cb086088a94961d6d16d5a451452c72d875b473406c84b5e11d5f44556d61d6951c51c5949a8f12d2c3ae638e13a1be608309c761d4b5bc5341a2b48e10ed5b54b11d2da4c4a6b0eb184854909ab02a68d121221229ab4a82342454a08b4a920cd6ad4d61d5f) (pk 8 16 0x2951d11d3c41ba358f14d42a2db8b48b0aa25358716c36e358b49755045a5491630c08d6dbaa2af89096928ab98c388e818a22b188a824a224e8109820ed08c604df1a2a8a961ba52c3ac5c8a8a22b08a290d07583e384b51511c2848d15a45857351c29222a4357505d1da518b92221da60ada121175454d10293b48daa223621a68ad21823841aa68aa2b088883c89d11d544d10258ea334b51dad7846d410a32363045c9dab985156107e86e16a74ad21ba0d11aceb16a24276a965cc970bc33a3a4c0931544374b4a922a2cd8c3807cdd7dc514585516bc2d4708e95a54701b83e2ca4d4a884ca9ac3ac61ea02489e454b53ac6e83a890aa276819d2a4868b54745c9451acdf52c29a6f94528e5dc4c46fa96b9876810a9a212a082cc551096155129236e58c07d41296524a8b5e2a2504a496f01f58c07c8a810966c3c1e0ed6bc3b0669d203e708669da68d770a89827897357c77))))) (br 111 (br 163 (pk 7 13 0xa28ba94d14543477d1d08aa9a152545456442f246d1d614355495a40520526a98554454545075aa29aac22f22125d50d1f62ea2125d5691f6cf8868c10dd4245451d1412f2434d3aeaa5886a7e61d6d1692827dc29c28286ac2cf853b0e0b53ac9f8b691d1e35149a97527e868ba942a5ade26a2deb09491155344742c56f5a43128ea422dea2ae600f9bac3861d513ed4f) (br 83 (pk 7 11 0x28ab9809d4d1f737460a9604e7d88f8fb64c66c62c5c81ba1a0d6434b5146a5a7e16a3f428d512c63129f89a93f2a233aa49132c6b78295210172925aa36c38b498711b1695257305d58b2ca236a89ba3049f88e88b05f5d4a88949821629f88ea36b4a9653d97) (pk 8 17 0xeb1356bc5a86bd454fc2e47e8889d6a581ad455cc514514284fd52d4f0432a25241615a45caa2b18535292929f82d47e828d611755b4eb52c1acd7aa22f25c4a496d4fc58494811c433f452cb5172b1b4e2423e413a358a13ac33a4e9210bf3f45c8a32d2a88b190d212a08c08434bf5b46259d2e69f8605210bf47474a922da2c2594b4a928fade23a092a0821a7e52417ca491f2d42be8ea428d87dc5a8a369d4f61c484b48a4a8a23628261c46d735953f145135434474c59f61d6888ef91b3161d67d8909454356514523a5244fc2a4c16c4474948bca1aba98914523a8dad2a58c386aad246c5f46a8b4a36a5aa21295244848e925292504a88759694fd8b044a3a454474b51652a25252146d5f0608a29d6182086d091d292b68609453425246c51d5a54b12116552d4f47d97))) (br 95 (pk 8 13 0x53c355631515bc35425cb90b95b453d511510cd504948c3a9a2e5630551492a28e913172b79da0b958ca79d20a958ca88cd29e6e83354d0cd4943ecfd0fd21a688a088a90d344849ba28214d5dd2526274ad203752c07c10cdd4dc3e459842a620ed2347e969374334529313c44d4e95bc3c4bba7e1ab24a5b4354b93b406c7694f37422c769252ee5a4e925d450cd21214d58c495693c45d54516118b1669a93109d1da4955108d1514d4285251faa09490379291254454b111524a2837ad2bbade282424504b4a4a23a1e292aee9f87056526a135704175512da5852509d454262a888a9255b4b08b68a69fa9491a0bca4a7887e8c8abe4c5292c2525690788b693a3345b4fd52c57d513ed8705706141cb4977078a821e2a8b0e1090d6468bbad21a24a51152c30ea88309e20ae4d5090894555f25ceb) (pk 8 13 0x3f40ac8a90215c7d85185725c57c9f84c8f2036428a30de10a4b8026b78de282af80d92e94a0e1654fc5d4b494929a2823b55108e83e9fabe03706c2a2fbabe4b97616f3ac5bcc11090b53a44248a9d65a4a28a29e24b860807ceb2742969896a00f9d64e8b79460409d6a5875ac64b86a96a2b8544ed0ed2d54703859f52caf96914d58c5249a9155bd1f13f07686e4b8848ed03eb7e2d4eb1bf3755f2ed0732c3747093729a29ac39510788b094f424a8898a422623e4a788d10d1dcb50891f2a29da13f5143450d10d2ec608a293a6e85185da8a26a2e652d45274e132ca7)))) (br 175 (br 99 (pk 8 17 0x52c5e5752a21513046e9151795dd1d1ea13517d545150a8a2a7a85f8ed3347108a97e29a3748a99a22a7a95214a45416553d151156141dc528d1535510d15a4e11492820fa70cc08a51a2a882ca7e97519aa081acfd524595510df1d29a8a884e8a904b3b4688d6152b48a147461c1554d1322a268a2a2824d5092fc4541bef3aca6147043456916930e90a9a2d2a0ace1a2026a69352125040b6a09492c2382d1b0e59d1f3ac45484842551282b384b8e953c294b90a50d11328a84dc554d44547103b1ba1328a952718a89150ed3345c8b39692925351d01a8b9454b1a9e0a95049aa125f87681d8cd07d474a79ba1c41c4d51d23b9760851c4534334baa422a28a9d60965245955147435e259ea22a2a28e8f54d429a8a9c20a933460423a769527a88a95138477074a822422a28a9d6282524a88e93845ad1d5a45246e93522a5445451d19a2a270a221fa5c83d5755ccb3) (br 101 (pk 7 12 0x388f11414244a47885d54126a8483c44b16f425510711515947a81aaea1070d5356ac26ac09411350f113a8eaa24681c660a6a889d62121c637c608b08b29c2848429e28e83c51d35437c0e2309822ea78a1a23a3c5255a452ca09491610b48e2a494f4741c4f50df4343c5250748ae47c1f50716f37d352d437c594a69513ac29a6a8f153d21) (br 111 (pk 7 10 0xfd0a615a4fc770528867d87d93f03f4474fd671ac2246dca11160d6b39973ac6cc454929161dca7821b2e4f8908fd06b24253d6709f65c1aceb25c474a788a9d62d208e75b2e71866845a820925e4b0aa24fca48a68718e95941cca6a6a29a8a9d61124a4459fa19a2a2505091c628213a5855127e7594f59cbf) (br 113 (pk 6 11 0x70ad258c13ee38bb504454b1aa20e61d62a4609660775a4a0976bb8a68c0aa2b38184b6963494458fb1720e207161d2547461ca0a261754d4b780d6b2a3a2da8ab0e29a505673acbf) (pk 8 17 0x4d48a9511415a45044756901b4456101ad6f06b4fd0714d43c61c4457514d58c974a421e949f61f6316a69491094fc22aa894d1d2036508fb61c10cd196101330e1695056f2c6bba3e2c23c43c54d2824fd670b522a0811acad0812848b14114147cb08239492824fc2049fa3a3d5292ccaf12526a2e43e4d112108946cdd090a3a5981d8b322a65ceb01f1c2504a88e387dace75a1e28209d6fcdd17522a2825a9a22de252df966839761a207e6691315127e5c822d4d1723ecf10468b958c2ecb1a9e7485d94f19a6e8928fb11d3f4434d10cd0b3344849ba176172b19d2b488e8b4a9a2fa5b4a6b4a2c2ba82dafe9134a4424a8ac2b28275cb1913c4a6a6a2a28a8615492c2504604b48cd19162c78961534ba84443051d4a4b087699ab28248baa825950926a455770372126acb18d5b4626a212a8868a921094d4b2a82b78a696d11d346c29752ca9fa0e22a534545410f14fd673acbf))))) (br 203 (br 93 (pk 7 13 0xdd2bc7b9af5ac79c474f712eb983ac214e11ba3a40a51b2e65789759c514594e126a28abb83848dae6236c3ad6a482bc970598eb24a579f60fb2bd871b71452bc1ba57966212b485a47d4c41f6dbb5e2da2d298b0eb5937544514c59870a49eeb986592e9f84684947eaa2c38374f71e24b89086ea1a3a44556507d1d271a6e33e544375210570891dcaf3ed4f) (br 113 (pk 7 11 0xba544a08fb2ee1654543ed0d12161c6bccb53c116b48b4996a589b828c5d1693dd4b14f092b7a0eeb4a96cf828d4b1255445d4b292548459492ad2c394e24228eb4859d9b1691673ac494a361c1c46e8519d67daa229e3ac1f62aa8a494a919b0552a27da6a2ea396a29511514848e890982594284594a33ac23aa88334a32a56952cdf) (br 117 (pk 7 14 0x15e32c1966f83b87d9661466595ea2825cb31963f432cf10a91fa3c54b0c3a3a1faa59314fc32d250cb01d92e578659be3ec1c2578df52c37d3f5141be9f8f1525690970f161c61cdf1f615e9f878a96a8859810d452bc23ea29be2625153f594196789470f14fc64c1ba659be1ba1162cc972bc0ad22caf0572ccfb51567) (br 101 (pk 7 14 0x11514110d5cc3e43b54952d4514f145172a5a4228a4348f94b042a8a6e8d55a408e388f120e08e5385e56935ea383886ead29f96b0711215f478b0e28223a7898753c2da9088ead2a5aa217729e1be5a8f152c53d5106e92e05eb99b70dd1be3c54b5153513522a54411c15eb2ae62126dca496552d4510d0ad23a15e6ea8a236212344224df515155a4e1) (pk 8 15 0x11315c084b9821a26238218f93ec1f6c993f1dc5cc11cfb27c10c624b2a96296a8816d5110d3f4424e15a42c47db260a95a4c115129e7c8495870a4b16b98ba8fd0fd62d4b4fca717317351c27c3ba960a74348f8fb326142a495105f2922920bebaad25454b71c61ca48a298104ea8ad08a2a9224a2bca4ad2a5b3e1ba59c5ad492a217329d3f0b91f628a8f86e93f29d4b62c17c47c9715161c2844368f824a1a0aeb29ba165434a752c37464c59cdd514515212a27da9e5182b89f8a495127e59ca79463b822c470e126ac38a29355cca71cc1dcdb8a28a2a6ea48515494fc5145053f54428a5685a8b9181514e152cb3))))) (br 35 (br 101 (pk 8 13 0x24a21a354b55a424aa6a2a1ba5cc4c54948444cb5837851b4e49470d3f11f3dcb1a8210d37d7311f22a495695143dc345470f714eb182fc8d5ac2348a89d0f52125192161c15e8983c9d62267a88d8d5425410849ea49423a3892528c1c45f8a7514f109f96b11b5951d0389baa286e8ad1092f28d8388a338d1514523a928389250f74248e9aab4aa22c2085595511512747a85a55102bad238d4d4540ae538b39772bc0de578569be1be53ad213a11523aa38a72bc2bc539beb9a8a708a68d58f5ade0a75dd7316f36eb5a8a2e228e41c518a0a8ab796b5443c43c5410f12d45054558d35) (br 95 (br 154 (pk 5 10 0x2923024748493102f5ad5129a21e07761d4d0f12123f54158c58d4f16314e3ed45) (br 126 (pk 7 11 0xb18a08f1544a48d597709f5a54506f0f13b4928369be3987887894e2265b5870a75ac29a8e8758bc875a4ab4a8a19a24a75a82b387ad692a2504538a6b0eb191628224a9485dd453a4434dd1aa382514ed2cc2bc1b51ac47cad514a89d61aa5996b2075dcfb04b9e23ed4f) (pk 8 13 0x49442419a54ad2b68c090f1815a42348e8eb2e65d45d48a8584a921a38d6958d6d53421eb18a691d24ab48534eb054a9ab4ada9f85a4a9524a788a88aa1a33415a3b9d60ee29cdd07738c22cd509f9be3443ad250eb42453875aeeb486f484ace1f2a7846aee7da8a10a1c68a84c8dd4c459c9885048d37c7482a5ef1a278847478ace718548972cc0f23447c8b359ca79f6a286885bd8711d59cdf08d3a40e66a8d13c414eb188eace71ad234e1c6584494f161c474605651113228a9251150b3494c0a0eb782b545079145344dd11d5842042b54542442441d614940e2a28d68d1494f159c5a44956f084ad221278ace24a152494f161d3f3ad51))) (br 113 (pk 8 14 0x3894f54453c7da6a29e9888d868a8a29e8a9c22d653ca09ea15a2ce33459ceb5443aca926a6f84489b8b6acea28135675344dd5143c5b4768b487baca6686096944c8e8a691d4947a8a39771773ed4503299a0fb2d2b2a3a16b374484cd0f591a8e86fa26a285351d49421e6e9eaa88334a30469a215128ca9116a28374a95a4e11131f643d3529c4dc6894111d19a7d822ca307326406c9a982538b6898a822eaa28b1a6a0da2f23ed311673d55143cb31872d653c29d470f519a9b80dcdf0df1624487728c3666f8d62cc9f) (br 89 (pk 7 12 0xa094710959c2d49aac211625c28c6f5140eea387ab0e3847ea520974a458c06c5a5472925456f01b0fd5a4a89af4fc398de838549350408eea8858c815349f837a8a2d25342353f28a94a1e0408aea29473ec5243d54d10d5b40364093754428d3505ac8d28c5ad355145053f04aa3a0da9a8f51073341028e96a081544a6a2a22a3d45a8519322b466a8a70837515115544515353a4f7) (pk 8 14 0x24a4342d25085692ea289a8da1692352105112e23e569fa1523844fc504973f4d10f93ec0d4b487094244c02ea39f64f836866a8a0ae54951145384154fd07da8a9a83692129e514514cd3e405ca893530443461d2516951461cfd4fca70c3aa20d6709351fa1c20869a8fd0711fa9f94e398548fd115384a884e82689d47c162274dd1f27d95a1fa28a7d856aa20b27091228a544a793f23e28a54447d6f15153cb393f3747707e8a3aa26682f9c228a5450905b53ca114129a2742d2a487ea9a8e87b8b39faa28b292528aa882bd454d417ce121253c62d3f29ca31492824fc3ed4714127e2d2a38970371beb38b08f125247c22a0fb8e2a2534366569e25856761c61c9f81bace8786e9251253f43f54129a152a89f60d618728e789fa3ec5444941d4a89e2585670775bc9f9472b421ea29292848b2bc1be3b8fb05f0a2a8e7d838a3e6888f95a11f2bca128ceb))))) (br 217 (br 101 (pk 8 11 0x131454172a594f4843aca088aa8e1d6a59495a4296d08a5b6e1aa28e6f8b49d65784b8a4ae61a237d4b3dc17eb38dba96b1a8a089a2a4c5691611c624a789d629e5ac6ac8d9255045046f96b24ab48f151442438d310f522a7585797d16b1af51c3c46e8a71beb3ad2a28e2a8853d630ed1e237d4b0a0ac611a3c54b3ac504b9884a9612e52c5b5a758c1ddb702f91f25ca5857ae6d588f8df1e25ca8a9a875836a2a5442bc29c5dcaf1bea58538df5cd4510711b053a8a869152bc454df5a4e1) (br 93 (br 167 (pk 6 9 0x2d426a7898e18e7e82a8a91faba81dd1322245431c2ce639ba29cfd5445dccf8748709720d6d598e0be6bcf714125d452422ce2da7b9510af484fb) (br 159 (pk 5 9 0xeb53417e4684a4a928a75ada2622da1da3c5675143a5691873ac7baa21093dce1) (br 185 (pk 5 10 0x17514129208d215455b453418e6a8639d2a2a6a2822d2a48688b30ee2bc6390f14e1ab26567514e1) (pk 8 14 0x3f4372d20a95dcaf0610a9504424771725a4c71350b969cbb85f0ed29a8392e06b41c484f718e0b9184839fa385af0929095b4709351e21916bcfd1351612da8885f5694542bd2554445470870ac221ab6931535870fb24a2f2454e111524ac384558758c2a4354fd1c21075b46bcfd16117292ac6a08909310a55b44843746698e2e565071354354909fa30e2345b4b90e15a4384dd2128a858c810eb42525544234548fd05397938423450429d79385b51794c50f03ecfd3ac0e2da9ba06a2e47d9513a46a8264fb21e7095e1523f41fa37b5e1668798e0ed234504dd0ed5b43c4a0878af23b4fd25d4559c61c6bc83969584b385a4c71f643c3ddaf059915262b696161c38498acea8864dc714e1f667c545af3dc374374af22a6bc6386e8ccb6a8797d1514c5675156b0c70f76bc46d8716941d49)))) (br 89 (br 125 (pk 5 7 0x25243c2a287ace51c38c3ad0f14e458a28e912122cf702b28a28a748259c202b15c12d673acaf) (pk 8 16 0x2ca6141bd6b175534504cd06f51443c5ac84884a8228287aa252c212548ee2e4f510928a2129a8425c12d6a88fd172768768b1a6a19a514b19fa748a694928a5441754b0b5444748e080f9513b45c9327082a44b9fa13f44c6f145264514d12121293342828498e19aa28355c13f4ed14d0c75444d5311250353f49aa8a7497e1692045452526a24a3f461c87a9a1af5044c58721e9f84ba962d2a3a522d238657857a9628e58ca585fad24b8a893543d451450774848f83ba2214d5a41eaa8a8212ea2ace1613740de8aad2a38c384496d444b4a96639d611601f2a4495513ac9a94508b29c59c3988b2ea152a08b1a8a4d422c7a87a98203e116b39d65d55143c5a407c504bf0b1896878a2a6e5485f91521e4dd35111099454e131ce302b10922ab48b695131c908b4a8a1157b53503338c544e911511511674807cc728a2d49906d16a514ad384f7)) (br 113 (pk 8 14 0x2c2548b68454a959d4d26e0994549296b1110994556726ea894929e15a21ea88f11512a417d372eea28515374d4264a786f9f62fc17eb4a6e1165dd0f27c19a6f83a9250cd28a989131ea2ce8795221e9a8879c212537c59cfb16728a5f82f94506d4d53705f43c8b04dccd05b43ca91374d4544a2854ad2708e6538a2868a2a1be888988f522a28a37c7697e14a455372a4504788b197e2a258d374d42925a4a29154dc379c22d24dc878528eb444154889151154dc28ab1898aa287a6a10f3b443c992a421a45499384731630991e2222b1aa20cd544baa822d2a294901f01761d470f1222a78544550ed055504a7ac69a851c7701f53ce116cc7) (br 99 (pk 7 14 0x2f4848a97511f35eb288aaa20aa3b86f93522a1fa455652a2889611215a44d4a295114b5b422a515af5a54709a95a1fa908594a6b0e8f8989350fd504a8a22b18788b69852ca3d5411152daa389088aad2a683c613515671c10ed16aa5850817a963b8bf1af14d61c454bf59c73) (br 117 (pk 8 13 0x1ac770851812da24ab0b0e2c26f84449d2524b8f490f07e8c24249716161c730fd05d534c08c11be2523c49712914d3c4b0b0e021a5226a7896161c8b58c1fa948929633c4a2a7e2a215149443d4d3c450444551584424689810575a4424fb0990713c5511690399529291f3f54559cbf0b4a8e11f51c9fb0e0b528a3c56725c5145941c45eaa2929151410433c4b4894a227e83ba6a5f8b48a398754451478a6a20e70a962c20ee4a57707086f9253f5450e15341faa2aa2b39f617e1429f828a359f61dc3c4bf59c1dd4722caf) (pk 8 14 0x5cc52d4f13f1dc22a44cb5a9e4f85cd130a91fa668c596126a708c096914b484a8815cb934628a58ca7a967e8d19093843f44e887a8a0ae86a6a528a296329e7c89295126a608928198c5a967e9454fca704b93e5cc3b8908fd04343ca71cc1b4036b3a8a43c0beb68cd2a43e461d6921ea88b1886a8a44c44d4d06b45453c973f42e41ad454d42cea884ba6a2a22e50f09fa267e9da0cd514928a90579a23345c9fa2129a9e224a51459c2e54f3f4515353a41747c9313ecbf))))))) (br 101 (pk 8 13 0x21a5a892a2a14766c09c3dd1f22a4954b17e1ba525735141be8e87ba8a30e7596329e908514f703f28e6f8a39d6b482eeb7a8a16f2354729a28a3744c45dd453b4788849be1454c4599d6a58a585e498a96a2a9e30e1bea583c54d3ac37c1db03a96a2ac69a84c5c729e02db5e7b86fa8ea282349d0e95847acf109d0f53c4b0a0e166a39d62fa1d637d4b4840aab7838ac635e5bc9f838a967b846a0e1e235437d4551d695445845954129e4d451c46d4d29e8a8759152c22e48daa228e15e1476aca752c5dd735144540f2454af51c455075a4e1) (br 245 (br 117 (pk 7 12 0xe91514c426a5fac62ca494a6a7e23e1dc509462da504a896915143c26a1fa921da494495511c22c69aac22c64fc708b19fa9496626258c9f8a310f25259a0e0e91dc5042825fb0e1152fd692cc2da88a9663852d2914b2225a4c71353ed47) (br 111 (pk 7 16 0x242a38548cd53414a46a8a18253535145384534b496b3f41f47daa22a28989aac6296a793f05388657814a2190929e4fca727c124878e19fa27ed394f2fc29e71c53cf735e3b8535c729e2e65bc61d4f3dc5f13509ab0e2fa3e28a1baa5867d4b1c2a687daa2296a794e4fca3) (pk 8 12 0x54ac20a32a49aa1a2c64d5370fb2a22d69aa8a29626a9b8b914511d2d49909bb3e22ab793f28ce108a9c24d4e90548ee0e95a4e11662c62d2a894d2922a2a7b0e28a43426aa089aa8ab18484e91894354f4dc514434d51311e2548a2915385730a4b3e131545871352da5449081d95ea79f65d83dca780fb5e2e40926e88e94f29a709421ba4d51f1dc534a785cc851f45c84549d3a4bb0e11da47c0fc8fae60fd374344f70f72a22bce11c1182544ed52c1da3ba1e04a54414d451352a2848a494528e89a6e5998e28a3c429a51431c57a9e6e9fa1ba988a494f3ec27c638a79fa28a9a9d20bb3f42ec44c8e9fa514ed13128a748749f61ba1d29b9072bc077264ed1313a4c72cc28a8781f93f3f44346093f2627886694f1354dce922cbf))) (br 117 (pk 8 16 0x1091411462825a4bf0bf0dd2ed0f54428c5fa920ba604544a08ed62c1cca123e2123b5310f12c2578a3166a585a56105fbd22625a4e5bee17ed1aa237a1fab68b6ac21465b51f0c08b69423ec8f97ed18cf85fada19d605617dc594b0b5ea5b0e28a2d2a48212b49490fd0fd5156d14162cbf0a1166086a29291e262caf52d771692523c42fdaf14d2da524c59455dc2929484946f2740d692892a9a78a0e9f89297721e3ee47d870b08a5a52c39662ed630b4a9204b2fc2fa3e8f12823b8a0a2230eb4aa2212a28d78d7a2228237d691421bf44437ca12625f86f85aa6212a3e8a11dc2843b96947c1dcb352cc7) (br 111 (pk 6 13 0xf710caf0a28fd1825a54b1f630e8794e16f61ca797e18729c7ba7e13e1bc282a897e30e878e631c3ecc38cfa9e5bc28a548fb9fa4d51f18714b53ca70a74fca3) (pk 8 13 0x29a549612421f6a893715151428c28d454d416aa58a69354dc14aa288e96a4c8c388e9f64dca33842a28a87da6a74869ca714961c64cb28a4b0e9b8c3ad630ea88a2a9e13a61c41cd51453ec16c1c58708d4dc236469f6a8886853a364dc8a8f12a40b35151d05f1728d82e4e913717259a2a7085395129e3ec5941baa2ac69ba6a7b9760ea134514a694b0c153d0d135099212709422e44d43b824b5e8f805daf01753471cb7aa21513843b4b92129b8c88a89d25dd4f14d292226a880b59153c544b91513a4772ec0fca882a4775cc5840bd4502f226a8a1e0d53f41dc609513b42bca89c21a2384f752c03e454e122615e3dd452120d15bc848ed545372ccc715119a19a4241ac98aa26389a840aa2a289f85ac553345c839a9e08d2cd133f42a49a95110d3f4a788494514d5442653504ca8a7e9666e8524a79fa0d53447d9315443ec8fa6a7881c53116529218ea8a8a08b2a2a2a6a1765154f3a4bf))))))))))

set_option maxHeartbeats 0 in
private theorem part5 : ClosedState 279 (0x20000000000a0000300000010000000000080000000000000, 0x2042002002080082082002082000000000000000) :=
  br 123 (br 93 (pk 8 13 0x4d4d513537428a2f94d09f5dcfb0dd1f6a782f8dd0e35dc61d4d27e06ea089f89bb16a88a081b94161c9bac62a25143543a5454340ad150fb26e90a9e52843468822c4ba9e4fcc535428c4b8544519522f9ba848535450989f6a8969145141050a9ea29ba8483754516a8d82f8c5aa258c29a9ba9e8a9c20a78971126589a9153044549b91b08d18aa290a6e8bc90d18b21a6e8d114d0dd53c9b98a6a84553513722a629d228a1ba8496913746c1dd15384af) (br 101 (br 81 (pk 6 10 0x28a8e8f55242e6b697b5345156114702b2623d54d02f91aa285090923a4c55171c46c5856d11d5eca29350d528a3c4c514226a71aee2f62c22c290b0e212a088e9213c54f) (pk 8 16 0x43052b0eb994b1294c47a9450992823d484890a8a398a28b4a3a3d484884ac2cf86e9690f107914a34569544a693f0ef11b0e6d798f34ea58424f12c2534a5b0e212a0ac63aa4a47896114b424295451450ef425690612d250aee1092b4908b511d5842945aa8a1ea474f153c4548483688e9e24257b0f122a2c6086a5825a9e9a8c52d417ca4898a8e53d210b51be5ac3754f1151aab681dce91be374b5a6a0a51d4c55144c46154f13148428246a8aa8816a9486ea825ac8d083b6647cbb92e115234895a4af0652362128689a8f514a424a29ba34416a2d9c60ca29a344f11c6a788695e0c24d454811cc55a47329c2424b821ad211c3d45a5096bc5156b0730a594a988db8b4b5ea28989ea2f8989451ea1ea0ef5a5091cdc714d179292514a396b0f14fd1d1ea4259f1492a230ea694b0d51092a46cd5126a2f8971352d68f95e12e47c475311455345b51553c8b)) (pk 8 13 0xc58d115a2a25082d8f51452a2e58e10e11ba578ee0f53641b2158a293a7094e1c2584a4870a9a1cc2a2e385688a9421c2688be5782356d2921c2a687d96f0e14dd5162c62c971734fcdf28c1f63e8f51c21c216a46a9e06a2c28e830a6a06a709691cc6ac46ce12d226e2748d13113a7788e9be4f8688f529e0e211d2354f54429a53c53d512947aa6a1513ec73ca69410a288ebb93746c8a9c2519c61312b49f8568a11123ec719be14d22a2f93f1693167180aca553ca30b4a9651c10d511211521c2688c55344348914d19b5443ba2a0d51dc972bc8b))) (br 99 (br 81 (pk 8 14 0x52b0e42438484a6e152152528f51fa2d20963c9c23987e8454b33843643d4fd10714228228a769661ea514a7384385091cdc70a5a6a14138ca506c8f21871e56914b5144e9150e31428d9c21825148a91b11b59cf501d450a8a70935425770df04b3d40dd090a69ba3b46f95216b2823c4a51ea2a284a6a0d112c5dce31761c63985d942282282a88e7a12598a73858b0a912e3f43440569a9c65290907e9514545145ea127a84353716b2ce29498aa2212545151e916d4554b3854f06b0409aa7a8689e21320d641ca108a88a90a2946b3442f47e89929c264b3384af) (br 93 (pk 7 12 0x2fc224508ee1423447492e14d2cea086a9e21414d4e30b326a0faa89d214e22a4c91d1511a2a68598a88ee1fa2145aad2a085a551524e144c115544a292138c0fa748749423585297e0d91ba428d5145085284e91dc0fae58385cb2648894e1da1fa6e8e910914a7792ea781742d48a9d23587e84e9322d24297e15f3f41c55126a11228a509de4b82d48902f25c2fc991632822feaf90a5985042854f214504e91dceb) (br 89 (pk 8 18 0x38c4b0212d6608d90e92d43ad151130a73d47588e1da16a1ba8a9d638812cd11da58c454454f51d64755109907325c7486bd6314d2d658d512de7a8259d6a08a8a9222a1a28e80e9eaa59fa0c25043d4d905d04b26429a1790a7580251d1ea769520474d41aa4b8134ed2655142453412d4b10d23a6c8b514d454849c20e09aa3ac971412144244c88e0853741ba4545a9323044848a90a759520964243748a9d63881b43b54516a28a8a93216a749c23b8b78b69351fa25d45047534a494703444715158ce104744c1c223a129b85e4769fa2f29a811cd11daa88bca9a878425752deb994b0759822bc52c1cc57a3a12e75aa217952d751351bf5343b4474d11355ad5158d5f5fc57c534eb11d11d2146095207d44c528399d22822842d4c395125ceb3f45141f4434a52244a9c2b483ad3511d2a454452452cb1a82544eb3f42644a8b538511) (pk 7 11 0x268d11ba1151d46e8e92742144e91210a3d428a7ea82424a106f8fd0f52847d03e9411bea88609424481a95f0e12bebf860ad24a93e01a8ea06a5a9be1ba23a778074550fa224fd17412a3e8424752c41e4a50952d4710fd14a2f45a88e84e9fa5090a4b84089506f86f92a224ef25c730544f51e41f4514f514a08e748899be9a8749c226e226bb8eb0990f2708e60e2177264e103c8a29c23bc990ef3047329ce3)))) (br 111 (br 163 (br 75 (pk 6 8 0x1362e62e6bca3a42423623a65b668f82349b14611526d094dc1ac474cb59c514b48b516106b12926d6947ceb) (pk 8 14 0x1c22a4434a527e0c515ceb08b16914232c5a4514cb1c66e8848a918222c2d9f61968a9d64f847c15c39a3a145534b49153845a50967ce593f1612d25e418a1c8a2a127d8b48e304766c3154b0c512a7db8e1ba2545084a96a2f8a587ead240eb0a3e759462825cc252584c8ad2504659d605722c15c730dd06d4546a86a9161153847ea1a518a0870845a1ab4973296358659d22f8484430535148d86e88a94235815d692e62827591618781c30e75af651a3e27eb38e38d10cf88e056849169b95e1095047dc51438541356e383847367c4256f5a430453400c84ad211d5bd51182759f661c71c5a4e12122dea2ae60c13ec3ed6f0b9a3a26a455096ac294a6a962965cdb31150af236a288aa12cf8585b71415bc1522043c98a3f4528c13ec2540bcc514a2d457a967586e16f2e6ef8ef4fc4543228699d2f25cc5bc46d690fb545cb514374b080dd455a5094dc9b)) (br 179 (pk 6 11 0xb7a260e65f85456f0a91153840ee21aa23f48b0e61fa358514434fcaf0730e162ca302f88628a3f46a8c51ac226408a6a521b320439a8a2be8d8a694147ccb06b28c97) (br 155 (pk 8 14 0x52809d132fc2c67e9152a202f9fa4d59f16926ab789751452c25d51424af1131de2fc731690fd0fd6145bd151155a5511515242beb48deaf6a685f56921a3b49a85291517d24ab4aa22d2a0a121b22bc5a844d1514a3b806c7e9ba294fb06b14b2c62bcfd2a235ebd862c5f5bd6909516368468862963163322bd813b6e67d6925d4526c11205f1ac5aa2a16a529367085bc5bd1327ce31512f60d64d45d57b16f5444b9360ae5ec9a9512bc29a2f95114d18b5451538425cb0951424a3) (pk 8 13 0x3845f1d613f3acbf0bf18a284534dd08927e53411a2b94b27e869961525448a862a423ac8b2bc396cf8c0949282142a593f196758759c64f847d6315111558c50447d4b3ac0bc75a7ed3806cdd22a2d4908b69510dd524a09d62a2525690149d69fade4d8e38529c2424584718b2a5216d52ca09515bceb11d24a252b694d4fca311b2be182a593f05f1616bd510d508b57ca5b3e2d252ca893f33e8482742f0cb14615d4b3ac26ca594109b5342bd290cb15c398a094d46d631692925449fa260a891a8e909051936c58b297344c364a293f2a242452d9f0949451ad630a2ae68984e9d63b89f8534735ccef69c97)))) (br 119 (br 83 (pk 5 9 0x4bae62924c4a8b0e28a9f85dcf153cbb0e601761c182c3aee5a42d53f0172ece3) (pk 8 12 0x5485707a9521aa4fcb5182a386a93f0ae83821875aee30ea3821a0e4f89091d1aa35e73c475870b496161ceb16d4fc4854f51c8b14713128e528b115a28406aad2c3a8e30e22d3727ce30758d623a58ca79161d606e27e2b89f93a4da0e1a2515372fc24aa685aa822e6a294f092abe44eb9a7e13a14d53c4d50923a7888ea5213a2925a81aceb494e31dac38a8867c2d0fd26d45145384305094dcbb084a8205e2a2a0a9e2c69f8a6846d4d5157310908ead29488e91f1252d4d513f0a6a4ab49e22d28d8236d5a962c2b9892ad2a2aee18a2d40bc748e614f54490892ad223a9f9e206c88627e5aa3a15a7a9aa21227e5251d1ea8db0e24252c16a6a96158c3c4949d6838688b4a921b29f9511412a2848c3a622424944d47ea82524494645872bea89d62c61ab5cd7751470ca097709291d3c58753c53426d45135425372ec97)) (br 113 (pk 8 14 0xb7875a964fc4fcaf85daa2c385046cd451b3544e11ea44d37027aa214b1f6bba6a0cb26a8691d3845984686cc715140e29ba6a26a132a29c2484bb05b1134fc569351c25a826a2f8d11767082a95a4e853c9514f4d4c104eade43cc38c3a7e16a255692a21cf30ebb9373d4544262a89c2a79461cf52c11d3721e1314348e94d2d2514264254d928c43c0aca30a35149d0a32d4e11cca70759761cf52cb1a6a0d2af8b480be38a3a14a455312c644d510898e2afb0e0572956705d94a2263994e13551461d134dcbf) (br 95 (br 155 (pk 6 8 0x14a86868a120af5dd4514129a1365054510d53cdd15121209b375453b45ec5280dcfd18a27424a53c8d976274a5514e9) (br 83 (pk 5 7 0x4a89f9362945182f8730659464d9da1091cc4242654526c29e4d9fa6e81cc4c44489526cf109b3ecd9) (br 131 (pk 8 15 0x8a846a965a459492a7e1aa3c49f99608d06c9487ea7e3983984fcbd14a29a4a8fd0813646e8049da5482556f0ed5241ad5110924a9f9821d6056304494491b20567e91a262544a4afe282888a6860a4a1826c8fd4fc9d26c4a4408408849151fa3990a3044d41cca91fa252609da3a46a8d92cc3a4212308c522a0fd534a09494a426a889411364e9d609d4949a8c089b0e67e9e257884987316062aa28e827509495610b4a4a4d4988928d1544a487ea82b79291291294944a54d1fa9f8a093f0d1474849ba02f4fca889f95147498854561424ed1512622964d5093c4a3) (pk 8 13 0x6096927e44c6c8899da29e7481d4534853744a88d18a45427cb793f11629a5d8b78c528c9d0c516329e92854935474f116d23a3b427e84969315293ac3a41e2348748dd294bb0a9182364b30e90469323582a5291025984f8a294a2de4fc9d2ec28a5d9427583ed450651020761d44c93a23a10a62a527588684e9767895e05761c24a1251ad4b28275ade0ed73d3f09498a18a788dd2bca35dc2bc29a628ee3645aca094f3745441667e8c50b318a52a8a29a099315454c4e914f3b567)))) (br 117 (br 75 (pk 8 13 0x6b03b1dca7809c658b357cb1a3e15f296bfa1e14101f52c7706293a17a534909e2a786293513a0b31fa28d4b14d58c505694a43d49a91d3c51f61cd385e8b500fa3a628604b51cc26c9d10f16961c61c59aa213aa58a88b09962cd4158c2962a8a6ac628284862aa22842ea2a951163282525292cd5f41c26c5045fd4b5149486156d29a1ba90857aea4d42daa5a8a09552d5158429e57857951584f117111d1fabc88f91561ca084d8c522a515095a547) (br 131 (pk 8 12 0x2a21e22cca5b0e16a4a46582ba968794710f2d235e32d5f13a1da494f14fc04c102b4a923225b4474b6ad22dae587aa621021ba4c8b308128dc35444943c58706b16961d4d06b1e2026b796121ea0ac60131faa08a48a0b0e29acd8a6a1e94862d4d2c64e83f551292136a69e29f8849150d12f43844696a1426289297518a2d5610891423144d8628a111f26ca3274544a68518a693618a65a4a2de9a9e2a584c82f97d2a251840878aa21754a478ad218a5d5614245447a8fd5045357951caf) (pk 8 14 0xa893f29653c27e52d0f5dc454b486e8659e2a08789615442647896929226a2a27a8b6a4aa0ade08d6b44e8a894d3c4605610b514d5ed2952c474929291e223aa6a7e14d2743d44854d3c54f092a9a5245353f3361451d4929f606b7ec9fa1e30e5b415ca48b489d5e4144a2ada14d1ac44942fb89a96d71cbfa960f152d4f5dcaf09aac222ab48b484a45d545189182c8ad22ea3140a2b4a8ab0a122a216f545351ea3f54102f902146a2894860936c8862862a8ab085851f34417c7aa82a5817d6f1f75442ea94ad214d644f10628ee4d56161c3c461ca68dba8a3f5691f7222a58a58a2ad28faf20375a4166628e11463045b4beac2545092965e57f08117d5141faa88899161a2518cb3c54f2bd47))) (br 125 (pk 7 10 0xe38bd9454dc27421e2154537421ea29c202ba8a424dd17b29e7488796910f51443c8da9a166604a6aa270a6e578214528429a2314599c229a18aa294f3a4474a081f82b8d646d4503f53cdd59c3642dea289baa27080395142428ab79a70991c24253729a5449b0890469fa1352747e8a5264e12bca7) (br 83 (pk 8 13 0x14524a08d0d4f521a14d5148d8a892521a13f494544f553453425c9faa28e88691d4d4f13644248d84c91b16b43d453741cc28a9a8770255fc909760e26081ccc52d416c5a825cb55fc9b0a88be0aa3154f0688f220e4084092e4d94609713628cf12421365a91a7683743750f5842eeb2ad21ba434878879762ce43ca30dd0a0b3652d0d1692968e8dea1e54a8a09251415a2495e28a548a095129e4d426c56a8a51a122c213f4754513f03998aa693516b5150d364e1) (br 75 (pk 7 15 0x15e26d45062a8a424519aa23a2344d94536443c9293523a24a2ce29e6295126aa281c47d18a28a9a8a33d43149b0ad42459d1d3545342bd450254749289b34426c5151d1634d51f3c444c282b189b2d4518848a78a3a422365a94526d1f3b44549a95113522a898585212a23c54f087b7647c504a7aa22ee14a8fa6a03647c9b514e9) (pk 8 15 0x2123c44d48a9311cb53ce904fd0922a869c21e229a136a29d20ae6e8b4915141212a282ba1e70aee28a08d15c06d513547882b88aaa222aa68a6a622a2a783ba8a7481dca910d0a905721579051a1aa096b5142e62b85147743413d1d4242d28484291d5e4b59511b35351514553ce159c17344d4516a0bf9695e41ea3ca825aca7a8a5442d2c396b29e8a9c222a484434a096b5144d4a296a29a5f54f3a410c608893c5470f51093842de7a93f43c0be2ba9e1320ae849150575140aca329e1d2928a094b2de87aee2c25b4bb94f16909b2a231545062886a825ad452a22d68a9c228a7a8f111553caf51c9f0851e2252548789821e243ca307a9353c46e884884ac24a4e12bd07))))))))))

set_option maxHeartbeats 0 in
private theorem part6 : ClosedState 279 (0xa0008300000080000000000000000000000000, 0x2042412013494410000000000000000000000000) :=
  br 113 (br 154 (br 99 (pk 7 12 0x588991260ad4c48704996a2c44c95e16d27a264b50552b4b90af15124a498929460b65394a07d194438a503ea26106578a53041424ca2a22a5c84c4b915e10e5095215920d3904995e5a97a0fa284194509122e45e4790df52411260aa2172a283a97917206d11cbd4e4f5) (br 171 (pk 7 11 0xb516337c2b56b0a31525e8bb96b18b29cc10b594e1652c4df0589525e8458c58b8975132d7ad66090e1be1522645f54914b564a551418ccb81acc10fa3b82b4a907d3045a8c5ab2928df1513eceb03e8aa0d65085a88d4c429cad0b19525e9720661322d6a495a2c64945acb194e2d6a29623122d6ac97a28a5c85ea720a305529d8b1630795ad3106f96329ca1304f5) (pk 8 13 0x16b15211a2b4428b907717a9c9ea16a15e5993106d1412a47d14d28415ecb8a5a4a28ab58ce7280da5b4b521abc96b14b4942fc1f56b14b494673045ac9c8429ea0a316b2654114129a162aca4a7285f90d07d5ac5e452d59494c121c3d45e90d1a55d41eaaca8a28a4e44e4f552422ac58c8a6222a06a98b9ea88c583058b3d42f406ca92f2514376b5ab20b52954944c316a8972b78565751495bd4316d05286ec581dd832bd4b0a190e1431ecc1ade17a5c862d4b3d42b4504e517a16a528548bd2e42140dc458a5304f558c2f23d86f9ca5045a85c887126548548b932a5e4ac9495bd1369ca7))) (br 168 (pk 8 14 0x439570855642fab2a2a0b8ada4f4a694a2b45646f91a0b929429559494c1098aae262538c4ace2fa2faa293216d16b235310435149e92556451456531052aae1452956737c92a9a2ce31a5b49eab2a09ca08116b28250ab252421423541115171214a52e429c2e2acad668c929827a81821b8a596b1793d4104c194b4c4af076d155ac2a4d1ade8984589881ba266085c9132a451b4e538518af0a52645c8a90b490a2b27aaf222a688fb05d5312727a84288d1428aad614a13d39559505671693122caac821d6b1595e4d1a2a1f69e83ed3d534454b91590a51425f4c102d28cf50f51a23ec565250a512524da33ad572f4294294d10608ca9285f46f925294f50a90b7a263d5791312722d2285155ac0aa7aa8215220d252f4c7) (br 161 (pk 8 16 0xb297f2de1ca0b50dcb90a090e66ac60e52f432a5ea2a24286867c5518b52ccd0bd24a5c88696500dacab794b4c40a562c57aca5c4155595159712107da9a5e4b5886ad25045a52156429a9f8b6a827a8d585e57566cb5a6217956419c930fb2942b2cdad6a28da83348a8c156498ad23365042627ab561eac9aea5bc2b45ac5c9ea17d5d4cd5148717d3f628a484a69790a10a12c4670b51dc2ea5e90e1455e41dcb51f657b667589e97117a534694c88da95e19ad0ab23f25bcbab12102624a68bd6c42c45f55928abc82bce519a356baa82b1ace0a70b50b53d45e8cd24d630cd15a0aa5e8d11720aa28cc105517a2d660942055334504f51e42f4a921c66c19c2386b0f22d4932bcc7) (br 175 (pk 8 15 0x292132bc8408b114a2e47a94b01b5641662d2bc99aa6a4a1ca39666a821592825241554d334fb1251f652ca48394492c61caac8388e55d5410f54e4871952d61ca948ac90d1593d5390fb16927ec58f51b35646ccc19756553d08b1be19a7da9a0e54fc37cc198b14d6ad691770cd6acb5aeaa0ace0a94944947d8be1f668c205b30928fb66c0ddb314d68d771a358c770f5292116c588a9d6cbaae0b53042d64197a24a0f29e94d167504505491414e4f51251254f429456a82524a699a011d410a54f4a6ac62bccd2a4c7) (br 84 (pk 8 13 0x81262182b88434cd066aae9e94902fcad335454a449437c24d2514a668989253954d1671310472b4539674fc69cb3ac615a688498a52d629cb39caa08168284c717959cbba9a1ca2b45c45e54d4c55717d1ca26252a965e8578a694a10e534a093d2f42f51516b0a537c59cb79632d6a09ca27e122b189e94b2927296a1671a27284f5672d43451514b29a929d61672f237d4d0e5524a0a2611a28292972c4829d3106694e568518e5049932504ad59c29c5b56b05199a13256a8aa48339150ad17ab68728ad396b289896d18b5bcb294ea580be869152ca5c531056b16a28c49310931dceb55d97) (pk 8 14 0x2922aea69250b48d215a3ca821be27eb58b0a824955914107914b484504b0925395592525a87d8a108559c524ac92929a3edb516f2c62b252d970b51f6bbb3e2ee2d4b58ac9292d242a626689482bccd1694fd592825c82cd25145434564e534449429692a422b25a892849559504e52f45643ed4b292534535670929d63345c84a49310d2847755c344435252d6439822ee0f6438a0ac61465f83e86face58cab16b0873ec215252bc5245ac5a5254a43eca506732e2deb3a82568928a2a521024e541141294b91291960ae1391dcb7ab2b38ac8bba7e0aeb18ad037c77294f555cb51490a494aac8b39255342b421d6f1975acb182195959d413942445c85c91a16b504ad0b390e529a22de4e45ad750670e55ad3f167534b18518e50372d55717f15765d4b2f47f)))))) (br 114 (br 148 (br 91 (pk 7 13 0xa71634942b492a7a52421cbba9a18b58d410b531665cac85aac631616abba9216a5ec14e43b126845ed594f42eea4a8206537ca0a9a988b194d0df3342cc29459aeecba8a2625644c54d0b2b2e5354514558caf02d4c519528298996131504535252fceb) (br 98 (pk 7 13 0x2c56330c1a51564b986bb86681e49330c3357529c62430cc4afa2faba837d135a458d2559c14e61830d3159d5704994e2c21a2b2892a9a75824d2533437d3152c5dc59cb097505595a408a73342d5314fc2ee49824d57535490b9aae162b39773460c337c12cb365c00c568991a31c425c669be2ee59c5dd7f53481065d7759c5f4bbaae132b1926a28229311312eea48c2822c5791ace853afa12222c668c337c55d635156b) (pk 8 13 0x5649897752458c75a822ce5850d0bf0dc97358ca70c35dc2d2caace2620b329c5656730c75aaea683458b18b58c126b29a14c44f4b29614fc2ca539892ee1895f5670cd1d6b0a821613ac5dcb1acaa584697719a296498bbad62eebe8aba7aa4830c98ac64fc25c43852a821d692aee17b58c15d3129c2f629c6fa623ad570d0b1203a5dccd06fb2a898469414c5675344c425c7d0932b40b656ba20c3262ab96706694eb59be2cd452a469c58cb49491a31bea6a260619662de5a53d29a928a4ad6ac85049301b30c59cab04690a37ca09666689e8cb3ad5f))) (br 134 (pk 8 13 0x28627e58c5a461ab29e85a53f16915ea181a8a196b2145884291aaca62162928d48a1b32132c896917715e19a16657a86aca8a226132564af09929412e5651308990a14ed194a6f82dcd0ad22d22c5594941c4528c50a32fc2c64996d2d25f45a4a52b2bb8ba82697d5a4ac8b494ab38c897d14a5645a4ac8a559ca730d4d0b4ac65342d25b55f16d162b08bb86f952b199a2be14ab18408259a214eb58a55a4c3054ad21612045bcb719f5ac528bb9615a56d514294b582bca95149903505796e588508539620578b2508d15a4851630b530c668b1494124234c319ab089f94515f30c9956541) (br 85 (br 91 (pk 7 13 0x1692b2b1859aee132116598831491b2538ba9591355245ad4529abb82d54114129a6c89294156429aa0aeeb19ea20e4d42deb2a821415bd5906f94e2de1fd0717e5fd6b27e16f504acac616a1655254103ea82acaee535310b194e2b29284894d152204204ad16329d4133416a7a8229a231419ca31491324a871c7758c4c54d141334af) (br 83 (pk 7 12 0x1e428d295a5340dc2dacb8a097d59c5f3d415a988a11323e806e838ba19c0f2a48892b42b459d63214a502fb3e668b58aca62524a28b3a9a2c632eb5a6a89859c568d619a3d859c7b25cc30a0a62033234f519a0662967aa6a19a37c5f03715a0b215aca856a82528078fa335630b1b2a2a232e9aad68985685691a2a2a08b10ad0b21f53508d534c318c44c4c8c30b1334c5) (br 75 (pk 7 11 0x5293512556402eb1b5e0962bd430bfb329884c83a8fa2b40ca495592824682d94a14a54ace0ae628a1961017262132344a558c2957f0688c689852c170ad24a3457f5dc2349883f94a0fe898af0a52a424cc559c6b0a0c0e50c01d310a0bb62956712a0fa2c65295a31477) (pk 8 15 0x4c42c54514b2d69a8a2ab226a036aca4a31625417c3595a05f2b5310cd030af6b694219a30cbf0c32cd4117d2caa6819ca5007564514991310a51f4184cd15e11a658a908d15e2a499504534a28c11452bc66a4a06d17c1fc7d0c12942546295e5a8ee1bb1a52a42b450a929a852866942ac84a8bf33e18a579162b22ca5f4acaa25242a47aa8a4c82c452959514d10b327a1eaa28a494b4c4b502355952ca295114508d564af19a9285658b0630ad5b54b1435d4a88a8a8a2d659452cbaab25a5310b496b4c4a909526228452d432bd411771774954d41c41c3b8568b513249811442a82528989450812c65846256d19aa085a8af18616ab68cd494a6ab216a2c41e4ad13228252afa14116ca28df5ac3444fca2808d7762c5444c95e116b1a82282534a886595e335251450a89ea5787aa26b58df0a08d62fcc32342daa8859a8a4f4514618cd27aa08a2afa08a5f4928df22630d4d2a459430d4d31567)))) (br 162 (br 172 (pk 6 11 0x13d284598668b329a344132b194d1662c65ba4a32e59cdf05291a3356b50c4f40b48d02d5345aca08a6902528d15445242359d0df53535) (pk 8 15 0xc88b69425f48101716552c5b4b3a9a5854117d2825884686f8ab986a6a6a2820ae30ca0a9a5285088d27a2ca2c6a88a1ac259d4d19116b594a6afa2de5f4a6a824c825cb710215220450d7d2c42cea196d0815454d07d10253415ca114d0c1adab0846838ada534572a53516714224c5b8bb8a12ceb5815d6565c6355116115a9a8b3a9a29a4ca82dc8b59810bfad6a88ceac22e6584bb9a15b415cb39515f450cb68b396d6041445b5910575f5515942c64c96116b65c5f56716b2cea8a82cc82e8b31be1e711c59b2e08ea1841c1026fb2e2c637d432c415d4b0575dd650b707959c204b69432a2928db832ace6f81b8b3ada544c35344945dcb718b17565c65c4c4b3b0658ccb5b4a8a82b482c56b0a52eeb494b16b14325c65d9f5f411adc8ca8df06b5ad7d4d416b264c50eb50c2b40bb9072de65ad64c8ba8ad2c57d17d5b53519549)) (pk 8 13 0xb4aca2865452517d1695953d0eb1631bea5818a61ada3ad570224ad17b4f58b545350c4ada0f2ba8c4a7a062952b296b50ca584496d5445ac50d655a53118b03b88e2a25f96e10ab382f4be9672640825b9b27a8cb96730c2a4595694c457cb285f95266a822a22965058d06324a37c6fcbb8df30d6d19a099504194588b54953d11524a63421c6fada24a6685b8cd1d658c1dd254f4a10c4b1a3129e86fada17a3341e56d2a2baa621b95b430d3d07b5456756427a5882b55105f95a29d574d45b4bb8bb8b73ad4116d22a1a15b5250b74f45b535564668619572960ad1f55129a335af092a82226196af97b53458caca7a2d6a8ace32a5342dc565673ac08e5b99aa182641e4c353454455ca69d62bd350df0a9494cd31561))))) (br 122 (br 108 (pk 8 16 0x4f82850722c5382a9660a129d350b30a71664596e0ce0a55b54116323419c60a6a5342c657d3d2862625c4acaa20b2334568850ee14a2b8b1aeea094d59c14a568770ad05d234cb25c1c4a6858d5906b262a89492965348d1491315445056b091282b194b29a9a94e0670dc142b5a2627a5442155905d1be9a8898ad19aa0ac60cd58c60aee534b72ac4fc8393d13d2dc214316b6a721392153d2342340ce46a7ab88838a50a5544565390952b42eeba99a2b2316545392342945b9594f54114b0a155c9c9411632a20f2ab95f2829e85b81790a2722dd8b14150c8d14128656a6a5c824d410b316b27252ca12820a72153d0950598ea50a9a2b53514a2261421dcab0f625c334932dcc7) (br 117 (pk 8 16 0xee08d5656707118aab9350c515aa88154772dc0cb91aac96a2842cebe8b3ab2588cd0cd5345696d2a21322722654d0812921a22b45a932be8a6926628a68ac96a29a6694116308d32cb12dc5042ae3c8b193262a6aa28528628ac996bf8b882f446ab2a589c9351754f432d5157d971411412f2ac963139282af8ac8c10c3515351453157709f91a504a289f88aa7a5055f07b07b2fa2be5a8cd1824fd590b1514a0a862822943058d5445f4c559c0ee62c54567564285712fa4d44e49a98aab832d430595041dca12dcb9) (pk 8 16 0xa584c4b6aea3354917d19916e66a824d45f456aa228616a5b8898a498a50c50d632c44e45ba8216e0b75d579272a68cc842ac632e2c6b3a86ac868aa20992442b2429629aa8a2fa0265453d13d13205966463442aa251431a16a720baa591a0872c6b3a860992841644282aa72468cd2dd591430a191a2b5450b72b22b2a28cc99a9e9620fe296a281fd4b4e45acbe8ad0854f55105690a3349c96ea083693d15a27a2b5510d3ada9c8cc856ac6545454d4b90a58fe50cb189a8d604b0c15656306d30c0146196617b50ca883691a2f8258b19964bace0be14d5ed630430b92ceb1aa20bc982b1a6a53820c2914e05e29d632dcab14303899aba945272544a68b387708750cb10a32942d63b8d7a260361ec55ac65b812c83162294c50490a55245c8628b95442e5450b68a5305394d4c7))) (br 117 (br 148 (pk 8 11 0x5485c8a916e6089f8c10a117e5b925197514b50bf2be1826181655f2b2688ba93f2de7d82d4b75042825b84593f15e304a9494bd087131186ab83f8a31825f89287f2e437d7b0811821265c8bf2a437d5f0df09890228cbf2dccd0b496e31666d570c11612d45dccd52c5941165bade11aa5869d7716e5b56305b8a3186668d299b5b45d462d635f557514356af8b0892afeb182fcbea4a093304fb09714632cc35dc6cc37d6300192622c66abe5b85188519a30430ca917a0eebc85e57552557534c5) (br 92 (pk 8 12 0x2d29282d56716e9e82866f91a151286b68b7494286528b18b38df50cb50df2dd3d0a29f62d46f99aac82a8cd020d7d5146698a5889884997d544a18a896e11630d5905baa22a2a58a888d16e50d590ac97552d7d4945c4ac97d09728610a469a208a6186596e9e97a17a234294a91a750c59d5114319a5b84b858d2514ab48669435d459d510529b20f26696e9e82dccd5154118b0df69cac97128617931420d43316af86584597eb18bc9611795645e55f0c0af2b1aee05bcbd5e41e4c532c50cfb062ade3b8b197e5b8bb8304c362c15a6ca623ec3ec62d632f458c5b8b191601725cc301f24cc555d35) (br 162 (pk 8 17 0x5485495a2342eebc8bc8a958d7d17703c91a5685dc79090ace5dcaba7224ca11461261964b88b2a42b430ca101f24c2ce549715f4990791775e49c8659325ba9a0df5345685e4570df0a92645692e55d7d0a31165b96229a4942fab89322e2595490fb1be15292ad229a5f4ca86f8ae9c94a19752cbb85e4b75bc5d4a88cb84caea544c99be326a6aae1572a40f2d3af2b1a6a18a0812d4204c515a588549390991521525a85498ab28548c50892d57129459d410b396aac9a2089504294a10a12341e4cb95208d16229451acea18318c303295a498a3314564a68498a33142a4988a32fc126a083194a2c4ad2dccd) (pk 7 10 0x24a45432d352d44a8b18a8a4a454d10b3a7a4541f69f9635343ecbd8a68a32dcbf14d25459d433342c424ab397717727e5ba9a2725445b5574d4c505ba8616ea895916316d0cd2dd411632cea18584b75452518b2ea2a22a5571512c63b8be9512b24383352503bac65a88b1513ecb74f42fc8a85f9522f2a885e4cb36455c5b88b0b7544c54d56f)))) (br 111 (br 102 (pk 8 16 0x898ce5d4434638124b7674235611694955905acb75644f419cb3a26af96d24a0715b4494b75d54102596e31c17cb315928c2cc0dca718e67cab50c2263c8c9ab25d54914106714331d5952c2c4b097516d52ca48c355c31c9494b02598a2ae57c315674a455aeaa68b38b3ada32e59d430b9a265b821d4129a32e10eb3a860275a42854904088630c51a522e4c504351365cb796ebaa8a15f12c438438f60e208106cc520c20cab0ab0f622a53415c6cada28a5485298ad394e2fa11a5b54112907f5b4074a9534504a6ab216629a5046bd7d2b255a8617d14a41943041966a68c3315670a2a52504a681994d36660cb30b6ade282af8f616f10629cb30a71edd708314e5596e14529a538234b58b729c7b16630d5758c21a538434a72dc2c44c48696e3d8c30ad05f29c58cb72acc1) (br 98 (pk 8 13 0x20c3281baea152a8825c910a51714540dd0d62d310ad07d2ae9a89494553429aab8a5a521a924459d690652a54518e52ac60be8960fa4348b514a88a2a6a0831f486863b8e0830d64b8a769c5b462d7d21a5ad5717d59c30a5b5454a5632e42b4be96514a4d42cc18c264c720c3f83592e2dcb3ac622a34e146b595f2de30a63a6aa885bc810dbad636e31c66d6f5454552431c5b8418b308331c5bac657c2cc06c3c8c4922418609755f42a4a559d4d44c0caa69510a62942c4509162cc32c5154d15157ca5844d750815456711528a5456325c4c4a28b0aa222c5356355cc3) (br 104 (pk 7 14 0x5d410a304a5193564b91512861821fc5488d4f4a0832ca95f427aac8aca86504b51432b42a42a4a50ad2dc5a42d57150c65c2ccb756423423559545454944945a89090a5d456429543282b1858d4101690a31c50c54ac652a8a868a88cc9324e4514b945432e5c8c713d1655042a45d4b75150d0b10675145955145513) (pk 8 14 0xc750ca894b0a516e11a29da70a755d350b729694859c1ad432342545aa7a16e2a22aea591a92850ca516e28646a6aac8b385596e0a72945b85298e16e5c8ad4545942dca50b1932a1a1a0b1b024e4a553414eab83294a16325c548b72e41325a90d1622b45298e0960a718c5bac655a6a988ac8254ad4d4565672ae1562b211a9a90e2f81ec9732cc30b3a2a14a2a45b88d15a9a82d4569066394908353457d2908716e13929457cb75350d44c4e4196258ab4949e8b09430954f42d50d234295710258aa27a528b710d2341565385298e15a5b85990d35e5855758d3513513d0b396d2945bac62b5255040fe528b29714542944b8b716d15a5c85698e9a94d1574353110d1150812d45292e26aab83598e6185c85995a15a9e82dc63a7a8a84d55f16b4e50d44cd9)))) (pk 6 9 0x5e89ea1a1594353112514d4d44094a14a43429455d0d11a2ea5e9511752b5352e4126ac8548bd27aa08a515a534cd)))))

end Pair279

open Pair279

set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1.H1 := by
  intro c ha hb hc hl hne hav
  have hd := right_blue (by decide : 0 < 1) hc hne
  obtain ⟨F, hF, hq⟩ := hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  · exact finish hq (not_goal hav) ha hb hc hd part1
  · exact finish hq (not_goal hav) ha hb hc hd part2
  · exact finish hq (not_goal hav) ha hb hc hd part3
  · exact finish hq (not_goal hav) ha hb hc hd part4
  · exact finish hq (not_goal hav) ha hb hc hd part5
  · exact finish hq (not_goal hav) ha hb hc hd part6
