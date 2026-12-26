import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1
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
private theorem part1 : ClosedState 279 (0x22000b00000000000000000000000000000000, 0x400080088802a0000000000000000000000000) :=
  br 121 (br 87 (br 110 (pk 7 13 0x14929a3029a878a822b207f192b68649c2a08648649c24ec5bd594d44ec70860b120a15bca39675653d08d2da385495741ec28d411353146a84f49794159c1543555d12f5ed6f14151d59078b0e9d82ce5f8c52ac13c5f9413551d07f070916ae99aa88ae89e8354a151c9b03e8fe162a49675b4142a49522b214e8eaa2908a695d15d2f4282cfab23d418ab38c794e03e5855b4ed39) (br 112 (br 102 (pk 6 10 0x284b551c2cd4915b0c71aa2e6b08568d52c2aea9216a5845fc6a9615754b0585093146aaa28e86a85447f5ac1542baa3a920d5575292d53d07f1475754d) (pk 8 17 0xa4ac95d4e45645449c95d52c424275514bd350b105dd7d2c2aea962ce2dea584e8a31091831e5614bd514745f42ce37a52564565690792d25f4acaa22ce2965384a567575395344242d4624955742d4664c39672c2aea9612aa484bcc55442b6518ae95b2dea595916f296161475514bd3511d2ce5049789794ea684e4bd09316e095132378b75bc59d2f2d53d31c2c2a09491594d4504a59491490b31022f42cd494f4b55a40de598c70c71424e8508ab24424459cada821262fe9a941306a587043f4ec5fd5902f0a156c7053b296bb84eade159424a0a8e3c831c1bd590792649d4f4142a091d11d52c5bcb389da8e1e53d2d55d15d0a0a3ab39590a5a6a534a3a5e37e4bcc7a7aa89aa1515bcac843a962de15aa8a5e0a3504ae9ea2c257454941534c9)) (br 154 (pk 7 13 0x378cf9751092fca68bf96f5645bc316b7ab29eaba1091e40f249afe0932ea6352f17eb683c82198d4bd6517f5642b25e57f56c5042fcb297517b5f5091095e42f2978b95656f52c52c97863ade13d1e437ab7a5e31e5fa3a06f19133a6253d5bd5954456d3b) (br 98 (pk 7 12 0xbd15a2b65945ed7d1695dd5d17f2d22feaeab20ad17f564b0a1217e1e4acaba8e8ac8b396f25e8eaa22fa5840f2498245252fd5d2b25453b15b2d22baac8ac879079544b4a3aa694702febd96956424408a1bd7b5649557428eaea9a1471672fd5d4ed29) (pk 8 13 0x51d210b3524928c38a6a4a7a8be8c4aca086ae824259aba5954715d5250906b529292ae96529a9d89d83d4414bc2ceae8478b78b4acea0949424bf09daba52c16ab4a7a2d2a688fa9266ada0cd2fe1491cd7719f2fe27ac7ad2ad8bd99f47c4a45b50928212a19a2f28493d066a522b29e93abd866adaaea8e2b22f6bb94d27a0075745755915d15b0be93aae827aca848bcab20e6bbaf6a3a4225e2120364a8b1624564ae856d1d2b2c485741b5b53d15d1836240eaaea525045653d0b127ab6a8eb793623a23aa593b19a2b62b6296474936fd6715b0478cd56d1d21210956d3b63c5b48e95908d19347464d5959d2f13d04ea5e17eaea120f25741364e8b34f427406d3d4bd590669420ea5f84bc752e45985f8cd2ba27a4e9368eade16f2fc59d2f12f29aac8cd47c32ab794151d51))))) (br 99 (br 187 (pk 7 12 0xae8e1524a58ba8ae92f385390b6a12a08a58c51c2988908c515f384d501ccbf13eae83cad22a43b47f0d5aba708688b49b22d23f8b48909a25b8979c2a485b97903c9b23f89f17ea0a3a0962be19a2e56f57464c62d6f5a43142fd591b29c8ae86cad218a284b48fe2a4314b90ae9592d25b47f15217e27cc53354b11d50525) (br 47 (pk 8 13 0x11e33e29c3f82e5350fe9b8c5ace5f84f8385cf33e558418710733844e4ab65c27c5b89e837a120a112a70a3a0e66695606f3447b09f16e1c22dc830cf81e52cab0f6cb8ae1aa2124d423ca69c24759f56c424296708df9b28e8848f63fabe11e1592967094e1c23a46696e1c21c29e89e8e94d43846696e0cd1c49a97e16e27a70ace0813854b2ac12a312574ed17a294e10e1334142708e91a2334b728c5040ed62c2d4a73853d1094941aac58709593a53514b1468e82d54124a3348e96ee383840fd4b06a93a1d284a6adf855d3509d15d6645b5754f45649a92552d5f67d6f) (br 207 (pk 8 15 0x2724d409312c5a98a8e84d49e96a2c462c6480dd3527a0f69c96a598d58b120ce10b1334314474770070cd2b4831cc096b98668e127aaf8d1ab21c761c6095f2d205607eaf9261c257dab52c4f424aaca965056f4bc272848ae93911d262a58ad93123aa698a0aa26e84857caca124c4e94d41da28c528a13345742ceaea8215d5041e53527aa596a0b15349ea7227a07e14d24c6253d57d5d034abe4bd392740dc2d225a8206e9ca12708ad857c431311c249a9a1d23844ea965491e2121372ae8480dd093a53513502ba962d2a6a3a29a9885189c8a524c8f0792623347331419a4c4732a4bf02b255d35424669d20a124c4748336429427a3d96a32457c55ca5a3a5088e8a5a5e052588475092f48313514d314424a12ace10d91d2398fe1823142e4629b23a4365310548aa0863f8793349f) (br 197 (br 183 (pk 8 15 0x5316e0d512d0901b83652c2dd3d29406c52c9e8a5a3a5049d0ae8f2474a113d2965049513d294e11bc2542d4e114a2c48f0fe06e0374dc2fc74a6a50509137079544a5815d514f4e113519a1d2334a911d27a4d459d5d384670e92962fc7f2ac1a2162708cd0d51410891429aa122964f4cd2fcab09919218a6885b5512b25741e45aa7a7094e0a90ec12ce91a216a2b4d50d10e12845a94a2be076a5870a825891e26a16a3053d2dc730c514b2820de6ca3a025aa2096a0a3a04b0bd3505e8963b53d0a0896ae9c2055aa2df84954b27a2b99a2dca3) (pk 8 14 0x1c2259594bd731ab0176bc2b81596926224aac96d24c3447094e37e12c474668e16acb48fe2ca2e2709ab1266bd8732ea596b14d04b28214d1cd5d13d4e5cf0a698a4983447694d282e7811c9c98a49a5eb381bc8f18765c08e5b8ae0ed5447f0c503718a1622d4534a89522dcd10a13651d05ca3a35476897a6e4d49ca120c4a9653412d3d4746a84f44b2c4e124c0ae68868a120964bce119a037126378670ec3444d50919a15d5349a93973ca581ccc524cbf0a58961d25f8fe55818a2d5cf1bc3141b22581ba9a0560de2fdab544365cf47416a8e9c24987f2cd5f)) (pk 7 11 0x14e2826bd8311d2da6bd8732e4dc4dcd79cf30e1c2cb8344bf32e2b8334849b23847f57c5ec5380bb2eab85f85fa9a65d6706285f92f0ad5bce94d44bd2505c98aac86bc9f1834bc27cbf33426a41814cc50531bd5f1872be0ed20c29d3d5bd2f38405661d2f4c5c7))))) (br 91 (br 104 (pk 7 11 0x4dca3a420bd484aca722b6564574cd2a2928bb8a8a768e862c731ea17d4d1790aea4a9b9470ae8de17d4d06f24a5353b5fc0f227951151474a680f91d29adb88e92e5f8a08aea7210e1e4a8a9a14125c29462aa28ea3e06cad228d251595441167a9515042ee9494151d6f) (pk 8 16 0x5bc5a83e93b534cd17f15116b0cd1eaaea7a2a23354d272af89d8bb892a7615d73cf5212af82f805d5f12529a64d7f4ec574a09255dc7f17f212242242af9ea4b84ed7f61d37092afe27aaf89da1218a2cc2fe3f98727ca885452529a61d5f3356101b92e19a474a08af92e4f97212e16b5447a9392e4b0a3e0f2166668509ea1752a20f2ac859ace8e862d5d3d54115d282a38564f50b34741e432a5ad512be8e8ae95f3d58b0cd051b1614650a3a1167ab8e9eade6c853479037aba26ab794626a4e4b505aade5447a815c9d534c916f29a2a21675bca329a5251d3643d422cb54f456c4ed510ab11f2d5491512ba2d53d15111d5754d334e1)) (br 95 (br 104 (br 98 (pk 7 11 0x15d4941565bd7717d67d4b2a211a2945e8b14e423c1e54b2a266833292ab20cd62cc6ac209d5dc564b092255c5aaba06e1cc06e2956f16f1cca32aea8a3a04e8f20e654a3aa68126b3aae15942456d390a306a86e4887319aae8bea3a1392754d67d3b) (pk 8 16 0x2c2b2a3a11d574162bead221266a4a11e52c5f5674e4a08355772d62cc47859aaea494d1772ce574b4859c9d55d3b0cf97749456d3908f5249d94d5ec161305650791832e55d0712ba668b08468cd575091095649b82acc107116623e5599a1aa84a920b32f2ae8b4a929d8b28ed4e40e28482c246a1213a5c96a13a2accd0cd2cc9b8589652b29c823479071097356ae93a9da4a11aa6abe0ed4e43b4b90519ba0630a31c428c9929a4e8468469562e4c10a491a0e2b7922528258b693a2e4d54740e2167234a3294474d5424274276b29460b78ca468a69465581224e82e8398e228cab4744bd4d294cd1590b347423cb90912b22e4b499a28d2554429428ccd090a924eca08488a3172a8a3a2d21629c9410b3ab69d8398c6a3aa8a4a028ca5544aba3a13a5453b534a9)) (br 110 (pk 7 11 0x4da6e354234628c90a75649d15f6ad5d16715d356af84dafa13ab0a722d65ec1241bcb5922af85286a9da5ad575442442ac9a8c514a54810e0f952ba81cca948418a768519561326a98226a0351cd751820e26a86a936314b5474294cd) (br 106 (br 102 (pk 7 11 0x276292b694d27a474a885757b15f5a456d5703894957ca88a4936908b6a520ab1c423d490b931a2ceb49575451d4242ee848b48b4a7a2d29d94d5b45a41c49da12af83389d13b4249b05f1560e64f8b30570915bcad936a8a4a13d09f2928491a11d1e45250926cb5) (pk 8 14 0x13d09b09a8c63145249b26455ced4742644f455ced54447424cb9122ae9694ec1226288ea422429b856d5d062aba8ea7616d5e426cb35242ae0e8598628b355d7d0ad97f15b5f5572f69da6a848628ababe1229282f89b12f4955115f2a22ee096cfa4aa58b78bd89154412c48a960962b22f812afa2dea8aae9a826c912a218d5bc48a6aa08bf82941c473142908912aea880aa0a922096aba6a07914450839aae628a8837a9a2eea0890a7a4da3a15f424bd8a0818493136278bb8e79ab57c4d8ce488af96b2f6a88bd8bd97d2da584aca6a474a685f50923aa8aae9d93a2820e226d4916911a2f52504bd7d0b35fd4b0e909b2cc56d49252aba6a15d1cc5a5491694f41751554b05555caea6a2d2504a495d13555c9b47416b4f46ad2557cbd96d11d26aab81e48d15f4d44d51d09313a0d63c8b6ab64d8228972e55d4ecb5)) (pk 7 13 0x274908595313040febd85a9675b4af8bd95f4f426cb6855937192afa92534b78c685ca4a0895b53d29a2fe57cb0a9207f5b5311312c262a9618a2ce9485b5294c44ed4d17b525570629523164ed7b2de25e0beb38548c95bca30bda5e1752045255d2e6af8548c95bc7f1652ce4c5575445949889d8aba62a88a8a7a17d5454d3a4cd)))) (br 67 (pk 7 12 0x1da05494d47c4756f55c4f42e52f13ea58988a4a3e5bd5d0a396f0fe97aa216f25ea89d26680ea295512125487696a0794f48e9511090ce1e423a8496a4785451d27a5352f1692a28f99a7085bc2dea594729acf91e152152928608a92928e94d0ed23a534e10b781494a8e8d396f495514bc4744755147cd1) (br 104 (pk 7 13 0x2b2505250932828e8628528d53848ea9a28211d282b794613c156468379461b8ae9390a919a2341e4a35440dd4129a2b8504b505a9561b926c58a88ae959162499474ec14928d1f15911e9d94e19f12c525212a255c12c4e9ea33e545090d52123887a8a096a54851c8f0b12b2af9514ec97) (br 112 (pk 8 13 0x14d2520462965ac475091e44693a0ed4e49796a18a5442f49eade5849b9b223a4f49b85749d2122ee2124d95623a5ac275091e4c515d1364a84bd511775ac8494a1164742ad3d2d4cd0ae8ac92f4d5090a50a34d55132423a848848be9321322768491a4e83169a89aabaa59472d467c5453b151136368a584591d5a435622d3d296ae96a6a86a88494a212b48b4852a125581f55115d292475092344f48e8949aa06e47d6b15d4247903d96925e1163ca7a27a2d6a4a3a424b53348f0b7a965648f8ac93d06f55cc788f4eca7) (br 108 (pk 7 12 0xac85ea3aaf80fb2e1ea4ec6481f97aa382f51d47c2768e8474d526c4888ea3e388a902321216a6287a89baee37e2d45707909db16af95124c67cc3b2e12665d571571615351f26c9f13b29c24a1b9410c95449e8334c916a425610bbaba5ac5649e93929aaf951109079335611775bc9d15f1510c9574cd15d2a284a6e19a2d69d9410b52829e9253c47f) (pk 8 15 0x9717214b5bc1d2cc827aa2af89b96f098962475570bd9daa39361612ba4dc988b6a960ce2ae84a92768a4a3a4957711d29a5a4ae8a396b2baa8a761da23418a2587485191a2965a8ae1da57c7f62c5ec4f4a8ade1bf3b54726c212ae8469875453b23c1da2a255c6b0670f2424a88fe29a8f9364ec9f3342768489b14703a8b12ac3c93607d1e44955115129284921234cd062af62125449b0932a29d83c89b1b43d44249b4849d05043718b4d50903747447484884a8e4d84d8cd1475a53b2d40aa2d45723e06757c1e4b69512ae3583ea3e23a23a4c8a89da424c1027abe1daab96a4d857c8d0cd17b5441c46286691aab93a12660866866aba55cb54ec9f05aa3a2ba7a8a5a1255c238a8862c4b52ca39571ea4683e8e212516a1da2d59757c3045745aa3a3595704eaba2d4a88ae92f11e84a8e19f5751f26c6b41e5ab06b27c6acb495123d3b25cd5))))))))) (br 99 (br 112 (br 87 (br 151 (pk 8 15 0x4f41dcb48b796765414eb4a7ab18a08d509893231261971614504c281d4c337429ccd0b314e528c19aa9e82ced492a3860ca6898a23e012b59833551d0c51fa3745048498160c60d6106494a3146eae219530e186c0b22302b0844b165e462d8d5ad355445b45e8628b597b375510dd4e4284b380d9aa14a669692729eab22d20de3742c25393d5a56b2e6a485382dd6d0c55a57301dc9530ca087f09b29d63061862a7218ab4a3e11f5047f59d4d0a71a2292312b096a1565846aa9a1594e45bd514d54b) (br 187 (pk 7 12 0x1dcb12ceb188ead22622cc336ad8b199360d670429673f46e94612a375595745bca08cf95d3f53707eaba06aa6eaeab29a8b184a8a10a118a588aeacead8c28c526aaca721463342cc669aa0b115b335632d28e93552433aa085aa6a1856acc18bc98b6b4dd86ab3a6242ce8e9413444d5815754b) (br 55 (pk 7 13 0x6fc5896309318aad853a961832a20b120c73cb36fc930b518a35e53424d41254314b11fc474354588c3146508ed9ba27262ab6b38b08d29631672cc950dd56458cb115d28c1fab39590fd28c1fa8ea62a88a0851ab29a82c85649d28428ca716758c58c8e8a50ae93a6a84a8992d4b34f43142cd690b54f49aa96b78162c1ac61095640b3355512d29e860d633f428d5d5bd37) (pk 8 13 0x67c5646682589361d5b11d09361d4b183312564ad8248ab2b228c58a820f63344d462946a883553d26aa5ade2c637e29d4b14b56c3a623852c796fc24c598ab1fc03c5c82998a23a648dd3aeadace33e27aada6e2821aa30c26cab1669e8cd07b52d6f0fc18a03620d6324c12a5089c96233462ab609517a3545a85a98a4985e8559423147f14129a5443f53956d6703f8c3306b1a6e0955041364a8b696228c28d511514c4fd0588a35051d1831621421465eab29a84c83998610600e4d96a9eade0c34c4a08a6a722824d56f47cb7)))) (br 143 (br 154 (pk 7 10 0x17d2c20964184e9422d42c4e92b20c356407ea49731865655f16d2b2ab8acab69c82ad8b1861360c926d8b16f047b52c5986af8634c301308f30d8b5ac2de1f86e9865cc315313a45ac5acd507750461869430c9d654dd56551) (br 166 (pk 8 13 0x4a46149514a2526a9950a716e31a6199a32a295810a72d630cd902b8f23a43223b96214e09b354c3334474509b2ab86883f4ed2f2988d90d55054b0c58ca8a961d672da5c459d6b0d15e42ce97897b2a3a48e8cd1852fa6545f56b3153116b2da2ce5b4b59ba0f252d1d5055117d34a2c6618d11411a229cb18c33743ae529633b45e8a08dd2c6e082c650a5e3a420ced6542c458ca71da0f26898a9c825468b2a47423a23cc333414e4a97a07f136538d131569) (pk 8 18 0x382162be9894e54b0cd25e52d4916114b4e5410dd0598f207e558a13545ac5084e956344c50b398a988374570308ae27442b2a386b48c30c35ac655312fa56c9505715229c6886a9864c4cd16902e96a192b085b8ab2142845a9aa6685ec9b1865ac2d4b0ad2978258ad8a158c2d5692c54902919a364b482aca706117268aa2a5859d690ce92aa882d5690d55454b5051d0204a1191156284d5296a88bc9891671a558d7116735658d7d1635a416725474b2a2ce5a4295890a55f58554531058afa57c5845b5871612fab1a962da1e4b1ab6195615514e42c6b695b4a4fd))) (br 151 (br 166 (pk 7 13 0x1872ce11d3163b468abe07362d675442822b9c152cb48de8bc876af6316b3aa25a47f0c585196161cb4a962d2b994e14e04357d5107b52dab01fb4a142ca85098a136c386289b1a532a2f41b23c9aa3754105493676815cb3344184a760c2625385b8a720c0ecc36ad63) (br 158 (pk 8 14 0x1df16e34ab595f0d2ad61faa087f14e30e16eb587f06f29ca11411da2f6539460178e6b5825a821fc1fca72ad8b19531213a316c48d95040592ad8b0a54c4a71da14ebd876abe4d8064a11ba19ad283a9416143a4aca6a2b22823759508f18b2cd912da614d5037b16312c293509d26ebd89aad6539860cd2545e8a08c598730cd59aa14e0f2d596ab4830e5458357cb3a721413b46e8a081a981272508ac9baca81946eb2a3067683a96957c5a56b2b2c28b88356daad2a096a2e22be508dd16a1522e45c4509b2a08a0ab219554539294186112b5aa22a2a0862cc9aa2ac8a89411692d42645a936c19ab35563) (pk 8 17 0x16ac1a722c6425410b5524654b58c3544294284bc9690c359cb1b0a1892f2b69692a2a584e96316d2d2c28b396d545390b794a60c6a854979272ca853ad216a274b18d552c5c461aa2a09fa28203f96a3755f15f5653902a931136055b2a7e828c9b37476b161ba5c43755930d6f0b78ab62c4d8dd212166768c357c2c2b7837825956c585c94114e61ad6a885bd87356040b0e9cada564564c08c39594c55152d350b78e616eb582e5351aa508c90a11fc5383382388906f60c7304b1fc5395605e076192768d15bcd583794e518558a371c12cd581ccb360c53b6608f6a44c5831795c4315890629426c86d5a91b2af936046254694b48dd142628c18a116e6aac62c627412a5083b95626cd505c8129a8d493529cc31350755b462462c768d157c315631355c4b6aa25a4624c2ac2a58d1821b066ac6196b053b32186b0ad216129c5a8a89da3454b5251d))) (br 183 (br 158 (pk 8 14 0xa11d20f2545310ac93a13aaf94b0e909d474a08d55442d4102748bee393606a8e63787f006cd51bc1b22946f12c7902bb0e274b503b46f26a09d624a5037aba6aaa2296c395605e2ac3b46fc5f15c0bcb728c09c2d4570b530eaf80d96e4db1613a334504fd1ba099375a50a919a0ea6e8fd6142e4374e92b29a82dc9d0ab06f284b335457cac98526a2826a87e8bd0c5ace6a9352845ecab0b6b1213aac9baae86949517a26e0a159cb33556907126e2ac598d3936033575ab04cb124e96a618354375890b93125aaba16604b5749d186d5b3e2ce2d6374c30751da2f54111d16717aa08888fd2842a4dd65433aa88b5abac285f55b071252af854a822823525c8c199530a94aba5a86c8b8951151365410b32c4a50b51613f41324a9855440de57c2d450b2a615291832d6322d39931baacaba159574a098515928230cc294220cd935563) (br 165 (pk 6 13 0x31218969456d7d1115b4c2aa21b20f261cfd0dc9872c65e4fd312b68b89795a4625514c4ac8989630b4b4a8e8529892d25456d1ba06f5f4b69aa2d2545855040a461ca09793f41ccc098b54535) (pk 8 17 0x5ac5a4beb1212a0c55758304e8c56256719a8e82d4b11d2332645591910c9564564e94242624d837b161aa7486aab20c18aec594609e374324be97128c099274dd564c3545350bcab2544424254588c30c31625e8ab9771c362c355935755915903330d514d5370be9d259c5b56116715b3f5691773163165989b18b23c5b417d8505f2c26258b11e1a2254768bd1ba19517cfd0c323cc4b220f223d9f28c212f782fae607e6245cd990d54259f03c9662ac6b45e8fd1ba51b16b3aba0f212a5984a9422da04b2f5094d41dcdd56417c2bac4b1613626a362ca86eb0ac596d60c3b45acfd3a41aaaeab216e5cc3b430a5bb1264d8b59d510598de36a3125851d2fa0fae083f9723b43556d1bab38508dd5642d4474d52c4254e958d41))) (br 175 (br 173 (pk 6 10 0xb15dcb0861ab21fa2c56d0618f2a683ca7a1fa30e9ead233e26acc85885f0de33249b0e23a26a9caee3026649b52c6746047693633a3a423ccd0cd6041f4a68bda6aac8d29391955356730d51) (br 63 (pk 7 12 0x6286ad3d0b595d4f5632d484852d5d14b3f4544d5a9a2d60e2ae8348ed5453d6242d42a20b96330a0ae314ed0792c65aa962ba195544b4a9ab38769634f51d03b59f2c256474a922ba9a89a83cab29c96713926a5e4ae8aeac6038aba9ab56a5aee0ed4d409d4d4b552c9e809a7216ab484f4ed0b4b2e6156b58c07b0e65dd574d45251d424b1) (br 73 (pk 8 17 0x4d49c92a3544e89a8e9a7a7e84f44f4750368fa4a9fa1927687693a2962c6544575694f44e9aa352629663120ae6a8d4a6a4742724d4e93f4079284fd13a9e96e0ae26a749671611a95249c82b8c0b569aa961662d2d589d0009fa5a4575ad169355634f4b51a916327a7e84f4b55a49c89ca122122729a89e96a619621a33561890dcd5a96bb8158548b10ed8b0a6b52272a59590b482a96a6a91d4f43120793d2c5630330b558cd58b5ace618de0fd2e4428b10951626a89c98a1623121626aac641858cc323a0da5e8d518a2a4849420f20731e54b14b6ac5745a410d391ad5753d58c8496a4784a48f0794f4b486946f0774d5390e92724d44d54b06f1622c650a7a7e837855c8f4d5091c402e8aec48d55347e89c95117708f2d54b4d45c45acc48ed5441ed394f44d49c9092c4a514d1fa06f1e51d0790b18f216713cb19422ba4d9aa2f41bca54f4d9) (pk 8 13 0x761fa1a912d6904b4e53d13d4744e5350a15443a45440fa47ac69e93611e027b529eac60c34f5ab2a23647b03896a3464db06272574a89cf1b31c7366c39cf1bc2d2d489a8bc9aa6255165cab07704f4292d49b1c30a69aa4d49e89e8ee1322d49b61cb309c9872cc14b3f45a966e382589ea070b509527aaeb9e5981ccb352d8b07ea72166a5aee29a3f48e8c5a7a0b55749e9791ed631bc2a23788ea121424d47919a2ba9e81497952c7481f55d2f22f2a888e9354247b0b51354249b17c3f45453502844b30d3d1da07912cb509e9863d8b187618347430d350dd1632d53d26c13d2d5a311d27ab19061574d40f6749594e415607a964f45f65c57)))) (pk 7 10 0xa695d13d5a4bd96b0790389d20b216a3996228c9314926a142a6ab6ab856c9330ea58a693d00f60cb585b49b00f5ec6556314d3355b03296a3146aa962820f6a58ae87f19556d631414256769c2ba9c84e9fa03b47447455d351ec4d8cd2a43f)))))) (br 118 (br 102 (pk 8 15 0x2be848ba88f9465c41e51109d1e2988ad8c90c94c42544d84d9869491158c354888b2a623155d5342b6cf8ab93e2ae8f92f04786493113e5f851a3eab96325eb683251d2224244441850955c1024d8a516200d97616a8f93661ac6af84f8748f22be47cb519223a23e61ac654a923322ac57cc90c95746646485e95f5852516d1923a54d0c933217e27d712ba0793254d4c4574ba9631af5c4474888b68fe2a4ab0c91660ae889ab11158d5f5254b1a72de2fc3a52f0bb0b329458808e7889496a4d986af8b19830bd5947bd710549565f8ad93e0f2166cc9490b3474b1abea5894826c8f30c2e46197a0fe5589f0b3059986b1abeaea7a09d26c548a714d28c1c44d9aa16626c2fca329460cb881d44954d3252f1ec17c1d464a5e07d1d24f49b07923d5f30c30c4d88317e29a5ad2f18709b2ec26c8310930d5f27c1f4748b2a6216562c7f13105f59c9b97e0c34755f09b26e57c9f2ad51) (br 152 (pk 6 11 0xbe85c93d26aa581723ca6a304b2aae26aa483156353409f65cb28b8a92aba120c553455d654e45acab8b397e0beb0a31460d6558c62c61ace2c632461ad6978be935163594648b29560a32acc35bd51) (br 132 (pk 8 13 0x5f857c5dc23cafb2e17ead8bbadeb884f96f2beb29d29a8749351771951675dd5f0baabe9a8b0aca3122ceaf96d2ca6eab62ae57d5d4e42b45285293214a5484c98a0ee654629aa167314b68978d9abeba85758b59474a721835bc3155f1650ad57c1256b4bc1323097e15a2ca5c8488b91440e44c9712ca3c84d84b8ab2b454825c992e5911710652acc33a5355442ca1d2ad874ac64d8ad8c496d58ca90b7ab69a8528b909f1632d6978ba9d21835bd671d42fd7101716f2fc51956a8a8215b09b55ca89d22c456ca3027d352ca748b1146478b68a89354dc67cb8aae5f8ab858ce92a458d6d47c594a8a5e0ad4bc5f8b107d3741d4a88bb963594e957d49) (br 142 (pk 8 15 0x2f3742e4604ba8548b91927eac21aa9a87e8254b918a688c95754b05999228c5f8548b9093324ad8548c599256c5c8b1ace5f8e58a918b6245c85595f3256f0629ba4fa96102135314568f226a3144a8ad1364c87e8a501d2e4548518b91e4d11890992ce549ba0731362d6d2868aca4c83989b17224c26c9f57cc9068abe37410c5d893324c34bd510c1024b1aa59630b314616357c59a962ae5f852c9b0b330cb5a5ea88b18952961fd5d5242a47e85a8258611927eac626a1a2324fd57452c2a4ab0c58dec19710a9156152b397e27d51504544245671630790b3525513553d) (pk 8 12 0x88a9a2dea0856d1f2de518b10af9ba59d2f05908f0450b52cd5f5741c56f4f459c9e8a68c29955bd2f5440fc0fc749361a212a7487495226c3a454a7a0573a5515bc2942a59504b03f5bc9e8a8b56a08bd19508f0928ce4d97629c3a4548749fad5a9a9785889e9ba25c16a2a4973a41922d4930de5982c4d109e96a7491e054a9a524e90c116a16a544e90c13753d06127a2fa494bb13d5bd2f26d5f0ba825aca2d46e85ab2a9c85495f5251f58c16a2beba8af8bd59539058ab61655d55f4f43f49eaa23125454109912a1864bca5a4a07530ca9344b9))))) (br 116 (br 132 (pk 7 10 0x2926a8bd1730ad5acad8c597d15aaf8a09595bc24cb797709b57d571571aa2d61cf5455f0caaa2b78af96f55c57c67d6f56cad30c67c1ec12cab18626c5bab22be2be2f2bbab69c8ad89304793e4d82f8b89262b65bcc34dd572f535) (br 102 (pk 7 15 0xb2a9a13d2dcd5025ac62c69e97a29225e0e22dc8f0f66acad91f11f5ac4455905ba3e4bd3153426c2848f1ab146989513f45645b8b78fd1462dc5e8a123c2442ea949362f4548a10751ba28455ab2af82acd517a15626cbb4bc2a2ac93e9e98616552c26c8883c96e27c55823d630752dc5589f2f44bc1d44a45757cd54f4b5) (pk 8 15 0x47ade4bc2ca3a81f5a904f2452957c23c9784caa22d2594be9951692d465ccaaeaaf9aa03288e0be2a49708f04317cb507117517ca157cbd003f544bb26c2ecb74bc284654bb356af91f04f49b57c5497aa684989e813d955345056f060a7a14132a5da9a979366e84786558557c2ecb2a5e2caa8857d290b117ab28b485e8a96554d4e40ea9481555f59428454850962a6a7a14232a4d895000b0e1622d4b28bd5bc8f0ad17a0a21524c8bd2d4534954bd413f457c1223ea6a0d958c3644c8915453d0a8a7a59444575026491544baa6a26a9c8649826e89c96515f4f46089c8c14d4bd56417a9c94b2a209cabe5a8b585ba8209b17cc32f53d0c327215f58d3d564b909b05cac65e85bcbd30ca886483c4c316a304bd14152c30d514d42ae5a85d5635045c82d57d16b11f58d4d05d51f2de9a88fa9aab83489929aa89867e8b58b531531))) (br 110 (pk 7 13 0x771674f44bc908a09464f4bd0a097a848908af9591515b54d2822be07557d591515b53d14d0d50acabea6a425bc5182eca14bc08eaca7a4d85184f55f25e2b65789eade5096d4d4c319a0af992a68594994e4132284c88498a706726d8b4bcb3a822a20ea6044e54d2842e257ace142afa7a1675349e858cb7a5ea0847c794e56d0a68fa30c2853d334fd) (br 104 (pk 5 7 0x146388cd0553f41c42965c9fa648a892114b31430d2516d2b23154d1953f4d5) (pk 8 16 0x2d629a524a8aba5040c2aea6a050aba9a83a9369e82bd3d0ad57c1672653d024d5f4f4a13f40fc29a498be80698565c1f4bb1975d53d57c09e9eade4d826d3d05d936a68a894d15a2f5414bc2424d890a92504a884d95153430aa88575632f62baa89369e8a08a695d28424c2856f2cd3556418b58ca68ad04492659a7a0b31c5675b4c315d0ad0a15653d055942142619fa2be54425890ad212957c2ed594f44dc58cada9a544564176afac69e84a4aca7ab782ed3d4bcc326c3f458d3d1490b69369ea525a8ca858c9b53453529494cd0cd07918557d590ac936a08ac96d1835445f407d5957d49056aa29283e95f175504ab94917a0ab31459ab206d2ccb107d2b22f52f4d50913112f27214ea08a6a4a5283f49294a6684bcfd12f19a92992163186a085395f18aa683d84295257d3d2f45645352127a1594f426d4d1fa508b79661363f41429e986494cd354d9)))))) (br 95 (br 108 (br 124 (pk 7 12 0x61a72334988b5835aa21362f416eaf84d835aa29d858c05d514ec5eab26a98617a27c5b84e8b19362a4518b596e6182c94e668ac95129698a7a0d513a5e80b5691429e8568bd09b3549109bb3a5042741ac62a6e26e9c9412f42c66a84eab22ea564bd4f4c34945d42f2af8b196b2ceca8b394b5d5512762a29e84949d0bd09959492a7a0c5324274990c530d515bd1d) (pk 8 13 0x2ea2d4a097a16e5444c86696a172a09aa2ca0a2264b50b785ab2a5ad5f0995642dc4d9632a29d9aa2b213958d5f2f4c30c519a18a1793153730c4845a5591514ec2426199a504d55342625e9413f426c27cc50812645a8a09fa32430c8497a6e82794d14d4dc244a6a6228227a505370a093a4886284ea828481bd7b1413f53113924a35a5ac8fa825c97a27a2dc13abc82a95d2852505527a5a8388b71515041165b8509369292215a494564c4840aa21165ba7a3f4b905bb425642356516b2ca176c48b5aa2a085a55926e06317a4da960c61455149509354e5)) (br 114 (br 106 (br 126 (pk 0 0 0x0) (br 102 (pk 7 12 0xa48a8aba1229e8ab93d3b4136af8ab94b5dcb185589b1675bd6d09d9364f5990a12e468c166cea960a111e3181e4372ac9b5642bc4d80dc635645c85c956a8a4a30611ab4855ab24dc5653b1591662ad510b316d274578ab94a02191a3c956a4a120910dc5250903722cb7) (br 92 (pk 6 9 0x9babe1da5084d8a154457411ef791f5b418d5150426c13624892ac6b489102b8ea5aa7a17b42426c0da2b9561ad52c9324411e5e93b55c14255d3b2d535060ad227a27a1b92201b0dc4d92e06e5bc1cc9122cb7) (br 87 (pk 7 15 0x2221b8b48911422c69e8b4a9a4dd2504f56f1bc8b0bb50416615d1254d26e9282956d5048d1632f65ac9b85f4b6859a7ab489eaf6b784994159d5118f2ee24a5dd6d16d58c2eeb6aba5ec4f49baa29d8929411250a52d63788b18b24c910bbaba9da6a2760b31695bc9b52c344488ab5445a4588a889b2454109baa2a48498bc93b2c415624d6b14a23c914d5090511354ecb5) (br 132 (pk 8 13 0x16eac867d5b0b3abe08d2442cd696255d0bcaf611aaf8b496eaca7617a1265e424d6757c1ccab0912ae2aeae8b1ad22de13a24467d692baafaf215659936a584e86d0d131a5b456ad255c26c4dcbc88f2ac2ac512455105731a2f25f45e457d7d67d4b09d15aa88468bd037574164bca7611e08ebc855916a582b4ab0652ba2745117b2ca9daa24885e96a11e5acbb8dcab22eeaf8a89594ed574d42ac26d7f0b557c57d9f17d5dc3b457d6d58c344b68b296d245510be91a25e5dc67d5f5b5691cf33e11a654b2846ab24889b97f2beb4aba2da2fa47d5f55d490a5a6a5b4a881b9892a2176b6ad216e2f49d96a312544545650569569a85e8ab1635ad6d24541) (pk 7 14 0x2ec0dd592be33ead9630bb95f5a55d0adad22dc8b1513b424c7485dab2ab89293d13d13d282b6ad216d1e55d2ae5a85b8aea6a2b29289a96a17b306ac96309b16e57cbbad20ae02d2dc9e96d26a4996a16367c30aafaba459571e424c494ad9350ab5ed9f0ab19c15949493116abad62d254456525344910b3ada2829e8a0aa255ca5)))))) (br 92 (pk 5 6 0xa58aea7a2ce13650a4a0b74f4f90a8a4a2a2989da1fa2a49d8a8a4a504d1) (br 102 (pk 7 14 0x57c4ec1fcbb544b78544bb2de5955d0a598d1465956913b2a42a5493442fe5349bab22969793b4944ecb789b94d2769281795d2de6896e2942ca5753d2624242d246897a7a08716eaca6e9297a26224a4f4a90b6a962caa8a1233a294438ab91e10e544aba6e2da4dc4dd6514b5dcab524ed13d159262524ab0b1a7a5b89793b2921565953103f8a35453d3b4f9) (pk 8 14 0x4dcbd5741bd4109b94d49417952c9ba4a24cf909b12f22c4984bc8b23c28c912f42fa53458d374949c962628d10f90578912f47c98a162688bc8b5282344504a50a53b4574a081bc630632b2574af1226297a03b314b74dc5ecb68bdaca2caa48a0ab257c26e1fc9b0bd2455d14d2ba07f4949b1a2b489b868abea89569d80d2d9847922ac8125594ec152be8b78a92ac5e49d52c52c284dcab29a84781a92f1565484588f11a5dc979421564dcb10635953915d26e6e94114b16726e0c655a721262ad513b5090379092f4204588b7076a965eade29a52cae89b03fa765bced1510ed52d092ad31)))) (br 116 (pk 8 15 0x768fd0c34844c49d0b2a626089c89b96a13513a9c82949d17b4dc4d4b2abe2c2abaa29d9ba26a4f45a4b908b2449084893a2820b757d3d13d2e42445ca765a9aa1631632eaaf9514f42f41fcb75344f45b9aa3f42ea54455d3b11f4c463c24262a5233eb5ac6a6898852931544fd0308d596f5946acac9aab497506aabe1651d46a8cfb2aad8afade5ad6316f2ea2fa4dc5594a2c65bcd55453d30c29a948b284daeaa487e8abaca988b78cf811e4d96130c5c5653f41425d87f0fd30d7b58d3d07e9863540fe9ea7627a25e5bd7d09d5345bc5caca98aa27685954914b3f410eb189494916357cc301aabe5e84f815d6357cd506a8bd58cb74f4b53343345a8d517a2ee58c58d5f2a21563746a9515d4314af9510bd595391490b9545311891aaa09da2ca57c2bea4aae106b78bb4d509) (br 110 (br 126 (pk 5 9 0x13628cc95342653d26a15626a4e8a306b0b514a4e932a08588b6a824d4282b6ac218a294ab4e4324cd) (br 118 (pk 8 13 0xd62a44e8c49510c55753716516d2caa89562ca157354b2abe0b532a4e83f90e2c2b1ada0492ec51aa22fa13a6aa3ea4826c9505ab5606e51ada31a28d515044e435455d654245289c96a2ba4e4155514d4136bd8a89462d400eafb3ec5884ace27242428ca53153b1570a08924689b0693025d46d06d4d42924ed5103a89aa764e8ab4e426c59d5118a849461612de13a9da6a0153549b139314b530c1568484c94907308518a544ab424a311f1352ce09f424c558452407c6053d5d4314b3aa2559522ae146628314a32ac4d4a8957354c113d0732ce29662ac21364d4d52d51d) (pk 7 11 0xaca824ec186ac836a761592ad610a34dd390c318a5a8cd0daaa22a24e55f05794a3549cab215f1ad3b0618d66682d6a8986b3a7a0aa1569c8bd851aae15e9cab20c34e463caf8afad62c2abaa29da6a156136618294ab3442aca714b3140a50bc5b47119559cab01c5512accd244544ab84094e54862862cc314e9e94b4842049d9492d51d))) (br 104 (pk 8 14 0x494a88b691a1254e4494b7a827e93a2b618aa68628a55b4504fd16d544a907913a13a7e95d16f544a3092aae59455c494fd146b68aba6e24aa58b296d167495512825c82782356755c2a455cb194a2ce5caf62fa5b4b2abe146294c507ca721721729caca524c10af9725b462aba09218a519575453b0b30c92745c8319461aa2a25c8398ab94a06a55c8f972608528b90b93f4a89461aa14631ab3aa25749d16718a146a8952a58ae8519575453b0389822aea88a95242ec548951aa12a3554b0fd57428c354fd545414742b6b08204c51614954b13b5740c64eca32ae32a5484a9722ae2e5255444ecb192f5340c36656d157574a6a5229a5742156d07159455d51524cd) (br 106 (br 126 (pk 6 10 0x4a96d2824d44b8504792d40b391e285634f46e4b6aa24d4b905283c9425b54d04a95d2c2b194b4f4a899a19912a0a12e5355440a12e49716a2ea9a8648b95842ce5caa2a58258ab5051d) (pk 8 14 0xda0da528a4a120d48aa368949512946344ed5747415f4ed2913b129276aba6a01f5fc1b4ab91aa4a122a20254d44d55155c4d49d81aaa236972608a884a4bcaba5453b07126a5451d0afa92292a88a89490795b535424304a886194a292504a8860d3b03530aa8825af25245bd414d50913b16152ca49410955451d1b40e2b69510a8ada11a949414242aea8a3a2493a15d4a40bb2cc8d0bb58c4ecb1942a494d012ac214b5851d16d15f2f6ae9374a44a41663591f5b4176cf91f57d491495355702c29daba5d52929a2fe2ca46846abea48da23a494b394d17226e4eca6aaea899a14a27a6185099a2928489d89d8994246246246254b1891955b55d5245753b4742ba2be66a9216d0b53b4a4252b6a821296641454b17b163166b693b5753d26c634082a4986294296b19722c25242c2b69491994f5293344ecaf96d2824a5092340b44c8ae9862529d84ec94aae52d094d4b5)) (br 168 (pk 7 18 0x2ea0d29e841a625bc928525091f2c6823c6316f5d4b28c5171494a68af94d2cab38c59372ce3583151d5745353105390ab986549db7e4944c4f90b1abeb28318a6a6297af60c62342748708e9523e4ab6347f1950c356cb9829d834bc0d6df825b064bc61ace1022e415ca91920c65f4b2a623165584d986b79460aa4c41728e9927e8af9090beaeaa493b29a4c557) (pk 8 14 0x15d4240b90bb5855749431433add8c51b508730d670c358d6d4a459caf8e7ada2da5a8508d390a28cb08c13145945a8c54755d4ec16ab389498a16ab682145a8c51822e56d2caaba622ca2e2594fd0b3986bd8b28bdb322ca4a4b51fa0b56acc357c2d6cd97b0b55b43f4690a31fa6189f09f0baa5261abe089665655753d1b12ae2d47e8c50211a355cc68c096a2be204b198a172324fd584164cc8ba8fd2cc594b8ace16a67d1d0b960414a7cac69e8af9650fd2ce3143156d2c6b0a4a1992142aca516a15660c60d3d2ba2deb8af63f42da8498a98a9615613ab181fd3132413ab69752ba0f226c13cab98a10e33ac694a9a2ca5fc5843057d5dc594bba6e2ea5942757752c65421254aea535571751a730c186baaee595630c919f1755fc2ad7752c5fd630cab722d44a57d2c20794a57555d6d0c92fa1565f58517d59422c9496a17d274b28bd98d302b0a962124a56313725252d5757d49)))))))) (br 112 (br 87 (br 156 (pk 7 14 0x18ab18b694d56c0934ed5d08f9fa3161ba4992919f0b75a4c6a3e6285a462a3e374499eaa68628fd54411ec28c3a9aadace09359c8f9632b62dc1d4628ae956584dd1692820d6ae9632b67a83741cd5b5fcbba6aac847d670c558c47cc68c6a82ac87eaa21bf2ce0e6bda9a524315512acb0a5e12656d3715d025529534ac97d16163d630f516a29a565292fa1bf5f49359c32a508ca91e2d29b96156d3d) (br 168 (pk 8 15 0x7508fad228d4d056a7a27a2124dc91004a8e14259d3d159534a3254dd0a11561564884e9468e8a08991890795a5853f45cc1fab4a822c2a681e46e8bc9422d6a4850ad21ba2858d4745e4b4a9a9781048d15a284cd1472de535590a114d14923c37479126488c4850ad27ea7a6a8988a316919d2da5e4911462e2c6a5e08d0b25199a1925a423a4ea5e56437e1e5693354d14d574c50369fa15b274dd04a8aa568c7861dbf5ac63d5b26e15a2a56f4f42f63f41aca30a30c93f57105195a3745e4fd6556f0488bc9fab791f00f29d6b4bc1323556f56535) (br 177 (pk 7 10 0x11d05ba527a8a4863c491aaa693d3341eaa09491290bfb02a483595b31e31eb0ad29e96a2f62825ed591594f45045045056f56437473cd54f4910a72b612a3146a8da668ad8c4ade0e69d8cd0b7ad65c53d2d55d08f1ef31eb7823c015290775b4f52c45bc6aa5e2b69d8b08b3a5232ab482dd293d4334979aaa682a56f0adafe2d6b7a52252585694f4fd) (br 174 (pk 8 14 0x13756c584c4ade0a1475471691772d4508951851aa2b4fd0e78b21aa848e1ac28e8234790212d4284648b33f45f473cd52c28ea761fa98811e6aa8e1aa5dd5b07a59b6245ccc5ac2316e7adea081223c9693146e85e4792d26a8f51792d21aa948c92c2374fd5356715b0a10bd15a284d551c61c5a4355090c558547474988508792d23146aa9a1ba28413a509aa0871ac155472d54933407ea693106f2924d57f2ee2ee0e6bf9262ee538bfa6e0dd66c0de489091ba68d7f1415dc0a1355295ed471792f62d29b93126a1ea35472d6b5056f56425229d6b0d512629d7f0bd8de34ae78dd0b4b7e49ace1671bc164bf9354a4b0ab628232a2c210ecda8205eb5a521aa1eab59715a41aab68449eac486a89d16e335595bc2525a405e438b76246245bab2b78cfab69b8334950192921e45242cd29164b50fd3d42643c95935411ebd89bafe11eb7b4626e354dd0caafe59d6151d3d) (pk 8 14 0xb380d9672d42c2b3a820d55653516f2fe61435591195366b393b05a8f22a53116f15616ab08d550467ca3854956166b08979aaa485bc988be8ad32a94a8e4dca48589527a85ac5699a5847a8c69aa14117f2b46aa520f2ad80f9475844dc2cc9b9aa585492d53d00d65683a9422542f27a96236266a8e9482f2508ad12a655670ab4bd310be9991aa63c04cb0ade162adace4bd4117130a30a948d507a942ad85a8d55853d3f411a2acca8a33342a494894b2a7e8b08791474a4c5095023c8d2f5291920f2254498a3a7a2c4559524dcf5079126334d553569))))) (br 83 (br 143 (pk 6 9 0x2c627884ade26aac89a9473f41ba5453529aab80eab4a5e54851d1d3644a4475570951faa88b586c8bfa52b18b19875a42c694aaea6858c95524cd) (br 71 (pk 7 10 0x8d16129a2527e8558949591e491254474ae894a9a0764898a1910ec4c4acadeab8ac813d4d26a9786149526a3145092209aaa2b79473f431e66aae4e80ed3b25e51c51c51c0ed3d5745a5590a13340764a8c51594d5515bc5646448d55ca3) (pk 8 15 0x1fa2c28e8275512ae9a8f51292626686689d0f536451cb0ad226a624ce9311615a4274fd1b2a8a7a09d4f45046c9ea1469aab21fa28e136ab80f8aea8e26aabade0021529aaa25183654707ab0eb4827ac62c23123655d03c89d28c6c86c9faa88488399b2b1ade9e813d570dd1eab789a80f9574e4b490916951c3149a8f52d226aa8ade5184dcf509e9eab79b2ac8de26a2e219a3f43f451a3a0dd4f47eb0a19a2746c98a13a13a1a562d8f05f504a30c93f5355bc34a5b43f5855bd47056a7a3f43b4c51872de2e454a6ab5aa209d1b2ac89a93d585390b092a12a9e8a89fa53428ca394d315690a8a9a23a31491185282534fd0951ea5484094d0a129a4a8c536413a9e839a9a4dccd58d2f))) (br 91 (br 143 (pk 6 11 0x17d1614743d541292116a685243758c5353911d01f3346a86a9faa880fa6a1511cdcf06a9b23344c4fd26a1b22d49a8f55056f) (br 183 (pk 8 14 0xae95107315d2a25051d12f4d40f227a7a48828551095504649fa2820de03697a3a2827e8f50791222a24d80b4a11364e84e9ea9e9b20953f42b47ea6a3d4a908f09135406c9518a09e3149b192668b18be96d2c2364254b0aba2c2b490959c06d2f0ae89b1e4284748991523644dac612a4ea7a15d06c4d89d141425472d401a4a8c51470d54f4911521aa314d90771d21ea978c08d90f55a44a55d4f44bc0653d51cb522c2743d47e96159c7492f04e93613a5082b8f29e866ab20950ac1368e93a22c274c551c12a6484e8953f46683785649d4d4c5544a3) (pk 8 13 0x12913d5744e49ead258cd58ac93d17727a2eeaca52a3851c5349eb56b481e4b54e46ad0909d14d3347e93527aa882d53d0fd24d6313927a544b184e8d96ac2f694894a7a5454713d2a2adb9e0792447e83b8b38e627a4583a45126cb5059a7a6c83984a55b26ccd03c82b53d2d4668e609d13c7492606e4d8be00726c6f61d5f04e53d0352849104f3f44587e8be8b893958cae8c39635a53d0ada722ba5a53d59c0dd472d42d2a68b4a3a0752445a4954f47e8ae8ae9634f4b53348f17b0a686edb813d7b5452f))) (br 67 (br 90 (pk 8 15 0x57c22cf54a41e413d1d1fa4bd412621565847aa924dc2b608b13d5f6ad3d0cf813c8f4d47aabe26a4dc424e956c09eadace16d65cca8afab69ea721095045f53702796d5049893963c1293f413d690ceafa9ca7aaf92f08ea928fac628e59c18b6ad3d2ce12913d4757d5d01f11d51cb1b6e1163f45b49aa1217d3f43f56d58c01eb08dd5742be219612ba2c2056af8988c28f22e44caba4583c8c29722645844cb124e8ad85c98d5c4a08c6ac260413c5c8c699530a94abab1a7a3323d459d1d03c9165841e59b3129e89e96757447494a12a3ade2524dc9c828c8f4d46145dc84a6a748ae91d11d2baa493126e6688f98f59d57) (pk 8 16 0x2de1852546f4f505f4d41364691ecfaba0dd2546acae9ea06a9aa7254413c6e88e90906f11123d5d2724a8ac823d595743029eaa21429ca6a48827ab18a0ace27aada7217225e27a2e56f4d5513f426a4e4b905ea6a2ba7aab20f54e4a6aceab82b51d1632725453d00561bad255d1d1392d29e90680f956284378ada7227467d63037ac6b78b194d142ab9fa4a824551017d9f57cada720a13a5574d406a9e94d29225e4f5390379fa29ab3aae7a9520dd4742753d02b151534056b18b496f54484847aba3682795113d5bcae9221292ba2c6b4a9a16179cb7a7a544fd1851fa11e57d5d0caa52a6aae4a99a0ea51c67c7aaae33ead84f55d0cd1baa884a53d2b255c13c5680f85ca7a4e9595453515902f27ac48ae9fa2a44d5573d56f03164ea6aa89474bca3)) (br 90 (br 171 (pk 6 8 0x5b5291854e4146be8beb1e2fa9ba6a0b18ba9c9311712c24c45c5094d4e909ba76474354b695d5249899a33e4a49884a58911f5f43d58f4e567) (br 174 (pk 7 13 0xd6302334334c0a6ead8ca971137335632d631234adf9951690594f58d59c73c4a57b19959d4719517b5ac2e5712d20b91324e8b6b0ec48ca8c2b4e136b096b1a7264584b92d26242c2378b1b4eb3a823363346253d51d6f18b3123124e4a493a2924e4b4971015625870e7b522f69cac62522d29e86742b524cd094b0e0d69e94759d5f) (pk 8 12 0x17a2828e8cfa6a07a916a39370f55045bc17aa38b7ac2a0a3a0458f2b7a62187334354a3a5e5847aa922f633aad8daabe5845bcb094916d56c5b55f2d6458c783c9ea30a4a49bab60550e49ba9236ab0b0e9ead21812c232ab896916d0b931ab886c42c56b65c13dab5a55f4f4988ad96721227a5f44256d15c4f44f55b13d2dad599763c2dab38e91714f45b5095bc5b52f5042b6d385a53d57c8fa92b1856d6712f2ce0b9614b0ab67e8c79ea074afa1d2b0abe2525b4b0ab69a833e35ac3afa30e2527aad209d24c195975b55f0cbabe162beac630e39ed99612f6b384dd2916757d5b4f539))) (br 102 (pk 8 13 0x2788f88ea1230844875089212339361661249d0544e9254a31620ea274488ae9612120da23a84a8e1695351f254588f206d1ac07ea895d2442124595a06e06e042b495923e3c9091691512928f8b4a8e27ab791628c952ac2c655d491575644f47e89babab49090310e629a29ab49571293f48b14d28c4e9096543aa51d290b1a7aac9490acabaa68ae91d159535510ac86e1125251d07126eae84d8bea8ea6ad21494745a4b78bda8eaeaae035a9a949fa6a942161574212b093103c8baa88f94741e4544e909b4a46ac1acd59632ae51d2926e58569534c5) (br 81 (pk 8 16 0x4e53d097a128e80f8b79160aa4740b2c794725e5bcfd1291fa7694205e2dea882aa724685746f00ab4a7691d1e40b47e87ea721fa3c93a01e51c8ea124a811d5d08496151c989511474bd1d097aa2252b481e55b35618b59d8f25e9ca9a6285358f26e3325f4b093902b94263c9bb3ead81b44a94200e568c50098da2f25093a5646549e9410575655d5bc2a25c4a11bf2b62859f0ac8aeb7aae9a84e5691ab1cf59d5d169050a7a4e83c9895656f16f55cf5) (pk 8 13 0xf92222725c8a0a1209553412a1a8b94d44e4f556452456422d511729a93902a972504a39fa27259c4e5635352f06a9815641a49a9814a4a48b91591815245caa212217b574f54e4252b1858d854e4fd4f44d49e89e8ad9572b29aa722ae849620a1172628ac9ea29a151355110a12a22ba9ca7a11104c0267a93d4e44e47a8ce5c8da26a0de30aac888aa26a8d598a4889c95129a2ba2ba9a888a9aac87a962ab847cb32a258451cb09721a24d4b10b7b562e52f06d30a5449ca7a7e8f2094842628d51413d418a3c8bd9573d5591510ed4e426e9ca9a9787a9621673d53d04b16229a9793d3f48d)))))))) (br 116 (br 154 (pk 7 13 0x1e216130416a304dd0fd5845c54d3c53b0dd06a976ba821cdd3055913717b5ac5ec6ed9755c55cb582edc35ec3749116b2c27e84891ec787b46d0f1152ab89109f1927eabe14625e78a620c95ec2ed572de28c0f49118215721cbd9baacaa22b20ab24457c975442925a824d5f25d574242ae7895b2ca15727d610210871565d94156539) (br 158 (pk 8 18 0x4694d18f4ec26c11aadb1e4bd6309da5251c142295632d2a69fa17a0f10ea4d8bd16f2344a4a118711a5a84d83896a09e4694ab1abe2c6ac828c8d2ea033912468a12955112f1655bc2d4a915916516ab1abe2c65bc2a45aabeba8baaa24384d88f14a1f23f4488a51e423c5245d55f2429496a5b8b294d1f22caac9210ab1e25d44dca55449f0a0aca2c6102b794a14a26c2947913e6685289f2f458c9d828abe12f25c4f9322625e96a6c82c4a8ac61faba87eaca2be5a85455927cdd17d08d08d5358f25e1362ec6684d9652d2488e784a49b61cb50a109089e5a91a0b510c4682d4430bd0b54a4bb26c9757c4845a49108f16911a6ad5f25d510668c38d6a525a82795173c3645a92eaf849a5e14165ca8ade5b83c55f15f2dc6c80948d01b89f33426cb557c245890365e757cb75a43344885081296b27cd95453b199047abe2dd6304505bb2aaf96b0455bd51564d5) (pk 8 14 0xb189d963524016558874e4365410c909d97d2de98aa212e4dca8a922929c941147163152a493928231e57cb7aa2ba9da09e5ac1764b9aa0c913c7685b99a9489085d9aa21c2826a8cd2dd2f05ba528f83c84585a49b2ec26c913c41362384d8f20250554a49b2a25086555b23e4689796e6691e2221574457505ba52b19510f1175375395640f288845aae19ab18ab8339565842aec79692c2478d7a82a885fcdd4e53b04f9e228e5ac908628629e2ab8a3855c79314a88a391f2348f16b21c5b99a12f15127cc53653153451c23d4d1a72be0a147caf90e11a5b85b8cd324485470af97f192b29634ed290ab99a5445443c56300c4bb28e78aae15127cd9535310b1a9a29a6ea7216e1e29788f1652a29d931504fd))) (br 108 (br 120 (pk 8 13 0x7927a6ac1e49ea8e13909328eae862a9a9084685d9361692ea7aa9a2f423426c599aa2f5594f55f1670a158c58d3103bac6136989761266a857d4d3d4544fd09c9ea2d4284d50519365ea7a1522d26284d8c52ec7aa4a1753149ea8e9784e55f050abe2721eab49362a456490852a62262b598a2821732d662a62a8a9a24216a3548d0909763343c9361aaa884c48b2a2262b598aae8a88a325e4e4a09fa1875a4ac94116a2d22d29d83f56b5445a425e27aa2ac9aa9e8354c927a50422d4d4949f03f27a11a0925484694225e6684849886555158d2f0278e24f98a0be48466858d2f544a500e24b8674bd634954d1411572ba58d4d07e8be5283f4a6a5e30a5353d4949905f0fd294534c52f4a7) (br 124 (pk 7 11 0xde276a8827c4ba7aaf8ac853aa24c4929411712be2ea274a103c89e5c46f1ba2f53d5bc0fa2f5250cd1ba9eac219a13e6e85a49f0995bc27c5babe13e6e84f99a12e5ea7a15f5642beb48afac65bd3d4953702f5594945d45d85d94726c5a4ac81f461c50a762f56926c9f04b936a883e8b3163284b74f4d5) (br 110 (pk 5 8 0x13729a5bc4bc3e93629a1412056f14d584fd18a2de8f8504fd1415844e42049b13927a5355f4dc9f) (pk 8 17 0x4c88d058ccbabeaca7a11d5753b1632baa088e93b28218757d3d29a29a4bc224cd32422c47413d3d29a3c810921334a107d1660f25086f25e47c9708f9762424ec474aca7a09f57d4d2847116925e25ea086249f14d0ae942afad29e9fa16950412a4ba7a28e2ca9ea42468ac8aca9a4bc575213145a41744b89d284274cd0934bc574a48144a14f5212dcd512f15712a4f826d3b08d5c456cbaa9a11a97af6139534a905093e12e9796e13611a342508ce2924e44856529aab826c7d18d13a4f4a689b1525092e1365babe15d56459539175534c54dc5049c89ca4215928459a7a13e2b28e89ba424e416426cb32ce9eabe1594f4a09474bc5049ca3e5c8484a103f05513a13a4dabe1424ca7a0a54245488493209e4e84e8cd26c1d44c916a382784ea5e28d4113d2821374845754109b4f49929d6f)))) (br 110 (br 87 (pk 8 13 0x4842c69e93713d5bd8b05587e2746aace0595951f03a8a528cf10aca424e4a885753d0a4ab2909aa1495b41f5392a252851ca4a420bd5b4a6a727a91a2760993d49da7a2e61466fd6f2ee5ed5909117b564276519e2a882c4aca760a11ccb0ab69ca6a1470a3b2aa6a42071124565211462b22f55d4e42eeac8acaa29a89a85e8ab4e4f931414a4e8d515613a3c45955b2ce25e59d511655bc2deb3aba4c85453b4d45c43541ad514ec142d489d58c4ed894f41892c22ac6aa9a51cc948414a162b68b388d14a5b4f553459d410bbab69a814a315630a52dab3a9a26aad93a316594ae8314b15b4bb8b69652ba5453b2ac4d5614e4fd) (br 83 (pk 8 13 0x9b1ac655211fa27651c5d47d06b2340de3ea6a2727eafe0a33c43d49d17b28e0fa29a4e8cd58c9b17b2a29a85b55128e7ea5e13726c0de3e890ac62355112f3f45d4a8837997565355bc13cb589d96b2c6bf8b089b935564a883ead60a573c50473c9d3f40ce4e824c4f0ce3e936b1a5e08d4f40a64daa21f213624551504575350a88be122275413f56f62c1ea7896f0408660ba3587b12229a668544f1109204a31351ea4e91a2a257427297ac655c58c9a87aa82b79fa5087884ed390515bc7e9461922c69c8992b20cd13ab1a9a1faa3a5e0fd19a484849762744889927cc50fd05191a3144d4fd2743f43f4912ad1f) (br 79 (br 143 (pk 5 6 0x28e504a4827aa209e56457cab4e45d4535590bb1353047e8b535557) (br 98 (pk 6 11 0x2ba2b2a8a6a47428d0915d26e08e3254d48412a0da978a6a425d8484f1274284b50529da488458238772ec5285293b244a31fa26539) (br 197 (pk 7 12 0x3321fac4a7a0338339eaafa7a9c8b58c3abea88c395129a908cc98100f5fcbb97b5640e6af89bab25ad9f1771215ac06d3d5591892b230e275394f55f1211fa27ab5aa2498054c395d29a4e44255157c57c5853906253d57cc7aa29d85444ed3d1872a29083c96aaf926d589796b17312f5ad5113d04312f61d5157d97) (pk 8 14 0x2ba4e4a883c9e22ac6acad91d5d42fe23ab22b29789796a29a29a9c876aa2272574a8ab21225452f19a2729091a31e61c2424dd9f12163c3557f56c2eaab8a3b3e272bf833aeed98a894d17f13763ccfab616aa3af64d8908a8a8226a9c9fa1161575645452f2743e44089917a17a2a94615d3c4979222d43c4488cd0792d49b048ab24846691a2424e4fd0cd1492a2474a6a42d78fa0f54e45d54d1392b29e8fd05d5575653513d15756551091024aba1daa89211fa608b535419c0cebdaba242ab8abab22ba5243d53929a4f55f15d0cd5348d048959574ba8b54d419c9c89db0ea8a6e04361c1744382e922334670cd28e4581dcc12a212a488669160860d69a88b19cbb2aca1)))) (pk 8 14 0x908810811fa588990589764e87c9392d43d45a85aa6a16a4084f5591362349d1350f14e4fd2844e4a88a8b2a1fa2d44d92615c6256f62c56c53573316b3862d4109d4f428246ada2420ea594a354413a265413f4142ab951157157274a8ab29a83588d06b334d589c9fa0cd1acb504693a12a668458cd3f45249c93d2d4a1090959274534cd16f2d58b197173316cfaceaf8be28e316d586ccd197351d570aea422ba9b8388359369e81b96d50455cb28b2946a883e46b2a2565351fab78de14d57c17d6acba8ac94262d5f1ab32e32ec58a15ccb3a723163ceaf819cbb5ad5119528e18b5b5510f1151284b3a12b7878890aea5945049c9fa09c936a096ab1a5e0fd2a29a85aa8204762c3d4ac851aa2b784e4f52347e93a11a3f411a244848b55056f2ad1f)))) (br 120 (br 104 (br 146 (pk 7 9 0x2725445bc5b551504a684695f1512bcb790e16f29c29a3895e2f6534504a6aa21513b4fd23c29a3789d94d2bcc528c574b489490e2bc57c5a4c515e9b876aa218a234538af08f18a2bd29534cd0a309d1fa648d50b92f67687e87ead232aa8a821bd584649b904898a33569066ad2a88f55352f) (pk 8 14 0x9d2f4648909322da5284ca9a2b2082b69210b352457c55cbf884abeaca722c6a081b85399a4bc51a9a4685b52929a549ea13b26e9482bd2108f2be2d257ab25753902191e2bc2bd2917f09113928ca395eac8cd08f19a16719a57ada33eaca422b212923cac96348466abe242272545631ea97a9a628ae838a922a2a08235595344b859d4d2a25792f04ea9229223457c975745785794731463caf84798a08d4bc58d5f56456c51d592bd4d484d501528221c2a26294629a668544c54bced179062992a683b52f12125e5e856c2344c9462c697a9a7aa722c65a423d5d08d3545b4b0ade14d3d52f504fd)) (br 106 (br 87 (pk 7 13 0x184ac8bbace4244245dc84aceae894894ab2b7847894942ad856976169094a7ab78932cc56ada11a0a14f4a6ad2a88218b4a9a15d165470a6a52504264909265bcb315d0949ea9e8b1a9a2529d89daa2509fa2122ba9d8124bf8bfaf65a55d56458cb48b18f2a695109d922928a6a5e17a5740b2aca8e2b616959c1bd475654d484c51372ee5bca885ad3b2b25453d1514bd35) (br 75 (pk 7 12 0x58c5fc378bd97f26d5d07a966848508bfaba9a8bdaa22c6a0851c6f125424a894159c136948a3afe09e166b6abe15f2d5492b20371fa5984a4fd2844ecaf84f26c0dd595a457c65ca10b51022cc5e810c8f2ec5fd5b26d6304f0993f5514f42baa38ae834ad29e8478b35240a12fa69cbaa7a18aa6abe27ac7ac629229251d5d0a3821942af89b53559484524b490916754427a5345e936284192a698ab187a90951d2f) (br 79 (pk 8 15 0x27a12292508b68ba95b524a693629a51cfd16119513a51cb0af615f4a56d1ea15f5b5494f427ad1849b165d45356b1355cc2ece780fb3ebf8a0aee2fea38a38bb5ed591bb2da2daad94715b49422ca3975534a484a4a1094abe252bd82c838a52b696a2f629ab69229e92f09b8d62eaa694109b4f5595a42d65a53d12f424b68b58a3af65a5595444244d42f69d9512cc5449498a4e89a8358932cc4d4a109326cc113513526ca889a98a5d809e3596629a508bb092a765245b4baa9a4d884aa229a7e99aab8bb84d8468669367aa922b6524ae845ad29e94d05e89d5d45245dd475745d45754717555d4d56521) (br 144 (pk 6 11 0x1630b1abe574be87aad25853d13d51c5ac2755f01f47b57d63524164644ba98557c132afb12176166d5ad22bea4a9a2be51c5d54916317957c5e54715f5255d0b197557c6552f53559) (pk 8 15 0x5741654d0fd504a89611472828485a53b1515342baaf8abada2d29b846a8e2be11a59cadac616926d6d5352909b2be19f23529524cd16b15f5ec316afada16b2ba6143f57557c57d4d58c15d4a4fd26aa08b1ac22da2f6af8bd8ae98514d6346357b57d6352405e534a10551822ec4a4b52342eca685355f22c61ccd8b1a9a488c78ce31e1291f4a6abe279361822525a8a69427e87e8505b15b56f5a44ecb78a696d2825bd695453d18d179244ba836ad60dab3835823acebd848836af6a38d381b4bb32eafac626aa88b594d06b2824f426d4d67d6917528e2be5ed5d15f52458cbaa9a5441e45d59f32e9aaae1694dc5a5410509229e85d93d4d56f5644d47a83155114d5a55907ea7a5642645e87eaa2a085e8ad1425654d58d2f))))) (pk 7 14 0x55d252622be5345988d09da4a262ab94d26d291294242be5a8ca8ca98529aafac610957d5725e5444bd7552451c9284a4b54f451d3115f5340751c55f5245bc598a1146a88a49514bc870949661927e8ad94d14929a4c55726c42451aa24f89293d129534425512925384f8ae93700951c5d54d14e2ba5349f4a4c5))) (br 118 (br 104 (pk 8 14 0xb092915f5742e44e8c1252a394d0fd18a13a46865cab1652e48f8bd95f08d3d4574a6ac64a92e23e33eaf90e9c854823c8d3f5410790792e44e48d1cf2f6af847adea8856cb091e29a8f8254fd18aae83791f11f2a41e4c555c474a0ade1564ec5056f544a30aba4a1652da294438b957c1c40948d16128c529650a33148f16547d392c421cb28bd1655342a4a48c91726541fa929650fd654494a321c12e4684e8f22a46494957c58d4d544594594b6aa252414a4e937535394bc2a4ae854a4a25e0f27caa2156a6855d1d2a2a48b694729218aae94d4a4cd) (br 106 (pk 8 13 0x26c57d352a223a7e9090950478f2ae8628fd2c208f1e52951c12a47a8212e2754d0a092e212afaa2b387e86089d3242e464ac60972ed091091923a8a8a8e2a23f5410495245454d4bc1767c85d9722be5b4b1aba0af92e9d85dac67e859805b1659c5ecafa76004a825ac5d55f4a44a56115f5244a45c92eb196a9e85581f24449b5241b45b47916d245292d44a4a494215f574665251294f457cb19575248d0a10ae942a69fa136212468a154416a4d8af8118a14a54715f4dc9e84d82352910957d491094dd5706d5342c2949fa1924255127ccd) (br 79 (pk 7 14 0x33e166a38a3936136b684d85aa922ea9eabe5341424754715f4f4fd19f29a6282359d16a11a598ba98a2125b462aba5845851d262182444655292c21525b5755243f44c4a1192a68a4857d494253755c11e5357d1095849b8509223f4534b0aae28d51) (pk 8 16 0x8915b58422246a8e2c218a16a59ada2ea7a82b9672b62c655d6d2c29d8629752c29ba522ca2c29da4a2ae9885a8a30cfb4a0f2468a105903c97d5bc9b0ad936469610509fa5d55f58d291f29e8558ba8ca9fa508574a12ea62a9a11f5b42845aabe2f60674dd5f23e5856303cada2e24684699557d5752430a5d4a112f524244628488f27caa228e5842352924a0b567c1b5631d732aaba925342d448a7a2ae2344f42448d2cc2de5189294929a4c488aae4dada23e16ab784745d54929a8faae54847847aba15d4a5472622c6a68b18479475bc2855f05f2a53d3f455c518559662ae494a1544871470a35443147e894942252424ab0a8a1228e4f529234a491e2ea57426c518c90a32a54d2928f80ea51aa2192a69494bca7)))) (br 144 (pk 8 15 0x1fa0b734e1674255f5f4655755642f4ac96f0fd19aca95f5942f46689d15e1723142749b2ac26c9719f1e4424322608ca93a335a3356afaba19559419ab2aae1092c6af8b70b1adeb28c484e8c5142af8b75d5590790af28412ec493609d23c27cbb03318a31a5098b25d5f0a12dd5d4dc59c2647915626c5d4e793e2dc664c48478ab0f2ba93a156284cd0d18f20f2b3976050b46ba821ac63464982747913259cbb25c2522f4af0b727c25cb3abead84d9651655bc2ac5e92932aba8c4ad2a38d496902d2d2c4aba9e85589d19a25c11e5d8669561824b93615723c5d8cd0752b65791a13a5a49788d2dd49) (br 102 (pk 7 13 0x6d2925356927a4d80f236936558a3816a9a29a4d9572525084255928e12aa6859a9212a2ec534a155c2b29294d2923691a1292841475a52924a2d2a688f8c12ac6d05ea125244943254d292b491a4f8b18a394d149325691425784a95d14d0b4a9a4a8c90b4a7a17a1955a49f15ea6942949fa169224124578fd324b7) (pk 8 13 0x24a762ce5d54726a26aa09490578da12a2dc5794909a9491e4a08da4eaba1362dc9d857d3b4940da9da6a2ba5d5493049e84a9250974d4a4827c8d0a52fa3c9674246341dd4906b4dc26c990ea0d65e8ae8bfa6a9d85eaea59cc155c252b381ba6e16ea09490ac8f2504a495e11e27c31a9293d28412e5f456d3b494a48da8974f49b04aa7a5240924aa765b982b489d8574b48f2a68b48ab9692542ea4aa8e4ed290790795a41764a95d0af5bd675049a85d8af095132a0822c4f8af28451c970975043c85d972ae84d8c695d2845744a95e2ec1644a98212a574b95a53d04c89d059325414bcfd)))))))))))

set_option maxHeartbeats 0 in
private theorem part2 : ClosedState 279 (0x22000300000080000000000000000000000000, 0x808080040000808080008000000000000000000000000) :=
  br 91 (br 159 (br 203 (pk 8 16 0x1ea3845649e9754a43950d1751162cc384b90e1435b312921ab983cc70a1ac196f07a9aa23a0d50dce516f23a434e15443a643829b9627a2d29c8394375d5835643d460c669de1a63345a84548b3bc14ce512f3d439460cef4948757d8b10919a3949e9791722126542d5794344f44bda311d5e447497a12b788890962c4f486b0619225466822a7a0655941e5792128684f50d5cc0c928d252f22ea2ca5e52f68c79832472a5e84adea88b2a9218b4742053d1792129489e9721511e44f4b521286abe75862d6d2224941aa4e44e56d22a36e16a79a1a665595fc28c28c1b28a859a1a504f3115445595bc19a79abe9d8848334d55d419aaf8669b29283045aa7a365391110bd1aaba8a913d3645bcf51593069d8871390d9504b914124a669de2b227260d3b0b13d49e8ba8a0a4a669ca19a2224e51523a0d13549c85a9629e9c2102494154334c52f2102468b10cb5ccc4a5227a494b93ad63) (br 211 (br 117 (pk 8 13 0x9498923a3564349e8d5a3aac8b69751895745d43655d4354d18918119b21aae862af2a68235bb494ba8d2a7ab08c4979212604a08a68a0af23122c5755645045054d5b40dc234588e12824586692612a18a6693d5444349eab25cb062f2322bf8ca88eafecd8bab46282c181e51d28236e475111891794745e5415d55908eab227a5058305f9161e6c18bb68d51141179179504c4a4a4f5615bc5b4534b10ba902334aea821793945d4c56244f44743946c8cd505250a74445657f5bc2c4a08dda4a17abc98914d315610668bf49428458a7a5cac61611612d4d99ab0a608e2349311d31675c6308e8f24591e2ba10eb78b92c27785850916a23a23a628234794348b2fd5f) (pk 8 13 0x5042b26a82fcd55ac92855abe8485381bcd92cc1666ab060b58a12ccd528caf9ea25227ad88b90fe1c23d50f1592ba4f4b52ea0cd394146499de27a4340762396216179d413858b1091ea2b2778878b538431670b124755f0e1172c196f21c4a45c8a099a15d4f4524cd21e6a8d91390375245752928228236436515564282949ea07d03c84807a82669ca1412d40fa2b86aa9a5055903f81e43c5a962474314474b506c81e598a73341b26a82ac8f2d53d3842a47a91d17217e0ce4199a10a624708cd15928232c22d7f5bc3856100793d384ab2d45642e4bf0b9334d93bd63)) (br 117 (pk 7 12 0x72866a4a2be9e8c58ba97359415c2fd8b58cb786693d29aac8d190957d290ef31215a2825eaf219a6282052518aa682522cb169eac219a0a7335250a74f4b90b1084ade5cd6513d624335411a51812f2b48ba9695fc0946c8bf62c62d73173584395415342d48497929a505590bf57d0d) (br 177 (pk 7 14 0x3765bc33415c7723e6a86a83ba5e334d90294d918b2d4494a08a09592ea624b5354b7a3a1b25bcf511d27a5c8b5833a820911652516a669de0579aa282669151413654d14129a8e85acd90a12d462d6918b5853d3845048a92527a33420c5f8b306f1063bc334bf2ad8b0b5ad24f453466afe19a5f8a4a3e948ac8b2a821a55653d5bce5) (pk 8 13 0x434b324a848a682e5731595bd1d3bc23e6a88a9de2b25ac94a922d65cc314488cd3554d16b4bcf50e11de0e1434385615acb981e686b065cdb314d23a10a14e66853a2a4745a88a9de70828ce139427a5d4a4ad6564b78b93d58b21c1aa208b119a1065182ad6b2de10e6597f062a525bc8684a9563bab21022b2b789799629abf815d291723665696f1dc5651f3d421a4584397f17f47ccb0992822b456484a1a2be8e93d1dce11e6578a68c8aca0ee29a708ef5841ca45486aca212b4ab231a18a2cce506a97a8a8b086c8ef3554d17f0d53850d07094e1c229d7f0933bccd5ac43461428d915441413850d0b59955fd155656f16b3461de68d9157c29c778728559de2823b9aa0d52cd150558772d66aa4a1aa1ca59aca22ab783b8b794d3850d60d3b))))) (br 151 (br 177 (br 219 (pk 8 13 0x14d28208f8ce669aa0c119aa88458cd4749a93d0cd504b90d90d922c214b511d26a4f4a097255856457c689b210a5aa7a18b2d42e46a93515a6c89e99aa08334d90cd1b26aa9a7a8668355091a28e8c0812ac25a42ecd116f3025a4b096a9e8544b4a7a335410b49aa5842ad41534e117d15915a5f466aa210a4d470a7a0af1c29e8709092b466a8224a37abea9a196284504a69c233418525d510ad505093541b2ac85998b5041fc4f4989b2a8ade7285057914d3144941dd415bc2ea17a9e8f524a335412e4eb) (pk 8 12 0xef1c20e15a4d51693325c8af96b18116b24a728e162d592c21aa5f4454ce85fd8b4f4beab29c819d6b24a2be2c2355091355ace10c5abe212be8d78d124a424d539457ceb5443d4728bfad24846c857857afa1ca6a9611d692a9a29a16ab886ab1a1ea1ea848b95f430670ac217275a820d12be6c86fc92ab27285fd590b5344e11d60d536406c8789e9b2728b68b90c19025c5253ad5116d27a334364f50d8b4264cd58ac8d6b1a312b6b16728b6931316584eb5056f)) (br 117 (pk 7 14 0x5345d53d2b2424425c71e71f635668c9723c2f25d42b51519aa893d2e42b2508ac91e142928fb0c52f208e3b88711e1721e44252518c24afb97604e10217abc99623c8b01699a30417a849a34943353d3ec5189a8508c5316928fb0bf22c3ec5f8928ee5c8a371d5117913d2845c84090919ab085684597a394668a30bf585c75056f) (br 87 (pk 7 12 0x14d0b0a7ab586adc72924f55f10f0d54f42ad4d4e44e57b0d511533422c4f4b91561162ad8b57d510fb159504354568cd05f28d515bc10f154909aa1aaa4973011a418ab1429c975354c5abe5bcf51492b20fa534334ad62c6dd1f15f28468cbd841b160831156b2e64c4ab15f0af9a2a69414345a40eeb4ab20875a421ad5996a082124890622c51820d091426a864d0b2ad515bce5) (pk 8 14 0x43493394778879493d42c29c90f5cc356cb8fb09cb56778f557c07c1b88f0e11ea21acb8fe3560e519dcf62c2da5049e8b4a920cd45551384126338545356dcef5ac564e3ae62f82a49a93d06481296629ccd06a8526c89a946a89c201b0ac5593d08f42c06e3881ba161b20fe5588f2cd5113d166af9ca27a23caf9eab786690918b1c25c8094e143426a709090671c23d4b921ae380dcb913d435970668b53843347097223c29a70a1a3863947a90f07f65d8b57c2e4b48b490d65d730868cd212a08568cd5445ac21e86b165d468c17c5f8b362d3d26a424478434e157c284988298bf62c47aa272862d4110f57cf55bc87)))) (br 143 (pk 8 12 0x17f3d4cb90f09710960c19cbf57c06e385971cf57c29a3c87daa20f2c19750b5335b317c4a45c8b090d28c3850f2b61ea2d21ca9c96221a212728f5624b291d2eaaf832c672d6cb90e2d25249c97b0f52921ca28d3956c75c79805d393d42b2b4872a725ecb10e50fb534cd0e51eaba8c48869623cc254e51ea1aa66b061624747290eaf95e0c1b164a54909a99d5647aa7217e1492446c90f354be8668e50cd3d4c4a52a68ce86caba5f4ad815cd5252a4815d691b2a68948b48d921ea699a1c21b23d4cd2ad7f05a9ea1c21ca668b0a3aa495108a8cd23a3bc344f51cab48689b2a6b6e17a19a1c203e669aa4a5490d523a3355165d63) (br 135 (br 117 (pk 7 15 0x6ae801a4a306b0a9a5246dc28c3b4ec58c3946257557458c264b296d39458d251af2ba56403d6d2522e466aea0fa2b4868cd5854115d15d2f2315614ec504c586498a3121caa0aea2ea2e5111350c5624b2ac2a8ade24a4e44e53b0888a35bc4f488ac6a8865a92cb89084596218a5bc5c90d5745249e90d2d55f) (pk 8 16 0xb5812a2c5115040dccbad6b194d0ab1252821aa1aaa086aa4a598bf58ccd0912b25e40a32456d2ba888ae99a33a2f4b695d21a08e434d116f60c668bf5aca6a7616d01b5d5110b327a6682bac496d25288a762d605e66abe438558cb0ab27633465abe5785d53d03762c4393b0b794e1b25d44854909519aa08afa9ab18668a0a725353b0952bcab0599a64ec34c9aa721b2a097219a2422da1a2ac95f4e41dd4d0cd504aea762b23445655d13d4ec4ed3515d5343354158c2723b89c86096227a908cd57caf354f517f2c621a2acaf06929c0ee5742763c9115442853903c942a69aa2ba0f286a82ac84888695d29a458868ad2ec2144e48b29c534830729aab1821a3b91620caf2c42726a8ac96115129d6f10d29abf8af28c08321a58abe4383e941149282534a7334e1)) (br 183 (br 157 (pk 8 14 0xe55a46c92112557c315612a22b2544b0a821ea26a6297217e2323aeaf91d3163e8a0858aba544fb037314d515909ead6a887990ecb8888c0ab20ae495692824745658b1634c424aac98a27a58cfb07da7a1128eaa2db84a8790d5ad24585649e9165a8409b227a252ae9821ea24a9e9ca262304365591ca2c266aa21825747989eac2475210f524a28219c19d2533458cb5091394870988ce5f90613122c0fa458b49811691f53d0aeab23c9212d42428e9252a44840f2eb8dba422d8528f513c0fc833042d42549e8bf22c2fc83394ab) (pk 8 15 0xa08b90b9284395310950a72045c87a9960664180b85b2ac132c189296b1252d6acb2e478b28b282c58d5656b4c4384ae82c8b5b1a585593ec4c42629e89897e262669b22c290aa2131394584cd0989ca2c220c5645b3358d1251895acb080d9b708b10ed3aea24a669832d460cb085c9312fc1f4cd3654158c23a47822c573ec32cb08889f6af89495f1295d55d1460fb444475250794d431561146a882a48b11e14611e72a222ea5646688f25228d2504791617abcac2a09d60bf364518519d64c46dc3d4468cd0cd2e4949610953544783551d19a5f91619a16c17cbf10e418948bc8f535411d6128c0f2c18bf17328cab5058b)) (pk 8 14 0x19ae18bfa7620b14465d3b242b18b18ee16211632d2921c4ec6a87597b4a493060939242b18bda765583847a8cd23a438545490f54e58b15d2a22c2a49d60f362cbf890b2e9d8458439d6306c593b70c3349d86692613275af617e19a2fc8b19624c2722fc8b19614249972b18ce1161724389c94929a17d69c4f4b95740aab096a75821d8b1ab0b962c8b01b23a6ac8304f242558a892165d3b18318b2e4558c1a4a11e2ac438eb13527a5cb4e05b3545e4b9316cbac64b8394ab0cd0cd3d4334b923a438624b50233847a9210673344f45a4950fb4846258308b2fcab13d2e5630071692a227aac9212ac17c9304d5515ac2ac9c9215fc4f48eaf6eb89096117243a762ea2b2948b93adb7)))))) (br 83 (br 203 (br 167 (br 159 (pk 6 12 0x8e8669153846e8e19da1c2518aca1a2ca434eb019a5c9a67a8334913b411e5a820c670c55fd693c42c6c59b22ea868435651652545954b3ac23c204eb08d434a34941da40862a4a1225588c82aa3a0b521d253c4cb) (br 183 (pk 8 14 0x988f121a3b43c4768d94d4276698559de26a254669e219a7682d8b504362c2e43b50d01323cd31860a64590e34e5fceb1352763aca30518eb72c564142479e2314314ed1b23ada752d2505a9c23641daa595616910c6c9860763bc0ece128c14ca582c8b128ceb4444d43d45e9213c411e9a9da22a708ac888a96484c5076a821d65ad355e4cb1f323a1164a81f53b1223acb10c116a1e24746e8c4a1a2f2c897522c0dccb21c2c40ecf5135162759461415d41a2c48eb74ce18568a31d6364365c369c20dcb52cf3) (br 75 (pk 7 14 0xf15d56310d544ac85090d5a41754d4f121a588155690eb0f130d5128c1745597f11e28d4b0c11260c522a4c4b498226aa89561ea1514c4ab364868ac89894105898a928618ef3568ead22e231a07eb4895475513c430c5c90d08f21ab69da978928ed0b1a6a3b48e851a4a788769566588e85c90d3ac3ac518b53b511) (pk 8 16 0xd113522a334eb1c225e5d4ed0851521da608d30f30ed444790d32c41193ac6ca4a444cd0d92d29784747aa5e9097226a1da4745d4f511d1dabc99614652cb49e62d22969aa5e07a91e58897941334284b1ba60a35c433458ac614a4bc8e88e97132a66ad2c5a4a78864d8d0910ed5954b092b1a445630668b6ba84bce112525e78ad219a2d2979b2558e1879ab22d66697512f111384758c99e6b48b4a420eb4942c51158d0d0a10eb222c98a59590374957f0ba8ba0b2bc8c51255a4bf85e47956403e4593115a3b487162798ac87799a3b56b24226a2924d45e51d32c2d69a825458ad28e9e60c7962be879a8216233464d4158cb5a4a788588cd0c519a03e58a4a0ed0fd111691115fd4b05a8d952c58996558888989e60d3146798cd5444c40369889a9467989a9d6ba8988b1282b1921435b7)))) (br 151 (br 159 (pk 6 10 0x5596952c3bc11652d1d3c4768dd0ed0a366d6f5443bcbc845adeac8708475693c42cc5a43c55162d832e61023c406d51028c669c2ac8668519c2374624f15458b5bc87) (pk 8 14 0xc119c2ac78aa21ba0062ad490995042ad5143c664518789821e2a8b9e2921862e55103764c30c30d750cd12121e5c8619e2a8855a92e7b1621c6ac2ad7b21e2f61c2878bab662f84e451877982bd88a8d95d43c56909c9e237470a1e618871592d232673cab5257313d01ba829a8c51c21c24387884f535067384d914128c6098611e3b47085e8c93cc23ca30ed0ed23c409661b23c4ab03651d26a788409313b46945b579242324f304799a518669561b8608a30a33cc6e84d4a33841068e89a8cd28cf121c204608768ad037334e11ba2f67883c43b1c26c823c3b1593c4a330d515bc01e4588513205b22c8f05a9de55855a1e1753c43b50f087956708be10a17db30b9060836788304cd2acc310e0cb06c708b30132ac5197b08ec0223ab488e9ad1356e5590849dab2892941684504e11861e61251f4495412eaeb8acb9e03710c4c470946e9bf61256245d54166d8b5bd4b)) (br 135 (pk 8 12 0x4946989289a996a88519110e132d410a09a62727084e59913934c3c4c130c22ab48608a35d41da3d5750e15a58b5242e418a51986242768564c3385515ac3b43b55109e9da0674f5510cd172a0a221d619a3b430c669e2a08172298f14f5514942f46e92518a0fa2cc629ea2a23bea49d616270996b18ac814686aa221aac9d61c23ac92875996b1a7e15619a768618a49da2d6a8a221350b93d46eab29ca761523c43842f4f12b25a4b29d61523341867a8cd3c44a4428f1095304669d6928668e11d688818a56424462aca9484884198a18a929e27581995903318a9496f30ca305e8ce0b330c5d56318a7a8929290f10bd4a5791252843c49498a758e132d4b) (br 159 (pk 8 14 0x34e34e6690960c519490f15642da478d3a4a444444a352c5646e53d189282a58b28a4a7ad887a8e15a46c8dd0d31f62967688590d3846ea221e205d19c3bc8f52d250858d93d470996b185a9650ef564a882da72494b48474869c22827687091514b3d45d4ed4e458ca58b19a69291e08c951494ba9e23d47099622a434668f50f5494e39464385fd592ca2f41de3155904591eb29ea2a2106a59da0672e4b78c488f1634a419d6552d250a588c99a3b48f0e10e13345e8ed4a40f2a59590a9334589728887693d29218aa889cab214b5449e9595bc59458cb2a960aa4f5594a4cb0c4a961952f2bfab2312594a89595bca30a31651a35d488b060cb54559434eb1590acadea88ac894ac69c8668d94953b) (pk 7 12 0x3c4eb4d4798545310929115644c4a330c4544d488888946a89d69e84d464caca223ae1da909e6a8a760439110874955919ac58b491114661888a76a0869d3d16b1594455116b0874454158c4a4504ac9293343851139e30c30c519d658c3acb1afe2525644956526a10ea08b93cd4b))))) (br 219 (br 167 (br 121 (pk 8 13 0xb123a22a2824545fc0c6bab168e9252e43162951d3c414a628c4aea5650d5a4434172b48439a61724897e11a1935d50d1e22eab59461e21b55a403ca343436434d0d1753c51d565510b495109ab22c482fcb95940c69a81a97f34c779510d31ba47589564754a085caca6257562c1623126e98d0d3435592eab58545750a156462856607435a35bc5e4625690ed23a625610b52d20926c862b7eb2862d891893c45d4c4979031b8662aca0b2aa21728eb165e56163c0dcac81bac2bf862850ba65e45446b452a6a474474c4ab25958b5bd4b) (br 101 (pk 7 11 0x7687598a1c28f852d6113f5345a44d54b27ebf84854d26ac98474b129618a90ac613f315250a12f256428caca624856b3c41e4a692123a1225fc909da16a6e8bf0a123e6c8e12ac18c18ced063146484c50f51513b418c6c8eb4d5790889da2d2708eb1211895d4f14c56f) (br 81 (pk 7 11 0x758760d6778e10c326a3b57913f47c3745451506cafe0a6c5a4ab784757514d484848908625eb27e24ab798a4d4eb151169534e12168689a89aa1a1867691d03146352c2c22faa25bc5d56b4941955657510d3160c55ad751816ad69534f1) (pk 8 15 0x2420d33d419c0d64a9c2669212ac3149a8549da3850d0f11354341a4619353b45d45a9351353c51d175121186778619da18a4d4484ed43419a3148e90d5a43ac66ac678a9a0d230c484f519a26a5c90d0cd16a29a909da2622eaa695926a78ad6608ba8a690d10b655690778eb5a4a5aca5f45d43c5510ef2165456917d28442d0d63c72d630ed1892ea1d6a58c4aa2c5842d410eb4d4be8a6b0254563053565a71c118a0a65650d5bc2c4c49650a6a7e4d4624c8acab18595915bc63cb28408c49e2c8ad221a4d57507d1de3ad5903f01fad2c49350ef5654b5fc2fc4896119a0cd1ac9a862c6b26a5c9ea2d210a668868cd5d4f10cd3b407e5f959119334eb64c102ba95919a15962c408428b126a5c9ea0b6244ed09a8c7a82ba9e2b5a4a2a22febe8294ab1869286ca9a1b22ad1d0b0866aa28e8b0a9a1b2869c216a6e8a58b53b422a4094d0e13b411d0d3ad11)))) (br 143 (pk 8 12 0xa35a4b99610c115a5ccc18a32bc21aa684357f59428d7310d0cd534b9ac27582b4608358ad11d304eb63c29a304eb69c454a68768a6a3ab088488e8c3305595fc3b43bc1de9c9ea29a76a521da474f128d4b0bd87797b3ac3c4b09b213962c3acb112933419c5592952cad1491834fc0fd4b12953452c588a699a55982bf89f815a66a5215a86a9a5459358c60c0f111d833ac3b48e9310eb0ed585830af1e23b57f52c4fc2ac3b5291e2a58788eb2c45fac6658f3) (br 135 (pk 7 11 0x384385512820e15458b0b4ab21a6374604b4a92c5afe1822d61825c9ea0a619a8a90d384102578f528c4347a89490d384cb1b329232a62c6257358460cc0aca564eb4fc2725a427e86929594305595fc3d4768a695127e5680ba221ea60ad608111c03d6910d4fc21ab5aa251a7617f564988ac996a58495590b59da3855105f1c230c182239d6a5852ca305e55952ceb32d6f) (br 159 (br 117 (pk 7 11 0x3bca589cab20ea5949d9261822b4cd0c49e219a469161625d46253d13b5bc314674ef594ac82385d5890c52f27785d44373d631612b2b7b4e2989e8569ea14b4a478a4a4744a4ac892ac28c866866a1a474e119c11cbf8a5ab2594b98acade08e08e708929de232ce877af21da534c5584534312e798a5645a4e1434a30239634344246254b046b4aac91d3144349e91d3842c2a691d464cb) (pk 8 14 0x17260834ca8a4a3b40fcef1468e83c52542411c102519de2b252cd30a342cf50f51ba3146c8848c508b3bc69a4a0388a65a8778d311d384d910d5a51107a8d21e28e82c90942cc10f50a921a7090b32d630429c20e23d5250f5264042708f510d334ad0f521a0e1214585250f523a608ad21a5a85c82e4c13d4434e15a45316303742476859894a167a8e132c384216669590a938484a520813856118b21686946438568859463342d266a9a11a2e51523a19a2b4658859468684f53915a0ad5acd32de15a304b93d432cdd0cd1ea4248e8668f527a4944250d23a6081b90d32c1ea658a693d49429a92a3a4880b8859965a9e25785c92921a30ab18b0833a9a252b2afe2fe5456f1930b15fcb7b221ba364888c15641c2668929722b25456f21ac185854d1293d45bced28d3b)) (pk 7 10 0x21c4c56313d17d4944f5114ec444b08365111255ad6350434e0798b048ad64389a98627a9d840946a8888866a4a24ac5858d25115444c30133ac2b4669311c224a618494c111118b494830c121ceb28d4b13d0b295926a5054b3d448443a3a27a484485514ecf3))))) (br 167 (br 183 (pk 8 15 0x6088f0d91c1494479561da44492906151444479d621a0e2758f51a320cf303314b2a2444b0b0627e0769ab265184740f2d630c4247588c9ea10e769210c3454cb0cd12201e8a88e9b223a5a81c2079462d4ed08688e454eb4442c4668ab19630c0da239da1e26c820d4b3ad257ac7ec3346709519a12258916043053474b5304484929960914942824881a96a659da1754c4dd0c544444423cf51e25182b4454c528c28cb511532ce11912b25d4b58315c31150a35d4625090a1305d352cf318c2c43648a8519da8885646498a928504b93ccef0ef1da26ab588490d0e091e5641acc52441427a96a3652501710e13505d930d95ac3120b98d3023654b3ccd3) (br 159 (pk 7 13 0x11d19a38423ced1ba3d4474b09412d6788b0876a4a0da6088ea1ac688691d0c5115029aba8e9c288860cf1494b510d078b161e2b596121a9288e88e9c237486a22304d90e11ea29656421c8e90b2d4f11b2658298f1029b125650d15921a21aa092620c1e2929de7586281d9412ea7691511d0d95345aca69753b40eceb434a3) (br 75 (pk 8 13 0xcb2fc43430cf128d512422621723ac116494f117231286abad5afe17553436428cef1da3ac85aba25e49475aa21961d65e5611721da0cb364519e228275aa2d5b06051a9a0d318c7790b4955d0759594940bd0fcf11da97aa2c583b52f0eb53421ac49410ef2da97aa21ea2e4494a691a1ea3acb1575930528953c47a834cab1da12a18d2c52f19678922122294618d302f1727789894d196788f54842ac15a9797224a376282418a09a2978b0a42788418ab3b4216789965a89a8f51252c20932145697211d1ac2388ea62559de24a6990d364494eb58c31a698244908b52ac2d4b93b403c929613ad4b) (pk 8 12 0x2224bc24ad5ae208522a97886a4ab682353525e0011d69ab06b08495415ac584ac8858ef1a6a6897aa2908565ab1611594d492b1624a1729ab062c2494a68524f50f124a9a9212c5935745042f2979ea25e3c5350669e2928708d306d2ac495610951253342449aa5e7883b52f4358d06443f6cc1e2459de34cd914d21b196ca9151ea908444929de17e9a9d6b185196d30617231a78ac63cc1d68aa220f345561047b82574ac854491135574acb1608e62ceb4954b)))) (br 159 (br 117 (br 183 (pk 7 11 0xcd0c4a7a2ba8e9514442da478469895842322381db06ae95117f52d250cd91e68cb18e7a96418588384b544450423c94aba08aa8a4a45870877aba12a615512961414449eac2518868ed24a3d41bc9298a10214c3d4a30a323c05c8b73ccb) (pk 8 13 0x1624e42dac4a4a24ae78475e720c05c6684324c534928cd161544708ce0e9ac2e794611f5858f18111f0f16accdaba2daa58a691906966c588f5b12b08534c51eaac8302668f11755b54d01624799a3c54d27ab089c93d1ea475593bc5342c56118923aac85346b22db35fc1dc6288b1260c55b42c55d4e40d6a59510c5575250bd01773ccb1750a35445b423db3574444315755650d01d8d608b6cd5d019141272b68a0aea24a629795443d5592e58303588f2a4708c495929660cc518904291e9c8ad06b16d14ca91111834e44f4b523a7085895930624aa591d315cf13d066a829283498218b2f2a09890c55342c4cea7ab08b93bc534868c897549418a218672c43c51d07711d1c23382558906b1ea314b123c8b09cbce41b6610e11614dcf32d63)) (pk 8 14 0x365590d8a4a4bd1d1b14240a354434d5d47458497a127684bd6d189564b59f60608c6628358c124a24aa59a618228c97a167a8548478ae9825c852d2f4244bc9e9090b696a8e9e21e2272474a93746c83b4c53d44545e423442a1a4747a9b223a3669796a7087a8b91c20b51e216a7091ea58bf34c4742d4698cb3d427a5a9c285ac61c22c63d5250f52640ec7795a23a216708389de1de928698ef3045685b45699a564254668ad3842e4699ea878a61720f15458311d17211d2e4868b338402e5c9de11611d2d4ef14d42cf158c11d6f4bc42c1da23a7796a16a498860f52443847a892a3a5a90b34c8f08c884a1624a489e204776cf51c26587a87aad60cd0ec2c21d9c22727ab162d62d47aa1601762cef28c87)) (br 183 (pk 8 12 0x7a81e01e1a265a9616d3d466a825440dce106b222544d31251ea5ac384a321c32c3c5510a59da548a598a296504e10f55ec3d4d330c7ac54811d2522232c32c88946a885493508b32c5d4a3047146a8a82040951444315612fe51a965eceb1412a221e21238454a8203623c06da311501b3b45e4f15ed510c2af6a598600f18c32c59ba6152152ba87099a152788788e1365410b91d5364b68a09c29e806ced1e2a8ac6978988a89e628c304625750c124aac9410b0878a6a92aa2758ce9611595fcb989a9312e6a88078564cd23c244758b50eb3651150563092ad606d3055915928c3c47dc8f0f128c98aa20cd4954130cef) (br 151 (br 185 (pk 7 13 0x356ac82ac975ec87860961051a728a88a8d9146ba8788b943cc30c9a1e4389a93d078a6a6c8619de2726e81b9c21250852eabd9e203737424ace931196788e12d43847899a0f53c4bd8ef037384d95043c412e06edf9e23357b1cf12e0dc38466ac218632c669e26ca9a26a00db2a3b4315253c54d43d63) (br 177 (pk 8 16 0xcaaf6a08baa7a17b5451d11d17b4245048797214143ca51229a89a8a510f545250aca12434635250478a930d4d3141094d54b17d0852c29a9255042a48e81b9729e96a10a42c629513344d414a5aa8254419c5ecf115152d1d0244f1314245351412d53108f1253042ea788810f25498618a23ccd14118a3663350f19526a036a0af62965a9727682154117517d5e44e54d42c534c509ca9a21e5ed590b94f443c03d7b505351da7a86584ca6a3143b48596a3343b4659526e8528b919a24a618cb00f0079822b459848af22e5353d4d90248ce14d4550f05692221a8799a0ce0d6428370ab19a618b31962125e4a093922cd9042956106a085586e43cb538414a474668458a519a609e212622c0da7889c96a14a3d48b25c8f0850f5304304568608ad2442d4608c91f430456892941214a525cab08b21c3c41b4909821523c49119a0f13044f30cef) (pk 6 10 0x7a8a89e22ac2426c8f51613b49708b43c08d47428cc51ea494f10371e20d65c9da0863641acab0d92e4479c26182e2584f162c87))) (pk 8 13 0x928b105324ac4814c6b30c182769950f1494888cb54406cba89e8cd06b3a633a4a1d6888cb5043ac9486290b3c41a661989216ca82986097530ced0f50c53ac334f149453414d7b00f1629a90b4f41c2b08608e14a43344c4314c332cf15257f16d2c61e258c4d5311c2a88b1873c3b30d4d1590c15ecc5815a62b762c21da948f1216a4ac6bfad600f1ea38563078aa217f494a906b384c3070afe7580780cd8f30c01ebf9d6658b0818a609753ad7f28d4b0cd2162a23163050f21c1c287835824cc113c574a095128dcf30c5844785346728c09e8e8b69590b6ab27a828d6d3b5391611754a54d3ac152c184695162c4790e04718f73ca330c3c49488f0ed73c4384788730ccb52d1f))))))) (br 75 (br 211 (br 135 (pk 8 16 0x8e2c45d8a316335455814c8d216314b909788e9884bcad3ac4f47885aab212f3c53112f0b10a3314234ad53429aafa720672e54b3ad7f14b27e32eb189f8cbac6788871590258c565d630c552c439724c43c41624a55f2c6146a5b2e7590633e1754f4284d512f4944bcc50b518a9885a8aea6a4946297215921a9e80b97f4bc27abf92f4c4e509aafe27acb9eab18ac862a4219d21ab18aeab29e9491595443469785647d4f4e513d26a5c8908aca7a7aabe24a096314f54fc129129314c326272a9629a32e9e8624b0a7a4d55f13d21b1865fd634bc3c5410b1b2e5fd4b3accb14108743421ab18d530c2d43f8a90d530ced06281655126a5ca5e18a2fe948494768671ac4c4832e54b3acbf) (br 159 (br 167 (pk 7 14 0x7683c9e217e52c7a91507f3b4b918a2ba5642a28a91d1513b4a506c9de5c8464d90d9504f50395a531ab688eb125d44345d462d8d5e4424f55641153bc28cc560c635895757f35454458cb8a2a0b15e55d15d3ec504a8855951574ed1ca28286a221721723c56d14121aa883191130216239477b12ae82c4f15c5250a324a1ca364d50a3434364f106c9aa16278a3a15936456418a48962789eaa688a8ed0ed42561) (br 177 (pk 8 13 0x574a489cab221aa081fd5d2b2949ca1ca4341b55d3c44e42854b10d4bced0445991965a85a9920fe628d90509b22ba5a9aa0a94f435549091574ed03e9aa2fe928cf8b124412a2c55d0535045fd592d41963e85a942294d93c51d0cba7a4e416d10d75504ae8bf99752c25e9ca1212f5b561161012aeaa0835539574575150a096a1112d55d4749e9de27a27a928ba8b0a5e10aac93d2d427ad8922788469250aea2a2b250450a3a4f4ef11524a7d9b25c84bd9f12515932c5652f2d42642eccb3644e4c51252c424aa08495414bc5054b16d2169e8a0842af2ac8b10cb1594e4c52e45049e82b59f53450452cd349442ccb4a42ec4bcc197f12f5e4910c1212c685d8494c1284d9354f5) (pk 8 13 0x12c371095c47a8494ef10942c2ea258504f54e43d52562d830589e22fe7a85fc4b5754d1191151927784988b1f6c580bcb907886e07677b16c1ab21da63c364272479a6172574ed01ba1272b16a5852c4b1e21b25c83954b425510f30778cb6acf115608b564b9065ba642d090c906052f3b40d625845a5e78a3a06e11e7687297e8482981b9260a6699eac5abe27a1e209652ced425610f1076b561de34c5d8428b532cf14742725452f13939465cf1424244298534f14bc5e45c9967a88e98f0e562c1f4c5b2ea58778239960c59deae9510f3564b960c87))) (br 167 (br 165 (pk 8 14 0x2622e4362304c691e69851925062afa495090c4b16316a48849594955d06d5d462cd915915f5752135452458cb6aa223a5255d0a3424575210a12d4186424c558428c9285298a14a6595633e0a14bca096a5c897a62768505352a214a458c495928c61858cba9894d4a09960b542461a4a18a888ba9111161522d5250a35441ac1ad2f62c2ea7a8888a330cc518b2ba9895617f2eac585248f07d574baa1217e619aa728728aca2a1893147aa6a0c520ccb054a6a565250e52a28885f42b55158c648ba9da3d49089a8baab28a80cc8332c2c6a885f463574324a8ab20fea0a4a11528498a225c8a888c9510c92b262a4a24a544ed584eb) (br 168 (pk 8 15 0x10d061a5e548b0a121560d563470d612da9792218a12a6a818dd544423d2f149186b09460cb2ac2a4a50659225c8baa621da25e6283e8c698b18a529aa0d55e462ac24c4a33bc2c69785b52f2ac9282452f1466a8489632da196355750d5444a50be91e0da6a8c5946618baa622ea869ca12a56430cbc93106d18662a5e192314988c323a18a6a860d714bc4756128cf105594a26a0268e9724c40b92951d0a1354285253c429455931394869b217223a58515097a3a6a8b086a86aaea5b52f3b5211412621895f45e42e5632f40488dab19725683c57518915ab19da2c67296d4bc654ac96d08f5f43257545425e0b94bcc508f2b460cb197a9a85ea2ab090d04a98a58c254f11835842c6f289792a5658b1752825650d4944bcb090d444eb) (br 144 (pk 7 12 0x7aa623b41eaba90d1da0f12f42f51516d0cb3bd1d0b92be3650d302ac88ea92978558f111d4543c50d1633ac2c630c7532676ac20a319616330c28ca5314f10688a31e2529de12f2941d45098676822cc52c60c558d6121a75a9a32a034ab6769955d425e76ac21deac85d4f521230d5d0628a1304788af9da6442843c8d91e22be46860d8b6456312231a58cc3534d5) (br 174 (pk 8 15 0x5c90909a9aa78823cbb0729aa5f8788b915620c619310bb05d23a52418d253c420c988c33948f2c41aa262559ca1aa78ab24882ace508490d156728ef05891e78a4a1ca888509590e52fccb1fc196788235611834946a9721da618f510b2229896a1a224a444b90509aa2e4888f20a13544453107911a5c87d9864a8728c30ef2e4bf36428423cad0b94d42b42b4952b232c8d18621a071435112c4eb0d51a9534888a69190354d47784347f67c29a3a8d50c1189354ef6ad7f0a1135354b088891d1aa2f22c284a1667d7d60c35a322c0aea1355f4e510b26a292849aa0a6a6a50b56c58584a6843aea778ed06aa6a7a832d353ac3550964ca3) (br 177 (br 164 (pk 5 11 0x2c40a1394a501730c848365832544247a9621b218a619091eaba9aa1de2ea424ed5841aa4a81b4d52c4f1) (br 152 (pk 6 11 0xf50bd3c4504e50e5434604ed0b91793c51d0c1007c832d4f108f15a3d4eb1dabe85c8f10c11d61823c43c9ea3b57d0d947410e5a8eb0bd3d43c51d5d4cb08695221a728759e221a3c4d95343b4434d914d39511) (br 166 (pk 6 14 0x122768624ab0c33542950d394302c58d53d463458862862962489e20a94bca084cb125842eac4a1a0c52a4f13ac454788789d66484a8d123a1de528c310212f1acd51e220c5f8789423ec1bc8e8eb434d9) (pk 8 15 0x1090ed1b2c4876ada42c7782a4ba9de31278a3a30607ed483c48b0b95f43c4a118d1b2868be90d6a571055b8215a1da609724356d0b90f50d91825f4b93bc1932d4b93b42b46ad753326043d57d3ad790b91973ac3c4be90d5b42da4784ab161da3ad0d6042e4294c50ab3bc768f504d3ad714942f45c87914214a026b898a0bd22cbe8be956bc8bc90e0769420b23ad792e4bf32c4242944aaea04a9b214a609de16a284ed0a13943957d0509b27aaf26a84bde73623642fc1813b4beb162fabca5e2da589d6b0a6a1521ea5b4ba9ca2fa2c4f107696d4bc6aa121093b4758849ea0cb4246c97216a364d52843bc758ba8be98d2c4f11753946c8b885e85ea6aba8ba9da3c62e484afa1ad4d58d4bc634255753558b05a9da3ac7a8d51753c43545d4f523a6c8e51751b288af21b2444fb07f1aa2da5e45b5093942f23452f3c45b4eb43541)))) (pk 6 9 0x1b21b28e86c9727781f535292354116284d52fa5285b462a9a524c33942ac5f54d2927a8a693506d2da08a32d352e48681152f584eb)))))) (br 151 (br 165 (pk 8 14 0x9a89609684884ac616a12c519860ae17e358ba8a0af6316afbb619720c544af8d6d1821258cc512cc33ac3d42125a8d12a2759e61ea49458cac8ac9413d4544af96316a2a2a0a6a332564b18b1aa2929d61d64947a9b20c50a14d42b5414249c85eca15d45d462aa21514d55f13524a2624d465afeb19da5c8908bd2a218a2d51d0d191ea694108f10916d2eaa898a928172688d9494f304896a1752fc58cc52e4ed5841721b81ba124842e4485093b4728bd8634c15b4af9ea04b0dcafb3e16a2da57cf503e8e27298618614215f1ac659355fced09a9b27aac66a8cf86c9861b2b184790915f67c32c2c48894d314c30ef91e5fd63394ab) (br 185 (pk 7 10 0x4c46182ac619ea2da84abe09621c7d862cb9504314728f530c5b47aa12ac861909584564212aca7258432c778619eaa6a2a08314c618458b92621314f4cb5fc5fca694104c541424e51dc15a8486184d5412d430d7b3b4bf0f508732c27a5a8a6a3a5848b01b2ac05922c50a824f4b93bd63) (br 177 (br 191 (pk 5 7 0x19d2fa17b24aaca7a2c230c7a86d56118b6359507a8c33646258d1610473c4eb4954d) (br 119 (pk 7 11 0x2e2d46e44332c16a8e8a09ea4581a2299792c42b45aa6a7584d430525544192365255342a45f492af2a08928a9035a8258a7a788a08d9272484564a886ca9a8e9aa2621b2344909315343443e8c5262a885a98b2f21b239531504096ef8a08fa459560875442d42f456a8262c4949c829aa262822d5117d15aa0af275ac2068a3a32a768458ed4d55117d05ea723c46ca6a2ea76862d35545411914f4b9) (br 95 (pk 7 11 0x9885d4872a28482ec3716a2a49c9092943625ed412a25c8549862da2a26a90d141212988868c511613d434cb04b354c33942a43b4a0a1229a4f4b126a0c610261823c8131645ac22a21169a82b4bd4542a298a7a1515e5252e4eb) (pk 8 14 0x848f526a0a14e4c597117b24aaca7a058952314eb1ea0b1394584eb08d3c43d4a130c214c685da6a186b08b095276830ce50633ac78a4aa685c8f531a2442b45c82d5612c45085491675854862d6d39483ceb1fc3165a88696d0c362ce542c78c0cce50132ac5d8769351353d42727ab523943a8a13ac11a788b69ca284c35ed4108b1db2ec618528c3195186bd9e2041424314c33944d4b083b4b09794d477d2522a5c8bc852a12584c50295df3141daef972458314b9096619d6a88298589060d12a4cb15a23a868509861a230cab054896162314244504a8a127295604b31418a244b13947698619611a56841846a82588038c5096096509867591e23832224a4d4b691d5e4eb072ada1d639551049272534c530e0f0caa7a16d89d4d03947f42c23c728d55b54174c77)))) (pk 8 13 0x3ac3ac5f559394354beaea0eb5d52119915939430d754f411d3d57b5246047dccb8768e55fceb1ea1ea33e3d48f30c2b2bfb5633e3acb09595ec362728c0b9e1cd23c5ed591ead5b160f562c2c4eb5e45fcbe8c097d62c06ec596d2faa4a129c89086c9cf2f68e8364bf4241e28491d3164384f4d524a3142a45c8474d5424ed17b0bf62c628c585598a849ca61862da513553462d211355e43143442a4c523d6105e9de32c4d46598a788908c91ad17a32535019181316649da4f4b93ad51)))) (pk 7 12 0x9e84794d14d62d1d0aca727a8444bd9750d96753d1ab2ba16a88a921523c4908659b2a682ac6f0b12420465a8a627a659ea26a5449e972b188e8909721722988e996438b08630b90e51725885c8b505f4e5574bc962478a895a9c85c94d1894f48ea222c65445753d32ceb))))) (br 167 (br 136 (pk 6 10 0x558fa1968e82d49513128c14b3ad512e4ed14b093284628a30d93ec276b68c33941c4ba8e1aa2769aa23a23aa8852c51aa2768e09512767286454b3ad7d0b191e5447687d9b23ad0d) (br 101 (pk 8 17 0x138f53547748eafa15918a6a872afabf83654b0bea96ba8f22da3b409c758f50273b43b51f5f4284314ed1de42c3649a9753d4d51410131923ac61aa27894604e504ac813aa21eaba860ad2146c48849353ac7687785a8be94b3ac6ca6a5045f51d1ea3b4b90271ca0b93bc62aea0e25e55115f1cab486c9ea6a8bc8f50c5394ab061b1a5f47691d2d278a5e0b22844bced1351352827682c89a96a1925ea3a0fa7a8b4a5e7890e07691e284d512f3c5210272d211ea58cc8eb1aa3c4768768f11aa5094604e1aa3c52f0ab1aa192789466280ecf121d25) (br 146 (pk 8 13 0x14c5a52f1621065185645d16228cd50d50f121c589d32e45d4ac8618b92c4a58608b91aa32678a5e1aa2aca33142960ce979d61827683e8e51da6a89f8b8aa258cf10271aa2ac2c42d2978b4ab252c589aa3383e8a51e22a25a4d528cef62c5a4174d3034b122da9a95914b5f45b456452d695f4f50a0ad22fa314c5a96544b1986728b491d1913064682c5692a24a8a89461a55a52f3c44bc519da0b9544b485c97f52c52d633ac8f08f08f5d423d2f0d108f424e507725e7682548f3ad0d) (br 151 (pk 8 16 0x5299f16964c0dcc49461823148b17618a618264baa2a18a9a9d61d6624b69590c3312af88aaea7a82c9751c328ced09a98224c182458569f66c8564272da32a5697d18b2fa0cea585f4bd545353ac3bc608d90d94d4a08b68a1484f50a10759225e4b6975182a89da5c82b5510b51b228d1516d2e42d51d1752d27d852ca50ad091146be96d5440fa42d8b5a42b4a11867288494118d17928d513b447414a30d653b521020ca34241dcd91650a15d5213d4d50770751692a2c58a8969314989ca0c15441f5990233145a5313bc2b4fb2ac0eb5d55f042b9ab88ba9715f44d4ed0baabe5c42146a9b28e83b4c54842a2ba85e8ef11a20c5590a12a60825551355693c417d32a989413c4262509ca4541160b9165753c44c4ed4850d) (pk 7 13 0x36876a422961ea3bc7d90d0ef1b4670953645a850a42dd8a883947aa82b48294950d31de7a9b22d460c76a42c98768768ef2940ecc30bea92504909ea5186c8a311521a1de8e8c69ea2eaa4a7e1ea525690f52ea0f52c54958c634b68e8b862bebe87aab231a086bea920ef28cc552c0c69ea8ea923b4b290d4857f))))) (br 151 (br 165 (pk 7 13 0x31608b62ce507a95f242ed9790c549415c33eaf906d19d605d12c2f2d99ef1467598623a2f667c43877196768988f51da32cef1b21da618b2888afa2f4ac8ac9ea18b15f2eabe9514245f5794d4332c1847b169289a86298b544929313b4eb2e44d4ac91d0418e51da8482f43b0c517d4d49298206e908ba9b257cf505aada2b2ba9694758b0a32be3b4674e530cd50d533e62c4c41f40bc7a98a4c4c3316728ac8a09250e54c58b3bcab) (pk 8 14 0x1cab482d52521a26272a820c53c42ace50d11096641426a9cab680f85cb165e87da7a22a394bdafa9c862c55a720619aab693d0d5475695245f4729731732fad5872b161e22dac597d4242fa2fa788cfb165943b43b5095b43c4eb0609aa3c4f54e44242156d0ab0c33551d5a5490b919930c60ceb1b11b167d8b0c324ab484e4f52da0f53c423d9d3ad754f4152778509da39417278b6635668cbc8c50d12b2728478e1a127698604a0e226abc8ed6ac08a5a49aaf2664664ed27a5c88489a9da32a8e8cea7a789d62122e44382345c8ad23ceb0d292123c609862ac7785f5c31da6245a5b176c1b23c51d0374242b4654f1013a6a324324ed2e4eb0848eb1a53b48f30dab62d5157c21a8e87795f5645447d85249c93d366af951179564f104f4f157d0d21c3ec0dced0f10ed4f4356778c69daa886a8ed5251d1ea1724255962d3f)) (br 135 (pk 7 11 0x1390e54453b1410bc9ea9291158c7583890b13b06758d9320c1dc889310419da5c8c30ad0b9444929d62989d8a59d630ca304353d58c1aa2b862956a589e9251592420ddaea4953d242b19867882ad5f0d926a6a8259635e44e4c53d44845fc86a7a10d4f56315f2b258c47c58cc52e54b3accb) (pk 8 12 0xba8ac847a7a52c9d823df322252ceb5fc1ea1728e90e0234f42e487296b189a82d48f4f42d468a967599623a1352e48e88eaa2c58565391d75453b3cc1ea758f32921e6a883c4948d55d423a6a9620f506ab2a5ea72ac95158c1aa30c8e8eb23c30c424619aa5184a4c30b9252758759632924a4a09da474cb023c771291aa728af9da6181ea619aa4a5630be9861da6591d3ad7f52d1f0698bc9de21a7d872b06ac8ac876a3aa58474cb09ea3a79abe2a257cac8fb05a8e557d290af8baab2658f33c432c5d55f434871091735442827a91d52c1721b85c9094e5592bec58564ef1413c447c32d4b3b416a6a8c68609415d4ed0baab21692549e8a0962929e28e8869250d5129494e51b23b5090ed28205a91647a720b178cc99bb49433245815d593c494afe1162961e48f01f314cb3d56307aab224ab28454b6879a1aacafe1e23947a83149560c45486ab2b18077435593cd5f4ed3f))))) (br 143 (pk 8 14 0x16904f544545730670bc8b93669785c8f14e4b5aa225ea4abe0f14bc2e4f30868f14bc64cf35a4146798768f117265aeaa7898894a9254432d59076996ba8a888aab29cac617569c3ad832c61da4548e9960b919c8a9650375f5e70b91e297a960f12fa9c81c2b6807d352f42f515135375395ac1e2b69351c25a48aa922b25244345f4e511d3c439486982326658608f521a454f35a54f0ed0ed19a608cb05898294878ab2196a7ac623a22a2e56d115182ac8be8f117d5a4aca724a4b1a96cf8cf8a89d6216b194f1590f51413b4b90b11ea3b4f14e42b2758544f11754354f3cd3f) (br 167 (br 134 (pk 7 14 0xb88564f11da3957505190a0b228d75141142282569ca15a15a849c2b482c4771a62ec618468d30b530c8f1a21a2518668b10b49a2ac9ca31a28ced49456467c504b558c142d580d9593856916905928c28cdd5451103baea4bc9084d48f08f4bcf1047a62729821690cd1926997204a588ad05f26a5a85953f2d25448d13f304f3) (br 120 (pk 8 12 0xacaea2faa496d1da2ea564635632a25b5350c310b504a894903e9ea3b42d51d5e45047282d8b54d428ced09f96a8e91e26a2968e94216d504212a09ea3622eac6a6ab599626a26a26aa4abe11d5d5210c117630c30ccb0dba6a51aa22ea624478c1196b4a5e2da3123165e5592a28e860a622b217230465ade146a8a6a798474c6aea2be5b54b061ae211ac4ac634231abe96d18b4fc11ebaac6a08b68284ef0519a2284c3312c6aa219a2debe8bea3a2e22de8e942282282c6877883186186478f3474304305755f58b5a525) (br 92 (pk 7 11 0xcd3042d5110215692a2978cb47432c454c14d426a5081dc0da6191e929a67a86dd5113f4445d42a460a6a4c59f1090a125e14260a6a25e9896a7685a41fd514bc16a8aa227083bc2916d1355bd091590ed4d5810459de8a81daa59250c14d4b55d42a466869ab211e92a7e1da0c666aa20779ea4545f52528422a4691d0179de7a8ad182c588eaf2b48b48ed4c4f3) (pk 8 16 0x1f4375310ef1daba8baada0b53bc70a2a19328c2d428ca139419c106779467a8509da928cc90916a0593945d5355e42d452ce5284cb0669ea424ac89fa4a5a4565150a95442a45aa6a7983952f12f5a42b47a8ed5d4284928c317932c698e152c4d4494494c101f3d47d8e15a432c69a96cf85b4b517a0c3494c10baa6a18d4646556916d31ac497d05aa1216a61a6a2eaaca4a7289a8668a3494ed15929614a28575046946618519213b4cb1691422d428ccd15130c988ed44423a889c2b783b4a30832c466867d0927e5a81b99616f0d4d33cc8f)))) (br 159 (br 134 (pk 7 12 0xe52c45a51113d0eb69c4f42d4ca8b1a52ba9962d23852f1650a112f395690ed1ca65a4aaf83ac70a222f2374708e518b5bd2f1e6ac82eaaf9733b46e8c1a823ec30647a4a28c2be1652f4569d6ba9962b219675866a762ea594a0ae608b3ad833cd51) (br 125 (pk 5 8 0x141066a82788495290baa7a27a88884a4ad3abe0a6b985653d1725cd2f) (br 197 (pk 7 15 0x52c291ca3d4768889c209658cef1ba12924c1de49abe5cceb15f0498cea58dd20c214668e51da3840991625a9e23b4334dd20c252478afa5e494eb14c1dab19252961720b6708a66985687691e13d4a5110b94bcb313b1d64a41d6b7ab25189c8668a8a3a1da2b28e9729784952928c28c2e52f2cc8b) (br 92 (pk 7 12 0x22a4944249299a2a2768e0829ac61c20fe769021dac489791d22a3b4ef0cb12f57ca8ae6508494b28a8b46979590ed52c545731252522daa588eab2cf8aca761e238452ced58d790b50e11da9c8a885a9c29782d4e144414b3b4a93ccb3) (pk 8 15 0x169092a12a8868d3d193455590ba96d54418d6527a1ea4f5593ac4953b0728eb4956314b0cd18268d5113d12f1828e89e99aac888a760534f45d5410535656323c32a8e8a49da16a3d5410c29752debc85d4b4af2a89490b4aa25653d282978508b12761415b4f51ba4f45d4ed4e45a4bc83bb4e0aa2d4474bb0ed34c8f11d1da6584f46256d47432ced52c67c23c658cd58d4106d4779822ecb99d61de66aa2928b69490c15444f5593cc2d47a8ac93b4e43345b4ac9514745453d3ccb33c43bc4f5112ea165604aca9613d12627669a4a1d6ba8ba9111ad31292b4e165444ba8eda4a65abe2beb989e8ed0d139414ccd058942758319c234c458768569ca384cb0889c2334b358d29))))) (br 151 (br 165 (pk 8 13 0x728bc9d660c0dcbc9830371d6afb3e1520ce67ced0b31963f89887aab232c3d4c33bc5b45a9c25c86746c5814d4928c0aea2a28e8be9a318b5d45d57956430a186c5931475693c43847888b1461cb10c7711e036658b31810be836988b37bc3deac8ccabe2dae18c4ba617957da30b3346e5b3e26a15974ca11cd362036e98bab36ce8455510e591e564c0a6abc8848ed01b0ee23cc34c4eb1590dbaa25b4634b6925564495a17ecaf8565512ea175624a0b6ecd8598768baa82cdb860cd0ddd362d6f) (br 183 (pk 8 13 0xe5332312758c4ad23322d272878982ac850865a4228c7bce11ca0d17bcdd1312d27885096d1661c24d472a621e65c8508a33c5c71650810a12cc851b13869a8334590a32142b5353842b44188b1862cce50c119a798d59ba1c34d492892861a3ab49e2c584949aaf219a2128a8849ca5084d5754c417c7993562c244054a319615a608bb05191a6191e1a22ea5089514a1965e89299a789d6a887287091e3c41fc5a98d43442c625a11e23cc4349e9c2b4830d592f21022b45c8ac9863858b54541) (pk 8 11 0x2eacfb169a8c6860ad29e8305392ea5c8729754343b4849311313c43d4374988f524278aea5a54908a9351da2d270972212452989e2a88c69750baada5c8395095f419cc687a9e22e42e4788669ca3856911d1d65b5754f44e4b4839476a725a59f0b593d1ea9c9693c54913507599611632c2a4c307db5675bce788d88f10cd3bc5a4e12e42b2778e106919a6cc6188ead278b6ea8abe26257c3166559f2ea5f49eab209e9952facf85eaeaac87aa825c90d08e9e227a869495a573))) (pk 8 13 0x1932d62d6ce9310b5a4a2d688a821e69d86353d13d4444ed2507d32c2d461847b4e0cd78c5e58d5ac106baa220f12d4cb505630ed1594f48a93512109e9d6ba9962f21924283c4eb4d5250518eb4f511054a821521da474cd4ecf354430c4853b076ad616a618699ca27a51a2226a67cb199628279ab605d33412d9f0bd3ac619cb0374442b2cf84a5d3129394a89d62da88875aea58ccb16526a2eaa085d5413340dc2d4a099aac85648b67cf352c3aab19492a22de545251151c33d49a8fb0c33b41d647a22122928299251394a44f1510534456f69c4d4909690ce97956427233a760673c5636dc2d2e69632762d2a48508f991e3ecc58931060b90dc8b4e59f04a9511895a412a478ceab22b2b19822b488a7a15120d355bd6b0729420a1305290528ce384618619d647824a608912c4728b78a110a244bd3c414ab787591e5a87689c9753d44f4b52e413d1d32d5f)))))))

set_option maxHeartbeats 0 in
private theorem part3 : ClosedState 279 (0xa0000300008010000000002000000000000000, 0x2042002002aa0002002002000000000000000000) :=
  br 155 (br 166 (pk 8 14 0x21a4d413631d9f2ae14a29d7306393eaf85a55f2bd15092ac22ca7e935171544584b48b096926c2e2448b49465788ab3e171545255ec27411a3083157b5a51b17930651caf2eab98b9971116326136bdaa233eba8bd9eeab8295b30b99932a2d98bcaf62a29295eb3a8a2d228ea28335bd1935444d5751eeab8a896957c5a4384a8a8a24a57aceac8334a8aca5d4b08c899d2c2cf8b29750fd18a5d5695cc68c6cc644b898168c9d18222a5ed751b300964d5155c4546cc504b0af6a2858aae38a64d690e9b9e585511b95d56704d94e6cc5141ac60aaeb98abace2a2afb7e0490496051b0775d42ce7e8db96743d5117b16746cba8b3aa2a28704dbaf22f6c896106b18a2dc53ace3ce1bd3f470b3eb9ad2c1a261471ab0f75f5b31b562492ad20cd3dd570a2a1a2f28a8608cd4946244959f302b8892ac23a63dd575ec0feb498157c5c4604b8af617b5854560d4f) (br 112 (pk 8 14 0xb394a28453d49169292b28c2a52092a08da8b78548cd5a5410c09635a4406b4a82b2a1a16942429c30a2e899424548e90a0b3a2ca54ad28681f91b0a121427ce90a589b14e58d0d5a4cd0d09830b79832e64d95e545693f5451da0990c2932a2a1a2c655caf841aca7ea6a2f6163434b2aae2ce2f2b18579635a475cb19672d215e3a4cd5c40bc5ed810af59d65514514878c714618eaf8b1a222c655c65d85624226604b1b3ab8811d7901f2e214aab98a03d204a14d431255c13ca55e42dc578a759c16414d353a41aca13f4274628e923459c508218c73a4cd54515) (br 148 (pk 6 9 0x64c58d650c552c58d4128e16361465caf8cd1975d56956428257ccd0afad22f6a5a120b765c0b55f466ad2afab29285c89299a484849da18560c2e557169504fd) (br 175 (pk 7 13 0x1ac9a84e9250c73f41fa8a8c2a4a66aa21252ea66a8218e12526a868929153f4594dd19ad589082bad23466ad51302cb8928b2a422820ae92ac609f3f463aa2c1a9e19a30a7e82bccd04dafa5c82c94a8a88a86e85c9faa8a6a26aa483f5510dd1972ea7ead2a0a2629e19ab08c48c28c4af2be852b3a0a527466a4aa88bc9ab0cfadeab8ce852b0aa8a6a2d25bc9aa82848c48cbaea21258c6157519754430a868d5afa30a66ad29287c8dd4d559) (br 76 (pk 8 14 0x538c09512422ca226a89fa5c82e4ed0b9435090a701f3f45095e09d4d426a2a85089b061314b28a951430aa2a42868a79132922caa294115722222228585544909fa52844ca50fd50446d4904d8a315753ca55441524d81f6cb9524d4434fd0a1544af06293a2145c4a9077146a894aa286285790f5455905783159d29545424dd0899da434c10c1ac610d2957117151c2e5570af04ea26528b28a517d314614be91a26a4e972a892104eaf233ac08b18c19b95e4b3afa2a26045f4664fd5e5650a71352bc2c68693621a52ae2a28bd852aae362a28538114c52745c48d17159d5142515) (br 184 (pk 8 13 0x8894f14158c2942ea84afa2ea3021423a4a503f5a5510bc8e93e4b4af666844c3f0549f6226628e965c1f4628e95ecdd5142eaac864d750b7ad25b865d751d2bda8a14f6145ed452caa0a1a09d11a2ce424a781b94f5a49095e2ce424a7aea03f424c088d14f294c55440a25b86eaa21ad2147498aa2a2a0f919d5a4d7ac63421af5f58353c43416ebaab22f635a13686aeaa7b2e282c4858c64d596755114f0b187e1975a54f5ec07e1b82a94aa899a9284257d1634342fa1f85f43f4945a81f94516a8694a21214a44d0d304382294c514f5e4748ba96310914aaba1a09607e295576751515928a21e5640fd4515928d130c5152514a537535) (br 193 (pk 8 13 0x10d10d5ec628fd0cca1a15e8aaca06eb085ecaf18a46d670731695d41ccc507e94257aa224a1daa28a2a8228a45492aa24d5090b926a19a0ae84aa219aa084b8af0c50c55449a94a21a688b39faa2ac62ce594b0844ad22ce5946e85d4fd2cab4a82115514624fd05743c22569545131892f260419aec909504505450fd18ea88495451d928a9aac215137425d155954f0c52a20be7e8a899a19a544628dd26a24a7e95e096374b288a91b21ab48dfaa24d8629350fd19aa885c8af0c534426cfd515630b1972374b08bead226a5a4dfaa21821fab4a928987e8bab02514a88b1ac21bab2a9e2421baa28a29da62437433a8aafa2ea76aa21634553542451) (pk 7 11 0xfe1ba628fd07eae6cf8304544dd151455090fd2a26689a95118a5cac60dd434bc8ab8a89355d5930a518a2f27e951092a125447eb12356c0ac6a78294970a54d460853d351755451544c12c212b39610c556429d5111555d130c4b2ea794628a0fe3f4a2ac626aab892aa22125144949aaae584b2876aa2c286690937443c58d253e44d45e54f28e056a29514549b)))))))) (br 99 (br 83 (br 167 (pk 6 7 0x9b14a32629ab3ad22d22825a56d14114d5a4fd141385c309ab3e21ad3870af618213a3051f0dd0c147dc760d4b) (br 77 (pk 8 13 0x292b485256955c33484866a6229a52569131445730dd2820ba274a307516ab48b487d070ad2b788f86e94d4c43eae61da2626e87d16ab186e13a33466cb98760ed28c434cd16a1b8ee4185c5412d260c5a4a6841a8a524424a2a8eb986e94d03aa8224ab9b4eb18928b4aa213169cb48ea1ba5a54d252ab92e02b33458c8da8a28a92866c7705aa3e1f43720c29a5a54512929a66951129495750a51823749903e99aa48b697b2c63aeb781b835ade23e29b8e49466c0fdb355d1d19f2f60eeb78b78334b969d6301faea25260aae2c6a8a62a589a9511516045256d1752a2a28eba6234e262b78988ee11d7b145262b98a0945171252535750611721dc9958d0f) (pk 7 11 0x6e86e14a2a2b48a89351352945ca824b826a84925504344528cd1faa2807925535730e100f15214a9a8b3899385450fd02b81e708cd5342624caa28787e93518538467c70ade26a30a709b371c03c7084a51d19a3845ca1a01e384a8a62d387f52c5a411d7916f28e868384471452a2e3ace0dd55c3f56713558c97088876a12495351453f428a849c2b985057528a534515671690612d2a28b4a9ab183e814ace4c55143c73))) (br 77 (pk 8 16 0x12925c35e8e97b52c0ac4c57501d5257310d2522e45a4b557c2d4d790f14d10f525730849522d42d5af57c470218ee04710c11c11cb4a82086a883ba92e388957c19aa68b6a922d2a2ae60beb628e894a8aa5b062c64c4a284c5f76dc5242c6e5a8a1c2a8b8e1821ba3046b1294c54b0e9076145434514e910c55c94a624182183aad21c22d2a2821a82525731692a208628cb4a8a878a09510dbb3eefb362a21d2a0abe23ade1735a41ad111294c428ae396a3f85248314d151212cdaae0fd20d6328217d51468446d455a4264b1a9a03a988c11315241251d11d5454b0b4a82534094275815148a82dd4d09d514fd1350ed5145154d14d454514fd26452c7e915282d0ae68f8cd8b4af62d2c1866d7b306a585c88aa12172a2ae6a38b89a71416ac55d1f14d2f6a39831931692f6a08b4a8e4181adab23e5ec47d8352c5ec625ab1ab22a08ea6af216a748b491529a3580e94d22a5458357d4f) (pk 8 17 0x1654c457d1d0cf4d40acb3a8a438afac653c21c791fa10e4c4848a793e60803c3b90e5184a843c330b625c2124c48729e2b852d4f13558c5448490e8f8ee528a888a89d2dc45413a4396e70821cb713e274cd3a41544e895057ccf254870af90e5883f87d22a5a8a316e0852a45149513a4543f4b538410ea289513a848b194a688d98af8a89c23f46b09d22a2dc545351fa1c222aa88a8a6a3f46b47c262b994129606b27447ca50b74c5512123b84b8a094538421cfd14523a4547e93547d9f08691d3847e84e96e25c5cc8785b8e150425d5159c20c3f43f5355cca5a3eb18424295454d4155511c20a312e2a2b89fa0a320ce15a419ed3867af623ec1a960a2544545152d224a1fab48868fed584a92522a24a4845aa1a334cf07710d4d47eb06afa9e5c873))) (br 175 (br 179 (pk 7 13 0x2d61792d5152c22da1522d51d2ca5d46688e9fa948d98c1ada928624434b0b0612960d3f1796ac8dad20af564565135ec226bcaeaa68b685b5132b26ac615095a456484af62da425755043f4928b5a3a4245a4a692558444c5ec9095e8daa20fe07f5a4a8b2e34e1ba5e56129a32e868b2b02d58cbad60ee5343f88680ec772bccf5ec12ebd839aa2c184b94d46d4f) (br 91 (pk 8 13 0x1f1f626a4748693608a90d5a5132125bc5707d92a314314a133c322a89493465cc5bc8691b16ac18ba87eaa2161534a4ad22d22a4cf44c2f19b34616a48484b063664381793f26c04715d8344c4a4b7ac628221a19ea69ab292b489494158c07c6c8fd54443c6c8fd1351694347ea8223aa4adee38e3871c9b5bd571dc46c29a525692a2898238505691695243355144c5356333c3fb5e19e44c2b24d82559118a8e8c29fa495510c29693144fcfd5242de868fd5044546094928223aa89134d597) (br 171 (pk 7 11 0x212212b084342750901f2e43f936df84d4770771724387315144c2129a95133e44ccb0c2b8e26aa483b9491c7545a31a333ea5889af61f77bca8b364dade142096cf87316f21a4a51302f2e413a438e113511d5449f9722d24fca890d1ba8999626a172cf8a8a264b8e58d3aea27410cac98211d5d410cc14d44d5490c2b465f40bcb954424a94a7e4db2e0c127c26a5c92e32e0a91dc5aa1a26a4249f9512e48705cb4e0cd5352958ccf) (pk 8 13 0x43421aaca42026b486250d504a48b78fd09087e3f4b911d4a40fc6e81f982172b4a1aa588e92522a5a43124f9fa9f84fcfd0cd1fa4744540a4c09fac4972a888e88e88e913374af0dd20c16a8985aa3a21a09d6acb9a3a3f9368d88681ad752c630aa897211327e504a7a1a10d282bd92146c315290f927e2524396a1415d41fd0914f484604b1a2a4fc5ed512e4cf0a095129ab18c49792a26047ea9ed581f5491495444fca8b6624acf8484a08b4aa24fcb913f4a468ca093f435590fd2921414353f0fd236a8a262ea5444947e87ea2a484454614fd242a88439255a4b91212d252d0d0a89694748691546d4f65c97)))) (br 167 (br 165 (pk 8 15 0x59447ccf0a298a2746d50d12128a2ca7ea3ec28a486eae210d3456168413640828cc516a5440fa8ea422ea7e9720c52e47493a4b89a8fd3125446ad652ea3124d4a896510d5d4b09ba30426ab8a6230a312d08b0aa24c4594435611c31fab8b562ca2a2b0b064bb1e2a223a49486b561725158303653528a3f4a89ba356544a2a6253867cb90a746c3454530267ac612e33c2946e8c14343146681f9baa28869790c55d470ab224247c604a8afa242494baa8a1b1374ba89098286ada14515c708678e15657b12521a262a28a299e262514e15a447c578b492e8db2e08158458c6898f16d65cc083b11d2254518f0c55151b053b1e132cb8b08fdae2bd8608d960d0d3dc2d2868049b35e423a659ee165334b48928cd1faba8b69791310aca62d3aea868989792caa289a9251795145a50d5f5970a2a625c47085d4b926a514cf5ed57) (br 125 (pk 8 12 0xa89351312742d68e81f9312d267d1f5145150d0a29ba4748688691d23e4da360c529a909511711c2535691970a89ba2258351415e868428b11ba5ad1b08916aa299e175534534b0ad25442d4cf997062b861bacfb06a29467b89897129a11d5a4a698146c21c7e8a32e2a88c294d10927c2e4cf084b3e4d85c8b0b56a8b0617246c65d692a228a1ba5458328d6b51c47c545ab0775ac07773ccba8a5458308739e3568f8a291b65c0061f235a8a006a8b06578548b10a11dc0ec514872bccf59c4d45a50d28a34ebe94d1451934344345f54526a385970b947d6b19e26d57) (br 180 (pk 8 13 0x8f8f70f716b6ec3dd8f5ec07701b3e3be2c2434f76cc5e4c298f01f59c07ca69255845cb560b97ed971632ce14e29ab3b5665d1b084ace4c48d9650abb266786794d2da2a42bc8d8baa12584c506e95e7ea8e30a63c314b918f29ab0843a3631e2e221aa6af6a3b560c13745486e98a28a848e12c27b86e8851ee10a5c870a36cbb8628a0cf21c16c8fa1a585570cb146b391b0cb0c514a384399467bb5e1363742351524a15232e4da1a06b494868b2a8a7e8629152c214e2a4564c54342f651a8a18a5145d5151892128697201e59c434beb2e9299e050aea4945d5674348d82d5750b93f48a94517d09b435255ec00e8a8bea4ab1ae21932bc28cdd0a547c55c9b12511624ab18f75140ec92ac2136382bd8bdac62f2c99af0af59d1b53497) (pk 8 16 0x7e9455ac5645148da6228e86af62f6b3829d1f19e3dd6311523eab8ab81d9572ce0aacb99f5c47d54d17b10955ca299e2ae424a8ab22ce2ce21acbaae67c5d5930a8b6633d6369c1cc47d9328c97028d7151469d512ea584b396360c25c20c98af60835ed1b11311329262841ace3a45ac2a5974c545161041a8a53567062ab25350d55dc311129a60c67833c9769c4245ec4e8f75142a55128daf03bace3dc2f25385799e3265ec64d4719e86867a4a13a8f8b597b42423ebd9ee4184258f1351975b593084ace47d83193306434fd2f61af60c67a4a4b84d94509710d5c429d4d5ec70a361a72ca2ced594e14e678a29093dc1fc3b4b50b394e3dc92a8a24a6c90925d63029c57ace15e8f8e95141ba4199a2361675d5451d2768334cf49429cfd54541)))) (br 179 (br 177 (pk 8 13 0x1646d6906e909514425750592d492a825380f8cf08162498853a3628a5c470866a9a3f5412dc534544a6b56356c98a6b663f64a4545ab366c7810c81172c18c79d70ebad2a6afa14e28a4957b0b95445ba824b8534a892e15125c7f0d392e1a725d4133c12e6796ed78bc8ceb7e322d39931a70af1a2294e11fac7833da51bf5ec7eafa19e2dc73ce10af3f5710c79b347c435ab10d17d454454c2a8adf88e8cd14a92a9a2c2514b7a7e2de1da5347eaea3123f5255057304c94e0b96c56d1793f460c3f499534514768cd1faa09250cf29a2d2534a09faba8a69155450f) (br 137 (br 160 (pk 7 13 0x5e4c29710a70a706f2a4af04694e84af611612e1bcaf08d14e84ada14e15e6796e18314ea68579ba7e8595091710ce84bb065cccf2dc25d6d5146c85ccb8983514fd4fc2fab08548cf2e219e5c49499aa28d28cd534424549ba0a760cfd5a428a7694d09d3747eaea19a0dd0a46695e2dc424a70cd2e551) (pk 8 16 0x21c4b95e28c678e19e704c94edf88a9311bacb84c854a1218a658af5bc438b706b04365d711811fa2e45bb0610a3142bc5b8c54246ccb5aea67ae616f5f45c43352922c65d752362525f5790470d13062e653b662fa60d7b0be91a5b894ada84ad20d632c3f44e96129c2749919e146baa1e11d1fb36660d651f91a531571514b0819ab8a8a584acad29f85e5cf0dca1e218b12c222a162949612f2b48235450c52f6304315bd0734fc3148aa3603e46d795a58306f4c55a48a8c11450c55a53f11528a4a4515795d4cf1150a719e5f42f2b9af6a293f0a755dbf5345645e4b0a9a1935bd7100718a4758305ca2a2c2a68b294d2e25ad7543d51)) (br 87 (br 75 (pk 6 12 0x1210529754252906786f5a460c67867b9e5ed735145ccbcab22d21fab98bdaf21451b51d1455654d051ca2ad284a7e0fd2e55111f2b2425410fd1254a46784394514533c434a2a52a3894a8254603) (br 125 (pk 7 16 0x5cccb86e86e99e1fa3146b6cc1f2306b084c9ba14a8484eb26d98c982183f60dcf32e538cba3606eb86d98da8d632eb991b21c47c212868cd33cb70528cd1baa28a2aea28a4946ead22d2374fd504474474fd1ba1ba4e8b29255845bc10235b063be66c4256b64d451c72d28daa236636636665d45434515251453f53f07ea3a0fd1acc9a8a3129f862aea1fa4fc689615441dc1859307754429d7573c18aef84093a46c514cf2dd4d) (pk 8 14 0x872da2dccb97b0dcc0633c03d715445d413cb528a2f6026b6a522126797151c9f86791f2f22b2d59931252dabda9a1021ac6253f03b312a8811adc90e0b206e429610c54252951c3742146ea8a0860d642a5224ab0a9ad9837603092ad26cd450dd28a28abda9abe819a2956916a2625c5454343354d10d00f5c4a69ba1ba1baa29fa2da565255042525357b062a52505b301312950466d5129a35660dcf0a8a3e18a2b2514dd1adb31dc80c94841a9a38ea39831296cc4c4a6a825b8de06b32e47c4748494e7083847710e0765b99e5c45ec8f96f3060365b8de30633c548378cba8a19e8e96e19ebd83791d3f54704246f6cc5c5251454c4495614fc5ec262bda8a0deb48b519a0de6e97517b2b2928379faa08cd8b4b6621a928419cf1a506f4fcba8b097573db30538bca8e33db35ed45193037a1a46d6910d5ed5912117b5153153573))) (br 217 (br 91 (pk 6 11 0x7491d03cc4e5c8e10d12a4026534709294745857529c20ca111f2ea29a8e93a12a28a768ab93a3f48a8929452c22a28f84b8a912a849060aa21aa288aa6219a435095d4870a114d0c523a2c2a6ae60fd21c5b29c73) (pk 8 16 0x7711f28e172a88e121c21a3684247f2e42ae8493a14551ca69575d451406a5a4dd4c4515092a450422c4e93f514fd0311523f2212a2906264e10b92c213a2e4fb0b943d511290dd3ec8e94d109000a8a4fca6ae61695145153f11d534fb3143ec16458a8a1295351d3f429a7daa21455cc5148e9f67084e88a94d3f47085caa2878e61451314a43354d5d41444c5294742a499094a9a504e111d11d2e5510baa8a29a8e9ba1574742ae8eaa20822d28e9c2b084761747c5f29c70c4a4234cd17238420487aa25385383f9722d42e45a9c20124c44c5292a419a5caa24399e2d2544879b10b12c2544b90b95045144c8a2b064a5090b514a504584b90372825450932c08d32cb90ed544548fd21c97)) (pk 8 17 0x4fd0d14113a495090c7a8a172504a695710910628edba8a29a504505475d59b13f1755156b0468da475835b43ecb9853a1233628a7da7e2da515410a922aa69c201d3ec3593f0a707d94ea2a8e0a35148ea9a2daa09fa1f643c08e5393a1f626287972a88474b4aa28d8cd8238b913a3f811ca73845a55132c534a29311a12eaa088eaa2282d78b09410a08ea2550920c4244955128a7d8b494d28a5451b14128ab996e0de17c438a294d1c20fe7e84a5a103fa8a534c51453f4424e10fd4fc66462884aeaa8b361093147e814981545ab04728a28aa695160ca709f9511c25385447f21ccb1750fd0475d43f573169314a72dc73))))) (br 177 (br 165 (pk 7 14 0x13a6c835945172c185c99e1b21b2a88fd1910c5584949c20fea28ce99a151424669451fa6e84d50d3041ac4a4a10c1a8a23a494b5314cf092aea21a494d91412527ea7e1026048d8ba9726442d4424b95b4a88d69295153129c434709351615340c258494b4e46c7f17518a2da8e8d3a6a5a86687f5146ad6900f28a5a44d4a890e34e3f99614e0d24a43bb4e6bc971290be6788e807a6a19e19ec1a8a16a5a58f2bcf7) (br 135 (pk 8 14 0x306d785b50d02b99ece85c89a99ebc83849a972988508a28d90b1334cf0cd3e443466a62a083f4c09751755b50d08d043a2667a8a3025d4c8a521454356153413a2e51526222a4c499544a70cb1790993840aec7ada28a2f65b529534734b2a6a1792655129c16d2e45c4bc931514a882ba9a2f2948a29322522da6cd45684a76fc6ec4d5bf2e60eec99c715126a2e6bdb4e6bccf55c5148a81f5451154c4a6aea252262a29511754d4b087f35e0cd15ccf55cb7) (pk 8 13 0x514534a294e136ab85f4b907eb8e1a2294f75149f8538204b75854d08fb1e8dad207eb4a2d4534b4ac23563dd7929c3b4054cd1fa2c2a696ea081fd510a734ea2874ca719e47d570510a52c2eb84a4770eb96e8fb6e0513dceb894a9acf8a68534a894ec7aaeb489297b2a22dc42474ac20cf3b45a50d5e54125c14aa88c2a8a3f46dcc1867aa20c55854d27e09751458466a9a1422a4528cd544f70a8bbeabad219e14511c848b960c196849ee12e1fc334f72dd416bc504d58989415bc5d4594dd0b52129a9251fa22618a4551b2c2a68b79d31ed29a4543445a88b19a67b3a02b20c066159720aa67a622623457951444c6c89890d4246ac608be90d454294d95342e408e53ba60d174ccf5149769c384a28a2b3a4342e25393f5e4535a10a6afa4342fa1589b16ea2b7e0a720c172514a769cd799e1fa434b087e9bf5f415cbe8528fd5c5451933225f426d0d5351f55d73))) (br 137 (br 171 (pk 7 11 0x28c2a2525932d613a2f6ba85d56b5144c4a2a922d6a896143c4245c89887e9b35e5452c2b994e17343443c43d7d544a486e843ad627eb888a8dd5f4544ba8baae22a23749943d45252cb85456914506ea2aa8a1e17d474565455cd6f) (br 183 (pk 6 10 0x28a292b49c30ac9695157313f1c313f236cda9213631226d9b54465c5e55917958433d6916160c19ea29612d2a48b2a7eb98585351fa08b69c3f57551416b264baa2a4c55143ca7) (pk 8 15 0x29c11b5356960c0928d94111b524b08b28b0af214d5ed3151425c25c29d4946c5949a829c9731429d6d514cf0de85ca3619d56509515bf05387733239ebaaca0cf5d56160da7010de730633c970b492e1069894e19325c8717932615e988b8ad2458548ce94e14e628679712dd1b0ec9b14c45ecc9af21bab4aea0c5057a6a315150433743746290d0b718aba99e33a1babaad2a2ab20d89754c40125799ea291b171236b4a92cb82e5652da43409b25ccd8d78c5474b68cd5146bd1b21a32edbad21691151da1368690e1fa3149909890a262588b498a678b68b498ab882644386299eb28b48cd5c44751b525975cd3f1690b95440ed932360048a911ac9a8a5a5731492a24a428a8797360c4348a8509510cd0794356920c46d730a8b2e8799e5b8ac931015ae6b483997543c5648d8acaea1fab4a82033cb8b2e98a8a262878ba91b5a5492c2336336b48bd93143d5129d6b))) (br 87 (br 165 (br 123 (pk 7 11 0xad690ac91d4d47ac1c25a85a98a8e9655a433c31467ada19a474e119b4d5455bc4244a498a1a18a8e93528ebd82483150d5a45a446a8a2de4c4b563c2944e8cb0b5314274dd15918a8686cd1d4d411a44833d3518a3855951597) (pk 8 15 0x21a18a8e833428ad2a284945708d11d314b912520428ad9a366788e90d26418ab486696551421abcab228a98a520b519a5151d054ad2869c224a23e49545060a428684f85cd4543447525086a8a1626eaca5482d51d066ad2869c223aa88434b513123aa29514d4870dd21a2e6236434dd5942d4628d4aca4951d26212931443535136ac84e890843a4aa290d5b446d5125c2b2868aca9a5d46cc1854d59414560d0d17b53427452a3ab688eb1213f5b4344989365a85c47523a00f25ccf16f28a948a28b09832f69082b93aa698a161474bdaa228a274868dd14a3046149896a544a6a6a28a4745a85aa6a26a5b50d084a8a23aa688eaa24d5c717c28a5356d14d21a076a28605b36fd731fb14537467c94a3a12915cdfa1abda3e19a16a9a8a29512640cd5cd45236678bc88685a50d5b5410d8a8a9a8b6aa2c1862866a8a5652965d47)) (br 75 (pk 7 13 0x18f1312b2b49410b4b82c18a08fdad219b5a58347c67ccd870d1d60d970dd21a454908024a94c402569086b86d98be8dd21a21c2349908d0d13748699eac89290d23616ab48fd5044848da9214d2124747ea8a17290890ac20b9386a29932d25ed8f08a9720a6468cf0574842b22baf68f88a84750d5a42346f4c1b9e64ca0864d6568d450a294e2b2d5b66cba8eb9860ca710d65d3f) (br 185 (pk 7 12 0x26a2f9450e1236a494d0668fa2367d8678fb5642147088d854b26b28709351524190e1621fa8f8f926210a0764199e5b8868374fb5654127e1022745c470a36a4b2e10d53428a8696e28a2759704394d0dca70cf10e37e2d25f45a5615346788729c51467b2e1d80789a99e17d6f1090571752d2a6a1a2d29891f1bd47) (br 125 (pk 7 11 0x33c4d4374b496d30aa29ee26a8f86e935169514a711b2421215155917d28a4c44c44c54546d5165c18a2dab494106798a2cab6a8a18a14533d1d19aa89ee171594594b59ee14ea087e83ca3a4945145a51d3dd5165c5b47e8b2b2e4c426233d1d24a0267eaa219a4947ea8219e4a40128e8cd5147ea925bade15929d3f) (pk 8 15 0x34619f46d9b0a770c3861bb661615a45a54916954433471cdd0a2b8e86a820b09eeb486784091b5a54901f59714a32e2947eb36b4aa228a4d46e9251faa094e01db6ecd8be94116970d9721c4c4234668fd5441948da920ac96a8689899a3f5412dc21c64c67bae19f10e678849614a59b0c9b562fa8eb78b48b7a8a46c3347e91d11533c3f4a0a3e5b89488e8fd2dc66d9701f2368fa8e23651410c7e88d9ba47c515615a451d410b086ee194eb585bc5f16b29ccba7e05a9295ed69083524a880fcdd159435410a088ead24a5c723eb58e3983252306a08e39831ee47ca0ad65b93f05125228228ab4b062825a59b0995ac212b48b4ad62d637e60d695ed1f51c6f))))) (br 207 (br 171 (pk 8 19 0x485450874742daa2a1214721c0552956d07323acba8a23a7e9250b9039a8e68ccb96b474515312129a82e5350990b55d421d45474668439354249294618a3f41cd3524a34e42460b2600628ab7b464d9f62622de84898975212a28cc8c12eaa48628bc9fa04da1210e92ade01b29c60b7e3328fa6a2da4854969c23ea289aa12b8ae626224a484275715142751d0b6a3a2b24752511d4d5990c528a2da8e925098b0a9aa1224a4d4c152c22a4947e97222a495715a415c0fa9a8c547415d090f73342da259020be23a5148a91a24a514c51752129a9726784d49d2221bd2d6a299e28a988f711d26a8485c8fd5a431423aa2a125a515384314334fd0be98a2d25f51d0c54947ea96948322b983f5735f452c1dcfd5e4475750cd3dd4512518a5d45e54b4a54d) (br 165 (pk 7 12 0x24a29a7088e9d32e624ad986cd0960d6d1454d47e86285291b5149a8fd1ab18246d4d08318a9293609498a84931053b063b92e1115b45844257b0875b51d02f96d474fd08893a2da848a6a366282e5094d54704eb065f4cc8c10b928a3844c57b56422c1e51d11d51460ad20f26ac609594a44749289290e0875643058972d6f0a746d97) (pk 8 15 0x28a1062f2a29255042929a99d28a878a29f61453ec9a8878dd212a0ac20e12da096bdad22c25b4fb11d2fa0b6b068ead24d5492827b8a484d5491755150f1413ed9702944e93218a3859d24a2debaa8a28a4b81b821d1d3e46e847ca75056114512e2c28e87ea4223a8da9228a18a5d44848ea92504708384cc975515b3565975cc60c4848dae628aac8fb0baaf20bea084848dae619a4c417ce143d4929c3ecb481cc5a4a719e628669c2212b6a8a5044253522a7bad612e0561cc4b88711f22cbaa8a19a37aa2ac21368da9a0bdadeac96b2c223a2e4669090b791a0de2128fb06b683e8cb1ba10628ccd2a432cc508118a1066684197211f22d453f45148483056f2364184259b1bc1cc9726d6917b19a159424ed26a3f5410a902f952b48c50b79365b45ad975142ea8e845a8a7e9353ed47))) (br 77 (br 227 (br 171 (pk 8 15 0x10d2d21154350f29613f514515a13ec1cc2a2604fb514b488a972584948fe2963ee5245356d3ec0e694ad2a38d3894ad28f8b48b68ba8ba9515c5a33ec5145d5b343c69c608ba97d6145d56952d9710d08e9091828f9973be7d8b8a1e292b4b26172514868848ac972585a110d2c22c230264d094d44754910d5345d45c53f21264d4551c4543748a8c15644c9711153841cd6927e5243ecba8b8a7ea2b2eb9851d8532e2b223a56470a6a524a289a94565d7305c58552c322ac985342b9b460fb5a44d4a48aca8ab990f64d6f) (pk 8 13 0x51cdd1511255645a5493ec6143e823a8e24a0fd5443f54128a5b9f6c98a2853aa216ea4811d5151da314930228ac9a1e2c216d425690ef945236b49f623a514a48a2853a3a495515bd8310f0fb5145154d2c20b4a1aacb2e11d52429cb7a8a534b714527e17545442545564564a489fa8a0062dec1a3ab48585690fb0734fc56575326a2a9aa3ae61856cc3e4b4b062b223ab0a52252334a291b53428c46d4516a3f43f51f1751835a4b78a48b7ad213aa2ae62d210aa2a36cb90e2ea2a2424b913a2121463651d07d90ea29ba161434c11592c25c447492ada5cd3f0c0b2e2a2c1ad228e2dac1862ae6a68a38c1aa228acba365386054510d28c154b51823645b4a8b0629a304494fd5cc72c408d90ac90e5a57317360d971dd4b)) (br 217 (br 171 (pk 7 12 0x19333621a13f07d291c2cbad22525341ac8712e29c8f830498a521824c8e165d4b04c83e0560b95ed7529d0f1a1159384304be89fa8a5d4b4a9ab98419af32e0dd5ec3b9af23e262cba9618223ea688492529a3048d060a3e28acb8ee0cd4c4b95cc172cb81b88d17253a1ed38b48a68238be2d24445c94eb985145153121a539bf1a74a50f35e1320475ccb49c235e43d2965c73) (pk 8 13 0xb6865cb15a4fb19735e9f85a54d2520fd51498853a3a2f8b08c2aca8f84245c94530ab28a68b51b2515611470a75951f69c07c5648e945594565750a2a5247429ce15a5970b530a16a212a2ada16a3656111d2c25b49711d1455a451462886aea4756d65c424474a2ada382b4a8ec1a961095b468d851721828f93118325c66c1090ecc89bf4a4515d75a428a2f82fa521694a4a712925c5b48fb4ea5a8ebd8b08c79091424c8ba93f1f723e869615345148709fa8adf81bd0908e16108d46c161274fb515a50988fe14aa08d909d1a2a2a12538538a29092345c92e14e4948a8929152d44c50f11b02b5d54521c21a6c8b51fa2122625351f0c0a96c1a8a3bb4e332342438e10c159477d69043ad28d846d310875153f11b1454fde71312d2d583854b1755155965d73)) (br 171 (pk 7 13 0x5d45c56d322332c28acafa584584c2866afa4a4baa9211f4354d27e12565c0eee98bab2e0776c4ba9255bd9b52c28eac8434c121234ebaa624fc264709312eaa49251a72ea5f54d5cc534334ac8a894d4c50f08a93169cdf8709755244354d5cca5af62a26bc3ed1f1812da5cddf0e5a3a33623a494fb5445cd475bd93) (pk 8 14 0x4194e19766d69070a3a494474b73ec3843753143c08eb485b9f60dd56498a1ea48a88868dd2d25d5591754c45ec6c8b74254108dab22421a74751b52423653a9ab984187e9253ec25d832e69f85951f03f4348d8c296d1594346c5754c45d45c89d236b980f91f2a25a4474e110d5b5830585af1291b284b061734c43158365c9752c3a6e581cca71b22a27eb4652c624314c09325c46fd4d1fa0239323f56f68c5bda75cc60452d6965c2824b8424991a337e26284aca504a484c5655c4b494d5cd7b17364c2a2362b48b0ae60bea5865d4b2e64ba3a16925c14cfb2e64550960d47)))) (br 217 (br 57 (pk 8 15 0x94a8e5ec1c208e94886a9a332b0ad2ab8b08b4af60c229ab4aae4b8584a2a6a28a628fd16116951ca08a3a7ec1855d352820332e5450154fc514fd26427419a2c96e09d55d3521c18aa291b03558446cb0ad2a682d80a4b9212a29613857303087e962374a68709314d557098935131375571a75ed5143c384b49470473dc11c51c2e494aaecb92e32e1ba65d570ab8aeb98a089aae6a390e09751c14d66d6955c1c2b0870969515730869c28794e6585c8a097b06e870ac2b4aae1fa384515351ba2f2b0ae615129a3743853555d0f29c0b25085096129cb717c314545470fd4fc10ea393e2822caa28a2b2e2125a54714d4fc5d47099727e29aa384e8dd21c9f5ccfb) (br 47 (pk 8 14 0x1a219a384a117329621a23a4349955ca39722623045c8a50b951c4c4f707f10a1e42aea593a304344b521ccb0fb2d264c705831695ec5d41f6d2a3a1695e4e79d71296fd7b11d1cf23ab6b06a5822d7516b2749f81a8fd26a5c88e935585730032c27b8515731734fc5a44d5590b928a172baada28a7084a5754c44951d52d971450571ba24ab0ad228a29a988989ba2da38400d314d50f1971c35b4b0844aea23a0ae6794d4945a4988b493163c4c57b5e54b0cc8bc89a99eba93f5140b22b93123e4d4b9070af247d615cd5729c2b2b487e91d5444348fa820cd66c3796128219a7d8b4a3aa38d79834fc4c4254b9050a524286f1255855711b28a12a6888e9452365386694507929cb914527e23eab8ab9724e8274b9145384a15ccb7) (pk 8 13 0x2c25a4fb27e1ee2a49a85c9693f43f40aa539475b4cd16d2425a5090b494e70832c8494510927e5caca32e5156915115965c5a4fd5d58f52c4c492887a6a2365d54d0b5504296fc84d4a75d54515917550428286ad246c12170d75236a2b2e109584234b926a33226a84886aeaa2a8e0a929c2d45a54565d3f05d50d51ca68ba89d212a291b1974fcb75cc3dc14ecd8539353ec5857337e47d47077c832dc2dc7714732db70239eed78275510fb1af64d452b25cc26253a36cbad628a2623744fd0910929a3f492a5227e3f49297224ab0ad22b24d45e5451c207f5d49aa6231224abe8d7aeacd8658a69691754c4a763d4b19316d3122da5a4c996b4c42e44c54b5e4a743c33c6590919a3841dcb710926abe892ac221229a9f84caea2124fc4d57533d4511f14524a468435c32dc708ba9094d4b95cd57))) (br 57 (pk 8 19 0x21a4a4cd0baa1a44494a62262b486286296228a4c5352e41f62c8b6a6a708be894ad284823ac21475c4565890c5604a68e59895d40429a95144484b4616d2a25f5451113f49290f5bc13a4394d087172056a2876a129a8254751150ed5149929a6284d56f109514b094d3843344d4a29c27eae628218a28a708fd1975445d5353ec454515975a446cb0ae6b58a085a4a15cc87b06092929424c50b932e1faa38f717c2522a88788aad660d510a28b22e4fd18a1fa2828694d10d584e107f1c22da3857315160d0929ca313f03fad2ab98303318a1725f4a28a2ad25348da62b984347f0b94c428a5a4a6a62b998343c51c2a2d189294d1fa385731351fa384a8ad6539f64f87b8988cbad651cc19af0b50a565d7321c08eb48b4ad660c384a2ae653852a1e6585a4a10a32e421250ae604751c434b094d55c236988a2925131315095cc334709312e660d0f29cb7) (br 91 (pk 7 13 0x5ca8a1155a50900fa1212970c51559013584a4ad22fa274b0aa216a262585450aca1ab4841a2a8dad624a2fa4249293a28a3f49297203e17565d3129a868a38a6a1a58416d295a5570b0ad2b784c5c313164c1c21482ab264c56f05560d0f0491754d400c8690f2de4e8b908521a0551957513aa284a89a97221aa289d424434a294d46d73) (br 101 (pk 6 12 0x16a23e4e84fd152e401ea597351411cb9823ade24a4745aa963f84e85ca625842d4988c1564a681162a89d5cd450a7424a08988b90b951484a969a8848ab94d45429d6938455cd784956952d51) (br 81 (pk 7 12 0x47460c23a53a8e1c265d73514155290b0952424294dd0a913a0aa13ac4a3a1615148a9c20e1312ab983424a743428a6bd572de0aa4254b47c1fc0493350d29a474a92a22740a5434a93753104699a0fe84842545544434fd1153841093b47e8ea2129289886ea12429525082f8878fb5444748a9c20a5b0a545473f4b9) (br 103 (pk 7 15 0x3345d4b50375f46440b6548e166d0d2c2106948334a915742470846d9751414ea2aa23868a841a6a0fed7ad611a1095b54526a28aa887dad6c1853ade13f2127d82ba626bc08e608b543465d1b5cc28a538a2ae628ac195143c0f25387f0aba2a1e429d094d42b28a9c20e12343f90f544b9) (br 79 (pk 8 15 0x15823a1eb787ac3e94e3ec29cc198f1ac14f038b4b1e98a965ac5a4d784ea1e14ea5823b36ab89a84344766c5a4a896b3ec4d44ea96a38d38b48b4b36ab853ad608e2aea5ade3f85a4b59ab66c2229894507d4a4508505591a12eab489a8ee86866a4aa585a4a8b065acfb65c30438443d3522a374748fb2744fc65cfb0708cab4a8ab9829ca5aa23851b1610fb42455ccda960da2745296b4d43344e8a55442848689d1f61f6a8b2e161514474b5157454e115102b1ac29c5154b11d4d5473f4b9) (pk 8 20 0x14515146c3ed3f0d199351dc30a8a8a112b48a8ad6c18a28b5a1a444262b8892aea2eac08baa1a26a3f4a89252e4474172baa6a5445d48ea8a4959717124a19aa6afa24a4245157d13524a5cb26098b2e86ad67d82394d1512e4b0898a5249427e86858a52cb820d2964d6955c51458484ad2092a0ade2b2504709511513229a925181514614fd0b96ec1fc7b4dd1824fc0fe5ca62e99c316911d3849a8fd6ac2da3f8ab898ab29a95107f3f5a30ac94572c505312d22ea396b4a8e46d9711f1694c447492b2ecd84c5590fd5441ac254a8a62b48b4ac2c78a6851d4d3f481c92ad21ba3042248dad2cbb06a58b085caa21ba3045c85ca6263d4b1311a71f61512e5890b94c59b09a93ac9aae056c1a1e2123021ba8a9094c455c849f613a0fe65cfb070ad298a8a5847ac2841b5311fc4248a8b54d451428515384b914d46d73)))))))))))))))))

set_option maxHeartbeats 0 in
private theorem part4 : ClosedState 279 (0x22000300080080000000000000000000000000, 0x8080040000808000000000000000000000000000000) :=
  br 167 (br 159 (br 121 (pk 7 13 0x1521621623b92229a4345483046b0a66294a0c675803ea88608488b92d4c51ac9f075a1a3540630ec772e4930588b53c434c54972438af08716b2cea8822da7314830b90833ac314b51525f8528b116a24c5f9610a92e4ef) (pk 8 16 0x15d3742d2488eb16a365250c118b0ce232418bb47459c0ce6c8b09828c864d8b2ce5ad5109529659c364bd162698428b4a962c4c5494b90e50791752a4eb0e136418abaad20172d42e4d90d92822eab095211d254ac9c21ca628b48eb5451105a85aad2628b48eb1b2a882e4850b92c4d34950d0b10d919212a5c9a63bc5a4a698a5441d64a94b1622d49905894a39429a438ed4940d35fd6916a8e98278856812cd92e44889f15e29a0ee14d2545348e8f25289f3045e8788789225882347794a14a70877ad6344b515e458568474a59b20ee489720a65a8af24c2a2868569620a5434950baad6b381b5191192e4708b5aa27d9760b969c2c24ab260bb2945cad612a06d2546294a0f2584b95d422c2cad9b260d92945cad6b384556b19f5d45ad672bc1e22d6b494a2e442c912c4830d916a20c498bb09f1262d641972043244608930c12d2544489762d4a52fcd5)) (br 99 (br 93 (pk 6 9 0x35658c29a528e135434ea8870ad2162b1a222320e2a8a4a1422b4495510a8b229a8e15ac2b46cd630434d41ba2b4a10ad4c4b3aa200f58ca89c2071544544e120d2f) (br 65 (pk 8 15 0x60897a3a08e12a578792ea59cb5a9a1932ea59d4d4642b4ef1c20ef5d42f4629d61622928c897a6a578e14542e4588871356646cc4395e08762c4c4ef6ac2c4798d58f22bc16260b26cf862c550d9b4e8c82bd8b3144c4ef5d434e15ab659d5d11d0b13ac464b90a6ad657a420c121c0369795a27c04a8c8c52e416c9092f3ac708ac92f2ce5780cc4448765c21da70fb0b969d592420ef69c385934bdab54419c7889a9821972b46a88e9de32e628af5d45047ad4d59c1222bc5c98a355210eb2421828e8b395e2e4a88d3a6a23a778e14bd63) (br 97 (pk 7 14 0x3aa9a454304708d91ba574a891544457459d5122a568a8a4a01f69c578932b629a4456319c4d44347691544415a699351c256cb3870ac6a685d5e318b52c504a5ace9291e0e15447784388693534e3b89704b23d630e12c6b3a5e1494d4305210869a63bccbad205f59c45414d6d1a2438af5443ec6092f58d6b) (br 105 (pk 6 12 0x27c4992a58ca58284932442f4768f30b514d3042d4f34742d48f21c3241dd0d0771222d44ca4a23a60816d1d03b4d4a582d98210e16d2523c1825a8a59614748681dc674949308f25cb91c22ce484af) (pk 8 15 0x2941b22587096a6a89291d0370fa2d4c50eb23a3145330425ea89212e4304a59513cc0a70f8ce2ea57431403692942608b51912ba15d3142b6aea6a60b3e2a25d45b59f2b6d581d9a718367cb3a961586286291948464cb3aa230659d4b19f19f59d631690ed18a465751755744bd510c1aa20264c45ca42d588e836acea5856478434a91513b42a4c51ba3646acb504a91e314768989355acc10ed24223c3e8b512216a709aa15243421d51047a6aa59e60775441c43cc2d98aa5a4acb87586290d121077544a59da066488e12a44f88e2bc47418abaa2a0a164c76aa223a3b4628509aa9080d850a42b183449522a242244c50a53b4a90888a62c65d42da5e2ea7996a0674bc544f31512ba9a8ed2e4ef))))) (br 87 (br 121 (pk 6 11 0xde0951bcd31511192a26e89522c5444a92616718c2e4930c13ac64ca888508710c1e45f1670fc6fc21d5131e3aebf8b388764c630788c62624d58f2fea5916538b383793567c83) (br 181 (pk 6 10 0x2516713506b1166a8b970c091254d563551034c9162c1b46a8ae1a65aac60a68d6122589aa24a1193554d42d690d5034c6b0a15d434d633554d02b37521) (br 191 (pk 8 14 0xd51d62ca5342e460898a223160931a6a690b314d556411c34a319c21aa6356d14d62411a92878a9211d6ad616cd2f0535253c45c8494491222d4d52c5690c10b54446343153535418a868f105d8d3244d526a4a8a68b49aa4d40be6aab23c8928629820a66a962ae8649b319f6245d56d13230429ad5822c6b3445c835942142ba834d4d574d5484312c193516221690907a5e16214e9785d9aa2bac624a3ae4d4b904708534cf109a9263124d4d33554b) (br 201 (pk 7 14 0x29bce1a6cf8122df9aa2fa929115640a67082e4c11aa2b4c560c304284629aa2e44340bc14c628629a6a69aa063314788b930488ab2b481ad595441622bac607e574304ae8b129a758428c79625856916aba86a9611631b95a46a8b1ac2a684946a9a6172368b578c2d5831410fd670850ad18a20cd51e22e420c7d89aaf2a896318d020cc516d534d511d2e46241158d435690a758dc70d9ad2386a88a08c198d545c759d2f) (pk 8 16 0x5346fc3545ca4a356589615a41d6caaea1c35d58f1ab60c2eaa69830b9305211251c217a2fa9658c1ac6ac47106106ba80fa9607143420d21296c485346338452d3505ead24841ac7896163424cdd544242625693763ec434836cc4846ac484a6b12162634e1b66b48b28325255a4bea96df8bc8c4ad2056bab3e16d2c2a897517567ca5b060a733e2b8484a0854a9ac48e10eb4d414d510319061525449311d8b58c384df8b0aa2116545b30628d51e2634635611baa8b060a715c312545bf62d6359d2f))))) (br 207 (br 165 (pk 7 12 0xb923cd311d242458628be9893065a58b072ad2564a08ad9594d45a4ac93522c07c5c9a647a4a16d23a45422c384e531422ca923d1106b19712526a314b91692da58cd524c5e4b8878862ad28e8bea4a2c62f26aada45a5e26a474ae89a8f11aa608929350913144d4ae91e007294d522c17c4788701f0452e443a3a26a9891534cf3) (br 177 (pk 8 13 0x1ca5a43245c4c49b210ab4a1a1da4548e9350b11d64c48e9e226a5c9820fa2fc34cad16a2ec2fc2ceba92125c18a4a8039620ef1693154d4848b03712e23c9305fa6a42cbb2941a6589c217e2c4365412425c9aa2ea6acae8a08bb3546e4b90871c2314314c310d29a5748b23c30c5d4aea1a2826a8b92c51120702b2ec2b89a96d17c2ec830a69de0a130535085314f10a094a2f29a89a98a11d25c830a50be4989a9760ee709aa10d504588498ad0833542ecc14d4b905ca6a12225c8309a80e4989a8039262d82d88e94d3147080f85b4d48b23d2f) (br 144 (pk 6 10 0xb4a1a23a21aba98a16a7796d0ba8f25c8c11151891a6a68bfaba23a18a0b26acda9822ed4d02b176374858534a13bc3b46e98aba94a2e4d5) (br 174 (pk 7 13 0xb522c2b48310e116708158d32e4618eb0b910b232888d390b49410c4883e92e02b69c8b12630c056c598321a3c4eb5344941720faea03ead8a6ace6991e24a44423a478929d62e4c113b1d67289a8b91d6ba85d60f1c21aa5c9a6c98239b321634c12ea6a1a24a788708ada4a5c82d47d08f24c564d3007384114b93557f0ef0bf1063c46a8933041266c8ad96aba8488bd11d2d45888690e4589a9d60b50dc2ce49972192438b134cf3) (pk 8 16 0x8c9352b215a3ad0d1350569b2529aa25e15234c01cb39caa68038c32763ac3ace516a03e69a4a1894bc70a3a1ca5d469a2a0d31c4a69150a4ada08b5f5250692da464a48569b2216728bb534a50bf14904753420d0b304304d31762d414a534c54bd1d0bb15a2d4534b1384d50b10529621626a8e55340c15f4b10a535434d411925b43bc5c4c13562e2698489caa6a4a4c44946a86a92a00e798284a94bd1d3c4175184464d33cc4c460a5e06b10e2c4d318292972193494b586c8e50bb384628eb4c41cb038548bf17f2ed0b0d515a69a9a0d232aa094d2da12e2945c98a18610a5d8b914d2a4569c29784597508d34cf343569))))) (br 75 (br 165 (pk 7 11 0x2222221221dd2519c2343b4a926a1975a49098a0d675849986978978778c54448106294a1ca31e929210e51c44945ca6a234c311526a0a897231a4a44418d613ac4541f461860972929a64782425c8d619c3148b0a118a24a11e5fd691b2484b934c17f4bc8b3bcd5) (br 177 (pk 7 12 0x36459d6900790634c8f16909113530d6114d3c45c982095244535210ba92a2c41dea6a421620931dd215fc1624591e5289a9726a821c350352c403e4a9b22a2758505a70633ad9310b0b38f2c987e1aa434670a91de0a658afe2d222c544c30b12a27591e888e59ab06191e26226a544b962dd71d33ae6cd670a89352e43948a94d0ad4d44d4f100f9754d4b93ac3640fca510e11e11e2598607e5d890906d9b4e052afe1aa498831352e5a73bd2f) (br 144 (pk 6 9 0xb495208b09930d75314778ba8ed23a434594b964c10a5caa20c9a5e5c98223a2d45d897860a9a1933bc3b4c55d42ca97aa252864d1d2e4d5) (br 151 (pk 8 12 0x16c30cd91613ac4744758d0d958463475aca5c4356ba9612e218d5d42e5712facbb861b20636aceb0eb65d8316d2f22ca5b58d1792ca6c8b68c5aca75b2610a306b098d0851d623ac6b26b3aa21d62e410a2c4d52c22e4ef08ec36192e1b66376564434c6ae20b23c6c6b2a6cc1e28e90d62403e45860986e1b2e0c96cccb822cef1596cc24ae1b2e624a6b56bf807cc532eb383c46a8be9723122fa6a82c9852fa5ca3a17286b2e1a1312cb8475516cd6764d69) (pk 8 15 0x2c46724a584364494eb5d453421aaca4a2ea6ab4e1e23545c81d9d61253ac8f60c254488498d32e4444304d330c524eb5fc0b94d4d91352d45358d047ab2c185653507d2d5750b92c41722990e29a444eb64c69c18d9359c5640bcbe8699862da75afe23ac1869ace23a30c6ac619b224a75aea8a8354929610d524ac7892b2eba8c88d30b12c2fb9e701f11523a4957562c44492b2e478478a689da4ac5ab22764c45247dcd5a9aba88c8ef16d232e19973ae6cd595fc0d363c354a4b2eba8bf83f11e65cd9ab2c9807cd336665c34ccb9b364d675a412428230cd969c444eb10e60c2e470d2515b445592ce18d20c75875b0613549488ab20b6364488eb59c2e4244b3a4a4448764d51))))) (br 165 (pk 7 13 0x72b06122395111e61a6928bf9251e634d97076b86151495690912a4244d32e458c5c4b4a3a3b417aff9e60b129424469972929e20b913e6985f82a8c111a528979c24585284895a2e493354574a891515d5a43843bd7f6343b4385155e56118d24a2fe494f11632ba6a854ac23625cb4e3ce5848a8ed1ba14a1a65c9aa9084f830478aa29285ea2a3945241e6ff815aba5d4b91e29a8b08b9384eb) (br 177 (pk 7 12 0xf39525a4384d943430c5d9e217a434434992e41727585e952478978434a90d3455690d324426a979d625e6c95a23a45415af3ac2262788978ed0ed1b29a9726084548f1613b42a50d1ba25e2e4d94440a523cc11b21b23844bc535211625291615a12a609262422c4d312f17e2c4b49212ecd5) (br 144 (pk 6 10 0x2d286842ada3bc205511692ea2da869722c26e88e8b097260820ca10691325e8b10ed0daad2a691d1e223a6c8868dd2eca511d2e4d5) (br 186 (pk 6 13 0x6a94a14a8a88698600f4bcdd8f32c204ab5875c5d2c2c799306a9d72942e4bb08f30c49afe1253c45c8249aa435975a40c1254a5049a3a5c82e5ab30cd904197230d5d) (br 174 (pk 7 14 0x27dbb1253cc366e18f32fc1bf244d51c349479ab22f224ab8b4e17e0eb2c48b08b7fc316ff9bf34e31ad9ab21e22e4758bf10b1316cc3bda7565ab5fc534438a69d610e5c8708b91d61d61aa70a9ac8870cbe9693544d4f121a4445f41622db16435251351c20ae2e4ef366bf82bb8e06d0633ad7d2dad3ab2c986083ccbd06a9225f85f9b217e4f8b11c245893087172384bb1611e65b4395191192c42e4e13ad83) (pk 8 15 0x4943c42ec569aa3cc9290d152528979c225e494c3078a5e2d83052f08f12a2fc5e84995a6a86a9651da4949a972322116c1823dab4bd612444948685c8c32fc3048885c9e626a92ab22e2584bca5e6c89a8a0a223cc64c8a89a9792e478a5e21a3b45e9913064bd613ac0fb7fc6ca3a45472885a1a0912943547dac23c498b22052a765f486a4a17d494c11314444748a90d3cc5ac624cab162fe64d7d1e2176364708d317a14a61a1aa6ab21e732ed58c48a8852a3a176709aa29a2f28e9e21e6494b90f391a17270a1ac9845486b26b583bd2522a1de1f51d21a5358b4bd69))))))))))) (br 159 (br 117 (pk 8 14 0xc4959151162788acac22e4544a684aa4a1525444f4b55846082d5253c45cb160831dc6284187722c5d462860b9e53ac60c61dc176d388b07721a5fb062dab197319c52c2445a91914b5b5250e14f44f42342d45fa4ab69190e5384564a584583188b2bc0ac933045745f857a969298a9486283f9192fc5b54b09cac2272ae9da0c162c70a7a5c8578d90a72a42d2564ae8509ca70a2217e2d4b6a4a86852d250fe23a5488ea3229616d52c2355912a2c4c1314f15fc2ba50857ace16a868434bd1fc1dc24d590a12c42c5730930a51dd8310d0589e2a691d59ca58488832fcc510d17e54834e3b8bf60c2fd7309310d10d314b0916b3aa27985d56d16d2a29e8a896d494584a88a8a820b552c60cc5aa2928229512c69e9721690950832f476acea886882954d494c53c52f) (br 157 (pk 8 15 0x9e418470ee16a779aa172454c10ef0589aa1e29291521ae3b2214914d5e4770ae9622f25a9de162494ae9e22e41c2aca1acf820c5d8cf94a6a90d1725f82c53917e1aab583545319129a45486ad6cfac618a2c405cb50c99823b8bf0a69de7890d0672cc1dc5f976c1822d250793541162bcd521ac681dc535b72ec1c26a916c188684a8bc9e22f286a9a1aa2e4634c50d53855d67d671390d32c25650d048a4a948b91aa29a1320992d46cac29285a814c170d9254589660a53bc5984a9763b87792e2fcd515c35415c2d4d521a5286a9c20a738429cb934c3b1792ce5b434d691671b286818a358b32c4f106352559c5fac22d623ab48f12525854914d0b112e8a88a982acb16bf86dd930acb8ec88bc8ef67c434bf14d10d5645fafe29a10611d22a488a522c5798a5b425cd359cf3) (br 112 (pk 8 13 0x15a9c8d94f42346e9510b54f4ae96d2728a8a69590b339408cd914d1594546c8bb21429a548574b33642a2598d1394394c54445e4395691632d2a08b3ac22ce5049eaba12a4bc539b23260d162d6b544ad43400452cb0a722c2568a8a1a2964bd1d2e405359c5fd630ae95a2ec54a221669c9ca15a15a7298a1394f4b54a42c41c46e8299420995749e91d163374772d41dc2541b47734c0792044f4a51320f259c953648b01706e8f213c59d6b22c2c6bf80bad63b82584f0078963ba5e5a9660bf916598b91a631637462d6d23a0a69e94b2d49300f1f62fe5981588b59cbb06d1260da4548b0171264bcb52bcd5) (br 142 (pk 8 13 0x614baab259434d5d1a75442bc6991905321c5f85faa205619d4b4945d42cc62a9618362c0b2b48d959d514bc3bc52cd30c121c579e618a49479862a5e0a75a4a095215230664caf54434c2e55929a4bc92892aa26ca1a2a257434c5786752c2b277829cbcad2a8a5e24a5744644a95d5a45a98229a1fc1a2a695215e52cd310d544f33c42cc2fcef033b16a58a5825ad21a362d5918b296ae82597e06e06e2e4d318a59afe11967d730cf9820f2598b559c2fc5d8299060a603e4985f9067785c98a0b522c498bb05312a599a6b18bf8078da2165a8832bcd5) (pk 8 12 0x4f439462a5205619ca8a1a0e518a949614e404359c2ce8a98a868728c53c52f00f18a0aeafe62a526083c96904f2d43386988b13e24c33afe11531413d5112619d2f10f12f10f31ab5ace419aa0570de4583e8b52ba4a5670c5544419e61a606e20c59b161665786a8f31e236435421cf35450d0d91512f4344ae8ef2a2364d50498a63cc5a477a5e1951e43556125ec596a9e97210d444608159aa2fe29cd32160589666984898a3bc234bf059a9616ab08ae94b4a42ea594ad1aaa09da25244497a1a18216a5a4d5086ad6698b5a163bd3d2e563))))) (br 151 (br 165 (br 177 (pk 6 9 0x11618677b161bb30c62c8b0db91677b3e1bf75c1da458ae1ca2b28e94d26a2f26fdd723d7f0931db23c3949a8ee29c50429d8b30c23cb30a707f23c8b09301b22c618b35fda7) (br 191 (pk 7 13 0x4586edb87f12e2cc2f25a4f14c42da498bc96d4d419cb32e42cce10c103711e4985f1ca3842d25b51d1c2458b367c12f0d8ac9ca31618247ac206e25c4d4a91b208a6097226a1524d51d3c4c30f791629a2b29285ca6a498788929722f875c6b1160c53c4c329c49429cb908b354b32bc292564e52ea24a3b447ac2262182315252e4344769253c4eb) (br 193 (pk 6 12 0x2fc19c5f0c736e65c8733e14e578728639da988b09c218e37e314728b52824948f0872fc4741dc5f98a4c470b6e346cf85c8f165ceb) (pk 8 17 0x75c304ef0c4bee22a77ad22b211677ae21aa2f2608af1ca22d6d0a88e126a594af1660c626a26a4995e23a4c4709162f82d4d505d4b54d4b90b93acbf0f30e51822624598677b6e2421168a98d14118e2e46aaa20c6354e505d18631431d6d05a91e75aea2ea5b4312458c31668e8ba88eaa25c8929750bf11ea89d618670ac2302634ba9ab2823561baa0aa2b8b4e23a24c474f11aa0768fe242338be29cb91c20061fc908498908ce5c8475693c4c30339752e4174c307f0c124c6191e7585e4d50ed0ce5c966cb835812e5c8f10c131c7732e03e2f85a9411351cacf831b2e47869c632fceb05a8ee1d63325659f1752d48f08f17d1d1c229c16ad388e8e50e567c50412da30c1485972c2478568338c13b4544baa3a5c85a89a982394f104b0935e412c455a723c7798e6188e84f0c319c354e500acc323c30c7731cb309a91d17967c6b0c61721269a91d33e2f8a72bd7b)))) (br 164 (pk 6 9 0x5843b46e9212ea63857ab215131c11e9c9da39478a6218e5841aa44aa22c2b49c218e5643c43b478a729886a9613848e8584639c24c42bd1d5a573) (br 168 (br 181 (pk 7 12 0x8f2f631623d970bd04a96962d3d0c50472f20dd6e5673547883553d1ba2f4106c59666395e16731cc3564316568548e50af3553d0564af35463a2a1aa3956d3842d2316ac8e14f44f462d653b43b46dc579069a89e8ed3953106d32a3542cc61a6a5941fc4c4708c331c8f08b12118ee3b161614f420c8aaf217222a4f5690b336430d210ef31d8b6dd63) (br 177 (pk 8 16 0xc53ac5f5150bb0811aa5686a94a05e312b39721e23545c8be2622e4ef0b91d65f8294c70a92e4b33b471c2e47785c97ec58b6af21d61425cb5e0ee3c45c81a9aab385782f5350d53b4b92cd410354ad1672e4930b918e4182e46a8165bf20d672bc4b84997e1aa1b25c84286292621cc72ccd10164d111d3bc2bcc53c43143645d9c217959caf3548b11526a0ed164629352e4112729e212621c254568b39ba3b806c772ccc730c0da0b861a42186bd89a9153ac3940a6769d622c618fe1061d6458259864b8498259866386fde71e73ac3ac8b0c11e26181dddb0b91ca618fe06605b12c931412cc15a2598663b5e2c21d61d6458d99864b829462841982df80fdbf17b6bcd998663ace4781869e8c5a3a7884b8af2e414a45b4e23ca7) (pk 8 14 0x629722a4970fe1a20fe9298e0f108d1f6c58fe2f8548970fe3c4478c721c1a2b092517924a344f10d124a6a82798e578258f118e21c5ec6e859a824945ecc9af2282474f10810dd50464d2504f10621cb331caf0c70af5b4164688b4971494bca3a16632a43a7a5cab20c52e422c534598aca822b2326c6af2579aa23c23c2144c94120c5d98e7085785c82cd8b31ced1b33b6bca620c13b4928549a21da2f2325253141b2798de9da4f4b90971761925c8af0b93ec60db10568f113d2e58b0fb60dcf0fb5ed61076b7e0aa4548f1b30992823b57b20c126c585c8af1152b59314cc73ac0b27884b91d5841fc8e8dd31c5947082c8a7059284629e22e41fc8f08711e63b162c229a4f4ac852a3a788568dd0ad17a4783b88f2ccc75ecc3))) (br 166 (br 179 (pk 8 13 0x3c4e51956348a87888a9213444c4ed1a530cc51590c51e218a63ac69c8ca91d11d6241e257ab215923a629821e2434e50d8b1218337ec4b2a505635a458c31c789d61e25c4c31951f611e61979315750b4a3a6a890872b2a18a31c4346388f30d6319105797562429d696547d854af28e8468af047986ca8fb2f2acaf613158c37ab488eaea58c618578c33950d1690af5ec375750530eb3b4314d158c5ecc331c64c8e9aab68bd82cc6aac66c84548511e31c344d55a415e628615633553910f1b25ecb48b489c969504d5394e1) (pk 8 12 0xf11c22bc18e908f10c73642fe6295e1151e215ab091e11e639d60522b42cc579aa22ab089c98e709a21ca32a8a8d90c5484344b495a14a1a27293518a788608ad0ad2cc2f4569de638b493918e1de315210b12c231d8923cc30528bb1666390d1e20be31c152788cf98e4d4b091e758728c100923c31c78a72619da08e5b47085e9de0c33948f0d95846541c2c49693950d1611de7889c8d93554117b1892b21c25657b39415a61861a1eba858cc31c26c87ec852c215279ad22720ef67d6914123a2bc14e609862ed633c42d262819c8b1632ece10ac88e0d6b482faf658c00d7f2bcd503b0872ec0fe3b897166618af31d73)) (br 160 (pk 8 14 0x2b29a8778e113d1c2b584f4e159c4f47596d5856902ccbd135374728355351cab5967565391ab13d59c434728dd1dc2e4b30618fe5f86194e1752e48f072b1a172ca85ecc35d5890f12c24341664e4bd21a5c82785c9523647282e5614e4ad0154b50b3364b93543c41ca569d60ce584788b5aea5c879daf30c5391e9a84886385a972354728618099723553969c26acfb8e27a1da3757527211e728d559d6d13d17a3947686a8ad1a117b5d4ed07d4f4b9023cc75d45a45aa7a2729a89e9e207f23ce530cef0b6a722d29e90d0acb1a2d29e9350d55b4e538563) (pk 7 14 0x1863ac3047297b0d138431c7087daf6b987286a9de15ebdad6b483057b0e53842642c2708d54544d44c8709aa6c8215351de354f16541de5ed9f1351de23d7f18d34a11e29ce162d6b58c2c22c2708c51ca2c29a86298e5988a85ea6a3948737e1720be6a9f611e3145f4b285c8639613853d0bd4d59558c18e7086a9f6b38664628ccace6382cd991ca2e4b18cc8c52ce579aa08d4f4f10c338e58d615ad39)))))) (br 135 (br 157 (pk 6 10 0x14158c2ed5105daa2909aa2b256d3914d1392b46082425a45f22cd514d06b0172d4588c50af34c2e4bb354570d562d7f) (br 181 (pk 7 11 0xb89c9c263c3149a89c9e24344342baa0812c794e4d538426aba84988734c564c12e59f0a6872a82b385c96226a10663a620d366c34d932f615d384bd8a69a6cf8bd9391e22e57f564af15904f4c41aaae9972621672bc2848b385411595258b0c504398e8889c94d2da9289294d0794e42e575162568ac8a718e2b25c982618a69af0638b9304172a09aacb869d4d5fd63) (pk 8 14 0xae95127209c9a6ac97228233ea69393841da3951104c8e25b52517506b394395512b4609861614f4565391251e25854d15d2a2a09d62ce1c230d2918e13d4a463876972888418b93045045446ea7a45597083355630bd96608344597017c395111aa59b2e1dd4b2b6338444eb1691110b935485abaac81aa57869a4aaca722ba30c5a49c9c23ac0534c55d16d5d5c3057ab2bd8628eb60d4d02cc2b67c26a4c4b362c16a948e50b919c1727093229a3169897516d5845c95a1353c45c8a7304c30af0c50e119c9312e1262f87714e75a960d32bc4e467c86af21e24f4694534d367ca5aba988a49390d5534869c2ad8a4875a7a1da4f52902b0c53b4b91290ad2cc788728aea68ac94d0ee6082f8c59666aac6bf86e82bcd34945a4ae90d1ca07e708868e524a75a820fe1ca29cd30159a61327288694e708568609e275a9a1521c234cd50d39d610663a9a0e162d4958d93))) (br 165 (pk 8 17 0x282548c50f118a5e4a0a7210a1d6548549c2a6846a4a0de3585c96616a3946098600b5b4908aea624745480f9393848b06a9c2494d30f117a2f25745ea9a454574a6a3a16a16a8e8eb4947f08e94a34c24a628394c522cc309298a394394c33ac9707f1c21828e82954d3143051511d3543ad2513911d5d46fd631bf5449296634c3845e91d05d1a692986638db98114d5b48e8dbb1608b0ac47ac6172574eb05c8fe1c29483c4072f2a6866d7d22a336bca72cf81f91d07291d23cc308f1ca7592e0e518a948b90628314c08d672a522e4ad00ac9915d3902b304af08f07f0eb5f45c82e42b2bd6d02b34d2511d1c20d6579aabf84b85489331c13c5f08b15d3059f0c715d67c8706318a18a929412bc3745454d2f217aa0a6205f6fc4784947708e6383592e1725784b8788c513c314db8971aca73acf3) (br 157 (br 177 (pk 5 9 0x868f10aeb4abe8e79bf5ecd79830a6b3e1aa1aaa691573d392c20af12e6a8f18d98d325c5347f23d7f) (br 191 (pk 6 9 0x2fa5b46dd8d12567c12e6a83c8578629e2b5b3ea6815d39604376928688d5534376325250729e2354bca9acfad24463049c84b80061f9aa2d2c595ea6af63324a45359f13d1a527a475b75a55b) (pk 8 14 0x2bc3d6a6b3e2b6c08db95b069a4a56c2bc69a9acfad214e18a4589701580e0572ccaf05f15e69b3eae8908648d316d3155d73c25c0363155d2825785746fca09065796634d7b16d0578f12c2e782bb2ec689297d1190473554d67cc083542ccd318a0b30acb1a579aa70b9e1a63f82bc1aa4598a0da1aa598264af22ce173d830d51a60d370caf0e11fdaf0ad04f1dc2e4b3064b12172d783c589272d297d31431622ac897d0af694d53859f5741dc3948314e15a3f8304f117229a484ae883354af5ed6b0071aa00e455391252424e401d4d0f1b6673c354e15748b1152b618a5a54d07580eae97b1526083549297269830cc10aeb66458d311529a1a6a08618b69a6aeb9e4b88a85a8cfad22fa2c2574a6b9e9c9160354944542e5214e4d31fc8f))) (br 160 (br 121 (pk 5 7 0x6c8dd2722b621aa69392a415ecf886a6269831cb910e10d0b34747910e5788e8bd3ad51) (pk 8 13 0x4931c2a4385293946c86c83b96d395110164d9384d50759ca1ca888534e13555d05c9da354495590ad1aab6a7218e1393841e4b958c438639862c675aa2151214728b103f1a663872a5207e5846383943f56454463a3a07e434769728882b4ed1ba1baaca722d254417a638b0a720bd31d6956442c3641264a98ea8a3a928489191192e46985a8c73845749c8ac9a646431d5119f2d260c6387e579aac985f42552939402cb28709caae8698e10953956909104a9892a57516d2fa21a3ad5d39418662ce55a5110639c26a8458c31d6928759650619a6ac8294a91a61a6384e51aab1a721e258c758789862c630c7592e12a24c494b910e1667089cac610e758889252726198ea891e2b65943226397b5442bd5d0c196d3540af694b69aaa882b4af4e4e10e51f91b2928244bd95e6a8354bd1ba9c85945c8af44405e579aaaeab21ca42c7096d4c56b)) (br 168 (br 121 (pk 7 11 0x4889718e4f44749c9720c74748713d24221c73c9eb2a17b1e4439215ac9297917b2f25749280f99321d1d2bc21ac58c70dd21c5e4b58bc86ead6e1863b9e57a621e206b2f45684f5252e49702b5791e42e52110e5783149331ceb) (br 181 (pk 7 12 0x1fc4381266ab1a1cf7e4c99c31a663870d5d4841c431d4d0d532a9eaf6578438d2a1a374628e50852bc444ad063a9a0d64f4af3542f65845c83c98e57a72708444ad27204f44417a6398218a2e463a72ac8868c5823d3d242e798eb69860c962c5e50d0f108717a3b46298e9c83b4c730531) (pk 8 15 0x4945c8e109298e4384e5b70c718218eb9b9e61873cad0c15842e4d50d918e88863a72b184f5251253043169282bb7eb99c31fb58ceb03f063abab188703f2b21255a40d6c68dd5643756d16958cd51590fe788498d331caf0af0852b42d2579aa106639c22221f65e48886ca4ab08609e21cf14cc73ac3c4594c7087384c085343f18eb18728579aa1727d86aa4aaca72c98ae8b19613b418aa6a221e2584b1a720a517275a4a2422e47896130c09117cb312524c0a6259721aa708e1a62262d986990e0a627aca85caba29ad784c470a9a0969cb7eb18272499a20a54e49883c95a76856aba0a60a69e887494eb0bd98215ae796122212273d251bf4e4c331c5349888b14d27222c69ac615a1254e4b91390688a61a23c95a27a5cac231ceb16122239e928728794e4c325c8f))) (br 156 (br 172 (pk 8 14 0x17f00729a4787097231c22c6295e1c22bc5ecf11631a65e8258639d6132618af3145943146985a9c216657a520c530c579e27286982d44b17d58ce105718e33e64cb1859af6bf95e6a86a9ba1d633e2c4af1b334cf35742bc205151ba163384d53ec0fe788b936e1a66387290e0da534d28da8835ec908314d50b54f4f113d2e40b52cce112116624cc51a66385edc7584af0af17a37417f534e13542bc15ec6a9a628628d539418e57a2acfad617f12964caf0478b918e758729861625798a10e11e17a639861695fcaf34d25) (pk 7 11 0x385ad0e115e1aab4b1260c385311af58c11ebe8769e21ca34c1a26a95e1a6639c21e217b5fcb2a521ba639860495fc394e10c53c42bcd5070b2663878863aba18a34c639860fe7091eb1860862ac634cba872812d2112158c608f3314f10ed0e13743ac5756315e6298e98a9a0474a44b8548d331cbd96515e1ca34c579813843b462430d4d1da594c70ae8f278a6233e60cc78df8d3a9a60cc791e2ea5743c476a9a3757f58d5b)) (br 166 (br 177 (pk 8 13 0x106564e522a0a72b4d92420e11fc90a521da14a6c921083304c70629d67886286c8c7384d503f2ba08514c589692b42ba70a523c414c0fce103f2bcd503f2da384858d331d93175085574b488a844aba3240b4709b25a4ad1750e557439569242948988c3304788708971210e11a65ed5d2bcd55fc654708459d61d67684c4071d6ae8c311d0a522c698569d630c970431624840e54a4ad0eb2c45eaba1d6294549da3f84a8df9d638437e759da10e474708df9d6ae8c331c8f) (br 180 (pk 8 14 0xb688695a494162b697b24a6a87d9250fb474759820af14c759ca14e3ed7516d34c18e928ae9794740fc639d61ca4340fcd518e708709a6cf86a886a3a2da75b1e0e5214214394af4945847091d2b4304728ba95930c15a729c294801ceb23a10a929e211625c07e24a8cab21c24651d0238a6b68d318b5ecaf3557f04b2ea2ba608870d30fe31ce10869ca5d43c4c104731ceb02b085cad14a728d31fc5ec6992e1a6494c730c8f0c536e18e1aa8e9820c606370ccfa3a56481cc9ada33e1d653af6578bcaea34cf3) (pk 8 13 0x1a51a535418e4198218e2e6cf9e60c14a478a3221a1ca4c8cd829afe64cd51e6698608dd18a618798628ad0c721c6198211a3243c5192bd1d0991920f1192628789ca0c73246c8e5694d304398285a620ad4a44547291e0da12923a4895e6a85385d8ad354d908aa22639c21e63c23cc264f12bc4646398234a5f4e53ac07a60824cc53cc304c30c51b20fe1aa579ca7083e8c3078afe1e27995e8e878824cc7304729d619f5ac3ac3ad5d2d67986180091d354c11a69088e8eb4557b08a8c49195743c5794742d6798868c508742d5d4c42f4618454c73ec769791791924655d3ad75))) (pk 7 12 0x3840d321692afe15e79ad210b4946dc689e6ad8364d318218211a6a8bdafe3ccaf0609a61ca3c434cc1222b6986159444b5888ada988b5a160af3cceb06d18e5845789922a36413c6c8c70c492908d564b52d2579aa70aba11e3046c9150535746bcaeaea11eb08ac8d92ba2ba6085d89715d2bcd55fd63))))))))))

set_option maxHeartbeats 0 in
private theorem part5 : ClosedState 279 (0x22000300800200000000000000000000000000, 0x4000000808008a080000000000000000000000) :=
  br 106 (br 163 (br 167 (pk 7 12 0x2c5d704c84897a116588ce498ab02706b24c162338ee386579e624222ccb14d08e962ba85aab201fb0ed999527669c2accb0ab13ec9a42bc845464c65a425585c855afe2d2ac97524c1624988e9563780dd7f2de4f88a81f8cb484af3140ee13e66a2a534e9) (br 157 (pk 6 11 0x1591d20f522d2106681f4911fa3653d5bc09ec9833b4e04f1f4c8b9e0ce588e796f07d2bcf35ec0ee79aeeae8ca8a4ab22c211e2f6e7aba90864cb78b4af6aea7a3a4b50671d7484a882422b96a4784848f2aced) (br 187 (pk 7 14 0x749291593cc0cb5045a5292921422e4564ae96564c8397f484f517f19541c65a3a558db9870f33269f8b524c4a409e3e99a2fe4a52129625222a52c909e62f62d40fa79a421e65fd4b2ac7715917f2b24a5210238fa41ccd1cc0dc5645a94141c4a4571ac75c2424c94111c5fc6b16907d4845aa0e4995e1ea334298ac8e9129334cb0ae95ebf866a964f8628b117a32c9f8ca8c11592f49493f3d46f) (pk 8 16 0x11f09e9369f82bade0f32645e48b08b24c6709fbce5a49091e1361692f45ca7a0488e6a0a962825745749e9b25a55904597207357559484f50571da172096534ac9622b48b12616a05d2d49b0b515c5649323c26c29a4dada0e65045aab24f99a20e27c02e3791e01f8fac385aa7e24c1d48f13d19a2c45703bb0e4f8574b49620fa5e8ce5bc13d2643796a0ae1bcb1156278d98d3b0e5bc13cb791e1323386f1ac9b1511415a464ce7aba4fc0ac4fadee3a3a0fd1692fa5d4bca428e96d06d19329ab48ce8beafe90ab22da19d5b4cd0b127a3351d17b56541121058aea4f45e4524bcaba2eaa88a8ac290a3a0f20da948ce85eddb5e5215649904f11e1ac5e890824c8f196af8ae9610b15d49e93219623cab04f19a9f84797a8e84f9931960e67989304d8530562b8931a33265591e00395624c8f1ad592d4af)))) (br 155 (br 87 (pk 6 12 0xb21f92615c24c9f13b13b54457492892ad20ae5aab253c58c27d5929e3385dc6b6ac11ca78b18ce49b262ee0d6b7868d592ac5dc346bbab2036b1926838c5963276376ad8358c62b2558ac98724c8f) (br 102 (pk 7 11 0x5dc09c3d4ac8ceb79972b633a2fc0fa3389e2745726c09c09cb501f8ae4a4e91422be9f85e835850a9e5889495a339260d62825649dade276ad85a8ae1251b45c8bd15f2b22d29d96a4991e1ab5ec0a61baee126a78534f356c53c4ed7b19c56c64d4f2eec389e83cd25564a094f01761c22c9d5bc9f) (pk 8 13 0xb119c5f80081a8ce4f8dd8259e614c971560ae12e73ccfab64784e83c8951d2478479562fd6f0c99e619c544b1b2e2d22c6d3ab61e613eac93d0f31425fade0c113c1e55915b4848f26c15c08da72ee0fd264265351215755115d4fc2d464d5d2be9e8316baa6a33e2debaaba0429ea8226a0d606ed58c299f20eb183b83e85325d770b4a52b7aba3129eab20a8a6abc9411892c65ec2fd772c22f25dc3f59f56d5d0349361d247ade9d80c3aba798ee22a1622ca909fa3392609316412633b160ce509362423f42ca90b1e242af81ace914c97156a797215b574a785ca820c53cc4e93913509f53c5bcbea4a608c681acc15a4bd06ca825cab213e41c4783188f15b27c5598213b0c556d5d0b29faa7972908b196f13e044ad2ae860aea11e9c83593a5e8b94f4f5))) (br 131 (br 102 (pk 6 8 0x15b2de5f83e85894d0bf52d2514b2925a9360432b42244e87d2f415ca582ba925a91e14d18c18d251492d4af) (pk 8 16 0x17e03b93632e56c8f2d4559590c39322d4b58af8b52d6b49622c62b62bacfabe5dcb597ea48bb84d962162b49590bd2d6ba85faba545410bf0bf67c61c9315f31eb196b17517a1365f8b156d4d0b59622f4484ab04d8fa5a81ad632d6d784d9630ab5a45e91e9e8ac8b117e5441f447a7ab78a094927a484324bb86288f65d4b13d19f11ea5ade15b2de23d4b021a969095a1561592d255a4a15d67c23d594f4a498212a15d5a426c4c98211e4ea7a1fa2ac56c9715916f5a48f52cbd3d45642deb18a895f151564e94f42a2cb8749592a25755b15b09308f67d8f0b6b1e2bac61362d65582d2ac84cac6cf91e14226cbf5bc2c4bc8e90932fd775042424586ca82242504aeab258c2fd7752cb909084e07e2427a80fafe2c23d58f56c574ad85755b525770ad9262b224c24d495dd6317f0ab17a1e6adaeea585f9750c5ad2ac8c7a7a282565510139ea5dd4b5bcaf)) (br 187 (br 75 (pk 7 12 0x3b4264caa921fa65cae8ed52c56cd5a9e4fc5f45c8bea82242a793f69c18c15d3f29ec982389f0264c52c4574ec56415b2fd1d1ea3b549139504574474950ed2c45f8e94fc03e5e8ad15617d26456d5d2e457a9613204724cbf19715d56d2115d1f53b3cc2bacf8a7ad213915e0925c8ae2854b1d22fccb) (pk 8 15 0x14b0993a49087887913a28490a3a16f52c909ea02e376574bfa961eaa085ca9e02e8e853d6b5bc6b0f30ac9e6504a4a3a2827aa3e17214b79d7f07902b52c3e8e932c15956d492824eca78588aca3e9f9e64d8a09492422825bd1d16f53c15c2d6cfab62d6b7a7652c9f09b06d3d44847495a1593d409c90a3a6283f49d13b1e636813874a7610c9b165132242768b1a8227e8e9225889d8574434fc0c23c85892226a7492153c1e63e858922a08489325c89d8a791d02aa423a53b0acb524c27cb784982ba7e5bd1d0b50912641653f2e4bf02b8504a58ae798bf9362b21325f94b32d5b13f1f735e9d815b2616253c5f99652d6f1590ac9e69f8575595245a94147c7ec5fc292ca9295ac5716b12c254ab1acaf)) (pk 8 18 0x9f9390b95045bc5ca7a2be32aa495b48426c5585595e5bd4b06ad7f2d62c54912115d2c54d08f4f45d4a8a3e16b24c8fa7e38e4f56f4742923e94106b4845ac6586cade9e81bd4b16f4f4f5013aa22d6a094b17f2d6af8a0b4e5c818cb596f23eaf95eb182e49b16f2ac68cd58d38b119c314588e93ccc99260e62427a93e06b57caf53c0dc2e4630de2bc58c798339630b93d42fc33a76d39260f367c264f509b69c5453b56c4e42654907d4f417a21a4a2b21792654b1635449e9721620b923d3d47448467d632a29db2e05ea3a3d4484b969c242d3b1e3a43789f0d61212e4578e924c48410c9113e162498e965c2423583a4910f5485a706295a2c44d8e91bc4f87489f65c5309b13e65c55996a784ed5f08e9412e41424d9622b8bf9269f8ae8a08c394152cf50b914d28258a3a1725055947c97))))) (br 118 (br 155 (pk 7 11 0x9e9ca3f41825f820a7aae9510a89e611eb0a420fa2f2315211212a27483389e941574595212c49115f2a25ec2c2949515bc13ea8849839aa23a541242a78585412ca11a16a2f5413f42a45ea4a24a58847982b18b295d05e8c157472a5216548549058aba0a6594fd2c239474a82bb99a0c596aba92926a189292aea7a534505250b2aee2eaaf89eab6908b282c65aaeaa494106b18aad94d0b515f58d3d4e4f5) (br 102 (pk 8 11 0x4843a4b509d2c49309091e53c53d6156c57d290672d63cc3a4cb14123c52ca0a52b78659311d21635bc8f1212924e8a5a52cb82ea5fa522de4fd610b09024c42ea50a527e8a493116b504949d20454a4c10e9149274b08a593f4a4cb5dc5bc4e9290732527e8e90873045849489d32c2de3385eafe2424a45e9964f85449093e2425484d8b095d27e5bc8713e5a84fd292f48f51c5bc6486480f98a948478a6a529285349f16224a4392914913e2c53d304a7) (br 142 (pk 7 12 0x2a5410574a121c3f4a74fc5048896151c2d421cb0a4a648a38b532c141324fd27e0b52ee2a541055a829faea1e632c2d49b17924412e9d865a8e324a493aae9620da27e658ad09d3f412e4eaa20e626c6580b94e5a8928b52a4bf1610c9574162afa9218aa88b0a9e2c2658664b518a324b084785890e29e3264395665a8e90832d2128e0a923d3f2a228eb0829cb55bd3d) (pk 8 14 0x1822d45249c9622de5453d14f4842c4b294f27e4b8122a7a422fc23d3d29c4d44d59f1651292c26485096a14e156b298215d4a4c5484344948bf9425f81dc910872de505650774d4e95dc16254423c55aca2525855d29a3152104696a199234b0aba9ea8e0ee13ecb8970b529c296799972d6558b18558a752d1f14f0f3574b5843852c8732c538955f413610e90a920cb58d4115d53c3cc5757d52cab5dc2fead86085a9d2b2855a9608f5955151c2fc2fd4f08117e5754128e544574a88cc965312608bd4f42ac2ac5e9715fd4b15d32421ca39410fd4f4b28628bf544e95bc304a68e50b590e05f222bba964f55d4a5310ab24a27294850939504262ae975282494a68594af8af9965fcab4e42a52952c10f27cc117a1e628e6596a18254865d5f4e494a7a10e13b23d470f311e2d651cab3042d4a395a3142925a94b0a72ba4f4a59569c85a94f0872eaa39962b632d29484f5)))) (br 100 (br 102 (pk 8 14 0x8913e14d53c9b1422c22e41167aa52484988ada9a798e908d13e608248b5073504a59ab16b1e62d49304f89d3045a4b11522d5974941ea1f8e913b1515c4aca4a5345dc29b4e0ad29a0931fcfd50426cb50930a921c2d22d45490eb795f4941fd213cd3703e87e24279879a9e3a40fe498ba95ea083f4909e65aa8e0872d421ca88b1a9a10ea5a4a24210e5a8a6937494af41c17453447d290632e43f14123e2982743f03f4942c6a6a3e5687887e87eaca0c292a52608475471714c4a48c58b2ac251d4d05695d51d2941ca7) (br 142 (pk 8 16 0x2d610a4d49293a24a7886accb95b32d9f05447d1794d4b9135135204a1057cb798b5453527413a298cb099284bd3f45dc5c9990e1996152929e217ab0ad219629e5bd4115d51c32d3f2d42c25bc5a48714e25d251692824945a4a71472d5072541421f48516931422ca094d28e3444b8558f129cad0b913a315110569e22752504d8fa116a389a89a93a4948732c2a450492ad28386589b0fd24a32c87095196a385594e2ea8383ba765a96207936451ca88359b2838789690ab2c25a8d932d5916502aacac599d14213225c2c2a794e2c2a685843551cc516110e29c2feb0a8e5a83147d0538faa685fc5798aa38a12b45ac564a89a705798ab0a8e2be10eb582bcc55854d0ad525071651424c42e49896a17251cc532d21) (br 122 (pk 8 13 0x9f89fa4a1473f42f4f1087b1628478abaa089fa520f1505310f104d5b5490f32b6a684fd250bd0ab1723c55d5049486095d4c427ca0a9a4a826e368cb137534ab0b68b7abaa094926a0baa685055d2640da3c8d91315a4cb3c408a3b85e92e21c2f49f1313c44944fa6e608a094907f4dcb685797a3044c4cb029a6e9296aac81fc8714e13165cb4a0e0fe47d7f1416641020b52ad755041562fe539fa9a8baa6220e1dc624b2ad25fd255bc32c838165353f4b90ae8525d4f5821c7d32c5d53106d0ab14e7ea6a2822b6a3a9a26a504a6a4a78855821d7729c5952514d2a4534928a90c53f4cb4a54b) (pk 8 14 0x1322965e8a494b2d42f4132ac857a965a9e621e364156ba8c3a962968385c85d54b4c4872d42d4bd32c21c13e4395614e9d93709713e5e98214b2e4ad0a895a74852c870af2b452c32d59030996909373154d0a109b8f15041f453a6a5887898b26e9082a25854b0852c5190a7a9606359547484948b28438a752c0d61e643a9608722c4b8a72c40ee498589652a2438973a54f4d4b90a0aca31457453a6a02ca9e2feaf93762cc281658b2d450812e228b12e4c54842ca5c92929a4d4a09d29d9fa10e2962c4a726e2a24dc5aab20f34dc2bc9714e09b4dc6c860ad2ac8e94ed25)))) (br 94 (br 163 (br 165 (pk 6 9 0xce88391122a1692bd4d5642d48c85a48d4f43452915916f5d5413d42ea67466a821ea335295dc142a085aada1e69e8675691e60372d57f1291972b2a0aeabe95117953531) (pk 8 14 0xb111c3780bd3b19c2de258949964f83f86f27655825466a764783347306e41c2ea3f49ea8222a589310632bc06cc389e8989624c87e96126ea78d124c6708e9fa0ce58888a7a0ce6689496f32c9f03b0689073349b0cd2bc16a66822a7a9d91eeb81f94f12601f41c9b03715d282838798a089eaba8394f2ac7f13d15d504989511753f48a869c9b0ba9faa79263381293102547464c41d7b2deac84999a1365045055926224c7323c2c4a08cd1612ee5040ac339628885dd4115919aaea0e578d613b1512d28e8574535dd1104745316a2f2a7aea7e8ba8d1a7e5bc1327eb264780b55d51d22a8894d0b505ca3a505753f5a70504f50fd16a5a51d5d43443e8b53345845bd695642d25bc8f4f45f4b784caa2989961522b25bd4114d34438e4756f1595dd5d41c87)) (br 155 (pk 8 14 0x67c72c47892baeb7823d9f56c4f95f1355dc222ad95126a0635949aa822ca41d3d0a0aea2824f4f32c21b24f539222ac9722ca2f2589191423140ce7e9e60fd19c64d4d03f29abc8c52bd4f05a90e364b496116944456d4d16f3cc11c21da70fa1ca3f469d253761f4670911727996224a0b22de928c51727997e12519c798498c78fe47a7a9d8b48b18aeab69c92915b5344e428479a9e2eeb1894adea08688b4a823cc282b4a4a15f3c43458d4e42d2bb89f30423c2352518215623c4f9e65aab21691140b24796a2b65bcf30b4a4a2be5653915b5341acf32343cc4793e2c62b29294d1753cd414f4f509f0d1326b492914108d1515049313e478578b793624a4989f1252844945a8b795b11924d4113e479fa0b656c4789f3042d22a5752c25341ac3f8bf18b27c57c930f523c23c4995232e57cb7ab29287a95915957d3d3cc10e9285a8439629e94d41ccd) (br 131 (pk 8 16 0x8e8bf0358c6668ae8ab11d24d5f17d2c23c4b2ac62ba58d5b14d07aab2af87a95956d3906691a08f2727a8b6acaaf8b58ceabeac87a8b9159172b2ac60d6588b4a3a17d5ad314f42eeae99709316d2c24f4b930e3563c5770930b13c59758c4f45851d1ea16158d5956d411792522d6548d90478a117210e4c9ca2c2788d95641ca1fa78ac65888e8688a12e43f494a625f867c2708f63c2c647abe24a1525a89296b5a47dcb2aba1d54c54121d3d5bc5f41eabeada5c466866aca58c4e4b28cd57c2357f00f95e2fa2bcab5dc1561f8be8b517d4e45e45aa6a156a0aee3f8438be8cd2b2af82c4ab03721d7765c5fcbb8f156c61d6109a9323445a4b0a822b29284c5411794d409d65031b72acb7e16523c558b1a7a4d55f16d0559fa5d5410fd4d5775bd4b) (br 187 (pk 8 14 0x574584bca821a2a79972b62ea2ba5a5311294fca087e52c4fca78504b4a625e56b0e62983f85643f64c56d6b4e42b20e25751d4fc2d25f8e54ec14cb08b9504a5a2213b0432c2a793f14f1ad9315629e56c55ad6608d38a08bcaba2ac94a7e1e25d54b13f53cb085657912952c4fd4f26a01b2e45d4a15045d45d54f17552c2960da6a5b5315bc4545d54b16f504344a0a525849cab665853cfd22a2ba53ca0aea22a305590b932ea58b18aca9e2eaad865cab52c12cbf32c50406b62cf522aa58cba7e17e9d9613cc97) (pk 8 15 0x12553c5e4988474645635ac2f2b1996a08c58f52ea64cd38cb4fc0fa4c46c5635ac58ccb4f4a580fda753d6f129087afa5bd6b1612de658afb4e2fa2ead394d14b5854f56c5ac2e5632be4fc69c5a5250fd64d4f24c564196ba87ead6495630cd2ea4c55111538e11eb18b5a629e8b5892ab21faa8a7652c2ea06eaca721af09523a47ad611e65a7a52d5f0b7abe24cdd824ddb0a6d384e55964c036b785bc7f58ccb4fc284a085d5712fa505310fd1712ca989821420b2285410b2aea8e83c5413f4cb01713a92a9ecb8798a8b4e34e276799261324744e5a756c272ac847a7a2b6a5b2e1725843042c4a885caea7eb4e1610c3b56d39fa35869cb924c2c4a5b2e34e9280d6afafe64c4959712569c531972b6096508ada621871754b17e65a9e12609357c0fa2990ecba7e2822824fc989632c41bc988cb52c4fc3d498a965059747c97))))) (br 136 (pk 8 15 0x8f24a5a858858a9a0812c51531427a14e5898217e6c8e905889bad2ac8e92ba141162b1847aba9e96a27a7e89f94d1fa62a7615d4ec30e74ac613227a16aac956272564b14542ba30e32d6552c4dcb0a7a2724f4b10b54ecfd099156296b68ac9621627e98a5c8a889f93d3442e42e53d36424c544b793f2fcc50b528e09d12e29ca3a2a0aea8e5aab26884f4b53642d2a398a558574a393d0ab19627aa38a920e3e96a16a9284c8c5a928a8584b29fa0fa8a97216a4547e8ac972629628e85f852c51cab2e4608a39627e843d6314b41ca391d0b928e7e8ae8fd1d25896a17752c5b5471494742bca3a9a62a6226e0d250547047a8e438a58ac8a0a96b78a08b551d3127620e11a448a1083a6e3384943392e2ba5b57715d51c535374ec20e4e85ad0728e558b595d4a5312c4e5) (br 102 (pk 8 14 0x4e8474d109d53ca09361a25048f0a130421c21d2507f27434441d2526cbf04b22a1d29288b14123ca91490a493f23c871470bf14931647a6ea096a2b61421f577047d61505470a5a4a8395e13f2ee1722eeb0a8e14f20429ab4b162d2bba6ea083d57715d51c1745f8a395a314d1116495290d3a822be2baad9774dc504578ce4685c9970a09592e4b0aee4fc478b08ce8e92616a504a7825823a9e02713c9e89d26d3709b41c07515c535411211f4689150a92b24a52526c2148a92524c670b522a16522c6888393f29692a5218b0811f453d2526c494a14dc4f452d291524e869c9f90a454b921c2e419624cb913a3e852d074945a95e588494b10352d4584ba8e923a52d8716f16f65d4f074874ade5854116a1f5770a096233e6ad5f14f282ad81f59f5dc2b6a0821aeec38b282c55d4a4564ba9615056f4dc9f) (br 142 (pk 7 14 0x2bc4b8b114e57d5d2de12616561d5d09894eb484d5a75bd4f14f16f2be5f9215446fc5d51f1775bc5bd514fc2da438bb93f16f14f524a756423d2113f15f2de838a74f410e9f8ae85aa7e0a24fd695642eeaea424f4b93d429a7e85c8bb96a1792d4bf0b52c55d06591e2ac2e4b08ad95d57d3b27a12aa6a4224aa89a21771565c82a22e97290855a7a13d2d56f3642aca69071310a14fcb485ac492de538a6a0eac85a4a896f29c535072fcc5) (br 152 (pk 7 10 0x4f414ebaa96296a38ad94f16951c5c4ae90a588a7a6a29a2962c42354d25413ea7a6a60852cb93642baa58ad83ea962e2a79472c461c61d510a752c83a6a0fa53ca3a9a628bb8b493914f17d2ba4c88d52cc514b14b28e4c89d304f5) (br 122 (pk 8 15 0x1f5392920874dca394f1023642724c972a08ada5253457c2baccaee51c344a4afa15e53d6f1392e4156be85a9a236411a9c97d0bbb16ae972a085bd892723142de539b214e2acc14d40f2bea9a2ea2b69c9691792d26289294d3452952c3641025585f55d2642525593a27cc515e13a13a9c96909d364b916516f15d1569b8bd9722744557d2642649f30419f4dc505471471472ca5bd371b427c9d264b55641f44dcb795904d91e4ec11e2bab22dea089b93e4c96a14151c5395e147594ae9723053d0b5276046aeea593d17751cab08f27662cb90bba8e316af95b4dc5aca393713a32c578a38bb95b4dcb514b27651c9b84eafa5cab22962b24f54714b28e32cd14a521) (pk 7 13 0x32a5e44fca3aba4f458a2a26e9a84c89b8b794e9a98a0455dc455472bc5dc538a6a8e0993f43155116956424c6fc67d5b069156a896f4dc61c4690e1fa0b53f56518b1b23148d29d352825ca9e0b7aba9b8ac8b151c538608ad8bfa8e5c89ba7a16548460a521721195947d04c92a50962504fd0c15342d42e45f8ac96a9ba6a13a2d4478d91373a5250b10b79629b8fd0bf4d451caf08b0a74d4b93153b)))))))))

set_option maxHeartbeats 0 in
private theorem part6 : ClosedState 279 (0xa0000310004000000000000000000000000000, 0x2042002002090010000000000000000000000000) :=
  br 137 (br 113 (pk 7 13 0x14514157c1fc1fdc307728acd87a865a8a0d12ad6954432ca90a8a3a15aa0abeb388893d1514e457d411112821529c8a153c0faa8a622d5870a7aa22eaa08b50389a22d56908d1315458751c19d504bd14534537059d9b1622ad450b3a9e728a087295a2820fa10e6894f20caf0ad2ad511472829a806e2bd4166c59c9a956548504a926a5a89a8baa825dc2eaa0ace2825aabe678c38a28ed16aab81463b55161c3b5574c4bf) (br 103 (br 163 (pk 6 12 0x4d4a8816d4129e1524d4b50d129e588b594f16a628af166a284096b09fb46b9ade1694743b45f56b1af53d451751752d2b68a28b35454146c2c29a853caf314d5) (pk 8 15 0x3b43447687698a0af1f416d9d5845ac628b8adab1a8a1a2a68344bb0d12b45784098a1a255aa24e4234b094d2d25ac2bd510af2a2b18a8abea08878a2ae628a17ea8ade2825455f0a8ade1411daa2ae628217546d5157d9721c2629f87a8b09634d54116d1daa6aee18343c564be843ccb2045b4b0a82b18315592c20cab1ae657c1412a5632a22a2afa362a22eaaf81f5512be688b518a5581f4a118a2e6558bfaa213562c5051b57d970b514d0ed5051b14d27206ea09352ad7725c1aa9c83c846ada195565515141a2565452725a81fc628a9514036a2aa2768d08baaf627e58c65d755b4af82a545545411e10b50ed3144c4a943c15e62ae62e6ac95f17b2da152ba95f5045b45c476857a1ea2aa2b5ace0bd16a2ac970d521c53419cab1aa16925d4528429a8d8b4a8a0ce2a45a8cd5dcc505b4b515e195205691e15f54516d2a2558558c53545455f59d4f)) (br 95 (pk 8 15 0x29a4e83885d23a1569c94a1622945584984b94a51a8a09d234d50d3a8a26ebd8b882950758cb5aa22c62c6a8a6a122af8d95042942ed450bb354ed1352d423428a20c55ac65ad511455bc5bd570ab57c57cb526424c1fc1563fac61a22d4c1abe9b8c185d89a84caa2498ab58c1b2a08ed0d94d45aabec38a0872a9abb8bbad628a1aa688b50a29da2d47f0d51da2d44c92628a0fedfad6ab87684e8d92648e810e4caa29a8b88ab2aea2ade5984e91b16928a6a8a891d10729ea294d264534102a2952768518992d4c501bac629abb812221d6f1daa8b0e2362e6a296f55d31) (pk 8 14 0xb52042d54507f16f3065ad512ac6a8bfb5e0b111cb7866cb99620fe548bb2d6a28b78a096b1fcab1aab382644b84093e21d451aa2aca10408de2ac2649716b27cc509aade1352d55f09a956b994f1392a22e6a28af96a0f62ac5ecc1abea78355451832ad4115128ab5ace16953cb383784c8ae3991b14f1595ccb39564b8b9897062a8a6a8b98b78a0ace08ab58fe55a0e0ae2fa306b484c5515bcab1353558707b0628c26a84b94146d472bc5146896b1450991fc2d6a28ae17630e2b9aa578a887aaae4f8a28b525d0f)))) (br 122 (br 113 (pk 7 13 0x8e921162438439560a55441514e56728e8d855a425783183194a2ac23a1a857b0eb69351525382fa98a424f82a29090e10ea3a862722d42d51d056a9e2d5211211512721515f49c937484a929cbd14f1be1be50d2135428c4c4b502ad7550c28e55cb58b337c558af0ab29d510af29e58c5dd431475454b484cf) (br 103 (pk 8 14 0x2861b29a859aa20b314ea8a422e22cc52415cb1ae22ceac8409592d658843966a18b1841ad62cc564af4d4a88388a7a9610f1fc37c59a96b681e56729e52cb189716b0cb37cb1166a19514854513916754418cd10b59222c657d3514612211a49857d974d53947c29e30a4228215e29655ca894626a14676a1e9c876a42568a396b27a08d2bd392425e85448513528c5782a86fa6a8f8468a395e909666a8b185348d4e40c6ba866afaa88579631b214ea8a6a10a1634d4d90b18fe5aa3a1432d4544a7484ab) (pk 8 13 0x13707728c2363d93729c5149b91b0634849b1452360929096627a2aea293713705d5152127c5bc2cd1f14f4844c4a88a8a4209a042a894d47c871594dc5642455129cab0ab29219a9e94d2820de46c28caf09d03d14a274af19a55aa216647c534ab099156156b694d46c9ba72136382b695109943d4534412c1c51f1450ab09d4e51f05526a13ea28cba728781bd5127209aa2a42599aa2b21315d426d6d544b18a1859cdf544a78a78beaa25395614f1672c65d4b15c45448704d17320eb58ba95129cab51429e579aa1662a2524a717727c2c45a8d10b8b2e2cec1ad6a282ce2b95e6aa1e0af52c344b583fafaa885787f58c544a74742ac4c48709729e29a514a890eb38b3a8e0fe2de378a4951294544a794b51caf08705480615ea889c852aa243b3608e5458313106f28ab382dae6318a48bea9e062a69512aca746ccb))) (br 102 (br 103 (pk 8 16 0x5194d0954f458c37c5394f2c6908ac8df0913ec15a7d89f94e49a3a15e1beb18b51632ea544b6a9e41c58c3655118a53a225582acfb29e2960aebe9472bc2fa7daa2296b18214559f62d437c3ec1c4baa862a462ae6be8a78b51f649853cc551d1d04996b29c2bcfb0630a35b41745198a2a4b50b32c66fa1ea281b9630099f6b083656b52458d4d0ab53c525471610375354117e14d50428c588539562ec5f8b5966a287d94d29e0c6a5a42b68ba83eca715624c518b35142c6a28bda9e98858d7d05d52ca396148455cb08a7a628e8b6a9a5483ed5728e2fa2de55ca39f606aa7a3a1263ec598bb0a72ac29cbf5155105a9662d62d6a791116a558bf14f222214a70a915e0fab5855a9e2fc2a4a716a4985a9466288e85054d5dc2ed5757d1b) (br 95 (pk 8 15 0x1ba3628a8e88ea2220e21e2e8b791b1c4568504e529e88ada27a47490abe2ce3445a83f868a1e1a2519212745b48e9210d141c74a8a3183b93723e4441d24091153c6f458c58d6d2f6b78a6a3e23e3f8a894513f2345489b1511fc8f90e11b5153737c12ab388ea2211a8d8889661754751f3445645283f8568d954511136314a72ac28a9891f0a93142043a451a8a5a93e29a504888b68ab93746c8f9a20ee5449b846c8d23e6884694e2d4629462822d4e90b52b493) (br 111 (pk 8 14 0x632221668d8538af4f421c26c166a5aa22a2a4a368e8e28e90a394629c20caf18c2a4484a88a92bc8751458c2a5454dc2be8e8b5a4210e26d110a317526c598e529a4084d8b30b31368794d23e4e8a59472424c4a4872a9a8d8b1a6e0c61364384d94d1af29631af603f1ec52d215b42e2534a709b14e43a86a29622424748884d8a89435842154d2042b29e83f8b14449d0c5aa2296a1819d4715e908218872ae87a8a1660af544a6a8a9b93e021ada2e660d670d114a9b8b680854f17d58d512d67b8a484289b294a75141ee40a9a16360c58d6f0fe0b510c5bd5914a16710c10ca51fc870a515c5442945485296b544b30beaa2989ee0850d15d543175544a747408760c3face2d615a5294e1d29ba42292292a18ac97d17d5d45f595544242be8a89a2a6a3e27e54460c2555159c11a6c94e2be10e9f8ac8215952ea6caa29e8295510b32ce4c4205513956d444ab) (pk 8 15 0x2da0bb5045442acc50b10a88a214a5395621cb35143442a2a2976a6a3614e4c45a85a98a15618a2a4b52cd1d098a362dea28a891f0b5474a516b16a23a3f85287d16a4395606346c2d46894d10ea285a831887514a5030a9e072a084746144421453c872941368e96a10e6895657810ea296a102534a29a283843823a8a46c16c26d1b29429a9084881789b214a506d2a229ea4907006a865451d04894a9ea225594e1450d1294af0398c6294a743c21eb594103cae643c0c4315112aca727ccb0b6a8a2362742a24990e2a25144684198a1fc59d7b2acaf0ad1770be21cab29cfb)))) (br 142 (br 162 (br 180 (pk 7 10 0x14e498b307d99e5d8ba96b16753ccb0630ab6542ad4f17130651d6b0cb2d653c2bcfb2ec2d413457854b2e6f8eda9e2fa166a39f667af614e156658bf16f28e678dd9b22d652aa22c20c65c56b0ab2d41554f0af3ec28ca78b52fc0792bcfb1632d4a799e08163c49826cbb3ec6ad4f534c5) (br 165 (pk 6 10 0x488af1612a45f4aca6a2ee1da8385d55965d430769420faa79610a51da598cba86658678b89630cb5854f0cf3b42bcfb314314314ed29e37cbf0a69752c237c2d50750cd1) (pk 8 15 0x2a45d48d96a32e5649a95e19b544d10a90852bcc508529a2366785ec852bcbb046cd58b5332ce88daeab39631ab2ea58d4305799e29eba83899731453cbaaf629ea1ae207925c346ecac65bc32c2ccbf18a26865ccb17edc89e8d118f14f46d712ae236b5862aded88688df0df28eb78c1ad6ce82bc991472a4674a55d55104c951306b58ab869d9d5456f1515c5490a8b3a092558a1aea5c5595f4292409611614d4524b09592d452429d612b2768ac862a7e14651caf5ac31426cb52d67b84386295628c46caf3ec32ece851c8d26a59841ace32ea19be0fa0795bc5dd834d4a38629615246c5710ed1750df2c25d5352d41e4c5564cf09916a2ea292c1a6a5f8a69610a728e4d85647699e2b23b426c9f94e6585659737d4334573))) (br 108 (pk 7 14 0x1212d226aa88ac9514fca70ba8a50428865399614e5d5350c3a962b24d56309b4fcb537c5d8888a5a6a67854862d514d46297e16b5445645a93552c4d45653153c5e84c98a33cf716b04096a6f826c99053a6a314ab2fc5d8cf5bc0b631853c4f29a544ab1471562a25285256b2ccf70a90a52ac32cb31312d4df09b18a0de5a97e0fa2d4cf46c2442ea5694e14a4f8b314f18729cbd054587294bb0538fe5a95f0bb4d44d44d4b52fce3) (br 90 (pk 8 15 0xb5aea0ba0462fcad2e234650c346498df0bf19ed9adabaa9617b0bdb0e17a2ec67956549435d54f0679520812a56f18aab9470ab13f29eaf82aca728ea186593614b38c55a423155914f16d38cb789b0ab315690b4b122ce2d6908c6ad2af8c3ada30e2be156c6ad2628318319362ea5485f8f234455c3dd693154b1691752a44d8ab98aa38839871071be33d6f28e1c619eb79475d54358428ee29950caa362d69fabe0b32fc9b0cb0ab2cc0f4cf17e62a922c22c257d4f2b20f728e718ea956a585d96155d35) (br 84 (pk 8 13 0x1562ec4c4bf0a72d614e5f8e61f61f6558ed037a361615acab32c14e7d83991b32cbd0a89da6790a14f51c9882bd7554428c4995613f2d68d86f8992acbf13127e14ea68418ed14ea887d9565d92a29e286558265752fc156a797617e5e8559694f453c7689904cb4a2ea8d9962ec53cbd544a505f95f0ed52ca19475842364094753409a46c53cab32c5d85e8992fc53c5599e236096558932bc3b42fc9929551049a3616b1ccab14a19e57cd0867b1a1955f42fcc7ad6a88e1a9651d610a3a3628e6354f535693142ec37c28d4b2ac10eabac22ae2ec6282cc731962ec67ac20bf2647d8989be262a78419870fb2ed611df5d4ab54535) (br 144 (pk 8 14 0x10a6f871946244598a38ba9262fa5095e0a338cb117d12655808cb30811433b5751422c4cb038897146244932b20e353d4709117529e51caf5acbd13109103cab2589be136122a894e15a544519da5f8488af97b085544af0bd156538544915ac5d46545444d9f62856916b57d4f0a8aea7697613153c2bd5f07d0f753ca184894e5585451b0579f6559761563ecbd053a3652c4c54f1565f94a14a53c46c29cbf19e1f6559461515ac2a2528a5a8e8d8429565788d8a894a14a2acaf2ecc5) (pk 8 13 0x17a0ca2225e8aa6342da2bebe8aa0bb2ac37d5f17a1c629c174bf07b9c65e932c681c66587b97a4c8188892ae688204bb3b5a529457cb590710e29c58ccf0a72fc29c7d9760df2ac29ccf5bd3507f076b2a568c781190222451c4096b0713b575057b0e1612bd75264cb051ace3dc5387d96b46c444ab07112e3284c81bb2a5ad612f41c6488cf0f724c5588110719e7685eb4a0fb2f413e579c610e558719da13640aea5d8568990e32ac8d88daea1a5204bb17a5287b8bb16f0bb584af31485)))))) (br 162 (br 135 (pk 8 15 0x14d10e2e203f5c4c192e55c538c18b3a864394a32e11a29d7f0438c6bb96f1264d82149319727caf06709328c2bc264c1a6a306b696a2a20748c65d55165418d8313208718c2c65a93228c5d9367685296f1512643665b42655159d830990b52bd715ac5c42bd511366897e1511764fcb19361325784c94a1362bc2bc632d40fecb96f2c615e538a88a50a4b2e579320b3b2e57ae21312e6332545b359d835ac14e528a88b32bcd132c2c415c4b83194e528588b33442ccd50a718b5bcc197e0a73445f90e0a518c29cd10cb65c9b37c59cb58b5ac609917cb1aa21be2d56d0471f62ce4d4b513537c871670988965cc0e428d215dc484a75acac853853ad69a8498452c62a24c8b5099344d52bccf) (br 131 (pk 5 7 0x5cc5583197e2fa658cf05119e5a85a8b39475cc5ccbb17e33d6b) (br 144 (pk 8 16 0xb7aa2156295672ae14a2aca70870e9294294ab2d4146588b69432d4ed13106328e544af0af14e3dcab5ac65c4d8559522eaa38558ba94a538ca8d596d21c5596a0635d4a69da1eeb58cb96728e29c5a96b2bd7319752c2a25782bc4d9be598658b987b9bea196a6a8b58528ed2d627c2d465ca3ad65794b32cc507d90e13e32c9b0b9996214a50912ac2e6528ac849936314b51735aca79ee1962d60de5dcab0870852aca504497b17b5f56724cfb29e5797612211a6586a8c51d2356a5a9e2ee21c0c51e4d51733a465487294ed028af65b4b506313614e528578b894ab684dca5544df0ab2a255cb89735acbf14b0df2de58d430a913933a5d4b55b4a883ec544df1dabe8b6a962d49101caee33649862ab22ce29a54854aa2106538ac8b39527d8b55f412cac8a7aee51d4b2bccf) (br 98 (pk 6 8 0xa5055b2e2ec0c653859932529ee1765ac24cb514d14a7d95e14e29e4c8b52fc3ec58c598469f629d6b05a92e4982394b51ccf) (br 103 (pk 6 9 0xb19522ee33aab8a597358ca6ada2ae16a1764fccb9a12a56d21c2c6beaa215624c65c5f56b0b123449ada0fb5dc65c53ad610e25c3eca724ca9025afa0fb29d6b5445041f5512c22fe284a792e0a92854b51caf) (br 95 (pk 7 10 0x24ca896d0b113229c2cd370970599a29b8a724caf0388de0711bd6d02b2a40de2687f1ab2a4992944e4a78d0ada0ce37ca7ad25cc59ca894f0a53453703fa6253956097634ab8a7ace14e59d8309726e4fc16498a9e26eab967544870b509fa625382cd7b4dc9b) (pk 8 15 0x2944c84281f8ab26c26c1c45994a0ae5595e2d428e4d8b32c4df0a683181ca9a1f6504be93228e59c9b8b890652aa2579c618b38c4dd6715628e4d8b50730a505f2d6a38ab1366f9666a82bc990b109b29e15ca395e15e3f84694e3187b997046b1a65d4f2ce08d294a72ac122468b385a95e0de7b84d94e558488b519727e345a32c404a29cab3065c4284988a726ca55b429ecb96709b51c25c1dc4b94a1bc265472bc1bca72a426458ca50e951c355670852cc15e5295229c58c3a54f0a5152be852ace29cab5442cc5444d94e769962a226c544a51560b5952cb84285acfb5b54f16717d3ec294895446cccb2bc31a63d632d6344a78b9936282316a79570ab5ad513dcbb))))))) (br 152 (pk 8 16 0xab8b190f1574440848894a5a83183c90e14b28cbf18a0a521cbb0df0cb21c5d99e7284c84c9631366584399e3145d821ccb18a2ec7da3ea88cc9572c65452109a96a0c66f85245bcb1857ad6a8a6a4c818c9953416f3956d10f16f55d354446ccb58ed03a855ca515e4c8b190ea8a6a06324c37c579462a22a29aafaa6a3e32a2eaa6a420b529a264bf31455c548e5043a1ea892114f24214e87b065c43ecb19510fb55c32abea4243d4d2ec9d0c58e398b5bc1b2c3ac6a88438911b22ce2fab1aa22a29aa9a2c652c56458d434f41b2b687284baeab1a6a888538fb1be2ea2ed7d484ab0d92961572967291a19ea18a79571b29a8bb8518a91762bd751432d52138c234245b10a55d4a48438bd19eab8529411f637d4b1711ab306176d29952a45f460d6317559cabaf606560c60d8f5b421c59d7b091306b69ca13253c5798a2c659d5153425c33cdf28219eab862a9a29a315513b51b) (br 167 (pk 8 13 0x7f28429c5f8ba97617a57d3907f5244ea3e2ce50d110b118959c6291f2bc46c8f8c511f5b43ec2da5a8a95d5411755245d437d1b544ed15f18a54437d591f615f37d6d4842da9c8c58fb18aba8629b20913a462aa226e52c2d5750bb18762c10ec38cf16a7d81098a9c86557b14a30a5ac91544af02fa499325f8bb0bf196316a89751b22d4ab15f17e32cab8c896a0aa55d75157544d50bb0c492e558c18cf2d62eaaf95935451caf848ab2a8860cd515657c5f4c48c2aa2c3ac657a3e9a858c4895611a6a8b6ad22ce57cb689c96d5d45ec6296d152b494746c24c1bd69049b66628b498762461d6d2be2ee312d59750df1c62be5ecd55a5591890e361d474854d) (pk 7 12 0x3f8a10a39bea58678bd4e45ec44aa22d66284b8e326e29c14c6f8a70f2528a08a71764e80d6a09222be3c9aa0a557c9b89bb0a19e344d54e53d0cb0d12740e2688b53549ba1e1a21be6a81b45a86f93a28257c57cb53553916f1f6a8a6a8f84e871854567354df0bd842aee558e33ed21)))))))

end Pair279

open Pair279

set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1.H1 := by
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
