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
private theorem part1 : ClosedState 279 (0xa0000300000080000000000000000000000000, 0x204241a013494410000000000000000000000000) :=
  br 125 (br 113 (pk 8 13 0xa882bcb71690912d55728e18151c235572a266a7a0a388907553c074a52a42aeacaa266a8a2962cea18abaa22b2a2a4216e282548a796a272484ac82dc992b2a285b94a09328a5b96a57846c5b16955c53ca515e16e0832dcaf2d41435842a54f2bd212f45c421547286534534af08d14d2954f3042fa548aca86157286aca7a0a92f5211692da2a54513f0710ad63450cafaee5856916f14a1692956d515413350d0a590e1431dcc129a1825b82dca955c2965e82b49355d510468c496e578539570a52dcc100996e304759575455928a2be2b2a88aca962b2a28534772b20ce0ee57811caf21d430529824fc8d08716b504a95dc2d2b28ba8af564a682aa821431548d15211aa894e15a14d5dcacabe2ca5484684694e2a456aa2ab99a9285780f53155c5a855ceb54535) (br 117 (br 154 (pk 6 10 0x57c504ab95f2b429aba8af157544af98a1725e83896d15f2e42a25c95f2b4296e8824d8b55c5f5792f417d55ca384696e6f8428b75e42966f852af2a298a848b698b1790675b5772b223c2fa628baac23655715754525) (br 158 (pk 6 10 0x5b09723c4382348108723c5b8c129412e478c12c42dca3a5208516c568a895721c2de5b9474a4bd15127e2faab8ab85e96eb78b785f4a529aab91e08d5646ca8a4a525) (br 146 (pk 8 16 0x5045a45a4cd0b536462862ace9f94b0cd1653155114b2a2ab8a0959057141565672ae18a50c335412dd6f0a597abe8529412b20ca2a2618a5044902568b50a516a5b8a0952668564a116a4242d49915262a8a2b22ea2eea2867d7717ab496f50c2ea6655919717eb28468cb8bead22eab097a17aac92ea58b399b2969f830454b2e51466d3f55c2b24b8acaaea88de8abaca5145dd432dc294a19511512dd412e425c504b70be877ab2a58b2a7e2caa886c97d5355723c5dc2d55904b8fa5d425c8d0c50ef316b29610c55a4b785a8a92deba8548872bcbd0772d20ceac8bd3054b05e852acaa582f4815853f2822de2eea5a8a2d213f5dcc153529) (pk 7 13 0x11634a13284884ae252810a8f859caf2126f91aac83e86f91a5b4614b74a431a408b90672842e4991432de2649496e2945d494ada2b52108f0a891a2ee2cea895a1be54a822ae234628a92942145b8ac88b295213340a53bca8a8a159515210b72a207959d690668855a405714242ace55d3914b10a4c82844905d264234528a12ea2daa7a7252d21514c50c52f41266088f95e5f450c9702e97b57cb728e10a2dcbd4a54d)))) (br 111 (br 154 (pk 6 10 0x2b492853cad4242e50d08b28a5445ccaf14f28a29e514a514f28a57a1a2a2928a383d94709755d4f14f2bc08b52caf0a517b2d65c48d15aa7a8a0ab972a78b995f2bd0d424c5) (br 98 (pk 8 15 0x17218b2e44256716e16656a52258be86509cafa508908cfa122ae7b89120c204b306e5282a44b3341095bc29c1dcb3106b5b3a2965ad392c223e2725cace11a272458259065282089716e2d25f56729610235a525780ad12c5494aa283c8b99610a9295452bc06e5280dca542433eb98a2ace57a720bd95eb38578b54fc2bc52a8651d2943432652ca895e1592e42bd4327e2d215eaca8a528578669022dea193f2c459ca5811c11caf59ca5a8a94a4a0a112c5985991b3345a42524084297b27286ace1166684349093904d23447ca517b2d25f52959d452bd4d0ab98d18d5a45a5592941ec1068494a9c8424b4841ae252a8a23e28a418be97b32660c5a49c852a8ab395e28a46ccd5354f) (br 146 (pk 7 12 0x1432a25c81ecaf20450caf81faa25582e56d0a89025b83d8b31562c25b8a295123559504156568a111a0ae2ad595342cc5049f9432e4559622b25b4a189f8aca8286829a41a865b454a8a2be142578a921229cab2942c44fc2954b4242a246852ca54a462ca8956ac9821562b2a0812c7d1660f71fcab294d9) (br 102 (pk 8 14 0x11f089544a1b3a173674c290a2f650d610a71661565783fada16510a34846969224b707115aa18599525283656d14729ea8829c872a431a4295928e28eb096e15e5b4074598ab14a54843820d672bcb706328e28ea7aa28fa820e216551ca78b8aae988c697d0855a450d215645a41a4b4ab22a5450538950956342145694ab785947118d15f424ad05bb0a14e51d6521429d615a45b42958d4fc087214714af0a7584b7161102294a9515414342a2448458872a44a89119d15f2ca504851312b4608a907916555c60856abe2a42a4ab4242445a8a946ca50b0a822a25eca3ab20d946c2ad650a7295092353d05b96128e5651b2c451420455aa20af5143645384196e55a4228e5ec51d512be24251cb746d4d) (pk 7 13 0x1590a909911aaca8a09756451ca915a8484c85b95a2a4af0a68a968c48457cab9694f49c85b8a9515090a291a2dc578b48a29592be8494f15e418235450ac8be848af2cc8529416e5293f16555ca382ca2fa8e14aaba622aea68a689893929a52a9e6085948d29a6c8a29391322bc988a29390ab304a513f2ea4c5290ab0b746c2146ca8a21a365314f4b5))))) (br 108 (br 154 (pk 6 9 0x11a11a568bd2e429ea285caae528b68a897a618558a59455b49e80d4a51412a2558a5846aa25c95a0825e45997a8482b45e8acaae544b91595852514f1475cc2cd571592ae57cb90b98ce2d42d53930d0d) (br 146 (pk 7 11 0x21aac8b693f16d4f4a1861801a864f5591211dea294a16b2b27784a8b305f29c17ca93345282f8bba862a4b90710632c22e454897544c32f42941de3d94b16f2f42aca55dc2e4a8ab22da2da2a45299a14a56a8a14a2f4a8986a085087b9562f42d2102b6943514a515130d4d) (pk 8 16 0x478ad0ad5c40dc30d7b2a234a8f88d92a19d684b08d0aee908ba8a190a52ab20ad29430d510852c2468a388d102294a90ab14e23c5985295214a56a3ea08508a7050a8a2ac528ac92a12a5954923455d512be11a29ca8a820792942144791a166408af956282a8a3e12a08f694a711b0408aea29422b42845694a9085a4a094e294bd53411aac8bd18b2e20a517c584bd95162d590acb3ea089f8a8aae51d4d33450455d4d1572943042a55728e5e8b69572d4c30b995731657c5f1862be3bc990c31593bcaf94a0c359427eb096a294cd15a11a2ea528ad5040c6a895f08117c0bcc31665ea129e85a95f12128a5c8c30ac91a08d2a44e55f30c9915f28615250d3101b99a15261a7a5e8b695f5350d))) (br 154 (pk 4 5 0x2d45445e5454245c884961172106316ab9612d4bd) (br 146 (pk 7 13 0xbd2be55c21c31425c204b590e5eac255d3f0ad17a17ab08cf85295a2ee20cbd18a94a9617aa884a4a918a0b694a086aca96544a68a68bba96948ab3045849e96a618a68b5152a28a89710812c4a683dc8f0a95dd4109eaaeac8584a8a820895a54d14b2ee116538b514a177224b75642dca9514cd) (pk 8 13 0xb708c618388ad1525285956d1092b5290bf1722b45dca909329c21c2c2b5aee5b85f8b916a0955dcb708d2ed590bb8862824282e88522c22456449aee214bb2942a42ec55c8f0672dd5905dae610e23cc31755dd4147c1722ed1b16e16e458428ad29521334236608c317a0a5157545450ad14f2ee508bda825f4316ab97b0bf16e2ed455642f666d575251b11b16e5dc6085baa22ee2fa5dd5752458569484cd53417c2b2a28ab29458852a3605f24417ca530455c27e544a913f16b46cb521c424a89574c4bd029d59282b085456b27e5ec16aacaae8d829559514cd0a70bd16a515470b0b765155730d3d))))))) (br 95 (br 113 (br 165 (pk 6 11 0x21c5a9351790ad3045285e9722b2668b3494166668e55044844d4930fe2da4d46753c2a4909250b54d458c4554f24a4d5a729c0dc758454cd1155345d4bd5e4166bb8479d69285298b53c68c3ad254d557) (pk 8 16 0x4583951553c2b2b68a6aa292866a1a10e4342b28a94d21aa780396ac596f03ad5121a92b3627a1720d2a7a4a14a86ad617222a2e4669420a54542e28ab3698854a1a5389c94f1255345e429d2505e8c1434bca9eb6829d15023af2929debb8a285656d53cbc8bc94f545670a518210e5e86097244c4349e88a922524a28eb2265a85bc66c8f3ac5ca4a5b86684548d99a3ad5716e21ab385a8b90b50218668a9d64c8438b5ac62365c9671d64584c8c119a1ca544a69ab59d4f0bd060ab20ad68cb5ac613f1dd77334a7a4aaf85c8b38b729429c5ba2622675875853a265185b92229e24429d131d65a8528b288729a58c58c9fa8a5b8588ad0b715a28ca5434928b19d6728b196f1792263bcaf877946bb96733541)) (br 117 (br 160 (pk 8 13 0x5096d08f234294ad0479b29a8949352f43645e8ad4f43949aabe0ad4d41029a97a898b09590b94d414aa295153c4d41729ab06a5a4a14247c5f5291135342f68f87796d14a5095919aa283bccd1751cabe85e8cd294514b6ab2928a280e97244c1729ca3e17292a6abb8b6823d095f458c2fa84ada544ac8cd514584a29515345f423ca516f2f414a5e9729e82ea529592fab6951495670852522d428c8d0988c61ca478b92b45bc76452a7a27a9484297214a9a97a27a2c212e9e94d2a24fcbd08f33451a2636e5bc9486c9422de58c8f0b928a14566d6101b5dd67494b7) (br 165 (pk 8 16 0xb10c32042648494a3645f4d115a2f40d65e9720812ca9c840ab24c4e5012909314594e517b565450d1a2a2f4728529453454d0bea8a3952906c8c22e45a82e551425350f38262b2b18212b6afac18b1a6a928b293115916f316be8cd4a423cb29292b2252694bc98a29e66a8a08d5f45657517d18611ea79ca40a5e8d145422abc87281748762cc353423462830d7d2ca0ae62ade928a78c083157b1a762d7d4241ac62a4a9aaae1ca0a92845657918a928618629794953506694a24a5e54d14f21374c19a31af20d6314264628cd5e5b310962c5e59b5f4394629790c549466ab20c5425355142845e55928a3342f2b6a4a24a9a9722fa5345f4e519a17a39442460af219a5081aca96245945a97f315254a577) (br 175 (pk 8 16 0x262faa78594bd54410a9c9593942123582b50959d3d1210b73941e42dce55a41ac5baa24fd4d08b16e544455574d419ca8845583186a68585154f49f8c184e51556490856515544a48b3913242167394a8ac2a68be95922636e0c6b1a129e92e15145458445a7a534b71611592728a8ac85898b5f53d18b5355704b16e17d30c5ecc5a12aba6a4784784548f4f43954926a26abb87287291e31411e84a2a10923c8b2dc90ade2fa2faab85eaa20c32641fc8556422cb718b05eac6ab85096e22ab3a7a1165e453d771a31862da0c158d8b4255716e9a9723164fca4855c4b88b11314a729a211e14a728cd30d4d0850588a523ce508f17a688d798b0a125cb505a91e618cd06309762c284bd0870bd25cb505922cb74f529) (pk 8 13 0x1251454242c4ac862a9a45884b8e13d28a62ccd983424534cd8a2b0692a7e1bf6dc5e8c5116212ca9210aca8a929795bc10e5e4b1a8a28a0b72f2b0a4a9f872a920eea68be8ac9252e42c46ad4d5154f5dc28aa893d0b686295a5c54527e2e29e9621612de172b8aa22faa797a24a24a9e818c8115149461ade24a5c85b951061ac66284948d335455644848a88aa8a58422a45af20852046f4c514a2eebe8418c5342b0a4a53c3d62a452a4a2c290986a6ace0965b42d5b313d1d730c22db362c27a8492566c4c4ac9511094f49297213945466d3d24ab08eb93929a62c5343152566d2919b3165246fd515bd57)))) (br 119 (br 160 (pk 7 15 0x2340bc5288513f2c65b8ad0cb0652b41e42d88516e29cab2841941256d4c4e50b2ac24d4bd1314f4668142848c5a9e4c4e505a9265e853d6329c316db89f9634c49e82d8a32f427e5188b2c66696e8d8594ab0ab4d4172b1a7a056afa5b5632e60716dd6b1b2a292941c2f41525e8e516a6186183b8af94b4a4a133525) (br 175 (pk 7 12 0x1658b1255e42f4628bba96069314e527a948a49290b72a216e55c931768aa360a508b2dd3f2ac5e414a8a94d46c294ab53c56416a6091a2b45e8568bd0ad17a6c85da0e34e5a85685295109362d092d6aba6a4f4b90590a12ee3b8219261024185a92529a10e29ac5a524594f3343944a44a4cd19c11610912ccd1ca948b955cc3) (pk 8 16 0x4694d1462c6418a495914d3f660d630a2b5eb5a0e16b6bc7ecb5ac63f8425451792a292898a7a2a25842d6408b70c556452a8a0c35154d01f2ad636dc1724592e1832c662c2ad256dd3f0b189495a5f4b683f96333545050a8a2f292a7e1caa4858cc35357702e4a294d24a4baeea784257d13d0bc94d5dc61a4a948ac95127a5c85cccda2a2c69e94d46d57024a7299604b244194a514e5183f98618628ccd0a3051ad218ab2945494668928e530d2906596a5c8be8569b206e30ce518227e53956bb8849590e54d40965194a16a2b24599a1252f428ccd159515610ac93522cb90c5135394304ad0518d606b3447f2940dd3117255a0e29a6bcbd94f04b31214a6cd6529a0969a8fdb6e29ad7b161ca102688cd0a34a45caee1295dc92b361e770c538949791096bd732ee0cd5148a8e526a14653b162e4c355d4b))) (br 165 (pk 8 14 0x51453d311314541962b4b50ad18a11ab6a8a36453ca342451458d2949419446ca319649422c2c52523cc3038a122942accd00f15603703ca519ab18424970ab29466a9e1455bc87062c2e28c0e2488a319c18c9292e6194e10e52410e408b09bf30d3918b1af5ec5f4c52b2948b6a621095ec204c51d32e6614c5afa565451452520c3514d153416f62d091450c5afa479869a8849451454a430d590c35345bd35494114c4847a6a2124e4b09892b2bda9eab884862a4a0b606d5b4091285352b4504cd0cb05b28d7d424212518b799a9295611a15a2ca5bd7d4d428cc50d6a6a2cabeada2da92a8a2b26a4514af8c55f4214cd06b0cd28a5cc30cb5315254a5771771660c6b18870ad1515f454a821160ce488a290e5884094511e0bb91a558c5a8a2f8bb90e9a840843a72152a09352f422ca88bd0a91834d5414c40851525597d08f28d091352da2a5450932d4a5062ab2524988bb8a88c55652533507) (br 160 (br 131 (pk 7 10 0xb398b01bade10e62418cb5adeb191e11a1022c64897a11e234a9584584b396b1a12d6b18b2a6a3f65ad515141623685091a05b62c5995a5582d56318d5bc28cab139163544b694d514a516d16d58c5bcb98d0ac62c6b593551531) (br 91 (pk 8 15 0x2525883085585a92647c4780ec9f926b390223e11e5996256850811c812b417cb50ad2c50d0230d286e22c45166116388418a30e22ce2eeb98a32cc5f0830508fe5588b58c21a1d88321c8d0b390e2ca9f845ade0d217c59d6310e0ae59a521631842cc8746c59c8f2f425c2d64088f20c23cb313d28c102244428792b4ab1690b3564b2a1a1634e44248f8b32b446d4d0b32da86a8a5285a4424acade2eebd85a58958d6d26a2daa285dd670ab252a48c68b7ada46d632b42ea2cab1a364a4bd045b6e5bcb39594f436eb1a9a04290eac94d4353107926208723c8109e88e568b295117b5151f13f2c628ca28b1af68d834a4a15a1614248112514e22ca9434cd) (br 154 (pk 5 11 0x142bb86584094f2d62cca895aa284283396f2be58cad08515a5395623c152364b9a8a8f925) (br 168 (pk 4 5 0xa285094e2b208ea2ace0c359d1f09304356525) (pk 8 13 0x2e63262724257d58c1fcc1a9e0c35bc25d4f06358ca71652c22d2be96f08716f5f459a8a186565250c99028f8b798d1a15a416a6189c94a65a1abb89f8cdad227e37ac9a8a316ba8d0ac617d42462d595bd670b5ac62ee59c58d6b5b458c2a4b3a9e5286c42b1616342eed08b7afa08eb5ada2de9ea122362da8694f29214aa6a62177634b485dd694c55962430ab285bd7d2b224c51498ad6b6830c670812a414a848cd21465a1a0a32d633a3e16d12c2ad8b07f19a306848b5a3ea78234930cd2acc1ac65bc21247820ade15223411a3f851952868ce61ace16b0b3956a788d851a1a618ce06e30d6f29c59c2348dac611a0fe2a50d23660d4f1630b6a9e8f9222622e632d0d11e16a2c454ace6192ebd88689f9632ea8488689291e618b684299a49421a668c324c2d21866585095a8694a0851fc92ab2bb85349e8a7a4a5b4685092b2b489e96d2d6ba85a4b69654253f59d5f))))) (br 175 (br 97 (pk 7 14 0x6946bc8d8c8a524d563163346a68ac8b1a6a53453529314534b1a3e07147c6588f21c05a8d812da723cb309a8e22ca68d4d15209623cad08d90923ca51252364a4b319c47c4952903fa9a86853c77112244ab196bb85252903753416a869960751fc5a884939139544a510916d0374f4a893558c2c6c4a9a4941145d52968d5723c970b4ab207f5a42ad6d2b29e85ed4f1395654d14d54567) (br 102 (pk 6 9 0x434204a485497a02c94a9e94956414a408e895a0a963458d654fd294242b2a68438b48b9ac66054d1634f5294942f4a682aab246d4f) (pk 8 17 0x3142d50d08690e614b398b5a5291892d22eece8c52ceb28438429672c25b5155642f4be8b52da2da2ceb2a7e21a2e65acc5afa2fab6872d8b595574e468c2a5610b10595650d0b9a7e0ad6bc6248f55c565694a42856f094b362f852841af612eb48b3a7e08ab785088f052a52388be95aabb1634604a56840ade0831fd0d04797f3164b84bae618b55cad0ad1c762cb74a56305d15a316529072ad3d08104091632d7d1152deac821d15081295651252ca55aa22362daac82349e94ab2a922a214a2deb188723c2b49c96f2ee11a5dd632ad35034a72081584b291b2f4284214b1156ac9350cb2ce21259cab0c496953410a3fab286865a3652a9e07632c0cc498832446c85850921aa78529a226a4a4b51491a327e524d116a21aa7aee08323c558b783fafa5855108f1b2a482054d3442c49a8a516f524b541d13))) (br 148 (pk 7 13 0x4250d0b5584b1862ace2c26685dd611a53352527213f26258cb74f40494f50924a0cd424c55645d459cb9925314ac805262a4a669135342eef396311353466a8a21a4f4212b180e25698658c8face1e759c6556319a5ad7751434459cc35357b) (pk 8 15 0x5aca791514f4342ce5dcc34e45452502498a0c319aa8a4a4e54513113152458cbbaf60874f49c94f6242deabaa227216a3442ccb193f2ea849452dc3441fd4f5b44546d46757d2ea84945545592945b4076b6a921955b4a4861a4aa7811a848618b6a12568b6a4ab385b5255dc22cb70568d28385b5675bd4502595620e2dc56a8a16e9e93f13d272ab8a2a9eb28a78be96d4e49284382150924a5ba7a0b323545564b11c51864e422cabaa224aa788493f10908122a61aa2151205255bc21253c92aa21029f8848438c36253d0554e56100feb6a7a16f5b4c355ca7a365e88f84b94e17729d131453345142350d2da1060c65594e2c2898cd53c14523400d6d06b5645291f59c2b2559450ad4357715135e35e8daae6182a2a2821ada162acace09ab9828cc55dcab8a7822481584cd4954d)))))))) (br 165 (br 85 (br 113 (pk 7 12 0x5793233419a5787a8cd3942bcc149439466a821a215e72862d4f0ad5b4cd1822a42344c83055953c534d14542b2a7a4217215292a6a3386884593f2d4564a893539463417cad1de608988529353046249c8b1ab24d4b545423414a56a4a05f455513342e4234f508d3352129c3d547) (br 111 (pk 8 13 0x23614a7a8564c349418692a6a2120fe928a7a62d387a8aca4a4d46b1092f6544534395a11091594955158c282564729255454f01b99a14a2e6aca4a159495510b2ab2a18b296d28a4948da9e1cb5b48d94367d971970d914ab18b1a4a9a94e1a72a43f89487f3d430c549510393045286694e162a7a4a4d4c716d125544424a92c615111caf066afa46c62d2553c6bc30692a9e32e57a6a7b8548f51bb17c3351f072a8a4c494872aa2cb82f8514cd0cd2a4a8b2e5785782bca2ada7a8505091527287aa9acf85683943767c4c4af4d547) (br 119 (br 163 (pk 7 12 0x5a8595af5ccc197b19d2da5342b5830c55edcf0b695207b314534e528c28a3596a252608b68b51dc5049ab06db8ba9151ea146a68628f55fc3d4535155cc7f08a9826387a865cb29735f5351352ca5640a576c2b56d6dd7d5145a4515652b28a8565454a45152117953577) (br 166 (pk 6 10 0x65a4a0da1e45dca93142b4e512509286e8384581ba4a7b86886c8c09ca92860525305770e505f3059f0beaee2fa504f758cf50f50e55053112514e1153d4294c131cc3) (br 154 (pk 8 14 0x79d0907f172224568bca2a08b0cd5162c4254f056a12394394b50c50476a4971090973945cca35f430c0c68494f25cc15dc132ac95119f60c3064ba9e1826181b9450ad3645a8c10b504f30458d9f5f57729c14230412cc516ab68306b1942544ad05687600e608b55f429442452982395153dc59412c0fa7a8a5132544c528c07c294ac95f67c2da84884afabb8f73942da33ebea122ee7b982316212bb9830bba12b2844abe5aa0e14a6384282c509132234264a52b2608304a5186628a88c30a3424ac9ca0c55945dd6317d5e4264a50c130cac96a182638504f52121993d56d36525) (br 148 (pk 6 10 0x1e4a318e11a2b4638ac9ee7a8c58a701b8a75f45f4ad17d505771863dce503e84b314684b095a1773041c5452941823b8c730c594235593d525) (br 160 (pk 6 11 0xa28ad0c590220e5dd7d09929451420e40afa294ad424684aca6230c5b411a84ab211e2b22648d14211e2647284b946528b91072ee5691f5f4f516d175024ab272afa18e618514549513445b4d929525) (br 82 (pk 8 13 0xfa608b2aeabe85dd5907f18e5dd650c703333e838b2aeebea422b2988b697708b53c066be96d18b18b5c54f2c6a88a796d4c420e518c71722d45f44848d3046c8165650c1624baadaaca2a29e5b4424a78a7adaac85657d524989ca1653644241e40c43ca0e518ba98e2e25498a395450ad04baee5390706194f01db2ebb94e18283b321ee638c49790f396a848c58a7aee58cc1ad22ee90afa11a00e29c838c734425c6398a3025a4908c730462cd956525) (pk 8 15 0x2ee84af22eeb18b18c1122584114c32422e42e4d14542ee2e8c71ee2b4b1975262242a49ea12258c524f5186728b19790c11ca2c64798109734431cc35a4b0a4a132132484f517220ea28c30ba9621972c52553c24a31db758c264928a492124add86353903b5244252102ea1292b6ebb84088498a2fa30ce50c10c54246ca4ad0aca0f70b5182484f50f74557d5c41744246191a0fa30cc5097107304b90b93644541328a884982be8609152eab68b18b684cafa8481b51541c424f7234f502357d3d461823ca70a104cbba28cbaafabb822c8d0b124507424e50c31754241e4849ea2725d4d11ca16a16a17c32eceaee236b1a1230c8d5140fa588639863d4186b4ada0d128c458d28c31153d4e52c60c528d0705a9ea7b8c08c33048d49559))))))) (br 108 (pk 8 14 0x21229e424a507f504928c10a50a51165448d151141294ad25c3449283b9255dd4d1652da28211eb28f222cb194d2a25383898e0865b4a685e4928a892e2a25395a1411d46a40dca12356d425350b691a2da9a95151c18c545091090c345414a469095b55911b16d544a1a820a12a25685a88d0912b56d08495a30d154d42ee9a89a95a928b083ba3626a30d25534494a902856d4d454951131535473944d42a25295a2826687a8c594a2b229ac594f544334a90a50912b4a6a6a928468cd46cf7) (br 154 (pk 7 14 0xb19312b22c6594b68c596d5654f1a108b5bcaf8664a2b52b28b2ac615f62d51035aee14ec587a98a1735dcb314f544514525775bc2d4cf8c357c25c5cd7758d7d0b10a132c628c30508da10a589ea10a186479660915145a9b758d6d16d1a12ee5bc316bbabe11a2e6bbac6be83e8a503194a488a32845bd512b50916d1815dc538bb95e31a15f534993d45b45dd4d0a12445aab212e2da5bcb516d28c28d5142525) (br 163 (pk 6 10 0x16116131405e62b462ca5a4b0862ab2a2931054a8a096d1a5215945494a9a2da4c45654d5445941045a58920e2bd6d03eada334a91af54541) (br 82 (pk 6 13 0x5a4c48b9a722c6d189c9422c6a784b8b2a9eaf9071592622da5954f45445433abd8cd1662156528a848148d106353c41c568cd0beaca46a12a88b48991a241d431450770d623c9714f3dc53d1517716623466a1241ca9) (br 84 (pk 6 10 0x19a27251431459a1221266aca2120b330c1f5095f4494cd5040c30cb18a2cd095dd7d0673347ba5223619a928d117730d4d) (br 161 (pk 5 7 0x8d5dc29a4bab2022aeecb95e0a7564cd0cbab21773d43d56553c53cd145454507) (pk 8 16 0x2d2929390c5b6a3d4668a1504988334bbad2a68204ad142142988569253d4668af0cd15ea692624a4c44c5730b51423458b12518b0cd5dd0917753c5b0a11a22d4c69ea21249432cc32cc6854d564204598be95a2b20ad24c4e5595b40dd6529c30c132304b0ab2a793129a8a8ac94d15e83af622a494a0856b16272524928b4a82534a11661961a23d42050923c970a08bbaca848149253350757c3d4272be9612c628509139344424b0a8a08a04b30c57a72096a28a78bd8459662d2b1945424514d11092d5592c453c3453914f4c4a290203eaca84828c494540faac963514990590694245783dd6916a186334b311558d5949422c0bc6194e1962b42d4991466245fd753522ea594cd5dc1962d4c315e335254a42bc2645397730c3dc9482c8b9ab24a4cd1772d261a4aa698a0c153c2728aa1218b5b4b796302db162ccb1ad2928629321ea12525cc3262a685b55907a95a3350950551)))))))))) (br 75 (br 111 (pk 8 13 0x5a88d286236b2850ae22861f45f48d56434ec585f50955c69d634a42849c82b51f504284a395916d505451212826385ed6508d55c425632be949ea1695945ec42456adaa0959084902b08508ad08b294988659868d8198b191b0a9286a0afa2b52939416320c6594a2c6544eb15e11b2ae3b98628e55cf511b39430c7aa82a68684424c52b2a28a09592e4316be83d5af57d290b1b5e306a79ee16217d1b450c8d5040bab687d14331646ab20a150418ab9ab2a285955f0a15652965c0b928446ab25940c35f4c507a942afa525355716d2be2a43141547b15f565631825445286098663a4a0369427285094a3640ba2b98a2fa568e09791ea18ab688d15a5c8b6860afa18a2da50b4e159285574943046c95131d35) (br 117 (br 160 (pk 7 10 0x2fa1526587a9422da5c8a895a1724a4bd17d17d1425c862d7d4a57716d2c2a38be8bd2a215216d3957b2a2a3a3e1521729a872a862da5d55103445558c5e868aa2638318be96d344344c70312daa28e50bd1ca3bd295dd25) (pk 8 15 0x11523c214f513216d2e5251523643e8a49452b47288a8849ea0c5424ad0a795a729620132be91e629863642bca88d9494204e55345f4094a8841ab232d151591969284189931cbd06198a1325e86281ac991315f4bd42429a628b4854aea152b197a92a521092c458c8d0588991594c42b5495f4f50d111e2fab889caca2da315591650bea72528bbab2b185c95e8a8bd0b0a724c41468484257d59418a46ab2a29ca2da2b45e4b18e55f411518d7d23c5e4b918e9a88482f2132cb98a84a8a1061dc3588f19768ce507d17a50a520b918e528b6831481062a12478b9235590c72f40da65cc51692caa181754323450ca50b191a50d590a10af50cbd4a460cbc8b90bd31d35494b5)) (br 108 (pk 6 10 0xe503a8ca494ad0f512511524ab688d294b513505aada72986282282534c35844e4a08ac8a145415a7b87bab2928848ad1ea4953517a5c8528529353d44947b14124c1c43f9862f4c7) (br 114 (br 141 (pk 7 13 0x18a3165dc5656d05086e21ca3052b122daaca9e9c8848a7aca5654918b18a9486bd7705a5a55b58b18b09357d4f08d564b18af8cb9775b58d5040742d433abe9622b421ca09630a12b4a53bc1c4b18439622ca152a094ab68ab977564244c551410e2956d2520cb15ab6a8229e2eea0ab29885dc5dd6d16d4c5415341964089495908d5b44a55f23c1a23288f0a71965495f504c3) (pk 8 14 0xb53d460d410b5157565250dba9e66ca38d3828b2e57cbf8c61ec2b45185ab4e51c3d55712c2822d5a758d0908d26a26a5a52516323ea098611e23ea08af16d1594942ca47a8284ac21832d42d2a7aca5341526345689cada5a59708d51d4103685188f294589de3162c650a6a0da6284c87a96323c8d08b2fa6441b4a10cb1392d426a3e942a0847962b685f54117d4d40b65096323cad4241422594d049952a08be8c529aaca4aa28a38afafa2e65ec7a93128e57d4105a91608d3146155f0a92c6a0afa28256a1231621c504f50538f6578629862821eaa18c524cd083d5431633155949529)) (pk 8 15 0x14f3dc1b50912229a17d51428d4d2c4294ad3d431ca6892a526082a5450ac8aca12588ad3d54104391a204a08a2a6211658c258162479495f411646ab2a28c73d40fa478c71a20b24c4a0884a92264639ea09658c63a4a10a2b292a8a5296a14131c212ac8abafa948b18a882d45d2e298a3631cb082ae84a3658463ab28a87aa9a2c65845d47aa5218263a4a23631c0cd29294bd0372c60a5284284569eaa282952531d3513517a5043d48a85aa6a2823d99606096a8a82948d3d408d65cb50a155d3522cb9))))) (br 90 (br 154 (pk 8 16 0x1eec599f0f758c424b1a6228e618cf8c355c5e4b18468ad24458cc35140966198e28e32c2ae60860a8e0c112d0722cb917714a1965c85b5453dcd90c30be972bb815d0917a08a5d4c504391e60aae0c5204314bc972a384384391e2f255cb94945642645798a2f48a98e758284989960ca4c86656d2fa5682dacfa0e002a38deaae0010dc459633161315b4c30abafa75ade478a385ccc8afab78beac61395f45f59917d6456517d382183292ce8d697d2b49c8c1aeadc8b1b3208f2cd915b4aca8a16d5bc55cc31573ac3326356d3224094104790e2cd59494e5159053aea2b2ab9720a5304c737c55c126264c131c29ca515918e578638a72e42623e88d0a72e429c6395e1822bcbd454e3) (br 138 (pk 8 19 0xcc9310c518634490862a4ab488d8639869c9610a91690d1515090814e56505d1eac487b95718658571040aca4c8594bb8c3514638a2ac226547092ad2132424638b923619aa2aca1461328d8c72425157129412c4387bac60c64584688f46c23c21d1b14a5184085854707755c8f30c186588a532c30c5286191a11a0b252a36608608cb2e463830c8d80a97246932ac8318ac88730c41cc110758c564f70408ae102668c3584212438848a528d1b0c331cbd0b7a122f4204af1591652e219aaca8a14a5caee1395f4234a50c55645eaae0814245e95915e2e5470c531ceb16d0a94e4c482f9392346689908d84ca8a529475c44fc6098d19a05755c28ae68b92c2539472344cab22365e9b228a102b4840a722dac483c96d28ab889909924219ab082cad21d63d5390b4afa132b8a625e8c685382cae2609392da24a6686697711b55c6091a0c155c991570af31cbd564e3) (br 146 (br 172 (pk 8 13 0x1be2ea7187286091e112304579c62421eeb49724686f8e51b20cd5a4871d669c1dc6c8e50af38d770a295e31653cdf0b9364f70311822bc1541547b3ac154df31d431751ca2d238c614e555c252728ab9c6bb82a8af18237cc757c30c5386199f3161d6cdaae3ce55cf70a51a216323c8d0eb14666a8a35617d55c334f75e56118b16329ce304199a2c67585298217a4c85b48f30cc73bc58c30d570813dc304c717d12908d204af08111e61840ada728668c318e7784984a88155c264c73acc5) (br 160 (pk 6 10 0xa92be1b25a472ada1d42a45c91a2be234286408afa521de548539b2668778a91b21de3dd692f4364365695b4a518919d3ac3d4758a78eb5a54305e8f75a430ce55b430c186529521ea294993bd7d) (pk 8 13 0x31c21cb18c318e16f204e51d61d6718cb84786f98e618438c304391e72a1258afa1263bc718eb0b30c33bc7597904ca9e5e4b15f5610728469a284854af20a939437cd15a44ca8a07a9895b4b916d58423c5c846ada152c4847a8631450c6298e758848c31d655c5b4758619791d6beac209920c304c331cef17d1212d208d32c538c316d2ae29cb32e46394a6f8b482598e1de2e4a704b3325a4c1afa0da0da264c724c2eeaf8bcada2da49aae71aca2f20e52f56918d62469c5dcc59d6425650c55843955f1092c2514718629d6498cc83150901b30d690a958430c58caba8a15a7a82eb0a6f855cf50a9514e31431972cabb81ed4306d314c70bc997315573ad7d03eaca0c150c8d06fb1aaf82ea31d433acbd0549d61beaf99a2e63354529529))) (br 114 (br 148 (pk 6 11 0x13d5f0c52f657c6fd7d55c3d5470ab8c551498a36146264b083686191a2441b4b11326285147d2a42eeb2abe1ea14e5497a17d169315452b509) (pk 8 14 0x1854245950708109910237d655842f44fc6faca8d8e31ea1623d423c2debe96d5950952465c1ea1b96341c7b852ade17d2047bac238c5b43bc23429cb79775f56d424166bb9868d88485bcc323c11ab7a3638c306db90715e3127ab3e236bba8ea085b4b10458a2302c689cada528c0a8e2d27188488116d4e420e20ecea9260412a8f801d09675691695d40a22795715e37c295074e4b11090ad2a46049c98a50c995f42de5a57d30a634424c89850ad2a4c69615ec2346441d47191aa38a5169272beada2ea6dc12d7720e3dc2faba94a0ad47c65cd1ada2e6b0a8e77a82a285d50907d071126b68bd15a1755bc71a8ea0a6214130c3bd310ef51451cab91b2c21662365185d19d2fa13f4e4b0ada51c8f0f52648d05183c91e4689931429cbb95728e31423c23c4c9613144e57b2354542559)) (br 162 (pk 8 14 0x1263323dc55ca3a12212ceafa1021bebe95950c6344c451cabae25e41f462d755257d0b884791a2b4bc856972bea820c31962f65191aac9de0fe306be871875afa468174810c291e1c423ca105167468979292be962b682892115211b214baae21120ef47c9094a242a38ba9475c423c6188d9463ac2ee8d88d946718538e337d7d2c42a451c639de1522da718318a32fa77a36a08a186188b14677877a422ee8dab22c650c50ce30792c675a52668758b68a4969334c68bda8e19a08f425791493d45d49cac608e618639d61460d68d9bebe812d090df5d44c875a8eb89620c63d4618cd08f14630c8d0d121275851caf1474841a25394746cdf5642bcb18c70c355c46d470c328e334eb4a4c5) (pk 7 17 0x334c72fa185565991b23160d923d6f02b4ef5f45f4334be8ad2356d2e50919f07d0c12f4528c531c17abe84690284a621b220e3dcab8439d61de2b44c8abaea40afaa48849591bf31c71a722ee2e4638e30a517a5c438c37c71b0aacada20e5dcb18c31220522ae58c438af9868494933423c37ce32345c823589294294c10331c62b25c9320aa568bd5f52115f143093314c714e2be2fa62aae2eaa3871857d852eebea42087132468bd42529)))))) (br 154 (pk 8 14 0x8a97a2b41ee8487a8cfa12ab982157424a30ac87a94d314a351467c16d8d16d55cb91250c10c1454c331c182b68174f51a75352505191e568a28c7454d90b686254f15f67c6858b55cb1a123d42ae2b25b57b1b20830ccb198b23d090f50d94243d48f4956f0675775f45f56f0a758c674cc85996368465c5d5a11915bd775b45dd59514e50128a711a6282b96f2c6728d90e5294ac860cac8bdade5f4e51b24082a8b68a516d55ca398a5c884865ca717d175565572e5250d91461b26198e6f82a5790333942ae6086098e5287295e14a23432cbd2e4e3) (br 114 (pk 8 16 0x18906b3122c69ca121d65b4b19ea14a51c5d5590bb853af632d6d2ea2ea98902b78e302589319729c2345e97d316bb8bba8e3aa5d4cd0bba9e364a55041b42ee51a129c84885190201b24c528f75042146fab298a360da2b4294df13211e22c22c8d15e295090ad0c6af6548388f395a2fab19de08d424234549691b25680b43a9522957506b4e56d5043140da7784e48d315095654508128e53c29455d094e4304cf828cef18a8d85e9c60778c55d57d32213246d852da84ab28a81b854ac614a3357720e2ae51c51cc528619a51d1b37d4d099146244244ab8cb8cb5a5090acaae7583ac8103195e2f418c8f163315595bc15eb48c8a9a1de32e54a820b165c534604cd3bc37c5cd4d3155951525) (br 113 (pk 7 10 0x4a54109f5e4908485d316d2866f8b1a8214aa7a8a2861775656d0631322a26fafa7a8544c10afa720c753cb1aa20c753d712f40ba264c111a11a668668459821824c8abaea08b1a3544a19260665d5cb53cbd5642642bc4caee1825dd5753515) (br 111 (pk 8 14 0x578f708d9625056d04088d504a911f50c11666829ca542429ca1851d1b17d4248d08db3a5d4cd564485710af16f51c638152bea12ab9634a4c505cb0a2a2be82c4c74c431d3917118509cb0a424c5286aca8a1472e42e57d1092daa28c7504514514ab9631095f4c5286212afa527a8948d398e2422f28d92951cab81ec52ac611f20cc70a2b06a3875aae6282726398a544a19eaa68a2869ccd15124262852890951234484c516d15161402cb1334314baafa5c8cb8b498aa2ab219b1ee6686697251429cd91522b4bea821ee58caf85f56955c0891eea199a30429cc530aaca522aea68a082696219a146628c14a430ca531d25) (br 108 (pk 7 10 0x2b2152234528ad5042724256d0ad051a122b56d50428246a8a7a85283054f2345d4cd0cb1822356d07a94a2b2b6ae28a831c7b99a28a3ac3dd6d19a528ad1ad08f10a5282a2478c729490810ca52056d565251410acac69285498606e1fc7798e46d4d) (br 117 (pk 8 13 0x18e2e43053127224294860827d2933462866a42a6890847caf314564ba963335450ad14a32c5e88f06691e638b94540c1484f508f18e15e5ca2a18aa29322b218e909312fa0b919c132ac8bd31d15030cc706755cb15154f0b11510f551ccd17aa08515591412b251d6d1723045f451c1b52909091aaca8a6285b5594540872ae51a522e48a97a8483348103b2825c81da5232eb78ac8c51412e40dc61a52338294ad2521774a4c10a30c10833342b2bbaea9497a438628c10c12f4314608bd15953c8304b08f3bc549861ea252628990a92a260926638ba8be8bba8a948848c108d0c118e6686397a778ba8bd3155907791e4a54d55d25) (br 146 (pk 7 11 0x5d1752f4628439070cb986ab9821ea2b2609ee2a4146ac85199a29430428cbd19a6198e14a12230414abb99a848f504897a314604695693322d214a2f5575d419cc708f3dccd0c529a1865e8d29693325d4cd305594a4102518a6ab218e4a4a698a0d2294a685294d2ae9486b452aea22cb18f7564cd0cd2a545) (pk 8 13 0x17b2a2be8b89631ee17a63a620371ee668910cd2e463a822829c8a08af82f57517533559424909394a4174b1853d8b0c757cb1aa208f174638b94e42eab4863a72588668ab982182bc81b8a710951c3055730c045a9e46982334b904a8bd30442453c8b33429e5e57703721ca346c53c3346b44397a294c331d5919f1ee55c618264a309930cc70aca9e8dae28a83c855cf528c22ca78c333430c1866694ab88b897718b2eebe861b4618ab487a9694252917b1975b453c52a3658c41cf55042345c82124694631cc51752c609f2c48b07b916528bd9860a346d413355951451cab86698e1ea9484c49f46c22d450bd9212fea38baaae1522ae6696351419abca5214a1627a84380ac8f454bd0a3334c730c3d431ccd5054d))))))))))) (br 160 (br 75 (br 134 (pk 8 14 0x19564af0c723e5285289291a5c85c8a52a411a4285c44fd8b20c5a96e08e294a95144fc2dcaf1722b2a288f8c7295391590b2932b1856ad215257cb6a721634e4ac86595216762c21c41aee5b89cadaa282ac2848515ab48afa721a24fc9c84e4b721c50cafac6ac8284595972a40dc47d972dc32c50835ad216e9cadaa295e28a4fc534c496d58c2845957731a14a428634a92b56913f0df5a4b1ab298829c56ac25645b5471690b69972dc549962b5731930a92da9f8c596d5142845685aadab4ace0ab5b54f0b9adab18e18bb98b63423d9f0d2ada9c963043963284569615a55f42457c5f4a39520ee11a57c7129411a2da5183894a08254996688a382096d59c19646ac616a2c55f23c4a89c9251675345b5631322ce2d2a39632a4a730ce5) (br 141 (pk 7 13 0x76cbd14737c2eeb28185395b45b54718b5645b56309529a312b19590ef5941856d14d0b558cbdabea78af8af81956d284d7aee0ef5ccafb161de32eb695f53c306d78c9877b1627ad7b4e142bbac68484397729a1755dd591652ee34eb9823cb71deba969057624b68baab2b18514ef2c62d2bd95953d311891775ecb68b697b51c32c5388f2dab180e8c5ada5355f30ce5) (br 146 (pk 8 15 0x17d2b21025c8d785eab24d4b68b73ac1d6be9de14a196344eb1de548338b085c8eb2b43acbd0ba882b6a6a17aac8758b92dc2da5c9ee6c8539670c30cc9d630d7d23c6345485b9b2558b08bea7aac8b3868cf550c3dcc49771d65b95f4a4e5054a9e172ac8a78529866c84f4d93dc31cef0ad16323424c529521434a459d6118e5e833961364eb15902394e16d59ccb0b1ada4798617708f59d611434a4eb395690df1751b27aa7e31626a618549ca14a30c579a21353d4ad16d1352b43d45693537c58cf70b8a6a5641054f05950c2f5673acb913516e2c6778df0569227598ea883d4eb0e52b2cb8758949793d40fe688529526c8578be95216e6c9cab686c8c19ee1b27a85b9ca5655119f2ee58414ac5a9e3065c4bb8294a95f4acac615958d733bd45) (br 137 (pk 8 14 0xa88fe2dc674105452a29a8b19511725148d15128a15a63ada1720ce32cb70850b757d514f41592c545084afa11a11e56ac6534a396e10929e51d452ea58d6d2be2fa31d510d796e172af95128e9e81522dc8f2625680d6be93d2e41aca78ac853c8f2b5452c4f54d406e2387aa9e59c0dca7831d634d5390f527a2f2a38baace0662645b98ea897a758469590b10952345696e34215a5ba5216e5c846856a125457d15116e63832cac8b758ca8a7a0621424c4ad04729e4e42e5632a257cf54d4df) (br 143 (pk 8 16 0xb29d60e2ac8478ad0ad2e46cada29a29a6c96e2ee2eeac9de2ca2e6ac95f0bb96e56824c8d15f2dc235595b42be77a9a9c8514ad0b932662d6d0afb16a685c8ad5f5510a7afa1862b423d615b45dc32d6d16153d4d14f1672be948b6ac29c83e98d15a2722b44c84684795a5498d5ec30a5cd6902891a11e56ace5b8c6ac25342fa54828d8318603acdace30619623d9b0ad68d471475cd6d1dea280a762d651455b54f17b2daa38b694d59cafaa272837cad0911712daa78d92b21162b46ca727a829c5493915a1b2b6a8a5cc51456ac257ce50bea9e1caafaa29a8c190918611eb089ca521723bc72875aa29a8639290b917b5f5513d4bd) (br 94 (pk 7 9 0x2385c8cb59ca38f708717d3064c5633bc53c6bd631670c316d58c8f58414aaf8afac651d29394564126be95912911e3dcb758c14a639470a391e316b1afaa893f3d4172af83adaf18b5c4a38c5abea885285d98e1b2478f758d35) (br 114 (pk 8 13 0x18b5a44f57518b5b44f403cc4afa1625f56d0b50472ac3196eb183ea9e2a2a38198588f62a261ace2725a49f9630ab53c5f4b6aee326186b191e2c6402b6a622a210254ace538559292c22c253c2041e4ab58d7d02a44158c8f0c48a95f45f56d59c4d49e8b3ada989963125a423d6d032c7d2ac3ac18d6323cb716107d5a42da55ac6031b56b191ebe84798b09cafa5b5632bea88c480c57d19412c3d91eb395a2da59c2dc319e358c2a458cef1734d4a881b5632e6c6853c712e658c9cada0994d459c4d56323cad514a1) (pk 8 14 0x16e1593bd3d0cb1af2e677853b12be85f4ef26a17d23c8d2c43bc6249aafa5c8b397504690a588b55b408a5b877afa2e2b685ca6a56823c33abe91a7787788f2c44d4b905b8589714d5632ce568a796306f91a1be56aceb6a8a11e1672341de4696ab682296d26a56a721632b42c45685b972b6a7e14a2344d45295aa88514ad0624b92341b4a495ab68514f506d5b433a2dc5096d58c58d512b53507796a16a5b9592ce2eab68ad0b758457cb098b5a44d5514f4d9)))))))) (br 85 (br 119 (pk 8 19 0xa74245cac630c4f4b69451632a25689c95147d3517b0892facc97917d2f6588d1172212ba8ad1b209233a5d57d56432c56a9e534424ac8b697557ca794d4e42be8f94f5442c416eb281ac7d5f44c46bcb74f4b696a0b75b42dd3d3646382085298e56ac67a85685f4ad2849881b8a313d15a27862c8d1452b53f2dc30c3fed38c6aeeb194f09114a5953f29c5445686bd455dc6dd4f27ea387a9611650452b4508b15a4594afa72545070bb96e06e5384e45b4a50b714e5696158d4529a1777054f16d2c62c6ba8b5a7a2c6a6a628d9ca2ee2b46887ba9e2fa3062b4a69b21b27283656308d5654513d29a39431cd10d918e56aa27a8548e530d25) (br 113 (pk 7 12 0xf50671ea728ba96327e3fe518a79432b4cd06896a2a27285899a538568164b53d45c96e0a95dcb193514714ea781a2a78a796ab48345674e4394394b726aa283396758caf16315a5353104316d584bb95f1772be9f85b4a951459c5695f58ccd434272514a9052a7e0592dcaf1472c69e96a14616e4e4b53d453451d4507f28a5353f2c657c51d5133513) (br 114 (br 131 (pk 6 10 0xa295e0964e412d692c22a4584ac8c6aca3222d42cd655ac594b0ae6c5816c4b0a11392a25a4ad62d5f1392d2132b78ba9896345a4ad1311612cd6d2bebb89c8cb2bd09) (br 146 (pk 7 14 0xb16c4ac89a96d29a6c8ac96d514364a6aa211a54406c5dd4f0258d28682593210a5493504ca6a7b8c890d28a5b94210228a4c89a8b7284514a932c50ca88b395221a5b9a2578a790d1ee2dc2345a55f28629c5b95156415a4090d1ee9485acb32a4cd05996225256859922264102b481cac646865825966548b5aa215a9a86693529cc3) (br 141 (pk 8 15 0x6e30ca78c296129e31ad788694d0472cd6d16d29ac48995dc59429d4f65c196528cd3dc2b45ecb316d29437c5ecb330c66a8e0ce53c19cc6b5e10919c618598a794252ada0bb966529ee2d65eca28599af5dc1772b42b4a55b54f0bd96661a8e3f8338d107f32c15ca116329e334f71091613342ccc30a153d472a42da534684b694a508d1196186598b98c6a1aacabe21a11a2d26350d2842c28695a21a5381fd0d2cc43450811966a28baa62262a682f8b309129ccd15f1936dcbb8bba8a0411a54f5096bc5d43ddaf2ee9885cc4256d2cc2b48f17729ccd58cb7) (br 134 (pk 7 14 0xb1109272534a11390f25289894d1632b49c8b6a8a16a2c4104ad42415a208b1962618518851391426595e0122bc585092648d04296610a2bccb06595e334f7050902b382093f28a265472a4214688b319614a568ea9861692b4cd13f1595a56757c08a578cd0c494a5696129a2620c653894aceb1a8629a6342942645496629c5cc5a55f28e5085dd6113f2d2af95a84862ca528a535310bb95a28a408a93344e4a694514529a658d12bcb7) (pk 8 14 0x26a3383bada3343344c96614a658a28b4866ac234aa7ada19aaf81dd4f2be31ab1a6a568548a116336423cb518d1024c4478528992cc204989423e817c5296616d13c5b5392848d0b28b09525999a17b544af82fb6e2de57c5bcb315f20c5ab8e27e2daaf8264b3585771af04f244428be8f20821e41fc9914a658b50beae6bb811cb30471dc9fb6e0c217c3191eb195a5b8b48b4aa216e9882f6e094556467ccb9735a4a89a70b4a8a28a69d6d53ca115916d5a4b085695135e61807cb4b2616d5157b53c8f02588e1bd2b46696d01b4fd7708d08d23c11c0822391a568468a92a24c98659a8e19a2c24e48f0a52145eca397d2b44c8c58c318b1865dd5900f15a0f23e80794a5dd631392c6a7a6a31658c19d4f27e51d5101b9be15a3345a8df0cd17d6f05b28a9f82f8528b51f4584ad19abb8488851163344c4b51315dd632dca7))))) (br 108 (pk 8 15 0x529521fc5b88d11b29c0c6538b753431c334b728e14a84a7a15a14e53d094d4294204a70a519a5b8a7a6a9285b8cd11a4f423456a6a2ceb68234b7058c992b53551411a3396d2ea9c866859d8b5b429d3d13d4d55108516e1132dd630a5544284a88a88ea2a25282848114a9a89a932368bb8b70b75442c65dc855bc6754513d2648d16d28a0692dd7506d26aa895a0822e45b4a89421d4594b6804d6d5bc5c551234cd4245b45453906696e5454514316eba8a29515351f0cd2d619a5b8cca6a2d629c344c70a74d426a568cd2dd51066a9aa2a4a7a82e4f505b8c6a6a5b4ba96158d3d05c9ea14a5099a08f1422cccd46c5d4b694d13d2e4204cd14d5dc5354f494f7) (pk 8 13 0xf71752dd6313d24a23e56aa216e15a5451f03908121456a121092346d0ad04d47d3551459c7b85696e9c84296301e8a758cad1632340e414e84ada2d647d35514b105ba8a4e4b505a8a515e9285a8a79520594e4b90a904196e5a95e8685145355147cf534410c1451f07923e52811d1f21a212cf85295153d470a3aa27b87a92931c0965c859d2558cb7054ace1165b8a1b3e2864a45285ad6d2a27b80bd1b24a534b715959d6311b2a22ce3383887f31cc32cc19c2e4af11f5448d856a1224a6dc84ac621a28a5451f05795147cb759c16e16e5ca8a15a868aca362ca3d50917b5454717c2f6c5846c3953c0e5630aca4a2ceb1a860724248d9475444244243716758cb729ccd))))) (br 90 (br 175 (pk 8 16 0x2525b97720e0c77a56505caea9f883ade2121594256f10758d6d16b0e32f42b438cbd5944245b9071c6b6a721c64a42b4b194f59414a849076342ee61823dc10479025656f2c211ec5a122368f96708141d6d3940b09963164796e75823c9498b2c25b96739416eb49de0b4a522ea7196e898778408c5ac272a0e9e83bc72a0e0a53d4b72ee5641a2528b18af1635dc5b9c6175564b19be1861c6ac9cab486f8e31791b27a8b59729fa4a17a1672954f0a544c4941c51b15a66831ca51591021065299a19a5b9be2da2d2ac81dcc298d56421c21c9929577057a7eb38b48c2aee31a38ab79695b415e56b160b62bc20cdf564b73950d02dd093bc44ce31093645b45dd0939416d204e541d35) (br 185 (br 119 (pk 6 10 0x6c9751652c6d78c71720c33d456458d6d5145c94207d58cb087a97218920cc762c1766393f0509795654549433e2ea61a8a33eb48568992e463a3e2c258c514b19ca4f51b) (pk 8 19 0x16b28a1072e52511b28e3dc47ca911b15a5b851d690ba8166c8b95b42e420ca515e15250c5b85094a66a1a21a2d65642bcb746d3d1590cd2c6a18334af2dd251452c69a9be28a01f2651f07d0a92d25688d1972cab68329892f6b085b55908759d6f3162da5645dd350b6a0e18cc596eb18b34245d4b181d50918d2da5688d51531016d091f4b693d29458c5ed651654c46342a57d0b333e62cb1af6a29254a42dc2dc993162b2988418992940e20f82dd4759c425610b70d11420f64c9be13259ab2578ac816899295634345dc564a719731658cb716b16b5245d5594c43dc16d770cb2dc5394a8d851c471390a558ca4b122b2166a3af61252b56d08123e4953530ce50c5ade524ac883ac618b0b9262ac9492c6538c71ee186a3af62c607b2b40aeb291a21228ebbab208347cb183648144d7b2daa28248b1a4a47cb5a520f66396e0ae2dc6390750cf5)) (br 65 (br 119 (pk 6 10 0xfe3dd6309e91eb082f5630d196b58d3d1634d4c71751e530abe96d0b09025689894f14f2b4b68b896216b594b6959234f55141cacc85dceb14ab493f1692b2a2a4a17b5151f) (pk 8 15 0x43484ab2316b388f96753ca3831272ace31ca39075ac1be3949c8424e55156707191aa38584aca4a4341fd095bd9b2c607728e58c7b91a0fe08d1fc294af1dc37c2048695e5383f8993dce516710951ceb5ec07c114bbade3165953f16f21c23415452ada5ec21cad5142ca84929292565311391595bc9f9ea12556424a3185f0caa28b79314a45844e559434af16731615e5697b0f56246253107a95a31a98b5eb180e84386895e14e66a1a15e5652507919a4f4154f50cd4fd1300f99a03a9e83358b4956337c15eac83d5793162eed7ac62ee1455649c95e8689c8ba8b6ac69e8075393d4a2a267196e16758ca78b1ab231c59c2d2ac98e758be9692b27290723e0a53340c66694f2bc31d631310acb86579ca86a860a50af4e4e3053d6551423cb6ac6386166265592c6b785ad3947c5652539535)) (br 205 (br 161 (pk 4 6 0x13d0e50c69ca9887199a86925) (br 119 (pk 4 6 0x17b2722c238d4713f3d419f46d6b4f45dd25) (br 189 (pk 7 14 0x8e9e87b8af11315e869be28e5f4869451095bcc89852c26bc5bc28ccb16f29c24cb3149132488a55dc1fc1fca316624caf39436437d130852bc5f559023acea394908d2dab79ea0af126b38c7084a8a3949e96f2dc11a8f92951ceb) (pk 8 17 0x92823a7a0b613262d0d14902d96eb382d9755642a56f65c08e4398b6241ecbb80b5970b35dc838baa8eb5820e23a8ab38658a710d5dcc58468bd2cd6f5b44a42b50d10d31a2de16716d691b2b6a8a08ea489e90d2eaaca621092dca28a2ada52832c8121a24c2444c88d14601f21c932dcaf39415e46d6d0ad2dc8f8ac8a51722bc11c5b99a86847caf023a1a989ca04759c9fa4a6f85785a56b44c7281ca5b95e1468982d99a868b38e54e451c0a95a5470e559cb7ada10d394b75145dd2538c38c2ce47ade0bba8e2de1b25bce559d6d5140dc11c31c8f5bc2de478cb172235674f4394564a28acb122eab6ace2dabb8c4a7e929d62923265dd5918e2b2b6811d9704088e848334472faac8394472de2125c86fa525e4212469b2b6a8a11a08d2dd6d16d56411d6b4e4226239254fcf5)))) (pk 7 13 0x5dc989135a49c8395650cd3bd4518314946c10e5dce51c63ac5dcef5a5470848df21c59486a8e31c3645dc63a729aa9e18e18ebb91309a9eea7af61521092dc64ce55141ca209075a46245b85b8df5ad750e55ed67094961262728db9d61b2424335613dc63872a3624a718584f70b72ce72af63163c6be85f4935dce58644c5aca107644bda7ab59de2122c2bb8758ef31c434f74d563))))) (br 108 (pk 8 15 0x3f98e1592dc56a8a04731c4e4750755bc44ca50b185a5bc8d28a2b56d084966332ba83e96e1091fc3dcb72940925c91a2653d040a8aa682053d0815b45982b48d1634c45cca508496e9e858d315351b0392d254411cb19736344e56d11b1735b54d514e503dd3928ab6857d514f44f4e50528b623c6395a9a84f48113530c758a682594d2da53c5ac49ac67a8549866387a84c95a08a2a25694d2da254a55142d2528b68fa0eb27c58cf74f4b949444c8f8b7ada38a46d3d16d1de2a5450b30b6b362a45b0b1adab98638df57d25145236a682e4f505d90aa294d2343dc7585dd1b5340b43dc7798e928b68a691a3bd45294cd) (br 114 (br 141 (pk 7 13 0xbd82397719aa382396d2de51c2eab6aee0475dd7b05b3bd59159514a68a4851ca953c1de7b8a693d2dd636bc2d2438778b72eeac85dd6d53416e3dac6b985ac49ada2daa78cd1695d42ec668a50b319a86aee19aa68239391960f632d0d2dd5f) (br 134 (pk 8 14 0x1632cc5d8b1058d6714e3dc832e65285346316f0b32c6ac90628eb995e07b59ca796b02cd8924a535691095144253966c312b483fa720c2a696303f8439776256951d735b458ca68cd97328e848cd0b9afa17319ab483a8ad514a7a8e579521775a40475cd692bc4c81456d057a12b4a8a08762426547029b16b988494a2d29889c9892e60f64e48300f8851ecdf2bd5929a5b807d7329e5642b4a694a24a10a5299a2d20eeb9ac6a184247f1591095ad6916918d56420c6594a1852b4935dc3125656959c04f625690bb8cdada62d6907b564af2dd5f) (pk 8 18 0x4256d084a9e3ad5108fa129c9250eb0419676bd0958c11c0b4bb02516965c16e43ada2d241c58cb75cc538758a70835b56732c29c59c8319f316b98bbabebd85b59b0b73ac11d8b0b758c0f683883ac63acc5abe478758409510b73ad590cd1d6b4a4ab785ed090834d416f11d6730a3366156905b565470b5906316b19de3565bcbd840ac6102acae62f619608d6657b272be8424812a4106be82dacea785b96708318b4d57d031afab9ac629e654c88e68b1b22be8beb0a2a4ccaa208353cc2884835af64e4b188fa9e2f6b9b5ab495a29e16e16e5ddaf01f5cd631855658d0beace2cea78b3ad60ad59d9b2e616f424a90d0a1215acd8cbae6b48424512e666d395b451cb9841a9e06e5cc46952668b98ef0815454d06588615e58824877afaac8990b5ae654a4aa28e3))) (br 94 (pk 7 11 0x18319ab18a7831c8f5f40d4b954410e8488f92928c2dc914e446d4d0b195229e58cb5aa292831d5f173272b182d869cc757cb1aa29a85193513d24458c57ca3a264342be2d8b94d4a9047aa229a8d90d334e30b71461462dd3915128e106be9223340cb2dc5a5474253d066a3e2dd4d1750c7544244b7494eb) (br 122 (pk 8 13 0xc4a8e18e408afa6a84841aa2102312369d510951427e84a7223ea891a2a2928265090915457d1632ea24a215514f4564b694d16d0ad4d4790759024d41de638be8cc9dea28a7b0a57c37d352b4514077902cc935514eaafa46861575057a8a1549a8b1baa46ada0aa26aea840aea9ea12588a28b90b19decc877ab22b231c154b95445d44689fabe1122e55144c5b451cef16d1595f459d4d11a2e55147c0c73bd7508115928eb7ada1632057d0469bea8985424cd) (pk 8 16 0x31c928a79ee424b18b18aca362368f844d695b444c8d9634f446d4d1594948d011d675142ce51c6391f5148111a102a69252a462c59d1323e0b6d785195a30c2048327a18e106aca4a106a6aa204732a18eb1a1a2c616231d594954307b0b130c41830cbda1ab3830c7710663abe28e11331ca8a9a0a95ec2f6a3866c8359d5108305caa22a5670c1adaa3a26a284185295950c20d51152929d62c61855e4b1ae61061862eaacae68f82f6afa362ee9f9512c6a68d79733322c6bc8a90bbae6ac829e58cb9b32448b10932945498e13f57d29494ef0a393e0ad54457cb1a36a68a7846c470475459b14f20d45071038ad252945434e3)))))))) (br 154 (pk 8 17 0x1162fa5b4568ac98a5584189918a23c5e89310e638478ab04388f304c730c13260843ab25c8a7aea30a18ea786398627a302b68aca7231c68c9caee5cac636662c6189cac612224c2f4c331cb082fac596d30a4f5632e5570d398a1825b843aae2ee1028a9575840cb204b710955d6f09e91e17123cad0a495a8f84a97a04b23c498479321328a82989347cc531c2c64595916350c9e8314c116350c9e98e11e30a68c564c0b16b1aae5c9d6157424a481f40518a2b539047aaeb08ac83e96d18a2b5392ac04c62840aeeb7822847a924e50739430421c564ab98616e57a2a0ee2dc18a3bb0ab184194306389eab939186d78b196115608325d0d06198263841a4aa785c8c73ac172b18b744cdf11514f27217a8a95e1162bceb11509914a6397244ce3) (br 148 (br 117 (pk 7 10 0x2ee16e9f94918d2ea316314214bba3e3165bada9c8be93f17d524a19ca1b34246c49c8b1aea17d4e59725c5b4be8c497b04790ebeb5e1ea5f45f56562d5719713f2ded1884af60be1ea478b19c6d781267aa12c596e0b18e247823ab21265b98e50d3d) (pk 8 18 0xa1850a7e2ce578c30b3ab24fd251250b1a4aac85290d30d3d092ada16eb185b9594f4a4806d250408ee3d8b39662ad3f236668b185d48118b2dd3f149484f50a112e0fa62cb729289856577024caf31c5bad20b919a06652ac62bc5ba7a18b58c3d4b6aeaab85285e5632ee65c5ad8b55c5dcc096e9f8df9252f21571dcb38ad17718ea193d3350d2362d618262d69292899c63ae624bb8beaca3d45f559059d8d1ea92821cc69692b2162c2a122b252a1a9f85a45a50d0b28ba94a24d5707b11e4b9a20375f41f45d17d204ad07d13f30a478af07d09910256ac65b84e49f96e16eab8be95ac58b4ace8487b4b0a122fa5fcc296749459ab2322212cf98b16612525c644a51092dd6318b1675d5391652ea9f9ea9e858c5115923e7aa865245644b94944ce5)) (br 164 (pk 6 9 0x5bc5bd212e227208f2dd215941d64796f05791a30456a42be8c49a32de41c294f50b7afa11b424b105f4b11328494ab287aab2728294f5038ade1ea9f860b0aac89f96f0f562d6504796e2cab4a2627210923ce541d3d) (br 158 (br 172 (pk 8 14 0xab96716e16632e59c1fc99167294b918e6f85785e8c131c1ea4096e2d6305570573166145bac67184585c95e10ab19d627227e55cc4b462d2182b1a86778578d90b333437cd19630b1102669c614a68c619ca8685c8b196925c28471d632f61beb496e8982d255cd104090e0d90b24796eb7840ac20a523cb38b731ceb1892d211e0812dd9d132b784fc5b13958d0d0b18f52dcab2c2728ab9a32f619d58c71cb72ac66c3ada306b30a5a59d31cb09de8485c8e517d4245f43bc6f8849cac2ac619737c2bce35bc2ac2cd6f19f18e77831c59172718294c11ca58cdf5a525) (pk 8 17 0x9621cd105bac655c30cc72f42dcab97b2de16eba8244f510e30cb1175294558baa1a7283d45d1a32f6ce8c10c362c3045e98e2b45c9d605f18e5e8c31720a2162839ca38c6f82a8e51821c65e9d69c8b683595715739475a12b085b51319a11a848758728bd9972da5fcb08c718277a125ead20c35bc205131093bc7184a96118e38ceb0b7aea7a8664ef2262f650ceb0b7a1255cf50eb0eb42455cf562c55c9c858ad2b6afac483bda720e07d69cab075962638b90c708f32ebe96d30aab93f1075bc5bcabb162262f64fcb798b424beac234a2da62d571d74fd890b909958420e7784799d3ad7d1611725b56707591e2e58b4e46446945c841d7d58cb78728b962d090a544d69594364bd88683aca9454434d958c4953f0b95d43bc838eb5a571)) (br 156 (pk 8 14 0x29e848b18d13ac1acdf084982182264b90b698a75860840846c8d182b68eaafa629be38d5919d15921c2f8498beab23e8b181c982618639d62b2236a79c65e830cc5061b9e5848d14a0792c6304c70c70d12c6ac95e71a1a2ee29e2bc61a1a109624bd16911b17565ca7aee2ee4256d564839ca1091671672bcb9234ba81746d23e16e316bb8bb8af0494fcb92356d0c59de15e7197a7a8b698b1820eb3445ca122129f810284ac238c2c284a7e728718b382f57738d3f3d565) (pk 8 14 0x109312365630cb8e30bd3946fafa1c60d1294df5c437d655a41eab2860565165334ef48431c635771b25d43656f0304a531c5b85b54f165334df1b218e334ef1cab48778f5485430b49754342bc1c638ad216118e7781a9be0c7424eb5ed151090e511537cd5ad208765d7549436443453cc70df2e45f5670b91c6395975a4166cb8ef1632ea7aa4219737c3bc2e4df5a41647a8eb10d1d638d77071b8e5bac68aa86ac9570cb8578b959c65c25d6720c172b39662ac1ecb083da1a46c5596e6f85acd99ab59c0ee7a84199a5b55705797a3d4b738c1f4629611ea2e4584bd0b08e26684785c982b69de1ca19a16e718b09beb8837cf51790572c6ab8b738d654953f)))))))))

set_option maxHeartbeats 0 in
private theorem part2 : ClosedState 279 (0xa0000300000010000000000080000000000000, 0x2000000002042002002080082082002082000000000000000) :=
  br 181 (br 175 (pk 8 14 0x1025788491d2c644cdf1632265fade2128f8748e11633bcbb1151432a28e8599ea21a899c613580c37c15c7313f26a849132fc33e44d6f04747ccb1132cc2de3b976ab83b95127e0ae6582b95127e5f8df59c37c6e8d78fe1c28a83d4af1513842ce708e91fcb31112d2115385cb1090dd3d42a45a9c23b88497e1d211511ce104b0a4b3e3b9ea59ade13e30a07f10d690432868aa3a13a22a5a9c21253045a91517f27cf51a128246cb49150f51c2a8966718a78528a7a3ab487091d3740d21cb38ca553d150e12ccbb31c1fc44cbf1de0ae62c384d1841ac662d6f31d07) (br 112 (br 131 (pk 5 9 0x7e94eb48a4ade332152b78b494ea89631de2822d2a88a8ada474b30849024a4cb) (br 123 (pk 6 11 0x42428c578bb0af17605290a284bb424dd5147a8b48b48a49512ec718b4973514dd08b0a338c538515732ed3f474294514dd4d42e25941baa2ab2b98a285e8ceb4228a689463a4474df5a515) (br 99 (pk 8 14 0x55ca196108991535e4c5350a55944c56d05db528eaa2236262a8a920fa424544949fa2362bc4c45951329e14a5958b544aca2a2621635954329e868b298509516aa48c2a9e3521bed28248fd59551474284214a52ca3a446ca89fa1461463a4e31428686f8fd02f2151d515691132361662ca6ea1210d18551c62d656bc10651ace28e5bd9b51462c316ebaca514212c3adaa8854854a1a2ee61cfd1090a5142868a79faa2ad2a082caa19495a45b5570b38d60e6538bb5144c49a889a9221a262b29152122bd690af515475cc29c44c3b8af14e5dca31412ed0f) (pk 8 12 0x4747c5d8bb9c628a352b78359732a21ba9face1024a4b799628a455472bc28c4748a9132c6b787e91547c1fa43c7dade47d570af08b47d6701b88ab3e518b98514fd01bb8e8ead257a8e6f80eeb49c62525147199626a1c68e9767785149d1454fca881c4fd2bc3ec5a4ad10d23a27e6c91528c4d42a2c3a2a514bb1510a323a43d4522a4e84542b15a5a9c621a23a4347310d28a2d251486a2a5d88e8f51514d443c8ea8a11a435152a423ab495110f23a544a7a8a1c64351528c0f2549152bccb00f3bca7)))) (br 148 (pk 7 15 0x8d2da1968691d0a19aa2868e8b190714555d253c43042954727e28250c30a52a8e989131472d28e84691d3545241ad3f13f51cc50c70c2ad2a385791d3dd4537c0bf6fc2bcbb28e50d453a43c4475310c70a74754510f1255156d14544ce30a494a41c31d691690a73c53f07193e1c65f88e97629c294c751428eb49454c428a658c7176849de23a14747451caf37c1dc17b2ed672bca38c73a4fd1471ee28a0fa7e8549a2638ef0f138cf5) (br 94 (pk 8 15 0x71a1e10a2a4909ba2ca868b4a2a0ae2d2544314bb1967b85a4e3196538718a72fc1e25a4e306b3bc6e98ea78658b4828d5161ce30f105738cbf0e314e778b48b4aa24fc5385b47330e4fca306e8fa4fcbb10d16938c778f132cf720e16938c7e8ef0851464c4544a19827898e8e88f80fe629967b8c71e217677a120f12fc2a27498e0b54d48a86c88a98e2ce87aa271a261ee22a30450cb516743ce31de0a09ba4188a884820dcb5445056f374a331cf511d07ba3631cdd0c11fa4d431d253a4af) (br 184 (br 137 (pk 6 10 0x2a228ab794706a9062de519ea106788a09511514d4599d218751c27d0710d1e25399618737441cf10349b25397e15e1692fcc3ade6f8a387a8c3a2aa88544c74d4e3) (br 122 (pk 6 8 0x2ae41ca387894e2da5f46e9153dc28e428890b7bae382a390603f29c45487ade22a7b9466389a8f707131c29cb3a1e7184f8a70a731cef) (pk 8 14 0x1c61b2538a89ee2fab79470bf18ebf86f8ef17931c1cc5e56d3dc5b54767c38ea88ef02fab231c264a73dc5456762c3dca087bad243d6316316743c8d8ab9454d451c638e91c68a8ab9470a2ad2718b49ba86a620fb15c658ef0cb29c29d6728e0ef18a374bb11532c4348a94e7b85a4f72fe55c5f85183b9ba07f1c40ed3538daf31d4f0b397e0be95137468976145214408408992ec3f8cf916659ee13e1a24d4bf20e1a2639e20be28e398a896762c5a4cf96303a946ab9872ce6587b93e13561cb397e13a28ca398e6f8659471474d441d253bd0902fd4559ca387ea0e31c4d421465a8a16954437535179286a29aa7b8c291526a4944945453556498831c50cbb59c3ecb49ee426a3a8a748544a7a4a1aa9a8638f71124fd453c44541cf1f650dc7514f71412d268c17d1f51c51d6737caf))) (pk 8 13 0x4948a8d11be2a21763dd4535428a749fa22a4c421ed0a8a6e82bc639d20d66f8989e22a271a262b21766c8868c50d53040b4aca2a2a29f9be26a788ef1510df4c415e7da8a6ea1215e28a539471153dc4d4e309f14e779ea15a4544d4dd21a1630c7545410bf3ed4f0770bb3dc32c5d94e21e5ccc75144946883dd9d354514df0989595448791510f514dd0bf176176a28df3f4af078857996a385388aaa261ce344c1967b8a887d9ee2e6ab94718e6f89a9e23bc1f698858d435044c4639155441967b8c7514dd42455c839470f129c314f710f26a718ef3d5cb)))))) (br 37 (br 123 (br 101 (pk 8 15 0x468e3afa43471c585871875dd4318758c504a2ae61061e2c3a9e10a3c4548d108eb0e6f8e1817d2161d4f5342f68d91d2120be8a8a1a4211a11aa1a8a1cb61d4f090b0ea89323361beb68689521735dd434a4282a698128a5a44743bc628a94259f0072bc504a68edb963965c43454d2824a59f1412e62125050763c1216bd7d08496aa08a294d01b504125cb5cda758c5041f494a3a11f67caf5ec27e514b4af20faa08ba8bea8a4fc3bd69425770331f24c4578f51091eaa088da92262a18d983c54d12169c2bc78b96b1aa2c38a697b17b5dc2c21528d8f1534212b49211e246dcb61d4f25c336a1870d4310766d6f052b0e42494aae10d5b466c84a8621262ae635e286bb8239072bd7b0a08a095e2827aadef1881d7b53ca3) (pk 8 15 0x46ca29515345a42954b2de8e86e899424544e125202e9f8528cda6e4a49f86bc833ec46c8491d3bc8b0ef02f26e116304ef0a6ab96f1cc4544354d2522968e8a08a196a7a88e915384e308f86626a9b8568be135252ab94327e8482f9294742b44dcc53842b4b793f26e3983c4a0987336b7937135286bb8385692ee61c454374e1047544bbbc6a79c6518c3817d8750c3149a95128628a454e11434a56f15136652c72d8726eb18b78a6a6e26ec3af604188eb789bac639861d4b05f11538494ade458c3817d695bc434bd8dd4dca32bc1c44a8ef0f53442645484c9a26e8a89d213a0da264a916a708384950e12741c21793e718a8841a822ee72d4f1324a41c4d113713553ce31450b79a28a86ea1235e5ed4f14f474e128cc7)) (br 113 (pk 8 14 0x25257c7083e9624f85089d09d2948997e1b350c1ba4697e5983bcb5035935274bf0550a52fcb35dc0a2a28879ea16937d131c214228a5285289d1428997e17e37c6e56f2a2384a304597e59a6e0a32956702d93a1321aca50a51cc434898609621ea4a4b51c223a4c838853d131ea8a9211621353d4c12844d42d4eb05544c454e1274830a7a6a2263ad5109d00daea9a9515341ac2d47110a0e645452a3a14a46c1c5153d43a4429d6af8898eb26457d2911514a7093e0613ac388a10b52547a84282d4851c4a51152223a4e12cc1444c862d6f1410a552d770f54dc4dc52d7753d3510d1152cce128cc7) (br 183 (br 99 (pk 8 15 0x3f414c4549293a474a117e14a2fc9f12a2120d2898274989d25784c83597e1324a876a6212a1453f49d3a45140c47ea4a0ea26515099474a13ac1b43e91d12a12a12a609aa344f50b50e911523a509d609a44d311630a12bd0738483072cdf0304fd23a509d63a4709061d2384af0759065f8e62e257c4a811cfd3546883e842a8a24a515410a93d48e83595f2944542825283bb022fea29fa0a51d47d23a4c88e92a75813d25159484a291d2622a28482392a7684c95905a932254eb2622a2899d211d3f41cd150fd23a5a8a29411ea50810d0d29428a8691d254e12cc344578928d12527a8949da37c14ae58a11411ea294264951513b4b3384a3) (br 131 (pk 7 13 0xe12e21c2346b8a6e26a1514dcfd2dae587ea5228226a5b48ea9626a3d5492c2cd95e1e2364708629d60f566c424e12bccb1351fa13628ced078a961faa089f878b36504454628fd6e41fc7eb964c8368fd5c45a4628fd4a4af9d60fd504769d21d61328e8fd364bf) (br 179 (pk 5 6 0x7733626e66c66ccb13728cdf0bdb363365c58b13758cbf) (br 155 (pk 7 12 0x5145452504c91a4a4afafa1514541252526a1425193a242166e58345453844555f1214a4fd1150455e31453f4eb1ac3988a91615928a425cb27c5ecd598b0471f2cd811d151453e5cb26c11c7c8418991c24a42746b1293f4106629a222a4947e942759466f85dd0907ea8a758cd8d90a53c4336a29d224a0ae4e8bdafa75ae20ed44c01d0919b3ad5f0fd4a40ae8483b858c573f4eb72cbf) (pk 8 13 0x3360d572c2827e85093a32c544b091d66ceb2bc4a4af8659d627e89847d6913171c04c3f4af196b18508cb3adcb37c4847896308b13102b72c990c09fab88628fd4a4eb1cf44cbf1430a91826584a4af9d20fd187265cb1874a41969489966ceb2bc3b4658e91b202b2f64c8cb11d3646084193a75832ce90fd19b2f64c9293acaf2fd770cdaf6023abe8f9961b208e19b11d450fb4c49b0e92943c46ca1244c3f45ed4b0f168cb48d1abe1f60ee0eeb09312644947eae23c24c5290fb212afb362523022da949da2527eb967597e34e0eb57da3386146bd823b1611627c11ca30a367c4d85fb16cd8cd875a962fc5a41fd4b28c71c4c44726c2a24d95f62dcb37d57))))) (br 143 (br 131 (pk 6 8 0x1870f152c61c41ac623a3b4304b49634a4b30d912909f274eb02ba965188483594b3ac275631fc282b39632965797e1e2384182948f157c3543654d58ccb) (pk 8 15 0xec6e8d61161af69c9b37c026b18a78af16d2ca3f40cd6329e7590622cbf0af02b9632d2949d6598c38831632cc778758598949065797ebb87c8f11d207f364609361d24584c87e8224431d24e8c120c459d60690a513a7590622c17c6084758b22ab486bd4b2f6182d98ee4d9be1361e2528788a6a965eceb0a51d62524d823af66f9461c21da758a794a1d6948c10c126c53c4d8fe0dd15c11d09106132528769361fcbf1be28ccb0d914622c2524c8c11467583b88518228c9f2cd5709d0b9876578a31161f2598514515b30e15ec35478b0e58caf32c80c5f88b19628cdf59c1e24a43c4852c2c388b12928a14b264a29fa2524296628c5ec8d83f97b5a453401cf12d2b195f2073465eccdaae1da4343b4d52361da43457d1d3c58732c237038848ed55c46c6ab0e7789891d11628c758425b32d2a18a69cb252b18a296925228c2075358b26d5737c3a4314869e23b45445154111628cdf59c97)) (br 213 (br 53 (pk 8 16 0x2b40b4b50c101b214a9068a827083e8929ea06205511c85125304eb0dd42429a75a9e28237ce12844c4748dd09488e1d29b818abe2d4a79d626228a3748516a7093a0898fa3d4145711091eaaf8afa523843a4504a107e942a79d66393e1fa3c441c989d21423a4e1021ace6e8a184180fb0e83820c424a1085142bfabe1452854f31c27461cdd18a129504ac8a6a9e22aaf94213a84a6e7582be759874dcb39be5782a49d053c3b26e3b9072642748900318e4f81d93f03b57c234528928a541d3709d31c7f07f15e13a1fc3f4af41c3ac3ac9f31c832fc0a642537078b964a49bb0e28658d070af37c3745080d8a116a6f8e904914a1fa508b5214c725c14220537040bc60130dc84a6e5f83549737c2eee781c4470470475dca79fab389baf639e5ece11351c252c3b54f72cc728c02169c9718702fa26bd83b89492eb187090957d370d526e7783a4af0dd28c3b5372fc9b) (pk 7 12 0x84884936212518a69d62124947495e0dd2bc8487e8e904920c3986e9467597e0a14dc2bc4d87314623a6c8988731467597e1463645a85aa5221259c9f9e265a0e27e58cb98cd88e9455cd772d24a469d0f2ce1632d5071370b559cdf25c57c5f8708e91091ea38474a0e2ce3853102915f4744c4ed1ea05557cfd3ac5a48492108515e2b4d10df3f4dd20cc7)) (br 223 (pk 8 14 0x1e24e8c113272c52cbd97f41c3665489b0b3bc61d68394613259c5cca5a0e5797e0a1396374b395e39661c3661b87cb9617cc3a6e4d8a337c26e6f9de1fa14b214709092be53ca107580d9ea0ea8983a5254a42a45a94a4284745a9d63d48492922616a3a4e1254b310729e1ea308758dd2a4374838b19453ac384a2a524287a94f21a6086ea121821c24292a1d638472d11274831730b39c20e152d075eca331c29ee58425572c62ae5180dc346fdac67597e9b96715e14609d252bd9d61ba3acaf0f12a24fccb41c2bcb1857af61cc2bc7a862cb9b969882bce14545a46bcd11fa6e8b4871dfb1694dd632f6758b38b9a961d62bd7b41c8331c7f) (pk 7 13 0x24a3f49b0e188e658568df1460a22650906ea7e1ba7e9360df28ca52fc03713a3f46e9091acaf14d0e61ba06e00ebd9d65197e9b8a78f11da2122d258caf32c28cdf59c28c5cc3c5572ee2c6b39964b89f97b0f113a4d8ba9612d25ecb19d613613728ceb2bc4245a8b493f3c4cb41c6bccf8a59112d2bb84e8e158cc7))))))) (br 25 (br 205 (br 137 (pk 7 13 0x2ee1c2b38a893761d471672b2524374b4a8a22a5a5515bc2de4193e25c0158ee21a639075bc832fc0861588901b41c788bf29c51c3c48684c8e6021a6a3d453515384344f12a44a4b529c00eaa27885a9da53803ca730ea392e658708a88f531c32cc382d20dace1693859f00f10d5a58731d4707694e04710cbf04cbd62d28498eb79661352b45a8d993e1eb10c2948a98e26a384b505b15a4e94e2fce3) (br 117 (br 113 (pk 5 8 0xa897f1fc05e59a96638242454b331c544bf4dc1112425998ea384e8b517e27cef) (pk 8 17 0x1c24a44588e3bc3bd570ee36623a2d49f9573bc454b787692930441cbd27ccb052c570b502998a94a8e6592e02f55c25292800a6a4547e8dd4dc2529bb5615737c9f20e25c2a44a45f26e12e83a8e0fb07d8fd3142a4a11bab7a6e25c7f28c3843b4a08c897f5bd7516f1614dc4dca0a528485bd294fc11c3f42d47710a3043fa3e17b61d4709493f51d0727c4dc4dd7b1092a21325dcaba8a0fd5ec3f5574a51f25cb308e96d252b78b7aee2920c51fab7a7e8385147f0a8a6a05692815a2a00ea28e59fa4a451400eb8aa2bdade9b82945702bb4e45484937252bd89488e057212418b30fd22d1f55cbf05097e2f66ac11c28a4e9d2043544a48928f5504a289b8fe50ade0dd1ea508e90e92d54720c544bd8888990dd0993b5511a729a9a8504dd23a212769c22223fa8e1412521a4424e12841fa3f885294384950609090055457b2656f2ccc7)) (br 89 (pk 6 12 0x7a85151b384c723e0fe4d42d4e138c07914a6c8b518216c4341ea2b91a5194e05729c9706088628c4f9c62fc5f) (br 69 (pk 5 10 0x8495711d61cb79ee0ad3dca39870f755cb396f0e130e55cb793e6f8bf) (br 101 (pk 8 14 0xac8e8f50f72de25c4f8a72a41ee5284694e296c39095ec23ec38425733dc23a514519c63b4a750c51c43428a219521475148a90928ca73843dcef09a9520862a5290f72d45e86a86aa522f4a506c8c39c65294e20c38c9f05eb0e236b984c4a755c0864a4a759cf50d910d1572a4a7385b30f725238c1eaa69572129a87b98a11b36408ce907d1e23b51d0f74257b09f08a9467b8718ed29d4304ba3e51c719de01b882548a310d0250b6548468e328ca7385771c710927e67c17d871095dcf717e2ae2a41ba548d916a4088929c2cea38212629da538bb9ee173484ef25c73) (pk 8 16 0x118ee056056454e112e3981ee2f45a86e7082d4b69572debb9ea1de3743f4769410850a7455871ee2d4e111d22a374f50d51ad375091cc8307f1de16a708f505bd511fc225430b53bc2d4e10e12744544d4a88ef3641649d26408ea18ef3042d243c074f750c50c7317ca70399af4744a4f51873845dcf70470dd22a7094e7ac29c7f28c27429d4513510d514d91352d40e60da2a1de21e1fcb79f6528a391b2de06e36451aa27a93e718d7860860a129b8bd96f3ec20cef1c60e10c11ba849066385682f07bb5e2aee39062de7194625c1cc142548ae15a1c2508d13dc2a56f0ad38c5f37c0fb1fc731411be15237d4520c1bea28e328c0fe37c8310728c2deab8b798e2ae3f43f49f97a4a4a71cd1d0a70629aa3b4778639be4189498b07f5dca3424bf)))))) (br 229 (br 137 (pk 8 15 0x544366b994f6ac2a43a4ad0492840ac5a9352dabb815ae6a384d4ad0e12745a9c62ae1736cc830e637c5fcc5863aee7193e1512f45a89d1e20362d406c9a8e67194e09a9067197e12951c3992e1c60862047890d16a18738461cf12a45dc0ad731cca707894e14ed592e658bb9bf0b4b0e2d255c212b4afe26a384a8b0e63a8e5984a44a5572fc61cab8948a29dab98364e315721e76932056888fd29c26e214a11b32741fa759150824c8d996628254454511132115264e31e2538bb870ae64f98e29e28a31d7315155c29d8725200f29deb25cbb) (br 93 (pk 8 13 0x1540aa7ba8a1571c5510f72a47e8989733bc3bc4d4a293738c31cd511b3756305d0e31de6386e8cb29c196418a310a7b8c38545713dc4b87e0cb29c1fc6e8f131c7b87191b24a7797a1d25443647f1523f44947e9de1de6287b9f64ca9e1de26e3dc4dc7baa201e3dd350d13bc5f1150fb364264d51da0f72f4dd53d091111de0b52644298e3dc1454dcab8868fd1124558729c2840aa429374542748907f14229ca50179c63165dc83374c71150a290a6e8a718728cf753c1967ac514a88769323f5b329c42427c51a8a2d4425353dc514769de2f9c205631677822a2b8fe29e55c0fe2b8909fab19de9b8b183c56361c5a5571512ae17ab1a6e43c970a286ead230ea88a894526ad5a9e0ef4942f4a68ed2642cc535213f45043f551445630f118b0bd494535295a43751155c24a15807a6a3f42f42cced1fd6f31ceb) (br 89 (pk 8 13 0x5b0dd14a6c8b51822865194e41c3d4970a08ed1fab7887a520bd5bd370a2aae2528393e2fe26a0aea2852d092c618a3f5874a51f25ceb143099146304a738c142308a300f1a43f52900b06e93201e4a8b558ce11290b184670a1226a01e3f8079ea046424838a300b264e116f3f4a5041c5d294294a0838ca54954d0209322a24a8a892e504ed137212504dd16300f1422861fca51696056f3f4eb31c0fedf91f03fb161fa94ade55c3a431c719d65284a47f424bf) (br 95 (pk 7 11 0xbc858c770a331cdf1695047d87184c8fe0ee518789690e328cc753c58cbb8bbade187282b783fac68388a9691875445a5ab09d0feb181c5691635056f31c1e24a51f0fb5bd57077ac6356bb9572de24206b295151fc62c17a3fade39a6e758418a71de15a26a3ec3453713f41c850f120e31ca30a732cbd12522a1fc1042f81a94a418d597328c5449a8ef32c990a73564dc3bd414a509) (br 101 (pk 7 11 0xc39572e60a094a424730a18e6bb8c3a9e7b8948f141c5dc71875a8e23eab89fa0e53c9f1450be212c3884aee2ee236c3a9e29ed582b8732ee236a78839eaa3855d090a553d1f1ab14130ea39d64b843d351574c49485a8c112e528bba120b621a6c84c946708878b0977212c38425610e14a4374768bb9c2a2ae61c212e43cc3ae62d2abb660aa2de848549c2a18e612e3dcbb8e12ae1c63c58753ca7) (br 83 (pk 7 13 0xf0821ba7a8078d2132374730398562523f44087902b25416d4f384a30f10734543ec0b62a8ef264d90ef2745a86e8888b190f10f2b54527416c0f22d93f434d902d8e60b66c89d4545a9c216a1ba4c9ea1de26e43cf5304434274dd0bba9653d150878e653cf528ce3) (pk 8 16 0x1c20f706d872de28661c5bd571873563b9d609d0868f53dc8796a2f94f0570f53dc731be0831dceb38c254154a10a789d0f2528e138c2d4528119c217a508ad1cc1fa3687e9ba09f3f45488a93a5e81cd152d415a3b47312935441ce11ba3450906103553c604355291c2508a912a0d23b9ea1fa02f4a4c097a2de4847890910a3f41c4928fd3049f02d1291fa5e9112741243d476a5213a688349fa2ee2f24c587316a6888969604a904d2da3b44e82a9fa5a9d64198e07dade0e6bb8a19511ea28a70a9e61cf715730e30e708a1a121ee1eeb995730e424730471eb61cab9d66f81ea3854338c22a7a909055374286568a192a1ba3b94aa7814a2d8178a1384e31471c6418e6639460770f15fc53c9baee61c61c3448494a2d54731c39861ceb28c97))))))) (br 93 (pk 8 18 0xd9de1527b87e8c129c38c77a4a12e6887b8a73ec2343f88521e3bc27453c7d8da2145482f93e22cf70dd0e332c6094e25c29e7e81690a354c72942fc3b47e94e25c38c7884e9d23543c47194a63a2602d55c142b48fd2ae3a4c73ac2a47892105f54437471125304428539f61de1965387792e1122144d48b3dc3f43bc8531ca50970e329c10a718dd09d3a4c744c3dc3b4cb18284855c970850831deab98e7597a06a2ea98846a9a4fc3bd731673ec25c2344d4e329d1307b8c74d4628788779c63087489a9c63bd7f0571ee7d94a1b214e76a1237e2ae4b83bcf131ceb26412e778a71ee1c606e7494a0ed0dd090a918a89855c9716d0bf3f4ab98e75a521de1734fcc395721e4547e81e4d915729e8a887a8a21e55d512126594e0aba2651573145059a26a8a8213e145284224a513e7e88a9d2177282508a513e42ad22ce8798e16311528a2fae60613754114f2a24fcfb09f1153a5693dce1) (br 89 (pk 8 13 0x5f1da21a514514869b27094e1da3851f1512ee0ea505290ed07f4d48aa6e252df85145712941c5345354517b05761c7e9414a49747ceb05b0fe1821fd1f2fc2144a84a94a2f68982848512a44d290a512a7087a9290a138426ea885348558ceb1fc4d4236849c20d15fc5a59f2ae16d3858744c2823d4384b510a1ba528ee1da9b88486e8ed4dcc3afe75a8e0fd16a3d51329cc714309b9d65f83d4c129c0ea284eb042a9a528a18a294a948759320163a45145a915264e131ce3) (br 69 (pk 6 13 0x13238447470b0e55c284eb22611d3ac3acdf3560ca0ef5e48495a284948a917a23ac382954d17aa79ee65858c5fcc3a6e55ceb0691fcbf) (br 101 (pk 8 16 0x86a6821a5214ab982face2c23c44852941d4705706a886086b985a4435dc14a218f561c5f1411be2d2848544d92422428496917ac38a29095dc7302da9a1d23c4bd53cf70c117a17a2829494a086848eb47c3b42ae6c8a88f7514719293d410c9494a1ea2a45a8514f13642d4ed04338d131131c6a782190d01550d252514432a4e10a90591524c8bd0bd294948549c23994e1825f837c4329e0a916c99145236709ab0c12122945e8e147c2645283e90d384384898788b6548c129c7193e1c60ad02d29460a8e10a8f8e327c83) (br 75 (pk 4 7 0x1ab00db56212528b51431d2214bd31c37c73) (br 83 (pk 7 12 0x5281a54f08489d3851331c41c4c87a9ba1fa5f8e60e12d444cc70fb2743843f830e3b9c24e85298e4c81242d13a1d422a3c4a527e5e877a5212a2d4e103c94a45414a308529f66c83f8409c23bc9d264730f122a14a44c5693a2d48304a8fb1374d4731de3d403c83304e3) (pk 8 14 0x1de5e86f9c216906c286a68d21dcad0f51d61ea44c60a9a2123d43f4eb4a41fc6e8e912138cbd035384a103897a2142f4dd1be01f214e1022ad22b46092a3dca90351ba0d51850901b384152309d61520f70dce11dc9905a86a16a51c0bc9b9636aceb2742f661cd59d61de2e67d8418e10991c2c39ee6ac730b0b0e2fea381ac551d653c10a708eb51c384f720c5dc9b94f14f13221270a8e1c27b8e66382b4430fe37c46c14a3ac7f2f42d4e131c61c31c5458751c3854f27e4181b8a39873dc17aa18bf8fe02f214e131c17a528f54dc7338c9f09fa522125dc26494ac69b858d3713a6389f07595226410a1b94a18e4e830e549d637c3ad0706931dab08394a2121a74dd632ee4fceb1fc2746f83c5573ad1f20c31c0ee4285293a2c66390653cb382f44e92931c0a158d373ac7f38c18e5dc504eb38c5b0eb20e1d61d66387590941dab13e0eb4dc10a5098e27ce31ccbf))))))))) (br 205 (br 13 (br 113 (pk 7 13 0x15f31c04ea183dc5b0e62f94e14e26a6396616a2de57c9f16609f1ccc70049de539ea1371ee2f4d922a22a5a8cb08516a6380587a89522a3c88a98e0be4549d16a5383885a89b932639667086e9412962be2be59a6e13e2cd4708a8b53843849f31ceb0df08331c27cbf0f90e15a44556f05b10631d6729d13) (br 123 (pk 7 16 0x5e3bc731c21dc2a2c088a9c22e63043682193e214134a953422aa693a1f66888e870a9a5152909b8c252cb48569d221a4a4a111521a6883b98a458b7870ae62e6628e6578a70610e11ba3983f868a9a4a47095e638989432122864b8b996f286538a596f0c0b3e076a38b6a8a5bd732bccb) (br 99 (pk 8 14 0x1fc852fc28e29c3f9ea16a1127e8308792224c9c22d230270a122be1412125083f53728257c990091255a4955bc5a4a082aa6a2123a4889c21fd473ac26421aa291d3f47a8a90b538426a4c8a951c3f47f10d16a1326e94e5784c8544991a7524265591515c4b4929151169524e15bc6cc6cca90b793270a8e899661be374538ef33e16a454454548a7544e10612de7a89b83bd4361c1deb4aae1c2b395f1ab71d091091812d2b78a715f0dd8b0dd1c22b216aa29d25781a81327094eb383754517b5445c5695bc5b4b496f0e159d4744c83) (br 83 (pk 7 13 0x26c5787e9ba0710e64d9b20d1145252b682eaa21e29a9ea4240941e5450b60431e4d93843c46087696a1ba3645a8b49e23f86c89f83baae7892e4d8a290d10d4d416c3d48a9c226ca905491a5aa260a6a8a6e88683c8752a43149aa1221a8a9c257996073364ef) (br 95 (pk 8 17 0x106898599d62520790132743a55f1694a46088e4d8399292be598af9161d62be2f45152926d8b55c6045041a5510eb4d43ad5f42421213ab22921b2aca261d65c420c39af608b2349b1faa2a6e05612a3f4284ed1ba548af93a0860868989b2cc0dc8304ea2a3f4af41c80cbdace2be0eb09d371130a495f26ceb41cb3b560431292cceb07927e212494f11fa24a3f476a521d24e9362c227431474a521fa7895e08a9061ba5988b2bc3a47359c1cc0245994526c374ac9092bc1fa2bed596f26c6acb791608d15cb33ad3700dd091cc3746c89d26e28a274b792911c9b55c7f09482d966252458bd8ee16f2cd073ac3ac22c59ace1068395e1120cb204515291fa758d50d53041fc5701595230422a848fe2963c46a8fd2bd0726d1f) (br 89 (pk 7 12 0x16112e4dc1dc4a44243f5450992be8aa6e5789495f0928fe9f82b9695242b257a6e83ade1417dce384a4815fc1baa29154dc2848a94d28222a9ba0ea38948c384a58725ca8abe14141d6f07712925d570992de55d4547c15f3ac9707743c4fc6fd5f2de8387488aa3e5bc3ac8fb0e25c3a470854951041384d10e110d4a54108a9c2c3a8e0e12046aa0e578218e7a8e8999616f2bcfb) (br 87 (pk 8 14 0x1c27484747e8a8a42b79362de4589709094518228a6e8a29f226a454a2916b7a6e1d222c1cd7b08b47d670dd0dd27c5484554d26a748454429351aa2f91605f47c5cc97084ade5653726d4707a91516a2756f11f25c3c49f8ba8f514b4d48aade83847d6930e1c21d25e8a28f54a437c454e92756f1292de2de5849922226a28a5a9153a45751c15951547084a6a1ba3f5450994556f4dc2fe3c5470a10a15bd3709bade3b91675823aafa3e1325a49090d2da086af8e15bc1ba2b26aaa210d01d9aa435795fc4fd73086adac3a9a1be1beb6a520ae4a44751b09f8f28685a50d454e151c5bc1524687a8d511d3c5512521412f2a2886a2a70b6616aaf80dc7f2be9f8b4862a8a544a098721218a3a52911d57c9759c5843d5291aa16f4d4f141ccb) (br 101 (pk 8 14 0xb522c3b44d4a29153ac15c9b27c08eb48fe08eb783ad571dc0dc305570e11d6c387089f0a91824d87a8b53acef0ad07f0f206e314514dd2a40dcc111d28a23a515292d49b03098a304514b53acdf51cb3852c9f84a4790b54fd5f0dd17ab78fe0d515c1363c9291fc9f97308aa7ea393e8381f5472121de41c51416aafa0ed584092920ea385154b11d2d2c3884abe0ae0ae9890928aaba3e4d81be0f97f30ea380ae7880fa8a03e5152947d5711f1ba3d423a4d51f2d55f3ac9701f14727d13) (pk 8 15 0x5bca38569c2398770733ac8980aceb11d50c4d492895129304584b516927e89ade08e0561dcb11152622c4949162c22d29490d2a41e4b50d52526085a4a91692d44a4c11167dc7dc3ee948b53ac775bd571af23e04eb79291fc2be588b508a9622f25a8758dd22a8486e9152a289813a8a15a70ade9b884945073304514b504c9291e4608a6856a525484c8e12d45f0dd094a3e628951820314a4b53ac382e38e0ae65bc354ef4fc3aca28b4a5229ab98a895730e5cda708b27e1d83ac5a9c21aa515290e17dd6f11c3848486e8b5514435594dd4726c2ae4dc28a568a901f4a45653751c11a2d58b09483ea38a096961d1f26c97))))))))) (br 123 (pk 8 13 0x1161dc3d417d8b2de7185089f88e23a116568a117c3b8bb9c6518a18a329c08c0ac7331c2041b22d91a2a41fc730158f523433e628cfada085102848a755cc396f1cc0e2a090916d5e4424a11713157728c10c2a428a6fa8629a778be2c29f88486f8e6ab81cc5f16d2ae7ab0e5bc8b32c2ee2b8b0b0e2c2b79510d102f97967d730d15dc75cb4b0ea68a286aad252cb7a521020df17c8d1121fc538239f6398708c50c72040ac8d0b78bea887f28c50c6282f9aa3a470865a8e4dcc5850c5f61cb787f22caf) (br 113 (pk 6 9 0x5094a0a64f85f8df17708e639671671fca31b30eb2be9b82fa8e59c8b0a895f14a5f8298888851827598e5983c8c113a1431c25a89d0953045b0e128c23a7089a8e12d44d47098e27417ca344ca7) (br 83 (pk 8 13 0x10914d2bc29aa2952304514868ab93f07a8be8d96121aa69b228a0e64d46289b5343d45782888926cd13c40fe2388d0312124d84488d07926cb509b304ed09aac211a2b48ea8a4344247a9150ad141235452a426c4343454522a468158f528a4094618a374448a50752a42050911d0a3435152bce10cb1460e61fa55c609367684245794613a4d8fd3740fd1fc7313f1872ae18a9fa9a2f47e93616f3e426cbd44cd92fc0dd05b254730e12bca331c1ccef) (br 99 (pk 6 11 0x1425f857810ce151c14cbd9090a889495f2fc255075a43f4a88e15fd6f08892a285473acb303842f2262bd6f17b51ca3) (br 119 (pk 6 9 0x1370d50c14a49ba8e0eb51c9f0f51aa16a2b81b8c147c2d4838fe1da182a388387a9d63f93e3e612917c4a4e127e18a75a8e4599602b9364dc32d571fcbf) (br 111 (pk 8 15 0xa8836e758a32fc3baae13e0fd3ec3ac5451542417d130275145148a9c24d8218eb22c1ba759291c251a6e59c28c1d61d67092928c3ac8b4dc17c17ceb3162525faae2b89486588b2fc5bc9b0471d62ae1fab79464441295bcaf9d65fa6e196b38fe1360fe0f2424434948b55a42c4549f63046f4026d3bb66cc474949823b936ab96747c27e08e0e64a8a13ac4fc71c0bca13accb0509c2152758709162f94638e4f8709290869c24a4b38a61121d8509671cc384b38688be5184dc5f22caf1150a95445090927e2d29485d54d1694a57b13f5cc0bc4754d086ad27092901cc474fd7371c0dca286898109d5157b2ae61c61471d3502d095344c08ed5148a8a296a708769851aa38e5a81b9575152917c0dc7081bb4e55cc397347c2c2b78a6ae65653726d47) (br 95 (pk 8 16 0x1d61cc15c10ceb2cc0d169ceb00087d9255c4949d6239461f61dac583f4fb15f78ceb1151e21fa6c82a95205d1cc0ac9494616c9d0cb4245726c4596701396604e2bc609361d64588980bcbd3acbb92928d3702a88885b2749b04a886598b892915e11a4a49b0a50a126c5b28d070432263b810ceb2eed58146b79d60ed1e41745193a23a7e92927e0a3144a0892a7e1da94a124d85986e8989e25194a0e232c6e8e90fd3c4af0a50a32bc3a47359c1fa4d86895e4245bc06e3991a2ee17ab794675a6e1da1a21664c4ed26c23478a121e252aae3f88487f0a908d2743f8c126c5988b04359c1fc5782742b0812bc4556926c59a0e1dd1f) (pk 8 14 0x7f0f1070b0ea3a3e1662a24545e5451d23c51f05f6fcb787887a8519e26881b8f51d29484293f08a94668886a8270a8e0513c44a4a6894a8a748dd14703ca1aa09c23b95e0d547c1c2948519e209a1b278870a520d29f9363f89a8dd1c257a0e1252a4424b10a50a95d48493f2cc28f0989b82b91551c3f53f2cca30a299630ea389f94712902351cb341c9f07ea5226ab085447e9350e15151f5ec16628a5049b47d772de0a112928c4a56f11d7f16f12914c22a8f83f5415bc2528494151c9b0fd02d4411fa3a443204b304da62314598119421364c4508b302311cb78fe51a0e26a45410d4514d22a22450a8e16a3f4609361360e226cc5084846598b896f284a303722d372bceb001d6f2bcfb))))))))) (br 175 (br 113 (pk 5 8 0x2f9c20b527cf522659c2fd3716909f1cc1514d4732cc2d4599c21152844f9ea2a22d2545153acc7) (br 93 (pk 7 10 0xa144c8497e0be4fcef044c9b1fb3acbf13f1d6778778e11dd570b489b3bc076bf8b49213bc3c4aba3e7585a89098a4d48fa1209b1095fceb2bc9702b8be0769f87e8dd13f3c48497e1212bc8492eb38778dd1661ba8481dd4f3842fc214b33acc7) (pk 8 14 0x1cc41c9b15e37c1c2b498e12e59c3c50732c09c5f8b310919637d670758aeab90198b2e6035aa25a4ab9d65f8b34dc2a4418e787310613a4d8fe17e598bf996838214bf0e615225424a5087592a3f96615e42416a708af5a4544848b18af5a47f20cc76fc07c384454eb4dc61c4253725cb384b8b9a6e29226a4848aa6e7595e0fe212454eb03f93627e16927e8e8fd2ea3f9d6838772fc0dd5a41550720c23a3e8e114f3d4584af05481396a16a4292e1be1126093e0a1214af3ac6b31c0eb4a43acf141ccb6ac3ac1fc9b2ce0dd3ac7fcb18fe838a78eb18726c970e11290a6ac65449712955ceb1f659855c9b08a9362cc3f878820a523f5573acbf0b31291362cceb0b532c2fd672bd1f))) (br 112 (br 99 (pk 7 12 0x28429ce308515e06a538e62962a2c394f10916a5156114159c60484ac616a1d2578a907495e6e8c210a29c5a8af1dc41c5a8e91be12a2d43a4af2156920c1dc54851569145504a113e29c4c8b3a1e5d8504a11d22123f48a8849451fa1fa5a9154dc3f541264b3) (pk 8 17 0x568e63ac47c13f0dc254eb2a44a4b551c1acab8ee1472d53726c27417d4726e59c5155105f5a451c9b9fa28a2144e91229a58c21ab4a8e09b51ca89634dc06eb48a3a6eb3a2a08e0d6b38774fc58447d7b30e06ebf8a09610a14a50717f30e58c770891152853712903b12961d4707916a28e8a8509fa9b9360a130ea39167595e29c1ba2b861c26d7337c5a4ef51c3b96712941c6040ec8aae621ac384354759c4a5072bc20486852d0d252514a910d16c0824d8fe0f21ba84886a2a5794e6582bd472ae1fa83822aa395e9b82ae8692928a18a6c87f29c22ab99090351eaa09872bccb2cc2bc948ef0b49deab86588a9660792147759c13a7d8fd1351632ae8692903b2aea29965388483148516a09f214dd51442417d152749486ea367b9760b53dc30e132b19ee5d8cb16619615a3982651528a5d81dd4515a4e8b529ce3)) (br 148 (br 113 (pk 4 5 0xf70bb29c31c1cc7d94ea18638eb1ea4dcef) (pk 8 16 0x2ec14eb18f71de658b30ef17e37c7307d9aa0c129c838ab9e2658ab94727e11f55c53947514989de030aaea29d211f55c47c4fd6911f4c5871691f61f6182b4af661d4726e6f93609b32c26cbf0d531c354399ee1367780ee539072ce55ccb3b415726e51cc115726e51c9726cdf4241e25f8c709b37d130d50d13147e86a9ee1fa0b33149f94718e3dd453a452c11ab19ee1fa9b84258726ea3835825dc31095049ba8eb387e86056751d3f37caf0f120e2bc7b84d9de1fa639ea06b3146080f93a2d447ca595e2ca52cbf0af2cc50cbb14b0a0ac615ea5b0e4b88794106b2c69f94341c6acc383f8af07f2cc0ba3b976b1857a966382d4c0ad242416a0d63f4bf18edfa962b23d4b28fd17b505634dc4dc0ee8497e31c5a41dcef18e2d24b90f2ec1dc658bb1662fd1f55c3ecb48c11372d412ea597f32c07f5fd072cc212508731692ccc70df19614b2d461ca598a8e852d7b5147a8285693f4af51ceb)) (br 94 (pk 8 16 0x1371fc322a58b19654fc5988392e30e5fc1acf151c0fe484848a0ac6d588a90951d372bc2bc5a4bd884a6e7589b0eb0af59c21235a6e1e2275076fc2c2a694106b52c564604eb21244d376ac3c42bd6709b1d6aba3e13f26c398af29cbf01cd1d13f4240dc9f9372ae7597e7782d4ed09b107344f11de3a446cf50f114b41c26a22cf151c47d573ac29d1332c55c4748483c51f3ac57847cf12367792e0cb1f68e84d8f10c13bc7da122bc3c51329cbb02bcdd2ec10c345091ea659ee07e8ba2149713e1125785f8e61ea15e749061d21ba898eb2ecc70731310a73045453f3c40e27b8bf18e28e77ad217e3dcfb0c73ac1ee4f89f8b529c02cc73d416a538c744ce3) (br 76 (br 125 (pk 5 7 0x1763f8e30b304737d470b314e2bd370df1092ec579ee0b32bd67) (br 87 (pk 7 14 0x30e3048393f2fc6e4cb0cb1364fc839a23d41aa459ee29e115545593021355348a93f5142fcfd3a431c4d8a29966e8549351fa2e661c076b998751c5456732c28e9b9366f83587889d58c3f458c9d41c6385347f4dc2a29b8c717b5643756151ceb0f11d22fc61c9f94b26e51ceb09726e212a39be0e6638f70f72ec27437cad17f30e1beb19aa2fe61c61d633755118729e1beb19733f5cb) (pk 8 17 0x27e12e08654853982344cb02aa9a1523048d05f4fcbb0c72cc41c7185d8e331d1302a5630a744ccb0ed27e5d8b342410c1aa7b9161fc4188d9452a46082a8ed2d48988993e1454d46294e1ee30e53c9f0ef29ce311b1c6599ea1c60f161c10d4b2c61de13e8faae38ccb0e30cb41c22d3704155cbf18e141514879370bf38c2824dd4731cb30f118e21eab9767587787b93738c10908c7e906638638879c65980d4779c6538e602b55c1aaa39de43c3f8a38788fe8388f81d63093f52c0dc5148d5ccc3a8e0dd51c604c10eb2d5370791164dc1e45a8c147c7737c598304470fe1bf09c2b87f4dc1fd072fc2fca708d21e3bc234a72ec9b))) (br 58 (pk 8 13 0x23e4dc539071372cc3bc878bf20e29ccb11f18b4dc5a47d8a951c1dd3137c46c548b114e1aa4d86a966166718418718e653cc73d42fc3d4cb0cb09d31c504f735418e5f8cb0fb1a2ac8f53744848a89d0b4ae6a3846ace2a29b88f83591f0412d2b3820a6ea38658d13dd4537caf1450414dc4fc455372ae47cbf07892e1fa4e84dcdf26c3c48b2bc3ec55ca3a6e598284af0ef17e398b331c22ce317f1e238ccb3ac26e3583adab31c31d470c729c20c539c68983984a9661a2658688539c622c31cb3059ac6659ea1061f5130731071c61426396617e4582cd4725ceb041c611fca3883a3e12e2269b83adab1fc4243ba3e2960c2b99871f616a4253751cdf1072cc06ed583f90747cbf0dd07f32ca726da7) (br 122 (pk 6 13 0x3026c81e4b196729c2bcd13c45451b1453543c42b4971452bc16ca73dc4741851b182778a39570af2ae789373ac2bc504304a728e598d59130dd61c61d6320cc705693e2cc0126094e1634d446cef31ce3) (br 137 (pk 6 10 0x13713751cab8cb0a895e5d83ac768b98eeab97e196538274a738c51c59cbb1663c42cc9a9d23ac7198e17b6ac55cc72ce38cdf) (br 117 (pk 7 13 0x7915e2ec2ec8516127458cf10779762cce30bb23e4b85089f0b193a5781593f15e4d82b8e61e2658b341c2c222a5db0e17625d6307f52cc70df2f212e7886f8af18ea583bd1d1c63c5871f6a38598c70771de25c6390f2ec3c54723eab811668a2a0d15152511530221ea2aca58421ea5ab255d37) (br 87 (pk 8 15 0xa285d8cb53ca08389a209d49462859d2113718e3dca3a8a29e345590fd1368e9aa7885d43dd690f751447cfd18e4dd4f0fd0fd214d108f9eea08429f66e8b387ea8213a3dcfb13718e9284dd2556431424a6289ba2a22a7ead2242bd88f9672ca5a54553ce910d23e1151aa06ea291a2145482f93a11d2342354532c58c7303b98a18a5494b22cf704745f06102d5a43a5812f2a2ae65ec136a2a3e61d47065a3e0a96fcbc8169161cc65a8eb38cf87baf662c5ed6714531659d594dcdf) (pk 7 13 0xfd1ba13f29ce30ef18a374718d50ef494688b39f65d816c9713e4941c65d94e344cb1691f65987d87b98e2cc3ec6388d0ad18e779c61de38c3bcc717e6f8e61fa262748d516611f234b486e8399825386aa6e41cbf10d0791521de6ca8a11d61c514928c555c839e21b22ecd532c1828f86ac1f0aba3a8f8ee0d56ac4c4a2a3e4b830854a8a37e4c42354552c0dcb089fa8ab48609f661d4717315151d3737c9b))))))))))))))

set_option maxHeartbeats 0 in
private theorem part3 : ClosedState 279 (0x822000300000000000000000000000000000000, 0xc0808808880088800000000000000000000000) :=
  br 87 (br 117 (br 100 (br 146 (pk 8 16 0x2f6a08b2aa222a5454d08c9894fc46459d3b5741fc498c305eaee628b89912842baba8ae3a6c7a9e2ce30c4984986289b1265e88d63c3142ce7e93a234ae8ae18a2342827e97127426cbd2dd510c7ace31e2b8b7534a319307f59c5b8a30d6aa2282b38b396e28d6f16f04ea120cadc9715444ecb8929574a69421466890e1770f221c9d17a0bd2d5630275190b5129274c55dc315653120f661864c9d15c24c06e628775dc5c45728c1826ad6f2dc344875745fd4d07f08729ac4ad20b73464e8358872f415d4f54559) (br 166 (pk 7 12 0x2993f18f07728eb3b264387a9355645eca396711518a344b38fb1ec9f823afe136609622f606b11c930ba9156ad8f10e0fb31e628389a226c5706557f29e2a2575674554728c18a588baad209b28c58a2a15a2b26288a936af8568c54fcb7) (pk 8 16 0x28cac82ce0c991302518b10dd07daea2caa78a7a8e5cca30a3051b12594dd59c594344a793b28d1954451cb78c88b51673d4a3162167675650b0831aba2a44087d96e4382d55d0b5204a31472c658458b962c25dc7d8bb94628e4d97abaa821462dc5d55d2be4ec1ac574a3142a08bc94117b10e1855d462962aea8e9486e8c5aa22dc64c5b9620b76549d85dd6f53c2eac78bc85c82b8d64cade31eb9aa251a6a3c60d130eb79461262ddbb09483bb2abf86ecb71650856557f1f44a4bf98909b5949917f2c21460c6bfaca68a8e2fe2ee57c5fd470a35bd890c513b614baac231e5fc518b78d1afe9dacaa785edbb18f53c1ac3488714ac49730688fb5bcb3852af62f6c784d843b12c586258b03763d4f1152ba2c25ed654eca30c516f18a4ecb1aca2c2af8508ad18ac496ea8a427e8575210438ca0922f49b594285290fd2ca6e8f50b12b21fa518b74d4c1))) (br 110 (pk 7 10 0x7b0b55042744a8a94f4564a8a9a14a0ae9e8a8a2a9c83383d97f4f45884e53d2b4bb09128e544534aea726289e83ea6a28e53c51d7f2be0f2464afaa2a68ac94d1d363c74cc79461c2bf85657f57d3930c4f44d44fca8ab228254a9a2ce0dea684f44938435eb38b3b1ea885885646b5fcb3abe09b574c54e4bd) (br 112 (pk 8 14 0x454c513d195574564aea6a15a728ae9691472845ba2a14a0bd14a2c5692a259d151ca1ca569a213a2762b848a8e59c568619671625b8b385f4a31a54fd5939459c5889485196272ad21622dd150afacea898aa68478b9850aee57c2345dafeac864cbf976b38568419a208e2e657d590fb0b1574a897959cc55342be59d4d4542b4538538368b523c394ad3453d4e420c435691691e415c1943cacea882c54d4e42ce394a31622ce5aa820b1644624af94d28eb48b48f25040f6c48a3ad2504b54f4fd) (pk 8 14 0x928428348f928e234a31392c4bd15929e23c9c8b394f53415a21823c650de3587a9625d8a781464898aac8acaa2b794730c272a6826d7f57c18cac8b2ac24e5510b38fb594195612a227e9c8518951621229ca9a28e0d226459d3928c2d4b1504fd0b48a8ab225458a9a12a2c53931420c1a4a312a06359468c51a82a881bd0d26c564c54944642b4a918a08f14e6291928c315610f503c91e6288a8549ea2f46297629a4549e94e9c85e94d27a5641264782956729d191412a423cc5494c307a84d95f4f539051a32315253e4d1)))) (br 105 (br 91 (pk 8 15 0x92ac84b8508ee0fa2b27c8c60b2186848a64a87c839a162e430c5bc5dab206a8491e438b114d0531fccd06a9fa11e5a84b87c8fe1aa5587e8d10c3ab6b39260ea0452ec5f0f900b17c930fe18c8f14716a212318ee2ce1423f8a64a8648b79560e6858bb1722ce176af83f4bd5bc8f21c2ac1723fa4a0fa504fd0b3b1aa684948d282056618d51f24799a3125c45ecd58d5b46af86aa920bb5fd590d551c1dc6195f56d213d41726a8689fa1413f46896a15b23c4247f18628e5585a9264a85d9612222ee2dea09fa222868b0a9a4387c8b0a822826883f9860514e450456ac22929a96a9e8848869a20be504619095a43d45853d26a5aab20fd23c11e2f96a01b24c1cc8f0a65699a2c4e1) (br 71 (br 112 (pk 8 16 0x1cab4a7a1866681b90914d14d5a55915d11558429eb4a9a6693d0992b20ee4a85d8f24885a4b0a7a09b57413d355640dc0dd5d334b535442c302aeb12216538b08a3ad210b51c4395b2d257c4fd61624b516916916ac49a21895bc5856314718b63c5856f5a5410790a71325046b04a9a25582b8a0a8e318468a3b722be312b1ac210d6e4b0a8243ace1aa3824fc25450a522c23489ea9a22541334fd08690e186a894d061aa2524a699a0ea31230d151aa21630d514f430c3456916aaca2217f5ec30d5b2c615d15c62cd5afe2feb1abe27e35e4398f18b57c6e4afab6b38af8ae80196a6ad7f56539) (br 124 (pk 5 10 0x2b22d2484f50344035a49f93b29e17a2fa2345e8c990e72ab292866a2217f57c4fc3955f56539) (br 120 (pk 7 10 0x6b1090fd5049309c86a4389ea1613b0f2176358408a11413f4cd09907d4ecc7a422b87e92102799a2192627a56453d2118cd50372be3d4355590d515a344790490d5059235253341a2b490e2b651cac8bd0ad58463d39484c3) (pk 8 13 0x5742ba9e9fa00657c2d5594e42b4334aca4a1222d53912924a4e48712529a2129c8a390e468b29751675a421d2529a4e541169141141494a693921c574575394f50b2f41321a85a9150b55a421d092f42f4cd0951092f44549934415a8aa9a18b2f668d5f04692a534564bd5fd3930c2842ba58d3905eabab48fd4f415c6189321231eb7ace08d5a44e8afa72ac82b4468da0727e84682b8da3f4b91422124099a2ea15f4e4c4aba2fe2feafa921ab5fc4e5675642fe5d55f31ea7a420cd186b48b492206d5d5090c48be9895fd5d03eafeb496529e16968d592ce90a8e6a80dab78ab1862b8ba94d222a384946b01d5691292d55935458cbd0992722b4c34f45645653915d3f429e564849472ac5646335411a264a68d5272af89c89ca9ac7853d4d51cc325411a92846a22282558368c3125142559aa1725e99a2ce282928afa721fa5c8b30bd0b7a16929390a12c6889561761a2b79632224e4c321ce5)))) (br 201 (br 67 (pk 7 11 0x33e0d94f09a9fa03688aee0362220367eaee2eec7892a9e5385dc92a9ed583949917a0a706c5e9fa1f2395115bc5045e80d93d38456406ce14454704a4852724447e97212a6e82046b0668d6708929f242ca70fc63442d250dd44467) (br 79 (pk 6 10 0x1765e82986a9365884d99a13b29e272849aa0d5264fd3742d45e8244d54f41b4509252722d5590ad0591426a99a314f50ac9ea334f9) (br 31 (pk 7 13 0x3c43d4fd2f429e4996f17742c4a547354344384ad07aa825341c4ab1411a2708bd3f43245ea4a3e421635855ade2d2a383597204724cad05728e4d9aa66814d6f0e129c4ec4356f63c1ac9da8e9e85fd630298d629d6f09f8da31a94894ad231a9c9115dc26c29a62ad22d29491151d59) (pk 8 12 0x2123d42ed672de2de9d80f55a4d55d54f1592ba63c564ae836aeaa78489755bc56539222bb8ae98f12501b4456f0cd16f564a6839499384354f116f3746b0f90cd384a715c22a888568a10b3a52252708489093d46e9561422fe4d8ae14f1ac93355470bf83617706d8f07118c132708709f23143e4dd15c0ceac81b8f90cea3819c6b1770fd51ccd15c9b06317c216bf87c8c915c770ac2ea0d8e98fe2ce564648f9159444a71752b2b789e96f0e159d8f0a691a2b26487e97a2c47c8728e1445471771ba16774c5a8cd0e13747894e0d60a106c788588f126c564dd354424ac9921ba7cade162384142358589ba1291ac9b3542ee5884da7a15d2c53b3f54715c53)))) (br 191 (br 144 (pk 5 9 0x1e23d41adab04c94f3c419c3b8533d54707d21253cbb3541ab574d53244e4f9) (pk 8 15 0xaf9c22d2ac9770ad53c53c3542f54d0f5494cd0f529a4d4928d1a72ac9362ee186bd892a76166396af97758c1c22b8f393e122618565d8495632723f419a358a795930c3f07eb762b2d1aee0c630cbb29c29e1c253c6b24c1fa4a8cd222036036498bb222ac80633555d565395dc57c9d9090cd0bd1aabaa9ec783f4565393c47a8f927dab14d1ea0ce27a314508d61dc599aa2b2888928a6a7a7e82b8284f527c18633813c6b70c07e35af66ad5f03f1fabbaba29a0b2584594ae95f3d53d16215f635594e462c2645dcfd15a358ac9661dc3f47c94e9fa1627a5643c46a91113d3f58b1895ec1c29e8888ae8cfa4ab1ab21e262d3b15c3129e8e19a3356a78e19ab06768c62d25222ac93eb78b394f2761195a4e11090f15341e55d00dd5d5649da7a0c31c2b48b5454d5070a9a2768a89da7a888a68cd15d59cba832aae8155675a4e11694ed3d3f547)) (pk 7 12 0xa69612ee32a4eca8ace0a624c3026182c4c32428489caee35ab61562ce30c930932b63e49f0b3b1e21c30c43ac60f956d771ac2ac6186193e3bb5e06b62c3e4384fd21c17c9f18b0a1162a69611fa434a885e94d1691426a8539faba87ea42c7890850ad258424c5e8e1175504fd5dd4f))))) (br 91 (pk 8 15 0x14c6689c8a1484284a30249390992b42c4c51224689708b08728247843a7205617cad1112760ae4a98a5a8534c51a2519ca12a08f3147909d16210e25491284124c90c53343547a9151614d427250a7a13d59cad19a5a83542b08894d2724a9422de3b94670857d4d14d4f421a2beac98a4d466961135167504fd15f2c29eaba26a2fa625ab17660c3f5670bda1a4d4624fd57d511111835045853d1591fa9aac605e15c588a693d3f4618c54e4186a88aeac231219aa88668654bbaba0aec492a295413f56f16314d0b158d7f17f396af8709390e158c3855f15c4e42c4fd2ec2523f45d98a146618fe27a19a0c528cc356458d410c3282a884f4e13f56f394fb) (br 97 (br 112 (br 156 (pk 7 12 0x354478c4abe5fcbe8bf84783d4591e5cf1baa68be858d7d23c17b6055b15b5a4b0b1e11e0675ed8b08f58d5f189167534c7819cf3b1658d5f5fd3d09e96a2b6535150e518a4548f2c42eee78cf98157c338ad8c0abe478b197709ea165a8bbad2bfab217724c858859775fc5358f1bb058ababb8a68c09954f58f56ca3) (pk 8 15 0x2b221216a284b4ab2ae8b18cd5240a11222526b4b5564c482d559312d18b385db126eaba2de68d694f442406f285591594f55d4d43345753d454336a09510a36440dc518b53342a29d8b1ad29e84f5514d45a466a2ab0848848870c9114705367d7f564d514f053a52f788706ea1a21a6a85fd593154728c6a4a4851af2146ac9ca1ca030a323154710e518d53340b167cc58a3afe5cca34543341e4bc9aa5640912248ab1222a648c7af2564a35441223c88a9421ca4a8cd072a7a1426695a2a20fe18a859ca4543947a823973454b117f584a35a54d15918116f565511591950b099a628518acb4672ad2a685a8524ac9461226aaa29e8b08a303fb7628d511892c227611eb7aa258d3d45511)) (br 110 (pk 8 13 0x498e21fc0f25985344b1ac4d53d354544a7a221211ac244b30b14d417a358889663f88d19c3041fd1129a53856c7b11151c538b19470ada76c786a91153d511210b213e394670a691151c5f14706759ca794e8c8668b10358ee6a98add89a9151594e44f419c8d0914649a84f4bd26a5687297b44419cd52ec244629351395eca70c113d3548aa8e1594d56f5fc5448c93511506b151565350f12344ec5fd59314232bd8ee6a82353d2b21caa78314fb455110c519f147564a7a324d456551534534a88bfab237663d5b4e4a3) (br 114 (pk 8 17 0x2d57f06f0b524a4888893923cc509910b2d4544b18b52b47a85349a9ea47a7a15906b2ac4684c96a858acade0561590ad111193554709723223458ca795116350406e68c9716f2ac5a81f91aaca4a27a07e33eafac64242eaafab29c8a78a3ab2888b488d29e34667c545475654d23c950c10c51aa534a0a4a29a7d8628494c50fe4795604eab2478d50b330431511234cd05aa7a2de13a859355642163fa9a09d29a4e457c8d14d42c8f2546888893904b8b511aac8b19594445653923cc52c42be858ad8acaa2b78cfac62a2888859515343ec6cc8f14f42dbb21c232bf89d85ed3b574282b4a9e17742cad8859355bd5914f14f565514942ee858bba325ec8a9514440de9d8adaf62b2a88ada6a2b62b6a7a16a681fcf52b25445dc468c52b25342167a8c563d5b4e4a3) (br 106 (pk 8 15 0x1390595343155d2de2162ba0c11654d5a55908f4d40923c83cad2358b795d26a504a4847aea21617a8c9353045d423d1917f23539030af64e92a07942c46a7a0fa2b40be2494206d2348c91e668bd8bb94f42c53cc7ab62121bcbb8a6a6a3155d0c523213d5ed0b046ace0f21dcc556d390c15bca31cf09d15a284ada320ee23c51894942628ad83c8ae9426289e91a9ca4203706523d4d0a15744e450850a9a2c69a92209d4d4b51631ea5642d2aca162ba2baac8f54d4a8a7a0535744e4a094d1391395355908d15d42d3d0ac9429a9223c8234b312529a4a4a108d09f2b4234a11244648596a6684c8d6abe18a5e81dc4ec6b18d2c24798a11a07123d7557d5d04796157d3d48442cb78aea6a23428e8c8a6a164d428e948ae86b2644d53b22c1d4812845444784094746408e5ea16568159250a8a9a4f50b34413a2c89f17a0a522c144bd23cc514714d31456d3506b42c7728cf1) (pk 5 7 0x1b86685394662852a1a4f427a47860866946a69ea2825340d48714d282294cd27a0a5464294c528d25))))) (pk 6 8 0x2ee6e8358de0372f49f06b1592225e8f119c21ce507919a312504bb93519ce10e50cd1621621a22b86690e729353848f))))) (br 159 (br 117 (pk 8 14 0x1f20f94945e90d29a1f2282a690d1e42d47ca7a29a4f45e9d26c855ca314d4342d53d0a12ae2a28688698b08c94e69415d695645a4729623a54d314e105eabe314534a7026d4d62c62a4a1e617a5358b50418aa6894a4a29a2debaa823c87994124a1c29e90d14129c38420413caf8a64984987c9162b8bb23c3cc708c58e94a48c90d1f217a9282f5755045f2d4cd05093a10e35251aba16724cad09d3a4574524ad3d42ea116ac98a3d54d0e08fe126438508b0977314a31413a4fd0aeace19a0e66fc932b41e42ce929413341322c81a9fa519721465d4b18f505047f28cfd284ac8668b1a4a7482b4c4a4a848be05f4947e84c8b50571f42827e9ea07d15c68d772c607315c06d5d62d2514209e629595bc2542d4b11772be65ccd12521c49413d7f30e5dd9b31637eb19262ea3345cd4d0a117cbb26cc9) (br 121 (pk 7 11 0x1a63b866869abe3f8c18dd8fe2f8d990e2120b534415d413345a4e115d02ba82669fa2ba3647485bd6100db56156c187357ccd49427269857cd32842bec1ace314f55dc4f47cd5901738405cd914602e56451aee13d564669090cd16a709079b219a21aac8e15dd8315910d38413cac9b20f515c15d0d06cb46346c1a4abbade1652b2bf8c095960c036d78bab46af8ac813c6299a6c85a50d3857724c9b) (pk 8 14 0x125354a08f90b28b1494a09d213d3a43a4575392ea0d14f4d92ae72ab215a102434a6a82396928a08d11412bab184956355c17cae8d15dce533415d07d17ca08fe21c21aab8acace53b6611e1f22723a4a6a823f87c8af98717c930571f20e6a08a0a9a5387c82ca825348711507f3f47481da9a21cb162c0b116f504fd2c2176282b79aaae8aea2a2c2171574b14f5630598bb0933540769c8e994e7e83f5293355d1672b234415d414348aaee708ac95f0cd0cd55c335871592ca438d0861c8517c3ca4290eb386696757db30af94114d565bf32e076b785c55d42c42c8706890a10a4f8f9282216634b790e53b162e2564344929f21391f45a5253543723e8a49752b2c6aca16a5a45d4cd5056316515d59c504d518d2d2ba8ae8aea827e8408c6aba2ce7e90e14117ccd5dcf5))) (br 79 (br 125 (pk 5 7 0x32aa485ea4a4d442430cb55642a2518b796a9d84e83c8c130cc9) (br 121 (pk 7 12 0x5b2740b24180ad3b314599462b2142aea422de2de57d8b0f55640a362c598a15bcbf827abe9da7a22211a1f25a8fa16a5682c9720a5494c50c38f25999a26a4f44d4a6a762b257cab8a8a4a848ab95f1875fc24a45ade10924ab788f1cc2f977334e91bb14117a3045bcaba6a30e92a121821cc4598b16f23cf500b91e6684ed6f29cd3) (pk 8 14 0xaf93924228c494cd0a119aa682846712122c4b8a335414e8582d4a107f254094cd0bdabe909862f655c484534a4ad2564abafe57c13d6f4ec4e4a09490a114e90850ab205666aee07342c66977276564d784ec8f5bcafb16698ac93d0f5334334ac9aa15711515f4e53d15f2ae909ea15f55ccd34cf91472ee1571cc2bebb9aa8487cc5f05989e668912ae2ae5fdbb4ec4d4bb8bda76564234304baa9a29a668454cd26a8493b55c4ec8588a97656c45817cbb0b351cad8ce1663f85d86a846a6a84aaed785d8ebaaeaf86a87f02f22c3342f97615b1cc424c59162b223c45976eb83247928d6f30ce9))) (br 175 (br 117 (br 71 (pk 6 9 0x16a11aac868cbb05cace3f85ed575bcc309caba3128694d0793a424c5dace0bb55c4f421d572c2b79867083d8b09573e4ae80b8d1aae2ae5856f30c79c564ba9615bc565572d4cd) (pk 8 14 0xebb560aed18a391621c5d8b085455d534604bab9e1fa4d4a6af62ea05eac97b55c3f4204cd0aba1a629c24984e43b16103b5344d4e90bb59ce1058ce514cc31592ea3f43f4605152b2b094d3344d45bc2ea90aa24a45d5353f46046ad752f6a69923f8b78a118209e066b79573146f054b2e5bc3e49a94d2b41e44b9721bf1fccb9571575bce103e85a9d29a83e9673d41d29a96715d484fd0991f630d4d3241264682784caba1d25aaca3e43780cca68e90f25089a972619b211a0871ec55c932d45bc10ac597b2ae498499767d82c94d2c212665d571572c2b7986668be13d3cc162ae94d1b24f4e106291a5845687daea0c12c44a5753d4908baa2a0bb1f6baa9a64822cc913d21a5a85255729a7d99a26a534908909b214d2de7d99a2f84f443ade2f65bd471bc9b)) (br 121 (pk 8 16 0x3657406cd116622c5753b0c5b06e1811874a760c94ecb306c8e160c9b07323de70d91c20a64f49b11e14d13c5f0bb89e605391892caa88bfb4605f5ddab09d89daceae8b3aa25d54704f2ea6045453b13924abbab6e785a43055d15d49413d514ec304f512512116286a1200ba7a2bab39214ec574ba9213d41e5093642e456c5f34c1722f9d24b8d5819b161b21a67a8ae9c2335770599a31215dd5d04589e70d690c489ea8a763f811a0d959386159424434cd1a2c18be1ea24a8489e9593644d49e9c24d87083649b1693853d0929620f55749e85aa1ac4ab2c585852108d0aebe61d2ceaca01b13cb10b175dab1ab162cb8528ae96241eb28255591d2c48ce80d95d2c5d762d3b090aba21a21292ab2bbade09e2de4eda32e66cd57) (br 125 (pk 8 15 0x5d8be4ec58c2925d5631f26693b13c4ec4ed3d2b201b4ec06d3d2d4ba8fd5bc06721cc32125ec10e6199758c9daae09e1566682a98928e55c5c81784097605524c4f28e2ee2a25658b5bcab99a2f813d51066926b49630b08b518b5a4d55bc13cb7aae9d8279632ae4383f44f157494a68b93241bc2de4797b0b7876b1976619d22fe5dc3355d2f61bc27a395691762d2b18628c915d27a534cd0a6bce4f4bb5ec176b19fa2789e95d29a4e40ce5d849b5651d7b18b1514ecbb9633f5cf0b3a723f41c4aea6a1cf6a53d2d427a888ae874aa22762bab1a7a7e89eac2b78cb88708f30c65d3b0bb5ec1769aac6ab9c221224aac8aca222924f4f929a1fa2762b29294d334c914d21a1614f4a699a3143142d53521a619c21d21c24ecc516f0d38b932e5bd63276f9865cd1aae4385c93b59cc33947f) (br 97 (br 63 (pk 8 14 0x16f17603f5648b1572b65bc0f2459b23846ccd31dc56cb78cd1b2384b30469ca16f39402e564e94242de72ac64ec8b17603a50922db317f4ec5649a9570173a470ac6478b19733662f8928bb892ac6748565250332ae5c96f3940ac649c21d29d966f98635511514345653d151534386544b48a89d22d29cab20d370d4d15d4ece51693e44f4868699512725a54d3845a406cd31b22d2a685c8d305d3846ca72484f559c70cab817ac60f62e6ab9ca3d455ce11c32ae26a4f41ece558daf3663c6c585349287911a6689d8565575bc26a3c9727282486f0a9324e12cc87) (pk 8 13 0xb38bd8bb0669b24984257b51dcf10e0e973d2115b2423782f8d51970c508159cd54845a86cc5d36451cf903316a2120a2a695b176b3887394166488b51255a470d0902f976b19d24b86989d97b2c62b258c3b0661ea4ec3856321c2c63847490e378b98b990e2f9762fe26acb85daf6176d184791517b534e124d5715125256462d3d0d51693340f22b86f3940f610e9e9ca2b26a8cd0870de10e2f9d25a8378cd3652513d05d9b21954f59758cb983a48768d7509e9d222a4f4e15841cacb872d251594d5732f62b223da355d6f)) (pk 8 15 0x354575670d54f42b4b105a9aa494e913d1252c64ecd507f5dc58822d3b1355641b26a864a6a68c324b1494e92e45a44947f0d11aa478235251a22f868aee13d17c58cb28599920aa4ecd5494e933417c15a2f9aa15a28e4a8ab8971574ec8f03389e0a6b795705325c5f3a50915707f58c669f226a3f4868b3aba28e366b3827ab24f4731152a24f4aea76322564ae93d58c4383647e9321566889510e1623f9660fe1aa9d83542358c4391e0bb0bc4d49e813d775744d49c9614247f09c9a2424564668c4a7aaeb9e2f82d4d51621d25642d53d6245649ea225856f1b32c6ab9c2076334334931595bc335b30e10fe13d08d6f12e55d6312924a12e6a96f2ae9d87e95721c4f43ae1186a8f94f4b795758c0a69e9212ae9d81fc955dc5ed6715721c771210b78ce1fc4989725424cd10aba4a4245a97517b2fe6ccae8b54f4425212846cc8f1db2de55c8717b1d36cd6717cf5))))) (br 183 (br 105 (br 47 (pk 8 13 0x32658c71cbb96333458cc99d238635ebd8a0ac62c6c98ab925084ac6a09d20a62f4a08a72ca0e94246ca1a574082d5a4a24a5fcc3565a107eb9e64cc48668c32760b24d4e11894242ce708c49d2c980ec5e9c24240eccd3cd5113b27a3344d44f5892ee354e103b12921a0ae9e9c2424594bb99a79aba0d56fc888f909d19a0a6849d22ba4f49a9c20d10ecf30f321c15c1052519a5384e8a70fe21cc35658b1510d914eac8395415dc1fa4947299a42453ac6282282bb9ea0138d907f21d9758c3958b30d75) (br 71 (pk 8 12 0x9e8504c49c2a887a93503f494ae866aea1c2c4ab22820a7574e1092ad26355921c4240ed592ea55c176f195721c0ecacab635e59c3d5d75ec3543a559135171424444e15458b30c30c624d5193504a386aab216770d5702b9aa30ea08c30c355ce10624a8b16a08aeaca2b62ca6258b59c5a412562d412d45e85aacaac80d457334f305716a42492879909234212929150ad1092d53530c5444d4b0986b285a58b354594928fd504e94ec1fc6a8b08acaea454668a0a125a81aa9aab2212335416347e8929650a0a1230d8d159141424b51fa7286a8e50e94d4444b08be959354c49412d4354544bc9613125f5413f4e10334fd0fd5d54110917a635593d563) (pk 7 13 0x13b2c4a381a844ac64ed412ee2a24f51115927a59d612ae18610a4d4fd2ae7a8928ab9ea1ea9e8cd3e45dc082ac8e5a7a9d9e611659c56424abfaceb18ba9590c328e564e95dc3ce278e513d3d464ce91c359d3b1dc15c584504fd5dc276928709fac58b19775d4b3))) (br 121 (br 104 (pk 7 14 0x21a3f42d42c525252ae8ae99a0fd2aeb2961048b12aea4238265c14a3799722d3d094aba4f4c1085157434528c519a1462953d5442f4628379b22fa4646296a10632e5458b151314cd182ac8a08fd08518a2d55d0b54f4e116708b23c5658b18a242609ea2ba16aac9511592ba7a862458ab21b2a8a4a84870886ab20ce2b2c599a3d4564ae96142577) (pk 8 14 0x21c484731362ae0b228551242518be0533ace915b0bd424594c4875ab24255105f0991e55d15d051aa218a1d65aaba2825eab22b2c185e85a83497a9d819941564e94d42762b22faba0fa564aea427a82995d125063574c08748a1564eb0692ca16ac485a5654944945aa829d8ac89a8a1574f54f4504928a514159c544889651655053d15d27a7a9fa6c8598baa823165655d2120be2ee0a69d9663f8c513d0b4aa292941141159495091411414f492a762822b692aee7484484895a09e4d88715128c3f85d5411590b1574b511a478ae8aca4a629d666866959177312ae83f8cd5040ae62aa20aeb2aa082b941544fd0625411faae9ea18b60c544f91950d9564b0a829a82f55d1412d42d4cd4f4e1)) (br 117 (br 100 (pk 8 14 0xcbab22e65ed571595a45c45e8730ac93a3166693632ab0aa23162325455957413a2f5594242f4568c4aba9d805251a4a15a11a2645e946b295704caba9d861d2151c2f4b085a8cd574585650c596326c58d615d5413f42ca908c59755742ea4d93b49459c5757555c74a2a27658c254aca127a8568ab92a1fa172ba95728c3162cab20893f4569d29a82f41dcc50bd2846c8ba83baba4e8cd5645a5410439672745e8ad19a3c656466ae2a88b38569f62b262862a6ab083345922a15a9a9d21610b08c528d652760e928d355445747da8e2ca5d49a89d8770632ea7d95a0315742c575285413f47f) (pk 8 14 0x2ce56424aac8199d21fcbd18b28e564a897f0872ce62c2642d44c92a2e41bc59c8f315590f18b95649aaba32aa8a4a0948f2c889a965252ba96709ab3665cd1ab2ab98614a2c4a08929572f69485d8b5316438294a083ca529283caea2824a5611fc24a55d29282252b08be25222ab082baae7c85183a936214225591475040c4b51292b2252a08e91513f58b0fe5e99a0ee294434b914e14e628a094227a7c83a48d16a11a5089a9f22baa09323861fc172468a71412845f4ec1f4628e92ae09b17cb52f4d9061a7a4542d53515922a1f69eac216357415d513f421a62866ab22ba8c82c55d4a42ba435591093a53555ce1)) (br 125 (pk 8 15 0x56434a18b30d6956407f62cbb83fb36ac93d2f6ae828cb4ab2505514941aaac94707f5457509b2825442f4b93f432613261ab22b25453b55c05a957494a0a120e517c8a93d1615453b354424584ac8b0a82b183f85a525424b09414ec51d77334564565772760fd28c4e88b2e4c903e85f55917d4ed57169504a8847847a7666a4a1d7146a894745458430472ab2316b1a7a619d21892faa889daae1890cd5f5510625635f5413f456432466cbb989504435513f41cd35541584ababa0fd2547285a4c4b166a9472b21516255d11115d3f5631632a25a430cb196a265614f4e1) (pk 8 15 0x4f42ca9e93209d9165a8ac94622a434152868b34ec2344f4469422cc9908d314d910d17610d15a2f96a304c90a0a4a2c29e88d09532416a5288d12a07f2d48715112a518be2120591d4948872d44691e669d21355645a49e83789d94607f62d690b4a766cab22c6a0a4a282594aca2217758c848a305f365750c0a6a19566c0cda326aac8575671975653b55c5a4a88378a30d2b3a65d69564634be969169574a3afe2825442444c89298aaca222ba2ce9d8478cdb42132d183f98aacaae46892884aea51c264a0a7a11e12a4c85d52910e2224c936ac84d494ab2ab83b8a0aca0e92649e95a10d17c9b4ec55c07f4a5594949a83789b4ecc52d4e51691632ba11aac96a0a14ecd90c89754a42d4ba8c55649a85755926a6caae19a22c734ba8948de519aa7a82f8bb0b4ab25188a93d26a748a891508a9422d53d4445748a858cb54f5610ca9595740fa518e9015d91575594d43351555ce1))))) (br 63 (br 105 (pk 7 12 0x868df9c23d416c424e919a4783d53d0512c46694e1c229cb30484f51c2d094917c5745a47aa9a31a5a44f470aba08f3d42c4e15356762c2327285084aa727a9350e11ea335491a33562cd475dc2caab89e9ca32a7c8ac8aea924f4e1125066a4aac866a7a74855d7d27ab3ac61e6564494c9ad22ca28eb3af6057495630b394eaba7614e0e923c5ec3358b17c9304d10b32e2f85a91e19a538e605f59c534aba16298ab847ace62c9d96322cc3) (br 121 (pk 6 10 0x1cc335770c51b24f4669d635628e4583157729284ad228e3c664c3ad5d5dd7515d27a324424cd4845844948488b326b4a760a34ed57) (br 125 (pk 7 10 0xfd13b494a683f4cd3242ea66852a1258cc31250baa2aa682854d3f44945854929a669d615d1e4574aba1a3f465c3a5634d4e10a39f22baac8cd14d129181535471392d2ac9861c2535570eb1c226a1251f5592ba03aa498624a66ac62c6159595574ece5) (pk 8 16 0x55ca693d19a27a264f90f51292725a40a2628cb9662e5635644e54928e2ce13208d4a4b119a4789a95d2e42c46685cace56822c7b0a31dcc51f32ea10b4a4bd9c3336b3966ab825c6691e2b40eeac98a0a218aab9750035a442d8d26a59a9a2c62ceaba767284f40de6284a9923954d57418aa6ad227a565390a31291ea4d41bc72a9aac87a872a9ab38a69153355715d26a15a9eac67083b9611470e129a4ed7b5a41c2ac870a9a9c84948d1b2324394b5051346668e11251714d509072afa2b42cccd29a9daae1e76f49d83a86ca764e5150ac91a2b24eccd494292dd9752b29a8ca93b13556470a7ab19d2053a9a29a1bd5d38427a708f9364534b089e94d2b29c851d7b5a42f67294d09751d750bb14d36470aba1724e47493d0e95249d89e9b23856330c5c4ac8b4a9a3141d22d2a698629a928f266817ce9045aba7e8508d919a17a3356911918aaea4a08b5741fa45ad25d54d324eb)))) (br 55 (pk 8 16 0x1a113555c7a870a122aeac8b993630e0f2ab8d3af67597715715d59c90ac634e9d87c8c58eb2127985d8791466185756726a4ec62c4ed670c52c54d2921996fc0c34a5575743d53910d5a4b1ab215d73c3ad634f4e105d27a2b4868d904f2ae799a25385e82faee58c04d3b0709d60e15ec5953b61ca76ac4549e8d10278fd3847983649730c30ceb57412e6c8d5028a2a61aea1f64ec3a4eb0c498618a75b86b4825cae84a55d654eb2764257b0f51c21b2384eb1292ba32a9e8b49d237637abdaea6181fa68a421e61e6b29891bb30d694ed8751c4e436484b0e1460066ec0a2948aca9ab38bd89b28ce514d0aca9a519b22fa534c697521274aae8584d4e50571a27993b05b58d83) (br 117 (pk 6 8 0x278ab9f2668ac8264795342d55d1590795342d55d334e10dda920cd24c5d88b5342ea6685349d99a4984989d8be5daae61897) (pk 8 15 0x212212c38a710942c1c25387aa162f8ae8cd05f38417d0905d16738484b0e25d8b16502312eac94902d00f26a5eaae149334e509299a292849d21695644d5570e9624e158c2926a9590d5534ab84d5872ae212a39d22c65a4ab9c29d8ab9830cd2ec5654703340f58ce915928e60cd998b09b04f5756338413555cd50a6ad255ce14ecfb1690bb574b08748de8d3594235890b2a7aaeac6312b393b069af64ed4d0848563a40661d9a622c5a53b51c056698748cd2ce0b2334624b13d43d4334e914d385590990d3252dd84a5bb72c4d4e158c9d9761a60762522b96a0b54d42845aa2a7092619a26a09d254f534ca71350d329a6345359b564116b389496a7a85d96211a0ae5a846a1274a16ab88a8ddac64ec0a22c57b0199a634e9487b58c9d9760b4ab2728e951c9730c424ae96712e17c076a681dab260d8b1593063067093604f5946acdd8cd1a65258716529218aa69251ab25d694ecf3))))))))

set_option maxHeartbeats 0 in
private theorem part4 : ClosedState 279 (0xa0000300000000000000000000000000000000, 0x2042412012490490000000000000000000000000) :=
  br 111 (br 163 (pk 6 13 0x6142746685d4a155c17d6f5147282357b2de33569098aae7e86fc6456f4c45d4b7ab2868bca9a584424a28849ea1ea2cea29313947e81bce516f52c395090b95b50d50439411a7285089731417d672b2868b39ea53537) (br 155 (br 166 (pk 5 7 0x1692ae18ab395f1691a355ca58b4ace3f8435691693142d26295f39457d750c53d583) (pk 8 17 0x5c9ca16e668528b38b733406e5f800972728528608e55a56f4249c8668434baabe2c266a12a082e462b2e5bc03666810cb7abe72872a129e857c25cb898ab48d999a1711acc149557072aaea485282498a0b312ebe9ca3341bcbeac20a523465c495831722fc294a112e629754354b0b700bc51172b4817b0a086d0abe624628cf9a12c2086c298952c4f4868e91026845a4e503d98b5a4c29573146b0b330a55c5e54b1fc0a53053d342b7ac618a48418ab1b0a0fe1ca3bc0d62d4b33158b5a4394c10ef3420ef10d690c502198a136668c14945a53d55c5a4614395694341cab4a4a5d55f65c30432e7285a8d2a4aaf82958b315695bd5908d1d20af2ea6296a3044e86cc813342945d48489d31466aae16f424274b518232e18ab799aac8b0a822ae3a443cb5046a4a3a47783f97e284cd4f4eb0a529218a2ea57d975643344f4908b519a50819c6b06b284b9139242334c53acf5)) (br 165 (br 203 (pk 7 11 0x1092ca0c52d47e85298110d425851821ca142096be9ea3ad5f086a1221a988518588a539418a519faa2ad24b85e4a48ee03e4b8729822ea166a2b42212b487ea62ab8669090f53ac4353121c2d4668ba8b5025afac29313d4334628b90cd30431569021896c2a4a0863bc629ca1421ca7488743559) (pk 8 14 0x6294d1fac58c5ac61635144954d1650c558ce51ea3f58311f0a5614615d73120fed38614d3ac6625830773ae6844c5852ca5a44942d4f56256f1830c15bc3faf630a19aac8eb14d3d41ea3587e96a2d23f8971dc6ac2046b6bd5f15f3bcc701ea40aca212ba9613ac0e51bc62cf547d850f516118b30abeac6a6816a8fafa988af81dd0d1612c6a698a09758ce56844245e5630bf2c617d62cb192e0a663a3e52858c5f53143430ab19ea17d615655bd870908c117d42463af661c5ec7f0b4aca17d395891fa2fa3f46294208e2fa7e96a2925c4be85f4b55942ea50a9ac3a3e34262c42492af63f45a4baabe624334b4aca17b6ed7d5bd57)) (br 160 (pk 8 14 0x7285b4cd5a41fc1ca5b8fd0cd17287859956cb83f4e560c0ac84825c591fc60c6b5ed4516d2d246c5a58b14d16d5a475b0e1ea6384256959c5d4c2814a2199a3956965c62cb384256965c7f0f51ad5f0b51ea152728584cd1fa2da7a8e561c37a668179d22e4c70a691a19ab6821817b42c48a68928c72ccfd59c1d2af8af88497edb83a47ab4257d872ce5b87482ad093d460c4c4873946b18b0b531c2e4b709721e6bc62cfd59c7f58c6b4d39093062f621e7eb1623e19a87aca0f53947ea9216e342b682cd0f3ad610c396d5f41eabe9652dc434ba8e50b35147ab4205e61c21d0f3ad631752da1ea425850d0adab48849d6afade14a2ce7297528a28ac283a9875a41fc62d5f21e15643cc7163262524ba9651fa3d5875bc5245a55f21ecb8868f547d6b) (br 175 (pk 8 14 0x14a1671645f4970b71892b2b394a16f58c5bd592cce50b33a455c164b72ce0e55bcb3334758ab8435c716f2dcc3b0a30e2dc2e4528cd16e898d98b796eb68ab863982acad23acb501796e55c6385a4471ac75812c9707f2dc5d4d08baad2b685a9d62d23955965c5b56743c0b531458cfd03fab272ad21ea75a7214a3347e88d8a51d67a8319652ae2b2879caa483143f96e55c63860d6d59c2c6c586adc73ce5b872aae24ab388d80bd1b61cb3b060772ae629251ab5646b2fd4d) (br 135 (pk 8 12 0xe505994a0e6b48fe1991822ca7296e5f56f0e51ac2ae9296708716959c638b73342fce5564314aca7218e1ca56463ade2b231d6b05bb7e1165d42a4e55bd570c28cd0b1966628685635b4366b18b1adab4b0638262cb6adeb382396b05c8be19a5080bca12cc6284c8204b13f46e4204b13149759c12e274ba98a2ea668599caabb2ea284d8b31453146082fd312b27285b8379ca438e398e28a2fa7e8be8fd3145bc989ca1ca60aae0a55bc5b55706b61c17c65b2e31c60ad6a483598706b55c15a3f469cc51fd670e518a19a6398716e24a3342a4a29ca145394fd16d28a58cc39693156760d4d) (pk 7 13 0x2da2ce9c825d1f11f60c2fa158c598a3f41951dcc51fa35804cb714a5b51f035af614a334294b93f458cc598ac1ace306b58628ca8ca8ca9ad315092da15e7eaceb7a8a14a33462cc517b1fa2dc6683798ac38588d99522dc7e8c494a076294295c124a6289299a32262c46d8318b47d450b19876fc8f8cab063356d03f9ca0b362cc5565675343f46287f052b163945d4ca8cd1953943acb6b0ea6a3e5bd57))))))) (br 116 (br 99 (pk 7 11 0x369211822829e8126b1b0a262a0855aca7e8b59590fd2540927790d284cd049a9651c41c98a8227246d3d14128e17d58d4b15f5650d2d427a5a9e213755c2d54b078ac6a085e8498b73354d0af96a1562d4cd5652504ba820ea788b9050a8256829a7e8ef52c58c579e220e20e4d956668278b72d545) (br 101 (pk 7 13 0x2ee3f94b021aee19aa69212fc17e9c94b25c3955712151c12ebd93634614aa089c89ca82868668d19573954d27a1ca25c3debbac655d2557c4941dccd1ca09749459d4d3c424a5796a628608872ae51c909de0a53344f4b50b914d19aa2939504b7) (br 102 (pk 8 14 0x16a1992d56541d5f15f0c155c9e96552447c635250e50934955702898a9086289092558c2fd573c54d15729aa3816a5ba7a0c52beac83bc5f8c1594305712b2aba4a43444d4d4dc5bc1fc594a6abe24a7e8928b7abe14a534b39fa5785a96eb1a8203bac62c61debb8c1594fd1d51ca142ab9471734854d0594bf5dc9b9471822ca7ea1a2c60675e54118107f16a578ef5940a5112245812fc558a10af2d4285995652552c0529fa5face5642e683ac63940a2628bca9a4c4314a51125781b4bf1363bc2fcb750458c728af1de13646c72aae1de2bd4752d45) (pk 8 14 0x14d1775045653716316f1260e65ec5a98aaca960da2cea68fd5142acaf8b7a962be9b83fab2868a68a6a8a898c28b2941296988b2ab2296a282345e8c51d6a68cc834abe33a1620295f4916045a98aac83687594d315454940fd2cd4129611a25c294fd5340b91fcc696f57d59434bf1650d1ac6076528fb534a482bca514d4c42cac58beac24c41c462ac64b8c393155d4b28e14a5342b5651675bc25d4b0b294d3ecc55145354147c33a4682d55f17d55d3d0b10b155d4d0b929aa085a94129aa283ed4d038acaa2898a828f85aa1a5b8758a5a8a0f155c53545494ef)))) (br 114 (br 119 (pk 8 14 0x1f6b28ac8bbaca2caa2835aae5282b4fb0de95a7885eac25641769b98716eaf83daae28214e3354b13d55d6519d0e228ebb80294e2d65dcb990e2dd455a456423d5f14b594a28a59452342ae5197e7584683c53d17a3354713d2d2ab8a2a969883d9410591d6a68a68675734dd590beb062fab095905fda160c6855f2b2bb805ebe8ab5a42ad5965c102b481ec608ab17eacaee53a961915dc5f5972e62dc29c5ccbf1f6ac96b5142e6ac87f01bad2cb82c8a59375a474c53893534f107598a5faae9287e94d27228e5a421d5f0a75954b17d2e60875f5972ee2dc535655151f) (br 91 (br 135 (br 83 (pk 6 11 0x2ea11a334568d2aeab28684bd9654f55706457318d2ea64461d9d346bdaaea68d08c5a6218a2f668d570c50732cd87534a0ac627a17565d3729aac898969058ad2598b29910a51623424686f2cc5cd4d55d45) (pk 8 15 0xaf8c5ac62be9e8bb9311af0cb71c22c4b98ab1a9a1635dccba8a0b358423c3ad8b262b18b29631c72c6afa7a13d59416246a620b310eb2aeea483a8be99d524494b0a7aac8b28b2846966cba8a15a2744345fccb93a0232b2b290d15f1e48b09d132292468e60710f21844721cb308d04f2741662391665827a4589890e758c487307321cb32fc1b5bc2d2cb82cceb0eb57c4c459859aeeb1a8232e564312d8a6217ebb85f4acade5dc2956b5d54916f16f5dc5243ed6507132c1242b2c5ade59b2ea289e89714a2cc5d4b295904f2ccb491e0212746585889711a59b2eab8598bd977524ab816ac5aae58c24acbade584bbab29b8d79b70a51661915ec8f55c9b9ab5347f15907b51455c58cab9d60f655d4d1490c558c1e45aaae9885c98247828a62ac62caab86295725cbf1591df08f17e11ecbaf6ab83a813d8723d632cc93)) (br 155 (pk 7 11 0x58d410bb98a335591590b115ab48c18bb28e4b8b485f57b5bcc18a71665f82c44e4a52fc5696a9e8608145635a457c2cc62c5d9d631657d6958d4105a9d605d9d65aac603129c65dbd1722e6b7ad2ac8758c6ad21764b80d97e17e57ccaaf61d6304b555c59caf85f8eb5ec59c538bb55d4d494306b485a5415bc0ad65425d750bea125d5775a54729a16a3162bc4b8dcb2e37eafad22ee5a56f5650d) (br 95 (pk 8 18 0x15702b14e5bc5ed594f40e61fc2f8208c525c2e6ca98729425d25163334758378a505929c3149311b2c4c6892aeeacad2a682ea314a692e1fa5284e84900e8fe338972cd6717b564166bead61fa0492cd672b2b782cd09092afa15aca94d1253f45cace5dc5ec28c4b98ac182347e92e12e599262ee53821d672e68f8158599fab7ad2a284b8eb0c3ad20ad46d65015b0e262b78baace9e8b38b34956304b8c59263165387f24ab18b1acea685d5090b18fe29d8b2de167494fd515410a51662cab795714147d49068ab208d8d211b13462d872443152553462d4127a21a55c162b4a7a848a48b4a7a24aa6ab24b84b8039672ee13a5350d1fc346a6866a825251f2945bc24c0ac7f23e5bd630928a25bd592cc0b117d27452ade1fd3d3ad5f) (br 90 (pk 7 10 0x6148f0eb4948f85484ba7a27451c8f95e12e4c94932c5d45a4594a491a9895a2fa564434b38ad1ea9e8bb8ad17758c7a87a94a19675a825255f15911b51ca484c88d51451ca48b488d514711492741faa384689d514c51312b4fb) (pk 8 15 0xbaa125cc42457d6959c0af4256951c3f4a683e84942727462d4d0b33f5670b3a3ea3a8a08f07f2cd7d07a91e2cd4d049966bb8498bb61c75ccc8ebb166256758c2d2af8eb262075ad2afa7a14a1a22e42ccad14ab480acbaad29e8eb0ad1fa0c1435754c547024ad202f46c495694f55906457b2ce0a2af9755641470f446d5f18a0972ee628951472ee52a1aacad2a68b78b7aca38e57d595244244f432e59a1a2be2f6b3a9aaca7205f49d31430a4e97227212531a4eb7a0fa634b91910795ed6f2cc30a9c94ab38294710792cc2349e8b915a988eb59467421d7d27aac8f38bda7a14a5685287e9722a41e4910b925cb30a91fa0d25683f47d15a5c90eb48366628628015bf46d7b59c6440157b51d4d514fb))))) (br 175 (br 135 (pk 6 9 0x29a15a0de59aee2b258c24ceb18b2c6b48bd9a3535570a0aee30a5a4a48499a35351314129a24cbb95758c2d29e94d5649708988e06f11c74c932cc2b2bb849b0e2f8ab84a8fd24c8f15959c87) (br 143 (pk 7 10 0x16961cbb90e17721ca496a14d1dc8487e9d62920ee568a6996bb9672fc2ca758b2a7252408f6c58b2e611e62c06d7768d4d55c17eb28d785ab0a1873ad611575a54b0a515709120468ca52ce4782957732d4d0a596aa489c9692ea534534f550497) (pk 8 15 0x4b8eb1093ec335871d7316b383dab2226598869135343ac32c21cad4254101bb6627a2fe5d5591fc2ee1b9592ec44c2b50960d371bf15913d3ad094e42e6a09871d305160d3758c17c19a408a509d564494f51663ad9705f1660713c48712e49a960f6304598eb14b2c65a475b0e14a5f45f5650435640ce52a825257710d10927a5d4a5075ad2be8b4ab29bade2d258c4f5671af18a0a259aae29a4942d2acace36662c4354d14d564a4aeed585984792e2d2b38a48810fd0ee2ce4b94abb8144ad09e886b1a6ec18ac852856a6ec28565375a42345257d10d294658fd5dc4dc438cb3ad6f11b0cd16a2923f8870713f5770872b2b38478565252cc6282394929af3aae14a3f49724cbf))) (br 126 (br 135 (pk 8 14 0x5ab465a429c25d772aea583c821db90a75d56b52429c29d7b01898d08d684234a529c5fae65dc322539ab1a132aabacea686457705992e29cc8b2e29a32265d775940cebb8bbad2b98594312ee21d6f06729a0b15a4be84b8875dc3154d14d594810ad0d605e1ac5a4c560c204d094e5bc6f05884baee595950272caa094ab386453106f5f474cb7aee5345356555c294539672ae5956b514504a68bf14d61430aa6b0e3425f41bd4529ab38a2ad631a13a6846ccd0ace98865452aceb485f57f1750a9685911a1346655731a5314162868b317d2ac2ccc561c684204bea8261c315951752d2654c394ab3a9a3160a5645b30170a518aa68315754c5a75145354b29c23c5f8b2a7a1fcdf89e8b399113118ad1a9a5a4a755d63) (pk 8 14 0x755f4c297351c29a274c51722cd670614fb18b61d6503ab2eb4a962c65945d4b29694345a5250711663225f4a52d62366456511b2caa684a822897166548ad1720f252ad22d61bf51d694c4fb1692d62d698898ac6099162b1a1a2963420deb3ad258d25504a70870992cc314970970992cc644a51735951f0b39f6a69490ab58c1c5472bc11f5354b0a950428a54ad218752cab85897711f2ee258b9aaea28258ca98161c53846c6f5146555753452c5dd4924a292ab9d611f59cab92ebe87596f14b5a415e8681fc7129d6316917d32232ab4a8a0eea0ace16f23c47d6955ca504bad2131504a581dd4b2824f58704895e53ac6262116b4aae49898853b1614159d4513955c47d495acbf)) (br 98 (br 135 (pk 8 14 0x2c610275aca09311e32c669d611eb185f4eb58425c4989bac65dd6552c988409670bbb066fd3707f55c34eb19671612d205eb196760c9715719559c12ed0ac630e55cb3a621220da2c2d2829ace2ceab92e2ce898b99652ae2eab3a624094e2620f225d6330e0a325d771750535a5670f12ea5a4c3aae49a9a2fa17d2eeaba9aa48a6856aee11e1324bace126ab8b18ba9653025a567173316ab94e16616620427459afab3824d7d594204b2875afaabb2ea28b48cd0cd5256b) (br 95 (pk 8 12 0x4c54b0b1a965a545048ac65a4102c5aae262b3a9a29a23e24c564beade3c44e4a6ad2ab8a58ab94b157514812b24b855c204972621955a5595341662f6ce8cd0bd80aa6ad2a2ace3065945a4b2aae52444d4d14d2041fcb7ab29b91e17744c5dd4517b24aac8a2828a9a988b785f54b55c2b2b7a6e7583f81fc8d5642342354d14b434930a92f49728c29c4892517d44c2049299a17773492a8a22658c1bc5883791aa2949037aeea583587f55c086a59492ae5bc3fa6e0ee1fc932cc5a44254b4c4ad) (pk 8 15 0x4ba8a12ea39491732cea684ba4a055a4a28c770338d6c383890d2c2535471871774949752c19cb0833aca564275452920eea683385a5455356714525cfb0bf88661443440b2e0eb32ebe9855bc58d390d0b06b096505ab2e04b65c32e25ade47875946ac9490bb8b312e2eaaca1aa388987f08119a5d95911351d4d4dc3344b99f19f03965ca3a8a11e197424975a45249884253117d25d451871872eabe889b7e02a24ccd08d8e20125d57330eb3a9a14b5dc2e6b1967535253c45a41464b88490d15ab4a962d2a394909d09913a1324696606d20456ad2a284357b2ea2ea435691675154d3ec0de0fea39594342ae89858cb4ab251d0d25c58c4b8beac255c28c19a3d83da1ab4ab2928ac8ab847ab2928ab932598be89117512240823a8e33455cf50e1b665d5595353729c262c38b096918759497075a963665a5450a39d659d4d3ed1f))) (br 84 (br 95 (pk 7 14 0x14103f95a4e89508fb1259c52ca68cb146868a09695148d05188f996a689d1314f428d0d1d40ee25835a8a0ee4dc659d60452b4b30cb25d7d020b2a334a286854d16929aa29120be2960be55d4d0448be5a4b2af65684486cc5f29ccb1469881e84d10d14b4c4cb13128c28d1f25c23ebe937196759022ae524282219494c42f62925148d2b4b35ac2ce3f82692e0bd1c41ac59c7f23ea6886a6e51859c9732ca5) (pk 8 14 0x75aca5a42d2a29675043ac2744ca8a7d8598cb04a93230425ca384b94752ccb2ac4f4a685cd45187534b194b2b4104a39967885954b2921671ac20487514fb07d86e1e23587f03791a294bb0b2a96b794716928ecba6e578b28a6a8a1d55ed6316328ab3859d634941094c547163504262238988de25d4513152455cb389888dace4b8c58c4acec38c49475cc59cb9a4aa68b494d18229a98a96788b094714b4c4a482cc40ace15a4c56517b27a2b569514fb14110d0ea8990914b1135a444d4d20444d474dca714d2962c69b8d788d1821ec2045f16b3441144996602a5c90e29a2caa58a48fe24c9714b0b3504604c386259519ab38b35345945a45a56753513165046b421a11bc5ec9355d4d15752c595492d69894e5141651c4a48b2a96166ab92e14902f8e2ab94b24c28a59531204a765d0f)) (br 135 (pk 7 11 0xd097709d6152516f5845dc539bf5a412ed29775941d6b7a6e1d62d22d2b08bb8b098b5a52531a59563262a089897726ea485dd6330e0a558d6705a51360d3716330e37a6c4b4ace538b19876fc494c3821b4614e14e9897774c32a53b7eab852ca71bd59cbb9575654d) (br 95 (pk 7 14 0x84825c658ad58d0d16149429c11ea0b0e2c6b98d086d3164c5671695dd4d141067272b48579694946541b5255342123398b5dc1f6b38a0a9a37662cb18bba9ab494e1f65a49292ea2859d4d17d19514e5dd4d5a55916f31618b5bc1b4c5b4e5384355925c5858752c28a7d94d5242b4ac859aca056564b08aca9a92aae0ad29686806eb4a26a68b18c196152cab94d49537) (pk 8 12 0x1492b212e52c7d985262296b4aca2e6156a58569f6212615411391632b56951455c2d2e192e2c62ce98b0e14a558c5a8214559cfb037ace32a56452ae617d204654a54dd1353452ca085998551462ca58c599d5156917d18d3d45044e9a11a15a5450fb2c63787d926a687dab29282248f1410899469b9a20fe28cad051b1658852d592650d17312e56429c44d732ee61d4d29214e61c30e78ae62ac2c429c499974949750442429a4aa8a7d806cc18c1b2e3b8c192e2b24942b44956f5dca716161d4b0951772d2928b1ac2075afa60d252c25954b2922262943f810d1360c3ac66976a6a6e28a0225370415f4ad5a452d3129a5650d51caf))))))))) (br 104 (br 122 (pk 7 15 0x9ea121de909391875341f4534c50fe51c41d4125c2249093928a504564a394141c22d4d2ac654758b3932296528af9370eb52ca09472ae59cbd089334264ba8bba961d641c41ccd10723549282be866a4a15e0351468395220e4c86757d0ef22c41d6323429c558af3354517d2ea4953d0a9054886b1854a3614a578468ba96718eb1853aaec485d51b1755145d5590a915e0da53ac62eaab98a3bc2c6368cd1670a941cbf93d5d55f534f1) (br 134 (pk 0 0 0x0) (br 120 (pk 8 13 0x3bc55c015592c611ab394a0bf41c33423d5f2ae7582bd671bd1795d42bccd5a419aba88d97eaba262ee37ab4846c4752cab8668a4a36274bcaf62fa28e4588399abaab21872bca58ba8cd2f6bf83585297529d7316931213aca97559d63314124674b18fa11658c5647d4e45ed750ce8e24844e56323410c51c23d6722c14e83ac62d25dc5dd7314623ca595ea68538b1ad22e623c2fabcad258d070269de29657a9a5683157517558c5782bd7b1965699aa28234424ad0a53354b0234a516727459ccd58d410a914a0e22f6b191a2f658c5f56914a568ba862ac666a8a1d652cab8c89730ad0d995e62ace55d45063a8a2741c4274bf314136c894a32a66ac6a6a4a1823ac58c899092f457c21246ad22c675833563535251695153d) (pk 8 15 0x3056921210f2340fe4697e668235570cd5a42d2a585d507132b185d99755d0f09728e7d861d210af2ea9c94b0250673356916955c3342ed394dc7da9a6284e81fc4399a2a50f05491a9b828d092d20a55a56d08d334294a92fc28a838aba960475150f0aba12152b494d0bf335373152506709d4e49e83ad091592caa583354b27a55c20e66b322a4224c15a5250224548c113a31d4b29a505250bd4f429c928c7282a29561162a44849d04e94e668a58b719aa293d14b2ae5a451429d4b0714dcc5494bf09d0a696951c294b751451d3d3ecef)))) (br 101 (pk 8 14 0x17e08b2fd6f0cd17eaf8a58bf1dc2de4f811c432fd5703d56f57c870b917a4b8a687720e2c65dca29492964b98a2be504a585fa8a0b525cc547c2fc14b2c68798a24a5e92e17a334871fc25c1944f84785e08f58caf96a16124ab79572be5f99a16f274c50ba92528a0f24849297e668b198a3f96e13d5a4d78a2a8223e3d54b51c2426681ba9a1775148724a14733541043a960864945dd4d27aaf9592d619752c7f2ae145485473c45583ac7f2fcef) (br 119 (pk 8 12 0x4945d54d14d514314224274c55345645a4fd5d45d455c9f14d485450beaee4c45d54d3d4848408518875dcab8c717508f0f65294e92a96242242262a59ea30e17a5e5750c515f56521534262b4a7a14941d4515f16929a0da29ccc94aa5a4a788838c3aca50418247a7a2eea68ac8ac982664534b487f18b2ed5708129a5842d2c59775654b49428ea683ea7a15f1d6304a6aae3065354b494f11571875345345355718329aa58cf97314d176ab84fa96aca4a50a6e24a4f441d4d12552ca28839cf14d61ca585b9690b753498aae5389e89d14d22c55c9b9462dc9892609d0c52b57713155c2b5371fcbf) (pk 8 14 0x17517514d304a128208f11d5f033a961632424954b23c292a59252d4284f131c52427a7a8a50bb31421cbe96114a524b557d070a5161564a683d56329a628a928e31d370f529a20e1261fcb316331525145089157315252d4b704f10e14d25419d2528a498b092528a53400c8f1fc24c3f8c12a425426e4987f534a28b1a4a24a29a514535631fc584929265b8b782a92524cc123424cb096a13d25455ca69592da9294510727c438a928458c5d45da6e292ab8b08b1a9a92841d635140aa498a314d49458d452dc1e4a68b194928a5b8fe62a1e14d2dc7e8c391e22caf843a9613a5d457c05e5bac29e86280d8c52dd2501b3f56f04a94d24a3066289b94a478529fa2185ed2513728c7e8a28b1a9a15f5352114d26e505252dc7f0c51fa14d57d0709d1fa116b495f55c55ca347cbf))))))

set_option maxHeartbeats 0 in
private theorem part5 : ClosedState 279 (0xa0400300000400000000000000000000000000, 0x2042012012490010080000000000000000000000) :=
  br 110 (br 98 (br 76 (pk 7 13 0x1a9011564b88638f21f62049a89fa925849100e90a31c09529427c61ad651cdf166a48488c714614b28c850a310a0665f5491855c431c9551466caf8a4afac6ab22ae286c68b59675156142429428a309461be638528b59462543ed451e417e295490712f4910a392a13640837d6b5242f5590a59beb890aa886f8be9675842f55109718e0f22c45f4a337d5945453427c9b16603718e2449f09f06b55c639470de4d86389f2ccdf09b2fcc1) (br 132 (pk 8 16 0xea2cc0ee379461464d893028ac2096a89590ea57c950199ee171674afab22faa4818eda97d15718ece94928ab8959544a509f0de51c6388307132c3dccf16712e51cc31261865f8378b5aa24fc1e41556b27e3a81446f0f72eeb58c610aac8930319be6794606f3dc5acbea92242a895f2b224cbb1691212beac864cdf524a894a1473dc31e7b97324258d592f4910a315f244428ac92a0c62cc7506f0ea2545642cc7515951c8527c49831cf72acc1) (pk 8 15 0x6f1641d4c70632ec5e82a8a333c304ab06313e2ad6b0cf0de2944f8a295128e33c5280d92e27cb30a515128a08ea38de27c9b1a11515c4589466f8a29510a516628cdf09133cfb0b89be1be4098616d30a37841b162ac2ad7d0cf52cb583784887929428ab987b86b25c4fc4b9471bc9b0c114b2be4d93e2de28a8f8a6a8e27cb30f727e5443a859c631e41d43c9625183c81ac3a9220fa589461cd1e4b333cdf0a38752c6544911bd0915448a8f261833c790cf0f72ec4286f8cf1e55109509f37cc13ed590b59ee2cc18c8d8c195e2949f86199e2b2429be1f628e16637c81214124092289be48aa21962ec678ab2b20de2ad6b1592d62fc2bc5989b1e42d64884d8f25885f8b3204544a50a533cdf091097204c34840ee3e8559760ab1f56b09f1667d80de4d9621365984888527cdf30549))) (br 154 (br 164 (pk 6 9 0x3c8f70c2977564b786187196ab8a9629e3325c56b5f4b9830c5f9932441e4d697d58430d7104b8bf5f45f57130551) (pk 8 14 0x14b264ab84498227a53ca58a7aae7882254f2968a828cfb22a0f25a871912a28ba851a2a1f6a282247938d61063932386b08638af52c34e1967b8c72641e239aae32eb581e23c932b0a8a1870c752c37cb599755c1eeab8abae615ec3ac24ca2ad48528f11823ec598068069820d63ec9169430411cc71468a87d99151412e1466780d9860d65f8439452bc0b64d98e7886acdf455a90c39e253c514608fa17e1366385f843986454a31a5304990a30cf244fb225510afaae0b53dd4b03c9be1c66087b83b9c664cb55d42d65d8d098631c5a8cd9ee176608615971a9684b7aea2d6b185a8dea9e1867da96788658bf1c630c1263c8e31732cc21cc30cf2ee5d81c59955c106a59ee7d81642496a16f5cc9137c66c37cdfae6b5a8a2ae15f3c56b19137c2eaa58deb22a78a287baf657c37c678bb55cfb54559)) (br 161 (pk 8 14 0x58c63867878855a2ab384f8cf38d610e316137c63a8a1be36651cb598e14a51ccf5447743885a8b990a5ad450e310224c838cf18e51c5156b58408e718bd8e3304598579961226786f98ea89322ce2e259ccf15151c83821cd10551462a2a399e28e2d4c720ed18a595114738c2ee25d4b0cb92e59c5f547544cf0f112626cc753c1c64390718eb58a78578ab33c2a29e8578e333c8715f1635cd6714d2ea545470b516626cc737c2d41e459cbb156a285daa2147544df3ed591511712c2544af0ad14a24c4d98e3ec294558a314726c51c51d6130459cb308313657cc737d090259be3ec10e6f8c742432c584af8bdad62d657d6f37c21c51cdf38c2bcb799e908be9732c20aa41c63ad6a28d98718c105737c7dafa2dea38ca90718e3ed6b54549) (br 77 (br 168 (pk 8 17 0x24c1b451c852640dc5191224453cc10f215e1e2559a203122429e498f2528488564c72f4528a315e658528af147304df0a51461a2294c712e41c27c9330c254578204f753c68810959304619761af62c12a1b8910f215a2b2559be6385195705f51c1be1b8be9591e4c720e618388990c737c1e56d2fc17ec3878986528558a52b212e55cbf04c9472acdf055a8e579a21865d8d61e2524524cb07886e1e23c8a50a332c990f114625cc32842940de4a83c9826f8a49a2102254528d115684851c6b264b30bd2e2564439571835bc3440ee51c9f1472acc137cfb) (pk 8 14 0xab14d29e146528de14a4b8b89831594f44854915953415c4346d4fb1bc24cad04290d18c9753cbb3dc0c65090d09951c2127b9762ccaf0ccac208a58c52cc31a253d592921e2156a78a6986b483c45b14f58c59a12638638b489e94f0de27c55ab252412c3789f17d2acc13dc55c514b4a965342ae68a923565bc2f8fb8eeac8d60b4a9a5245f1590c15a5970ab53d4737c27ea487dab204fa9a7d8c318f2fa51cac842a9a6f89e85f8bd2c4112434ab17aac96ab481f5690892d428468c434a5a9e5aab2ba8a3851cdf29eb482ccdf5651501557d0fb5656f19755c5a47da9e16a244608d10c15c437c811261be5f55952c1862cc1acc137c7b8bf98ea3837c494fd095b45f442468ab253c9f8b4a9a1692fd3d14d14f186ac94215931c304a4830549484c33d41aca68a78588bf52417459a7abe89e86384fd8b5a56f16f6aca78c585aa1a2cd97564529be16a086439573ed5f)) (br 168 (br 56 (pk 8 14 0x1f630c27c439be0e30e57d19d15a186508d2982b883c479024abe2be61ad60295d45d4bda960f2b4824afa0925a56d53c0924885297e13e608b337c1764a83e9821ee5e9f6242514bd8b33455906f0f530c08a2acbf1826f86181f8912ec5e84f9827d8cc8a53448907895a12a5f8c316611f2fc25cc303994a254b337c48468890825c795c4ad0b48722cc952bc5c49088103f2940fcac95f254bb047cf72bc254bb06d2b4528a28c5b4a6342fd7d0d15b559245090c30a52fc32cf717d0f72b23695e03d25c212ab8f26f8514df1591b4634bd24499) (pk 8 17 0xf70c137c28cc318f1867d8b38a119d2b41be3e982b885d87197e40821cfb1c60de658c317e146304df0a7872042678cb17e11f25cc309537c688816cc30c6f8d129441c7b8df0a32fc5c4c10694c15c5695ac890578722fc27c254c309f32c6f837c392fc1263e81cace57b1e30e41c7bad60211e42b4915f4528368a50c32540e4bd1441265f84b98632c5d8b387d2bc1e56b0528f2beae214641c3ec971ee14623e1acc337c8142408c5bc9502a9451e4a50618d6488fb1420122fcc10af0bb3dc24cc16cc186398f503cae260ad6a48358e30af0ab37cc10af2f441c37c8108f9beb583094a618558268f72bc2d67b9466586187195e28a6f8579822d625c30e78ace5197e4c8678bf20e1712d25ed674240da8f88fb162fc3c56753c19678ad62be19e59d4f38c24428cd11322ce618b397e2ce609be16f2bc5d8df0f15ac2854f3dc27c678df0ab16f2ecf73ed59)) (pk 7 13 0xab8d1185424077434c58b365c0d661aae6f82d4c31663046f9f6126352ac8ac9092d2be8cc9c6b08c38cca2a4846346b57d2d6b484b97f1f61c63ed77086a42ba8658fb5ec4556705090e3ecc587daee356356ecaceb4ab2a785a4df08499e5a58b1090c137d850b5b6a5a5674fc224d487d8c69e21be2cecca2aac85a8fb05909f3ec59861ace6fad29e83c455d750d1485590fb5a54d)))))) (br 120 (br 154 (pk 8 15 0x6797532e2ee33d4b0451a51ab63d852ae5ad450cf28ab086456b0a7abe07eb899ea887784498e18e67831ccf4f42fc67a9e19e5dc16a6791f0893ed731932eeceaae112a58b98679770bb9129284cb52abac208f2645d84c94f2fc224132da844a4a5f8c33045c4928c31f619353c7d93267aa2cc8a59450c119e14a17e679772c6a281823596f2fc614c717333c33ccb55c2fc608cf2eea59435c42ac5d81f9912fc55c2f4cb33d514241ee5d81cc3f0bb0932de50aee5f8198ab0ab2beb584da12638338c730c55ca185d864d572fc619f60c355d4f25c2bebb8ab9861865dc7b87b824aee30d4b0b51761762d493186ab9513ec0e2bd9770715d45ed510a59f6aba9e17355c075770b18fa544cb424cf13d157050aae15626cc717ea5a9e2ae848508b997eb582aed094261982ac8ab8a183296a1de32c5f8bb53d7715714b53c65cab986678678c3052a96a796b56412530ccf544d9) (br 126 (pk 8 15 0x5a8ef05a98e1de2ce142c298e61a8e52c14b3ed291850855c417ece92abc8bc87d8d12fc344c718612a344264bbae2a795725c2f2529b21765ac890ef06f2ec618c708b14f31c31cc358c2fc6195eb484c96b01b34477a7ea2859cc71672fc24c5d8c5b620c728424d5f2ae14ab3986145644fb4a42ce5f8de8c2ace5cd4527e0d631c2fcbb55d790268abb9a5f8bb15712e1025e83e982294c31ab0812ec0fae094a18ee6a9e049bca5eaf2b486c831d575e429e5e4c706398677ad2a3a9a0890ab5aca798e2bc5d8bf0950a52d651d752fa3324498217e17e619472e20c757c59d8f171294a3af2a68132bc8499a22ceb597e2f257a7e2e21022f4b889b53c53cef09533a5f8224693ec294c35a551) (br 161 (pk 8 16 0xbe84395e28ea685da7e3ec04e4b8c104394217a1964392e5a818c8b08b25cb10870cb1a253d6709701f20d772bc1a23197612e5182644b0af1a23eca7ace29e3ec972ac12e28ab38a78fb5dd590b38f22e20ab84563564b0af20fb08b5e4975457d17d0d15e42e62a8319a2b88d900c41d2425082ec7125447c4387dace68ab214f284bc8d153429e4b8d9544a516701557767c871671255dc2d49087d97a5092e498bc96f0551b2a8a8e6783045d0a11bc28ea69960ee5acbb00d8ba2eccf05457114b2a25e867a425092615900494ab7956182099212528359823b8544c14f49326cc70448bd0a147d7728e0662ac514b09475dc544b1947534c70a8a9a658bb97b16129e5dc1e4c75141622f5590ac956638bc9255dd6302aca502eafaa798e1425eaa22c25454733c54457c16abbab2544cf4fcef) (br 119 (br 159 (pk 7 11 0x1473444f45dd4528e06165cbf96927a51d592d43dcb19570f718555d6b0b195f2aebc8d10ab5ad590459512b243855aeea39962ee2f2b18b497957cb58b5aa2356ac85a579316ab97e1563665a8af85dd255a4a50a55445d4322bb95f2aebc8bb9573455917751ccf) (br 168 (pk 7 13 0x4b8b58b5ab25c4689560d65acab97e1c557c28a52853cc72657d068ac6156a787d9636f55914f51ccf14f2c6294b595715733412e569960895ac2be5c4a500b5ad4f31c2fc29e55979294cf14f19e5e806cf49b91872ae31d71224c35a45e455d8f18b0c358c5e557564322b496151d4d) (br 163 (pk 7 9 0xea4a55727a173186bca9a2f65cc3447d81657330d450b9af22e661aaeac8a282f8c355c2648929ab085e82acb529e10e4599616a15614a5aaee14611655a9e678bf8bf9612f25a85eca12d6a798e0ce22c664535871566396130d69) (br 158 (pk 6 9 0xf718e57cab858d5f16955cb09591f64b83dd592be0be2ea61aae3425f42d468ab2b199e2be15f3ec55c63986b4855cfb5654d) (pk 8 13 0x18b18c284cf0c6b162aca50f75ac142678ab65c2365586155f2faba830ccf0cf32ebeaae12e3dc2fc638c31565296b0831961f6618ab65d695642fabc8fb1122ae678174631855f4bc96b5a56109318e2ac2eeb19570c35c4a505094a1f41157112a1566899e14a33cb9867a9e55cb59b24a430ab981249099e5a8bb9570ab5ccd10bf3ec19eab9862e6b5ab217e30c31c6ad7731e5e425c678c30a52ad9753c1967b87baee1565d4c75ac5f4ac98338e5ac14a6385899e2b25acab3dc5e4b5aeeb1ad2a28af852a9e18b53d7115f2ae1022c6b8a4a0ab18d4f0c391255cc31c11575c41a4af9573ec1dc026d0956a786398652ad211b5ec17a2cad219630c6787b9732be5a4a51a2abaf224214a236ba8ba8d6b0eb4abe19e2ea61830cbd1a2bc97355d2914f14f2f2bb83ec6899e146274c355c5e4c70fb0cb53cf75654d))))) (br 77 (br 99 (pk 7 11 0x16c2b25594a1864b8b49594f42045a4a52b2366aba9a2d25e42d240a9a5654f0b49595354b1590b1a4ab484855953c4a4b49791a22f24083b9791255a4a514f2f2345595342d2be84bab29eabe1322f2c1825a9e33a1a4688aca9e5585585098612a448438d904f224508692943d252af2b48cc969087186ac98210217924c9909330c688b89692f2344a50dfb165e55953551) (pk 8 15 0xad1f60d64488f2e62b24b8ab84bab29e86685f0fb2f23b95915723d4d00dc0e0ee25c6353c2de565691875345bd3f1692e21325e84c92a60aa20c61773ed450935451f058c6f25c06d732bc176378ab0bb22412ca7865d4f2ac9701d06f2f25654d1594fd510770278de4b95e17725d1f32c618bb9611d55a45645dd6953c2045e44956929455d59534494bca7e1692c20be345591992d2beaae2b24ba7a1f7186b482d8a328a3645f452ad234e9f8c325c28c5f4b89593043045287d976b4823868af2a68398bb4fd57544bf)) (br 168 (br 99 (pk 0 0 0x0) (br 97 (pk 6 11 0x2be55c2ce389572966c82bc71564a3825ca106329418c4f8a115629451897225691693040c65f8a594214226455c930d951cbd0891ab26418ca5344cf) (pk 8 15 0x2d2534f704988114ab484c9824fc951a22bc0fb5642d2458a309924c53d472f4a10be8a7a8eb4810af21ea59c176389f60f2bcab2264950af06315e2949706314aa284b9462f6a3852aae6899e1822f2a685299e2bc26433d0932a2c6928399f60c6a792e61c3223185e4635346784253f161534ad05299e1f6a68ac9714fc5e5630cf53c9751461c1dcc1077534678a792e51834971085204494a514f56425c5284095a2b229e62d5f30633c7142418c409711c306362cb787db9634825c8916f2041b4d69d53d22ac71425875a459ca785654d1cc05c8f92e6c8254831760630fc5acc162c14a928d1212d986794d1095a460ac60632fa6083199e0d628c2b23197632ab5ad2a7818cb5ad253462d3f1cd572fc15a284559472241ee6c85f8af5e4688578f75642bd475342ec2ecf71692bd3f17d14204e51cbd33ccb))) (pk 7 10 0x2fa204b58b5ac232e5dc5dd7b0690c6acec2ad2ac8ba8658fb5dc2bc53c615572fc4a4cb5a4274679695854b08b2d630a9284999e32c0cf2fd8b2ea2d6c2857af2aca7e27e5ac4fd592c217b56421d6b057b0eb1ad29e8579611250d261d691575e44942bd792043444a5692942365a54f0bf2ae7d8ba9a21575d5795654d))))))) (br 125 (br 119 (br 168 (pk 6 9 0x8713e2b4564b88ac97a558ab97e30e618258bf1262fa564ab2ae4b8618abab21be159644c351d4d0912fa2f6ac8bda8e55c2fc5e8c317d0c351cad334cf) (br 103 (pk 7 10 0x24410e488852e425cad05cd61055ae60712ad7728eaca8a0595d424cc303c926bbaae2be08324d4f16d28a4f5590bca924f557055ab229e21cb151d692d4514b89612be10a28e5cad209e29e33aae1122ae478ab9692b4588a397a418b495716951c438bf0a12e409651d6914f55cb122c5a4ab8cc94723c51c8730ccd) (pk 8 13 0x288b62c2564ab92ea29720c614a1fa51d6927cc5000628ad2438ad0632e451ca333421c55c57c0b55921c1122c48728c4f84fa8eb496a14f61c3665ad4915f5345842923194d24d4f09303c92630ec1a9219aa6aeeb486ad771775845d4d5ad21ab5dd732d6a28344970a312e57ca50afaf25654d0a55a4b5aae5f8bb93d1fa14929418a518928cbb265aab258453c2e45aab24b8b09595354504597565cb08b595f4f4096b58b894aa48564890b50b53dd770df03bae25a8c565c5e45f5971595cc975147e87ba9a1be31437c459fa08b2c4b551d692ac5643355702eaa3893334264a493aaba9a06b5245854f15929ecb85a82499aa38cb94755c5d4ab8b08933354d5a4c3))) (br 123 (br 113 (pk 5 7 0x17a2ec518ab0bb53407e51cab1466085dd4f29654535) (br 93 (pk 7 13 0x5347dcc398f5a40ae1bc49ad2a796f09355c2d2a482f56953c3055702884893eb4a9ab68438c792a10e2f4559592e24b818dc503f5f40c55933c53c1c410d7d254c11952b213e2d237855d1b24cc126c2554d544584b585aaae5453514501bd0953d690c2a8a2e2ab884ad25284b969534a885a44aa920ab13e2556953452551304c5) (pk 8 15 0x14a25c5885296a0ee6bc9e94929e608134c1534564074a50175349f0a518b5a46f14f06325c25ca52ac06f0a41e49f0292ac2ad7d30455c1ac2e4975a45a4a52d56d0558ac97126c18c972e42e25245c8950e651cb593e13651cab3055126a159544a281bc9b17227d6919328a28a2965157129ab494a132534a88a50de29651c1454d1695449f304c503192609518cbd1832ae5c410e4bafa564b91831835f4ac96f28e55802c932b4584ac8a28b895aa584a8ad55c28456aa29a8514912a21822149f1470a553c5a54b1495bc26a52aae0911351e4a503727c50a8a17aa8916092092a88a4951304ab314cf))) (br 113 (pk 7 12 0x1675141c41c4ab07928d690a3956a894d1473043f4a39661822eaa681dd8702ba9eb3ad20beaee2eeb783b8e5aeeb4a922962be59cbbad2a69fa0ce29a29567236a283b94d18236656410e44a9a10e598c159d51035a8a9a97e29a59c214870bb90e15659c43a8aa182457d2b218231aacace05f1c41554f51d511454d4cf) (br 103 (pk 7 12 0x21228ea88a8a6a0795649a8c52e44246294a0c6096529822964d4b50c126a50ca8823a8e0f22d48727c2c45cc12d510872ae9a9720b113e09648ad2326ab84faa214f20d453148b1430318baa89471472a29a9560960f2628aba6a2d4b3) (br 89 (pk 6 10 0x26c0be314a8a3e5bd670b4ade31657d6b55c5a455c275452a237a2f6948bdb065bd6926c3159f51c4d419d670bd94516a10aa8936a395602f60c1cc5f4a28a2aa22d49b51c9f) (pk 8 14 0x2ae2ae524294cb9574d5850288a54d40a2ab97ea2852d35044b0a19322c44972a2821c97524fd05719755c7e8bea8a17e2b2518e6aae2ae4a4fd0c1afa2fab8929514a53143f45f48715a2be5f8ab33427c564ab89f26c26cab2d4a88cb85b4b519aa395704d94a524a78a584da7acb865c9b55cb3abe0b3972a3825c22d470ab59cb917ea285fa927e8a388105d28e156ac84d9024b81e4611fab885699a15728c558c192e5faa2036086cb8a89872cec1894a8e29e3f459d4512951ca53156917916928e2b4564545472accd055ca52d27e85a4812ae2aeacaa25f8ab825d475a425d450a38dea898aa685a4b794a2861ac9713d2a239617d6f0d6ab8ab9471bc22c31455d5125c26c6f2fc12c314a52d603660c97029494ad26284597d26ca8a8e4f850ca892e16f17b5a49b169545472acc1)))))) (br 95 (br 113 (pk 8 12 0x21d4d0a553c2d4a694f3f42c64381dc811636e4b8a4a0ee2ac529be31ea7aa20e217958d5106fad2a48d59831c121ad98cead69f85296321aa689e853d695442c24f51512518b53d695f4524a8ad643abe2fa2927e83b98f2faa8a960ee4fc5ac5a9fa10e4940cea79faa58ac8598fb8b35a5492964d4524b097d06caf2ac9352645644fca5ad29286ad691351fa4c92521d5f5dc5346f8b50a553c6ccc7843844b2a564b8a9e0ad18c56487156294df5446acac85a4712b2a68b4a7a0af5e415d4f0a537c18d592d6a882b815caf316c38bb9835e43063b98b5ad3f57d67) (br 119 (br 185 (pk 5 7 0x9f85244361c61d7717757d8315f0a34fc57c4a49a916ab857c6730ccf) (br 180 (pk 8 15 0x1ad6327e1462c66385dcc753c6f0a494228a2be4fd495e461d3d2d441c2d5631874fca789f92955c8b08729a41c252e9aae618c5821c6b5ac16a35a9e13d71d630b18c8ad6a8849a9a2d6a4b0e05a926c38358c3a9218ea8ad683b7e32a30c6f88daf232c1ac61aa24f4ac825849a0eb18155495dc06c6ccbb8c630c16a438d992e2ee366af8bd31c9353c61cb1821d8b24abba7ed585a8c3af237c9e8bcaa2129322c391b534c582fa4baa251462d4d58c32c839875ac26c5a8525b361d3f0d928a38a514b55dd830d916312955c8b0970932b29f90717755cb510730ccf) (pk 7 13 0x9a8c1af22c23ce90b0e2e2b18bf890867af2ba9631635654d0095244553d0b198b5e4cc83567e9264b8c70c756412670d8b09758c2fa31c4b926d58619c731630eb1b06306b5a0e0935654d19ea88e993d13d2d4b589289e96a0ce6199eab8a68b527a334365251a3316a885cbce2f216abbb561496cc5458b0d9a92bbb061b21a3564b533d3f))) (pk 8 13 0x615631915445e4aca9a1b7544614a6ac60b95449e94d61c535670ab4fd830ca8b92b262d5119d15962d3d13d292c28b5a7eb784b95918e59c5654f06b4f4d783583cab2a693f6ac15c8f8a893511f1163b9822925453f07ea523654d0c30c328c544b90c561c18c174545591adab17d14d5451f25c106d58a331c21a47cb916d26a518b68a35355752c22c4d8244c51366184885a8c326c8715115726c518c616261c3f48725c166afad602598e4d8632ac534a490d09731425c6285593663859817a8a4fc0bc448a50a5534fd02f57c18a409715456760c136af89f98a3f45e4c58c554431414a55936638948c50b5b16af8fd195186a8aae27e2ae7e852959545675bc2540d6238fd28c1c48715129e55c4b88318c3f4ab15d69))) (br 165 (br 113 (pk 6 10 0x1432a224a9a84d4a1aee292c394230e22aa19352d44d54707729e1696bc4d4a1aee5089a96a51ccf07ead22d44d47ea8e6f8608448c5977564a496a2ee6c8b4853d6911c53c63062d6953ca1544f7) (br 111 (pk 7 11 0x50c23e5c9ee19e5a47128e0359512b4cf18230e5ca6a1a228e5c9693f46bc6149711f51c51d3f017b1653cd78c196f31c316ac84bafacb865d0d51d6926c2d256426d3565c26a238b79366389a866c19d975a49b51cb31490afb2e1669a99e0bab2e3167b947564092aca929f8598ab8d7af631e5f4acb2e51c316b785d55965c65d7d30651d6d26c4a4fd5a4b5) (br 123 (pk 8 15 0xd914f2dabf8b909d1b2628ac97d5440ee2457d0af544928d94d4564a884b98a212364a88c54943154f5a41b29a95924a29ea492914f24aa88668409b218a2ad4f5a4a110917153c5658b16318b182244ac8239b2a78c68d9494458af4d442425c60ad212ea298a060b1aa49690d28f5315591692b2a88459b218a16956551494a133c524304c8aa228a5a49489aaa29280cccf19660c4985a49326d4f04d1514942f6ac867a9214a6c86c94f5a4c51472fa0ee9a81ad7f2c229aa89294942fee5a9e0795449485dd2553d6926cab31c584ac9072ee0ab13d6914913f2eebf89f9722fa51cacad2b68b48bb9492d2b698e084996b88679b222a22a67833d7732d5919d17d5dd494d4b5) (pk 7 12 0x11629e635590c352434aa484284e92541d590d124a30cb9544674be8c329e1265645657d5242e4acaa2908a68a697713551ccf05352526c6298e6c81e46c8bb9a2639fa29a2bc534535590091210935dd5953c9298e135364565210519772eaac8d90d5b0a9095153c2b2a8a4a678484c74a4a1)))) (pk 8 15 0xd3a2a31c1266c8fd2e2bb9750a7a425d5610c6ac6286908638d3ac68aab22ee22aac96155c5f458d152c255caca7a17d41c58467d791955dd872360cf5dd575246accb8c399762cbc83c9830b1058916b6af20fa32c6789718ed5825d970a531d1b07118b32a9081e8b114abcb0e0b165cc3ad6a48928be9b361c61c33d7d2d6b1a7ab485cca513d0b15256b0c59a365d5902f2d6564cb043a9224c1975d5a318d1a25d579564cf4fc2e29e935157524524524a5083083166aba6a6785ad4f04929e9a8b3ab22fa58465d592ce9e89aaae8a82e81c4972941dc12e4db2eac96b09714a564b59de59c2b425c5293612e59a9215a15965c9b53d690af19e2ce12e779562ce25cb30d9a4a19a5bd5926d3f37c26a2bd6316f2522c66ac5e5a35653f1ab34617d5e56952437c948bb96150c4543bc6fad29e8d986cad65dcb4a92c384f56905727a5a45ad594fc1660d9be16915ccf59ce3)))))

set_option maxHeartbeats 0 in
private theorem part6 : ClosedState 279 (0xa0000300010010002000000000000000000000, 0x2042002002080002000000000000000000000000) :=
  br 162 (br 135 (pk 8 14 0x7d99e13a658264cb4c41463eca199e3586689d09d32c1fcbb00c4374fccf06689933c6595e0af1fd630bb0a0bb6b18408c50a690a334cf08132caf59c7715107f38c5bc2b4b3aa2136b19be9b8868d10428cd0cd2b4a1ace01e9b9c61611fc7d84e8d66f90e0872b41844357f14265822cad12a13629a7d93a6f833cad2d41fc6f8cf33413a4c976538274a70bba9a7d8cb16329a4346699e1632748684d8a733450d4d4c406c1bc7b27e0a737c890cd33cad2dc2844a8509322d42844a84a89d37c5a8d609d3f4d10d116a534a597f0529fa0d15fc9d5bc9b1791fa3345a89d29cc7) (br 155 (pk 8 12 0x274ef0bb27c5785996e3d416e5780c2b4a82344c73f41066f8c70df1831762dcfb53427cb33343dc5a46898e6e87b8fd0832743f46686393a5385e56513a5a8b187499a2d2594dd0e32ca5a54d53c12a6386393a2d26e9a216a2945e4529362f2748d103d03512a6894609b294428284af14a7e84d99ab48529726fa2a0a11325782789d09d2bcb70a306f1ad5ed6914713a1fc5d93219a594b196953c274d10b389d264a731c1846c8529523341125295e18118eb3830ab24e85c829d7b5a56337d0d028dad45413531c5ccdf0c72cd591b558c0bd694341be5295a07d95e29cbb0a1161544c737509) (br 165 (pk 7 15 0x7789491d10926cdf0bba36049285091166785a84d99a0ae146509960cd17c3599e5782f88e82f9362de5b46044a4a119950c448cb5a498b2e6f8e30b93bc8710d1de33c274991fa18a06117c5093a65810c2c67e94a458950a52c6668b513a2d233d0937ca7061083264538b3083131169534ef08333c21cb322c1746f8424d92b48e8dd13a50833c830df29ccd16938cf70df14e29a6049906116a302a78a788d96a0c26f9362cc3f4a7334c7) (br 160 (pk 8 15 0x568678a8a9a2b4f50c71761320a92e25445094a2ec852bc2149d0a890a7b9ba14a15a5387baee0f76b4568da18519d5ecb7aa24a8a90a1079142428ad1ba2cd9933414633c6394219e29a33c5b9f64a86795a26c598a38f70a933c1ac518a8ad2639ba1771665b8285c731cfd46c2bc718cb16e2b42ec27ea3843ace27e539be16737caf0cd13129a4e8af2dcfb0a513527421d3f0cb2bc06a4e8529a22545098e12a5b946065264264518459525285184c87713522ca92542541e454ac2668ad33c1cc63867aee29c07e1fabb8c708b29ca50a325456b7a19a2545693eb48b94342da5685989b14232c1ac5093227428c28d692542745195a868578bb8a114a2a45199e29c544294a11667b8438a89ee284539762a205e508b796b264c737509) (br 180 (br 132 (pk 7 10 0x30a2e98a1852844a828ccf0cf2ec85374142c28c50810da5a89f8df01796e5181798e4aa3a0628e25089f8a716e1422dcc725431c31ca31be0ba6594a86829d0d0691422941c48b10a254d908703733c294f728c1741251d2d4ad) (br 134 (pk 7 13 0x23629e5188b33c1c4284fd16128c74852996578a182fa3e26c2545cc67d8332653c8b15e08e65d3f51c25451db901f90e8f8a1ac2b39be1161b26281b92a3ae6696e08b2b44a8bb0ad0ad58c9f99a19910cb18b0a7e6f94e04303f46cdf0a9071294d107929cc7) (br 142 (pk 8 12 0x7b9732de306a39672c615a1c6429615ac11b5dccf1de2d6116c589b11b5dcb708709b33465cb38a9374204c52bc2542844a99a7b9f618e1b2524c508b2b42b49529c1ac448639363340d43585348b17c3642dc85224678438f71b4ad0852f658c316b5aa208e9f84291f1361162a58165cb392a6f8bd8e28c714eb59650af2361f6c9aee17f0c764dad5354f0b5b5a05e1a55256b0ce85ea3bd234a2d665d491474fd9b19715e2926b53f604674b08bcaee0a95e5831776b46b54f59cb5) (pk 8 13 0x1f62e8a7a9a3441bcad05696a10a544284af025ade7b9f618ea782848b06394aa884dac6142254f737c00e4584592a1bea494e668578c71ee0bb14a578f73ec538d137417622cb707716e57858d670ad2dc14a57a8e1732c64594e6f8189510a529c6898e7e81b8f716e12a5e4a78d153432c678f709b31c31c4d86792a689ba13e2dc639fa8d8369a11a12943dc58c0f4af18e1c67ba9e29c1b45c44a94a6f81e8df03d31c1ec658639461c4a518a68a9a0955ac5188b03b146a780be8f8c7284544951366f80394e66853859c668a52bc26c668a554429d6337cfd1511ee38a3096514e0ca254d137515)))) (br 125 (pk 8 17 0x4db4e19a0dd62c8715967cf719f32e5782ecaf5dc2c24e8cf916a38335651593756f04b1ba33c2cc872ee29a2943a4cd18a2b26e95eb38336c5ace1bab7aa20af33c334a89be17b37cf753c5346e8cd0dd19ab5866a9e2d653c598bb0af3747e90e10e19a678a693f37d470df59c2b45982b9361122ccfd09b15a274c52dd1b057b02302a4856aca05a59c718ad5843dc08d770cd18a5786f8bb19a2a44586295eb08cc86295eb38a496119159d4f33c58446c7b8a72d4549662de59421454ac22cec89ba01aaf66845ed7959c1e41b466b02b0a9a0c9a9e18a5799e3226e8bca9aa8a3a0b51b44e82e8a8a6a294ad0c50b52b42a4b347433c1323b83594a57865c771511427b8a72ecdd4241162a45d9322b433c5d94e30a32e07ea7a8e2c20de534b090eb38cc8b393a3169f89fa12539be19e0a12647715929e59cbb90e5781e43d1fa2a42ec3f8af33458414e2244a8f22ecc0a9a4c49d2dd0d) (br 132 (pk 6 10 0xb686790d5e42b4175b15c42e2628344790df254254c5474264658c512a8681254710a254dd5941328a8438638b308318a67b3a28e13a6384e96e4ca1a0cf1dc6fcf709931cdd56429c00e58cb75dc6b4b2a7e37561) (pk 8 15 0x6d47c31c7793a1ea47cad11b0cf47ccd1493025851d10d13a0ee51c2947a95e678024568f533c5996e21a10a2ccfd13a638599ee01259c254b70c700926c5999a2526049f95a11d75c9d2d458c58cb711513a2b48e94d3dc47421cc5a9a58cef22c1de3b87e89d31c6585a8c7116678b929d790b8a8e4348d8a704e95e13a5b86c94e6582251d3bc2742bc4e93229cc709d19a3748a8bb8d19776045dd851ba59437561474f75ac1ea4c90d1ba0472bd47062895474868ad2dc538528528b959c678a716e6583d4a90b72d44fcad087274ef0dd01d5347e84a89d264074a30fd19e07e2f6df8bdb1612a41946b38b731cd114714e13a7b826cc714e3dca50a728e0deac9790a53dd4d1471ee9f829c5f0a116e1164fc52ace3dd630cd0d63dcaf33c434584528cb142578e3ace26a22c15caf1974fc870a12dc638f728c2b45851d21a2c64fcfd2e4df)))))))) (br 154 (br 168 (pk 8 14 0x1961463bd072621c62146f8cb0491be26ea79461963141dc6394e4c857c6b2c653ca3a228a84d8a3185444748b30b7035196518b90a728e88a2a2d63ec74a625e85ec70cc745406f62cc741c6c88a9091be2caa788aac61be98a962ca2cc6795f3ed1d0e319e42428c5293137c28c3ed932626c85ad31274ad18731644cac9610458ee3ec5fcbdab230e3ed8b226af887ac6a685aca70e953c061194992bc29cbb1460fa3ec30abd88994714b4c4c71464c8898fb584a69521762bc8383f94e11326453ca331c9d37447c5d8c590228c2ccd928e28ebc84490f17a28d6b06513a0f23e87b29c2c6bc850946a085b9f60a12745347d15a14ab191d37cfd) (pk 8 16 0xcf11638c2b50f52c38c878ef0b75cc2545995ab184c49d0df0bbb020b55dd5f18143d4329e19ea088fa9ab1822463a1a28c1428e99e2e298886a9aa59b20da3646386f93a1165e84e88b1beb6822d5f0df2e643d7958c604bd8afac6b28b195f086ac65953753c4c4b697b3022daa7a8e30e53c1465a94f5b438c29d4f30eb284c8cb0e31ee31c538cb5b431d0d0cb2f57952c4346e83097917a4284354b14f374991d2ac8538df37a3aec38f709d17b3dcc3a9629eb1a9a8a857c9d147454a68534df52c326bc88a9be0fa37d4b16f0dd3dab2859af237d410c1b0ea6ac67e8ac95f032ca1282af89bab2b781e59d0a10a32d44eada30206eb2a3a10a5e86fa1aa58868cb10a16e32cb30259be8a85050d33d630df10714aa58458b319e505632b509)) (br 166 (br 138 (pk 8 14 0x2be18e3dd4b0f75ec0ca3889d6042f664d590f726e57d8b302a88e399f0615dc2dc7bac662cc0b0e16e16952cf70f761c8b14b18b61c18ec5aa219ab18bd9672c65cc545371dc5ec9fb821ee0f63dcc7196b486399e5385188693a16e71826c4c8a32941528d8b395128c9507b14b28c9d31c2964c8548831165283684595231c9533cd10791ee4fc29c7bac614e3dc66b021ee29c6399e27e518309670b733d5f15104599e59d6343c32c344891423dc344a713614e638c595109b46c7b963254254cd09b09b2c64a84ab1642ad21ee2f628d51068aa22bc7bad215f2941420ca4aa362bc7bad2c0a6e6f8bd8c986695f5ed371932ee18ec580846388537c65b0e01b9be30263af68d859cdf0cb29d630e31d2314f75a54f) (pk 8 14 0x58c2b44749559434a6f94a18b44c274c2ada58c58c54aca1f6988a588da8266837cd48a59872a466aca8eaa22c214114e0ca6fa52b28538df0b2b7aa094a2ca10a548cd3741526e8568568dd214cd0df19a4aa3a17a2dc21c28c6586589b37da529431c518b29be3ce5b92a86ad2141294504950ad47458cc5853aee07a37d810cf026a8e6f8a596929c18e3681eac64cb4a869b219a08b2f44c97613618b5a4890a93441c4a711b2a24c98e15126c5783e95162c05c1f51f09929d6337c306a08438b728e4dcdf09f16e7d8a10c7374850c5ac6274a88bc9320772cab185782cdb561c524a75a4236daaa2a08214af3ec10d51c639421692c6544c71514dc9b1c11495a44a48694922ca737ca53f444c4c85d9f60fb4749d0435a52646941dc9d29c4dd4f1f66c98a0519a208b33c44ca3163365415442a26881dd630d128d413f4f5)) (br 138 (br 172 (pk 7 11 0x70cc715143cb9863a9618e43c31d4b14b3150d16914b4fc0e24583093a0575a4953a4cd084a96212a884254b28c0dea78a75a4dd0a710622c32ca312a22451ca78e20c2424a7884ad21165c90a5e85a909092102388879692145cc4c8e91632965a4950af0e25ea1a2e652c615690710e3254e93342f631d0929e0cb125693756519305299e37d5f2de0d95e428c65a12a58a1851c8505d205095a56d) (br 152 (pk 7 12 0xc39671ba5cc5acbbad213f2bc43d632d2b281beb797b0df18e32c868dd61d6516b0869bec38f75a5470c716f28c5956d17a2d619a5388e9beb48dd5443dc222538214cf17228cb55b45e55110d5a54b0bb8bd0853743dce30cd23a5945dda562c31db521ab485a57152d4f) (br 182 (pk 6 9 0x1fa09d29d1107e98e146848a70e5b864083f4d151d4b11d0df10251d8306f8a74458f5a42d6d682943f06b2743446d18ada8b89025950f) (pk 8 14 0xa1857ace62cb19110a7212212312c59be2f237d710990c4b166face58d3718b068b16b896352c312b586f96b5c45c51306b16b1dd630df061344fd0cb14e5ea1e18111162cc708b0c7294df06f88b62ccf57c1beb799908159c5acb88b8b32d486656b13709514acc97b6242158f58c37c1122f452b6a2057108b0bd14a68842a1223a6fb12c5ad22c644452ca31693745a45199a1710d4165112f45e4386af94b31c5182f51108962569475a5063abe06a7a81ec4904929e4286a4a798e2965193209553d111691462a4cb0890592644a9d26e8124b709528c254b38b92146597a14e3445c4529be7e86f8fd08d92a7499ab2865835932302a3826445a2617a57cb4b1608b2f5635e458c58c5193a146669be2f63ae302af98e19a678a304a97a3356942431c59ca307b86a32cbd11b1d26688d8e93745a54753d85)))) (br 134 (pk 7 13 0x1ed112a460430e989815a4ad33437c658994245947485395a0af75d311a30ad5a54105d2ca3129882ea82264a901fad214e9f853a9628204a56a522520da4caca8494a11629c68c5196950410d310a33024fcb4a3a0d650498899161474a9169252475092546044fc94a122549d07f1461b42dc9d31423658c9faca474d906156951ca58b18b4a961f69faca2c60d651c57ca3b6ab489f8bba960eeb183289f5a565504fd) (br 126 (pk 8 11 0x6f85a55f1773022d2b193f595430d291d18123a3025b85398ec2ad2a385384fd85035b0a4fd6537d4b13f2960a7116c5ad220e14ab494b27eb685a4fb0b6a7e14e2cd692d51d07d29621e5791b0b69be9faca3d5491690df0a71be52b0a0a731c4fc1f4a537d650638ca3ec0ca2294917ab48599ea8eaa229634ab18daad2146a88fb0a137c58c2bd691be2c65996a2961bab1868aa27a844cc5ad22bc1b562d695445dc6e86d50f5a5630b4ac6136bb83f9668d88d9f61635a4df59541) (br 122 (pk 5 6 0x12947422c988b1ada2968e9b20a31163656d0cb07d21459468a961523655f47551) (br 142 (br 168 (pk 7 12 0xea9992d20fa889b11d5102c890a1b216b31c1b53f14f2c631cc5ad24297a1be22c214d92b42b41be0a967214cd0bd90a31616e8494606e8fa4298e0dd26263867946332b495201aa126382cdcb0d133cb4952368519092d26692a0b222c2dc81040859214a10851e4374215692ec2647d85b8d112a848678f25189893a06508520569364c5) (pk 8 13 0x314c08044ad3344fc3ed8150c28c2b4b518133463a962c60c57142be5ab029f9475b452d310c504d96ad283148512a2a5851775942d42d4a70b512a7b85398e1be1be538f74254b0a92521026289512919ac28b7acaa380cd62dc15943358553d6919d0a302f2158517b14631c2cdb55945947153f1a518a27eb2a966c8388c50d2abe11630eaf97752cb56040cac28605851653349508b31438215ebbb8a0f727ee2ada32e44c62c62a7e5ac102cd84090af48428fad28a798b2eeb28d699d071695812d56952458c594c2a9628607f3145dd6551c352628334cf5943358552d090bb96a1c63154b03dccf52d650254cd52d8560437c60d4929e2962daa498a0b329e4a9090a3335855a561)) (pk 7 12 0x18e0fab488d9f615e62ca785181f99e89828d1351c5687494f46d4107d99e16b30e4c98e8884d8ad1f620e3e83ed694c45388d818aa2226b4a82668c386399d19d6654104289232d6919a548838a31d52643dc20c3dc7720e2f6a399e428548a332d09))))))))

set_option maxHeartbeats 0 in
private theorem part7 : ClosedState 279 (0x20000000a0000300000010000000080000000000000000, 0x2000000002042002002080082082002002000000000000000) :=
  br 119 (pk 8 14 0x432d25451d09d3f45853517328ea288ea7e0862a2515970e186ea393e28e3dc5146088ea7e5391604722c2942182a569242c389d18737c8304757c0c149569125484a28c3916539c613161c212c3b7e1bf4c48b035aee292c39c65f87684ea4a17a3044e8de1252f47697e18223ab4abe1421be265311253042841acb49454c438ca8982df8b494551c2d298a3e4198e11d3dca388f83f9c6b195110724a908252529be2d438d255a411227416a3794a7b8b9a8e09d29597514cb) (br 95 (br 175 (pk 7 14 0x2d28f9352ea0862a24d58b5bc5a453ca8ac646ce3052ad2374bb0830835442a25a4e353c53cbb6dc5bcb19490d124a3b55136e5988e92506ea3a2de898cb52437c6e8b916f4253555c0e5b0a5a51d16944d491750dd424b48fd50423e62d1d19a424474ba9255a55161c2ea4955159c4743f56f4fc58c26ac599b196b78b48fd4fd07) (pk 8 13 0x484a0a1a2827689fa3a494354ba94f163504334848dd1be9f81fcb913127e6f8948b31634c42627daee718719baa2ada1be29c4c84ca822d2849111212627685c8fb03f9c65ea3a23a23a304839da11d5e4474b338c2d2ac94f3a52519b21e3c44c57d0d55a44c4be871ad26e862d690c737571515510df1110bd474474b6a4aa887d97723a44d4905523610689a820733a46f837c895a45a4c10a4976bb8a49413754f1691662d26e83591b14a5a4bb8dd29c13a2e45c5693a4768b89ba2d23751b2ec2e4b493f2eeb7a8a7e8a882cc474ac9ba0ee98aa22a24745c9e20aa3c46fa12638418c11662266e907058a82b19fa1760dd4c58720e1c62ed7743c5d42deba83746fa1ea8a622e62f51d1312e4172528659754c4f10f1425570988ee18eb88f1078b725c8295571667d97751535)) (br 99 (br 175 (pk 8 13 0x374b48748a489aac6382a89ba4543a4b908a9d2b4a3e396142a880da922d2a18505cb060b962e58b33630ad1a3eb786088ead22868a82191554438ecfa9e2a2b3818292892a86b48baa821351dd630c4ace1c21ea22a182b48d61cd4f6dc6dd6354407c9aaaed79c61692941d27082e44956953ce345439647c525af1dc20c3ba9e2a2b39ba5d89489a886a8226aa48a496361d6f0a92ec2a48a9c622aa880b87a9821c6ba89a80ba82b18e19b73ce322b1aa2d7826a0faae5bc3f5692c61ba385510a093522a5b4e10cd3b407ca89eac3a3e2820de494ac8c89256bd5159cb3) (br 135 (pk 6 9 0x30e30e72cbb37e176176d9aee0e12860e10ac6b131544bb1611355141c2d9aa213128aa88a298b594b1a8671b5e0435446bca2a861722eaa19512ed67) (br 185 (pk 6 10 0x4c4a0876a921bea28948c590d504a48df8178cd3dc64d472cea29c228a22a5d45c54551c212179761874551f4d4604928b29255a40bc30ed7a8eba85da8aa181991b2120f73a43a5af03359c3b51f2cc7f) (br 63 (pk 5 8 0x1746e86e9d214a378a08f108502f10a508ad5a4e302f66c5d48488e8a89c2425af11159cb3) (br 205 (pk 7 13 0xa885e1d2385691152e43b46e8b49c23b83854159c33ed78708ee518b48768e94a4504a280d91d5a4e114359cb300787601e44c03cf528a548a0803d0d5a4e10a0b669a83841b01b1c222ab3b0ea19c606f1dc3845b07a85e599ee19f2cd6f15108e935544a489aa8250cac9ba4545c88a9435a4382c38a8a82143385692cd1f) (br 195 (pk 8 16 0x2ca23a366b69611250e1475691694c4374e088aada5842eac8a623b8294d4a3a05eba8374830172ec7b8e362c3528eac2d78528c126278aa22264a45a4e13660e123ab48ee02b20c475690dd2ec0bcf76bd490e10b68ee01eb2ac60770ad6f1652ea494494645652fa38c6fdc762c1dd6d545410af0332cc2629a98513558455d6d6cc1c47886e8b08e2a886e95223a7e8a88c2838acab49c20ee05ea880d9c27183d5510dd4d45a48a951384b3146d7a8e0ee099705512923c41eaa8a822e4524625411155456907097222a6882d9412926e9761412926e8708fd5a4b307abd64d438e15aa251a3e2d22d24c55111d5842cc10c38d255a44951514716922a71aee3b8a8898ad226a708709462ee3d44d4e12cc1c23b9ee22a0dd7ec1bd31544bb086aea1c28e8709ea2a29285e8e1454e36bc1066e9152d28fa861c1222d98f11651c61bad7a8211d22a4c55150d67) (br 215 (pk 8 15 0x2d2524a088a94524a3d4494f100f1827688e94537c2d26e945109494768a09ea38aa20561d2374bb14f2928f8b49410a09ea6ea8e7e8ab8078f100f504e300f0a33c45454151c1baa89412c68fa6a292112a894510928c3f4a289aaa258d41384374748e10a7ad2e18ccbce58c5a43855116958d1f0f10e91c2b48c49812fa312dbaa2a3a8612955cb181dcf50d13c42a2989d22a2708a08e91c2598a351c06614aa8941384274e90e93c4bb02f0e91dc1ba159467b8b496328a1ea454a28e22623d48e8a0b6e0aab1aa22a25143c5634d414621569384e31bc354184889ba0a937569169384544b185eaae03eb38789410e15a5476fc5f40ac04d431c2b48a8a828f8bb8e10ed1dc51c37c3baa21da4d55747ca30e90a51ba7e86e95213e172528a32827097605528c3846b3dc5b) (pk 7 12 0x5243d48e90955ca38c593153c2ca524e114f3f4454594e11fa01e8eaa2b48a4898aa22629a9e21c23f451d7502b5bc5b471d8b18b5a45bcc5966a8a820a30eeb794716947c302a3b962def3a86175504a1ace19f38c1c6c5b6e55c3b81dd9f37e2d25f4c5ade55ca39672cc6f)))))))) (br 111 (br 101 (pk 7 13 0x55c262c3a2a2c2848be87196f55d51046b0e2952100fb5ea285957529251c52447451d311974253555c5e4b384562965c5b4f71710a34c547514514a1a7eb981fc9aa120dd2629aa8a2e2a8a8217516a8685d5594545c4bea8a21211a5c51523aa8ad22125145d5694a4173435452d214551c43569454e11511795a42ea6e951172768a0a1a2d438c6ea6a4fd5f) (br 81 (pk 8 14 0x1453f4514e107d8be38453ca2887aa27e850d0d10d26a544f710f1f63f87ea3e5683856934450c549510992a29a9c6528c38d1aea1522b5090e1474424ed1bd15250c274e115e28e84a8a0a95d443d450b91452b5094d426a7daa2988909511212bc484a899a2424d55912113554531061ce3544545691fa2aeb7a264745c42ce0f8988d7ace87aa22264e82b9472bc474f751411a585510ad50c5c47f1672a50937453ca29432a210a0a715ea29fa10666c3ddaf50c0925c870b36a8ad21ee29cb685d5574d464c72c0ed9365d4719f2cea1ae6053aa2ab8a8ace87a2a23a4346e9612a259455d451314541515d4b2b0eb78515c722a2e68e9ee51d3f) (br 87 (pk 8 15 0x8a9351355044743552152408e26a374a70dd47cfd04326290aa20eedb81aa8ead21ba908b50a894a13a6e9fa2b22d24855129e8a8b7853cdd545350a88fa2d2cd864c435cd4565c16985ca70a1ad28f81ba9e03b61d9703b5cd4706eaa225290851ccb97364d4559c23a0d89494e16a1fa584a759c4745b54516a2da474fd11159d474fc72c57c3f4374a4ad22929087eaa22e6a2886cb8b986e93561ca708e94e0865cd9729ea388aace0864745a55126a29c47466d4526a1cb6dd5165c5949a95161cb39f623a59c5cc4558729ca3a7e398668c9a2a3041fac3a7e0ee1ac9f8de12145459ccba8a22a9aae627e59c4559757c8b) (br 83 (pk 8 15 0x5d46e872d9f50c28a219c2086162b48669ba7e8ba86e9fa04355d454d447455cc3ad228a98aa22621c2a29511ba1412f2a29fa9f85a8988ed0fb4746e95227e396908baad2a188eaa22ae23e295691a34fc6e9fa2da50c69498aa214a66d9713111b13a6eafa2365854108d286b989f95111b65d6951413a468545b9286b48a29435cd150a2a6234652821973454e10beaae3f4545411313ec585731930b95cc2ae869f6a2a6a4187d85155118245471010cf72ae086a89f63f87da6a28a45422a4e91a0ea2d2a29520fb67c435574d48338c5644354523a23a7e811c3b2b28a8a18fd0b09c28e8a1a2ac38585451133f461d355044743347091d514286468a29c28a8665154d5730a898221a988a8a2a1fa14510d150432629aaae0865856743c8b) (pk 7 13 0x5447727e28a66c68cc5abe3960ee8e84847742452531316c3842498a820c12249fad20ae515731f63222d2cd8fb2e6ef80b99353d4711d16f28a9a8ed0a90e9274a50a29521f64e9ba09d2e65ca2a13a2e48913511d2249488893a60b2e4180d855c7743c484a89873ec61d5f09d09d4d42629a8e094a549061621ee3f85149aa62548d6718b78af8b9a8e3dc6b14109ab5e8795f38c8b))))) (br 113 (br 135 (pk 8 13 0x1e2f87a91304b4c42fa5c5515144542b54508b4c5356bc3b8a087a889a62a882f93150d871038ee1451fdaf5dc3325d54511328a06a98aa22faa1ace0e126ad995f0ee1da1ba988c59b3515af1152da2925453161c1c2fb8275456bd7705b5b32eaa28d7a8622a1ba98aa222aaface5d826222db313564c5f0ee1910f54c428ac59baa885158b2ea3c5356bc286fb898aa22861ba2fa98aa2d7b0e04b1dc2387f0a29c2d7aee4f8b68768f55243168a863d151ea98aa22ea4948aa860a35140868a8a2a621766e9a35442b41331497628c22c519829aaae2ae5145159359ca7) (pk 8 13 0x2de544ab9451511455bd411151132a428ccd182b48076cbade2eecf878892ad2ab8b385daaee190609e2debb9670cb3863f8de0a923ab492107a9522d270a9224a242379611712225a49082f9466eaa22a221a49569504242ba8baad219a92890870ad28aa86c384e97514770cc991b16d2869085dd4314506950d75236b48c98c9ace51d51175292262a88545711c25dd4524a0f25440ff1493a012494f14d557094ad21da4754917550c06676925545873ec3d4a287094523ab4886a8224228e5050d06e88e8a828c4716d51c5a549475871150bb2d2a285a4472528e88a9ea2821452ed693846f0cd0b31972ec669515140f2a28cd4340e2214386598bb4d4cba8a28a2cd510e15a51d0a8a3a909f67b95f)) (br 101 (pk 8 16 0x16f09f9e209d454e9145374af0890a2a3a768a29ba538b28b2a2a22a7a823486ad22f265cbbae63744557d514f7145051a8a7a8454f716148459414646afa505453745d49089fa8a47c839dab68b08a082aafaa28595692fa5b45e4a097d5148e9aa15e2faa28c13d420e9284fcd1514f111528a494e9125242514839daa886e9151592d43c56304e9ba21215129d313c5570dd1d23c43b47894e1ba7ba8a9a82bd3f20e26213a579d226a4345f48ea8a5cc5d884921023afa5a5451455ccaf109274dd0a8a0e23a5389f890a6241d733b47f09a982374b48608ac9353a46e85a9ea578b18474b54fca495112526a788dd0b53d50757c28c9a857d5754461d150b0a3a434435155a4197475690d1a8eb9813a8eae65a4a7514e1) (pk 8 14 0x2ee0a35458716d26a4c4a883745f26a57d571bb3ee6bd7715908914aa283169f8a5514e11593743855159d0f0668598893f54526a0833f49a8514492cc3f4b938428a929353c43c4d10dc97159c21597145274514515652c28d9ba5785e8a29fa0fd43428c4c4b093a23a57a8a19a21aa2a7e26aa89c21c22a2a289a8ba82aaa24fd4503b1975151b0e1274a3374a710923a23a518cd11d5844844d51d109264608cd434524a8a362e21711fc264be9715442b5353ec28eb89435cd450b98b28fb254524b096a8e8f50814d461c8da2a15a46c46d410d12dab982b4a316a334fb51428a8e972708ac87da8a28a869353a413a1452349508aada1f6a29512e4d505d0775142343ed1b0712faa2aa2212454668b897d5154337422a2a8a2aa2748434485090a7474dd2a423a3ec1bd45374154e94d416a2d29f842aa28e84e85999a0d62cc428429ba8ea8a1713021d2b4a8a8a88a9454d4e12ecf7))))))

end Pair279

open Pair279

set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1.H2 := by
  intro c ha hb hc hl hne hav
  have hd := right_blue (by decide : 0 < 1) hc hne
  obtain ⟨F, hF, hq⟩ := hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact finish hq (not_goal hav) ha hb hc hd part1
  · exact finish hq (not_goal hav) ha hb hc hd part2
  · exact finish hq (not_goal hav) ha hb hc hd part3
  · exact finish hq (not_goal hav) ha hb hc hd part4
  · exact finish hq (not_goal hav) ha hb hc hd part5
  · exact finish hq (not_goal hav) ha hb hc hd part6
  · exact finish hq (not_goal hav) ha hb hc hd part7
