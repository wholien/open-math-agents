import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1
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
private theorem part1 : ClosedState 279 (0xa0000300010000000000000000000000000000, 0x284200a022084010000000000000000000000000) :=
  br 160 (br 90 (br 162 (br 131 (pk 8 14 0x3543541d47c96751c5cd6b1771729a99e32659cc71472d6172b99630ab59cc30a59632ce638849862e87588485ad675b41aab694a67851cf52c60de5ccb1ada634c32341426a8eb0ab26a172b598e06f3d41b56d0b94d4559864e8de96d1db59c5583d8ab2dc5953518d12a1712da1ed674256b12958c142679de1a275811624aca1aa0d570c355cf1ad5bd73156b3837ac66195a23e2de62cbbac23160360a63daeeb385dc33172b285cd670b35856b09ca1258420d6b58c5ac5ccb7aca52c64c5bac611e382598b959cc716f0c7adeb98b996f5e4b68d785cae6b08b9aca06f4a56330ced) (br 132 (pk 7 12 0xad2dc1669a8654b728e050adaa79634d4ad16d15a4699e26a33cbb8568759772d2b6a8e0cf2b56716e6182756719d1670e52e2a38bba6ab68244ce96d51c3264ca6a2dcad33c4fcb68cf3dcd504d4d56745086a9695b4c718b16714b5b4a118b29c65ca385cd6728e29ca30831ec51c8f2cc23c388a10a9104ad0a12ce62c5b98613629c1dc5948f2cc274e931ced) (br 141 (pk 8 14 0x6a8f91b21776155927258458c4d83b9972cc68b3a2ca136b4a8e16b2b26a8c318e16ed685e4f930ace93a14a18565c7c90e30a2f2284f92d20da679ee13f5e46c8a59f206d2bc689855a5470b314233cb498e2dc1debb85c9ee36e33c61a8e2dce55b419e43864cb30b338c2bcc306d15e264cf51c152728679325b95a16d1667b854874a9e1525b565057aeeb194a1762bc678cb90e0b35b4689eeb585982599e2525298e08f3e45dd3f09895a1569faca1062522b44aa62306c584a99e23d632dc19e2cc3a53f584775650d108f1667c93f30ab6a8e31a5e42d6c58bbaf218f5dd736746b42ccf908318d5dc5b9471242ee309d2c2ab266851cdf0a92dc166a585d8284872cc718a35dc06a368bcadaa38568ac9425b99e0da0dea38b730c6642ca4d8b929466c5c99e2c22c2c2854ada594b331ced) (pk 8 15 0x564344529aa2d22dc59ca50951a2ac85b87494ad6820d470b3b0a5dcb9ab219d565ad664cd0c71d630cb79590a91d6b29da5b430c264cf0b988f13267a8e1dab386794e1865b9161861662ac1d6239866f8a715933a64c262438c3156b38759426385296e4e83547714733cb486a89ca6a5c81ec5b8ab31c3acc30d53445c93a0d55645291a09499e6a8d1024986172264cf4d433cb72b45b42546796e1aa29c1e4b35645299a57830ced2de0b76b433ced31ab082ddad0b763430ced59429e5cca5a721865c8678b73656d0b90b76b4294a38b75b5693944c4a79772d20d96dd6d09d2dc2cc614675691b2344a516e19d5cd59334f7)))) (br 154 (pk 8 13 0x5b45b5731770d55b55f16d53c62c19e459aaa58bb850cc5b3ab88c5aca3165953d18b1d6b6ac61865dc2e6638428d533c3a4eb18d5dd590c5a7ab285e86195ab88b586181298e65441c63b165dc23ccf57ca5b0a0cf1470a130c124af99ed88e21b24280fa678c72ccd5067b1a614ad5b56f06796d5cc5b4b9ab230a564b08c3adaa78b084c4e318b2f25b4b097333cb714e0b22dc539be18762cac94f0acb96332c6ae6077694ca9ad31a0851ad9d5e4b08b9ada63ac6898ca8c3ada2eeb586185799e3ac61cf916165413ace8c3b1abb85dcc35b55f16d1736147583b5995dd590770cf5dc33ca70af30e30cc753d1f) (br 158 (br 141 (pk 7 11 0xb48b89652da61421c5b8f718eb4ad616e187316b5ad2b08678f72d216e18e04ac7ad2b9ab218b5a416919e5bb16b585cd6913109933c62d69169354b756431667ac2b78b287eada5c41bec686356b1da564c72cc2e46c872aca564b8a6231a5c4634ac8ac89915e5b9562b23b57333c5ccc696d2c20e62bcb718331c31d8b1930b762d875a5630bdab2614d7838cb71be31c37c65c6195e2da63966b48c185999b5bc2bd7b33d47) (br 137 (pk 7 10 0x31c6a8c39c6316ac845871b0eb08b0863961525730c19162c2848a48a71852da624c761d470b70b71bec3abe10e2d20aa5cccf0a115a7584a8bd4c4b70b996e3264c44a5695ac5cd5931c14ac58aca6230eb48cf29c0ea2dcc715f16b20ccf41d63) (pk 8 14 0x164a90b6abe306b18b096530ab598f1a519e15e3dd6d51d690b30b331cb69490b707696b584a498e3d62c2a48b6abe0deb3986838b68b698b58431ac98a1564ca99e29216eb08caace2c25254705091e1d2284b708359d593ac2ce838eb10762c5b4711593164c8838619d674aca2d63ae3b4b58d898915ac58fc9d2afb0a28e14723d6d0e95643ac2dcb299ec5861833d8951c1c4a395a948a38a3ada2ca1853a4c4b6aac8ac96b14a14a59b166385ecc39832e6d998b0e5189694c5ad634a34ac4a8e2da62d8f585690b793262cce8758a53a42b56d0830cf316b98b79d6ac85e8b598e30e61860daf33c32ac39d6b08c69830ad4a412a63b162d618b6958f5856958d09))) (br 126 (pk 7 12 0x16916b58cc303b99558cb498e0b5ac6638a4986b2861ce31be14951ca798e14f2be3cada30e9c8758df02aad66385ba0e14a5cc31ceb0d541c988c7ad2b6ac6091344524a71d637d3f44c27ea385a4d1083594b71470c3a625b9860ee654a495f29e52cbb9471292ee51d6914f03ead22ee5a49b29423cb58ed2cd6531d1b) (br 122 (pk 6 11 0x6185b8c319eb18a78638e358d130b30a532641cc705cab267a3e0b72b44fc41c9fb5a296c28779a2b68638e32f42e4ed5942f42e56d394274a596f18b44c4fc38d39594d9) (br 118 (pk 8 12 0x6651b04512a3c8068492a4a486c4611527489f81ccb32c646cc316f23667859875852b16166bbade33a3a4674cf58cc742427eb091b05ba36568b939458c5ccb1b260cf584665790cf2ce38d9d0e363577177212758bba7e18e17231d8b1615dcb1a0e9c89494915205096e2cc234b1a0e618a7961296362584a58b205a2c257d292a4a499e16312c5bcb199e63a122be30c30c9d14b2c64fd610c494237c618a59472be37cb31b92b51b1727287d426c718b9294a917a05b97746ccf05130ce54e56d) (pk 8 13 0x8f2ee29c5dd5912a1911726a85bac23e86186a96629cbd05790e3bc7597719e59c5390718b0d94c483841d692628f96e12aa395a17613a5b823cb330c5ac5bca5a8e08b51c5b95667859c5b99e0b22745644fca58ab51ccf2ccd516b0b92945b82ccd50c351d4b063c8f51c1ccb7172b485286196eb7a3e2c61866f8b5852aee678ac96b0cf53c2cd4b16b58c634b5a927b81422388b0b32eea5859956678559be0ad33cc351c13a1066a94219e11e2744588220cad18b344b746d6d))))))) (br 85 (br 154 (br 134 (pk 7 12 0x1be18d5cd7717752c1665282641d29c162988a528414a2cd472622ecb70a50a327406abba12165294af2c66589898621258cac8cb0b72e42e4a70a70cb26432c22ca72145494a2f22e65dd5908558cb08b09524a88495a67a8a1651935e4c71be11230c2f461af2538578538c358d4513152cfd) (pk 8 13 0xbd31c3542d6b698e59852c5ad450b9942b79960da4e4a89451466181dd6d0a52725e98e838544c70639d2b78599aa1be1be5b8a717656b0a2da28c214748529662c6ca8a32f41aa5e859ada728804ef15f2dcad5dc1aa7281b48503e9666aada31a594b1a7a1775ac5dd631851475b4b19422be58cb70518b714ec594f2c6a895a6786c8ccae620e33d6105098e15a424cf53c3643f85dc9d152718bb17709d32ca70a70a72cc6bcb99615dc5e45e85ea7a5b53131c354c68585772b4cf58c29c67867b6e41c639871872d6595470c719ea78275070d933d5f0a718731c2b4cf58d5144c3dc27465597332b997b1995dc2eeb98bd5841967c9070af5dc31cbbb0eaf832cc71f233d4f0ad09d65432cf918b41c1be5699ea883546d14a27419cb289d16f544ad5151f)) (br 134 (br 91 (br 162 (pk 7 10 0x3989b07709b3442b5095dc18ebb9671c7003942bbae62b81cd671475cc4d81bcc70c742472aee418988c729a19e394428b95dc31c9b26438c2148499e02e21466a620cd65c47d6702507f6443357733c5dae62ee4c4c762c2125283499a12a19646ca394a275bd03d99608a32ccf2140f6658bb9c6196584ac94d33da30852e4af) (pk 8 15 0x3347e93129a578214cf15919e6681b9ca3f57717b1095dc326e398f2f6326b38e3b0e0fe326638a696561d7720c01c37c42b0e22c5dccf05119e848e508b2123958908b1ca19e8495adb83c83caca19e6dcb39160fe0fe679ca0fe2b2678c742438d8762c28e7488da9a11e7e8638cf2540f2019aa0067284d83787f32c6790a1a20ca2144a95210a848549cac487297257860c730c1bd2bb8394cf1c65687e842a120fe33ce56255f5a433c51833c7f1460cf5dd8d3945dc488a333444cbb866db715c32e66d770cf2c2535732bc62463d4d62c62cac96b57d6904da8e0af354e33f53f)) (br 99 (pk 8 13 0x5dca78b28cc90953cb3a8a28a66451a962ee2eea78c386699e3262da84b6a1773f45dccd595630bd15f29432652b6a29e29eaf93d35429eafb0a06633465acab48a78688cb33453ca117929c18667acea2ad61735947483b94f2ee2eeb1a1214a2126a8509d212ac487490ab48598cf0a764c47d690a52d2bb8bb8b999e5a567515590b296d29e848fd0671fa0ae6dd851b759419c5b4c29952cadbb0e1fa8d84a8d294f2da6a83694a848294cd0c1b6e6fc02dc3326b395eb48b5852ab25a41a4548174a9664ac8e92d219e294af334136d784d94e1656d54f64c2642949d022b6e66caf59d450b29fa2e660c355772362bd6952d47) (br 103 (pk 8 14 0x728c6a7e08918459509514514668e502d2c2e28728cd354099284e515238c2144199a52ad62c62c633458d09634bd86681c9ca0ceb2ad2067294584e519aa2ab2054af22e5451690df2f258c61a8aac8c58c30395dc7293f5ad670c5ab229e41851485264a716516d2ca7283c8a91722c284959020aee082394675992b2424a56dc28c254529523467293210953c83042971172b3838ada173294bdaca0d214a4c8855e430a5ecdf0855e559173584af51412c458b2a1230a7280e5990568da8485696110a72b6e212085294cd146418668528b9196428b9ac2172424d52bd6906dc4144c1fc548db87f3357714519f3949901cb3608e2d2cbae62eec185b4caad230666d4559caf4fd47) (br 83 (pk 6 11 0x28a08f20c5699a2744c8274a50c794a0f2ac853ca551c2142ceb4929212528b4a8e4199a6f851cb199a14a06ea39ca0b64e84e8ac8bba96514b19ca14256509264cb0728ba274c3) (pk 8 14 0xa351412c21ca32d2528528b4a8e6a851852ad20e29899a1450a12ce47c7190e1c63b94a0875dc5156756446c284b383099a9f85485f17b2ca988428429323a4a55143346a85090a061214c494ab4a8e6585a498ab22d21ca658a289d2254730c33415e43857a8e19756419a5789d166a396b514cb0ac857a8eb48224a695ea298615e1bcbb27c2d6c18a696947c19a5284c5735645156b19b2be336ac9360e55642954b07b5149f996cb84189b1a21ca5c82b8e503731257996186448508b49362d22965a54532c514b9112c2872832c5712a2126a81cdb709130ce55a41cc668d10cd26c264c3514b30a29721366682b8a293659b260cd53c2142bc9b18732c61ad22b25b54b4c41fa2d25854534421c578b316926ccd0610668c25789932d3f51c1ac4c4cd14d344184cb08514a5c83391f18361cc983351f56434417ccd18632d475a40d6688b099a19951ccb4fc19d6359cdf))))) (br 126 (pk 7 13 0x2bcb58b3a722ce5ad450a2a8e61868868ca5334294bb1692a258c9e823c655947a84a9a211223c1bd47354b716b28e28ea898616e16ea88255310b3624bbac61691315b429d6558c1ea9e8b4acaa8ad6332594a8a8e63a260de1761777a4714bb2dc354a29652eeb58a296d16d5dd4731d1b) (br 162 (br 102 (pk 8 12 0x2f65cc32d770a794a1d22524d88f0a52ccf70f75dd8f0df05999ebb85998e11e2ccf75ac23c5ad8518e19ebbab21421d237d3f05f15a23ccf1612da27cb351c4fc67867ac619726d310410e626c438639065985796323cb719906d0352ccf71991665385384a8d14a437ce906f9d2548104a9364042a887496f3dd692942d2cb97703b18b5ccbb86895eb38b99312eeb796e2ca584ca8748d8ae6c28c2aa230a2f6a8ad210610a5785799e13e59b32345470a71d2092598544a519d3dd690a55dc2cc30ca70a75dccf5651f) (pk 8 17 0x2ec47ccf1663447c9070ce94a2cc5dd1f21215e83b1a32a2b2544cc8d129411a6f8c70412dcb31f21612a2caa0e18e2dc838b887cab216e564956558d2743447c8368b11222741b4d10cb3e57917111a20c5789d1f25085b8a398e598234af16731c4ea0e0f75c45c45ca0e0d61795c54716e6782cec7a72c2a3e0911b45b8b313a16646a12b681662c4a781b59d4248fa8e59cdf1de06d5ac146264911b2a399e11636420cbb13a5b8b3a0e5688f9670f741c27ebb8a116647c2b5072dd4d1770d53dc6781dc77aee0b35b4f75ac2755916518d2c2594b4a9a5b44e96e36e1b231eb4adaa38528bb8a703f9665b8b0a8e5685b8a127429cb58644b351c5bada84815a5999e14265a0e728458c318e35acc836aca53413a364c305d2e4688c715115a6782e45d13a5b8bb8c293aac94d47cf5)) (br 122 (pk 7 10 0x67caf86f88398615e6785990719e6382bd7b18eb2830d8f16ea68244d509133c5c45e98e11a2f456aca16e16e63a9aa887c8c78b7534d947c31ca6833ca698e0cf2b433d6d0c74f4d958c2945b94f2d61864e833d6d0a74f4d90c986899e13ac2ada2f458d3d0a5534c754513) (br 166 (pk 7 14 0x1132d216e6c8378f72ee1ee59ca595147c8990713f2f627eb296711358caf81451b1131e444c5e90ab48af8b6a36a885dc5729247cd92dcd516718b5a45a51315108f3651b0e31516145d1771735a4a88b4a3e13f5dc365631635451b2dccd1770cd3dc4c415cc38990a1166db85cd8d57d630c69664c5772dc839ca0d90d92523dd692a218e898548bb95f3651b2945a4a88bda365b83dc595771772dd1b395c5) (br 158 (pk 8 15 0x30a20e2b5a5166848619512745ac7c93105d564a39b218542459c654d296762431cb3b0a3e4364ad1d2a886c8245a50da84ad252861509236109614ca95a1f25a56116314946c8485a4c2a1230a8d8e21854245bca4ad27494a668529691b22362de5296309514a44d693342d26c95ab28508284b4996528658619be3165b96608e07a585631632b42de58ca529c2c2b4a8e67850819cb30c595ab48568af544cf41c5ac5245a56d51c51d6108759419eb7969564988594b495a31a5949906796eb0ac68d9ca2b218d33d6316329228e58ce55a4166b58132d799e5a56354433c334c72be2d233c19ab498eb1a2641cd5) (pk 8 11 0x58ca785cd630ad19abb96619a19e2dcad4c41aa3e8658378a529ca397a0a72543e99a848678cb0b32f50708718b29c838538cb09d09133c6f966285591770cb41d6b05997a0d932c9d15f2c258c1a5692b42b44e8bd284b70cf08b2ee0735a4df0cf30cb30cf285470f70b4ac65b85ba8e0ee19a6f86dca53dc5dccf0e08f652464cb4ac65b82b8cf185312a4a8e50808ca503951c52cb597b37c19a1c9ee1475a4438508af9222757718f3265a5632dcb3065ab22d2c49b10b72b53146d6d)))))))) (br 134 (br 162 (br 97 (pk 6 9 0x1635cca58bb9632cc6645ca622c6564cf1830af51cb788f96d16e15e5b45bb3a5ad73057a8e3163f4a718ea5ad20b75a54d) (pk 8 16 0x6f88f85b45656952d972bc0a51ca4fcdf0ad33a3a4674a52bd6917b2ee33ab48b7a7eaca8e14a5645cc3a4a506f4fd4716f2620dea39beb385c93f0994c42cc51d3f5641ca4183d841885294af5a42e6b4a9a5b8b7872ad2534b185a5310b314aa395e10a42451ce5264a702488a15e5dc675734245c8a906f972b896d08314759c20d712daa784d57158c214ce8d28df2dc10666c85173025654ad02ccaf5dd9d51c2eea3ad6b485ba9a3165ec14a418e5176bb85bc835acb3810a38b8a10e28e5985b9beceae62eeb1ab26780a9d930a07e8f259c6757315a5296b09f14e1167184f9be10a2b4cf51d69067b2a174a916728e748c291b19d06fad2c2a8e0b337c714cf5cd5933414b5c54f0851ad4c4424cf14a0cf66452ae2b382e5352d6b186e4a9212b68b9826c5b296528615732cc5cc33442b3667ab22f630a675733165b42da529961312dc214cf173295675a423e2dd69534c7)) (br 114 (pk 7 11 0x565472cc0f64399a2d22b4b3815c6f1770b78aeb3ab25784c8ac837ad22d2a595ea38b1851c6f14a578b4a9a1664c94e6582cc5716f08307f57c57ad20fe2d6b488d931564a3a7e1735a54d32cb70990a68f25b9762e657c16e5dd5f098977635595bc5b45dcc599f57c11c16c2cd5f635594fc2ee528c594f2eeb58468d590a022634bb9aaac8238b69852bc654b6ae6a3ad22f616d2ee5bad2a68b48a69da5ac6355958ccf) (br 126 (pk 7 11 0x10628e52ca70c6ad26f8b699916d0792dd6931c294a68bd19a4a82dd4d30c53431cb70c318ea38b484d9be3320f22c657c1bcaf75ca3ad26394aca88d9471692dc2cc5a4b737c15f2dc5285bd6b16e59ad21362365ba9a638c335458cd885d8c366535) (pk 8 14 0x33d5f0c753d8519513d63433d772da17a196638634b718e67b0ab78639770cf5b56304296e28c5e8bb0850bb294cf4fc196c2a9616719e31d090793a431cc5ad614aa7852a96296a385dd995c435452ada2c64fc4fd991470a352c52caf96728e9fb0a2de4fd95564cd09e8e216e74830cb7534196578bb18e10a052748425772ce569472da6694a0a70df15a678a79762be624c72942b45b8a70b70b714eac99e2ec8505b8cf0cb19e568ea26230c6791a2f4a905388a14eb59470ba09f38c28e399be28e6784298e33a51ca7294cd61419e31ca50c325416e28c024c719e4a9520f609f1be748658cf2b4a5335950b30a39c6528449be087224c7063ab22b422c57a8e678638b5abe33cc335569)))) (br 154 (pk 7 13 0xc699e19ec296d061aee0b75dd8b0ad1510c5922b79868393a04198b3365ad512c656820eb7aa253cb19da1772b45dce55b5450b7a0e6387a93d15a30eb6862cb981f47714a30e6bcb35e4c71731aa6f9fa42418e18ebb8cf2dab1853c832da5cd594e437c56859a8e15a6785c86198e83aa2898c68639875b418e838bbadaaf8b685e9071a75dd8d332ac863876ab2a28488e514727457cb595a15ab78bd5451f) (br 162 (br 132 (pk 6 11 0x5ac7ec5accf17616913cb72b42d656b1a16b2b45cd475b45bc53d632d65ccb3841d67185544ad08500e96b614ad33c15c2ce4199e5d8a888397759cb18b3ae630aa59860e22b4106d88ad32c0acc35b4ed) (br 131 (pk 6 11 0x67433a9488f9864e8ad0bca52544b19710c75a54d06186151f6b49d09d2b433ca8963534f50c294d59cb78d6ad27285bc5e5471695acc30a52de5acc73f41e46145693a28c72815a949526788f96f2c629a58d7330ced) (pk 8 17 0xd930a1864a8598c36742c61066f96e16e658b318630a5a4c71691223648d5b408e9f8df19631c598c32742bc2dc9d2b419e5286f8e319e30cb75341667b8bc8d92a231a5e5631795b4a507bb365cc31c835ac20c296c2ae227eb6a8e2ee1865ecb5b0a28e30aa5af21855e573564cd0cd17630c28e6a8a39865b8b18b307729e2d2b694a252544c1ad62e22d2b6a8e639fa1ee33c0da5dad65642c6a696e1695b54739452c2e63b8b59632b267aee0cf5b5471792a22da5e5632b25b9da05393a618538cb394224599aa09d5b45b4b7aa235ab482b4618d91ea1b25a4e559d4d2dc5343dca88af5b4568950b90e4ada9c82b56d30ab49ca5286aa8e1ee166438539862523a43a5511ad0c78dac28951cab48d929453cbc844b0a39410accae62f21d2c28c359c61472adaa399a31a35a6340a4a88228855a5853321d24a99aac8948a6af22e4b7833d851735e4b6ace394614b98ad186cc9593b51f))) (br 166 (pk 8 14 0xcd2d218e335290870d918e9c8b396d2e2a89aa1de09121cdf1761b23347e8e55dc1696ccfd05333447c4d9aa6145b4b88a899ae298e8d86382456363431c46cfd0c7355690d54e429c63aa28980b5390f5544544d50658cf4e52941c2643bc30caf5dc15e61ace2522d27194e0d91de6a86a98683b1e0b198e38c618b18b498694831ca546cfd0afb1641c1468d8ef15c28c2723793a364e30f930a2bea88d933c59c57d5147cd50a898e1aa8f81e85790a2c67ea527a8644c28c1b160051bcbdada3165dd690bb19e31e71cb698b60d6346ce52dc2c67e9672da61446d511ea02dccf2a51b394ed) (br 126 (pk 6 8 0x18617612a669c61471eaa885ad3d58cc715f2721c6b186fa7e6a8b1830cd51cab4a0e04b31c28e63ad21495a45a5634f4292b68c30a5166639aa3951b) (pk 8 16 0x1be08f5642f42f40d4d9274b728e13a8fade1b232c6f8b49390f72eeb589cab2678c396f31a07d1256917a169715491890855bd591872d2b196e19605a52ccf51d1b0a890a34e9c86f86f96e51d1b2e4116678a39660e62cc518832dc14a6584e48333c16e2d8d92cd1f354214d29b131a2366695114a0eb27423d1f08f62c2de5d85db622a42a5892b28d86f972729da0b718e0b331c61b0e2967b8e54e433c33cad1b231e2f6acb0aa8818e33d634e418ec9aa2899ea05b9aa33416e31ca38a3b5658cd55a4334124c49eaa8a260952f43ac1b4a50a5334769492cec282cc950cd18e52aa208f545630638c2a52528638cd255691691d62d605ac59672b251c5b56333c41c0d4eb28e15ab193a72a123126145ac38e5b9cab4819633ce55a5470f70e55a461547041b265a45a4d55bc1ca84ae6ac8b69690b495a72839477355630950b1ae22f4d518b6155146d3d)))))))) (br 165 (br 90 (br 154 (br 132 (pk 7 14 0x2589d1562f42f4ef0af3ac2cc3ac8aa8e10e17928d6d17a13e21c479d67798605713c8e851ada2ee5e4c51971b11972149c9da3225c51d14a5387691d1325985e56d2b42eeb68b798b0a12f2768a529c5987d0a2af25c4ad204322b883acb1b4e33aacade0eb69c195450a75c51d0afade51cad23c51c094c51072cc53c2f91d29c5695667822c8e8ad33cd5) (br 136 (pk 7 10 0x19d0ab18e548e90c71727e855ca736423a2b5990144ad664d90ccb169caca2be5dc62ca797759431d7152418eb19ad10714e364ad08718e5dcb1b1a1b25e8538cd98e7eaf233a1b23146388eb22b28758c696541c5bd775e581) (pk 8 18 0xb88838109ee38d791bd0ab3dc57b620ba58d390ce8ba4e4c50ce91e0da9c986092638718b18f728430cb30a118e30c71863966bf81e59928cd50c39634e4b905399e41cab98708730c29e5fcbcab2594f70a758c32e5dd793622ee9c86f48b20e6a8c508b30c3558718e15256433cd53dc27253ac6b68fa0b31c66a81e5ad5645c431c62af2564990ceaf218631d6d2b29c8629f218a264b927436458d390639aa36463539564bd09c98e7e8ce8ad0cea2a548ab97720e20e7e9721d60a7195a507598ac68bbb3a6c85dc65db963466cbbb3208f364cc8b95c56d0fd16d15acc87e9722ee19e7b9b2b28b881b88f18a30c63aca1ee11e6786794e6c8639653f5490c8bb230c638b695218e2e257ccf2eea48bb9b20cf314f96051d))) (br 142 (br 162 (pk 6 12 0x5ecb4831b0618ebb82ccf71573ac718ab986c78382848c0ae618665cb98df302ce8705c50ce9020ba4abd2c8ad23321a25dd91302b28645090d9b06cc9692fe2d2c08f9585470a4aca0a96f475907584ed) (pk 8 14 0xfd2221fa0a72a4264ad18a20e6ca22d28c7b3a18e0f228e5591b18e2e4df11b0812e463b1a156092638e332e11b1c6c7b1aa7ad21860f2638678c4a2a1727e9690c318e6259951c76ada1862da63863ad2152674c48c3866aaec699915729eb4a2221213e4e8e309d31ced524102848195913166f87c98a63457c1ea619daa4a520a72ee41c63a2218631ced0f718e1be38c204eb63d2959460c0e23b4cf1d68486f441d09312525c51c6c0822cd11321a2c4860ccf42471a2a1d551c3dc6f8e363d691690b93326247c8ce991312312cca122de5ccbf86190960d690c50c53e58151c76ada18e29c30c314f91c6c784585499a888669dac6894875b3236651c30d8f0996e43458945430c7587699e8487694714719a38ceb14741d8159561)) (br 138 (br 172 (pk 8 13 0xb31d61c66a8bc98608f614c70fab320951b46f5790bcb9ad69995943166a8c5ac23a458d990e91655842ccd54245a4c786a9616954f0d50fcb9ab0af2c299a13973416638cd5644365610c737ac48b0af21ee29cd3961063986c5831c490712742bc7b8c73547256153c46cb08d542435579614bd02799e2bc46d5717f1720af58ccf3dc5fc5798e3320c355c5c4bf97731d1b063962578558bb97f31c354cc96133cf753c29c8d85e85e8f91f4910bd7241614fca73657963433cab8678e329c29e508af13a638cf98d1732be62d990811661362ccc309d3150901536602ad199b32e6b4b2af2c48dc9a51b962ca18a396f0e798b664c2aca848bd97f53d611792ae51c5e4b91472cc5fc23c5999e2bcc319728e55cef0cf38c1715e4c599e2bc27ce33dc20c4d88f1665e4c73556d) (pk 8 16 0x20e31c674838c760cbbada2dab481d4639bf5b5892c219e55c2bca70c315e29dbf18eb28b69f233a55c6256902b9c631d650b91573547581d51b31d6d29427c758619873bcab8a763c17ac68c6ad211a3f463aca8887b9771836b431a468e0969335651ad046ad2272b6aca5c4a51611ad27455c2ccf70e32bc294a733455cc363c1834247cae21b922cccaca6745a418ab08b6b0ab899aa3a8a2c62f2634c4ad219a31c5ccbcb1e0c768cbca221891bc3f56916951d851571575e59d5c438a66a8a16630c638c50c30fd31c62a8e1fa625715b531)) (br 136 (pk 5 7 0x9c97707d03129c62b1a1160bea49292b43946383591b18e9c9da17255ca386694e31cfd) (br 126 (pk 5 8 0x2d20c73ac31d694a4a3863863ada18eb8a6216931c0b95c47698e98a363164c507) (br 132 (pk 7 13 0xd516d5946b4b089d0cf186b29da2362f484421c53ab2b6860ccf161594ed4e49480beac97f33c51ceb20e60c5bcb29af0f71592fea3ad216f1b362d6541c8b0c30af3ac839712743543ad8f28e5c4ad17708d59422cbc8838eb2eeb8a8eb6855c5e56d0b794ec186656d51cb082cd912f2142c2ab22f2322294b30493156533c3bc51c51cad33cc33b545) (br 131 (pk 5 8 0x67945040af20cf20463a72102a4aca19e31c989450c7594ed0af0af2ac758769694c547) (br 148 (pk 6 10 0x18ebb85e5851d618ebb87599aac83b57731e0f7614759775656318f35a10a28e5699ab487a83948730c638729aa38c31cbd08105f33cad1692362ee5a4ad33565) (pk 8 16 0x5929426c9f15914a5787c8cd2ac33463cac8cd27ce305e5593145e44f99a344b30d10599165295933c37c2ccac99e2ee6190e0d12cc5dcef17714a564cf186ab82bc689c602a618b89851f260cdf060c6d0a55dc578c55b46899ea38368e30b927421c5984794a6698e18e2da564cf3b4334d897903bc6f8e9564cd29458431c35ebc9493b452aca5c429c21c638a73b431cab83c96315e5399aac8ac82a5715b4568568992ca132ac9da08b564cd51ccf0e509d1caab84e8e551c21caf0c514215958ccd31ceb0334a53dc1eec7b2e31c335470f71631ee344cd5656947c204b49450729d61a22f4638d52956516963c31ca28eb2d2ac8ab8c71633aced0f53e430c2eea28599da6782ccf50c18e304c966a29655dced31d1b4e452417a8da720b33b423cef1ee1866f8a3a3e7283a4cd0793b23a4a528e0df334b69f22da58c5dcaba3631ced51531))))))))) (br 85 (br 99 (br 168 (pk 7 10 0x29446cd517923614ab1a622da29eac9313d4714a39fa2d24c4b694f098ad2a385ecc5a9e14abcab28a8bf8ccada0feb08bdaca16637d69474354629070df29eb48b29fa14e1611240bd6d2f2618b28c3adaa7a2a888c08c2ac662cc88b78b796562cb194e0a7265791110a38ca5e51514e33cc313137c3149891119135a2951553d35) (br 102 (pk 7 10 0xc52ca0953654514f16934515050a525a430c46cdf11b34545094ad230a98a1a35a8aab2068a3a628599aa16932d6501798606e538d14551103f9662d233cdf11b0c52cc5a5153444a4a291516633ca751c3644e8d78fe1ec26c1e47f0f65982d99610d19c37d631ee34a4549d14d2525258729c1363088a94ea782bd4d344a5) (br 80 (pk 8 16 0x159534295150afa367e886847d6f3f49c91561c3d47b9631070fd4458729c474224d502f5145a5150bf8d69a8b4a2205e5642244aa22455bf1a109d15e8a8b49154456f04757f26d471153bc2743c8af0b31cc43a3e1153f44c94e0f24448e9150359aa3399e6185151b1fa2522cc52a1a1590a751d0d1d73f56916928c2528693544458c8891b33cdf0b883dd69294564bd13a04d56452ada8a852a8a01999eb68bd13a9a8529312b22eeb4a1a26a2628a9451895a51d0b6a2a22a8e90d4454f) (pk 7 12 0x5e898a1a19e32c59a3a0f212a6f8c314ea68538d109d3d45e83d51f3549a9114e423e598444b337c0fe5998628e6889a83094a0c2a391129c19d073f432c3dca70a711b32d4f03f85e618a6888a7268a2a1773446194f11d66421aa6ac63dd6908e93a135274d514f314534bd0793424449aa721aa34aa391126a7e853c6893a0676a4a696161c4444c8c397753c694d146c0dcf745431409aa78cc9a28a8fd5a449)))) (br 131 (br 123 (pk 6 9 0xbc8ac96142423472966169454c38614b0ab2475093343342b466a1207619a2b24d45288d315092bc11d335095dccf) (pk 8 16 0xa31612bc4549d2a22ee23e57b0e0a48de8e9152725140390fc65d733122f5150e559420545564594a294a2de0a31fcb7ae614656a6a8482d8a39462748f819a2f97745419a4ea8a3d47f023a2a14a3351f2bcd10b0ab25a48491d169534a28888a8961474a688e9114d447c344cd08d285452740deb696526a514688c68b0b3ec39ca538258cd04b1453348b11539412c5691d18523a66a121513146c4c696929a5142445694529ccd1520a56f4549a20be7285b44b04b4e456856a8a47415a25a6a84b1622a3340dc17cad15223a66a1216d4e4a48b6a6a514e55dc2e4628454a12645346299a2a22b228aa383294aa69111512228e9a20712343151d08e98a66a125799e13233ccc96117a142664b093a2a422c53b0e14a51c45439565444d10b0ada1155b5391615443145eaca2caa48274c50568fe33d994d50908b09d34419e588bc8e5073274c51d532d09514ef)) (br 123 (pk 8 16 0xd9161236c38a285649d4554f0c51b25c846d4f2f401a2754526a26a5ea1211d2f46c84089895953c5391d334e30c508714e668364a761c4742949a93a11e5e83a515335092cc1423d47291d2e40a2d285295a254598a714214e2cc7c91a0ad1d2528b3185565690b33943944a48d14e0ca03aa2ad2a69090ad02f51d1d334df14d22a1de23c5791614a3542c6545352b423c8e99a06b314af4241af11d631972bcdf165009b1a8a8b896d2ca21222c66a8a5283151d1092b460c15accaeeb6a6a236236b682848f3355953ccf) (br 83 (br 111 (pk 7 13 0x1025144c51126a3d414a3c89d09b2650d1450a293aa393509d4451d0b28564a3ad298a1a0e51742cd591991caa3a8a11aa68c29612ca8e84a50d0b4ada72859aca4751133417c2354514712a29458c66a8a3d4564e5534184594fd0fd3953f0e52223f45150d5a4d10e511d514474a28f50a54d4d92e44244d51d28a222c5862c6353c2042b5450a7b168891d14f4d5970e551ccf) (br 103 (pk 6 8 0x3e94d15a2c6212a790a29e4582e84295a8887a88491a11530d4d23a2a229e4295a6c88a8850ad2940be84833986a385954f18b34e51d1509514f5251d444cd) (br 119 (pk 6 10 0x5a485091344454c31692f45dcb09290735142b4235152226184297a4e8c394d1155dc9f858c8d13a2b4a6a8a08d455610a791a23e5697229a0ca9a82493f2c238d152f4d9) (br 113 (pk 6 10 0x1665140fe8a852947514cb0f50f547418cad05f4344349d0a506e4fc4d48a9161fc4e97a10a2b4b9364184ac9292ca01551c1e49f94ab491d08694a595110d906ca628886c94a222ac86895107129569454cd) (br 97 (pk 8 15 0x912a222a3c8f50b186629aa88508e623a22a468198a12a24d54d1e4c51111513f4488a68b49513f47925425426aa88fe5e851498a3a0125150d145534644474794d45344d4b33f4a882cc4f0b33f4a10c8a8a1fa9a8c223a434132868a3a3aa28f507f4544344095128e7e91a0598fe62859a6a3625e418c910993f5154449d0a69322623f4a68f2067424a689894d364125451113f4425512743f4568274430792cc99292489ca2d25445a54d0151caa281ec5d262454a6ab2177314544b09650215a51d51c0fe628e507b1cab48868951ca9888e9510c556515444cd) (pk 8 12 0xc54547a94d08547461c3d4628f24687a91d28a4249a95a1692844282f91a26a56a1a11d0d44753509a8be869450c511d4d45154f2841e4a28c222a22aa887a9450434545f11553c4381754f1fc8d11d1794551127421a9894d1695144a45a545161454a6ab21294340551523aa38989450b48ba8a8c3a9a5282b91d09d0593148ea2a8899a1854546856d0bd19ab284e8a15145bc2156d17a2b4a8a6a091264d11392925445dd6505f2a24c4a4ade2ca5356118116d4c50d61c5b466819a865849894553ce5)))))) (br 103 (pk 8 14 0x22a22a34e34ecc91b53c3350956453c6191d030ca131456a129a88a8568cd42476cd1035ada28a8491b19aa794a26a18a1428ea8a15a4d46aa1218a2f6a6a2a0a12b4a89be08a2cca6828c5f254a914d1ea3544549536415a8481b94d22c18ab6931544e50a28fe2520c6db8568febd8a29795bcc18a691d15a2f81260312251419c471ef1fcb33343065ed1f071059196d181bb760f5514729a226a33579035a3a4d5095fc234989290b2adaa29350b2aa2212b480aa8a8e8a291d10638ccd0cd5e5972bc19a29a8e9351eabf8578e51352b284af6179514988095835a45155965c354628c18d145412c6f99a2bc4542da50a8a4d5091154fc0beb781e99a7288ecf8454af19a2360be8a9a228a3357911d15a1595141e535145474a1352335095dd47) (br 119 (pk 7 14 0x444988c5aca2627a86895f29e68453d8f15f2ca5b5512623165e484ab28a84086a8ad63c395651155654505093a262728df0bd4253513f2622c22a24898d45414a368a35349ab0e1873541e42759730c2728a81ba6a0e52854542429a8a94534471aee2624d4584c38368c52ee68a2a18a455450bd252047a2a618c55144553542547) (br 111 (br 163 (pk 8 15 0x7e4a4434e51453547e95106197232d1d0509963341d2ac82f8e532c5cb0a0cd515292a24d4a5185171584515650099ca026b0ad22a2bc8a886c9515c4395612f21916c4c785844767c355795a5830fd1b223a6688eb021d25786f58f5a460ce55cc11a7e8239b2544518e561c5657b5341ea544b482fa8a394c30868be514395692a247c10d1d32c2d2c28b69ca2d2a294d169474cd4c43d42043f99a0a682e4d58f32e74c5a4a2b063387a8bd9ca5a45a54502131e3f670d9714d28a5a4a8b0661c4730c4c460d4526a0be8e82faf614a4d47f1692b2cb85bd4526a02e4756d2e202ec29793a626a5148480bad2c198732e23b3e598ac861d315b4b285650d5346146a9654753f) (pk 7 12 0x5941428d93139420cd51313d44c4a89fa2d22b2b28685690815945a559514565314345151d03d99a344434cb23a1362e465a7e1ca98a221869a839481009a9a29a98b1e21a5346882b97221a6594a0be32c98a2214d30c06ccb4d587)) (pk 8 15 0x7261ca382b49d14d2524c5870171fc2045489d28e16d51d8721cc30a50a53349f87b11e19a3f91f18353c08e4347f23e688b088eaa20bebc87a8e51452748e89f89213f23c454b11152745299a23aa89a2a385091126a1cb30e2189a8f6478218d60e55cc8f8b486f0fe0dccb18323c6dc63cb2b2e14d5a58305094632d7316511d5145345ea6a31e61c06597099196b9a2a112264659ca28a394f50dc5a42f48f0812846717d470230fe2fe4c465d15112a38b2866a8a17a9a8f50211328a8e5023a2a518388ce2f82d22f8ddafea38871152846b5dcc32bc21a5148e9a211612228cd161c196a7863c8718f204ac8a5345771f3047a8a4c88e85291d514d151ce3)))))))) (br 97 (br 99 (pk 8 15 0x11e2d25145a45a545434275151ac0d68e94522ab783584aa2a5381512d2a6a3a6a8a88cf0cf5b45b498a3a7a8d08bc84eada9c8b686caf2236b4a9a2d25b5514544e47257109f5a45c579514810d906cada8a85e4bba36b480ce7e8994547a94d4c4096668fd11b11b5a54d14d4342deb4a3aa28b488d91d5152917118919d5a43d56d4755151c6144e4d50cf08d9b2a69ea23601533cd504b0e62fe5dd1b335450d502f1d26689c93a2a25e85e9622e25cc4e8269915448d86caf2a688d89d1f515021d4f13a322a6a2a09568d45435590af07d26c5648f1632da8e81558b28e5bc09d9916f5442727e8b91391724793a2bc13a544fd02723ca74542f423c9d14f4743544ea1a09d454a32245fceb88a848afeb78178872e4604a8a8e056539660ce0d56c51d33d3507913a21a448cf12a1325a4bc84eada0fd0bd390b6892a881256d5651501349d5b47e8b6a72049455514d511) (br 83 (pk 8 17 0x22a7e84aa9a2d28e88ab3229a4e5870a390216d454b9544474b68ed2521475a50d42428c28c7b0f22444094d1632542c6a29fa02f2044891a22a3e8469722122e46c56914d1fa4885b51528d0d36430e2183711528a4a40ad0d19c2045c8f22525145445ca2a252848a6a1a5188a9091632a24251d1ec2e4869294444545e996524a90cb23a0ce5650d0954a42d2564315471da2d28e88ab323c839876ade19d63514cd1a51511b2434c50fd3d44340a4bc9493f4a8a6a28e0fd2e50d5144249a91d0a34348891201228a46846972012234cb1a5444b31092f21a15b43157914754464571674564bc8acaae245110bb856544bc89aada9c81580a9724e462ca2af27ea2a28a00958c0d467009252c3afe18a2b28a91a177454a308aa8aaba9a4e8468f5081111275151154d42748a840ad24a451d454742f25a4bba8a2d294a9a0e22124c94d222109124a6ad286851d0d23a45456494a9a23a45511334af) (br 171 (pk 7 12 0x8d2e2a286698a3542e246825ab28a861d1b534454a6ad210e5c84a46a8b961c4d511059a8a849be22a444b4835515115425470eb0372e28a89489d5345c96947cef11f028d775146c8a29792b25351546c15aa291526a8484743b50922a4399603e3342b4454cd1aa3396619a28a849de08e94d3346ca3628a4d50923ccf) (br 163 (pk 8 13 0x5448496d39e1151aa3156d61c10e568a691d2222b46a99a12a3347a8d536405a198a2a3a196a688a9022b2535290bc8d66a94628a0668a8bf9354242b28a91d17b2d22a2bca9a6683d43726a4746dd4d3648f33c33229ab49aa2da5642b23c89d47c5e447851ad211e3b55942545076a8a5a5293bc1d6236c288d886a123f56951432e3f5a12e228a98ada544424a8a6a2522b25a50d1711875b43156946d4d37c6745b45651f3344c4b492943419e8d90d3547a85a53116d565150cb8a95140922c5454244556d4746743556d1ea0816751d5442a45dd0922a2e2a8a6a2362361be86ab22b24a4cd16d45446d511151aa38e5dcbdada0be47d732fe5e569534af) (pk 7 14 0xcd5141ea678679493b4455110cf4d4c488a9515656d1890eb109455595bc2bc28c2451528aacae613533c7e88a9d6af8d994531231247457b1e21a212a2ab222a88ad205f37c2a23169ca2a53491129111454eb0eb28d8701b11121c32c4348a8f526a2fade2122d28688aa221aa22a8890e3582e48706708123446c6aa9a8a89a91542408128d093b44540f5451451aa5999a364cf04444f2744456311561c4a5093bd77))))) (br 99 (pk 8 15 0x8a88d8d9272544628bb8af159545155342dea88d091115151d1b2c67e84e5851712a28a88aa9a29a18aa89151b28e86c9151315350d61c0ce3dd150bd1fa8885e8a8a3a43423d1561c03c60d1158c0368e95e14a4543341ee19a2a2243f50720c6593e19a19ab199e5388d8d50d504db068d8948a5306b1a8a10e2942cccf3d42a41d44494a7e9350a51312da9aa222d220c11ca30a929a222448a514e4f832ca521d0d37c0b65e89902919e538454492d25dcc080bca733c830fd3ac4c4bb8cf28c18ab8886ab21322c43e81347d162af8e5ab28a81f46b0e593e4d94a06f454a29d60d62da3e83ea3a67896272356b486691d33c4d4669792da316b4911169435591ad1fac4829c3711d21a3caee1be13e3e93635629c6ac6f32db314526a5445455f1871ee5456d0d79368f8224365154d4b6844a920faa88cf1635151d037a2a172664529634c50d0fd23a4343f45e5155b51160d4f) (br 111 (br 123 (pk 5 10 0xb68578459365293110933c2cc2cccf0acad28f99a13633cd506f14f564a38538b3514e511b3d433d35) (pk 8 16 0x3547e90d16f2d215eaca8a0ad28a4199e1f2106679722720e55b4b49595142d2a2a1a14a44486a6a65886894a9a1f25c89891121a1f29a94d1d665b0e1696147686285c90d5a4e51fa3d42ccb49590d91716642cd59046b3239569434674b497116960d1b0a54254519930a5a47e90d4a43f5510e525210e6a85a54546c56406f3956932c1bc514b6ad262a1aa68869094d44445ec848c1ad25cc3b4ceab25c417d6f5149a88f857ae6a699ea387686799a3544d5110cd30a5a50d10d06f0b921ca79962226782f90d22211c33d8b2cce50b92220c55350d252c389c86290d0c519ec296d51433d35425570868f64a40f657a8a5344fc2d2849352224a44c44d4d94347b13e658434af17128a28ab4a9e14553c9f3145147289d13e18a0855150d09f4d4d92e43d45c8ac9570af51c28eb68ac9da84a8a1da445351692c64a54d33ca7)) (br 103 (pk 8 15 0x5cab22229a8578ab8f728e2bcd51353142b28a9eab68c18629851aaac97116d1715141e5592ae8a99a2b215e6a88f97f2e6a3862aaea68529350aba362ee8a82e98aa68a28d92b4990a50f51f42947192953429423c2954545438c94a9a6694e0e55b41f5690cd5640ce56833a3a0ce3945b51b23a3eaee2e23344556d28a4d45b51d55c5b4b89831323063e85c4a296d22d1b145474f7145046a2a3956d26a1f4888cd13528a8e94ea788d8ac8aca728a9291471a518358cc50d694a568395475b5451454745145bcc505dd6f2043945191e568a2a3a9aa122224d41774255710915221256ada5345e56302b932aca8a0c55642b451cb32c6166aca8a059ab27285999aa695114d00b514a946c26a548cd0a923aa29c60ad5143ac314cd535290a92e4ed) (br 123 (pk 5 8 0x8a8990cd2bc454a738c5a48491d08b5147288e97a2e4b3) (br 87 (pk 7 11 0x4d4a6a0e15a2d2a693551c5149909d1152226694e14d4342da5453521a4556f61c1bc4082b94a4d44d4408409354345a51d19a53804e20559515074240c660d770f62ee4c4a753c1325988a98718353ccb031a2a538c38a381544314551c6329ccd38c4548e88aa1253c23a8384e88ea52a394f314eb) (br 83 (pk 8 16 0x630544ed4742cd1115129a29aac8b3454cd38c10c5bce527e10d0cc2a5452522f8d398710907361dc71092d21da5e5450868e672aeec187282f9694343f9296cc17161d3127e5a461d4d20e10d55cc3b6609d514409890e310913aa2af21c618ab7b0ebb8c6222222c38b4a121453343352917c9f05d0a6a5206aa290d334212a28b4a1a6c83154513f19b67c16c3faeebf88d2224e81e47321a19abb9ca3d88693510951442515084a1a21a8a8d5a8a6688a9072744549a8158994344254539487086a6a4a42123f83fb4e41c535876cc10d18cc514d394634b4b0a05d365351092f2a2b0626a21a5a4b68529da5e54514d0cd515291ed6308eb062ee2c65b436571454274b1a625a54553ccb) (pk 7 13 0x46c08e848a6b0e08e76a3e11ecb847d691724f855ccd0ed16d2b28a9351692b2a288494f08499a2124e8ae29a5149a85ca2a3faee236c39de4383bd790aca8a11b3349f3b54711523a2f2162848565095a40de3c88490eb1a8a07f424425150ed087425455bc28abc9aa83855c8a99a10e306a78889da658888a7a2a1bca338c424514cd16f28c4883b4b90ed0ed15a84a8a3f8848d927c32c5bc870cd27c5c9d638cb3)))))))))) (br 154 (br 171 (pk 7 13 0xeb17731c13e6186182498e758f91912ee678b696118e35e6785baee3e51d18d30a88b320b97145b42ed614546048a8caa3ec28c0961316665911f22ca1868faeec381659913d0c75b5a70c362c1aa5b8c71c6ef97758c30c5b8a496133c5251139462c5bcc31aa19114a3acbbade638568c5061942638d533d09) (br 156 (pk 7 11 0x1d641c2bccf05799e6a8c7061cd55dd110c599e33203e7585099e13a5b42eda73162957731c6aa121156ac634b68f961c3aabc9810d1b32b69611f238d7716d1093ac424b199e2da528b698d1c6bb98ea781cd6d0f95cc6758105e8ccada8a8eb2dc2121285e812ada2751531c6b44259d2da18b4258d5dd59) (pk 8 16 0xd60525cd810d89025cd8b1cb20e31d9f1cb5dc2045cd9d17ab0965199302362bcada0712dc6f9b215e2ec63a120b71ca7581c4604cf96d1dcbb812d816acc341c67cbc9732da6147597731c604c68c6aee6145dd6d0b72b45dc15cc7314cf524584b88b09d21611e4d918b2da2cac8a129e84253d0c50b0b161aa74a2a5b82bc610c5a7a8498e0b733d775641d6638604cf27a838614a15dc274b88848b756515063b0ea7af61f21de2bd770f91d61b76657731661cb711f212638162ccaf2316c0aca0c3b025b8c75b42943467596e61c1c6d39a35dd711431f21093acb698531d4f0c70e35dd590d918d30e8a819ec5a2a615594f563))) (br 158 (br 180 (pk 8 15 0x7788eace16161d070ad1a55850919b0508e259c6d52919b50d6d0389875841c5291c6d98c4b163224a417a94874acac58b0ada27e898362c5ade38c94a3ad283c8b3a3a44cdf17122641c644c698530e2fe509434a430683b16b196e16d61c61d7118b58c21c624b744c62474a1252858c89b6a20ed28618718b744c848c7614454226c8b4a10739431d0962d890d2ac216e38d130c6a2ab1b5a32232233ac5ac6b889f92919d3125c45bdad45462c948e300931da54756b0cb9916b4c2862cb72ce6f9ab157316b185acdf44c58c6956f0c7624614e942559) (br 156 (pk 7 12 0x5b9d62da59416e569675845599e1672ecc183448f33c33ca531c62c21dc118b5ac28468d8b2dc316b596718e187204b76b42aec59671673165bb123165cc58d7f0d2b3eb68d58b3a7e31684b1a16e2cc5edc117b59d8956421c2a46acd11d25b8c3ad634a65559585150758e64fcd589f9ab62431d8d33a18ea484a5630cf62d6544418633c62c2956331d650c581a9da618b718b2c66785b98eb68102c198631c394cf58507) (br 171 (pk 7 11 0x6a8e34fd491955842455909d2c62b2678c49592c29f9b22d618e1aa0df62d6b4fc62c62d7307491ac2ac6ac82053f0bb61d6145416ec489fa927e89f9ca0475bc454779862de3ac594a531c23c0f640ac231c94863b0a0d123d6533d09) (pk 8 13 0x18d152c48c59b23a431c62d6b0e91b25bac25b4036d584e8b0b566247496e3563a41847656b11e5798eac831a4da0e0d12dd151b12c26242b4ed5b4394b6a923123b4a4b0a1da62d650e916e39663862c9b1d28aab28482dd8516541c424c48c389d5c41d259dab18b1ad3a46dcc596e59d09565155ec0ba5945958b18e8488485bb62614b6a521d23f433c30c5ba0e6c82dc8b1870e32dcd90a93a5155c41d68486a8b5b1602f62d6f45414a8498eacac61fa32ab896536619a454154b6b4aac8ed0cf424424334e30598ee2acdf04d90e2ecef61c6c463549191129615591290e9286b7b1216d50d6116d16d2b21bec5ade2b2d2b2e14938c5c46256d5bc9484256d584362b886cac2c5b0e5b8b698b0c5b1ab8875ac24a41be678b09896955904a48133d0959c5840366c96e2c22acef41d3f)))) (br 142 (br 167 (pk 4 6 0xf929218e59c525112d6b4963) (br 161 (pk 7 13 0xca868989454332bca220967685b85e9f25256b06caf25b42142dcd500c9773665b9b2c68578df3f484838d8d32a13a16e719da2deb5b0217733c6a8678fd5b5290c0b8a38c888719da252605b35953f1091073f431c764b759563) (pk 8 16 0x2ca2dc6387699e1a50d42dccf3ac0de634b72cabb96b1290fd2746548891618e2dc59aee16e37cf912933c65423c7699e84aae2ae2f65b831438cd92dcb59f28d81aa61a0e166638d58d2afe5ec356b7b0262c2f665d991995b46ad81316bc81c84a96f3165846a965425771610848e6cc81b9616ac57839a36ca8438b7a0ec3833caf37cb718b0b346c65caf11b5e444c579be61d110bcc5218e4246b5996942f2edb2ab5ad215e30e55cbb8599fa0d555c5bd7730eb4a2219e768abad615635462c314eb5bc3f8bb02ca360ef5dcab33c2d262ccf1813442b4c58c6969284d938cb720e1fa16ec6837d8d3125ad8101a8569da6785e82b4c496e67b023f56d0df0df31238ab686a89b18a625a52dc6956b5a40de578758bb1c60911dc6cc8f2ce21ccf2dd654a53f))) (br 138 (br 172 (br 182 (pk 7 12 0xe6212cb9772ae236b48528ca96b46c84b1a1420ba8489d18d31262cb70b7316cb8bface212bbb3216765cbf86658d5dc5fd6953c2bc8498950c01b6cce317626c59cb317716e59cab05daaeb58b38d296e55c59cdcb1a5dd3918b16f2dc355775843aa5bcc6af21575acb315732e5bcdf6253f) (pk 8 15 0x719570df59c336149b33160ae2ecef1be31615e15677af2bb8d598b0e32bc2acdf59d8d1ab2c662cb0838d7120426c7486cac27c86792a1793bc634c5977584b38950399dec299a5b82ec354e31421b2b396e5e831dcd05ba7e5e879caf01d37c355090df2ee18165cbb96e9f8c58d39095dd63635430c317f316638d598b5dc34ad5ace197634df06fb16c0820c7b04a985634d6a1231abb88f8cf1beb3af6a781f51b11b2bc62d3f1676641f462d770d52fe5b8b48caafe424c77347a41f4f90b7665610870f531c1ea63b1a2fe356caac25ea7213931c6049fb0a11b53c3b26aa7e1e1735391771a54fd856b49d)) (pk 8 13 0xb72f47e8c08214b720ec58c390767c3565b86798b38d776347345e4bd1fab285b82dd952cac6ac21663bc6f833c8159c838c587f01f05d2c66c8bb9a2718bb8772ec0dc7a8c582eb66bb99e5b86298b1b72dc6b5675ad6d014af21794fd8d2ca2f22759d0ef1be11a62ccf18e18e7185c8c70ef38d650679027c83169f8c5ac67187c9aa274b70e30c71c6689890e33e56b5b420461c84b1a1f2102b2adab0aae18111b31cbbb2a0876cc14ac68bd654b5ad2102b08529770af13a00ed698e332b38639675ad6d0bd4454f)) (pk 8 14 0x1572d20923555909559430c8384096133c33cc70c30c54fd653b45240ad4242a58133c6fa7e27e7a8a185ca7e7e9690b0a123f418e8da92c28bb90920e0a53f54311b525654a443ac6856a5219a76816653cdf059b0a63a927ea2207958c578e50ed18d2bc68ce530ebb8b18e53e4295690bb99e1866f81b8bbb125b86f9770e31de0f65ba7e7a86786794a17708b2dccf4fced46c1762acc1a7e16ebb84d9770c54fced4244247e8f50ab39415677a7e838b68f50c72227e8678b31be162638e33b45ccbc8bc871b0eb69671870b75e4b3aee0cf3b5090eb41c1772e4ed0d13f5114fc58cc5822ced1ca758528b75dc395690619da8487698d4455759539))))))

set_option maxHeartbeats 0 in
private theorem part2 : ClosedState 279 (0xa2000300000000000000000000000000000000, 0x40808808880088800000000000000000000000) :=
  br 91 (br 117 (br 101 (br 92 (pk 7 18 0x1ddf71351591025e8ad1795f4668284bd1c2b6b2e1321929a8508b699292b8e2fa6bc0bc3f2e3ade03ec8b0eb1827461d7919230eb1a6aaf8b7864a121922f48aac2b38b19672b29c87485eace2be61a7a30e0e51ea3358359c1fd7720f2c258c5b5770c916d58cb0b8e3421095459b59d6f5043942f45c4235671fc5b5630648fe5b5614942f4b0a7a9f83845e8cd2be66d6f55c1c2618e51213d45b5410c34f547) (br 71 (pk 7 10 0x1e76ac144d5983346c38d78f558c564a694159c3368e8264f92ed571a31511af60d6327e0a094d61c625632ec264928b5282c1ace24a4d55758457c142e98729c214213a4698a18666aa227a013585254fc74c026cdacea082341326a4c44959b55d6f) (pk 8 15 0x28e908bc88eb0e51d511870bb15c5dc7f58c26a5d94755c07f5b45d56750477c2f48d4c417559c5d4bcadaa09ea3125b4b39590d918a2da7282e97a0f266aa22e2322cdaae9284c4bcaa232e32ed1aae9a82f56705e99a749311252845a4b38aca622c62c6d59425aa7a050a4a30d3d1712f22daac9675042f20385f1250e11925782f97d2624c8b698ae3822a4c9d20f22e2929355e462806d5931230c62942cb9675444f4a0983356545471972ce32a5c49a8468b51ca3d53168d5701f5572f29a85aa7aaf93ab78749631af0eebb840afe03bbf6c3ace02f204544a6874a7aaf96760c66c1029a9252f2a883ba7e24aa080d89d15f3a53d0a0b062b22ea9eb36b3ade0810ec4f56f13f2debb83b6e1b3611514d6f59c7f09d27a2ce5e4628b54743145aa2aa385a8cd1153a471cb488d1872ae5bc2057728e3b98a102534274ab94729aefaf209d49451d1d08108e976c3a9a0cd49457cb54f56715d61))) (br 71 (br 112 (pk 7 10 0x2845049d11d2d44585082844f2b41d9762be13a3c8fe16116d5442755945417126e585572d53504c8a1544a489a9495851d09b9862854d3145345d89b8d583a8e55442a22bab2b788eaae7d9410b4858d6f5653d11d4fca09492d4cd) (pk 8 16 0x1689ca6a4c411aa89322b29282e5e71491a35345db0e2825345dac61b95042e55113d57c61c4958d07f62d4d59c57c5a57b0992beb18af9632ed3714d0de2c40261da6a2f69b83889d15158c4d4a4b761bb5ed4d0792e49355c1e4929570e907e8fe0e2be9323ed510c495957d3d0871a3265415bcc3121049b4621416d211112e58717b4dc15f65c16caf9f215f65d1d1255c43aaa215f5455906185a9bade5045f44956126e23aa493129aab8c58b926e11d1d56f0b7a3aab94d1612222c42c45d8b38fea69862b255c8e85851d535250618eaa08f20fd57c9e93729a262535570874943a4438b093730e346aba9a619412341d258458d6902b91658d594f4a48b78b798758ca4a820ca564a08b39255853f2d4cd)) (br 92 (pk 8 14 0x15f07e9324b98618614118c6195f4f417c2c659d512ae9284f45f26aa089a91a5e9b20fd13a618c5141284e105eaae13a1465eaa215a2ae4fc4297a0ad5449d49417a285413d4564a38a39355b40d4ad09b26a132ac8aca8e5ea2a1155e461830d4748417c7457105108126cb1932059594bd17116f2f557494146b795f07758c1f5574d4fd32418c60c8d09b2f42c22885eaae17aac99211a2c65b56113126d4133426c7085e965324909312721575b430d411374e4e50444cd1970fe1fa2ca4c80d97ab78b090959c5c56d2b264aa20ad335411510bd3345b4c955d25049b0e0fd3255f27212630c24c15cfd325574d4fb) (br 176 (br 98 (pk 7 12 0x55c5bd671692aea485f49d2d2a384e8b3a42a68a88b4a9a928325514d49c8ac85a9c226e55c55c235515bd351572a2928a8831a8e1511e4c947428e908b3aa25ec32424d8758d4d1dc57c544a6ac60c6ab8a6b0605e13715d515bc18c66c6cd691875441e57f2de6b51d1215354726c1544b82785724c4dc7f0de16f5fcd78bda6e4d84545451d3842042756726ea68ee5d82647716d5353f) (pk 8 14 0x618cd454235350b507916a4251526a0991f45ea4a0aa4240d4b51514d407d4fc93494c911523a29aa083ea4a668ba8235514d411d250289025bc9084993e668e130cad01a874a6a126929920b53a4cd25411238459551292534306b7a4a2ea07d275514d4c904c94d454929353644d4708c93a4770654ac97a5a89e85d97a8a83a45d97a9a94d0b529a05262cbd49455ca885a89aade19b5e45aa8e29a5da3a0ad0a411dad23a53453461d510b8ade9fb169299226a4542d454535324e113f23a2929b8b194d5040630a4364bd2e2b7983494cd26c23aa88a8a6a5342d4d9a8e3a4204544aba4a302a689b9574d4ad0429921365a9c204e97624224aa8892aae4085bd5151c9b13728255c474b2854a4aa8921121534ad334fb)) (br 155 (br 77 (pk 8 18 0x70aa2292bb84c87e9c21c26c8cd55caf84949d15a09a5e8dc9413f45654d0a6a4a0aa5a9413345c44d55f0208425e94d3649306c9150fb4d55718132a384a49570fb1d755d9313d6bd7b115028aa29a861cc9494ac866a821c29eac65d82744d01b1e46080dac611ad48bb302053594605893f4454e102ea4a6685e8ad24a6c86686c8c94949aaae09d0bd36466a4a09d1640ae648bd31a62a6aac87c87dab238457cd94f415a9a8f51653f4494634a11255e4d91511fa3eccd5056f05d5413f4324669654545a4aca7a53547) (br 98 (pk 7 12 0x5d857cb39571592ece15342e26485e8cd564634bd8d997b5a54d0cdab2aba4a2e235662c2ed7b57c5d5574d43947c8929350994e5570c35245954713524a275591fa15129213aac9323f4c91631492ae102aca6a708c39570318bb55d5953477) (pk 8 16 0x13d1322b2588bd828a8e2ed4d0611762a2524af8af9f63f858a8e176a695a0b52544e8b189ea2a50850a9a05a5340365aa6a569c20926082ec7497a07f12617ac0963544a4849aae5684e87d8409425e8274de963544ab95a928c096709d3a4508498a155c485474545649a9412927a8495510af96f2c65683e96355d350ad142385413f40be2e80b51560425559534c911527a097494565352f455c2c6a090924a3f94714114d4942f50924c58cbb0c91152644f4e129a3b95a28245430c2d4e12be9e82fa4a0c317c92a9a509b216a454908aca4a5045ecb78b7afa5d4564bdad2604a392105f051346a69861f65a85e8bda9a9292a0b524a428af951302192929412ee484fb2b4cd))) (br 190 (pk 6 10 0x4d4544a493a0be3a47d87dabe26a628a68951353149d30c608b684da7a136a88b6a8211a18d13d1d24daa22bea48a4aae534fb274cd) (br 183 (br 125 (pk 7 14 0x629750911fa334624bc8c92da4e8ca92a5d51d064a3ab285e8a91833125c4fd1892e24e8e7971175192c184a97a66a4a10272832466975474192409754c4335591ab594594e551c2745b4fd1c213a728a89672da274cd50457c2b44daa22a2394c30c10590e126ccd2753d) (br 160 (pk 6 9 0x9d13215a31a1869e9426c87e9353841dc17c9281dc1b4d4ad09d17a3f4a10773d4c90813343d42a2c5850ada7e8494b51633f49d0bd09893a2a2bca6a3d427417cc8ac69e9b209d11c4f4b29853a458d313349b) (pk 8 16 0xe503f95a05a7e992364192d188d16d1bcc50c50292643146f0629421422e29291d32509274274494729b21252840524e8ad424c919a2f8108c515e28c06c791762e223a4c9fa11d42460d2527418a409c218a2743064e8bd494d908130608eb88408fa3a46299a4d88e8b3aea1fa424212caaf61fac1ada1852f66184597b326bc86486c8409923151d424284e5544334ba8619095b459c62a3a081475795644845ed311095b430d910bd1a56544259359d6551c5e4315090409420ee629b2334204274c91fa334728b28c54255108104e936668c18c1b12136b899292a7e1fa2122e29293a1fa2747d09d4c40364e80daf213a9895a08e4c4709862626084947917a234569b23947484684e992628b68275094c4608bd986364364e908493a0eeb6985315574d4102ac84089b57c608cd08103c9020aeac99a9282c9350509023a55f0a15644554711d1ca5d47730d3d))) (pk 7 10 0x27a1ab6046ad8705693e6244db2ea880510a4a1125314694c883f94224ac1b1a0294948a8c4a3a84aa2b383f84b8a124c534a08a69fa648cd07f30c19c5346554105f74d8714d6dc126dbb064dac612528c498e915a10a24a8499215a66815d6315f5dc5c44f55f13d5659726d3f)))))))) (br 125 (br 116 (pk 8 17 0x15726e2ecb784dc7f2de2eca50a52e406c5d9aa0bb2de2e4e53145e8c917d13d5bc6a96a0514f44dd4d1922e4c114d0914f40c35bd3d29ac689294729a4d84a96f0592de618bd8bdade4d94754413730d2529aab99a1020be5bca39571866a86a96f2f419ab7861aae19a13a25c619aaa8a4a11a504ac825cd554412661aae9aa1209b2c25440f25a9862b2356565690bb13aa89aa9e8b09512ae3f49c8315392754d10914d56456454aa216a425574d4e10c31512827e830d470e55453d29a2a22a29e94d3845453519298862c9b81badea086aa9255c504fd16f2829287e8bb4d577) (br 114 (br 183 (pk 7 12 0x1695dc578af8ab93261ab23de5b45a57703850d62c4c82295e3ae15e5b4e1132619755654101ba8217a848e10f91c25786a84ea8226470986a8830d692b21820ea61aae2ca1c261aa29882cd591594c41bcc495f18d564e10b48a8ada604e12620c11a29bab2578b4870859ab2af89930d3d) (pk 8 15 0x1775ac384618cb9aa2f567087068b26b3a7a2ce9b862462cbdab2312b6a7aaf85ed672e661471415d775b408261a6210e0be708709869ea8e19a0169e8bb8f92fa2ee06e619aab6a9219a07514a0c516559434164ac9aa0069b9860b68d2b3828a6e0fea386ad0d2141869e9621aac69c2a685045699a18a848179971911fcd59991723025a4ac89eace9b9c219a42442497183109172498bb12e2f9aa1320be8a2cb8fe1825d84e8d5172af824d8b07f2e5670e12ce2ed3730c38461a620f62624384e9371592647094d0e161c5356730d475443029b82cada0ad4dd4d07c95e628c105db0e27a544b394117d5349d14116d564b91c32f632e5da6e6180bd8b05f13a166b68ad42457cac97212a23c4b8af94d24cc33553914d26252468865c8f05893a8485d5975642ec6549a95929a499aa13a21c4785f0bea6a3f9472e43845da6e61874d911761093554910d077525475dd57)) (br 156 (pk 6 9 0xac96131456457cb093a09d7156d35455cad068ad657c355573f43449a84e857a6e6282c9ab1592ecd55342d457caca6e186b080bc2516a3564e8bb3553d) (br 168 (pk 8 12 0xaa5388115a14611e6182b99a3224e92a19a2e44e83c90a5b4fd0952c2a684e857d954dc2f423cfd5bd3d1410c91860cd5bd313f4141254cd0552f53d6142745d88e815d1d6442ecad0b4991474a6a8e4d872c8113d306c89ab15ac584d82793a2b2292a394615a5d9866a828d6f17b51c07a4e986146c585b49d1892d659d6117257859d61316a698a18a2b4b085e8c59fa10a634c509b1766a84595a26e61abe18632e29d8b0c35846aad623a10e30d371aa2f666d6155d35) (pk 8 15 0x15c4dcb3b1635651db70db99abb85b5472a410ab095e0825b4fd06550d51d310cd16a30e2eece862b121aa6446657f2eeb69855851d0b9b162be18aa3ac208f51cd55241164d9591bd62c2bc625874dc4dcb52c221a05ec58bdab26aa7a0fe61c9b8a38c558422cc384da1a3029b9fa30e19ad59aaa682d49b1695dc324bb85a986989590538fd16a4d8d598608a4dcac9612bd3d0428d558424559161634186668b68bb5dc584a915eb48548d54f419cfd5056f1850353123e4b519b5a43f45b45c4bbad266a622d2ac9370bb96a324b48b48bb355490fd06293615a9b8d54253509d1aa3344356953557))))) (br 97 (br 116 (br 112 (pk 6 8 0x4e47e95a3546282ecfd0951e4a904aa2a2625054d09b1529e88a8a692a6499a19a11e0be56a6a3f41e423d631361631635bc8f1aa26c8b4f4b5) (br 166 (pk 7 10 0x1fc5d85db8e5cc68cb9a6e24a304a893959c5f4b495151c23406cd50771aab989bb46ab8b3a622723342858d24255c3358709704bb166c84d99a11e4992103b02d23cbb3542428588f0c92ec11690833473121354d96543554158563) (br 175 (pk 7 13 0x1250e51fa11e668c90ad11a3a2b18394695f4649aaa88595090324fd2fa5c86c8fd5bc23c5c8d5425514d42ca728fd1514d405a569aa9c858c9c96a11ac689ca2a11e9283948d16f34692afa1920a29b99aac85a872ad28682ae9b8d518d5653552431aa8969093176bd8b48d9182176304a116ab78bf82e42d354479370d526e5d85c8fe0ce136e39ab1c761d6f58d3d) (pk 8 16 0x21a0b95a47916a2fa1ca66815a1a16a9eab215104151d1524a0415650d0914f4d50548cd16a8692527a3f49c8105595444f4284fd1616b563292a085a8468a096abe8ad27a3f41050d4d458c988c2ab249419aaca7a1969a836442ccd08f3f5630d916f2c69b93556405623ccd192a8b1622a262a383f4515449a98a27aa4ae20562d2a389aaae11aac8cb07933428e209920561ca5c96119504151d0d6dc31231aca8c9161335630caace5dcb5872ade26e59cdbac60569cab2152056668c95458b1370e54d49ea92438454d907911e5a89b83986547f28e4791a2e4e50a885aa827295a1593640ca6c96a2a2372ac9ca9e85c44797d2a2a09fa28e2123943957b192ac92143499)))) (br 114 (br 166 (pk 7 15 0x1872f658c628b68b6a72b3862ab219d2fe6bd631bb35e126c3aae31213d58ccaad24e4ac98d59c22abda8e47851c8f68c1590295449cace0795649316742cb302b31a0f23664ba1605a6343c9262925a43cb0e47b161575cc2a2b395756462c47ac606e498bb11551cd508f15756459cbf8deae65ec2ae47b463f8aca8e2ed37037ab23161471057b30e14725cc5828b72ac8e15a50d) (br 112 (pk 6 9 0x26e1915bc3556d4d44d4fd16d16f176aca7a13d56458d6d132a08b68b69694c4a08aca7aa38a493914113555c4dd491492624f5472b42b495135314b5) (br 175 (pk 7 13 0x322478bea6e49458d3d0f391e26eb2a92212a884f4929662ce65879d9717d59c8f21a11e2cc629a34dc2c4294792e559065b462c65b4ac93d12e5ca6a2d20f22d58713d59c65d5708f16608a316599624d49d1670b12cc5642b258a7a3c97211e2b45c8b3354869260ad1f44dc7709e95a5649a8524513549b91e159264c52ec05a836c583bb46ac88482ae9bb3a16ac6859adaaca6a16a2dab4a7a2122129a89a8b4b3a5f5595456f) (pk 8 14 0x68a4a1a29c88a884aa22a255d390b3524d50d111e32c434b507ea72524792942544dd6927226ea88668fd16f5b5630b7ada4344340ed6f28e37b5aa0823ccb00308d5bc295372cc204545373145f4b94d43442ae9a9720b12e4b309d32c2e44796f26e0b96546556962c6544f4911462755913716d0ceae6b785988f5f4565374d557131056ad23f5411754f5471571594dc4ea923c85882ed950caac6889352b42fa4088f21a6596a0af5a4a885697758ca48434d15642b535234871632ce11626a564bb126ab84555951c55c5f5511595242fab1a82346a38b1b964e8a889a8b9ab2595570b395723c568c51fc074bb11551d37063537564a385f5631596341667eb72a085657d5444545aa7ab780d9471b94f47e97228e4f42d54143499)))) (br 112 (br 90 (pk 7 10 0x23c4f5610b1a7a9b81dc1b1574dc2b42f88f4f42c23547711ea0ade1021bc1c45f08b1dc9b84e84ea7a504455372845bc9b98a5d84593702f4f4036c58995044549b85088f17cbb26c274524d513d4dc2749502f8a6424ad1373145048f11622a4f48e88ea121fa4e88b26d47) (br 100 (pk 6 12 0x1a50c551ca484251d1695050d15110d13a62a9a0ba05a1464d93a334615590a393655cb1a9a8a8b08950238c5264b093a1f45050d062aa258caba9a049544ad4d429a4e94109d146504ab94d4d4fd08aa6e2e4f5) (br 80 (pk 7 15 0x1ea3a8a89473546286a8c524423a0b29e89ea6a534d504f314791592a2504364c49594f41cc4347b29253815a8e28e19c3c8a49512725344f479364445570ab9b24e4fd204212488fd2549d0b926e4342741fa1784e92a354274c5544475575bc1544e886a1229a0a2a89fa26e5351551ca30b921a5245b49e82f8ad544a0ade11517c7aa8e5488a83c8771cc27424515169051544fd51caf0a8ade0fd5bc3f4a92744dd1515114d4dc5350d314bb) (pk 8 14 0x9e95128e53414c0fe9b8acade2b2a38b970c565571468a8518e193a14614e3f8aca8ea6828cb914d2751d2541523a8b78409b212aa08a0a8e4e8a893513a13a4a820a8e5c9fa05855f4f4274488fd544585590bdac24dd4d4545a4445151694747e8b4a9a4a99a19a2545783993a1512cc7e94116d2f25842e569474342b4a7a2a25a54d51c09e4d89d2ecd50cd1ad1465c56d0b0a8eac828c9d4e42745c8d50b95845445a56151d1d051a3a9a8365591875446153918b2c22c569534c5)))) (pk 7 12 0x53ac657c5cc0aa2755f4f42049ea8e2ea2123a8995056f1491635049a93d04d4ac91ac689d0a14f4990a10ee26d5f4dc1444747513d504b915f0c51429c8648c5142ab8648a15d54d0a3ab22ae9c93d1392c6a084e8cd5243f436549014a929081793d5bd5f0578c126e59c93051093365630fd19aab947534d5)))) (br 116 (pk 8 13 0x1cf2ae57cbf82c9351252740b4a08b53348705caae28222a4eade2be38eb7aa22829f93610d2f4544aba6a5244e45a49aa8217a4549aaa252426ab790b55c9b151292505b34244246249c94745421aaca9a2829e85649b4d4e10be96f2a29e8b784d8b955d35141535310c6ade1654252528e4c4584394c68d94fc262ac85aac2b4a821aaa4842468d6f176aba6a1aa2825c86a8b90bd3846ca6a455395dc1729c884aa22e6a08af8728cd5041aa6696f545250b7ab21c29c8668668c1afab0aa28a83f872951634504b51b217d5ccb0aae9a8bf8be98358422c419676343346c8b51675043356109d01f3345aa16141334365511852e6afade1616dc7f234505ab4f419abe96153563) (br 114 (br 177 (pk 7 10 0x35e282858335511675058317510b4f43e4cd2da5c9570b6a724d4644d589296b5653d10b0cd60cd5aa22ca5ccb685dacea094d3541eade8565bd6d42d4b487f2b45dc6bd675cc544a094d6242823f9510592eeb4972172176c39771df5cd575f416a6355913d4fc59c59cd0b0e6ad41098b0e6ac59cd95456f) (br 87 (pk 7 13 0x2485288d5bcaf81ba9221257c524e11c40d45d90e0411140dc8751c0dcb58cd212858708d51475f54d08d21a3d410e5093a27a5244fd4d16b5450b14d2a22ee3156951c911251315ac2ac5cd6f59c2acb7aee2eea38a088314129a4699a2e62ac871fc2d29c8bb9674fc59c9f93d5bc27e9c93d57c2b26aa9204156421d6951cb5) (pk 8 13 0x2c9250b4acea08444d110d504cd09c94d29211eb48913445b54138425cbe9ea4c42beb48ac9492e62a2b3a164fc0bd4d49d1352e486aae16a16a2acbe8b95a41d55751c424478b98a6aae868aba625d865cb913f0d997aabae61b32e4434d7b46af8cbad61415f45ad0d01f0a8a82e1b66b38b996b2ac7f04093154426547041aa227aaf8d0a8eb48a893108b4d5570f52625a85444f08b55c13cb527455ca8976b790e2820cd595490ac96a2925657d4e42e42cd4922a4942d6aca1a9f828842d351654e4989722ca2ecd521a262a3aae27e27ed18d5abe1a364557055a821fd475bd77))) (br 112 (br 87 (pk 6 10 0x5f16f565410a951c51d150a50493553d0d521a15ca3a3a0a518a868a39aaa6820c8f14213f00d0d05a4bb5040264e8ad5456f03cad254547244282848869152744345cd09314434ad1ea1494245dd413347f) (pk 8 14 0x29c684af8f26dc1e53905b0bb172b384cabea888a88aa9a32ab081b9723547aaae2823f8264792824e852852a2a21a2842858d15f0f5366b39471fc284c6ade13522a2e4c9142ab93a2be2de418529152accd21c2dac1866884b060ae36539012b06b493f0d501f27ad9976af8116a6ad203e9fae61513641048689f99ab4a8e1b233422c4e8cd51c434a716121a65c354869355ccbb55c504192ab80f8b9545351474542626c89d4f47aade4d8634a3ab213223ab4a621695847aa92362106b48f550416f1dc1dd09172aba6a16d2748a88aac29caee1ea2a28e8cd0c48d945461c5a54d47415a6c9574d4454b3a7ab0855c9d11d364b918d19a29a6c9ab00f0ae23c23c832ecd518d18d04130e57cd94f44d41aa9e9b2a889e8f519a6ad415bd63)) (pk 6 8 0xab93a08250457a7212255ccd060c57524a3a420cd27ab189a93d2e418a279770a68ae29a85ac66a89293126a35a335411414f56f13d08d35455823426cab4f4cd0a8a6a2a29ea622be5451d3e4d9))))))) (br 83 (br 121 (br 87 (pk 8 13 0x18d6714d26aac8a58b79675451d1772ce18ab78e626251c52d4d2820c6aca1a2722646293a32448432d4b2722b20368eaa23c84845a90d32ca51513f45643246587e9e222ab0aa203621abba96a78868a596923a4c44253510952461c1e4c49615a54d167031a9629a4556714d51d611352e427428cbd0a31671e51d26ab7aa22e65dc22d6714b585393142f69a854ad213528c0d5690570fe28c4ea9a8a88a8b0a6a5a84554d16f2824d5513f4c909a94107f4f56f16707f5bd512720c523c0aea38bba968688a93d5bd6932ce1) (br 101 (pk 8 14 0x788d91732ce0d1584868f155d1d08f3d426aab90d3842743f83f90d1e26287895223a2a455cb793a70aee11626209eb394709d55cb7aa209e2d4b98608b50b53c5572de9a8459c232e1312340dcdd55c2da98a8e0f155d732de13abb8ab9772de708fe438789612822c2a685596573c4343843653121ac3a8e2f23144681e4c511d5e5610a6af23142ea3c89ab025a5313c42dacb8768e166c468385795343854743557135159242a394127a28e868a0aeeb79360478ae1c22947708f65c431611c2458368488376ece59c31972d4630ab1164d823c811e2b48458bb98718c60c9b13c3c44583096713dcf17517f32ea596914b5dc7f14d26a0baaa28e94d1714d4f11792ceb08cb9712ee585a355d4f) (pk 8 13 0xb9454544fd135282524b502107e9160d63f95626a4b8294bd1ea1ea7e9921b329626aab9fa14a23aab9c25c9b22925345353915929a11ab2a9613713d5105a91a11a848e111d3f44943f5415dd6f0b9161474868670ed23a594868fd5dd5704685caa28e85aa1208d664f525cd106719214aba9510312ac4e44e4f5274dd09a8aba2a424a30fd26a524b50b923a1fa4348e96f30e5a84688505f2d42ae708f65185a89e6883d4ab16a6083c84f3743f46e8ab1fc87))) (br 101 (br 112 (br 85 (pk 7 11 0x18aa691d27a26a5683c8b183c942628ad10a868c3848a3a294544a690d04923a5344c50d1fcc5027846ac28e82ca1a4299a26a584b7866a1a29a4f41dc2f8a14d405eb1a1a6c88687a8a8a6a8e84e4f5524204a490e4884d8b3a722d6a8853d7f2eea588a93d26a5dd6f1991423346055115129a5049e98f2feb389c9415dd631fc9d) (pk 8 15 0xa08c50d953411e4283f840ad2628dd09d3251d11d29a1e46d4dd28e1523e83d83d986598228ac8f25c45e98a5e461c2144e8a315e6281f98928eb38b689c9476742a54d1e48f45451c604b18d91635a56733a9e89c85aca35441e4d903b93a5442cd8111eaba6a2623d406aa583b8c555c0fe3b830dd528c28d575441863c8ad365351630bd27430c70c5195e1322bc8f2c6a8852c9d0c511eab8d94d51514708f564b1854959334624454a3061ace02657922a88d91155a53d5bc58c3562de2bdc3099142c68c6a7aaca7e04c8ea3353f08558d4100914650428d590095842a4ac99a1465651552c3568aa8e27e61cb39635343aa454c6ab2584a384ca7a16708561d6353411aca93d29a9f9b206698a2942a54b4c44555902a485085294af50415e8a8a54f45fc4fc4556359c29442858563455875356918d02aab2585352621b2a684d9630cd4c436535163534c50d929a4d51d55d0d)) (br 118 (br 134 (pk 6 11 0x124f563534a38534c526a5b5570bca9a18ab6a962c21830dc4ca962ca5b45b57551c9f93d47414d484c930c2dab0860a623065dc025632ca18a5d4b79772c6595574d49f8a596350509) (br 183 (pk 7 11 0xf1212a88ca8abaa258535004a125e462827478aa22daaba624d8988c0a6a2123c5411414fc9e84849d19a3c55158c24ab6843a824f46247883a9095d5510519829a8c51091094d4a393d6543042849d1465e98627e19a4254114b4c4306a58e996b0f968d574d577) (pk 8 14 0xc365cb38a8a8e1835954f0cd16a29e2a2cd9462424e48d55c494a694127a4e4a88594c2aa21222d4c561c54446aaeb18c194710950460cc096b03a91a655572eaa48524b54e452459d3129e272b18cd2eaa681d5852eaa893a1220852042646498a909750b39924e8c10438fe4d44d8c52d414626ca097a0811f42ecb337428cba87532423c4d96a01262a1216b1548489289ca6a4e86489e8a323cc130c16523d4918a27a5a99ab08ce941272272618cd29a4f458d3103ea165349e885a624d925125056a4a5e45d4c947459caba1203ab0ab396b4c423430acaaaeb1aa231a142ba88e9315cc5342f458b1a27a5a86188d55d63151098b3aabad623ab0a6a1351e4495510a68f2b18ab9510c958c545354c46682c5490c4aea58c58d514d509314f1))) (pk 8 13 0x9e88486eb1884a7e27a5883a81e54d0374755102929882ca723ca9a6281b89cad65bc3f852d6f28c00cd1851ad623a315971595bd574d4c309895226a06aa893f56428c98a722820855451d424bd05e8b09925a8a69570abacea88c4846aa264a4a68826d891392ae8589e97a08e6484d4a917517507f5045293530c9d1310a0afa4f4a6a164d4ab0a69594d42ae9a85aa1626a5ea62091504ac93f2ae10b2f4a959cf1374f508b26a07d4945a935474494a68ac8c54d415d6f07718a18a4d9567a82c6a68cd4942444e81ba4c94d2753121a9a89282044e88d2ad351ad0792aeac8aba9e03f1e563534c509e95231400d35189099314264a59574d56f0aba6aa683c4b7a6a11a274b798a559ea619113641ea549211352d410c61468aa24fc062a093927e5a95603c97958d350a527a14a9a84299aa88505311355444f49a902b7961364f9))) (br 97 (br 112 (br 87 (pk 8 13 0xcd16f47429684854ad28685185199a26e9c96904e93937428ccd5342445bca31615a51d0a321219a2a569434950cd051ac2848205615a45a4a8a9211a5a498a1a13a3354d08f1594dd3931452c5c4b58248a3584b782ec62cc7adebd8c59469baa216b504bb8568a311eb0a729a8b38ac9634dcf50a7b6251c20429a2c47914247ad20a89ba234990a123c910990ea2845ad511371eca34542cea694f10b2cea88bc9350b4acea68b388aad2a78c291551d0d01aaf25b46148a823a6aa88614b98c2af6b488a985545475bcfd) (br 164 (pk 6 11 0xcd30a2ac0249d4745ac32eb5aa219ab4a7a2725a54d1b219a2a2b08b5961274768ab969534c51611611875ad510d952c364b0aae9a80249d09d364f5) (br 98 (pk 8 14 0x14d26a9c84c8a1099244c384c8f237ea8a2a11526aa8a1226e26e9c89b8b907311e2e4794548684548f004aa24d53714b26a86a125185e93905caa28e8544994d4584265311094d50d0551611514dc79534d9058cb79575651521217a3453914d21204a9baa6a72b384447f0b6a222e5571221922f4a305987e2044a8bd4742c204823c791fcaba9a17a534d901b4d5510349461463d8564bd004aa284838a7216f2555723ca12740ba2b428c8ead23655115156443531169534cd) (br 76 (pk 8 15 0x10d15729a262a88750a88ab9515bc8e8f22a2558c291d1594341ad4d3249d1372ae2a2558248fd324ad0a8939274dd4d41465087910d1d428c6c8a9051ab2033142b1a9a8691a2c21a29b90d3743749a89aac24e42e4c4a7a5644dcc3a9a11a2a255cac9ba5989a94d051aa24e4dd0093259d0ab02f82a64af227a56458d4d4349d4544f446819a9a0f2508bc94d18b2de3987f3f458c8494d4344547e8a6a1a5481e4dd055212408535154dc869464a89e8234792ac5353708aa6e2e4a30812a45649c86ca7a27a2ac6ea6a26a34541274f5) (br 197 (pk 8 14 0x4748f08e92a1721fd3513d23a31a9a95aa883fa724441fcf504887f23d150a08a6942282544a68f2bc8025512824d4c909aaa25c8a58b1aa21ba505674e4fd0670b4a2a22a4883a85e9563f91e0ea5685bd693f4cd0c7a3a05a51d29a3f92a1929a8f52b42741fc5056d2d2a589a9411315a54f04e8fe07ec3a9a7e95226a13659c26d6953402e59c7f0b95a54f0c3ac65bcb4a9602a30e9aaa227a0ce8aa226c8a684e9352c25353918d26a2f28694d14f5c46fccbada0d6b0a9622a0fe254790674256900aa7a1fa5ac13ab380ab2e3f80aa6e4a8e780aad602a9ba2a0155ac5ed374d55114b2721daa885a54d29e2c25ad5114d52c951711b129a584b5aa29a89c9eac38ac84da9627a19a1ba4e96109e8be7e91d2543744d80a89b1a29ba2a13a2843f4c909d3745682e86495a9b9874d5515bca3) (pk 7 14 0x1374f43b47514d0490093f49d1b2272ce8ac819a9abca2a1fa4e44e49d05f2a4534d93d410928c55cfd09d1fa6c8f213a5587e9ba9a86c96d0955a4166b6840b3a13abc80249d2ac28cbc9720aa324668a90a12745592aa88b488aaa29e82b47e8a31b2b78b8a962da2e5570c953d3529a2a211e668a913a19233a848a59475a58516917628c23cb314f29abca2a22a192aba6ab088496927a29a4a9354351d)))))) (br 108 (br 122 (pk 8 14 0x1353f44f45193a4dc25c46972304288ac8b89794d4375410a11591e53d1751952b29892527214b495411594f405555cb1ab2055285714d4f10a382fa965251d05f4f42354124a0675bc27a2f9796fc55d254d49d16507d26c4f4a904e94a604564c69429a89a98a9b93207917c358a394159c5089e8988f21414f52519a4d8bc9370a129ec38acade0f63744ea964e53511d049274c507f0370e61fc7711a36a1ba5d5674f4a384c5712825954b3f427a508a59fa13a4949b304ab14b07e91a1fa59d9519a19a51aae10252452ca95d41e4548c51421321a254ace1524d52519ab1859d390fd5d45d54b1250399e211a3f9fa315631634d4609561360fe6057b0a3314305354dd4d) (br 120 (pk 8 17 0x1f82751d04ea827e97a09d4743f4dd01c51d5440fcfd2f4990a59572a27e8dd1512741f6b88a5a1a2b22d65840dd6f544545370358beb197537421aac8ce8fb1954c5512749915121a1326e8544fd274ab0248f8942b19612a24dc5446d4fd55d4d0a68aa1591c4a6aea1fa4e84c89e975187604acb521044bac63022ea7e8519596747d87e8994c5512f53511d18b4d403a1f88102d2a29aa9a2a22c6a69470351ecab0a88cd1ec498a086b1f64097a15126c4c45c54d3f42620faa69fa0d60daa89368e86e9510ca3020feac8b1aa22a2a6a620be7d8a69429a932528868c914d4d44d44d49d2f4284b18a8a622ce9c9fa6285a4a5a3a2c29a89aa7a0f629466a8232a4f455ca8a6a0faa08a89412949916729e0671ec628cd16955d6353525) (pk 7 12 0x30ea88a09511714f49c8544994d49d09908aa9e9aa1a2ea0be9a9651352ea5954b28e167294b28c5a6a2ea98aa255861d6318959c274408730529023f9561a12ce61d634354d084931544ab898a722225049c9fa2ea17aa3a1a0b7aa2aca7a27a2b2a085e8668b584dade5eab2a88ac93755d250acb2e4dc9c8b085e9594dd574d42ae9b96114743443531534fb))) (br 110 (br 126 (pk 8 13 0x21a9a29a2625355128c52cab8aba6a03d2ea98aa21569e89a8f10d4ac686a9a608c68468b3aea7888aa9e51c3c54d09aa62a895e2a217155c5c54b1892ea53c65563545351712ea29ea5951504052b1a7a17f0c561d6329e55d4d2741635c45d5311514f4f129a27479058c6656d2741422751114a14ab288a84eb0a595632ad5116f0cd2ac1d4274ab2e2b690d03115eb2a820a352c29686a9e544aba6a0c3a9e30eb1a1aa69922a25044c4ab82c9411a2b1a9a09944418a4d4c2ac65b54d2744d418aa8824a9a5d8a58d3aa25349d2ad39) (br 96 (pk 7 13 0x870f11e465c7d09d1e29885e96514d254fb14b29a8687696309d484ab895151594124ab9ea858265711592f42245d9562a29b8a8a9a43423aa894f29a5645344c93a5842853721a518911c116603d26cba94d1d72753155d35) (br 76 (pk 7 13 0x368a503d17b65c58d6b14a9a89894b2a226ab58d11352a2488a68f514d4d53922a00e8ca2044d47a8da344f10f526a9c9151e445452cf121a23a45479424a31151151413d48d0868ea0fe528f542c2b2ed9511591ea3c8a78a8a62564df8f55ac52a6a3149d0f107889d22a3c91a2a24e48a84e8f12f6b58a54d4af) (pk 8 16 0x65c3718a06e22a9a90b284588869153242125093a26a284648649352741bcb11e4284a88cd22a1da2eaac93ab581b4891351124e83c47528426a454a12044349a8849ea6483c56b0f11e4b11a2b888a90d01515e1e4848b593a3f88a84089d1fd5113129602ac59360ed484aba162ae4546c4a59572d6a8a6a438a88a895717552c504ac942345092f451c2bd6709518ac38c3b1a2e629ea39675d43c54b05d5593c55709b9921f6acaa2a68689410753b421cb126a0b23444d46893a4dd4d0951621353c4a12f5390024791924e45c50928c654a089ca9a2126493a2bc2927684aa12454bb0f12422426481da35aa20fea0a120f52353959c2ac0d41e4f5274424488a48f278a620cd11d544c91614242624e9094e4fb0fb09d4e5352b4055ab2a899a4542745e8ab4e511)))) (br 104 (pk 8 14 0x9b2922c6a08bda3a1674e53d16717b52c2ce548cd58c23460854ac63355753453c4754b0fd1720d6518b3866b3aab85a4ad3255127a11a4f4b3859d6f27a7e94b0fd2c615a578cd5a419a7e82fad21693f466a9ea8a821ab5ec28cb48b4aaea8a9a928484f514d035aaea8a3a132122a084689b5350d0ab0358da4d81b48f5452529416753c2ce519692aeac8ca8a50beb569cac61675655153408f0f6b485489158caca9a868b882b4468a332551027b562aea8a9a9298a24a2723f4b6a821ea5b5490eca4aa88305512725c8608911fa9e88e852aa24f45453905293aa4b2a0e242c4093717221a6484493710243432b2a04db4e52d6f05caa2aba4a19a2a46492a24211a9c9ea43828c6d1e25e8b38b6a7209cafeb6a960f128d570091fa09d0d53917f3249eac60f14f551534ed) (pk 7 11 0x10b0a32da2ea7e99213a548468a34242a4194b2aa2a48425b916d4c49e8d68328796e4d0a9211e524548fd504274505751fa648ea08921c1d55127a1511e2b0884aea0f288a92ca878890ac24dc7e89b9522da55d495342a4bd))))) (pk 8 13 0x4e93e13a424668b293521c7e84d9826489e94d0f1544484a8a622824fc5bd514241049b8872bcbd0851313f44fd772ac5345bd511490510f121d514743e415c8d1922f42145c91d0a6aae9890e28252577334ed0ed1571568e88ea123f49c82b48721a0fe2b2525772accd13d27226ea689caae524a50b5aa215a3f42a27e9925dd574d420c4f53f2ae2c28e89f9572ee2ac9ba925a89f95711d2e48696f26e06ebb88682491a09d59c869371bc1bc9c9351c426ea894d2b4af314e10b92ce34e2e45353f15109f65cd38a8b8eb784d50d070a1a648bd0e11bd570a4a125653726c26c9a8e107eadea093f13555c385495dcd9)))) (br 121 (br 75 (pk 7 11 0x7c52cdd82b9ea47832c431ad27e5989b1fabb86588f6ac3f4bf84fc4117c930a0a72484166a8a3a1512350914d05f2e42d42347927e59926b38848cfa82282b388aaea282a5858ad21415657b048a12a885f5213f5470b90ae2c23c54717707a9722d5670f516a3c54732ceb) (br 106 (br 163 (pk 7 12 0x468e11fa54499030ad23c4a88b69693f5410b4a7a1fa909490bf8ae0ae5fd7b56432a8a82b9694f4e12d4166b68ba96d2fa628b382e44d16723d6d16f11e11ebd93632a70a825244343464797f59459c8d4840da64d691462ea32ac1acea8a1216d564614709a52da0c55fc70d8f2ce1871e4c7a1a0836cc334e10a13f423c9b64d4d16d09b3f541292b48d88b6ace2ce60ca31871dd64cbead25e4594b497d179504fd5454f) (pk 8 12 0xb3306086d58a0ade3f426c7e98353c49422c84a92212a88b68e9b3e2da585c752c3222b89c9791795a59f4fc10c4754d2c2485730912a228d4f13f2e6d58928264575241322b8b2a4aa58bd8e1504a7825b56bb8ee2d22d2928b4a7a29aa089c88ead24245a4b32ee9f85c8f91c22f28e846a12a88478a3196a78a68d9a7eb984245709e8ae315590b900db9e5ecc999b0b908b23c62ccd89eaf6598cb2045715aa8ade29a272b694f08129e14f61d8b14d27abdabe121234234b314f3755106d166628ad24d67)) (br 112 (pk 8 14 0x14b0430432be868e38c0ae6b08ee10e4785847753c4344e56105c8ae4c8665512c23d54105988aac2a89392828482b96a156584474b953d6714f14f5049c8b4a9222ab0aee0e623c585776ac10c336ac833ac4a1226416662a3aa893d066b0a3d47ea82b3819c475dd6f0868ee21a584a5a9e21ad596f1fc3f4167315090b91675854f0dd19a0992d56f19517a29e6e96d58559454584a786145a595334848fd5043f46694b4c50d1672820c22d5694f407e5854f53547) (pk 8 12 0x3d48a89294f3f41e2a085c9ea18aa680dcb945547103ade51c870a09fa2e259d2526a28e5c83152526ab08ee11e15c43811ca78ae5bd770b49390f1272628468c55445710e24a4f4a084f45766d6f59c4844854d00fa9e8a93d51ccb1492724c447498aa2196b388eade2a2a387893926a132565510acaa26482a4a8ace1e2545472f54104d8fd18aa38872d456418a2b9611263163f42749359c2fa8a8fd51d5102b8ee2620aec1aeea5a9e6e8c697b1fa5440daa88b69fab38146b39471faa8833a96a78438588a494a3e5472d4cd)))) (br 101 (br 163 (br 112 (pk 8 13 0x11527a22aa68b686aa3acc807ec3a822b2688c30856ac1a22b8c35dd0d03a90d33430cd5047a1a53d150c329e62ac21672ac2accd1492b272847ad211e2d2728f55053f066ad216d504e53023d48a91d1695341468a88ead25e45a5415854b0528308d118666ad208d0c19735a56d5042d2a0ab2729811ea06199a0a52ace509b355694f4434b3852ad2565155bc10a8a84299a3742151d19916d36ab495906f39e375673545a4628c389923ca788eaf229e1465a51d0d1535675845043a668cc316d345155bd51) (pk 7 13 0x9087c87ca42544dd05a8f51873550b14d159354c5169544f11412e61a3544858ac9315bc4c4aca1a888318a91511a32e6a08f519a53d0b29406c478a8973296558b48468ee59ca782391e438a893210d52c29686ad2a6986102264f9055a82524a68a6a1608d56459d4f544d53947dc30cc529e2625e46294f60c5056713d2fa0fa5e42c4c55845348e9e22b8594b69ea186728a8a2a1f230d3d5bceb)) (br 75 (pk 7 11 0x9c90b10b24453cb3a4214f11e6a89284854f15f2a2b38b4aee6a8ae0488de484d52ec4245354f2ee859e229e11e7c8d50558b93e4234d515c5249f82f88361c21c62a9e23d0b0d510e5d9ca08906c3e4478f629e2c2b39162ee4d8325671060be4d97630ceb) (br 179 (pk 8 16 0x6343ac70ad20689c23ad692721e22da6a8689c2b1a9a0b09c2b48548989c2b1a8223a594a696d3022c23c4728469aa22a70ac6a782ace11d62626e84558909d375610c53c44f4728f13555106e9610b523cf91412a26484f43156958458ca0a1a70815ce10e55f43950d1e24fc4fc7091e3b8861723946e819a2348f4544749c9093145848e9722b20370f2b4a9a11e9fa1a7088a87710e22a708dd141434344f132448429e45b860f24846301b4468e522c318f15a4125730dd48457354bb08714d6fc65470b9e0aebf8a09395dc4c4b094114f282264504e129a7286cd7d0c974ceb0ab21c15ca6afe282bbac60dd3e470ad62c64fd730f914127e374c9084ba670b363f8b999b13d19b5653f1590e160cb987087099a3c4baac6a087084389924a758708d54245953107f1aa306b692508a92563c495833ac90ac61090b92da8a8b0a7a7084e9923559b5456f) (br 187 (pk 7 13 0x2168496b1611e23ac7096952483c3e6b1b06a080817ddb316d67cdb97f0a0ad221ab693171d8352c68ca58db9c7376c18a4886a7e85956189212356619794d40c672a6230692868d254fc5b4584585ab71cd1a82b78156a09c22963e53500dac62d2a4878a96212494a0ade2b87a82b9695250b0fe1f22be394570e52ec75850457031a82b79c22923850b1dc8705d90e0eed99a32960e38eea5b066ad4f) (br 67 (pk 7 13 0x2cc5557ca88e51d61ea3c43e4eb11c4e411c07d6158c5854b10d57ce10759f211a52c2655f3848f0f10ab39470a9e1ca1ca3c55109eac252ca89c22c652c1ba648c3544056a89c303806cf900dac20aea894b3846309a92174c4d5a33560471d69a9255444353f0770e3ba6b1a7aaf8318d1abe47ade151116708eb0b4a62a7821a5bc833848f2ec27a1425b55107721ab194d3940ee728b4a1a3d4e10e553d0b) (pk 8 15 0x4943153553c314a884ea6a8485a443176146a89354745044d4a48b7a82848e38a335642d391390575245954f484f516b13126a30c58c84a824fc2cd3d13527aaf80daa2b78b296102957c67d6b2e6262a78a093d2a2b78ae1e25d9ba0de2ac2ac6a84f04728c571511ea18ab18b4a9e8581355f10d146859860825d9ca282116a69492a270c47411d15584868a0ade2de4f453d150b12c2a68279994742c2a08458c35350d5a42be8688f16926a5044d5515bc910ab2d653c42c571515bca33842d42645187923c5c829a7894f18158410cbb15cb79922d208f1056327e0134d48a93d5bce101b30ceb)))))) (br 117 (br 71 (pk 8 12 0xfd2922928e8bda7a2824749eace22a22aa889c838aa2b385bd1524a9b9f20ee24a272544d159c22a49a6e6283b8bb2de29a0d65a8972deb38c78b1ace12a314bb1510c55642b29aabeb7a6e0fd57cb794b0fd09321c2396f59c4946292e16f4942ecc54dcd130c27457cb19614f44f5150b54745854d08a9762beb798614d2341549fade628b781ac9d1152144a8f23164e48a91d0b12c29e96a1512728a82356147411ab0a9a6288483fac20eeb7986b385d8791ab2d41769ea2a5342be9e856a6a45410cb530c4e49a86194f534c54dce1) (br 92 (pk 8 12 0x9728e2c41ec4294704b86e51c9ca6e5e88a84baa226427a7e96211525c20d251472a24e4545253f451c788970d64d8889f65e9a215128e7285e96d4541653d13913917a8a89ca6a629c20fe2341ad1505f3d407f27446aa24fcfd062b0e1fa4189b1775fc26c7e8be11a07b544fd59c9706b13a13a428289461514d4e11321c2568bb828c992cea893f3f4771150268ee5687a91506b49479c9711526a4997a05e8c5595511650972f52516f29e2f2afa6a7ea6e0e159c628b69ea29e344bc853d65484fd51cc9) (br 112 (pk 8 14 0x9f8454a693d1f61466483598a2b872986b388a83ed8359c870c190e10e5d8b193f3144748aaee062aa28e85aa7a0be20c5a8dd07714662a2ab3ac20c628457c830a31763146184da7e2f2a08ee13552c1ac3ba82bb830d1d0519a20dd344994544753f09f82b8e5564d116330d3d0fd27aa0aceb788a830c8159c34456ada6143f5790ad3145447e8e54c434410262a2aac872a8210213a61a7a16a11d204274bd454a684ea7a1025349e8418b51513751559cbc82b5510815343e4ac89d15128d153156151c2a2062b56af8bcace9ca9a0d129eb08ce9320dd344fd1674e418a689712c2176af8a3acea6a2a27215a5d80d8ad07b1362b85697651cd10b7b161ca2d4ad30d3d0650fd02cac6282b79153741ec544b0ade08eb195a6486e8ad2ec2542f2b78bb2b4c310914d4545bc324ad544c54d537) (br 114 (pk 7 11 0x13a04bb064e9373e4124849412b20922ed390f91255a4125592726285bc6b26210aac9392044c4ac93a5e81dcb510e05959c5dc5456721c4b86296751c2ce43ade4e8b49632ce26abb8b28bd9635f437468a8226a3155915957d6f0770dd1ac629761515ed474dcc3) (br 110 (pk 8 14 0xbb0932de2c65bc7703badebb83445917b03aaf6b78eeb38b38fd11d544164c551c2a2504654afa7a535670470671d44c823a9aa3835823ace4393a618b691118b2daa088484cab28a8bba6a10e2a2b0a9a6481ad5f2ee212054a7a6546b16f20c0d6c1abeb390e2b2242b3859d7529aa88c551cbd14129a0a6ab2468a68d122a4c8a55443ec4f56f57c3ecaf97b0c158c195151760c48d6c5860ab2b7a6a14a162238528ee628688565515941dcac8a91822c653c53d5f3f535001d71424b2935454a69922b21e2635410ba8914d4122518c15646489a8bb18a294a90c14f5512124848a8a695109357c5d8a8ace315392f537) (br 104 (br 155 (pk 7 13 0x9e83893d09d455510b526c5a41222caf23ecfd092a125649c98a0971042ce2c9062824f4fb1151f64d81b98a5d8928928f55042b20da7ab78504fd05f4549e88a98aa38a794709b1912f5411ea2a28a87a8315694554d0bd05f59c2f4c509b2f62f6a8a9a929920792fa4e5150b39265bca3a7a136929f20a949457cf51f6314c3) (pk 8 15 0xd5b16a797f16321c494a49415dc2f43f4c90993e46fd590a8b06a0814a629922c424d59534186a88b54f45dd7d59c2d42d4474bd13a1951502046359c6188e82645eace8a9f232551097087324a913618610a5e83599210a4098a2a2102494990b518a5884949d11d2d4c915d610a32a2484b384e8a884eace8a8205c30c915cc527ab0a8e06e08ea888e87aa827e87ea7a0632c41d4c31924e83245f02046b2c44741d4a0892ae24e992b38ae24a1922c44e90616a13a41ace43ade27a3f42724ca9a29a5484746b29a5dd2506b2946284e4fd0f528ea684c96129a2a2aca3a1515649c9474f4bd0458ac8a559cc51ea1522ce7a8b547410959d5129e52cb08b39614742a23156753525324f1)) (br 155 (pk 7 14 0x54407728d5127407aa895a15a7a82b55145458c8a8235255440f2a895a9a86e4ad1714d48710924a3d42751526431458cad1ea15a8aabe17b1711523044eaa29281ad512ca8a81b86294a1822b5811595bc53cbb4d4294af8b0a6a4397a0c553c1328a87d82a9363156554410edc8bd29e9286056f2c62f2af94f4d45942856309b2c62ee26d692f5413f459caf856b0256414f314aca4ab48af9671675446a5690a395a285814554d) (pk 8 16 0xb08d658c3d53f2de0fa3bea0878a92bb8bb83065c52554410d41183534f103f98354430666d51475611791154245852527e2c2a0adeb38219c308759cbb8d59c31774d43fac213121ca08a5aee1615443d47ea82b3ade3b8504fd151474a68454b6a1209abc85aa625945b47ea82b78bcac2a3811d5f0a9544504a480faa2498fd2ee1ea3f54707922a0615dc3ba6a3f42a54727497075151264518518504fd2656f2c22c22ec23a3f4995bc9f0991412b215aa79493c4495610fd275770bb8ae4b87a9151fa22a4e8bcac2a393629a29a29e535252627887d84ea3ab082746b5bc0ae4084d4f114f3f47514f0c358c21567059186306b3ac2a68ee2ee09d07d6103516701f2746b62c12c4d8ae4b8ba845890a9ea68ac840a3ab08bc8b88fd15c144c35bd4731428ec18a39fa1fa3a8992be1522a2929151152827e90e11524a2827e90e2b2af824ab391521d8b274a1)))))))) (br 125 (br 112 (pk 7 14 0x4e4434851ca3f4478214dd17b314ab09f868ad2868b4a9a06b5451d2722821caa89393f4474534e514a4c83395ab386ad1d16d504a496f0e52929faee26a23a4d56115929a10aa783ba7e8689a9721ca4790e29e2b2868629511594e54d05bd593953d1592e257cbda6a9b857c2d54f58453d0d08f0ad1dc629762d662c5350d0e52ed6705d8d6bb8b49391e72ed3709bab2159425410891460ce1cac5ace3125a4729594dd515bcc3) (pk 8 14 0x1323146489b8a918a618648f914f2ac3f43f54f21c6acb78a4a7ebb8b98a8a3a14d4844e8c1ade6488697a156608a79fa21256ace2b22126481555129e4245697a9b8b58585731512be5d8ee2421565da9e03aaa20d69c8ac81acab4e41e235aa23bb7e2720ce608ad2ed670609675641c362d5153d372ee12157c564ca98b59c2f6b3a7a2da565412ee27a9bade619ba0c12ac5c8669315bc26e6e89b98a5e8989490775ac1dd5f16953c18a5b54d29e3cea08a683c57b2ac2742cc7f62d5114118b5343c4c5ab29cace0ab505770b4abe2ee5da6e2ce08a18a9b97756468c9e95157d6f30ce5)) (br 112 (br 163 (pk 8 14 0xa09aa0b3142478d1262868388ad21a584584d54f430e5cc2b5ab58423d0d1613551d13716204798a66ac2a6810cbba1a2ee6a9fa2820de5850d058a627e8388fd0432b4b08d54f4372378d5ac22c51d16707291eb68c496d475095bc5844249b8d5ac2bf8b08c4a9a444534d50d13f587161051354284fd5ccbb8d584353d18f2cc47ac20f22fe1dda330223d595bd150d994d5a45847e9a35b4b88b68a696d3025e5611154dd8f00da2a4742e20d9fa1a22846288f1fa3f68eb56b788e8fd59c2cc35404698b0a7e81b8c51691ba63cd5474a69375ed51047a62312a08f51850b691e98a1a17f5b4564b6aa28a8628b6aa231e312bfac28e8344bcad210d5a4d51811795fd615354b) (br 155 (pk 7 10 0x11527a2ce5dd3913d58c4d4b389aac6a886283394227a151244d515f2b47701311526ab191e2d22eebd8be5d83354d0d52c29e82855916957c6045cd590b15a54d4e42f6afaa2858b4814284a6aac884872ac6a08c28e51aa58c73d7b15968c2646a81fdc368cb1a2a36203d6043545688f62d7b06b28d355456f) (br 179 (pk 7 12 0x5a45a54d1694f4424cc9614e419d5114f109545c30a10e50b123c509561fa0f6245392126e90d099212272424dd14f2d4545c30ab29e4e59916929e868ee0773d44f50d1fdbf055877354424235512726297610916d5644f46256d58d411890fd63c1ca3553d0b48ce7eb1613d19c23c3f4776557b5456f) (pk 8 13 0x264264ab1093745a89e862a9a858469762a22d6a494129a06f5a54f70c5a423d510a12ec5b50b6646041e4c50b523c4e4dd03c8911166297642d6101adbf216176a0ac622a42c58d3d57c2d235a9e868d19630472d20de7e8b6a1621651aa221208e39563179545415bc1dc868a896153c4342d56152c5a5730770cd5841dd0d0988d60d6b495153d0b06b11e5d8b180d8b495a28c1327e8a31dc2ec8f54426406ca88ee23d4108f52d6f21c4545050d05f2241acad0fd0493545a50d10d42c5d9422621ca9a873c5f5056f1492de5981fab7a821666ad4b06b5242d250a9e438ac96914942c5d83f50b2ac6a48aac201f176a0a1a04758d6f1dd77)))) (br 110 (br 163 (pk 6 9 0x2b22e25954b29a1673c52107291a1ca8aada29a11a558a7a6e23a29ab39e2a882c4470371dc888ac9aa6284c52102cada26259d4f544fd) (pk 8 14 0x2725255f26a3f4564a5afe242262498bb53c4e4628b193d3f471d511652e61eaaf8fd6ac58c81cb580dac6a881e5cb52c5449eabeb787e8314f13548683f57b2acbb1392c601f0fd4347f6ac0fe559762c6356a5adebb8ee1ab504a494b14b5bc4d47e8908599fa28d6f09d0e649b0e53c3f4156a894b07eaa24f55f5bc1fad5aee2ee5d8ee438df9211561461cc9317614a3941b490abe2be0ab395512c63f8b684c87a8e54e54d0992223c46aaa2504fd1ac24c4447f2cc1fc3c5511110f1264649fa2cc871730fd0628e6b18394ab0fd3c551055a720fd2ad630ab5447f6fc4346a81b4c114d1927e87f2acbb1dc0476544847eb1e312564b287eb2a1e2b88c381fb2a43b160ce6557b54406c5f4649512dab19731515ed415bd670afa7227a53d630e55444f4629352a21353c45f16649806c9e9355643169aa822b258d515bc1cab18af81b9095ec3f8ee0e52b45f2ed37)) (br 114 (br 89 (pk 7 10 0x21aa68435f723c30e8584894d51c3f8ee08e51c4790e0a25349c9510511fc2f6a8844899182acade17a564a6a8e9b86a88594726442d5f14710b28e4790e0ee0ee4e55f07751d372d44e4a8826a6e2124784e8689aa21252c8f51c5fcb388724c97) (br 98 (pk 7 12 0x28d350fd156bb89cace0ad3c44684088d272b3a9a0a31fa588aca2203723c0dd592f428ca88868f15a43f4a9292a6a8e0ab28c09a5e851a9a1b8bb18d09288e086a8834a6aac8ac93515926aa8a1208ea48b19592122c53923c212a885bcb19512ea478a35642ed3903d8a35654d1dd3707b1fa21242c2f54723c97) (pk 8 14 0x1fa3584e50b1595bd3716d1fa2be3f5392deb38b393122a2625354b1faa38ba84089226250509292092a693902491a1492824e48d2d4990bda16518859822a47e92a17a2642f4a68fe0feaf87a8b1a9a4350b05d90213d1acbd2a423c17a2389890d5354704d0fa212868a49392d22125191e2ed3710e15f137534bb01b1323f8ee4688889ba6a1411dc9a9092722d6a49321aa4d55f2d4ad14d0a35dc17d470992a243853c67086afe53d471391392a254ace0fd1ac152b48fd51c5f2ac2ac42455ace2a2a391e0992ac51c7b1462a256468d4d17b2de5591e9b8368a91513f40aa7e8848fd2ec8f25cd1))) (pk 8 15 0x1fa58c58d0b01b5bc4f442d351695353710b5dc1fa338a8adeb382792e29a42c4f4fd2a2a385346727a5242f68eaa21dc0ee9c9092345350b2b40ee9096716916951c51d6753c0eeb3ac60595a459d393f458c1255149429a3b8534494dd353141fa508b309aa9653c5349eac65acbb8ee25c29a315390908ce49ace1e757c9a8a688f3153715f18d5dc0922855f06d565371392eeb1a162422120367ea8224215f1dd7752d6f06d0b3ab229262a423f5473d4524564595370653153903518a90851d211674e4fd066a9a29a29a9c9fa2165192114d0674749e9510aca9a2d251d3d42c5bc4b8b4a8e5dcfd35428c2166aa9a3345344dcbba1628254a1a1512a51d2945a49e829466ad2a883a8a52a44f4a896f2ee7ea4a21a14f0d47a9515344b8a69254dcc53c4d1)))))))))

set_option maxHeartbeats 0 in
private theorem part3 : ClosedState 279 (0x8000022000300000080000000000000000000000000, 0x882040000008200000000000000000000000000000) :=
  br 177 (br 99 (br 112 (pk 6 12 0x3f2ee8d914e8ea5e15262464886ab24bc2148e8d518ab487686a98612630ca733430cd953414edd8b10c31b2aca92162284344c50d52d66e84bd4d3b5391091860ee30c47a5e1095652912f29d35) (pk 8 15 0x3042e4b10bd30c294598c335429c5d8478a730d2f02f89091e344484b335462a9a2ea2e49c85298626a6a8a8a5e535250b90a6a5e98a1a14e0849726086192500f4bca74d4988539251a2a6a3a24a25e6290b33449429d351252a43046a8cd31449429ccd0cd1863f8a905392a9a9b27d81643c490986a69310d29869c84c5595940fc41a5e1066686192f4d453498878a72c880786998642c30d2f29cdd0591af5340751f4c14d45449a8c13ec1f609660a6a5c8565490d55349a8345f94bc3ecc14744bc6081f8c14d40be3f935374c339c61431492a720f1614628699510d315278986a683c5250b93048484a8c1212a483f8b316729c788c153575060a3a5d42cc34c8f5342d4ca8d52ca9c83f95118212262a622120366194e9084285281f9512e45a91e0ad26a479860552b4548b52ec29a2d6a89353744745c89aa12648b52cc23ebd89a98653a5e0e25445489897231430ca7334ed)) (br 211 (br 154 (pk 8 15 0x63c4a4bf0f131eaf8c7b72b683b47d97e1f6e39b96244a4634b15c42b4608f50f51e2948d09292fd7d17110917e3ed7d10d6557307d90e0fa2e2584ed043a4a7889294a35421ccbb123651d1d112e34c5c51d08742cc48d505696210ec48d53946c85cc873b50905710f1aa304e70870b1494f111d12932ec4850961354ed2e57512907d1ba47430531312cb8454709973545b8ba86ab3a435090e549443478886b1239d955cc3856156439c6a90d0f55f401e728e10df99678842c5d9e2435950bb1aa76872a4ab98ca8928c49da5c8e15852f) (br 164 (pk 7 12 0x789da3544240ae4799a2525fb3e31257c3c4f5484216624624d53d45b46bd970bdb5eb88cbb1276aea30263430498b1218a738c69c23d467cac8c499531aba9ca26248435e87aea3d429ccd3c4242c48d78cd5d41e2bab1a6aa9a18a1ba848cd0fb212b0a2a0b13045e5210fb1eaac8cd1595851d) (br 159 (pk 7 11 0x848608d53341da669e239c3b4e10d52ce1aaba8ba9912c4f50b925e59c3542c4e13947a85e4d54542c5254e417abc88a99708ab22c699d4343d57507a8f15e51d56442c4bcf5171384c48c48949ea1914bce10ed3356d0d29c21f6ba971129635675343349c838559454334788d949561) (br 156 (pk 8 14 0x52b3e5f92f2426286957932eaf8294c516625e5a9aa242788c88b1212384b38b38979673122c509059384d50b13c4e51950856246e96725e7a8625090c539c59ce10812b211e5e4ca9c2b085f4e12e42da30ce51ba11a11abe8dd384d5454424948b08b93b4b38b384ab7e17e6a90b5f4644425291aa2fa7896233a2123557d565251d332259c70864459967394768dd17d12f5b4589c22da322b39ea6a85f4c8ace32a738ad99119159ce5058ace708c88b6ace7aa5234a1422ccd50478b1624c798a34aca8628b3394395311590c359cf53c54d) (pk 8 14 0x478d508f4542e45b466a2a708dd17d0952e46a8b097d5b4ed0b91915e4afa4a0d55f4e51a532a14a2146aaf201f6556117907691d5e5950cd5c5253c41723c4c7959475310ac9ca3b46688a9c23127a8294d11756547d8548ed1755ac7da620cd31434297aea56d210a5302474648d9494f116b1f61595446ca3a0a9544214e522a2c4e14342e66c8c688a9251255457356422a1e23752130c708f5624d50c11751591cd5d5731c16445f44958d19531ac8ace72821d751675640d69296278856856b22314b58728c53b5311590c6b225d4ac8c88c6a4ab39ca7a8c88c6ace7085d4d50608c530c5cd253946bc618a73840d6618c0a4a17a539e231a354ed3345d4c889532a3143c4c89aa335214a54d))))) (br 71 (br 176 (pk 6 10 0x15975c73c4e5676cc3848e9250c8b66be8d08dcab29a8769356257f1392921823b4684f125e385356bc5244353f26a625931291c21c29f83b5294d58f) (br 190 (pk 8 17 0x59d9116767cbfa5212a63c4957f5a4345890c2b3e37ebfab272825cc52f6624608c4a42768728c512f49404d213c4186728315293b4cd17b33e63cc4861ace5fc2c4f10569862c4cd1291675a439559494564c4a2a7a82551f18d5a48a8434e5189454b10fb5642d2564c31aa2c4cd3842be588379ce3ec7691f05718add862862a4ab38b687bc92aced985d95972d7f0c896259d8f0b3b76bd82a45e8f13b4b918f35e2fec4912846b1241c5fb3e2da5ec5b58959c2da358cfb1297864d7f1bf36acf97b564494f10df8d559cc88c999f4bc5ecd7aca76a122da2d68a83454d0c33b4424bca2ab388aab270a720cd332332c295b6fc30a97b2622a474a69396bc19a90b1ea88305390f14a4395890f11eac289c8fb5fc0062e4e72fc2d46199335e312cf80198939c7a867cc49ca39d6d4bc39c5fd5b5d535) (br 134 (pk 7 10 0x322322c49590f10f13b47d8214b495916278a3a2a2454345690e55641ca8fa5e2c4e15344a4315590572b2668ac94d3c4212949da19a322454b4a9a1662c45d8d319aac9c29f823ab89895d45b52f0b522a544e70989895d435eb8a5e7883769795f3c5591a538535) (br 148 (pk 8 15 0x3225fc334588b385899a7a8e11670cf99a6a9da2cec4ada1aa394769895d4ac815a6999a0ad3d4669cab28ac8c798932259c655210f149410a2fec4a427aada16d485654e42b6ca8ca8b6baa32ae0b12312c68b3b5e2b259c162b39e2312738629dabf8da96d0e55fcaf9a50ed1ca6ed91078b22d7af611618a618164c314e14e6982d98a78834cc33b4cd0950bb5645d4bd9891255fc2d26192559ce507916b24a589e20d32da9280794e3b46bcbf97b18a6199a7a8ac8b1152322564186b4ace728b68ed0ad1422c462986669c2a68c88bf9913025b4c49da35e63cb6ad69880f165476afec68ca9a560467d890788888d53b4cd19f3d4334734f54856d0f117f2d672830ce53342d6ca866ae220e65d893d45ec5ed6b0e739ab89893b575524162c48438e707ab9a58ada162b885acc30bfb1a8492509897a5b4a69253c42b49285c9aa31e65d893b46c42e59539d751490e52124957f56535) (br 120 (pk 8 14 0x6a9712723129889ca421713b5751753d45fc5e5a51096145fd7506a9a5054af2caa5ea8a3a2e230a5ac2cec9ae2a893949457ca48b6b125c404c5ecb89895452f19730a30a30acf99367404c3ed312f433e64d854740b667cdab3a33a634c49f66557f5642c46a92f05b25e538619cd1da0eab59821065b5255d53519f0daa72bf9750c8af6615671354bc39425cc52c42ea30a422fe928ca8fb0ac94a688b4a4a8e84e4bd1da39436a7696b315310b38d614a978b59252c4f516b17f3eca48c997f5a4314b13354d) (pk 8 14 0x284c124226a5a8cc951474594a49352a28486d5493345b45b5511595245653515916d4e456549162cc89795916d59c6bd511595242fd3529a6189f88a9752b2a494d334e50b498226a5a9ce2a252454466a2a4742b4588d319aa68978a6ab29a9c226a5a4305090caab24bd39242292484cd090a924d4594b6a72335993d425e694c896524a9c86152f060a4abaa6a5441dacc86a8c12a216b305754d4e70aca6a454e115916d1892ca3b5994e4565353d4b9)))))) (br 43 (br 176 (pk 6 11 0x26a26a978978604ed4d51f076b129f8bc97d6dc5c4c493926a26a12a76a3e43c4d44749ab6e97af60e15642b273a921da9c8d09594d57f15911524a9f88ea6ac98929151091c29f86c9294d58f) (br 134 (pk 7 10 0x2cec784a4ed0789a23651d0bb0792a47685494e3ec3ecb13854d1112ca1da424668e14a43c44bc589c2a685c8669ca3c43345d8849792cc539c2aca7e087109564cb083176978789b211d2ca658989094bced1ce1b2424424ed3542e229d2f38535) (br 148 (pk 8 15 0x1672420f20d65a89ca426983552529205d5d53526216290821c30cd54d45d5256345d57d07906b29c4d4b59621ea1666a832c97314c3262a69e209930ce713929a4d4e11752921669a8858c32ca4d57d0b10c53842642ccd503d18a6598619331ec8ad60bface61a4aa69ca0b567c4d4b91354241b524abea723223c4314709caa6ace0cb1eaa68699732fe5ec47d971eaa4830cb5087425355d45b43d4bea72196a6a42768284709865940b2768e54443145f8b114e4282cc8b3545ac9296e0c51ca5896522200f3947096e1e239420c8b3553f0ed1ea1da8887296e16d22cd5524cd) (pk 8 14 0x2cc3f1353b411632c1065297e3221321e48d2cce503796676a1229a1ca4544d50f3225885b5b526a5352f12a7085287096a1ca2d4b31766189a89096e0d64e4909762422ecd30bb2445889a9425f4f5125212212708da9f62927a82cc951250595f4a11213d48b3343ec32c76a120e532cc308b0d632cf525c25e4fc9a9ce135664e11591654e45b5353d4196355352621794bcb39914e44d5513b41aa768595253d4cd05892517324a76a721ea9aafa5c87a85b4f5524a89311892425d4ed07a9aa1aa32c3d4618cb635590a71da355754d419625cc50cb3942ccd506198a9881e4b312e1591e4a71627aa9a2b2544a682cd592a24d4d54742725889c9754d405a618b49812c54d49426a5384ba3a53425c4399f32c21c989671251dcbb4bc14e61842a4a4bc544d5334f1)))) (pk 8 13 0x1b20d84392e0f103ca70ed0a899559cd519117559d290832a21ce2dca77bc4bc42567262e38538be92959c2e52f6fc8b0e391609922cbf23e25c1b23594e6184b8b711f29c4c417d4d59c5f8848834bc71cc309714e17e69835986d9834cb717e30c484b394edfaf626a17e6185699a11a334619da1861a630c973d414ce10c339c3d42a4ed1250e74a53f0871ce9a97216a20c498378bf1f630c973541a23145c92620c619073c59f13511d3d4668ba9da1a62423344fd753b4728728ed4941da39d752b29aa521862c41624ca4a106839e204c90616a2f91630c2dc4192626a3ec9735597))))) (br 97 (br 168 (br 120 (pk 8 12 0x508a90a33145c479d6b2de12f284a30c50cb2f5754d44d5251851ba152374e502b0f22f29798a3123120016356b4bd35062a9a31e534bd18f29a132c49babaa6217b5844946aaf217b4bc5e54d24a25e6aace0366cc2946ea62baa3a18d4e4336bd985534b88654a30b3b4aa697d644465755b42cc5d4b89851a20c20c228cd135411e978359a628cc50b39a2314599caa68375752f630229abdb221395ed850e517a37428cc55cc036ceade9a83454d0d13045b4b8aea1829a83e8bd3320369a9aa8eab22ea2da18556531534232a6a4a14a09e928d5474cd) (br 114 (pk 6 10 0x17ec88cd2ea3846445ac425974bd6d197564564314baa6225eb685f846b462b25d53126a47ade05f922568b312f3343449719528c146688b30be96b4bd492eab689786748f18d59d4d06b5e42fcb3564d5) (pk 8 13 0x3f4442ce3f93229cc71aa0c74946e8cd14d2126a9b218e1466e8c51672da6a85c92f19a1466282ec2848b146978cd3551d09511a18a5c56d29a14e28cdd0a902d28c4ab2217d2541464aa9aac86396129a354cd4544243746a8bdac25bd2f1151733545c96f565353845f42e53505195224aa685f57948459c2e49798a9c89c866a425d5495b4244cc97d0792a45e4c48b0afa5d4b926a2421aa66a928e82b52116128c614d516d5ac2b42b57505995a639610a511a6aa9218a2ceb2a722de9aa122120f215a1e4a51c22f4194c119a6385d8c12e5313b45b4ac8ba93105e5a34bd1d0c1272929352e41fc4b8888ad13121c5f043ada3842544e4bd5643b52123c0ce4c837a2a4d4928ed06f2b43848f2ccc70b324231ab39751673844bd6d584e7))) (br 166 (br 99 (pk 7 11 0x2f428ccd11d2da19a599aa788ac931131364262ada42232669ba15a7382b52100715a2cca919a76823cbd0790fa474b684a9c26a89c97526239cad08f93e262569ba1ba066788569313b4a734c15249429cbd09303d23a478d113e28cd53c45b45ed350ad34c23cfb39c524788b38fb5d44d5313b4c1) (br 120 (br 114 (pk 6 12 0xba80d71698923c6296206618225c8f2945985ed2908f4d4629460a956c52c58a7224abcada16228c5281ad0b3441acdd19619b2965198a00932c6a8992cd590cb1ba0ae628348dd29425c5184b8a3314a90a92cd31) (pk 8 17 0xdd10723c4c827cf5354374529350a511926a509aa2f4d90a5090a5e5e8ed09a8ee59c1545e91e3ecd525c1c419d6726235e2dab393132c19c8f07129c1aa8c9425184a5590b38f2b68948794c45885b4a128cc50b30a131419628cc54c48e95220e08914a8c90b354464859466682186690e0ba588a918a24c2d66e8c519a5384d50713e20e484a58b39212961b4a713e628cd23c41c2ce8384d4bb13e25c439425e89c9ba4c81b4cd18a9283c8488ac90206b19c9305648f23a3c88ea423b89092e5085094b0c54846693e6a9a626a146928d5052aced286a8bd5d421c464a73341c49a8971351dc1b4669755b429238b0213523c4b86693e29cd33d45c43d4baa320da3446a88d14a2a5891675a51d09313e21c1327a81c4d52f4668b110b2325288d23c4745c4a49ea3b85fcd53ec14a38866a1634ca717532c1eae79a233a03e5385fca123cb5a6aac8768bd11a1ea04a5e8cd34c294a94c4c1)) (br 106 (pk 8 15 0xf217f2da6145d89f564a59a612a4d42928caea09f284d336428428497879146478388a325c2545281d43892a508bd96b2da5f5351dcc107925241c0ae129291022348f11905f34c9f0a111a5984f95a057284a33344e46689a8524d34e56d3b41826c9f61352842da5099a2ec11d2845f0508ae479462b252c1dc951762b4204cd34ce10cb26a3125248d08d112708345392925a4bc94a1262d247834c6d12f524ba8ee5686688d2cc2945185a5a116b2d2c6b3a0b2099165a131ab381e4e11a6bc870845a6a234b3564e5) (br 148 (pk 8 13 0x1e4698c10c118a908cd0a13aa59c28462a421426086299aba8d28cd135305310d308b4e41a66295215931521056a62485751672ea5643b531304e70a318d2ea1dcad0ad0cac483c8650d0b225d4ad4d40d40ee07a478916441a4588811e4ad34c15a32d91296082b391a0a36940ed28da51e4654c491a628344a303fb46af8b388f0a332c234b342c494518479962cd351a62fa5ecbc9750032cc194991960b11e44b94662ab27287685699a1a215228ccb08f08f52c518cd15d1a1645312b4e500d19a0b1564519ca629c20b123c294cb05d89252c5d4a580eace3c8a589534cad1a73365fc234e11734d400e4b98a08f19c4baf6518564b38bd95f14b2b4628f206659c9739415a3c9a69c841c254a7095102569a60f228ce5334f5) (pk 7 12 0x1150c52426989c9da0d15fccd98f0ad14a2c5391912962c57900d2b6c485fda1524e505e9a62fe222c6979395590ae9464541e4cd09cb7a5e45e4ed16d6245e559394334d33846245ad49179132565251350acb1a52c9a9a66085b4af9892d65ece52ea30515119334f5))))) (br 164 (br 99 (pk 7 12 0x21270884851a1634c34c849c26a83f8e115216a3542b55d424242569a61a62a4c10d311f0754bc66adaba9da13e19c0fe7685a8d53850901195a354d30ed3051d0788b537419cd50b53b4374d90f10b53546c8ed5d421cd30b51aa2b42cced424174538e71da60a6a1ce30515) (br 120 (pk 8 11 0x1822cce50d33d441c6094a2da1195f4465891827a962212305710c10712da5d4669ea948609750c51a6bc851a12182424728ba862af251851a9616666ada0c127c4bc9708f1092346294618228ccd0cd2ccf53543543954b19f312ba921062946166314cd0c52f25c54b14b57c97a121215b5313b41e4728d318232e5f42f6478849aa3055f2e2a581ad7d06d2e2c686083eafa7a93118d3b44c4dd4bc3049883059f5b5751970278ae5ec305711295d58d0d516a4246986a9ca08f664c10cf8fabaada06a354dd56535) (br 148 (pk 7 14 0x2d02d1665e4bf83c9522f260aea2ea354628b33341825a97518a90866a621824849885d4ad1752b260a6a738334d526a7086685d5354c42d43148d0cd444344c10b335467535564e505f5752b4162b6852ced5f52107d2ea2fa5d4ad3942fa568d5334f5) (br 176 (pk 6 10 0x204204dd04691e25e3545d96a34c1b2a5aba4d4e104091619a6989795f075605090d53049a82889aadaba9da17f2044851d081564e7) (pk 8 16 0x12a4698216a1468486988b334e10b696a15a6988e8b597b4252f049222668334a530411a8e837ada908314a15d4ed028962296708bc97f564272848669c2182888a504e477234669622125e5595b4e502c50939429ce14d4182e089a9591a638597076d0965c6342c4669216fd9b74c30414672a5e33434d210d35d5af0ad18d5646357518d52d7f1215e4f506284691e1ad0924223231490aea2ea5d83684257d2b4d31791192ccd901c49f14a28c8f04f9a6bc9820fa28c568be9666683d4baa4208d28d090b594b242698e2a6a2424696a14211e6988d30442423a509a60ce4848d334ed0b51b233436466a1226aba83b9822ea4b9f615d23a6c85192f2d42d45e4a3424698cc9090372cccd38452c28ccd22a0995f575059afa9a8688cb822a3e1a6bca960ce2b4114bf08f25d2f0bf15aba85699a1892d42d48d057334b35b4212658be8d35e43848c8cd16d2d423c8d2cd59394d5))))) (br 156 (br 152 (pk 4 7 0x314638315893c4624e51110e55655d0c53d437565) (br 122 (pk 8 13 0x20e2969a8539c21c24d55d15a2f42ca574b5182768478c5135284ca87696d2ba4859904ba320ce468469ba8483682aab2484bb1b211e1b226a2beb68f2508908bb2b41423c92127c2842844a92123c9734c34c0fa338ed2da1b48f1352da2da508ee609aa0a35746556d17a0e52cc25cc5199284b38848359a63058d10b0a13545ecbd0bd6355d564424bd8caae65ac52c654b597b31aacada2fe5ec15d732d6aea6a7885fd5f0bd5641ca5e85ed7f635351990b517a31a2f4d3564634b3868b22322de83148d66459cc8af65182b4d32f690ada2f65fc5ed4b08b2f69085b42916a6356759529) (br 112 (pk 7 12 0xb30c72855912a212518ac84a9aa6e8ae8ac80c946628de9aa2b214e574c73745685f46d0a316a6a8ad424564d34d441c518c50dd57452d353b42dab38bca96016ac828c9915a254d50b9aba949ca1aa23c0da4782d4573541bad998e848588d539515) (br 172 (pk 7 15 0x608439a61a66285fcbd18a9a860a2a7388585198a18a698628b68bd973574c68b319d2d42ccd517a8485098218a69a6a7881e4fb1aa18a1aa69819d974d4f137457c5742050b314644314bd0b317f5957d0b398a08d2cd7f575290a316d3446e85198a1352d4b33c45b45b44a81b88b234b3354e5) (br 132 (pk 8 13 0x1291821aac88b9a5e18aa585a8a317a3042c46ab222be6254b5b423cb58c510b3555d05f56d59c59cb09852f226ab6a962e65ac2fa62ada5e4c29622f23555d4942b42b4bd14a0ee0ee5ed5f2c42cc568d32642f457446962628495732ce16abc833a31567234314bd5945f41e57917d312b3aba9488f9670bd15abc85e88d0572da5a9666a8628b32f218a2c55d0c517a2c56d3c4e504510215a28ca91c52f42ccd50b917a6286a8599e2728b38c50b6afa2f46297216723d610c535463aca17b5cc234bf322ae83048f15a16a3c4b315d0b9594c54d4ed0bd2ba16a5948a98e0c511431cb3354dd) (pk 8 17 0x5297318e2fc32d4b08f48454abe0f20a92fca50cf8f25aa0e14a484c50a90a302b2fd0708d31426acc838921314796f40762e463ace1723ec5ad7916548435463a96af98214b57c354a5921314d30608d30bf1527685fa6a83858860a6a3681e4a9047a966998a1828a9ce1da24257c838d331cdd06a8f217d1e567135312a58518c54841ba3c96226a4941e4d534c0a128cd51b92522c52508716201aa5a6a609e2097baa2fea5abe162628688bf15a0f259897859a96af9aa0a552c6546e8c528c23cb13c4e5)))))) (br 154 (br 176 (pk 6 9 0x608304b13c45fc68d5f31eba8baa5e17a35433a609ce3521522e4f13b43c48a9ba1823745bcf14bd1d028d991b2979c20f15ccb7822c8768c928bd97f3ed59) (br 172 (br 183 (pk 7 9 0x10717b29c5fb4638672cd1afe33a1e28e8d19bacb84947059f32eb98ae98d0d91753c47108b24a43b46142bdb422f616ad183386a9a6322609ea10e1955cc10e46b46ce8d1b1a7282d55d385d501b19d1bf67c495975cc7447085a8e51c23748707889231a608e53d5a30d55ed6d) (pk 8 18 0x3648485a9661426342855d05fc79574c698214631459a127a8cc8d30b3424e108f0c6b6665c65d6b2e65ecb339439c2d4e115d03c9aa609ea5c8b695d0673645c83c8068a31a1574993740aa4c9d52da5283382aad6574d515d3145a8b8b1a04c90e2ccbd1d51895741c58d31417cd518d30a5b4b5424196ce8094992cc1d4c51aa728d197333e346bf86ec710d92cc6842c56d0a329da921ecb8755d135229c87b1aba8438c503c9426a9a614e0ea4785d59708f2f6c694211e16a2f446b2e98982788cb8df9751c4598988c12d433a508b33541c4284d50795d46998a31a5b4644d306294632269a127a832cf517e08b2e66a85a973494b3049173494c539449432e43982738728b510916a6a9c294810e5e823cc12d4614859aa15d354b33c4076609ce05a9666a9c20d94bc8383c4d520eba8d3374c7)) (br 186 (pk 8 15 0x12e28c6a8034cb0972e45bcb58b7b1e508fb18a2ccbd0bd14a0bd23cbf0992ba1e25e9661322f4c51cd03d16a928628b303cb2247afa10e06a479255bc0923b9aa569ca364734c28ad0c115ace81642b5292d417cf12cc3c43c98a0e2314314b90ad0ad2cd29054c2eb7942768768278ccb1e5c4ca98d0751ba2f5a12b60575cd893c4312478c49722e214e529e23757d0c285dae612acbb126a8788788beae6c09895bd1d05a9da0d499965c1758f2d6c08cc98f3428c85999f0a163c87b12788665812321e2c498e1f631e8c828d9710b67cc7b126a8c09895bc01a3e8d517a3760b52fcb33b4034e74a56d05ea520bd4a4c115d15d2645b58925223a52821d091d16a49497a0f24bcc53c42f4d904091625e624609e22ba2f460a52043a528795a7281e4f118e34231cd937531) (br 151 (pk 7 11 0xfa424569c2182738dd07a84797a2d45ccc5424644c13c46041aad483d499605910c10813946c8dd18e98aca1c20b90a7166638d53b4354e14241246a8e745468431d891ea17b31ce73041acc488485f57b17b6648f312b78d53956d) (pk 8 13 0x3845491516d0793124a4ad39431cc10bd047a4a3055d10b60416683872a4a3056d3c43027a81a8ad99629c1acad0e12850915d4c45ecc7ada518598e71ea1324a4e516d1ba10e23cf141c11e624949ca56812e789ea608b78315095c41ea5898f5b4004fb9af18a18acb91f0589e247c62adab582c5fb2de354638b590eb9946cf8064a30b90ad4a46a96a0ad424a91ba1167382b48f0d52cc23cc52ca10262432247ade322166c49aab684a4ad4c4e51b25f8948d095b31a7896f0bda125687897d08f3d423d0930468c354ce9815ec23abdab6302252b88e099f5f437aeab12bfaba3225f4ae86596f394768ada3a2ba1a6609090c7615815946046c8458d9424aea6224a3045fc608bfae22fe14243cc1624f10c4afe33a6259719d5ed7d1990b36442941c459b2ec49aa2f657c2cd9f31c2f6ce8d199764498870d7f6256f5b54b))))) (br 152 (pk 6 8 0xbd3c415ab89a61c21b21a6ba9721da638549e28e8638e10c50c131ced022996788ac8f13956d1692ea23abd894afe18218a948c75c55d) (br 148 (pk 7 12 0xc517f57c5e46997b06291ac48bfabeae8bc8b3196315650af8729a6be85e4658a331457cd5574f117d0569ca196628af9aaae9da0bd5e42f46696610e468589a60a35e4c50b51ca17f494c539c2f65fcd53c5590af95a15a628bc9aa708bc97f1c5312494394ad5f4ba8c68cd0c55f416a72a4aac8bd86a8ad34c2de5696a0f228c68cad394354cd594f5) (br 146 (pk 7 16 0x1aa16acc8c1152314ba8d30d30b134410458b2e32e31469a1211ec09ca0b23042e4888b114e698608c5474e70e50728d2699ea2ce67cbf9791093155d16d58439469827a3a0a27a96163c16672865d6d1093957d0d52fe7a8bf8b7ad21a2b0a3a3b55f03356d3542e42e56f1aa6982a5993b42c26996d39d6508c9aa18216d2d4608cd23c334d534c23434c628b35bc2ccd539407123c539a611e2e4c539d59) (pk 8 15 0x182142614e10c139c34c2cce70d9384b90d331c1c2c49aa2da1aa69860abe788b28bd1c231c1eac48baae278a3212e234225811a219a424628599aa18e332b697d31a574b5384384dd0d1ad2152ba95d0a72ce609ce0655d4304b51aa1aa699e219a2d4c68669673c43755d2ca8c85982d51d424304e7455611792de0ce3046c972097594d51610c131c1bcae961161474d53b423c584639151da609ce1a678a420815bc2326997232e2422428c982364314468629961aca3067334d51090d534c6159708d3443d4688c6b0a5d5192ba1a6908424d515d5d4b312131430417a60aba485793c465c315111754545fc53915304e70518408599aa84a2a708cb87095f5e418a47ade23205d464b335421c32d7918a2ccf139559))))))))) (br 207 (br 47 (br 166 (pk 8 13 0x1ea19a3d5290149464bc3d51d0ae935364294bb38425270919334d50e104a935384d943441c6d40fcd51e28e815ced08ea4a788798ed354cd0a114b2b42ccd53841226a856a522ce6c8354b33c4f534c4d46e8868dd3c42529a94a1aa21a354354f15751d1b5055176294154c917a34cf13d44a4464f10f142c6a885919574252b69da66aea1662b45d9792ba0f27686891f2b623ebca1a12f56428cbb15a6a876a5212535478929334624234ac8994949a85e8a5af23445e5253c414a858bd1252b5293d414abc95d15d1b95e50d1351a6574f14c4e5) (br 156 (pk 8 14 0xbe9c21353855d15d37476876a6226a0b39766a8ed172ae8769292d4f506649a9da374146ae9aa708768ae8ae99928c484ac82b9ba5d8bd3542ec624b54a4f515d4c48b0655291c52e42e4f52ba1729a9da2ba4d4235153846e89782bab259cbc83ba520792cc8c9350b53840a470a16519aa1ba3b4574d504890e3b414648a6a3544d4852f410e5e8ed2e42b22f4f50d5494312b695925e9a96a7883847693521626a3c9663120e29a8a90571aa7090b28cc742405766c1754b42422a7090b5644d43b4b512f2f4624f50b51a2216ae967564565313c442c9a856aba3842b49a9ea948468518955742fc56cb30bf1dd09354e5) (br 165 (pk 8 13 0x598bd15a1095248a93538465c6991122a1ea5652512f4d4e511523a7383955922a1895b476a6a0263b52511d26a2624549a9c22222fe5e5592621ea565353948f5bc2124d4d913116f4d4929da1162a441cd922a708e707a9162129a92513539cd32e4524196a49da0de8e8c4aba2fa928b68f5079ada5c85a9252cc2e55d4d44747695d0ed2ba9a8f22be312988a923220e9a87a8cd494e51070b9192929a6788708d30e115f056a12c49caae85a83b95a9a8af95d26a11a7a872ab2928988ae9c273a522ba3b49a8494b334cc7) (br 164 (pk 8 14 0x1c21095b4ed2ea15a66825eb6a12729350b51ca4246997519a212569ea242364ae8d30b68ae6686c88e99a2ba4d4e51a67081292111a2f25f8b697f2b61dab996b0ee598bf95a848908cd046a120f2424d91a6334b315a7a9aa1da574574be935135394699ea2324d4468f50234a3354b317519654a122be46414cd3334f10529da2ba7285a9c220e354568e53343941965aaea196908d50b53343347295a7aa520cd35410c66aea0792cc3b4a34243b46e90706f35439cad34cc7) (pk 8 14 0x10a1467686a9f617d674b50caab23ecd90b91ea474858bf9aa5f55d1311724949486a8564d52d44a46a946ae815cb916b2ba6a9b24585e8235bf312768e11aa17215a708519e223a57cd08a31aa3856d4bc25e518b51662d66a8508fb3642d40a4d53843546c9eaac85a8b69bb1662a441ca30a3354ed1b25fa121e60615bcbf9aa0f33c46cad61e65a859a1216a3647aa4a10e24a2b46a9da5f9a616b5b4948c48d557415b625951f6494564b78c4ab6aea3a0f139cad878a5204f8fa17a979e23746cad603e97a2d4f11b23755d1f69882d6599aa14a2f48e852b1242c5ad2f0790ee6a9e201a2ba8e81255b6246a8b6973342979da1b27da12ba815d0b15d6246a8c49315d4166b68f51c24c52f06a8d62529897e10b5cc3d4f12522126a931564e5))))) (br 37 (br 112 (br 105 (pk 6 10 0x58a0e21a5c828477172172499aa2b429a5249a89935416c9a91d0849aa588ee14d16b4d48e932212588950952b46f10721cb3) (pk 8 14 0x15d4745746ca6a2fa2fa1aa6eaba3b5390b10b14a46a84d52915d3546e8949da9c82e55d08eaba6a8ae8d54e42c46f4d54a4b50b50ed4e4a913529a25e8e8a6a1a6c85255d21a23a524d5058a523554d3348b05708f574948314b115a1523642cd6f08f14663a5e2d61b22d55931e6aa6a047b8a3b44bcdd31c2fa9a8c79ba2b4d50ed4a428c28cd51baaea722ba23a0b1715352ba6385ad3517d574d55250916d1da0ae56458aba0b1575491092baa584595d0793b54d0b14d420498897a6ab78be836ada53428c2e89557415ccd0cd0aea6a29a6696628cb11092b44e4a4812a6a574b535422a2b95b0b15e50d0a696229a4d4a30b514b19a49898946568568a932d293941522f2728d953426458ab22ba11e5a8cd11d08f3342f2ae96a4589300bace23a6857f2e60a166c8f28c659aa21a3b48e9722721266a8ad0b528c354cb4a53f)) (br 152 (pk 8 14 0x2d4458a4a12172668ba88b39c31cdd05aa127882d4f13945c4ae8248cd252a4863a721823354d1750ba9724a4b50a52522e4c139c424dd10d2ba5d4434c1066982a69e21893c486834a9a045b12a68cd4a4e53141828e8948d91ba3c44a4e5534a90dd03cb32ae8648438b92525a95d0b50fb16a869baba8868569726c85996d2ba25e0aab588eaba3ed753c413e2b8649494bc63c41d8907d4bcf10f33650904384798e2ba5c9ce2de25e848a6aba39e4bd6b3c425e388a698a2fc5c9da6085a8c114631a978978b12b25756f0b11462b529395351290cd3b48e8788b8aba18e5bc78a3aa58b58629070c5304f10c51ca1ca43a521e266a9a16268413ed1ade01b5b56b4d4d3) (br 142 (pk 8 17 0x3461593c4c099922ab68665972de1975b5b35d45b46857f3326cd712fa16a1725fcf10d1a4a11ebf9ce192769820c964ce695f17132a5f415d8d1a35bd7f5741e2e28768f157cd09952e21aaae873afa1b36843b47da3ed3806c519e23b56f5cc2da34657465d9515d69d75624c7872d7f5c55b09a9823c42deac83556d185564f11ba848305690bead278a4a31a18ec0860ae27686381e4b93b44d4d51091aa172608599a6788184c123c116628bf9a673abaa5834c771663ec738608ae854982be84585757d304e723c3b42165a9ce18a42cc106c966699aaa48978464b91aa3c45e42e6bc9e2b885e4ed1b53c55f57457c6141dd7f3c46345f9ce34a3c473b461b50b3614f142417e6a8fc9e2bcab25253f0c695d3042ccd304998234cc715d4341166290d1751a6639e63742ea3346aaba19a9282ccd534c334658928d5574c13c54d) (br 102 (pk 7 9 0x10915c3cc15ced1ca948798849ca3ec3551556425272872a2a2be1a6aca4a25276a961e215d23c34cd5252728348c10c14bc6a9da455490f1111394354304f11caae89488c9293c5250a49e21a613e62a5231c978d53b54d) (br 92 (pk 7 11 0x2ba9c82b92f4d4f310d0439822ba435891912ba5890b0c92fa97a6a24a24aae8bd4e4f103f85998a575391d112f3240b6979669a9da2964548686942d4b3355351354bc304495390c10d92f4314bfaba9a90d10d4fce70b5182364fb0c10d32f44d50d3c559) (br 154 (pk 8 14 0x5897d02f162b686089792652860869962868438b10a342cbd041962106518498a31c456c6988342c15c83b1e1466498a15d3145a858a1a2f45f4b58be94a6a96618a15a63c28c639666a86283e966979e61aa6c8859891af57442c458b30ad2056f0b318a0b3644ae96235e8592f3c41f4478c797e296564518be94a599aa12628c5f8b998a949ca2962fc5980bc570a1192518b7a9621a5fb12071304744ad18a0d66485bd6b11e59a5e354ed0d525e364fb) (pk 8 13 0x1c43c51910d494574768d51ca1ca85a522f22cc25d0b0bc9621626aa4a0f25f4f30bd17e17e1e4c54540c52c4bd15f0bd42d5d0129627882b82b57d464d5085afa1622b45faba949ca18e354dd1950bd314624e5062afa978d50c52beae9da9c86a8394d5454204ac8d516d3c5250929e23555d1393b45f4314d50be96215f1b4f14952952c0b342c699e23742ba588e28b5aba6a9ca0dd35515034ada34c31d972be0b55b457cc71e2978b696b16b34cd53b549))))))) (br 159 (pk 7 12 0x2ba738e115d182464849ea2ba8a8af9da22a25e76a7223a3b473a4a2ea2f2ae884a9215d565390e3a3259c66a9a0cd614d182caf21a2a68b38b397368459d795751d20f16d59c83d7932e929e22be2be575251791b515d5e4e153457c28ce129a02511acb99b475594341e66686556d0cb49442ce54241764785d95a332518869967083a2af96d1c2588b38ad0b59ca334b39b353459d7542c3945350b1c234d9b3d529) (br 156 (pk 8 14 0x2fa5b4c284696625e2e65997a26a9288a9e60e21624685e95222a5182cd3516d2f41663f962788859790ad4d415abeaba949ca11a32a948c708d3c4234e52ba1662fd353b4574dd02c4a517a7885495d26a76846ab25c86895d0e51769a85b5092f45acbca9a17a31a52d4d1732da9a9822b23b4b90b38ad5b428d351356f41a2b6b3215a2bea6935395293d42d64695d26a2128a8ed1351ea1622fa5685699672a520a13d41e4ed22a5c86e8ed0b51da3750931ce10dd15d2e42f47694d3c531) (br 166 (pk 8 14 0x2352526a72827ca59826982a4ed334574c48ed1a670813e609da18232c569ca2da0d2768e533411e28c294cb08d2b421647abe3129a8d3394f50cd0a31961da569ca162699c29485e4a918216d5e4e50dd1828e832c2cc56851962bc8c08a156ce51a670a1a1ba3b420cc10e11252cc6e9a66385e82a82a96232442cbd3d45751d1da2323b4cd12517329259c4656b09f16252d79135494689ea26a9884799a608379250b14a4bc8cd16b2da5e454a627289a8e51253345e51d09f03b982509ea3744c4668324cd494b334cf1) (br 164 (pk 7 12 0xad4241762c4569c2ae8af8d316d334709da07096a848839a61973b4c1474395350099ca15a849751820de698304d35e4f50ba856935424ed0aeaea7389a9c21da2ea6e9a611e3b4c131c2da26a6095d3b44d4e10ad26a2ea5753139466ccd0d31751792b4e50ad334f54a456466ced12f1829a85ccb6a6a0c14d4ed135374aea6226a2c45f4ae8f21628482cd7d5d46989a8d3304f51752be34c6092f334f1) (br 165 (pk 7 12 0x3125a804ac2a3a848cd9ca2de8a8728728e7455790709ea3b48a8608d331c2328488e982182698e53c42ce7088eabebeaba17216a788b79ca31263c5c4ed47431c78aba988be8889ca39c15f3957d3d44741bcafafaae8cb85f48f2f2728cb9ceaca4a0f5179565250e10d32be72884a4aaea5224a346b788e88a97231c564f11ce0b91973c5090c71e276b12b683b4c11e2454116768e125217278a12b88c88cc92956d5d0bf08b65c9295d5f535) (br 112 (pk 4 6 0x3a2838728ad39c1662d456a123952f) (pk 8 17 0x23a645750b50b518e4785092628d090a316a16a5898941c2cc588a325e25e574baa3a9284685e9312b29785bcbeb2e8e90b109131474931af23a5188e9312da564ae9726088591d24a6988e96b2ba2da2ba8e96a2122dab595d2e45981a91d16a699e61e2304346b685e8f10b9305732b68e85e8838ad2d4ae85a95d1a67885c8f1197116b58adaba60a627386985c95d304302b685caba8e8284d30b924c5983584698245a1231251831ac495f0b96850911d2be60a5e05e6ccd08e996f31a65cd09af62422c3588f0c92cd2f16d024b12ad878ae68eaea7686050d0f33c43ec5a95d0ba8f278a626e85650b08509323d2f0f128c23cb31892fc3664795a09314656a523a2564ae8564e71591ba979e24a53139434c8482f45983e8bd19251a122da699e216d34c16c494bb15d28c5b4d33c44bcb93042642ba859621622dabeb12102978b58cbade2deb6878ae6ac929394f5))))))))) (br 67 (br 217 (br 152 (pk 7 13 0xba9590349ca3d431c869ba34ec8887ab2c48545af39c2e42ea9a94d3c45e50d4bc434ba8c485cd7505891672af21a569d95534ae96559c25eb68625730f15642da2f4f11ca375751095c5352ca0b55d4788b29356bd0d65c2ba728f516d3b4574b91652a2868b6876a9a574f166c5b41cabaa6a1795443b5350cd3850d0b50b6a6a7689a9c25c85b54d0b52125b5353c58f) (br 122 (pk 8 15 0x928d30ac979312728379a6a681bd095241bd351591594e43854b1595242d4bb05f54b2925a8234b532452c205391a32dc4b97a698528848469a2494b3052ab25d4b71592fa5a8848bca9629aba9592f44fca68b9a6a29a5b9621354242f2a4aea0b14954b12514d6544e50959cad39459457d4948420429d3f1b552ca4872ae62125699a948708be96d24a574d31590d3384568bd05724a594ed1895753916d24a4e45d55916557457c97ae69f869a6a5c8ac9212522be2ea658c15245253f18908d32aac8c4aba9c88584f9a61825395d15f3454d16912952c9c8b38589ca30469a9a928728609895742e6aeab23125754b4d45d4a6925065ae65f5354bcf1) (br 112 (pk 7 14 0xc7111335490c729659d3912f5442f2a59ca06998e6e8cd1670b9ab215a59d4b4a4e55742ba728cd056842aba668a5959395290ed31d4d1592be0acaf272a9a159535514346742e4b0814e235095f431d6d59c395594e43942c247a12a584785b9722b286a7e312434bc86898ea68a5859a7eaea2a21214e574e716d0b51ca425734bd35) (pk 8 16 0x14b0bd5443053513f4341a69a9e60b52ba9a9e22ce5448a886a6a0b12f4ae9750c15cc2c50b3122ea18d2f5734bc2da5cc5cd2f4d50d13f29614a9a841a5e929e216d4fc57cb3a725442fa97a925745443c434d7d2e2a4aea2a21a629659d610af96a5c95d18e9caca175624196af857d0d18eb69930359e216d65d0d10d2cc63ae697806cb6a1a31d654d4ed1db18924424404c372cc322c4996292ae8379a60bd20c6889c8b9a6a5744d5252cc2d446485850a5e5e996788ac9514342ba589652b211e0a92c5251962b54b15d2ca5653f16515f5cd354a4e509c8baaba7890d07693234cc7375090aea9a1924a4a594d25e92850859a4a1620ba2cc5b8b1564435650ad4a509394234848b396d574f318f05d5b5534a89492e65759b08f18e2a25ca5e13f4956504bd9b5244bd5113f4a5093b4cd)))) (br 227 (br 152 (pk 7 12 0x14d0c4ace5ad510c165c15d4d4e115d1914d425e60aa2769720e547c5485b5692e60636bd6b5444759706352f5cc2a26352f5ad3516734cf109a89aaa269d6b2e668c4759716734cc7072a9a3229aa522d61955b52f15d0f11cad18c4ad6ac87889a88eae6c49590c4b2e4356b5456f) (br 142 (pk 7 11 0xe10b31e612a7098e0aa19566d892c278860463ada302b082d50d10d304424f1181585730c6ada64c5856f1935742cc7d8c2a1ab9ab29a847c598d33b47095d1f6a48798c11511828689795f1892e6a89e2a68b495d1a35b476c18d9519b4946855d59cb986256d19524a312aeace12f15d732e45b4564a8ace00f15d734353f) (br 122 (pk 7 14 0x92859cd11421a2528c12ba25e5ea72166a486256d0a11661828fab218297a6a3425b4c083456d302608ac969312728308c16354d0b39592beb6884a6a23e312b3a9a35ea48a6949056ad668d6d0e121666d6701f2ceb9a7e9481b88f9c24a4568bd1da2b2ae8d09692e222a575592529f83c460ab24bd352e4312b68698509891627285c982ac8408f14bd6f) (pk 8 13 0x1ca3b43943950d1512c28a92516d10d39492a529f817aae85e8b15b4575293942ba789ba32259cae9da9c8ae8e522aa4852860989216ac8304a110d1220a7434b532d2f0d302514e21a65a5e798c48a8860a1a3c463a5e768978658b33c456529395350e51da3c40b3424f121a1da395290daa1a454aeab29f866c978c72ba768949ca455490c70c11ca78a9a66833497a4a08690a2725aa5e1a6304aeab29a8a891510d4d4f309ca1257416a5452f4d4ed2e457403d0d161173574b6a520c2a5e322b6863b3a5f51515f2b25b50d54418e768e50dd172255154e418e978acaba395490a91ca56c565510ed0ad3340c2ac9ca9488a8cd21a25e7698ea685b4b085a8ed15a5c90d10931d2f4d4e1)))) (br 122 (pk 8 13 0x1591c21daba8454e553423470a961c223e59caca7e3125653926a5c89c94914b26a849750ed4fc4e49f9c2066b02b28d198953418cafa9610959d3908caeaa48bea6a21662465c205672e63853f18f4e4a488fa6aca8ba95f564e54a45d45c55d0d1808abaaca3a4bc2ceaea4a022a4ab6a5211a0fa23c508b9966af8b38af9af4a50b1a32da8ca9a03e57404cae91e10918c2547f5e45d49f9092cd490af9a72ce5755905e93f5b52916d5353914d31e32eb6823c5b166afa96189644a592f058b5e28452cb9966848d78a115d47cc14d4f1) (br 112 (pk 7 13 0x1cab39151492d46691d0bb0979667289795225e66851a6a8688684299a0b32942cca93945a9354a43b4a493531c4544e4ed2ba23a5a9722ce33426a86a5e216574454b50b30b3434e55646389a8434cd5449fa3a4a89488ea6a5244bd0915d0cd434b09294fc22a5caa26484091d06335eae81551517d204ae935252848bc95d1352ba565293954b) (br 142 (pk 8 13 0xba823d9b584be8b38545654342e55d4fc624ae95f1892be19aa8ac2a48b095d52c2c2b98c497316d30a5ccb917331eb0aea2daa5a6a1665249a98e1a21615d53515d4fc6bd4b15129a1755cd35434639e62fa1822e6a8a6a25ea58b3a7e16629252c419822d48f0a927e1a22ed5108b2a29aa1a182639ce2122e6a88345892e6a685cca92a29a82c935212639ba095624625610551976259305568c57c5d4b682aace2cec48625755cd510d2af234a3cd851795d55919b2e659d5d4fc83cb38bc9892e6a88929820c25e45e55d5d54d12f15d57c2be2b9af084b2eac85d59735e97ae664c6258f4d457ccb8a6ace32ec78615591b526a608b691f2cebab122ce57d5d52cf1) (br 102 (pk 6 9 0x638a8a1a21a2da52c425514945d442ca72ba3ec1547d9252e6b6a9a7885250907d3c48685ccb30ad4252939427c6d472a9a24a9f8445494bc53490aca1495b4afa1205572c42573544ed) (pk 8 16 0x12f0c14d44fd0d0d13cc304ae85d55106dd735d535434f10258fa2cc5a8ba9391825884f91a6245d50b0a703eae665a5e1891823125ac32d734bd354342c4655390a32ea9a8949352ba5b54b14b1714d4a8a5e928544d118f11a4bd353cc4fc2965a81556d08118ec495f594aea7217d5b42155f5241cd5257521a1464356554463c63d750a32ea2daa5b1210d5b4c98a5abe18e434afae636e21acbad69785b50d595353b456441d6731e32eaf84bd3954463cafa962baa489a88d10b25e05f4bd352f4548ae83f9356244d50b2cc26a494b32c4f115f2ba2b2b28ae95910b15d624afaca9f85755f52c5942b6b59732cd354a415257d291972da57d590bf09956551434e50b69392ba788a8a1a1654e4c737509))))))) (br 99 (pk 7 13 0x474ae8b524a23a768e10b5175167544b99da4947f17b1315d4a885a99a0e76fc7923c4443b45b29c5249a82aa961e23b5310a892a52ce11bc3c4a49350d152c6fcb905baf22d5310b524a6689c9352963525a8cd0d521a12a688cd544e120c0de484b3a3a135254265211993b5310d515d16aac9c224a3b4cd2ec5e453975242096a583b51d0f15ed3113524a29cb904a8de3b45394b384d3) (br 102 (pk 7 13 0x8f47415c978b73d415c5b86a8b90672b48f06a9764f834c5716752cb508e9aa1ca3cd2905715923d4916752c8b5741aa252728598e503734cf153415a948549ca2da78a969289095d252116394b98b9aba5d43551d1eaa48478a496d35478a9a35e2ceb9aa21074a5313b43d4789310f51e2a481b4a49ea3b46b11110d4bc5b8234f515d262768529c24796611d3844a4574b93d4788c62ba5845c8494ed1c29490d22ca7) (br 112 (pk 7 14 0x4341da1cabeada575390950793942dcd316d5f434c3d4e54a434c6f4b316e254d55340f26c87a96a14d1e4d10e79aa5f4c68dd10d25212a6a86a97612a5b8a75342fe6aa6a16ea4aba10b0ae8f26aa9a1aaa4af2ac89a84c8a69b226a5a9aa2a24745451526ab082c9354342b45a876a1a72a5e33217d22c9a96a1528a95d1b205395aae8569da698569792ba14a2a4574b505d2b5293954b) (br 122 (pk 8 13 0x1252b211ac49ca34c5d497a9211a23a69a9625e9a86c8ae92534c3b53909c9a6365352e42ce2f4d315916524aa596a292ba8af9650b35245954b4843445d8929392d442cbd125296568688b52dce54a424a598b39212ec5a86f05b0fe49441cbd1592d41ac4a9764bce505713e41c979255d40ce5994e14e13552c6489f494d33c42cc494b39212ec5b89c89cace2f29792122c2fe4f86f17f22ca48a4af2272928788db8f14e567165484d315d11915a2dd495d4d5) (pk 8 12 0x34c2cd4b0d917f575350b54344d43265fd5d2325a85a8b714e699e611f5742d50d3c44d49490d10d5e42524682650d544ed05a8598ad574e514b3b44d4ae89a9a625e729e24881b2538539e2332aea6a1356645cd513b4b94c43b4a685a9511b29a82d4d91a60a74bc29c5a856aba9a869a967384495d2a2769721ce3643b45fd5d4d42425a8bc9b257407e5daa21ce69a922baa69aa1161162f4a906a97a6985d45f5514bcb39da4789785c9b10a7494aeaea36257492829d251a15757552c4345395d53411e9283e9aa69892898ace0955e55903701fb7e5d8a74bd513c51d))))))))

set_option maxHeartbeats 0 in
private theorem part4 : ClosedState 279 (0xa0008300010000000000000000000000000000, 0x42042002002080010000000000000000000000000) :=
  br 166 (br 113 (br 99 (pk 7 10 0xa888a94226210e52852a1a2ee8ab0e2a22ce9c9ba06f2e2c38cd8cf0f6b38c1a9618361c60459da519a19a949691ed6329c27421a19ab695eb494b07aace57d5109d03f5d723d5f0cb2bc3f46c932b1a82129165504fd0c1ac6a59810ac96727539039abe50450563544ed) (pk 8 14 0x13129c1f65282cab29c853a6a2924d44d5513b42b2a8859ced4e4bd04f8de2522ae9a8bcab2518b3856a82578c78578bcab22d289ace272bb87da6e2f23ed570c2a7226eb495113f63d412ecd504dc4127c17c61d6329c33e539571d627ebb9766c88a8a4858da54a4455692945e5590852967d8528a72ce252b494b18f58d410509762c6a09da6689c9150b122c2c455ac622abb8a89152722a2284b4af2b3828411d695e55718329634a604668ab58c4fc645632d227e5a57959c63c5259b2c6ab8868cd22a19f2949f1430e628c6f1562622727a91519a5796361ca708f13113959c27d771dc0ba6689c9ea53a8265889866ac60a94546689c9512d2bc8ac95119a7d82ca823b56701b5395047d8ed5dc4fc2a4afaa20f63b56355ccf)) (br 99 (br 177 (pk 7 14 0x3d8ac9562b24d4c31da50421c5049b0fd28208311cdf1ec5649a8b10ed1614d4a90f52b24d4af30dab0d90ab37c366378b730c32c2da2b9612dd410b09b29a8749dac18c185a5b320c0a53f50d0d39fa59c669be3b41e466a520d91bc76a821674a42950d5a47b09921a4a43156901a850a527e8cd0a55a5a10cd1eaac86a4c08fd61d352ac0de839591da2649a986538ac876a822a41be538c31da504cd14105729c29cc307a92a3d8b7364cf) (pk 8 13 0x29c61ab22b2bc8619421795b46457761c4a4c18c997b2eeac8a0ace1762eec196757c0f2b98619835b45242ed792feaf898acec381aa4dca10432b26e9862cea086187b26e56430d6729caf0a11ba504cf4e4434668fd0bc97f5b428d592ee0d9565ab2740de538374d511519a5385391e619412bd4b0a518a29c2be52a821aa618ce94307b59cbc89b844a1a2b26e88a90d2ce5398614e2dd412bc2ec2dd6d012ccb60cdf0ca92a0d66a89b1ba61827c731361365584098653b0eb485d8c332a2e2c08b68b48cf5ec18676afea58578559b361c1328aafea182b83d8c329c20ccf0870d530cbb06fa6215e6cd870b4b6a36433d89504a505ea2a5e5591dab38b39791c7186585810ed2ce5e55957d51)) (br 103 (pk 8 15 0xba2d26284096e5643141e5511a558d351ba1caa08508b70b737c5dcab8cb18a618ac8df1ca54455c5b9b21b2545794d437c564c32f22f230d570c35dc44c579772dd391632ee0ad6d422cd92dd413542e65dcb70dd29428c54855ca716931579053ac62ac1e4b737c29cc34543b45dd410449021e41dad4ace1dabbac622a2dd7b0b760411ab2aae30237c768c356459cab9410b7584bbad2728558c315a26a2b46194e2dcd94342eeb28a513f16758c559790b3ac66f829d5930c0f2629da1632dd4133458c5cd5719107b5a406d9b156b385b886aae362b39be2ce55c6cca72b261856842879314ed05ba6259d413943ec6f87d8df5642b4b70b71732ce7d8a708b30c59cdf314314ed4e529) (br 93 (pk 8 14 0x18718616e2ce538539b29f8454992f23ed5719515e2ae4d85cd572cebc94109b3ecbb8dd186b485387e98627e1693ad411da30ccd1770af9f630cb70f929c06c61aae11a30d6719a08b55c44d672ee30c66ad262a522f21b20ee2dd154fc374628478c34556905398a30c364628dd4d5515841dc5449907750444ca096e0dd26a5445455921c564b7086b0e4fd773ec4e4272379352b44d48f0892dcc33542ca6185797717961cb3a722eeac81e57b6043020f2bb85595e7d8314551651aa23c5b95e6182bc79565691cf2b2062986c0b0eab8ab9672fe26a55d131352aec095954537) (br 101 (pk 8 16 0x2b95702e952538b762459ca5853aaebc8ab97918637d5905ba82262538991870990a958cb694e5dc5b83faaec495939459c22a645631b152c58d3f29c314bcaae2ae5b81e95715729c55cb7694d908b16e55c04f284569353645949a9525e45e55929d81042b061792146eace5dcab8458179865b810a2b8dd6841a11bc1caab96e8a8a51ba628b395e53ad20813221be41d6931ec18365a50c560459d69062a1a342315a52e22e25a45d454a70bd963226538479860f64fd0d2dc4fcbcab237458c264e52a264458ca8b4a18a6ea6a0b38de50ce510d143394b750561030cb714eb28a50811832dc538489862ce6f8c293a628c08b9b4a5a4bc8ab96737c366328c530c2dd413340aeb39570a913a23c4c5412dc58c39a315630734fda70c5173525570b48a632aab94159ca7395291a126a132b19772ce26a25257a0e1165b85dd630478be58cbbace41c5e4b715cd5) (br 117 (pk 7 12 0xde518cd0bb8fe5b83f95e1695ecbb8bf9576fcc307d8319be15f1fcb715f2ee2dcab986274c50618b18bfad25b98a7280ae3296e30ccd4a428c3ecaf19a03cb5622ad288aad2628768bca6a568dd30c3a41943c86fad2628fb0ae5bac21352b415e8a98a19158c03e62ad2504b705b89d3142d25b9ca28216e6f8478b730ccd4a583) (br 111 (pk 8 13 0x26e5389b2c616315cd504eaae52cb18e52ce14e0e55a4b196eb083d8505692dd371aa28652caf9671c760c2c253ac65599a26e30667c55cb3a265181ad3726c2ce5e5151ca5a44e52911303994a4da6e584284b48b4aae106898a8961021434949364f94e1462ae5385a5571695ccafa262c24a49b9362c2b188a96360cb73145a4af96303f833ad21aa9c8ed2b4354a1131315672ae17b44c61dbf4dc5b8b181aa43a725a419d6318ab389a817c4728c5449f4dc314b760cc3) (br 97 (br 63 (pk 7 12 0x5fd611295cc434055290c8a1a5046e9321a55849498ab1821c314d90433f50d0dd1135856927219129ca08c50c54e429c62ad294ace1ab21c454b4ac209b58cab0874a5771511f62c6538d191e5b859d6300a8b9a92539ca315571852f21516054b1515fc18aab9810e55a57306eaa25a5670579a76043943d59574d7b17b5dd37) (br 83 (pk 8 12 0x604d288aac22a20b7395815a4b88315611132b209d315294e41ba579610e54a5695cc13a5650d1594a421a169395a126ac08a88a8af2aca6ea589a8f497126a6280e64c9b21594549a84798a4e84c95211e57a1a08d4c486886ad259423c568af16e728c54a5630c89ca1b2b09411615442264a8c55a49c812a37b42315291a51295a49c9795643749c8c53b56702b13a3943d46e89d1ca4c8bc9691ba6282753952411a208b39a53225a4e50ac9caa48c54a557) (pk 8 16 0xb488f60c2dab4ae635e15a47ac615a2962529c93a2c24a4a90431633b44e53560c5642c29a89c9dac193e2c21cc10c5f2fe57aee1aa2c24e41bd692a2c183b41acc54e44a4315615a57309d19a22ab08359aa0cd3b4ac91e1020d6949592bd6341c0be1acd51832c2a881acd506b395690cd2d219a6a8e558c1acd28b18c19636ac58ad22d29c8204436cc3f4a89393b4ac91e08158c9c8b083f569434e1b1e0c5205b3087272ac95eb382188f19a1692b4a90c4a725189d16705693e548d913528d510ad16506f5a48f394272219150433942f2c0aa21071cabb9022a29a95e9b80bdaf06b23c10e358af41c1ca358ac91e9bb7e55c2d26284a4a31152a24e963284b7))) (pk 4 6 0x5713626e274a52ee3345dcd5))))))))) (br 134 (br 160 (br 126 (pk 7 13 0x18e52aee1be31c18e52aee30d630a71be2be63426d6d143594c71761be30d8f0b198e14331d655ac2eec58c32dd690b498e18ed28c316d39407b2a429cb1156bc8bd17930d354c414ab4830c875dc5e4b69652d263a962625946a8539a22dd3f) (pk 8 12 0x2c666459457d3f1872eeb1ad618633c988559314fcb70a5b0a15ab28cc96d4a4614b28f22a437ce92941aa0d5594491d2f08cab921aa6545dd8519517b6159f18530c67531665591432c2186ea861ada0952dc2dab194ad28ce8b718b5ac29c63a9618663c62d6b58457ccb96726eacb0a13f19e5b86a98d5640aa3c8e90e92b4a56541243e8e91591872eeb1a622be177295632b461c5796315661aca0e91635b4a50cba9607557cb70c5ac2b58b594b295851630952dc6786f8afb1252b2a0c61865b8a199610ad882a9d20de2dcad594a95a4624b78b7aee2c206e2856f1ec9881753115a2d2354b91890f62b29896e6f84fd971635bc3f8b1857ace32ebb8ae2c62b25789929c3123d9310a74fcb732c584b695916b296172aca62618b3977065a7e2d6b183c8a95a4a50a70a314e619da13f5dc63563085312b4ab215957c585771590a762c20d775bc1ec658a74fcb733ce5)) (br 154 (pk 7 15 0x302b281b250ae26044c4dd58c2a46c86faf658c364cf16d2c66eac21316c40a91aa329860996b4c75e42ee5c85dd635e45e5653f4c089b8c70b896d31d310c35dcd952c5ac6f9630c318ea589b8bba9628629c9bac62f44e9b2ac85c8a90a72745ad630a9172c382c66a9726f81e4d2a62176718538b92ca332b695908b60429d6337c2ecfb0775843ed7705cb322b429d6333cd906c9762ca354df3f557) (br 148 (pk 7 13 0x29595042ac2c28bc8d9abeb2822801abe58c57ccb16e1562b41dca133c2b4194b49a5584a7085344cd05194e0d6594ac9a22b276857c7d01586e2bca732c7d9ca0a7334fd0fb0811aa618c708718ec282626f8cb39439585564b08316b493f29cab8688c35dc564bb98eb2a960c518e30d650bb99a33a614caad2ac82956918b30e58d6555d37) (pk 8 13 0x6257b16158c65cbd9635ac29c63863ace1722dc639675ecb19be162364c48b393216d316ab862ccf59c2ac7183b976bb85dccf2dd6b15f0d50cb265b905e90a3a42f45c9aac8af29f8658c318ea587e87e8e5624628314ad1fa36ec4ad21962c6678549ca33438c58ccb19e2f25b9b236658d695940992ec4ead617abc82f485165264d90dc8e2668c49ca32ab4ab230e187625691695c42d6c485ad674fc29459ce532ab49635641cab78b58874fcb18b585b9ab37c4385798e58d69595430810815e4cc8a50870c35dc63ad217222acc81bd1536455c7dad2b88bc9690711328a8214df3955952d31)))) (br 138 (br 172 (br 111 (pk 6 13 0x32e6189a98e18eb3863a862be59d390c59971975acaf95737a0b2b3a720c75a5430cb18e30c55cb3a7217231c619aaa8ada0b199e32cb0820cb73545ecc750c19cb39bd1676ad3963431ccb81596129ccd) (br 188 (pk 7 12 0xde8a593f7245bce6845b22a8874832d35265a50539b21b26f4510c318e08e29c5b9b25a86a9ad284bd1650de9c616ea194b18e5a852d110deb0ab094e2ca6199a0cf186365630991722542e438cd90cf354b54fc28418e30cb5184c0831c6194e26c758b912a6c97a1aa3641aa5e8fa1b24087492a1b25099ac68de8af06c9c62e45accb4fc2e41e4a1544142734d2aa28884fcb56256d) (br 181 (pk 8 17 0x2ac33db70b95dc1569cb2e18555c665771992a2cb9c63325cc5fd5131c1ba32263aa2b7809ed686549d374b6aa211e13a53a722a232e1b25b9072da334186579ba6a85b90714e5583e85396a04e5785a84395eb6972678618a895729cbb06e95165c172438cf55c4fd7738c374bb8bf88f0bd29caf1bf36e5dc9d0d697a2fe41cdd1b75b55131d8b0b096e5bc21cab8ab99a7184e95131ce90658c71ad2d466565374374de99706b37ad295f5b484c6655f1896958d18b2f4316d295f1a507d5dc1aad2ada14e668dd33c66ccb4fc31c31cbd0af17618e5e9ba37a0c762da5322b6aa2b385445bb6e1512f658ccf41c322a898d2f6b386ed99199316a897b65d43) (pk 8 13 0x9d2ae2224fcb18af2f42344d4b90352f4d90a1ac26689f9572c62ce55859cc7aa22ceb1ade34ab099616d1f42ac1f4b9364518719612bc6e8cd33c2bc5b4c5ade11162c5786e932b384ea86638b79630b0989694b7855ac6b3857d3f31658d5713f0f559c1aab396f21c22d570dd2aeb199e10e1baab9393ac0fa2ac668a133cb705cc9d4e4c72d4584312af863ade222354bd0eb1111324e82649d31c1ac518af1766a9ba1574456d54420ebd97f2c210762ccbada20e65c2bcbd5cc6f5574e4c3)))) (br 161 (br 154 (pk 6 8 0x6394b18758c316bc8cda960cb61c5acb758d6d0c3af20a15b5636046042945aada2f2604b19fa16a5e8dd5942e437cd506531463cb296a16d2d4bd963274664bd96337561) (pk 8 13 0x2d6196b796718e0e35a42048d142354284c72f415e6885bca10ab5a4c71692ecfd16716913288833c3d17631d6b054ac2c79ba1762c66559116b2842d2638bb3f40fcbd0ca85eac6b59ba071ac61c6c5b22396508dd63c32c0f4bd1635a44442c671b1e6eb12ce85a4344bb3f4354658bb0f531cdd06eb125a4bd5945bcc38b48b4af28885397f1be5e43e4bc8c3ad2dab660d178422ceb1962dc344629bec78678d6846b7211a54871b525e5e10dc972372bcb6a3e56b0815956d0e31be16a5e46fb121ad38d6b0d6af2a581c6b5ac6b4859dad0a917218eb497a0cb19e31d6b0e963cdd0b719e1766e86e97a14a32a112d68bd5acc767410ed98d99be5e432a5c8ceaf22a56b31eb6aa214e1631ba678cb16d19a6fade14e37c5798e167644b19691695e4e359531)) (br 159 (pk 7 12 0x2da1653f41b433d8b5b46e9c60ab5e459c5bada3742cebc827d572d6b69c6af8b68bbacaa58c58528b908d2f42eccd04714e658dd0c596a3746699e718b6a969884c56d16b2e46a8374bd0af32c2f46594e0af14e2956d0a7374d138c29c55d6b16e3542bcdd33d510b50cb23462d6d1ba19e44c5ad6d54561) (br 165 (pk 8 16 0x1564dcab8eb098a0e55c365652c2678c71631634c421cab857aee332638ab8a708f31c439634d56d1891972ee18ec1a222be9aa722ae5dc2f5632da0c7674538cb1ab2da47a72b28c495f031cdd674d69855c423c3f4a75946253101ea6eb182a5652e2b6aa215e31ecc93718b2daa8ad236263c6856d2c6b098631631aaf95704597ab28409ad0816656d0cc9ad5a4664b88b18e30b9665ad5b45b4c58e355c35ab698e988838c71971fab283f53758c65c2e465a0e32e30d7719931d6d4d42be618cb18e26e2e2538c72f4316639fa0a762d8f1715b5512c2bc8b485e8eb1c633c63838d795dd652c21893065e49d18a13a3545cb660a22d4b494ab682ca538cb63c5296d544d1) (br 168 (br 182 (pk 8 13 0x548a333c59c1edb331c4e45c8c7ad23c25a56707903b5a4c534433c284b918e18eb38b498a6f8b79711397843558f5e42041ba40ace6746ccbc89d2dc102dc96944411a1f9a51ba07ebcb1e2f23e5716d415653860cb9183314df0459c618a6f8bb63c6b0c518e14e5b8a50dd18ac7855c812de63cdf2ca9882a467a0e2c25383d80b8a741d8f0b91aa306b096e3725e4b48d496960c5e4284a90a10a12a5832dcb28142dc95205a584b917b3765856918b10768d7963d6f0d9b161ca6282f87e94ec789caca5c55730c146b08295a531c2e44e461da970cce8c506b4812e440640a72c5854af2f0862cbcb9a0d51b437cc505c98a46b72171235a50c5a72314dd6d436e839872ae372cb854b3a0e52e4c50da8f20d2d29915e4c3063a72372bc8ca83c8b96e5991ca272549654c56b) (br 110 (pk 8 13 0x9c90e5e82a58b2ec21c10ed4b1644cc709895e15e6789a8af0a30c3a6257ad6638c5264204214af09cad6518b481387b59c0be30e43b16b59760a913ab184ea62658c583dace0f52bc6fcb7b16b598e18a2bc6399e5389b85d00d5846a85183f84d41529c9d09ba6a2c2b595f2bc9909d05d1024cb1217628c26e3c95eb4863d6110757c5856b4e42653107b14e136b78012c391322429c9d0a7264025395ac0255f31cc30bd1762bc2750705d29c146d48bb1a92bc5398e02635422462ca314e638cb17607e5eace0eb2bc29ccb0ca90e5d81acbb1632bc53986c785386198e1125d8bd204d1) (br 94 (pk 7 11 0xf93124c43545c9861723e4675790b93542042bc62b12d28444890952be9c8b930c510dc9a2262658219d61964d81746a9122a45c8559366182958b098b52b58c331d690b48b929c3145acc74c44e47e9ad2044dc5d89f0151724385d8a301b314a7088a6e11e29d6b31c21c5d8c757cc32841aa6184e46a98640858cb4986888594a70d521c32d675ac8d) (br 70 (pk 5 8 0x1632be5c441ccbad6196b38b1b0a1be14e1722c89b0de5945a58530cfd) (br 126 (pk 8 15 0x6f84096e3123a4bc83296b2e45acb294e6e43ee408caa62262bc8bc84c8e9674025955ac204ceace3166555f2e22ce57c53b0a508ce98512a30a5c8b28b92956931c59c132c5ad62ce22c4c8af11e31cd52ec09626c58caf16e3c85b8c7136b48c79691692ec638b76742656534435426ac893a2f24a84d8652644d4ca8dc89ab2a348590ab18e354990c732e17f12d5f2ae9c873579614a118b1b55e463cbcade55c62d5f2c60fa2858105d81398e508518f23544eb2a30e55cb185babec29720d2254614b95a4c3) (pk 8 11 0x3593113130c31668b12172ca8d68f94d46249c8f92f22622725e5856b4262ce9892f23e5911722889b82dc8b2d608b30d355e4988749396145ac528b594e32c688d8986c88ca1a230c0a9654cb06b34463cc36745ac888ce8caad633aafb5a615cd1e42ec6f8a70c71763584d4a91a95c4ca888af22f29c9863520f2bc85e56f6553105398e12a314810c8ad69885181e9912be0c63caf219d57d391112e4c36b430c18e27261b5ab58810b198657d11734a1)))))) (pk 7 13 0x1b2988718b96042f46e9910e36056502e9b21322d458cd938cb7ae209d1722d42d4c55b4264dd5843141867eb4a12a5e86a96123422c584a705c94e618cb0d113230c2346eac20a730cb92ec2f43445e8dd30a13217a5387718cbb06cabe4f8cb38d8705d9aa31237d8b18930a4d4e30bb08f1fc654a70d137c658508b538d790c32da37561275390790dd30c5d85d9c619d6549d06eac6132365714d537)))))) (br 154 (br 156 (br 171 (pk 6 8 0x659aa30a2d4bb9c60bb3ec659f22c238ceb06196a16a172768f231a2b4a118d544cf0439861860f65dac210e32cd50fb0c328c5a99e09d614b697738cdd) (br 165 (pk 7 10 0x1961855b460ce30c32accf0e3374a705a8af0b515e5599e32d070a117f1076055f18b5942bc41d995b41daac9655cc41cb296d5e4c71970c30c32cac2857adaa086e85c98606b1e44e98e314ed18b0ed13a31d990791ad1daccaca1f56656d5e577) (pk 8 16 0x2ca67987071b5662c73cec8ab17233c658c18cf31d071773ac18e83863831cc6b3261d8b5dd650eb20e5dd610af17720ec687c865cc341d875b55f1610ed356302b0aee10762d7b0ed1ba3ed7f0ccaeeb68b683c8c70839864e9da33a6f86a8ed1ba7dae62ca0b762db707194e19933c6eb16cb81a5665971996358b5dd6b56429467867b1619e718838cf31c61cdd1070af5cc38d77173375650cb1d633c8385aae65dc57cb682ed5f5dcdd5845941165a85395a3b4cf1f207d18a638bb9c665cdd5ad490faaf2654ac9611d92a4658cf18317f19e6198e32e41ceb0cf1aa314f906198e564dd02e5bd3b456862cad31a7c8186c598e0a331d610c7564dd5ad51))) (br 168 (br 110 (pk 8 17 0x1762f46281cc99584264ac8c517a292564bb4dc30c578449592ecd5050986186a48354495644c98e17618e44c8380a9762bc354a130c124a70b58d65683f8a70ad2ecfb0838d62b4579311cb2c64c4a703eade658618b7a62638538c7314990c31762d66382ed8b09918e2ecafafe5ed951956146744cae2a484f8873e428c14665d6b2de618b59761866586589899d30c990c598e6aab24e813462c62ca35ac28ca70a32842749931c55cb59762f429c408a132c30e1c6539960ba5d8bd0990995acc74c40f40f41ac8703d4c4bb09932c1021a99e5695226e29c8987da9230e10228428d31264a498e0a727428d6f18e2e25954930cfd) (br 152 (pk 8 18 0x3958f3362f2ca8654509962f2654bb19e195284c32b46546c8bcb3a5e8bc83d8c5af230ec198e18e6f8bc99d30a60c1e46cb2a619fa17a1951b2524c30d937cfd6f432a5e4174bd5bd5905bb2e0ad665af19931ac385bc6c81b4c32e45d8e303eb1a639fa3946282e8e32b45eb7206c89d30c186bc97238c5e4c73f4790cc93a2e43f56f04eb32658b799e15633c7196f65c2acb782e5b962d8709d0bf8b92945fcc3b527e84297a63b22b5817633d8b0cf38d6b0ca95a2f41e4c302e97ade8619fab7aae1875ac5ac665875fc5fd5901e5b969cc3af239ac286349d1872b5a558c3145e8524652b565) (br 124 (pk 6 11 0x4297218a4e85e4cb0519566783e98137c0ab0f45bd7932c07ae197933d910cb73462cc08c8ac25bc44cc5ad63285e4cf05399eb58c5adea085c85b8a72ae65862da72ae678c558cad) (pk 8 20 0x5515a1aa2b5411be14a2e4628a91ca18e3145c85c8c730ced0b71652c258d57091614ad33c113644b0995036b16bc8b0a922e56b079043264132c19125245cabe0763b4c283cb3a172de9955bc32a248991aaac863cca876ab24e83595a5185ed5906aad65695e1420925bc9b8b92c27682856f16f57cad2a457c6a8655795bc644519727e8cc8b7af22deac81247d6342bc23c509866a8265952f22f2a08ce9792965057109959462c3d45c986af8264892925e4284b95acfd18a31626c5643c8a930c584b918a7698e1ca2a431c5c9da31608944c5195615e6a8b92b4cf0c30a08fa314508b59795649d05ca26146c095a65a0e1723142e4618c53b430ca58c285c88f2dc30d0757c18a41ade0cf584365650655ecb7aae0c31944dd7930ab195a2f21962e4c302396e6c8c52f4eb)))) (br 171 (pk 8 14 0xb68e315a2c6628459631720a6679862f437c4c4eb1771be29ccb16f02f93a15916b5256f23c5ca622debb85bc6516d1e45c94e6184456d0ad18ab085b4a115a6a99e7281866a9420cf17429d8f1be394355632d438cb79770a1186186354b5172ac86758d0c3695710b78e338a16ed88d52d56d0b55849d0e308f1c6c682e4055990df524b506f8cf174a10a116ac0ada12ab28b6ac256826c174a712a5a9a52f4d91ba1c614a6f82e59130c5bcdd0d51bab285d8dd16b2e2374c3524fd) (br 165 (pk 7 12 0x1322b42b4ab1c61be4dcc513730c5e81e4ed17a19eb698e15a3142b4cb16d30c30cbd0ad33c3ad370ac8c504d5dc4c4a52745e98e6c83022e41acaf5dcc31961860ab2b41426aadaa08ed33c6f8838629be2b2618b2858d412accf29c186aca6e7286c81ed771ba5945042ad791bab198e0b92f2989be2de5dc524dd30cfd) (br 177 (pk 8 15 0x674674bd0bd59467416ed28b919e56832c5b8cf2b46ab1a1d65eaf21720cb11c6795ab08674bd1933556d0cf08f0716c433cd55b419ec5ac272838d770ab16e30e61a621061364382a47d15e3d82a5ab2c45582896e2f4184bb986bc9fa01219e35433cb55b432c6f8c70d516a5b85b9d60ba67b1a1a729c61cb72b42947597a34e1612dc1c4c72d45bd876042d69882b56f19e19e6aa8216ac0861ceb19eb096539429cc382de634bc96b30eb898e9885c45298e29cdf3f4152b89baa1816e539770c34dce51a528209b2dcb50c719630cd50b558438c618eb1aa5e9b237559) (pk 8 13 0x1876047e8c58ceb02b88c38e55b46f4c3862ccf0cb19e759ca0cf2d4d91bab086e8759b2346ccaca0c32ee7e8758bb8ca9867eaf26140a16c4e55b42da6c8a18759b25dd9959418633d8b2ee18b2b4d92dab0a822be634b08c58ccaca13abb8bbb1a56866d995b462c5dc76aca19e30d6d34a2da62c30d7716d3165dd65634e50d6942634b6857ced2d60eb3b466d6d61cb50df2d65dc509a5395810c58bc98b5dc5e462d8530220ebbad63165dd6531c61cbb06716a5044e8c28a14c4c33f42eeb58bb13130cdd5241ac6a9a51425e45e58d0bca6ece8ccada2f41e46cb020eb30c284cf050931504cb39559)))))) (br 122 (br 152 (pk 6 9 0x2d6a48b785096ea88a897a38c16ea898e11a5249f8478ab9c6568718c70c737431c71ab217aaba722920c32a48d07195256828ca93741ba5497aa88a48a8b3a0ab5246c95a112564bd39565) (br 160 (pk 8 16 0x186c38679f21c69f8bd86ab2638c67d3f56432c4fced0a30ed33c61b2e5e54b05aabe03f0d48d6b698e2dc658bd15a528568769c637a6a85a8af31ccf0ad17a15a6aa7eb28b78df1c630a638528b918531ccf05799e1b53446d58531c6b0d519e6145e95a1392745accf30c4e4564c29715b4244619da27e5e8c2844b3256acaa886186a99e1aa2925b8cf2b45bca586aac61969f9510b20d652ca8ae21361562b4cb0ad33cf914b5256d36432c678bd0b72b25dc6f8368a895a678c30ad3625cada728bb86c96e08936426d390af524a50a72de2de5b96b16f64cbbada2c66f8b18294b698ebb9c62c6292b78b18c7adeb69864fcfd) (pk 8 15 0x2925442ce7186358b18a0b533c9faf2a48c28cc99630c32cdd07c9aa678528cb0a133c6e9c6ab8624cf1f24fc18e6887c9be5286f8cf02393a638bb9c64fced52c17ac186583756b33cf9067a7e2aec2b2aa88508d50b52ce5c85e8d938c674cb0b3b0a316bb98613a6f87c87c4412bc3e46eb320cf2e465a7ec688382e4e34fc2ce6fb0aa8ab2b6857857aee2343c823cc72d41b29b9590910338af29ca518a2f41b47e8c514a3c83b54b2d4c719932d070af0c18af32ce34fc15e528538c6aa2b5829cb51b2ac85696e06d0fa15e5696a71830c8d15a167234af16e08d6f4793542bc734790af2d4c733c2bc1f4146768bf9af2ceb5aa252c2d55931c15e5a8c70579a26a99e15e31ccb15915e15e5a833c290568d6579aa15e29c5e8b531cc337565))) (br 126 (br 160 (pk 8 14 0x184a71762dc27e7192933427458c9499a6f8af94b0718d9695632a234a5446d5635a4c71511be31c5a438d63169544a565457c9c845a9618631252854a62b193f2d44fc1b2b88bd38c5a4d13542d2619ca0b490eb581c94e14e7685785c4a52d4224bd3542f4538af0a72945a4524a52b4cd0ab09f14e5e9b218b0a75ad690529c6bb9760a5154b706886c96eb49be16d58c5245e84c8ab0af28cd106b2de2deb5852956538a596303f5bc5b9360b726cd941c0fab182a4893a4224d116306b3b41ecb726d770c59123165386896e29262c524c594e04b4dca494326ca55a4c713918f2d6b785789b0c729d630838c714eb585e5072dd6930d65) (br 152 (pk 7 11 0x2a21f637d6915137414eabb4a18e1725e831d6b0b796b31cdf2942f45b89c9761726f8c355d950df0b930ca182dccd18618eb5a9214aa596a03697217229d4b292619ca13e37c2d4c305d1be0a763cc305894a63a9614a10ab58b596a1c62bcbb16e37c55c55cb7ad65a4c3052ad62e2b498ea485a45c8e505c92a5b98610a2d202f5bcdf294c754585) (pk 8 13 0x6f8890f20a722431c56aca16531c61ac60d538c6f860ca731c61adab484084d93e1ec4c829d852da5d84e89930cdd27e0aa2bc5945acb2ad2638d11861a214a4dc15e71aca5d8b298e0c7594c33749f8578c718626e2d2638668d118e71acabb831ca50e55a41765786898e30cdd5b54916919718614a6396961431c0c263ad20a731d0707d97615e638c3375650d90d129c1f41ed692ec5b83556937c6181c64e9761aa619baab830cd50dd38c5e4c752c37c5950716b1aa30c2d65298e18e30d850c297613a618b598eb69baa882da5a8b59462ac15ca895e6a8d90470ab2bc2ee57aca688b74fd391371be30c2d4594cd0bd14eab8b74fc18e5285a8df18631d6552c2da6385ad775947294b2ae2f25953f52529))) (br 114 (br 182 (pk 8 17 0x288cb18a2b2c28b78b799e15a17a538a918a618658c537d6908505b95a7c8428b76e4b48ca86e56b675991830c3714b2861875b2ec78c38429be52ade19d21461ab219662c5a459d6333c58c2acb29beb7a863060ad30cfb08118632e559bea5829cab4fc32c6f821d4b30cb94c43ac6583285691a2d4b498619a0c6658695312ee2d4c327432c1bda11432ee5b87d9955644fd6b16f02f33c29c6584196e6f86796930d112ac1a2758b599e5dc316caad2b0a920b73ac2b4689be0874c4c308516b0832dcad33c0a94c45b89d32c668d10e22d2618658c31772c614e478c693a5b8b48f91b21b24794a3b4ad0188d96f4c9865aee2b263d6962413a6c8c30c33b5b15bc0a12dceb16937c37c478af15a18907cb732c2d2c49865c82ce4785dc9d1772b4b732c172518b737c544b481f99616e5086c95a678ac9866a8364b705c8cb2c65b9d616e67865a0e4fc1e49faee0de11ec69830b763d6958541) (pk 8 15 0x58cc318a468354ccb1ab4833c2b4eb62c2d4675a55649b89baee1d61bea598d32a5dd695241d66683e83d9863ad571590cb18a6f8ac9f66143ec628af19675830ad394e08aab852b0258c62d5933c2bd7752c29c6282085794e344cb1d63ed3f088aee33c29646b4a15a5a8d2a7ea4a52186332948655691a45a4758cf2a432c2accf3643acb08658cf364b49296b4364254c30d533c58c6194e14358cbb996c689f89f83e99e3ac3acc32dc2b4a5334196568d92f412a3e89fac261430ccd17aac86f8524ad30c679daa085e8ad0a720ec595902a54137c19a54b4a0711f4d90ce8cbb1a5dd6f5a54902dcdf2c63ad6f50c19a31458cad33c2dc539969f832cc555c0b72b4cf0b395a6185698a1865e82484798f2b423c21dcd2f56f54531)) (br 118 (br 156 (pk 8 13 0x479d61d65b8194ab91e2dc28c538b541c6e9862ce6f8568c501d2d4cf06e9860f20b523cc30c52dceb0c537d3704514921c538ad17a2a255c9f8dd02390e5189f94e68819d410a33744fc62c8b14e5a99e718d2829425374374a90cf14a2b26e8f218152c64cbbab25a861852a82c38c596709530c3146199e39621c054b3b1230c5ecbfab26eaa263829ce31d641c5b8544ad33c544c70a716e0e32b45c99e37c144a59412a21e4c70bb17a274524a898e6e94a0cf21433ca906e9a210a6786e97a718214204792942946e9522a25e98eb28cd94b15f61c41c3754917a4e86791606e25238cad1721466e8bd4fcb50650cf55c1956117231c204791492d431cdd3156d) (pk 7 10 0xc499e0b5584cd0508ce4fc41c57d3f19ac0a921872d46653f5943a4b08b094b0a34fcb1b322ee23c23d6330c0a461adaa08294c71596f4618c51492b2c28cc8264bb5647485b8679761326390a10a3c8a95943325486795a18e7485e4ad16530d6d50551)) (pk 8 15 0x31d4b0874fc62c2bd375a427ea485496f0a729263ad29885d85694e04a8d61f4d518a618409493aa2b2369320ad33c3ec1f64094e5d8b381f9326390a2920ad2142a4cb08515a5d8194852f4e30a503e90a26452ad65646198e98aa20c329c2bc2bcfb01c56716721caf34427c4c4af32c3445797a10e07921c569f60ca2bcd12ec2b42ec5eb165642a45ea6253828ccf0712bc538c48af564b538c18a05e5a99e0ee01f28c5285a95a4387d93e5d8cb01c6b598759c872bc13ec781ad6721cc33541f6ac8b38bd18a758759492ae44cbb9592ec29c7581e94b292578628439aa5d8a5aee2a289852c792d42bd5930d370af0875ac618c18b69a24445b498843b166bd6b544a58bd823811ce359c5397f5ad5931d39))))))))

set_option maxHeartbeats 0 in
private theorem part5 : ClosedState 279 (0x8800022000300000080000000000000000000000000, 0x82040000008000000000000000000000000000000) :=
  br 183 (br 165 (pk 8 15 0x2dae88d523a0d0b82b68d0aeabf8704a160434ed193164433eb69970d3ba618298b46c6865d6d31abc8d796d072ada0f53151d564384ac88eaea988375cb08f1bad3850b020dd23ae5b2e3a6ac8d08f19cb302cf87a83c4a129423d8169c192e5b2eb6a6ac48c48ed1751a5634c28609616251d11d45437a34c6090978c304848ea8eb74da7084b0a19947484b5ee58c28d3b22e18cc90918234d9f0e186abf8789a11d6d1a6ab8865cc51d50b89ea62a3a1863541c4f11d63d456cd31c10d534d5949432ec087a8c29a132e84847b322da3d5897043327a98a9aafa26a6041da90b12614615c31350dd625cb0ad13505b23c106758e5315cb65c0ec1fc23cd36bc65cc568d65) (br 152 (pk 7 14 0x2a25d426a768e15c44d4908434f11eabab121a62a248454575594694644c6a6a31437e789ea32e758e50ed1d6b88ba8728e2234394a918a34d6530431470a221ca6943e6aca6a544ba815887594cb68c3943a2644e5594394564669a67a8b29da3846444357554437a4199f1bd312182c6ab20f120d754d56b) (pk 8 17 0x23d5d16d64d892d660468c6487597eb886151d16229402cd30951aa5d8529461726580c9861921a6439e62e230c8484799735ec49da0a56242dac4a127281a98910d17a354798099ca375af17111966429d890832e40d50965c3ccc4b0a30d6b072aca23a3acc90d519547475b4ad1aea32e60411e6857f32e605c119532e32ec698a31a3550d08d1d5342635b934ac98374830351c28698d5ad590a3050a16728e1047906106cb8c6805b7acfad62ca16d08f574f5564ba8aeb4a2fc438c968c232479511f92da6f5590611e357464b12c987a8c9b3206ab282ba608c93c4594e50c990e5187098e418ae8aeb46d08eb6bd91))) (br 99 (br 105 (pk 7 12 0xad00ecad3b49700b96a3842a45c9e64987084a9e63b46e90e0509e64383b8c51da1ce5692e27c5305085a9e6438354a11212b4a593e2f824acb85b3041f4c51aa0c12e4628909aa78824461a4214930c9510e7685a9c24784a81e43b3b430c30d672b430d2516238459cf303043b24acba961c2b588e85691d3b46e8e116ca7) (br 81 (pk 7 12 0x1e03b14cc112559c2046293102b2129a897aa2182374304c51aac4ad611926a1aac4a1226a474475895442948e982c984345b1aa16230c6aa4acb8665eb32e42401e4798208f2b417c64a129a830d352620ad5acc991ea889a82d8c365ca709705492e32e3c8158b61bc8f14e629da0c50ac18a15ad60c5425970688e21aa1aa688a14645f19729cf306711165c584769894244bcb381591d312c9997544e1) (br 97 (pk 7 12 0x568f11ba1da2643ac474ed2b429d250d91da14292b32548534cd1ba23a3ecd514966519052c4a9aa2b453b2e078b22cb8a75ad350ed23a4d4334d53845e43b4788dd21c3555908f3349082557519a4843ec6e8feb58c48979255ad675443f23b46e8cd444a6876a4a35415a3f95124a35470b2201b26acb94eb18a59150a9296768738b12b20e2a5a6a16b4d42f4f10a93b487043a6a0e212cf11353b421c2d4b91353b47703b1673b4a76ccc1) (br 93 (pk 7 12 0x671495b43b43351d3846a9191c51aa9a8788cd4942844747595a0ee979250b5a5e4942a48e95a3556d0ad066a9a6a925464354ad86a98d0a569c355975ad355d44c4b38668b28e71c23744c4ed4bc3345e8329da928b22624544bc6aa6a0eb4bd2564551088a62152a683b52f4946a8668b51aa7083347f07f5441fd251c2c8ac6322564cf9671675d55d) (br 73 (pk 8 16 0xb0595448481e45919756c3b46aad621d751b929a354c9ace0d90d5312848738ed1ba3655164c212a4935262016a88a89ceb5a5e00b0ac344ed1ba38a464d5484016b4876a4236423a37476876a4a3546cb2ebaa960c514c52c339d6374708f31aa668ba8078c54bc3b5250e135563090898aa2768768dd4d43751519a0ee79873a4a1c223c5e9aac888496710964d5d0078ee1726883e88305291e3545a8760c552492820ca118a9a847a62cb9ce29601e548d11971971e4c53b456459c29a479ce4a85959752c21a4793e26a5341e42d4773b45ea5e7598211e4d44bcf31c213159ceb0950914844c54b1313343b49a925098a6a4954b131334eb14b3842546496703b52cf365ca7) (pk 8 17 0x5653107917a7583aca73346446095d1d632e8e85e8988bd39c6e90e24a3546e8c0b2617a3546ead6ac886875ada0f16cd6301581eb5a5e2ea2f46a8d91ba26275a960c121c4bc6ca1214b2b4eb1c5350e71ba18223a588474a69e6374788f2488434ae9252c43c89788e9351e4f31ba8483053509a91e304f109a9e2799723d668c64d632961625347914b22a12a92b2e758375970299624799a6282f4628608d10c1254304bd4745c5253c42f48e9b211d5d4e70192126a8dd17d0c5494314565934d4eb0d53343ac56d75535191931353144755111d1092c4a6a4a0993ecd908e95a6e8364790d926acb8588cd5acf31fc58c5750910926a574b511122a2d4ae97229662426a535933465ad2f29ce1)))))) (br 176 (pk 8 16 0x4bcbe8beb1234a08fba68eb12a584358115134a42d7915b092ada6958d322b88c690b062baaa8afa21a2da16abea3ac48605510adb2a3ad754d5630cd21a58c88c25dc91a574cb68eaac608f6cd914d43348a8c48b4967634634c4afa61434d75474634d29194954b63c4d45945d5356bc4d50d68c24ab39913120e12da8a90d5646246045f51d565491bd2a21af2e565312302aca6ac98ca99931e4d458c8e8cd1c22b86248f0571ceadb9671cdb89ab260c323c7087899a485b3047ab60575d490b66fb89a8c9bee5946655b70c634ada1a11552d7915926a26a625633ed7f) (br 106 (br 81 (br 75 (pk 7 10 0x72534484f511921a9a852d6721a4685e8cb0f520cc50a11ea1ea32d1912114b3d459c8f87a8ae6591a1ea6280a45518a26a096629ea41b2e15a08f2b4910c12844649a84899523cf50ed0613d421252837684b267a8d6628424c51ca5f8c608f386cf80cd3565d0b) (pk 8 16 0xba8b697553426a4787897553490979090a9a6290d5fc5443954d63c4d486b2e2a25249a89aa9a3c46e8a89da2420ba4d4b5162848a8919216668ba93f26a26a589ea2423c442cc792142426a849213d4c5072be626acb986b58788a699a42414a318334632ed5105d29a8c8c891d2129a8358ed0768d263c90a120f20f27894a6284355931263c9a86253f534e164c624056b397967c18a319a11cb6257f0e126ac782c56d26a384488708cb30c04a2348f10662b2ea58495971a753419acb92154415464d592965d44357f10918611a524ac9eacba6a199312d78a5ace37a484c4b260babf8668a49652b27a8848d962430ca8af2485974642d68c87688c9ea5085691a0f2424768f108d1af4d4f532c344534cd21202e4d4ed10919a7997e3183645106375c0b4589091495ad890c4afe63d4b38426a0aea492165c534212baa6ad386c8c331e2424359756c5e43589091e4357f42c67)) (br 75 (br 122 (pk 7 11 0x3121932966986898aac8609752fa635190c52b26246556903bbaa1625e8589e236519534216588b2a964bc4255949412258884af20c14bc6254b0492fa2944896262a921222845252f15d5641624592f0c4aba63559314564bea3e9a84755912f1dab283154b57521) (pk 8 17 0x768d91e231226a485932ce2f26cd7f57423c7d8831b22a27698204aa9ab384c84897a3145aab226a3152f0c51daa58fa18a4d405d0b1f624247835926242242688338792544f9062ec344b510b12f13246551115524a68478a498947d353942da9a8979354743154d1352ecf11892224345952124a534485493b429a8585691a6c94a1222d4434a510d16a2c4d1069a924d4545892b442cae9963ec574688d31967885f89a95a2d4659da848698baa6a26aa883192123c4bc5895d0d92ba9a90626a5744d5633ec2125753524a544ed2e44bc3c8d112a2da4d46997e29a4d4305491795441e4574a6a92909da2ce02e2c69aa5e29a909e23ecc3)) (br 73 (pk 8 17 0x32e5c9a30508c61eb294708de1e62f87616a2e4318488ad0ad2ec6c8b51c237b4e16d1c25a85c85f94a6084d51d1c26991e0cd2b44f9a30609223648484d4d92e42847999a1722ece1017b2605e9a9f61721729a8668e734c6b69c3049085c99a0d67388481b94a30ce50cd1767091e3382d45c8ad65cad8ddafe33e56478d670c28e297b260e2285a30a116730405cc31761225684d4ed2e45aad63841c2728509820a53046304a95a69a9a2a29085b4868a494d3b4c1071089142a883ea6a2fa8c8ad394535211190dd4d4b50a6a6a6c89a8769823642449095a2f226ac49212d50905d9da2424959730c2b4494a89da5c8bc8ae92a70b4e0da2842e479242242698bb1352d42d41b4264b5294265093942d4e123c77) (br 79 (pk 7 12 0xc98ce0632c4628568bf364cb0489e22da6684696a0cd0a165c468ce60986071149235511514d47886c8cd2421e29a82b921234f50aea3e434dd2ec07c2b85c8be3146589a8365352840d65091a314f50b53748b01f08f18a1f40d4a522c4d4bb39c19a4585a8ee06d22ce720c12a5d807ced2fc242618a48cd2422fcbb1164782f4568be7383d4631861215fc4b1dcd3) (br 65 (br 59 (pk 6 11 0x29a0c10552d4a513511a489ca1423940764a86c8ae9ea508b93045f87d857535384b522c2c44589a96a4342d4f104a9e27d83eca52445c8978b103b2b4e111f3d4bb) (pk 8 16 0x534798f51f63641ac8f16b1a7364ae8cd09119a479422ba3d4668509b2384b90668608cd72c4fd5d284bd07a91e116728cd0c11ca9a82ea3219a7096215d3840567099a56818cc113519a1495448c94d16b4d4a51627297e34e076a494d0254d4788dd016b4e7d85281d9633ed1d0fb3345c80cd1f35e334909ea0790ec568cd163332589c2172162334909ea3848f2ec4345448c90b334628244e50e1334b10079223646697e2b2594859351c211e4695d0859ca1729a8e111a5748b2d42d490878ace4343c4fb0f11ca3344d4792546545c8f50a6a5e709322c41ea85858cfb4d44d4b19c2544912ec570a88da162458a890a26a1422b5152a23c8c515105915a234e5244535211e21493949288c8c6ab29a92103f0ce0de85a9a608508ad36411e60817e4787d8ce2ce5d490916608d92942544c976167364ad474214908979353042fcd92e40a45685c81d95a5d8d9384e7)) (br 69 (pk 8 15 0x1c20ae484f508d1e63ec7097210b22a489210911c239cd303c9ea608348869c2728cd2c431452d1d29210aa887aa4219f5f42cebeaba1e6c487d15d2e4564a693514d6241dc3caba2ba909ea006484c3304728ba83854d30c3d44754d24242d5d19f2a2574384b11862b99a1ea26aae8608bf53418637a3a216464cd070b422e473bde6c9422a20b687d1e4cb1422c4e511d11a10b0e45248d19c14203f1acc539c8f08d3ec474a685087a94d1e47d98a29a3948d1dcc10e133406aa69b25285651911d2baa48565cd05757402939cc11895751d069cc131e9a95d5d41825f4a10e15e458cfb5256d06d23a0aea495d344b5) (br 93 (pk 7 12 0x1794bcb38008f51da5c821975037544dd0b391a26aa68a8a1a374544ed2fc435210b510a0861ba7a8659c2489621b21c24d4475512921da90922242242a491a5685f8dd0dd42c535190f14d4292a881690d4843ecd90a494a7295a0431f4464fb2c49515d12f0fb15c909862e423233935182484f50698f2708709212a2488488e12d43848a84099a1ea908524e51ea384545211dcad0494f110b244909ea3943946682b9222d4e12c48f) (pk 8 13 0x6714d3c42323ec19c8d2425283094917a2441dc79242508953041747094b151121464a515a6689a90b1c214b1dcb5a322329096a17a23a48462410d5d4d462962091294e511918606e848c69490574d49295d39410ced2d4cb03311a39c7087684c8908d22f4f50912422427a97211a668308ed149334908c6182334488a6a4208d1da608a6a422447730ca11352322a2a48a4879424244ed167079424f514b384524574b29ea9085f5491493947099a1227395a0c339449456535292484e72d4d3)))))))) (br 134 (br 151 (pk 8 14 0x312768b4a4a34658c635691a32f2ca8c4ad61ba31a6256b2c61cad1aca988b18b49652f2c99a35344945acb8872aca988374a91e258c29a798a69e26094a1523b41acf1131304b902b9ba2b27299a6289094d0b1a3a1525c9ce0c1294f3175175534dd1253956d181165424608d90f322c2ecb6845afad98634f10f13046048a8d90832ea78803ced304b908b18252841865c933b46ca12b58848368e71b2c08c4ada53422c84ab2c985a9151b21716345d9e231269c5d9da375634d410636ab18a54d43054d1ca8585a5630991caac86056d2e21b2b1a6a22a3645a4e5534e1) (br 154 (pk 7 11 0x47c758e716315a304b11150c16054d078962212305810b16256d1a90ad197305892a20c93cc27cc14c46a4665311f40b27882d4ed0a7364ad0950933b4c11970c786aa8869aca09321d5b3ccb90c114632e1a68e9653cc4745b5892ca768d942439cc48c4b2e32eb28cbb4675aea0b51b23ad250f10bd1922e4d31d63a2624b53cd59) (pk 8 16 0x59c59d6505b5812d2b2a4a302302b38d9865d6963d751112ce346baad61a564c0d276843a3a3ad756255103655139c294e51d63843343345aca3544172a88cd34cf35645c45d5792b216958c8708d2421e68a8f10ed1e2608bc885ad21622d2b3b12564e52946546c95d1793948a85e55d22a5882c4e5564e10e51822d2b3872ab223e1932b58918959458ac60565d45fd5968ceb5345943c463478982528789723342cab194d2b275844569197694648dd0ddb2e669210c559c5d4734c69695945a5115aca69520789825286097219234a8e86eaca1ca3c43047294aa68324f10a5395692a42545885895968ceb6243b4728cd11d1893c4c10b91ef3245e83589f02529cb10c4b3e5f8a68baaca5ad6709f564669e66983b5630ad48468d850f15d4b58d28dd16963c5d4b4b1a18f59cbab020695acb19a3624c2aca0f121466ab2a88534d92a20d2c695d16229aac8cd38531))) (br 120 (br 146 (pk 7 13 0x69427cb50b50a719684b1a1720b2ad9a10a5635751a10770a75d458d2f146b8a3a0a10c128d713b429650847b22b685d4c68a31634bd7131431ab891d0978e51524643956d1a6588614ccada46469a3abead217f644464c52ce1995fd71574634324588cd34c2c45fccd18a9f8be9ca058b6ab4ac631a3658118119aada9a30a18a2ea5cad63243343246bd8d4bd71097ae28e86356b2e264417276aea0955d51d4d551) (br 166 (pk 8 17 0x2165b48c84b98a63c3b47a91d5fc294f319a2fed18518e69864c442cf510b3356b0ba94217a0c62f4a49623c29a84d56b2fe859ea1756351d1313b428c12d3510b29418ceb16b16762531314216ba99a6084d4a117d17d17aba85eace7a8cd18a23a334f334c2ba589752ce14a0f26598a374284bc8c9ace8e842d193353f0a1292564564c518d312988c4af2728338e50a51863865ac1d5a767c186315953421eabeafeba8ba85d5a15fc6496214a34d21060a3266ab61960f24c5670cf9822d28e9620c95c48e8685a74c52f0850c3315210c133563) (br 174 (pk 6 10 0x13524226ab88658cd654366c68a488ca6a26a5e5b35f431433262ab627ebcae20a4996adb2a14b6fc695a318d6cd895fc1b34758959c5e4c48aca92484146c89594d593) (br 142 (pk 8 13 0x84868c871e69f8539a62da5c4bf98230a19a2f4b898547cbc8fb2feba8424664d3ac6978ad98d52c18d5fccba96b686e87d9a163c63cbf997182b885a8175c109558ca10836bc58d1f1f6c4aea0a1304b8868d1f5d4bf993565350cba5e312608b49a632e0dd32d8f192196c48c14d4694798c11a65a4342baafe5e4b3ab29886bd7d0d2b12655791635c45f4bc8bcb26ac8b88da843ac6c486092a10a5c4c4b2ab38b899a2e225e32a5e8dd0c1254324cd65c3724a8cd63c4c4c48cbb1ed195b5d551) (br 154 (br 182 (pk 6 9 0xe2e4ba82e44947c186a582eab2186519420eb2c414a4789f52c25c758a528cc508f2960e523d751e50a15d462461a96628ac875aea8f99606b192ac8294a11ba43862946798fb) (pk 8 19 0x728c123e3ec235515ac1823e8acaa2b88304a10b16a430c39ca1394544c55d430484830c84b1aa8831a4caa2305712fe162b183e8c51f6284618d923e56c63cc111f6446a46459531e98832ae88e7186cb873b22615510e700f69469d9519f614bfab21316a442c978b142465cd3ab23658d5d4bd11f2123de6346ed91544615632fe52c4246354b5c41e4304bb18932c68431589424314b19d62c6142658a31cd304c35d4ed1813122b2728d30c30a56255109931234c4bd515c44bd6316b2c66243cca505a996262284628a728cc35d4dd0b92126c4c48524a530433261ae235e6c411e52982625631712c63cc2e297982cf86e8e53621512f472982146c4b2218233e18abfae2a582b65c9820c1284e502494e07514458982628e6854b5212e12e658f314e5c84789794229c7d8c5424bd0f30cb30cdd5d57d)) (pk 6 14 0x27d3f2ea2da08f18aba8d35f46682c57d2da334c110939464a92544525210d331298827d7516d5acb8865a424c4ed)))))) (br 92 (br 190 (pk 7 14 0xcf8c4afe25e5d47988c9ea455590b2b02182ac8628ac8ba95231e62a9675830404124cc131463c4c95917a69a962c4e71753b5250e70873cc474ed5442f40da4782952f20cd08b89c9312685751a10a5b2ebaba60b514a478baa5e2fc0123e906d78a592f2a26298211a03b594c12ba0563425d4c158c65c62a96758c982d4e72da5086997a47c629e631211a31469a121a6609ea38535) (br 211 (pk 8 14 0x2d625e39d7122a3843ccb8873aea8e8979093b430459cbaa3ac485b4c91c222a334f505e9ce1a67aa4a0d9614b88a8af20f334d75475590ba9a60e734cd91a50f35d55115138476a6237a1ea6945e8ad36447476a125443cc324eb1b21d656835e609062ec20c1aca7116798fb4742ec6083585a996d78c51f647ced5d44bcc08365bd0a14746a4ed5d5630b11ce2b476ad630a32ec48c4b223ec52cc8b0216a18a608eb1813b4284f315a0e756dc11f647d750e14556d4d46541ea69535624296c4ace23a6246453564d5d) (pk 7 15 0xc14241ce628629e6baa6a17518a608ba96a2ea296629d60d3174f54946845c45aa4a11925434cb50952a57512f48410ab3862ae231eb69795442a44f8d10c120cd9044a62089295510d302f16a62ab27982d4d32422b26c9353d425ea89c28e8d194b0c523234cf30d3364708bfa6a2ce464644bfa6a7a8b8a4aae82ca0ce979d63652523a668c48548b696a13260a6a4c43355118119a25e59d51494ed))) (br 118 (pk 6 10 0x199474848608d9a12186698629113341b34256d10954402d5b5092a2b5a5e1095ac7a97f5d54929a29a5b525) (br 112 (pk 5 7 0xde2928591d0e511523a888a495a28852d49149474a6b1211d52cd3) (br 115 (pk 8 13 0xd6ba8ba9491529a81f45d4ad4d4e506b14d2a211a315593051508b2d41640e5190c52eaac89916a9287291524a2ca304a895d4d44946253552c0c56253558ceb125097a4a524a698a4640d6d99494d44d55109a9824959711906095a9a94d624c309918a0630f43e84592a5381b52f1194d416c3592612a0da3598612a2ce3584aa3242c8b29433ea48b394b0955d5892b40b6418529164f83e8c308d5b4859352d45444f81f4c122ca9474494254a5a6a1253045fd5d14b56425575474d3) (pk 8 21 0x9131424ac694923a4d42ba5c51d11d52463d3517aa5982099494475492d46680b2a595949459cb68cfafe63c00d791755644c9895342c4a5a925448c88c8990c095a3140356d625350338c4a6a569a62f21625b5590b394b5a4aca4a464a48c49192929a9ea22a2da304ba8608c895a15abaa322a41f47a8ad265350b116b2b6292548c49329aa9a52865951135574a49590359514bc9905a8c54d5890baa6a132a496218a0a125e5e8c516a2a5351322ba5b4469625652515d1a11af645350b133e162baa9217aa882c55d2a2c488598934cad424222a4862a9a2228c81baa234ccd3947d8a88394b152492823e58ada1828c848b12a68645bd33232e1eac8b122a2664c487ab22b2830591575350c89522648898914d49469c3d59f1932ea212cfb129a831460a6aa8ac60c35d472c564c54943d549189062982ba86298963d3552ceb))))))))))

set_option maxHeartbeats 0 in
private theorem part6 : ClosedState 279 (0x8000022000300200080000000000000000000000000, 0x882040000008000000000000000000000000000000) :=
  br 183 (br 165 (pk 8 14 0x5e4988ed098ab25851d0429e2365350d18d1ac21a2584f118e8e8ed1592da9892911d08ea32315651655b446462ab2928495912fa33e396cb8cbaf62bed1ada9a9822623145b53511d0b6a1e9a806c1330da3062ac230a9a89aab25b5251352da768989595e575048afa4c45b5150ac965312b685683d5815b5bf0c0ba665d7d4d42629a9da18a59c9a8e98c556416aac9353c51d0c518533a23aaca3223a11d345590c55956d0d0ada322aca6a92a1210923c4648708117abc846559494494cf860509125464c48c55b41ea47ab29a8708baab23469a8bc9da988315252ea4d4425654a4e5) (br 154 (pk 8 13 0x439860925695d08489e5b82b48708f30cae8c92fc65c8e8588c79863226e56560423ac788e992b684c464a3acaaea2c20c31ac9890d6442ea9890d65d591751855c4ac815cbf63caf872d5965d9f00f0c52dc2e422c8303b08120cc565c314bf0c285601ec88dc9a50ad494a888b65c30a3a88b0135455f16e47a5e11d5c465d6d19d21ac8807997084b126456d2ba32e72b3e2e21a323cf599721ac8ab2c985f93121a1897dc2543c51d494ae8d7997654655a35d417c312ca8cab2e9882fcb123a002ca98919565cc521aac805cf5abe3d6cbb3eb982dc6bca33d4224c9041b7e11e315a31652dafb82b53111e315974bc5cccb829da34c468d0d5657b) (pk 7 15 0x2ca4542e407e234c523c5686296e3b472a1219715cf316731c1f6c08b2ac265c594d2b0a01e34a3c5970bd2dc23adcab25c57901651d5e4c2abe1155659168c346478b098a2fae08568cb96e7d8b88675954545c469595474ba8baadab3b360c50c732432afb8cab2ebca3a1a20652fcc8af214664a2a3957b0132b25d404ccd0953c45d4ac82baf6638b295943425e628bd9a3594ed1892ca5d45e55939531))) (br 99 (br 165 (pk 7 10 0x604314d12ba14e7693524a07e16a4948f14e0e222a6293524a41aea1314d41da3c88eb2e6286286296a4d412acba4a47829a8c88e98a4d57b135262cb94e142344568b392a2523441e4a6a3a6285a8ad12f3152515f24a9a9066083387711d19a0933357523c334a713510e24a2f69a91e26a47ca7304c3) (br 102 (pk 6 9 0xa70795d414e8eac60ad30c768418cd91e7d85488ca22538768629f611e618548ad24a53ac6a689782852f23c142418b291e7d8629da088888a9a494a123c23cad30c69ca4847a4a0a620cad29d51) (br 151 (pk 7 15 0x2a42d4c51420521da4948a8792a42a4b914226a5a8298988f20b91e43f08e9351e4c13145b91e0aa0e25089a96a0a21da2647912e24a5089a96a6285a82798a5b8ee15a2c65ec284710ed16a7091e2c6152bd915056af69a8439c23b98614a0b25a8ad0ba95a7685687083c45b2a4ed0432d48f2ec304a88e10531c218a15a68aa28a8608609a2a6856830551315250315bf42414d254d483) (pk 8 13 0x2ca1923cc5b8c10beae658cb2a4a18667d5d4d45f48aa9223e5446484297a314086ae9793054d11d115524574618ed1f6a686184aac609f20c618fb5cd350d395a34647830cc14d55f0a4b5e5b90e14e182ae8324954544d42a24aa9a9286082aa6a2dd1d0e11a22d50d0550872845c86193529c5b97a2a229a6085a92623a1f62e6474a714aa68f20951a4b73155916505398a8e8ed15d0c12a2424b68c559439cac96549421d154e43149c9750c318a1225e8419a23b42dcc954439c494c3106608b28788e11a28e84085941d24cc51861823c43c44c4c5544ba9da3c83440f0b290617a61b662dc87535670baa2a1633045653904789494e59cc1534c508ea9a2ca8aa3238404a4795d322322574ad0ad0913141c45ccc5574c14d4454a693926a2dc5697614930410e56a6a0ad21d1530cb1)))) (br 134 (br 154 (pk 8 14 0x1735b45c45c58d1a92e6a88b99311992559747447c4a56d08797e47cd39af5cc1da23a6090e0ae51b2ec48c48b91b20bf2d4f30f11953652539c182c785385bb5e57c15d730f23c4bea1215a7d9621a35856516d22a3646244a58d0ad0a34a5975d4588474bf1731dcc167c624a8909151212568569092e40048a854aa22ca8497a1f6588739c217a2e4424b13c424a4788491a2da4c40ecc9a12b28ba8b2a12c483185297e29c5696260b220f1794544fb0154cb16e5e88e8b1173234c51c23650906c9162f62f6b682bae6848b99bb5d44a46259558cb504291a2525a8d949559) (br 159 (pk 8 15 0x2da5f8cd16d5d400e5fb3e2c2594bab9e0b2b2aba8a6b3e29a5e55908d18a2dcbf1292a2e3abe322312ba9251910b75d5650cd312a88b68c29955e4ba85b8c55955965c6dc15d9f3ee71c584304a889496549424abaac22be62459551644bf01f16d5d42a235b2253b1e19a5645b4631162ea3b8ac94ecbb662ea19723d6508f2daa699f3121c20b74a5cb5640ec23cc8959116538e716e19f23d976cd7f054a9a109625512ca22323d7f1b91895659759c11a19ad298918ab283356519f31470a5219a4a417a365092ba5b8e15642a46252905730a2eac89815954d0dfb120c2644635654242ca56989604312849812eaacaa2cd8ca8c8ada494b0832abaa522c54d05724a32e3157509498a66aca1c232eaf870a22acac60b75d4b08d29853225d55106c9512fc28cc516ea68178bf57d73) (br 166 (pk 8 16 0x6545e8ca9a23145e45f4ca9890795e4c51a22f45b4a94543845b9b21915a4345891322d2b389285198aac8c09622d2604b68b147c2a457cbf16e31414662ab22ba58a521312dac882bab215a738ae85bb0258af20992dc15ad1abe0f2b68628ed0d8b22bc95d59d653946fcac8dfb121a23b4aca3e1bf3952916d2beb2894962b18c08c0af2076604b6aca1894a4625791b315d2f2628eecf8ae878af207611eaeacab398208f1522b2624c547c214728c518918aca85ccc15752918f2fe2e6c497b0711d9252d182bae65ed5f0d915f624b70f117b39cc498abc863c3d0ed57c5e57b0c4b3668cbd96e1291e4b498ab2aea18f5a4bc8418813647358918157c352549321695b4c98c2ae6312bd9460865e43953104331eb68c282ddb36246e5731b90436457b73c3b4bc9e60ba8face346624b68cd98f3ec1ced3af2ba8bc9891673225e4bd1c22ea314f117924a6c8629790bb344e556551) (pk 5 9 0xd2af21da729852126445e5750cd18f5d43145ea121a5744ed5945e559)))) (br 148 (br 102 (pk 7 10 0x2fc3843157530c314ed17f2ea5ed5d0a11c1262a68e52ca88819d4d0c529c152a6986296314ed30453415ca90a91462fcc53cc11edf854b3659466cb298a2c6214548b6a323154d17f1595d4548c552d251732ba5242ca2c55d53411eb294d494b7) (br 165 (pk 7 11 0x17d17a17abc82198a2fa5e439c4bafe0c1314b117d17d5fca3574262ce98d17552430d7d2ba9a817d23d5d1315e4574bcaea628248658c55e430451aba2f2314d13954d15d0a69ca18957d7519d4d58115f29a2e29ab3e2ba5c5313b457c3c57118d5940f26597b09757c9a8629cabe8bca9a29a5f4af9195d4f517d2ea31eb08ac86291963d7917919b4645483b5fd25) (br 186 (pk 8 13 0x17a17ab682d4b10c5594f50bd39418ab695f3b42da628b72beae8628b716216d284285712fa146629da0ed3145b9eaa4828401d495e4618f511f149284648a49820f2304788c9314ed0a917d1e2628b72f44645fd7d06928428cf11daae84c428ccb2a4574b717d15d2c4518b7314e55340c52f4b68b696e5f5092ba0b132e6bd7b2e64f865cc51970ed5cc65d6332c2f41e5712be33abe982182a69860aa3146185f9da574be8538428b918262a4a2ba0bf314b53cce701a8c5534304654848b73156d2ba12a146629dac483959159535) (br 200 (pk 7 11 0x13f23429a518b74e4152479190a9534534c90a916e4fca697a9285e93908f19d5ec58c5ed952625484a8b1384624b75345f4ac94d494e507895f5b422c47c709caa69da08b4e432c5c8c91c22f61963e9312f45b4519da848534bf17b5645f56539535) (pk 8 14 0x31430462a922be12e2942f4a33153901598a18aafaba0952a458cb997f2f204a215690773043055d3154d179043314314afaba7284f99b0c52ba304235631caa68509632f202b5b4c54e5251b32fa57c49439cc1292b185d8a313e39c61ae69a84e4d10f15e4ae870847abe31457d5d3942faa4872a9a7a8624c52ba29ab98574e7304324b99469a9621622fece82c57f3141353104d5e44e4ce8aeaf24c56517919d5b4a483c42944098a2e411e469a22f56d4e4f50c116968c34478b2a2fa33a5ec5fd7d3047253f5742fa588f15e4344f517b0b13845b837a6215d23c6557b17f5f4c50c55e4e553414e73ccbae62c6bf8b296e106116304c55b43145b45b81a55d314c12c616e72a9a928af8f50c10e72f47a9935c4c085b9952ba4257b092b4e24a675990575741625f9ca05716230cc5425734d559))))) (br 92 (br 154 (pk 8 15 0xca8f224a788c108f0c94bd090f1192ba98a0f23325d460a5e3025d51f062a9625eb0aca5a84bcc50b198ac4864aea585151950e091e848848f1494f50a92123046859f165060af658d610de8aa21257cb55b52f0b19e225e12acb96a1963cc608f212a648314c91731e460aa2595750baada4c54b3b40c12d452c3d464a5e2c5095b43b4978b15d45d55105aaea2eab6ac2568a5864a5e10629ce708d2c41224c8978cb152ba85390a788768a89ce2cac0ac25e8609750c15ec6645d57b2beb68c08e75cc664baac2ae86087a8ad13967cb119105b24a2da60b26182bd892892b0a32ab091f58c3c4609ea978c78848fb65c39cc4ae6ba85b4c552d7d) (pk 8 16 0x3055908caba8a8ed08c8c0adab28848848c15b4182b698abe86091917d2fe6297956525195222594ac8688b08b158c345095f4568af85398a17e548b70fd876b085485398a2dda72f418aa585f54b5945f42356d565251595742b2b295d17a7a823e58c5ccbf296af8f114b25e2f4c55b4315250edafa584212beace10915c57d6d52d652ba76a722ba31257459d653b4565190c0b364bc584b6aca92a7e25e0c6ba83156d4e4254595750ccaca668585811691e2bc8cbaea169665650b68b2b8a5e0d62f43322c99aaca4a15969c444b297a2b230a30c688888c2b26bca5ebe8cd455511a12a23c44bcc52ba59531)) (br 120 (br 154 (pk 8 13 0x324bb1752d421cbd12f10a5883055d0a3125294294990c30c1574b123cf515d14a3b423c3051f09565cb50c12f4618798ae8f32d464c3a90917b574294c33055917502a982bd83b49307d2f461b2ea583b44c4bd0c12d57b0b507969d733261866259728c5745e83580691e2a45751f30423c8f9465894e34e186234c119732452c9796a32e5884f84397328daf0c32ba2fa5b4ae9821a356407cd1aea15f5b54b2ba5a84f92f1461465a9da478b18ba9595cd310978bab465a8baaba0bd5d4ed47ccb0ae98219614a60815c6b624574e75644c415d8901715d23ce752c11e4898629a32e4b88f17d0c95d4b183b9825a82a54918252a5e12f29a5748f0a908f29ccb0b995d29cc12c431230cbab2e13917d4bd090588f2ba8c10012ea565515ec5642b24ba5ec988495d33e5d57328cc5) (pk 8 16 0x18a52caf8a88c54bc11a625670d105292628cc552c2555d4e4314aea621514e4262218bc9e62140d64b8f310a14a60ab211e14a2ba46982a581d88f0c129454a5e23223c4b9621820a75642f531544a331423462851a3266a9a31a61432d751750a1424614ba98623e68ab21895d5311851712bebaaba1821a36347d9952baba857cbd5e54d0b696a2fe68847af2132a684695f5753f0194cb0a329cbd08f9462b2608a10b3a9a334a7294016335952ea0165d4a917a2ea6092aa8a3a2ba4fca685e96d29a9c8a6a9227e4c42ce688bd4e4142d08b127ea691a1820a3182a68bd4c42944fc608a3534ae8bd4e4c50c69821462ba60ab20c15753f0cb982a48628cd047aba6093f5349ca327a83b4a515d5d41646499a0508d13b4528cd0cd5c5511791da62a5e4e4a58ba96d08d4e57d1790cd4646288ca7e58c16463d8d0bc942978a30a33144646c8c93355153525)) (br 176 (pk 8 13 0x4097956458c102be9c2594205591632125ea722222fa708cd1392ca5eaa217519ab88bab2a624335595242f2409192da5945942f46656d565390beab25b54b0cd17a11eb2aa2928b697516d0a92f2102b2aa29294b04796a49435e4785a98159c5b54b5944255d4e42f69794b0c691e54575524ed15f0bcabebd8b1b12312cd85d57b5f4b48344668d198aac8315512be18d1c57b4bd4904bcc50c7afa56a12574ba8594b518f2febe82d5652ea575673045d4ae99a2b22fa6296d4954b4746445457512f2eab68be97b11f5d56316d0bdac65e9755645f4186a88fb5ec545a30549da0253b4ae96d305910a8b1e1825b57b05158d751751c23055923d35) (br 165 (pk 7 12 0x39ca4862a9a3d42d454a3a4544e5b10e10c559457c234c50c5565152920e23142a41c4c55251d1493d437e3965d58965cc7809d9767d35424182a498517b2d23128499f59c69466d8911557d7f5745640dab69752a45b45fd59159534c516531e9aa4a18a3d4af818cd2b7667d7f18906d4547a862a4acb84550963d79) (br 154 (pk 7 12 0xc324a6245b4c498a12e62456884986494f51971975b4c1109022c528a331425cad424f5092b2e6095d67c2fc2b4b12ba2bac98d7af608b574234244ad4242b4793d40072b509046ae263d250f52be5ed5d30470b221522c46c42b5092ba608d7af652575) (br 164 (pk 7 13 0x11d05c5891f00b1a531a624c510916a254424c53044245a98d11d304ed1092222c4e51932f6a68608cd98d2f657c5ba127aa5e0c134431abfaba5e43154d1993d42d45e4cb98a0ba7aa1232e07abc9caac83c8c6a1217e634ed1591627294d066a321da254114e52a43b4848a6af2629820c16cc0ad1908b3843b55f57465c01daf03c84ebc9eacf88f86085b9ea575af11f32ecf8c69975fd75) (pk 8 15 0xac91a8499517b47c2c5790c530a212b3858d095656502e91628cca9595742340dac298a14e162c89a20b123430d912ce32aac9793951505fccb98aaca4a0560a917b10262ada9783951f08d14e849630bf24ad0ace2f6ae9910cbada25eb197b57ced0aca722b22221a2c886291a979754546685b52f2ea768688ed1825e51d5444e4c48b8b222f212f5e58d1793222bae98b1b768fb2611f5b4ae98566c37e5f8454a764458ca8b0a6757b16357c32abd9633a6162335bb63c334ae8d9870af2728b6979304684c898558cafb3e2c667d7517923e0866356302b0c500198ade8ed115625b367c10cb1b1e2323b59b1151631632c5bf1597bd7b15d32abaace0de98d56418a8f8ae962b3b6618d394704ac8acb1ab1b7618d5659302b0ed15d6244fb66cf89291f66c455755fd4d))))))))))

end Pair279

open Pair279

set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1.H3 := by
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
