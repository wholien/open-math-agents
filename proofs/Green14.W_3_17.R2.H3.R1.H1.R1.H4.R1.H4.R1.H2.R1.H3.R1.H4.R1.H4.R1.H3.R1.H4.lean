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
private theorem part1 : ClosedState 279 (0xa0000300000010080000000000000000000000, 0x2042002002080082002002002000000000000000) :=
  br 181 (br 125 (br 87 (pk 6 8 0x12528a1c2515311821be0467e93547c4a4708fe23a4c47c866931384a30629fa3343e49893a09d3a4629c2344bb) (pk 8 15 0x212514428428a73343b4708e92d45482745f10d2a22a2285453845144e9d25d88d9450868a20a2b4821c5f544e1021c5f4349a870a3a6f9460289762364e8b53b45144e8b54349a85d85d8bd4844d49093a2d51d38c17242825437334438af8bd06fa624396a0bd255770b4aa2252a28d11aa2ee4345e8a883788691d1dd45274e103b8be1c23f99a13a09d3a4cd09d1d29887e89a93a7090e5d88e8cd08538421c0b42d51d37c274e11711c2668ed4c403e274e309d4c4474b91fa3342367680f51d12a204a093a13a46cfd0a092a669c2bb9464480e49097a28a86846d451215445c9da23a6a8689fa424434628868c50872f5090753f4e101590e1da21a708fe1c25388d8bd095384a3334282868fd16f5149a8434490a328a21c10ea28fe8d9da095384e32a4b3125171334274274b90df3355f04ea3a5e9f20b0aeea38990e357c20cbd04a90628ccd0ef424c1)) (br 175 (br 159 (pk 6 10 0x3852921a2c61be41d8b5bc15c65b061592925a862c735a46c85d48d9152d46c9ea2da4341851538455cb938c62c5bd6310e1da848cd02fa3a7088e95e454bb) (pk 8 17 0x31c3d4849821d2116564b19be2ec0565c9c68a85c8f53e40d513c02462d353847498e0e6384d91de10f23a7087a9b22a4cb0d79de334439760bf5bc8f8bb0c885e9b28e8aba26719820bb1c66a8c50df5d4474ba9fa1aa19a7482cc60a3a71a4ab483141c616aea8e8659ea1be1be8e871a261827a8169b29a9f20b33842f241841b2e32e6bd8b18359cdf02cd1d2b22fe3845cb166382e4bd1c2ab88e8e15a4e34555107188f8e33041028e9f2ab8c28c49813e4364f51fa8d87a8778f522683832c2d1ea7caa21fa1be8e8af4841de1066f84a8c516a7085a9c68ead2a48c38674929155643d4d7871a2a9aac624a2427c8c5a0e4556f10f1815bc3bcbb16338d750aca1a19a425255a5431850b6ac60b9495511631635bd7541c5446c9f219a3f45650d5a541)) (br 135 (pk 6 11 0x44c768335311f2454262454a721c22a53a266f812ccd2ee0e68997e28a1dc4c46094e13f2625c9132fc8b07c9b21b23d41595bc9d45422a4ea1a177225451152bce107091211a22a4e95e7499610e2bcbb) (br 160 (pk 8 16 0x5d99a1b27a82e4709da3f51b0a30415a47e8b90e13350d0d516a306b282c8b39daa282d4cb1be3850d0831467aa122ca1da3d5632ea1c62ec51876a522c6b888d9c2a285dc84a1ab4a6210d4fc49575086a7e2625c8989460314c57119d19d334614ed2da948688cc84e8f23350d385450868f51c29f9fa27e27eb889a9453845e9b228a3645151b5443341d266a4a2e23840fa7099a2625aa1a15e44c31ce13f56922423e668398849454a4c706a94721247cc73d4514544a29da3d428ca299a2de7e8cb3842c6639d219a7b886811ce12a4e30a29ea3f4668990ad1fa334e11352f4d92cc16a31ced1de26a7086a89d5d40ea3b47098ea89690f516f3845d9fa1fa1aa929b28386695124a3d4f9) (br 185 (br 159 (pk 7 12 0x18a3d4ba8335471853856916d0df5d47aa6237e3dc5dc2e58b0bb59d79087003a3a70865a525c5470605b359d835145d48d8335992ea5a52917914764c5dd8f2fe1eec1a8ab28d283dcbb9c2326b2a8a354334d2862d7930aa2870b029487e8d541c55c5da36a482ca7b8314e12125c5475156118b1670af5c4c1a8a212b49650a758525) (pk 8 16 0x17d2ea2da1423151d1a5604989754845856910d1255a5430c2a3a0c14248e9315944c5751772521be988949fa2c21de94a3ab4a8e28e23a1c286a361de3847490d64c2ec2ec9d15e08e7b8b2a36bb8768b284c8b52ea6c5972d22f2b885196951cdf1812d27488d969385310bf18b28e6383c8cd0bb8666c8e93dcb304e9725fcb48334df0cd3dd713e5450d52ee3045d5691692ea3d5310c12d211d3f5851132624856d11d5f44c5755240eeac88ea8e17e31c5dc748d93dcb31970e94a465d714c47ca8a23e10e28acb98b23e9881cd091ea608a290923ebb8f94d557)) (br 112 (pk 7 15 0x94a7e10a25456856b32a882499a19aa484a885212335850cd0bd19aa8866a92d28c51070a49c69f96a18e4a4fd0b28d91653353116530a9f9611855644fc84a868685e91d15e2c6a188d8cb1c631cb281a8638e32ca4a84098a8e8639fa335511855651508b06f29c5a84a8b33141122cd1d2125684583fa122126286f85995256a1a27e5dc6388533427e428c73f545) (pk 8 14 0xb30b34246686a8e90b2a621aaa295a2b21666a8e9335150e91c6928849590cb9be38d450b50b530471a628681fc22ca728ea28a49453a4779fa11a28e424ad0df31429ca399a0cd544ac88497f2fa1d266a8a8a88a9fa32e16a719432b20cd3dc718e95150d066ab2514778e34957117d1fa2129287c8929d237c454989131312bc6f0e30869166f8f92fd451252624353f071a621b36bd4551c17e899315258323a23a31c5f8b0863a4a7781f53104f97628c494c72c22a29f8254551b20a61ccb551d1d38c19a929d25e865959045a8e8e832c5f5143147e817d1d0c54c5471650b5565431310cd1fa44a8a6f834a668fd51c27e668c751421c98889182458cb09f945334bb3bc2d42845984a9821a51f4b50518c11972d51d26286a8e172a1825465cb54754538d29))))))) (br 193 (br 177 (br 159 (pk 6 12 0x4e9aa14e768cd5141d4d91fa1de41c5d4e31073ddaf084b5e4b80aef58e32fc3dc494e36bd6912924a1eac8892b0a0e3494425295b48a94d0bf14d3ac504d5ade1d65da0e1256dc24a37b22614a6aeeaf90f) (br 162 (pk 7 12 0x3b8de3dc535ab1720bb3dc3542ecfd22417637a4ab483ad670eb4243dcd11be2241de5da4a1de11a768849eea092e35626c26ceb0ed4c42a4f92ee19a598970e307337c47c975a4bf0768949d6598748e132c37ca72ee8788a8f912e2d23e44b8ef22c1fa639661f22cce30ef22a1da3bc972ed37) (br 166 (pk 7 11 0x2d87e8cd0e3454df12919a9282d9251ea3347e83f51326203e6697e25d411811751fa9492112134444c1f51b316a08759be2523d52557c2da8a8949fa07925292915071a2a7088a8c7a4a66ad2c389298704b3ac6f88b0df29d0f) (pk 8 15 0x3349886f8eb0d11d6909fa3d44dc3ac71af21c66882b8eb1c626e4d9be26e1c2b48b797d3ad094543b41bcdf21261c1666388a9fa1f23d4849b29b8bc8eb1da1d66fa1e9a8848ed10f1b2d686f9a21be26e779fa0408aed69693ac424759761d671a4a0cd35420ea881a931425650b69d63342cc75a120eb424b95d41c63ad8b2f25b49888799a1a2a8831c4b9aa0b925c0ee4d96a2ea4288b3ad090cd2ea19a3856d364f510f0e36bcbb96d0eb3d45c85b5290ad38c5cad20d793a7596954438c4e8f53643a459826c573accd4942da758b90a921e988445311ea21e709b23263e55113105ca62b6a129a83556d0bb5dc31c5da0e1de11a5a4d78bf26c459d60573ac2be2b98e29cb33f541)))) (br 175 (br 159 (pk 6 10 0x709363d4364c3a121d2838949093ac2da75b160d916a7787e8771de458b3059a5217288818a84a522a2424b93d41fa94a9a758ae1da08b334ef1d65d88a82d4731b28989291501baee44cd93d45c8ba8f53ace3) (br 168 (pk 8 11 0xb2887a6a534334bca2a1115943ac83a6a53418e6880d9be8a9c216665c494fd0b3344494e33d443c759750c29be504fd0e119aa68719ea26e0e93b5611c6364176758e31b2c5a6a30e34426cc59be0e671a2a898878b920e10f72ca6b0e17238c879da3823047c9be3ec61c3acfd4441163848d8e35e43ac0bc9b18e38cdf0df345156043669089080d98e3643b4bb41c5945bc6758b18b615351ea759690cd2fa302bd8c71c23d44d46259d2ca142b78238c55f4eb45509) (pk 8 13 0xbd87789b9f6b497506f8fb5a4baada62c594ba9156044a4b486682b9692eab684b9912c2c0a4218e62c71a2a7582f868a2a11b4557b04aa1a3143440bcdf455693842feba846d815ec6bcbd9e72ce6dc0bc708e3344154bd9b75e56944c0d1455753d46642ccfd0f50f519a2e47d9d6ba86c8fd0fd0fb5dd7546c35661cba99a18b59435abaada7e8598719522d4204cd4341b2448b3495690708d941c26a2eeb2b163eceb2d284a822de6043ac668599c21873354d5a42cc594b687db0abb82cabb9fa2ca7683e8c39695b43f581314eb48549))) (br 159 (br 135 (pk 5 6 0xbf0cb2ec53841d132ee05515c72d453ad4d05fb1617e05a75a8a35551) (br 185 (pk 7 11 0xed32c3a4bb0588ae066778bb6cc2cc869ee1322bc5a4c55dc12c06cdf01b32c5dace18a1bec29751fa0c52da848a0a1aa28435451beb3a8e226226a2888aee28ab4a921de51c578838b3a8a46ccd1772ce2d23647ea1a1fa839c22367a87e94544d4d) (pk 8 16 0x30a13a1c6568cd21a1ab62ced0b965c334cb8899fab88d58eb5e425c6cc75843b165fada08e70a8a36e59c44c971672fc2ecdb9756bd6506a96f2367ea9222259c3acf51c21b23f5131972ca5bc2bc758d90eb19a3b51359d450152ce1dee1844b0e28a89ada1da3543556503a9aa2da76a8a84aa21754a43ad8b2ee09715a365672eea287584b9b75151318746c384b682b9fa86a9a25221201d01d615091a26284b89489492e6286297eb6859c5e54714e899fa14e2fccd5143168496d16d3547183ad6d00dace3bc6c9fa17e66a8a928748709c60de2fd6504a5873544a4c519b614ba8bb8748df1c6a0a8aa3a1a2ee2bc12a8686c885514514c5384494a29d60eb1bea28e30bb1826a8578599522ec60a1a89866cbf12961ccd53569))) (br 168 (br 179 (pk 7 12 0xdf212222b68b69fa1be5e45c509514336708259be0c544d7930ea68a68849452c2316a69d63a525062cb331c5c8e319b0d93d4668ed0ed1bd4522215e334364f518b3ad251070269d67a83acf51daa2a12a086f8538bf22c4242127698e598bb1130ad514769c69b87c8cd15e112444e1212111302c49470c5a4ab08c48628ad515093acfb) (pk 8 15 0x6293630e6bc598bb44c61cc78b30e6d981fa89af237c455870b6afa1aa5c470a8a8481bc8db0a61c5e5690cdaea3e42f2a2ad2614355075b54113509b1c648459868a2aa28b4870a2a848c08d13d42cc61ce344d3705189b0f960460a360274be98aa29d6849f6a38a096916945438426d1524a166a0ada1a24547c9410e918ab48454737bd4506fa2a13684b021c210e7aa1e1c242412d453ec21e3987d9369889294108aa1260498b0e1455a59b0ce8c537c748bb4dc494fb2bc18ab68be96d0c5515091454942fc24a599075b5410a29da4448480a96930e929f615a0ae6c87da623863b42b5ad5142da8a9456041da3b9072ed0f3ac0fa928e197e66c1d6148bf336a08c28f90f9644989691251fadb8f73ec1cc71c988d92cc3d50708b1812cc1025985e2ec1022e4b31466045da0e75a1e2d22d26f8ed1f23645144d5070df454e10d92d2455091153d53762d6f)) (br 164 (pk 6 10 0x16f16f4c41da10e7daca28ea687dada2ca75876a62908a09131ab2de758da91b2da166c29c22263544dccd0cd4854d5a434a908688df5a45a49091316d5dd7305d8b35ec25c59a421f25ed1b4dd45) (br 163 (pk 8 14 0x638df5141da598e34dc3622cc7ca8a3acfb045a262fa848718df0753ada10e31f63ac708ae1fa4c8434cb1d65781f675a12b7a82076adab798110d4849a82397326e06e28cfb04f0d131c7b86ca1244cb30ed2da4b838d133e41da5b466a263eceb515610df1ee6ac6ac90b025d4c38bda6e1be14638c6fa1a00738466a367da9a1be38c708599771522da5a90950490810e5e57538c614e14c42da758c29c210d2d42da75aeaa09fa13642438d130289be1d25985f5093ac7c8b69c2628689411f61be4b8b39793acfd08b15e44ccd043bc636444ce30af3a415c449710fd684224af18a70a1aa28be8be8d94243f41164d84da363dcdf0e12fa84a8a8a87d8df0e90a30b126cdf2bc1faa28c510710a22cc38df454e11872f23eccd1153ac3451353569) (br 166 (pk 8 12 0x5d44543a4718c144c64cc599ab483f4b09696ac5a5751b364d450c511b5147a9751462ec0ed5854522a5d424ac8ad2bb859b1e22a3d5875ec1f6d983edcf5dc26eb0869571076a6ab0aee34a7bb5619a19a7783849b3145dc76a6a5b581025b561ee37caf0bb9fa1faa28c53844dc7b90714124abb99a28231e6fa26b488396916d0855a58f1a35fc9baea15e2eab688d9c20e9485311eac3ae61460bb2bc1d6e7ae27d88f8708eb73c8986885d9f657a8217e34a658e111b38c758fb6ac44c105ab0972bc21a5785795a46cfb0bc9fa9bb2635617628caf0b31769b8908519c22c208128d453ac17d1b3ed7b0cd0bb44c2eceb0599c21c20366fa260572c415d613ac8b1251f628a6f8568c50df454e10a28ae7595e1aa494c10539be15a4544a8c53851b5a41c23ad690c74844853161d67) (br 160 (pk 8 17 0xd8b86b48b31cf0896ad770e921a1d23857b1ab10d5ecc888d92e2cd774dc4dc645775bc2ea879d61b219a46d750c48b31893ad6f2f6435090bd05eada668668e14356918f0ad19a344384bb5dc31eb4821a9ab563b21da68b9ebbae61a22ec6c87097b5a43643a57b26a3843dcd12cc7c8928fb2122eceb5bd4558421ab486c9770e94c41da849661d237c971f20ea12e89876a1275837c9700aa1a02a8991f6dc3ad6f0fd1f2d584b9311133adcf0bf1c637d290151b22d26f8eb4258b0e91c61fa44ceb0eb4243a471a522b8399311663ace10459d613a928429fa4349910d1d237c988f90df25c12e458bb3acaf51567) (pk 8 14 0x378b68f70d89915b5773ec62cd59751755dd0f0c59ee352ba96f09710d79c46c869ee6acb7ad218a1090eeccb9e1fa3b462c896ad775cc2bc5bd8b0af3625d50d0e917337c970e91c60cd2ec719f6176868d11da2f21767692ebb8868e916f38d150baaf659a6e0eb12c7c8434e10e11d6bd8f95a40a2758e10ed4d50f0af18a10e5b47b9f20768f96cc435356ac1f6778e10f96ac3b4d11351dec0b9ebbae61c63b42ece92d20bb5dc970ed3e438c44ced19a59a6eb08d8853875916bc86640bcb791675a4a37a3ac3ac9737c25c5186c57d3ac1bce14243841bcdf46c1bc748df1f23ac1fa758bb25caf0769be18a2cc71b661662265daf69b83a462c629da4b8b4ade0b362cc707492e578579f22d26fae60e15dc5a4af0e10e92bcbb1160ee21c579f21c6116669662da3b47e828caf12122c810e32b4eb3ed67))))))))) (br 37 (br 113 (br 125 (pk 6 10 0x5b05b1e40f25340b62aa8a55c853ac3841e4949350568b6929d6548544992ce55c6cd4d0eb57c28a8e9c24e88e8eb2d4484a882aa861da544928b3a9a55c5bc6f3acc1) (br 160 (pk 6 8 0x89a1a384514514ed24a1c24c4a2a1a548769251251aaa889290d0a327ea68e15149d0b69292be75844d293d47096a23624aaf8e109d534d9) (br 155 (pk 7 13 0x46d4512948458d351352d45645c86e4eb17d5c47c94d514b1a4a1f22a2928b53d415a44c2e5631c23d5511b92e259c70a8a11337c92a9a8a87a86f8b53e455c5a8b91ea3851512511357c33689ace226bb987534830d125222a4947093a22634492a9a518a684c95a2e47082a5293b4b3) (pk 8 15 0x37c2e256850cad2e5251251a25c5150874342b459c2cebc8b39bea2a528e8b18304954942342ae9fa4a7582a5672ae10627e519a289a9a09f949474b5384083254c1149364114638a90c1152a684aab28a86389d18253489a6a059a926c8a91824d4f51870c14750d02d9b214d3649d09d09f2b49f84fa861d6a68a698e8a8444eb151474365132c69a89a91d434df13f26a27e55cc10d88c704e9d660a3aa89da1152a4d10bc9673165b462c5d5792ceac85e4592d2a4816db31875dcc58acac6a1a3a23a2b2a1a1a2ce50d1502da2a55d352d43646953f03e8c11b29fad212a2755113529a22a3653f0a9182364cb86ca7ea89ea18e274b94955f)))) (br 123 (pk 8 15 0x184b508b152152ab96337c22c77a1229250d871153442d4355091090ad5151519a2ca17b37d452ae86ae22b22128e8cd16f2c66f8ef0ad065aca564d550c25cbc8d11be23a66a8a948b293f06296612a66a8a14547466a2a70855db306694522a4f8a906aaae458a3115314df0ad1c268a9a1b21d21666ca8a0733650d070a3a4344748699618a5196a1f213f20c77a9a21a29a77886966d99161291c28e87082cc9922d4d10d50d8707a8c51c21162cd1f5149090d344242304594d94341ea6aa7e27e0c510d2cd713642d2b88b6a522ca5c53f355451451b28e88e9c284ae62da2da58d2911f166668b68cd0d119a58d291c27a84ea6a11b3347aa9a1094a45cd451455350d5044d48e90d070a3a4349a9121433354d0e93045c4a690d1574d443438494a3a15e55d4d26a449162ccfb) (br 143 (pk 8 14 0x18e708d91ea22c29a668669fa30a595213b43f48a9a222a84866841a523a42ca988b331c112bb9de1da1823f5574d455c7e8af9810c74c52109b1de12e2ccc751416731d451b355d790ef24268a9a50d730638ef4243bcd15a41c2a89492860e1525c317e18a112a294966c12ea1af612e4242e24b91628c10ecd87eae2a885148b18aa6ace23a3f4a494d55c2fca6915097083545670fd55c2ae8a8a2a3a535af58cdf03846fade848d929a1d23bc5dc0be76ace9889486f8518cb116768f559c970d91c259870ce7865b56b3977535451090753d441ce10f55345355f5444a45154d0cd145212334df435695040790dca692a1fc2aea68f937c5488e82ca9a4c4335771353e4af11b30428a5789087eaa25045dd455bc5144488da9a0f26f82d889274354c155c9b14d19b3f409d1d0a29fa2528e95e4d429a28a7693509d475574c43145351d26a7c866982458668d52ccfb) (br 183 (br 205 (br 112 (pk 7 14 0x11d514604c591d2da4d45a46ca8a2daac8689968a84a9491514d44d5411572cea2a6213626a28a474951ea2128a98e5984d47ea82525070b4a8a9f82a287856a123f53516d1da26287a8a1514c41756d19a3f5151450b357c514fb474eb) (pk 8 15 0xc590926a4c4a28c719626ebb88a8cb3d428a639d22b251455d0f37c1bea289aa1e11605284a6e75887856a6231628a989da2b24c4e91b23d4262a28fb07ea8a604aca6e7589b82bac2212ab8a2975525770a29da28a928a284ea129a9150eb4745dc9fa1a21a6245153523ab08b983b91d524a287db2e3161fa75a6eab8568759fa13528a7593f1824c4ed0eb4755172c990cd0fd51408906d4526a569890bea8a4d5311512824fc3e48a93f236ac80da8a2825249f9454c4494ac9310ad5158b37c22a6f90d1314d47e9b236a2b46c8cb3d42ee2faaca4a3028a83a4b38d96b41b2d699a01b49465d315f54508d3024c4be8a895a9a8c08b48fb514fd3ad7113512152433484a82316a887ea7e23a1967a9b218b544a0957086ab20168498b65c5447ca6e21221226d974fcdf0ceab222a9a9d22820fd5056d1091091b2ac884b022aeb68fd4d45b4625512b28a84e8b318e8e93f3ad5f)) (br 241 (br 175 (pk 7 13 0x1962b2282b19d20952cc659c21823e4df1ab346346cb9d626e41c5f8a89151f24fcdf13517e12571cdf6941824fc22a179366f8eb65c1d24d8909961da75b461634dc43475b2e5ddab72c3a41fcdf0e920e6387c8c726c4587a96616a2d27099616622ceb2b401b4344e9be0c106cc710d32c75826cc72cc2cc8b36420c5f88b16332d1b) (pk 8 15 0x1b2622869493f0ad3a45145453129250ce10849c221250ca493f0ad22c519be364384cb1c73adc314527e5e46889fa4a1d6849292fc06c748ed13f01b4c4df0b1a6270832c8326242420c9f9093841fc3b5314a475b8624a112868759fa2121da9891b4a4bf50417224a669d237c0dceb1451a237c75b722a22fc28a4d96337c658eb72c5252910719670875862ccb93658cdf1bd2eaa0a6204c9366f87aa4a19aa08638cb384d943c0a28368a8f937c06c3650731c1c26f84249914558c2bce91ea2c670a2a2822fd0720c364154df107384a302a8e91c2364c71465980d88510e0ae378598508b3364a33ad37)) (br 125 (pk 6 11 0xa48e115e37c1c2a2870a3a242514a89da9880128e8a1a4aaf9f21313a44a49290d37c1be949aa6088692510d514a197710d0b52528e8869453847483f9da988474868cd37c748af3048303c8b621a608a92cc27ceb) (br 117 (pk 6 11 0x11d2b2524a29932861b22866682a925143484a29293b50f0e0a920c5475510658e6ac88890923a9f85f8cb0cb5249fb5658c0e665a861da59abe14506c3a450ab20cd564bf0fd1ad61c2ae3b844a8a565932cd37) (pk 8 18 0x5949a8768cd2cc4246886891511d2cce10a308383664cb318276876866a4a749315441c762d5f2e622a9baae0ae5945450f06c9c29b97705d4541dc748ed4c5450532ae0e6eb8b2b0e15ed588e8c7b0e2caa494564c71d430352c662c31d3528629250c890e930461d3f57c2b4424b1945455370c594961c21ae38c732e2c6514988ee1c25149885e87806d490c150c9a817a2a02f454d10a485e172a19353e4454564f91dc1dd6307731c65d3f57c5140368496328a8a80bc513e53726c4fc5458719343ca337c4346293109910d2a4df09f132748178d913123a4347e93f0f94dc06c7ea6a036689be4d826eaf99a3a46c9661315c42e49928cbf0f908495a28a4549d38415e869d22ae484a285945913f57cb53b4cb))))) (br 213 (pk 8 15 0x151095142708768b526a7482c90d1d24b81524a99a3a4bf0a68a6ad28e8568a9334224e10a8ace8487c88492e23aa6ac66f808725d6737ca302cabe26e29872d092523b8848b8892a9ab38b3a7e2ca21262abe5f8508a68fd3145dd3f28612e0aa9bace519d62c621a5f874a7e17e7c8cb9372be14d4dc3155f59ceb22c5442524b94d514908a293f13a5a85493f084a6a1524254121e4e8265251094d4909720975041550f5145141549d0c548454a5275876812ea2a4a3b49d16a7483c875a122a443c9d3844d4929091353843e47a8e1514d914d1774fc748d91c2868b38a096a1ea6c857dc71c759ce146ccb) (br 63 (pk 8 15 0xc727e14c0b0a7ecdace5dc65cbba1e21e5ed371dc5ec21c66d4d59c2424e9090592a55f27e5f8848508579d28a84ca0e1d25f85448dace19a9b9573ec4240c4a105aa361e4849321f2549be11213222a708334554dc9481547357c62c7926a18b25cbda122be8d9becb90603b17233671c8359c5455721e1c233484a6e19b14c2ce9b8be7581cc0e6cdace6f8669093645ec264a6ace4fceb2fca319716726eb184e8cd16a1d2578449574c42e2535573e4fb0df0891f21d28a97205a434cd1154246c97e094ac69b8a69372be0b24249fb36b384e92921e4fc9b86ccfb59cafb2e759162824d43963c93f54490931097514a684c92907712e84865c5928a46cf510e5a88491510922a4e857952708868a88a2a7e92870a2a1251634549d18a578b49452625a9d21412367a8b1909282709b21635c4af89296914357c1d470a8224a9f97218a2ce3b53f5844944950f5145a49f84fd5f65d293accb) (br 148 (pk 7 13 0x87aee0835a43acfb50c9f8578599f6b384b89f86fad2c589fb46af8988ef10f0b34dcaf9d6ab8928424971d69f8b4a861694dc43d3f56461c9f9755243ec5a49fae659d450929d62925a44349bacaf488793763d576cc1964b8b32d24c45cd3f16950c32c87a9210d5a53730e0eb524a183bcfd1363ad3f57c3166f825cef5a443d311962cc3b4b495f0734dceb55dcb) (pk 8 16 0x1d22b25444c55727e778fb17b2866f8b4866a8a21ebe84e9f62fa166bd80faee9b9d60eb5ec3a57306fa8a46d492821f643c3ed0d50c46c86a7e0909d69b859907262364748ef5cc66d7b27eac84557108d2fa4743eced50c9faa21da3bc25c879be1da07d1dcd98d991628c1da849669b9d60773acfb55c1f6748eb59c990ed0971f26f8ef1093ac1dcc58ef1d69f84751550c4248a8759fa9a94113f1f62fa758908629d63a4cb27437cb48b30ed212758335591ea42433a9a9d6aba6e07737c7da1a1850fd5a43d4f922aa88364f50f937d490fd5051b57c0ee11644aae50c0ee8aabe1469f8688989062f89f9073bc5145482a93a2d25799623a3b4868fd26a274599f61fa1f60551dd0f5142a28a8b29695144d55910957d373ace1)))))))) (br 205 (br 175 (br 113 (pk 7 14 0x13a0061cd1531c1f4598830e66083e473003302a697722a24a599b200614207d06c95544a4ad22925a88e8d92d20a93451516a7088e8344030a1a3a6fa2a22a4e97222a151494545152a424aab982157494d9282292504b53d453437c1ccc107327551001aa24751117929a1422a25345b37c5aa2a7589a9151513645a8a494d5a430e39839ad223a5a8a622a3045a4b520d13) (br 143 (pk 7 16 0xbd825c1b1091a28a8c154441d6f09522a2d474ad22d22e55707683e41c77001a3a2a29a870957534ef0019213b47497e0e10dca0857a9a4d4fb08ead2454455ab0ed1ea608304fb282a884558b46c545090e11d23ecaf20c62c35e0193617e4b96f15e4587682a41b3ec21cc72cc2d226aa89c22d25451d151424cb) (br 183 (pk 8 16 0x1723847a8a49822a27c8ac8b6a821f6a4ad201b5445453745413506d491691d2a0a0e12506c3d4acaea9f8b482fa922d2a0826d491413ed971251cb3ec5faae1f233a4d5154dc20c2d28e97e9f84fc9b41d8b11d18226a474f918b0c75651527e578d198b18b65c1a562dcb2ae1915d45d53565c4447dbce34a2b28a8fd5a551036456ad23ecb50fb2d2628ed1fa3d40c287801a229aa920c53025d5350bca6a8aa6e13500c5b5755042d47a8c516623abaa7e7587683b90731c68c0ae5a9367584453524a434cb1252cc3ac15c9b3ed77) (pk 8 14 0x12106c50569169524454a4aae1b5615510ef4fc524565a5149604564a4aae42224a9f800cdf454384ab989615510030b94942e51d5a58b1770035a4425571095049fa1a3021d6ba88a85c5153ac45475aeaaba6e1755a44258522a1095d5411691fa3d54946c2e48488d96a23a5a4849c211b384d90033a419a018d90cd3a4bf1411da344365750e11e48d8399066384d4b926e26ecb97518b46c848971166f82f82f88d952599f616718ea88a0ad200331d7b001a12485370b94fc00c9f884a6ecb9d63f88e94d26a06e5f89a876aea42414d1d0ed4942c2849212e43b51b32c1c23987095e41801892a7e09d70c4d4b93ac3ad3722dab)))) (br 166 (br 113 (pk 6 11 0x14e1d6484609f65043623ac9b94154412a6f94124ab489a2d24c55700193a3041be8aad200b455376044345dc255694548e9a20990ed51437d7559c5d5770c75041be4286f95251c1ccc15a513) (br 143 (pk 7 13 0x2bc7b87bb560af06c00c8b17326c599f606595e6ad671731a2bba822ee3dc3dcbba4246c2eea391b2427db021451aa3d446c06d45116354599f6b3aa215e21a15e3dd4518eb984191d20e3041bea290d1a231c344cb2bd6704b8504df20d6762c62c1c20d8bca8e32caf46c0f2198344cb2bc6091b5dd690c11161824d83b9da11a26cd10c599a5dc608b317d236006c591600337c37c9d1824d9f61a221a8e8cd5a557) (br 123 (pk 7 15 0x2f655cdf0d11be5782554538428a538bc91537ccd00dad2262909452ae19a9f8419de2424345f1a129c29ca30c093f51421aa2ad2bc821486a8a484d15cc515410cd01b304578198628bd13a708d528c006438af22c3143a4cd2ccfb) (br 83 (pk 8 15 0x1253349889f91332c314a289d0b08064dc9b04da2a6688d9ea6c85688a952584a28a891510f5149d38405a8a9252921354549f9c219a9888d813ad28e84c50d1695845cc5053f2d2a28b398746c8713f14361c5a55726ec5801886ac24d45f00327e2c23845851d262c388a94555c2d2c38b9aaec5862ce1068806a2a6e4d89f85848359d1337c0dc2f806d8b26e5147e93624a1468d9da1fa1166680cc5f0031fa4d88b274e13ec5f4b081cc1b46cef) (br 213 (pk 7 15 0x12e21a63863a6e28a4841ea3b48305326cc73446fc5d4c08c72d24fd7326e1c23346151d1d6b39be2fec38544d50a346c8686682793a22d451453acfb0fb0e18fd59c00c315614fceb0af1d6458a28505453ac748ed0d11da9087a9b20064e99603641892876a7e39806d671d66380188b17b0d1545254dc3b46f8fb46c7f) (pk 8 14 0xbfab21455443ac6faeab397b30e00331c006519be2ea604605451452ea768579a29089890d0bab8e6f8d155c51421aa2ac29fae6145214604314b0a3a0c231d150bc9063151b0568c5474aca1a27e5ec4fd672f2a29be28a12a31431545384779a2b4861cdf17755cb4851ac210227426c2f9bea28438fd09b1fa4e87e98286834417c9518a19a418b3116708df46c0f22fe5d47e89d6f5453acfb0df0bf21c9f8af0790ed4fceb1810af5ecb49512aebe8a093f2e6c585048315e3acc70d12823b41ccdf46c59c33406c519c2ab8eb4dc00ca89571fa006c5859d510034fd611411da37d1b0399d69bba60060be6f8c70df1a2b48688df46c9ba8e03647428c17c9d38406ccd15e1610cceb3ec7f)))))) (br 112 (br 138 (pk 7 13 0x43413438cd135a33451c29d8b3f437c37cc71c6312d2a3a28e3356d5444c5430a1adaac85483c8a905d3150d09b2f26685bd09095214204c51522eebc98547414754451caf37c214d13f54504d8cb08b1325b45e9d6a88aca8621a9f84e98b08b514b485c56d544688a8b0e4fd5743c3025e8629814d45e54516f14e14e4d8bd0e93357108998e0d16250917151567062ae26145c54518110d5c53555d37) (br 154 (pk 7 12 0x50400c7683c9663022de879d6a28c08136309d684800ced0628f2598629d6a2ab228e38c3ec2b45851d3ac22cb310d1b12753111d3dd45075a1e4dc4dd87364514b89fa28e1b25684dc572de75a12ab81fd7b0c3913585470768bd15a879415bc51c4dd570ed5842b4a0ade5982b56f4c551) (pk 8 14 0x1311ea0c727ea88a8a827e86954711b0bb93a7d89f871b4a23662871b0ab4a921f66145a549286b082da5a4eb3147aaa28e8b4846c006668a95a5855050d10d0f20068d8428fd21a688428ed0953347e86690d20c2bc9b3ec564688fd50431c1be0186f8d1214215413f43eca095a006544878f717710f214fb022c694354133433426c4a84d90a6fa3ab48224a70b394e51ca31572de00389d4726c474f704ea1a2d28e8b99da23a449969f862859d412361be8799a2ee2e26b5694342e6c296d292544ed4c426c6382e95221a628f500321231c5486c98a8e89f87d952568344a93b447c7d8ad3f43ec4f88d9da669661420fe568569da1515bc5dd5717959c31400c9b0472de458629be10a1fc5a84a98a10256a1211615ebb8bb88b5bcfb5a51d13717155c274768cd5bd0f3ad45))) (br 76 (br 160 (pk 5 9 0x1b3d46957d21a3f54501b2125156113516f5d5590b7836514514aca4a3f551) (br 168 (pk 8 13 0x8705183c93622d6f045ace3f83b43301b3f4c2a8e09d28c28ca90fe719d60929c6758af3041c60d9351353b43b5454c45ec1d6ab96f4245d4b7ab22120b8af67598aa28c280d8ab96f1095ed350dc866a29d6768759fa16f65c06c7901b6b45bca29fa5ec1fcbd8e3615250ed0eb3f4565253045e4b88b7971424899670c086607306d572ce01b1cca280db02b89d62f2226515713a406c898f4a8a71a2a9b806c898899593a5150929591594d406d8100db02565151151daa2ade07906c13a2b8ba9da036a297d65d573ac3aca2a7e2fa0369a8b7aae4fc5f4df1b23a46e5454c50f) (br 179 (pk 6 10 0x1251474745bca193722a4fd590d91d227e6f8bd8fd4dc2cc1e47e9d67d8748df26e3ec38c7da1a1f6be87d8eb3f57151406c614b8a8a5d531) (br 176 (pk 6 8 0x10921a2ae51c06c86ab244d351570d94249fa4a0365d4c28758c14d406d4910750d1d0b91d23645dc7b92e1a238c748d92cc55c5bc84a8e2f64d45eced4dc34ab7a1e7588490f4fd45) (pk 8 15 0x2de3b44c4bb98543492a4246c06c59859b261d2bba8a16a2cc32e90a620815141e44590951ceb033304fb0ed1ea0e94547aa861d203675a8a878e9886b325f406c3a6b7a6a1b286aea0b55d40cd0d4845bd8117d13a0367690d0ed6cc5bc4e86e4333b45dd0d4d5454dc06d3f07d8664348a93f0cbaea4846150d4dc322c09472de21a6443ad472de8480da3a5dc38cb78f51a94245bd775c44743acd909b9d6848cb91f3048aab29a8ba98127e036d087588f915605350b32ee1f6758d127e13f37c748e313f3650d01b01b3029ab3aac89f9770df61432e5bceb3ed1d2fa0d906c37c759fa12e45438ceb5f5715144848a82f41b16f4d426a0d8d943471aea26a03686ae20363725c50d1733b5454c4036514889d630e3b5310ed3d4036e58b7ae65f51d52557))))) (br 94 (br 160 (pk 6 9 0xeb564b08b7a1e2de4351b1dd1ea19a9290d4fc38c4fd255a47e8898019d630a848c2ada1133ac9f87599a7a85b5753f425c2e5691673ac59d3f49451c62d6f4d551) (pk 8 20 0x15c604ed1b2878ba9093ec7e8d187db022e25bc5d4d91de3b5091ea58442436401675a12ab8ba8b78c2aea3455749490ab29b89a8759150a73d492ae224a1d27d8ed1c622a1752d2758d9424116759f613a222564b8a6e16d3ace34943ecb69313b446d1d65c1b23bd090eb1c67d8ed6043a4768768459f6759fa14638cd155c4c44947d9c63a4494d90ed09b2b25b525084a2a10965d255a417c3789291d22cfb02104d22a01e9ab161024d5590c4a2ac0a6e758748d90c709b4dc7680d86f3eceb3f421c7495e3456f05bd0918e584eb1d238c22a3f4899d61ea71a6e0b938c704eb3ed675441c61f63b53143441c638269852de10a3145a840ade7d9d62366c800cb50b53ece31a28e87d9210eb474fd1ea2fa2d45f5371b23451501b11d58400c2c2ab9f6a8a6aa3836471a42454b388a871a4ab48c58988fb38c4c48aafaa88869355854308d8b92e68e91521a0ef2dea8a4a0ed1893ad255853f)) (br 184 (br 160 (pk 6 11 0x21247dad175356be8d5a1a0d52bc6692521ad283ac873f464d6d17552419a3a87596d49415aa2a6a28a5bd0d5845f446ccd0cd2ea2865bd7d3d45bd3508717559cfd0b38ea0eaa2a4a0fd21c929435b551) (br 168 (pk 7 14 0x2d24fc7595a1d6be84fcbc95a2f26157d3544fc9099a1ad2b42bd5909b95a8488488d1092f2569d613737c2b4eb335150d121e7a8c281450f3ac144d51b5109675151ea1854248a95a9a87a8424eb274514ad0f51d23bc15c1458b3ac30ec5ad208762d3f3352510f12e05115406c973a46c8f50b7a4a2cea28a29f6759fa1663e459c719d61b23aca1a1eb68425670df13759ca713738d13) (pk 8 16 0x70c495ad0f53448983a471a1a3347d8d5ae6125424d5892aeabeb2e17e23e6f8fb0fb3acfd0eb5b443c5d50d1751b201b65d732ce668b99a51735ed7d17d30221aba8929de2ea212b7a6a9bab20d91d23e49b96710f0449f63e475af64d56f5156106fa1e02b3ec0f27d8cba1241884aea1f67e90e0c75cc7d8019d24d83a4030d15b43ecfd5dc2127d8be8fd5bc719d61d217526c47cfb4c400cb90599f6848f51453f421ea28b0ade38ceb4d425cb08d91de21a4d5591ea1c621c4da8a0576045bd0915a1594252522a17d1e5453ad3755c19a191494fd1975cc3ad575141de66945584455594fc2cc4843ed253e45d5310baa1a17242465ccd4956920e12164c51492ad2bb93f17d13f13f37c6ca8a21a988f50f538d671770f92ee21e9fa8a4d56150c16f43c13a87aea9a8bc8df1d244c55d1b23e26a3348f91b3ed4507da8a3acfd08f9b11773ed455a549))) (br 155 (pk 6 9 0x1e4ed1a21d68485153524ab083e54559c3a4718eb0ed42557042909175484645453b4234f512528a66ab22ae5650d) (br 185 (pk 7 14 0x21a2ea2aeb096f4747a84755950c928b0a7e159434b68f54c43d47c82254714300732e669251aa5b4f90cb92eac9be1255645bd8b13f50c55cacb2e2eab69da21a27e768cd0032bce9514584b496d0cbaeea29755245bc262304df197354434e955d35) (pk 8 18 0x48442844cc59895d49511b09b31cb50cd3bc2145a85a98e758429c61c66a8638e90612da44c758e31aa424689795445654345428e38d31175143354718e95650d0a3a3a22a355513f4362c780d8d8b1664d6f0cd075ace1d6b78d2aee8e8fd0e34357916f1d684a8a15729c1d6b0a7e2b22cebba8a1dea18e34943a4719691453e421a6f8e32d2988569d605f07c2cced1d238c7588691b61d470018f223638c0ccb69975142d50d1fa28a98a8e00638d495dc38c598eb1f20a938c38c8909528a7c8719d6a88b48eb0eb19aa28a296a4243acfd0834354759c2d4514f9262a19f61451694c422c7f0a73b4748d51d6ab875aee0df1d2a28f518b1d2989070bf5dc15a0d833479204eb5bd0f))))))))) (br 25 (br 229 (br 125 (pk 8 15 0xd8946176b48709fa1c2a487ea6e26ea28418a313221a13a4d4a2a6228a599c209d14e66847daf3854d55c2f2624535a155c3856f14d2aec3ae630e2e6598c390630e5db6614538c2367e8255452742d4a2a6208d9467e837808c7728c9d22428cb3384385090768be13e4e97214d20c0b45e84e9c25199abb800c5c90d38455c3f4a10f92e4df01f01f2e45350d3441420f9aa07f2a27085a9ee1726ab161723551b05487b946bb98738c61ca18424f755c04aab9be418448b498905f5341daf1a621d27c8018019aa4dd9355c26aab94d157515732ec0bd3847194610a548c587bae63f9664385d87197750c10e2cc51b0ea38ac83f6035244754728a23a5640528ea92514bb084a6ec58b489bab22eaa282d8775441dd0964c4943f88794524a474a350d6f18b05f9935bca3946087254bb55ceb) (br 155 (pk 8 13 0x42409243876a8e0233b47f31c424bb86387e8de36a564770379522bade2a2252b18b19294247f1512ca5143b53529a12a6691551ceb17730e35a2feac94558ce314517344c3347c866982b181e42f0c3a26016bba8e2de58ce331c5dc01e3d4c70f937c66ac63f8a392e4184f8434ed2123f9470e92fc51cef17528a01b26acbaae226c3860ade28a3047c89758cdf06ca6a4947a87ca8a2262eea2a2a28ea69c62f24246cd87037b5624a425751ab61d773161a15146d5590a49452122f8bf62d6f18b2deab9d639861ce3068912454e104f9de6682f49912a191494a11da314454314ed1fc2645dcc391538c873ac1de929350ed5148a90d424bb) (br 135 (pk 6 11 0x30e5dc5dc7f0cb8ee2525fade02b09894e439be1be5f8a684c4773144c4b90988fe5f9d65181324a4770de7585f83c9d64385c8fe29cb30e1226286759770ad13a1cd6f02a473113274e129ccb07592e29cbb) (br 185 (br 93 (pk 6 11 0xd913a3dc08ced02249f3bc5399a1293bc988b0a7e848a69351495a4b784e8f7514848118cb4fcb19c228a3645a45a9d20de708c744c424184468c73b432ce10833a487) (pk 8 16 0xb510930406ca3a7e0360b506c90a8ec383b41b2fc3162f94d21a1d2334548e67b85c815a1a10aa285087e8a9434b0847d631eea2a9a0be1fab886a90d2c2a6a7e05506c6a8b909fb6658d453e42642d4a701b3542650d304df0e90733dc0363996300d8bea69be3f87b8a38e61ee4386f8ef1453b5090353d437c7e9724b88491f0873dc3f98e1ea3846881cc2b16928a424e11a22422d4849aa7b826247ced3345c9092fc09a2f82f94e21a056a28289f20e64c4a2a9ae39be5187688721200f12eb183b90e63884866a8a14517cd91d27b96611a29c5482a9b20e1226a68baa624e859a1205b26223ab4898a42a388e8d552426239a9ac384c8a69b22624e89e16944cbb85a9211d2364514f551c970992522a416c55cb52746c8a29291521454247093a364a74fc3d4274b921228a29c515091cc4843550900321a5a88493a439ee1f250c16d4728a262274875bccb)) (br 166 (pk 6 9 0x2fc38c9496101718a454e10073358710d0a308551d1518a10638d13344434c9828d4761c334c387358cdf0ef0bb0c14fce31be1630bb8e69f9c605f254658c52eceb06f94e1d229cbb33525) (pk 8 15 0x1250639be3ac3f4ac9891255956316d2cab7aa231e6bcbb96f514515490659d63a425c0c241b0e6f8d11c6a38454ad24a31686a8619a2a267466a2a2c6484a486fa8a7e8145ab13150c37d454342122897716f514ac9570bb1c6b1a4ab888a9251a23f43a48d96155c4542c2c58e94947eade12538c8d90d01f21233486ac29f8758e31a243443407ce318e0deb7a4aa197a16337c1ee6a8ef4243bc58cdf334196928fd3ac56438c6f8eb0b69d64bac60deb7a8a0cb3bc01b61c7337c1f4898b938c2d45b42d51d314668fd3ad4705c9ee2c66f8e30df1de668b78b1a4a1be669d6a1a520c75fc2cc9f95762c4fca38a390d22a0b60b656a8a8484a886946688df6bc65c5958b145316b78a2aee2ae6bca18d7a8ab190611547414686aca1295953f10906396f2f466a2a18e7eaa22c23f54961ce1)))))) (br 112 (br 138 (pk 6 11 0x28e11d70c7e9472caa888d84aa1a21a6fab228e5b437d0d1fa33545022c9534438ca704592a106508a737d4d0eb14332d0f05f0bd38c2f46687e8cd5140aa638d598737d4d20c424334c72cd37) (pk 8 15 0x5c97f21e2e67da8a5441b286ad21b25147e9091095a43647e8209dec390f17638d3f0d913a07951427cfd09514e3eccd20c06e779161ea274cb03b10a5146689d2ec8913113161cab89b842ad22d4731410f53645149d32c06e548434a95141fc3b46fa8a0fe2a4fb3341426f8a93f4514b520c5948d9510a755c214668b9957275451412d4bb0b505b504544668d911d2d45cd452ed3f17c37c1dd092824dc1fd0f062b0e2e4a29090b38fe0aec39f6212a08a2a1e4582b9960fb47416cb528a718594e308732c508c52eceb0cd13f3f4848c516a18e1da29ccd0a93d4504fd0fd07ea82b196a418b4996838505090a28c51ea3f82a94522cd90768aa10d3ec951ea5485389f09b9d64a85389f1daa299a03f8de3b49531cb3)) (br 94 (pk 8 15 0x4242ed6118e758e911d0eb494e30eb23623a7180390d5853f0eb1c61c68689f8aca5231c3bd090c72e466a4aa18868254c10c1494e304d27e6ac3647f0872ec459d605708b2ed250d929ccd5341d24a9210ed1d22cd2508f9de3451d0e94c4898639ea1ee1d23bd6918ea181494d0149de8e83bc29424899311ea9fae60b33ac3accb1512ec63a1e1113ac1767599a0353b54d00c4a9116758b90ef21a66ad20aa1c627431ccd494899b21133ac6691f5442cc898a88509762cceb3f406a3084a9724350916317231c58ce33d54113108b33475884a821d638d5104e90e22c41a867d83a47f0ef1cc3a47d91607608aa1217c7f32e55c733ac5dc1d6848fe29cb30eb157454454f50a0a26418b338d37) (br 166 (pk 8 16 0x831c628a3eced00dad221ac3877a4a1ee6a87e94528e47cd10b99066f86c84a982718778609c61066f9f68e87d8c70fb3dc08e6f86f8ae2828f85482a9be3f82a4df3dc1fcfb05726e1fca720c1fc5a4f70a3aca1fc7b90e0feb191618e0ae22cef0892742249f0ef1b253976668658a097618a4544e9d231c0ae459be06e2146083797610e1dcc738d1303b8fe0ee438f70928b19da344c701b25c3f9061ee4586a88d9b2658e33d458c4fc8513731c30e6f876a6e30e7da8e1873ec3ec59c771fdab05732c2548a84ea82182274fb1452a2364364c12424748a9662ae659c61422546284e8fd19aa090f07f3ecbb3ac43461c5396924a3542c2628bf14e1160364f8a75a4df0c11be29ce34741523f8768df51c30e6f9413dc20c9884592112151422d253bc6c8b09be5399a0a932c364f716738c38cc73d408aa6eb39771774fc7f1252824dce3003b0e4dd473ac73) (br 148 (pk 8 18 0x22ca73561068f86685c9061ccc71763ec2ecd594912151c5dd57084a8aa09960ad12a01b41c98952152254c10608766389720c2749884e91214e6089722c51ccb0cb13f42406e2f99a5d9de14533421a6884b9166a9ee24a13f255450fd1850cd2cd452e41da335454c42622cd4544ce91450ed28a2f87e80da8a1da4347ea824dc9716928e608214cd21219a425414fc5149f897147304898304a758c8b1ab1ee2ce4dd47041ad2106a2a6230e5053f1473047337c5144c407442a7e2cc28e3b98214239a3a23a5049b844a8a89890972718234ef18e1654fc8b0c72cc354b387bac6a083dc9713155ccb16338c38d373d443cc3884aae26e26eb193f0cd27e398b093713758c8b1fc262768f50732d4e30a092e1c69f9572ec22c5a837c9730e628cd1fa504614628b51fa16a3f4aca8a7d93751ceb) (pk 8 16 0x2e49b8fb514668f51453f43349ba2a0fa3d4669ee28a8f83c89706f2cc658768e6448418fb196172514ef0b922a3f459d0d03b20c20c7337ca705b0b524a3d4f922a12a758758758de5985f8e63f837d1514328a928a2a1a0ed1cc6387f4dc4c416ceb3ece301d9da3ac1da7d92a2a4434a710d38cbb0868baac28e9132123d448531090a3a4947a93150c434b0a7e0be0764c4bb1131727487b9b223e51c44cc0a622ca9f9bea288e84b8e95147aa921661c6608a89454c48485c9470fe2a25145a9c636e5d9d67d8658fb3561be538768fd2e41b2aca1a31c3acbb43c19d3ac29c718758f276a8a2a21da65d4549455ca89252921473ad453f41c6a29ea2c60b33ac2b4b91eab2a2a0df5150d4dc99)))))) (br 175 (br 113 (pk 7 13 0x8701192a0be7a855cb48be708b90aca2a22a7088d8c122a7a8b921c5b05f1d638408c7711527c4396622a22a2a26f8b4a4a22ad19b21694fcb50b31822d48a98e2d20caa8911063aa28a9d60d95945a85aa2a708759722ea2a4494c10c1152a88d90991592d5153d4730bb08a9c2548c110d1c222a304f555c1ea6088e937454c703ea7e3d4709152d483) (br 143 (pk 6 11 0x1092f61a229a2822ec4d8b331ce10e13a46caa22524541a27ea9a212a8ac61795cc26d8b0c1524345510e142557) (br 93 (pk 7 15 0x7d99a9287d8c514d3bc334e14744848483ac2d0653bc70a3a24227e8e96a15147490909314314fd0cd4944251527412e6588481b84d8be16ccd3bc494899d22d24fce106f0df93f0be4aa3a2826684a9da07f254424c51da142314fd0ec0bedf8b675a52226474848fb354384768fb1de8d83f81d9de11d0dc439060fa3b47485a4613bcbf9360ef26c1d8891dcc7) (pk 8 14 0x254154599f6152424cb0fb0b331c2d4cb3a432cd9039963212418439166f8425691cf18e1ea84865b46a889bac61be504848a0966bd93f3ac1da1a2638db9373ecb305b32dd30b51d23843a4af077040aa250c7c8949814fc8303725cdf0b33ec25c8382d44e9369f9de2ea594b484d8c28f542476884ab29f8d89812425a5490c597213a84aa2212212455574dceb1691d23ec5444589737c424b4937292386a893f3ac7f65c1040a4ad1213141021d8b2a124fcbf14113f3b47a8be14d17c474928f53e48386f92e4fc8306f32c2ea31465ccb3ac6dd3f22dab)))) (br 125 (pk 8 16 0x224af1670b0b0e2f8af06295e708ee0e12bc514eb0e1262db870b2e46c7f0770950eb212c381e95eb38c3ae64380dccd212098ae62f9c22ce14ec38f921c14e3b8a396721ce30584e361c2ec03e7190e1fd6711d28aa39d62d86681dc092a690d179515df26e10a19aa681651d544b0b0ea384296150c147534cd0429421124a8a916a70ace2f8908b5212152a387082e4708f26f82d4e161c84ace43809c7c8748beb395e418384591ee0a93847f1450fe438a380ad471fceb2cc6ac2d25d82b8d55258701f2e60bec38878424bb01f2745ab0e2ba862129b8434370031454345a54d2ca4dc5357337c2d20f90d1514258751c9b) (br 155 (pk 8 15 0x848769091095ecc3a8e0fd17c4242fa8e2f62bace09d1dd5702a2b2884ad27585e92eab87685a42b157564275452c61dc0eca68aba1a3147337ca70a89fa14d5650d14d2ca8a84257b12e0e66385ed7337d4551c9b02f99a356708f51bf58c4544ba122bc00e6f8ae0e11de42460aaecb83d5132f612e3b56711529a56415eb397351425d0937c514ef51c0fe28e399090b5304df29c8305342b894ac6758fe0ef0b2a5211a5a4bd3ac3faaecb83041cd4d37ca70a2a9a1da2264558704729ab39d630e77a8e4584588990965c4248a98751c3ac8497e31cb302faae1eab18a28f559c44c2ce1cd1531c454b51824180ad872cce3) (br 135 (pk 6 10 0x1d632c45865aae1b21c2658459be5384c98727e30e3d4708df5cc09d1dc4a4a29367583854532d5765c2c63fb5631c226748af08922a7085fd6d09b51461d3f2f61da15c2d87755ceb10731cbb) (br 160 (pk 8 17 0x848baa7e1ab4256309d1c631c8daa218758c38c63aa22c69f8af17218e66a4a1d631c719ea16a38c84a1a0f558cfd09896a424758fd0fd46c15233420cb537c71875a4a3f56906584b88b16612e658bb18e768598af27e7484b93f1161ccdf1c6b383dcef0e91be38d67595450424b95d41d6849ea19a1873ac71ad292859daf2e6a285989f9be35e759fab1a521654fc425630ad2365b5511ea2d258c8d9fa0cd12a212b2ad22d29f8fd4340de5cd0d1672c69880aa7e1ee2ce639663ad453840de89875853a26b48418638972ec5384b8bf6ad451c61c664c3d58712e1d6385891b29f83356950c27eba87b9ab51438459d450df44d695cc1d67e86c8e31ea35ea28cd4942bc66a36b18418668e11eaa897347d4d) (br 185 (br 111 (pk 7 13 0x1654353124a09770c9fa8a1824c4b1898aae2c29f8fd0610ed4c49fa8a4c87e8c114e23a1d2a282f9ee28a8f95e0ad514870d5145584515252420375151f3349891353405f5154d1454c4e114727e3041cd3106094e21aa387f21c0ae9f89718b3344387b8772bc89a9a0514fc515313848b0b4a862d22ca9f8f951411ca2a9a14d55d1f00328a27e4c44c54526413a5153138400623ab4a1a27eb084fd695154d51c9b) (pk 8 15 0x2f8a290e26251428a98aae4d823a26166848b9045a8a46c6a9ea10d25c5153117244c1f2a28bca9a579d221209d17d4538426c264f50aba1a3d4a29c26c851d87062c8d97623aa384da3eab847547176c3a9a18748455d251254247a9822ca3a6ab9ab05b65c0be949451454254708905b3842d4cd212514bb4fc61c1cc6a9614fc6581d976838a294905a9361368497606155d1f25cef059d3f2ae27e41cef0399f26c94e13f59cab8669d23f826d4d47cbf0f514d28a6684b8af04ba8a4394d35474820569172262a29c21aa21c274b90d93d4848849066585785399a23a20ce10439aa385092ec1440de3bc9721c08732ca68e914d15c972bc8b00f0539b22f82f8e921cb30f521a2c655c3e459a8a1deb4af205b364a70a29c2355091ccf7)) (br 95 (pk 5 9 0x17a2f23454d25215c5385383face9f8df84d84d9de53aae17229c4c4538aca4aab8438eb59ce3) (br 75 (pk 6 9 0xbd0d91de5d8f70a29d6a38758584eb2f418a514eb4a4b505f04297210a5788720c4a49b37c1ee5787b972688b18d90ad10a12a4389b37c2e48e85a83998a948b184da8ea29d63bd09) (br 195 (pk 7 11 0x2fa8a86a9fa176364494e912538cbd1852ca708b6898aca1aa24a71aa2312b0a7e0e32f4868e125218a92a8617a2129082f50d4c41c65a91b0c55851d0c5057a3ac2884886a62b29c210937c21ce31c20d68faba8548a76151d0ef1c224216ceb3f52951c35427eb29c2a487081aa3a3ac0bea382f9ee23a719be0e637c304e30c506f454e10baa526694e05b2ec27c4a8ad38c3e44a4eb1de38d1d0a70832eccd4954d) (pk 8 13 0x1c2db93f0454a29d684a8e1d6bd8638df1c6b3845967316ab844ce30a3b6222aab9c219718b5349faae1b151cc993f59cdf0df11521a514e142437c33484aae9281422f9be42442437ea39beb3af64189f86f8e359cbd9570568b0b1238d630e11be1be71ace00b3845e438d8b534a4aae4fc14e6fb2e41bae07331c6c85c87921222cdf05b3ac5edd30638fe2c6a184a8eb59c9f8384d124aab97628a4fc5255765c23a37d630b51beb393f1151c21c2a692555ce3058dcd0e622cdf11d26258d790bb10e16520c59ac61aa58cbf8e6849ee3262ca17a4a51d29aab8419a21ee3bc16c16d2922a18e4fd453ad0951daf))))))))))))))

set_option maxHeartbeats 0 in
private theorem part2 : ClosedState 279 (0xa0000300000010000002000000000000000000, 0x2042002002080082002000000000000000000000) :=
  br 117 (br 99 (br 175 (pk 8 15 0x1e25445356914d0ed55c30429e7e972a8a6a0b29fa5b54111f5345947ea961fa302a6aae1073f5694a43443823093555c304184f119a3f4ba8a698119a3f4285871835d57f52c0e65293512a12ac385483793a3f4d11af16e304ed544294a5ad28e8b28508b31a2a483a859aca5b5410ba9422e459aa21fa2caa48b28cd544dd18714b2d2a4883aa28e8a7860835aea1667ea9655c3a4a087ea9ea8a6a8887a8b686eaca5a5411655440deb28258254b75a5754741ac4a84c9729aa121320ea2cced2120ed5849514f2125288481eac2b2860cb304359d754845e4294254bca3a2f2c0aa20a55ec2bc4eb02a685d57b56426abd81bca12ceba82391f18153403e4c8e95649d15e0a11727e86e8bd92a4c8e95454f05293a09d2642645c9fa0956047129ea89a20af52cab82dc9d564b51a72b212a4d412d59264284b742515) (br 165 (br 154 (pk 6 11 0x1dc3a54f16a2a20b521c4c49961c5ea3a0773f40ee7e97b5441dd792da2f45e54d49416a5985e96d454504929790e953d510991792d5810be96a3745045a9667ea2216a3f42744c4bd4542742c6a89fa0a5544bd494b9) (br 168 (pk 7 12 0x5951d1653f43f5790c2965165444fd0b89833f474899454454f553c2cc909da14a4442f4fd50427462cc49fa1b93f48709d1653f49915919a3041363594a003ad2c484daca7e97a0bfaf62cac394a01a335ad5352507f24a17f12c2752522a2e49907a8dd12a8a8e204b2645c4b93f4d1) (br 126 (pk 7 14 0xb886e5495b47848a9215945245ecd7888a3a29ac5807a9e51d65090b4e60c4854d5b444490ae23c83b911132282d38bd2e22d2445290552da53c8ab060f2505475d4172a28949712920c2a6aae03f5ec8884d8ee2e450ada4e85a91d1690995952911d534595211292da30a61c1857b16962d65494c105aa5229ea2925282534252b29410c298b595256bd63) (pk 8 13 0x444929150f122ac385352519a09e2646696624a3b4b90cd18347413c992d47912511f4746e95e07d494172a2915214494e92742cabc838a2223a44466d252141da5991f1154c4992a416a3b4264a94743751109929a2ea5e8359529298224216a8e91505797a2742754d4943b47a91529a06292b5a2d223a7892122a2d410a29a929364e9a21a22fa2a4b509b3b426cf56058911503f2226685987d49417a928cd29422a48492afe53c3e9a229a26c5fcb4911344a90b90b30fa5283e9a23f86cd9d0bd1642d4928fa22a2951f1814c447c3b5811ba2fe5e4d12a414c9891f1fc7b16928a19a2f52522229a345151c43b45a83e8a11756b5253056d)))) (br 155 (br 148 (pk 5 9 0x19a92a9a56490814a3d57d3f42fa928bc9faba81ad99187645652b2b18424ef29a176768c397d3f557) (br 166 (pk 7 15 0x6140de7e9a21755a4cf830a644c5af6625511515d4b4ace19abba8228aa78a7a6a145302bd8c3aca1322547187e9423a54f0238de14a599a28a8304304bd0d58f266ad213a2bd150689b93125c4335ad5ec6455954425c528b0971274294af19b31606ec98d69715ec5ecb8aaea88ef51525) (pk 8 13 0x624595573f42a23e99a1153f4929a2424182a8945151484255093b42b2a88a88a95149085f5512b28485156515705cacaa88a8a8a929213f4514849ba0752a27e8dd454990c2ad22d2b28b08b4acaab8ba9695642ceba8164a50a9182ba80f99ab29595445847e9654842ce5a42657d54413253d5159515074874af6a88c3ac22ca0e96255158c424a8ab22ca0fa3a4b955d350f11fa30a4d43f5650b95d42ca7ea4aa889aa1224a3f569504bd089a12594908484cd074aa26ea8a2f62d2152a897a28a33aa893a28a3165ed65039b5a29551335250264bd0e93743a49d19a212a3874a9ea883749924a19a3757b51515092b822a25e89d0a0bda6e87a8428e92f4b94d571))) (br 160 (br 177 (pk 8 15 0x2fad58c5ad27e8a29520713f55116e1836ac5ca6a16e3b426535424594124a8a6a888668b91bf1355dd7107d0a93b45e8a519a2fa274668ee19a888b969d2501acb4aca5d4fd0b316e9297b0b724a33e7eb2224ab0a5214a1b45f49a93a16e1725452526a5e8a88b93b42caa893537497092b561523f58b0fd2643f43347ea8a5d42a462cfd19ab282f2d79fa0313f49d19a92ae20e208e7e8b48cd2a2928238fd5d411c20c749fab297a03e1da12511d915ec20c41d9f0475ec69c5d4beb3ec89fa9484195111362d4d0a6a8a1ba19a9295235e5baceeb8948d29295b4768334b718b29e252b69fa214f50bd2e260c4c4cd2a2316b486ea222da9484ca12b28d39710d696d19ad38b6ae2a88d78770e95445c56919ab286b466aca33ec89612da94a4a0ee252b4a9a2f20ee544789093d45e5774d587) (pk 7 12 0xb89791835f4b29292da222a79fa2ea53d4d0284555342f4a6a9e92847d7b06f60c214374991255b45c476892a9a5bace0fd6bc1fad79325354f5142bc1bab88b2b0630ea6a0e0e28882f4713a41f45e8a29ba4c8768bd19a5b82f5b32da2da2f4b8af630e30eb496d60c28a4c8cd1eab3a8e12e61c25cbd98b1a761cbd1a32ce5ec61d8b5c40c2888e960c28a6e8d19893f49953d51)) (br 120 (pk 7 12 0xae8e81f8ed2129a8749714942ee8e858afa4d4335710d79062ee7e866ae2eb88e8ed25d45052a4a1c67682a59d14a68a9a0bd474a4876875c775f41dc66ae2212cd8264fd2e545092a1216a2e41dced47d3511d0cd494768d15355708328a23a2f4668388b93b55159c23a7785c9fa1fa4d4b50578b53f4d109942547) (pk 8 13 0x3d83688f93a7e83f4b322a4c91115128a76854498829551514991828487ac972225fd4f0a91131654c42ea4ca3a4455119a13258c58c26551444fd1572ce0e24744c9a21d24d41bd3153d1514f1823a47ea422620a50e226c995450961c0a2c18bd1794a416c5c9fa4543068ea9216e4a54511114529a8a8b51210b9544a68b8963514fd34459c1b558cbd5942f5891852ae59d7118b12e1bf5ed8718717164454579316ab84a84a97634416c4b94ab3a9a23a5f4ac8e39775c4a682054d1515c5675152516d1292dc6e91503da3a17a92aa211d2dd4542424a5f45dd45092b0ec59fa05b1d49287e92561ccd1653741d226c35ec594a928155514540d6308b2b163a462cbea4a484fd2f42f48a925055316584154b6a2a3125b52561d4d53d69)))))) (br 87 (br 155 (br 175 (pk 5 9 0x3ce9a86154154465d691354244a45257d0d129eb2a423160c52f2424a7b56336f3aa20d159468d4f53515) (br 148 (pk 6 9 0xcb80398a18ab28bdac20bb5a54119756458cf51750a51bd1812a4c55a54d18b0a0a8eb4862d6517b5f42cd7558cfd) (br 166 (pk 7 13 0x1770bcace18a0fd345795ec4d45e56743d4510f1675147ea820690a9294d49595a40aabd81eace3145c49d047565510bc87645317663d610d1176b49715ec58463d7b2fea8a8a928238628a29775e45452530eb38bc821b0e3c692aca8a8bf83e57b5a43045a474a8a92826cfd4554f) (pk 8 15 0x3452526a33a8a95a22a5244555117b5142ca5f55128ab19fa28a454849ba0a8a4a165545150812c69a95a17951cb19fa22a2c69a909374870a894f3f418a18ac4b2e58465d650c50c51d2be9611612d2b2a9e29616e3156904e98abaab22120a63a443ac659cb08314fd2c2b295954525061d091ba212b4843ac65f458d4f54428e59d515951514f11552c454a3835a9ea88312c0a9e2fa3a55158c24aa8ac200f52c2d492ac6aca6a1e23f426a898fd24aa88928fd5a484a825e87a84097d0d6aee234ad08995a7a82b96332628ebd8b294f65cdd5146f461d4718b53c44d451652f6878a894752c5e467d1358d350b09630beb2eb4a9e2c65a55917d0bea9ecba8a32615a64dad0bd91aceaa2928de82baca1d261cbf98f53c64d470bb296326a3b122962263a456a9e51d3545571)))) (br 163 (pk 7 11 0x1455a40fd7aca6ad2bc8b49834241725856953c5c494a821695ec1bcb317b26c5ec5f15101baf6b4b2e0fd4a465ce3a8a3744a54111c1ba22a748be2f6598535452fa5044759d9b1771e229a9489aac22523c5f70b91713c44752965c2e4b0a9ec385c8f12c24a42e4a29295ec3a461c6b60c4445a88f8d6172518e917c3d417cf11835144252965d4b) (br 131 (pk 7 10 0x282b38b082394116ab1823ace8784954d15109d1513c54d61c11d9b1511511baa08a08b0aa2c3ac61675345347eb369fb1615a16a4d80d8ad0ad27c4d4b562c628ac94d0032d22d2a68c5494565353c41444c8929152f4b893517117a6297217f62c344598c55346e91d5854b) (br 91 (pk 7 11 0x2e59757c12e5c94559c15c07d62cb52126288e047274594408b2a9294840a8a2245045349d01b88e605452b43f4a29727d87d800d9757c2feaf8a61292f44701583e43c14ccbabe08e9f8ae1f624232e848b522aaf89e4d8849410b490228294b0e1022b4504b925c1363a49d0e94a43f48a972af88e9673ec5f) (br 67 (pk 7 12 0x66cfd2c62c20eaef9a31635f4d598b57c2d4849151494a4454a88ae3f6c589294158c2be2ba7ec38a68b0aa245460cc5ad229ab1854a9622a5a4b19455dd1f0c3b061355443c4345294fd5f0ad28a4a42a4608788e24182a5292cd4b65c2a45d51d16a24a1a2298928fa0472b46b12520c5a93a0a908334474a4a15a7a88916a788cd90f0473ec316568568a6102598fe19b00343cad09720c1d48e9653eca951567) (pk 8 16 0x47428c7493a24a47428d4d3c42743a54566c171274a08c5a7e9284e8c547421461c62d51274344f153431453c2ec51af6594474d10d1374598e953460d71132a29f61d22265ecb28b0aa22c29f8594fb24aa28b53140fc4c8bd2e50f0585211e2a68b495127e8e85449d4555f179149212af8505b714d58d1f1635fc3742e56918b2d25f55f296a78b08b4a925041fa474f12c2a88a097214d62c5847494d58c5f04e862a521ea5ca3ea58545b35fc34407cc50752b44183088d62c17c8107e8be18b3f40a4c51ac3147e9065ca9ec38316c2aa20aa3142a5450b3125315290259061d22f93aa587e92515f62c0aa2f85e9065c8b4a8aa7b2e08331423420cc505343f3145488d1322ba8a0d60d6494ad11a10610a3598a4e807cad09d0711091d4ad2a45149291a3a45d40d656a8a11608e92a9a629e20be2f454414545314b959c97)))))) (br 91 (br 175 (pk 8 17 0x17556468cc59150794244dcd1884b16cb855d3722aaca6a23a11d25ced04dc8b4d47a91d0fd09d474fb0ad23a76b5e1593b47d911242c287ead21720be4e8599168a88a9850a115abe85958b2e4175644bda6a3d42f5154dc47561425511610c54a4769350893f419a44aa21fa5b42b2bd98a13230ebb96d5952105a9c63f5695241155ed511375d45a44a8b29663bc8b0ef0c50bd2426052917f5849911538d8704ba52252909da0aa17a5649aac20ae5ecc087e8c15a4322bdaea949371c67da9a21e424595511750cd5454d1751b22da8486c8cd544f50411592daba9090ed0872f44e8bb545351372527ea822da614a685a98a1fa5c8148c50c52d4475090290f5424629de94876ac229a1da2d51d38d3f) (br 155 (br 166 (pk 7 11 0x1596acb287d9655d43ecc9ad251c584366d5a8a64c64d691515d5670c7a826cc19a4956922abb86b5511b34558b1130c501b2ed25514c0af61690bb4557b03a6bd9b331292ad22ca8aaee22ac0b0e2b23266045da8a12968cc58d1af6898df8a298130e4ca2a2522ec5a55917b17b2ed4549557) (br 148 (pk 6 10 0x5a412eba9090c59027eac6242a48909692c6ac8b08acaea212564b1ad236a6682a9da3f42a4608429692ea584cd0611720aa68d633f56555c3d547) (pk 8 14 0x22a18958c58d452b22fa2ca668ad55d2508512533451cab9fa7d8514552ce58c5d47daae76839a1218228a49490915125424ad0a92a24844d4aca1210a2ec25c79514ed187181544a284594558c54458d350beaa2a288ab02525573f4991450c13d45152514524a2fa5a91a4540fa2b262a6a1368a8d49452b22f6a88b93129293a04d65c5047d912494ad07aa2645413655cef1ad2b525335711b32e245417d133021021f462c733660fa3fa121362f29a9211353b41f44b8c53125c52507f32284ac60bb4945c51559c2e2848bd9652c29a84ca42a382ce5d81fcbb58d250424c0aeeb1a6aac8544211752d2ac8215592ec10ab29fa1975643045ab02042564314644d1aeac0a129a84c81d51305f1cd0924a5949aa2aab81345cac64241654d466ca39595d5131352125daa25a458cfd504bd))) (br 135 (pk 7 12 0x870beb2e39857073132b08b90b50b55149284ea2a28a66ae209d4d4bd0c52f23ec0ee6059b3262ed455341dc5a4baa9a03e68c4c58f2ee0aec9a8a9482994d2ae1f70cc94b0e1297dca2957062b8ec388e16a2ae2384d94d41ddf0948ee1da3d45854d1615450715d6303e866a9a4c52903baee2e2b68ed1790d93154d58429a2cccd0c18ee0eea695a13217f594b896a505315153f) (br 125 (pk 8 11 0x424b917523ab085951d38ca0830e40969584be81b9c6a691381bb06096a681bae229a5d8494cd09d3148e90204b0dc085812b5451512122c24e87e97200330e8e94d4a40ae1697713221c77c2eabdab294815d3513a1df4a51d15a84a8a0b561c2755126a514e351c2ea8e8768fd15c264849021fa5c83c91138c26aa889aa6217d424545252e451c204bb5847197a0ae49413a2bafa24ab085f5fb212a28569c6b88bd97d15104766c3bc5da4aa28e353557) (pk 8 15 0x4a51d0c55342ce58c975145151508917a062b0ea38974a42f2a39fa4544fc8e84ba52a296a1072ce3065c4a68b90a6aeeb0b369f89f89f94d66d5712916d58418ab38731c60b33352953462471815466a9a62561545870b0aa21660b959d635149749422aa889f8a8a3ab08c384b862b0ea3a5230615ab885aa5218a2b4975150912518b0fe1424bac622224a5080f9369f8bd82aaca4fc6b44c82693a4fc3caa25a4494cd2e436461ccd2121895c4b68ed4fc4fd6958461cb48769355445447a8c3a4a9f9c627e59cb886f52516c1fa2f8b31de4b8db8b3a7e16c66d710fd13a1cc9721c27e568fd26545059d450475853f16724a274b092e0c5ac2b495161d4d0b313638c9886687e96d5a49887aa12c383b5091af514971071612124c5874fc515474a541))))) (br 113 (pk 7 13 0x22ca881b4baac608eab823aee9a8b28f526a30ea88c3a2a2a2b3abe0535dc5456700357c7f0a100f11524acd8a554454498a6a26abb94b15159c5dc2a256ace3f9462a24d4a69770ed16aaf87895f029535b312507d2d59b3260523a4570549461ec74987171252ab8ee4f84443bb0e10a2b488aae57cef) (br 89 (pk 8 15 0xa282b862a42515290c52e4524a58a5972296a29fa2145683c892a125442d4871251b2484a8838a123f890892ad22da2d2afa825245041fd5f4fc505474a414c79cbf9470ed22a15a15a8aaa2b18cf9512c6af92e0775d45d56912552c5943b55f2fe64d51040a8231207d504fd171545250fd2a27682e2a8a4a8aac61695dc545634247f4dc2341f4bd0b53b44d43c8b895f544fd15f1091fa428fe5ca0e24224ab48cd16a09b226568b3aa24d54504913f5dc20507066902afa5224a454296248c0ac69a812557045892b1aa29b8b389a9514dc0ed5dc125634dc94a0e3f85a92108d514624302b1a6a352bd845b2e2262ecc09975453712907f32e235451455442f4a08909da2d455c6cd6322d372049705a88a97a26a7692e5ca1e12116a3ec8493f214568e913f17f0b557d070baa4a425570792422d48492e51d2905712943d450792e49f) (br 67 (pk 6 8 0x27e1a227e4d8d5906af858d9f4dc1f43748908f8aa4192e1121356cc3f8b28b5112af8be1ba3b84dd8907709d1824dd9355c5a4888fb1df6ad5f26d0f) (br 79 (pk 6 7 0x3a43a49b1de1f61deab8948cbb06252aba1e3b82d8570850e228c5f0ee4b8505db060bb6a885c85f0b6c3857c5f4fd07) (br 119 (pk 7 13 0xf102728a69c2758b3ec2755f02702758c1322158b0a684ebdaae2ee58d870272a24d4a2a122a22b292945484132be8334572f49494d1fd370bd13a2d42145a92534414c1e442ad223415c830991c4c50b517a4484088498a0924e942132514264909293f4b925c5346ad510bd23a18aa6ac613758c7f27e838c394d2ae30e9f90916a29aa787e8cd0cd23ea692950455ca78ae22234e24aa6aae4fcfb1290a883a41d4d4dc77) (pk 8 12 0x13a0c561cf101f4a41245096736e2aecbabe03e2d41fa9487e9e2b4853cfd2e4830b90dd1fc03ec38a795f274fd0e22f8a69291dc3b4314b52820315444e8be13a18a948ee878628a0a12474504172b2991112a8b160b5154544891421c45f0a8b0e6ac8312509d47457ced1ba5043c42349d5356708906e8ee4682998ab181e5652120315442054d59c424234c882fb6629a475ab544594535a70836cd7557c06ed787694157c3f4928408d9594594afab2212495514dd630c896557d3f1fd07))))))))) (br 113 (br 91 (br 122 (pk 6 8 0x14d22613f2f4b50a30a12a4534d916a304545154dc3045484fd2513c46c4fcd91fc1b22a8b5aa21da8d91531c50c4a492a7e5241b29fa8213f565152d55f) (pk 8 13 0x15124250421a7d82750d28d45060a1ab485ea2a10a10aa39610834a4454254c102c97a6c94e28a53417a6ca7e92830e39a8e07330ea382ca8a9496a14d0dc50d2104286e50c5a5450372f4b513a2422142f49d21cfb03c8a8a4a2b2544a68fa6c88d82554d5448a98e086a4a6c8929824547dad21431cc2c662daf0731dd3f135454b50a68b3544345151151fcb490eafa3a28a11a61c8a94e10d15a8a9a230e30e515292d421a5a411d452a46382fd4518e4e84c8bd3641549f89916327e5e8a2a525aa8229a2c69a8b48a318e4d43454d45455c63a8a9b8869152d21150dca913a2826c8a48b4a824d44341f51d4fc4d5152d55f44c5a44d49284292548450d152f47689495f092a425e8ed09297a8a98e1134c490890a3a28a92892a7e4544555f274b9)) (br 119 (pk 8 13 0x2955715f15c3b855c4714d4dc8b0b52827b866c830ab89629aa7a6e3f822c870438be1dc3548d942668b90850872653109d294bf0cd1ea2948884483348923aa187a85aa3a2fd3f0cd1165295a11d1ea398a92640e6ab8f65383341ccb52245c80a45a94f2244d4a29720b25f8b4814a6e3e94a09616a4a4a2ad2988a28f5089262768334a54944c5111c41b42a292861d5107d3c51d294294b90bd16a484a0a624c81f4cd1ea19a5489b94a2e45049b9570b957c7308d95157d4f1ecc7) (br 95 (br 154 (pk 7 12 0x9d10a638869e204b70411d11304544bc9411f622a304434a88275e7454c753c55c0aa5188531c53c7d93aa294a1b25142cc162274ed151494c111117929e5293229e24aa594663873d7729d1d08516d454454c713713155c1fcc72743a4989e25c8262a085c94158cc70a0ac6bb8bb8508c758d3715157d13) (pk 8 16 0x1ba18e8a88a9250b5aae22aa285098e43829d150ad495710a5a2a5e852c3753450492a7e66858d4d0ed1313354507308153d1544c18e309450cd50453c66863a8a538a78a32642b4a294f494a50d929a2645a43348a97a2c2a689914a5387d822ad253415cbd132b389294f1615ac5396728a43a3a0be252b0876a2609f99a44ca315c22c4e88a91d226294c10733647704fc4599a5194e21e44c06c89a9a23a1463a44299a2e4bd5448d0dd22a49445492863a3a5e892863a3a2954d14f14a4c81a4c70013343ec475810f25ac5293a4381d42917a4a414a4a4294bd28c428ae03b43b5dca31dc06e22cad01f1f64287d93a4385998eb68fe11d22c928929e222a0ae1dd8727e6684540dc58cad494cd55c29e8a925077474899b20c11b41513b513172ab88a91323a6c91a0e21024289b8435251f6ab95a19a7885c84288a972ab93a15a6c8fe14d2da8a92521a0852cccd0b3474454b931d5f)) (br 83 (br 70 (pk 7 11 0x4594f2c608b66c4d5371f6ab82da7e0be44d0f1ee0f62224948799a22202d3346d07d1e4d91c4286294f111311611650d292d422ca92b44fca88a39514c45954313716152d4f10f1f27a89b9571ab16b5450f27e23a5458744ca3) (br 84 (pk 8 13 0x21e9a91505f1c921e9a9152f422a28a2aad6182264793740cab291524a31e1464fd451da27e8a8ea0ea21a4a8ed01a946a28b8a2a494871112ca484a08ed22a07e9297a14b48458d0f14b14543d3f5342545a5751da5344356514b29a2b52514723629656a8a9499a0dd28c545452521455445453f29a8a859a4a1675140ee39a7e2da5954b18114d1dd6343cf504356966c0bc948f522ac385050d29a5443b4b51ea26205a56a8a27e514a6a2a2a29aa1e1da10e5e8a899a1515345451528ab38a14dd13) (br 154 (pk 7 11 0x2ee3d46e89510f0a14dca5a2a1da0552945c8bba268a98e10f262568a693224a7a84c8bd4744dc4550f44cd905c9321ea474d911608e519e22a255c44c295152ae9b8a88bf93758c21d43077146aba1e0f22ee13c7b8c74745dc2cd2505543cf505524a1b231caba9e52a966085691309895a43c1829bac60a2a5b065c444c7d8a32f4b5) (pk 8 14 0x329650f213f254a31652966ca3a06e4fc28ced5149284c50f0790bd28c6f0a1262a59ea1cf26e519692968a89290f294284988179f61f69f851492ad230ea693f584364b493f52ccd0951da1f44c56b0f21ee5282d91b07e66805a266386e9650ad5142b45ea2a21a5948a925007a4a9489091525212a9fa9a10d3048a97a0ea28a4957113f22a12a92a9a2224549297a24a768e26686e8ac82aa8a544fb0c12da58ccb8bb86ea58154bb92a29a928a6a2a2da584ba9311312f4b561c0f22c25952929ea598e0aa0ee28d4b4fd1d1110b490f3346c95a1255a403c3ba9606e7d90f3040da6087d9b243ca29320fb0dc5a45b28a16287852c92ad243cc11251253344c4a7a2a0eea298e3894a22a4a44c8bd2e543)))) (br 123 (pk 8 15 0x1370fb67c1825a807932b186899b04750422cb18d10e95054b03d8be9b8a69293ec7f0a58fe50c22c8a8cd1ea548c121c4c41663887a8cd14f4548e94a0991c4a097a14a22a7488e9325caa22622d6a2861da71592f4a6a2a30e90a8605321c6685a9ea548215150d5a9e505311ea29e0fea5a3a9a98e2361af53c6bd574343751503f1152a49b8c7135286544c388d87dad2544c3a9e4dc6f10d1fc5148a8ee5289b8a68b5aa28d9ea29e0730fb21d6b27e0bd3ecc398353d510b5a8a06aa887da9e9aa3a2865c9460ad05687e535454342d51502b4a94348a99a236454b91373d416aa5852cfb0fb0331f65ead6a887d8bd0bd52d354749f) (br 79 (pk 8 13 0x334354b515215229a9a94624a534af93a0a18e66a8e915128d8704a5451dc5843b85e91a0ee65c2046c96b2355f0ad2a4cd15f2a24d4b90710ad2a45aa26ab8a28f509d0bd29aba85ca96172aba6a17252c89aa29b83987b0fe1294345095214b2be9a87f25208e20c5a4a8abe3d8a347443ca28790a354423a4555f46cf508aa360161f48514509d53c7b07114f224a30731354dc23637815a6ea7a8e528a18949460531ec7f2e4504a78545372822d5350418c22d4a944cc7) (br 99 (br 63 (pk 6 10 0x4c48a89d13114f24a7a95219a5a88d81c43b1324a84349d0692140ec5955146c7d08a9325094a23a4c41324e8b51a28a8988a104e9323e94a5c83353710e598988e90a526477) (br 84 (pk 7 9 0xee10a5993224a28e8691b0774c42554f294454514949da1293b52507690a5a9ea06146c76852a4a2362d47682b8d1abe20d251ab2622554f1ec434928ed0ed24aa891b28ccd0239693040a60f85e8dd28d410772645a807cdd09d4345a8a534513) (br 56 (pk 7 14 0x10d26494886a4a1a249453c92a8a4281e4993c41548689890d46d1509a84c46d4347d07d05e8dea790d0ee929822362e22be86a4a6685e88a8f110d304368890dd1dca50c39322829aa26344544cd28c1441541bd512624d44ca2a132334a501bcbd06f535151692524c50d304a107a8fa05e3d5251313b43b486876a6aa289291b0768f253543334b108aa8a137494494ed28601e21d51334b3) (pk 8 14 0xf50e90f53044c96a12a1dca50cd1da5c85a8f503f334528b90af81e10a7a81f99a07e528b96bc16a668b95842d21b8a69d229a0de528a69ea608eeb186087a83e99a588989692d45044c942112284a503f2e4304518ee3989894500d966428b28309da14a929820a54c4990a0912518598769821da518ee438a0837ad23020de5294d61c1e405e43b4e14a4c80f97aa5807d4b2d217a8a85094a2e55f53c52c3c54116b43c5141e54b0928ee53ca891557d1d0588a13042cc851452a2519ea1da2745e84ca2a5c89b8afad62d45154115129a928544ba9251822144ca964dc1bcba8baa2a5455f53ca508793221eb585dcb1a6ea78a2951505130730a78e65455f16b0be9baa79410a08fa5aa260a130442859aa2514f511d35)))) (pk 6 12 0x8b11d4d047524a094b28a2ae9a8d1913038c0eb3817c475aca5aa20a1262ab993027356152c9ace35eb585c8a15dc7f0cd84e76c66d931455ac1ea98b0ea187a87a95213c54400c8b1fcb3)))))))) (br 119 (br 93 (br 102 (pk 8 17 0xb882891f294505291da13658c6387da42a68b194d2ae54455d4525205a07eab92915c2f494824a9a9b8c74943a407e6381f8ee4480fca69452523b874a6e31ca53f453c3dc5f00949403a3b94514547c8491b1ee24a6394a03ba4a639123885f87f0fb15c7b88f8a531c8500ed71252a283ed2153446c46d451c431c854c42153f05b29e0be28663abe2125dc5354f4dc7b15114558c4e91b1413dc26c6391b28a0a294a6214117c1455f4fc06107c194fb13c484a28ab94d2429b87d94d46c154a29214a45f22416caf9371ecb7) (pk 7 12 0x11251417ca285b92a13a62a9a1e29f9070a7a3a0be4754542421429a8e91216e9f9361322a2514fd1453b4b909917a5341429298e46c1ec428494a516a4da8a26a5153108d09b92a5ea120fa2842dcccad216e1362855f18a2fd1b14d5141324d8bf3c51d3640ae24a4e8a0a36a7812e289fa2744854d252a284d5310929fa2d43f49d04ea9a76a8a4d8a28a893525207e4a5453f4514ed2e4e9)) (br 99 (br 152 (pk 5 9 0x2151d0cd5141dcbca9a23614f2c6668ed2da5354550458c29ca792947569) (br 131 (pk 6 10 0xa18b294d58c1cc1ccb298762c2a43546894a59563544364a48b55a43f48e9721fa2f4ac94d23a2e25348e9432d6089494548b957d513d43d48e89291d34509) (br 166 (pk 7 13 0x14e6bc5f8769254dc23ea08909a22ae58d2518b15f48492a9e5285052904b2c628a4a4ed14e53d1b0589da15f2954f4842c4538a914329494a4a668448a10a5354286529e20b198b57cabaa25142a494ad292814cfd132538b197517928a584c5ad2a787e89d09d294062529e268a3a23a17b57d2507719157c7885b8854748fac623ea284dc6146cf5) (pk 8 14 0x669432224743c55703b4615051b07eabe26e928b90a1475210d5a8218346d37514524a194f15728a7885e8d14244243451b05117ab19ea06a2147a8b514126a514e92e421c7a85a8bd3a58525c4dc9494116a4947889289b95f53c8eaa214f2925451d4842fa9288fa8210e9ba8a3264944954114517a9b884884921494264a157cd916d16d3d49289495f474d101148e921184d515f50c64d1f334a50b599a2ca2a2b8a9e0a15c51111b504948b88870d147c948a78179366a8b519aa29090b89292948482895f2e22be3d857ca129464c5e54116550ca2a5266a4a092ac61fa5ad8b0b552425c508bbb165843da9eaf8b58b5a8a51d831474a51d12907eaa253d1d11d03d886668528b7425252f569)))) (br 95 (pk 8 14 0x10e4c45393708d84c9aaa78b293528a3c4b90439161724c85c9a224a264294d13c51d2624249717714526a5c9090d514f4942aea495147455d350e91573ed452944dc24a908928429f6a294a29e494a29571573ec264d14754d121172425070c8abe2e4848bba8a9f8a2a624e8b495729e2f4534a792520eaf84755716e29c10c5b8a74fc8385ea624d85953f11b4744c53511d515093643ec7684285e9427e892a5200b3ec46ca11b4284a707daee36e5089090e2425b88d8929429b8a894e05b0ee7d82d9da0e6928398a129c11c539164a5572240863ec53a4214d3ecfd0f38bd3ec848484fb2123b85694eab82f4e90853ec7f29421cab846d453a42d2c387d96955c8501f14d55c5a529157514b74c421c4243655f2d2509310438e6424fb1650da1aa6c89288b0ee7eb0e1452127d82f93a2d25081cc292d20feb08ae1dd57076a8a2ae5151b039a4a4242395a538a288b1454c4b74fccd) (br 75 (pk 6 11 0x4842d490abe24aa684ea5216a688769350d126ea29412e4988a284fca8abe7e88d96a7a8a291d424354a28275250ad4d48e82097a848535453d4d9) (pk 8 15 0x46c7b8fd1251cc4949094511d3f49d1252a40167a9253643d4d102d11b5345e8a6a522eea08bba4a0851167d87e9574dd4502b9f622c49473484236908a09434945a45c5375142f413c19a16ad2afa3a3d4b50471254747a94511b16b5a4a685854333446cf557c24a668f54dcd92245dc4d83655f1cc2f23e884a6e1167d8d115f3655705f07926c2be4d8e61364749d1412be6c89e28a17a8e86ca6a3d4f71ec53416d572d2042908b483c88b3ed450b4941514b51452a454426d57274514d94c45145482f4b512928a585252126688d892a9a2f4d91630fd24a1eaa6b3616a418949612363d45c9310ed425875042ae3f4a907303b8fa7e99a01499a3151b125175474d5125584b50470893542eeba87aa9a59462a36584d957d3f11d09fabe6a8a90a493f29a8e96136411c1b21aaa22e48485a8849b29f93a0e62e4424f54dd07))))) (br 123 (br 91 (pk 7 12 0x5b17c424972422b28a82f825c5f4254510907d16a22c9f84ba8a94a3a116a688484a99a08912ea2a5227e8683d4d1535410cd0850b486e6688e96a448849827d88688682dad6a294d0a2a1aa08335453ece90145454345e863a3a30ea682f509504d9) (br 93 (pk 8 14 0x14501f81f94aa288d94d4c42e2a2a126e8b68438af3751508da8a4542bca0a9a668669152f429e6084a9aa3c51d0b2a1a45429e86a8a22a434a284252922a514b93542d2869090bd4545ac7d841a12a29ba0cd53431d090989823c466a1a16937466a8a187535151c54307117a055514514af4341544248e92a6a81548ab0e0aa9b9410a88aa274fb375350424909454a4b90219f6166848cd0ee0f254446ccd03b9f690a9a1091f4bd3746891a07e06f21cb110d2d248417d371315054d109344a9) (br 89 (pk 7 11 0xbd8cd14d2a4454474a90a290e668e21520432a4812b4514514af07da3a4247a9524c8a08a2a124844247d99a0fe5490a05b07c50d2129a4d42d6168f546cc10a695228a388b5909304454b583094550485047051424084a9264c70cd1432b25351514319a8688a87d99a2d6a1a8a2622d616a528fb515353a446c669090550ad42466a8a17a52c3f8cd1528684dcad1372f452a6a18e46cf50b514a5145154b474d9) (pk 8 14 0xbd1354742543e9ea23a528cd29c474668a52842869886c93219aa08134c14245446c89d159455350af1fc214518a905501f95e5494e23a514990a94247910910908fa9e152849462a2424a29323b85789aa8a0e2848d62125394a08e0de21c6b0ee2d22a25042654529c11c7766c02a4c87128e504a486c97522a9a884a86c3ad66e81545153514b2124195e0ee5188486b1511dca50a52544741c4a50a5334a13545944c4604cd534908b294d4545e452d4f2d6a28534534d519a454af17229a5eaa228a0f298a6a7482bd511e25b484850c6d45447c3d4a2a2a4241ac8494a6e90d14d085047264424a53747f094a122124a4f52a4d1)))) (br 99 (br 116 (br 137 (pk 7 13 0xa682cc7750461d4f0b514d455890a7a2a30a5344dcb4a9e2d22cd6b5142cd490224598dd595631715a45a54d14d07753ca396b1715a545504fd05c415563504fd07ead2a6851d4116613a4b93116aa284c94d454b71311313345c4fd0fd534504c2858d415342ceb894f0715acdd01f94d5045a54f3354505c9fa15e6e89d29a15e2654f455510a09ba0c12f40fa7e9ba4c4a6aa2099374a6a2a29a262a086e8b1a9aa796b51535) (br 152 (pk 6 11 0x6d4c19a70713041f4cd3743746694f2823c54d14f0b75042ecb59413742dca19513b545076a825a82646eaa2445350064dd0b92749909d2d515) (br 92 (pk 7 12 0x2ca9286689296a5150d01fa4a07ea29fa14f494bd0b48bba8a4d4fd02aaa25e82a93a05a54506b2d292a9e7e90a1da3f49a96a4b85149a96a2822a2a285954328a545253340eaa29513b433408ab28b54945948526a10aa885c485514fd2cc1fa3ba0e19a0cd59425d7d5443345acfd2a216ab2a8a09b2d452ca899a1571255455f2964eab20aa0c257d514d515) (pk 8 16 0xae0fa2145a83e8ed5fc890b54541dabf96617653c2cc5da826e87e87e9ba29aa78b883ca9a9281ec51cb7434b55a41e47e94d1212a24546901aaa25a44d56b13529a494fd1f43f48ab0221a5345a5251514d40dcb485ab025ad155643f459858cb49473f5411511692fca5a9e10f5fc2fc878b75a56b09d14f2fa7ea4a037434b50d504b3f529514af06eaca5141e28685dd1b3f4102b4840ac647d4d0cf9362dc2cd472a21668da8aa08c393711557c14d1b061c472964d95e0a65e8bf53c484a295109097a2dc89163165484a29510a08c28d96676813d7f29e29e8a85f93e2c65084a54b16550c5a41256350458d4d15f5644a5452cc3f461d4310e0815045a5592caaf859842a8a94894a9a578595430408aaa6941057902ac844a8a5b89081fad207e3d97a1454549d0908aa03f2cc8503f27426cbd5452503542d252929650520893f44a54551c1fabba360fd46d152d4cd)))) (br 120 (pk 8 13 0x1f411d4307b17e29c51a9a2a2988494a688fa8a44c0fc8f86b11d25cfd11d21223a2bd1f4d4bf09f1762d428228a475252ec44ca291d2d48900e96a3b44d50914b12955cb4a4a544c10298b52123580961e96928a9288e9095447d1452824251f2949b3540d65283e99a3d4334504f55345c49892151429d3504f17e29a28c4c41f54d264a747429a4ca1a28a4342d2afa3a3343d4484cd1352954d494d906d16924217292825c44c92ae2b4a8a7e85c9da0fa2c24482a5932951d01954517921426cd544c3551d24a14341c494b391229c06ca93d41363e94aa68505450af264548b91460b93b5251091fa5a8a2854946264a5434d1) (br 118 (pk 8 17 0x545385b9121a22ea428a916a0a6a88a5a361dcb311b11b21e428993745f4548544a9264166344872a2a5826d5114f524a28b696107d166a8a96c186aa521c121c3f4bf03ba424d84e8929fa41cd10a93742ea6e84d98941d5157d1d0c116a15231246d6b30224a0b307c853455108509b2cc46cb71370850d1534dd2a45aa8a7a84d4bf136075504949662be2be908aca6e242a185489d2be2f426c995440d4388d50a928d410d50a32a45ac99514dd42446c2caa896d4249085ac995153109d059a8a7e9720612dc5c8a70b759c2c6928b1a42a18a889081891f2f41944844a4bd1f42ea87a863d9361fa46c5d48d95128ca70891025fa9a1025b410cac9760813f46a8b715294852d6347c296d38218bbac6af8ba9612da5652929a92858d4b4745b41dd651252da30aa68a6acab1a422fe0864dd63172a2909090a9aa880fd1f11f534a88b0a521fa5c8af9295fd1b2cc2daa284856d11d5454b4c4cd) (br 108 (pk 8 15 0x8881449b17129e142c899d505450a7a6a51426e53c5c56d1d41f4a2932a0a2614f514a683a95f075594a6945504cd08a8a5a8a4d4a714514b5b43753553c4dd090c1a1e424a2826d1302590a7eae206a214355712125287e94e28c544b75042caa587d4943751d1313165b4a88c5ac606a8d854ace23643d7902d28c0fa33551151515250515254dd4f1432961433f56316d5145c5515054d1af11b1594554f09aa96534c488aab218974d7511d29aa8a4a0fd214494a50a6aa25ba8214a2dd0957cf5) (br 110 (br 126 (pk 8 15 0x2a8a115150c13c3e8a09428d858d4b17d2da5954116353413e6254d5a50d10d2d28f8ba8b69755c425c62d872bea6a4223e1f45051b16d53420ca691f1694dd472bc2945d49914f1328a861c7d28e1421f54f4d45d4b28d88b2b325d4e780aada1650047d58c2e29a8644a5594294c4aea1835d56d544544c18da96553c5d56d5a54107d1371895a54f0a7ad216d5d563163545415351311f11314358d6b16316347d4f08917d284114854545b453d7129a1662bd63504f51111852fa9083aa920a72954d058c81534a39110372ca8d90d504cd0a692e2fa535370a119a5254b07d1775c427c62d715356908dae22fa5345b4a4ae2a88df97d0855c42240f2a890aa6ad26885999b1832e287860c7d03f28651d715a56b10d0552dab48a31630a35b5a716b2962a2d39c72ee2ee62d4f1656444356d5c43aeb284eb3a14a5088daa2214990092ea296b8889a9e226c896d1914354d50545) (pk 7 12 0x14926a1522d6294285135454f0c1054ad6a88a529c688b897511f5354107d113504cd07115f5ac9895903f1365384a8a3075214d14542f45182c95f12a284711515642a252852946a0851d7d16550c152beaa298a120e22a253d4d14302b28643868a9a518d51372d60712bd4121545)) (pk 7 15 0x14915f04b1d32523b89b0612856310f52d4114153c534d1050850ac67e89aad6344a78af94d47492aa20a12dc16e6892e2fe2fe7e8b590a5983f4b31b5450b7007563296514a8947504545252cccd1351752a2a78b6a4a6089b95f2da33509)))))) (br 95 (br 108 (pk 8 14 0x26a514a0a2621a6686286e89b95a355351454545e8a086094e4d83546114e14e29a5ba8a26e53d1533406929cc516e2749a8a6a8a8e9253e43f486886a6210d5151311314529c144a6a4a24a4d898a6a8e8514a708950457ca6a4a43429d31334f101b8b6a7e2b2a8a4a236a284a8770575148d0ab95a28a4349294608e428fe14228a53ca68ee7e8a289fa4a29a7e846c5f234a70bb0852cc9889893227e5e81fd3f2624e8c10888e6304a726cfb0c126216605a2f53f4941364ca8a09943455cb34d509) (br 110 (pk 8 15 0x2621a235474899043ad642a8a0f28a83088712e4dc538d14848489891d0d51da1aa6884dced0ed21c8551457c9b8d10873b52122a08d484a2a125d8315210a2a267685e899424a3145145354428ad1461213e46106114d10ea2a8215144c3a42153126ced09b34421c528c5264515092742bc4d42426aa3a4c4ed121262849821213a4a68a2a824241d4a733413a2c8a4853a9a908544d547c2740f21d92e868a48b8a422eaa08ba9692caa6a3614e4347491f0a7314af14f1572d213a68a9a1512653513527e10a274990d213ab688d8851372bc4b96609958c9f851ad286a82898be9830b2a36a48abae25345c45c54d5a414d4dcaf09d26c1ac86842ad2439a222629c53460d634dc3a57750455d6b51428a86859a8228a434a7334fd) (br 116 (br 152 (pk 5 8 0x4595114f3144a4ed14d1da1da4d84e96e1da62a8a1573c43b5454d453d15) (br 162 (pk 7 14 0x13207755c9d09d22a5c84f86d2c622c58cad3345942e2c2aae8d85a57110d2ca03a9294a4b8438b18bdaca2d2a6a6e5784949d0b2b4e2ca5c557157534fd11514a0fe5794d2b43e4ed0389163ec454ad07146ccd54425c0b24c93a13a29e49497037a9e495372bcc504ba2a2820f21b47892e3eca510d29e504b58fb2bd350fd13a36a46c2048d99a1f62049d55c9b04e84595a6684a49d25cb7) (pk 8 14 0x4854d1fa29a3f46914d09ba42545156044345789294d4842ca5a4a6a6e13746cbb03b9324b9fa2364289b8b495726a868fb06b494c110d22a49455c8a92506f1f690a9a4e94a22a1574549d12530413a92935092ad28a95eac84288693a3c459429ebe8ad5444344948d565151151e29a8be935165264928a520e1654841dc4c97d454312b285784292eb4a4a15e2a255cb892e9aa9e7e97207e12133258c58d6952d2502aa4aac81552122a4954d0552b2a488a84381fae22f43c54d0b487eaca4aa8890853d215348682254116952c2c6b4a9a2d2ac8a6a9e928a694b1162425345357b53c6b5594548114f28229e0c2a0a1a29ea681fd4f454ad0a79fa0c25651546ccd))) (br 120 (pk 7 15 0x3ec2145191224a608519022f69882bc528cd23ea292529a09290eb48dcaae8e8a0866a9a047335250c38e627c5e4c289f55d1d57c19aa6840a4a15f55d1d2422a2a293611b3341f60b2bca9a2f2a8a3a12ea29fa08b14aa291304ba524950931423ea282955728a848a2957475353542e42b26aa9a0e235451a3a1574752511d1da26d450af8fe8682e45786b1372ae4ba8a1571793554d28a4951d3f428c4847e92528a434af13600a434a5314d1) (pk 8 12 0x26a15f524fd0af90ea88a494b2a290843a8a0a08aa7e856a8a898949071454fc314909762424d4c109fa8251a122ae13a2ed210daa3a7e84ea8a4d8848a29512527e9721fa2741a40d24b9fa28c4ea261452cc7c86a8f92749b0a29253f4b9344304224fd05516e3f51d15f2422f459a4a2ae0aa909755241fa90a9a2922ea7e96d0ba9faa6a5211a0852ccfd146a28ab8ab92157c535510714fc3ec36828a7d90e4dcb310f28a9f90a21e3e44695128c81049185214608b92522c6545454c4cd))))) (pk 8 13 0x4e9fa2867489b0408dd30ea187489d1e21666aabe16d10ca29fa668668d52e42ee434dd4c41729b93e1fa24a19aa28a794d14d0c52a2aca4a4d41fa1b8bda9aa2a6e0fd22453450d4526a3f48315126a3f4b321ce90a28763a417ca290a29a14d5a44d5511754854f037564848b388da9aa2a6e1660a946c225450433f47107118329a3e5451654dc5990a439ba5785a8438689432a2af8a2a528e84e97210e26e908a1a4a5344dc6054d177504112438bd9655354546ccd17b16b54411c9d17214d46d454c41e45352108128213aaba4a151494608b55643b4578b514d27429a7e84488b3342aea693a408448b32b42d547514334306a8a8a4d5313a4b7))))))

set_option maxHeartbeats 0 in
private theorem part3 : ClosedState 279 (0x22000300090000000000000000000000000000, 0x800040000008000080000000000000000000000000) :=
  br 159 (br 93 (br 116 (pk 6 9 0x4dc948bc9592c6136b489daa26a85e4b59811572d69daa2868c69610914345849ba7221aa88bc8bc9aa18ab0937535150d316a0be6a83ecd558d3d) (br 151 (pk 7 12 0x7d9790571cab488a86caf233eb5ab24f4a088686c8994f455cbf96703b5cc2ce4096a18ac382f5635e458c57ad68aac221a474b90a50572cc1448695a2e44f4a48b4a9a504a882d5692a28e95926c23a568b598a2e40a21188d1322e4b30571595e4a0936b185989b2bcd5) (pk 8 16 0x2d62ae2944c8dd1722f80f8774ec2d25995e6a83b91d18a22a2fe0aeb4a1a474a72dc1324448a85dcb31572fe4d85e5a509b5a4c53555d1150990b32bc4d9aa1ca2baa8a225850d01b45f17f26c6282b95e6a90894106d3948aa725856d0b71325a4214364c505f13660ce54dc31472a521663065fc9b354b0a9a1aa29a9c86a96a04d95e6aaba6e85fd5d1675341ca5a4c196b5341ca6c8dd5748aa2235ab210d10d375111612b4870a69ca2925a82b4d92c22c25a9321374541ecb54440bab082b9613ac5ac29d6158c578b09365b8568990b4a92564b08b72d47d822c1f5ac2d4b49671672dc7dac610d2dc2dd7f26c579aa9e89e87d8b32762fe0fb22d5726c579aa0a691626455c9d077244d506f1327295a1a615d5e4868af0592d49b2dcb1))) (br 83 (br 98 (pk 7 13 0x9d9512c24a41e46ca9a2c21611e50d0eb1b25a54d5641925449d1b2c188689d0aca9a6c8b523a06eac2aca2a88859c94a9a0d68aa722b42d29c8dd21a4544dcb52c42d22988a86ca9a888a6a72a58122c6ab21366c9511892b216a5bada16a13a5b55162c5854d04daa28e8b69722f213aac8b094d364535694352f) (pk 8 16 0x5493912f15127a47495344654568c596e0f22dc3a85a4b70b75044c92a29a4e44a96252cfd04a4b49fa4aa7a1fa4f51d34c2a46e8ab91d19523a5492a6483c92f18514b25e5ca3a2b2474564b911d2f50d0c910d2f49536413a4349e9a22e429ab38312a69513f49d3244dc5c82dcfd4f4d929431251c62d5d1895b4c194b1b72962f53910b1ba16962d6d15d60ca592f504fd0c09a636470415d671b23d8578698d925ec58fb2b451c02e5a5615acfd0d30b215934cc48d95844a43f4b0b16b3806cd3284b74f44bc1e4a094b25e4f4b9474b509e9fa16a13264a5e13d34c4d96e122157274b316227a5a8b7005cb54444e44e4b13f45644a8b118b4f4b734c2cc17cb53642dc7e97ab0859c52d79179264ac99229a688624b1192698978c5ace1b2ac9510d94f4b74345743246ca9a181534b11612ba58d3d4dd15)) (br 91 (br 63 (pk 7 11 0x4c8fa4f4979410c51cc3143989e9d6498046ac8119d2bb81da760a16ec9e89e9153a5630a39fa5b4a691527a4356734c18ab3859cc53ac4546292958c8b1150b0876276a69a61a63c86486c8f22e5590d928e0d3284b50d35ad3d0eb4bc13d2d4d33a45f) (br 163 (pk 7 13 0xb48c4aee604444314bc9aa1cab685b55d4545dcc996115d55c1e46c9695fd0d0792da5a41e46c83cad26a8bf9694a4b0a9aac80d83994d3ac4988b0d311624c9507294d23ab489d9b259ace2b259c599410d5394465151152828688a9572d23ad4d0773f4b108691523a598504d91592c25a93602f8ae4d95e3ad2f0fd29a748698a91fa0a12bc4a4b09365a84d9b23ad3d) (pk 8 14 0x4e8a8a2a2d2159354b51b29e8b68b48d95650d057a1a18a4342f86c96659cd50770d92cc2fa72ae8599513f42da48872ad23f46c85b49eab25a8144254af5fc254ef0beae8b48b486a93d5757f028aba051355153bc8b14108b13c1246c8de1fa2f966c583953915d4542da59cb48d93554d0772fe3650d14d21a748b49511671b2ae9fa9d82ccd116d5e469c59aba22a5342c55d0d94f47705054d0fd574574d92cd670a69aa316ae8b927a7789ea6eb18868a690d314eb062a9a5acc097714158c62c1e5291793162bc5a4ab92a6a8316ae9aa5851518b15e2ae8a8c59cab68b48d915d12a364d50d52c2255151caa687589b15e1a62bc7592a86ab20eb1e4394b308e96a3ac5f15eb38314af0af14d3444c9ca18a1a2728a943434c55cd14543541dd152d42bc458b500f34cfd2c417c394d90d90ef22cd506cace2545081e8d926cb5059c869cab48c59672d4d14f493))) (br 105 (pk 8 17 0x359636fd9310d37e7985a9590b53a5572fe03f5dc27a52cd5179584264e95fcc985646f55d4704a95a2721aa9e91d11d504394d11325c85acad00bad67e80ba2a01e2e4264a12fe26cd504da2a7996202f2e46a87e91d16b4f40be9eace7996a21a56416a0b8beab9262b251c454a3ace0158d62c24c8d516a8585e5610511426aa8ebf84446b15127a474b914213d1acad1aab582c41fca121a4d9e6578748b3a160a62b407e3649513a2c4508af35407e5846f15e4c8569a202b66c8b16abf81cc171812b25450d2c21ca5a46c8b562c59d770a913a1413f47312211d67c8b17c292475771dc0de0b95e040ac23a4950fd172728b521c13d3f47492a1722222b50d3945a80ad8b0bb8ee86b7e35ad606f1e40be3c83c932ac8379d20d51ccb10e523a4382385f10ebbaae15a23a5dc5a43f2762b2a59aa3a43a55751cb3) (br 87 (br 106 (pk 8 13 0x5c8be0365a85084892a1425893d0569a212a2b8be4582e4b110f2549e83f49517c9309e8be15d2d4278ef284628f61222720daaeafe15d5fd6916a0f32c25aa7a05e2f2a3a96052322ae828868a9a03aaeaf21165084e55d22a628488fd04b22c09cb564c2f2458991792d4f32c41b4244e51fa0b23f42f56918abf87e9592d27992a08652424421ad2544b18ac839ad208ea8a8e979360b542ca38068a689baba5b53904d8a15745853d5a42640bc46899081275673f40364d83cc7b15c4988e88a93d3cd4715942cb51e45ac4e824c8b093504534a89327e92a2d2544b38b3ac60b55a5474bcb3) (pk 8 15 0x13721a3164dcb484eaba4545348a9ba474322729694344545245c9292d53d09d21a4749e84e8bfa960f69e824c9d2554d1115ac2156105ca7a474b52b44dc1ec568a54f44f45749ea6e728b0a2a9c8b693d06f2cc15c9b147147454a6ac215939410a72ad2868394b521a474b94bcd1056b2a3cc5753721a474306439fa1fa9781fd371412b28694a09d1e49791d2d41a22643cd5943453537454c915907dab2a6872a1a4744748a9512544445a4565154352f11d04e8d24a54d27221a9795a1361360f2455611394a48b2d6272474b53ccc5)) (br 90 (pk 8 16 0x1591ac4f44f5ab126b081ec568f34f462a520a24746f4b6ab22ce5844754752c4e45b58916d2c62feb5a920ba0bab3ab22ceb49610b09e6a3a7a22a748a08475bd51d2f3540f35655d22a2ba2ce62d592c20a6b1a7a9b81b89e94b3cc524aca5e5ac02f4f46bd4900bc7918b59d95564d509516b62ca5862d3d564b90d50688f69e83d9fa0f6b68525b73cd290d14dd830d987b1adab15d12926e1aac5ab22d662d67167584ab94b14912a2feac96131652cab936498728b685eac28a85fd5906a9161cc6bc9b584355294f41e45a52f2ae8ea8e2f885842c4d86b09e9e89e9d23d8565775ac2b2a38ac817a8e5c826d3d5852f1dc1e62ae64a522ae9b81b91d2e487) (br 84 (pk 5 9 0x23a4f43cc868a88978ad534b693d3941e51534430a8684345f2543444c937454c9) (br 108 (pk 7 17 0x15d27a1612f49d09522a0de628a68a89fa5ea1a1324f49794b14b26c60c17c7dafe04b5fcabaf20deb588a94127ab382f98308b59db300063caba4f4a59b35fc5fcbcb064dab202160c1422f92642c5fc97936c5869d5d12f1dcb38179266ad6315908e89eb394b5dc60c0f22ba8e9d9aa0fb282a682654d4342fe55cd51e60d624d67574575150791f69ea6e1413547e90d23a4f4b9) (pk 8 17 0xf28e9410932160f2aea722f25ac624bcaba8a8b395102f35e59c0ad8b276ae9ab1832ee58c931512ba85b1a2164541e45884746f59d5d55c1f6c485456b2c29c9290a10f2bc82b82b92a12a49a822f2276a8836a824f4993f41e46549ea72276a88a890d294664265790794e48ca2a6881b4d51fa1ac2ba6aa8e1d28597a27a5c8748512321e44ec60d5128e2d84bca8a8e42d570992321e45448a9d209b2452f1dcc5097ada282a682d9112fe0b6b592f6340795b54116d276a89fa0f259c5892f55c0fc9e92f13d0d553459d11634024b38b125eab9a207a5c8a390b2f467cab92f31421c4352f11125e628bd244e5))))))))) (br 151 (br 163 (br 168 (pk 7 11 0x6a97230218e988638d55b4fd29a167344584c31370c311a2f5616041f26286198e15e6aada186aca2a0991992ce6198e19d61c31466cd1b1eb685999d1f6c085e9691d631d83063969655670abb2abcac211634455cb318e2f25845e5671615a4af3551d) (br 171 (pk 6 11 0x6396ab481e97933a11ab68c79871b3336b9ad2b08528ca9712c20aaac9b28688684796d31cfd08b16d61c2cd732d21aa2e6b086ca1aaca2a2b23f46c96933e1af61cc70fd2f25a4d5534262524a696630ce5) (pk 8 15 0x68ace1661ca32a4e823c9d31cc30d929d59016b0a6546c86c826cb531c31c4356d504fd05a98e12a10a6ca1a0c72d4d50c31ab0c361d850c4b0e36e61cc796765418f5cd875b4b55851d05a98a18e5996710d565150b908b30c2d4d10598f26a84198e2e660c4542ccc72c26182d5ab3442b2a09aa5786acb51fa4342da8aac22da6ab0e9e8528c30d11865484d85390a6c83446195e9b85787db56181625870c55b5610c50af26c22ac396730cc7059cd12bcd553418a758508c514d21a4dcd12bc1aa3989b85a9aacf811cd52bc12c9b8b92c4b309515a2a44f42c54d4dc5c98672ad21694341aab6a822f23625e5691793554d16d22a2fe5e54d56417f4554d28233a30c638b33025a51d5854b))) (br 165 (br 99 (pk 5 8 0x563444d82cc5715e2380b96300b96ac391e29a779ab0b1af21fa4d5ab163067454ef17955c7f) (pk 8 13 0x5e5150bcb569a88e8c2a9a2f29a8bca82b18534a49835fc88ada33a1b24294d0b51352da356a6af28aab232e0b334461ada58ce51792ae19234461ada0af186bcab20a72a45e4a084eada619fa0c32a4294d10c3315691792c6564b48b18b1b0e598a68b1ab229ab49866c85a4ac9a22daa08b496d15965cc33950d0599a230c3650d0e52da4e4a89fa16a5e41faa8ae22f2615632ae2723956d4d44d42e29aaa28e97206e8bd54413a6886aca730c30cd92c6a685a4d1186b68e98bfb5629abcab28a8356618bcab28a82f54d14d30cd94342443f8eb0c517a2cc2a4d59868a9691691696ac3e461b1a5aa3ab085e48f1692daa08bf8399ca06f15cb50513658300fb0617f22c671ac5e4434a691d5a45e4bfab20575342b5611a30b9504bc886b0e1bd1ad7f5b45a51d0c391eb1b0629a2d28e8bfab258dab2bcd5)) (br 171 (pk 8 14 0x27247423d351390b94d56115126a1caa6a6e2c637e4dcc32dc2d458c830a10732d49b11d26a4545a89b30c16a4d84793530dd331c4c430d150e282e1863ed6147430abc9614e431c6aa922f213630cc71aaa684557910e3acb586a86aa3a434fb0872cd6716d23a11d0e55245e55926ad98c781dab25349b3545e50d0d5151454868b9a6ab08be22a2b26657909b2f630d510b51514548693558d372ec2da544fd0ccada9a84c4b6aa25a51d0d9ada5246cd1d26a0be4d59f11d26a5b83a48b15126a22aac9365d9aa061b2a8a8b9a6a9b8006b5a6a86b2e1153f45e54d0b515a5cd3509d1514d55906e81ab3a6155119d5c4ac86e4c2aa29aac62c61855b4c6b2a32aac8ca97930201b3156d5441ba5a551474374628d92a20c326cfb4d5610544c54d41e427551474b90364c54d42da4d8da8c4ada645630c55e54d434a7) (br 164 (pk 7 10 0xd10af2f63549aac218339436a31cd516d5853d5ac306b0826d9916b2bcd511d057ae6364d54f431c364d55344f5370e48d64f4a68bb2d619553537395691950e92c29a89e864a6a37429c62853a6ab08528c526a63839822d832bc5d9aa0d55b4e55ad51) (br 168 (br 181 (pk 8 14 0x10618a4d4c305e8c34f48e861cc31669a8d618a08d775150c318d61d3529c22c4545e8c91cc22cb71351ba39e539860d961cb365c0bc5b8af1a529d830fd0c54746541862c9ca9e82f26447f18b65cc31662bc1b20e86c8cb9fac594e23a5da6a5c85a59530e60c32a429764f41d4629790b70432bd830c52ed1516330e17b61cbb4d5610810e7837b06c58d62825b873d8b11d01b62c21b0657817d410ad2644680fac65d9aa2c662c4549a8dd30c0bd830c32ecc7) (br 177 (pk 8 13 0x282116192a096e13618f23d611bf26a9b8c28c51ca2829a9726186251d18b2da4f45ecbca6aa08c293530cc70475792dc1d22e47e8dd0b94f46bd4d504c70e518a2b4172d38ee3ce07b5858f0e569c8f30dab00f93209b365411a21615e42f541023344548a08d13944f4504e518a474d92cc6345c98b02183eb08a0a6e57810c1f27a23abc80f93733269407cd55046898ec188e8d796735431c5c831c5c966b383146aa3a4557926e4c8284c71ca1ca6a859ca50e53554d05c85c95abca6a5b5410ad18a26a05a4dcc526cc32ec2cc4289b16763430c16cb318a6e8569a54d41b22888505b74d8703f0c7b16ca8e99b33725a4c19b159c0fc60ce996623c6cd671a762d8719522a4d5795846145853d23a15e364c50fd0fd5e40258518f585352e40fd69c5a5bf45459cdf8d94f417931413d8b69d354dca7) (pk 8 20 0x6742f46e84e8d94f429c61a2acb9830638a762c4f5975a42f29a9155843ec23a62840a2ab0868a6e27a474474c52e410231456835af2459aa0c918a3583446b2e431e332c1868b161a2bd8d66ab7e13a5047f13107362c314eb0eb0bc17c75b2e13a2823ed372c23f96e1b25046886f1876cc1ccd9af601b0995ecd51725785483993a0d60ae2e46aa8236627ac087ea3a4c4c6b6e1f6e7815c6f5ecaf1410d173cbd89e2c2c389891d0fb62cd960c61c7d8354dd5045046a91610e27b2e5989b8a09613245ec0d4b4a2a4f45ed1d3445c88e8cb88795e316a681fc094749d3144dc2dc5ca7a3142e51d364a70fd1812b29b85e4caa3a4f4375155845b42651d0b30b92641ad412bcd52ec23c598b90b91fc5d84f58b0eb3f4b6a820872ccd131c2740566e8639fa1952d23f8a71955ed4d16118e8e92a09d58407f4758b534c502d18106f5353716d2e4e530d67))) (br 166 (br 177 (pk 8 15 0x2c235410cc71ca2fe584584d516731cbb1ab1a51676558317a1892a4654852ec6f4c9059b6a1833f464a1a18e5d84aac2b4826cc7176584d91954e415eb48d5a721666c9aa3162ec869caa087781f93615a23c2a49b43436423d155842d2b393531c2b43a44c9350993149b13a31cbb30c0b22b8648435893949c86a9615a4b31612dc5a4c702f18ed59a23125642946293518161cd9023d7b624344850624a930c5e88a8b8a6a649fa0c52156909518a18a4d856a6a214d943430ec48d113518131e5fcc19676541e42548d192c39413642a4684c799545569584a7) (pk 8 15 0x3945d835b56316538628a095e5642bcc74e467c22a57830d1532a15a6298b61c9b08b3cc1ca59826c589a2272a095e10d15c504af2ecd50345151aac3ac215e186c398eb485d8a098e09532a3146aaf6578c58d1186728bc969584344b4ab29b86882f94e15e61c9b8a0959355390a71922f26284296e3645d8c30a73065645ed954dc655610689412bc504bb3546388a860d6165418a578c318e1762b4d55b41522c26c8fd29d8b61c0b42141bcb717630d0d06b115282578bb354e55a567)) (br 160 (pk 8 14 0x69414abc8bd1bd30d951aa19931cc6853b1604d98e3f8648d526e5d86194ebca6a001b7a6390d4f40c943477044b125e59527a3556d0c6ac217a4a8c694a3f46a8c687eae217610a538b95e45e5614d4d913d31a176b69ca0a533a0eeb998b2ce6383b8c31aac68e50caa1a3540fe879cab686c8c198e2e42950d18d39462c5d9aa9e858c638b92d42bc6c9aa19731a6a9ca0d53956d0cb9662ec688c3435590b50d935412acaa1ab0ad22c632e32eb9961159056b5a675791a75b5634d43543556d3f539) (pk 7 14 0x29cb59670a7186de853b563942c2618435110d296729d611aa6c8355a702bace6dcbfac214ec596a31637e538cf976b582b9a2316354e558c316728394b316b2bc5acbb3545acc75a43949e84e8b70fb0ce5985995e6a8cc98e3322febdac21762bc2bc5d98e17629c3559766429d615ac31cb082f85d95e6a817d3d3945851559c1aaca8ca8d558432ab0a2a1612f53558d3905796a394b3863831c6896ac08d91cab18728fb5a48685e5814d537)))))))) (br 119 (br 99 (pk 7 11 0x4985888313630d4d0c1b0e8a82c5594d4a5860caca822b29c86a8314b74e42f4e94d48e83a55b4541fcae81ed153cd4b5dc564564ad8a898aa68a6874aa2575150adaba9a8b495d2a20ee3a5730a8a2a16e5a8e95ed3d15b26a2224e42d4e94f5634dc2c2618ac96d54452cac8a5ac21620af5dd5909b52cd5159079355115742c4ac94b1321d24d861ce930d4d09b4745646054b0b71d23cd690b096a2f45b4b49aa1f55d4f547) (br 83 (pk 6 12 0x2222969c93a09d52cd90c50a893a3cc1854d0af172564b1a72a583cd4b2d46ca6a16343ca88479613161114e57752c52c5855951d1505a5472d51d0a922a2ba5a4b50b93653d) (br 97 (pk 8 11 0x13712928e1391fd370af3154d1910ad4e45a85ca0e9a89b9470a6a6e9ca2a28e4dc4a41fd374e458515047ac29a8df84ea8e19f5cd375340924e82f4af2a29aa0eac82e5512722a4b489c96315d2e431eceac25a805c91e5aac2ae83ed610b096a83ad2a383f93504795e58d1516317d2e6ac8bd9732b2a69ca15a2dc83ad21615ec9c857ad22220fa65d0758cb54dd3d17728e316b6823d7d4549e8ac96311523c5c92927a9c8acac20c51fc0ad3942a5694a4b0a8ea6a9613745456c5a54716116e9b883a6a1394dd152d4e9) (br 91 (pk 8 14 0xb1a6a1695344e53522a2c6ae858d0f2764a833820ea69165786893610722d3b2c4152a69d206e2bd3d5fc2d45787493d58c00fa9a03ea0a1eb1b0601741c41d631631624f4af56d87058d3913522aadab21ca4eca489dada45583039a6a74aee1aa3244549e96a0e67289e9b22c605ec189313d364670b12b216a9e95e9b83543722a11106c8f22d4579aaae8bd96953416a3c8d92c28aab20b51caae8aea9a2b28a96209b9612d55d07291e2a42a4fb262b48989b29e88a9d222a22aac8e954547) (pk 8 14 0x4a4ac82e4533942e551029a969c88e93d2644589c835aee15d455471354dc22c4549c93613a5096226a0f24584d5071591e49b09b20e2f46b52c24cc785655d0795a54726e2d24dc33a4793926c5c8d69e96a0c6264274791412544e4b1036afe0f23da9620e29651d112722224e410c9ca9621c35423d392c56d3945449c83696909362ca3858a6e72a9a2965442b6a5a728a88a8b54741aaae83586aababd847ad2272544b496315d2a258cfb4dd3d3444544a4b4a9a116a88ae9390d15dc5a45aa8e1a29bab208a92628e459aa1ca8385a9e65889a81585291e06b61d071592624a54722c2fabb8f6a598a14d52cc9))))) (br 135 (br 116 (pk 7 16 0x16b03b9163251521a2a45ac2ae459594e413a628458d507d179354b09694ed6b5349884ecd513b435512925d8a68a6951434434d508f0a12ec6483b9392c51534c564262c3a9a524c70aca2a1761fa6988a98e12a628544bb3554d29615125462a62524991630610a92d6638b59762dd5106aac65a54d2720620b72559519210a2c4d3176294fd5044c431cab94b4e418b31d63296a08b58ac9574e426d4b454b5) (br 165 (br 99 (pk 4 5 0x1412b634e30d9707b17c2223f44456365c9b) (br 106 (pk 5 8 0xac85a92619c2f22e44e4d15fc24d671ec2baa094d1514d50718b3062b2ad89315b59c8f) (pk 8 16 0xbb8b18671350b93946b5fcab85649d1593943955723c5fc0bc7e898951129444c78c7a9a1fa9a8ce3582b49d13516a3f46b1fc4a5570b695a3124d4fd1592da5a4b1a9a2b25a5390b91353f47291555c8f6fc316bb83d862c8b19c3f46c89a96a3fafe0ce2f2bf8be1fa4e41fcb51ca47b56098afa4e44e56d17d5445a43956d504fd1591fa2faaba6a13a5644d4acb168a82c49b16d5fd0d65c4a49c8205154440824585c96158cfd1350548820826489497a2ba5c9fa1791928aa222d41fa6193226aa48f61860c33149aa7216730d4d06b3f48f0b52c24346289a939292272ac93a222ccaae16a2827e8629615345642e57f2ae9aa0e5380d6df9ca4d45e84e9922526284a8538d11928a84a46b1832b64545256d344e5115161252a698a888b388f1595844a54d26a9c81ecd115d0b95fd350c55345356141caf))) (br 179 (pk 8 14 0x30ac48ae90d18b31d6b10d55c8384e84e9892d2628dd04599234c374bb1691ca618988b12b50d0ad06495e34c434c358cacac22c60fd2555d2d2122628618c5395290b115d17a2f25896b132578579766a84189315d37414a4998a5a45d8c331d4d1610c531c60cbb857857976ac9aa19730c1865a9a62d65d8d50c71aa30a306ae9774a55b0791aaa89fa14a25231cc50bb2d615eb69aaa68ac8ac8bb0af34c689aa2b2b08698b131d154e423c31c1e56d2fab1829d9558416a538bb0b518e2ed8307b2d6adaba32aa88528638c3254728a88caad21867295aa684982d2688b91e44a8b114d2d6ad95e19720cc70b92ecd50fd0a15345dd5d0611262eead8ad9ca53460cfd2bc61a0e17756cc183556d3f43554d4e541) (pk 8 14 0xadb2209530cb586196b39414ec4a2a2fe394454bfb121cabc847a52ae8b09295a54d0434fd394a683548f4d4216c884796b56cbbaba2ba5356950441d4915d06aa9a26aa4ad60b95fc4556b13131c5350756d3909da1a2fe29c5c8e52ba9a8a69792ba5a4574e54c5570c706b08898a324a712930e4c4578bf9d65b83b98ea68bf85450d22a05ea696e08f534a74ec65c344af14e2c23f4a698ea08575291150bbab6aea721633547e8689caa085fc479073141ca3128a9391635a4c52dc314a70d52ec1423b98ea6962c18ae8be90d10d37416e509aab19691350b7454b4a762baa48ae8b5a6a4546e99d2629c8a88bb16d5042ec2ed514d44d50722216b4d53965c5a4ae8ae93541cb0872a9222a9caee2525341725b9072c29a8b09ba2f2585150b90832dc2e4bb3542a2bc872ad6192ae8d10d33550d55d59)))) (br 87 (br 165 (br 131 (pk 7 12 0x2c400cb514e2f42d48e82cd7b16a729a22ba1a22fe53a72628bd8bdb3e16a67d8714759c8f0a8a9a14d2755d2c65c427a4e84ea82b389aaee27a2b29aafec585a898aba1ca2725aa7a12a5a4a8a3a2729a9722f25242b2358921355e429abfab25249116d15d29aa08ae9414d49e9ca0795746253d26a3322f2ae95b2c6a496a15d504a68b3a3a2829e85fd3d0030395fd492d56916d3162f662d6728ea89aa1aa0c9574c519b59c4f58b2f24e561) (br 163 (pk 7 10 0x10d08516931561047b02948618dd14a2d26285851d1614f4b50aeafe2ce63a2a12a5645a4c51a22b25a4b384a8b5575293951118f14d05e96ab481acbd5b429adfab2478c48348bd0bd2d5690faaba5e40dcbd5b44a577072aba2d4285152f2acafe6a85a8488dd15935467cc0a9a4f55d2a233e2fabb987454f3) (pk 8 15 0xe518d4a43128aa7a07b2d45f5151313955d18f544454625511292eeaeb9e07f4445440a4222c5af6729150bda224542f6dfbc6cf91e15b78cc5b1e3121ca94b9ea68c88aea522ba9e951151163316c48aea525e424d69534d514d07913d29a35b7e31e5394104a58d4f45f5150bdafaa694118163c8f0b914d4a5cf4e4b08535790c5b12166bb837a9aae85a82a9aaa08bc98714d312bd8bdaee1a612634c8f166cf98f56c23a5a89494d2a24e4c517d064b12c59774545e58f29cf3072a624a49e89893d25279810a3581ad0d5a45ed293945a4c4a2aa685e54d0bdad29e8ae9774a4d50949ca31a4a54d22a9c8574e513d4544c49e9293cc5a49493d35467c5f58d2f6a693956d7f))) (br 163 (br 168 (pk 7 12 0x7585845f2dc479072e616164c83b1e09666c5357b0531c316923c63a3a222c093164c1e4728b90c32ba5b51109bb2a2f6b4a9a32ab096e0363f42e4215691835b4d518f585071e6b38b9847ace08f5ecc9a222ce2fab999341d59) (br 138 (pk 7 11 0x85344b086488e9615a42dd195745346642258911d5a48caba4a82fac48b39371aab48618a75b4624585696054d2c45fcb08698c73f4344d51e62c22c216e9b8d56242c2c4ad2aea7a0beafeae81927985b9675f463aba6054d027ace8884e8b329a09b2441145996abf8378ae96ab49aa58559) (br 180 (pk 8 16 0x6a8478f301b41d9f08eaba29a68afe28210a195284b51aa2ee2f2ca98f25430c63a620795f4c796d504fd0d50c325433e799615042fe61a62868be90d09516a6a88899331c2f24aac28e89d9950619427e831c6892a54a9a0c34342055d29a72ace1411caae85748b08f15d12a5096a29c29cc315d04d9aa31cb0adaa08618b918e989fa1aaa69622fe30a5fc88941354354354f30d54450d1071aa2fa1622254d21a688c3282728799112d559046b0a2946a89b8cf97f4a45e8b9061a52136639fa19f31cf317d31e23ace85086b162c480f2599363cc58afe6a8b398f584b51851853f4529520b326c378b112a1aa30cfd0349aa2dc2dcc353418935541137575073953d) (br 158 (pk 7 10 0x524c486e92a1262b24d883047ace639aa22208f44425430c6b2b52917106b5fd370c4ada2fe30ac48bfb3aac9aa2760de2f4b318930ece8c1aceb096a13234a949611a530c1365a98e06b2d4b9137354fd0491413027e8ac93741ce5) (pk 8 16 0x3cc6f0f30c541d9f1771493328eafe18e448584c0a52252bc97a2323945a8eb0890f331c758759ca2225a8c223a13b1545ea520124491924422467d4107e94294879a32cc8418e52322fa8eb020912544280d8d11928688e8bca9a584c51ba0994741424ea522e4d516d2822f22f288816ac28e96a17d5e46494d1792c28e9413f47959c1224a8639ba2f411e4881854d048a9a3c9e633e5ed073144a44c83c86113224841c8f14d10a3cc0d4dd59cbb88d22225218a2f46b0228de2f44092abf9220913cc8898e6a824c50941094afe359aa5a82551109116a6a81ad4141ce556411e2dcc516a159534b081a96a2521365aafe2e4d514d39416a9b85c8e55e45e57d181534395413f4b1))))) (br 155 (pk 8 16 0x10d1072c29e85ccd12ce1ca618354b12c22f2c197318b59d8f0e52f230c394fb5fd4d0c1ace5cc538c32b68a82dcb1189186344b38b74f42e6728618b756cb3a9a9c82c441c3557f4f5695244f44e45c53d67c9a8299830351f6d78c18c9b5e73d0d07ead29e9355045849c89cb3e5fc355355256307f0daaf6bf8354932b61aa272b195b23d9f09c8f22dc5397f14d2722725359f56d6719f0bb0fb176cf96719f56d8905d9815ecb19675840fecf8b8ac633a6255b41c9c8ca83790b624b8afe9eaba312584b89631632f6ad856d8163c7dcc990731ec18a6907b2660c73c6059363d6754444413567c910b9a521661854a46b6acb50c9ae62cebfa9a41d5d0ceaee0d664c83ae659c1e4c99072b659d4d0b38f656cc183cae641d3d1950e510b6d41aad4b56ae81cace989574caa7abfa722ee5cc23d3d0d55348889ea0e2720e54e48384a5ab3555d06aaba86830ce50ae9aa5aa7abfad254559) (br 187 (pk 7 15 0x16e03d1ac1e58341c1cd61161262b58f359c588b396156c2e45847e8d51ca1aa3f44a97b326c18ce99f56d6707e9ca5883ecfd07341d6319f16723a435632c2b4a822b61291e429d7d0c2aba2dac1a82282b09150d52521aa6391556d674e40bb1acc19aa1725f4235293949a915072a0e1ca9c86aad2a0ab2183574395390d55a549) (br 179 (br 168 (pk 8 14 0xc318e20e30c7f1c31ac4f43ecb18b59073729e93958423c7da1ac18e183ca1a18a5c8019aa5d90596b56c1aa5a47eb2641c34c499e61c366c6049896d64cd9af2193585950b988aa724f5610fd1e68685ac1b62c64ce19633558309e9fa4e4504d51835acbb2b6c787e8698d11e6868508dd31c24c9c81497b564b49aa1fa454628c28b59ba166374a518a638629720bb1994e4bc8e189caf6ac8b9574564b49392042ed733542d25b85c9fa179534f30d31aa88a1a3c85e80acdaaf62b2e7a9a18e888a089d22206f1a6868478a08d120cc70933554d2dc62c1fc5c9fa1322e4ac98b3556b13d15b1266a8b941c950fd0ad1fa9e864a220f24443f53d17b29a17a9eab20925349ead227a565393541fa9c9721832f6a681654d23d0d1adbf) (br 156 (pk 8 14 0x61a520d660cd51ba176be83556b1634a53d0791ca1fa67cbdada10716e58ac622a0f2628689ca4782d2dab061625d8bc8d15b423c60d5d58cd50a10e55f4345690bd85ead2628d55b5290791620be28459b0663a9a14a2c65b4e50d11fa306ae8c18b92c4d51baa08368248d2b3eae858b1a037345690f1b7e37eae96a5040523146eb7e1833546eaba504c706aabacc878d7b01723c78cb716941c3ecae94111e41c79b3e2c6bfafa30666c23d9f19f15d5a4c514d0b508d5a55d39416acd8a68b35a44f463569344d54a5591150638b22e446ada1ca2da2c4d50d531cc6aba1fa17b5b460cc7b0a33e9e96a0b1574a68cfa7a33e6656d2b26a87854d3144f49d9812b272a52ad80f22ed3b57561) (br 160 (pk 8 13 0x14edf8bb18915a3ed8317d3326955b06aac29e85b4fd17d18362494a9a7286a8a70d520e0d512aca9fa16272b7e0b95ac16aceab214e3f45d82649d355892c29e82448527a1664a8b08b0a7a374b50dd1927e84f41144ab2a949992b22c25c9aa13d12a2c4d5395830d31e65ac63814b862c670d830c70d570cb1b5e29a6bc79af614d4a48399935a1fa41c6fcf36246656b67d5b5742f45885b98e2ba32a5c55b67c32a32a2e46ab3ead830b06838598c917b56c56d9f3cc10aca85b94a15d1e4d50951627286a90706b2c4798c7176cfa9a64c354c9807d5b41c4a41e4d55358f18358569) (br 166 (pk 8 15 0x3ec65406ca713217a7d92a192528d50c4a1a3546257d17d5646342c5b113d12a2c57d4a4e50dd161324374bd0a131c6d4325296544a4374610b71e44746950d2442525089495b34c5e8ca98e7e92a022c4196e4888c8c2234950ac9e6464bc83fac209d29c20cb712941c4792231c7905711e5898a10d5e425458ca14a44a4244bdb062ed593540b7564bca1a3525e4acafa1a26a8588588955f5293955d1892323623f57d0c92b25e50d08892a2c4c70628a1564d52c21fa1fabe90d0d12bab083c8911fa6aac68a9148689623cc0c32b42b45b9a211e344950952c4e50589ca62a5212a3f4254b70d10792dc8508a98a14e699e6868c18655871b158d8f5840a12c56d2760b98de358b10951e638ebf8b160c2c4bb5744f44a8488f22c4d13541a2f48c30fe0293458331d69) (pk 8 17 0x1591fa25272835559454252618d12b2585690b52c22c2d48604bf8bfac25a8e54a43543942ccd528412afa9bd1ca6145c8990b9354b096a1aa6e872b4ac4815866dbf2d473d151ca2f65cc2d5c317b60c5d9aaac8868c730616a2f4f320e31260cd52c2b4aba36235483823c5c9fa3cc4f4d55a420e6a9155641cf2cd2906a8dd2cc1ed636242ecb71920c56246bccfab67986a85e8ac9aa9e93123a1fc0f49891d0bd4f4354b360c1aa94ab68386051d09d1593553d04519298ad6ae83ec3553d13d2ed5d5853b))))) (pk 8 13 0xc88b497b33ead80fac62a2312ae8624a49aa2fa0926aaa233eb49615ac5f467d8314eb18a88bdad21361aa4d4a133a9497d2c2ada7a0df91ead96114127208a3553d2c22c23554916b535690e9b3e136c18a701f56d632c45642d69ea920d135494a9a1621fac184aa925644f45ad8313d5658b58c5a4354b1ab22b2a484e961093354564c1ac656d3d574584ad8ef95b56430cada7a9cafe12a08f56d3d0d553423c2c460ce504db06c5a821693545a4c30d530616a53b169eac600fb3ead85855b4f5391412620d362c2d2b58b93553d5458f)))))) (br 191 (br 71 (br 171 (pk 8 14 0x5741e46349496958c344619d6a68dc94d4e41e53b061bca0fd5353b1e54e55b03ca9a858186a49371493555d07903ca52136be9ca1ca6aa9a13a166728d34343946a86aaba9a86d55d072a16a68cb95d4d4535a14e41e44ed0d13928eb08598b53551556414d26a458fb58c9d816d5b26c7587d86a9321aaa484598a5985a81ccd106284e459d65385253504c93a2c69ba2a3142440a21589b1fc52451cadafa459ca262454565350b7524b530cb10a90ae8b65649d09339451c8b0d509d4743555b0c3b96cbb3e23a3825657d1352fa32e86b3e6984d4a482755d474acafa1ca4d42d5311115652902d5ef47427515584c314e22a2d4314274c329ceb52c5248a89a96a1392d4a6856a6a6289a90d34c5f44d4fd29a2724dd1530ce9) (br 51 (pk 5 9 0x17b0d1159574d30aea2a394c30d109e9363a4d307ead21fa5885b4989caa59591153a4c31694ed47) (pk 8 14 0x1c5741cd4d42c4e44d5491695343f55d4dc22c22c4e9aa1aa5887d9d2a388683f49d0fd1795a45a916a398615d29a859371692961a226c5f4c35754734c1fa4e49d0fb95b4f456d1d2d42b69c856a9a7289c915072a7aae849a9a9b83c82b4b522a3f49d1111fa72a8e2ba32e27a4545855d58cc30a6aba56d6704f55d0e5116b4986a396e0f6116b193b1673ac1e40f24a93a6194e2d258c5a5591595742c62c886aba584565371614ec0ec5e8c3534574ada72b3826c6c4c314e5e5690c30b967c4f49b5754715b31603b15ccc96151d4b34c7f1892030b4abac58b497b58c1865b9d6a68c5a761a658ccd831b165ec534eb52c2d267d9b3860be58c0ad3b34d5b0d50fd30c575910a68699fa16a6aad216d5855d4f418a30c1fa5a9a6b49d223a6046655d2e20b93f48684d9aab68474c35854b51d87))) (br 63 (br 165 (pk 7 11 0x3893617d24cad0b50b526cb118b2f42c64dac205326c62c9893d574bc84da6a5c90d11502b3144a45c9fa3be0065a84e98a568159d21155e46287e862a3a5c8749795844d45a8c54a557017cfd27a474b51472bac28889393156730c0f63999b3320e6d58474b921a6982e5772cec581e4530b3a222ae568f6618618618c5274eb1cf3161725e50758ca7) (br 116 (pk 7 10 0x9a8b4a1a45455cb188b2d417c22ab193d2d459c8b2dc5349b886ad221a8a85356714d3ed6310d10d22c2627e9f6ab97617658c5a49c9fa5349e91511551c9b0ada720b92725aa7a2ae2b29ca6a26aa689ba2a2ae869a60f31163b85f1f61394f486849939454d311526c9d) (br 158 (pk 7 11 0x56416e61ad21e62dcc5aba139565630a695b4e41ba584a68fd655632d21fa3ea4c98b34a5a4b085e8bb3755d59c15ab18ae9362c64e45acb38acac6ae96e2d64ec6ed6329d070498a716e30c3f52916758486aba0b72d42ce434fd0a72dcc35a547) (pk 8 16 0x5356914d4dc15a7289902b3ed57083a6a4348a9a613700cbb1691693943ed3522a06d55ca3abac88454c306e8f25d85ad693145c8066619ca29a6c87d90d1494441bb51ceb316a68aba6aae8ae94d58c1cadd8066869caa6ad221a21ab088696151d152dc2f2534648bd5742d46c8f39d69b9571155a40f2dd88b2dc454869a67985c9292c22162dc274314e51a6a68ae9ba9ba7213927479c9ca6a17a2e42c44a96e728649ba83ab218b274758bb10d34c18a949ca12930d5709494e1862dc5d8a75741cadf9f6b182dcd314e2ed150e50fb186869615a45745a4aeab22b22161a6b4b16a6a6e169534534fd20e2d65d855d4d2d2ada761760f2574fd16326e13a39529534274dd1374545746152956d390eb02b1cf2dc7e9861d622ca70e534c1f63c8cf85c8ad3f4c308b29c69ad20be116538ae96134d1551d67)))) (br 171 (pk 8 15 0x2c6a6819a2a1863ed351355746ed3105e93a2a4354869a625256cc30949fa264116bc9aa3ec00c4e9371794ecb32ed9f16326e26e6182b9a60d95344a53522a03e868869a65384a4292949aaae8dd072a523554d04ec8b13a5983c94e8680b9a134667d1551c68c948df93b5e426ea691568426c4ecb32c4bb03313a18a6c8b514d2c65d8d316329c3140b13155d2cc2ccd314e9ca16ac8455390beac6a6894a7621a6989b92636637e9d9761aa58c5653742c2526196327221a4a53b56d6717d2522764dc948d55343ec3f4b505a9faada6a1328681370797656c535471868a9d219957472d87126386ad88e9a610d5348e88e9a6166adb3e13633659aee3ac26c5843947ea52a3822d29181274584d356cc310d03c8e6628bd0628e64e8a3aee0e6618d329d4b) (br 155 (pk 6 10 0x15906182e2ee5daba1862ecd5ac60bb18627aa4ad2316b3830d69564344869350bb26aa4ac6db85e47dad21fa4e46c8859473943cc9d57424d631860560565a55902b15a27a6a8fd57457430caea7a2c5632ed9f) (br 163 (pk 7 13 0x1b32cc1cdab13d0c3356acaba166bd8ae9771a613661a9609b03996121a6c9772cc698ac986ae8598749863ad4b73c2c235569059ac24346aaba1315a4aeb220c35a4e90370fd1d2618398c313675a96c38ae84f4b517a6a82a44e815a527e89495a21a7498614b2d29e94d23a1a62d5150575153cc9d04c8ad36430ca90072750d2cd9f) (pk 8 16 0x1cf30c464b092962c2742cd5b05f2ed9f57407c2b659b3e0ee62d871f6b18b198b0932162c65db0e176cfad206d085b0ec5aba2ba61d6918312956d6315b0b115a499a62b65b8ae8aeac65d8c3870d8756cc34f417c1864981b976df80dd4d60c2f2575632ee18a94ab69c809d69d4d2ec07c58dcf60c3f44349ea52ada762d24e434c5ec34cfd2d2b1a9a0e61b234d4d2723169d8a6976c394e0be1a6598bb8d303730d5b05eb0e34ca752c52426d390c339eae8c39cf24c2ba6a83545736e0dcb30bc9aa3165992639ebba962c61a22b459a96d58b195d1620ae5854b2b24a4a702dad20e60c516ca758c5354b13929658c5b86e2ba33b0627658c26d8704d49c93d2d44f55d26cd303313527a2a52901f274c356d07)))))) (br 199 (br 63 (pk 8 14 0xb08a083da9ab48d38a08b4a9a2c29c91eb182f8e18d6386b585c96123d5103ab0a09923c5f53d23a5a82748f3154b0b0b0245452d7b0b08dd9ca47ad22cea8a8e29a1ca376a6ad21d232ab3aa29b84c8bca960c54e567000cc54e4a893523a4782ce58a72544a591d0e94d4b909c9d2302a5ac226a9baae0c360456d770e91e6454a884d9151e6a5a8e21a1869a89c9352d4186cf9624745dc8691d1a34d54b55c69c0545c83696a1412d56306b06b2d49c9864782f96d29a4355759cd315722a1fa22a9c84a5952d25449ca820f623cc99390d35a46fd6353423d4708b0fb58c65c871a629a3148e986abace18a504bc9471e616a23a618bcaeeaba9607508f58c9c96930c2046196b34c5cc30d7b4dc5a5474f4a71770c356c3ad510ada720e96cce1853b26a88a6939282b1830d515ad6709c9722b42b4dd0f226e4d49889ba9a16a949d21724dcb155cbb) (br 83 (pk 6 9 0x5a413cb5027b9e6285a9a613a34cc301f1875ad0718b4dc13a244c351c4e4a687598a1226184c9a61a230cb10c507593a618d352d57) (br 105 (pk 7 12 0x3a44f13d4e41ac7493621c4f59f15b29a5456b14d04a8b524cada7a15b4f4a6b3eb18858a687ea9661876d8136658d870b1a822b6a5861a9acface01f56c13d674dc5ecb09670a6b02a58b3aa233e3a473c8ea96296a8936a38b68498c353458ca690d26a748c294d21a4d45851d52d57) (pk 8 15 0x2ce568cfb164dca38589475b45a4a3a7a2f451cab8a5aa28691d088b128a88e8058b0a6e51d3d2d467cad90b16341c4d4a5aae2ae545470e527a282a893716333eb38b691d26a52d5711515754547274584b395b11d51c4e55718b52cb535400c839471354a40949492214b58c3449b2744d44754b11d51cb531413cb59632721fa5454726e0753f49cace26a4544e56713552d5714b27a2c6a68a6ad230ea89391720ad5a488a8e3124d43f49a972ab859c434dce504996152c37ea6941272b39373ac4f49c96b14115b4f48eac62c2b38e7a961724f45f54b22a30eb0a8e28e9b84c8b69ca1d28a8b6a622628e8b89614d5572d4c3)))) (br 99 (br 163 (pk 7 14 0x23a1415b4b39fa2da2daa6861ab28a83086f1196742f45f19d61c3147903b34c354354bd07930258a9a1153cc6a848a1a888c38618b934c1e49b3f55d0fd10d44430d4d11129a3f4618f361c0ac8894d14d1fa4d8d09e669ad202f9e6ae8749a6c982b26aaba0994c4142c3aba7e87495945557) (pk 8 13 0x15906996a312c383cb4a5a55d2c632e42cad93d0f3326b48ad8858b33f55d50456c1aaca91157424cada2a0d31fc3550b5a54d1632821e6ae8aea2a1a6a685c9792ba1faa08619795347f1311874f45e5712825355b52c3125a8d503f4542f4ae98a9c84d4b514d0b54d4fd0c50c6ad69a84c9fa9c8628d321aae82949d4543f42d5350fd2920a630c4e56b4d59710c4e44e48a9321394d40251d2d45344e53523a454c313510d27469aba3f86a894939172b6824c4332e2da5a49b61c5245c5356645c4a69352926986554d26ab1ab613a3f4a48aea7285aae14234c6194913d272ae8a686a8439993f55d14d4542753959cc18dd8cca72ad8de95d1356646047e9a6ab8a09390c1989189306bea827e8c489e95b4e55d58d37)) (br 105 (br 171 (pk 6 10 0xe5292252a685757d4744750d14d3542e4be82e55b5c53514b27612a2cd4d13b0b35353159c22213a6a9352cc6186a97a26a5aab221a4d4e9) (pk 8 15 0x18b5744a42529ead2ad87485753d2925349313d56d6306b27a2cc5e8b90bd1727e85e46b0398d6d5aba1356655b09358d4b1631f518d564d2879ad2ae816ae79fa20e3f479ad20451ccb18b309956c85abaa083f87ead22b6aea7632e16a94894a822fa1292d5692ba2e27ea7a2fa2829e87ea6215a50529222728444e54344a4a09aaa5852ce50949ca0feb497a2a45a4b35342b29e8bea961a25e8b3455671492ba2ba1a14ed6956c5348a83f48515b3cd5d59c3cd5909e9ca5744f4fd58d371590b69863a46a8625a53cd3d0791d228230d3d3f42cc61a9a4742ce252b48e51aa9e8c28729315f4fd07297a2cc6aa9a2fa8ea9629a4742b6c08d527661d3d14d56441c1fc7e9722cc5e82798627a9daceae80ecb4a6e5f48e95914d2cc474ac97a30d1509b64d47)) (br 97 (pk 8 15 0x4ed5d0b8a96574b4a7a189296cb95b5044a42543125aaba9ea225ac2fa9e9d21722fa9e84f473d5d395a117d2ba62a721d6179274fd1294e4b482724987f2b42b4bd16656ce55346c44d4a491d2d6cb82f28aa724742c4ae91d5244554d6244749a8acb2e9d8ae94d1353f417aa69353952905880fa967287e8e51292d535135474b90e51a14d48e8b69354a55b55c4e44ec5b5411a51692c6ada7a0ada529eaba2828e8bea925a85aa6a16a12905e96a6557d4e49a9fa47456d4d55d071391112724e855cb54d44d49c9572ba8a90d1395342faac85747f59cad9111672b6a688a94d26a65c4d55b55ce54dc296474b52d22da7291512908eaf2ae87291d5a48a9fa21a296728a59fa45459d695343f4e905a93a17d4f48ead2838628b694d3f48e91555d47) (pk 8 15 0x5724c9d96b10b2b62f62fa9c93558d37024a2a1cc85ace0da0b67989b16221a4f43954123aa58ac8369aa2f468a2aa383145b2b64342daa482589b534e50952961aaae8ae96b5651504f00b2ba4995b07342d390ad9aa9aaae2c652cad839aae7e8498e6a960da3a40b614a96ab83a44f2b256c4d5574dc4e420e259261cc4f50b59c2ba9e91115945401d1d29223aaba8e2825242726aada2ba8e915056d391e69b9474f4d109d2f4272a58ab89ba728a8ab9374d42aeae9352928e98a5a83c88a93523a5a84c9151ca688bd2444f45049cace2c601eb387298aa585b53926a1352d4c527623a68aae60c01c12c7496a0e515c474b559d5b03c9ca3f45a84e93d282b3a1629a00e8386888c98a2f55706d14152c21a5888ea96ab93a2ae15952cd52d54722c1629c8839375349e84e53d2d455d0d23a454a9))))))))))

set_option maxHeartbeats 0 in
private theorem part4 : ClosedState 279 (0xa2000300000000800000000000000000000000, 0x40808808880088000000000000000000000000) :=
  br 91 (br 117 (br 193 (pk 7 10 0xb0a9a4f5b71b712e1922b88f58c3ec58d410b097aa683ec5721224a19262ac2a8ace0fd505770d90c53241424c8c54940367e9f60e5425671670bd08b3ed5f4f41d2e99671612ce6c8b19772c26689a9923f5415bc1caa89391514944953d2925353f) (br 43 (pk 7 13 0xdf84259b37eb38cda7e57c9b89a8fd23a335770cdbb617d535bf1bf4dc9f8acaee5189b95f1cc3ec5046c93622239813a4f4fb16a2c6a099a0524f48e9b2318319962a208e378ab84db8e5dc649f62ae03ea885e5571415dc545c71cda35c427427e8e89b3246593204e27c478fb15127e1f69e9361c74247357d6f) (br 63 (pk 8 14 0x1bf1cb17b6fd8b1610d5866c591632c61ac613d24a9f85682c97a264618c91313347ea82b78d18df8c670c618d1adeaf8848928648cd2c2a0ade26a09d2de62986af8e616356413a1924750962d510bd132a08635512faa686689fa4a3168483183250962cc994630dd31bf0730fda82db87293d0c9505bf62c424b893f70c494a093d5ec24ae985ea123ec066928199323eca306322c5443250928239b3627a5e4a0b26b7ace132424535250bd314324314bda6a1715bd251671955bd411cc19aa08314d92643146f0c9424a31932fe2f268d5f0bd59c0665e53519b4949e8648cd50406684abeb79162fe68c62d672c674c1ca3358b2b24f4a0ade61a6e0c32de5a466a4a2c69a93916316f4d46e4b19ca2c6668fd5044247e80e662ac2928b79254753f11d52577) (pk 8 16 0x2641f0e513a4389299a13a618a08fd27e274af86686cb26e38c08fd55c07d370d1a4a0c28485f21c07c274a0925334658c6125274658de4d830d091314749283188a9250ee3959b326b3859d514f462cbc9310e559d411670334f42a2b3a3a9f8618c90de18d370bcb4626ac9aae13d11c4758b15126abcabe4589a88aa7a16106490e9a986192848438a1084b36b3aea10966d1d54421cb889897a3344d4c91faa08b38929929f8b38bcb4636ebdaae26a424212649421fabcabe39892864a1209b026bf61d49d5442043ed5f4f42745ea822ae4791604089a5e94605618a2f404d84c9e941274d922c2d49b028aa25047294632c6f17b32632624ae3884acea88494509b23f5370d9167494544fb4f43565dc9899a0bd704d950463084dc72ae3269b93630c2745e91d08516a494a099a1f6504c905130ca317c2f)))) (br 114 (br 97 (pk 7 11 0x2891632a4dcab90e0e652423c868929a34dc1cca55640ac9b8732c468d3557c06c62d631bf27250411e9eafa27a86ace38623d5726ea6859d41167544a4871cbbac6282b390e2fa43425cd513d2925884ba6aaf8db8db8d558c254e798d162b3a9a10e2d637ebdabe68ca6aae4989a9410fd2da164295a326aa88d1aae0caa82ac8d18cab161223f535544ab90e2b20752daaca6a1aa5643552526aa88d59a32da58d3d57d6f) (br 152 (pk 6 9 0x9327a4e4a494d03f99910eb5aa21094d4ac8ba83f97a06e1964bb06a086ca9ab1886aae2ca312b688696d27a189505635643225e85ea7a163595091653ed5117755d6f) (pk 8 14 0x13aa09511371594fc274beaa2afade017aa2458b316d13a12aa8946c182756f0a491a434d915a5585681b8c613a559261412746280d832c2f0072ca6caa255c9f832c6101b365415bc544928c59574d411e65a7205089131559030aa2166315594d537167135365411fc15a6c8a10a0b164fc911631b257c9f8be0beab88724cbd04dcbd07f21c4e86aadaa885949a96d424928b79254f406aa89a224a9f8134d50d92b44e8bd8b29b2316b497a38eb6a82b185dc4997a0bd24a49849916b1aae08a3645b43a45088f2f44e90d494274b186c8fe24c8b1f60234dcb19a2ac9721692ae28d590a31574953f0479024445b4b1911042902aca4aa88b496315115110eac9f60812f5251a29e87d8d1212a485ed6916d5cc2b54916d10959c56aa215a2ceb9ac6a085e92513f5042f563534cd))) (br 116 (pk 8 14 0x22a2ae9a84e8fd4f44c8ab85eaa29285e82a9253644ea8208b2829e88d17a30455c648d927559085ad24341cc9f96a09b5bca69f627e5454105cd6f26d250b0a7a09b2c29e9212d40e619c9f95706c916b7936928b785bdb726cb0a82b182d292a7e2c62de7ea82525773344542a2a69aa04d534c50672de29aab82caa266862c9bad226a9c8d9aae5a8468fd0d52d41cccd08b25c4545c88f0e60593340cc8b4dc7f08f0fd2e419aa69aa8584d55102f2be9e85a8cd5056f58c2b29a8aca720ad19a3f563504a4aee6182f5ab1ab58c2d4264d917ab78acaae11a274364bd09d0d913a5e9aaa886c8b79aa9f82d2afab22ca9f80dca51aa3065aa82868ac9372721aaa8a2a1b258c9c8564d9504a481725e8ad3655106c97a3543542b4c30b35dd6f55d354242b4544bd16a2a27e8b28c6ade16b3345acd92deac8458c35453d17d53531) (pk 6 10 0x5641845d4a71a29e85d455ab21692b292a7a2b29a82396716b2ce0de26d6f314192bca6aa89571512d2a4a3a1565240ab275512ae9a8545754f531)))) (br 83 (br 108 (pk 7 11 0x27426a4e93212a26aa58b1aa25584e8d389129686a9a618544cd3244f49885855126a13555ca8a621512ac4fd0d151274cd10d1313f49a9725e8869351354c42a29294d334c91352722b2a894912526aab94d30cfb0a8a7e0bc93aa89575bc27411d510a8ac62a2b7a6a16f1ccc52ac26c1563998a2d42a2558a8ade55d350992ea2b29aa7a988b385598a1672c6ba9374f45ed15334f9) (br 121 (pk 7 10 0x1b96a0b521c7f12e2de4d84e8ac94f14f5445d49c855aa2b38b2aae9881e515054946ba8a595713d5bcc11672ae1523056f54455a3a29653c23a0d8a8ab25045454f59caf3745a492892aa209d15229a7ea9614a19562d672aea8a3a0b22a4a4951090a968685ec54a965452542442452828d1d26cc50fd0518ce23a7eaa21fab48b28fd11d534a4868d1d5455753cd1) (br 110 (pk 8 14 0x55ca589f9574e42a44682f946a084e9372ae3154918b077146ba965073315510848f2212444434cb1324e86596a5288685456f2ec434b514d3044e4a4852aa21631fcaba9a3169a93a9885d56100dcc55854b2624fc55d4927a0c155d35054ace28c39aa28e82a8792724241e4a8868a7221c9a865a9a4e9861520a9475670cd31418a54856a420cb5bcb520419a568769461464c93a1220ad4f49d0cb15a314cd2ac0b2669354dcf909c93a0c969c3256d5444e4b684e946a58338af146a689a94d55c141544a699266821aa09351411864556758c90886a9613aab8618c954455ca8a6ea7855c29607e27d9930c9d264549391511824e4ab4c4fd) (pk 8 11 0x2e60a94fca69513ec30cc513f0c35445ec30ca3504a68a5850aae2ee55d7b0c35454914118352430551149535312744f4a494d0b186a30d6714229a62a6e0a1494a88b9a822a22d455ca8aca989722422747e83284d93a5284449509528cc307cace1510d53718a6686693d28212528d511574e40ca9c9253f4b934448430c7f09b2a2ab8908c109d5444fc55d3528213aa8a123340fe4e86694661ade11d27411d0916a2123345d4c30cd18685aceb083f84c9822d455c9fa3a1362c6146aba6a848c3434cb)))) (br 171 (br 183 (br 155 (pk 7 11 0xc0b2aa887846cb22604c6ab2d184389aab2c98544e51da3029a8668ce9ca26ab9ab261828cd10d1b02648c3043862862ac2768f917b30d951711f22f661b02928628c308f605350c69ca37409b21cbd4943644d4628f919292b3617d49593564eb) (br 168 (pk 8 16 0xb58688e51d2458f30251596443f4314ed1f6b6936c986a8d91ba3947686e8d9564b691d68c5c4264b88f363c5d46fd796542c2c0821d95615cd04dac260432a4daf2dc83b46eb2a564654ad1b2c883f5793220fd6558557c10e3cd8f32a2123cd7d13513562411cf39a739ecaac21993244d5b91e634621d956446fc0e68e9756e4b88c888765411cf359d9b13513521268c6e89f1160c62649b068916439da09b264132d1815b72438acae26481b89f0d108b274872f43447e84d5a321c239e6c9869c7513226aaf89884ca2a4d4f9092898959265a72e20e23f55f324798314bd0f3324478d193e15968d5f11c09969cb89923baf6758c087693a34427559161474144528dd1593956d18131e322e784588757ceb0d2b46033424c7b22b584244731e32ab38c28e2b2232ab68478773ada35ecc3) (pk 8 13 0x49466472ab22f6b691d1612da31ad197909916169d2505a4c5584c2a3a758c69812d25f4b88036d1b22322b6ab2e381b8bcb120ded38b2af60decdaee2120ea5dced0ed5e5310d906e90e988658ac9d23650906eab23e4284ed394374728ed1852d6988354e51933b5095dc3b46e884931324109274c91bac285a8ed0f90b92f53108f3146e884992b68ca86498a3a5613ac72c196648849d2354604d91ba13a13aac8ceb0272b461ba1fb1a5915ac5c4c29611955b57b0ac98168d7330d35))) (br 93 (br 106 (pk 7 11 0x4943b474aa21caa483a4beaa24d47e9322b21d2b49492f2a684849a83049b544ed1ba8e8468fd17d0fb3f47696d2ea475511350369daa88a8a3a1354e4fd264272b29251854d4ac96d23aaf9722f63f43a5510769362e607ea4aee58c5653757c3ec76876ac60ae3f54f534cd) (pk 8 16 0x13721a29a1321bc64c8713e9c847a920cb4945ed4916d4e5610929a20ae6e8c990e9b9d627e5845e43044eac2a8862a920b523c8699610e242869ba8e93113f26a26a9889aa7218f21c4d5a754416749551072ac69c9a25c8394baa925cc5cc74ac22929b8b091d0ba902a89312e4cd10d0871dc4d4b90fd0bbabe10a7e8b523a454eb344444e50b51a22d6af8b693511d57ca69da6e9621513442b4cd0438b10ed32ceb1ca3348f08891526a2ce928408c51b25a5631255eceb11d14f45463d51335610e91da23a688cd2620d14548eaa219a7287285aa2a2c65ad514d4b93e44d41da40a4a1362be758dd47424a2b99a0993b4264e90873350d0991253f45948691514f2a29287ea6a74857ccd1a726a7e84b93e24a3b9d65c89a94f19a1a26e8a782b99a7689293509958cbd95f16321ceb4dcc9)) (br 223 (br 73 (pk 8 13 0xac68d5f0b48fd354534e51653740acd92ce172b5a9e2a24d4a681b9ca1ca7e83a4dd324172d39f2b18568528962be5a8a30fd132146a68b58b196a3955f354364729726183542b2d657c03b28c4c4cd14d1323cc7f64cb58b696b68d4f0f31da204689310d51ba344b50dd3461aabd86e8fe4e8d926c23468857ca69aa3e4e50f93641f26682c9ca3647f06a9da0cd3b57b1cd6315c57c71c8497964ccd8ac935037624c086c8ed5e41dabc99d30a3359358d37) (br 63 (pk 7 15 0x4881588893621a518a796226e7c9ba0ae13516a3954f04b58cb91360b51ca5c9f26581722b82ba925349b9da668d90dd0372c626d370e913739458cd918cbd09d19a21a424dd13114d18157ccd3a4424d932432c434dd17d334425373cc11a7482c57b08d58c096588ea57c57cbd3942a24d44d50929e16b71549173564e50e51112ccb39ba4e8748cc9b21161d45f4bd2c6729721092f2c796715926a26a564e51dab989a81cd2569d634dcc3) (pk 8 15 0x2421368e90904d8e65a85499217223a4e8b3344474848849366e86a8f93643b4b986894d1b2a794617d3b42c4fd0a35344dcdd1b21fa24a42537324eb0b11aa1463554d3941ca6a8b9853d091dc8b1460ed1462b93617b0dc5187715f16963d373ac6f00d9b2212294d503b28c64c9b0d11f20e53548306c86e4d8768688e553c18a2f27cb2629abd9d6518ae2424d4a68529ca3ac7718c1094dd8f0849361727581bb1ed1815ceb0ce1350ec544d102b3ac6e9460d50a327421a68a122b86a8d390d3446726d9302fa124c5733cc1fa9282e49d0b92a4519da11252458d3926a424518e93544945acd536413a4d8a33746ccb58ce8b315a6a8b58b3af65cca30a32e4564a6815b4e2fa11a3ab421aaa491e728b287581bad2302bcb1e29ab39630ed18d395734dc29ab9828cd50d51ba4c85186c8a33554d5ec2346e8458fd3655f1dcc3))) (br 73 (br 233 (br 155 (pk 5 8 0x668c317508a95929abcb26a783e51518d2fa929750cd3f42953517964d63) (pk 8 14 0x7f2be4d41ca5eab21fa6683ccaf9a23751d07687f4243cc6a8dd4742fa1b99331e6682391d3649b17521a98810e668928fb1b28e8409891b218926c9a90e8493166c2e434eed9712d22e26c936c98af81bb1203721c6cae2d1b8e2d21ca22aafab22dab08cc8c4ab22be3f5250ed332bca960a5abe625094e4435310dd1b21ca3f4d52c29aaee1a935e2b2d3b1a26acc8beb122ca34eb88d3aa234a5d56116d1fa6257768c31eee8bc96913578db90c793a1a23357d1caa68628acaf20a57356d15115929abcafad38b29891a75b45f5355dd9353c172728494669d2648eb8e516133434466972768669611727c81b8b90435344d4365a757c2122e5a71a753469d5f1dcd50d5015c3b63c4543457d29ad3aa21721aa72ada2720d5544544b969d5f25d6307f2c209c8fe7291e2d211e7290e0b93645a87f11e3b81d8d125c584a78478b6a724d45b5c757c6245953901f4d57768cc3)) (br 155 (pk 5 9 0xc64d4c08a8ae25e422c1fabca9ec985c8dd0ed2c625cc35ec53cbdb460730dd9b) (br 97 (pk 7 13 0x16106c8e63a5810ed3447e83b50923c59cd78a49aa7283987693a23c09669c8f3956301daee59c5243953511d2924d4d56bcc7ad62f213abd96b09d5dc3346e8e9135365611cad183a47312529a4d4768d10d53956303b6ec0e66c8a69da3443247f1cad192e13a1fa668479d22c26e81fc9d39487) (br 75 (pk 7 9 0x26236acd83b4370b9395bb09a86e6ed9307f05c8d54d50968c4c41c47e9a24381d8e79ca21a354435610d95dda30e91b21aa7294d14d0b9212b6b4ec9a9e1352be6a85e8f936407e57cd539423a11a5c9da1aa2e4e534563) (pk 8 16 0x4315f47410d091491362727e840a6a5a8bb8a8a9e534a305c946688525b508157c5254d3342be5a8c91b52a2534cd3a44743e4cd17129aa79ba1ba988af93f1fa29a3f4c911d3e4d90a89351f233563088aa25249a93153c06e5b56357ca69ca31a6043f57732259c20477d775ec5259313f38e272bbb4626a544d1a9e172989e61da1f64d5092620cd66d6b16b68c4e43b56d2be1ca3653507e9da3743e4d9474336b094b06aadaa499a1ca98aee10d5b4b88c0ac234a5b4334fd5dc1fa668ca84eb1a5e50d0daa12bead61b21ca98879a122da3f45b50d2fa66b26a786e83751d3046d4424dd0a6b6a302a49513b46899a13a1f65e8d53640d26ca624d84e8669921d26e8344cd3e413a6e8d1161334ed0cd3956311c2e44947e95f07f16b57c534fd2a24c4ed334172608cd11d2a2799a226a3f4888b693543457ca8935222b09ba19a1f25c90d39487))))) (pk 8 13 0x1f61586f06e8e50bd18d930669da3957728c16a318e513926a10e8e886a622bebb9da11d3b418c68d5f2e412d514fc09d2e4ed1cae1818c5723ccb04c48709d544a699a0bd3341f64e8bb99a649d21513b45293f0c93f4dd0fd3649b1351313b46485a9313742d4584ed3343a426cdd53c53d373cc3429c9512b22be53432d393b42c69c9592126e863ca7b86b083f4e90fd0a32f4af9ca23a24a7e9b25c8768b9a6a1ca68d5901b53c594928e51da4d5634dc2d4668669d22a25341d44955927215158d4d69c86d5f13768ce523cc3))))) (br 155 (br 167 (br 177 (pk 8 16 0x6442a2ddafa6044d5791211e34d57f0d3af2c98929350ed1fa334634ab0633ac544c35f4504b0aea37230c75af21a718c3746c82c9ca5582c9b734e618668668fd1daa887ea8216a2bc2e4d94d4931353058b0dd1692f2558bc85443b69c9364dd317f19a04e6185e9d6092334ed01fd950c35f51503ac7f4556554431ac9951189595250358ae3a417ac09b21b23045f4c2aa26a824d5137430c1fd81395350fd07eb6abe9890d11aa36579505bf1510dd5d4bc8a09752f26a8ba98132432abc8355790ed5f5511790ed5d5410c932ab4b260cd3b45a525189584324424ed4d57f2ec5fc758758cd3b42cab4a4a24a1aac2892b1222ab2aa22ea625611951655e4c486a8d919a192c4aeaa0b560e9354334f907ebfe768584b519217a6c8b2951282728848a096a7692e1413e4434dd2bd83) (br 180 (pk 8 13 0xe530c304f30c342c7bc728eb1f22425e890ab219a0c6728139d6a68a6b12d5822c619ca3a4354f319529a3cdc30d942c09c364628d642c4983a467654438648d5535ab63c0b2a88fd02b8f33f4c487e915545bf1bf2a22a23f4e9207364931512123e50b1512be22a434484fd10d535bf216e18338d907e97a534af9ca06309ceb6ad8b0668b292557c3559517a748af83597a7287e9d6bb84247e9513a42f4345511951727e87ea9a728648bd3ac624504929fa24aa88671751255447f3cd93) (pk 8 17 0x648dd135394654c499118d216b88c68749fabe8dbb0a1fa3b2e18569d61fa858648dd1d6d5875b120d94d46ac2f4889ca3cd656043f4dd9895f4bc8e18c121605d6e4ac9890670277bd9534ed5aea0fe70c4d50b5c58b0ca9fa2fa748c50d90f33a462b863163a462b561656ac74ac2356bc8c58e91b20bb314749bab8b1e0d97fcb09712ea1613a41b4ed25c578b08294970d979c57aca5d5ab60c1e67597964d511710eb2e2b28374619d632a0beb28bcac276aea10d3243a4fd60521))) (br 177 (br 172 (pk 7 11 0x3353d1a517f5a5250c305ea125a5255442f46698a16a1762be619b2325353a44343653d26a6e83193518a26a2d4dd19a3444949a9f209d17a3352504c8ae305353241511fcb7a4a31657d3d04688f62c6ed774d4c33ac3144f49281666ca4aaf93504786e6297a2de316364c6aa217215e5a8a0b1a9a9aa15f18a558a8b0225c4f49a81babe25ca515f12526adf96f23c4d4d530ce5) (br 160 (pk 7 12 0xd3b7a2947c87e97a2a24e44d5751363b4dd05697a6c8a89690d91793f53518b59422d753241da6885a935135544d509aaa27289297526a26a6a9b25c8be8bea6a26aba86a9753746c89a9928486c800d753246a8b99da2ca2dee78569ca32a2e292acea897b33419a3945958b5449a83caee1352d4074cd066ba6769260a11952caa886e90d6258b5bcc3) (pk 8 15 0x848728b92e2594d90e9212668d11ba2d22fa9a89a96f19a2e52517d344654928be8b94d4b28cd3a46e9aa24a08b21c21cb2971494eb1b23346e8c49354243f4d13243ac689f20c8aca18959d253446e84d45517b594c91651614943f5352e4324274d542472ccd3b457c374728c4a4ad38928cd09d3b49313509a8fe758909353b40d6139ca3121d6beb4edf8ce80eceb45430273ceb037365355bcc30b51a23643946a8f9334344eb0689720fd35423cb38dd3ad512c217b204b099a7683b4b88b8aa2d38d3b161cf69c9318b0e55f4b487fc605cf62d516fc57d6f30d3d))) (br 172 (pk 8 15 0x1930c59d24250b0a69d2212728f35cc64cc4874a16bb8619090af6acbb8a6b16af86e830cdd1ca186c69690f31bac490b4f418668a9a9c8bb989079a4aaf90b5d490935171068b6ebc85a53d1794d58b075b0a624364798e51aa688748e536670cc31952f2a686c8c30c339464ceb1e6928a090b595675441aa6c93524a32a50462c66aa21aa18a5e90d0d517a9aa121a1424cc9810c53345a866aa2619d20689364f45a52557c2d4c50528d54f4335255442e5353cc5d457c11a688bd544544c34f42125e86c86285e99a7984684e8872f46699232a644c3544654314f3625250991c32f4274212ce98a3025e9921d2146619ba9a9d63225ccd193d0019ba5f4ce831a7a17a35461a4aa885dc04e758af2f4588bf9869290d3141b93146e97a24a16a2bec6a126a8558a5084bf6478468ab354654a330d353956f) (br 166 (pk 6 11 0x6d41052a82618615512d2df8c29932ea326b4b2a2ec68c5e4bab5618d73c2f2a8b56356b4b16af81bcdd1b2494668d109c9ba768c90992ed7b1151b234418d2518b30d81) (br 187 (pk 4 7 0x494c49350cd0349a93b466aca4d549) (br 132 (pk 7 12 0x1715bcbd031b2a176af96706d132749aa10e0ad5bd710ad57c5e99215e57c318b79e617a74856b121d6b8a4a07115ab785e86295aaf8af856ade15a0c65e9d26c8b79aa18a60c6a8c318b1b219165432a5eb16618309aab79ca9a8758bb1aa1d6728cd0bb324176bd830ce51aab7a6a768b786c8654c317b3546b4d95bd352c2a080e53555f4d549) (pk 8 13 0x1652e25a40266888a9863b56f0ba9864e59518116f30222d350993641323f4bd16f17a7c88a9920cd3e45ea7a6883456f2ce11e17a668b7ace798c949462c0de5e5ab09768c73c4849eb56c5abe31618562dbf176b3818a928b3a7a6882a9ba1023e4cd066aca5d42e53508115a6253d62d6f3b41fc4f44f5bf62c3663f9a357cbd8bc88f0c53a4374990e913226a64b022fa654c7af60fe19a4789e93528c374990284e92f43749909c324508649d20564786e93243b16b7986a88b28618ed89e986c586158b6fc5dace18f0c914ac4852ae29a8164dd19a395850cd15e3241e4fd5d409ce78990009ba748569fa372baaca1d23446689284699a798f91753165ecc36556f2c2a08ca9691cf17927ad58e787283fa7a325ab62cb498157c132b2995242604ba9695fd49))))))) (br 75 (br 179 (br 133 (pk 6 9 0x3f4868a8a4a2fa1869e8b0a9a0b530d0d05aa8214a908584a35444253f3b4cb1512b21513b45356353c584c30a8a9e495093541fa1aa9297221a21aa69863e4d9) (br 193 (pk 8 16 0x6c164ed24a1da8480da3a1a249417a0d8f347423a1b9dab082bc3735439e8e85c9b71ca84811ca30633aced62c2a21b81b9da06e1d6928ed2d28e9314f40dc06d8b01b9d68e9315342f6b083ac375454101b0ed1691da6a8d94741da84b165353f0758d62c27c85c8cb3b42e4c90b931a212b68a8af6314d558c6347e89888a925424e908715f354e50e51726c8214630fd2f40bcb10a8ac2649d64588483acd91ca23a7688e9aaa888ea9a7d83b59909d1da30a6482bb86c585791523a282474634ed424d51151091d6634ed5845342d4ed04695e314e505723a2e4d91251153244948a94d18ceb58d4f) (pk 8 14 0x1325e81d8868b9364534e528c598544990ed21a6482d5db1d62a27290e6585a8659d60a2436b194d3945181c4658a89da4e86591e2198613234e528b918653428c5c9a218627e5e94d0fe109355510af314e50f91866c8a69390a51093544f49297217261aa2748fb9e63622723958d0ed4fd5f01fc79a82186a68b0aa2141534585516dd7b16d63c15c5349c98a076bd82b84243b3555164c564a68edaa2cdbce4985449c875a3a1615447e9722722c4544ed3e4d114d08729aa883ad512e6af8468a508121cf932c6c8928409da1633ad1d0ed042aa27e972434c9063071163326ca83196369cbdaa229e2bcc514f3f45ec565770e52d20fd15d5153d5f08515e4754d354bb))) (br 187 (br 133 (pk 4 5 0x3a44850d27e1927e857cd50a553c5845b5494fced) (br 193 (pk 6 11 0x6c06cd501b0d13ac694e562c0dc06d8b59466406c8eb16b485b4d52d2a483ad8b0373169a87dcd5346a492557c4745e4d558c35626a594b6972292594b69793554b1316054f05cac64244248ea9253d61) (pk 8 17 0x6aad2a78c78ceb6e1820766a8d11b221a4c4848c30fd2e4e56ec06e8482e43b3959b52c3645e4acafe1dab08a0af61a752d5f58c1ca498d39a32721d2126728fb56457c424ed5853f09b1595b47ea822621727589c83c9d6658928fd1da688498f93643f44955f394424628d398b57c7e9aaa586c8e50c33ac3163f82e47f0fd355935a41fc3247e9d21f26c85e95f394364eb52d4f74c5cc1ad4b16953ca48a493f584244618359253a42f4e51613b453ceb3145647587488a9ca3ad690c308a9ca31a748ed53c4957903b59424c8eb16a58b48b4a3a23aaca7e23a3649f9810d55a472a9212630c30ce51091723aced4e55f141292bd88e95f14101a9d2172728d11d6b48b49aaa79fad580dc8686c909354354e50b93b56307686e9c85c8e91ca3b53f0811aaa485a44d57b356a48748e50b92c276a7eaf8728eb0d916564d210beabe2bed58f388764d6953cbb))) (br 117 (pk 8 12 0xb8b160c6c985c87e9461ac15cd952c0b22b84b0c61da4746293d30d630c5aa253462d3d1391df5442e4d91923585fc315611252e4c31512be3141326897223c324871ad630a6951344584b1986a7b5609d1726887999606b15cc9213212b888e8ed0c962c748c55842c224aa89a21961255c4b09922ba9e04c97223cd10853641326890e0b9264658b0892972648aeb1b060c515c53d250c54740c6688c50851b332c993b45f4a514f2c41da0b27e8e92e4c916321cbb) (br 121 (pk 5 10 0x2da258d162d4b2e61a21924dabe0d59266a8cb09b345590d51513440d506d4b04db669fb068e931) (br 114 (pk 7 11 0x2a26a86a8cb176af85aac643414b2a5410ed1735053506cb16a88b184e96308f5b5511751515b54153c0aa6a8b683fa4a3ecbd564b905718a0635b418d51031926af9aa0d52da3142e46aabe49848818cd9196b197318ac197a8484994f065972b180dd635cd3114b2f61d21666a86a8e2af80fc389aab184e48f01b424b68711962daa7857d395cc24a0512c47523c0eabe8b932d631fcc3) (pk 8 14 0x5243f4314a35445d4a494d48454427a5044d5392d5632e44fca594f0a096ab181456d2c6a885aabe15f5452142415caf97305caa24f56327e18a5447eb562c22c2a59730434fc2d56360d1d10915f53c2d56314907753c8485aac64998613f4242744d8b91fc5e4988848b95049e94b0874fcb514f28c5ccb194b17953d2109096a52c57cb1aa26199627230c2a42daa8a9e5188e9fa186909a205c96a7680690d09ea1621cb51222169094a2165e88485aa16544c3014ab89fa4854f115564544c32626489e892a2a07ea892113f2725455915f14158c57c92a7e52ca89214245042754b0915442f2a894d4854f10b30cd53a4434a88aca7a24a2969a94117954509125085a124d8ca93d24a5c97a1aa2a22e52514d4541fd3d14b01bac6a693d4347e9861fa53c9f9f63e4d9)))))) (br 187 (br 183 (pk 8 16 0x11a5b419cc487dadab08435610cd9cab6ad23f41e473dd31d60bd5d5311a52fac489a8d5067365791755856316535668c3346ad890eb5b5610d198b57c3ad891095b462cb686c96d5e4365a34555909b1da18b68c62d612d2b68bc9faa0a7e31201b4c4484d10cd32ced19d3c614169c285891fa4d5d316966c63c4d59b5e44843f54126ac59d610d26a3f5410373b40dd0937406cc485ea6a3f42f5251a226a8481592526a4c4ed3945c4b294126202626a1ca6243acfd50476ba618950457dc760cbd99b6444c43f43f4c69caa0875a1240e35ae3b06026bd83b5f766d6d1f70ed6ac3a4768eb6dd791dc1daea9090e39da4256d06b344bc8234b4a124747e8729a2378ce30a69c5b57b1412f2d587e8ed0fd2be728334fd0133ac504e521d8b30d4b) (br 159 (pk 8 14 0x7e96d31236a36ac19ab57c1fa748d91da6642d2af9aab283ad630498fe0cec58d3857a1a62d835b54116d0659da3f5990ed62c3f423509355391b52be1ba394ab0e52e40ee62840abe08157cbb3542d2688c69ba1aa728e91768682f28aabe6c88683f95657d8917922a315ab56423aaf87995619a03719c3ec59976b688e98a6aa920ed37486884a2a19a36476a4a1a20ae49476a121da1b2929d6334c50758ed4942ed156243cc334ed13924a759695b56105c9613b42ca584ed5250b) (br 165 (pk 8 13 0x1ca5a4b18b1855ad2c485c8a300f8ee72a6a1b233421ce557ce789a95e19608d53c768b2a126e8eb09d0ab282424dd0b93ac3e4d915f3b4771fc4c4908868fd5044c4ed2120fd504849251da668ce1fa0b933458c849ba3ac7f0ed16d42453ccd19de700f926152798518f33f41b21da729262f261abe1d21727c8ed05c9d20ea769861ba798fe03e5780dc434dd57c72868853c9d3742e4e53f4870b28d11ba354799fa00d9ba61abe0ed30c4343f4c33747f19dab06f0cb3947587283e156344434559ba3cc7595e06b4348e8b29da1da378eb0424a79aa2ace51ba3acaf1dc424768869a22c65e4d5079302189244c0b1a1ba3cc5e4d53f415cbc9461d362ceb53c3ac394748fd3546f19d83) (pk 8 17 0x2be2ca5a87285285597a6e83b8af9766ac859aa848b29a217663485ad60dd5b42f4c6a6a1ba4d4b6ac23f426cb687590d2dab0ad230624ab08768b0b06b383a4c31ab3942ea439dac48354b51da3745e4eb03bac23542f4b93641dce54d42ac5e9732ce15610e4e49d2ce6e8729a23641dcc910d3341fceb0d13b4334d53f5635041bac68c79b23f4584eb05710e3a6c99762c264d830c51fad587e8d5ac21ab15f594ed1fa6a830c5e9f66c85c8b6ac27587486ca1a2ea768fd6052105e9951aa7e9890571f2858121664b0abe5d90b6cc0b91fcca9fa6243f50b62c3943442f4e55f424c3956d0933f4d50571aa62415692ada6cd9907f312c5b261921313f43f51523ac590b05e8c93a41fcaf9ca8689291d58411a3b8ca98a2827e90b355ab5a54f0b5aea5943446ca3a19a29eba91d3545842be769aa34413a6a9ca08d354dd093356619310673ad3902cd5f1835b4d50c91aa3651d5a549)))) (br 183 (br 159 (pk 7 10 0x22c22d5901b0bd394af08ec06cd97330632a16d3ec5b541564434395154243b4aca3ac587d93d0c947418d591a91090ad69d6d302654e7b062e266cc18a090ec59d60eb3148587e8768fd5d4394395090373ac7eadaa083b90b56563) (br 160 (pk 8 14 0x848595095ec425590ed42c394c49931e64256d1fa15e5d471d090370372cabd99b0bd08732421cf32bc3f4990dd0dd5b43cc3f59566d753ac3ac66cc9a4a10664d6d06eb26b2ab2165212db9860d9654365a507290e75843aea0ad1a230ce50ab1866e8d51da3256d0670dd36421ceb59430c15c618c93acfd62d510e51a51ca35a3b55106c9867ea4a0eb3643ac6cae218b5c4fd4f442c32a549791d2694c49fabe86486e81b9923646a8cd3f44943f4ed42d7507f01f3740eced1aa0ed2ecb506e9867e8d098b2ea3e43f4c917a30ceb5b563) (br 158 (pk 6 11 0xa50dd2f4294f31ca23a6a872871cd11d27988e9aa9285c87999a21c284fd2f61fab18dc9611e6374eb3b4474759f61891a56558b2f66187585e97117b3cd250728599aaa89f61d60eab4ac597b5459518b58d59) (pk 8 16 0x43a121da3751d0dd0e54249895e18a0a534423a7d9252121ccc915c11cf31091da06e8e8e29c76546952521ceb1950f35e43a4758d94241d6318799467680d8af0633ac8b0769093acfb64c1ca6e8849e61ba13260cb88dc8848048dd655891954c4ed15c1320d9090ca836769250ba9924590e16d4944c85d5893b46484c8ed24a439e675b364060dd7e47c862828b06115594993245e8848564c9494b28fc9da799d6bd8b6864a2a18a5946c8799d6156354dd19212115c6ab2a8e88a8eb04e9aa3ac3ad1d3cc2f4e542413a75864a3a394fb1091b94c4424988474f90eb62498b2a0c92122e5893cc573b41953ad150eb1fa8e89883acdd19aca9da43b160849d68a8424bc9953ad1d06a8c9344fd06ca121b2728644c93ad2516d075b2a8e8c4a4a76ac60765b4c786c8ed0bd3941696fe036543a57118f01db1eca90ec58484770670776fcc5b2a2b26e5a75ecc3)))) (br 133 (pk 8 14 0x2c28696924a1634354106c99a30c648bd0bd354594214c92827eaa20a52a40dcd50a5282494cd0cd56424a6696953c30ca09514c54d163092ac65e8a516a14116ab19961512c6668b530c544b48b53553d0d91750e9186a6a6256414a7e8b52eaa08748d10fd30c5a8d54f41d2a6a420e94c4344cd07f0e93345185293a61861ac21d26aaa2424dd0669ba344295253e41953545d433563585212620ad62c28c5498606e30ccd06aaca5b5091252e42e4335654c55105aaea3f45d4424b95454101fd511fa2da5aac69e832290ac62c6545311752a2152b19862a2584cd534ed0dd0e91b2a08889da282364b90dd4253f) (br 193 (br 159 (pk 6 11 0x770dd1da0b57dc6c8dd1da8e81cd5128284b662a22d2a083b55147445415d3928284b163ee424a084c864b162724f55f2e4eb14d0e51ba16a768d55b4334fd05731563) (br 167 (pk 7 11 0x6143546e8d947415d5f3161251fa758888f93946e8ad262578cc8d50e50dd664af64c3cc7c8c91150c93f58b0eb584204d511d0dd0f9394748929b25583cc452e40ae488a31fa364d511523a3b56119dcf0fd0d99f27282b9d673c3743f4ed08f3ac3f4d919d63) (pk 8 15 0x15e3ac8ead22121b28e86e8d90409e675864ac64c59908a9f25942bcc903386e8e83751d5ac10e7591d3ec474344f30eb1b264a12c583787984397a0c52bcc93ac4f4e906f2d6192849ba24a4f4d95844743cc22c7990e1dcb90b91d6335613b40af205091f72f23f4688dd1da8e815c6dd6531a5a476a1239e8eb1619520476ac611d1dc19d632b4474d9355510b090e24a798c91250872f4648bd879ad2b699a2c23746a8d92f208b3ac6cad28e9310eb1b216119275a4ab187e8b09d608758ccd3b54d05b4a93942a43556d4242a4d9087057324768d53f459415e54ada3f53916308d17d2c275931212bd8338d5316b68648d91aa7ead22c61ba3b475b3215e0ae1ca7589e9b23f5cf1096dd8b54541))) (br 223 (br 59 (pk 7 12 0x70d4d6cc544a689366cb982f82ace52bc0376dd511392a2a685447f10d3746a95e61830cb91e675af617b23c5c8259561123986e8a69b73946b0728fe498394ab0b12e4f9055aa20feac8b6a82534c90bf86e01f2e461af61092ec673542ac2c40dc6b30c2d43f4c337430ceb2bd63) (br 51 (pk 8 15 0x3e4dd1b223a1b2a79aa06e146a78a88dd3aced0591723e46a8d958c23c928ed0a33540b4849b229a4f45353905c8b2a89ca1395ec355512c66e98629e23a7c87c91d17b0d930d633742829881b4c356462d4f394ab1410a53446a9090d570c425b715f4e44258d151604b48c58dd09d354c086aad2d98c0ae6798909411634e44e4b914d4344e4a08669727c8728b4a9e08d3f45ec60aa2b19aa1ba1bab1831a9e5597610d5345642fabda9a9c8c882c9562e5510a79ca06e36e728929d65e8164613e4848a09513b42d2c69512126199a1f2057534ed14d2a2618545412c61512f54f0e930cab141434dd07497206e8682f54f2c6558669f218b5340dc9caca494c33647f) (pk 8 14 0x7c8579aa16a0fe9c875875a72af8af8f35a53d0991ba23a132424214e92e4c91b921238613adbb167682ca689b36dc579e60735ac5941ca3f9f639e192579a2c595603e06b4248eb162123742048e9e6579aaa8813d5ed8b0bdb16b6876a1215e15e3cd8b3ad51055ab24241acf35a5410af1da4545ed3906c93a3a4344f30eb3b4334d55442bc3651d1d6b4a9a0db95636eca8dcb1a2be0d6e1b0ac58c287e96d485810a686a94d6dd8b5a54f02c9561b24c8544c53a41325c8929b929a7499206e316615511fa212e784695e6a82646a9a55441fd4107f1d63354d3b563))) (br 93 (pk 8 14 0x5449289fa3a4c82b9622fa438669d208d3341dcc53942acd90b6a8223aa79ba2c224a3156326214f58d4d1614f45b47e866a9aa083395f29a9c8c496d26219a848e9819dcf3ac63ca6ac65ac2e57b5855103f8cd23a438a6ac617258cbf9d69f9da2ca5049286ea1224a374af151334204ba9632d28e83f8a89fa1fa76853cfd3a4b914d1d28683f8770e92e4bd95f15e4986c83b9d2558484a89695841253f4e92e41fc374fd43442475a7e4399227e212081564849ca5785b4e51912f2614a691d19331e57aa229a504fd0af315631690a6aea5a4c51651b2504365693f4234578234672640d6d383b95a364ab544534614bcaa25ad5f53cd5) (br 73 (pk 8 14 0xb483b8629ca334544d969cc79af074c2e19a314e51b2c9810ec99ca3ccaf02ba9e64c9c8469b93ae64c1590dc84b1653c45563186d3aa2db82f884a720cd1ca3647f58c5b424ad3aa2a787c8f32bdcf072b36057394504a69dac583f87298ab18849b29f8ec8af1094e42d4848c69da9fabe27e13f2bc394b8aa25b59b31e2721aa3cd5129ac987295f29a3cd7b05356d18f0dd654dc8ed1e6a8b26a78a68ed0ed8ed63d510f914d3b57b58c2e46e8c69ca11d66d6119327eb695f21de7) (pk 8 16 0xc51620a9161544ed2746d49887697a2fa528ad33410c5e9b21b2102438d61ba11d37499026591544a68a8a9e3940ea2b99a768768c59b25e8076a781da8223a849253ac7c80943b29a4fced3240ce6e8d91bca3063c64876a9ab18a0a7eb681724c82590e2c22b5633b40aeb09922f411c6f544af99610e5982c6728729722c6544cd50426458c455513a4334d90454dd2daa896915158ce553c5cc3356316329e748d9494ab15f06b544a798f15f38627ad29913722beb28625514e41faa8aeae78a88a79fa6b40ce3f4dcaa2d3b6e29a1ca14a0f27e87ec9d172dbb1623d512d2d98ccae611a3b4544164fd3746c80ac7287ea1a2186e82e4fd3946b02183c95a32ce51d25590e0961ca868729721ca47812ce52ac7758cc3))))))))))))

set_option maxHeartbeats 0 in
private theorem part5 : ClosedState 279 (0x22000300280000000000000000000000000000, 0x800140400008010080000000000000000000000000) :=
  br 163 (br 151 (pk 7 12 0x13659c9ba2a0be7288a9922c232456468a6e6e84198232a26e8a98a16d5ec3155914152c5049e9722824f4f10d5b5e2d252d7f2ceb084f41fd155ed3730c17a9e864a2a0c34dc4f4b93945342da5656126e8a98a5b85b49b0909fabc8a693d22a5085a8b09da6285e9150c5545370c511518ab28418a08ed26c45583544525576bc5345a8c3169504768278629a22427685ecfd5048359cc7) (br 159 (pk 7 11 0x10d18a0f66084347b2a2888c48caaf25a4274a5a525446e9fa21a3746c894b225655709e94159c33860864a2218a7eafe04ab064f49b3cc314798ae578654c1a5253426cb110d2c22baa6ab22d25456703c9fa648a89b24f4b7) (br 79 (pk 6 10 0x8529a504a5835842942908ed22a1112e46085650d1614f4b7364434dd02f99304db2eabb3e27a0fd265211930398be5b81852127a4449b5742eac082ca42a8826d950b92c5576bcc7) (br 87 (pk 8 16 0x14b0d14f4504284628408a51ba538df8bd96767d5d0bd18ebca4218e9e9fa2424f411aae90627a5398210d374454d11722526085c929324d782788335e26cc74446bca589b861b5edd8ce0ad5d4628bb9fa32a1a231d4d0fd505670949fa18233962222acb2621a09b3446e8b91153251109498a6080ac5752924262809d290ae8a69099202b2c49e96730cfd0aea9a1953240822c4c9121584b4a522ba6554d27a7ea6ebf8908c1041962172285211ba454c90539625640f253a9a524162a69af292ae8c395d454a58b3959544c503eace1726bc5f31cf308a9921726388a80bcc75744355116922a1fa908909153257f26cb7) (pk 8 15 0x4345b4bd06b296296c398a25260c4a54b02a8a627521121374fd0b1444252629822521ca534a90fb152608c517503596229c33a521caa593d3f4c30171952da5244dd15195534252ab84bad20668aab22ba2b2b4817b5673d831cf15d276c3a4262805ca68628a14352110d4f4d92dc2525882755d5640a67eace053654aea420e65b4aca9618a2b4484a59fa5e8909722d2302ae886a9621a4a511067cb12ce4f5690952ce4f55d0e78a619d4b3f4c30b11fa2b45c853432addab28a82745ed4d5655d3143f48a9922f46c8326b484aaba5d54d59c1b26195d4f44345c8a10ca94e0eeae98a0aa64a425b8fe3563446c8caaae1521e66c814d690ba8f690873c7b544a583594b3ccc50a58f6364b91fc2ce52d5114b5041ba5386714b2b54d0a88f68885d47f296bf95730d8f))))) (br 159 (br 91 (br 100 (pk 6 8 0x1511b217e9482f8a88c125417cb684e972978a88731161362b97e928c196718b4bcb507714129a978a08b52c4184275250e618a4a48b07309d26c572fcfd) (pk 8 16 0x434811614948c9490a7574575892ca2baa684654d18b5458305294e0eeb290d09c94e5854d16529a4aace2da0f25450d17953413a2cea8a9aaeab21695d44a5391371692b294a9a16a86815d8301716a539365881a8771622f424a8690221a4a44a47715120491119027891575290488ae8d2948bd3f42c4575294342747c9294948b03b21a0e79222144e88e0dc7302c88e379360fd24a4e8a515d1fa1024287c929274a71732c60e60294949d60c9b03713a318ae1390fd2443f49d29c29c948f94942742749916749463033252252928aea1a21a19429d293f41228c88d2748b1fcbf0c5a4a978c59370b913a35660c3141fd6726e4589b2fc6642642fcbd5852f4941e4538bf1675842fcaca6ea68535250a52d45653714d0b5625610bd2e53d11108897ea88bd1572ce6254d03caa2ac86545117a5353d434d9)) (br 93 (pk 7 13 0x994345353d0674944948697310d59c29a4a99527659cacaaea88534a54640031825fada15d2fd1907b5443c4284c13b4c91112322aea8840ace2ae5448c88c9829b856551434dd1511654e43c4b0a9a0ee05e1fc1e4a71ecab82352929a6092a0d62fe3ec5385393260ab21e71fc4d82146f1dc26c6481bd2505724a4d932006608ad55cbf3144946ad7f12518ab38a093d58c31472860d6d4949e9720a698a9293d3c52f) (br 83 (pk 8 17 0x15a429191fa0c1564c50c10dd1fa5e8c522c2f40d6929a2374629362ce2725685fc0b2b6a96928b6a1a4d85a952464265510b914b172a8919364434dd0239a21ba548e7a326084a5a70990ed3c43b529172608534f123256858a1a14d59c4a4bb8a6adaa5a4a6285745754d2e2a5967139374fd14c26c4955123211a2a48cace5e4136b68a90b3a4aa8a1a1fa2ba9295129a05e495831610b4a1aa681b42f255671392c2524b289c97a5c45fc4956517f5a4614b295d58d2915d1895b54d52c264305832c62c2b390d564c50791324ec544bd05e9e2a6892a7a0bd49488a1a6c8f62ca17a3446c9292a2868868d94945a4ca9191692a2868bf9952da5cd2516d5341fa869ba2922a2929190bf534d95d42762397319566c5849c85c4c5272b28b2995545b359c304788bca522c25743ecc12226e90d56557) (br 95 (pk 8 13 0x3b46c87e8ed19b0a8a82c5ace1b23142649b58d2f01ad25282b98325255dcf318b0d15b49d868ab207f565772e621a3656307f0b8adaae83fab20c91ac1fc6c44ca524e4c5125584435595dc06c41ae6798c589eac697b560de1251acaf00dc854943f46f06f1724c9360ae15d3f50d06b0e516d4944950d26cd105c90d26cd919c2a2438398c93f4344a918a2bc3243445a86f1326285a9510baaa26e8408b129a5445a5593150d0b524a2f2a88509925c936798a89670929365ca5e1fa1da4952921a2da2eaa895969c5052f22d83) (pk 7 14 0x59cac94b0a934437eb398a18a2522fb0619c22cb686096d56429a628d10ce2320f1534c55649eb5615a17a036a5a4a4e42ba0d9fa31206b62d251920a692a929390f62b4c50933749b0a91ba3245f60d7f0831362f42a2929921926283249d1ba13a62ac22ce3f418926cb39a219214aa698a9293d3c42da2f8a90bd1675447e99224a629729781e45f0791624d8a10bd37424c4198a304f3))))) (br 151 (br 165 (br 203 (pk 4 5 0x1263c4565a714918b594315592641fcbd) (br 193 (pk 7 13 0x24ac58928e3ada3589281ad25314608629ba238928bf93a3946e8b099211a544594e52e45f11524a5943c54d1a331439415cc561c8f01f076b162d43451524a5e462ac21fa1b29297223c18a358409362fe478729725797e18a1262388a8a89da0b93b4c51dc2f211c2d4a10993149b2fc30e49817a9a34e61d1523cc7) (pk 8 14 0x2d49284da9a454508dd15111514d3941acb6a4a499a21a258c47074df74943ee49b0e2c60c6535870568c50c530e35a9adf9a24784c83149d1e2a683c5251fc0a65a54d2da35afe10e31e5fc314f10e52e4b091e1596e462d650af04e9262f87f1872fa0d6789eb0fe478564f11dd4d03fa9a08abee1fc8f16d1dd592ae58da70f10fe5eb7e61823837efbaf61e65343155917b332b88c5ad2cf8928a6af6ab8a681860f26d870c526ab191e1bf0ac29aac8fbada6457b1bf26a535631dc5b43156314d3ce18ad3862ac6478fe638d38c52f25fc5a58f0fd1323b58b03b1a726d630a88e6618d38c52f25fc5e58f0a0b4e5344d55908f594b4b16358594b48bc8ed0fd1613b5a71fd8b09b0ed69d6374cbf))) (br 171 (br 203 (pk 7 12 0x19217a19c3748726c2f44d4c91373745f03385e13a439f60a94dc21c4d4bb04bb7a1264d4b95ec5f02d1e25f4654ed062aca18aac8ed4dc8a8314434e4a4862a6a479862e22d25945c535186ca831971564264fd0648fd5c5991350b9264b88c30993057d1372f4b7) (br 93 (pk 7 12 0x648ed1ba394274638c345437e768bd0c52f618ec9aca5645ed714942e26545a59333e9282f5515653709b9ca03b17cc316522a2f5790c51612ceb2862ada768654993ed3917b2c60d63ec5f0c90ed3147d97e9a821cb8a6aa48bc86486c8dd32a6055112530459ce51815ed3705f12559cf109913624a1bcbf31d4d) (pk 8 13 0x9293502d0b526c9293523c23c4d5b31356ed8f2ce2da13a665bb35e272b3af61b24d4b919318124a24a7eaf259d370728c10b2932a8959099494a4935039af6a691e26a68c8b30c19c2384dc9c94926a1823954d23c26a302564a493213aa691e1492643c54d17dbf5ec444305390c15349a84d53717d630ad1fa1615449c9490b90634dd3509930c6cb2a18a3046c8a8a2a1e7315251fab8830c9d092ab265537534b70dd1fa4949a84e4ed2924d42a27e8595514948a9492641893157b0c52dd4d23c19c26a398b29632641e54d23cd7936272454565251253b40ea5ca6a0ed16407d6326dd331c93))) (br 177 (br 166 (pk 7 11 0x4a91559c0eec398a186314689595f4344a085b80cc8b2fc4d9b21950d9395411a212661b120b730d5962c3b42fc1fd670c2a72629350c50ed1163fb16132564b4ac26182345f82195e26d7d159584d123c3442a47e8c526a61815a6198a5d9e226a08e1365fb162ea504a106fca93b460862ca91366891e1514d49c8b6858a726898a0ee13618ac191ec38fc85a4592821bb5eda708361c18a49b160ee60b7e11e2fd8359cc7) (br 172 (pk 5 7 0x1411413742f423d51454374364b50bd1ba395411513453d0c50c323ca08b88bd5e535) (br 160 (pk 8 13 0x2ce2ceb49511e23441762085c97e6c85e8d10ad14217a4d8bf36426cb92da5a89c8b696a2da0b2a8aca0c72a459d8904798eb6aea7685d81f49b03a952569da17e1791649b083284bd03f1831ad69c5eaf26442ed6717536a62d6d03b93606e5f937594c93f41123653d0c92a22d49cada0991922a4fd312176b38b3adaba85b47d18b4dd6537430c508b291e08b2fc2fcdd03a88b23cc30ae1a22e417cb724c23c5fb06c58be83f5d35d56706eafa1262fc6e85c986c5ada7283247d07731c5d83e8d918e4d8638d90ad30c5d97205962cdd1611721b25d97e2da03f3b4c723d35) (pk 7 14 0x1650934843245da2a32a0fe31688862b62d3824c9a91e2ca4d5b163c11e9a88a8478c55941fd7d2645eb7e1711fd670508be1723149a91ec38508c52ecc309c97a30a888c904594a5f45f4bd09d325150d3b1217a5ca6abc8324fd1b9332325650c50ca98ab69654e430a594c705f30d1113917a374608e54f423c60821c8f30c164bf05f98a5da6a7682f5651653747285f4991612b45ea2a1ca14aca8609f22f4455714f4d1)))) (br 179 (br 172 (pk 7 14 0x1a2498cd8b6b2602b6e4798c736666c31d935452516907f0b73946eaa2a0888af21320fedb89cb9e1baa888a8dd13213d2a24e46b2f43444e8314d13c54d2bc374b692527a2d25454d30c1fc4c85f47f07f4dd4d05f2825e96e0da37424ac483b986a68bd31dbf061aa21e237e3754127a0c331c78a9abd8a09251f6c99761723cc3445c9ca4546e8f10fb0b91e21e2b49861865ba7a4e597) (br 166 (pk 8 13 0x1b706361c2ec455690bb3c461cc764c0c52bc5d9e23ca4542f56931d7b0d4aa25a45ed7d0bb3c4484a896931d8303595e4542741acaf11e6346442bcf15ec0febd98ea88358c722a13a90b0e186344624dba6e1a224a619e218618a4998eb482f4c5035aa25a4d102b0b488e4984c83595a23c4f57504911eb48fe61823c932dc1fcb48a89da34427a3f88f30cbf74c12eb08c706495e052b08f118ee7878878b6e31d6960d8b03f830d69272bd830d69242c3afa0648fe4e57b07f5a4c38324933265d8a896907761d8331d6d) (pk 8 16 0x49b620fe69d251a76fccb8929e61ba2c2929151e6c787692503f8d665cbd1253cd6509e9260a51fd2505b972cbae20bd1922e5250099267d8478629f65b81b97e31d8316918d2d259401cbd4944dcb0a2a0014dced0e50c6b9e0b2c396162c6e462c78b7ebd98617a17a3c53d3642fc2f4af16148473d150bf15e9e9a213a26e584c31766e8768bcaf609974c1dcdf9da4982f57b2ec3743143c53d3b58331d9505caca17a9e85e9860b92f42f51527a6885c9153242eced1250ed17ab285edbf654b884f4ed60cc7604324344f90274c94942fced1a20ea618f32e42e45483aa222f632ac599359466d710ed60cc75b43441766395a32a31cbd18b5b424a688194bd14a6ca7a17a2ca316b69927e861824cc762ced1852ca6543456d394614ba863aca0bb4dc2645498eca84eada6e860cb758541))) (pk 7 10 0x18ec598f18165c6a43446eb2eca83246c8c0976033654c0986cbae20de65d6901659765465d7113d5a5491b70caaa2c584958f2f2c09710c91a22fc5b806d9f31c1f6d5b0218f494494d10d131d955a54d1252921255e43451553561))))) (br 135 (br 91 (pk 6 11 0xb08aca6a4f4445411f70df93a5385391e30e5d45d55d0c198a728bd0c55f460d615fd4d10d1215fc435610a698a9ca7601f1729a862a9a0c530cb109a94929a6c8c956557) (br 171 (pk 7 14 0x9d5ed2522a1164553927622aa4892aa214b1e25e8889726c8869ba0b94d4c11951632da4e56717116911aa68bd52cc517f0ad14b3148f0be16d11527459d512342b447a6a2a452c1e4a5a4a09e2a44e95a6294e035ab216d1ad4b23c0f203e4ea9622a4d55929dbf1351752c42349aab20bd4d45b4a918aa5817a768dd4e56765cc30870ad1729a843a9a182588a693510d544648dd182ac85697d1e23042e53959cbb) (pk 8 14 0x433b45e961222a8829d115742c23c551068a4aaca720c195abd9112a214e1e2a8ab2090a727890d5b4494b686298647a9a13a2c25481647b05923c23d8b5454106711e0c514c14cb68a698a35847926bf847b062fe23c0ce1fc62afe0e53446291edf873c7b16d5fc5649493523d9730c49417aa88c5182b3865d8b63c2e203e3054d5b44a460b1217a565975fc5e46ed2522215e312ac860cd117ab68c15fc5a4b082baf2c78d39711a72e25356d59c7b04e551234434a90b49654949a96d29a6291e53a962962bc3746c97a34e1ca4798615e648a68b09ba0a929c39541344204d90ed2e4374c94440c391ea698a4d410c4d4a730c4d4a695e60ac6163169182bfa9a2b20f1484a69595fc575774e53b))) (br 171 (br 95 (br 93 (pk 8 13 0x1371b232452872a9a29a325110c513529a0b25448d112649fa21a53410ca88810f2648ba86f1392040fc793149906093a2724a436464a2a0b24a4629fa2a23650d26415a4683c8a88c22349906091a5a4a50a894d264d9052a6a13a9d831a9a64a4a4184a49d9022a24e49904314a7e81d8b69065688885c95a29a22a2eaa68ac93b5450d264d903f2220d6569ba07e294c129c26e3590d0fd1da35e928fb3248709d21a4a49f0990e21324087681e4c926415c8117c338324574c5264204588de418a89351515349f07eb3e2924d59907dae6ba86bcfb58ca896721cc7) (br 83 (br 69 (pk 7 13 0xc521a4e4a494d1894a4314ba8a10be9b8ac9295cc6cc3ec3ecb769d6305bae607ed9ace21a08a4a46c8bd2dc4d46e9821fa2b4608b764439eb98cab364ecd9acedf8ac9e314926ecd823a7639e39e534a493b1cc006e78bedfafe0064dd8f) (pk 8 14 0xfd10e00607e3886e9e61b24c8fd1151b21b28c879a6a10a39e798ad31418a219353f49d09d0dd2c4252274c51fa4c85c93e21cc105e90a03e408bcb1e5fd750d1ab259cbd8ac8acb66322bd862acedf8b397563d511ac18a5d40d551654888b906296e4dc5d54d1915450d00329a7d8a6ace1fa2746082041b98a5bafe0fd3cc4444d4f30c53f49d0fd1673cd5112909d2944f98217a2b218242807d59274c52ddbf1cc2342a49916e09d1d45710e1a23ec63c5710e1b83143893a2d463c371ac0b24c84697a1b24f8018be0a926458c5290a1c4570dd21c430dd1b2003214364710472dc9d14d5d437e798710c52dd511cc9b0544f343413cc50a889eb385e55118258cba96763c4dc3cc05c46ac2628b90ac9755349a89a94d4942b292aa28686fd3703f5356773c83)) (pk 8 14 0x1350b53b46e90d2d226a7e8428ce2226c8c289d815c9b3252508f4d423c4c8379e61925698a24a4d4b509b29a5242b53536418aa69fa4e80ad111fa1a2588a515a26a1a23185ed7d09d18d4d05fd25564314b14a48f0c51372f47e89c894a9a52511088a9a4e4a48205593148f26ce506f0a53443747e8b92643b44e8ae8ed2c41b47694a2765340fca53444642922798a3f49923c5949a8d91ba4f98209b5b4464c7b660c54e45354926a29a3f49aa6e1fa86b260c53f44c83159f292565cf1490ad4d5b35cc6cd6722c20c5a4be8beadac9886af62fa2fab6ae61063048882c9652641324450d2fabd80da92932b9ab21b37e45357b59d51))) (br 79 (pk 6 9 0x2e4d909b374bb14b22a5348689ab1e17f434dd29c4782d5350732c44d55913516205126d590a1136a59261da4d4a68a693926aac8b12ecc7) (br 191 (pk 8 15 0x5ecd9ace2f618a72862a9aac8b68bdab2a585348f2ce4583a81ca3154d56453567296478a58be498478bd80f91e13a58c3e4c1035a4a4798a1692ba929151ba8cab22b26543445650d4ec43407d7b535670b6849599182acaf610d5b431460ab247a965384e9910cc89d314494d952c9b0a691e36430c609261ca4548699110d1bc6496221a6543942150d535672dc34427292868982102574574a72dc1642c6728b0a2add872878a9ad18a684e94d3959b30d590932e21325c559046ab2948344c50c515d3055929d4b79c2ea9489290d5643b48aa9225224aaca7210d5645659f4ec26466c8a846986aca96cb800dbf0e51ba6253709b2c4bb) (pk 7 13 0x9a8b1aea2c6b394b14d094b9e628629fa0b53153567c52c464d9ace26a59ca5b1e09d1fa4c82658f182a6926df88c80357d0c5565391155242c4aca6a2b24d54b0d126a22aaca760b1ace9c843a6a1caa5b1ecb88a8c999512518a9c8e7a9ab38a6aea24aa594e2dc57492892ab2252a58b68fd22a9c9490fd02b2a44da9a0a22c42a595092a521d4b94d43129c94926a21a1829c9491634d59710cc7)))) (br 155 (br 191 (pk 8 16 0x15d314b39772b24ec565631391e613d4e54d1912425dc2ed9f0a74f55d0b2a921fa9eac629a39492ab2f386e9891251f6322bc8c8aba5d46ec2baea97e2dd8b0c0af6cf84f4688bdaf23ed694ed4d01fc994e42fad981e52919f5f4c487297ab4829d77312aea4a5342e6ae8c497e798928a693d04119c534af624b716917315e324688608d15a5250ffaba7282fcf337519565ab0ed27a3cc3140bf39460919136b4a4aac807f5645897608a538bf0c526d695344844955927a16e3cc3f4672fc3f48f575bf09907298a928b49e6276478ca8f352597) (br 199 (pk 6 11 0x4942fc588baaca58462cbd83cd695d57308cad20f35a58b59d4d057aea65c14c79ae630218b30c8f07b18b30c5f8bb69c4945341fae78dd29c5fb2a0af29cbb64c2fcf359d51) (br 215 (pk 5 9 0x302498a09934ec64d9f1d73161d72e2bab262822829e8a0a72cfac616e10ea085ba92bb8e988f37eb38f3) (br 87 (pk 6 12 0x74d950bd374608b913620c4585657708b58dab1391a230c6711e1262ec9c824d3d09cb5647993574326bb967023db31932f4c54e55915d524126d58c9ae619b74d675359f) (pk 8 17 0x911fa1a27987252560431561043462a4a50551564272acb6e1816ac495710c5584585b75ec1165b81bd416ac22c13cb729c5dac62ea5642dc79a92bb822cc50d398a618928d994122c6196e32a504534a0916049559314399165b8305511061ccf329c5dace15909162d512ba26a5f4d696903f574908ae84896935aa6b162baca819d2503f3055964c10479cc50c573c18a399860b2324564b498a18a7e862a7214d314a722c4d96e2ca356ae89a93d0c526c6ace78d61a249581544f30e518e2e60a094e79b165646143cd735349cb9e6dd67079a920c664cb48c48b74e5595dc3142ce3f9ca374b291508f4f40aefd8bb2ce11e59d411a74f4fd58dbf04d9160c55744d5591360fe06293a3747f136acaee59cf30ae892892837a9aae98ed599705a47f1e6df8a684e4c56fcc318e0c33149359c3b49e9151413f56323d9f))))) (br 191 (pk 8 16 0x7f27a4ec31ee1a9a15e17aac83950d1e21e262d5d0bd0f36ece184eb1612678af6316db8ca8e1a2ae784982bc8f5ec29c484435691ac13a578b718647b162ed870beb160935a50d15d10d30c2bca70729863f91e11e78ac6a685e95d0579e2a6a723be366db8928bda9ae796308f61d3b6fc17d495390f10af0c523d6305e46895e8689289723c78ad2a684782b2c99c32bd4d27aaeb0611553417ec5b6e18a30d8709c97a14e7980199b0371e2e19630495893158b0f35ed4d2bd4b) (br 199 (pk 7 15 0xb91e207b31458cbb0b1b4e618dd8568dd1a2c995e1bf2da538a89632bc9d1e209d2722f46094e798cf97e24a2c6132132549792d2ca94e12e4e4b19690f161c03cb1139195264888b1125222b095e688b092516329cc10c59636fcc197e16261c484b4b1639eb198647a9a1a730c2e4bb068b7e0f258d832bc5f89c8a6ad217ea88544e530c8f5046eca68be8186e7b16a691e07b29cf312505c9a71eca70a72ca478f365d4b) (br 95 (pk 8 13 0x141116538544a093973c3185391631d831590b15341da45a7652c6382c54127206b62c2759b5349d98617b67cd989cb9e13221a62d4d52c0b257aa218b5342c4428568a6a4aa58a5a720ae9d98a3f8c76fc2a2e78494af18c3985444e4c573c8b14131d8323c0835749d182544c182a22786fc4f0c52745c90603639b9e539e629a27aa089e8ae97d21aa69396fc534bc864a822fa1628693d0415049cb7e4586057331658c1b827b7e6182a44e8c924aa69392823982726c8e63a64e4a082749c98adf916538539b760cb7) (br 207 (pk 7 14 0x13907f0b14ed4d0fd5040f627249a8218a2824947f52cc713903d8fe64c79a9a2e2534314f352caf13d07f4ec434c597b1261622b47f5342ba4c84987f5354b0a0bee0c558d4d0548fe29624aa698a4998e2ba4f47e8ca8358aebe82fa9a0a620cc7015d416540ae234c505898a2a4d118212663a9a0b115c464d11829d91e57829a6295e79b7e2724ec3cd4b65c5049e8b903f64cbb) (pk 8 13 0x314638a0aee2ba3be3f54127215917a86a9a083534c75ec4945ed4d52c504306a8a2218a27a63a7252c564624acaf652c60cc7535cf072a7222a3954d1a5115465250d108c9a2a693b30c4ec214394b110d73d4d2a22f658cc5a966284184c94d24cc198e478a88c1886a9a2f4278f60a6162a692622c164638c917c29a6180b44987b0c622d4d3148f2dc31c2a424ca894b3148f12517b544a09060830f673c9ca9a316a894b1ba539e60f62dc7989d8b717a3cd3d02796e64c7986ea7218eb1a8232a13d282c191e10e2f42ed4164c30c104c718a18c4988b0c323cb7545af))))))))))

set_option maxHeartbeats 0 in
private theorem part6 : ClosedState 279 (0x122000300080000000000000000000000000000, 0x800040400008010080000000000000000000000000) :=
  br 99 (br 163 (pk 8 16 0xa6826420c4dae65dd7504a8b11955dd7543424286aca2ca7694d55c4343b56507692a75aa214d56420c2d4ad9676ec6ed3d21a17727c86b263cd6903f5bb29a478699e6a584c95b12165423c5eaf217ac296d1f61871e4444ac8c90952f410cb15d47da1a1326e88696d3b42e24f8908f118276a9aabb3e29a56460d670b9ace11183c106c9acecfad218367c5dd6752c3f461aa257862975076a1ab287e93d5a453476aa216905e9867e8ed6cc1895941056d2a2d185eb664d91e0ed43420c0c2d98ed29a4daae29aa8b5e41e544435690595af2a26649b0a8aca75aaec98ba82d48f1873f41dd3d5a5830732ea30cbe95910d106ab8619995a457ae62ea36e21ac9ad21da30d5159d2f0bd07f2d4628a08fb0bd30cbcaea222136be929306c28c192f0c3136a5ada1623a4c184da96ad95109b16d30d4d05ead20b55d45e94d1e6ad826d6960d3d061b0e52c595513b4ef) (br 171 (br 151 (pk 6 9 0x193062a9a434b70791656bcd182cac64d833876aa22a235eb28b5a6a535631632ce618fe1660b52e42f2b19265fba62721bab287696554405ec9a9a20c2e4b5811966b38434991355c458d4d2fcbb) (pk 8 12 0x30a29276858d8932a32a76856821982b58c8821aea7da6a26a26a5356309934c1d4ac9350a5182a6926df86254b0e91820c26284a97a0fa528b15343a4589da30e5b4b88ed14d2e2ae83c4a69d217258ad69aab61323b43b461c5c4e91da9ab2e0874d4830b5a6a17126a3a89aa5253493014c4321c1da7493613669ab64789a80385a9d23b43a4d356c2647e85a8ed1fa534e92ec5f0ad95d0cb90eb5a6a32a595510875341e217a5aa6a26a7e8a89653b456d4d3a43acad83c8c120cb10309da2d6a8886aca535216bc9f04c90633216a3ec4cac64d84c85c9513b40acfb74c57421d391632ea16a7484395a9a84c86bcfb58d4d1cf1656bc3f4569d66cd512ec4d46097513607f09b535bf58c23d5124c2d4768768be15d5349a8ed21c3323faee58c26458ced29a5449b56cbf)) (br 151 (br 165 (pk 7 12 0x1da5f8b499f15169c7f07f2a22a2665592d2df8a69712d215124cbf0c33bdab05f97a5343bc695912da0fd7dc1dd3517a3bd790ef3b59f0c6ae2356ba8bab225b45d4c30b697e5f4c89ab3b5a758c0acd5b0e3922d2a08c39691415b50d1ba544504bc96d53434a17817b0a17258c24d8702f5456d3b583) (br 168 (pk 7 11 0xc2afa624375652f227a34a6283254d0e95f43c5896140ea5c8c4a9a9a85c9af30e2726257d594ed0ef07f2cad78a683b976c38295a569cc31791ba05db0ea69fa16e9e86e98627a316a68c9b2a32ab28b299518558c24d8b0933ac2ccb960ced59c1dad78b286197adf8b18c32ec59462ced60d6b) (pk 8 14 0xa50775a40ea748a51dad282945e9fa312d2a1a0d93f45f5a54f434ab4ada16a07d2b4b386ac990795c42fd833642cebc8b3ad25e9fa1b22a459d890a95b4dd5d4365650732da5d4bc8cc9752e61b2bcb560fe036d590e1ab3a42846e8ad365710611b22faba97a3565da6a1634342d2b396b2c69e827a5a8bd58d355646ac60d750ed4e46245d4fd052b4a3bcd91e204b63412d6509317d4e478a7a2ca4f4bb0c29fa35e3c49ca7ac18788624a53f42ed356aced03bc3fb160eeb9b7e15a23dab0b72ecc31850ed4d4c496d3ce0b71dcbb0c896d4f58361d6305047f58c5d41dc9eac65d8e7876a722820c276ac6c1acea6830cdd26a29a7696909c8caada769355ad49))) (br 179 (pk 8 16 0x9e97558d4115914152c3f49caba5acba8a095d5343f4d31fc3048685754d3145042954d272769262c6272574cab4e5d43146055d5ad5b15d2d60873f54105d487574575635350b07304b23c0822f8f614d17d6b0a696e4e4534a8ad6418a8ba621a3141ecdd24c06c798b2ad65dc2baa68a6a72545af14d2725dc4e56b67d5b02e45f1ec3149302b1953f462966c195e1cf04398285815aa204b42c8f2cc23c4e4a88cf91ead9060c15b43050b0e95441da628444c142ca891e49843856c2954d5d4a8ad65d8a08b300795120d5b10d24cf32fc34c34d391d22721822f4d32d4182544ad14a2ba544b915e05356c5785c95b23cd30a6a1614d6ec52ab60ee5896615165c8315130c0aaae829455534a89767e8ae8b195d50469d4b2a217615234cad5350d0b50a68f6ae85d457a9a5456b0bb30cdd0ad8cf8e658c24caf53459458d4d5445754b3150f) (pk 8 14 0x1fa4d42d53d1ba27a3f44f51142c3f4534c51ba38e59b0604a9322c48885a8bd0bd4f4b29d2a09490e9545971351fa3742823ba161d22ea42c871865d85db060e93f44d5491650fd30d5165d6b057bae252b18be9892921a558c10ed2abaa69396ec21a438698832bd6b1632925442d5390b19faa0886ad6cbab61595e461860d4169d4b0ef1353a4889650889621fac19595740bb0b11d21625e8ef65d633f46eaea16b5d486ad22ba1d29a89a860aba76a922ba0c32d42c55b3b5390c304d926d380d8c101b5d4579de0fa504f352d77))))) (br 110 (pk 7 12 0xbf8a897e30c51ca585fa825a8ba8a097e51ca895e4c82c4578528b12ec5acbf5349a9412a429c52cc30c32fc52c5fa6a6c81e4e514129a548a69b214d26aa094714d55ca5855d4d364fd0c3ac655c2cd470792b2a58ab97505f51c5d54b282548ac9412d458caf2652f06ca9a1673f42d5590979866c8b8992a58364a717e2b25d8c955c2fe4c8c315e55d5d4443aca88af2ba2d6132ae9412fc2bc544a92f42fca585f8ba95e9095d324f3) (br 108 (br 134 (pk 8 13 0x1714eca585f9675442fc5c54b4d43249e94b0c9296ab8a8a8e0c53ac858d3192b385d5510a89d6b397ea6830ca8a8e59c77c265971355fc17a5ca420beb3aae2f2216ae97518629a4d42b2bcaa2ab97e5b84d84d96627a5d8b70b1a960a891a53ace51cc30992c616e618b1aae5f82e89517e17eb897a29a186a585f94b55d353f42fc314618ba97eb384d8d317129a618b887ea9a4f82eabcaae5fa9618634c5b8bf4f42ae4a8314a707f30d4b51d110b70995d45c8ba98659cac8bc85c8c909b565752e21b326c61d755955705389b2dc6548d0b316526cbd1922e261ad22b29e861cbcae22eaaca9632a30c2446196e14726c186c3ac67ea9a1875345c4324ac85cae2cb96555c61c2e57917930d4b4d52f) (pk 8 14 0x8395103aa82ae85394b2821d223458ca5a825e817e608ad55d5d4d450418c4f8ac91a2949a96a16e2a29d93539462cae8ac935159544a712f20e618ba8148d35a4aea8251cbd4f44f41e5470a72f2a58ba97a1634bcba9730bf2ea2eaa8aae2f2544aba9656c43c66557575350ada7a0a762caea9651d113f45645657315159c6156304d8eb5457906f1de5456b15921654477aba2b21634bd511632ea544e930c11625e5397a2d658c58d2f2ec5d4b18a889b1fc59d0f0bd152978508ea61859cb19512f2c28a90548b317f26c4b9860d65397a62862aba2c62c64d84f9662ec1665e9862c6163295755345d45d8c3575413f4186a083bc2e5512143bca892a5e87796a9e8539512820a72f42eaa69865054b0b191a9e818a3f83797a2ea5aaae748598ba94e7983f4a6aae0bd16a30d575cc534314c316a2b2a0ac603496329cbd5ad2f4d4f1)) (br 100 (br 134 (pk 7 12 0x1e64bd4b11113e4bc29c5d97e5fc7daae12a16526d2f1111854bd4114152d69147163296a684b8d31475d5571a512f5d49905794b282b48ba8d355cf33c42ae69aba09b2a430cc50af2eaa395929604d94e1fca917e189234af1a6798a689d95e51cb74844a4ad97f28e34e34d4b0d359c43cb715d282296296b4a8e888ab85ead25b45c5751712daa58b4a822ae2dd354bcb5) (pk 8 14 0x18b5754b0a755cac856a5e3a4b505e8568bd2a460aae0c10ad2d5570ad52d810ba96e41c1d62fd573055d4a44bc655590b512f29c948b1a962aead8b599556452cad963504a897a2b252c52cab9822ae79ada04215e7985a9573055d3c41fc52d071822a29784d54b0ad5744d4f12a25c8b69070bf30474a527684bd5109b52c2bd6b05294b136879572425384b88d1362ae7482a551296152ab8a58da5698609a2f452cad1e6ae80d68398a2a2978619d29a8ab907182186b39210850bd3149aa5e768ae8fb1571573041255d2b458c75830cbf55c564a58e93c43cd5d314304ed4a54d)) (br 105 (br 134 (pk 8 12 0x91204fd05f3cc3f53b0a121c3f4ba97a5345c45e8f32762baa68df9711795354b5fc4ec23d412a20b13144a4ad53452ca08a595d53443a221fa16a5e96e12611a2c4a73ccaf09aae20b93f53b29a0b32d4870ed2f465c598398be2b624c8f0bd16a242628b16bc9f13b26a17a4455917953411e18a9d94e26a5a972bfaae16b13b55cb113b2ae544b914d0ab96b186a6962628534c31752d4a08489625e8b393b15b2c65a53d2a216259d570589caa695a06a2cc54429d572e42ccbd2dd0f) (br 120 (pk 8 14 0x4ec618a58c33042654114b2a22f2a381c5474a42d2baa822962c6ac8c11673cc9c9474f4bd07789b0fd1364297a27256a9a2962e427d390aba8e2baa5a520794842ae47885182ac9491d214b59c2bd630c355d2905d0692a228e77ab20ba948a90391529097aa698a0f317a17abfa962d61727e8e95dc0bb564608c5172ae8628bd30c3f4a755d3509a90e11aa68ae96329a2d2a595728e5e85e8aba9a9c84e54d1574a4ad3945e49493508f31412a48827d4d52c9e95a18611e0f2b38a6a9662a72304ed) (br 92 (pk 8 14 0x778748b1272ad8664b116d4a55716731216abe81fd111e635656d7117515b5c4bd5fc162888beae22b65c4bd25277a962ce2c45e9211750ef4a54b12955d47147544162ae85a8fd52ca8856cb505e9515d4aca1e2babfaae9a8b89952ea254574b194b28e948bfa6a13541c4d50f28e568219630ae94b444ba93959c65456ca59592645653b5fc5042e24ca96838b3ad612923d472d4484484f310f4e4bd4f457456d3d29654430d4701095d27a544a590e2c458c9e8b129651cbd41c1fa438f90872c45e823cb510f2ba568b74a5570b14e4e5) (pk 8 14 0xa894b15d0af4e56728e0a741cad94b15b1750c33144e4bd53430e61843b3ea594159c3142a2bc82cad25e8a5a82a39fa2b652c265470ac947264c11390aca725a8cf9822a4bd4f426cb590f2fe9a84854d0a68deae93916751ced0e510b3a417a5b4fd27acb8ba94d15915d61d3d41c2f4728c51d25d4cb8cb96ead81caa48578e550476ac62eaae8aead2565770af0b72b217aae8f34f41fa5a8e9175395410c50c50c3304504a95d43045f4244af3155d08f2ea5745b9caa68a685090e76ace14e1ca53413c8714d2bd6752c3cc12acf94b2ce4f459c9e9cab4a8e0c52b45e8990a916a1712d2a597a15a749361714d4b68c10e532e5e90e14b5d456c1625d55b575350fd0913154d14e29a52ced27c2c6a68ad9973944d412a619cac8865ce55643f472ace3a50f55d29)))) (br 98 (br 148 (br 180 (pk 7 13 0x57459d573f412a57830a5fcbc9625796a29c0795b4af0b76556717f04bafeb398617922c2feba986728be85cd951955e5750a715eb39591752b261a1aa3843cc31890c5a1ed18b1af2bf8548624c33f443ce54443acc117921aab83aca73cc6ac5dd575754b) (pk 8 13 0x2c46184dab629aa48b6861886af2a689d8e92b27881dacfa9a4d4b28a6ab2728618888b91d6868598c3394a48588b70bf3ac5c8bf8b929c2b45e9869a83c83c952394788878b71761765f9d61ca1523c4d2afe1525f986a6aeaab8594baaae5643b5491571a530a30a3a4f11cac38b38f1167394ed5356305e50d29aab8bc9820538c317e2bd11434b50538b39575e54d1da788ab8618ed534e517f03d9de43d7517958c17e6185f97930ebaace31230e5fc1e23ad8f2febcaeaab8c285d4c3acebeae27ea961bb17f5dd0f15b1662fe5384797eb38589674ec15eb39e609156c30ead9622f2a583b83b9950b17057d08f3c485acea685f9592ce34a10ab3a9a8385c8bb2b61724f830cbbab6bf8619771d66cd5902d5712b25dd7f52c52c9dace13ecf82447eb32176ba8bb89d89b1d65b8bc8d0922569ca17f6642eceb304bf55d5d)) (br 92 (pk 8 16 0xad947097182a585b4792d25d4ae8b395b09752c155475f41e6485472bcb10992965d42642652f54458c911752a45d410d6910a58c54ae21625797a2b651c59cb19790a15b45c479afaa5a221872ea5e887ae255c2c4b8959132978479e6035aea5a8a9444564799112bc154799110554bc5a8991861622d4af51c0bd162ab95d3f479a761e6594acaa28689d8f90c32f4e513b09c9623a55728e1d259d5104c94e2cea88ef15d15d304a893ea58b29470615630915b4b2936a887e89c9510b339460adaa5a5e768395572962b61d6c39791e60c63cc3c45aa1a2f5575d44bc434c31d22963a4ed5445d45d54b17730479856d7515b3055757535) (br 134 (pk 8 18 0xa885897d534654a6a5e2a22c4f3195195394a6a2214d3f4a88768b13945742bcabaa2ac8204af159544488e55a44bc29c5ad2f564f11a429c51c9097d2c4ba96505294e5d54d26a0da4d5511ca116b48789512ea29aca845ad63955914d0f35655d022b8a614ae8aeafa25eac9352d4574a892f3b479097aae2ae3c455d515344842ec57a5e2965a41a5512fcbd0f31fa534a505e54b16b5d57d2c42c40f6bea961fa5685e96928e2964854d4bcc30b12d430c5885aa962c655d4d444a914b15748451d6503caae34a186c4ac61872c6c4a42a695915b0a5aae548b515728e2b22fd4b3ac22c10cb512f2a4ac85d9210292a54d28e61aea17955cac8879572b2a58d59792b2a6aba0ee23427d4706155c624b297d14d52d0f54499) (br 120 (pk 8 19 0x58d510c351cae84da9605d122a5a7205d52ca914b0c3544e90b394a11a90897814a425e8abb2a32ac48a916352451c5d55756459cb185b4bd0296154b09797aba92109094a3c8ad8b3a962b65cd5117355c2ed630a55d4e91632ae52c9085e9d2548ad8baaae58d4914718d5fcb3957564c31850d091e908a88b19761de619d22a455d491575656b0614fd1e455d491572a2548d08a92f57915101c91a909792920c159cabab2aea9a0c141c0d23592f2f426c4e4bd25e17a0f256986a69ca14d1e6a585357507958cb5a5e2c616a29a9797f55cbbab22a209158cba95114d2eaab9862d4e90932ae5dd5d4d45f4535510c35744a84ecfd15d2da2cec4a9a51ca4a4229a17a5f53929229a63c51cab9863fa9614e55c4a8a3a424f89c8b38e08e5624545795349a9494bced) (pk 8 18 0x2f4304a52d226c7585e98616aba96310718658d8703fb7e61c61d9759c2c4b4aba186ad8b48b3aba9d95105e4b113b2d4af0b526c2c49d8bd30ca595151c6ac1e4c31d62b6152c4b0e18d5e4c1187189304b5ac62f230eb1829d85306b38b3ad69c8c384c8a4a726196b5d461c61d632b612ab5947544254ba94b20e12e34a9c9792b242d675754d1712720eb59d5d15d56ca49471791d25acad8c1a8ea89da2b629658d7505d58732eb589d8e958cadaa257535))))) (pk 8 14 0x3face2b226aa894b4bc162d393555c32a408b1282878f91631631fc26d3916e304750fd21e3bc5fa762ea1b962cb49fa2825a44884395256854a725e81d4bbaea574ad85fc5dd411775a4aea1ea58ba88795d52d111635345744f45d95b2baa0887a962ba888ae84897a3045d87e9520af504ae96ea6ace15b3f422ca59670b9afe9ead2a388789a8b70b312acb823d5b16565ca3afeba83f45ba9ab389a831256afea694752c0fa2342c54d2dd590aea6a1622a54d0b524c16a7ea2229a3f41f2baa6a5680385a93606a2343e4ad1fc2b8bb845afe4996e5faae9485753b19d2fe2fd4b17f296a38205692965754117928e29458ca90a921e5b89484695256a9a17e52c52d4d12917f5a5474445645d5470b190ea5858ca95352f4342cc1c451c8d0932a45c82950f3bcc108707953455ca905da9aa8894aea2da2a287939046ada2a55752c4e53d2b4224a689a9721672c6a682f8bd2a4ad4bcf1))))))

end Pair279

open Pair279

set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1.H4 := by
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
