import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1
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
private theorem part1 : ClosedState 279 (0x80022000300000080000000000000000000000000, 0x40000008200000000000000000000000000000) :=
  br 167 (br 183 (br 121 (pk 7 11 0x2ca354d29a61420d5285a3306778889612eab68354bd2da3745946e8b29ea322222ac858acad187ab06aea321151752ceb28458af1466a98910d71d9310d1aa6258308d1aad1aa217534c6e86250916d5d4f516d18534660d5143541) (br 101 (pk 6 10 0xba941175544146bab5e1fb564c50c52a23bc3157f0c5585210dd4c4444ba88cac217528d512821595d4b0a424c5830e11613bc444ae8d6ac28c86c975544a08788f51513b46ea42c9821c58a22585a3) (pk 8 15 0x5b51d0fb3bc1468e8cd0c4aca2a2baa42768485ab090baed380db462b24845447680d95138406cd359d93045ba21de90b0618a34c77877906242478485eb60c34c77b26ba8238ef0ef1934ed7928c3d4bc98934a1a6695151c12f2584b2a322325182391901b19a116558b295d28cef4857f35454418e3bd752b2262c88c90c52a2464564e10cd3227691ed588c94111d4c59f08a989232ae8e098554464b4e08e5441ad891aa15111ced1ca262778f58079b22ba7786c9561ca16d2a28e9c226277946d3b0640e30a2a2438c969da30644bab4a06e64b5608c916ae959262c18ac9191ded1afe0b51aa6255d0b3a3aa89590b11ba3142c4a315672820d513b447423aacaf211d564c51c35d4ef64d11))) (br 168 (br 201 (pk 8 13 0xed21ab2873a2a17910d615670970ab31c5e4a31b2c187799a6a8354e12d2364cb15d0b4ab223eb28ae8c8a3ebea2a1462f228cc715e60c5e418a5198e312b4ab21aa66a1a798008dcb2a1b25758911560419a8695d1b2c28654aca3a1ca3555d5e4354bc85e59547486863a2a615610365676141cab3b02b2820c6b4c7a1ac288eaf2b4a221920d2888a09e623a7784b8ef3544348e8315f91de888fc8d314614a778e199a6a870cd5051a8276873a1a7998e2fa106778be9ce196382778419ce8e81a4e743447c849cab483c51d0e7434d95d428c1b2ca8b39955e4be8bead215970c47cd911f2fab4aea8e86c5850c75d4332c2ad22d2bea2a076b021ba3b585664694c29aa23e18e156728639ced7afab2a5e161354668b297511d2122ceba8a119a6a9da17212e31cd539c5d4dd076ac2658509790b918e73831ca33b45d4dd4bd21) (pk 8 14 0xc706cc1731da75d447423d75444066ba99619a7988f87683c88f1466a8519a7070caf5b5bb4447999a0af3cc08a798cb6dc5a46c86c8dd0d95845ca2237612e6c8779466a86a9b11615a46c996d5aea2f22f20e76ad753543b4cb4858f17509744431c88b2e34a1ca63d112e20c744407cd55d5a70af3cc978cc9c321a22265465589090a3a654c4aea22a4358569db759c22c3bca307787dc2b1de6a9460ef87da75841224b8c73760ce31c31ce11b237477825da5232374d51952eaa09468888a8ea8dd59cb88548338c928c28caf0ef31d6d19516d65d754bc02f354c7115146579e61ca2c225c3bcc769c08e868239aa09718d6128c5d4385152e2978768f108f584cb6ad83)) (br 174 (br 201 (pk 8 18 0xb4a9a29a8e831a4215e638908fe0ed5343947395a0772ac2bc8308b23c639aa22a2bc424c73cc484cb6cc3445351d21221290b121153cc5f4799ea0c72bc5c9ce3951908f1e21e263839cc15841263c80948b17f24c4fb3e0771e4429610e52c471d1f2ce4b82ac792ce14c5a95e0af3c4c70f562423a359ce03369cb38bf8a6b4647d9f16731c8f3542ea2bc2e4c76bc334354c769c2c57f14d0e70af2c51967cf334c6ac1620b94631c244668b50bfb865785857928c156d998e33e2f2ac8cd0cd23cb39a66a82bc911ca364cb19917216a344c731218e738488e51b22d4668c71466aa2270879c538b09461fdc301b996558e0b8e1991cabc8518ab1112e47f69c23abc8c531cef) (br 179 (pk 6 12 0x34d753323cc18add81c28e9194443944358930a1e26257553411e03845b12354738a68439a66388c95e798a69753121a290996d9b3e0d28c6222ccb7618ed3822caf3cd83) (br 191 (pk 8 13 0x11d0caac20c528cf11a54354d070a124349082adb30b134c9709124214c424d32bc242779466a8608d91862e4394e105592a2c4af07f3351100d9831a63345195e7982bcf32221ea6a90d10d33490b460f528423da321216215e909e21621aa6a5212e433425c659e22e428c28c97354c50dd1111fc1aa788d925cfb11129a2beba86cb061821c2a68b4b125187099a4850d6ac3145b50d08f5f4708be8cd1ab3846ad190af20719ab68e10dd2f2519aa15e8888e346189435ab0a696265872a2206e798fe15a1c2888755590ab3745892135422cf31210d51c2589961aa434cd6cc5f448475ce1b462c456d793543461b8af19a56cf334d9f) (pk 7 14 0xa6909a60a30ac524315890535c45257969d4d1194441fccb14d3cc24c2f2465110d58c6a69750c73bc31d8928c6ac1ca8c8a698a1425197d25c70c384ab12663b4e3ce25c5799622a7983848b1b332c29ad99e6cfb062423122d2d9a9a19a888cf91168c0a6888c0a9a3aa3a68894d6ccd1b4e1aa5f48886ac7f18a2fac1aea65815e3354d6cc3125359f68c33ea6877aea625833cd5f)))) (br 144 (pk 8 15 0x2bc638579aa30431c61a9a04190a5c8c31c30c929459cc3534f10d514a146619093742ac788c707930ced0ed1e27a830d0d030cc5534f10a69462aced0979466e8cb0ed584a90530c358470c78a9a34e3c47a91e1eabf83c54d2c265abe0532122e42bc508dd5fc42439cb964c535670691673d45c91e6a876ac26985c8354a12ca5842ad31474524314c72c2768bf863b060c731593534ef0cb0bd1ab15f644ca8cb1a26a8bf99a08f30c23c5194a334c55342ea628579755350d08f1822c22c2699aa25e23ab0a2a18a08e34cd519331d4d0c50c73550d39c3c45fc02cba9626a8508c532c23a62a2a1b763c142bab265fd4d3bc17aba91d19a196789eab487a8b2865ac2768dd0af8cd3c431d6153581) (br 180 (br 166 (pk 8 14 0x3cc658ac84559f5f5a31bb1e628c3768e8589963cc70ccd1467887d86299ab08698d199a5d57d0a31e686b1e0fb1ac5e468b2268c70c6cce19a33c4be8dc8579e6384d1a1acf834cb114631e628fb1156d425e8e8629f6788454fb584364304519e214a729a32c21a168cb09c286b56bf8ca8518f35f4c48788e53121aa395bb0d5312798cb6cc6ec1e68682c4971e6e1b66c7ace22a334394304c50c15e447477aeae18738ef0d55e4c098931c2c4c482a575474f10305195646692f2eabe8d584758959d610771ce34a5291d1ca18ac48c49ab1a3394e143593) (pk 8 14 0x29225ea085e4d517525ebe897a3eb29310850e144419ac9aea5fc0e25e985354332bfada0479e60c7314d564c3557f2eabe822266b2619abfa928a87083159331c4786c8e11de9785c9961495fc3159319359c64d7931e2eae19aa2b21ceba877a5ebe8778b68a917a354cb0ef4bcf14744745897d19329223a2eaa4afe6a85d5411413125d48f16d0cd504a49aa799ea15f1c26a91107f2be798cb8a90a96cc6ad891b759c15e19a7298a888624f13cc614979c2988655891ab167654e12da16d39511066b2679a82868478709462ea659a3077aea314bcafe18a1debab260c297539c614e164d6719111d5d4be92f2ce8a8b68c496d39c334849c21c25b54143561)) (pk 7 13 0x1ce0c75c4a919218e6c8738e519a30465ca30e731c3345187f0e731d6d1972fe18a79abe1ab5fc5346c8348dd3559334c3ec60cc998e77ab20c1a3a59cc736221a6cac23260579cec998e0cd3bc67d6d1ba6a83659358549)))))) (br 157 (br 171 (br 183 (pk 7 12 0x66d6d0cdada1ea3b5654c431e5e4d517d66cca88ab12146b2aa2574654a89152ba2ca2f2609ea374092322cdaa21862fe51af631eaf9da3c52110d0a70d32c2fbb3615d6445f486af2c987285ba121867d8ca8beaf2c9afeac834c770b132264ccd9316bcf589895d30ae38565935fd9f) (br 207 (pk 7 10 0x5e4654bcab2090af2aca1a1aa8a878a3a1810950b3354d34840ac6bdb311d57c354519c212957c598ac91e69af20e54a405634d895e55b0e108357c23cd36155d07a8c5304304bc9a63940d346579354614bcafa179624394e14354d) (br 172 (pk 7 11 0x23cd99b709f71c6059b0c49995b44556565c28cc086657165c2caca847b42664534ae915262435910cac1ecbaf6e78cc8304ccadac486a88f614bc8b6915199435970b321a614435795ed5f0f10d53cc838a68f31ea538a68f114d1e2cd9f61821aa454e10cd18a434f10f12525f4f523d7f) (pk 8 16 0xc983d472ad21da655995b464c026b696163c4a5975f430c7699915d1f63b53f1cac284243703b3b40ce3848f30c434a708e9c21aa789f6bf83348a88cafa1ea7882a46c9c286a9a23216d5e4b28b299a868324e1455510bc8d9165424594cd434534b69e29886a8f52fa19a86a52c885ec54aca2f6ae8b2aa2454a69290ae94224c284a30a320c4b87714d34c599aa35e18a454c10d91162d4598d335414a60afe73823cc10c1664615510c15c457d5d29a11e21a66457d79594ae8d4a9abe8bc9850a7166698c50d11862cd5f584585290ad18a15a284d316618a519aa76828d0d1192ba6a9ba0d362434c0f234d792f6e1aca3125a457cbfaf216e57d5d5f4949ea0771663ccd33c521)))) (br 183 (br 121 (pk 8 14 0x16d2c232a9e89eaba242544ed1612da2da59d5d4a409234894aba0d2a88868bc967574b6ab21b2344aea7ac485f4c89851896bccf8d788f64cbd8c997b29d5d09f9eabc857515424b10b513d34c418b39af33e06e6143356d10d585ab02c4833bc699510ef0dd932fe4580d88b2bc5b411cc4aa222a6291928cd515d0ef674b0869a7a21a464354c2886ac219a1466a90d675210c4b22585596ac77c28d675ec4342cc86a426c47697b5fc29c10d4858527afb89eafe0cab4a62521195465af64d65) (pk 8 14 0x16d10d2da1f68aab22d29e8728f50cd1da9084ca7ab28ea8c895906b485ab0bcbae73d9b16763c24233b061a25b4485ab10d27a464b6b06bf84593d0ef3343bc7096a1566c89e95e09e69b260c53b48c894859aba2b2bc9c2518b693d09e96a18a908a33b427ad884848f1213155d3bc3bcd930435428c2bacdace8e8c4a7a36410e4589eb067796eb085445449eb622c2434b6af2312115254584b51852c266a3a39e4545a9860388b2e78c4ac26aaba7085751d0d90952d53d3bc146ae9ba0d517930c5e51d2beae8518cd544ed1511511795656d050c4a3742bc9934257d5d39511)) (br 159 (pk 7 14 0xfb3c54d5a40fb5a5595b4435650acada1b2a6866ad2b08454a323a2ba454f30d51e26c4ca9710e1b76bc8d2b0aa689491165c2f2ae9152c21c223c5b87883f8e528c434b75e54d08f2d25840ed4d6159b11d34a29ab488e8acb3e1aa475696cc23cb283c5795359b5fd670ef1da32e5b81ad6d2a21e2a49e62d25e4c79675855f1672d215959c1aa8ead20e55450d4443b4ae829ace364345690b4a32364f11791895745759f0a73650d53583) (br 168 (pk 8 15 0x28c11a868d52dcdb8868dd64c5b5cf0599aa12e47815e334d511ecab260239c20b33855d1093b4575793541b2e7b2a5186c8e10d5434b718f10d64c39c86b6ec2ac23465c42f26aada1161da5186a9b2b08348d51cab4a221613346244f8b69611c23751d28c5348e9b223ab4a0e22a65421ae7aba1e2b486a87699a16e1aacaab2b6847b0a5e45b4c28ae8cd13117d474a330ac1828d6d17957591072a9aaca0e0c1354578b90278d5534c4ab231e2bac4847aca08d76cac859b222bcd528c2ca848b29da669e61713b44355d15d3345e5594457b086b3a2f265cceab20695e521079a42614bc9815855f) (br 174 (br 175 (pk 6 11 0xce8668b5384778d58778e55ecb709708f73c5797b2ce1816bc1dc8a8af2f6b38579994f59f18944413ccf97930a17abd90d674f308eb120e567c645cf68c13ccf90919f3957b1916ad07) (pk 8 16 0x1af1b11651cac0b9e14d6246242c5790e5604a697138418929a479e669b3e2220925b5070be8fef387897930a11ebe894a0e1894a4be9e61294f4be8c4805d0773c6ea2221a21abc9852faa69c20d544422c5c83795e3124795b04591ed99e669b3eb38e78a3062b9eb68518c4b9e7087096e0728ce2bcb70f51150d52bc668e51672c26c9c2315cf53411ee786a8d90d5394b744413c22c5b8ab73cef04f15e14923a5a8599b20dd1bc314f128dcf41c444156d188e98a83b3ec184583b98a06e5b88f1ff15677816a708479de3156173c73cd9b3ec98868355890a14a59d1891a34a54919d5b4386e08849e204f77d0d6443c43059130a2521ca86a220a1166e7805d9d16633a0ee38364674c8a1a32278b9e18373d1106f3cc2ad071e766d670c28bcbbe39eb39461822ce6991e1468885a8e513d3c4be8d59cf06aace84866b4694a0e20e21230439cd377c212468d359cf367d7b)) (br 180 (pk 8 15 0x46466866a9224252565062a1252515066a92b6838258afa8e92905796230c67da34f408d3c4709ea5945b4b2a922ce2ce5a8cd066b56b6a52072b129886ab3a09e68c66460b3e1e2354af30d3d0c32f242423ca4b3216a5c8334b91832acef0cd36459c30cb939c33410a7096a5e42d4b12126aa3a8384b99f172119424a49aa0d32352906ab3a1aa29459cc13453d0d317203722c578d3149424d5454f30a49aa0fb354a4a2a0ef4c51d44459c64d7f0e70c1344bcb3e2fe1863ed892ac3942bc2ac5b8a315e608599ca6883357f30c2dcb397f3ecd51070d51ca655672fe11d22c304f506d31472af20f5304314af1ca688bf9f678a9a30659c59d9d2da1f6c281adb70cd3ec22d791a6778bf96739c3bc609e20c5344bc8589f60cd3ed7f18331e5fd675341865a8afb4616a57cfb4f561) (pk 7 13 0x2ce2ceb08b08bf972b285ca2a7983347691e5f478a9a2b21dab28655670c2a1aac825c478bc9462bc599aa18234a30454a122bc66a1a2e5653cc654688649da21a30c304d1564b8876876a1ab2a9a109564b28d182d9a61652e4a70d5292849e62b28881828697d30c30459ce53454d4557b))))))) (br 87 (br 99 (pk 8 16 0xd119c618bd88e9091090ee558688a88a641841926c99aa39e2cc3442cc99186888575cf18639ed7a9a29ca305f0429a21a28a94121223a4f4b519a4180dca105f0a118a379065189309e96a0b520c931a628c532dc0ce5982985aa3e418475090831868a8a6861a3aa88ee10653a5e27a4343454d14d3140e207e62814c848ee24cd364cd50056cf9af14ea6a321aa1a2a68a7314a311d106186186a88a698a3b84994e979e20ac8e117d930834bce70629bb0a16cc6f03544b01b212628de5980fc1b0db8de0f28494110e14d5ec8367c5302f6bc354106b39660d512ca317c0de6a83ca820849326a96602b2126a824509314d31dc25ebd96f29cf3) (br 85 (br 112 (br 101 (pk 5 6 0x5a4a88a8861a2a3c85489f8d1454b11cf10a3263947f085282344631410489aa294d120ca3) (br 151 (pk 6 10 0x9e8d1ab22f2848a699f0c52d4534b38d69f83956d22a2121725a8c34743553d161186a6ad234660c474a6afea585044c51d27ab488ea962d2a6af62d25ec648c49835e445460d6153551) (pk 8 15 0x109262140f2689220991e4508b91692545f06b1dc22a6890920c22a688d78d60b22f83709511c25472835a1233445afe1f823ab493d2d412a9e9ca2822968ea121aa2147288e98a2d42442e4b518a3c86e8f50a1474728378852d4955745041e41acc51692551d5443543150909530c5a99a8382546e8cd1a21a2628ae96a8e819ca115d22c688b535419a6a8b50dd1a2339868882840de358d13144a8688952d51d1413946f53d0c51791a23140dcb54745ecc3444394628488cd22a8e80dc8b234344b111d18a015254629ca454c35340321b84288e11d2444683c9422f88b35411d76ca6b2639e41c564b4a9ab98378164b541d7b20ca307292a1221a29e841946334848b5354214116ae92a12a5a8254d106f3145a9464f411ccd47416a28d1d15d4f42e561504b7))) (br 114 (pk 7 12 0xbc858a12131255411413441a430c670c50ce6080dc61ada1a226461a9a518b68a135469462862a9a18a7aa5e2122de5f56514d4bc424b11aa159544b68d1505071ac2a44685492a344504618d14442a45452f26429a5084c8fe4645348d28c444509aa2121ea4a837909284b717c3546e86a9312542642144ca82354424a096218a4c45a92a838469511aa314a68bd8c53d52f05a92a5b8ee14d5a4a88628bc97f18c5453128ccb) (pk 8 15 0x470d106e35883109242628ae8b48d311a488474a11193452119c06e6283544919c5a982041921314d506b04191a6a8a511934430c6886890662a9a5184c8b6a821a6142314791a5254668468c5484d506e9422ba344c52da4c54d0469aa2d53d41c4749094d098a3a4f4424dd2a448443468931534c50b4af22f2d188e9a3535514bc33e6e86e90a0b15b48c96a232146b688ca3a6a85885190d30c5a8535295b49898a6586e82657b2344249089097232412a3596a186669a61a65348e9212ba29a4298a07e09512468ad22d22350915d1b4574618b91072844599a04734c4692211a06b5ecd30675d40eeae8d15fd213542323385751d41cc114d04f068a3a908cd354b70911aa1122344c8c122a119574911752d4689622323145b82c8c516ebaa426589086aa1219a534474d531410a3f8ba9aab68b74bcf5))) (br 183 (br 121 (pk 6 11 0x4f4979651aa0b529da304d1192c44356505998a34cd5574374464699aa5d5412f23461aa2c435494adaae85656717b2ccd7a82668538812520c5574d53d429ca880d88ca4218a056468a520c544629166a8438a734d09) (br 120 (pk 8 15 0x344b518a1164845740fd2131403d1913d34c20ca88c507701b244d364c394484c528cd507f2ea2ea5647a8e1ace5e56d1691892eab6a522b2624ba85044d5b5312a24841eab38b3ada2ceac8b6835ab22545b4cd4a411aaca42ae8694aca822c4618d51692ba32a98861ab2bd81c460cc2a82655b12c25d4252599aab6a7a838bf9751514349e8584375755048c8729594f494838858a52464d55b428246859a7a4848c9ea1295b4a8a626585851d0c123a4f4518508a730c394a95ec3d42f464a62628d19795452f) (br 114 (pk 7 13 0x95142a085e54118c2851116e30c34441c6890a0d6888689322dc8b0d10508e22babc9191aca309891a13d2ba508319192625a90e2b24643853d262519962ce5942a4b4ada2129893d1a308513259ab25d42825e55926288a1a34a63c5997923216a2eaa095d2f2ac81325a966345093541a6ba85e55d44529) (pk 8 16 0x1a25a8b099a0b32f24a86d1994fc2f64889517928cd15442b45b8314855444fcb52e432c614caa5e14e30ccd0b6ac2a88bf8b691d4bc20cb74250d13f04a99a20e28c5b96a2826aad29e8244831461022e48ea0e0b9475111070a1252358cd8bfab24f4468ac92a334c301593d2b25e50716e458695290d15e4830aca122fe5a966166519aa1ba1222c4519aa10a62996ae84293d099434264b902d52f20c5196e2b265830d590b52e5110519a22d29e81a22292228d510a127a2cc5a4a3574106f385fd092ba59ab26aa2a2965d4ac8b3aba4f4668e12420b11242b2b6a1211a669752429488e80d859c1b424669a65c8cb1822f22fe50412283a7aae859d290bd504aea122525fccd08307911a6284596e16e2ba658b35fd2114115f16e90aea6a84082f5091a5484d54bcf5)))) (br 225 (br 81 (pk 8 15 0x2a231459ca0800c6eada9ea0e2ce5e43756d0d12145e4a5086afe5e40dca8ada1869898aa68b38ca898a9a628b394d5452f068859902a68158158a15b48491a08e48408e35a9a629aa27a1692f6b6a822f6ac80be5fd5d2f2ac9315341ac2855144404d14a598d15b4564a0a622829e8628619795b431531534314a8a5e78811c8d222948bf83788b234284b7354e50dd15105a942254f117c0fe78878aa211a6292923218abd9660be19c459aa1e260ca73cc2b25e42d2469ca03e30d155341a4728c344464453853ace212bf9950bf85a14eb3a7e14abda5e0a7234888bd9094bc4544f4b558481049088aba9e884a1a16672a521af00c264564b68bf96d2f2ae8c7ad21a2a88d61512442cea893212a2848511a2f88e06b11c284849022346706708116d63cb38d606e1090dd7f1514bc5f5ec284b7354e1) (br 121 (pk 8 15 0xc51ea0dd564989325043d456a12282318ee23e67c68d7f31e59c282788a92422d484af6298948b91e217218a788a6538838b485754d3145e406cbc98a4644345c8b1242848485193d412c27ada6a8908909aa3d42454137477066aba1fc374254d54641aaac979212af86a8dd0d52e55117c71c374374978c617db306e85f6cd6716721222a3d484a322a42455164c54400ca91fb3147ab062123d58f29c8b0cd109282cf95d39e1794c4c5179212504a91cf5443c4574628b6aa26a81ddb30d54242426aaf25059f59cc78278cd15925e2546698a19a54afe059cbfaba16abc9aaac8f557c3c4574d5121424a086aa5e1c70ac6704b01b2fa62825a6221a848debd86698f2be0dd0ad7b1fcb3) (br 91 (pk 5 8 0x6c09215813c2b3545c8a60b91921fc5a9c2252728488b51ea129314e51dc8b) (br 105 (pk 8 13 0x14cb94443c4485091092cc12c186b4a2a03625c58a120de5a82591d1ea4252114c5a439cb515d42439d2106d27a18642569242338d66a89485c8314e54a51119f06ea822d45a4f50531628482b1dc212b488f97f1594257b030afe4881596a359aac98bf8be95118f59c6f0cf9323f84a59f1213c48702481e2d41dcb38de1ea3c4870772cc2b193030cf556d9f31e11d5e484afe07530c6689eafe302b38cf97f23ac983c53d1934a48eaf6ae8584d51313c46e859cbda52122264d523a7aa422f6a88d61e22e43852923a2524845891d4241ac2e57f29c56d4118d07) (br 89 (pk 8 14 0xf5131394669211214343348107096a08eb48b4abe036bd8ac870af6358709690e55ed3d09e9e24a822cc50e72347a846a129085ed191c21a221270afe339aa152085564e502d33421a168159ca948348b50c539c811721c2394d50cd129394674442ba9484691d0a11166684c83caba5a9aa0365c8384484c54a411d3152116911a5a9aa2e4e707089091a6a9ea2da12a484a0aba2ba131315215341fc6a97b1529e86aaa27889e8a59515045049e9aa72a0e1aa1ca2126a8e3b22b485b4d55443856114d1ce0b511a264e51693850d1721b15a4384b52426aafe1723624fcba951151504d559c394234b51675043841dc8d4241ce72a1a1c239cb95ed2f) (br 97 (pk 7 12 0xa906b3952911d43466838472a5219a868708e522a29a220530acc10a514e78806c770e51c29e84c8d61ca4a9aa1ca4346ec728f53042ce3584644b01ba32109264e11ad7f3543941acd54446700d9611e2355690d552cb38b48a88a898278811a84ace5fcd55ed2f0788dd5ec14d574f115d3747a89089f12a2981c46b23a2b61dd5d22cc50c52a42d47a8508cd2126a86a8910d53343549496a0a639e94af6ae9c20535ec124f154507) (pk 8 14 0xee14c14cb50f12527280ad4d39c434594e51ba25216a869ce1c23b872872a52298349728890d8bab9e21216a4855d57cd508e8a639c728f517f23a056474e110d3951100f27e5d4a89cf2fe6ab2623a5349e88e99a102738e51312824f459d4d3c42545e4a111a29a2128e98a6a85341c54127a78817ce12e459cbf8773554b11d12920719f5fcbe9793545c9c233659c4f43551d5fd6d5740f53555d175262a68298b9474314a948431eb3aa2838db9510c127e5d45c817d513556d151053b66738a89e2b08d18991312046a8b08a698a788b49ca1aa7a85b4425694345c8a69aa70afe1513843d4354e510d385090a919b1aab693f2ea5454159d2f))))))) (pk 8 16 0x6bc71c90b9e14d2c26cd1f0b09e22425a52f36ee38628b70d89e251865931485cf045a421ac384a36bd8305bad21513443d5750f548473a5e1ead78979b31ce1e2c08a0aa21e2544544c0a42e7b06b386cd833463065b8d19e6af83c41a251b62a88a6ad2b984a46b0948d66185349498a27a709161c2418534c517529a354f508b374708e510e658668e5062a0e534f1025354a30cb09720c519e62ea252ae815b362f2a581ad696cc384830574c53c43d4dd1ca22a7088732c0c50bed9916106299e61ca1b71fcf11aa3cca359c1ac41c2385f08b384439960c53c4a360c604909110f15d479abecf814e469e20fe6e86aaa21094a4e107f0752525f4a88d618cd30f12fa5444f8358de6189e8be9ea1a26e8e105f30d2f01b2dc604948838b72544b8a706f34c06c633cc3949793d23a0c51ad4d14e20e29a7085b9ca9485b8534471acd528d7b))))) (br 97 (br 122 (br 106 (pk 8 15 0x11a2964f56912f0c55d5210bda9608f28569094a96ab82523c95a2b25589f0ad55d09050a0e0672848b06d11611a22c672ac5a46a4be967142bd833aea4789f17d17d2b44a40d4ba91e5089f55d2134c10cab84792f0a15d52114b0775a4978a4aae2ae90a124b8ac8255890a1312ababa12a2feae94b2ceb49090715240de698bfaba5bd3d1671421561752acb91892f24f45d569107564a134d211213bc0dcab921464c11210b92825251d08c8f2a68a58a4ad2296baa7a1ad28447c1e48b07724c4f8ab11f2e4d319528270aba6c85746d024a96948bda924640ced19750a114942507047b461662b5095fd6908d2326c84f8ad1cf2845252f4840dc6981b8aca422ea9494221205622c8d2cc34c0763391923cad55ccd) (br 148 (pk 7 11 0x2fa2fa9086996d2d429252d7d3940d629cd33343763f97f2962ea34d5714b1572fe2c5693354d05e8b15a49085c84397a2b41ac5e9e215a2b25e93d484d308b1755bc34d570a69755a414e69aae3392101a48f34cad3341242de55cd35d459c90876aea2ea9e8abada3882782548119a698e12b4242788ada7a4c96a838588972ae2ae2da315752d429a3c852d7d0c55d557394cb) (br 183 (pk 7 13 0x848e51a63341b4908b385ca7a48457462aea2628496a1751b40953123a4f4262b38c49694f4b534c22c34c7094e6c8b39591594845d53d335070ed1593346c8b29593944c415a989ca628d58e53845d46686254115a72ada97823cb101aaea3de62852d7527a4556d13d57cb50ab1412d4b495739406c574e1364cb03693115d47457423d3155cd31592422425d5313bcc1) (pk 8 16 0x67ca585fc370cd1fc46412e2499f3057b5343ce3387292e2b2cf8baafe59d2f0cd12111f574b515f304458b497b2ba33a0e242464384b10b2a4235ea4a1247c34d4b1975ed570e5169304304ba8124e51825fd4b242978b48ba96a2966099633e06e699731162d24846741cab16717f2eaa58534c555c4f42f57513d29a1a609227c8b2125e836a822825a84848b2c5690459092f44f4849325045aaba13142429a508bd34d5741c1322d472a961191623654d5742c5690224971022ba57c992d41c4b684f9de5e83f96216262aea0fe2c4628e555ccb00dd694f41a6368278d35a51d065ad29887796a06e08f1255d4645f42f54d1190bab12ae847ad25651d0b15242f53155cc13c4484ab88e93d2642649e9e23644f4908ba8baa7a2ea15d22c99484d31411654840dd3d2d4384d941c25cba95709918a06a458528f25a8ba9b26583f9672120ce23eab9a6568574ab91f474484ef050a3a48519304b9)))) (br 132 (br 114 (pk 7 11 0xcfa925bc2f2aea5229250425d5113113216d504314baa625448f5bc1a2228a30b32641c25995a558599310ad2d2a0a1a21a78a5e16752c5452f09315666819d7928c2348c89795621a528478a31491e4ad3441564783692f0790372355722c6c84bd49252464b52ccd5) (pk 8 14 0x994bc6a83892f36417f2ac31cb3027aae544cd17928cd50baaa216a294c11190a3374334b31a66aa3a2823050d3c45b43155d0c72c2a49311212eaa88b689094931400431d6d54411ebd8cb8788c75ed5716152c1e231d7b544a30388a0952ba8c51212622eaa09492d4ad4bc0b31c422cc53341423883c91d262544c528c1e2ae922056966468ab8b2a626296a2ae5848e8b6a821e2a48528c5544a941c1429094905194b4a4908b6a620a2a496a2942e5653042945584784798e04d23c4496a244ad0a899a1295b4b518e598b90789a66281e44598a519aa768838ad12f50455c97961524ac847949314315290639562925a85699a1510642b57928cd504699a18e33452c669562b43141e57928cd55742ac314b495128c5052f43426434a51886932ac8b0aa219a091584ab0beab25a86288f28cd5454e1)) (br 152 (br 114 (pk 7 12 0x2522ea11628c6698a86862ade88878858ade9780ac444c55bc788564bcadeba854a7aa585197b066af6948bcace3654d0baa5e18a5d4ac8d90ac97928cf15355102b037314346c895959423d7502f462946a68a59da334609e23aa18a668d79732f65fd754a557) (pk 8 13 0x25e152788e11710cb5d45b4f14f4768314668e71baba8ba829ca917532cc53c46ca9a0c559c34c60af66041deac9674bc334738a69e2838528a698a39c314ef1baba841cef5bd210e117225e33441ce71c2be89798e152364444ef5bc152609e22de09e16a045b465a9c2b7a0e0c12d4f112f196baa7a0cb3c423c569ce18a70a1ab4815a6985498263850972182788385d50c13c4524948c53356d0f15341a6daaca1b20cb2a4608d33c46689498a0c53c47d9babaaae0b93046c8e106094a788b794d1ce384624bc8a93c4c50e11b20795645d51d3c4cd0f1059cf1534a315a32cdd0791823c4694b90c1524669da18228c1dab391e2ea294cb43551)) (br 112 (br 114 (pk 7 12 0x8a8629562824456f15f292292468890892cc244524cd2325686254d06d5e4a494627a5a9aa1462c457ca94345bc4452921a12a2964686f35419c4c85a48f354a082e9960811645054b4bcab15d0591cf5743154b53452c8714b504296ae9515e4a31190d55b49e96a12f09cb156422aab89eade0cb5342cca6a5e5585f54b08f2f2518a58cd146ab8549960cd1b5114a581) (br 168 (pk 7 13 0x296be89786c90725ec8af60a30d94bd915bc2f65bd2f5e4354548d91a52babc8cdade2821b22a468b2a37abc95d1792d26454d5ed670668a359d730284c7146334a49aa19a628668a325e21a548639728aada2de584c88bdace5346455d30a0f22e5156045bca694118519a5f4b68b8a9a575150cd43559) (br 105 (pk 7 10 0xb92d42d4584cd4745845a91d1baae8334ad252ab8ac91d14b4f5110ab8ad334548d95341e45e48f06711e558ad0aea3a1491c53d2d463c5244a55d53452d570672b4cd08e9426c9aa2b21426e8b499a06b2e45754d35515) (pk 8 15 0x31c2d4669aa5041952daccad22d2548479070931566a99a20ea0859cb519a157334d504399a838d58d528d5d474444664b6a52504ed27a18e31431cd503691e4bc4a507093354cd0d536454a9a33211e32c4c887564364548a35342cc888a309919628cd9575150668f20a36640f2478a315d2ac224559662b4cd0aeb326c9aa1aa2a4534a314d3643655d1690d519a36451ab22beaeb328a8ce14627a838ac96944494825569534474a6876a52ab888a1a02d2844f42851d52c2cd573543348695214b0ab11eb486aa8225e55d4947404a355694f4b50a4a3a0f2a6828d59434d910392a29a5e4d514d1aa23cc508f10d156518751073142342ae2c823c6752ca11a3296558a3354cd09503ea3a6a9b22ce4f44a5110a0bde5e42e451a5211d2848f354b55743545bc8f19611e5193d0b496621d590d511e28c2bed5a96a68354478875643554d55c1aa5a8cd88728d5d4548b)))) (br 172 (br 114 (pk 7 14 0x674444c52ce2d2544ae88a8cfad21a6ab9511692ae0b251b2a2fa544c2866b3aae91e2ba196558b49510c2a52ae946628948358d3222aeace11a254264c506291a2cea89460cb5a4a894a14658a1aa68948af95719d2eab791e29a2a297ace0fe8690e17d68c444b10f12521463154d2faa58aeade2be5bd511d51e25bc5cd7d2a2abaf22ae3c45d4a6a5243452cab0c52522a286a221ba434435414bc55c1bc8d354b3) (br 119 (pk 7 14 0x50850a2a11e454534baaba608a4a4211e1829096a1aa4bc888ba8d3534c517515119a32269cc1534979f63462ea5451d0a51aa31460a9abc8bc8bda9632eb4ab61820c15357b01f32c83abe14d5ec47c659075a428c314f119a14663aa2b98948bd878ad28e93d0668789a62ea454c15ec66cd1ad2a686a94b5e57f08e9aa1a29e84791d15d454872425e56f) (pk 8 15 0xc10baa3a5356d047a9a2ba83830aaf9aaab88eade698ab95d4641e42348c91631c74c8394a11d22cb52cc5a4a89411070591a61211e5b31ba31cd516aaeace2ea5444a55d0750d32a26a89794a8e85d51d2d5790a31a611e5e54b0deb4634d692ae2f2ba95108b2a215f2ae544b3a9a6581bc591ba8382847903cace90894a926aaba62815f5fcd5574354d34f45845754d0ae8fe0cb22cc55d428cbaaa286825d510672d255c3157515719a0f263aa26a8ae86a98e0795446299a157354b53740e2af86a90d544d91692ba157534ae94217aba84651d294464cd11d2d49e8389b2609f62da3565d47898a18a31c31d6754434c434c50d91724355144447411678890aea5448e98a3750704aa3a17231c9e94a0b9234b517f2c231d15304e7))) (br 182 (br 114 (pk 7 13 0x870f22a42a56f504574a485a541292ba9aa1aa1795bc86ad2232ae83694b1795d45e4baadea89494441672de5cd695045a4b7aa22fa545494bc15f454ca8ab5a41a345569624bc9490b38b35a4a49e20d323cb38b31692eac48b4975524bc95135425e08e34462946b48bcaa286a9a1aa444355510d35241aa6694b46557) (br 110 (pk 5 8 0x23a5442eaa585aabac4867cbdaba332ab888888aaeba9515243c519) (br 115 (pk 6 10 0x549510d108f315110bd1da2a22969e94a2a2b28b516118e8a98218208a2cc3c54d52d5719910d1492825aaea4542ce638b922a6085c9675452f04f1514bc5882cd694f507) (br 120 (pk 7 14 0xca8a93025e54d11d5049487d9413341815745753d2925042c5295d4ab85d53d41c1c48c9491491495c53d2526096a0be2f27787691d21a608a0a0e5285d55d0cb14619aaba9a29a8698a2ba29a6385d54d2f21166294606e544ab8534a10c72cd29161504cd071167464bc8bca82a58332e7aea5fcb08bf9611bd1a6a6823d4d252505755a45d4a69410b52cd4b4f4d5) (pk 8 15 0x60a5e166314a6835511524cd09eb02a58549790a35ec28c284a918220e3546099acc894a9a05a30434ccd1aa31cb0a92474172182c4a7a07aa685c8cd12f2a54152d75069b325e42526aabe1462d5070a58fb1fc02cd3050a520e2c4991305750b5524166285292822c257d49334122948cd3155d03d2ba3045c8608b3a0e25e6295215718e31e66d6f2c2434a95d431ccd17b525511ab0935ec3355d17354428d4b11d0fb35415f2954d33429abda2a12f5ed512ba1152e46aaea17965d4b19c2b4658d317922a518ba92f2d43144bc8f252668fe29634a5ed5d17331ea88bda5217354413cc49aa4a54d73c4a4695111755e473c66a9a2f273d2f1792c25355b15139e2d297ae634eaf98e13d69445441ccd2962a252c94aea439795bcef))))) (br 119 (pk 8 14 0x31caf8ad94d199594595155ec18eb0823d4d0a95945e5614857500f9aa1269781b99631e1aabd97328c3c434c584cd16128cd517f23c670cba5e1e25180d8c532c7f0671563c44f0b947c146bd92f31d691af17573c3c4518664a32f2ba86a99abf85352119a3525e5755ec19c5d4c757d5d17d1aa31c1f6aeb22386575790d50cd41c65abe1e2156ba8cd5cd5100c9463c441ccd1610d55a53d1652a20d61523345a98a5e5614842a2518c70d5484bc9735d56f) (pk 8 14 0x25e2c255ccb0549962a25186994137428ccd5d41425485eaba6088c8cbaea2c29786596127a6096a15168ca094a1ba2c24f4d11792ae5a46caa20cd5a455d611612aea8a3223229a908cd2a24f46e9a66a82a45289e96a60868866aa22a28c9aa11a31433551374fb062911574a082844f18a345510128354a12d431c6a99a305570c72c22be5eccd0d53055d12f02f33551524574a48658fe0ce33457cc1234891510fe314b90c709e9615d406d512b45942e4a530455d07050a96142a8a222a2a095276869855cd32a2464c10a70ad2326086296ab08445992ea2c26995113d095242ae8baac2609722c25442945a982788628bda42574a8a1a07946456cd30ce2a2484a5aae0a959d2f31ce7)))))))) (br 67 (br 207 (br 105 (pk 8 15 0x29a2ae0b6474a691e23a5c9ea11d5d45bcf53b41c29487698e2cc5d4728b323c5ca222822441422da8e91e11a9496a0a1474c101845a8d1932478b616a214530c109514c8b2e406e0362997223cb3052d3d0b9474b511d29a548b1212162669c22522342da574ba966a082e5414f4a68b1109334f108d2820a6036a088f2cc5a878962728504589e26ea0e262162669151ba3d41429496a31c13d0daa088d3d424ccd22a5c82645b15205b0d4b523cf3) (br 112 (pk 7 11 0x7a86e57441d5719616222a72a9a13d62427a45a5e05b424598cb14647ade0793d42d55d0e51eaab8668e553488851996948b688d3562d2b78669290cd565570cd1ca888ab845ad24554d0991620fe518cd5750d07922222a9789793d302454a92e428c978c196f424c7) (pk 8 17 0x2d4106989292928495d0b93345049e8aba624348a9e613d2d4a4866a527a8dd1832624f4296f5ade1893d5692ba20e296989e616a3d43c879a7e32e5f4508cd305573c4504b78b31961890b15a5412b2524ae898aae78884a1a7287aa9a25e26218eae8458949468485199a768458cb0cb2e4949ea23a14b22d4d11d55c45aa58a6aea16aae83348b14a68d6f13155d073c452cad898b2e0f13b5073cc32c1663894d2ae1ea659e22224bc65a1a728fe2ea252504ed1f60c155c5b53d29a2ae534dd0b7a822ae9494d395310e50b521a395292420e552c21ab3ade56cbaa8216d3b54922a8489094129231255ca69e225e534839ba8e9521a730431c7282928e8e522c41982ab827c1f0b923a458b30b3212788424f137472a0e2ba3343b4dd1ca8889e8428b52ea8e85c8f111e0feba9da1753c4dd0a6a7e12eba8c13d4234e532d5f0f50aea3a608789ba0459827a8cd1baa69110dd3cc1824691139519))) (br 217 (br 99 (pk 5 8 0x3c41c4dd1313b44c4ef0951722d4434b13843b423d1101b55c5b8f30254bcb30f31da374d3) (pk 8 14 0x5b47785aa7a13d3bcf50b527a7082eacca7a14b5b4aba627687d95d0d33cc6e84889f96a769570cd1f63755905d48f0ad2ca909da848444ed0d35745a53d08499a34d1516d0478b74fd3d2ba5a9c2b08ab9492421193d498ada19b5d4908a89574c4ed0c107f1754843b4bcaae98a9a060aae7a879a12ae8838f314d25e7a87d9692baac8aca629e9e21c23d46054d05896ab68c48b08d11f69e85e8cd5342f2a69cab48395791f616d1a5091daba81a5310675845355f2b216284a961754f47694d484334848e50cd16a708a6abeae8b49730f5312bc83483d57953476aea2ea32a668334693b56d19313f66d5d55d290b11ca1753b52101a4a93cd5115725e3cc6e8e55642a2798979e22227299a16e0823c479ad21da1da79aa22e61e23cd752f2116d78798ed0cb3958f55d310b096e05c9522cc41ad2978cb0b4a5e166548ca95d335573850d)) (br 227 (br 183 (pk 8 13 0xa72ba39427ced0b94bc4bd410f30b53c4504dd141394205155641ca94846a7a5642d4b10a89021029ea5e172a09c22421028a855cb3ada94883879b1212297a7a34641d5d1692b21a67992f504f51212521225a5411671674a4ab834c83a8233a55cb3a527a8ab9cab6855cf51573955d1512ae25eb08f31728aa1216625e4fcb5007ace16a418b33b4778ab9af04d2ccd31571514bcf147427aa089eb12474ac88eaa21c21e2a887285a972b6a5e4443b4564d1a3aaba6214608528cb715132c3c4988b0a122125b85190938414670ab223ab69a34bc196728528ed151394a316a88865559346ab85b951066a82b69593cd0d) (br 171 (pk 7 12 0x2627892902f19686878a3a3220728f5565895b42b2d3b0a2426151d57cad8ae80f90d10d39432cf101f4fc70d2f5a44545f50d1952ba2a2869e230276ac216e304cc83c4cb182ac8374768c11ca868a88ed2e52f5b59b034cf53c45748a9722ba2e58523a2125648eac2c980f90901f3ec3ec9fb2203e5344c4b900f584788b74bd73) (pk 8 17 0x673062825256d1313945053d0674744542e51d27a41c6588f9de0c1474f158423a28272a1a88822cd11e203e728fb53432a45484a1a16a5c8609613bc4c4b69ca18532a8e9093c4336db8e19ca3c5672e6978b694d27a4547a9673cc59c9e94d0b9475931290d11f69e84bca347403e78a9a25e5344252939441c97897a3a2b69e845a9a908689091f63851560422ab68338688fb454454e11e612a769720ed53425e52a3a29a25e25452a3ab49e223a2da768c2ac21463951106928279a1aa888a806e83b86f38971ab56c196c1abe12e34c13d9b59c1de7887797212eb3b26ae82d4788e54bc394a30e51c2658d31696144549e94d3863868eb263460e568ccb57c21aa69611411412da2d2a6a1a0e107d614bc799935cd3f))) (br 99 (pk 6 10 0xf11da3cc5b8ac91d3bc5742dd1129a55c849c211d0e4978ab9e635652cab9412127086ad5f3bc930e116e0e15ccef28c3267788f16e3ccd3) (br 171 (pk 8 12 0x15954452cac92f18f1494bca314b32ce5037b1e292cb8709967684bce117908b544ed2e419aa884aa2a11e5442ba8eaea2ba23d0908d484ed0ed3cc6eac2151474424dd1e6394474cd16d29a978b095f2a2146848ad9e6908798669c225e57ce55650d1510a55b416a0e2ba85caa26581fd7528c2d4585752ba60a3a0c15845d5510e54645b5492ba848574c1121296182395190595b4cb3d4f10b11e22be0cd93ebaada7682ea659e27a8a58f5384574ba95939529) (br 185 (pk 6 10 0x16ab39963cc2cacba5e64c1df1fcf50b519325e78a3a455750f30cb4bc22d6711d1ca20c1de788e132c21acb8f14bddf5a42d2fd8fda121df5a56d3021e21e686ab2a884256908e959434474f1544a3) (pk 8 16 0x5945e4b09c22c28489e847ac28e860878a3a172b689fb020fe07f47507222cb851b1e0a329a4745b55d2ea8392f04f1072daae88e96d52ca8878a5ef383edc325c41cb087a91d62423a32d975d43c5510d3296545af08495221270878aa2978c494d0869c297897aa2acb6e11d5645a52f0b51e225e848534f14758930a32abaa7ecdace11e0c66588e89ea0e27a88b2e1c323d8f1211755b44a5976ac2a25b86248f1512d25ba9a091564b69694442d43940d27091d5a54d169584a89962f2838ca90729a90b46af8c08b08b29e6848ac9ca23a172584a6b029085a91d2ca14207f34d293d47291110d3cc434778849e6b0ad22120fa5c88f21a2da2ca84890a3ab3aea5755b0a89da2ba23ab49c227a47478d3f11d3b46eac21da3947a94d0f55d52911d19641c4749ea5e0d14754d3c593))))))) (br 207 (br 47 (br 114 (pk 8 14 0x434a083792f1b352cab08f0ed922558a090728cad1071aa282b693d25e5a8a696f0a0af65bcab81bc5973c8f9aa1575650d06a8de559662de3c45bd3d21a1e24a5750e12f2ab94d14b1575bced4c408f1e4b31492ba5d4a32ae2da52498a0e0a596f5b5410ed4c42ccaba9297a1208b3b4445411aa29a4bc4bd411aa20e6e95629a444ab96629a2128395a668468b6a5e11a4bc9312f2f4294cb05d25e598b795a11a5045044699611aa692f2ac0ba659574a4f5) (br 186 (pk 7 11 0x3c92f0ab21a6e8459ce252798558cb1e6788568a6a5e25e3cd4133455c7998e1e2292768a50ed474a30a6bc644422d5705307f22d0707105d474cb1e6af82f2b494106ea5e7da3a2821667384291d3ec8a9723b423a7699a14125e76915424a9) (br 132 (pk 7 10 0xcd384334ab00f292292b695d22c2ba1b8949e23b44551928c3d431c2cc6399a48406e709466aaae1412d46a83848b47411a384d557457cae81e4b519ab69ea838434f11492a4708ed0dd157292768d55b42de5256d3d43d5154bc5f428c66aba07f2525a8949ea2526aada4545755f115464f3) (pk 8 17 0x9e91d13129256557086a620a65042a4fb4756908d232908418bf9573eccd06a9413842da7d8f3334156889074755d07096a11d4455d45429a1c28392f20c5fc19a47a221ea799662de3c45046a92f2d4454a932c5348e85aad24540b30dce1574a36ac2ac658b90b53545fc979f639c4bcf116d066885385110cd3550d0b320e0de6aa7a21a798474e15341b23c5411994f427a6688392f3c4949da5e4a6a960ed6645257d14935428c6c8cd1795650d0669da9488ea9aab814a788ed19a549194842446c8851aa06e20e1426aada464cd0992223cc428799aa5c8478669aa146354ab0952e4474bc88ea222f22ce41dcf079374d52d4e15742346acf10f35741b21b81b9aa8c8ae8d592f2d4e13d48b)))) (br 112 (br 166 (pk 7 11 0xc08b498113272822cd506aa7e8a8434b315a6c81f4d533438e6a8b13955d0c502386e8a8498b310a05311c379460b320eb495d22ce501b8e73948a9526882b4e51521666692f3b40935742ba599166a92934c146ae8354b334cc7) (br 151 (pk 6 10 0x2f211f6957b0b6ab2a588a91d27a22a2128eb321f650484a1a27a22a60d0931c31d795a41667289895943422d1d22a4f56f0b6a1a4541e51d0c752557) (pk 8 18 0x34c790372d4668359560b514c6992616a07e6c93d19a458424370473341a25251d27a23a66916478cc837a7e0f2564575492528488e829ababc88b28c1e42d4e513f2cc3349f94b27a172ae91601f39dcf0479aa2ce3351d0ac8a68a82988eace9f845ade08b5754b69c1aa2ce52ca49694749e96a2d25488e8aea7a6c815a2cd5d47423cd53341e42e4b34557f08e9562ba45b261662ac5a4c522a2da6a81b8ccaba5a44c4aeade8e8c728d11023a221aa6c8a906a946729962620ad52c5f569504504ed1090a0b32425690cd5251d0d91ca0d539468cb55a53d1992824241a48eade10922c1b4ad068a3a5a9aa13d354334c08d147459cc1a825584f4b52e416a9e86a99a94aba838a48be858a522125f4694bca526aaba18e6e8ed0a90373350d0869ca3b5310b51b23345f463a9230a604bf97d0c72c41aa8388498e66aba8e87455d45557))) (br 152 (pk 7 14 0x3c42d46eaea1f61727699a0b93b44bcdd4244445352f1ba2b44bccb3944bc5b494aae5342f4609ce0e75d4d91413cc668435573748489795729a729520b539ca6822d694746e8535793943127894d12f394664728cd55c19aa6a4276817ab683356d55ced0a537425e769ca8498a2fe1ce1e202eb79ca838668ed3cc5345bced0f14745c8cd55cd3) (br 132 (pk 7 12 0x518558a35fc28c5883eaeaa48ba9212927685192137425c14cb3b261ba5246b4a49dabf9a6464464744598aca3a434f10c53745e45752908f166908608cb9aaa49da2b2119355490b11aa949caab8598388c50ae99a09f314a34a4a49413b42c46a82ccd3504e541c5b465c8e8728ed5b5490a95052f14b0a92c43b42e4568a357428d6d0b912e699aa0b10ad3555d4848c82cd6d0d55742a57550417f3544bca11192cd59454f3) (pk 8 13 0xae9491493046e8d91571967882f4e71490c7574909da0b532cf11b23f876863aae1e23454d0b5282344cb0fb1da609522f2182ab95d0d514aa68d90c10d11b26a9ce29a6ea3216a1524585748f07d31cc10ccaba768909ba628a58599ce1ba15914cb318278831ce704a96678aae076839a62824842cce70c1314242628d943434d150839a69e85892f04995207d1e4c523214125cd339c23c5655725e25e789f68e8bc8a0952182629da5c83948b1ba27c11cb108b3543551d0f11aa25e8e96a0374445b52f0373cd410d525e5340e29e8b35241a4a68d54a43cc97a821525042ac6a8c75251d3b4474788238ed1aabf88e8d50d531d570d927e55d2f3eccd))))) (br 99 (pk 6 11 0x7982d91e0e723cfb0f329c2a45b85b8ed4c40f26a9c23785b86a8b513e3b4cd0ef4c41e4e107096e3787786696e57cb39f641819c19ce164c0f2334e12dcab) (br 171 (pk 7 13 0x5a91e0de6a8339e21e63c44bce1434564909ba2da484ed0538f21667699a35eae81fd6d1b216629ccd16e0b332c768cd2a57505b4ed474988f519929622a979c20d5384869b20b53842eab69da2da3555d3344c49488a8a6a1a334e1086a3a768dd2a48b05ca1a17270822cd521a6c8ac8a6a5e788788788d53b4cd5442baa580dc8f4bc1da2baa591e05b23c7a8de598708a59752ba335290b525e334d522ce5) (br 63 (pk 7 11 0x475210375a406e9091d5d40ef2a4afa421964bc79ad2458979ca1ce2a2708598ab05922d1d08b3d4594a89cabc822d2f05cb62668458c795623a7888eac24a54b045a3a3d5213b457c19d7b1af11ec983748b5fc0ba7a8729c2474cb0f52dc79aba1562fe5ec8f1b72a2978548b52dcfb) (pk 8 14 0xa5835a422b22c23c52129611652cf5159395790f12a21aa909da2f61e6af9af0a71563945848b5fd5d1bb0792ba5d4bdafe7d84a4b0afe332c18c1a9619a47498aa20b90b6a52559aa2dc60cf32960a95846aaa2e18948559f6156548489cabd87d87d8d10d14755107091d6643ccf12c2ae9b215d59c5383555d19aac8f526290b9e0f52521c28694e16a35877d310e52dc3396606a9c22a28e8f532c03e8e854aea06e3c5511ca8381e4370cd3947a96e1ea195394d10f523abc8a89213b4672ac16c3343c4672ac8307798f2be4bc21aac80f9ea6888387a9e62623852f5e569054a3a334ac84bd1d3c414e5a4f14c486aa22be60cb397952c8b054a3a2d4161214598b706a916a8b065ed2f3edb7)))))))))

set_option maxHeartbeats 0 in
private theorem part2 : ClosedState 279 (0xa0000300000402000000000000000000000000, 0x2042412012490010000000000000000000000000) :=
  br 119 (br 143 (pk 8 14 0x2c25645f45d5594e44e54909f17d28c5d4af8baa9a5f458cb6b0e3b8535150ab8f2275451995b54719f19e1ea608df28e2dac390e17f5345651505d5590a351d4d22428e4799e09626ca531c5645d54506f0aca2acb94721c684a39591463b8ba8a6ab21122b2a8827889284a52fa0662c64888903113228e294891dccf31cab033d634e4a482048716551c595571472aeb8a8a1632ea678ab8c7455592d54b05a82ea3c98e67a7205ca8e10e10e63ae6678baaeea28b694519aa684e56d39457c5ac21d5f33c63cafa9aa8a8218233c52ca882dd3955d4d0a5066aaea6ab25dc0bcab803872aae274a51cf1476dcbb8a88729513342dc2dd39275575340f2508a51732ee0daa39572d4cf514fb) (br 138 (br 155 (pk 8 13 0x10c2ca928bca6a4f45f49aaa2b184e8bb80f96a16e668b485a9726fac603f58d5151405e294728b518e748b296117d544b917731e2425358734e2fa29a508b567d7953c2e2a78b885f8a116abc8c58c55a5636fc10c534a111a0f22942948d14266867c17d5762c2857b14f60cbb94628a294c703a8f257c57cb4ae20b24c96a498a89751510b55e457d390cd16ab48860c6594b89690435454515f5dd971690a885aaf6748ba8c55a54f0cd28a5d431d695dd47) (pk 8 16 0xcf58c9a863455c8b4e55905cad22d23a571169272b68d18e95653d060b0e58c4d48b1691392fa4d5872c6438528ac939274c753c342a28beada57c06ec59755641cc218cf0d65d45d4608399463baee0ee0d6b18c1aee306b6b0e1c312129ac5833aea67aae0c55b4a295951c3f452852ab25141aca296d1215a5831752b2a384e48717b23ccf31c13c65ca306b61c4d4c38c1821a6a565970d64386756928a565470e92d26fc5654719e639560a526ac184399e03c8b95f4c785ca6a2642f221ab243b2e1711dc90961272c3867aae29e14aac8ac93a638b496d2b2a396aa5849833a0e1260e6a8b0e30ebb87e8488a68ee49819a49b0ebba9e17a5c428ccf55c5342dc67074a7a5344d4528bb97927472a9e2a21265e54d27a6682fab4a9a4f4395395b58716d0ee2dcdf0219fa79c67aaeaf8a29870d155d730370791ca438a883b835a9e172b68a6aeec1b0e1161dd5752cbf)) (br 144 (pk 8 14 0x14b58c5240ce5facaa783c86395631a5f45f463977524f11427a852c5c4af83c98e2ad4f5a452c4e8cd56419ab4aa29280fc6329214931d771472ae31c2b46697d5dcf10c728e55c334beaeea5a8a24a5d416b5f4ba9653d4aca920f54dd511630338b898e09d31d7724c5dcb295165d375143c4b289bab2544b4a8e8381b46b13a1375648d04ea6e2d213aaca4a508358c728e28e5f4a13f409ea582189d564a783a9493f4b53044941443c94a1712b258d45046ab29294206a4e4264164bbab29296a0f551c22d0718e5589282d5455dc3c462d4b55cbf06d18231c2a25099a2d55f33c58c5dc12c52ac619ab4b060a50a55a5630b493958c5d55957c9309d03797b5a54f28a18aaca8e14722c22c66863aeaaf99e32261c61cbbb0628a2ee6755951c204ab9472ee67a9620e1952744a45299a16e519260cd22ccf2fd4d) (br 146 (br 103 (pk 7 12 0xb55b40dc72ab2a58174aca963ed450f10913ed510a59462ac52cc10ab58d771690a1156a28b192208b514a899a2a260858d412d5070cd1292b26086681b46727c4989114b28cf109311628cbf048b320ce5b4c13ec514ac96308f5e4b555c144304a894616d52c23d6314b54419c4a452a966094203321c23c932d4304a88772acc7) (br 73 (pk 7 11 0x2c69b8b715f2e2ab8358b531c664ab89b95f58c4a4a795f395770f115f58c3c494a8a2be55c58d370fb19c16aaf98eb489b95f2d2a894a15927428c668f1129395570ab9cab48af8508c79f63c4b495f55d5115716eb1858ca131d4d0492d62d2af89113703d151294f131c54458d452742dab49452d507) (pk 8 14 0x1511822fa4e815848aa2274a29420fa2c6a693d3c42c69e94b28a5a862ccfad22d2a58a8abe1853045642959f5a5634dc4dc5455f41c58c4a45ea962a217a2d56957c296608728c129eb48274875157715f2d21eaa885fa8a83b5615151414aa582ac8916a729515a42f2608654a52fab4ac62ca5b45b4b094d14aa28a68a094d4d44dca558c28a72963182534504a294d26e52ad2bb857d6313751426eb1aa25b85a94d05b4b5504a6ad21225b4304b6ad2a8a0ec19570431795b46655915f1370b56f457d3d5640bc62d4b5b457c6f53753c62ad208732a05d10d8f2e2b496b0b509d5dd5916e09d10ca55142dc564c102f2d62beac8b72da315695445b4ac9451372bea8a0e13a5442d4788ac9f6608448fb1e22d56955d97))) (pk 4 6 0xa38a6ab216b5a45a4cd18e27545))))) (br 91 (br 122 (pk 8 12 0x5b4544a296641c15eb19fa0a247c9a8275255dc1cc4f49d41cd90d953416d4a54500c49d47cd90a293a2c6294d9146848fd25c28a668b79462ee52858cd915e8386ca9a0a33644a44a4af41c364a512526a4e43649ca7a608ba9391b2a694221218a90945109242b184248d1515245d55927a53494a8e1822e44a4a118a4992e9b8a8850a8a02930aa89122ee182a6a720753045197203618e10e4ea0e2b20366c81941b334890d922c5183e94a26a4f4c15bc31c458af087274334890af942598a89820fd2cc9724d0f) (br 111 (pk 8 16 0x504a48baa9a16662c2fd1b2e6b489cace544124525870cd09b244bf0b343c2fcb544c2a29b8544a4ad24545997e8484590f2e64dc2d2c593703726e62acea28488448b322c4b81a87e9662844ba820a2af82fc9101518a2fc5086292ea28c74dc1125f89743c282de96ab188a80daa24d4a48315150c529459a8a01b51406cd958c62c60ab2091424b1a522d20364a56308a85ea29422b22b29e850aa252406d4507702f5a44dd290b488e1b23f42f57cb309d12228ca50848360369e9630870c627ab4ab203618ab4a8a8a97e03611a8694501b2844345a4bf142528036248fd1b25f83f42f284b350446c2fc2749b2942d24d9822c62beac945454b502a91609522c2f01e494966458872fd0f5bc60c5157125213a5b48697325c342a29661755154d47c26c0cc9494a212434b391f25c28a4b9292cc25ca091526a0b22d2cb8bd828ade59d83179346042cbae239e6fcd1a9aa28a69a332e5bd594dd47) (br 116 (br 125 (pk 6 8 0xd583caa21227281e55114d3951f09111a848a69592a247c29492a120f21768f949514cd1390155149e8224770bb1e4a510925cb5) (pk 8 15 0x204cd0cd0932cc8b0b492151c5348a92657831d6309494d21a4a8c50252c64249491e5d82ccc524c4d45349ea8aa392e0a298ea88484c758c44c515212bca10e519a29a6c8728a69b20afad286a1220e0e525424caf09541d4d51497057849a9aa289294d364a1504104054c3ad2306524b88af2525288493928a4b857ac607d5c41dd3541c06c478a511215e51d15025a8a4f49a88716f22c948bdac683a6e049ae29a949049a1a21ab78b2a7226ab1a821715a45c5154f42de8692513d6144f44f56f5a443458d3d4555957cb505449128a66822d6328a5a8ac94501b504a483a9075ec2924d94110736472aa21229a8c503c8360f2338b302f22d5f12128a3952904886e52ade20e12c2f8a89571ca1caa689494d20ea08e60730dc41d872ae2425152922c0ea1b872a9a1b23c92925c930e50de19a2d46304725c514a88a28d95bd4147cbf)) (pk 8 14 0xaf8a521a1764791f02446cace1b2afa3e658688fd11f364b30b314723c5b51f21a5c85d8b305f09aa1215ea2a8e0fa23c869764ba6e0970d44548f21a2cc2746c84ea2a2956f0b309c9491675447301b1fa3645c8c64b81b8b31512be4ba828f81b92521a0328e64889d10d2e4970d123e13a47a2a12e599265f8af8a3ad208124c5dd1f2fc0bc57d1f0612fca51825a86f56309151406e4b8b35a4504a28cb0ea434b90ac9292742cd1512929425459982b785f80ac032be2ae2f6af8972e4b324d0f07914612a23c9d09ba8a55c5654d0470751f41c4bf11f0c2479222d41e49d0a6aea4e42ed6929221a8488dab24a87e9291472ae4a4932e497094aee2725654d08127403c3c847c791dc56976528438931571264e80e88f92a04b47c9d07e8961fa499724b9661492720fa598b95b424c4f5290bb53559304fb)))) (br 126 (br 114 (pk 8 13 0x2cd4105047758d4d0b314a25c5b44b9bea58265851955a45a5411412d2a6a9e51c2cca78c194f25c52494aae59cb7a360ccace53c2e56d4e45b549191172595291492522a2578a30d915f5249492e2e42744a96600e2e425d29097524a894a5f82658514b4a42cd492d51f08d8ab8b5172295692fd1314d22629aa2829a4897ebb8b49290472fc6faae28214524d290ab0812bc51860926b48a89352e487165132102b48b905f9b22e56d0bf1452e49325d0f) (br 111 (br 163 (pk 4 6 0x14529229a53ca2ad22daa08a28b48b95b54b) (br 143 (pk 7 11 0xa353ca68b1973332a284d54f163515510abada17e2ad631872c60eeb696b53c274b1a8a18e13aa284caaeb9a722e25acb68ab96f5154909c9491495b4a29512524b85083b98e2da4b9660d65442cab196d4e4594a296d524dd06f16d1dc374c716d25c5b5575354b) (pk 8 19 0xbf0359bab58578b514d6f4d1ac634e16a5a46b53c0da86a961025c8545692922a28aade29e44c29ab19136fc6544a42654127a4556314944d6f1dc4e444c0bca31492ac534afa2a21ca11132d44c8b19450da44c9514a06f11c9c9490a48de2924093a0791ac10c71d630471e4732541cc992cc1ba1786e88e0d6558a496a14aa59360d64540bca314a06b374b30438d65a8ee0d6a798e21e2ac1bcbf13d169504a89450dea725a5832426e81e49513a142338991721451ad132425982cc8b09d31ca50c28dd2d2a2890aa2b7ace2421ba8784d50f2524845d5152d208743cb495f5456f55c2daa881e43b53ca58374b30eeb384580d8af96a52c7755c2be2180da1a102908b78ab2be8a90ecb826aab94b43c05f43d5714157ca5ada10f55ca5a8a2fa4840ed5f12152ca08af94b5a54f00da1e48434e5992152c1ea0dabe28a5a45c92159c4e4af817c434854f60c97))) (br 110 (br 180 (pk 8 16 0x25cbf28c52432aa68f20a3204036a68f2a284b857c7903c8de51d6721a5784b9763492a1075144098a0d24e45351309353c0691650d2a250595040b0605e2924354d24c21aa6a8e0ce51c51c7927c5456f5b452451d4d1492ad450278860864a8870a2ad606958ca292a0554341553921c6b16d0b6b0e2da51573534438ab51caf16f0a3be2a692108d2bc5350f28c29aa38349070193144a9495141e4a388790d27d6d25ca103586894f4844fa9a29ea89490694f41f56d30414620e498a15049e81ba922829c96a0930bb0951ac7702151caf0af16a5f8168b8816abe3c8690508d64f83492a2044d98e28a06e8790d0b887e9092e09b31c5f8972aca5) (br 156 (pk 8 13 0x1462ec4e8a595129a2daa79450555dc7707755c09311d570bb2be5ac1ac5dace43a1e18a59c19c438aba3e59c9d017ace0f2544908ee5184c8870791323b96a5f85acb18bfabe072295671ac5d8930750862ce4f46b17606a2ec358a34d457c8789e97e2cc9321c44c0ec5055f5dc534aface076628750515770991d51f18a65cab0439225d8ee578a89652ce48459cb295147c26423ea68cc8cca1abeabe37a4856753c53429a0eace3322bca0acaa285a8a513a21a50852857942274690a15056d25c2c65b4529450210695f452a9a2fa544a68c18d29a82487d10e2c6498750230ea4eb420934354128429a878bfabe48457c7711353c11d6714d10e29a16ab296d57d1f1e42fa4a9a229e21a44c5150f24c1dc0c23b81092621d631735151f264c7) (pk 8 16 0x6655707d11f2947aa9e0a559c55cb3821a1eba8108bf46c19c2fd1b28c52c878b30a11663096731c20e259471265784b84faae166639470b78f2b385f8c24e81e5a707928c28c6b0cb91f55c5cd470c88d6b393acca8a1ea0c6b18318b9acea29474f452c53d5703bb4631c83ac607a3142ce578d62ae59ca393a2ae51c638b1a0e30a8aa68b38b2ad65bc59cb7b222d6be85f83b83588f97e839672bc2ded49072ce47cc758c5f433251a6a09aa96d4a2aa7aa206b2ac51c10c3b94f28e638bf46c44ca5859c7716f2d41844998eb1a1aa08a085b541166638a297e30e5d4be8a697155c2eebe96f2ae3065d455d712caa5a8a8f90703189762c2cd852ea17757d4f48549))) (br 122 (pk 8 18 0x15e4984594aa68b5a8a0991735354514d4e513062b0a14abe8ab9494e52113d46c5acb2824c4d80f93a2e657942b18508359562cc2654d063a9a9ca26a083b8a89423c425250a361421325149c92925c4e4558b8850a524e497534594c147d4b17d14d2841a41acaba9a4a857c792de58c1a4bba9609728545145535350b1942166688a692aa084b9571630b32ce578a309325d45023d65142b196f08d107274b329615e528a314b25d41141047a0eb1840a8a55d3d0432ce31452d411835e458c93534991070c1ac65bc8f047a0e08f60c4998e52cb31512964b83792a12aa6847824d4157c60caf8284a55c460aa215f6cd4d2ae9e8544c114b5dcab8545715353536441c4b94b06755c2e2a8a7a0551264ba8a5c8a2957068aca5b42ca59a8a52cabaee16552c594b3aa255d8516d09718e6849aabe06b31d732ae10e31c5146b59d4d4e50f) (pk 8 16 0xbe4984996625c1024b8d0a9a07913a4b94a09f5c427d4d2a2a38a79514d425c5b58f1794d4d0a728f82fd5714b1572cea692e26a09d25d415dd0f04a5215341265fa925040be498a5835a9a1268d94a077294af0a114b2824d4a543c14d4844d94a63887852d0f4a49a98213628460c314654a124c6145099129529129049a9a5a4bf1369e84889914a26c68a8227a31e508a55450758c58cb785d94a17e4982856951c2fd6b29205d2d618e5ac930c714d5a48126a8381e4b8a525a419d392940744e53525c12c41c9326a25c1268389724441c9a80d9264e49906106d24ca52fc55c55ca505909114a27d290a15a50716725cc50992725a4d143d450a4831ca517e63c5a5475352153c1421472654d0bf13252af23641b44685348b14629a578c728452ad216b41d490b4abe2d2524c10a3ad2a6a7a2e628a688b49452fd4114f2ae59c14a31d675353944cf1))))) (br 98 (br 111 (br 163 (pk 6 10 0x2d24b82bc6b1c72e661ca309f26c08e598de07928a455591215248489925cdd0790de4a42845c92925c1b4514545094546b13512929aac84c81bc8d25d452cd37) (br 155 (pk 8 18 0xa514218c5a46c9251422bc369291211e44304b85e21a5156902f4541e54d1214a48b14614a0a525cb914212124a544a51213741e4971422125156910c5a4a6a524d8545251514d44946cd5126ab1821a8a1b2a797e05e2d25255f06753cb3a26296252b186c8a55148996605e07910c5084e8a33742d23c8811422e45192e4d8374431834545a5250bc85e9a89c892aa25249aa1205e2e605eb88b9ad246a8a2fa7a8a4a5214a1e45083c9baac8ee10928a4b85650d28a3b8a59592be33966cb80bd5128a0bf0bc10d0d0bf136a2ad215710c0bd5145413a4d8a33740ee4c9290b48ce1dc792cd6f04f9024d4ac84f83795928c514ac9352bcdd1631695345842857917d4e54f14508b15eb1821a9ea884d5571355456f454264878dd08b23437446a2627224a849591e4565292cc6b) (pk 8 14 0x58c5c56d0072daa48b1a9a11511c90969146a7809c5654d28a3b8058d604e51451509132518264772cd670a304315f2e63b9675bc10d9723e33d5703182a94a0a368c908f20f21d4a14e4484a288a8afa42678b39571672aeb9a3eac84d51f2422ae5cd4552419eab88aaa2122a4851895136a2a120792948494517328c599324b89089c9210a5424dd0179ba0a10bd870868a21ba2cc750b326494b2e2925b4a69290b33064a59747c3744844850969ccf25c5d4484848848d66eaaea58a493522a0d65448a840ad25bc94ada22a272a586c9695345352958c454244dd2d22954f04c8ee14526405e33b065980bc671695456f0b347d670b30219661366e89497b1dd6f0b59ba1dc5989b47d5706e886135424b1b0e53c4a56701d00e9224858709955c564265452aeb9894894aaea5a3e4b97e14a13205e4e9660dd7eccbaae05e05e4d4a292965c58cbf25d0f))) (br 122 (pk 8 13 0x1dc52521049147484970ac89f12e2f2212acafaa29351292b22beb18d95342745c456a8aa8a0e1460f257caf14a2f415e94a0e484cf09d1322843654d1771420f228497166272a695e0a325c1e4a10af1467899ea58b39512fa28442410494a8e23c9729a0a15d45944eaa22b22bc6c84c8acaa24ea8a15f2e2a88a8ab29a94d16529a94a0e9b8478678932bc284a30a125c4e84e84eaa29a84d4b893a4c8b914d2f2544d904c8b95142ca6caa29085189f15e0ce13e2bd4d29411cb31452ae614d0849a9a4b85dd672ae25ccf4e50f) (br 116 (br 87 (pk 8 17 0x2c65653914b17d2ce0da8fa725441ac59cf11ba2aca58a5aa257c24c25cf10a53754f28e90a9a0fa5342ee9b84dcad41c52d291472964dca8a9a129534973c447c2044888b1265694d2525f81f4792ac26eca89bafa51c18c60d3728e52c9516532a4f860c3925c499590590792d25449514b4854d077242294ab09b9260e24bae26ea8a17e544534b88b8ae6a289ca262b21594dc6d0632442b5454253503ea9e5344855104706d17aa583c95917aa8a122fa5640daa69692fc534ab51409aa681e91a05da9eb485c54d514a892e78a4a2be5c43e8a7951534494a68a6a72242a891a2424d45f539090a7209353d695345a448aa20b489a408910632a256a8a20eac97e121234ab0ac8da48463cac8e89595449137515) (pk 7 14 0x9093528a29a8a8565151612e228ab495904d4941052123ea68928a6a6a5e97e1594542fd4541c5f45f8ab0bf3742fc4895a08395a2945589f0bf25ca3a422d289a9a20e234558bd4d42fa36a4a7881f8ab0534844e4a290914d544fb097097097424dd27c478a692904a4975149a9e229a514ab0b88ab514a695115127cdd41cbb)) (br 110 (pk 7 14 0x2d2c28b58ab19e2c6bea720b2ac812e468f2285710b8a6e1425583699e0425d4aca729089b82ad5948549067ab2524810908b20b495e15ea2963024a9ec6850aea0b24ea42ac82354514a544ac8048a7ab29082bc692f5391212b2a4a9a4d42a24889d0994241e4274a11329c8a89392121324e93e0f22644e44c93e8788d90933cfb) (br 120 (br 154 (pk 6 11 0x4b80c94d4e4585250bb97e55ca384e92e0b8a6e4695f2b22442449d41c41cbd0710ac8e2468115492b2488bd33d09) (br 146 (pk 7 14 0xb8afa52ca88aba9a1161672bc3457714a25d4d05953c29a34b7a29a1b42bc5599e294306349372aeb889758c1f46554d54569151034ac62e690a9a274d91450d12d658d692e2948b085e46d5f41e43889114a56867aae0a53454b057ae22e25689d54509) (pk 8 13 0x52454418d372c6b484256968418cb19511512ac2ac4b8a52bc524b192133d590a52d60e2695590bb8e2b4a521852941a44dcd91715650708791a2c68499ec684582fc7925c17e4b9220e212e2ad631772bc8d02cad22ee55d3943c2fd130b891a15e25c6882c902285691672de5cc5d8af14725cb1ab206d2957941d7d0232264849483197e2d24a50f0752e22e21b4126579a21c448a122e2b48b8851cd15a45cd634a5072b44a409c4b849ac653cbf0431295dcab8a5a8e678408b394a14a498b395e29e0da498bb25c5a4c394b51c5646557717755c2841e4a557ca594733d211452c215f655590de975565691751755a46f4ba9470baab22eea3ae6a281bda114a2e6acac694a0e2525e42eed29715a4b09571575442c26c8358d08d097b614931a12952958d0f1372ae0da4f8528932ee55cbf1672bc2be948b9ab217624459cb998d2bd6941c25257857ad255d4744d4d))) (pk 6 11 0x50b4a2cc4e850a6a0b093a5d5452964e46f49caa2a685448d14d2849f1570ee24c1dcb313503724c2a25654509d4d51f25cbf09f14b29a5a49c92e5450f)))))) (br 77 (br 111 (br 163 (pk 8 14 0x14a0ea55c9707565c4354f03708930655ad20849ea236b6b2e22a2d286a9ec385645f212514484134909420ab25cb321acbae616f4242954511b1baa88a286ea122da86ad2a08bc8cbad2242ba89d14d3d451509141179534a4a9e2129a84247ab2a534d3859b2e53c1a4a6b4612a3d4a294f60c2f2c3b66a8a6e0dd424265512422129a825cb911f61465cdd514564b6884a8ab486c9592a212e518acb560baa1ab6ad2a6a9632e5043d5371875b529) (br 143 (pk 5 6 0x52b0a14a65d4515717d61d4d0c39215355102d4772cc2cc9a8a5aa24b8c397318752c5b55153541) (br 53 (pk 8 14 0x5a46d24226a5a81e4425210da2124888494644cdd16329e5b4455352d4770c1115151424dd0c12422b2272525093747906e89a29e3c9561122423c96a135374b794f44c2bea5a52638b782d44757ca583796f0a496aafa260de342a5a52ab8a48f517551417c505af58c5f54f07a90233ebeade0b4a7a4e4a0ac62c6a7831a12af8a68dd13a1093d418c3e9752de8a94d5f55110d151454304f51632ea544a68c153c545450470ab2cc60a129a8d98c6a6a34629a5a58b5442bed09695bd5916106f5a461d6514f16551535084ad2af8afb7e2ca346af89a99f34673d7b5bd1316f0c1166af9594a537) (br 183 (pk 7 13 0x36a093d0dd13d5a55916a06711c9d0a313a34658d7d18b5655117d5ec036868a49592125e49d4d4284454b50b537430e178b5364770ab0433745a53703e886be8a50ab0bc1f5350dd16a3b98e3464d46dd7b0a88360925080d96aaf806cb98be1bcdd01b15f5a46ea960364a462c372fd570dd16956437541065c435654b0ab12152c284bf54437424a21863a1a4482193aaf810c9d09d2fc810de4d487) (pk 8 13 0x2fcc385258753c25c535875cc5a54b0510994dcc38a292124aa784854d2d2a5aa21ba2d44b8bf0a52ac05c408a50ee53c9498e29e32a4f57511b141425691b7544b1a6eaf85588494b2a258c1f4b54dca280e89f31d35040b0e18e61d630a530ea584ba9e0b3424b6831d8b58c52ca08dd53d510771092d206e2d4a7aea236a8825cb958d3757c19c4b8c74d42f15130e14245852c9f15105d2b2b4abe4d46717317c2b2508dd16a3b8869150a15a42842cc95514285210318821dcb525c156b486e8b557c57d73062c895a54b0dd12e4093521c4949a82748b15f5e414223857d5125d8b1355cc0eebcb469b84489d07510e4b9ba30a1bab4a96ab8458235831420866e821a6a3385f03a9420ea5a8dd1dc1d455890b0616d60c55a960ab4d5730b51b20863388b01f93a29abe4a4970bd97))))) (br 122 (br 143 (pk 6 8 0x1453342849d10729a03e21c57c772acc714628a5444e46cabe4b85281b8a35340f23b9560ab2740dca8912272508c106cada57d4d25d4b) (pk 8 14 0x11311c5149c8a89355343649c9820f252a6e252166304528b6a9a4a52502b4854b052a720c16645cd3944c2a2a4a4217b4dcaf8b9966849ba03e97a226509ba24a424c109a942448a889494d2a292894942529e215126e3c84dc7965444d3d07926e2fe1ba3eade338a893521c03f14b03e598929823c82795101f4946d1ac3a82f1dc2b2849352421baa894b51cab017afa166848afa422a2304075091494854725c18e8492117d2b2b7807d3d06f5356328a1133642f4544a131d410a89975ec57c504a8b06b183c4870a531c0b4bf97b2856f4dc2425e83c94a242508a893d292608af8a290e4e9ba04a8d63c8a50792841b48906716d54412d213041e4cd14500f8d66393a5586c89ba425144f4a6941252b192e08f5bc3044a4975ec2b29b8c13742754151d07)) (br 120 (pk 8 14 0xa894d26a29a4d429a33abe11203710ca51bac18528dd187534af9cf24c2746eade9b81749a8a519c4386689113a08654569113374529261ba5a56f55c55c9094515f13a24d251572de9aaee16310ca88bbad246c5149aa124b8bd857d13534ac8aca422d213a9a9595440972ed7b514494544aca6a12226a544bf1514dd455bc06f4a45ed594f4a084b89297624224c4a4a094a2d2be95957d4d09b976a286c96929a4f42ed455456341c4dc83807c60d3720eba96312ea289ba7a4241769b8972969285d45d8cd126294aca420b49a2b1849982425251594f55f0970a589e27a6894d4955114d2c61562f5094d4c7) (pk 8 14 0x55c5285650d2922c69a92e0ba4f42d29cab20974253531c2950708929a1452d5070b30471e45150704715926aaf8afa0e5a802e278f20ce8389e9125598e2121b22d4849512ec5454714741c5345355147c9750455ca894d0bea2a534a892e1121422f4970ac93558cb5089089156a68a392e3c8668ab15f2d451c974a4c752c2f4534a29121128385448921cab8ab88747c0dc931352ae2be5049e94541cd911f0358ba27a4989cab22122e49ea6a4389aa0e5a857c430bd3642e49a95147c972fc5bc534370d9182a385a90e2722ee535451575440866c89d0aba9aa8a6a4b81b223aae2a226a5a90e05e26a55c3657747c972fcfb09110d564454a3a1227a5145152114542479135115242af81241d10e4b8ac84392ea89762ae5cc55a2621244c4842be848409222425292e5d8a29632d50704314141cab8972fcdd)))) (br 154 (br 131 (pk 8 14 0x27a5f44f5591712b26e8a083caf218e2f25bd5f31a1babdab24eaa22de0daac811cc75044ba1217943c5acb996f2a22e6ac96d504524aca6e12e848b5835ae61425594d212638a483097f5649d5145044945ad8d13aa894916b5142fea897509f0cf644a297562c62cb7a82ac8ac95128a05f564a285fc9d544bf196849e21775246fd590af2b28a8de941171374b58244dd5640cd610f12f2a6a8a0f12342ec6395a0bb57c31d6f2f6ac83c54701c57d5c56f0dd5ad45544e9) (br 99 (pk 8 17 0x44c911131e41e4ab1460a64387709f10e1dc4dd1330422623823a6e8a8a50174cf0f23b92e2725148489c8992128a8514475345295a0ac9134f46792a03a1cc9901b01b2647710925cb30a514b11f14d5455910f5e4a498207e0cf1e4b312e13a5589e85593a5080f4a1534d90ac94229a5689d05093a449491133654505699e0d65984991e29a898ab09747d3908f16615a2ccab424f515f17147c0554517522a17b37ca0aa2ac81847701d2cc991455242bee0889b1619e598c1a1a0df1e437cafad68fa726e88f848855a9a2828fa8a26e4f45e850a9a6c83751f14d44d3911f0794e4b505688e29657c0542a9322a24dc87284154478b31764b83384895e558b5454454598929151665581dc991664ba12748508d92725343656328a282ac8614f529a478364a114d3a5250e9424f1) (br 163 (pk 7 13 0x1650b937c1e4e916d3945b44e8e53ec3a4baa9a0895c4a68b29d26e85dccf173375570b59ba1715fc5d43a571374a0a8aa882acaf1615344dc5c8d937c2a27482bce93754f2da8a86c8e94342cc2b55104792e2ace50c13d4788a095103ca82598a09ea3ec7899e166166a093737d090a29d228a7a9410455613a4dd06e9d2a683654133d13) (br 155 (br 111 (pk 7 14 0x1512e46c85caf24942f2baa1a2a27a843d7544c54435e23946166728179512e54515f42482c6b4b31ba6f4584a88c114a2cc4b972b18a5957109226c3859ac6166af85146b0b32f2b1b06df8a48f51134245e46c8b91422f2528468b517b5c4559663754506b08b1666c85050d424434454b55e56318d5656f044cac9821572651512e508b785f0a65c821886a12294ad0613744248995917b5c42658316f2ac44d5f2cd97) (pk 8 14 0x27cac8a89b22c63645d5593c43c4ac8c10c12e4274bb8aca9a6c9ea1b211eac8b912e728122b18beaa28a8bb8a8a2a848b081e8569ba2a258cb79428a90951430ea596a142494849e214553443c5a95a09d074184a28b55bc3596672858c24d450935444956f564a484b8c1424f52bc58c43c8a8a4a9a358a891e1091acb30b2a96424364365710b92eebc96158c535511771712a2a6a8a748879093c416a8a90d2266e843c86a9a1ca598dd14f2be0d6b1b06df86c82246b0872cd7705caa28a87285456328a8a80bca10d949457d7d5dce904794a788dd5bc234bb846a9a2f4244849452bc154b515924a424f124cbf)) (br 171 (br 143 (pk 7 12 0x9c9592d40cc172be92e544524b53947a82d4e917d28c32e608b513a13a5283b9764b8bf0a89732645ad492b20fa5cc4bae230e5cd4d37c25c58cbaae657ccf3742e25ccbe977534394a50872cc2b22f85eaee1b2b885645f534374a689d28429ac5aa206e2f40dd4d1721725d5735f49702a96a29a25cd933cfb) (pk 8 16 0x5985990e5f8d79a32f647825ca50f113e1e25fad61ca564a291e4982a838827ad62f8488e52fc7d8b307a8df2d62f8fb0e52cc2b27297e4381b214a319f65f92e678de81b9a325c0be6082f9ba2cc9f0b337c0767d8ac93e08e4792608b19c7d8b333d970d915f5b4a2862d6b56411cb5aeeb783ecdd05f1724b8a691e5d86f8cc9613646846796f17705f966678b9a9aac9ca30a58c33c72b1629a18558cbf57c534fb54421e6a4f52c619e2e2c294d5445f5613c5250b92b20a54e45c8c5ab25f823c931455bce902f8ad1712cd970b98be57c3747712e2cccf0d915f2e6acade6fa2a1661e211eaf96b24c10e5e95f0893c56f0a508f2d40dc9705dc772d4b31ea12e12e2d42044897a5f82c8bd32cf10b33eccf14b37d09)) (br 187 (br 135 (pk 7 11 0x6086c8e5166558514f502f4e4a6860af25184e4a69453d429a2f9e24f8374f10d63945995e3060ab33ce50358b33956f2fc2d417eac9e20be0d6a596f09d514f50892822de0f259ab22e4e521c346b09592f24e41cc10cd9037172728c19ea16655a9605f3d4394b357c2e45090d2f22cd6305f2ec97) (pk 8 15 0x132a0825d1f1ea3c55f0f15cc3751514f1093ec13aa79ba3c545086a82b18a2ade0da52c2bc3c9090b6a3e72a8211f504f51f61d215e488a313a454dd1633c5a904a9761ba58d1f11f0ab2965680e97e1562fcb304ba127a8f11f66784256317953c16667a965e8498bc99e2f2b785e4cf65c61cd197519752c22a9caf6a785bcbf22631a8fa92af87886e8f14e4a485faf2a6afa23e0125651517316329aa594151402a4c89c9451724382a94507358c9717a5a85f94d364534ba89d21a7d8504a31592c6a29ea3c42fd1328417e4b8848d93d42bc6c9d22be19e65d59394788504d91613947a8b09e2b182cd5905a8e51b2a59d21427a8f15bd25)) (br 75 (pk 8 15 0x10f22a1321e44e47495e272ba9ba2da2445b4b521e10f6e42bd6d0dd282d0b3e22abd8332509bd21e274dd514454d088ab9619e87aeaac9490cf0cf21e4546ea8a272146848d9182374f50879ca374674bc8b31427a8df5b43946f8d1855a1ee589317911e62c374fb33d5952c4942f4bea122f25d46e58b565510b9175564545711755b49290d17117d4e45055122a22a869ba1d24354b07909f1b2ba8e50b8b16a8833a1a7d8f153c074b685a8b6ab28a8bf9652fad08365090ab37c24ce90e91412cce552c434788398b31cab686e8f153c2e5095d44e443c2f24e9a323ec291556430ac68d953c3c46ca12a8abe1ca5841bec28dd544122728df29623e16a748a13751513911f3a46c8fb17686814260cdd53ca495f10d1baa694b14b1ba8aada2be3743946e9262ec8683943b13929a544dd47d631513d4126b28c291557c22aa5aa23062ed6342587) (pk 8 14 0x2d64e4ba951374788375411e2b782b25aa2a2f2d088aaea22ab7848aa2af8c68b58d0878b7acfab25240fa6e8f15d42cc8aade1ca1d237cb783eaea524dd1e2a2ae61ba2127882ccb5394374df52c09137428aba96a679f60b51dc1dc53cb1a968a94d0cb39421c8981dd4f2968a9513741dcf51e21462d4534d90d916a31a364e518306b3954f1395b46ea2a16a16a364b30e506d54515424455132fc1b22d4b30b53042445aa2a22a5442be35a72524dd0432962ea6ea9a10d2d41131ad392a26e86e95145410d4d21cdf1150d92bea680ee5fa9a3040eeb69ba2be8a8a08fb0b28ee6eaa2a78af94d0a35446c9ea1ca3645a8f50be8ee544dd58d1f16d2825443d54d0225a9544a094d2f22e56343d87)))))))) (br 168 (br 49 (br 131 (pk 8 14 0x2da5f49e98218d5646357d27414d2845649d23c4b85289296d5ac9f3641b2c18578d62fab7a6e13a0de25cd950409d23d37424524848be94104394227d5927406c97121304dd04eafa3665bc25cd95051f021af229a294d929229a0d9654b78cf4f413a4789715e2ec364cf2de92ac60bb19eb3867ac621eb788798d0675856b5142fa6346ea8a53465c6796f1765053d5640da1712b5694945bc528ab0bf1ba2346795e15e4dcbb12ea2a127884844550960c30eb595f65c454212b3a8a2823c49bac6191425592d65d8c396b16357c3654147ce9) (br 143 (pk 7 13 0x1226e94d0a7a428a852cdd0cf3ec24451848491454a6b0e438b88ba9792e25b54118b3ec62d4b0e90d93d55f14f2da29e5b4b19ba2428a94d61c970971d224432a5c4971560a325cbf61437ccf01d5c363d4d1b329ac387a94d57c1453745654d25c679f6b382c64b9ca1595346796b3ed57) (br 103 (pk 6 10 0x1426e85b4a798b5f432d5952c244fb078942212484a08e51093c48f1f64b80b8f11f61e2b0852851ab25ac56539159484dd0dd12e2fc7da12b38285250a125c5bc358849e25f81422190e25cb0a1e3ed57) (br 93 (pk 5 7 0x3a417cf10c88ee0431dc6b06f21cdd03b92a4b80f26e87dab25b48714525d0f) (pk 8 16 0x22a48437cb92de0dd4847716f0b921e17e6f94b06b375155b41dc3752153c2943a47d9ba1ca37c1acdd455090430a52bc1f4df0e51822fa395150a517e6f8dd53c35e6094d139374f509d3165e42e28a8dd3a47da1210243c1e22186e9d2578579be15e3d41ac5c9bebeac614614a3746b0b18d6878564b195f1acdf6fc3d41ad090433744546146ea8a3d58f08aa8a3d411e84ac6be8a593d13d33a5fcdd5656f4dc3a406e788d63741ac7d8359ea0d66ea1e0ee18f2b2a68519ba304558d66f82f95e1be3c40de3594a1ea2b2788fb3042bc21c9090f564dd5bd6708717e37c37d0906b17b43c43c5f9be3d45a4f10c13ed6f55c3d46e8fb15722a0724dd8d15952c8f10f1562ce6e9be1ba0e923c2847889b8e93747710e2195ecb85f87a9420a52fce90af21e3d49091e30e7d8688af8af05786e7887728474887874a42478fb65c97))))) (br 56 (br 114 (pk 6 9 0xb48abac663cb6a9a14d4f4a28a691212e534991b28785154147c2826697d15a12eb6855cbf33c5f433d4109d2da4b8f161509) (br 122 (pk 7 13 0x13a304668f1121121634b693d068a42316a0892a7a2be4dd8d125282b6a0e1a35f45f545145067ace57d0f2f6a086784794b5b52561447c1e49b8bda9692a9aac85284799e12a4b855a962ea36abe9854dc2541e4a51561566f85649511a5784a83c94a4b8b896d0d1102be93a6e8ac868afa2fa565853c50906093e20e2b29e96d28411ef4971534d90eeaca35e6157d27a2faa58515093c549) (pk 8 13 0x5a45b4316b4ab2928b68634afad2aca7a1574944956d15926e55ca3a8aa685149107943c6084c93a13a849ba0dd1bd344c2ab22b2a68568a697920415abe89e8dd564d11596154502bc55ccf167615594f51b06d30a3441a2b4979535250d10811a26e8beb0a0d63ecad24a849e20492ec2ecc70335416144256905116b264265650950bb6154119930a23ed3ab209924c638bb5c4dd51423431c14a84ae215e6f5595a5251412d228a6e81f98e1595a5254f448424252abe5a4a097d1411f65a5450fb06b18e2ed255654d3a425c6380c51f0d6488ac8990599562fc59ca392e11631c4b99ea086e8bf5a42b24682748d374294cbad29b84c95930a1226796943d4505fafa2fa565370ac942a08cb84c94a5f4294cbab287a7a1376b422460b2e294042ac855897294cf494df))) (br 122 (pk 8 14 0x564be8a388f92ea089e8972faaf86bc972fa51d4b1572ce878478a10893342849d1653641242946d1b27883c8f113a2da6ca8206f17d27410d8d5645c8634634954f4b69b287a0e10f2740da448678f22fa90ab209747c28c3c9be1124e86896612a57a120d607972cb35241a2a085046d59539374296d28a5afa26e66818ada374374f10838d2294a110f28a24a13aa289b99aac9120aa5c85056d32a46c11cc695747d39292c287889b94b3340f2ca91b06d47d390c590f00557c950da21e47d713654d) (br 111 (pk 8 14 0x7701b5bc5648786e9695142952507745405e52a9a5080a8990408869b8dd0508860ea6e8ee3e80af5bc4713e30637a6e1491e4116cb96b1d4771492122644847904c97155caf8b6a962ae84b2e4b9661162ac59ca58ee08e5999e14524a4256714d2fa166aca6e0a69022deaca6e19c3b88a8dd2fa166156b3ab2af8ac895264a48f222a5b437487aae28243cafaceb58d615626453d8709929e22a849594dc28a84a8229a424b6a96a38a38cbaae58cb796b10922a485871452da28ab39472de5ad410dd28e12e51d4d52d1f) (pk 8 13 0x21c9728cab84fa9a12e55c0544cace5bd450ac90e6784c93d29a2b2b684c83cab2a2a1e19e0da17b4e55904c92a5c545534d90679022f468833cd10d1375590ca97f30a675595341423755906d264112b49a2a2867857a7a8d8265a90189422b4294349a2b4a4a15e0871ac479a215e5685a571495093c4094a68be86d2b28a93d11501b1a425479122498579e20ba564b58a51210da2f49329222a0d21e4932bc4551f11523e42447d5941ccd15927a6c9d216f56453d5f14d1822cc06c991d25786894d28226452d5933c49460c49ada17a2ad8b17d524224b2abe166578558b396310e5f8ad0af2cccf4241d29b82885192657c5295904bb16408910abab27497e8a862d2504351428ab491235a63459cabada06e33c33c6b61465cb5a2a0d6a6ab214b5649916d3650f0b6a9a14d4555f1450bf534fb0cf2da5354147ce5))))) (br 175 (br 56 (br 166 (pk 8 16 0x3ec5d4505633c435255da33945a5210692821769099a1b206e72ada2422ea17e27d5744c2ea43cf12825a49089099ab1872adad085a490a9e2d24841dd6368455c244e544c24c5a4e55b46f0e91793c47286c81b91368c3a5073346842d2789a13352109d0ad3956d20410f44c614ba9e2948369573a455d492f210f3c4668879cab4858c66840ad274a42528d0975292304668d93d41ca10d3956d19ab49792920e9335211eabe846cb18c29824f58d0c2af2ba89e874a4a41d690d5b1653c634d0ace5d42358548559) (br 158 (pk 7 11 0x20e1826146eaae19a0a52cc9b9ca14a6f8529bab48a492917d5bc4a57507c4512de728504a534265c1ad6737d695b426455c639075a46c86341acc720e5b56949421e7286a5753c474a5219a282728e91b218eb4a1ab18639250e941c41d6f078a1e61492aae1a23a46ac609f63742cedf97b1995bcd5850b2e6fad2ac86355929218d564a498221e668b5959364f5) (pk 8 14 0x32e6f8528df59430ab29ea2422da32ec297b0df2c6b283c9971ca1cab6b42b48728bea12b08678bb9ea3a4364fb16d2fe61437d975a5594941cab28b096521a8483a50d564242b29ea9481cabea123d45947aa422c64247aa522de142ba9290b4b2e2d23756f1d23ed0d0b79ea3a4bf8fb0b79beb4a4aaca6e0dd564374f52ca2c219a3c4294df0ad3943957d2dab4837d695652553c2da24aac89d059a1a6686ea126f82fccd0b7969614b2a127485a4cd0d158cf114f0cd5a44a47496130a5a50d1694942957504694a2ca6150d42438af896f0974256d39443c928b296d4241e484856912669eaa08a78318c2afa848b5818ca52d6a0ada11a2b46683c52117752c33d575f45056d3d549))) (br 131 (pk 6 10 0x9bad225219ab4850ab2b18b89414945a4102488cd2fa1a252ac6121346b1ab2a680865a9594f444c3645285299a5f5632b2a69d21b25bc23c59a921633345bcd94f41b45b4d90d95bd410d9534f5) (br 155 (pk 7 12 0xc10ec0dc84af60a2b18be830ad2cb88493d13d1ea375595bc1dc4797608a8be3747a95a06e5347a92a0f558c8f11b2cc9303baae73c4b83486f2bc25c35bce15724dbf0d0ac6c18a496301b5656f0bb949282b49392c6282524acade7297e1ea05e848424435a4bd817ac614212e394525090a1565691592cc1dc564b355d9708b17e10d564458ee077564565632cd6f16f10d22a8484548b1152cd631acdf) (br 67 (pk 7 12 0x7a8848c2ad292890a9e1ca2e4849650be9beb68f54e43d54906f9ba1e2898b593958c7aa7a1210e55a52512124aa78748dd1ca2ce8686fada3d5392921631bf6655732e2d2b3a7aac86357718d37447d8517730ab486e9695ad4109710d296d187aa4213a2d45f8508c10a12745a9be358484af12e1caaba3e25217ea49415bc2744b8af2ec6f) (br 75 (pk 8 15 0x2fcaf17760d630930772924a4bf48424cb317d0bf24c6c9595343645952112115756563163163364365595351f0489562d4294bf21e5645f4868b4ada2726152924a11e43c869251a15b54109c99e5045dab2b184958522a4e84e4af0de24c0ee8f88f8be22c0dd6721e52852d3929214a7489921ebe8b493931a126d1ab2a68b68cbab2599ca0cf4844790f0cb1d2ac823d634f458d252127885788497e2c617209f06c90ab2cb9666f88f9571651995b4a6a1e2ca1baa4a420fa24259ccb1a22245346791e788b6949282848678bbada4f447d4d364f5) (br 171 (pk 7 12 0x29a3d41eab787ab2e2ec3c410ce5159534b18f517647a1e27a0671dc658b191ea68a69ca2367d8b30cd3d4cf09e866966534e91ba2da14aa68b782f9264e83b9667297e04a22c8483180d97e332394848eeb782cc7765c2845a88b33cdf) (pk 8 15 0x6e8578434bf4f43754158c2fc7d8e52cc52417cb090d1baa78f14842bc4851f1761f64989c9152d2be85f97d58c5f56d53447cf500b0489423585091609216a359666f82f89c9ea1eacb819aa69e205f334f5093394cf0a50591d21ea409422b43a4932bc2de7484e94d394274af2fc5bc52ccf17d19a2bc78a420cf52c49486a82b189285f8af394b30788e51b2252528668e5204cf1211b214a7297e0ea2ecaf1b535647c35636abda9ec6ab21ca1ca6785295e1f65d91f5f54d05999a0a4afa9086d2bcf51dd770b4ada1be0ee9081e2908df5a52553c5b47c45f83b9252da6f8b35a5410f517d5b45ed1b05f8ce33c6f8678df1ad690679e214a6f85f8cf1bed98d9aee908c684e4774840d63386fa42b4ab2a683b96d0771995b5694f567))))))) (br 182 (br 125 (pk 6 12 0x52428a4b812c4992e5354914d5642cc25c8f959535390a55bcbf14129a878a494515712e678ac84ba9655c55d455342363889ca9a274a11726c86084fa9a12e52545139145424cf0ab95929a9c94543cdd) (br 114 (pk 8 16 0xab837b7e2ce5dd8317731aa793909312560c678c1aee2125dd6f514634c18bb97d5bd491972ee12eb0865d095a42cc2ccb48beaee84a9256465cc19bf4e460d4d0b4b3a166316b4afa306a6855859ade316cbab29289c8dfab22b42ac4b9668a821c6fab21a232eaca720d961d4d434534a2a8e32253412e5fa7217d2fd4947d4b04b90212e5a4a50cf5ac1e412eb4ab20f29c88fa926583c9090458f22d2a6a92568678a58df23ea388712e5988d81e45912eb49490bf2369c9a21966ca8217d5a437e5bccba4a32e6fab21871a15f4b0ad232a6fd595346845bc24ac1ace296cbad2a28094792de65c5a45dd6f5642fcd95050f) (pk 8 17 0x14129252c3654d14f2962d2a494d252292b58a086e95661c14d4b65c871452825a4b78b788f96f5045bd692fc1ba3386e8a7b1ab495629e0d91ad4d61c5049c86e8ccad2a294d43d6714908a99714a9c8b3a7a514a48a2ae253406ccf374514b8859a4a30ea6a9613d28a4a56f04365c1422f99e87aae02f2525986eace16928a524b386eaae0eaa59662e5970530ee294534a49292ae282b397e112598a09728f8528b933c9715727a524a68849155a45a5450d906d3426154506b14259c2d50d5a5411690d098547d4508dad2a6a96a386c9630cd1722c6848d95141e4848a6b0e58c514ac96327447cd94e42cc2743c859a92a28a6857ab213a28468a829c9ba2722822aec588f424212aca4a146332a285284bab255d391b22723654d47d4b0a5ab22826c82e59951452c33d570bb95eac8579875353943cf5))) (br 131 (pk 7 12 0x2ce0ab484af0ad424b18b1a6e2424b8898e79bd2d2ac86549b95ea28568cf0cf2bc5d85d92eb1a9a2de5643349495958c58c9ba8a9e8b085dac62d2a6a4a1422ac6c83a824ae661caf1492744b85252113a25cdd0c3aca58d3714d43cf513d11306b58cac947534e9) (br 163 (pk 7 12 0x10d0d95148487d921212788a294d14b2cce50d912e7a8668a7a421ba848236b4a9e173485590a14f45ac59d5951423d093c42ca53c9495929a869ca06e94b564a4a4226e0ee5988f424f52bc4240f25182f9671acdd0590a128a424a31290ab2ce848d627d370ac816a9a4a45f1bc1bc27c5646f3740dea2a6e5984a87a9452cc2cc6f25c3d4ac81bcb34244250d52cdf) (br 75 (pk 7 15 0x3d448414a2897e1ca5dc3d53743d631871f6a784850d28a0fa2ccf50a5ab213d62d5743d9708d9d207d8da8692522a5a40ca39a96524e51ba18216a0f27a8e52cc2f41c4e52fcaf07d97e2cc5c8599ea879261e23748a90f0e51ea37411c0d4a69ba90ace1595045054f1be3750d1151e23d43d54b23c434a286086ea36a69f6678878b9077374bb) (br 155 (pk 7 15 0x1ca19a7a8abac6272394bb9452122727a94f033a9eb186e96929ecb84244301b5147aade0ad3c444c08e66a9a74878874a9a3048f12527a534b324c0ee56976578848b194f434514b194f23c24aa2ace2cc19a21857ac60862bcb1a9e748dd1292ae5042fa848d951429549141292296525773a56f0370cd1d45e866a5219aa68a695e4997e16628a1027a82cd612ce848b8a9e166b18598b2836ad24f4a09495f56f1acdf) (pk 8 15 0xe504752c7d84f9392965350f01b30e43caf0b78d93a46e88a825a9a7284e8a69f6518af2fc072728f114529a7d8598fb29ea58218499630dc27c670e529628aa4ade5f8b78ab17e21a678bb2bc524a588aa9e1153354d14d3ec6e83880dc93534599ca29252ca79be1ea5786e976c38ee0dd2ec498ac9252121dc29a339f62cc6e810437037534598dd1b2498848b48dd5149eade5f85054d1ea15e78819d093eccf0359660dd1acab07733cdf0df1ea1ea9c87aa7a1ea0da498af5350f59c2b2788e5159534b18219ea0714f4a68a69ea4f823c671661e7394534fb1ba0fb6fc6e8ee49892985031859a5272a8a5243951527a3756f2fc2cc7a8dd1e21ea8784f459a36424fb33c1e4a585cc6b04f8eea5ade65c52ccf37d57)))))))))))))

set_option maxHeartbeats 0 in
private theorem part3 : ClosedState 279 (0x100a0000300400000000000000000000000000000, 0x284200a033094010000000000000000000000000) :=
  br 90 (br 162 (br 148 (pk 7 12 0x62c6a8c302f91332c5d4c31641e4ba9ca2f23165dd7d0a38b625d8504d30a618cd2a45dc5dc98b161093543551318b30c74b0a09a1092dd855d42dd795ec5bc4e864d390313550927e18b2a42a59b193336c88bd99b392d6aeab68be8a90e91775d444c98af2bd841ca92ea2ead6adab194b) (br 131 (pk 8 15 0x2ca1725e56d0892dc778b68b71d42e4e519713f2deb296b1732dab19610b759c284b391223e5f4509672e44d5790b6ace9c8bb8b19675d4425610b72c22ce5cb0a392be81ba72226bc8ea6588f96331c5cc34e8497d62cbb97901987b186b98bb98b52c16ec5adeb28778c58b72f2b9842ade5dd610c9a12112082548b92f2b0ad609e5bc21c8b18e15a72889844cad30acb9521932fc47cb797517544cbcb36b6ace1520ad5f42ca5f94b62cb99613bc424728a931a5e56d58ccf) (br 103 (br 84 (pk 8 16 0xb09792722c25e49c9be2ce4787790a1de284b708937a5dc23c8f9de0b95f59716319759c2dd656445ec9aac237abc84d48931a26a694b2b221d6ba97d0eb5e4412b427edb82cac5a12e2815cc5a122e6b18b9a7e46c5290a1916f4e495a0b7424226c58c5a3edcac239614abb869577326c58c9ace1d6b1a7215a14a9caf22e62fc32edea9617264c9fb065acbb875b3629666d795d56d0c32e6212a588d9092b41ab59d1308f47c2cca5a121ab32eb3b32ba89f85ba3615a11647a3e3165d4c6b3208f2dd0958446c7591f5e58506d29e58c694a7b0a316362428a79634e56d0b70c5ada848c35850d) (br 91 (pk 7 14 0x8d8b0a121090d45eccb91e47c9891221258ca108fb6a3c822d1f04195a2ee4b9730f562c3d5754240c4122b396b1675dcc5a12b09790db9aa11223e5e58b5845e4b98cda8e5dd75565851631735e4ac85684b96328e47815d592850923e9a8ba8ad038adab2898ac60ae23c2b58b24415c5b56328458cb28eb14a9c8478910d5285593941065dcb997b316848a505f316b69392f2272ac8424875850d) (pk 8 14 0xda6641c458d99272be98d109272c8959026ace5dc66ac22c28683c8cc9122e5851671853d425cc5b8a17743462c81214104ad2c214b20452d855d4316d88be99331ae096118b1aa58420cad3941c4b0a1a4683f884ace5dc0d4529ca1772350d4e46e452d751672ee9c98521a5c886af2b686a97519731a644ad1311422cc5dd75316326b1ada29e09e62c75ab2c285cca708f2f2564564a125c594b996130a5b45b57951d1316d17958cac9614341ec728ba9732eeb2845ac25651f4d430a58cac8a796328eb69422c632eb594723c61458d6d4c4172b29612b22ea1025c9795b45dd3946c21c538c715934e31c61ae6306a397747cef))) (br 193 (pk 8 11 0x14a4fc59821cbf1462c64d8b337c17e3b89f8a92dccd0f51351d615252b561265c98e2c65944248d1612f243422c84b0a9a810a84aca584bc9de27e27e8689f909614a91b425c2a45dd3911e2b4b70529ca3ac9f9be12e2dcb3859c972debb8b69794fcd50ef1615b45e4584e90eb27e5496e6688f8b726a3ac26c38d350ad11e7797263b160ad4d4bb82a45c9095858508491f3bdb508f9861668488f8bb9934249c972b689a89a9992e4615ab5e575) (pk 8 12 0xdbacec28db8a91d2b0820db75e4334614d518ec589f811567614868ac9ca30a334a965c3348f8b997725c1cab2a621964253f3bc2b4bc83297964c5e4eb1096153516718e27e668b18ad11f58447cd52e47045c8d55e42ce6582dd771674fcd54245dd395b4296a396f0e53ac9f8a5aee2ee4fcef1851473ad355d414a3a82948747c21d1304e90e58c2a475aea2ea5ec2fca93945dcef30c10e8f84b96d1364fcdf0df4d41d4ef3541d40fe43aea5e420c20c9714e18526d755ec4c47584392e5dd3514705090ebb8b1a7e03f8ae4fc8725cef32c0f23a8459b76645ec6156d1de5dd7514b0471deac96303a9725e56d46c15253a266689c90910921a2a4b926a2e62da4b9de1d61d23ac7916f26a21258d6d1de478614852947531da7))))) (br 156 (br 122 (pk 6 10 0x38aeeb38ef1292dc31c16e84a52658df1c614f2be52c811be0af9029499606390e678a32f471ada0e22ee5b5670772dcc985d5c11965e4b697238d65) (br 131 (pk 7 12 0x5945c859d090ef2e42e4bb96359433e5d459d634a4be88fac21465eada2129a9962c21de5c9ca0c5a96b08bbaca33e15ac5abe59c58462c425732ceb698615f4a4b098318b0c760d6d1732dab284088f16d5cc5b463abe6183bdb5091594b958ccf) (br 117 (pk 6 10 0x2be4799e32c102594594b933c65ace0b3ac2478b6a525b84d8b716757c60d352ca6384b8af96d08d2e4618b699637d670a5ada59caf8ba9934d4c747c10cbe8b2ab22ca3165d55f2e511) (pk 8 17 0xb18c6ab204130c57cb90af8be4a50905f3956d03a966675751792dab283f48718e2ea0ca7297a2c658465d652b218665c910a9294644bc9612e452c294b5b6e62d6d33c5b5295f4624cb8fd0cea12b2886ada0c72a4774b92dabaace15f56415472ada18e32c1646382599644a1217e196394c318e5286390d17557c5d5610c72dab296333cb708da1a2da5c9c60c72eeba8bbaca4d44d4778be9652dc1965b9aa2ce584be96531c58c5dca582b529306b185bb16ba82699d4d431cc5aca67a122ea6343f57d05cb1a10e152528848c68ad2a4b95d44253533d4f6bc5b46385b9352da2dab299e2da5c8b68c71732ce3923c97b1226785b49a99e5cab214a3f4294c710d38c5f421256aea1092e535084b8623e38cbf5b4cf53d931111732b2b296d0df31a868b08b08b598357ca596314b62c08e6785696e6a823c5b96757ccb5b41b45dd5f0b73542cebb96333d654253f)))) (br 126 (pk 7 11 0xd5048986166638a49aa4fc17e758b30c72ca5f4bcac61aa5953f3345249ea62888bc8379c616e6685b97935462cb28b38bcabe6685997908f1662daafa926aa7e898448ef0b327e27e7782396e668af85281795f2cccd31c2cc749861793343a4c31ca18ea594f4c51b) (br 102 (br 159 (pk 7 11 0x1770d50475848d96e2360e9425772c67785b859cbf424212258eb0b9966c6aee2f2b1abe2ee30e2c2bb96757c354b992915946cb70a71595dcef5d452c5bd5f1612ea5c9292f22a451c2be54af21aa584baa92898e0832abe564a3842ade4a45c81c4bf16e6a8c58f49662e5614256d) (pk 8 15 0xb7031acabd8bda8e27aac8d298558423cc596714964c585851650f6bb8a4a62b685dcc750c2945b57757c61cb682cc2cd755dc5b45dd7b0b35bc5dd7333d6117705ed9b634b29795d43365e57b51c2dcba96d5bc5bc31c5baeab9ab2052b0a33d750a55b54f0a919e2cc1dc124a11852de65cb35dc62ca785b8e90cf2ccbcaeeb28849751092b2c2adaafa362f6332a782951b5dc28e3c9d619e57cf505c86391b615590a10c733d4f11128e758af83ca3650c94aeeba86a9750baa3e5488d9755641d654af22eaa4ada17e08714ec294a17e5982045cada988b696528e29c598b284090a102baade584948b91471666a99e84a960e2131694c9829483664664afab21d6b0a7a04733c758b318757c2bebcaee19d33cbb8d29d54c5095943164ab1a2525e4549cf1cf29c2a41248f2865b861ace286c9811d113ac59c44d615dd750a9172226ba8b98cf0bd4c5095b563)) (br 186 (br 132 (br 106 (pk 6 9 0xb18a59630cf51c2cdd5067ac6c9a6a09f30c12e8397e17e598c726c31d430b18f22ee44897094ac60eeaf94a08f22424cad33cb7) (br 99 (pk 6 11 0x2245c92e29c50c47cef2945f49b07f30647c2947901394a5896e0ef1b4204a91672245947916d10e2cc750c317620c53852966388b382e5632a458d351ec58423d6312e57c152b1ace56877820c8907b1e4ad2dccf) (pk 8 14 0x5188f14a25cbf09711e5b8ef1662360eb61cb38a596f26abb97e2525bcb096714b2864d57729c47cb3847d6f16f1fd5f05ca3e4d93541c53c5c9610ea90e16d284b90975f4b0aee41cef05dcd7ac6948b791e30e142bba365b99617b5f4b38af8b1ae601ecb83dada2c25b4b331659d6f0b0a0e2dab382fd3507b5b43ad5f5bc8f1610d39ad5b56316352c52c12e50ac60bebb96757d290b78f527a6d56305526ab285b48f0b32c69a8f60c63bc528a592e6587a859c8958cad2e4584b994b2de036b18970c5a9653c5dd633bc0fe3d8c992e5cc61465d7752cb1ada2da58d5f46c41cb396118b2c651d6f18b083ae604723daf2eeb1a5228e5bcb98b7ac25945dd5f1af58d1b2dccf))) (br 122 (pk 5 8 0x16716eb185b95f2da6785383f99e38c29cdf0bd1965b857ccf1729fa260c733d1f) (br 172 (pk 7 11 0x778bd19e2f2b68bbabe50c6151f15f07f16e17647d5f46c47c8d8c733c2842845ba3647d7730c31c2844796e2f26155f0c747ceb11b15f2c6bb8bc9d628e316cca7e28e65c2be8d99e2be33ccb9be04799e5b9473544fcb195f28e7191219e2eeb185e4b732e9f8d999757c7944c46c8f850c9513a248125b530a28e47d6d1e413a3baa399703926ac6b0a584da91f664b9) (pk 8 13 0x18b11b2ce2361e438ca91774a49eabe8985ed1311b18e38c38d672a433a1a88d952bc8c89790eb6d589054b22394665b50bdb329ea52b18c6985041a36cc9491851e438cc2952a7861830ca51b93ac3557947c284bc84b852d89252c28948b75dcc346c2a47054f1c157c64d7902a57957c51d614fc0f6678e30e36dc32d072ceb1a26b685e54b1b304952d852ee59c838639772da19e9f9d62be17d2a4cf0a144429421d770df18e5dd5f1790ad47c624bcada67a36a785484db5a0b6b266386794e17b2cd7746c3ac23caf8b39be4a82a9994f51158c59c2844e9962ce6f8e30b31637547581ec9710e036538b317e6f8c32a432c3546f8a758c9b06fb4e5dd3544cb9)))) (br 114 (br 159 (pk 7 16 0x17e848c6ac2161635591632be7146158911b2b42dd6116307712e2dcb3abe41ca496132c16e59cbf15f32c599aa1c533c568418cb624a49594c45285b8b399e758838df1aa5cada16d2362ceb085b5671666aa1216d2c2d2859b1aac82a51b2e565) (pk 8 13 0x2ca5641e5491070a15dd5f1490a95845855908159431683886aeeaf99e17716d59cbf2be14709d5258325214aaf96e61857cbf16731632d070528f2678b33544242f66784b9862e56110918b33c5c8c30df16e316679735bd590b699ea7833d7b1855645bd651092eeb6abe8d85258d09731221a5ca9e21aac847c7114e12e77a120da2125f8379de2fa3bcc31c6bb85296d0c356459415a53b162cc6149a9428499e06795a16f425895b531065861a3e5f8b08e3252679113ac424be96117226a2fcd50b69aa316b093133d0752c5dc2c26795250caf8568d52b216e16e75ac29e935036a122de988b90a1a126a85495a4456518917218b2e636e62d891e534a56a6284ada2fa5b45f4ad1431d55b4d51432dab0847b122a43bcb941d63)) (br 106 (pk 7 13 0x27c51caf99e14a33cb7086b1a1e757d8508d2ce5dc704b317216667ada5f41864d8af8b38b916667b162da3065b9432bebbacab78af86755f2f650d6510d5b42b2bb867ada9aac62be2ee5f85b4bf41c5b40e2b2abe0d602122cb34d4cf52c5244392914933c434b283896559c59c839960e202d5b567167594cf57c19ec28afab22e628eb5867b0662cc78949836cd6d09308f33d652dd3f) (br 103 (pk 8 16 0x66cb9838abe3125b45f5490eb2ee10ac5aca0831eac4ab21d31d4694c2977434c582fd8b2dc2cac5aceb08f38638b720eb695905b942bb8838c762c5b4f52caafade0ad0ad3bc41c4c58b6242fcd79735ed7d0ad09717e2e4569733bc35ece8ad5ecaca7a2e69a8c98a716e2525bd0713125c2de635075cc41d5f5b4262388cc8d798b2f6db9770c741d9d5942f6d28bba1a31a6956d585631773162beac8af98d58412e5cd631632d65ccbb98b5845bcb098b564a484999d21a0ea4b8c1aee32e5b96757d6d1972be2be8d8b90b7585654fc08520ec197d17d65c41d8b1b918b724ad083b16285891771de2b465cb31852eeaf85dca762d1b0839023169fac22c22b4b95b465cc58a798b58457cc58549668d8b9594316372c4ada5945b4b94d54b) (pk 8 14 0x10659c4b85854b06d58cef14326a5388d89eac65b81fd4b2de26a5b4b29612de59c14ab796ebb858cbf1892dceb57c58414e98860d312dc0e65baeeb7a922da57c59d610b927a27a2e56d2cab185f48116526a294b90375854b41c2ce839490388962ceb28b2a0eaf8b68b6972584ef15904b292b688daca5ba7e2b251ca7852abe2da59412de32d660c5dcb706f13d2dd0716d57c183584aca7a4d46742a4bd07332250cbb90eb295f3a563189107312b682eaca5642ca5bac23065854918520e5dd5f09b0bbab21065dd65185524870ea27a5e8b297757ce95bcc7))))))))) (br 80 (br 126 (pk 7 12 0xa55142746953144414aba9350b9952a2a261d61d6a2858a6228aa69860955342cca6888a9633252afa5b4222a48cca521135e4cc89fa924a4955d42cc5b4c30a703e952a6a26a28b6894a961675d45dcb98ef5e563025a52cc94f04490202a53cb39521671b579051952b6a8a28aa8a4a668a28a692a4d426c528cd22430c57d1329ea48515074a4d5) (br 162 (br 166 (pk 7 12 0x684c699117714e2dd290a96a42a4bb8b720e748e521a113186334a91d20b744d790c29912a5a559c17e898b399a0f253cb397711e8f8678b399a30cb9b522f634aea81e4cd0b98eb33c0d4cd18654b821672a5854a434e59d750a94fca5af2b685ec668c33523663acea98522630a63cc35e474ace16d6e41b4e958d51) (br 148 (pk 6 11 0x13a4245ec848274d5164b70c30baafa61444c61af6678e3125334a90bf27e42414a15a84813986c283fb5abaada2fa2f2d085b9d64c459d770b71aad2825d3f0b75cc6aadab194b) (br 103 (br 172 (pk 5 10 0x2362e62fcef16e544848ba8a8a4a3685cd750cd494e50b9a269a90d) (br 188 (pk 6 12 0x92ac606d10cc699918d614ea88554433652c795b45b859c4323e236336b68b9b0a05ac68b3a3e52d7505bb8a17eb68a39d64288d95a2da2de4f991296929522d65cc1e4b91aa47d35) (pk 8 15 0x1e56705690aba87799a1515f431ad8ada2a2c28bd8bdb225ac1de5fa9e59ca88a8b0a193342b18df5b5750239ca2ceb189f02389219c5d85457d1e4811354345b4b19510e526a26ab191e2c606ab695116d59c815d4382b18b196b2ce6155141cad424064369a114f634868a884f90d02b715a15b404a368a899ac28c68cd973296b68a58eb6148517716f2a2c5826b2e0fab3812ae61631f59109a8da322a8b9a34205e6181a8fa06a668850c199b64cbb8cd94b685095b42d63a85990a23c758b5986236544cd615751f50e511e38db90b698d6e4890b6ac62ce718cba96d08685b94d44d4b3b3211b0f4758c36142045f5672a2615072b42ee758c300d886cc8cba96929520bb4241b4df0bd96e41c014b306f86a3a8c28da54847cdf334544d516d494b9))) (br 193 (pk 7 11 0xa91671aa29e9297e262cd85c9791095bcb1a960e521c644b70b117359cc314f2a22c65459926a1be2cce53544fc32e1594e2f2bb8cd97359ccd62c38c5ac2a56716758cdf14f2ce58c2fd51334728da16e30c2daa39773345b447cef16e0f29a86f85999a5484fd6d544b90c285b97e6f865c8714e2dc58d7732d0933226a61452cb1b42724cc9ab5e575) (pk 8 13 0x25c4fcb5ace39429c56451d6b3bc9a883aa20ef4fc2e53137c15ab6884aa2758c28b38bbada615750baaa25684fc7524a5c892ab2729962de2444c4759be6183c93f135224598429be0ef1d4e53542c6bb89fada1662ce65d252a42cc8d8eb544cd0a312e274748274bf2e426a5684b9722da5445ccef28c2b4205513ac870ba8b196f54458cb99de43847c8724a5c849487564e50e92ce25c538b996f1351de9893f0ad3ac8700d8b9b364397e17e2eaa38971311d6439866f88389709714a44cbf16612e274c30870912e4619be6a827c6f8eb2a411d511733bc1debb9730e547cbf335a7))))) (br 168 (pk 8 18 0x53d792f65ac212b596e2eaa38a7ace2fa0364d49296e59d6304ba4a172b385d54f28e31628ed391b11133d7b0678b75ed5f067972b3ab20ae08353cc58bd98b494146c597b5d5595b4172679ea083316b68518c5a9e34ebd9875d434e5cabe12e30c37c67b16b3861867ada2f6c5ade84b0a2125bc5d45d51109701f53d252e4394e317546c38c16d1b1252ea5c9be05b46c2f6baa8e61ccd0a51091092e4cf19a5fb2614a3d45c8e50e50a944c444b69133347aaea1ea92a7e27a4241d4b68b6a12c285c833cb92a41e4cd0b90529726fa12ba82b40d4b91752dccf09730c669ea0a95d42dc5bccf424e50b3aea0c3334334a90512e4df0b19672e4cf18319e5ba4a75859c548e938cbe866a4a2ea8da9a0b3a1231a28ebaab227ab184eafa1792fab184eab2b79962c607f4256f1091912a4b933d070cf29a28c16633caf98631a83ab207a4d42dce516d16629e59ca399e669723a4d5) (br 132 (br 102 (pk 6 11 0x1c414eb195917b6153d02e4cf12910a598c33d40e2678af829ccf58db13956d0bf0949be2fcb305314e2cc5d96f0a728e4782288f1467a8af8ef214cf16f13625237d431293bc23c7f29575) (br 103 (pk 8 14 0x568b198508171452cb198d15f1c57241958d5bd8915f13f2f658c8f035204ad0af91e5648d856ac69e838838ade2be5653f15f2dab185bcbdabe58cad434e50a59632f617e34a8d87597b2056f15f2de58cbda1ab689f81e89e90e10ebb9495bca5b0a4281fd7b07f5f42b58d02d1b45246246958557c395634f4a518516f3aabe8b93d45b430a5b55f2c65656f29631a5ca6a2e665c5dcc9ada62cb38624b71de15f7045658b04358cb39475bc8f0ad14b0ea952b190a2ce58ca594a948a384bb1a5ec21cbd14e2cc1963f97b2dc12e569be29e58cbb0a5b6258c1f461af610a3695228e5cc03caca962d6092b6a9e51a360211f441cbb1be16e06a126a79521522dceb1d43bc5b94a1be2dcf52e575) (pk 8 12 0x1225c84e95a1363bca30a490e2925b857d6f2c485075875ac69e94a2da59c479291720812945c97629616242946ba85c96315917220e5dade9a8e789712a1630acaf86d3d43acc694a2be9a859cb31460972ce549d6ba83a89716f59c53826d0d2943ac4b838ace29d750b192e29d3532c2c44388698d2944a8204870a54a5751314d4bf37c2de078ba97a10e0fe4b85ca0eaf8b7a6a50c5dc529310b94fc58d073bc25c60c6155f292564baade2ea60d7d08730617aac95f46c4fd0d2dc15a4fc8715f05b21cbf37ce5))) (br 114 (pk 7 13 0x1115d4634342c4ada4f49a86597a9888d8124ef5d40a525334614275253ad591750633ac9fa9217e0055bc8f1c60b358c11d3f24a47c14653ccf0b199e59a36669522da0bd12437c18c06ab196e65aea2b29ea3617e86820e3f99627e6f8cc9591d65ba4a1de29416d0716613f58cb7354b9) (pk 8 15 0xbd10a4a56d12917b46c1256d30c1f42152911e7583ad4b09a9671432cebbaf6b1819d6309546d4f2e43ac61853d4b0538da59d630753ac9f9726f82f47d0df2e433c5b9d67186795f1724a42ec7f08891b33c59cbbabe29294889a9abd87e5f702967c6189fa8e7584d8ef01d2da948cb94756452d491841e41e56f1aa46c2365eab217758d290ef525c90c2a961664d8ef292d8857db929244c5e56314953c2e417ab194b4a5252a446c2b2c294935446c44d63534382a488891b56452446d29724525b1152ba82a53f0a590e2e61525d4cf1753bd7757c6c54d0e953c61c2be3bd795dd634958d0a5b0633c53cb193f163494a908dab224ab19de0bda36bb8eb2ce4f55f664cd)))))) (br 95 (br 126 (pk 8 15 0x28a6a85681998e2daa58548bd594a896716d17a6883c8bb9ca3445b54b2a23a4c30778c35e4b996703c88e18eb99675dc092549295b4cd08f112306689732d63064a56d1b90a919a94ace54413630c528e30c3334a91c12c5790528c32a4be9513a5450a5044b326256717d3a54f4942b4b29392a216d2ca549be0d218e4e56d3445e464d392a218e5d4b29d6a78a88a791e296b782a8a5354c30791526689fa628880d5791522cc668d10cd04b5e4d51750a938c2f5651492da5ccd54fc345510c1aea0f23342e64e9a2bc8618ad1075cca951513) (br 162 (br 168 (pk 7 12 0xd4966b196f2d618e30cccace1023066e4d5081334186669520a51d630ca933d790d15646bc6384d8c75e425d672e421cb78c33062c6a69d22ca3062e4a6ac62f2a7832d075ac2d6548e316656a261865b4b796b29e0ad6442dadcaeab386ad6761431c748b6861b0ab3859d8506a8c69fb161d62cd7560c0c5ada59c812b43bcc28c30b591e614ad2a458cb933d09) (br 154 (pk 7 10 0x36e41c7284b872a0e5c8729521be39452c3ad632de458748cc8df2e4548b09ca3ab4e1963542127596e29c42461475972638cc9752c62ed770bba9e0512cd093958307918639458c5ba1216e2ee2b4bb2e420e568bb16344c28c971832eeb98898b95ac41cc32a4cf) (br 119 (pk 6 8 0xb10678d6548be89faf25acac9d2928638429850b15b5311852ee18eb996b0152ee0da63b067487293133d09) (br 189 (pk 8 15 0x14b0c36acbc818ca51260c2b56c5986868b1a261024c426cc5ae68f875898aee15261ade2c62c64c4a705131c4e4145990df1aa84825c632a56704998624a4d85846d1d57702b0c359cbb874a6225cb70b1b4e166bbaeac1830d250eb2625b8a709331c5d5772962fa5b45b5752c662c234528529522ea6aa120615dc395312e44c4cd06d0b69aa5d50930d674a42ccb38b39730cd6e46195232259ce905d952bc818ca916e1262c45b9362c62727298686830ca716e89a9a067234868d117210221a6195233447c11a3f8eb186568619aa14a688cd08d2e46641723395a5cc1dcc32a567089834a1a528ad1721d644c619524b8518cd0cd0a30d61468689730ca929c2ee5291317233412c4b84b95228ceb2dccf) (pk 8 15 0x2584a49d35437cad113186668a68718b333c0ae6792e0cd0ac8398654852852886986548a699a688c18868d39072e667a2626c23cb999a24a20eb591330c25c4fd6f097306b1883ae620e61b522ce2ea37c1d672b5a8f90d10d1aa585a92e412c688cd1750c369c12d4d2a43445ac60d3f2a4a30cd13f11325c568409865499e21a344344cd13a14b494a92e5790ba95230619ec994b39452cc9b5a1722e658d4d18b2e62e44db261cabba1a9c84789893f37c6382e4e5136658469aa16235418d58cad0d5234e513f2a40ce568469aa5cb7227e2c2658c29aa15a0b1354b085995a5b89f95272875977166bab060c991a728249672fa64c810bb2e43ee5cd610b1ae6428b38b599b23c33640966568569865499e84830d8b1912d635ac599b5d427eb98c1b4aa686a8cd0e319a19a618e08cd234a90469526882c8cd1a22a41529f9be4c4b90b919a34418c2b4c31395aca933d634a56d))))) (br 99 (pk 8 16 0x3de2da2e4d125223ea780de259d641c5cac615f53426c28ca943464d1116509301d26c594a9294274b1a0e5c888826c2e46d0432a4a517a2b442aea4d4b19d69c8b296d24a193294b18b1a0e5c827c870df12523ca50529526882ec872b45c85497a75aa24c412e3282a9520b7aa29a95a2745ac950510b30f22ec4790e58865821d5157c9f0b124c2a45bca8a6a0ca658eb2f4948658b3abe19677843aa25280cd63052abe12a43aa22a20ad2cc874d4294519366aa120aa222c5874a9e56414a408b35b4166b6ae63bc5b53117514d57c778448ef24d630b194a152598b196d4c509021c81081494eb0552cc5b54d028966848ef544cd) (br 102 (pk 8 13 0x4c4252c6ada19e14a3a57757c30c538acace12a30c98898adabbaf61660eea796d29a1665e460d4f3160ee619d610e988c6866525252599311d21665b5095dc47c5b53129d4b0a52b25845bc3a4b90b73556508f05baf6b3aea0e52cc395315b40b94c4a703fa625ba263261e32e6bb8a71772dd8d1611615357b49411e5b9133ad630a513a444748cb14e2625b8424811de29c1c4a91b41cc5cd1306ab1a8496716e24a77946087204394ba859aee16661d135b4b38b71654c4eb4fc2cc9f94d14630abd8a696e29c42419e84986b382a8a795f31644ca91862e45b9673ad51) (br 168 (pk 8 12 0x152614a690718d0b932633d7b564124b785b58d2f65cac60c594abd8528e963428c5c99ea7840821cb708f176b682c8dcaeab395219d5d49d1652da564e51791630632e4ccb0e2f2b78ba96e59d250cb16d345073ac5d46897d03496d0b7294a938c164c28af88f5d462d650ac91e4e97289823ceb08f5bc5981a875aea3a457c9f8274353ad8b0875f42ce75ade2ccdf0479ca26a74820cbaace3a56f2fa658a796b05b91e102bdade34e18d4d4b2b1659cb933c1b433d6b29e4fcc296d05b16633d7b06b16633ca335509) (br 156 (pk 8 14 0xbaada0f20ea5cab22ea4d433c1aa84b26b6852a9aa783f8ba8678d55b433d8b1be0ca254ba8b69aab0a1227e63c1be9fabe18633c53ad627e5ac5daeeac860cbb2d664c5d423c6aa126794d53d8d0728d55b42cc28c9a889162658549be0e52149a8429352f4cf1353550906aada2ee58c63472adab2972d88b18bd3064a458c8915f15f306a794a16d3944d49d0e5306889861aa2fa1aaba8b3aca52a120d54a425c5483b8da2ee3f986598ba96d0a92da10a2a5752ca1ca2faba9652946aa121772ce5d9722ee222548971091295dca330ccf0cf067aee59d4f64c1fca78bc872986b6a9abd82045b95a2da32cb109b3442c66795215f15f59c1d4b75d459c31ac5abe2c66356d59442423cb7394b90c597757c16637d095ec0c359d7b0a92dd750b2952306728baa3eb6ac21ca5d411e62d752f2b1842ac22c608ebaada94815d5f1672a41caaf96e718478afa3e37cb08e34d4eb) (br 132 (br 106 (pk 6 8 0x1290cf4fc41c8b0a516f4d44d9762da4e86f97509d4d46d16716e0a5275771292cc2ccbb0bb33d7b1770b74fca3) (pk 8 13 0x59d7b1672c6758274eb0a913a598b194a5b821d670528fe5b91e07f2dc972963aa22ca30651022744d441ca73943ac27e409ca16e2c652d35274b90b38fe2625b8b1a6a2ea1ca9ab1a1123ad7b2b406a4282483b90a5d83b93a5883ad6f05f26c10a2d87592e5b8ef2942e441cbd25221a5293f28ccb0a530618d69c94a6264c16e59d752ca4d4eb18d13116e2eab38a53ac59d7b1750e51d6b0a520663ad5f5bc28c30c53af62ea12eb285ca6a75a961651b45b8c194616d2a4eb4fcdf05b85994672935086a6a3689488f17716e8694b13f28c2dd7b0b708159ceb2145ec4d4a316616e4485b84088b2144fca308723ca92f423cbe9851631635b41d642b0abd840b1a2de2c6635290b7ace25c394b723d7508f21a9a95a05b9675d5632962ce25c9f91e1672a42dcb3af6b781a82a5635ec51a1a528155650c695a9a82a5350a91b43ac16d7b295752e4cf)) (pk 8 13 0xb196d23c2dd2929e14b4a4c312944c3aca78b39072265ed632e4494b6834867ada9489f96d23c23cb90b928c16e8985ca96bd9a20eb27eb683c93f16729459cb958c47d4f05927e2cd1337c16e6f96329e0b716447a267182ce3f95229a3c867ada56437ad486896659c2dcb38795b4ac9d62f616e759721673ad070ac8fe634d885684294a5485497286816cb915212e14aa795916d4c43bcb928c5b433c52ab24c4494b95ec16430c9496629e14ab6a3e4c4eb52c4349483f90d262564b915f2520b35b42e567494eb4fce5)))))))) (br 103 (br 84 (pk 8 16 0x28c4583e8a2a5203e57d0d0870f64a4c72b431c18ccba9e252b194e2c622c15aa796728c8f08d84596e23c28c47a9e688952941e4ba8baa1224a4259f1510252c2a29350571e437c5457917b59d751392a24a8baa4aa784d4a8b5e312b389e90923c0f2a794eb181ac3bd635148b0569120f64687904895a438a524cb90c98b746c1f48116723c528b182996e2c6b38932e428c5684d47b2e5090b294e58caf858c7b18b4d4b954412c58cb38932c25c8c596711e56a8a8985283da4a0f64788f848a4a11f1ac790c5ace5445d563163424a495f23cad113089a8ab38a514f14559c1f4af967424ad1652dc59c568ee28a2be58d512ce0d68491e1510a414c9e94a615110568d657d1f0a58aa59ca2858da72cea8a4a5c9d61675142cea295144c6a4a888688d9255e47723e5c85b5750518fa2ee8f90d51452d090e528a928ba8c5840aeaa2ace2ca29ec58a2acea880d84a4951ed6329cc3) (br 92 (pk 8 14 0xbbaf66355915f3ac5ccbd9833262f6c5ac61de2dd7505d9debe87a8a5081354c688faeab680ccdf3262dc45a6a2da079564b1a6a8685856310d0792356d0672725b4ac9610b0a26b183caea0f245a6a10e58c31c912dc0cc458b723e77a8a28a07d60d4f2b2122bc82faa5af2b685e4912b2af818c5baf231a5ed4f29657c2f6a78a2af2272beb5eb1831d6528a055595250b292289b161224f4b697517524a63acea88c583eaa232e5457d0a291a3169a8868aa6344d4bd5b42a2296b69ea61452ca8a6ac486248316d5442a2a2ace31aaf95a2da1772ed350b39bea88b735457cb68d528ab089a8b3aa22da06359cc5aa23bc5b9ea35e2c2779771b72ee5b96758c102a89350892dcdf5d509) (pk 8 14 0xc19021020f2469860ae5b88f03c996066244bb079146122479866a87a8c30bb3949509522452c584b6a8a2da9c9752a22c62daa2847a72272a894a16d06924aa888d9510fe9c94a638899512ec24418d2927210a47cf5175161515132dcd1151072af6544544528c331cd129c1a229e9a89aa1a3c89292226a448778489a2948b685d4953d4444eb14f4d486a721ea0d2758beb122369caa228a1e459d290793ac989ca0632dc16eb082dc4559c59d5f03c98b59c62d5f5458517d16e0f2b3848abe2ce57d5139418e23d632be2c6a8a6a07920d0d424425492b41de8f91b21a1672b4ba856abe2ca106a5844aea58cef08f21a9a8438a32dd0909298e1861a2aca360b21676149a95a2ce21c814255108f15a2ce58d290a311e29c81394bd))) (br 111 (br 101 (pk 6 14 0xaf91a28a4d8c71751a752cc397328e544b38a39674c49f843b062c659d2909f1510eb59c7f043b2e2babe5c88f88d04b063896b394708b2ce8f90e1664c457d0d27cad) (pk 8 15 0x122035424988f21311e4b706b15f4249f03cb061094c45447921cb90ad1720ea57d092a44244d5392c42dc3b82a45c8f67781eda703aa3ec193629c26d5f29408e29d6310957c2c643ace948294eb151514989fa2523f45289b056a12112a296311f28e4d96e28e43428c4d8d647cb911f05116e26a589294244a47e9362be4a4b92ccd51612be28a5457914515f544e915f59c084b39632be4a47e85ca265987282ca36a68589d612a3a4a28fd01559c514b310c0eaa58d5ac617b69c534d5863b6e4d889966af8b184e49b1dd7315118b2ea4c54b1665ec948515315cc61453cc5aa2afb2e1633a44a4b915f2cd671fc624316c3ada17521c5b54d53c28acb898b0e2daa6ae60da29abaace8f8728b988daeaa29511291667593151cc3)) (br 106 (pk 8 13 0xa894509d58c244868e914d23cbb0d109d1fa5992651c5d4a4834567072a8aba9492dc18c4e9394d42455f47c5444885d9471355cc1a25dac6a28fd41c2ec598c3145234515350bb26c5ec4e45c8bda8a4689b14f1475153547c0b6bd88f8bb2442f65b4b1a5228e4fcbb96360c344488891d2a6a8a5b9960871d447c4e8f52dc9a84e8a511f21c1122ce948e961422448879344b726aa28519630b1b82b6843828ac69a82dd3916d2eeb1abe848b3883ac629eaf821c79564445390c33a4294a38b69750c5b06c2ace17d41d63030aea2cec2abe84aa22da3324a5453f4c70e92c62a27a8449591d24a424d392a23f447ca4929294c704f88615c8f99611e32c5191f2e4ef) (br 99 (pk 8 15 0x21a4d420c910872242252906121a4d53909a96e23ea785d91f57c5d44355f59d0907926aa8853c7f1352ec8f85ba8e2c6b38b3aa22a215121cef16320e5bb060fe59c7791f01b23e4f84785723e5babe13929458cb3a8a2da92a525c88691f03159c518518bb9675d4434989670baace2eac68488d95916742423cb9544bd0b117210e12910e3c89d2e4274b108f2a5451310c3514fd0b909d53c2e5590b9515511350bbabeb289a84d4bd18b60c2a5a503316e5dd5f595631670fcb0a2be2a8a914f2f5655442a23c8bb0831523a836b06a2a127480494f1255b42b43e96d24a758e596502290e28d4f2944a44948f90e5c8ba8368b71522f2888a3294444eb04e94a5c8275073d456421cafa22b2a720ea2ce9485492924aa68ba83c9635345ed292dc4a492851a9a252839de0fe51c5d4a30872e56d5145b4929392360c346d453f456416eb390e07eaf8a298953457d1b544d1) (br 101 (br 94 (pk 7 13 0x7b1fc1723d8af97560cb71de29c2dce958c1fc7588f8c328d4b0ef16e9f84e8f526a3ac7487597729e1868d93f2ce51a7211f21caf823a6a23e23cb194f1294c44c43d97277806c7f2f63ac0baaf9225b9ca0ae2c651cbaafa28e53caf96346d51) (pk 8 16 0x5d45155115f252468ef12907153475847947244b710928a7484688389113a5983794e15123429ce50e528a5449d30c394a888d0a326ca50bb12929aa296e6888683c89d34441c9109d22412268a5208a2941cceb1ea4d486a721493ac989ca1161deb1860c94ac65b90090d57c21a5b95f59d09084a8a46d512b459c212d3aa213a469351362ea4d51f1310ae47cef0b38fe5b89a97513105f47d0709a843aa28391a15121cef1512c62f613aa28eb2c6ba96ec18664912c64e4848e51de0a2394848ac8f505126a3d50910944c27ec6aee2ee758bbaf623641d631fc65c572dc4d4758439ca13a84a3eaf8b69631de2da27486a72163514911071362c27785290d2dd0917517b1095d4b0875abe306b196e3bce54a4b9)) (pk 8 14 0x23e16e23eaf91e3f45148691b07f28acb80d8911d6515291453f4a917a1635d4318ba8b321c62cb080aac69485449d16658c58c9109d3ad5f09a8be2da51cb391e11b5d4055392dc1225babe8f97212917a016a694626a478929fa2524949a8fd1b41d44942e4b323e17ab3aee11f5b58516d535750a5a4a444a6aa2036a494e0da5243957502caea9c8a588d90d5dd4506317a7e854854aea07e3942a4a351402a8d9faa68a5aa21225147e8518048b3946ba8fd17551577072ac65447e823d672eaa2a9a5b857d4d15f3942eecfaea1972dd4547c5642a448ac65442a45cd6d16d58c534a3963545450a3a8a7ea0e16d5145155116d03793aa8ac614d4e459d752a2af947081172a585ec594a6abe9c94547ceb15918351429ab9a3e1292e4bb3bcd1))))))))

set_option maxHeartbeats 0 in
private theorem part4 : ClosedState 279 (0x2022000308000000000000000000000000000000, 0x140401004000040000000000000000000000000) :=
  br 146 (br 103 (br 171 (pk 8 14 0x4193508158411e5e8d14a42f4688a115a1020765bc9495a5b8cf8ad34c59459c58a7234618258ad2564b098a16d2ca32e5957d4e5353541595b49a9aa4a4e509a96a2c427cc529a7885689a97a534789b21151ac568488c12dc5f4468b688d28c5bccc85f9466098a1911b41429c9829a8ac9352d45f49a8be81d982629ce06d0a93456d29a2e22522c56d29a9a8348a3152629e22de3c4d929420c0d62c95d3543f83548f0e75742348b3145f44988b1825b84295d05855d3545698210e2ba6a96a698a91e2364b9) (br 159 (pk 7 12 0xe563439478ada2f416916a6a862962594ad18b16a1f6568c55b459cc08c79a10d5654b6ad2364594b52f5611691b21693558b0c11b2b082a4c53c54d068ada3645e87781a5691794542dcd935434460cc53c54d2941e25a85b8b48d92f458c3156f5b561169036ad2167354c596a698b8860ad22d4c50fe2dc2dcd9574b9) (pk 8 17 0xc50ad5b0a09e2585390779060d6548c558c354634f12c22da5f4245811b22facfab214d23c2526a96e08f534ab1761b91bc589460c56256105b91e6985c8a53160a52525b916252558bb040b12518d36dc1e26283158962c3cd6d1a6565bf02fcf35b43ccaf1b3294a0b1e1e209114a788469151826a85cab217a2b55b3144a422cb915929a479a6cfad230618f5b5070a518a35465de314134c8f0930d965c365af2dd6359c312d284597910a69416dcf0976ecb58b108f3159f19f58c624ac9af0b7644b181a4d52b22d65cb3e57aba0ef2f4b686996d0ab39420cd958c2fa2dc1b4d34540c53cda55a41424385bac67285e9b2ac8364b70d50f13143cc588568af14a2e4c519b2dd891953121e6cd8098f363d6d0c4ad61e65c88734d6956c3cc284b69594d41e6ac9693140be519670836bcb71cf0f10f1182b485b4d52d4d316e364b95756f))) (br 105 (br 92 (pk 8 13 0x17d05eab6b483cd670872f439eb39aaae84d8bd58c252ae8bd15d3547caae13756c505630fe0bea726aaaec784e85955d2645a4f915616d15a5a85a56d45416cb48559820ea18c559652d55d35422a6a96e1e613aae97a10e574136479aa2f42ba798399aa5b8beb785e8d68b78c55b5610738ad5b5571671e612a588694e71b25e8ab96b0bc96a3658935416a2f2cdaceb2aba9f8574d115d2642c2498993e413636823d5d2724c9aa2b22724e86aaba588498990992843548f2f43cc2b8992dcbf) (br 77 (pk 8 14 0xc787391eb49610d38ae27c73aba0535a4e79a717e312c7ab619319c2fc5a8931562f44391eb185b42917a0d517ac980a4b53cd691b25842f4ac9930bd23d630bd19f0d516a315890d52b56915973c455a70f33655b02993e13a1325a8609992ca4f91e08d2d5a70cf91a10ec9830b4e1aa5a83548f5a4bd06d17e0a2588bd0d11622843e8c5159264b53cc26427cd517a17a689b2aeade1e2336b498b0b696a364b4814cd562d5d0bd09116d2d4b48469692f48f58d3f0bb04791a5a4b51621623153f15d0b55a49f8398b498a6c97a29a2fabc98f0ad2bab693917903696ab78be0ee2f231eb693e9f84e49117a0da568114acad21390dc8d3045a8468991692d45704f98f3040a4bd15a2d49323c2ba2b8ae93927cbf35557) (pk 7 11 0x1f21f2c085f85f9aa1565e86a96e6c8558b13c459c11ead96767c11eb395b63c35427cbd0b72c42c5591415856f0d53bd691612fa5a4b1847b1e9c8b48d91e20d52b4b686f4ad2dab485059516b00d654c796d5a4bd5843a46c8b58b3ac211ec5ad22f2344f15353f0e71790f94e431458ad26a86a8b13c4564a686286a962b486a8b13c59f0479ce1aa7895a14d15a6a8f90b387a5a4bd36557))) (br 108 (pk 8 14 0x5842855d2ae0822b2418b09361565e8568bd2f2b48564d555c11c6286a9421aa5947d18917a5cabab781f4d513a5045e81425cb12ae858c63452acec4a9a9f82ae4196e18a2e42bac48c5852acea696e9f9ce0f23e44dce717a0ae5085e9522ae5bc06a6a81a8d52de06ab497ab389e9d220e5096e15a0f2a68584bbad25e98a0b4aae4fd4d031b7a2deac862a7eae8b497b2c641d3d0633020a35e57b18f41c27cb498a5e8b086297a4f4f91bf27e17b5949a8bda9aab9ce0aeb129f86284c97918a5eade5b9360b715a16e9e9aa1d22a40b47496e5e9725f850850a0e06f4fc63cbba0e5e85749f96f2f4ab15907d5742f4aeaee15d3553f18b534b70b713a2d25e89e8838b703d8825597aa08354ab0bd4dd5924427a564a696e0b74fcbd294ef) (br 104 (br 119 (pk 6 9 0x1631634dc58c564b48ac96aaeade16d5757707b0932d4bd02d2de0565e8c52fc0bd62c62ac22d2ac85e8af0ac91e5aaba534b7) (pk 8 17 0x11e04e9392342c4b505a8ae4991e4d81e23d96923c25c9b314d517a17a574a68e505b56955c6256129a15d29ac58b498a4d8608b529a529aa11523c17cbd157146ae97211a0571c423c9118a5a8a91ca1825c85a8e521c11e5a8e558d6f2dc08e2ae4d8535613142dab086aa9a0be5283146f26c5b4b92dd3f39c2f62ee39cc15a41ad3906b16939c798728019ce3cc33a3588eb69221e60851b45a91e5c8b394d2a406a458a5172122122398931164796e2b62ba64d6f2c65ecab8a086a93a63c2dd6304c9aa58401d634fc5ed371151592746089115d5ec5baae3425ec5ed3739c8f26c564b497d1695bc2d2b7ab616a29ab4ac22ba9b87984689d354274a69322725e92222a0e7304534a95a45a4bea725298a5f85d8e731637e2d4c78f117a39c8f01226a4b6a9a575691674e45749c89d564d514d2b217e9c94a1ce588b49f22725e98a2a44e4574b508709158d6f2dcaf)) (br 115 (pk 8 14 0x4e8bdb5e67c33e2f62ddaf2bcd528256c272628314f35a43143cdaf0a69e6b4af61a117d5a4c48bcab2ae8ac8799bb5a54d0685693157b03d98a5db3eb38798b709117d2c29c83559f5a43cabe961574c505e49b0368e616e2649b3155d19f56d772fc18acf8e7ace0bf67c3cd5b5a42ceae823d6906295e18a5cabacf8314af6bd7b4dc2dc488b909b67c4e44d59f058af29b9610369694dcb093613720c4e49d294bf0cf97608b106395350830572ec4548b3142345daf61165b8694be9773145dd350628d62eeaeada0b56fd7b26c132205151794e45b5691692d4a516d16e5c97e6aaae0832fc2ee5f8b297755c9b0a692214d59d692ba1365a8bbaae5b86a965079ad25c8594d50f15c55704eb125a4624f15341e25a5571692ca5345e9222ba2745a4bd2e5613153f) (br 114 (pk 8 14 0xa32ae4da7e1892844a8ad0b4ab258c5a55d2ae4d84d8a32e46345a4b6aae1892e55d09b5353f2dc0b4a69590e92520b13a48320e5b85b9574d4734ad809c571792b6bb81ba7e5185e57b1595b557041ade1d29f96e2ee58c5e49baba176aba0e4d85e95d27a20eb68b1845ade4fcab8a32dcb92fc2fc004a115b2c6574518139764d82ed5d29a5649ca6a2722e42bab492909b5642c44d972b796e578b584896e0c657858d3756406b41cbf17b1695bc9f96e1295a42d4b4ade4dcaf57426c5a53727ea69de2ba17634a5f4af08aade5b85faaeac857a720b75dc26cac9560bf2c5375a44fcb905a53705d95eb7ab24fcab8b93e4c5) (br 119 (pk 7 13 0x1792c22c278816e6084da6eb7ab22d2a68585691695342dab094d3c53f1610bf16e5a4316b4aee141245634fcaca7208f5bc2d53f0b501f25d7716f1694fc5dd072fc2d4b485a9695bc2d45dd694fcb70bd8da5f47889d2d211e5a85649d5ac3566bcb52dc594c48b289f5bcb1a6e1296346257b0792d44a4b69895a5772bd5d) (br 91 (pk 8 12 0x2720c116a41aae2f628d5d03485696a2e55d0b94540195e44e9469c95e2725a4ae8b196913929428cb959c172ae8b50a52524185189b11662aae5f86341225ecab90211a5e8b15651515b08115a2bcb5182282bcad20b528469c830c113a6285e4b504491e60816cc491e4eb161821364e8285292b25a8bcad2578bc84783e94660972aeade15a5b4c68b0ac618d5e4b696555c594a6a2a29a608b08bd0bd5b455d8d0bd3056901656d5a4b507d14631253569165165304b95753f) (br 87 (pk 8 13 0x29a11e314f10b3ab2176a682ed5b09b534f115b2b218956cac9365aad231a26c0fcc501397e9a85f96730eb685c93e0bb1b428d790bd97e5b5695dc314518629a95a42ecc4ada788948cc9291f44d428d895b4146cf97b17b284be851a6e59d592743ccac8508b697e1e64dd594d42fcb284fb125f4c393703ea0ebb9365aaba1895a4ac8ac8574bf6249b85faee4d8c796d18f6242ce2f5695346245b5695742fcb6967564c545411c2da4d4a115b2c26297e0f32c262b5e2c61e25a428cb4aba564c559d39) (br 95 (pk 8 17 0x4f46283692e28c25c5a4b15b45dc5dcc78b69792ed574e42243c83c8a14a4ac8b695945458c22cbeaae5dd392740d6468ab9f64f41556909e93215727cb491e132508fb06d13e62aba08327d9f12a25c264a33042f26255d18916f2d29b9575643e44183597941d6d2d44d459c8d18a05a9775b5071062ce468c55a45a4ac8ac8bb9362c69fb120a17356d0408da102ac84c97a62a2a1f61062eec49362ca106b697d1795dd3507916559cac85f46d08d1424faae16555d3f315392445b4b293d29a1365e40624db125b46245b45b4beaaeac98a8a8a68bd83696a3049b1cd02d26c564abb32b683e5572b22f259cb6a9a17d1b4ac94d304c55a45f4565350509692fa1f2cc98ab6a725284e46d0288b19572ba7d9791b4575075b45e93d09caba1573ed6d09b1674dd7b234b9) (pk 7 10 0x2ae4e41e4024f12d2628ae8ae98a5c89b846aae01e5a45f55724c9b03193607b2d26286297208d3c4264b526c8f5bc29a0d6468bb92e29a0b24e48d12e5298a26e02a1694dc8d314b91072ae2ee9c855cf104f5745758716916955cb55bc9b27c2e455c4b8a696f2da0b515c9323c23cab93e4d85e539312534b0855d952ca2c2a685196b625693153f))))))))))) (br 154 (br 183 (br 171 (pk 7 11 0x2b29b8c0b0a1b2b096d1810c534c6c94e036aa26a8489153743548a9d23c67081f4a53c4354c898931e1c2b8ab6302c2ad61593cc1a46456d1930e8b36b6991564d50793745b4e50633642c25b52902dcd56455906f3145dcc9161364564cf3855d) (br 174 (pk 7 14 0xce85aaf25f4c48c4ada0473155909b2fc33e4d85fb120c6649ba1291b44a43e96a69816a0d86f20c2982f916678ac83e9950f31decf83155919ec6b160bf5641b4bd9ba33d9118956d6b0c50a309b5e4cc8fa312324c8ada1e62d4d30519926e8b699e0c9375955841e45b8caac26c8ad82b5cd62c565910b506796abc8c93321aa324679b2b083482b85a9593145e8c92bc364b73cce1) (pk 8 19 0x538679972da625791793a41ba604cc853b1ac58538e96444541cab1b1a605791b2b58518d90b708f2bcf30459d21d2d684599d1aa5e8244e932abeaf209e354c384782799e1ca33c6a8c92fc354708c92dc0d2c49a63bd8b0910b76bcd39c710e38e1222bcbf1dec78c96446b469d7d5e43946e833ae89aa2f47281a9ba17abc9220ad2fa6a8bd035374649c2d88cb83e8af16e2fcc7b220fa6b5795ec2644f4d519963c2dc7794a38433d972f26cad618a1025acdd0d3192708799b253aa219526422cbeaf21920bf354384d31a75446caf22f2545873cc0be6a8d30d3b226542dd89048ba2c38408488c4b7a6a8664a31f270b6216e2fcbc9b2a8ad6ad8ac84d8e119e6c8708569aa2f4628749ba1d2314709b20a724429cd96541aa1c8cf0d52f57954561))) (br 171 (br 103 (pk 7 12 0x1422dc70ca898a3323e8ac83eb324c84c99f5f4284629e21e29486a878ab24a4b096a1995b41622dc4c9aabe8f11890d9685613ec4e41549905900728cc5029132608d904c989354cfafa1ca9482eca118a7885f56d2525a84545a9aa36420cf13eca515d0ad18a3645b4fb16a574d50b52bab085f55d4a4e1) (pk 8 13 0xb5354648d92dc1624c8c516a3641e44792900d6042c41bcc118aae862b2a18a5a9366982fa6e8c917d2ee6a8b597d0b59aa7091e5d8478478478d557591070ae2ad85ab0a69b3e09135418a6a93629c28c28c9b06116a7091e0d51c24784796a1f22f470ad60fe539a6c78c296d20e31a544c5159191544991515f43952916b29c304c08b69ca5a822ac284e58d5b4b08b5aa26a8079b27d8698dd1ca16d394d50d53645f42f66ab2214618aca98158411694adaae8315bf29c58439cb283699f31ebe977036b9ab69aa2c26c9f64d829a9c8c6aa26a8dd18f29c5f4b68c09ba5a85b45947356d4545a9aa394fb294bf)) (pk 8 15 0x2c256c5343e83e99e3843bc5f9ca3766e8b098a0991a472af60c12f26a8f16356b0dd0910c69e6b5857aca2dcd50af38435470992c3939025279af62f25a95e2dc4e4649ba16e7284785b9aa70aba35e179264384af61c73c136d48649073841ce4d8839c2b8b3e15ec3aba13259428d6106991e39c41ce1049047ac27395e15e5fababd80bf69cd53bc3bc5f9d2b1a6e16d18762c7886aafa1aab29614e42dc37433248ad64e42d5612fc192b08cc9aa15e7898d3bd630699de0bd5e49916d3c4b089c8bcac2b1ab62f20b5584789ce09b28cdd13934c1bab099233e12e16a5b9de16a5f8779f628c3242ed79142272146bc9611f43745e47d2d4146b098927220ebcada579aa1e21af1a5613026c86a8518fb5842fa628dd14e9c86284c96a3244e4d93bce157577))) (br 158 (br 131 (pk 8 14 0xbd04d91e2da5f8ce8af3bcd50ef2dc7082e4728d95042daa0ace678ce93731663c1c22dd892daad81b2d5b1e0d54dd9f04a8e516d3558f58c6fccf8378e12c2c7acea0835561316b585b4bb61d6904d9672ec2d4b397e1722f651c69d8726d8904faf62fcb71470af2fd6d0d79a7172bd856d9d51cef14709b2fc779b22f60d52b43643556d16e5cace678ac98905d9424d9ba0ab51c1247796e3746c8228d2b1208ab596308d51c51cd90d5394cf3855d05acef0912d25ec2bd6b2ba5d8b59632dc22c2d6b1a822f69b97e6a8e10af0749aa1d29b97e6e8458e50c692a312729aa0b617e6c8559ca3754133d51) (br 166 (pk 7 10 0x3a4374cab120af23d8748423c564d51a55842bcf158c45472846b7e1aa0de72a8216e7d8578b761d69047837961504c3ad21c207b39c6984797e3cd6959c3443a58756d3718122a22a2c23cc698b759d691652da5a5871873ed47) (br 176 (pk 8 15 0xa09950e9374374688d9129282678ac92908f5047497a1b22bac486ca823a4e12d4484708a096b5ec2d62d669d636555112162418f6256b18957457463d510b5625956741e25a56b2827484859516d1fd1b2485955742a2ae8a89c2b5b161b22ba5a56d15d624136489895442c6274b71cd33ce13ecd52ca3025a43047c8c49513cc35e2fc559de2baa884e9a66a8574d53856f0c99aa11e3556f58c1f40fac789f1de34cd505a54103e936ae9aa16a70b3a0e1504e95ed3715916f31216e6a98f5a412aa09891ba0b9624699aaae8254c7ad21b216f66cc496aae86246c8b7ad2ae9aa70ace16a16e19e7781accf31268ade16a59c59cfb5a46045c432a3ecd56245c4e15bc5bd6757547) (br 121 (pk 8 16 0x2f434c6c8579c20692bcd55ac29411c0d6294b5b1611e4c97e6a9a21aaa08ca94106bc8f34c16ac482b91e5b84c8d32fc57ad6ad8b683a4b5624ce86e870a2a2d46aad6505590b75944a46a89918213a5e8264bd0993542745e8ac96a688ac9ba5f8948d92dc3c42d45e9a609f2f4d915119e34cd52e4564c4890aa232a6256d0a891620ccf159374af0b50de29c2d4b704e9aa579c2ae86896b16b5646246aa823121a25f8a717b3163eac496f34c2f4b706aaf63745b95e1ce14e3165bade1412b262411569354af3855d59c0b523cc79a618f34ca897e089d5d15cb505321c2d49f07096a538574ad9a2374294688528913555115d16a29cd32fd6f05731e11e70ace9b8242b3af62b6b4833d215bc1892e2354b517a6985c8f117a1bc4387096eb78bd8c49c23126e95e2f61a65ed6f33d5d0478d78d7ade59cb534c2ce5b4b52dc59cb685bcb52dccf34547) (pk 8 16 0x625215a4b19652b231aae9510bd3745f4ac86fd8d1c2ae86dcaf0f9089624ac8f12155167405973c2e5891c23755d09090a242c497b2fa364788dd545af0cf17e0ae5a4b73ec27431270aba15e0e25f8d316ea8b160d32d48a8e507297ab28729f22c616e3bcb18c5972ae8c8aa26a8489ba608908cf98734e3c4948a096d2b21896bcb70852e4d50dd31a252c39a731670abab38a885458756c3bc5fac6189504624fb17b0d55456b0bd005aa26a9762b23265f86c97a778b58ac9412a26a96e2d60b523c2e56b3545b9a61aa5a42b6b496a16e8a9c2b785a9590d550463d6b59c5ecad96719330eb7834d895a45bcfb51ce9))))) (br 138 (br 166 (br 155 (pk 7 12 0x55d510a75ecae857ad20ad2bcd139c2d226cbb05eccf9365d93e2a234455cbd96926c22454499294bf051aa25a4af3541225d9d217e29c7d8d10ca951354af3245a461c9f17e30ead9a613214668868ad239c698469691a6c786a9692bce1) (br 190 (pk 7 11 0x5742c5891e62a2574b3a8e0e73146993e0af3842ec4f8af15726cd51a61aa39c699a2cf8689792ba67c1a2478589aa34c79ace5f8c69950af57467d790673ecb58b595d3cc3447da8e1c22ce384d50d567d5733c17e6345895111a34cd51d21872b61aabcb1a708ab8a73cd8f) (pk 8 14 0x6289f2ec2ce5e4c533c544234fb2fc146628194c533cd1055db528e678bf0b5b1a9f96e1ce03c9166285691a678ab05588b33c5acb3a7e5b85b4bcaae56c1a25e4c508b2dd670d15ecbf0479762dc344314a48d15b4bc84caf65fb4e4882342c5692ec698b71b53225b4bca7e1692c45acbc95d314cf384644b495704caae4f8644b48c4b3ebc8b49795b4bd97e2a2624b68bc96d60c5b5634fc9b1870b758cae8ae831b1a31e798b75a4524525692da2bab3a8e57867cd505b9aa312cfad208f67d870c8b3e312b48b4b0eae85a4d130ebd845868ada5c426d5d0c69aa08f354cf0a739c69ad62ba0ded28ac971635674fd8b))) (br 156 (pk 8 12 0x59354678679ba0dd63462cc895e1a93159f5ac2bc6659f17963c564bcb4ead8b296d16d69c15e2fcd5525770b69aa09b3556508b1c217a3623e56d5ac2dab5acaa8830a4886eb161f6156c5b1a67d6b0911896346459f0cf3ed67564b1a7e1c209b3142d2ca9592f4544dd1672d216e6257963423c688e717927c5b8312e69f617926c294c5344bf048b0a3946899eb683ed6d09b375653546245acdd06a83e93e5db3e36a1a25e5890bc98a3459f2fc08d23c03c5c8a52fcd508d3858f08b0689853145b9aa1e65c8dd058d855ac35579384cf5f557) (br 164 (pk 6 10 0xd50b716d18a3ce594c4aa219ecf9aa9f84884f97706e9229f9aa2ca58c26d772fce90bb95e15d2d4b497e2d69f9e62d259537) (br 172 (pk 8 14 0x2da0c5375890d50d5182c88b6991624645a7574264544b695e1aa708d30d333c15e7085a9a633d895e433c312aeade56d470b68c4b1abc864dd55753f1cf33e192708bd99f2d25c8ae8dd654484ae82699f5f57959c234c297903cd795bd7d1951f66e9d20cc99ebd83859f5742d4204d50c1055354bd1853166e8c58d50d5332c4ada5746246455d67c0a15b41a4c516e6ab1a9f85e85b89d354728e90e51a6b287d8e51c234d8d09115e6e8cf96919f6455d5bd6b03a47707d3141326289f9364797633e4f85e8b52d6574b71512f61f6c68dd0b50c53ed6d16d2f6ae97e1a716e394354e15742dc5f8e50d53856d2e45b47085b4bb2e46f418a489ba2f2172c28e55b5c333c26c1f66aaf21f6cb8ae9c20a3354cf5f417abc847aba0aeb58e90bd0c9574b59c218a7282f5792da5745e4e90fb2ba728dd2fc644735792da5747287d9ba384cf5bd57) (pk 8 15 0x1e6302b58c38b79d2a386885f8b735427d7d16b1a2b782dcd533cb6aae0bd2fa6a86a9ba1222e432248862ada374d54fc33c2b4e70431362f418a488bd0face9aa3840649a2628f92ca6aada0915bc26c26d891c26a9ba0e726c304314bb16f17e4d9aa3757d55c28e578484d509f9321aaab97a1163e86986aaaeb6867870adebeaf20911826a8b697239c0be4fcb934c39c7096e11e57ad6192192708dd2ae539e60d6af21367d89935464826c2849935464b3a0bf244709ba1aa1aa34d6f31e1aa5fafa74aa21212f4664bc84cb126a9690d5324484544649792da0f2a397727e624d52e42bc9f9c21672e418abdade1921925c82e5a9484bd879a7ea88799c2b586e862834b126a8644bc8c5354b955d5d))))) (br 166 (br 144 (pk 8 13 0x19239c6785d8c916b1d27382d652946679e2169244136aea8eb08698f128e0f13ccaf0a318a584558ca8d1244529572fc28cae8d115d3147d99e6e8b497b1af1cf33e4d8beab632a11ec89855ed5d0af2b61321896bcaf5945756961c31eb497b08f61c364b2ad62caae86257d56c30e4c95d615570ac9221f46885d8359950e75745a5870649ceb595e2f6574264bdad65f82b4ca94a1325ed6b2ba6798a31232414a6899e2fcb71392f661cd359cd5) (br 160 (pk 8 14 0x19e36416cbc8d3922365510b59e21b2c3ad20daae83c467cc3af2585690411691f470aba2fa5755b4dc15e2fc33d9f4e45e4788d95a456d5d59c544ae9690b49e2b68c6979179544b48d9078aa2614a5185244b6ad607d6bc3659116b584624b4adab18cf9692ba3c5674fc41c30eb3a720fa3c4748d91852b69baa207d4dc7d96717b0a33849d09b3c46caba2ce2ceb695105b574575611833c53f3745a4c38e90b11a2272574dd0af0b72fcd50dd1d278ace30a2d6bc8bcada2da385671671d278a7e2d256c2bd674dce5) (br 171 (pk 8 15 0x1a5614ae84793e31234470b3e63c574cf1ba0fe7280fa6789f2340792ec8f0991f6344bf0e717e4f87d9792fa614cf31411e704c298a09f1dc6348f264d316b0ad3447d96e083234634bc82fc6361414620ccf0be9822444e97e6898a0c10b1614c52dca51692fa644c399f366322c78c29910d31912fd7926456c624d9af2ae8738bc8149a733663d6d2fc5b9a20df9a7614bc8c999b5b4126c8b1e5f8b73ec9b05717d2d20fa30a4c91a478e71a62dc5acc295b2da1625a57933ce135409926c23c56d5d3146e81264d9aa6897617a26c6e8c52ba11e689a61a20c1294c533cf1) (pk 8 15 0xcf067b1eb18d28cfb0e6e461d69047ad22d63459f0e71a5312b4aba15d39c695896357d0a315613a5f87d86caba679ba2d661cb284e8a50c51a270afa728488e71a62dc37e708b498d3145b8608c696e7d8c5870b3eb58c6870b3ebc80aca31b2ae99e1323ec688bcad258ccf8b48b49a22c6b687d96e5297e0cf22c68868ad22f21c25f41f55d2f22fa68b1a2ba1e6bcad2628b1ada3162d6519692dcaf354244b48bb07991e7385aca30fb0555e4b594a244cf0f31ce2c66787f5b4314d33c5671692f21693156d0b4af234a295910635a538477b0a1a570d6d5ac5b4c2ac63821b5344aeb120fb6358532216e382344ae969315831695e45a56d59c2f2c885bad213a19e6e8469ca1225b4122398cf314708518d92d2634b70b491e1325f9a616e779aab58628d50ab23c18a6a8a52fc354d30d2ad6574b759d8b068ada2a25b4698ef5ac2d2b6ac612234d673c53f)))) (br 114 (br 148 (pk 7 13 0x2b219d244c6a7e59c2f66a8304b72e4235670b716733c59caf3855d1670bf0b717e6156b2c60b70b70ab3bd795a42bca317ebb9871690cf0b75a4e159d5d4e439c27e6a96e0359a24d97e33c2dc6840d4ad33ce10d52de1526785ed792fc2a433cb796e1065f8b959d6555c2d411a5697e3bce9) (pk 8 13 0x1c23e53f54428d5b0b3ad6ac8bb95b5a4354738b704d9aa5f8344d533d570d51075a45a46a8558d5364ef0bd16d354bf05e97207d5dc5e4d92d26a82e5b10b719e6c86aad270a7e14633e19e355a5384374d90d518362d690b916e0cf67ce15f5670708d55a5870bd1aa3c41362f4b92fc67aaeae83bcbd19e1ce0a51f4b70ab9365f8cf1773bc5a4b395e6a8b48b68bd2ee05eb397e0f25a53f07d27e77972b285e89faf259c3642bca117e2e47d870aceae85253f2ceb683bd792ce0da58c5dd690b1b1eb3ada0508fa778bf19e19e19e70aceaea0e0d51b2bb8778f130ead85f8578cf3856716717a2cebe8dd5942ce1069f9460cf31eb3878a7e5dd695b53906a93626e5f85f8ef5f42fcdd3a541)) (br 110 (pk 8 13 0x5884d97a0c6314c90f316b0a16245ad595442c23e9593145dc3cd8916f2aeac9366a857989078ace55d590aca7e18a5f8be96d2ee579aa9c8bb9631423ec15e4e96f0af3c56d0b1a6e5bc4fd390a33c5510789e61e64daf63641f4284b69e641cb50a11aa4e4d350441c1766a9072742bc6793f13719e4fd4909b9e6ac96a0c50c559cbb1a6584c5862863567354b08b59465780b8bb0ab28c28d3f15b55ccf4e4e107983ea0e07e5ec548d93a55109b95e2d46caba17d2fc2bac599e0e659cabac205e0b64f80bc9f34c59c1acc50c5294cf17e2aeb18575672bcd54e565) (br 144 (pk 8 13 0xc299d0d4aceb58568fa0c95bc5bd610c95ad510c1a8e32ab7856aee0ad34539034b52654674d798b5dd6b3bc1466883d8bb2b423c8b05533c5ac655473bc654252d7ad6b796e08b154292ca8b7ac20729c8fa628b783bd6f5ac114b18b74e55909f2de2ca54432a5ab1257813eca9595bc5ec694be969625772fc0ef64d470ef5dc1f4c48ce85b8fa0fac58c56556f584082688698af15b316778fa9c81f42f5952b21774e4bb16e4f8bd89f16eb78155a917930a30abdab2142ca81b55932a6297eab9362de32215eb3ad62ce645570bf11e2eeb0823c991a2ab93605722c0d460ade1166785e45ed6758459d6b2bcb70f305097955c2d6c5ace2dc265772fc2c2478368bead60dab0ace62ccf34c03633d6f1955842b2c5ad6a885f57930a62c28ebe8beaf22dec5ac211662c3265bd8b5dd6b3bc59c614bb822aceb5823dcb19eab961314b9) (br 156 (pk 8 14 0x5246fd6d0a35e4b4828c5a4b762c28c115691b26297231a364376dfad2708368314fb1a562d8d141364584c5ad219167c644b08d2b16b48229b25cad630a2f2614b09b2b185d8518b2979364b70d371c0bc9f04d96ed78698c68c59795a4b73bc5b4146688519325c97ebb82ddaf61c0bc2f26798a0ae3ec478c52dc17c5848f0992fcd304689323c738b297734c22cb70229a60b6458c88fa2eeb68c499f5e49f0b69f62fa3ec9d17d2ee5b5792fc9b03e8b491e5d8d316e176be8c29612f20dabe99e70aae1633165b8d31e72d22dc4786256933cc506285f0beaae6345196923cbb1a63165b8699a50cf94660c6caf21b2b199e70ace17d5e462c6bd7d63462c62da50c99de2dc79af2b48314bf0309e6d79462f2161694beb1a01599e2b2624c567ca302f06d18abc879b0eb48b759caf) (br 160 (pk 8 10 0xe70570a14fcb700f05096a5b9de1991425a8b133c2dc214cf2ec13f674589a616a4dc4e97e13e3bc3ed3f077189654364fb5bc5ecb7a6eb085d96330e13e2da5f85f976bba0e4d851867836ad62deb08b5ace0fa19eb3a0e6c80bac287d6bc15633ce109934cb690759cb52e416e5a8208e10b55b42d6778d28b0af6d78fa0fa2d4a15dc2f6b0a6e19f5ac215911af2d6c296d0bd8fab0ade0b95ac3ccc48bdad6b686789b9722842856938428c1f45096a5a4b759caf) (br 112 (pk 7 13 0x3ec790bd15e4685e8ab96e2bca104f1471261262ac9b18b284a483095a4782f8498b38ae479761760ae479ce16b62c4185ad8b2929f96e1622c6498b396b07724cb908d0e256849942678358468b22da274d10a3159234b90932b41dca12bcb5) (pk 8 13 0x6082c82a96d23cb514618b5b45b5771775ecbf17b16d27c22cb704e9567780325aaee5fa0e2f601ed6f2dc5f96a7d85b93f0692fca304eb4aca862d3f193336b7ad2b08c485faf633e5ecc48d997b5657917b3125a4caac217b5bc5ecbc97eb6aae32a2d45a47d2b216ab68a397735e30e62c61daf41c6559d0f116a5a58919507d5dca39075b427ca397735eb093604d96a2745696b2ceb783e8ca8ad1425ab5e5b873d4707d2f6bb85bc6d5acb08a39772d6585693bcaf0fb2d22d2e68a117b2d259c8d05196e20e778fa2ae2f2b483eb4ab68b498b0b48f2c28ac864ad2b684789f06520e55cc480c9635b4bf161146564af26c17e4d846859d612ac498ac9321323191e16123c77077284d32d4b9)))))))))))

set_option maxHeartbeats 0 in
private theorem part5 : ClosedState 279 (0x22001308000000000000000000000000000000, 0x140400004000040000000000000000000000000) :=
  br 110 (br 178 (br 100 (pk 5 7 0x4084c98e3042ec639aa2968c82056f17b584544c70d998e2deb6a0e17611a518c735541) (pk 8 15 0x7315627e5d8699824642cc2a4b6ac2146102b79613a42acb6a0ea0862dcb2e657428c559735853909b28e0e921c8381f52f58d4112f3ae5753931c31c31cbd18b5641024ca920c72bc215635045bc58cc71a65b42c2cea92838b594b0acafe52caf276122b189faba12620c1d452a0e15e518b1a5e3125755731d3933c3164d8d2ada28e69834c9b58c18c26cab8a32fc6989798e13658cbb12f1460e26395ea880bd3b16d13b1226299e2ce1225b5772fc28cbf82b8a32fe678a5867aa262d8f2bc2769f8bf26cb18b1aae2b619eb392f2ee55cb189b31c12ac480bd896340f55d18e55cd34e42bcae85fac60c6167574575851c45cd635442baa889798e2bc5f93612219e5589d96a1d2b189b34c16c8f8b794759cb1adaa082f80bd5b1834fc9b17727e9d8a391f02f5fcd31771a60b64d98e31613b28cc533c5ccbf17f0c751caf06f17e4fc6782ac7d62d63524d5)) (br 138 (br 100 (pk 6 8 0x31cb797155c2342bc5d8c74bc276629aaac8579372de0a151cb78b683fb16b598e17525e9b85ac68a5e63aae18e2ec31caf35551) (br 94 (pk 7 11 0x6082c29b9462d615ab197633c1345d96b31c15a5189f17e33c2d69798eab84d8d305f1366384c89f05f2b4cf1752ae5f86889b9222d64c95e6aaa218e4fc28ccf1512bc8f8bf05597eb185fc57a8e4ec9f982012316be9750bb1a42ed1f18e97ab22c20e635427c6798e23e55cb1846ae6a88aba96be81bcc51a609f314cf1632fc578b9ac211a17e5195609b67cc756539) (br 112 (pk 7 13 0x2c66789797609b2ecd513f0c74bc664d551c3a46a867aaea58b59574ec4dc5585799e34418ab097628e55c2cd6b18b264c709914716b4bcc70c734c32a979767481b4ab0979365d8638d12bcd55442c23d8ab1a22a2386ac8a8afa5845858d06aab2544ad9465d858d2f1595842ac564a595e15e5d9aa6783f9a60d55f43269795712f5dc705670b9a5e5082c9732ae1aab399eac833d670d55cd510af56cc74e42ac4fcbb0c72bd5d) (pk 8 13 0x6142048d09931426455cb398e9c86785d9360c633c5585597662815e6299e15669a8e1572fd4b13f2de27e2bd6b18519eaba7609127c1324897e1561224f8bf31c2765199e2ea578bd8bdaba17e58d6d16d16d2babdad6386ab91a18a4fc176bfab255ca393b26c17ebb9471472eebf84fad669a9209d1b46249b17503184f99e488378f208a4cb0a18e33c08a63932cc8c6a92628c385698e69a722760471365197e173244ab03899e5685f9a61320e6244ab15a25e2fc9b31c4ec4bc9b2ec5cc51d2f2d65642fca495d1a25186889931caf544d5)))) (br 106 (pk 8 15 0x9f04d89226e578be9a747cbfaf60be26c4fd3b28c2d651841d1f26ebd89b16b09528c124234a31e44c98a2f65f5512fc2b4276518a395e6299e1822fc5686797f2ec1b56b34c26c9b84d8e126e578699372fc6784e8992b658c69a3e6384d8d30492fc67aae2760be4ec4d9460af28c3c80f2629464d8d29635b426e51aa25f82d8708c50c60c6bf83ea7e5199e2fe33cd30751321324f8cf07715b20c679c213e6989b31c2fc698cf55d391510cf23e0f626d7b0e109f26cc71511c226ca32ec5ec5ecc6aa217633ce11a6b583844d94633c28cbf4fd4116726e5244ecbb13b13b2ec4ed8926c56469d3728e2d69d82fc57a7651cc90512760a26382353b2fc793142de4f8b597d2b215ac495e16f314b397ea889d86093e2acd30af1470af59d510bb34c234c533d21) (pk 7 14 0x23203ab125c551073314a386299e18a1a6a397a83949063a0e708b78c70c75b459cb78d32da67831cb0ada5e8c29c2a0828cc513f2ac55cc713f5042a26281ec9919f5d55916118e27e9b8a8aeaa097a12a3442bcc50c52ec698bf99e12a314314cf31ce14e41364e575175324c1)))) (br 146 (br 108 (pk 8 15 0x27e1692dc67a76b289a811cab132136638cf0fa0da4d4c105d0fa6286296e1a568427e2eb125c9aaae8ab93f35a19ea582dcb4b12a889b82dc3d6255d15d0c756c5754b0ab98e678a5869465544d54d4ad13f13f05113f2dd8957418a6a85acbf4ec3554b5642c6ac94b2ae2de5fc5acd55753527455c9f94b1572964fd6117727eae81589918a07a3153f5441365585298a13e698ab97e2326786787b059b222d663cc8ad2322b1a5ea885bd510d53153f1972f63153b5941665ac5a5632ac6a8c70b50d518a544bf1650b327cd319ea580f4b30132fc05a355693140c55a49f34d3716f16931413e4d9a601441f694b48b55bcb719e9dab239a1bd6545f8cf1aaa895d0b595b372a8834ab25746946780dab2e68ca16e04d2cc9d19d6044dd792d4575194d4bd) (br 116 (pk 8 17 0x2ae52c52cbd17b08d13a2f45aade2f6ab85e97717b55d4b16f2d22f5375644fc5eaca4e40bd58c9cab22fa2f45dcb552c5645eaae9a8c489ba6a09928cbd5445a426cb3ab22b29b8aca6a2fa9c93f00b17aa897617d09d5ec2f5690552d56f0a34e45bc3153926aab8b2a7e12a0a32548d17aa896e17d17aac8b180e67d89b16a5eaae9a82f5571351aa2f55b4e417e2cab997aa898e27211a4d54b18d544ac8b48b293555c2fc558099375f5591594e45641b404cb52f630ab49575f54b05f91a2e5513541f4ab9512dcd3) (br 105 (br 165 (pk 7 12 0x26a0965745752903998ab2862cb798a2d53516f564439e62f238ebf96f16f4d4115652b206ec797a1511b42356508d6246f4c4afa08d15abe929312d285f4cf0791c765cac9895fc312bfb1e3125e4c7adeb4831e5c91e27c5bc69d8f159312bf936bd862cb691e11e5f85e56f09f0ea2645eafe4d8188c4ad22d2949352b4b50712f231e5e49b55cd5) (br 168 (pk 6 9 0x16f19e9a8b791a19e788b91a20c72cab785bc9f4dcbd16531a31aab85f89f11a2e45bd594dc19e5d8bf16e1a5644bd16f2c62aec695a9a89b8cf1371375ed6f574d5) (pk 8 18 0x9f354b18264c51622f65a45d8b915a17c3165a58727c2e4b735435416d7b06d5a4bd5bc58c6acb197b4dcbf0b116f17e5a4d502daf637eb497a2f65a4b759c614c89790ad18ac682d8cdb4ab48be9911992cac68cfad2b399e1fc5743c4cf0f10b4afaae9352c4584ae9692f45bc0dac497d5745bd6116b32a0c523d895a4d52ca1653cc5b427c5886795ac68bfaba31cd54e55b0b515d2f4136f783497e2d45b9aa18a0e65e82c4c53556709f2d21a25a85756f2f459cae84d85e8b52fe5fac61622ac5fc9f16ab79aa9b83ccc74e5590b3058afa5640a45ab326144a86297a0da314b095a2fa18add8ac97d5e55d0ad185332be8deada15ac68d797f0456ec5f5795753916316f0b2b3ac7847ac617abf9362ba5b4b195a2ca5b458d593153509b0352d42d4ad0b517c16a4789492626cbf15902c8aabe84797a0bf23d5d15a04c95abe85aab23e8be8beab2574c527d3735557))) (br 106 (br 168 (pk 8 15 0x2d658c58cb4aca06e28c2644d4ab09125c4dca32fc25c518ab2dc312b485189926cbb00d4252d2d287984199e3695e2c613726cd99632fc3669f9570814bc9a897ac65b89789789926cbb0caab65ccb395ec691a09b1e416cb59632347882248d0d15a58d0cf06925426c816f4c28bd8765a523413e369e230a1561a25bb221762bcf16f45a44fdb32c6c6b121b962c31646ac69a95a0792b4469850468d2b286956930a5e5595b417e2b49112a2642244c8ad96b26a25e5ac9a94631da51445e42256d34a328578c505b2c6b281e9630af17e9bab2b48b482fc57ab23686756506d64428cbdab22b228da56b45645646d5b48d2f416e6398d29616531257b0e17b2c6c4857ab29b89b89baf6b78b298d4fd5d) (br 165 (pk 7 13 0x584ad1772fe11e5fd69574c50bb8d60e62f56705dc7159d7b0bfb3a58cbb83b9775e5350831162febd8c48c4ade4fc1cd7f31e12a3041bc9112ebb9635a4ab98a0d62daab85796d06b58d7f0358e258d690b1afe2daabaf203caf6bf8838c4afe63d6909955cc526cbf0ae8468ad244608973142b53516a0916242453512f15662ac63061893145b5795bc3157f06291ab398f2bccf) (br 159 (pk 8 13 0x2a5a45185197e2d40ac9d02dad22d4ad19563416c2e62897a1b41465eb5a2d2c69653142d22d4b718a16a0516958d2758916518f624c58bb9892dc3c4b498d2ca624c55b4634cc8d2b42644684bbad217e2e589051873172c482ec5b6941b4791e216b1e6bb9650731721725db12b498a09d624b486245b2ec0472fd832fe62ca326c3422cec491a6442da2d96b01baeed096502f976c4ad216b05713ac4b163169d815c9d5dca32dd5d16b2ee5942cab498a18a678b99771651795dd6d0d9b2a58c5e53b65c5b4b52dd57) (br 156 (pk 7 11 0x15e5183697e17ecf85f82d8a333c28cb759c19e31d5d0ad1e460cbf9362ee2ee59cb1b125948d0d7b4a5945dd794d42fc33c579b92cab3adaad85b467d7d314146628bf2c65b84f86297ebb823c67b3e0bf59c9d0bf19eb1afe2ba0c75f46255d315375642faae96318f2c63ecb39790bd3156d05f89f3140964f93663814656a6a0834ec096419e22b2468b6ac66299e09f3143ed7f0bf17d0f26293a3665b57917d0515b5632dd57) (br 157 (br 171 (pk 6 8 0x2baac85759d15d5e49b16109d2babc8bc9615ecc517d0fb5acb292919d565350572f230a9a8acb2e11a27c1542755d15a5f98a5b81a22d8468ad24467c8b15928cc515d4d4cf) (pk 8 15 0x41d7b0b959c1257709b0dfb3e59c8f1892f25782345b1792e49f2ec63433a5e56f2ee9a8b098a062892b39610c4a6e2fab3b22312bcaf65f84f8bc97e05f2bc1e4315792fd771891613156728c3665ec5e56f5f45dcb7aca1bf4dc235672ee17eddb12b48644c48fb18b336bdade306624be8beaf2b48458b397e5196e0b628cb48d78d29465b8578bca6a2dd6f33c16eb382d4b397e2dc67ac61373156918b2f211a5b99718a5f411a4eb1211a6884f85d8d12bc2f23697e0da67b3e3121369a96a2ba0110f22445e98ad285e860aba136c89672dd695bc58416ed2b1618a6b4aeaf218a10720c5745e98a5f8ae88d2bc18ab796eb3af6ac8694c683b9ab5f467ade2f25f467d63564b286256f5846942ec5f4bf19f0bf5dca302dade67b122deb0aba2de06ac78b78b196f33c22c2d64597e0d12fc9b63d895a55b)) (pk 7 12 0x4e8c70ad2dc2b4cf0b709b2c62d65dc6b19b2d4bf1a12b40b6ceaca1995fd5d4a42dc674c89851f65f8c519e30ab1ab20bb05a97a5fa6a3142fc5a91a1f665cc4afa32e2d44a45e81596a5f80fcc525e63ac626a314578a305798a13e4d98eae8ae8be8d109717e17e688b12f41e6d2aba62ad216119f574245593144a45bcb1985565350b0959159574c51594d4c755d37)))))) (pk 8 12 0xbd5bc2c4314bd57414ab485e89d564624628b719eaea762b617e33d594e426c5b9650b72f46285b86297ab0a7e07916a16a4691e11e4645f0a92324b8b690e1195dc23458ada2a42945898a5f81b82f48d2d44b81b95211a2f85490e67a9626e2c25c4ac81a4bf4dcbd544204c293b2720a52349f96d5c42a52917508d16a598c50c55b42c49c96d56c5d42de469575b54b4d411a9aaa216b4eca58b1a7e2965bc465574d55d02a54b4a424cc713f2a24a4cf344f1))))) (br 138 (br 116 (pk 8 15 0xac9621590ab544a5ade9a85894927254416aab8a484392f55cad4d4c71470814e4a88ad851899545350179672b655d3926e0ca60c56d652eea48204b74fd8d13b2722ae9a83c89109b26551058afa2e4d30a31322d6588b531c6d0b51570ab4fca597e2dc1b539048aae2ae2d45baca156aca6a2ae1165b855cbf1b5511772c65ec69825cbf2d4144b75248d08b13e26c4685fd6b34c16cb196e36a9d8188752769c8a486d5445ac4ed5b29655c69446963545352b42fa5f84da8e4fca58bea7216aa493a6a83d8a893931c354d308f96f1795fc2058d56455c5fd594d4a88fa2762e25fc9d94b5f418ebea724e8be9392a20b35f4d3234e1) (br 112 (br 156 (pk 7 15 0x6a96106d1a21626785886381499e3698a06d1e4588a89760da638ab96e296564af09b2ac699aabe8194911611e45f45ccc72842dc26caf0518f20f22ec578b7244c50132c4d55b455cb0836ada0f64d57d09b16e6a8ad8beaae688b596717d55cad98e4e85d8c717d2a252cab02b34c28c28cc7284bd09d2a26345dca894b0cf55d7d0450c50af2accf1a61762bcd55b48d) (pk 8 15 0x2fa2fabb831c8f6245bd570bb98ab085f415d5d624bb86484798e33d570c498a18abf862aae6a85eac2ac85595716d17732aae85597a34467ac21462d415cbb0cf16e629aa9f8314af17a574b08b09a62fe33c26caf3554b0d305b98a34c64ade4fc16e6aad60c95bc1466a99eaba764dc156468b7ada16f3149d0cf58416e629aa1aa5e8b69611922c2678d517aa58e68a11992c23556d51d2f16d13f312b08574af18e34c1a4bd0bd4fcf31690c510a64831c5d28e5086c4ab0a131cb0ada978214af19234c6552f2342fa678c71a62245b44cb0a20475463aba1a615e4682bc8d314bd07d15e0f22fa57ada5745e9a26aaa20c95bc678348aeaa252c1a57f0c755cf317f2ae2b219ea595115155cc53541922f4c695903f5b55706aadaa58214c90a3285514bd35)) (br 104 (pk 7 14 0xb495d2da51c5a5770a3ad22da695955840eabbaae35a2eeb695d5ac26c27e5bada575651974ec3d2288289622da5f58916d05715aab856a925b81086e43916252d7d14b624c54e412225cb715e0a31a44988133c31c751692f4b2818e3a95a172b2ada1025b45b4bb17e0b73223e95e0cf1b4b903e8c65285a43d2f417a3498abe8beaba2f655c6b5692ba19e5743aafac4831cad32551) (br 105 (pk 8 16 0x16c62d6b2ee1895ad5b1912f26241aa62ad62d6b3ab20bd4ec5c8c904097ab48648c531c5ac4d8628c95a42244d8c931cd52ce47d5116901256f3245d4bd544624b7a6a2deac81244b2fe5dc4d8b783257f565691592d4d552c31464859cbd54423c5eab22fe2de0b6bf93616d26d51355470bf0ae8adafeb282c45b8b696abfab24ec27c06e2f97ebb82c4564b516ebf97751c13e2b57f5acd5524136a8823d47525370bd17d18e312b49590b6afe5dcb2836ab2a49aab08568f30d55245fd590fe1aa56c27d7731d39) (br 92 (pk 6 11 0xb6825db911a6242bc995f4132be81895ac285b85787d1b52357d20430a2883e98a15e1f45690217e4c857899234bd0bda6eae8408615511895b45f4c51b454419e36ada468204b72b40f4468489572dc234c52f539) (br 86 (pk 7 13 0x11a5e85d9692ea2bc648119361577048d20431d5d0c71690629636b4c91b45a48117b18eaeb122a22c432826d951e446a7217631c5b41ad8b23e46831da311608e9d89f2dc33c5788b12219e4c98a09215e4589f0bb26c346b496e0c55745dd8d2da46b42a4879879aba17e322678b5989574baaae07322d4b16b0c599d6444689daf631d6f0c52eaab8abac65755116d1635ac4ed7752535) (br 98 (br 100 (pk 5 8 0x55ca58bb09d296578b707315e9d8ac94b0a516eaba6a11a57551) (pk 8 15 0x5ed4b09916e33d5718517a17e19eaba969c858cbd0290bf5bc33c5e4c297eaba7617e5ec33d5752c27456cb3af65b54756415ecd89709b17e2b24b97a2b23e84b8bf0fa07aae932a88a48b1979292ac8a8ada14b1514d47d151009564564b11b57d0b116b1764caba328ac8635595244eca593916d5249d0911612969c9510bf144bd69419eab833d57048a9656ce0995332b6a7202d96363455d6d4d46347057d1b424427248afa15b2458d2f55902f45d932be96d54452cab8265cd2ae296beab25455d0245a134a002ca9595b4564abb1a2aeaea924689d86e4d2ada2ae51ca5afaac84d4abb7265452c6145baaebea720e65b46d48d0af012a7651812ada2da468daa88b582dc57ad6306bf82bd6b33c33d575b54909d32a2f655d7d584544ab8cf8b0af626aabafaae8f231a2aeb685eb4a296b18349593122b2c286b4512f5511572fe16d23419e1c8fa488ab9372c65acb152569)) (br 77 (pk 8 13 0x9c94916d51ca88b497f1575249b8bc9574ec5745a54b13f18555d3b0abafa9cb1227252cb193715917f52d6f13b06b674274fb55d350971320ca468268892f428d5d5444fc4fca30515fc1124e89165455c9f9e61515bc1b53f2ad6d2fc3ec4fc6f13f27c28c28d1f1514fc5452f18c2925448d07d5749913912f13e2d257aa24fcbd2765d85a411a48adea883a82a97aab8615574ec1140ac5a97a1022f5571851022b25eac217aa8a7e2fe16a28c5948d4fc9d8caaaea489d82da7e2765249faae5a55d07d07113a3a93b1562a2274bd51cb7149027d352f5571575bc2ba17aab93e9b8aba5e09f3ecd68a894a1322f48f51cc7) (pk 7 10 0x6794b1674ec0bcb1a7218b2ee47cb18acaaeb6a9213958c22d4b15b2962929daee2ba2f222d4b5bc9b87d88b0fb1cc2c43991e191594ac975295574d40c65289115723411a64ada17b2655d046b6a15e234991852444497aa88be8bbad22925a8c90812da2aca491a08a4d44ecaba924e8519690524a32745f5741cc62c912f4b7))))))))) (br 154 (br 116 (br 94 (pk 7 10 0x2b22eaa884d93755c1b49716a15728c5a96e2b25042eeada720922d56305b146a897608f2ece108b17e2a20a22d5791512825b9aa28204b5bd510bf52cab0baa822ae11aa89412fd373642c64bc4bd370691751856f56441c2ec4dadead8ad8bf1c70ab136c5816ac6b7847a5ea882d8fb09f17e5184f92613e4bc23c8712f58c9b55cc7) (pk 8 15 0x264a90b791a52cab1592ae5a84dcb7aa211ea589baae568304d3059a6e569b215733ebe8b50c5ade0d2b59492b619f3664f8b7a5eab95a638bf95b15b5bc5bc6982498e2ad630c755c31c5daa216f58cb70b115b2c6544bb16f2c655cb71492ae56cc70972d422c5889709baae5184196a13e2d4d309f16a2c4c71b57d09b11e2b6544a584ec915bc4ed5715109f55c710528ab5bd37097156b197e2822caa4847ab204d5941354918d3062de9dab25f96a12f5445656f151292b19570acb222faa4a765b91a2720b7276b1a9225e56c2441858b5bc5f42dd2f58d511512c6a584789f05f2ee58cbf18e03f67cf309cafa9daae569aa2b65bcab85d8c55442a258cbb16f31c5bcb707d2d41ac2cd9f3157d01e9662dc5a81bd5b17d16a5b9aa29252c5bc9baae544d32b4e1)) (br 108 (pk 8 18 0x538544c52ac18a79a6e149151292b589daae5f82f82faae678b70b59572fc4ecb7314d50f30bf3546353b13758ca085acbf5245ad5b0e152c16aac82dcc5324a483155935557274134ab8c514110227427cab2cc638cf0ab9634dc2b2a093a10a558cf18e97833c4682358b18e97aa216631d572dc31c538559372ccc10fb06b5ac4d83298a2b217ea5af209b1944a8c50ceab246aa21f6a09aa5e89d89784686488d19e97b16316c082587719eba8238cf11a6a93b5bc1425984696e35467ac625e0c94bc6ab1631a46ad62d62d6b1a9218e292544d50f34dd5b06794a27458c2c667aa26aa962ee56ca482cd711815d45c4ba9922e20caba97a3853718d2924e85d58d16b524d555cad03cb164ec276adad65dc33d7f0568bd18e2cd6f2fe9b86397f09f18e2cc648bd1c29baae0c633c08d18d595fc2fed28f255c2a25f87d9512b42fcc55ac56d413555d) (br 112 (br 174 (pk 7 10 0x1cd0af324679770d68f6296bf96b3cc2dc5f4c719eab8ad82ecaf5dc5f5574e44a42bd9d0b78f6bb8b10af5045dc5f5570a15fd392f423c23c9b95e2ec0d2b79a62fe5dc5ed6f16f55cc919e56852cb595e15e9b856aee0ad3cca0856ad6b78cf159296bf81f56f2fe33c4e57d55cd5) (pk 8 15 0x17731465cc597f0c55dd5917756c0b719e6aafe4dc2f29b8b6a8297ac6102097b3ece98a17f4dc629aa63406a9788396216a6a97a5b4634b696350434c6789d9413cc1e69d9aaadade11e2de9796d04dade4bcbd0bd2da6481f8bbafa0de2eeb785a8a14bcc716e628429391621625a9a60c74bccf02917d31c5b89503f19e629aaab85785797d3146a85048f16a354d312f18a354cf52c20e55cd519b01f98a136579aabe8b79411b526e18ab780d44931d2f2ae2d655d39051936314579aa5eaa21774e43ccb193956c15b23caf0ab252648d50d525216216a6a9775bcd310702315e6a8b8a5e67a9616f2cc4a4c914916a6a89493717f23c2d4d534c4a49782fa479a62d4519aa67aae0f633655d6f19e2d62c655d37036af655d6f4bc34c0dac885ac6d34ccf12f2ec634af0cf28cd5544ad)) (br 105 (br 106 (pk 8 14 0xab1572dcbf846812c7d276558b712625cab99e0f23243247727c2ae1980796e2aea8833d510cf55c11aab84697a4a56317c2c6b78e62de56c1b55d2921512641b55d55d3b23c1b45b82f94b2d417c62cad17725c6b069099122b1848a762c65fc7323c17a408951822c413ecd8a894b09366cad14b2c49118e2965aaf25f83785d83788d15d4ec8f12e1322444b99e324ad0972c406e58cb593b33c26e5bd511160da9d91e558b596f18e132ab8588fa2ae11ac48972442ae9d9924f98a2a258c13494aae20e1e6544acade52cb193918f13e1261bc27cc116a2b48f0b196d23cbf0bd3155723455c0b6ab93e2c6296948ab276b78ee0f315c2ae7989c94b2b25e93e29623cab5fc9b) (pk 8 13 0xba1f4468ad86784d93eab94929656846855d7f2de0be6795a6484d8a591e31c33c639571592a205f1f5572b69b93e09cab6544a591e2ac55ca895b4dc8d0bf936b285d56f504bd05e55d2b230a62cbcaa252d6f0c5ade0375fcb787352cab16f31c31231d5117f564a483f83193eab86248f56d3731441c1cc8f0be1391bc9b16631e0fa23d6f2fe06963c63cb790e508b7966cd82f8479360e626cc11662fe9c93e13e09927cb3067a0e509620be98259aee11e14b41cb350427c6783784691e16267a0e32423416c9f1363125484d94e2965bcab1927981a44d93e33cc1314f1)) (br 106 (br 171 (pk 8 14 0x1b30fb58cbb8418a334e468635591635f49d0b51165695d0ac98d644322c693a2b41164783c8c1162628b29f6be8bd817c7db22b5aba9d828d7d11a1364ec9b86456d275c30191392b24e9635ac274b52f4294b69752fa33e4ed8f1c733eb584186153b28c5f4648e614a1824289d1223863c936629e616b67411ec8aca16aba823d7f5740f22f8146e091658c8f5b52904193e28c27c9b02397e08e2f839b66312b183b8a326c8f03c95a03a4e83caba17e0b6399e617e26cbd3141365f9f663858c9d18a0ad2fc61462ade9d84d97f05fac647a525b8be84198a2ba3881548b2ea5f58f17d2ba2b65f4ae98a2fa28c5a95d2b53b09313b2b45f05298a2525689358ccf) (br 165 (pk 6 8 0xde4895a2d40dc2d4ad18f16f2fe5695e18a2d56333c7bc1adc715162cb198f0b51591795b4564b696a45afe5dcbf) (br 168 (pk 7 10 0x17e31e4dd3b1af19163c3142bc6395a97ad61792fa5ed8f19ead815a488469760a263a5eb18d88c519d0c5234bd19134a614ad0d8b3a5e45e4c52c6be8649852b22babc8568bd0495758b5ec2f2ae83084185f956ae85597a26c67b1617d4bd6331d6f) (pk 8 16 0x254b68ad1871832f2cfafe2f2bbad605b5fc3157756433c23cbf15a31abc8638bf5dd5b0a4ad618e2fd3704d84d9322b45597e3065b8314ab33c16a5f8cf16eac8478cf56d7f04da6e31c5b9414bd6303e88f0de0eebc93b2ec5b83b98e26e2f2c683c84dc6b234624b1b9a194b6922316bd8275372d46397e1221226249db7a5b4cc8b72ea5ec0cabf85f91a33c5bb1a0bd6fcc731462462434e4ead61895acbc867b1aaca76ad85d5592c66bd415bc2d6bd82d9762dca08b58bb0b72bc5042b6cf8b59465ed3b2fd771593225e42d6ad82db165e58d07998b644bcaf62b65b5415bc6742fd3b17d56c6bd63026cc531c4a58d2f64ed6f4dc31a58d370bb16333d5b5fd5d)))) (pk 7 11 0x2aebe860ab2162b682486256d18941d4b2c60fa292312b691aab96606e24455c5f2c61220ea2f98f10e4f83e96216f54421d5708752c23d634bc17c5782bd4b2a24e49f07d2c621cb1107504b32f425e4ed5917f56cb78b595b0af4bc31d6f5440fa358b69222bd4b05897a5b4be8c117d4ed570528529569784b847897294c158c23455ca31572c42fe589820c15bcaf574c5)))))) (br 160 (pk 8 14 0x6e544638e11471632eab785bc5f47cb716726e13a28cb7ada54469825d671062ce5196e31a23e234b48b39465b8baaa216e698e62e65f4b79370648f25bd6d16716f2344dcbd544af2fc56cb18638af08f2fc5ec9f37e34e58daf4dc34c1f4c708f2dd470312ea0c723c5bb5eb786c8bd2ea1769b85ba8e7d8b088f0a32ec5a4b74fc2f46c97b33e1766bc2f4588bb69cc199f56c5cd3f2968f93615e19b5bcd3af620e6c82bd7b08f5a40f2679b24686c8a326e2d228cbb15e47c9b057ad211f3245e89f8fa51828d6716b1f4d92dc20e6c96f09912e678b382646d5ec174b3ad24782dd7b0ab3651f34cb9) (br 148 (br 165 (pk 5 6 0xbf19e136698b39771895fd6904da3e1365fcbb97e33d57) (pk 8 15 0x624708bd96e15e0af484484b497b2fcb71c21792fcd35dc5ec708d31691a6b58798649a55a4c4b0a31238469af22425ec484c91cd37a71d695856f1213320bf344014ad6242bc5b8d332434cf10b79e61213cd892c2b4ace19e2dc1923c5790991e2b39a616e33ce155c6944d89d9c213b634b71a631c624b689d09d7342f2699e2aba7213e31c5a4bf17b1a6176b786993e17b26c624ab9a65f85d95e9d8638af05f93669ab29b8c6822cbf15a324c494655c55d690bf94655cb48519572d2b682482b9465d936146056b485199e7084e83443d2342343c8c928c5dcb38c5afe316b5ad239a324b4aae5ba7e2da26c7085b4af0ad384cf0af1691691e49b31c5e45184e8790af324c70c955c5d42bd7f0b797f695795ec1f461d611b50af23d7f16f3ec5fc5fd775e5690b78dfaf62dec9ad2b396e1360ad26c5b4b916e4784793e2d22e4cf0cf0cf2e56734d47)) (br 144 (br 168 (pk 6 10 0xb719e3122f2ac95e322594c49592ec1bf2fc1556f16f2bd89046836992b7ab29b9490c505d5af61cbd95e0f22ea2f259cf32bc2bcc75bc4ec2b44695e67a8e2c615ec38d7a8e19123cc29795bd7d) (pk 8 14 0x3cd91057b124d8c484f86889d2fd6b34e33cc50c89696241f42fcc55acb71892d617ed3833d613142ec5956b1a723c58462d6b33cd316916f654be857ad65bace3161062fcb716116115ec498a18b1892646297e69aee08f13e4d85bd893142fc5ecb5ade5b828cb718a678c4847bde5acd355c33abf89515e31c5fcbb1575ec0f231c26cbb1672bd591892ae9d98a2b213211e5686296226cbf0beab60f2ab97f27cd34dc17c674af16f05f5fc17ccf1a1009624ad02f8fa0af345672e42f455857a764796e33a6245fc6bcbf96f5e42f6b797f23cb708f31c9b09b0ad3442b48f0af2c211ebf8f211e1e4c707907911a5799e6285fdad09d97267833cb90e61825947bd7f26c8f34d4719d3161f419555cbf1764d8b48d7afa10761c6557f694b705893e2ec26427c9516e2c4bf17b2ee5ac2f6e68bbb661022c57f5f4ad34c55c5840731444cb2abfb4a1576556931549)) (br 156 (pk 8 18 0x59c35e9db5618359c1bd731835fcc48bf9730cf62c5b0d098962d790f31792fd774fc384a89892b69b8b58654b2ab6bf8564af1591a6c586bccf4ed670b69763841a2518ad2dc6981b57d1a55b45b8d32fd771891a69b85957f02311618a678458a32dc5441ccc508d0be5b8bf9365fb4a2a25b5914fd8d05109d2c6c48694bf5641763e89d8bf03488e6782b43d8cf1e433cd1182578b90b3977694caada19e2bc5cb125182bda10f1624344c4afa3698a0b99634fc9b97f2fc0de519764d85fcbe96723c5dcaf13f16200f2c4bb15e2b4cf3859f09502727423c9f09f56c0fc47ac62b64d8d316e08f1d44c80197a33c544b717d38423cd359c1bc4d86289b2fc314af13e9b82545f13e0f25faee6385fcc50c55e46443c9795b40968f8bf13e17a4d98e13e22c5e4a32da6786098917d11a1e49d067b12bc96e0cf5f4e116730e0f2bf9a309f2ca19e9db762fe9b8398c9a76bc84faee07316d6b34d57) (br 190 (pk 8 15 0x28e5fc3a2bfb3e23e5fd8d16b2feb484d9832e656cb598e2ee5fdb309f19eab8478479820b65189f13b13e5d82593b2744dc5ac9d2bc2ec6353728e47cab93620e19eb5867aae46af617f694b58bb8d3a3e51d7b09f19eab96e2d62646381f45b2ec23428e9d91e11e5d89713e09f2349b3045b84dc8d2fc19ea38bbab63deab96b02552c1b57f0f11324b95a18a5fc8f82391f2fc5fc9b2c4d315709d1a6bf831cc50a32b4cf0b08da2b43148d2bce10af15b47c5d53717b51d51) (pk 8 16 0x1635fc234b4a7e34a33eb4ad60de2f2234af5dc26c5444d8d3254638af0124518d22bcab91a6284b8890bb204ad17b2741f64a8bd93a0b72c23c8638d20a24c85b98b02f51c798adad6469753143856d09903928c47cd92b5a513f2ae1e6b697b26e6956965451cab841c9baf65b45dd577344fcab8da99f316bc9375a41e6bd89f8c9a0ec1b4a2f618b67c47d870cf17e9fb4a18b695695ada117b14b55cc68ab8ccafe675cd1732ae11a274bcada2ae276c69955ec26c23e4d962699e20f351c62c62d3f5ac67d75695591511a128e5fd7b08d17547c61d4718d4fc5ad7f694e68c38bdaee5fc5fd3f5a565)))))))))

set_option maxHeartbeats 0 in
private theorem part6 : ClosedState 279 (0xa0000304000400000000000000000000000000, 0x2042432012490012000000000000000000000000) :=
  br 135 (br 111 (pk 8 17 0x6bc5f59728635e5bcb598e1ba9b833c8b0fd18e5585458325d6709f16f2cc06b3149733d570ab89718e4186087e92e5586e08d2ad9f0c51ba534294a313916d4d406cc514d50cb785d4b698706e8364d5976cd570ce2ae3796616601d59d8325c2a2b38afade20c4f98e1660c72cd670b3b064b956398104ab9661572e426aab96628ccf1372ac5f0712861022955126a334514c395f0973f49a96212e13522ccf2e422c9a8678a1ade22c9f30415ad78a331c17c50d672ac8702145519a678a89393042ca564544d95bc365572cc15c73060ad65ccab8a31161822b23bade4396e0c559c18a55c830ee59c9716b06f2b4c70a09432a259c339c6066b782a2c38ee2ce4bb060ce31ccf2cc0bc71cfd1511fa0711acc759c26a60a6e13760c972ac2de41871c2f6bc20c60cb31af33c770609062ad372dd63) (br 113 (pk 8 16 0x2b25e40d56b08750c5e56d05526a16b215590b31674fcb95442cc6e86f4cf1baa1a422f227e3756b26e29a0f2a08565775ad354e45449082145505551421d2150c1325645656b5dca69372ae2aea8852c472ae9ca6a5186e8374632bc568ab1392f411c1123b823932469664e843833847ace21c5945053d29ac39322da282af85b54159d3903f17727c0d64c8af93e24caf1390f21325190ebc8bcaae179504448a08b59462ce2ccaf4e4bd05e4992bcb93f42042be50d255645d4b6858a86a082c5415e4908225413f4cd1512724d44f49cb0e2ae26a55ccfa72b58bc9432b24845e4ac8b95452530432c1e45596619627e5dcb919f0e629a4d57713555cb327cd9) (br 99 (pk 8 17 0x2fa3046e9430b18c6ab2a8a6a2e226a1a4cf17122433c27c3c9123755951433cca83756551411d594e461416eb5a8a5d47884393a1e29e82dccf33415659858cbbabe12a55aea5142ad513f433ca894d023ad62faa8a6a1661142ac57c21d6f2cd350da0932cc953f57913d2da5f45b4beb0a17a294f117d5140e2678b316e66ab207e53423cb7035ac65bc5bd350a896313a29447ade5b80d8a513516e52c4b24c11c5b99e5985dca696e658a68b314d2dcab36457c5e85e99e2be5ac0eeb599e5b8a69652da2eeb5851ace7ea72a081e4598891b24996b16b5bc5accf0b897913d29aacaa23c42a25e54d19e2acd94d419e418569562422da5355114d515590391592acd91c4484a2821c9d19a0ca609122ee2cc558af97724c24ccf29a6c96e92828d4109eae2a88598ab16ea280a2378349562da678b7514a885984a95633d415e41963884e96d27a5584f4c12dd5906b0cf3145b9594e4d1) (br 101 (pk 8 17 0x17928ab7aee0ae0aecf8a2aee8385e56f55c58cb395723c2c411a83ab24e45dc5dc4e56753403f26567374572bc2ac17c5c8b31672acd90a09b22cc589162862346293501dc475e4598bcada314a181dc8d59d451632b218a5c84088b59d5108d18a15ab3a422f2314264a0842916b3a725786295728ccf0b3a7236423dab14327c1f410c99183344ab1670530f25799e0ad0792bccf11c22c22c4ea6a0de2e43c4ac99e9285c8af0de688aa15a26459c55ab20de0de559a23886c8678f22e41bc58d35264c525c09733c9f94d09ea0eb7ac612ebb85581792e4fc9c835ea092ebb93a28a4f4a693f03127ea099a19e162484b90a099e9c8cd2bcb7) (br 104 (pk 6 14 0x11a1469e90a122264214b10392ac28cb31722341b44698a11a5ba8a2b22f4629e22f65d45f55108d51456565484132908aca7a6085787891a0f2628ba8bcada4f45dcb32dd39) (pk 8 15 0x564b28be82eada2dd4513f16ea68535511572dd390b6a8a4e4a896f2c69a85f4c503ca8a2ca9c8d94d49915117d2e22e24485595116eac8349591122e4224b722c59462932a2878860aae0792c6bc8374af565450c11cb564bc8b915aa88d94d45b4629670c5a6aac95f0acacea8803c4c94617a3148b55c28a4883b9823641dc8b2dd395ac2b2594a8a422a226453412490ab2264a109e8bd2848906d2e4c113d2a25e4f10890695e4296b69430592dd5933429a5084597212e56838845a9612ea89561565b8b33652513513d5642ce489720af59c224b728c2bcbc9592de2fa0f256ad658c0c6418892b22fa5caa20b94d56d0852dd4505c8b315a3166f5355b428cb397a342a685b4832dd3913d2f24e45880fc832f4f106d0554f41264b8b6a6a568b19352cc2ac4596e6c8498665591672e46c91a16f21d430b315a364b733541)))))) (br 110 (br 132 (pk 8 15 0x378c632a558a186b28c0d62589b9464d82da25a924e4c1151282514056b162b2c2afaa894309316b28655a8a12a2b4558a5504710a895928e55c4b0791dc5189c824abe04b345511f404a27424c438f2a894a2425043c4a0aa25154326cc70d10ea0a20ea3c93e28e4c851c8d50c58c4b95704b51c1ac9f26c08e4d81092e558498294ab07924c9b31cb309b063abe04b6bd512ac518565512bc26c5197a12e296514a884095a10e25cbd3dc3565bd5131d4301b0991435bcaf59c5999612e2d65f428ea08e217d1e4488545211c4a513231a5142647714714a4191a578488af8b89415449703c8e22644695e2822ce408a597d544a32b4282a88a094a6384e4910498da2da51849a724682048d484bd02b88728c264af2cccf) (pk 8 16 0x55c33d5116b09d1bea8ab20cf26410a599510af1512ccd15654505694531c0c7124154b354426a544cf18ea2ab2159166a2932a0830416555d352a22acb337c15eac8a0aca57c37ca0ada2ca50437c68ab22ea5956b2aea8821c558b5ae6578b58b2ae651819d4125c21cdf02a9beaba6a6785647d15933e2b5411be63858ca28b6aae544559662ca37ca78d131cfd4e43329e83e8e314f1366386399615e11a6f966a48598b59c614a1561424d982136599be31d3946c1e4136ba966156294c70cf2c4614ba98215f1f56b0c108d1542f62c93a2be326a18658cf54575043b4e16267a8a6886f8afa6ea782a8aca8a2a2ba8fd059ad62ac678af8545e95ad8b15f2a2c28a1951514735750598f22a2bab2a17d50cafab26f8578b30b11544e8639fa28655c5f5592a2a285f5431fa545753443f54f524344af8fd4e521)) (br 155 (br 113 (pk 5 7 0x4c9422bc284df1632dc156a78df16e9082347d16e30525) (br 111 (pk 7 13 0x5589b17d2e426a3c83c93a1722364d8a29464682750928abe98a1831aca3ace252508be8b716751cfd08d27a4e47e82349496e2423f4ab1f42ad670a49512b29a8fd0a492e908b2a5211a9c98a1594842dc4f47e9566c939284a50a89b206b31c14a3198a05e5ba720ef564a8a8a0b7365255340cc4d49d18b2ce9e8fb9255343344954d13d1bc0424d96e5085653d2acc1) (br 91 (pk 6 9 0x2b229aa2831c974e4948ac89c9fa2f5210a3234a08a882ba8a55c0bd6f1724a418e2ad650ab5644d54d3652516315151c498a8844ade24c545472ad09) (pk 8 14 0x2949510917a9a8fd0a5344294c50948bd0bd53c4a4d1314970aca421b24a52528421ca68bd09714f24cb7abe05692e84a6a2722ca949fa13e3444e54d0d12126098a4186c8ac957424344fd0bd236126252528be98284837883344c528c28424c5c416cad294608974242a2529290a104b5bc9f1711712941b26092928493494294294933449b1412120d9494a0852a12a886c84aa129a82fe5bc52aa22ca27a5355936494a4a2a25644b889095112528c14249b1ef06b2940262b2838f209b5245655127252929424c51fa01d2941f48d9265641f56f16551c6283e8c520c3f40ecc541cd12ac62cb18908a894628a4f49d13d304a39a218a29aa28294c50a13052153ca085e83b93d163564c149424c5884b94a1465649c92927a51cab28229229a565390ab2b2156284a50ab3052153c2742ad4517154429a4984f5652b2559b24a52531cef)))) (br 120 (br 101 (pk 8 14 0x31426a5593a0431bc545472b45d49a97a1591c4a185f54507958caba6a2b28d82ad632ae92aee063a4a0cd425432cebb9122f260c3dd7b15e15eaf8bcaa22526296728e26a2ae5457925292a9a27a2b2a294d1454d4425510f72c6156a89476bc4845156b2c62de0b2b19363ba2c6a094d57c6cc6c96315e2ac68aa2bc8af95159c2b24585cc8b4a426c4b89f15652ca8a1262a0e0d916b22cf715121c3dc9728e27a5e8b19572b2122af943145314b115127c06c0be21a8a2a2a395e9f85f52106649758ca8a4a1ee08e4ba121351f415450d3526429e90894a4a4695e29e2fa8498a29200e29e58c8b4d46352512553413292a7a5884389f13522c2e69a92128c484972f4cf) (br 103 (pk 8 13 0x19a1de5884695e14150c2f55f58c5d42f2beaa21a2505291510c715128cbd4e450c58cef0d154411aac8a7aa2344af07d2c54516318d2c6ac8bba722be5f5510ac8fa2b25e97d53c674bea829aa3e14f2341debc94f3342beba97a9086c94d29e52c106a6aae34215eb88bcafa2c69e85f5635045e54d50c3045785f5632ad5f099044b32ab8d94d430414a639b2a8a4a11e1473345783197aa88578ab57c25caf858cb11462c655afa23427c4589315115752ca32f5354242acc68c69622e2a88424d15641b5790abb1a08b1f4b117d5445cc5e98d2d62bea7ab29a8a7846a121024d4bd4e4514032a2b5e0975d57704ba8a55c8d0ab12614622ca50a315e468ab9222c58d5241425ea525342444e4bd484c5) (pk 8 14 0x4984a52129458c4854f0a53449714b41cc511f29a41cbd15927a1594d51f1711995452530458c0aa3789b28aa08d110706117a15a838b89672fa52a8208718452a9e34414f4e453d594d4c147c2ac5d5491492941fa4b8a3149294d10fd2b215652a9e9083354127a1356349e8cd5c4294a69b209b1e44b9511572a2a68c117d29a14d1b5512957916306f2d6a293d15f0d155c57ca1ac6a6a529284d4ab2724a4515250c559c5c42d655a0ea8858824cc515126ca515f051aae9a982be82a2559291c42ac8385594a628c289110210252936568a189b13541c4d4c12f441ccd424c71510953f44f89b09a88e284688c51712b24d9561455643f462ac6156315510bd52c9309b26a0bd4d50924a60855892a9a2b42acfd294af))) (br 160 (br 132 (pk 8 14 0x1961466386c8b90ad32c16e5684dafa6394a28a32c2b2b6825a8a3825f55109b654c741c089274b709b0cd0492242b4d92dcdf09509d22412c3b8f22c4c72cc2cc2bc63806946122a88b709114646afa2d62e447c478b32356d0a39b20da51812223a6a294c70638825b95a08f1724686c96e6699e2a22e2b18545ab5141464a8a89712cc8d0b706798e365510cf2e258c19ec29632e2a8a8a2c69a95a2ce1633dca284fc9b3642e4a32dc4fc234750b12dc28cb1a520962dcab2cc2ccb389f9451225b99606d18b4d4b916216751c9a95a19623cb733c2dc588a38679492dc9a95a25223c9d31d6d0b304199e2da659220a8a6a678069752dca30cf1394a4c72f420ecc9591712da32d4f06796eb38598bb99ea597506792251c15a28ccf196a7aa20912dc6f8b358c23c4d85bac636614a33d63544c75f497) (br 143 (pk 8 18 0xa5977023463252344cf18e578839ee055ae69a96d1ee31c7959413a5982f97d0579225b846ada6784498eb382ce5e57d2da6784798ea783c89d04699ebeab216e3bd4d05592e2cea68a69a22fa5b4244ad33c154b309a8c2a8a5685693a448a39672be0b7214598cf5b42f63cafa2f433c5b4be98e83ab206d2e2b685e4915f420cbd2e5510b2aa228a5b825cbb95f2dc26cb302945326c778b98972dc2dd9331c25c508ac8b72d6a8856aea67ada2ee31c598ac8b71426797a11a2ca0c6b3aa207731d5f0bd18e7782156717557cb7535391512e212ece8838b3951675451514d41364b8c719e19e25cb30cf2ee55ada08131c544b3051ae25ba9a6c85f42bd450af0612e46caa26784d8a891a598a29515342dc1b25b96616ea68514a899e5347d2accd) (pk 8 14 0x2da17117aba94d2e6b185694d0b30f72dc638cf5b45c44989704b2acfd0ab29a77a8a0ac9364b8b309b37c564c70b309732c718c719e252bc8598df081234b95b4244156bcac6564ef16d16d2e45b48916d2f2a68b6959274b702ac4fd712759d031d072753d0c714509b31d9d0913aab694d5e414a638b38b3adac281bc689568384ea8aac85b49b26a2daa2972a884f8204312241decca5215133cb90891992a259ab218e15a6794d2a25599a1be26a5b833cb33342b267a7a08e4d56d29a1511264d4cf0a531c26cb916613d66433ca8a6a5b92e15a2746685bb4a5b45b54b0b30cd16d1b4cf54415a67a8a534ab36525))) (br 80 (pk 8 13 0x26a9c8c11b24842049089a9b2568bd0c11c67e83dd1b22c4e45352926ac38af96d2ae11b5b431caba9aac85351f19ea285d51f19a3f42c657d855352926a17917b5657d0cf5152137c5d4ab87798e5dc9a88d88919ea2833d454854f0b6af22c62da274d94d441c3bcd5b0a0ab3bc6f8614cd2fa67a422da6c84b8891661de67a8aac833cc12fa55ca28d5ab2a686c9632de242364c296d56417abc98519158c3656d0bd99aaca9aa88c28cf29a29a564cd4a525) (br 131 (pk 7 9 0xbbaca5652109d514991510c15645f4acaca12113aaca8a6883045441dc5c91a578a899a6784884b887274484b683b93a578ac99a65a121792ca848cd17b1de908bca8a18e2f63bd211791dea2ab2109594a696d0cd2425ed5954525) (br 166 (pk 6 8 0x1655e450d590d10ef63c0f446846cc7345594e447c5655f0df3f422ccd4a49a8a29290c89795ed591912f20c73055954525) (pk 8 15 0x7717d26a564990c5242a79251350fd5f4a39be1222e42e5251321bca39961be494c708f0778f21327e98a24242437cfd2e437c4a52531ca50ef23e37c53c9298e448494ef18e3f410d8b12131437d1f06fb1e17a9c824d65524a39350b1af217a33565495af30423e2b24d59728e6f85f52531cb30b2929191494a50ad2da0d9544bca4a9a865d4f564514545bd17947c6152508f4857d15114a2da2b5350cd56461437a2e97315aa2afa2a22da5e46ca6a5646157d494f709a9be34456494a4a638bd96d2a22a29a89ab3ea399e2425f4594fd1472fa4d5870c5242a78a292115914719e90afa6884b80d851dd51d44d4468c108d26a519215f46699e1a933c12e658b95f4669ee8485c828ccf4243dcb29b233411a77a424a42f6848b69b217d57cbda42ac8bc823877b2e5bc5f5795654549577))))))))

set_option maxHeartbeats 0 in
private theorem part7 : ClosedState 279 (0x80022000300200080000000000000000000000000, 0x40000008000000000000000000000000000000) :=
  br 99 (br 97 (pk 6 10 0x790439155451104a94e16a4398234e1de608328cd22a888ce2ea03b335510849520e2a881293e02e3b8a72b414e8e982ab87093d1da4542d2bdace11d7dd6f07f3bd2f) (pk 8 14 0x484a887691d09912a2c464d21534388989de608708c12a21428aa221ce1ce768cd1510b114e66850a2a888c119c2d4424c48e745427a5e83099a151594ed1fc1da254a583ca9ab284a91539c4c41f46894f534b119a629e60d157c668b28a696213129a5898212a8e8ba9152b44548ea9614e6698a16a70aae0ad3b41e4b510904b264c51152ae8f807884b4e01615aa8868a2add88a8e105931593084975314708454d15459b59c454ef0bea2a242454a6acea7a5e18a11d29a62a5e1a225e2e47f0cd16a708a691d2ae2524543c94b19a7984756729e9798a4184a8b91822d429e2995714d23a9783c91529a7998a3b83883498a47447557007a9e0cee79574444f429a62aca504f329c2842f250551306142a7a5e778ae9410792d45742123c98a2224bc4bd572d4772dc93)) (br 148 (br 122 (pk 6 9 0xc917a0fa588a598a2ea5a85a8af18a72862a422da0629628491a4842c4cd0ceadaa09e63121625b509175504b7) (pk 8 15 0x5656430c588ca9520a95b4bd5d45ec2dd572c2162baa1216232aba85b858aea84aba0a10b75a4af96107d96235a2f5795b414284ababa98208313e2fa588b516eae8c3282668ca86695d2b2798b48ca9595bcba95f585210bd8618a35b4b095212a62888852996af81fd756441822eac0abaa58628b695d4445b4a09e6668658549e6909da29617a0e1284cd15f2d55d14b0b521aae9962ba262b68b73cc2ea19acab3a2ea868298b73ed6106596e2beb0a429e8304fb0c10a1179305752425750d061abe043214508952a4709da0a156452c518b69521da60aea1f6564255955a434ac28588a33c42143c4b111a608bd8f12eacaaba19d5fcc285d57f655213140550dc338c130c29c629da2fe34ace830d5914e2dcc52c2ae99aa68bc835aba5045642d51127a06b182aca9a68825d9315722c668a6853465574c116e62818651aea146ae83154d2f21462155d5645f54b0692ba9e94132ce5)) (br 92 (br 158 (pk 7 13 0x7e5746691501f88a5686c8cd22a338af8af0af4fc17c3b83392e2d9e605b1742a50d04bb762c4a104696a9899611615e25c114a1574335412dc114505690451da9fa5e05e2ba2a4ed3045644fcf31820b25b8cb3d42caae8d118658521) (pk 8 14 0x1595a42dc3c5590c52c42c4cd55c44416d590bcaae4a8ab8f3335510792222c4544798b7335410b10bd10639c5bcb49512ba4685b96279a4219a16f304b0aea12aae81456139ab28b28b2a222550d0c512f55cb282deb2a5e2caab895544444cd4c44bc294b2a120ea15ab2aa20249527983cca92b42d4cb5d4ae8b68f3335413b45f45bc5657918ab2879aba2ce15a5d56d13f1b25a4669e616a574cb1753bc2c46696ea09ea14a3848883c91152c114104bd14f3252f12f15a2dc9503fa2214e5b85395a6685e85b99a4341165e8b790a17d4bc9902f5842f51121aa784c9862ae0b62f5113ec12a5b8cb222aeab20b122c618234a8aba798b28cd15a5f52f1592ba3156148515)) (br 120 (br 122 (pk 5 10 0x8489f9de31455c778c53041de4bc1323f9622ea5b541242bc82bd5f59c9885e921314cb) (br 98 (pk 6 10 0x979310769e61863b54b175182aba9a312312ac8cd15932c608769594c40d6ac82a4c30a8ab2468a508d1e4a31792ae0a31a55d2c54d4341daba8688b394b14f5a41dabf9675d4a30c31625a4a5996a68244cb57521) (pk 8 16 0x2950d038ab22eaa88b6aba12ab0a3a162474aca7a14a0d2ac8b105396aa086089891a16a345413b4668738b12829e9e60c1254ca8c2aae59c255792b25842f2ba860979255510b513f56430d51095584ef0c11de34a655510b5584d10a11a2768b3868af61f64fcef4f52f03a8b68aeaa222ca31325e828ca93b4524588f33340ec4c94a29e428ef8ae9795442f4769523bcc10604548ea5e85e90a1627983893d085434c10a78852a4ed1752a20e26099a21a3cca529c1bc484f317952c434853454d07d1320d22648b12e116504a90ef2a20635d4a91d415769d79003504850ca9412a4aca7a14d2f4092bc89906327e2c4a95d45342a49f97a3045b4b11a22d2a090a8682824f99213e544c13b42ae5840849757c07c9f9de1164fca90468e2504a49313b457c54a1a161234778a093f2a53d2d4cb))) (br 134 (br 171 (pk 8 16 0x16d0695446554d2f25744ec0656f5944f898876a125742f2989612a22a22a25e8c12544fd5d4746bc66cb9a7e23a4c5976244f8a88b70795bd651310956245bd6531473aea2c21824545e4e50695754d05a9823147285e862aca84a6258817c384a716ed9845b2e67c2dc29d975ec2dc534a764c2f2cb8d99975edfb16d0a31623365aa3e17b73ca70710d93ec5d5950baa3abcb2ed383b8871515e56f5645645445bd591595851d159594224ac96223aca89f961574cd) (br 101 (pk 7 14 0x2620caac862b2a30c314ed0ac9868a817a9080594e23a5ab2a1464842356d2b2688b691d0f34c447452a42bcad20ed17a31452a425b45a531121564485795bc5e411acaad2364364b6aea2c4344bc8b14742ea6ca7a2f2aca7e18a0c13b5751792de988b78a92f2b68628e55655102a4bd1c215e72ad2159395515041a422c72ab2364234538b695f25c578b10b12d4d104684695128ce516d304544d90872d49e8b14fd5d) (br 166 (pk 8 16 0x1a27282bc60aca57cb8868ab2908c483c82497a3655906c8c56547685495f53caca42ba8af8b72da2be16e8a94208a916509520a353c7d8569864842ca7984b9465498a1862dc2b4a9384152458568a92bcd10a315a2dcd906b0a328429e358619c26286195a2dce51791f633e64d4f3056904851d2da688c18baada768d385d57b63c5655f2c21468f8739e623a47d935e4304254b73ed510d91752a20790fcc50a896e53af232a1a51ace51b22ce56551344304728b6aa2768b49513ed3f13f0e5344d483cc5b95e5d49f9512fa16e708518b116e314e50e5345590acafabc82dc8127e16e708569a20e13143125194210a568b73956906898a2fabc8594695a4c10692422a25185098612a608b73655d) (pk 8 14 0x12625c5a8668f22541628a95d0cd5442545648d0208f24c88e96a3b98a1691e459d5103851d0592f22c4c51e42823c946b794e077544a0a7e2ca0f2ba93d0b51215a45b575075589314b69755751d17515d2ea8e85bd1d17d1895bd4f595513042a2528a89da2a23044c4c5062aa2548b514f1694f4a5624ac8548448539525e82a4a7304294424b695954459c909526885bc7914f5d45a531085564c519ab288a95d2a22f23452139c314a795d27a17a34466a4219a9896227e152345690d15745955119aa09e623a57c3346caca2eab095928219a2d453cbc9bb0af2ea5e57f0349f62f2bf8349655bcb70c13cd3111d16a39468ab22ce2d428c2dd6d3945ecb699aa0ad20b14746c85699a1e5474798b11a2af85a4a15b4364729c2ae852852b0a1dab28b69ca0a792a6083197a17a6c8e55d42de2944194e2b4798548f3284cd0431e6043254d905b3955954511)))) (pk 8 17 0x16d0f21de5b4588d916d1e4f51513b4312336baada01315e31241ada5945b57559c7d876af2978ae86250907f19abaada0a95d4ed3cc29e5e55116d5945045a8b15745b4152baaa2574ed44421c2f4ad18a0f28886194129e425651513b45d42ae5ba127aa620bd1daba81eab3a5eb28588468b13cd5d4843cc4445ecc19e6b39730e10fb4456d29e1e64bc7045b55d4444bd670c32ba53cc50b73ed590af951574a7a428a86c8af87dab28a8c49991b2ae8565150af5a4418fb4bc2bc15e50ada0beaf9e6131624778c1abe10e6243b5995b457cb6ababaa7a16a14e848baa821752b462a4212a5941ac654a5857aba306a898a90a9a1b252cb4876a4227e384b6aba2425b5754f425430c7d8b504d2125e95a18616a9796d0c31834bd4f16d2ae664baab26284a84bd59314569ce17a2b42b55117d2a2a78a8ada424d145561)))))

end Pair279

open Pair279

set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1.H3 := by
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
