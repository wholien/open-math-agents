import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def part1 : ClosedState 140 279 (0x1040020504002000000000000000000000000000, 0x3c0000000000000000000000000000000000) :=
  br 102 (pk 9 17 0x9f2de33c59c42d4d276246bba7e312544a19fe2ae216b796b4dc33c50cff54c0feab9772b618e26e57ad61a69d8b4a5231250d5353c18f5a54f14f56c5bd231671726b41ed370b7a6ec490b16f31e12e7faf202b5573fc2e4c76254f5346acad8bb05692e7f93f4ec3fd6b14f13f3fd5322c5443ac698b733c5849492b29e3329da0e19e04e2aca7a9a0af33c42ceb5ac94a6e13b2a6a89fe27629e2a6c3af626e85a7e538c29510f311e03e234b499908116623d610ad961204b92dd3f15b2c259c584c2a9e67855ca7aa205c91eab9a62aea19fea08598971a61fe2de4785396125c284bb0ff34d0704ba9a2bd3704d9522dc41c8f31cc30a0949544504a994950c2bc8d09d14e2a2578f20c555c54cb31572bc811852b659c8393f1665ac624ab87f2b6a68a6a6e0be56c59aa62ae948a695331ca90b08a098e282584a695355c8109714d55c55ca995b1292bd692a4ad17528254c54d5d0a695229e4dd5d62454c5dd7916f26e54d5d50c59c6259918957551284df) (br 120 (pk 8 13 0x4b8d313b23c264c313f2fc9b8508b315d14a2cc508528a1544bb0a095316627450aa25f9be14227e4798e32c574a793b2461325749d8ad9612baa0a7e4dcb71790ff504cc8a68bc932166a0b0a26e5e415b2dc5ccbb9675853f504950b31ce26c39d4313f28626c8f19604aa829f9372dc12a2898eae97214f56cb58638c995734d6716723c5985ac4fd5370426cadb322a6625855d4684a082e5a566429e2ccb3a8254d855841a642dc113f18e102e08b38b35ec2050b6144fc6d0710b324436b12a6854ca094d59c9b94f14d0df0c753d41312c2aa22b631c758b310b54c918a7ba206b5ac59b2a37256c62d8553448ca18b594f24589524ad) (br 117 (pk 8 15 0xa184587f53c204598cf59c2ec524bf55c37ca186f87f59c2454f39c2b659ca7aa614e1025699e2b639c838a9aae2a62d2a0a7e026a78f21694fc5a5571535745396b15b53c9131c14e2dcbc96953caba522925d4a795d29a4a4524ae9b35ad3714f0bb4dc678a789b99e3c95615b2045e4a715357429c638a98fe27c4d4af59c56c5345ccada8259caeaae2f231eaea868381a4d30f22445781e4a72acad83158513569c34abc9435850703f91e15a698c507f2dcc753c0a6b38488468a11565796e15e538698b731ccf0a9a9e1774d44d54d2a6ae859d852ea2ceb49351675742dcab9772ceb0850850aae2d2584b72ceada829f85ec629432aeb5862a9e132a68478b727aaea6e5c8a0852ac254c2865c9530b92a69f99e27e55c2a255cbb1662fd5337c58cad8ab94f286b0a0e19e2862fcdf0bf0a115629cb715d3156b4dcd9) (br 111 (pk 9 16 0x15a15253ccb15b30c59cb09762c253cbf13b28614250d4f14f2c29f8b618606d1a4bb16e2ce0921b4c4b0a29aa495a17e166c294929453450c32d6754c54d5b2a5690bb05d88e30d6707faa69d95b0bf0b72854f1fc5dca0859cbb3fc574614aea9a5ad6f0a128659c26c538ad32c6185097ea986197719930aa0953585570bf13f16f534b5aae9b82ae4fd6714d4dca795b15d4f46d167142151284792942cea98b3ad24f459d5b13f2d23a84794a548142538a994123d3f12e2949d31c1890976cd4f2b650d6f0cf4a439cad8a7ade5dc534bb8baab6b3aa629a9b81b4674ada9ab79371c115b744615b93122ce674ada9a31259d5154d8d02059f4ec53d290509bf14d312c6ace18d29cbb96353d531fc5dcb58ae8d9951312a696b5bc575372522820a62a2c295d292a68a1a7ea9aae14155c5dc59cab8a08fe6754d15d2ea58c5cd6f4fc4fc00c4f94159d5b54c12623ca112e2b41a4a714114129454ca71e4cf31c2823c8709b907907936a63a82c28a6a92574c4853ca1b72534d08388652de2ae63b125482a5530a953cab98916750d295a4c51430528956142dd5d0b753c2953f31c4fca79433fc0b3274529c250d6114916e59c20d5716756c59d435ac5bcbb85b99e56c56c678bbaceb087fa8628619b615614fd3515b17755c9f8aeace2d230ca1967151294ad93f166b785d9fe16e26a5f8b35853b05b2c220c384624ab9493145bc5da86b48418b3ae6bb8b38b3aae3d82ec638c559d5b08f14e1614d4bf1351425d89d96f1692eaa795b3142ed434fc16c538b397667813a2546f142b3966a98629890c70832ed770b0a869f85299e1612956b4dcd9) (br 105 (pk 8 19 0xa0af2095366a68c1a821fd672562dead8bd93517731ea0a8606e55cb795b0c2a823f8a753c14d2ecff28656c0bc3587f8fe56d4f1ec55cb18569635bc55cbf16f1fd2316f20e3fcb314d0692d255c2dd7757403796eb394f60c62c5996756d414fc15b50c7f97b5042b6a0a7e1222bc5bc5795aa785049129ccf0c328229c282618a753c30656d414fc2823789f94e6798e0ad5845c8214b950462c5997e09b1442e4bb17e2ce599fe0a70ab25d4f0a72e4cf0a90a089723c9d31ce114113b1414fcff13f31c2ac5399e16629c618cf04a94e2cc25450d5d14e27e5f8b32754141c2ae1772755d0ad82c8815849d5053f04d4b94fcc719e5b89e96f16f0ae93aa0a0e12e4ec9f9fe4c9b22b64a49a94d08f1724a4c30bf18929a4d56f57455c4a4bf5045dc504b4a52a78ae9410b1a825ca7e2521694a54f02b15629c2acad2c61322b497166b79ce14f41c2b569172638309070c714e184ad33cc5) (pk 9 16 0xb082fd6125c172c797653c2ecb1ade1962d6618bf0c325c2ce9d8a884c95d2c259d3b55ca99767f93714133c5bc2dea18b4aae7f867a6e578bb8990a729e2e659c1fe478b75dd5d4d42c2bba7615d2ec126c383d957574a797e33d530cf1772ce9a90b1670bb95754cb097e4c8f30b341c5742755b07b09b26a529c611e59c59ac25b8c55053f0bba7e1522d233cc513f2e54d06791e2e455cc5196a986287990713e39d350abb1239d4d2ee0cf23c2c6629e632d5353c56c42c6294f1fe67ad61511e62dcad8a696b31e54d6302130e56cb9af6a78798ad3fc06f314b1a9e8385b88f1675a45cd4d2ee56c5445cd6741c15a4b885a0e37aae2ce0851bcb711e0a63cc1bc478a52dcd90b914a0de5b9c20b4ace478ad9e60de274b73153f5042e661c558e753c18aa7aa605598aa7a9a0cb16ea792e14f2b55b0ad90b50442d4d18929a2b6a0a9e8388595312e41c2ad4d4dc27c31ead8478b760c79a822162cea0a9a0952e4628a51e62b5534fc8b05096754c314709512ee3b622d870529e618a65af6a78b5816d6b29a478f34dc0c516c2557b53d0717729a29a4b89494141d5713d2c2534a09a514142c2a6b0a6a1414d46295a10b5345ccb0a8283a7e5381744d9721421425c96e0562ec7084d8b726a294b923c294ad30cc7)))))

set_option maxHeartbeats 0 in
private def part2 : ClosedState 140 279 (0x1040020504000000000000000000000000000000, 0x3c0000002000000000000000000000000000) :=
  br 154 (br 108 (br 176 (pk 8 16 0x6f84c8b997737c33ca74fc30d2f0df56c3fc53aa616f4fc5dd5323c74437c7992f5045ac75875b1e3422657b53c4bc938df56c37d3b5e429c718d313b0994fca99fe3cc12e97986c5827e7f93237c37cc30bb33c5c84c982b38684cf1670cf5dcff27e2ce4fcbb9bea1861c9d95343c50d6f0b71d6304ad8c318361c3ad4353c16b2dceb0df56d2f0a716e23c5ccc38c396ec58a9a869f86f89795348c63cb592327654d8514164c9face458979532b62ba9f829c6fa7e16e4bc6fab62baa98a095323d9d0a9b3a17254d8527eb3825c470a733c6743494a14a5c8c15e4c70a31e62dc2fc9915329c33c9d95343c504264cb15b3cc678a08b93ad2f0c30c316e4e85396f276528a1839ab64ec2fc6d1764c8c137c2ee5b8cf1e619ec3867867b42ae8bf96f0bb61cdf4fcb3) (pk 9 17 0x1c60d364cbd9fe17632c6f8cf32ea58cf86fb0ea9893967342b9843d5314f52d6b06b16662cb3ab61a733c6f85ca5e38c2dc6392762c64c31d7725e7f859cbb9fea18678658d33fc186c28cf2ee638759c61e62ac69852b2619b3127f8639e6c28eb0b906b31ccf58c33c1a46797731c71ad618231c31cab0a53cc276c299330cb583b8c75dc23461863aee5accf5bd4f0f30e337c59c2ee63ade6798b19b1230cf23c33cdf0698c9942c49823a2bb8658c1265670c70c766c59d7758cff52c33c24e6792f116638359be25e59ce312f19e3cc4c8b39beb785ecb798e49d8b56d791931d633c31d770878eb62d6b2de0c75acb7a4e2de5dd4b2760c75e466d850cf5acbb8d79851852eebcadea7830da918b5acbb8618ff0c733c64c6f8c3a9649da962438c304679fe5bc695775e43fc6785286faee2ee67a962de93b0ab3830a638cf1795dd4f2762d662cb7a4eb98de8304cf2eec68c58a08c49beb3b0a6555314f18b65449ca7b0a195504698b39c618e49d8b0f31beb7af2adaa21533ac38ca9a1e0b759cff0eb37c59ccf16f21e0e66f96619e638a99630eb2a653cb195b545950d3887b16b584c863a9eb18719a70eb19eda84cb4ab387196756c7542655b342342daadebc8a9863af218e6284ad6f2a687866d872ee342624c5ade7fb0aa483ad670c756c4ec61ccba86878b99671d621663a7e18615b5dc53cc368430c638f31be29e67b1218e43c618f31be1022e4cf5e56f14f0bf96e9f9c62ce2de59d3b02544c98217b254cf5e4b3a9e32e16e33d6750c19eb3a7e7f84a84cafe316b98bf98b123275c11b704156c5ed432fe27e3fd8b13218e37cbf90f3159d12728653d8954d5d)) (br 112 (pk 9 17 0x9d94332c618cf18b2ce2ce5ad4d09754450cce8a79436855d2a459c2945c8a9614c08c2995524314bb8cf5446155b0b95845245987196156c614c0a9a14267ad60cf156a78544cf5cc2ee65ace12f33d6b0cb11e2745cac2538ad82ccad93a18a2a2658b711e5283c95b2e58515b27e33a59c5988f2942cc328a519e19e42972b0a8214149ca684accf2c2a982a5a12c2a782e4e716153d5b05199e9faba0da1664e84e97214654986638a59730c75ac2ce63ab630a0c7734c296f56c33cc2ae615314b6c58559d511672c60a529d6f1fe14a2a4c71532de0c51e43094a0526c4a107f8da5687a5a92a58d53431c678878c73145bcb31632b62cca1b2aa48544c714b53c61567031cb32a42cc9d525811733065ac9f89f94313f56cca8adb3aa98a18ccb3a0d2275c15bc7faba16618e3c8658684c72cc9d1272ce50c30c9d2b56137c29c5584f97630c638505270b74fc7f8df2cc27e30c8b06127c282489665685d8c30ff24e5993229e56c6345aca7b02a68b38b3a9a2cead86f966a88e69a902d1732f624ece8fa2f631c9d6855d2a40c756d4107518e2a47049d57430c4fcc70e72cd612e4d3) (br 113 (pk 6 9 0xa09962ce29c1e4cb3ac1414fcb719e39cd30a10f227427c73aba2ce5e4ae85b93aa08c586589d27c8b0ad1465398e17631cc3) (br 92 (pk 8 13 0x1772821fe49c9f946179574b089fa82878a58089fe0222cea6a1e0cf0ad3f0558cf57433d4149dcb0c30cf5ac5acada8208b286a096b08b286a7ac2568ae8bd85fcd3af6b38a79412dcff0a32ac1665ba4e14f5eccf58c4fc574b194f27e29eada8210b29c2f242a8267841c67a9e29ead84ba966198e24e1415753f16318ea78a194f2ac2c29787918204e5b8a78ae9824f9961024a418ebc8de5840a230aba13e15a63a8216b2ce6384796727ca733ceb057aba29e5487593e1a65985747598a34ca70cb0b3314578ae8b334d4115d0ad34c5998619652c2dceb2b61d65acadaba19642ca58bc9d62cead81e5790c556c5350416e2b85b88f20cc331ce7) (br 96 (pk 9 18 0x4ed6f1790ab3154f2860ab534598cf54cb08a996149c2cea6823c392ce56d6b32a15b194958ff5e454cad96b2ceae8ad95358415a1064e96623cc331c1fe598a790724e2c2878c70b315a7f893a16558548951125b87f86298e2b49f03154f0a35749f16e33c6104e93e33c43cab14f21e15642ccf14f27e4f98e27eb094e08f2b420eb388791e4a827c6927422c4aac216b2ce23d4f04756c274b388f316a598e619a615b2c62c656d4f12725eb595d0d3a9e19eb3867a964fca731c2cea88e096753c18aa7abaa9853c4a9a615322ccb14f372684cf584eb0cb0c316e33cd3ad633635e2eed3ad634e5fc678c35cd510daa9ea685b8cf179544a6ac64fc33c738c352c614306d7af2ad95d08b0d3166618368ad27c678658738cf1864bd6b17f56c30c67a966384f8c334212f43c63aa25749d5bc4ec30ab397752c06d59d3b0c718d1bd33ec498515eb3a96a68508b319b296b3aa2196b184ed9f574ff0cfa9e2e659cdc99d0cb05098ab3850ad6186b9b82c6859d896145dcb9852865142c6b2230a142b98624c509d644c2acea882854d604274ce991312aeaa60c220eae8d6af235a604c2854d7330e4fd9d7a42cc6386394a2b46909fb3a1c89f9071832dece89fa862cdb90eb2bc1ac9d81493b5e44fcb3286d0ac26f847852c6d3fc4e85997317e1fd610c0aa628654d6143c57428632847996b08ab3ac43c03ab3963091146ae9fe10a255610912f643c9d34c99) (pk 9 19 0x378b31e61969784588391e2ccc30b3a764fc978b3ab64f8cf197081152b39771b9132c282a46116767d912c61a92eeb395b05489d2059115b66458c40b0aa885dd0f52426581059d4d2a589059c8793ec298950429e938ceaee0dac4abaa9801850b1250400c54cadade978ad8b312f312529e60cb66c284bb17905b17628ca913a25d5b27c504136528a713e4084d8bc94b1e424942678b731c614b796b17752cb18cc98330aada521561962ad4f1794eca192733224eae8a695d54c5786584b90729a4595b19e2b64f8a59662820a52a44fa9a03e204a096633c524ae94156d5306d2b6949be292544a08a092e2fe49ca09660a5505531632de53cb59492825e55b15b2a6ae82b6a78a9aba548ad95d2454d052a8229e4ac5ac3ca8211eae90215a4899e639ce17e29cb38b30df32c37c5f84096729c504ae88792f244b339c574cf15319e558a594f4a42ce6f8c6a9e15b615410cb5e429c55aba41c30ab39730e72ee54c54d8d302a78c6999302b58a78cf97b59cb5a8214f2b69384799ebc8f22822b6a795d12f14a2dc568a733c9131ceb05752343c5bd271be043952838b339c27c5498611e6782650f050ca7a0e2cd0f10721e5195255893851952948408a909727c09728ca92ac15a1c83794621ccf31cd3)))))) (br 159 (br 160 (pk 9 17 0x5d4ad25e16917542c9796a09d1bc979725b8859e614a09daba5b9c60a30e45852f0590a5172b08c18a1172ae80749d614b731c0a131c599612dcf309915d2dc26cc73fcd90b912725e2b6858574891752e42cc478b931c23d612dceb09316e17e2cd612a6798ff0b0a167199a0cd42c2165a96e2162d25852705098e5b893ace7584a8a515d2e411e4a85a8b914a2dcb32ceb08c7aa61675ecff364cf0b3ab635ac586c9161b25d9a516918b574a78b984f8b762d610cf0b33642cccd54d2737c38c5c9770dc97716713b306b4837aba71823da12b6b096a16756c62d692ee2ce56d612e49506149d035ba64a885085204b901d0751025c9b20951ac23c9d0fe56cb531c1a560d672c627662cbd9632ce32ebbac20c75745a4bdac2ad9662c218b2441fcc709d264b50b30ad1a42ccb395b224cd27c2cc5ec599323162b46693e53c2d2c5827cbb66c55d3b59cff071ad21c6ae96118359c59863ab622438ccd08f08f31cd90952b62b6c797217b2ccff33cd30eb19e1be0a31725b98e18e678f356c27d571732eea985c8698cf2ae54d8553454d750adaa634c7987985c9d60ea3c4df2dc59cad8b92a667aba185274ae86a4a554c2dcae972b498a0c5b0aad84785cb16b0856cc709f2dce3024c529462ea5b98e0a531cd933c316166284a331cff063ace5d418ec2ad20b731c7faba17e31d610a998e31654d6905fb16b0ab66f85980f4b32dc59ccf15d42c18e2ccb760c2dc60d8b0b959d5b34ce1) (pk 9 18 0xc39671671e243c42cb71d63fc2dce30e31fe7084f99e1c679aba167575630e893eab8548f315d3ac17629c9f29255c58d950c58c5b065bc9f0d4ba64acbf85fc3f14e78d8b2ce5baba69829c2dcb3aba698bf385770e30e10ff34c71a9e17235a71ab60d237c5cc3fd671692e65b9a616734c6b4b738c3fc274b79be2fc27ce338438d0b1951723c4b78df1e6bbaba0c11fe1975dcb72ce53cd307f9667085a8cd38c0c1264d30b71b22fce137d614ec3ac33c6385b9c60788c7655752ce1c2b79bead86fac61be33462aae1c63842e6938678bf384df085aeec3ac29784f8a70c753c31c799b211e3cc1526393e18ea79c618b5a453cad866ac25a479862d612ea284a549c1fe1feb4961304584b499aa19be2d22165398708111e284599be2f6a7853d750955a54333c2b6408cf0ad90261c3ad4f7443ad6931450c152668288ff3042ae4098a6f8859c618a3fcf30c11722cc2cd8f24612336460a163064dcc3a86314cf5743fc1823652716150c27cc537c990879b233c58453851a9e18f28cababa10a53cff31c294598284438a52ec5d54b0a7166c584d8b356cc70330a795b32aba95d284cf09314a5f8d498a6f9c2a985b8b399e19a7181e246878aee5b823ccd1824f8c50349723046299e6981ac7188b31c2b45f8b918e699c20c51822e4b70c709f3fc31c5c96e698c79a12a62e46999e13742c5c9c618a1463fc5b8678c5a16d098e10a2e4d33855d1672d255c6384d99a12f3344dc639825b84dc789262945d5d10cb96f6341e6e8aae408b793b25ed084f93218e5b98a1e219a304ff0c12dc679a61373145986995201b469634c095d2840da2994a0d25498e17e33c54cc74bce137d4d)) (br 164 (br 166 (pk 8 14 0x32db908f166c28638639862cc6fb1218e0abad22d6a998e2ea16ec49793c4e70790478b71675acbc95d14e639d6678558f10e719e639a62f2264598a99372a4302ad98e34c34254b126f98a0ab0c72dc4bcb313e75829c558c32a4e307f9561573fc9f09f33c3c42aca930cd30684ad93e5486396e2ae699be0718cf5749114f09b37cae91216e638a99660c31567f92315734c1fe658b737ca9624cd0b596717e30ca90e308f3fc5a4ab9232b65ad6731633c599a606d2b40a4a50b38fe2ce9795b2a42a4b337c37c618478ada1e2d2625670b32dc7d1670df16eb48ca0be29c850df29e29e29c2a4df352ba8d78df624c294a0e22ba40828c47244c531ce1) (br 169 (pk 8 20 0x16a2c85999e18923cad848881152598ad9c633c5d4ca8ab29e29c60d6930a56c22c7f8a72cc2145399e30c2d22164bccf23c5996a7098e2d232a102c2aa218f5dd890bb2d256d430bf18b2ce63847b0a2de5dcb30b30f6b48a18b32cead82cc6d16b2d4cf384df031b822fc2cccb19e1964d867a1650ceb0ba8fa2ccb39433c42ee60c3fd97216d68b495b15b31c599dd216166bd87fa86ba842d8b166c28b48cf32e42cbd8b315750c5acbbaa2ca81123f8a196737c87aee0bb2a5231d62fc6783ad2f16f43cb318732a61459859c951226798ec49b211259c5985986c8b324654b1231625e59af61d60cf5dcadb2a615510cf09f37d433342643844f99e19e9182d5510df26421eb5837ccf5bc38485ac65edb90de9995aca7b12c28264eb30ac08b390f30a25e43cb30204b531c6684f9be678639d62d661d5b246ba843ce110f29e758c29be0eb1a5c55a4c5) (pk 9 17 0x584bc97513765462cbc83498ac28628628e155d6910b0910ab18642cb5384254859b215659c2ea34a6e07a12234c690d32ad4f314cf1570cf1a42acb486795a1565a9ce0c54dd0b3ac5e45bcc50bc9ce30d572cead85e4ad88595b384c70cb3c443c3fcb72b621656cc736443c5a4ad98e628cd0c334c3342b4c71a618e34c8f1e931218e6c8cd5e421e738409a66299e958254df0ff34c738879561c630a2fc39cc73846f86f98a0bb8cac49791775d4c29b2528718718e13fc738b78d0af23154f07388592a61da155c5bd435a421e738b78e337c18aa796731d5b2a461433c6f95b316b38668788cd4acff2cc32c294ad9ce1c271859c5a99608e5f82a58516f56cc537c37c5dcad98a78837ac59670975e43fcbdb2a2debaaee2de2ce71ab66c8ba8b096f08916e0f626c9f5dcdf1c61be38d5b3346b4b38ccac25d4ca9790a8b16152bc8c5614216ab8bc9855bcb392e2ea17b6558b1d71be33455cbd96f17e6caf259c1f4c556cc715b2c215b31d671ce8387090b17b56c6bc8f0b719a3657915b2f6b38538b515b37cc50c7062ab66f93e678ad812cc531c56c5e456d755bc61cb5ac26c860c2dd7b08b14e30c5aade59cad98e70829cc71fe584b386599b1515ad6f1612dead9be5982dcdf196067dc138cb398e0de2cccb10b13e6796a2d66c8568ab18b1611c6ab93e2cccd1570b52ce4dccf166629d6978cc9670cab165e4b5ab655c59ccb09f584758ab95b17959c59c9f38c2ae59cb58c333459ce30b72f63125dd632960a517e2dd8914b2d6618d1aeeab8bd97750c60c2645baf25a5673642ae2ae59d0f32c1b2659762fc55cb38efad6698b3966709fe0cb2ce7f9610ab9673fc599c21673846c8b399a718f11d6978bc95715752c52c5d8c359ca18f12c21fe2b652cab18669a0e0e143c718ff33d23))) (br 149 (br 160 (pk 8 15 0x47ad613e658e116315e5b832cc70c72dceb163296306638578c72d65d4c495a1025accb3c46ccb58759632b65a58f34c1ce38471ad63162ee62d6b57425434cc71c632e316b5abab38738518b734c22ce10b91c234c568a331c71ab615b39c31ce154d0f0738d30b362d6b0f308f19631ceb0b599731c5accb39c5a45d58f2d667aa62161a6574e704a98e54ccf58d27069ace0ae97231cd30c73ac6c8699e2ad8578cf2b6a5832c5ba1663c63cd31ce17731ccf58d070e71d624e678cf96317956c156678b71b229658cd31c216e75b6a638638cf0cf1691852d4c72dc18eb49c2718ba8368878cf1d6c28758cf624c50c398e58ce154c56c578eb1a614a3ac6998e1d6939e219e0b95e4d32554f0c716314b26c5a459d5d0ba9022eeaeac65b9b20c7364f10c733443c20c6585c8a128cc7384ff) (pk 9 17 0x1c2b78b790f56c2f6b38e10a51e6176bb8d319e83a962de2f27183c4bb9a683aae1a633c0d9384cf4dc7387886798e7f85b93706098632c30ce343c5a42bc8798273aae1822a4718548b398218e629ce0d230cd30e70451026999e21e5bd770ff1c639c0518a931cc316e698639ad39cc105516e38c738478c71461b22e4951826999ebc8738708b719a6786986396e384e30619a638c708708c512a67ade0cd38c709632de31cff5a54f0d30d349c18ea79ce2ea6647182cc628ad18293ade678638678c739c71869ade87ab6b586387596b33c3c4e715b16332e1fe639b2334878598c12b643ce72a41b353cb58a78c4a1e3ad690812d6ae9ce0e753cae99e62873a1629e5743cc53cae98e6c8538d917553cb586256b574cf16b2ba2ba53c43d6b31c294b58b4a9e658a795d2d62d66099e73a4e0d904531c6142d5ad1b414e638c319654ad219e1ce33d0f0ad99e3fcc7574e154c5743c4ae95b41c2dc1ecbb2a67f8ae8574bb3fce10a338c152bc9692b654c608f139c172608b7ad22d2a795b0ab19762c624cbadeae860860ab65a443d5d39cd34ec0c343c30cc72162dce30c50b59fe608618b5837b0a0de5495d31415261972638638c10c72ae58c2bd6b2ba629e2738878cf0c739c4dc3429b99e39d5d0638c119a5b8799530a516e638a990262a9e7585489509559c638e30b70f118e61a0e18e2e438ca92ba7387199e1ce33c12ab58619722d66298e38c2d6638813c54f34c3141f4615672d61c6619522d2604c28478b914259c294c553c3423e88516b342508b90cb16e62aba0da6198e16e33c598b598e62cd33854d)) (br 169 (br 84 (pk 9 15 0xa19861124f8990a18b3ab66180e4c12656b0948b48cab38c498e4dc114ad8628f62244dc4e9824f92616a5741ed6916f32ea686196609d2ec658569361362ea50926089284a19866080f21d86513a609327f85983147b1e62654d026c3d98a31c9f56c811850f485a64453d8902d6154d14d30a6a4e08c2b12ba8f492919133a615895a46144e8653d22a25d5d100d03d6558914d264c11432d22b6615512d4a50df1fe204614a5087aee59830a5297537c4bcf356c3fc87a46143065065624a537c49ca78a70a531cf30b799759c2ce61a867fad26c86585285194b14e658bf0cb31cff0c743c5dc61459c6e5855d4a50930ff32c618bf09b16732c53cbf2946cd6b53424c5987b0cb17e528a1ad6b482ccc71812d259d8f04998eb5ab66f9c20c75d4126294c71be21e2ce7f863926316618ab3354d0df0c753c43c6face044b0e65c70ace7fad21be2d624c5ed8743c5ad6756c1fc5d84796743d2338c5d44f4b31752942eaa7ad25342b6a185a9666185997e1265ac30aa89752d2528ec9660ca2ba3687f16a5a55b31450c598264ab16609f194264b356cc543c2a2574b598a59c24c24cb598aa682d48f0a69c23e8ad94f14f2b63e98a528798df146146438ad84790eb3851a7a5998e14622c598c308b2ac56ca78a5ace07222daf18f60c32ca590f29c9309f09f32c638599867f8196499be196458c329449c59d5714643c99304e7) (br 99 (pk 9 16 0x9789f1e60c1294cb05093e0a1294b519a08b2946595b304df07d0a719a798508a73045acad175282574b591e095142334eb0a52ec284c137ccf0b594f2c25a86597211e608b30b356ce702d95b0952ec5599e14f2b6b4961294d915d0b5aae43d7327a21e4bc3346c8fa186504ae94218659af619e0ab574a10e755d970df26e584ae8b09735ac2d4b5ab6939362d65742d66785998b58419eb5ab69385a8738b097533d6b0c15753709f0b518273aae858678558758df33c3ac3acdf1964996a1d62b6738ab0df33cad0cf3646144a95d30459cc099514d0aba9ac698132ae08caaba0e716733c6196a16733ccd6656b05ab82282755913121c53165ab321a956d9514106fa821be599e216a6558b614a554456c5589f0df33c59ca88c4a820a1624a0aea122b48488228912d44eb0a498ba8b7b122eaa092905a9162742d44e9261222d45c99e2ad855ac634ba86cc2929a5441be788d9172a0b0a528ad8cbb0e2d6bd9570bb95b63473456d41615511570ab5acbd855cb395b2de58cdf61423d8d53437c53cb59d629ebb86f9a93827342cc39c6f99e295b9183505850df53437d5b5d4810498ab3ac544204df075acea099e30a06590223c26cc49bec2a82282ba94a16a13e6f94156d990ab0eb1566789393729e29ec492613e23c56cf3196408a0867b12b5aba6282846294618a2ea509be09b96724c2fc55ad62046d10a1261be4098a2e54d1270c69266f861a5e59816cc31760ea0d62046d28c1d48f16b1024282ec4bd6b23c14eb59be5a8508810ea1264297221626c26cdf09128cc533c53cb59772b632aa88ba8a78df56d6102cb12a68e0ad21be29c53c53ccb0ad8da274df11ea083cb2a16626c1648f2d585294e10b31611ce608cd05094a6c83f99e2a24f49b0b317729a5085989b2d42cc9d10a1852942ccb932c30a53c5f94a284a3384ff) (pk 8 15 0x4f8e116b2fc2ba504b585747d50cad8b5ace6c99e09e58419d690bb316a883c83c98633c4f89910219e5398a30e18633d4b38461cbb849ad25ac18233d875840cc97667b0eb38102d996b33c4fab62fd2737c1613645199e2d62c2538b598b59cdf0b39be75a5e18d2d2709431270813155b06d112ec93d0b902d88137cc53c43062e52f12f08725e37d673145f9d61be49c2ba49887132629827380ce2ecc5ace19e102ada4e18a18a40aee2c233ca737c574204cd12737c59ca73ac2ac5c85689908137cc50c5304e743c10f1dc3346094e6f81965a9be304e706d13a2b459ccf384ff))) (br 174 (pk 9 15 0x31631eb0839c6fb0e30e2c2c1b1e838c78c1ac2b38698cf0bd98b1562fed59a633cb917f334709fe1ce1d6b3ad60d93c4b096f029c6d5bce70e70b496f37d6730e7f859cbb9be838b096f1772de6f82ad771770d9584b734c37cff0c316f2e4629ce87a761862c66981895bd672ee698b39c27f856d6716e0b756d7715b2de186bb9b287a4618950c42c4f84f8b75dd5b196312678f305c9d60eb5fc578bf1bec582e5a5169384364608cd685610f30d333c73adeb585b8e116a2e4668b58b58f362c32e33d6b0e1176c1ac2a18c783358f684c5ac60eb1a637cb70ab5ac5accf59d4149c2e46685585c9ce30cf11850f36856f0698e15ecff054b125dc38cf32161523045c9860e32dc305a139c34c738e13fd5718b2f655c62c65d7b2ae5b8bd98b2dec7863ca90cf1ce62867982d0a6e2e61d65ccb70eb2ac708878df56c33c6555b5bc19e37d5b66462d612ce35e2e45ec39da13042541a4c1172758d097b18b5bd4d4dc42c3fd770c12b659ce71c21fe534ad96730d575ac1665dd610eb0cd306684758cf5856b06f8eb2a25b8cf0cf5ad670e717b1d665cb70eb63c3145b8c31ced096b1feab81bcf30708ba6185c8c50950b5284629be5b8708bf5ad5b504c7) (pk 9 16 0x16920e1ce60ccb0ff19ebd85b9833ac2acbd8eb19b1833acbd99e938b4845986034b06759ce2d27faae0df294179314df63c618c78eb19e738838e13fd4b1072ae54437cc7af25a55b041d7b0e732d4f26e196ab8c7824cb31a667a96296ada5224e38460c75ac6093b0acd87390719ebd86958331e75a9e2c630e58c608ab66c096c2b1631218667af633262c53c69d415ec615633ad5118b19638cc78659820e760ceb55c16e694c7af21572f6c28bd8c55e54156d2f0cb1d65ec41c658c18bb2dc6797b1511d65ed2f2c6a0858cbda82ad819ecb86a4cf54465d7550437c838699febca962f6172a5a9ebb85684a88b1865c8254df30430aa08c299a0955e4c154430a5b8758b737c29c4dc28249a966f99e2f652c2945cb0a7398a25e312618e309329e7395229e0a733c738c32e46284a9820b730ca934c6b4409851c10a529ec68e0aea5082048f3145c8478b930c2966f8978ab30aa795270a9a2f63acbb838c73af608734c93869af66bcc10d30e75eccf2ee09511cd79730af16e6986995639ceb53c33c65c5d4cf30465c5586f88f2f22f26099e6285286f982548c69c2a5893860a9629e4bc664e73ac39c52c9799e665af1795dd5104ab2e3044bc739d6ab87599f17931a3c57b175384704ba8bbb0a1cebca964dc1a6384c31ceaba9a18549c55d7956d6b))))))

set_option maxHeartbeats 0 in
private def part3 : ClosedState 140 279 (0x1040020504000000000000000000000000000000, 0x3c0000000000000000000000000000000000) :=
  br 109 part1 part2

set_option maxHeartbeats 0 in
private def part4 : ClosedState 140 279 (0x1450020104000000000000000000000000000000, 0x3c0400000000000000000000000000000000) :=
  br 176 (pk 9 19 0x678bc9722d6708c385c8f31c242d6b49c5ac75a462062d62e45f9be31e7ba761a63ac7383dc9939422c34ccf1ce6e86c4d333e146b78678e51cebd8bd96f31cc30d31ee2f2b785ed832de0c334d7747cd10c0ace5bc34cb68eb5dc36c638eb60cdf1030d1206838618cf3dc738c79832ee6fb0e17737c638eb1ee59d6b50c0d364c34d6330e20e73b1e0e703b13b28cd364cb785db0ebb8618f31ce17632c37cd118134db166cc187b8d35ac61cdb10715a3dc910bf1ce66cb58c29b62d6678738cf3dc39c679cacf86e86da0e172678579ce0cf14cc382aaee72af619b25c3fc569ba336838cf0b91e638c30efa8d32f6c1869ad66186e8cf39c61cb597b5dcc70bb9721566882acd13cc2e4cd9b6172739d6a78186698eb0cf37d770bb9a637cb70d118637cc7070a062d660c7982799e36cdf0a331d870e296d37c64cbd8bcade698eb39c61c34cc19a230e60cdf1932f242c70ad69385acbbb4a0af1b6688b59773065cb221b630c5f8689c22b5852da19f66c34da519b34a1326e80e972c2af2a784c8d309d31c31ca90a7af65bc2fceb0db37c33c6198e6886986398661c306bc9be336a797283ab63021d6c28759a261c58cc3846ace6f85f8d116b16648cc316b33c759ee24673833d871671ee33e63b0a5dc30a6e97760431d7b2b60b9554eb53d53) (br 182 (pk 8 14 0xc284f8c733c276518468cf09f17759ca356cc304b18e1be679b614f17b264408a798e678639b6152619a612224e2b6a79be0df56c598cf31ce716317741c37d270299ce1ce6da9e758b586298637cb187b8658bb18e4e8a918a186314cf14a18e1be62aeea78b5833c6d1ce19e638a30c733eb39be1cd28431cc553d5b3841c23d88b15b27c37ce70d330c56c6787397e19e7bb3e2ee30d7b07908f1461b63c9422a45289d16b31239c8b04e8a939c2d63c99e6f83a95b0a78f2568ad94f27460c5ed6b13a5298663836c993acdd030d0734c30c678e731c7582dce749c49c204cf8c761cb79be19b49cb38b3a86b1833d8d0db1ce30d670c331450c4e8a50c331c758c570439c37cdb0c71d61be678db1ce30cc5644156ea8e8b1a0c27459506394a3adc105d6d57953cd1) (br 170 (br 110 (pk 7 12 0xa30a330c32c678ff04b98e6f8394a30bb20e1365198e618f219e30c610c73845dcb98c195330cb597916b3dc698639be4e87b8309a61b61be7f8c8861af24e8b996b3221b630661af23c98e50859ca31962fc5b81fcc327c5983d8b593e2cc296b38b399e47c2ce519be618939967287286d8c324e4e9a61b6759321ca34c39cc71be264a9) (pk 9 15 0xda6d8758c71a667833c638639866986d9d68f8b598d18e3ac5fce30e308d18e6999e938a78c30c331cff0db1462de53c618db34c32c2750909d30cc70c72b6759ce09d294758538eb1fe1fe5dcb398614e59cdb1e43fc56cb39b62b625cc31ce14a3fc59cdb0528da618f20ea294a90e718636c9d31c3fc36c73b2a1b61d673af21851b58958cdf1030bb0a512e33c8398e40c2e4a99d61d68f9b623e08d2cc1fc29c91204cf0a7a0e6d828d0730cd30509672764089919f11a25c7918723e49c31d6f3cc5bc58d891671676255336c2ee838bb98930ab38bb8c298959ca31770d359db130cdf0c30a68cf53cc709d94e31c4e8b91912a4df0913ace73142bc1acb314e1be6d8bf0bb9670fe6f8d891e5ec3fc7b96728cc30a31d6658658ab17e1b632c790e2224c714f0c73fc31cdf0a71be7384c84c8da2ce47c6f94a14a639865c833229cf72ce5197b21618634c659ce1ce6d9521021464c8b38810d330c6da3e31c5dc2044c99e36cdf06f8bd93267a4e07f2bc558a70d331cbd8bc9722a4e7314e50bb0a31ee37c37cb330c40c6f9962c659c9394b2b614ebb8619666385ad271ee53cc69850b324656c48d6b1235cd990d3196146618c70c753c30c658599be0ea63ade166b18104c75cda12a429c5f8cb0bf1b6638408658bf25cdf2944ec5dc69a9e2ee13ac69be14613a639860c6a9e638d316737c31a6dad624661b820cf37c66d730d318eb585186798e5ecc3664a10a318e18e1b6b79732d6ca84e8a5634b90c729e30c6f8e70a99b639c818c309d37d85314e1)) (br 188 (pk 9 15 0xcf9b639c49c4ed8f33c31c31cff18933c60cc31ce6e9008cf98970464cbd9876c5850c186eb36c3830d9b67c39c678a35edad0df1a633cc29932ee1ce5dcd16346b4c686d8c70e75ec83b2a1721b66888394a1866eb3618ebbade1ee1866f8e51af12a1ca34c6395667863aee1a667c30cc70c75ecdd0db1ba1c636cab3ad6b0d7b0a35abb818ec48728c55dccf0bb99e6f8678bb8d319e31ce50a90e530c37c6598e6e9fe1be19e638e51a23745dc31d85314e759c37439430cc733c1a631c31d8531a678df59c344f75ad4b19b1ce3dcc696f33e0c33fc73af62d630c3745acb79a230cf70c70c72a46e8d10df3142e4688e098ab79ce0a51966387b8c7374264e50af1a61966382acb93941ca618c7375673fd4b07f8e71b6c986db3e0e53fd7b0db0639e639d9b0728f36cccd8e75ed6f1bf2ee1be31cf30ab3366d85ec639a661ad6a7a9a1a218a728938b5ace41c9f0c733214a6e8519ca3ac18a4c8b934d770e50eb18e244d10eb1be13e63972d68688b79a616634ce505c9d60b7344d347c24e69a0e85863863a9e5bc31cc39be33e64cbd9872de83834d070d337d6736c18aa78c70c737c3ad1f3cc206cf8bb9db306c386996e5ec3943cd831a6638b598359c0da60cdf0b91a263853d7b18e69a0e618758d310931c36c638d337c61828cbf0d30d330cb939430a428910fa18e2f631cd32741a65185b9221667591a1be172698c70d318e4e8518d32445d3442a4dd0d307963c30da129a1be34d85314e756c42c798e72ce07f3945dcdf3fc3ac6e86e8df36c39431cdd3fc314729952d6678c39cea78858729fe0df0dd53cb79ce19631cff66c394314e75dcb5a9630618e49d0b0f366c34c34cdf5dc1a22e462b3608134453cb9654e756d63) (pk 9 17 0x1c218639cd88315b164430c73b0a15ec69be1be688394c30df39da30e74246cd6b0e117b3941162eca59ee394d10bd9cad18bd86d97b39c39cc69a2848c2ad6918638bb2d62de634c316e384634db0d11ba384f70df0db424e754cb983dcd12d618e19e39cbf96737c39c5dc739d631c6f9a218eb5ac68f867834c7bb261be3dcc0b3e0d13ac7b8509a6c68d9af6b58d799333618e1b6728c5704bd86d8e70db14a2d666c6f8bb1a6509c23458d0db1ce394708c560467c6397b0cf1b639c30c739a60ea6f98a47d855bc3fcd686db360ab31d5300398a73836ccd9721e639d1f19f2f6508738db315890c71c23145cd856056319b2de64c1cec9b621b6cf869af61b61cecd851b265bccf8c2af6c48688569c20d16c5850df18e18e1a66d9c215668b82c6836c36ccf0db39c33c739eec98738739b6cf85dccf0e53fc73af6c8acea78425070c30c71a6d8a9e0e731cbb8bbb3e1cec996f47c34c41c639a20e752cdf0b9424b5ace14f5ccbb8a9ace0e737d4b0e72cec98838c29af53d7b6455b))))

set_option maxHeartbeats 0 in
private def part5 : ClosedState 140 279 (0x1050020104000000000000000000000000000000, 0x4003c0400000000000000000000000000000000) :=
  br 129 (br 109 (pk 8 13 0x31450d690c756ca68a094325c6986798f2c256c5a4c51a22d22daad8b3ac29da0e0b75e433ce10cf1c2b085b86198e31a31d6716725c3145b85c8c537c4c99e41c5aceb55461cb38528629be394cf1d6a98708d118a2e6aa9790638c31a2708bd8c7315675352f18316959c26461af62ea1beb48689d6a9868a861736544bd6716734414234d6737d4d4dc2dcb9867ace2f69b9410558d359cb5a9a18e18e186504b76941be315671412dd6d0d6a82bdab630e2d6b08b58a08c761d5b50d1f) (br 97 (pk 7 13 0x16b1c22dc6245a56d4ec2d2b6ab61c52d6708c52b6a58b38284cf38419e7096d16959d3b0569c2a59ee15a5ac5b8638a316ed28614b516b3856d0c50c5063a9a70ad6a5a3e1c22da2eeb382dd7716b2cce11730a72d6bb8b5ace7285382d56b3846399eaa8314bd8c733d530baace063ae6b3af6a6a5e16716d56cb09be838b482b45b9c21675ece51bea6816ebb85bad27086297b395550e1584534bba969b852cf720e2ee8f82dd4d4dcd3) (pk 9 16 0x5ad4b068aeea18a594d28656c50d773142e4b58614ccad6aa8b09551732e4614c51433455315316e30a2dd6b56d270b5aaa53435eb58c51a2a9a5e1995dc5a4bb88d59c56d0714108d6b4b90a996a25c469a22b6664c28528a191a68ada2b62c612e235670b511abba9608d59d431672ee2daad9692969d82944094ea98b59534bcc515b06116a9d8eb2dcdf00ab27640aaa584b52da978b38b912f50461cb99612ce08f614a50b70b7294b954c4255b49ce314b25e2ee1d65ac59cb58cb16b264b5555270971552c25ad271612d67b8bcacea184c86908d204cc8adaf25a447c97a9a629ca0b7264468b385d8ab2dc2dc55aee8f82ad432ce102132c2ad6342ada4e06b1762ad4318f336ada0e15b1644a86f4bba962cead93b20456c9d96e18e08d615275acb906911a2f24098a1432d42d51f16b2b6939ca698568a09772d6ba85a88d3145d4b58cb50c5ad5b0a319e34c30a5dd552b65a4c54ec31428c29c7b33c638cb54c1a69d96e12237c29cc71a20cf54d43068aa69d82e4cf1a231d4b3dc14e5045048f04b8b559c5d5632c212625c63ab66f99e15b2962ce4785a9ca14259cdf33c23c4f98eb58bb86f8d156c33c68a860d156d410639062ad6b2dd1f0d10cf5ac33d411770bda82678c5ad6b08539770cb1a6081624cc8e533d6b55431c32c9f0478726542ac6594e2ce2dc659a22f62945ba821991caaa96118559d6b33d53153153344394cc8c71a6b5ab6938698d107b16e6fa6e0a32d62d5850b30ab5acc71771be5accb16719637c5dc6fa760a11be2ea5ab320c52ea5a8c71bec28e55accf0638cf585410c70b58d15ccb38ca8664b51cab58b39beaa96133d5305298e0cb18eb18658c759cdf0c750458cbd9753454d4bce1))) (br 169 (br 109 (pk 8 16 0x528c38f3196708ad9b315b61cc50cf2b65b80985295232c708d796eb1823c5bb660cf2dd872b6bd8b08bdad22f667a8617e21229ebd8629552ceb7a9a0a12142acc50c5424cf10937417ebdab6978a7856a9a374e716314d22c3cc47897a9a15a1c2478f333ca718716e50cc34dc2d6584e519a26e2d6b38b996716f50d69169584c755c3cc065431732f65b95b0b096f2f6a18bd84898e5b99e17e1a26786784786899ec3af619eb1a6e17eab9761ca19e2f65fad6344122638509ba3344dc1fc5598e2c65b97b1ce62873a86a7853c6e8cd2dc688848d13152f14d25eab9d630e142295691675d439d6f16f55c6cc9e9612b62d630a605632c256d4f0bf18753c9e95b5bc0ccb4ace18e1862b4d9ad29b8a696155ce11ad26e61c6149bac619e3acc2ad61c23946685295239c14a548cd4dd6914d55c6149eade19e5a4668a91ce3c56762433c3c433cc69835a56715b39c33d372ae26e55ceb50cdf) (br 114 (pk 8 15 0xc71672de61c32c7594e5a85399a1635acc3ac29382ccaa94e24ec38669275ac534b49a22aaa7af60b519aaa9610529121ec68ad2a18d9846b126645ec6f8d15341be46ad2628b797f17e53c53cb39be2ae9789b16926e55c624cf31453c60460d693dc5a53718331c5855750c2962eccf18ebd9861552cc24c55d6b5a44dcab9692d62d2b3a9a3123326255517708115ac2ac2312b494a0b25a42145ec813142cc24e3d91e28c1025194e5a8539612b45a44ecb3b3229ca533c29e478b30b49612b42ccb930c678b0852ad2688c73dce119d28629e56c53d675345ec49cb797b22c9d86292359d551432f656c29d4f20122c9d891aceb48ab8eb1571432cee2b0e286a7ac2738638aa8ab1d638d370b5aaa2d22c25a5871a21c6b5a6e67831cb50cf61c584d139d0b) (br 104 (pk 8 16 0x5ad270ad9c25acdf0938e159cb58b33dc53ceb1271cebd8a587b8c35bc18ae0b3e26ebd858c33d672e6cb8aba1626e16e678e75ed911370df59d8d53433c6f8eb0b7ab6738518df19e1be7084594a1ce5b867ad62b633a678679d6b9a4e31649cf70bb16e1be3ad8b0a5315371271ce1be3dccf06fa4ead8938e73ad4309f1860a52b66f8ab3846cc61d4339d675d41d6e9873ace62c55c3ad8318f33ebb86792f1bec397b67429428d230b33ac3dd8b6344bc5ed9d09959c33e6f8f762d850c7b5a3ba6cceb2b618b49cb3b8a24e37c22ceb1ee59ca55d561055c9f19e53cb70e759c2ec5f8cf18639c20cb585fb162ecb71967b82e8f73341e6669d62862ae62cb70738da55c6598b59c6681f8e118a2a5b537d69) (br 84 (pk 8 15 0x59caaaee2d653c5d5675a4a68b3b0a2ee16ab38b4a6e55cc509b94f2ce2dca50a52aebb8ab96656d430aba9a2ce2ec53cc72aeb49232f6718c28c32ee19aa69692b62b6b58b70c529418e4bcab927294669c67982a85b99a6e837452a9e126166798b72d45387198614a29e2465397e15629cc714f1422fc2844f8bf28c2fcb730cf71752c255c624ba8b1b42a68ba96156c12c30d2f2d2366a685fab6b58a58ad10626c598c71964983d85f9665b8659610cb5d420589294df3842fc29ce142c53c2d255cb32b65345b9be29a0934bcb31572de919960df2ccbf0ad1c22fcdd16715a1675d4890750ab2b6b385c96e59861a9a374c702097537c2d26f9660dea6923314e7) (pk 9 19 0xbd90b0ba88a7380daa18eb204204f31672ac10275856ab62ec558758ab50c284538ad1568599e19e2b625e584559d608f5d4568ab33c419025b8c30e306790b6657506257523cb3b0a0a111e50ccf08f42c6d09b16e6194a5a82ea478ad0bb2860a52849b37ccf0812dc1b4164584811263a8e32ce2dce70b51ce10233d4316e619720a189b23c664ad09b28c3aca182e9366f99e17e0b523ccf1567986f96e0cf2045b986668508b514d2b42845a96e342528569ce1262942d636a862dcc33742043a85045d2d61be5ac5ad752046d0a70812d6369721561260b652c859024785d9be0d62acb709f2822ac5d55b1b4b5185274214368498b72d41b49d374534b08ad82445aade3aab9b42cc85054d1b416a2b66f941665750df16a1892d45cd415d4312478dac294a7081142ac568ea16a75834a9a738284750e71bea696e2ea0da1be408b7534e11850168169be05a59ddd5d437d55204708504eb1ce102614df534cf0df03d0f22445599e2aa282ba86fb0a7094a6285283c98e2164bc678b7186708f108313b2fc2c255d2f1ec20c9f0c719618ead863ace4985d8b59c231459c4ed874bc2c21ecbb18756c6596b49ccf0c716155c55c5d96b49cf318d2d231c585572dc2b65a5431c22dc4ed2f16155cc337c2b6938b39460ab11e102429671965a84e8b51865c8ad1410ea534c51412dcc709396a0c324ce1029157204b90408da5a4ab98a1694ecad96e6f8a094d08d314f139c6bc554ad9ce2ac5f9570dd19a3142d4629ce979d619a14a264dd02dc9937431cb939c3c4c30678bf5045383d85697e6f8508ad18e2dcc3384f72cc38c1562fc5b99a798dd08589b0b52826e98e2827b824e2e96a7599e30c95))))) (br 114 (br 166 (pk 9 17 0x53d7718e36c37c4c99e15a738678a797939cc50b195734c638e719e5cd9708fa960ff5bc2646d8d19ceabaf20a764cb986d8558db39d630db55d4f6241e45c8654e735ab48a58b19732ee55d4f62453cd4b02708bb94b07f94636c60cc70cf0d330c6f8db4dc918738c307fa1639da30639fe48c39d8f5e54b0ff0c536d4f5bc1a6638174d35dc738638b79ce4bd0b32ead863831d1f12f2b6738ff1b66f8679231ce6886d8ff0d31b67399753d6318f2c62de58cc710b3ad6b6143fc6d8bca46246b18a78689ce33c52c6c52330c33d6b28c52ca79792d615e14b624bc9fe17656d230df2f2b59861791bec49b631273aae1b65ac36cb91a2638c886199a25430cb90db5e468ad21562ec1567f92325e17918b625572d2699862d2196c49ce2ae5e412ac49a66d9520ca102e28d32d62ae918699c515b63c918cfad667849856d7948ce706f902075624c2a9e5ac37d79157264db314344a78cf88f97758c63b625ac08a6f834d5715730db10db02555464d8535aa7b120ad6c46b4df1a235aa7ad270ace1792d6b38b58235675e54b0b3b2232ab584784d8dd17e1724798629634c6e932bcaae0338d15e4bbaae2f2a596339c306b49770e75bc3fc738cf15723c36c52aaa157674c58478a5554c30e71b633c9965433c739a208f0c32ee7f85299ed98b392ab5a6e09f31c31c1844c9a629ccf18f19e6d86986d976176678bc8bbace618c717e7f8e753c2ce918bcaae2f2a7ab61815bc55d732c618e0cf1cec89a2ad8638c553c3fc6d8d699d6241b63fd4f615674bd7b) (br 194 (pk 9 15 0x2f6186b58db0e71b6758cb84c8db34c9397b59c66c7f8638c35ac1ee31d8963c66c6d97b17b5ad1f0528ff1b6c486db1eb3ad21721ce30cb516b18f39d271b10f21866891a1fe36c6e9520ff5ec62527295790750eb234c508910a0b9054991523fa48c548938a9264b50690e12a44c8268992d59509794e37c2fc698c71be1023886f8f25a833cb30559a66e8ca9724c8ba14e23c1323f8ab34c3fc738cf2fc216fe98619e30c7399624632c8585f9ce1be6195246830df51c219e30c30cdf1e42d663ccf1ce30c99314276bd8a912f1be664264c796b0c74bca749c0fe478b49be32c2ce6f88b28c22cc704799e31cb53842ec0cc2bca733c23c5198e25e6593b42c2de4ed0b0b7a6ebd98652aaa0c72f63146999e38434cc31b61d634c2bc5f8b918e34ca30a330c61cca95a738518c50c52f6bca9e1ce30ca796b0c32d6aaa5e1665ac5ac33c628d339c9916b2b52717718e2ee4b9670b38f660db30b598a295a532e15a30c6d9a616b1a66782a49315a73a4e6fab61672feb0859ce719f6b4b990b0c735abcb1e07f9a642ccb854b5abcaee3827243fda339a14a2cefa8d9c02bcb1214a1a67f8e318642c30c62871a166385e5892eebd8eb5ad4b) (br 179 (pk 8 15 0x7f8698c548d890cf33e31d770c51ce67c63b1e1963146e98306ebaac7aae1275dc34d8f56c36c7f88f8368d1196738b58d33fc9388f9b691834ddd24e2a4dd02293224e314688b59891a2de91a0d35ac939897d4cf6d434c5482ecff5dc2f67f85a9a6679270e719ec782d454a96918db0a318f1b66f86d92331e6997b24eadb5a2ee0e71fe36d8914a1b6c797753c0b53fc6db12674c7aae33a5e55b5a433cb4834cff0d31526d87f8a51b6c987fad2c181ed9d1ad64cb4b1e1ba64d6b0ff31e5aca7aeeb0833c8d2d23ba698ad86dad6bd834d6b49c2d25ed7716f63cc18c1b0ece833ccd1271c25282948d1741a6f18c50a536c1a64c8db17434c62b92ee8df8b4b0eceb120b5a4e19631c5a9c252b3219e37c34cc31b618649c214309c25c861952146316698a906d49c7096a0c796a6986d95249c996b555) (br 204 (pk 6 11 0x29608163c2e86d8eb65442ca555c23e4c85ec9933c6392714337c49ca556d790c3038b5a1ad63ce12d46b4a902e99e30c5499a31431c93893a5e1028598912f5cc032ab94f26e2d69399d30e56d7b29555) (pk 9 18 0x2fe0cf64c668638cd67c18adf8c3a1621666b22bb89d9930db3348588588599ac8ad61be6b4cf8978c89c120450c93b3ecaade29e4bc938f75cc64c9d89d8d5a966f8d599353c6c4d299d39a6b58708b1be25ebb98758c6accf8f70dd61c2d53b0cf64c11454b9a11ad2ad613249c978f75cd8916b2763126b442ca52d6a586e8a51d632ab5a9e0dd2641a24686896633a758dd0eb654e706e93211eca9b618e2166d94aab81acb79ce1ce6f94f067d550d117e31d9539d5756d791272165cc6857932217929455d7708d326e8875b7214a11ac3b42ce83a87f94a0cf67c758c75acbf853ae6d282cda10e73adb50758c3ab6c189e9a15bcb9b8a2b62b6b797f06b33ebb8adaf2d6ac22d61c258d4f08d38ab08c38b508931c7586297718ecf8ad56d811370699fea795b0b519d32a70aae2c6366ad94f32e624e70ff19f4dc42c5ad8955c6f4e2870b5a6554f23c29ecf9770cfab673997006aae19e2954f624df19d2b56914f1ad0c70db19a31c6e9fe322326c18c730c63cc1846b0e11ace9a51a1654e755c49c6546bdb355c6954b5ac1b6ab89198361d630ca9ce18ed68374629ce30d8356d7916b19318b5dc53cbc8678ff265a11432b6dc94a19630c294ad9522646891a1865e4c38c7b2656c68cc3aee2b661cbcb42ce817e33da120d3ac8d6d453c978a79d630ed08c394f12f60d5b71460c255772962eea78d08cf1c230c6dab6d6ac21b63fc738738d99871cee28a19796541747f8659b6d6a9e14653d5b5a45ac468d98d9a9e2eec79830bf19e31c938ab9272eed98638cf24e235a55ad911b30b594ad28bb87f96a30c31c93ad6eeb12322b48c489d893ad6eeaf21c230c678549ce36c34c678db26419e9b9271ce19e39ceb0e724e9189bad2d9b2a17753c9d8638c319e36c33c994dc93b5a2d24ec5bc60cc499555c3fd3730d9d04cb5e1a517c9d8cd5dc1fe36dad5a5871873065dd5b5557b))))) (br 109 (br 194 (pk 9 16 0x654504ad93b0d118aa785ba3e5d85b85299e2b668856d2f29e5c95e2d620e2dcc30b747c654b58dd18697811e12e5394a7085b9722c65ec5c852ad205a294cf3154f05eca70a74dc3154f5bc60c53c73af6b38bdad61c2314b58e7216b1a9a18a2f217262a9e17261ab60bf12e39c6e897ae618a3425bb0ea7842d7b56d4131c26c5b85bac62ec6384dd4d05da3e18e97ab618ea795a0a556ca684d90b58c5d9a27885ecb185c8fe56c838a099eb38739552b6b793b0a099e41c0d2838e758c504618cf31c274e109d0c72a4dd0c334429c838e70cf31c18ea6ace568bd8b49ce2fc534cf0b90ad33cc73154f03f98d2dea695507f18f5a4b785b8cf5ed4f0991ce2d25ecb718eada3e14e30c58ce08548b95545a4c553c634b58b396b5ed4d4dcd30186b6b0e5bc1d4384c48d359d9b0e496167c18eb6adec18b7ad6a789d96b2d214a14a5489d384699a514f2d6c4aaa19f53c31cc5862a5eb796b5343146247f0f131c152c4ad234a0fec4aaa0fea6ac61ce31cb484b89797e70860cc769465429e54ad218a3c4c75b413a3f9a6ad9be0688b90b93155b2aa2aab5a5e0b726423caa8ad9ce10a55839c8f09531caa9a65c8d10cf2d22ec204b916e38a534ab10708b11e638b7294c553c3442d2156638e753cad98a8f8628b586f8b72e5554dceb) (br 179 (pk 9 18 0x1522b66f8c70fa9a606a6f8c70ad1be34ccf31418e548214d3264dd19915b2a4cd0839a61526f9a20ad9be3689193a0e137c2ae5d4df18e4098a19e6687089d3743844097224619a2cc5ad5b1bad58b90df3d2b49521752c2409a208a2a42e4df1e24cb8a05b98e34c34c9937408a1a8813342043695a38218e369721e20e72142cc55a0e6985c96937cd112a2e84b8af0b92ec55c5c85390933c254549ba33630c255415a42ad5b31c634635071a756c624619375a43085a583169152c492e6f8638dd12a2ea37cd13c4a505489133453cb59a637c41cc70408a941c91834ca137419a6eada2ae3aa2a58925ede8c4b3abc98110930e5ac18afaaf26055b0675e950cbd8e15841ba698c50c7384664ceaf633eb58b90708ee334548b9625550a919d2f2c7895029625691d416e638aa9e228230c4e9a61e234c990bd9020df1fc33cd328416e378a7244cd067a8637c47c63d071be698bdac26341b5750b71beb49a217611e39cc71691ce6f86f8c72dc2aae08bd86395570481186699720691612ea409721a6599230c72f6ad84c9ba30663d692a44245a4d3067a9e55450569334334b49520c334c789550772645a4a9375890a796e33c2826e8a099e56cc70a09421725a55b09733cdf385ad0bb18318358cc70cd37c33437c529725a44c95229e4dc12e668c74bc73840873a122ec374c72a57b0bc97550472cb18c76243a8c30ff19e18e5d431d895046192a0a12e44883f96f19e5e4ba85c8ea4a99a0a755c2e58d2ea17229e504538df70467b120c3624c692a568c48751326e8c89892f22f219ac4902264a908107f41c2f2d99752646f9a2698f484b8c49831bd5e45ed412d6638bb0bc94233e58c20497624739be2f631c2157900d2d6156bc95269b8208134cd13142d6548ba9373445d44bd8d06192e2a58937c0346f9412d63742dc6f8b96b42e4c30452a4c73854d) (br 104 (pk 7 14 0x1ce4dc9784bcc3ada1a63acc6ac2a783ad2f26eb182825d4ca9a62ecc3a3e4bc4bcb79ce0bf34c53d8341d5b0adb062943c4d2af214ab685f8788eb4bc56ce70e721683852adacaaae23e53c8386999a3ac708a55a4116ab8294af19a2f275a5e25e39c62a9e4dd4d) (pk 9 17 0xa68c71b431ca51c215b15b534f114d31cad0c315a2de35e1af4bd575e455d5515553c9ba9a66856d7929e282638d319a628758a792f334186668c56d42958d09795a3143c4a55b421252aaa31e42ca096310928266d4f0eb15a314668c8ac60c55e56f4bc3346296b4dd4d0bb06930c0b49d0c314a274e104bc8f534b48a1a0e102578bb0b1a164dca794314f26e39d553acb90bca9a29aa08978b6a8275829479424c50a698e568dae08528990330ea67441d9533439cc512f30e42461d6b0e119acaada18d195334694c55e413e6686e9ce326cd96b0e16556d53c1744246194a2743ac699321d614a6798a3841d44099a19acaaaa30e5545557930223e53d8316d19a385951955055b66419a12891972584b4897989172585a50eb0a73345e5630538b95e54f0074b95e4c0ab65a5950c70993c42ec639725289787052f12f635570cd0c70a7334b7a5ebc80c77552f5e4baab60d323cc68638cd0b934d7953c1726196b4dd4d2542946e82dcb92bc29ab794f23e5d87f93723e53c4dc6554f5a4714dd0ff1ce13e654b5a6e53d4d14f23ead9a625e56c2954d0a53742b4c304bde712aa694e638bc96d2c2312b1863d612daab9550ff25e47cb316348c12e97ab62de3fca78caa6e47d691ba06a18ea78ff0b74dc5e52f12f2054d334a9097a122d2a085b986186424a08f1274212d38eb11f26e78932212264a90538ad8d230ca10b728253c9116f0d7ab6978ada3e4dca79022de4dc8f92f00753cad87f93723e4bca795b1a4409526684a93b26e58c2dc34d071cea78a795561c3aca0803a9a5bcb0a5e25e30c4bcc38c369d5b2e430c58541155534ad8a085ba9e56cd3385ad)))) (br 104 (br 179 (pk 8 15 0x28227ca796e31eba85dd6d14135a5dd6906d58455c5d55b29a9785a8a518a5b8ba95b29ab59be2462ea5b9ee0af17616e4b88d3dc0913846294612615652a0e1c22d6558bb2dcc70c526e29c29c2e94626e4f8ad89f1f45b48915b29632ca509937427651851ad652c658bb23420428ca516e4b9be678b78bb18355c5dc5b98e33c48cb597516b5b4f708d38431c578838af1771328fa4610253c9d88d2dcb59a6618c296d06fd7552c0f54f5dc2bc55853cd3174d6a8215e31cb497b2b6c195709da9e17b1754114108d5b4b497556cab96e0cf52c55d832ee29632d4105796f34c2ddad30a15e33d6d2d2ada461a65d4bd99b1852461ee31cadada2ae56d6960dc50639563265bc6395733e0d6774cf9ad5e4c28d9ad2ad82bcd318d2c2a18e118a2eebaa96c786282adc134c1be368c52ea70856c9796e48d7b534e7) (pk 9 16 0x63c5bc5dccf15e93867a3e4dc73861b0ea18738f30b74bc23e798e750d6313d18b644ce8c5ada3ae39c5baf218e0d32dce71e614a32a294c71ce1ce5ba5ea0857873a4e1e61076cce70d798e5ba5e0eb18e7386396e3cd1f60c2dc504d686fdad61434da55845bc33d270cd16e97ada5d5770bb1a61d634c1f56f39c34cc38c71ce18e61c6b4ca9cebc86298b5a51f0838c73cc314b08d6af273a5ec7ab615e314708639863cc28ccf0c19163349d9262da56cb48c2862ada31ab0b062da47c62aee5b8a19610bf16e31c31ccf16130e32a6b55b39d790cfb5a03ecaad2c785dcf30cf424788679d652a9e1322045b8e1191234528858ce9ce1d697b2a1d67a4645955dc634d28c688398e2167594a28231ac1b8ab08b69a50adb1e15b39c811860e756c9196eca8539730b731c6580cceb3cc1ba6398652af2ab86784c9ce31eb785e58f53c5bd372ee11aaba962c65bca58c790b2ee2ee6182dd7939d570e70c535e2fe6bc5f8e75e4c70bf1ce7582dd9158c18e528c31ce1e23ad9155c18ec7ade978b485b86998633c18ead9cebc8679792d218633cbb8e716ec298aa78678e73162d262a6ea685b8af0f347c52c9d99e0c73cc1546399e34c4dcc325433c9b9272aec38678eb4bd6b)) (pk 9 13 0x31437d772dc66c58ccb15b38d2f1770a93745d4c2ab62eaa6ad61961965ad431872dc53ca92962d62d6a18b72966f8a68368b32ac5d4b5054b6e6e9c20a60dd2b4ab1c215a4f87089f2d4d33fc66c5dca1ab62b65356b175286a58294710931fe3f82ec952dcdd04b9521765b9c6028d4d3c4ad13a2a44241d49d2e456cb534c23c5189315b29ab585a96e709860b549ca1850cb534c314e10a79c219953d2716e07f1b430ce150cbb0d328629ebb834cff2eea08708c50c534d4d0e12ed7b12f0e15342945b8e112737c69aee23ec7ab603f9775d4df0a306d0c32d4df3842445a9a614614a2cc519be34cc552c0ad2ac56cdf49c3745596e08f614a684115b14b172c2aea7085185996a2acc50ad15b2d4204c512a69ad6678a588f1960da2bcdd08f196374a90a90b32966f8458c7a96478b71965a8ad8ba8ba1a63a8b70752a4a695a1be33c6dd770c3534126a59095ec2824089356c5b8ba9965c8e297718f172ad8adad211e2b45599e2b624c24ca95342ccb7314e7)))))

set_option maxHeartbeats 0 in
private def part6 : ClosedState 140 279 (0x1050020104000000000000000000000000000000, 0x3c0400000000000000000000000000000000) :=
  br 154 part4 part5

set_option maxHeartbeats 0 in
private def part7 : ClosedState 140 279 (0x11040020104010000000000000000000000000000, 0x103c0400000000000000000000000000000000) :=
  br 104 (br 92 (pk 8 16 0x17410e30c5d29a5ac3dd2328c5589702e9be5a89793b15321c4f8b4ad61666d887a6a1be39c69869a461ce27cb30738f630c918da5189a8db2462465a4650da6593a2dc1046a5851d95a45a5751614d431d4d0b703587f13a26cd31ec1463d8da2e87389319e1690a08b20c1fc9704398e658cc814ac25d459cba969104a30832e625c104879961065193a0b21be5196a0db6142ce63ad206b614614ceac22c90a52813636c428d6996d4837d67705850bb8da0825a85dcdb1e443c699ad32d690cb0b99b62d2d69beb091a0320e71be6b5991b4306b395d2ae2cead8369660ba1b599614ba86b46d34a5d4274a5036b3ad481b45d35a2959958499) (pk 9 17 0x4f92f0d347c32d0f09313f2ce47cdb0b35ac2cca50f34acd69be1ce34c4b89193f23e33c6d9762fc1b4b30911ba0da5980c9850da5d9320cf5ac264bb0292fc8d0c196637ca511f2461e63689395720cba96a23e40c7e8369be13e7b87e8f70f72b6519861ee43c56cd6a461863cd351b615b6b4df2ec39c6f8a52d49d58426a518418912dc5f8469751322dcb32063f41fa5a4ba9ee2ce19e9a8b743cbb0b391a294df04514a2d2614adad648cb50125ad5a42a25ab2a1222d42d4a55d46504f84f9667b815427c832cc20cc50932d4df0ab9667384d49197630d0f2755308d04689716e6796a32c28c6585a96e81859ca195b584b486584699e17e33d6949c979fa2d25d46e89909923e2468793a1fa2dcb511a699560726b426c598ab1b43288508a0932ac428f317421433c6eac210ab69854d46b4a697505d5a41364b85d2143296e0652dc4298a1fa27e27e7982e9be498ba8ae9752d2d68ad8ba9696b5855ac4fc144388910fa4b84899e314b72d40deb68e49b55a4a8863c496b413f23e1f4b32a249b2a11f24c37cb30934fc5d16d30a30a18559dad2cc30ad69bab58a88b095b296c287b91f15630cb327e16d124dd4d49d09310f1ac544b986b28c6f8458359962a25192e0722dcb509b16627c1c4cb1464e8b096d2d25d41ac5d05d54462cba9962dc910a897566419e4b97358485294c7)) (br 154 (br 182 (pk 8 13 0x368dd17f19e375b13821ba4e8508ad94b6dca507bab62b6c284899e628d78dd0db4fcc2b6a1b21b6638698c747c58d2f13f43d8b0d313e1a66d98718e5ec1166c8919a627e63ac62c650c654c7a7eae8c2a967f8a792f0bb0db2dd3f24656c32c4785b9b252834d0308b364ad04e98e2b66c8478f20da678b194f296655c112f12f56ca58db6a4a138c56c2ec6186d97e1b26786798e8f87b8df1fe32c4f9030cf1fe6d86798ea18698c709faee6d96618ebf89f8878c2a7ed597f62d61) (pk 9 16 0x6cab653c2b697af617258ca7aee2562f660d432a656c60c91867aceb988798b1febb86e8bbad62a638c314c70c7b529fab635243c7fa8616b31c34c6bc6d4c531663a7eb9b320a256c24e28ae627e2e6e0b7acaaba1a653c8f85fa5e1a67383dcb30cc98e54c5c98a47c40d8b5dc36c5ecc994b2a27f829c2ac4b98a63b4e14643c638519b249ce0b16197352c386e9c167d530dd0a730c62ca99960ff1bea99662a64c83649d2b44909715332c23cdd1662642a6a898a1c61bea995ada8148879be19e2965ecad9ce2b652c9731c28c8786d88531cd30c730636c39c55aa618ea5b825cace1b227e638df0cf0c747d510c756c2e46f8d30a59a631dc159d7317b0c5664664bdaa632ea58c9830cc76655b5ad85091b065dc13f31cb915a8f82746d0b931c698bb97f2ec3f4699b659856843ca5172de82648f90f27e4e86394a2e5ad04eb5ae2b1631e17634c6c859cbb78c2c691b162ce6db0617662c66cc595b33e4f84e887972818ad89792762cc71f51031a68f9b6bb8d58db0d5946bb80a4a51326e893b2620631c97ab6bd831ccf17e0c71ba81a5e2b66f8698679be19e63a3eb9b3a18b47c36ebb86da46b386f8c74bc4bcbbac614a0db47d7753c64c59c33e6da3e356c5aee356bf8638d35ed3f17b2ee33e1b231d7b0ad5fd1f10318e2e4bdb3a1a640c6393f25ec5ab6d289f84fdf922c5b99312f36c364364ad7941b430c5dcbb0db2cc9d0df18e0d66c94a08334c5d8458db36434cbf2b51f17725e372a9b3a1a65dc47d5b12f23eb58cf93f1fe43d5362c30c6385b8bb23c1b230d8b1b66586f98b2cc1be4e8ab0cb166699320c725ccf8d929436cb90599a636436cdf2b4132698c73756761561)) (br 174 (pk 9 17 0x19616e314f724e2b66f871a7e2ce4fc37ccb1ba7f85a8629ee19e6985b9be3fc0f754cb085a9c62e462c62ab65b8678479a6c7815ab39a67fa7e4f8658c785b93e2fc5845c8b0ab69f9a616149ccf16119e73879879aa615b5dc5dd6b09d2dcb91dd35ab09be0da2ee13a6eaa615618634c5d93a091ab65ac752e5613dc50c59cbba7e216624ca9772d6ab84e8b537c0ea5c86e93a7b9fe59837c87aa6316a1887ab608f42c5ccad9e69f82e87507d0248fa6790a085534c50a110a5c856c1d18b2cc60d3f30a314ba8d69ba4e8ab9852d256c9f8dd08333c6296a5b8534698ab62c2864d8ab66cbd828d530b719e9f873aae0b91b4628ab93f13e4e8d696a6fab60479423153f2ae85b1e0bb9bd33c5b55b7746f449cdd17f2c2b48c596156dad05cb0aa6ad628625c6e8b69674fc2cca195718b4fcb50c5a561a62d453ace19ea8867a865c9fe638bb95b0b5ab6a98498adad632ec7a86332286b08c7095ad656d0f59c5dc2eeb0a7656c31d432a67b82ccb719e2ce1baa1b1e1ba1672c2d699eb5a4e09db16172bb8598b963cd318f33c54ccb4fd030b92ee172274c72c20a12dc274b09be2ee54c718b91772fcb09b22ee2b65c9a614e2e65b4b39423145c85c8bf0b918a5b8f356cc74fc2fc56cc714d2ce50c172c5ab6584df55c2ae4fcad1722742b4df085aae698c73fcdb) (br 204 (pk 9 16 0x1b64bc7f8b317464cb515a3145c8ee973392ce85cb9a654166698c318b172638698c736c31d570f4aee48c53c8f86f85c98e43d676cd5b0df0b936c818c58b931d7306798e2b69f8489662b681836cdd1fe4c83c98a02d1b63c8659324e80b4c702c85a6d9032e5c505acb32463c8e29320f215b31c6d2e42ccad0df07931cc51d40cb972b398e40c67c5696606b16e23cc70410f26f9b61be27c37cb31b62b637c5c832c531be3c83c93a04a4898e6283150f0db55c36cc18cdb3e062f08dd05d2b5671511be18e7b818a06b9b521b71ed62c1b4b931c2e45da0617240c6f9b625636c4cc02c494a0c5af647d5b1532b6b9b2ac281bab58a540c08a699b64fc61463cb5a06a5836c614624a51ba81b5610363d8354d750cb0bf1a6c5867a3e35a5d42fd3f0df0cf4fcfd0a513a2e4619ee34cb315b30a3169f862d3f6b44fcc293a3165d44b97318560c2ccc5ab652830c6d35a1d436e3694a5c98e0b51642ea264cf1ba1765688a8184c86f85d2b412e2fcdf1570bf56cc72941b4b936d61) (br 214 (pk 9 16 0x638da2251244c8a50ca326da83286d90a5cace2a616631cb51a70b332ea5865d9f54c9d19333eda8818b318e29630663b160b26d82c8db1a765c62d836c416462cbd98e316a5b126a4b917b29a1974ad5310352d6b0b398e166a98e304f90318ed3836d3f21ec58d986daf6d4972adb0a29e1fe49c8782ca9ea98a68e328662c49d6314d54d0302cac69f830c6d3a218e37c25dab32e2d40a23694a0da36c852e46ac36597274166c986da460da9f86390337437c65c42b926244c86246d2e54d6d464c9182c8db246e49b96756715315329e4e81644b90a5c8a514f2a6c4822b72c2aea2c63125ecff0c769c36ccb98354c3dc31d3f0c727eb1afe1fe3061be3fd9754d430739874ac5acc7a062ce6d840cc747c5ac61d5334e0cb5acc7a06cba9e167206d3839d7b54d5b12721e1ba5d46dace1b60b940c6d8dd59ccba9e1b640d1f051ace2cc8fab6c2ad230a5d43dc738739beb397f1fe0cfb2e6d4c18baaa6c28295856f460c60d671b35ed6917f316ad98e06d6945fc27d1f0c759d852f62ce3668faea17e34c34c7f9660b942c7f98ec5a7e18b17e9f8fd11f27e698ad82759f61459d3f37c47c9f89f93a2e4c736c1ba23e4bcb30b356c1b53f16e4e84c82ec619323696a2d636cb940d61) (br 194 (pk 9 17 0x14f114ad9510ff234235952d41661be6d9fe1b640d531031b67195a2b652c40c6d8ab2d65d41b65590360c3dd510731eeadaa60112b408a419752d4e30cb00ac492443c8a52d4c70b6892544ff7b42ae6e86caa62a61ba958365532cc186a9a062a6544ab8a89570ba3c8ba8dd2440759531cb5059cdb10f2d6a686daae7f84f8db1730ab59d030df2cd530d313e16e818db38cad09f16636c22c6d95601d1145d48501d0b42d63c8ea6398ada827d8b0dd0cb294c70ad8528b731d8b1fe598528b718b5ad0310316631c6e863906246e6aa627e18ea59535d427c54cb318e6286f8a590f0db38c55c878e71eea998629643c54d0332c36c35252aa66286e8478b58ff0ff54cb31742a63fcb31d437c4886f8e223ca531c6d274196b383f8b3ae65a52b019ea5acea996619e2ae59cdf36c54cb58db40c216a98b5a9e55c215676d431e36d570a51b6a785a4bab1e2ce55cdb54d830b30790ee31c56acecb8c58519fe54c1b231cff4ac54d031b60cf40c6dae6a888188185198e36c36c63aa6b384585298e36cc513f2cc5ac6d84b88531c5f85acc743d8b56c2eec58bb8db55c62d73031c87b1e60d8b0a50b740c126678b731da759c31c8198b5ac5acff15714f29ab5b6a1b61c569c4bd8b0c73fc34cdb59c40c53cdb5cc124b9bb2a885989f0a516e8181f98331c234699b60aa18e175b508d3656b0699b640c6394b5cdc109790a25c2d4b315340c3646386390a6db121672a610aa6b12ba8b25c84b8d918b5dcc785f8f76ac6ccbf98f6d42dd5b18b36a4f81eedc8528d96f449db52cd530d28da1b533a368ba06d1d4b902eb3e2d6da8c32d40fcc59671831ac47c9711e37412e149b25298e0b20cf1b5c50d315b1ba6184c8b933c54ca595b31d8f0cb9932f66956704747c3758b5ac2745a96e818a78468bf4fc63cc1aae041234364a515a0de20c4b93a6f84e8569be47d031a60dd294c736d61) (pk 7 12 0xeabca71461c6adf538ace85a4b916972448c36c8d0c71f54ac818ba16331c31cdb063ac695837d6315a81a9ada9c5624d28cb8db05a42d296e28b494a11f31d4d40c31eb1a7e1831143066385c9eea685cceab1252aa6ba8378f313f3fc5ec63d3f02d5a4c70cf1be40c7389589d27e13a5298eb186390352d6d))))))

set_option maxHeartbeats 0 in
private def part8 : ClosedState 140 279 (0x11040020104000000000000000000000000000000, 0x103c0400010000000000000000000000000000) :=
  br 104 (br 70 (pk 9 16 0x1669f83f5cf2ee55cdf13f0fd55cbf0bf19a2da544df206978544df47cdb16324e55c8fa1625e49c8f8ab9be4acf309791f42c2b69791f2567985f8818eb4bc2dd1f36cab08389f8bf23e698eb42c2b64289793226a6f841cd92dcb499e2f61be47c5ed955442b66953f12f2c69a8c794d5ed790bc92f55cad897ad627e1d6978df59d851431be47d6936cb908f9a60bb43c41d632963ac2657b075b4e63d3f08193f49cd296d0d95ed2f02a8792e428cab1fa0bb1e4df05cb6e264d94d4cf11f25e2868388faf60992dd3f13f33d0b14f28647c72c5f85b8e61a63ac6f9724c86f86f94353c34c818a19be2dd1f60c5b4a197b13f3f53b09f9872ec5985990206d37c254d92e4cf14f0474bc8f9566d83ac2cd270bb1d6a7875a5e41d350cf29e0eb27d1f0c31d697af620e2dc5f85f8b747c4d4c29a50b766cbbaf230e2f2bb9669f9e6b08ab8ab9e642cbd8ab885a4e2ee7b8bbb2aa8855c7b9af1832a2ce89fb16b98bd98b56c3649189a9b6b3b0a1be0b72ce6786d9be43c61b3a24ed68ab86d92359c61c3ad83675b515721e0d66e59d0df21ec58618db59d855841b2678aba16059ace314a19be1955dc5ba7e55cdb0c59fa2ae6d96b3cd6954c41c978b18a9a4e1612c62c258ccb29a5ba7e4bc2dd1f42c114b18b1ada276b098529a0ad93b29a9f8a697759d7915313b4fd610a7aa2c286c8b75b4df05b853b162ad790b916e2ad8513b156b0a5e3061662dd790bb16ec28ab0bd98555d950ab5451f36cf1) (br 82 (pk 9 17 0xb715343c26c49c4d94637c5345596e0992564d8b72e437c758b50c531c21e18a75ace558559675d5990c50392c6d684c97b6946754d17965416e535675d45ac0942acb718ab3b0a07f10e15e2dcab17b4ecc1ace276264975b4f1025c3e9e24c93b0ab27660c37c5586fa765baceb08314870af0c713a55ac29a8ca86297b32aa682dc9a84c98ab3b0a0e2072b3838a864d5611c118ab48bd8b718a50c50d6729a30a535835d55339c2ac6594d15b1735348385ba7e05e55c8f8b08fa534e718678828c49c97956638559966c89392f18e28656cb194b4d4264a68a69169f953153544eb42c1026c86d20e0da6f84b96e17574426c8121454442ca31be2dc838c52ea21e40c75956cc8ca8544eb1be6554d1e31320da62b0a5a459d7554c20428c2acd918e37c6d0d90bf3ac364ab063216368dd24449cb696a1d62046390ab08a889517522419c658992a23684d8d29432164d4eb21449c1b5512d4b933c2864e953057a5e0b75ed1f16d11f1225ba7e32a2864baae7885f8c52a633c5c85f85f9724285f85f972839d617216e172a896d3c44ec5455716d5a49d37c41c6789789fac24b8759560af1726f82592f27e6546553b1725b9e227e33d53364db) (br 76 (pk 9 20 0x17307160c3ad6736a0aa04a59cbf812ac216760de5143734dab32ae8618d916b2c239d271b51b31a65ad9935285b0a21636c79885b6a216c2af21b6614ae86155d5856d1831672970284bc87b32f2885b6a13f58439d672c6216daaf21e642c42d530b185254cdb1672865e56b5d433a4fd615b427e0527590f14373459db56642e44fcdb2163cc559536443cc50d536a55d1b52ea16e1b65d8858da2ac364dd5842f2b69753c43acbd90f36a0ab1b57554c4577456c34dab1d565c65d870f35cc858738cf16e30c6eaf61a642db513f2f6d28398b9029584788678e70f349c5850b1b449c858c8b2e4e8dc9a97e42b62b6c591f2cecc80b49d6e454c42d5b6a47109d15662b0a0963c42b69f8adb3a21e49d8b286b0ada15636c7987990b14f6143cd3f58408ab0985216a9aeae2879833d676645fda518b15b54d911270f30f350c6990b3ac3ac36b3e2ce6c90f0b3b06c5885afe1b640ac987390f56d7b17f2f6d2ac23322ceb18b3aa653c6cc6d8798a79b6c9ac2ba85acd30dd2dc5ac93a560dabd82dd2f33c34c2065ca86316bd8259fa2f63f4cf36c1b4ad92b42c79af22a63c436c3684eb722ced48e2167054c8979695856b4274788e4b3a21623e65d7f6d42f65fd536442e650d5329eba87e90b14f23e8183650b1e69f97b0b913aab8deac6bc815d2a6d49b9274716144bc6190f12721e5589f9632ba53cf15b5950ca93a6443ac9f963296bc875b0a0eb42c6d8f357443c36c9f8cf30a6c82accf1e634c7d0cf374216408db21434c1766f9e61be0ba6c9b64eac20b3b22678c59b621633c9106f9b64e9721ee43cd489f8f721ec887b84e9be3acbd90f14f21e3dc6fb22b0859c629b22ee59ca59d61babdb0aa9a6a03536c39c8587b8df3f5530d312a21636972055ca796b39d7b32e2ae8582489fb7a092ca9ad3f5793c54d) (br 166 (pk 6 8 0x103296206978a590347c19e9f8978ba9794fcf331c23e6985b8df1a66d8cf2e416e3f53f2ae3dc3f4df54c186978978fd36cf1) (br 154 (pk 7 12 0x2bce719109731ccf01498e798638b70af33cb90ab0bd9a6614bca162ce54cb08fd33c2bc5c9be23e306b088fb0a27e37d793cc951611bd31606a6e59d049574092c8aa25e4911123e88f87b98624e53c9f84fcc73647e8df3cc2ac6395339c9d01a98e5b4ae95302d0df1e64e8d9614c5) (pk 9 19 0x1a6199704306a88b72ba54c9396b61450d6115b15d3c4b0ada0c721e558b6a566157939c60c574a996116121cb711f30c50ca99568585f96113f54c3641b4df2e4615b90d31fa559b629e4fcb08a896d2c224eb597757453c9faa6798b3836d6723eb08858f32461b69faf22c623e4fc6dac22ce3cc6daa2ce8585832ee30c47c9fa161d66d8a19e620e4fcbf86dace47d915745ecb393f13f6d453c9f9e233ab0ada10e60ca9855ad627e54cb5a162c21d6b59e610e3cc559b6ba8da8544ab07998eda8f15e415e2ac6d0b71ce5a8cd0916d5610bd9e62f650d611e2b6879885ad62a66d8a98f31b636aea1535d489115dd16b1272ce2b6a9ae65dcbd8ad953276276bb97b13b5ac5ad0b15b0df1a69d8ab36c316ad95314f2b6b59e62ce53c05a63ab605ab586296754ccf61461c7981694333c8589d8cf5ec42c42d872d6da8248cf07205238b0ab08bd8359674ac619b50db29e7898b19d31650c50cc35856d0451b633c7985589f9e633ca1ac235e6146d8f30cf27e85aa6bab8a3ea2ce6d5990c31b654d9108fa1620e738db2ac37cbda762a61d6cc99e24e7988791f16349c8186185b9ce1fa6dace1b6a981c52762c24e8f98b5fc644578db3161e636c6d5ed611670db53c0746d8d32165ed5b0eeace2b6bdac21b62ac5ac6d8b733d6317b3cd790559d641c2ad0b0e72dc174c310736c58ca594f2c254cf30b08911723685a85a8da4499eba8a985ec7156c42c93869af605a4a8b517b6e561615ad17b2da54c56c50d5d2c655c55d230ba98e5a8bd95d2c65d4574ba96a5c8a195130a0a6baaa67388f8df17e18b56c55cad883a9e4fdb304496a2564a96e638ab08954cf315116e254558baaa62a22d4b933c2dc55841c125512866c89faf618b545571fa4e8a7aa610a34c20c5599a364b936d95)))))) (br 129 (pk 8 17 0xbd9d638c69d6317b1855b56108d2c62d635a5bac21d65ad512e45ac744545992944c9613742564791f2860ea32c5b81b55b26452af22b650d5d0568b726447ca191ab082dcc70fe3ac1b48114343c4c86386d28443c21e369324b83f94a0eb06d43d61234df12b2b628653d7b14343c14e4298e6981d4878b7196bc8658b7294e306d1732f25b4a10a112252850cab14315a2cc5ac8f1432ad61264dd4d459c2fc4fcb747c50c9791f31c544698bb8bb0ab2bc698bb8b39d65a4df1350cf50c6998ea7834d992c22c65440ed5b50c2bacc9614ed070b4ac25dc584b4a9e2d25ec37d770cf14a5a4b70f131d5b0d359d1f0c717b26ab1867ac220e5ac2ad675452f0a504692269858d8b1632eeae867ac29aa7e5c85595318e23e54ca10cb18e25e71833d4f27ecc95313f23e7894a15e4fc2acb0a0e50c8f85599e54c99374db) (br 109 (br 102 (pk 8 14 0x27e1a62cc558ad33c2e4558cf2bc34cdf0bd99e12f15a679d60ae9f86993f37d770df61c54c418af0cf0b94fcd30cf37c3c4559d65b8584df16133c2bc559fe4b8a98b90b38ff23e2fa9a1362145b8ca89791f534ad3ac21426c5795a0c52b4254b720ccf0b725c15a6786292e15a2868f9d65598e0c61bede9850578ee7981147f96648c4ba761435741d68fb0a1d6b983c47f96613a5b84d8d32e5796543065e431d852e431cf110b12e7f87f9c654d4d55c4bc8f8a8ace23ed685791f3c455c34c678ab59cff14f1fe55c9faa61c13fd6d0d095e2ced696d5842cc2bcb91560ab4bc2dd1f3c41e633d7b18b5b485ac22ee30eb58678ab59c2165989755cff13f1be3fc30e6face55d536145eca88b3879aae3c46b58b5e437c4bcb585989755cff0df2aea9b0a1beb48814dcaf62d2365ad0f09b94fc6990b615612548d) (br 110 (pk 7 12 0x8f9760ab2b4c70ae95331c6994215e1565d8559d60fe50c54d3531c1842ac67b325081a58503096e4a9e252832d3f2ae50c1fe3b95e4d42da9f9fa2ba584559d61862fc7f85b8ae94d55d1f16d2ba47c574bf2c23fd3f34c2741fceb54c2ac7e84fd6117b3fcd333c99) (br 98 (pk 8 14 0x558f312f23ea889d8f355c2045b8369be2ec14cd311f2ad4d0abaa25a46c9091a627e151234df1514bc4fcd32e434c97956c286986f93223e55aba1a64bc58caea7e9a8e289597b5344fcc295d13f5342ac2d1fa67862c2846d534b90b94d421c5d54d1562ae2e58526a5298e31214d67c6e587614ba8a69690df306758c739c58cbd8684cf2ee2ee528368299bea6aea11ab493506fb3e31c33d870ad98ebdb0aa7810236a9a5a439c63b0a57557060c67a6a5355d2d21b37ed852ea3225a46cd7553cada7ea98ce8678168ab3ac6f84e9a6c2834cab13f54d7506787931c698ab57413a1685589faa6ba95d2645aca981aaba9a859cab8bb0793ac54c5c8cf31c31cab614615890ce8ab93a6f81e44899e638559fabc855875aa64fd7529599) (br 92 (br 154 (pk 7 11 0x1a633e14a63a9e1be67c67d4f41c62ca98c5ac6322aea7e3160eb37c698c7584624c8aba8f86399f2ee27ebd9731511fe39cbb98758c4fd5d6541a6bb86faa616e4bc1b4df1a61836b4d958459c5d8b39be1426c83698e5299e19e2d65dcb3a5e0de8f883976076578a79a65584fc2c29796e23e4bc4bcab59c5844fd5d41ceb0a706f2345f81bd7719558cb98fe20e2dcb39d66f8b38ff0bdace8f8584ad4fc5854f34c99) (pk 9 18 0x1612ea12255c6392a0b211a6c8eb09555c63b0a10254ccc8f11b22c61cc459be2ae5786fa3e19e1e239ca531c4bc30638d572c6bc91f26d8919d16327e13f31c7594d132abaf21ab33d730ff47c33c5dc739325355b0d905908153417e40b06142679d612a204af14d19e6396e30614e2dd3b0b71762bc5399e11f60c5cd9527615ea69e21a56b50915b19e2ce5852f0d6ac28f9d646af627e27e3ac63863a5e39c25e75a0ead85852f05b90718ebc95b2c29fac627ea986258508d11f294b096908d1cec2b063321b231cb995b614b4b2aab8ad8639630c756d2f0c19695e53f23ea6a160f137c33ceb0a531c254c382aab6bd83acab0eb18e67861c8d60c55d530e73064ec31ccf5ed611630ff54c18e67aceba860c8d08d5ed6950c32ac28b394d31227e654a6af6189535572541be2e86c5610b758c53cb198941dad15b2f2584b48678b0a0e6c92a468b095b16153c5d4ada7e29e56ca6af62ce3fcb0ac62f658cad94d31c2b6c286259107f614ada9aab86c8e0b5a2c656d9507f0b3b12ab97b0cf31d4d2543ba488adb2a1fe4fca787faae31c5d51f2b6a695a17362cbd95b0ff5e412aabb0a10a27e55d855848d204d30a531214ac897b19154c2d6a69831874ac60cc3aa6102bd8235a5081535797046d434d4d2565ec2ee4686f94a53589254254a992b6544bc0c668d2f276c49bf30e60c61d7706f9774bc61c11d7741ca7ab61be3ac534f11ce2ac534679a6b38a9856d8355ca7ae6c2831dc51be05a758adb2a19e2ec16c639be16733c559d652b32a88568a68aa18e47c306a6aaee087f8caa3ebd8b391f62435a838ff18747c6255717b65543069ace47d5107585ba7e29a6555734a698ad96719e32a8f8ff5ec59c8fb1210717461d1f2ae655432655d)) (br 108 (br 82 (pk 8 13 0x1c6b68c8aea58cad878aa227619631d3f2ceb082acc727ea982ec619fe25e71841c6790230621c6792e6386391f2ac1b4f107f9675d55370438ca7831d3f58c59ca994f5d41c62c8859feb483c44196e25c6390713f1e225d67156b0b5a14329eba86f8c318e33d791531c1655511832f65d418ebdb4a29e4fc31d7b216d6ac24a812a6793b5842dc5793a21608e6784596e41842d6119e29e55cff25c144438cf31c37c618244ad31c184468812dcf10b70b731cab61431c2ac63a5e09d58d3f13f38c27eb6867ac62c6a89fe30a4fd530873062ce6782dc6b0398d623ccf2342dc2dccf20c00c61d732ac4bda358535) (pk 9 17 0x7cb71a618e558439531565f85f8d32cc18c638bb0df2cc798638b32ac9511f15d4fc31d951531534fc870c70c74bc7f9565689f95b2ce5d4a996108fb563fc5582299e286a98788ab1892c22ac7f9531745cca196d654ad1b135a654a993aae8b08a9b2a2742a655d0b13636b0a1d62ee698a79be2ee2fd2f0614fc0d42ac6d33c59c56cb0a5e3062c6caa7ec58c297714f2f22853f2ce7f85842dd854fcb3aa69a8ae856c616b42fd350ee1a65585d8ab1feca8b195d2ce1762fc1a4ab584cf0598a14fcb395754c952642fc578ab0c318e18ea9831c452a66794204a0350955d2ea714096e08c761429ee08fd6b43ea2e89791f2ce53dad0df18ec28ee16e41c61c83ac62f6ab95111f0bf20e3fc31d1f5b4bd8bbaa250d5d35a17b2eea888f8b35b5856544fc4fcc754c9d15d0e3614b09531e631c34cab056d0742c19e478b395b29e839a63f5ad14314362450d752f22a6a884ecad9a62ae41d51615952548105388f20e37cb192f2dc4bc23cb72bc41cab96113f26a438839fe54c0b53b2fc5585ed793122b659c5dcff0c3a5e53c2dd3f13f5dc4fc4fccb59d612a69a8b3855a760e617e7f8ab1e2a795b2ae54d852644fc559ad26a2ce41cab857a7e4d4ff0cf1676b4a8aa65082e8a896d1a118533a6845d585352b458423e59ca1ac2578ad91f15e2ac5dcb39fe2ae4b8b18c2aa61be5ccc3977584cf0a1ac28397620e29e4bc9f9072ae4ed610a154cbf0af1fe54cc32548d)) (pk 8 14 0xab5d459cbb9dd3125b4ba8ba157614b694f2b625e55c3ad4f23c17ea8821d5718e5ba3e2b647c56d572cd95097ae61a6a795b16612f54429cd595b34d675345741c442ca18a197b7755d16762427eaeaea3bab68ba61406b5cc6755b5744fd6d11f3125b58565456ca78c2acea693213f5b454ca79432ceba8a79891b434ab08b09675d59906182d8bf31c8114d1b4488ab06390218e4d8f2c285f8a18ab31c950119a55842ed85264a51890796142643f4bb2548d)))))) (br 115 (br 154 (pk 8 13 0x2b627c1432b49f1665787599630c58c56c56cb593e25e43cb307f294cf37c156b39790ab2ccd305796b2c675835aee15159c28c5b8b39bebcab65845dcad90e19f5e45dd5d0758eab1b2a0da16b2ba3691e0f228647c9b0ae8b3b0a36891204ad15b2161bc26c8121459c21447cad0c323c6d294cf31c52c21d671855acb180524bb0aad95d0b33cc2b44285784d8812b4790ad2441e4a533c5fc9383c99e1273ac67b6a5745ac2d640abacc9562b60eb0c761c13e678ab67d672f6c2840b122ee156bfabaa98a9834cc769c5456b0d31bead86995616b6d4c4ac615b5acbb989156ae9726286143498e24414622c8715605e5f8cb19e184a5052852912638df274dd) (br 99 (pk 9 19 0x15d0455b4774b307f5dc5b55b30a29e47c1f55b65416b56cb3aba23e59d852c23a81e58553421223eca9d623ea68cf09f0f22141bc6f96633c591272f642c47cbc94324e42d6b085a9a7f8da2ce2f256ceb03d2244b8488ad04707511e4d90b1963688515e1852b6368856b4bab0606d1d41b4df10a2b4cf0658a315a3c87595b0eb14c85654812e416659d7512b5b42acad97716e15633da157412b1141be67acec2989067aa659d752dae28bd8ccb122d656c33c558d2aee56c5bace5ed7901496b34255c8103924424cb90215672cc578ab0ab25c2aeb595a3c80e96b01d56d916142564097b03d36ac2ada0f22e5691533065dcc48bd95b2eed0aba3a8b59c52f63225acbdb0a0851a4488ad972aea9a6284795d0490391b4ad3742ac1bcae8ba912bb8b68c8abaad8b08d49612b6aeb422d608f1be67ace167614baaa655cb08a5833c2d5457734202d614b096d56dc51af08599eba867af258408aaeb422ce2cea996161437c5bab6d6824ceb0ad172ad8479662e8ab8baaa62c69586148915e6855b654b502dd67614b08cc9852ceba89589595b6156d1856542cec2a9a1123425d42244e87f21c5586187d33c810810af6142bcab19e2c869c559020f2678da5a82ac7108f23e4482ac912da2c8a896d114dd015a162ea0298d247a564d8a98fe2a256c26d2b2ce2dc590b509b0fe368b39835d4812e41851b4810812440d6568f22d6096b395b2d21832b6c29691a15d55321c12e1f4790d22dc54ccb2ac1bc2ccdf0f2244cf09719612e2dc590b31961e4812e45d40b4164b96154d314a5) (pk 9 17 0x534cb0632762ac55c9934c3fc56c5390232e5ac59d3b1562cead9631d40749d13b2b6618ee93b0d360cca8a8a9a65834c751be679720222ae264d318733c2655b1565a83fc753740eb6d4750ab3c4c504c9960ff3dc758df1862a2679720cf09c5595b2d43dc5284d8518eb2dc939326e84c8679962dcb494309156c24421ca68ab132b385c96756ceb0a51572b64089d1326f837ca53c430a4c96a62aa61670d32cccb0df15e34cc30df0df2cc5287583f9be4084c8ad9d62b61fcdf33c204c30b595d2f658c2b63f97b10f2b6d390a2ce569026997224e37c7590710b2a64c8a88eb1be5282cd2715b2e4558e333c5445985b9be618bb94f2b652c4c82ad672b62ccb912338cd32d42ce3c5751a1574b6843c75aa605abb97b02d5acc4816867aceba822adae283c81e5852d2574eb00e8f26f83c9561b52041045789f15615aad96b614ae9e215b1e42d63c9025a4ae9723a85a8ba9720b31be2b675b0aa995d2643ac2f2c295d3c45c8995343125a45d4b49be0d6624eb54c2744f8ba9025c86f8c28d22443ac6f8af1225985c8912f64f8c28871564ec813c4a53141126f8eb3752b))) (br 121 (pk 9 17 0x6784992f15329e11e9f92f33cc70811fe24ea98a98b717e9f92b0eb2b61d6ae85e55b16b49d2b16d0eb49c5ba7e639be0b695b53c93a561fa12642c958bcab652cc70b72fc31c5b9969f9c61fe0993fcbb14b0df19ea7867a0e2965742ba5b9c69f8a7867aa69388392a9586f86f8b595b2ee8f9570810b72745aa7eb082dccf2ae16e9faa65982cc478812dc538499061fe4bcab14b05786d5b4b49754fc1b4baaa62b65acba83f54f5a5ad0cf15b41cab8ad96d4fd5d28422c3fc4095e28c5ac7f867975204a112e25e3fcab254c73642ac8f9571fe0eb2043ac67ad624eab8ff31c156408418b31762dccf0bf55c2dca1a9e15750cff54c0af205272160eab685a8ab93e718d395d0755840babc96142c1d56d31c17e40aa63fc166408409062d45f8952dd3f16b2965dc38c7f87f96e9f8a885596ea7838c810ab53c1d45baa693a5630a35a5986c92a3fc2967fa5630a52c49c478a12863649554c8d3344fc37c2cc9f0cf1d6a795727ea9832c8105095e24e4bcb533c2d4b71563320f2ae856d3f09f54c0f2334755744bc9fa9a409be0ea284559b26398a1fe27e4589793f32c618cf06d08f1429f97623e1429f95b06925c12e5d99e15b53c979864a82dc9385ba7e4bc4bcab584a996612e17b4bd5b12f0da1424a99e12e2da2b6bc9429f98e04fae619e1664089d31cdf11f25e27ea982853f31cd9315350ab0a99662443346192a6c8890b712b30ca10ab23e55c7f8679571fea985b97915d54c7fa7e15619ea986c9fe9593224e53ca896105999e15e6189f854d3f13a4596e6c81664c8599426788f92f30c5f9be27e47c839761962fceb4d4dd) (br 133 (br 154 (pk 8 13 0x2c29f98e0c715149ccf3ac31e4fc31d1f56c31c2f65ba7eb096b0458c70c75853f0cf49d6334c31c69c31d6133c3ac18eb099eb5831d730bf19eb0aa616631c2dc2ac618b731d5b0cf1d6a1a3e11631cb6862cbd98e17931d6d56c33c62d5b54433c758558cf31d614bc3165b8cf05b98ebc8638cf58c31c264b717b2fe1a6598c733d610b302e96e638cf5b41c6b696116133d5d4fc14abf8cf18e19e16e196638cbac20cf31d6d58caea7e50c18eb6a960c7585533fcd912f063ab627eb19a618531ca585b4c758cae953364c5) (pk 9 17 0x38c31c7585c84c86f3fc02cc734c164294c738c23e5bad2ab8d38528ff33c2d4668a51321fe1727199e4aac6021c9509711a102638bca765b972698234639a63accf04793234c718bf16631c12ed393b2dc5ecbf8c9b0e2fe61cb318e679b21852dc29c2b46c96e9d8d68750d913e2cc8d33ccd5842d2584c28409852dcc705f9d6668788b31a762c2445c8c75e44ec4eccd1b230a56ac2172b49a60b5146638bf0b51851722b45a98e5b9c616e5a463c3accd0b31726cac216e16a314d331c16ebc9c667ab608736456cb7052ac656ccf15b27c334b1867ab6c7863863ccf1d52956360c62c71b2ab683c5570d341c27455a4e15649ccf0b09a67f8b087899a2d4584d91613ac7f86c99e9f82ac8113f09f96e2acb518a69841c9f8ea10249dad06995a1a64e89f942ca83a9071fe6188f9566c8408c78b9ad6938378628b52dc585a14fc50cff33cc703647527653467a7e3fce357432c638638c3966678294c70a316e7185b8c733d5b0ab19a32c254e308f18e32e2fcb333c2dc658b599eb9a4e0c74fd570cf1c67faa619e1692941a6638eb8cd38ccf58c18eb98e354c172698144b738c18a3a83c451294c71a71a114a7199e2d2a6834c9d0b538c2fe7199eae86381bc6396e7186c85b9c667ab69f8144ad869d5118356ca531c618c785cac60bc972b195b4fcd30b9069ac66399e8382546585598eb196b0c754c2546386395d4fccf0af27e334e33fd2b)) (br 127 (br 154 (pk 9 17 0x10f33c54ca1ac22ceae867ac60562b46389f867af631d6117b27eae8488ab19e2ce4fcbbaf631d6334c1be678309a6718ce8d382bc9533c1764a93213233cd3067aa252cab61464c265232ee34e9f85c82ed4f254638ceaee67af205392a5d85d96e2ce658a5095176bb8528cb16e9f8318ab31c32c5c828cab02bace5d8c3af64a85b98e678ca833adeb122f6ca95333cbbaa2b182648b09559c5ed4329e12322d850952f6a98bd96705c92abca7e176bb84398e18753c59cbbac650c6395629e2ceb19432a60d634c4b8bf5ec6399eb0854d6123e0cf5ed4317718933d671674fd5d0cb34e2c6ca8bd967296c285e4c75dc32c6acb718e9f852c410ad31ccf5b4d914b08716e658c315d09b296578a597e2966192a055966678bf0a5166659ee12b296618bc8aea562cccf0d932cdf0cb1632cc2cc5ec8b1965b84893e3966184587b93e2ccab099296132bd8bd966679a62c2256b194b13f2a652c8715125e256a79430b70fe2fe5dd9758c32d4b2ac2b450891161294cf31cdd) (pk 9 16 0x3782048b2dc678ab0b58ab17b33d4323e4ec12a3aaae5c848c8123e4ecab96a0ab3344ec558992b4f104d99e2d6ab86995730e9d9be13b18955c625432da4c9ba1672ae5dd4318b54478816e4c9be1422fe5dd432a27b9baa986f8659ba36432da50614ca9326c8dd0ce8dd5843656716667af617b0b962d6119b2f65dc5357559c23c2ec5c8d696a4c8bb8cd1612d46e96ebc8bd8bd99e2f6276cd867aeeb38bb8cf2c6bc9661975ec5a58b0bb1964ec508659ba1964ecad13b2d5670cb16a2ed4f0579023740fe38c812d57927cd30d3196584ae8bd95d12f58cb35b53f0ad16a2d629ab394b30c5b8a899a06d2344d84d96e2ee52ca996318529658d6d2041564d8558408ab26c775772dd5d0ae9676146549da0ea88a997b107544953646245dd632962c6bd8bbaba18552caeada32a2f6ce8b3aba6155114b16720ea892a2ce2feb196b1632bab68b716b26c2cea88cd9855b54b37ccf0cd2ba19eb1867a9612e19aa686f99ea88544b195d1566c96e71837ccf19a2d2574d91772a64fca59360cd5757b1852bab68448911b22841e2365852da52aa26ea5614a15d16e5c8b6951286668ea0b54fc8704099a1e24d82495d16329666aa2a685449b0ad1fc41cc312b35a16d1d4165ad65415a41b0a0c627447cad574b71432a214220c4b96e4389595d14f15152d85075286b49566c8bc98511f136bd8bca8630aa883f9855b4ae8508bcaf630a285515346144a89b05b8b216e4a90e2a258c1fd4b28616d5452b2ac5454d294dd14304d942518a195a0fa2b4528569565b8568bc96d284488568b710a2d44894a6e82ecb713616e2a64dad609519a2d55152c076a5a866f99e107050946678ae94b2ac2ac2aca12dc2accb364286ca84093e2ac6184fcd933cad06597b0ad204b591620e6184d94b33cb90ab14b33cb534cc7)) (br 103 (br 99 (pk 8 15 0x1b2528a8963306758ab1c5332ad8ad84b9d61d65596e0c3aa2da8ad9852eacc893ac2b585e56306b1d6b087e8c51a75b55b4fc6846b4478da1221465085596712e2842844b9be33a7e83591e4092a11e25c36a24912284ad05b8ad2ac5b426c8125c508c2aa60d6b094a0a191f2b48916d1b52da6c9422441126c891294dd00749f1426f83c91e10e27c1fc52c8128458c9594b25c52d070a112e478da09b37c4092a0ea5b8a191f0df43c6c86c9a606a244699025689783f95b34c15b2d6209a64090a09710a23e5688f1b48394a5c82148108f199214528f22e45b4ae8a50cc8f2294a104d8da5c8878a10a5af22ce5ad8514b5b45ad5d1e48137c0fe56c9117211e18510485204d331535) (pk 9 18 0xb92ce49c6e8c19a11632ce5fddd1a56b5610fd16116b59d271612b65fcb3a1ea98254d30d09023accd04a9326e82a8fd09daf63f49536458c235611b217b584b313e5c85ed9d32e18ab9aa69f86e94b0ab1632964a9992ba2f669d5b2e443d534ac56cb095d15e186b3897052d6754c7f0b3aa62a6a18c3ad687850c59d531531fc59d5b1564f9d62b615d2ce28659d6b43c0ea308c3177264624e8acebd92a16772cb196669895843c294bb11e4aaf217958c37d676246d4ca8a195b2e6ae82cd5b2e618926567615531932c62ee63d4f0814fc58ca7977172bd8bd8c998534a5ed795ac2ec51aa613f2a6bd96b23c29e3b95314f5ed4317313228c1465ccab18534d6b0d35ec0da528235c9264bb59c2ac1bc4c88111e2ac2ad6725434c558752b42bcb90ab294b3584d90eb16b21e3ac2ccd32e40f25983093e2ce574eb54cc516b14f5e4ae8d3176294544fd06f8ea2964fc254529ee14a6f8bb6140a3264f75755303685595e13e4889709134c184599be4c823c558b388f156599321324883083092a529b2b09ba9a84c8df1793641bead8dd66401d11e2e57b16b1a55ed670af146599b20b33742d64a8b32e4df10f2ce75ac22b616d2d416e399ba12725423cb38b34d4d91673ad614fd2f0254b53f475852c8134c204cd12b1fa32d0f24e2b697843c5aca99be09737ceb0ad34cb94d4e3)) (pk 5 8 0x5baa60ab585353dc838dd13525e71859d612964acd3))))))))

set_option maxHeartbeats 0 in
private def part9 : ClosedState 140 279 (0x11040020104000000000000000000000000000000, 0x103c0400000000000000000000000000000000) :=
  br 112 part7 part8

set_option maxHeartbeats 0 in
private def part10 : ClosedState 140 279 (0x401040020104010000000000000000000000000000, 0x100103c0400000000000000000000000000000000) :=
  br 104 (pk 9 18 0xd311f18a7293f2ce1ee37d5d0d30d31eec298d52437caeaa217e314858629862ea97b821ce16e39d67052b3aab93f0bb081a7e55c37caba5ec58818529be394c516959c6505b8bf2ea5190302c91a18a2fc6d06d1573147937c654618b73f42fce5205530978519ce728a7a06152699561e60b22043c90a08518a4f90b0b39567382de559ce658a79e61663746b58118f5d52f055a6a1562cc4b9ce19e9796e4884d45f16959c25e6e8b312e5b9510c592e47cb38ca0e716e2f90a1865ac37c9f94f23e498da548e88d4b5a52412e12255902c28428a9292ca854ce28e2b46655a908114f2ce52ca9705750a95a4a531c54c959b1049037deb56c36d2f15627e55c9789f92f59c18e97ab6c58978b30c759db56c415653897b3a2dead8bf9663162b652c4bd8b0c76d5b159da913f0c74bcab82acda897b16d88db2d6b38db8db53dc16140f64b86583796b37c6d91a0c210a7b84298e5287b8bb96712e39cdf1b58d06f9461ce4c8638cf1ce4286f8daae82e86f8da06d394990c71ee34c738b792e428698f712f23e7e91ac086f97f2e616e11a6f8559ceb394f0ab47d6916714632c5b8b38e7167294df1ee34d752e42dc6cccaaa2206ba8b796b60431e36d6f2ae5ac40d6947c5a42d6e09695d464c5acb7604605511f4296738db2ba5ac1b6d4aea5a5670ae9672d6d885744970436cb58b760431c40dc13025a57531537) (br 174 (br 98 (pk 7 13 0x67cab1692aeb782cca32ae5a55326e7b8a9a0626e26e50855c6f26e4085097217743c5fd572d211611e6dade26a36cb926e3c9be29e0733dcab8ab9ce285531572041465a4f71ce558134f72e468537394134156408518ab9e6508da1022e45085099e1422f8972142844b8cf10b28c5b92237e1662ad5331242c2dce722c102369be12e1222294e2d210ae48738f268463cd0aea1a15d5891f4c7) (pk 9 19 0x878879221e4524024c58c5afe5cc3cb820f226e1e5c167432c638a496e5ac9198f32a382cead23161236b54918b32e545cd33ac485bdad1694fc34c619ee1376b4ad9be29253cad98e19631c796842f6da8adb2a15627e42ca9b665ac91b8229e32eb3b1235e5ccadb42ba8fa1a63743746d96e27e39c6745594943ccb08f2fc1962b6ba8fa29c1f4ba9ba6390a12e39c4d85196626a1763791e36c28c23cc721e5f8738ab0c48fa8799603531cc309b14658c20cbb18612e39ccb08f26e5f9be368156879962fc744c48da2f665432cbab123e8878ad8792ea3e8e568410a6983ea1e40cdd2640df5bd5b07b99e2ec5b8df4dc3fc2dd3f26ec58c593717726e3746d8df2ec1fc5dc55a921b69b97e0b79ee39cbba9e5242f672a6e6784dcdf1a62ae4dce530c8f0c321e37c9b8ff18f39c4dd770dab3ab48cd8c31ce137204c5aeec28d18549c60e773d6f26e375891973826257559c30c382674ba8c222c704ce8c4922409a613730cdf1760ab4d5031a13ca3822dec49a12b6ba9523e809ce71ee1be3dc811c927e4ac5dc6e8e759c4ad7f3fc37cadaa61ee5596656827e678ab9c64dcd315340c052d09892ea2ea5484fcf31e46e8db9a915367453d691a95d4c48ab93f42c85047a6a2d2624bb9371832569f9e61b6684b5aae3698e1a12ea2a4c70c71674ac54cb5aae1862ed371b42aea995a6f810aa999e4dc639ca5086389d96737c31c6f9b61862a24ecb39be1be6d8c720430c738698e76a453c6db124c8658549a639c11e698b38cb17e739ca1527b8cf1b60cf1ce4b98e428674c59673943ea22c0e84932a2aed4989394990db2ea3dc3dc22c8f0df156b39ca408e0975175204a90e507b204678db214ad1350c32a42ccc796b15b36c9a9be1862ccf709a8adad673839d673fcc71b4b9)) (br 181 (pk 9 17 0xcf3f419e95862a9231a6c53537c4dc30c59cad5245bc59a6a698ba8b31ba186368b38c6a6a2ea369420da5c8b39751b1614c531c0a133d950bf18a17e678c7614e505ba1e19e7b86792b0b352433d3534c33c7b9ca26a2dec28f32ea153634b39350f4df16f2ae5dc1e6296ba9523422ceba949294294c51f414c634c08ff54c859161ca3145c849952294df0d89814d45c8368b31265498663b6609b953394315495a459c28c63a92ba8a786d5531c634c7fa560a66d85187398e36ccd8d359c2cedab5a36a34c36a34ace14b31d734d58d1350089373142ccad37c21436d67166698e5058cabb6a628a531d8572426a4ac2cc2ccbf2445cc619527b84aca307b98654a1e0f354c524e7053b8214b634c0a6a508738bf9732aa52cc0a6a302a4853b0a6281fe3e8d624ca90a130cc702052b18ec2839cb91329a94903d88d1acb98c32a4d30fd18e5443f46395160458c2fcfd18ec2833cd308b3dc284c75a4e52ac316a89491a163462c38cc5aae2ae62d931a15bd8510f342ba8c286f90f54c7198b6055b18d2961ee31a604c753c53c614c0aa687861a3e4ed03) (br 97 (pk 9 17 0x1b6172518b385b822d3b59c4b9b61731ceb39694ac5dc285671675bd350811322ae56a921b69b9be1be52443c678459be9a855d3b1fa6d97608115a9a9ee25e0f72ec59c569bea993740c11436c9b95a28433c9a972698b496f0ca1b69b8ab15326e2ac9907b956408a795729617e1fc698b39464084796754c092519562a29b9812d25685cda314f7042ceb997b26ed886daa215123e7257318359c53d6f624554408599325445ec6507b2b59502e8661ce568ad96f1e58116729e1be6556f23e1376c5830959831b4ad5a4b9394704c49673421552a26840b4c5b023e87e8ca9a8858ad97b2163cd83167194958d096955c5bcd89814d46d0b390219460c95873b1e36c605351b4b931c604b495726e1ee4dd8b16947c625670cb2922ae43c7b8aa8a1195530f31429b8ab0b30d336cb92342cca48a4ace36629254c95808b1ec485256f2f6d090232a2e6d085bd55605350c71c61c63d87192e18e5996e2de43c43d2f23e918fa2a223e5249bade0e76055b08f9b6525570df0b97046b58930ab38a496701124c6d92312b735691c113547c36cc498559d4f1b41a6b79572ce1c6b4835872a3e59c9b8b497238c412b418e4dd490c759c39d532461ee40c3cc5198e60c6d10313734cad5d4a9) (br 111 (br 99 (pk 8 13 0xad92b1814d4604958f20692ecad840a563622dec0a6a368978b49811b4e50a71662dc20472836a6a5098a0813944d459cff1b606f12b3fc9a93e508d88a9967256c49752046d2e42e63e97530a284142a98a3072408bb9732c61cea595b2d25c8bb840b0a5a5b10d4b125a4a48d8881614fd0b916928414e4b8bf204e50272b65dc5d436c6598b5cd2f14b39c3942a6b9a6a40c9f9851855d440d6916c54cb48e74ac7929427c684a89891675d4810b32dc43c1aca10a359c4783e96711e1ac871492ce5dcbf83cb0a62436ca595b04559d752045a4b186dace2a6ad9263685f88f0da12e3e85f90223e59c598b38fa54479294a9) (pk 9 16 0xa321e55c36c8d10f16e30a6257710f59c55d632ea408e88e8ae66242fc524c53123288f0468830c291a3c98a2dc58cba95b2fc812942ce55cbb16e0793029a8b49ca628438b716929cab97e5083988d08f2fc508508b3963296678b71962c652cbf2ea4095a27e55c2aeb1852ae65a4ba83297556cbf16729625e5f8e732ca913b1ce1ce2a6ad98b0f352c53d3b13b2a6674ad8655574bcdb2fc0f45249a96716754d2f1ce0408ae2cc53a5e52829d2f10e36c3995a6586d86d9421b65683294a5d82cc6d869902568a133c4fc18459a920e62041843c8a1634c0a6a102728a992f15b53ce69b662ade14b59c27d6f2d20a52fcb3a5e31a5bcb48b99572ce97a7e13e678204c505494a5f85999ea9859d732d2958c792b02cdd72955339c4fc958a92dc0dab393f2de2eeab8548e55a44fc538b706d59c6ac8f95b2ce0aeb7aae979b60e758c7356f35218aa8825c5098a36c53d771552ce2857318335a34c6dadec6836c5d0ca23e56b2a2a658c36c5cd2f1ceb7b029a9722964ac7287399e34c394a597e2ec176298c516f16755d2f36d371772ae59c1b4aba6e2ce106ab8aba6e5d859853d772d26d86dac62920d29f93762c5bcb4a761caa59a613629e26ea996336c53c4dc878a359cb1a560d359d3b0e552ccf16f1c1073882c498559c6ccbb99d136b497509912b13f2644d84d8f22565491a5c895895a1e3127394b29421e468a48b3a564d4e729634cad32cff)) (pk 9 19 0x17e1ca3f4bb0409fa30a4ac7e8f26381162ac9590a638d30db3f46043f56f2f65dc2ec0b69798e316bb836c8554d732569a84085d91a17e329ca508638db2562562cc6d8188a531d8508b0cf31c3f4a54d436c4089904992e42823cc7294329ca5c8658c71a61022ec5b8cb18e2e55511e2aa17e3c975284284aa8ca2de40c40cd309f1fe638fa17221e284bf0e71fe658d3234a9013e3490b4fcab93734c48cf713740c146678cb0d304933c8f39436c818b1a6a12f55ce547cad0bd9573fc3cc5bc9a9ee6e8b78db07295a15a2aca93fc2ce9a8bda921752a4e30e74dc6d96e698b384f89b9b6698819ee2d2284b391f394204b704f9564dc15a729fe5d99e12f2b67e89a9ee26a56cd30db2764bc3dcab2b67297e0bb3fc0f56f1672ac2a4fd0ab1351527f8e734c54d030ab0e72cea99ca6587e84aca91fa4bccb1ce33c7b86053534c6d8bd8ab1ee39c2ac739a632c4dcab93f1a66d9ca5c84282de6c58d1632f65bc125b51ad5545bdcd62439a5ed895d4852042146d45cc5bcdb704d0b1a3420491f5c1605350b79737042f666db516f735892d21672ad751cd6046d1813121fa328379811b4e51531fe146558e704b15656c970c09891f4dd12b2ce1814d47f8e0855aea624811f46d2a46b4ca8c4855ade5fc54c54ae6c69690910f20fa548e75d432c654b4b4231a32ab79b608a1ce54aeaaa82042d61420623c7d0b999b2f6c68d6b12b3a925284bc7f8e721425e5399e1961166d9752943f45184591e21e25c73ace11e8f8da5c98e20626a40cf7093175172528379b616f3cc0cd752040e7336b7b82173705b53029a8378429561225181694e12e5c83c94ac2814881004b6648819ec69891f485524c71371022e45bc638b9604b490096f624e53154f)))))

set_option maxHeartbeats 0 in
private def part11 : ClosedState 140 279 (0x401040020104000000000000000000000000000000, 0x100103c0400010000000000000000000000000000) :=
  br 76 (br 127 (pk 9 20 0xae92b16e06159c25d5d2c69a9be18618603a59aba1860d242cc490a4a8044bdace5bc4fd5d1672b4605634d4d305b9be2ae35abd9892ba2ae5eca79672b4db13f0db166ae8b934cf11522de5ec1ceab96b42c5ed350ae8971674dd7b09726eab9762de1ce2dea5aae2ce55ca90419370ad574a4aae2ae5ad4b42c156b794b4d45545e56709795e73857a6e19d2cebca962aa2cc975ecc30c9ace58c5ac6195d28c2165dd913526540758502ab66bc82a92aab8ce8578971676accbb2260452d795ec58d350a329e4eca5859c5d0a5acece8b392aab859db12c6bdb1212e62412aab93712e5d8ab1572ccb594215e30c4d8bd91e33a25455966548ca9a116b32ec28a484aacec4865d676442cc509670ceb2224af62c623eb78d593b1895ed671fcad34c0feb79672d629e29eb185bca5af2b396b28425c5bc5bd671fcad16314669848ca5937284142569a625d7b33ce5051a922762ee6255704517925455d5d4fc10e5190f1a955cee828c956254916f0a5986b39631b719159d5d4d4d30a121e31243c4b95221e5b8a490f34c27659d0f4d4df0b39a6678508ab16f14b55cc3091986284559361ce25c559523da12e618df4d4e53044acb5830ce55e42de72aaa2ae0a327d3f0bf19e30cdb04a81a58955cb30bdace4dc5e4c884ab12ab986729a62ae54c878165790cb5753f0c14acb707f03fb126f8aea1e5ec5ac1fc879be608bb8ab9ca36c53cbc89f4fcd30b31b65f9522963620f753c61b2643c43c6086f986cf8624304e55e57b59c21ec485f8cb3124bcbb8c35e45e436c55a9ec0ade21e21ebd87ba762ceb78c197f2de2ce8797b53c5bd3f2a6316674d49795dd5d07b1ca37d634d4dd) (br 115 (pk 8 13 0x6285eceb1be34cdb05195734c8580e84baae6283492f5ece50699b1302bd9a22ba424394ae9721572e42c6918abb1eae8db1575258916b0db5745e4c4a92858a48db0bca9653c979ca3f221ec09892e57b5bc2a45ad2b1572de18aae9a210b5ace516f36c36d670729a24bc25e72aae1b633a59ce51b484af69b8c19772c655c4acaeafe59c5256f16f52c3442ae5b96610e48c5bcae96b55cc516b59d9719f16b55c848689d68585995706d24655ceb14915236d090ae95287af6a9859c6f9b61b62c8c48d357423cb38b319d15b2cc62567574ad12b30442c25ebd9962ae618c100117b1545bc6db1215e11e59c7f2b4d339415e6742acad966c89852ea08d5ec34d852eab3825e4d8a79a62ae3f82dd2f2357b15d16b30a5756f42d79344f1) (pk 9 17 0x256789ba8385c8f12a61532ce51ade2a63c5570b91e2689ee14b47c8788faae1ee41c312ab9ca05668ade3c4d30c092a11a688bd8ad27c4fc618d148c37c9f8b38df3452f0a30b73ac5d86057337c55465c629555cc1d6375732feaea7e2ba5acf717b2d65750f05ccdf67cc490f18958d670c50a74fc3750f17521eb3a461be29ccb9674bd530c79af102655b90ab1ba20e35ea795b574aab4239230cbb861887aeef09a15e459ca586e8e51a61cabda9ec48a98a98cb2d62ad4f1974fc87b0213e2ba9f8a99ba2f22f6ae96b39426c5e4fd11a2f2629a2918879091351492cec19be17b4d4e54bd6f16f1ca9b99e19e2ee9f91f10748c625570139be9d8678c51ca9789785ecc539455cbd9a618a7e90233e0ca29d2f15b47c41c97ade558b18df0c09632b675a9e1be53cb5a3e155177574c09634d458cd34fc33c34c729092ee9faf62f634ec4aae2ce56cab88495e26a6f85eda73952f0c4aae25ebdade5c87583acb737c2ee7584896e16ebd8bb9fa9f86f8a74bc11a6f92f2deb387282de97b126ccdf55d530919a2574bc8bf18937c15a5b82c9722f659cba8b39575e45e56f34472a5e788ba9672f614e47cb397b55c6556f4dcdb17f2c61b6978b1a3e0db1a6395554fcb58394db23e2121a63164bcdb5e53f55c2c65c85ca3e55865cae9a636c9791f15d0d12964fcd30d31726da0e1a22ba0c527cdb47c1a22e4db41d575bc3445245ec1f4d1574b70cf1a2b585acd13ac5bc2e65bcbd99e19ed0aba12b2f667ad67288f96f0bd9caae8ab8eb5acdb4dc15d2d67285b89f9766da6e55d5313f15d2c65bc9f875a5e4dcd10d33945e42dc568e50b714e68a5e13f1a25b92f4dcdb3c50b))) (br 64 (br 104 (pk 9 15 0x1fab787e9ee1ee2f2b78b7a3e698bd9730c726e54c55ace58cba9792de15627c2ad2f1862e42c6978ae9ee1d652455acea98c298d0c55e56f4d43f41227baa65bd2333c58cab891ade19616e638b7a92978314c34dc18e5ba7e2f22de5e4ab196196619ca2ba1e2bc89fa0e26a2c663a3e17547d370b726e2de8398626e2ba8f95669822d2f0c713722c55c9baa2838978ba94b41cab3ac4fc31cc523e5e454c2ad373accf42c2dc15e78ab608d16e78af22f2b78558df3145ec615672de5e5510ab2b60c3156d5855ab6c89951955bcfd16f1e23348185bd2f0b33f4df0b70c51726f9a69d82e5d12a62a6678ad96f0af1d6bca5e1a68391f48c5e4b7823aae2b615eab8759725bd2f23e27e5bd070c54dd0b36c2c697907062a9e4bc30d5715715b2a297b1663825e53d3518a25ea898e12e2922ac30ca341c6399a0c518e9a8aeaa26f88f8629be31cfd5bc156628545b74bc31c5b94f4fc2fc9792b292abaa62ea1862ea5b8ab1f44fc758df1fa8f8b78b79754bc31c31ccd2acc54dcf3) (br 121 (pk 8 15 0x29e27e9798e18e2fc3fcc355c5bcba96b4dc55822d570b72bc2dcc70b718e16e45af626e25e47c9b916a89b61462de27d571490b354c2a4db6246382553718e166a98bf2dc30a56d5316b4ac4dd5d544df0b711f29e5589794f54c2fcba96b4dceb0978ae95b54c6798e1527e8978cf12f23ec5829ca11564fcab92f54c1b62ad5d2d69b9d62b665c9793f2ee1a165cc48c4aee58c5256b55c07243865c6d2963f4a71891895246255d55d6f16f09f14e2a4959491974fc5dccba9e1b6978b7ab6a989f92f33cc71a10e494e6252b27e366c294913f292bb89fade5d45256b1b30cf5bcb59775753737cc5) (br 127 (pk 9 14 0x2d6578f70a116e25612b59cae952c48a98879634ac1d55d54432c6dc838af2ba9586195508d59c5e4839cd5dd4b0cb58d3537c2ae47ca797e20c4dc20c9b9520fe4dd5137cdb0cf1b61562ae6daba14f4d4638839560f66d91619e2166d8c226a36cdf14b1b631cc334c2bc6f8831562165ec37c7f08b2acd30a7af615a6997e29e5acbc8b91070ab5e45194a1b612e26ca537c53cb387ba3e5698e33a31ca78b59be14e37ca513715d2f65ac8f16b2842ac468bd8c734d670c747cad33c1a43c8bf136112478478b3a6a6f86393706d1d4a8855ace13625c28c55c9752c25c2547f34c8f1510972de52cd337cb90b787a5ac29c6b11a59c28c4d9be5485ad8b0bbaae53c9b94b2d68f8548638c1af65aca59a61a655ace569867285b8ab853c9f296638a496618e9f9a626e11631d0b0b318e2acd336c4dc2ceab91e17926cc717e2d6306b38b398e2fcad16b1be54428c6faf21a65f942729e205baae13e4dc918b5977186aba920cb2165dc67aba0cb27d4f4fcd30aba162a4544ab19e2a242cc338c25c5ecbf18e0f61fc6395627e54c6399e18e4dc4b8bf14b13e2bc5591e26e52c8f8a911f42cad30ce50af18e2ac47c639370479a625d570ab22d5d06f5ac11669a9e09734c3f8c730cdb0cb1b613e9d8bca96142cb8b1830c6f07f36c1b6c4aeeab93f1574ec7554b34c4fca98c72d64ec31d2b2dc54cb196f29627654c9594b28c4acc716755d5137ccd) (br 109 (pk 9 17 0x1510cb2a447cad0a898e5c86686692e2f63345b8fd2bc5bc59d510832e659d7b2b625cc7153137362b3a06618ba96f16755c346d58c59735d4bb8d597358c635671852926556f62431c2b6ab9672ee58cb798a7e86c5671855bd5137c3146ad73193356b38c9aee56c47cbb8c4aceab8b9ac6041aa658cc53f414e638d5aae1e2b395b5ed4f17b0c494e54829d7b5445b85bd5137c2f6ab9d60e355c55d6f19b5442bcb78c35eccd0ab9be3ac2f65385399e638ab08b19a14e366ab9beb798abc8b38b3aa630ab78b98b3af2312b795b5ec2deab856c6798e33657af6668fd42425c5e45eccd0bcaf6728f11fa9f89795315d2ce5bcb9b122ee5acb996f54412e629fa6f859d531e281859c56ade15a2e4b7a7e0ad59ccf34d3b0b91c654c34ca997e0abb12335090bd95e618c48f11fa53a5e11a14e9799e1a656c30d570cd18a18955cd35bd1f05ec7eade6986698955d0748c23ead831c66a5e47d5704f0d34dd6f075a5e19a2de83aae47c9587a4c18c1916ab878aee5bd3f5e42f65bd3716f47d6b0c1aae18b5e4b78a4aee9f89f96f16f186728a905095a668c54dc2ae5acbba6e15e31d6f47d5d0b196f2b69791f15530a9f8638aba7e47ccd4250b) (pk 9 13 0x9719a26a7b866a5e0628fd55cf739412ab78a49ee1728789a95747cd305398e2ac322a7aa625647cc313f16b23c362c495d59c8f95a13e29e718d08a7b12b786454f2cea994229e2ee5eca5b1212b37c9f15d2d630c5e4c49ca2761fcad9beb785f96b0ab574312a79ca0fe18e418c69422ee59cb595d43cdf54cc51091a62566f8a789f31c37d6f07b0af18e4f9c61c634cc308310f2ce7585389510f20c4248d19128431d8937d532e427e4d4a79d627e1d656d3537c54c9b8ad98e0df31ceb3141d66393f3342945eca10bd8c729d4f1532de4ec314cb37c5bc63863af6619ca978758c310726a4fd6f12b54c4ac4bccd38c38ca98c33952333c5bca58a4aae1560cf5ad2b1770cf15662aba9b863a3e18e16eaea7e0abaf29f92f056a7e4bccd38c2dc31d3727e25e4fc669c6294f109b9a620e2c69f9532e44dc5accf31417e9b8cf13f5e4b599a758b78ab8a70a15ac6594a11f26e26e53aba678306ab8a58a58b934cc747c5bcaba5e2ee342b78ab96f2f6b58bd8cd1523155d4dcc33950b))))) (br 82 (br 104 (pk 8 15 0x53cb38b3ade2164d5731672e64d5a916f0cf1e603f69ce731c3aabd8db0e727e859e2bc8a98ab0f331c37cf16543cc05279b2e2ae4fd0b0738db3c433c798cf9ce63af62ce2ce6f8f71561821ba39c9131d356441e26d89b97b3cc23e6395305f5bd0b0a78d654cb79ceba831cf30b30252dc638f35ec0af36c619e239423e5bce70428b75e4f131c6443c4a98d623eb99d685832875956182394b90bd94b2a658cb79ce2de7998e9a8a23a24fc3a214ace05a1cea793f1ac37c322cf9ce3dc650e51d6558ad94f14f1ac8f832aa21972f6b39515bc2ac084e733c744f30cf8d647d0b31c5bc635674dc31c9b92e10b4dc394ab0e5152639860392dc6281099d54416e73a4636c39d0b3c5b9) (br 92 (pk 9 21 0x1ad11a1e97044acc3212858d68b22161be6d86d91ac28234db2542d2f49ca12b395510ff02b98e738659ca2ce5bcb18658b339cdf0b720e0f216c5cceb1d11fcdf0df15a5d87398e29e37ce536d350c33f43dc26a538c342c7f8a7860a1610b2a24d428d6f17b5a4ff0971fe638f730ce50e33ac05487f544e526a6182dc54836aa24d4c331ce70c331412b615511d14d43145e4b392b2a6a8856dd12d658c52d6f4d4e737c1be1885b8fd18a21612e7e8c51b4c70df2cc3f4590df1fa4a99e348638639ce18e6d8f49ca35a4d4724eab0a1ca2a59d0c298d33e1523fd4b59c035550cf5cc19e068149fe36d630e75a5e937c32658cb9a6a1c10346bdad61418e068f11ca2a55513530ac8a9e18614e37cdb19e2ae19e538ab986958738549b69b8b796347c39423d532560db5bcb9a6a23ec898553c39254cbd9ca0ba9a8a95559503acc994b2f6738cf839cc71e23954b3261cebd9fe1be6d83dcc31b691ace0f72f6b3a76326978c997b17b3fd4f06397b53c97aaa1861ce958e09851e2214549b621630c6d863dbd33ac88858c31b64a9caab85ece714f13b37c7ea6a2160c662cbd90b17b39cc739439c3366fa5e6dadebc87f8629ce0c722c614df1e20b2429b62ce2765cc8f96326c7e861a1672b622ce0b739cc706f8c72163681446d614db031c6d36c950df03118e6d9520c739c31cdb31619f59d5314f1be18229e639ce1426dade0db37c738c2a9eb1853c31167296e898b5553542589) (br 120 (pk 8 12 0x18e738df0e224438c6f8622165446d0391be1b637d750c761430c6fb12a485e54925648c1c69585e4c7524e712b2a26f9822f637c37ce71b61231a42de348b7912c49860c28d20a32258930c8d0ff1671953fcc31b6322b5860af2a88568b1ae630a5cd6b2f22ec5ccb585393f5e4c10a4aae16b23caaa6e2de5ccaaa5e61a1672826ca88c317e7f88487936c2f2c48b5aa2729ba14f22c1b4b316f2d6614bc98e069186c28a9aea5e4c4a921851b45d54937cc5) (br 114 (pk 7 12 0x54aaa3da2a59130a5a5b90bc8f218654b4211630c6f863860a1633c33cdf2841fe6f8c32a5890c72ee5ac85871af65440a4858e716729e55828cc717e26a618df3fc17e7f92315727e8586387f216739821ce17e7f87f98654af22ee5e4b988fad626c5e50b1730c75ac2ae31d6b2f28597b1e47e8458df17b146618fd2a59112f16f16f2acff0c348c5bc3f87139c2debca1610a1d43486f8c3254a9625d1) (pk 9 16 0x2f22d65e45b989032b526244fd793f42f27f989544950fd04d8f2d0891b12c2844830667862c30d4b31cff5e430d851e41ce6383fc6256f5e4c898553c1956b2453506385a29e4244d57962431c971890e754c53c5d8c2176459b62f25ac23c9f8099372ecdf3cc09731d4f0c75ac2cc4d8149966f9fe5488589fa6e29e5ac4ac9a9868785093f25e2d22fc2853713f4bd0b31c8185e53f1967588595102c96e2f285a5615e53c5ad0f10f32c3ac9f057a9e06b1f456ad633a5545ed794242b44798663a6a2f65dcc49952d6614342b7af21c65b832a16a485f8459961f422c5d50962431c8492e0cb38cc32a4e71890a131c54c10e419c617e6395230aa883284389716e718b786d29263a6a1511f447832aaa0ca2ee52d352844fca492b25cff16f04f8fe58cff08f31c5bc6387f5442a623c4989732c5f95217e5b9ce6f84a8849dd26ad084d4a10c726e4f89b92a16e81850a12c484795529e6b4b385e4c74ac9f90309f2ce5bc558979c63fc15a3c98e9a85adc1352072ca9750e35e42566fb124aba267982004812ade0253056b7941f4738b59b63c8348c68c2c88b58df04539c6d81c8c26a57531216f39c4acab5e5d10693521b639da13a21ce1be6a5d15d436cc58deadebc85e448aeac4a920a98bc98e7383e99e032b22a98c49795bcdf30431a738c215614f4acc70c71b6328738ab16b36263b2231a30d9d0329cebc8f2065634c496f0c8872b587399d19d5bd792453530a07d31c5e58912e2a66189b8c736c20c4b8e8b1218e7981f4651756244b9ce01262436d3730cdf2a4c5))))) (br 70 (br 104 (pk 8 13 0x6f8b71ee16e678e70738e6b3853d670db19e39d6f2ac16eb58cf1b659c73a6e0df36c2f65b9ce78837c651ee16e738c30cd23e39cab0858669e639cb717616e61a6e1560cd5cc658df16e34cdb1861be34ce72e442ca487390b2d6c2848d071ee37c56c558b739c30d2f5e4f11441b6b38109ee2de7384fc979e62ce6d8629ce328c30db1634bc4bd530e51a633c33d8f0cf5ac25cdb5bcab0b496f2ac5ecb718b2cecf8970798ca61a6e2d60725b8b5a1612e0725b89f96630cdb3c5b9) (br 92 (pk 8 14 0x859a613523e5b8bca0e6d841d351e23346994e03f8a99d617967c29d812de58c6d4d4db37c0ad8f258cb795137cdb1a67380df4d57912f16ec09b61d136ce742437c4acd330c37c724a88da29e33458cdf16325e849522f26c45bd092542de8482bd091b43348495218600a8492abd855c8b16717b5dd4f0d330c4bc255772e659cdf0df29eb186f94f5bd850e70df30c0a458cdf2de1ce5489553c16462c43ce72a5950b7a5e39c25e2c99e84aa61ce1ce1be6d8da0db37c458b21a604137cdb2a40da6d92a958849cb2c615e166699ce2de2c6699b62ce47c2a68499e29e739d60cf0cf52c3fc5687fb2ecface25eb987f86d99b4bd6f0db06d3ac2ccfd58cdf4d58907f9a633c152699861692c6152a993f3fcdf059a56738618ff0879527385985bc6d3fcdf4d469) (pk 9 16 0x2f22aea78df62429cb3039039624bb36c8585789f8b3a7652cdf2d653c2ec8f2a62ac9b99e33a2d659d91028986248618ab22429e679421a639c114c307937c6d82441cb0a625490dcb0a0bed09910d881eb2a61871624509ca7895a2f212ea796b08f26e26e739be0b33fcd30c497929e6d834cff37cbb0db0b306b28c52cad3fc685370fd2acc312f1672aea98479ce30c55996548a8825cff312544f30f32a26184ac9b89721e2760b2959127f96e2561665b99e0cb1791862aca916619e152a7a7e7f85e53f42cd30b32567584585d94e15e6f8519562962a64dcb592b2966f86848f94b224a30d31ee9198615322425e538df26e5099e1fe5ac22465986859ca25e0c325cff26e26e858bc839b0aa88ab11f1094bc5ec698b792e16f1865984792eab9fe14f4fc5a4ab9bea98ab1892f655d372a430c3cd3707faf62ada114f0d32f67f8ab0df2aea986f8a94dd89284142a79226d85ac559a60a355ca4883a464bcc316e1862dd0b1d60e223c508ab1762cc23cc32123125b9b67899a1ce36c5e4e50b31ce3cc5aca79b61ca40cc354c186728db2ac2ac858138ab36c818859ca9b8684db16f13733c859ca1ca54d3528433c738b59b61b640cb5a6e4886982a23ca562f6544c89793127285e479524e709bad630d0b3c4c5))) (br 52 (pk 9 15 0x14613e458c317e2fe59853d7f2b423d4b0f31fe2962d68785498e7389f90310931cb70b3a1e21e53c9798e619c627e1662924f8ad0bda9e156b194b31c43c31d4f15a719ce0c72922b4b1a9e3166855d3fc39c6398b16729e7f9866987f84b82ccc73cc1fe539ce3e8638b196b54cb78ff284186738a11b41fc6385d94b177744ff2b4df05b95216e2b4c7055a9e07d31d5d30431c58cb737c2ec3acb720e7981f4c70eb0758fabc8245795ac5ac75aba152126569be609ce1a63fc6383f8c72b41673fd0f0ab15a3fcc598e609866e87f8e71671ce618df0bb2161a6738bd8a31673f4c32a437c34cc317b2de7f83fc79124ad14f1be15685942728598ab0bf956608ae9ee08b574eb08b07d644c29790a915a156bfa9e29e312bfaba63853c558c739cd30558a915a739ca1522cc4f84f98e18eb78285533cc284b737c0f2728549a66198a14e2ac0acb194f08b29e559fe0113fc639861a630ce30698c73fc29e554c8869ace7f86998e619ca3ac1865485bcc3394044b18ad1ca2ccd31d62c65bc56cb596f5742b411e958da6198e7389d84ad53296618b72c616634c6ad3b1d652c54d5d04bb3e2cea9ab62f20dac6ad61a665c56d9531a296c4ade58ce737cb9) (pk 9 18 0x3c93e1ca292699561d637d531091a12f256c7d16f2b65acae909224c70ab15e0fe34ca30af16e639c61c62920fabc91f39d0b11f27e29e638599be1be4bc9f9c67985183ac6f91e0bf3aca70e728c5baa616e4bc728538972ce4a9c614e2124482bc891f4c70eb02d224225090fa5599e2ee11659d790a713e2ac5bc9753c34c4b9be32a072bc99117b13f5e5a1574ff07f9671a62ce1a6b78a7abac4839c69ade05aad88fabad09121121be39da11e4c318925e25e7990b1fe30c106c490b1a1316618ff34c27e638ff37c31c7b431c60abad08638c10f32458937434c624c705142c7f8022d6991624cf394a10ff0c730c25c5185ace343c10e3e98e738618719ce2ba30cff34c27e638508af0da7f9be0ab36c2ac719862a6738608ae96730cff394a90b391f6143059106ebd2288848791526442f660860ae6aeb4221239c6182e94f1ba448a10e72a5890922ce47c56c6256723e7390b1673fc53cb3a122a437459cc5b2260479744ad0398721940db0e4ad1e439c7b90f2a41523dce713f25e40cdb244508c08478db186d08c0b72392c4ade29656c36c7395b53c56d6b1530e7684c4aba0a795d54ce71b6548678a930453cae9a1284e48a795d2ee14e978ae8c298153cb38bca5e5dcdb0bca5e7990b0af1522ba569ce3c98e19115a1c8698c70e743ca914217960439c87aba3c956628758302849ce6384fc8f8b3a5e758478b71ce03a1b4a131cdb11f1fe14e42455a1615a31ce734c5ac3fd4f11f0c73fc5bce7574e50c70ad93e11e27cc739c39c39c7f1422b647c738a131c2f2739d66d9be1d619e87833d2f31c5bca989d95343c58d1f57418e3786399e18e3ac699b6a785bccb16f31c858578b30eb2166399e29e15e97863ade6da1220e12f31c31cb7a3e6d9160c138c36c7398e18e728b78a798e699862ba58c52c9d89f5bc39c508b312a1426399e2e659c53d630508bf31d6f36cdf624b9)))))

set_option maxHeartbeats 0 in
private def part12 : ClosedState 140 279 (0x401040020104000000000000000000000000000000, 0x100103c0400000000000000000000000000000000) :=
  br 112 part10 part11

set_option maxHeartbeats 0 in
private def part13 : ClosedState 140 279 (0x1040020104010000000000000000000000000000, 0x4100103c0400000000000000000000000000000000) :=
  br 154 (br 174 (br 208 (pk 8 15 0xd78878c750c6accdaaa33aad96119d0e75846ed552b6c78638639fe36c7989d95b0c74fc9f15b30d8b18b14335e13ee0a9e19e48c61d3f55435e314e0a9e1feaa95b58c6b4619ab19e1be43d531ca33a17ec5a4eb0b060c73fc5bc5585b98e62c3659d0e1b16d4ab619974c54c7f85198ed7a9e14643c488d91af33a4e85595b196314e88ca93ab7849d0309d1b27b881a1ec58c195b2a60b74fd8b31c3164e9feaa8ad93b0d319f0ea31ca91ad275551032b631ca985f8c74fc18e9f9fe10354d0f0bf20643d2762c49cad802a76ceac2bb8718718d32dc34c6c8e333c29cbb8b753c40c2acd305b942314cf1c6938a793f0cf5bc2756137c24eb096f2a618a678a99c6878678a798607d394368c32566f8f316e14f6942dd3f274104a906d8f316e9f85b92e1466798a63ae616f21e21e2fc67a4eb082652756c204da8dab5e3154f01da1e39c31cff50c16e18a6789f3369394f5cd7b) (br 202 (pk 7 11 0xb32742845c90a15b2cc34d3f62c5ec2e4c736c24e3fc87887a7e4e85ed432da352ce90a4c830c5c86f8c32cc9d09d26419e54cb32b4d917715b27e316b9b5227e2a6918e77045104fcb913f2a44c90f664d88bbb3a1514acb9b6a19e3169f8e715327e2e87390a06d90aa980e93e30ca1705bd) (pk 9 15 0x48c1e5732f629e3169d8bf87fb165edab1ad65cadaee2fe5eccb95b63c3dc33c6ea4e48c0bf49d8b56d6b07ba7e39c4fd9715127e0b73dc18ee68c539d5b66c4fccb84e89f98eadb1e35a2b6bf89f8bfb3e43d9b19736a36ab0b1eb78a795313f40c3dd5b091a1eb786e887b26316ad9235858313f1ba48c43d8b18b2b6c7814c81a7e374ad867986c186f86e93f31c5bd0f66d7302fca319e7059f0cf1526380f42fc67ab67b8df15b31d6f0cf1ca40c33cdf055ab6d8862d5b31d271552e62e4554b998a30ed79930d9aa61a61526390350cdd18730691a1eb5865cd18c51b16bd4f0f70a31a6558819721721862e4629461722a4629be63ab635621e31daf1ab62d730544c5316b98698518c73dc7382ccc737d5b6a46c4d28db13f13f70c6944fdad43c56db162d615dd9918f0b79ee09943d870adaa693b061cd67c5bd0f5dc2ee2ebc210f59c56cc78c5b06bf8c58b098b56d776c437412462d7f0795bd9b12354dc11872e65fcad8c397f54c49c27d9909f3fc49c6e97f35e2feadaa6c182ac37cc756c43c5fcb9b52725531031a639c2fc639ee37c65d0f584356a99febbbd21be15b62d6f2e62debd8b7aa60f348cc995b63c59c938df1fe1a639c54cc58c73dc664699bead8adadebbba21fe2debd865da95fc2b6b7b1e2f603b56d7f54c37c6c927161316cb82e4cf0d92c262cf71ce2a66fab61be332b0adebb81d96f2ee10f7a4375c958470c3750f2ee12293b62c18c38c1ade5fca9b82d6b3a39227656c43cc30cfab673b322ce3fc9fb522ce16f1e4dd16f48c18a6c54f56d9b16131627ecc84fcff2c262d97161316ad8d799f1c96756f5dc664cb8d8ab6b5887891b8221e0c73754f1fe5dc31cc59774fdb160d6d))) (br 182 (pk 9 20 0x28659cad87f8c753c5843945fcc7206a786fab6c18639d11d155437c7bab6ca831c5599e18e554dd16623eadad60df5ac30619662d6f132ca81a9be316b5aaa1b638c2cebd8638e340c5acdf614c98dd53c5ac31eb096f2ce6fab6978628cb1a225e5ac6896618e34431cc51b23c2528a7a921fea5b0a0412645d8c298e25e689ba14e18a7b8979a29186f86fade18e8f86386398aa78638166b398e3145b9be97ab6cd86f86c8adb0e52d4f0cab1aa48698ad8c6a9e7b8ada3e4bc87833cb9a9e29ecb8628629bead98ecc8a48638294c737d4b1671970f71be2ec658bf18e3680cb0a18e6e86394ad880c86db5e50c2ec7ba3ecca9e7f8ad8a71492b6b58a49a2c586154f18719f56c5ec69d0f18ea7b32b78978659ca43c7b840c63a7e5389f86ca86524df11f286b58c599d28668866d1f1b161406a614faa3ecca9eb0aee0f22ee2ccdf16139429c52cad9ee276584df2fc29c6f99e1222462cc9d152698b594f1556dc6554915b1ba2cc9d0a52b62cc6e952638a19b51431665256f0a4a86b09a215611e274df0ab394524a595b0ab33c21cb7aee6398a738a487baaa1eea5828cf756c59c59d5b0aaa4631a6655b66c615830a7b32bb8ad9856556f10306eaaa878a585189d56cf762c52c598519ba56c5dc5bd4b02519e654b798b56ca10a31665498e24656c43c7b9422a4569c60da3745cc29ea188f28cbf93a23e1a2a18b32a421e3dc6d18b28c1b4a915b394ad584c3) (br 176 (br 104 (pk 8 13 0x4bd2319e37434c63a7e3ca60c971832d625e4fd8b23eb9854c99172618429230993749f83755325e4fcb313f47db50b3085143244cf11f1564bd2314f375ad1270e51be97897a9232632ebb91f53c36cc78d5aee4bd3f17330e66c6d8b59662ee1ee34d6b62d5b6944fc30c698699be4c86f9b60c743c2fc639ee34c56c6e986c584f8e713b37c37d2f0d34fc15434c993742445494a598638149862cc2ec6d86397e4287b8c72951f61466c5bd3b063a3e49cbb87eade1271ee37d830f724e69b621fac3ab633e39c3dc698c747c30c67a1e2ee6fa8613a0b717e7b90f244d985dcf717743c7b54d9d) (br 181 (pk 8 13 0x1230c75246d839d6f10f61ca797750c2646da3e18eb986e89198621e6997314a0f71a6879326c449cb792f23e56c47d9b6b58b0a51ad0a96f4dd3261864bd2355436e265ab07d17f33267822ca937447d9354432e47d772fea7891a922fe4bc1b46da3e0bf49c2fd1f25ec5ab6d28379930569a6678658fd1ee34d230c30c706b6b4a915a1a617e7b9326eb0224e18e978738dd197302a9ace12f56c8155362c1be6187b8df2fc30cc747c40c698c71b117213a54986156294d955585) (pk 9 15 0x23ebb8c286c8db2cc679234bc7381ca2e4db5dc32c6db369f8548c5bce24662c3dcb36655310f1ee1fe23e4fc7f9ca23e8185f8cf2867b90f5dc17e6c8ff05599e2ec5f9ee17e33d0f54c4fc43c67a0621e27e5f8cf364156679ca979321961a69d88f93b28654cdb1875242fc9d8c3aa63ae54d4312f18750ca993b2cda1073a3e4bcb786dace2a259d3b0d92ce25e39cb354d850a19530db4bc7394a05212e368992e450c36d5325e39cad33c66c6582b4cf36c5ccb7a762a64ecbf17f2e65bc6785c9fa69a7e17f2ee39d1f28612e39c6995a31e5f836d7719d54c2fce761c33c638e70a334c2765297e33639cad6c55b37c4bca185699e2ee5bd5b18f0cf16659c6e97b60c918918b30993742b46eb06a986d97b0e71ee9186396615a678dd50c5bcbf8bf9ce1321325c8c795a31d1f063a3ec1ab6c385453b28627650c599ee2862ccdf17b1674eca99ce0972a4818df4bda313b2b6276166adafe28656ca313b11f21ea1847cf756c9917f0bb1a637c738a356c61cb38698a35dd432b5b130c34c7399b2de60464cadb063421b6c08ad8db1932f636dbb32ed2aee15631c618cf04723c3365d84f99e30cad0c71b65ecbf6145ecbb84b87b9ba4fc30c978e763c332c2aa634a38ac0aeed58715851931b134ac29815dd512de35a336dc8c99856647158160c1ca0fa4b8cf9ba548c186c8c75dc2ec36cc71969f86399f0e718e619ba4e8cd983185306e585fcc198e2fd9f1a53626c94ad0aaa32631e65d770db13264c6957727ec0831cb90c19be2ee5eccd9a64c82e59b6dc1be31c9715634cdb615671832ee15560cb797b1a361c37467b6a30656b420997144fdb51036b58150d4f))) (br 192 (pk 8 18 0xb3859dcb1866e8fab0a1535cd9b0619ba64cb196f2e6c18a9973153614615a330ebb8d299b36aa785cd930db153186c59bab58a7895b0aca8698bf18e2cc67861c81a7e052678dd53c53c14e9f8dd31c0f6a797614e658309660b331c7927402443c63ae616625d870b783c98531c5f92e0c217e31c793754f2a433c6d8db8639b63f595067b6e19e6da9e5c867865a1e1ba62d030cf3946993215232c5f84c9720b915263a7e18e59831cb933cdf0dd0b320637c7b8f23163084b87b8df15631cb31a123e43cdd19e5085588f8df274990990818c71ce599232741e4638ea5c85dc9700918e599526187986da5e1ec36c37d2f25c2e4cf16619e1ee37cb330cc5554122048599671832deb5923274342da98531431c4c848c0a4b330c638739233449d0db17e37c61891ad6166c28d794321eca95a2ea9216303a8fa598b392e548b38558ff2cc9916b2ce2ce4b923275ad) (br 168 (pk 9 15 0x2b660c4bc739930e733c67cdd0dd30d6b1830dd2b6cdae62a61be30cc58adb3619ea9ace0a7ab6cd8c395b54d730c719953c3146bd5337c68854daf316b9853cc714b3fcc5aaa1a253c62d995242e66f8c3986345a95dc1b48f84bcc719947ccf0412fe18aa99661271ee34d5b62c1ce638679c60c31ce4bd5b6645dc40d2f21ec5aaa16733db55ad8d067a965ec938aa8b3b525c8618df16647c47d736646fcd18d1b9234653cd791f6656f0b3a9e2ce6f9fe2e61a65ccd112f23e61b160df59c37d5b0df19953d7716f17b206a78b396f37d2f071ae625ec58a7ade61b062ce38a18e18aadb3215a2ec658b918a14a2e4c77254f17318e2c6da9991673fcdf0c5ab6316b98c5ace6184e8dd1662945c98b3459b1771770df69d6f0df56c37c1ad9d316b98c3acea9b0a1ce54cc188f97f12719e18e36ca53a219ed3aaa6d4294c1a9212f23eadb16b584bca7ab6bd8958a514f2aa67839d8717f66439d7b0c362d5b5bc0a26f8c31a25fc7254f028a9e3fc1f58b0ff316d8aaa1fe54c62dc918b6654912714958da95dc53c316cc9535dc274568a50b323e62dc95bc3fc5bc639ce14a3f451a5e2debb9530a362d6361595) (br 164 (pk 8 12 0x30d870c1b0eb997b06f8c74bc87ad618e19e56d271ab43cb186390f5ac33edeaee1febdb2a1fe19eb78738bf1562f65bd5b0e72de30e7fac62ee20631d2f5acb3087b925ac39d630b5aa62a639d6f6bc53c1b2a9897b06b786cad6f298a14a25ead8c7ac621eb5b162d6102b7837d6f063a5eb5b3232a61cbb86fade2deb1b42aab0a18e16e688c325e62ca782747f9be30d552f619e3466182f98512f33c52d7737c30d5b0cf0cf70404abb8c9ab618e6798aa78598a509133cd15bc19eb7831ccf246332ad8c98cf5bcc50a562c805555cc16632c6d0850df18e4098a29e67c4095a24664ca50811a26783fcda8adb16c3852a9edc8c98ad98f306c3b522966f43dd2318364dc159d8d) (br 204 (pk 8 14 0x17e0cf19631d2f0c72ac0f7205530db1962fd2f0b319e739be1b354c2ace753c33c33d2f61c4bc142638f72cc1eedba4618a678509ba61ade1b632c6786798e18e66d3f0c715669d5313b05f8c74fc3946399e18e6eaa61a631d9b06798e97a9e24e16e9f95b12f25c4fc56d2f31c2040b47e9720f26399e6f8094a796e19e374c730c0be9f829cc71ca678dd0cf0db316b786d8cf634c1a5e0c733c6e986c3ae617b48c33ca58718cf43c698729ce18a7b89791f29e60cc772c36c3dc7398a2fc2ad230c5132678639bacf837c7b8c72cc3167ba4618e678738c7374c3063a4e1b756c30ccf246c6837d276ac4bd835cd6b) (pk 9 15 0xe30e72f6a9862b4e306b787f84eade6f854cd95ac54cb780a56f2642a6132b793a5483c98a6182fd3f19e1b619e62ace1b63142944e8ad952b79be07b1f41a632d2307bb165993a31636c6c94a18e62ad6c6832c36cb306b2ec2ccc35bc34c6394f1be39d630cb07bb1659ad62b617631d3f1932cc4fd7b06fadeb1834dd107b56c59ad63c2c295233a6cc558e70e758cad8364830d962d6b2940447f932ca81bed5ae60e76ad63063ac6c18639b330e1b2a9ad631e53c30d6b5bc60c48cc500d3266d860c7918632630ce35cc31f0086192f60ccdade32648d6b0db6b58d06592f09d30cdb13f66c36c326c3b06b185bcc19060a52e42dc8f93a6dae62de2de34cdb5ad9570461461c6187b8b1b2ad5b1616b56ce30bb3fc52cb3995036cd959d4f1671fe6f8718c71a619e25ec59b2b5843d8b18a61b1ad88ad829c6c86285993a61b1a37e61c6bd9567d5319513217e43c97986c583658d18b61c61cdf0df67cff0659861026287058729e4e837c9733e364a506285229e1fe1526f9324eb0a0522640a362cc715b2462ccc30919865d8598c332c9d0658a330c1b69784cab64b8658bb4fc59952176306548d9295955bc0a531c4e85f88214e54867986c688799d2fe33c6eb0e30ed386d86d8cf61c17e32c67a5e2b633d5337c1baa98cf53c1ba6398624ecdade03a6146186e84c9934fd8762c67cd384bcbf0cb31c5b8cf53c619c6b98739871be29e37cff06f902b798b0c715271833c63ade18e33da70bf18ec587f8de9d95bd770a912319420c55923275530a939d9558da1)))))))) (br 157 (br 196 (pk 8 13 0xc3ace1cab998b0e52e6e698516f0db206da88183d9036d4a90b90ff6d4e516f2ce3158553c2e439c5f8c354c5485c99d39414a2d5c933ac2aae14230eb38c50bb0ff37cdb1850cf38d030ab0cf17e7f9ca2de38c958e555c29eb78ff206a5ada0df5a46e87f9660dd34c2a66c9be6d82e4a50f76843dd8b0c3aee31ab3aa625e71a0625e3dc39c294df0a53dcb912f2ce39c684f754c55c5a4df3427f9caaa8c59530e51b6b98c383154f6156f1cd0d299e729555ad510734b5724142a98e699d16f2cec2972206718ea05937c1bd030ff36c2b44c9ca16636c8188196a3949b05ca062d48514f34259da30df08f36c43d030ad394554b3972bb816a7fada342aa8ccaceee8ba2ee10f6a47f86e9eea18375870f75dd551a1183554e0a9e33262c5ed9d38265c382e78dd5bd676b55d) (br 208 (pk 9 14 0x2ae1fe366abb465ac35abf9731861eedf89f95768cb5b161b654c81b3a2f62ee81a861be21e39d531573948186d8a79ca40d830364cfac29f8cfa062c272843c2ccd90a730d8d0df67d535dc58437c1047b952a9854cdf1a66d8b08b09ee72ae62ae1ee55ce507bb162ee3dd610b538d035ad550f71fe11636c81a9e56c3dd610274df54c1f436db553c81b8217754c9f9031532e61b640d432b65558707955355430e9f9032a6daa9e36ab58ad95517768c7054f1b61ee8185ecbba9e56c5fcad95561d3f6b4a907faaa06f53db516b0ff2ae39cb50ff2ae5aca79522b561395690599b20e32842cc3dd031964e87185190f32c619521ee39cc51e42cc2dc37c818d92cc9d0bf1862cc5bd430e540a695c1352674a118ae48599030aab0eb583a9615cc50cb99615ec6a4aa810555585777742ec39cc319e1b22ee6f8699ce598585530cf5dc1eea798681830cbb9be33cdb07bbea728ba1ee34a17b53db528410f34ca124436c6d4a13643742ec61ab61bac58db0bb40c2d25d8cb4fc34c2c23a96e39c7f9664e87f853d6f37c56d0f16f2ee374f70b0ade2aabba7e5487f89f95b29e27eaa952156509ca16629e3fce51871555dc5dd4f40c5bc555774fcb56b55d) (pk 9 14 0x3f94b3dc614bb9be4bc4bd7b0ff1be33e5dd4f17b50c39c7bab6728738bf1852ee7b8c597743ca597b54c5dc978c594343c2d6bb9ee25e37cbb94353d030d314f37c2fd2f0df3fcdb17734630a6f8db0b52cc6cd8b4fc5ec5adb116b7043fca796b177206d88b3b82c6834db313f1b6d28bdb3a2f6c1862d3f0411062d6c5a0636d8d58460c53cc38c359cbd856cc30a32f6728bd9b6b5b32aa8b0865a9e14a1fec3aa6206b5854cc304155460db10df0ff34c618558d332c5ba9e25608281ad6db87b8e71862cc3dc7f9ca29e1ee39d5b4ac2ee678f740c8310318f0b36155306d50caa88196f1c630ea9ab6e6869833d87067b0ea78b3ade5dc4b9be0d32dc54cb09be9f82aac389737c699fe6d8b784ad6f2cead8a196f1ee59d530b7a861be39c558bb59d4f3456918b2f62b619767c26ccb96143d6f09fb06b38b7861b0e316b3ad61a562c31636b9a2ded4aeecc839c7b92b18f58463d5b5bc38248d0f5ec31e7b862d5b37d6706f2c254cb79972f642d7767459caa86d96b56c42cb7af61675bd8f1c10e31fe59d5507b8df59d6160c5bd775a55d))) (br 145 (br 104 (pk 7 11 0x25e3dc2dd5316b25e62cb3856d0f54c6dac21b62d6ad85f8b3a1ea9ad217e18b5acbb96743c2a52f5241a62e816873ab619ea9a1e05d28c2ec5993a7baba10f1eeb68c5ac655c394316428b52e43dc50d0f27455aba1ee21e55a920a339c4ac538e743c6042155d0b75a4f754d95) (br 109 (pk 6 10 0xd20d3574b08b95dc375531530b08b95dc39553574bf09914e2e471853aa667855ca70b3aae61a3e30e55cb08b098619e30cfd0c33952f) (br 114 (pk 8 12 0xc51ce14b5b46055333c39cb695732c2ac738a995b1532ae7f8478ad95a7397e2a62fccb0e72ce0fa56c5a4aaaa659cf724e6782ae598ab3fc678bf34d6b09797e2c62d6ab8bf0bf47c939a629628c2ccc507f2b6524d339c52c558b59fe24e52d5333cb516714b2b659d6f15754c32d2f0a59ce8f8a992f23e67852cab0c515aa98329572e4f730c07b2fc2e45bcad30cf70b305a91e6183f9962fc628ad84d95b196b78c517e5c8658bf0cb17e51aa6738c485082c96aca9ad15627e49d5333c27e1a12d45caae35ab39a6149654115a135a59cbb0a99672b45a99e16a55cbf3fd5d) (pk 9 15 0x71823cab0ab3fcd30879a629659cff2ec2ce468d31ce35a5cc2ad6b2ee87847a4e2ae59c01338d0f5ad2f32c4bc938f712f156aa85592f23cbf0e716743c5f859d0f4bcc30b70a49672ecff0508ab2dcf70b537414e8788797652cab82855b1575744c8a73dc4bcff2fc738538568fe1165f859ce317e146538b743c59ce70e74bcc30ff32d530cf0cf34c2fc33d613dc34cff02d52714e30ca58bb33c738ff16117562411a5f86c8c51f45d4b0932b586c94e0fe2ae5f8cf30c29c28c5daeeca9eea98478b715b2fc658f315333c33c5a4d48a1b4216ac49ad2b659d6f39c2d6bb9670c48fe2165ecb5b42ab9fe2ae5bc55cc3ad62b666d8303b146bb8618b91b20d954c5c8ea1672addd6243fc66d6f069946bbb2a1522742748f04e9a629ca36b4f7574b308597e2ec43ccb1a629255ca996616e2ec4bcbf1a61fe54c979665a8b38e31e62cc6e87e90f32c628cf61c07b2ccc3b36152858698cb1fe5bc6298b19930e28432d551995fcb38858bf196c5b5a1fe2dab798b655770b317e43c17ec58ca9767baa6aea7e13a38c152524c30718b92d65dd570e3524ad9a614938ccb43c5dcbf93f16b1772dcd30598c49a6ae9722ba374bb1a12d608aae98a7b8b38a918a32c22cf716734ce71490a90e31962ecb3aba52c32c5da926c9fe15b43c698ad8b38c4ade54d5d3dca593f33d2b)))) (br 151 (br 196 (pk 9 16 0x971be3642ee878409be6585598631430c2cebb9b22ce1fe315851726f9b610236c7f84586d8ab2fc5bccb294e50394b936c29c53cb932c36c5c98638d030a8a0658c58d7b0db59c14eaa96716717b61cca8b7ad6a48bda9e5283a84d8a72d42dcb918a0b229e3687196a5d40a5ed12221636c2acbf16b26ce497566426c26cdf2a459c16aa8aaa5d4b92958531c2e6aa8cb96f5ac18eaa96753c62aa618e18559d511990db18362d675541beb58ab0df3fc0fa3a83e8df14e528c516b2ce5a98ea48b586356b55437cb5aa258d0316f0c6ad6aa97516f183554b3b0aa99660a32d45acdf0d905aaa6518b38a9a926f96614a2dc31aaa97330ab58d08b72ac28cbd8ab59c29c6f8c510b1562dc30d7b2d54931c2d42aa5a97218616ab5861956638614a78b3a925a9c610a2aac68c717561414ad08b730abd8cb063b4255aa68185085a8a1149294c70b5a92b7859d6b0850ab31ca554ce51030c514263850858cc725cdf36ccf10f0a905b156a7826ce3067ace5596a30cc70718ab2d42442aca5153264cf09932c2d44c986818818c336cdd) (br 202 (pk 9 16 0xb688fb0a1635dc5ec2dc7f84b9b6b1862c811fe12e6dadec2aa22a205936c2948f9ca23e31647c9731d8555c2942a4c71fa17e2e42fc658c729431d8f39425c60cb598e30c36d7740d550c73161a22fd9317361430664d732da17e31d775545cc64c6bd7755c31c30663ae6aa92ea48165731832d65bcb19c1555530b7b0a1ca2f623e39463adac2aae17e36431cc31962a26d8c1a06aa829c8598e1be31d575245bc65d492ea1835558554cb30a894a2dc7e90f0c316634443ce71e635224eaa9511272de5ecb331d53061aa617e878799b231612e0faab97b26c294bf07504b9be4e85f94a2d4b331d490b914223e31ce70b90508b32925298e6f9ca07718b2dca99be2de2ac9704b9be639b62a236c30cc5a9271ab62ea14238d6d10316f6155106d98e2e42cc8fb0aad8528db0d08db1e918e49d6b2dacca06aa83426356b2c62cc56c29d6b31c31cd90b5942728284c71b26daaa16b56d510c72d618e6d83cb423657554c2d411e8185a9be2f6728bd975365530df4dc23ce30d90b310b23cb531d4933c5cc7045f860d8b5cc2d431cd156d750c719762c5bc31d8b1c6adada1b63fc60cc71c605f98ec58e356d49085822c9736c7190f31c2e4cf07e9b61ca5297e1b21c65490f32c2fc8796e21e1726787e97e4c86d8458b918b1b65098e33c22c5c8b792e6584597e1520b962c9717e5b9be1c621e38c26cbba92638718b733cb55553f) (br 208 (pk 9 18 0xc30a916a274b31c10d6306cf94a20630cdd1832fe6787e8df069459294c71c50bf2946e9521966949d0cf2d472ae60fd1be598cf0049ba1fa37cb30c733d530c736c19631ca53942fc33cb54fd6f18b24e19e6f867a1e1421b6678dd2b6b786eae61c666461c62cdf5bc2a5774fc54cc5854b32152665732ee818664c5ae631653d770b318b61c36ccd98b39e6fadea4b1a0b51866395b0df08f2d4cf0c70a71b2b58c69be598678b99be6d8b58b79a318737c5bc6fad659a9210f29c31cb517318b5dcdf4fc53c31c5a8c337430c639632cc9f85ac5b96a33a5699e8186586c9662fc30c990e71be53cb58bf17b1666195217e17e31c8b2d42ccce823499694ad395610bf19f30e5bcb58dd0b533cc71661fa14663ac61c661c3f432c9d37d3f09d15213a6f84e88d3f4db0c1862316bb8b9ad630c2a430d6b6650308b14a3d2cc9ca16662c366aa98b5ccbd8d18b9b0e55d772b614640c638cc9735dc55cc3887adec5ad60e518e62a9ea48b58a714f14e4e853952146618798a493f2dcb508112e2fc618b718e0f22a4a50b30b330c25cb72745685496a6f85ac7511619e718d896e8182b48b08b30c67823ca531c3a9ca2d6186a990333a2a6aa93f43d616145cc38d4f1530c73955b0b5b160df18eb5966315490b30e34fca982d45d5242a5850a1394715995558104796a14a2d4dd16b2cc2d4cf2b613a2a4c30b336431c31c5f8c556c26ccf16127a56cb337c5ac6e95b43c08a29c6198e2aa2b62cd5337cdb0c726e19e71836d37093ad6ccaaa2ee53d6108f18a18e0f616e5596a678638c33755340c5ec4f442ccd840b0aaa96161c05232c4f4679b6aa85fac26f95b4fd75) (pk 9 15 0x15317b0df54c9fab637e2d66e862da318d5ad8516b33636cbd8639032f68f8dd1032f6bba9e06fb1e5ace506fb16a986186389737cdb56c62c5f84b85997e6fa7eb08b0860cc718340c59cdf61459d3f0b58a333c5ecb59862ce65847cdd16b15636ccf2ee63832c6d99e5dcdf0db2a66ca9e1b337c6d8a9a9e316b5ab6ba8c586053f2eeb385dcc9acea786d8c58b32c25bd8554c6bcb38c2b9a53d5b17704f94633d0f17731c5dd03087b26e0840c6f8c733c3f463835a1eadb0233e5bc8790358418e59b0ab5a92316306c39cd13f2d63fc4e8d91d92a46eb72306206c993f059375c10728cf14f2d66396a18e4e887986186d2842d832de5ac244db7058514f0b30cf40d6b1fe36c42c6156b0c720c6db821932ea326b7b82a4b1a2d656c1933fd770db206b5b1ad88dc9e93622d6678a78b51866e87293d3065bd7705fb469fac22de2b6c19b116f61c64d4f16f0a343c93836d8d33cc98818c33756b66555)))) (br 169 (br 133 (pk 8 13 0x3f95618e5386393e16629456d6b2fc29453872b0e18e2e6c7aba0ba294d10e50a15cd6b33c0b53945d99e0d26d8478a72d63442accf31c31c344cf52d3704c99e0a5b6614ac398e1c66796a17531c4dccf0c729c364bf6542345f9a22d20bad0863b2a0c761cb518b05d684ca97eaea7e09b96a638aea7eab86585a85aa4e6785bc8f1a2146ad84796616a28ccf31ce715716b2ba26e5a85a94e6782b4479760fa26e5a99e32c5f9b20fa2fc508cb31cff) (pk 9 18 0x458cb1b62ecab8a713e0a711e5a96b04f88f2d4b5a6e2ac14cc38a1156a798e2de1c6a79ce1765f85385098e2aa5d4cc8bab126286d94b2fc26c628a897e284bb37c614b09512d21b6614b49be688176528bba9e6f85243156937d570cb49c7b15128658c4ad6f1a1312b48cbac230a61d6b2961be14a4186f96e5ac1766f8b761c16b5bcc713e55a4e27a2d6ab92b2962ae3422a252ade639ce598508c51af18a6f8a88df39d5b0bb1a21a2939ba06d9b2344234c537c1b6d69951752d2528a585d4a561c344718c5166ad96a638ae83989b1766f86c93215b31c6296a374b70ab9b614a5d94b2b616a344b09553f43145284f96a344c72fd3f10f0df2e45ecab9763942ecdb19616a634cb97e0812dc2dcbb04c9672ec07a418b52dca90a3394312b48544b3b1abb9570b38a137c2855715a5d9b628616aaa85a96e17622c5b97214b37c70569284284a58a59e6538878b928cc705dc571266f8a70532ec126549ce2aa59c4996b16353cc732c2aa538728c72d436c992fca50df2ba2d42aa5a4a104194604a5095a2fc1ec958aa8a12ce5d86142752cb53942ce3f8ad0ad142142b39766d85b82962ec499be5094a29c284528a72e42dcb531ccf0b0b0e55cb383b98716e59ccf0bb87a0a72358718755c5847f32c10e679ca10e106ab9672ec2ec2844cb0e5742856b3dc2dc2dc9d14a1b328c8b09b0158a326c9d09d22c499be1be29c22c369721264e90614a2a2408f305b28c5b94214a20421cf32d4c70ad16b264638b52fcb306c9161762cccf18732c16e3f8e519e16e26cc72d41b5684a186da6e62d691a131a604ccaaa26e316c38bd99b0a561da113730ecaaea508ba96152c1ec5b8cf09b31d0f4fc2a4264cf0cf43c274528a929e0faae98e09b31cb5374ff)) (pk 7 11 0x9598e11e8f84f92b17e39c1a4315872f663a6e14a1426388f96623e68a961ce29261411e7396663aae0e732c544cf17e15717e5985999e544c749c6cc938568db18e52c958aaa4e678a587faae1551a4b0a4e599a607e98e17231ccf0c72fd27031c9f39d570c747d5b)))))

set_option maxHeartbeats 0 in
private def part14 : ClosedState 140 279 (0x1040020104000000000010000000000000000000, 0x4100103c0400010000000000000000000000000000) :=
  br 127 (br 92 (pk 6 12 0x4ac9d94b1461822a6bba1e166584312e593b27eae94b29e1662ba488b394f5ed6315a6988384eca793f5ecd336c12e6189f9b638658cbd8ad34ce5) (br 114 (pk 8 13 0xae9b237c2a64d8ab1fc1ec8592b1432ac5e54b2bc54c61d7b156598bb8bbace13615553ca9942518b38bca96574294975ec03229e4baf66d8bb9671675242eeaa96308f59d7913f2eeb6856aba30e33c5dc8313f2764b8ab584d92ec246aa85bcf70ab59d4307f1465ed4f0df0a728cbdaa614f2ce316bbada5546e56f051aee3757952cc30d694215529e0fa519420f642c519561424b99e2462ac1dcbb8a752c53c5dd4b25cc30a129625cdf30442ca58a7857ace56859c7f0bcace6c976306176a78bda960a33741fcad59cc31672ccd3) (pk 9 17 0x16e14661861ada186a58658c5adea4953047836ace67aba2de554a58658a798761563185286b08558a159c58c2ecb3aaa30eb0a462fe61cb3aba2c217eaeaa62a62164bca996e14223c3d8238a1234b3843aa65da7e458276439672ec698a195e1762aca50508bf186a792f1614eca192e14259c29caf17704529c568a10a11a6b397615a65a7e6d8b3829c5b8bb1232fd6318514eb3af22860a332ca52461ad5e53f5842956d17706d4fd5d2a45bc48cbbace13f2ec0a553c66d3f2ec48c53d8530d675e44ec9182d98704748c59d0f1069f8b3aa62ce48c2ed0f0de176418a7956678a79a60f70a35dd4308354cc313b2a65fac21062ac57853887aee27eb397628659cc311f2465faba4a80655d3123dc4fd7708b1894ec5582ba34955624bb9b21524f96e152146554bb8ae28653cbd9632ee3d8568df27ccb0450f60f61a6bb96636ccf16f2aa0d343c5dcf753cb197e09b37ca7a5e0db4bc6dcb09070cb33636c55ace1bebba8621e15636cd312b37d4f30c1ec678698f72fc6244b8bb92a61a9616e27eae861a1e19630c5b9be30e19633c5faba7baa66e8618518cb08b30d4f0b754c10b2fc5090e1762165f92e11e26c42cbf2dc16e6e8ab142b3830cdd0c32845bc54d6113b574bf254d901505d284cf05b296296296509b21424b8a78a4a562c29d8b3a862aa5855343cdf0bb88a1b25b54b16731227c59aaa2f252c19eb3a9ea4859cbb8df50c9d93f29e2cea4ac210b2dc1bec4ace12abbac614f11453d0717b19eb39770454fc254bb8cd8c18cf6256758d5d34cc1))) (br 121 (pk 8 13 0x23e1b29386f83264e9fa68828cdf1273f4dd056c9714e8f93f15b4bc2044b99e0bb166aa8658bb53c2cd4949cd95bc1ba6c8b18a71d6979070b5aaa2de6e8d149cab06895632c678cd8b317e156608a78aa94f4bc5ad27374eb0c309d3441ccc137c33c33c5ecb712ea184b85996ead85d8c316e30e6f8c399ea785d8cf08f2da5ba7e29e5ad27063d8755461ccd97b53cad93f4bcd95843ac5d82dc5d99e1426085b9ba3ac5855b37c2e65b83ac6c8dd2dcb186cadeae86f8bd9b2b0a7e2de0db37d8706d9be53a5e1ba1b2375731995acb78688df19e58c3656f5242f6a78bdaaa1d633c2dc679bab9aba14f19633cc11761826f82accb3656149d53) (br 109 (pk 9 16 0x6780497630c3888b0c32944fc19e8492262841cd30d333cdd11f1772f29f85e48d33c37d491794bcd90678c334c7585d8568a533c6592f1867284186f8cf53c9d85e4ce8bd963614c5aee12ec38d384696ecda7e0bf3ac9fa5e6c83ac2dccf53c9f8688bb18359c1666996e8f86585acd92dd2f13b41c735844fc186b0a0617e47cd311f0b317e838bc93f3f46f9a215227e4bc8fa0623e698df3145845bd770b68b1af25848d2dc2dc5782998b34cb7a3e2ee59c61d3f0c35bcdf16b15b0b74fc5fac25bc1dd6d1631772b69f8b6adecaa5e6c93a09736469d610d95dc3ac9f0bf1a63ac34c314eb53c1fabbade838b08b596140c5acb39d615e584ccab62ceb7a5e15e34c8183b96714e75a3e5582dd3f15d41c25e17e9fa06578bd91f2ec27e56d2f15d41ce5048a7e53c0450734c1dc59cbb90714e4688397e2c614e978fe6f837d770df14ea78584ae94e9f85842bac197e9f96e2aa53cad89f9a629e55ace177574b0a0e2c216b5855b0adaceaaa5e7597214e16e5d8529772b616e759be2c20fd1d619cbf0b09b26faee17e3646a475aba17eb094e1b2302b186f8d958460cb18ce98b5dd5d2dd3f0b586c8df58440c6fae656cb707f1be53a5e25e0bb3647595b0fd284df59d53) (br 133 (pk 8 13 0x12e3145685d8b32ba5ac8f12b2964bc5bcaa95d49cab16b10225c25c8f1272ad6104099e23c5c8ab32c61833cbb856adead94b1550c5af233d5b060af233d6105196eaea7e1552dc2e4bbab65bc2b69fb4e8f8608d136217f2de558b597251a4e6982ccb734e15e2d65ba4e4fc5bcb582ccb7aaa97832e5fcc3ac25ba7e658ad9551554bc342bca7e1762c6698c78b5966938bd8b34bc1b44b8599a612a47a7eb099e6c8cc9432c652c34c0accf0b758ca5867aaa5c8aa95b05b8cf56d270bb9a2978678678c11b25ba7e2b650c9f8d341d613ac574b09550b717e658aea7e2c22f623d5d1555ac658b0a7e7285196b08f5745753f3ad53) (br 103 (br 92 (pk 8 13 0x558bbad658c97a9e11a4bd5b0bf12f56d99097b32aa8b98a7aee24eb5aba27e60c4fcd107b1672b6bbaba2ce3325ecadaee24e59c5bb06a784fa4637e43c5b8b9aceb58a796b4bd610629435742ecad89f55425455acea985d96f16b52c25c045a70974bcb7ab61fa5bd630b595b1d69796355409b1fc5bc971b460aba21e0fe418bb8309d64bac26f86050316362449cb187518a2b6584b31ec5ec8799924e574b092a2b4584584b312a46841c9530cd3) (pk 9 20 0x52d5b059af2938a197953c67c1f4a31d6ae95515b2aa97827ce51d66282487b9460a33dc6d0d2a064884a82dd6b554fd374364688bc8bc96b52459c3649553c59c518b312aaeb122ce17628c3c92a21e688b330c5e4c887eb322540b4d10d32cd770d324e3f4574f721e4f83656b16752427cb3ab697827cd307f37c628bd8978fe2aa7e9ca13e254c10bdb125acbb8c3167167524ae92a176598aaa5e6c91e21e624618df05793612f2ac618fe2ee30c97af628c7e9ca0bd9cabc86faba524d114f2ba30e5ad492ee29e3126855d2da554a498616d5252f364815bc49c758d31462ec4a86c8bb34434c6ea062cc35a81859d27394688699663d85d8728069b26891a1ca34c6885187f1ad244699ba2b49f24621e3641245f8d10d9254a32e661868860d673943045aceb27c598568b59ba81a5e1060ab1b41565792a6c85b8b30e530c558978c348cd107f1a6569021821a21d63049f60c2061a64fa9e13e16e8f8b356ca190f17b10f5fcb78bdace4fd3b6b443c2ccd30b315a4686b4dd09b1a66093eb58878d91d6524ad94f0b717b59c87ad6978e60a7956bb8c325e5ac5281fcdf1a613e489ba17615a0ab59cbb2544fcb30bb30c5ec5993f4bcd90eb167276368358d912ed384f84fa769f98247ac20bb2cca18a7ace3141b25986898ac281cd736041ca6e8d90c285a05a375817b41427281dcab16e6eb320a118a728289b240aaa21e1231cca19a221e1223426c9960733644797630a5557b051a4e5fd5b61c14e728bd98750c58ccf85db0eb3a9e2861d6b390f5ad610539ca2ec28cdf1433126c8eb0cc96f2f6322b5ab62f6a786bc804c56a4684ceb22b98c8872b32aa8bd85bb0623c394b32aab0a4e1ca3525ccaa9b23ad3f0df0bf30e518eb1b27b8758d10b73746a4b09553650f57553)) (pk 6 10 0x15d17f584b38b3ade16e6e8b785c8a30a9554a4aee59c56c5556747cd308f1fa2ce5bcad9a68385dcbfaba2bab38aeade54c54c59d3b58456cb394b15b2ac3656f0a49b2b09a62ba29255953394f7)))))

set_option maxHeartbeats 0 in
private def part15 : ClosedState 140 279 (0x1040020104000000000000000000000000000000, 0x4100103c0400010000000010000000000000000000) :=
  br 104 (br 64 (br 176 (pk 8 14 0x19613f34cb70eb0a558ca19530e51d69785ba3e5593b0d306c9564ed2330c2bc32c43d072745b4a509720e294b90c715e1e450c579ca20e4e9561ee37d3b39c3ac29455a0e1ce294af0df2cc8f828c5b93b20c37d0715e2765dc41d8321c3acc1a46ce86190713f2bc0d6dfb3a2cc2bd1f6142864ecbb9836745acc1b6a18370dad1c9615790a516615e30d435b4cf059a4e4fc08e47cbf0b1a5e599d619e53c9f9fa2b629293859aa620ea78a7a862f29f98e0ae2fc5994937cf3) (pk 9 16 0x16b2eec6852d6761458d9518d0e7614b90c6c02614cab6a2fe5ecb1862aee61443d7305598a18a5dce70e76156754c1bead8adad669ccd879b065dc1e639d9d16647d9508faee37ec183cd1f655855bc49c9791f1736344bc8fb0a0c74bc3ad1f3cd8b0e49b954c37d6f16b2de598b196f1862de79b1629e54cc597b055977306a998b59c18a63967316b9859c59aa621637d830e75dd6f63458c3cd8b286caa921be156678f30d92dc6155110b35e5dc544eb30a5ed6b0eb15629e67cbd9ceb3839d9558c12ec28b312f19629e429d641c9fb6a19e18e1a637c758c739c3ac6f99e0eb18ead87599ea78838eb14a14a3ad0b0df1d667aa20c71cecaac6d397235a61461443dad5dc5246fb1e0c72ac2948399e19e6fb4e1061ce6fa761852b64fc459d52a26389598527e6f8468ab364f3095aee41c978b597b27650ca78d78d356ce706594a61856ca898e37c234d93cd955bc20e58cab1632a2c193b1510a320ead94b30c2c6638b596349c8f9e6c5af21e650c39d670678eb20e62873ace9586289d0d9295790f31ce27e4e80c89d315b509f0b3286315771932ce50c56cbba9e34e5dd4b0df4ece71b927658ca5a1620e1cea794b30c56ca19090b318a6f8468c5364f30c1b1a5e5495bc2865b9491860eb41c939e6c5ada32a2f63ad4f20e0cf27d3f0df0df2d61bec899e2d637c6c9e61866b4c8b0618609d2146448939c79b2ab7841d3b1072ac24e5593b42c3ac9391f3cd8b0dbb826a4c583cd270cf37c7b8e76741ac59879b160ab6f46f8b73159154d5d)) (pk 9 14 0x84ade0f319433c79922638b782fc5d0a91943898eb685e4c7524a98c589390f2ac678548b39221843eb226a42adad07398e14e68cab67431d790c73526456d58419ea787e8d31d65b55b1795242fc41c41cbb10734c878eb0eb1ca364cf2ad610cf0c33226d4d699d58553234042cd88f8e72a42ce148710f32a4b71bd152598ad81098552436c5f8a90a92dc598e758431a448eb27e32aa60939ca364cf18b0e55b434c72ac2838b68519b27595613f25e47c5449da0e6d8b69e606a614b095339c3cc739124e8109630215acca8b180858d59d530c31ee37c2759d04e84213ae0b2ab781097b0c5986b7810b2aa49851830af1ac1ac6510f1ca3acab19f21639cc70cf21631cd90798e731cc30f306cb4a3287583cd9d3643282d90f27463b0610ac227e50c364b30df1b243c9d0eb1b243cab0b09ce1223650b0738ca6198eb694adc859c9d0a9ac2798a989b33c20e678db11f3cc34c33cd921e6595609b5844b89791f1ce14e39c839e64e8878e51d65596621e18537c6caa60970ca7e859156b096e0313f43ac39c60cdb37c2acfd1e44e88586f96f36cc59b25c8b386ea8612e2166caf20e75e4b3a9221e36439c7998e0b621259cc70c73657916d30a2dae8a92b786389791f3cc274db62c1b26d8c72de62cb909d2e6615530c705b21e3ac6397912e33ab994e1d612e6390f60c62c31d430eb21e31d9d5b56129451)) (br 64 (br 108 (pk 9 16 0x14e6586996e2a65bc4ed6116f2ce54c539462765b9ee0d32ad1f0b74bc32c9182aca717231ca511f25e50c9d9671614fc1d49d8ab10e00a30a9e1613dc9f94e5b81ec31c51aee55aba21e0a11b44197209b284c71532564ecb737c256ca9532ce52c68420c5094a2564b8ea1464ac5bd430a352cab0a1aba28652cab48cc33fc5aca78ada3e29e7f846a7e0eb37ca78ff1614fd5312711a24e558468ab54c4fcb731429e9784ba7e0b325d2732c49c4b8a99662f25852f15325ead8a9a7e6388f8ff29612e3fcdf11f2dc53c5ed2f31cc33cc2ac7986392f08f2764fcff2dc31d6b0628de18e27e9391f3cc2fc478adafe47c56c759165585b9feae8638d314b3fc16656cc74bcc342c166312b5aa218e1066faf21845e431d8957418431cc31be3a8ad91a1961722ccdf04188a18e9788d0c71724b84692f2bca70351962cc4d8b911212e31c8f09b28cc30af1662e46129450c598c4ace1b16f4114115a938208aa487fb9ac68c1811567624a9b0a674292478b5a3e2cd9554448c11a538a791f2ce618619e614e2bc599be1e75bc6387fa9247b0a1860ff2bc8d0c320c30cab2944ec37d630df56da15e41865dcb5a3e59c10e6fb3a3623626f94f6841c961d850df685795842fc2cc55859946418890c30c329c59847956d0830ca32bd5d2546c45cc1754f1b559c4bd9d6241be29c619062bc16e5794a18637c6d16f68437d5b5e46342c659cff2a6c49795540752ce2bc72b12112d086f9a11b56f1a11ca34236aa6ae831242cc71b56d284cf) (br 98 (pk 9 17 0xa592725e6382d9a62ba758638d31772da758838b6ab64382e5a729c1162ccc712343c54ceb0eb16d30ad38eab58758528eb23c1d5070f6bc95d1a72f25742cc8f95b2deb587595d54c2d6a49790a9a1eae8fa07f39452ca99d6539562a255429d5d2a61795bcf71ca17b21eae94f34d3b39c17231c5593b39cb715304888f1f4c703e8a731c16b5e4a72e414e2ad4f54c14e6385f8ab54d5d3ac52c3f8eb0a78dab785688589f14b2ac2ad2f29cc705387d57429d5554ce503f84f98e1ca558b953c29c53cad0fab5860c1d0fa2b4c4802c916855d34ccf13b2a62bc19eb78538cb54c5b9ee19e40c2b4f739448c6788791e28653cbda0e6998618e25c83854c6d56c5dcbc96d3ac24c458a996f0fa22c6594a2b65dc9716f41c7590e2ba56c25c6355b166b78229512baa9a7613e2cc59c9d84b942c68d30b31fc4ac97a1e25e58caa8bb9895744ec4bca121e11aa89552ba3c84b94b2c654458d55184b918d0b93ac5bd4910f55427c4d92b0f62847f095a1e3ad5d54c2b4598930ad14e27c830de14e4b8a10eb16f52c0d6568a539c5544ad5d54c3ad2f1e4544e531ccf0b38b34ec25eb68b3a5634ccf14f2564bd8316b2b62ba2ba3c84f897184cf25e5c8ad88715510f5742ce958fe67aa6619be0a56141f4cf15d56c29e528a70c72ac58cb585593f575533ac4bc9f84bd832d658d270c72b64fc7596b075b0ab1aa60e72cc13e73ab64fc4ac2cd5b27e13e284cf31d6f37cf3) (br 114 (pk 9 14 0x2b62aa9d9530ab09d9be0c67597b39cd309b0a194b0a154c9b294146838ad2ac1be4d856c872c25745595a2e4e731c0975e4a50b939c49c29d792ac2ac568b934d0b15318e2ac59ca18b3ada584ad0b09074ec5581caf65483797227e5ac2a55d42ccb1512ce67cbd89791256c7e8ca8871561ce9d82e95d22405a1b4e756cb91672da32a11f39cb3adaad95a32a39c52c8185698e1ce7b9562a65845e4b6ade42d3b29457434c8714b25e5582b4a34ec26c7e8a515a7ba466182bc6d0df1fc2bc619461c6638c199931217f2c6e0851853af631d5565418e6f8c3675510578da15e1fe59cc328c2fc7f1d610726c4798ebc8a993b2f650cbc8dcb3a0fa11e618df60c26c5f9fe1fa2bc638559d653ac215e1d6538639be19623cc35b41f41b589057b12b391f183312ce8468d333a092478b5a3eca88f8bfa862a65dc5ddd16741743c86a6012259508916b306b3b2232223ee69f56241e44791f6855d1433420d32766c4df15b3a26858767420cc881c95e6855d58430ca595d18327e2ee5ad4b23c60cc88b7b1240aa595b2bab382495b2ce8f85595d06d37c5dcb38b398e61a86b695a03c91e27e4bca329c2962a24d94a6f86f8539463e825e5187b1f42165187b29c6f95e0a728cbf0df189574684790df5b4ad284cf) (pk 9 17 0x2941d53f31c59c27c8592f14e578a989f2162dc9798e678679fe0a799e639862122ac29eae9fe21229c41c7eb120de424ad1091ec31c84a1614e4248d33c43c679071231fe33c838919525685498e619a624e0da41ca31860849520eaca88495665a1e33c578378c33ca29e5ed631670a9574b095a698ad8cf2ba2aa33c28d5b42429467986639ce2b6212638a795b0a7544aeb2a2ac34c55a162ce06d775791c32f2b088f96716b5e45e56129c5dca985e48f2ce5385786d1bd5d16729656c53cb3aba8499e7582792b2ce50c838a190726c1e4a512f29c1bc9504d98d1b423c8f9552c27e8a1a1e11e29ceb0950a704f2564f8da6384f95e418ad89d94e4ac0a63c92b2544aca525c2944acb18c6ab62ceaa95d1b4a10551551bf654bc90910941c578f212b5e46d234234569a60bf3ac29456ceb20e1d65bc6365450c758d312e2563f8af18e6785390712e294294610a52a487057059ac259cada0e9d8b784ac59a76ad8d3ac616b2ce6793b55458c9596b2b62de56d3b5746d39c6344ed6f057ace4ed4b12b2760ae31ccf05799eb3aa219652c9daaa18e18ec186399eb18c18cf1074ed6109da0e2564ec4ac6d33d5d3fcdf)))) (br 70 (br 92 (pk 9 19 0x4ac4ac795e427cb585daaa14318756cb9b0634c2bd6b584034b0aa6f4815c578f2ca8d902db3e1835e45e58d1b40ea3c883b06654eb02d2de554a89b26d819ebb9555e452cb0bd22aaca8d93fc2cc1fcdb10f2744ec6d39c1666f83689f3ac2ec54c4bc56b1a1fcdf02907f156bc89fb2a759b634c2ac978c6897b2a5e5552a26c94e2c654c2a6f489f9673acdf1d115a2dd1f1954bc83854cd91a67f86c8ca9a68591616634c6b434c6fab66d86d8598b39b639cdf555090db19e37c7e8679d610a3f4614d911f58c62d6b65447c3ad2f0d30d937ccf05496337cff0eb1be7384992f30c37c9589f1672c66d8e72de16337c879fea78b786786f9feb1a8631616337cff52d7902bcb725e6d8848d339c5dcdf0df0df39c6d8d7b1a1be36d8354cc586c8d316337cff555890a710b30c30cff0c30ad3fcd905990734c4fc83a066d820e539b6758878539953ace701d66d873ab6d3af20ff5e5613061fe1a639d5b0ff60c30628ac2f48ad875aa239d9537c69) (pk 9 18 0x2b42dca1025cff2a6584ad14230825ccf0f327647cbb1a629e7586e4b78ff55466c9dac29f89f8eb54ca70eb1a6b58144cb07f8ca5d8b096e2a615e25cff183342b095a17e2a2a98ff2840f64d8a113f32c4ec4b97e4e9be1be14aa98ff30c2a6918a9a7e3ac27ea98ff26c0652dc3d9fe29654cf311f2ac17f54ca59fe4d97614a6188580249736c48cff2fc0a21880492216ea981cac21fe4e99605d0a50394fd6d2c27f87f9565687f96715656c3fcbf03930ca122c36c61861956624d081856b52411ec48b19556845553f2b6bc82fdd114f0b730c6f853d7932c4787994ed085293f2b6dcac2548312b5b1650c30c164cf0cf635670ab2161be7f87f9860de23e448b399d284cf5443cc544a4879ac659cff17e0f32ac7f9860af37c2c6d0851956508490c267af21e60f33fc8b0559fe29e7994e2e64fc9d821d673fc22c9d9e66f847d832762acbf0b392e0ab25d772b648cc316733a0c2dc9a133d6125437c37cbf075b062accb0a330c448d08dc8ceb421fe28ac214ab68625513162a2a98da9860927f80f4c35b4892b422c61833d510ff156b69612b4d90d912f54c55869a1613b156658559a673891873956618698569862fc6c9fe5485f87f95336c8582f67f953644d099e509ca0df21e7385d9b619e6e4c19ca1ca508d90619ca10a394a110b1ca36cd92ac25e4fc8fa0634c3ccdf0df39c1a4d927437c0e65999e0ad37c759b61d6738559ca25e19629e759ce488a10e50f3624d954cc5)) (br 52 (br 92 (pk 9 16 0x32667da706fb4eb58e30df07941d6f0df1a631c718698c724e29475ad62ce5ec6d8d318eb79ce15636c34c63a0e276b79fe27e3264bcc4b4e2acb7836d833fc2ace70df1fea1ac60ba1fe1a673a76a587183ad4f25e41cdb18d16360c2fdd11a61a6b79be1be1a68f92f3066186981d59f2de6f8b798673ab629e2b6b5855ae659c2ce216b5b4e20e3fd3b0eb1931d6b5b6a15b4ed9d5e43fca787398625e58c36d870a51fe39d4f0ff37da70e71fe9db120ff6a44ed9d1ed694eab061c63ac34c75a3e41c53cc99852ee58c2de6fab60ae7590739c53c2955b0df2cc6248f9d612f5bd0736d9554438c698a7053a5e14e638818979d631cb736c38c2dc7298e36c699fe1a60753aca739c39431cdb1a61a61a6639ce3067f986aa8838c184fd9562c4fd5306f8c717741d955bc37c83b126d841cdf1a620e6d8698db17737d893221a620e6da762ee2ee41cd31b6559fe087ade1fe69a760df1b6b7b2a73aba0e737c1854f0e71b6b5839dad0ff1b639db50db1ce0ea7fb3abc88586f9fe1fe41cdb0df39d3b0bb1c63ac738d30eb36c48c738db574ab0a7869a765adb513b13b67ccbb5a32e64c5757b0ff61d9d00d1c533a555a70db1be9db0af48618859a630a6f8cf818a3e3fc0c4759be0eb6d54f19f614db60d61) (br 98 (pk 8 12 0x37849d5d1d64bce515d14e41c8f9a60c24bc4fc294df25e306395075bc4bc8f95618753c04d6f2c615a2ace531c5746f8918eb0eb2ad2f191036a76aea7ea99b610734c1ee9d9835bc1ec6c8e52ac25e6daa66185bcbb1d613f54cc713f08349c27eae96354c2cc295852b610e9fade6f8a98938ad98e559b27984890f1661b627c52b4e2da57472a763cc14e5750f1ee182698e52ac6147586fab62de29ebb86f8eb614c4a921ee31a758e519162461aaa2de5ecbb9892feaeaa615214a4587d08b1d62cc87025ade2d658d273cc5e46248b2ac2dc49c56d6f3cd5d31ce7) (br 114 (pk 8 13 0x71831c8b0c757431c9f3fc166638574c71663e9ce37c1f431c2ed833fc6f8558a339cc31932ce2ceee8618ab654685830e71432ce7fa7615630d51055b12a48858a79b618e738610e71b66f8a59770f748cad93b30d6d2b42ac25c838df0ab39c364ff2fc4ec3fcab2ec38cc10e71fe1ee718ad30ca91511510752d6d6af216f3fd5514915325653d512aaca8638bf031a9eca86394f0f730cab5b4a511f20e11e6f89f90710722c544b69be63849ca194b41c978a51c624e698db42c306b185f8c131264414ac8aa2a796d16313b5b4df3fca1) (br 108 (pk 8 14 0x3d8c7274568048ad0ea5484b84196e0a25d84d8751466394a18e1c62c652cbf18e1065b92f22c16e4594e5587f861d7918e4586384e9165b8638b72d652a1614e2ac5987f8df2ec37c5385390614b29ca5059b0a5598e1be47c7f8574df4fc10654a9e5b9e60651d43684784797e2c257425d852ee56c6e98e1e65993a1be10623cb709b3dc2ac23cf331c3dc6f966528b09531464bc4bd0b01511e12ec19fe1fe29c56cc73cc9507992e1360da4a94a14e2fc5188796e47c978ff48c2dcb32a4c30a52b614e38c2b5530ad11629ca998e2ee0b7575532fd3f05397e2c25b8c747c29c2acb708b27e63a5e15d2a65685698e2fcff12f0ff34cc30bba9e50c2b55b10e11e6184d96e2cc13f31cad0a91762cc950b72948316325e4fcad93b0b354cbf37cdb) (pk 9 18 0x1b48785585750f2dcd305591616e16e55aba638a994b1a66f8a98b709f976116b78bf41c23d1f25e29e7f8568c4aa60772dd5d04b13f2ba3fd5322cc736c37c7583a8ad2ba2acc739c1be7e8758a99be5f9e61be3f4638bb0df1763066395a1be3f43f53b2947986d8a998e2ac54c559fe3cca10309a61ce639126185bd4f14f58c2cd530ab5745bd552b62b6b382acff15d4ac7d0ff17e216479162a622cb58b68f35ecad879a566185997752c2fc5b8638498ab53d270b74fc28d2f08b16e29c978584a74fd0b21e11659c25d6f15329e2ac54c56ca32f64592b49c22c54cab0ab4ad0f14f15342c53c56ab62f25b4c295b5aca592b31ce703cce731c10659d5b4bc22ca992b0b395291a1e61845822cab53c619fe718478849662b4ae96113f38ceb15b23e2ba9f93b04791629c29d0708b14e8f9560b32ac4f84e95a08723c5698e0fa5749d89d96629e5689d94eb088788791629e639c6738c18b1b121ce12e558c715a27d4f03e9562ce9daba7f8524b0a1e1568f8b09ce15a42cc705dcab50c18ec1a9e52cff30cd30a92d6554b0825cab5e42cc6105593b5e4b08fa2a64ed5d16727e58ca585b8c7156a78488458a195663aba7f8ae94f0da24453ceb3cc276584a7873aa6878738b6b7229e54d8331cc337458ca58a79670ad56cb194b69c10ead94b5bc59c59ccaa9257553075b4eb084589f16654cb0a762a658417eb08da25e54d8d16f0b6a9e5bd2b05087d166b78770a1166a9ab627ea598e0c71f4b09d67989d94918554460ca5883aa2525672ee15a1b45dd0f18e256a490b99f2eea5ada296b185d93b27eb083f8c7574ff37cc1))))) (br 82 (br 208 (pk 9 16 0x1af31662462d850608cf1b2d794331635ec4884b0ab782f9a90d95ecb98d7ade38cc58b798b6155b0ff1ce316c4ac60cf93a182719be3647586f8eb1b230cc398e1962dc284c70eb065364a711f20e618508d91ca6f9b60a71e431448b3267875a161ce29c36cca8169b361c39d9f54c36c61b160df14e1862ecdb3646e8e53fd77004b0604253ccf0639ce1526e83fcdf0a939c679820c70a133d993947d0df19e2b6738cf9ca3ca3163cc6d90b1864e9b2caade1c63fca998b0e706d9be1b6539b2ca8614d908b36c6e83d8db37c7393ab1aaa1863cc244cf0cf336cf8798cf36470cb997b6142ee6cb2a1a738c364ff0c32e6c58caba219e395990c118e364679a70d96556f55439c284cf0e318331c509861b637c73831ce72a44886f9426284fd0b25e30c7586796f37c5bc1949d9c67398218672838c8b16f37c031024a9142619b2ad8728858ff30442c7f8f2312548739831a777437c25e7f9c33166c83d9ba39da50b79b22163fc6f9821e673b5a1be39c2de979773659519429c6f8c587b3cc18e6c8c13fc042609ce4eac6bc8cc8f31ce1967f8049161be1ce43d430cf54c9d9861fe33c2fd9f10f30c56a9e0fa62c4fca7b4a1962e66f8c195327661aaa34abc85bcc197337cbc8ad95327661b3a72831c972e61961fe619ca548678ad0091ce459221ca0ff1f42b425c738fa678719e6a7839c8b0e729cb9af219e43c5f8e704d8cb31c8792e1fe568a9ae66f81c8e70e731c6f90f30cc10b725e19631c4bcb70cb16e31cf31b633d4f0cb1764ec4bcf31b60b2679be0148ea2f2329526182dc9d8678b74bca99220e4a736561) (br 196 (pk 9 17 0xf096d39462859c290596346359534a33abc9511e15b4c102e9563740c4174ceaa25b4a13641551f5f11512aa5b5e90df32a67431ca4b5a5b5e12a45b422cb69b2448728188b78ff164654d2aa20b2b69820ea1ba4a9521524487f862a9e05d675511b10c71d5550c58bab69b2f68978a992f42c6190f1552da7f8878a9996186424a913e212186bb98e73832ce73ac5bc52553075aa67980f96d177554b18aaaa67f9be1431a9114186b3b6211e50d955240c70b5e903d18ed89955543da7f859ded69c58cbb92762c174c69ad5bd791fd1b60c72dc8594b1756d3641b6c58b6ade1bd645533141222a5910a90b794b6b4915e429648ada6e8ca2ce0fab99950e31fe12759d9d1271af1fea79436557917731629e59ce30d79ce14e6798e1565dcbc9feaa8c68678f35bc1ccff02938caa8818e51d619e3ccdf0b2a5ada1436542156d18a3746545b54b2a6356aab221ba4a95208498e738aa99e32254cc51531fe18e459ba488ca82882c96b6c4d28c59736554907fa9e54425eb3b3a2ee1fe6bd4f655790cf0ff1442c8b78ba2dea483fdc9216a5ada6cba2173674a4833c638a1152728c50e55cd55089152b6b323a21b639d6f16f2f658cff16350c0e731d6f06399e7f98b52c3f430c6fb0a23e6a462d8533aca8c99af18b392b596316f14b276d78b19d6ce89393b3523da3f5c961452c9db4a635795442a44283290913405158cdf186306848da2121670df58c5ddab785ad0e57b45ad991933565e4f69997042eecaba201a14631c6faf20a131d097545d554b9) (br 220 (pk 8 16 0x568ff2c254c0e43e8a4a126389393f0390fe12e5488498e7389fa1632a7f9c604590931ce73ac39c11e4f89512e53904810aaa2d6b08fa2a65aca4a1267820c7399e2aa5b4f31fe0e708497041aa639c584ff2b4df0c708798e718b38adaaa52420d850e35b4b09be61839cc116d654448664c8860ac25b4cf063b3e8588f9b6b586384b99e17e1491e4c739cdf11f2de59c0855116752433c31d5b5842929195b18eb6986728b38aab3215ac89850e75b42aa67867c3f06387eaa9ad644c296d08b2b56b0ad12e54c5b4e70c73fc7984b9526f8ce87f9833322464ecad9536743fda558443c838c75542aa10b0a1ca40c63ada02155408472ada449866e8cf8488a939c0e4bf98337c39c6792e1b661859c0856f634085855241ce6395333a15261aa20e70e56d3140c356ca7b2a3d237c61861362116112184a70890c261b2aaa8288c361436c084c3216b686d84899d54c8583fc4b90f184c3584d9) (pk 9 16 0x638a998a1c63950b07517e15a2f2719822a60ea6398a7386f8bf3fc394628aa873982314a70cb18a3e86da125586083f579179304e51ba6186d8cc8ff55430cb5ada16d30caaaf20ff33ab08ceada161675793942da6398a06155431c7faf23221bece853af2b087f9612f24125858f18d5ad6d3043fc39cbc86398a53909244cf06516b38c54d510c8852675611d50ff634ceaf21be38d6d0db16d31c2f6738eb292a998a0fa1766f8c3374f317919f1563ad550bf0f730ca90ff0b69c6ad95307199e0527faaa2aa53cad9531fea8982ca856d9529215b6556d030b4ab09b20f31e429c6e93a10b3646509d1421e642c5e4e730436c859b271836412f194d95e40b58558c05ac285dcd95e56714b08b1babc8b19bd53d6d3fc56c364b99d93527058d149614ce8328dd1caaaaa601a30642cd918e2a65acb9b2a1cb33c6d8e70e35ccb5b1a14e14e9784b93e1be27c3ac6fa5e6d8718db14e858639ce1b642c73b860df1ceb186faaa7faf25c8638fd18237433e638fd182375c90fd5e4394bc87e84ec6db06cf9bece835873af23064b8738c19b65c8916b41be6e836d830df1d66b5792e5a958437c4bce30cb18e38ce718d2f6316b59733cc38c25cdf3fc5ccb59771c133acaaa20c739c39c42c31ce7654e313f62c37cff5e42e6de8718e71772e66fb4a2d637dad0f367466cd6af2b0832c539ce14f4bce35b45440095bc7964439c37a3c99e18e5ecff5841e42f6caa9e0f2b5ada7287f8ceaf25b45b467cb9af2489ba18e3226d831c4b94e678c89fe17b2ee5ad9554429c25cdf0791566d8718db065256639ce1be7faf20c70df12e31ccf29c53c6f9793fd612e456c5ecbba920c633c7f837cdb1febb89f8ff42d790c6a9e0aebb90b5b4d974451)))) (br 92 (pk 9 15 0xae15634ccf0ca98e7381f9fe1fe39d4b0cf06b39c698739bead8da99d0b59d61beceaf24224ac33d4f2b6caaa20db2dc678678eb32c1ce3598219e1fe33cc70f26f86383f8b71566d90b5cd550e51be1fe6382a66f99e8786f9ce14f31cd3156b08ca8adac2568bd8eb27634c55824e59d6b27c5bd770ab0df43d531a66785595313f5dcff075a1231c53823ccf20e3ac6f179704e757453c3fc6faf20f63fc156a999eae9b21fe13e5dc1b2d697733c5dcff0c739d4f16b52c22c13ed39be1be73ab60cb3ac33c7f8e731c58c5aca998e18e6d8ff1ce6f8458df3655503d9b63fc19e128b59b6a98e70b9aa61fe5dc47d73655a904fa7636ac19775e55d10b18e18e7382dc838e731cdb0a7ac630a5688598e698ce9ca13e5ac50c9da1e34c20cff0c71362dc3f8d336c43c639ce6fac2f48618488d4b4ede86fb0a10705d33c73a9e22c0de1a6284c133cdf0e711f33cc373458c23eb58a153d950cf12f36c5bce701d22c34e609be1854ac60d2f30c61c41cdb01d39c075630da9c6e8839c1d2c6d382ee6399e41d6f53c69cb78bbac6a186f87b2162de73829cc730cc5a96bc83accf06f1ce63839cc734c34cc316718e34cdb0c198e142609be18205aca847cc130c60c60d6337d9d55420e69827c5acc75bc53caab321b23ac6f90f54ccf0df0b3ad62ce9598e19e558a799d2aa6a5950a31a637d3b39c2de8f86f8d91d6a7850d6f41cdb57589) (br 98 (pk 8 12 0x728db0a739c2b663856c8398eae95a0792ac37c9f90731ca90eb06798e738639a6488b795b0e716f33cbbaba1ceaa839d9154cc11b20c70e403ab58738db53c848758db0a49ce6395a3c8108879561b6639520db23c39cc72446cb72022664e48c30910917442a4024916655516f2c60211863caaac08da855ab60c362c69c679855bcccaaa08239d635e4012558bb93b156a982dc55aa60a137c9f3cc34c728d930c2ee638c10bb98e2a6c89422a64899e2f618e2aca917716e2dee092273abad085196f0c752c6f439d8554439d552ba1b62ba73aa60d333c574e73046c8879530e71b66383ac63854d5d2b43901f4c739ca93045ac5e461da753cae8498e752c25e73ade15d39d532442daa78deaa2554ae8aeaa650b2219e10f19e146a98fa2c8d972589) (br 114 (pk 7 12 0x4f91604117e2ac7f8e70e4a7059624186b68738739860a723ccf624625a10ff1ce33c39d89574890a309733c14625ccf0eb39c7f956312065625510e7574891f41a64f853ca19833fc719861c61ce658d32ac32cdb0ab13f29e5f8919867e8858db1fe6c95202d2f2d6814b223222885cdb517366427cadaf2d08599071be20e4bc41c3c94e3126f98e6d8ae8e30144ab2a65399e34c6da163fca1) (br 108 (pk 8 15 0x25e25e23c5f8cb1d66d8f313f2dc16e2b4c70955dcb0850aa66784791f10b3fc28442cc48b0b42568cb33c5ac25c758c723c2b4cb36c4fc679e631638ca986d88faeed085593b17f54c71b125baba0de30429e568a212adc8c20ab4bc2fe28aa618e1fe54cc496e8584b8c71892dcf312f19627e47cb709792e639b6458638508548109427f96e2c207125cc716e0f6166a98a9b125f863989284db0613124bc5845792a30425e638ff284cf37c33c52cff2ce25c0726986392e518b31610c1342ae86f91f1eec48e232a11e2cdb91840971569791f624575a108fa466848b1891b4598598c4aa218b28c2a651b12ae92a4483dc8f8d31fe918b092e3a2368b3036aba4483cc3fca325c449231664a9522da146095084a90dd1c5a127421e558bb98e2464bce314f2aaa985bccf11f5cc47d7715d0e356d790db555a1284c3) (br 110 (pk 8 14 0x871667384593e1c62f27f8c49125b8458959ce3fc01245845aba448392ac3cc25c638f2072624aa8c4ada2766255d224c309f0df0ab574ff01495d31c2cc5749f3fc2da1c8838af0af18e2887389f0f6d0aba678638eb36c2562bc8193b574b698506090318eaeb42618f219e30c18261ada06d6d460861b12ae91256839c513421ceae85f839cc7124910e71961b66385450f1fa31c5540129daf220631d5d684c31e49d0c116d3fc605530665550df03930d5b2c6bc8122638619c62accf0c336c37cf3575a10d318e15631c18e449863686d8f32443ccc1624a1) (pk 9 17 0x2f61225ed532c293853d9516f2ee4ecff2c287849d0933c104568a9b4219623e35eb58d0aba5687230a574d0912021524d08679895742b4a91f41811454914f574aa8a1af22f22f250d5d6842b55b4240e4ad8049fe4ac2a4449662da4798663829d2f16b0638ae43d890a314b31c5ad0f2cea98ada5e18e4fc97a16678878f3216558518a9857af69389596b1612f6a9a1e07f28c2f251a4e2f2554a9a1e54849ccf16754c59d5b06b22c5e43292b1f4c739c39ca99fe15221639c7f92f0094fca312f40c54c4fd0b25e2127398e5b814b39d4f0a14bcc70c71732cea492b08b2c230ab3aa608939d4f43cc338c342625492c62b41fc879c616b0e46855d5841635bcbda9e2ba958b7a8647c2b4b5ab652cc714b12b2ba17ead96b49c56d0715b47c9fa1612a2f65aca49552b62aa56c684891f42acb588f93f42ca594e6382b45088594e6389538c21653ac267859cbb85689715231ce713ea782add11c33065ec33d776855d3fc28c146459562742d6678b7a862de95873ab642ca598e04543c8fb160a198e1cac21955bcbb8bdace18e22c224679835ed4f2967f986698a78a7ad656cb38ae96754c2b50908f1f415a739a609f39ccb1090b593e5dc4fd0b29c5cc5543ead611e59caaa9e42428655abaa999e05753c59caeaa64bc4fc97a16719d616e13e678ff09730c30c4f8cf5cc30c27c5099e13a738ff1b417eb586189f2a6ad84f9274aca585b8a10a15ac12e4fa5652ccf14b3fc2cc5b4ad0f21161c8958cb2a42a54b39cc7143276196544aa94331ca9822d3b5842566399e2aa5b4b089db425dcff43c0ad27ccf0d395a738b70e754c29ce33acdf))))))))))

set_option maxHeartbeats 0 in
private def part16 : ClosedState 140 279 (0x1040020104000000000000000000000000000000, 0x4100103c0400010000000000000000000000000000) :=
  br 76 part14 part15

set_option maxHeartbeats 0 in
private def part17 : ClosedState 140 279 (0x1040020104000000000000000000000000000000, 0x4100103c0400000000000000000000000000000000) :=
  br 112 part13 part16

set_option maxHeartbeats 0 in
private def part18 : ClosedState 140 279 (0x1040020104000000000000000000000000000000, 0x100103c0400000000000000000000000000000000) :=
  br 166 part12 part17

set_option maxHeartbeats 0 in
private def part19 : ClosedState 140 279 (0x1040020104000000000000000000000000000000, 0x103c0400000000000000000000000000000000) :=
  br 160 part9 part18

set_option maxHeartbeats 0 in
private def part20 : ClosedState 140 279 (0x1040020104000000000000000000000000000000, 0x3c0400000000000000000000000000000000) :=
  br 148 part6 part19

set_option maxHeartbeats 0 in
private def part21 : ClosedState 140 279 (0x1040020104000000000000000000000000000000, 0x3c0000000000000000000000000000000000) :=
  br 130 part3 part20

end Mirror279
open Mirror279

set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1.H1 := by
  intro c hc ha
  obtain ⟨F,hF,hq⟩ := hc
  rw [List.mem_singleton] at hF
  subst F
  have hs : ∀ i : ℕ, i < 0 → c (139 - i) = c (139 + i) := by intro i hi; omega
  exact close_prescribed hq (not_goal hs ha) part21
