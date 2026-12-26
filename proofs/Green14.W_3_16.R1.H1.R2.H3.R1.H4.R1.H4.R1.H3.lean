import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-
The central interval 111 to 126 must contain red. Take the innermost
pair containing red, and turn the board around if necessary so that
the left position is red. The endpoints and 110,127 are unchanged
as sets. Eight certificates suffice, with no orientation hypothesis.

The 238-cell checker and compaction argument follow #361492 (11311945),
based on Michael Siebert's lane-parallel propagation. As in #358276,
mask only after combining the red-pair deductions. The window scoring
adapts @para1lel's W(3,15) step-six reduction to progressions of length 16.
-/
namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H3

variable {e : Nat}

/-- Colourings (true = red) on the cells below 238 whose cells below `e` agree with their mirrors. -/
def Sym (e N : Nat) (c : Nat → Bool) : Prop :=
  N = 238 ∧ e ≤ 119 ∧ ∀ x, x < e → c x = c (237 - x)
def Goal (e N : Nat) (c : Nat → Bool) : Prop :=
  (∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 15) * d < N ∧
    ∀ t : Fin 16, t.val ≤ (if b then 2 else 15) → c (a + t.val * d) = b) ∨ ¬ Sym e N c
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
lemma pow_dbl (n : Nat) : 2 ^ (360 * 2 ^ (n + 1)) = 2 ^ (360 * 2 ^ n) * 2 ^ (360 * 2 ^ n) := by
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
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 360 n))
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 360 n = 360 * 2 ^ n := by
  change 360 <<< n = 360 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 360) : tiles n m < 2 ^ (360 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (360 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by rw [Nat.pow_succ]; omega))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 360 * (2 ^ n * 2) = 360 * 2 ^ n + 360 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 360) (hj : j < 2 ^ n) (hx : x < 360) :
    Bit (tiles n m) (360 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 360 * j + x < 360 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 360 * 2 ^ n ≤ 360 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (360 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 360 * j + x - 360 * 2 ^ n = 360 * (j - 2 ^ n) + x by omega]
      exact ih hh
def AtBit (j m x : Nat) : Prop := Bit m (360 * j + x)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 360 → ¬ AtBit j m x
lemma low_lt_360 {N : Nat} (hN : N ≤ 238) : low N < 2 ^ 360 := by
  change (1 <<< N) - 1 < 2 ^ 360
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 238 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 238 < 2 ^ 360 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega
lemma masked_M (N g : Nat) (hN : N ≤ 238) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_360 hN) hj hhi).mp h)
  omega
lemma masked_and_M {N g m : Nat} (hN : N ≤ 238) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2
lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1
lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 238) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN
lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 238) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 122)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (360 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 122)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 360 * j + x - k = 360 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 360 * (j' + 1) + x - k = 360 * j' + (360 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (360 + x - k) (by omega) (by omega) (by omega) hb)
lemma rawR_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 122)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftRight m k) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (360 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp h
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma rawL_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 122)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftLeft m k) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp h
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 360 * j + x - k = 360 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 360 * (j' + 1) + x - k = 360 * j' + (360 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (360 + x - k) (by omega) (by omega) (by omega) hb)
-- Shift by only one common difference at a time. With 122 bits of
-- padding, the adjacent pair and the projected cell stay in one lane.
def force3 (_M d r : Nat) : Nat :=
  let right := Nat.shiftRight r d
  let left := Nat.shiftLeft r d
  -- Compute the paired cells once, then project to both endpoints.
  let pairs := Nat.land r right
  Nat.lor (Nat.lor (Nat.shiftRight pairs d) (Nat.land left right))
    (Nat.shiftLeft pairs (Nat.add d d))
lemma project_pair {i d r : Nat}
    (h : Bit (Nat.shiftLeft (Nat.land r (Nat.shiftRight r d)) (Nat.add d d)) i) :
    Bit (Nat.shiftLeft (Nat.land r (Nat.shiftLeft r d)) d) i := by
  obtain ⟨hi, hp⟩ := bit_up.mp h
  change d + d ≤ i at hi
  obtain ⟨hl, hr⟩ := bit_and.mp hp
  have hright := bit_down.mp hr
  change Bit r (i - (d + d) + d) at hright
  change Bit r (i - (d + d)) at hl
  rw [show i - (d + d) + d = i - d by omega] at hright
  rw [show i - (d + d) = i - d - d by omega] at hl
  exact bit_up.mpr ⟨by omega, bit_and.mpr ⟨hright, bit_up.mpr ⟨by omega, hl⟩⟩⟩
lemma force3_sound {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 122)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 (tiles g (low N)) d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨hx1, hpair⟩ := rawR_at hN hj hx hd' (masked_and_left hmr) h1
      obtain ⟨hr1, hb⟩ := bit_and.mp hpair
      obtain ⟨hx2, hr2⟩ := rawR_at hN hj hx1 hd' hmr hb
      rw [show x + d + d = x + 2 * d by omega] at hx2 hr2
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
    · obtain ⟨ha, hb⟩ := bit_and.mp h2
      obtain ⟨hdx, hr0⟩ := rawL_at hN hj hx hd' hmr ha
      obtain ⟨hx2, hr2⟩ := rawR_at hN hj hx hd' hmr hb
      rw [show x + d = x - d + 2 * d by omega] at hx2 hr2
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
  · obtain ⟨hdx, hpair⟩ := rawL_at hN hj hx hd' (masked_and_left hmr) (project_pair h3)
    obtain ⟨hr1, hb⟩ := bit_and.mp hpair
    obtain ⟨hdx', hr0⟩ := rawL_at hN hj (by omega) hd' hmr hb
    rw [show x - d - d = x - 2 * d by omega] at hr0
    have hx1 : x - d < N := by omega
    rw [show x - d = x - 2 * d + d by omega] at hx1 hr1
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
lemma run_join {N c j g d p q a b} (hN : N ≤ 238) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 122) (hmb : Masked N g b)
    (ha : Run N c j d p a) (hb : Run N c j d q b) :
    Run N c j d (p + q) (Nat.land a (Nat.shiftRight b (p * d))) := by
  intro x hx h
  obtain ⟨ha0, hb0⟩ := bit_and.mp h
  obtain ⟨hpa, hca⟩ := ha x hx ha0
  obtain ⟨hxp, hbb⟩ := rawR_at hN hj hx hpd hmb hb0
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
lemma st15_need {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 16 (shR1 (tiles g (low N)) (7 * d) (shR1 (tiles g (low N)) (8 * d) (tiles g (low N)))) := by
  intro x hx h
  obtain ⟨hx7, h8⟩ := shR1_at hN hj hx (by omega) (masked_shR1 hN) h
  obtain ⟨hx1, _⟩ := shR1_at hN hj hx7 (by omega) (masked_M N g hN) h8
  rw [show x + 7 * d + 8 * d = x + 15 * d by omega] at hx1
  refine ⟨hx1, ?_⟩
  by_contra hno
  push Not at hno
  apply hn; left
  refine ⟨false, x, d, hd, by simpa using hx1, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))
lemma need_left {N : Nat} (hN : N ≤ 238) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 122) (hmr : Masked N g r)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d q r) :
    Need N c j d p (Nat.land st (Nat.shiftRight r (p * d))) := by
  intro x hx h
  obtain ⟨hst, hsr⟩ := bit_and.mp h
  obtain ⟨hx1, t, ht, hct⟩ := hs x hx hst
  obtain ⟨hxp, hrx⟩ := rawR_at hN hj hx hpd hmr hsr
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
lemma need_right {N : Nat} (hN : N ≤ 238) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 122) (hmst : Masked N g st)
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
lemma force2_ok {N : Nat} (hN : N ≤ 238) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 122) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 2 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.land st (Nat.shiftRight b d)) (shL1 (tiles g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := rawR_at hN hj hx hd hmb br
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
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b4 := Nat.land b2 (Nat.shiftRight b2 d2)
  let b8 := Nat.land b4 (Nat.shiftRight b4 d4)
  let st16 := shR1 M (7 * d) (shR1 M (8 * d) M)
  let st8 := Nat.lor (Nat.land st16 (Nat.shiftRight b8 d8)) (shL1 M d8 (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (Nat.shiftRight b4 d4)) (shL1 M d4 (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (Nat.shiftRight b2 d2)) (shL1 M d2 (Nat.land st4 b2))
  Nat.lor (Nat.land st2 (Nat.shiftRight b d)) (shL1 M d (Nat.land st2 b))
lemma force15_sound {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b4 := Nat.land b2 (Nat.shiftRight b2 (2 * d))
  let b8 := Nat.land b4 (Nat.shiftRight b4 (4 * d))
  let st16 := shR1 M (7 * d) (shR1 M (8 * d) M)
  let st8 := Nat.lor (Nat.land st16 (Nat.shiftRight b8 (8 * d))) (shL1 M (8 * d) (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (Nat.shiftRight b4 (4 * d))) (shL1 M (4 * d) (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (Nat.shiftRight b2 (2 * d))) (shL1 M (2 * d) (Nat.land st4 b2))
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
  have h16 : Need N c j d 16 st16 := st15_need hN hj hn hd hd'
  have hm16 : Masked N g st16 := masked_shR1 hN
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
  exact force2_ok hN hj (by omega) hm2 hmb h2 fb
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
def step (_e g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let r0 := Nat.land (s.1) M
  let b := Nat.land (gatherAcc (fun d => force3 M d r0) 118 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  (r, b)
def advance (e g M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance e g M n (step e g M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (360 * 2 ^ g) ∧ s.2 < 2 ^ (360 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step e g (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (360 * 2 ^ g) := tiles_bound g (low_lt_360 hN)
  let r0 := Nat.land (s.1) M
  have fr0 : Fact N c true j r0 := fact_and_left fr
  have hmr0 : Masked N g r0 := masked_and_M hN
  let b := Nat.land (gatherAcc (fun d => force3 M d r0) 118 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 118 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr0 fr0) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 r0
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr0
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) {c : Nat → Bool}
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
lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 238) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (360 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 238) < 2 ^ (360 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (360 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (360 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 238)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 238)) (360 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 238) + tiles n (Nat.shiftLeft 1 238) * 2 ^ (360 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)
def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 238)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))
lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1
lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (360 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (360 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (360 * 2 ^ n)) * 2 ^ (360 * 2 ^ n) := by
  set S := 360 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 238) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 238) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 238)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 238)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 238)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 238)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 238))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 238)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 238))) (tiles n 1)) < 2 ^ S :=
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
lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 360) (hx : x < 2 ^ (360 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 238) := by
      have : 1 ≤ Nat.shiftLeft 1 238 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 238)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 360 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (360 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 360 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (360 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 360 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 360 * j := Nat.mul_le_mul_left 360 (by omega)
      have hle : S ≤ 360 * j + y := by omega
      have hle2 : S ≤ 360 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 360 * j + y - S = 360 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 360 * j + z - S = 360 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'
-- For one difference, find cells in windows with two or three free
-- positions and the remainder blue. Count by doubling the window.
private def fields (u b d : Nat) : Nat × Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b4 := Nat.land b2 (Nat.shiftRight b2 d2)
  let b8 := Nat.land b4 (Nat.shiftRight b4 d4)
  let u2 := Nat.lor (Nat.land u (Nat.shiftRight b d)) (Nat.land b (Nat.shiftRight u d))
  let u4 := Nat.lor (Nat.land u2 (Nat.shiftRight b2 d2)) (Nat.land b2 (Nat.shiftRight u2 d2))
  let u8 := Nat.lor (Nat.land u4 (Nat.shiftRight b4 d4)) (Nat.land b4 (Nat.shiftRight u4 d4))
  let t2 := Nat.land u (Nat.shiftRight u d)
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (Nat.shiftRight b2 d2)) (Nat.land b2 (Nat.shiftRight t2 d2))) (Nat.land u2 (Nat.shiftRight u2 d2))
  let t8 := Nat.lor (Nat.lor (Nat.land t4 (Nat.shiftRight b4 d4)) (Nat.land b4 (Nat.shiftRight t4 d4))) (Nat.land u4 (Nat.shiftRight u4 d4))
  let t16 := Nat.lor (Nat.lor (Nat.land t8 (Nat.shiftRight b8 d8)) (Nat.land b8 (Nat.shiftRight t8 d8))) (Nat.land u8 (Nat.shiftRight u8 d8))
  let v4 := Nat.lor (Nat.land t2 (Nat.shiftRight u2 d2)) (Nat.land u2 (Nat.shiftRight t2 d2))
  let v8 := Nat.lor
    (Nat.lor (Nat.land t4 (Nat.shiftRight u4 d4)) (Nat.land u4 (Nat.shiftRight t4 d4)))
    (Nat.lor (Nat.land v4 (Nat.shiftRight b4 d4)) (Nat.land b4 (Nat.shiftRight v4 d4)))
  let v16 := Nat.lor
    (Nat.lor (Nat.land t8 (Nat.shiftRight u8 d8)) (Nat.land u8 (Nat.shiftRight t8 d8)))
    (Nat.lor (Nat.land v8 (Nat.shiftRight b8 d8)) (Nat.land b8 (Nat.shiftRight v8 d8)))
  let spread := fun x =>
    let p := Nat.lor x (Nat.shiftLeft x d)
    let q := Nat.lor p (Nat.shiftLeft p d2)
    let r := Nat.lor q (Nat.shiftLeft q d4)
    Nat.land u (Nat.lor r (Nat.shiftLeft r d8))
  (spread t16, spread v16)

private def gatherFields (u b : Nat) : Nat → Nat → Nat → Nat → Nat → (Nat × Nat) × Nat × Nat
  | 0, a, c, aa, cc => ((a, c), aa, cc)
  | n + 1, a, c, aa, cc =>
    let w := fields u b (Nat.add n 1)
    gatherFields u b n (Nat.lor a w.1) (Nat.lor c w.2)
      (Nat.lor aa (Nat.land a w.1)) (Nat.lor cc (Nat.land c w.2))

private def prefer (ones M preferred backup : Nat) : Nat :=
  let flags := Nat.land ones (diffuse 8 preferred)
  let nonempty := Nat.sub (Nat.shiftLeft flags 238) flags
  Nat.lor preferred (Nat.land backup (Nat.xor M nonempty))

private def pool (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let both := gatherFields u s.2 15 0 0 0 0
  let ones := tiles g 1
  let m2 := prefer ones M both.2.1 both.1.1
  let m3 := prefer ones M both.2.2 both.1.2
  let best := prefer ones M m2 (prefer ones M m3 u)
  let middle := Nat.land best (tiles g (Nat.shiftLeft (low 122) 58))
  let centre := Nat.land best (tiles g (Nat.shiftLeft (low 74) 82))
  prefer ones M centre (prefer ones M middle best)

def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  firstPerLane g M (Nat.land M (pool g M s))

lemma pickMask_props {N g : Nat} (hN : N ≤ 238) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (360 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let x := Nat.land M (pool g M s)
  have hMlt : M < 2 ^ (360 * 2 ^ g) := tiles_bound g (low_lt_360 hN)
  have hx : x < 2 ^ (360 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  refine ⟨?_, lt_of_le_of_lt Nat.and_le_left hx, ?_⟩
  · intro j w hj hlo hhi h
    exact masked_M N g hN j w hj hlo hhi (bit_and.mp (firstPerLane_sub h)).1
  · intro j y z hj hy hz hby hbz
    exact firstPerLane_uniq (by omega) hx hj hy hz hby hbz

def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 360 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma splitLanes_sound {N g : Nat} (hN : N ≤ 238) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (360 * 2 ^ g)) (h2lt : s.2 < 2 ^ (360 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 360 * 2 ^ g
  have hoff : Nat.shiftLeft 360 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 360 g)) < 2 ^ (360 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 360 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 360 g)) < 2 ^ (360 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 360 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 360 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 360 * k := Nat.mul_le_mul_left 360 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 360 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 360 * k + x - off = 360 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 360 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 360 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 360 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 360 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 360 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 360 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 360 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 360 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (360 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 360 * (j + 2 ^ g) + x - off = 360 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 360 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 360 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (360 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 360 * (j + 2 ^ g) + x - off = 360 * j + x by rw [Nat.mul_add]; omega]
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

-- Store a pivot in seven bits for cells 63 through 174. The other
-- sixteen tags consume three more bits for one of the two ends.
def splitCell (a : Nat) : Nat :=
  let tag := Nat.land (Nat.shiftRight a 1) 127
  match Nat.ble 112 tag with
  | false => Nat.add tag 63
  | true =>
    let pos := Nat.add (Nat.shiftLeft (Nat.sub tag 112) 3) (Nat.land (Nat.shiftRight a 8) 7)
    match Nat.ble 63 pos with
    | false => pos
    | true => Nat.add pos 112
def nextCode (a : Nat) : Nat :=
  match Nat.ble 224 (Nat.land a 255) with
  | false => Nat.shiftRight a 8
  | true => Nat.shiftRight a 11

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
      let p := splitCell code
      let bit := Nat.shiftLeft 1 p
      let l := collect h (nextCode code) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 360 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩
lemma collect_cover {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} :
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
      let p := splitCell code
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
      let l := collect h (nextCode code) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (nextCode code) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 360 * j + x < 360 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 360 * j + x < 360 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 360 * l.size ≤ 360 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 360 * (l.size + j) + x - 360 * l.size = 360 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 360 * l.size ≤ 360 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 360 * (l.size + j) + x - 360 * l.size = 360 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩
def ClosedState (e N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal e N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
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
      -- A full block already has its lanes in consecutive order.
      match Nat.beq a (tiles (g + 1) 1) with
      | true => ⟨Nat.shiftLeft 1 (g + 1), s.1, s.2⟩
      | false =>
        -- A partial two-lane block has just one live lane. Move it
        -- directly instead of recursively splitting and joining it.
        match Nat.beq g 0 with
        | true =>
          match Nat.beq a 1 with
          | true => ⟨1, s.1, s.2⟩
          | false =>
            match Nat.beq a (Nat.shiftLeft 1 360) with
            | true => ⟨1, Nat.shiftRight s.1 360, Nat.shiftRight s.2 360⟩
            | false => ⟨2, s.1, s.2⟩
        | false =>
          let off := Nat.shiftLeft 360 g
          let keep := low off
          let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
          let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
          ⟨Nat.add l.count r.count, joinBits (Nat.mul 360 l.count) l.red r.red,
            joinBits (Nat.mul 360 l.count) l.blue r.blue⟩

private lemma nonzero_mask {a i : Nat} (h : Bit a i) : Nat.beq a 0 = false := by
  cases e : Nat.beq a 0 with
  | false => rfl
  | true =>
    have hz := Nat.beq_eq.mp e
    simp [hz, Bit] at h

private lemma compact_cover {c : Nat → Bool} :
    ∀ (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → Bit a (360 * j) →
      Fact 238 c true j s.1 → Fact 238 c false j s.2 →
      ∃ k < (compact g a s).count, Fact 238 c true k (compact g a s).red ∧
        Fact 238 c false k (compact g a s).blue := by
  intro g
  induction g with
  | zero =>
    intro a s j hj ha hr hb
    rw [compact, nonzero_mask ha]
    exact ⟨j, by simpa using hj, hr, hb⟩
  | succ g ih =>
    intro a s j hj ha hr hb
    let off := Nat.shiftLeft 360 g
    let keep := low off
    let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
    let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
    have hoff : off = 360 * 2 ^ g := tiles_shift_eq g
    rw [compact, nonzero_mask ha]
    cases hfull : Nat.beq a (tiles (g + 1) 1)
    case true =>
      refine ⟨j, ?_, hr, hb⟩
      change j < (1 : Nat) <<< (g + 1)
      simpa only [Nat.shiftLeft_eq, one_mul] using hj
    cases hg : Nat.beq g 0
    case true =>
      have hzero := Nat.beq_eq.mp hg
      subst g
      change j < 2 at hj
      cases hleft : Nat.beq a 1
      case true =>
        have he := Nat.beq_eq.mp hleft
        rw [he] at ha
        have hj0 : j = 0 := by
          rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
          · rfl
          · exact False.elim ((by unfold Bit; decide : ¬ Bit 1 (360 * 1)) ha)
        subst j
        exact ⟨0, Nat.zero_lt_one, hr, hb⟩
      cases hright : Nat.beq a (Nat.shiftLeft 1 360)
      case false => exact ⟨j, hj, hr, hb⟩
      have he := Nat.beq_eq.mp hright
      rw [he] at ha
      have hj1 : j = 1 := by have := (bit_up.mp ha).1; omega
      subst j
      have shift {v : Bool} {m : Nat} (h : Fact 238 c v 1 m) :
          Fact 238 c v 0 (Nat.shiftRight m 360) := by
        intro x hx hh
        exact h x hx (by simpa [AtBit, Nat.add_comm] using bit_down.mp hh)
      exact ⟨0, Nat.zero_lt_one, shift hr, shift hb⟩
    change ∃ k < l.count + r.count, Fact 238 c true k (joinBits (360*l.count) l.red r.red) ∧
      Fact 238 c false k (joinBits (360*l.count) l.blue r.blue)
    by_cases hleft : j < 2 ^ g
    · have ha' : Bit (Nat.land a keep) (360*j) := bit_and.mpr ⟨ha, bit_low.mpr (by omega)⟩
      obtain ⟨k,hk,hfr,hfb⟩ :=
        ih _ (Nat.land s.1 keep, Nat.land s.2 keep) j hleft ha' (fact_and_left hr) (fact_and_left hb)
      change k < l.count at hk
      refine ⟨k, by omega, ?_, ?_⟩
      · intro x hx h
        exact hfr x hx ((join_lo (by omega : 360*k+x < 360*l.count)).mp h)
      · intro x hx h
        exact hfb x hx ((join_lo (by omega : 360*k+x < 360*l.count)).mp h)
    · let j' := j - 2 ^ g
      have hj' : j' < 2 ^ g := by
        rw [Nat.pow_succ] at hj
        dsimp [j']
        omega
      have hshift (x : Nat) : 360*j' + x + off = 360*j + x := by
        dsimp [j']
        omega
      have ha' : Bit (Nat.shiftRight a off) (360*j') :=
        bit_down.mpr (by simpa only [Nat.add_zero] using (hshift 0).symm ▸ ha)
      have shiftFact {v : Bool} {m : Nat} (hf : Fact 238 c v j m) :
          Fact 238 c v j' (Nat.shiftRight m off) := by
        intro x hx h
        have hx' := bit_down.mp h
        change Bit m (360*j'+x+off) at hx'
        rw [hshift] at hx'
        exact hf x hx hx'
      obtain ⟨k,hk,hfr,hfb⟩ := ih _ (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off) j' hj' ha'
        (shiftFact hr) (shiftFact hb)
      change k < r.count at hk
      refine ⟨l.count+k, by omega, ?_, ?_⟩
      · intro x hx h
        have hc := (join_hi (by omega : 360*l.count ≤ 360*(l.count+k)+x)).mp h
        exact hfr x hx (by
          change Bit r.red (360*(l.count+k)+x-360*l.count) at hc
          rwa [show 360*(l.count+k)+x-360*l.count = 360*k+x by omega] at hc)
      · intro x hx h
        have hc := (join_hi (by omega : 360*l.count ≤ 360*(l.count+k)+x)).mp h
        exact hfb x hx (by
          change Bit r.blue (360*(l.count+k)+x-360*l.count) at hc
          rwa [show 360*(l.count+k)+x-360*l.count = 360*k+x by omega] at hc)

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

private def active (g n : Nat) : Nat := Nat.land (tiles g 1) (low (Nat.mul 360 n))

private lemma active_bit {g n j : Nat} (hj : j < 2 ^ g) (hn : j < n) :
    Bit (active g n) (360*j) := by
  refine bit_and.mpr ⟨?_, bit_low.mpr (Nat.mul_lt_mul_of_pos_left hn (by decide : 0 < 360))⟩
  exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 360)).mpr
    (by simp [Bit] : Bit 1 0)

private def unresolved (a : Nat) (s : Nat × Nat) : Nat :=
  Nat.land a (Nat.xor a (diffuse 8 (Nat.land s.1 s.2)))

private lemma unresolved_bit {g j c a s} (hj : j < 2 ^ g) (hs : StateOk 238 g j c s)
    (ha : Bit a (360 * j)) : Bit (unresolved a s) (360 * j) := by
  apply bit_and.mpr
  refine ⟨ha, ?_⟩
  unfold Bit
  rw [testBit_xor', show a.testBit (360 * j) = true from ha]
  cases eq : (diffuse 8 (Nat.land s.1 s.2)).testBit (360 * j) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨x, hx, hb⟩ := (diffuse_bit 8 (Nat.land s.1 s.2) (360 * j)).mp eq
    obtain ⟨hr, hb⟩ := bit_and.mp hb
    have hlt : x < 238 := by
      by_contra! h
      exact hs.2.2.1 j x hj h (by omega) hr
    exact Bool.noConfusion ((hs.1 x hlt hr).symm.trans (hs.2.1 x hlt hb))

private def clipped (g : Nat) (r b : Nat) : Nat × Nat :=
  let M := tiles g (low 238)
  (Nat.land r M, Nat.land b M)

private lemma clip_sound {c : Nat → Bool} {g j r b : Nat}
    (hr : Fact 238 c true j r) (hb : Fact 238 c false j b) :
    StateOk 238 g j c (clipped g r b) := by
  have hM := tiles_bound g (low_lt_360 (by decide : 238 ≤ 238))
  exact ⟨fact_and_left hr, fact_and_left hb, masked_and_M (by decide),
    masked_and_M (by decide), land_lt_of_lt hM, land_lt_of_lt hM⟩

-- After a split put the two live prefixes next to each other. This
-- keeps the large natural numbers in the next propagation round short.
private def packSplit (g n x : Nat) : Nat :=
  let lim := Nat.mul 360 n
  joinBits lim x (Nat.land (Nat.shiftRight x (Nat.shiftLeft 360 g)) (low lim))

private lemma packSplit_sound {c : Nat → Bool} {v : Bool} {g n k j x : Nat}
    (hk : k < n) (hj : j = k ∨ j = k + 2 ^ g) (hf : Fact 238 c v j x) :
    Fact 238 c v (if j = k then k else k+n) (packSplit g n x) := by
  intro i hi h
  unfold packSplit at h
  rcases hj with rfl | rfl
  · simp only [if_true] at h
    exact hf i hi ((join_lo (by omega : 360*j+i < 360*n)).mp h)
  · have hn : k + 2 ^ g ≠ k := by have := Nat.two_pow_pos g; omega
    simp only [if_neg hn] at h
    have hb := bit_down.mp (bit_and.mp ((join_hi (by omega : 360*n ≤ 360*(k+n)+i)).mp h)).1
    change Bit x (360*(k+n)+i-360*n + Nat.shiftLeft 360 g) at hb
    rw [tiles_shift_eq, show 360*(k+n)+i-360*n + 360*2^g = 360*(k+2^g)+i by omega] at hb
    exact hf i hi hb

private def trail : List Nat → Nat → Nat → (Nat × Nat) → Bool
  | [], g, a, s => Nat.beq (unresolved a (advance 0 g (tiles g (low 238)) 3 s)) 0
  | fuel :: tail, g, a, s =>
    let t := advance 0 g (tiles g (low 238)) fuel s
    let a' := unresolved a t
    match Nat.beq a' 0 with
    | true => true
    | false =>
      let z := compact g a' t
      let g' := width z.count
      let s' := clipped g' z.red z.blue
      match tail with
      | [] => trail tail g' (active g' z.count) s'
      | _ :: _ =>
        let sp := splitLanes g' (tiles g' (low 238)) s'
        trail tail (Nat.add g' 1) (active (Nat.add g' 1) (Nat.add z.count z.count))
          (clipped (Nat.add g' 1) (packSplit g' z.count sp.1) (packSplit g' z.count sp.2))

private lemma trail_sound {c : Nat → Bool} (hn : ¬ Goal 0 238 c) :
    ∀ (rounds : List Nat) (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → StateOk 238 g j c s → Bit a (360 * j) →
      trail rounds g a s = true → False := by
  intro rounds
  induction rounds with
  | nil =>
    intro g a s j hj hs ha h
    have ht := advance_sound (by decide) hj hn 3 s hs
    rw [trail, nonzero_mask (unresolved_bit hj ht ha)] at h
    contradiction
  | cons fuel rounds ih =>
    intro g a s j hj hs ha h
    let t := advance 0 g (tiles g (low 238)) fuel s
    let a' := unresolved a t
    let z := compact g a' t
    let g' := width z.count
    have ht : StateOk 238 g j c t := advance_sound (by decide) hj hn fuel s hs
    have ha' : Bit a' (360 * j) := unresolved_bit hj ht ha
    obtain ⟨k, hk, hfr, hfb⟩ := compact_cover g a' t j hj ha' ht.1 ht.2.1
    change k < z.count at hk
    have hw : z.count ≤ 2 ^ g' := width_ge z.count
    have hk' : k < 2 ^ g' := lt_of_lt_of_le hk hw
    have hclip : StateOk 238 g' k c (clipped g' z.red z.blue) := clip_sound hfr hfb
    change (match Nat.beq a' 0 with | true => true | false => _) = true at h
    rw [nonzero_mask ha'] at h
    cases rounds with
    | nil => exact ih _ _ _ k hk' hclip (active_bit hk' hk) h
    | cons f fs =>
      obtain ⟨j', hj', _, hsp⟩ :=
        splitLanes_sound (by decide) hk' hclip hclip.2.2.1 hclip.2.2.2.1
          hclip.2.2.2.2.1 hclip.2.2.2.2.2
      let l := if j' = k then k else k+z.count
      have hl : l < z.count + z.count := by unfold l; split <;> omega
      have hg : l < 2 ^ (g'+1) := by rw [Nat.pow_succ]; omega
      exact ih _ _ _ l hg (clip_sound (packSplit_sound hk hj' hsp.1)
        (packSplit_sound hk hj' hsp.2.1)) (active_bit hg hl) h

private def rejectFast (g h code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add h 1) code s
  (Nat.ble z.size (Nat.shiftLeft 1 g)) &&
    trail [3, 2, 2, 2, 3, 3, 3, 3, 2] g (active g z.size) (clipped g z.red z.blue)

private lemma rejectFast_sound {g h code : Nat} {s : Nat × Nat}
    (hchk : rejectFast g h code s = true) : ClosedState 0 238 s := by
  intro c hn fr fb
  obtain ⟨hz, htrail⟩ := Bool.and_eq_true_iff.mp hchk
  let z := collect (h + 1) code s
  have hsize : z.size ≤ 2 ^ g := by
    have hshift : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hz
    simpa [Nat.shiftLeft_eq] using hshift
  obtain ⟨_, j, hj, hfr, hfb⟩ :=
    collect_cover (by decide : 238 ≤ 238) (h+1) code s fr fb
  change j < z.size at hj
  have hj' : j < 2 ^ g := lt_of_lt_of_le hj hsize
  exact trail_sound hn [3, 2, 2, 2, 3, 3, 3, 3, 2] _ _ _ j hj' (clip_sound hfr hfb) (active_bit hj' hj) htrail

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


lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : rejectFast g h c s = true := by decide +kernel) : ClosedState 0 238 s :=
  rejectFast_sound hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e 238 s :=
  branch p h1 h2

/-- Bit mask of the cells of `F` with colour `v`. -/
def maskOf (v : Bool) : List (Nat × Bool) → Nat
  | [] => 0
  | q :: F => if q.2 = v then Nat.lor (Nat.shiftLeft 1 q.1) (maskOf v F) else maskOf v F

private lemma mask_fact {f : Nat → Bool} (v : Bool) : ∀ F : List (Nat × Bool),
    (∀ q ∈ F, f q.1 = q.2) → Fact 238 f v 0 (maskOf v F)
  | [], _ => by
    intro x _ h
    simp [maskOf, AtBit, Bit] at h
  | q :: F, hF => by
    have ih := mask_fact v F (fun r hr => hF r (List.mem_cons_of_mem _ hr))
    unfold maskOf
    split
    · rename_i hv
      refine fact_or ?_ ih
      intro x _ h
      have h' : Bit (Nat.shiftLeft 1 q.1) x := by simpa [AtBit] using h
      obtain ⟨hle, hb1⟩ := bit_up.mp h'
      have hx : x - q.1 = 0 := by
        cases hd : x - q.1 with
        | zero => rfl
        | succ m =>
          have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
          simp [Nat.testBit_succ] at hb1'
      rw [show x = q.1 by omega]
      exact (hF q List.mem_cons_self).trans hv
    · exact ih

/-- A closed state excludes every avoiding board with the listed cells. -/
private theorem use {c : Nat → Bool} {R B : Nat} (F : List (Nat × Bool))
    (hcl : ClosedState 0 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (hr : ∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true)
    (hb : ∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false)
    (hF : ∀ q ∈ F, c q.1 = q.2) : False := by
  have hn : ¬ Goal 0 238 c := by
    rintro (⟨b, a, d, hd, hbd, hap⟩ | hns)
    · cases b with
      | true =>
        simp only [if_true] at hbd hap
        exact hr a d hd hbd (fun t => hap ⟨t.val, by omega⟩ (by change t.val ≤ 2; omega))
      | false =>
        simp only [Bool.false_eq_true, if_false] at hbd hap
        exact hb a d hd hbd (fun t => hap t (by omega))
    · exact hns ⟨rfl, by decide, fun x hx => absurd hx (Nat.not_lt_zero x)⟩
  subst hR hB
  exact hcl c hn (mask_fact true F hF) (mask_fact false F hF)


private lemma turn {c : ℕ → Bool} {n : ℕ} {v : Bool}
    (avoid : ∀ a d : ℕ, 0 < d → a + n * d < 238 → ¬ ∀ t : Fin (n+1), c (a + t.val * d) = v) :
    ∀ a d : ℕ, 0 < d → a + n * d < 238 → ¬ ∀ t : Fin (n+1), c (237 - (a + t.val * d)) = v := by
  intro a d hd htop hp
  apply avoid (237 - (a + n*d)) d hd (by omega)
  intro t
  have h := hp ⟨n - t.val, by omega⟩
  change c (237 - (a + (n - t.val)*d)) = v at h
  have hle := Nat.mul_le_mul_right d (show t.val ≤ n by omega)
  rw [Nat.sub_mul, show 237 - (a + (n*d - t.val*d)) = 237 - (a + n*d) + t.val*d by omega] at h
  exact h

private def cells (i : Nat) : List (Nat × Bool) :=
  [(0,true), (237,true), (110,true), (127,true), (118-i,true)] ++
  (List.range i).flatMap fun j => [(118-j,false), (119+j,false)]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem bundle0 :
    ClosedState 0 238 (0x200000000000000000000000000080404000000000000000000000000001, 0x0) ∧
    ClosedState 0 238 (0x200000000000000000000000000080204000000000000000000000000001, 0xc00000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000000080104000000000000000000000000001, 0x1e00000000000000000000000000000) :=
  ⟨(br 120
(br 74
(br 142
(k 8 14 0x4a540a024e5766a0d49b9939570360706894c15b959c8dd640d8a6fcdb95598260d9b8bcdae66598277e46f61ec1335bf3f7d49661f822ed3666232fd662537b70da1a34ff99b77ea9370cc4c3725ad4d03a524eb2fc0cbad2e072f0e49eac91b0540cdc0d84ebc9c1c8e50e562f9c3556e089cad241de13074acd1568af7e42ed9e4269b8bcd5c7abe71f4ae230c446567b40da681a292b36c8f040d9a93a886e251241d371381a5e3650964ae039789c2c3de250c8dc0e06134dc6d0d33314ad5bbaac4ad044f334c7383649bb00426f604d3439e6c492095af337b82d7589239dda0582fc32b9753)
(br 138
(k 7 15 0x32ca68b04cacc322d83b6dee3bc3f02c7e425927689826532c84a4d3cefd63969eeb0944d1f908143f752cce99ea2d8ac5b11841752bdd635f6c779bbd3b43fdb45ce95e60ed4ed2e536260ed2d82cdcdb231052a5605a98f13555e4dd9b4cb34edcb32d36598f1db072dcb7698fa9b9f3bbcc624443363eebed992d78b1b02ca18b099169bb32f)
(br 150
(k 8 15 0x108245b9187c1f6ef09998f61ed4ddb9886621354d0940d3ed3309921168ef09416ae071f01dad2361494624e0d8ccad040738ef0192912250d988610db68946102ad8693d44d1de268f1136ec4c211286c065ed3eb13073f0ac25024b256ae098ac779160b26d3a563c49b6593b76c1d1cad17e6a471ecc6747ce4711c44ad27a116c2736189853b32a2275b40e36c7782c7b071f08cc40b250956a56720ef06a360309ab84a030d9f8a11b5b04c7ce9b1ea5e8e6f886b825606aed62018355c5b1b03a4a1589075840b392749)
(k 9 14 0x1b615efb5c9dacb6ddf826492768bc76f7cdbbf04c99dbd7285962f3bf274aadbd77bbb2754250ab75ca10d49c5f15e65e27fbe5085e29d737c97befe5942286b45531d4a775c26d29bdcbdd7a14eefe182f2f348d6892550fc5e9b526b8be843f61cedfc585504cfca776d319657a95883c6e76c1ea5ea541f67e49d507ab4c3cc1f7b7822f3cb175a984d137bbf0b15ee5e2f70f35e61b094495e64ed3709226bc6ec2f0f15de5b4c4f5b1dbdf9b00c9da39c9dab66eb1304c3bd7294a0efbb16442f64ed5b3653ad314eee6c1c47dda2490a3f428ddbd841bb3f37324ae3d978f93b4cd5ded857950e6643f9d7b0fd3ab656aa62f5c5d65b6ed12af65b2ee6c1c8b379dd9bdf9b64ed2def700c5f3165e6da76b5c994d9bdd8ad032b4a796db572ed363c77ecc1de54a867693b72c9db760df6c6c1ea164f51533e6768a7bbc26564e89d1e33b44e8f55d654a476c53137b09b766eb66744d2a83e579d0da47cd2f79b644472bce8e51ea5d83d71451bda4ed5d9ab779ed154573526e08bdabac21136ef539b284a54ebd9b3962093a3c56cc19bb3b7))))
(br 88
(k 9 17 0x1d1312a693e9923a726c2320d38dc6d760c83a1204d34a40b418529caaa94289a9bad29d8cddaad176bd90a1ea2f6a6e08b9f5edc6c5d21d40a9bbb44d12d6a14a5468ab8202a375edc5daddaf6121182c0bdd626eef2d08ec20ca086eb2218874ebb55992108c17cb8794e10c7f2cddfb73b411a0f76b7c230758728f560b5edc6c53b2d648a760d96e265b89d54ad5b92dd83e9929ef88014dc129e5422279b1342289def04c240f2a8643e0a2688c05ecd409014164d82d649da6085ab9c8dc6d9bb66d5cbfdd66ed5786b3b45516eefa7472bd3e8621b75836bdfbb41613a7c3e63106ef6b269f77a0958afc703caa1d8f913bbe9c5fa6edcc76efa75ce4f9ec4e94d44db8167bc707c26428b5147b10aad3aeb2b45d6ddf4e6ed15cf8562085d79bbe6d5c551ed149cbb376a76cf9bb417366e1a0f73cc461785cf80b5715cbb77593cc50e3e5a1d7932228011f9db9626905ec6121504ac452685d383522e5cb93e5beeb1433e27572bc354da717cd8181b07bedb4c2b17e5cb8569d21b21aeebcbb0dc192eb71796e36bb9b3f)
(br 95
(br 85
(k 7 11 0x9512d6acc9f06c78a68a94d2150f64b74c964955a9098e5e4aad724a9236d6b624852d50a5656a1494ad428f8c5d4990d52b4234e7e14750ea561b8530eb41c42a1a6992634e638776e0d8be9c9956838f63127bb)
(br 160
(k 7 12 0x128841d90ba8429a14477954570a1b6bd8eb55d9a89a109d69e24852a98e27ab154d785a98b0aa925332cac2b3597315522c454c75a978d0f89eca759a995eb5ad3655f0b2a1084a310b07782c066e14d6e72512b1530aad2f1442a761d8625653279f)
(br 175
(k 8 13 0x62c28aa62a66147542daee98a3cca93f0a42a66d474252284a45bd24a8ee689b754aa14973d9ade94266cc9143de3b4c7bcd9529ca162cfc28690a00e76bf30fd788a68a5dea8a6859f6d04a7e12aa57a924abd81d9f854d01a7c415491f995f3eda0f8cfc289a4283516a4d353dad68951527d7eaf285977c427178f1572ccb559979ab3e3f15ad6e283e32c96f88f38a1e29a04b5b5e97898d)
(br 40
(k 8 14 0xeccab59eb8567b22d38578e0f34ccb83e2bb71424f3e65a6d7632d7b978879d3856999703c71da63dddcf936cb1b51afdc1f1ea53b75e60f89c6ed1bbde0da14441b1ec7c541f1383bcac24b3539a7560dcf83ae534d762be5856271e61587e76996b3630bdec2b138567b2fab1d20181c160382c74251b8880e2ef2f1502b3e3631a2d9657bac2da14dc073f1d8f635214f62a5e0fd0a6e059881c6c8b06e9c3fb14495df83f2b16c864d958392fbbcb74b8f93e5da4ed049ba5c97071bdb)
(br 25
(k 8 14 0x128ef21412860bbc850c4ac29b81521470b18d3642936f6160e50e6ac8d7b1de5e28a14b13f0587e21dda1fced2b16c251de4ed2d98c166e10a395ecb077ddaad3b4215485a18b60b31978429da4bb195838253f14e4a76288847e57bbc5eb069529a57839081de0b3da0380e7b1debbd3b5148b2ef511ece42690944241a94f1485d92b6c4547c491f84a1f7b318257b0b1367e493b2ec391e67b01ead4c12d797a5ec2d3959386e1ba144eae3182a6e509381c3daae428fc3f624a15454150fd8979161295cad15c50842b6236eca182b6d00a4e1290c285e8b4e428dc212f26c5e7e9a5b84a99094fe6c279da10a142c434ce584e952b7503)
(br 10
(k 9 16 0x159ec64fd62ed9da299d89c6c1ed1f0f636077908f8364e1097aef0d4491bbde2a276958f63e0ef375959ef214f6535de15def110323bcb71b95ebbd4e571b0c61debbc365e5386d3b4ac375b90a9a0ef571f0d13b42a0c8de346c3b4eb0d93ae7687e511de560ef2f0ac364e0e90ed4ed1f0908f3acc64baad7635676e5a194c9d6b64eb1b10ab504485bdb5e3c49bdb29d2e3f1ab2de387f96560e0f34c83f6e129b5249f53c281f3da494eb7b31c0e2f1bea1e68b27d5c34564fa98219da0fded2ec778bad778bac4e0e6596e5e2763d93842c61be38b2bda7b9f9fb3845ee6e70f59da578f7764e5bb2ccbbb3b35e7c1f1b95ebad2e478bdf21283e4210c28ac4915bd8375de1a3a4219091c562fdd60d88ef61d94e370a53bf0b02c1de9da0b1f0841fc9234657b4b63627064621092914b70d3b27584a76108d9f96e42af41e78e2ae583cd576f4e108695eef)
(br 205
(k 9 17 0xb650af691c2c0e9ef276876f683b7bc0c0dc28fb6769341b312deef042fb40b0f9ef09c8b7b45324def071d421550fcd4551a876142403a9b2c957b4c89a8d85111547b1adef0d50a3a1aa16f4254d26d429f8d094861f04d68a84a352857aaa18a2845ad6d284cb50e2c683e2529d759543a2b850d0bbc6cbda470b0741f0ea68533b47e060946ca71d3758587f7783a355ed084f78a649bde0e3aa149924a155407189a8487e0701c6b9626a35ecb59929e1444b15e91ec6b7bc911e65474a14d14c92851ade8429f8d11d6645e39236e45dfa7eb4567284ed07019f82242b544a29188585ce420e86025738725b5de0e84bbbd5c9dadde0e3600da15de1642eef3b03485a70765c51472a48642bed0683958063de2aa487e4a27d54fb516560598938bc499b355936914caaedc2690cb93b4bd5bacc7b812b942b068e91af526becaf3a71fbd60af2b66256cd76bc4994a912438b2ad067bbb0bc87678e4580f577e0f5286cc1b8326577576e2a894059086c5e864f169b2c7e9c212482a31359700c8d2d8d8bc1de761b8c49e7d7687e512d4f2a9392f7a348a5e0f86c1f0718ab8568de2936ad1e246ab6f8a684a8d4a87d48adb12214dc9525159a6851f18ba95ab75588a85a915664354dace7eec5ebbd4ed2f5960e0eaf6141f4da70527d5a4c97aad5e650df1572f7641d5c92f7a50d6ba92a750761485adb1153564cdb91a759789254b5a12b41b0a5692b7a21e5ced06c43cb07a719)
(k 9 18 0x2a48ba94e35b52665427d63aaaa1f8d49118ccba92e8a3db55332a4fade14a91e522ea3a916d4db5bc2ded1d56e659a914d54ccadefdd1d42148ca94f0a44ac54f6a3c914aa2ab4ed41e6999529e1774b16293f0a3aafd136b7d47424af991714c5952549f0458ac7a7dd850d0b17e255ef952b1cb2a5636fba2993e6a58a4e294e54b167e1442d3a24af18cd952b9974fea996a128615ab6ada3684eaa851d4755d9aa54af4ac2ab9764dcabd94253b1576aa4db69429775428f28595d502a7e7b1554c9285b1bd0f6914ea50e28f77a3dca952a1854d29cddf22990bc4bba43ccda45321ed12ee93fa5aaecbbdf29d3fa75657a2cb3548eac74254cfa675c248d82a863b26d423e2b530ea7e64d7a84489adea149c795acad69924dde83657a550cc95ea68f12b4afa92bd256b124294250a15fc8d95a5beef089f9224942ab6f4b556b1d88121f17f1327f9de93d4af97599676e7e489f51246a3f1ad63c58d))))))))
(br 137
(k 9 15 0xaf0895f324c84956311082764afb914c9b3f192ac7bd702aa63f2b9786b3e1f8741a425795eb31aea95f325e93a7f824facc8669a453a53e08c94e56a6ea725782a0d1597a6b822bc86b42bc750c76084742a8f322cc840dc1054fe6433257acf54fd84578b4e43b1c9094e16a381a59929cbd8753916cc97a599b84a8f5a0bd36725eabcecd564210f6bf49f89421a215313ea617814ac43826781b822f150abd7b8e628b6d664315e8d7bd7b2f5a25edacc85607dee0809a7853529d7a5ecc8438259c2a1982230ae641310c2a392e589b69bfc7fcccf57a5cc1b37d06c769627b2533d637e7eaa5c83d49b1359a7e745fcf85f679a0b48c6a37c76984659978366227d7693f366a1569d667d0c43c8704668685b0d391825e0786ce4c12d03cd404098d988dde1d0129cfa620d21530261bdf07366f64de09f81a7b3086ab25f90defc2d251ec3c04cd21ad0137e5f9888412bc8f61b7e206cb7669c5bb357c2a68a74fabc2db64ed3b00e6c0d07c0e150126d566226cc4841d7e9195313a7d41c97fef35d939e2d2cd7f364e8e67c11934c931c106383b23048ed58f4e07c4efc57cc1a1185486adecb90c84d0ccde09a8428922724010e8c6e41116f759be79c4a327e09564c95c8089aaf210949b3f2d8cd69a64734e7d4eaf8545)
(br 81
(br 129
(k 7 11 0x459fbc5a35e2ea47e34a64ced7992d39f09a6b8dea62c688a48c31c515cd67c1dd28773a2f3a9afbf30dae45ddadc0ef4d02d1c752baf0869a2915c5e6b3f421f88bae6d9ed1c4d370746a4e1196c776f660a462a2568be77bc052da114a48bdb5a8a27c2c131b4da7)
(br 149
(k 9 18 0xb753986472b9ed4e837ce0aebf7491a9d22f748453b2b8dcf69fd29d3f7c47b1b99e8e3d4b7ab07e8b3dd7a9c9cbf2ad16464e86ba621ddaa534db45e58563b1251c6bfef1348f924fe8af313f8652e7aedf88769fdb276febcdb0d477ba465d788fbf7c5560debd086e451dadcf72353a23cd95e8b22f6cdbbf22de563ba49f0387663b704d1ca14f91ba61fcead5f38923fdd23d4af2fcdc23570fc6bd7e8e1ad3df127d4e53a393a63b7ab0d42d48bf11875ea75daf35893ff31149a2ac0412193f1f69e51692138facfc2d450d164593c84924326a3b44d2288a04bd884451f93693ba77c8a14faf327cdc9b16676dc9b471ea4f93b6e67a3d59569f0bccec8f5e4e114344d2113e9af649d7cd34dbea908d5c7b5f9a76e4eef9b9567b1a886428e57977428b4e8b73fae1f9243f0327b3)
(k 9 17 0xbc058e71e64d8bbd0cbd509deed2f5420eafd7b4a06c4f5e4bdebe9591a4d14b1a45c55e98aab7d3f2fd6626acf34b34489bfa40b8a26de92efa06192b548bf37d64d86e3435269083a7d1c936c41de0ef1301a28d18b2be24bb11c7627af41977674250b5d672eab4898a8d9b49df2d4c5a126cbdb431a074b38ad14483ce86948a5d916464ead6bc6253a6ef4a506851bf9d468ea59bda1352cc6a468d40a4194e286a4d94e893a97891677c4555febd09fea95e6989e7c9d4feb8a5af078b5eee242f0e6bd561acf87377421780ebb136d8ec5e65f15583cfdf89a6d89ca59fc504f5f92528edb77e1d89ef66c591357e5e50e493b76136775c510788749e7eccb55d88a59a6ce96a9d8915e4f3662aee7e9dec075991c0f17842910343055bbcec459194a76f64b90cdda972322d36067e31a5c765998c0cd4dda318d41c16d0d3936ae6ef1a8ed172e579610964d110be87ec989274d43f2289a7d490fc797b15868f2135d936b25ebaa0cd47d26908765eb18c48429a06a751a52469673a6a7b479069243b319595e3b5d9aee97ee5086aea24e484376831ecdde522696df423268c4d4f68bf44958566bba77c8923711cac031daf583bc8c9a31352856a424d9f82beed1b958067e35dd23e8f69a11c492257958fca4b34d8c4d4f68f644a6f6c2b4dcf8f7666304c36763947a9629d2754e3c44927dec2c7bbf17743a231b6e275c2b0581e1890eef22523b64d8858c9db3abb7)))
(br 67
(br 172
(k 8 14 0x1365c8f99ef2a4149e22a0d67d3697c526d2f7a26854a1052857a6a1f9249f509ae2b699a4dde93e11c1aff15544d60912562191e64a11c8ed4c48dc9238a4bde9aba8ea5487cebe8475992c64453158aaf6999f345121aabcbbe8c255075249f57a84d634169f101a9b8a0fd34549f30ba80f4fa18be292ae5c8f9a695e6d60ba9ad68bf8b0dcae1f315d4e844d24d6cf83f1dd694372bfaf85)
(br 158
(k 8 13 0x4627d34bc8e3b13e6e3b0b5eeb405adc066e01ded3ad96032f1da483907525f4051d91cb4da45a7d54ac1b14e5e920ea2cdc753b85152552d29d245d6722ef03988ed4c4dced1531624b2ebd371a45aedec1b8bd34ab627e29adc5ee48d5a0d160391f7c878a5854dbd93b44611e38363bb76b8366e248366e2a9583cf8463727ce4b79d0dcbe34131b8bf0c9da5d6c706c9b2b9f5735)
(k 9 17 0xfa9a06924da469347424b69e9c50847e2c968924d1d10c9d1e74d0da507626309b4dc3e26884c47d26862da920a4d8e4075327688c0e8607a395a7e1b81e022ed3103c0f9f0d4d13544015901b2bfe7a104c369a1768d876768bac1b43076bc1b0d0706cc524d49d1b54b1252a760c99488f73afa068c4bd494ed081a6d15e752226a4d68a94a23cc81d359d1643e26b36158d60cbd4687f3afa3eaf452a6c6dcaa88b4d325244d5794684a5b9284a90e83d34aa5117ce85269e14392493a5559154744fcf17f328aa534991f872a6521b4eb5e3ab5edd76169d6a44da69669624471346e42179454c4d3f315260c0f1af1d53b5631f15a2d7970f6abc51375c8dd19f7d1346fa69b7147b24828b26d248a80f4da513616840d13e1bbde29527c5344fa6aa853397542dc875610b415fe6a90c25a1e9a1bac86ea252a1526b7342a8e90a9d35245641d5ea17449d4d2751a4e9a9829ad19b154851fa694a8d35b911c6a1aa893e238fc4c06cf99f366e9a428b49a935a168adfe642df90fea42f0687a694a2d30d34b79d136b4d685e43112614ea7d12572568fcf7892249efc5124634a750a615344d529d50a3a1c98409bda6964594915023360ea16e4c17d55b1)))
(br 151
(br 123
(k 5 8 0x11a22aa2a9d50aad1d1255a59150e45e310c6141d1c8c54c1b0aa4872293f4d)
(k 8 15 0x1ef590053459136f78aa7d01390429a622a964212ca28c8551cbe8ea52a2c48729a2a268b256229354c31228469a7e2a8c5ec54a6c2889bb4062b0ac4ef624d689a31850f6807ae008e49ccb26889bf567e00886923915cc54c746109a5231850aa4d110c97ac9a520e99e8a6228554e54ca90084c851f1c8eac259268fa62422a8b2722aa3958add515a2b1a48a29430a23a685e590eaaa489aad136ac55149355b3a139156f361893684b31348b123ad0ae65cfef68a93e8992e362ef0850c8c29c75241d3f1551cac21158268a15a18aa078e86524bc2c90874226e6085e1d49074227e6095966a626a75ece41ed06cea429a065b43de9b12299edf45eb5c9f8aaf6489589aa63a1154c56853d8898eeb))
(br 158
(k 9 14 0x6a1502d1c2d13e917b07614c49da7b35230c419098348c8b11819f86a391883a7e36119169b3f06c069204c0736bb27c6cd41b45c29b802d7fd38f7aebac632eb1ed5c1b3dd3af30bc5ed7c91655e5e383603372f1bb6dc49188b2720880572973d38599f57ab83a3f0749a8386a1d370551cac4d1a80e526eb310e4623a9aa380e2904cb485299889f0735230e46a03988d8aa01d4cad8545062a650a6ded341d1f6a0cb40b01aac3d242eb31d39438e4e907352f092bbc0b178c61f4e1269d768928e762bccb8d45d4aac8b2ef5674276af10723ade6c1b1797c75684fc2f376973db93b41e1c86c3b0f5ca5cf4e168aa722a988aa4eac9a93b4fc1c15472bbda46954310d044aa0dcb534630a168361d371d83685284729b469697a481b2ad66725e26948ec62a624876392d2a9588d1115474524684d34fcab1ed5ebcc130d93b4c69f2b04c8c774e3094c1b55978327f8ed708d976e018b4568e4e9379e2f373579)
(k 9 18 0x9b0d4e9f475511f45b5086aa82355530397d42a8989325306cc2a23aac9d81798b6942aa0e8e5444694ab584fcad148463f6107ce407189578e972f4509cfaa11379e4db5c3d78f76d92f1b55e2d892b4563f6149052ad61184ad2b9d26d3b128e224e4a1312e55ac20e8555a8a5527d4289286b5250c4d9673e97c1112023906cc49b50909429d2953114267e4d84647317b04c21079787bca5250a9a60a14355da268d5be3c410a7dec85df08c87962690c0c749f429329f3524e890a9d4ba984d6bbd94aab530d49b96429377c4d136ac4d8b032f0aa225906c7cc7b658aa7cc3c57696a6ccee893a2318a98aa492f351553e5d94e749db51261474912de746ea4c29481b5dce85ea99f4da70b47e16a893a9f2748ec232d842b1b513513e7647590d51a4697a482d8d0b4533a1185a1537218be7d36b4bb14645522482f151f9ad2847751845e6b5a0e8316cea9ace9521d1aaa8731a0ed2dd931a5bce93b6b5529b366e8345a5da49649f22329d4c7e09a38051b314bd243f239c892b26a5e91cae1a91e9c029c8d7142d1090c7e35bb550dc363f00a2fc52af355bfcc9b0e7f190aadbd20d8edbf21fd49a28531d665e23d687a6d082188aa8a23b0d09b3f551d2d55a42ab69c8630dd9963f2f245b29f75352b4a23d8bc7b311b2843c8d3f4db979)))))))))
(br 132
(br 96
(br 130
(k 7 10 0x11674c90fdaf8e32615ab87425a954b52ad7aab8ad1712ac99c72143cc624d1fdd8a985c3b917a9bdf7dae6283c6ad5242936770c5e21a82cfc9a2f115dedd81e3fcc1e21ed5c7ad047ae5e22083bbb67b9fbc474eb133768f8f31344108475f598fbb455b57ef030bc462f1033fb3)
(br 95
(k 8 14 0x56b242107a7f2c635ee197b6605dd81220d5a1f96c320eccdfbb5da0e47c8f0b0e3bb46c2b75eac7156d7b0d66066e62833ba4af59df1316acd211154994d348da4faa95acb7a44d5cffcc0b0187bd76af71c41f3de468ccf132c1d6b6690a996df5d617aed0fc70dc4d1f2f68790a994b2267d9204986160f818061e5e0d8798e25607c783e72eee5cdf1777b1e478426b960358a6b322f63d730a128c5852f774ef91fbe16f886baf5aae10842150b0553b46cc3638421542ef93ec78f0855a91cb0f47)
(br 67
(k 8 14 0x134aa65991346a4b9fef8ca4d249427e6fa5cd72c3de3532d68aa9d7107c1e148fd7587e1faf15da4c972e289970d55cdda23019b9ed13442032494ab9351534236dcc28ca1a99494ddacb0f124eeb4652a90a9dc371d70c2cd1976cf33250ef82155710846e1debd6d58351769fefa145cc686aa5c554e59529d716925c2b4be58214d32cc8a532d08ab730a328d4aae2221c8b4c7086a4839e29a62a14343f568a97a4bdce2569d88ecb0f35c1)
(k 9 17 0x8f56842388ff1d758e256ebaef05e7e47ab578aed1c4320e9348445269f8ae5c214727cd21118d7a3f07797842bacbb71c5dabc42f1dda549f89a0b8f019b88d35448746d1157374aad1ca95683dd12078e923c7ebac03178fd76e38bb57891e8905806259f8e83c4be5c2b136f4c6108da3ded1543989115c4452906c2a3100552429a02c067b41b9fdf123eac7775d881d5514847b5352690a10aed1545a161a937444d6386bae5f421086d112d148aa3a2a8962f0f350b536e439368fe692611c8e99650e38c3ae6a11ff9aa536b41507c1e921487484376eb6f903314aa4735b379134761ef1348bfcc35d5377cf11157685a350bff481776568caebc708c2f0545e6a4d5d7ae0a8bc3e6ed2307f3b42cdc4d168c2851535c3d1dac210b61ffa40f3de0788614a14eab464c320d5b96cf22421adaf2167c4d448326a54c28c639ad3355a9d71d75de07a14138f006b43da112100cfd7697654c29c4191ad69860b1b40e3cdc2132c3cad0849b8610d7acef893a852f69081e6a71d705442222c63ce23f1adab4713a211593e2135a1418ca310ac794235b30f6bf786b7b5aae0ad247e24b7ccb8a5db5c3f11e8b893b12108fadfbc0c033fb300d926690962b313078bf7b5eee3c65078a27245e3762ed01978573e4f93f121cb9725))))
(br 80
(br 98
(k 7 14 0xddacb13aaf310a4642513094dc0b2b12d1e3c90962e23f0bce902e213110bbb43b4949d55274acb337dd60290a1e0e743aef0af758127b1dab9c7885656bc95abdb1266bc6126e589da7e2b3ddfaf334c71184848f1715eca892b1e2128ad3b4f64fabf6c7d9bb55fbdc7782e250947682f3bc17371b)
(br 74
(k 7 10 0x250e44a5630a74b4393513a72b2068c4391da1b92872af06cdefc2d0de655b529a108c21b350942a6e2fd5f3254ae566f60cace3ce55439358bcc03dd61debbc1de4e9acf6fef2fd4a65cf224c25a4baa61d14251798087219128ed2749ae7788f4beeb131340215373f)
(k 9 17 0x2a8ac309fce911f663bc308086a321a8fcac7887e2bcf1347e15df83e1201d881a1f792f0fc3e144fcadac9ded333f2ccb4e8f732adbf04c6256d2907535e07c80c78afc03d31376e7c851ec429a390964a09352fc85388e2064a8a0f10d9d93bc3e5faebbc4d2a5ac4ab11548a26916f488a2b3dae71548baa049e5471c62928138e108c5258fd31376e7c89568f73cc4d3589b9e3d4b956ed84ab11e35e6bb6cf244ab424269163d5a4a0f156d8d584a589f812269f8aa06359909a7e269ae084d0d0da7bc32a93f1587bcd6b4512691436d69fc2df84a1c9ae4af667c799e253fb33718cabd3214b61da2b3c8253bc8f31897a7bac3f36d71ce95e62f369b7b8ef2249a4f9128fdd762315c51eb3250fd961259bc8f11348f9de1a80c24b97907e3c6c48f1f928d956048972c0ed3fb32f9701a9a26aa89a31bf1ec7e01974dfcef0738a288fd84a154a7d5a9af2288725528ceb184d27e2d98aaaf61f8dc0c2421154c2ab1546cfc45031546ef61571e3ec41be393bc077e9f6b272b44d2889a38d58224db3df238cf7dda2ce7b97aceb094760625d34760ea2e586aad376a5958cb611343ada0e9585ead253f87)))
(br 112
(k 9 15 0x129bb4c49726d778d97a2517094621e6582cd7170781b35130d4642132c3c2617312778d6850b098dde6a364a8e0642e0b859c82e059082eda5888555340a8641ada3698c4862211107b45c179de6eb16899965de9703253f1249a23c78859368f1b2749ac16bac41af302f079e1b0d53f83174cddd8ed23c51270a68163973cd60e71b0629a0da49127f76260d91c0ba69c81b49412fd5e626e1275dd9acfe77938726b0941b6ef490d554112a9f83c4d61b377dda0938251e21c84f7586c4489679972891e3772e358941d128aa220bdd64eb270837ad3b77786a1f0e275939773bc35c130d7e96590d5541da44ced2fe8462822e56128a472568d544c70b894629a61a0c496b9d22953a891c89524961ca8952391a8ba42e629b9e1aa5cb25125c629a363e12a742f1ddbbe4113f0545c113589811dd285044546b130547f3bc2e560a82e553905dac3535a16f7ced2c441312ee140feaa349d42def1527bb768acbb179da36448940cdc6d09a4a2e1f9383b43e2f9271be78aa250ac09af33da3688b045c36b55627e4e2769580cdefc65af36e71798ed1557ec32b099963f0e2a934a1268e70dc27ba44126e58167f8e36996824ca1554a12a97e62254dd72f)
(br 64
(br 168
(k 7 10 0xb8264e1f4d10a4e2595c5c5b1f4505c4e128d87d0442928254d271555c3e6a15e144ef8561215b4d767ad9d88958a288f251c6c56ccd448f7a5c5456b04f784b9aa94d3715b1a450dcab3a098dc55111c55a4b6254ae536ad6112c17134d3f)
(br 152
(k 7 11 0x96749be5e25c94fc42928784acf178f87e3704a7e37dd64385dbaf3c49572fc3f56fef05c4e0a2b996d4bc4c2eb172b4ae4e1f35cbc25269bbd90edf29d1846e3bc3f4ee78f2df2ae24a7784c6e5e7619ec72f490fc5ec235cd45e63a08f94aa907e748aefc4571386936adbd256b)
(br 160
(k 8 13 0xf1689d2d1a86b3557172b4250990a256b4526cd66a214f64a1924a09382124b581de4a8a0ef2b9ad0424b59a8f84a12aef175b5c9cad36ab9ae4f97893bae3c4251dfbe41df7e8715c92d676288bcd049f491271cb1970949235894d55c411ac3958d605928351ecf7a4954dea2befa5c946b6386ce905cae43ac5844a6d2a898ae35144830e561245d0e3e5e1bdcec3c45b9b5e61349563be42bdd654b544a2e2c5c4d7850beb451d5bf37)
(k 9 15 0x21eac1f65e660ab9ac6f726e2a24ae6bdf15cd73c6bc1b179132e37cbc7e2e37ab26f56a10b26bcaf9f571ac9b0f964e97889b3e0da247d81de4e370bcf517b8bbd79b739566e5e2149d0ed77e528d75a62da8d960d2ad55a874fe597b2e1d95cc28935d78bdcbc499712adfeb96a31684c5a58f1798dd3243979975cedf889253cb341f6baf55e780ba69690455a284a494d1246135bd06c4a6789d7938251a84a1da8236578bab85a570d95ebf1707a59362482561dd35e438a8adaf4f90f7f0a4389c895deb67631d2f0a24835344c81fba53b6144115034960b4d1da4b9344cbcaf2fd567dc612b556920449c4caf4b92bf12353656eade835c70bc9c55870d179a345b174baef3f224d602a7682549af2fd5a7e4e289f492c6792972126aae2e9972b082fa4255ce42889aeaf5e62be7cd7abdf24fb3d5e2e164ac9d710f9abd0a42ef91587c4ff149d4faadf9b8f1178a788fcc7895bae24e787f9624cfaac17095146a31eb4fd84058df759bac789361ef171b09c6e511de0febd82bd236e73d34b96c81e38ecb55a7f14cb61172bd9b65e79781a9066c9b15d0d787e33665d0de81df428fb50dc2e41b937dae62e38f22bcbad571f898ee23175eb6745098b4a28d6e398fae2284b4b9e2f6953e0bc561abd48d6e5b58f3))))
(br 152
(k 9 16 0x3faae6ed9e6e05eec3bc9c3e114dc8dd72f20c2d05ada32168d5240d0eb074bf59061de7be7497bd758a11fddb3e77928b9622eb0c8bbd2e4a3bc02ef83be5c055d62e43a5c3da9da2f3bcbc9d2f4341d1ec2e5e92348bbca30a4a2b98878d72f05f3c255705cae3ac17831f4b11c963f0c41de1e68e5fab49c511f25d9e7ec20b91c1bdfac4467467e686251790fc4f621fdfa68bbd2e870843bd1c1711c7786235bb2705c7c0ecb83c77582f9e7e4a1889c315692ab90e0d1fbe7bceb1277c5726bd8fc44e2d1703ce5c55c73f2f130dc1f1b8ef1ae2e129f83b4264e269b8f109ccb079ef509563bf2ebf015fbcfdfbe0e93f65e389afde3dce8f7b3ae5e0fd2c3f5e217b249c248fcbf1c12ac4845e6e17ebe7ad8d717078bc17613769884e3215c74893063e6ed37039c7983f279dab61ba1c85cf07f7c88e1d63e4172949c10c29b86e3a43183074c7271d63cc1e63f0ed9eb3bc6f8f8711e6df2715c4537079a38b8ef0dcae1b8428e6eb9d63cc1f21e61fdda24ef8459da138f30dc758b89b593bc4e2b8792ed74381ebc4df1e243e79bed66ef07ab8eb23cbb6bcef277aec9c871f2758fcbc7693dcae25aaf7c6112bd90a158f1de07795f768afbe25c94fc472bc7962257b133b)
(br 168
(k 8 17 0x2e5682e371f2d61895c171fcef15f7689f569f305e759218b89b9363e361f95a6ed4ef852504a7eda2ba7492f3bcc48f371647cec3731dadbdc37cf5b37781a25170fa581f3779ec5bdf1d677860b82e4f8f509f3547cb05c4e7e3638a758fc3e0f4b1853bc6ef8525377a77b68bb49d7bbd3bcc43e763b4412a8ae4b6906c3e2a1b4641a1391c94aa1f8503e371b2b52c479bb5a683617084bbc2e6e3b5b1de08f0b5a2ef4b9a9c49b35976e2388d6b47998e569c776842479d6bd4ad26c85ad6d2d9577cd52fe14271ad688ee22e2bb5d76c735c4f3e26dfbd8621f094629a35114dc12ab9d8368f1e2ed54052c9761b35611845ddfce88a1db1111bf364dab6fca58f252b57e6fcda69f8989a06ea63c37ad11cad658d92cd4372a84a1b133f83)
(br 160
(br 72
(k 8 14 0x2b57e18d88764a26bca1c491d914bdb12c435bd0ab0812872fd84bf1105496743724c484a1aafca24e374d1de12a1c47cb84a2e966ba1cec45095249b4d125449c9d37bb12e5a3104a9256269beeb1124eea84bbe9250afe148344e084aa94ebd94ab18fcf2849ab10c44e4a238ec244923c92622eae188d41daa90248afc45c1703d2efc494253d85f3417bf31c85cf126f6c49b154933ac5617872f)
(br 128
(k 6 8 0x1ba76837491ae922e2b908a1189bc7858251f0780949174b12482129049cd56089f1cde630457f59befdefc44135dea382a69372b)
(k 9 18 0x788112703cbc4d03cbc5d6c63ddb3c09572759bac5cbc2c1f05b586a57478325d27b479399e164eb2f0bcd63e760f1024d62493e388fbb16478897bac5f2e09d242517a08b8120b0f8621e175703c52caf574704b5a2f872b04a2e078c293a4c43ccf178f86ad6376a3849df094932ec72f27695c7c8f05c5bb94179ce47aef3769ed5cdc2c1cced276c28ae2f31005bd77a24a76d78a24915106141743989ed0740a1ab1d2c6b27697a081609572cb491ec7376ab8150b3723ee923c8e87ab15cb215cd5246e4728e095804aef0245a2e5e63a1c2f0d33e1425171f02c4517375b15c2515cdd778bbd0e10ab858bb4d72f1f054566ed0f98879d8e906a921ed252857e5fb698485252f0d43c3908896519da4395ef599e329ec277483502a489282590255da417068837612836b42d2b8293b4bef413a48428212a8812af0a2252409350853e8e2a1c71409a109cae61ad4495b7f5e56072af25248049cdd6412b094f617159793b41e570f6978f9bb4572b0963c2e6e579bb49aaf1f6249f9f768ac6fbdc2157470b04a6d15c4b7ac7b11527f3d08a287096f588249fcf0a5eb7e7af09cae7b2963da425158a9d89d24e471243b870849c2e16a38b2ae561289c1ec915d642d21028f84e210ac245a6ed63bc714eb4791c5d62e4eb3884b1e173705c37571f15c254115c6a419d62498441254495eb424905f685b5b9215d248941238284a579f02e724b8a83d64ac23958922e15a14624e0b8acddac0b0f83e6d07c937a0fd7deb2f45a22947f3c280f2bdd21b8ac4e490fb484a5d6028f8bbcdc541f07989d8d6359c49c27370fad8eb)))
(br 128
(k 9 18 0xf82e62308ef05c6f3bc5fb1cbc615795eda308fc945cad0f23d8e3e9607e75853bb4570951f2c250bc7684a9d2acef6ed1b85a31992846f5a2e1b9961749286b434376f98e553f3864df7687bdbb43157ce91b8b976df0c8bc3e47cb352f58ae9a24989093b437dee268d43e47cb8f15455128ed238124e236fcdcfc6c41145526e271786e3e054dc3e498f0dc571289eb4318f0d15c84292a8bac9c5e17b3d5e3e0758a9b8b84e1ef578768b9b6bb373f0b0241a35af515f7683e35df05ead4505a9255351b91c5cbb63c78da1ba696231111b7764a1b8d89da2e5e7e262a92cd9410744a32874253551094fc57d6a651e824e1f9c2b3bc35c12855e4e0eb4a4835af4b2c57682104f6a7787222aa2e126bc04cfe7a86d577e0aabf1cdc2f160b7ebc6b44e395ab1cb472b)
(br 72
(k 9 16 0x13ed517a7f0e2f39e60f92f31798b88aae87df1546e1b3db799fbe7aa1d3e5acbeb9aa9e656a79af14f11ecafae2c67a9acb1bbdfaf278962addf1248e562467a9fa3f1c7b134c33d41d7bac3f275b7c7f3c5363654a7c62d4cf337d0f3c4179b2f3799ae2e2f32b142bccfcb17efdfbbbf05dbdc376f71de478fc6c2265d0e7e0d9bdd83e26914dcc7476b2bc31bb63abed8bcd0e529ab726ade96a62d2c7e781ba695ccfbd5ad09726ba52789c5433a6a8bc9a6ab0a744d57adc70ac7e872877cdf37eaf19b31c3750af19e63890ffccad25dee0e7128fe3eec5e28f38b6c8fc76bcb86e2f0df7b97886e60aef7b96f6ca156a3f1c1795cd77235da8b625add79f37d0a1586eecc52647f726baeeb534650deb55ebc79887b90de6cc76babeb4bb710623543a59fc58e4edbf4da3857df277bb444d795aae6e96eb3711c924e57cb9582f9da5b0aa8f5e239547388e57dda238ae27af2bdf134e242a6d5e9f4bea83db5a712515c9da4e3b42f1352efc5c26e5c1bcdaf16fdd82e289be78bda544e38b14d26c94254488d785e2f5548e5ee29c67430d6c6df9f95a9b2edaf2e3c923638e63b5e7c62d8e7c78f1)
(k 9 18 0x15c9f678b88e2717ced25cdf1709a6a8f962ad78fb40223829f8871f8d8bc9da1e960da5c0e9f9ec9c411f89cbf2f175b0bc492d8b85e3f1b6b0628e1895c5c3ed17479392e24af4d69640a7e2768b8fcbc2c5de87179bb4f6162e93d93957bbcec15078394360d8f56e908b051cfca9da12bed2be7c9cc702c4f5eae249041559125f6872410537cbc5cab2c94aaf054f82e5f2e561249c3e2f2aca5275c714252098e5f4250aec5e37a1a986beb4af0755c512f30dc97a2caf16f97bb615d79e7976611555ebe6caca14db5cad1ea138acdb096140d4d376ed1ce1b99ebbfe65ee1b91c977b862a0d089ad5b9124375726d68ae1f9baf1b09457bf16a93ef667aee64bb13c2d0847fe61dad528dc8af257109ac255b1c379fc5178dd9433b5a2ed78b6d9f361bc78592e572389a57239778d9fcc39d5284bbc945c975d9af8e5e960e46c1b1f0ab8a0685d34c79d372e55656e398bbecf2f5b17a56d08bdca2d5a5286771cb9096973c2b9f2144d37bb6b37689255a3958922b964af642b91cac76bc44b1d80a472b09cbd225df9582e6f3b4471786c472b958f6762b7a62a74bb974f97271c7678379f4edfc286e110951c6ed479b8d85de4a969a0684a24938226e16068946c1b3b1544a0bafc8e3ed028849ef586b3b4491d84a8e2a56afe14aebc1c8d98ebf2fef6978ec1e68f0845cdd6c788ef))))))))))
(br 138
(br 140
(br 99
(k 8 13 0x9b0c0329d99624546908b6b32dd5e61a69854e2652908f32bd960f56088b57861f89070d973e450e28c5df9d33634ab65a2ff329d3a3cd2cd16291a7efbd7ee29f148f65de8f512c575666af70564b16093acddd0744a6d2aea81dd506ceca26ef25a5094fdefc51e0fa929e483aacb2754cd5c1c52942a4e9a8d24a29aadedd87e2c52510441258d29cc12b299bbc6d545360a699a8b920f15e83a252c4d634254591)
(k 9 15 0x2d108a641351443bcb23420c6ea9fa3d6e4a5494f1a2094694df9d0fca6c1952b2c51a954e8c8539d356952a29a68754ae68bd6ca35dd194823abd91310df070b02e7780c391a8f83e17245665ea65d873861fb6c7894cac26cf115cebbb40aaf70fc6b3c475d5010d47e4a1286b7b22661093b4ea1990eed084539d21f94ef5cf10847251010ac061fa98063335910741dfbbcc64a36aa1d86296038663b25899b6331d94767042f54a667e294ccd72c251a87e21254d4cc3f268ddbb08bb1099882170ec86dc20955f889131169665e7b4208ccc7544d275a779896631071344c854c48eef6d84c765615aec915d962df1ce0f36f83a997ab98f284d314deae72c452b93a314b1e5b2ea006e4bd6914ddea9ab699626a9859dbb2cfc268982a5ea62987f6e8f172dca6567b452e594b1e4e9554c55308e4130b92dbbf103bc3d4550c6eecc131e27e379d9adc898f172ec722a97a9986532bd52ec565dc785e4d5302ebcc5d6b30518db908aa169d87e62412dc17aadd9993a31397111a721ca28d19d1c969529b82b6319b6361283bcf684a4eb0d9ed1704cac330d862b33b210768ec566b6e158cc3f0d9ed0778cc2642358f06c6321158762b8f166459d2cdb6d3bd468aa3a7e3a8ae322935d5294312a8d674c3228ccb51a5d8d433591544475c4650d48b1a64ce8cb7a1db6cb48f4dc137))
(br 112
(br 156
(k 8 16 0x1bb42f1dee5cbb95adcd75c94e9d2de7aa7e2e4ac7494eb93f9bbb5e7580f5f6178cf7226dc89249f811dda57bdc4960d386ef253fd73b3545e33e46d06d045533a7079978992cd1b70ff98bcd867629717542ad0cf1dee0b9241b13d75337689a491304c5c132485c1e9620adc92253b0799136e864486c824292a1c4edbda714e97ad798433bd0fbbcbd04687759a2b9171dce21e5642a7a9c41d9d379e64ed226dc5b8d8f306c0e5889a986d128990c171bced1d9f972306e6f690ae23ba9d133a53ae724ac7893ac6e530dd3bc664ef253f0727531248949d3717b3)
(k 9 16 0x1f5e642a1a9c47af30fd5fbde7894e1189a3e3177ba18de7993cc4653a9cf70c4b9559e2362f3368634e108d50cec6d1a90a62434b162a73768848c4f703478219e76e862c7759b8d9aa6ee08b3720fec4838e44a54a76e688833d4d560cf925678d7958863f2f493a879e20fc71789833d53ce9c3fd727ad78583fb114d834e078df5cd7af2e52b6e763c44eb432987c24a1cf307e7887c4038746a865ea0ba8824921112a71250e7c942af9ea29cf1c90e49237592b2bc4936af31d46ac94337783c788934e765c862356d13614b1448e4a725490ac16869786108464f503cef9e2129d45ca3c475433b01f3d46da71249e2620e095943e0f434bb30b8cac0b0ac6fbae7a892550975e9c3b094fcdde3f37783c728623fdea562ef119b8f111e530842c211e256058f8724d231f9ac46d4a909f8926e0e0f102cacb1350fc7175d7137240705a585722128763e51231256d4850eac89509dcd38f6b82b1ee50bb93aecc1cc14483dc3fd7b112c0f6659d7cf50d1b79f2256dd7a8463bd71bf62a93f9dbcf35e6579423b5ea5bad4d12df15d45e99d626911ee58aac212f1b79e60d97a83dcfc3cf5c7506a97beb73779fd9a191e1fe391e26cadbaccc36bda8d56bcaacebc4d2196ec1bee5bbf323ec6ac788133f0fc56aa5e988c57e292488076d06554fc6a36a4ea9925518eab8a2adecc96a4971a7db))
(br 148
(k 9 17 0x23c253f611d53af21624a7e416d037bb4251da0768f1030945f660ed306ef0d2421249b85e1b13ad6e5e048da485edde1286db11e23bc2fb33f1dd722aabc78b0c2504a3bcbecccd04ac50e46421284a7e37118463606b6304cb69589f823ddb1e3c8b78259cc908626a2240cb13ce18f241b3494b1d44a2ae4aec452f01b1ce3cc69df334124112e594e1e666e593d77f0404aa8f3bf324ed0821e1f3b2d44a31b38f1779a4a95774b311969669b6e423484bb31dc784a34908bdc46599030e23cc874c81b7c7558963224b8f154695e9283a1f41cb2455ebb114bedcd4a738837b31e659a277cdf35f7cb758fb0e0644acedc1aa094e89253ce584279209bbc963d24078e49633e77798a128f1539b8d6f97b65e92299afaa9c7044bf65df924b27788c84df6597d99fa18da5516d349d479838a862a9943927d34879a12316ccb644a49561c4906cc4071aa198a431f41021fe626be8ed0c214faa836232cd3e5eb72a2698eaa4911492e22f759c798a1e3821b4ed67bf625ef0c534496d1dd541510cabca994e9d4f98ea7031961e74e5b97919bbc82770f30edb677bb1dcbd3e125965efbbcdde761783ddc7165cf8ed27c9da9fdd6579dc7b818371ddef0ec3c552158a7c8c788c5276cf3325763c47d3ae583ce9f6c2f109d996c91f6ec0f5ebaeef2f4d2a71540741cbc72e67d0c4329d960e10aef7782a2f3b085dc414acfa98da532186e431b4c4b6af3b304fc67c7e295c7c32b)
(br 156
(br 104
(k 8 15 0x52ccb4520b0e4562a35e74744326908da55348da42366e83a210da18c5316d10cac2f0daacef1f45121c2a445b98b6805059890d82922e46d5426996848532cf9136e32d2836ab9a1216cfc0e93eb6622acef31ca20e36157f9b5476861dc6c1bdda2a8395a08ca5516ffccde73c46c6bcf5258aad36f35b8d9f5062559ea369546c967e2aded889a1de61808e5fbc4d36e9adc4eff30ed06ceca23a1b4d4ac2b10967aaaaf236954b609a4896562d8ad738fdee2b94493aee1cd9ea8622b0e45e3ccd79ea3b418ad88a92a224954313686292bcc390d8af35f45c2107614f208c881d315b0727bc210d988421b9deaa65923bed8e9f2b33)
(k 9 15 0x1b6629fadc798f2dcb7478f91127f3d48f44ed8f73779bbc7c82b3b43edb8d8253f2757c4511160958ef0bc1e3edb90eb71c76cfc4c7881e9ee2490449c12b2749d1ed3fa4f3df262b447ab06dc1f1418fc304c0d9f904c4478eb619a3b6388d928ee6fa66f30c27e1f8e51f217cf51246f3b44904a267fb7666f73b9bdcef4237bd09f775728f37982256b70ac7c96e771b0f32768bcb71fed8c12b1fa3c6c7d478f31de3c4770b8fd1e1285c7a96e24958fcb18f1e2284fcbde5e3cc4c24886dc1d2131b8b98a7d1f8b7bd0a25725786094071d15504fc2505a3b45cdc1e6129f9ae2e5f66b61fa3c2b9f20b84a7e47958ef1072c2c908c2253f1a9d996171c4aa7e2289a42170779f87e6a3a0b8dd04130b97d99982e3f4783f1d1598e771de3ccfde21494422d490f30945c798f214dbc14795e1892266f98e8629d0c59ac13fc500e92369ffefb30c44a6d9599825dda228b825852132c626a3b8078530d9b2cff4d2c85132421b710df4c1de3303a920e9a87d552102c0b33711ce08242aa14905c5a73ac7996a4eb712649a2d211045da4a922f6c44a41358f104126292899c52655484009924a7b49921711e4023303c94d40e9543de1e82790ec241d6dc68f2549cb18acb4eb71224529250a3c2589211947b4d2c135b7024210b448425e3c824741d328cb9a10aaa4421149963bf8c075cffcc151e4677b4650ae686b3abd274bdb6244c38cc7754088ef6ef044533bc364a7e2e67c1e3b60ee383a1e5dd3faa2a8d7f99f41cbd22504a361139104726909094b47133dde6ef0e8871dd5077f99bbc94fc710ed05121e0f102442ee3b1a67c41c72f2b43))
(br 152
(k 9 15 0x711094e751051a3cdbe10db90e7e0a83c6dc134383b2a7edf9da1823cd6e427119419773f9dfb66289221124433b5e46ae28433a5041f6d9bbc0c940f1043a42119fcefcb1c53d471a71790ab71dcfe7694e8f1f8ea6bd395e76ed8014d22904861869c5e10a150e77885a72779795c7e23f5ea1cedcb33042aa218867989a572198a439df96a66287cb10fd973d49d1f6a7d30e53a1a899323e628d49de134e9f92b6835192147c854e92bc8ea6f3d30822fc569b698ad317bc9883f650b4743fd113a7e3ccc97b08c52503b0a0660a1d3242074799fbc67be6fc79a6c5cb3537cbea319f2018a67a83a3283ed9b7967e86629e4355487bcb1d11d07cbc94430c4878a828718a9d9d20e8bc7147a84c5d252c129768923a651d50458ef9788973cc759efbdc3f2490a825f74fb2cf51de19466c220bc8a6413123c42368430a7e4a0fc95269c2509462f22c904dd5ccb07482b53356a5e92e5ba8fdf3dd97ae4f70948397925ba7b841b7db03f2e7d0c131290c60db94dbe4f53f5cadb1d4870e3c41d104f6a6443508f22a31211b4f2a6316152425189f979d87e41298a63f32ca6466ab64c15e24f730eb87fbe3bc3ea0f3cd4a98a820fbdc1d388524ce89043a4203b77a489d1e6a66883bc723a7e8662904252096275b7210aa8292209fed7d5b2fc4cbbd2c4e4b11daef3f31562a61d5fa962c55535e741514e08fdf3dcbb4c45cbc6f33f5b8d57e24685f34d546ca89a823cc3f208622e3e41e62544c76a61b8be183ccc1c90942eea0779febed8f15b)
(br 168
(k 7 11 0x5b9c4852ddd44138fef5e9d89e64abf12f75c413aaf4a38b0a62ae479d5609a95252c28af4335184867f96962c6788aea791079826c72dd3de7c6c453b1959a42a0e5a182a190d49a62f207a8d883bbc760d8993aa7192c572b7316d27880ac90f50871cc59f1b294c7a7cb5553)
(br 164
(k 9 17 0xea8909bbac4d5eaf30d89a172f33115bdc1eabcc5e461d977912fc57b861f8ac2fc322522060ba1c8c7885ce7136ef1dfb5084baa0e93624c238923b6ea27c88d7a7d4d75ea47345ea49c47fb63e448e28d7dbb500c7f5e3ade8f723cb91f8dbec97aea3cc25208f10ee425c9967cb5179427d286fee48fa899f2d192fc7f78c1771f8cf8f30f2bbca93ccf909595d41abadee1a18c157ad57b8a608795e798d07475771e61da7c8f1ea538f323179a24852f2157aae428ae9ccc1f4784a413ca498a6a2b092160f51f2d912563a4b51d90aee9f03214cf0cc71057a7d4b554ed8ae62e3a7f34a979084cdc52d4745de4f75d605ee5db37d3dc24e29d40ddc01e2cf8fd18abcd3e4b554ed89dbb94253c8cc0ddca5315040f33c72bc473e3eca57ef2be34db53958f310a2bdb0946aee6f732cfe1a1a5942654f8208f83de7797a62da0ba7d2624492a80e0f8885e73d4563682288d462cf5158dbc8215533a71729fc5155bbd8e9fa9124b76e9a31d3ebdc49fe63b54922bd2f4bf9aa476120f39df9a2ab5d920f19f2e645045526bca18b72192485cd090d50411989989aa1795753)
(k 9 16 0x6badc3dc26479ae3d4d11e6bccb53895e3cc62a48935fbe10db8b554eb9fa1871d7216d462be9232b6e4aa26bc7882f7142adcc747eeb1df7ca1c4eb7135614d77ef4931e3e7a8e2492f5479436e12854312d2146aea5cadff79430f3dc651a87dc72ea38a3cb5fbca1879ea2f53ad7a8e3be38c7cf93b3f79c41f304eca754ceb5ea50b177c213adbed8120e4d19f23bdde5bb076ca1c7751043b213ae482a5e42b067cacbd3698af21063420df3469599a751f8de96aa38a5eb5cc7a7fdf0a68962bdc50950a5ee2a95f8942c52f75f7ca907a9f6f4be67951d549094b1492c5e4a7313f7a1c787249548ea652bc14b2558aa11849b72288865febbc43de644ac5f895eb93971224e25e9ed14a4da12f716f887a9a4252f4bf5d241cb8912d1492a4849568ae4af041d9790c0f5099783cd0e7985e3a9d87aef71f4fc478dbad83bc1e6d74304c7895c1c848b5fbd0f3d53c42d4f85a091304c5c660b44cbd6c3516d4454989694e54cf74f1fde098be1c39bd3b084a717e38a22d13214b91e60afef0ecb4a33e5605c1292048adb44d794b53c3))))))))
(br 108
(br 150
(br 84
(k 7 10 0xdb4db2c39231ec773305c8c7b89b5e61bb6d96366db2c6fbdc171be782e3bee555dd8f31dd32b72ac9909dd938366eb1de23019b88216898c2491de23171e2208254902ce41da033b275b84e2e0298e161737c3)
(br 156
(k 7 12 0x98ad0b431d8f6363d87e0f31b5debcc508583c416763f2853e3633b71660b3f26edd7881e23b5de6d84c1e2bbd6e7fae1080a1d0943a82bbcdb3b8596e366e4eb109241eeb319bd8267e4e34f6cee264788ed0b4253f0fc924e2626cfc3f249380f9051da1de6f6650e18266bed8bc6cc99273317)
(br 174
(k 8 18 0x391d8ccb33f084431b0580cdc3b04c430b2504c6d778b337128cc5c5e669b0d679e61acc263c4364e5b871770a49c34da50a6554211d49a62934d7fdc344d5536be71043a6dd9255338246a65e4a14ca481dcda54941d24cef1fbe6c5599166543b890d0b24a1fa49b44ff4e685da43130673656a6f4ca14ae1bb826156851a954305cccad46e9b0f6c358b932d737b30279e098fc7886c9cf78920f1b7086031f772649e76ed75de34d679e1f8f10d93ee7264f659b89667e5989c5c769a6698e4778b71f6b74c1ef863ad9e7845176b16fa636509dd129943a9)
(br 147
(k 7 12 0x2b4e23d8f72332c366665adc4510d68bd51a7e2ab882690d6896f64eb8ef7314e23f15f1adcf245af4c1de05eb47e27f9e6db5d998edd6508fc6b73cd78626b0413ad1779dcadb7492ce642d4eb8816293f43)
(br 111
(k 7 13 0x36cba47991a2d9d616818776e4fa35379619a94ad59cea44ad8d7b02545168ceb477b717234b34de086e890ec5b1a9105e6eb41b05e35229bb721274911de4a9c95b6e698e5671a0f159cd9f85a1b8962f3611dbcc8ee4d8f12343a866389c9b17b3074b38dc349)
(br 165
(k 9 16 0xad156648420928c43755710943bc36cf7b1666d9de6ef139284cfc4fa6c94626584227c30f159ce909cf9c4d2423198fc3f5da077876b5320f371085ecdcd330d2b5a9b20db8860fbd872e214d687332ee1c872161ca24ec7d4d0728921050778eaef13d67495a991fe78063c4364e1a2683a49135b67785a6d1304c23172844d8921155ec750eb898896090d89c2e24adc84cb099f9860ef9ea138d93b9ef6098e4b2053244e7509712526c892c912820d854e6b43944bd8ea39225ed6ec126f2cfc0d9883a7246a0b887255990dfd2098840d2a94431430c4952d4b20b88d69b34c4ae2b7659f9429b490150d39225365262a08729b2129526b49f4e9bac3be7a956a1cf13a3cc6dec268f31548cd165a18467d1e3327bc30c3c486fc4275de0f33926d6f7a9232d779376e27210b58e1d9387643d736eddc4231386dec1b0980627253fdce67afc1b11d582f360be587627c31379f661fb2c788ed)
(k 9 16 0x4e8fc94291be64e8687242188e4aa50ecb894235cd89d397b274aae3aa145c451268b80a293f27c86dc43014e4cf05f6d556e4ab566e64291a4836a1cce872da26905e5235a6db2c1fedb2ccc4f16db2c8c99331ee4d9969b25537149b750fe74a16be78f32247e4eb898b5a448aae2addee488fdad9fa64fa74c124cf535b3f0cc51373c3f6bb304225030061a461249412aef05868ef08ecc31228ec7e263c412b880b0ef5de5da922ed3f432f542019a62e559faf5094724aa18f32557a44a36d6f989a9d2cf3c29138dbd872312a9a667d9b6c399b3f275ec4349d5244913fcb34c711082e3f5cffcc212e79e209a7c9d592534db7aa09a8db80d1f9c8723f5910912914113512935a1c9349d26aacc9ef2dc372759c8067641710c4b70d01cc81e646b37b07884b667e6ba6d96c333ecc5c76ff1)))))))
(br 140
(br 135
(k 6 10 0xfcd3299fbc4c9f09af5072b492ee14eecab3aef9a73e02e78921141d4c66d3bf2732d1e09e79777e2e0b87780a064f999b80b978983e3cc75532eccc2f1d8f1b7)
(br 147
(k 7 10 0x2b0ef7d7e5d9963e4cccf4f99eab5d93889df04efc7e8df2727baf11eea62f1678bc77aaec4902982373b098e2efbf862b5dc56ef938cfdea1f99ec3057efdf4f15e2618fcc3df37b337d828f074fc75712f89f8d687e2987e0e4e4f9b9df7b8373f439deec3f6bd3)
(br 159
(k 7 12 0x4a8a80aaa679696e5e69a678788bd43e5bafcdc7a8762f75f8f36183cd963c5798bce7899e5e7a6c25693c57e9a21d6f8aad45042724f14d2c44556ec872f5165776e5dab73c4d2c98a4d2288a5b764b56af39d114451d8deec539f2587229ad6d)
(k 9 16 0x9a210763f59124bc496b145842728a68687e2f1849bfec4d3086aef0a629752b534aa5bace54b78d390e4ad61255adf897e3adb84db75faf314f7a96661af32952a8dfdecbdfd937d1e0ec3439212fab2cfc1d22f5a1ca9e98a6412dd5a4c94d77966b730cace44b084e4c2897e225dee68a626d6e9b683f568993b67c87a9867615477bbcdf5de09826560e24a3dbbc9db3e43d45d798dde7e0982d7689dab94ad29af31277c5c5994c3413298fde5a61faa83af1224795f2269d579825133f294aa6fa6a483cd7e109247e263cd98a6df33991bdd73be3c9b407255e2129b73eb49c0b89eb456ee19813dcfbec1e22b19af913b4bc6197aef0baf30788ef7edc3b5bacc168b8ed0ee6d1e630ced1de5989cccdeec5d8f5015763cc5e2cf1e22f1b31798bcf3c5e64381efdf8a985e6188b9866f7e2f314df887997ae7b8807bb4380e5f37e69e78052f318df8b139cf71179b3d6667e18b2099f9fbc7985eed245e60f3cf53d50fd760cf73efb03b5d60a1998af92ecdc9e23e028a4922b0bd4c532f71348a3d45d79db87f10f5c33f7dd87efdfa6bc4c30f1b727b83ceec5eba79e4387c70cd56edb83cf3cc367e9af3ad9d))))
(br 142
(br 90
(k 7 10 0x118bf1e7566089abcc7526919bdd1e6642a1ed84a47a181a1de67764e9121481c78eebb1b5535a4201bd8aaa95db8e9846108ef27b97e8380d9ee5e42a184a8fbbb31c49d63cc0bb71040c032bc3)
(k 9 17 0x11996b9c2321aeddc1b5da4f15de27077b75816e9a98531b19dbaed14c9ee2629aed07797837bbddc298ec1e6876e0f336d0f5d7796653270a6ddeee5daed1ae86bbcd735aec9f73af90bc3bc5984c86331e653067a607bdd7e27883cd3c57c9787f31e77647e9816cb9e2864ef00c423bc032933b72acc11e6598f5156873c401a1e98d34327baccbd7ceb83ccd634c66a64f17bbb0bd666bd7275d6377a18761b15dd986598acf677bb271768def764ebc77a81ee06d347987e2b90f6ef5321dd8b55da99763cf6c5d8996a0786019ef4c2f29812dde3ccea0f361b6c0fd377d707bc6c1da462c866761b2190a461e0eeecbc0ef29ef75f986539e6baedc0f35fbd8093f1fde1e60996826a3864eb159bcc76130d99ab1ddea7764e95d86f4c9c412b43dd1e9e27b2c679e983dc2f2dceca73dd3c53cf0c2c4da8553134778d90ab523184ef6c0f3a10bdc572388f706e3c539e776bbd798961c9ac8c8f3758183246861ef4ed10c7783a465e34d2c0b14a187129eef331863cc0d55b0d4d965ebac43118861e1af0c53cb2fb7072bb124b46cbb33277a748a672298697aed173873a62b48b3a67a99a04d59786cd6248cc1eeb95f8f3159eeec9f1c2135aac2f697e1acda73dc430bc264e38918f330c2b53c50eac290ef1348f6c3597e1af527583bd0c7731c779788a463cd7483b49623214bd4de6ee56e3a1e59a61e6178d984cbc360f52ff1c45ab237b0e42d10a180d431b8f0b9c74431de1768d83a8652268fb4528a4606258b249208f31799ac4bc7c32b07))
(br 148
(k 9 18 0x3c5247e53158c7433140ca623211f4da29a68d7533da2996d36f8e2dfbb1be4b6b4b123a8a69a62a298aaa314ab9a2aaf45a75c713765e4c70aa7917e399abf275b8aa7918eba98aa2aebe18dfd743bb057be2ae599afde2bad2eeddb6841e2de66daef7a876dbdf1bdf6dbe0fc7ab778a7b6bd41c5ca2b314533ce7b647edc5d62188cedb7ae2dd759765de99d99edf0f1b334f6cde3cbb042793918ba8b7bb548d76a5a569857624d4a694262d4805c7bb106d554ad31f3455bf6d992dc4ddf0fcf78e298963b0dd314cf7b21af1c6b6cef9a655479ec7b3fd703d478dbdaca8a6ad1a73e4a13887ceb4bb7e2991ee2995a56bccf52550c716b5ea35bf7d9e383cc1e27e531f8d48ad5da99c93d57656879b0715525624aa80ec70bc9dc6fcd36195a7e23f15f15eab3c714ddc0f17e6c32298f624e08c06f63f159be78dea1e6a60bf1c1eebb7e2698f37113dc34bb63bf17b0e58a29dd99a3e7a75bae278978465d7bec1194d728291b118af73af908cd6b3c731cdc771d8f366dce38834f7985522b1fb79d33cd32a92acbde66d878af536f7c1e223bf8737da60f169e78baefcdc2f2eb082031e2439da5cafc75953b1f447b76e05ebad7b89d532b47892aad1fe99d8a6addbd70d953df1f75c22d6e78bb6ca99fbc0c7b23bf2791)
(br 134
(k 9 15 0x152b1079887ad528f16b1af5208d34c2168adaeb44d449ae84bdb1db1af4a1b4798dab55e25a8f91799f76eb4d756d4e983c58e56aa5ec66d68c71ee1ea260f51e256aa48c4d53db0f8b241e74a1e41c2d171bb1eb74f3c5d6c710e788951e2f6078d69b23ccad1ea2f30f533479878cf703c6b4ad1e78e9e3b6358b23ba536483522157998e3b4f56b0edb79e358f1add3b70ec330063d57590a6115eef0970b8e3590cee94c705cccb74335f4ea4b554cc8866b13625a343962a81f8dc74d58912d050cc73321f4cb153a91f5724d9914c26269571c0f5fde9e36e3490cdc3329ebd083c4b9c71badcdb67a149a7dd72ddaf39cc52987887229332dd0cb76be99eb0fc766f51e20da98bcdae8609e9af903c58a66e9af31b9a6dbb71fbc7aebdf51bec4c1b0b8dd0eb7db0dc2eb71ea3e8fd4e71c79d6dd9be094fc1e6cf1f0e48c860e6fb4cbdc5cb13373d764a8f115a3cd0f1c9ee29e787883cd0edcdb2b41c69d6e795a8656b6c78962adbb37b3)
(k 9 15 0x285521e221a55326aa1475790b6d6876cd542e99a6c51d4ad3262ad6872c1e215878e58a61e61e3b626962a64881df4a951e27fa77e04ed45cc285639b5a1114a6496095a4d35d2686a454c29fbc1a1f10f8ace6b44524ea95b833b8656982d50a6b4fc5d62e2b47b8161c8ef1e6336195972cb2fe744322d6c89823f0fe743391a9104c542d69be920b84c664216a245269a09725905dac89dde3a7e148aa66574a0f10c44e266f8fd0cad1682f7e67322f104e4a4d229af0b4a58914bf67d6c895a1249d4cc71de31efc4cc7339903bc7994da63b8f2c30ef1e2bc43f13c8f1c72b5a79e0cc5cad273f79c67c9dc37c7d79d14c26139dc6fbe0f313df85637cf08aa66d9981f87af42f776638eca908e14deed7b513d6b4a15690cca44ad95db1798ea99c7cb0788131e61e35b760ee155221da8a6179d1042f2b860f54897f3a0bcae983d56a6c9d53c47c4348ef83c71cdf61ea5aa371f2c1f2a56ac743234bf0cad549aec563ce83d4a7437654b3c619537d90c590baf96383bc7e774ddc9d62d695531a308e644b5950cf1eac385548736a098ceee842f3678f5175b1d4c2f3354e78aec1f39556b5f4d866289a3995136b478cebddb85e69a95531a315e4c12f9510b9e6bddd082a2aa68bb4d2a9c986641e214ac467760f117ca35bd4bcfdf5a568f21712bf1bb5e227b9bb1c1bbc9f8af1cf5b99e2f91e246df711bbd7f883bc5e2baf3a5489b6e552d47f1cfa98d2a47942e78aa39bba104a497b1c4620aa48f32fd4c3daf10573c5c2f1987ede747ef79134cc37bf1876cc5419977b3))))))
(br 96
(br 150
(br 135
(k 8 13 0x4b0a4cff107422dd6345dd4fbbc41072b1e208a7a892a92b4aef69fc45e30a7ccd7c9db0fd5a4a83aa456bb91c1e36e24e395c187e248fec41e28267b6cbd4588191afe23c5dcad3f16de3a58252480e82562ad496246ab507f8b1e5831c2a65833c45ea3fd315a56249fed80e429857a82a56129040c7890ac727d1f2dac4adbb047d15e5d58fc49956d4932723f1568e93d58c41629b7722f1ad1e63f1419b75b6e0745f60e5edddeee56ab95b6e36ef6b253b4e562f16b9934e7e3e9047efbdac922d398b6ed7cbbb)
(br 105
(k 7 13 0x16248d8094960adcaca94fe58c14ca767892b3d5a650a576c5de21cb630d5b650a542c9f4a95942c94fe5e18424ebdb0ea8397664c932c650a576d3f56095565ba0d081d332cd06643519896741e2cb9fbb)
(k 9 18 0x44b558a44d289abde6198d671a528b62416beab67c94bda12d6875146519b96b7315af5ac63ab14a9b71de0a95a6a8e2384225a953c48c9492846a431a1979aa92ceed241d5b97782ad21173766b3e5daa41dcd2ed7a1259aa4ce65b4cf5884a951e2d3285be421952dc8e53cc8432b3c495528f10854ba6d656aa4d5a5377d0a64c50f19f2b43b996b0bcdaf423ad2a658f2cdb20866c51de5ef66b8876c6208a4ac3b92b54ad2f13ba52dd3d5bec999079b2ca1c59fbb04d2a3b1187ca73335cd65ecf129cbc43c77c8186362a594e5db3bcc5bb1e64ca85ae4cda8d68fbe4aa949de6e7e4f9334e31eb83cd1f2ecc26b74bf72a4126d95df1079b24441e6a1074556b4a6d8d296569f164c682625bf1085a654d3469a63a2b9fc3850ad292690a619aeb4741d199a83a573e24adcb5ad891fc6b459ff35ce10ade7895a767f10aeaca8ad83336cc851983a57871a5692b564f5bb12a3b6732c21a9345aa531aac358315c8ad542adce22cf7cc55bab46a16b88feeca5a903b76638512cadf89283a1307454c2258561d15074b48a522f695a3a9261a693b4d4256909054753f1a6dc832b312650622d635e0cb7c32cc579fa96126ce798fa71ab0798fc7114898fa920e9b836509c47995a89b71f8ac96ec150e8ea2d229482a2b316bcd1bead390b44a125bb0cc41311950f99bfae95254788facdd1b120cc64c8fecc8556e186e57bb339d)))
(br 156
(br 142
(k 8 14 0x2cdaa9934704dee5383c7161449d5179e093c6677c892990efb62aaf32f169cf79d662829c502c74ab0a698ee93aa1f4745e2a13921554fe6913ee2cc93c704798664d175eef2143c43c5ed412a50abcc1c0ec2a85b2ae598cc4a6e365371e3c9d489bdcee3be6cef06ec410afc69f7b9789dc245de429d82c850f415313ad547bf137b8fd53c69d1244c7ee87d49ea66ff33f8928f33f7af333578e283cc859eac92d4bf44893b8773dbbe4a63c6dc5ed178c44117c2d3942851f578b1c792083b0b4e0e64ab81b1d1f4544ed04ded4eb277793dcd51e20e12854bddcac1e622b277a992158bcccf3bccb327a9177aab98a53078b24addc4887893d77ceed325be77ddb83cc660f16e7b7057bb5dc3ecf70f1075e21a8cbfdc659ea4507998abc4c535ef32fc7cb)
(br 148
(k 7 12 0x1fb6c760f11f8d37937acf9dde47a64ec0f284ac7ec656a676e9c0b3e8bbc3dbbc9937ba98bad7b1e175d0ef9d8e299db31eb8791e2059ac3cc3c405ebcf16fed93b45090aeb285a7bb5be760a8858edcdf23d427650b197aa1db372449d89245ac9d4cc1899df2986e7fae3ca44916ba7c7)
(br 134
(k 8 12 0x58aa4a93126534a9589f95255bd334f3423cab55238b255c2519b0e9c9e22177c9ed4ef29db8c312d3912b156c3866ae34dfb94edc4f7d95256c39bcc3e5874e43eb8df413715ac3a7173ebeef1e4ddabd1fc39bdc1ebb443d38390a6b37139f220aa46d792a4adfea9a58aa49a3cd09f992a90b554f20f10f391bd28553b254ac49ea3cf2f1c9e2ad04d5bbcc1dcf0853ac9633a72f55c1e6cfc7214b1a937b302c362eb2beef2c431a7106dc56c2c387942a9373b)
(br 128
(k 7 12 0xb93092409a4a2694db1588a25a90cc4aab425e83920aad497acb15b0cc87e3e9735265d290efdf5a995e2549323fdb3beb86a650d76edc3515e7932ad3497b978f22136b42f1dda2cc977d24ad609a8093bef8269dab35e2cf3075cfca62f1155dc33c72b9d)
(k 9 17 0x8517aaa7ef6bc2d099abd1946b5b225085a25fee66c2923a73a1295216bcd08cfcd125e44b3b6626914c25681f726cd9972169f56693522b505e4c53e8935a15dcb6966c5552e512c34a1a93439dd34f44497d1dc278a0e8521d4915c489a0aa489a121d9c90a2b314d4a6b674a94e9526bc510a521c9147439229a4d4835a1adcc8972631d972d19f2568f737d0a549feb95ab902c7ebc4789bcdae0ecf70c42667978cc7981de3a7f67330e04c3c41d51d89431cf307c92578b7993b4c63c46a978ee61ddb3dc9d662bb80e2fb33190bb63cc291d8ccd31b1b7b9c2ddda166d8ec3c5f6e1ba44d79826be41307985eed0741db3073f18cdda07770d47e0fdb0161e76570e1f8952cb4112b686db73f7e5bc8a96bed9b36e0f316e185a0ffdf0a20884665b92aad08d587042ab52269fde84ca24adca6146d2f8ab7f9aa4b715878ede4210ccd4851d61992d4d52297ab54112b68fc56e3299b0c48923504cfc3b2b294ae6904c770e121481e6a428acb5e41d14b58fc50aad124e23cc8538db81bdda7e2b251bb44cce7456928da65bda36e161c41c90d4633a14894668a04d7887883c773efb2dc1b17bb9a46b3f1bb0a10915dc65693248a7fbb4d94283cca6ee0f36902cff73af932c7b477350254c5bc2b2c25691890aeb1e4d5770ccd70a69841cb63fee5f331bf3217477a8a62298c79b2cdb3f0798fc1ee9e238c7f8d2db36e78978afb0798be63dcb57f11e663dbde66d8fc504f23c41ccb6485ec93fc791a7)))))
(br 168
(k 9 17 0x65d48269fb7d2e7454cf32472c9d3bb71347e65a9954c229b681e64259b0d2cb961d68d632d2eccc33ba5852140d0641d61209ab58824f11d874b1c6c5de1181e77852851b1deda9c88070cc88a6c10fc65e44526acca625e1c28423f61acd86544b0d8c6764892c710cd6b5ce843134e17497a8fdac42eda98c68929db9226312a36a78e01b25ae4b275ca8264ba5b361c399e59a567899ec71b1bed9e2656984f291dde3cab71dac35d4acf2c635e88ca7619888a3cd68a9dc789db331e3c65b6954b156c8dbc1837cd2c624b38721d2aa9612a95a63a9a1c6f5b31dc7bc8e23f0fd2c5338ba80d1db4d6ce869ad32d5a4132d5a0ffc4cb298ff347d5b8d35a3a904ca58d6bfb104ca43a2e697aadfe2321f8435acb6123ea646ac5b909824b35478b76d18b0a97965b96fb6568b52c0713be140c664bcb376b6ceecccb1f3609bd5af1f564f95394f5623e14ef0c37691cef09ef4e04abef71b0bbe14ecfe2d763d599a66d499ab185cb539f)
(br 174
(k 8 12 0xbd226a678a79c196a6d3ced8788d7b518a558527cbcd090ac96ba26a4391246a766395cee198ea9056da3590e770a31dade70c31d4866da54c2952f3971e42a744c9e53a3c5b6c64aa75ae1e3864c93c5b786ee548a1db6d83b72853bc66ad6144ccf9794b2767991bb629614853ccce594262b66a4336d092d61fa5cec18959e24b12f2c771f6647a64b52cd9f4a67aad49ae11f368456c3d288e878f4cb690efe6298557b93d562870be778e2a96bc730d8e4ef37336dc0347b32b456c60be84d2bd3b9d254509db6e1cfdea93193abbca187d72855a10d9b6cdc2ad08eb2b8e63ae49db3b779ab)
(br 162
(k 9 16 0x13eb35596665cfaae7893ecb5582b861e5eb7754c36daad9641b2d56324192b56562f60d9652d5e68eebd278b595b86ab2aecc8fcb61b52856e62d694e99632651a5bb042f15a99320395a5cfa3f2ca765d988fa7024d94119cfa1f0ca14c9439a65d89969f4143d5b685bcf34f18323d4f664689b3e8fcb29533564fe191a32c76d4b34fe29874a34a1ca73f454936cd662a3c966bcb23ecca5ab27f0d84c53a98ca14f3b32353f964fe198a9fab55a92655a5e9633c63c9e623b706b1ed623c7894fb6c656a9c06ff9d6b495a7ed92c6f6acb10f129882c66b2b4fb563e8d2356b5594e7cb12a52c36a09258cd71e5898ca6abb7cb912ccad19669565983864c22aca7fc48f29e6956c2b9d7b83e6c5255327bcc52a83ff10b464954f93ce3f346b32ead841a8c9439a61bd22087cc911d284b4ab47b69569bfc49f489871f9a4cb0ae7fe66592a3f16583b34ad1930d584d0b25aaf0cab65d9878cbb32853f87aa2993f9643e1aaea5e4692b5439a56aa5e4759e64ad38fc55bae0f30f12c67c5358942bd2bab831c56e60adc7d96e3cc45832a4c1a74fade7896e3c5ac5b8f1279d5b18d6772b45f5656c1d98660bdc6ac359f1acad2b87c39d)
(k 9 19 0x4cd4adc1f18521485ada915b0b6ab72d5833ed660952d5178e0edb3cd50abb7522a76ed6de0cb54f9b25ab05aedc7895a379c6da9126b2991ac7524ce095225d391c85df69f254b18ee3c3ac785ee5cedd4ad60edf2c1d9aa7c614856a97b4212c4d492b82214ecd60fa7b94e5642a9edc390a0f8ed8ee1edc2d7ef0f129982b51fbe15833d4855bed9d86a42839590a53fef4b1e492d73f862ad6f3e992cc6ba712b67323351b666b2372d873e66af6aca736d633edb82439672a659ae9c4ccacf9ae875bd593e770547e7746ef521d623e1f9dc7746ef50fff12c48255904cf87fe20e4faaf349f61b0986ab4f95aa8cd2091f4f5653d0a64ab9f6db529d6e5baeb32d798b7ab2decd7c906ab2ce3c7ca74f9ab0e0e106d58a6191f6a47e28ab8f257d30d66b58d21d1a47acc94b3c54d2cd826d1c6d58a58c6a2a488d6b1af2cb546d991f5643e1b08b355d09671a65c7966ab992667d56a458c694c07ed962dca3b2137689b5dacc1178798f894ea1316a61f0c9916a3cca92fa7364d9a1026ef32bc4bd36684a999306575ecc36c85af4e50b199ad9b329f0edc21377a596ecb2df0e845bb596b8664d9ca86fb4bcb59d4c78b75a9b2b1c1b32a4a75b9687996adebfbca975c39f85082476be588253074d23ea487682d74e35dae7c58b1db99acf23d6e2572582cf3130454f999e7e692e592b7d95ed5c8853b5db96f3e344798bc33771a3af064ca142fb79fb329dae9f1d45f6f5642b042b35d3aacb760cfe1cecf1))))))
(br 90
(br 156
(br 129
(k 6 12 0x3b552126d8bac4ad1e250e194a551522e276661accc309acebca98f6b2dd1e5b8f12c53f86b33b1663586d24a35ec664abcc65c87bbd89a55b333)
(k 9 16 0xecf82a2e8f04c846a3d8d55c2b590f693b8ab71293bdbb63c1b4d966662e4d9aa689f4ebda6c762b511ad662b4d932667e15827666318d677e31b75d886a31c74fc632d26d562ad60a826057d20cc63a02854b409de72c9bdf04d4240dcd98c5c0567474172d315369a579ab09862860d66fa4d014b46b0fe0c31b361a2d4a489d172a53a364e82f428f0b1dca91fb7d6e3736276cc9d478981305dde74af9f1b0789073a8f0b7b025863b87884d87365bd581513182359d50bbb1e0cacb306d5336a12778ee9b17094d6758c4d167335e3d942573a47acc8fa1a9063068f3dda99aa8070dcd9acd7083be3deb84abc5dc1f9175c6522af1272f4bc71c2a8587e366bdb830ac626f95e57361cb5892766d9dc15188580e5706039dc778f11f41706cfefc3fb102563b60485c7db17b024bf1b9b277824ec756b1307e266ba0c365689bda6c3f6b1a44277a62a89449c75b87f56569dd735e2a822cb36c6274fc1d47aa936b2329d5049b45339105c136d8d93a3f277c7859864184c6e6c992080e7e0d6746acdaae25258c4c88a41ad0d23c5cb720908c6b33f331429d830fd3b562aa766cac9de572b49421413b6d))
(br 168
(k 8 14 0x989d8e365fed81ca2d78a36e28cfbd95a20d799f1ed65bb18293d9a866033f478b28f0cd788cb9f5a22e0cd8696b2b6747b60d8d589a26cef0d89b3ac60a68183a0388eb422de9c1114b36e4254a747b19d693f82135ed676e2e10a7780c6b178f2dd5a35daa746b4de09a98eaf3d91e9db308eac1319cd9fb083f20d681b521f88f2b5e1a9dd8c67a692a31b72b49b5e136b67dec0e8cc9f137b255ac954fed91e77661a934820d80decc63bab0a2037b1fcc7e517b13076a7c47a6898d82a7606ded1ec11f99cdbc89135e76bc15b7325533e0b87e7b1b2a56f3be0c834fd998c0a8185da0e60a773c4cbd09c183f130fc2b8236478fcce6cd74d9bec756aa27598f6cb7318d8ec479dd595a359b6d)
(br 162
(k 8 15 0x18ab17930aa409af508c67ae0f92e4ce79b6d875e0f56b95ab11e33e07acf30d586589e48c78db8118f343b61e655225bce8f127543875e15226209988f6cbd260a14f2911da3c4795ae1c7b595e30a749d9ee562b6bcb59f7b358c22fd84af44cf72b245ecd63d46b3567c6136943536e8f9e65783ccb7af3b9582cd64fbd8f102c5110524aa578654afcb12b478c88461e2dbb70609af2b10840c56875e5624658b3e778c266f654a54d79d41abdaecc691dc163ec5e1dd9f3bc2359895831bdd6f623b0d5224bc88eb744a55843511c8b59429f0799840c6d1540ebf4492f83154a246509070caeac91359426bdb6198706279c1dbacccf35af7922899ea489093b62c3ab63)
(br 150
(br 152
(k 6 11 0x13d479cf1544c4d12818c2dc6466eb337b18426630778fcae67364d98c4ef6133db10a4a3db09d8b22127445a949142430a4d9af3dca93f616b)
(k 9 17 0x9f1f8ee061c4768f1013be1edb71f8798f23d4091e2260ed6e91dd3b40cdd213a768182a3b47882224ce899586d132768f261031e27650844a110ab8561da3bcdb23afc6ccc79214f33cdb61ea5ef038aa794d2455c798f291284619b1ea06154afaecf2dcbc41e79f3cc612e53563b6464f336c27bac9f1b337b19342468d6b70c4f561113ae48ef8d93e56277eeb0387e164fa746c9d2b1e61798d84f7e0989d788bac33133befcd8d72eb09db836921586f0679893862b47eb71b04ec24f89e74ac163c60c48a844c1a8f58309a273642a44911ea09a152248b0999427923db1233b448ced9f23b076f24624a444d063c44290ad5951eadb084ef0dac628f3324bcc1efbe458e280e1eb92bdcb91e64e8798d7bf6e0e526fc5e624839ad7886a3f1247f3d41da079ee128f3cf9b2452a1f5aff76962073d499126745f978cecf919f3a4ad8cf72b2550a1aceb58d6767f1127346aaa9ef27683cd8f1154da48a0922cf39215aca9208fca149b1db0ad0a6b6de1b19066b83d463bdf3d44135bf33467c6cb180c8664831db0cc69920cc7be9209f5c062361bd9061e25fcc8eb22894fe085611b183d4ec23dbb7ab))
(k 9 15 0x1ec0f32b35df83ecd91e2186d4dba9831fb83d4f8b250654ed95a64ce8f17bb70925adb8d8aa27479df9596ac106ea76c4ecf31e478982b52d478eb89a548cd876dee7cc13db6c0f56dbddba7f0c2b2f5251e995689acf2b76cb7bf1ba4a51eb6e24d88577fb2f21f8a49c449c31ecc30f349389861e75b9e30876df3ba44d5e9ed15677a56de74cf5e8ec4dbf2dd7f3a26bc99e3b6dc118cad60e18bd6fc3331edd4cd95258bd8ee1ea4f51e235eddf85ad6b58aa6d83c32a45791285b41ea3341b6c2fc32c53a3c5eedc15528667ea136d346ddcac4468f5b7d91355ab1c119e7e0f1ad06c3c6c4129fdbc885e35a0d478d885e34ab1bf2b4ab861f3079d0934633fb79d1244d31ed89a55285270ea4b7178893b20e227353aa9a104d35b66c0560dac3b3587d83523daa8c5210cddd1f0a1784d9b6b3058c663b790c736db66289149dd9274fcd258de9666320e778c6120f131c88c6c3a949274c6aa276819be4d63c415044fd7ac6135ac513bb30ec1ced65ead7c37918c762aa253ab12b6dabdf)))))
(br 156
(br 84
(br 105
(br 148
(k 4 6 0x1423f2fd3eee508ff1d0e0f1b7)
(k 8 14 0x83970e1fb044960cf32fc7883f91cba729d7e6ef03e5d78a90bc41c048398c88823517c290ab9a14ed3872776e71dc73bd439c79f47a997bc429f1be2e6f9395e12bb8ef1e218824250da48a227351309cbc56ea62852461bdc304bbbc269f0d49cce6c1712a1d6e20e3882ee1f80e779d5782e77a19ce61abc495e25784acd5e20e54a761c5e6afb721d4260cebbdf52a57a990d5322f1c19d092746562c3882ee2c8bede941303ddd8f7f0604c674e570ef5e19d4ac644b96fd280ec729cc57b1e2bc778723c67cc529c74830b06b8a3c47e233d19d7b))
(br 117
(k 7 12 0x1889d2703e9d6e6a31906bcc171780a35073127d4ef20a814a75f1a127da4a1bd9d224dd3eab4d469c5c149062359f1d8722f32f4ecdab9960f10bcf82e879b5586a054390fb618df8969d2c850391e1713af3284b921f0c1de465973d393b61c3da04ee9058a41cdf170d18c0f6ef8720c5cbdabde4e31a0c1cc5046318cec1e35660a744eb7833f)
(k 9 20 0x20866571d81a82ca4194c96fa0994c0941351acc5350c43b41d7be81e1b284637bc3f0d98c0a029a6941f839dc6204b4e290eb1b518cb5c50f6b59237b45474dd1ad0e3d5bdc831ec1cae2f77146bc9b5ade82f426a0a80aee038544e690fc2a693d2509a4768f76a2603ddc2a3c4a10ae180e3f0ab184e31cef02c19280b0b82e7d414170e8a97e6bb50569477351ba4d20a68beab494b674c3295864a2ad4c1b8327c3b86fa4e8956a0389694b6a524149c97b57abde8205714536934544b2b5105d474bea1d32ef443a4906b4295080eb251284e449699d0c682ea4a2093d4a1df43d287b050896eb23d8ece817492f4960a12a0876b4b4dd2085e3a2d14c82ea509a4ef5a56afd4e6a94ddcc335714c449a19d0ee9dfde6330d578a20946ded4d5e4310a9124a2c95e25ad21e94b47732d2c7eea2dcc40f31de58898ccfcae0f55ea5b282abd5795eb21de7524ae6ac2249441117a08a74908505ac03b1e9ca124bba594e13d0944273f05cae538f36b0ee3bd3cd2c0f0eb3b1331c257727d3af66b2dcec9d53a3cd63b132f9a7d1e4fa75ec763bc789bb4a729cec9d7b4921d44a71384e765ed7b412851e12d3a5e183aad1f8bda876b41332fc964ea88936e2481cbf27af633143d22d124833967a8826512587437b4e21a9797f3a20841bda271b1246aae5f8d674512f9f04107bdac98f5385)))
(br 66
(k 9 18 0x964d84e2fc54d2949bad5a9a96a3f0d97a3d9f9683a45114531dc5419799a3dbe8b56aa526c548a4e1f13b94896532c6f4d6745314982af2f674d4ab25a28a6837d9105e9a0e8a6172f14be80a5a25a2d49668f01e1dfdea90d4278af60e8b52c2f6b0a58e14598e83c4b3914d078a53b887e1709d4e6c3f631340a25be8a68b52294834e8f135a632d483c4d1d7b0fdac1dab31ec4ca69643b1c28362992cc6922998c7506d37fb86a920221524a2751ed369a260e9d7647b25dabc8f61f83b52f4c4b1304f7e1aa74834e13c7a993a1d3ec18ca7d63913104d6663166134b12dac2f13bda0c3f639d0d427af20cc73a259ed1e63220fc5ef61f8bdac774f86a263dd9a582e3f63790d53bc360b07784ca962d9a58db4ef3f04d2c5e2093b585ec70a4a638171e23bca743d984a3113619225f31d30ea4314ef075063c27ab5307784c2e188bc1e6fde20e193a9813531b9b05de528d94d798251329af13f27682cbc06a983c4fd1e4f061682e29532149229a093896532f142bc55eab1044b4e7ec6da0ed06c9d4c9f8110e9bf3b9953bc051b2743bc2c9dec539f8bcc124514e3cca79eac35586d049c50bc9396fc12210b86ce4bf04c134e53af1295dcc47958842123f09c424884898b1bda366a03c42f213ace6d565ea61c8d4355721c361294d789f8165f0606cc49b2cd4ea68527274139b2f309c4b4ec73f0fc42132f6355)
(br 150
(k 8 12 0x2589a57330cc6c26998d7334b1f842761d98c6db4b71f8363b1fb695a3b15ccc7ef21db778c6361499c2928965ed06d3b1dba60452d8d063620a9c4b2ed0b0d90a45173331077b7794e360e366c34b17490ed062b8fccc4525a0c82319fb688aad2ccfc391094a7ef2108c67eda5987e76259998e14941b1d8976620b1a0cb33d93642599f99988a17b2584a3b05cfc1527b303af7064286c9d64ec6933bc1de34a588a7633115acc6358ece21f8e98c571d4fe44c4331d89a7e2dd34c5e49b084d73516a58ae7610a284a418ec84fdb4d70b5dc85128b83aae04b6ebb46ed255de773b17785cfc3f1eea5366327490623522a6cc64e4ca453a9b0960c1112b19f81221335513)
(br 72
(br 105
(k 7 13 0x13a17fb1efcf24884d38094d004126b3e8f06cae1086c4a7e0badcbe0c1b2b836612653a6a4ca74b4b3253f13a9a4e924b4093c9a9149dec2f327179978cf56196e3f8314dbe37360d8b4534386b364e088fac94fc3ca64d47e5ec618c5c17212282f8726d7585cfc268090a424ed093533)
(br 117
(k 7 12 0x5a06c5e12bf589a82e27084664da3c9cc44f8685cbc04a98ccd534189dab82e9de5fd3a3c3105c9c172f8305e6c853b21cb7171a99a297e03c267d1e0d8be0c5317986c9e6c2693b190e769204a1cdf0bcda7d2c12a5912761d9779bed2c2163a70854a04cea44d713d0c18250d9d84b06338f3f)
(br 99
(k 9 15 0x2f1ecd6630fcc73bdfa8ae1b3e2358ec3f9b2b536fd435c161114fb221f94c63418367b89b83521f8366a2d06d35e45315cd70a29a7b89ac21ac88691e3f0fcf68f8531644c4453ee080a0d9a8b49af207983bcfcf6bc56e15efc8f275dfadcc46b9d8503cefc7b5e2b7792fcbc56f23bef738ee3506d120d94a981d3114ca55c211789876ebb41b5de773b05aee872ef3fdda0f51d978a768bbcfc25770bbefd623d8fc243b8735de51dc693b978ee761a9384a7ffa43f2985eee17ab8024fb9c4d054743f1de287f6e9b610366a31a6c946b2d14d7e9af23d8773f830bc9aa6258ef0cc752bcc2995ca41b3514c365e3d9f952793193e384a8305c7b25771de6c1b34c394a269153bd7984a50be934f88d24d1fce89b8352509dcbf8747c294a3e95a7d7eb3bc350d0fcd33ac191df)
(k 9 16 0x350799769136e173303c9d4fe28756eb34da0cbc0e978f66aa22149c5fbd9782edda08c299a2885331522e5a96429dd3ad6e8f3b0d4138efc52474d52528b52c21479d802666ed0dcd9f8a25b8bd348f4b2dc967e38adcc614e7c87995f253a3cd7a133ca1d714cee7c5a6bfef987ba14f8f69f47aff29d6fbee7891ea14c933beed435d3a7d0e2bc78f63dd38f73e2992e3f70ef514cd677075ec575bcfa1c4b29c7eed21c964ca85ec3358cf96e878fdcf0a258fc1d29b48a66a5ca95447b478afbb47b316651fbd48526f17fb937b29af2328d47d32d488a658514cea17a28a6ca3b83cd943ddfb5d75aff077533ddf8f6bc56fbef7387e4395d947b45ddb22621f9355a54ab63c479d9526907a595ac531685ec7126b598e14150d4fc4b229461429329f4c6443aa588535512856e8f56a68a24d3f7925))))
(k 9 17 0x211f8bc2f298fca43f3909c428a0d8bc1bc941114c6089d43a29be8eacabacbde06d948b38f768a62698c3d99cf114ef98085e6b911737bc3b6a3b98c333d80896b9b55e606d1ea607d98b34d0755cccc7bb6140ba98fcb74c85c7e2998e15758ae4b1f82e3ffd22998e1776825cfa9d4c10d3a6d8cb7835e6da298a67b084cd758221d2cdd50a4dddaf262138291b0a4622e538095e73e0269f1cbd4c35decbc4e25eed2749a77df63d989d1b114da5e3d93c18361f8e436da138fd358d24db084113b1c852390d0ec9663a61149c4d5b97c1852249ac9c4ebd97587fbd4bca73bb30434e0fece1d6e272b84d0d12c849b3f010847e6266c24789a31c887bb34187ec73a920eaf8af441ad18cf63f9d1047eea3d8cd35e4258ef4d0647d98b33f33610fc96105ac960eb479de998a1783d2ca76b0fdbe7766599661a3f1949a426643b1c286619d6a151e47a9cfdb4942141dfa612d993bd8365b82cbe0c390d85de2e3bb708d9887e22cf97a982131084824e539fb18011d0a9c4411283a121a26a1c99a1429094e873f3355)))))
(br 150
(br 84
(br 129
(k 7 12 0x1ea770f701c673c451098cf6c63b569d9e20e2942ae56ce8f304a3d4d123094bccad539184a3b4788cf2c253084a0e128b95ac94ebde186a6108cfc6d82e3d44c2b898f161a48c7332dc78b0d05ac75126dc50b1524a20e2763)
(br 105
(k 8 16 0x68ae42530ac6fc64d3c68c7a7991dcc5c99d4f87ebe61a9298a9d491247e2ba7c798184e591c5d457050e67cc102a0a923bc213a82b3e063c49ee754e804ded2491c6a0e171ee3aa9c7a96228ced1251baa051e2262b89cdb1ee1f2673660932c12730492ee4cb041c5ba86c441750448d3beef144820f4f9653a553b862092b6246a669f6d8c954f8923f5b9292a4a9ce7882ea4a91c6ac217ebe2fc5243f1aea82e257b9d832752a9f1049f1a8387ddcc3318f6ee0ef5ee4e4e9d495cfc71853b6e17e8393a991e2cf47ab)
(k 9 17 0x7d1387544d231b28ea65412555a9d27586ae65b0ccbc730e9c9f6ef070a44a2e960f1619d825cb07acd83ad6568d60c99ab4712cab118f1254760612adcad1a8393a8e27832555b86a201996ab2326c7898e667ec22372cadc30745a152b4ea3135be6538be68251750fc54411d2b53a6b1d72cf6ab35912544175254397513a966bbb435105d67483a2091cd64764208769f6b1e229d8f6c6bcb12ad7863bd5da876750d5a4353aa8898969b295ec20ea9f8c6cf11c63070ae199ec99bad1047e208fe6d576e488c71ab526d3f5b964af2027366355bf116b8a35e8ab64409cdb45ecbf61d38538ec8985526e91e72f6b778a6441da5349365ed631d65ed0ba58c69f9de6e9025a41674940985ef689b4120ca714bda41ad09d9b31bf1163060dcd98ac7222d53ac604f15ab374e5ed7b1d0532252bd98c563430d293602895849ba9ad01d6a152f79f30f7427eb0ab8828fc4740ae1a7cd35b3a5a4f94f5a2c474b153c6af4cbad9127687782603c1ee918cf77c49b4189b07bf3da4da0c9c9f5fd5ce8bf9d613513ef6c31bdc0c3c5875605e7a8f78b0635b6d56648d78b07222f70c0b83a97d49)))
(br 78
(k 9 16 0x1365ace8971a2cdb8a23b1acf78eb5225364b5a4aa344d5ad68776e42598663b9b0e674d4b74d896a94dd9cc87b39114cc33351d86a6322259342690486dc410e5362e3192c86b44d0e52c773205d34826ada1c9344b41134a2410cc0e641cc68b25af61ca6c517b1711ab7411c932764204cd69a2b66cad9d04e45447b35a09abc8821cc8847329d02637361a94f36661080a21356301a417b134841b3583550549a910483bd66f201a0937626b0a44e258eef6ac439093589af20daa872416d09af202854390935ce8724155bcb9a6192c096752c9d6bb302c97062e901b18387c4d61dcd9564b35e18164b09c6cd7064e8e4d6c61da0ca741275aecea403258361acb42e0c4b275aecd852462a08c29d4505235134929c23018cf2c1d1de1a5875db14363962f3c36303aa94d2a504cb18f0d25acc51c58ecf03a4b4e388c41d2cc62292ccc613b0c4d72f1496bb385)
(br 66
(k 9 17 0x1882c1eeb3077cf76389829611884203256b14e132101642da13484529236a4411c9109622662076eef256304a4e85aa93b4c613490bc42db60c1746952377ce8990a2e5a2f68b9a872421082e210d02e5a26da10849288b83b42cb584bda17058b2359104ea42d1f93e72c21f8423f130e42de4599fb6849b30244c21172a42e14941d128c61d0b0d4e23f3d8998a583b5364ed6ef09c182605e0c26921684db41096b08c613314b1b09f35429284a13310424a0d44c6e6c10a14b49135084941fbc8421385489884229042066ac2d6134212d1ca489221251e50a488230bbb53ac6d42e598b18aa26c4c36921ad245c1de912a9848424b5892611b3583472cc6a094622e1b7b006d31b9b0d4132502e2662d6ae177818064d89b0d665ed1c86a12aa01b082661859282662f6188f6a91ec4c3693064f10d8825d24ef099f89207364c926ad8c9c3914614991ec6563075ae144d1abc988b2311e4b26a452753e7218b193b06aa1089a451a8ca91026353a72f644d5872358335b086a216d23)
(br 72
(k 8 15 0x3f14a6914d2517b0a4d36634b587ec60badc517b1f96ead085ec693f3de1ed34a30a28d4bc8f6571348e3acca85ac3f630f6d23dae5447b4d791ed0a32d4c8988962d138767b1fee70a45b7940fe6df8af4277bbf20ef0d88ed6094ec5a2712c366bfa43513de5df0ec26ff1fd24fa6cf7bc86a7d094d67bc9b419af7e448d0e8254bc312ecc238f52fc7898b66d635b0d8e146b4da0cbdedb63144254b31e189657b3a9490d49a274091b3506cc48a4e07ca6894367e26acccc3f630fc661b8329c024d46d1ca72758d9394e21339b552b4920852c9d3bb307886ca72ed48edb19bac370607a813be6a228b8844b499b6d)
(k 9 15 0x8c36118b8362bbd8ef5a426ef19accfc0bd69a8463306c526a258b8ae4721044121d6a7779fbc96e0186cfc33149ab68664705f0c0eb17199bbceecc0588cf6866bac41268ef15c7e3af634844912904b5812c70a058123bef8ed1049b522ccec416b31c28466ef0b914b70ea695ccc9b558cc5119e18af66765588c6635a9eccfd841de0b52c5c0b3f12c6c4b2312cae76da1a05cf666024cc6c108458c17833d9181b3300c9f237b250d423019f80b5d60dd385cae661aaa0769d90a213307695c9d226b5998b8762142ed6a7332142a0f1216341858964f8ae3b74c7b4d99a0c7119b18d838bda0cc6bcc213d98d674e429e6dc852abb90a8e37586ded066b172331094525713a58d1c0858d061612819f861012631ea9e24a0e948126b2103166420192eef3b1769779363bc4b63418d83ac3bd360dc1966d62e92198fc3f1c90633dda1f8e674cf10e4bd67e59ce9d909c9b3b1ecce44b30e7f48413ee7bc33208ed12c7ec2856d10441076824d3f1da34936a445268462286872435a118eedc56d9a54ad9b449fb083bb3284660ef4105cfdec3b59b586b4d638502f5a659f83bb331c2b6928f6232ccfc4d9905c420fc7a8ed114cb53220e9bbdac4b35d98b74d63850830a1d2dd35e459cc9329bcd42b69884e9b12c361e606128427b259f82a4e0e884210eb09dd982ecf2383de39471b1849e0c6d2689a7bc2112d4942b36dc2b1a4cef)))))
(br 84
(br 162
(k 9 15 0x1469438e8d2a12d21cc54f8ea345431a7d077e55d89aca1873511d8a8d1ad96fa419623e6b2220c14c31d294b6a4b72c69c3769d3f96a65bbda0cb13ad588753b193e648ce9deccf833149fa7abb5041a7cb619864fe5a99ed0667d5d49862c963227564a7eacc94fbd8abbf1f8a49426a4719c1ceaa93a2f6555495510746a9244878a397a076fd3e0e46a3d0f96c34b27ca70915b077e1ad889666f6035445e9aa491e7e476b1a47e659a60ccd4a95a3cc0c553053a7e4b1551c8c95c3ab610674e3ac39fbcc59952a847587174cfa986ab763124a54104e82498f1aa8220ed80d3ed4124e5d3b586a53358d71e50c3896419fc304c96309987a8969d1e225e1849610d8920f3e24906ddee14bf1d43f6cd3ed84124d380dbf4fa58829f53cb0d49d9f3194297861620e874b21d540acea8524893aac5049f478321cad5f8ef224c20e3345358a7efcb1cb070dafd192921ca08fe7a84b4fdfac45529edd3942b1cfab6d)
(br 174
(k 8 14 0x4dc6996fa01cef062f158807a558dfcd942830561f0c128d66c130f161bddb8ad273451c3587296deae74c320df4831d2253a5b5256ae4cf031dc788ccb10ba9892252768b8d28f864e8eb870e4d96ab1c38f0d29da20bb9b3b7367bb705950ce942ea2cd89393ac38718edeade47524b04078d8cdafc5f59bb72c6ae445720f0d7e41dbaaed48f65b3c5361e288eab5bba95ea45ec182687c332407bf61cd83f9b3ddb8e23d9f86b7aa1ab9d5513a472a6dc4ed9dbf8320e3c1b1285eb11536f2ccd54a76840e9db0eb86830f19da0d6744c4127079b274c3871047e4e58a391275b7ab6d)
(k 9 15 0x157d254d41569145d4a721cfc8e57651d54e824a8f8a34dea8303cef1d434591f12d0665addf69568d9de144d4c457288fda8bf991466c6a53ba82a0d9546e09868315e36a41adf87f56168d6dc155be1ceb09325e94e1f8d29df644832870c8361c6d480e4fc18a61e7361291d0e3bcfd58265e23f11e253a703cc3c66d4eabcf00c1ee3c4a6630fdb97e9f055ab0e4fdbe1cea499eab2dc3665aae9cafbb4db53937629f33d7b560e53aac7c1e2333da0c994f87eac573a94e9f588394eb11f91c12fc952fe7dec47e1a99329f8329ca7dea43a9c1ccf538fd5da94e830ce6ccf558f787bd4b75386cafbb47b1878a75831d54c1c419c9069233208fd496e1b344a74e5720ccf5bcdaf300ca64dd3afcbf53a7eac833de18393617a6edc7e75545718d072243a9ca7a90d21d4e9f15eff041e258d5b0e74cb41906539b5e6046b96ac3329a766d06be4a75590f9a65a66a4ab65daef513aab872b9874e4daaedc7c549973f0653a9952c65fa7ca6538950f1e99ab33c495315292262481cd83b683dc3d4612301842661e23092403416b2c40dbb8ed4cd7961fab6654538d14e770c5319826cbbf076c6648bceaa7870e07ae594f871e6da9cc64ea85eedc4e95f0c1ea688f17b9f85)))
(br 78
(br 168
(k 8 13 0xf69b14c1c8f538766a323dd491a9b26cd6cb350e466489a89a424d8bd684d83b7114a31e5ba3c4b07275dc2a2598bdb08821a8ccab4da088296d247a0ca960cda75349b5595c548f4885c6a622991b680dc889d31094213bcb0970d2c259289662d74e26952ad20b5836a71e2692c6b2912d8465d3b68424b31b30ec577bb7850b79de1b63066208dd3a993ab783193668f2c53b6ef6479eeac269d507521ace94ea9919b55)
(k 9 16 0x894798aa59b20edc4dab15cee62a6d98f6833156256ac43b87c3054ef6f363b8f6152520dad636617b93b5d0e34a1edeae74cb33eac83b72de6e4435c7adc51b301ab5e1c7adc7f37bb349852cd1e6ddbaac55a3c179b4d1241cb37720e86a4831de6d57223dc28f658acc77b79b0f77b573aaa2f3438a183b730d971e03d99664c9ed29af88924e67acd9629839874212ac5a6a44d1352d5b8265c8892179d9b06c12229289a894109ec6adb40767b5e652aa415fbf0c9d21ea9dfb629ac72e6c07aedcdb2c056d6b4b56bd0ac70e3c1a94c4d6d99cd93b5b6f76e1789d6e36578cd996ee1dc7d98bd18d66be4d95ee4e871acc7ae31dbd5bc82dcb298a246a0bd882510826af6104e70c2dcb8f43adc26e5882f647a5d98a6390d534754125d5872094382a4d054d5ac7bb11ac4d46cf714a5a4d46e68d6631da1a9ac966307791678a16daa944d051ed16a4631af2c6bb30d442b35bbdc28a665c198e452410adf2c6599d98421347acc9db77b13491412c5eeaccb246ad8c62d098b5229cec1aa86a45274557904bd8c3599797ab33921cb52cb7215069611addec4ce59eecccc1d2b534ad510b46a920a9cb5b08a9cb1052c24c3b191ecb079a5d991a8f1976f429d830fde6a410701f2c9d831198c994bab6dc7))
(br 162
(k 9 16 0xb26906c9605bd98ce46b410bc754b0fdac1d7b351342f259a94a638d06a2f6b078acd2c3514871ab2f5306d8c47588965f073a1795653419a996537d22c88a662914343ec1cef0148b3a0291706a4cb0d5eca74b076b0d66d663854909a2ca44e44d4ea14d48c7e2f69c89a853522a7780c164e0e48c6c53908d45ed59387291231046a488d6ac6c0fed40b56cb2f530e4549c97e6a462f8308c9a2d104bc6dd387c6acfd8d540911e722c9a9186c231c82e0c2129d671aa91566a8e34cfc6a0f301a29388c452f6b1ec213f166465485969560f30530e7c2359e597a5b0806b317e93b675620aaf0c8f0d8fde6a2920d5a9896cb1063d6624c39becbab6323c2e92f13a481a230d9a94e0db41ada4d4a20d84e2769ccc6a512283cc0b8f3f7b06a337bb311aa92700ccc5e2f4cca9274d08d4436e9cdb9f35476b29d86168427f6696c206c3cd3acc9cbf599fbd9863cd9a59522d1e48e6a54accbdaca743b18539d06ea5230692079acd1e4501ca727254fcb44e8393ab3479f94eb3273510b4e1b337b1348a53a74d45c9ae9b0c9df66a61a8bc57338306d4edb635513)
(k 9 17 0xd657115379a3a9946445a929d3e299d66c1c538eeccc6084528a4d6b134a2f64f94e361169e7798c951de7d2c4d47b58663b8fd2ecc67d9addecc614c3358973626decd63ec834dcf126cf7b235da87e41a3dac4b9ba926d063f27d36f73a5b83cd1f362ed2b89c7ef605e6c5fcdec9069fa90ed076abcc03479ec7e3592c347b1f98ee75f21d83bded063da3dac9b358f66b1f635a6f647b358ee3ffee1fecd48963fb51ed373abcc1f95ded363da5876276b5febac4b3d8d67bb519ef63f2ce3ea4b32cdee777a94e1acd9ac6e94b1fbd83b08d6512cd1ef61f8ec3b1fe0a3e6c1ab595a3bb30d51f361d8cc7ef64a23962610fdd4d43566cfd64a2322995c3f6112dd413a6cd43a1a82a889b8f255ed34c5e43f18ca75341cef01926d3a7d4d06362a53b66b747a7dec1ecd48e0d9f8cde45314c271b3f19d48b2c99d14dbf2336aa0fd8c26a998d073bc9f0d58c27831b2747e870b67d2c3ca98af1e762993430e082baa6a23c78354dad9b6d)))))))))))),
    (br 149
(br 113
(br 81
(k 8 13 0x851f80aa4191486a02fac7e2a9091f8b24842d88e1c2111b1926b93f049c9927e60087e520a108360b3954a098ad19119a31d480a027eefc4a93f17e63f754e48fdc7da723c80e8df7bd25dabd523f114aa415722143c39c31f8b24856282509a3163c9ff7c93a919bd0a4a9049f9c04f38c229fc6539a7377257aec39a9411f78844f62aa4244b62aa401df33bc9322f147a8fac1a4e49ebc88fac233916c841233aa027778726e8b1488b7eb393fa94856137845dc58a7f188667c783b93af5d92716fa3f11482644471915)
(br 91
(k 9 17 0x6c460707c0d9f83e063506cacf794936830970e4ed4115d0e0e20a77818f899438397eb103230fc93b111d6223e6cef0c61c3f3ed411b13bd0cdd072647c6243958791e0f958581fbd605bed1887b5149a188aef68bbef21cc21e52cb55b11838c2164ef039f46c1f1716c1f41334828a4dbd2350823e2b06cc6f68fd7fd4fc61f7de4983e0e0307a08b17df4a7bc840b9ed31d63aa0fb457a4991feadf7084934b1f82e8610de90fefb842174524d1e45d5cd08c7e450f583d7e9a3c9efa501c862f123918c5f43f4f916464f98936e4044da2c7c4b0706c5223430fcc401cd882578b2b0924d16d126d164fa65f4bf516cc65dc58b68b9f1343f5b0a50c63260ec842e2b95cde69624cdeb2c4623bc3e2bdf8b473c4309a52ad162be399b5e24d0eedf45455a7c8c25e394fbed354de896670edfc5fa5c5c988a6222882422b5b19)
(k 9 15 0x2f487e2a108a514a117caf585e3bcbd0d8f8264c21a70341376825c864910910ec65d8655caf5d99989f9dfdcd115324461252218bc3f3f28a8660a620387b64c21bb417da7dc1915d14150f6915f78d345190fc24c4332a4d46323291fc42069a6bb0f6bf90a0866109ed1f8b2454c4431f8cd882197f5491d15f68fc43ef4124424326a10c8c6a15be948fe3f94a29925c976fc5927ec7da7b445bca63f9ff997a5aa04a6cf786e0a0b972010d08c65142b4d8963fcd1fd369e1b8b76e7f4d8b87e124ca44d50d064f7999084e2108433b61f884322e24c64cc9319df9a8bb7e2c91f89157b7340ca28b824a5bf0340d9b33316132445aa4243dad55e8c9a83f191d50269433109f5886127bc09352910e35291fbb2464910cdf90a7f3993428a3c852fa22e69ab221ed19310363fa9de59231d4868fe17a872484bd63de522a64c877f17b26361ed10978c84fe1bf124ea415c5e484a0e294a1ed1f6a2a082e3ef3c8fc6a592820a228fc3f26d142b7d67bc5fbeb528688a3f7de522e48a1a0f6939728afbc7905312948a05d728a520b988085e5eb5ca94a40f36d5c3da4e5299988662741090c9cd3101e125e099f9bbd04b71f49ed451f88fd5047df237a4bee45528689defbd323084829096efea48bef0bc7e33211f78087e050ce94245534092449109350c27b4c9453347b46a42a68487e69a2808127915311844526926a57e2fbcf23084845cd3ee4908a73118f4e6f8d848fccbb7e23f5c92141b1)))
(br 153
(br 91
(k 9 19 0x1263e49ada0c270b94846270116c833f1924c7f871258c933f4c908fdcc15491602559488242197e624f17f99062916cd233fbcfd83e7f55c80926a7293f99092633aa16ee59a413f8bf7808c20bfef0ad045b57dc9481f412116c7e32ea0786c0186e3c2e3e118d23f1b0103c3617290fd06327ac308fa0c62218963e27e0cf27e0220cfc2e320081f934fb49fcc6482427b42b7eb0fe7167e2b248c8842b1a4644312698d64b1f377ad8928efbc1b1082c991f8420b3f679c5b7524cc2b9d52907c322b11637193f1f9b151242827bcfd66690833120588c3de8e1f334c1bef05b62bf35490a08ce0f7a1ff57e508cb6af1f006e4a5141f30df78049319344841b118a4c17de2124c7e337a45eeaf13c8306793da0664cfdf5e8a104435e3e9064cd20c9fea9a8facd2197e53f78ac45fef4cbf8bfd7d20f54fa4cd5bee55a7d2667cc9f303e79c497d3fbc49158cff305c363b07d143de8b43fd61f322d260effe2fe79a698c9a6243f2784ffe77b4bda4ffca47feb11df4be926d324dfc2b0f9fd664fe27e79a7cc174fb4926fafbc5b7f53fafe50f793c577aca49301c5660c9a2d327ccfd2fa5d9f49f7f79fcc46931f8c892d26a2a1ef248463f351530e3f769aa4fcc661cc89267fde0c833ba60865f985e67fde7ecf39b63f7fe20b8fee4434119c2ffbc5b197512c430cc182c197910c19179f8fbe3c42b67b4612cd168e18998a41957c19529deb7aa68bf887e63f6c6d33fe681f7e9249e70c5337acf99fa59a249e733c6afa7f787e317d151d)
(br 95
(k 7 12 0x84ba3da5386b2653cf8333ce1e7210857405109ed1fc93a9457dbfcc1921da2f22bc331e9fb92bd0e0b8a64f25d44b24ff9bf78c91f3256cf27b47e6498c87cc747b46aba34f25d453bf324f2517143568879d24d20c88a0a3f3ba8ee4ce85205d147b414750fcf68c8fea7b47e6fe68a4269884310f9ed1d89)
(br 87
(k 8 16 0x449aadbb723cdbaf631122a8e5eb7f0963a3a9851cfdf6e57aed8c537f074ea078cc4e8e44db886fe6c62591dfe74cf916db64301714db4721d1ec66bbf87b4bd23da6a3a9fc4f682ce93ee4f90c3da1f9dd99c74050ffde21a390ec621986dc4b12d76ba7919bf99e3330967fccea5da4f148f45b18ce434724c8667b7126b3872ad74ab7924ccdff7185e6863164d9c9347dd88f162ade466ff3a77985b3da5d3a80a8a078ac3da3a1ed3a80fef0148a8e21f2d760f8ce4c47ab7f22cd7bb086bd8c8c610ba4fb09d7f78c89dfde4795e9f45e6977f9b57243e62f1fe6d5893f78bffdf3ed2079aecbda33fcc8fc9791748a8bb9d3174bf3a832ba526a9151c8b35574d63e7f31f379a7)
(k 9 15 0xfde02298fc6e471901e2a158e8777ac5ed75357f9ff506c6e3e4fdc93e931fc3f3ad21f89ffdefe67ec0f5f97f4cef493e42a4ccdd5aac2520a49664aa4147f1d13f3bf6c9f1b8b9061d8bc147bd3c9f33613341d7da1f30ce2ae9080a0f2f6b0879c893de12ef4828c952c5210c2319fb3ce62927fbc32ba30aa461fdfaa3a5b86c6b471f7874059d44e7856471de5590c89471aff788657b71f1549277bf58b6fbc0dc187d24a1198085e3f19b495e33839969e5b10ffa8fe7d28f0f3a3cfa5f6836754e8090a173de0186c147c53a3aa6e4a469052d33a3fff3448a817fd611c2a4e699b86e76fbc359b93bca62d8b938ec1de660a0387f3a7fd4071ef1f2a6e4a464a13f99498aa93e631734c53fa786e7f17050fc4e32428a5c9a4331f8c81529248ae321e5a6323fbf79488a93f9ff99fbc4531a480a525582acb50bf986d150e9996a1b713c463f50fef199d065fbc293f78cae883193da1f37ef28464d28b8a478848f4724e0c524caf4914a9d5336135))))
(br 143
(br 89
(k 8 13 0xbca1f6dc57cf9d0844cdf7050fdb4a687cc825d2517e7dd7cc3f53eefc6c47ee6fba8fdc9e3fcdf9cdf36ea5d45fb0ea494f987cdf88d237f4d8e61d48c906f9de87ecf23487eff99eb0543f679694d1e47e6796de3aedd43a82904333a6b9a6c7745f9bff9ca94d179b7674fd9a654929f32f98c4a94c97679c5705292099ed33758dea465d44904936330bfbcbee0c9eb005344a6e9f8d88fbd326e94baa1744b76793c5fc74ccb0f9879a9953865ec5eb8a97e6638c71920badf3db1feffb83cff9986b1fe2349d6f9efb449d57fefc5)
(br 97
(k 8 15 0x8617119263f39b0ec461eb64e8a6fe9b150861f0635a384e26a990c06020a81b0d12a083b57602e6a14c41513932623f3549280912c954908210be993a9e0ba3c8cfde1a32095047de62268fbc941a0262b4d52420d912ea9919bf65da64753f99f3c90f9b6f347e6fe78a24904b74f8cfef2ad62db2beeaf91de2a4a489213f78c84ab14e8086692808fc55242277f78c8ef084253480fe5fea69aa455e299b271e55a3d6e07e396f5f06698648f164986c57b32fd8f56fe63b2c4995ca4d2a93d24cadc4c8e62d7cd8f88244814c431010bb017de4a4e934fdf8a1a6498e571b4c8ff56426384abc46b0b108ca58274e8df3f37dea925010049d15004352449097350a3f33e95c4752424ea1499cd3113bfbcdb58ee8fd6a925cd19cf)
(k 9 16 0xf9a254a1ef7efc52f4af4fe6893de0247ddf6ac694108dc1b4a148f98127f12105bdc5032bd37b40b0a618fc43312108ac1452638ff79aaffe60bc499f3a7cc6f9f7346c6947de0585154909c08dd54a023f55284869fbd8a6282694a58529116120105c147eac902df8b45a40d7ef02ba8fe012aefc1f4a2a52b34a52900928bd34a68c294a0a0b9aceaa5152f49485340fc1714054487ad3a7cc543f675014ae1f84e28aefea15deb0fb848a948cd3e668815d4248dc17148402a2c04fd61b828486e05210fcae524aba07992bcafde0a3c9f79098e7f53f5dd5f31fa937242464e39a67bcc905192f5fbc09bd61a63f5c7bd0adfbd76247e6c97ef754e828c734ef6253a7bcf98ba26ef4fde7e6ba0a3f33f8bf7de9ef0f29e5f3d375c507e62909ef1d42934827147e29a0a0d8f209c50da50537b43f5090c8fcc84f78a94d62828fb436140dba8f34a5dac417a9bd25410a44b15e2d32293e82896850d22c94528694a29257d64298b7b4bd0d3149d75528281a3f2509294ea1b9f49484ba44ac53a2eb74fb99bfec3eebb52a14bdabbdf8825bbbd0a4865ed53d3224929d0d1531)))
(br 123
(br 89
(k 8 14 0x3faae43f5780b7d57cf44afc10c4531920ae7741376d863f534e7bf13f9a643fb12c5d774fea7534df8dc89b69b49228b3f01534cf61d7e89f7032911a5867ac6961be732e649133cfc9126ac72cc358b49e732d72ebba6ee093e57b3ce49f61a6bf13f61173f7e54b4f0cdf5fb4f3cc337d8eebba61aaf04cb1a76c698c5370ee4f987e2d3df1b94da20f168d59fed365dbf3db35da36e0c8fcc9b365dc39bf1e8bc322d37638a6fa2c875790ec38f45a7f7a8b31f323189167e27c64824dc8e5ff118ceab123d167e312a48c9b69dd37c8b9127a95eff329fbf30c5ef2229b0e6c538f4f91e9f8bd3d5)
(k 9 18 0x64fe2d129334841d0489bb9294d344d35e83bd1bef7ac0494e68b632723f50c93a9f05310cd5d26fb46f595e3eb98f05c420be8cd8d7c99d0dd733e824c8649d412e93639189a6823a5eb04a681224ae7f99727dc5fbf10a6f4986d3bee10866f4e4419d3de648fb8ea2ee4ff34e8625ea0a6829f3087761c8c4df34578957926bdbaf91a4321d6f5a0dfb324cddb1355f863e1c924694dcf8f1f88727ec29989ed2ece9a6db1bed2249f33f333df89fb03a722f10f8bc76d0441258dcc4f687cc0a1ca0ba85221578c5766c291fcce4827b4cf589fb23ef644410299a310fc3fab64a09ed37cc97e255b24f39fb123fc4913e66fbf1bd335762f14cd23d349f479c8c43efbd174923fa6e480a692473f44c30e5a49f4d8289a31917e27dc7533cd3fea7e7fccbf7f33f34d3f58a4fd6ea2f367a6e092299bd1249b9222c6b1d149c93e9a37f3e75f89f3153147f1b17de3f1050b6677d27f158fe516ff59368b7e2723f8be93f15c81afbc570531314c549314c47510ef587c4309392901f8bfe22be2d9afccd31fd3687c50353672fc572834a22c7f47936bb992be2c69c3fe64d90ff5932fc4e43d6390a988729d3166d3e9222d866252a7d3a92fbc1a4727ac1f75bda2b8e4ea1a2191c927bcbb35c2454a4df298c52916c64f789bc54e8834f9ed26d3e7bce43507541da1ba9e449b4fdc8644300824323a1d828aeb92907e3231644a43daa51d392940a4d839724bbb31354424ea7cbd3abe57ea1f8853e47a7f7393a1923eedf28f30c50c4b6593f5e319b03c722117413257a4d8fd040a5bc887e2b0a9f3244fc80f41c54d25))
(br 108
(br 95
(k 8 13 0x36d2ab035561bdf073aafde0f5c5452162c890da99263f2ee1c9bbd27576692de77c19265dde98e471bd30e5737e1299ab94552d59487de252a5177b48bfca079a2dfb1de354f78954a333554a421c91712b14ea28f87cccd1f34517bbfdeaa97fa88a8b31d1645bda2283512a9fca97fc4215e9167cc5fc99a7129d27d268b9de10d888f968a448e49d58a2eaee91ea9094f98423da54de92f14a9084964baa5491cab0f306e2c779269d1f5c8ab214b45c9)
(br 87
(k 8 15 0x9d4397ec39672fcdf0436e7c25d75fe98250ee48a6bc4502ce992a53ae0b098a1527d7fa63e8ea15059d3154b83fc44cef5178a3c2e531f2f694a7e6fbcd58901667f88bda7247c48a8b1453a93fab920a814fbc750a8b836a6520e4fbd628a02a6dd777349d69926abcf094673e315a72662b4e7f5c3fbf02f92bfaf731fba25725fa2572a666a94890963cfcb09aaa53156e8a4b7d178aae64ab4d8fbff8b770eecbf0e61c050a83a479a0a8a49f5fc5866e7a602856446475315f88e446910f69d7049b47dd8c3159d2b)
(br 91
(k 9 16 0x329109d3bdfac5eea22cf9b1419d53de10a28324a08534b960bef0338a25529d4740d129d425451144b5648a2f4c2522dfded7ee128c254a2ef7147d2197526479cfa5228a6f8bdc7dfd4934fa6d2f543d619239facec250b0fe244f5d552915f783e5290a681a1f1d7d60eafdd1252a68697ac845292bef095fbd4a3bf97f888a1e73f7bf7fca3f7128068a45eabf10f99d4c345ea97625bf212bf7b9097f58dfd52fb9d4bfd510e94f78568f2519c0b214504afdd3bc5e1afbc7522cf58324a459ef0943624213a83534042145843322508c3e60a4485140d4cba93bcfa5fcc997e3aa0d88c48ff5fca17a0c1bd35fe7836991de0353c7df788aab2f5ff11f4bf7006be51ccdfde47e9c4932239a71e060f86922a521304ad3437108fc74549d1fa8c10defb0c7df327cc549f4c88f369d7506c4206a68fa6249f23c6c46fbd14456195293891a57efbcbda3f5151dd5dd24d3663c193fba6d93f4c93bf24c7e49344af768a6425fcbfd4935f8423df3bc7de1b8724d3c0d251f03c0da500e422b3de5da4c56f588b0d0e87e7bc0d2561136ea0f13aea9774a5da297eab25b929)
(k 9 14 0xbf23f775376143f1bda893ef3de5ed0d09e5e3585cfcdd370778bcec143da751d17b7f797289548099abbfe24fabd53924a2f6868147da05691f582ad2fbccd5482efa0b92c0e4785bef036fbc547da25095f78680d0b9f793926763a8779982808919322d53122f1e484a02448abef22427010a828c8cda931432a97d34d53121393e1e498ef1844b526ef9b1364a75058eeddf79927dec52a5d41df120a428a02e7684a062f6f68782e360b938af93034573e9b3307f3bcbd172dd36661ba79087e930541c87198550cbd2f3542a36d24d802864ef43baa24173380c94bb335d5123afe5fea06e4cfd623754482f3a3e05e248f4ddddca2949bac92a5924b118ac5e277248fb954a24cc04cd0d9bbc066605ffa87c89b9453f39149b15272927d363efb70f3a94947de520da244a862b0523ccb79cea511998c9c52645366232f214d))))
(br 148
(br 83
(k 8 14 0xbda410247279cc1bee249a46621bd1fc099d1fe241469324ba34dfbbd6fea348493a7f4492689bd626a24fffd44326849f3151357ac631f308057e6fe67ec070846636ba0cb4c4143bf8e39fbeeef7141ca79bb0ebf2e9fc4fcc7ea48e8deae4fb8a7fe60aa6926a7390ce74f997b8a6a6498c3515dfd1e70fd43c677a4f8a8665ccfae9289a1347c626727c42879a24d0c477f085cf4c539d11d7a1526e393ab9bb7513bc049de4f0f23837360190dfc6703d4c075d24c86922188c9a29b4819260726908f9763f5dd0e704d460d3aeee5148b22cff9a0926c947f3322d22824c9153cc13f9a38e24ae6ee1c87bfa5)
(br 73
(k 8 14 0x8e6ec49ba3a726897b124ea241524b16498922054d2c419bd24447194c9a46949d11777e57ac10e53269dd3f66a0fef69a24d3ee4a60926691de60ac4dd7f1f2458ec1cf1961e37e59ac1015fbc4eb4ff344ee9624fc93f68a1fbdfce4fdec19d37d829a250bd933f9c84f934d376743945932499d12bf7fca3fab27346bc73274c497ef9dfe61c89443a1934789939e348644d217f3f7cefeb182215d275ad0edb893e611ce4fd79a1c8c5f489a31050d4a632ea1c8420ed3934a689a2490c7e72311da5)
(br 88
(k 7 12 0x2e4f9833a25cbf30c4327ebfbcbd0d48bfbc44ae4f99f987ec7cff7df9bda18a94bdb7a18cc87231093457a08dd6f68c8050ca297627f89721f362fef06744269c9263289fe23486a99fd67d202c4ae5a3fecc5225727ccfccc552fef0e746fc80810a68c5d4196198493752451f7a6a068930d1f13882011911a2ee8824d629be4a69a7582c745c9)
(br 98
(k 7 12 0xc412688c845dc9f3305f984ac5fde1d46a12699889f23398cbf7bda0e8149926ef499a5091157a5eded19fe25c914c544fef07744c13e908a7cee51224e8ffb3146a60a743c58a89fde12e8df91d51204d2917f88086910f866958de9a86a4118ba8073f45dd314ea1ccfc943145c9)
(k 9 17 0xeaf16f8320e9ca244506ce513f941d449e9fe231d6e6a07a2ee98a25c918a7ccfccdffde31c8a724911627f885c9fb3526dd49b45dd31726f68c61b305bf7b41b6f9be1222a48e6327ef89fe237d166a5ba2ee93b92bbc109f80e391f958961e63814a51d1b12526299f9398e2723010eba222705727cc4d18bf3317f798a62fef314f99fbc921ef3e610a2982ea257ef7b4fea248e4893f1de1089512338ca58eaa56100a624d1f842bda4613fc4c511382b93e622935f998a61fde52e888a250738215dc9f33059afcda3fec895c9f987cc4bfbda37e439114fc5d23025126224a6ff10113466829f308c949d75077bf78e78a66dba2e48826ba3c2123750840a10c788d17742c4d225727cc4d136c6f98629cafcc6930fef31c1ce0ae4f99f998a3e7fbc5e8938234dc9f304a7cef9972fccdf1e930fef7ef7b4390f58489a4118beb08d7b7b41d1a8923a84fe52f4eb7b7fc90e6988b82b193104937a62b4cc445235ee1882492993f7c48824f105124fdee3f74c8f36397b62fac3e77b6f980a9944933f944cbaded61104a522a498b127a7f898a1c8bc6e4f997cd82fccc14efef0d74444e08bc6e48b4efef3f331746fc87ccc7c53f59f4e68bc6e5a3fec2b1db2c43314ee4c394d118728931fe2025e8321c9a4fd87def4d4bd0e64c9a2318ba87fbf5886b3bc9311a7842198735d72828bba2e9349d7efc5135d42127862214145335169d25c91f)))))
(br 98
(br 173
(k 8 14 0x148724d04986b1692c72cd429208c291589620c8f784932fac8b293ee7f31a534c261904e4f99a8621930c2de885049a8cd9b309487e9b5e88ce4cd311973a61cd8373e82ea0fc6232458bc66d3efd4bf18c89229b690d26e991a41b4c9cbef0e4a49f34c49f3132724498ba832bd33e44d20fc649991349fb264877de4e949f31faba9a8922985150c4721887e723a18475d4391fd04927bc9135c6412309f8613de0f5631f9e8e586e624db49a9bec73f9ac4d43529274fe724f169988aea84389df79a9324131036fbc853de7d620e48c81f9b07c6b1619b99497b41f13864d44f459cca4046909b173245cfa3c851c85c07362a3ef26ef68d631151840473290545)
(br 158
(k 7 13 0x278b4c4f33cf83d61c4c9393a66fe43d982e9c365bf8cb679f43a598c1d85c573a91732768c6fd50a1a934822ef450ece41e2d34b2158e7793e5e7ae3269f041f8f112c8cc6d361939864b7f8b)
(br 163
(k 7 13 0x188122918ea89a66a7505d45c8e812fbcb92923cc49f612681e2741251a4ea1f39918d171e45b567c549d45a7c8f2529cc2993e647985d4bd2a67f14146112e7e149f57853664e9860c9f08d0a36539f91215998b45)
(br 168
(k 8 14 0x25391884a12688c83f63f9c542bf11f89523f169c5fe642917f78e67efdf61a2c8baa309a4121a8c98a45317ef7b46ddcaf997a4ba34a2bf17ef067443f1f7c29a439310fbc947231bda539f4a71cc5efb26d167618c4ffb224a5b90d50a18a1515f887e39e5e65c8f144fef08c62270c5a75419d1bf20263836cb83599cc7f0d89c172eab94f3f3631826ae0deda7e2ca44d948fe5f7b2c63c599ce67e0248afc48f4fbf5449888bb322e7c8c9126c5c7e3a9163d37f889a7da268c4247545a74a44d9fce69368fdf1ef27d3ce43e6d13f50d5fc8c8fe09c6e6da49d8915)
(k 9 15 0x64f98493df8a0510dd50a4502f5e4a4fb6d9665c583b66024638a05429d4752522ded7ee0993b48c866fb185604a18cc7553b1cd8572ecda2d3e87b3293f7823c55d2440a2529c8791c5bd26d1e877529c873fe58861eb36b3d526d0e6bd9d29164b45fe229dacc64fd998e439b2cd8663bf730c7a9962331cef1748b8259b0f5c23278b010673e35e198c9e29fb3275be24eef2bd8f3231a7cdc8b3631986ba431bd63f8f8c657098b153558a63024459de578f537da4af27dea1c84b166122af1072257de1a84892091d0241489197ee54b1ccb54b1f7a856275e244b55a236c7a8473bcd227dea1889d78ffb33d8a6fe0845c77e24efef1d745fb8093eaf37593aaf1b1ea691383643b1d3f3bcd2271f23076cdbcb27745fb856458ac7881c33435e25224a248b4ecef275123d4896906d164e6abf7916af2be77ef9354fc5123d4d26393ef533d96bd19e7dd4a75d17ee13ffa8d77ac4494a2c2443cf5e22a61b2c9d6393af9dfb93eb732c4635de9171e7789db307ccf8e3d4c7272f49f7552e0ff183)))))
(br 88
(br 158
(k 7 11 0x27a98f62bb11624c56ab0e74bb35d280931cea9418a5ccbf93aaf7308acb1370e742991528723199871cd5e20e98298f985789d86ed3db1323bc294c9a9fbd323f61bb2df2c354384ea6174b931ccce8532ea4671be08d78e2f3d39f)
(k 9 15 0x5d833be22e589ba22e9171c9e2c731f6dbe63a1f7a89e533091578ded0c376c76084a41a92dd8e6abf1548e4244137ca77b464b763c4ff1135a27d1f45d459de268fb515a44e228fc62a6023a84a89fcabd64f94d8429e2b779f44612129d513726db04df3fe60af532d8f3eb935291bf7cccbfde63cd9824f16db2ff78d3a2fdc190f53f790da4fdf3bc4e3e49d4d8a64ffcabd62684af11500a3e62a63a3dd4df30ea97a60e196ea661352a45e6dfbb2271d1774230a8d2b357ce8531b31c2cb33b08645c36fb45ac45598ae57dcefddc796edf1fc413b05d2d7a93e43d582276b2f5761badc6c7f1e0ef4f1105ac454b104ae77ae5b914fdfbf97262dc3bd79324d4a7ef9daf733557ac315c2fbccbdabc41e6530dcbc70c41d18f24c7f2ed5e27ef2f717135264e37df11459af1290dc56bc29308c2c3092a44eea298de3cd93c47349a788d8459de49e089ca73649aa72c534b9fd30750dcc47c31208023f451de30d34241d3ab548ac2209152e4cd30350687c31ab2687b76381261af9d1340cbfa2cc8ea4989b7ec778933b14d063610b598e563e57b0ee63c6d88b7ec778864d20849320ca2b0ae4994b9fc9))
(br 128
(br 173
(k 8 15 0x69028d292310737a050dc9d3130ce454f98725cff51a5fc93b62588a91ea9bd37d6e26e18dd1626b096e370670d167b469488a8d2b11c986f4fd89a611f99fa8a92661bd3e66a5baed3e0c8c423399d2ee6cd363c7ba9fcc090cce9d5626893a6a44ac5f8acd045e6c3104dda272612753693aa209165eec73393a026387e998e8fb71d5767ef9d393f793e3649c383bc6a7f525daa5722f945bf19b45)
(br 163
(k 7 12 0x135fbccf1534c94d3c52bd8ec54534f547533d14450c23a9662cf137c6ebd8326078b3d14df752df551603986bc6326e3b063c43e298a2522c99be2530c7d48c63f7989771429a0ba9a60ce2a288a41d59d)
(br 73
(k 8 16 0xdf2458d364db4cf98c62ee4d229bd33f61c872894532d5e7ccaf3f27552fef0f9a942e9f3d3c15e8923e97eb3ef0e9c89449b144ea81d39d10fb6263bfa9f333cfd9174a5d9d43e67544e98a797fbc1c9f352872eb823f7b7ce4337a5eac47e54a75d17ee639669a8933da73a45a246a6fa29fb2be94349244a893e6751f7d2e68cf619f3225d449a5c15e8fccd249529d744392491239b71266f57fd87ccbc41fa68c4939abd1fa8fd624cf7e7aa619143922bef1a73e9d8922dbe6f9fa9f71a515349d34a44d5f88432bd3ce493a27fc1b4ed4d8ea5629a2445449d7f2ff50fb8e5137ac4d4e8d3fdeea6a1c9d49a530929)
(br 83
(k 8 15 0x13e560f8ad8c63232753e361f93b456c64f9197b46a361f99c87e63090d83c870490974fdeb9457eef9c9f438861263adca58710e7c8421209346c1e0d84667b910cd516778ea1faf597e3e610c42714c52e9154afc4638d83e3c5d0481f7e6aa66f89a4552e69275e26a271c3534f154b76d20289f3f65dc5079cfd9757a6a06d344d39a5c109f0b9e229984fad1bb0e62c631b315bbc39359b27)
(k 9 16 0x2a4926db1da42f1c130ee4f99a66996e1e64daf15fa29fb0bc48a7ec497f22f1fe6fef8afc4df178bf160bf310439309a8921ed5e9ce28a90e714393f21a3ed054508a72ebfbc4b3483d4d3be1c9262c390e5a514690c9254f542f13e660bf329744268481a72257e249856d6268e5f8a1c9ffbc45b193a54c074b0daef0729a0b8ad2c3915a787ed4a9249a28f8ba3de0512694ea479289a8a16fdcbeea506a72319287b7143e645a44fda2bf12fd8212dcbf30e439350f9afae29fad12eaa5fde114e43922bef2a421cb1188a7e6a54c491649085847754392ee88a5c1185137260df32e5b6cf7e6639f4a5db22c9a18bee987cccf3f629915f9efbf10c4690ccf51f4fc86a1d0744fef09a4aa5d17ee1ca257ccfcc611287ecd4c727cfda29bf4afc43e669305537cc537e78a08df988a253e772269d44a1387e4a459a4c5147e34b9a0d72c7d13c988c8b3fd51267252a6e8ffb011fbce489313f7de97461275747ef39bd3e662974fc812412fc7e2fac33924c6a93aa1c985d4933ef106a5141cea8726a25185d48a4ed1b926071cd167e2e0d8f31a73e29dbd897b8e3b49da732992c4d1b5de0ef1892cbd610b294c2316591f7a0b90462451bc98fbeb0393e679c19188624a309a9ed0957426ef985a2ea1864c5324e5916462eb44ff544d68d29fac3f7d266b55f7a28088a310d44f9a905f88493e5bafe449b4787aedd7f7637ef49a23c737cd39f9d393554a3f492f4bd4d2f5fbce49212a09aafde8b527ef6088245a9115fbe7cc39d89fca6aa94a51046afd424d522a48ea4122d484a752e91624f4ff1)))))
(k 9 16 0x15ecb32c768db935e259967b66de5aef04e36499de98c65395fb6318d88a4290e5c994e937315c4a458b24c43663e248e6691ebc509f5dc5050c57ec547f6293616f59163aed879ceb9a69a781e4ac2094fc854322ca6ba398dca65eb43311d58a9a62b54ea821231a148b721c89cce0ec9618a9cea9431b58c79732fe2b935664eb18fa454b870af39df07aa7b4c7ef279fd5ebc46e633b10bbe1be9ed9224f578a6fe3de4d1f58d2c7f31e5c98cb450dd5cc6e609b0e7249895744ea4d24a6c66198c4929c99388a0b9287bc9a5e97162baec00dd9184f57af11b90e99bb2eeccec65bf9b6cb9f1fc7fbb935332c3e8fa6b76cb931769a418763094d5c569972561ab54250f631349c7da255d0ac6e1ba6904e41f458b01e9f3f27d749f4524d3eae459f54ea5637329bf))))))))))
(br 143
(br 129
(br 142
(k 8 16 0x234945e238bc2c2f23134194711c3c6c7e2232b3f78362297e6a41fdf763aed8ae190ce626680a341e37a6159d70cd354836c32bcb5334cd3628bc4aeec4714c599605df129b5f0d0c430a42d05be9a946862411de4ed45b4c5f9f8697e66e2b4cc4044d1f89ca61e4598a1a56e615c61bf1bb1f89273f3475004937626e7fef2ecbf5e6432ef4f64415b97c6a774d30c924a96994e2cd8210d128a43f197766bd890a09625ed2114a287e04a1883625ab60f5629969b4311532665da6d4cc52f72ed8a36992eff78939e6c96e187cd9a0cff50941b0130d3662fc4bb53df365e9a582f26e688e5b29c676443c926c29410bc5cd933ddb3)
(br 140
(k 8 14 0x17eb76b09cd78a62acdfcd96e8c60dfeb0cd86bbe7c8c3fdedd68b64fb9b27efbe2268c7143414b1cc71bdb3144ebc4d15706caf86cfd3751798459905c564ebc43122ab99a63fef52b192e5e2c731f7f0c5722e79fbdb36f76578bdc435e266268ea362d9989f0cc727b197c41e65b270de78b64511479867776e375a2d93ce12823feff58c63b5de1f31abf1572f30cc354adf6426ba87999f77a26caa714b75daa7748423fef6d9fbd9adb972ed5ebc4c3598539ce03809fc8ebc77c1ea0fb4d4c3369bf97e5a64f8e45b4c53138f97c594b647cf4b)
(br 134
(k 7 13 0x799b2c9b76783cd9f3c4cfcb1d56ec9db2dc6bda85ba3a614abf6cbe2d1cb6333c42673175ccfc98b36c3aedb259fa6a65bb3d6c4318c845320ba886cec909e87af860f3648a65b0d4fcae63ae4cf6cfdf6e29adc1505878af0c53cfbb)
(k 9 17 0x3ccbe2058823e474bcb34c66db6b15ed73272da6c64f16bbf34c331e6135d592d763b70c453650821a0684c4a1266909324531330c4922a0c58c6399edadca6ec32524214d63114c76e0c724c71bb18c95e7b668db99d9862649985224e48d31bd7b71a6677617c58caeb7cb0cd6f76149055231d33443e6411bdb07a8fc4448d2b978df113e1d782e4d0af0c10ed9aebc4fcd937724d9d7b7b3732dc8d375978e5aed2c699f35f10a715a269ee8ae2713345ba698f307ff9908bda8234c04d3477de23e89be3f0b4b07e165294ddb58b3b1106953258cf51623ccfcd334c8766bbb71af3c1d808763f86ce589a62bc31a2eabb09c37af6e0d47d5dce9c451f94e960cab88a0f33f31d9e3657314a7194b9ce1f92df499e432b9864b12d5f4c618f315ff78939f8a3bc25d39ac53cf2b8c32ba28d49a12ac49a96269fe989a492fcff14450947e9bfbc04d76d8d786259767e5fe787eafa65f98e7e64e7e282fd75ffef0f17889cbb61e789237c710c9a5dd70529b7ec60eb079b6f5cce2be48324163a5a38a5a70d49a7ef4903dfcf644b108ce383f268099aca328a896211fcf18c253fbf2b8b03c560f33f15c24e184a31d311dd87e1fdbd99d87f27495d999842111246c3504ab9926530c2da2188a6fd358c1e663e98466d8c74eec5aa38af2c7502c1eabe2d70107e9bf797c4af0c4595b4ecc1a8c45a36c69659976c96315ff79fbf4c1b2c58c667ef571fcf53257b9a6698089ac6048ccad7881b6306c6a4dd3327145786a623b14254efb75b97))))
(br 139
(k 9 15 0x11135b22a2f9e4937fbda236f2479d19712e7fd15cef857bef2d1f79e4c4b759bf79a8322145d93245568d7be9f317ceec0c4fbdef03462ea3f5188898e9b26f7d37f783cc673eefe3a20cc440290a4996d112df8af9875c33e65a26c44d7214526c5e02bef0f9888fc534c76694c968927ae1f364ed9b7fc49335dfab7b9b63cc5a3fa6e2e789fc42a0a88462aa2ab29fc4d6ec650f99f70f9c4916934ddf0d432def0fc48537f88ab7cc73c9c7bd1b27f7bf67f73e65a5e95ca68b929124427ccf78292d3f787e95e97bf25c3d3694fee6b93c6f592fd42ba497a4c7f7996d11745b9214fef752bdbe7f71fbd93e62fd24634a0a4d9765aca59aecdf6bdf8fe635dde53f8b67444dbd12efd6e4cf6f9fc65d5e59aef67f79adf113e5a4917609abe2524214d32dae6216a249b26d247f2dbca5f809f305174bd3124c1e0fc26fd3424aff64c3893e62a087f58337b4217de0778a9767fbdefe4bb0f82b9f12077908c53554bce6b85e5a310502215bf2ac3d36943ef3e63f17f2085fc219bd900a3e73601bf9ae8e220866d35173425d9a623cb3524be25f14916fb25a7cc141131d2e5a5998ba956970fb9492e424d8882e4f49224ea5a2de5cc454b72adfc0f3cd2df1e6d14d161a2c24a687dcab4f75064f2238e459e77c6bdb87ccfdec9aee8e68927daefdcdf224fdaa842350bcc4d77ee6cb74fdb1996d724dafbb6e6b8f981e632aa5d884cd192d2e5ae6a6b87cdfb9ae7ecaa62fe0097693291145a225f9a88a2d0bcd7f583cccfdd24cd57786c98828a4012e8ba62225f16c9a9f70446a2d1fd3f7e18844bcbb25859197c45d1a88a7fefb5)
(br 134
(br 89
(k 8 17 0x2df65a24d866feaf1a7b78f72365e4331fed93c2141067f7882193f6105f587cd3e425783f4e23693ea3f7bc879cfaee47f4bb1c65d4bda052ed52025cb64d222ba064cc9f9b32952828b8a0676420d7b1f16343e69b1e5564f1a9193fbaa492194115241bb57fef0fef5f864f5bbd92ac9eb76afd119ebcc75dbb9be26ba6c55b2f5ea4573aae4d1293487cccf53a6344a493761099f1c332091661efddca63aec769fc2e65dfbd08bfbcbb6993f6c69790fe326d88884ccd3458c69e6daeccd7a98eb924c5cc35ca7972f25bae4ccf997263b4e7c4f19ddcd82e3cbae8ee97a433fe61f520e299ec32ed0441c500c02193d77c49333dfc3110a195f64792b9fbe4c93c311b5)
(br 99
(k 7 15 0xdf2ed5f7c42916ee97acd29c21afbe2419ef3e62ef343e605bd6eaa8520844f56bd10cfd7c805211de0148464828f58d80a1e271f278b345e38f9e63c6e29ba0cde99a893ea66af5545efbd3e62a57b1cc731d75cf531cf9887bf4a49b0c57278c998b867cc2135efe9ae213e77b4c32bef83bc3e336a6ea6c35eead6246bbe22edef26d124fc545)
(br 69
(k 7 13 0x84324d86445bd6be40118864779fbcaf752bd52bbc191b318f8339e1891445531748a83721f732594af3ea106bf1634fde9e63f1c30958a0caae98ea152e5571cd70dc96a4629d7f7867720f3d7314fc70f7ef46926869bea4d104224d053ea1f935d4108fa57507147e20cfef0649ba9c5452ec2daf65be25cb0cd96fbf9b35e348a49f10a0e3d282d3ea08aa87e5145515dd)
(br 59
(k 8 16 0x335548a5aba85a5b22d28b72516a2a218fc95541d909b2ea54e48873e5a2a8437bc0fba8f7969b9c5a4a823a972c325310337bca5252e444ea8a7cc1f5079d29294a2a1f733d876a2ae69734b79c5a8f334d9b3e6cba97cceb927cefa87ddfc4fec2dbe62285b6aba1e5923ccf968ae452dcfc94cd2f574c4f98521f32d324eb7cc3e6b5326f5fd87cd7c576fd99ab52956b3e675db243175bea7ac6ca09925a66989144166b47fa8bde821f32d0b4c48afc41d8d8c41b3f154366e45213659a8d11c6e3f20deae8287e4306514453129c861887e4d041b2185a4e3f2565325b2044f987f4118ec9b3fc6d4618d88b9e159fe687512a084a31431a4ec695c9fde8ca458dbda149765a16972ab7cc2d22bf1114373c85cb4173121dd)
(k 9 16 0xbd448945a82129342589235a43e7521f36ebc888f23c96808ea3f014ea823ab7514bd251d4b4642918823752d082ea348b7f2ff51f58ab7a4d23ed0ec04b41b018ce1e418c8822eba40d888825a3298fe59e6328aa221d8c85a19311de628c431348b4949fa5b907e0596a0815bb0942e262ac19d444252a4b404553a8c8a6299542f3ccbde3bcbd52dc98fe9be62949b229280a5a822f504654d12914bb2d111145a022aae4fde32e6de99b4a0a91774c43eb1944504652ec44b452029883aca9528d8225a3f457ca2aabd72a90d789050b4d24a550c596f47da0135ca69420928a94116829948b7c445ddbcefc45dea53a994dde1f07c5636499b8283e0f82976ca0fba9bbc376b7b4634d8c7262e90f879ef1758ac7e1fb2929ba6ef1bbc86f52028caa85dfbbc0f1b152c9530946ccc2b4314cfd3407d077787f160f90c76362a5041933530ec071124c14dcb46522414b51fded2f59a9a62317246ed12ded07c14035206d044a328a228154a2087bc029e6703d36b6549bae92f79344d2ef006ad145b7ac3de4d1695217451f3142b1a5242023fd627829296a2a1d7f5814b404252f4d2c93e634e29f489e450506c7ea7645bda423a97ab5bda3de09c3626239b87c140fbed2d4119c5ab16f5a3457b9131048e49da9147c750a9b87e4725290ec8621928865a5d9a43df72d941225728a220f37bef68829b29104864511315d)))))
(br 154
(br 170
(k 8 12 0x3f4319c9e619d306c77be0f734df89b2bb5258af9882d132e283b33ddbb9337c8d62d79b2be637ef9de9b6d1c53fbb6f76ec6fde976d9dda92ecd11f3d3b583374f20f52dd78b76b3e344f98437a19ac774936ed4855314a5743b359d0f9b15a35e6ca747e37a077a0957145f257ddbb154922195484a735b57327a8367634c6caf966d83d4ccae299ddd9b7665d8cc5e908db993c431bb65842131b2c4927726054c415199a976925aaec5c1f3b521637f)
(br 163
(k 8 13 0xf98fdf8a3ea316fcbd4f2789f5bfa1a1284a825ed310fa87cdd58a5ed06679aa996f384a7509555f78aac5314943fe2a08ca754f374fa86df3082fb43e629aa914045da2997fb98662fc4ab53956973e68d1ccaa3ea4b9f3bd2ed3c52e53ece2ae87ccae34934053ea3e62a0b97554bd29cf587e4bae8295714bb058fc563ba028a71515244d0fc494f989e73c6f47ea4ba2ee8aa658d0bc6bcd197c521)
(br 128
(k 8 16 0x7d56ab9df0bb8bfbcbb0fae3ee98eb90f530d78ec9be5e6fea209747c5e2dd9e7a257aecb1c7cf173be5c8d67cf64d91aee9a2c531578ce936ca559ae58a3e7b226954925dd12d576a9dd5de5f33456a7cc213147ccd767f5ffb2d48d59ae4c73e7b21f352e897cd6bfbcbb299a46b9de269b2425d9a9e709a9234ad55279212edbe6abbf767c9b65dec976679f32c5b37cdf4cf8d1b22a352ed54fde8bbafc435177b34a8d3f7925b218d785e3fbc1f8f8a349143d64d62e3b64d9a9dd0d315267f15f32f9fefbb24dbb5207bdd83ee7ce2435c567e387ced6f468af997a7d3e6b517cc7ccfc3fba5fb86a49aecdc8e3d4cf5db483e229b88e108d8b9745aa09acef114bb58a188ab5890f98dcdb357526a98364d2d4e6d66edd80b455b27d3)
(br 114
(k 7 11 0x450dd05a2bf042bb6b2cd56565daad0c5d90a9d3845333588a53d36582a213757a6766154ceedfccb59976862186c4a0694ad8cb430cc6d4e7c1ea3ad9842a659adcb85ae8b159e5ae99f3314cf9d0cdfcdf2f1b537597773c4cb3ae18d368af31f53f131486688d8f7346ccd629e5fef93)
(br 142
(k 7 13 0xc730da7fbc3efb265afd7269b0cbd46184e5ae764d365fefa534ca5d98d36da654b1c537dd93e663b4cd3d9b517cf6c415c96a7cf64091371d5e2e9492ecd7f7e28665db4c15229fd9de6cb6d52b510cbcf1cc30d7f78b67cf4d4c450a8acb6d261a789765bd327dd)
(k 9 16 0x365b9d366be6c295aabdcc0ef0dce934af2e4ef0f53756ad21f93c9996319a836a62095bf9ba7f358fee63f98ad9bd2bdc7f4b97ac55cf3c4b51fcd7b252d8bef3e8e69b4b929a66ecb9965db593210acf20f5af16dac5b931bb6632e749bd958a996ccb93972788c7966b7f2f114820aee45322ec85a29d1365723cff5dd7de04aa42918de707cc63b244eebefbe6048093e6b52d02494250fae4a429315d2946218ce86245c50d30c6e4da28bba2107669465ff1104f9b46f473b525c778a3c9cf74846331cc6371f15c422a47037b3a24f9fdeb93646f3a07d5c2921bd1fc522093f64f2b9dd2bd2f8a6aea6e97e7f7812fa0d8fe788fdf7e4dd9e2c668867ba19e59d8a66e8c4856cd16c8bdcb67b64d9dd9e262b445f6df1eecbfde344b5fbceb87264f3366945e2d914c6ffbc7963ef84afdfa38a7ef3f1179e8de866229d5fbd4c3322cef1789fbe4d3c4764e1ab4eecd8fc5b26f98b3cd97fbd5e29cc678bf8ae271f69c2b7f3f7d5b585a5b134863b299bac5bd6be45f3d12245249ddfea62b74ab152d8ef2f596c50904e52333573bb))))))
(br 114
(br 189
(k 8 13 0x417ef1747ac49208527aceb7bc49a086e2821410847ac11310da52f79261a5ed31650fc211d87e12ca0789c5eddde3ed8b2112df781e1a8212c83766291c1cc45e9eb334f98238aba4a064026606864fc45929d44124def2712482ba3ed104937bcbd6e8690aa8115d044ea195514842623f8a52454fde22d2c7984bc75d886337f41a2eac2aeb92ebb69cf134cf9996bdfdf2629802960786e5c1b8331552bb9312e2f0c6cbef314f999475539f35)
(br 164
(k 7 11 0x14e22c5847831162f0c2b549524715cb8d3bf7f4b178b0c22af117be1c19985ee538ff638f32ccbe316bc45cc5e79f98ed32746ab1344960c416b0848aff560f717c7f78086a458d11496fe198822f2155933f799b5266a5dbac5471146b1a66b75547512954c5352b9f)
(br 174
(k 8 13 0x1eabb2cd7669ace2d788d62729d2e96359a6b38b3f1e6359fc2ed3f8334c25b33371cfdf77179e25acc1b06d7667060f7358d6c5215dc5e188ed311c2168aec94d31b8b13c35430faddc18d34100552ba54a4b58292a86924bea1b212fcd5feacc33597a5f5c516d66aba93156a20e6e999a1b55a2d54d37f212cd56bc46be296bfbcb5d334dff44b31043df0c8b2aeb993fbeec0ef6b2d95356bb3793)
(k 9 16 0xbb538fde966c897bb4e5db5e0c4b8bc32ec6b8330d7716bc44b699fc5b5dc18bf491fc5e7835fdedd2d67886a219599b8a55bb2ecd7173e1fba08d331066fdd04aa1a128a574d36bb447f6bdeb2441dd211753ebf351fcd64349ab1925e27ccd92f7770cbb558bc74e78987fbc2ab16ec41abd79314e826cb28f2190d11482ba49a2cd49341a48197de12bfa8687e66a5d04bb452112c660ed455d14e96ab12e2cd74c195d8bf4904574d74f9afef08bfd4bb212ed74bb55a2cd74c043f7c9a498ad1085fa92efcc92321f9ba1a5d1adc81a4f32124d2725542f917c9f90dc5255feafbc66928a5746b4910c966a8e5f926abfe259aacab13e38c926abcd2ac1c332597ffbeedfcd31a43b7f88fe6b29d7f3a32558385249b1574939b1a12c053114955f7863d3af5043f3114832aa4212cc43ef05412a86916973669d749f5394fba4ffef679a958f329cfdfa666aed0697176fe59b1e2d2cb32ce2cfc798a669c59767f4b9988a59aee2d2cbb5f9faf12e4c7fe207e698e56138d3bb1b2ed667f065dbf916d3a7cf2ed522a963a6a9097f7cb88a46aa49cbb3333d8e1f0667a7a977a68d0bff7c5e184a151a91d1aa931d9acf44fef22d6232a9d6236892ed4eb343d39f19ecda92a4ddbbd3325ba5eaef35546bddaa57bfbcb367bfc9bf1))))
(br 109
(br 189
(k 7 13 0x16862aa3f793c298d26ef4fc912aa4a168a84a1eb2cdfc912ab9b7d57b4b16c88269027f7883a26cdcdf11fab4c755def88f4e34aa75c75c7bd352e4d689079ec9be6fd3a4cc76b1044b137a68af44f638132f9257ecba9f31245de7a469a9d05d40fa0926b907d04f4ded105261a44b24bdf72aa0488b5e5692f6e44423dc94928bdad20fa0986b1b935c5)
(br 174
(k 9 13 0x79b4cc9096a5a75611d2c131b2bda7862f16196bb7762a83c474b04cfecc55128bd4ac3e6d147ab8330cc36dd78db5761d99934e2a8aeadcc3f1cd2ed1a5dad43ff796a5da19773b8a1f8e6aa8bc42aad487f99d49e229bb3175ea41b9f311624538f83ccdd057ed1d3930d4fdf7d4bb3ea5f56cc69fbcf9976d30d55412fef2b20d928f7a1f5239fbd147ee0f7fde7cc6b7c4471f503cf4cf98fc514c955cd35d8e2f8ebd3afd6241d79fbd26af61dde2c58b9bd1f89fb4f52fd8624aa958cb7ee8e4997c51275bd2cc938b2fe789f7fde3a94d6666c9d483e6fe37a49d3926c33ef8a082360b24cec454b1f2fd1241859287bc3e6420b1306cdf4e5c5f522fef588353efa263c695e67e8ae4f9966bb0fa8ebfbea475b958df10f99bd4bd061e6129152f344514962bbcc37ef679f730d9e9e24aa5721a20d7b9d4fe23cc35cfd3c59b)
(k 9 17 0x35f1ff78aafde3eb92d93657d744d37ef6c9b33a7ccc925ff79867ef14ae4d45dec897920ac653bf7959a33636da72e59c5a3df12c445ff66c87effdaef24c56472319e7cf4f343acb97224828922a35631f7ae554b96d86f7ecf9b335b6a72ef3d7e7ef5fe3958a79722f1d1ef4d7678527e6b95f23f75caa9169f4708d7bfbc3524c7ab34fdf7673d3b5073c97ef6c9f71279a7e47ec7d63457853a6bb07d5271cfb936638395f767329cae7431109fbca6d4d34fb3c9e38ffc473499a279ff63f994e9e6856cd1aee49341d9c5176d117ba2f1ff79765dd4893a245ece7ac4fde45c907dd537d4d93eb1a34d045e7bea6cae4f99299e00fef33da2c93ea33ff799ebfd93e60a3f7de71249ba9051f3452ccbbd158ae4fe69d00496a4093c98c5645a3a3553b26b7c47ef23de730dfbc144124c020a088a8bfd32fe6c94f999e8907e73efa9120a61a24f9aa802116c9f9c220a69a6cf9a2e69fbc412d109aea920cfddfbcf9829fc47ee7cc544daa4fc9523ea0a2f33e64a6884a7cc110555278a7576c7549adebf1364fdec9551fbdb20a8a30f64d4d97ef3f7aadf51165322fef6c97663c93ea7ef2a4a955bea57b44fac69b2b91fa8fd7f7b65d4bce6c977fbda20a6c9a9f53f7a6c4f4745be2208a4fde75251360a4d929f50447ac251082aa972c75498caa45a3812292b35bd13da28b126d1458284b7d4fa912bb552ec9ebea4982a2e68fe2aa41a3aa4bf65c91d527e6f3af69724769aa4d6d49364a7c6dcba7c9f5ea167f7618928b362e4443488824d4fde52a63f3349fc734bbfde55892e4ff2490527da59a10aa978db5f1a735ef4d92eff8e995e9f0d41c5cb)))
(br 99
(br 164
(k 8 14 0x3f3e912d1dde3ed0d084a49b276ed523fd7aac6ccd0280a4d9d0fd3e3fd5ee8a82a2d5eb0867985b1a318f82eb1cf552749dbd0bc2e4f3c97c50463b13f6236f88bb574d236c4fa954d44baeef897e5342d26d8883634d91d1bb34a528bbbe2822bec4bc2f29a248c3f109b7fcc9649dd9fbf26f4091528242528428296469f868369f06d2cd29f8a3f7b3554cd5fc693acd7f192bb3ea6dee8179b521793cfdf138a178b1df88bcc349f368a419cc3f67eeaa3f74724cbb4fc536586cfa9b5)
(k 9 16 0x5d96a31c7b92ebce9c350d0d6f504151a93ecf5de4bad69c7eaa5232d42b7b623fb3c67ffbfd659a7d5646218faab7b9a24e9dae59cf83f9e5da7f1f6c975f90f9b156bfcccd61af720caa9b7def2335fcbb973366ce62b89e7efc5f11e67efd73f793b7a7ef54df131db3ba30f34af30d7fb25fe6987537c4cf9d3e60a0095f7bc1a06a6979cbf4d069e7024523e67d3de179f68fe47def7986bb07ecf64634d05a5001bde620d01afb47905def58908fbcb5546baf7a74f98d3ba5e9f7c484e2b52a683f8b084639d66e2eddde348d83c141faa8f9ded1ad26522a2ecfdeaffcf7c4fde6bde8afba9a2cd777c4bbdd46ec97acf9d2757c6c4d46ec699ab15527d17fbc9d31f742f10f3d9cd9b3f7b3c6eed82ebc71d86bf0f9e6d4a2bf107cae46e19179e2af34ab58e38ab8658e2ad4848b1ac6c7e4dc994e93271ac36399acfcb1499ad5c8b3993979362b8fef48e69b35cf123537267d211e622a2c6ab5034cd228294f8a355aff324d1a7f05e6c79a593b4d6559ac6cb35ac98bd4c59763a599ec53f8314d7c4d21a93aac6195e2c21733fa6c2cc359a6de45ed55178a4e6cfe2a49926ba4bd62deb1a9483617314fe0eec0f34b079ab907561e48f168339e19fbc2146a097abb17236c64f5ca91480d3d257b0c1714bda05551540a5ed269f51513cd658a98d637bf45c9df))
(br 94
(k 9 18 0x138c8d431b922f3c9763335724bb197e0dfde63a5d4ebfd30a4195c9a9fc4371404b92ec212bcba0f4c9749fef1b33f8a3bc20e6c683de4216b28622abef1548454d354a28e697a533d3e4fe393abe37e69d89abf117b40a3227c65041232a2c6b0cd3b44fea128485a9612996e6f3df3024d968aef1548a466bb469d7a65094291e4951ccda9335fc6342d633459aaa34994affa99a46aef2d48a466cd39fc6f431657f61f93a854250ad29ba8d5caa82acb7cdf78022d0acc45392a0805410c515f282d349285405a524d94cd54a284aaafbc1f92510554ca3e8a6948b79df888a228a4a939aeb8d22ce6c67ef7f1316a4c7730110432aa63a2cac344f1a92d58ca72b194b126aa95ec645a7cac7de3e95aa7f2ff51f4c632958489e2aa2b54e794aa915a59ae58e39175f1a4263aecbb83278c59067ef0136d565cd75f12eefdccd72cd308a4356529fbf6c5ee9f213af3f7af59e66edd991246a76cf96daceae0c5ce58be307b66d92eccdb25e9cb8bc5b64bb1c7996643df269a0cc51499e6b1a1695b485e8d53084825791cd6f883cca64e418d44321ab8b1668b13af12fd7646d78f31164bef9dd220df129ed9aebb1ad5b99ae5700962bf29d06d70f024fc477e986a0dc5033fd4013ef3567aa97609a68979e2d710734846f524f134ff7b5c6522df798a6521cd8d93df)
(br 89
(k 9 17 0x29d765de3976b9091f5720a8bbc2b3bd7b464150cb49769709b125cbb559092f86f2098fe3e63c1a34db794135c9b2a8ae5ccc39ed977a64de792ec7fde4da4ce7a37e0c5f43ea1085534cf7ef1e71c45b245a5ec7743f51897aea44404d4a68aabe7637a00bfb9e4d1972cdfbda2b1d31277ac21bca4da92f58b46ddf7b91e50766f88417de7914cebf12c4bb7f41a5c372b896332bbfbdda2ee4c934be1917b649e795d79936832c5272e362ac1cb37f2a413262595e5ff7926bb24e0ed410d5b9ef82e0cc0dba5738e61d39620f8cd075c3361cb8ea8e2eceb2e61d38868e0d926c7ae12e5c971fd4e8eea0b91f5f72ef913696750bc7385e7bc2f0db18962f79364526bd8836ea424d92e471b31d4ec60dd592e96b8c53c992675db1d54ed7c326eac4bdf34bdcabdc9b4187f2a909a64c973325ca79325f6d2c49eb8bcefc8d49d3b192e4f12e6cd78bc326c8f56bbc7f12e3cccc7f4ba5906bf1cccf6c73538037f262a6749dbf57e194ed7abdd626d0636619a64c5eac30724d162e57d3917ae31a3e7916051f78aa9b1e6d7211537ab17ef67dd92e96048a632b9750cd624ddf97ab8fa4baeef8952bb36504bb6397ee85e65114529eb12a5b2bb41c59fcb)
(br 84
(k 8 13 0x10aa89aca4186283cf5fa5d3e2a58a5c7dd966d28332bcb8ae27c706c9627a731cfe9b31e0f3c4bbf09d4f3e3cc4b108965a1ef3aa0842aa2b94ef9722529d165a5529cca822ac96bc5bac4b574f8ea1992d7889631dd6571567ef3df3094aa0da7d04a53112d3e6c9f694ca557ca0fa928834a5522d96f3bf119e3620b1876315722c864f9f0946296fbc9b55a7c4307178917bac8b9fc730c9652cfd38360f998629627cfcb89a5557212fd3e5f92cdeb3e2e3192c1cbf13c96bc48bdd69fc727d864ba70dcb)
(k 9 15 0x2204969142d0ca082a5527d4e623f9684e82198b45516af74984f3c4fb79ef98bd9b115544525bf8531a4f896c6229966c4b22bf9fc5b31afec1910cb43fa2948362716a0ff50b47f4695506f9bef1348a53a7d2ebdc57064f3fcccd2aaf7bd22192e664ba9d067882a16a18c655412f6a59b28afbc5daf5579a1bed98abd4126ec64c1964be908e69f679fccf4f18b27cfe39dfe997679d92fd8b3a4f89cff8e1a27cb43ef310f99697a3ed3efdd24df48554331f69f78fe125880844b466ded5eb16834c594bf4f8fa8fe4fa6d778f327d265a549878ea71b13a020d9fccd83111f59a42669fcc73c113749a1bfbd1455268c662008a5f7829dd5e86893555887cef48454bd20cff9efde9729d9e5f30ad8b443e7fbf4c4526e688a41269f76695f8866064ccd25484968a969451fba086945024b482194b42d20a28a5f2bf11543204ac4d25a194b42d29bcf7cc191d5069e1710c242d550369e2793a283e3713a08ae4dc994bef0025e37003366619aa8caa526cccb4198889e023f8ca28c57ee820ce942a521a5aa947f7526cf78cab52f3ba9687bc01692d4b4a4750aa685245a5c1a8249a6d3c1f17452a43217105e48d24efaa94cd54877c2f2a4325a1d493652d12cc4821882ea52dbcf7cc168c51411655285a5f165005554af95f881b1d92cb41b154bd1482528ae8a522b8fed14aa62fbc072598ebac08a2d4a348b630c5fc650cd14042d17799aa86992c51145255af3b6ce739cab4faeb2ec066c8b630fa9d4cd55a2d4876149d64c96fe32854cd458d09e5e4f149a08c44d335521cb)))))))))))
(br 125
(br 139
(k 9 15 0x1ae1715455044becccc2b8cc5b7676668fcbb1899a98bd550e996bbb72dd77fbe4c395d9665636ecff798752960e64ccb4b32c7cc599cde81739d9fe26d9f88f990f4a4bde92627d55e22ef64af5dde8c6b3d512673a27d4b959b0553baca2246268ce96e554d972e4b3fde49dbaa578966c154ff12e5522299edf756c732d863ddc325c6bd74f92f2d1c9e25dad996a64e93b663f7bb4b2ec6b332d996632eecd2e1c6731986634ba70e45e0fb2db65b1e6d73f7a5855d566ddc98564711d869626a9cfdf82a2691d247da2d3e60cc543a11c740492269093a32aa0fbe7404920091ca9bd61f5c9493a47549546514a70c9babde52ca2755493ab9268b047cd4a30774241ae0ae5920a8d7745d8ae8b581ae082bbad654cf95f277e6b97ed12a7f9992d79ead65792e24d1933457f7666229aebf68c98d61115534788d75caa9fbd16ecbfcfcdab)
(br 99
(k 9 16 0x74461c92c1c91dfded12c470e0988ca94b090bca62e0d8ed3c3da25952462b084ee1c8754ded3554aa9092792615b48b8094a219f52a7f8813f94a9295527d4c5fe27a4c53f2ceee98ac14ee487211c3896439de0e9545c9f6a4f982a931469a93ea7a4c554bf88fabeb27d5602bf2d4ee83f6aceb07244b498730e6b6693ed47681d39258844e228471e97a924d57823759f49f83a961ed5a93ceded1a52649d5b04c54bd48073925f14214da5012461b014b48a1193ce80c197b4a62962ca64b09278a62e4f92cc51863ea40d8ef5eb1f58492e94390d8124e4ba5cec18860910d3f9a33a7d137e08e75aeac2c59c398693092cc5c934f13b5e4ed490f4b0659aa46ba75799687a5bf15526a95b91625dedbf24d5f9a49a2c5c7ef934f29552d76a0d7444b1d10d9e93cd22d277e4eb7d5ed7563e30cdbab671ac871b1acfc3f19d27832acae3f13eb97e4ec18562d6b20d0d573e0d65b6a13aa87e2d05c9470fc7d57b43ea26bf1a50fc4f8a13884fdea92d0436b8a068af7bc3b4a79c9d00b149db72ad7f528a0e88ec2294748e0115ae91ad3bff288e2bbd67bcbd2286c9dab08f7584293bda0751242450dcef0265a9e0a4e97693e9dbf3529)
(br 104
(k 8 12 0xd4311ad884b19df89f873ab331c31dfce9974b1658a746fd8c5916bf73ab0fc573310c1b89eeccead4b1e26b14c3a9528b74dcd062354b184fcaf7e1686131d5185124230aecd4cc1f9985a961f8cedc5c22db88b869f2e2fcbdc9e0deef1ddb99ac1074cc690c8bd98553318efc692ecc4336f3a658ab7e2ed575c5b2a86a194f13cdedec4b137d2e661adf97ecd09ab930dca92d2c4d4b7699886213cd4aa2b6a1a8b47de1acef2a426fc5c98e697e4b117345c2d4f970acb762da89b526dd298a6e8adf88576ed505d8f9762364bc877306079d88257f564bae4310a8081b15988b46a121b8ac1b35191546e2b21339f)
(br 89
(k 9 16 0x54ab4f8fcca6e48332ff792e41b2ecd49264fe9aaec4a95895229abc12dc3220edd861f5d923ff7d48ab292a585b3827cc932dd765b9f91e7cc976912f6fb24f9872ea46ca3ef4a46e4ab54e08b793177973e65c8d8ee85796f3eca4fafca6e45bc1865bb93106bf7e241eccfd896383aa2a52f7a43e7fcc0a1caad526c91df78fa424fa953fc468cb8231e419672ffc4a92ad63060499eefe511c938324cccd933aee5df59621cd78bbb70e6be5c8fab1504b1653aee5c69eab2d6f2657b65531eca2ed7695ea754b2926a97de4899efca6f43f357f287ec7b48a0c8c7f8beb07b5f58123919fe5dd0b4723f11684864fcb5202364d131ea97f6e723660cb157a3a5df796eb16a849a6b7028f68c8a8fcccb2d549578241856b7bfd5299d05432364f9bef2a57214ff36cb29aac11aedcbcd51ed1d0ce729d6cdf8024b27d26ca008277a4012d47004326613ce4b7558c9a457f48fdc47a7d1c9d635f229e4d3a0f19fd329d3ac10e4fdf66dc00844e45269fde1ed5ed4ff70e45bd390f1f7a7ef6881e9fd9348adfb25d2653dbbf39aad165b091efde223556f2e8b47a7f64fa90e6cce9aacb156de4cd99fb1b5)
(br 84
(k 8 13 0x14eab29cdcc33b187069e2acb4668e1196639250b6fbc97072d0740a629643a7d4e4fd5a193e97538664e8f320df8df916abc722d2e4bd99064e849124357be5a88b3925cc6fc8ba72953b67aa7e20ea4bb25ace749d45d287e4b2b9529b2e12e5c63290f8ae4b47a717e3d4433da41cef10da67c9d4f87e7b4892a67ef993e97212758e1b57962b96659e49b77752649969ccd5d85a432519d589a67a52ccb361da93c577573f1e04e74e626c18e68303c5353b6641ddcb952bb8f2fc8f4e239356618955cc4d839f2ed065da2486aedca510612aa52a684245a69a48b55b2949063de0469d9411b5044434a5a2254f560ace8528fa531c1)
(br 134
(k 9 15 0xaa1ca282a4719c8cab3114a18aa453b2252610a19f82964a19774e10ed443bbab0e40f9c8865b6a5533d56470e60d16a455aed0e7c5b1dd2c38ae5b9f8ab43390428630a24fca42190988bbab35ea4b99f550f9b1534054e41d2943238fcbb3b8711cae2d88cc6933f0fcae933716c8e77b73bcaf55842228f6e29579b224fb64d911724f987d48b9a1eb2d842878b52648977e38b72058ec0d3e57ea20ce4653f238f31a4f58ae10d5a9caba943054b6f4af419569fa920e5e949447138bc457a52d67e2c2510a2457a2dd9356c872b8fc1e657af084af4a5aaee7d0c2913a958c5ad989a43af931704a4e128b56c39630e64c454f926bb2d4324ced3c9f5495606acce47e2a910929569a55a7d0f1463571739a970345a22192cce76457deb04c94fdac98723110c04311c8689e4567134861117134b34321bb33)
(br 79
(k 8 15 0x64a4489ab598534e488cec45553da8b397a92ad174a4b97e5943a41a4d8c0f10ecb94b3f5254a0c9fcf55cb2bd7ab3195076231da98b4baa558721de06ce74d527e0aa44ab14cfa184a332d4b52c9f2c59b22a525d97528a1c8cd559cc52aaccc52ad598a649487ecb4e6d9f88530f4aa91358b23824989c931983bc54b12c59494448282a255d60f319881e52328372e7264ad4b4fc3b25ce55c2513bcbc16173920d266eaa6893e970b44866721284cfc4ef9725d6cbcbd5298a699aa50bea4520cb2926b654cb99a25ab45b7)
(br 94
(k 9 17 0x92e59bfd4d335bef314aaa90d25c121f935bef334a759beffea0ed0d1e61282465049ed22d521a41a2df7df30ccb6833f8b362df890e4ba45064a558691687690ed3b4a5bd65eff52451772522947bca952df31a5f78f6928b60e2daacdc4d130a53b4ca5299868482a5522883393da2f369df3115f78721a33be048cf55049ed2e4320498cab79c553db7cc2d128d23a14936a4255520d8df784fb29284a5a3ef613488e6329094dd2691d2c54ec653aa98bf1194836354954372c394492372d106425091a4f794e9352a47f4df300a0b190e424f683633c6e0c671bb58831b932758c9703e4d6df78dce4a1296984d2419c8dce17251acdca4bda4e8299bfa4251cc15f29069766bef317e20cc5249adce90693af27ccb5239e3865c5910db71a40a875545a12539073a25c98cb2262498cb924eb389b0632c894e089f418a83686218396a4b8a8c93aa50d20c9d30474721204ad4b1cf1955036328a2ce754a4fb751c9f332bd945bbef97054fbed4c4733192e9fbd6fea078e5840d1a4f79954a121efb929d5)
(k 8 13 0x23cea45ccbb870b40299a695c67ad86c5a8b2649a4445c95dcb89de361b91cab06b31349ee623b5cf8aa5ba2e44331481b392bcfbd14a92396c18aabb8b9d0e4091c8940388a296a5b31871fbd148f174a3fa9ac2dc19d0730f4a23983621892c5d59762591e2cc355ce957234e16914128b462964594a9779df88232783a234b3912cb42517a29ed11c232380e5a6998a5bef166661ca7514c32d4c52f565cd51b914194705a8ed61cb2c118b4065c23471566216965585a96666191c6615348cafbc7ee06d5988ca4719809762d29439f67)))))))))
(br 155
(br 139
(k 9 16 0x9a1c9fbded1cc3fdf63808ce0b735d419b9a2a94a4d52f6bf70e4624d888eb120242aed4a57a7dd4a56c1cc3833bb48cd9b6d59f652f889b7517673aabd26d7afdef689e8745916674708e72314488a22b62166ccc049f18e8e359b0d472c6b7651ac6b0e56e1c2bbf104d1ca522b597a6b3629aedfc656ab367cd58b29bf0d462658bbd5bf37b4550110b760fd297c5766a52344e4bb0e5f884986b7bf185962e4f6597064117ee2d808a4352fc8087cc6a5219978b2df119dbe2f994ddd285f1752294e6d597cc971d1fc86525f34d0747cd9aea5edd5156331d1683ad5012f69123a4d3131d9a32aa66b55148b0c96e52cb923a95c3eed64fbf98f98637c5fb8ea45cf97c4673e6fdce4658e8d4723117e3a7ed5419198abaf2ac8ce41f350977b4ab198e8d4c4ab1894bf832651a8ea5d92c8c7e725ef2f88e4746a62c62287a4f98162fbda0788d645c93e61cded2910edbde65fa1c8cdb439c8e8221f33935fdf6a598788bcd7e3ac897f173c4752f307997c4a4677e08dd4753522d58bcd6eb61c8a597041ca6d94c95fba97a5225fba9a82e39a7a1d7e8b8e1d57a721add534bd2d2149a91351f68fb4f388ebe77b4fc5177c2d89a521196ba89b5e61e28b9a4f9d46b6b8e6ea22bf7472ac6b317f1145a1d0fb948d7f78723163b5dd)
(br 145
(k 9 16 0xcec11550a01ff4da9e4039eb8d2d0acc24a5f34290a021f3b517cdfbe157d58b1a8a035e442954f58f9da9897c48a1c9e7642546bf30e43f46969f9182725f1792f88c406fd8553c9287eb51e404b4d95aa2de702ebf5506979c7ac7eec24a1bf7c4fc5e425012d12e02b50f5c6a28fccc6fa96a18404944fbc93e851fd9ef012d1882519d07fec043954daa29f37de3397e8f2cd7eb13f8d16d1e3fb51e554fd204c6867477923d0a218d8563fdde025a3050a31a16fb82ff96d4c474fd27f616dfa6f98670a4bbefd92ecceb706d16a64ba7cbb8b3f7903322c28fcf592ec7c51f6b1d523b1a339968f428887b46c8fbef429697bcc43da7f16f547521c28edaa096e750257f0a7f534d770ac1182568f1764a7e17a5e17fd9a6bf0e56d577e405340117886125d92fb24383af497026ec8ce4074121d2e6210c247de1d315320c978b12e62a64fdb8b836048e4f18232d32d049a2098bfb034637dcac0e5f783612048ecb90662dd873670e5ab1cc55f3bb9f3f6529cc58f29d4c564294d16b31171e5b98c4f0a4ba989eb8cb3f1ad6ac11e65beb9789760e291eb76b830c7362f12d42d5b7e612eaaf9c28861b3560c5e41b1e2c5b972d52f0a7e2d81e4b9f9790f06577615376076ef2cdb65aef0497b73f16d071e0e9a47bcbb252b14ebbdb35efd4e7c4d37ca68f7de1f35f8825b5abf3857529)
(br 142
(br 104
(k 8 14 0x550b464cd31064012d154c5f78092d0c80486e29973666db98b28661b08d74090c9687e33311d19454808e886126297e66629a048435df06025778ae612680cb8125f3cb6517646666a4ba348916ad89a66821795c4d2d81aac232d8d9765b08c6d563aad67c96ecbbea3ad999ab516f145aeababff7ce189a47e396609745b22bf17d2269f88125dc59d60ed98ea3f8f277824366a3ac0c714bcc543355843304ab8b623753f22e99631c52ae3c8d1591c487e628363a0f1ea5e2cbd729)
(br 109
(k 6 9 0x4a191064a11968c5f798a46d38666e46e18876a3a1b94e12118c8c4d40d53ad50463835ac5d9f83b5e31331ac8c6b08dd44a352b16a253f0c5048a4f7329)
(br 154
(k 7 12 0xb62de3843cb6d81ea3736b308f5ed673173546b398e6bdc8926bf5452ccdcb335b0a9cfc312a9b231890f26ea7410344a9a62a5ca4ac6b6190ccdb3670c30615abdace62a52fbad53fe6cdf74895edd7535)
(k 9 18 0x2fd162588e298b17ce2dccaf6b1e23156cbf7335a2c7997cccd5e33c45d3b60f14b8b7520f1be62daa8f3fbeecc507add9777cc5b37b32d4fdf764f15d96a3d47cc8c790be349e28b975ad78f2af5a9889b7ef791e6d43f0ffaf99c8663764d4bb4586f565aa2d563cc8b1b8a60c5b3548a52e639aeecc8d5aa24aa3aa68892a836eafbcb4472a988ae2fcfcd27bd6a52565f11ac5e5f9eb2fade52ecd38a61027649afec1b0ac66123113c9a537a4fde7ef23766d5ab7dc8d913757eab7535c131c3219dd976ab1b1663a47225fa9495264d7a5d76c71f7a1a298a8d15d545de8f1614aa48ec25f16a862430fd52838a0690c945b55ba8362bc5b0d54ac5d8eb2ad2e0ed72f9aa8f2ea3ca5d7faa41997144362c69ae58db8b105ac291303bd6c1df1618a8206136b1e61c872129fc5956bb65a580f039a852064689b58f1016bb0b51e2c4b22d1d6c469ab5918b16b1d4d7560d5156b7635e59999edb03cf6d6c1e6c5316f983b8356648bd5ab6a3cd3dd8b645cb4311c9d620cf35fad9fbc8e6ce29896ac5691e72f0cb5304b51baf9471fcad4a707894dd8df14a71b8d6bb29be62daa86eb5104a7f7d9b397621c6836b63a9877b51c193320c861baa8b68a2a98843473a954b4833ca3495f785b4184a7e5739334c5b53110cea5a168cd5474432ad1cb6068c4cd34009769f3152558323a35f7886331d1e66cd45b16cfddf79568b2ad0e2422df50b687bbc2c332dace6c256a9d56a3a523f731d9a61eabc98a54ea94b24c78d1d43f3da6cbef36463aa35b5418f))))
(br 148
(br 109
(k 7 14 0x948abda4b8d26a2592bc8966c9a80e23458d0742d11c7a5ed444138ac4464a341d5e2a9f9a474d32d06a088d411e51a3a2d234d4240d6f5de86a451b838d6253f0748c644be28746a2ee3d2f6a6264aecc95dda8af5e2337508c3e67e4a349a992bb4529)
(k 9 16 0x2298add3284a82168eb38b620e5958bd415304ac516a098a3a7e5d9d407ba81862252a96a8245b28ea8d1d671d4a70eb397ab5cb246dcac3e616da912aa653f176aab5135d43165532ec06208945b129d474416567244410eb3b2ccdb72b104caa603a836a449355483653f3dbfd46b4898b9266dd98a066e862826531474c54ba1d222dc5de767185762d954653daceb7244614bcb2b09467c521d94b15521d14c532b2ff491a23d05548bc521d9431453da7e1150465589638a27a2de7192bb553296f8bfa54ef99762731494be2ea2690514012ed3d5420c79531a2a916445b8b6719caa75246dd96562a906ca19e289e8acb531131a59a3d54ca5f145a3714313751a828a7e1a22d2e96835d8e72227aed228304446af758f1acc52447fbe5e49718c38338f01e34bd9145ed83c5a25edf3b10cc3cefd9c4513576f2468671fb65d9bbbf624ddfa98fe9b19e3cbd911865f2c97489530648badb9a89e8721c9e565322cfc4d2a8d48b223f80ed60e444531e915385716ce47a44be26a5f15523d228b7615ad439269f90ea7354b02391969143a089a9363c3587034a62b8975c1))
(br 138
(br 154
(k 6 10 0xcd3f111b3c597b26f978b2f145ee5d1e2468788ae61131b3365e3ccd9668fc4d9ddb1308523f0fd966b8b0620cacd30f13b30ce622936ce788a6c5cb1f79356f248358966b65367)
(br 160
(k 8 13 0x15c663b19566962591459a5a09ed1143e1de993662fbc4f0952d92060c5044bcb2b26c0e4dde916796926cf2b5310788bcb127a5967ae6eddc28665726e59a88a350c6fc3116848962d35e356a59e4a08d26a98bc8069e1a754b385214d4cd4c0f3649f8a09e4b54f8f2f40497c6962bb79649765718daae96a891144139c50c9be6d14b29d39ae552f8b76f9b4cbe78b627efbb67)
(k 9 17 0x34cb32d26d677a5dacff786aa29a6d533c580ea76214ec4fc48d6ad9a6cd7d3a70c5848564a690a3cea96a5feefef64dd8f304b66d32d574ce2b09b3113162622db31e57a76c7535e20f15f9aafdf762eec74c26d885c1d61f24a5db31a604c962e9c69e49abfbeec9a12b08aa4715966af63c5aecd583095aae65392cdef16bbd3b11e66294e962b14e5d9e2762cea72c4dd32d41d531856a777644c19963b15b9af13f1fbd14a659da976b33f1669bb11a70ac25ea696a57ea9bb625f3c9bb1e668a6c6126abca9cb3274d7999629a149b6642cd978535a8f31856a7e2ea17f7dd976febc4ccbb2ed4e9629c3c754fcd55393c47fbeba58aecfea9b0a6bc781fad6ecb3834896ab34bd529ef4b3fde5dad727798d5b11fd4e96589361e3ab2269acf257b86e315a9761e225839354c5dd3976df39269f9931e58c2af114c3f25154795d298d826078ae94d1e360708c7e64aea3c969c3f479c9629a428b5fee57d9eabf784a1e393763cd8c47c5917965fa3cba29ace7985db15eb5678c899665ff3488bdcb5e23562d969b26ecc799787e3663f112c587e3679792638535db314d0ba62996abc4b51e796961f89aab5fdfbccdd2ccc6ddd50f367fbcd32ae48f33f7ad4b50ceccfd78ddab8bc41e65e5d878d889a4b22d98bc5fbed4b554966c545670c48b6715f2cac2fcad72cd23198ea966cbbd26cce5dacf2ff79a9765de98768b34f544d2be5d9aa4fdf6a7e10552524d8d91483b55d87)))
(br 140
(k 9 16 0x3322836b71e4acbd53a714c6b620d9a4dd328a49c656323c36669a1a9bed34109c3633452dd34c131a7b588a1b19b097e5d10ce4a7328bb9e46db8d8721900b741904b297e52ae4283bcae6b1e6238af8e469e6dc6c85298498eddbd3315eae42af117887997bdb97e469788f11774ce79e5fde9385d8d195788a6f2dd639118cae6ab74ccb7159497a2ee78dfc3dea61978ff333ccf65e68bab7af6c8af823ce342714d8cd948db96e66f205cccc3275b2f11c6a1746ba6bf332d89a0fdf8d3853321433535b012144e1bae8ba0febc614854d33d31741fb7299aa6b7e19add6ca40d174f98bc4677c4b72ee68bc5a7aaf21163d6e3f23c9a9be0e8a51c35238cc537e7ef5b852175775d429ea9aa21f54a41e7ba35404352935776fccc29b1986d51b1045e2a64e20b2d5e7ef4d1899bc81729998c522a98fdc530a4eb620b0d9e6a9599e1b532bd626cb773cd5c33565bb0c402dd2f69986612a08865aca128b56c20928b634088b5e42713c943b1aba69983ba69997860ed5f769037ab62f26ab2c47af1769c01c704c9f7f1a0f5609a796ca10da4cb4d333511c5e2dd2396d1b0a5d31cdf79036fd1b960e6357f82560d462f2159986aca03c6a9a586e57a281b474106c45110668a31dde22e2a990e4b2999f8231ccc4f6e565f88a5fbfb5f76933d0e631152cbb3499e580ea633d0e5e19764e4c3823993b71c9e661afb7350f995e4334c684a6ab0cd4331d790e68a4f295d83)
(k 9 16 0x65aec835d9f84e5b5e269966bb331fed916bb35ab8d9832ddb8d35abab5c1b35c184a208e8b46392c61293cdafb6649a66defa9b05e4db35cd41967354acc1339a6966fe49fa38f24b1ad5c8533ed8f97e354ff257a299aa673fdb29186ce3062ca6244596fa669e187ec3bb7934d766ada9b6b779290948669b262cc68f1e06cfe6ac5e98866b8fe2f7c6321a2ed48bc1176bac17908e136b34ecc858b1f22cc12b34d7a6a259fb281e7a66aa2ed4852e97fab765db5f04a61c1e64b05afe25e9b1f0d6629b64af8f6335c9de961a57fbe19428af544b0d88d9c5753324826a8799799ece20a59fc59864f1699f8ae265a88d7b920b6146a3f4b6b8da7117b6bee62ab9788d6791f1acbc46b31ea8e76e6fb1f251c634599d945e2650fccbaa4799cdf139fe490b6e520827f166307e82356b8d2ccbf6b16c8aa7731a6bb1b095848b0e5998f766adf98f6f06074827e22b398aa662b74d62ec4353384122ae8d4c55d98c1d22e79f83d5be61b78334d7b4db791a7aab7292f8aef263cdb2357e7f175f2233b4cc32cf5cb32cf0cbc1ae1a5bf9667f7317ad61a97e3f39d98317ebb7f5786fdd9977e7e1fa98ac20de8d67f6f07125d8acba419f88b6e0ede48e5d94d3c399e0dedb2cd316f2f5cdb5b96addd983375aa5a9f95cbe2dddb36cdd79cfbb8f1ac3f2397ab71e318d5d3335f97e67e9adc38be366e66a88a6e9f83c5766bb6b78391a9)))))))
(br 113
(br 140
(br 100
(k 7 11 0x6183457d494f620da2ef422b0ea445b15ee59a87e60d825f8b6714251fb89f66f4dd23da377ef93d4c2842098cd14932d06c0e6aa62ccbb5fdf1d92fd563671ea774af367f8b74c7bfbd0848a6eabce75664331d82ec72c49cfce669a4291242012c48683266ec44b4111f68ec84a68a1097ad22226a1983e42171a94ec72b39c1)
(k 9 17 0x5e97f8229a6694354cd7867661a84ea762298838a9914cb715d4ebdef4996669ccf11559afbdab822cd8addd92cc9e76efc439c130666f460de911482fbdab4a5f93c9f7b5445cb1f7a9839cd3cabedec411067143315ef50a99af11e53bd4cd58a763fcc84b32bf5419ee98fab523c90a49b7eddf899663579bf6eb3d914c9365edb3ea714d93c8ae33b332ea734189a98acdb7134cd3137f2d4ec4450cc571acc888aefbc625f15394e0c896e0d2df050a990a44212e68b43322896445b22829a6298af7d4e8b1f8af666f5af906687bd036274137d0e1431d29bf6216dea983ccc6c3c12f4fccaf0dc877aa57e26fb570437b1b79e615899873337d0e0ff2719e19be1e2a731e7997bbb6e4cade4c778ae3b0e48a362296e9e069d93366c733610b66621c290e565e886537e22690f65636e0ad0cd9339909214935b186a6855e249dfb4cbe2a533776fa9aa8565ef73046e2d8aede7986e438f24ecf3c99264a965deaa85767eab7644d9549276258886f4b433588437a826b762cf354a0cf1d76c5a90e4520b9889e1b15ccc8704bf024b329c515c5b5214e0c282133218454f218dc6edc59e096619d4ee83633d5992a5621870552b11b2142a666a0649de426e168989e361b8b89a1b27034324f4ef2acdccd4e7c9f0d9624e1bb1ccc330dc9a3921c11146e0d9628245210dc86a76e10c8733cb21f049da411349edcac30e08a645b124ea4b721976a9cbbd3583))
(br 152
(br 95
(k 8 16 0x24cfe49e29093d4fffd4930d315264bde99b537cc9112d26a5bd7e203e5cc38b1523e43034ce4f7c9343a7f5415908b68a6311c3e5a3f9349f935d99c78661992d9ca712ef892e0657965e84a5a48c79062d2b18cb601a690db92625aeef447ecda927526a128acfce32a91268bd91490887934f998fc493a91496c28b62b0285a4f8280c941dcb96d8e2b0f18bb27dec9548994a46e2b2493a90d3f)
(br 81
(k 7 14 0x49a7df899b926cb7d161cdd86a33b263ebc3d63f15f12df647980b0a5d984b65c190ff65934e338fc6b577a008f239550a73457258ce290a192dd1b9210843b2790fca4338a49a7f3644376f86f9a3ed27ce554110fdf796d892235184fc1985a9)
(k 9 15 0xa641aed3e723067cc1b720ccf568a5393486476316d92bb338c24d974f873267e0e49b2e9f41a592e7de5eb04e43230e48723f5ab1523b21c8fea43b0ad3e7233a288a962681f1e10c98c2c914cf9f89a39639df9a318ae63bb24d6d1611d585a964ba2cac0100c567246b1932354b0c2727f7b4394f93e5dc99f976c60ace42b4d064d52e77df85d948c55c8f17aece4571c8fe764223d0cb4992665d2ca55acfbc83923b186a47131268a3f23918a72b9c842394d0e4fc8e564c86aae472651439539f9d8720e6647986a0662e599c133f043320e678d3aacad2e1c6eb7e2856f87faa1ddb84b558be5d9c9755bf876a729c8a970e4b8fe0cbb2ddf786b5218cb7647e39210d9c7e7326698a6fbc3f1311548724f260b34e67ec42684ca91c82286ce2bc889b92bb8f37d8255c7a360cb1084534a268ae13bb99872ddfacd94c9086a2246adca9078694922293135dbe22b3842b632338cebb9939930a60d313344dc93ca648499391f48c8bcd26bb299f33)))
(br 161
(br 145
(k 8 13 0x338fc7eb39012a47222310fd1e158e87e8a52088727cd7a3f3310e583b37cc8f0ad1f7bc82338cf962206ce48a021ed0e988a63f0927cdf3f4793e8fc122d7645cfbe5297e207ff94e48a410f6824c4531f94ea8094d2a514331589fbd27e521fa3d04159499612d9310d072b60bc192d5614b447914863b2bdef49b20ef0eaf7914e59c3113e7bc3a7209034a43c7e6bf2791881bb3aa438f69773b402b13b21)
(k 9 17 0xbde1ca294eaf27ca614c9bd107561ccfe08521a8e64c0955cfd4829a91175408d49a83f298529d520f794cfe0deb21c4f7f218bc809d50d4c20918edec87e67c919c1f18cbdb9266105cf2423ca2cc43f1a8487e47b187e3a535e1a9266f84bf1184639362184844a1f988625f125091841243abcc724bb7f113ceed6efc45b45bf92ef24a67c06d9e228a6795e6f86849a91e3f2524c0d37c24fc936329a991162ab791f683724271a8881715def1177bcb1609ef2103f7bc07fd67da4a05e3d822272539f89629f609c809aa7e2625486b965495297df3f2a4fc54c8925df8db84aa92222d49622adb845b53e64d13f12625b91b56afd9212ec5365ade7d52fc48f57842559c91a533e14d4e08250914b661734b74985531276b1862a665a58a6450a53e4e9c970eca6423f36c9a836ac913f32fd6bfccb5c99f053aa22997226a2a8693f0b52326a99ccb6ade91f1a7f31488b197e62ef57661463114cf2f6e18d26421ed352ddb63597b50e5aa49a2df897ba26a9277ab5d9126638f2ecff26bc3397ac335114fe4ea41b096a4973564ce409c9b124c0d8f2d52f6e2c4872eac4b2d89633cb12c2c8553ad44b8b2af0c7485285024d4af5486953ab7d43f18f026145bd55beef9f41))
(br 158
(k 9 15 0x1220e5f78c732c1b52d5324bd8ea9831a851764b6718cac7f49a98b6299395cc70a2acb64b672ad825626a99930b7b67993230d88c699b725c4d873fd28a67fa9264ce66aa54d0b3e4c98630c8d89236e4694d6f3e5d9fe944b3f8c307533acb7114831a18c2933aa58aa6f6f6bf112c8d45e09528b18e5c63935334443bfb7de0d25f548745e090efc59c4119c28b61cb1cc8893e6daac79927be4fea917824392d56ce49db92e8724d2f3ac49ad953764b55ae71156b7b4fcab0255552b7990ecb62de4cfe175c9f21d2e966327e2c67ab472c42f9f5591652e0958c2438686ea6129175437c13f25d3ece4f93e8e4faa95ec6a9991fd6ab124e7d530a46499228dd906fab5e04b661493d12bc63d92bf466441a7f750b524fa648b4f9693eaa91c12ec5beccb96e29930a56f3e9954da8a955eb99c9345979270657b4c19d14bbd35)
(br 128
(k 9 17 0x185275e30f659f4a60cf926bba925d5e0e6f5aa08e6d4c48ce6adbb04a9589831a54dadf53059abd30c8baafc41313952b5bea5ba5d3e4fd4bf17d23348727e0d597ad5a92d67c6349d789a4fa58f10c6e258c54c1b672bca9bb679f8361f8dcaca5bb55db96e33a1eac39a9c1dde4b96aaf8f2bd62ce1c92f0444a957b0447d4de92ea961abed4d47894a66d4872a9bd33c876a5a8dc9e412c4a5199ca287286ce23ef46cc7da87eb7ab15aea9a97a9f528c76a31a36c54ca967962a9c90dd4a4baaf7ef46a9cda9f95eb12c67c89a9c1354cd54a2976a657aad844498f357ad59e6c31b31e9fb537798f7edf5c19226dc411a92cd511b04cc3ea8a6aad4fea43f08d9e5e47a1982b74da519eb7910c7aeb7932ee96c4632588ab53faf30d6e30d8913833e36d62ce49ef8b5d75bd793f8f57962a98c41366f6dc939f1976e336dd93265b8d47882db7612f7649348ddd492e9f152d7b760e686acf4bc89966bdbb5506c4b1337faaf9922b524ef5624248868bba937ef5626a64aa48739c1abdd06e3fb7197226cde99792b523c4783565bb3e94433389a43b704a727f5e4bb2c7e36ed5b1d1)
(br 131
(k 8 14 0x2e2f356ecdd9f2c42e022eec439a90572424bb5ab04c433d88887e2c1dd0e6d404a7ce4b131d52643918de953aa7cc8d31f557afd43ef5efb50e53222d492763aa148c6f6fbdeb054b15484844c1312f8962a9d5063ab7aefb93e8d6eb54559c8c6f5fabe930d62d12bf2582347249fc127ec6f8956992ec4fabc954982bbb1dd0671e990f998299cbfee68b2ec6d44317876319f962c343bb2bd5792619332629cba2d2ef4b43b2a4fca90c76c24b74f952fc44b1fed8b8c12112d5e5a5ba284233e094a781f9087efbef4945dd5aa4fe54c9976a99f330531c8e9f55adcb734d3cb71719da97a3da7de0fadf7d506d48c85e667b707883f36ed593b118d1e3f1659a7af27521082993675b96a7f5e5d9776e5beb96ec3dd2c478952b1cb9fcd)
(br 146
(k 9 16 0x65977aa5d9774bb2d121552933567ed4210c99c977a4f318f5d1e47c9234c3a56e93239d510c960dc9de8cf92126493e8bc1063b34a29863169fb5364be27cc2d3f233e8de8bd8b5db0f75e40f13aac46a7cb50c7610adc0cdaabcb4af0d93c98478f0b65d26c624c99112d24da69f354b4f32d6e45a3daa5be8d28fd4525dff10cf2e33a14647ea5279d112ece31c7a15aab7d9bd06b265eee8963ee319cea8b793d9a9196425b979529649cf91f4a459b2bcc9fdb9e25598f5c63afb50ce15c7908cebdbe66e91f1a1a46eae4a090a1a9a637261097a6ac626aecc18b5595976633b04ccb2b3187fa6970e1aa7c4fe9a98539743b18a64bc2a1f0c674f92383561f9fa86ac9912dc7e6cb44d5043955365925b27625b87e6730e3724c35d91f924ba1766a4bea8532cce61c2df117d64c9763d5b1324635b9ae8b086bd76722922de4b7c90fea504d13cb2552aa33a3cbb850522c0e23c28c8621feef10e3c8e112dbd25)
(k 9 18 0x1177b5e57aaed4bd559176a355335e263ccc10f9d498693b510ebd9ccd36f0644c355cf95666a985a45432dd6ab7761f324ca73e5f1990836a26b06f6af2422c857667bd1b6bbbdd522f348d6198f24c9c117c74c733e67af5874a6da453e157557b77522d99ad5bb2ee7cbbc9b77e25b89f5be9ad95e972bd6fb6c667abc43b58b2d6eca5c32eca95e97adfc9af4fa664c1f3b529443b5d924c877a10e4d5eb88e099f934d319dd96b164fa2c2d57dd95f8686549fc5715f26bd8c5b27d0eacb51147faebb4fa6467ab93cb34c1caee7ed4932da5edc6cad8bbd8cb793246eea4a9468933fdb08a52192edae229e325fcd793336ecccb587abdd32d929910d7635bd10f04bd64a652f6e1c976f230c396f2f6a1c90cc3d5a515c5b6fdd886ce4990cb7ae30c88fe61c9afd1))))))))
(br 131
(br 153
(br 139
(k 7 9 0x864b03e46aa63324d76e6691c7f25b58feb7db1e20c96ed611154fe4625a3df866310f99c9b6c355a380a1f3390fd98b19b2fe21cb6cf9db83bc4f19ff532d563e39e7aaeb862633f98c8625b82864f996e5a3f3cddd)
(k 9 15 0x690fdaa94ed7087527e58a9ef91a5522e597d43f292a8868a1f3689cdb8725da79ad0f1e208467e1054c7fbe5d9ac6b83b70aa7234a092e62ce18c795243aa91a531fef8cedde33a39aedc532a8a6522598e5bef3f254a5c531fef9baa71ff2d9c8368963ba54ebdb9525da7c78aa2b375af6e6bb2f7ca7672ac831ffa40c51ffc4af0edf1cb2c46754ff1d709eaa0c9694e5bcba0882b169dd064c3a27b7fa9b6ab10487dde6b62dd8d7ae46a1d529357a9ca713dbb3814cbabe0c936720d1a9649dd9568357ebef99e45b0f5c29bb8f0c6a9832dd1a3f675d95657234ff5c8d4ba5e5a499a55aecc69e316ae1ca716d1a3c4c7d74115e822d2acc4cc2b1fac4d346d3abcd9319fda7566687e82179699a7b441af30b47da60a7513c828b539613c0749a0a999a1724c861cd7a0c7852028f90d5e15492ec86af3fdf17ac93412ecb6a46190714db6bd4a365c9347d789e41a767107ba55ec95cd10f9b77768a9ddebe4af3cca71f3bea0f129eee3c3e63f2f698ac43baf326af1473326ac9da3fa9d7b7212dcbda1d0789969231cd1ae9231988c9963f691fd6e31411961e37b579cfe6d7dd0eaacb8923113c66127f9ee9fccfed31d552f6b483f87419d0724519115a48d5536cbb39eba0d38ce6c8f115483962fa979ff57f1d76ed4ea8d3871560d16324b4ab6263b7c2d7522f242b43a5d58bf931d63ebc2a8aa9e3e45a390ebf29a7c1))
(br 161
(br 142
(k 8 14 0x47124afff60d8b12466a6354c493861c9a514349089425669886584bd6310c5a4349cfef07e8a320686462aafa41907e365b8c98246722a864c4550c929eb1145313c6ec245210cc7f1c17fa5581a67bbcc43f2515f061fd5a48291e29cb8fc51e1faff556caf8d27987231d52e86e421fabc621a665b9251d04410c4923605857065b5595e8f162bd9d968fc31fbf545d18e0a3cdc4324b08e96ebb5f34e93cd57fc4b72ff57f7956bb11ebf246594d044947828923352068be2d27bc8a15cdc7e4505c129)
(k 9 15 0x174bd972d88a2da98accc69319fbe4ca46910c8b7618ba93b41f2a8a6cf265d954ce7e0fc8a495de2099df8af472632f6e6cb44d5cb325f8897c9b70e4b614863fe4145e2095525cc35b4116da6ee743e66925db26d84b17ae10ba97ec8b5f261bb8f0fc624ee4a0dae75b7117fbcd255073fbcab064b08b1eeb8269a0cd360ba8bc52c5efaf975624af79828a1c9245d29cd1565210b08c13e68a559b706920a6c8944182a497b4e4d741a28c8a62f24d86ce69dd97ccbe2d529178b0ff8842d5ddd7410bc77d861fa294c1904beb082be3fc4113ebf943f249e90e4d7456aeeaad497ccba1fd49188924b98e68ea6aeb92f92aa659abae61b39d48bc941345a6c407aa5e799baf892e8306ef92f166125c3e7be61bda5d87ccce47fefbdb7e4210f79fb23cce55ceddee129d45cdde3b43126c41289c971bdf155fee2c1110a29fbd86f68216f92657be2361ce89af1608414dcfdec27a4fa8fdf06609fbf7f5c93678d0943f47956ba47df324c3504c2479881fced0b82956826921c913cc15be68b8d6e821267696e1d1d60a0fcc21a492af07f78bbc16929af))
(br 169
(k 9 15 0x124531eb128c852d21ef12a0852dd15664bf114aa3325ade08921d09231bda61ee8663aaa4b8fda4535eb1d0676ec493389dc30fc70daf92128fd776f65c63649377e523397f8245e4a38491eb37d8fbb7ac98da72eccd07307833608f065db3de90ebea2f730bf12ee3c8f932e1f9cb8fcdbb924bb3b5e76dcd70defc46b4efcfded3bb0fede7455067366cfefbf992fc35af7b7c907fbad7376ed4e46b4c93fde55bfc19f0ab7b425149eb30c745e28e3f10a44b7a5eb2f0c53c79716e454696e3e7fc75cb75daf4788235522bf11548a1dcb831f8aedb2199f7e5af4c123d308ac37e23390f763c4c331ca4c3fe3ae229572d6c19208827ac5b41a2882abbb522f454bfbf2be65f9fea0a804a94fb24fabfa996a9fe2ff48b4d80c5345cf8a7a6fc4a74988bfe27d44fa98a97cf27f98ff42501648922a128049b1564ded3d65f8542a9f5334ebfc6f39f92f689441229f506483921facb87f2624cf8adf5304cf5d22da2a73f1272e0dc1a48e916972a4ea4fcf127c7b953aeaa7f154a08159769ddb1)
(br 81
(k 8 13 0x5594f5f924f9268faf1be7d453524dadcd3cbb1cd1845d184fa956bcafb7186b7cd7ef01766a4970fb956bf243eabeb631a068df5dd58d22daf0e48647a735ea63cab579568e53e5976af2beae3cfcd711d2e2e20a5c8446d79bf2e7e2bb71268d0c65ebd6246d3b38fbc7acaf3e63eb03ca41576f4d95e87cf2c0108bf10664bcb2b08b966c88e7e43955228f9ef9f986bb1f88f9deb3992bbb79d)
(br 97
(k 8 13 0xb7dd2ecabcb32e64bbb72ad86af27d576fb33a5b8233abe214af880b1bfbc3e69d0213ea0b1bb235e3cfdf76498fc493af6e3799f97cc6b21ab679bcc5e37ebb3ea069f8927f7e5eed48fc57e4694ebf29be26cb2e741ea558853cbffe224886a774bf2d9521f5af8dd734cb635a1c69291987eb7bb761094d2c5b5f102357baeb825f3608cb210b4cb4125da41119532ac329220864ff743d260ee9831b7c6c41908f4e65b06acbea4db1be21fb7b8b4b72ae385c05bce3d61ebbea20a6ce9566388429c13f1b72a8db61cca3d1f742d374af052129c64a7298dc9)
(br 73
(k 8 14 0x5b933924bb7ec4dd64c6821ab4dac42d2e9eb0c4920a5ba6de96ebb374310e935f8e4af4df4c9f8e8ce97e5fb26dc5b64d7936cbb12fc9b2dd773f8255adf24cd49864c169b1dd364497eacd062fd5f4864c10c906fd7742d15d5eab312ed2414cd4da6de89f491842b3120d2414490e8bb492ff0774b429ddaad5ed24faf46674fa8c9b72fe7ccf26726bccbb12bd3ebeb1a7f13ed1f8808c43255e080ba33a438cd369f19b3e4fe4db8bfc164d59269fb1dd552dd5e57e0ac423dbaad922ae7f0453b1dd26c7231bd75334ddc927cdd97994e9362399e5c839dbd08f2e6ba5e645e283c107790c8e55c934c5b3b5e68a64874fe09839232574920c90ded59f3)
(br 121
(k 7 11 0x365a215556720fad59695e638231e9c5dab29ebf24fded112f56208c6bf24bf2a54f7e4a75f9f506357fc4abc9c1be26097f525fb458268d89f511d82b1fe249e488ec932ea4a734209f36cbf78d941034e5f581e37b6fc95792268094dcd0287daba7e33ed21412a464a6f4ab1a6bf9f0f99549f1096d5a9f04c755e48bf23d391f3610d5de982a7b1dd)
(br 105
(k 8 13 0x1fbd9efc46b9f30e45bfc7047fb01d11965dabdf8b04c4821fb2c67243eafded120d7e2fff8cfe08cb1d26d895eab1af7e5f91ead6201c746253e0d784996679e64fe7e4df10b4fdec168983927ac37d8673823f1b164ded02c6822b1306f697ed77d65d9973e2dd8ff127d2e0260832055edfce1cbef8d126d7b7588fc6bf27343da1edfea0150467bf491fbeed6efc59a069762be5a4996bf5dbf1a92f897c4c4312ad3e5bf941d05c112f764b91d9cc19f1f8b075ec4bb5596eb17e2074245331c1c9dd)
(k 8 15 0x8325bf50abd7bda0cbeb7ee47ee856525eb36645d3f15bce810d7a760dae2bca67f04d95b9a654c196f0463269840129c92ada24f3539a6fc5a3826bb04d3afc9be27ef2eedcb7992fcb7212fd26a45dd58cca95b2ad6f07824f13f7e0e4ee8822e86f7e14a0edea5a206f3e421b836965a2794e0c68210cc971a25844f49bcf24b4b71be43babe214ef695efad1afc5928229c3353bda5baacf4988661e93f53120a6976d75f9af569254933ba6be0b449d57e494de93260b5d765fb5ede7cc92799f97f334f46bc5fae97e5a6120d26a7346b92ef42d0a5ba43525babcafd3331376e4dd7882490840219eef1196d4c18c3a9306bd6cbd32d3235e0a59becb830437bae13f067eacbd6192f4e0ef3fd793235e0d5e49f305)))))))))
(br 167
(br 101
(br 128
(k 7 10 0x19852616ef35db93a34d294a9b4bdb8bfa50a674bf9bc12b0a58a2dd06759569d03e94a5b11113a67bbd4ca52986f824ba4ffa94a97bd655a94ddf6e3ce084ea63bc0d4b2453a93cf3f2fc93c10fc4f3ab149)
(k 9 17 0xae4cb19b65f1bd1e4ab32b1be664e28fc74c5b12db8ae9911cfcc112d5c59569d7f2752255a0b996e852fcd292f330e1cadd8a60a66ac5e6bb57e4833b75b931228e48d5b24ab22e948b990f992e75279655a74ab2dc9e2b584a99125323e6b894a403c7d043eaddb10047f852514c5e9d4f97094b74cd58a7245f12c716fc8d61e4592bc8563f2946b9125b26fc90eb19e20fdac3c3f14adc951e9ccd7f3264d21294c8932ea4b21583a63a932b79125a3966356fa1485cb06efbede5c212dd8252392ec21b3238962332b64ca74532498733fccc54edf912bccd882291f8269248e08eac9b7324530a55b056e9942eb922a52492e491e6098ff7c0d69db86629992ad3382184ce14333495e7261248e3b3082335314a5782258dc290a99cc87da670a227ef267244dcc9930a3c9fc886e3313067323f7525b585249a5d4c3f24e595693c10abdd6af39054a664112f794c29184b2b0a5827e49072ea1b8283bc54ab3214a45aec985470728521776445365ce891391d4a493325baac757e655a4c3cae35ca4ccd3821c924911504b22537a3f5b135bf))
(br 95
(br 133
(k 8 14 0x1a57ac91089ed2d4b4b107e4946bb729f54fcd741b263cba0c83614f59665ec2ad445c28faad425a55f1a72956a5d9d29592fe0a2c49469a53fa974436a59a956baa52ad4d7b1851d16a3cdaec903cc96fc4691490b541aa65d034d2bdb7245aa210f6929be0a5d22d8e1a7e538bd7dad24894c2e29fd5aa5f15bc2ee832795b9167925d7792666961c9a484b15a978e68f34a4cb18513afd6f75cbd07df79e4b7399135)
(k 9 17 0x25cabbe2429d449929d4149735bd163a648df95f565ebf7cb92eab5bc50fb9d58b3a3fb34924210950a3a05d9a50947cc6baee5cd44bd3828d566cb83aafa70d64ec4ab4bac7143f17da0f99284a3a5382ec842934a31494bca39629ef3147b41644fa83f35655d3acc628d6acc555cba9ef44b01c3a051f16e79d283a193ef9dfe24e87de85d9a52fc87cc3a5382ec9246983764938a215f890a35d91f7a4d89f525c7e9dfe27a449d998b5e4ed9d21e94c552d592e2fcbed24d294eab18d575f224894b9a55a0ebca797bd1aace532498abb3a25c9bafbd25d563ad7c8996852aebe94673157676799063f5bdfeaba41ef0b4f58420b7a3f9d6940d13c88bb3a3e0da5c1efc531416f43debde0591bd6525f32f8b376d6e2bedf54c34887cc0a9145d59b2bb62cb97662cbd3de86a7e2419f98a9219a98ea619f3cb1fd37ab3af2156eaa7970e5a7266aa166c6fd98fac535655b569e44752fc93ab3a3ef364926a24aab56c774c5177276662dbaac5d18f54b7c5af18a75ab1d65cbb4bd38ce8f2e91f6e49afbd0fbd54672497714c5d59d0bfc56ecb97ccd3c5931d676c724314e4fe6ab2c3cd6f7e58ade0e5c85658fdcaa633fb165c45acc7c1322d2d1c1d2987a7325fbcbd2f1671788f3324bc72dab3a1b979bf797890b5e03cf147c24e294d381fc56b0d43e5d9496c5d33bf2dcaf6b598460e4c45eb9168e33b5962bf20f3659dab0665a15ab664edfd28f26723926b63a9fc83930bc47767fa8292142975aa3f70c956f2d9fea3c87d4845d33bf77acd94baac435bd7839af939e629e1c212ed59976e5798b4f263e24c7c3933358fb5))
(br 89
(br 158
(k 8 14 0x157ae5ead4dd722d2276e5abcd24b8abc9825eb150b42af3325eb15e445a550f992c3e7b24f5af0950e7ef27f35f158895a5f78bbc9933275228e375cb8968efac2d0989691471bac34ce344ba5b5ed44b29cfde4b35597ad55ace8a657b11519275265f14eac5f896253ac5f9996fd464ab1f32c56b96f25f15592f3a27bacc8094e8b19d6a7e4891a478b07c8f4e49daea95ea72ae2f0448d3ad6dc4f6a95c97c33759991e64e49b1d96e333f16f2ea60c936669e2de451d8443978c627d73386ea5aef32c065c992f8ecb2cc3af79132abd75d99c548e9219924a63f95c9915e4c1427ae53aad9c932f8aac15fbcb519968aed3761f887576911c543f3993ce644d52157a7e4cab932bd537529)
(k 9 17 0x258b8c30e1f92c942929998d933b53f7ad51b8a12c64920cde832393f349ae796eecd88c6796188e258b30cc6337f1d5ce74d725a34d73cc5d58c63919d6f621cce8738a0c8a634d725d59b60cae8ff0e0c99dac988b37eae4c25928ae672e186ae1ce7220f84b0f17154a6662aa2d0ef219a1d1c33ab9921c4a43a4ed4bd4e96e5db52912cc5010042f9df620c804524a698a53e5c7de0e8c97a7212caa33620ccef0657443278f87ea3239010949e531a1a44412a1d2d223242808fe430fe2cd73ab19ccb1438952df7916b12ac94015d19d3ff28995d2c4aa91251d56b0e3a8e21a44c37f2d56316125a47f0e48ac65de69c8d4988e4925d593ab51d5228e2d465231a48aede69c9924e349945bc93ba60cda91a752352c7991abcb2f59165ac98c957fbc9d91c56b1ab6a8d244c68e085776b2610d777a03c66ce0c90887af6a19a1c394f278dd872eb821aef46b27eec8d58aa17199fc4949e5bda91ab5c50cca7232e59b1522473c8523303b59f044391ab1fa92522c59735ed6bcb76a8753e6ddab1d51c5b999769f2f331e4ea44966eaf894eb7913f7ce825af6cd8bc9227525d589e33109b2dea5e6fb1c25b79125c68aa63c890f762bac5d47946a5e9857215d84a5e7525956532497bab3ac53556f622a95eae4b91979b))
(br 83
(k 9 17 0x4795c109b926bd3166d0666a60ce14568f470ec8f2714cbdf36669e4daac15b724dd49b572dccd0c011098b1a4724c858d2154a0247aac3c561a2decc8d8f2dd1b7e2a5fabc144bdba9556af53929f95e2396e951a1eb09715bb7a6ab76d4837f52aef584b1a49a5dfd51baa55af58374a7f55ebbd5aa363cfc91166427de2a251fa87f221ace6b94a830f5debbd23cfdfab6a52c685b0d054841f37f6fbc9b53eac8db926570f3a798b1e059f97e562d8fc741e7a50d24c8d4ed99669d8324d3b7e1f39b15c10343e62a5f9ef07ccf78f87bc7da2bfd41f30e8a9221d3df7ae64e430b06bcc162d5a94535d88d439310cc63faf24ead4b66628a727065dadcb79357a95577e21926634f19efcc5790861c3b2790c969ca72deecb742e28393de0d10c943b05bd31e944f23a4479bb41e0cdb491e7929c076b29c333cfe5fea06deb03c02c230a154b1a7e4ed31aac67b720c678f3318fa663306de1cb579432748510e65d49d831ad3b928e0aa3c2160daa949b53c2a784dc9a74ccb753a953a9e598445d4cb4fea8d24d329b3724d364ea4d568d370dc5666a64da34bb4e9d95e9953978bb9b374f2d4d3a7267fa9277ac5ad396a12c1d5c69f9069b4c8eb4e4ca9d1b5641acc1903d5cea3ae99abe25f133615f687cf044db7455aa851e416f4af5382da7472acd547c9fef29eded4bf25d7fae83a52f54a2967787bd4ad6fac1f4294b7aef79268f4daee298a3d62e8289b5d261159d49)
(br 65
(k 7 12 0x26633bc922c15d14a4dce8b88e2f084ec573bcba0f9cebca48b54912b082afce1910aa88d2acf24a32649096aaa1fb342e4f0330ab725610fc36792e92e49c19096a17192ad066cbc86a4e284f30928fb48e0cc06649d53bc96856195511)
(br 71
(k 8 15 0x16c862193c54a7528687a56a1512c5b0d0a958b6278ab3e0866834882a57c8b054a1f3b54f2bd56b610a455c1d21e4417833aa3c787cc7a54a751569e48ad81e3347159902afbca50aad5a41dc28771e4ac20f695cec3d69648a18fbd3219470477de2bbcc88648d5eb49282a42ba178849b750fa8f98ce9d25428ce83a51e4676a864294ab5bce3aad4f27cc7ac8329ed49975dd4f234996e932f2ea46daa596a8d3a86e4f4c8aa991635896ac2b26cf21d30f7665d4254b19d1f068e5a469065b20dfbc17b58f178962b6af67392d51a0a96df890641b39cbef0e44e5d9689b539d91d74bb32ead2e5653790bc72471955)
(k 9 16 0x11cb583036fc1523d994e5d92916afbf58ea82a5b2bd563c9b94e867f82579562dd29273a6adad98df432bcfbd1e0c2d8691efc12a590c6b12a3d3b38b63f1068641a388eb7820a9e48f2252b5d071a21b343e43ad866d63cbf238eaf22cd0c566483488ab4da9c872bc79cb24bd6917de1db49081985256120c934d9933ab1c527434d8cb8c5b183d52ad366b8f9b56649bb107dff7906fde7ce745458cbc284bbf19d0f560b82baa4edfc1d28d7479af4a1923f34fdd8c8364a397bc338a4ea5cb393528f26b8ffdf6a92558fbe7497992c4ab20cd73a7cc599f8ce9f71519c79c1086f25f8088665d414e5c0123d3d8976afc10ce6614492cd4e55a5dfb90f1ec655a5d1e67b25fb91ec68e199e46b9e2cd065cc431a24c75956765590e987b4df47a4a17f7da817671ad243a99df788f32023383c8694b457da9aab57d262b35f588e83fd246956921f37907cdd66404b116976af9126da5f7922ab1f7da8a71a422369c91ab356c42d498074babb5195d04af22ee488e3f4ecc836b12d5748357def2c53a2a921f95c9d492457bd6af2fbc4ba487efbd924bcc90932a71955)))))))
(br 173
(br 95
(br 140
(k 8 17 0x274c7bd315a461a9f14aa61ea962ea469e49fa911c67625da2d877a6b964e9b269b11fbde9264b96c9d3d20da4c147bf14b129ef4d43310aa8a7b1457e255b0c19af30dd8ef8964b90836457e210df52a4335f310e2842aa58a29d4447946eef07cab97639ae58b39d20d3f5254d898f7baaa62a83e8d35234bd4b27479aed3f8a2eef53a4bd8eaa49864716eec69bf36443666c987679a5d9beb6bf23d48d3a95dacef6148d32cfe25e751a6ee744bddde99abbb1b7)
(br 128
(k 7 12 0x24d9245d58bd972d67c9d49ad77c934f8bb619ad8bf1532a57655aa6d4874fd895609a2a2d6a7e07484662aad4441b039aa993e8d2770cb18b5a95e58359d58ad5249312753662a64d1756618cc3ea0a0f3459d11517624eaac54efc9dab39fbc9224d0f77524eda9525492676ccb59f27897a63d7b1d50bdd87626cda9626b9f115bed937ef4d7b13657d6d64ccd8db7)
(br 158
(k 8 14 0x12e8d2457aa622f7d9cb5cb316dc22962237d41e7ae15a3bef2a4dfc52dd528a550d079b257a7efa927d9ac3334fcbd67278dbe289f53b3952a643a36dd1419849271aaafc48d559569f458cd9c330f926fc54c7e2c3276a4a9bd30ed491b1cb24cab6707dd6dcd4bd12c9b2e2ac386a319f501cb674cb8d491e4fd4b3fe22df5df898f926fc694f2259de93efdf6a64bf8d8ea92ed92469d6e3aadef4b7cd25ed49fa985)
(k 9 19 0x24d5258ade7d565b9176246d491a91ab2ec9e0d9fcb1ad16874893a49b5c6590c3da8f8364512df48562231eef06c26299f8629d49316143b672ed266bb0d8cd57780630d7499685935ee1d92d778c34b5e255a2c3c7e5c9118d772e10d59fc5536a52274f993fae5dade1c5364c885abdc37918a65a157c9fac88d5c52a6f4531ae5adf5cd542b2d6e49879de997633c4bd69b1f0e34be645b199669d530d16ce3389f2d25e5958622d13a48d66334e2cfcab39db8e70a8f4e316a4d961d8872a731674c525f0ec4abbd3264448cb97ac3a73fa7d4c7997a58af4d48a4baa93a3258f3c5fbd9ac3c50cd54693c9a93e8d45531526a4ba7f14aa92fc43e6695a8bc5523394e7f8a452abf121d3e4ba7d4c4b87715a6a92ab38b67e423aaa6f988ab53f52f5f792eb1d93c96ad27efa93518d3e3f1e52d272c4baf10f32ed6a2db351aa632e34fc6b261f32f56242be65e9a93a9356589fd674bd93c3df2ac7514cb8ff1a31479b5cea66e4c9a1c7f19d336c67edc47124d2629fea56262ac6f56b2e54c398a6b3f9ce349764863feca9bea1e726699faad67f548766ad48d49de986cd5ebf116f7bb25ec892687a985b3))))
(br 83
(br 140
(k 8 12 0x3044db70cecccd4c88b5254de953bd4c121cc76633579a5edc7997952c53177a8c5b716f835642d9956d3bd1e64223dbec7b31278b4e1ad482a53a74d6ae44914c8b7972df1da77aea1f8acf34bf25f9aef894e930d5153493229ce09228524d225fb4e0e28e62297cdeb136798248535a99f3553e0254c927ef349adf8339d13da77b2e7ef3067c34c2c997b6eb635674fdf82a979bb)
(br 158
(k 8 13 0xc1ab2ad4f32339d61c11b59766b739f1a47287910b6ea3f54d2ddfe5c910156b828527d241532516642651534a77f304e4119ce7d22d6be6f584e490bcce7224e64938524a289e6b2d1f24487c1305aaa648959936e2ae2d249748c2b082bc14c9829915cc27d41449b7cfc9f535be28b79d27463322a4c8c74eb7d5135d4a726c284866459b7264593b260a4ba4c4f5c8b135ac0a95ab8e67c93168563769bb27d16ce2ae747f995eba90a0e45674a755e0af553226a608b422da704938a1527d4faa1f94ed24985274c14fc9a15960f3bd3508d0a0cc993ec9cb458d)
(k 9 17 0x5492633d5a7ca94f8cf563a478821ab1d2a53e5e2de74bb5acf91b578a2471cd7d31ac3b967efbb35592269fbe4cd753a99f35c533acf9772e1f73accdb9965dcb96ebba9072be4bbfea2b8e6798a66b3f6a4f33049e87304f58f11d48a1faf50fc454f438f10b054c55a9998a756b2d61c7443499d49311534869e3aa4ccd4eae3c75348c22e5f13a9861cf254b541e7820799adb875489a9f93a936724614926da5cb74f999839a219d4c30e2bbcaed07ca94ced96b9a54a7e1c7f797de7cc7f4f926994fa346916bf10af6c5c4507a7c454fcef1d53e2f9a3095c6146c989b1e9f275fccc9d79530d62ad5136142db5325d45f275214eac242c6bf7274a9bd649ff527592a99e61c8f984f98634f8b8c216bf999562d46e69e54c7446fef305fa93aab4f9269f3d67f51d6b2d57621c8952bb488b93ed7b64fb25539a2665d925bd5c390e9f791e24f982bdfea4b8673f3cc931e55c876325edc7c914eaa5845749a7e34becc0b3f503c51464a95a9f32d5a4c991214920c814725a968e91602916ac9fb5116342dac05244d50a11ef475c9db075ac24c122c7475c911435690f396da886068596a3b570e60976c1352dd0f8a752dd3f6af20d8c6d219215faa1c34daa348dab9e26592e60908f32775c5e672d67d927cc3de35914fa7)))
(br 101
(br 71
(k 7 11 0xa9589af4e1a6f469b11a67479879351b83667be2f4c497332c4d2a92b2c57a25cf691491bda935cb364f23c95922a93c9a92655cda2c8704ab14d377a0e6af043da1e4f68af7c453bd352a9068b531e2fea4914b80a8f4e5f8eb7ac750ac88c6531d4f3360a4dfefb3182ff20a199277f225fb5ff798ebfcdab991334e08666cc33a985)
(br 59
(k 8 13 0x4890afc48bd70e497661c9a4d454808a62a258f8fa4961cded07cc54d6fcdb5fac49f4e5ed4296f666caa4d66ca90bc7cb92e6339923165eac66c2b21d8c4b8bbf0c62a311cd98996321a2e3d1c9f5987e4ea9107ecd48ad362306f88120a04aa81a8b5248816760cb754952912a952b79e6479b266fc4b1898273662cce63d6c1f5052a836ea5f13aa653a67d49825f169b13579)
(br 179
(k 7 13 0x29cb78306a665b3c992798f0c69c10d492691b18353084cd5b265e49f43ac56f063cd397952298d27d497152aa16ccb354c790a79a71d2a4490e89e85973cd396eb1830b304c15baa77983cd7b3c5864fa6553fbcb316e7d6744b53e0aa43eb7afd49f0e4d49fc522b490b9a5394d16aa0d42a023191bf)
(k 9 17 0xc5c147a650a609faa66fc982993f7a46fcde90bd4e588e91e97418f11569260b499b33373c4b7314eb820a9d48b3260c2df80d2122d48157d63e73918952c1648086a691f58f9d322a0a37c550b923f575091320a64aa9a4840aa4a6415912172409750e40942a64140104ba9339264b06fc8ed02439150049915bf2c4c5fde69bf37a4c137f245b55b26667889121085fa842ab52fa44fbc8ccab6b588123930532b1bd37e499428ab9d27f057ab1353f7a47140f39f5bac4b7abd70e5328524b5df9829f2dd4f324cadf24dbb19e22f5fa95621992dce49169930f9914a7551568a025ea497c4d26faa84d4fe57ee0a872c90126405c9249a4841cd38d33658c18486a49116650a588c1694ccd8eabe23a24a64c14ce48f19e24c98299c958982c94cac4769fbc159b014bef4df9124bd21352fa45ebc93d9a55a9dac35b1072d67958932494e89209c958de9bf22c524b353cc866b16923d33933c47e65996e64c1c9275a64c2a9ed1f68e5140dbda9fcbfe49d5e8a958848c497212cd62a95ea4e5829b2c86a4ab54bfadec78699d19eab2124d497e49b1df2a4ab54df82a21b32cef6642154c2ff3))))
(br 161
(k 9 16 0x6a864531f89f848a706ccef5952d5bf2422b8841dff31912c8d5a8f5233341b2f1de593efde2d7f98cb34fdb27ef851f6bf297eb1bc63cac4f4883373d68569493348f42b48a76921613049de558f8d30634ad9e4f68fc5837c44ee4966d3aa64b64f2ea627ef668fdf047e25db4a4952b58f245fcc7a4c13d6b53ab39c9b222d48ffc84ea1fbd4b64d929909d5f193ab12390abdbda32cf6916d458e5bcff31e5525f8e7f9952bd21551e57a558497a9d3c8e7f29d4ab5aff3fde419f58e4621ed1537b4f3fcc648d3c8677ac793da42219e4664709690c4423713763be8b3080261184f258c6bfd2a41bfe5f48d27918fe50f683cf6447693c8a9df3932ca6123cb64c7f988d4ba0c8e1204963969f2118bf191350857c44b351e554a9450fccf69537c48abd4922c851f98842c245085541f2fe5d0679492d4bd60231048aa6921608c231850f6af89828a92f8c691e4856931229547e64fb488aaa93f95fb96ec11a4850a10a4982258fcd4c2551a5144e9e4f691525f48f20d5a4f262612a554c1453253a93f97fc836b53c8c453090d2630a349e48a552a58484855f11f55e91527f99521591c248516d86d23e75e8f6bed14c6b3d2bda125ebc988a9216117c48554c1154fa9537a53df14926d3e299a4933aa9457e20a54962a942b64649d216a5b322fde244c358bca98f29620e6d0c9b5fa3b4952348290a4db49ab08ea0e8486e791a90aa9627e2538487b485051ab48fc51ef2d9310a791c117a8ea3a418f12466e3c218e8aa3c45e4bdfb39c9520c956fc87e2a635fce316c94e5aa99366a8f694511)
(br 89
(br 158
(k 9 17 0x99177b097abcab12d4e4b14cb0de90dc63227ef30ba9263e6be25a9a764496107dcf597bb265d8819b5390646ec37a479008c473224c81382b15ebabe327437258a60e752bb5c0d2bb584932793127457d915d8524b54c9cfe537c7eb82b52c56a60ba9872cb169264d23918de9830a4c96275cb348d299bd2a6149906584be2b1bd24e8e644c158babf77c614f7c5627509163966942a4932693c98932bb39fcbfe44baef14c1a664ec18068e19a0cd37b4b3588a93e58bf34caa5b36a4ed1d4fcd2f23f3e59a5b233de88b0a25a0c6315192f42d9dfd2925ab54bd49cc8d99958ef9c8c3cb6aaf4a765b7ea461e5d8952ab9909355966ada89e3976263fccdd6634393c05548093a308e6d45455154eb3bc9b8718d3c7ca958aec692ecbe4c9d498381a7213b0976c17583197526906766348715a2ce6265d58c2b4b472ecce5dac453a7071629fcb6c9aad25e4cbabcbef2ecbbbca5bec8e4c21f76ab2cbb936cce9965ba476664d9a90f785a5534e464c3f26f391d9b129d625b9ef14e72c629da5fbdfc9f9cc2b137bd7e25a83d582624cb55564cda8c379b118d57539660a64911cd88fced64c1954b54b13f1246a54cb519ccde932bd32c7d73267192a499d7339f3182964eb3aecb45ea599eaf23b219ea4936cd895293b5692f4d9c1366d48da98511)
(k 9 18 0x45a1c8d932a67c672188a7cc91468f119c423b56498d687ab13d0e6da1c7885a5aac7f9932ea911d472a4a9db0a787622c4053e5c6cce99665c8d885e4fbd8d0430e9725d4c916b37d83164fdd8a64bd8e1bcd395225a44aadd634cefb122d530e075167e492a92c5c0baef1fbc2fb64ca7e1cd62a265530e6b1fb525c370fb5a1eac9121cbb444634f93f624fa461df784b4fff33aa4474914f9530eb11e28e24ec4d61c9a45e34393488f327e51147221fe62b91444f984554cb84211b52f0c22b973fa7d4ccc43258c62125bef12c1c29d8b493e332327d6e4ee1ec932213179b32dcfe79635e387f764fa34d934d5e08d97932e5cab48a3cc83e0aa5c931f4f2ac1e63e478719dacfe649889987ecb79b51acb7330e491349eb3e62353df782a471e255a354ef63cb7306c4997548982b39f30462965496e47b11d4960e0fced0875224af4a46c5a44b5f907c7cd22fbcbb3bd9274c5e49d5e997631a5e97639c6fd8aef2c5de9c99996ebb0cd6ea736467777a14c1ec4bda997264b119c8932ea23a59633f5736359e46b43d59fbc629365dd89bbb5b8d97ee6f88d5e08db6b8c3667ef6fddade4cb726eeda43efc15baecfcdf22956c39665adf66a4d57ef14d833e27a1eac7e619349a7b3265b9fb8fdff7b665cd936dfbdab27536a0d36a5ddbcb83c4a7562583c4e4bb1788b64c3525db556f377a5b97639935e9ae9725edc646ba7d4cc32f25c74cf4bcdb499e9791b183))
(k 9 16 0xb51990ab5430f790cae6e5a9d9821e4133ac9026a4539a5f89f7e08fbcf20498664f98280730805f69a4bf092c5f7823322a2ac3fa74fe097e5f9e6ce64a71f94d8362ea3c8a719045e7fab0454df886a9b33f7c7cc83db52436a5a2acfe732c11a6a47ef9d2f8cc97c6a4f9828233f19d58956612fd373a4ecc937627d46b3e62a2fd66bb9d6082b32a91664741b4d8ea94ea98529cd6014549f2d470fb5f497ffcff78833db536a9242a9cbe2759f55a6c3f199f9c5a02793a8922a29da75674216fe9c854b9b26679b31fbd5cc85fe0ba983aa64c293a8b4c8ac888e47a1464feac1d90fe258cc8efcfca63b347cc97b48ffde16a3a493e9979b514cd2911a796c1b5305d44db4ead89892255a75625f87d6ce6454a76098f323efa91a6c75411efe64990dcc21b985f1bf72fd06fbc5b11c17519d3c47ef670645aa91fbfef99b3304cf064b884cf4e4c8d6fdcfbc43118fb5393542bdfa4992b37e229c24b353e48bf9f79c123d7e192754e9279b514f822aefcbe34eb3c9910448f6f92611c12cdf8df10247da425a10ead49169714c7e6e1e54c93366ab045749bf11c3e24cf116aa7aec3a7b155))))))
(br 101
(br 161
(br 163
(k 7 11 0x9d4f9636e37e454c91589f8831e14f22a64fdb8c2a73f05322418f0d0fca61faa83ad225cf6a0df337c12c78527e53a994f6f225394c418fbd37d6f62426f85253cbde8ab3a4bd8a4966bf1677c4879e6df917ef85)
(br 123
(k 6 10 0x67d3abc97b70ac663f26d4c3da933a298fca70f14d6f7e1f92de91e4da993797526f9526fa98fd6f7cccb5b9a916936212d6225b483b4ce6cab07c7956b18bc1)
(k 9 15 0x24a38fc65cab2396c75978f23c8e0fd590ab6d61a54c9224c29236f7e37cac1e31e6f9f8660958a98136e4983124c125892b70bab185be29d599916452deac3fd31256f7e8e14c83523f1091cad88fa91c842932e0bc6a4d21fb49fe61fb275fc8d255b17e232ea764089d7047e323fbefcded042fc40688704a58f5b9c8b1830865c8e92609830608a3b48427e710bf127d3a29bf1090238220af63c0d0ddb9c982bf26e0c8ed241a5cc2937b4df5eaf98a61a35248223934927f793efde5b924493ee24ecd283cef4531096fb269917e212695f98fc6c5f59f52c5b210b0c7e8f11704e447a0d4842d25591d2e921a8530920d48a98f25d7f6e7210895a4d72c60c8e58cba4fe513b6e8f037041f015f395682609cd4936472c65d24699097bce482d27a4a501b6e52c79c853a5d923ca639a93492e58c1a4bebfe210914a53f08f3f7e4bf4b91cfa962a5091f299e3f910fcd28fc54a0a6f8fa7352233df882ffb1f89827cefc91e3e7fc6a483559065da54cdc79be7e085154ec3b7392a48ebf4b93e459fd5a4952a520f4c5319df9527f9c1ab23b480866b74797acc27e4797aa63f7ca3f154df3106618f24482a65f94edc093f0d2aca9bd14caba9a52a412ea54a29097acbf5bc889fbf55fef349a97e971ef1aa496e53cb952b75b2bc75a9d32bc04cfbf127ea6fe14391087e5b848e4f7879cab6934e44d4fde6932c3df9afde699f48df127dfbcd26e7479ef2a5564fdf9ade90857a49f7e25fe6812213cf4a5496ca9ab14cfca6a3fbf45c129)))
(br 191
(k 8 12 0x47c2a74294efef2ad6665d49770a2af2c55ccdf89245b39dd927d961f542dd8fc6fc1fa287eea65bcd4e697ecb32e140f9af9d9c287ccab7c6643f14cdf933973b925f8d3664e8aa92fc41f54f364d787cea49e6c36bd582a299f525da652c9b38f0fc5933a7f11d4a6a45549d98d24964d5e59664da3936b35b157247ea0293c454f987cc526a24aadfccde8363537c2a7e5f165a6c6964d997b7ea62fd5524c985b1)
(br 179
(k 9 15 0x22d8633e147fa62f69327d4d9fe229bd970ab2e12a3e4916f25e89325decb97a2aa3e49e4b12db4cbd790f9a1724d3416bcb27d166caa41997996a641bd2f7365c4b1999b2fa62abf793f6ed35b2dc874bdeb35e4c10fad8a649fcd25d337a18e443e7330b936607f5247d315f7acd79264bba927f04b360d2af56ca5549537b2e129159a852bef7263c31d496782b116782a9cd03d6265accbb58b04f49f523d6660accf4ff12dc0b0f1ff654b07f88088702562ffdf79be4a61878a81e36e24ddacd82534a5db0458a9ebacc149f94aa7973a29aa4df6594e7455079a99627f2657a4c55a98fbd830573ecf1ad3f6e2a916a4471a8948a55b133cb1679f50fd1764349f5265572432cf986b2641c5e088b55b10d5b3337c4995489499579327e8a55cd32c7ea3d27d41ea99fe26191404534c8a7622a6fabd966fb2ff793291cd13ce7f04a694a51f5bf79f5335fbef699a61d2aa4044fd287f525291704a4475986691af58e4c299e9325c7f49978f336d162da2dfb9be8b3ea45949e75c9d1fc1805fe24c9f5275e52c55c9bdbf)
(br 197
(k 9 15 0x65afc5fdbff126d5e2d9e72cb7148631117c94bf33f8bf5bf9904366394c9a4bb02bc87d5f993279fe32207896ebf7512948eaf3523aaf8a146fdb96683cf26553961489eaf6fcc9243eb0b7f4a1377f325fa47f897e49291d5e737f790a3f26d666647a7d965bd9d58399e6cb078b2daf1e4f3b35b0fccfa9554a37d3e74111f514df18302255cd428451fd9c924fa9e90927a7f88aa85228089f3e63ef4ca7f34d7a51535c223527c130a4c9074a2a0999b228a537e2fc544faadf179c11a4fadfc4f25f97f1a904279084ea2bfac5f9f51d5e5f799a1511990d4bf85c11fc4f382b253ea4c8abd74fa0cf98a87d5167764850a9967d4f25f93b962292f4a9db7fe2248413eb0bb220c2b4a85c10fa87d4f3977c6c4a90741f29990fa9331e0fae0d9829992bc7ccab837f9a3a91ecb91588ab820a5d4b35599be220f7d4e3ee1f5559dc9)
(k 9 18 0xa4720a4845b949abf52cc9bb71f79e4916924e5a3ff897e8f20f2cdf53ded1229bcb47ff12fc91cb293cd4847cf3f8e592e5e6d8f31ac7eb7fae0d6fcf297322dd57226f94cb35fdb924be6f3523c9531e5baa4c3ab9b17c5f99fabf8dfcce690a011d4a499fe24caf8bc9fa418aa4d2526a49bd1962f3bf992fd2697f788b4fd3a3c9fb316eb36b669369e6bacccf4cb35296627332cd539a30c7695ebc59a9f062f8cd8497ee1124d3e52d60f114e693e3ad39063c4a7cb4fab16ed31e669cf92d06cb27daf1e4cd9ad8a9355984eded3ea017f122c551cd7832656c992f698856726ba48ea3ab58d4a5477defdcab23b5d8ea91247367fac991d6f6804a5151115c5e49eb9325b13c894ebe25b216a4cd1faf39f2756706537e559671e9f27c7d7348fbd32d3e55cd93f7f7c5e704210844a10a75f58bf9960a76f69f50859a09484934a4cceff12653a2a53b05e457d2a653a57b053a7a4a94eded29582994e8a96e9dfe259a75e5f798e3f5b72fea46f9a926748552e0bf719a55b053a7a4fa9837b4ab153c8882df2cfa987fc695521fcea0ec97c4cb47c291e2990952cdbe6279b6eccafbf85910a4fbc53538831e4265a3d26f4830dc536665a9e44be2299f0842a318fc1084922cc87f5849bf2f8d3a3dfb8628f216cdf790a6b9aefcbd61fb32999c9)))))
(br 95
(br 161
(br 134
(k 8 14 0x64b6464df1299934f523f76c87cf24d36caeda8fc5932269c2992b52ac7ef243aac8a6915f267e43a7ce56c55ced0e56cd2311f998668e55af4931c9f952bd2152fae27e696f223ac6fda9273c4a9d727e45ff956bd691150adf06cbb6b0f7ad7c92eab2ad0a3cc7916cf23cc4c23a5e94aba96734cf254d5a5f5c9755a95d42199ade44ab4392e932dc675f7a5bc8e4861d78372655b24f9afc90e75d92124cd3315d365530a0da4da8f837ea4cc8b61a3e9886bdab2ad872e198e47e67b479be235c65746b45b53530cabbf257b35a50abd2d55e66a97f89a6fc45bc9a9d4a263cc5e635e396ba73e66ad5fbc9332da7f8eb95edfc98d)
(br 152
(k 9 16 0x6690e2e49af50c97b16391ab12f48a52ba1fc5cbdb16390d4c213258d3e4ba58fd244fad8a4791993e42fc49d3c8688e6a46b34b5295d174422bd9b1a477e29249a7d4ec7531e61f8ad8cc934b3f8e18d9935e866d2ba2364c0d5b18da54c695a98c2b53a5a49263da69299fef90e01a984a7e4ba2c5243959269734a997ac967e422353ebbcc96cd3863a64ebf15eae9fbc7d7b210bc93ed24bd49a8c98d3c87e5249998e6b61a4f92e9f2125cf296469fa4e58fc54a589249e652792bf26f4934b8fc3f5bd916c66637cc7e2fee5887c6658af51cb67d4bb2a4672e4f92d6c9f47fe2279ce94896877925f24693c892c77e234ff11f8fef64c6ea85df2e331a46e8e5ed5b0fc663f17d77e41fff312c66fc63427c79ecda87e6fbf9249a48707bf15494c294e9325d0efec1e2b124df8bf790bb23cc3f19e61eddf5394e44537516d1b3e4f3c9b7)
(br 116
(k 8 14 0x1e51a06b548b55ced27d3a3cc1acfa193f8e2f486c59c6980c798578eb1276879b1c8bb1df27d4faa7e5aa74a7439f96aa71ea5aa7ebca919c993e7cc6a8ce756bb255b24c93a83cc14a6f5745a8f8cc8e108cd9cb546916f26a53af4739da5aa9c79832abc7589f90ea722ec4af2c2113f56524ebc8c68e923985b9d874d88e5aadcf8b6c99331e36dc332d8fdefc97e5b2904f4f1a1a65326a9b585)
(k 9 16 0x1d47babe4c2ec9c38ce874f916935b8fd59566f99daa6a9f9ef73d65e94cce559fd88a70a0840726428d8a60761a59975655878f9566fd88c78e0db0d6b0a172e36ff987e3cc49ff1d724ebc97c3488dfaf12dfc4b1dcba7d778a68b092bc4ab0f3211bc98f8a6630fe2cd39f0b8d22c67249eb24e768563cc8631cb87eb707d52ba8527c3e936a4e8cbb5210693c526ac493f90a7229f7e26bbf334f2634a48b3390eb734d6e7ecf58ce8b9da43893163cc4ba9e391667437927c4904cfd0b161f8ad2c25e5adeace68e318ccab8d0563e090ad571a61a4d2e7591631c68ce961625c44119322d26fe55a4c1ceaa643aacab31849169e2ab8d21d26963c49316d16ce49db80e935d0bd250bfac1e235126fc4931e6a624c79926fc524b5549f8ae916ab16f1d9cbb468a6af911a69563aa0ce4c4a6cbac28e8abb71741ad55b8b90e931f99a67c79ac4696caa616fa8df5d327546306976dc7349ced0cd2f0a30df88930ad55bd89ddf8851f0848b2e2ed2ea66625a7d1c10a9ad8079714cccbd48a396cfa8a9659a8670a1a4ccb6a649bf254ac4856a926fc95e9311da4b67d4f48a60fcb92e49a9998a6b63aa7d1c23de84235d916d27523916d56476925d27f289255b49e9fe20994c25855b8b7bd629dea14247e6325b9c8fec2117bed7f1690bc420f8bc79a7d26348d244be3aa6a6a842d25b09d2262a6348c6dc4b5da4bc8ea348d25621b727cea4996c854c9d5eae88d7f26923576fcc930bccc8d277e223d4c2842ab49299b))))
(br 185
(k 9 14 0x5aaf4bd21a38bd5d2ad9cb5492d6ddacb75a9537a6a2be449324edc93abbd27ed46b339d694975ab0c5b6ae3ceeb9526330e758ba8e5a9a93e8652ba8c69d65f3359329431cea79bf2249a2f4cc35baad52a5bd6bcb15f9235f1cd5b737f2c2522e4d48d364af910c733cc83350e53fae3596e8655c9e5da992af548be356ea55836b5a96b0fab256b277a65af45bec9f51fc9e63c6d49e6c3fe34b1e5b8fe32faa2ac938eb76ad29869f4b9e6a4a95597b47d4cb63ff135ca65cd70f379bd2f4d93f35b927539636d5679d927d0a25884799269f437e610d4e99b69fc7b52bd7c447a92f8b641f4bae8938f212dd26d49347b1c8f3f197bdc9a713fb27908b7ccd3be222e6e4863c33f7ef9f894e3ccd30fdb9a61b9f534ff893cca4331cbceace8fc4c9be248a3cf39a1f512d8c93fde3f34e1f544785a920d269710efed3cb1fcc331ec92ea7c912593fbc799b30a49956fe4f952d3ab4398d0cc3398fb51befdcfd47ee10b54a7f994e9d249a7f8832493492ef3fbc4bc98a6296a9bfaf3afc45bc988f4e53b59d726f4419067d4df795aec8facdf795eb55f891f5234df8b57f79fbdaafea5e96e799be961ef1ffe34b6665aac7516cdedcb327c7d4f3b21c8a5f896ffc754b76996f9a35e4c889f7e2cd42d49fc48b372f7a990e52751533a8b6b0fc54c7e252c993096fc44bfe2a964d3de83cd6e338799f925ca643b3987960f3b73506417d3bf3349b6b7d95d24d6e9249c2da8feca929bf14292439d5a5bf)
(br 179
(br 89
(k 7 10 0x333ea6383f7e1cc197e2f79bfe3aa598677f0a48a149b498d24cb1cb07d6c4c32520f6754b3be258c2d49b22fff897ecb8db129cbf29ff12fd6e5f1cb8d0e5e75674631778ceccbda1f9b1368bbda4ea4df5c183e3322c6efac4719ff1bf14e4a04ce8bd35222359c87249b18dbd)
(k 9 15 0x2ecfefaa6cce81a0970cc3378d094a42579a9668fac5a2e91636c43ea4ea284baa55c9244c33914c376211e9d627bcb164963aa049aa633acd5529ccb2b1277ace49aa4bb498d27d4a7d5bd8f14e3cca7dce5fd89f9287d239b120ea42e9524362c98d0fd539a8a4d8fb48e4d888964b7a69afc1ad90cc443f25a918f1a12c96ccd504896fec616f68254eaf4fdebd3ea4eff17d65eb34a966d294b24109ef19d964a53aabc8a5d9356a441928d9a50424b7afddf594a9d2f5521cd2cf37f504948a9d52ed7e58e1d29b39bfc4d9084f79164a1bb0f54aaf27e412b66a43fb111e791491e9b3ea61ea92de8459f99c94ab3a54e68b6474888ebfb154c2ded3f7b34bda659484af3527ef2df66745ed45b135726fade732ca7b712914a71976e32cfafef9d17f1a01f1d7e49a2894a6f897f0b52229670ab72cdfcd622d4853239a2a97ea79d18e8fbe323926b9faa34fd3523492421d95f1bca29977f38fac524ec6bed1f69f59e444479a6347dafac6779148d73f1faa6e3cce07db9f5250fb44afac7db1a49e49e5547ee3ed35c691a530b7a0da6cbf22eccd39b9d22ccd9f4d9871ed669852b7bda72cd7e6ce6bfd282893af27eccd5c90bb25d566c8926d52f8aa87e4a068bb5f9f55f31f77da3ed5edd90889616a43ea6b966cb2eefcfa9677ce14b35f97c44b93ab624da9c589f99c943fd52a592ab3a4b91a8fc329d7661b5e58694719de429cfb0d6cd566c6d98a629079be1189a42985bfa51d))
(k 9 16 0x174b38d0fadf117b4faa3614d35f85375117f894eb37914f964ddf8fde0b8e7d4dfbeb3bb2598a4498d235367e46cb0d8f4eaf5d8d279b3bda2fca4921ef691d2ed666baa35ebc7f498e6cc6ab5e4cd77e47a4c8f2532c5d29452ad4996bb216cc7e77f239a1f51a89f35066741f524e5c6ff110a49bda128e90a1d8d127f8e6893090d4e4cd23a49a6934e99736d2249f5d5b11d48553df31d7f78c3752fd0bfbefc91e852169ca634e68a7aa7d469e584a7d44ee197eb35311e9f54cb53ba8bf351272ccbbe6539a4bda7aca735d5fcbfc48514faf1e30ea72c12b4927563485348217eaea0e7550a753d67e742894fdeea0a537a65a3cbd14e427d4949d176fc8d2f75c8f4eb3552c4b11e64ee5884b11ebbe68a5ea9dd453ded1ad763a5394c475ed3d64bdf52cd4e3b622be9cafb38dd5c911bbe57ea8ab5f255abe799a6c38d3f7abcd63c9f33b7daa6cabc6b21d58873f1fae1feaca94691bfec634f5eb4e0caf55a4d526a8d74c9ebd6bcb0b432214c6fd85d10feb1fc8d3fcf95de10de9529fd324c7f71e3f39bda6cb250a46a48fed3d5bea23c7f7dfb247bc9fd8fe932132d250a0a1094cba3fdc9ef892a9cb24d93aa851d2a57a61ec9861feffef187b3aa6b66558bc4cb69ec9a7aa69b54f59aad31d34cd61ccb54b4cd3d99e232d7b7c4ab4fec83cdbe2f16fa4e4993abae3558cc99332578d7d39963f334fde7b4fc89e6d93ca9832793fd53f797b5f9aa4d5d95d14e97df6a87991b969254a4e14fde4fbf36c924cba927de4bd3935bfb5))))
(br 161
(br 83
(br 89
(k 8 16 0x2d55669a45ac75559573f663aaa4451904c189e6f369489568b8f2ac913a9a73f667cd7693e932ac3f832ed20d667cc14a94e8c93a8f24d3f065da7ecff791a83911e25ed428c61249a7ef591aaf498fc6f4fe70a5eb7583dcf78dcc6793e646a1449933fa0a7f35eaa464b755a7cdf5ac9fef06eb75729dbe7e45a2c893ed37e4f89cc1bd65ea7cab4f9fd0527d962481ef44902c98924531fde19a7c64b72a64d0a1c92636bdbd60d98c89064fa1915a66cbf4183f0142ef32f50bae5fb99261982614627f4214f9269f0cef414bd4f8ae1279cf9845fe207ff320d269fa91927d9655ad64cb355defef13c93751097e13224197f3eab6953)
(br 67
(k 7 12 0x10c8e10abedd0a1b84666a64f82cc12ed5efc485c954df8a643a73f24c05499b8631b82a380a7eba2e9fcde556470a6665ba191e6c53239167f7e2dd0c8e12aacfe0da42b4289f6b2146e8bbf18e9cfcbf5ba9c9fab52a9988af4193a91bf5397eaf53ef87ac7bf04fc57deb1597ea73fb739)
(br 133
(k 8 13 0x26f34a7bd6298fda45fb4ea8721a08f35249f6b9376e66d7c29be7922985221f975a48f1a48a425fa4e6ff31743f910fc9b2113c94331f8285e9f856922c9749a7ebc9fb32bc7f6f9a34af5d2bf12bcc22f79eb27cf78bf3debda8abd491364daf3fce4db4ae97e5f9caf610d2bcf2a5d5fde7e75eb2f6b481afce0fd86941db53ce23ce43f10b49ef1fc87f7ac3f6115c7ed20a5b8d33f0a17a6cfdfae1fc8a2e080a853f7b093eb310b49fbd245d45c9)
(br 111
(k 7 13 0xfce3921c84377e0924f49f55e92dc9248c2de842ea29a3c3fd5002a64247887043f10c2924f790a75215a4431b90982723a699d47bc63ff10bd7f82a93ce0f3e09822bcf3adaae94abbdfde5faf5af50b224e8c8684f9fdf87e49cd0043d6fac9ffce2710b58369e0a479aa8f3f5b89f3f8525)
(br 45
(k 8 14 0x334bb3ee2fd14835fb4c897f7a4f9a6142b1f88364493850f9a9ef7f988366d296b0afcc3f19c672145034e41b5faad26a45291f4c53a4c727f7e458e4d2f21f94e0c3e76a2f8dd94ece69cf8730757822a69c3a5a9f30f121d7aaff2453a6d1c5721988764726cbcd0da45d06f0453214535582278aedce43e6850c8fc7345735d2a4cf30ce8a2fd157a22d2be50f5af48f27c66a574a5029529b45211920a1a1f51eb26d14cda50fac147bef52449124727ac27cfd7492690511e72493df822993ec94929da616fd8a64726d0c5faa5749bd514c84bf55e0a28ae622ef14c848fc908d9c1b83490851e2ed67391f)
(k 9 16 0x20d3c9b3b1b8468e2fd063257fef27d1e0a47e69f952c13245ed21a95aa94abc13e61f9a6c9d52d54a425fe0df930433f9d14933f7c796acd671f8db87bc8b827257a94573723d828a1fd398285b50cc362753312f5366492679d7bfbc3e6855e8291e11d4a173457190fe9524874f887360dc18a5538f20d36855b1f8b5582fac9b276924cea9f214b63c44921d38864983304ba8515d24bd4672e8f13d6276ae99d0a35a489e85249eb15d0a495db7e1a51cae4324d24749309cb73a43d3a94499f2f0d36e1096f050a41a15266c975586269b31a60c5b9b53114d209d149f1ba38369eba238d3825603d141b471ad3c9343671368e4f21c28ea19d9a0c1b93cda98ae5e8f7917f78ae1b051ac363255e682f4a9338c370bd0a9e09c159afde8e00aa53353218ce8e622ba6c9b4329d3e8ed2279c8c1672d552ba13dfeacd4c3de428a1ef0841421a524f3527f2cf324c8f53a387647370171e6711d5f6e72498a71e830bd0736d22e91cc45bea9fbc8f5fdaaa574a95290922bf2fd9f05149315cbdfde41d29e9174ae7ac2105326149de4f45491f))))))
(br 71
(k 9 15 0x18a9a148b67365748b3658356228e65c8547a714c6cdf8f8ce8e4b9988ab7662a4cc91472a56ca9978f16d7e2e92c74452e85926a558a9c1976418f11f31748753b3df93a2a868aa36479b8e883672e8c31e162760c835b05e5d4cbd610aa84a5b61294c4a50de3ce4831886ac2d27a4fa89639228aa19ab1848a664ea4c219b47ad8ba6122a395255048e65c556f88e5da724439550d07b4c54cd926ce49123c16a4be6d28a0963d84fa94e48c78a68f14ea447d4828fb5a514692289584911c8648569311f88e556fcded29c9b33e08b6438f06ea62bc79368fc1552c4321d10c23b1255d2453a076c98645c899eab5e2a66c6ab6ec645a4d4bb57af44da9d28863525c6aa73a66d898bc8aaa50668a7d441a3d16fc86a5298bc85b45a93f788b52322acc24a5fa3c03534513afc485b13169116609eb2ed13cbd9c6a54a463ce4043b0ec864a129090a8f14c85840502644322992c4baf246cc4bab69352fc97fb219452bcab670d704cd8f398d2741e639931e45d191be85d954ac5a4a955a72a4727ef0f342ec8f383664e92621cb2a77d8306188d455609c88a35a98fb5)
(br 89
(br 179
(k 7 13 0xd29112d228e04984cc4facc859b3327d228fa630923a654a74fdf3e04e9df92a49f589f53d258aa53ffc49f49952a6facbb24aa4060c09248a6bdafac83249067cdfbd227d48302554bd0548ff12443eb52491c80cb9fc4affde538844b9b08e133ed21f90a4e1b869362169918d235fbcd55b804632200ce84239a979)
(k 9 15 0x92228082405469228e012d51af2469e401913d63c41910803220cba8e97a409373650b161cedd84d934a2df80a19826f692602189a5e41937da6366c03ed4f2323aa44f2020c98832b1212c51a12a6549242108404f38123f3493c8f27f4144f94c24f2229cfef0ce7231912a49239552fc622366c84ab37e0d7e12d204af99fbc0155390fcc15243e6fde5a98bc85fff12c522f2123f8c191cf26226ff89084272d3fe7f297e57a7f13fa1fd050a6122e9f5824145e8cde93afef2f6804218d0c5e644215eaa91a0504b489b2126d0aea5a9fd0bd36249fd052c552aa5ed469aab17991002b5558c853d90924922b539fde1c8143309697fa7ef0c5f597e4e9a4a9bd83024cff8982a924506d37e4548c808fcdfbed47e67f1698d2fc80b7ac6204815a5e7fcbe92347cc9124e583249bd244df3e647956f88c3cb085237bfc43eabd175a5fcd4906790e4937ac3e60a1caaa4404884fa9567cca710e0d777c43eb7cda7048508de4bd12c1524b55e9c91a22d5b4fef3f3a4439550bcbf0969b120dae0cc244219064437ac6122829f32d4fca05092f48ab539fde0cc244b2130c888f3323c5c9b7924d1645bf69d9fd64993b56229990adf47cb916454719c53559991edf972760c4547bf22fda57a5fc8ac40497ed352b13d27d49d4793e6654a760cbd63ac65ca92f5356fd1c3e641b49e9013524b9c9248f69fcbfc4cf25d5f625393d6bcbfb19130c323124cebc97e55b49663e969491a484916a9cc6842313f7815248f2a9c92653097263fdf30d63968f428cdaff3))
(br 65
(k 9 14 0xa9348323f09152660386cec04fd61b91c7e121995276549f809290624d4ccc8329978a66e4ed4d9d908f2158fc9479010c849a999992bf264de9b8127e42aa0fcc6836070c8a77e3921accc83199f8ec5f52021b91a321fa47247d27e352427eb0c8662f0169450331e35804327e1f8ec7d7f941ded982d6649a437a97fafa4cb3f334ff92a50bfcc8329c243fa97e242109922db482614fd71e7eb0eda6dc95840d05c850a0fef680e02428cf25b2fb44b198c98502c2e3321b519295b229e4982853d24b94e7f7b424db2453afc44b214285b41bf117ffc483b5ff382d20492cb5210dd3a4b7e22586bc988622b2fc129b1763cbf27aef1749e032e2586f2633c58124f9724d162bb5da842451acc41b37ab1f012961b0848a1bbf22eec93ed23708496623086cac358d609ff3f946b7d24ebf13f831a432648dc24628e7f35a93abd3712cbc214d9d8aeb5317949)
(br 179
(k 8 16 0x27c0735fbc2504b497e9b37cfcaf88af9f33d295ec1fde5fe68ce5299efd923e4f99b7c65c4364a391e974da75e524676487e5b21244f2c9012ed9291095503c6652cb8aa8e0dda56cf2295f697e4769295e7fd9827ee5f9f529f24f37c44da45e434c4498f35d8bbe7c49c124cb11bdf93f664fd39f91a1e735d28959ca55d8bc67e3ce45b5f84246a3ff78bf4947b49e9124f791b0a2561)
(k 9 17 0x8d492e8e4fd23fb34a48921955304e6f18925890976f8992397ef1fd97b47b574643110aada90ac114c2442c2108fad757ac791cfef0845da95891b0ad21f83b4cebf49a501a721ed0698c8842548494a92aa3f31f35284204ac5a48cfe2d53ee0d004494d84aa9f9c012a42442d2ba32524332eb496af2620f6885a584b17ef3f8a49531e7e754bf7b39cff9fca1a7f287b5f68842104aa8013c9237ac79cf3f1a4ccc92124483694b311fef34b5548cbf791a7f695d214fde92c23f7a49b249d52963cbf6fdece723f7843824f11dc786b3f0352c86ce7217ed3f94a521493f787b57c644b169312a5fbc2f695d2fcaf5aabf73f79fc4fb84e463ed0c86812aa2995d7ac3e34a5989f9ccd7ef8534ae962469e704c145b391b1e727ef355fbda552c3fe5f481b06884bc4b23484ec238d958d257109b9f9cb53e6258c88b3b1bb4ae867a919c42921955064d22561295522f1a35f6e09fc7541b2108576758f1aa49d930c6f520181f04b5fdece73fac3b2181abe6d53f2756a4e9f96283932354f5e3cac5a464d8ea9529d2c7798f21b969225d3a41b4996464bc9a481a4d90aa996911a563aa62a65f910af9836fde1ad5034c4bf036755225f36d5245990aab399a5394e9731109269719b53f3936d352498c4c969b15d11d926910984471852792622be34fdf6a0ce4a4c2ff3))))))
(br 89
(br 179
(k 9 17 0x2fc53790c6cfaf5bbe92ed6e63b4ecff796eb35529cbf41bef0fc8a52799118caf33244a414d780229a7155fbece5c3faed3f7e4ed9bccc8d59709691d513ef37c6fccf6997f6e5f73f20496efa4a791d59dd917d66d3e26ebd3eb3390fa8887d419f067d53cc7914dfcdd79bf66a70bb3eaf28d699969ea23bf79f50d6528a149f3bf9fbe227c2204ec986fcbf59e9c2837bf0a514bf3f259aacee087cdfbc093fa92966723f7e592326225fa476634974fa0c8d61df8993e6464b9a6c383932352ebf2fe0cfc3ebb37c497358d797b34d996618f1154bca663cdc1ea84a21d1a224f92df91ba70b522aa44693335c7d66e65a44a78547136a6677e49a74b7d534e141f56aa7764c3af18d7c616fcc742d38b7d59b9707d7650a0887e42a92fd966dcd84c89fd554d3658977e3efb3079cd96c68beb222d3645b3a1a6d27d67d4028dbe27f126ef5936d24d85647560ec4d70cd4c332f0f98c6a64597d38926593c84c32f1fbf56ecfe23119a5cd8ce1e26dac54c5e53e58557df661a4392497884798d297371a0fb5c334b0ccfde474b6b92e47198a775efb072332f11d2c58cbebb18fdfbd43ea96d733bf9234931da2f5cce6f7e3ef5f97f66b12fd632e0a4145a3e6d51f7aace8931e246e5afea4610fa8f993baabd4392dff8a34bb29fee65df124d6e27379b83bd)
(br 157
(k 7 14 0x54571f94ca49269152534e5bb547effbe6c158f0ea7ea69b32449737a61fb8c95e9d2935d3a9b3934842fe23ea63add969b29a9830ccea6ac18a6a70bd063df759fbc4741ff120c3dca4f794e9d35e649914d4b18fdc7ee2a2b949bdf9fc57e3f7108c9fbc635f99884a4fde9ea3310b0ce4bf23ccc42c3a9249a6acfe619948ce8f0641e31efece4109ccc896926932d4e8fa9b5)
(k 9 14 0xb75586279bf16f7f0a32de6f89669703ccfd6bc39b34fdfea98ed31e53629af34dfc53269fefb35b87bc53dd65bafdfb8cfbf266cd56b7fe26990699dd655a0d366e5f8bd06c62a6f9877e65d58227df6655a7e9de76674df5b8f229ff325d063c72c8fbe21e72e750a618cbdbb34da3c5bfeb0fabef2458e530661a6de45be589b75b3d3d5042ea418d5c75be99bac6e63bf3ea55addfb8bf7520f57f8ecd49869f5b90b5225d993e664dadc57cdb2c3f1e3527f169d9c19529f24ca499198268320c73beca7759ae39a2d1c010899a0c9f293de25add06c631974d6472f8a7ca49f8337bf044afd92bcc39f752798fbe7c9ba9be2f214a0d3e3de631b9facfd6117926d3e537c43e31bbf723d7ffac1e2cb1175abc127d2e9d30cabc127edc788639322daf2c796fa1467079847f7aa70c63548fe63ff649ef318c8f2cfdeab4fe093b8e55a7f4eccc32af3d8e55e99066b27d569e33e7d86f23c461884799270655b3e587acfe21ec8862243b09569939d78f13e8e6bbf83cc8e6dbc83ed23c887674d524f87cc129b7a71cd268320d964988ed64ba584797bef759068b364724727f4c9ffde65dbefb2648e4fe985b6e7fcf79ae4b15c665ec64caa46760cfbc8d68b339062b9f37bfb5)))
(br 65
(k 8 14 0x2bd325db2cafa7419067dc9e61f459d468d70a2eadc9359c291445912bd6f339a5fa9c93b32fcb76e2ce763469cfa9d6617afebcbf2dcddf10447e4fa9e74bf0fc8f3f7c4f99361ae7d4e5fcddf129c44472ccce499e68d0fcea28fb54e169a67ec30b82248fc472dafef88c22d8d0fc9e66a49f3176ba4a23afc3fcd4696e9f9d4507f7e4985a91143f24b5892ae7f0332d7da29ce847049d23d147f49fde13eec993fa2926a6949b458449b59df1126ce3ceba0e747f4d89b577d2a9468499d7da6496ef893c4d3fcc5d18889f5079b73a6c94832fd24570cdf4989a69447248b7f9c4746bed16c44692585bd)
(k 9 15 0x3f381279c5a17e734a2a5eb5497e1b0a529a494088f8037ad1a8a5ba945e5ea953a57adf2cb724ef478c1863af266dc6b4888ed59d4ccfaa48334dcc9f6b1cd5cff4b7e5294a991e64e91e0cc19115c8e4cb5cfcd8b64fce9fbcfb97b7aca55eff517c5532660ab9fc9f2b8f79fbc96767994a52bf84b269d1f27522609ef4289586cc9f0988a2f3067d2267bf2957b2e1ef12bc84b934e7cc10c92fb4b4393f9bde34924f397a10da64452b487db7a7e6798d3fd43eb3f090fd84943e612486fb4bb1130968925b30def13c346925851823f5d21f84af592283691077ac1612f7a49ef137a660a46fc9df06c93042dc3d4b26798a5a96aff5152c17da39bd68b79c932fd7ac29d3f9936919d3ea488e46924ceea8834e9f317a729dd53de4da45320f13fd4b549364c6a298ecd1379afe426dfcbedfce48aa6f78d591110cc7ec30a22aa43ffc64e8fda4339125bda59b54af8d05b7e9b3f7d9ce85f9f3c127754f793eaf6a847af24d33679229cb4b353b0e081396ff35efa98518592914e87f524a5385b9bbb0fcae9115f5cd74735df9a6bf1a53baaa9b3a51d)))))))))))))),
    (br 129
(br 143
(br 97
(k 9 16 0x9888c432665fa1d9e2a5fa64a4432784a43331fa86454c75b10e66568abf8fbcb20a8c9b25c8c8a7fe8661514864fd8785abda53a3c2cc35f731f77863b6573e62795efcc93dd680e987e63998322a5b16cc369c596aad8f0ccdd3f70b2f8936fcbda7ce9c2bddbd80809888c4326613b6c55fc5fc599e498f2edfc670642e9c3ff7813870563cf60949c66438a96c7781b9d2b4cc215b0b4a5fc4313c534e198a5fc158f0f13cce27c782af6036e018c42501ce707483e4fdbf78ef13c62fa4275b16c6e0998864cc111092425591646454fee249fb06c62fa4a437199324927fef2e826251b0dc9e62033653add9e4d8ddd464bf121d37a633d393c4c191f798a589a1f32d2e908257e23de48c97de335a8e108445f1215b04e1290e986e863ef231fb8225f86165ed26808bda626e888fbc64ccdd648fe75db29a930cae2fdfc378b19e3c4fa713e6c6c250dc5e2253fe731cfe61c78cf4e37fbca75fb1cfc2c86454aedbcf04432292d8d)
(br 99
(k 8 13 0x1e1b290fc24bd23f520cf12f687aa4841ef0f988bd63e126690484cd07ef683e23bd652ba0bef481e1b5d12c377bca706cf5816414d1ec361bb1def210dc377929d367f078f96c2414dde37016f794eb71bef903c6e1b8a416c64729c6fba47a87c59210df32fd0ec653a394e7bfdf7c4470d84616648bca5fc0b53b445e178cca968422eff7a6de42109a3896210b15c1e0ef1b1f00ca4943f0de74135795ecdc910aedec132bdedf8805634f1fd0e0b2315)
(br 109
(k 8 13 0x7b10434a41321d048e42538425a3b08c1a7e099368b214730c29168360afb4593ddeb29cf78123de130d412b0ac0f8ce9c878b2122c1a5a860541b0d4118c02522d0f9a6c5eb3213706e16150ec7cc4dcd0fc760a2d010f9867720d828b4846c8edf6ae4fbc44370081e3e15091347e4dafee4a4941118e3cf609cd87ecd0103cb966a692c7e0d835042c4d34d2ca9411f1f88a8bda8225e68963fb92931)
(k 9 17 0x2fc7e0a0f82c342b218867e2a09e7aceabde1a4c93c543b16cfc14843b2dc9e0caf89f92c343f4d828ce4f152921cea0ef1b29d0c9e1d8a52c57372529c9e7e708836113aaf5ee9aa6ce1862619d6f38661bbc65ddedfdf3a4c86c439a0d8deb47da3f1ec9f8a118d0500d1a2589c3c9d56827f9c7bbd23666ab4198d21251fbf4c377b3f11ecd33f12558d687fd3279f895af7ba3e97ef1eef48f67e378c19bdb3a0c826345407a7685e3aff78273207a76c39322a1f68991a0f2f568481609ab4cc6c6769853667e0f85e2943fe707c252c0f8ef0ccac1e07df483e3bc1f0f3d67da43929321b11210d034477da4397c413fdf4e1283e423fd312d3c1b7bbda2781a261fdd816474bbce5eb6984c5e0d84484c74b3e607a89de42558bf1034fc426b45abf730d6e7ec0377489de43b13bef4c827f78fc63414b5045d9d44411010fc242d669886247094cc849906642310b463f8c1fbd3fcc2b1b99e623b40d0ac62521b9e20d8a5875203436427eb148492cd96ec70246200ee4869c872bc145aa529ff78862dfd65d9535e7c4c7635ea2789f100ee53cdba5dbf976f663c38c6c38b9f25e912c768633c41b139297adfbc0d05a99b0b06e0202834c40d64908fe1fc58dc26b45d96af4812fde3ed2d66cf113c861e2f48f3fef2de959a2d25d131c3f61a1c5b43df91da364ad1a15948032b0b2dcf112d5a4a61976c3fdf52376886ecea4b3d812fe8732d771e1e8204ccc361488b2d132ed92310556964ac9945826520604cea088299868c6253fbf4d))))
(br 108
(k 9 17 0xcf0b70cdb332f436a92e49b4a208a674db5cb2e642d2697cd1656dc2d14a5a66295149ecc2293932452099dd8829134e54be2b5ad04dd337ff799e59329dc500c8e6d8f30b24d20d2aa44d1fcee9823451e37e65ab4ad32d34923f2e506945aa2926571c1e2db5f89a69a0e5ab4cb56ce8331e6268f1992d5a72b6e22ad4629f706af5a73aa911576c932c86670e1ccf11ee4d3b306c5e25c91f1e96b43f3170e74bf9933c45c3a98b0428e1f15805c311edc0c372cc26374d08566c31bf66c31d211c798983d586068a4e0f92cc3a5681a383cc8bd3fde2c905a61de6381829f84217041b321f4d877d43e4748c208874b95686a2826c74d04d8e83fbc0ef410353414ce6c21229a65a6985b9e1e0575aa92a72f6c171be78d9bac2303175826866d8f1174e9878ad2d03f4c6edcc76d96e3c4dde1b1845a3bf4c8b430b40cfca52d74c22eddb8824d58aa72c6ed688b537669b1e6cce3cb72396e5215a428e2b6dcec152b414fd84252cd5a760696e525990966b51d3f5905ab306936bf112cdc84206454b73b1d45c8706f3f77bef05566b43edb72b45ba72a2ca542d0cd68e966b729450bc4b55eac77cb1d7d303fbed7b30bc6b5af8669a6c8f7e0b7f593c67bd1a5ae1a56e9dba081d4506c94212294805273708504d3599fbedccc5fdc9336eb3086c4b534cf5b9633ccb761acf242f3b722df81d5e61fb54993)
(br 133
(br 97
(k 7 14 0x111694e931d605ab76c2adde29ee42758af8d68c9aebf478174e0e294d4ddb905afb6b434bea1d0b534a70eee9927e35ac23f1175dc8435a268cf131799e437265b5d7f5b16046e40587404dde335ace056b5fc9459d695c17db077779268e20844b266568a8dba70363d16166e2e46a0206c5b724210a08a75f8d8b4a53cad4d854a72903cad61d3858a7113343)
(k 9 16 0x7653a3856373f26d0c9b258fc0cc97a2ada745a6d0cd4bda7f302a394e7e5a258741d7e25294a12bddd17b4e5baf66f14b30e94e1ddd29f141f82876b4841eb0ee887f8a25d69289dd13f7bf98020a1dad2d610ec6eb32f687c370b0d0fc862a2dc1b9fdfd394f6621cd84fa5150fd4a1e29b058294936ad2b54a2a4da9414849b16b7c41d7b27ac1fe9f642bbe3f9cde61bdf9fbf44fdf5a48d989e439bc50dc877bcbd5b9374b3a6a0649b3729d66567e4b30d6a67d9a18eac94eb314e224a5394e67c51d29c47b921024538da380b03d3894b32b1b9f94ae802270cc4f010cc4e124a19891376ba778083e37091d26d5254be912d93721f87b44e943f31c894843a50aee4a906e944ca9c907f4e935988737225fa6c14440da394e29430943e6a5384a126629d0c4a306ccacfc847de011bbdf783d404133acfde1b6594a7c409ad130fc41f09ad05364d96fdc908f2434b1a71e63ade6cb71bc9e496a68364582d7da4ddeb17486e3833a70cf0d66fe3e1084215169e90845b7ac05108b7f48521b0d4f03c139ed29d363613acef45a0b5f6a44215ed4e98f83fa75f83603d78b0844e1096bf98a48bef116fbc1b7229086a53c94246cdb6cb1ff0e9c275993d177e458b3a77b0cf6c1f1a759a2f0f1c0ce1c787c43cc1e78f6e562b836b71337c271fdfade4c9b5b96e7bc7330547f662e884fde4e0299e19b8160729cbd16acd37b6662a4974e37c313c4cc090fb74341))
(br 153
(k 9 16 0x5dadc3e6dd126569cd704ff78834a9954c58963f2a44e8225a4c78ceb7114921a978c88822d0ed2d3922a57f14efe43871843102b053c2567add9c2d12d78134537932b413492e97212d6a2c5a39a259124bd68245ad124b222845fe76eb37b06ab2fe6cb261e545924abd6267d6c88b22e95fafd8939e249ad688e3731d98b2d91a746548f06716c64cbd337141e32a0eac97e7b49a1d17bb321245ba20e8226a41dda51512c0ab498856a390da4d4431b81e6a078eac815ad24c960f0aded0541e1d83d2c74688e8262f35bde920a92603270fe4a960149c05077928d856f58ae4593892963a8205e3224d2433a23a3ef0647654224cac972498c84e221503c7505744b0379324e9d26b44bb912c932a3503c3625a3c0f934cded265267e47f1383af504b47cc5346dc9e22f18b0b4ea1190d2e1e9c752f43b5e2c4769e44af338badd58abf4cc634b743117ae8823b8a16abede4cbd62588b737bc752d124b23b4a1ff2c7f1adf88a5db91746b8b323147e7ba9225a08bd641c55cae9723eddd45a9291772a9904a8b4a1a81d4122cc86a4595106961c9934974bb4b2650c64caa294a69c8a0bf8b11e6208ff6c0d44d66862b34c7e1c355ef03ad147422dc96d28d22eec9fbd65632b4e57b1cafb72a56f7652aa72c20d6e1c78413157835253094e416711ebc4c4b208f87de0ed0ef0fefbdc6bd379333)
(br 98
(br 173
(k 8 15 0xcd38dcd49b06c142a1d2908536159fcbf56ffb3326d7bda43ea5cdef4ebf30fc525696736420a4a8c79bb7528a9321498e434ead1d610a46e877526c1b0c97ad3a22438dcf79a932a90852275b35687be9474fde7ef62df131d5ab3751a5524cd9ea95b4a2f6cda2d263f7b3bd0ac2137b7051336e3f8decd5a2a8220a44549098b2230a96b4748756a44d40f56396fbf360998f674e7f31c7f160a9208972426097e25cda66e56e64886ccfa932370dc534eea10b1410dcd3973269922d264ba9bde62ab4c563afea49b54b16cef8811bf245d483c29bfa54d1334e8b49926cf192cc1c35074644cc58081d848b13988cf4c908a53ccf0544326333745)
(br 163
(k 7 12 0x4cadc4cdfacdfc912583645ad2bcb9df2cefcafb7dce33dbf8a22d6d489a45750a48a4f3630932a9b30c2ff7eb78707cd330b38134d06d26bcd1278d7939c3cf3cafbf4f15abccce26926bcde4c992b5521094a4984b9458b)
(br 158
(k 7 13 0x1993a8a18a694eb74ca94799268bd72cd4a5e87cd3a5205524c38a19a95042d4d3e22be4c638bd70524c452524d3c9337751a43249a2ef69e43353c6f2622c5809268b15ad1357a269f50cc6226a649ef689a310137c6e2a3eb3495e2a53226db4c20edb3dfcf68b67)
(k 9 17 0x1beb15cb057a21a7895b176634ae6bcdf60e59836ec70b9412dd269cc24da298b1660af6644112432248f3a713664050e895848a62c5df9bda2f5045292744742148a683b2a26874451325926ce753d24c8f9936a74cdc9824da66e5349922caded3ea33adc9e34e2dd3ccf26870de6c2118c4f5b16025e83d682296cc7744af065169941c52cd5f2a6fa1c418b1f7a2d68a893b32e4eb5ec72bcf76e6093a2d412788bb823a26a744b3ae29fd6fa34e5e886933e21e61f10f3131fcf141437752582b2336521b899628fc6976c3310d9866211055b4b974e5990c9e06cdc864fdf2b4dda967eb21af36c1e39eb70dd78e3cd826b38b7926c5d129374427cd99f26b707cff5e36208fc2ea7504a908a683f4126df9bda275042521ae83a2d69094629a7d4269899c9e0234a74824d79a72e44f21b489d4d92ae83cdb6b70961c1393410c4869a525cab4a9af09b269b3fabcc45f3208769d96ad0f9ca95a15a56736ccf60c981593b757a7a29660798eb678fe9c21998fe6c5f267a787c25af9332c1b1f21c3b098e5486f5ca95381df4e3cc7c41bd7210f898ebd59eb8288a6163d68363f678bd3))))
(br 88
(br 158
(k 8 15 0x81a638f94ebb27522fe09d79886ed13a73f7e3add0e4c9bac34c24e564389c94df61966c39b1748ad6efe5784e4cdd342b578b79b2de4cdd5c309659ca729cbb59cda1f1cac4f79b499b9f83cc1e78e272647f0ef0e8694aa71f6719c1d0789936290d92332fe62338ba436fac872cc4ecb9931c6d877b40dbf71fd8eba463d39f165ee826525636d76b37f3769f7cda4cdd0452d394a69b1c1ec269a4cc44a26af034324cab4c44afe5d827367f3745)
(k 9 15 0x19699af32edcc5087762090f2ff79776e1f81d41fdf4a1ef04c146a61027769b322c90e569c435d94e5993dd04df7c4f51f0fcdf1cdb15a6e824baf9b31cce4daa487be0f99c0c3f198f00fdda874792687b7312dcc66ef1d376879296e4da9f1d840fe9cc4539889d794e3a974fc0eb09752c1de0794812130d412bd4e59abd4f2a5c9b75aa98f02a26568689695159c614394a4ea3cc504b34aab5141714f72623eb254d7f05a594b06c0e86b39bbc5a5cace1c36fe8206cc33d47f009084a7f30ded4d1f1789365bd9c38ceb77f18e3c5e22f16fbdde5bb2d7b94a6ef5d2529f158ed96f674e87a6132963f0450d74af0acfc96578fcdc86b2259367e436132d6e1bb7c2bc73799eede6c9b5bbf93248929663e4ca74ac6343872b4362bf0cdc27298f04c622cebcde4d347f2b63caf54c9826379b45c9))
(br 83
(k 8 15 0x59ce98b3234e943f99a70fd531630664c7db05c15c7d5076aec3f5e36f360d8375e0dd8aa63c93528ff6e136564d9bac98a59cdadd842f2c9360ad2459266e6a92ae9f8fed301eba26438184e87b3094b73793410b45d130946eb21f8de44b11bbaa69a669318c61bc99389a672d4f07896e0782aed8c1b04c0c875d87ae95ec72ce4423bb3f26c5ebb2d49264b73f9896ea9491f89280f134f45bf3458a23d34be61d18d36be444937d34b75ed7ace4cdf1171d7e21b1c5e22e37af17892c3f6625816ecaf5db06de6cd3578bbddb71276f7e5be596ebdc59d1664b5d07dba924d85e37376b35ba69368b3205dae37490f58749e68bba4d9f4af592687914da9c9)
(k 9 15 0x6324d5c13598561d0dd747f0e9f57d63484a7bc2d13af106c2ef6837c5295fcb39b1509c37ba820183c053d8d882132cae94ec75715eb259aa414371322eb58cc90dd4b5a5a924584f2613cda78627531da6ae458dd7461189266e4e04ef687da2645d680933925a9a6586d76078e2b2edc4b26d980d93676dd672a5786c6f4a3186f66af991b38aa96998e63dd976ddc3fde31506f4bb69db83e1f16095f7ccacc1b713c7e43d31241b13a0fefa5184109b8ae2610eca0826bb4d2ec4293320e819c32b346dcc3fde5be9cad39ae3e61d2bcac23d30fcaebd60fef0acc6d3107f7d2967321a95a9a61a0d4c58debba43f2187eb949df39d788174b1f87e411bd30ac9f7e2789a5ba49046c963b4610c25a9e0d92d341d10a48080617e387e2e0748d8fcdc0d04cdc9c271371edc2c9da2115a92436330c0c63ae930c1c6c432cf1c2e961b92c1d21341271f0dc560d6dd5a9e5b9ed04863d9f8acd85b939fbc6c7f8a1a9340f5b96dc8fdf86b7c101e837a61b3d9233f1474c35d9581bc363e9843d3b7ad0fc3bc1b2b304741281dbd786a4d5bd881f1b3249c3f13add5ebbc50bc534d33fb90fc87833634d341e2b741a98f79))))))))
(br 126
(br 97
(k 9 17 0xad2310eac55add0c1de9e0bde7adbaac8c3c03d582f861d88edc0c0d37b9092a9d6719f5b8233c3cd7e060687480e07873210aec17284848d86b32fd56c303b72710e26338ce3ac17108efd332d6e466d87a818bb4cb1d2568ed37781e18d813611f7a843407509295a8f01b5a21ab284fe35a678f120dbadc68990f2b499b7272b44ea51b0dc7bc621926436af8f0c44a2c8cca80a3d8ccea96d4338946218dad693b43bc060649c8c2f439901b1256c7a1e941b13cd80d12924f883a051de02926798326b3b564a98ab505f8a950dcd334b25e5192ad244931066d6b4568c96a63ba10a6836ab9da133d5a5699b423644a745920868ce33571a2a558ce170397ea755a1c778f63b74c1da3c4156ef0841ce360e189390e2f8619e7789ecc253798d8430e10a649c4c4f16c5a32068e01826671b0951cb32ad4b7e3517667c32ec4c133381cc93259c104c1301ad826bc6dc338ef01c793992493b076adc49c32dd576603d244a065ea25b9ec3d9ef2849e32252a40e6226074a1c78892218921c4efbc5ba49eefc8c3b13d993a670d4ba25d2a49564b250329d6e17c382f03ab432919c4abef0d4458426898bcafad2dd1e3ed60d6ad95a9504684519d30aa59c344ca745469eeb0f9af147d0932ad5b19c1bad6119032899504c2f3a23d06d409ae9361a17c503dbbc130d05c1a0b5a6204c5e7bc0dcd046a4dd632860779f7b381b760cb7791a1b5a076bef05f77898197de172843414dc1303342ce0c836b4ad1b89e3cad08c07561b5d2533)
(br 109
(br 98
(k 7 11 0xc500e152b00e5a3e379d03a0a1501c2a430ccdff4842150fdeb9112c260da1cab3791246d4f786a05224b5d965bef0d41c1b1b8a8c8014b70c0c15168a61c64e18d83bc9d2d14d5a484e2106f2c91448669a4daa5f7de9861baf06c522a6f30725)
(k 9 16 0x6a038793a6e9af2f5de9ba4c413072b19c4a5fa54fbcc49c18cc8836a1b2f1241b0e988bc619889c46189784a861190cdeac2c4d092b330d34dc5e17a188647561a66e821ef158650ed454af6382da75e20b69d52b3c929f4c871262c4b1b068dcd1910c46a66d6abd73320f30b40c4bd311d380625b1acea6fc9d1293bfc4d968af4fe215ad3de268f7837228f09e67342310c546a32189246a4ed0ef410730c8753561f79a862194b0646e860f79f7538872203e9a0da8f856231344603a08f86aa2118dc254d0b0940d41158d334b701af129f4c9d1289215bd136925bceaa717249d5493a26d4de96e27cdbf26d52118d5673a6f8957610d4de846b34d8471e11cce6d589b1a2644a9629cc506d4a4b507c7bc540d1ef034ac1b558fd7813b504d378a625e9323de624c807563e254b0157e6ef8d014dcab4eaa47cab569894e9b046751a4a9a068947dfb2488349b25af2441a25bd0f7b14bb9531512a432068674d1a0686e4aa9ab0642299b54333))
(br 101
(br 137
(k 7 12 0x1987c33249eb13c768a279094923b70c1cd6aec3313df39894247499929d8630cac43826190e2e21ad0ac425d98db879bb991e52777856accc48e35272dc4266c2259fbd7a47ab74ccc619c95a66b624d08684e5da4446bef133337)
(br 145
(k 7 15 0x2fcaf6bcc8429945a3704138f2eedcb9ad1446e1594e7c5f697e8f56b08527b088847b47ac39051f7944d6f5c88c28fa92dc1da0f87d58f68e5dd0922bbbf49066a907c3eac09999323e48949322b7e07699ad95a49a107c56a21a069247b136b92e7410825735a138cca76181c7866477b084c2bbb725)
(k 9 17 0x264964794f569b1bf227bcf888ba122e6ca9488b73ee3df328b2466cf989199458dc275f869f50503d7e488f8c28e0fa88c2666a4c9429b4930956f22a48956a1cb0bc66ca71bd0bd8ab3e61e225cdc78df68d0a1edc94ab2ac69d5c88a95ea92ae6c142bd6f320843684546eabf04beb320cc6e1a10a4d0829f52fcc19b26ebc8f10d48be2f66fa4d09f111f5619cdaa48f24d092e681d25a559f58e9fc4f262558ccab910c752df1e73664c930cd8c7160a0f862189e922de42da13de5385b368b7f100c4155cda4516f21bd0829f11f5b4c0f3d8cde4a71ba1f2433108de8494c926516bb493464448cc9328b793e6349420d492ac6f221bbc9f10cc6e4a2a265f58f6214721c7c916e9986e791535ad2b443a92b4c2913de1ba9c01d6b0a4439a9084fa828ab7b2ae3c7de09084fc8f2093e35a56aa6dc943712aad422a026b55253c884ba948929ac68062d30d6e2e169ec16d69ef3e23d85cbf65cc924ab2d85a065587932d733259f30b76e18d681a377b03d24f8828c9ad01e5a9209e9c52f6068cc5237b7250932219899169905124493e63c924f8d68a84b3ce19c88267de5a3eb0a8225a63258cc14d674875683cab01824a1156303c624c8f91d4409148f66e4ca38990f266f7817ad5be19883ccf6824e10463fcc4750cf10c4861e21f255631d0d4942dde8d252110e99bb07be66446904d681a03128126a2606aa42a3503494841da10eef0423e0b98cc83e210d1b829980d10cc81b5a21c786243354bc5)))
(br 89
(br 133
(k 6 11 0x39288475ba0e5af4488bd5a863c8943e825389d2cc355a3b483b48e4b0953b7a23d47642b20e583922792f43454691e43e155923)
(k 8 15 0xce57a2f4c24ccdf8d3564cbeb264ab231da249043111d58f9321f69afc1b4cd58a84b3d89615dd9b4c8d30e34a66ad1c3920998fad5e0eabc69bd47074c657a390c823e3eb21904cc913080a6caeead24910d15182d22f52d24a40d0391e489f799977877a19d79aac31551a502ab20299d441518a088251054d231dd18e1e756fde23e7d6872591d2ccb37b225e9539edb2b70e2c23b49461c6ea899631410e4c2b3336a12567b2af1237a0dd7a881f51330c449af47164c351b595096f23192efc070ad5986070f89607295907d6e6ca44b7af10eb396fbcc334d577a5984d87962e9af0704cc455c896e262aa20d98c4d8999857960f836fbebc4b0f9883627070269e1b8347681c631915419d))
(br 85
(k 9 20 0x2c904610dcda2d32f23c907744930ff1104934205cb60b23a49a4c255ac916822f882d24397918d086945bc9ed3e27f15f144984393ee7f1309ef28734cd16e3c4916de66c5b31c584939a13e20a219048b0d0c8c45f2372855f9e459f70fba649b3911c6e8bb13e2922a1d92c5b390373650879668b21492ad848f2be6cdfa141250ac2e29c1f25391b8ec96b20ca9da41dcc8b71ec20963d06d40aac87c484b512d3820e1872c2c13e2209288269b5ad0f889686347b0fb51c875a1e532764b592dc59074147db6a25ad0c56b320141c2a256722c367b3380b32fbc9911a7c4144a150d4102a7dece06bd8620db7197bb32c1510f99ba2cab5e4b7a1149ba55ac8d35a22c8e84527c465d583663bf579bf6eb33ea0a3388c6e9f708c0a7c6b454bda411e68512619e6b4952674472780a29611f7a2459b383e15ad1d079b349605ddd09424b5d94a48dd671f8948934233dca88bb9956adcce33da932ad365439a1a33a667453e39bb864edf85776925caecbe39a0ae192a0d284f05178c32f2ccb65a8a9d94e50868b64a722d47d2d64bb06d9c19ffa8fcdac782e67b7072f21918a77043de1f0ccc4b519995130c2a61846bc47686e1629c1cb31da03958f90e1b06f0d6c1b12c5f86a20847acf98b2fbc430b17d08421b30c0c0987474995)
(k 9 14 0x3b1579a5ed2792d8484a9279a44b59290c279d5528525bad95696590517ac32a725b8aca1390440a66a234953aaa528714ad5b857960a8226c422f4f218c339590429e476106c370d885e59210b46841b47492cc3bbd618af6ee8624cded046f5de8323b18def06e7544319d90c6121156b25252a54ad6930922b2721e484210f86a0c68a8f61a4ac15670cc121a826184611bd8d8f2ab630ec52969224ac876af0f68f7839f7892b65a864c449188aa88b62916ce4155908456822d81c76a31a11cb6c20ed2d8728e925a8922a61aed6662198aebd4654742394e96c22ad7b5a50b497af2721af971e7b3738f63cc875a0f3b74119b42a2238b62f59d5a8f4b6112d6ed230e24bf12e85f791e8906e8414038f91cf23a294906d0e33a3cf58b6a11e631a18bc66d047ea330b8d1d5490cd231e0f35ddba8d280d8f5bd99d04275930c416705462f62d8cc636ea20360ad20f86d8ca231944077900ca52d26744b06cb61cd089639b55912c4b23d68b71eb76129cb57b0ce3caf508c6dd441c92de42f5130d1c0da1499525))))))
(br 132
(br 109
(k 9 18 0xa45fdeb2a56abf3e20a96894fc2506c1e525f102f04b51c0ed43993525215ac63b4325a3e05cfc870c949185207fef54b140edc3473b11c7614aa48c47138986a2483c76b3449a91f0fc3fbb250ec8262a35527e450d06c4e1380c4a7e1f918cb38460a986161fa14193e87bf0541723b5054a12d4d1bbc871dbbd401a8966ad8d12684295edaaf118c4e6ed2300c1f677e2851a0623318597a6717693c19f91a66a74f78161f14828538a1faf6d5044e55702b667e50c3a7cb31f21b04f6c213f126819fd62a54d796a25bdc34704c57118f9076b7490f7e0612abcd212834570cecbde11854537e34c6a0c54de88ed4d4ac172b8ce170b0fc563eaf6d4548f01e2741b507bd049b7e3e4e97a9dc914e82058d716d4674fdf9495a4d1f88275b0e5ab396a699ad38ad353e93a88463b08c560f8adfb8ae3b1ebba45112867538f8e508c9bba6f894e2b07c7e2f3bc1faf36e73387c9c67228c3b5bb11a13137494fa61faf15f98e9e653af10f9e98377f421ef4d98c3b2b3141dd3b52b5671a2a2a47e04ab99237420ef61c6858ae41134f786441a91f04c461fafd8d26526ef0982ac657b1cbe2c12b57baf862e960ed8da39b84a438a84a12b482e25be2110b04b523e0bc194ea164966a1874f986170f4704a16832f5facc62a6198c7c3de8f6a0a80d3e2f1059f93e170f8d43)
(br 89
(k 9 17 0x30ea4b99f0fc0fe1eb8922bcf0ae7d5f4a2947883b474492fc515d4b7a06f5d3ec79d15dbe9f2f71cc7afad27c575f12b553ba77a8afa515ef67987cc9bd53e9237a54b0c05c7a54e8f986572b49d8f065ea9c6354ef52757b3cc5763c18ad2b2e58cad9b29d67523fba63a1cbd56b393cad31d35132d5ebd04f1cdb59837863f8d2eb9875e61b2e7c9fc7832cd8631b0f7c6349b6e9ccb62b0e7c41134c35bae4fb6d878fba18c374e30a461c930c35ac1c3d730f1f4d1cdb618a73f32c9aafc332d8f3e6387c1b1fa3847a7b75a65b1ccb63cf8c6c7db05c69d763e18d228d798a2b9e34d84fe95e45493c5773249b3f0534872ed8d26418a48f3e4fe1ce8a26318ca4d56ba3be8c6c30fe0cbb6384ec76351134f22a4984e37631f18c4c8d81e396f88c73bc454fe0b5c314993a3d695224946748361a686e41419628e51adbdbf13f1e0ecc8f3826dd681e873c85a8227a282e418768f5278649f2b5f28e19c7697a9e34dd8af514194aad538f9583b43e791d15a7bc9e2b47be64eaf441992b63c994793aa7bda278eb1a6f48fd75f247a9ef9b18f24f8cf7c6f793293dd12499411d27c3cc99c31e582d1dbad30e77144509c8a8e348fde4632fda47cbd2937546a4209b88e1ef513118db6c37935d9e9fa76a31c93910fd8fd7b5249dad69861927c8e572b05c8e879634886375908d8ea3aa2697a4d4f15c8e56009b93e878200ad4372a435141180894a90d51678d)
(br 97
(k 9 16 0x2a4a94ea19660311d841b0b988231743cb0841a6131526620a8a50ca937d5192b646a18dc49e29fc6947d26f154a8e54a7d371a2921c107bdf8832c269a9cc4864696c1b013704c621f12524cf694e0f119f88e5b1b11c025a2d83be861c84c7439277e0f3d303f7463b08c49ea21bb1e0c21c3b1c6e1893d08b23ef1ce086f531a1a0eb6f84e03fde6396cfc23ebb1ca15ad78d862192d438bd68fdf422da0ea4cb6e936fdf4261c185aa34a5db041d6832bd497f373a6092663dfb1de287f7907529b3e263b0d68a7fde509c943536a1fb1c571fc1ad4cf5687994fbecba115d4e538a92508ec174ef35cbe4d3e29ca9830b3f34ccbcf34e1ca909ed83c4273e52a7c4706e599611151883946f43866eb2b51cbe7a726361082c12e1a393e50e7a793bc167e0d84d060b2f0f295525fa0c1bcedc31d654a96cc12d08c419151de52afd3e2661accadd393270bc193f03603421f79386c7eb62d8fc542f54a884a52538581b393647548c22d99b42722dcd8375ba919a6210b099a328f5a0937cce4fe219472f7804cd1c9897233fbd536a5d99a1d54e788f5ed7a52fc524f96c52b5fde1885d1e743111934370b99edf272ff056c9f0749c59cef13ad9fac9f6a2a54b0572659f12906e3d467e6cef17f9a4f421f9ae426b8ba3e2cc95263986af83335534263a8d68dd1b1f99b4257aa60c5211a8d281e3f1520a4d095523b063752441cd33ea684836494e283e4571e64fb4d78816d30f1448b63b9e057f7b1431d3c3b58f)
(br 101
(br 134
(k 7 10 0x7ccbad425b09cc2a25f354952f2d3278aa684b79a1f96c610516ca27c4a1a535da6bb1506f864b5a0fd54856a9833f9d096c3151178b0c96f45e2d3128251e258aa47457ad8317887c0ed5dabd41f411e43f5b425bc5)
(k 9 15 0x61842fa1caec252390de9525b27d1cf2bfc54e94e5dd0aa447b13e8a9472ee84a948dfde9433bbe5e9e447bf0c703319bbecd065641afd248343df3f08f4a31ce88f7a20e28bb4c71b1788185b3e5fc3842ae5617f1ac223afd241da6323a0c59bf2b2350cff2c492453e563e8851a5e9ef3e2234ac8d109f1050370654909724741959a6473fa506c914f9c88e422fc6c4e56159e48337219fe2e088e171e4ac2b068840e54920892722485c241a7bcf882e7917c87cac231c8fc392b056722e2886942427c414a14e97b22791272210b5d253a0bb5de4f889d2b0b97ed7493e62a5d953fbc493cdeb3450df11e7441e6fc48db93ee248f27e0a8b9f318ca1571270cbf0bc687e276bcf89fa1213e24a2b8fc8d2dbef142920d30df9304c2a246a849694310c58c37188571f0d2947b45c7946959c8f2171593906bd623804f88f21248c6984fc153344125a131e0d1a438b5a4d92279cd4e9aec333daf7a4fe69073a59afcfa828a24720f5e94290e942b9212a5777bc5b1b8ae27793daa535c27bf5084ed7792d9ef11cb67905c511d7659a6ef4bf144f27ceb4d7a516c47913c98714479d1599))
(br 133
(k 8 13 0x471a504c754972b154bc8b3252fcf885441c52b2cd0c253c81aa72d45564c712a88bd5986894b31561d529ca721ac94e820f32da88bc57e0f3c761cb3f0345a9f8e84a37065524212958256bbcaa43504df0742b221f8b6d5641f80a421a1d04e8e5f9f9283e27b44e5ac2094e419129f84a2d2b51ad11c3a1b9498a1d392b456a2309a4b7040a9c9268e34c342a2d129f97e2129d6a529c8e92252ad4fcad3b15034b564ad1394a0884e0aa53f0d2b4ad5a9f91c74052d5167)
(k 9 16 0x5eaeca10eea852a905d0e472bcb10e5e234904772c056687754fc41ce520ca2bac9f5b16c0e3cbb1868251cd186f43ace6695ea26be99a65e2f2249060caf43d0d6852949f8b613982428e4316c8e7ec22da0c1d31e0c618f94e174249af78360a8e7249aa40f292386e178308d06167e41894c3472a4563e41a84a55c1a4757bcf58af832d9ed074f78b652c1953424fa4d1c144725214901419390520a8e6aa94740f29c36b4a53f7e5b04ac05188562a52ad4623a7ea2fa02c141a239a43f49290fcc4158695a3f155120c83fea0920d6aae1b87d8cc20a4fd6429690fc3f154116c623d64c9ef126941fddacc5414fef31b4ed544742d96ad24dab98d240f318ac153f3397c6b504b224942893f0feb54496740e5492c9049b610dca130df11387947c10643f2cbc9ed3e207d2427611f693647c102584c313bc9f1050fb8dc593da271524c679f144827b4472e5e4c3511e4f98fbcfbdf1104a24e4a47b2ca7119f93e560b944827ef593da61a3c1cc383f4e8f0f3f7cfdf10933e2498fa49649f51c11443f4127b512423a4c987bcadb50f8828969c499f7d10532166b59699124b2293da7c449608822858d26927cc5de5a64a1ad3e20a6193e825121d8ec6178d3b1ff7b4ed4471449c7b422691530c31a4e581ca935a0cb392ce81fa70ae1c3f3716d06ce1f9244130d68b2518f1459c6743cc9ed31cc779308be69396308959c2b30c787be64470569225412b4f27232de5645e26751308e5124c351105e4f6df118447671863c446120a3c9cad148e4c2569254479279449f2959c1a52d))))))
(br 108
(br 134
(br 101
(k 7 11 0x952dd379a2e46f1da643956672220b1c620d8362e034508c37c5392886eb76399d4899452955a5a511be0af21bb1cd7c5a9086470421ced08d3e1e06b778845bd68b99dd837db0bb6dc6c10db8196e3793af)
(k 9 17 0x104613de3c924af3e20a3cabc54af199293b47263cf8263b0f19da80eb4cfc8755adc3c6776649f899a724f33f4cb76791d483dad7b72f8af134f6ebcfe25e267e997647821b61e2ce4f1312ad0cad6fe984247520f5349437c41eac3766795ac3820d86f56b7afc53156e39064c23a4f96393c033913da6392bc7570af90c45a698e43b3fcd30f15f339cfd60c8dce43b27e99a6176ee28925592dbdf50367227e28fdd56d7b710c747990e0f3758bac0e1e1b490b84a06476a8a3747da3b5230d795b826e876d4336d83b5219916d494658788cfa76ac11076f5e5b4a08c67760dd798ad3c10e42219b50e43924e6899b5dd092fb4913958d68b37a1c96434540d8febc1c8cf341ca28ceb57bd7b6a05c3c053f0fcceec945d9c99a6e87889ecd9e36a5a9828a37bbb706c8ac1d32d16b8e5acf85ef2611edd796a9fbb034cf563b2a0153e5bcd93f8e5cac7640dd5e9bc8421d168462d15a32ce8b8205c6c6e56a243e2828a2f5eeab476a43f19d4439208a8b23929544825a065648256a88e83c4195cb5eb419c145b58d))
(br 140
(k 8 14 0x2768bbc54503634af952755e4e9481aaf46ef91a9dd12353a6e4e84b7669d4a2ea93a12b0e54bb4515f2bbe4eaef5524170945928ba8438648a7747778f2af00af3be4fb1d0fa23c9270c3419d793f8ec21be4e33bb11c2f5e3f169d4a28f219e39522bcf24ebcdeb4cf1d6fc3ad9aff644fe28662a26acdd644598c4176f899383bc867e4fafcceec2d268753f199b87e8e228bd789f27f154a9a5699fbabf45a999144210346e4e6f8dd8e669a4e8843f952ee9474ad15ac29d052ec6f2a6383d6fe94b4bf0871cbf64ab6a46f75e637bb2b674abaf45c130c3f598cc8619e1e698edfd908abcd8e9e2164b4514d79c1184be4b33730c3c71c371d4662ebcc459e33a0b84c660b87ca198e3c6bc138f3031991347593e18172733bbb7)
(br 136
(k 9 15 0xb21a698b3ae59ea9f97e922f559b0daece5f9578b3218bfc4ddcd9ee6199ad55e2309662e6e64a6af33f8b7d81abc49b3c41ef3f09c5f4edc146b4340d2fd673a3a28b55f4c503415210bd692534b91fbac88adcf59a7c9533d7f5a4ad9af32b4fad50fe567b93eb79e2116b74cc51320a9a5c945d6444ab1439ad452551a3a3aa54923a9896b388a8d2b714b79ee3f88dc9b6ebcc7f1b79e256e9cee08bde720c96839453f796819fbc319e268af311523be10494512298e685a0ece14944b203ce92dc1e2d4a8c31a724ec891ab7bd09d0e176938eedc9df9e56dfe99f834e9efa1c2f2f6a299c45991848a7f9e13f7c4f3fde3e6cd61af369db8b82e1f0d83c9d23a079c8d36e16ce96ed10e4765423968292db77d2dd1526d41f6b8423f371159c1b3779fe986e670fc42248fc5c778ce738a0993c451700c33278b84d758361304c5c77806568d9cdb8bd44224b38ea1ef2d1246c5c3de2103094fd1c172382e4236cdc45173f274254aef93b9ace3b5e1f84e1707badf7595a4108df306c19173719addc51041b9ce50af921cf5d687f1a428a1f88a6e07ad16b4849422b38cf7cc451f9b982ad469d484745ea0d8a6dc7df320ddbf5a13acedd322e494da9)
(br 142
(br 79
(k 6 9 0xb70d03474cd592bc9420d295f5a5a3155b8219c748311d6d48c3b723d783ab7bb4510f9654b1704bb54cc95227b7002dda9ad4d18ef201d8704252dcce8b52918d)
(br 84
(k 8 16 0x33827bb333056a2ed1180e0633cb04e67762ed24582b50301c8c67b63d4c104b3b7e30db95b9e66a4461c11d51b6bb633a1c463a819bbccf2c1fb758ef118bb4ceec798279ea03b053ab51e62689ade7b8cc7549c8c2af0d1b830e4134821abb4c72f0b775b7781a0e360d81e1c0d17999c76a0c3c4d0949a3b238e91348e3b1d64e01c617e20d2d035a44e33892c19e660abf7bafce40c5ba699e193212eef0389a15dd633179882ce1e1c9341d63e4662f3c327b3)
(k 9 15 0x1b06c3cc072a3a0d944941b4d2d45da8739182ad073071ff780e1b47076984521ed4a8ddb9683ccc7cb17688c0cbf0ddba29fbc5a63a1ce4c7c50b4459526db875c70743316c6b14f38259b2c4fb7167167461dbd7d68683b4ad9e2db0372ccb0d96ebdc5d7bbc311bbed53abb251de3cc455793aafd136cb739b58321cddf8eb703a18bb54c388287d7175976e389f23e43cedccc1caf36f5578be75606af30703c0fae6ef03a3807c127276deccfc0d2c8231e666a76dd96139f852924eaec340ddb91c0e5a9381a2823b51e55f2a06ba8a966012ed3a0e2700ce45abf71ed33654b514e09764f6e248651cb41883c26077de03c9c5e6bb57db8681a130381a6cc95a66cf108c7522eefdb5d9779604bbbf6d76cb36c362656b1ccd9e262dd93cf6c45cb332ec51db231ee0e76d76cb09872462deed96db331f25bb2c0d188726090517f484bb9f341d116346441658386623bb1e6305738e138a467564f311ed85da6623cb116ec7a9a2b51b60f3fcbfbc95be612dbff5033fd407251de19864bb0c93af9296e40f5de7d98432382add666060e83a660ed470f038257e200864e4450d1b094bf4527c367)))
(br 148
(k 9 15 0xed03808c51419a293262a209515041c8e8ad5f28d4509507f48a24ea641e31a8a413da08a4f8622906ce7588d39275828a4119c320ca381c54ef8f2a9bf2707990ede640c1dcaa8582669bf2b766b8b38afde22dbce87c52b220e5648d4ea893a824aa75159c452b49a724eaef1432e7bceb040fbb57dbcc8693b40e839d83a9f3bbc33928b4071d27681c25dde3cc77982a9578ce67b1c7686c8ddf1ea1391bbedde3cc0cd732f1c2f16fb1ff7a3445c51ea0693e5b60ee38ef01997bbc798c71de56eefd3330746fcf9dde33a476c4516e3a193adf679237eb72775c1d2b6352aa1c7b33f08c6911ccf2a3a0196ea200c74fc36fa5d9f469951a674941f4d2ec1d0151c4359dbce82359db95a8f324ed088e07dbca9683a54aec3c1d63a1f778a51d5483a2a48adbb1bec1a98916ef222d49bf7623d7d08b7bb548fb5f325c80ead4d91244c7139f87c523820eb395279b78d21)
(k 9 17 0x5dacc472f167afdaf866da76826ce0baebb726418eef26582b55fb5f6c06d6952b5492359f1f0c5e6b55788edf2f72d77d8989a54c68922b95c7305421ed60cc8c2b595dbb71b19d66316649d2bbf16b325ad998f779e0f35f88ace2ef3ca9bf9919daf83862293460ad57996b3dc45bb9909b52b58d2d4f3436e4e2d553be4eebb3c33ced37f799af9e2577dafb7762eb2467693aa94c93acc45dbbf13bbbc95b311f3ebc5aed9524e6089e64b54ed2d49d665d9636bb72a8db73f123b62767a91c7a93acb6d8f32653a12b7ea4788a53fd3284c2126554b6a0e95b8a26904ae7433885149d528e936a71c951828a295ad2866272b305226dca92b324a8cc455ad288b337cce4079af108c7e8a5abf3304cc25d5a507c87ead332b479ce8fa4d99fde6599ac1a51827e671a4ae756a488f8d6e288a199fe984e56a647c87e4d12ed98edf33a9bb0c27d0928a619536d933376229247da5124174595374452d99b517666a2d288b33821a6fa8a6fb1d34211369496a44304c17cb1e608c9d8e3c459d39db7125822b526d456dad096e22b3924c55b8821abd2b9d124c59d6088b6b320728b4215925a73a99a9c387))))))
(br 123
(br 101
(br 150
(k 8 15 0x4db7cc38f6593f822fe64b9cb60df117f326093f3254c79f32f9afc932fbc9ffe6513eb9a6098f1e7ef6389e57cf9116493438a07dbb6f9b1c264d9b83a249ef27d360a7cc9bc50dc924d8f8a866c30ce7cd4b36da84d19f25ad0fe6c93ea0a63b0d6f8a4dadd8a2a7ef61adc94b15b8f69ffde4fe19ace81fafbd52512a4db2b251ed6f3a6291e44a999bd12cae3f264126119f5a3b4ad4f87573ff31843a4dab573936c31db7e41f8ce6c15169586f6e31ccc3e3afbc1306c2662558fa88db8f34eb49fb72595)
(k 9 17 0x27a8f9b256659add7f9a3d97f373a53aff04a759a6ea41383d70c67366d963871e6c94e3cca73309f0eac478329d36ad2acd4936647b0c53c89396ea7247f594e3bb647a9f7782e3311cb2f6832469eccac0b0d6ad1e4daacccdb830f103a47a8f635276ef26f6f0c4ef7b1655a4e0bab4ceccdf7cb75e93eb7cd1d47f524fe0849ab156a7ddf3e4a115b3336a7db20c9767be865eae461cfa6f349f5baff049fa927d073a2f12a4c3cdad30dec130df0e6415cbdea5598a47dcaf7649f32f0e74c35598b7f9a539577e4c355879569bbfc11ea07a8187896ead55e190c0f83df4f2542e618799879f1e6da0c5fb5641e79a91e332b53a6a238fc6a0e4d8fb09369d1563b47e8b31527416fc82afbc9b0d2cc5cab3f26c8302bd9576e6a138fc9b54e4c79b86a1306c7e6e0d8f86a1f078acc83c3371ec4efc87cd7e6f498ab7588736655b0d7c6b7f99fbd6efbcbd1f126f16fd24ab4f80c9f55df906c72248d6fcde90e5364ddbff329ca78d4daddf78f635bf316a53c292ac9556b0ff323c960e9fbef54a1e397a20f7d7b4aca1668c2151294e7c4a7359d286f7f798e6393decb9b315c7e5c99b0e9c338f31c0e4f21d5e2866059a3fccfbd24c5d9034538e4784cad276da7c96dc5f8a49c963f182991327d665667361595a02628998b8e62af496a6ec2512c4614e3839368f29d1e4a539ed1e6226678d47e55accab47d6883df2b586dff996e8f1a81e75a0a59a3ff9bef07e3b40e612513a9b3fbf0942e35a93723cab53937b655e39fa18612754e9b7dea95f938f613c78d86a170f4fd3))
(br 133
(k 9 15 0x699a6c25108d2a293923c9b3723f4c868225a7c3714a191e822ad9ca7432ad366e7e55a7c673f34919fbd22d3032bd58afe22b5931da4a729f1da6839607c6c13a7296d4077f108cacabc5591c886d3b26a2782f2119c9584231f59a87e52064fc856425089a20fe59a2463f355115a9e159f92ac5bd3901fad690dcfc0512de859ef8f8af2d0434070769b8ac294f15a3e960993cec21014a4d1110f8816b584370846a8617a795a8ed23da3cab07df7ec9b6d3230d4ad5ce3b4f2cfd37aa2568ce7ebd19c8ce453da84c1fc7412d14423d6b498e672ad3e0e18545f79a72c55839a4597dfb203433a74fb39a6318cead366e659594a5a9ca19f94e03544ae3fc719f4c86463a4faac21430ab214327d367ec26913c8669350146abd2b50c350e9f95ce42d4d47f5634cd9571e9f4115)
(br 85
(br 141
(k 8 15 0x1b90786bb20eccab1ef0f1c49bf1247e38e37af02661ddb2524c3ad1ad38679f30e9c8330e9d8cacb3529966394ebdcb3e68231ecccba7dd32df8863e59a835491d2d44a83a29516a9343fbc490c6c3cba730cc321e3cf8c665cfd78ce24c1a9d3f668e309575a5681f966a2eebdef4ccb56acc24e1acc1fa4ddb4e9c4927bd95e371246a87576e19bfbcbbc958992bbc33f792b92fc524c77b054d21246e0a1bab588d225c9ad124561ba794e2643b79b)
(k 9 16 0x1f30dd6f565bd78ce119a48fd957fef5bcf883320e45e2ce33a1da8738213ce40bb2d3c868eb7c704a5612a3d79869ea5f1158e98e152bcd47eeafb5129c8a21f90d8443252f46e73a613f4d76afb78f1249eac26699aafb53999184b2005f78627b4f88c2249f10510c7e1f7af350fb81fc739588dc54af2092cd8720d9f10e4540a7f30c82e2482904e6d420da92d0d687e9b2bcd900cfa6c5beccc9a8d9991bb336a50abc0a1dad609c8562129ed48f34c6eb49b5bdc8ddb52ad7ad3a764273282ea158dc2f5ba796e86016b51c6eec8d14721b49a8372187cf7b7f9ae70ac018fa38fc963b42b3b13c3c4b253911cce33e9adc08da808ce1911c7f1c111a898b5ad25512ec132b0fc1ffbc4f1be987f6e1fcdac82e43014dd3d43505e7a9596a02d5907666fd3abd8c0aff32ad4ebb1da6c8d5f7826a2259b0d4c357bed1eb1f68460a2f3919d5e4b6e5a84267b32cd36b7c719c4b5e8e932a118344a0e91c1c490e8987e415d8835e560a51c463f1154f29cc2865ba9cbb0f53355ebbbe2ab490a55a734212472b3a72bd4e363d8e4dc5da49ecd9c15be1ca86e6c8396f42219f8a1c3308acd89e672ded5827ef5bdd8f6adaf99a5))
(br 81
(k 9 14 0xe44f1e20def2ad229f1d33d561f9455f1e166be7c238cebe6eb45d97ab7ab2f5735e1bad41daf5dd6c7886238ad044139a119c288bd797c6ee7cb933d92a92bf4d775b36ea208b2c51d2fa86af43710c5d7774f5a2c8821a3f11d56cf9a6be65bde8821a618deb6845f1bb9ba50213d74e1c8ed12777847af1b3088623d78d36a1c99ef8def0bc4c3a66990ed4179fdd89223ef72c85cd569cdd7d69a623ced64ddead510ad76922eef6bf595a3705392ad86f4631655c6713a58bda7269b09f85e598beed2434bb64abc7df6a62976b549bee5adf32d405afad1d9519c3f53964d46307cba5bbc9c2bd799c8606bde158dc7eb5e361eb4d8aa087e53abc071b3537794a37aa48866b4a501d043544370dc827e2b5bb48291ba47c87b9f7ccb1ec8e9b1ea0791d9c01806631ea2bcefaf33ef8394e9b106375e432b29c07d3b18c76e9bbb499d)
(br 77
(k 9 14 0xc82a866083e9bad08c7fba56a6f4544372195b36b23f48ac67315d2218aff28ce3bc1919cc6f582a03158fa08625f3189337e6f2819a74c86ef586e1a53ac43f2bf0d6260d5c78363157cd86eaf9919c47af9fad2ad3621cf8921b4cdeb27d327bc4da48fc1f410da51647e410fc64510e6ac51db910fdb2af9f123bebb57ccda9a9622b98eed66af0ac4e31c309251b3126ec56b45441fbc549276a0d7bd98abb34d774a31f2da63d89cd35e377fbc5924e49b249348c70e9c3131c0937491a99a435d9ae7e38e069f8d7e298a6719d04497e2107f2a44d7f781a35d3146a6ac412186a4c8d504b5d13f1fde339675e8e104d6a67c2b325ec3f28a49575b373a568d33f01d1cd26a238fc3f4339085b234abd1d8466b4c9bbb3119d76465a9760e2b3f19cc55a9884c991faf512f998cbe2c93f9816f2ec94e049b85e3666a44c7697c60499c690506cbef2e283b43e0ef7d9b5ebb391b21cff9fca2f8c8be9244ce51d17eb3d62f99f53f59f7d28371da1f3da0ed2955a6e2afb43e66f9ed324fa9937c4c3159d4995)
(br 89
(k 9 17 0x29d361f3991643f8f2be66d4c53f78f1264bcd59b950d32a62a95d4d12be553f6a34ad447d79a656f8def26d32538e52299b50fcd32a53a653632e9c191b4cba96e62c8a66d41b0ed0674656f594ab50f893f6a17ca988a2cb2327d2ad37bf74c50e46c3f6d36108c7ed531c54f89826386c611324df126754f787ac36993d21c9a4691a6f8df76a8053915b506d320ae451e9f2acf991892620c96a86373f03f8e495a8dda41b1b9363e1c9d456bca948922b599cbbca4d807210f88c23578c4f58323b69c5f11da3d76a65abcd357ca8b2518f4db0815b532eec3130d7cc80e19105963e377acc71c82b5e6186ea41f1887695e3657b088e6f36698375e639fc799610d7cc882b10fce646f4d6922be668b05737c409dd833af9f31c511fd787ed31e0f8fe6c3929f1646b4bb32d5f5add3143fdd910837c42bdd9f07e6e94d91c8d93b59064ce373f13d2c5bfe7054e5265434b3146ad3e30cd9a661b4e9c4f8f5d730edcc4bf559fbcc469d59f3232ac0733ddb1cc7432ad6e6e7e61892517b18ffbcd7b761d384969d39a7ae54e3adeac04cf8b3952b7c73f7ddcfe58c56985633fde3f7b03c4dd8ec654a6eacb563e1891479f0cd376f5e1388c233ef0f2dd362a23b4d3607a783851a73f7aad9cd7d32ad878e3d4913556e827f3512cff12fd6e0d8cebcac2b0fca23cf7dcea65df16a9569b15dfd99d)
(k 8 13 0x8404ca8334211149c81f8f07d7a4253a4411132b4117b4ad444fd691f7a10a392ccb4e94e21dd07d8e131bd683e71f7a824fa551e175123c42b20a53a640f8f06c665650af48437590bd46f7805a10895a174b044fc370fac86211510d0fd5a2f584844f0f5b0988bda11212b4bc6fad6b41421432f69f9bbc1aae7256834053d25ed569a2059dff215d2a481b4c986f683bfe6029cd698b7a278c6f787e311dcea88862f693e0b5a5ed431f9c91e5ed1f399335337bc3f9d2f9bfa886f4b506ef58ce3bc419ca6c7eb504c35a817addde0d517515)))))))
(br 111
(br 156
(k 9 16 0xdc3c44fc312f4c372308c5e268e8ce5a861c8b5560bbd8864f0f1348a3b4cb1248cd216a68088a2d0dead0e21878549888cd28a4d270b832c55e9d2653a1fa661c3f8f18a9f3f6a6e9f48f13476f991ffbca51a63c6713cce281decfa62193c1de4f6f562a08cc452918547ecb010d4343f2507ecf5e058620b8301e62155e8ef01a4e469e1f8b39f1708d9c9fb70043fab0fe7d1e4f3bc8727d663ccc759bd97fb6059061e27c32b12c4ba70bc462b8727edc355b9389a88a2451f88a229f8681d953107f3e69ca9290622b38c49b25af17894ec95acf906c9db29d93664a87f561fdab271d0cb52d55bfbcddc56989a990114ef61e569eea4c956cd992991f7a8db898f616acd0c7de8a0a895367e6e57932c1bf6484a35075f7936c7bd05ebd44bf648e564c7431f959981321cf9972268afc9f7d3527d9a54a6f149bbd4d0f69a62a5b9253424bd8e936b52d18ba228bef5fa6cd6743d97e9b352dcb6744315c38265eb3a529)
(br 150
(k 9 15 0x13c964d05c6e8a278d40e259193e4b2f158464d1bbda1284a11aebb72b49a1ed25a906c0d2d0d494e4179b03507231788c44a62aa41cbc2f1073b1d08cf94248ee38362e0196a6cad446726c1c9da6e0b93af654a3eac079f0dc6e0c2d5383a0e168ac5d442c831682db51f545ec5d24bab02e969db2625a4c93b5174975d5818c3c72a4dc9b071b1f073269f1246c47a0edc93fde23cff4d8b6a07e3bf143fb72f45a724aa766c490bd149a3b5655a6efc11db93e2d2b0ac74959b511507f22930fc5ab8aa95bcf8d405549936e2d26c5a6a249ec76749b6684f1f21fc520edd34515b96f574a525f8baeac4d830b4a25fa2b389aa71f59cc45daa700c3bc3ace4a4f8cbc76dd59576ad31f46392861ecbdf1c7ba726c5c7c451fb7789ac51ea5bb0f1c9b22ed9a6ddf666e325069a26ac96e9b0ba896a7e56660d92c21b3a6597564db4f6c0186f7caac1eb86498061bdf3b6ba421274bd59daa55e0833510cff7af6b445995e20eb1986615510ac4a1261ad44983648d81ea5eacec165d59b3333e08a6e3b9307c560612a595693418de782a59a4c1c922adfaa6c94567e27c5c351b1346a424da0c4d9f6d8a93e9b25b747)
(br 162
(k 9 16 0x11ab10f6a7cab6c83b672a4faac513e6256ad1ebc69454a547a9c8c55c691a27cd5448f4a46d6e58471490c45339f02a058d0841a359507a8ce7eac29116343595a73f0c58d0922a3595ab0369ef4432fca4a246a5434d5a252a0afa19eac5e32a23be8e91a7d234a34a5a5595a2ce2cd992c59f2b4a31e0494655349f23aac9fbf26d3ea26a0fd56160999ccc118986a2f075127d1d1704292c966ab1510c8e3a1b9251e02d687f969a2fe7cd965d382acbab2aecdf45fa68fde47a529e5774b17d07e665ca8d69569bbd35910e44f948293e8d1265454288f9c79630e44d59733ea720d3e8fad2d0548f232b72c7449254d22a4790c8c15224dc867e52e5a293e2547a91922d2cb01c867e55de9ada97e3509796bd13c7e29af62695867ab599ab4e7f1a1a8b35e2feaf63ee58fc5ba0f8bda6c694ebd2b19d6a178c1d986acba71dfde0ac4e359f599874e1ad5a384d136cdec8d3f21d566ba62acfcad4d07ff9c49152b535789fbdfcc9b962880e3a69a69a66a7cc49695ee281faf64496c97b608d2c9ad9b2359256b25ecc99b375a70e568bc87576f3a2accbbde1f82be9aa6cbe9973a3a4f99627c54d15bfd43f3e646ec88633cb452acb59f3061cad5ac795b362972c7ebd9d35a9)
(br 147
(k 8 12 0x23bde4f82a3449d6a29566bc189fcbc52cc9f1321ed9a8ad9323764bf4fa3f2c741a9880a7e6dc983a288fcd48d53a2e5cf700afa6ca747419d680a1dc54524cad47a9544233f351279e4fa9f2db60f1bf23f5ccf5386257869fbd4210e8b551238fcd4330ccfcc5d935d1f968a65b6cb75f8f1324512bc327d7f069e1164c831b1349c7e268fcccdc834f8fb9286bcc5121df40f13f8d4e8ad352fc958a054d2d48a6ea693efa1489e353c352296e458d439e20297bd0efa2348d7de1b82d687cd97128a3ea347d229b928428f1d33c4690db8fc378f4d13c263304c661f93c4eb9465a3946f3af52d5229d8323d3b8a0fe45368fdb35d3)
(br 141
(k 8 14 0x2b56a1ae185a35228785e36a0aa28e88a0e8b33f7e5ed3c6805292ad7e6a8e5988a2309c55788467cca743966bc54b96bdc511cdd61ce3dcb5115ed56bc43509d2db8c35989c8f3e5ec393e3343db8060f1f8cc4d272d4b69c0a9f91d9cacb724d976a5a978956474ddf9374e61a9f5c7a94eb729c5123dbff720d26c9493154e49dbdaaf309c9f474688a35c54def54f08d64db84f4e59ebaf324c7ece6e4faccabcb2ad7c9aeb361957964fdea5bacc33a74dcf14307cad1715a6e7e5984d13b77b2dc934da4506168294906875b866297f23dbf31917bca466835935d3)
(br 159
(k 8 14 0x10659a7ed4474191a4741ec8355114a0c8e9202a940f3522daa78452dc6d1c9b292fd36666e5fb3c9b2399247be65ea951bb255a9cdc139a8568d2d2f6a2daa78f515620ece54747d23694b459a883a6649acd1d149547a7cd44a8e95aa52d2553e6a178a88ad7de6656a9d1d157995a7d234b4ad4a9a98a472b635147ab389a7d134145126ca97e3327d1cd4b53e8b4332b51d14934f9ab388d2d2348e9a4fa4cd4ad23a35153c294192a8e2ce7e3445c9439e253a6c76272b76d666d86a52a2b386a8f58acc4719d399f364dd289df324d1e22d8acc934ad383ce6e7898a53ac5672a4d946976419a3514a5478fcb4954799ed77b1d15b268f07c672a6b6a11c3f33451147e5a478fd341b3537d3)
(br 153
(br 168
(k 7 12 0x49926a7be644ff508b275a49ea96611a1fcf9359d68263741a1edc5c289931b5aab48a95ec5ccaa947defedfd428c9886462198d6b563c934394e8f3736d0cfc67d686627a729e1c3f33ca8d23f0e5448722138a427158f35)
(br 96
(k 6 9 0x448fc833e62b6ad7895796366ac3f62d99579646a7f0c33d585b3e9fbd459a961d4e619b6bc4673ebcc872350e3f234ce9c1529ff791d1b3e4fdbcf1)
(k 9 18 0x14ebf296dccb5e897aeb7be65fb44951e241acf5cfb91ac55bec8f6934187897a68ed967af7ccb3499663c4fb96ecb6b878ecce9078aad3e7f30f1b31da3f34f8fa228ec741ffbc5e38a19c68a36e47132cd2659eb92a931e253a7e79cef175b77a7c76b31788fc1c4523988a23e4c87e7255b0ff788b1a22b2f148e6b9788c35e2d7070fc8e62598f8ed1f62297ffbc938d6293e8e262cc2bb259af11183c5667e22c991f973bf7a93211f3c33db93078966dbfea7e4fa9c1e293b73e608b279e49d5afcabb75e26d91b4f973dcdde3b30e7c110f91ecca727d4f8a61afe356e471873e0efb31da3ec9332eccbc602b779294eb31f27d4e0f38e7b926a729d3ffbc9f53e28771a28916dc45471324c3c49f49d9b2e77af32546a56b445e9a9f48b7cce41acf92b4e8e4991495d95efef2fd4f8a5694ec3036495a8b1a255fc94e9fbe65e36f3c49355926abbd0d45bb25fa7f3413c9b2ef983962ec88f2649af165ef524c278f0a48f159f53cf108d0649a7d6e266ba9c1e2230d47693e26ce349e90d677ef530d7ea727f5c7ee53af7f7a358a7a43522cef1ea2289c2a499e905677cf13e25fa7c1e2c31da49a3d063eca74fcf120d7a2364c2abd349f13d25f82e3b4a7478f55d60a91c15419acef5e606b5b268f32eac3916d38f802d69c827ad2b6651c95c511c2a29b7314f054ad4a9f109c764fa9d79cef254c48f2b69c7c151b26aa253a384a2d3f6720c528a82a633e1ac797b4e9e56164b415451f84593115789267f3dc0aa28ff7a956a71ef7a88e629e569870611f3c19d691b2b6e1adfc9a3c3f19d3af337)))
(k 8 14 0x8d49b2cad4a98b4a3d48d356b435a5dea12b142aa52f5966a952adf4f8956b32ae34ada52ae573402c6a54477dd9254fa3e91ed75faeb2e57efd4a70a97abf35671ea35ded1e99254face3e9367784d931fdea9e559566a2af7aa7a18875393e87079de468694eb31f14f1a5fa3eb4a795671f4bf538fa791a9f439e25fa94a57b02ace433f07cd669bcf3169c8d59eb8f77f5a62b2cb332eaf5ccb871449b7e419473cd4b98fd3))))))))
(br 102
(br 135
(k 8 15 0x148e40c55e2ea20a2589c1f492bc5f9187c4f4e62a74130bdefb51f7cc80f495eb05c4e7bca544558fa3504d4370f85cab03156723620ce43cbda1f7e911cf797eab31272645211a4ead0602c690a686a18d1d064a8f81e52922589d648d10a6956296913b4e1b0d45652ddea24a4e97e55a889c27a5164935a24ce9a81b4723c92520fcca689247eef2ac6c4d37950c53eaf26be956bf3389a21ad1ac68a82719e4c99ab472d431ab1509b26018d6ac7c95158d42b8f5175)
(br 141
(br 87
(k 7 10 0x1753957ae5b9d4dd64d352dd32419ace92dd4fbb764bf0169dae5bb5d4ebcc9d21711c7a8c6575e228a42a07cfdbb4907c2a5bbd88b32028b45ca70a958194507d04d6d408a384e1629014ea2a6e0798c9f6bbd89f17b71442a0a8689a2f5a3525)
(k 9 17 0xa292680bdef08c24837dea263352ad360d81cce55d68ab05c90d4573e8e5ef07a8817638301d36525a02883052ddf794a286e319a9367c20284cf986ebacb4130d8de540f45150125a410891a5257ab4090a9265929b71716482292b1149b3226812073ef511647c7de4501d44a4d4f78c63dc68635146ff1164358dfd228d487d169322aa25fc196f425fc6ff71277fbd4410d4822d51058822a09d450627b2144d45167115ec46cf9ec67831302a823f79aa886a52b971c28854d47629dda5f8a429ab0b453420d58e0d2409a0cea2a6e1a5394e4dc99af565591df89269fd52ad4f9692209259c271baecbb65af1285969baf2ae7c9f5debbd91aab22482a218d251c1b0794db952078fbc5524b224aa42aa22494426b4091443c510311c9cd494a12f15f9421565b4edc832657887bcbc72da656a646b7e238d4bf14ef826ce0be9dbc984167115ec25491166475229ad592661b2c03ab1ea11f2d87bd451468a57986a158a91a3529c79f0ac4e238a72c218396e4756d3a709cabc75fa9c9da93b79b19))
(br 150
(k 9 14 0x1cba8a241159682e8a31c2ea26a0a8a40f9eb05c151f3944d68511b2f6a6c7cbd168aca942ab41806508d8f85a529a0f96aab991b85a526a0483e72158e4b49f1b7d0e45d69b5106c421662adca49b1545491449a5089906ab28e388a5bd5afd0651d902c526e5589b063a8f8a44fba91546a41f0d48aa21ed02c3e7263831152b561ca6efd244b1698f5649df86a7d22a8e08689a512298b923a9344745cd1448ffc4ad3e9568b52319ec630d96e47fe253d4deb9e202f8a8a0fa690623951edf524cd20d26fa208d5d4994f9ec369a55caec8ea4ca54546908d44951518c7d925a1c91c47b745054d6d4172d5422a29373108a2602ce4a5a94da58161d8ac263ac4552a5bd91e074db183bc0e3711c0e2e0a64d57bbca71f1b17587205ce685562a1c8f8957ea17510325)
(k 9 17 0xea2b4b423350d455445c96816bf272851a5e4c94a2872178d544569cba8a1dde29410e5422945250545e26654bde6aa22397b77405dcdef2673405ad16a281de0f45168d504c4354f86b2a7d078a0d149f24d1c9fc501f276ebcc9f4a9f4ad459e25b84a8a352de54fbbe923a8c49552a495a313a9f41400a891e3949350472d931f78bc520ecb2b45262148c95a928b826588c45b5114fa22a848dabcd608c91a0a67ca1abcd0d1146ab749c71428a1691434276c1956164c8a8a514751a88b2a2d512845282620ef11a48ab0f0adecc32725bb2f405692f4b70552a097b4691f3be66592533ba5090734b90c8937c401bde5090434a165e6e28cf01132328e830460aa35a008369401068a2012fc6684465becc6a28390683f7bd2450cfa9c9f32e660d15f4992660c528d0e45ef45290fa496a56af58094aad0d3156a62a20ca34511f413524d5649aac14834f87cd44717f5b065085a28220b98942110d2b46545d417148ac21b72872c39084d6b4ab8f192a1be614a867893eb74780933b237310d4bf50a0ce4ab50a94852401858a43ebf31e0cd75bb1eac3534751d684d246a0d3483bb23c2e9b0d2f7bd48f9e247dd81edee010768ba6d798f68f23eedfaaeb2843526c9b7488b9649a3d75836dee1a885fa85cad9b1cfa62b4046949c686f561181d441713c189a521a2893f063e9435a8fdea14a0e7895a9b47e993e9bbb310d54e9b478f81eab4325a9))))
(br 135
(br 96
(k 8 15 0x2efef54d58a70f32e7d1d1a25734ab119f3093567e5a95b56bc4ab53e5cf72358a4691c64dde292b2ac960e236ad679bbd45e254eb96a8d0a51e7c5ae784bb5cb8f4d83da3f67c6996331fdad3cf12ac7e8707dd767d599f1e9bcd0b34eab4d8bb1e55a3d7c8cbabcd1921c31d59bcecf5d9e2cd3ff129cfa23e7d4e98ad0d15b566ea709356fa268e447492ac24d5befe9cd34d062f77f33ed597c435b511e9c8f293e9f70a54eb5fe255e6838d2dde199b815ab0d0d4a4ab7d1911a352906a9cfa56076d54a53ad4d4eb538e02ead06649bbead1cab09b567dc1ad58bc51ff88396a830a46663c92b0eb56831f726a6bc5d1f90e1f978a7c56d41c808ea250b264fa8f15ab27689675c9266d48fab2921db66da1d1fa60f363d584a5dc91d42a35b533bb)
(br 99
(k 9 16 0xa58cab8317b86a76db31c982e0aa4d5dae0aa3a9ecc830fd0f7ea747a6cacb35f81bb51f058c68e1a9495606ead346a41ace5463076ce7454dca759a6c2a4ef26e74fa522f18327d4eb34714f269b24cc64bb308ca7b32b1f9e21f4f58fafb57bca50f8a416150d43ff780e59aff34b353ef8640a8f5076ff10a77c32fdc3d635be62efef472cd2a4fa554a4a59be8df5135c51061f7d08cd4e431415f4511c9ad4b3816470af663e2f1131445d52a392a2a15c54371aa38723551dffd20a87c291afef32d56c60a9263e1f4f6a8e2a6c9318d7895cb39f470720c4d2901c2ea20585c211483b7684c6337473de23944dcfbdc1b9b2c88f62172b3257e41bed4d79aa318fed43db4a1f82863370fca4541ba39375a0ae8ae8ab4187c03471d06856239b8aca86ebf0e6ac9f1c9566e8e1f15293b714a534ab27c72a21cabc7c3f4729c561f8e91d5252fa62af696a2a5a9ed563e0d9f54e7efb5512f5365259a7cb1ab2b57b9e8e6b8e318e47dbda1baac2c6d9b86a9d314c6d4231bd58a89d1d29c4b8a55ad4d453ad7f7b15f54462a681e4a1ed07885f43da0f3529bb)
(br 90
(k 9 14 0x139a842054d6356aba7523429251a9d44a80926338d12a3a16128aae9f95a0d9a9064a14883558a674ad5ac68e8466a7e009c83e76b23eb0a87c9b034540a9ef068ece83a313141421290fc2c5d04e3c549d1f7507c2a4a0747c2a6a06894bf598a84b7a4da9d7e56a9d7ed79337d7f7a59af1d334d560aaf15ee3c6a08b33aff52a4f887c3f1de0ebb9152d3b3275bf763dd797b8f0606c2a020a84ef656869c8c13f2e8347415148538f36128d6a6ac83579be1357cc9361f5d1bf06498faaeb43f15e0df83a410f6948c11d149662a0254aecc47b1fa3c972412b167787cab3d9f11ec6b3a2acf8b146b826f974df7b0b82a6ba65e51f10f7fbc11052ebed1ed3602599577e7bf1e353467c984db30566c9da070d5a6af7c1b2749a31d5acf5cab5e2a70549b9e0ddfe98ba55619e4cddf56bc4930de7d79664db184efb37bcf19cba35abc747)
(k 9 14 0x640219a383d668809f8121b05a392866420654eb547004fc331f9562947753507c2547392d4728d0642a25ad0320d1d064d57505c55c83611d3ca98a53c6a74a47debd6250977c7dedf0d00ffa42b011283d4369c255cda87aca4d544252d54e29069a91a25390d4560aa9c641562a749d569aa5434fc15da957a655c69dac821472d6a5a61088e1f15deb2f7bed0a465d4052f58add4059d1d03f4e4ea9434d40d1488ed3dde4a8259ad4835ae7843a6976653cd6a4fbedf9b65cee91c1319df8a36b4e47a9c152e9f45d3ebfb19174fb9a5a9d4fb523da3c8f3ee68a229071746a32136b4ba7b47d489e988e0e96a153f5d1825ae2ba8c9a79512b4e5cda9aa887ac1d267758aea3541670d22a4729cae477ea2b91e76a6c57238b8ae4705c171f9f79de28acc7cf79961e20f19fa558788ed1456a57d3178898a2291a4428e3d428b1a6c1510a3b14fb8395a64ba9f6a4dce8320c8f625fcd99247172baf20d5662b2475333160c9dab9904a262b066563183cefc160ea20fc1eae9cbf17a95e2e1ad389d4496fa0a8ccc93ef0d6e5443541b5074ea3dbe899c54d18b7e9b3529bb31))))
(br 114
(br 156
(k 9 14 0x463f492094227451248a1181c45dde7e3b45d084210e9fa48273110cfd968a2e93abf568865e8a1c9149684048f4a88a624a928933a4a89c18ccc3872f68f27997e473f6a4ed2778779f8dc0ea29049c5e078623fdde2f1248a0e875600514dde2c939288245314ed08a84e1f8f112a8f27d33f7b6c1d12eef4fb1d0cd30750c3124da8a8ba0b4fd240d410dc62cc989b6270c7779fa2c186e55b1d0ccf63c187e462ac9f4e842c9d27d96b53f7ceaa45628514dc0456a29046ca85968b52264228a62a0ce868bdab30752c1d089fae93e2d076baa08221f7968781e4e4a82c99ad17453107eba1dac87de3bcdda0d3ef0b45253302a0212c4e020e2e914a59d0745b9a1a254722d1a91986992f4930d323a8b69cc5452548a44a54748f35b5312f542a54ead40b6d9fbe7d674e0ef074cd142b284624e0f33fdde4aa25483b9a2ad78abca9a1c52a58b7a4ca7c9fa1b52cc0f10a4be851a910542624f92ba8b59f350047deaf50a48b39f0ce642fa13127d424a8a2481a49128786a560a8e93cc6657a58d714bd50d486659b79d29)
(br 147
(k 9 17 0x5f814ab1d0ccd41d1098ab5311a87da5221284047de328e009426219432d40a310c46e6a2accc1e2163a7eba088a48d02ca50c93109b816499483a744fa76e597cc43260588684830523a213f086850c2d58a0ab9930ccfc1f3055efa1372345e21a4ca40ba107012d45ead2b61cc35fab58a62afca664c95fcf972ad8f30d5acb2f6b173e84c4b94681cc509eb64c3ef33310f983c779b71a9c1b7b0771ba67e1f8f397f4e46bdb4f2c3e67ee67d6d08c98656afe34c53758defc8dad044fbcbccc5f9f787404cd46ded2fd5a67062acfd5e2ff4d0742161a8a628640c82af7ba833dd65585816ba1fa9634341929d12eaa535634753769674740e8c95a1a0b9883a93272e4bcbd64e8c94a281daa70107baf9a3cc45ceeb47a9434d5445881e7accb3db8a1ebd52c41f31b50a44e0a0389350e2a755a3256b14c4079986a29bdd8e01c64c70d4552996939d1d0c54a4e8c9aa097ea10a43eab055a9065d0736a57e2a96f7942ab4182be8a2b521d3efa1fce8e97e1786e0c0e97a8842830b20d2662a842d7e528a2293aad513549)
(br 159
(k 9 15 0x1349846861141de7e6e1567e6e4aa1fe9df11433931189345174fcdc768a227d74fc3f232b112952d108a46a4faad7e0b1725a8e2f13f502a1ca514b20e9a68a3ef2d09c126aa20e24c2d470dda6a73f2550d74ad4aac83da4f82aea541b074574eea2d51264569986a7dead472b44ea229932ad3e46ec8fbe4c1c3ce930a69c337b3f24d4e6f33dcfa3f2d146428968228a4a8d44359076bf490c29074507e3a451f49a8b544040e9d544b20ef46a288e55add64dd68a6a333a41a4c5e8fcf1157fbcafc51ea5eb4308ccb1164d799263924d667fbe1183583fdec51c99693471ea3b4419f9062993275f788c64291aa241f2883e520b2b4fa350107fef0af952d0b4146a8e148768a35c5073152a6abe8c5055d0f8a554a5a55a3d173524471a93e49a7cfc86ba4a8d4951ea3e8d41c95cd4912a3a064740aea2d6b52a5a53a3cd5448f0442e664f8651c5f1ad66a88facd294531)
(br 150
(k 9 15 0x463301a660b1de3a944e4312d41aa24aa7454590b1d07209252b45a9222ab4c51c1ea370743413118823bc722e8e9268e229268e2385ff88f5311da20964a21645bfc4dea5c8e6f9bf56cde50edbbc3fd314416291ea05a1ee7074b22888eb7dce4b3a4182c2d62a886e2d4720ca21491c7a88e87b9c951f71483288e87e1b5ea38e6f2a48ba0a8b23bf14ab4adb88a72418a49d511d0d23cba229c92a3a49a551c95478662e50a550d638a054a32b6e639a4783d7420ac9a551ffa455d0a4d1e2ccaee70e4164711f7395aa13e88f2b9a921c83bff883bb2492556e41e295a3b9a1a2f16190651238eadc7bc59ddf054b205884779561da248a87f0628859fd57ac12523a1091445ab07de4c034edab5e212586257e29d33e8e0e0d9ed1e41afc349f3d83f510d9d05aa241312b)
(br 162
(k 8 12 0x2e57f3e62a7c4595a70559756469f6840a9ec473e8f0fe5441a117f3e10f152b5655d69574a2fd1459c5174acc539a10dcd284a11da0eddf196a2576a2591c1d1f1748a6e2e958960ed3def815512b0110496116356f9a16634a7c513ceacf76fbe1f904ac34415b88eb72372df7956032ce9cf67e21904ab1fa288ea22a2ad1423a2d3d08520ea8918cce8a247286ac8fd708c3c4a1c3056cc7698a4a957fbcab258ff14a13927d1c768f52acb3b74fa9d1e55ca88b42320fafef5bb14150fd1e543ed5d087f4e43c7ef852391751c1dfde50acc239f47e28bd95b7cd49)
(br 141
(k 9 15 0x126cc24d5e488a51c307c6b4abdfcb2cccbab2cd6aa7dd61f84a8249d12f42d4a1e53b0c68c1d99925292735b3566b966a7df7f1b51d1146a510f6c3df2f46a3d52420fe929c1c94b36f3107f587f4e326587a83c6fd4e3db36cccb932cc33cb9f5f259af4cbab17ad17b2cf0c4961ad49e7b357be5599727ae59aaccbc3a7192abcb61cffef472fc9f52928b226370fd3e61d3fef0bc6cd4e5fb0d973e8e565596252352ad3e3b21ac8d552df9aa1ad2e1ad57aa20745e1e3963ed0aa0efd1634053f783f1d190cf354aa235014a71929494330c90c741935590d4b34f86a3d41d1a9f7070fc963212ecd4e93df0babf6bd5acd269fcd49278894ab2483bc7c4fc19248aaf137c320c8d4541d058bc1f64c355c983a192ccbf2cc35fd0a281e068e82a27250779f68941a8a0c9aa0e2899135a894bf27d7882e788c33daf152af335d9652af31da1f8663dcab5e26ef0b0366e0b1da0db778164fb9f7c2508d441da539a3f927d7895616559b816479c62f103c8f38e79833151788de844793118ef284a21253a7e34ab469a8c93a44621b0e9cf6872bb7)
(k 9 14 0x499646e0e944a11f9bfe9114a2276a28fcdc768ea931b88a590d42d1337fd22287e93371dbfc41f264b45264ae49929450528a6a0881d45273147e5e6d9aa883a49a7cd5641c1fae83ab21f8d544ac13d0806b3931f8d193538fb4295fd21d9b7263f11472512f5040559fd3fc44122964591cff11f7ec8727b11942959e25989c3b59be7d302d0f7388a412ad67f4e681d510e5643f412b114822ebeb11c0105a2905f7a24451a9485a45590725284fdc0520dbb1464fef227147b53a38e41e2cb6bcf723c82bcc768825136c4fa622904add3fd205d447b45208edcd174a741224bdf72a247a9cb369bda286a28877e994e9f1d239b245c53ee288828ec5fe234d74bf510a517341c50ae8fbc6aa24fa3d04acc46ba385aa5b71f5bbfbcfde7dc5078978b2ca524d87fbccf4fe293f6ebcc7681e22665af72ae7c90e763d86ed1934ad992a0bb6e4c7fb9c1bdb9428e50a4ff79ba7dc5fd3be3ea94291a91e931d07c3ff787d4a9f12cc7c3bc6a8e209f4053ebd87ccfb4e23c507255fac7259a7cc34fdf347078af8fef1f52b8a4ca7c7b95b7cd49)))))))
(br 96
(k 9 17 0x1f425ad0867d1c453e88a210183374b5129168407ab27e0c2c4b0f69f8fa424382cc7ab452913b484c63ea59421e10b1eac7c1e64f159d7817b34b35c8eaf2cf1ccc63148cc0e79e2bb69db942d30d48262a2dae38b52cb1a7683e473b63e1c3802a93f7adca923cf9dde5baf706ffbd52470bedecc150b41cb3b763054527612d74dde7e35d30bc56fbbc3363054eeec191b914292298a1d0dfe60c8c692355ee2948e923f1abe88a75a9c718e921d8ff7cc723e58b33219dbd7d580b37794892991f4b0654a198f83252b25b92c4c090f8256309b1ccc0f16a3d6d385e4b0dd4e66558ccfc4b55a483706ae89692fc449228373323a35746baa6398ec93318fbbeacdde3747ad23593826ef0998cc946cf10dc527ef19c70feec47228a6bede6cc95a96a294711c171a5b82a41a357c8398a475be68adc523adc644719d488eb52bc72a56e0a8a41c2e47af17889356b5bb9f9d)
(br 147
(k 8 14 0x20a853a418e534a720e74bf5ad69a906fa53a1c4d538d4043541ee94f629b1867c48fad26f249d83df2b05c1b1f6847dc94730d560f1830b276a6c351751284a13d62b91c26079da23cd957620fe0c5ca4d729f6d6649a9c2fb941731af729f3cbf50ab8fd791ea10e4428e59a9d1e3e10948a15d20df49a349a9060b45df11d561094d79b9aa0517ea1c5327541db55d315664fdaa95f450e2a68af83452f69973a8f26d1cad1f3f7a888a4b2935c7314251c8fc2122ded3146a45018308d061bd5859fbc6a32c7695444f3134187b41e212326d42c6b329bb)
(k 9 17 0x61a0cabb32b54e53a76b778eeac56af112d07a24db3fde5aa0cdd41d989ab3a7c52d5266efab1eeccbf55accecb3559ab180a068a84a822f148d66c569fbd3d70e1c63b720dfbc6183a38ba48f6f3e5691c3bbf2ded5434e09967062feb426b78718d96b3a72ce6f7cac2b91c7c575b898a20bfd20f70f127f2cbf9ee6591d36639de5aaac3f65920d563a1df8a0da3a6ca761b18f52d48e0fdbde283f362f796b1ef8382e4711c1de239ee0a8a41b471ea0e0a83a63079de2392c83bf2262ad7b956bc4ae3f9a18f7785a3f7d07c6c11abadca4aebc4d9491cb34ddf83e29a76b94231c18b7b307d8e4d4e0d98e6cb30e91c9359db93b66c150547d8eaf7c9e61f05463df07054aebcdc1e283078acc04ab0de0f148e9b29c4637630d4f6418ea6c4f1c30f159a39561e28359e28463f1bb19f70bc8e4d9ec7cb5419062f5ab0107c533620cd47d2fc53fa906ab3547054823f63071ea2581b47258a45e55a0cd41c43b18951db3623a6ca49b2f2d5566a3e55a0c834d906c60e6fbe11c61cd8f9681f9b5b88b8a5e1f15b92c9b1f290463f07446c7564191decdf34230ef1a896231a8985a83054d47c230ef2ccc73dc633d9874e3b483133719143865bbd81e6b3573d98d874e5ac393c4bf1e6118f161cf93ec530c6ec706578e1193b4f626598ecdc5e2a76487ec38308d07562f1b51d079852f650e19580e2b0f06e3b42d010246a3ef1185cb544375586ef8579c7e16928ab18cd3347da75e253e5abd7aa2539ed92523dd098e23284deacc75598ec6599fc1e296a7b18e847b4f305a88c60ef319bd5db8261504d4413299bbb))))))))))))⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem bundle1 :
    ClosedState 0 238 (0x200000000000000000000000000080084000000000000000000000000001, 0x3f00000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000000080044000000000000000000000000001, 0x7f80000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000000080024000000000000000000000000001, 0xffc0000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000000080014000000000000000000000000001, 0x1ffe0000000000000000000000000000) ∧
    ClosedState 0 238 (0x20000000000000000000000000008000c000000000000000000000000001, 0x3fff0000000000000000000000000000) :=
  ⟨(br 129
(br 155
(br 97
(k 7 12 0x3f75d9368f3ea5da4f7487b526d277e4de4886931db24a554a6efc56c9823536a3e58abccd12d263a5987e9987fbc6a9f52fbe4863bb3621dbcb85aad589920f3936c8251dbbbee2a4faa08a91ddde49ac56fb6b65985a2719c464c4d8eb081b93b14726c4ab711d5ab79336c63620c74c259bbb29)
(br 81
(k 9 19 0x74412bc6c596a6518d1b6632d8c988d8b1e4671e2c8cafb4c3275e148ac936ef2c8fb4f23a8259984fc6e3281365bd02d74dde5a8632df3b64c2014f97334b1bd364b6542d0bcbd3b1592e529608634528246a2c1132868023e9e169bbc6c1a5e94a1822410bca4fe6c7ef8d235745a1f92c827de0165a90f6afa865bd2bd6149ebbee1eb628bcc36ca6a94c684bbee6cc68689b548a7152b7a26cf9a548213cf9bef1f7b2969f7074b24d988525629c525e314f0a4dc654d92659293b3778cafbc1b6efbda591e52652877bc5e974ec2134dfd984d501084c5529e1f6b298452068b229bd330751a762c8a4ac9b314b17461bda5da1d94091d235365ba6e9ca4fcfeebd2f6995f691a5dcdbc92e293154a1ff910c82208a6bc69c99fdc031b4e0e916df6529dbf1a6faed6e6c53be7194a70ea08fdf687e022cc74c4be62d61972d51b52fcc109f7b2936f2290784fa99474bee1a61a6c09a099c423e43ef4bfd21f8d25cfac5debda1f8d04c5e539f7a593642ca1894de9a8149eb1f99ac691a1a6cde8b246a08c43f291da5)
(br 89
(k 8 15 0x2591ca646fe93e724ef58f60e1992c521a5ed5ef06d1cbdeca5ed2f6bcbe7084522f696a344d3bcf48fbc237ac4bde98a118d169ef052338d3286a18364da188743331a6872e56acd1c9b2194b093bc437922d772e6524cf68e3f91ca4dcbda169f9ef697a444f49b20dbc89b7960a1deb06cc67b26cfbd0cd75320964f78821a3e2595a976512cb266568f8f68e62aed6252565ef0e8c2b5470f5b297a5efdd970f78f97a0d2931)
(br 85
(k 8 14 0x5bbb18682fe34504772656926657de5ed414aa19362da2e4c432ddd8414318d3ff310c59ad8c40d439310f3c5b21dd9f72fa91c433ee2f6aa64c7db9e4f3bb2fa91c6731a7fe7f9c9b5493695bb034a646fe9008c55326549268f9e2199ec36713cbcbe642bba71124d2a689fd4e8e530fbef69952a877bc004832643a550d9c7c47f4b9fcc3b4e0e9964c849726d2e221d4a8fe825e2d99a8777b234cf72a10f0c7fbb972ec52d10ef0d16009b94e4c4bb3ab45f4f624d90c21cd86e43971109e3f9b0fedca43b1d61)
(k 8 14 0x17af68f78fb484bd649def2907bef498b7b4c47ca4684819a187e9c93dde364f48764115deb10c577bc7bc6c9337211949711311f39e4934d9894ae87a4fb433238fc6eb20d87c1b2b0f26e3ed2b8f836b12b3d20387ef586e793de82539fd625233d0e8e06d1c1e6964da994b08fcc65bd210ae92f7bd4a6e8cbfcc653ee23fe70367a4bee7dd4b6225defbc61ff4c319fcfa9a7925feecb83b571f905e4f589625a3b08964729311d12cb21eb10d74110eb09097b4feea93c8b6653c9f73d63f32a7754a5ed21ff324cfbbed16cf265d916cf249c688a0926791fd367ac52998fc93436114ef793601112904c6e7f3308fe5390c4c44cc5fcd89efe522788f5ff365310d)))))
(br 137
(k 9 15 0xb10dd0e29cb81d5bbe65604d3e866eb5d6edc43ade281b5acbb18872b327156e3161cbb97314c5259f5b2dd768763db3f796ab72b275625a9ab1849633254c31dab250cfde68dbb156e1cc93c98e3c7925d0c65533f78b25612e2adcfe18974327c5bcb96b3e8636e5d2eeccf0ce1d3e56c786201975310d8cbb5b88b6a0e904238d968bf450692cf8771eb7a610d8c2fb76998ad38f34c8f4e12c9eeb7a66edb8868e17b8fd6f167cb52388e252b50cce1ecc3ea21ec95addfde2187441d3096dd94d35796eca0d8ec63db25da8f992d116ebcc3eb5e7efd33b19f3b477b60d467d3b5568d1d3b113efcbfaf1b25a382d472d7f796a41c50740da2938ec8f2dd3095fbc0d2db75b11d92d334c8ebbc43e994f8a53a38d843d30916c8e11d4e37a65a69adc5d16da8fdd6b5ffbcce4c5b278b61f4edef0b43e1bce86ebba70708245b73194e37c5159785bb12fc47b52f3d8c99a6c5bb0dc1f47a71b11d6220dd88245b33f78ce3747a7112cd6259a9de43e539981a41653f7ac4fde236a4af62ff74d36d99f7cc31ddbd2fc8ccb67906c54310a892611dddc50fa8225d92b293af2248c77754be267de865fe7ab2267b1c31dd34cf25bc531467989248a25bb116cf54db63893bb7afc4ad055bb8ad531dbb7bfbc67d982b8a59ea85a598b4fa9941e7bb7bb22e9760bcb6f885b5af2568a8920d2f4bfbde6bbba225976d1dde1293c65430d15c432d53027650fe5c677669d68d93abb45c99b)
(br 149
(br 151
(k 7 10 0xbe2df21d3a8fdea148b45dbf8e93ef249a38824996982bb31655e237f04df36f147b4731bf130cc5933e249916f8df966bb1853af62d8155b1b15d4e7d4e0487c4be6bdc6c432d8f31968e350548cb41b6393d30bd6522a23926499bbef32926525a619673e23c98e9263f45c9)
(br 141
(k 7 11 0xfe67e206e639fbd4fe6be267bf10c39667d9a38fd4c259aecdc2d7efc332ef8adaf1104410e8321b8ea28551c410a4823a208a4556f74c30c453825987c5bb27fcc5b16e4df8df87e29b790145a8e3fb0ccc14af73f7df161ade9986028ccc44dbf137d1c465a2388d14b226d96bc4163729c9)
(br 111
(k 7 13 0xec6c9de7e5ed1f84948c30488d3c09db0f8bc908f22931334d37e23f146e08fc7f78f233c92dd365b26cfca66da6d6e8652234b6763f24829682ef4b3326cfc861190c0a5a5990c4326cfef6814844f129310d16cc90d14a1afbd1414998a733dd346d44da99b68ef21fc664793bf351e5920cefede92bd8e2ef290cc12431a049ed0ecb65a1f88091fbac9451d)
(k 9 16 0xb649a38f286590fd48f65d13343dbbafcdfbd04b56ea487c4472c9077514310fdf276a4fb4594bb79086bf93c92d16c9231051fbd04347dec945be21f7904b4179682892411d10434fb88e531e50c1b2191ab30d412342a5388c752453539897b45bdd0cf2517f983a0486619988287f219492229310d0266669ed88f0e5da6de43754df9a8912964a2df107d26229052348dc9150f31abd66a1928652689a952621a3fbe4b4474fb81d470862afe23d3887765ed29c521a1d3136d1a795f9a91a35492f687517f99eb0836622a3882b23446a1a1d0b41afb4fb9364db4cf636659799669e1a193654a34bc9e2a943cf0b42d1abf92357e3dc0934cb59ebc4fde65469ef2fdb6c60ce8c989e410331a25906d4d43deca20a9cb4b31f8a797e2dace3504344157a2bf866792d99469bf1350cecc91d72cdddf1235fbc2dc9d9849968d97ac3a52454703aa6498c4345fc9aeca47923d3915f892691469aff3fce1790c7f3de3ed04a087e211de93de024437c57b7b4c4298a69fbda626ef590bc6243a1948928d2f5be341150242791c7e36498397b4bca4a93c9f6a0812150a42b79c7fbd2620a608fedf881fdf60b1f6ca717bc9265f1a936f05a20cfefb51f89e43e3cb38f263a64f893277e6a3cb24c9bd22d86e57793da299044757178a9b6bf024326a179496493418d1dc5))))
(br 152
(k 9 16 0x250cc42ba469689260ae88e8d2d01c5e7f066b637452759e876112cf263ba3a16c7e64927765acfa19680d2ee9cfcd30cc352cfca19055f79bbc450c94370bcfc8e58a9c9bcf43316513edb6114c7cf341e65fc69374baa5fb1cc6294774ec412c88c65d16d8a37249b179367f05bd0ba3719a99368d3f1fcc28e16a350c25318bc8697a24684a974b0544b253c8cd0d944b468877634f6e9c4322bf94a6d82854151d6108a155de0a8f31fceee94823344fc94435e988176107ec24a1f9e48e923c988283b251948e622224d744b250dc5e678fd6c8e17bca488e4b311d0bbc5b33054dd4ca749a1d7a8e26e34fc438aa18c20b99d4e4a434b29c526c97330f9a6d7e8e0cb297b4b15a94996f7952c10d1627d58aa509762a527f16fb8e85e9f187055219b46d4b412b3f447e2633f9e78ff1634295a91a433310e86b14712fa2cac518c6668a6ca57e31a6d951afc6f4bf238c233dde5aa94549711dfccf932d552224db0ed8fe31a19590e9f26d3fbcc935fcf161e2ee9a96ab1126976713c50e7c332d978f7ae49a5c0e965aaa56258bd97ea95a94f4ab15e25aa6e7cfaaef0cc335ee10af111c573e19db8664e2d4cc5bc524c868e2196c664b8d10cb76e9b5de629ec5e06a18acf68f30b7d99d0f9d48b647328a6c4c368da968764ea5cc58d31594524a4e94b4e2d996c4440d5a979f8fed334d6f62a911dbb8b0e53b14d553adff98569b2bf15f896e4762ecac6f504471d9269d20ad96a4eaf4ecc541250f991a0d151fd3606e8d784b8a5aaf5050c1294834ac3b2d91c25333759)
(br 158
(k 9 16 0x9d52aa4a554a282a491f91cc45b3256a5a245745d491a7625a3ba22a466371d93e8e3f2d0ecb631a6cfc94158dd4ca758a7936d73f2398b287e8b07c9b4f958fc8b2a47cf24fad8f68e3a920453c8d0dd94fc07c8c7524944dae8a62b8fd759add5eb29ba19ce94f7a0fdef0529c7e492398474c714934f93aa706df494e9fbda53a94445b1599893c5319ba99369324c67a66316b26ca498cc47a25aa7467a7dd24cd331988dc9b4999e2a7856635f50a7364899f4cc6fc47b5deb8a67b4d97b40c7b3331e282b8b319ec2531dd919f9229f27e4cb15385b0593d124d4fba3d8bbe4cc78a8e4da45820ed296bba8a52079ce95c932a4339e77b44de18cd262230e6d26fc4c349e29788b49829265fae5892658ded9e612ac54afc4932deb80e8e12634255b23e2cf94e9d671943e26568cf3355a6b152bf16b8575349926678b768249862d4c58a61e66e9f19b18d83265e6e8923f2f2975c14dd468c22b53910949245cb9866e2995cf88a53a7d4c538b6709fc5316f79821b7c4a95a96922a91f8d2eedd9a89b1f274760d9f9056c1b199053c350eb0c9f8b16eecdc9b45883865629cccaf0a6747bbd3b24cdcb75aa9514bda15412559)
(br 140
(k 9 20 0x11a9d237642510de443656eef90e2f7d56799e3fdb104be22e8f3214f99e96597e60d51c91333cbf121c7fb2469e7474c65106770cdd0ccf38b8e3445266970d7744b6510de7047e2079ce9beca59c933f44d5678635e7fbc0ea4985f893cdbe14af14705c4719ae84e9f921484ac3a645b28968b09484cf2f12f18725e7147e22bb2b458b835e1f8928bba216cf243df31d3258e32defbe23c8fc2b335d1041eac77929d8e67bb8a4b96c87c918efc50497591f9b1f14491890e53bb3a64886cad1628795ea5e7bb83761b2df8d19574df14eee2829ddc1186825d964a674fee651750e53936e279b04c9d92d3f998894fe61982844532488e623b8a2391493ba1f111cf38a62b65949f16eed8fba823c994c55dee9ad48fe6d9412c8b220e9998828e30d056c1a9e93ea629640d27895f8a4a8253adcd6342509567249e66db2cbbc912ef387a5820a357e219974fc4af2ee4e28123534c956460d392f76b7d1290861123ff312cae5db250e7996f9606df697662a92f9e494fb38a06c8621b0c96edf8b2976a710434bb650cb766bbb7a2ed521aecee87c482c10d43a12addd80529bd7e22789564dd6cadc3bbdd1a5)
(k 9 16 0x6e3f6524d768249ac847652357a49b28f9a094ab39664994c3bd4f8c6319963a5223a0d89634afc49314d869f11e4ec49361a44633fdeb06bcd32dd2e883549d48c34bba639a78217de9a658a5c537bca92d30474d3589871afc4d4c75b8db8dbd34cf2b7589a693b53e66a9a76232d871a47bd7e2825e96ef2129977ab763b0e34792349423c6968880896da8fd46b1a8258a347448c68747b7f2d6dc60c99ed1ca7444b9e48e45152f261c686a087e472096e1a45290cd6e52df32d57bfbc7945d49871a6a298fdef37646e190ed5c11ddd30cc1330952607a1cb91cbd5f50974405ddb55924cc310f76a469b75f9aa4b7d11fdbbb36a6c8cbd3be234e7cb4531db112c3cd7625e59ed877a1f75f158b6705969c2549926595d094935d291b260e7eb8251d03bc943a83fbc350d50ca70e105ee75e4d92099f3c413af1249f41fde0f310f2d2c2917b447da832633e18db2e949046735538d1276a10e4f4c4b29c6998338e93b43683262f11bbda38a6c3469a66668a3993625dcf8b6bb174cea44b2f137c3e3871a31a4f25a75f1e21917be25e990f76c70873c45325e9b1d76fcc355ea34911dd11e48245a1c97645d6ee090e20b34ba128ec9d88ba1d2f4d47f35d23c7e3a7f353de9297a83525394e209fcc943b5316668fc424cd3f11e6630c73e4ebc00a797bc52860c904dc2ec557421025748bcdbda1d3134d6253ff32d577a2009491a8200bf1259f65c5)))))))
(br 141
(br 149
(br 77
(k 7 12 0x16d7e20bcdf11bef25a2d9ed16c02291ed11c46292d050047a4413ce3382eb61c8a5e4f6e29ba16d24d35d988b67941be23c8a6627b4370f99c375b2d950477da06a0ee8377da493158724472d8b661c50105c32528a11404d319cc28e4390456b7ba2ed36875b2916cc393aa2399c075b1f6bc8fe1cad9ef0075db3a28a65a020b87279533137786c93372ad4c5b454915)
(br 101
(k 7 14 0x1687b45a52009e41430804b4c35d1841194bc9ed0042d7950829f11f687bd3c863ed009b9920161451e4bb372fd144f1e5faa98438872742d73f1239f11f8b24fb9bbc8e7cf7ca12ac8e7ccab239f122e18a81a5591c543e27e2f21e4541b932a2086e61009480a1249accdf24a99fcd6600bf3c315c5)
(k 9 16 0x3de49192087b41305008363c828c948fcc1f149ed0321fbda413de62017fde62bf3b51f68cc6741dd18493921c92684146ef0f8cf745e233c90fbccc491b858923f421a254cc0bdde33b25f681fc902e0b438a320687c1f18df7164fbc3305dde3ef07c15f683305c5010f885c1b5b05c7c86039885bbee2f1ad90f14bbdde026286c64a51401324523210ca45bd50d02e8a279c8c10ca796ca44f31057d0ec4e3f94876293106d04c316c0aa60d2d47a4b54dee9fcc652443248dc7e261d9a98576a6203f5c37b323a0ca9862d852f62d93a7c798077b14ff78f63cd77831178eb26cf6bbf3c7ef95448624f0514906ac291382c7de2f209e70a44ffdcfb53f0e028f7af2834a105cf78fbcddfcd33f8ef014047b4713e6c6d14670c88e4f27d0ce43de52077a1d6cab43317d15184472d808fe431f8add08fc5bef20eb20948fc43323ee83e330137de479292f88a68414fd2530c882f20105ca64129046dde527b45b23804dde6179184a44914d0829f11e5826f892fc7244714ee8bc4dde53377a388c01a1dd37cddfba29c114cfa4def8fba6fc4d334f7ff79f305bc311f7df78360a3f14114c32527c454011480217bee23bed0fe6647dde5fd781a828a6fbf78431f0877b51cbdab633dd19c8e3ed15ad80824bf15988eac6661ad8368e2a06d1c465ed02bf17934d365929cf2fc7265455af12cf3dbe1ef0f743fe590e7c43de79f321f76841ee5ea179a3966bb9e3d9bf6787fbc2ee99bacf7f10d8c4ffdf82c9b52d)))
(br 159
(k 9 14 0x493f29f321c725998ea8fc4fbcff27de61b314ddcbb9b150b3017e26ef0651df7a28620dc862ab52d176b7d70fcba4629eef1ed1d1624530b41d169f50507bc7454bfa50751415279ae3a1f32d22c488e3da15824142a59c680a152d3778551774a43deb32d4a43733a28b61ef2b1d13c0a0f9dfda914b564970ac743f13948564f22c9e492ad84fa829565fcf9be299125c7df7d4bf69bf127cbf7e229dd449f5067129b27d77667dc54bf4d87fbf7e34a308a45314efdf88fb45312219877515346b966296704767dd34eccd3d73ee2a1fbd9c6359649696e2915b50560529249122931d50fc4c4d329a51136e6496ff78f68e065f7d4a2be8663d948b3292ec7b297d153f5bfc8bb3f2fc437249c856ab3115c8e049f82a3de46856f6a99483f2b591d062497e219feb0bdf4bf21df88e8ceb219efc7b9b292dd77128a2ac8ab21fc6e323f9894ae80a009f4bf58a916611d014243714c4e7bc3761294dc5)
(br 169
(br 77
(k 7 13 0x4a8722cc45b372fd0e4d96cc947950b3fe71a45ad9268f8a7d24c274b5d8150524af5f8b77649a5ecd9cc3598528b3f124c23b20e5882ce561fcc529c92ecc54a81a8366b6538cf668ef62565c0ccba34b6722ed6d14330de5cd74bad9892e3de8205c82fa57b4672dd990eb3c52953)
(k 9 21 0x5649164e43d66719c14a41b14a947f054103e193d20fca9125aa09ef01b11a4d0a247bc41950d19c2f20a48324dbc9482ae92e57ade6c4d9fdf8867ba712c7e8db319c56b200df78447bc8d05126f68ce7b4697b46ea7fdefc414d9a9c67bf3e68207804011ce24de317780239c7b97b40202af68077d87beeb19c054915876417b0b0356a6be1bc87b3d66e7f31f8de73759243d2f20b7f46f9fe21c808ce2b2a457bac7b979d7b459050e43467010b04cb27bc5937ff20893c3cde9290ad6467397e62c8ce7205a48cd08623914eba220483292339cd08ce00d0ac8bdb863d8d8dd048b1b97e3d49b459eef47b7e62dd994e2824cbd389236629ef0c7b339b839a126de436545d91976866310f0c45b3986bbba43d98e2c5d1ce181917a619e2c97bb3789252845329208bdb422ccc41a825a8343252ba5b87a4b33e65ed7e2821369e41249eb04c5e7cc39bdb4221d0cbb41891045d3da2ca71494391ec6cbb19e4cdc5d25d24d77bc31763e60b492ecc54cb71c9258654541292449370a4027e4a9008a4220092454327fe84b75dc48156700c7e624892fd437edf8de722c820c8047b5b24d08feb25b96c6261890519f6e49a5f4cc3fde2da5e6c7b4da3ca9fc42a5de98321537093bbc2a41bd2299eef38b7a11056c156ef330ddd10c922efc924d677e3d94d6c8e0f30a77a4195d5de3da5e72e8d8fc0cbb67862435d26cfcbb48a9e99425b44904df1514a116d245b310fd4a5230916321c8ad2467279485bdd16ef68fa6d402199498828497f16ef2fca78a022496e02625f8ca28a629b38bf2eb010ca28ce19290056e2dbd84fbb2b31157d))
(br 109
(br 161
(k 8 18 0x538838620c989b4396b2657acf3d3e59a870df98d79e2219ff4ff99fe45e39a4f1cf22f5c37d3fe2538fe499b45e489e34e4da9f0c1ef76339decc5393fde278a2e9c939559ec8f309eaf30ea66c4b33d996ad39329d53167ef148eef233bbdf05943a7366d4498b11662a637ca7fcc89fe253ecbeb2f4bbc95e615a0966a7c30920a4d20d4e58f23108d24fe24b1c25189e73fe1fcccb33b29bed2d54e5361af52ecdcb323cfdb82a05054670502c45143708a683e820f8ac9b538c94812008cc144f29114fd29e224af61b90c138dca5e47f12922c0443091e444942282905247f13a5455ee91e516bd453d3112098bf1)
(k 9 19 0x3f89237d72f66c5e888feb7d730c8a8f7e0a896ccc92282a5fec937927d49b326fcf89ae7defa88a45a4efc2522d384a45b37e27f1128b7bf3f99f9d9e697e9bb1094fcf64f981106c1a923e60a3f3669537a3ef4d859fef6482936fbcf49fbdf99f5136fbcfcd7bcf99293602a4849fde2489724fa84a49669f315001257de128881f4905452dcd35d9687cc224b6b42068868a3f8099b0b25c04431f29c569b332502c665bda96916770ce9c259b2f6d98cac84a0f8df51f3cd0f88b33e64b7a009764b621ed1b8569b2522c041ab20a8ac4f64937624dacef4953415014042b0d26c563c8dc051a4b4252458c47da458161a560f88fa4828fe31219ef06c7bcbda1a311507bc627ced504148a914bb2505a2a27a29967c47f13f23fa6c7e3a67d4bb5f9f125c92ed879a158fb4c90b0f8cc524b7a1f322c1427d5a2c94bf151f8add176624bd37f244b9ef25f88f67c47b3f125f7c935f249b0edd1cc96f966c3471ed876e561248793364da4cc767b385a9e59a4cdcd925f24c7f793e930653c4327989664bbf137d395))
(br 99
(br 125
(k 7 13 0x4b5266b2ff7adcb50156f2e0212afc6fff3cd04643c515bf7addf88d7bb2ff0c2195e5cb84a395b89e7e2cdfde5ef2ba10b16f961287cf0d5f4245a4efcfde93b52fd2a62849264325ab1f2cd5232d7f7dcbb49af557db83cca17b2b114c30913d7f165bc9e2ad93e11b35ed963de180abf9347)
(br 101
(k 7 11 0xc91f12ed3e2aa524d178a4baac149b559766e0ab09774e4d8af0edc9f298c653bb27ecc1b9304ac5bf5997e25a18b7e25592ea65994c131b9b2ad36bb4302b429718d877f165980215a106ead2f27be2ee9c27b326c4a5385856ac0b1287ac0a021b8ad09868ef63f113fba0d928a661053ea04c79b5d227cc45d088e23bf3e246afe94250364a093f27ce61c5cb)
(k 9 15 0xfdeb707989aec173c8367c56a0a0355efbc4f5f82a284e2d46af681b2d05152347db79c6bdef3e6468b4f58fc40b3ea6ef3e65bdaded0fa9861ddef0cde87c6a40bc907ceded414942f10d4c9fdde178f6feb3f5b2478cdd649ed7de5b91cf58a77e2a15a99f7a6f9f8ec8364f17e3920a3ef376dcab9b4511d366327d2e9b7de1889ef68f6b706e6c14b7063bb7b43f131eeb2417fc8397de06cac14f485a7f350ded02856fbc645453db98c7e33666992c69b3d65096a3f1c93d2197de3eb1c8292ca81b1881b2b0527c337b654190a97b5b32a0faccfe6f25eaf7d082928150d85e7da3e0a128720b428b8a7ef469bbf145de07de90514e539f32f1a3715f298ab5ff37b40b26d1a3b427dde04e846ef78368d5ed18ef7bef3778fa8f58f984a0995377acd165311c6c14fdec9b52d2ccfe695252f6a9634343e65efc516b42bf01eccb4132dd779ec1b2a5ed6ec68aa088e792acf988e5dafe9c59ddcdd2916a511d7b42f6655bb923362a4385d146ebf15892e5658b659ec99b07d2eab63324c37b06d87be8f2a5ed599f894e7cc792382847b3a51f5824544795412ad767f37b324a76cb39b2a63cca93c9928fbe178ff36ce594e3269ca63d4ab9f29d5637b33f37e22d94e1e6ce2bd76f25b23bd94f966194caf8d23ef9eb0fc596b664896ad14ab3d91ac97e2cb61c51d)))
(br 69
(k 9 18 0x10cc621cd829415b14bba4d976b3dd4116df4a759ca917425096c7726cc793563c93e9babc727d921534d368d3e22da2a96fc9552867b366bd7e22ef054ef8e1307de46e09a1ef866169f12ac013ea2a27a2a972c8d1dcfa7c43da004c454372196caa94a12da2dba983fa09348d3e20a04d34544b2b90e824a20936943f829422a449f694a14fa6c774d9f12fcfb4a4a4da7e56dc3e28d27e94134f8a9369f95532b27d16169372a4516e95f886e468cd0e864dbcef88b2d9f110c624a3c96e943327d6d172c432367c4537c966c18a28b64b0f6e7e5f91ab2891e4fa3c904740fa0968b22d3e9f1052f7a3489c91076445bf1bd324b21cd0872fde827d446dfa248b49d09f12516c33411fcfdf79cfe241dd3f782d0a28728d0750694394488653290cc5a822a228825653acc5393b7956713c82128fe822a208f89a4110423ba055849b4f3fe992a15c93307c6ac7d1f45724a453a6b744d12cabc8dd7d2ad6f2a0e9b2dd41b35b04f2d0516e5467058044f4a8f882b68a26d920989cf49f99f533596d73e25e7451e654947f1fc95bfbbac915a17b)
(br 179
(k 9 17 0x1141625e4f2c451bad82d459b0774d92949566e2ed3584fa3c866574f854571d27d34a49e6268b40d3e02df11b0549ac250c58b68b7dcb2b07bacc5792bc8025d928b4c545431b8867d26c43952d26c946145b71422b7924516624ba1c258b3ead87bc8ac226ca4a74ba7d169a7d26d143e65a87967e0a4f782d80ca96802fa1f313e7bf140298ca86f4a3a2ed6c27f156c867bcbde27314510c2b1e47d2632a2a0abe8020a8ccc51400ad942865bfa42acf79486e227d00422029c8265231150727a4373de1e4175bc525e543f5994988e83ee2a3de4aac4040eca98968015b0a4c514f68450aad97b42a86149b88a14a967c0a7bd222c455844d797dea60a45a456105437148e8667f100e3b8af94fdefbd147e995115f7968085a15791fc56198ed647745a243a72451143afde823e9048920926b329bde3e904520a110a405f288a41fd25da7c9f59c58fdf4295937de4ace185343de1882a543df4a3a1e4141b18ca968b602904c4c5614509a1f129ab01724895b0e46e2979250c29a2dbe8fa27ca969563ea256cc22d98a289a22d088ab64bfa41b06d0441279489e951505e6e614d0a4c22d98be85b251ef15652f253989847450929b27bcc259adcc516f393e912c5920ebf8ad9294222ad808b6c20286e152d2f495e5f789e9122c9e2a29ca724452de54258912c8b66b6268944d4a8ebc9ed7b)
(br 59
(k 9 13 0x8a634d88a415b08b7626d0f7c59ad95287967e3c936ddb709452238e8b29f2dcb2b0860494904b35d9c9287b4b3250f9b757a0a952d30d66129ff2d14dd648eb38294d06e05011ef0c9680219450f7a54754ca133ed4c3659f15e9fc4f39a23904cd013c987741d079a290725ec20cef0588ab648cd93e169f6cd769b08e5a21a69072cac20ad9843316a190e16ada6edc790b4f287be7e22872cb2850f0c5b1d88a41cbb3046b629c950cb333bb16542418b2848326ce2551a2a1d17b5662a1d08a6886333393d1437218fa1967029682a82a613c944f2559c79bb2d00432893eb746795451848e794d11ca125417bfea3182c4520ad9bf3604a878644a862c27c950eec450e4943b661768d25a14ac9b382ce6d1687be4ddb916610956c9b31a1e59f8865dacd9c50e19fc5fbecc259bb70943e65a1d22d34fb96560a83e7fbc8d3e21f6fd43a63ea375c7986e191ef3ca477ca13e98e9a27cf7864b43de8b6e268b72d4ccb1148fae5aaf593125e91cf244e4a6904792dd6e545d968322a450e4fe28a3f0f4a092d0bdbfb)
(k 9 16 0x16c86308948b2d185172c12a1ef8c69b2d9368b3f17094fa3eef8a12506d16614d27df72cac1f6a9d04fa5bca96895bf20a28825f96edc417f4692b38114d2242f4d2093e622a2da287c54245dd8face5aa6279142dd986245cb7d185343e2bea3e6825388b97123396e54088e5f41531d772a4aa8414b4794d16cc28bbaf66598cb69b19e7c4792ed62223c94ee8fa3be2a375dbe254b49745b7114894d96e5a99769b234f237df16d376e3350cf262ade59f9163e96cfd6592db70b45216efa98bd2b2184a477114d0fc74437d07cb65b96560f8145b17f8a525f9c928796e9c8e8fa21c4a54b41f3f8ffbe0f8a6dc97cb45670948a128f9ba3ee4948457d115bb126bcaad85a1ba6bcbd8b25b0f8cd8fa89134b3965645a24b27d095127db710c57be7e2fc151ddd3359f2a6ebe9ba3e200a6872fa89b710c9fbe169151396a637472457d0025b2a892c5659ffa9ed)))))))))
(br 153
(br 97
(k 9 18 0x208c44711148a12c809844f2a5fdbd8c2a93f0ce02a6fbca144ea8b6912f9b159cb35325cff041325d8447313507cc5951be73429219c94a6189a825a10d71524413f58bc827df2a0892b6e2e62a55ec61104c4d4951ef13c0497190448262a649be77bca759886b22ad7efe48962b731350ff66b2413e62ee9d52871fd164154c98cf3f8a0f976624934d7722af4bca886291ef2dcb13e633e29292684a962dcae97d4ca95316f987bd52013097b52b7acbeab9bd250a56f7bef1052a29b4ee4654aff52f6ae461957de7b4cf3f8037d4a932dcea8a13f9f319cfe24c79b2e2f1574c54aa4e680a62a7872866ad48b67f190141b352275497c13101409bef3561049888a6f982a6a2de5d53aa44e09883e0522cc4861c8453c044adf3054d582c2054d439950568526f68ceb7255ec4a9059c089892e32a65cbddf32fd16970f9afd84d4972c68526f787b5fbc5cfe55e92cdf324e6ee819654a9fbc9e623b73da20deca9532244b6e4aa2d9ca733cf99537223aa72dfdbef1537255aa72c1908ac4c289ddbe610cc2326a4a96f4292329657289c12d24c2a4f82864bb2da45fbc48c9a383e727521f6c9a8419917fbe22edb7fbc7f2d832352c8a705526de4c9926a9872a67c24d9c8602490cd0e285b219ef2a5f681b672180972623ef50a487bc023e9310c823150ca4de90f78bb671b90c043202b0526f29c862a907c8f82c91f78146b3e7eb124326b220d7f7cab08310cad9fc936189ad)
(br 89
(br 99
(k 8 15 0x2a56e1b89c2617bde5e9ad1682e0ddef569165a3b40b9c89ef6839bda0d85cfde1e65d497b58cbbb75df2e458fa955de62ded8d285ba17f8b7c439ddbde8d316b42f22d7796bc96218ce42f5696ded1f58fafbc94bda2d0515b0e171932d4a45ee9f4bfc525f44974199e86f78f922ad2344d7b4d11920c879359bef0b4149f439ec1b67bde8e4b9843eba11852e91ddbde3779c984b4bf4ac68ce39ad15)
(br 87
(k 7 12 0x152632a4fc47271e52a426c9fb92e69d39f329d538a4bdc92f2aba047fb8a65f88d98f232028845315bdbba2594cf6cb2fc97b94aae8b95322d06f98f26325482ce29bd926914be592f6fbb7bc9307d0ece21c588f2efa548cb3e67d2fc3741dd9722e1d2229ede56f4a96e87aef892afdec2539532691c5ad)
(k 9 17 0x56926ad4324c7ca1370f9ac45bb2eec8da72dec7f897c54f821c93f1a635bec8d5fe21f3c12e5abb22b24c7dfc212ed63fc4216aecb04de5c0b9750cc1219b882292b8b12ca625a56f594e2656b5487354f78394287df0c3be2fbd7bc7de6290844f4d4996bde5ba2d3eba0f35bb2cb47ce5bb16f5eeab6ed0c4310ef592a413de3e208f49b847bde0a8a5f38118d3d22eeb51a7bcade41111c1c47089b88e152b12c5621b1576f9de41154a5c47298398a49cb95ac5bb431fcf23e01ac576c52bbd61fd16562991cdcf7c89525724ce42265aaf64a9b131477b1913062c6ad98ca33a705ddccba132d575a14f16ab431d95a7b471f7f165222590dfc431dc595916bf588422e95372b51a0f90e9f45a18a64b2fcf2b48e4b7f14d1647a7375164f96d8bc8c8fe33a2c827ac671b87f133189d2c8b572f7a35047991a4b8443de3cc8ddf5d0ad9c68c6942d15d1fbf46f7547f20c57166c972ff2e4bc8e591abdf6e860f8a51663244438b3f2f6b14529645ab81f8d41172f4fa5b94844a93eaf4fc333c916220ca44a52cae41b11fd2e8b25d747f5b963237ab24a099a6fa09ded25cb493ad27c4e0aca8ed03efaad7d254d98260a87edc577bc9533e7792e665cdf1254665f1bdbba439693f5a06c4c4be1aac0c3de0e117d2357f7b4d8aa9b316295670fbe554f6e49e5def03c939de2b658ba1856a95b97af7483bde59a56f433ad572fd9649aadf4cb5fdef0f994e977de5ebd15fee9677a256fb92695be2d5ad471bb763d8ed0b92e47b33f61)))
(br 109
(k 9 17 0x53a4dfc379702e2c219eb10cec4e2b0029e2a4043d63d2f286548f85e4319bda458867f3313886563ef1fd1a7ac477dad9373de285f69178ad910c44547913cbc472b1f79f4dc2b489ddef2107aef687aef78fbc64931f7af6d08aa484724c989745fefa70beecad7f2b52a5925cfea93c924f59f71528654b4e9cbe77623abd532656bfdf10f9a55963ce8d8966652cb4479b9d90864bd09946795011e52a32225a629fbd8afa952cd8a69b16f6815bdb5a0a92f7b4154bfe510d62fa5f4bda10be3657ee057143f9fca3e9c5652452f2a0f99538bf95f7fc92e95b92cc97a75f369922ca2bf4e54934bdc8bb43d385f2a45c9e288988fe8b0846e0ce5cad937f0de2cf78cea92a5625a458aa483635dfcf7926971125c93d31520ef798a09429f2c43f7ac7f3d24f8c5936719e5c3b07d5e2c041964dfc4f97458c85dd3c5a7d2e62882ff26625205a0c664b8a8fb47da922108742027acb924443a23ed10d083b4318884914580fe5142fb40dd0809eb652a52e21976024bdb8969fa9a110c935dd49fd945d93e87527fb97de3d8bc96499b92e7f0f9e9adc93c5432bca18b489dac91691122661998a798a2365df4d546b162c3de55a5dfd1a7ac1ef1d6bddde863e89ea1c515a34eca74b92f167e22284cc7f1598a62964f9762b8b3b1b93ea13f2925)
(br 81
(k 9 17 0x7f4b15efa863e9d92ea54127c7269bf4ff5059bb67a9ff793fa6fbc4f9493ea125de727d2ef94bb4fa9df7df314eb24210af9917a67fa50029645aad3c11344a50e34d349821431e646ef87d3124d64837ce559cb32ccb72e9134d7646884798a7ab45aeef991bbece449848244af69443338c5f49765cb3454a54b2ea9f8723f13e9e31aa5fdbef16ca931beffea49a844f13e7cf68b7fa6f993e5b2116c9e27def66af694509fb29fbc5a629fa4e56c397948cabd8563d9afab9a1f94e425a53de8b60ba082abda20defcd056793459df794e3dafecc367b35a3fd44f212d33d4e68a8486f6545b338ac4f59184b6765725cfdf4a16692efa50ded28865b224b45262a0c6db97a5f3a12fca5676f91693fca1527aff2ff933d26a75dbef2dd4e930aeee84396292ebb55dbe8be8ab8d5e962bb2d0bb2db71fb9f7c6b3863bd2ecb4c57d2f6c6ef97ab17b9549)
(br 73
(k 8 14 0x4b964894f8a7166ccb93e934bb089e9719391852e525694c8ba514c536bdf319c855b3e29cb9882eab2f991c4fb7974f91742124fb8ce7f19cf2939f509ca26b4b43125f74fa3096c5c391695886472c97bdfa47b4b349a2484c4821896b38721c8fc9ed2f6906f986ef611ef3920bef09e5998b39e4319721530e4be621317b162d930ee8bbdd2d491a27289ad9513c89432ad4c29cfa4c532b73c75895213385d778fa5360ab6ac891592a975319eb46ce4670048564675692aa65a2b5fc21930647929e0e29571252412f69fc654ad41498d)
(br 85
(k 9 16 0x5ba844b80b39125607f4596a1493f488e9249e096e5bb44e4f687223a48c4f38ce5ba492f827ac2b1f9ef87065123191c7e7e43f2854ffa93e83286ed25837e30a2457a396e93262e6c8bb97a7508a72666284a93dbfd4a924da27b4a12d987f4df32a47bdf792783621cb7c7e3fbd8975325d42563fcb12e7b4010c9e5f797689be6509fc86dc41cba7f059453338647bcf216edcf22d9fbc0432797de7e4433c9761fbc926b767fd21c8023de79b73dbfd4448059c675bbc908b64b9ec9321b3a394e932bce4d116d0ec6dc3957b1a4ca9729568afca73f17e024a98479a992abfb71fc3f6111243b39620efc939520a497e6cc487bee489d1c18d2a495142f39e86a71e6ec930ed0dfca719e4d7649977a25cee9eb3ee2a64d4e50a56ec20c9bf9429303326a1a903326fe7ac33a18b6a908d9e4cafa7286ec0cc9bffe7be209e92a905d9e7ca159c38195b00462cf263cd3926a1bb24c7db428d7f3914c467ef19be8144329948beb7b67c3fe0b24a7fde3c8cf4635841e918b39fc8d6189ad)
(k 8 12 0x2b07dfd4f688e3db0bef0ce2716edd8484673d886fbc61212911c874a90988162b1396e2e4ef0dc5c3d6b787213446e32314905cb21eca69e22404ac321ed3d92faaad61390ec4efbf27a5497458b9c9524b9c8ca4867bf0e53c66522d91697bf03c4e9e3e9448b94a933319e54c4145b0157bde4110f6af68de5d16020fc579abde7f160de8cf5b3fd69ef0798fe3daf61e486ddaac120c875b3fd68c8890114c447d2ff266dc8a712422b48432299ec44f68a6cd3e9837a245f9b06b4f791244a2ef4fa3e9ad053110d169127de41b310ac6468deb25df4871cd6982d158de9ef1fc9e7905065fd45312c7779ef98a62b21065f7def290a12bb72f5af69f84231ad4165)))))))
(br 147
(br 145
(k 8 14 0x17ac8fbde5eb02834c43f47a08cad98d0040a468697665aad7e1a927e518414840d317d3341721208ca1a4592eab46a492e7fbe27c24650d208fecf21b7124425f86e08c297034829e2ccbd272d345f306989b24920c6892b17d0a692679587e6e9a3a33924c2179893e912f782524c25ef31be607ec4310fdf8921f171993ef37ac5fac4665fac6f1ee97bde4f897e309f5998fac7c5de338d0ff7c5baf26cb2869a97e7f13f8a09969a7cccb5fbe9aa79135fb844ab41c5097ff6020f8c78c3967d4bd0ebc96ed98db9253f893e7bdd1fd9406808fbc1aca32f6d3e4dbdee87ef8a655c93ecbdd3eaf71b3748f60e2aeeac652f58748b0ddd034251d013f0749165559368ebfcf45)
(br 97
(k 9 16 0x304b9bee1fa6862b95d2ec4d41e5ae6f98010cdf31a8114f22dfc3458aedf7ae7077445ee84abbaa3dadd1e47d8b647b47e791efe28595745cae8a63e71e41afedc613fe59bb829b9a129ec97be669acf74c12cf3445e5df307d0e9f07e2f76c4cb23f34b9be62796c93bb9e2e8d46eef8879716872de7f64c15b9439647b2ef99428fddbb7d334250cae8626a0e84b06a149374fa5d1a84a50a48d63decc727cc4bcc3e6653e20f741c58bc6bc668e85e22089a9059c250c9228b111a905ec0e858cc8b6523aedf3032ba33a443da022507466f98d4bf509b70693be20c3a651062379c3288907f4df30c45eba0c9a83a3549cb3243e67f95c906f9af88e8611ddd0044abbaa028cb73838a489243e6023f924c2011d0c87da5a3ed308e8647da61bf27a42da48fea1187741405268f3bf497404a1193e233c04624996922dd1d1f4937de1d19cd032fdc0165064cb0616d76724d20d87741d20e4df33768fb594930d5860cfe64d1fdfcce6845dd0df8c291230dad)
(br 81
(k 9 14 0x16e8f142b910cd6f9def09e8bbea1b997177cc34357e9c50fc9e4123c137cc571f8eea91e3f0747e2d7de4593c3734b74788f8bfd24d8963f8f7de47a2c33aa06c6f2e2192e2cd6f45e9a8fca7b713e3c59bfa9cb353b2a09267f1bbc6a9396248d7547f27c78ae93b7a106b961e4d754413c96c9f1e6fb0edee63462a198af2373357ac54918af22b94223bd0f6e29597abf62a48f219a36f4d72c5c996340d1f78d90716a71bde8cb9a32ac4038b1e32634bfcd2eef6dd34093557bf94d753ff31967c4b31f966cf1fdf5d50df349bbd7de7e505abd657de4dacff9a693632815f18863f329e6de57e02998f2f8ffc82f3d6248e9169a479a8f20bfcf1424cf4af7e680a5f3652f9ff930cfb92e6b7a1f8358b4302c650280a7927144ba2f5ca7c9d5a11344b19acde453bca18dde8637970bc9a32a35f7a7dcae98a43a2f0cb1ab286ec2d8d47decb1655a0e7c6110e9e5c64d39679ebba1cb1164f5d25cd48b3f18abbc3377aed0d665dc1a4ef8b6490737742f6084835da7cc3e25ea309f37de2db289e6319858965b3f2a48ec79763da7a5c8f5bb77d)
(br 65
(k 8 15 0x660e8b6b44900ae866fa3eb2862390e6f4dd3ea2495afa0ec5642415dc5044821d12482bbaa1853493064e49a61ad185f4d6f58c26ac698afa13f1534c16ab29821d125f4274d314d6f58f2653e9f7bca10583ba3f9be9f50fbef43cff33088e9b5a7cc210ac4eba2ebee2943aa2698b5a7d35314b65697464ad2e872fa926ab1404ad311f586fc8c1c50d4f35a6a89201c55d0c5aaca2b715f4fb82112574fb8a3ea20ea95a7d35bd67a40d9e4c35a238c4c35da09b27f3965184d44f458fef20d6b58ac204ab57a929a5f9b2c539268425fa3775921080b0be89b24a691649412edf43ca6d689279c55d3e25097add7d05efa5ea6942418d2e9f1107541c9e6b41719be8971a6a1987e5a1fc9aad2b4114c7e4131650d)
(br 89
(k 8 14 0x2d10434370c47714910eea9aa5dc7a7cfe9705c831658c8ee8877a066f4b950ea8a6438489b47bc87cc445bc8ce2ae80d0f8b05849123a4de8bf491b6c2423c984441309c54d07ccfa92ebdfba0f86886473127d2e0fc58c8dd8320d1cab1f497d20d22bf1aa3e31e6f8c5be39ed518e8e1fdb9b0f9b5c373e33ef25f347a7cfe91651e4792fcddbffcc6dbc9065dbcde5be23ca0d2249390fbde534bda418fedb9b4899afd87747de2d2f993424cf3f868cec73f8c887471347d2686b45695a13b65ef5e5415f97e49911ab794be7fa41ed048450c567a5e4791c95ac3be2d92fc4464673c8bffde3caff757bfccbf3c8bbc5e7aef88193d7b20b8ccf27217afc8279bde14d9cf291110d8d)
(k 9 20 0xb95f822f25f822f37aad4d2fd5a3fa0c695aba2f7802bcd848d2de797e5bbb7d22c9e2e8243f00824f6e69235a1b89c8fbdfba1992e7e1589e3c2995e5888863745962b65ef14f929f41aedf794e125f3117914e9309efbec67c532f41983765394e9b5a0229b64ad7f3255b4e299764c64530885de9e863f0d2d02e5b7de2ddef2f9bc80feebc91f1616af6ad80853bda3cd68c9c916159569a4f96982739a3fc686ecf02f825a2d864e774747f08b2b7de5a15def0ad5a12158fc44dd2f988bc95a8f2ccdcc96ebc91ead4f0de2c3504090c822bd56ded0a7112e6f3df32f5745b3fd6b04b4c129822572e73cc393cd004335a0c97cc46f4f69727d0f6b0774743e2411f599bf9ff9916ddd9033dd8f110d31652f479392f7a08f23120d6b0424a0ef78423936c178f491d7d116bf1f17e9306158e5e441a4984be62224def13c720f88808f2611d3d25f3654d04122c02490bc86f37b57bcf49097b48207cf4a48497ac667d1e49ea2f096519504c42b0ac3f3d2f233808ab7f005e4c493491d0fe3da3a21875946577145ed391fd04411d2f687462ff92f599b7b43f1d13c7e1a225edb9312f691e3f88b64350594a124882b16cb29421dc55dd5))))))
(br 135
(br 97
(k 9 14 0x5fae8fc57f923fe085d0372582cbaa128745dd92f9b4df8af8815b108b64bbbe24d8e85b9b0dd51743a0eaec9a7dc3126deb3f7928d9beabe21b932a2bd76fc47bd5248bc7046524883b164976cb7cef79063d94df8962b7be60f9a97e37c14d354c249304927dc0706d6cc20fa0d26f589f65b6ec576afbe619976924a3b8a5dac4932fff98bacb10c53827cc29dfa3ccf49d9a7df8a68d323d89833f8a5891f5662afe7c7f1896e3f43b36531469e7d581afde49b395cd0d4117e200e089a14996f9def3fd9941fbf129cd1f68044a62a48e8021510c62ca1b4a5f872be21a2d87461cd35436fc97b57ccbe21a3f786df97d61c8fc6f98c27c45fb08687c43a1f17d206acffb0b60a1919c74638ee68fc4f88c21b7e404432ec0e0d029897c4047dabe232ca2d9943e37e0cc19aefdf5611b144f20c6ec4b355bf9565e0d9fccfc47a8659a4f935ee699fcc9a3d40d3f1bb27bf50f8bf997cc393e2fdccbbe2a1fd6c1562af8988b6bb01d9c860200c6c83431929ad)
(br 109
(k 8 14 0x1564de497c704df69d886a1d2cc7c47f65c924cbf26f1e9c9bb70dc8767a31a539769b1b2acdc315307462278988637e6f284231bd65f13e21f55f10dc929d6e108dc9377a32a5f168897bb124cbd1c7365a3834e7f312db8a760b2964cf7efd14ad78f6299ec6c1b92662ca1aca964798ca353f37c6f9f63aa5bafc25b32c56e094dc37df4594ecc23d5a7efd34b7096fd66b25d9fcd90464ecc599fd1cd2cc1b10ca831bda6a0dac8fac2564d7a6f46f435004d5bca7dc3510deb0c4f79962bef8cba3bbc6526e343312773a3c4fbe69aacfdf774e5f1d11b0ff56bb09a2b2626bd9b8b7699889bbe2421d53ad)
(br 89
(k 9 16 0x29d62831e74c111497b49c470a8efbf1fbe9d3eb1dd22c9230ded1b9d841a1592949fa4ab0dddbd1f78741d12bc92ebf238564303422c2665f8fe67f947de2587ef78741af3ba5ef1f12f58c774bfbd2fd761a525f35f97e1a1d15a52f79347de3a3ef14ef7874cf0d79314c2219fbd86f6f68c2df2cdbe975de3321c7c8e0cef5fe5315a2f233ef98377ac1b7b7745eb1d3443a37dd16ec29a68868aca98ea73141a6e6de89762f269a64e0dc78377c2ff143ea65f961bda1851cdb58bc926bb6fc196261ab0f98f897ae7c86e2bdce1b939aa1b7e525d834793d667a9d76722488534bf538ae2bdfb13557a0fa0c3a05fca6daad7e52bdac3ba218367e97ea6e5591f44018d8766e3f86ef8ad698a1891d4a12ea8e97cc34158c444173c8c8757bc1bba5bb6c4710ff3ff30c46f8a3efb1ad6503bdfdff497bd2479192ccc5ad37ca7826d8ccf19f72f7982bdfd25ef490cdf307c560485cdcbf11d7b71524f79a2bd19c6679037a3b6725288612328cec97b7bc5321af444346aadf44434da0cb7b32dc7789f14d1bd258d)
(br 81
(k 8 12 0x2ec8bb325d1ebf7ca419e47b47bf11e57e925390e28bf292c5e43c9f9ff2249f7bd354d5d118457a48e9aa21beb29c51e4927f5cb0a46f6e9b1a0eb347f53e65fb35b241d8bf14d1351a3f94966291dd10429a2fd24747b47b54a7141d2199bfd4bd0abef6aacd287bbda5edcd0c49261bd37c838f0cc1737b706ded343da3c87d24674b0dd3474c917c5e5f282a57deff91f8856957bc36541b0680dd50372cfc375586e7f1e539aa29cd0ae34430db765)
(br 113
(k 8 12 0x7da1b86efbc8b011d0665656a18dc8b20cdc86fbc8b218366e021a034ac2f4f2110c7e5893c1b239bc788b2bcb110f697a49a2a055ef10c7e2f7a195deb03611331f89a9f373de1e49a562f797a787eb656874b76a7cdc3da975ef43012f28dc433d615def0fd4a221a2f7a997947aeb464a4629ed16377aac114c7e0458aa68bbd79a089637c6f68d3b15f123d26a6419b8d3530f790d3d68a64d8445e7e471d02fbb15c44fc53372bc5619ddb35fcc7efb211430d31)
(k 9 15 0xd86e61bde248b37b461bdfba2186837cf58d682b610ac3ba7588d879c52f08ec2422fcded064612d86ee99a19294a61af20d96c7da8e2a724b8222f3712c344b8deec5e29d88d8d5be25deeab69cc474fe2589484430d99b3565993d72ec53e1a356f64927da3827d454b749a7d627c4491c8447e29f5b8c2dfb3cd16ebf790861a1d08beb124f62ba226d241b2108854792486e4ca83a1b8aca406c741af21080ca81a5f94884fdf7a57c4f897c4147ef3706c7e27dcab589f14aef87c46fa22b5a14924fe62c4a4f79f10b3790d0888654493c82de90e2907c4f29bf17cc4437290ebc8611b948f2223eb2f797c525e474f78223095e923a6983c8654599b86e83df1ec9f49d12c62c7b4797e92c22a11d3c791fa49841714d3459072e4725c8f7e410df9bd20dc870653b2e5c5f1cd477de3093c61150f20c370fbf906920ab093efe9534935f113e023df8aa501492725285c3305210147bc447de110fc40a7c43d7aaa5292b56434608843f3db7ad9a0e6b47fc11087227493de2486672cd124f78721b4a5fb6c61af16694bf1cd6ea8e8836718ab74d1078a52392b1aa4de2948c29a421348fbe0d93f4439269bd687c4bfc53347493ad49158d))))))
(br 159
(br 87
(k 9 17 0x34d7c5626162a298a9b5781b9b1163dfcbd2ed3f8b16589fc37bd21c8ed078a77f2eca2fca297af1445bfb2828a61dc5a5c5a3fde2ae8e94e6124c6752abe2f14a70ed8be93693374cb160dd94d97d973537432d6a96c4dd26d2ecb7c4a5116fa8a5fae8d44fc5b2e28c56aa95f4ba11d1efe21ad89e438b3357c65d94dd25d94d5f4bfd19c3a2f6bfa2d946ea5d946535be25ed612948a5d294d44fc5b2e28be6ca7d0a77d329eb3ee1fd96f894a5ed27beb0926351f46a8a27b284f8b5dc5fca5f8fb916726edf11fd178a22d94b41fd97157465357d3fe49f2ed57164593ebcbf5f12eef4b7cd0ecb8bf8b569695a0ad79a6b7977d034fa1ff759215ad14f1516244dbfa5d160a8148b02e2be8ab2ad84ab5fb3d69f47da53525d16459ff15745ddf12b4fb6247abd1656bfe298b128a52174fa9364fad94e9f8b1f59b2eca1fc4f8b653e97b41a8bba1ef03594be27d352b514975d29b9)
(br 69
(k 8 15 0x2b4ad44c691b564ddf8c6ca529271a269662e268494eba0f8a36ac3e33ea7bf372ad1a8632a341de8d374f26c9a448d6ac4da52b8b3354a2ea94adc913d36a5bf3308a4dad2e87c46b7aa5ab0f8974ab35529491e452944d9b4f21b284f25d6acc3e35624d2c6bf95ea702b9a2acd6f53469afcd6b419d6a2a945fd6843293da278fa82855aa4dd2c6b095e5f8392d15ad07e0a5ed158d074fb4a218fe52ca5d95e7f37586b54a8ab62693e26d69364ddd656a8934a195a75a67c689261a53579)
(br 99
(k 8 12 0xbeffe49b30feb07999caf9f7e245ae8b6ab451745e0b8a0f7e287f7de2a1fc74a7055d07f3ee0dbef1537414b449afd92dd5b0ba3a05ab45ad2ad5a46b34ad0fc63424f79f12fc7ddba309072e8fcd23d5e7fad1515e7fad278de8295a8308efe94bf308fa49b46cf149ff929c1e9e24fdfa4df888e370f69c8843da121c82feb1fd1679d1c54d03e25ac246b74fb88aa5d90f8a95348f4987b48b7e4932e9363405ddc57d1e48a3f11e4f79369447b7de57e0566c613cc7eed69f4475edbd1167f092cccf6ed6bc95a459ef170c5bf27a4d5629efbf8d35)
(br 75
(k 8 14 0xb33913cab2b29156523a2d2ad7e4da7f14d43e23f8e87c4930e47cdfc54b4dd05d63a6bf33d4ef23cafc8f249a3ec473ba49dfbf879d30fea79b47eeb09ad68b2970552e52568f896962ad357d24c86a708736f22c56726a71e4334f21cdbf88921d58f34e59cdc5912d53ecbae9369f26e9c9f13e9c5b21d5c595621873375afe59a7c5da797653741d14e29aacd053178aba53addf414c9a9c1514a9cab27c789f36fe61ad45)
(br 123
(k 8 14 0x3a052b57b7f583a9de2b0f8dc86fc49f0ee887bc9fad5eb5e87e3a522f69c89bc5290a4370f9c8ec687bc0a26d1c7e3a5f126d4f8a4dd894ae802234f89ef17cc05943da3df8a22c3fdd652fc83d7f8a15828e8b32b0ad7a6fc83c8d364aefce4c525d1bfacad7e21b9498a8d3155a8dbd37e49f47bef3155b7e47878aa68fbc0ebed1484f9f2ef349b149f113443a7ad010ac6e437deca10d7f5a469f13de3f12ecbf3e2ca8d134535a2a2fc025626a795a72569d89aa747052d11c9a56b389611eb54ac20e3141cfe2695ac2049f783df31f3ab4f882aa52b5f7deb2b51afee56a35ab8e46ab5fca56aec9ef431848d26eb50cad31a398aad4d1f0bcc34d1352cadbe6588fbd344c8dd92b3144d3d2569f13735)
(k 9 15 0x14c56723e8a82a5db2968ba8a6aa94d53e9f7354f796eb1cd17c54e9ab11cdf3134fa45d91f5123ed3ac71d3c8d079aac7e9a2fd951a27be96956bb538cb66ba5590d14dc451c88a39be653cf10e45bb22e8bb364bcf8724dab02e9b4a56628547262994a47d329698a8a8615d74bb2e93c177de7d498060d958fefd34bf32968ba8a6f1610d944345528cd469c8b48b2e2f69c89b652d18aa63f45bb5b13c435394e07295d13eabc531486ba6fb3d0e27cf8c51b2f99cc7d6a951424c735a2a226b4148a5ace1f8ec43238a5472917ace449a394c7f4f3554a86531a2a53aac150dc960f8dce715ab1a3a62a944f052fc1246a3cf787f8da51067b43f5f9efc5290f780a3d38a3a2fcf892efa499573f9a076cd812bf9fc511d56bfa5154d15a5eab4f89ef23c3e31a5f37d1513c9b149f13e89e3e75a0a5a5faac2125cbfd51529f740f2394be86ecda6de8db2923ead7e1fe6d1fbb5a4baae94d41ca6f141d2d83a5b02ee91f935aa54561))))))
(br 99
(br 150
(br 149
(k 7 13 0x17e3f9df9672353c955dad815169c9341a9dd38dc1d1a89b7944d1a9e920d367bc6c834d86bc83a352ed7b4ac522df313c2d26c69260dad8a9f116cf2bf64e682d3e246af12360cbdb7ec961)
(k 9 16 0x334a7255f88ecd5d0959a8b8a6a8f891df46792835cf1f1d524cbdb42177545ea7c5f734a11434f7cd9a269f107aff9a84fbab920db7cc26ef308368249a683a0924c95f46afc431bc984dfd9a714e93412ad269a7d4f1f4613c9279a3a4d1a9ce2c6827ef89e7c5426fa9c9b4ffe23cb1c7c5f893e9323eaf67140dc6834673c8e8360d308a9146fafff9a8482f94a1169e7f5e698a30df89e2a62bc8fa98a9f25b8698a9e4bd3ff125e84bb0fa8c726bd497774dbf12fc973eafe8f26afc4973cfeb33507675467075e4631daeb2ad36670320d2697df02c3d23e5e24c74152d5bd195105764d0d77ee27a0afff891efccfe223c6c6e45cd20ef9bf1c50c683d730c7d26e7bf11372d7e7c4fea25e558a7dfe2458fa72be2c57e27e7aa25cd49a5383a2f7e32a0e97a93714972d87d51a4b8ebf17dd92ac319f1a10355641be937f88c57d33cfe3a41a69f51343a2ba34a5f320c742f89f5177ff10e454745b2a5f333715140eca83b8aba6db449e616691609a798714255fd2a6d88fe637cf8e2c6a949b3779841b52a09bbd4afbc94ba7eb2d951bbc372a2d2e8291e9b10c572e0da3a692eab23d6eb6477d05e678d25c7c134735bd))
(br 156
(k 9 17 0x62839bd4faccc96acdca83ac507c774d6948f4d82d9b5e2bfad2941f1c5153154a1cbe9142c317f983d7e9a0697c7155a6a66ab4b43dde9287dc05c55d792dc2a0a897159c119a93445598a82dfe84096f49522d1f8a9a0171574cda52551f5af225a2c1b45a98c27f45e18c27f0de2c8c2ef8b430b22c672f6b0ca98a8a62ae9be49b39e6b54a2b564dacccd30f14bb42b130c6a15ca8731e0dcdd68bf6d9a89694931435a721b89eddfbc1fca803438ace3e99e25a558c598ad10561d0777656c467cad6b0c196e21adf34b7d126d6f9264af8b7415129173684dd0eb34bb62128d4ba4abc88b250bbd0fa4a3e8e8020b0746b3967a89a35129789e8b4b2e6ef0698ab10c6ad363a588fb4ac9361dba6cb49b6686261dd1505e3a1fbca9bbe841dc525a50cd39955097c71514794d8231b151420a1530d372a5a1691e463f5338ea2d6825fde43a3caca512db84a93c57d5b)
(br 138
(k 8 16 0x16659b546ed98ae4986b35b886b3269b6af9a6c986ae619bf374f92366ac4db73269f465449a9df4954d2f9b3576846cded37cc95e61f188e936b72d0c69b1f2dc5686cd4d26d9a2efd55db1254bf29a46be841a75f100afc483b24aefee8df1d26d89ba7dd53f89f4bcd63a21fdf8e69b2d5668fba36e17bec84dd9b710eaf2c3e909165e21eb8fa969fc72c5366ab75798837ea79df63b36fe94a709ba795029689bdde4d8d98453a0c69434a1f7b0967b2fa4a0950d7463219365e06c94842509487f98c625d703e4b929a3e8971a2ac83ae2f33916314b5de4735bd)
(k 9 16 0x469364a96ff8962564aa7af3354ab6ac6af49f4dd28f52acbd59ca83a9ba5df2f6874778d10d5a5a5d179a7cabdf4dcd1064dc35986a4dab32c65b6e9d7eabc51757f931a55a36f4bdb12fcbf1afb2ab5facf15931a62d894e3e8596c9b6a8d636f6788d562d08cb4dbd18b1a178e2ded588d26e19377b4a5093c534bb627c4dd2cf54bfc52cc0f5a759e298b931a0fc73c9a57c333ecc416c906fc5a38b4a6781e6259ac6d3acc79a5236aef4c55e98a9a4daed8efc5852b34e4b32f1d11f5a1ca6e557a3da6f15341f147d697c54f2a5a3166e3426eb4f8b558aba529367b2951bfc41c56d391b9e1be28f507c5e372b50f7cd47b25906ab1ee9d62362560d84286360cb65e53a7ca72ae7c648762e692ac286ce5f974bfc51b2bf59e2b263455e2d891a5b2feaef44d0f96cc58d1edbef23cd5d2c5e397ebd2fe34cb52ac44dab3e20d49b471366ad5790d48b7cc79509f1ad26c8b8a509569b7a5e8343a30d1cd49a0ea2d297e49b2eb4d7b332e9cadab2fd8b4b1bbe2fc355fd3c68f28da5d92f46a539171435229971aa74781f2de1acc1b0ca1cdd69b246a6c8e6a56a6916971c62966824dab0958a45a11348a22c988b1f5a3da3cb38da5cd7f))))
(br 87
(br 150
(k 8 15 0xd56699a8a6287a52f9a069f165063251a9f513d9452fa3291f8b12628d4cd0775447ff11f14fe2ae85bbe6d57db10acf2228fc4742f59959268f9a678aec41bdef27df4a70b8ee283315b393d741f13cdc97cdfbf345b30c2c1d41c58f1f8a2572b11f4f38b6e2da6c7d17cff8ff91a8a9264bad9f50dd944d86bceaca8c38f5b9665a159ec17b76508ece47b29a92e8929cec7b4f2192e8efa178af2e5fc584ffe336bb7a328a46544de9097fe3aa0a99764fe2293e2fa1f63ef4792086a2a29bde0a9f45223f6594348f1f8e288bfe3aa1ed1ad88ce3f1aec8ed2992328fed56d9a94f2a30b163c379f79136b64f16c9e2a32afca4f8992790f66e9e49a247dc55bcdad)
(br 138
(k 8 12 0x2dcb7449ed14c53b721175ba4dd383afde9b26f4eccddb7d507e3765734cf34f2b925f1168d5d91f12df3594b70f8908b7d9357d16e7f3e23fadf659abb721ed6a9aadd3519a7b417e68775594d334d2a7c59a4f53f8fc74cbdc8b5b9feaaed88ceb72dcb43e51ed7e25980a7eb7d532d6e42ca3f153be8863719c9b619529df4d4bf078ae56458f8cd8ca297f2ecff6ebb7a32805d97d19aca7b43da6cbe8ce3da3baa088373e25fdeb5f1bde21be8c2d9bd08f7ac74d47d0e8ca1db921a5)
(br 132
(k 7 11 0x2ac532af34ab5fbe8abcd45b93759a3f4d582ad97e2559ab55f4c55faed88351746bb2ca21d946ce29fc56bb56298d4bb377a29cd4cb65418cf5614cd4d765a3e0c4529d661a1d653143ab647d5ec9768330d6d56478124f651f56c53abd91ede4c3a665a3c4a45cda5)
(k 9 15 0x1060e4af5b1e2b994bb3e4fd29723da9c15b3d5887672a3da7d374a5dd92dc55b3d3a1c30d68fddbb623f12c4d6967c6153ae57a30a9d8b5b1e56a54a74f2b4ad5d430956e6f4c152195a4319f5a8b062564cb79b33294a43559ab453934788a41a514cf621cfa1c2b8f10c57062790cd7b130eb54a2b565b912f60ec397f4a69b24c56144d3957265391566b156c79995a7d29670fc8747b289bad351694eba26eb4be32a4da3f7a8093e8f163fccad3b9b17c6b54a3f74dade57fb85e5723d3fbd4612baeb2541c7d8992a5d296f494a74d8671d077ba6b4a47b5594a75dd97919cf629af9957ba2a29aac3fb34d8e836372d26d3e1b26ca4830758ab79f3727ef893f86ca59a6d6e1cb299b8a8a29acc535bd5be9ae8343912c51f58a7c4c3261f91c88a364ab0c79a6799bad34d7eb7094ca128ecf882458304b6f374ab7764d972bd5d30c350dcd984611e63cf8d696e6bc788aad9ba523c5ec7d3956ba450d48b4bb25897c4c35aa71948a61d6c7865ad0f8ae9166cbda5bb7f))))
(br 111
(br 149
(k 8 13 0x2541fcd93f7cc6e6a0d44c6e9a4f8866a5a0668e6a19b15344d2d2fb9f6b1515fc4783534ab628e87e432d20c8336d56873e0dc787f366a469569f479a9068ace2ae351e199166dff1c8f0f6bc87b4331f7c7a2bfe69066299b7e6f6802bf10d1f4844f4d06daac50f790934741d8296c691a830e97e8d4d0f7969366a524a8763a2d06cd5e43f628fb51726bc599ba6b0652c497b4353317e6a5222adc986a3cd586e538303a8a2d5b8f0d435330266b065b9bbb)
(k 9 16 0x5f3252acf8b540b9496e7bc9f579564fdddf3252bdba6a59abf56e4d355926dd6addabec49f5587225b11a645b923ec5373429d5a9cb1c72aeec9f44d794e8b4f9177cc8b211e5a66a32e2c7e35f629a23c746a57b36c5128b8a5596c8353bc81db15ccb9061a8e65c5b4bdd8f31563a4f8a9a666df3315f8a288a972534c8e23dcac45ebddc535671798b6b3d3638c3b1970dc5e69de793916cac27e8e99565bc5bb0acb96cb34742b2d858765bd1af8f25d7668be86ab90d26c2f9757ac57257e2a689fbb3c9065bafcd18a424bb14d48bbb6e11dba6a1a8b335ddbd62eec4bbb316ebc74419e6bcbb3cd986eaca94e11d6e6a5b92cb82b0b7fc4f36e4a338bc83af2dc67766b2a4b9160d6be6decd32ce5f2cab0966c5304cd44b2f6e9b7a1a65e76f2ec7106c3af59ea8c7ab20c8f1febafd975e65d9e68af1f7251376e5fd79f12dd5fab9212811250ae7f2526fe90fc9a57949ed7e2479174e4db0cce1fe5d7accaf26db9095e8bd5c507e4a4aa980d9516d2e4b6e06ea956a74de5dec6842290ecd93904ca4144ac691a721fe34a4344baedf49529908a454051ecbc2133014b6764b9fc7d7b65956978f4b2b91abb2f65cfc945fa6dec478f26d776e4badf2d34bde4d2ac35141990866fbc9723beb2e5e4472f4af5af78440b2e23835e774974d92f3e5226aac970ceaf74790d1535a5))
(br 75
(k 8 14 0x2f4bdb131435bd2f6ac5db18b30cab59e78bb8a2ae7ec4bd14cc76e50c9ac45d579708b4246d998b57165baac8f652ad66ba4505cba2d02ac545a119eab4513c8a5b1f5aff9a5991b5658cf8f60d99a353e8f44d387dc91a35610f569cd5b395084b7299a967aa5faede8ced5228b2bb632e29c6b1a32aaef56316558c6b70ca219ae2d5c688b329a98697196ad76f562ffb26ab348f168ff2ea755de8a745e2b5497bd5d1fc5367f1abc56ec688f4da9c9b29652f8875743e21c9fd4ebe4be2a71ea6a1f3218867c4b44b30d0c8dc55895d4e59aac331acdbfef91e29469361d5d2c4fe4dd391a866a5097c5fd4e5ba60a8a4295d284b736b44fe687e4bc71786a86c507e5a629a8f62b54cd71c6797a79579)
(br 81
(br 123
(k 8 14 0x4baed89623fcda7d437257ac410d0def0e9166d8beec5dcda86e44345d8ae85ebb5e72fd366a26d74fc4bb179adc9fc6c537140eda10688bc525cbb21cddc95e0d8fe6ec577548b2ddbe4dc7d788bafab2dc4dd96f97c5a653ef89ac5d91f25f16cdfb2ad363e57eadc9662d1671eb74110c969b931a25859cb8271ef95f8b54b747bef0dd16a7211768b3f22c5296538450d74a71fe5c3ed5d06d09bbc5247bef3d234e848f3da7de0d3ee55a9df2a694e8f36443571b7a19e9ccf6291f4fa619eac673dd389b67b2084971e672f8b3cafaab7af0fb94e9b1927e1b7c4b95f7346f8968d97b5ba69bbd6e1f8e4348f339ec6ef6ee54d94a9a68b6ce283f3514dc86a2b948bb1b33b2d1a13df341bde19d047de293f1d2edb26caeee43421068e4c529bda5)
(br 171
(k 8 15 0x12c2a5392b564ae4afccc22cac197a0699c9f6f9fca9a6c5453e8829ba55b23c9325c691e8d330e48b064aa6cbd52d59123904c682b8f4db28f77e9e4a91a7d14a7211bce4da3df2bf126cf6089f63c1cfe97ca529f6f3df323d7a8d52868376552ea81aa5215baf29c82024734e7d4b167aa8a2e8d435c30226ba232cfc7d6fdecb352ed38ca5ed352e8d8017e259ae8d5f48a8615adc3eb39876efc41b15908cbaa5caf5753c1b3e836ddefc4ddfaa215b1f8976d510db966838f2cd74633537971578a25df47b65b91f6c40ad35f5af685659ae8bbaa7b6564de92e2da5df592e4d011f49a2b4a3389a7e5397f56ba354f78872e2b358d8b)
(br 165
(k 9 14 0x5f9f1315867dd36594a9f3f04195329f74dfbd8b1e68a96dca109f42fa698fbe851450a2ace54c54f3a56712ca14a88b1f7646a0f3c5d2951e8dfe38a2e916c48d9300da57b18b4acb3dade7d2624e2422acff8e292ac55bddc7ad8f649dba34a5392ad1e566323c7b2b114536efde8d31fe332d4264995424698df0df32acf663372356eb6fd495295ecab3db2e7c959324d8a1cc498b4b1ffc53ebccf5c8cec5164aefc3de7b5c67bfbb1947b33b2efc4d2e994fee53773e629149a62cfa4ec4cf5fa4ecc32bd942c546ae8867e2d98e3ebc589b9768d58af574cf6bbd86e873f2c4b94546b3d590644ac58b1e62bd8821d673151a293fa58b18a5db11743318e34b619b2c7d780dbd9771eca44a6916848f10d74874d228ce5d8dab142821996d571e075048a4d7b116de95fc4d22a547dbd52a4c7ef4a996bd42b7892354b7c4b704d891e3faeb1fcbb3bcab1f11512b149b38ba5b1774cb3318c69e7ef5baf23c7c4567feef9c1f6ed9ca15eae8fa373f2252b6e115fcb744ad9b66f1ffc44d3e87eca1059c2b8f3da5b8fc8b8f08b7693677de2e5428661bf966a1375d082fe319b90bed2ecb3356c5741758db9165b2c4de3cb14496c8d8b3f0197)
(k 9 15 0x8d329926550df3344fb3c4be232e791f62fd4bd325759668db962218f1ed1e6ffc48d2dcac7b15bf52959658db98a7e62c7ff15b2842a46a4dfa8723ec497b624ac9ff16717af65d478f66e65a3dfa9423efe92f4fa58a847d872c537fe252a55fa8ab20e85f52a02ce58ae58a34434d12d952f9d29377a52a85f56eec7b5896261dccd97ec3a52c5728d2fe943ef7b565cadc6acdd88ca8dab0f77e61c7d2e9986d12294a8d1954a0efd4478ed32d1e56fb4a530e34bfbdfe35e17cda342b126ee5958a47de8be3429ba5bb7f02cd547b28baa5150cf0626a342c5d15157425fe495772cafec8d1f51b924da3c8dabbd2f5774ab17ea5583d47691a7bc650add82e9b2ac2c378316454adf68c5bf3f7dd97eb99f3166cc519ee6ac55e18fb774a5fd880c5976b10bb86318d97a52453e9bec3229f4fea18fa8d5b1751afe1ed31af7824dcbb2ee95924a976c432f7dfd7c49b65dd8fc6c6f7f88c3432c446a1e59f86e45b71f4b7bd58ae8412b135fc6f1efb433dd94b425de4827d9d1f76897d2ee54cb72d52f787e5a5db10197))))
(br 123
(br 89
(k 9 16 0x4b29eed3f8127f7ce2594d2b7acb1132348d3fd29772a1a4aa94539de58a945353cef9706c5a0d85f739bbd4f3bf7ca734d4e265bab5fc8d2e987bf8e52b1421bd2d5d93de4d93e1e4f98c4dd6a54295bdeb2b4f7ff71303c7a41b07fe90cd2e2656974f792a4d2ecefc73546795d9bb3f4853d34b9ef06c9bbbdda5f306c4c9bbb4bdeb315aa6ab28362a4d9495a8f8e298f88ba7bd7af641d0cab0bc1daabad9b2ce851e8b3155a2faf2e65cad52dd9760dbf976be60dbf9e910f7602bf9efdda2b45f5e58cb94aad09d4cfce963b26b6eec4c57ca91a9520dc87bc3a3f86d294b63b25609a3b49b4183e3a5d5e10ec843be64d10dfdb37947f4bb64f88864d1352a3b44329abdb20e53ac65ef58862b5360c29a1a9c840a53eed29d2eaf1329482fe1751a224690ec9ef0e4fe531375a9a1a3e20d5b3d47cc5e6ba0f7cad419be4d2c764fb94e2fbf3794a54aab4f88fbc12418845e4fa6de51fcad4d3e2f9c952b51edcfbe3da0c768a65610e352b2e7a44d0d37)
(br 85
(k 8 14 0xbb17b4497508977f3e2ddb907c5744f9f17df623f8353e06b0cdde1b06efcd83f4e3ef06c7d6976ad53a2cb7970a44259bef8fbd27c970fe3ef4a72f9cd89f1f5a2e8fbeb51a7c4f68db0b6ffbe47e68fea7d3ad03fbef1b13777872535a56c69f13de1347c6f4d1068f98c37f3e35a0a26cf8a844d2187c6ec431f7b1ad33e34543dd69bd55e4d9ef1e9ca71cec89e2f04d34a743cf19cb733eef19c6c390dbb95)
(k 9 16 0x299361b0715aa64f8d8097bc3a6e0f6de90e9bad2f6f7958368626eb47cbe6cd17bdee943df72158368b210e416f406cf68f7908560a1b82f8a2b5a356847f2bd696e57b90d41314bd6c5fe24dbf12954e07ce4371e9fad25c7f8f0af5ea7fe253b157c746f4fce3d61b90ef79378b721ed0e8bb8fad23d2fab62522183437568a83e571d014010fded3457b7bc29def1bbeec53cfad23d7b434547b0687b41ab61f1d39951fc57152b4d9950575a0a338349b679feb454bd63de29a543474e4056a8747f26f1454a6343e6218bf15aa08c68bd78b7a5eb26d94a73df722998a2b028d8deb4b362936477f06637c5a712e66672f4aeec6513cf6856c4a4c51378b622ecfbd68eae976ad2b4a450bd95b368b2714c537b459788cad024fbc1b3608836ac1b4abd998bd27bca65ec587bc2a360deef2f8b16f985e25a370c8f8b12f77835fc08df30452afc4bd5d0a72a1bb206bf182a1ed11148ed0447b42b7a4ad4a996b7977de0a878995a5d973b203766fc8ed2e52afbcd927eed2e1e5dbfb8fc766fc04ac151ed0741b5a074f682b5bf8c53abc9e73ef62ef17d59564aa7deeccbd076b60c7697a2983a658f45e295a2b7a40929d2e9f6520d672a569af622afbc532560efcdca755833ab5d234a12bcb03aba259ed0694efbc1f1e0bd4edc4daaf1d9a4dd7d68f8561ed150fb457f1815ad2b6fcde90b3652908855f78a6150f434d)))
(k 8 12 0x89498c69313234c66ec71951bb21695a45397ef11f2aadd327c736e33e0cad9f1163c8d4a88d41b793af5b2943922e7819adcb6540ecaab51456a2d2dd843952ac4583cf05b2b275ece0734229469ef0a6723e289468a84b13cb48342b9652fd66afd5135728a26d2c589aad2b4ada11f515284bbaa598377b47d085a26a1a841f8fad65066fb47db1e56d0a288247b6452ca55a3d34a145a57f))))))))))))),
    (br 136
(br 156
(br 80
(k 9 17 0x144316535ca4cf5de2e8bbd9679872168bd44521c90d95788aacd194ab725afef279978c39fcfdf3e6493ecb5ed7331443f5bae84a4f653f7adcb49da4f6daac18bbc9e13b6c6c5eb1657b5d2f4c515093cdfc964954f9dde2a9fbf3c9e75f662592400a886a9219aade72bd758aab23f2719b9e0e579cb95a875e3162495abc4fdf2fb73dc2d148dde36299ce33d449550979d94533cc768550df74a8872ca295e20aabc6cc65005549c372e97c4967c5d6af4f3276ccc9da0f1447fbbc5e2cfdb1553e0c32c58ca51034cc9c9565cfb6f4c1f8cd54b7354284a073779fb2cbce932c9d5e2568a48933b522d3cc312dd3ccc62ff7438bd78b282edda4f14f9dde54ad76ca92a578b3d3e0c6f7db37ba7a7f4c6bc4b1469b1594ab732fbccb92d4c2008754654618520ca1fde2d9d255425ea4ba9866511d3156a4f11be4c492a8b2f553155242a5e7899a16debd93758a58bf935d7586bb60201ce4b93521da9fc333d90c964acabec4936d3e288f95de3085a9262a78bbd560c5121c4e9fa62cd92a255338f)
(br 96
(k 8 13 0xcc82548cc7435209c8ba33fde1caa56e412c99a8a3281e5a1c895147f3e77786265db8c272188cc3c6515a8a65b97ef036ca5d2d0113ac5c9ce1e1b254f0ba41fd67e25c869945d174745d0ffde5cad6a445569fbe74ca720f31977c5d7ef5e38b667ef6587987e0f03ad8ca5d5de038dd7883f597a60d85cce7c652e904490c436ca724496a5bb919506a41b4eb2b60f4cb5429aebbfbc39249af9a6b976e5fbc3941c5db)
(br 100
(k 8 14 0xfbcd42524a08360a2e95aa1d33f90a5dc5b904aca2e933dee2883d4ce3ca1d737d2e5b2b586194d4bb72bd51ed7377894012d939ae1e3a47e84f1de4f93c9fc50344b422e2e6a5fbc95d33f91212b2e29388a19aea543c893289e259f1b9e605d2433311941bab0d03a986a12a884a5214ad9fbd8a4e3f08a521e074342d010444e0f31075fbc94cecc1298bb951f6662bf7cf9bcdfbc41c54fcb)
(br 88
(k 8 15 0x315e7128dcd77b23daeb66b9ec9e6229975e77aeb37685c45314ef03bd441d45012ad426e0b81d4528809bad79c34a1379f33b4fde2acb93c44b0e4f3af2f98b499095445b72af314ab0e31557f7af11547e328ed1557a3f3729eb87e251544b5ed71544bfbf7ecc5de3ef02a29544514c5eaa0202904c402ced371149461128a2b9c3bc5f3bc9c412842453254ca8a2a94cfa8d8011d1483a4a129380a37175103c4a0e8d968b355fde0747783b6cd967f3e5ed4793b4bb4515de228b836df9de5ed1aa3c748f730c3f745d73477e0c1d29ce6b8041a360eb5e77a98fdea6370977ecf6c152f58567785d11310e57cc39dda32ec868b9b562ab4ad5d1138ad3950108b3a539c051b254f)
(k 9 13 0xdf371ae4e3b4251f89e3f275de106cc293293802272f5e26ef229127256994b4011c948b98b0cb2e0e70efab1944b07bbcdef3e7e0fc941a5b8bd74c3124cf31da289257786abde129735a8ab1ab0028a228b5241d3f83271ae9e63b4312e53eaca10f513c183d4014f972f08a4e1a84544831501573426e361c884612919a1cefbdde1c88b2e9e3365e7c5ed6fc192ad7abdb1b08a8b311087f45291fc1a5a2e2a852014f336ccbc1d6ab0845abbcdcbd64920e7ba3cb96bc593cccb3a4011b08455451549e4158de735d75b06ac9d4c09074b24a2e514a4490947a802491ceda7cb4478ca2229db074533e66eef310c5bbcb353170341225036026baac1cb925451955a377b29c944c4172f68e8a5249c0915a4bbbcb307465229283a4521dde3bc2d138ed0ca3292eef138651ee6e51df3e367e2495ab71ea095249c07ee52bd76d9978dde4ab116f2aa21285d6410eef0b83abbd0412a084a3a6efad45375b)))))
(br 90
(br 148
(k 7 12 0x15ad7678f7277a547892a8b03ad17778ef03b3bc4a95b35b0779be3d49da9c7b66799baf16254749c6c5de6ba7ca0f7790695db27682a069df66866b87a9428f6bced31466cf3df2775ecc9da4acf32d60ca96bb7ecf6c555688a6eebb4c749ccc554a8cc354153)
(k 9 18 0x22bbc116b8b97bc83d704f7bf14955a87acc3066a115fe842299882d78311132cc1d22e876cc4e026f7cf8ed1447e264601482b9c14bf8e415bde8e129248b420ed115758aa2627111748c0c57aa4a1b73f4a154fbec4c1367af72347a8451514846a283336847ef5bef8aa12a8af133b3144a62cd7899cf8461d27074520e954df67e2b5d738aa6123234a9b50960cd4512eb1444c442554d0bdcef33d6e53abc7a8a15d2bcaa9d50998ba1234ed41da85af9513025121d2715f86d305424612534d5f2a5c8bcf8ad475083d5433b411508749a706262a9396ed39f7b172fe23977d78cf538ed7eb1f58ef1793cd0633dd60ed428f83abbc4ccf5796ea71ea2e5139da66894b557caac49c23e799b8657e9cfcf71b1670a4a9690a0d27474b52d5927c3a08414b31d331739a4a377dca2424d308ca92aa1b1552cc250eda83b5212ca82a259d043670a8205d768323e6fbc8f5c9a72a3c4bde9d3350a1a8210c5dbbc1b05ad09c363f678b475156c59a85742eb10550444a8574d32e8b8a2294158d48c35e220d38835b0a2b74c552cf173c3dacf2b74f5f3442a08a24a22d881b475d198b2ccbbcbded720cd49e68311130142208a38199e13230a2076f7a38982d47430145de26308b83d4731e665ef2191ced15abc48f4fee861229992aa3925783f4f1a177ef97891b5e2ef9f23485228fe787233a7b5114bc60e7799e1194e9d5b162b544678183b3bc03dde8a0e8941d622aab60e91a5d028ba83538e88a050ed6832098ecaa3845050ec78adb52b4331a8335255066111107bb53b42efeb5de03231bdb))
(br 134
(br 150
(k 7 13 0x30990a46126348e279779184a4e177cf3330344a47174b025330e50e79826239e33bc0d27981d0c270699d580d55a779993bd3b48f6c311680c4b172cdb666b6377ad8bbcb6260cc533cc399e2ab4f184ad4aa88b68a2da4ed8a229271b)
(br 159
(k 7 11 0x291885195428e92a8d152d45246a143ef2aa25aa1584b25a05ed52aad09f564adaa4836335110d64d4952558a7ccb92ac6465e2a54f996ab39f23a3346ccf5b33d2c4b0dd5837b75a6792cdf0e678d5a98278dd5b2cab4b06d6c78a2962448f84c4e014e4cc9e2392355)
(k 9 15 0x4e260981d0c496791866599454ecf9e33bc2737f0c133349f4cfde5ce987342a73f8cfcf3186bbccf0b70d1c12e7a9c7c131388a1c98a7e9cf11b0012a93892411f530729e128c435d3271b13e4dfb3070183d0cdf2799d591a6191dfbd8441fe211ecc3124e198b9f9a61accb325df4b04a556fd993c67c2cd14941131cf27ca7f4d6c655588a5cdf306d9abe51cb98d08c66aa364939a278d9ff16f93f14abd3cb27992bb66def5279b6dbcc6f53321af1ab2b4b32d21e7b0c6550e584a03b373d8603e5da966b517467565ae5ec83d44e25e786555a18aa67666de1b2f7cb527c89eaccd30d6e9bf966d767992df6b99366cf4b1624f27b8fa98ca1f4b33da6866e993bed76999d59be2ee7b5c451953d3e2707fa7c4f3df4cdf34d3c1d27ab1b06c526bb3da68a4f994746999aa966cf6996ad97a9eedf0cb9b660d9fcb164cf76fd59aac99f0b73ddbf9e0988c3da36ab2f8b656f4f6c2d1a85a5d0845a9e26088d48932874a44f2d1b174652e904b50c248f9da8a2c2460c83a0fab104ab3bcabd7034821eb451133cba92344611ca36662efb5c655e882a38623e7a588e238ce76ed8454704c820f4b0a48e8632984a2461290cb34ed1133cb104862f76c2528e599cef10c9610a3972ad611b68eba56825ad472e4cd14b95931427ad065fbea5446c5e908cc52068a4b4b59f1042dad116a74c45cf5b85)))
(br 167
(br 109
(k 8 13 0xe5ce681bafd912cb22cfe9044b3b2fe36a198b4c510764f486621fd2629fa98bb24b0a0ea34dbd32ccc59e255846f99a6abd9c11833c5b31659aadfc64168a4640dad51cfe3ebc5259d314ab56e084a3385278b77b66742c9f30f38b4a6d40432a9c94151d109b9c3bcd44f4c998bcdde351f58c8023a7e19a0c898ad30fe2c1daf2cdfcc59d0fc3241910d166b157c196617af15106eac8ba111dfbc82cdb549)
(k 9 16 0x8e06a58360ea47778124202809bbc44fc7f2590c62c296f9ab53f293643a11d2e0651e2cadafcd377a2d5fb24a0e806d4e4b3128361ed19975784b21e9adc110ca3c290a1293c06d4b4258c9727c43e66ef5e76297bb633b26e8a64b19912f6d4d4d31c94ead351942d3325d665bd59aa995abd4e96611330443a119c8471a5a962cd3a7225494cc6d999aa38721c8e93a4f55e99884d48d27678af99636a42ec96a193bc894a8d92c11196b52a125b80a112534c8e6a02adcb44cd355939fb097ab509634259d04a528e428115e642bf166a5634654ea567cfc191670a0a3f54292811854e8699833850e894bc129c8958d4b2768456666428951cb4bd64eab52ac20ea7494850d2e45a43a55f782404d5449113c1d5691a0a670a48814332b4e4941b3a3088f3a5a1995a9e46a847e3568612a7544d564b36683a470771494470362a2509e2b6b5a5a2c58b4221a86b4ad16da9a83a4701b5f28e5a3595493343212ab6456a108696a5ab15739a02b14c51f5946f492de87f050a82a4b5a108cc3421086e421a7568ec2916ad11c3b0a5a23b4c1948b29ba49ad0750a49b53504b3d4251a96a7da3bfbc2528bf8bc4abd7095fbeb50612d0a38bc4fc41d42d6a871674a73f81b5e11d26d4af9d9541))
(br 79
(br 137
(k 8 15 0x31499ab539936e2e46f4c1d468025d24894fb83c5569e0e5eb3c59de6649f343ff10949267b267898b0fbe5b894b946aa91a1549cd0f99339a0edcb09924b12c7c410f596a3a3620a5a399adf0fb46c97a6670a10ed46c966d74c336fd996a1bb77f20c99330cd3fb6184ccc953a7e7996bb636418d6778ba4922bd92f048d2386a33db20c673bcc50951c99334b2344a27999fa40f0636218cc471babaf)
(br 143
(k 7 11 0x254f104ba29988a6ab9a6691423deaa84f1a321286c8a24ae8c5bde0946cddeb77a6b847341b5d55970dfc5453542fc55d066b64955a9104654537cd367e6aabf99a3116fba3fe6a2811dd0a699bdf9a6e93c77ef554016eaf4d4b91ef7487cd7b7c4019de115db5)
(br 131
(k 5 7 0x943f2d0745a920aac832310e62c2396da8960daf650144a155d)
(br 146
(k 7 12 0x1a874412eaef2e45a12c5e6a1d0108d77c6872029f31741b352cbef37780c9da26821d470123f27898b11304cfcbd4c87a584b9fed9743116d88192d4f1b29b288609124ca9e42996c4820dae948fbc4527b28bc9daf6148d4822620a585a3520a98f83a374d4c5428eaa8aa1d064bd64855aa09a65893e441327da89edbaf6508e362d077de97219ab5d33)
(k 9 18 0x4ca7c4f2d67d336e1c954536266866ac0d1c8a6bc1b2ae2d3201cd45246aacb4729606d1cc314c6add3c350e4c44fb553034afb54c9f95e1a8751c973f0cb326bd899b5f0a11a1457eda1cd6d5843f01a66465eb745319179a81b470e77785a2f350053bc8df788e2200a778eaa9a60cb290e3a1a897bbc8d9cb3e465178ef16cfc401c5214ab8d11234d4110ea3956af291e21293cc56d9ed27d5e5a870529e25ab9e6469f79523a4cabd945e58a9eb85a1d336a4359f3651b623ebabcb4533429450d5bbd54991fca61432c883a2d8504d54ab25b54112f8a57c2af44f8d179daac8cabe22a46f0c1a5ed4507c661987c6c8b6a5493c1a52bb7260836454cdb88e23628265bc337784edccf27ade66d4b96298a5bda9a9ba498d1bb6a0d8ff1516a4b74696eca5aa3514975db110c655a9983d4479dadde37561543c45e22b2e288a2907a8d8aab7722a9775ebe0ca92af3431dd1050e3a0d0c262c38e9722927d0734cd309ef74873f96da80747199320d1f105f78a606a08297ab55907c1a2d110cc7e3aaa2388e8a552f40d5e25b91f7413168863b2e12af4271d364b6d50406a08cd0eb30a4ba0c470750e8a4ef19aa8aab212a4506d4d4b767a1cdf5b9f84a1f014c43226714ab7fbe37b4b912c836a23df11048fbb7bc2a92e1c663a1f8b74d9c59112c7f7262cc869724158968a623c59fd5eb50fd5546125bd225932ab4729ded1048f7bc472dbd6511c435de0f90e1c8bbd10cb443ab5db3)))))
(br 178
(br 24
(k 8 15 0x128a44e2287c8e1387e77cf111482470bd3c9de251fcb0b4251fdb08a0ef412493c585e0be79cef458185a410bd3c2927114c23e139d14725e096cc7c0fd993cef0419ce5e178778f9668e06f6114252d0f0b82e11277928c4724927377a7985220a1ef2d483bc27ddfb9cbde32851f0b44e5eb6089fcb9569693b6acd38728572875589dea2ab3d76a61abc1dab990a226db2795e4e522885c52d723872ab592544584cc2d0e99eab07ccf470e50f8b660b47f2d141d0f69778785e2c0eded07ecc9da5599a392a22c2275e995b5609d78a14fcb07c722707d994a596e11cb6cd3e377a28cc5ab65982eb61c9fe75ed86122ef3114673a72c0ba2a5825168183adde1e0e8a41ead0c0385ca45e078bce4a20b87cb40bc592b564e2da7782356665983a8d274b53)
(br 46
(k 8 14 0x4b4503a8a860a296260f16c5cc400cb35bcca1a2974490487b4121e4e9218ba59493b4962097b5bbd2c4cdde410748e0e860194c55eef176cd0c3c073778752ca62e5a288045201d14b34b24ad8f65b9de3285d123d8a516822601d6c2d20d5a9939062194c29a8cf19de4edab104a207cef2194f2c2710cb56c452da7780decbc9e6299239260eed9abc17156cf6da61953a3a47cb174aa34ed4a6a3fbc046d44f2930bd8cab34b1fe778cab6bbc1d0ef3f972b76babe779aeb97b00cf6046ce77ed966b75b9902fb6cb2cc02b60ea5968ca553355ac208aa4b36a5a994a4c55cb06640153ab33)
(br 2
(k 9 17 0x166b79955a1c0f0b988260305d0c949decf5587b5ecbc1f07e76a778292f031248c9955a1ae8072083b42089a297ced094132a978eb04652299ecbc0d4453218b6cf10eaeb4b508b7261d0b173404edaaeb4af558e93ddbe2dcb9fc01b5dd651ecdeec514ee5439a299b647baaa14c242d81a883d5179e0e90eae34ab08e0c1192d984b433a7204c3e24919bbd0e7688b232769663b56cdde861e04d04b23d91d165b55d68b57b45c48f65b9510d561cbd88eb7720627906b6238194c116ef431d65a0f97bc22171284a622a894e4530e85c5292b60b93dc3e262d8188dec9e65ef1944a72495b10499457b9de44ab4cf61d08836716075149283254124f53ab2711c474511f6cdda3087e76e593a4192cf7681966cb1daf603c7680d6c0f5babc010ea8846530913cab0f3bc6e9032d85e1f9da278ca27152dcefab33076b7781c079de5aa54b329ae50ca953da5143e284a821cb4c2dc3dde3e61b3ccfdee0b44dbbd3f9630eb4874ada9bbebd7acf72bdbbd864f3dee03b77af530dbbf5c29194e42947b39d20f52d4cb9665e999787bcc3903ced4a427510b634135b04c1e8e3c441298860e331943c1d2334ef27ab4b)
(k 9 15 0xe568f85c01430823e43019283ac2e1507c0ca4276cf19de0ebab21f2c3da08cef01bd9783a08e768b63acc45ef1d611819484101516768cb450a8eb104f6065ea2277ced08220bd9781806464ed01a1ae8aa11846cabbc32acc7c5e53218eb03a9de8610f77ad8ad59c591818b31f1796646f6722788eb62491c8c2303a18464713ac1d0d7793b441131248dec5910d565b105eee4231ed1cbda035a5588ef65b9513fb623bda2e240c0102ef6060fad94c47431d65a218dda620e9683da655de52264eb29952ab9e62aee55a89cb0e75c252395a6539b31f03a4a04874e40e9296ca45c2525524315d0e5948d2c291c8778060ef0e900ca638ecc9f59918a2aba1075677693b4096e91de0c8193b4f7bb51c238e594650ea09647f0ef5d0754223555de02904a61c814825300ca638ecccb2756a97b3232769779f79661a223e22955960f865396acb321e799ba6ad973bc137b0353bd6cbc9da2291dec9da960e90e8056c5ccc652088d061fd14b3513307c1265148ca49131778a4cc46f6046542e251884a7244a552453335b03b4cc2e93341cf115482f6228cdbbd6e7781e68a5a8b594253f8750495494b03bc39d3ad1156b4231506ce2c4a9956c95009429ea64e954cd6eb28d3b595332e4adcd314cafc4b5954bab27))))
(br 46
(br 200
(k 8 14 0xa1224a4cf4496832539699627dea1683bc9e798ed13c5697c683ccbb1ab11c6abbc274f717c18451f8ca5e373bc9f3d8188a0f06cbc8b1717799f564ea64387e9fb301b271e2dbaf2bd3e2fc3094832d2b4c4252fcf5b276952b650cb82f060372d3bc36ba5bacc5bcf25d13965a65b6cfd0c27fef6e95e44dbec9b2fdeddc11fd5faa226df340db56dd7995259a9e5d3e2b6bf347f57e0983abb64b93b6ac9dadb1bd713e9ee53abf6c6caf5bc30044f5de174ed278b5cbe33e367b1b74e5bb6e5ca128cfcefcb33)
(br 222
(k 9 15 0x674e13cf153d0b5e037732e0a55a894b3f7aa52eb64a8742d89418dd79fbcdd5aea8f77a09e48bb834e3c4553f7af316ebd3e609ab4eaf0ce7e7892e3f4f8f1b31ec0d8ef4f9298855bb39e227896d56367b1e20d89c79db8a9114975ea79e623a867893cd6e19d9bd88ea78b12c1b27264ceaf5c4b3d97d8cd8d29d94a95ad0cf30873cc8d4b45cb8b35e6875b35c451b8329c5a53acd2ca7508d96ccf0cb9618374e2f96f5d70ce7cb5b73f93cc1e3bd4979f3f83cd57ae23aaedf340ca39bd75cfe0ddb836339fb113c51c8b0f3d72a4331fe278ce74878cb8337ee53b73faf306ca60dc1aae1f2c098f34ca1ca22d91c1d1aa88d90632d1c6c1b532d88eaf074fe824925cfe8a865a1165c1ba727790cf7ae55d79f8369520e64a727cfe522ef316511c89015529ca7c532c4456debb31aa88227f4133db)
(br 189
(k 9 17 0x543a004bbd565b1bdde2d90c3a11130fc860e0d811455b0f0cf455b1716c3ef45188d812852c898962e22a187e1d16c5e1c1890614ad7f1febdfa83a5ac49642e9f8894e83aa1f8bb6b424a02a86077bd9f8ca96261f864308c854651d43070137b495451143efdde9daba3222c38d81b431952c3c54a5d2c5cd42353c4c29a29633e9da362d8b825b2eef1b6ca6a0a8e9050c1b4188a414306c834305d6dfaa1c1b530f20d725cd8ae91a08d88834f0fab2d06c48d393e0e8d67794e9629add992ea7ab356be7885eb3e4971de5acf306d574fa603b672e56cfabc48e4af453c5a7db314b95098b4e831b0b52cb32f55bc3244ba0d8b6140f35586ba8d428368b2e2394edc352c9779445b3f96299841ea132b76c6c1b1f7cef3f0ab3c4f64a9976e64312b6ccafdbabd73313cc6c1da974533ed4dea5bc30033bcb661aeb5ee57a5ca64be18f506cb64baac7a9aea715493873b67c836333d84501cb55a79ae21e593c4a219e5cef276d593cdec335bb30768a33cc45972daae2cbcd71946766891637d6b4b5a116e0c9de5b16ba6d75f62da0d173dc9de5b9d33acd7698676622c18135b224ef1bbd156c5b83198786211022cb6a228bd6c9daa26bd095e498319e2896b135d4cb633ab27)
(k 9 17 0x2d45a9fb28830a1246d744f12634472d8398a862388966fe8a62a14152a83685bd20adebcd0828a32a16f498255bd7ba2ade88a1a1d09e36328050d74c4ad1ec7de8a4eb5b470c48a0309a78451b09862410f03a8a41174b37784d160ebd9bbd17624ba1d14fc4b2e8028a864a208740ea588886229feef276a2c295b032bd0654d692b4e2e53c4a57cac683a00a3b779667c479da360228e96831fa53b51dbbcb2360d8fd6c4159a18384a032cd6c8d4b298b9064680211471b0456ca606f77a187968052348bbbd3b447db0244b3e3646a76a7c7e1f86d2d3bca60682a3a01430713b4b454b28832e96236b4973fb29043a863d824fc4c1b03686ba4186cb404b2a587804e9977a5d2c4b431735196265399f963b4094ef2986c5114ee908a363b67993bd165321852451b971ec1107cef1962637060dac6ac679fabd6cbcaf6b8961b1da2099e965b8da77827ba67995e5f6259ed873cd7794265076875cf9114778ca22d6a24a9a11b2b512228da7583bd12f68b13d317a9525f5ad59e78923fb74f87e45af5b16caf5b8d99e419df06178d4310f4ed58d59394edd4f8bd4ff567ef13f66bca1266ccb5a7279a78af3b71fd5e53a591244cf8d952b62f517a8e92de79cf92bd6e08d38efd31048a50a7b94f3cc6caf3fa59424f1b35bc33656a912d4bdaa6548d67cace7cb3975792ab97fdb12c2a5d08a264bed8d8f6db0dfef20cfc9ea7b254cbb73237ad9b6c4f57ae54bf7b0cb16dc8966db116a4139dd72779569e18677b5c4edc1307836fbc1d5de0e90677cb83a652c966c260a77a189425899fcb33))))
(br 24
(br 200
(k 8 15 0x148fc4e3f5e794e459da30a789c7c539292a891919f3c5960e56954dea314f224528ebbc9531596ca6ef13d6876ac190e45e9e17a48ca8e248a48f7c48956a9d44a7851f1b0e4dde3e6efab0072d14a385e471f7b0335c174f1cb16e1e5ba7c0caf30aef7b0643e66b5ead960b8076e768322c93ca1fc644ecaef1b27ca7db276d594eaf13ede799af0628a7c9f973bccc0faac7d9bbd4f3c41f6d9af573accb2de78ce94581e5de339dea62ef0fc44cba0c673b76cdde9f6d8db5de479e6360781f3b4331bcb432b42f9dfb32f8d7a7c5e621bf7efaacb3d7079cf83c5be9df5f9a1fbf7daf6614d7ea81cef979b5ecd3eab57e084a42ae92d50a45dfbbd659a8679802569285a331a064635a833e21177c7f0c1906c9445178fe779662e87cf5b)
(k 9 18 0x2a93c9757a08aa7232946a455c90c6242d1aa484a1d5927c657da1d627aad7a8b35e16474a91cb2e28975506352ca0eaec496a072bf7e541d1a8321717b28353f6b20e8d526b4cd0cc6b2e2ed4d08d99e55e98ab7da69d7cf327996cf63c4b74f9072ccf0f9cf30f11072c61d492e9fcb65c50cb3bc3f23bd83e275b03e3a654b054ca8766589b9ed52e09a77d79aa55aded51a6fe2d4c190a5c81ed48524d7b0654ab2ad3e74ca98333dbe1aedd98365b1e210c1c1b7de438084b3bf2eb5147b1992c0fab6d8aa198a9564aa58eae927899f062d9ec39dbb316c78a281d33e4ab9d6558ef05db63c46e641d1f8ca96559985e7b2768fd566607a5ae90cc5f320f84af643194411f4b07499a283347064d4651132c665e4b8e8dd3845239127e4e527130944e6b97ad862089383c11248ba584f13b14dfad4488f4e3c4970957a893ae12d3ceb37389477b2c6e2c3f1a662469c80e19470e45a4aa9d944f33923c48cb5a3e2a9149c110c833567e3607c3236064ed12e373cc5de9741ed8bb44a31169172c00a2906ad0c0119464191c929523e3103ad141d3f275bdde0b81e3e2722cfc1f138fc4f7b9de0311c3e1a8765431892ac8f5a362b45c220ba54752c61b6d564ed55ce59f253aae79987061a90efbc020ecefcb3335d96276ed86796bcc855f24fac50f3c50d841cded06c411906445140c8d914662093aa81e6ef1b07c9c331111464d42f0d8cc5b271516cdde41b932d9f120cd6accb41b18abbccc6517208673bcab951d53))
(br 109
(k 7 14 0x152ca0cac96a8266ac41b1e2d7830321165032311de069796ad54308a097ad559b3335aa7ee66af88967bd90649594193ef8d2f8b0d447da1112dadc815350fc74025124832b2334647daaa220441a662f41c5154fe85126d5832a1984b5ea960a2e2497154036aa9a1)
(k 9 19 0x5fb2a4bda3eb72c219a09244900ac882471523241064fbcc47de3db7af343da15dd0d4391914472c26ef3092def0721cd48c95e8b0e69d6a4a1c89584b55498de9523da1794c86fe1a3fabcdd2e41b9b523fda96972912cd57ba1c89715aa1f6b0866636a3aca5a9537c58a0ca096a9224ac82edb610e4410914235a9488c8559449064fe47652c4d4495a8a96d681a0cdc8b9a9dd035223efb9cd0337299d50f9964111a84a8259b30d4b232966cf2ccd6583af3d5e21cf9bb0f72328cc834f6a1a84b72198c84a826dae487191f6a08e9526c8cee8ca548c90434d92499491128881a9941cdc536d0e4100e025c989246519390c432069cff3064b23e78a074cc9e3ef218bb08322db1ad450fc7de72048fbc64b40d2b4d435255aa8825893f7d6a8524ad6116a6ab2578d4b22cd383c4012f05d4ee4195cd6a2c696aaf0443a5aa096e08d793eaf3ea9e20a7d7991afc445d58cad77e79a57d8dc83e6b1cd0672e32e697259611677ed4192cde9fcf56cc3f4ef0748ca62c9f89946cbd60ad4ce9c3f1c802665efbd60e84454b92ca64db1d669f30d6f714b72c62c310894e3b6a5aac704c113ed59ac5af8917b2e4f89f2f9a66b7dfccd24dad0aa836b50766467a2906a441af078d884a315c972dd3512e322516a0891b916d04745119acd9833350cc5aca4cad47433590cd6a834e289047dc51fe628964f59937c42d0eb08c3635a1f832a2591f6a0e2c29beb767963a66293ec5b933e241d4933d66d4209441b4ca4e684a3f5cddf36c360e2586d3ebc655c8fc573a65ab177614532295a6a188a861551dc195))))))))))
(br 128
(br 96
(br 94
(k 7 12 0x1946a45bb178aed9f562e916be768564adb83cd3c5975e0f10948abc56f76375af111a3c4c5d7df3560f332ebc9eb6ebdc32c79d78ca45bb37c4a54d7d5cf9dde058375e0f1b7132a47222e98b999548934a5acbdd98ab13f7b173eac4925d9adf6525c6a294526576df6cdb558babbfca1cb4c0715aeefddeb2dc5e3762b37eac7792a5906552bb4503432bb724ed5daacd44ed5daabcfb3)
(k 9 17 0xbba65e93b44512af10e6f5b29f760c21ca1e1d63e4bd2798f169aec6cfdf3b4b51e78e078bad7228b67685e33bcd92b1e7664b85da9f5e5793c6779beaf2b65d98c5658133c6bf1c4517b3ccbd4ecf1af03a0f2b31c619d9e230e5d997adbe05a789e225dca5f76636664fdf3b8f76bc42f53eecbd56e388a2e9bbb387332d56252aa4fdea597bb2d4169195aa51b2a54bbf765ae381f670e178ecaf44ef99b30c3972e67b636eecfded3c72ec56dbb336c4f19dac78f13c8adbbb13b516cc3c4534c4ca16de38d9db2871eec4511c4c61c7af1bcf052beafac0fdda16acff785a8e62977ae98223e78925d9d2751f8a7cc591953a724a9085e8a0ea3577645f35e2cf6b8bc77a8019ddf18b3a0cd16371c9d2e89dc78d13e3c572c1b377a94ac8ec53163435208c25b3b4611f53a8d392e8baa5469088e8d2d15bd0168a7908b3a2ee786a5dc5c70e48b7624d4d084fde659b6e1ca527b996a4494f1c1176ed789bbc3902d143c37ae07aef3cc42f0bddbac6f7782a0b05f3bc166646aef4f0c2560b274614e869986f1ebc569a9b6871d265940eca8731a352137c9d5e2872cd3b9e20b7793ebcb4dd66ef5e2870d46c355deba0f56286acb65ae58bbc4514ae46cbb65878452e8d8161ce1ebdf7785dd34f71142e8d8cd7bcf30bb2e66efbcb13285520f34f35b279878cf7255437646a472cc54ab3c6f578e32a341f3952112a29490f9b35948232a3584b44b9896cbc5b266e5a296a9903e5d74912f16c9777a059892297cb33db1146e32ec93245c50432ac2cfb3b7))
(br 131
(k 9 17 0xbc4392f1c716a92411789cdf8a549208e441639bd7892411952a251fbeef1c12a4906bc8b4cdfaf127365ae1cdf996c7af0ab3b42d12a784a4e2ae3872a965df93c5775e4ccbaf133174492085a18958ca469e328949eec130e49efc2d2a8aa722a8b4cf1e1c2e5a250b442ddf9f33b41f29ea688658712efcf9dde2f18b2769fbd16bc45d5aeb93dd862ced1ea13154bc62cad4598afde7ef5e37658aa56a3c49efc17aed3c4d11e2bc6bc131561c9d6bef322d78e59f89d609a76b7e132a151311544e7e13d54ca721f84a729376249571c311448e360e5249c2725434febf3ca918b2a56d487e2519d2dd8b595156a4b5a5bf2fd6a1cd8cbed85d1b899b2131071cac2d09562db391b8ba2d471b2a4824e8ace61c6daa8c41329a091c3c252884a6e12a49049c1b11e768af6ce3959b655bb33c307e9241294490d8d1042099944cf3fcd2a52e188fef5ee82a198d0e47e1aaa0e554dd510c46e0d3f650a4aa1393b4bd25742898eb555a91565cc1106d6642315846af1b5ef17ca86e490debc4920dad2968c3a50badbe2ba506e56bc41249974aa1b52f5b65d9725b7)
(br 141
(br 166
(k 8 12 0xc262aac234696a4855509581d275b074a212ac97eaa360e89409552c9183aa67265b6455bd09ca3bac1b1ec738a253dd63dc150a2573d4cbc50e4a253fdef224836c351124b694bd4f53753d5549e2c7fdf766a17967b21a9f7e597659aecbd5a0ba102c3c6bc277f116ada296245954b5c507aa2caefcc50b23d4b112c598a4e36008164e57562f72544a3d4b113278aac9ebcfde550962c1d27bb176d99f8364ed2b06cb78607a8dd785645b347)
(br 160
(k 7 13 0x4f872349c25144778bc42a5e077b0dc22ec87342bd9da1a8bf2c2f07684c9ebc2c93838d88704cb4bb251b2fc7c6e0d978925907d768a4eb62a84ab2128bd3c5112942aa6a0d9b836ab47174a1c2d038789d04ac16b1c6c3ce3977bed70f31cd95edfb5c9d4c0ceeb27681f9da5f562793b4bf2c6fb13638d8bcc372847d8ef31c6cacc7bb33)
(br 130
(k 7 11 0x369e20ac4c2b27bf1bf4206f7789cfc330d8a8df1b104ac1eac5103d6ad7eaa37db357fbcc155e2e58b66ffef3f796c7a84a2a9589246094fe7ceef0724a9e0244a7e22adaf49eec5e2bd2ad42bd2ed7a7ed54331586d82b532c47761adefef2798d6a429154ccbd5088ce4ab35c5c7)
(k 9 15 0x2b114bc5d9d25f61c8aa561789ef9fbf1dae16e7682f664f0e4119baf1c70dd7bbe1bebdd8ba7ef68b1ce42768597a282fd12d32d8e375e6eb0b48a5e1ade89de23ad4ae76d783e6ba993b41e560488a1ca3ced1462dbbc6c541f0593b41e56638733b4c76b8a8dd0816532769583d5bbc6c1eac391156d3c48dc716c560ecf318678d78012dced3547c892251156e7add976208ef30d98924513f5c5bc7115af6607526bdec0b15a342fbd364bc41c0b1583bc378e29ebd083a148580e9da362bafab2718ebdbb37589c1de1b5ee0da78ef9af13d6f5966f8abaf6659b2e5c058dc7781a5e1baf1e6028341b22e585ebb03676d786e1bd78aa35c70d75e841b30aec4165df88a41df278aef5c4f13d78ad585eb0a7981e7c49e7bdf7589e766bcc0c85e7689c9e0a88c25af4b8fb0836697dee0a88d8ebcc7798a1d1f596aa5e036789fbcab8e3e9282a23639bddaf133094628881c2c660acb69e23beccabcb0dc455b0445e16458948c2533bb07488a1aced6ef0962c6c06ced3307487d4cd17963fa958d6cc2559ddef89da3bc5b1e63f15ee59163f1de7772e6aaf435be254889522665af49e33b67c94ac50d6f47a93d5529e262dd9391a46a769bcc9c6c9da564ed33ab1151a0ab15522cc6954440d14839624a4ed395e20d95646cf99da15d98721de4e3cefc0ef058f12f58b3c4376fdd96603ac72cb19e2f634492251eadde2f127ab04a1f63bc5515978160e4ed6ef27cef8d8b61cb149c788f3af17881eb3d43ec3c6bc1b2ddf81da4f5602c9eec2d8efb3d73f))))
(br 151
(k 9 18 0x1ec1e0a9226a49271562a4a9a9991e492d02e661885a28308abe8a629bc96482493525d1e41650641707a9956668a2990449232d3924425584d4350a8b4e54c67adf7ba7699a2a3165c7d14d492a32b63ef4a96e2a0c8e56f644b9886684488c867539630d7a298a8d548e4292ea358a397da628726b7c42d37491b62a229eb0548a45b6cf9bef01d2e55a5c54788bba2184d48b5a8e188737b48d328a8ca6a109f7924a9010ca2862290086a32ba7e3648a94330d9e4136ef5d472546a1cac862ba19b2a7815c885b2eca0086574fcbb0fd16db2355a4e3657a5c4cbb0d998d5c518634bbb70b452ac95be656c685bad392555a29b70a46b8a920982c56824a1982d314f3155268c69f8a56539095643e83efb6a466bed911f43db9a62669298a5fc6a546514332283c51c910ca84c5973f5d12a5d312f69286504448b2a51a392ea7852390a574fc95148366a923092e52a48a7141e6cb5ddb862721fb2ea5145ad496a37b7412f)
(br 156
(k 9 18 0x1946e32938310c6651e0bd0938f20d0387a99433bcb518af4870bb28ca5f8b39f4a5a21d55f479352b01a2a315568455af036f4553297e6556a29899916345ed6e2ef5a99aa964793f0f6fa924629924cf5bad845b7370d73fbe622ec8aa3f5b16e464c9fa499eb7158b2662491996cf2a5145dbbe7f3e6768b6b75596a7e1596ca5229fcf9dde114499dbbdc7d02554ba025e8ad4531170c4b44516872230d4fe1e94232b6f99af8a22ab74cc51bdbca824d6adaf5b31e188463fa5126de5f6c5b24af43711ca9531e3f7d5b0d9f438e2fcdc492319eba7f161f986f86a2529752a4a9aa492aa6549b2dce62549256cada101b2b5e8a4a8d40154a29f938d956af116b4ad55c598a2a9196a62d95ecc8462f6d4ce5c4f1b89e49270dc84af05a28564514edcce55845ee3892410c5149c156caf53c3f19d99667d09236289182e1e94b91737ccac578da1c662d9faa88a5524e29be568f516f1c012d93dbca8ba0d33d6e6a0db3d14b767aeb09d3b42c453fa12949e59af10933b6dd872e6f31f8a6445a10feaf3d87165e0586c3f331586613dbd79fd4b6229faf6d424db88a23d3ad08c372b19d999eab16c8a33ad8f06d1f162f136d876a6ddbcb98a2a915f887c6e445d91f445b93f31f58bb30e2286e5c1b11c5d28362b036aafd41b14882557ea2a8e4fd9eb154370b20b45647b618b88a3f01a125)
(br 166
(k 8 13 0x59a96441b1fd792aa1b54597e6fb1eccbfb51f48b6e0dadcb545a99161da46609e4ae9422cfc6ca60894caeac4f3c98a8d5ee3d088a2d93c576a3ce391a53c1ad24425a1af390c5665a9142313d99b76f321ab2c35072d516635606d6e462398b2c35bdad2445615892451b95af610cb6a3dd98576e5a87f672a6393d53c6449eb2a5ac6d684a4f2e55b1a4f195af13b58e363e8589e3f9914c913f06ebe54150384e7f1a298fe2eac3922d22a21a8fd54ab458fa231b22cfd0e9265abd169417129e459a2aded49d21b06d76837575e2ad248b45c7a12f)
(br 161
(k 9 16 0x11c6e5a9a9086a955115a6a4e55b2c06a7793d7836628a0741b5ead0748b322d55edee3bcaf9ea5e8dca97a22d7ab634b327ae5b6e5ccc972396423491223a5ef06d287e00a8984935a6a5082ebb4c35b9429e315313c7897ba252a64637eaa0d97896aa5d918f0e0d8defd6c1b3131d53425fd7a29bbcbf0723cc4b521cc5141b05e7690e62aa4ca5d44bf36e5cfd94172795aaf330654b7f1a7223c7b91af2cd5f2a2e475a2bfa55092eab1142cab578e96e3c44530d6994950d9e48db52be45163cc7d2eb345161284643f070cd3cfd9eb07781c361e2792bd6f2259a86d448db9e44f3dd78372fbdc0dd79436a0fc74cbbdc1b0593cf59fbdce06f0caf7b1ec9d0e2e1b34aad910fd4aa197114ab6a0d8fe2c042ef975588ad1a1245174a2281b7f2ab24a278d6a945e228999be7e87b3182bc48bbfab2cc4f52c3e589e2bdc7b0baf10cd423cc5e26f795abaf0fc622eb373a292e919da3d43f22a7692a33016e898b6cbb324582af27b72a53c4391986e5c27af06e2f0caf1993cd6b0e0db2edc954c8a945a1abc72f)
(k 9 18 0x3c81a912f79f79863a4b4a3c952dd096f544a554a996aa54c9fb292e36cf6366891a492eb2fa129563a5486594a5591f5ba63d0a4c69220dd09941b5cd281b2dd4a8634d50ea3499ddb54521c2a5f98897559992a6a311bde9575e0e48f7a5bd78bc50e7b2f6ac77ef72a435bd02ebc1f2bcacab0b11ce92b55205d78ef9ea2ad53962991ef497312d435a92deb48c7e28d4796f2a97af1b2451a10de95afbcab1514566463132d2a97af2f1530e46bd933b64ce189e4923d5839325e24badd2aad232d53215ca8675a620cd6f6a3d8aa8d33a956e5af32ac2a55a64c3ad25edcc41b06cf752ab56e588e43a36a55a9519666f4638d92a2b0dc2c9ebc788722d6fc2f133b32325d5a95310ab6a5ad5ab72cd5469ecc93d8cd7888a3f168cad5837875e32ad45512cadedf125d1e4ca3ea4990c6a54caf47a7839af7d0cb33974cda8b202d488f5f1a66adc0ed4abe349946daa284e559998eaf4595d961))))))))
(br 132
(br 160
(br 108
(k 8 14 0x172335142739c5156241eebfb112c4e379d2757e6efd711dbbc391da2ed1337987b77dae1ed6baf32fd7e8e91ee24e58d8a9651521e659469ce292ea92cce6c4b589096bc41b1ee44e88de747886e0f8defc39d713ac7584c7b93a4ec6ef3931d7e0654898f19ea5f84e7658a2478b2cb112d9e7849ad6295a471e20fd0f1152363defc1fd706f2c1f194924f66fe06ca2260d8ab6217208ed01239288d8e92f)
(br 84
(k 8 15 0xb44a209a952ca62872b2129851c55288a5b54f27593ab1ab4fa39f316476471baf11525ca22c906fe14ad4491b721291f14c5448368e3c4dd64be8882475e2239bdf8a31e2084aa247b3bd09c4a25cb84abc43e472f892e5ebb9f22ac3e3bd394471d23f42c57891d2ebcc4eac5788fb03f8f3d455bb1ee2089459679c8becc1c8f71b24ba2208b39ebc4512f137bf178b3e3e845d628ca47be64491c4c17a880851390e4bed45fa883e82477f311446f3be2c13fa393c35208793b0e9fcb)
(br 100
(k 7 11 0x66a36a42559d28a33e991947ea762d208ca6a24834a5257de1689e76de872b135c451ce13b5c7a8d94a894e83bf15633d41f28e78bd41dfae3bbba1184b17ef197149614508099ebf1f0d544454731)
(k 9 16 0x13cdd69d63ac170f83b51c47371de0f8fbd3c6e3a4470f83e379d607c8ebf2fc3e47d707e3c7e81fa10de141f311ee3a47e923ee709d3c452e8f851bf0f91cdc77ced2f58025e28afd3c51370951c25178326e3a43711dbbc788eb1ce0f86e492791c778aad323cf913c27dd65e87343a24fa84defc8d698b25d1f2f51c1f1b954a1479d60f87c6fd2e479f3ae56afca5d91457e628537d769da11ee3d4450c53c56968d51c4f0621545288ed2fcb12e9ce0c8dc778e72fc459d63d41d03f42720fa08dd37e0f51f2f1779bbd8186225025443549208ba250c44a184d46c3c1e33e8e0893a5535288253549095120fbfa09383f146942cb7e3e9528fa5d1465184d4a95298a883e5118a4952c5412f2c51220bf4e69122fa911d423228c29b899824111c827df7a4f113977ae6bdeb3efa109c370a1759c83bc264a6bcea24545d3137787c5922aef0724a2f030545e12a1514254127dd2174a1bf2975c6c128daef07c012f872fcbbc01428ef272fc27df8ef13cbfcf5d65fb3f4c0c7a806429388b0e1384f6622a74dfaf306e0687138f11943e4f138df3ca1bb5e20ba8f6baf76f3678d89d306c46d77a7cc587cb3b))))
(br 152
(br 166
(k 7 13 0x5487daa927108fcbc553e9c8944910eaa03d54e4271cfef3f8fc74e84129d87e5653ab15164d5bf2845d157f1cd0d4730e3ed2c8549544cd1fcb3422e896ac2ec38954435428bba25e237bf1f0e4c2cd2e8d7a9bf12c9594a11f9e28499d17044b36217ac6fcc5255b)
(k 9 15 0x1fbd4a08993627ef410ad764b4e0f91f1cdd63f8f9279b4f7cdf83e2f1778f32c533be77c23af70b7fbf7ceb8760a85d7e725fb08b55dce92af107c5e1284a152f030dc3e0ef2f5b0bf1503094c2a75de761b97783d4c150bcc4df11f7c98fbac208ef5e33b455031044a1e57563fa447efa1df274b7ae52e38adbf286c41d9d2c42ec258a84957880ad88957883bc152dcefdf14cb78ed704a3bc3c45b7f27697dfd5938061c9385201171fca6308f8659da27288b4bc4c7d0b2738a7f25eecbfb13b104a228854627256288a2279ea9da249740c8e1c7d2a5954e32e289376b107c462e906f7ce85a450bb35625edfb08c24ed08ca460f8a4c4b15b1108d0a4296c31238fb1d625e9d3ab12fccb76fb4a15390b3a07d8aed04d925c8ccd312f50f0b8a0b83c4e1d2b254b154fa352fd524b1a8e44125c97bacab1e3622f1bb2779769c44972aec59a09dfb093aa51788bc65c788c24bdd604c799ec4baba710e77764a12956c22daaee47b352f3f))
(br 168
(k 9 17 0xcf5598fb62a974abdb0903d67c1f9b88a179e1f88f6efc230a3bb4bde0262da98a797eb9066b4ab1aaa86a7d246b574ab2855566c4271454228eed194a2023e99764276bda988a250a950bb21a508547de3bc466f762789f9e18a5812413f1426531284346e25d3dd8fdc3c4a1532358b7e5394c2d13858fa19d1379a1efd54a168ae87de32b266ae54e65dfa0d8888fb5564bdc89e97292f556ad1915aba52908328ab21f78d93d48ccbdf06dae10b152c7f0a6daae5ca11f8aa46334e149f4cdad29d42ad5d2e54e3f1bf552f8aad64a75f97b5a83621b8011b139d81e04938dc2c962ac6e16228dc6c514b1de4f8fca14b23bb2515772a113e3ca154df887192ac94ab31094cd12d0822628a328d504ab5fb1d54ad5face289e2fe7e8446049883b4827f4e5598f422a85e3ca1a71526f7f9e0f15f9435a0f15f943a2aa3649564a156a0d886e0f11f942271de1da360ef078fd2c65139d8ca592d5548eece4c15893f9655ac774ab54eb94aa929562559fbee294aa98f33c6528d289e225311fd592f63720fd564a55d8d399a63e098a4ba72f597525eb2ec6fc3523b2cc75dde8bf4b230d53c44b13324a24a625ed0493e4a7f5ac26e83b5b18dc83165c51bf7f622eee44131ee716940c88d2e9c3f4e6847764a2a914346bdd989b25519a132d762e906ac0fbd88a4ebc45b2ea5d6bf9fbd42a532c51275e213ca2ca289285ee72510fa9449d54a556968524720aecf8ba2a976a26e28554e44f27d42aa50a9544c73c1b046aa724b93ea26241db032ca2859494b556969b2a15d4b89)
(br 104
(k 8 15 0x159c8391e62ed624617308a313b6bbc1722846892d1081813bf377ae90e431108b8eb2845e65dc8f308cc27fdb0bc46589694465210387046720bf1e1c4f0d45f3d4351ced85e079e1e1caed0e0e71c65bb9f31d768f178df93e3d43c4c707efc7282739f3c9f0c2bc6ecb15dafd3e8723d7f9f3d475887c72c41727e7a1efc5b0ca737f3e062d71c50e7cf93a5e3763cc9c53b2ad4d78d0d4cb7a045140f35a10ff0eb12b4242e4653c28a21f314b064bf17ad8aa1083401193937696c440f2fa117ad8409d16c4445e626ef082066e2b07872419d0c53a226106e060f2f15ab)
(br 80
(br 200
(k 7 12 0xbb4e4cab41aaef1ce2eac744490bbf1337f76285637e2385b96f6bc4510ed3b7bcbf4ed5d9c97e4a0f165aec12aef144dc5edbb589384e2f7e373e29ca79eb7e2d6fca7bb2c72cad2c6ef1f798a2156fce4078ae9bf1b2fc967c1e24e99eabc4fccb0a38ebb5fcf516c2fbf1b14676c38b9cc558cfa1c7e1fcf516cad54dfac46c4928a7c471b2d4fe9c51146fc0f97bbdb)
(k 9 16 0x1de1da23cef0d46e2e894b461215de239243c5b2717891c5e37e5d929f95a5f82e9cbf3d9f9625de5b2c41637bfcf13cbf9de1f34bdf113cf8b697871b0ba47a727c62d6af1c7146ecbd27d6232be95e22f132dddfa58b1c73269cd9429bb4a958938be4fd788ca6f7f3d49d58ab51e9f13c174e6ca1439094fd7882c651f9bdfa5c0c5d1f572ad61154ba9f56c495ab93927d5abf1565eec4948d88a264ad67991abb1bdf9ba436be2d7474bd3ed962b917a8cdad246c4789733ccb956cf1c716213d6839665788dd27e16549b99e2f3fcf32b53e2f1999e2569941e22f59d22f5cf3faf13653eb1d12a4de7adf9627f1c7016fb4bd6fc7dafe39f4e249788bc6fc1bcf0967d0e2f8e69744fe89ba42cbc6fd0e7f9633ea54a63d69b25fe79c97e4b8d9539f124f86c4bcfb11a37e8d2fc72521c91a221fcef470e47c7d97a7db2fd5a6ead4b554df84b4e8f178b354b5ab9510f6bd4bf3daf315578d08965cd485a25fde393f948a13954932a5550ad2c274f650561dbe612b6d545e3fbe5eec7c9426295bb73e6dcb97262d293f5b96258d5721392c7f5e287a10bccfebc46e0bad3148962af1094dc173f7e37674dda5568559f156955aca2167d3a52678aa255e22a8967e849f2f13176e5eecbb177928bd5117791c6f6cdb5fe7812252e93b6fcfcad6097f1a12d098a525fa3cfd38f5))
(br 64
(k 9 14 0x5ca2994278598b7cc3ed59ba3c2ff16acabb51f6c76413eacec15d59baf115234ca511f51a2590594a37ac41288ade8b9276b71c4e8d84adde7658938326f566eb1c8111293af1058a9ab37bf2ae5d6c2b2fcec6e5fb3cbe146285e2c2fa62986e6ac6fae6af3c46d6e388a55eeb06c5e16588e4ab255e22dae4defcbf0242d2e1f3aba73f1941c9ff7c6dad84a7e62d0e78fa31478d698b42bc4d9175fcc31f563e83c6e51e4f5d7970fcabcf02f6e7c41096844127de9b641851744a7f4e6897afe41debc46e569f5fb85e4b274549d1d6db8d1227d9ea4e872b31a56178cea25543b6da7c451cd590a9f006ac9c2f19e29133f34fca14bc509ca155e78761293af143b6c1f4b7fbf1ea2f52e9fb912d8e0acfa5df4972e47ccfe9c1b8f097562dc783f3967c956178b1caf759439e0faad3f4e4397cf32accf2095956961299e6eb63bc454e9849f3ea851f62184fe9cab1f97858f3)
(br 72
(k 8 14 0x470797e0e55e2668bc6ff3cfc3f871337e9f272fcad5e22c6fc9c9de12a26f889e7cbf32e787f0e3ac2a5789391acf3f2c61c2553cfcf514e32856fc9d5bcf1952f0e1f91c4f3e3612b3c8d16f75952bc6fc3f44cf8c2a7c74b085a72b6fd2c2ef6144cf88edee5b1b4393e994b88e25a73fdb279a85626f3a7036bdcad5fef3cb2c5423fe3942cb7b5e20923f4e58ab58e6f3bf07e9c6f6c6f8f129f2ccb2dbd84a895e258a976cfcdf2f1178cf116c78b6c1ded7970bc7145e2ff9656ac56a0fd0e3c383f610dc4f125fa9c94c52ef2756cbe29de8e373e3dcb9478963fa12747f30c7e788a510d8255de092088362964682c048886cc925473fa729c53edb3c6d0e0969cc7a13fcb0827e46e594faf2e4e91c4ef474b8dcf8f3)
(k 9 14 0xdd24f8f52f11edbac351dcfa1f2c168d46c65bde168d58447329c8362743befbd07435278325e360b5242c592b2fc360dd68722f7d25e24ec544b0d4963653a659e871117c282f1eacb27c4e56449448e96328ac5edde76288a23b1b0bd124e166206d0e4ea5df93b8e2c46c1d2703cbeac5fd497f56b1cf5b0ac4e0a8597c44e61891550a53ae8ba1ee1885aeefc13ecb1f34311ad883a97871b154bc4276ef1abe903a37bacb166a1f4455bb3933d62872d8ec0d9de2b01f7a44e165e7e58a641b9f2f1438ca962889c4131d1c4932c6946f5de836450e49e0da2905945f8da88ab0b1152d1c2b97311bbcdd273b09c2f7b11c623ac2c511388f3e564faf982d1e55a7f6497559897f7a362a073d381bbf9f438a39e2f14b850e50e0e5629d1bcf0edbbc569c878fa5e095779bd597e311158e1e174b5b0bc3e278ba2897d5825ab13f3c7ca755a3a5c6c3daae9c5923be8a255dedc8aa1f0956a43e3a891e84ac372ef0bc56f6cf11c82379f1161cc511eaa2ba1270b0e45e62eb8378ecf2ac12e79bcfad9620e928ba6a310449e4721777959564e2da5c5d2c798ef))))))))
(br 124
(br 152
(br 141
(k 8 16 0x744a09894b4414b0e53cc231f01d76bc5242e8bb554d960a28a8cd45070cc527f56068442a1a9055a95fe2ab0a482955e21e4d40d01a0a56768c25ef12a08c35a950344491291307caf334501d5e129f8262a53918ea883a292a84a723e8a524370367698699130dc75044a85c740ed5e6bb410dc78a2ad8111a9ba64251a94822159da2e894ecab4c8dc39291d02eb62dd58bcdae0ef0767af13342fba8a8e289fbcb6471fd44752a6c914f29517184aa2a9598b76661f4520e3eef8ac7dbb250a55abb6a1284a128aa48ba198a44c253b13a084a15513f881925ad065965b92a0892392f45a1)
(br 139
(k 7 11 0xf2329441d54a08883a01376a4a9193754a6eaf9e2ab51424dfbe8175fdf13e98a1aaa3c994d1172d390ca1d3ced8aa2d1e5b2037e164741d5da5cab404cc33054045d8420968bbbe63a308e4ac615db3ea40fa292a5bfbc954281f6be6fd4ecf1048a33dfc52f)
(k 9 16 0x6a09b28a164cd843b16433c5056b514a556868665115444dc8529046c4cf2c554cf56a296aad1f9a9c97a3f2ac8a2a5883bccc7c4b1a948ad3551612f4bd20e28c3561e71694fdecf0cd845e27e38b5a558a6c4941fc2974497d0fcad51352d59a14dfb24c533eb54514be440c998c445b536446a56bbf7d382e248a88c4128def0cd4ad9dd66e1989cb61a1d8a247a70716c62b5068fbc6223370f27cc834e2ad88881f19a283423372d4fa37c5589b2d7a7114a2a708cdeec941d2fc1dcf5d82a3fc54507e9c5d24be8f2bb0d046a25b372f950a2490d0344a4937148b552df10dc4e52a0e6b74fdf5a8a248dc5255a288a515be79787f853559f5242ef86625144aed4fde2bafa72a4fa2ad15fcb5a72d4cd7d1159b5b9e723c8a6c428bf8b65e25e3f78083c237f15928bc4cdfde3f288cb9e7377426f524459108a6d491b110b6b4e0e89c6f764a3e99e3c85c1cfeb9a6295da879cfaf31704bf1f7f78aa7e511f73cb53e96dd9c86e270b5e4311f9983aa22c8d437138e8a8b23f29619f)))
(br 160
(k 8 13 0xcacb18b6e679fc59c5afad35c39b9178b2eb43b15df8764fc5ab0845d116144979d911465d91f8e58ca35bda92f71c45258ac4937114bebe9cc51f7ec97896ca7cb2ec61bf85a508d32d78636ebba9154ca12a3d3882a70b63620b2c25fc8aa5d92904b4bbbda5892bc8e3c91c132506ea21f23a0d3882228e4838a4732d5e6a23ebd695e472dbece88a0fb449db623862f34e329f479071057eb631ab06eb60f1539592eec2cd6b454e2d996febe641cd493c42b5e2df6bce899270ec560e0ef1c8ac6c44c6aa41b39164af3c208a9941315a896cbebc512298af246d78760fa0ce8fc4fdc79be3534e2490a9d090779965793c7ab5c4e3665b5c257b98a890733b4e2e97fef13c3d546dc2d8f74f9114964e698722b1eed74fbba1)
(br 168
(k 9 17 0x1be30a56c491ad0830abda504c8a0e727a10536a5a86a7d1bb118227114333fdee0f57f11e21ae5d6962ad3ee2866152b4fa689f31658b0a7e1a98b2cb5d9bf6132d8a0ae38538312066f88f6b042e238383c79272c58a66294ed3cc2c4fc6c793b1e23b41f41d7899eb6d950819ccf86a20d68834a1286e82512b516844f0ed54fe2a90496c4a927d4a2aa12a48263126c96cb5a13915b3e44d2997523ec8b0db8450946ec206ce73cbef8b5a6f9b6725eb093d57ad962df8b2397d114db612f8978e28739f5b225f5568adc58d42d281d67d6827251ce2cf8824536634370dd7b8a2451ea22b3cec450d93bf8bfd906ca38a0de79c9a241b1a10dc4f2a8c6945120d084a559f0a21a2a988a26f53135e2e962fa1a9859eb1ad0fd6267be832b90fdf714cf5893eb6345eb66c654b11f71425186b4b17ddee5ab14788c3973e62ac41ea679d88a4eff435635e545f1059980b453725d083ac25077df88b96665f99a1d1b3f315426e12a5cf8450b2583f1b1de0ef1142ccc9c0b1521667b61146c89006847793e3e97e8b420f795334fbb)
(br 80
(br 156
(k 8 13 0x954c8e43755284bc4b69207a583e5ae2892d7d8a2b6bac792fb285788a20bded255425e3ccecf99da2597e722a96c6c954ef2532d4e1ea1f67f71e616efc7bef305de3dd7997ebc4553149479afb1e40b5f62caf11fbdf8f19f1325aa54dc6aaa4aa85246530a58795e250df9f938ca252b4522ed3c48aa2ab08fa6539992fcb74a288a2372595db0242d4b144d49de724e86619cef5503a66076a6fc34592b3f2fd2a9202d54a24937c7)
(k 9 18 0xf15e276131271c24d0a953c4491e6568f127278876b2ccf2b447bd9d31764cb64e08f503e6788bf8d1e24f10fb2747a878e59d9bd4c1bf154a23fcb6b8985ea3e46e8797bb3c7a8a264ec88e3d47ccdda375fa4aaf767866bf429fc6553a7e3cc470f9e883d6f9886788d55106d248e2fe353a7f965f962950f02d7e7e371e38e14a9579d9235121f888aa738e6ca145530c49b2c995b50445d2ac4a66a76e9c2649efc2f753eb93e44f7f3dca7678277fb9430dfb5c33a7c704daec7076377f17af117793b4763df3e7983dd42d10344ac2469441c3f28c283d4ae788923f0d47fb941bc71779de586e511f8555de0e53e7edd7852cf146f795e3bc2907155826d90ab51e23b0183d38b52edef0a4a20f3a4f11739247896a3bcc5578395a7d2c6d46f9e289569ce4c7372b1c5e6b1bf1e633c7babe78855a74e8aa49b1cb144bbcb958a382c7d223bc82efc788d95e4e8e510b4e5f3b14e95f8b7c4793da588b34f2a0e84e7792cf8c789255433a2f35fbf8bce9cdd31ccc7d93a2f63b5c9dcf2754ebcc7a83ec5e6d71ea249444c563dcbf224c2a71ea0f51f650b5ef98c2bc49553908cd4929ccaaa2eb512d45ef4e8e3de788523529d8ea21987cec1b47cb07db3c28a14576a3f7a9a7db03b91ad2445589a903d6369c511dca94e4a8271c76279d1458e4e8f521678cf8f1b7))
(br 64
(k 9 14 0x10bbe53c4d9146176ccf2977c94ebcca14f2954fb656a9e78db99e53a7582f6cc75bcf19f0bca750ef90bd3c2e29d77cf102d4fb75e23904c79de245439e4eef93adf9da1daeb4fef92bcaddee9f561ff142ee0e798b4e9f2ad0ad90733b436e0ed77942a70b315a3575e179ba43f6e9f284a52473ebc899f0de9e799129f53ed898f72d422d0ce9133e4e90fb6f7144bebcbf14684bf63c298f7a6fb1ebe9c452c53b6e276f49da12de169ca70949e3bebc9d30a9e7e78876129fedd3e02f75d798e1dde88a4a9283a6ea288c288b5f4fb6308fea9a10778bcfe2a2dabc2727af16b8f718efe2f1eb5666132bc4ec5b0e7271fcd94ad885b91ad21513520f98aa14b73b6e56a557e5d656a782a47bd15abc52a4a9788f7116fcbac4e4f0708a4eb756234ed8edb1141c472cde8993b638bf99db85a70a4474e95b6a5bad5788a80e3e8aec847a762c2cf8f1)
(br 72
(br 154
(k 7 11 0x5098420d0ce85f122177e9ca79e24f1cb12a897fdb2fda2609788a4f6d8583e5db963ecc5528367d9d37c0b2f19da14f90b4e276799834f3c47f53ed89e5e62f3448a25e6653a847c415bcb1ea4e92a6253c28ddb5355af3b42449a3435e17942af332bd779b28550df87c4530af19e2278bc9e27b4a521678922be55efdca13c8f511476fed7cb224c244bfed8f7)
(br 142
(k 6 9 0x1534e5086d4e3b284a1608de58fb29d421f543fbc33c5194b6ab963d4db5395ebe64efef9e21fa74c5548de58f71553a5aa74c75ad3fef162369d2fd84cf5f92e28f3)
(k 9 14 0x528a59e7b66790b4aa137f6c5df963dc335149732b11069420e684fbf423cc7f19695325897e9e78a01d15fe842b3ece93a1ae3e43ee7993cf6dfc2ed9e60ee58d8fe5e662771428bf87c71684b13f49fb3f2c5e20da7694a91fe873e79922895891b3b3c467c4ed8f7143124f33359742fe2b6354a668ae87140d8ae855a7d9d1eb5e286fcdeabf1fa2851a57bcdf84abbc1b1f1de5fa772c2befe341f95094833a67d0cf307e458d1e6641f28ca84a959d0fc5742165fb6c9dc73045dfbec79f22f96f9bcf1e7990aa11e6772cdb579423fdf1fa4471c2c1fa0b2f57e5eebb1e798bbcbe55e4ee391bbf966888d85be73c44ca2577932bdc1d3f07ed8f910a95db284bd5de5fe2efdee6fb06be799bec71fc7fb61617882551fcef1bae344583963ecccc10ff1d3e4cf63883ae1642a744a2c945e4857e207875072c63afb114a26657aef0a30a3fb646a843f3c4c7179af76f92bd0bb612e7cf31ea5787fbe1f3cf6b8dfbf67cf92f714a8a412891a5e0c87cafcfc9d508fe58af2c5fbed4cc3f5de1fb059f7e1f9e26298242e2fef37f54792f7cf9e64294499453156a7e17d9f904ac8d5a9b84122c28fed8f7a7)))
(br 56
(k 9 15 0x2c9e2953f93bbe2f31e5567e058e70f2125de0f4e2f92369cff7e23856dcec2b6e92f15da792a1f77c3e6d9d72b52abc6ac5dcc96aff7e1788aaf49131b72704e7ef5e37615d38736f8e1448e622386e1465238383622938ec9d63a38a99a62dd90b3c40fc73f9f12d564f107cc1bf2ba70ac0f5e5ee27542bc47d50ef82a9e3ae5888a4b7fbf284b950af1285fc9906cfb437f763ea653a1cd0d7938b9af4f17a5b2fcfeac23958952b3fa72c532a752a76ec2b04faefab953d7e38153516c9e36158740e30859f8563929c940e8e0d8b8251511595424f3e3cc4edba9d3eaf274cf71853e565b16e2b5e2dee128c6bc7d96e2753a7c7b84e045dd30abd1fe3d394e15939b953cc55ca9f1ebc619f1e6508df3b374b7baf47f8f4e07bee92d57896edc610669c6e8fbb71847f8f3e094627627184578e0f79f2c512d14faf9e22fe7c454aa9f1c41055149c508fced3e22abc9c7b84eaf0c24e0ccf8a8c4bf3f1f75616c6c1daa71f216c6c3b4311fd38f317cf7b9bde7884a9d5e23ec550c44a8a4e6f72f4d5ae53b147997a22af16f7184fc7de39b264ef70bc3ccbf1f6bc479af4fbb33)
(br 88
(br 200
(k 8 12 0x27a9fdae228ec0b2efdb13cc9c9f577e4289c9eab05462859e2255ff6c1f6747a8bce78e5db87e1736dbdf759b6177f0ec9e3602c94bebca157b5cbac7d37daf3211496576cdf272fcbf0977e84a1cb4fbb1769aecb0f058b2375de0c6dc07cf12872daebdd758a98d2d5b23f95104bb3f893157f33b74e0f313a89cb225637e365faf3002395b83c6ca137be58fb314deecfded12ef6c9e225cba79f)
(k 9 14 0x57a9c1753ed8dee2f15ea2f1d7bb0feac6bdb8bbd8f573967c8c5178a9676dc5e73e17d781e9f03f6cbd6de3d3cf313adba706ebc6ed2a8d93a3e2729d77db9d8fe1b175b1e9c7f29f1eac7f3655e30e3d3ed8089169f6cdef8e328df5eec2cab508c54e8dcf8bacc51b234bebcd13c942a562c294b822f7af1449d448c836aa429047f1e9ca51f7149f2c76f3fde32aa8a245b7bbcb36d5e0746cbd71cc7d75f8fe3fdf859c7a717998f4f3e60b1d569f27cff7e3a67c84aa85fefc5df5ea74fcf31bed7638ad3be9c5e27830d3fef012147e3a0daadd8598e175ce8c2a54ee3d388a4e8e956bc552c5829da79f2853f77963cc63d383b459dda5de27aedbb177976ed94e2f1fa3fa742faf4f9b6af379e393c67e9e7996e9f2de9ca71e627e9f6c4f3e8bac4e4f112c81e55d7bb0b07a8a11ea9e2dbb70ff3c6fc1db3e7607aabc6c116b9be52e3abc7a95e08e3a7e7795e9d9e34e578776e5e50b1ca14f2267eef2c7c8fe0ff1e9d6e2df7b9134f3e4a81ceff7e2253c5e38e27b70bbf6d8f4e2857ebcc0fa72fc6e7c270d8362f5f3cc4506444b2284634e5eabf5d65585f5ebb4f2849d2f5bb5788b6e27906fc9c2c3f1bdf7cbc6ac9e25e35e9f07394b5e3fcf10fcff56dbbf3b07a845822853c57baeb1f76c0f88e393ac7ab1143c868c474db2792263520daad79129d2271cbaedc9d50dd861a717ec3765da245eb7e79588dcfe58fb))
(k 8 13 0x2f13b0549c2f13f1ae364ca541cec58986fc075e24eeb97efe4e46a752a9f563fa14238d93abbc5da16277f89f68f3320e7601ced758360f0ac3a7f8f4e1b91c1b05a785b1bc706d3a76185122a3127b716c6e5d64aa671cad5c9f4b18906d8b2a3ece93dd87e5ed311f45415bde0a8c624855d88f966f52eefc8e7e361e44e7e0d9881ea363b15390a4352789c85471b0a53dcbccec1d4b0ec4e470b079f)))))))))
(br 156
(br 126
(k 8 16 0x59c303cddec72576c6d4c994a90459939325a925088c8f652651e5a5088c94e4952549d156c235588a531b2545b2307586d57a65fd9939d8bda5623d2a1a2bc70346e0597798ed96ea10748b5a50ab71cbcf3e44edb144ac1ea5de6194f6c4e622892ad88a128d42118aa9168420aa9428b3237c9c45db8fab0b41b4508a3bdbb42d2a85842559de252f13b4344a4e761458e5afef5ed095edf954788b0e37daf2a8fdbb33303ca6c3118f2293b0745b1b1195616509143c1d1186616128781d7588a073b1748b3b47a80d129992a3c4331169543a60f1c314292464e2fc7652859992ba6c3db0d44e231767790a2d2e9583bc292349c74b)
(br 134
(k 9 18 0x1b67251310e49e5a35bdac96f8b1a1451b2b4d30f39f1049f862c4c4329cd0af6ac9c50cf34b81b315e882c96f8f1379b3d0edfc3ab2b054452987241d35de0acf872238730d4216a988c6c3ce1accaf0e684c3bd217674c464e760b543a64f32d74e1c3c8793fa7862a6798a19fd3cf1a6a95d254df6ca0eaa577645d22d08375e1cded5a183a2b13bd0ca613ee90798ed9e606d4c1e7660f3230e43d70c329c8a27950fef33ea47c94ea99e6bbcc510c475222a87f78584a4507790ebd7a0f11f48aa6c327d0cc6acc36d96a453906c46598785c74b52cd17f789e366db2b974b10d5a329192a87db03c460e71db6379e08cca7203d14952d4337788c2337250ca8622a998a3cc95d31b9f0dc4a4aa7c6cdde148383d0eac1fa1e66ef6d8f11248c6d92d9a5ad89f451149f562a5945ef3106a2a989e766d93c76258ed674e32d88884b650141e1708c545b0d55154113145391949f43aac49861e60f30f765cf83cd0f6621ea71d0c2a9d9562b4f154b9876483ab6459f37c515b16d176c3722939bdc1e655af195b74e7efdfb32533)
(br 138
(br 108
(k 8 13 0x2f1f4c41de332506c1b17989bbd664a7ec2111496f9825339ea228fb4030a1f8cc942f0fc04b917988364525551d0fc661f8ccfd87e33be619cf52b27a8b9dde4a5ca84b35cda8229ebaabd5527aa8674b9a503b728a72618c387199d8431eec39f178a7d5619e18f5066bc6cc4510d66be4234b30cf8ede288a3f0fcec1ef3e0f730f5c7a8331e62aaf1b32fd67b7fbc1e64fcf336cfa3c42fcbb7)
(br 100
(k 8 12 0x2d57a528bd5f764a55a91774b3195664a6ca2df3194a63283ece7a8434910614230b61584234f973664a12ad49d9ea723a2f113db63e8f53336d0c039da983d5b65306e79a9cbdd7c327d7e2294cca415e243b376ecf1453618fa294f6d84a9da2e8e8c6ccac231a29e2f11ea9f9e629df8a796199e43511a797fb7ae14e741d7d095743103a2d9fef214071748a63b2306f58fa7dc232c616f983b07174c4c285d90108c2282ccc46760eb29c7788d3ca762ed8fabf9f184fa45b325d3)
(k 9 15 0x6ef3f0728f916aa73fab0847e360eb5588ab71b1da0ef0ed3769778d8255de3c9ae3a46c1c012fc310455c92285d4f228d83bca7310768385a4a7fa60941f2bc5b67e088961ecc870e67687e870fedc6c1b1552425169fed918558708c4a7e0f113f0eacac5517784615550d53c045bac8bbc5eaa309f85d011c8fbc7514945d65b8457482621285125bd03bc0456253f1f4542a8587482635605d14231976a02aa1c9883a9ce1fd39293a252bb33329cca412285a2907677b08f25d1f584c515c288a4106c591d790ca723ea67156e620eadc689c8756f3bd86f5ec85a32b2c657930deb12bfd4455e2fe22ebc9f7178a86742e8bbd9578b2ca561be61f514b765254faba4c8162f451b636b76531175e41d3eb0ec808b2410ccca5e23f658e88a653930d7cccd992e615978a66a56dcbd2f129e145d20988bc407f7da8a51988564b321c66fa1b5d0e504618d94e7eca0d9726ae28f12e42c5e1f8ea29292a5d1145bfbc2ef7d1a9c83f9550db9860f19f2f76d678a9286218ac1248c163cd86b70441607ab5de34f650aa136455a1dee3f78e7647a8bd72c392313e16a78e735cf23d44507c32e57b566997a22d0cf336478b2edc6c092e4467de150ed66aa11a78081522ec8773c4395bda9882a59aa872454f9de2b3353)))
(br 146
(k 9 15 0x13e790ed1153e5de529fe98f21f94918f3660ed06de70c1fb1c519f0f12870eacacc925499d7094aa6f3c91ea7f14ae9db9725bcf13f7b798fb69cf9bdd7a3cad614954f9e47d932c91ea52e9ed8fdf42bd57e18422b3c88a592531c2f638ef1153e16129d9f84a3c89684259dbd3659210714fb3e2a9048b420d914a5119931ab03422285147e12aacef03a4b39c28eeb074dc7e5630b647d259f1841195dbb3330a57ef7936ca4795bafb4f35de07ccf8ca45b70b0533e4f9fe982292d092a1cd0988161e27e10ded581e6b74f03a3bc5f6164f16f3cb9f01e3dc8503c44d3bda4aaf55efa17b61fb2f1c397ef0767c9fdbb3334306e235de1433f7e18af6ac954fe98d8f227e86aca1d30f225962a93a8b427ef5283a11db2870e143542de83a214494222169549f451b310d40f2ef552333532fc8a0741c391b12b29a63f079d08422d12b2858fde3c4a62576d3e46c3598954f92e9a88222744b660ee38ef0767782c254f3798891ddb075b766bbc25158952e91edb1c31b30f3308d0a12a167c43990c57b1222af43ccfdf3eaba1294b)
(br 142
(br 96
(k 8 15 0x374ab5c8c382bc450af12daf32e67897295178a78ee8f92845b50904ca3bcc550858ca463ccc51788fd28479a999a66d08fb8a3eee9127dd1d30cba6893359e67e987c5fbff9d09422de9e8845a1449f7744aad90a5b332bf4f147b96a508ddf56573d412b2ad42f1b91d0ccaef9865b9a910bb63eaf1639427d1e6668f7079e1e2af50a4b94a92a2a29ab172c55e25f3af42b29e4788653eaf11f74c9d22ad8163e8d99e595e5a8f2cabc4fde20e2ad90e4ebdb0752f4c4ef3733b3)
(k 9 15 0x1f90479144768f1618b20e86d944ad5ad454f23282a3ac39ab2bc6c768cbbf17e791cadb1f232b6c78918f22a8749465509cd988250aac9e360ef308e4bdac91b3f03bc758ca291b256ac9f4c6e8733ce870cec5fa867897e4a50da83084a1e798c23b47c825454e9bdcbf9e212af11de209fbc957c8c24e3ec12ded095147d7efc9d322573861f91455116bc5531255727e369d1f4ca720eb44595ea4b562f98ed0028b3cc17374e876451b9293a516e11547697e513739b33307f8aa91142cf24a9b38aa24eb1429328d8cb12391da1f4e49e60b314fb7e3d4650942cc5bf1e246658c37ccbf315563efef9e6308ed1ea5f36f70957a84b963eccc2932852659e64e8e6fc7ef1ccf333b31e465ab3154267863e9843eb0a27646144df33fada88950afc7782e0fb307783ccc5114ad48c974d2cd120afcc32d3778dc2907650757e8a11a541d6281c410e9cd9ce862370a2622aa84e49537231952a4a87423bf328f50b26e02aef1e66608efc512cca8620da1d3345738636148dc3706a741d953299b4c2f555c389344ca0ddf9a28901efcc5159bbc8a360f7371e63bc5de451483a360ef509b9985de362913a73bbc5de6e460787e2bdde6ef37b319312a15ce192ad8bd604874dc5ed5e36ad931315670a5ed3eb242bb3151666796195b22a5f99465b9312e566b60b82435332300d010aaa94a6a0f30ba282ecb42722e4923d47d294fa2bb206b161465148492a8f511473de712472802650ba13f38637b451c9232fd727d2874f2c0aaf78b43a620e8b4045632a54356c6c5114872b6231472e742f998b29422d9397b53a66aa328a266292d8953))
(k 8 15 0x76aa2fd8a965b36c4e1949c9e97a627af4c53f1884ab61297e36b53e9d8c2114b3301aca06998a2b6329d918c2309f45e22ad494cecc3316ee512129f714abad1e6cd0e9411b28c9294315a1de3c489c32b50c65235b194d9bf4b2b5726cad4ec894b0bd7e21b1f7e865391db666732698964165094550ed258f16984935f64550eac4b5116e251e21da19bbc0d27d3124a246b6289043f28904acab2ddb8b63159aa96a1e6558f7326cf14ab2797f67a6672a2582d0f8af49c3bd6c2d8ed3b1e20f88731216915f56f0c993cad45212ad872b53b230e4111c808821a252fd7b56008b24a7611a59996a4a9f71c453b439d))))))
(br 152
(br 142
(br 96
(br 84
(k 5 9 0xf2150d47e173323b082a3f2accd64ab410fba20a8347482ad5d)
(k 8 15 0x853e92e66d58f11973d4e334b42d5599b095ab532ae4d957e196aafcf277045ab08dbb52d83864d997be6328299dab4bcf5390c25e3b6ab2ad96118083a53159707cf6d56cb6516bb643d59493ddb60f3cb330ca411e65a9076d6f1479284f2bc4db2f1970a48ab62f33e7179ff133fde25c0472039b6bbcec5aec96aad5e20683cc47ea11788ec1eac012accc328e949e52c9d24bcb2ac07d967ade999e9d1a92a4ed3521177b2ccc0caef5d3357ac5db91a996c3cf2d470bc5a622cb8cc8fb63291e789b6295b365fc4d33da2f19de53cbb7))
(k 9 17 0x209d88260a8a58060c9f99a79210a4b4792716b56561882e27155308b8a32a5c741de2d4b4043ba60ea3a58bbc961f92c7783a0e8af758764b1debcc7d06996311da733611545a32a5c65cd9de6cdf853625a9561c194111de4235582a76a62a8d4ac6f722e2983622aabc4779cf5b31419650a5f419159a96aa52d4b305b26de2ac462cc86a6c8efab3661f7b83223a7333908a3bc462a914ba42908b40cd36790b3d46514a9f6c6153cf16592e91ab3f314730e2d594f24e0a82a97ab2b34c52472b4fa726f7194042985c52b4fa29b11945f1d3852f9a16d69d2c2d03ac23bc15b093cf1562bcc2b3c90b6b4e663f89e55f9e258d91e63bcfd24f3855e6068a41cb5cfc51145362b64a1799993bd4c29168ccec0ef5e624e7ad9aa961f94caf332152d845103bc756c4ed3b074cc545b258cebc332d919c81a05482720ea288e7920968524e761151c1d09a8a58be43bc96168773d6c1c5a8a4b53f2ad6ebbc4e7611ff79978a967ef077a79af31173d6c4f35e6a733259d))
(br 130
(k 9 14 0x354f106b3bf6ca101cbeac9deabcb1bbcb555054b4e4a135208dde2939154d4c53fac50461589fd5958b550a65954a4889c8a2a914b2721f83be6421914aa94bf14b52d4e73c4baf30be7b8faeac399e23e8b4c5976207baf996b4a8a2290845bf2716bf9d8561a91674817451f8ef0623bccb6f79d222d8888aa452f4473a46115af32778af7b9c91e22979ce90747e3b03ac33bc563bc949decb2655239d91559762279cef25eac9e6b53b08b2ea5cbc52f364aa509873b67895261a094caca55ed588ad707e789dbf998424adef07eca1a2d31514234280f960f988e85a45b11147922ec88a65b12946a22838fc62bdc5195439e7208874b5391f6c4bd4280f968f48a941e32b8a4a9630af68c54518654ba2ebc92ea9a1010baf26d8b43bab1f7a5cbaef2b49e65e21caef69da8073b15d093cc6122ed8ae5c533e897074530d58a81d85568ab617d2d514a422986ac4530cef18e2e962ed2b3343)
(br 138
(br 100
(k 8 14 0x17cc210f8b504219de2e8c445414a8896a853e9aabf450923e91775df32bcbd7de3111c780f65212145ba34e4a32914257d2f46525a713b5940b83a29f714e43f3c98a4abf31431168ec28250b8cf6d7efa094765485076557e8ac22a45aca5d2494cbd1c9483cd14bd16b0d897e4114c530eefbdd6214a5e44130af10bc7f79878ba33a2e88a612a4f9bef09452ca19b759bac04cd12b28a4745de2941194fad3d143)
(k 9 14 0x411283abbc5ecf3174420e92eda185aa62097a9906473bbcfa86565e93b72c2d2b2c472b61e0778a88a0e6f903ced1048abbc0717a981debbd6cdde10b75978838bc1096a9d5e22a1cde8180ef15030448a0ebbc2d2748abd390f4301db94cbdd658af108e2a0ade81872410f2bab0ec2143072253b1185a2772c4c4686bbc254e87784a5e2b2988a8543030e45d377a2a187db89e25a92e288b626eb3c93c578ce83b05676cf165b6d840f826233a229c8940887677aac1f12ce90d4a23bd867a96a178e29c9a2dd73a2294d96ab61dee6aaf425cb07225dd6470f959bac0fbd044c6acbd6b82225cb276d58ba65af39e2089f44a5786428222bcb0747261af11edd38aa2315676b2cb65888c58efced2d8c24e99e276cb5e262985976e3e71788b57a7607e596f0c018d456acbc1841e2a31ab2645256079d39f45de8a61cb254722f107676b557417450f33b425af35276b0eda1998c2128c3633c59601c4bbe4cb698f7094433beac1de3778ef25354425f6e128b103098386a25a7db1578a0ef9d116c56cb10cbfd76c2517db9b6b14ead94e08897fa85e251de53ac6e6acac010ef1a8d1a70d6745db1111f48a4a0ec1df3b678b2c9da3ed3edaad84cc6893bcbccd12b28ba251dab19454b2ff5277b08fd4722fb9da6bd59aed84a0eae964acc50af7283a65abcb433f))
(br 134
(k 9 16 0x19e3e07ae79d8cf392c4b447212b0bc59e0e3295a181f450779d94d77886dd623954ac45178a18bc4ac1c2d0f2255e2577a0615b3cab1e4acb53b2981e1845392550c39530e4a612884254527687496a19bbc523110462a22090cb441219095d5956df0f256a7861e1887c65191e4dd65a352b21596af05cbbc5a460f9e56262c2328834e3ca5584549685a6362221aaacdeaf21cad83cd5652865398a47913154e61af314761eb148e98a8b6a4a961779456c5de9de0f0b6bbc1f7bc9da45dd7b618b7eac2b55e18c15ae59b75e57b0e1445311185de22a94ba5a51db61aadfc3faef2a6ac472db1111541a2aef8ab9a2f169d483a54b3594aa7d19154fa312b391fa4574e57a17143b15bf923624a2d81e626c8a87dd999079835861ad5a66f42b0996a1998f2ab0cc2d3b7f194763f999c853ab258cec43c9d92cab332527)
(br 146
(k 9 16 0x11447116dd8606129422283d5aef1b68e12a559491293f0b47e0643aa210674b4bd3900e8250a3909b24ed08187220a88793ab5608bb8e7f5656109945a2293cc6547c32f6dc0c471481a191941ead86bbc9e6cb1588f6e4ee183a451093a5b561e12b4cfd0c23156f4a15a9427e32a8677cf12853a52cefcb00c8e4f55eef900c1d5c6470faf7022a208a090a5eceafb1f78740cc950e3eeb045967e565093b5433c4d3509d9a2d54f54f3144cb3c4ac854ee5db87efc768ce8326eb9d50e580d50cede84eb777b9fc75e78982cbdf69886b530e39f8aa95508c3326356639569e332146861452aaf2c762f36395cee19b2d310a7d54ad57cb4c85af3756b3c4851fefc895ea91c95e3cc2a195ec3325e9e4c51dc29a6c26cb24ae576cccab08b56bbc16876ac3c6d9d942b72176e7783e0f2b3353314ba48a54615de66b12f50a9d412741fca95f32a111284e4ab5883996ab6d85787bef758853310a664287d6d504bb222399654855ad0df333c7b47e20a166465558563f2a5aaa68484b9185f799451128e866a62741cdd850cc3e56834a5a9ba5d912d684b59dd14b)
(k 8 13 0xbd2b437154ecb55e99efb1eac65b299a5db15497afdf5b6e2e97e6bb7ea4855ed799ed807993a2ad88a762ea1e788a21177944151ad596edfdb3316c764e2d83eabbc5abd33375461694517ef3f7af67880ab52997a1ab629958a6169d88a515bb703cb6308dcd36cdf8575e078346fbed733db0ca4e2287e7ca8fdebd5b07452533f7a090cac2d1394c860bbe7987d6c0ea89599e1876228a56c2919a8db82d5bad88a22a188a5533152fc1eac1156c9c430f32cb7579f3a2bff783acbbc25515ead89dfdebd9e20d544ac2db2d7788a5513fef155bf7a1589546dc2d938a6cb0e4ac3f3cdde270dc2510818b1df273b194ac3922a188a1b9177c55c733aba1))))))
(br 160
(br 108
(k 8 14 0x15acb094ca66b2eb6bcadb70665b8e57a3d49d61e24f3a2583dc7a88a852707bedccdf8452149408b299a8a7222a1d0865b52f51fc237e5c8f19910c762a9145a7dc2d19aef0b43462d68ab4272bd9d8707b98a899ea46cff10e7984517e2883129d588ff003391b1f8a18b1129c9584a5113dde0861c439c81803215de333b21d6212be8aabd57ac624bd6f91154c131d88d0af716ea19d449bac362fc51ea5884a558908a86fa58dfedcb88a57979e298a328f71e6798caa9bfcf364af5aa171494af608ab1a252bd52cb1209694c5ad0ba41b091573d646aaccf333c8b8a16a3dfce8073b0779e20e284b123dc45cb439f)
(br 100
(k 9 17 0x55b6c3b6ddf826db1de581c8e91ea16a7512b1132358a9e4f1db1f4079d0e6257e8d9564493c6cdf20e449841ce3658b6c1f5c8903e58fb1f8afc89d72d4b552a76f4613142cf31951396bccb1578afdf23298a26dbdd6de77e0da75634230b153afa6eb1296243133d41de9d6179986e441a119715133cc6519eb8020baef4f755e5a18b19e2589898e44de8575e2be24c20e765abec5f798a0f362d8c2912b1311b224ad57e295ec265af6c67a95e57e2863124291ec47899a612aec73cad0344aca55bc92e310104d8e66871e32af4bd5d2c584cb057ba6f4be3421d839294a412e9883b073172d24bd62ab5326ebdf62ea35437cc5d1990d48ba4109f960e20de8d9d1a19d1853246a76f419a1c7174651ade95a5d31c10824a04c942104c977cee9144ca7b433329b6a95decfbe212a74c5611112706bc68bf783a2749507165c6128974b9458d144fc7744122d085df2e2ed0a346651d385a70946121da8f251a51bacf37ea711cf23c41c5a9996a8e7918513fd45d239e76447608f53129486a744b14b53ce7d0865a756a844f3a7c5851958a44cf31e478d78653eb084b8a19996240ed0701e76ce9566543cb9f0f35a42d29a68d2157a674e1a84aa2078d6bc84a8e2267999d798a0718d593b54a56938ad2516c480e3313ce85a4599bf7f)
(br 96
(br 88
(k 7 10 0x2eda72761ca7af9e60ef18e3be9cb79e6276798dcf113b679ed8dd33e53a7c7798e2783e9e799583bd1e47cf3ab156fa22dc8c3125b92ebdcdeb3e42b4f37dabf6e9c0127c789d7dedd257df1076ac89c19fcb)
(k 9 16 0xb22cc68c230d2a34d4a70550614ab5884ab20b89525f4410e92ea15c9434a1267eb4d44f8aa5c01492ad65f47d5383ba1259d03a2a0aaf136ebd4230dec680f0738333b46e5c4112d3abca153db92e2f5e4afcddde3b63d598254d0abe7d94e4a704b4e12c7a395fa6038d4df652f5ded09454211280cb95ea10ee3cbd0d81b9e6564497b4fb72e061f4011b9704a311b15d397acb8f0f284311580c385615a39332ed39f37794e0e1294e12eefdf24f0314e76539bcd72863baf77b1c9e36038ac250e81cf9430f56ba12a14498d0133b49da624fc28bd0314d56cb0fdd2549f4b512ac6e49db1a4ed27687c784b129fbdaca65a1ccb194ba3c9a906ada601cbc789d9789095f45444b28ca3c9263c54612e838a747b2988369f13d3f5796022f69f79566a9208b084a0dade5cddf3e4ed7f6525d5682bbcc146a749da891744afa5eb2ee65c4ed1b0193c43e3c578dbf82a411f72c25af9f472d06d56178b2c7d1a98cb9a6a90ed972f42020ea1cfa55d69569f4bd08a8a78d2ae84a10f11f43c576972a77de1da9cbaef3342a079cb9892f42af2dd569fcb6545))
(k 9 17 0x6215104b415450bbc5d019721ed77a943beaf2851e2e97789e362e93c0e5c39871ea4793bbe57e62a761c9da8f00a2d2283aef139430e3a453a7afc0750c381cf1184030dcb95b3e3cd3e994a9d3f8258f5fec92ebc49d1b33a97a7375a1cbc61178ae58973f8c8dcad0d23cd9a73fdeb23cfe2b7a0669d6279548f2a79da11fd1e37af18497c525ec49720d391efe626632874876ef3f78b67d8e6a0aa842f019dac93a53e255ab1c6eaa2769d83c54e6a094634e0a2f2bc63bbd3c62d793ab153d081a068f93af20e1398a092e7f2849e3612cf93ea7031fd8e668e5653862264f34c9c973f91e9fd312f6250a3c139719c3cf11ce5f90a42a78a7d393b0e114f22628679a7cb92e4ecf53050b3ce7c7a89e27114c41513b779a839bb4791ea228382db75de5b84c45d34f713e788189e23d4bc4cc4e8f50bc7d20f3dca158a7678c38b19eacf8f0bdccc791140d6e5f36c97f3c4cc7a88a0f4e6e969cf9d8624fa3c85a7d323e7890a5e9b30b4e3d4a7438387253a7cd4328d9887c6f3ac236140f4e9f439ded833bf142bc45ea6619a76fe1c2f1ad13e95431e31cbb45dbb6674e1c89f0e33971ba679942b53307adfa5e7cacb14e91fb25e24b91e2b7a63aa49e33b425397884fc19e26ef2b25d3ea7d33121d4e9ee4ba9f4c560f561846c2b449996a971445a339d87114a2ab1e556b75de0f878de6762b175cf133a7234139d7f2fc339d0cd8441899fcb53))))
(br 164
(br 104
(k 8 13 0x56a24451a8be849d508559d0ecab4a698be861efc9131c5f4a0bcce7416d486a6ea2d088b3aff6e01e745f56228fdf1b7e1691b7e0fcf06c8dbf0b74edc07ab17a5eebaca5c72789e91b7558625ac28371a89db3317e263b2971c65277c6a276d2e9cb50bac799789997e16b0a24239d4b0748cdbbcb94fab0361a99b0866519d0841533891150ede5cbda9de090646266509253c42aa5147d5524d886a512fcfb7be74312490431249446c654edef893143e99bef04bbe7bb426d9310c4558404ac5949241054fa421f7a79536250ae734b91745439f)
(br 148
(k 9 18 0x2bc623f2d88da73f8bbc7e97366be7cc5873b13c31dde9f2b13e5de1f914769d831dd6871434e7f1da97a64fa5c973658e971161c6c979eac24b8faad1b9d3758478f194ab3e37622c865422391a2a916752e3d42b278f75e9af4215464052b11434fc65311b379833bac975dea12769f922a14b9888891310ecfc941da10a5e77822566eb0b5e8164ecef3f18b0d393a62cb9bcdbad6e4ea352e7e4ed0d39799842311741c1e67e3c8657a1871cfcb15a9e41e344527cb1cfc0f3a639e684b53351465165147894ac22e5171432ced17783c1c626d9fd38c152d383b5d1523e76c78b153afb2e2769cc51285a29490f9acbe87cd8b5a1aa9c5230a9c7594a7016fa3c47cc1965568bdb9a5d1989475167c0f178883be538f337c7cced1141e0a8a79da5a4b07cf9172efbdde2286a45a9117067c4ed1d27606d94015d5298a8a9f1e1693b45b3e4453b2b71ca7db7f43)
(k 9 17 0x17b3adb4395a30e297f3a899f179c789eb5ead7f21c894383b3c8d4f1235242508a885ac34e30a9dfc8f4f99efe3d48c6291e45429d36d620cdfc69a220ee50f88ec29d973f7b161cb12094ec31e4e95f7e57c78a342fe06e5d1e5893cba12a4d38bafe463cc651fc9bce36fc58c6a751c538597897c6fca70da3cf93b0e226a467a3d38373eaf8f2b4deb4e57c788b7efe2f9b4645122ec69520d846c55f1e53abc8dbf7f275124edf10f59f438ed2a55e4ecf95246ef55f8ba8f4e870d492fe463c48f095129f179a765f758dcac7dd64ef35ef57b9aa1e07c0d5de2242a267792fafb69f0895de2f79dfb64487d6fbbf897aef34f8f92444f9713c324a63ce885132397587d8479d399807c6859428d5de295bcd77998bdd3cc2291bba6a542a55e22bcf68b42c6396af4ce3ca7177d7bf83285b1a3e42c8d3298b7c582bc42d0499cf80fb5f144dab176d3e5e879c793b45ee5e73bc1246879aefdcb2e861451a263328512bdc914487962a13f18f2258afe34798891c64f07f8ccbcc9ebdcdca1e5390cfcbf218f304d78cb91abf7f0cd430e5395ac544bf729c5dad5fdf1315123d4bf4498a87833fa64895b5e2286edc58d095b3a156747f2ad0df94211878cedbc395e2310f3c45870798a9451e2231148286962a6c4518903d0cce3cdb17896338927a8798ccc5db5ba183ccbc445b79d972142b74c6ec43368c483d4465699ce8822919744c56796266e2df145439f5b)))
(br 168
(br 148
(br 104
(k 6 10 0x1944f2861ca118cf9b32f8a4fe793e4aae76462cbdeb081b3ecf9732f6227d940ab0908fa5a245624f9f43a5d150c4f304ecfea9f2d58bb262a1a7)
(k 9 14 0x11e68ae55ac23465c4f8ef0546ce4bd57b0e280bdee1977b8d92b0e97b125d3e0d894fd434e1883a46c2eba1284c672855a12385bf8b7178b66e5846fdcd88d13edf32c4c2fc5838a0e48b8a03915859f1e5684b8a314fc62c23ea843e61e35a50c79ccf8822a8915520999880e46ef92c5824fed819623b4011298422667ea1a72f45520c78ab1a2284a412a9388e062299d0bf9d856cfe793e4795a8f9f39c52855a19c3d89b632dcb1433d16443b8dad0ec5266a2d0bfad81b5de478fc3c3167cff7790e56b751f3e4f0713cbbcbd0f0d91d9f27838ba589fa7496f77836a70543cc19f29f1ca74f9cb3e4cf629fc7f5ea50a5f5c30cf88a9f1e0797781d42329fd3858ddf4e60ad4b5cf02e3cc1a79f14e678e3bca72f63cb9972f4b62f13fa9f77af72d4c57e22f162df33fad6cf9b2b5055788bb7aaf4f1e23e884ad4a96942af4507575b62ea782a5d055719bbd435e6ed2e9071b078a9c5d53cbaef3b43314c7be6ad18704b94a9f65c8d30bf8a550bf81f9743e2b3d7a91a629f55b3e3c495548c50727cbeb83cc974a9893e5890f6d8e7ea1a74b))
(k 9 14 0x1bdc229e63c5eafe34f9e1548a6ed33c717bcb8952763dfc39429ea1194b3d53c5fcdee9e32ea7b73778ca8d509fd5432fbdc2893e9d7e3d4d95a98abf6144cf308b0a1f3a131c7acf79f29c0f7f2de5cc722afc1bb7870b46e18a28c2a2419f10f8e19cf9fe798c7870c67e7b9428f3fa5cb7a79e2165f845a554c3a3c432d5b285dee58b650a39c891eb3e3c81c4516812670a231948a634e5f851118c46c45b7a72d61c18b283689519f9d62defcc78747836228bacc4cd6f4e3282ac2899f0bdb2c44517b8c4cca7bfdb2fc45a7cf18466508184f1b0540cd933970c5434f6e194c4bf5a8a836a721c29fbe867ceca918edb7fbf17b9bdf1c07638f331f3c89488124185dba717788bbcc615e20f55d627cd389cb8ca390b585133e960664a50a54373409a588b9e6f9dbbf16b2a1c916b48504c4e33436e6ba9542a92d48a3fb1d9f4a2a9168489a9bf2c4459506685536f0e219526666d784a22d49b75aa1cf8f2d45ad696b7e50ab50f3cd1335bb4266894791ef5a166f897c4e48525bfb10a4b25aabc947e9cd30464ad32d48bdc1ce4652082565208f7194831e878a5fb1c5f1cd54d78aabfc1899f5b))
(br 148
(br 104
(k 8 15 0x6ef2c46cdde86046c53a438733cdde3622a1cf839ddf2e278c22095446c4b13cb04e4dde8610c5f8a6123ec48f4aecc385e2d96103aca7222a1cf96a91a7194862f177856391b1e21f8e2b26788fac5b71f5bbf5e5cc4bf6c892b595529bbc36270e5e42b37789c9f3c4b121efe0c783c4862b50f1c4330e0a767c7d06d2a9e4a9f7779933f2e2a06cac1acbb091a86169bbe3d2eb610a3c43971523c5e2b16bcb98de8722ab646c9ccf97ce9f1cc517d481ee8a550acd4451a8a8aa45a79da113cf22f125765840c49ce42722888ca451a8dd889e8660b64229546c23620e7657ac22d5828a864e94f14f72f3657a6cefcec385fcf13b11bb2b5db1153e9c8d0d8bc5149e29612ced75858eeb278c38deef9707)
(br 96
(br 176
(k 8 14 0x590e2a238391f7a43a556c03a9e7785785677cbaef2341d32e36228a61cec8d1a84a8a54ae8b939c5114bafa46916541b0a96c1b0383f7d97a5ec692cc1033043e7cc784507234fe9cbd6312348ab6568abfeef0d77d336547d1f31ce2cb94efe62c3ed8c5970ac731e03e9d1e620e63ef446d38731e0e0186ebd3cb523cb55e22a48ad4c48d4e99b6a7e366e59232e8899153347ccfc638b2e5a992b9d92d4fe788250a6f98572b9a5ce792ba2117f487dfd23cd7cc1d39c5af9f)
(br 208
(k 7 13 0x13c52e2f77f6787ebda731d9ebd497d7478d16cef88ea9d723f3cd7c79f229e7892e8f2f5df27880f1f9e5ba3d0fae7627ca9cdf2873bdf364fea737cc7cf129d2fae4ef37ccfe794e87c71de46ad4bd9d63972ad2f50c69e7c61872e542fe21f7c9f39f1e1667992c7a125d3a23a369ef4d747d7cf3)
(k 9 18 0xaf6f52b4c55eb8e5697aef9bdcfe8fcf21c1b27cbeb80b2380c371e22bf8bd5af0e2f137ba9f7deef1729157863831e5f3a74f37b97aa1a7c73349550e785e33abd4d960c7942c1a79f9e237c5e2bdf7785aaf98f8e2af102d4232af1cf9f19f3e50af52875c3fa7c79ee4f55f16c9bb7a5ce08bd46f3b9d9275bb7a4ea9f077c6cc79b2fdf73ae4f87cdfc5ea3fa7c728499304be23e78edf2bd67c154f76fc79ff3e7c98a7f2f9d394e7f5ea2f143eb98a7f13f8acf3faf56b858bd4fe4baf69dae77b64ab14cf32583b247af1313658a8f2347917ced18d3de9b67f2563ebc7f5e9758fe764f29f1e86798be7b24f10efcf28461db873665c50e3b6dfcc14e9a2b960ef8deedf3fc737c62a1cf27898a7e4bdeedd393e0ef1497d16eaf129f7c9ef9e1f87f3e50bfe3af5304bd3167aecb749f3be6cabd833c41503e7c793c4c73f5e98edb1dc38033b06c1fbbc9f1e5cb14c5db97d7314fa3296ac5bd63e8ade9b23fc7d797ad960b3cc47f63d0cf31f65c94e7fdf0775c5e253ebeef4f83fa7c737798e3a411793c5b662b6e7f7b98ebd4df43a5f5c074fc78d71b2f47fbbc5e3297a5e31a47a383cf91d25393bd7587e2bdde2f50669f1cc5479833c58f3e3bc953e93cc52f587314c1127157acf84bedb1d3e7e6dadcc49723de84b434e6f9fbd1bbbc474f4fc7859b29736cbc4c4b962d78df63d391b1f7a3371e86798f3)))
(br 88
(br 200
(k 7 13 0x13e4b8fbbaf7b92f3d48f438d8def6aaf4b9286539d92fcafc517e7f0e5a83bdf65d84bf02afb2e2847795a370f3a63b5c5f39fdee9ea4fab46ec495064fc15972f13c676a7c914bed85a889588a2f190b5871cd96db5cc41e60c9e53b8f434e0768f7ead47899bf47d798a8f5b0778a6edf988555e2329541945c7a17f)
(k 9 18 0x539fc5fbf91b7a06d4f8e9fa19de365434e63bf958c77f9ee4b89da10acfc650d685fd0f8e50a1d1e4e4e984af1b2fd8f4f3e3bc0eda7285fc973fed8b64e9f142fe0eda7c714f7a3371e84a737dfc7693f3de798a722e383b49c5f2bf63cf8ef9f24fb1cc7138ed0374e7f2b11e4e9f17ae38ef35c9dbbec74f79f23a49f3047e63dea869c9f9ee13b75a9c5f3bc50d3958589e38a9d21d84614beeb21cfa8f9ea628c25eb2e4ec38d80b9d3753a79c7184f2c11852e1aceced0f8d0de819913ca752e0ce38163b6102c3bc443b4b929f8ad9113c7165cbfc131a70334206894fc9d871854f2e5e50ab42fbf2f9d39b31e3357893b77d8e32ab77b88a31a716c620c5441f4523ced276aeb0769383e35c7bf478ef2fc9d6f99a55c7a105b7e8faf2958a633cc2f2088e4a508c8c45e2db1f3b1725f7bddf1fcf35b20a8df7efc7efa137b9437ea7568697e3f8f3e45cd7a840a86a0942960d9851c20869843119550b7f1ea6cad4362c6d4948761145fc614e9fc55870ae5e7693e8f265fc0d62cedaf064f24ec3a7c792abf83eefe27bcaa6f58328731c8afe63cfceda113e97c5104ab3a22a7d841b0c33e3bec44132a3d5a2ad0bf8a84525c9714994fb092ec1a7364c556ebafec448eebf988367d07a9627630e3c384a068dcf832066768887697251ae760ce397d39f8fb))
(k 9 17 0x608fcbddbbcd92343a7f8e1a84e82477f0fe5c411f4fe1c7d2769c9d5e2c711c7d239fdfcf93e8f1544a2fc527c57624fce8421b7f5b06cbac1bdde4e938fe3fc74b2bd3e1888a0ebbc6283a7c9c0dca87372a73faa5cbe6d9af9f3f17be74c5b13fc394e9f2f11fef407af07472624698b3e873f4b06c1f19d874793afeb6188b6fe9713e3c9d0e6be7cac7d5c92a7d5de1b0428d3fa707683b44f5e6ca7678cf9fcd91c98b627f8706c59272643eeef9712b5f3e7e5603c4e62478c6bc1dd38733e870727d1a7e964b97587e764384a8fc523d0e0f58de3d16c53a7fddeb63bc7882a972c54e873f8390eaf1fc9e870707bafd0e7e3b47f1fd3fb25f9faf47d33c9f3e7faf9e20a9fc4725d14a75d138392e08d39fcef0fd1a53b6d726e93c6ecef278f10bd78b6f165c6167c7a1c452b47b97bc8a2a938f25b7e22eda1dfc7a94e870be798bdc1d43e389c419f1de0ef178580a7d648c683c3b075093b7a0ef7f1f4c27f870ec6e411851e3c4123cf8f50b33e4788f7ac8f15af09f1f7a6da9c9757cf9f94e2711ca71d9f071e2560d9bbdfc63e280f629d3f8ef23c9712e29bdd9f3a13899071949cec45477f1ea1da55b623837b622eef8f2744f0e4e8caad2723bf8f15b274bd612bcbc5b6bf63e28728fcf02d8efe6ef0ef077858f32346ef4f9591f7aebc3b23a7c1c8f5b2bcf2a7439f8f14b03))))
(k 8 13 0x4b4a6fd4ab44f11bb12c4ad589c8261c87e796296296e4553907cd8a24cc435292b6aad87c70bc4e44554872364b2d55254eeb2798b99bfdf84a432e5324ca9715fedc952546d6e5499912098d9bacce3ebc451150c0d9198ea611a1e788a65194cc4a0fd4a952951ee5ea878a3147998a3dccfbfb1162aa32d48ca55c12b6be267c68ec849af5ac49520f1bf2154bae0f1b7c523dae1e2bfb197))))))))))),
    (br 129
(br 83
(br 96
(k 8 13 0xfac264a3ed5acef1f58b97a8d17785d3bcf68fb7f39237bc6c12d9ab454a92bcbb9745dc8bd7268bad32d6f36124dabcbb8f4f93204a7d75eb93b40627ac6f784a132e6ef2eba724d2e1ed53c684b521ed9b5de96177b7c09a7377dbcd8ddebac3b2631c78099b2ce343b3e6618cf7834171d077f38ddf3bc9f6a8b9ed0fb4bbef593e9bcd0764454975d83a8d9f539bb47e33f36127e4fa3c7da0d3ef332f79f7a783dafb504dda0d092d)
(k 9 18 0x363303c122f589998d54426c4ccc7b2f4d04c66014b1773bcd32f5cb8081cfc87024ec6a32d8c093b14cd41b3da0bf8f93b4dde13629d8d32d1b2bc8c08aeb04c3ccc072bccc5e5ef356315e0de9c98362f30e5a58c59318f2c2dd35313c6f5953bb4b9568085f6b164881c22578d4af5b9d8cd84dde0712266234e04cb4669a099b666ff369e1065d160fe6d84331d905fc11cc92e9bb326d675aa91ec7f5e599eedd3401a7590fbbc05111acd806357b21e2c3f4390e67674e29a1c762cdbbccd34a70d8bd2c8f4d9f906ec25c78fe97b312d1f767bb12b024b701038125fa7979262b17a58120682534965ba7998c509074845a49999d8361ed3ed1ef4d0bc661a5996a080a010d80a0e028882a0dd685f7b79c5a698e93e071ecbc221a7eb63d93e3f19cd936a70727c425e1998c9e3da0bf8bde7a4331f9ef132663f0d00a68b1631f5ad4cc44dc3da3f1fc147f151f6b1435b1bd06c12113145574008d8c61e5c848a2376e424f584e1b049ef4d1f4905721983e44410cd729afe6ed09b081e63028393e5e1981444341b269267e3a6205ec66596c359b334f0bc48f5ddb822b3a726e1ccccd3126d166e1f33551174a27b00d5df7ac9fcd26e4572669a3da08c64ba9d3f8a03e4cc6039d65d9189d67613119bb6f783a063307d981f1e439ae97c51f9ae57b4e5ed8aecd52cb30033bc872bbb2cc5db1a6c5ab1af39de31a6f4c632e2ee6cdcdde095b175acd364b9788dcb95eb1ef076326cac031daf3f25))
(br 147
(br 87
(k 8 12 0x7619a1866ddf367b26eec7fb327c2f1723edc93276b8579b3d85f274e366f524c7bddb3c49f69c88b19f1327c5a2b06f4c9e022894212538646ca75f999725afea649a7c4d2b8bc932beed9e20d95ccf4d09f144111130b4043e62d2cee4962c2d0445a1a1281a220a1e7010447b19868040afa40d7d626d66662716bef3147ac64dcd35db242f6b8fc74d93263275e2cc53dd087dcad4d628967f0c5caeb757a64968362d1db5)
(k 9 15 0x1fac6a1a136f689f7bcb47f3e72779f3feb22cfe6ef9defb448bf17d64a258dc4faf7a793f7e4fd89689e6a1b974b63a07e448b469355b721f30a24faa0a068fddf38fbd764e5a4a02179547f268763f551d24c237ce17a4c9353a1a98b62b2714c3e0d7f2d2f40d2f554037bc1737554f5ac4d47da4ef27f5d8aa10f99ad39364faee9f778fbc93b926e445a1a1d977725dc88146c2b1a97ac5679c0a2d8b25090dc661fdf48fa4dc2fa1511fc86fce3f8bf6443bde5a04c5e66aa049a88e6bbed0ae2f1d8dc9c631bebc58634728cef0bbf7481bc956bf8373bc5e64fa2d775d0c9464159166e0291ec699330dcfd341be48bd26f762a97a89961b16c6e0a1372c439b5facd4392158cc053706d0eec4f599796926b10deec550ceb926192f23644d43761814191feb87e1f96816ec8d2f0764494442f59ed0ad7464930f89eb2ecfefb49a2eb776414bd22ef3f3bf7dd2158bcdd7ee7b421ec82bfcf8a0cc6cf587b5367786e49b0c6dfc371feb8683625de8363fbd27eb06df6865449433138bdbb5106e573d8d9442b3fbd2289ed1110c565b8579b3da4e9c93df1b0cdbfbbc7b49b7c342dc99aefe5eab66d3f866e936642b2dc58484a0d29c93dde0ddd2219ed0f8b0dfc3f16c929380a2d90eec932f112d41))
(br 139
(k 9 17 0x10c97e6a0c9991c3b1fbed074bb67df1fce5d86a210c824740d5efbe264886f71433438428264b1425344b1f82db3306e62c4d1f8d49b33c7305926a8e8339de6489cd86a198d555738ab7bb0d46664cd91d6f5ec22583325d996796c39e2044cc963bbb0ccbfa72b9ba50e4a685e221a72b9b2c94d9e2208fc5e2a73304c677f7608992c264a6d7cd87c4b3c730d722adfb3eec17fe733c7b89a7bebdec41259764b10a690e410b97c589629966974e10a6cb95966412e4837620d7821570437bc5a1d6137691c445e6df2fc67763650976229b364d936c5bb14cf78e30d7cf8c72e088bc9b166e4f972dd9b18cb98b2f173965c91ebc309093c4bede4c20ee8331311c845f26533152e9c4f8b4249b578882d9b2e64d16429a9e0c97b57bc1a5521166c24dade4cb4b72dcc32fc513e5f76820686cc55b8485a22316dc33b31788fab76e485356c4d168331d1a936b72d091f9cd4332d190669a4d8ccd49b2d110d57c49bd90f0857143316a68af9b114143)
(br 163
(br 67
(k 8 13 0x7f498621fefe2861bda6feef0fc443b2597a7e437e25fa1f16ec4f30dbf8b6e1366d163fb149b7e1889517764ddbd09264da849bdf688681b8618efc44fc59b6110c77175e4a89acd872345518a6c9862f7624d84b2212d084a55c50d14f8d62df812c895716bcc550db83ac5b19f22cb1d313fa61e66a184bbe498bcf5d8b7cc930b4c48d015f29290edf4d28bf11360a34df891742232d31c86337c431ddad)
(br 75
(k 7 11 0xec518b0ed6c86678dc28bf8b72647add0ed654218df77b141b128dd1c1bbf90eccc721dbcd98ac110edc4307716d67c5f17f26ee4376790ecd6f4211c865a5115d8a43310364edde69a58b5870d9d9446e4325ad)
(k 9 17 0x1d9b93c7da1b0fc3e5b2786a68366286836488697316facbe68d0f59e70ec9b7268c8bed334fee1dbedb9234141b1bc8bef251f68fb46d165d9b834b44d61962198fe6c6c9b372cd421a8b550fc21998e8871d4d2bd3ead275b77cd90e099fc796806dc99ab9ad7d656923a25ed26dcbed26d8a6299b3722fa484159f392936ad26df496feb610fcbd7621288f2611e4e46bc5595014ab42238b525285365a86377c98a736a13f0673648b77d79bbc1b429afb44713d540d2a8e93c55e1b8ed1fefcb4b3438f762af1f9cb4768c59bbf4d7d216c8e431ba680d91251f6886bbc425afbc441f2f7aecacaa458a89a1a19888a13306d5b7ccb526f779fb629283f7dac5056fb4b49b5088be90ac6e2a8a87f2d2453434331b88bef510f6af6815dce1dedd03c8611931f8cfa3c1d168862b898aa9876512e4fc115ca18d8534d15544760da1e182dfe64adc966236a09544574718d0e2df687b1b0af0fbb4bf1321c1a1b7f0144f11371f888eb7ad62ad67c03ac4437b42d15088862e88868168411134fb40bf9c3b9d65ba1ca8bd5d045639a2681c225a4eb058f14c3a0eda8aec50886c8be9054227e2a10f6877f197b43aa12ee56e4bda153ce0e8340db97d20eaa8c6b52e54cb393917d65d95c919306c7b50c572390cf58363d9b81f13d9a992aadc34d17443af24ecd6aa1112e4435d2f69088e5a4a1ed218c6c34d244748f4996d8bef31)))
(br 155
(br 87
(k 8 15 0x539872e53a5cf994e324bd987f0e29c97bfb7b4a73e61930e1cf88611b8966cf6438962c8b27c995ea731836a71bcd99af68bfe616af6934c650bd8ff267c484550fcaf93c525caf931e6085f696e33fcca12be4cf89791645d38c63f9707f7b4a787598987e2722d2e125e3d95ea761c99431643ae35d8c579b1744d9b34ece9c1b31accdc0ec9da8b3a734ec54e44d56794fb66aac4db5d6315f398afa4c509fcffdc2d3559ebac6316fe75f661b3cbc4d1fc381b8e834fc21069694e660693d9dd849df7bd21f9eb9a6fc4467b4d36ede9167e2232dad)
(br 95
(k 8 14 0x7da7ac7bc1b1f6de93da1f68d93ef69167eb48ded1ef14e965e908fc8d5e8dbed006ddefb47bc469fded7ce3f33e57de4a2f4945eded7ce2f4debef3509efd6363f0961c552e81b8d2106ef48367b5f68a11b2ebef0d06dba461df346bfa547b40d81df68fb4177b47b41af9c0d1f88d6b4bd24212ddbef2d154430acae3b70c2b2f6974f4922aa3621a6c2dbb24d36b7bbcad284fbb64214d354fc71434c321c58487f538ae7ddf69fcc9b3ee7acbda0d25d7764bda1ac69aa1a4daee281b8d0a7bda437aad2519)
(k 9 18 0xcc7de0cdf7a68e8099983a4efbcd4bde5e87ec3bf9cbe77bdf79290e1a895f38464b9db779263a21def06bed2d12cbd27d6538fd547446beb1f3def3521c9a17a9b052a5ed60a55f689afbc658997b48edde360d85836460d7ce5a2f7aeb4ef13c348d16bef14e974b2f799b7a6ecd39156beb12c473b3779fbed25010948712958c25a034ac253096a68360da2cad1cdde0d2583a8e660084c5612ee94ed1196cec2dded15954bda4d253f2f49bbef78343daf8c1de5ef3de26974344d3dbf943de099984a7e0e92e9b81de4a767ac471d954555996feb18c36bd56a345a6af9c6113516565e89e5b253b0344d06c99ec564bad9541b06929f90ebd2f64ccc613724c97bda49c6874d5f58f69b1f8c25503e2c33630c8a343e34206c5df9bd2259fcf629ccc6b368b9e227936916113cd4ec3725d16c3aafa4dde22d1cacbd2e91a5d5ef253b1670ebd0977c7fc35a8f626c3af69c49a78d999262a8d84a55a745968026eb5ef03a7954bdebda4a6a45a6cb630aa8baae6efbc84332181a1faa974843fae96291551d2ec5e56bf10ec3f21ae7d70778ec109d8bd73e285d56a195a665da1cff7785e4d2f9ddd08065d0686d16464a21896a68b10c233f15e63a458bf12ec97bbcc3a1dda2ed4f2c4312ae9680e7d603eed658fc4dd3ee5ee2ac554bb1795b62566b9fc66860be34911d12ef55a4a6a12238663710ae82f33550cd5a30909f9c24d4219fdf69262ea1ec86e43bde2590d84b413909a35a15966b653b4e5ca75e8b55b16963ed2594f3bc218b2d9d8dc0da58bc63d72d53722ad432519)))
(br 171
(br 67
(k 7 12 0x10f14411290ef4097565421cf31a93ccacd16bc69fef4fd61a8c879cf986b22174ac1e686838b4e678fe7c44fd707cf1443c363d38b69b10f3eee84bb3166c6ee2d3986d7a1b70b522439ee844126ca9267fa7b1)
(k 9 14 0x1224a3535c3a3e57eb2ce4494bd66a221420a91250dd346a025392cc166dda4544952f69e7035f4825a71368414d3912117e561baf3094b7a60da18bbbd5ac5a084b2d1347c1322f748bba1be20dcef2504c1a150fc74d30ec7ca18b252c56c04330ad44bb1347eb60d8340d2f5da19680d3f6b8a3762f056449444278a687e8b2d2b1356c7ebcd1352a5a62c89290966c35ba452a10de80601cacb6425e9112dc35f48b7a1096f56249adcff6a7ec0d959ba51111357a4a5e92e86e2a0bed17a4a1fbde834d43a2697bc946a6e876f59f335c376b92c7cbd8b21e68a12512ac25ef2521051663e2128d74c8762288d7064426944a743bb04a029615836026ef459290968b32598777426aca87a495be2df17656d3c30b69c6f62169449b3508736b35beede97b45b6a82fbc932f486960ae54bc8bd710d9f2212b443deb8ac258d3f84223a5cdde97c46a2d2ee084a2e8d8bb0e10906f41351c5a721d8a074874f263fb5cddc52fd8e5c2125cada886932ce9c2d90a466edc3710d04bf5b928bf5bc6834d47f2da119))
(br 75
(k 8 14 0x1a6ad1750e0f328df1034bb6e53de94e69cfda97c47c56addadfe649b1cdfbd4f87f77a43c8d9966a7b70bb3e16ed8bb6e6ededa91a51169a64b5ba23f9ba6daee294e1f16ed6b084704be2be60b6cd6fa216da8fe25ada11273e629866cbe21f368c893e97c50b73f83666382889e9a5c2b218dcf88678f8a2ea7f069c5b0f30c22192d99fcf165c69ff317744fa48261c792e43b39f1f597cef7b7437188957487128e90e5b4f6a0a37c69c5f1a72f8d9ea85ba2128fe5b6b420d47fbe3f9c21289ba621d90cb5f68fce874118947143b4ef2f8c590c96b5f984f18b22f46f4951092daf821277ba24a90f4e4b6be0d992a30e0cf99e5709746842110c8e5a189eb084332d61284bd62dd16692d6bf5)
(br 67
(k 8 14 0x9f086ff5e8d2bd2f7a4684bae4f918d6b412dd977a212d6c89a67b27cd55f1bea4be893d4f9df97ac3a2d5eca85a8d2451a7c48dd166d6d88fa5868d27c43e5968ff9a3f9f1b11f4af9a37444da2ef899eb13e246e8d6d0986d53fbe284b97374830e5bbd2348bbd30c9bbd097565430cb9763e326069864716bc911aba72a1fdcc45e24b9a12c8904bb27984b65eb25bf0340d2509586bf167c132ecb72e914f83a2526802dde5b2a61a4d229fc5b115cfe3fd789e37cc03765f300e884baa3e90c4b49a8db1a10fa43fb082988d47da312eec5047da4324cd39b612d3344341184b534bd6913ef0fc148d029f71f7815f299a05511a92d6bf1)
(k 9 15 0x4d9bebe3668d087364ddd93f6602d3e08631fe4c619fb30c4212d33daa4a5f141a7b52ed86219872c97d714cc24fdf1b310e2dbe2c11f1a7b10bb2dbe24f11f3b50024bab4258976cf63df137d179ac10b6345ddf1a11fcc6cd1ff06d44d0346283bb5a2f79587e2a0d335420ddeab41bc5252bc4fe093f6259de9bbc760f8ec16b4b419a682e5a1a1f9443f2d15611623a588ac61ad2d06c1bdde4a02218cc93c51bf7736178dd8bdae12c8d98532d12d887e432345ba2b1a11127d4226d682a2db118add0b6f9eed27d62ad130b5fd843fa992e3b44f9683f77e192a2d4d9a73e48d68cfcda11b02aa25987c598856250b425d10945b87bbc5d8b2c42ad0a6c44bd05314946ccd1fc7f8dad5095a9fc50d4127c2b986bc93b38d1449fb3186be547f678fe43b31367c2d189237c6bf0412caea88231a3d9f3d44187094c2258de3c31955fd783730ddb5c97677a10c6e1d23c946a2998c883a3137c946a7cc311b9693edf618dd06c451208627fd50965b6342698a21a1fda08024b8624504a3be20ac4dc258b09586b5f7bf1)))))))))
(br 135
(br 87
(br 149
(k 8 14 0x1fccd450840a69af73f5532bef898abf668ae2c9358be99a831abfcca7be23eb25b50f8df96bba10e1b7c4be3167d7e2fbcc5306c43e25f1dd7ea439fc25fea45ac4fb7ac28a29f105c7cc5357e25235df687bc7de7acbda297dbfcc9b53957169a3faeda67f3cd114f8d88cf7e25791957ae01cf7a3df11f58faef280496e45d869a6be2a66bafe2cb112be976fe667bed0fb8f8d8895fa8dd2f8abd7daeb5ed2ae1c3dabe25f72121eb62af89aa3073ef8bf307aff99969b23df1b91914ca23f166db8bda4ac5d524c9362a894ec56329cff6cd32ccb71e7fcfa9)
(br 154
(k 8 13 0xdc8a29d494e45c920f04a729d88cfb9648fbec654a9056c4bb25d5065525d89726d4a96298a5206c84ba6e5d8fcec58ad94532cbb9326cbd773625d90f64bdb8aa654b26d7344f169dcaa46e0d8aca41706c8514d32ef352a3efa5077e283e0b34c6ccd5c90cf326c435de69b34a7e54c4f54a554ac5a74d14aa65f552d3972669eb33767f99525de6a54a9a54d136af9e64fa954c9e2bba7c519a6e0eda7250d2ac76bb179c7f26a718afc6ec6cbb418432e5dace7cbc4f257d)
(br 159
(k 8 14 0x16ccc7e66af88d98a9b8b14cba6e2e97c5379a8a4bbe962cd3f71f92f88359b7d4fa52af897c4fb62fc5f797c4ba7d14cfa7fafa47d2e88962a5315bafdc1d068ba0d9e63e8ef0fa7e47bd63ee788beb2f897d41a7dd50352b4afbf645f1bda108fcf68223fbd66693414d55f12f8a68696a5f1ff266af8bf114c0f0a9588bed163aab50357af759afac3e2dd045623acd12bb266df10d29d35f7e483acd3e8fb821bda6d8e9aaba6a86df10f8b57645d978cf99b9edb0faeae28a62119e1af9c537da4fbef4db91f6af8b647eef8c13d8e9cc9b303c5f56225f11ed7de158fb93f8a55977649b4bdf1b91906cae3fa6ccc4e3193c9b069995ebb1743c7851331569a1e2b8a9590e4b9637eef58fe7fa99a7c4bb36f16e4fc0d3529)
(k 9 14 0x335ae66b14a47ea123f7193357ed31673f8a4f169b175ee453dcaccdb52e2ec94eb329f5c3e37f9258acc58ddb4d66fe69c38b3d3078b248bdb15f4d678b3e2c6e46ee6d99f75cb12fbe298a9bcd2c47ecb1069f552ee9f6fdf889bbf10fb77222aff249b69ca9f4bf69976cf9b2fea734be24f9f75db2a91b74f924fae4ab67d9aa734cf54b247e6c93d66b88dadf326c49cdb4cc7721f166d896269aee54af5f9f1c9064fcc7f15e4da8f35d1fced4d91f7d8e68b5dd66dd8be7526da2cbb7d7e21906bb7b38a66976fc4bda5da96c8ae339e5da7896c7e2dd3f2d4cfcd6e9f329d6abc4cd1097764a762ad6bf263c69d3ad4be39a318fa66c1b931d07af779378a33e6c44344bc9be95ec52d8435bbb33d5f1662ac66e3c629ed0288a47afef4e69637b46eb3f044cc87319446cb5211d29d4a53aa714a762df8698afaa67e72eb08474bea5cee86972b17d3525ca9539a687765a976972e76e9d8c0cdc9a74ebf9329d5f165d97c433725887cebf24c90cdfcdaeea83622e9d0ec60d91c84bb332d44d0f0a89ea20ba289a4207ad3aecce3ccd5a89bcd6499ad5a97e611734bfd52a5f408e4dabe52a59a7f3b5511fc8a55acd0c65749718c6ca72e94ea2120eb27d0e360caad77a28fdcb159bf129c76fbc1f14db92124d0e5da1c44cd4cbb578ba31d381b262204eec6cbb629283a4986978d3a900f3e8fcd29eec5662cba19f8a95d34d52fa5c868433fdd35cb))))
(br 108
(k 9 14 0x15a3ed0d1724e371d80866198b8fe430d190b13353036644d998fa4e7e2211cac56a79b8bc934d81b3e4b26d3ccc7d2ce343df5a5ba1c121a7e236dc090513f6e1a658e96f7bcec56b09620bae64cfcb73090efe768a4214c744f99867fac4399bef0d074049e20f238fb4ac4f2f16f3bc87498699908fac361f599c7b2c21c12ce6445340e8487e2206c87933f178fe5bc989b766642aa0d85e960d8930d9906d9a4993436dc5dbed62ac6b4846fa1e649b4facedc1b06e4c179b43d68fe2b0dc79980d212c4440d1b8d81a5e7e820d8dc932f1f69d90e9321c3c9de3de5b81c048403cef6eb0313bc6d320cc38ba2932078ad376e370b9270e663061c8f56b05322e960f83536268bc375a2cf16640dc114c1f4db72721d36be24ba6c334317e28c2ad3e8863b620d9839a048bc74870dbb01c1e0d8080e110d933f29)
(br 96
(k 9 17 0xfa55fad146a1a499f68e83afd62a0fcd43a1a8abef174174505c460bdc9b65d993ef351f687d4599175f78a82a451fb657212df4d48bb326cac42e957d60d9bac6a7efbc74151f89a231fd49fac3afac1b0199aad157de4a022aaf791e4a1aa64541b0ae645d3f5cc9f9ee5f393b56e31d6a3df682a2b7d20d92c3312b18762b997de1a822f49591e8a25034ba2ea09aa4a6594cb166aebedd90740e37104cc5d22d04ac0d5d94e9e4a1299656134ad74cb3f29bed13c5d6471fd73cf1136f488baa7d7d3921281bcb2b0364bcb3519a25d51f8e59f836a7520d83666370a92a5d1d0c656822e8ccd4dde4afbc5d0b91e661997cd6aba3a1985c5d9b450ba021985ef5834d4bd62f4199110fc560576c15cd9de0da082b1d00c54cc3ef3da1d23d337bc8d0e8a8b8ad4b2ed3b4fc2b33610a60e2b1a93c154992e779046312d758c7920ea28b83a0e958d445170adf799deb06c1b22cef0d48f454f0f98bc7d035ef01d145c04630fc5e2e2b81d047f158062bbd215266f799868365de478aef787e558fe3c4fb77d61f8a92948aa01d16577ac33038689955150cd2a3ed009fac3574743f3343a7cc3f5d61edc90fd84bd2bd6bde1d0112c3f29e48bc061a5253a2caa2eaf7808661a6a688fbe9c972b1a80dbe257e892ebba73f3143f0154d69284829630d52c661a8cd145cacd744b19e5bef2acb34da3f642e9ae5838bbc362ae768febbd14ab47a5d2c8c14cd8bacbb30948b5619d68a8b925354ba2ee89a92ecf9904abb6e0f34cb3eb435539319)
(br 105
(k 9 16 0x36cb1f52acfd133d634a5b86c3f309072c9347c517c704bba5182cfa57e2fbc7eb1d17ced44dc53f5eab083afbc4385c74be62a020fc8f0e5d8d44d1f331b9ef7a78ae4d17210429a24f14345286df141993f588d7ce025f37de3ef0ad34349936d2aa205cfc04740118df7929963f410460d0fc76f8a35ba6eaf8ff518b367f458677a4c59324c3c4a9a5f36e97a534991d3e66d8837bc036ea69271a4a8ebef21b90343a469069f07a4c4a9a3ed3e61f89afa454844d1b91a7e1f92bef1f69f798a3aa21f16a8bb4d5f324e36dc43958ff2cc5994122c47c104cc61b33e0d0e933f0854c4724270e84a5f8ea887edd0f897d7154a8d32f74350463138fac173da7e23522091c411ddb94c57854ec8e5ef0cc3506642b0a84a210ac6926fa0a88423250d162259757836563a7e6283b6258bf524d7cc93ddb91f4aeea4bdec5993509)
(br 90
(k 9 16 0x532b425976314e6c258316f2e9f1fd77564b89f068b5c64c9571e29cba7d177dc99a520d568b1566345def2e876fb8c34a7cc97318af068b5e2464c92e834f92b66b8cab56df75289bb7074bb66335feac292ed89f326cc645a6eb532bc45419dd93e569771e9f33b31fd1e6eab41106c7a7ccc1153ab09c0d37e64995de2f1ab330661a11531048f01088dcd9bb4997de28b04ac0efbb2fc4b8a1b064c8949da45ab08e7c56df9385699568dc5a68a208886778ba7c45dd31f704354786842832ae3d164baac21830463d16ffcab41836ab8fbee1ad2918a56286894c20d8ba1a022e895047d6c111664453428975f6982fac4d30cc89bb31feac64549eab3133365e9bf23e2646b36833e21aa6cb38fd30441b35c113425571758e2df7ec82e23455042b0a8d43afbc073f9089a991a888174118ca4452108bed054ad1aa08ae422b934a4227bcab41b08ba28c78c69bb7084a35a4a318cc331f292a88a203ab87c53e9a522b81c8435110daf0a74fed86a9f4bdda992e33ab0758c57a683635bb0364b8a69aed5f630614b14155714c1c35610843a3082b768897683044cc2963251846a0f38f1071413111b9b3f)
(br 102
(k 8 15 0x8a0a9a844110a8426eccaa57229bf208843fa4a926809f7bca49935961a8a6e4b955e4df30465663239ef364461514c962f26e9c217fcb33552084d774171de4c93c98429a4184e6e90c98c62a25a0cb75fc9918fbd34299098c2f4b374cf2d759f10d4525d2fe643b2fd73b2fbc43958363b9305225411a8edf7e584e452391882210a4bd34ab2fd775a62d28ac588f53e583bd9f060f35b8a6350f8b7ddbcf13157ecfdea658bb4eb7df9306c334d2de4c1b1533c25b7cb9b18c5e37ecf4d8a74f163e14934351102442264853415049792662a69f447f486a4d9086656199f38f81d84473141df6f264d2dc565e4c889ef15afac211998df78ba2b091492d7835112c51a7d26948522f11d3404212e5347d64d11fd23fa6ccf2f19c1)
(k 9 18 0x3b1187e4a0a8c8cb5ccef7ea1f86a3f9de55afc4bcb5d67c42f074d4213b1f06c761d86f739969b0fd7caeb0fca6298edf687e3b5d60e12ca67e3b1f43a6b2e26cec9b1464cd47f4c0ba295a7662978ad931195251cb358b0bc3325e990e1acd8a72e29839f132d069b038684d830ce6c7c2f1ac5e383fd30d4769b1146ba61a8fdfacef0d62c1d24d3653a6d75a5e778763f0ec7ebad2fa6498ee2c4cc51d927521d0ce6c358b178a1cab4390eb75febac0e998776fbb6778687e5ba3e77a5d164b761d87e5f114826b4943f0b9569b1f5335fa5516114cc573b2651e96a59de1d8386833ad5b8fd785e3062fad9993570e1f91e6c1fcd936fd4834d9669b7ea4d9f10d12c339b1fc721d3655a0ccf9b0d1bd61e77dd9565bab66d075e17f4e571b77f8e4cc39522e9a5585c8c2510d78570ba6978ae25350435a0871e651e62ec95a5daf3242edb06e1f2d045397e55d78f11de2ba1c4c2510856cc468e2b9dc59583bad11cd4531d8384d569996e761d978a66a1a5bab464ad2b5977cc5d56deb1045129e5883560dcd9f1044521511b2c470d764dd47ab5342a2365bf5105962e534475619cd9f19de085347de4dcb2b4544716042294d0a998bc76289ae083a4a556beb2e814057de15179966a4ed1197f96761083cfbcad0718ac6b3cb410d09cab17a88bc56eab199164e822baad1cb73baf2b14e3cca7d3118ae335321c51438bbebccecc5d288bc76c6198326a079d9afd4c330d8eedc21308821a2291c66b64c1aab91ead339b1f2dc1e655ee74d8fb4bd34271340e561b411375a762be4c5706cce6c3b65d995a1bab47257f)))))))
(br 126
(br 149
(br 147
(k 7 10 0x1862f19b0c472b661987265bb2439c37f21224f0c6c50e599acbb72df244d2d88e358b178cd82e271a91e4f0cb4c30e50c3e37186374124c5a121a64b54c4bf09a131a45997beb5932ce3c958c3921812c25eb5c992092d14c14c47ea0482987726fb2cb494c51c9868b2519bd09c8f3ed2d24d42621778bafc43253914c93df0930d966eb2f19319cf)
(k 9 17 0x186a75f97a2f465fa8fd4a4c561bf1064e41f53b0c9b4584e4e983bc8b0fb895fa8a4721235bb1f691e07c91faa94a4095f9cd78c33f17de3d8865a1d8285afc424412d8b60a7206d04a4df0e74d7e4dd5dc80a2930cb4a14121d57723f5508a493395ce994e4514ae6bcc4f89429311453fcc630bd7242094d1f8e28fbcfb43edc94122c241f6908aef48d1fe20bbfb105fa9f98a9428bd516c865a7205e4cab8f0ce6ca4942d1488c4711a8443149eb7e7fe6175fa87b1524cb6f984221aede52537788c478f91687262ae2c211f21ada84e449bf3c519cd0cc765ed470fd4145a11c7c5bafe734bd24c5b9abffe2095fad88b65eab80a8fa2722ba3c2d9309e5acdfe649e88fd45b62523f714a2c8fcd2f71c4998b37a64ae38457f39bfcc27e991f9ba2327f104af98fb41a5ed0917b4240d29bd6fd412afce44531f3c36fbc2126848124f29050727b493bee3e92f69ca28723bd5cd19b26638a66d1e5afc4ab5f8367ea04828334f19278b0cb74c0516d791f8e0a64f37244f046354f298669a6685c6a8f2619a428e64b4df89ba6b365ecadcb080acd0f78560a7219948d4bdab913ca4b4451157242278cd0e521a06884bf0f7934e4bf29a512b920bafce4520a649844dbf37de3ef392d26ee4c422d8423999cde8f643afe2d78842954798ecf33eae6d6ca72f8cde58ce08bc4d35b5794e2f1ab8b2ad170e0f86a432909e07b93107c2790dc89e5210e4b0841c91fbdc876525e939250e48b7e6c9094621f871fbb447255b3df9ef306cb6c9c337557723326669a2be23249dc84a4998e4ca8cf3933cbc59ad719a1b5))
(br 86
(k 9 15 0x9324dfa7fa94aa1be619a4c849524e8434632cdaf2615e1ef916b121cc231b330ea5f892631a4cc4b32286ea83918a9837fd25ed3da128c5f8943aaa22cc64a1a91283662823094245e692942a5314d01a3e4685d840d31457b29c8725ead44a721084a23653a1c5e2d758c992786a6599429a50a4d04073b2a515ef2c50a4d04cd4d2cd440d45142b620a9c6eaa128c534a12d853269e4521064c2549f106c3de426b8caa90c10de97e1a62a653a349a0d2852e953e243a847994295c91ec3776562a75c7b03433273ac26a4ea45397bda079c98c796bba117b736495391ed2e32559495243d3a5d2a7c461a1e9c1195c929cf7ae2994b16870e6542b97bbc1033525ac38cb61d489e19ab8d166632a0daac872e069726218836a40d148cc9ae80e03a4c62f9c3de6139036a45d0681b5206928492697549b22da11935)
(br 156
(br 81
(k 7 12 0x8215c6c4e1ba9cce3c270a54e662d0cd44573933caf572881a9a6e50a54a1b9417b17258df1bde1eee434a91d144ab7a6a1b8053719a8866314f5d084aa208dc5eaa9ebdee508f31ec5d626ef118b6bbcbd2e8296abd212db7)
(k 9 18 0x2894ccca1411d956a54f25542b64aa84dc2d1a95e4d3708c9acb4f2de080a37168ed26108d87d6426652a9decbd58c787229cef294349e66f6e5e83e597726a108bc544bd2f139c15524cae1b09e2662b9db548704a709b134a937b0de3c334a8ec7b37b714e664d9b88f57391d958a57de5eb5294846cbb9356102c2a319183a362b94cbdb72b06c16377b2846bd0bd94aa1b7171fa956332d20c7982b95d016293318c8ca71b06c6317b7074d57ea5515f6e9753969063c6b8a4cc571b1f79b82e4ef65eb2c4b4824ddcae8bda36038248cd5778aa4114cf74a2ddc8377b4230b8ad34288e6f5812aa26d2de8ae4adeb1ecae27b9254dbd9a5208684abe97ea415caeceb2c416a28d85ca88ef059656539672a5cd0a4dec45049a97acaa4116c7882b95d133243bbd2f7547debd204b15343aaa305969a4a9ec34535db929c3bc15c91eb9b107b83654048f72eaaef4b4891ec5afbdaa2b9dd2909125f1538fd764b765a3ff8812ab7a376dcf74a479ee849b2fdf689ad964bef2f624bf26ccce453820a621987c516562e874dc3e2b61f129d27a6c2299ecc91c909726aaa028b7ba6cb254b7a32df78fcef9942ab212d12aa68f1a8e8824bdcae98da83da0942724d99958bdbe6b50a49b2d3e26e2f6944d112dcc34d2e848a229a68a2babd290662e5baef23cba265a0d86a5728aef1d0ac2e60a693c54bba3f12d0b47414c4c53751efd41f5dd26dca94499996ebbcb43f160eeb5415843b28ae4c35b95cac5ea5e29e1681584291365b7e4dc4530ee4171ba0e291e9b5cb5f7449bf520ea8bc5129ba50da9))
(br 170
(k 9 16 0x106cc45a749a84a11723542a95303286450a5063c955e8121ba95d18c669306d266db2d8c666a068c4ae43a2a98821b824cc3da8a1b7b0f76a49d7acc5c9886a3352ba2632d8cb6208e4391bc596cc3938f0640db0ce465a6ab9880d3145126b3392ba194e930c6cccc8b37530c61514e4e778c6572cd4f831625f0ca9932fe2c6c1b21942af966a1ba84233514c6ec66cadc41af5fa4c61b333154a7411b0343261457b087260cca88bb5a736d272e478fd62c319359d4aeaef154820cd8c377b21e2c550398a62a6439dd396e064d62c8b2f74c31cb5316b6eb600c94b5317b14c62b7b3a11bf6e5cd88c23ddcd799adfb393094325abd96222d7c993c477672a278b1870d70d4cb63b2ce4e5c5b012f65bbd214c5b5eeaa2d9ed843ee1d317de2dacca61e45acf54973ba52113ccf0dc599eb622c9833b32f5275e4ad381b2518ad684d9a57b23ca553bde083650a54df93211359add7b16af6932958c5edc18c4a5cdba70dc9333a95306441a95d05)
(br 163
(br 65
(k 8 14 0x59a08c66253ef8620dab184a266a087952bd291548218954b554bfb7de28734a1bfa54a352afec34315597bbe0f149088254a89526328ceb2ff7c550fd5154c2fc5ec17094ec8205cc4a1418f18d86572bcb0a4b65eb34a7dd7b1546261211428244a69581ea117b722c661b8c415337b0ec9e1899a5484a91711c314f18534af0418ca982c79b13445318ccc69c3114d4a98329b1127c494b3469671e1f19ba95d)
(br 79
(k 7 11 0xbd26cf396257d9e693626d5968a753b92554257e0868472d208565db91340d7b2f2c79676f9a5cb091f6a4a1343a79c1f1ab13ed4b4535adc9886229d985a5bd9c988d7de2791cc40f4e59d08c512d398b67360b4628e4520d58c8a7411b8df33284dd4c9550db956a7c155)
(k 9 16 0x16e144ae3c250ebd8a22e0e8b54c12883bb5ec2503284638f144839650db959522e54a854ef382e634395282268625a4aa8914fc9ed0c4a93778bdb8aa257b0943e6beb531e286a463555315482128a4ac6efb717134aaa67e4a71bfb60ce699aa1418f07c5045617b706463a953be6fbc17a7c59af616c7928457b47b0bf10c6824aa86dc2b9d84a1b41104dc61457b28445a9531439a198368352618f0d066152ac1e5a560715f36a7613343a6e8ccb6a4512542e5a1a559bb36a70348b2a338207ed5826ccaa6d5626cacbd37a93348f46d492b821a5581ca78b43953365eb10ed654c4af2deacaf3e2312f5866a47de87b5255d22d429b21d2a59cde081a250b5844d16988362d291145a325382e5a831e184a266269b8320d451448a7609493a9512844e36090dd8d05ec951624ac19b18b1661cdd4ae831a702af61b9b066840dcd8a38752a62637ca15ba89992a550cd449a6e1989d1c0d148320d33450644a1bd4a0882209ed05a620b4cc824f1910495f78362303e3267bb425095844519031449e2873504363cc357b3c4122bd95ea1b71729d36ab2e4af55e6ad494250d136ab190393cc4118b4871621c68673752ba5aaa49e174ac4c4b4194516e5a2314a181a4da9d842d5c98942b5286a4a7c1192d54eaa6654a841d19cd9ba9aef)))
(br 79
(k 9 16 0x11e50c5942b71931d6e3dd7868fd4c49529ef4b757b56e584955e956a719156a7bd62988afa128557721bb21c937720cd38f75e46b36c4393f306f2ea153dcdbaa942b1078914cf55df1bda1caf4de8a1192854fb229aae2572292d1ec74558c92f72295db51436a26b369455154a50dcd2f5849b4ae084d5b836b725cd2c5849bc17defc4410cc331abef612944d074141da57de16bed3109b4a20bed0dd907ccdbd25ebef2de4c9dfaa578ab6259e0a94079511ef584370f92ac207ef4aada8a51d136f4c41b1a9ec1bb725392f441953657b4223a84251cca9669397b52ccc1952d686dc29b54c40e5ea35f7d382b5ce2511e4eac6453a85fa98a617e22094ac5313158764244d1997a43a61b5295821a523cc7d20aaaf3455e0a5414b12d1977c4b765deb349b4d16dc972410b586d45a99ab17e2fbc7289048f635355843e64d50bf52dcb6fb6e4945b9b904a15e8674e7250942fc5f782449bdb5461cb185bf6ec1b95514c7d21caa8a6a70532d6f737a0294eabb94d1f4ae5746efd91f985607d97de588497b48e3f307bef04dc969891ad92ae24cd091490eab26d34c1d92acc4cb18d0dc869f1)
(k 9 16 0x2d54230d292f822a86e25288ba839a06e0984b109734c252e0bef7e219942c10d0b45631a4e5c9b3d839891ea723df5b0ec8bf4acb84e2ba4e5c16ecca92b37665a8877a07254c69cd966a1d3742322a9843218985f88f65dd9091639a3db094e58cde091e6dcb98b276a52609744e3070c5595304ba60b0cd8aa7b93b10124a5eae4c68453189726a5c89462f74e048f65223cf79ac10d2a856635e2e883b28917463725794da88f410cccb2b29888ba52091051e5d1a9ec944f55cae8a65d2d310243dcd9697bee4199691735844d99663afdb3375451cf26d1b8662c986d4816230c482fbc2503144c1a90d2f45b22986835230953fd7f497a952dc6f52fc4bd54ea8aa31c101f41a91486bd861a9152f6cb0c54295b77e22382b1e26db88396fbc7b18ea85a1a0698453825657aa4632b2a704c15a88b52f63f123ea6dc5cc15a872370e5849b499888a1b52a6608124a2088e4a1486d4ae829f1)))))))
(br 138
(br 87
(br 159
(k 8 15 0xa52f11aabc50cb94fbb1f49e8b8319b8a5edbe20d968369a5d9f27ca763d713ea643a7cbb161f879a0c8b9f4329d0e62cf87eb931a1ff713162a65ba3c633f0d6c421db5fcef06cfa09b18b842634f2ec1b2d9526d8aa91498b72195d3714fa69b3192ad521178b99b13d8d567c4bd6aa944327a24b44d2edc9f6ec532fe2c4d372794ab7438330d4bafb218c845bd598cf89b2cb30f6e0cd59f314db2eb1ebda82645073762d1b03e3cb71704c3ccb10dc199b3e6d86f5c65ded2f1856e62df1bb3f0fc05392b074cd629c90eab892687255aef147d5cdb8d8b1c52f215b)
(br 154
(k 8 13 0x3095c37158865b06d4c56fbc2b0b9ed0957437358324c25bd6e8b95b4d16df4ba16d849a31d895cb9931e6498c64a0b5876449de926c3b95b1f6d47d169b9f12d44d5b06cde0c84232786ea65aa199a215b9f0fc9746a3f14f33e8d67a8c22991aeb10cc230ec9976b7b44f87364c28a0adf887ea115bef6a97a66ec99a72ab215bbb0fc1ba99ed2e52ab36eaf4b37dd50dd7b41b4d0959afa05d6c6f7a42026f4d4255d2f)
(k 9 18 0x1379a598c7ae58e9ff5364c6d72fd865cacf64d95ce9873aefecc3028c6269f2e4c7affd5f799a6313cc7865898f5c37d3212f5b26a5fb0c52b0f3714bf61aa774374fe994acdd72c586051796231e1899533e61ac4c7aef94bb52acc830284c6f8669aa67c3f4f98f5df7962896c9422b4d83b8ab61f899666e421094a3a7d357e22d419bd632e66cd95ce997a34ec57214e29f110ec659e9b17649b0ada7439a4faf68bea5f8ae8d306f0e0c63619867c4af831318cd9bd16cc6376d6aff9836b38316c19ab3e2423376cb521b18c7560d90f0f5c5edc3084bbc391bab36d7a7e156f586af771e2f4ad734936286e293d2538de24a37a5eb30ee97acb51de21dc8e966fa1f15a97255028548a58ad6f68d3bb6bdebcd27d6bba5d8849b152a94e930510ef6de9a63f7d18c5e54eb98b3e3f3211d531fa96a62eb8bc55bb04b72437a5cee8fbc32a91d085f4d4d32759f999bfcc84c33e22d4fcaf761f90f5e3cc510a7c5e5d98ca95de9f17a19b2a98b26ccd5a80854326ebbaa4daa4a92d074369b210255c498d912a629a4d36c2549078abb5b3344a2eb59e987d7e38a9b433f16b8aa92a5369e6c8f885e25a92a74d3686ba1f8ae9b1b184ec9b2aa98aea92336401b9128af6a866a26cfc835761aae3c618d9525521ab8fc2fab2bcb)))
(br 81
(k 9 16 0x13bd5625aedf8896fbdaa3e90836212f39f7956b3215b1f784d0c31909b81244ad8fc5525a90b081287960db4421b52f69c1b688ab6ab62f5deb091adde1d37003bbc1d5ebef43d53f27cbb4f9f45b5dbe57e25aaedf783d51baa6ef318c62d95171bbd67062f18c9f76564ef18c6c1f8d8ed84b93e9fac6d6c49eef1f78dad53c632cc06b63f3721b70fca944a597bc4d760dca2fb4bb01005f59625210c9e963eb132f5637631ebbe57e22b86c83619c8861b10d8ef78ae2a25a0c4bbb2d7de10c7e264595ec34330a588658958fc957df06318267fae2599a7f77aa308b6fb4373ed3ebd91179a2d8aef4fa721b8b62437158c90c782dbd64d1d88e0d92cb49f10aecec5d65e9e3ef54942bd16836ddf721222df885aa1d95a888965eb932f45afbc2a32866baed3e5118ca4420d81c64dd743b0097afbc121932c7cffdc23010856e3372a932cfbc46552b20cd75ddc85d00dc9f10f982f4ddea84642bdea094e2f5ddc9f764dd625a7df78527e23a916e7d392dc72323ed48a4d52edcdaa181211a883243af754c55de58071e960c9ba4fbc47aa01c7add8cdd2429e06d3efbc0e23074fcdc0986ef78363a108fc9bb7bd6135)
(br 75
(k 8 17 0x10a548c3e01f145c5a029d90421419273e6a0d9798299628db4b891769c295708cbc2127697aa9582e6cae8355d0d4798ba63d71317a0ed493bcd95db5609a8365620a563c412ecca585d57153b203e2a5952b3931745a4efd9b783074bda95532e8522f3e2e97a18994b418ba45c527c788523b11a8624a9084533253086de4c634986a1ad486b6ac14b0285a434e61b2c211ac9a8446152f4f12b7cc1516e0873aa2797a2dc12114c76218bdb81739084ec532f16cc85a438f03cb72d126362291c39065ecefdb116fc23173561036a614a2932961c968766c984d98d377def390838a5e5ac493220dbc990ad846e0b4c218917a9d3c47def46a08c29f1710c838f9510c9da21bd18c1c9f155d37)
(br 147
(k 8 17 0x208248308ec96e0e949041711b505c7f8e268a69683178122f432b0242e1fcef0fc4c049f85c1cb11795ad932028b87e1f8b948a7055123d042e9dd6410b889b8bf61a597f062f0b48a1488c1255df70b56a7c52c5d23c7d354b08d77eb85a3f830fc2e5e0b472a6991a97439179f4327c96450b4441711a4c7de226a26907265211a846a5e9e29c141b1fc18c63fd72acbc3f50cf9b805179c9148f55a641d3f2903762932d5b01134890d71435938306a7202a0c3a7fae1a8b67c050e8a61d112f5527c83350e47e22b5d3e6a20cd53f6c8f168fc6b6206cd49f5ba98267f7e0b54c2927cb4fc24930745b3216db886933504d269b3f1761)
(br 111
(k 9 17 0xbdfea4adf310df78722d1b90855bd0e45a55b115714292f34fdcbf113d7f961b8ec52df93f629539d5144872d16d561efbd3900e4dc6af4e4072d979067d371732a760b9690e087df621f3c527ee49f049a6264aa6f778f331db623aacb60dcd8f336cf89b73e59eb8265bbbc11365316c393609db295362e11dfe58aa152f5ee9671a2a886f754fc119c8021f2d0760211876029e1d8244f2f9de0d926763e2796d626e420be7791a0496808dc95433f1549de37530de6c861bad8bdb806a510d3c609cb66541c9097ac745a3f529b12943916a5b0c5b21db8bc797a07ee4e44d2f0fcb4529ca1f6c3b17854b72d4f314aa119fdf8dd39154843a2d090845e419737bce43a1c968bcc92624c840cb75de49adc3c934f8b7295f7ec97ac139304a4beadd999dfb61f883071b1269bb914899a6c55b91c383e69899269b5ed1b074ecb723bf0bc426ebeb3ef076e4bd29b110cb108edd33269b1735)
(br 153
(k 8 14 0xa65d6086a410aca53c5bb352a726dac49e5b8b948726314a0a18b75f3392098a1790edca56c3f5b9747d2e9335e430fff70a473fc4c5086df64db2ee09b839a1118fac3bc23968a46c4ce291c44c51497a78962e8e9ba24c5d2b7cce48e1d8e43e6b935c50b452c6169745f6e86318ba0e10cb684390e918ba7e6e022f9b154cbe7aa66c783c4436ec114d62c17ee35c2fbe8f346dd82fe4fea509099baac124c8fbb7defcc1feab04c11120d765a6a8ec485e211b6737c45d9c9044121bd2cd7e5a288847664cd1a944bf3545d82720b53d2a4241b955)
(br 159
(k 8 13 0x658722a6dafd3463231147e1fa689a46936fccd14cb6c77585b2a268b82a3f2fd3574dc171127cc54463ef0d754ab0f3f0fc1e9a6d8b52a0e8b57764452ad742f9686014b4891788efbf2c2a265625a463ef4f83d353c2768d83fcd118af7784276724ed0de550e26ac4993eddded0853cb4d94c842728a0b6c4450ecef2261c9e108b94ad9725f19f18f5c1d08913f9439212e417393e37cc1716884225118db646df85f6210ca85ce4dc0d8ace4222690ad9625ca0cb92f3e2538bf5c899fc755)
(br 63
(k 7 12 0x6ef1b3779180ac617a7cb4390d908c658968722e0d8bcc53721b708c3a04908421d4ed1d8d82d90ef907a258adc210edca9eef27785cdc21a73f0845a109cc782e5edbe2150e484c51d21cb664431785c219315cc593232e72c7da135)
(k 9 17 0xa6eae4f682efbc0db458afc4fccdf5bdc90809c59908409fe62f34a906e4c55cee887c5208432ba25d987966f9c96f721682666f6f997b4222d2f7906f38b7b97de2f4fc82373f306ce44d65dc90872c51688664f88a68f06ca66ef29ef5086f9eed16ec57e2892dee71c168854c89b70863cdf348d588422fdf3457c754629bdb82ed78f37c9e36e8f7f258963be6ed8f7ee0d8dc1b4128976937de02a3d0629979169324c14bcc7d1b212c75ce4350d563fec95d1097e258b1624d53ef1f790bf329417278244f0490de8725384eaccff1294999f1797c75cd56290906414f8bcbd05c5b327e6437cc3f3e94c539d244af8e38b1215bcd3747e38a4182f723f1bdbe6024227b4fbc935890e6bed3141262a4ca752ac4e4fcc9399210e4bcd54ccf962c5d7fe3fdc3f0e54c39bce2f78254c51cb479ed18c3f1ba986f1e1fe59085c9cdecc8729f1f897b3258ea8729fbd73c452e5a65aa4ca7ef585321418bd3eb971c47845aa722d24c7242b61ca649921377c232c85122f54cd78f2c754e4216acc8bd9e24fa95338e10ad84ff17ea3ed2ef06c8211830267cdd22f4189321418f842233de108fe778239de08a0cac3f7ae7882a1701504350aa88ae1b179086a226e00c46723779f8d9fac93179ef06c1b9317cef21044b56c7de04dc8365365bf10e664212f412a68f2972cbd04ea97aa5297566483357ea58a9cb9836b9573e2de0cbffbe3be7)))))))))
(br 108
(br 153
(k 9 18 0x33eecaba50cc55bf9911447b30e6dca9bba117ccb731bb952a4532ecfcb1b79508376bf30cdb23b799831146665b14fc4762a58d361b732c1e76e4499996b13f3255b57bdcaf00d3d9a952a6c421892ad6e2d252c55641391e263b141e796ab1b2b4965699add568654957626bb345cad5892e792a19aa92a419e27d2af34d567ebddc79861fe387798a0e528738e62db8a65ecce1af32b5a6ab2670c1ce39b76eab2b53387bdcc55e63665ab4619ccc8434b9e2de54b7a5042ab33770e57b3c412a95eb3472108e4206578b8723145d14cf5fa3bd8265eeb302f9ebf57bd84a1d0855553be57aa754fccf2cef98bc44eaaa921f154c61df3072328e0a46714c5a905e32208b4855664cf2cd437cc0f90c641931c53246e83878e74ccda923c5e6cd0c61f3c991cd787f7e8f5a2387cc7c218baf70143e4791c5c410fced05c3ebac7a84a14894853c252f6a29549de7e0b872428e4e0bc64ad213bb7930a4626793bf6d7e87209c932bf2feb64c208b978a6862ae3cbf08714875a4b161c85b2612e79bb762acc89633514f6976cf2c51df7bd8c5d34988af662cc8199abde051693bc7467858fb47bc6c261c86c74c45e643178661b2ccb5840dc393f3cb79319277864333de52a613bc6c072509474e47de58bf715ab37defcc1d0ddc84b925fd498836134106c1e25293f04e260eac41d9db3bcb107334b9bdabde1f8e9ef07554395ed3349f7262336f6af793bc5ac233714bc1b16c98c97c4bdefcd92b925219f)
(br 156
(br 147
(k 6 10 0x16e895f9b6276397e419950bd9bec71544a4e2cc4ebc586664b9b0afdb37639bcedc17374ff5e3c3f0b93cdbecf270f8ab578819ee9f82e3353d705ede4c99265ecb95304a5a1d3f9f)
(k 9 18 0x4d254ac0126e98a529c515a9a112b50e6d6e21cac8f08cfb46e2b5e649a7cf8abc931fa19c83f9347a7c171b8ef2e47473a64ca3c0edccfe28661e60694a422d99478663fcb0feb66c9f029f4cb3e95a950dbf21185c954d9b92a9b2b29435798950d05cdc7b2baf2553fa64fa1dbb0899153778148c270b1f78f78d8231f78d8ace43308c4f3e2a158e9264f919684856508fc5c131b4123d260dc9e6d42224da7d42a55fb2f54b3cc39cf27d26b13e2498481b9f1064ee484090a67b391b0fc0539270f63a4099f6586cb42f1c9080aa8a15fc986f362f16283a6f3e5097881da724e5f9b93f364fafe4c798d39f4d98ab333e6c7e2b362cf8c30e7faa27d541b3905c4fa6f66ba853f964199e3962c987f3662c3d6936c51572a4f077a7999904dcad4d8b962ad87074cf39d78f19abd3e24da8424cd1de4de79b28a4a8154a3f13f2c2336c57a4fd291e9b6bd0cf32c45217ecbe94a4d9f5425a2867c79a1f0edcc44b1552aa10de7deca114984b162af77cc559a54059b34566c59fd52853f967e1c81a0e2aa6c5c331f92b3e6e58c38abaf1e284be3367e6fbd722926cd10de691e621fa6d84e6b47d1863c4f13cd8c2c91cca9aec3a14fdb9290e4fa67141fc3cd92a6ef9f2de6cdc9f4323c95b7377c39586613add140bbed2d0b4449b439086687290d06c862646c868a0ddf7ae53489266fc4d950861ce49f08e1c3f17290116f2a27c395eab8f0dc19df3392ff4cb9c5279a3d8b6f3e67a7c3b87184876f36621f8b44d27c6c5e624c908444d1692a871ea4aaf10dc875e4f3bd3955c1))
(br 147
(k 9 16 0x2dd26bbcc70cd6efe4393ea361986d265a12e7846277cf8375a7264b0441ad2d0952cb7330311c8a2fd14b1413da1988a411b09424b1499683637cf7de1c88a379f64ab49606f60ea7785e7e2124fd8afcab67a286227cc53c5de9fb113eb731178ec242f4fdf9396ec733d3e9ebf27ec42702849690663b5e3cc727cf96e4febc98d8df2adbfaf2602a4c6c9f2f335327797f3ac26a796e121bdf98a66a613764c267c9bef2fc33432b534ad610ce4c0e64415b95a998312c2d5ed6a662c3da188d89a252d19c79be18a66bc312b4b73cd32b5424f6f266f932962719cd8b8969950826168cf240d8ba584b5b1e6389cc7b78315a1f14b1e256e7cd9598eb315e2658897241e29669b6eb4dbd78f31ccb3176d0ccb1799963a73e0f13544c2913cf84abe663a1e4932294b096b66caf114b70767d36622280896c49f5fc484bb24fa67160cb734f5cb767eeb114c26beddf3933f)
(br 150
(k 9 15 0xb95a7bc270e87e0bdb9487e2f276939a62e04a6c2f6e433bc8d27792a2a0b0ecfa0c171fcd823b736eae3cdc49d684793b724e645de2d8f115ec7c99178ade6c398f2b0b4ad5ba6a24ad43314565e1388c2b4d0e866090eedc84a54d8676e520b824b584331f4968664d21134449f4dadca704341c8ed0143f3def9ef3779587b1da46873be7bc9e2695bf51f412290ace7f8972c91377cc098d0e95a7b397ea3ef22c24725e9487229bfa027247bb9ff247b2cf713fdc412f4a7f8e687b3f0fab97de1589ce4535a0e4fc5b1e1f8ed92169c8a49fb9b7610971e24f7c890ec78fa89833f077aac72f630e4d1e9bb7d9250243b4211c8fbc43fc4f7992212f5aa7249a3c337b3ee62a2499dce1f8e47685e7bef99327b3e2c1df3251258eab2c937b479276ec1cd264f662c7a0cad5445227fa91f3cc3905d147796f9e092b4f68f1da659ec470ce6eb45eae64c179bb72c5b71ec227d37822abd886938f2e48e109cb16b43b6d91e6e5c90d1445293eb0edf34392f493218f2f49ac314db8427de1f9c87b4a4bfb9ad3de13a3c93173276e49cd90a79368f2b31)
(k 9 16 0xcb0f39f1345ebd5fd0827315ed297f661b93c2f1e6dfab234bf10494d731a118694a119f9b733e364139a62df89a4a41ab7b2cc7c45e9ce3956b3d931c7c43917efaacc867d0de9b2cdab59c79ae178b45c39db11efc5c88672c24984761499c88a5ed39c519cd0e4bd2189f263234d572610e2e691e1f7908bf5d7ec24a49984930789ca6c39c5cd1af27a6635a4695a99830cbd7a513d93566daac7e39f5b1e6b9620e8cf156e6e0f3598397c4b74f0338acf372fdae0e3d45fc19af665ca956fb627adf0d7991ab712a720e4f9e21624eb75e64aafc050ce6af99b85a274f0847e0fa60353d2a6ef33c79f042b79919baf4a5ccf9929fab871639ebf078db9865bcf50f11ea659661f57fefbc0f16edbb3d7b99e76bf5e62f5438bcede7885a874789e87cf5fe985659add4abdcad7de19cf15fe3cd90ec72794a3e35c3e449be694bfc49955ef89a9e024fa64cd27d58c8c5451da24862f0dd3434ab5293ebf37318bc1)))))
(br 102
(br 150
(k 9 17 0x264223eb4c90856521080c2bbd647a6cb74d909268335d9152963365b0d5619cde388f6a23e0c2b9b376123c8f2b0b82e0735444126a49b249b49cc91693b921551342221e68a2aa49954ad6ab0cf13554a5be6907822086ac22ee6debd91345e498a49311a929d369fc10b42d1110aa898c647a252b061989e6c4326cfe38118900cbca94d370d1f589f0f39d65d20315848ddf9ad95a9088e9b111779496a7d096bb932e62c11048a66c619fd535042c62b18f24474d97ac620985f888b2108e4bef12e244b0cc5a226112d76a35255854a63c53b18c6ab19cda7f2cc9084c37219906a44fbf522f348b068d4575216b0848124da7ccc2a535a5d8c6109dc9a7c61108a66edc9445448bbd5a9a1118c66045745635bd73c4350863c93b723c2783bd63188e44dbc9be7d926c2135177c784233ad184fb6e4a034ccc66e49996a7c90ac437229b531)
(br 147
(k 9 16 0xc1569565e6ddd8c6db2f52e9c21aec5ca60792cd4cb5db0d56ba26986675c1a92976fbcc355d0802254ddf0149617aecd4bb609582dbb17a9a673c5ea22c243206b712d179622ccf4b0dad1345d430b52c5c12aacb7bbcb10e84d4bb61cc809a11144e332ec6cc43123294d37f200d58039e994d539f0bc71ca7db35c11edcfc5850cfc58c6538da9e999a2efd70ccbbf251653979977b1d2f2c33078aef0829a610525d59bcd565eebddc795a4b2788145eba5304c5e33c664c92f45e2964f1c9cb0157aadd35dc79b6bb05eb4095d2e44bc35d9a972bb61a9cf86ee5d6b249f0fb896b4dd56a8724bce992f9e206e7c4d1dd6e994269ef361dddb85d3da0bae5966a64aeedc5e6bb669773c586a662cce78bb56af1178af55b8beb5a2f72ae2ef323d5ab7cd0325e0ba59f30a6b7a162e1efc9896330cd76fbc4b1710cc5930d0c40f5596801ab2709c2266a60963d1a31f2e7c5e7266a4782e65efc997a25c990c9a3c5764fe2d685a5e6219849b8a06dd8c3b22f15dc9cc91e55e398299bf2b830640aad6492d56cb69aec30bef32c355a03aea6493350b44ea60d57a926bcc5e7cad275af5314330f9ae59a6a6279e195d39624b2ac1c5e6bb2ec9e4cbbd909d86ab4d325ab43be2eaecdd5ecc997837e09b045d4c82ea73e2f515dd8569666a645653c93548add64d6e789660b093ebb01d2f2c43d92ee84110cc34ab014dc79b)
(br 132
(k 9 15 0x2d550b48ac256972adcd33c5d9f26d77a0eecc4a71089921df6995655d6aed848731b4cc410fe92ad4ebb23f35841526e091ed321d3f764fa1f04c6f9eed0552610a3d32aa317f89898a56e995a62552941e35a2854d5b739a62845123ef4dc1fee1185456b0e684e2f552e5126217843124dc1be60229c4f5a53dc821532fd7b328f55284c5adcd1934230b16b453b93129d1253a6956a79d243a9f76e0cf10d53252c79968fcd2ad1e65dc8c98a9b0f301f4b9653ae943aa52c79890e9921e6c46beb4cd289621a7c1d911c17089a86a8a211486a112097a527bca70d48689476985ea1c519042c6108474c8e08465120d94e2988a7cb087551e0c8866556d4a7285579a5e91b43b250da9422703f2cacc528497aa10e59a82d23456fd4245208f142193538c92613e2e68422d6124c536b5a0ae24897de55ab42a32298f250646201a9c44274d27cbf67d5b0cbc271f781928a75d06664bb53d694e258f1b37)
(k 8 13 0xbd9b13787bb49f619b94eb7d920c8f29e6cc321d6f57bb45bcd9bdf30364b9bd91ea64932ab832dd570e61aae7cb74f8bbc4c539d253adf666e7894e65cf9373c49b41ec8a6d937d327c9f58c18b1834b27d0f560846d0e4fab4cc97378e41927328f21d4e5647893ad0123c77e99568f0c67f141b438a73e3e95b7cd3c5b21992c9db8668706fbdc875b8f5312656f265390f82b7d902b3387192674eb72df1f2c872f36382f32133b7bd9bbb2ad1e65b6c8fab4724c934f9a86a1de478fd310cc908c23d321346ee4c2117c39761698cfdb95a9fc527c538914f9665aae3d823ea85f9906ab89191ab3e079a9c9dc94ecb043276e55e0e48464f13ef2112642bdb7c455dc9068fcb5f96906bfbd9955b5))))
(br 132
(br 90
(k 8 14 0x27dec5dec753316b49f55c791e0efbb305524f98ab81131a70c534035d8ded82688ea56a023de334535210e08698aa92193453e48d9885a570a8bbd4e3611c48cae95255154a7c12b0445ea62a536b435134aca7539de00534891b5dbf2e5328f15a7bed4392ad48adcd06c53521a568aefbc8fa136454640dae8371e62822a532c1569c8bc86678a5532ac48bc9af608f7585f3b67c10aa826023de190323d5a4f88d38eec4f989ef158622680d48d8b850dd852519fcd324b419286d479889cd54bf12ed9e11f5e84c367d48fbc9b4e268a2473ef65d8649f5d9a9ae9f7bd5021ab4dde976c90b466849f1888ed441aba7ea63c3929c646bdd956290ce2e68476a0186c3127a9ad25)
(br 96
(br 95
(k 6 11 0x634218d498b6a2acc98e17336d4d70889a0c19054940f31c95d89a319f8f2ac25cd0947b6a46331286d6b41f568262f5d98ed7ad632d574472dcb)
(k 8 15 0x13e7222a7d4c56178d598eb41d265538254da982b51132d5253aa764a92d054ac45231903ca90ca6cc6bbc60aac6c1f4e62ba5eb0a41b52069895403158329935f2cd49f2ba98735bb615e7cc715d6e6846192a54e62ba120c431ad12d72af12bd5a5497c49b32533e68d5de118560c13473255a4ddc95ad9311f4a65ceb846a435550534a46dce0bf1184ad2b75cbbcf4f808624b1337f6425b0e39524cdd8aed76c534f863313253e52238f072471e61b31d6e68325eb3f3b2734fa19315d17113fa45e8f8fe9df2d4f78a118accfbae6bd5d483a9bbb32556b5127aeaba91904417bb4197683cb2b1f7864196baef549f5d952ba6bb1e59a8ae6303c44110cdf11ba43e3ac37ae5392eae3c1cde8577c4cd0ceb8bab5abad25))
(br 87
(br 78
(k 6 13 0x2b8a9d7077d7a9f6c47bf1348e2eddb18efef689a57324434eba2995c3deba12108d494213d986ae35f6e4c5c21228c5cd6088b6b5b0e24d74f68f41)
(br 150
(k 7 13 0x2f691423d724f253ead419ae9305f542be68162e5d18d06f9eed0ba4723058ee788ae238ef5d92831ecafbb40b1dce9d91ec428949926220b904a95d5717898462388e3c51350ed74471cd69282e1cff118f34633de2bb5)
(br 30
(k 8 16 0xb172b59223ef5fe25694f4c0b0dcf106c5e298bda846531ed1faead418a17f647978e097998bbd4170250ebe4875e77cc5d43dadd87cc8a2b97d4836233de0232cf7ae87478f65315d751fbd4c917af3d92f68d53ac235dead41816239e2419745d3dce9d9036231706bf9d7b424568bc3808351720926ba1145c837ccbfc1b51da67a0cbda3edc941ec8a22115cbd0626d680882bf06d5abcc390d95d7cda958f61eb5d1047285e570b91c4787bce548a73e7cc5723ed8a64118efe9c26b75df8f62e3da08aeba29c3ef515c8a1f34d1746cbf2fdf652ae49b892b5738a0ba1d8453045ecbb521eefc4517178b261cbb821755d136abe44c4d4fb5c23158f7baefc5e229cf8261bd727c8b7e2e6b8489a0d8ad5d7423d5c6c5e820ef2b46c212f0e436269095c3eed)
(br 54
(k 7 11 0xed742f56a09565d08c364a618b81e4715a0c78bcd4e1779d88236ae298d4462f3e4995c8e269288e121c8d48e2e0da0846bbae548ec451ecbca62e5da0d8f65e6a95d391efc2b179924f834bc26a6239af7649b1734d564dad68575108d142147c187)
(k 9 16 0x2d060ea6c8f43aa90ec22656954041da8315c8e266794f7e5d010d4ba4b522b4f6c24fa9d43fc44713d4cf12fc175fa997f965fea952ba2091e3f64571750487db2b6fed45d438a6aa11e8536a5316b7347b2084aba0949cae1723be1a91eca65d177ad6ecad2e8aea79a298bc094d44ff1fd22994ea57b4782ebf23d6b086a7b2e8a71e322fc8c2baef5f99f06362ef3d9d8bbdbbc2ea73a4bdacb2fd2617c38ae9f1753063d7a152a9c179f7b1ed4e5fa98462f5a2a73c5726cfa9d74170dc78ed0479659afd4e9f7b29d0f5a0d8ed74632b94e2fdd6a60d93e1b2323c7cef1f6a0ca74385e39f52262fd0e27b243a9c04875fda95af31778bb060d88e7886a83d906c174feb8370662d682e5e0205846277b1a9751e4a6ba1c2e8d8ed7986a5d0baf9b513ac778a79eb9126ba7b1ec2ebe4dea89fe23b44d2398cb9c54d81d5762a4c47895f252ad457debfc7f48a67b15d7435479777a8bf53479ec57498baf9a932ca57b478a35a04a1f7a83ccae53bda3c2ebe5844c5fa9956f68f23c479e2479ef4d84834f9124d0127d4e278206e789ae024f85c577b1323c96a4c54994e893df6a6ba1c9e3fc4d9104bb6a7bcad5c9b6bfd314f6584bf11dec9f1713576a77a8a6478ef5c8f6632fd1f9afe23b4ad52b097ad5a0d98ed4f797e9f31d4af39de29d7e47a1f7a936a75f22617a0c041b2b872575e667afd7cda95ae5)))))
(br 84
(k 9 16 0x2e6105df6b24a92b90ec296268e6b4298bc182e870bc42aa0b82f7e53a0976a4a7418bc55c3a9d845723d4df3dda13434a71930d7e59af77aabd841d1f1050122bbeda921d5ec3761690724190bc182e1cc38721d0889ac3522b85c218719ddbb22694e53a8439c1dda3215c8e2e5395a233923849363523df896ab876107376028849b8317ae5085922fddaab8e268ae4dc11348eaa0b91c47876110f4e30cd88f5a2bd08c94e411349cae47a913134a56594aad4d264548723611f78544610d08c9b61743b2c571505c5e4611d742e56dfa6e08fbc465395a2e9a568ae6b4352024ef26843563ef11d485a4b0bd095e44de89aa1d908e89a12be6f342693d4ae835a75089737aa2091c414efa9cb14eab09e6ef4bd1693447522bf0c47431e5794e022d2845cc343cd9379a0b6bd84172f49ea6b4948f1048e0dbefcb155125d9c8ba4a1c90441559da20a2472257df7a54842ad390d4baae25c4882471b1042e5e7e70b92d08724110554ab0b8b496bc55c38722e4723b5)
(k 9 16 0xa7239a8bc55a56e383bad471275a9f57a3e77e687639134cb57d6e688fb61208e9423a95c86b5a045146a1a191146a26238e43913dcbf108cad0f9c85e9a0ca295a8f9a6c87c230f9682652119aed8b95622d485ad562cc8723b530b53217868464d530e48e2f5a2388b3bc2e6b7e268b939178b66439c117a991313e8e364caac8cd61c2b9d9347b659a823a98f05c4e04ab944216685d1c9b5a4a118bb232bc5ce4212d0421327410324a1284c24827659af413af05c8c17126368e3e92f06cecbb23cb094257de5c84926a11936c2f53aa6a0364e59978ee1c35438498e26deb143f76b7e5eb4ef0c9341516a3942133517085f8c2ceeef5fa9263226d4a0cc97b432010248c23172f68e4b423498429a5e4ef43846126a1c854ed4c1acef0e494119c8b84227418f55)))))
(br 105
(br 153
(k 8 13 0x192a9528425ee4993772a6b866bfbb991f7a64413e22f4affe672128ca64844cbd94d57ae5587f7b457df356ceee3cc94c8f766c314cf63d89e98f78e64992599f8f6463d4b3a13245ebc6ecc13daaebcc32becc2357d587f76873e2998c6495ef93fa609872416359aaf1c353186a7632d8d5657770e0b4dc9f52e9aec188ac1d37264d47a8f6993e6461b90c872647add932b72b3f2ac35085777c4352196cc9334b9660a3d52a532c3c4c7cf35eee66f4ab44d7c187ea94792af6438461b2fc9d7983bbe1fb246a262e50e7e2986ce4bf3b2097e393507bb0841933208ec2090e98f8635b9a8bb395304c3a7e6d8cc8332862fc66f63d9d993b6abaf93)
(br 147
(k 9 15 0xec831f6989f7b2ae66bc418bebcc94195936834f8bd0c9b2dc1d0daf39de4c83dd899230d89a351d11f76c9419597e04ac483760e02a0c7ef591e08c36bc8f2667d0c0517a0c7f76cf123d0649a6f7c7b4784707a66b91e9bdf29cfa0f760be9d867d4cd794e830447c4d9f93ef68fd31f88f68fdd23ca78a4da3ef41d6eeadd99699afdea418a22dcd07e23626995c5713ddcef0d432660fc1a359b49a7c35990930c7e4fbda3d32833c4830447cd74f8673c43fdf431ed07a620d7ff7131f78d4f68f26d0647a0f7cac4fd587e263d98c1c9b2baf0d5068f1f13e6a0486c9ba73f5ba3d0c7b479f4cb1ae287d4fc43f1dd523c93179adedd9293ec316fb7062fc144d9f41cd9aa7b26e0cd53dcfd78a65bb067dae4da7e0c4deae4e98898347ef9624da69369f6ad78f629cda7d788db8f354fc66ef543766e5eb24cd6a8fc5ab773609f5e3c9908decc1ab0254e7cdd23d32bccdd8910c7889bbdbb0d4724dc583c7)
(k 9 18 0x4d8f63cd065be4866d9b0e7d366dace0cdc2f39f4327cb14fb24c91f2e5920ccf838993e44e49be9966bd20d0e3ccb75eac483ab3e21f78990e7c8f4feb832bdc9c715dae6ba1c7d8f64a4391eb7259de430fc999326f2c93bd0fd265ce59377b7ac5e2cb0129c939f4d92a3321d933bc9b4a95992877ac3f2180cf11ed1e3da3e778ac9579936a50fe64bd4cb27f89aaa51ed789337afd47b47e697dd3a49552af44cb96e8092a4a52ac536c52557b3c4b1628097a4bfc48f53df314cf68fcd9de53a3cacb364866261680a1ef523c5a232ccfcfe64cdf9094663d534951838a7d9f5e24dde9b87e5e24d9989b3f26ef483cb2b134b35e2bd3727c66878f762195c4133295627e1860cbb9b49db9429bcb126c2f61ab773660a95ec2530c187dbd937de0fd8b2610cd893bd4aa960c24b118d066deb93cc6b771e33526bb4fd8a95ecc5668b16892a78b1c6320e6cddf89369f27ef9a78bfbb7345425eac4dc834d97b26fc75410cda7c8f19cf15f327d378f82726b86f8a2edef7c09ebaee3ca558907a23f1c5b72c543964fa0cd71135d3e6383120c485128d01c27261f19f1ef7c9f1ec566e49b08c67bdf68db9bd5a27f61edf54edffee629898754be24fb0e5956833d886d19fc1b90cc821f16087c6f4211c90f566c3e2130cc842120ebbd87c4fe2bfbd278eac987dc41d160937ab3f325d90cb1d5105ab321fa672c111888704434cdb84d13834c262d3cd841a78d0848332f6208cfdf3f5b83e2124199930ec131bbd8f78aab21cf8866149aac419f83c9af)))
(br 150
(k 9 17 0x12d76669f1a912e94b3085aa029fad6aa5564a08c1c4b1f2b58a578e56884250504b5a5b3c417d4b5d8a19d3ec85ec52cf5c17ad378d025561995b3d4e4bfa99903bf4c1603134a26edab036cccc2532d660e9612c94cb59cef32c1db307074dcec5d9fa641d35439f2cc51031447e462287c7e161f9584a0ed559584a3e9663a1c78c3392c6a48e12c7c86070fc5de034323c1ef580d3358eed9e20188c033b09a662bacc8c966a9dcef08c963b071348e3b1f251fb9a28f6ae99a36f6a08635521f92c871e990f8aec3521d52eedf664c1a9191a561b859bb46e6654884250fd6a3ca94795a5866629091a8f2b4d0bbccc621acef0ccdc33058fa282e469593e6a870610e3c21af1c962b2c21edafc56b250c472b2b41ef58bb19ac57f9258e5eed9e22185d060ef59958427666b245e7b6666e258451b9083c5a6434b307276c0d0dc84ec95b3d90ed667de0d0c4846a668ae3c331de586e2b1ddb99204e684209055c8125b5a4a0f8bcc3c566561fa18291aa1906ad599587c213733c79b)
(br 156
(k 9 19 0x49909f914764f9a97e9f43a9c778c19f1ef23ca4a743e98e94e5fcc85e2a73e268963c8f4f87e29d793a9067321890e3db0734fc31cb3354a9b3e8fc5134364c8a52c608f8ccab4cc60a3c370ea7639f87e773627d321a8efc52653e3a47a7ea43f9b13e8f3915c74a79b23c531d4d9368f21c3df264de59377b7cc531fcf1bd662b24721db55e60589f49d4875362643a9ccdb7d90427e51b55d623ea4331de293e8f3927d1f36118eedf769893b49a258ef27c749f49d487f3604e6c31228e8627b43bc1fa597783fa90ef0ea6c4c8f4dadf6575deb05c313da2eb6cdb93e17a90cc773629944777684e2f78ef0a4f682e3bbb42dc7adf335c3bb7d95d73a43413ec9ba4d2b414b7cd3e9f10fc7607d9f8987f6a52ece98fcc9bbe652a6f65fa90e9b0fece5529b7ea43a9c3f27d321c879ee43a9dfa90ea7d3dc3bd44b14c764615658b966cfa3d0e21f4d6ea9933f23c5e9abcc439190e9b3f0e477261de59357583623084ef7680876478d5445de5ebf50e56e47cde681b395baa5360a06ab6e4fc3326cfc5e9a49a3d2c96779521caa664952e45b33066f705c4a3d4a9d98f0f63a199f8f66ef334d1f5660b895ecb3331daf19f2cd3d586832b56e664fb1c6c77366e29d7f322fe64cf5bcac182699d98cb60d29bd69d3296ab872acb720f7b87aa68fcab41ecb2e3cc72593e58ff9c830fc4c33c78716e3d487136ef638ef24bf19d9cd9596e198b664c759c793e43f2596e678e3b59cd93c4175be69565bdf94d18b82995baf10179a33cb9f0bbe7c5e25df9e2ef54b4f5ccdb79343)
(br 147
(k 8 14 0x29cdb8315b1f66c327c9a67d6cd8b3830757a2d1679f9ab99323d9f3649a6d873e8661956258f4183c55b3649a7c3f4f907b73bcc941852359fb124d361fcf9993655cf84a1cf11af26259ec3f26a9cf87e3553cd8db3f12c787e530d51ffdc9f47cf13fb9fdd758464fab7fbaf305c1c9deb19e20241dab650ccf4993be3c7c0b8fe7c1712c78f68f3257b5b366fa6304ac4d892f58b6644b6495732f60cda6ab3f14d347b039563543cb9f15a21c18b9b23f12d1fd8c78c9bf3644bbd1f7e59347e2e14cb4723f091f7ab4ad3f339bc7)
(k 9 14 0xb14a91ef603a544f0609afcb1a7079b26de6c131f9567c4cb4b2660cabc98729c6dcfd9b0c0dcfc197e2c4b4f99729a41ec83cef66cdc9f2cc9f9bbe620e6cddb24199ec99b0fcb7b14acfcf14326d0e831fba267c3dcfa6c59cf87f4ebe4ad4a839363e56a0cb71acfa1cf126cb39f538a72f39f41aeb27d4e1fca83853978cfaf326c1d0c7b418fdf329c1e73659a554e3e43d909b3e44962c99b27e0f345f9367c9b833de256b43f26876bc67dae4dc18fb26d3e55a6ccc9f95be64dec9be996e4190e7c5ee4fab5f793ead519b2ad4e3d87e86379f0d47b0b89896ad64958ae3e5e8fcde6cccb34187b139f324474d9bbf167065eb647de7f372a41a54ad8f2b67ec4d32ce6c535597b360e258f8a652aad2cc93f2b87c717cecd56891ed56ad8f3157f3247a0e549f5b93f66c327e0cdcfe61f8d53f93a72b63d4a598473119148a63fc99f2b654cb5fac433a747a9493951f0fcf629c7a0cdf4ca72dd9f2624f6e7c952559b7cc8ec55bcf102f260b8527e56c9cfe9a193e4a9330e4ac79189f7b5992b567e316672c99bdc7b5)))))))))))),
    (br 95
(br 102
(k 9 15 0x13bc6c210b084549d276f393ad73e64b8571415bdb3210944870b95e584248a0cac620a93c78420ba894216108bc56dc0d1ef028420d45a6eac3de2fcf68f7e2a94a41304452215df2e159540f47ab4f891e0aa5830919e7f9449489f10342455340ac7852834d034565ef5ea482b6e57d6d28830aa488eabb705eb674940b4c9564724adcafad250a72e9a248433ccaf4b9f1036f58aca86e6ef170785e252769f7ce84a170d510bc4a32d3d6f795acbc31f7a76ea8221f3a0bd8c184abdea54a8273a12d6a38921912426199d15350944e130b83c0e4ead6f6825ad5127425ad47034a413026933b41e2a5a57a6cbdb2666af4033e2a51357ef14253531455f88c5af27454af0d2bd36a135d50f897a64d7d482e15550360583d782b3bd24250a8c8c764d483643af0d8f084364ba4a75223f86a988b151345ed49af22c87524a3fabc3462b5c94c71591ad8d)
(br 90
(k 9 14 0x35510fccc4718b5e12b177d8f1b2215a2bbe1ef03d7aecab2891c3f33c79d1925155128d6a4355a81fd7966c5df8d910d49352288928d1523cec984a8d0769529d53176a61f78d9aea952d79916b2657ad6eedd54915788d35a92fd760ad78bb558ae3cea4c197bc2e2ef1b12631bde0ca18420e5ef284147b46d744f39d10c36ba4886654558d152799545d055253a1909177a56e4150cc68e85dcea3754214edb928364ef0da384aa26d81d2fbc623641cd82221ab06eed778262ee756a621915359706d42ab06db6ab8d0a7262e5741c0da10956f5ea215f8ab55d09634a45dd08ba62af332dd7eb301b2a59ae8946b7610ab4ec50ceb0f585e7797e77b624974a1ad1b0d55b562afe4c836ba12d694225292353a235f8a987c53a35991137bd748d12d68a83deba0ccc86a25ad478b)
(br 87
(k 8 13 0x20eec99af2bc4749a1ce80e62a684a1d9d0749a4196d282b9d5a9a8365d1f3cc8b75de079adaa1cb826171743a36628bfc50ac4f6aba4b8364b4a5229ab43a0d9692e3deba6625d742916da87a694171495a4b0d3de05128593aad0d57783455fc3f079924efd71b0b9762ef972eed4c3af831377697579921302bf8d35dcf31f1076f592f736a664b8227f531af2e361629b4c97578d8aaa82e5dcbabdae2749ef684a277e2aea94a4569a96a9d2516a38aa17cf3174377ac55090bd5b72165eb2746a4e9e77e24eab53cd7acd935bd14f4c870d158b0f79660b19da9162a4b92e3e27bd8a0f394d297b41534bda5ab760c172f68d9981b970b06c5554154b9354a64ae554a79d1d29d1e3f2d6dcb5ad2591)
(br 96
(k 8 15 0x1ba55657eed179161e6e93156abc5769522bc72f59365c2d5a8397ac0f5d387ac6c85749a1246c94a72d4f5b778a1191b35094361541a422f5d25cd4afad8d5de108bca95d035343de5a0644a1d16eef0940e3610c5cb83a251692e360d0ae2e34168977795e8f0b5fc345db1756161ef0c9567faf23c2d7fb523ca57fa9056aa5dcac89564cc3943373a16b7b7ac9a04cd49a05aed745afbe5ccca94a87aed47bc6608465aead350432648a76bc7449cb93afbc943de54a76b4b51c2d0c83224cbe884a7fc30bbdfd221aa3674349d489fc250ccb8d8a17f4b9572223cecc892bd6568d77786b32128b46ed44cd0a2421128d63c2555d6c58a95248897341512de9221ed12d4e287bcb4a12d52eab2516d29169702f9656108272ea98f0947fa9ad8d29)
(br 84
(k 9 17 0x4afb47da19024fbc0ea13de259d1367798a074f78d44b3aa50d13abc42506df943575e5084ab5cb32c4a128121b5e12a7534c5a1bdb1a1ef0695b3a02bef03684b3af330fd44afb44d9de03ce8421a1681a0f5e1631644beaa5a9265741906c6894a435289b6ab0e6cccc6deef0b07880e4b8dce97e975ac49be97176dbddc18ddf2e58d78736b1e6593abb8306d76664b85c3aa8357f14d5f2e0d93407bdb062689b3bc26cbd79491aa1579129d01ebe5c2d13c7a0c2d2464afebc2555fef5c99626af15da2b43cadbfc7134b9df569397f2e05f7598e3663dd8bc0f17bf1d7684a4e1caf65ef6c18a1272d55a2ed2f1cba70441e3f346d387bcaabb44d27c72649a7df2e5681f970ea207885f7589afe0994c5ef1e6b94ab2709c42bb50f4e2f0b2a44a668156aba0d97281abb52e178d298b)
(k 9 16 0x6df78362a50a4c2afe058bc21158b0842e198bdfc0b1789ebc1097c59ef1343b2ec3342ab7f0165f161a4d836ba3fa6e651e0da1cd44d9995216152102b161b2720c1b5d0769a9760db72d483355ccc97898c71513266421d0b82a35177908d99a1085d3526157f084360a93c5866139ef0cea44c06e5c1b9b3306e0c27510cc3a2b773bc3f2ef02a361f6e482b22bb1d3b25c971b3778585484156ef26d8f1a4e076835741506cc978392e0dae836ab4d02cff2a0596a8e158d25c8b4b8b86c4706c0f527f5d1176a06d28367b40d158d2929c9a5efbf2fcbadbf864e9541da2ad34f791a1bdf234662f1c8b2560eecdde1b13577175e2be3415a1074070b0ad5bf9389d1d0d88d157f1778a6ec498a41cdda3605bfd79d8174d0d8475e60dc5abe5c0552d488b475ed2f78584e1b159d05c361ef277f2d09c04d1e2d76af177cb8d8134713a4f0657c681a4baee7456f78360c8abf9aa48764abed079a0daab79d0d55aa51f787f7b6350632e34a44eb4d3ef0b2ac9dad158b06c760d898838d2365e44df26d060e6ef0dcbce8260b1ef04e5e2c1b2385a1629a9af20c762594dd893377af69f85c071b970fc4f161d80e924dac4fc6ab7af0547f76aa2bd2c4b1b13816273b01f7b4bf0b0a836529755a482a0b938bedc4b2d6bcd40daef2bc2d56469491ab515ad7f25))))))
(br 99
(br 128
(br 150
(k 8 13 0x4ce50b44fbbc9de0aeeb0541d76525ef0d17bc1307291b97bc364c2d074dc2d0d0241a9a0b7778dc1b7be74c30588e278b3778d6d43f0d0557bca4941d5695a0fef89df2a2527ac7442b05e1eef12bbbed46e2792d3bc1f0b0d3917c534bf394996a29b132c6eb971bcf59ca45954525ef2d6c4f98161f9ebf9c070ac72931f0951c6fbe56aec4db1c90a1be2fc44715ea9875a1b8b77c1fcb9d1b)
(k 9 17 0x6add84a8dab176c45e61295cc117cf1822e0da3ef976d532c975e940daef7ccb37d9636bbc75fd687256928df2b49957166f9b9438e6fb26ed56d45e232c662c5e6b54f32c56196562e3f16a9395d798fc5960e12b54bc53eecb50c9166e2686b7bc8b254f179cf1094624d09cae3d4d5930dd7893d72eeefcb52d53c351283657770e0da1cdde530730c0de58b83eb30701d1cb45e259a6a4c1d26ec9c8179315d341fcb2d764d4250b9f9665dc981dbb5e259ec8fcdf7c07174def0546ca123939864d0398636bde5a0a82a9a5f8e836aa720ea34dc65def0f99c86cbf58a69ae3ce85f39e55a2d3c9505d6e56291f9566fbe33eacd7b159cf106e3949b2c5d3fdf1346f6e34654bbae5a87fbe4fcfbb174aa1587c4a4b1394dc79116b121287c138a58ad40f94e2ae855cd03f6209c54d08c3a3f13472565d96a1fb12d1bca97ec5136c4fea7e22f59e60d8dd3213764e95d92ece7425412fbd7e9a26b6474b15f968622b334a49694b32d53b7bc128246d5c4ed096bb2129897ec54dc33647cf54528d85b6a0676676c4d65c4bb7c0109a50c4141f048167a54a0f82e2a34311c8b539890fc4604a6e283917a155046120fab82e06a4c7c46720b9f782f7e9bbde4ef6383f0e5db2efc3e619b11b3508412528583e0a6396b86724481fcd4d4e91b277bc50aaa94a50f8295b6a0e5f94293171f8d88d96986df3351a9a02937144ebef5fa6cd41b5aa34a4b715a2c2dbbad25a9))
(br 138
(br 156
(k 8 14 0x12bfc44ddd508dd9508e8413bf29c0595fef7b4130b94ebf1d3449674958708ca1bd64a875421250a5e480e250bd98765981614231097e12aa4aae872310c695340dcf12240a1e9306c477e5a1189a1e6a024a84b3d4b54c94ef68fc44b3a6ad980a0f22c8c7d2a11b0b22ebda5d279bbc97f2cf3214baa51f6cadeb264bc412caea8259550e189b9d570913b2a45a76fc3b6acd9fbeccd454d95e992cd2cef41b61d7ca92abdd1014311d2940a6b8a5ed1a8962a8b84c2d0fbcea72fda3b7425aa553b12a22bc862192a84179b2bc4b7f0a1693c4a87a53144a5e895aac59ea872f5e4acd7452df84b36b33529)
(br 170
(k 8 16 0x1f8860f59e69e2164a87c86e879e69e20acf51b07f2abf3b1354221e29531231574c525a78b2c58a89094d11bcaa240c951707cea4c55fd0af53151254af52545cbf44a9c0f7c87e34e3fd094f2a3ccbd60b1d92a967e2c57d94f7b4c79ea62b1cf994e3262937263f6cdb5898a26956c6245d36f169c5562d0c994e62a54e48b6d9b83650a59a9bac5448ab422184a966a622f56f85e3631e533bc3134254337cb55da717624af218b95be77e56ac3fcf712bfd51a3500cef6c6f9dcf1096ac434f14bb3)
(br 163
(k 8 12 0x219373a5d06d345de4395135560e9669b1e0f529d092616a695c4b7e06e766c1b59b6d36ab951f314af58c29346cd3b465450ae986b34dc2932aa0dca8f9a2dd28534c1955f37acdb4e9749a4e90ac55926cd8afc52c8369b7e16936843b1b38762a130d374e6fd5ca8480b02e29429b59c29433a5394e552c252d4aab259ee9665faaa6859fde2c8c9b7238a179d38a766b5958d)
(k 9 18 0x1b350ad34351491a9b4e5f9a2db7ee1ea0aa9d08251b6dca835c38f37586c4a070d43da4b6261878a683625a79b2c49bc5096f4170eaa97a26d0c28b3be25e8f53faad745ed1f0746e8655026be547ea6287734ab1a59a9c8d2907cd76847e3fe69e25ed256aca8f321054165f9d98f3c45fd7c58150594e379e6565f18b279cf12254e0acf52f679a789de18253b931fbdf397e3d4cd5ee0a566c9d04b349d66929136295ab2cd7e0a8870c1e20fe19597e12e18583c45795e1cf130cbdb7c4be3ba4b13db1629c7a94253debf7336566cd9257348fd16386b8756fecdf0f11bf3d70c1f2b186773c412e18595ebf8b094533662af47e39b57fcc5ead4bdbfdf295623f1bd2d704de6c3bfd910f8653dfee8fc57e5f8ba1f444a9ff0d669b10d2b579b3e42181c4b660aaff0c2b9e28b31d7e160fa9e6c79ac90a3f1891745b4202a140599b7e521f8a415749b1f8c6a950a3b8a0ee88bc4bf53edaae54130785d1a2377583c2e522be9c93bf5de53809a92a11e35bd68d3ed84a6cca92bbad11779a86b4386538a6cc5ead536d86b32b07a8b8fcbddfbf9f263afc351de1966d163afc855aa2d3386feca7076a670e7cac83f94ae8ba8506d6b2a4a628b5d59d2fdab1a0a6ce145d3f159ca8e96ad527544525fc69aff31be5aedd3986a7a1365a2db95275620dd3cd8a1c36da4efc9353d98f34b36d5637f158ed1a70741d26c39741d258b83d78a25e892d98b11d29d366c688f137eccaf5398b6a1ca9c6c6fb6ab9591))))
(br 130
(k 8 12 0x2555a59aa49542d6af1166d921578dd86b5bba56966d92c71e144d2b71d871629c04b71f22c5674619a956a6845522caa3e2cdfd169d152549dad0947544a91fc86bb286c614a724bb56a2c668a8359e256268e62c4e8ae3d09961b06f0c9d54cf10d77d8e1a964cb0dd6c58f95a5d2ee951666b1c7eb770a42a96a4a6fc211a9124ea2c74573551112232d3779293a8b1d04626ad351f04b5a5dcaa24914e8e8266a2a428b4b15d9a94da85e63606e6cb54ea1ef936db2d678a78ddadfa7134be25a35cb27435a1c303c6b592d7bf8b47)
(br 140
(k 9 15 0x2386cc9930c9ba29d5839422f78a82aab07df3701347df432fc591a9f10d52c37c9074a17e35b8e0f304c96bcc8930c1496addf35496c956e3a78bde3f152799437e13af151bb24d6eb311bbe865b88e8ddf372dcb7df4f036a229bb1928d1b23534bb57c72dc5e657371420a9e2be386aa106c4a53777f0a5e95ab1dd0fc71cbb0fe7d085dbb5118b4e109673c7e38f1a2390ca725c9284b2c925853777f1645b1c4ddd0a52aa226944b15394e499e23ef94eb3c78d01c9ec7ab912144a428d774915693cc255e376a26f934a21298a9a539261aec538f0d5878f420877cc9c7ab22ca71364aec977f520dccfa72477c1b8b8d34684574ef6087a93bc9f24dde549b89b42458428e4a8ac6944cd236c41525295e26ef13724a216a2c25298d0b6842cdde8b2b544291ba2e347e2296dac49f926693e847c1f0dd4e1f9f1130a43eb20d95f240994dd92efc1aefa64524e852863937abaf)
(br 134
(k 9 15 0x2a52259d68c75794c2a5458c582a854ac8ee94a95256b49542a44254aa16b57894a4ac89175bbaa2569752a350f8a442f34363a2f3c6a2a4a9755aa20b6f695fbe19599485892e595e95c35990a1dd7c98fda96257edb0cb161ff72bd164f32bc2cc70b8fce59ea63b3d266398f5ea9db2170cf99629310b8eafdb3fbe596b877b4591a99b0a9519a129d6661b1eb463d6c283f6a2cd2c252a9098faeada913c3a7f759b7d789961b4718b5a1d1f04b7b47f5d62aef85d7c68275be680e0aa949f7cb1d95a8ba129589a3e14a784d9e28722488a6279e202a477ea40b37d7784629472b44a4e1fa92ebc58151e22a8d744550b24476beac7f2bc54b5149295a3a4285256d89281c7f286c46c86ba28614b522d6a4b5a5a30e1654c50b61453c898b5e8ea1074a7569a6cb350ab5136a4db2d7f7b34252daf8dc9)
(br 136
(k 9 14 0x22cbb5bce95a35a910c23372bcec172bd54326a1f8438ba710ed4a61d8d436f689d372193c063457234a72b8f95de5ba9e7994e890e7146fddd991b42bc4b513b77bcc8b42b24f9976b5cd1f89be6ac5afbf09ead44232baf79662f1448ab7f9e2ea54f880a2d35b52b45e21bdfd786f671a26827bfcd11b7f16b519b763e73b4221b5c231a9b81c0727ab1517898b4e1babeccad3163544db6689b4e3fabecf24cd1799769d6e27d7da9761775d6f53421b8ba8d7f04b1b22a957d59960d9f3137f78bbae237f78adc15deb95b9afe46b35764faf0f8b34250dd7c2df9496a4f14f274dc5d6d9fc72c3e65964df8bd4c9cbd78b278a2c1e3b60dd3836ab955985eb177f5e8e64aac44ded55956b52f6c8d9ef86a3fb7ecd57ae5a83bdfad02fbf6621a2e873c44a78cef2846c853b2849f9635f7eaedc8504c3565c2ef8366682ab496fe32eb4cbfdede656ebc5df88d3346b6a3ddae1db5e557e01e778ec074bb3af1f)
(br 132
(k 9 14 0x211f892a685df8a3a4f335136ac255114b625d235565eda929485a01495347e9df094768f7864743ef13029aa382e595d8a75da7cc4ebf12e82e5d5ea429f37de3f16590acb0f154bbaa7f127cf10254744bb648438eab53006422689964570de4862392eeb85d082a5535d7462ae9be7e24b56128b5441310a394a6b92dac488d4d0b46c8d251869a5592ff72bc0b55d38f7178b5ca79f25ad49aa2527315421f78d316affb982c5509456a6bd58f71454261c6ad4a7abdf2ba2898ac38d6e987424ee489a0aae896adf88a25ac6aaca94708e3c45e2c9a75dd79428d079b2d1d57ae2acf786ac32b42aef1c5131e3592abdfdb29c48a3b243fabdf178b2556528d5f594ad12761e3d8d6852552b4b451314a45a62a751a55284b5f6bf91a89284b24b5dcedef14ed7032757616eed2f781af52c53a2e0a8a4ac23ced0f557ef94e172751f2c6ca15885aa129d64c3053e21f10aa149dac3350bc7f781716b5762f79fa948a66a31d74d11c965aeb93ab5bb02a9a0a91cd4475896d69c97658a76b48d23d398a64d88522e5696d48b22dab25bf)
(k 8 15 0x12a4aee895a75e22f102f0cad62ac72c2f1a706e5e3875b5e4f330ca6ad1fb38d36d962326af4bbc2d0b32ebc1f4f3b303e31b4e62d9948b39551c9254994add94e1db0d975a1aa5c68364f92c9592c63aa75d924bdb14ecc2b0be58f8fc57627ad6aa54edb59b2e34d75dc4896ad296ee64a6fc6a885af6e2f89f368d79ae5e93724977e4f1335635e1f1178cf12b734a7afbfcb09e3933ccbbc14cef1f0dc537f6606c1e5a5ed13ef3965b62a5289b0a4f535294b4a6ee842310965762442c218d134a69c1bce829599912e36fc251687c522520de746a2a158060e3e6098abc4c51adeb2e36b414c8a36cc4d0146afc4bf66d695aafcba1ab))))))))
(br 105
(br 128
(k 9 17 0x2689a1fa977c4d2ecff47779bb489012e5133c439c7992dd4a93531727226b7aeed14c0439252dd778e362ec6b7a49aed677bc5a598e9b97e0ce5c59cbeed9e20feec3e022f12ba841b2bde87f4a261a929aad32f70d665d957837e2ad789ab2619aacfc9e635bddf3714c665e9c9826e55934abcb5e9ae3ce856629081abea6094df583e2bfde5b82866211b3901c4a2b3f274b71b3137c9e27e39793aab5994b2e37eeedcb355eb9778e6f2218a359dbd14c7e65e78d4371a8fe6c130d71daf437625cfcbe60ee6af664db5dd0dc9aa8f05f7c3fcf3575e948f1bd5c592ebf0f93253178dfa5c3fd713e3cdf47a1c0e69abeed264872b1f89a677ae7886a2f0ac6a8fdea5b90ed7bb1f61a8fd1e5febcf1131966a0b9f8fbe3c935ddb928425bbeae4391fe2c8982b301c7fbe29df8a6ddd7226dcdc629089a5a2f06d327206c7c0d0246ccca26a5081cdf1ea4311097612a79992edf31f54cf49c791e108f98e576e5f150af6649d5ee09c93a4eaec8c54c395d6e0dcbc99aa1924d324259bd14c192fa103c4a45ab97636626a1ab7f166a97f162b8992e0f761c959f821df0437bc35108ecc87e35d5254a9dd078de8b6dc1b6de09bda8a23312f8217936dcac95094e49da225b9884a39093f0729a938f0fc1f4d02f3c9db2619826ec849d49ad58649aee5c0fe6f55826e0f8df5c1e29b094bedc9dc735af)
(br 133
(k 8 14 0x5e6a4a82b12128b5f79162b8975d2372268548b4296e48086e4ddc87e2d3e2051f79f6aa4bc2500425a935d70fc2b2237daa7e5d2855e2a5ed2d26e4888112d10c9a3315137fc4957d67e919bef05c04d56445996d55904cb3ae6a218acd73526c0ad519804fc944589964b47d150924d169b2a56a7c43ec583f8b1e6559f12f1f681c2b4325cecb135590462f2b9a8fc664b9deb94ebf32e4ca79b0bc56864f1de48c89a970dc5f261bcd9be930c84a06164d50ca7305f7927366e32d57be65e4864fc174d97aef2c4431a9665d221ada8089e4d2543d67db13f0b03f9ba706ec4a126bf998fa4d1521)
(br 148
(k 8 15 0x535486a1f9965932b53f8a7162f5332e4cc59275e4cbf9336a0a3ea649e28bdd0092b6a54d085484f896a332bc35b58f31c9dbf2d4cc973fe6cc8cd7f5ae08bf7e647af1198b52521b71fd8f96b20963ca518a68fad111024748f591f57b725ecac893aaf03c43265893242fe60adc955d3349b32108cd4e5c7e2df4cc5e497cc37152897e519305442fe2e5743f10cc91382b797bb09e0850ed4432cd7c7825a72f489b58f0754acd990746aba44934cd9353972f5be1a90e3cbf5acc82a355d8bd7)
(br 153
(k 9 15 0xbb230b972128286a3a6236f5d92320bac92a5d0e9085d3b2e4d535930943a213f0b2722d2e4d48c89336e4c4045e26b98abc31c31647f1602ed859aebb2f790805d54c93a6a028c872b931224b4395ef21010c4722d2547e4217425cacc891aed97ec959dd89e65b4e8439bd1f4c61c172cc641d4c85cc4a15990bf97a3b61acc2ca1e5c799996a106c3b268b2857262cc9165e3f9f1130d43599052e533225c8acbf0f199bb0753392a24496443ce8425da1528432e44deb0e513f96798bb4cd0874bb6bc4ff50434250c59430e4ef2e976c953284864c2ed0c7e78bd6ed0965127c4540510964bf44edacc99278b2d665e134886a95218706c76108640fb650b372dfc893f8fec5d310cff8662d9c7932136496e3b2646cbcb9911526a050d53bc0afbca62f21931f)
(br 143
(k 9 14 0x186be7bb4532fc8c763f9e21188499317f084dc2f0b87c4142d4bac9920f098260a6254a5c9dafe422265c4ecf1dda4ba9f1c9b1332442fe32664c8d4350c4f88993a7f0de6d261ac59797cc7dea9850d664d104cbedc7fcbbb0ff0a08b14f89337242e7e4a893c41b7f1b833923f86f36932f0d49357988980e8502236991bcb93c58e37a926ebc840cbfa3c1910cd8283de7de6a4a828345a3f909bbc65647c21084b20665c9bafbe7bb4c30b4432e9b2c63c874b92e85b144a77768877ae7886645abc84cb2f25c148b59c710d5e21c3842438b22e6c4c3b68842335323e2c2102ed85a3b17e5bf8591613214dc172ed4c42fe2dce5124ee48feb3f949d3f872212cfe5fea64966f583f57899163fc7215fc850c574fe6f9e0462c9737616dd4a45df8996dbf9332e146662eec99af3e24286e590dc865c319d26ebc7c541f0af77368f2fc992edd99b9244934144d5ef212ed665c10d885f8622736fccd6494fae59b927aa14a75f9799b93771645872fdf7667a2f2485599d01)
(br 103
(k 8 14 0xbd7f0d6bcbd5cc5893af459f124c994a91e99af549f1050d5165ed49269b5e20aa1552af06d96fe872664c354cc5df8a9353161774bc3923e546e98896e4090cee47644c524ee55244aa4bd549aea9123f9a87c5789732e68ae6fe646ed486b8b0a2f107f359d6bd497429749d991e649ef8fe2e2bc12647d3129d0ec7351d8cf2c4cca846cb893edbdd97207e5cec6233255136e2cc44b759cac294e3ed9745958321d99c9)
(br 88
(k 8 13 0x3e2a714f3d5649ebae5e986b22bc6d4e4262b1e466ca73152a4253c8821224fc3ce9f5f6c14e78908252b5914f5eccbdaa712b7b53aa6129d87df7b4a79d230744a5ed1a8d86e35179b1ab7235b3bb2555e2e94c434e10d9842d71af3c5b73bc9553859ae18c89d853bda9d59ddcb952972a439db4f30b2bcb27654e5c79664ea9c6cc7538596776cb87d32743e259c72746f762c856bcbd2cb5c33666788dc9bc712ddcb8afd71781217bb7f04c5e04e6457770f7e4aafc952c6cc7c6ac49872a14eeefc242f39e242e187653bbb9172a6990342e53092e45cf2a4253acc65fc2b10aa41b1db2c7ca73e226a14261c7da4aa26f6853152f483ab9c8457a6a24c4338a0a9221221dde066e6cc9d599bc9)
(k 9 17 0x2e3935cc41efdf2eb2108d64bd6bb04b4e5ed8eb86eb25d94a95d70dd67f89e90849a62ae52a89d709564bd2c57aa5d75dbf71358a2cc7a241b95fe2fac393f894c55d8293c4fe478fc975c250ec8966f680910b76df335dfc392ecc4763f9e253c886a6dac474df7425314c43253862253b0448b4d8e9b8484a27988bb1d370445d4c94c74eee7241b11894b94abed27536bbc52bed2e5766f8669d77eb89a252e47644429a9729a5cca812991d2135414932dc8d64952249a590b65424b14a916534ce6823ab7392025c8ec129da6f243102476446ef7de277dc83729cefb34d9a8fbe5437112127891f36b206cd49de62449b828f872024ec3f1daefc92f6836222529cc43f188ec887e6ed4d06e54dda221d2137d86990fe2d648f29cfc9b31050b3154aaf1649d4cddc48b21d94c423fbb5286f5f360867998a591fb315176fe1c932473c43f11928621d04724dc12932fb43143aefbb1f684a049baefc926414235901015ae590b18792d73fa8f8dd9645465cea94cb990bc770e578dbd764aef2ccb82a629678f0a970e6a42faf9b279b24af050d44cdf2f931fbf))))))))
(br 107
(k 9 15 0x2e4aa58bfcb17bc3534bc2d05434e43de1b0c9a8950d32c546a7607d2c5155979567214a5cd4151a9d9364597976008a421c39707efcb747a4c1f7fb53b2b49b14df9172eb53507c879de5d8a56b2e670a4a04b873a03c34bc072fe742595064b5bdb1a65aac7c25294b0149515274360d2d05494e4254e864d42d1a894ec11abd434e174b94e292b44a5a12b04bd34b10bc534e08cb95cfc58a6894e49d00834322b929ac5942212589a6a06894ec1e2bf0444b29b30663b5bbf0e5c61a6c786a4b8b852b2ac55e6868a7ab251f464b12e95e4b6a25734a72529c647de1d054649525b57f19a954704a95cd15aec335662a942b1a0a9742b25b59126c52e685e345e68d18737926612a64172945a39161521cd4324394916870da11f692aad2526542fe12c984b176b0a0650a4a05d584b6a0cd08321d1ac683642c399ce866148669d114d12652010a64485b53778a516322a5ed277deb4e96a293de346d4040aeef149374e2ec58c9a90a19806d485912d67429191d29d6a3ef176bc2a4d8f186bbb500ca6149b6882b86b523ca6dc965d0c254984ab12647f0646cdc889d1d03b3a7bc5d274d404ab10c0eba32219f78120e5d88edc965c1b6b96b7cc257e20651c7faa990fc1b5d10cd45b8228b1c25af6b85a25bfad8b032ba251a8ba8d29116a2bbc3b45aac7dfc508aecc2bc35d97eb304a77860e97e4b772e2fc97b73b14573761b930f78a419008a41409148681f1b350cd7e3a08a5c514b8088e33c90cca4966cc75da847e225b9569763fbf8b8537)
(br 103
(br 90
(k 8 15 0x15a2deee74dbaf0d55f0654ab66cdb2ea344a0f5a34342a25830566e440123e0a60ae8d7141964ab674ad4aab822191492822291a895c9276df95abc67aaf41b3bbb136b3df245926f9d86c57dbaf044cfb32f78b6feee4e145d428523506cf889a44189ac197a25274b724951a92a859ea4a8b46b3a2ee482225b3bb9706d0a049daac29538b5dba10d53bc364aaff6cf88982595912cd862ed59790a914e8c3151f6968965724619a942a58509654891a92b66bb76fe1aa14350bcac53569ab0bbaefcad469761b352761677912355d14c1a8d274d46ed1b5d284530a125da14bb08e9c35bfad258b)
(br 129
(k 8 14 0x1796666277829d8262f350d45a50bf86ac956ce82a4c8981c093d222e84f7804bd3c66dd82b2a0d4bcc7bbbf0cecc9d56b6cad25d986a4dc32feee1c16dd85a199509a277e2692ece5c3fa58535b1e5d8bd5b165664b74bea7e37e4f161d9922132cd2efe4dc997e9bbb2905fbb42626bf95c1b45ce87f13cf2dccd5987c6fe5c578b05cb7139bbba10647f2902499914d1fd1e0b8a0485e79cfa406a6d282e09053501b7c4bbc35a89a578bad310d5a26283433111a86653361a89a5e62e489ac5bbbf0356a1991c5e525a9ad99bbc32099511c1afeb7e5186bc5a6bf7e35226e485e2b290d50e8b09ad25)
(k 9 14 0x15b0e8f24f4c5cb1534c5a5970ac7d15db95b9e12cbdd93a3eaed781a4d004943ef12a69689a5e3e8545a25390d9bf08ea56a023de43aa4344a6a2b4d4facd0ac15ad2f69adf80a56a74d4244d16982b5358706a364edef5d2b53a4e564c79298c586abb1798aa5a90f692a5a1518a967be743de52a54d9199ef5eb1d0ac88262d29c0e9626c88685a1d0a8c89a16ce8264b12cbc2f25ce9ef0a4732209a443417ca8c8f80a8f23d3ad674a5f80bba298be2829c50a6e574a7065aaba62d29673a3a02a84b45abf78fc5874a051e65ebf513b7e09dd2778b9a9886a18c791e115d1741d3502e3f73856351e62e8126a7ac5d2a63cb4499c836622e4afe1ef1ed1f40e32110f798a6247a749daf7dbde245f414010280a7bc1b089580a118f274622e5a04c0b84a64fbe74f796a020485f7bcc4d4350d4ad4ebf30e422bc43514eaced1bb4fe6219274f382b9d3fcedc32741995bde0f150a45e579595a4aa4ef449a6ef5d78c48b14919a8963541a4419d4a46b63c230d8540e2e4a1291f4a8d0c4ad258b04b4afe3e8fa2d35096b674111c89dad25af0d4f)))
(br 101
(br 96
(k 9 17 0x4586e440b3e9222ef971b1f7c592833c90ac4b7212d492ea18b2866614bda0ad0817561a43a944f3155291aa5bd722246f7816079e26ef930b3c991176be760bef13be789fc267a4098b8fac8f3bcbde9e27f48c382e66fb4a1099ef8517ae84151f4a4617247f48d586801af17d60a9995e91326a6343f5852b56f23624a523fa2c1a12cb9224ba3d170a9d10a521abb4d30b51c2515cbbef21cddf2e48c585866254e8347448cca2c25529490a360d9b113355aa50a48f250ac884a60c69aec705d5c59820d87a4d522e83e918f5b92cb9224bc495a97a90942b933a024b81ad680d48ab7f458695a5eb8b0cdfc5d09cb929621efa1284cc1b14cb95a978d850f79bbd4e4a53808661b3a124791699472151e06e14a48f9201647dda133fc28d4cd5ce2a96840b5bd5812a723d4e4f3b71b02d221aec84e64258b9731)
(br 87
(k 9 15 0x14780f350299e8fc59e21f4d58b7cc05d920d1e4a47a64a50107bf34b9c59e202a97641b25972655a41b27645d259d1278a4798b7ae7898aa5d90d51e4b5e4eb04ad2ecf127764a9305b37a5cd6a74d40b9f309cd414dea25ec44c9723ecd283e832a50e0feedbe64789c0b5c83cf06f5837bb67888e1fd91af064eb351c2bbf0ad832e278a4eb2c9cabdb1e66d692c58175325cab5fcc99654d0aae2c7cbd5c84ab9ad1327ccc1fde50b06e7143d2252fcf88a752c1a5291925659cef3276cad26716ec5dab330b44a1ef12e281a0a08d285bf92e669495a4c8a678932fa3e87852538e93e27bc66a1c9f064c85d6f2e3760c17973df8a22d8b1ead06cd3a7b725133ba6680821533366724144ca5df782e0d2905c1a0255a5f76964459a6c992b64c56bf58f4d94e49366bc58c99b3310f4a2bee64d169b29bf294c53f51b18baea65dade64a58b3270cb15bc79723e2528b6ec13d7265af926482df993360f8a5865bccd9cb81310c592f328e0583ebe60591e78eed30d1e4f15fcb8bbe6ca95f8473c62c04bda2f2de6d1e14e789777e0f971314d2e2fee54a52997fa185)
(k 9 15 0x14b153a10c884b29199324ed61968d6f58a665949e985275227bcab22c21ab2f1a8681f4d532123ef119d04266629c87215fd21382e525591c44f7c881348998af330cdfa777a2ca19921136661210836264d8387de267a42f099ef29850e45e20df41f1f1ad350b472669f32b42e7d350552893355286a2f8b2554b2f8223842b93317c881d6422c542424da2eb40a5a09884d49b6d99979cbe1404a155a74831439a4245e19793aa9006acd4ab17a6a4d8171483a5a923d375e09846749b43c29986a7852330cf24a5014ceac335298b23526ef1f6a4446741502c4b29bf0cc43560ed5faa53b421a0f9075e1cbf486a0501a90f78a99701c10848f43d4abc34119d4f04f0663d590652aac0704292ac0b2246a4497a50290e973501a902a7bca1110f88554a35019d3f9aa45db0617a9eac7d61a92d0f3b57bd877e1b162cc6efb39730e3d0e66648f82c25d09928d8f0143b40f19eef0dcb85b160247a340105cb90866b75f85e338700f4b10d99677f2e1a8ce3c975fc594c29591a2923575867a647a6c7c9b1a868218f0d64c339baf0ce449b08ce83629970851e058062d0100ca42d4b9095c587de5a46816660b979491a0b0f5d590842549a84bf86bc5c693bccc8b0dcb8fbd160f86888368b33c2ddde1b8d23d365686998369de5cc5cb9087e2d0841a66121f8ac660786d1c58adee433b34dcb92e3ef56c791b37921f81efb4262fbf298525)))
(br 96
(k 8 14 0x1163f8fbf6423cbdc9ef0d42a23972bd977de4a2380b1b1bca836171bd0897b91d8506e4a0abe82b5a1d1b2fb5fa65644a14a869529145982a922674b4b53ef4c8fb526a448faad7de4a2392b2e1eb12c88e8082a19a2e14ab0d02b22265f683614746a22e141a9d2d29c1efa78d054b962d391e898b971f5a26ac94440b178162f7de2a5f40b449f5f791aab112522447b92ad2f2a7d2d1768a9b5255732efbc4b9b179a90a3f1787f223a3257a9c12aefb922c93d32465c95c94710a5b421d894a9352455a3b1a1a894a77f1435b1756123e97a0883617724d8442a0d85e2cb8bb4549a9536a026c99f0a5edb51ef0b1f45684011f43a2a50ab42eac9729cbbc4497173331)
(k 9 15 0xbb5de361ef06889995e548697962190141a853315e1a192f292f78329d11054bcd4028cc6c192f0641a222151c1cb44494802072d198026a109780c8d9a97ec35592e072d4b7f1f076abc1b09948025a459f7a5d3a0edaf3526cbc0da463c7df3697330cc2a5483e292f16a5bf89b2ed62fc4a43f089364d9f948323b8a238fc9727936bb3f29b985252844bc285212cba799802253525c038f93b4a5fc231283f5ea18b256152c760445a0469d2e4b167e56276144f3c52453372ad7f2fd7bc5888c59a8833f13520d7efa17894cd0c889fbc326a7dc525d5625df78d6d592128bc87bb29b900f766ed2fa10664ed08d8120fbef2502c525e14a841eb53c4cdcab57e57a2e0c8f29d7f16266fc3f6b1b57f26614a47f45d591e4ec5a16843f9a8fe855dac6e49b0584a223f8ee282285a1974b23d425dad54cb529c89d86a1513a1e0ed17251f792f73221285f430a7e620a8a43527794a864c8d108a62caf55a866c10def0646c5de4b2e0482afb4198926cbc191276a42499492e45bfa74c6f794e18cb83a990a2453b7bc0f2e7642a44254284323364e8a7211b06d3bc9444ef36eb079709401108dc5a3814d6c5a6c3e61f1c55ccb8d7978900aa197073f37)))))))),
    (br 149
(br 128
(k 9 18 0x1f888c050ca4714af48ea80aaf950f38bf669edc52fed4bf668cd63aa2dabc05ed4c1dd39288863c2d9cd980a109e70c6f8b551caf06884518f6ed1591ca8726097f5f8a1fad7aa754af05ce4436b1a3a0257e0a3f12481a121f34890ca852053e214952421f37ef3d2199ef124120b8a9a0777799766472dd7b48c231896abda11a7ac5f7c78a9bda3de3909c3de311cde70f8c6af682979d96323ef1d172f695ecb1d08c6e0a0e8ca48bf5b91f260f34d27782c8c8d5bd7938b6af3908cbc0cadd6c0fdda3ef4a8998996b75795f8e661a64864af1d64fb1c5bb79927c5eebbb757aef31cb5b7336bc6cb909e448d5bd796f779e6396f7756428a4e85382af0922e1c83d3cbda29090505c9a47948bd26bf14789a467bc172a43e73e0f46bf105f7789f1e4691829f12dcfd6890c8b87d3121a54abc85144fa583e23450531e0b91a793fb603adc4b172a53f34af11df95e2333b52d0fc6bc477ea67b4e445aabce421471782e6e0a698c8093eb108cebc4fbb066d65454e68bda47222d6f6874dda7df1e0086886e41d458ca28c9cd0a35f7ac21051f5c8a685de92192696abb11c4856249c82414b4941b10daad39f5b86f7e5d9aab743cf18f9eb706d6e7ccd33573c4fbf5bc9919ba5dcc924dd12d4866c7294d0958229e99a6bb8f34d779e1395cb545bf16225bbb73127cbcd6e3076c9d55d8e38d37f2bb31d36ff2c2bdf916c12aca43e2a38ecfbd13e052b0856e865a8dcbdafc52abf3f3928d976cb33af35)
(br 140
(br 163
(k 7 12 0xfc47e210c7948dd1788c5f89496434db47a68337e2168cf6c744717885c12fc42923ed842474f0245b1496934f9829a61d26e290a0f6c2e685b16468669e468cf6ebc4da92515eb6472bd8e665ed0b8940d337e22bd88664d064153c5123b1cab1d0c414474ddb45)
(k 9 16 0x162250428a5f7228e896fc84a952a466b1015f8a57fd825cf52df90102e5a2529074fdc4a0f7a6894a44d129168545014708a852bc9579a54a923e698eafdb2bc31851280a5a1da2d15f8a882152a68662c4f78154a5a168e8665edaf0b6ec956c4cca93417199a9764aa3fc4455886a4a21842364b094fd7b7e41fcf95c42b1290d54bfc4430d8267e09b1d2c04251683945084744b7e41c96ff1084a442cf9bbd8b9ec7015b15e6a0c9685a4a0347f4e2f1af0d5fefc89a579a8b7f88fcf0a52965669a2d128feaf352914c034a94e9d8e02660d472128d5f8aa67c9f57998337dea9336e4328a2a67cc5cf63a3f0c250faba8e994a3506d14cf5b89eb18f30c3a8526515f8ad821428e8c121086c4d4310c57b675896638dae57e72e4327bd151c29c79a294b6652832c7454712a65e9d3b1cd37f3533dd09463999a8b6638094514450cf4c22af1cd3371dfcc75287c58a9a2797acccd41fa3a2e08662f54f1cf116dc4d22e3ced58fd4fc429d336cdbb71f893f3e447e23f191c734d96c78b34d3c44d5e66d9a62f1e5f15e878e38bcd8ed3cfc12544a31df88fc76e44cf5f17ea0f89c84a12609482892128486653fbcc134c667c48a252daf8d))
(br 126
(k 9 17 0x6c458b1145e961d89449164ecb43e2453930da6d70e45ebbc2b55839578e977b426894bcc9310343a7612a146296374347de05190e87de79c324a129d81abda628a17a143bcd114362f175888aa51d9290846311f7908647ee6ba563434bdafe23ef8d256d494454a8e9c97b449050641b9a52a2efc57acf0c4947ace4c2347db8b842592691e0a4a4991ab21db12d5b05c2d2514e544512cb6c48b04b86960e4f7996bc46e4d93bf2fd6242cef0740b2a498b94a2f1d94a72029692ad8565f94c764bd30ec97262dd9b2ed462a77826fcbda2d26e68cb45b109b9a4b563e5fa944b06c2874390ca14aba5252ac96214d2acd4b7036f380ffc435dde55e692606c6df821931712c244b1aa96c4b4a457149962bc5c682dcf0e44f86b6038464a2c52cb49b561613c845e6bf0bac4219524d670a61aae949412814124e188ac85340492ac4094d16e550a3a2f6814848f2c4849df32fbcab25818275b17450255f8db2e4cdd0bc5927566a8e5b95e915b00d7e26a996f0c5b61abc1bbf12c211a9debc99ae1e66bee8a69344e98bc43cefc8516dadd8fc45b5daef1a64b7a52894bb35fde5b96d994a469292689450b7120ecc8194a2521134ac9335ab33)
(br 132
(br 158
(k 7 12 0x354c50c8463b1a0ac5e20a7e0293c29bb526b108fbb77c8b61f2be345c231384e1a4688c6417313f2348f968a1f81a7c43f851fbd2c47004a4ff14119fa2a682e3f04602b10fc4e2f1a09c5c8d3f4d27c4f0a58934ac94530b93c5789562293957fe4852ac96fa918528d591528a8512d9968366aa8926db55a7ca43de274735)
(k 8 17 0xc75797b6fc986c70131ca4c51c874c54d16ff109d1e6693f5c45c7d330f74c76b82710a69b61d85134947ee5edfe21f80a2af111e3ef852536c25bda62814fb5b6025edfe28a1d0c4523f4d27cb11b35d32c50a048e94e8f63a294ed735dd4713c11a795e4abc4a7dd04b4e66cfb1f4d44090e91ea52d35d3bca74f11f6c0b3169d8f628a6b88ec7b117ce9d8fb66a0fc368e270f8b169d3e3f7d725ab02b2902e8e0a1ed238ec293e29579293ec70c44a086f6814fd1cd763d584aa28a4282e8a252dc91975e1edc71fcbf7eb8c9a7315aacb64d79a3ae4a0e9340a135fabf7a443905170930a7eafde5782a4495f8956d3278b269cfdec531755935e01a7d562f562e1eba787c5a265e9892450e9a25b8f620f9218a5430851ca4af639c84a0d2b324c7232ddb8d))
(br 134
(k 9 16 0x6acf132443cd326a6dc5bcf3075c1de496fae64ea8bc744fe39b5e0f53273d6e64aa49552b5d73838e2ef0b4789923cebcc12f1235fbebe4f6c28894cf14e693cec252353c379ee4a9d8d88ec93046f6c22fef16a8a6da44e4798170c76d14739e0422e9545214342957aa494fcc742b0425be2b52bf4544bda4f36c5cb56c950f85a9ea7a6178e08b78ed56985ab7086bcc277e29613958b85a216a9925225b547c2da29351f34cd4f12456c3566b4445c9af0fc5753d3db0b62dc148b1ec41f8b447af24ea56c5b578b4ec62daaa41701d7a595e564b662586b2a17278944f5a9a7820d8b4fde7643af8d0ecc7c106c875e8e6985c4b2505a969ea3864296e1d3559f6a0bb5c4516dbe98cf7ef4516eead845fe22de988a4fdd51bb0b63a344b46a9e1596c941f16c628a21894b7347f3cd16f4e44cd2286a452d74d3f042917c8426ed75bbbab)
(br 136
(k 9 17 0x5fa596e19a3e58bc53fb64e9234ebf6792cbfab3043b60a3ed8f533c5123e599e5e3b7bd4b511f04b542db96ac19f11bbbf3e788122511b3bc77b623b6c6c1b1da79b9fbd3c4c9c317981cdde6e47db135bbca917179928be7bbf345e622a3ede795266d985e68a25472d566dcfdeb5114e48560a3df87c51a913f8ce9bafe2bcc9d2f32747e7893aa9debaeb62ff6c251a9d87e961aa746c4b2912c2d3f8d277b2c3b5d6dea6665af98369a5e2d1512dc1e6962f57f19e2ab07988f9ebfdb066a7dde6f95eafe3969e0f31f8915923db81f34f2f35ea2f5dbcf1fc4f7936fc251d9145e24d22e088b3a7f19154ebad85ef3ac46b727b88c351e74e1a88c9b7e428ae06428f30beb9562ba3a9daebfcb1f0143a2d0b4911b1716cfc3b3537d32aca91f10cc8a679adaaf32dc350eda93ab5c935eac211aa3cf111d9eb716f3c75d6c9d6b711f3c6de7af536c774e58e590a45d7d34303e3a46a487202de96f7077a7b449522238fc46ca93c8c23a7a193bd66673c412a157886a6e1293c91332104a8ec9d13b04d168285a06420f787b485142746929665ed052d172dc5a1eb0f38d0d17497b40c51168b8ead83de0747198bcc3dc7c370f9d852510798f91d2c109291b2a10a796e673c4170b5648dd70151c21ddeb636698ccb64691c472f103df21ab7b88f0a0da7596cf710cd35b06cbde7b8b91afde6b91c6c8d432356c7988e7fb75e2f56d9a75e7efbf05c7e22eeeb8b2d7b737bb2c3522ebabc3517ae99fbce6fcccab2146b6eaf3f78e6fca40edf986cbb751bb)
(k 9 16 0x10a238cebc19d793c48f928627a99a26adab248d3f78fd2342c21529daf52158e62da9a2fdffc47b82f3327eb93c45aa91f8c2dfad95e5aa190aa619a7c88e160f31de60a99825e2c95ea468f72ddfbc1eb9e5ab3c79eb98f7eb7b626abc033155e3cd6e4eb85179adc348516a9425169f331e789f9fbdbe4372f163cf71144a2d3f1ee06d7bbf798a3ccb12f33fd705a7e0dbf5b0530a148ccc40b25a685a4d1345bbdd7e46ebada9e9858cf12371ccd58aff4d2c5bafc342d19a783f5fcf511c6c2d43d35b16eb63553cb16cb7c912c0ef29af367ad90f4c5b01ab7fc45e6bc4331b852b7a73a1b8390eaf34e8c56c7ee372de98b62d43b5072a229239b646929d82e861684a1a0f3158ead8062b8699d785b268d7f788d22ad8f311d1a4d3f16da61a958933a125f8e2a882eb10dcccb706cc2d8e8b40d45134d4c510d8e8a4f135c113c45198956ccd129f85a3531b5ab)))))))
(br 89
(br 128
(k 9 18 0x59aa55e2ed5f725b9f896f76afb134cbe3b25f1afd51b37ccb30d16237936cee8662128a6e0ca8af1d0555e1a0e97c6bcddd9952cc6210e5abd54212896f3643944b1272a4cd4c3328adefc7d25e9b8a07914bf29998a6a9212c5529523ca77212a543c4cbbf34d4ef8def0cf69cef9e2db2646c1954b4f2c567ef9505646312ef655e24e5e297621182d547364e48ffded3bee65b5457991cdf124c7cef9dc8cb331287cec4cbbf591d0147ef33be214c84662a02a2810c3ac52a5b99bef36d623c4cbbf15572a77bc956d8f588e69a28e44e60a64cdf79ab7e188554ef59723e9bde248a9a68a4cea8eee8a6335f8862a0eafc8c43aaadc3e752d3cb2fd735e5b6a136c4c733f14bf62a9bf10f998fba269667cf1664bb698dc9de6eeeb1b9bad7637931533cbb558f50f7c9918522731144666e96a6e08a9232799fbeee4c1ee2b5dd7ea8b258aa5fc88ab14d3f793bd5d9f77973a628b4b97d63f12cff9b17f89660cdf7bf12f9dcb154460b2d6f52b3306af745995651a9cb2455e28b76a6dcb1c11545b329a4baec1e35e9925d4cb72eebf54bd619c1950727e3fc47de2a62aa54419ea98b96c1299d304a93e64aafd64992cb64d5a9ddb5bd)
(br 148
(k 8 13 0x526ca60097dc97e2321d0cbf3b2e432668a6f708c7a8a35e28aa72d54bdecb17b53ccb8732ec774d10861d624399968af6599831a7b132e1c4a3b6a05478b44211d13524191c92efc54cb95dcc897b96edbca8a6bb2ff5c97590044200deb2a8b2293e21992a688a8721c4a424d99def08bdd912fc14872f0d0857265c3afc212c9996d283213525f8a64974f89ab2bbc10c526971666edc2c99aff2e743363afc2124bf102759bde5f8bc3c5cc897eb228864bccc3fdca6c86dcd159e097268ac819332fcbbd)
(br 158
(k 9 14 0x85bb04cac9de2addcb92a2b7f13b6ec573e1f85b3e2b85ea3fdb970b53acb9fbb3b255320f3599778bcccbb2ed5c5de1b3306edc13c39725cdb15d9b0c13cb872154a4d6c83648dd977b63bd325c67664be1853973ea632d147e0f8ef27cb3a63fe18c34fa88622a1f27ca54cb3276a7d86a25d9c8b4acc35b83b3e7660a14a7d33053ab73e2429b37a9d912c54a6cccdd95e57b1f7a82ac557b1cf8a44b94cdd9784289dd97c71c9da154f15cf94a52a66f882a999de4eade5415c159339b3f78a7bac4fe5b6cf790abd4ee89b6c14d1ae3e3bacd72c9ef0f8e8935fc9b238372e0dbf9b84d15066bd4ec2d19cd93396354f882783b69e0a44c764aa6d96bd41b8d89f969b152b9224d6ab076f4c9d2c9a2762a8748cdb33af0b457011bb6a2a4eb0544db589553a953f7956d4cc9b3f7da94ddc98cf4c9a2d3d51aba6a9cb27d27833a1499e27c15cac614451f9aa538a6aa45ae2fbd8b)
(br 153
(k 8 13 0x670e4acf90eb9cb34cb1dd2c72ca932c757a5e8423ba219ac8d3b1439a666dbdda729d96086f6df10853e591d34db7ba6db2cb6e413199ba1e23667abc1f064b237a73c4333b0847c53fb72b26658acafb14383c4192aa18bddd53951327c53e5924d2e4b99a190ea773866e89315288aa672a21ca48533a708b264cb2c852d33289262d29b9bb2ec31678aed0ccb5315c38bcc9407678aec568621474ecbb53950fc4643b54215dc983b3e864ef129d8d38753db2f4564cdd8d59decb1d9ab766baef6e5cbb7f30d77262192f3bcd9bb064ecd92b9f33b3)
(br 168
(k 8 16 0x16453277f89e92f79353afac16c2af4bdc54eded35c62debbe64aec8360f33f16899fc4f3736e4774db5ba1d2649a28e45a12ab8f9365383ce6e949f07c2a74a41d08e1c7249a28a6ae3eb5ed295349b9d3f1680853952ed17660d95e6c548f6094e10cd8b1b9076546e4cbd4a983366dd99d8959327e6d660e9c926ae8632e1c9de7e3b1fcdae91b9478dc5a392a5c9f126c7653bb24ca7220d8ec95539f5124cfe58b557ac35d8429153b9036d1930eeec1b4fa9ca9963b5d977b62472cd1bb8735dfc1321cfd9986bd5783cd76bd4dee061704d3bcfcbb4fa994e3f2954e4209cf8263f5904eef04a5379dda44be2c15901b4ac59fcb9b33)
(k 9 15 0xb329cbd95533144d4ade96f3b3643c595e599171449952e562d52e654b9a5023b9a53f8cadf1bde4d9b2c3b95887d453824582ad19b17aa66e694b9599b33661a9ca8994308c7f1628a990e5333c54d3f88fa836510555e8b8a6dac57b4fde21010ac2821852e764bb5f1af951d053627ef5bdc8d19b006e694b43e6536197651d1178667f1552ddfbcf989b8a6d8724dfe22694854a3a33668b1451550bca69b6626d267d4b7529489a9151b936c15c310d37765dadd4e56f493346c4595d88e26c7330bcfc433bb2c5666c4f1b31670d772a0b4c31333a79d97067829d458332a77acd90f165e4aa2cf8895dea4397b2b3cc3b49aef10e2667762987f368b49c888bc1305fcc844ed1fcd97a954ec998ec38b12b3626e0b1c60cdd494b164249829f111767ae199631665c9c8a397a5531477b62f6779aac5cb2f76c9d3b156eccc99316c41f8e1e5b6c1e6dbbb33a736cc5b18f16224de8f32155262a744c192f029f12949376919b13c6ddae628eecc1e61e33659c58af866adddc9b6bd36493764886472499b9597dd))))))
(br 137
(br 134
(k 9 17 0x7cd143d659151068a138c454fd622b66d42a4b9a0b60b3da4a55264161e28a10964d341e0bf58423f191507eaa2d8ec7e4a1244216128e5f7a2df11543920c78a28a60d84246860d988427e4ed288fcac5776f68bb23188445119032517de2db54788b6168a058acfbc9427ce46279d7ad2219528a9a20f3b903c51665b2364940b45fe201156721ceca64b22b9a118444219428724b1d928fbca210df785a2df10c4a26ac28425ab4ce42b31288a8fdcb28bbb7bc05908447de320844e3c4af2d85a2872496c9fcb39719a723efd901b0bcd49af2520c3f158f10dcb6fbcd9064e74441a18594c5634210a886830c478aed2e4f58967ef60c1a5c558d0fd45f7897210aa9a69825bd781e28a0a87c4a7218894fd6c5b10cb77641872150bafab0b6b3c10788e4ab0baf8d0d0c4914b908422a2d896a2fbc210aec8febe6c16284b3b158164e7b40f5ed059068e42108ac4e2a1da4545244b4f9a2fb5f9460c19f32d4c50759e7beedd2d55f7c7f796aabcd12cbb5112d1caf0b2ad5eb60d8a828fdca25efdd1f68ac89c8426983cdfbef9b347f621be36a07c1a3b27d0c8e723ed3ef452ac97be2437b4451f690808624fa44e48348bef51b92e4d93f78a8963f6a41abd44c757a397757321ed2ad141edbda16cf6da9aaab8d39138b69151191d)
(br 139
(k 8 14 0x31108437bc2107e0a4d814448321bda028b67fbdbba1f36c8fbcbb51cd35f76f7a283111da821b50cef6df10cc45049886421078b5ed442988e432a37bf3428def188b57de4219bd550057efe2dd0f97666ab4195683551ba670a1a1737ec16c97efdef69b2472ed264988df96f06ab3ea5d8f797b4244de6b04348321fe2668f78c5bf55a0c454534514f8fc57f6e4fafebc2149da977563ed1087e0afd610888922159bd62c8b683066b76aab59deddd16410e69fac66f686221bd77a29804af55ad4e4bb7f15588611b5be649a0cffba188e6f6f799a1916d641cadbef20ff5868b7628b75eabcd3047ffbc9ba54d1512c9f6288d66663f8d99737706639fd5e8e638629308caeec9faf511770e57aee7c1e6bb9310d8f076a10eecd72e66c2193afab1d)
(br 169
(k 7 11 0x310e4a2248c6f5842390854ef789f3901578d26747de5909d2419218d15244a20b82b0b7bcfe23f0fd46f592e3ef1fadebe34947e2b922774dd2e5bb0b7bc89249767f3a8a04a158acf84b0e0ac9ad88a25333040f710c98933f5f1a0e6be0c346c90811d7c18c5afc316d5f762192ecc8d11c9a482a496ec293a0cae714972304362b9dde2891a72b9b3531d)
(br 159
(k 9 16 0x5df79ba6eaf5bef310ac442cce97b1a320b37b7acbd71a421f87e218d42828a23ce7eb191269444acc649f11c843933178b4cfc4fbf151cd043361088e676610842336ab1ddbda0cd64890898924a22382259330fd47345a9087e213128eedeb0143de7e13a497b40a1fdeb218d0645e0c8ac143f15988bda7219512edae933a2a26cfcbda427ef0849244ebaeef58431bba5ba147e490847f1a42884b9310cdebcd2ec115e53f24cea288a16454851fa2ad845bf1f69541521d333064af558316cd9a516d860f890c9a0ebcd768842d3c508472fc67c9f6bd9c6868fd59a1ed5eb17f1b9afb42f1dfe521cbd661e6d7a9cbd76266dddf706c462f1b8ec140ca2c28c55115423511a27f6a279efb976b906675ba289e12f6de33ea1c8733e2a5ac6a98bee1514ed4cc9f59a3876bb07cb872b936472fbc1f06079e681634842121d2c6cd9cf9b210ce97eb0688e0c4f88d46ecac74111893c484210cc4b2298844427d410df7084f69128b7e6f686619868748a26d670607cb90ff1086343f138563ffde6996f3453a5150742b0ac7efbc9f1f84bf105c3a11b9514d)
(br 154
(k 9 15 0xbb232f4bb23172f446563f10b7b4bdebd6fbcc4972ce1464d15c8bbc8d2ef7e2b97de08ef59bb7bd6484310c87fcd213753b0a0a198fc1b2466cbdaa621964acbda7e72336f681e0a41ab8467e2c93a4817ded44e696bba2495ef4199d51064fc4feb120ac7efc50a0a6208ef58fc5125eb0ac65137a224640bbb7b47de892cdef14b2e66816bcff1a422a2d674495c9065e3362f15cdf9069d2fcd176927f37ef5924e24a57ea4dbf1dd2bd6a3f8d790c6a294ab9158fac5b3da198a8fc5728a4282a437bc5dcef1f8e9833930ce0ebc637af342d926d43f972256aa5588897e38b5f1a10a4c97b3086acd75b0cd2f76238ae0ef4949b4988a250aefccc49df82a23ab1f2cc66cdd7c68fe8d4287e85252ed368ab62f6eccdaf830d0cc7e0cc5445250698a7f2eec48564a52ff36240d0a91a47335445c152b1579a19e8ac4fe37a424b9fbf105497334bc8d2b21234fd243325cc4012513c65c97ab21b94d)
(k 9 16 0xd100834db5eb447f056f415d17eb7ac9f28aac12bf59265e23b1a7ebfe226d27fe5122a1287546bc159d26d66ff9a0e906b3cd3e662b35ba66a297c49457e69273a2a0a2f6e2b35a226c57764493468468d7f659b45fc834cd017f7ac4543e6c503745622da5ff781b223a5eb449e691097ea4ba7421150f683474645b11a4c9a0d01446431589c5524ab5d88cb54bcf32d7145e64db3d908d7a932cd34bb599b38a4b918edc89d3f989228d210cd1a1a25ce4970290aa8a234d445babbb03ea3222485babd11347cec451b9970e44f3a3a2ae7c3e72e63bf787279c0b3a2afc54c5de685e6fc6f4bd09a4cc7b3472f4bd58e198ac7017441dd95cdd9aedb6cd9cb9625dcf962b3971621f86dd93f66bc56ccd1a2fd4644de699ba2bd49335647ea3e3b266dcdf9729d3453afacb10f6dc9fbdf90fc1d4734572660ead9f503e5b4516cfca71f8ddacccc044527d2e7e18884cc5453bf5335f8a8e99b25c8d925be37b4d3bd094d3d9bde25cc44321228fdc64cd62a4b6476d4bf5e8228c5f8b6493364bd3dd8bd59248ffb36a2f56422ff3493f531764c35ebf1b3dd85))))))
(br 101
(br 157
(k 8 13 0xc5d91788872497b92a47bc59e4aa8aa2a5ce2bf106c1f1bf12b15f8a4862431542aa52d2a522662af1c27d5bf9770e1571e0d16562a71d0e932fe2c1ef1331d0c3de4b2e7e62accab46969164dcb9fa4e59660a8964d3603506664baed065a4193a98bf4daccb524a50b26736872be0cac59cd9a6bb931662a25973f10e970964ee54e558272f662a8945bbb31644c7af9b244af4b92c190db8fe3ba5ba6cf793a0fddfc897f9a5796e7dcb54a2a7f1109668315176b3fe6b924d06fc72554bf03724834d86766a5156e87bc2aa38b32668b13e610a660ccd890847f33588fbd98a87c44934cb4f99ef265921f7d9bf168937baaaa5c1)
(br 141
(k 8 16 0xc30cead62559521b325586732438ab5533cb31f04acbda150288ec527490a5924fac552fc41689df8a489f2b07cf3592aa55a393e41af1336fc8f9e2cc8d39f2be4c2d8b8527c33470cd26aa58b26349763d4963a7964f1658b7a669cb8aac5154ae0c9e2c78b27c93278227b8db2c1691e4c1eb0e975b34d4d576f7e66b74550b54c15497e22ed86a663959568b3f24e59865f9167cbf9734c8b178229dbc485912c8a33bb07ad7c28265333d5e567ef850fd272c3f278aaefc491be7b1f04b14f90cd3c9e6c3228f53349e47c7b79b0562f10f155c5df8bf8b8726c8a9e12e7c53972166cce9c514ef214d32da9896561589c973bc4b374b6f6df91a1fcda5c169f3165164c939f172dc1d0ad322b3e2a9525b2e054ae0cb79b330554a31b1b3)
(br 161
(k 9 17 0x581e2a8521d1a55a9d24030946c1d87472b10f3c42dd5d481e9255a1d1ca42521ead2e8d30c8b4fd59332f7255a369c8d55d99621d04c19781e54c396e29858a63f56299b73205c3cb93e9b471bb53066204a171d21d6336536888e5305f06fcac549491a832b4325cc74fa993e83cb05d638204b2664bc58a9842b1c102c1287668560dbf9925e14c52c99468a77e253e096733162d8a652472ad1b4eb959cf8a70e29a363c9154992bb992348d15cf82b328fc1306de0c9c439547bc2afc464cd9673e049937a49f3ce5fdf18701337fbe14bb43952a6599bbfbe172c252cdfccb99e25ed2521193221a599fcdd5fc3bf7c2db94a8d2fccf93e2131d2ea75631e6cbf2bf9f3ea2167c599bfdf822f6df70a79e24220d921aaa048c4f79f5106bfbda306fcfa92392ddbe210d293e832ed233663a5ecc5664cc548f10966c05bf71565e0899ded0cc54cd5cee92ea95de4cc8fb4bf0ab76641e31f8216c789065e649644b36bfb74524497b92447982e878f27c330d0c63c915f353cb29457c8ae5f89221abe76e3fa5c971bcf89b53b700d1a5ed9f2b05e3f04294fb64b3c98513bc6622158e8545f9590aa5330d0f79897e1ef0699e0cca89564310c2f33b310ca71e59afc2f4308412a72e53b2c3321d9c38665f3d334c4a26128f515ed3bf6692f0eb1b30cc339725f4f6cd343982a933306ff1e6ca704d6642e9a390edb12cb93223e0df962bf8d8b3f)
(br 145
(k 8 14 0x18655b0d64bebae149625592efa8f1cb36d86d714497967ccb755b0ccbb1dd2c46665b06fa916c33e64594d864bd594744b125c3cc35ddf928eed398ec15b9823ef3e61f1dd8f0cd6e2ddf79096ec13e260b1d2cc19f47364335f91da438cdf791e4ab2014f898e9660ac97d6ec466cc7619776e5dcc95ec35de5c485614ac8b24f51b1127d0e4721c8daeb6ab27c7f4dcca5976ab3e92ac8c27cba1c454efccb249a76247b2ff785be9bf8fef0cdfc764f988e1da66aeefc997526ca8aff74d36e94451531fd8f6e4fe5e8d982219a5c843ed34df7908941a10888bb7de4292844ab0d7d67d425c44592585214db08d1c67a60cc965c33ab212acb61a024b85b850d1af1e4b83e156e4299dd0fe3b57e42bef21434a93fac484bf19e0948bb0d2fc67829951b9)
(br 133
(k 8 11 0xbf23d7e5a5f884141f8ba291e2fcf8e59076e4a478436e10e5aa87e36642df87d6df442536ef98af8f095f2bf104b1e29df8db9085e76657dfc284a852bd227c527240f8a15f8b764404c299efc5a2fd45b83c63cf88fa8fc614b42132c2556c42ce14fa5fa97e8f27c9f579f115229670a5a57907663e20ba2a17f7936db0853c7ef53bf2ce144d9f1452ad7eb73ea0a20c243f17de55848a992421155c1)
(br 165
(k 9 15 0x5dabc9f248c93e2250f9b7514ab1e2897ec33e259a29572c1f38fb7a923c254f98f37766487c72ea4854f90a8b664d94c1522e5df936d91444ffcc9f7e24de8dbc889bbf17eaf3e65dadc93af3ea0a26d92bfaf2ed6e10d79f5152dcab1f38f2ed5f36278cd96efc4a93e655a2f76fd14b71af6f06c9558af3f998565911968fefd56642f1af24ecc5e6cf9f2bc931e6cf1f87ea20a1667c9bb7326ad5e07adb847bf9f5593f5e2a7d49b23e0d563f3bf26f24a2559a3361f59f288287e35610cd9133e2a7c4b70b73f7e1ed16d9c29664da7e78936ab59df30cd3e6e4dbfaa9529b0fdaeb7b327d363fbf45c10a79654b5c3eb971e6097c5828f36678b3936647b04159b216cefa9569b2a514abba4daaf46c42f19b16f264f14ef9bc919736b157e9936afbf0a56e55bf1178e09b6b757ac614f89560ac84fc63c934dc28bf9355a6edc94b72ac8e5fb2f4c9bb726f04fa95e9926edf248f4296f33ba65a8a293e9b24efc4cdef47304fe01ab55b9)
(k 9 15 0x2cc04b30f6df9494fba5fade649b2f8b74d9db2f8af9bf1b32bc7c5bb7e578af6c9f33f125f76ce672431108b610ded7ee29f4cbeefdd7e4044dcf136d7f5e61e3e49b6b726cfca419e99fbcbc4c72b3243cd97b73663db9a622e4afc4f97af16c21c9993ea4ba644f5be98b7971f99b28ebc43f39b5be99f52cd37924d94df306cb6432dc338725d798b22bbf0cf6e6c474b88ac3bfa725d7e4993f26bcf88562959af692c4e199369993212cc59998e866bde422798de90cd6e198866d327d4974c96f7e8bbb724b93f367e20926d67b6108b53c68db96e5bcbdc9364fe9d387cdbb66665b8fcbc42d0aca67c3f0f0f38f09441264de913ffbcab7c49b59969989ffde2d1fb96fbb728b7f8268adcb62dacd1c2de4ee4471f8b46f9af8d9e48cb299992668b1ef99267c6e4c95f1b3d324d162bbfb1)))))))
(br 141
(br 77
(k 8 13 0x29fbed402ad88f142d02715122a229368915325fbc2b8afc45fad90e4658acc5483af49ea80a513f7b14bc87231d9fbd365b960297bd54551f31529c936a58a9f546ad982afc4a47efb51fbecd627ccaa5995563aba21c9aa5b118f513e2a7cc33cbc55326c230aea8963312d77068b0cc96c59f1558b0f960b2313db8a7efb520d544b0527c79dfac462b820a87ccb623d108c678aa6565aafc97b353996ab5386655b35906e56472ad5ffbe245390e0f9645918aa91150cc1a288b98e2cc9269f58abc331d8675f365f9769b1699d38b14b1989c9f2db385)
(k 9 14 0xb50ff0497b7132720a27789c1fd98b82a29662b1f68accc4e1f9670a0a0677e9b3f2fe142e8a321eb2fd141f05a0c64342da6c9259a6caf04a516c667e1981caf2c9b4ba9c3de0d0c9242e2bb3b70f9b75060b8cecd4f325a1f89b3f3242a9224e693c3f138ba289741cc97e83d520f055497054c614668c832aa26cfd14450d59c514c7eb514cab3f1906846050dc57fac3f7de1f9263454050c84e050a865243bb708c9b0d0cc64fd14bda4f311a48560db716e4732438cd3ccb25aa0c8f043ea9e202802c155bda2a8fb5142bba259f37e25b127e7529f9d5e7b4a53de1f8283fcd37644bda2b195281454bc2234fdf4a944fe38c98add150b6152eef6b75df8249624efc9c16141ed028544d8aa4bf126c1f37e22359a987b4927f9607e7b5f88869359a4966050db70923e60a029367d49f3e62aa52ded7047e217996e6ca7d3bda6882c29694832449169b26d178a0cc49fa29aa230ef04a66595aa8093f0fd151a2a1f302e7b4fc7e229530a42a25a9815892bc14c96936cd0c8551916e897602cda9c2db3292f68549b0dc58511))
(br 145
(k 9 14 0xa926f34bf0d1b3831a468721a4a0a9361223c945bb21321a8a8f46e288936bdebd0ff7d4348b59966050d26c5634bf23d379a4dace34af428687cef4941dcd9377e4f96f0f1e1dac6ccb48f0297e510d11e1a4d8ac69365facf2d6e65a1c2f1e5bba60abc8f152f9aa41f86a492e29487ac5f9eb628a97e0a478957e12454bf056f592957449bc5cd13cbf5eb452cd162a10a355774555f30e4852501468be64a525f55f31517f0bbb7bc5ab7554d125bd04ba6c35587e290cc566c1f99d39369fbf2d6ccb5644f8a81abdeaa2d8551a0bdef2dd1e2da37f486a298ab52ed17aa0af351abdcb5b928cb4b2c9564de5dda7cb6242d9482108ee8357aaa2ec84b24282e0311bde6e82279c35142b5f11f78fbcf59a78a1a62de9284380cb944534c99896bb892d564c1478670a1fefa8427cdba7d4d3b1292db9)
(br 129
(br 155
(k 9 15 0x2397ac84cd0c8662126cc775144d936b68a310d2c4bdb7ac12ef9dedbde0cef6de8349426c84621a11cb34da6776f688f7bc2466ccc35149b1f581f7b6f41a4a0b894020b25d36b61f8849b00ae50795e0f43332d112f789bcd34d6fba8a0ae6c3e1a0cf341a4daf6de92ac94e4cbf8fe3705ebe4c3763827a62b966fe6c4b02253c90228a43bda3fb16d4d55ef1091774ccc3258976229c3858ae530bd14332114cb4065c0b94f4c45128b65c971f6c9da8a77e3e1980696158cc3b4b13def0c44a4593fe723dbb406138ba2936098ae1c9b1724c4f62428e6184b6611e5c4793b10ccc92d0cc866d6c7413c86663f24c866c7f69afebc170793b7f38577bc3ea29def330ec6cbde4e4da9c439316c8f62423a0aef78357a4ba6cbdb7a664d9221a7e4a57af98a74b27bf89e97074adafe6cb3b72d29)
(br 83
(k 9 13 0xd35dcfda97697b72345a7e2c5b110cc99324eed175e4398a4a0d5e8b49f2d58ba6a6469a23a0e96af4bddd931631abd8b0740a2dbba724cc56edeb23464d1910fd5e17ded1457b76c141da2cfc2f5ef5ea58bdd117999292293144b73e1a2f7a584a7b44ba58cd7797bc1533244844f0e3a3349e3623ab72f4fe46e9bf12db3234be20f3b35b96f239a2ec1e766fc5ba0b8fc6bd6f1b920961c4333094519faf2369c6e9fa1eec1fc6b76df14dd3f102659332f6908a98a7e24a2f365867a25b7a317346ebf5324ff9a538c868423f05325b63a4f96c5bd12dc19b27c66cf828945de310d26d1a4ed048bc6f69268b8d0526d7a4a45a4c3b29a4e6c34fc3f2794c313ef15928a6151d2cd3ec50d3311d621da2ebd4e0fc14330d0ecf9389b31e7f04a7bd5891ab7d12dbf)
(br 77
(k 7 11 0x7f3af177d997f224de492f32598b77d4bb59e6e085df6649d3afed4c92fcbe766af911662a8dc127c8719d984a0c99d38b649bfb511d1a43a4ecc55bf2d51b4f63a24d8dc863b04a313da59897f38252cb30b8630eb1213f3992aa59a6484bf598a97e46d3849993eaf34e9d1e4f8a30f04c3167143f197c1a724c0ae0c38976399ccd98db5fcba9c4599b5dd)
(k 8 12 0xbb236bc3312d399a4be082a0dbd9b26c3322e9c64cd06a297a4b7e499f8a1caf4de682a2316c9efcb52510e3f151299d99265ed3982108cebe6c211291a4e66894cecc25198663f1bda709459a7b508e420a8941a7e2708e4a664696d98c9bdafd1110219b0cc2f662a5994e321a4d83494991897ac0fbdaaa19acc33a75786936288775e12538c92888fc47e27b43115364b299bd20adeb264250c886f6df1022a216d1632092536db2431a48a9c21086de6f741f234844a310d05c5))))
(br 133
(br 161
(k 8 13 0x122d52cd378228b372c7e24d817048466d783dc439610e09592e0cecd6c46a64b8af21cd1445ccd0cd8c78158ff05aa522985327812560a29c13926caf2c937b39a2991e9e0a448ca44843910a449b5936e24bd1f89ca52454cd48a2469accff5457959367f965584249973f80a44e6bf7d7c78210520d5e536e4a0d8b73e10aca247e212736be3c479285e893fcb137136e1093e5eb211d32e243f11c14531cc74789f068b3fd5937665f83a2114e0a467ccb126441991bfd38369f2c9225241c4922289587bd167f9653a7f54fdecd20d673f821086652890160edcfe69de1c929662e4f8faf0d)
(k 9 18 0x1f495e5a169ef1faaf59287ea393e22a3f1928c92d15bea24a3cb3d50a8e81a65adc15c1649f10ff827d412d4b275414cd2f69f131c1e20f8d7bf1cd2cc9f9216876c63cab3f12fed45a9697c556c457d897c6ff242bbdcb20c9bcd6487fcd7e25abf73357e5abf73d65f97f920b6e3f15996a8f1d29d937d75564c36a82a2dc117acd492d40992854aa564ba997aaf5a9fe59960febf35931e65afccd5a92854b55532516dc210556a5a19a2e0ded30d925eb35936e1f84b6a5aaf5921f52ae69ff2d59257e69f9cb2a75433669077f827ac3f165d794f6a4788a499fe5adea47e2b7c92a754170fc845222ad4b704140fce6c78b5cdcb2d7545aa480ab521014af047624bf4788b3f05c7de4a158f33704a4b5094aa7e624b56ab04b38f1123caa449696a11152d48914c7b04f5df5085562d3345ab229859159de06a7856123ef069294809ab096cd4e220a244940b894abb18f1f7885968f5305d7f836a2d54f547744c10f8af6ad4e109825b524794f9655dbb5564552c982a7d11129ca93f39f16a8b4145be0956b73eed5152920ccd47957828a0b70497451501705a9d51ddd))
(br 97
(k 9 13 0x2e4b90d305323a47ee8af2af0562b21f37e72fd064fadd45f7dce681b8963c25492ce6474ab32d077d49965924f9e695ecb34d9b66a70fefcb447def07896e7fcb5f9684249478ec497cc5a24d96fbc42658b8e8fbc25be22d1527cf34be61b8b8942da1c38ec78172ac84741d1096e08c12c969ab9a7f726097f32588cd7f26029327ccaa25a0dfdcb62410d8a1c58c7a48972147e08cb5e6248f9578219a1cc8e87cc9e66908b6db0e99e722f1fdf32d524d1e5fb6cf3e0dceeda84a1ce09968949264aa26463731260ac98247aa91249fde08dcdeddd0fa4844d9da49167e47de9265837acd91887e1fccded113043f4cdeb59cd26c071f30522b617c1899bf20666f6499311116d0625591773219e096e6c946e4337cc8fdd0fc928fbe3121a2d8545b2c7541766e099a25cb491face4765ed1f8fe9b10b81a0c8356d5e4a2d8561e3c21ec867965f884330d01918863315991dc5)
(k 9 17 0x2ad6232d3f76146eedc5360d48bf49ccb06be245784e33bf9915f360acfe0ac564af4fac744bf213c860c831f1833e64c9982af99332f68423a8e3fabc9fcb267056e27c1afbc227ea3724caf697c5977cc8fcd02f1e220b866a665b3493db5f95e2f32578673bc2e425f3c11d2657c49341e687b4bdb32c12d10c762419884b4ab41e6866431d59157725c8b3fa4fbdfd417218f2a4b3960adb9ae83c1dd0875666d9a0c2321e3d4cab4be5adc4f8ee0e8da85144cc86611c1144874f9095228a1caf041510c7842144cc779610918862a0b98cc80b6ef11854cc4ea63a264a20a60ac82215bda3f14794c210a8c6647734b12c704210e8bbcbc13ea23c843eabbc1be3ba1c88633230a82a7e2883a679619adebc371411046fa814112cdf31533e59aa4be7725cc48af33599900c595c909665782138ee3c006e4cc4ea63a4faa441ace7d647de4fa4c76e73459c1815893304566a21a2fd0e33a72d421bde59a3c765c59b10237ac83298ed4eeea87cca259adf743f1594ed52ad4c97c1d10519bcb29e28892eb9304f5936975ef20cb4f992e99c529d2e91dd59bd))))))))))⟩

set_option maxHeartbeats 4000000 in
theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1.H3 := by
  intro c c0 c237 hr hb p hp _ hl hu _
  obtain rfl := List.mem_singleton.mp hp
  change c 110 = true at hl
  change c 127 = true at hu
  have checked : ∀ i < 8, ClosedState 0 238 (maskOf true (cells i), maskOf false (cells i)) := by
    intro i hi
    interval_cases i
    · exact bundle0.1
    · exact bundle0.2.1
    · exact bundle0.2.2
    · exact bundle1.1
    · exact bundle1.2.1
    · exact bundle1.2.2.1
    · exact bundle1.2.2.2.1
    · exact bundle1.2.2.2.2
  have exclude (f : ℕ → Bool) (f0 : f 0 = true) (f237 : f 237 = true)
      (fl : f 110 = true) (fu : f 127 = true)
      (fr : ∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, f (a + t.val * d) = true)
      (fb : ∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, f (a + t.val * d) = false)
      (i : ℕ) (hi : i < 8) (prev : ∀ j < i, f (118-j) = false ∧ f (119+j) = false) :
      f (118-i) = false := by
    cases h : f (118-i) with
    | false => rfl
    | true =>
      exfalso
      refine use (cells i) (checked i hi) rfl rfl fr fb ?_
      intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl
        · exact f0
        · exact f237
        · exact fl
        · exact fu
        · exact h
      · obtain ⟨j,hj,hq⟩ := List.mem_flatMap.mp hq
        have pair := prev j (List.mem_range.mp hj)
        rcases List.mem_cons.mp hq with rfl | hq
        · exact pair.1
        · obtain rfl := List.mem_singleton.mp hq
          exact pair.2
  have blue : ∀ i < 8, c (118-i) = false ∧ c (119+i) = false := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      refine ⟨exclude c c0 c237 hl hu hr hb i hi (fun j hj => ih j hj (by omega)), ?_⟩
      rw [show 119+i = 237-(118-i) by omega]
      refine exclude (fun x => c (237-x)) c237 c0 hu hl (turn (n:=2) hr) (turn (n:=15) hb) i hi ?_
      intro j hj
      have pair := ih j hj (by omega)
      rw [show 237-(118-j) = 119+j by omega, show 237-(119+j) = 118-j by omega]
      exact pair.symm
  apply hb 111 1 (by decide) (by decide)
  intro t
  by_cases h : t.val ≤ 7
  · rw [show 111 + t.val * 1 = 118 - (7 - t.val) by omega]
    exact (blue (7-t.val) (by omega)).1
  · rw [show 111 + t.val * 1 = 119 + (t.val - 8) by omega]
    exact (blue (t.val-8) (by omega)).2

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1.H3 := OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H3.result
