import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-
Innermost unequal reflection pair 112/127. Cell i of the checker
represents position i+1, with true for colour 0. The only mirror
equalities used here are between positions 113 through 126. We adapt
the reflection step from @bigdegenenergy to 360-bit lanes. Branch on the
two possible colours, propagate the forced cells and retain unresolved
boards for up to seven further choices. The picker favours a cell in
several short residual windows, then cells near the centre. Only the
one-cell-per-board property matters to soundness.

The 238-cell checker and compaction argument follow #361492 (11311945),
based on Michael Siebert's lane-parallel propagation. As in #358276,
mask only after combining the red-pair deductions. The window scoring
adapts @para1lel's W(3,15) step-six reduction to progressions of length 16.
-/
namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H4

variable {e : Nat}

/-- Colourings (true = red) on the cells below 238 whose cells in `[e, 237 - e]` agree with their mirrors. -/
def Sym (e N : Nat) (c : Nat → Bool) : Prop :=
  N = 238 ∧ ∀ x, e ≤ x → x < 238 - e → c x = c (237 - x)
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
/-- Exchange the bit blocks of length `k` selected by the pattern `p` in each lane. -/
def swp (P k m : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft (Nat.land m P) k) (Nat.land (Nat.shiftRight m k) P)
def SwpOk (p k : Nat) : Prop :=
  p < 2 ^ 256 ∧ k ≤ 128 ∧ ∀ y, y < 256 → p.testBit y = true →
    y ^^^ k = y + k ∧ (y + k) ^^^ k = y
instance (p k : Nat) : Decidable (SwpOk p k) := by unfold SwpOk; infer_instance
lemma swp_at {g p k m j x : Nat} (hp : SwpOk p k) (hj : j < 2 ^ g) (hx : x < 256)
    (h : AtBit j (swp (tiles g p) k m) x) : AtBit j m (x ^^^ k) := by
  obtain ⟨hlt, hk, hq⟩ := hp
  have hp360 : p < 2 ^ 360 := lt_trans hlt (Nat.pow_lt_pow_right (by decide) (by decide))
  have hsmall : ∀ y, Bit p y → y < 256 := fun y hy => by
    by_contra hge
    have hz := Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt
      (Nat.pow_le_pow_right (by decide) (by omega : 256 ≤ y)))
    rw [Bit, hz] at hy
    exact Bool.noConfusion hy
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨hle, hb⟩ := bit_up.mp h1
    obtain ⟨hm, ht⟩ := bit_and.mp hb
    by_cases hkx : k ≤ x
    · rw [show 360 * j + x - k = 360 * j + (x - k) by omega] at hm ht
      have hpx := (tile_bit g hp360 hj (by omega)).mp ht
      have he := (hq (x - k) (by omega) hpx).2
      rw [Nat.sub_add_cancel hkx] at he
      rw [he]
      exact hm
    · cases j with
      | zero => omega
      | succ j' =>
        rw [show 360 * (j' + 1) + x - k = 360 * j' + (360 + x - k) by omega] at ht
        have hpx := (tile_bit g hp360 (by omega) (by omega)).mp ht
        have hlt := hsmall _ hpx
        have he := (hq _ hlt hpx).1
        have hbound := Nat.xor_lt_two_pow (n := 8) hlt (by change k < 256; omega)
        rw [he] at hbound
        change 360 + x - k + k < 256 at hbound
        omega
  · obtain ⟨hm, ht⟩ := bit_and.mp h2
    have hpx := (tile_bit g hp360 hj (by omega)).mp ht
    rw [(hq x hx hpx).1]
    simpa [AtBit, Nat.add_assoc] using bit_down.mp hm
def pat128 : Nat := 0xffffffffffffffffffffffffffffffff
lemma pat128_ok : SwpOk pat128 128 := by decide +kernel
def pat64 : Nat := 0xffffffffffffffff0000000000000000ffffffffffffffff
lemma pat64_ok : SwpOk pat64 64 := by decide +kernel
def pat32 : Nat := 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
lemma pat32_ok : SwpOk pat32 32 := by decide +kernel
def pat16 : Nat := 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff
lemma pat16_ok : SwpOk pat16 16 := by decide +kernel
def pat8 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
lemma pat8_ok : SwpOk pat8 8 := by decide +kernel
def pat4 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
lemma pat4_ok : SwpOk pat4 4 := by decide +kernel
def pat2 : Nat := 0x3333333333333333333333333333333333333333333333333333333333333333
lemma pat2_ok : SwpOk pat2 2 := by decide +kernel
def pat1 : Nat := 0x5555555555555555555555555555555555555555555555555555555555555555
lemma pat1_ok : SwpOk pat1 1 := by decide +kernel
/-- Reverse the low 256 bits of each lane. -/
def rev (g m : Nat) : Nat :=
  (swp (tiles g pat1) 1
    (swp (tiles g pat2) 2
    (swp (tiles g pat4) 4
    (swp (tiles g pat8) 8
    (swp (tiles g pat16) 16
    (swp (tiles g pat32) 32
    (swp (tiles g pat64) 64
    (swp (tiles g pat128) 128
    m))))))))
lemma xor_all : ∀ x, x < 256 → (((((((x ^^^ 1) ^^^ 2) ^^^ 4) ^^^ 8) ^^^ 16) ^^^ 32) ^^^ 64) ^^^ 128 = 255 - x := by
  decide +kernel
lemma xor256 {x k : Nat} (hx : x < 256) (hk : k < 256) : x ^^^ k < 256 :=
  Nat.xor_lt_two_pow (n := 8) hx hk
lemma rev_at {g m j x : Nat} (hj : j < 2 ^ g) (hx : x < 256) (h : AtBit j (rev g m) x) :
    AtBit j m (255 - x) := by
  unfold rev at h
  have h0 := swp_at pat1_ok hj hx h
  have b0 := xor256 hx (by decide : 1 < 256)
  have h1 := swp_at pat2_ok hj b0 h0
  have b1 := xor256 b0 (by decide : 2 < 256)
  have h2 := swp_at pat4_ok hj b1 h1
  have b2 := xor256 b1 (by decide : 4 < 256)
  have h3 := swp_at pat8_ok hj b2 h2
  have b3 := xor256 b2 (by decide : 8 < 256)
  have h4 := swp_at pat16_ok hj b3 h3
  have b4 := xor256 b3 (by decide : 16 < 256)
  have h5 := swp_at pat32_ok hj b4 h4
  have b5 := xor256 b4 (by decide : 32 < 256)
  have h6 := swp_at pat64_ok hj b5 h5
  have b6 := xor256 b5 (by decide : 64 < 256)
  have h7 := swp_at pat128_ok hj b6 h6
  have b7 := xor256 b6 (by decide : 128 < 256)
  rwa [xor_all x hx] at h7
/-- The cells in `[e, 237 - e]`. -/
def maskE (e : Nat) : Nat :=
  Nat.land (Nat.shiftLeft (low (238 - 2 * e)) e) (low 238)
lemma maskE_lt : maskE e < 2 ^ 360 :=
  lt_of_le_of_lt Nat.and_le_right (low_lt_360 (by decide))
lemma maskE_bit {x : Nat} (h : Bit (maskE e) x) : e ≤ x ∧ x < 238 - e := by
  obtain ⟨h1, _⟩ := bit_and.mp h
  obtain ⟨h2, h3⟩ := bit_up.mp h1
  have h4 := bit_low.mp h3
  omega
/-- Add the mirror images of all marked cells selected by `F`. -/
def foldM (g F m : Nat) : Nat :=
  Nat.lor m (Nat.land (Nat.shiftRight (rev g m) 18) F)
lemma foldM_fact {N g j m : Nat} {c : Nat → Bool} {v : Bool} (hj : j < 2 ^ g)
    (hs : Sym e N c) (hf : Fact N c v j m) :
    Fact N c v j (foldM g (tiles g (maskE e)) m) := by
  obtain ⟨rfl, hs⟩ := hs
  intro x hx h
  rcases bit_or.mp h with h | h
  · exact hf x hx h
  · obtain ⟨hr, hF⟩ := bit_and.mp h
    have hr' : AtBit j (rev g m) (x + 18) := by
      simpa [AtBit, Nat.add_assoc] using bit_down.mp hr
    have h1 := rev_at hj (by omega) hr'
    rw [show 255 - (x + 18) = 237 - x by omega] at h1
    have hc := hf (237 - x) (by omega) h1
    obtain ⟨h2, h3⟩ := maskE_bit ((tile_bit g maskE_lt hj (by omega)).mp hF)
    rw [hs x h2 h3]
    exact hc
def step (e g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let F := tiles g (maskE e)
  let r0 := Nat.land (foldM g F s.1) M
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 M d r0) 118 s.2)) M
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
  have hsym : Sym e N c := by
    by_contra h
    exact hn (Or.inr h)
  let M := tiles g (low N)
  let F := tiles g (maskE e)
  have hMlt : M < 2 ^ (360 * 2 ^ g) := tiles_bound g (low_lt_360 hN)
  let r0 := Nat.land (foldM g F s.1) M
  have fr0 : Fact N c true j r0 := fact_and_left (foldM_fact hj hsym fr)
  have hmr0 : Masked N g r0 := masked_and_M hN
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 M d r0) 118 s.2)) M
  have fb' : Fact N c false j b := fact_and_left <| foldM_fact hj hsym <| gatherAcc_fact 118 s.2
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

def splitCell (a : Nat) : Nat := Nat.land (Nat.shiftRight a 1) 255
def nextCode (a : Nat) : Nat := Nat.shiftRight a 9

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
  | [], g, a, s => Nat.beq (unresolved a (advance 112 g (tiles g (low 238)) 3 s)) 0
  | fuel :: tail, g, a, s =>
    let t := advance 112 g (tiles g (low 238)) fuel s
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

private lemma trail_sound {c : Nat → Bool} (hn : ¬ Goal 112 238 c) :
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
    let t := advance 112 g (tiles g (low 238)) fuel s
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
    trail [3, 2, 2, 2, 2, 2, 2, 2] g (active g z.size) (clipped g z.red z.blue)

private lemma rejectFast_sound {g h code : Nat} {s : Nat × Nat}
    (hchk : rejectFast g h code s = true) : ClosedState 112 238 s := by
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
  exact trail_sound hn [3, 2, 2, 2, 2, 2, 2, 2] _ _ _ j hj' (clip_sound hfr hfb) (active_bit hj' hj) htrail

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
    (hk : rejectFast g h c s = true := by decide +kernel) : ClosedState 112 238 s :=
  rejectFast_sound hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e 238 s :=
  branch p h1 h2

/-- Zero-based cells; `true` is red. -/
def cells (c : ℕ → Fin 2) (i : ℕ) : Bool := decide (c (i + 1) = 0)

private lemma single_fact {f : ℕ → Bool} {v : Bool} {p : ℕ} (hp : f p = v) :
    Fact 238 f v 0 (Nat.shiftLeft 1 p) := by
  intro x _ h
  have h' : Bit (Nat.shiftLeft 1 p) x := by simpa [AtBit] using h
  obtain ⟨hle, hb1⟩ := bit_up.mp h'
  have : x - p = 0 := by
    cases hd : x - p with
    | zero => rfl
    | succ m =>
      have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
      simp [Nat.testBit_succ] at hb1'
  rw [show x = p by omega]
  exact hp

private lemma redAt {c : ℕ → Fin 2} {p : ℕ} (h : c (p + 1) = 0) :
    Fact 238 (cells c) true 0 (Nat.shiftLeft 1 p) := single_fact (decide_eq_true h)
private lemma blueAt {c : ℕ → Fin 2} {p : ℕ} (h : c (p + 1) = 1) :
    Fact 238 (cells c) false 0 (Nat.shiftLeft 1 p) :=
  single_fact (decide_eq_false (by rw [h]; decide))

private theorem one_case {q : ℕ} (hq : q < 119) {A B : ℕ}
    (hcl : ClosedState (q + 1) 238 (A, B))
    {c : ℕ → Fin 2} (hA : Fact 238 (cells c) true 0 A) (hB : Fact 238 (cells c) false 0 B)
    (hs : ∀ z : ℕ, q + 1 < z → z ≤ 119 → c (239 - z) = c z)
    (h3 : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1)
    (h16 : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) :
    False := by
  have h01 : (1 : Fin 2) ≠ 0 := by decide
  have hn : ¬ Goal (q + 1) 238 (cells c) := by
    rintro (⟨b, a, d, hd, hbd, hap⟩ | hns)
    · cases b with
      | true =>
        simp only [if_true] at hbd hap
        obtain ⟨i, hi, h1⟩ := h3 (a + 1) d (by omega) hd (by omega)
        have h := hap ⟨i, by omega⟩ (by change i ≤ 2; omega)
        have h0 : c (a + i * d + 1) = 0 := of_decide_eq_true h
        rw [show a + i * d + 1 = a + 1 + i * d by omega, h1] at h0
        exact h01 h0
      | false =>
        simp only [Bool.false_eq_true, if_false] at hbd hap
        obtain ⟨i, hi, h1⟩ := h16 (a + 1) d (by omega) hd (by omega)
        have h := hap ⟨i, by omega⟩ (by change i ≤ 15; omega)
        have h0 : ¬ c (a + i * d + 1) = 0 := of_decide_eq_false h
        rw [show a + i * d + 1 = a + 1 + i * d by omega] at h0
        exact h0 h1
    · apply hns
      refine ⟨rfl, fun x hx1 hx2 => ?_⟩
      change decide (c (x + 1) = 0) = decide (c (237 - x + 1) = 0)
      rw [show 237 - x + 1 = 239 - (x + 1) by omega]
      by_cases hx : x + 1 ≤ 119
      · rw [hs (x + 1) (by omega) hx]
      · have h := hs (239 - (x + 1)) (by omega) (by omega)
        rw [show 239 - (239 - (x + 1)) = x + 1 by omega] at h
        rw [h]
  exact hcl _ hn hA hB

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed0 : ClosedState 112 238 (0x2000008000000000000000000000000000, 0xa8ac02822a2202000000000000000000000) :=
  (br 112
(br 79
(br 96
(k 8 16 0x324a512f110c54b9ca5318a0ec88a9d2a479275c9cc2e68e224ce1ed4e7295351c88a8e670d2e5299214343490a4365aa7072a38a55399c9db94e69b0b99f897a18794fea62435311a4bd0ca62c4790799790d93dcc6b92f432435339a2c9090d99a5e2f52f53925525ca484a72934721a57895b1c9ce5ad8d714f27394f62f50d17a86cbce54ba0c90a7617aa9a8a94c8686434959992112b33a7852c8486ccc94d3c35a1a67b3899af68e2b49fb152e52d4915390ceca99714f61b3321b47121398494da773f5394514e4ac348ea1b730a786cce4e224ad15a8112a8f72a4ce9)
(br 100
(k 7 11 0xbd484e50d7414a790a7272945414e5b4a944364e286d711ea7146b9c9e427294b126a717a4f64327394f624e42c84e544d6c4aa5e908a751c51547278691949e0a4148ca4294d9c49c9d479e9cb3f27a4955190933a7a5e4ae8e485474fd2f538a34145ec964f31)
(k 8 14 0x939caa52ce8e9ca7b13a949cab124e516427286721c24d5b272a7473967e4cd273943390e28e4e7288124d4f3f25e3a50e1cd4e24d21939cb5b3d890a4c872524ec9ce50a3ada7ead24eb1449451470d1164a4b1499473f3952e4452d28a8893d3a64f3f24a4ea2274cac39a5222c9128e8b2124224d224ec354ac50c639921395063d828e7e5acb4a3a561a61a9d06d5793f9d94d4fe5b21106e5628468879f87b99a4f0d0a54394328e5e4652ba3844c364f2d0894389735e5ea3a4f256c90d2247b68ae42850610a28c44a0e972124a4ac24e53a54a56d332674f12e28ece53cfcd1a672f888633946c9cc9698a68a8ca28d9263334ba0e8e254972944aa9672d3484a1b5b08590cc43991d9484f8693ac509552909448f6d124e51d2786b6526bd)))
(br 81
(br 114
(k 6 8 0x47523142b516a8c843ae642d115abd13f23e3294a428eb245e86b90a4a8e8b92668a48c894753ac5)
(br 75
(k 6 10 0x2e53f10247a525cc84438ad2554911f213a4c653cc53b89518b55252912b4e99faf4998551e4a3aaf510f32118a56cb4c62f47b3b8bf28e809d46297a9112643ab67f0d)
(br 67
(k 7 11 0xa94849894b0d106224a186abc1b4b2569d266ac4848834e939948a513a8b95a42222498795295c41a74164ee369ce1ac515a1ed067488354902b515a4ad8a225024acad1b3214584fcad86a3ad55484e8fead15a592568368ae45c8da1473acfc5cc8c5ccc4be5ac8327f110e7233d8c52e54abd)
(br 83
(k 7 11 0x484692046498c3361a933a44592724473318a920466c35272312ba394715c86a4e46254458591d57a572d2669322f527918bda1a66639f97c849d220ce9a49522e529908939dc8b8685d444811ab3121323958b912a1751148ceb2b4e4a2952274a99ea0ac90c53361a4a553019f9ec86952254a966899b344593b2b19b216497289)
(br 147
(k 8 16 0x4c448cfc5f9927714a40875274a6274be18b2b2573f238990ead520464a74ef8b18a6485ce4d23689cc1d57e64a3c448be1733b14c5c93a5fc587f1aa5fd38e6214bd1a29597ba31b3830d3234785f8bf3fe9c731b901364569bc2f5725f14a4aa3c8e5245e9aabf12aad3b98c2f8de434bd3b90d1732b1924a97c4a8fe629724717a4352a1930d509df160bf3f1012fa2c5fcac86a562f4834acbe3f91c318dc908d54357e2750d509df4e17ce67b09e2f8bd4346497f162f45fd38d13251e17c9f94b7f0de3451fb7c983f1fc2fa7f8b1a2731a28f918af2766621ba717a7309e8f1b88b21b9b28a8e98d1be1bb71aa8e9023251fa317a8691d4ac8c4ecccee9318a6a91d9497214ac52aead13ab9868869735910d62a4e4209552b1496ae4a68cd4867e43662ad2d65651c6d1727b15b31242a55e95ce9)
(k 8 14 0x31486cac8b15a6f1fc45972830c5958a53f94c18b0d578d55c874cfca55e97c868d15c96a126a55ea3cad844a5321a1921918d1486661a2a4ccc5ee5321a79712a4bd25321978cd4b456c84a9090cf5924f4cd4887156af4e99f8d52430d1a2a91923790d204f6af11221aa521b3f6490d62ab468ac44e9aab523a4b43c98c936295a50af4e9ab8bf1aa4e9b426e1aa50bd2750d528bf4498c8690d25aad534da435124354a931635f895cfdaa20cb54e8d1409ece9b39dc96a224fe4625b3f1368b868d92b442ac486b1656364b921a5c9bc649725e97c225a28f319d216ad523cb91094a9172b0be1112fe2c91d8e7e2567358e5b0d12d36899cfcbe52af4af47))))))
(br 83
(br 116
(k 0 0 0x0)
(br 73
(br 114
(k 5 9 0x51499a4a90a32bd0d54a67a4769292a32c11256aad48ea32c9)
(br 134
(k 8 11 0x1e498b3464aa45c6ce2049512aa9a9b043c84a952632235360d1c6695360d5ca2a6224b53a5a865344dd944494b119994548c8eaef3319a6296d60d0eaf211235e98a608b4a92bd1365e88560aa4a4a2e8f2d28a5f8cd808bb8c157c8ca2a33314a4304b2a58954dc85922248163c99d9490af491a435723260cb55a4c4b48bd99cb4a29822fd0f23a3cfc3c98217ece12a8927864d14919f867304226be3f2f7771225695d16324913b8cd18266ddc48879609645f98255d9b6115a4aa1646224792e2c109560d9c5f93c2fd82631de6727)
(k 8 12 0x4a448e1345129326664ec64c7c9ea8b4784d4c4665a2af1d51e1349252554b0b2460ab63216b455549ea674788cfc6b95a314c1212c9458a527a92d5d3f47d2a3249fb152d2631d266aba3f254084ab051e10ac532432512bd10a5aa5460889648c14a8855e9cc3055a5a97a25cc14fd8a811922257a8fa28c90979eab4811128e94a224c156a2e532119a35d7a17a896a890b24c1408d7306524fc64c851ea9)))
(br 65
(k 7 13 0x25aa52223c8c14e93348a044cd9a3364e7710f2b15e0cdafa5e1dcd72b89b31a948d458ad15a4d8ee4963ec50f6c940c8466881608992052e448892b4c64390512386b345cb54f6a925ea587b48e4e52c873368a12f474bca9a570921b272d9195a92f51cad4ac91cf49ec746690e97c444b99b19998574642268b09155ab8c125d5a8c8c944d2c56a56851931f90af4529924cd2b3d90ee5)
(br 77
(k 7 10 0x19f51d3f3949fa922933f869cb6308b90a1a04e8b9589d4368e4863e173211330d9fd4c9f90e7283da043e204a951c54a433fa987909988aa4484694ba04408672959277394c73304e4595322c81908772961a72864cad0d18a81394f673)
(br 69
(k 8 14 0x11121d7713d90cec3154960ad2a6cac96a734724284c7c8f90f3f3946baee72860a422f6ef574fce5a9852ddd3f39547478d74ecaf43087aba3e4ad119f87908984a22bd2a462a4f0d24949434fe48d8c668ae438af24e5760857864abe425721d4a23b2713f9092123e3a1fabc5ca568ea1cf64fc3b972af17b2727e93a72124b9648d58e9ec869724ea1c46242c91459f8bf25d8c1ed8a8749cc72314a3248527ecd5e862a84c9959ca1e4c927aa290e58af4a290b0d39492324b910264852b24ae43d0c326863256929b3b4aeae2b444b267e3363e72d4c4b8ca2959a3357742593239085721d2273)
(k 8 12 0xbd434e5256728e51b8794396c5a93f49d7a4fd5255d27869cb630e55295f396a649c879590d39486a95313b866953014ac4f6c2c93967e304a9ddd4d4bc2757b2719295cfc4e902e531ccc5f8952c6a99f91d274d53b93355d1f0b72b21a58d5240cfc62a3a6a8a92d49d649dc6655c5acfc6ba4e5b2c6aba4f3331c8c449274fe622149d2a88f2251d28b19ae91d4b91d07f8493a223336a909a2cac2d68b211825ec352a4ac3c912950f3214092158c9fccdca73))))))
(br 87
(br 116
(k 0 0 0x0)
(br 73
(k 8 15 0x1731318691da49ca514e5b9c9d1f0c1295ae5de9e2054921aa4d149d4a64e72ccc8690d91886b471e1a327ab8c5439ca4f27a9c85e9a273a1a76262a6c86962549292a5727a83162739988361d0e4ec62a1a9711d99a1e9e18a978f94903f39d0d3b0774b27b3310d569a25724a9710647a1eae35cad72d4c1da1a4051e4e5012b52e43490b145697f629ac8f25a1c57a86afd0e335051b248c3486c8e4f3f112314be604a2cec4a54590d0c4f61aa1a77572874f6b94918260696ab8ad256b70d098c868a1a4d186dcc868af239391d35c8fca4a9292bd2af0d4b83297f2cab44b9c49504b90a1abf242868a24b9ad0e54dca8b)
(br 65
(k 7 12 0xfd2f07e3b2be8b12b23c9c90923938d743486c9e5e7714f1f90d97a5c2743f4089b4694ae52464b5ca1af57396a64cd5747c66c9c90a4f5f31e48756918d199cbc94b94ee57e567b242688a54351657cce31e4f22c90cae4e204a5242c93442261acd3b866a9a811828d295ca6f19a5dce5998bfa249e314d112a4f396a6484e511272b346696ad106d56af4ee12acd2bed119a68d5ca6a63273965687)
(br 77
(k 5 8 0xd74bce512ea993f55c97394f654cb7cfce519ccc435823392e57dca394f673)
(k 8 14 0xe554c4e8bf394be92851389dc17ceeabcfc689427290d39443aae72db447d6c9a18abd14ad111ee5388e5929535c90c26a4a64c8fd1957396a623cc59f8cc68886cfc62e7ec947454a1c2fe7e970ef571432739486484e5142ab9cb5310d8090d43aaf3f19ccc24e8f5e8a140895b5c47a1da224353729ccab8baa7a5e3b8814b9ca19462b5c97102e537844c852f53c649dc970ad90d5c68b94ae2043b438629bc479ec628c53b84a9b4d62fd1f2a6949deee8723a970952b8955c8d12f868c34ee47d5c3892a1230d408c52568a526522b57212d1f272a6345729491e3146611b9646264951425f04cc86864865ed714a5e8cd259dc868b9474ad35e429728a5286db18c591c9c529b20e2c53448e358a13ba1c3464211f21b48c5a2b94e68b)))))
(br 95
(br 69
(k 7 10 0x12d1736917ad927e86d147f12e25c86d1c964b448a8f3f439114e51f1115ed1c54cfcc7530ea25ca637886d4d0e25c56d1ca3cbc4bcfcc74304b339633b8b92b4549025cd1d0e21a4b17c86a42874b88eaf44892a84a0aa193c8c68a1a4244b898a1d0225d2394c8493c355a4b490ca56293)
(k 8 12 0x10f1f14a43c9c86cfc218fe4ad0d1233f438634bc8c4385348e429c8549224e70e8710e979fd4c4364e2a491a445cc7458d4a2571128aa59fd9c86c9d0e01e5ed3c43552874bccce9152868b392f1f21a68a734712ea3cfc68a1a52e424a5219f94ea61534725c9f92d4fea647a1e862944348131b5c14b0d35c6731d1c548812a4f697063b394d9597722295d1e7e172d1142810f97510295d7c86a5747222a3cfea687999d29b292194915692d1fca11aaa529293ad5a214a409534751f214a92d2b450a048494a5ad14569094896a5252f290b142a3d7a4955127e950919f87996a845268a2926d608aca934717b2796a961a93))
(k 8 13 0x254a524235aa4e517a07ebd1d8ee7292c2746b5e9ca31a1c4955a525092669ea1ca4a4ab121286d2c56a9f213957a9325aa292f8692f48c91ae64254d2f729ec7294a4945268e97cb452953213957a21aa509390ab449aa5822970d14352c844c90ee55ca2c4b90d5292b25e9583fa2c3fa5481909caa51261bd0624e4aa960890b0492a564348f90a9592534a515272b04c5589214c44baa439a54a1b956a9b))))))
(br 116
(k 0 0 0x0)
(br 114
(br 81
(k 7 13 0x15f214949fa7a5393f5bc644a525a1d9c4e61a246c98cd6c265295b94a5883f9d42152d8ca6442ca5932b3b45057a5a88525647af4ed8c9212af0d2569fc6592224295925b19276a0c64d7d5f4f1927692527a5465a5b8972ca5391edd5ec644fca764c34ed5c94b45027f1995ae4a764840cac25cd6b95e847d3c5ecac88bb58b1d0d1314689295ba6e4a2524754164b74649214d92153b46573b)
(br 77
(k 7 12 0x3044454eb515baaa5b2516b2b1826a8d75a8d79ea56a513e53866ca4d149942374d15a9434ce5a1a4a11a2b517299cb656b1252908b992999d3c29d7341d6c5c95ea2d0e1a20caba4d114b4af296a7c7420d3250c99d3e52b98c94f29a6e8a1d2e53670ea50e529f12e34529a1a2e4a1a33b085485ba4e65a15e998c9cc6e9822846e9cf373310a57a5a50a0e56b7182ed)
(k 8 13 0x1452863292af440ac4af16d276320ee46542bd92a5c8288692968adca535c689aeafa1a0c465255e962306864355e8f14a908d116a4cdba56d3cd71a343868cd2524f945475babd28a86a3ab78c9194345897add92a9c35e322bd92ed092a84a95e8bd4657246418d296494a8314f64a4a29ec98ca3ca98a121ac9a18c5346464a5072b15564972ed5794348ca48b9579492bc96c9e5683232ed5b95f0b14b85caf6364651e6311525e56868a94352b31d4c325ba2c6be1625cd6f430916ea1b53238b92c52e73232868d73b52e9308123592529da2e4c6215115ba0d4e16ca50c6a714a648c953a0c1bce68f12364bb53e8b)))
(br 113
(br 147
(br 90
(k 8 14 0x58a3c264fe254b13d90626526bf246a5932b716e31962a71315389cadc609252e947324f2a7978772dc2f5421dd327b1329c8bd1be5620e8e631aa5ea4c3064b3b5f83acb423cea29cc19dc9562495392732912b92864cb6033b192752569951a9441959294c623ca34bca3af441a5eb72763188397a944e64a344a195a3e34662b196892a44a284a98c83609a301157868c1928838f89198d1c4796e4cab69629f4727331918d1254a5af682af11a488a15185c662a364846afc3aa8d4a2bca34cae4468ea96925588c14c92d5049faa74d1a3292656e2a7251830d19258cc54e404dd2e45b94ad1125af8833ab25465d55f1ba928d74b0a5809295b9332f4858e9b)
(br 145
(k 8 12 0x951aca4aa6a5a9ebf13a4c94548dc4609ae52d6e5658e2da5c57b455446ad257f47095538a1488a3afd4ac916e244a55fab25652aad0c9ae8bd2c264b749c992d5a28c72beadafd592eab196a6b3110e5b93f22d7e2b547538c151cad578bf35ca3abc2f6e2a3993cf1823755a50593b517ab1ba8d75cd710bd868a2af64347b087712250a2cb2cfc4857a50dec5c54752ef62b67eb70ee57d3fbd8b145a9c434d5a38c14855aafbf8af24464ab49892a29495418d1a95921f49150af6733d)
(br 110
(br 77
(k 5 9 0x6495f2949953b1c4c54a18c6f64ab428d92b12ce35496b2662b920256a9a94932b7)
(k 8 13 0x2a4ad13aa29ac338f22c5227b0a554826a94994893a830875488328e549ed228f26280898a965621d5a264d618c6f418a52a4f67f0995c837ac5222c4a943a2c5295a4053d14b0914a2957a4ca451e1ec911cc48af44d55a99438a121c99142bd45b1c5681d98ead13b013032b439092e4a514a7f2567914a8541895a1d293d843a8499133732564c9bc43a0ce6b7073648509e43ca1420d7e9d5292113b2b25a90cc4909433d5c854916bf0fed125a2a516bd4388b18c99222b148a9c648bf09d5fcec7512b5fa6420ca2a165a4c52b54af54a4f498af53b0852ccaca2a524fc9695c969ed7a4ca0c2165a750b637ab5721475ea0c4c9630114a4b4a95ecac5292d5eab50e264b121abd14a3a8995c95a589bc1d5720aaa95e95c1b94a3c9ec5ea1d22a3))
(br 80
(k 7 11 0x253451ab3d27b150af6a94b0d26aa289110ec1869454357b4b21a8a8a54557a1470d0bf5ecf4acc56be57d0d2f696c9043b054a15ea6adcc0a9abf2e5aa16f2b1ab3d8a93535494adc21d8ea52c55a11f3d0fe63a1cb917e1e4c1c4a765ca957b2d0c95691f11e52cf57b41)
(br 100
(br 175
(k 7 15 0x4895ab105d529628b0fa4ea124245691e5261a3ea62a5102b93f89d97a3a9fcb10fa86aa4f623c5eaa516122bd18c52b5c529dd06bf13a16cbf9e88d2f4f24a8912b5622249109aa897f3d4bc48ac49617a790b641cbc952b8bd21a79254b13da9c5692a2b41d4f33d08e3dcbd8e18e792c42d9624b0e67b53a6c9e896cf6ce2f52b4f45295c569bd1e2f4389529b868b915a529d496af662a3)
(k 8 12 0x1a722a6a90926d2a1bd4731dc4516ca4e6a615aa52e49bc186bab456ae6e2753162feea808a3958c728e7b3b14e4a841b453127b515293154572bd21a8a8a92942fe1a8ae0cea5153d13b0d456e217362d755264aa5173159d9212a49d1529125e4954651d7ea5146b95eda49d89a2962a4b426e5a7512d9e89b92ced5a47cb909a33cf57b4118e868ad05751a0cea4f50db897528c9ed267623c52926bf126b713d52a8d7b4b))
(br 95
(k 8 13 0x63126c7276639fd4552b046b93143931222955792b4ed4ad51465b92921d4a58ae4579724f6a28894d5966224d4525562bd0b15685698d2d09352c35824957221aaf2ce98a42ad15e45b5c9e916495469129a98931bda7ea9d1daa07e5ba5ed724a52ab4256fa529255bd8c5864a5a551869252a72d989314367b475ed2c9288fc9456cec92ae54a29549454516c22458e51e97251261e56e52931a3cf57b410d2928636a9724c498ce57a43448b55022025ca94b114a4e946d515298922495499593152672bd888a318c5ca347b13a18d5a8724a98891a892588af420caf5165a2bd2d6a8ad5c9390799ca57312457aa50ad2964ab1be8af29cad28c3192d608a95ca9496ac6b224aa506352c34255462bd163d90ed526286931436ea58531a58bfcb498ce498d155d9eaf68f5f)
(k 6 9 0xa30d557b045ccad2892921cd62b50ab70b73655ac71ae5b9622b54ab90a92bc1ae8e878685cabce631d12bd)))))))
(br 92
(br 138
(k 8 13 0x10e3595955dae56542276a4afc9db26be57d57b493b2d2bf27676a1c9da8e5a61cb727f6725ad722256b24d1aacac9095f354abd36b24ac5fcfe8a1aa4eb249927cbd9dc6450a32324b51aea197896cecbd15a5e9ac5697a8b5f8d72dc9f14a9726d2a55c64af64225b5f2d49fafc64a5d474325667e764ed2a50d4635488a96b213f3b1aea6d6491d165e12a8d282c912a90a5c90ad6ae1a29514abf282c92d69f2518796963a189f0a1bdafcbd93b2852ec9959751af452d359918b4d8c6493f3b2769193f5917f459795f2765f4a14fcb44aebe28e76c9ab8bf25b599f89fafc97b246bc8e9f3d)
(br 159
(k 8 12 0x12b486635514ab2cf4465924a57f45121988a98c931a49554a41d67719a69551f45fa3451b754da28aac8491d1491b04a99eb54a6992569476e95747c4fd3cb4aab3b5acd4aaa8a325b339909516c64d92b9d8631469db2440a4298a0c5faae20531539d5aa47cc913e57cac959934509f3263295cec28eeaa1cc56a555494f43192195a7b59175b8cc495ced5b2d0634b8735b8734ed4e4b54657bb49e965193559086aaca63dae5a14e3267b21a78a59d9474c4ed25a6e8d516f2d27ab3c65064a6be91dac9889f909345555f98a524853d8cd468abd)
(br 144
(k 8 13 0x53eaabea34a39598faae5557f4d2aa5368e4eeae28523a7cf4959ae3037116598d353ba394551d3babcb455d475393620c9d9d54629e751473b6492b535295b86d58854b1d3edd2aa555352153b6e89dafe4a21c58d1c5899357162d710e6aa3f3156497cee5aad25a08ba3cf6ee2579f2aa92cbc556562c39f9296117e4d2cb6b9ed1e8a25a57aa3479d8d54944ad6e64c7c4955545854e7e5a1bb55a892d57d1e62214a3a62d51756ed349893f452aa64c942a458a9c91a7d162dc9fa8853afd5f3da7af4146a726cea252a7468bf28cf618cc0ced921429db1d3e4d532b5)
(br 141
(k 7 15 0x15f6497ac727ca7adca285b20c9898c7b539455b95e31d354f94728ab728a9ab1cd6324dd2f4ed27cbc5e92e2dc972ce77419473546f458a3d8c5f202a3cec4bd3cf6bf122968a160896ab48d2858e2b49126a992957e09f9dcb4489ab455ea1c3b68a374ad2149d96ac45e8975792d4956e2d53e95)
(br 150
(br 172
(k 6 10 0x9f0e292a94ed2a2ad2561d444a0cad6a8ad63850b55aea90eab2a46448875283aa8ca72ddba112b156a1447dae55e5657d3b52897569dac111a284ea28ea329d923454b25ec74f8a3529dab5)
(br 157
(k 7 12 0x12e6ba946aa046baaa374bd4fc4414aa3ba97e31cad9e8c7a5b24ed0a327cad6396fb38c92b49f539af2f14629c4ba8cbe70c5e9cca352d8e29525346c6162c727c5f96b2b56d1c5195e1eca1947aaa8c9f2bf0e28ca395a76cf450ac44fcbebe15b550c65192b43a952e466975716a9a95f40456cf54b29)
(k 8 13 0xea42b249f10e21c7592a94ed2ce5fa9657d46d52563f85b2ab1f6395f519291625b18e51c7c852beaead28eb48fe20ca1b689724697da45792f576a88725c92b049d24b635289d324848fe8d16d368c11c4fe5046aa1eae9756b5c6b8c73a90e27dba50c9ea975733f2f27aa6d1daa50d4912591a9635e875f2e295919c495350ee7572aa588bf958a18c92313eb19ed1d7a354a5146c95a92b76d14639652b451b54b5b88b3b569a12c4f86d5f95f45152528dd32a8c43b1d7a4f491afc2fdaa296bf27a58a7caf5ed145f8b1afe8e51d63a5b1c355251bb19a386aa9e5651d19a1a8c4aeceb5af8d550dda14b8d12e50b1c31d7a2fe9a92875baa8c64ad63f31)))
(k 6 10 0x1670c22aafd4b5354510a2fe3e294bf94cf45fa3eed2568fa962bca6c7d7e515925154b91b546a8d5a5a7a52e464ec28d4b3d2774b6496315f5f15f4f13ba5d1d7f25))))))
(br 87
(br 94
(br 70
(k 6 9 0x18106d8fdb515282959478d94128f3d9088329e7f4f0892d46bcb64a0fa47c854b8c890a5a7d18295243199e92d28e49afcc186d144653f2328dcb68f3b)
(k 8 12 0x15f0c69323e97a2c2586ba54c6770a945a9c52a1a8aa4225431a4c8bc387553a1c3192d4fc44a4b21989392829ec869e4b431a5458a9c90d6caaa5a8dc94eda289698cbda7e9328e77470c60c71f49887282931264598e9e21c932ab473b67628c96a43259894b58c9ca3e9ed3c6ba8f3b14f318292d2ae4b68e76ced318c9e4ab96e2567e908634ac3ea9c9cd1d7e4e51f2af3d829230c618e0b390b6b1cb45fa33216b8a7d2c92c8d0546ca3cb48ccfc9e9223e95a27d13219888728f4b4bd210d760a54319262250ebf26296c144f68e4f6ae9fc668a8312b418b7486ae4954e4e521a382165b0d162448632dd2b254668a46c4e5a2b714668d1c3ca9e6229433921b489f51d1e76b5))
(br 96
(k 8 12 0x2732527a4e5156ba8f2b24a9eca445a7f2f22a9ea424d52146d3fa79494d6125251511a52c950d3b68b2327a47cad2964a25cd75161a769393b64653d0d243455ad2cb492912b529635fb695f4f54dac947525152b44e64a1b5699ea94ed8498f14a58cac4b9433d9d93d51c92a9495ad4ed25e5bc368b2d0c65a925b792b9d93f454b54c88d2956e435db4111a29a9ecfd15434a593fa3a56b5a295746d2d0e73f1af1514e95ad67719)
(k 8 17 0x12d524369232346c9ca134b0c73b29690a6228e764e68b2f12198a125de771f0811e4da21c8b488912375512b4b908a5e1e8b4f28a21a3c98c80a2a934b88b1026324d4f3f2424188324c9e264874593123f3b9f94b27f05a99554b55f0d73b53657470634b8232450e515314ae8e47c1d63f0523e9fa370d45532d9122b1262a29624255aed2622549e3b91f4c67e4c5459694f4c6462af458c89d234284979de0aa689194b55aeb712fb688153a564bc3ac85224bd2314d90d545bd2e9e1f43aa8435a4499a297720aa70ae23d274723292d5e764c418daa9712631a9c9593127f3b6ad1c90a5aed5fad44a9224c5064154f9190953ca7a55428c83c9254c65b05589152dc95cfc4167e2a74729e5a25ea79ccc44d4932954e1dd5f52eae29ca3a3ced6ad1)))
(br 77
(br 107
(k 7 13 0x28e4eb244b50d64aa4469b20964fcb53945496a2ad925a8aa3e7f25b2164ab44bebe4568245453b54978afa5d0e496764f652a5968a727632c113a60890b255ab125a4b75e356e64192da5890c169e484b3a324f27d53a38489de3eb7)
(br 152
(k 7 12 0x375192421ec75519212a54eb512d529324b53e2dd2d1ba96a85b20f31b4856a132b576b1c494ed9d9214b60a0c63adc4929db3b25a90c171648420c1488dc48ca364fd4720ceeea2b45a9d44fc150614e6324b054ee92434b6ab496ad42d58e9f0963da8c92a92414a3968c788a9ebec91921e54e20b2d2456e28d625451f0f258c6c27ebea39054fd4f2d10d968a392ce56ad1)
(k 8 15 0x77c6c64ce53518288cb4638eb2516a60ca45195223e4f4c643892d7d3ead142a9638dd3b4b88d24ab4494a5ad504182b256e344ad588afb24a160c243749920aa5192ed5491925eafc94a5d2492a94993b56a0c72520a1750ea5242ed5695f2efc32ee32519af94730787874fc4fd47c38c93b45a92c8707ebe0f2b5238569647b4bc6caf90e2392f6316a25ea5638ee768c19f86496a5b498c12d4f673538a911f64ab492ac46494eb5518a394eb50b53b8b5a383491d4ec924a5388dad4ad238bfc953da5b1d3f3b)))
(br 82
(br 157
(br 81
(k 6 10 0x25c47c2fa4b2d63ab427cad225923250568ac4378f625c8fa57474fc95cb5ba25c776aafc649294fdba1dd7ebd2ee0af25ab92e4ae8eb5)
(br 79
(k 6 10 0x792a429c979284968ac4538864ba7e25d2629cf625ce6c720a9798e49592b520a4567a4b53d20a6323896c9696bd)
(br 83
(k 8 15 0xcc1da5cb3afc92897958c1848c74ae724ae2a4567e5b24a4d62a306537b058cac3ec95294c6be4565ea3a7f6325a1f64a2c66276c6c8292b5f85917f111dd2e089649e4c11c3c38972d6ae97a8f2d16a4b5823cc5464a5a4af863769e4968e344b1abc2460cfcb6424914fc4a9a48aaf6f60b15a96c5a982978d98c42a0a4b4b15095f4bcbb891256be4968e630956093a7b6484e8f32f20305236b15a8b531c6e96a22259608b5a398c574b9cc96896b24910dda3a7e46d3997b1c46e5eb52d8b51d46ea457e2c50524b473b52e93)
(k 8 14 0x296931276715a808b3a452616c6ee1cf6870ad457365ee564fc3752595e1cf618c6d4fced49a5c6e92b4fc632b9263741f4383b4fc88a7e9325a634bd1c3e9ba349252fd8222b3da29da26256afcfe0f282ab50e2fc46a7aad4b82c6be123475fa3c488b68708f92a5cf6374ed2362feaa9123ec920a47d224b4eb470bf92ce52657c82962930f258a5c6ea5a8739b1caea0a2764a5e8afc958e18d054b87f1ec5fb1c9315f60a5e2a1ec87126b796fd5ac6a5afcb7a72b1a964aca5a1eaea3a5e5ad7))))
(br 152
(k 8 12 0xb71ba7917a872c41dd2253d1f2752612c4f1dd06bf094c7d7e47cc9828b12fe4a2be4cafdaa76c24638a731ce61472b4389710f434aec652d4314f2b6b8a318e5fd7c92c145f96b88883374b397e65518792a67abda385ac146aa1c63ace35d6e1f546bd8f8aaaf5db2d11fa398e1ec2da0d6e4ad4e1a30516e5faf4be264bd25a6492d2d57b8b3992917f1fbb859d7b2b20a5ec7ca29b329b189f29c5ea7ab7a7cfc4f5925a9255f8c910d64d7cea4b50e355324b60a14baf947251475f8b751cb4625555f8636487d50cf4546be9686192c157b39)
(br 162
(k 8 15 0xc72d4bbafca8a5e25ac14a82265ac9202b5374ed589394b57f5f1064b58e4e5411256ba5641cb5824b493142d5374ed5fa1c5f91192a2a6c92d15f9ec5582768c117ea35a9d4969625252d5f96e3256b050bf6e8d545582435015aa64969b2404b56a8b54958329060a565e22e4a94a5628276a932f4a5258d8a4c6d434ac60c94609433d9c8711131127a5ab049e982a19693d21a9ecbd291832d21a96cae7ebd)
(k 8 15 0x1594946ecf4ed24aa72a447d2d2855a25552c914225c4ba554ec127a14653ab65a234ba8ea41495afb2496b064a76ac49e98e27aad1b46aa0d0e50c56cb4c7354c1948ed4cadc9293f6e91f4acc61231f354c14c8dd94856cb4419223b89149b7431a56d5439dabf2ba9a82f63e95afe1a0febf23f0d24650af67a324bd1475eafe4a4949d0f3298285ea84af97a4ad1fd189eab4bd52f12654a4aea97a975fb7b0495aa288871225920dcafdbc50e258218daa791425b9254bb645e90e9d15fa38bf8f97397925142871d45fca526414a1142a70ea97458bd47c4fcbd07631aa3a95712e5fcac60aa28724a75af8d982d665a17e526b33d55cb1ab24b6bf431494f4a76097a18d7e25cc9abcaca1a574f1922c6bd4f8835b905638bd5fcbe2ad7))))
(br 107
(br 138
(k 7 11 0xb72f445ab4489256396e9d2e641a9c5e9069f041a85824ec9da8aa7274bba857a20b955fc96cf44ed925ea355a49456cac5e927435bd5c22d7e4f57a4e864afc349aa2551a975684e8f2246c14ab24348fa48e8abd5384ad254bd92ad28a9eaf53f5f12a04ec8d3e2433d4bb255a48d2b08e4189d1424391a7d7a126ad2757e13f2f2472b50d6f4f)
(br 156
(k 8 11 0x3241747d5f8795ba8464aa43f94e5494d5ba0a2fcb786a545b92558895addaa2dcc186a744e89d28e91a7c45a9cf227491925a5a7c4a8faa7648a724a91a7d0628a1c64aa90e24aa749e87192ac57e24694c14918bf3ea9a58cf498a3f2d50af49aa1a24b5f4bc6aa0b4f2be82d5c57d164153fab259250c64857a9db2492c14a1bf8bf5ecab92e930bf5e925a3a2ea62f49697ac91aa9717b051aa82a867aad)
(br 150
(br 86
(k 7 12 0x49449d4c5ea1a2c5b28d0d192a433d0734387f18d262f51624d3d2352f1f292a198d366569d858a3ca727f8648f262349720a46a7cd620a4b18e50cf46392e8d3985064b4b50c5ecad175f32a2f4d9468c79ecbc64aaa6a93d4f96e4149762c68dd4b894b4f6f294d7c95d26da256a3d7c97b184b98e765d425aa646c945064b3d1626092bb5d26b357)
(k 8 12 0x68a849292568ac454849ac60a8d17e4f89f5b8a986a546496229c82ade1a9d10e22d7e18d522564f487ab9254f52121e8e97b054e1823fa8443aa482a756ed507f508712553a5d495163254f83fa84aa284d214253d1d4313f4b3e8538a132b1c23abe5b53d18d5c51cfac0947b6da4a5a3e7fb194949449587918b1a1941a5d7c4f6daad8b13664a304b128693571421690e494834f4964f6d347a286544445a97530cb3d1625f9431f13a639052474b4f90553d7e625bcb1aa35f2baa5d5ca8d1e76bd))
(k 7 11 0x14264adca72924f64a4f63e94ac498b546a84b262a5c7d4915f64d5e4aad0b14a84ab0491aa41f592a7142b76a89f29ca1a8429ce222d1250cc4d528261d4e588c94fc944f883324a2afcfa27d2a1aa793044aa2d433d5e96d49453e4b7f24a415254992545d4c91a4a6acf55b21))))
(br 132
(br 96
(k 5 7 0x1632512d07396ac55ac710e76adc43848c552a4e9da0d2c924d5aa7)
(k 8 17 0x954f49292a9120a7d24a9f13149522a30e6318979d84b9273b2ae90cb54e51c2fa769729c4b8ea9d9cd46ad24a988dd4e921509a245490a7a23e4a731f4ed24a988692867a9f20a995689e9a491a444f5ba9f264ed54b1c4e89d254a1096519259eab59224ac9468a34989d37532515da20aa928482ab44ed4e2355ad51b26ea6464bb4fa20aad09653b54ed438d924c3ba5451a746e93d2860a0dea324e76c911f829b28a94729daa9948afc4e8dd3469a376524c84f52a5b557a39254fa725693d41c1441d3450ca4993e8508c956c154d15b29264e61254ab245692a94b548fa9a23652d13b5224ac47d5ac73b4d90915692b4b5524b52ad511a5088d4892ad143adc4a8b8c948527a956488d1f5a250d3d10a6c8a71f5932511a31d926c885364fa27c8d3650f2d5689f2fddab1))
(k 8 13 0x284b52768f89d9dece494b12a2d5438611dd2ebf14b6aa4a76adc5b8c95f90e58a9c92a7caa8bac7d0d4f46e9ab553b6a22f56517ed51aaedae965106af9773757ebd2beaad268a374d56ccfc6a8b114251af5924f5551ab0d49421daa3a94792af57e29d0d17b253b56a0a16393ebd1475ec960b3916a4ec935f93b28453ad4b76a893224a12e682ced9224c496a74728e8715a92932c71aa3267a92adc63a7c6e830c14e29286121d064ca8d7b21))))))))
(br 118
(br 81
(br 132
(k 7 12 0x12b464a125c5c942cd256274ea2a5225692b4046ca44ad8c875256264ea9727a8d96a0ac70934889f5c91f0e6abcaea624e8a24d1e23e0a25c41a3a8913e639729996849a8a73282b923d42c522a51cad8f97d123419589947e0a57c8327d050b1d7c8795a5e5a12ac727482a83618c8a3a0c629072b244ad50af44c850a6572a28bd295022645ca063a27495ae60241897172a524d5abf)
(br 142
(k 8 13 0x12d2e46e96a1dd2eb112e54a3454a4c468ee4fd4e4ac95e9cab9bd2e4f8b914e55d1f4bac48d12e9327ee2630b5274a56c92229c5fadc9f2957225a8ccfca52e323549d45f8ee2d52e4452212ea524c9f5486f26c4ba7c4ae222fe62a55c8c52d4639731958d7c5b94a4fcdd1126e931aaad41e4b525d732d6a8892b454b746ea349693697638b9668a94b58a8718a12f31444b90d99fd557e4446cc5498ccdba4553321a50d8f212929ece6462e5331aa66ce63218ac71b266a042d632d52741b57e27d6a445394bae65a99)
(br 87
(k 6 9 0x4cc04488d66327c50972b7142318bf2445ba0cf64f9dc48a2a26491369121326d31926264a10d70120cf6a7142568d53154e27d014147919aa13b8bd47866a850687)
(k 8 13 0x31ca117f2518b210ea41891638a14ec6490a5a46450c7d2d9fc045a92a8096212a8c9d48327d322049d508c52dc62ac45889d4a91e50af5222d448adc224a75f96e4ad6a992c5373118a4b45498b2117f0108f9697f11a28992d48093a48c445eb6462ac662a5232988b5a38b519a5ac665648c66c65224451f808b55685fd3c48a9f232b22fe2252453922a18ccac9197f3517a57c993a8bd488974fcc62a1b227ec64c6469715f5ea22444bd3aa0256afc52d0e4f8754cad6724fc50cc44c6332b0bd6e96a5f8bf50c5498a8f23998b546448cb598d5498ce44b99f0a14bb345acf662264bf1532fd6e1b5325292eb225d31a2cac5f99b0123225697b1897398cd43a7e5ab9))))
(br 77
(br 153
(br 95
(k 7 9 0x98d7d2f142871ec2c8591ef6e54d1da7a5eb70ce86919aa8c9b18d50d998a1c9dadc5494a978ed9c3194a354f63548306a10d723b2625291d5cdbd0e20d0d0b2a69078b1312c92b6f21a4cd4d6f470d252899438a53d926c7)
(k 8 15 0x8126421642ad0bab10636ea5c894c44b642286622373164ad44c6365491950562cd172556762d5ae172b54646ca35050774c91a4994a568691dd721faf83aad48d294262c9af8b92965e4b069549ec52a1d2e295595145a97331a5b1c43a1a2457219a73378a5534c1121398be4ecf66f10a6096ee651c9514260dcc5f1ed0659d31277574bc609723369a16e625919a5c9b464a5a954b8d72b44c6329694c968ad4e50d0faa64321a83a5adc6097218c933795f414438c1af90c6096e276bcb6304b9a5873305af1ed069f19a448b5988cdcc498a974f5b8630e64aadc989ae324975f20a6496f4f4b86498cb71ae891ab1524b4d16ec1ab86099c4192da5ade8eaf))
(br 73
(k 7 10 0xc95bc3358f5f063d4ebf5b16e2253164d3c538a7dccb6224b514e52b348d9524e56ac7af8de18e5b15f53d8d7f3b1aa86955c38de326be25b015f8c94b5090b7ab19a5a96e7318e64c6ee62d419d7c6f14e83272bfb1cbc53463dcd532d8de2dd071f)
(br 65
(k 7 13 0xd72dc969428710f2b28b2f1aa97d3c97e7c16d0e95a3f6f272a08875365eafc6c4b4a1668c98494d578d532432addaf4b0d72ef6f2fe5165b5fa58c1a7850b35091925ab5e5e1ce578315e8ea9a32486ad66228f310ca6cd148115e9d968c1848c12dc5bcae2a35c98a6b6757c9ca629ed3c6b8875bcbe3763192296b7112c925a57b04f2262c911280ad59a3352a47e0a4b498d2c5bcad7f53)
(br 169
(k 7 13 0x579633123695b04446629da6a52e728aad49e92add16a849252e6b2262c9112b5669313767a4acb4a5a5a8fc14a5a56a3892d2d479c858d1e2abf06f8d86691f5b9bc5bd791f25b750c6829b549a585396f3b16f4d2aed38de634152e28f2d5f86bcad4b46c6f0cea5a364b1926ba7ebe531bad7b0e31d2e1332d3746e95f5a9e67a46c2d91a2dd2f2d2843794ab5668c712eb54a92547e0a73)
(k 8 12 0x6499c5cb1c438b56394e29ca5af8cc3383b53919263391932d63d2c3556a5693e6f11b5a8b1325ae3043696a69095969354e2af3b32f1b57a5c639b24c55e4ac85849194ad474be5a0cf478aafc6e9ae2654e0f8d71dca72d88d2952e0c2990da4c96c638da975b8a6adc6ea9c5b95e973d8a12b4a6932516561332f19b1fad8b99d8c1484a6a0b5725b87a3adcde1825b12f5b9bd3e304b8adc19d7c6491a53475335055ba5c6a86d1aa979e427cf48fb35055b8cd4f9bec673)))))
(br 73
(br 87
(k 8 14 0x58cc435a249099b2319290c1444a1a8c9e482a468d27a96a9e48c89a184f5928cd7c5ed3e668fa0c0f2c5254b62f52d41506b713d3e8cd4490506b48cf43c9941086b9f9053ca258a435532a6b9cec4e9032331e0bd41afccd7e112bf56a5c1925fddca2a2b87a18b1163312c25156254c851918b119191917e8cddd5b1ae892c28dcc45fa967624ac9464b9cec6497f430e6193778dc8e9e58d232c6c389c6a8b1b26463f25a91aa647553cb94554f0f5f090d7d92326aa356325865a2fd4533647779f8b996a3255b8c9314865a4b6477710691e9e3ea71b2828f248d2e48c9119ad9418994048091281203451629d2ee80c357e8723e50d3361cada9b732d86294f3f1af3b19a6bccebe1acb1cec4b6ee5bc7c62ccd2f57)
(br 79
(k 6 9 0x1ae848d74260a244c6c924216331488638e94a4851b84b142c68a29ca18d83bac50235d3acd21a478b14e8952859a285225294346e12bd)
(br 95
(k 7 12 0x9724a96a42a2a9c9d1b24c9d421d3a8313350c044c91226463a7eb12748aab4fa40412cad32a2a53a649ca2a12d156395131e8a12cad408654eac50f1d23a538b12b444b1e8a2c4a12b50220d394ec24476422771d888c7848b1cfc6acec4ccce02a5)
(br 83
(k 8 14 0x9e9aec639cfc8da124f6c64667e425216e8cd59d12314b552cec96a4a0d6c990d0c6ea9e8a909454a5af8cc86a3e35ccd9d909244e63350e35d4519b1b1123dc7c425ba46d1d3dceee6324cd142d72426691b84da46496a425bb3d23642531c3931af92c6e8968da19872be39b34668e691a996c5165e27ed54b4bbb171b9d856ad23be2c8f9ac8ca235b399114f497c7c4659a3ca368f9cc326374f242848c9474a58dceee614c5aa133d2329e97440a1252ac496a7e4652d6aa8a4648d8db348ca1a1ac738d9e6c62368494ab11256491b96b3435c73649ba3265a79416a69719a3591f11f668cd97d8c48636334b7432598b1738dd3c48d8c4621b2f50dae1b4a91525e93c5b43a0c44672968c525ea1b1e422c488a4291988c931448ac63a4c5215291d50444a5a58cc4b19aa8dc649894296c859b23)
(k 8 15 0x2323bb545091262a049d29462a8243522a92b4224a12a50254ce62a61a266a14eaf43d93b449154cc7d2249523e3218b39828d90ef2f47caf92c48d8c4ba1e46246d711e4aa757a25aa6913572474112acd1ba9127643c743892a375130954835a544f4338ea8943c744458a915a8a920246cb42651eb507380c146c8b190c8d4ac723a4e86bd6c6aa365a69f431156accc62e7e978a12b686246a78707384a9a3ddccb61ba5095b091ba56c752e4348710e66c6d06b7)))))
(br 65
(k 7 11 0xd2c91828104b60a945295a8d14a9719abf109a1848c6ec629ca520a97ebc436b94758c52d0ce6b7212668c96b8a539a7c289ae18b05348a923cea27e756a9053354a1451a0c16494aa735c40a5cc6325055b886a374b20b4348d3eaf)
(br 145
(k 8 11 0x992b412eee46d3fb184ac750eb10b18e99a4ae62a51226691147c6692ec62e4e643a9c588f62745893a994399a4b4bb97c6394f631394751a4c532875cafc1192da386b142a715a9739931172cd12dc3a8ec543a7c5debe26377ad8c9145476862feb64b2627b3b94511ab911d5157f7743831a2258e734527aa1c7418d93310d6526873f19296c7d4e2e63320a8f1924f9ac5c99a324bf988b94e68a4719a3566247d5ba2a9c4c572234bfa2a1e8eaf)
(br 57
(k 7 12 0x5bd6c5c95a2958e4f9bcab919978a79f9058f91921c9f3584febca625f1918e1a4d95b93faf2af8795a5ccb94e298c729cbea7e575f11a12e5c87747e12ad1ba82a958e3749929411c9a975b8528cc5091c40a5d4e4b450993470a5af919a3cec529331f5785c9bc9790e974fdcc608dd638dd5b8a131c4154e3255e1faf8508998288964abc6eae6b71bac7238b927cdf43)
(k 8 11 0x56b1ca729697a7ca3abc9fa2abf12f2c53e222475393f132974155e11c9fa9d7e6b1923754e4f8a529cd727d2e364855f94c2958e37497538874bd3e51d1f579155fdcc23d4e25ab94f9455fcac4e88fab5ba2744354add4156e35c95a1d3e11ec922a8d08d40c155e12c8e8ad63a1c56abd7e234c90ddb9905a5adc8290e9f11d31d0e25afca615add1ae96a34268d24ecb6a70875ca7c11ec14fd9223d454360aaf0b129ec615ac7438b99d84757afcc743)))))))
(k 0 0 0x0))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed1L : ClosedState 112 238 (0x18000000000000000000000000000, 0xaaac0282080000000000000000000000000) :=
  (br 134
(br 163
(br 159
(br 145
(k 8 15 0xc136439b1462afc45b2c338d92a435af54ebb13a2f54e47833af52eb31029e8b31529946873102d749e5e3172f14962d6682a3142314d95985cc9c50916b328a60a3d7665963151629cca4c9d466f2a6628514aca5538bf17e68a7a82a3454839a9cc264cbcab97b5325eacd05762ecd92744a916a76585ea345c9ae55d4f2f2b266d05468729217f770cb4a949669335e95b2f172a8b545e9728d17b536c8d912aa15453a10a65a44afaeb450ce4590ed928b33538d92a3752a26cd64a49ab052ee50cbd3d2c6a0a8d76ab2f6538ad3259a65c95ba8cd46495ac91b5d67a5b43191966895ac833ba8bd9eddd0e12a4f0eaa319a9e97e4b17e254bd539cc539565468287c593d1b2692b2baa3455982d5938a315b7541429533594f5ae93)
(br 153
(k 8 11 0x1529b1454dacc39911a2a8c31957a99ae538bd2e54615b53658a559c4a4c64a561b6cbd192a2b3a0b455da1ca0a525dcaed059a26d31137292ef35ba8ad25ad55046a8d1a0db496acb45b394146545165d9cc60a9304453695b38635d5461825998c5d8ccd98d9304c665ea76d202b094345979195fc5dd9c4b582a782a7ca0aa22db352af4166935446ea5144b6ef3526a6a92d5f9472925b41b392d574c1334b4de492aa42cdb262ef22349d17ebb54db488925b9d165e2fc4e99a60905112cab9d141b2875faa60aab)
(k 8 13 0x5649a93f2713611ed629cbd4386b4f86ce2cd755cbc4f9722ad3a22d8a15a84a1cab27d7611c4dad78b15a62931425768727c4b5ae4b716ab518bb27c97a02ab12f4393e4bcd755a8e562ec5f976ab1b29585f5ea8c5a4ca4893d27cb0b566a9393dcc4d89bb589b25c4be6c4bdaee615c8b2025ea5f664bd1b256364bd9392e3054fb307993dcd3e20a5f8ca4897a35448ecd4f274997b29d1b09f93a57b30bdcbdb25152b9edcd56b30bd518bacd5054f8914155763122364bd5d996136d9298bb3997335c399aea74f8915149b0d992b5d562b6b6cd46cc963753)))
(br 153
(br 166
(k 7 11 0x14955c94a3660ec64153a27563b4888d8eba5f529bab64bc957448cb27d6648c98aef97246bb12f296c84d52b7523b4b4153b512ca5a589bd93e959654453a2d31d24ac948925545b3452a2a58ab1b4955f9054bc9794ebfbd92f52c4daff1e173a8c1498a524bd2d2f4f8c1c149496f4b4bc6ca92bf598b32fe56c1)
(br 152
(k 8 12 0x659a369333451aa65d446a65a5968a2ed97a8b049694a5155131aa2a972215b2d10e53aa4c182afc6ab1aa8a8a2da9329c9d8294109bb29e4a9e5c4da9722cd14f17b1d3572e41576949a213a60c7455f2e9497668d442de3a13a95279a29bc7880aac5ee3a9332e334f268a52b7598d532e9528d3f7517b8e8d5278b4c75415992d546a65051d126d51b2a8d4d0e5a4b4af777504a2a5a4f4ac50526b32a3535b84ab044e982a9aa37710e6ba5c4eacd3f4b)
(br 145
(k 8 11 0x2b52f14ecd2a2545562a28d5dafc558d1518d923a930aebb5f83aafcad53868aac4993aa308e43aec6497e56a9c9f8f2ea446ba526aa12b752eea0afea22757524a5dd73bad44762bb1117f492eed927dec24ccd6aa5ea087362ccbd8ca4c9cde2fca706e931b2ab2aea4adc4b94e4a5565b8cd4985c5ce0a668675f9beee3645248e57549bfb34cca92bf3324ea8ec2b3292525619794f5460a1b28712a53b1e366aeab25aa8945c8895baa0a930d939acc5db2d7e5854f2a2b0e5c4ea95553459b53)
(br 187
(br 89
(k 7 11 0x68ca5ac3972fc9b91d15c9ac9c8ca9d9a65c4d9e4a54a89749d7e9318a225365389d0a10da6ca7cd80da6f0659420d9a95122bf2334b499412fd4ba9adc1b2631b38329353828794669649e5e9f0d98291d1229d23b01364a76685f29e5e19d7eab)
(k 8 13 0xa929c2449d5b90e4f92da9a6c18d4b4394b5b93ebb25aba951a5a4c4a97e2765e82aac27d3a8d8bf26c6593e37cb8bf2ac5b97e6317a5bd4c5ea7cf22ac5e99a9313ec519655a75a22dc5e9977f18443afc319572f0c64b55149d2e529723a66a0a9784d976b7322a5a4c56aaf1e4a45397e932caabbd89520aab1452f63aa0adc314bd5bcbc539765589ece1769b0c6a71061996792cbc24f2e26cf295049c453693d2d3e29cbf32e9f2ac94ac2b7a9b04828c15765e12657182452371e3355d23745bd8576fe94d044b526d51564468a8d1766ccb7198338ed572fb384dcb46099a9329292a52ab25a09a36b7a9842a7460a5a7925460c153ea5))
(k 8 14 0xa524c49a329513e5452a5fd2c4663acd1458c997556a30514e558b7b39292aea6364ab25ab7598954fcbc24cbd2fd52669754bca49229b2ff8d5869e1e5291769d9391b4b55d13a96a9e8a28c94a0aab27ec629e932922469eb191d4a6f6d198c5589b2ae5e1a4d5c492da089514f49af63b671ae2fd2629e9b5b92f55d4c1e5ae31561a78bdb1a7d2e126d547488d1424d054e929ba9612aea3273064fd8c66a5f4f59888a529d15244565a2c6c8dd8c314bfd98b3cbc9f4d9ae2ceab27ec63132fa7991a2cb54a29d4123aa0d9c4a97f5316193acc8296512ad78e91b35e8a355754169e252b393adc31966106632cd6f2f11d668a954cb38284d98cb397aac3ca0a97927598954ba7d8369)))))
(br 147
(br 89
(k 8 12 0x3149d5244ab64689495fa846293abd0836c8bd5da522f48d538195772d1aa4cb645da846293abd37c8c4f66a82a5e4b54f20a97b653a4ac91808d59486524448a8b194ad4eab0ea5092936492cbc6cd64f24b4d98286ce0c9113abd518cb3152a9f1421e4c54a49d5e89597ac527aa72b72996adc5383768daa195832453e19a4a8cd2fcd37712a8d15a41576d5918cd2749e95c9eaab65176d527e6a3046c9e4bf948c120253d8a53b34406e665c148ca02952fe3a93)
(br 149
(k 2 3 0xb994b35)
(br 79
(k 6 8 0x47427287771b220e5e28e535b1b22f5134d0ca5e94353cc435a7a9792ac114628e5e1e52d9aa0aa5)
(br 69
(k 7 10 0x2fc80a8c5e8bf1fd76146bd4b54e284bf28cdf23056aec5ea5aa7918a92766229cb952a1c429aa5e8a194889808a14e87f53aac28c835250a0b6b9aaf231534328d7a48c53ede5ab71825145bbb9774a4d21571e54f23066a9e464269a8918ac18e85494e89304a56a82f94553c8cc12951a93)
(k 8 11 0x5d85b53c8c2b5765f94e51a1c2fcd248d4d3063a414a546a4c34ae6a4adc4bd3a146abb194d36466cc4a5a1931296e617e66d243cb646cdcc84ac63653b579184494955e4611ed955e86ab0bd8488948d3aa3306608a723abd91a4c9e595491526ccc4be96f4d0a76c8d9526ae514abcbd7b2325eb2a94979452a54e52e52c131dec4a52617c65a1c65a4d762865f23c7f5593148c65a445daf54650d6e152ba8a34ac8c28d2a195534358d4e5dd7319a6cc8ca1ae62f557918a72dd8263bd821a1c36686ab16e10c4ac8d4e9309da6a62314bd91a8c9f8f)))))
(br 150
(br 145
(k 8 12 0x15b5717e692b22ed7e9ea352f0c5519415457661456a04a9538bd2fc5494ebb18a5ea8c9327e3c56eb2a78bb29e8255d1a1cd4f6a85d97c539cc348c546a5e87d18cb1965fa1c9313aab29eb710ea7dba2c2fd762dd1b1776f58d8a18b5916f5dafccda089e98b4517ed95e8b4ddd6f32f635388330a6c8ad1b2bf5dddc292bf5db5cc2d8eaf5314e6c9560b5265b8d53143ca5e5fddf1a1b24b16e5f0ce546de20eae7331abbd8cde29e7915a53b34bf29ea384acc628c529d7e21c53d8b6f11b57aca7b2b)
(k 8 15 0x50cc38b7a2ea650ca3b9da4a99575b157286b913ea70c5a1d26d25dd5752eb689202a0a52a2a9e50eee2f47318a27d495397b53213832a6b399fb6a9f43b498d5755752eb6a50a7d18b7b9a9615294db54553f0a2af5330f73b496d53cc5d5d4badaccada9667c41a7c5fa9eb7a98569564f9cee62dabba9f693668620c4eaacb727d66c1306a189f2acb724eb658d7714162da52e6654918a7f172acd145d97e4e89b62da54a2acc5106b715a5ba4d826cc9796d80aac5d94f3ca7ca9ad24ba4c8094fa9add671b14b56d662cc4f4f22ce0ad92eeac9639eda482d145aedac195b5ea8d3e2f460ad38350ca327a82a8ab349963163bb982566b698b6459e5e66a7b6920b452cea35594f50c4bed3532d2a2acd6f37222314c6d048898a5ae8369528ab27d6616f4160969564566a77328cb316b53d06632b))
(br 141
(k 8 13 0x2a55119a84a8b6525ecb25f4924659935b28b32969216e4d56691a892312a52a4424d2242af4cb10b65a294917e65a926d24545668a2c44cb524a4a4d82c51695159632d42304a5a4888d157a32e0221c6594a9f136b71099b9459aa469362a74525822134912688b0465963a4aa452493608cb445526db4865b04356d2a93f95121254aa2bd1534910ecb4893d2cc88a5ebd14a6093788b2c9ed968abb2c6ad9092ef6324b4324a89a68ab6087313d355539aa5eab1054aa5e9f26aa9a4d661965f89359e5c5f9964f5667911a97891a989359aee46d9)
(k 8 13 0x2e639acc8c957bbb0450e92525738e859af6536933e526ba2f696466af5b2ae295462eee6a18a5af4a159d345097a5cdb359853af54a59459da5832b18a4a4acd054d58cba8c55d5475114ea0ae7455e8bf1128ca5e5fddc49b5d631665189522d0a21d425055949b16ae564bb554aad444a9465dd7e2ee5f4525ea2d3429d7f296c8a50bf538bb62d0c62aab41a4c8c60a4648d4dce859c8f5667c8eda491d14b1a8c94a5651646d95e96b57563176a7c8e9337))))))
(br 169
(br 159
(br 151
(k 8 12 0x18b31655c043672f5513662e024ceaa3245f9a6bbc3a1c4f981999735d89f34cab1a64fdbc4d957331a75b0e631956bbcb8d356c5da1c45a669f24a5daaf6ed72465f8be2478b4387b4cd5e3653334d3627cb4ada22f0287252316229b13e2ac9f3984598c969cd0e1cd334de2c99912484f6afcb9011b280a1c6ca6cbcaaa606523667b8b27aafc38559ccd348daea713d13643c054e586662b2b2992988d357a1c39aad7757)
(br 85
(k 7 11 0x3653d2a22b652325219ea9c94a7abb202ad93d484875dc6c6c96d55d215ec7349856b6491cf54e13eb636457c85773719620b3d538c935eae24c9ea9c58d4f57198336ff771969eb5c56926a71ae5dd5d0e24c2b8be5dd5f57b5c5dd2aa724a98d5d7f33)
(k 8 13 0x9aa1c62a5c5f929439774b97f2235f14a87263a717e4a59256ddd4e4a4a6a83212b653a6b3d6b90124a95192c135eaf331056b955192a789f4e1cc64b76ebabc5dd3c88b5cae6052d2d2aac46ee22321afcdc4a99aaa8d9569960e6a7458b31dc8b5d96f5542fccd2ba2fdb33d649aea73d8bb12b550d9a292a4f582c92aa9e93d5dd3764e2c4ad3c28ac912a6cab54e4ceae5566eaf0e65f93d4149ed64bfcb8b6a4b514f6f612b3d414bfafb5d261b25793d65ccc29596579ae9309532e66a88d7949b7175a2d5465ab56335e7aa717e90a7a4f4c6d468a564c6cf70ebb43c8c1deee275ae14fbbc1482a532112a53a0a9acf6663653d1b29525b0529eac99b54652a08bb82c866e9f)))
(br 155
(br 150
(k 7 14 0x62c8576485ae366aa0aebbc8460a0279948bb828d99aa4cbaad63c9330c5296eea590a304a54dc86229a894a03690f2d92b72197852ccc60b660a9f27a669364f9012ee0a2ecad5653d94a6a1b2732ee5eab13d3c99a4865218a80da557978793366ab7)
(k 8 13 0x3165eadda494decaea964a702d920229e7a4d6a357524b294a5954e5d4c1295262ab750bd1d6ea2f6aab291152a9e7a594a7acb5b2af3d20ab2d457666ca8a52b72ee4da969f292b2a7a596b65fea29362859a0a5e64630652932ea60ef624ce65daac415824b97759a62306969f6cc84bb97629caf3d93153c6099669b4fbf0952c894ab50a476965727a1af1dd1860aaaaf428c525292b04b34dd7ca89515d57a6593d4a5b229b1dc0921a4ddd264f575282496225049e494f32124a6063a951b3498add46225293164c153e474baaa2544afd1964c0929a4ddca7a0a66a1424ac1499a7ab8c157a6d5659525182c529e53cad136a731642b3a54486522549d8ed2c55e42a8abb3d23a98a46a0b356f33))
(br 171
(k 8 14 0x14d14d6cc84b4a7a2cd6980cb426377b790948498b64538d95fab221d7735ca1abe42bba8c8c5592f4d54e2dede157114d65a4f4a6b1415d56d990cacc5a3a3255e294af5350e6fd4d1926bddd8119b312da48466b2663051ae90d049897d5e5525b57d446d22eec164c7459ad335498d712256acc29d7ebb14e2a55e7b0c95f9a3afb3e2fc956b92535d5e9317e3459629d262632d20b51275762a55e87918c14b4a092d4d6da62c975763b692ea60d346bc8cb29aa5a4c98e8cd918d5a0cc44854e48d7e2fdae67c60a5abf2b4bcb446698361bf8bac7717775b8c125660af44ba549eaccb4a9a474ad262d7a89779691d608bf57a4c98a5e356468295125e6ad92ee2fd2f918bf608bf98aec4d63a4be462ee5a4f53595a755733)
(br 167
(k 8 12 0x5be92314c6d6e433d13a6ccc4ada7a4f462d6e832d193b697b5c92d34cfe4852dc18c9d9c55b5c80add76156d710196842aee42b7adcbc31b499eade364ad12d5bb144395915b215baeeb614a5bd8b2194c8c97ab24b4d93f884ca4d910f015d9214b7062cab7b7cac5c92624d664d9566985b6532d29ad318a5f95566a7ac10a4b164223ac16691d9ee9c2f582698c1579015b65b975b8b95246993e34d267512d4f957932ea9edf4ae945ba9a64bd3d9689d2429325e9b60addae60496afc91a3acd302b8a933d25aca8bbba91b304a4dd52d62c843253e55c149090196e0eee2ab012e282d24aa9732929228b115854a46d1d4bddca2929b6a925cb06cf33)
(br 175
(br 153
(k 8 13 0x17558c9e926af32698a6ca893131ab0b04e6183114d89b222932af3e21c8ea629357888b353db1e5c2790e34c8723a60a9d262427727a90a9d3e23a9317591a1cbaa7c5c64694b677227d1d2ac4fa3a7712691a1f3a33466a435bc0ddc4192a26d0e23a92d2ca2cf4629b2b2b032107357afd260cd2527a98d4556d714e3057e5159f14e41ddd0e24dae514b6b0460a7536274b0e054217ebfa4c9d12653b5c3b93a875e88db4e9b11160aa2d7b28672a417895bf8894f5ae9357adca2975514a2a96d265cc0a8ad14f6b647439a9c8e99c399367723a82905549aa9f15f2f2acb4a8ab297a57add8367)
(k 7 10 0x4ad312a2545455b945b3b14cb925bb95b4beced92d28d8c0ad2a5252c11b34d56e5e56ccd91c2462549918a69672f4ac24d4e27a936b90f236c94129aadcbd434ac9ec8d8a534a4a96225495bcbcbca86a4c8e5321))
(br 179
(k 7 10 0x2926c8af94da42368a5bd4950db25a6529eb04848d990a8b4d2b284a42605698d92d486df5b252516229a96e4a545449351ae4ddb5455296d293551b2a4e44909b2c8e84c692935d36b0da5824a4d132e9ee06b733)
(k 8 12 0x62cd329b83242969fccb8cb84a5abb156b790127c459a68726c559379f2428496d99e2c2753eafcba5cb0a7a4d8875a6122b4af9089f67c87246af2d260a6e5a524b2a7b5d10f4b0a1cadb25354394c8451716225364a55f2dc39230f73313e99b3e51427e5b33c59cc246a5cb716d9a1c4448934e664ce5a9b1164a4535928ecccf6afcba9c90a3a46e7a293214b65246d2d8085dccc53933d9b168725a908c199a6c62976afcb87756c2ee5b8b33e4b4d39997687043b789d999315da6c4b6b69e92d94abf6eb72b69e96d2a602124b7ab68b1d5b23252327b4d2475b8494909f60a9ad91b35b29729908bb2d2a7296a4dbcacd6e5a58480aaab0a92a5177232926ca8b4d05d9dd6e1e4b74fb045bd6e66d7)))))))
(br 145
(br 148
(k 8 11 0xbd8d551ab25dd499ed8c9e93d45955bd8a32935559d6c36469bb8bb324bad551a2b4a36ad0c236aa56d8a5254a25721ac846ded2b2cd465567b3729aa48d7a88bb324d71925851a2a5aaa3ba96d5464258cbbd767a35c4b66b7710a8d1766bb56b33f24a6293d3d93d27ea495199eb51a2eb3d0c935e7e99afc31592526ab21bb8d9424b1cfd336ad7c93a5a5b57e2ef551766ba94a090a35cadbbb16425dd499e8d6a3459a7ed51aa59ddeb34f)
(br 158
(br 159
(k 8 16 0x5646f303610cba2a9213565b2452b5cf615546b649b9aec526a9d26ebb4895535cd49a4aa9ae8d5e8931265de9c446aa35ebe36569a8a92aea6b75149b19496bdacba99132cab306aa65ec66bd8415eab4353ddc5d4acd74bbe04bbe359252456a9dae1927b25a324bb6c860c4446b66bebda9eaa56657890d75652a55596a48d72b52b4e949628d72ef495d95d0ce17e34872acc6ab4d4956bb35c264f655ade364872aebf554ad4f2f25625d2aa4860aec6cd54d74ac9a8f655d8d4ed5)
(k 8 15 0x32d752a22b391176cb196a7526ee33454d45498e8bd525ab632f6324a4ac3712c363556ee55459e24aaddd1a2a4d758c96d55ab5b0c92a2ac8d9aa95eee274c52c25ea9e3a3651d12253d543bb251a365ab432d26c955566d630581ad9695d45ddbe3660d6b29252d6c6b98b1bae94955466d6c5bdbe662b36b2eb6f302acd0e8a525592c2acab4d72e288ab35596cbcb5951aa86697a6f12665d85354e96b354a5628c793c526f6c79dccea928b2aab3538bf29ccbe3cb08d75197e5b97753961bdb1e7724e5b97758d4eb39982ca9ca4b145154e6c98b8918a4ad4e8d18a59911baa877790d7c559264e8a09664bf1f8d192314bb598bbc7ddd35ad98d5dc8b0d5c6aef8f2ce934f0de9a9555756fd18a32eca88dfa3352b49116c933a4ddca8cd6f63655558c4bd5ebb1b22857653e3aaa9455aec7772a33559a5737))
(br 153
(br 159
(k 7 12 0x2fc9d29ca793a514d5538abafc55a9d23551462fc9d29d562645edd52149b5c10d1917b614d54e5dc87658a51a4539ec8d5052657d35518cd26ea155b24518ab24cce4bd19485029b94553ea2ad20a5dca32ab2110f05469aa5dd21a08d72ee872ae5ebb)
(br 89
(k 7 12 0x11d49cbb2ae93b1466a9c6698a538d917ec52a31d488bfb18d95683ba4d7655caba4c9b94eab126b70bddca0aa241893a4eaa5dcaf1524ec9d764c45dd44bbd055a6f2b63c8a724493aa2a794f54c74a7ab4a7d559a2aa5f5257e58caf2934f13a53c9d47611515264e2a257b34951b257a8c3a952bfab95529ebe334ad945552e69f35)
(k 8 13 0x15d127731b2968d76093a4d6aa2b5979b8c1a682fee7711af831aeb8ddea35729b6f1462fcad17f51a5c4e97687ab8bb9385dac75729b275384ad3caf15a5daee8729ea4c9c57895b1997ad94d2febea727e3cb78d7ad8aad24a6aab5b938a333ac0ab4d19b8bba4c5ba6e63eaa4fafdec2794613aa324ea73d852aec5da8c8297ea743851b1497946bb5b8a529f0520a3da8c4a94ebf498a7063bbb765572f570bf2eeae2eabbbbd3c53d7c65a9253c9f1e5cc97c9c5dd275f32e68cdef677)))
(br 168
(k 8 13 0x35d2b106489ae19b5529f3f5689acfc93d8ca1dc4d3770ee2ee631dc4acfdae4fd2249d490ea5ecfc9fcd6aa66e567b15a9593f2b6aad525a4dd2d6b856c845494e5d4c1afafb3f146a7cb6aa486568d27e0c3212fd5a4e8ad58c828b0ab64f5753e3a2b53f14ebf0b3939279fa8c9ba7e96d65aa13a5995c9fe3c53a437720a908775264e304899b859b067e6f26e53aac56549cc8a32fcc22b55e931a2288d944a1d1a21465d1453afc5fa8caba7f59a0aec3060a5257e66ab250c8d4acadd06424ac92ab735506121ab355149ad848eb1e2ed17432865dd264e58549516be2c6772c65da24b196631ab4d14ae6e2b7214dc4a9728b1572e6825d66aa1e3c9bac24b66ab3212abcae9e65c519372555e9329c4389321d1a6a921a0aec9ba4aad2d6accae7ec5)
(k 8 13 0x14955c9ad3c51a5f3726e24d7bc9afa514eb2729a2ce9f1b2ee25f57a292b22e9ea4c84a288d356922acb0aaeaae5c5ca92bb326af95745a9e5e57d35ba8bbd56426a424c679319275342c3a2c90df6b33f14e096a725e7e2ecb328e6e28b77ab8265673725aa6d5c48a5cde2c6a725c1652b20d4e4baaf455354f3d9431550deee11a56a9d5f3f189a1d5d4f155bb87746cdd276f26e6bb2e4dcd751464b1b43c08a12ced653d433c89ac24a1a6f2130b2daa92729ea0c84278a528a96adceed70a7bd9093b92128aa545b244396e2f5574b5a216e7716e8b112b352ab49394549cde63d0f63629492b282b5424521459668d2622365a2868d2f25eeef4190d5c504ee4849359cdca0946acd3c2f8b350a4a484a4aab2745865c9c4ed5ca74950e13c8b5592d25b212931b2e37b18a8b5bcbd775b)))))
(br 91
(br 181
(k 8 12 0x12f2832b26b274dc95d0c55e565153593d449aa6e28e5f5b0b3978b356e4e2ae51c766e95a864bd37142a4c244752650c9c2b65f2d4e9574bca6c8428e5f2d53cf459a565954923a938d95b23a930b39aa84475664be62516b757938295463154959cbc28e5eabd0459cd65b012922754a4b582a689d18aa54c6024750525ea52925eb054d25f319e88ec9ea22ce9ac9c96cdc8d94659c9f938a350e432fadaec257695e94bb28c52b695a6ebd18b49908a4d545fc0451a02bfcde5a22444c24c1544aac84bfa848ea1224d3a60a436513550ed24057f51cb64f29)
(br 175
(br 148
(k 6 10 0x4c541166214c54ed746293b5118a3c8af9797ec12662a4d3ae89d2a6a25a57b4cd83272fea68a35298240687091266248544889568ad1125ca934d56c88b04b3629110852b93e891a6a1a9d4b21)
(br 158
(k 6 11 0x15f2f149b4aa4a4aaf5157482b0498a822cd695488caab752caabda58223311ae91d53454acc6aa0aaab0531a8ccc8e911466674529a52983090c14aa6e4cd4e5358a1e4a54ad37888bbcce8321)
(k 8 13 0x17b4ac9330aa309390acc60d0c928b3506569bd443064e2b259cbd3750e435b14a24ca2a2531086a52ce3626b5b4c4a4a949aa8aa4ace4f01282254b9a699a224b3a8851966913368a12ba1abc4d945c094b1155d82244a511256abc54a849baa3578091d0954db055b054a55125355b3d8ad9893c4899a26cf62658277242486b65169a416623149507b4aa6d829f17552efe1e57e17f1d4d64e555112eea5c7535a7890a3291132c14dacd265454d1275b11d4983ba6e2224d7a26eaec109f9390e1e5367b12bcb895b04cd3ccc44496193acc60a954e23b452375125624d3e33566444a8b148ed153523b0526e5c26d6640551a6945ad94126ca0cbd0560e042234d4c6ba29eb34c59a41511a89e449ab6a6d5495a628da953b33)))
(br 151
(br 148
(k 7 10 0x2cd4357451ad34b212ad94956eba52583271665a6862ccb6d56b72d2b6a19465985490a8929c95b157a224972cd5a10a891aebb28659a9d4b210a75e8aa9e65a15a8925c44976a52cd522a4d72ab2d4e86ba3a6313a770d69f2cd8333)
(br 153
(k 8 12 0x12d2748093a972025252e4054a526f76909b5d86bddf46594bdbdb04a497b4d202526f61eeb652545a693ca4a86538852025d89d4a4052e143012874910a4e84ea50c697bb8d72ecb4a3ad098d822ec3d89eb76712a4e89d538629eeb624464d169a28ccd26c48b14bb29c51a754a2744c94e831764653a9b609dc418c5a4972809014b8951465c95369528518f72d2a43dc86b640442c869a20c41a9cbb14a4aa6d829f15a2eea98084065acd202c52f4c14e88097c3bc9d4eb3)
(k 7 11 0x25666a946ba56c15349694a2169aa323a95acc3696996a8b432568d8a526ab4cb54628b57598a2da44492f2da1c0415f214b546598c14b68660c698c134d168325aa329212e5a55d0d76146449672d80d6c628af6994f3156623a95da55d1a757848a510129ed2a9292cd14257d74a4b064e59cc194f2729250c268a4dc80a9373183698d727d46555675b28a51d0e5b3d)))
(br 155
(k 7 13 0x17b7b59c8da42772b69f29a5452da595127e3627ca8d348dd6f06932b69491b5367ad327aa597ab2a924a55b28b4d2233127868aecd327a9323a9b3b93d2a290a0a9e98f462e31128b1d506ce13a954853d0c94dc14b4a0290c746ba4329236a4d053f3312dc29594a64e4a43325268a4cab5791d4a537432022671d9e9554a4b2a931d9384fccd293169e12d4fccd36b3)
(k 8 14 0xc14846b89d64977652cb052024049d988c52752e26d6d2c2c51569d2ed823149d59c7413ec52ee434d2b68e8972ce5b352fea4a86586ce4b57e13ec590ca46b50e292bfd59796ae9626ccea3287c589340444b168723b4ba78cdc76864454d20aa1a7b1d4d7463169b1318ea4c4ea027b1224e8ab24f1fa32783360c809ec8ea6a930bb3198b3d9278f3b9352c2a5892a4d7e53893274be1194b2769e12293275371d59d5c5c54d998bb24ee65990182895304b94c424e033d8e95b404adaee831b169a18bba2a7a4053d56eb259557a683caa3331573167a1dc9f99b0452e7a50e674d2962e692a4cbd99ace3a4f5672029ed5c5cd6652ccc566a296d6e6a59d492a2aa86d5569a989216085752d0ca8a5aaad6e5327)))))
(br 85
(br 151
(br 153
(k 7 12 0xa52228512a59885b4aa4528875fcb49fb344b86ba358f4084bd16224054d35c9fd566a1ec8906d9fb34bd2b592d90ad295126cca425d965e98215ac91a27b294c11989ab2cbe15b3f25d9a325112b5429d17e6b896a94c1b389e2ef673193e1ccd72ce51a1e7ebb15a968a52b4a19f8a51137b13c6314a88cfd7a295111929d4a840b053e33566a7)
(k 8 12 0x1acaad6c9f88badc043599622eb73d1ae438b9adaec2786d53491808aad6c66c04a6aec52a9e7a4852d49e528306b5967e65e6235c4592eadad852c9c59eb73f2b72d808bf24e96b646499a9d9e8d727e571b292a1d762ec84e0c9be8e52a3256aaab65552b256aab667a1fd3725e023649794848cf52b53acc5ae4e96884c94448cb52a63271972d80860c9ccb8875d94f3f1b3210c15dcb6521ad832ec489b2a79e85a6ce458a74fc9c6ccb46cc84b68bb32555938c957cfeb743))
(k 8 13 0x13f4f446aecada7e59d64a29779ed349e93f1d27a56d43aa8d9285aa1b5314287b2854b2915b3d89f9897358e7e1ed4a1fc9329d67351b2a79299f8a8aeeaf2b29a3666a8e9732ce9e4d4b3202939fc6c28e6a50d83b28a7b66b628c88942c925ab92cc8ea82cd8092d2ee9f8609bf0693157bed8ca089f6ca024854eb325a90a8e7a354968972cdb33d13ea30bdaa90a52c86533726e365019f859cde362033f29e9e8954dcdc6cb5c6b93b5724a9ea8acd8952ceca4f5aaa7998ad9ec93cc4499473f24eb324e98c04bb94a32d668496b9fcf4a68aaa027b9f9695295729d67339a849c9c4c4a7acd263353a4c52153ccc9ba02183274e9274cd4f3d8e852a0263d674fcb34989353cce8227b3727b3f15a50d4a95c8420ec63045fe0d262754624437c84bf59c9c6c85eb657e365462f4ad2faa590cce535f))
(br 151
(br 79
(br 153
(k 8 13 0x32c65a1ccba5c9a94ad71832718232d4aa704b6b9499394e314d714b271361ccf6a719e4c25cd7888b317a979a89749d0235cc513aa749d4a751921ec5e9559ada52e21426e932d57462c846b87b338c52e5024dda54a152314b980935aa9ec50d965c9764b1ae639f840976b6a4e4b2829e9a27bad87712ac7a044e92ac90f24aa944d95b53ee28ec45836718a2951244549b98a5224b3b08d9568c11b36707952a9cd74dc942952221ca7968b31ec3d92e59cd5b222552a1)
(k 8 13 0x4d8f6c50f6d92745297250aec4389ba2456a9c56a76522ec56a6a9d25aa79eb4c2ed4e0972ba2c9b14f3b86b93a6ebb2987720253e6c529725392c60dace61366f0de4bd6496cd49498aa531d0c5292dad8adda6025a521948c14b5459e896a75a630496c049ea529d2b69bb1460a9e86831123d92e2b496ae6022bcbd9e8c9242b994857d6ca688d9f9b457a240cd372b8fea514a97629674dc48c9d76a32b61ccf25dc5dabc9b2b61ccfe485764924296ea4556b63f9835d9d495a5b25176a19b87f4a4aa94292d6d2e18c65e97831b250b067f0eebb15a8094292d6e4e0a1ad9cc366d6adc9d4eb3))
(br 67
(br 81
(k 7 11 0xb3b24d720a6283bb251117281ada249392d2b9454b5763f8c54f435e5b0125a54ca6d21a36724e909dc5693a8bada9435cc69708b4a4d990852c85453664e32cbb84d34b59ae2e4362b47735c809af5b2b8c918ad79983db24d70f72b539652cba92b67549446acb6716731ccc52d273183bb5d0d773f2026c9a95d8a9404ad28abb93a4331)
(k 8 15 0x55c5f92e6b1fc45d6c468c54f54a1b4754eaec1992729c972582267ea514aa11011267e5caa45494a97202549354ff362241cd7f3f33abc4d4a5cda9cf659cd99533f13a59e7e4fd995298c4c8bd1dd4a735d8bb25c64856cb485318eea51526b87b5385f14ab298d773f0335dd353733172133319219fa5645a945c94aa92668da6d764cc42a8a96aec5ca5b294e84da95311024aa254ed3096a12a517a895d8219dd5e1928925aa5539011a25c881ad95b5d93653a24258a929cee2ecc6a525ca2d3666224a7196634ada68315a848cb0c6244e6bb09d1365498cd35d97e7e5dd8713a53c9d21988af0be3a92d2f4d9b3a4abb26d1218a4e95c5ed065f937330ae1cc9628b67b592d2ca94b2cbd31aec2461249e8a4a483908752b65aa75288b18d2f43))
(br 61
(br 153
(k 7 13 0x10147480b373f0679fafc808beb327e59a6c4d831602aacfc80942a53055e066af88d284966cd06af26c4da8cef6709aacd3a53db22746ca028eabeaf2029b3bd5c59ca1578c55198f4d4a559c9c29433936af2e60220465a76aa2763a971061333f2942a57e5ca0602254bd19b5e919408af205533f15240b1627f5f19a51977b3d844096535578a93064e2a4c5a529d4d9dd9259d352ce3aa7)
(k 8 13 0x29457a0c14f3f14252cb57e42450b355e1a32d5ca8c4b6ae9ba4e5bc5e32eb649cfe53acc9392b419695353f5191d5996f20c8499aa332e55ede3f94eb380848592424a548a02a30809dd4683202b3adb14324af5189ba956625c4b5a6af2dead8feb325a66a8d3a2848319295a8c48acd8a256a32aa95acd4f3d1425783587725ede62c4d95f2b53cfc6493d95d34628a7579735b12a4e9325ecc54649ca72643ba449fcac4e97b5559b645789d698851d49f97ac525a93a95462963fcdc80c9c62a9d6729))
(br 78
(k 7 12 0xb92123248d44a6252a0c449834de86398999dc50c146b4194345aec4097a5284b44535294c1a6ab594b27ab866abc998f3571b3273b91b1772d9bacc3b8d71dd021dd1a35d4a9b081808b34d9162f5a6970be15f573b880932b32025dcfc64cc468972a59385dcb66ea3)
(k 8 16 0xa3045acf064312a4195725d46571062e54659d6c519373314622c9b25a93a6ea3528424ef5749d37598cd4b9d46b1367f1924d8b93443fafd661835e91a52abc9726c9394ab394a245bc1b5788d4d96f4cc60a0ca31aa9b052e0d5e67b3857b4c1dd5f33121c189b99a0dae4cc968b328c9b999dccdb0657ab88d15251a1455eb72d10a568b322d1aaf2b6bd2864e5ec529dd2b2529eacca324296d0e6ebb116ad8bb25a95abc6ba6d061160a6a532c8357936771164197f2718257cdc97a18469222254aaf25c2bcee9b9983bcfc4d957938af4b66ea525d4612dc189b3bd5c33602970af526125ae5b3717a25ad72759b14459362cebb25c368c13b92e9b9989720250a568126ebd18a4ba4e9959863102938479bacc57cc44da5d46d9)))))
(br 153
(k 8 12 0x3653f4c4a51b226ca988b0443911ad91d417262959629d36305a614c3ca0a43a0c53b4cb3e592c39819c1480d9cee4055b1725494b774393d2766e2a51d2c3354a64e3049d2e45490a830f2b3182439cd4e7b1369a9465dc9d166a749e0a222c5366439b31e5f545236a2cd69a51521528a72972960927414becdd678309b9f8535289b1cd823042ce43773b8794a53d262a30898ea54a6a82304a5948bd222c18ec85ae13711474344c94dc14506ee35cc54296544537214f462a8e6e314c12d22a58259c7453e422f5472929a59cd64e2a450582951830523a8ccf4d2966306e29ec854e93)
(k 7 15 0xb320345182b4a9b3d17a5c8c529ca29b67e0dad9a68d92e662146c55289141567350c129e7b1d0d9304609e52149961699495197f5994b2929ae0c909b2a32aad326aaaaceb656c4994659b2c51b66d64f6c7290779a91d80935106870959ac9d8b1b13f5188ec9caeb78b92ccfe2cd4f2b1b20ad9ab6495b152a3160a60d43252d90d960d2659a86c590844a432927e90b15462eb694fd452d66cc867b37))))))))
(br 136
(br 144
(br 98
(br 92
(k 6 9 0x6c44fb1a8d534b9a9ebd14d958c94486d4dc941b5925acd4aa853d450a5256b1d23a9ba5623b3709f6b9774f2d72bb68b55cc56e5f532dc9fc8eaa12e891374fa6e4b2d)
(br 148
(k 6 8 0x2f5552734d14a5b4d74f8c2cdd7652d2313e5ecdeab2d2aa4dd535b96d9d9372f53f3526e6496d117779188b2cd6e6de7626e95d4d3f3d)
(br 162
(k 7 10 0xc9a7c4bab6b71a33b27b2308dad89cd6eda48cbd1929f9e85997ad94e6aa6944fb25552d692650b32e67b21e5e4f52f4f83db25392b69ea7e7617b5117a9fcf46ba9aaba6f5b919ccc19519195f4995b4f91f56d6f1b09f4689f26722554e219a5ed45652775ba49555251281)
(k 8 13 0x4cc871aebbc8cb6966afa7c969662db4f4f55bbba4653535afadca6af24d52db68d7a496d1926bd3d3f9e8adaf49ccec294f72314e4f6ae4ee7e8fa4c4fe462f51d49a1c95a7a26e5e4f67e9f3996d27cc0d5456e5a6cd648ea9a994e42ec60d963a92d240963a4fe5a36a2503532a65553959857518aaa7295acc96a8cde2733d53c53a5444af457b448ea0526544476ef3d9187b4acbac8c8ea4e764f52d2f44bacc95c6c4497a6523a96a056e5ad1d2dcadcec4e67a56d519796e54676b314a4ed66a316db296d346b6a8839924c49967b5327a4fc9ea4a7325a81a991dafccd3f37))))
(br 102
(k 6 9 0xab3a44f672929d23a63e9312a272ab4ae7ad90b52723251d27f393393b95a567a2f4950e6365572b2464aa7)
(k 8 14 0x89132d10c1449a28d29a106c98f94d34666950faa48811669312264c7cbb8894deb62ae3ebb0fa2e6ba2acacae65a4ee9ad913e29d1e3268a2566e324bb3a5573d92a94535a25355d1a2539d33d9a96523499a775d2a254d3b6cd342ed3e4ed1e55a8b3d928bb2464f9a3551b227d77251764fcf4e996819224d82959ea9c68a7abb8ead44f5ae54a927495512f352ab3d9493d244a9d54e98f93d494e92aa64c7c216aa35caad1464a967b29448d7166d11a27109f9ea4a893a57653c225925da564ad3f2526e2b691ae65a4de6b5504ba4cfa449534a8ab5f844a7d673d6c895af2256413e89f4ad2a3884fd2c4fa151f44c954913e95ae4e92f226f7526e8ed543dcd46c8a52491f4d6524116abad24fa388654cd574fd0952c9dc7d126a49bd5499a6e9ab5c48ea72b2131d27d2a74cf54ebd)))
(br 159
(br 116
(k 0 0 0x0)
(br 145
(br 89
(k 7 12 0x2748f0bb5fa8c4ea66771572f68e27bbb2fe3e9719a25c959e88f1987327866a354662c5e9aa7397a9c8faae3053927b2b539ec9c86ce646cd5c468cebd4ae8e5dcaf5d9bc25516ab92e9b9124ad3a1e473123bb1172f53aac6294f9e9254f58b0c6afcee8e13c62a44bd9d6aa564af9c85f2bd7693)
(k 8 15 0xcd1af254b4aa89d5751b649af3d17e6b92dac8c966e6c2d64a9689d6689135c399469b91e8d8a74edde7a8d28e92a5a1477528f59aa8bb14e55d1e7ad529a555915fab251d9a177aea8ec91566b98a5fb64c0aa2aede4aaa8f599ed4c5da322ee921aca293ac914f472ee7a156d931453a74bbaacbc9ea4a6065e1434724a979639ea9d164bcc0cf52b2b1aa668bb82896aeca6a5ac5aca5e2727b129a296a9699abd4ae7ad119a5260a96895aa82f57f7517f0525a5d8d553cbc49b364a2f444926d712abf3445ea845186696ac94acf62750e2f4d549a9e7aa9))
(br 85
(br 169
(k 7 12 0x2d492b6439a2431aec9313e2557b330bb12a93999354bf0e8723e9786cccc9343a5c97a661cd334f93d2ed1f26258c9f35e7b335e89f1229dcbd66a72ba2cd9a4cd4e26b3d27a54b35222ecc5b5c5f94558e7b1f46d335ed1c53a6635c9ecce6217aa72ee4a266c92ee3f571252c6bd9e955ac92d829254059b37)
(k 8 13 0x13723e49dccbe8e76325a95a8c33ab653acc2e4e62a536237162f6c61aa67598918d89f0cdc5a8c96a7ab3958b2cb466a0a8d20a5ea7c9699ad599d1c29ee6498d951892a7b2b1b33759853b345e9aa66dd4aea8b67564c492b14f636acf6675f1ae2beb35392512d669a71247c68cb4519672516705468a712a931396c9559594729e02b312a82ccc48a8daa17a9517a6aa8c6094f054fcec4f8bd3164fcf54e5d896c045cb649d12f931b26b93a5ddcd4612d9eaa49f09e4eaf4d119a928d929e7b4525b5928a53cee660e6364ae4dd1c1b373a399c9704716a73b98912b32bc9a664e52b9da9d672f))
(br 151
(k 8 13 0x8b28c2cf169b116519735dcafaba7657039d1d6667081519574cd66770b3318a3b59559d95e2cd36972024d89d51866ccd66404b32668085ea754677b392b19a64aa65cccc80d6eae1cca36b899b442be02a91aebd4b8a2af427a735ed4c5ea8c6689528a5ea52a964ccc66a56b3539ec32d7a18c66976d10a73d8b298d76a999894aa49d0bea76989d0635d8a769aa469b444b95e1cd4e3153134576bda9866b445caa448976bd51a1c5aaaa40459946c5a28c529e0a2a75518b452b7354e86c94a36459aedab2524a6acd44ec16ba30429d4b251a62766ab50e6518d79995b6bca7a9b142d54e6097759b567a17653c945d9334955562d14598b32a4b22cd53b08de35e133d1b2ad9761ccb353cd57a2ecaaa4a298a739d4c316025d8b94f53665ccc4eb4cad94e194bd3c96182acc314f62ed7a69a8e5a9f)
(br 157
(k 8 12 0xd313659ccc5997f1f1771bd662bab399859c7c51d6c51cccef670bf8092228f0e1a699ddece972c24899211cbf31ed3add5c2f6ded729623e95a992b398a93366625494af4a9518a33353924b2b59a9c669aa1461ed4ec90c5469ab4714e62d545792ad75e840546771469735da25dc9719b5719aa72af5517e82a529125a98a5339145468a719c5ad2daa4a4d599d1d66202cd4c52915f2d1424a9464059b2554a4c968b51832514e6ba594d18b2d2a6478b56ac94a3cc60a5f4bd4c43e933a68d95ec952b4a89d22496a56c517a6b4cc5c9014795c9298a23e0ad718a8089d316667716a5c8b95ea5d469f)
(k 8 13 0xa759cbea4a46e9a202b1c952b9ecdc9b946634bd2575db394dac93759ca7828bd2eaa2cdcbba748cb567b330bb32ec625b2b699464aca925a631764b998bd2ecd30ae4dacc9e88769c6c6a91a4a9494c5a24b4d55489b62d67334985ecf4bb936b325a49492a54a359cac3192a26b675194982905acccd3f4712a32c91438914052e2f4a95390117e66b26ae344bd0d13cd2c9ed642b9a30523e92b3492a566e1875ea1c978d8abb16b32a49e9529110e92959abaec6692a275a24dd52c927aac885688875492ad7998d11971b12554ccc689661925710ed55e8bd1a77726e3620a66cc66693a3898ddcd72b74709b53c60cc60a17b77126d71826aa5a36662a79e95b53c6acf6b33316a6c931a59554f6b25446289b5acb5318293d4acdd3f53))))))
(br 156
(br 154
(k 7 12 0x2372d47497a8ecd2aa54d9aa514f9d94953ea64ad334fd3412ad5a3aae5952f55d2ea68a9b16565154d8f9652da8ed1cbec7e92aada4a393e09f2cdab6d18b4f978a7d7d539995509f6ac64a3ca6765144eb563f5b)
(br 149
(k 6 8 0xc14c46cc8c4f576235b22553b552921832f534255ab239eb14598ab608b52de62274d59195f23460d576536ab2d4e9acd246405235b9562ce6e54e9f2d)
(k 8 14 0x59449a4656d2353a544bd9a48daaa114f4770a48d5b13e91e167ac52e4978592feb7011aa5093d5293b27aab2dc8651c8ecdd3651d37a5cc42dcc5978d59ba475523a4763e355764752d27ad54e91d51491a9b37628cd1834998ab311b628cd2666ab167a4b6aa3551fa2d6ca2a5f69236336774db392f4dd1d27a5d93ad5093808734eb34617324f5373d94d56f0648eaec5a9899a02cd13b1d1235d93d4ea02d5aeb446591f27a9d2028fa4c5967aa76697d2b699a3f4513a5ad4260cf42563f556a9372d652d145b86ec492f4fcf4a7d3447e8b556289ea744ea4c91937b5b148f92f9ea9c4faee3a27a9d27a4f4bb4eb54a291d2b73d5aa12c529a918c54ce8acd68891ad44a91f24733a292f56c4ec8e7acd166b48bf9193327663052a24e91f9eb555349)))
(br 150
(br 154
(k 8 14 0x40468aaaa92f4a59532f65e9f3a462a022e55223b4f555375e8bd55452ca399d3c8c8a36ccbca3cdd3e344748cd3a5523157b532767717a8b2962e66e3665e74a7eb6266d11464653ec51ae4fa84e9b4a5caaab63a63699a563143153e3156ea33a66e36462adc9328eab3a6ae364519d3374ac466eeadcce9e31462af4629ec62adc80aac314a13989da795e4da7e5eb32ce46c5eadeee4dd01a9899acc82cdd4f3a53f4d09394819552b58093b4bc4f94ed526653af57250884cbcb09330529e1b29f9ba669593797a8cbf3358aa5)
(br 149
(k 7 13 0x4c442566cd1b25acf498a8c52a9a2d4bd98a1c13ab26167a5194b28d669f176274bd2f8a359adc5ff3e564c6e2d9fb7c8ce90fea893d1aa3f15d4e2f4b93550e5655191866d4ca9a46d51aa62ae49ea756e15d3319a9e93d458cd59a9c3067a9d147aca7abb559d35714d2cd6e24acd0d959cf4a35594d182a3d2c60cf4a34f9d3371d2296023554b5d89f28db23352328ea329a873a58b4f)
(br 174
(k 7 12 0x53cb4901999d34728e74d5c35cbb99882ccea6749019d93d9188cccd3b17723a39473a479ced23ab8892aa5da765ed1252236464f6a69d9d24f4929d3331a29e9d33b24a9ec8e8e54d473a4999d33b2a6a3c8eae554a3a7aa711252aec4951227d72d9232b6919aaa765ebd)
(br 169
(k 8 15 0x9e99a9317625daa364acad60a9f2024faacb73a4aa97e8ea4625d1d558cb9773725c39a76a74f8cd5bcbc9e9330ce8da6d26116a74cd634249b5595b1e4ada63054f8793356e74d1c2e68e2dec68eaaa24d7674d3c6693d97901499475b947558bf919d35727a748b3a7c8e99ab735ce9998bb4f646404e99d9594f429602cd3a66e2d45596e74d6c66ad3372ea4ded2274cd98ccc274c5b6c8e8e16a7f2245b6d2c5072bb2d294a765e2ecd52c3014f6aed10a76b8c14f66624b33918b332cc10d99e98a74d6caa8a75f86d24ad99ec8c5fa6333a395b087336ef473a46c99a5de7b232c2ac97e66a7a74ccc6c9d33ba7951172d92c34b1aea393313e55b64f33d27acd3a66e5544fb043054e5d98b850d99ea9eaac8c51e9f692e26c98da38d9aa9335dd6e5ebd)
(k 7 13 0x5546acf44f4c59791d9d851cbd3b4fcdc97a77570b5809014e8b53557613f3762d1c4749fa38d713a9f3074f203579d95b224a3b14ada765e172b54f435d47292124bc4fd1d46c59b89785cc754735e9e9b94f51d664053d52ddc51c89979aa2034f4fda480d6e6767)))))
(br 153
(br 149
(k 7 12 0x5289c988bda69ecb4acc98a9a9f26214ecd4f69aab14d5a59a27ac12cea24f49e95f57ae84a9b2cd19b691aa9ecc4928a76697eb327a92b055653d4d2cea791d9ba553f5318a49582988872ac9fa6d1ce9)
(br 154
(k 8 13 0x3548718ab709353aa41d8c529cc63baa6bd202628af4eb448c8631ee5e365295469e9f0bda393ea48e98fda44ed2fb3894cec80adcee29ec9a99d22a56727a7725eb725ea74f89f344b713f3b54ce94bd6c2dcf64951b3a6a647da223e7b23e74d4d7a4153d4fd343253a28f7719aa5a7a74d4c4e9b32f5e9012e45f8ef5b5a5522442e64ad9202a94a94d4f54753cae89d6c89dadad32f4fa949d8954bd3e54ca7a7f26b493b24c9ea7ca98934fd9cee47ca7aa69f2ad2e18a9118a66a744e926a95b9194f49ec7cbb95f2f5391d2e4aecec4eadc6a93a932aeae18a53adc6892fcdaa652e769f2365fa4ca2a522fec2a4da494d368eb3)
(br 89
(k 8 15 0x13acd19b450cd28e8b67077bbaae4055729e5e1233733e48a5c8fa9c92d5c4f5224de3a7b918a124aabc049baecba932255531d4989ec044959b63322a2889b4c756e29c82a4b0119a82a44a2a4a3352a5fc75564949ecbc92a9e9bc14a791249536954f86097f252634526305a3d4c55e465b9750a7668cd2de5e9bd153d2d34d808c5163629a65e9826324a62a95294893b18280cbd3e26eabc8cabcbd76544b4d368f4909fa3a9a53d47a29192e63a2ed639e892a9b47a491d33494aa4669aa9d688b74bc5bd3c91ac2a7d1c5e57eb0a629ed5ea75d)
(br 94
(k 8 14 0x3349e96a66d14564e92944e9ab691ae74d6e8b672962fcc1a3923306a2224989d29d24a98a9c92aee3a15e60c94669b36d1b2344e94ea568a49474d3cb0d1d57a68b9dc4bb9af4f145bb9ab5f55ce99ed74a8a5e7495944959336c2262c935c49d1ce95f96724aadafd4f18ad124b313a68a2db5126e975a4c14c4e98e88eafca297f4b192cd3a69a3255f236c6b5ca7a6257cc14c712bc937ac8c935cbf315b371474bca625dd316c923acd8ce99ed4c54e9e27c9794a9125e9d62947304ab97751928d7294a7a6e2ed63a9c8c97d6c4bcbb53b067a3369b49)
(k 7 12 0x5398c44b545f9121370152c14be947ae8a766c946a96a32d4b3d1319ea9ab48d5476ba19274cf54d2468d47482a9a2951a85a289892f5d17291a9b4509f14643abe8ac51295ab553a24c65176ab2ba4ec745da3ad5548a2a92a6c04a2a92c523a25d478d84f57a4c8ea759ad1)))))
(br 141
(br 154
(k 7 11 0x51497966284b93a54abb2a66a8cd64977489d22fcd519274ad6524c4a55da4ca388b529474b94d12a51e1297428a551c97166a68954bd444657aa6d15224f44fc744fa8f4d5a8b7534a566b14ad8b5a39779b86ad1c5ab252b0f6918f92f20ab32957621c4fad450b565227d470da5153f4d1194fa5c43a958a9d13e1aa9325e9f6289f28e4fcf459c645ecc52a51d2f27572d9)
(k 8 14 0x52cf44f58a42d1417e74d155d9ea3ab528aa38a9d158a6aa746296a4bc9da2b346691d3567a47d1d252d52db0513a2edaa5acf692a927a514979d33db392fae8b70b78fd1c575ab290cfa7e8e5156f2f29e5bcc6a623f6725e91951af9d33725e5767a74d1cd69a22754a94ade92b30b6ca5aa4bc5a65f535258a292c58e84668a4dd6b670bb5b91d58c91dd4e9a78d731443aee5e56cbba539152c6ca8b23a3d4c9ba5e5a99a548b384923a889d60d2451e8a1ab4749894a47473a53a514a296b475dd767a14b3da6af4a8a8e4c4bf5d909147c2acc6ccc462a6ea3b067a3153d18aa3b369b2b))
(br 149
(k 7 10 0x106c535413ac5a88bb3655792892d1eba13aa3aac8c55ca3c8e4a18b699a8cd3645f97a66d767aa50d99b8cd26b3b53855cf453d5c4aa7b631b35dc28e909d6ad544ee8f35b48336a32524b5d0a36ad5646b323e247479291d256aa27c66d5d4b5767ac1)
(k 8 14 0x62d14a294d8f9453565227b4597d9c928c934652514d1918d928459cf494b465f5d182529476692f3367a5c49eaa3053358a5094727ac50a624cca355124dc943563a92a47554a9d24bc6c9266525e43a24b9a545da84ad96d4968a5163ac51454994d5598597963254b19af579b9574744b9b3639dcf4e95e82ce7b1f48d2f25f2968d4c2563e2ad479e84eab6c523f3d0bd8fd44aeac7479d8c50c5a8c8cc293d5e9a22553d54c7e6e51cb4a24a394551d7ac51ad3194aa72d2469224f89f5455da3a744e9a25a57a1bc9f59aee5f490c5a386c98b3d0d9b1e149b9287917a6aa8e5213b3d2ae4dd816cc945e94213aa362ca6762b66c94e4ea5c5a68e27576b318a9ea965f35))))))))
(br 130
(br 79
(br 144
(k 8 13 0x1515949991d366ee7718a873948f1cb452b6c08c5575b22aa68a9f3360ecaa4cdc999626c8b35d9ca1b25da046c912c94d5565268a31472cd4c918aa59bcbc15b4f9997672a8a14f99d954918a97cb66eb728a2b4d92fec53966e304c9395573b2925de66292c59d8a0a76c518a346cf33a78c516799a946294ac92b735978d92ec9db14bb87353cce7e3156512549949529714e6b264cccb295a1775996d446c92d629775b9b8892769bb45cb53)
(br 146
(k 8 13 0x9c8d9499095293d4e456cceb3374bc5aa5e366ee98937add1c535020ca936a8bb2ce3658d819b9379997316a60b54ab0a559c6c6ccce8e28ed91b33718fa88d598ccea60e75328e96942d5182ab97859b14599928f13353d4c29d334989cad68ed5182ab9dcfc99a76af9479785dcbcbbccc4cd6b3b9f9314fd53491374cdb2849393e9474cc9da335b2767dae927266629b493d745dc244cee751a688db144a91b52b65512a49ba36b59e8cb2d5392a55b35)
(k 8 16 0x51d3b26e9eb445d66f3539459e5a3448925a998e64dace924b5ca524a49b2a518a9726e18ce693936b39a850acd339f92d53c6892da4d1d6e53436573a2a733f13f9bd2449b94628c53654a3d8d95256735af9673949a967a4ab6a7ccc4b66a4ddca2a53539666831a25db4cad9493995e18d36b397858a9e99896d1e5ed12ce9794925b695dd5ba3accada5e99cfca8a8e51e865dcd7ad9479ecd4a4942e5a9c6c9f850acd3d1b2bed6cd1182e5938a72ee53cfce5998d916665cd45f5b2509a272c9c5167e729498da869ccce8e49c599cb335b9472dc4053340a8e28d933f16ad12665996db0cd464b965e5253316a14f6f6c89729eb629d3114e69ce68e2d57751c60a9e673f27251ec22cc9fa768b359dc6484895448b14b90959a6229e49933a3acea6534a99472de5e31676b312ea9a48a72cc64cc5cb1d)))
(br 84
(br 67
(k 7 11 0x99976bf1764493f225365692350924998bba991f24b3fa38d14c65ed514a1b523568bf3e8ad3951229d42811368d9251771f46e8e344bf5151b91a3c40495538a7569429d11a24cba475aa1b244c8c42d0c10ea64067f335f8c92a73313f64c7c8dcbd362a67b4c49e93b2322542ab)
(br 85
(k 8 12 0x54d1d11a5295380c947d23e429ca9511d429ca8918219b013489549893a5419cca5fa7b25225b2b3133a393d9b8a525c46e8e6727b37a489522642255479ab2ca99314059635423aec4b9fcd25788d1064ce3ad50955b86b339744aa6526d127e4cd0a2747d4943492747338c14fc908dc4993a679b8d9354c14b9ca9b068acca3cfe364ccf726e5bcf646122b324649cfd272de3e2774727f3727f272de4aa1)
(br 73
(k 8 13 0x813555707e971aaa7394598ee4b8c172c6c3391d4fd2e57eae3054e72ccc96a4247dbf1f93f426bf37053e3cb58fca29be3e3963a4de422028f4dc8eb564b3b1494d4e58d889345493963a4dd355242edab3f92935169a99259f99c96cdc972a69aa9e3f4723a8491fa289dc866e2cd01183478d93ab70ca20d276a91f395324b50a32ca79292114f532a71d19672a355a3548f24f1b2752a2dc9dacc469aa65162529cb1b24a8123a72a3d12334a39cad51ca7b0d5c5a9f5314e5da354323)
(k 8 14 0x2050108190cdc579270cd66699071b05dd2566295369d05f598b14db5429efe4e4e58e9373964e9088f404d59294524a44a04204ee9ba4e4b9cb1b23e60a369d979ec2f868d24669a31f4ecd95987f22ca3a3d962254523d7e2ed462049d11e4ee2d272933b538cb162b329252d14469ca525631b142449ca8112546912589ca8f1461774959b5466a74de236bf13a5245ac7e6e939cab311268942af28c64b0a304ee5f91214564cfd359ea9cf7231ca1dd251671fa48bba8e1fcb71f25a4bd4fa49dc2265a5f95a85202af166a18d832c04329768d93d6ad2440cd68a2ed674845dd25350896891f6a982b39b8a14d53ab7))))
(br 89
(br 91
(k 7 12 0x4252d23aa2a122665b6727650d748c91f49939508d196b944e9ca2768a50526509594e65a2749b9ecb19dcd472a5a2b49b499563968a2e31f2a33b4b66f2116212a4cc7462a0d3984a5a908c50ef1b23690cdc66d152246d1d3143b926cd34d3a3348db45cb49)
(br 85
(k 8 15 0x1392448f94a9d1218f9fc1fa4cb185fde9494fc91d3ede58d4f48c8eccc6e4bd33aa9332929a9fe7627434cb448906d913acb23955237534d42459b3f2767f11f6698246d969d14f8da76476669333d1c8f8914eece406ba142b1060d1d1ed90de23e8e9da46939f8a3ef53b5566a3653b90c9ca3a624fd49b093947536568b1a79474048fa4c89242b168899a7ecd2a6b56a8a39e45891a7f0ce8ea7596495214fd8337122334c13f860a745893a809fc8934859225012029d658950ba916c923123cf97ca3a673b14799a634f49a5c4d53a47c509226528e51d399fc659a195190d2b56a86560a9c48d4249d261fca4a4c51cff2d5f982e5)
(br 73
(k 8 13 0x6725c90a9ce52ce4d84e71f4f72c6c8fcfcac867b394e72ccc999254c499efc7e49492a3aaf2b93fafcdc928d14f4a9cdd3323b8b2f92523634a3a67395364e5372db330a31fa791b0ce1b85f19cca4892d28b73a094f3f283353964f4713a11681296d5339334fc92a3f874b880cfc9ca3b5f538d14d4812429fd145a95a68b5484a6a9d93849daa5b11a494a76a9a29ad2c0cf3f6a9274ea8a8b4ce8e49d1d2a690d2e6f3b27a90a6a9f89153d2727e4a98ba999e8e33e5f49c589b34f4ecbd87eaf8deaf9b8ad47491137c5a7799147c59359da9f7f28f3117b9babd2e4dcdd97c4febf3b102af26f275385f2bdcb23)
(br 145
(k 8 15 0xad1cb3127f3d14f2525a8497f68a6a7289725a669aa5f9cc72a8f639fa9f1f17e7289d3951a2fd32315023965a4dd3f3949be7c669cb6353e3e314e53bd2425c9d0ca91408955893d24532315534bcb152b641fe4e4f66e53953a3b2c28b09a49552c66a908aaddc516ee58d1e7f3b1064e96f4ce3a52460a8b1f9b9552c5214fe4e49d3d182671967526e3ad551d24e83538bf334c1729ecafa7e09d9ad6c6ca0c95938d92c6aacd4a89b3491335697651cfe6e4b46c8d52773258533c1adb49095cc92d47edb3fa394713a4849d1ce0ca48ea9a8d9909948fdb52e6f)
(k 7 11 0x13a81236a515e6cc9c4e91b579362751bb3881274adc6e4e77142a28572867e6891d23667a4d1cc193a47c6ca3f47b5949364c69711da48addaca5909219acdc7291f2e8de274c549d3727ea726e4054f6b4095513a93c0472a6472ac66a5244ea4e80a4555237393954a7b27e909211231f2a7331fc809223551db39dc4e91fada422766b2712280cdc9f890cbe728ea9cf73b)))))
(br 144
(br 85
(k 7 11 0x15b531264bc7c4255ab10ad4991abb02255ac1538896c849912ad8f86b93760ab47d225768125ea888314e1928956d4e3e2151f588a5225b28b0cb5569a29ac93691a2a2c923aa9a4c48a9e662148324444ab63e35ca8ab4a8c749158a54a49922553b14944ac4a55f849ab582e5)
(br 169
(k 8 13 0x139394539cb351162554ec913f629cb6b1ae5267212a40a9d92345cb3b11a14eabc7cab8696093144ccd5a23f692af4d15b5b2ab3f6288fa667346c8f2b69fcdda2364c546c15a73ab89b27e7353ccc1f9a753aaf1f2629f94fadcdd2a56cb136429ce62b5031f15b1b4588fb449dcc55529a99d25ca9317e459963145fac468abc98a9cf626e4accc6bd6c5b549578954fdae5b66f5108f98aaaa4b9527232b629c8b3988929cd915e9fb1502728aaccc6ca9f5b14ead8ad98957a4d44e59195b0b14fea32315a17d4e1cd2a68ccc2c6ce2ed71abc7c56b952687)
(k 7 11 0x773945f95e7b2665d9a6871ae5d95e524e54bc8c999514cd264cd51589495d8bbab4bb8f8a7d25cab70952ece5b78933651f9da3c539caa1881518ad1a2568afd19dc28da2525277b2933f91851e8d679d9510bb689972b49b409dca4ab68f8c54a949595037b10252d9d6f372aa5b893326762b4b54bca4cec56902b7728ad15a2b56da8977adc8ca8ab6b75d8954ec4ad244ad55b345)))
(br 154
(k 8 12 0x3d9271b093668a52a73f5a949968a53344bab68b1f0852b456cbd535d9514dc49d4d8a10ad710abb146ad58c8c5268a9b899292bf4f4ada98bba934558632585452c33b1921cca749d4e3e4b4a6c7c97d2636e51b24fd393d93958899ddcbbc8d3a27f2f2b2a8cccadad25a4d99fc7c56e725466723a993f48d2713f3669a54d2f569274ec7e8a295232473f16e91c9e6e136658509ed7e5796ad916a578a15bb146ca4c1b4856b8ea524559b47d4895ab11966989b8c8cba487b62a763695)
(br 114
(k 8 12 0x12f0bf324af49d4c4ccf63554549cec438b4d4cbb498a1cb4a4a4d6e1132d266a11134955c6c9793a24e8e5aca4d1c50cbd57190b72c54622c38d4d5e12d68ac4688fab5305ae2dd2a17d312627125b5b27a988b19ca32950d5518b52aeee235622c4aba9d257e106439dcad92a8b0e29bcfc20d27535697d10e49dec68cf60e2bf4990e772924b8bf6dd465d93d4dd573f0d15790e25cbb498c94f5575302f5595e1fcab24d7e524935da2d432314e14d5fa545f92f5da26922d4c10c95f8a760a267a304a48a496a932aea6bf14624d1fa9a9c9ba6e631d)
(br 150
(k 7 10 0x5154d2675b29498842a4e3e51e47534fcb095b51ee30915118a2d5775391891cfd6720256d4e3e266a3d9ca38f353576376928e54ca6d1e36535318e8a3a3ab11476bb1428ca14296abb91d24498cb5691f938d554e36292bb1773f15a52d4e4759)
(k 8 12 0x9f9774d554ae92e47d47a6c748e89bb5e8e8f8d54fca8cdd8a26f234fd774925ea991e49e6e23ab12ed573d23ea49234de364dd5d93898ab42c556a9da449a475728e7e2ad1d2835399b342de3e18a895d84993f2264e555498fcf45b8ad8fd04524959191fa6c76a22831f4759a912362bc8e8a9c8d0a4ed4948a4e662b4b7142a991a4bd5a8526624ea626ead9fb342354a54cc95595a4f55e34c8b5c5495ba463e1235691a9128e4c56e9786d2b646855dd143da6e47cb4d267a2631d27697931a9c7c979694b94b1b2baa28bba4931a9c8e6635458c8d312964e47d3b15f2323e91a1c919ec80aae5891f5daae7eb5))))))))
(br 140
(br 116
(k 0 0 0x0)
(br 157
(br 144
(k 7 12 0x9f47c4993f3d24a9a84b96699a7b2526b2d5686ba7a35e67252bf355e92d4f466e2d6aab2869994d628bd1874fb165a4ccc517b7d9aae424efe9a95f4b491966cd192959ae4faf44d52a5993eb56c84fab4d79e845a4cb327c235262ccf629d3e7312b2f4f62b51a2553e8113fa6ae58b45)
(br 149
(k 7 11 0x51d35554c3d8ca39b35716d6c9476686cd1c2d34755b369a59eab3f1825993f3064a594d9aa8cd1aa4fb669b2723e3664a48e6a23ed53369b392c66993513ec55994747eb251d1f50cd32129cacd7e60c84d1c9494f3f5191f27ed92465bd1d9b4519a17a598574f96eb11164fa9e8e594a39462e566b71729f628bd05759aaca3a7db32d)
(br 154
(br 79
(k 7 10 0x2965f61252cb196896dde66974c49993923d622728f51acc5ba622eb3959d7c56e7256d7596d3c6aa52ac8bd314b917ad54a9474a4d912f3312eb5588b94c4b316a3db5cad975999dc5a8b95ea5d473f)
(k 8 14 0xcd474ab2e499a129f89dda909beb545d56b2925aa589d4fd4666d148e91d14766cfd561572ae9a91ce4629633f23b330da5589d91ab5aa1ab395c8d51ed090634bccc4b9231ed6a628ab6acfe8a952ae274bbd9c774b877ad8a352cb0ad458b34568b5ddcd5b3ab3459f93d23ad5516122c4b0d5d4f56c55cfca3d365abd13a988756c93333862a8cb13b85ac051f2033f5397727ea70d599d5e460ff571b33f28e53ce5332672d27e998672b5aa9d2ae808cd566676127f290ee51d9a4cd2b4549880825334a74e89d5cce4ab93b0915a4769ea3cb44e92a66d156e2f448b344aad4cf8b13368e28ecdabce467e8f091336696751cbfbb8ad58cfc568ad58cb556b3))
(br 159
(k 8 12 0x1ec6caae932ac49939629395a86aa4ca3aad9a0976aa4ca396aab56c94554b55595751c9cc04ad6a9012cf4792d346693329cf62d43bafcb1498ad55cb46994735480a3480a663568eab6696b56448aaf632ee55ab499d5449d1d7e1227b51d14b688fb569a4a4c515a80aae5a16ad51665fb1451d26cda2b446c8499ae56b56aa52cb5334a598266e042ae8f099293307549d1c9298aad968d52cc559332cd7e244ad51d9caa9b224d23a3b348f98b59a2af48096799a8e1679cd1e9a354b5564599a72f0d5368c59984ba4d6ab11aa6297a314935aa8e5a314ba9275d58aa3a28c50bd6c9e459cbc2cdb25158a2b4bd99a544b68e36526b11726288159a8e4a9f)
(k 8 12 0x4749ec9ccd1aab2ce43569b091aa6b93d9397dab84123e8f2d27aa28a3cb6ee514b727296a5eb64b4ab0c53ca4e96a12d52e46689762d169a28abbad23569b0125b6d13951456cb602514e35b2e567671aa476c6a589d304d9122cd13e94ad64e4f666614b4b145adb23659b4d29a66d54a3c9672474496ab2715b9cd7e8a09d9c8b184a8ad513aa2b149ca8acd68892a7ad923a9eda48fa7a60d14a2a7a475225a563a393d27b474fc2492a7a27d1fa2ccd7b49)))))
(br 145
(br 114
(k 8 13 0x35cb32522bebb87badd149ece70218a8b2cee6af28abc93a4d67a4f51257545157411268db98b721cb9272ab57a844ccaeabf45928a323c47702b9d149d3891b5149db692f5057222443dcd8fadaf45991aa091b17e50cf45e942895589fdf4aec6d3a31b5f4fc318bf9f9434588f5ad677717f1da291d2f437a7572515632be99a7f7750653490f658e92515334feaa4e541adc7ca48c5ae97a4fc8eae49a977aa8adaea76fa274b5b127b159c6a3e8d18a5f9731d0c1bd9669fd045f8932aef617c8f15731598ab9fdde8a22c98a3aa09a331672a1abcada8ea1ddedf57)
(br 144
(k 6 9 0x4e6b64fc5eabb79177ab8f6576835b62d145dc5eae6665dc1ee8b5753eb7350c5a78cd4792712abd2d55629c46b168b3d)
(br 89
(k 8 13 0x18a928c53368a46d639e8c54f5a35d05dce5aa24e99b56aa355331636ace67a58d094e64a1ab0916a2ecc55561227673471ab3d8e93d2aeafd54bb4768b49266a291b4ce5e272a7af8cd2fc6694584d6cba8d558d3a57cceae334b52dd09a7cd4a29b255e8e47e732b2b2ba8c5d1d9a51c4cd9a97ab2d5aa97512abf28c244a78fa662f559a3b368a3646cb34629b32f12775929331223b8d599d5c49ac697272a79a9551964ac9c24d229ca5c49925b694d4bd7b471774697a589393d9454989155a9e7b3f)
(br 74
(k 7 11 0x3153d28a92ccc304ea4953d649254893d56cfc364a7a393f8f8c55167a35667490af9ea3e35456a731f19b33499622bc356934562b44ad9aa334d50ada29772c5565c9ab3f8f8d99e892aacaf1dcbba5cb71566ad5ca29aaa799cd4a2a122bdb255c53cfe8f2b)
(k 8 13 0x8b5fab266d14554c55168f1d0bba296399a372511ba2a673d2b61ab5b84957a2827e3cbbdec6c9de673528e18b1d4f64e2d33d8d9274f68a0c78f28f7b26a7799d24848d95268a5891f36453d1d9a2aa5accc66977479794d2ab454d6b2304569837713b2f1b25aac4aa94ed59ecfc8f945a392f28d593367e51462a8b4717a629aa3174766cfd3945cac8e8a35a8a320c8d973aed6c9493935499a2d258a15709236aead49a91b5ace5622ab4708db152284d146ace49fa36b523e99b35264d4b524e9992958a8c9fa8a35672316bb3d2ba8ecbc56897559455793351b353ad1)))))
(br 163
(br 114
(k 6 10 0x9717a5098246d2e28662b70896bace3051e9f1733993f4ad468717a284e64bd4625a44cfd313066626acd2f4a159aac17a8f599438d93f4c494ace6693)
(br 89
(k 8 13 0x47c4d52e274ce6323a238cf6b08e27fb34cce64b3663986ca8c8e2138317a8edac1d57a634b97c6c8ce2851f4ba6c4a9556892d2f67e10693271b29e850b565a59ca7928d54f42f67f25a0955514ae8c597a373d267251423c9624bd472d948d14ac97a572d5263a285614acbb8e64dc6cbba5f339aa7c688d95e99a4b4cd5a95527f3d14f25bc93f958669a46694e3353abd32e3a13f66d14a4cf4a4c746cc9682525555146cc94a4ad652144b91625fcb4cca5b2f4ac66a7a97cfc66a5e9e8fe4f4cd4e9631b2c2ab8cd2fed25dcbf9fcce6aab2f6a78cd4d89d0d5b9d24616929fd045f9a25867ea4ca64e4fcd124b290cd33cd6362cf1d4fc586ef3599a4c4bece3151b2caa2ad333346ba2f51f959391aa9496c94cad5fa495b25e316364b6677717a3363f6323e8da6c9cd3e6ab7)
(br 104
(k 6 9 0xa5cac95acf1f0d551a872f2d2a2ca4518bd35652a092f06acbee6a31454994555cccbf3f1aa94af23a8b13149aa5a938d855d8c5ba4e3e4753533469a374517d9ada45fe8b3f99a5cb4a8a4d59b31)
(k 8 14 0x25a9fa628712d5692d4fdaa4fd9aab2dc8da8235462a8e5e5643165a2db2d6acbe6659d2f2666acfd3118a2d4c5998792c636979a8271b296d344cc4ec125b311433f95a7c6a9454fd4d13ec14c65628a50db31b424a2a362fdaa2acbf3f10e28a635b8d932d3e36556974c66a9527aa58b5588cd8fa5e35469c7c2e53a5158b1b0674992d5593e19d1db4ccd2e988a29134d2d33114ec1958c7af65fece32d254fccc629271b15694866cce3a13a5565b3326662c6d2f6925a979294bd6c9a88334e5e4b5124b52f4d23a8da5632d4397853c952d25b6999b06ba49c949b32d424669b24b6b6354b1c76d2892b629e128f8b58d96999a5c25f274cd4e46d3365b0692316ab3673519b41282932d29a9359792fb9a8c4d63f6310e2b53e5053549b4c9a9454b4bfcd541b3ab218c9aaf2ab97cce7ebd))))
(br 91
(br 175
(k 7 11 0x28b294f48da5e7b192938a324ca29a2909cb333dd6c9ea9246e424cc9f72a56c12d294929a4a564cd2f90a24336664ae521a29f72cc439682576524e65e17b414d5298d8ab9a294a4ca11824eaf66655e56b3)
(br 181
(k 7 11 0x68a424e5672d1a33d1824bb949eaceae93d12d4e5671fa490125b1f95893acdcb1d272406c24be36958832ce930799695b9ca4272ace3f3525e809279e89326a90ace3e25f1b26b1fad8338fe49eeec2acd5b72d04a78689672f2931f968b325aad9a259d764e50ca4acdcb29)
(k 8 15 0x28b330b3a2d7480a3f4914599b944f9ca1a25e98c9f4b88ed3ce55995713a59d2f331452f4b3999cb631cb5b8f94556c64b96373526a598b9515ca4f501156e5939710c1abcccabd6e3e4854f0c12f5664593ee58dd044d6fe8d95b2b75d16749939638f8b309b99b05cb2910694a7a28cd33d9392f49aa7c68906242c54f9ca7bad95b3349eab75d4ac8d957214492d106bd3958216c56af4e52ee72e8c18da220c9d5ed9ca19a68b10a5088357a7d2e4a53d13972a8e625245e93a729495551d13ae5bb8d5133b0a37350c6aad252123ab0d744eb973e5f1a29493daea4217dcb271aa276664d67a5858a314c17295d94d3c80a524854b8f92d1dca199a6d672f)))
(br 85
(k 8 14 0x8faaa5567aa2b3493a8a9eb5495b94ada56534872c757272a7095568b348a5e3f3524e4b5398fc749592b9f92d16ad116a27dab3f939cb292664ad456a9499e9214ae4a46cc1729753945e9aa728b5394f73f19a5aacc366ce72c6ca6cae6a40449567334ae3a4d49a967331aa5ecfc5ae3a6ac9c57a92e594d7c4fd7a29d1f4ad164d52b4a892b653d4f889305ca4d4ad9ec891cac14193517a72a7cb4a242f4c62f53e9711d5e9cac10d71af3526ac95e896cd5a926b252853e354bb689cb3f9996749c9389f4752e4b54e72dac8ea4a811aa92a5a72d648f8d5ab9012b52e5859f539cb355993d129a69ec6cb464f4bbc984fa1e673f2249fcc4e515a66a5d464b4bd2be9592d4ff32d52ceb5890a9d936f2ce95850ccd7b611b296ca6872f)
(br 79
(k 8 13 0x4cc93b553d24eacc949f982e5286728a7394366ce6b9ca584f73f0ee4e89d539cab399a57350bb9dc878d85ecf4a4b564e4fd5d2ea5667e59cd66617b3372ca45e9a2406565a53599c749a91b4a58a4a49d5e897305aa2cd2972927352d713a973944a67a969cb5907735e365ccd49a897969ca813a9491b355192949aa1aa6f3257b3d2bb1d17a9093f27f5bb59294f468d6eb32d1b29f95d4e53fb093d56e3735b38634843246648497a19cc9092e83252d3252a3286e54592b3943267f2908d1b2b52b4e540825abeb2648d99aae46ca5696b564a106c518a5e9cb1b26a1aeb5969cab90c596ca46cb55432f)
(k 8 14 0x94a8c51a0c99a3a2355eb310159a6c44982204b5af44ea65662fc59a678b23628e52af1761c5669b3bd9c6a8af20cb5a8d7a4cc4ea0496dac94d6567271463452b0bd969dc6297b614e84b26c69ddc4d93f26d46419dcadc9daa12d831a3275cd5c9097a6089d44a62d70d1d08b39a8acaae6cd21b3acc9635cd0877258ceb3102a33189b2bc48566659cd4334c6aa8ed6972624b93151b9426d8a3657a285ca2cc6988159ad4bd396365ac59b446b992bd4ace519a959335e8c972d841bd66266d157c6d3a4752b18ad124a1472db5ab264af4e5948b31324592ac51664aad420e5a5753a6caf5727b0b55c921458a34c49725a6aae456c37a5e5b29688912744e8a34ccbf3f11b649ec5393b3113a3254e892d631a5d7a34c6ca4ab91a6d54a93319294a8dca87))))))))
(br 141
(br 116
(k 0 0 0x0)
(br 144
(br 145
(k 7 13 0x2f4d95245e99a25e5b5b11d2ec5795687bb8c5177931d42d71f516b844ca46b95ac51ae59ac52e2b6c5126629633d17aa48c52b6a677176e5a2ca497ab35bd3c316ee53cbd253495bd7c9aa8a25c5eddc5eb5e7b3f2a23666a1aebd2b6d99ecdc9ea865deb650d265e95b57e92e5)
(br 91
(k 8 14 0xb362d144f95a5b5495dcb43150634566e515aafa6e5244f4f74d27ac127a18e5e9ba5c5252696acd8a3443f982c50e2ad5d8a7ccc5ca93512d29bcf56224cbd72c743245eaeeb62ecc5afa6e324bb19287176af2729b8f89b72cd4648fe334ad23f334995323a64ddc8fd14af8ec4c8c9ad91d9ba926517a59ae58a24c9ea949cb348fab5620cac518aa55d93d1332d524536a68527a932f5cb412924b4a2d269e8f949af9450e25cdb54929f3d5e8c528a890e24dacc53e3a97569454d42ed5b2d528adb148ed245ecf4ad5a8d1525cb29)
(k 8 13 0x59d373465aad09796a6abd1b2cd3945797716a9b3ba6e2bc9b6b87326ab11fd2e295ca7b12ba9881998bb418cd07345b155a4b4296dac55c9672b66bcb6922eccd989ca87122698a531576b88bd8e9291b25d857a958a4dddd0e2ef3527b1d27a9aa3a7729a4f6528ea1ece13fa0896dfe52ad4e4bb90f1d4b9410bdbbacc98a92bb72a4c9aa66337352671d18a8eddcee20d331b28eddd0e2cb254742f5b3359b949728b9ddc5b66a8ed9c35e5a9e881324346ce938e977a0d3c61e529acfca0b96a61cc5e9533258a99c741aec5adcd4588a556d37628d7688c5296932d10645b965e9f0adbb8d74f449c746bd069e5dcbb4a5419f849c75414d5ca26258cd452cb498b3496b965e4cc94925b389ac96ee871256c9659acdc498bfa4b96be24d5319a54d26872b64d5273723e49a5c49b96d6ab)))
(br 142
(br 73
(k 8 13 0x52495292b51495b9ec89177a9ad6a3a6e9718a3368e999479ec8c5bcc496a62918cd26e92a92465b8b75949ed9cb2d7c2559747a994559cb9c9c91cdc67ea747a4acc948c54a4998b3a3a472529731ae88717e5d67b4f129a7d9c9196747a9859ca53d27ac52f64896a2ced347a4af49b9474b9254f44f68e3366e5127a9f5997798cd40bf539892e2a6895596a14c8929e93afc44b35664cca4a4ab751d36e5)
(br 101
(k 6 8 0x18a5249bcd67a2c4df230ad1334ea5d7a8726a32535979490db4d30468a5c31ace8e9f17a4953558868a9345214a8a5459cd53aab)
(br 87
(k 6 10 0xb727aab1014f50639cbc628929dc8b9ec8ca996e2af0648f565706b4f956314699ae5e91dbc2b4da3152216680cbcbf21c91cf68abb16259c5bd4cc7c8e9e4ae6e14d689674f4f65f33)
(k 8 15 0x514c2da454b04c8cc535262e51aa2cdca3444a9cab3489294046aa74cd09148d66c52a659b96f6354951664eb14247022ced61b57647b96d260c59aece5a28c539472dacd129b2913e59aed6a224b122c62a7c4bcd45aa52a91121366dbd8ab26cfe31522e54287b0bba9a7c9e9cb2313634c48936b3b7976b73bd24a6a8a52646988a9cad1654c4bb45354f9694a533246b55485cccd274dca9a7cab26e406932f48c95a6e354b5a4d1d662464fb1448e92b919b3172cb422d3e4c5522dd2e52525558915988922c45966b9728b31576b27a98cd45c8b94f6d22acd3a68ab1bd674708f558b94b949395672358898aa436b4448952ad162b35d9492cd3128a5267a94a66d128a58a669509f4c666b94e8bb2dc459074d17e2669fa69ec5253b2313a27d22b3049b492f10b473968a0f69d9989548a5d8abd))))
(br 132
(k 8 13 0x4ad5d4fca995d9fa925493f59c8c5758a2ea62d1cb728e9fd4d7a54cb3187bd9b2cd0add4d8a5d52ab2947167694dd4abd979472cca9a56cd14a4bc62dec62da6ba25547a996130692bda0cf454e5e2c4d96692916636646a0d25aa4fd5392d344a45baa65654797cf57a34468a932f48c5755b416a8b70c14fea62dee659cbc5757a59c8c959669fd058b451b22c4bf3654a49453563496a8b1147589b251da36d0656cc94345626cd2425c4aa45621a34d4e8ad6ccf57a4ac9d1474a94156947256b350b659a15e25d7a872b626e97919ec59547529454b966b71925d8b7a3a4c9789b2b4952c54a51d66127474ba7d8b35)
(k 8 12 0xb109fd168e4f52d257455594d24495d156ecd2d6599a2256cd52e9a9eb54a2aba2de5ac5166b58b4adf2d28a49c7d49a994daf9692ce8ee52926889d2d56647ca6d25ca34499afc6895372ab427d4a27d2e59ad65a16f4513f2d62ca49596654d3f2cd8a4c59a4e5412a64e566d5282cda694936452547599416895b4cd52cd9e95318b491aea17285ad9c4f937530d15aaa4558d7a9b945aaa6334b5a49cab396cbc2d55251d6657c57cbba8aadd1d675313e1bd59b368f3fa08add0456eee9bc8cac9594cd615057a56541a4d1cb98b348d7a535451365fca4bba4d7dcb25)))))
(br 132
(br 145
(br 114
(k 0 0 0x0)
(br 148
(k 7 11 0x2fd3b28a54cb19aaf45f98529f3f2da58d4e5a4b44b6a6589ab6d5566aad0b15ea842db3f54ca1a7f219692b2da9db4490af4a7ace8a4ec51cb4a79aaa98a758af493a7e5de9e8b24e9fa9eb39ab145396e1ec9f9aa5152b46afc22522b128ebd94795a7ea35e8a3354a5548aeafc5768e9fac49fa8d6725)
(br 163
(k 8 14 0x5b4a88c5364b0d5e4a366aa1775155c5ed64529b23657aa324a628c55eafce9a28366df59554aaab3573a65b2b0d7344c56a97d4b561928b12ec5db446aa54abc945db163a116d505b2edaab3176d1a692b1276aacc5db46ab492c25fa9e35552524c50b19298aad18b4f162a2afc50a8a2758b615e9893146ab12d92ec6a956b1276a498b1d2ae6cd546e5b258676abd14aacb6564dc4ecb54529296aecaba5a6294aaaac5a35d0ab928932adaa17d6ac956255d9a0d9a28bd6a8bd55c94b09ab499794918a68d56b274cfca797a62c62acc96aec6c94eab17687176b7978c512b59c94a78c53c8d943cb6b217aa725a4955662c8b49acc569a262add9a3542de926898b1d2c6548ab5e96f95c949fd556353)
(br 143
(k 7 12 0xcd3146aa546aafc2af458e92251576bd19a334bf928d54a942a91aa588b366949514bd2a6b33f05bab55558d9a2b5555895558cad4a8a796e55d0f2f16392d648eb3456ac57a0cda4a2492a54a127ead54d4c3569213ac5969572dc354c5abafe8a32266d5eab2b157a494996949aa949a684b6e32f14962afe8ad1)
(br 173
(k 7 13 0xa0c84a4955909cce957d4f0b39acdc9692f2ce6a9d17a2f45e9ec4aa4e6a34692d529e43d4c68a925566ea98aa9a23466ea9cd4aeaa725a8ac4a2a924bea620cad26ea9a566a52555908ad13b5559b64a998a4d68a4bd539689baf451d24ab24e936a8bdcbca92ce4abb)
(k 8 14 0x13a8b25e4eaf4b313715b5362cd44a955599572c458ab3535ec949ba7e4fd53a29695566a4acbba4b545fa4296896caec228b2b19b3f54e4a27553aadbc9aaba2b46897a29d66749944594e29d5e5bd6673a28a1a4aa49cd37a994930674d142665e66cd53a2cd75166bf26a928b7a4cbc9ad642454653966956a97315f492922755362cd4aa94f5158a54e931d1453a57a59c9448a8a4d5255192653cbfa4b55766445a57d6ad24689496ad554d2aa1a349be9575d66e5d6a7351579b957525aa55d49a9c956219d53ef3455846aa6b4919a4adab550a6cd52a58c6514eb19e4978f6c95e93f257372575759c95b351))))))
(br 143
(br 163
(k 6 12 0x1695dd5b5c42c383b4cac948953346caf6b1941abaf4d1bb8952ab2d516d24b6b75317a699572d77712b695363a0e6b1aacb1ade7627b6956e83490e65652d4f556162a0accabd4d273f)
(br 85
(k 7 11 0x5249e92ba08d18edacb99714852b59cbc9f93f26f633998327a8ea7f6324a8e94e7316e8b5987324e8b49cec5686327e45e5d2e4ac9b2439f5ed3f2d25992d90ddd4e5551d182cfa2cbb28b7b2b3635b96927a94d8e6e32464ad31d506af53)
(k 8 13 0x26eced31a695a0c68a6e4ad3733890abc66a429b3b9494852eb313a4954a1672b5e9ca7b25639a1c6892b628c95e9ca18c39d9d9729b573950e4853d2a44f55abd3945e97527abd316425556231abd439cb2919a9b8cd549452557a55da272c7527531212a64a4ac9eacd8a1933d193254757a34c59afca76a9ca394d313a5eacc4ad3759cbcde63463e97531173f19a5158a2c5aad114954cfea2922a92d2524c9a291d48af44f4a9c955a23d9321395273b25abba5e25753a08525667f24a912faaad16762ccbd394628bd486a67295c68b5652474908b1b4490a54b195abda995c5997a4b54da9b566e4dc59d4c448a126d672f24b291496694d6a949929cb3b40863292354f24b942b317a60a4d3ab7)))
(br 148
(br 157
(k 8 14 0x4d53f2571d27e49c942c5a22ccbf17f3f92a945163a9d25a15b2d1624ecd5a230449a94c1adecb15a5d6c65768f5b1824495a50a9e7a2844f95ad914ea313fa3d164abd25659853d4c56d7a45a8c909b2b33d8a3a7ebd14a56d3f4dd4657b449aa8a90acd2614645a5c45a94c117aa9a6a908a3a2acc9d5b8931cc59a8624cd7212a68ea6a4acb4cd4fe4893d90ac49f966648892d86d0723d97b2d4b91a1fc4496c90a7e972568d2b9474dc489dce62948d4ea8d3ec516e49462cd53e24b3f28f2b18b35599452b44891b255e8b3549695fc5fed29f9c44b6d33705ea7e5a556bb5b68b54e5)
(br 149
(k 6 12 0x314629459f8c529d4a51d532ad6660af48ea4a9b9ca304a5394f63150e3045dcbd534f8a55b956af17e116a56285d94ea52cd7aa116649451a9462acd3e2f556d9)
(k 8 13 0x6749a9cb813649e9ca6c8b5c8462ac65b5333a5085eda49a9a2a3968a3147356cd1cce935c09b2175b6c845656290da49e95596b643156290e06a631451b446cacc929a22ce972ce6aa9af68e9306c94abd9e868ab442a4abd588bd3454625aad2964272aac51c50a4b815e85753558a7b6913e59a8c4497a5289756c865ab713f2bb3562a3a6a9ca29535354e526a6a9cb5f5593d26b6350c5e9835f137aea6a909cb6b5b8aecb44f53fadaf49ab668f272d2b594dbd969ad93d2d35b13d44b4c4b92552a8cc694b56e8eb32da9b8a3cf6b6d1ae8baab451a8ac59091d16996b444b54a47545b4925a69254f6b6bd3266c8bd2f8d91ecab399474d94764e9e57acea6314bd1aaab125355ae4b84fa954e364bda3d4c346024b6d2a32b6809472964ab39f9cb2f)))
(br 144
(k 8 12 0x54c4a92ead24e474ad9d9d2bd0ad336761c66a74a944aea64d45ecec9aa7cb79b9353349aab55652537334bc912ada8ac44d4e9ad9459e92f2cd5a54d3d52aec6454a2955aa48952b6824dc4fa5e24d2fa9ab66a5f459cac54edeb2b245ea7caf892ea592296573d24b499db644d6b64bd514f96e18395cf55156e764f49dd6c958a74395b15b3b499352929acbc68a7b3b4f9cea64bc46cec5965e27e939d994594d99792f4f8959ec8ea4c49ab653a7e7673a2b14e5)
(br 146
(br 116
(k 0 0 0x0)
(br 157
(k 8 12 0x64c3fa94335675317f350cd5995b659933f256599572dcacaac5ea7e8e192bd2a659a4cb71665ea7c5997aa2aae7aa7256528d59f89123c5e94b3719aab9e8598bd4fb549f97aab26b37a3ac49f98215a52cd52a26b2b2563ab549f8ab95996a511e1b5534d556ad5983254e7b14e4acc94a92d56aac33992935e8ad2ccd509e9e5662254ebd4fb645993e2cd3fa29534d52b1775e966739b8952f4a4a6ab7079599475ea4c9f91a9f6ab14e5)
(k 8 14 0x15749394a3caca39cb37173b095625daaa29851516cd6ea617a50cf49e9b2c1958408ade068e5d94752af453aa692354a2af46aa8b431aa66956a3192529475e953539f89fd1ca51b2812929fd153726e405027b26e6a8d54dd4a40a7c40adc58a561834729e7e366ee938a54daad6672cbc3d99d2ba6ccbd3e2ee9f2b693a38a55b94927e2cd3749d1c95a7c61566a6addaa4bc9314a95df44bdb2abcdd5635c4daad57166ad951a68d79fcbc5589f59caea735)))
(br 142
(k 8 17 0x2ace91069f16e5fa5425f49a89613168e9eaf4e5146346ae22c9fa39ca574c8d24a2cd4e5979534f4b1acea9d1e6e28f2f4dc9e862cdd3f35396d2970a79d95516e60eab3bab93b5a4bfac274d24a99d3572bc6a99a939b96113b492d34597851a76ca15d2f2a6932ec54e7654d2f4e66ea2e14a4aa69addc4a895a48aaab57d9ada67a55d532c2b493d55c9cab961bb8ad54d35b4cbea252496cbcc0a93372ceaea933b18a1a49f2ae765b54996862b557a5252749da68e72acc6695a555aa2a73d0bb25565a4d1d7a1ab374bcaacf5511a559555a4d1d6672d34959372f45489d4acac4ed267a4b4bd54c3eaaa9e8b12752a25eb362d268ec1)
(k 8 12 0x2cb2d12d2f67674a3c2cd6e2cd41a3856cd495cf4e59d9d234462af54d1264f53e4f56e18aa5979d32d396c29d0c59a9ca2f4e51a25e9669313d5e856cd4b1cf58a72a7e760a59acf459a9b515b9d33712da392b5b82cd262b53f4717759ade6a29ce512b59b1440549598b32fda272a4c8094da89555368e72adca48b196a9a1a2b39a9ca9f9d8a3b445bd2468a03353945995a51da34d97b54a68b3256bd9e947969495346ccb46695b3d9d93f3352d3565e284ad2b680aaad519a5054a2f567379a9caab)))))))
(br 142
(k 8 13 0x11f2a49f2a63356e4ee8e33502574cda6b445c93e27553353425b9472dece51eba2ee93152b716eb3cec8f96949d5c40b2ea62de561455aa64b92a66ab315a5f89d6aa923349796f6713e2a70b5d1325c95274cd4c284fd1ed22dc9f3a4ee8f93b57cac2c6c2335262553e2d556555695b9613568e5a4af979d34959c9c66a92524a4d4c5ca536713a5a92f9aaa497a6ea4865ae5499aa7d694b92909f62cae9a33662344b1292a2b34234993a4f21a43ca64e94eb146292b54e8a2fce99aab43b8a34f956264cd49ad5672d)
(k 8 13 0x14d4b45b90ecd25233541a689d5342de82cda289316e5fd4c5b8a5ab4c5a3d0453ea72f9682756a7b10a4e922a516a2d53a979ab449da5e628cd3a69a14566d05a256c1b5aa5653962d349f94aad2722dd8a9d9aa5456e724aca9cfe822954525e69ad4499479fab65a4fc7d1a32d25ead9a855d4c99cece916a56cd64aa92569a9355265a356661224eb144ead4968ee9288d4b56b2f3d84ed9b4d12f5059b4512b351399a866cee7f2519a5acb5562aa96a6a94ddc3ba529b32654cd1a59164d49d99cec4a96aab27e96941a589d45d1d265352519b4513b271aa958aab56933914a4e95b2d5bacc949aab58b74ccb3978bb0999a8d5a08b394adc5fa6a27ebf94a4ea608d5faa67b262b729a9c94e578975ba4e76e5))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed1R : ClosedState 112 238 (0x8000000000000000000000000000, 0xaaac0292080000000000000000000000000) :=
  (br 114
(br 128
(br 106
(k 8 15 0x5fa6f1513b9bc844892f6096f1122256d5516b2f135889274d62a4f643372a2545355f905569731f9d91f1130509b88aac2d2898889b94a6abf9984dab48a92f3715a5cad686c31c60bf8896b272e65ee9626a935f9495ac7c5a93e23557379daec56a8614b295f89f2fd4320aa0addc649cbf1439d926b55d927093bd863c78ee45ced4714253a7c4eef630cc63b9164dd3f11049ced6ae312e18c7727d6a24d7f294d84756c5f89cafeda224a793a349394e285067f14a948912854eb715fa78b93193e9b55c6c4d5564bd1fa0a972b)
(br 136
(br 113
(k 6 10 0x1564bb0c57afc3eb2c24ebf30ccb968cb0fe9bafd1a4d53aa529e26d8649d375fac428f334be3225eaba597d5366ec1)
(br 157
(k 7 11 0x126b1116a7adc6b97eab0f64986359c54d4d56cb13a51956224d126c49afc4da85623156ebb16246d1a1035d5a836932652052e24eb12a4a555854c143594b44936ab2f659e4e47ea29aad5964b4b5628c5266a518a5a94a9108d26cf65262a235374b88d52ac49b9371ee6246d2e4b4af52aa44693a5a94d54a257ec3)
(br 153
(k 8 13 0x13eb31534995b97b2c29a5e4d95e2cd5365865d1d534bd822934754d7eab1562fc50a7c26d9a24e915faad66b11365052d1576324b591a2525294896252d148cc9cad956305373159adc65855b2c5294531afc5f9df1e22498afcbba8e3b25e77bd92960c4deb660dac55d1ece16c3ba0cadafc9493b19236a6d0498a8b2d20a4649b4e96794d2caca8a52c9bc1945a3cdc56e4e515419b89bc188c9fc54afe8e2265eab5983f9ae5b49165a246bd3c4dc39df929c5989b8aaebfa988c94b55accb0cdc599459ba6d3ec3)
(k 8 14 0x26cb50da5368a4dd2f4a522cd176658fe112b34693654a946088b5288912e7f245524643fa62a9658b54a8bead4a7a8ecb4d8892d4265822456b19232a926e9b598b329493ad494a9aa95f88716696a658ac30b34f8cd26d264b537252b6afd861fc2be915f8bf44a34a914731896d7d6657d3e9b55ac454c93aad7e5388d152c317ea2a945157e515478ca45662b77729eadd7c9ca9f474dadc4d893262a7cbd9651497b2d5626c66936b35896125b6d12319232c52b6a6afcbba8e5cea659d538d9838f8771355456a58632969568326aa9d8d4797b2d874b))))
(br 113
(k 7 12 0x18650d2f968c3aa8c125a9eb0e6f212566b855943595c8c14bc991265fade4e51d5b15e96ccc5acdd871923230d5a4bcc32dc9927d72234c1157274ac619833752c54265264b49dab496a94a9464ae9319689b27e764b69259d26b516a830fa4de76a48b12a65a976192d12e152a53dcec48adc61a4d7e51cbf5544ed6b4b4dd831b)
(br 153
(k 7 12 0x13b47c2957eab08d49d3b51d2f49953439212836719a93d4d56cb1279793e46d6249c4bd1ba4a5acd2433155893515274c56eb305aedcee2bf1b2363bbd889296ce2254fa991b2968dd0c278ef1f0be4a4ee4fa6cabcdd5a08d8c8938da42cb1594de3290d24a293a9b96da5c7c46a3eaf11298cb56621a8da94ad0e2b52525b53b8daa48ca3ebf97347eea4ee36ab8a9a6a44a289b8d95390ac57ec3)
(br 157
(k 7 12 0x9f58c4f926b71825faac2fc234af1b17e73275263d873438319531b55b2c50dae13f37c7c8727d361366091b5f9cc65a044da754a5b88dafd56bb182224ab5288d23e9b076a524d35588c126c24d6a1bd4a89236a9658892a498cdc93a6c4c4a545945253353b927b3aa71f5692714da4a72b123693a248faa57ec3)
(k 8 12 0x9b1965f8852b29160c9c368a12068a4bd2948b34a28ab488b3152a4a459ab7093598b348866a4d36b10872a646952ab65945156b30b7a2a0e5a32c9b16e4facc65a0d424e54711a4dd14bda8acd49a9497a6e4de822a46f13654a94af96d9ea8359658a7a241fc9b52a64a99695f5f4a7dacb726f59a48cb25f1f2736719656d3d26c319a49927304cd5b91f252a2cbd9646cb50eeb11272db1b96959a496326cb5d6e3eb312d5a88b5295253d778f977938992a65ecb119658cb9392922d538f9292eca55663658d319bab5874325e5d89f2ec9b5891928ac1559271438fa372f51c5164e2ce5eab65886ab32718254c7c9392d5256a2cf7756d4da294524d224bd39b4c6c9b95b5de4e56459d7e364bd6b8fd0d874b))))))
(br 134
(br 116
(k 0 0 0x0)
(br 149
(k 5 8 0xdd2332f2dc5055eab232465435d943a396e465572914754d562aeab8e842aae5ed5)
(br 161
(k 7 11 0x51d1b0994d8cd8dadcb284bd954154898b2d922dc932629eb2cb2ab582c319652c90b2cad619316acbc24d9253e661664ce62a0aa4bf996c125a47d2d5cb549389facf635641c523316594152d72c961ca4b2a928f9492ce663249365a36ed)
(br 153
(br 97
(k 8 14 0x4fc99232c116b8c982a929a52b2454a3211b19196c9b9a4c608c564c7c326425a6636523259abc5f98251d92ed11d5955247c8fa4c4d94a23526cb3b498922ad60854a62cb3b5930523a7691d90a92324ab9c963a0cbca989a156c1b584ca6d4a464995467e106295573715255d052d6b889324449934d09b22532a6cfd8a13ec12a4548c14fe32830834c89f4952214552b513a608994891954a34524a96685499c489fc9fa8a4aab598ab2622cd3155931a6aa465d564fca582949324a9a6a457f111194ff165c57bb397b2cd3fbf9da2a4c14c73a58c9b16ad714a4c552bf29658e6eb3889273249b9059fa9b6329abbd3ca5aa731a48afdfc476d649cada9abf372ee9fa6367292a5d3eca53e5b29)
(k 7 12 0x30494a3a3068f6724f5308ed9c54d4d5623aa9a4c87a392997a944fc94cc5525dcc6d4e4e2535f23a69e4f53498b0df43bc9d459783324c98d9c93d4d3fa3b244c926ed12651c18e228e9dab74d953262659af114bc88acb1d55c6c46c94cbd264453e23ac114954942bf1368c94224d52cd558a54c4bf11f4db0494952cd049aa59a15b82b34c527e94afd2228ec14d854942bf52c456e27ddab3))
(br 165
(k 8 15 0xd130cc916626c930bf48a8ab35b94f26c5a9526095b4dd22b3262bf61c44a0a62d51864dd66b29113269244464afd271d156ed2a697897b055627e21c6fa9cbc9ba325ce4eab12f8e84bd6a8726294a464e936484ba444ba645ab04a8a8251e629cae4b4a8298b243156a2ac93d35922a49b608a299417e7f1926e979dc43a6d325ad47149b5aa6a3cdcbbc6c5fc7cb9a332f48c44266322d5524c593051364c66e4de5e264659385ac9c98cbef62f7372332fb488f93197aa4c12e49397e25e331123e3064ec948ca586186c92522d54593a36ab18652cbddacb)
(k 8 14 0x18266aac9c9a23059ab7093688c19ca9464844a45524854128b6560b0c24e9327cc952860b342457ec955893ad444a9424512a91365a93154b2c4b94d5ab144d844aad52124a933454a2d220dc6298ca54cacc534ab54859cdd3148afd864c44db144893661afca289d76c98dcd59a78cd8f8cd306b6b35bc4466855aa4d124e57e62bf888b92ec2854eab97b545a8ab2dd7e24566326ca16a60972c316a5fb5460adc61976c9a484c66ea0b0c54d5643b259616ec12642dd275f996c9282a949c744b966558b35b91d4c45cd16be4c6a6ed))))))
(br 130
(br 113
(k 8 13 0x546a6a5ac6d727e12297a56931d1775ba5ea9d3ca08c34d952244a527ead5545793749a896d9aceca5865d46663267e4fd632c34b6b88ecfc4e951acccd864fd5118733a2c6446d422947b978bf1396bacc5fabe4647523558a5a76bd3253e0fe4d92b4913a4c87d5a99254c6448962ad61cdc97923a292116d91ab248d2b490915157b192c626b6da7ab2ad61856b0c6e95356a9490a6e7743142244b6b5c48aa74f064a96a33b8f93335d59516321ae911ae9da846bab22668b519189b17eb8a44528bd4c8bd2fca548d463b3d15e979479992f8e8adcbc65cce3230c56a6a2953654cecab87fa88cb5352f54d4e3e5bd472975f1429dd6c6b9ab2f16f3914a5d8a889f54ab4adcb4afa7586275535f96f571ae4ed222853b52d0e4731)
(br 141
(k 7 11 0x2dd372952460d044a92726d426092327da230c9b4d642484ab6ecdc3d8cb35d0e0de9b1494daec5f943a2a4e2a59b534bd264f4ad292cb1495894954afd8619ad109561afd6f1f19611ab72ad22345362849f32cbb0bd50aadae13368adc9f126cb2924ca6c32cda2ccbf488dd32e662fe8aab668932d4acab4ab32425d66990fea912e4f8bd4887113ab5122ad4cb5c4e99229f1110a44a454154afd8719)
(br 153
(k 8 12 0xaf15e9dafc5fcdced24e5e93156c66a629bab7195faac12a4e84dca488aad52111558e67b15288a2523192b6649371f5fb0c13649942ab608915049babd7a24cb11365e96e126c112aa4aa49ba8557192d64dc7d7e3349b23e52c9b98a94a5936b16893147d2176acc8f9da1ee5e0738f8a9989daa549890c7c64cc4aaa622a566222b32875f30b839b8a0aa5314e98ba2c658623f450c398ca461d4d0e4f498c84283475dd2fbd8932a4c359c6556cb)
(br 145
(br 89
(k 7 11 0x292b14f427449aed4b58957310e29493a2654b618cd2855617b372b69baad7f1923256e6252e524a4bb56d7f1f119b18c1a28c198bb4264b72ae32126b198857b04b1949732c45ea8642dd0d74dd624dca5cc54ad1)
(k 8 12 0xa9129568ad445224dc39a53315884ec6532d713758895117294c63e129bd9ed5b22e32bf23211331589194c8b15093721c2a63e20e862a66eaf688b111e2368b1f1ae47d0c2f4b127d5e52cddba11a49d3598ac4498376634358abc54c743da3ea55faec235622358630d6a07164942445531f1863267e45c657e2d4a1ac48f962af2b69ba942dd5e4892952cc5a206b0ca8b5791f4f54b451929ecec9bc7448a6e5b8a9528d158cc5ba76a8c5094a4d55e4a53d16b311322ed43196b949292d74f44d592549626bcc4318cd9f8ad6b800dec50a2c00cfe6e49d31adc657e4dc61a6f55193494f4619825fcc5daab))
(k 8 12 0x147252c328b3d0c961cc4ed13a61863559191931d989db2f1664651d978b5c658737126324ed15293a996955d3751464a75871f2a29394535c6b99a939793126a1cddb210c14855a32d419e929a4c7c49e52505831932f57e6e1773726e97a65ae27ea95fc6587430c94843d946d7136d19b8a1768952845792624d36d128650ea652543a293add15e2c4a549afe3e293372533126225298ac42569298b2498aa63ebf222a48958fbb586375271ba58cdd3d986242dd55cdc3358249c31abd920d1a99ec688572fe524ea4c399468752911324a96189776c7d973b)))))
(br 136
(br 116
(k 0 0 0x0)
(br 153
(br 113
(k 6 9 0x3eaac6b986bd24ea912755986c917a50d844e9062f51a57d3b55c948ca6e4deb349052aad8649cb72baa96499731)
(br 152
(k 6 10 0x4ecb71aeab1524ed8aa32a64a6325356d49ca0a6d196b8c92a69d98c4dcfd8ac31524a5ae4958a344c55b923284ab58acc8c9566091f4652251c49b4592cb)
(k 8 15 0x18ac30cb5085fb0d8a46da3410c561c8ca4966325974b0cb5586b28ebca3f3f2e6a594755acc449822256ad713a225234fd564fe524fd9228acd48afc4753a8d84ea668ac5618c3112ab166a5848accc7cfd56cb16630d565b4add1646bf26a146c3a2b157a2ccc32364db44499568e8ab489294d986bf5bc645ad462fd452a6a4b5cbd894e9c575993f304df8aeb3b589fd1646132b3a3c65862daa2d244b55232d922cccb5ec655630c509461831961b5cd14fcdc5895b2fd564649191259d5258afc4d8e648d3ac5618ada9694b0cad942b113a94adc22586284a96baad6617e5aa4455a7e75d3f51e6e96aa44783fb35422fca3cdc62d2d221eca754af59725)))
(br 113
(k 8 13 0x13b14b371429195126c579368d5341235f469529a936a19bd5464a5e26d42448c311ab10bf58a546ba4ea19bd242ec3eaae4e2ac30e8b474bc6ba8b4129635cc3a2cdd2d5e82de8aa3c9d351672f0af55cdd821af3749d53190915f87d18689246559458ca457a11a6522a3a9f491a55822778d2ae89275522545da969dafc4d92aab23e91a5d63250ab48848b253a13a91508911e45f8f27d10a3264e4da243fa854a276c31f4448833e9241f5867f244a35487117e892856331)
(br 157
(k 8 17 0x5b4292c34ea36c514268864a92c362d0465a362a4579529513fa2b14a49371b12acb2ed7e295423151b186cb1ae62aed6b552928d94d2fd76324a530d974b29222c9d628d75d895284d10e64eb154723173a98bdaae465188d11a48d3254ab2c508ea898a2fca94ad258654ca348c9396d4a8992fc4b93626d7f4929a91aa45193ac962b0e3f3718a55894a6d4f2524494b549296bafc5f8bf588bf27552c56191f1295a95650b5cc52fd761cca128c5a98a136ab60860cdd52c365c944dd3604ddb53561c7d7e1aabb2465aaacb697b4da6ac36b864aec4dc4eb24b58f92d6bb0d8a31447d524dd8a52e6ac365cc44692a2556a4c53626292cdc4a943231831b5589b15691264a9926a16593128576ed)
(br 165
(k 7 14 0x61d4c5ad87192ce6196b263538fb142de62d113659bb4186bb186b3628b32deb609161c6461c9461a4b5b131515871f5f8c32addb2315e8f89351c49d4e622532f09959c6c244a959a7f37131292a6b15515a91913aa6ad5222dec55b55126f19b4953a2c7c4dd6a2a44ecdd1f4892f4dd8325618b328a912528d8979bb0c619271f0b39784ea4587255e8a526ea9aaddacb)
(br 145
(k 8 15 0x2daafaa22f4c3c28ab30ee689058987a9254a144d54a8a5225459a86ab1f059548a956cef25162162651dca6a3a8954cc439a362857622491282a15589488955aa45b57a9128aaea65871904ac648ca6291618b130d7a14259a2582ed29a18695162a1a48bb2ae4a1fca9988a12c5da2ad1b4a45499a91149558ab9b8aeaaeb6c90c3bf93f49461d166e516b6bd27e22eb6b7146ed8c89b8c33ddac2ccf75b15b618bd51a2c57aee3ebf2b6b58ed4391b2748d25d7a1171f2b7253b69a5ad322444ec941dcf623d171f186a288d25d7b195985166f194c5250a96196f1f5d93108b8f8d72ece74529a4c91f648c35e9633717a8f08b8fa7546c510e28ac957937294a294ab759846ac48f96eaf29546d1)
(k 7 12 0x598c561d045244b96ac5618a13156f550a6b0d7e16b4d6292d29a30e5b536b89b25ab768cc4b391613e5ecc5a4b0ed6524c558c9aace8e224c5979a22b6b3ad6c38fcdcafac2628a7a86aaed1562cc871969109d59b357a64868b341ee4e55a446895b3b6bea3a6d6e2f44493ec1122b4aa45c69e2ab2fad89bace8ecb129b58bd5a68ebf16b25d3227c975eb158719)))))))
(br 138
(br 116
(k 0 0 0x0)
(br 113
(k 8 13 0x57d355352f27e558ab97ddc4f9563248caa73761d8c9e941249613c8a11868b2c222e82509b6f648d41908a1b0d2f2b75f0ab9bd4cfe5dca1ab7234bd5329292a7b5f48c9c122c9a495f2beb91f67b1d25a5567e505192932312dadc9e7a4e54129b2f928b949d4926a97d7e862dcabc8c8ccbd5395d64618abb59415a537a995b46c4d55737af92d2869ba8493b265f4f25630e6e2bf371864fd0ca895796db5722fcaf936ab928a8ae427e469714d93a6a4b536ab2869aafc60a864be4e9a936a19e93f2a3692875f14264a86a6cdca694da1abf41a493d1924dd4b5112e54c9f3fd0c2854a8d26eab3b)
(k 8 12 0x284ab2dc60d7d531434325e4c5572b15660c8c8d92335c94cad1f272b12929b9399eb057b1d094ac44e66e4de5276b049d8c592885156bd8ca3e76ae64647c4ba76b93063ac30b928e468d9439889ec8e562e51b76838c8ced92877983238f841895add47231294dc6da2d523611f3717226ec35fc648ca765d8b725f1955cac30c526a22e68235672a39dc7e4623c8da464c656ab26e95a8c4b49dcc656cb2a2a48a9c8d76525864dd971f8e85c8dd658b968cac959a2275973117e918cba18aaae4cd2bb3195c6652c9)))
(br 97
(k 7 11 0x651d43aad44b956156855c867246935a9931d0f255992214975c8652449554cf44b935549215acb44d9575995e55885649314cc8f9fc42a455246c4baae851331f5c8932a32d13f5d1271d5a9f454a46498915a9252a4489129f27a993c88912337123270fa44c8d56bd0a08fe3e26731428b5498ab106a9578ab8f2710d62fce24754544a457a9d)
(br 107
(k 6 10 0x93244a112250cbc438af49d1c4888512c4892e6f20442c8d7221552ab1723d976a38c120c95a865e2bd569912d1f5562ae964594b4cc91a9737091a5cbd7a9f)
(k 8 14 0x27e67470bd2fcc9b08af24c8726d82324dd24a94b057148d2c11f49488932ad833f149193479597317b7757c4fd1e664fd77266af2cb75918911471f2567d182b397d441674b4fd8216674d2c60cfd225d52fa8850af450a1c59e6658e6e19333af8cb3265e1f4a191aac90989585929f05d0c2856497e60add73590bd488cb48ea228299aac5089f2ad7b231512457a4ad4296adc4f9425bd1d722accb17ea08995249360c8c6096f3317a4f96b55cdd5f450e2908ab48883284bd1224da4c9fa462868e97a6499ab65ed75918af286be97aad82142b710ea7122438a1afa5eab64891177b2c8c1f5575f0f62f527475fc9c143234bcb2d7d475ca3a2855523f3d475222ace95f88eaad9731))))))))
(br 116
(k 0 0 0x0)
(br 113
(br 143
(br 130
(br 157
(br 159
(k 7 12 0xf6d922a64c642ff77648ad6b98e2fc5ea8e8e2434731c4e9a2d74689713a57d1cc7122d78cd446485452ec90d14bad5561b36d15a6bd45869b0d76c9a230d93350ddb38c5a66c92b52e24d8e2f49348e8ea9)
(k 8 14 0x324649628719268a8e1637b1dcb3b197b4dc43d1ebb431a26a8c951c6af14f65fc975dd37d78570e2871863250f774dca4d1c3e95ac74893d556835128e5d88730daa1046d64aa43250926cf63249b1224ea945eabd262a2a51b29b1475eabd0e2a29126ac92b4bb61c6c4398e2f55a1598caf5ae354dd2a2bda396d18e6b8ad2a4838b1b593210a1a4943aa82ccbb5696aab23a3fa862d5369aa95a22d4bf2b2bb6a852b44a1485190828e8ab296929b303350712a6ad8e8ab29438ab69351648a514b770a152cdc2aef6d72c657c64658bda1eee24468da5216b89ea966e63d457b152f629eaba98a8c74ad2a6c94b8c3152c93b8c92628caa4aacd6ce17a61d2c3450e9748d8f33))
(br 152
(k 8 12 0x16315ac9192618bb346a67f09dab8bb1eec6344c9a5adc5f9965eca9d5c56a9b5128f4b6489d2b5aaa914a2ddaa54d929b14b5b8ab3555230cab95753a89535acfc292c32dc32d2eab23acdaab752466597727b5355d5c9b84dd4cb355d36a3330bd618bd26e5ea39595366631a6bd442ac87488b5545863755ea9137569aa9ba9c846494959d4748c6aa476d5b92335461af41f89eab57a6adb45eadd5235d472dac9344d5087a9a8f57536a32d)
(br 167
(k 8 12 0x1225959219343bbadca4aaa50d2d64c8ca18c7468ddb4a7b4718e65d4c2a68751e8621c63cbd47a8843aad360c73ddac529a24393f42522ab2c699a6c9fa5b4b5bc7419c975585725d2651c48a8e46d4446d7aa9107354394b1564aa4412d3d5688324c9b48a8ed511b31841c6ece1ad1b2468eaae7ebd5babc49915166733d89fd45355589aaac459672f2a347b1897a6c3892f22d2a92aae86574c9cb4325573f19321a998f25ab6dac63cbe96d715755854cfe96658a5cfd63c19572cc4f58e6be9c4bac652d356be3c9a890d2c964fcc24b67ab4aded627f431933312f1bbb93f27e9998ea92c6455674398e485af351936bd0ea6c3)
(br 142
(k 8 13 0x2dca98d1544b7a5cf42936352d6e58cd14dcdc488916e9532dda25755110ea33129164d0c54cb71934d978d10aadaec6b79b89e96b51292910974dd562ed6ed1a1c545f97628ebf378f614ba8937472a24dd4d261931950c5aa6d8648d431b24dcdd6715126d923251961a5d562b34b1aeab24abb2fe316ab2ee86246c7772d23d9565bd765b491a59495dec65ecd935e876b09da58bfb1d1d6f3f2a23252a146ceaeaa6d0d51688b6d4428ea231d62bd2a2bcb455b2d0d12d75527b592d74d2474b5b86cadc48b253630cb74bc2deb377a18b597726cee1baab9f848b4566b71565dd6e970259376b55986a9a5f6725ea5b1ea333)
(br 107
(k 8 13 0x1370bd5bcfc9f8e629309bd9ecaba8e2dcd59faec9b9095eeae2f446a335113b3512662cb6b79faac55e6e4d54d979478489ecbc31ea3479696d4d456535b5adc5ba6ac351e7f631230635bc2521bd891485662f69319261a5e7e524d15b491c252d48451cfd76454618e6d92f6d5316a4b2536193154b45ecbd471324857a59592c345d0c4f6a222cc9a18d53253629351286c5a2ca1aecb6a6aab19261a6e5a17a932a21b33526ceaab136a1b0e7e2b2bd2db512f69b90d4c2256e545aa2dd516892320d924b47f2cb3fb186ccfca4871a8a823654258cb521b68a1c84bc8c9b696f2d1368c85b5a4c35bcfeb34b)
(br 97
(k 8 14 0x1933f2ab232ca91d2c56a6c96a7a555aaa92aa6493d4dcc956d441bb55488b73555a5d95355cbbaaf6564d0c4cd8e4a5359b935233bf1199fadeae5255727f652af4d2af35c19092a259acf331294d6d73fbb92527f6d10e4deda9b2668acd44395a4f61225d4d99a2b51a9d8c8c8b537642606c226ad931d2114b33509190e33da8863a6aa15855111921b3550ac24f6a283b185ec653d2428da67431378c93f9e85b22d4b46d49a19194f666c928646d539991950cb79fd8d225b4712849f9219b90ed52825b6a2dd09138a864dd3d54af55a4cd4315250d5cb9d9c50a46c727e5cd4bb593f91adc50ea691a1d7627e99a846ca128aa449b95a9ac8499d06ab59)
(k 7 11 0x92a44d110ec90c6bb23652d6d50ee255d433f8569a25d287652252b6b03b1773fa19370c95bd2c3256e9bd0ed6ab1566595554492aa67e2dc92b24aaab4ba932bba18b750c57aee924a53fa5c8ca19522eec92c6cb1968712364a5c688b1d454364d5d562a2a1b449ea864db25275318e689925b4a99196d1764cd0c94aa46c9a264a6d0e344bb14c8da8691a97710b348daa48d3d6486368a556f47)))))))
(br 140
(br 157
(k 8 13 0x2f44898659d7731e7e9992b938c314d6e9599a9db3f28e76c9c8ecced2b529a9a92b7693d167c893f39acb4d6a8619db4d4d56a1bb4d5ec845b6aa9e873a6893c753a1933504ada67e99c756a475655eb04b294b127755a8b12d6661824cad45dd6b759f8c7ad452cbf5aaeb3f28e5d4b5938bb2be4224cab9fb74a39ae51d3224d5ebab569a356aa6157555493b567b512fe246bb9e9593249ba8e9a1b4a3b68959769797e2e5474d13648a356a244d115691986b93122b38b5269a3174db6b252a2ec48b0428e9236a66c91462fd3221d86b94e8aca44489594e942d713d4e95652542c324652495acabc2adae64941aaae57b15)
(br 163
(k 8 14 0xd52d4b2c745cd6463b5c8ea626b84bad58628d4b5bcac5e9ae52ccb18ebba68a3b58b33b6af6316b43041d2d495e9ba768c9286a5af4ae94b428eadd3b6ca2f452ed3654a957304abd45aa11e4dd2c59af631d369313630656b75ac9c16f4b2fe9a5a4c38695d6e9da5456b1725b63a2ff4bacac74d5876a52cc116b516a830e3a2c2bd6bd2eaa59e6b3f25a9a8c3d944aad4d525a5aafcb1938bd16b2d356b31b1aa35555a58d53764e2f42e65a2d69ad530aaeb74edac8d54adaf21)
(br 145
(k 6 8 0x17a6195d2c2bd5cd645ad77a897b475ae54575988ab5c4aea2a35d82bdacccca88af5a8b5608bd3554b6b8c117ac32e25dd7ad722a5aae6b33f)
(br 151
(k 7 11 0xd5296768edcaa1c4e9ba4adaa76d344adab71256aaaf450e2a5aaaca88c7a193731e962ccaad9ca8ddcc799c744b4a34cd216a95548533137b1c557a4f5434ac6aa872d293334eb5c2bd6a356a21ab4d3b64331)
(br 187
(k 7 9 0x2a31d35c49d9249d231b115b1915476865c6669b0c12d67e939632b2d72a31d282ac966b79991d23a6bdae86ab22a27abadac4bb2e7e27ec9555638d89ea44abb24b5b5e8615db1a449ea6ac935e66c3)
(k 8 13 0x29b6727e90cac95895c54aac6caaa573faca3b431699589696f2b18196abac918e76d56b26b895ad45a5755acfc60cb63b4b302ae89bdfd57969354dc9ad56364d62a31c93acf4d16a5c58f7555e7f632c6b392b2452e58e6e52c2d67e6a6673718296a5e3a17e57d5d3719297988a8ccc5eaaf2d2b251c55ae3545ac74b9d644acae1fd213784accd21121acc572e1bc99d6499c76ce9716a565221db59648c1574a596b338ecdca5a5652d2d9892d2569fa2bbfb1d5c1fd334fd155e8d545495ccd3ad7618cbd348a97a456dad708a9da63b88c9374eda6842b249597a831da915c899b5499a7ebd6bd644e9562457a274bd9689b936b3ad432a55359fc749a86ed365a37555356a22fc48936772425fe54a35acc56f6b))))))
(br 138
(br 157
(br 170
(k 7 10 0xab5653712ab517b4392f2fd8e63d53bb963166bf9b93758c9baee60dedaf430c15f8c1559322b5925d59128446a36c1a18b9292c912ab54ddb46496a2fc2fe7aa515a5299255af4b53f84c8b552ae4c912a324c75caf51a3253751)
(k 8 14 0x48490cf42fd59c8856d76f6566ca5ac9c929a12867a575a261e934327a68cd4569914e9a1b1db46b8ad5ae3a61cbfa4d44b3ae6254b9509672ceb95f9592b56a5cd912ce5ca25652d55659c2f6925e57f1737556d646bd74a497353172568d55096a292ad4e4d755a6ef630e5258ec910ea9956bb33b39126619875f83b2cd56d7a18c92d29eae45ab46a3412caae843e1c5db1eb2564c711d5c6ba2f6d731eb28db697b29f7731e6a4f57b2d28717b9e98f5ed7f770c8cf5592fef64f49edeed2d727a5cb1ea3230932ac326d21977fb1cf44896988a86bf0ae49956a3a4927524b8a936d4d45fd0eba59c64cd69a6055d2ce5ee7a5fa5f63a9851b249098ed727a5fab6a337))
(br 151
(k 8 11 0xcb3049b848936c9306aa9526e254a5648b75ab44b3ad21da87638d15b94354e6ead12db69575066a4f4d1a88b516ab78eabc586a6a18b0d0eaaa697717964da52d18f55a888726ca0cd42fd8f432ae59cab4395563d4495855afeaa2ae5aa0ade9e2465f8bbcaa1c59d0e5baac968edaad342a73da88c7a19dabdacae46264658cb1a568db692358d2b9a9334d8bb1932b24655dac646d363a8843aecb194a8b26c58d1695aae86d7)
(br 169
(k 8 15 0xa4c9d432eaacace0af27ab94d5d5672925ca1357439574bcb492a92634c95c9da6345a951649495dae6b21452131a64ae4b8abe9e4f613412b22f687bbacf55146325635fa42286a32fd3d8e8cb84cdc8ea8628c4b9563052b672daa4d653d256bf969672925cd646a9930917249592255774fa09754f496d6464c749ea82a1d3c95a3abfaa851c9c28e4e7b2ce9ea6e6eb71965dd4f5f99f19655ddcaf2db4f9e8c921cb8a925457b1d17aaf055a950e55d2ab9acc8ca09552845e96ead0ab64ae25ea5491a5a172c95568287ac95555c54597379e95524f414de4219b93a6eab26ecb25b2b5fb0c49ef64fca52c68710f092bc255925fc75563b4c32ee9bc75963242d5929525a8724f214d8aca3a90b2450e7ad113793af51693)
(br 145
(k 8 11 0xab5b42ad73092c31d2e26c8915e8b750d734f143aa96ba8951286a8b5eee4dc286baa8b5eda35cc74d4b5ad343196b8db69f3d2a2176992ae8655d432aaa18ababdb45ddddae2ef438e8cfa7b512aebbd0c95cd49a956b7a7afc43a7a2e67e55cb897b6b0c65e860d5d0f2b14f59a5660cbf9faac5090e9e9694aaed6e17383172bda1c8e9ae55d72ab9a88b32c3c8cb2e50f951ae8e843e0d72ab10e8e98621c955caf6860955e9933d13db6ab44a90eb692b9eae6a359)
(k 7 12 0x3168712ecb46c4d9db6318796cac55541ac9355467a90daca88fe4d89e9db434ce82aa9339bddc55d16959274dec62ed634ceee4f551097a1d5435e67410b959d2a9e94351cb45b67b37b5aac9b92e8d95595941554ed11dbda6cbdaec5a9ad2eeab6313a566829bccc64967439274ac6eee4f52114234499d65674a95951a7b2d2c73727a90a3a2d54f32f2dacd542f4d7acd06d6b7)))))
(br 134
(br 107
(k 8 11 0x504c30b7608b76a93f5ed2c264c1a0841a644697ebd9f93d10654aed4b99c8c2f4bf418c12dc68e522fd0ea51264e952bd468a54bcb43d94649d165645b92e51a565610ebdaa49fa56b71465358727a5896d4d33153438ea5b69b4b4db24918da52e66505464e45bd45224d53315256d549f93a5692b4b4b5b22dc519c5256889513952892a45414aaa46ccd45a52da9c9c978959986b48a6d924fc52e7e9ca445067aa5ccd7aab)
(br 167
(k 8 13 0x24c8712346ad29ed1ca58872551a256d29eadc2dc87182979189eadc97b5aac4feb2b38b79ed4cb49756e86ed9ca4d646eafea7272a22566624b696493f4cdba5453faa93f1395bdad2fa5c742a695b748dcb5411bb2f117234391b48d2655cbbd4cb68b59acbd565ec97d9d3f127a3cac9fa5b535babc969276e94741a4a2de9259d752e2a6adc4e69ab893955a5d2a25ca1a5a49d6f831975a56f6ba5896dd4b1aa767272556375925a63a474b4394b26a93951d1a54a8d267ac3)
(br 147
(k 8 12 0x1692564ad636e959968b196995a7b4d1825ac7464a562567e96d646eca69658d1b2ecb4a66c9bbb0cac97e2ed864ad6e2849aacaa19592d657696495930763167432b261cae5a3545eb745db243592531afcb892a12ab52fd82932a2648ed11e60a556a4ad3f5fb0cb4aa22fee23252a18eb560ade97471351b3495f92bb3ab25d4625576756455afcbaab2b38ab5fdf4a8a222d66b736e8c92929f949494a230492af50a76aac55a52324dd438d13249faad464fcc14a93f6f57eb7161494a2429da37499b250e5453f5fb0c3268e494bf9fa4e96142609a3752964996d2a264d255610ebb5bd5c605462acbb5fd0e5b53)
(br 97
(k 7 12 0x296a9a1c96891a5c50add47a5896d4ece950915b952bf095649daa8cf4546960b75ad2e720b7a5a54a3afe7e59cc999c742a697b386e92996d9d0e59cc1b1c4a9db47a59359e896cd44b90ea95fd8c96a7ea388dace7713624556b88c9a6a5c5aae2a6add2a25d470e6b894ba6add7e48d414b67a4aca3ce4a9cb45fc6d0f59)
(k 8 13 0x4ac5fa9499176c93b45f9929317152c5fca54db58b8ada599db4b137432529ecae8eb7192345465c4994a8b7146c94996315796adc65a4d0f530e6578c9439472dc6099287a59411d4875c6b2122b7283711d42ed6e872652b231232fac657895294296a64b1a2af1924aa6d6e2ae5ed2ba1c8cbb8c9abd4d0e146a5dac688cb5192a3250f5312a43c8d2eab1925f85fd2d6e50d4b5589751ca398e9318252e9a304b55eadc54c68abc68a6d6e254a34baae7e5a42d52f5bd2e725dc305924f460d2e46244a35aadc12a912bc9b5b95348d0e52d674baae671d)))))
(br 136
(br 118
(k 5 7 0x951873925c90a82a118230d3b93a4252e72ab2ab23)
(br 94
(k 7 12 0x5551b33250642608a4ced53297472d251e9725ae855c969a5a45f9834b4de3b2724a24451a9492a7497b06668d93d2e46eabe4227a9523aa555672b71734890a49c85a68af4eeaa27295272a4a95558e9852144deb2a52ef212ee91ce67a2ef214e448a7b5d157556ad4448e661f4a59c921555aa4ec64c9c64cce4aa9)
(br 106
(k 7 11 0x4e458c9d9daa6a3c9c979275597751e77512b24de4e4eca399327a595d99959576432526e5755250537276dda88326a33b2974f908a7d2e733d09db98d760ca8aae8246e6f352c6a5931549374eea2504d72a74f2f7599097129ea3a1c752daa8cee3648ca8952ab31aaecee7355)
(k 8 13 0x4245cd54509325352a999318d9092e559908a125672b70b1928ab4e6ca4850a34aba90b4d4ac9c43a662c6422e6aaac49928673351464d489558854c89159490a73352775558965192855cd44ae8a6c9d51b28c31fca7add3d4a9472acb79293b4cc2c58653d5f399a868aac24e4e9992a546ca4cc95b4b244a8c95bc8c4d8c193a662de73378ea74292a0cecab9393952cb8a737327697d06a22ad6e057cecab849393fd443665648e72b7aa84c95658d599994f9cd4495ade7a49c5ce77392d29d9a85c9bb3b2973d28e9ba6ca5922b7149b48dda58c19bc9c64a6e48ccc48ea22ddb2609a25949b4d593398e8c92dc3e9596e88eced7e3653b55c9c4e927608c954cce4aa5))))
(br 118
(k 6 9 0x244952745690eab2ae48a84595bac709755843aad7258b2c2e4ad5588521d42c113a54ca5d950a4f49eac252d736525b854a84392a83476aac9)
(br 106
(k 8 14 0x31abdafc48a527928e9da1c25cb7558fea32864c697572a6a38b93aa53212b29d9439193b28c55d666e48cbcacadd16155df494ac6a3d74586a6a3db6972528e9192ba997949531c49570ababd4e4e495311416e88798add2754860953c69fca3a62d915660d5c55902a3b695728cabd4e872d12bc194b949534ad562457121c4fea6ab17ea5ca6f65952d2969695b29c48c9156b74d9835c46e95b2933e98b1a51eaf891415b86d648dd55a477b5492150448d24bc8dd949b2ad2a6db8abba947a4cb45c94b44af26cd768612ab8a4421d2ac128f3127e8dd06da5ac59ed7411564aa9723132b8a53470fe366ea246973ba8d542db4b50ed61676b558ab89bb68a0d2ea2a1daca5a82a1e0d8616e9cd2c226976350e8e2832750c98d46762ac375462ad2a89297651924ad3ea74d)
(br 82
(k 8 15 0xa954c9da96792e29ca6240898ced22bf27698943a49479ca1c52e465051a51d2950468ce56e27775186566769cd2451a66861134112251cc5535517f9d8ab21c95ac6bfceea24a4ab5b8af20c63a45526dd5d12285282a3dd4388639c52250a66873d1ba9c9924e575558a5cecab27b7f247392a62fe96376477527668a92b0d941fd7f55a886f2466e97e8716665a4ccf98e6cb0c9ba9643aae8612ac910eab4d8bf2ac559ec4aa456f1d2965d6a620cab47468972ad5b8835494754c639471d09b5d5625197e5ae9654e7aada1cb4a39861babf9d89bd4c5fa6f3b558911bc5d97e8719660a4c3f9925fb0c28e6e2552e24f5343aae8632443972ab4d89109141b2441b0441ae552364832467b2f655d5c68a456f25)
(br 78
(k 7 10 0x4e4a4d34a1cf4439d4a4a14a09659ea54938ca2acb74a90a3042272a9556cb4989561b6865496e24c972ac6196e6d1bb492bc64a0d5b2511a5f8d95589c972b1584d1648c1246c92465fae6ca2b4b94281a64a9117e48b04d119258ae52b1d)
(br 86
(k 8 12 0x30c90a9a1a5759ea14a08c30ba913467a950b724cfe2448d55861933433a8c930d0a30c2ea44814ad54918a324491b44c117264936650c14693675aa8dd1ba91dd440881a8d550a24569122551baaa9b46b8811c592854ac74548d7558c1588751269b246499575598743186a90a13fadeaa2252349ca92ae95add0a50c930c723112b728e5b8b7a994391a1ca791223646ab4acb45f9ba52d3b1962eb0c43c8c5188d18f428e906936487125d2724664a3449a6d6235c5ed4f226a6326772712e9b9864de7629b212af594f6a74317b4dea64de769b558409b21c7323912b6d1565fa44598d955d5d6f25)
(k 7 12 0x15524b2308236cec3fa8c5da8461c9550d42c314229697928c91a4649527f428c198c68d344b952874aadc4f5923243264e91234a99293923525aa92121c5667727234ea1b443ae44696ea110ea9428712143890eb72a727192a88875ba4ed116ea10e242aa52aab063489523a8b9428c32a52a99)))))))))))
(br 141
(br 97
(br 147
(br 74
(k 8 13 0xfed5122bd2223eae4bc91124c889032d8687551d4d4ee86434fa2b51ec917a0a30d1f48f648bd4de46831224ed1d8089115e9d2161a2874d84b74968b61528322a54b268a1e4992a4fe2f454c345ec5523190778e93b929834ee5a52caf993492bc318febd1832d86965494566930d11e5dcb632435430c68f2fe2ab506f4788b2b8933b891438bd4352d182558c94510f0d3888a9448ad349921a48a1d6e10f0d2d552a1)
(k 8 15 0x4545a98c8c9d48ccec8cababd28e354a24b6764b6223761217b2d8cd2c27945458ad8ff4e15b4d4a4995b92969d5b2729fdee4649495a9e426b7890fe4594496ae412cfe0ac1b47966371b24ea5ab7132365ba1d5aa48d155e92d5c9debe1127317a7b0d959a3ca2a4a5ca2c45836a2c7b1189920cb620c735799c458f62f51e49a862712694ade8e13c3792550e8eafacc8887eafd9c379dcb3cfe76bf13150d92434bd418bd4047923d4213a5cb74919ba8321a50efe47a9ec921a5ea869652d012575f26a1430dafb24287072d12d6e9456a8835ec66ce4353121a9dd9c508363dcac5e9dc509522849a284f24c6528b5fa1c37622324ad25add1829da5ab58085ab746e979137435ac9632b1))
(br 159
(k 8 11 0x25c56c944b9931d26e2fd6e48cbfa1b743b8a92d52e293691dd6e1334912ea95fc34a2854d6672516669a8972a4b7928375b2a4d546e959a495b67272564eebfa866e5dc928eeb70eebfcdc435224df06b6d945366e91945afd24bb8939baf6870516e54686ac89b2dd2a1b2b75fc54608dd57890e745fa43815e97565a924346aabc99d24cb2ce9998e9baf6b24d6620bdbfddc6e945bfd1c416fec714d6a9456e8675ed9e7719)
(br 167
(k 8 13 0x139193251e48293eaccdc309729721c2960259e0a15a871829586882b1c82a637721a8292921ebebbd9c8aa0b373fd442d60231cbfcdc9b96725829394cc99d9c97192135428728e48d2e952fe1aa920a4b6da9196dbb95941485556be41482d7c6cddcb59052febfab258dd4b4a0a5a525959bc14aa92b1530896d9ca129b5512a6e96b5fc346c96d5064b0517f15b486ea6f7714d6ed1e2235450c5572b70c725c58a53793e8d51f6aa0c3052c496c854225d2d4790525482cccaccb61a414dd20ab72be832da5bd2c8aa5e4a5650d4466275d9f2bb3b56521222b11119dd2e6e9b25aa092d3768e596ee485679d891a96b3ab29528ebf8698f1929717b772db6724a96ade0a26c5ec149d98e57eef592fe2b43)
(br 155
(br 88
(k 6 7 0x132dd2f45cc248e8dda197b57d3654c04a292b4943ecb56a244dd5ec64458c225efe4e44da45ba122771254ddfdb21c57b05)
(br 95
(k 6 10 0x1731544441531a892512f05a19c469d3ba8a8622d2b1debe7f14257f2e1429106e9dc08a3a56b52569d28a91b58d5374f319077828b52e53216b472336ba68b93652dafadc5a97aa9)
(br 74
(k 8 11 0x9da444b9194f93550c6b7f1b25e8b7318a94587d4f984a18913e8d9509dca88b5aa9193e9052f497598d95251da1935414bd50d642c95a5651d3e86127769444b959955a18b5374bd50c843d93616482accfe414a14f95e2d543284ee2e4dd1aa828f45c992231aa7122282a952e25a82d646496a6e86182d146ec24b8c756f672da464b72c8a8c148c96f67233793e8dd2d51d2329dd25662b383a1896c64a92dd434b)
(k 8 12 0x12d494ad474bd1356e91d326122f6334b1ba4895532542475594ee028c832d3f4317b552b2566bf6730280a82351ba6a8dd5e9872a4052523ab52143e95550b545b91d2454a50b74b389f466865491950af4ee15b6728aa89f45053654a6b550d54d9529aacca2a6a548bd8ca84565654face1bca8aaa9f9d9599195559eee60ebf43bfc144ee5a4edba2873b13b96c656a5692b4457a3745a97b952ba6e9435e9de0b21))))
(br 163
(k 8 13 0x8ecac23d2a5fc34a296a869aa8ec045aa1a29b454edab19135a295f50eb225443d14aaced598090d1425fd0e122f4b125367152bf1aa6e8b55fcec60daa5152d5ed66337f0ae5496e5148ea5b6752c50d650e5f92925a1457f452c2a1d8caaced59809492846ea9b43848acad49da6a5352da292d5953bacb54488b3cb54d9da8add1559d955ac8a9254bfa2af633691ba4b464d9d594a9455f93b80963a48c1374a2b54aca762fcc796a66bd8c84eadcaac245ed6657110dd496124844eb744aad454af6324ed1d16a56cb602b9)
(br 75
(k 7 13 0x95a54bf2770518f4b2c4809969d92b43692c923263d5e5165a465439db5425695ac91da5962c1296658a1c154b2385e2551e52cb12764de1ca1a7777bf87c509194adaa4358243465cac86d2592434dd25a9dc044adab1920ac1d24c22870519260d2d592c43f692ce8696251491152956a89116abf142952c5ba7725a6e92d42496c552a465155f962b9)
(k 8 13 0x143287234d4bea6a4eeea9513f4b1255e8bd22d2a232bd3cd646ea6ab1050d66323746ac64f23756256d55464b097b438285c9fd35123192a57f6718f50cde2fcb14092b4c53b6495b4ed31ac8a927664c66462b282a862f53e4651677143ac935325234f923565177f17a8fbb84d9038f11d464de40df48e972c921a95cd4436325f91982d66ce8715b4aeb221e964b4c5c14b10c6b492d82a9647d792b10ab3cb82d6864b5aa6ec1450d416a919255825cd648c96695d2c80ac4ee2a49d172a11ba30987b4973491524ecb57e21b31266a59394ce871d25a9aa724c696246664046c9dc9ae55692e6874521a82a924165b59b3adc6ea321412a52da2d6c929194068b334ee0a28549202d924abd12d50d3bbf905b391e8723279ac8dd4642763286a1c9ca028c94192c16964145ec6562c7)))))))
(br 163
(br 147
(k 8 14 0x1174b21a952c4528bd5f8d58c88ba19bc2ccbe61d5b5f8a51bd1931cbc5e93643486abcc64345f96c86b1a6d1aa928c986d14888a15386b57a451646450c34ad0fa86a94b110a9924a4197f5648f2fe1abd63886d6486916bfbd94515b811427923c69a945c97a60c4b1fa9c2f706bb1422c58252d7aaf95a1c5654a8c82f58e435162f4a195afc868bf31d7b59256b1439190b192dfc8ce2e763246397ebd40519979ec808b54acd65644d8c94395f4b868831ec2d6972b3e96626e8621c95b47593472f246b15390d4bc80ac44b61a4357b59a78a715b811227917aa512386dec6c8473f14ab35fadc63a3a6a8adab2264bd2dd7f2310e52cb45f8c9b0ab74b868699166390959d2d419296923b592c44b61abfa182464abd2966497f0d2d2a2b563293)
(br 92
(k 8 13 0x3745797e5449f96b54a597e244fa4b46eadece5099d4b6aa59af4439624c8bf5a9212428727daa484c0c9454cb57b3b1215165a4b549a6859c945153b2d5e897a7d6b5913a183456a9ba51497b74af9219db5490aa227e5abd9b8bd376571126e5f96a12ab70c15ba9497ad42d68627c42ade9e9dab65a21cb7928b6abb4529b4f13f3b6ac042fd4a4edaa292d528488a3aa2a6ab727e56354a1a18b12be4b09)
(br 157
(br 136
(k 5 8 0x5249d09b5895152b749694abd1264fb546a8c117ebd57c644b54a555ab01)
(k 8 13 0x15513654cdc8e94b4331617705a18dd4766f091ba3555f1917e52c04969aa357465ed6da789b35456a966e4849113e9b1226ca9686192a7153a32be69d3c3d8bf2ccc74993f3718e324b331d2659d0e3453f43848b5244870b54fa6c495aa4fabc5a8875b68a2d65aa58085aa7c5f9823757aaf8ca34aa9496a89f2a268a94485bb09a18b13246990e4fabc26d931d2daa894b4da8654a96023444fb542f46a97a9f16a5ea4ece4b66eaf8cda434d5e1a4954d8b53654a246af0f64fa6ca2a5aa8a966e3644fa448726c362b5689b3a8a968624469a6c689aaaf14e59952a5136234b3529ec2d4af688b56a98f295929f31e554d350ece4b53e87808d513a96ea46a96b8f09f689821d4c12da9f21daa62d670c649a3c6897f555eabe322a45fb4cbd8bf31d4f5f0c931d0e4fd0c1a4a13d8d54fcde137f))
(br 132
(k 7 12 0x6e8ddc7abc5b936d91a660d24284dd4346ecac86a9a4aeb243513436c849702d53049bb655e1826d21a95b64869ba3064a911bac7a4a34a18bb34cde3d8d91b38f2bd3e2846aabc46923a1b649aa574943dfc4a8bf6e8d517e5bb765711057afe6a3750d3249f155515bab7958c133aa4b54dd9b90d26b495968769)
(br 142
(k 8 11 0x68cdcb09a3430e24bc874d9a6304d95bc0450f1ea4c3468ada516be928b5484a4b66862d54916aaf192cb14a414995b8bf43b66021838f2f44d6a2d91834986a341a53626e6e29e931968709b689969fa18b1295292529925a32d9252db29f145649b225aa560a1e022568d292a8d0c60cd61b7f09f5b460d443690e9b13ad32bea4937d28c93655543ade02256306da8d4d460a6c80aca3057a48e92b786da46089b8eab125e996e8911930d4a92b25a306563066f5f1a64ad0e1373749e0c6997e99528a516f0d524d928a4ab04d14e84eadc4a9a6294955bcac374955bcdd7b11)
(k 8 13 0x234dd2da4f95f27d52376a213a96da56e4b51b01093c78c9344a5acec1968a95457ab2c345097e52d5f649a26a8835ec4468868ade0216eb529ad58c8a58684fb54b68bd9bc146096a6e8dd2fd7b191825f8d93057b0d46831c642fcd3808538cebd8c8d186a4c5891982a1a9f0bf6e92d17f254ad0d5e90d60a1efe4b5294ac5fcdc968913560a4152d5a8b16e9053757b191a2608c15293e344d95b8a9544bf5ec36d22cec10b78cb544a9a220e1abd888d15fc49a345e859b4efe4851b251ba2fd261a6b54f94d1ab691496aa356f0112b6ec44419ba36496d44b0d7d1a2c2bd305524d8dd105cd895566be91da491a568d5bc369eaf))))))
(br 157
(br 79
(br 155
(k 7 11 0x2b592415a2345231d16652d0556952495630911a20ad95a850b2438b455a22a41682b56aa6c8a905274ad22ab5688908f2b56a905444a95eabc4d8b58c95211b1550c485ab192a47a284c9388a8a332f48682b90b324ab525ad911556952c9161a1952bd828d1142b92f52a4545e96a32d1b5f1425a8b5b6a6c5c9ab5122ad32a65e2745163a96b24d92e562a5)
(k 8 14 0x1152326ac8c8c9ab3520a8a9724657a255056ad9c5d519bf8ad479492e45cc0531466ce15a8f1dc82ab38b192a18d980a337f17298a3367c3a1c82a324969625a5ad0d3116b19b382c4ef430c659dfc8c96b67c3a5c1365b68787ac84daef4330f49064a6f0ebbc9519828ad2d562294d091564d0c84cc44dc66cea718b9292d8c850c5686c719211cd325a26e0a6bda79f28682d9d4e324d31232a5922c5a78722a82d9c929aa569758addd0e3448aa0ac90c95cd9c5a880d7c6596b432a593874b89b4948ad0d8f4f2321ab251a26ac653109b2e63298d9cee1a2b5232b94b8d32d42f60a58a432546531539254558f3f167aa8c9438b932464ad54e16ad50b52f6ceaf2ce193678aae632356632f))
(br 67
(k 8 13 0x17761c5de3c82afec59595551962f0ebbdec469a6326aab09095e4489831525a8e97301a186cc0662404911ba5eaee33672128aa628c96714315a1b1c698c98a95d169b3923ac97f15a18509dc475926e969a1ac367808c11235eaec5ea444b70214f675d896b744eaf51ec98cc9c80901d195950ccdde52928777bd88ea5b5f14b6d1bb31105d0965455016492dc7ab343b38acc55311628ad0d8f4f2aa28b2722229d935f2a6ce31da329a2eeb2456ab678c91998cbc4d89b59d962b45cc658e5dd1949d5e1a6c12f54eed)
(br 73
(k 8 15 0xa749e0288ac49baf449d4e63b24ed29aaaa4a7689bd0c9fb4ced8e8494de97afc80ac64e9116658899548cb2fcb3568c74dc82aa69e9f8b1938ad76c246585ab2c56a0a598de6e2c4ed23ac12a4b33b8b54744cace4e32505639774bcbbb4e769193b65e5b23ad3aee3265f3753a6ca198e0aebf17f051dc5385f89f4e4149aafcde476ef6716a5f97ab313537aeec79b90129e7e404509924df4e3047ebf17e950c180a4ab1938b329c8e856acea269953374c65e31ddaa51aa1a65fcfced20259cbd4e344c13b52e20a5f9f45e97f552333108cad6ee4bd9c405aa5eacced9b8d12cf372125fc9476c664eaf)
(k 8 15 0x9b90549ceeb31094aa424dc9fa960a424b9212772127358a9c4667e4c57753955414ad9ba4eaf15f5dd4e4258e50e4e8f0c79b9da255051af6e2f75f3b464cdefe324ce9708ca3d8e6dd2e25e7e768bf939052fc52a5c5eaaa56abe6e6f1375f8b924e3ba956668c234ef67293270cb46a3337578ed1a2b39dc8c9db2716765cdd372f1664667e3265e768b52c2454971776d46952a516264a7e25ac94dc64426beaaa5a556333116653bb6ce4647724a8ca9caf97e97c39052c42f6bf4f4fc37613311bb193b58e1dcaca5c8a8d51aaa5808bd34522304bd8eacc8284554b2f4d8b14bb1c8e99269f062e452937a722b5fb3864a6c6498ea597a9c265728496d34e3a2627f1a7b3a5c48acd4abf9b8bf0dd52d24769922fcc9374ed488b14dc643252a17aa55f8bf2cd6325162ac84d0fea55fcde4e7b))))
(br 151
(br 147
(k 8 17 0x57d5d53464aba5a67ea6d9c636e6afa96a6d84d1a7e576e64b56917a64b4ece10ebf136c93378b5cebf4929a3252da7c546094d53ca2d25924b549528c14cde46e989af96769869ce4afb24c0ab71a564acb0349536e24b54bb1d6c608b347429ec7529632d1b25258f456e8a52ce9686b4c9628725a7b1ba969492bf0d3ba7eb724cb35f84da9452d5e992c442a821de5ab71ba6c9ecada824b696935a88692c96932b717e37496b0496374c719a1c5f9ec935095f294a29d430745b396753d8e29d168764c04a28b9d76b6888a5296265bb4580cc4ad8bd2869e98bb49685aa0ec63544b56e9b14db4abc4aad23f98e875d8b9c54dd3b522214a0c543ead59319)
(br 92
(k 7 12 0x11d5646ad149f4c46ea3b2b11a51542ed1aa9a8a8ad4a892daa98da6b5450bb6b319192768bf08da2a85aa21464a7460bb43d9924fad42d69ead96c04a69619b8c7142875b551192b72bea8951c28a52debb3729aafaab2b142eda79553244d96e952fced181afaa2b6c04b4cae8a325553b488997012225bcaeb315)
(br 87
(k 8 12 0x16a6ea349b0d1aaadcb694e0d39fe5c2fe8d6e37460ad4bfb3c343756e4fecf2b2f24d8d3919264f8d15bcdc11a87b3831d7c6e93e835b86317b670d36dd3e374d3b3ade1a1a76722ab795815d669313669a7c1b3154fa56b79bd3c376ce374d5b6936548dd2d55f2cebfa88d1272b6dcc5a9828332e3752d182b5b39559fd7d6e264bd1ba8729c9f8aacfeeedbadcb693e21da624e6a344b534c5ecb56f6786886adc6eaab67958d513f7929351444aa9a64d4b750c5457d6e2fea3019bd146a97e27d6a2d49aabf67136a70b5caade1a2ceb99965ead6324e4d95162331)
(br 152
(k 7 11 0x13a7d1aa5a85aadca2aa443b4ced86849b7632574d92034588a444e5ba575aa7695f16e549ab55474ed8095f2f3452be76d761aa528a324ed2926b5a9426984cb64cb0ee3b4a765ad4364eea13260228464b2e32122dd2a49ab66229b)
(br 82
(k 8 14 0x5554910e21eda8d292aa8c1b6a6c27c935386326d8e1dd322fcc143d442fe9e9f896b0692b7155101a4da58234ca4dbd339cabb0d1012bec72029faa8b4d56f2b38d92d5673722a435826c9015acac96bb4234872a6aa59c874288729d3e3752d5254f1bb612ce88911b088525b552ce935f5b90533a96d548296749586da20a6f10e5ba0c6deaa2dc87b39675f10e82afea22d55f152991495fa5a50a1c5bb4459cc743b242d5969696124692dd13e6989d4556e54af61a60c556f2a8c148292a234bd50c54638c94f95f5b92da8c066e554c1c36562dc50a56872c5db45)
(k 7 11 0x2544cb7446ab42d53e20ac95bc044688d53863264bd5bc344f9924557b2b3b46c93e48c9f14e4fa36be406a22d4a4a03374ac4c97b0d5b90d699da910ad15a8daf856b26a2324ad5b84eadcad28a4893abd192c1868afb24bd959da8716e638b5b086ba4860ad432d6b7522eaa5985bb745696ec914e498c9a4996b534e1a274649c44c962d922e6e4b5da9b))))))
(br 79
(br 145
(k 8 14 0x434424b13b9cca2856c246c95b1d2e68632cb98c91d2c6637720a414ee62c98a3a9c9dce64c4a2a3ac928a98b648aae50f872ee43b1cc3bb4a19da23b4327943212a1b24b93b50e21c589a2734b9312e451531649316c97276a1c8899650da297bb90d49543105484e7872625b4b9a19732be4b775b8a5c354363d3c6c90d255222c4c70dc94d3c7384850c977723b4f23a73529724951921a8cadd5f3f1622951d8290542484a94b91b8952446cc24524c98291158a94b9398d591a57e3a234a952c169e222951732128a245a23457a65c148cac55f37)
(br 91
(k 8 13 0x16712d4a95590a974f282a59358ccfcac9318c8d584cdc5ea22418d64988ec14e64753620ad10aac168a84a62d534d5e7691d24282a5ca092582a0cac86aabe0b37262199334c6ced317a9492582d2e9e1937312a82a0cd352c5560298a336716a82a322bda67720ab9905b29156c91d5ecdc24e6e47506a79fddc8a9da2f4ed988d91da3f2f63a848b9424434c642506464d6af232215929b4a8a1af446b642866e0379b1a24b0c263a7abc41a6e1a33726e4bd999517a57984a19dc92da4c62f4773dc74bba86345499bc260a2a276cc50925b1d2324d9ac84a229528a848638ec169620b4542484b6456b24b93b5635f)
(k 8 15 0x1b296c750916a848bb1a2b52f63b0512284a545a9da69ac4698b5a58b54a9331971d4260a4d5054656234d4e5dcb921a8ca629b1a64360a34632af0c66a85ab44b919906699cece77047318bd3d8ad24a98a3abd262cb1438ea62bb2c448ae70e0bdac90d3b6964c506c917a3b562d31b24757b0517319bb92b43486cd4869dad30ed2363aa2a632d23a86c1519b3a1c19a0a34d1131943c188ca5ad10ad438b952511a78b9444e6c9192cbb3858a5a7312d5c99687c3a5c98a3a2e51d4245ca03594a8b3292bd11968abc5a97a5849b64c7509829111db09464a2a130558cdc98a663443e9224951a2d5371d143098288eab456b6482af48cae50e2950958896c7464a333124a8cae696c7)))
(br 145
(br 147
(k 8 14 0x15b22a5ed0ced16f1915a9c91d2446ae445cdd53220d4a4fd3929298a335f3d8b34748ccfd6e1774321ac723263dec8889c9ad7a50d328b43856e9c4895a6f2dca1a1d26bf19256860d25519f84cda55f5b55b9a8bf594b8a445e96ebb18e5fb268a12a9117aa519b2ed8e8723b09a198d5c4a8b26621715e9aabb0a12f50ec98c9db4b11d4248aa44a1a94f207f5f1927515a8eaf57e4542457a64c35194a91d3045ecc717e8b86a6224e32c92e48698e98af50f591da50e122ee32b1)
(br 167
(k 8 13 0x8b27e599da4f1628290559cdc58aee26f05afb1c42a2229d5e9714eaf9a73b49b93782937ac9635f6398f2fd2e7b1a7279da5f93f152b33b66e2bcbf2cced4b8a54143fc758e932861830d3194343486997872ea82b46255763759657ddc9745898a1aa89fc8d24aa921a8ad0d8e52dda8717a889375790d4546897211a915ec74b4ab56641482a9482c24b963894da4b28d94c8359f57b1d2945e96d92a6eaf2e67eb7)
(br 155
(k 7 10 0x6c97a3da9c2bacc37afc4c9724157bcdadc4263a2139112584e0d62324cb1965996f1d23a2a68aa5828b11925ec7531196888b782a94b9acddc378b9599594145fa656e2cc4c96709295264442c58e8b07f1baccaca4eee4145897e98a4459a948aae4e79f109ac91d4260a555622b4a517e9923abd232b13789915298e9c8cddc2f51a8c9bd26414aa883d198c489067723ae990541cfd6eaf)
(k 8 13 0x1394c4829ed8e2cc9898e5fcbb5998c1d966b71162c519639da4bbb882accaca0a445623da9c9709e474b11229cafcee474ad59adce65643ba724949737ddc4655b3badd5e52d4320a525253b63a4655e5cd148ca223b6973120a5c8c74353252d6e15a63d0c45a970d4c5925243663b434c5630923a4c57a5c86497b772638745853a0c9adfef6232b9286bf23d8f5943d7c539513b58e50d6e17bb33994b2e2a8d0ca5d56ee4555e25c8d14b57adca912b0d0d924cb7bb8b7284e74328657d2612142b72f6c398e5c51d20d6f8b14382a43772329091d2c5215babe8a47545173195242f5222e2b2dde125dd4a5cd0eb33f))))
(br 175
(br 165
(k 7 13 0x64a1cbf41464a3a48a6c8caec82b4c98a723263247491232832ed8e106d9263492f498abe7e598270b53bc9cb4a1cb3b2eaf25b4f959117698c63ace4365659927426f22130d4c6a24c6de4c5db9b1192fe4e494ed84a8b8323276a9f6b)
(br 95
(k 7 12 0x12926f3927e8315a2554253d2ba4a23092123b8a588cc40fd293994331698cad0e2932bb191122b2ba7ae4a199b27f8b223b33987b25a98d9cb4cac8aa22b3a7901416c609cb4cad0f1d23a41901ad8c6a6a52559b4e04508fa7931a5aa96564351d0f654549c1e048ea6a7925643545ac9378ea6aa54a6ce0d61b10dc08f252a527bbd83b89d5e9cc6b20c4d5427b9f8489ed6727)
(br 88
(k 5 9 0x1baaf2848ed248e93a306532d0954e8a5255ba76c45090af5ac64a79922be8a3661305)
(br 130
(k 7 11 0x3450d25a9cd0c489073714a488994dd1a4e8992749bd24ee18ed91459bb250a2948726e92a457a29f014de5b1d27e9b9672333f2ceaacde8a303770c33763c31d9e9eaf1559f9492aaaf1a2a19b8d927f492868709)
(k 8 12 0x13956d434ac809314ae9a13a5ecc52b88898c366ac90c73048ed3529808bd3b52b8894586cb4aaa8a516524c49cc369a49e6ad326232535a2c6486a864b46aabc69992b9a794d29d4f938d5445194368a50e125150923286c9c64a8a4ae133529aa7a1246484b268b111375a97a2d543689494544ec449590e1f64f9b21a5e9ed6b64c76ce9525676896c3519446624b51529450a32af2a28aa464e193013b4609da3f2f63a366121aad317293901434ed57a845ccb42e62a84915a2d248c9a3111228c8855c8d34655ebd4a93955493a62d9262bd22b4921a7690964d0495a2231d4586cb4959065a5453b90d4b54e25b15a7b4c2f592578a2d9e4e98c650f59)))))
(br 181
(k 8 13 0xbf244a52e50922a4760a4157b773061f4aca5aa5829055ed8c193058e91d5ca622846ed26129b22a20e0a565053188ec16f64d50128b5926a5e9831db395953656af2964abb44c6ca4757ab991d29450a63b34d90556498e9c4657f8723b67c59392b284cdd194c6ee52482a931d2b64ae324766f4526b3157cfc1372d4a436973b8cdd2b434ed8e88ee56625cc309dbab26ea4a349bda6120d5a6a532156476c251528a5ee6f055791d14296c04b3c55734f)
(br 167
(k 7 11 0x1931ba59e0a8327e76d2ca59db37082a6d8e2be7e599da26ec725ecc82ace1ad8e599da106c726eed2592159cb3106c73b4379b17282937242dd8881ad06a5b54b9a22d13055e4756519d25c35154457a6324a948a5c466237537202d3578a6b2488b74a1d2c4ccdcb9b4e3a93)
(k 8 15 0x98d2c25480a9490aaa404c6bd88aa0b0155539b39daafa289528450b64aa95a50672af849112f6625555952ca5a64a5d344898eb295f051555960a8aaf63b372e6a69458c8b9b4d4146443ae250d7a79ac91d31f7528a80a864d51d9b888d1633674a8dd5885169a9aa528ed9c3261ac723ab3a5c9c8c943828d326e966ec828e73715ed30af2fa6e475433b9da33d98d5324828bbb9906a5b64a2972255aa609b2af1724a9054650653af4c652c578836cacb09232286125cd645952a59f1a566ab45c19212b2a5c9c80cc464a83091a625521a6a525ec75273f))))))))))
(br 145
(br 132
(br 155
(br 88
(k 6 9 0xc92744b93ba196e24d1aad25665ae25a5279d8ea2ad2b306cb2baaaced5a35c9526aad2e53b1d1421f4a3a34ad6888527442ab59305)
(k 8 14 0x284a9143551ba55eaa556bad50cbaa9358eab450a761fcb76187f27256aa5962dc4eb0ca1b2db25fc4e8af55addaa1c448acc12a6123556b768861a94bd93e9aaa2ab13b0d72abf8a1a9ab4bd956b72ae509969daa593050ad5c8ad648d98e89d2b64a273252633524a9dd743655ab6951aed55aa324a5126ad135568955b449ab6aad51924a95f4e94a32d3b56c944e95552c74293514e465cfeaa365415468addc189d192a518292ab4458a1aaef62928d9592bad95d9db54659571d1431565bd5d39aa9514c68a24551aeb773e2aa98b56422b4a91169d142d906a45afe3bb245b8932bd56ada76d582afc4954a274c92bad18287d574d12fab6d544ad25aa555391b31d12ab4c955a2229d20a2fcc93e8cb4fcd7792baa2accb5a76a3ab7432ba4868aa128a9fd55bb59))
(br 152
(k 8 17 0xc35545db54d12a2a9b245e58d5693a276a6143569567f27663aa4d32ddba2ada254cb76ad5c3249d4b756a9d3c34ea7470fe34c7f48865a64b7548a8e5527569271579f15f054e8892443fab448a744d55e34d274992b3ba65aa26aad28e9d6c9653649d32b5113a9daf25b6b6556a35f2be88d3d4726b2764899192a52b572bf2724e571bb92b4b8995b9396b9ad3755d2c295ae3791725d5556e8cb86953b6dbcaeae22e5529a8dd69d6eae157259afab4444950eb9a792d5c64e34cb749c9697eb9a3d2c13e42aa4b92aaa16e8912e4996a8c955d532e52756c84ab93a3254b274a9c154a55ca996f251925c96e93cb55ab1)
(br 161
(br 163
(k 7 11 0x50c8446b6446abec72424c95752706948c982decb48dd3564255eb218356cb51d588b8cb439b64a15fcac5258e27cbf162c7e18b9274aaa4aad4145cb54e6494939735d2bb1dbd95d375a73b19b31e5a23692485421cc8286ec16f68714a2650e61a2c96ad29f6c92d4148f0c6b30e643a9caea5a9f9daec499865989f31e765745f97261e7d2717eb896282d5d1635496a1a8733e9f30d775b)
(br 175
(k 8 13 0x2dca1245452569aa775724a5cda4869bad915756839a9c344c6585968735d762a586092bb5bc14639ae72d8b31f265dcc7b79779f82b50e2b4ddcf9866bcac39ceeaebf29e8e98628a87c38b8b645cd248ecfeee256c35b9392ffc75dcb7b0eae186ad6bd2c435b25b5822fe6eb64bfd5c5568b4910ecbc194b5c53f62d61bc8cb526b759172688d12e63a2e46c9731d4e9575544eb6452b460a4eccb1aed906cde6eac1a972d30648c7464c155ab1)
(br 147
(k 6 8 0x192bf277590b92af4b2aeb156cb4a49a22b4a55cc748ea925d52a476b2244c95fc344ed764a4c9bf8d9214994ee3a56672dd)
(br 159
(k 7 12 0x712b4a904bb2556b730c539426baec2dcbb6e8da9126caa35556c845a4d9559654c8dd94852717772df0637449aacbb828dd26aad90afc6c9a22ad3a177254154a1b25bd5460eab2d2e25a7072515dc1cd4a88bb68c155ab123a594b49b3771b3874b85f2cb4f30d6e2cac31b26aaacbb6bd2c686ca58555375b2ab9836586baacc58d56be0e9359)
(br 167
(k 8 14 0x29cd71879d8dd54d977712217d16598bf959771a63fe3d4e55d772fe2c51659aa78f4b88f6baac55d6623ab331d53bb8a515a5398e6beac599168d54f1e9318e56676516e254e0a07f5693a5fdbb2b36e5fa9695a2c82997535589598f75296829b4c398f1d529250d98e92996ab4929b22b5a3055891d37532871052c54e197571a387439ae20ad1308dd2b46e93a275522755ac91b268ac469accbbbf8d92ccbb31d1a24b052bad935482ab2d1b493b2aca15ca7c94932b5835a7c474d62dace96244d32b2a5cacacd4d562849f2535331d76b7)
(k 8 13 0x304c32c30515abd97135e5663afc6ac848295ab118621d9641456986abbd9059d90d376561bb05ad95b32ccfaac68ac3052ba555bb2120a56ac4dbb7060ebb252972d5692508b56b460a414b0ab4d12e5aa30b7128ab2dfcb2cac50aa7396ee843064a1ab552ab2d568acac25c982ad356da192a525a5be4aad356ba15ad912ac13561a2dcc72b692e0461a7663b2dbb7515a5ca1a2dc3b10a4aa25736ea64cfab23560a5854b32f061bb772e34554ef25c4cba886ed2d052c2bf2c6b749))))))
(br 134
(k 8 12 0xc98b7cf899516eb4f2a2a4a8b5f2aa50aa25c68a4d6925ee835724ea8a52152c1244a1af8d54c8b72449a96f7f5ac65ef757c1cfc459521b28d2a6565dd1cc0981a7aa255cc9a28c1a48c12a527a392b22d475c445a575f17665a1c6aaac36a2a4d5b26e9aa995fa54aba8e504eab896b324a4b1ccbaf8d934452b2556545415c4a89435f1ba6aaad7e504a12a2b48fe48b54ab971a2b7450aa2d94a935504a0b7496b64ab925a2b450f59183a4ab6baac24949124e526a2d911a9ad14a0adb69a796d135bfb64b0aff7b1a24d6feb0ad7699f9a926a2fe56b8b6417ed795a922c32b9fda495a937b516be2a38f24ed95968e15ec132cafb242f88d6b95eb71413456e2b592659e42bd4a27cab649356597b1a32b5ba1c5b9612b5926596535c9d60a549492b4e88d265b26e891505aa4ad752c35f64afeaf4b)
(br 146
(br 159
(k 6 10 0x25664956bf0fac1a0ab152c58a0aa5db44a891558d7122ab5f8ad588b2e0d4f1b2a4acb69a5adc688d5255822ae6cab4a558cd452a0a3069641562a9)
(k 8 16 0x54caf32cb48c7aa97baccecaaad264559aecd4968c755496b5d7e4d5394b56231eb349155ac98356c6bded7e2351d58d1425cb7c592b5def2364d515ead6bd2c2acb92b32b5fe76a4a8a4ecd7a58ab2f24b6aabfcec959af4b1ab6d468d73752d2b26ed14aa9af390c7bc95dbdced52514aca8b2b28aab1056b983aa9674b5b82458264972a5276d520add69829d7e2754a56b0457696d10c9528a4d54b356ac66b5729635c96a8aa5a36be1673b32f4929658d15a62cab79674b5b95724463ceca596345549295245b57dab9b34b2ae63d766b4f13e6aa0a2c45f976a517ec927cabb1ebe324d515e514952e6aa478bf3e957354b959a95a6514ac97f2b06bc19674b28abb5b847a9463b74b092ad508f5295ac112a4fae55347))
(k 8 13 0xdd2a48a935568b96a92dc3a5c5574e60c90e9f264770ea722a9a848a35aad728a6e9695169237545a5adc9a8a4af6d72dd7e25aad589395bca49af7bac92d476975f172ba949ac859b44a294b96ae4a5ab24cd25aa1b2bf564caa761febe304b9469523456f2d26aa5b555a2a4a5ab25656745043e7d755fa424a697556ed5c8a95929c2ad7f574695534e474dd55957afd64969424b6aebf52cb15b8d554cfcab96e57caf9a65b953556a9492744696ead8e8ced145b92a2eda6215535516ea11a6aca965facdbb47))))))
(br 130
(br 87
(br 155
(k 6 11 0x4fc6badd352a49c9554e6d68b28e4f9518acec6b97a8e93998951475312a290a669cd16f6232d7285212ab154e533b591d9daac9c86cc85334faa6cb)
(k 8 12 0x1770d56b96f2d2fe9d8bbb58d18cc549d94528ab79e945a48c5b4ca92de633928a8ea7630d2e2f4935393d3549eaa252d254689148632bd6b86bcf4aca3b4b2da436b28e8a1a2aec688d94190d8e955284689430d1af19a2aad6f3f1399e9775b45467eab24b4b6b8b5b0e61cb7c5cf68a486632f2aa6b9455b61a4ec69b5e4a1aebd3746a9bb391a72d1bb339894528a456766bc64ac9399dc96fe5b5595149ca5a99cc6e75713f495395d9314f6964e596464dd4f6762dd1924a8d4f4a89a753c58b4adc8d28b192f68b27b3b266cbb99254f413f19a2aec9c96948632a4a7b3b32eff472ae9f9164d5454b5564d4cb26a54cfca4cb64a4fd3325b4b1b32525a65cbc34dae1ad6f6b9e92d1516ec86634f))
(br 82
(br 159
(k 7 11 0x4954311a4b1a2a48d150d7b7711a5d9cca8a974f17a5b559bd838b2448a86bd5584b2ae965db5c5ba6e62cd7bd846b1d162a2c92fd0d2c33d2f737558891927335d774514252ce25656e1f552c317e3e9533b)
(k 8 15 0x4f4a910a544b5a18714f543544fe6993d54cc4a114327b513896b15b5f51ccda8e50d963e95b5798942bd142d90da16c5ae7a53e87451a73128656ced0ad129253c8b6889128469b444d6d6a1d3c68942244a16bcbe7a27b5122c9d9bc54ac95528ab11b361a194517b1d0e250d667a28496942c91752d6a22767abd9897b2c3451bb3b5649dc94b789d5457a555bb31ab9570cba8af4a8b24a89533d9791d0fa2a6a7312e22eea62b33bbfad3431315ecf68e50c548e68b2635111624d569d9bce4244d19d89d61896d161a275513172f1a74f9e88f07f3bddc9727669a9cb7151bad3d470649fea24b50d272dd548dd5b89f69d5e62263512766f33))
(br 97
(k 8 15 0xb7524a127b9926263887544e24c552bd0bd2de7a22e871511d3c8c74e9732ab5ba8ccc3fa6a1c70e4b87127ca96393127d6f2d2662b45ed448b0dd30a71a89515496f392a2a9ccc57d5b3f8d527d525bcb6624e64a1e4d728a8b262665164c55b4e931a8ce45e96f1528a5c4b198cb687570a95e89735d351ae7f2a4b7a189e9fe2a544972d6c72a35718eb7968c74d4abaa4b799d3c64a728a84f9fca945995454cfce70e287394cd3a1855317b154ccad9966bab339a8cdc6e962544dd35458942bd14248933588e6322f4ab52caec648c94b4f8975596d5895b5115164cd4e22747712a1433d466d67b2b2bd93d46543b5aec6b89d359774b5b93746425e974f0a19eaab594ed533f)
(br 72
(k 8 14 0x284164855eaad3b142bb0bdaea7455a86d9155baad6a1a6e132bd8c8b5d24d99ed44aea9e524f2ba9434667e2545eb449eb24d51a2ada888caf53b1528a9da6e2ad4518f599e93d4deaa2ad3b13b5992ce42663256c84569511dc4a8713bcec54692850e242a4d924ec56a4da22fc9f9769f15fa1a1c52ca5ddc739fabe52e9eb721ac72ba998d39ca43472429ccdd7a2749f976b716b4e67b512ee5ba2a2c673436cc74aaa8eb59951dd53ab8bad456a17b75a289dafc50aa234d3ac92d44dce20aa4e9febe21d2f51c43d5da651c9f30b57a18bf1dcafcf56e57cd3127b70ce7f17e9954af46e88b568a927d7a9eb567216250b74d52a255d432587117e7d2843ea24c213f574dcee54543a9af64331)
(br 107
(br 156
(k 6 9 0x92a749ba624c49eadebe275314f5a613b31a88d32aca9a7ebb2bf4ba1af42c4a14e93d4952a2dc9d56b244c53a2744ed5cfed5)
(k 8 14 0xa10f33d50ca1cbca1d3c5b8f22853a2f6a3372762f49d9b961a1d5cbaad64ec5fcf75b2865896ebbc3b26176bd2869f13eb7a58b59ecb5aaca1ad7932a250e76ade1ca19453656663d2e9e2ad6d316b59779352e5e16d3b286bb2634ba396d2db512db2513ea2d0c6393e2749f3b947a9cc6af2d276176952842f576ada18a8a8e276a5ead9554eae4ee9ebd356622b67910b519bc8434d515e8852849ea756e515625f84ea4c4e9063badc538d958850a148ca756e7bb58950e29aa325452134d195e8bd49450b556e85192364e2408bd509629d12a568d958a5d5625ab72864ab645163296863a1943acaf44ea42d55d8b5af49d49676274418d6465629f13a6caac429764ea5a90ade973f))
(k 8 12 0x15abd16f2f2865bd1c4ce8e9be7caf98e17a8b32e8e1279f2f92c5588b9096a8a8a5af50a16c5e93e8b6c95165ddc12f6b3d8bd2b463a7d167317a5889fadc63a2ed661c53a7b516585baf52d32d56364c7a5d3c9c939456be4b4c7a7a7e9bceca89451b3214b68650ea65bd33a58bd4c4bfccc1b4d9a196f394b68e0715e9516c87f4ece4b0a87152872daf8d932445ac4952b4649bb312a33316134687154b69e87))))))
(br 140
(br 159
(br 107
(k 6 11 0x9e97e576b25ac5d0a19eac52127abfa28a92fc61ac460d2e4a455254f48ea4b4baaaf44f6425ce5e565212aaa93c8c14857ed50c1358a4c75625faea30455cbcbf8a9492baa2af64a4566a2fdaa9d)
(k 8 13 0x559db7719658a4c63925bbd24638b724b5dbbaf45d562a58975fcec62d775e98352e767d0b5115aeab37f2bb431926e9db7548c9c4752e9389d5b8bba4ebd14bc5cecfa5fc5ec74abd646a97b27a18b513d5ed155917eacceeaa4845ed648ac9c5a9db3b50ae4456aa14e526b2a5ad45556a5557ac18e97f23b6b2c22f7026597fa4aaf5916eaadd4ca9562ed475ec868a27d1d5543ee1c8eaaa49a9ca29db472aa27e56566ff579d8ae96b472ff1d2e6454d5bfaee4eaf1475467a2d6bd9093d2a34b8e9755864e24cabc84baac493afc8ea6b4b9d832c7e454cb3ad7d7126e516aeab26e516c2b58c7a1945abaf48aaaa9aceeb2c3))
(br 147
(br 93
(k 7 12 0xc0b04b52964ad4442aea5a88586d744291e5c8bd4898652c952cd5e2bc4e932276b28712260a542ad92bf868952e5ab450915e86a9827921eb250e5e5f86310a772be8b2cd2b1521a2f43057a3bbd9593474b10f5b3b90d458952cadd2b6d5ba95b9784a95b36932bd286873d143488952bd8261451697972eb7315da2d0d3a50d6b1d)
(k 8 15 0x17f434619a3153b4ac8c1344a8982bf15eb0b74254ead5a285eaca5ab76ba18f5ee8ab2a8697af4a2b74a2b567a354b576d1c9d95628b4b868bddfe7a4351a5fc21557150c1a5c353a4f45fe7b3b13a9eaac5596d9ed2daad71865f8a929c2758e7bad84392d3d3b6962da76e04619da8f3467621c5898cd123d1621b4b1ba5155d4e9837b22a5ea2ced55b245885e9a34548975296bad74888b12ad922cd722c5a3454e89e9624f6cabd0b32a86323d0a574ea9d16e59a763d8b345a5582143ba97f3b2922bec22f6874b1822556676aad6b1d))
(k 8 15 0x13b32ead91d5fd7a1bb3bab9612c3691ba6b9618ed755118ec1a39db4b091a897f4e9453558235d524766e76cf4afade9b9456e85863a516bf4b28a9bcf57a28b4b5a9dab12a29e8a8dddaf2f15e514a3d74b8cf44eaa260c757a275752eb456e94730569545aa28ec32e4b8c756b5925e4dd2f4f6da274af4dcadd7c544c31aeafafcf68a17f4e9952e57b5f0b99ea549b8b92f6aebf9d83baf41e57a60b5c4cd3b5eabc5e90eb917a6bcbc648b7608795457a274d52d460af5864ed492d55e2fd2b187a1dfd555cd7eb31514550cae9455ed5d47618bd3549db7464a564ad3f37155accbcaaa7b475c9352aa76cc48ad644ad7a1bc9f9b93d1729eaf68f45578a2d5d3d0795557a9eb55af21)))
(br 134
(br 147
(br 172
(k 8 12 0x55d3d54d3f28ab4a2c4a9923754a354c33a931524a3cbc97a873d15e5b8913d986955e94515ad934498b24a4906649a6bd4392d2d45a92ad9344c9b8aec4d56652543a997f9f88ab77532873f5d9574fc8eb0343bdaac5d692b6ac2516864d575516f25d45a9b361a38a2d0eca5b6a34b1aea8935579692465e5fd619e8d5161289a642af45bd7cc0a8aab2eb714a981336a1992a3951b8d4c36576625927719268a2c96aeaa8b1d0f5b)
(br 158
(k 7 13 0x29491354cfb24a4965576feb08a3dfd4345dec516d2516ba29299af4d5324edba965a18d3524d9596c34b06b2552250d4a52d5e768d71ae63da8609937f254a73b4fa149bfdecbf92ab399aacb28dbdcc5494b7f9f8a2dfe8ea19715953f2e343d594550ef628b692bb753476150e96bb2ea94891182a1a94f2654a5978bd32454ccc569927d43945244c4a952a325db5b)
(br 74
(k 7 11 0x1868b17a768913d8ed45d6c6b945c0a66ab0412d702526da21cdd2be8a8e8a91ad22bb05ad2535ad8d5294dba7eb73367b135a9916875d91d293ab2ec3ea6b5b55cbc9a8912851636491558578eea50ee7b07760a1c6caad76bf122c08d3ba8c95a8d56c835b066a2f461b24b5364244d6294c35db068a3056515b719691d4456150ea34b)
(br 95
(k 7 13 0xde9115a53a1c2d6ea5d5829f864a1ca4a45177b0fe2f4de1af490ee5f499a334ca495a934387f6181b98cc7183bd14506768269bab31ae60dec5acfced358d551441b0ced45d2c5d4edc98ad4594950f56524dd3b69652543bd8d530460ab76a474d73191d55c60d148e9fca2a44faab0af4c8770ad43b04d5528911454e8c152a1d922845095f5312250cfd56bb)
(k 8 14 0x15f450a59695e29cd751cf6325175b16d5257a234a5b88a14c92d4d4f235cd61066ed4ca4a867713ac722d0ebb149a99669f91d45949999494cc8b4ff5650cdda1d765253531a8b2ceb6ab126474d7559162ecb71aa5ea4cba3043051d5588eaad66274ab5da445b9561bd3f22f46c591da79daaf093469062f4d555b5cafada4c54fba9478897fb091d2b686c335841a3a21576af2924c5295a8ea91166378835b8c1558c949a94354de214a54992d55b5cf21826ec744e8d94488d2a461a74a541aec2febd234a13768ab28c152d1c4ea5a2feab60ab45d88d50956196ca5d447d14ea2766a3052d34d4ac928e56bb50f4b)))))
(br 159
(k 8 13 0x9f2f12264a565dafc6487360a542d6a2275a22dd51608a717a3656e5f07729c96264ab16ebd2fddc498d673175a8d3d2212d471965d9562557b7717e2b57a732a25ed3d4b1d0d9489a254549608b73069eaecaccac5dd514d56f4ba796f5644acf4959972f17a24eaebfa2abc0cd2e25d7e51d1d53e7a254b7476965dcb72be5eaa6b2c312226526245525dc68ef65da57830d395977755f85497b3d8d35da56c12be910ab41b44c88a5a4d467a2dc7b2af2b1aa5b4d35e932bb0e24089d6896d48a82ab978911b25853555e54545aa6ce0c489a6b68d95d6a2bd1a2a8d7eb2182a8a445eacaa4da42dd82a8dec42977af959bd981a89519ab645fb1e96d7)
(br 153
(k 7 14 0xbb29ed728f45474aea8a9886bd16c25c6b62637b544b0d7e8e7697126ad7ab95f15125cb7bb8489aca8aadaeaba7c495ae25cf235cb74aacc43b1ceda7d2c4e95f34d222dd0e34d5f13b1d5294956c13a6b4fd2c3baec2f4a75992d516a62f53eab6b89aabf4f474bbd155f2f175ad9738e9772fed731e8a68d5b9895d474bbd165e5fcb71a6a8e2cbb171bfd2cc6989b8971626ff5ba79db3d)
(k 8 15 0x8b2ec489424bd92bf564b9cf4ac8954f69ec316d4d65e9e95f30eb261cb72a357a2abcac8bad467a565494d460d16be2dd352bf93979452f6bf2ea5fa54a2a8359abb5c5da8e1767a324a5d1d7e106c14a89f155892bf732a3470c960a5d0e28f5f15743d64a5a9ea3afcafcf6624d4a8cf463a63592eaa8949b6d2ca294fc98c156e972f09569ab6958d9515564f559c392f1a76bc99713654531e975f0d15b4b6d165e4d52b5f9412936d4c6965151559551acd5ca592b27d6ea885faf55f4a553476b8a8a6ad725cb727ac71454387f4c49ed45ae5ad2b5b95963d7c4a5525bd1d862d22fd4bab95751eb2d7182a08adb04d1b48b7545b22ad6a56d4babd3ca892b5b8bd6b8c1544a92a2b7a392b30469d2d5babd14c48b7af8afd2cbfabcc55f2d))))
(br 136
(br 118
(k 5 8 0x2aabf29e52e8ab494b63cb458943211868e8b12555f3926327)
(br 155
(k 7 12 0x545452aaa117baf96e28555b7955a8cf43051ab78bdd56a254545256b797a54609575bebe234951aeb9a895b4ad6e515a6bf192304c95b8aaae4a1151aa92a30d433d5e8a8d549da9f3d6a9511a6a8d55bb210c16b93d4ac579335b17b57aad6e23aa517ad71baaf69959a88d554ce435c1ad6634d43453574f9e8d328b5b28acb23aa2aaeb251446af563332a224315a2858aae3b27)
(br 152
(k 7 13 0x14b2969ea943245da95ba295455e9ab3913a9eccc55c4bd4a5e9aa912ca6aa767257d9713a58d5e5a142998d796af49cb568ad30a5ba8b1a28ab4e95b156a5d3c5e90f57153ada975f968bd35421c836e9aa13a871ba792fd7aa59cadc1f453e7b33147b68cbd1da631dab2675d29ebf2d5e93d4bdaaa928aba8a9a94cda735d6e848afdab27)
(br 149
(k 7 10 0x13b5a45bad34f1ae8e95952db2b4d7c58ab26453b5668e53e97572aa5c94755c6ea14a396e955e8a8d3dab2114e1af512de9e29d6d5654f30e53ceca8d26be0b946cecc6d26af150a4ab35f22b576ba7739)
(br 158
(k 8 13 0x18b2aab731c9c9aa8addcb8977aaae48ab0e4e56eaf14e5b8a79986e97e8f2ca7d16eb39cc743b8b7a7e2a5df0e28b2d0f33353854a948aaaab963cec5086eb1e7655539579152de3a62d71555735913e509455665a5fc546b35b999559c89f0f6468bb5baf52a1f4bf2b655ccca2ab32d0fa5557b395293b56c3ca5a5fe668d156b7142a96ab5c5462a2e5550b7c5a94aa96eafa2955316b9c7496ae6b25ac6a96e54dccacd6daf2f25a9086bb5552484a92deda5c4c5d7463dd4c496e6a55563cb54b2ee2edae638d731cfe285522ad6f33af87d485330af5e9856edc43e91a2c4c75cb5c6b8fa20cb75c8b96ed56a34f28a1b4d52f6be62c566bebd355525b8649595e9ab45698bd0a15e9bad3908bd52cbb23ad32a67347)
(k 7 11 0x8d30c60952b92b656e8e27cdaaa49d5c94713ed328ea92dd5e61af4dd2762745893b5f4698d2c43668f890e244d7d524ec4e8b358d15a635d6ea529eab94f5b8bf2fb593174f5245b6b25dcc75fceebf15159969594e89d25582474d73f84aaec5dd6d4b2aea7aad6e28b5f28a9dd1d57698b30ab6b91e59a943eaf55333))))))
(br 158
(br 147
(k 7 11 0x18e50ab4c92b2a18a8a3caea96eb3b1ae6369e9b961a194f57cb0acf169daac5c6ea284d931ebe364c79f8d9a197f0b3bfd7cbaaff3f50f7657c286b37f23b439daec2b66eaf8d79f8686b33b0a19d8a16157645d7d3fbf8aeceeea6845ed84b0aff5da1deccaaea61d7bd485eb5cadc698d648a52cc2b57b7517a6cd86e220cbb17656acc21d4259a2c366b22ec8bb8deeff5b)
(br 167
(k 7 12 0x13b15e6bd74972baac93b56eea3456fb5cd4aaae2ba97f5d97730f7f2e3759d8a2cbd7fc59691a6badc6b651575b5d7cadb1631d7118f551669a98e27f269fb5ed635c4896f609aaad27eaaae6eb510ad3471a5fd5b5aeee193219a975172ad63db4bf8acc750a215356b8ab4d56e63cd913f3b5aeee21c2b4b73b2ec5fb2d8f43)
(k 8 16 0x31ed75154c57d54a8adad734eb98b6dcdae4b573591515e8a110f7731ca7659b2b9d142a2d71b2b729cc75e95e616922924f98f5b2f6559771dbb83465aa4b5eda0d60fad7c7ae6bd2e65babc5858257b64c29422857f49a29432c2d730c639865ccb4bb98ea8a869adcc2868aaed26b26dca891a699519adeca88bfccdaea712a6187956c60aa2956b8ad1f46095a95538b4d0d752e37f43e1c92aff77142438bb5fb1e775f18eb99772bebe31c65ddcc3196afa99432deaa62d515543557350d577715ea4db5ae34d51186c3a5c2f54a5c95ea72aa2e4a13651ad70e2c70a1a4ade8a31ca18956bb6463cb45b9a749accfc5249f55ab61af492f3531b265d563a2355b18257e92d30d66c97ba4add51a2850dcc5adaf49b688d4d427ef6d32bf252daaadfe7737)))
(br 172
(k 8 12 0xb6cd4c6b03492a26b885555615bcfc557032f2f6a48b95252e5253f5bd4e5ed495bd7cc6a6a255a35b5722dd5fb08afde4c28b74d55a4d561b6b5e93570d765d2f53d6e2d34f6985fb5cc32e499891306764ee925768a8d25a4b6925768ab71aeb0b4ebf2532a2e5555e8851424a8bdbb8bf63d242b5af619397731cae98f252ef6d183c9d54b2d869e654596aa5de93832aab09612fe92bd9f96d584bbadab0dd4586dac19615757b49ab8c11724ad25554d4a4949adddcaa97ec728aabd86bf43)
(br 151
(k 8 13 0x13f0bd366ab370b7de6aa2aeba5dcaaaf6a261ec3431375b465d855a50da250c8ea5622d2baaaf464a564aeaaa10bbc398e9bb2c54657575c91d554c396e5c535abcacaac955f4f12243941304a790ed1286959daa12aa3664a955292b10e4a9dacb2aa959dabd257575c8b7284236aa4d5425ccdc95c955f4516110e55b2687272a253eaa1736bc9a7e51535ab8bb29e8d2b6d392951554b5e4ca2adb579b85ecac508d35eaec4393e63f26938679faae86d7)
(br 74
(k 8 13 0x1492beb493bab922b929e35eaec10fe999611feae48af49db64609726c93b5b6be9f8a1d3cb6ceeaf2b2da2835725ab7d7e76584d9286c12c2b9a7c9461bb49f94e5b96d2779f16d9ddd6ae35cbba4e5867eafde45dd046b975bb8d79a957646c34fa18c92aebd3645eae41dcf64599622d57832a26092b32e923055a4ad739f9b8935dcb8ac34f2ef3b172cfd164a2d5dabf15e35ced2876d5686995b6bcdc439866bd0eaa5f44ca771d132bd2b48e97b2b2ae9d86f5ed0d7321)
(k 8 13 0x35d273b45ed54779ae35e4e50ced8e850e4ec10c7a1b26da0fb4330caf35eaaad1aa0c6b510a65ab4bda191d0b2aaab65611ab51a6bd15e45ab4658c95ed0cab96f2b3596155464a4ead15b2b43ae45e96655d619589d276aaaf6867694f5dc5ed7c6bcfc45977270d7559969dcdc2bdae5863a55e772b196ed5685da94c308b2ee92b0c9c61a8a2db574fdaf2b2565687b30ca52be9234eab373b5425245d9dca115baaa7622d56bd14f45b2ca7bb4559422ff4f6586331e77371459b93f6b96e4ed6d2c335abcad721dc5d95777126578cb5cd3c05eeeb085295ec1cfd1457a8618f430ee5ea36be69cee4abf))))))))))
(br 149
(k 7 12 0x4b45fc744ed9254572568855893b16e51a9757949474ee421434725b3b15661d4e4f09162518b9a895fa58b730eae4ec2f57261d5c5ba8e5a30c9151d3b938c1122a19093123c6096b61d56731118626250ae4aca963fb0e5a49c55e76c39093f4b4217167d1275acc496de461a3c9fd56a31925a9bad616e61afc61aaf59af91d30c5fdd451e0d59a9855d7eb91729ba965f15)
(br 151
(k 7 10 0x13a9689b5ac74699924e63a988b4c9e8b0d296285222d5362d63a5644ac9d72245219889b1367b136930b996a1e77190c1a293b4da3a2844faa49d5c93b2b67b276ada1c93938d326e7290c4450a4e8e896a228d2d4aaa857315)
(k 8 13 0x4dd432f613929ade9c6bd4d50e978f0c9ad941b18ab28494a2e96872829a9161bc874d976252a6c34a6a5319263112feb8c26964449aa234b466b63250129b094568777119998bba18dd466b6464a11064a97f0d2225ecc69650c9b25ab4a1a4b6225fe335b23292a12284a8af61b4b43d1cac8dd255762e3594d8952feb62fe96254a30f2abd2c4895b150a14ac2430602255455d89528ec65d5459cc445895f1d558c929c7b12a58a6c5ce1b5b49d4ca18b5326d29ba9650e3a30c42aacb94dcb1a8e5ed65bf893ab8aba6cf4a594b498498d5e55b23b3728a52d2622325472aea6895b4aa4408b950cb4cea9a325265254d55ad44459d478c92471661575bcd46333b))))))
(br 118
(br 130
(br 145
(br 85
(br 82
(k 4 5 0x1152a42b65298b045698321)
(br 87
(k 7 13 0x484514ae1f6ee5a97b3f2865496a4870615d27270faa89454b54215cb1478c950d964c4b15f84fa4448ac4a95e9434c53912219204b0d45820af435ad1c478c92bb0e53cbf359264ee3e122b695c54aca489ec6e92a9f23449d9248ac68e8709cdbc3e97e930c949e9cae5bcc18dc3eb5eee30f2128b39a386b2426312a7955493ca53f37089658914792a97)
(k 8 13 0x4843ea5a2bd9498aa3531394a9ec9ca5a9f14529f2149879275213e8c94c686b127224e4296a644ea42a129e1ae7e4fd2d638589ac208a12a4ae4345fcc4db5b286589527f939210d790a84908cb9cac44fa72a99bb0c9da9e1ad459fa3e53d31c3939639474fc1f642465219fac4a16b8c12a4609d44294265d864c4a1588a94b4f6c9162274faad0a164939a19319691954a7c96942539268393a1c8ca2a9089ece515484faa189cb252629f8550c8891fb7a8654a1c8fb1c9fa7337618a92323faf42f4fa25552a1cec64a8493938a105f5ea7649ce44292650c866291)))
(br 81
(k 7 12 0xc53744e8bd6696a2f4c588a6498a42514d64c539ada9651521274f60bd9ccc52111f19488810fa9d26245a3d3e27463c855ab11963d8ea2f50646445c855a1171948a8421cc76199a4451927296ca64ea9)
(br 89
(k 7 13 0x3749ca32bd276b517a9884eabc918ca645e93913196a4a9f2359a13f376189f0f6a5d1c9da733757b04216424644b93a1374499d27392629ba329f6692113b3961911065669871911b2127651e664ee433148842c853152ac457a5a98937264399022b66e86a264226656b046ba7721948cd654af2445ae6e948d5111228d8ca84379264e4916188d5789dca54aa9)
(br 101
(k 8 12 0x121242790c5a394f4f53e13f2730d5b291314fa246695a224ad57ce421d6a10e4ec9d5a1c44e64ead4f88911298a749715a44a669f57b24649123363213a4fc662a324a4993319988f18a932549b95ec92634723247a7c1e66ea2ab642274ad13a43c9c2566e2553ac30714e898a253ecd12a3eabe72b124256a5a2749f13a56a1e4e53c4793f19668632b43ea7c324fa7b5792d3054a9909d3f947a296a26f194a62a325299685ac644fca45fa33319995b24c4696347089629296088923d629f0da42982c925222d4a4dd0d3cab642a1)
(br 97
(k 8 13 0xb0ce49fddc446c69c945aac9c4e69224e22326ca58e3f3728a4eb5c4a893ca54231ca949860a5aa1252a94f8a12a458942931628f112252c1509529f35d6cd390e53c9bd14b9c9d9222327aa89d515ae4c5379c96b54c5f93199cdc93a7a5268b3f28b6fbd891274a909150a1c4e94252a3eb67b050c9cd74f8a135cc7418c15c5552ee939af292526bd14c72d8a12a453d432906550d142864e9d3589521a6ba843155252a0cbb98aaf3dd2c9ca5aa28c923cb7d14ee4a49d6b89eca64e2a43da4c588c93da3d8e1fcd72b494a33279bcec50ede988c94e68a276a4b24ad28b3f29315292a2ce66e594949ac9d9fc358ce50d733ba4c90a224e92d948ad868c94e68b5b9392927563276284ada293b7715a2b61a2853b274389c8914aac58e8b)
(k 7 10 0x2bc5f95e8716235d924a49d48a4c24462b353e10f27498a4a9c6b9229335d6c25e5229d6f438d737881514c62442550eaf35d2c2d893274a1a7b45588bd88f90d8490d16ca304b146cec4b96227491295263148f1226494ca78c5a5af66b578c51fc9528f7b12266927548c152d6d3e7b19aa28a94894a8b))))))
(br 153
(br 143
(k 7 12 0xae5574e5bcdc8c937ac937989ec9ba6259ea75b2628698e54e8a4653b4b28a4ecec6092d32937478c1868b74dd494642ecc53a9b16755ea65167697b4cb588315a64a4ea65165e12f6731e76cb1594c4c7618cd97a76262c358c9b4ed6eb3)
(k 8 15 0x26cb755ca5b1ca9d8c4565263aa62ccc754eda466c6cd0ada7a9263859b1c669869d8c860ca4b3a7461b1e4b3b514e5ad62fd4ba39259d88310e58d1c90cecf64bd15499455cc94cbca59299bd4d3e43529252a2d1c8ccec609922c64a8ad4da64a4a19579b98f2126ead9bb192ab1527255e5252d8ea29394a53b2f1193d88f13aa14d9374a4c7a5e0c94a72182cb92a2b531394e8898cced863048aa6c5e942a510a50901529199d9ec4da32434f6253a7ad8bd5ed4b6fc8ce3c8ca1a92a7ba7c188ca865e43565a99219db0c9bb065365e4c4c9a9a76931368a8c556c9895792a2aada6ea666d4b20294d6c3e9ee5e26c7ba3a7d7727))
(br 143
(br 161
(k 8 14 0x94c9e76931015064e425292be8e14f09193219daac9baae6b9852cac9212d7bba5e5dd0909dbbc9c44acb3f454b4ac62467e939aed64044d529489938530e9b90949ca2a4f775ad2f45ab49b9a6284abaee894349fd951761ad90d1ac9493a8b4bc869219bdae962b2b5e548d54ccda6f570ca2b70144a7a20284dd48356c9c31a022251641884a2c50a0cae4a4a554cded72521cf164a4a9ad93f4a43765327b5a1d564dc9b9926bc84aa8d790d14aea525d6a6a2c9e76c32426492d484589934931525162a399385448c921d472126521290a8e4250e89b08619379dc8497d14b5a6e49ea69d93797c24a2a43155688749d454b67acb)
(br 157
(k 8 13 0x1450ce314c9579214b8c94d9ec648c1326f6a58c984856936c128ab5222a0af64e2fe929ae29e62912bca59faac4d92e335ae3242b87f3f53919534a2a247b16aa593a4c27aacd8d2258d9231d63568a5cdc478c755b24adab2a58ab80992ad252d7909555245855b21a295d54d4512290a8add112b5d6c64d34616024d8c9514b5508aadd55ac11ae809369e88b56a964e4c4b0d54d724257545448895ab241ce521aea2a251621d56ad9fb0c34daea38af648ab30d5a0af9bb245166e63ab61224cad34c43d2c4d91e49586b1911a9aae4ecb)
(k 7 10 0x9395b5b212cb1315aa6c43536c30ad658814da5a4c62b2f29a5295798931948a2b5c9729e7e136c996a2a494a38d7808c992a244896a53a6c80ab64eab2ca5a8fe26d4e5781bd37274fc64cb6a6514ab162d755c2bcf6558774dd4d862c7094b65e2c4519274b68e2b5452629bc252da9aac484af9b9314dd21b586b95f2724f2da9b0c21e1296cbd974b)))
(br 147
(br 157
(k 8 14 0x51c9356d5549492d0c5a90150d6215cf77d139446fa9d0918ca7a614aba1ca449d4c306034514254d364dc8cb4c14ee65fd4cf62bca52845cd5b8ca4a9eb4c88a13632235317ea68af6092152d0d5623292cfc8c891ad9ec54909bd8e65aa9526bb09ea86abbe98e0a6ab145b9a2c9ba6c9b9ae6bc189e89b56b049bb074d286a53f93d444c9242b125284936a12334d1365687359542c10738ccfc929362872156a7aa55d93d4fc2b69a8921292a95264f49c8ad55d6b9b89bab545142aba1c84a28dd58d015566f11179284ae226eb19adb0ca1aa65149ea334d24a90a95262942854a7b5d945232a1aae8e314b528b2150c90cdd3d466b6cb)
(br 161
(k 7 12 0x42494af494a8b2f2524252155d1c24cb15d880a4a8953c52a12ad55d4c2ca8bb590d4a69613e6b24a8488323d0a969fd564350919458982434ca14150b04ef730a16e929425012c54a59492af4486eb572bd82ad2533d5d9654b4c1d5eb6c326e3055bbb95b212addad56193092d30d5165e2ab091128aac4614addf985d59fcbb16584d6ea6434871214350e2c55e52aae8ecb)
(k 8 13 0x4e53f2b62f4cb4497e304b54d86ea6ca6a26122c62b3114e488bb1129329ece53545b6865b0a67ee77511148b149fa8b8badc345db0a32d365f89b808913061b552ca8a89f10293262ab84d3c6ed3e24c3694abb4d893658c154465a6d572526a989319792f5f53a4bd112329ed1e524468a1af8328b6b1193271694a8b475584d94f3121a26d572522355a986b1fc21f26358c13f93d28a9b8d79716bab2aebad6eeec31066981f61cbc43582232ab698b12654631cb5b1d1c929311ec4daacfe1ec655d89f2624b64aaba3d4d974b)))
(k 8 15 0xa493158e72968c39fc4484a8b29494608c12c69f152222f511276c2426524a68a4a52da98d71a7311ae63d3d4516261ce46bac70924292cb5974b1524453a4fd2126e556965f9af06273292ae5b9cc58b1cb4a4a88a752631cad1cc9d3f89498f2127f1913b11ad86bc846ba7329273532329d515a658c9cb7e930ad90e0caba735b658bdd85314f46396e3771a4f6c64f65a585499fa73112c2504264b552a4c284ad39b0c6b926b39b8b126c50a94c3a48c798c846b8a963951132c7143612d248a7612166c716698a767235c730ad6bce4b59fc64ba8c14867e3265b255dceccd93116ea535e42928a55150d494426763265a326932910950c55864a494992d7276a70ae39a1c94d1da65a54b4b4c395b515ae182bb2b4c99ba8f210d798884d855aaac559743)))))
(br 128
(br 149
(br 166
(k 6 9 0x13b1aa655875f1572d14a28d874b26226cab509971b145619a62ad53a59454ee831f25a4ed2d1ed8630d9b1928e9d95753d8711)
(k 8 15 0x8f4a52f12d57d873b2770946c9ba5b112e71f0c9484bfaf92f42696277219b92196e844868e46ca9aae6e2ae9651e5b9317e32c4ee42c326e96a0d3350896ad63e30cab478a3d2c8dcdc88cb582a51271a6cba3860a9cbb9da5e34d372c62dd4669d0496a125cd7caca4e49d45b98a0b1ccb2fd4632da74724eb1ced573f17e5c455d968e486762e3532af47a595725b1d1aa50d57211971b0916995d4b6a711af93523ecd2a6afcb49f92da9911afa775d25f45a0cc46593b49d564ed764452fb18abca455e764f6bea595796c8455cf71913d96c44a3a8296894d1e971f619454dd57131559114c5876b2435f10950a3e4b52747d1160a7e5166347699274445bc6d1fa98c39992d2836b283530cb34e4e424d310f2d61919a7d1ca5cbd475b))
(br 151
(br 141
(k 8 13 0x133331cc8b2c64188131e66871272956a21d6225d5a9315a2c6669f13e14d8f98ec647c5a96e8f94f830878fd8d0629b371aa63d7c4494b732b63354a4669b8318f634995557cafa76b50faada3e2dd432da988314d6bdcd5f12a438f62856e9799a6c6ba3229c7d26cb9648d72229dcc441cfd6a4dc9f58c5bd4c528f68312226d92934cd42bb16e498cd2e4aaa36321ae53a34979689b354ad509552644cdb49dd046694a9327d6ab3)
(br 153
(k 7 12 0x1754a49dd8c8ca752d232908bf3dd6ca0a5aada9490a3ec11429697f4d25a4e8b54b8bf4b44e88596da54a26463c851f609274a51f1830dad91fa689716346706b5a76870b58ea4c8e9ee7ecb0cd2a52e32d064a54247c5c8974da77192774b5a9514351fa08975145c937632af3b968b7142c323aa50c15ba6d7eb3252a08c34ee424fcbf8e89918eb34fe32bb)
(k 8 12 0x107632cc56ca561966a9ca4909454265a9fe0c5992161d7c8fa5a326434d29247cb9c85424854b2bf5b968909432d15ac924296ad597430bf45945a88a1609650febf2861256cc93064e29b199c84d8c5458c135e0cb3b567f15252a4cb48b5888a590d6e5a242949294e911a9967dfa4c4b92d485265cc8783039ad6225563290d6cbbc7d964dc3fd4c4866e73183432ae6bacc5c94e2fca159909476a67b1425896a1dc9b64a4c4696a4b50950b0c5aa321832d9badd773b)))
(br 141
(br 169
(k 8 13 0xd335c66942b31ae2d4ca47d362d5254495a554c92774b11f5ad06b252c5ab2d3b4b4539962e65a799e850b24b92ec64a3eb51368fb1d2a1bca725cb4b255f11d648975ad549e9365169b4b12e4451f488974d9734158aac5aa725552d9e8cb26c34e62b532425cab4893652d056225c9392eb1276a6a844db249c92759e76b51522cd6b2d66898a6c64c24a518e5996acd4aa4c96a222d6ce2d496cf54b3c82ed7262cb5114a8a0a52a11725aa672d1a6cb668a12c29eb5c69a834f1ae9b49d629f2be9d9762629dd556a25ca1276bb2cc47eb29eaae82224b31369513b5acf65ab7)
(br 175
(k 8 13 0x69a1cc1976498d34b98343ddc59a9e4cd4f4b93343d9c535a6594bb2ce8634e96a729aa7945b2a5a2ce233716a4c537498c9579962565a29f3112a58cde224b54f424a54c49cae69a26e98ac49898f4b27359a0835d2c98909a5943aca1c65c8652ab25a225264dec64c52d99898a4d63283435584db057646566b7058cccb997f5cf4e5a6cea7699774d86459f6689726cb32ee437710e19ab3539734bd9cbb936315762856737498932cc50e42a5ddc69d9c5d96337559332cea1aac4dd82bb0918cacd6f3b)
(br 157
(k 8 15 0x2ef1f4cc58a5c53f164dcc12cf3fb98e699aec2c4c969a669b042b5d6235ccd29d1a33542b30de14d2e2ceaf14254a5cb9a9a3174f98898ad51269d092e72760a9da62d45a8c153a4ed34da1c8f9764fcd3438accfca5938cb49c2253169a1ece0865a9133f534bb9373116a989274d8b55996d4e5dcad2ee2ba9ccb28296acd2e2c44dad4bbabca6aec4698ab39ba4ca68b3a3ca7dd94d4fca6aec43ad450b06e62bc53b048f94eb54d97759d27659594dcaaa633d399a731f274dc60a636724e73b188929c97097649aab52ec59d0ecb4985ae84af25aaab04439af4d25b3126ea0a968612b1f11f6ba5c589aa2658337182a759aac5bec625a8fa5e6616d2628660cdd763249ed8c60a63431369355850cdc50d0466cb566b7)
(k 7 10 0x8e937a6abc44983112628ea528526e8fd8c9b9218f90a50acc515826a9278f8c15093d13695428d721d5e831415a9aa2828729d9229c9b63a4c41a42126958ea5250c49cf6823068329aada4c63d8d36324a6a528319293192a0d0d7646450d052d598b2943374645ce6eaac75291364489358d5659d06d6b7))))
(br 143
(br 153
(k 6 8 0x26d3526f4d26aa0963a6dac4de9a47535b5966b70b3c1869d06e235d37a6861a6c58b2d265344dacd6f531ae938b3b4c40a5d4b6589cc9c4eb5cb9add8625d673b)
(br 157
(k 8 12 0xc12bc9fa1226e72b11276096635caf5ac844c56a95041578a16095226cf21aeb32bcc0aaa9b5889b2cd2a7b2ca4fc790afb9c84956289892eb12a44a512af668cd26e4659a48936894c56a9328a56a4a466b65a4b528a94d2d825154a574b0a9b69192559fc55a44a6d16123325acab3d8af2d523372baa6b4d192cab5ac2a6d2e422bab3da4b3d544496719157412e65a68e4c5af4b9cb0c5592149967485596493f19b61aa855c84cd8c93f2c49fd66824fcb1c9c43ac3670f662d8659d1e96cb)
(k 7 11 0x56cb10a3adb0c9fa1226292c9d3f589464b52aab1ae9392d13193a6ea64a54d156a6d4cad95e9892d4e69b47619832d4a098315ed3273632ce8e49d2da9aaca6a6246492c85392332da3957a9b0d974b0c15846bd4d564b450a2c96a82ab29a53556a5dcca08c945a96534b4a96c12cc9ba9556ad2d64e4a6cb6b64a696283394b5576161887504a3a82ad14d61a8ea9d859743)))
(k 8 13 0x4d455eef2925288929446d6ab222a2957446524652155d1c3f93526329145b88ab30653776192d515212429921a2d6237124288ca68ecb12965896ad64f4adbbca541618c3484b9b2e8f4323a30706294c121a4c696cb34e8f3328e446b64a53f0b188d6d260f2c1222894f94b25430622b128d562c49f0aeab2234b6592915aab29ecba18c3476675316a58e2290a12354bf1aab548453c4509698854959651464da469cdcb4aae9cc244c9aa9cc6434d631128a4e63284a22254b528b116194565a26b6284ab16a64da46ad2c28587371a64dd86595554e5570916226d0e52cb16597621d4b2c5871160973149c5a4c92aab4718b4388955a9c59e228cd6ca2911adb2c69890d15265cd5355aee7e266bf2ac968a1848952b6bf889572674b90b0c24d7e485425a8c155aed4b3b)))))
(br 132
(br 149
(br 97
(br 159
(k 7 14 0x1bca118e872dc6eaaa9ee24a4a7bb11565fe9c4456e2ad7963dfd4327ab99499ba3216f832cb21566836b06baba82454cb55e535f2e6aca7aa58aaaacbf1234b8888ce0d214f6d652d59b093d57d59abd1c5e94a8c94510edd4654251d7e2854564cbc90947b991d566be55d455f92d60d573b)
(br 173
(k 7 13 0x11f23e955953526e5659fb5aa62c56b51f6e572aa5553d5c9552952a454796e89dd95454d74250531156dd2b2c1d576e6d11f949394d6d6554dd34251555d3cdd579d937a993b35d5731e5e2aa6ea84aac44b09ba8528a96af68f7506f52d7228ea64ee8a13f11307219b92f159a3d2c98d5488aaf3794b148ca76a9a5e5d4b931d6154e8f491472462a8c9754b6435f)
(k 8 14 0x955549f2743c95a1e51a4eae45197a0eaa35c91f2155a4ea2424aa29d85e98b5114643924555573b1393b17a9d9259b4675e2f462a8c9d3da4428e524a68a575553a93b2534b10ea310f2f429414852d4aa844b66e26e7f5557e31d37558a29773726f275091f22231e3e47ca3a1a249794644455c7d2a3ca44a38f24dd2aa16ea9444546979475f8b92b466a05125ecac99b5705bd5d27a3a6aa35154228ea35652f28e97cdd194895f143370a1a3c649bd55631510a21d36276b128a42c84a3a1d5a45447cf43aab5124f54b5c88faaf2f21ccd24e6ec8542c128251e3255c64a8b475f94731d292de94e459a465512bb412335f97848b7494b4cd0abeab2fe7a55d2f57cb095faba8b47a59654bc55cee4331)))
(br 85
(br 169
(k 7 14 0x52452d2c3aaaa47d5550d82505559891bad87d173311b35b3ccf448ad62229136576366aa1b2dd5294734e2a4d555ad86cd54419b2247064ee9e4cb76b23654347d5523e6ea94af933312bf5b9e8914c696950a15d91da38fe31e3e47ca197add528dd34e2a4a53d9895f2b34f49eb6a307d608d328eb65553d52e62b1)
(br 157
(k 6 10 0x1552aa5963e50b7493a3f5b33655682c12433f1ba60a6227a8d23f1d24f4139d8ca091a595419e8c158b4cafaaab28bf468c7a09272c5825045f887a0b74c152a6343)
(k 8 14 0x555114d54117d88911aa91f18f272933f0a16e9279fdcc9fd8e82a306b1fc8e2b93e638579b9415b9112850e832de9ba3a3055b4c682556524dd6f9ab4c49d1fa094faad0c6c8c12e51a5654b182d328d3e22ad3588a1a142fdbaa51b315242519639ecfe3a555152eaaaa7e5234d432869512a42a86509837528698a94b0a8625622a48c15085765d54286224856ea8d96822c4bd56c50b04b1cc66b5f11d8a93d2feb64f67e28450b74aacfc5ec545ae7e484876ea2b734194b4b4a1292d912d6baec549155c8a153db2b70a56e95ac70a5245ba4b58ebd0e62e4c793931a7afd463244693e58b04a5a7a4c562bd699755948ee4cc112d51850a357e58ab3154c68747)))
(k 8 14 0x116a1306a9a5c5086317d06bb0c1294a94bb4c2eec6a99a64dd069b2c6a312a5f9962b6cb1ae53aee5e14abb4184bb2c35dba374a19daeea629d467b0fe35c2872e9725252a9da629d361fd4623c5297b2925b45a3847a52d39da1c47ce64186e9832114260cbc2494226ee68313a2853d398c741d8c4f52f6c98e52e8b5319250a5b430e6505422349d96a32a35dadc61c9131757b79151431b27b29539b3ad83ccf4abb34950c6b1a99571823328a8728b4ba394915f6095a58a844dcb64668ebd97843b0469c6d3650d370ae305153f853add4c65da641a872f6596b0c60c73797d8c6e9421ccf2374a54a9635315f39d0d7632c6eaed469f)))
(br 141
(br 85
(br 157
(k 7 11 0x29e9323e58d0c9ea9690a5c648bb908b95896353e7a1ae962e5194c42b69f3dd3a9c399264f5592cf4e2872123b3ddbadc588dd3252627a52d056655449d3d5fa1b1c6ea322e6861765eb754d172a8a94b1b067b271925848d568d931c64c852a506b258cbb9a7552c25de9f1d9e977a59554c44ab1c5ca5d6337)
(k 8 13 0x4f54b1421ad7b371424a57b4f0a7e3c9f3593747d37632961ad7a2e4baaf66e444bd4b93747d8eb3177a5963a78d7304a6b244aaf66e2544aaec4aaf64e3658e2ab4b306c9091a5af48fb1d0e831925e8c9938a7b250e4dc9b6392e9315a554dd9e8c1ae74112b4d4d66e48459682a6dce9e375372b2908bd47cc2d3e7b41a18b358c94a8343a588e9ac8fd8ccb8d79f8d92f66e5ce9e8312a9f9414f69e93b5adc4c6aa55535a0a9629f414d48e891366833d1b264d64b4d2d2a14156d649f94f366833d089988d99e8a0b5e3f4b3c8d3474a7a7b412634b58d4ca08a14d54d4466e1937319293142d315a1cd4f6c8c95799743909370c9a0c356126ea7d5519ac8b91131928331589530ada1aa62b54f69ddcad94fa1e1e975f))
(br 79
(k 7 14 0xc1b2c2985badaf44dcc25949bb495b9391aa127b1158c509964da0c698e632536930a76bacc32526a189721d4fb192f2529cd0ca1cc4c2ac33714e1ceb74f6993712aa55d8a7197374dd7c3d8a1598b9126a14dadc4ba4e5ed692d2afc08bd4f4a0abf1e4f6222fb3127b55b29454d4536ab3119a94a4f415084ad34699367b304a2a5d9353)
(br 91
(k 7 11 0x9512690d3c3592b3d2b41ccad9ba5c375aea117a4e555a693da08a158e6a24677190c1909522544ad3c62cf592584908f2772b43b98341d0c1de5e13c77909cc418c59ba4d42107211ba41a4e32bb18e4c9825452112a7b3044c8e62452612a91b1cc592106c94b87331c5d98e932ce320f2909ccb324d429b)
(br 73
(k 8 12 0x10ea114258b24244ad6ea320bf370e66717a7750aec5d94237493cc5929b097286c64448d17aa125e9e26536b312ea6879539375d89129e7225ca7569738eb4c5694e335670bdb388f164e4c93349ea72bdb98dd27331a193d2f4a513d4bab5961dd2731c2849d6e8a15292f98cdd76177371dc8749ca71ba53b1d36314a52345d94ea116266a5d673b12a2b4476d248c9c58a4e7729c2c522976993f1629398e2c54f31162539ec69a5d9227ac718e5da55bb53)
(k 7 12 0x25c284fe26ea141aec294a94bb4c47f3625cc6376a6b3192508732cd322cd1a34d4a9b0995096511950dcd0653ea626e8ca845095297698a109969d6ca71421a6d7a78e6bb1bb3947566324b1475367b306418a12a4a7698c74da1c6994a5d8bb4d84698ebb59937142224a1578bb478a92c52ed31a69b2a6375554766e638a153accf61cc5791d4e54ed326d0f3b)))))
(br 157
(br 147
(k 8 13 0x1551931f2b73d2734908fe9ee647d56c70c19ea925558e5553a5548514aaacf5577d2aa555479eca48e91faa93d3045fd35925754d3744a97ea53055b3718a255ba56d43aa8ada4d4c6193d5591914bb1aa6ab8f8ad14abf11256aad264653d5cc9bafc56a72abadb2c51e7a34ebbb0c44a9a2454a939b93d5248ce2caaca42b4af37558dd5243052355a9b4c8c8bf5244aaab1928f3dad87b15e4e92150b0c5fa7a4eaa6ab6e8ab9f850b0c58a7aab608ab2fc4a98a5897f371425897f4926e55cf54abb)
(br 151
(k 8 15 0xa114b1d23247d1950ab496ce42b526a1b248ca3e4fd2947f1a47ec6634c558d5a55ca54fc4db763a57cbf9cb0c568aeab4c918a2952661c766e29cad4e652244ad58ca759c8ed5ea62c461a3aad32539a2b4c57d26a194354c528ceb3232574c9475a664c5899d661dd1da99ec66eba8eac614ad928abd324c5338c53ba4c5171ab1a3ac39b86ea629317e4b4dd5992da99ec52b0d8e4a51d2433731c98cfc8cd8ece54d4e36462b2439a3426ce6a14656ebb)
(k 8 13 0x44ab42566ea5a442b7361734d2cb3f58ee61766e31537a5b24a694dbaaca4c6ab191415159212b554885d1cd5aa13364f6c61234ba382ba2d6f123632c74b9b8256de9f8fc5692a5b12abd63aac5688725d376484895b375093d25ca68ad2b91d4bcdcd3a329bb1d56cb058d566e2c49b3b8bd2c4954b89b2ce8e2bcaa95ab1cdca2a6f4761890962572f6a5d1c57962233779ba5c60992a755939204d39632b4af37162569dc5899a9728a64a9d26d3)))
(br 161
(br 143
(k 7 11 0x252a6b74c9284b999250529508dd324d76b25aa68a0ab5ba615935b192a0929b5a5f4b26e43852c853dd493d52c5c95a5b2bc44a14ea15cc721cc78d7bba8e5b1928512aaf45865224a5a42ad50aac5868235ea624c879786d4bd924dc4f68377296615375694bb08aad067b6b146ac91d9ed4d56cb15716135856ca5175b52d860c9a6d6c224b165d4cadcbd260fcadddc56a6eb0d1c519629ed4d56d3)
(k 8 12 0x5d515df9fca0a4d5b29a5d55955d4ca08bd94a6e5c45eaae8e534bb29aada4c449462b562aba9b4c1774b27b55a6a8e56cbb171c094d96955abddca594152d7a325976b2ae96d1e5256d4130b4d2b6b9dac376825269b839b850a54a32c55b15acb2eaac95158aaea6c326ea497b252b2b248acb5162446ea52a1182c90a350cb5764a496d7c90afeb6a5893282a49454ded68b17a35d274986ba4c8b1fd862cc53d3d614f53ebb2d2868bb51ec22eea64b66f5b1af4b698b0a426ae533713e5dcb4515ae0969f9b90ed31275d8a0e356356a3abf0da9493760b25972f))
(br 165
(k 8 13 0x4a49aaab3726ebb929b5aac94a63471869889b55d4c94886a6ea619481a383794e3255f4717d37929c7a8f5355c7c53e522ecc9b090da990d516c6464a2cc43393f37a391147e732f111b186b1fc1ff565547fcb957adddd8634c44aaea65046ba522c34d50464ca58526eabdbc9fa5359b5b0c9eb7e17cd737897c78c935d87538f8b334c59aec9a89ba9b2455da661aa739176c3aee56e4e47d119bd8e5ecb)
(k 8 12 0x28f5b1ae53561ad8b12b59632536931ab32ca69e67a4f52a5184acdd62ab16232d5bb4aae489462b4b4aaecd2ea36aae48a54a6aae40ac43da8d3e5ccb48f6255775b0a29b618ba9129508998991aaac456a8d57271265cc51b5ef62cc9f23e6b94f7b5ad360e74719a589664a5929c94fa39ec3694648a6eb624e539294542ba14936926e7f222911ae53d15762b4b4ded6328ab1b0e9712e25cf64552d4fcdc9694d94d5c435264fc9d972f))))))
(br 141
(br 169
(k 7 10 0x1965c537311b2d7111a09396494b6cd644d8b552e2226c9348db212eab48c59add7295192a0923505562654b324c1246b9364f2325413652b3d29ea28995344caf4b1d7e6224d1132c6b972bd9c869af6b32f)
(br 175
(k 7 13 0x14b25ddc7325e55a1cacd8c48e96acabcb8a94648a7b1a6c8895b559a65293958d364c54b2cf4d444b9d055f4f29613e5bc8464d649196f4b579592a54b4508932d6a628dd315324bdb231cc53655214155936931564dabc4bb2d931d2b2a5a5e4cd9612a9f1672f4d96710e598d9a1d6453a8691d2d56b9)
(br 91
(k 6 10 0x53c90aec23b215d93f27b45c1a0c4da622ad738ea4c8e9454d541475574312a909379eacc5c8d72e682565454c66a1b2938edac6b94a20c932e7334d8a1475672f)
(k 8 14 0x4dcb2d3c951925e9833d2224b8b557d2c8897153460a6642173715346ba629916aa2af67a5c44fa64bd5bd3fa5acc9f9311aea2cdca8cfcaddbe7a909274c44fdbe96cb15588860cc498d4451623370d5a8cfc574ea2bcbe304d9a8d3e7a153451933f0af3a8ada89434f90845cf49ed449eafaa18afa0d3ca7aff3fa597324c9ca6a536ce951199aa3a4768214a8324cf220c64a4d0f59262a29639aa824fe474b0c1a78c79ba7e58d232cdb23650a24448cc4a5498a5594aca7d415e8a0b5e3f3d26e3669e528a198c86d6ab0a92957a284a5499114cc932853e21d1d5388314a244b92951d43a5c9194a8b2669f17a9894a93658b91434d14a5caf41edae4e5724863a52a6566264a11424c9ec4c93152a4c4c8734cd7252a7d76364b90c131e0c2e592324a14fd3453a66499a68711f24d6a24dba29d9250a65372f))))
(br 145
(br 144
(k 8 14 0x2931d08754a4c3da96af192568912be9e2468a98a84b2894abca91436b3d894a84932bca488f579ac509eeb656d4d47443a9b454c516129c6b24a4b5c94a237128b47a5b0c8e98629cf651cd751450cc6b6515314597151cd7a5acc8e8c5488c30b74b1866b0ea7b22d523148eafcb54c8a3b0d42a316b27aa3dc4608a524d5a64a1c5094b4d16a52a664e2b49f992998e8b5326622354915e1f55a19542c9a2b2c2464e2d63a988d912243a4cad8c952e8e9b92eaf2f89923a9308f26592af3a85168ec115ed91b2990faa9a88af27c64c745f95251d9345193314587d5b491112a515e61d3c609865295f4512252cc542ab)
(br 138
(k 5 9 0x53555504618d76c9194a4a4942a8dd4a0cbd72a31b2950b930d9632d45458b92b556bf)
(br 147
(k 8 13 0x11112f508a1b59eca2982446d68b119978c19ed6c44488aa4b6284af07c4390657358a9182af3d8a1254a487cc745d2c359494f6b627c489ac5495e7ba58c951516d30b58c8a1a4a624652a61427ea3191b264a32ada592915ea48a598b05519e82950f3315a3250e7f1722350e51586284f747142935fb2c5a8a394319232891734f30a6aa9e2e55a790a18c943a79494655a8723295a58910bf311436cd467a2bc87514c114a2063a9d1928eaa57eab2226289d16b195091117e9d2d5722444893f4b13f5b1225eaaca5a7acb12263875285725f9edb22cb512845a97a5fc443d97ad91b22eb55a8ca552a3)
(k 8 14 0x2a31123a61c646c8b9a78d9192af294a3ae68a53cb92225cc745ab0eeabf23231d7251db22accb6b8aba7855b668a4745cd154f1726bb645463a61c6529baa8ca2945458d723ad328ca8982c3b582e5b235ebaa2c4488d84c12d6365af51559512a31d1615ad8c88d15973d186474d73d8912e4a3b0d160876b9ac5aa4ca29834765cbca0941a398e4a5492ef516b8bbabc55556b9035a1f2eb7b0e9f4b12f6b93d9b9312636b3d8545b31d2a264982545b3632934528f31658a8a9f3d4beb64c4af8c32e69ed728ac7051b6662a2d1e9733))))
(br 153
(k 8 16 0x12930498a434d2924869b83232b98bf325965cc50afc98d2d87471366592a5192928ebf618d949d4c508c1274f624cafac6a14d9635ceb653c94a76964853927f195044da328e9ae285754fcc12de6c4fe324fd4d64a83731ba52592608c12954283132264934d94552afc6e94a51d834b5d8a68b552d83271af6327f1d29345658bd136b2aae53493a490a505195eaa44d94ac10c0ca494d251993a8aa1698b52a42dd531d24254b0ca516a50a82b959cbc5cac68ea8a5b92152ca0daca2a3ab1cbd86506a71f)
(k 8 12 0xc35144c5924a9392a5465fc9caf93954939608a6c9d932f2eec1a6a44652444c9a691126b6b5584fca44daaea630c60929535425ec9c43aab3f1af39979274dc94d4c6bcbe3e58c486524a4a5bbb0c5288760946236c6324c161d1c4447f55987530b1966aba3aa62436b24eb19192e6b34754d871f186988c390869b0451a1c9f17ec3938a99ec69a1c50982c39fcbd974b1924a6a65551d54c60d1d960dd508c15e8a565a93292929895b525934d192b4d1d86324bbad68b192a0ac35b1396494190aac56a9aa0d2c52d415691db08c19eb2c56eeea9b4e3e324c10ad50983211275492721d825353f64b4c6093193894b267e51d1d90b2e5f43)))))))
(k 0 0 0x0)))))

set_option maxHeartbeats 4000000 in
theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1.H4 := by
  intro c p hlo hhi hF hr hb hs h3 h16
  have hp : p = 112 := Nat.le_antisymm hhi hlo
  subst p
  obtain ⟨F, hF, hq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact one_case (q := 111) (c := c) (by decide) closed0
      (fact_or (redAt (p := 111) hr)
        (redAt (p := 133) (hq (134, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb)
        (blueAt (p := 117) (hq (118, 1) (by decide))))
        (blueAt (p := 115) (hq (116, 1) (by decide))))
        (blueAt (p := 127) (hq (128, 1) (by decide))))
        (blueAt (p := 109) (hq (110, 1) (by decide))))
        (blueAt (p := 131) (hq (132, 1) (by decide))))
        (blueAt (p := 103) (hq (104, 1) (by decide))))
        (blueAt (p := 135) (hq (136, 1) (by decide))))
        (blueAt (p := 137) (hq (138, 1) (by decide))))
        (blueAt (p := 139) (hq (140, 1) (by decide))))
        (blueAt (p := 129) (hq (130, 1) (by decide))))
        (blueAt (p := 105) (hq (106, 1) (by decide))))
        (blueAt (p := 101) (hq (102, 1) (by decide))))
        (blueAt (p := 97) (hq (98, 1) (by decide))))
        (blueAt (p := 93) (hq (94, 1) (by decide))))
        (blueAt (p := 85) (hq (86, 1) (by decide))))
      hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) (br (s := (0x8000000000000000000000000000, 0xaaac0282080000000000000000000000000)) 112 closed1L closed1R)
      (redAt (p := 111) hr)
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb)
        (blueAt (p := 117) (hq (118, 1) (by decide))))
        (blueAt (p := 115) (hq (116, 1) (by decide))))
        (blueAt (p := 127) (hq (128, 1) (by decide))))
        (blueAt (p := 109) (hq (110, 1) (by decide))))
        (blueAt (p := 131) (hq (132, 1) (by decide))))
        (blueAt (p := 103) (hq (104, 1) (by decide))))
        (blueAt (p := 135) (hq (136, 1) (by decide))))
        (blueAt (p := 137) (hq (138, 1) (by decide))))
        (blueAt (p := 139) (hq (140, 1) (by decide))))
        (blueAt (p := 129) (hq (130, 1) (by decide))))
        (blueAt (p := 133) (hq (134, 1) (by decide))))
      hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1.H4 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H4.result
