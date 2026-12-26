import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4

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
private theorem bundle0 :
    ClosedState 112 238 (0x800008000000000000000000000000000, 0xa00c06e2002000000000000000000000000) ∧
    ClosedState 112 238 (0x8080000000000000000000000000, 0x8c0282000000000000000000000000000) :=
  ⟨(br 112
(br 79
(br 133
(k 8 14 0x2a2c3d4c8328c9eabac09b2b997a2e75f366525af67c98834747328a93cfd0c5ea869ea625cd43a29435c89323c5ca6c40abea74b28a2b6afa1925a49212934b68a57390c551839e4cb6aab53909212566295850e42c5a28a18c9a9c860a2f4c927256e42c5242cb9ecfcaa96db38b93aaa23150e48460d44a14a8a8c86962e4c5519672b2c5a294518aa690d29460a06a655c860a4ad219e87d2f59b222a915390ae6930ce8695d3c921a88bd564a960d9c525829597b4792ccc5c97a24d8a584d182855ccc366c62a59b99a0c609cc6290252a8c51549ad98bb3895b58a2af6965194f999494c6e6938683e9cc206c683192a329254945b98d151a4e3b27)
(br 157
(k 8 12 0x9acf44e66aa320662a6abd13558b54b18a32f66a315ab270a39e9aa515355ecac9595917a25d8b355195d17aa8cac5ecc5339ec445a9334aa9a0b99993362a544a67ea3a294542428e8abd067d152a52d395893331546b59a94728b49267359ec646c94652c6093f6ca54a3999330d9b38d9a5962315473f4d6321e4930bd6c98a950e6285b2b11b24d53762a8e132514762881b3cf2424c51272716a939e67a59ca5b3d512126790353d1c4e8bd8489393cf52a296c10cf368c5344fe31523090e68195149c3c378b39ac9c4989da3a53395885cd44a2aa2514b9a3b144d58b3d1436299240c81b168e345272951c74354c528f6556e4a31462c951d9c82dac19fa6b191026a9572599862cfc62a669ecd64f05)
(br 163
(k 8 13 0x17b2b25709167a2c643663325125518c5514a9947255e8d932c6c8bd3cd641e6073d17a127896ca8e1a2f55916aa2a7f3d24a9ea8c92ac6332927aa289d0872d53b5d18b390a34e93fb3d1632284b308528e5295893216ca2c542c51ae43af6133506cc34bd929334646cc952b13592a5695b3860c9460b546a97a4ad3362a1c6aa1a95ac92518a2d50687133928d620d0e4b18a235aa5a8c13261a9ba5895a670d2633518a5ec95464c55d25258d7a9595353cfc4a57b094e67b1113a6289b58c6798a87a588726c49b144da9d2a2f48db04b529281da44392b45206a4ce67a2f53d06631926c5518c12d4659830f172255825496b1b26aa48a35e96949c244e96a32d273958c749e8b39ba6a4751b525359c84ec6452b0268c6c6c9921e50d59a922d66b25999334c42d5b23658a24d93251499989359c6e7f05)
(br 169
(br 130
(k 7 13 0x524b31392bcbfa6d264e54a64ccca8a929ecd4306673113d9c8d95249c94a306221e6b2b34d6662a2934c5639fc949b839a4d8115ec7b2c64c445c6da236aad9526663043266ecf0c9428aab0536a59633313fb6a6ec5b28b5304b11161ccd749b16b632cc52b4b68c5acdc4d715a49b26a3212431d)
(k 8 15 0x4acaaaa22eea5556661175b5445ceb6a8d158a196a51b258af48d992c59ec84b697a32ea25153fada7b250bd86899c3440e1b594390927e86a1e7a495625b55510aaa8935658a4fd4a55448916c51267519657a149e294f24cd0f0d18a554bd4999364cf643290a943895a295b33c56ac458cf4628bd58ca45798db2a93251425ecae122caad1922a3092826d569334969a2be7ac514e4f52624d5eb5252649335894ebd90cd44264a266d5a58b5266bd3567a4cd590d999c9453cc49c94f2b4396d29c60a945392599af45cad45171253d2e4088d15439a1b8911a812787d43b164231492d6c43657512920f2d9136a710293929254d65698ccc5e8a792a62484a795cf52b112724e64259ca1a9f3524d9e52d2129690b3c5252b9a8b549ac6a214e2b5371e5272111b49ac6524d457a4d2b0954994f4324257cde7b1d))
(br 181
(k 7 11 0x50d594398353d43909034d5632912b62a521971d58d44c1a8624eb340cfe32cb8cfca2a7f37253434993f2532153cf4bfaaa17b21a0a2260d7350e6b5b21a26ea89379ec349ba56c5a093d48543948a2c6449c248791b62c866acf1414d59e21cb128721948a72cc9fc0c50d0e7aab)
(br 103
(k 8 14 0x58d4f0ada7b358dd2c2cc2e436c73724a90a7a484a4a43655660a4c69a56521a08c5486524650d2b32916b25253219accc8289acce328e91d2aa8ec0cd952643431514c5293274b2064145a9cd275b8d96320cb3958485279358e6e2064b2439b10aab096314e693a1d7c1ee0616a732bd2624e9e5b559292a8c4488d3490ca449d04b3a423569f359997358c99d9e56242828af4d9164b1366324282aac9ea6a2b499c345aca64293a1e3c99a9253c52eb33750e424ccc512186c6c84cacacc6452e4325a092b4f457a4e3a090cccf641a1cada8627b219babc9c95190d3c4890a20d3357a6e6b83)
(k 8 13 0x1273f13fb2c148293f1725ed964b4128a9c93f4de22275394248dc866a4849ac2460c96824860a445392429fd05b2c50c19f93f888908e725a0945273051468ca42928735fd398dcd482a4a4d54646f06486e64e6874162d6c86860cfe0a32682475412729be5c93a064765781344598f64e4b8c85273f282a295d9bd558a26b0912549c1428e6a0f31b49c75635110d5e9593650e27e8d949c1a4c95c0cb321a9a835c0cd962d0e4226ea1e0cab2c6a19ac5561a9aa4b5b183958739b9fc93a6e818bd2d6869351840d271d4945ea3240e433558ca4869a35189ad2d662f46497b1d4e706436c62535b2b6a32cd0358e7e2c79718a518c520caf8318a7f18341966a795903135487077b2e2aaa735b2528ed8e6e1b24b2065ea42931b3832ae873d)))))))
(br 85
(br 83
(k 8 14 0x2429ec341b87d28a913993646676cd11e4488343d3312644b04f2243314949fc656a20c4b49c9fcec81a7e874284498d2e43d1f2333328e8ecf53abd099c357e2b49fa568518288c949fcd456c76424cc54489a98bf3067f2182a044cc48a130d21249667350ce11f3384ce721a993325c88a4488a74c60cb9093b31d4c39a4c4850e85935a3a773350e7e2144ea4b33133474ad669925a9ce564c54523290cd49acf4a399f0d1923251166a4258a7b1d81a5491909a388399867259474fc4268e3367fb3103a3a5616b474ad33eb85ca3a579f3995f27e589cc8ec0c3fcce7648c39cec90a535f93acc4348294b2160881a448f90b21668ad19d7e222b348c5fa429317e23f21c5b3e7325866d0c5e963bb24639afcbe40d0517e4910366a44a39fd0f9d9734ed4327a5fc8e4e2f4d50fe39b350e8b)
(br 78
(k 8 14 0xad334a8a8c2557b3d2a243e729895a2c50b4c4aaab59a20c7d22465916ad4389a9f42cd52891169aab67a1c45a9f489252ad519390d19cd9ccd42c34ac459e92326aa98c7ca48cb84a733d4ac74669aa408519631d266cd688b145883106489c48915d9aa857a2cf1d1926599a6ac0c50af499947a28cd8d9ab354a8bd212b123aa28914f5339ab34334ce9559c6468a6651535508891aab326c6aa867a3446aa849b439313542d63f351199cc748e947599452f5433d4a8cd28547111668591148ca3aa735998c9216cd4385e967551425e8bd3599a43d14848b3668ada8cd4649aea59e8ad43c6599266ccc99c2c4897a2a55165883678a164cf52a4a465cf456c2d470d192608914091615164cd52a5048caab3349c48cfc67983395983e9424ab24a4c745099659a0d5305)
(br 68
(k 7 12 0xb129319091a2c440ca4a8a952c8490c446bc257b3d0bf286462345492b414459e2f457a9467a16524ad4317a60953330af99d1448cfc5e9422b50b2785c34608b94a8d12fc872553d6a8854f4a290b2911693c2c4290fa2c7d7a4246aa44909164aa155b1d1824f6424a612424a96a894b04cf869092fc64c854a4344a97b0923e85c855b2515a4590d22d0a2fcb34888122c4891ab3608cb49c9120d5305)
(br 63
(k 8 13 0x99accb2a849b1e42f91d3369e294e64dc8428485a78e64dc14508912d56632d5245cf459939828a53c856c748d90890ab4d5192a50f251ad652234408b5549a35318d031422d6764d8d593ace66932e640ed62b5034aea6919034ec4d88f53267231f98b20b4f48c99cecae62c99cecde206cd19a54d36b34ae8e266d120681126a922d0f1f23a56a563346598e06414414e292ab45691e4d91b1d24b2b19a82a45661f493548ad15281b550545ac426e662b64e4cd39688418ec43667532666319b2b54927086498ec1e6435315a9398c90a1b2b4092149d170b)
(br 88
(k 7 11 0x1554a42b57b3526a5ac9481a1e488cd496426096a0b39ab34b59cc646aaaa46448af66a2564aaf67a2449aa764aab64b091a25490360895a89254f4a9304aac857a32c8f0e248acc9b6692128c65a44c13344a916855688f35c9526d6b1d15a4e4c9c852a2931d548952b4914591d11a56ce44aa456705)
(br 73
(k 8 14 0x8b206484af53504909531d0ca484854961a8d2424850f868a392a9454d219e8bf30442c861a305452163a28e4aad0b35fa7a2f50ed51a2b511b2d52a4d48b4e60a22d3916b039e856a4b411a457a344a90a5ac7642cf0d58c84ab5622504b3828bf2ee4bace4626c636785ec94a2c16761933d0ad60afc5e96b11063918c12ce4a594af8dc14bb95e494bf3193d4950515a92cd7662b4b54dc86a7332a6318c99f9732424dd4e362b4a98c6672bc59a5e664f6062d50316a953990549d171f0b599899c864e49c4bccc760a95e881608bfa8ccc5ea8c659ccc661c33e4c734e4689295461a5546495b054f52590ccea62b4a915abd1925489556c34d59f92712254a4ebd305170b)
(k 8 12 0x1366bccc908c199cac21c954ac2f90f6710e6617b3341a863b05f25e664ed466324e324bd2b666596873f21a1b55a2a53622c4d2369998446d9551598a10a986d64f22662d61e9c86ac750dc69849ca665d56b652465d464c3e3a43623514a842cac216568d10aad3345452a2155a2bc855ac74a8856d4d6a2d63b3509b99a2226e6a54e8325909531673750c14335a989b599171b1362849ba9967330b3a4ce60a284369430319a5796a9513650aa43391e1bd5223d3b5a8269cc8f2225095d22b323ea7a7650a2e7acf)))))))
(br 157
(br 103
(k 7 11 0x5dc4f656d543c81967334e44a8b9458cd29cb1151a2a55662a29513b4b4994b879451474ed9ca9a934b0754e96ab1292cd9cc7426c6a93a9baa6b3668d147d25a595515b3553495953255892b24a4954958acca99ec245384ea552623aa7458a2a2c5968a959a93d28a99a545aac25867259e8b3523b49598b5515a319)
(br 133
(k 5 6 0x16a28e731d1472b28a5567e28f1199af49e9aa2f451ce63a54e0aa9)
(br 73
(k 8 13 0x252d1206589669397791cd4316524d51f9eaf45997ed510315ad1a285fa6a9ed157a5853d09562d156a2d4a2acc9fa9dab1928a51e7a254bf28c84cd454e8b3d62895147354f56a35d350bd4a8915fd5499cf5ab1123e6889d0719fab5472c3395991f32553052a65743a92b471825aa448ca12ad15b39599471b33f14b6ca8b190a36488d2c68f095e93f17a6ac25532509d9c991a294b1494e903a9ac6a213b4926ea4aa70918253c0e7a12a275a25eb149aa069bac49aa06a7a3893accbd2a2a2cd44ea8ad131f538f868ac4bf1035157a59da254a8e531d)
(k 8 13 0x29c5255d4e527b192b28f3949ce64653599acc416a294a7a3153928b03a392b40cfe276662f53528b2b27a66c0d4ea3103a38bd4acbbc0d4e8b0cb23eaf4591f28a9cd1c5c9024694a7f4cd662528d2e484ac481b644895a9d519bc4a4c59a8bf6a95b18b1f17b29a28d956c44cce4a314a74ce7a2a6948952ce7a4a52ba2b1495888cacc99eaf49594ed519a4a9523144a58a7f29d6628cc18d953cacc95ec9612314cd25429e6624546bd2526ab449a8c59c94548ace323149e97e28e527f2722fea22ce7a18aa394e0c2d57e2d4c559c7c9c8c5a88bf8f9092cc91d14c7c0e7a2fe52a78e9533449c9539faa4668d123f5548a3a595339cace0a7b))))
(br 73
(br 133
(br 159
(k 6 11 0x6497f5331b45242d114ea90d9569215789490e1a64ead658950854aab57e14e95252ad51d830d18da28af192a7ab547869a2c51b25498243519a284ed548cb248c952ad51e7abd17ad5)
(k 8 14 0x16fa9cc4a795362d045dea6cf945c3cf498a0a9e9552af71a2c7c5048e98b4545993516ce20a8e97b311aed9d04436ef3da9d2c579575394618d1e2fcd7a28d7246a0dbc9ee1c26d4e4753d57d5ea621aaf0af9eaf6534314fa995331502315a318b5323f29458b5548b568ce451d7e35eee53577546fe152a74a49d1478693f1e344a297b2517b2914a5694f94c86ce4452918256a042b5829529292aa492a7abd34453d5e5dcce14ec11aeaf26936a88c12bce62965215f053145dd5e5c5832540c86a654521095495925aaa4d12424eaf4ef3321aa48c3d2c5ea1b8f318bd2d42755a52962cb18f86a9c8697aa33b843102bf21a82b4c485a634e8aa09219993d51e2c28aad869a2519cece28ac51a2bf0c5908ad86b0429c9d1d8a32baf51727))
(br 103
(br 89
(k 7 13 0x254ad474912424b12a4a766274833181becc633b85b10c330f26590d9092a072729092a1e63a272662e91d9088c52d4251ea2373f87f19c632a23712d1f4f1234a6a623b5330737cb953494a5cdf66af129909470ff553aa724e51b8e8c5415229b)
(k 8 13 0x2544ec152509d4ac74485361cc4461a9b52905063529414752b0d53b049088d3f9295493a4860a0d254e832192887254852cb218e8691532509da091b0d21a1ce431d658694744ac0ca0a3a4dd338287353d2a23a959ec3582ad08290b0d40c4292346a3b2156850d17210912f93d39c0d4e2448b3544588b90d04246428d52b1499921a18569a33315a68d0ece28646ab49cb14a59a31d8189ac84485234a55a48eab0d10239a3e919398dc148288d4094d4ac94868ad5494b6886d4852b1da988ed4c9cecc48837b163b4345abc8ea224154b688ad28a4e63ad1236a2cd52a2071d5490554c4a9a23dcd4688a1a54e62b51f1d11e9ac9642b5))
(br 145
(br 89
(k 6 9 0x24aaaa4433a7b4727b1d147998cfd7d164b1479992e4ccc531845d5411b4e57213473f93d27b21afd3c6c9494a636485570ff4f998c5cf490ca51727266a98c54ce4eaf)
(k 8 14 0x5f5dc4857a4aa9ce7873a1abc93a66cb0a3c261a436c24ea8c65943538732a3335f884c349d5193724e5b095539cc2f54e3057f33d198c9e98a4f5825891d28a4eb142faf5463251d23a630c65f23a7326639e2c87538c55bc486ef3757c0ca78b113a4f5055494a2f5632718c7f6593757cc9d0c81a3a7362c94a1c3c9354372643666304e7275389eddc5aa1c6f1518690d4ee3cafa3b03519dca39624d6064f6662f51d0e68eb044a90ec59091d24281e4c40ce73321f16266a3eec876b8c59af21121cb8ad3fccca7a3b1b65847e4cab9cd3910da889560ccd1b5f89993c5fe3c870b115739c851bbb98742539c790f4357d4c2f8c52c64e314bd2c50e09e4b11d90921609cc62a1c4358a60c9d4e484bd242b128ea104f86873909519aab57e2f486c9c8693a8751862a4458c744a6428dab494ce4ada7a94c9d5e8b))
(br 163
(k 8 15 0xbf0d16a93f1af35207455eca45057a5158b1f27e598bd2ce6b251519a9359293d21c29db2bf13346a8e530d166345aa9ea4a514a7b14848a72fd67a29615addca293a5ad94a2b546a96ab19a93d27ac117eacd1458966b594c64629662756a2069889553d6777267652b8bd27b1f28b310bf35d7a2ccbd4ac96a64345ea328fb145757a59c951a2f450b5c5aafc5ea9c998794da9eb36ac449f860967338c859cfc6085fa6d6733928a72ce3e2fc9ab2c314bf4dace370513db79a3494a9cd6ae4dcb996735575672aea2d4e9654c5f95386a545894ebd2a61e292a9136b314b58b46722c46ba5c9b0c54dacca587326e7a58a9c5e94e31686a5a8e062c4bf17acb2a6bbace371d)
(br 142
(k 6 10 0xaf43c3466343272929219b892c6d43a8b14578b5588bbb2d8a314b15b48499248672a7a19214e66f3d1879e8cb588bd5f8bf43a1e10aaac849110f451a2b5a18bbc866f2917a6893181a1f1f)
(br 148
(k 7 10 0x7917abf27287a1c494f21aebd438d743d6309282aa95526f5d9a9559e8d7123550c95555a68cd46b91b6495baacf57a43caa95b354f56b2118a9e8af2aa36ab46b99287b142095a5550f3ca96424fd33066af4386b9833350d7f0d)
(k 8 14 0x3248fc24192a555666325551ae4deab3d5e8d7544a8a1e9cad6acd149ba3664cf58b211165991b5e8892a49bb653d2b2b15696d62a1b2521aa497f0e7bf69c4091b8f15e5aa1e665456255486cfc6cd0ca895f3762862ce49c95b338d899224acacc65b4465aa459a4448a8b5515e4a9a254b263e12ac92a2a92da4cd5a8695263d67590c14e666326a33192c149ea66316124f60a46ca7cfd3715b655443258b3d17a2b438b15022049539cce422bca91929ead44c992c519239aab058f89e9529896d576b2266c9bbc850d16243d8b0992cd49b89acde7a4f50d62905534c52ca62cf53599848cfc486ab3d4d63e4844de1a2bd37b6b2452a7ed727e62d5453c3e4a365032bb334e66311)))))))
(br 133
(br 159
(k 8 15 0x2da524e5968723c5690e9710dc584b9390d43a9c3b98f1423f3d90d2b5053790d43abc4a5314ae1a4f622828bf4ac8c911a2922a7318a28c157c34d139d8c9e8aac46620ea88d553921ac90cb399164dab6424f52194d4c949964652e32c872aa959ed5e2a494b2c959ed4e4ac37952af12a90a9d37331295794e58ca706f90abd17430813649d262cd12aa964a8e0f78719288a56564a52b505474894712acd53d5a18a912b4cda694717e912b456a32cd25690b168a2cacd28ea927493d8495d1486ca67a192a2c84b2c9e0aa3)
(br 147
(k 7 12 0x636583b196634ad0e4351e2f4a145afc21cb1a0a3b418731ec378f63bc78335066f2929097a7b21a34506873b87b2d683958b9514832427345abc22e8a5c85763cb198cb1a6698a8a772c669a2e1a2af3d51448e8b212f6ba1830d0c954c76922a4811ec86a2c5e90e8395a9c5c9021338b1cc8f31e3798c2f4c9288b9ac95c5f98a7b17a4f53156a1e1a485453460a1726f1172332432e8a9ca063aa3)
(br 156
(k 7 11 0x5141f64ab9296495375308fdee8a1cc98a048fa9856c95729515e518c55291e52cabd0ea6286c59491f5ca2c668af929452bd114a8a9b14cd445172b11e929729584ec744793b05a4aa42755e20ca35a98a3369ad1)
(br 153
(k 8 14 0x2b44196f2fea6af15a57a5c5794a9b15ea319a294a7628cb33464a9d5a770be439532fc88d2d5e2fd2e2454e21ccd4d8af5189b28cad15a5a8af4dd4d290ad92ae6428117e51e322dea3918c12e43cd464a2bcad112a51512bce62bc7940d4c6bae6422bd570a7a99732113d295362e5471195a546684eb355e41546d107b15aa386a562ee546a65268f0d928bf28e52525512c295929a4c946bd1486cf6222ea60d4d41125a9a05292e642a90c6554f6658871227b5794721c2bb2c35c7635cc63ba0c419ed2e1927b19aa2a423550e835387717cc78ee7b2eea795c54a1d46bd)
(k 8 12 0x2ab452922bd49a9953a7cc48eaa6435455e95362d04c3a9e5ed87ad865e1ea73d1576993d131bdd54a0b265456f98a7aada9c7c5257e514c7d4c37a929ed5d5e5ad5f085a2d5d4e55c531cca9a0d3626ca2d5cc5d9d472b1ae6988fb4cbb9ae33cd3578b54dd4ca39888f4344795f539e8d359c4dd4e834b09531e6f21d5e4b8735385c98f55cde4ad0eaf25c5797a43afc21d5518b2baba9d162e4259065bce6af2aa9e91d566575721b494d862962af2ae632eea795c62a1d4743)))))
(br 103
(br 77
(k 8 11 0x13d23b0f23b1b22257a8294ccc46e0a51cc950e3a43d1b15aa0cce1aa90c5948c5296222b48b46e3b2b20a22ca247529549414a6b20a3834185966f051923654b4123b29a984f55ea4c748298b4118b29a19591035315586d05111932999c844960a8e9114a61241451e0b499c90d2449c92305505299989144456953414a457a231d90acca39373b8959591660d0646ca1484a3b0739599652527719a82a8490c7c45b0a69d52486b2afa9885284afa18b13546aab38314156ddc88d1c4961a90d4e6735)
(br 71
(k 7 13 0x2a4b52061b8954850d39ab4ac91d90ae486a84a5a4241482922330d253b1890c7c14c5b91c0c9cc44254ce2555a488de9e46ca3ac723157919058f9034e509a3eece613acd2447925acc2152a2b5026883990ead26a8eae42563ab581949425030de7329e4b59a0c908ee5091d4e63e4151d8d84b2745a97287959ec5296219ab3258b32c4e68b)
(br 69
(k 7 12 0x2945c88c58947529cc4757258a1c909021233d43481cd52b287216287923b295892143572a7105a99034e6463d8cd1dc589fe9e28f093662c6464268f6318b91a8f4f2583cc6c33d1c244a727c8ce6b325214b43258f64749299b5b23a48457572aa8ed3c94a3641673439193526b1b2aa9c891158915549e2450f232468e93586cac94955829578ed0ea6af)
(br 89
(br 57
(k 7 11 0x364af27aa9aaf232431f31e2bea73320a9e91d426a636553c589ac6eee4f49ace7674706f2c45c9d53a2d5214c867246ad20c9c99a4e8f2754a8952b51a1e4992344a9d5224f242505779989ed7c8ed8c90963579190321a630b258c8ca0dae8f9f12924a90d4e6618d6b54e8f67)
(k 8 14 0x811028e9ec4893a7709d8e92528b112731d6691d222cd2c67a2442750646d23334e60a274319026723aad212592229129c8e891829dc2729533959489ec6f63040a748ea44ee1b34b3d89d4149923a9129c488993c89182a0c5a9229b8c58f983999eec64b1024351d1427920a34a3a890f281242948ad129552b6b28d378992442493a16cca8d20a46a04ee25440d4c4ed051d12a6908e414a2aca35062d51d112c5256cd0de8d3dabc174ea205221228ec7cce2449999d5e2bc8d122206da711629cd24909a719cdc47522cb3b93523640eaa7526b3911a4ac746cab43d9110387b2ba444088d8e8b22855a2943b1ec63488dc3a9a6449494687b2c522233f89187c99d4c90b76a595c6a8ea469fc99a422760a2859a230b52b92c2188e33876acabd074f))
(k 8 13 0x4b40c48875299dc274a68712a234872db4c4746292a779188e9bca1699ac998955bc9cccc8ec7d37a989d121a9a55a673142112ad286064d50d21acb07986a84ee484692350221d3513b1d415a226aad47456cac2d64703135a98d2a091b3320a92ce52a8318a284d18d8c534c9aa1bb39988ed4e6e21aa120e567b0ea234ee5244e91a409627721cc6142a910f0d21a95204d6132772048ea1a90a54e627b1d27a216670d13d4ce1aa90e610a7399c843b90213a734a953356590d18221d215788d23a8715a5a9ce067710d90a05060b5819dc31a1a41666a92528113a4d66639a54f6a7)))))
(br 145
(br 67
(k 8 13 0x4ba3b030b6630bd118b6274af2985b31d4c1994e77086ccd1ba9a56478d140d2b578cb35c5cc0c634b864cccbd21a5e9526313a7719b032c72b539ec224bd19a82a755e32c9d4b9592a4434af54b34b927a6c88f2759abd53a0c5286b1fc9d5697248529588b11626b47c589fd7e3648e9ad5e152668abc36b3090d9bd89adfd9355c9695c845ec0c5ea1b2753a2c84a522a4bd868ad2e49a97aa731862ddd1d2c4275a24cd7a4f1b24757a63bd8c521a4eccc4e9635b18a4349d5ea9cee19aa723a66a76063149d18a4e972a723a7f4589d4a53d0a784d1e56a3)
(br 61
(br 83
(k 7 12 0xdc15333485091bb2490c743c992588c99e899cf499b34b12fc464cd0925d8c99884a2d3325e2c81a5640ca9cccb1a66272c6458ff66af18a355662d4c94a91d4085aa54810f28b1989ca56955f903519ccab93920ca8c7566484b11525aa546b28cee314bf28d1727)
(k 8 14 0x53c4ec9c628d9cfb064a465cf49ea5249f2fbb1626c93cae2745e93a6713a7799899a73630ee99d3c629ce3e11a4888c5287148a3b4f1b26a9227329250c9cfeb3122258b539a4e46c39acd2b3f891478a156cb1a4e7f47d16bf2b6a981bd6f1e3152b3798310c6697e58d6d1f0b1818ee6b1593709c5f8fc81a566b2363baa645d6d1f0ee2784fc795581ccf66162359dc82acc8b93abc5892aa98bf318b12b91f0c6bf242d92067f1f86b37a5c56d33868af3988d2f497948a55c90d2f49c942812e5b2102d921329448bd2e45a8ec5ea665120695dbc7d4e8b94a562a3))
(br 55
(k 8 14 0x18a5bc431aceeaf23a3ba5c11ad92755e8308d47d5a54848b151f5091d4d5215891b17d96314629635b18a589ac959025cc7d5e8b1334193d47c82d144c92ed911a58905529fc62a93330c61d90637b196f273474cc6c9622c6065267233667632586c9396290358d1d3311a589fc99a131f058b652a2c542bf266588692849d4687947d324f39862a3495c7d5e36490907331fe4eb31270be57ca47346941528a54c8409a54115e4ad7a8d6c929344b9588ad344c518abd2e53aa3)
(k 8 14 0x1229381bc0d27b1a9c4e909538bd3b8b12f4bf4b91d0ce9c8914b8913bd8c6e28f3307e424a7a3d8c9647c58a3e972668f9fe9e1fc48a66a7938b119a81294990916cd24274919989953c444e957629a277282a4a72446671f39acc4c92a4e89d3b89d3f91e17aa7acd2e334bd13312d9a324bd9ed8c5ec9d4e830fe2f4be314b12124b1225f0493c9cd27538731025695258c24b1ce5275fa2cbba824351a26529449332665f53c2fcdc2ba1b2915a529ccb9628bd21b631725f18a4c9cc9ec9d4e4a48f588c92b448a353aa3))))
(k 7 11 0x54ac48690958a2c6b89d23ab54188eac5a697095a9a86256662d5ae2c5a69b2064a4635489d20440972a90638ec0d3640d9b25639a075321e6992c6297a568bd3898d163346696aa9212668cd3caf506a721a3650517a539358186f364757b1a25ed9c9aa3b0313b2bc184eab4b13144eae4568c51e54ebd31a8c5393a13a48c7606266c51425ca749fa52a78688ea74b16889d4cc8e98a53d157acb))))))))
(k 0 0 0x0)),
    (br 112
(br 163
(br 134
(br 158
(k 6 11 0xb4c7497d746c91d56706634ae8c560da68295c6cabb069ba57092ea8488ee0d2b8dd146a9895298a2c67f2c769365452385be0d2bd98accbcb1d06ca4ae632d20691aae9592f0e6b1c8d4f3f)
(br 172
(k 7 12 0x1372071107353d63968739fc8c9690f29366a7ac653daa46d3f828d594d4c9b8c5968b38890394a7c538bb4392a28b2d82881a1e528d27eb4957a29032573f6695752537848d52364ad8a8741462b365b41206b29035489b2cca7a36951368d2b5b2464a4c0d0f46ca9cfd9a5cc81a1459aa4d927ecda28edaaf532a75b16fb6a82abdce5b2f)
(br 102
(k 7 15 0x8523c48c99dfd6743897a7a6e4b4d648d3747a4c23e0640a0c24d523255624d374b55a23688a54999b48b5ba6c225264186526d522229b2669fa4d2a32516a70da21d5219c9756a844b8a7294814986d205364ac6d25b451fd16c505fbbb1639ac64ad2fa78a29cd4f58c1fe5ed911e4fd2b1115252cb4aaa7f492383f97c49a6ca4a5b4f5b93f0ea894652b539494b43ccce6eb3)
(br 74
(k 7 12 0x9bc6cae82fb04d93caaa52ccc26e365566745152629833f13f998a9929259a854ccc81a1ec15163a2c7732674f91dd4a8a06464a89e4a52eb55999254ae7f670835c89b22c3cacdb22cca4d745ca8253e63454e85f2369b54899a6c99a0d832f)
(k 8 14 0x13f375053513b032822ce6f45119365514e84dd7751137495055236456c0ca8a7d5360ccc98933a8a8246d232a2a0cced254441a75b22625ba6c99dcd4fa4cb44db2e2cefe48d1e3054f3f1774b4a0a9e8ea33694fe665be6e2872d12da9ca45cc0ca885c9772d2c345252d9136a9bb941282a7ca519476d224ccb2ee7f331369f9772b43d9c5987f238b35b95b538632ec2dd062cd165397eee4fd33083a297f1611cc513ead0674eacc459238c91256a9ce6073a991d5166646d66472922161222cb396adc9f925b3a6e9710927ea2cb6a62049f99a9d3625cb72ecc5a6ca9b2c6590647041ae53654d765f2660c7331376d9689b548b96c95384896ccd53a2d9c3151654a9d0e504a4c6d5d206b9d1467d87b697350f32467062cd8da0cb4635c15ceda4a4bba4cce9f2f)))))
(br 149
(k 8 14 0x8889d8189d3783316cfe25506b3266142cd0ff1b4b5335999c4590359a9c599a6576468d892accd39f8cd998cd35488ccc99c6cbf8b11b425b23350a4665a2a63e3349792ab312b33889111b359c6d2d19b339b88313f6924b3f23b2d4cd4e29353142b30cd88c6c33623331172d5ba6c8c91d4b6a646ccd99881a9c88a12a1152b9698b9294a1b545bb3484b15160d396c6499c446ac257623a4ead48eccc475a24fcb50941a1c88898d44334b18ea6b5d8195d595554d6124766623b2f23699b368a23280ac445966cd0d588d665b4f2468e91da8aae5553d2de69d748ed445bd5e122549aa32cda282ce32b124659b353d96919116cd28a96d646688b59d9e7f3b)
(br 159
(k 8 14 0x166cd15a66a972d534516829ec6c81aee4b5a226c4da9d495483999d664f50156d498d899a7c6aa369791b99aa433ac61cd4eb3929451266047359e2cb6a936391c149e94d336ee495054b53e28b1f46cb0cceca24b5d0cacd0a98fa473d2672d6a8b326c19d6669e5c56f321cd2269d9c334ca514b5ddc59e2e7a27d36a797c4481966124b524533338d54bd2e4bd1f53849c0c9f266d113e819a3b3439450e62227333acf1640c23eb559967999cc559a699a5c81a6652466dad7b19b3339a9c499a699a1eee514d32cc4153e599a3334d88d25a6a91ab324a96ac492a6a1aab36689729d63671aa334b5599a74b28a96d66771913d5254e5dd2629d564ed6354d3e2ac21d8aad2c496aeda224d7b24453d5d455489b405634ec66b16244e6496c69d99c6cd8b39ac69da9d6709)
(br 154
(br 142
(k 7 15 0x53c3b4958d2669cdcc569724258a5aac48790e58d9c9ba334b2af3d1499c97da8a8a95119599194ab348c925a8a8a424a8a8ab92ceaec653d4e9192cf452aa64d44aba770956884a452d5158a1636154579465495a8a9232a4a548ca92b366ddc4e9412ce97a7481ab4c59c8ad46cc5668cd59c9bdd68b85161569732ee924bc5cd86aa3345a95a9f19aa2a549dac297ace3246e7b692d22b59a276a331)
(k 8 14 0x98d2c954f48d98a46dab651035b93d275665752d4f56a4f59a40cb362cbc968aecbd3d5a8952732f4f58a9f2725153115a58cb42d56329878bea545aa9b2f2c63f012c22af535145a6a72d8f8a4acc4f6ee9f27ab0ac4b095b5698b411a262a93538dc14809522c741545498da7229b1199c949693346e969e9331b29508dab52a4e566cd2664d8c5516774b4f5aa2553d2768dd2eca2729f1673316a1672d6aae49cd8456cb759c6e5e4b50325b331336c89f29e5b7713a5a99a3565b3b4c496a674f58899b655d13382d1436942236ad4a93359b3683192326895b21c6cc954916262cf6362cd251371b24b535165e5252d122d1142948cd92ace6e3544656694ac67709))
(br 89
(br 169
(k 7 10 0x9b1419e96f1b1aa539412c3695dc9691e36365392c6bbc6d339299f58ca8a92a2db4a2a44a791c1497a7a8d92f9295b948a49cca2d8ca4aaaa2d3e470925e9994996a022d31f126a7c8e1232c49ac64be9e5bd26371d)
(br 164
(k 7 12 0x11b4ccbb85dc589d3989fa7cbcb2cf49c91f8da66952c647525506124f5199c963968b558e36cd1258292d6691923b099d8b12448ee3484a5b69232d99187362cb4a6c81d3e5e4952d25b199991cb196384a5a999632d53323cdc82909b09094b5124e52d8c9634252d9ea9c66aa299899b35518d90549672314a584866aa65ab7)
(k 8 13 0x4c5331296c8cda291d4891fbb9cc8f9835ee5e4bd73918b0c76674f29e0971d8f93d91d8c9e89d3152a1231d66cec9995b9e897dac98ab72313d8d9194f647b33988ec8ec609a2313a5f27c96a3ca0a0e9e27a66c65232330913a558953993e2c49547c76764708c9fd772f825c7ec64745f24c4aa2d6f25aab9dadc23a6525b1911f3d2f84a6d72f4cc66c8ce618b23b18cd19a44c7494a3b3d9da9c96a7a62d4f9792f414b5314f24bd4f32cd4acf11206b3cb4354f24767b3b239114ec82a5a379b8499fc52a2c62a456ed1)))
(br 104
(k 8 14 0x11142499d544a6124e6334d2033d0a54a68a4467ac52365751b5aaa2293234de124f52325f1ba294554667051265593d4bd31536722de125550525fa35ec45e168a2a49d297a3126a0decc1977a5e3ea2266c1d1499d449992f5fcb7a2ddc4e92260e8b8528a84d36ce5854326697d3d6555c4ea7254b2c97c4455d62a5ceeba46d0f16a62ce497d44aa98b09a4899d7545544a2a7b772738525e9ec8d31a9c74589335265e5260a2d4aa96ab120288a1c8c9e45ac1499a222ed622b4b59793ba5949829948da06446669193f3223b1b25e4771a7f2325d51182da443ab30f2b2809758ea32b523a4be32316233313343a0b45b68b912e8b24ccb27622eee26e5f7121eb7ac699d9c88a3a47d7482a3b4923e5263b53c188b20349276c7d745263a84d4eae5a51f0a95698b0129662c76832d)
(br 164
(k 7 10 0x119554559966291f53c14449962e53baa91e94c743151248ee68c8cba7cb42d4c5238a73152ab2cf4509366052f928cb29e464f52d8f899c162220a5acb53d8089b8491b12a8725c47a9c2ee0acb2e63aa9)
(br 157
(k 6 8 0x474c525c6692ab72c2a2a9c6689514f4353e3ad30c52952e254b95b8a2a7ac553a2c8e856c752a474a758a7aab)
(br 167
(k 7 11 0x4c4255265588123d06ad282968958eb2caca3ab9196c513e255060dc8e962b95591c30456b2e0a2d5199689525e58ae456b2e3a1ac950f283172a2a2d8a9720a4051d23e8ea0d5a4759608b4ec745acb57287)
(k 8 15 0xb91264aadc4a8814989eb1516a70c65c86f4a8954784aae4cb12a45b152e4148c9754ce3b5723b3d5386d0de952e48f12a4f98a65972671064a8595c90565a5c919234ce0a3368a2555d9ea9f667312e5388fab4a72e5063549491e53c752629c32ae51610b1d6591b23e531ac98a3c9ea8440a9c8e972d313a849422d54e34d728316e5ca2c4593982a5acbcf92f232d515a2d74553997051065c9972dd9a1c55850a0d6e25a8b539291ac9f25297076cb0cd96a4c8c8cb8eaac6e32c5ce5e4b5452563e46666a725e8e84ecc60a973989326616f6741ab44196713a838eae48f95d8e91996a9c8ea5acb43ddc2c33925a21e3b298f92da192d416b62eb0519a5a9534ac766265d1d0b58ed0c8eaa723212254a98ec7e7b63))))))))))
(br 155
(br 79
(br 157
(k 6 8 0x1354ac28563251299a8d14d63b0f113475a2405599aa572d13196a4a4756a425255288ea7b1350c2c612b32fe8e85587a4d8b21)
(br 75
(k 7 10 0x4a51d12a89c448496241553492261ec9334d6b88cfc528631ac2e2a4d92c86b1e6122b49542c348291a4354a59d8a4a511a88933a8c587849abe4b210b9898b9319134852655894c2496c3462c86d64851d24296c4ea62bc3dc4cd39790946d1d25b214970735)
(br 83
(k 6 9 0x48486895889118e90590ddc2753d88a3b6311124cca24cee4b55a4452d9e9cc429056c8c5476925d6222147996a6c4e56613b0f18333869114c52d9f8b54b66a10b0d2a72d4d64313)
(br 59
(k 7 12 0x24aa513a6a8655a8c9304b319c4cc194948a824d493328b53d92d5b44e9949ed04579ec822b448acca930439a66af19c1425b09293050db21529094a6b2495011b30547456c866ab1196899266b25a6a9056590d598492d50f688b541542791266985a428792bd3658856b266a95)
(br 43
(k 7 13 0x598cc829214ce9e230464b0662985325921a9c4c4460a32c3caccd303ccd5960e51159d8c6e2a2b319623a79352943fa22b334e26630f22d8a669905258b389a3c5d9ac82a6a4869e13a2316c9613a4f1727f16e268318a20c559a72d568af10a83689112be7a73)
(br 27
(k 8 14 0x33086abc569425ac4c137054696b2116a99a54a6932a69985094d2669819acc416a653b19ab0fc25ccc1f94c50b4c3ca4d3609e3b26c4b19653076298b52aa4e267f1113490a26a9b6c834acc851188d4445594cb31f8a8cd56b54c8ea0a2747959a86a9ddcb1aa74f092488ea2b61f136584ea5486c8459d3c5a967131823ca6d26630b528566699214166618c4aaccbbaa6531f8b3578ab2a4888e44ab24464ccc5658a11a2b5499ec3d8c6498b11e465c169e2055e484792c44996620667054d8b928460a148d182ad182c511eb58996c3c91349885a489b12a5860a2d67b775ad2f88905494498ccacc4c56dac9aa0b531372f96892a6db273)
(k 7 11 0xb134c8287e43d1111d8c42452c15b2414c53650a1068110a82a94a8cd65a46cd5ccc62dac69cbe229b0464b4d95f4599a793248d907f7d047931993544488b64ea4cd2f60ea34f11d4150a41486a0ad158482cf5962b32f25ea520335969212d490dacb796b2f88c4c84a222aca5829053c83a8f2832d884a0cd6af)))))))
(br 74
(br 142
(k 7 12 0x17b5145cd24d128b35123a4acca4cac4da76a4955888b35797b26a57acd132eb5334eca32d570f31146e7b21246a9a56688a7d5c86a36af15ecb90953484d1988a2c34d188ccca494d16f2fbd949484d13b933b3aa70f18354e4260c57d4d6630691ded6754da339)
(k 8 13 0x9cd348fd153d2ba24d5a9fcd497a4650d8a5067a5fd1b15b0f9ac842cd3f4852b9e965a6890cf58a3353f236c59a859a754518b3d4d5ab110b54ae1e8d8b34d4bbc3e422672b19a9ecfe23252d29fa8a4193d53c3d8d29b6487baa94d2ce5610653cb3b910f899435264292ddc4852549a9257a6c5690fac91b4852b5ba1682224ad2ca6ca6c899671b2a6a1ab7219788915ead4ac1cd5a95e8c41893569bc2bd5a859184995ead19aa292b2e5b2366a30f24655d5b3f9ac345984dded921b349488c1568c9292a92a686acc48b466615301166910e613aa94db2454a8aad9f88d13636b249121a1b59224d522bd12ad9084ed2448cfc4e9239f94f26e92a92faaec867305))
(br 89
(br 83
(k 7 11 0x424834749f90580a3a4951d32d8427563418cd80839c15224cd218ea2490909aa92d236028e901426724950d47452923854496325b012a739476c220c910af96c0482ce4a9c772e7713faa9499ca021563a24488ce51d25301db89ca3b1314a7320a86abd064250db1cf427612436c60f309578cd486772b)
(br 91
(k 6 9 0x2941ed122248ea76ad49aa43b909508ad499fc4490d5298a669e43c99a46e4a2b51b8e9215260a912124b5119583fa663d26aad8e8aba5b0d3a850c15229d)
(br 59
(k 8 15 0x15512f56cb456c943cb149ab344d64a4ad8a4ad9a4f5234d6364d6272119a4bcb4ac63e4e52d89897b3637012424f5aa4864a628a127e92a449fce440cad9b111254c5520e6b21b33f5149ea6aa4c6c3dccd214892511cacabc9fd9531266909675067f9b5d9455044966613e8aa0aeca2a4a88a44928d996a0ec65052d16aa2cfe0248d250424ccdf491b291cfd219c9251233f2933912256c84a4d1490a4b33aac144ea124bd3522682d8d5a28444eee355379b14582d8d760f297c6c44d9b3f25e9acb6022a50113a3f9d44ea0c89a5e8299aadaa83665f092525665e9b0f33595c344e88f2348da74de46d318891b2233347e4646c999a866a426f13a9a95489495271d)
(br 35
(k 7 12 0x13524b0524b090ea4ec349490d487062953324335a991d1129b97cb4909024ce464752f969094050d6cd246ca428296516d023144e9ec5ad949cb56d62746694bab16ebe9189ce1c9a937933034b97c44468962f8794149196b90a34813789d4250616a506436b1332321b5339abc568c54753a4351acb2562568ec8437ab2409554d6bb690b192b6427d16133b)
(br 27
(k 8 16 0x8ea4cab06f568af9e891485361be576b0de64d3349d7d2327a90cec3d9421fd054e86f1651a15a469cc8da0a7b4890d44496a3e90c14486d6364c6244f62455777156259013dd7caca6b5323a90ced3622444c844698a4eabca08f6436be486eea9a6d3b4993c477362439bbdab636545b18d94e49591b82cfc86a0b21af88f24e464b48ea43092f647d230525b01a98a9b3456922b123b2d15b219d8cc4759a5260a4d562244bb26a86a0aad9090526aad20b012232b2c71d9691d4167209d5d9595691f48a730525648c4667831264d95a152ad20abb20a9107b2789d2a4de284be3d0e65489ee2244379122d4412fa4c8f3486f0c59c96450c045aaec4b6d64b706a9a76ad26a90a44ff13222809218e91d9a856a8b7f242bb28b63bb9494453f252b2cd6d6424578d9b1c1482c76a64952d51462c86774b)
(k 8 14 0x2449d2464850dc1a96284474f11a4897c5093a48c4c46922968ad236433b2225dcd5d3cbe1e4bb16c960f23352d014467627496ab49189a3c275121d4ad4051a44d1e08c9093b3b3f89d559bc2259a274918293320a91d8c963653d1a29eddcbe4b44459b0919b0d24690c169e3647f142791b299a7482a46268312217491ac89d564de27491277318889fa744ea466a256a127491409ec5687d4e88fab5224d48911a48ab65e294d31b29d27644a462673))))))
(br 104
(br 149
(k 5 6 0x1a48ea433348c80a1b5313d849094b642284f283)
(br 159
(k 6 9 0x9ac4c98d8c26e0b3350cb1a876b20ab1a86416665c54189d7c5d99620bbb55c8c82a1a486a248c2ee0b211994189a9753)
(k 8 14 0x7312e7b16bb1a0c4850a4bc979689d88a6cc196e4ba4c3aaa23992141993498b126c93898af25c90a4e462c505998a2c1497cb50928b1d157849458da1f3520a89d748da664ce26979339e84eaed634920a87905aa849ab63b21d19dc16d363986f355262b890a4d6e1bcbba269311e57106215361e526b70f24790697318278de931fc8f1cc9995c2a31349a46a1adc89a5c7644c731425792e83236414de44f4e9b12e8eb2c8ea6a8291b4e67a42642933bdec44572589835d9055586f1cd5e44c44a4c4d9224998c4989d6e1fc730a6588b54198d2e4b49692dbba776325a90c4cbdb2689a4c8ea7256e434323a4851dbb913afcccef6723e47daa4b58a4a45890f56cb6024255d1272d21f398e90f2525a50f97cb61a21f2d25ac52ae476cb0d9093d2b32d23f33192aa95156c860b53)))
(br 84
(br 149
(k 6 9 0x11d5aca083b92ebe29caf978ad1029b23e76d314243d214d896a3a9b53cc64250169d4c9e90d8ea833321b23)
(br 159
(k 7 12 0x16b5646495f5324b5f23e324ee4ba843496b5d857d4d26ad0f632536a71264887b244ee4b8b8ccd4e2eca2a7ad3b58a2a4acd24b3dafc4486a13292025dcf66a9621938756c5daaea735226b1a6644d4e22735af921b5935496a74111a92882abd7632460c4c56d3caf4995723)
(k 8 16 0x11d19a53913251598292f96a3a44ca8c16aa416622eb1d9e89b24d414ee4aad24ab92122269356942215095386f4953623c49a9c6aa3a97a6cc6112931aa9b126b72664da9c476665d8336586f2428eddd092829b498abc7511699dcb29a64cd095084bab5965dd4e3b1264753644d9655d4e63bd832a1ea72e4a10c650a24979925da3a9b2265963a227214ce82ad2528ecf6ce26d3d15e4dab4abc246c86ce4e532d1362b652a0a3b0f11d4d97756a9e9eccea70d1768e8a53e8c98086aaecaf3261a4750d6591d20a87a2496c0464c354e145ba9b2a0c1482c34d520ab55085bc75734911e5692f4d827b758eab4a72849e89b898ad6991d4992191edcee4351d21b0f23a91c2466a3b21bd91d4948091d56cb48ec86ce24b5720286cb44755b2114224c9b56c3ea735)))
(br 134
(br 64
(k 7 11 0x28480b145098a294a1192c5c29dc529092754262a24808d3aca4a30450aec4eb260a1e46cc05552ee22314d59a89d216529b1059092d9a89d0cb21948d3224a9c9496d665ead18a0eef64156b48e7e4b4d325f21a9d3c48e4220cd3978d32cb3548d9b2b)
(k 8 15 0x24ca511237a6c285263558a658ec5685c9bc5f4d98c579414155b3f19a69cac6c89d5c8bb508932ae8f1fcaf56997530f62244ea84cb2b5562b5534795c43c3aaec2fa94ad4d9532b51e1729b5592d4fc4dcac4dd4d5e4710f4d89b1423b13663bd857ab499c76ce2849b95890a5aad24296d76a6b70658eece282ad9f89b202b9318a0ab51d4045bc3ea6971924e9294ad0f23682aed4a294d51269d5b89d5785da944854aaf6589d0b74eabc4b9961e53649a958a19a699824ea6a9313649b645d93244c7349b2c49909475354bd054dac6a7d5c26e5e664d394cb42ea4620c4697642668d682abd5a3349d192a51134b88929499398cd428754eab4528f22650a1ed3ac510a4eadc9f9a61cd439089b998a596abd4e25c42adc24d9a4286f24d3aad0f2698834dabc6c8d91e65a3261244d094eaed4277))
(k 6 10 0xb91535960a15e6a4a509227554c65aad11ab2839ab446a6ea620b5350e5e26e222e66a9dc944b883ad8833887926d4ac5)))))))
(br 171
(br 67
(br 134
(k 8 12 0x54d21106a9cb48e95b0318ba99a658e1681cfc9095a2a31d81d0c5697b54c56cfe160de42c850940eb64855512a98ab4bba8c8c5789d2bc57aa63a2bc8329eb7aa84eadc53902a96486d32c5de82a992d6a83ba763a9327e3ba6d5a13ad12ceb92cea78eead25e4b74ea9a6d773313a4bd4f5b95e2a4b7266ad23b5d267314d8a727484abd06136b92a6b72bd162dcb926aaf3d842c84aca7b2d5dcaca99a658e5626e870f)
(br 129
(k 7 10 0xa2c64bbc4521222a2942464a9a0d5acd08fa86b723eada291f48ec248523a9c146899629cadbe8b5276a614eb519239ab68a27480ab51e25d2f574ae92eb513aad5cc744594220d2e2845b96aad499194751ed5)
(k 8 15 0x12323f3f172828b988ccca29538faa30f26a4645dc456aa88bea8a1cd436ac65010734ec46724149aa8b194467e35488cd48fc761e1458e96a82aec82a3a2e5458cab488a5e85a4650e1e83968732968324ca4d4ca2c8e12d111d6a92d5c91f478bb212d51768f204b9a49014e4356233311f8ec3d099a93348d251538fc0499a4711127099faa440926698a0d6c569a3519190542e8608196ad442e5aad2bac55c856c2d0923e8494385e5c96a8698b453da9c84a2a4a49509a98631aa8ea6c4e9422755e8316e7b6891d0fe42a6c6990b57a0c5b94e7b4a8b923c48572bb19a6a8d58ea6c4ea667b5490f4750b17285b4c07e174309d2be12296175318aa8c8d172b)))
(br 75
(br 144
(k 7 11 0x2e5192a503266a7c34a0a762a66a53e477f15249519b8a443368a868ab48c99a5f0d56866d1462ae499c350624aab20b4548d54bb98b4d5434d9539dc3c23d5a54d196289b2b60a2ae6a2ad3b2775392ce4a48bcd55491ce8a2d51e15e9555844953334bd2309b54a93438682152b0d12ac52d5731d)
(k 8 11 0x88ce447c050f24685891406233f20a4bd239c91d4466650d538785cc4497c0492c2449c3d533525a4b51d209054044ea1f1d4a909464378ee91c7562172d513a5cc74f2d11354892f8492f80a1e5946296b351ab412733b8c93118b2f88841d8ca2d3d3b9185bcbc48d9653c1462972b10c55c9e45593950d23b195148e9e2de764ec6f4d523444e6958ec0c48d9a4cd238292548e5e42d232a3254a92d2542966625647634193f4be024d52d48c41a032faa92f0c616e954e857a22954bd522547766ccd098e95350e1f0d))
(br 91
(br 157
(k 7 13 0x2aaa89722b5571d23b4d19b4509d5163b3d1196a93d9693d255458eb444f4b38ea4b53232559334748099b9923284df5aa255722c6c252e8aa9cd492b2223391589bbac9035148eace5e14d03b389d4252d9ecac2b556314ad20481aae8a4457321)
(br 145
(k 6 8 0x48a3ab316690a4cb7966436a683116254ad498774ad06af21a498d145a564848eccd674f23a84a0b63)
(k 8 14 0x868519097b6989d2ac83111434bf77116475078b8189ca3a246ee477165f272aad3c45a5a9b5993d2430d62c87a429b24aafa9cbc819034e9725cd63cf90327a4152d9ad8c84def7626ab31415eeeec5c0e5e40d411565cc842072f4092182d2440ec26a9194168b35c193541481aacb9b59034f496c0464c2521a9c7c81ac652d63af90d1258497c76ea6495669b2bd4f9796327aa5c2545484a5cb63a5cc96d4c9ed8ca9abcb1d3e6b2b2c623b5316f90ddd638198f95d0c62c2fdde3a354d18284a8f2d524a12ad5c78a12ce5eafaac5992b4aa744d52ab988857a5aab25ad50ee95a061273559a744eae6324bc66c346a77f5cd438e9777727a97a56aa9764bc978b0854ac776091d2eea2968c92b52b0ef1d12b314ea6c26d834bece4b5433ba5647541a9abcb296d5de3aa6a6a59cb397d3e1b33)))
(br 83
(br 89
(k 7 12 0x444a9cbd332a72b25e9998c97a66d311f4be021a72faa953223338eddc4e51d97a564453325e2c4d5458ca12276222763a4cc8ea6b2b86abcaaa1a466728e88eded538f92f245399f88cce486c76664e6467326a47e7e27b114765625495c366621acd56647632724cd2b8c9192d49ac75a73b)
(br 134
(k 8 12 0x13a9191e7358c4c95d4e899a4c44a143aa755a3347b14b3d414499e58220ca1ccc41cad23579dca990f8190f40e8642e7e2955558e4617ca9a6c41a46af95a2c48d354e90a20d33279234ce0a2b48291a4f90905136a527487a34f2811323e92322cea4ccf61ec99a6e5e26b334be7a10aad2364248d33828932149d234f2a927a91a5648d2b246d99f93d4647518254536306323067b1d1518e89d8cab43da7b2b999b71d44992f4dab4bfa5e91c744bd372b9098b58e1e95)
(k 8 15 0x13943c4ecf447e0a5152d1a73d88cfc4e4be465233991931705a6891c1491b168a4467a4f53312a2e4370ee7397a6622e76c918a5ac44a1a8a5589547a4d238ec0c568cd8ca2222e3a23a5f2a697a864466673cf866c76c62c6762b51d2229d23e4f63b533546296a16b198ed152a414a9a3cd5203452e55335109a988cac5a618a9b2bd0646686446462048f1628b1aa9b1aa7b5491d26b431168eb4d23137334a91d58c6289d3dcee072b27a4953d4a93d26d163153527224d5a95c9502304c515e951230320a5aaa44650f4a8b5316067312a5358a2632d4955a81a292316a1cd5b4515a95d4d1e08fa88f24167e9520a8ca2c5aa5a815587940c62a4a812a57321)))
(br 59
(br 71
(k 7 10 0x12b48c91a57492471d12669a17770a63dd8c3d9964f56619a3cacccbb192bc592c92a3a44471163014963e2b46385a6c47686376b32563e2ce4673262608cd295664951d5884d40459c94485a695568934747b23290acd6b3b)
(br 73
(k 7 12 0x4649aa434343c5064288a6a2b63a409314b486c753a21b251971da9ccc8e91d4f5aa2929d20401b544de2f0620ad5b59774746a93a9b095569cea71f2424a8b5399054c521a7c8c23b03668d59e9191525ac7525137114a91d43c8154e433b)
(br 77
(k 8 13 0x1053346095e950bab30795290f808c52b441abd2a4ce923664a4152f25464a1f4925a87c045694a3252b2532859b3437932ad0f22ea34930d31688aa62c458d947b8491123f0126b49257259c84d18c8fd2462a0c86c965ad5222868c52670d2f8b121f0d41692354e243479419194442be233343d2a9d15a60885c8686202cd1aa79485660924121634cccc61827925448b4457c85064850569a045893347da24b4ad50c4065b3f1324694b338691d42496a131f4cc8cced664155912a62c2c4fe874514a64c364273)
(k 8 13 0x274a51cd3b041b453a204d11974334c699a273a2839c8439c74659a309a9890a349fa5485a568b286346428495596a0c57e667b266d386abc1755e22ca921b216588d0f29d245a227441a0a9e8f30d50aec234be2755e9d8b5398af1ecba4353509d3d93b476625d9e9094944593a48c4480a4b4110248cd44ec7488a3a3fced9a2848c86f2363a9d2328e9cd6223a9d232d522213ad58ca04275764fe0225aa541a3b0d3c88d2ee4cc3484d4e42b3))))
(br 71
(k 7 13 0x42d7b25681e2c8fa3a1ef062ac67630b323b03c1a7e8591d95a862061b8cc90a5b83121a8eee474f2564f58b22291d8d662b58b19b634092c2860644519599216989ec649ec4481c777610c5b23a7f2023f9625c9828b16629aac66b4ccb1988ec0d53c18d32428ec0e973b)
(br 93
(k 5 8 0x1169097c559177f2a6998b3398978b256918a5458ad39abc82a7b6316650d0d4592d485074f)
(k 8 14 0x2a78b26a90a3b4f1cd3b2a645a8620c5f206d112acb398659cc6e2548b12a68a0c81b2ec64fc1072f81a6632559a997c8f9cc9592f1640c6884317d2a8325e959ec918832f8968ba788b14ccb1962f16a4a97c22e06a1d3e76ab0a612b53398533d90d2426590d29c8c86d0c4a9cd16af2428ea222f6832aa569ce5e0e7739f89689588c76662431121b3310397aa72b24299a7e732069091195a669f92f1612d8304aafc8c2561a8b0ad476467326648a567b5791140c8ecac446fe8eccc84c7c81a669509d84ac491a1225623592568fcf6c64e57f256256222549d2452b2f9fc446fe2449d2fb4e7623b8f2672f23e8ee0c56f079712a631aa4895e3549660ef6242ad92f2e8b33626b1d999359591d1d4ad919234d51d123119d9fcbd8fe2d463163919fc465ed2125a0e9eb3))))))))
(br 91
(br 167
(br 144
(k 7 12 0x47482a54a50938d895a289725b2b8687b40b141952a2feadabd2d868930caa94365220c934092d47d56ad095526369496d4ad135261a21b5340831a552b55a6c48891669554e54a2a489c7d3b569494ed1f2ab114aacc91a22a488b2049923a956292d52855cb55ab9)
(br 89
(k 7 11 0x8fdb4244f27120cb1c4c48d24569535263a95c6c35622355358c897d260a2a7498ece44753a4e55547486a3b8d3f90d2db53524cbcaed32d29295a124ae7296d148e91d416ba2c749669294767260e8a415112932f44f6e46420e271dbb9394bcb1c4489c749cc16cf33)
(k 8 14 0x11b2d2a8a7284e3c99a7284dec6aa2c4990624d133d888c748da5277c79234597323b6dbdd7497a765a51f4bc89cee5a475132a30599d9c316124e5554ee3b532a28e93da29119c93d849014765a4b44ac7444e0aa12e55349252476662451d9c8915161228b1f20a18e2218d4554e3b334a89ca12ad20a88a84b954cd454ed24bef6584fe26b1348e123144dad2bb23654d67b488346cfead0d13fd565a2032d48c5da3b1ba293517689ddcb4a937b252bb91dbd8932ec7b34f6e770c14a592525765b63a586ab67252a4d4e670d2a6254c5668a94bd62444d314288c248cce466a9652eb32dcb9334b488a6c5ab06b12df592234bd39532233923a88cb44accecf2b)))
(br 143
(br 179
(k 7 11 0x12920468d14a9a565a421e3a2860b45979635167b032d23551d1ab2948963a29194756b3923a56c829b6d260d5356d4ba290123aa923ad15acb46aa8a2d2c78a2d86eea9c0d058e939344accae224ad0325ad113ab38cccc525192068a5592d4d6522b57321)
(k 8 13 0x18b1339acec8ea76cf9494753bc7d8c416062c52f9a94d4b496c66921dcb390d6c8d89acb49992dbaa4b1d27a515670926a97a4b21cf8b142481c4c84a5321bf92d2071d2d3091369dc871f532b2b589b6cc45936632927b2429329282a838328282dae960c9ab65321404b4913baa4b1d21280a437f135969354f6424b5038ee3ea6564a0a8a53cd52354c59dac81ad6a9dfc96a0690aa62736d20a88c4f3e20c8b43b178fade9c9aa4228aa8c0ca6ab2416a33526aa8a9363998a2c0c66903446a25668b3526696d245d9725568a94c86b651533486764d52d4ec9da7b0913a34495ba8952cd9a2eb2d899459ec74928ab3453d9a95594a7721a9ddc889034ae460f69aa432f2c72bb59631734160d6b23b2f23a97b072b23694c86964b49ea8b092d22ce125a54596c74496829a96d94c86a797))
(br 151
(br 179
(k 8 13 0xbdc749ec4442901556225ccad41443a5e3b450c186955889495463b5d29aa48d5a890d28329b492529495ca68b0921a4048e9b6d264c874ecfe31486ab486aed552c2a4c768a2b4a93456b2d2262578d4d6228c93d54e3b390b92ae066990d516864750da990d54d2943941287454a6ee50d534d8a1c0e77212c28c98b53a7a23b55465124364aac91d446e64748ca224353bd5955c5e343270647511c5af6892228edcd59b492123290b24a1aa71d2428c95659d5450aef262ac86ab486925b89034a71ac927aa190da2c745261a90aeeee435192ceb733)
(br 187
(k 7 12 0x1735243189d1225f12aa73d8a755889a1cb58bc4c9225f29d070312a50a762862629ca19997622648687031aa94e8d064cd36770af15f434185f5596b23a90d0d5b4f7024cca1957033448da128ecd521b29314f6224851d0ab81ebcc1ad677252a7a4dec1789520cee2073b53a2c50a025ce3aaa86d2462625a774d91d3454948676b3)
(br 203
(k 7 13 0x2beb5a970310356cf65ad064357b5d89caca96dad5b5990d25a832ccbba9c4ca184a97253a2c7b1026aa0e0652d5b888d350841c0c8b1068ed4e5a871430b88ba9894c0c94cac5ca135322d0654c7112a833babc25b6fa1a262bca121a90cb6a622d669b)
(br 195
(k 7 11 0xf62450703226b304a9eca1a968381943bd89b2e71368d8b50ea6404414b2aea53390b7555997c2a6838985b4d9539d8406d7030c6476069dd4c4f67280accbfaf1535096f44c4ad4cf6344af458872649515ead1aaa14186bc7ba9c3444ea7352df214d89caab8b2d6a9c4ca4a6cc5ced6677242558435075389889d27161163d89141d4d8b439534852d4d845c0c90ace76a7)
(k 8 15 0x48c9b22659d7c81cec20e076b56c62e0640d01a9ab654e761678b1673b1ac2be06599ec4af162e55e833569bb797c57a3640cb3899134d899d15539d923129c5dacc1821b8db6e4d7b5af764074642717533168dd6f3e284a9eec508f620c86a92b325e2c5090620e46436a6af2673b21a5ed5334333c690d92a6ede772069d93b5845767a59682594b3a2f049d92b2f98b3ba26d64058b44c2f9214dd94b0a7b032d72d2073ba98b354c8de2ca9ceeb7af)))))
(br 135
(k 8 14 0x4cc6aa4b4b12ba994311bc3936b1d4c8ca434bb28c3a435352ea24644dedc8c949464ef7799cd458e5657d592c6663450d21a89d64b1486a65fd212c79728b77a5ca45159a40c934a9624cd9757cd7949bfdde9661c9cb0f5fa19491214e54989949a1e1c8da67b729377a9c74cb9a219a8313a932ad5a44d4e2870d49509484bbc0ca1a9693b2850d52acc3525508ad9dc3bafe8758c86a6c80a666dd534ceb7779696354c99edd77a4d049588cb352a12703898952068b588b924cadd4e4244ca48d31ec2b92653819294591da9dfc568ad9a9a226e4277bb8689dc29cf65bd270318a8b25290d4f0f3b)
(br 157
(k 6 10 0x465092337523284ac499a133d25299c4ca9a7a4268b2123a446421dd538498b56e738715152d5d8ea3251612466665751d212ad90ddc485162431d19b452573d8191d4653da59194766767)
(k 8 13 0x4f53524b0948484849ca64353103cb9315993934c3d9771305e459212e3133ba4c80aceb62cb3132eae9132e797a8ab73527298a6b4123a90ca6a71b29634d3d848a5a7aaf29a3354b8ed8c11cf641a1e0627b1146672434d354c81aa68726e432b23aae8915a4a9ad63623b292b71ba28a295531652b78ad9ec0c8dd26424d52b20a8ec0e734327a588778e8835fea64f4b12365cc7481d4d0e4f4a4c1443c26c6486272314e436a68d93db18772cc5fea30389853adf112845ccee934d83dc0c41b761ec8143ac64352b4d886d0626771669592b88a9c49a077fd383350cb19a27b1768ea4d5311d58d66476a77f09e59aa6a7bb849c0c6a88386a8a950f6811263db444e936b310d258a12bcf644cd521b4149e9c44536ab12986d4ecf33))))))
(br 75
(br 135
(k 8 13 0xa9a97031368b0939d849d2cc652d1618c90a4c3194c4d626832429ba9dfc39a26ada764750d99913346a6772061628ed4d3b9a953475a215a629a3534ee431f2c6436661029ba9a9c1cd130e683b593544cc5ac703a5903ad86342c85dadb358c60e5f1321a9ba1e5c49a0621a9ac4ca489b39dcc8696b398b543c0e5e4b4a4a062d5a3112822566a68c7466935506ee173350c6a597c36664cc81c7c4ad8c68906459268726a4948b9789ac36669b23a434d140d0640d26434869cd3713a987321a9b2c626d6b54e1aa690d92d044d9530b28a8698f80a433518f379839a91349c768628a24e3b0323ad128b2113a94977a2901a9cd69767)
(br 143
(k 8 13 0x10106d14b014655a4056b2d27291a52c50cb2ac95568c12d5550daad418ad29d23052fe9c8de2e4a8e1e461b5271d091828a732e3a24449ab448c251119b019f89b16b011271da4aa40a196ad4ad809632b60a60ca8d4ca7e1c56a5f778e848c145c95b0113a21d731d54951514a29ab1927248c442e55b01272a2c752b3523abd905b48cb2e68a474935a84aad52247445ebc9792f1ce6481916a2e0c5a9ec5aa470e2d52d26a52ab456d5482a329126b1dbb88e9b447596629734511d3d926b52328eccc82a3a91b3b44498c55f4753692d688cb4a48f2e5521566f0de52c948c953354a8951126891e40893a29d44a9722b68a94a0eaa494cd24a66d5522236cd206c54967321)
(br 151
(br 179
(k 7 11 0x12521a8cd54a2a130124339202554c6cb61a2030d94854c364a2e57121a81d553990a94436e244e024b481c86aa9cd645761a3272d909454b6e244e724b4a2c86ab6b0599992221b038098d9c90324441ad521aa8a8a8ab95250d2665ab45218ec4499a3a4e5012671db0856cb464eab33869014851da293923b934cea735)
(br 83
(k 6 8 0x129247052032d08b91c7488a3a4acd43192a19b538084cd16aa8ec34ac90d88a4612e6aa90952a55a1d4833169b10777aa9358e87726e7321)
(br 187
(k 7 10 0x1132d703116899a640d065cd430f639a270317e5c20ca186a4250c319518eccd219a93546d21bd93354432e231d0f70128a9dd56064851d28b5545d3c4189b488835c55a40c7320e0250c86c0eaa1ee3a77)
(k 8 14 0x3449f2728b08b39a269dc0c57aa292a7612d3b1ccca4897b1cd4344d361cc4b4596f19b53207434191320cf6772aa6891b4a496c34b2c854a584cb44cc4b06838893d2ab0d4b6b2636464e455a8b01243654f491d466b4f2124276619669c346594b21b5ab2436465953d2a69b2ae6a40c6ca944fd972356484a4335222868b1908c58487353d139aa7c88a4291b88b940c818a940f424a50dd9a9481c4489d648ca1256d53106b596cd60225ac518a65c144fa233f232d129e44d23adcd462c86722cb4f52ca7c8c1570630765a9a8628765a5cd63a20c86a3acb34c9b21a476428b136cd2d69a9059198388d449f95390c96ab97))))
(br 167
(br 179
(k 6 11 0x1214e50b09d2328eae50d26b5396953436422d72d47653131439aa221ab118ea52233710d1498b9889219ac76ee23b35095242d18ea7311c19118590da9ccc4b632344b594a4234489c4499cd63b3b)
(k 8 14 0x1731b2a8aa74323a9694394aa71b23a4b51d25a90cd529a9c4c1974390c2c3159654d061958327b6d8e8cb48c8c499a6484d13b9214593e4752da98d52acb29164991d55ecd4334e073b26a1ee22a98b51231d485535ae8659449d05632caa6a5343126d30938e90d43d4c2b606a9dae364b44fc34b2963352c2475738310268881434b647552475353a90d2731dbe92d415424759b53899291a6a1c861632c952a6b1a0c659069120696d54a8a5b1d91e5c5ca52434ba436b24353b499334a4a2c866a22333223312325ca273526b21b894b50ca594b4866a94ccc868b54866a48653134ec8da5291151a09134866a26e7644e52adbf93b22644e2216b139a9359dcb496ca6022770327a90889ad5a24850362996932764cd3b5c8cb2d55311226908b0c64b09a2b999cd63a50c968b990c4c96ceeab77))
(k 8 14 0x1254d492de489a3692a436524b5109f32d0e12665a7c9189ccc90a97291a6a192d48525dd94346cd6304b5899dc8989b34d5a345228f216819239090b3590b89913a589dc8498a169d9ad4b12654a4313bba9c499194b5298192d172489ec4ea4e26252d3057c666aa092d4f65258c8788c0f1e0af43931a5c6c92a5a4d68313a98cd1b2ad55454cd396a5298a7caaa6294aa49caa64e687218598b2236318a65a1c629271391e5c4aaee1570b48d5e4d9039d91146c3995f2324b3bdd87b32c91dfd0e26c69cee9654d3b24c9aa6cd32229ac045aa4355276a9903539a739105a9a46278717225b018182999624d5b7f20b710c682d8e664e6d62d70d13f29287212c6aacce1610188cb427e5a27e6b194a444d3f2512969c867767)))))
(br 83
(br 159
(br 179
(k 8 14 0x5856318b7320b0325a92a6a90c4c546224650d9a9199497fa0ccc8c92b868732ce4a6a86ac6495c36b222c9b21a0de6c10e667b2ad9244d0d4854a274aea8b7318d64ccc69d6d2b8896144499c35459acbc486861cda6445662cd35495218991195921465051262227b2ad938d125889998cdc48ca43554ae675f12f40e324bc6aa44d92034588881d161a446436b0e6436264450db1873a1842c34cb4b49ec46670b292aa95d3364a496562cc96c451342e023545acb4998d959c95451454f963358c8d55161215ab9516433b)
(br 195
(k 8 15 0x4453512f64c3486cf46090a435525b25e20a4aa6b0d15325648b32be021970d5686ac6511247059cb648891f33462cf6063148cb3466c956654897d8489d4d293566a9114982882a52b39ea9a227054266a16cd986dec3ba7224d5a27d399e91342e024b489883611aa4e9dc5993e54cf62227d35254808e64ee72b38cad48892347d5225f432926595b238692f9a83348c88a132f19b3b59d148995669925434b6a934d2a686cf48692566949a6e35922869eb24a2aa644d52ad23e55a46e248d53246adbf8bfa8669c2c85aa72faa9532ae7321)
(br 203
(k 8 15 0x1132ca52cbc42e266865eaccb486d3497a473d2068ca233510d608c1849094290d5496c6695340cb397888a4aa912b01196ad4e62658e5644c88a7b6321e46d911166923829aa4666a4aca992a442d9b2436622be3221b2f94a5621ad991dec858d5495238294d5cc978836113a7725b2b2ee549299acf6222849ac0c952465855eb38cad42569ac3492c2511979234b448e1ba154eb22570d49485c6448d925ce03116690d2c7112c7239e91948e0b451a6a9a864352d0e69cd4c96d0e1650cb3959119190d4d62721)
(br 187
(k 8 12 0x649271925a6ac448989399c943368a5252f15731223338288ca7c8cab65b03129968bfc7e0a28b054b46a9b33d88a1244d3392aa4a2912204ee24ab58ca7a226b54f8a2a670525f3d2e2b1c952228b054c4a2a33254b49d93d88cbeaab312d8985a99b032669e92d4ea7c9eace322c25597ba2c7d25828c923cb0df4b94a4d525f458892f84cd4978b616ef622656cbdb24bc97a172d4968a44454d85192273d182bfa7cd4a7b63286bfa7aad99c344ed2621556435a652531495352533d26689a878d649135e53150d3db89334643990d69ab6fe444a9c7ca9a8b0b4beab21)
(k 8 14 0x11f4bc88a3fbb2b6bf90334ed6434d3bd90321a81b4cbfa2c99a4f668721a4088d225160cb0d54945464a2cf49e952c9aa93334c3592a40a4d5a27b052a7354952240e022cd039cabc49a0218c4386911819212430d2432520aaf905bdcf77648c39d4c86a0b7b2235b9788292cafa5e2c26acd28b3d86899cac42eba2ae633d8896984d8c4861abeab2365639a8b5495020c19e8c156c3499c959642c732c69798da627c4eac29116a9ac04b09118c89d9ece56656d7b50486a6aa0d7cafa6a56e835313dbdc8d271311189911998cd28b05548a2a54a99a9119586cc4d4513a275523a8c94f9134b55a95cce1a9b)))))
(br 135
(br 203
(k 6 10 0x4b4e703484b9a27350ab26cafd051d868b944e4228a96c04b89ab659ad0cb19432432d4dcac4d929354a2a6e6b4b)
(k 8 13 0x5ac62ede40ed72f12d81903a48d54a5459acec5492d19aab516425bd1d8692f9ad0c9da9250d294761a434a1ab642585732c24dc4c80d0ca1cee6b5308ca232d12f649271d81943106d98ad43b162a6774dcbca494a21e525163aa0cce1a51462e072f1365155b531365050e4b6e34328b4b90886e2c27503418f645a1c29b1143d8c6c94196a6e564cd2b1164fe3ca1a564ce26b1e0c41dac9985aa0d0e3b0b5d968657e663565e730ad39936b1aac459a64acbe50ce65cca1d9925475094d90d52e264351db1d4e6b67081e2c536cf832cea6a6b7b1679adce5e5144a8ad4753e54cd49a92fa4a8aa6c366628b0311356a128ecd49a8ad26e5e526670d1414991f44c86a610f0323a8c95a4dcd44595b21a593316a3d8b540d063551687145438978b0834350f6321a4aa6e57a7))
(br 143
(k 8 15 0x4b482a465291447922591195ad242d4c5a28599487b4753a77105a28a2b15228b23a559194768a95155a298a4153396a048287b48c938e8849dc8925b6123a9b20b3da4aa491a0a52e3a27232d84a2ac2772128925a51673192733da492f5153d0b5b3cb49eccea6b320a4168a23288a3a950b98eacc8eaa6664cc8ce1c25633679c8b54753315b8cacc4da0aa996cd462c9ba5909a9ad65148ec0c6aa6b3923b2d26b33b3cac2555a4b49aa4aad40840ab464ddd1e15b2d5c97b2fb330ad39d4d565545e6ce40f0aad273194f4336cf2ba2840a6aad27a56b165321)
(br 151
(br 179
(k 7 12 0x365352a69aa44959674521a4451da8905476ba2bd292ab11111e1c768b0326a0956b3668a445355acb45866a5252bb7935bd9294760739306436862f30da998d5c4c5d552bc990d5548ecae0640c95d4ca2a73b362c8caa69b2073bb79352824d71ac929b2b2871d4e6f721222a9905818ad4664225252545c6ae28e8af366aac944464a42096aaa58693913f1d142d525a6cc354554e6b33)
(br 187
(k 7 10 0x1131b32d09b27d924089f52ccc4b61a5150d88945544c2cecaac463b0328a4943361ac99991184955253014765b492a24450d2971d9984fc651d968a1c768b3521a40d35207715683921c5261a94ea460d4b71648b8d0cc294b4495b0321ab3aa9495563b21)
(br 195
(k 7 10 0x105424424a8c8e724e65a475534924613da9a874596c34a6a7a21aa520b7b2d9054756a4f50d6c889c1491c75230323a24b53848d95165a23b539ccd492a9242eaa43531495853b864a54aaa9486b35122a6732a6af21a874ed5a4141ce1b532a68334d364363321)
(k 8 14 0xaf4f491decaaecc9b1a3a4c4c526664753d506f7bb1a72b2069c91111db08ab6aa8b3599dccb4941516664ad239c93390d7c4aeba4168a4f55d8191d9991d425019c90d5653596955316ad4ae435310959973107b3438b312c59a0d5e4cc834d91d487174b10959933868ad23284ce66a4251990d6c51656283695161a15f539a8a9cd4aca524d63a5ae22af28a50ccda89cc546a64a696878188ed4c8ec0c8c95bbda97359c94510eb511da9acc2d9b250e8b0d2d6a58d92d6b735969034352921a66a3239206a9dc486c248690643652872de436d62cd29ad90dbd90d426a67314ba2925a9e2c399a64352da9a6e4397))))
(k 8 13 0x1531528cced231a66ccac5d5b24450ba59815246ca9313a189127a4c6a6c92931d26a4467ba722688e5e4646454d5b2513ec5474a2953928ad9a93d50e3b7723a59943cf91d458b969b5649697679d91169c9ed9e57210739088cab7679d8b32329ec8646535352c64de9c88d9e57391454451d9a95550488a9b3d86886a26ad46488cf642446561dd4d0c19ea7cb354c82a7a13a9f8c866c663b352868c90d9ec86ee254b322694c45052271d54ca9a53212232b1264447d09339d0cee2bcd94452a4a5555150254d3d54c36cf33)))))
(br 67
(br 179
(br 73
(k 7 12 0x445211526290f5aca454a222ecb59a90d15ab594b54879aa4cc549ab1f828b523e33356535321a20ad121f0d12d66c0d5a2670d548a1c348fb457628b1f1214fe1b3357d0420c7f214cd81a425a50f53e1a47d7612a9d549031066892b33579752a481a26d120639a556b1d)
(br 77
(k 7 13 0x11143c97a52d3306832164b539369b287c4c4ea7e1929d0f2b9216812183ca7c88cacfe3444e9b30d5dcccb2a2650cd987a7e20e3e4a56320c97b4f4e03222878d914243a186d3650f4849090c5693a638986d4850f698ad4184a9a29d12a56a144faee661f27e435211a22b61a9d22297cfe664cda78b22699856c3494c851d879134ce9e1dd0f64c86cce5e47440c863f53)
(k 8 15 0x243134bc2755b3309aa2264d2e2609a3b32c770b5118ef1316a238ee630b53f94e661c4e67b12d5ab4c50830cd65a294b52e53a1b2b93c8d939a0c5c99243486ae5968b252a792d9f890a3a2e5163dc0c23b0365d0c8291d1ee0753272d3286c9943bd882dad4321b5381a0e5e23acb0f6732428312d8287334613538f90d1cc4761a4b26a978a1a835f24286cbc960cf0dc191d436a683142d31b12a559af8b53150dd99a67b9986cebe50e5e50d2fcd89980f064d6d6a9a0c5caa68b206a99530775f999ee56af0be35889a74ee265060d69f26b1d14a42c35720e71f11d4ecb482a3aa91a32115e4e90b0d5689d4d489c84bda6614b2f9fc3596bb)))
(br 187
(br 167
(k 7 10 0x82ccc88aa4444b954d2420e12354446bb1d9993f52c88cce5ad127e6a91928ad10b589aa65a5c4c90ad4fc64a9c14b095d465514fc7667351359f92d4be36076af15a9b2a69325e9eaee670d0a524c81628bb4d90d2ec8da3a931529b568d4a3a7526b9318b5122d732109d568b53d84eab50620acb1a2659ec5163e19d5399a8683578cb2bd161215690d57d0433b6e68c752703)
(br 151
(k 6 13 0x8cbb32c5dc4c66d170334c586068309d4f89d2c4299d5514959627460e1a94abd0620c41b4576207434589fccd8b46d36770775d8631dd365f2d71f)
(k 8 13 0x2feb8935a2a6248503a08d933b25485294c6a71b22681d2cb2a1a46e424a52181d0c39b3632d5934d3e2b53616b1d499761193db07354352137353bfccc26a9325b491774114186c6ea62329b0cd8695293998932935322c18d365fa5c3ca1aa650f3624d9b8989332e0626e1632ca0a42931522755a9b0c62a4f6699369f2164652149682566539b26296a5232e4b630696890d4855a65aecee2a448c94b4cb52119224d5a5c996495771b17690c2d1e2a725143b2aa3354a4968b5486ca5c525a8c4c2a65b0b16a579762428cd0526344d324ca6255214d99733bfcfc2ee260e6d1172a9b184ad05263360620a4166aa4aa45aa0a8e92d51612d115e65c0c4d88f24c369529b56a7a415a321a992140ca9af735ad890aec90a3a930c9549196888190a6e671f)))
(br 159
(k 7 13 0x43596af15ec52c4b52264be1abb09b11e5e3655b4a6a6335622869b858771133ba4c62b2cbfa269b279211b482a5e669cc80ab648e174320691a352932e643189382a9a94881cd6be44e5e50ed64b61624c86aee476d0e62e4b5819dba99ec1ccf62551631596344d549a444796223d724bd36d3)
(k 8 14 0x53545136cb890cd6275320615b0389a174b08b2ec933b9530d68bbf90347c8cada1a54c58aa6d95264246e724e53d1ab2981d0c6991d4a71ecd91d1eea64d57b11d5c927031364992d5d9dc4b66a94d4e2624313135318a8c7526af93da9c0e862a7218585d9dc96a2cccd4c419270391d3c18ea62d4733d9a625ab534d0621b0310669d4c1cd9654d43419dc35884d4d0669d3d5e31440e9eaf12ddbb36cb4590d20cad1069c88b96b4576324a9a1254e5b0d2a6d12a69c9538da5b3515296c85372f1261425caa6922e696d3c3d9ab5b9a856a0c1b506af22c93818934a6431f236a18a1b4497ab576236666275325e8ed0d362428ed4d270f))))
(br 179
(br 59
(br 57
(k 8 13 0x40c4a6069cd0c8c8b354e4218a9323ab381cec9c8d1b0893496524a4d1a2955a989327e1b3328227d5a4850d4d5412ec81a2d962272d0c7332673528615f0da9c85364448148490d4ca9b273559cbc5d890a4c58a7c52a6e861a32126b1310d4dcbea62549b99c3c4f8bbccc89ced26206936285aa4c8b6888d22c89a4d961c46d2454513e2ee1b3321a94c853625f9b2f69998c94a236b16a3ca433b59cfc41526206ad9089b182934a85aa4c916889112c4694a631ab6b33e99d4c9f93669ced671f)
(br 64
(k 7 12 0x5334c83086143033d9a6233332532b2665aa4248cbc5092b1f41abc3f90613e3ca0b0d508a12749168aec43576608ad24282d0c86921416a733218ad21abb3184f12a9d244579e50643511415a69b27e998ad3566a226b5888ad948c5232b59da4c2465e9987b54e3e274824644ec1469c4cba4251123e9fc959a416421230113b19314f2b3)
(br 134
(k 7 11 0x4cc9f2924153a4fd0f4aa6c474c94db0421e9f91d4d54199c4d2625e8309f132546cc9536ad0c14987915a2b12d3293a7f4d89b45a94506269084fc4ca9a8620e669b9792f26b2d2272109389cce9e1164b25e92a6e7ebb2521928b1ec90a0c4a642aca6b43193539792f29e81e0c0de6c7b25f539584c9359792c25a832ee5f8325e699ec97d4e66af)
(k 8 12 0x1932525f1d212a50d690b1424e4224d2ab51361ad5e5cd66cd14390a328e8af28452ace3f050f24bd16468794c95350d3f0ce69c7c96a3b3b4989792c69c4d3b4f88fa7eb31264fb45764bd2b2228fce497a3f2d08b848d98ca233f4db5497a563363e27ca498b1f8289d86cd155e2cd372f1671f4ae224ec3dabc4e67e4bcbba4acc9f27697b446692b2b25a628b4e9daa2568a69c9fb0cd6322b48b22693126be893b78c9a9b449ea268189326e92a9126b32db2b09356885d390fa9cd63a9d24a0ba3cabc81ac4b36281e53ea112249b449aacd6a13e49cb44d9271d0d658966c51224752149ad48096a92a94ca24cbb29e9d90989acc44e129b6a92f314aea271127a9ac64be99249c753b29))))
(br 89
(br 159
(k 7 11 0x732237340c88a43331aa9a9731307b5789cc457b39850a7e272f2664ac964cce64ccb989d7c8f92b2582e63eb5484e64ae9f6b1a34ce32574cd88a121ce269089f4cc66a667b15a489cc8e24a90dbd650f71f4a76640513486bf3b)
(k 8 13 0x4154123b2b23ab1891476ef3320a9aa3a506129095999d4ca9909d987b1cda73b22244481418f610c964cd7b2027bbb92d4cc5a9ec27553408f683578632ac55dcc819619a91990dac18eef3323f533994d232b7ce4a9cb4398ff0323b33899212ca4f70f032b36f4ce772f0e69c90390a269589ea9703227219d92520a9e9ed5312c494f6732ab3b24a8ec4e675f2d6476f654606414acc0c58f06566a68b272909ec81a42938f92d25e4751996a7488a42b92deb1d4c90a3b298990944495959354749aa232f26a909118ea0b5f145b89114d63b7754e664b4a6aab1129309157212fa88c76774f))
(br 93
(k 6 9 0x8d10a9d2d424da2868831ad02ad12f4861a1e5218c8349fe26b91195a85969f2d25f3327b3f8689f4360aa12be8589d4fe6624e3ecb)
(br 73
(k 7 13 0x254a52d482a26254b58fb4443d6aa121e898d58193f868b5688af2d58a27eb5509ac21a420e333869023248d8184f08d99a7c8b2058a192ad44886abca9c4d3b14ac54a8b6a273316b3f47da213a3fab4ab09599ad54253139a792120b0323a88d3e66304c52d626254a1878ad0af56c0e3e8312a6090d52860c349fa0486a3a9d13b4f2668692c87902732433b5690543556cb)
(k 8 14 0x40c86b4c4952a25e95699cc3293a2a6a58686f2952a174691bda2234692d66890da9cbd028321a4e8a154895c35022248511d97a7448ad5a27b11f4b56a434710798ea555e2552d25a8f8c1819cc4c92c81ced5a0f2466428d232465118e8af2161a4ee4a955c89d21b2121b3d121a7c1596207054948192b99c348191f4355f4f1063350581a665f0d69992c81ced42ab21a4fd6304619ccc964b48691a82a433329f532990b1e4c612c4090a5309663558578c7331422e490ad696b18b90ca508eccb99c4cf64444094c4a9ece625a5311329a85a69f105508955c8b94f90f20b1f4ed968b)))))
(br 167
(k 8 14 0x9dcfd5d28a94cd48cc14a9a6a68c248d8cda2a532122649c344cc97c4e1a90899c3486c8736bb11f9f93f849134648cc35299990d3364227490d4c85a4345266a4c3529c684be1b33266a2c8736c91458fa3646e1a5146698a3361b3316a48c6e2247e124ccaec6c9fc26324d4a515ab319a86a6cc590dc48f91ba290d848b528aaf23e938192920a62da497d14d91265dad65b0123e8ca124c6064fe8a4bd4321b13909452229ddb4a1a778334e5b551a25168651486ccc8991f2164883137332bab9ace224f55321acd25a99c4c44d5a47c85264b497d152107934cc94ecce6b1d)
(br 143
(k 8 15 0x11d49ab4af266b18b0b34b110580db482aaa71161b88d3131b3259f85899b010ea2454a58d5540c1449c76a628b53145809773f4ce92b313392a3a203052a6a0c967e474a9acc5aa869211e58c15014766aa9135ad89125b139f8b527e96c151da9911464b0c7666d10f658d53418cdad73f1199aa535b4cd660e6b34593547527032b25dad6126adad91b2835b4ee8a53492925b8aab051712bd4a2ecc5499934115a64aaa87cd53ba992d16daab165321)
(br 151
(k 8 13 0x40c2c4b7134ec899627b0d639a66a188d236a11214a5928ecccf6af12a0cc7b2df832173313f4357a0cc194210d5e50c46922d148506bb276b990632cbba1a2caca66556b65cd55b59972e68dab6332221b102aa9ec3ddad5e066a514d8da675f3363d97b31cfc8dd6c80aab6b8988113e46dac4694a633992129676b313f86911494318f71b2d72d2372159854c3431b5439a750f27e9dcb4599771b899134190d14b2d2df21a190d23b11242a194949552c956464a16889498291b90a94868958dcd6669b)
(br 159
(k 7 14 0x5b50515e49c949aa54cb283011964955e4daec988b9cf66b710d9929535665a2d4bb16b25486222452134cb0c048cae3792e23552b65243519a9015e551a0c4c889119690125b655466a3265303152698bb2b65a94838a269b90c2cb992942e8644485a42ad06689a7ee232c9f23289a4c94a42306264a64a9b6490d58489c4489c96c64950d5dccc4959a5548ccd5258994554e433b)
(k 8 12 0x1211659aa828097624341b88b9cd6a71b15b4953123b298d9293654990d0c335194d6063149a98b43326426a72590cec314f640da3419a60e6831627b142d34f95923ab19ec8ee0c8ca433b54d664a489a42c921b712765bd1b898b539c75262b4c927c4eb444e89f8d8b139cd4a1c85534d95312735303215dccc24293a0856a4cbb23a52a6c4b682a2a6b1ba987b2ec504a1898a1669194aa4c86a929b9984ab4c81a6a69a429322c90a6e770f)))))))))))))
(br 114
(br 89
(br 116
(k 0 0 0x0)
(br 145
(k 6 10 0x153034a450c844455e414a5989192233793b448e91b8a91988b14285119b88329446542889f421532589cd76445530ca5daa75f17b6fad91934454899346332924e8fa589d16550963374fe5713)
(br 148
(k 8 13 0xd3133ead43d96a9d11b6e91346d2b5aa949386589a3424d1a528932956a2d5a2892265a93182824e331346824ead46c6495aac0ee4946ad6024dc5e89d1f56b1388a4489846c4e0230c5ad14a1a3699c9d1d05517a9e8e6b2123592e96b17a5ad7e6a2448349c4e322d6229925a819132267920286a345d8f61ee36b5af91323a44d1b33101446264966293a3ab5a594307f5ac4ca8cac86a23339b91b2225461b331372b55aa4296268292d46956b1)
(br 142
(k 5 9 0x89ad46293789c6432c8691f331232b1264ec4e329921a95a264650d29699aae22a923692a26b1)
(k 8 13 0x1128310d61cdd4b287030894e4a0a464e4b58628489a294168891272cd30e3290c6c86898a6ea9136a18c8d190ccc95a2a92959141b9c9c1cc9952d14c38d852d148dc9da2236a52368ab44b19884cc6c80b3495abc4ca02c34c6321cc61a631b4cc57cae432f0a5b98ab9f893912a114596927515425ac0426d422a4b5136a180cdc5a94f4dd8628a9166c6426d5622468a6c915096b318d88c91e465562468a465259bb2c5a8cd8ca6e406631ba58c331441b444da4e136a1a289b30e9f0d1a2284a986cdc689972509b55a9620d4bbb8b52868e2842261aa52c73fafcc666344a919a575a28313a96889aa848d149ac6c8fa589f60d5f9bad4135afc6c8daca9d8c93f1371b1124dd165a27cb113e6b323319ba862711)))))
(br 77
(br 116
(k 0 0 0x0)
(br 98
(k 6 9 0x68d042c65b210812666aa0c646e9431429911a478a14ecd6324665b1710d99854cb4b393e58cde2615ea14188dcb42c627374bc44375622a6331d)
(br 86
(k 7 11 0x101272988a590935a5913968c311b358cc5c4ee5a5164244c5091a4ccd6330b0d246e025893244d52559159b9154365a44ca919680a44898af609225488380a0457a2649d228d24e32d8623626998cca49390143586a59192a61627c7324c8cb0e3607765c6498a5232da2508c354c366705)
(k 8 13 0x46c89885cac4f9771341c6496a268d25a26eb189a5c235a24a5524ec995b84e8690d69994c4d5e14590c4c486275511396a3c28b299d95e96d0c8d91d89cc562dd1414ed2785931263338d8af22ab113b192233789941415310bb85c85ba0c149c6c8bcac4352d88a2f1380a848988d8093220519415524d541414899071150846c6443450c664e4ce3a0f250cce63052228ecdd820a34b837c360aa921a4ba5aa56184c60a1ec8d8cb04992329d1058691340a84319222846f99aa55e49c98c6c988de92ccc4464b4b4ec9ba672b27422ec199a8424586263192628ea4b1121a8cca666a9133609178088395a9556cb))))
(br 101
(br 142
(k 8 12 0x4e87146abc235ba434e249d2aa513a478715194a4355e870e243622a88b54d6627d1194a95e4ac42e1b3d257315288d1f556c1161898c5958878ca6223d82892268690d4ad82436224fc41956c32b28722e86abe32992829b8c523e56988b52be2623c64a6f13495820895ac962242cc518b7926e9493a558ab51a3d318ca44436322ae2251e5223c95a7b0d06947895a3ce244d2b4a913315288922c61d5c3da27335790d21a25d832921a4cd8257d37416533126e92c44fa11f4111f3124b2912792c4435a6e1a4ab9496147c6522a9)
(br 137
(k 8 14 0x25cdd1435515e50cb44b457b2643512aa96d24aa95f3911e4fd3a28565287594d68b192a63988f294326a7872d90d4ac8caec64a32a324c8ca3cde2755324e9323ee62328f434c5d149d2033b24230e334311b531928ccad2e16ba2c6525a5c5c9989d46ebe0e6bd27e4ba763242c3db249fabf19aa9450f69d23c2857a30d3b192eec9a584cad454b245794a972165794aa1968a94644bb0cb5983b3d966f1129e9692b2bd3b2ce95a764b6a79b3788ada4435926ed54a8a9f192a668cb52e40c80952dd242c9048d3eaa98a871910d3b88d8183db46cea9cb6be11e2668ab54b41a56b1105f274add48af30f2650d55a8c6468952234978c9bb25a5824ded6711a436f6b3d7cb2cec8aa429dd4e6f29)
(br 147
(k 7 14 0x2ce9911299aa493182297194ca0c8b08d2ace6102a11a28c8ab50a7495418c322f3354cf628516af21622c30d06499164f09368db515869992876d50515988831264593ca2a776d45447d06022728395a9431a5630f2e22cb9a4cbe16ca9a663320c99a034ba7831ad4a547a1c4662a4f5414552111b2513a55943a2c662e27b01083a1a6719948dd858892aca14044997a8d88f99c662291)
(br 152
(k 7 11 0x1191524ec5c99863a1c144ea5e2a60b4109da186354ca499c4418e86a9cd48091b26f0d2232520b1954b0c8689ba2b290ae57c5d2f25e28e02909c6864148ba5697c351b14711548d12a66aa50ab8a8dd28b198b840c66520cead6329d5362291)
(k 8 15 0x8895a43456954909a53223582274a5ab5231926a466862b63701252465414dd825060252e23252224cd11266a9948a1c6e0252d414de4b6323250e0a2669d13a55cac4ec96164ce2242d534ce522aa62a871b10b3589d4dd8a15491aa91ba1c6488a172561d3c979118596b53ca0cbc51aa7174d529959191178ca0d53a592b4b5174bc8cd6496c154d17742e3290cd445d518ca4b29a188bdac88b452919282d5666223250d686a862f52250ca5ca5331908bc96965552fa188d8dc058626a88a424a6370122290aa2546864e51b0d4dc42e8280860c2e432b52d148da5a55888ad480a6aab9288bd049ba531524a9bc455e121978738dc05374ad4b3b)))))
(br 149
(k 8 13 0xdd1ac50894c4cfa7b0de9192335a1c256265095a7710e8f11e898a55b88cca43269f0b1a3231a32f57885a84951a28ca74265422329d57a3a7d13a56a1c285baa55da0c3755e3b894abd0647841abccda7693b461627480a85768b1926e92a48d4221c7f568d1404af21627646a7a7e87298bd4743759226b1350abc62a44d6122c54c51d47890a328190ba2abc4c9199188cc8e6a466524662f1322691cc462c7506a31222452a449032bc9a8ff4f2932714a994050622a830af41c05422950d56aace9)
(br 155
(k 7 11 0x1012d50d0b580a1aad1236e93b2954256aece9050c8d5674a3c4f88ca7d5a48d1d25288834ca4f6d10f691a84ad5d9d2445230dd359ec2991ebb0d64a4e91d23bb3901474e9a98e914d3f3b51c4c28e2648d4244d8a22691aecab569d283)
(br 161
(k 7 12 0x314918e6375358d88d494dd25301a58dd9da4ce92463586e9bc919dc6e9cc6b578749bc3797c689dd26bb18a6bd7657d4f9d90b48cbe27e8b9bc9722e9fc8cd6a30c93455e1a2af51986748c53a457a06619d26bad905464948dd405271342c9a8d662b0ce9a5868abc3455f0310357a8cc33a51621650abc80b0c50929466ca48d2996891b4693135da0c4594a52c930b185a8c39aee268f)
(k 8 15 0x1276ec2c66a3b1b0c581ccce911b588be264d6404948f3192028d56857a2e3566b5b0c53d91d4a52e3153e47d2c4e90156b0d065a464d2c4fcb4bca632315e9483b9f5314ec642c4952965a429354844ed155e13e8d24aa99db742a5ba4056a23632ad28a4653a48c35a7c42da27b22264a0cfa52a85763251107d5acb4a2a2e16b459a93159c46c9ca5ccd4f94c6446a332316a549192a63a32519264a9948bb2a646dd1526ea5a1ac9f234dd10246c063223301374d59a93b26a9293580d2e2e29698b4646ad1191195ac06222050d8ba46a14992916a42d072d13b190af359193ea63231a28c9214c5198e95357c3ecee5254d5b4ed5f2333f91b748595b42ca4a433b12217d6273a2911869110e648c2d1e444914eb145e8c5404a9968d14c64648e32ad27648e16216835791948cfa2f522a1519d313)))))))
(br 116
(k 0 0 0x0)
(br 113
(br 143
(br 142
(k 8 14 0x2a3054dc4bcb4313512b52296a3455a6a9d0ab8aa546892b20a4156224d5a91a89351a2919c8b196b744aa3282845c153a8a8919c88d4ae5abd10a2b4255569d3e88aadc468e298ab44aa12b143899a544ea2aad12ab113aab4d9274e49d1364ea56b724e4eac46e9274eaad22c91ba5448724aad84864a562a2149596915464b4cb53ab909d4a8bdaa884b269618db4a1a9526a9d8c8954566e254ad96b044669ab086eb44c9a895d98895232a32ad6211a95608cb4645a6334b2332b26b3b5794b2653350c8cc9d356188aa557249c81a3445656b712b4ecacdd5439f84ad364e2549999c6522b5)
(br 157
(k 7 12 0x1392148ca556513f24f478ca16b52121d6ea51eca5ad74426164255355272a391952e9a5045ac6c859373912a51cfd33aab54b4aa25497590a66939194457a28f216acf452d0b54a4ea1a6e212ad64917354ad5597731d175ac94aaa6e28eb58ccd446838ab536324325377b12764d0c9ed46821c3b3cac4db26325b456a6c5a97b19aa96b20555136c9097b5927499929aab66f15)
(br 152
(k 8 14 0x13d4b47527a851193a8a5cad4742dd44889154c945896e1f52525648a1553554d41a4af549752a4c4d45221529115148b250b051214b8aaa15424c8670a396a7a7554857b754d4f47d48b54439461d6ea55ca392a6a55c8ca8daa374c982a7484a4e2bd274395155442aa5222449d49493cb5a228c57aa442d8620d6e916a9051f48729292a6d92274c91aa92a5c92aacab9532d5cab44655212f81a67050916eaa49da88af1bc49522116af82a0c92892a460b4b4de42376724643cabe5abd296466ba53ca9aa850c85aa2a70b9295182823c644ba4f0b20aa96192f12d95a8eaac644197b0b578a921696a6b214bd72b5)
(br 147
(k 8 14 0x167959694dec6a192da5d64b4a364b5699592ba18dd446974d109a5a8695d046e864a0e5735122569359593f12b41d5ca6d9e5a3752d648a6d3d5725b67a08b8ab448d8c96b26970b17142d5a25b4f21b432325a7376712d8cd2e56545092165365641cb484a234bb193d27aa1d644f6c6a1ace596974d27a5cd04419373564e3cb8a722aec642d090769fa6c3390e8b64ddc418d54b55649696b98dd3561259d59504a1ab226ecec98a92b2cec986d4caca424ad0d2d91b50f0e5ec86cad065ed53b98c3b746e9ab1924a6ac469747)
(br 167
(k 8 16 0x2373f54c6ecac55d2c56a4a6ac2c6a8c9244a0d2d6e304c985a349ea0a414dd3e8dd2b50e20ac935522a921a6884ea0d926aa6c2b5ba525a24159351151489571a226c6b56a456351daa5e9092348d916a927b51223356e890b5421d524ad6e486a29ab745ba3685ad6aa354a9adcb6a6c3752ea910d95cd551968cb2ac5ec8b4bae71b42cbd97baad4c2d5214b8b74b506355572ba092b4454112e416ce2a6af6b2af2f24a9ec2e96af212888858972ec84b124284a36872169aa2ab5aa85262a9e94392da456a2a5ad5592252dd253252233da58ab2b49aad46aa2a6b16a5562a9526a848d55088b5450964a1e8221d5128f4328e63cd44baa4a19512dd2a25d0f152ae5b9530996ae46ea225ae0aa595521a4b5072b1ba751ba92a228aa0a914b90563915126a9c150e4b68ec3)
(br 132
(k 8 14 0x414973549d159aa93d4fe0a6a95352cba9aaaad5e5a2975392ab450882a45aa28499354285230542939272872828d9cc57a849929642a4c3560a915686a9b46eabc56923492653ab71aa6e8d55c99215a5597c6eabc489cca592d95a1d6e15a5f081569cc5ba1caf85a3494a822844bb566e1a4b9242c19690d2978b20d9254cb1adc6a8e2a0cdcb4a429755a6c2da7224a8da1d5a27a859590549485489252148d27496ab50d6483aa4aad60826d232528295a5a9bab5aa374ad28296a1d72a92aa2454921454d555a4e8912524a696416825054b9bab5aa15b3d27add55448d2ca9a8f3768856d549090ed54557221c2b4839ec1427a7156c559351)
(k 8 12 0x12124355217254d4305219597b4ceaa2332155e8e48b544893a22d52bd04b93b57968a4cb62ead10b6e88dabd6323273968af20743928c94ae6ab51815465a2552f8c8c9a0941464b5aac54588b520c918293926cc7ccece37485cb67a4b69636f212bd33236a1d1c6ea17390dd828c785ab4ab8b54852e4b6972b15599947a594b1c6a22e49d2ae8b8eeb585936354dd16a8cae66a8312b8ca1642daa929199e890b5490952bd829418aa46b2c3)))))))
(br 139
(br 77
(br 92
(k 6 11 0xa693f9d93196a232121242a5b3d15596cbc4de76888839692d25a999746b9e8a14b48397b5442a5a324d34b62a9522a2c63a9d22a2a49d3486b429334c65aad)
(k 8 15 0x10a1fd22b32dc27e4234c9f9694546d3928a5b1dd1148ac490a7293869ced0949d222c458ced3ea92722ccb1489069d13b9093f49d5224ccb12b3b9c9214dc9ecc6124f5274965aad13a848918e8dd4564e13edd2749da4e95559454149da546ea7562195252544bc2b752aa2b04198c150d26293ccd52434828ca4b6daa0cc4429014de2a4fe4a4c53396cec8493b1d1259da924c65b2756b245092a24f155448296f091599e8859891593cb55a2547f12a9727556142910f296ab48520a8d23a2ea75661e44aa7562d109d989392b64e27d39267479d8a11571112b47618a1425275bb549e927468d32722ecbcb14e8a94a9550e292cdc9392b4113d93cb55ac1))
(br 97
(k 8 15 0x2843caa496ab4b508b2d931418a19b92f211276e89d8ca5a9bcf44b519419439b8a94ba545ea425886ec9d2b1125a8c8954764e216a1a18b547572464834dd7a505196085b0b54788e2ddcc6ea5c93972832a237687372e85b1baab2169391999a0c95aa232e8737258dd88d649686ed5442a5aad909554952d588dd4b53718293a0d2a8113e4b847b764ea88285064ca935b2433b2b3338c9730a697a1d1c4b63246493dcc54a32254ff370f6835e896c658293)
(br 92
(k 8 13 0x50d7450d352d111489524dd4250ca94fb74509322448d558134d73b0b2359cd2e27f3b4fad41cd3ebd099559374f92d4bab43d89120d5620c4ecec734f9162f4b52b49d93e4593e421ec8ea56b30f6399069f2e97327c8d93b5996e45cdc95a0c4ad276994325b6725a5f4dec6ab35cbc4f85551c93ab45596e4f908509ed2b0f639a5c39a769f15295accba40c98d149dc852d1224faa459af448aa296b546487396ab4d73d24a47642488a8a449f1228b5e92d4944bc753a2155ab10aaad4ad9692d9297727c9697c4b9ce2a2ac8a9251bd8c5e97c4b92273a28b511b1508d4b88d9ba7c96a2aab25a8aace7628e96acc5aa5aab93869da42156b552865bcdd192a28ccb63a95)
(br 132
(k 7 11 0x2a49d27aad27a5d5150e298a155ac909bc54a8a155ad1354c11771062bcc60a519055892d4dc4e95ac93067a7d13a10551cc485a7660cf49dcdd5a474c1589cc2a5ba34d211930535662284cb1babbd253b9b8dd2a65691)
(k 8 14 0x13b4652725aad16a8d25a65a549d0955a962dd0d35188a9e6b2146b5a38995b8b51e49949af4aeaa22d68a276b59c92b968b14eb24568bd2dd2a25562c116a2d54597847ad5455885e6fb450a169d5642484bed1414355a28ea42af67a2a4ad2c44491ec92a2d10f64589d56d0b26e41a2c964f4a93f96b59af60a484b11ba3eb244877e48716abaf4d1928a11374faf4889421750ab76a97324ac912a3262a485aa4967b4125e5891128e959ec731fd66445160d721222b11e450a551edd058ad64a4ed2b6ec664e25451b4c8d9170527695c64a8a6e24ca4c6e0a2dd5124b45aab44aaad2112b52b2b1a289dd0d279c8cb1628d49e42dd2326988b5193a274975a96e49c99e2c4e9b53d559034ec4ab2d62c91a62566e2d447a563223c5ba54adaab063a91)))))
(br 141
(br 151
(k 8 13 0x1012dd2b2022d62b370b76e8bd3061a958a13766f4515a16b159b9159591926f2d4d4aaa5715ac888cdd2ba2ae428eb75a8a3ad6c257cb7a7848ad692346638d34fd546e993791ba5aace6e4dc43b4e5613ac92d4d386c74326ee27d7731e3226cc7192bc92d4554219315aaa7c8a91557a3ab39bcec5aa2a53d422cca2a1c968c7649a69b86947244c98cc9c6e886b1eba2aa9123ac7a88aab76422e6dd2a2d321ac9a28409266aa3a9113eb914e2856e4d64e9babd6b31)
(br 165
(br 163
(k 7 10 0x13b4750528a61d6c96d54969aa68cd562e76416b216b8b3564f1918ebf97f3e8bd47884e5c9da5b7f1ba8fbc97f23d664ed09596ab25179554b357a4e28b97c58a15e55561cac9aa0a213a116a4fa56af25699bc895abeaa4246ea648296323abc69c756737)
(k 8 14 0x63d1d40c57cacc691e22d2f872fa9aa62495314389dc949dc65314bddc18e064265659adc92925619438ea7658d0198b1caf8c99591624a98c0c35a7c8bbb86322f0e18cc7a62446169de1c80a4a6354598ddd0e4456e495051ba88cc58f4f15e61890cef0e1ba50e4b4f3168f2aa8cdfc92a8662e6277bb884ab27753d6e3751d63cfc69a325e996476e6475358895953d452031db29092137714288911bcabcacd8c9aaa246542c3c18aab548cadb4d21261c143553f35b58bd1524647a354e22b4bd2ba7cc7202b39dcdc1fdba4056a2855a22c911228f5892915f2d10b1d193353c8ad11c4d95a5f31e63d3c6ea3a8f4391128a85d94bca2480d3c47ad52b27))
(br 144
(k 8 13 0x57c64b71458c92b5b93ba19bc8caaa5848ed6687871362ab2b4955e848afac9558ea76d31798c945474c39593b928aac7686970b78093b4c4a398e27d0e47c3892b7442d116ed5457c14a1d04a196e66f1e9dad72d4b9294b480aab2b2ab2550c5ecc5a74f2222b6afa28adac8d38e8d5446121558ea6c5aa8650b0cb7ab64455bbc95b50abf0630c80abd091052b55f590d74f4c6d6166dd1baa11bb1120abd20a8ed96ee374ad1bb8125a7925aaedae7737232a1a6250492d9485b2ca3cef86594cb4ef0e2e4c32aab2ddc82dae6e17ab92f253eaa3754298abda73f)
(br 172
(k 8 13 0x137091a7949a29a25eabc489a23457b1d12250b0c49d6a2d63a2450926e96b0c96cec96923276a92d41482c7455632c320a8ea457a13a54a6d0924592137152572d4d51d609e44d88c9deee61d4e4756e125bb91dc3a5c59a56b7a789addcb79f8b557ca296a5391e972764d9728eb4e8e1234511157cec285aa2d57ac316a88ae42f60b1d9b8d317264943451fc3455e5cad4649a69193a544ed5bc388cb046aae49998ebd3b9191735b50c2174f2b538adb1c9addc2f52d9de1efe2f52b4784893b50ed2bde1c64a6299ddc95af6b726292a5ac7a789d4245555ed5232c1232b9172c3848c6505af95569af68e324509a6a70a1649a74f25663a3e4e87096b053515580c756a16b19232aacb57a4dd5ab1)
(br 88
(k 7 12 0x48d3488d54544ddb29395aaab1d13a5acd42dab5b490b466ba9ca132523a9da6e4469e374b593cb451569969524e545488dd4653a49cdd30c9da456a3744752f2d5692d34d7b75232c391d2b4b54b91950da628f1d4248cd16be4ad8b2328f17aa150e4e1ba972337324f5f232d39f91123a56de49c96a5e95b55285439be0c928b5246864b66e4949bd146ed3d5e8496b4d58705)
(k 8 12 0xaaa5b1d26a99d14bbcec53866142b95b8631923316a6b25a6e8b764a1d2f4f17261a76404c98ecfc8e90d2debe434a2a3b2d172b54b92d475a74735e2d51e0da5a92233b98a129c8f0a119d3ebe2d4a0d149169c9c5567e181afa84cb137499b93f1a236cdc46555a39299f854b5448b44b52f66f45272969394b61a24d47928569aca38ce6f4f5786496f4325a2deee272c915eb7afd3c99a5a50d7b4717a2de873f1224e857568d15a8915557b378e8c7d0d3518e4b9274f29f3f26a59549534c1dac936a94f24d6b5ecdd8705))))))
(br 133
(br 147
(k 8 17 0x2149116a16b3148d8cafa4a406e6ad1c3418a152556cd8c366ed24f6bf2b1225e89128a5c87e2e73e59d4f358b9435032b1225cc045ece6d2272578de4ad037d1471111e53e3c6097359af8b54f49edc5634e6e6d32ca9aa8a28addb990921a9b12a3cdcc4da0484d76d23751524b0922ab91ba8aa6ebec925e56a7254c6e93956d6e0251553928579869515facace87055b455e2850ea31ba56ac6564bca312a8f25664ae779272a110f67a486a93937df4ab95a9cd64b3adc2b5362b572c99e9592562beb2b3a8c5eac4b2a733d98cb42d5454d6560c6c0de451a3e4a2848f24a55e5a50ab45baf67a4b5452d663410d5a2975968ad32464a3e4a2857114d48d8c6aa5aad25a5a97ac99889aafaad5c4a6d8c6eb267b4b)
(br 167
(k 7 14 0x24b0312baa93ba5c844c65629d692974592898cac45d0ca196f4124a9eda4374ad4b96f4b9084bb4c64d04a1a57558a86e97aa0a972129729287159fae4565ba4f6769f9110adaac9697092762234b4ed2e439115ba6c4848124b59b492baf8c3a433f8284adaa5eb4c90a5eb5aa89aad4c12f6822ae9ec849eca4356ab25a5abc27c83909434aeae414284b16ec852e3750ec3)
(br 151
(k 7 11 0x3552d25aad24a2be42b52c64e95a2b6ab152aa9ea56284c95ea2a4b5aa27d6a2ab254345acad5f4524aa892b9fa72284cb908a8c0c5ec857208e8717a908839fadc82a32a7579514dcc49082b4e6a72ac23a7d721dd5e3748ab1cb3a1c9699255a9d373b)
(br 159
(k 8 11 0x45496a2b2b22a4b656a1c84bf88594a4219315282af95c24a192d9e9154a92b588dd84895a1b97242959dc95a6aa757d149596318e50d6ebd16a90b55224ac4b4e7211bab15c8ad1972946496c853616a9717a9c8913badc5a97a484664d496b54bd51a9d5f311212c49aa6c4fabe32a48a6a5c4b57257d5e56486633b2421aa9aaacb1d2ca59dece4346e9727723c48aaa4b657674b896d7d4b6395910623d2f2b2d6accf4afd0eaec3)
(k 8 13 0xa4d648490998a9c969876725ab398731c576ce81c789ee1c5eb1c5165b67889092e492a2b3d649254c5671ba56b1eb33b1928a92d9889ecb51525b455c92d5153961d0c5c92584945131cba5d672229d92561b1e5a495299cd2c4f65a2d6924f49ea7412e87293632be5aad848975546eaab0910d96aaaafa292d1dcb1aacacd7c8ca5a97619351ba8aa4359115b1ab2c3a18ad1bb3d2864e56b6192557d145fef280a32a4a8759a5896cac92a428ae0443b4456ca49a91196a2b552aaa58ad376563752d9ec249693927e224b54b1aa8fac8b552e6ac325a285158892dac8a5a85559aabe7757)))))
(br 87
(k 8 15 0x5651d25a8ed9c9a9525391d506cf4f167a2a22356125148d53c98a9e25d52516a2dd29ead28a98af46ead6425e48c92c6996a63297838ed1c23335bb896c66ce52d311a655e1c8095367a79314a434e5a34e972111a69c7496a8a25efe234be53c668f3b179bb8ab4aece4ecaaab228e8b2b2428ecc68e59e9f332aa5a935a78a929ca2ade4a34c8aa3b6724347958cb2ad2b4ee7a245451524d5724157b2198cbc4161234d792025bd9c9594b69d5469cc63a54535256b78a9332571d2d6a3996add14bba8e4551db394f3b0ddbacc6333f)
(br 132
(k 6 9 0x554569aa566d74f0ada594bab91db39415bd7c3751d439214469f472564f69e544d5a38b91472522b3dafcec519625665652cdd9ea633f)
(br 92
(k 8 12 0x1295049a92b59ebea39359fd645592e30551af8979f8dd4f68f3b1bb3127653e5a566a22a5456a95114e50cb57b1112bac864b4e763746ed1495ceca8cc65e35499a8759267311a6a5cee8e2ac25da6376da28f55a8cacb5b033b2f7330dd4b52e698975592fa5d0e9f21242569352052a4cd0e16b2fa28abd7c64aab2f4cc45a574327a99cfeb227cabcf5210812352e9512e4ea1e77151569d8872de963172b2573329655d0c59d933baf92d09795e5c5e6569995325b5fa198ca88a5b26864b51ad12a218359469a755a782f95f34e9f2b2674b2ab3ba385aa5f4b28b3d10a4eac42352e5ba567f1d)
(k 8 12 0x14b494559a7434f52b096398b74aec6326775f0ab12eee22ce6256b511b69b19679dcfca18e6bbac61831950d3d9dd1c1c4d35384aad438ab52e50d3ba394363d3c29d2564a0a1e5ba698c3917431635b933b3cacb3a333baf848686cb52caaaf32b13a6e955a1cee8e1e492a866ea0a50d2b96ab495a9c1c592324dd9a9a6b1a7a1ca59254f445ce6865dca7998d3286c99d92b16e3d16e5720a649c48b979434ac9dd548c9b4a194595a1c9dcf68e155a58ab4646f771167311a6996752d6f63126a3cee7e27b5112e558973f8dd38d0c52e0a64a34a392ed3a7a445aa724e896ab42b65a851a29d4389fd151129eaa9924153d5ec845eaaa1d4b59c8b590abb1d24297c952331))))))))
(k 0 0 0x0)))))⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem bundle1 :
    ClosedState 112 238 (0x8000008000000000000000000000000000, 0x8c0282080000000000000000000000000) ∧
    ClosedState 112 238 (0x20000008000000000000000000000000000, 0x88c0282080000000000000000000000000) :=
  ⟨(br 112
(br 75
(br 134
(k 8 12 0x4b206a317e136a799881a9c5ea765229db27b2b651a1c6589d5e88728d8a60a7c4a5432ce9a94b3397aac3162617f338e889a06c52a3339a8bacdc9997549d2c49d6e522fc45b144da7489ca65e28c931361269fa789328e6f29b5adc5196b18d0e136632530322d6e25e2f4c6b5a0c8b10aa34f9030d1306669d13b291724d8bd94b6466a66a7558a74cc2fc8b6a93f3519653c7451ca5274717e2fd8251d0e23abd26a4054a4a542bf04e2b873a3a9d262829ad454756ca3a6b012833318a53d263d91321d164dca56e3152118a6ca1c791b2954f8890ad94a66bd3046aadc6cb355753)
(br 154
(br 152
(k 5 8 0x12947c90a4c9f29e474a79daac6aa02b71b2a8cbcb18d131a062f5163653f47)
(k 8 15 0x2d44fcb4ad2743165a66c4462a0309484315ae19654a4e8e60c31ccd1f116a98bd2fcc6939d92946c6accc4de8c319277b0a320c9b62c0c418c549937532a6529264e8d558921276528b5b8634cd01146b13643da765e2dd3b29e6595c1d8e620d53b38c532e6e60e9f470831dd8a65a4c6591b236c1cbd53b38c54ecee2dca9dd69f334f88197a66ac499a06486a6d91338ca7465a4d57772769786340d6e2e4b72f53e27c6a93eb7be896ab497af4cd5584ab145bb348c98aa4af62212f54d8b652924a88b689193453f4754462aab29848bd2929b94e464bf58d1ca293e89961aaccc27e922b6ab5112655c7e3a18b510b962c7c346a72990da42dd8a4bc8093ab717266aad2a33492c246c8936a94758a5f195e8b4d4c5bca551908908835cb6445a2220ca38ca42c51469db2d3f4d))
(br 129
(k 7 11 0x28c9f2232f09d94868d5455cbe22304a3d145bd3632d516e2dc9f1632f628c52dd6a2d7472262dca7588c551cee323546ba1c6a8b762a8e224a4b12a69793b4fb16432d2c2a289312a5bac6a227d2f162b754e662745ea4c9f2d72f2d6ab29699a5eb70a789d4e5209358adca9aae3e2e44eb445b93ec532c559534ab068f1d)
(br 144
(k 8 14 0xc193b22d262dea7770bd9daa654d6f5b304a79c14a4b9b6a334d1828d9533151ba2b345fa628c8d92c572689d2668a9146749bca993b459524f9d293252b71264593ea55688117268d9c7727d6a24ca334453a04a986bd4d2651511163295ba2c14d262dcd6439624ecb92773751a7d8b2d2aa988b925a9bd958a50c5b926c517298ac6a2196930b7458b74f8b740b1449a9a53ed260af468ad6531d14d5668628e965b85fd1543156315263156f412ee9bc46a62944daa6d92eec5172b1979d325)
(k 8 15 0x16b2d2232519b1d1475158a0bfa3ca4bba272f928c514794cb458e53258c8a7ca444d454129f192f251e3251e4b4d266a3da494a17318e91d4b4a3d54a8893a5889a3c96227482c65ac528e94c9453d4d6288707949afd739294510e4e98b2d496ab11049afe4a2dc3ca4d8a44cb7568b75349bda5731d3a6a64b54525f2525e668933164b111099284ecbcbb98329969294ee8b1914e54e3e54cc1948b153d4d25ea6da58b1d3a692bd2768c8a9276224bc80ca51f23e8cb345191b8889f9489f8cb168a3345bd1c5b95b2f2a73b28ea9845b165e315479dc2459e8e526531915b5a91227c41d4d8a4bd3b113a65a19627e669d23ea3ac441a5e28c8b4fb142c6baa4cc63ad1)))))
(br 96
(br 134
(k 8 12 0x29e4c561afaa7332a6296a9ccd6e55d44938a766853a4d2a14e935fd1c4b54340d6e26d3e40d1350db2286b72ac9f364a193ec5ad85392d5b89952d844e8a7c78bb648bf5283ba7453b156f4999810d2d4dadc81a66ab2069fa3cbc50c9f9796ea98aba88bf12d4e94f2f16e55d7c96d4e6655d494b4459335bcbc4daa6932ca97a7d8a5549330a4bed2ada9c97aec96a5ec5a3d0456916525362749b3d8a749c27502648a752cbd3e4dca4a672f5595f20656e932f12d62c84819362257a24e934b2fd6e15a29d4a64a7c2a9212ff1244cbf40adca7a5e5faac3165a2b64226cada58ad5fa4ea65acb393f332db530794f96f4b15693afe8f29)
(br 149
(k 6 9 0x141424be93b1125e42d1966d344fa42316224844db1676316832d26227d4362a3231613451436b8275393e27cabaf86709584a9c88a6e9f2dcaba995128b4320e5f25)
(k 8 14 0xaaca494b14a1a635125266d3459d9a13e5a9418da4c22e774362d14c78ee50ece216ad5e931548ad28649b15164649da62ad26e49b153e74cb45668a35e86888a1c2cb7a094334e5f2514744ae6aa8aaca55a748932951d33494a82a69094a68ac516aa2ae4a0de45ce8a8889b11e55ab68226e5f2523a4b65256d295b9654fa5e55d54e990d4c859624752d5a8a9ca52525224edb45226bfcb58a47d9a2149523ecd19b2554844c754528f2528f2d112d730a66865b992551632a73a57b4923e2d4bacc54994919277319985acc4ad2e549a389ca52b71029328e53a7d8a25e29e8e8f8a4cbc97dd456da5219493125f6999c76aa54456ca462d4d6118a99b348eb569a18ab7292b115acd15b2f15a5893754d8b2117298c44205339d985a3c665b03)))
(br 152
(br 116
(k 0 0 0x0)
(br 144
(k 6 10 0x514b91474b15b5ae872d25a55b345e8ad6c89bb6452aecb19299b2f172a58ab4bea31d11fb5897af45bad6a3350ad58a9a2a2b1156d99691f26e5cb666b3b)
(br 142
(k 8 12 0x9d1a30b206a48a997a168721a4d6f629c66a1e062fd16ab26a51e0686a4c2b55225f471aaa74e85dcd56a9f12a52cbf548a3c0c5ed756a16ad123f039c8b8b4454a06bd5265a17a932c50b669b44e95106351d1d0e4a486d1d26274bd8597b19b0322d565f16e2c53342cc6254b74bd0b1464cd4e4cd2629e178f3b8bd2669dadcab1372f818559532947d0b458cb1a2b142c64a9d3e7b0855e84ad752d4e8a3c34a4a1a4eaf4d1669434ec6ad2c5eafc81cbc81b355289)
(k 8 11 0x2765d65ecd28a96d245949cd359a96cac12ad9275aa34d5d15a58a5458aa46c8c9364a23d94a9f5acd49c9a22f5592173b968bba770314595ababd3459a296b52d69dc7caba5e29d564fb64978bba294566d1e6b192966c897a768a4beba5665a3651f1a25fcb57a4ac52e562a5455ed74a297e4ed47a5cd5aa40d2b28f3526a3b92f51e074516e3657b4d6694552c6ccd4aed264b1105fcce822a65213a669774129f2920246ea24068294aaed62a2d9152a49636cca466a8a596bb41af9692a45f9561e49d53b341754ed75775b19634d5d54ca42eee62ae0621d27a1b665e2ef4b2c6bf3342ad9a40e8a2ac5dd0db32f19627db32913a4bd9aa293396d068f0d))))
(br 82
(br 134
(br 148
(k 7 9 0x21cbf17e49d944994ebd25ecb196a3a12aeaa432e1216f03146cbaea745f8c54f9375596b54d6e59e8e57547266b5a937726e586825b68f6914168949b094151d5b5b97cb45754f52712429532ac51a972f5694b1972f5269b21)
(k 8 13 0x12b17e2fd6f2d1372deb6bb0b5d9451d6d6e56c96add3ec52a6b0abf3314b84959a291340eee32c84997452829bcb4686c349b485fc269a293094b4c4a1250543b4a93656282590e77033379568b54c9f19a35d4996c048492d29d0e5b9092753ec5ad9493345d9b3b4ab72d0b996843cb4a9c6d76a928aa483bd26ba63ca0ddd5b96a76672f127b496584953ac909929592b284ac369a2a9a2db6956e922d281ab72f16bb3995596d253f0a314a7adcb466c9683472aea692f2b68a15b7796977514b4a92c5b28a9d8496893a299a5853b7753666504ad52561173851262fd7622d8a5853b775368f35))
(br 116
(k 0 0 0x0)
(br 144
(k 8 15 0x54d1b1a61170b292aaddc24d4345a36576135b2525c9292e6db4d62d14948b74090b28d3e29e8f98b8568832cbf9491f5c93256db2ad3443c9b2445721e532c5b68a9c2c6296e29eada68c2d3e8b29252689776294d4a55b2faa885a24b533485a52c5a4cb430b37628d12a6a79a23432daaab49d9555956e5894f4fb16523142db69a9ad6b725aab2a73b8fcd4ac9722eb0baf896ae4ab978b919a892c4c50b985973a9b64a2c7e9a1470b0bfa9c7eee5154b28aacaa74344469a5a4dd6f413329b956a9cbeb725)
(br 136
(k 7 11 0x15329028d7a911469d629493459b4517b4d2da6286cb14a2a6f2f46c5fc7eee34421d3a66b16d22f4952969fa6cd4668591fc9d10e896895b09d68ad44f9554493abd5c8bd5087f334819379aa56a32fd8b2d2e64b57e126bf28aa5a26ba2bf4d95945112a9a495d3666b25)
(k 8 13 0x66d144e4a0ad347b389dafcb72ac9fa9889266932d29a13b29a28790f2cd1566b99ab5196ad96c0c40d491a2cd96a4aa9272b49573664a5a4cd968d9122c5335254b69b2b1479c8d12a6c59684fb153a4946ccb55a3444eb644ed146893e5858a56cb6ee40cd52546c8d92b65a9fa6cd4a394351cc2ae2a9cec5598a5655b2f9689dcb68a314d54b456a5492a5a9f18a6ada6562fc47e93255489d5145192b3468ac510b96a8b4928a54e5e4bd2b94c957a4b49d13b775342751b629b36524aa4955b4a9b470bd56953928d11469f62ca66b09)))))
(br 68
(br 173
(k 8 11 0x51d2f3149298142e5b1914b92c4496a8a929732b4c5849d3531b266925516128891154d246a98a584bd2cec5889d217a66cb6aa12a62c4462c24e9a2b445f953978d9a09d252497c94a6a17553a65a25f553a497c955a20449a7c5ba64a31729bc94459464dca34fd158a5149b96f5366c844868a276a093b88adc88d1e5b0313355841b15332a292d7c62a6f6b5b896adc96a677718b674dea62ce66cb68e13a8717645adc6b91618b6b438f6a317662a6e9f09f5d909a3a9c5186cc9e862de66a9aae5e10e325374f8c953cbc97aac314c94f95644d27532062caa4d755231642266a92b4bd3165a5953ab717596d1e530d)
(br 166
(k 8 13 0x11a50a3b25252a29292e5456292f4ac6492c4494aa284925889d35321218b1d4965a51d9b4924a6c881aa9d2154e92172556853c7cd96692f0adaad4ca891192ae4a191b92d149695328e932962c84968cd5157a3653e3352a2dc92ab4cd809454964288cac2763a232b76a8b7464a3c75216682563ab723a51a4c3ba7d8b030c5a3a66524b0ccd0128b47266a1b665e4dc56c245ec844298a9d9486ad44a2cccb28bbadea2a2b16830d)
(k 8 14 0x4a45ec4488897c64e9b28e9ba9194a6aa484909d285569212159a4bd032530927685985556532125e5197f113a58a0b168c245ea57116acb44a555628446aa74d4cbc929aad757a5444dd0a88af46b92aa9a48cd3549493ec581c74a79d244519ae909222c5335a218abd336924ec62c645e93762c26562b51912d568b762c751181d14b2a9215b4552602464b0a92b7326662b32d524b0d168e256b728b2f1535aea2bb2cb3325e96d1c9693757ca4cbeca4dea2a3b16824cca9d44baa5e9bd1e3a22c81972a926ea10916a8b742ab451ed651d3797947baaf450a7451a5e438832e53e4852d49b16530d)))
(br 61
(k 8 14 0x1b29a9195ca924b521aa9292a690ac4a993e9314ed9929d2bd29247e32909194865a4663a14e6caf48c9b2951929f929d2b52664b42dd2b2b809212f4a992f53a55b2cd23e8c93e575195e85ba86063645397f0195b54958a12765e29c9d94864a7666206ab54c95aa7291565ccbdb30d0a4c650a464ea3468a28b19aa9d21624bece3469281c04a4a07191a3213a56a216979d3210d9979d25cd2f3a69214f2f3a6ba24cd9a9af64a216c79dc4de5e74d9c68a43532430366888d4c59e52d12528cc0daa2c33317a558a92756f290ab2dd3a6c93353cbe1b5b)
(k 8 14 0xbf13a6ac7c51d56d91196cc24366332516f111aa62c046a8b14456a4a49c95b2d10e5bc651162a7c5a92f5158a4a494c251d4464a748508b762cb46cc94cda49452c4a5ca49793ed917e58c7c36563091754fc466a494e9a9af4588ad9b32d1268edb4e92ca5d92f6cc955a4b44fb64b15a89342c8db64b166896a0464922519364a5628b25456e8a172b796a7d8b2125a2e58a4bd0b5e89d3152a3650b4f92d55c43a5462a7e0227cab8892511fa2b14cd90cac27d8a5594718a9f19aab28e51652b78c8c588862ca642252ad8ec0c5f893142bb122c5a28b294994b16422ac4aa7d5315a5f957290b94f8ad54d572f6c929525412544bd925cd15091965cb653b0d)))))))
(br 116
(k 0 0 0x0)
(br 113
(k 0 0 0x0)
(br 118
(br 145
(br 144
(br 164
(k 7 13 0x29c64b5c9599a96a8461b7461ab48e9866b9474b59ac52764ed9a6193b6b9871277789a3c5f98a56d2631546295663252728ec161ca451d16ad961a5c34629864ed9a2b6d3187514b5524ec49e7622ebe8ba046ba3d6240c5a95ad330d9212953b4cc32cd834523a2348e916b15193b52d661669361b1c609925a8c98e8b115b42b25ae2847f2bf0b51d8630cd90a1938a1a2b054aab)
(br 134
(k 5 6 0xc1324a0ae656d7354a4c2ae7ad92822aca39394a50586a1)
(k 8 14 0x324c314655a3c40d8263a9c63956366f2bf09958952b328615743538a5334c3478d90d955b24b12d4c36b855a8ab136466a9454986b559a24334c318eb5548ab6c89330c4b5ae47aad9231c64a449c91ec3186a558a546ba76598c328f2da189f24e26958d328c35d52b3a7b74b7986183454eebe2968e4ee963353b1a6d749eb642c51da73b1526bcb6864ec4595293898b35ac325275b2774b42c6991d59c6e9e29496a8cc395b149d9296b93b618c351cafb5e86192d795887186d70b549a9c64a5e2624ca30f2c32374327624edb1314f2b628c314659c4c519874f4adbaa118618ec328eb32ae7635d3b509b230d032ca93166618c3648c3548c360ceca1966d99e8931a653cec4990e5392e8b899291662dced0b1671b2da5094335e7aaba793b28450b0c50a9656ad)))
(br 148
(k 8 14 0x4ec21e2631495ab6a16689f2949e99287538cd06b3daa57ed31924f4bd54a06284bd08b5f8bd4fb245eaa6269312254853cf4a7a7749364339b2a111a4ed26a96693d6b8d9284a9528cd3048999a7b29e89a7d72b32ee568a99e93b2f6961929e87d56a1c9ea464e31cc11b33d414bf529511828729e792826092d24ec13592d3050e4ed4f3ccf453c765e912bf5caac2a676a58b95253d2d6b49574f2775f0d6b7d2cb5e1c4e94b4f552d7439492934b53e4e4ec5690f4b3358e4eca7a76bf2774ba3b0c6ba4e3356b4acab1ae619e4a49ae618bf89d44a6ac255cb4439868b5494522a791323790e3353e55cb48aa26435135490348d44a4a4e1de268b0f6508c345a7572a3)
(br 156
(k 7 12 0x1573d49455d7c2e6922e67b5b52c9293d8892566db4a195f50c9298b4923f75588ab50d7e668a8ae4649177b46ca19b2ab9ec7458986a48d76286bc94a4c7592222a3b0d8213ab11171d060d6e7a56e93115cd14b08ada1991a4861cacbf888d7828b996cec6195622cc328c96aae924b67b27)
(br 160
(k 8 14 0x14905ea54f22f512913123ca92a124a22562574c59e927a597ea91562acb1c2975a98c32ae565d63e4b48eaa4618d755ad67a2c75da4ae42a49524aad2d492a4ebd29e8a9518e8b0cf65ab91155ca3abf558b942d161aeab2b45fa85262f4cd0dec725a971562844e4fa9d4759b646688f51d862945597eb9888b949ca2afc92b365a19b492e62a2e4a5b0e1ac1156b098a2ae922d57209555b5ccd1ae63b0e4a60c61cec4a9724f57eab8e94b44e1ac9)
(k 8 13 0xb935d1314f55a27252272d1725fa26172ab9ec74b9ac25a68a1625fa97459299b172a5d149392dadd1c2e566354b1559515bc58d1d873ba78559873b52e562448daa2a9364315522acb39d8d98ea942ad324ecab6c851a54599566ca2552d715523d1f0f25a85354b5d561bcab0f64f9ac5496a952c5664ac6ba8a9111696aa46bad546b914544858a8a91156a6ad4c15c8b3302b954b0e7b111ae28cd730e9e5d4bf52e8a56cab2b7459384ea0a514b9baac42ad4a61972bf1874b9d8a934cc10f230d837515261d4454d767a12d50a1c335428f2969f11e1ed3e4ed4ed312d436b644e76277133d8d785a4c438a724cc3899135ca2c4294b92a5a27486a5a8731d4761a4e2fd3d8e972ab648a7276276bf89a4cc08b18e94a49d2d47572ab24a8a8cd8eacdb349)))))
(br 157
(br 89
(br 85
(k 7 10 0x3549b94b294b46397f1d0a13f8b117dae066dd9fe2e4754ed31b28c901426b2305199086b486961b25cdd45c9826d23e3594e991b25cc767a47480a32631659ea86a7e045c9af5523d631b2ee588de1bc7f2192935a8e0866f6b92942458c658ec3)
(br 61
(br 164
(k 6 12 0x5952119590a02a541490983451b3351335b8a8ca521639296b9218bdfc5c8a1948b130642596337516ea39055d947698d381c4488a2e8c88190d344066a4868aaaa0b39)
(k 8 15 0x11f2ec46a9c4dd865e90152914669ae53a4cbb8ce8b8d9275ae5f236444c19ea32c72429ba3251ca745cb0cb466c6c6ac648a51c9c99cd72f8bb63e2c84a522134f4e5ba42529aa86f4a49bcb572294305728d374d39e8aaac450b349a92ab98c92929edd1b23654355122295b2589833d19a275431913a244c1469096e91950ae42b751296e8c13667a356022351f5c9138c86b45c5291c89adca3a2e67142d729c8a1bc405866729d2646c66ae48da533d1265dc658e6d1825e97e5385cb5ca399c8f29cbfbe90317ad72f858aed8e31cbb49a64549629ba3e12295aa847aa495122549b27d18e5fa267a07d5daaa47ac4cd8c8899bc5899a8d5cc742e6028c91d46480a53b713b175b8c7c658e364b4c668f33))
(br 97
(k 7 14 0x1474cc2198e9315a8f122338673f87f3996c508472444eb5c673f8a935c27b1c5099d266b06f4ea52245724a4bbc7c32923472de6e5bcc5a9f470d737338b519433a445cd058e194816ba6c5c8e62a52917235e0ca093a948e632c7c5ca5347378bae0c930e7472798310c3586f3fcdc90a5248519c29ba50e9b472386b0df3717f47338589bc465628d4158e2a490a85ae8b)
(k 8 14 0x53da3346a7a6c09b774dd2e504a545866dd45c9b4994dc7c303bb4b8b930536255176f14f46942a709b22e522e65a8ec0c1b51625c8d13a6aa2c94a3383358912ee9725260a2c4a5729b8f8732a290ddc506528cd5eb62854f131191b313d3866cb42d8d71bdb8b919bb731d47399291ae60e6460db446a448d98f414dccc4da3a302d31aebb23d1a664d3588bb5e8d32c54a1228d11e9911a4e92e4d91eb10d95d936a5319011019e8d699c6d6f1725a29ec78e84893652b1c4a52252b14bd1625486745cde4056a425014a52e50b363618a2331b668c5336ae9723645adc8cb5c4696aa789880b344e97ad70b124632c72a66ca331799881119329bc949fc379af170b137b1d7693))))
(br 173
(br 93
(k 7 11 0x242d72e45887344d6e0c727a6c91253130a1bbc2526dd121398d3365568b977364b10ee639cc90d94b52ef4f49a943791e4cd6e175338bb0493972528d91725de4e53a993751c4664e91294d769937232c745c91242d71baa5498d92dc949ae5bddcbba83578991945e667b)
(k 8 15 0x18e829cc5696e538b7b18b731cbfa1a2c5fb3ea9ac64b5192df4328a5fd8f93dba2e486ae932522fca752894adc9ecb44a58a53a95165e4a12ee9bcb4aaa6eabcac9b97eabca537032be3549d4656e17594adca996b94afeee4b55116e5fc84b0a5319ab82b652b72aea7096b556e5dd7e934595516b94ddc4b444ca56f574dc4c2d852a2cd70c945d1d4e0377716294c9cb0d1d364851926c439622857e5388f29d092ee4f2fc762c5362c516891aedd24245a952633452a32bd0a5609372049d58a6c4a50e2864e295559b8a1ab8a1a3afcf6d32b245d2d58d2651c84c84dbcb686a992755c9ba4f539586b90e8905e7b08f2b8892850e49d4ec109b35d126094ab52924a5199eaf5a6ab))
(br 166
(br 85
(k 8 12 0x4855519260c04849a7191828ca844b586b90d669a064f49ea02a529e5cb068628521192889730146490a8681cf4dbb72a66b9a64653d2e5121a69b30cb9609214054a49c44a6ec315a50a9458942d711f61a86b92b8c1137191ae52c04b0a8484ae4dba10a7c45432a76d5c85cc4484d0495ce6aa5551f1b321212448c35cc467a2ab63136d31722d512c38cdd429c7b4d8d924cd36b9012fc90cad4a5ca6493a424851f23293a42c34d87323e90b0cd64650148656424b5c868749)
(br 97
(k 7 12 0x26a4f657011524e89eb04b52e5360d6892929b2fe4e5445ab0458aa73916eabd7657112ea5154b9b8b9285415b9595d68e224ad639551733d2eaacd264f092eaaa8b9a78dd55612326829c854b36032d2da3167a314a3a3ec24ad4327254b168a294c16a8c12874963c845c8a12e4ae6e8a15951215cd5db8669425c9ec5894289ba9552ea893769319)
(k 8 13 0x2fc6292163b5c3c98a25c7baab341b3436394e5fa9503054a8ab719258a9cbf908a12fe12236b72826aa9cbf8cc4c2e58e18a73b19094997f51d6fa1890a12b72eebf8991381a2c5cd8e4ad2da9844b1d269996307353d4c5b98e934ce3618f2d8188ca3eb70b95ba9e269b1925e8a15b94f68c8ddcc96a6c9e97f2ba994f2a71708b529216bade862952d999572caa0a9cd72ee4eac2a9a8ab7898d744c29a267b14258a26dd2426c8b12861280a9526bb212459363744491ecd35ca52424de1343162339ae53a6d2623d431aa4e92ba2afca3962485aa44e82a709d58a6d0e334424d7b9a26bb142aaafc26650b35622c5825fa6cf6d3)))
(br 82
(br 96
(k 7 12 0x5843ea226ccf488d254117250cb45698b210f64cd134d8a16191328661c8456c14bba83552028f98aa1cf4637b1422fe023665a142d313650b0e436527a186b9404adaa98a2ed3334cc350947a1d3c5c942b5)
(br 187
(k 8 13 0x2434917669cf42ee7baf223372aa24daf4f16f1f11e8d91b8feec5f8d75d89361a0617f0b27a1df06bb40c3f916c311e8c22c5fa9f2147d865548b8183dafda617e8fb0cd311e2c948ad51cb214dae2c4fa30d1e127214048dd3c61a3737508d734e3e9b0c749a364f52d2c2a8c858653d2d2429e9cc2fe5a8dd4c968c5908a14b57e935d96146c44c449ea92a7a3f2169dcc618bb1424db6461ae45baa6522845bc6c6bd848f3564313)
(br 110
(k 7 11 0x26424ee27113351292812c2a2a3a91284aa8919ead230d724dd3d13250cb6b224cc327493ad693112225d63a2ee5ad91864894258488a44b125aa1b48932ddb224cd5549753554511f611866391f6dac8a1aec50b4d03142c3a4c84234f6699362ed262fc4592b3ca858729)
(br 180
(k 8 15 0x2530315a99aecb0a7aa7b0c10b7f9e921a495512669b5e9e5d51b9b8c38f849aec49956c340f4623cb9216c51871fdd94c5d9558191f17245adcc72aab6cdd862b54f69949585371a74f11e2c449b222501186a16692d2657236463c855a9b0e6485264851626e364051d1631112db093dbac85864451b4749ecb450c85764dd61444a4a7a4f6c32169dcca4a7a80a0a2c3099688dac4cd3542858630d56285768dab64343176629292129b252bb253b75b893163216b90936456c86af13)
(k 8 12 0x16146cba8ab116891e5434918aa90c3628c32a4b55c96d2bb3dac879112a2ac4b92a2a9a4c446688fa48b123c50d12cd9e893d54bd186cd508c712244c44619237517654d858a26c930c24288b3ca2449d86a118662ac230eaa91568c522250b0d73092a2a0896b34c58492d5c8c324d5249cad20b614456ba4c04ac943b08ada49439e97515b415263a2aaad21561848acd542e5573d8893d2676196b6415a8b619a6314a107b6191f222dd375bc63d7c5cd1ce64dd47136484dfa71725554280e34c5986bd28f59bd8b91a6c51b25ea84559a6d7a788b1865344c84a8b2b26d1329)))))
(br 96
(br 93
(k 6 11 0x1f4a126c849172dd365cd4c2a77f8ba6ea389193973432520af219b857a38a126c82a728f1fe4e2856ec3136a395593ccc2e4a129cf6252a13156f13)
(k 8 13 0xa11ec58a4ea72660fa47c84a3ca451d6e53cb60613a47a1c329427b698b710ed38d9771422763eb789a6c2fe8626e0621cd56988fade268b11e2c4876988fa99694f4870c691a191746c538c75327a5091e42ca79596f29e5296c0c3f90e53b4d3615a47a448726c4394f2b9395523c5ee522fe5b0327b435caac898b537480e2c5925b552920dcb780c7c408ce5b8894858e7d4d9011121a602b120a9081d50a899eaad1e47d29136792ab4b11e9995654cf494aaf135c92726b0127a9595593c2421d122169f2923e47943b4975939759ec855a293292431f129359294d913485491e4f6b71165bd5c90a53470cd484924ad2923e79cd9211e4fb370653588b26c872425aa3e3e4a68e99c9d42c3))
(br 75
(k 7 13 0x2124b7024d0d66329e8f9e48baaf550d65d45feb49a35ca13c8bfaaddc8ea4247e12dd0d63ec0c46edeaf95f6dd6e6b955276ae17ab76e828652334bd8d93ab7084a86524eafeef1317e58cc62aab7398b7998b74ce3612c63a1cbbade06266b789a6c1356e1ccc60ca53dcd2629c9b8d8b98181cd6e21c9d5fa4e268b11fa993d1cc938d9218192d58c64c6c5692d5cc0ed2ab)
(br 68
(k 8 16 0x35cb9172364b9a1a2cb1aa6466669b1168488ccb7025d505314d53c8853151e9306b2434355842b25371b2425161215709318b9149baa1488b5450b149ec14f21732d58d09c09092931d18b21466d608b58a14d53150547891274a2aac62916a918aa2a84a2a6e52c317e8488f618c1aacbf29c618ef1605b6497aab29ca615a8b0ee508c5548d756a4c96a42bf29ee616301292a2c249bc86862144aac536d3175619614f65228b4953e3a4dd4396c0c509162853650ca1db89b1dc4da3e28526b7bb894b0dae0bf498b94de9cd753894a42c318a5865a84a4eaf13142488912c4a1478a74250330c5ac4d261cc9317227491568955890550b0c61c0d16284b12fc2c5869329da62e41ed8f7923669b5c61962549f463a3c61a8536dd)
(k 8 12 0x28a9122258a749487395a84284b14e9ec4890a1cd428f0b153b4c272912a4898e62551395a843252a4cd62426269d3d8ad2c4a127a8cc2ca489da1c5c509527b478b09ccb714214ea67b53aec2b4a7398432fe8622e5bd0d762a43eade2624442922ad12a4eac4969379589ac852956a858630c50962bb162a76989bb0e068b242a79a62c57634c6caec589f458a3687242918e8c712254a9cbf122d31222a73750aee122749123256ac42d642a1618bf1215db5c3e962508a9275ae10daf1ef6e4843ed44a8d4eeeb709d6b8a14b454c856e2ec9d3bd5e26931262d58681a264dd2d525032f733c5849b1c31a671b2329d17661a05ae4444eca485b645c97e445866b35eaa2744893abb256a70f24eac463aa4fa51c58c6482d242e96234cd95acf51347921414699873718696d3d2b1335bc4d429b))))))))
(br 163
(br 153
(k 7 13 0x25a5097aa6b0c58632a30cd598c14e4aca9e5fdd49497f4d61866a85a662e167b14924e7b619012c71951949465a76b119669492857259d2921480a322fccd94a84a0a9b2d6194f33b9b2528edee0627d6b0ce439eda657c80d8d4f18566e2c5359b7b59a6c4a68a49561466b293d2c6c959292c9162c1618a15264e13ed9253492eaa1cb572bb)
(br 105
(k 7 9 0x16326c21d36adad6cd51458c742fc8bb5ab624ec35d93710e53f26c3272a492d6a8c1c5c9d1d55d0c199095d84719cbbcf4f64a4330ea94d9d3606794a6cacaed8642440866378f69b8b9272b69e95cc5c5c9ea9d5753)
(br 129
(k 7 12 0xa0cb49ca7a27b7b2eb4b94d641577b15b6b90a5b4f177454b3955bda96456b7292232dac89eab72da7ae4a6963a5ad650529529294b573452425355b9688329a9b14b4dd654594b346550e4cabe374b9a3f9b4d8c327294a6ef6272b925a94a249eacc56972a5558a7ad3394a6d71d)
(k 8 15 0x33466b1c6a98a8b2ec5b89ea95768318e47516425561ac639728b19266a6ce625b09474cd41d8cb5b164e6b656d3d4d72629280cb45863e96a3b3d4d6c6a30919e8a19692124296da5124f444541c293dbb8a1c9c945ad0e615565ec7c4399a2f67b2d6085ecf4ab93d5ecb54a25a7d24a8f24a96a85558a94b2932d21335292a7ce490a4b3da6b0c9691f1cd32b89258b92d1ba9ac24adce5464f54f5d9454248ac755753212909632e5164b51d25ab9559091734f5d8bd5349cdac566e2a6a2c6491fb4a2a53d6ba6aac90a2abb2e25ea9a53521b59092cac1212a52431524264d35562b5615d89c5eab252493c25564b577932f680acd8743))))
(br 139
(br 153
(k 7 10 0x464a510e5291949850b34509ed3ed323a5c9298d8bf3045293e431825f129609627b69a6c80a8c8a8bfa292d28d7252575544d32a29d142c1939392963abb232334b9c58e62ed5b6bac619b490b994a32a124d36b3)
(br 149
(k 7 10 0xb72fc3f9091fd3ed30631eea6a18d70f73d172952fce620c4e52a12a6358d4e4ebb19a35cb7c6c5faeea635d1bb1852a7c8769a6ca697e304bf319062c5a6294d716c5dd5ea642458c5484a9686ab0fe859768a86baed4a1aaab2eeb6a3)
(k 8 14 0x1732eea328b631826c94592a7a2e4c19cd0c6bac62aca54194551d2ca4a7a2d31d9c9494265b5300bc589ea7d6642527418b335d6b5ecf626e3deac1df56932536f0ee9693d37aed364b53714b3d558598c549a2c93a42bb0d63f94d49aae86d32e66c9512c57a2ec3facdae5ce3a325365146b9e45da3a95126b15285e89158acd722c69b6684952a66ce54533e5991129447566b9336ee162bb2ac3facdae183114dcf6a6137531362edae8315650886254c53f87b358d75dace96176d90c19aa845994a66a4c59af686484d9a4c5e89b49849dde433d0ab364bd9eca42e4cd9ecb6b71b)))
(br 175
(br 85
(k 7 11 0x356b58ae1ad0e3249aa5ab94bc0c3171d9ca424e54592c2cc99a6b1aa6516b71b162a99865c8c31733d3054a4f4a318e6b8d756796c32c6a7ae69a2c49095958b0c4e6b2b98a894b5d531536ba8eb72b2729094f514b9819638d94d30e574b2724258253cb98a89ec854a4842858309242c3256b9a094530d152ce6a242d732659b0cb927b09a68b34563b43)
(br 97
(k 8 13 0xa59aca1a2c9323c4993320c9b3790b4ad1ed72a65352995a864a6664ad0335d57a5adc95933498bb5eb1c4761642e56a792b99967a5a1c89ac64a6ae454a53074d6b94d45447973032b2bd6385baec6bcaea618f2b2ce9cc2e9e11ec71016bacf0b2e6b3dae66605492f4c5d9c4f96f57a590c94a324256752496c848098ebba1aa63076b252bba792946490d9494d24bd25357a5e4c4d95321e9e485292536f10f0342e977709d31cd718e6bdee664588990cab903949ac8ccce96b3)
(br 133
(k 7 15 0x2822f484962871cd63a194523363998c92f48cb1d2e4956324264d0c9cc6d4e19a8ed3cabd8d3e931024cd4b6392b22431a5d926089ea73031cc63ccd729b18e35d035ca3615a58b1c96d6e8650e968b1628493d4ce3a5c93d2e4ac9726da69214b484cacb3ccd4a50d3312ab98a982bb19a50e3a25c90a5b4525ac733437656bd84884cac84a872d4cd72a3)
(br 169
(k 7 11 0x4dcad1b137132b626e56334b18de1c0869b2ee2634e3610d2f7730646ca5c4d4e4bd9c9585347d94c4d7757066a971b12d526b7134d84d8e71b4cd6644d465246c942a493dabca4a78a6c4c4eadcaca092a58a971b4cd76b72ee4a45bc4cbdccd361096b8d93b86d4556f134cd7616e6cca5092129523a84ac4949124a54a4b8d959b363693)
(k 8 12 0x18d6b2568aa9d332535b2664a46ca3333ad9169326656d4d25d925e55566894d6d3360a6c898cda6e66a185ca2c89a0ca2a669ba5c0c9486b50c56e534b899015057b3366bd6c6bd2e66b3292ad957a59494e943a28273075b95850653135151d99aecad9212d26da692d4a5123148d4b91352c53d8c8e9433319a934d9094846d212c118284921a2a3aa55d89b0e79b1b28898c4da4d671b1422d6a74d8b0ca4499372dad87d29cb75d96b26e0625b5b2aebba1816d4eb315b608a166a6c899459296f56d59516530319b94aee961a6a70a7a08a796a4c5baec39b0e44ecf432ca34e72334b9969132ce535b2cf4b8d9091aca4a26222c1849762e55b4da9c4dadccba5c948a5ca62757958bb19a9b1765ad37a720626d6640c89acd2f970c14d894c4d2e252d343d9e669f)))))
(br 169
(br 85
(k 8 13 0x4dc9e83b9bd654f514a79459498b26e5ab91625a4a5a7c746ba2a47e4e638b981d0c55561968d99a9779e85f25ad7a1925a584bc746cc969f0b2864b53d53c96d0dae26cc156cadcf4b12566e08f8fab689182506864e6b6ad53c9b939a723a9f18258a7a5753b4c80a2247e122f4d95ca3a50c649b247e128e8d75ccf49cd2cf229ad927b1117a446729ac251d05f3992eb94a8a2c4431e7b09474b958c6cac9862e67a49cc35897e4f5091b30b2aa107094a9465fd049bca4c15284b6c6d70b74f14b60e2292c9d45a68d926ec32521fd7e519394a962b98a86bc254f1ae84cdc9c8a3a6c9eb72b)
(br 133
(k 7 13 0x14ecd111b689ecae1235eb24268a3763a4945367ad70aea72de9ebb0bba9b013659a529254b46cd3c6cccdae29b1f4e5350b78fcb6129322a84a025dc6b97284adc14d6e5d9bc6098cad9d6e24ad1d45452983a727a99dc5324ce0a1b2d72029cb34b925b09a6a6c2759a5c9452e62229eb99c8539cc4bae48f28637656c71222de56bd23e95b3612a3)
(br 91
(k 8 14 0x252a0929ab8cd9b89bb0c6ca6eb39996b55c64a4cd7a9c526525365b5b89a6c26e3e5044f526556932914994a6c8f915a4a6b6b175968b58c15869329c3d6e2662cb32b337999eca2a5229b5714daba9e2699d2c69d360f76f129d394dabc7c1ef4f3361caca59a70e7778f8b1538cdad8a79ae831cc5619b4f2d87344c538bc44a7b1f4ccf64442f28244e5242a224055596a9c8984cca70f5b29a42545193136ef4e1cd13bbc7cd3ccd364a4a69b21238f27a326837717b8794c4c8e98e66a6d271b15753c1cd4a60c25451baada9ad79586ea3a476b242696791ba9523ab18d8c3474a7a02d74de66304c91826cd043057a4d5b2284c5968c15369226cadabca626bb)
(br 79
(k 8 13 0x1222259ad30eea32cc4ba5a2cece93c4c3b91d4266e4769e30d1da18495834125b0930aa7a7b2989882c9ca7a3b3799aecab946598b7b0c4a4a789acca32d9614cd774b15b0cab9864d6d132715b938953bd3da6474b597727998cd0a15d94b59b04938ee49b26267b23a3b95b1de6e20abb0e6a72924169b5b93894ab73726f4b8192d1591bb34b947494a5b6729261c9e664a55b12d60894b052dab9dc94926252775dab72721a64a9e269b28a848cdd394d939099b8cd5beae29e262558718216311a6c9caca8b5712a588735c89584cdd76304c1d34c1a9b371595dd5d872b0e6598d94d8b31cc9b44f4e34d1319a9bbb8b344c64a6ca7a52445294da9ece2856719a2f55bbbacd2f1b)
(k 8 13 0x23e895854f2fc9394f49e677b2264a52731cd78f860ca4b3e3ca483759e6e5ee4e6b9be669b0954f66ea792724ec124f4d4568628294c9c5058294d5e261823f63e66bb20284909949494dd35147296e94111ebd26f29609374e5298a8c93065fc4493b5c93b1d371af57a6cac8494935d579489b4a6064a4d72024dc9e66374c124f4d95d2ca7853ca62669e661dda65cd331b293c4ed60e6671dca723f0307e35cdf330ee53c4d3637f270bd509625f9ec37a6c5dd9b032ccb3977326525de4f13ad9492ee4f4bf2b8ef372ef4f202425874324e948a0b65ae14a54ca509324ef13202544956cccd764244259ab31095d9dc8e8a54db1c898cd2ba9c8491359a5e3693)))))
(br 133
(br 153
(k 7 12 0x19313652a3a7b021dbeb28e98fa28c5316431ee9fb71865ca3a52555a2e9c3054db18a32c6aaa6f1e283452aa47d64a6d8edec70a129526294b9518b9335369719726ec630ca4a4c80a6ede4648ea4c21a6e9ed7142969652f450da5158c915a488ea4c5ca6cbb6c9693068367)
(br 165
(k 6 9 0x14328abba9a173092c74d8fcf458cc7a094150dae5059a1834d29a5593f59a2c946a8a38c8c33564a50d658dcd42ca9d25ed223ec360ab647e9b39)
(br 167
(k 7 11 0xc318b45186294c355890b5464a3aaba1911103a0aa4c95268b252122acb9a0843b0e9222b655368b2b2d24557218b03518a4a6c669ae9329abbb99112e45cad2891128ad34c1618c1a1ce48c9b252519286d95c9772e52e46549365ba15719186d55848cae69a286b9242a4b0d833511d5d8b749a86b193946d5624365a29115c85b97e52a4ca1aacc317252a8dab3d)
(br 161
(k 8 12 0x1216e8d9529cc8ea128719fa2852d1796c9b0c8ea1228bb31478b398b7ebd93619654d42e516c119b152bab18b1df6fe426df4de3b1cada9a4993d56d5646c4e6b37d62efe485492826ea9455c5496d6f1e4d46cc5490d34a6b96adedc4d5ba8a909a6f5eded715da0921565ba50559528a12aad926ab98a9451875960861a8363243452435926a9ec269a28b4d2c741566b78717e5390631d16534c16192d425464b51d5591514196e4484d9460ad431d86474b955a24de28c6eb0c9ad8c6ea4aadb5f1e213630c16190951956874fd9cad9452ec5caadae2dcacaec5ca3a6baaf16294dd212306b2571bab7618b762db326b9b14196a4a8ee3ec757)
(k 8 12 0x2426094a8aa9ac314e8321261e8aa308b1bc87bf935b7915282a6dfc6edbf4e1368ae3ca4a2b6f6b93551462d04a6cf70e0c751d253d21345504bfa8b4dcbd8c8196e2ee8b142559734595c45add8630cb75ed6b498c5292a0e2d6b5186acd451a6b45222a49195bcf6c62e435d16535377322a5e9592de9ac3186a329a66945526b25654d9e915295476395d5c6b9722434d5668aa48c540e821cc9b40ca39c8b8b5cabd8d032aeab2b235ccd39a6c66b3e63d57b1a8e564f4a0aac64ac69b2825053d66a4e375b)))))
(br 181
(br 85
(k 7 12 0xabac6172b4ce535a7c0c8a9399b860b0ca556e925653751652484d3292c11af5ba0927272b92b28497ec19a8a52329b89b63b0c938bb9b91551ae4b1ab2698b946546d7a6cac8e94123ea51768fa434d18315618b2c9d1d698c153657431428897a4dec64dd0656c5ea95271b)
(br 91
(k 8 13 0x99c64aba925e8a98fca4949a7999162534f2a248cccf6931424ce1a4a53a4cd724a51d47d2b21b33d3894c7c769b157948a8983290f735a794917260c7c8fa924a7269b32f4b2928c88cd651d8f91d9b9ee6648494a1428e824a666a125258e9b1f959af2438729a58f5f37a1b0c9494d4a69e9986cc4c9bd8c8fccc6c9ba47512934dc6c58ca330e5628a83a588fc4d5732f4b14d255872b3d92923f4b50c5c986b1cad17031265652113aa395921a195920b4547666bb)
(k 8 14 0x14d51493a83572caaba8a5dd659a887486934f10d4e490cd69f032922862a4a69a2c36760894a1c8c97f27292c717aa4a325fcdcf64a56f293a707f8f23e59d828716794a6e9f4d9735257733342a4a6a28aa1949412bb293754a243412b2aaca480cd5824dd59173351ae51542abca62a55d1f33ebb17e9b91126dae49d8e3f11e60d4556576272224a521639ae2bb599befc4464e2c71f639876ba1c485aab0979a2e3c4864e6beae60e6e9fa6cac94a6a65eae1ad1f0f935b7887819292954d24ec199d2c9ca4263d6923e90b045ec56824545097ac19a9834563a4049bc249ac869b43)))
(br 97
(k 8 13 0x4168a226b33712da0d0c99a9e50d177b129ab87fa788ad651d243352434d25a60d06864a51999aec1bcc79ba9e5352d25b0129b0926e6b98ec793e3050f41a1aacb8973ac9379e94f14253f0ac1a08dd28284b066a5654f94888cdc4b6434326e6b9a728cc735d0e605115b9272dd3f4f2ea47e024f56188d8e9b2b2524a7161bc35a7ca2909a1aae4e4ad3325299a848ca6a852f5ae4cd292ca85253032f45348395c458e40d3314d40d163d9562ed33cb9bc88a52b7252a6ae69f9b890d0eaf4b30660f36586f662eae0bab1e829ca437ba79935ec26e4f57094d26f60a994add774f899350c760d054d0f245c84aa889306b3291425e94d4a56e285ae414a497aabca7560af35df8bd2857627b25b7c4e9777)
(k 7 10 0x17b2b2a2d6c96a522da9b66a8b37272a292966d2c4589d4d894d24ccd06b624c94a6ca09415ee52bb25a2cc932929b14abb94d6e9e484ab8572ef6629abad6cbb3dca494cd697130d660d06498a0c7ca55989b0863591d49acc24d7773166968d93579ba0c4e9e2522e55613ccd5ccf6b324cb0893a68a8ca45ccb68313ad9292b69492155acc5d8a555a0e971b))))))))))
(k 0 0 0x0))))),
    (br 116
(k 0 0 0x0)
(br 112
(br 91
(br 169
(br 144
(k 7 14 0x26aa0d6cbaa873d2c48daec68975868bab5cbdd567a5ed698eca4b290d5eeb61169c935526f6931fd832fe9cd6e524a53b588bdb15774f2aa3065a8e91db290da897b176a5b05239ecdc435035ecb111d86aeea24767b571256489eca6aa4d4c94ed29568ad205771f)
(k 8 14 0x15d4f4aeaa23365f0d2d2a8a6255e5f112baa6a5e535652cb514f6ae55c62da63f1d152888b340480d3c8ecbc88a63370c59790da7e34fe4dc59e7c4466e8fc0c8e8da56e9e8fa2c8eaec2ce3a3362363b48971a24a5531d29e9bc456a2e485595512830d0cd54c048097711abcb4c6a7a8f90147d512528f9b6d235cd128491a5e1a2a52b652832c666982973f8c54453b2530147c496c73d18a86a4b5148862cb497cf6af092824d45494b3d8894d13dcb95d1f202c3951b39fc96d6c9894abb9789aa635156c9295d1fe3b29af8b2cb48eca49696328b124b53f3da7c6c6693a164a7808cd848b38e9762cac51673dab92d166a0c044f5aa66c4494c766e4a48e9673d29288d6e9f39))
(br 145
(k 7 13 0x13d26a94850cf64e2e5353467227b0d2e52990dec86886cb52113b511a290cf5764b4526435f25b4f949098f90542468ce521bd90948494a3e28576931ef467721a4d67247486929368ffb7968c52f458d445261b29938a72ec96ca462a52b990a2c90886b16a2435379e909354a4cb63e2b5634e652b3)
(br 157
(k 8 13 0x12557ca72af0123a9cc7c426ca809030aed3d3c5a9a660d7c689525ed5e6615260ccd2d9e9498fb5429e3a4e4d59993d97933af93940e924f5095e95b166d5143610b32966684d7c8ea0b1f9aa7455606aea9256d09182adc8460a4333af8ada6659cd44758a3151d5698d9ec849ca3b5d5269e5463f291353066614f0334456e6b4f55e5a474aea934f13b1f55e722aec547d2990ae4a88c547e122ce599fc40606598b5e9a4c68e0c28e06a79689ab1494d943165b5147c6096bb8cf64337)
(br 181
(br 143
(k 6 8 0x2af0325b492369bcd4968919a92da4c0481a7aa4c244c569a5aae3456955e5a354c2b4459973494d6731d27a315379a8c54b65321)
(k 8 13 0x11d26e4ded29724e9bacc81a9486d344b61a60e925054921b5759939524434fe28e5b4125b35529414b69a4dd5798c0435a4e4869e2cca525ecd1926ba3ac520690a9e1a46d272af392332d6a95d166a7d2493cd484aba939414165b0d4e8774e43bd5c47692aba4c80a84bd2032d11d62a6b219bcf4939274061a3157249ec20f983106a7a4e7f29e93a4e364bca7c5d449384b60290c9c96aa34f9a85465a9cd3c80a7357a096917b270c5868a32ce032d26aa4ce65f5b232ae92d9a8d71ecb492251a7e1a4f64249d2111b5e87f81a934b20743af85058b86cb486a843fa3b03146bd25b499788965ca49067f25a60a4d5b25aa4c6ccb9822d34b49921c1ab7a7a79651a227ed32d4e496a925ec866f29))
(br 175
(br 73
(k 8 12 0x2751b23a86c850924e53929a593548468c0e664351b03e8dccc9ec86b67b27a94a0a4cd3d8e8d12f49e95594a372142481b369a4cccd2362165321ada2480866aa30d13b5d99899d75518d91b4de43312429bab6416a2095274ee5cd3f0d21abd12a6291d5553703999212f46b98b032434994b048e88b52e4e545298d83c891a89658db344a91d21a83819115eb043ca7460aa6664cd4116599c6c8ecdc62ca642b3)
(br 61
(k 7 12 0x6bda480d5d2127a246363164224e912376920293d5d21c195c9b921cb9ac504b1a89039e91b26f97809bf2849bc0e527f1aa2cc40e434d206c16284db344aaa4b5808a12f43b8a12f5663053f0d2a25295da6983034e880c0d6333135938b1344669830d03eaac0e663150d90d6c56cb39a8c12a61a19b0d9394d849294cc88cde42a7)
(k 8 14 0x4844e8a3312ca908bb88a949997ac1222b32663fc0c4e8a7358bd46d375d90313594aec3b9fc84a42a719a9093581d6d1623a296528917a3ba9c52c05063041a642a74d9214743b907335990d4a486a84999a24f64311059c86822ee3abd0c1999973fc0f664b14288921223774f96653460a7606484b32d2a6a0659cceca49d33266b38090d4856921b3121aa4b049b9112064b99acea25d486a075126b27486b79b136588bd5d8bd43486c84504b2ca61a5267a27b0d82da4a8a06506435b448831dc93a0229f2990a368b2424ea6d4a55cbd222abc849ed2499c0d8254486c9c4e90640ccd3043e4466f33129aac856783)))
(br 151
(br 61
(k 7 13 0x57559292a08c14fddd270da5a462e5cd6545293f98b538346d297292a5252b3282a4b0666275292e63f67206519514896a2036928cb5b3cdc4e8a4a9b013063f86be2d4f3d32660a9b338692d5c93d4b58b10d81a5b839bd5cc984595f06435292928697b1b09dc796657999494d63f4f0d1a48c54666a5e89ac06c25c95d9490155cb4c6c809933327aa7c9e1b5b)
(br 37
(k 7 12 0x505492ca4250344d3481a3e47e9a97101a691f4a6d2a52065261ac120a36922554b999acc4ce924cc68d9e5a434a950a07431338692e34486da54a4d50da689b6082bccd674f1aa244b95992d4f4b2c9cb4a23338690d2bad5137372e607571a21dcc1868d14f8d12029f41888b44a48aa9fc6d55e5b0d4590d55c4f9b494a1b33245675b)
(k 8 13 0x2ba7c529a25386d438894faec5d94e304a74fa0c4e92e29cc541acc21aae5963627cb39ba6c4b602a8a3e2068fa269a17a89ada6240c9b6084e63f6718a8fd3c80a735b5988326c2449f4188353576214b4cdd36891064db043f90129d0617d36b3c186c4e98a2757656e6211f3f94e8321abb14e8189d0f888d6e364b503d9a2c4fa6d4a2ec5d953492f445c0d824243f98b672f74f273572ae0f8bdd9b375b598cc2e49d4b90e4f90d5391f40444b1419f16a70c5528cd29d1260ebc2254a5f0858090d21484af58a97418c153d4323f572529c9b4b3a928d8ae7f0ae8fa45161a24357e8913a628b93fa945ca529724f315184b9122249d5290d60ccc6ac7c27cd68f90d99c6c25d8a60cdd364b4c1860d26664ce3f670bd9991d8fd3c4ce1a3576e62d7b41d5d6663)))
(br 171
(k 7 10 0x5444e9734d2a3254f4536673121b2d292b093320696e0c999ee1b05166589034e8892cd4e8f8d52c481a751f14b99a9cf6169546670d2669d49c749e9764f6864752da78a8c0c96e3cb39990d42499d75036a8d527a98a5b0d1aab0d753a4cd1f2668f9ecbde0d7341)
(br 167
(k 7 11 0x2972921a5da3a436d224d5b518adb456b2d13d4761aaec6c306a29690d9e90d5769a434c9828316a30d2ca6897b5d8e84ed746695c1aa9f9699ba79a8adc0434f0d137354f8ad59dfcc925b1d94ccc53541629764f462a7b1d15b569625dd0636534b2c746894b6295b56dfca1983559488eaaac547cb15c9290c16294a9f2fe58ace6f21)
(k 8 13 0x10d166a6951b3a6643505adcd4436ca2cf699695d5e919a493d5fe432910568a6a90d049692240c9695590b16ca434acc14a6c745261b419990d564aaa0ab2ab22d30da6c4428d663452e98cd4436ca5ed06a2294c289356dfcb4d5484aaad52d284a433529ab1aaa25c7b354b1b394d25cb0b053e5a4a359cb45a65b1d949212f5b32aa53693831829311d999334757a55643a32366095d99a5a554a590a7c49ad2518a4c466655642b39ecdc82905b1935484b0c0c8e935a8a9367161a8a936399896b448e9233525a99d245566a9ec866e4b480d24888d15ad445cc86b71f)))))))))
(br 145
(br 67
(k 8 14 0x64caba7f631cc4a6f61a3574fd2747ce6932129090dab8a193a2c4892616d1e27458d4456ca51f45b2c5a8854e8abab4a52a29d868a9ab4aba9642484ad2129d242a55e8ad2049d25e6895b0d4a490a7eb954aec24353aba7e54d3f2428b27e935f91f0d73f15a8b65a5c2948ea7f214095149454db290aec364be528f68527eb52757a4245c95b210ca324915f8ee4255b0d4588b2048f1230d2752a3252911264a3c5f912811929d15ab954a9c53eb69e92d94893ca4c65453957d2f21a5ec9ef62f46c95b0d10d93ca49d3b90b3142b61b5112f86cf67e2f4b91a36317294dfd16a32524c51da992e55d46e5)
(br 73
(br 114
(k 6 9 0xa9a537b2a64a55a509cc94a2c5e9214a57e971535695792a322a63abb2a68c93ab327e4792d9493aa3)
(br 147
(k 7 12 0x9fb5468cd4599a3050ee55491598915393d5254f4fe1631498b24d235cad916bb343556a8a316691146c93d9712e25d9857f1ec953251b0d13d858d24f4f64fd1a5453d9b9490c15ecf53594c849ea5319)
(k 8 13 0x135534948d99bd74a6a6a4d537afa3ea7d445ea6e9da8357166a88bb689578f949364a9aa4d19bce48690d29aa4af43bb46163450dad8d11766bc36a22af1d8f9572aa8ea5e9f2d166868bdd4dae27b5325254d3186a3b6f2a77b5395b4c485ab7431768f14e6c8c54b54da8d4eae2eca0d5c4a56697a78bd0d246b64aa9775147494cd4338f22f6a229cb160cf66f2117a324bb8692516186a9c974dede0cb3bd5c9721aa7858bb434b899337111246aa254a99c90d568bd25592a71719ba5c86a42445522a49d4ab5e7a2ed0d21a29cb3df95c15ad786a6a4364b772ae23d8d6490d495ae5d525b890d162d7aad7c416e24a9bea217b250ad5997705155598d55dc463f3f)))
(br 55
(k 8 14 0x13f0919390d3b8d572a2c6b8e51b458942433b8a13452118a274ef570da90c9cafaaee54593939444b1e4f2ae8b13a509dd0613c8b3faec4fd1e43516cb21a23c6a9622b5b3573b8630bfbd9dc3a93a8b1222f5773f9393d1b24467b3f9b93f1dc62a2dcaa3062cfd9618a72cfd469725e1b2ad9fa425456f151a4ce46cc846c9215c5773f9b99712d9ea52a8aec6c8d59c8a11b2bd5d8d956d6ca49427f938495764358b5b21268a7f1f21a5be4b51ab84ecbc6c9024c9292751a572729fc7c469fd2eb3)
(br 61
(k 8 13 0xa9869dc3ac9ce51ca7f0a9588a103dca8f07745893a7f0b4a51f47b2c2451632f3fb184ad44d947c8f9deae47c489fe6e1dc48ac75b2427f9388f4a4969427311e8b72acc48a3a1cf2e366ae728436ae771cb534fdae2f53916d3f13a7722d9697157a9a6a31f494d55261d1f292599495494986d5e5a2cc7f29286d5e12434aaa72b30c9869dc8b9393d2c60954d67b0d6489eaf5aed92a286d5c88a32b59f8a9a7f3d225191dc3ba7fc327a6b8ef931128c93721b3f4a902475667314d18a2ccf535648c58ea2e42a714e7b909484e51a25e9cb8f3b85e9dc7f24284a9ce5599394844e9dc3a99327252e54593521a48c2c86a4b510a78693a4e5ab3d3967ea3)
(br 49
(k 8 12 0x12119c5b21b6331e7f3565e8a94fec68f0ad09784a4e4d642bd11f49eee4e65ea953a0c55c5cc7d2e9387f729964352121a5ec2c86cbc90af2436a21b30d4867a434bd85cfc4097b1f27a96a532753a2cab8a4c2cb1cf4a7ca64e243574dc9ea5327bd93d2af0b4a45e9a37b1a290edcee434bd0ad8690d5e90d54c2c92a1b510915e9533d9f88f27a2f4a22f912a74596d23a92d5c8caf49172a8c6caae4dd270979f886d46af6f17e444d94be5cae4e49118ab09135126e2c4659d4d3ce67e4364f3d2c7295393d53c9ca433725b572c7273f94111da4ce4526ae476c60da5ac74e72d1054889756cfe3e4947725a8d29496a644baf5cab3)
(k 7 9 0x2dac6a727e9713f21a3c09d7a2a4ee2ae2757d1e434febb0bd1dd4e8314272890c9d7e4fd0927ea92beabc854e8b0bbab88b2ee4e18a8b12ea39f862a9cab996ad1163ba964213c8b0eea368850ab5ca57))))))
(br 157
(br 79
(k 8 13 0x1970113ab12a296a432912f948d123ad34ecccb48c599902315724cd359489998cd39f8b0d3e5e972a2ae89eca45ea4ab990889306665753997835ad45c93ac513a6a84ecd6ef339fb5c4f4408e75318b292e6422a3354866642d0115b332a299b5ca8880b54b999dde7e27e99a07a72663567f7797a9c4a6425d4c199868cb46897b33979352cc4b666772de8592999a5e9e10196a6a9d12f8090540666d512e90901338b553ae67f672a24f55d4be122cd352228eda494a7ab516aa895162a7aa39691d4d45470a8e852ca66ac52e28e9933d90cdc25d6a28d7262845ae49acde4222464a9cc514e51ae46aa6e3a2d4811825eca451ae64ae5)
(br 73
(k 8 15 0x59c849acccb7a062ea9d99d3c998d580cfd1f23e05e9d99933659334a54648447eee37abeb333d9cbbaa64b457167779491d15d3a187a9a04809969d9f9672ee4eace3e9715324445a525d64a9ab24a9c7642998c54045e921496a6810a964a1680a3c54b567e4850b122399169998c9b8fa9c23c53a3b29908c199892d845eaa28f146d52767ed72028ea4a63cd95749ec0c81d851e2b51d2550323ad11928eaf45aa024858a495b28113d8e8bd568ad2b8ee6ba3ea64cc5e90968a065723a771a2d76a95f1a33332ca3101475665195c475669735d3b570d5242356679b27e4593f3992d7e2d49896b1d17a486a6730c98e8c192a044f63a4c6929994bafca54e5851d24b2927546e526a57612202a31519aacca915256a3a6bb44bd9691d17196a7a8eab4c927a68b5e4337)
(br 55
(k 6 10 0x47c9711f59d9c47880acd3a5cd5c486aed71464756737162e50975c8a3688d15492572c2c3b8ce6b8c52f65211db38529deaeb30b12f4eea335d3a4b57220684a8c84ace6f2f)
(br 133
(k 7 11 0x974dd4d2925a8eae432c9ba997295039902a7a9a5229c975ca2c15d46d10529dd464444ea0490a952e4fc4863a7b1924fd21aba2ca353af465a7e242a745877182a722252a5c8296b3f318a319c52ab2972429fa9cf6a923a4b93648546e5)
(k 8 15 0x1352068f94f46666b326669a6c69894ccd5526701598d51929d51864a669d2c53620258666b313a9b13aa3b39dc2957e4846a91d4e97c40d53bf881db9fd66365012fccb478adb549d242b9518b32c4204a5598b14d8bd51a74ef5725e4ceee27353ab8c503db31fd9623a9d698b94a546971335997a819031aa62acca98092124280e9c4674f671672f1671f11959a43579c96b2424cc445e96690a05358e93f27e3657b351059faa4a6a6b0315f3991f0bd45cf45ea251947a525cc8592a720247e1247466857336a368c065a27b1d90cdc9087f5f9212ef6f1ac21d6c7f4b92925b03484a6ade7f25290d6d464f53527e465252d65abd1128c8afaf5379ec854ed712a55cfe252bf1831d1032510294c854e2c2bf16aa74b8b127ebf4d92d4a498c752149546e5)))))
(br 151
(br 79
(br 155
(k 6 9 0x15127a80c248e9625458a405771b326555512b33d406d2444a55a929405512ed472d2a640ca159952475a339)
(br 147
(k 6 13 0x304b521a305aa7724a86a142a4c18698a92b2ca49661a2815ad593263a90145a9535b48c52b252b446acd4fe56d0b2ed465acb4689aa4166a424a986a846493a4b4c186860d6632bd)
(br 83
(k 7 12 0x445830d21ab321abd173351192f49ec45823053a21ac11ed5217b1118ab35acfca8933316ee4ff4f0309ec36d25bcfe4448948c246293d528d52b4b6182815653518294a966627b0d4d486a6b673f93f2cca55acb481a7e2d4a93da6241462cd54a444a126aa9d9c88e9d6739)
(k 8 13 0xb519289196b11661667bc98c13a8cba8a7499853c1aec3692d102892f643666a5a78b52c43da74bb3ba1c2d48eacda2355765e93f4e5924fc8da94b3659114a486aed8242c4cd6a7b1425ca245d98a85a9488a92c127e4447799accce0d685cfc9991b2a67e7b0a94e8fe3149b5d93f85a944e9522ee128943d9c5893a274b1ad94d2c486a24c18485ea745a942c5142b19f9354fc9f9824a54b69162a326a52ad65a3444b58b3f203359c93f22486b0486946a599b5c9a884b149aa76e216b2d26a52b1602274a9b1672445358e8d31cca32035b0c586c2c88ab22c66a6b1a641ccdae2373503aa7666444d66309d2e666274c5359ec8d8c535ab76bbb862dbc8d8cb80911949ac8498a4043db16367f21a277664d4c5294c6297062e6c523ab118a5ea74f7332925e8c59fc2ece97))))
(br 67
(k 8 13 0x8d9dc3661a5ccfc6ba1b5310d9fb4c1ee7e2b6628b21a5e8a535d16cb15a4fd312253a1b5092b45ca129910a96a761a274d30fa5f21a5ca946c9a2698d741a24869a693a369ccc5521129d4c462a12a55eaec22445b652d15b098687b14b2d16b9b2324b54a44aec835e93f3541261a5c9ec2057689548869ec56a0e06a70ee44868d6444a631112d8697aa58588915aa54c456edc99b5cc617a3fa946ca7331b590d2f45eae4f6a30d16a8d14e8d140d72226524cc6ca5abb8692915b0d40caba1a81d3429cbb998bbbdcfc54ace81a2453cc74e306bb8d868ace4950d2232d4e6aebb2622ee7e81a9ea69b0c62e67e4d911458868d67b18a836b894ae44eaf5a61a2b9212bd2ca4aa62ad6588143496ae54697)
(br 61
(br 83
(k 7 16 0x9aaf45ec348684fe1a8d10295294b55f9724d440c358a21aa566c046299a80a0c6296a232c533566548c52e66b3918a66982938c1998c18486cc366a54c8699a9acfc86ccd7a5254d173358189523460ccc46925374a426b3f4e5276c935306669d20552c918a2252a4f488cb4a9832cf67f572d57ad7081ab8bd4d65a546662e4a9102b34d6731d)
(k 8 14 0x55d525892735d421fc3253a949dc9ab5d968b0a53661a294814e9721cea628448aaaa518a993385293b0121b5513b1d11bada3e26a9d99d9c4094a274d986d5cee20357112912ae5ac7ccd8a5244ae18aa5339fe6e20286d6c86ccc809fe4eb321a9a881bb90dabaaa314d19c93f46d228e8b9698629d44d5730113b1d10291658a516235b4496a369faf5ae97112226024b4a919ab319b0b1924697a59b6484b161a1925f21b270b5688c9509dcd74e8831932735c62a5d723252721ad70ee81a5e520c580cb462ce481e5c316027f9ba8caa823acca39b846d9b3321a64a8cee21a54afc40a8d2e9b))
(br 133
(k 7 10 0x29440b049ea932712e608a4d9c5d9dc6ba2d4b2d25a2e6aa648c92955a136a71b28b5dcfc4489d4c450afd1662c569dcab98c528ee5751936d10a50a329e86a0cb61a294972628b0775292e6f12e6098e9229c9721a938ce4b9bc869aa639faa4889464354a435111ae56a94c6bd)
(k 8 14 0x9ebb08927827a24ee8310d528509dc960ad31b5c776584b18d7e8b0589dcda1dd37318989ded6a315219ca39b8b127ebb3ba6c56a0612c4ea0f0620282a94509b2810da6ca64ce10c9b266ade0c8093a332666323eaddac6c976264892ecd9868a3408d912c5edac634ed5c2edaa8d8a340899b34bd4ed9cee4fd4906625aec31b064d602ad1a29f919a4ce4b5d564e66cbb12cab8a32b8792763e425395d9dc20c8666c833f91c405392ed4a285024c99e6eb316635c35972a3222b3318a534c4c93a55d1ab32589b32c86a72aa9578eaccbbc0ed697)))))
(br 169
(br 79
(k 8 14 0x2627759c5e93d9495b9ac2426ad794a7b03222a58a6b04b9dd74e325495cc872064959277bb9291277b126419ccbaa622ef3d4c6de4d6f68b3134b6b9432d33515b9ac6d4bb3c843150196a4a42d35908c14949ecc44467b21d393d126b496a90a4ac519690c2d2e26a4b525ad925a8b142e65b0111162a6b3d6b862cb490a4a829759acf44464a17b1190d46ef3f2f6b49291832d3aafa5097b5a486c851646cbb2428e9dc9697b94a5eee2d24e6de8b2debb25b63b3d3c96a423450d12d88a4248531d48a54877e7521290d9c4b61aa1948b54c4b4cb60221b2116a406d32da89032851d27f2d151446ee3167f219ecdc94894d253590864cc4a4a62894f63ae5)
(br 133
(k 8 14 0x47429e12bd176d112e25b9f27b7753acf210bd94835cbaddd82a6862dd5512feb73d504a1a9b3190d7c928a4a97772936928229692a9292a594a435492b5824769abd0895db465a35c5254e474458934bb5cbb9eddca0da4bf8b59ed3642494d113d60c86735714130f3d909879cd3c2f67a1776955c56af4b496a2d6aed115a1b57625d9616cb553aa65a2f42ef0e65a1c86a5cb4a9e6212dbba1c5699697273572862550d23e7aa697596a9e433f049cf54e4b89e95aa715a52aee42e5)
(br 114
(k 6 8 0x2fd492929ec849893d4c643351ae2cca48fa4aafcb095259a2662182599f42d54e9516654a267b1d)
(br 142
(k 6 9 0x5a4a4d5c94b44bd23eabaa43b92da7c6c2a35753c0c53498d5ea2292c1193379e860ddcb3d356994c842d6c19eaa26fe6e4f69f39)
(br 148
(k 7 11 0x12121c5d90f672aa80a5c4f642a70bd296128185e8a53245ed55173d15a59cd6435f25a6c8a78195535e42485390ad90a73a910da5d9cb4a874e544a12b921afcdc96a3661d0e4e66e4849aacccb4b8c3aeecf4f)
(k 8 15 0x14d167371ae61cd7c793d56eb33f53d1b1665da7e9ba7b1f0a99fc9480a3e9ba72434b323ed19f858a9e07311766b8a75a859b65692d66e2ee9e18b010aebbab8c559d2d8d84a8c915faaaf4b59ea9c535965993d5396ac518a5aaee421933d20aaacde3e4b4b5139ababf3d47cb4aec53abe436ae9bb666212b214b5310d9aa8a932d925d8a76bcfe4b1115740459aab098f859da481d3c80cfc68a1a2eb859e90da8d5e5a1670125b0598856cf4caa5460a5b752b6668c99eb145de7b559090d08f8f97d9f91fa691b4feb72192d0480976255965fc9e9deee65cb34b8d949456c854e18b2d4945e98b216b9214c492a437724a2f4c590b5c88a12324ad90a9ebe2cb21b392d4049ec866e11f21a793f405032aa648875dc863f35))))))
(br 79
(br 133
(k 7 11 0x302b7c8459d1127ad790d2c30551868bd2a4a697321539935a6cf330b9909679994959c99d7e96e50b94369a4f54921a72d345361b6952949344bd17b21989212c2526970d608c534492d24a4a7abd396b7270b54e9724849d2e44cd3a2561a5ce9d4e17656c846ce1a2953a25d732db38ad9830d21a9d2e64e72cfc90886ccc60ca6ce18a60c364f4f)
(br 114
(k 4 6 0x46525192819215e8c14c6932929a9ea6f1d)
(br 155
(k 6 10 0x60ccc9993329583292662249ba8c4484a22d5131a89219493f80cd449d31a88b5809114c667050c199a431d24e8e85c50d88d4569576661664cd4b115ae433d)
(k 8 14 0x9d4051b23690d0c8da434f065cd63686935296521a31d41460c353b3318a15da68a9a78ef3323690d6cf62ec50ccd5bcd93348706871824d61227b299090916f9ec86864c5219f89d1354e90d497964b08941e6ca0a6b8310a355524e864c751160a4e66d7296928a8967358d9655448ea6b299095b26b219f888ad454a945a93a90acc86b04ad8aa9ee7e4854a8711b9aa523061a7714a44582d799d9c9493d26b290c194d0e422d51909d5acc486973219f8a92cc4eaf4305aa3553a275733f1714f5824e9530d12654a525cc8666a70c1869739f93da08b92f490d348095b3dcfc86cc48d96a90a944153a90ace6a2133516599a62a4c3490acaa4cf65327))))
(br 114
(k 5 10 0x12152c499672249e0e693318ee50d164867ea727a52d43a6a7e52aec6898aa3)
(br 159
(k 8 15 0x12d2a4bd0d2a894d4a98225c912f4ab98953b24bb2ca52955abab64222c56a1c97165649765655aa79885decd8756c5dd046cd77599695b2b7612eb5f149baac3595364f0d2621b2ad9693925abb25a3ba6c9ca4ea3689115e8a32b284ab4a110e9b27256a9d52d51aa2b52786896c657a2ed1114f5f505529d21a2b65a908bb4850e4b890af45d6caa6c364e2f44a95b0d5390d486ae8f065ab456cccb294f312eb278691116b0121a53aed3921aacab65ab9)
(k 8 13 0xec669dc3071f5712ea6d3ca68cb3067a5454d988a530693272a228cbba5a922e4a0ab2a529697306af2d2b6182a71b2adaf8c114abb1164cab2adab8972aeada78abab4a7aaf6f478ad25a62a0429d8a4b55a8b9482795753cc62972d50ece811464ba544b55a50d0d1af2d52a2d732114fbd8d53b927506ce275292e51659cf624cbfad84ec3427576589734d25b5b4491f24327988cb24cb39163ba8c43a6d4ad1097a79312aeb2cf64e52d5b2d6acd5e5a1aa8921aa524f316893312e52d5cad94b4f2af6f4a486a5ab99092d12dce92dc2941b4a94aba5c5a9735b10d93cc457e1ac1a4aa4ad91f9eabe55e862b69e14f4b479432aa4bd3e52505434c5725353d848292651af8f2b6a6d9e965068757968438ecae9dd671835712ea6d3e66575492626698252c34ada9a1933d9494d5cc864ebd)))))))))
(br 114
(br 145
(br 89
(k 7 13 0x24d5d1261cccdaea34a125c25e42304918c93713a509ac609435d25e22bd0998884645fd5ef67b0c127aa992860ddc54d7c5ad5e334b17a465520ee8d58a2e5215c5ee536b0ca2ba2e6e2a44a5224cc445f95ab14e84ba3235d6c9297b4b12e8b5cb0c9e8b91eeb615a4c953292744fae6962fd16ed)
(br 73
(k 8 13 0xbb176b1094aa50613f294692ec30891952e4a5114651a2332113e8cc4542bd18228d6a21c9f232a309d8cabd924450b12e4f9dd62d11a214abb0ca3993a47abc90a32a3649291122b51e40c844c8ad2668b195eb74928af2951a8ca4e284fe3454926aafaaf2147464c66d62945a92546a4e8c9ee9626ad72521dd1a3f9ec68873275925ed624b9d8388a12951a2be32c924a8e88d88ac576224a3274d123268a441cc9d649aaa124a1bd5e1dc2fc84e648ac516bf1924c45fcfcf6162bf459292be76ed)
(br 81
(k 8 17 0x17c8b90e21ea68f2629d05a2ca6a8fd144593f3708d9488da2a6e2bd3ad115243a844394a22c948e67b13a9f57952dd0a2cec8b318a5194a99cc39a05293dafca8a9227e524f496c2e423150b8e9652cb3d2751d8cae41ae421acb50ea40ae4a12b61617ed12b42ba851a242d19a840942b93f8b954b544648cc84264ca8cc458a2447b5f82f91e87222bf375425684fe3b394a46491d4ad8a1433d3a8bf3fc8434a164f88b8ec6572bd06b8885722e6e2e7114e87b1d4910ae94aa57e2649baa5ae5692945422e3b3112e5f93bbb89742c8425d0b195cb0c1ed2b2224593195a3c9091a25ce647d149dcdd8a0be4ba24469c4649dda22532d4749da16975c89487790a3ac91a23bc2dba2e45e9ab2149443c4542354c356ac44b6228c943286622e652ed)
(br 93
(k 8 13 0x2351108b688970b17e548a127450a64fa5288d27640a849097c8f399ec4e89d2058a275a2315195ca1c8c911a2a522866e374a12e4ee21cb947a7c928d18588d2645caa4de13a54b44bf3d87d2e53ed51528c88ca7488d144fcdd8a5689f1dc328529deae8aa0d72c32165088f468b92a70b354c38a8d5928dd8e889262d128494a2e1ccdebf88ac488a3226ea923a90a3dba222d750850c6450c4427ce721628873155abd)
(k 8 12 0x244b10d564b4452c636497a58ae4ed1296e86eaf592374a1588b909db7b24d62e506252bd18ac9478c976a7c88a323051946844ad50e2a506495192752e15292c4531484ed4a9314445884cac4cb45173466229d09945858a2c9f9dcdd8a464ed232a9264b1568912229713b3b16a648954a562083a5ca494cdd527b04eda4949fd52464a94892924442a75628b5f846652464f21a5929f11d4a56a1dd92870ee4291fad91da5a0c18a5b9d85b4fe9617a774fe16970ee2f6321fc8caa442a757e2652e484770c28541a2d72c3)))))
(br 157
(br 155
(k 7 10 0x2febe9b14a62a8cbb0a358a522bea918aa38eb244f5498e8a188af432576235312a54657d36d50bf4d5aa2beb90c164d2454ca458993318e9511494a93598b2caa94aa693598afc5492d448b52a6bf53e9a0fe62c588b0c32652224b9b1458b46223144458aa326e3a9f)
(br 100
(k 8 13 0x57c9716139d1450a04b8b3a4b6caa29432b7719eae44f68a42d731726a9eb54586d21873daf90b4d5bb29292409395c9354e868cd5aa224711bad12aa1a2bac2ebe376a2b994c544394a24d5e1f53e4e546294af4f439d244a49d549619acc596262519315265246d4458663351764eaa57e12e9ca93612c4b0af22c3312d7494e4e3515c969514676d2a6d2490adaa8ce452cbf9c9732374ba6cc58b1d18aa48c347446ebe939893d94bb41f69224d429890b2929513b312c28d93aa16590b2636d15b469314ecd45a51b4526b4d6891d56d3f53443c6c96a4298a3656d335353fa29cca2a6ab6945a5abeaa97398a758b11)
(br 110
(k 5 6 0x1452e490b4424daea1ca4589425c91d9c8a5aa55117254c2e52bd)
(br 90
(k 7 11 0x26c9fb0c444bb498cda6c8d3db54bd136ed252475724051b4a5624d428d43114a488cc5aa4457a76cb48b8bf46c4e9622857a6aa2457d7e769e457e366aaa6224f55d18325262306bea8c450b94d54246622e50b9491b27448afe2244498a02930a188929989294c6029b26288aedaa2fc27e362fdaa85a6c629aec326280aed624957a45ddb4b)
(k 8 14 0x25246d2988ac4bd354ed09bafa6a668a3628c585890b1462c6d454a48eae58628d29173215e9da970469464db4498936cd2ee2248465c457a136d12e5aa76a842625dd7d3623498a6e528e8c1292d72ec5094b4b27f554b66a142931467f142528a151a349a93f18ebe9b3d9394452d1374b8b81cd1a54c442bdaa9b23a4c4a14b54b27f559a84daa34b2a35512e529421fe635f88a4ca283fa6dab1758898c5c4891b549292756311111515295893146d295491d5ccb4bba6a5c898ac44da62b98ed7c8ba3a356525bc99ddc499379b1166788d2d861225499b50c4429311afc85295e84db0ca5a527b2be50a4ddabf)))))
(br 133
(br 110
(k 7 11 0x23c399524e94abb24294a7c3a8ab9dc486ae95cb4a15c94a54a8c4f8815088f27c4094aa3648975c84fa3c28d334509751ae6322bea91829711245a7c2d8b94ba8e52bd1730ef5f5d89b4f94523c97518a1cb499d5cd1a88a3176bd2964dd5e52b1)
(br 90
(k 7 10 0x292994a44f642888c194d7c6a962266224f549648a4b55a25354325e532d1ae4b89756d927686bd157b192224b949b7929d38c32c4ed4d92944576354ad49d2c2eac9284b190862cb5358896935c88d365355)
(k 8 14 0x18ab1162d127e528d568868b5672224a517b3f88a845296230d7224aa39c858d4e222e466ac55352e52971154fc49b049aab624e7e60a848aa7e2e546515265dd16971822658a8d5e8b922a60ca460972831828d14627ebd4743ba65729761c64a49161033f2a71513ec309f448af30d2e57c998aa2c57e2a2c512514c39f8509cd2ea362929146af2bf492732d272586435b146618a344cfcafa521326f2535f1328351894d0cbbce5161dd87152428a94e56d3e59c40d44a1518851dd8697176518c3948a19ca95722bc8f286304a52de1ca98a12a67e44855529bc23e2a53927732ce4d5555a52d9f969a984c9bc60c5d674fe565de9e972864cc94cf5824a53d526d21dc8130c28642979fd7d964e53d0d32d2d2af8551a55e4b4994f57213aaf2e5231513e1ed475b15fc4cfc50d4b2a893b9a95a2c9)))
(br 139
(br 97
(k 8 12 0x1112a4a89434f6534b2229c92a4349d989299eb24234979488d25e8a25d3b1919246cb45a898c648c99265a292d868c915b4c68b194eb148690131632ad2aa4969613241d66322954313b19648c94648cd2c3ba2c9b4bae44495228644a8cee2a42dd0d2e23501499532be5555257d637b3d8c5846e2e9b5726265939b4d4c2c71743458a52e4b100cbde9d361fc80a5c90a324ba2c589729b28a6a9eeb626c4492e8b122589ec17d36498912e52e4b0a93d9454e52e273a74de6c5a84bca5526f4c52faa8d56025ca0e96bf)
(br 94
(k 7 12 0x9f9822d53252919445424ea3c2d4918c91988919236429713e4851165a2c358fa3051e2959623d424655a4458a76aec232bf3d8c95291956d2b1ed2e1724b2235318a7b9fa8c5a846cfe3213f291772108f57c65ba3755a1119fa84b15f9da93)
(br 88
(k 6 10 0x2aa96afca1097968ab98c969ed7f113b40c6bf4da2c2849b52c8b5f99276a4c4d8812631d6483d94abf11aa1889dabb12b649113165aa3)
(k 8 15 0x5ca94cd11ac117e4c4a50a58e91a770ae469cc46a1c5357734921446a61c4c54d4488d6a98e831dcc811ad1a8f306466da959835b4a991a914acde2d4a543a5d9654ca92942355e5495c33a566f21c8ca230345896a0c5c95e8f1068b1424c931578a1398554c54a6f0d65095fab94b55e5a88a7ca589d27c8fe6c663968d25877c191f23ea6875d81ad3e5fd2c4648d6e94214a8d5f87d76aec5f9128b0b5349112a6a625e3a142732451acb4990d2337706324eae9fc74399228d262556425a63b5329ab48b935dac4097254ce64d54abb0b6438bb4fd6c314cb9891252a2c4682265b1da9cad46c917e4585cd544493a2bca1142a5378a11435f0ab4b3dafc52d2b5fcb5361427b1724e4f62856b5515b5f9215acb4c951846936bf23eb524298cb576d5))))
(br 79
(k 8 13 0x192d124a969314343e906dd64ca43caaa26e6e968d73149726e5da85621069308b4194ec5648bb25a28632b35ec441f451b14b9649aa52c6eacca5b157b1d2aaa19112ee96ed0b32322665a12eb39bdae220bd599db192622324cace22b50b6971194565ac9948bb1378d8a91315cc66975f2ae2d319a5859c648cb166f6b8e888b5c4ca3ab33b66ac322a8086522449b44938c998ad44b99235d425396628da32d146a58a1458d15dcde222d45a967110b9449216eb26522253d262b94dc5c94b2cd2f2d0bbb9ad43e91e4a57add8e864cb5db53)
(br 97
(br 154
(k 6 12 0x4fc8ccdc4a49d5fa5a52d1b5845ea76337717e25cc18c89762dac5f8916294b98d4c9894562b248095ad5262465ae3257e4c488a75664dca2cfd3162c74ed)
(br 142
(k 8 11 0xc52a32d04edf67e07e9f1911165d7b62921b6959304b38ccdc5465a10f4f8c9111179722264dec88a4264db42456660c666e4642cf1959e4c64a325cb042ccd78c89762aa36921b4da5dac4cec2868bf9294b9e8bf2a276b269226c7f236b1304a6b264226c94aa48dac43b929549822fd62b527e970c5659dac99889925c1953220d72b31575cb049b8b0d66973117260925a2cfe335f2724c4ed196bfaf898d244c6a276ae65a2fc54b2c6491a8b2ee6e5a4b523464949b4d442074d988bd9cb169753)
(k 8 15 0x2973125ac926eaaa5a649374cc86cfeca0de8dcdc8dd549bcb69a4fc6a9332d1364359737ac893afc8d9ab2d24a536622ce6696899a457f4b17d4ea371921a2757e27596c9bb94b232514bbafe97331698c8bf64ce4a695b5a68a6acb469c0ff4e2be156618c99b48bd608aadb45f92ec5a6cded64c493a625a96d64d542a4bcd36625467e9cd2cb8b4a59d4f52eda306b593945a89db2d0a4d443798ee255d5117e5ac9c9ccc52da69a715d3225d7b37a9c445be6ea79334b48c8ce9689b658912a4aa8912f4b1a4dec54a2d7f4bbb9275ec9bc342fe962fe6f49091599774b98319b593126f7b2ee968b35ac9c9bd46a649c3794ab92b52d136488915cafdaa2a52d2d2489731976943525312433d46444a2a98a7a27632bf3b4458e293a3276ae59329)))
(k 7 12 0xb15554b4b4a5ad49892e1ba8d908dd8ab246ea2a344a6c84a696b016acd431a5249d6a968972aa224634a6bebf17eb55885fd545fd257a2aa98c9d514d45491ad12be2fcaa296365452e2fd3598b2d93110a925246a6abf0e254b2d924e53d167495e9ab1d25a4c592ed)))))))
(br 118
(br 129
(br 157
(k 8 14 0xbf2b44b9ec69b36871294aeb699895d6e7e12e50555add7f6eb72c2a789325a254a7c2a245ca6249531c2a6c4b95f99ade66cd353d84a5d3d9224a8924a9b1a653d854f2124c53625cd3b0a9f551ba4449729d36b0a9f7148864e6c99d7c64a5e3a11e45b0c2da4c2da1c97126adadca756d9c59ef63656a17d5b2de4d926770a169926870935ba5c43b362fd26a7648c934c4d94eb0d552217e871269717e438f6a717e53ade3a4a494a1c2fd2697094a5d26adadc49a9d5b770972cca5a9cf62444d91e7761822d7e7715aa712956a3a0bd4e59a5d2641449ab755137411366f1675f266554c949929ada5c64d2d6f57)
(br 169
(k 7 11 0xaaa5a324ae3254eb72ee96a7cb38ad2856e3246496a5b25d4e9316e08964a9c2fd92972d8ad5189f61d6c284965196f28d3e0967761d2c57a3a2dd77aa8a14bca6ab657b0c3b8a920c9753a4d9265cb70eea7ddd574f9ec57a5a32460a629f13f573b82659228ac941c7c509225fa4c96d6d6e2525f8b541adc22592930c164a7d4e3042763e59c95adadd2e9b)
(br 97
(k 8 16 0x2452f4fca0ad74f2625c54d6a97257e534b15a56e7e2835f99a9ea5d9ca7a5e52cdbcbed665c94d6c93af820936449724889b5692faaa3a672d6adedd9bb38b5edca5e6ce9d54cdb6e9125245ab4ad8af96e969fbba1c1debe23f5b2b74b4d91f52cf63251f1933f15fada3f4b45899ca52f4fe56b71a6506ee1174baf9295ecaaa56bdcbcada52a5ddc4fb0e5de976b2d6959294ce975f3b97b5ad5b4accbd2d6f57)
(k 8 14 0x26c770b5538a14b85e992a7418bf2b5162d4bf29d3651a1c5985aa9e3615a2c50e16d4e1f4874bafc4c4a75fdad1b458bf4da4c53c6e9a76baa89b0eea7648a3959ecb592956c949ae96958c52d8c94ad165ecc1c6d4b1264a6969729622eb687bb8bfd2c94caeae3248b23624d2e1ad0f7708b6991b65da741a9c64af63248bb597395d5e5e9f282968c93d88298c5fe0c64a4c60ece96c6d1666c971071b4d9579585068612e7e830864ba4c0cb3f8d9ec59f0625ebf498834b6368b23eaba6caaa5aa1d6c4da7eabd2eee324b329695a0c4f8c98de0c1739b4ad37331414b99b4d844b2636930ad4589f5993626caacaf0622290a6f3646d2149d6ebe2cca30c94189749c6c4b94b9891d44849cbd7e15b2982a2cabcac4bc8324d92554c9829eed6b7))))
(br 130
(br 148
(k 8 13 0x161444a1abcbf97659d4faaceca9a9e9dd1421d862ecd75556e31e88d7cb3d4d3f4b1531ff0229cb79dd44608bf629122c35550d7426f1a54c9bbf8c354ee22fca5b0eab57143ad9bf69c4795a87b594127aa1af557bb91128450d76bd9782a57ac328c64a4e465ec3db035b52c55d7ebb1574fa6ea72715a2eabd29319509554c8a297aa1112af1375760c542267a1924fd85421136955ca362cb42b54257c56a1cb5c9c9713f5713e4d976b760955182abb0cb3cec5da7c6097eb7548ba9859da929696b526aec312d55ebe9f2a251582b4cbd9333)
(br 162
(k 8 11 0x13f4ec5855a2c2bd6b969544b997b61b1cbd2d15b3523e5cd1fb6aaa58d712c70d13eacab48fd5583410855e889112a491f895846bd356226cbf25aa15a4438c34889b56d3e8960cc4488d7245125489b2e2b1a25822256a1f432a24a158c440658fd855550a7a2c32f56861a8449a9ccb9828912223d0a225833d0c0d7e7e96d844293a275162c49d6189d5dafcbf8b22150286a6a9b988ad4b491a76eb92f586d29ecfe92c9)
(br 169
(k 7 10 0xc533462a442859a8125a30e4e4566a8f25a9d0c3668912146ba657a176996290922a4fa3c4ca7e9d58cc455e6258e5e2ab41938d758e5a52cd74ec2fd2627586bb9fc443da5a6192d27e96c443ca1243532accc4b3a4f415d8c327c52d3f2725f152e32d4db049aa7a5a55730c9b1762ae994dc9c6696a4ed575d9873f2d25a9695d9864dcb6622245dd5e92c9)
(k 8 14 0x1533f324545574fe622a45dcfe82c10c2d0d5798a6a2d29348c98b0d0b9f8c95cc55d928913f3d969318a8c2cc519998abb061a8f17353cb9aaf3f4ec6c499a8ab3338c8bd1330910a92b248c932b111250b06622b4a8c64c9a4927122b19315dcfd2d8889fa771925b090b1b48bf30884aecee51cc49fc46de44450cc61a9d2964f96932557282a6d8e5e4c453aee762932f16f27e96266a252eaf314e8b4aaf314792f2645ea845dac4c12129a95598a74aba3e2a2aec12628890913260cc484d270a304609b498a229133850a1288a4484a8c5966357a88c35aa743251624c849827b5d89329cb2d5eb64648b918cd24c6bacc8496abb9d88b28cabaee16813369192359498ad5579d8c959d5785a3e7e2f4a14444f91ec114223cb51136998aa2a4b265b61))))
(br 132
(br 140
(k 8 14 0x37aec9b2cc5ea4c5dabe9f1664d8b4cbd26b70d325ece15a93538c92cebb5bcecaf97a535559d84f88557b24a922aad22a51848a8d2abd40d84aa8b1cc94d45555256c2686de4bd171d4912b49f5191522e4c9ec9f5d95b1b26b19331192a14d9172dd3b5994d11b2d4ecbd12254a8586b91264f90b19269ceede30d170bbb28b3aaceec212b171933b27c9fb0d728f13f576c23269a277715350a4fcacaa32f5362a2f4abd854f52d49093649773b25e9dd36ca4c51715b98d3453c6ccc6c28dceeaa1b31b13649dbe6a9d)
(br 95
(k 8 12 0xd32aec318250a2a9b22e28cc39492f42c53abea330d724bcb728cc3a292c4d94e2e586671025b8a6a62a125493a7586555454344ecc5361432912a4dc342355e2852e1cd0b451164aa164da7526c92dea293a26c936490b24eaa4344da745b94b45b1a0c4be52285214d61612d0ba59211272949c609a62868224d92286c72f458c328e5624c556537725f1715594a5e95d5e76ad09953852cfe4195e2e37458a949493b271167737894cec2354e93cbcaaa764a494d545ccae97173d8dd49c589dd26bb)
(br 100
(br 77
(k 7 12 0x20448d54b38ca2ad144091e85152951172850d10e6521a55a2835d150a2b66ac128a1beea42d5e27d32419ec2c4a712add142c1af89327d5e24442a849d418b727cb2cbd33310d653abe45cb75790b4bd0697)
(br 73
(k 7 11 0x12f4b4b38fb5f1865b0bd4f9bc5da368316e2ddba1950d4f54f1dcdb3f15e28b216e8a1254db4d06dafaaa1c4ee14fa916f635567a2bcbbb0cc45854e27c54a5e2a67685a9cb654d2716e53cbc9f1774f4189d27cde7b0e621a39b169e2bca72995716d2121cb1568b127cee97)
(k 8 11 0x1ac8d92e8ba7c50860d6d3e53cbc508875794f3b13a5c8b92845092b61538a1d156112eb9578992153e12e9f69a2c9e917378955b8a2ca53e2844d542b727d825a450b069a21a9e89d95ade7e2bc539430b12b508914e9bc254ee95adc5e9829f9894f2e63ca9d0b24e9f127a785b20d4f2f0ea5dcae398a12453ab73daec5b93e5155a4e95e252a128aabab486a768f6089d16150b0494a764bd4b43d6cf61427715f3d25f2b28a4ad86624eda72e69ddec506e695a7a4bd3bb0d9497c367e4c52712a9ada4b0c84509b4b99ae2e56f4517256d5e9ac3)))
(br 150
(k 8 15 0x24cc31024a54a6089354972bb1ae2e577630832ef4e264a5c8aca52e9f551524d8b751cac54d9b378aba2c9b4aebe26cc34189d153bfe5c7917b63a5a7c196e6264bd554a99069f1ae4f9dc6b986aa8c14f996c2195552969fa78c322d6312640a7d125148b28aabb0c5ea8e561b2bb18241a7c60cad36a113eaa84cb5cbb13f559489f4ed1e14e52b044f986a12a68ad31425b8952859a1334929e95d549e9f44fa25821cd291828f628d929460d14959768b13e95b0c6bacc959769b5ca345ea96459361672f217536b8c11268335eaa34c9b0cd85a8c5c936b79594516683146b717249967532753e97)
(br 105
(k 8 12 0x13523452eee4f4f64ad4346ca4aba57612564d51a4ad6345282536622ee56146bd2971155e522f4c19a93d2569aca495d84a5aaf458ba7c4d8b6245765a45ea1cadad2afa7e36314ad2ee523044faf48b97aad0f6bbb08d75acbb13f6317b2ba2cbca1a5e9a97510ebd2bd1147cb8aab57948ad15594a5f614096f61c6b90f672be2bd5e8a24eadddc94d7d1ec31ba686621ed175d84f2c31faa897d1494b0d5a30e573b)
(br 160
(k 8 13 0x5bab452af46193b568b311e85628b3166a1a048fa3d0d5ea4423d862dd36c10a5618ad24d7a2bc43a8d8a8912228cbb14651cd8d74ac9594425c28c34ecce2f4afa1ae45d97227d8a60849adc5ba8d7aa90c3b989330cc5378c14192e314c125e9fb0c45e0d0e43428aed634845c8d7b0cacaacd4b0aaa2249b586cb31af8d724c519676309232aec8d976ad302618dd51cad7a35d2149c6ba923055b2f2caaacc69a2ec2f5769317649a7cc0aaec30bda192654ade5230c5dec2bb176ad4ae76a1)
(k 8 15 0x225a11b5752649e912c5276a693b4fcdf9b1ae45d764f495d14b62eb451333d37e1c9592b5367e23e7a47d65a2a0c4f89f2dc6bb15264d895af4b7256c551a5c4f95a4a4ad1b2629bf3630cbb16c5d9bf0e1b2bb15ac310ac125ec54189f2c6c54bda4908c358e7a0a1b0cbc6bd353ba2dcc0eea527a8d25263d654ee8ab728a90a7d7613ebd0a56c96748aed262dc5ec2c8b27b2b252bb518bb28ac14d8c0ca4a9a77311772f2629dcad875f09fb5ab24f6bea99315169a9d931cd85dced31b89292535395931b1d2c26c98a56d75b84f5315b9299db65762dd3b27a9f608889273d2232b2774f6293b13bb0a7b3127b272ae9dcad8755)))))))
(br 134
(br 144
(k 8 13 0x2ec6bad4af89756afc52d5e18d4e2bea7499764db2450992142d32e2abb044593625d26c9afa7c549656493f5369660d4da0885cfc9fb74324bfa78879fa8741252a69674bbb822d93691934b1226094d64d06d62fc505931b28cb31424cc6ed052964a6ebeb72e22fcd754971608a1d04a0a52bb0914494394dc54257ca94749f85dcfeee5af526bae34d2eb29182a196d5169b4164b0c30d0e30dae2d460dc4d748862aa4c14f90b284a49b34b1b221d4260a2d5a2bc5095ec315e6988761a2c2bcea5089fa9d2745a4d9323)
(br 159
(k 7 12 0x574608b52fe3b5513252db234d8246d1faecf45a8c16990b5fd14aa9774d27aa29112bea5d8497a85b35923a61a4e3745ec8db351123b18bfaa9ae5d92f14649c8db25d54d21654a8430e5ea6b04b488b91a9b6164d242e68a244bb5a845a1d5f5345faf55248d4d2beb52be234a75491b2ed6b45648b332443ab464aed83410c93050e2ecc95e8b752d32296d916e5a9824f68ac958ebf31)
(k 8 16 0x2ecbf25f5509117f5594a622a24fca48952682c112fa08a12fe5250662b914353ed234c9baf95d36557aa9555844d96761d7cabdae962d45092e5ccb5d2c516d65565e45e6b696096b4beb6304b72d69ac9a4957182d32fc2ddbad9a88948abdad936929b4b0d95159226d7226cc360d7e622a56716a244a9a2b2457c4d95a8725ece26c912ed6e57c4dadeaec1a0ccc34e9248cc12fca5976b5a286eae44f95a5a57655cbfaab046b9ba526462157ea9949451ba5fae434c9b4f94b5db066217b2322ebb26c5aa4db24d4a936559112b894213e9b2e6bb28ac360d245a9b25368b3164c9c69a62324bba094114598b2526296b518288d0426e62c94f91115f3054598b2464926b514216a9364d056f1b)))
(br 159
(br 93
(k 6 9 0x96b645ecc521324b093b6728a64adc6496e2e277c38c92bcbdaca8f11e648c9238b677afd5c1b5920dac925941464f6a7)
(k 8 15 0x2e4a51452de562e63a4855a285191724ec8d22871924655228502284b7a2848a1d3a832c252d6eababccd90e5eeee0975faba3c476be244ee15a9143aae274971422b53a875f8cb95a9755d5e3249d1428315a4753abf5b86492d98a22d513164d1488d4c64a3d4e930a15c9619884bc65b2374d513abf8881e5724ba1c5c9535f1729917e5390e4b0875c9d63a2fc8f1b2992c6a1232a9418dd2e490a844798719488c50bfb0a5c509ab5c93ab70b65b8d94bd5c5fac258a9e564648f1872156a8c588ad28d7743919b39192fd6e57eae17ea1262a4b254e28460a9c438c953d8502304a1324649bad530eab88d4454e811822b55e73a288cb0c4c56e21cdabf28c64a9d3a2aec31822bd92a74786cded231cc8c912555435fc74594735b91953cac50a329130a409318e8cd8cb248aab5728b))
(br 153
(k 8 13 0x2748321c5c93a8f4bd6f106b72425c9822251998d9c2e53e1bcb0a335f47d5c8ba62ab949504b3cc68a2c35f15fb0c5d672c3574792d52c28662d759c8ad5d723754922e6bcc53abb14254a6222a96b646ccc68a29ab76a857d7c5dd9cb0c5c5d95f57479153648cb244b97e59d93314ea4c364c9aa94920460b548ca74b9b385b90ed522e4ba046ca744bae54229ab5c5c4e97367988c355c2dc5c9747a6c96a3257cbf3b88cd2d6e4651523498a850e2fc4adb298ae46ca3d2ea3)
(br 138
(k 7 11 0x2fca097f4512eabd4c8f0bd4e82d657496a828aec5d97e7521db248d4f90a84b09aa17f496ca42991761231951553408d94c5aa4bca4cc53a48d1eb125aab94f9a8afcae9228535a09415248ca928b2569b11abb6c92f50c95af45f92e9998ae4969439092d9885b9375313e5dae682c1)
(br 144
(k 8 12 0x15a95a8460a442956e5f94355d5e3255753a2c2dcca53922aba4c4c5924895a286569b2569695aa32569e89b968b72fd23458ddba864a84ad5789b608b4abc64b3450afc6b90ec31b264aec5694ac140d846b98228576284d9448c1a495f374771ba91cf427d828d648d74ac9892637536c96a8d72ec6bc443b94e4b8c18ba345f976a3408dd256a1304a1a9e2ecee48e7a45d1ac939d146b9463254eab86ed5d5b1bb5113b64d249dd34abd0ede45d7b1768fa9c5d8ada1d9c326be4ed176ed5e8a0a757a4c9b122c3286a6aec4b9ba27e5a91b06c28f)
(k 8 15 0xbd12e47b14ac88f3c8c5548d727d12a118a5e91e4ea649d91a5554235d2e30c955a89f30c9b2ec5fa8cf225c8d548bb4e83acaca1c744ba7c5092b5f8f26693a8b0875ab0c5fe564ee3a4fa6c5954a4f86d4caee62b912a25c66a7d1629b2b27d464749f4d976584970da3fa748f18681548b92d25e99b6117ed54c95b35c9da973116a8925d43190a55c89723a9d5b88725c5e8bfaaa0c5cc745c96eabcad4612eaf106bf1aeb74985bae45ba0c4bcad362f45c942a513252cc576d91ba584a1ad8b0b66b256cada46d9a88a5b65692d42f68b25296b4a8b612be59d4f43988ab881b4a24ab9b2498634da5c5dd1661c8c53cc6922f4ab94e812ce8f157335164d976b9a0b244ad6e23c44a9d9228b412973128b114f8bf13a3996ac916e64a568310653a7d3652d8634e4e91c4e9748b89b5b94e730822ea7d76c1)))))))))
(k 0 0 0x0)))))⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem bundle2 :
    ClosedState 112 238 (0x80200008000000000000000000000000000, 0x288c0282080000000000000000000000000) ∧
    ClosedState 112 238 (0x80000108000000000000000000000000000, 0x28ac0282080000000000000000000000000) ∧
    ClosedState 112 238 (0x80000008008000000000000000000000000, 0x28ac0382080000000000000000000000000) ∧
    ClosedState 112 238 (0x80000008000000000000200000000000000, 0x28ac0382088000000000000000000000000) ∧
    ClosedState 112 238 (0x80000408000000000000000000000000000, 0x28ac0382088000000000200000000000000) ∧
    ClosedState 112 238 (0x80000048000000000000000000000000000, 0x28ac0782088000000000200000000000000) :=
  ⟨(br 116
(k 0 0 0x0)
(br 114
(br 161
(k 6 9 0x101232499c763232718aac6494c94e35cd64528dd46592505195b8c971cc4688b7808b792845ae498abcb719657af6324c4b971d146ea4a1ab254d848afdc73b)
(br 143
(k 7 11 0x464c938c8ca96bf3745059620e9625cb7458abadd36b923264b1452d415c9c64059b6d0c328299aa6c96595745882d5cc59c7334d9231194eb24b0972b7adcc4b5939a591956d4b4dd8c325196591630d63233574d96d466961865e8d15bc6498c0468c96b745)
(k 8 16 0x28b5512358c5c9427330d5627ec34d917193164a5231577bab882a6c4fe32abb1aa7312f68dc94ababea991db5cf44a533aa94b3746ed5e4a16f3b1a3534ce6216f019e8c58c96e982ab2629b316bdd5c4b9834b8cd9c30e4a4067a58553162ab98dcc2d545aa8cd56461d1458696ab91d12ec39fe2c157398e97dacdce3218b8cc7423abd30e33591865ed167a62c5ad9cb98acd2d86ab23aaca8abd92919102a0a4a2e5738cb0c6e98b27f738cb2662cb1725454707d8eae6324753b9291d2fc5ed153b9e84daac8c96ec90ab5bafe62e326a505119287325e32232c314a5b4ed462dd06314a2c6462e32b7458c32324d64b590c38c8c392d145c94a21d93316593b2d49dcd53d1aa4056e276d158c945c84bd156f19232529622365cb4468c656f314d9254ec65cc5c75b)))
(br 113
(br 157
(br 155
(k 8 12 0x41451ab456ac45696a9f27a5696aab0a127dae2a572bd0ad30686548bfa889325c9f69a945e9312e5922f62226cd3a396d2bb431224fb4d4a20ab11aebd17234cb95ea7c4d972ab125416865492569a974213e51ae4a2c246a9829b13e4db5c51a862ada6a5db9b46b82cdae5caf46ba7c5aaac388bd455a635ea24f552a5d089717a52acc5aa7ca8a8ca9ac6abdb95c5c8c94f54a2b4aeb260a50d5d6e8d7324a1a95ab4916a26cd7137b349a224153d13ebda394341456d44a934d4a99)
(br 140
(k 6 9 0x12db686b2764abd1454e8b1162b5304fa214c143c744f662344b50995e993513063a9113a375525992d5895951c8eaaa4865ac95a92560a6c969a62649f4b88728d7e27c4890abd2d556b9)
(br 161
(k 7 11 0xa32a2ab1baa90a3529a2b10dd4791db591d3754abf0916e87f515a2b30d14d94ab52a26890e4c52216dae4c4d152af46a9ae5c8d5374b98d864a6c649756e93d69a94b9929152e65f6913e58cd7136c5ecd26244b935f1e58d1b2032f528dd35eb2534dd64d04374ad528c96b9722cd592fe36344a8983751725a982bf2a33d8e9635442f4be5dd7ea52a25fae65f55)
(k 8 14 0x23ac925f411362fdaa6ea3b550c96b86f4f88f5584eaaef61926f16a64e1c970c94d972abb6905564566ab7b2ab532ab57698c7304d71ae55a94acae5522b3632a4b1aaf6d1595d6ab7bd1949564b69921f5a7691a635d4a62490b4d365ccb45290b5f975519895eeb355bf86f13651e1daf2fc648d7469054ddb4c5aa6b7252a24d9522e56b969055d559aa92d2a6bda6caaa5aa925a9caaad3c590947484d04b697f051725ecb6ce28c51afc6496a9b0b65faa44ea5b51adcc4586a24f98d5695d6ba8e2fcdd2f64faca4951dc5aced3b48a5355652b7472b654aa2ad1729f9697b35d672a2b8d6e824b498a5a516fed317a98aa4416feadd46ab3d))))
(br 142
(br 77
(k 8 13 0x15b1516e91286a289992b75516aab51964c56ad31622dd6b1915698cb42cd222649f16252b2d6a27d8edd0974a9194e92142425cfe79212852755a2950924a9d2456234c97adca9abe632ea9327c5d4a38093a2347d58e9412cde484c6499214f8e56a08c5692142dd48a9c4a50f24b93a428143c90a8742556c913a5a9ba26287698a5418872dd2e254a555ae45554a4e818575979439092b555a897d54aac959296858ad632c1)
(br 85
(k 8 15 0x8c95d4e497d1521a187f34ea699a4427e0a3257e1fcd64ccf27d20a5fa945157eb90e21a66f2b827424fe2d6574f8359f4ce62d9b123192a27f34c6f770c9192bf192953e93920a5fcfc9097f534ccaacbd222fc8d166d35292f4fd724f448a723754a51573430dda189569d4c8cccf3e242dd1835523551242d30b59fc66ee5f13117e97d0c47e0b3f1312556e69a32469b469dc46ec25221932f1a2792c49ca5492a62bf3e86b2c48a982bf255724c48fcbc5c91abf1a69552d8c2aaa2d8e5e2be7f2be96adc96a34254bed3a9891151649315e8d968c14a297d9cb74be93dac91564d7c94a8a5ef16236ee4bec75527b19a19054b4bac666687)
(k 8 12 0x2b45191eb118e27aa34885fa8caebd1464b86305f489bc815fa64232bd5f848ac5a63252e931ae31cbdaf92e9f2aa6ea62525551baaacc67ea38dd24a172bf94d7caca7f55a1c6c46a326993d4cc8fd1ce625b4723282cfc69d4dae405194c6c68d933272af905a9b5c8f9a68c9ba8726363bd9ec4f8a523ca32f85aa5c46a8c51891318f68f3989125c8491aa328625a7eee3744f946710975293ed32871915a4793e2fcdd4b54a8d43b2c5c97a565622c52634d2e12d2f598c1af49fae53e0fe6f1622c4c6bf0bd5fa4c52a5c64aeea313d5ea7ed6234b327e362b4318f6730c666ebe6dd9f5dea6263c7a3a1d968b)))
(br 92
(k 8 16 0x136adcdc14b375f93751c54a0a7edd15356e6e4de932d058cb55a4ddbb3d27a9284fdacd622aa13d8a32fd16d72ca486aa28721928b5d1c92ac49fa92bf968aab74b292d546aabd9ecc4b39093e8adc852f5f56d468854965a4bd21ae92d4844da44bdaa67a2fd214f44fa549d8a89ea14978a39ba7b150555765e5897e9ec954a2fcc917ed52ce46e6e486632d26232e5e58a432513e2c2cb27eaa4b68f3d5e89b27a25cbb6b13e58b245f93ea527b476e89f4b4a324a9513252afcb5a5b215ad144f4a39689ba768a276ba2dd2d0c242a9496a762a50cb6aab2d1926b95350eab2513ea39454b6ab3d5e89f1824e92faec94518975593f2d5a9252d569123211225ad742ab6392a5a90d15bb59)
(br 152
(k 8 14 0x2b6b7151a6a5ac91422649f548bf192102995faa454932b31a62fe8ab14889f2ac9eacca39a264ac536dd12258848afc26f5e54522c982a74419225b49d64843aac4f5a6b313eb125aa19a6122a9aaafdba374d325a5f89d559454b552c992a94544ca546da426ae2ae48d45a253555213952124d94b3d2722feca50d4a484a9aad4dba1ba68d4c9ca8e4a28f6d504dd1465baa2d196ab4698ab2c5a25b4a0c94b6cb59218f2f2fcb113e64c95051064f88934d932d528b131c1a75d5153258afcd10fa44b2522b52a65b53db593d0ff6b458612745fcb5254f6b62435516b4513925871214c215a5592c419fc99a98ad4e547052424868a556ba54d599cc9459672a293951551aacf522275750c2a99474526e65ce4ae85fd4e8add2aa58e8a59673252a65b83f5495369aa32d0dd9c8d3a38912a6aa6bcf54abd)
(br 107
(k 8 13 0x648b9adce61255eafd27431a625abf17ad349852c94b741d4c5167b4712da9a8e51c56cfcd76b0d3a98285a24f482a7d7a589833717b53bd92d0bd96d4c5b97b3fb59ec4894a66d66589374b55a224a2a743dacdaa28c91274b124aa92661bd3f92871504a59bab59214b252b315192ad60a6c2055a132bf4993e2b4a3305362fe252bfbb8bf0d8c62eebd49d0c49cfc4b57e4dd4f1627b2923f2db5a2c50533a184fcb67a2aa9eb5496af44267aa297d8ad848a94582d0cb6a8aacd366e4855d27f2d13620d3ec925aa1a7e2b61645afe4b5b)
(k 8 17 0x35494d04a4d4c505aa6ed1ca494658d6b5f962376b33f1465988aa9ad1828ab96816e9baaa545bb45aa32468a8cb08b1d25a305236558a34db5465ab72d568b32fc9ca5aa96ecdc9f8d11559bb24c18a84fd24d12822d7555f9294dd215b966ad6a9552c7374fc5fce5bb4325a4e905304d95285595396b4496b055a242ab26ec7286b3132bf6ecf46892d9e84892a4eb445f94355b7468a92d59b8aab544db746ea5229305978dd99d0c31c6eafc952c6c6374bd398a9bb8dd2c46e9ab9b4d9052fd5660c9b658dd28c55afcb1bd9772c6b7371a22ccbf6e8bf6a891445515ecf43749794659aa8dd5c44bb444fac686152c93e88726d1e28cb159c954b45))))))
(k 0 0 0x0)))),
    (k 0 0 0x0),
    (br 113
(br 94
(br 92
(k 7 10 0xa91594be8a27ca990c9449d526649090ba3aab3fa294526755a8cf44293a376431d13e9088b518ad2948ea649d5f8bf11a879193735c88d5543151425894a49e2a276a34284ccd68d0f665a3683548372636b29498cfd3b2d)
(br 142
(k 6 9 0x1332a69ed0c2f90751083439253e86ea0aad1467d48a342febe96c9cbd9761633f9d927a195f99c645d8f6b7)
(br 147
(k 7 10 0x359bc830968b1ec4f542589529316227445a867ac309ea84ada0efe4e4832b57e264a32f883232bb14260ab42db253947a1c9797e48e2a48cc94548511aa09d67a56cc917f4113b19928438f6a92b5ba91262a188b0be87262bfac8bf9793151850e8c854ee7aa5)
(k 8 13 0x123287212873913f3f4cc8295b4965a9cdb492a6e4967224e7e99d8c9293350d764b533b59334b543add645da5a42c8d4f9195886b2ed5211a85cf54345096b1949464b65cc9fafd37359191fd7642c9d27cf73b142a8a32549554167227ca190a7e999634ec51a7a9927a5454582ccc8596e42c961e48b27a9d3f8712d533392ea0aaa9464b7258a13f933211ab92c6d2331232544a9919194988ccb56228f3b2a2a3cc48cd164249450c155150c829ba5a9fc96a6719ac8829e4dd1165da0c9d92d8c89354a867ac324a9e8a15665a9fa661fd3d619510ddc08fa65ce53346c9e8fe28d375496e32d33a8cb66211e50c145090f3d1ae9bcbca328e9c8969feaabfa28a311c9895abf0fa44aa427f0598a7b5122a4e8938dd0e76a5))))
(br 90
(k 8 13 0x13919293893cc5863054b2d186988c993c9449d370d26e96a3ea4c749d9514c427d154a24496c74b6aaf3151447d373b64c1454a4e404cb609724753107f6ea443fae532bf13685a4e26d6e4053e4054524a56cec92cc5274759226d27475824b52511f4d9254bb248ea6496a7d73210c9265365b93b4f896a6c4d9cc658b9b991d418bf5e20c3d92549a957e58d318f89926c4fae4a88c12865aa59bcbc2952792931304c396846a94911a24f9f63ab1)
(br 78
(k 8 14 0x4c442a1c3a90a4de8a266c3294f24e50f3d17242d4abf13ea2cbc9e97e97946374c1b28bab24ea3050a4452f236bf52c34b290e1e4879e97e4de5e2eac91baa5868c3262b29d4baaae8556cb48694a23424d92bf28eea20ca0d7c52d246e95baf9072710a49c6c529bb39ac8c30d9b6893938bf9f8bf9ca946bab67a24c4f89f52cb44dcfe5f251624ec8328586848b352959143091269ccc448d8652d1454cedba4cd39272a2ebc96a738314228a4fd78a154706391425468a98a76849949c94a84d5cbb89b50a4593051765b8bf2ecb7508b72fd1235d0927f3b143275693b13e8726ea323e50afc9dcbcafa5b595c8a125abf17e96a1c52cbd822e4972844fcbca368c549d8d9af95f3660a57d7e46c8d26d3b9b9434ce325b460cdc60c64bacc65b1d)
(br 82
(br 92
(k 6 10 0x42448d0e5191f5fc549e885304acc7c4ba373125f37568a32fd1f4de2b2d12d4548fb04a9ac915324bf978b6cb53f9ec946497e3065b1d)
(br 96
(k 6 10 0x23e2de6e43cf432d42bf2829bcbc939275157e57e5f0d10e9ca5e2c64647c9eced7e2fe6f252922ff3b57c4ce775110a9dc9e7a9b8d711b3b5143991b2792cb48fa92237435f89b9ba5b1d)
(br 100
(k 7 13 0x214988e2809e48490b050aea32029392dad92d4d86d1e6161b4799dcf44ee2a26e5a22e728f89b9bcbc4ee164daa24b5053c90b2153b09185c149c9e67ac324a8d842cf5252349dd4492c9e5a46e3ab112e22526ad8378d8711fc3f8da632a2849cca39dafc47d0e23e7f0b68fa1d121e43c96d36bb13b46ca324d1e21a1c65a5b25c82cdd36a9)
(k 8 13 0x2cc8f0b749e5aa10b15691e9712d569374b5428d21254854cc45bcde8a57cb72a6722a5391378490b49e5a5493114289406727925aaf91d2a67223e4e87ac92734654874939523721254d5498891a1a4e54ced7e2ab0b57c8ed0c4d879426873923b3315b849172728a26e0a56c9b3c88f5fcfc4c4f2548cb50cb67a2cd4313e5cc5faf276bf47c4dcde5edd12e20b2d4385d25a879e8575189b9784da3b0513685cf496cbd6e136246a30528d664143891a2b5424bcb562d1))))
(br 70
(k 7 13 0x284a928a8eadca2a129f26490884a77551379da4e859691f1d496a163a4251d2a31f242a0d0d371b29f172b723a998a91f4b4aca14b12dc9f92ab4648c92de122b4a910bbf8beb724699938c98ec34429522851d5b856b74d14c88e94d84b456305)
(br 86
(k 8 13 0x18c31a6d151368505b4d8a322cae1ac39a5c2da3e9b319d4519360d29b31a040d70b49d1e1f52e6f24e8d92725e765251d4344e4b63309a3aa5c834da1c4d9ba1bb2d3c88326ca1908790f2dd48c428796ea867a26ca92429cb760ac3097a184392f2d8592d93ac421d4217723415221cd1b4b8694bc4292d979ac6eaed36b723a6e89e9524ee72dd8291d8aa648aaae35d314251d96885137379d8d7475b221411d373b20b09475a22870932a9ecc485cec65a771d6e8369a5729f)
(k 7 12 0x26c38a324d966911364fae484a422dc4525e6d1f68a174a2a12368fab72ce0a4f49f2cc90ae4eaa121249d25439455b89b4984dcc49eae482a4b3b4faa4938a9a28b709198aa60a244b93aa64449455089b54893a84a91427917287ac92d0875ba849926693972a99e84cebd1f4de5e176c913e27ab72cd86a116e9921661922b109b64aa60a85)))))))
(k 0 0 0x0)),
    (br 114
(br 113
(k 7 13 0x4f9315890556b0c5b88f93a1c56962276ad2c586142bf939198ea444e9461229f1969da8c9d648992769f6e92d47d062572d2771f4b8b713298c64359fd2750ae4989922e52e32d0612e51cecc35144b98e8630c4ed7f430b6ad92d95d44fe17f311425ed156e515114751a4ecad30c4b4a1a2aec41ade4ea50a12b596465829b)
(br 97
(k 7 10 0x52a32869731f093202991568982a5a49d3323543648c1cfc989822e5073311293883304c597297a2a63438cb2c65a324649885157b338cc4522294579135b2231b159489133b808cb4051f28642c65723173b4cc9aab654cf65154345c7d62bf)
(br 81
(k 6 10 0x47ced1a295a46af143658c929656466462564fe32c92f4edacae42bd92998873b464aec649daab958d12e4ed91cc43266646486a32c92c6571d15b49464cada2808d1324ab2f5973b)
(br 85
(k 7 13 0x41d4c98a7b732035b0b72361a2de033320292cec9aa4a4445cd6e3323112568b71bb195ca022e5011425ec657e2e45ca848cabd072b2769291995891414bd13164c9d3523295c2c8ca1a8d999670aa46ccd264352b11d95c2c80a36a6cb0dd859272635b8d8d59593b16f2bb18b940480d6c19a6f2be0acb119858c16a9632b99a6c5ce76284a5262b99189dcc457a7294ae6a6ed)
(k 8 13 0x6ecaced24c959da2fd1f24982374ed0c62fd4b31216b92571db4852a0d231731f10647d0c509016a943589114354abf3b68a11964afca1c7ced90aec304da2a73b909511a29ea3f43a2860a4c3891aaf998c111a49afd19768910bf868bf9890d95a94a0a6254656768a18cae4b4aa64c4196329dd168615c6f99abd922871923ea512543c9d1d1434b91eb95eb2c6ea32434ed4f9193b55e24ca0a8468cac98a235b3b4829629f05880f06b58dd9d8a12dd113785b963333d85f294b149afe3624c8d2b45fbb59656c8f9da4ed2bb495b3b68b6328a47d62415aa515315bd0d769b)))))
(br 118
(br 113
(k 7 11 0x508a1126bf56c242dcad848c193a1c4e96e484cb5aa3a84a4e911a6475274f4f22ec50c24449432d0ff275f8d30fe9dafd0e4552a51a945b855676b569863254ad6589118c18e7698a4eb52dcad6493d2772114a7960a6c5e891648cb5a92b644abcb495a3b1510f275f94632496c54b524496b06b21970925a4bb067ab9)
(br 133
(k 8 13 0xb91b228d1d27d72972b24c98228d3d5caac256d9426b2978b9518c12ee42a10a1849ae142cb5e8af6684c6c2a11968f212ad2e6426c61224fcc6a699a6d83052669089ca6d8228490cc495a92b90595ccf65a4c44067235662b9aaad417b5f9992fb18d9172509b42f4b9b99ee9a2d4b92f4479734d19b31448b53549eae4508a35cb3466af52e334bd2ea4fcb521adc644aa7a908b94592613e90b053623c9512b2f61290a846ca44b915384936c15db74999533292f9597a26ca148893156652f484a44da2d34320b532f85bc24931335da6c9e89190aadba28447906af242912428495398a6c2db358216a9b12626cb641abc2460a4e4f22452a0f248d0e42ab4486b1725715a6f0795ba6c478c68b12a90ac620295a9aac50a4d2ec9)
(br 130
(k 8 13 0x15b0924426e624c64ec116a60c045d8af558934db245096156a424e6024e44f55b09609274259224c6099249aec4ea8a8b1926091aab69d0c49e0251e7224d92425274e55a091b28913d91aab24e96a7456aaa50d2264d145be7296a4f536986ea845655ac119223cad60abc3051a4996e9b0ad509214c84da8490ab582a50ad699921dc9b23d82915dcec5a93223542265214c44dce58226d92374c10a26e9312435b60a6c26d829129576224912648ca844ec994db0567331322733b56d6610ec91124c942af0c993a44a55594723)
(br 128
(k 8 13 0x11b3309399860cceaabf09799c6444a7625cc124e66c919295aac4dcc119a2e676ad99719262286764ec7badafe66b32563042957ecb1935726f499986096abf2a6c99daec28582668cd2b2c28c12967a4a99b555a8a2aaacb183731769baab3b64c6c336e65cebe4c656354658a12cefe2ff168fda460a3e485422372159dcc586428dcdc5a99b559d8752133d13ecd19a9ca54bfa989ecc4c115a6088d2b55e8915a9eace86d3)
(br 132
(k 8 13 0xbd2fc15ee6cb097d16c6bb07921eb255450d8d7e56cd39eaac2fd56a30a10fedd28ac95d8d9cf464a54a35584f0ad2ecf4488dd9e9e46587b2457a64a549e8a14da56cd69d4c9c8b39e93d2cc5de7aaca42ab1969725e66a866e0cbbb93d546e7370bd9bd7ca2a7b53698dd25f3128aaab04a29564aa5d931b242648dd18321559663349525ec92be49aaabf65857d56bf0bf5db765624c8b2c2c5aa6bb27b1b27aab23655dcc2ad26a38ab54d775f1964f957371926097e66d55a7430915bd4324c509935365843a845092e4d8a549ab450992af69896cf449a86a9b2c608f23250ed31931b558bf2b51b17acb59859a43af122a28b324e423752a9eab3371439b9665b25e51642294f24ab4c5c95aab12650e8a50cd3bda4e304a1a9345b1afd773b)
(k 6 9 0x26d7ec118293b2498937306724c5a74319298a6e4757e32d662332f4f46094abf5dccc2ae7a192ab5f95b2ad47230659833928b1197891b64aaae739262a2c467a4dcd926eb912e98b26b31b))))))
(br 113
(br 77
(br 73
(k 7 10 0x23a9da7c4f8eedd092339313b88d1dd964c51d4fb2427c4fc756a4e91916a52c945ac759234c9127dbab10856486f4dd96ad0ee475a26b85f344b616ad13266eb70ee2548d3792d4766e6b93b2643393ab128437992a56985b4dd6ec1)
(br 79
(k 6 10 0x2628e9dc58a445aa145a85acc5a26bd7c688d1244d7508d11fcd21fe226f16e5691d5a93b214911fda2235af3713bb38953b8a15993b08aced92775a87744562d3192569315a97283)
(br 61
(k 6 8 0x12ab3146b51a651ae41bc972c8eaa50cb5aa643056a4b4cb6eac4528b5245a2414916a8d1305aeb7)
(br 49
(k 7 12 0x8d4c437ab4b915a988092356ab11ba1dd6a9916a3c8a4ac51e164eea52ce8d89916e7696a228f8659bcce2345894a61e769996ceebb16216c6f6a982b325a64b5c42a3e324dd1933725a979992f24f2d44636b7)
(br 91
(k 8 13 0x2b731042cc4b9adcb484c451f23686965a192735eb78326e47e5e2c64e3748a8d2234ef491928547e864845f25e8289c97999454c45a9bb27ade6c989ae24331426e62d5191ba9ba16ca26f830896aa3a9110da2db49bc56921bb9945464c6c1c66f631722ecc935e635b9691d354b98fdac5ce7e66e4e66e5e344d75ee6e35cc18f8d74dc50a1449f369b9dc8ec7e86514d74545ee6fb32626ba4f9b9983bd249b8d79992f8aa42a128a988856ba4f2d11a6e94b11ad86c6ba325ccee304d550840d246d182839684c8da470da26912830d65b429312e63f0b)
(k 8 14 0x11534c5c933648d352869b24a534cb451972326126ba84415624554a2cf1d4c509648954c66629509adb2c8aa666ec445a92d529ab1f1762d4bb2e65a8894232498a4ebb1315d9a6b96a8bb2d532172ad12ab523e50c145d9a6dd588cc508b9468c1408bb14660972a14459234c6bc7c6ea8511588bb34d4a1b0955a9a6345762ed463242d6da27b44c105b6e9675ab4d622d53228c51b24c124a2fa7ad352cec5892a4c83cad54a162d1192b9519af0b))))))
(br 92
(br 90
(k 6 10 0x992cc3b9929f11d4f92d474c90ee64a7eb297a544887f6183b9fc9752afc4ba3225daa30d924753225a774fc844667e3544f9927f0de52c2d279693aa3)
(br 110
(k 6 9 0x29525286aaa3a2957e214d994c429fd5b9ec244f9aa1fd3d848a14286d27d334ecb4509254b4a14e8a184850a1d2f4286549523450d54892e26355508d54953f21)
(br 142
(k 7 9 0x2645f9923048596ab44c8c22fc38b25223250abd0a1b057e10f15215a64259234c95afd1b4be5aa50772f44fced9249d3f8c87747ca8af464ced7e21c5baf4854eda62c44697eacd3458c6ca2cbe5a9d)
(br 146
(k 7 11 0x2b4a317e6d146611455ea449f8a38aa145fa7e46d3f52880cf448a23598a9154fd1baea742c53d5286d1862a16298d1458a3f5717e8f9fc8fa8d3a274a31a6a542cb446a7a2de5e47d7e2863ea952ac112a2cd7a28c8d25d5b21)
(br 94
(k 7 12 0x2fc466ab212aa9d93b5fa46146afb24d30b7aa8add0abe4ed2ba4afe8658c5fa43451a73b9b9512de3f1527e1473f4293f4e885b5c6997f2b151a2a764feb3558a856e8a4fe6355142c916ba2d1e433d23e28450a8cda2546d484c206d64a8c69a950a47cb11628f9743292b4d25652c445ba153b2d)
(k 8 12 0x5197e7d2328d26280d748486db69094851a4854347ebb5510a50898a851f90d348c8a5608a1146859089f285233d27a4c51f1773d529a31ae59a15424c51f4b86d23250a15472d1165993247d214b9434853d4f9094b5462849f0319fd1a18d2ebf09f1b67a9686d46a1c9697ea35285093e182a526cf44fcb4508a14f9326d12e5f9f45089735d3e8d4a8215926b097b38c9aca1c368ee48afc438fe4fa54445925fa8d3b15242524cb1558fafcaca7723192978a8a5216a314abf10a8311642a345ba628f8d265a5e5aad))))))
(br 82
(br 147
(k 8 14 0x7f0933fb0c3fadcb316e7b42c5b9462dcc318d7f2b10e5fa46bb07f5f9663d84748d762d4831861dcc6bf958a3858b128492ad4515764453a5ab7458c8c3bbd2562fd922fc31cac5faee5a46d5b1edba2ecb79192527b2b17b232929e93fa2b743ba31255185a9e4876e8c3284b324aa3968b191a1451915494b3c757e27a92afc8aa8492ad68221c3cae6b30564f6928eafdba2ea59c94a3ae73d969454f6473b083222508914ed7a875f8a29bc246765f5997350cab8c72b2725da576717d6e4944a97d26d3)
(br 157
(k 8 16 0x6c96b2d1431524b3f14525671235ba5163a6a8409a25510c9d17ec11aa688bf6098c2857a64937609c4508bf60a362a2d50917e9d304649ba71146324c15f9fe722ecb30c12ee8a5dcdd489c4648d55f9fc5f9451a31dbca8e3062a8d8dd0c8e9aa2f48a9826aafc9ea661f52d8eb24e241447a6ec920ab513dba915a48c98eafcfe4b46add43062b494cc6096a5fa5b1d46d444792e1053092d3b92d9ea5d861bca14f864ab447ad5470b1661b8872cc972385ea549712258accbe4f48edcc8d9aa475155ed0c96a2a4e50f2b5f9314f45f8ac389b49ea649cd26ce4948ec242fd831517e58cb66ed3)
(br 142
(k 7 11 0x10e4f9845a97e649dc27d924e5bb3d1263050a4f8792d296b26a2711458d859c6e6e5553d9592d998bf13e4a97f1b1825faee864145db248fcb6a27f0ddb48b3308bf10add3b8b32249bcccf630cbf1bb2d9586ea2576b720a6e8b5a8cbbb78bf1828ab2c5a946930c168cb6aa3050a2d53e8d149496d2255373091a3757b22cbbb18936ac68a353da18b5af45fcb656d3)
(br 162
(k 8 14 0xbf12a5fc6c30eab5b20a80a7a92aec254b3096bf8d8bf95884a55762c447b0c4aaecb312560afcc65245ea7c5ea14e34327a86860afc968fac9388a330cb3122bf21abb3fd446e915416022fe1a32d1b928bf32e6e554b32c468ad6da4f5154150da88c114234597551b25aa7c5196685a1a345a96251d264b90525a9525a9eac58616ac92f53e4b4b151c2c9b9ba08d509765e176d925a46c9ed182882b4546374c1438b5305621421d123550bd489ec48d6c3b97b2b5fadc3057e1babf43a0a344a11a93f48c5fa8f2b0bfa4997434dc4b96325b493751c8a8c12c65b2b197439e88524c86a8482a2acb16250cb51a21d1b58e22d3)
(br 97
(k 7 9 0xbd4149e97e27c97aca622569f214e34325a25ad9828dd4f6123753d9887b2af2b56c6ea7a82b64c1acadc969ba4e531828a14c448983599e896a4a9706a3ba0d2a4f50558c2caca123744195a5d13e0a1231b14315cac5e9ed7e20cbf15a96c252a7f)
(k 8 14 0x2fc6edac8b20abb16e3fc8c34c9d9ea1b2b27a828bb4fd0c2c59269c2c17eb5aa951869aa2d4bf92c6c3f90d4156e4f6a3332baaa943216b79c90534ea33f16a5d93d4289f09d5e90a344b14fcacbb5b87f2d464a8e1610ac91aab71930b1925f9fea255c87142b569cb43693e2aabf3f88dd7da646d2b256835b8d327e162546c9bb3d2c4deaaa69afe861a65d8cb3ccf464c146994327d7659a543460ab108d1fcae1fcde55cc649afc65a8f662ed67286bf176a3bb8c91a69525aa320ab117634c96354f649afec650c96cac5697f0d28e5ee573d142588e250d3dc28bb2dcb12692d41503a912a4f8a1d7c995270a346a22ecbf2688c6e8d39685bb767a82cc50f09))))))
(br 142
(br 157
(k 7 13 0x345a69311aa308d518b528d26bd17a6ea642c5a62757ec90b5688d35e8b123cad64a7c1bd462fd261766f16b472042357e69a4d6223cb3204934c8a32c592484d1192952cc8f4fa442fd5a24d462549d5893250cad4fc2424dba2fc935e86f34c4aafd3a37455592bf569194b5462f4d14fa1c5571e2755149c93c647f49927a38711fc5ac6458c9d92c3)
(br 153
(k 6 10 0x3243757a96a7c2f56e3652d4f84eb65871b0c36c8953765a20e3e13e83192953745196f375ecac4a9ba2749941aec5188d365222550e2f5867b122388519f51acb)
(br 177
(k 7 13 0xa326457162931929f17e5e9664fc6c599462649d5b9834fcac5f93e8b105689825f9ec4f97e27ce232492afd6e3244f9fc97b4c8fade725148b1827b1a65faee7e254d18a8a32dc5f9ec9393a44689b264c242b68617abf286953f93f8c8b113abf5b9732fe4ec3126ac92751c37caece2b63e2ecee24c9717a5897695a757e87)
(k 8 14 0x1454c46089f2b61a98a4486a62870d14f9555156e2dcd3488b7b4c4fd7c598dd9697ab7d984fd7c4fb4eee182b761cdc13e916996e5755124abdd995134eee61cfc58ad215a929f492a448746d1cb3864d9d73a495f51e4b272422f490e2c4fdde7ebd8c92dc9f085648c95ad242dd836526e4fb645996e254933e8b72fd0e56586bd8d8244c3649ba27583491bad90de2750e6b8d70d86f35ed661af49fc7d7637427c6f4888d90af448b045893ed9458438e23b86ea451a3767ab10963767a22d1aad11a84a8d97430c96c8b509f5eecc5f93f9f488b7618c14385baf45ead45697a5249142b262a374c9848b4ab458a746ea7c6497a2d49f3f8b146a546ba8e5a161c1af7470d99e92da385b946d717e8f17eb3a4d7c96d9e4f2b))))
(br 147
(br 67
(k 8 14 0x915eb0c409a25e8dd4aceeb70ba968915e91a2f50d4aafc5e926454afb541f8da1551ebd5f93b094af9065144b570ee348895e9b411d1e324ee9122b335d95f0d5379a689202ad95795afc489dd6e9d1194e842b756e9925a9185b08ec948d86374c95b8630fe4e916c9142c30f2b712245af57ead0d94e88923d224c8772fd2a1765bcb55a2ecd324c56afd7ab115113aa0aec19caca0ced9243490b563227450af41e592ad2c65aa3)
(k 8 15 0x90a2a1fdaaa127a9928c3d9622fca159946951160f32b2ed6e8589528cf649a74648f24ac8b5f88b4b542ad0f6518d55b85daf45a8b54e95ab71155ea4c992c84b18c5ea4eee2845092abf24c34542b71924aa8cde2dcc934d0a0d35ec95621ec7f15abf12558932b36ea444352a3053a28daa27a4cc54d512a28d622156f2d568954f5bb0924a285ba1436ea8499106ad908b3246ad0dd5d8bd90919374f2a19e80cebe1c6461749941a3c5a9fc50916774a89ea3c5e9bb2d2e65ac95622f4498b53d8dd485175b08f17a4a9ff561f8b7498a13bc6c849ba56eae1f88f4a8dd5895a2f5432b0473689d1feea464dda4ced7ec3))
(br 132
(k 8 12 0x2849912d68ac49eb242ed424dcb3688a1146c986a34608bf2ed922eca1b260a176c986a5450a0a2ce1a9d1764b5232469badc4ba7da24ed432af3d4dc9ea764ee6f1525655e7a28d0b3f9554696f2d142a196f0d64896b2582ad04791a34d2a9f2757612c64a7c649559ed0c2ec9650cbb9e9fc42a355a0f29f2656646c7b2ec1e5055086d569335520a648c94e933452566489f5692b4e932855bb74374bb4e882a74a8a8695598a1a54b32dd3e2dca196e2472a4b149a1da4249b2909228d568ad11b4917e3fa5546d5)
(br 107
(br 86
(k 7 10 0xa14147f0459c6861ad6d10b595b92d3fda4a187f366da5453312b3fa17ab988d94cc3fa67951053fda6b24b0bb22b595b92d858c930495a84ff3d12b3fa8c45905b1ada48cc9306b21b36310a51d665a12a8ad666628e7e8d)
(k 8 15 0x95a3e9b9a39695b20e7a0e2911fe0aa10d342d26b12161ec8b1bd221ec8b3e89158a7c698a182a1a992321ecfe4f889518b34cb544b5a26492d5889321645a7c90a657a4b4c32cc9f2643fa8daa850bf509460e2bd4f882a849f28e5a2c45b9636350c42d6e7e4ac4f962bd99a3485a5a2ee2a829aa494bf25a48c156234c6b42c829ec48ac53e1bd4317a1ed426a9fc99a2a8d5994695216498d13688d47d2242d2b3f9464bd3723e5087769cac8a9165dd0c494d5958d33d977239c8b72da989b464e564bec62c4d91426dc792b3b93749d142fe569b9fc6aa8e5a2f48b13e7b2bebb17b4313e2dcf65dc8c3dd6e7e2f44acac8c89591aee669d))
(br 97
(br 63
(k 6 11 0x25c9312e9521c9597a3dafc21a4227e5a12d3b3109d5b89d2642e90149a556a20c48a553e48d67450610c11a8c2955a8b5598b518c5faf53a3253e3255b5908f64891a6f69184775a86b2b57f3b)
(k 8 12 0x6acf45ec14c928a374bd4e8954f5821ba60cec9d8bd9ed6d33909574ccbd9776326e9897f5b1ba92cee7e28eb528b332565dd8c56563d98812394dafd6c204c95acee5b1927257642414bfb1890b749cc96b2273059d8d5176dd4dc9cafc6ab268a565451ba5ec845e9773f8c9311965aa622ecad9db248151c5689d6c9394cdba60d64c7430bd5093113f5910647d2f21159478ee955a84f92c64cf55a4146487c6e98447926409dc6e95b3d58c2c90896354d9308d5264ee8886aa7417eb6859e83756ab126e42cee2ced3050938d8f625ca195afec621450b645aa424ae724ae669fb74c1ac8bf17e184b34b976dd0bf4eb543554227aa16ea144187758883908935fad68ab7))
(k 7 13 0x2d45eaa2710dd828bd4e89927d6a2fdaad313e2fd3a7f1a70b1aa9e8b185adc6a9ba2ed2f43925ac87134c56add7e375631b0c932ce23f89d8c9054f56f3309f6996e496ba43486ce55d5a8bb4f4b1cbc4f57aa313abf2c68a2b705217774eea33f24a1970b6e8dd648a32ddab21)))))))))
(k 0 0 0x0)))),
    (br 113
(br 147
(k 6 11 0xb929495a76ada1c959ec5889d56d7e930a1488995c8d34b54abb0b16090d5a8c918d769b142136d313d9d949adb26d223b3b1bb394f6e6545498c9672e5592553d968a1b253991aac2e65aa3)
(br 157
(k 7 10 0x1395444c93d2b4fa4dc64d55221835543c245693a274aaab50e166d32ec47956c948c745157e2fcbb96ae409ebfaa8bf9b85ab2e36998c151cb1cad1d0febb96a944a95210e7d2858225e90cc48ca626f5a837b4d66193214b464a5b39558aaaded323284a8a9cdec4896b1b232466e62d52f33658649a7554b490c64d798d769b)
(k 8 14 0xbb1555fab42fe6eb12564dd5a2aa7d2b67ac11374b52a4f4c8ac3394b6aac91435fa52968c99e8b517ea89832dacae455a122d5724b54a484848b1488bf5c97f162ab1b13d54d2f28d23392af21bb90925aa514691b18bd25aa52e50e2d45252d5ab4c9294a5c91b4e56acb1215a92548b25373110e55e7a978cb909214f4b14d8c125ac9292b18482865abf28c609425b8a14b57e8724ab1529372469bc551b25f330be5250e4bec64f5372d5cd145892651539286ab2e4ad0be4cd36b565855a4499a6ca1a1c9cc7c556864e6a693524a8cb5924b58b0fb7721c8ad8d7f1d)))
(br 114
(k 6 12 0x8d5791e18ea60868f22e8651531222a541b2c325969313365a6c85919958c591a8ca5a6254e7656d3b0a1608b12957f319196354e56ab10b1273b5794328d722fd364c54abb)
(br 133
(br 81
(k 7 12 0x13954c5a98a32d633114a5097f45272cd1724c6c24c64219b639c8972fe671903755831ae6a6163318289ca2497ac623e67312c6978cd7ca68bf98a2a454488bf5ccc672464bf84d544e68a2b4d9316124e49166d2c8c92a17ed9449194c89b548cd2bd422fc872bf6306d988992ad96449315a8bf9c9d499aae9c939b0c744b90e9f2c64daed732d)
(br 73
(k 8 14 0x4257e6e96ab1212a11126ea5ad913e5a9ba48512c90912be6225c6496b31536728ac34379065a5124b9ba2bc98d556a3265b1b28613e5bb9858976d72bc5d95e3322a2d5125baf880da48d23a98d84449370d1363255f535f91d4bd1f1af4315e5fd4d0615e364cda9afccb27d2e811ba1b26d3745e95e1faf8dd378a14b8b5262c915ebd418c942464866cc6729685d849944d8be2bc9b369ba5293d15192bd5fa74658d75d8cb27ee632cbb18a4ccd6af1ae578cc439bc988c944a2a5baf8af15c218d9295155799c8741a3c4b58bbb98bb78b514944b24bf2f6e626339b1abe3272146eb62bc64d8eae35c892128a94b051929893d84b74375ae162af5fd7d55a189caaab12730526296a546ea5b3d11d9cafea6ab)
(br 65
(k 8 12 0x182a517a43a7c4b54a43a5c50a3c1b2a51929f9999f4ce8617ec9a9abcd78ddc1a864b6a65254b12d6bd4c8d9af43bb90935c5292f37ddc1bd4a43b189698c529ed5ebb16e2ddae2f94b25d6311f4357a2c5ee8e42539a58bf2739525b6925a8d57c295af4b4aec641464a2c57aecaa9165de1c8a93584d8c579baaac6c495af4ba191d20b6325a9eb5c529225f12a6b96eafa9aac4256fa596b9594b30f1d28ea5b5ee63044b17e3072a61272a5a3e5ce5f695fc60a36c632464b5c25d922bf0d46cd52748160cc66612a5fcc42bd594f440c1662c10bf99a730112d6490560c26a69b)
(br 169
(k 8 13 0x3b97f432968284baf97e5317e3d95e630961ec6ba7cb9a3cc613e9729b2caf85ab2cde306964b4c92d4dd2d8b94b84eed25968a5ace57e1bc57a5abf25c2fd0525d5f989319c8c157c97808ccb3abe1ed395f90e6632c8d3745b8cc5d93e5b16e97133989339cafca69b11e20a8fb184a9226f2369725a84a3e762e4a52c6912f8b14f5ae2145b4d90927c7f27653a1898a44b917c2e5b242d8c27d0a305af2fc9f23cb63252e9b2728489596b5c328c12c5364c67a0da9b5fabcc6ab)
(br 161
(k 7 12 0x242dd26214dba82adc5160aaf03ebf0865153e3049f0b6af64aaa21d7ecb0773788f2bebe3069615d7e04e7f17eaf318a5b74afc14bf29aec6e90552c8adcca5d84ca42457b245794b0552d12425af1936d183572f67a958b9474a523aaf5f89155cb4a96d947c84a36bd13e225ae23d2252a14a6244dd294a594a4250a8fd8c5c9965f196428d94591b478cb4fb5c52a625fabcc6ab)
(k 8 14 0x6b172bf27235abc28a692157e4f8c12969757a6c4b54b35ca5a44a56c8a5ae63e3243eafd0a2e492b042bafd5eab34651f161572d958911564a9fc37a6c4e17e9b21aeca6a62096b90966488546abd2e25c9d1729f2deb997e11e4bafabc8627c2e50e972986b8ec1dabc9895f6bac65317e294f6635d8bb176578c11396c4282757840abc76bf19258c3b5fa5c3a8b94c9455899268d0d1bb7352c57d7c5b99297b78c94c63622abb35e5b5cc60d7c6498297478cc6e8cd2dcb62bcc1af864abc60add2e4043ba58b4cc43dae4438ed7e431625c93e25f4e326de375318d8d74794d3733))))))
(br 130
(br 145
(k 8 14 0x2645893a9f2424ea4c6ba8a8724e13eb1988b12b676524b1a2abc4e5624e632cd2d223ca4d153790a9498a760f731a9a1a2b54919656a050da29274ec649ac6b9ec56a2d3ad313a2f444b04a12a55e272b12a59a17a4c67739454a1c85224853152acc98a42484f22c539262995a9314e921193191833119250b5d0e233272762f64e90cc52250d3747c608b53243ea45623051a49d454f927516a74713998dbc54d9246a4d5e54d4aab1ae112b1988d749e322628f163452ae42a3)
(br 153
(k 8 12 0x13109b9ca024c61b53049a6e622bc296a69b9da74a698253592182b5a6e63452322d2c127553938cd2bc285830d0deafa3c588c14dcdc64a324da76622629d203539d8af112a9da5592d264d244e8ad60ce45096958cc68acb28a4653d9885089d58cc53b1016093d98d155e3053b0d22853758cc4a2a7610d60d4c4ea6eb118286a7e63af086b0662516775b4d8c148460cc54abb2324e6b2334af09f57ce68a33460a74a8d15539d88ca444f582af162a51395889f60a6e62b3)
(br 157
(k 8 14 0x6056b295092df394b426e7293a5b53286a499214aad40d145994747c9cdbd6124f455889b166912b6ca3049caccf61fd1a555314e5274b6a6ab0cdb78b34c68e1f5264664e96a74aa96f4e939163475591fa28b521345113393072f2736515a8d49823e4361126ab4dc9c98345a18d734c67e428b08d90d2d664b5552df39a9b2c4a8cb26d3aa2863b189ba72b1326b1cbc699bb65498a490247d8456aad2726e98931596c309292425834516260ce68626d09123394b42bd023289184a5b3712284a5a9d23c9b95a4e57e9ed15664f43fcc4a1c9c56931b0898a6d7f3914264cb6a6bb)
(k 8 13 0xc9272a6c9ca4a72608c14492232d923061b451122c5368a84dc265e2fc4aaeca397ecb26d2f9c85899331404a2a03559384dcc65a8114a49d7635c893d8bb1667b262934da74ab88926d511964dce51598a4a4c54793864cc464cf65aab21a9c9254b5274e896c24c5a5b275589ad253da29392729b9694e93955c2484d649bb34c5aa727112435364e55a4dec24e67b4565d2c4c6c24e6a65acb2a92bba29394e844b5c428c95ea548fab4b355856a7b4529298d8498a8b532933718255844cc6a6a2c9c4dd5a224c198c5447844b5caf9b9492b68a28c8d55c8442526166af5d85fcc515a3ce59743))))
(br 128
(br 149
(k 6 13 0x1091a65f956514ab939722859b4b2773757c60a949cab22d5925fcc4699762e6364eccd9cd342ee675b)
(br 141
(k 8 13 0x6144ed36c113da9a5c9da734d12559c59d86765153199933256a630649cf4ad12773586876928a2cd31a189ba9d7c4ce9a56ca1a8acb13d4be8b8112f7312544943609614b92598ceed24c4b919aa1136b0ab6a1abd73afb2460a764b866cf499942c10b19eacc9e926972625de774d699455ccac9767728a98a6c52983612a649891658ab57aca2d3a154cb79dcf56b552622c68a24d51b18d7ac8d344492a8466a4ee650c5d936d30d33f89b5dacc4d98a66a4e76182b528666566a128660aac4c54d58a7a2d52a4e59ad3b2cdc668b78feb313d5156266d34848bb1fd36c127666a5da64ecaf1a68927a97648a124f111a6af1a65dcec4eedecb559214ec93a773d2762e6d260ce56b4b)
(br 153
(k 8 14 0xb1126b515ebf16264a5c9d91f21b271aa4eced36c11625a57b3d85559a90ab34947cc8a7aaaabf574d8d59dcc42bcf6516965b4aacc5454d9559dd344f8b1306d2988b12b69a2144d91ec116249a759223c4b94a6f16298a5e8713a4b94a935a8649376905e41d2c4c50f5f2d2529539888d54eb6a6d557e22444a775b8cb2c4495a2049d9d90d2749f4d8810a34d8b99ed544e68a4f6774b5a96b27b730cd4dd266e15ecd2c75113a428d34a89f24d6b6915e65e4cb68cd9dd6e3217c9ccec49955988d59da6c469364e4f649abc5aa957eb32c62d44ea6eb117e26d6a6d98858b5caf1273b598b14dcf62844eced31142af13691142b960955485372d2486969bad54abb)
(k 8 13 0x4c5374f46095748a122d5ae24ccb66ce49ca8e51d82b9945306ab2711f28b499b91f949459a9352aea6d164207b5792e60ddca29af6919b4d9c94928e4db064e5153d147350b3a29572118215ca54194630460d1ea7270cd54eee29345b4921a6ce5974b2429ca7a2ad824f521a6a620fe35aac59a2d124f56128a93da493dcca2945b4ae6c927b55129b095b2967b4b65d0c509224d9615ae6e5ae8a5ad61408b324d565348929aaad1458a0458aae125144db064e2e659ddc2b56a275822ad67694c48caab4d9c8b3126a5aac69a8a516aaa5c24a2ab727145b4aaa8c8bbdbd53a5ce5962954d50c8c9a6b31a650d8234e6234d662fd4b0917e5554b271a659a322ccbfa5ce5773b))))
(br 134
(br 145
(k 6 12 0x1b33d172a32a34b1191229f22e962d67a1ed7e52cbf4f5a653443ab4951aa3dafca8cf5562e45468f112869eb6547272e26495b51e4e5c6665fcc4305511925c9ac6c956879e9115f9114c54745)
(k 8 15 0x4d9932f2ab3d27a9528ca2c542fe92a2c9c1ed524c48964983392e29a94517735b19374d6aa6c55717a57d14d79c93d5142fd82bb938c94dc2fe6e28e6b7126e9ad546988354d83271826bab25de8b3965d2c988c94e6be324bfaa8bf5166e15709a583cab428d4a91166891ba94aa44f94a2464e98b041b612c969d0c499a60bb34ea7394d537213431926ca23754a96958cb2ab74d27264d4ca2d565e26c891221e622d35544ba62c9ac84b96735514a2c44acaa259b646b9095789b5cce696263431094c6d2d31a649911365673718234e2355192b89099cd2e7b1b13940aa24652228ec64a48ca449c993610a9366d3518e91952c64a6c9c939aaa324a5551bb49a5aeca693960b2e4e3654d2e443b0452db22fd93495468a3244da54a30c9658a526d7630566bf1928ccf66333))
(br 157
(k 8 15 0x2bc3fa631b12e3f8cb25d162451d3a7553d8bf2bcc7370a5629ba8fa561967a5bc6099458a069215ab1aad143f91d2ec1a9ff423249e4c6722c4c98faac4c49b5d8bdcdc15e6f4517aab69d8c3f89bc7d9614c6f14a632dc609ba5151b69da45297f555d9471bb691a665d542fd7669cdd574326e8d95e182d34d84bc7d6f56d96262c9235431ba630ee4db4d7617695296968f247d2b3d2929b8c1aaac5575312250c5eab4ae2f457a28a12b502558cd2f49b192ab8d852a44bf2f464aac4852ead6592127a3ba44589bb311a67b0ca508b15f93a254bf55a9576932a61163d91c56a266e15a9eaaab1a28b14e55634dab5bc62aaa938d89128448aad961628d994b917e478bfd391c58b2c6989d5fd94a2ce576b3)
(br 141
(k 8 14 0x13d0c65bd0c9314b359394aacc9b1b22f466d6649b2c9b4b8cb24c4a99ab350cdc8895a3757a2b6e621c97958930ae2ccc1d8a45212aaa9dec616aab2d14b2afe546ab699e969514588c5336a7552a2a2d7e623367f17a57e0c3fd4c9cae2aaa4e86d3131a99261433112695a5da64f490b057634c934db245566e4dd4326f555893725755ac8b0d0e4250d531a654d5e49d54445a64995559cde7a37465ae7371459c8cbaacf4b293d5d955add0e96ab)
(br 149
(k 7 11 0x5ad572f6abd7d4b554aa97e94d14318c14fcdc51d7e60a043049b8f89f54edeadb2c4a8bd9e88da58afcc5622fc98b4ec62447f17f634182f8f33d0ca4ca5498ac6a647d471975b518376ab1f2ab47a1aac6e8f62e496d4e4e2fc3fb755b17f3117ec115628c6e52e4ea5b196b10b630c6831435328d36bb)
(k 8 13 0x5d2d24f6aab128c4f996525761b436a94f620c36b2c659ecaf3713666955518cb9eca496abe8f8cb2c496a566e2624ab36aa13e35d9a9b0ae49b2c26d62bba4a044c44aaab3758961ac8d728caf26d519eaac9c8c6525114f87b2ab69484aaa229117357decae4e5551625bcb0cb4b0c449cd24af37a28ad4e45ecdca6a731f27b55948dd55456c7c9cc643353e9cd25022ccc12bc9e9399ba322ed39a4af556465373249baec5c945629458f9378c9614d6937126e60a9a30506519452b53d464ab59969516a75515759949608a3a6ce5974b1454998b17f372f7454594917b292934517aa4a05764f53710f45a5898a845093e60a242f52252ab442acd565a54b252aad1449cdc56a0455652162892ecad5566ea12c224e6228582c9155948bbb0955a2858abe6ebf14b8f86b28cb3ad8c954d551af3749aad9743)))))))))),
    (br 149
(k 8 15 0x62abc18ee623d4b12e5323a93a0ea64c498c552928b19a18869bc47a1e6649d7acb2962957e2bcd514ab72f68f91dab8bf6a8a15bd8d0614c52afc93a8a6a91d49d6e83a98bf464a2a0c4c51964962b9202a5a1892d14b929646bb106688d7d0d7620c52a863620ca5906a1aedaa52c5bd0d3358a6c5c93b2bd7e5fc659275f98ea635557232af192a123a5f9aa4351964dcc4359265a03534194d173414a44a5ba4a5971d1ba284af608bf5b8c14b5923057b191ab01998595731991aac9c96e4657a48cbd0c991abca5a290d4648c98aaf136d515e91ade6212965cc44c597412632d0cb98c663a2fc5cce465cc465c752540676a3146c58bd286c6266764b4bd938ab2dca89831d3e8b74645596f1d15727438a9464649ab311638cc74a0c9d222534531643ac73125b1d0c9236a228e873b28296c9d4ae3)
(br 161
(br 113
(k 7 10 0x22c4ed9265cc497a6632e622f4cba28a19389f26676b927617f3b4993e152bf15a794593b48c8b4bb0c2de4e19739a28cb192859885f8b6932369727c9793d98a8e76a509dc1519276976193b18c37a64aca32c324d9651493c65829b)
(k 8 14 0xb921a2c4cd5ca8a506764c451702a1203650238be6324d6e5fcee369b32e5aa3226d6547e1a232af15f5726c8cc7d8a10b1910a9b119a2c7d722831f2525cc3458d0d586964d89d52d92116855cc657ec317228636041c6525a291923e62af9188cab49b18a5cc7d8618a7720a6ea6c64a3ebf9daec5163247c9b6189b5d8c305f30e3256e4b4524b3b2b668cc646a30dd93880c6c9d9d8d15649ece521a28d11a3535052f989410918cc9c465724f4ad9bb1957d14868bbd5ea697a822a454a4d22435410c6a0c65721bc3321b410d246515a098c23cc651d4d5f311158fa633b648911934126339171acca45293a2529ad549aa534b263415ac0452e8b1f2825fc94ad94b4b8972fe7e205822be4e4fc64a6ac11929aa5e8a13554ca545192b998c658647c5ca4e25ccda2c64508a35cc957acb))
(br 113
(br 158
(k 7 11 0x564b2ae74714549d435f186182a14b55630d964b455b2c50b05373323a5d91daf8c32955230d1d25b45a8d4c506f655d2d54941938a9afcaa993a32d773a8cec19d52464fe2956e30ea24d864d467627e96ae492b0ca8ceeb233abd2465ea853b4b64e464a113ba89fcb72ca96c9c61a6e8b5b)
(k 8 12 0x1052cf411519dd6c1f68a505519dd54a891d20a9b11a4153956d46771f28aab84dd44a8c9c5cd649699745999592ab5150493d1d45b19454b42852da28c3a3c9eb7191868d9792227d47cabd56c62aa9b0ddc5aeaa99d927091a28c3a39f461a775523eb7250bb528275429b5b92d48d415c93b12d55a328910a24d3a4752d52a0c4ee0a4ee822ae5a8ca6c5493b918932d6aa2c49b96ab586142dd0fa9ddb4499425d9168da0caba76b90fa46551ab96350a775b648972229d14296ae4619567d172284a9aaa76a515a9d93a6e8b7a6a3a915f84997225d5f5291b48aa44154a30c9154d445a933529264fc3791f3355a6d9731))
(br 143
(k 8 12 0x306a99193049cae5871d11961d14a2a963053914b57d14a9927316497a4c44c506bf202514b9418d52e5455f8bfb9d6c274b9b98b932c5568b5b4191909e3b5fa6c8e94d56e8b4b61ccc405aa404a94e951a989cc068a568c951464a758a5b4b528290b257228c519552e57e41696c31022a53a50572c9172bd6589b24cc3197531365ca8d773b131ada9627f451529d629195c84159331106508c5add14c3252a5232b95d85291917ab9172d1add1462919316b7310a8d6da2629155cced4723)
(br 173
(k 8 14 0x4bc64a0a6292c6c2bc9ac064e46501ac862c9492aab19a2d2c23cec8cb06b989e8b592b0e3627a8c941466b22252532f19a2b0e968328249e0298d4c30e3241676a31318c88f52857c6443cc59213b0511aab24e98c34b0a62556b24b555a2c6586156334b947947195eccca0a7632ca328a24289b38d66293b55eaac3998abccca9cec5bb4448d56dd9885d8af61c0482b767a4d51b0c561cec61c8e4a4d4519725d8b949c88992af55c8c2f59644561193451069d2e587338cafc9aa321d64a262cb26296c34a0c9636496162fd4117f259d90126b1926a96c148cc2c888a2c9e022ae631b418988cb92ced4627aa8c9d3b4c48689d46a82a50812e59629676ab955274b98c91186b0ca2a7a3361a30cb198c6e669b)
(br 101
(br 94
(k 5 9 0x9323a51927334335565fe2c60dce6647449ccca3b0c4998773a5c64489524648d122a94994725)
(br 85
(k 8 13 0x1414e464a826ecf4b992719316506e725101b3926b99274c6a71b1298e8b0ce55193846ce68a183471873f27e66a4e2c2c3a2dfc56583738c96d12fa2d54aab0e025042867e60c6426d87011416494182b767a096c918212d932720221d869b0f657891649475555382aa6633315994a7259d73809394444492f672837392889306322729ac053d24e61ae719828a9186b9c65934b13359eaa187019e90526d35989674749328e4b3b)
(k 8 12 0x8d93b5525a9c9395b55599c3468a02406733d09354d4599cc4306725ce824a53993941ac97f59e8a1531d2ae998c19491da0c367a5cc5cccc4993f306e74b8c9732a6b3825aa527332673b98b24949114e636a98834c493972bf2222e6637399860d8493a737326694a7367a595351ca2a8f672b25560a0d331263715157f330c5afeaaa0cec5493d26b675a9775a4aaa6b4d5fd2e0212e2fcfcbb9575f898afc98d7efe4c460ac33fb9cccac95960896d656d9f8c1b9d2e324645ce833b222a6919446e64a511b3d2e4ac3)))
(k 7 11 0xcd282b9156c3157311573d16355c949ea1aa9c6c3363251a3611241aac475729b2370d2af0161ccc4d90d58cbba9898927014958659455e0222519b491155e62c39984c535aa935a5a8213ac592b0ca9aee77670ab52e0253539584b698b259d93b496464f54b203634ec809062dc8349a6e3773)))))))⟩

set_option maxHeartbeats 4000000 in
theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1.H4 := by
  intro c p hlo hhi hF hr hb hs h3 h16
  have hp : p = 112 := Nat.le_antisymm hhi hlo
  subst p
  obtain ⟨F, hF, hq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact one_case (q := 111) (c := c) (by decide) bundle0.1
      (fact_or (redAt (p := 111) hr)
        (redAt (p := 131) (hq (132, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb)
        (blueAt (p := 117) (hq (118, 1) (by decide))))
        (blueAt (p := 115) (hq (116, 1) (by decide))))
        (blueAt (p := 127) (hq (128, 1) (by decide))))
        (blueAt (p := 109) (hq (110, 1) (by decide))))
        (blueAt (p := 118) (hq (119, 1) (by decide))))
        (blueAt (p := 97) (hq (98, 1) (by decide))))
        (blueAt (p := 139) (hq (140, 1) (by decide))))
        (blueAt (p := 137) (hq (138, 1) (by decide))))
        (blueAt (p := 114) (hq (115, 1) (by decide))))
        (blueAt (p := 113) (hq (114, 1) (by decide))))
      hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) bundle0.2
      (fact_or (redAt (p := 111) hr)
        (redAt (p := 103) (hq (104, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb)
        (blueAt (p := 117) (hq (118, 1) (by decide))))
        (blueAt (p := 115) (hq (116, 1) (by decide))))
        (blueAt (p := 127) (hq (128, 1) (by decide))))
        (blueAt (p := 109) (hq (110, 1) (by decide))))
        (blueAt (p := 131) (hq (132, 1) (by decide))))
      hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) bundle1.1
      (fact_or (redAt (p := 111) hr)
        (redAt (p := 135) (hq (136, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb)
        (blueAt (p := 117) (hq (118, 1) (by decide))))
        (blueAt (p := 115) (hq (116, 1) (by decide))))
        (blueAt (p := 127) (hq (128, 1) (by decide))))
        (blueAt (p := 109) (hq (110, 1) (by decide))))
        (blueAt (p := 131) (hq (132, 1) (by decide))))
        (blueAt (p := 103) (hq (104, 1) (by decide))))
      hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) bundle1.2
      (fact_or (redAt (p := 111) hr)
        (redAt (p := 137) (hq (138, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb)
        (blueAt (p := 117) (hq (118, 1) (by decide))))
        (blueAt (p := 115) (hq (116, 1) (by decide))))
        (blueAt (p := 127) (hq (128, 1) (by decide))))
        (blueAt (p := 109) (hq (110, 1) (by decide))))
        (blueAt (p := 131) (hq (132, 1) (by decide))))
        (blueAt (p := 103) (hq (104, 1) (by decide))))
        (blueAt (p := 135) (hq (136, 1) (by decide))))
      hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) bundle2.1
      (fact_or (fact_or (redAt (p := 111) hr)
        (redAt (p := 139) (hq (140, 0) (by decide))))
        (redAt (p := 129) (hq (130, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb)
        (blueAt (p := 117) (hq (118, 1) (by decide))))
        (blueAt (p := 115) (hq (116, 1) (by decide))))
        (blueAt (p := 127) (hq (128, 1) (by decide))))
        (blueAt (p := 109) (hq (110, 1) (by decide))))
        (blueAt (p := 131) (hq (132, 1) (by decide))))
        (blueAt (p := 103) (hq (104, 1) (by decide))))
        (blueAt (p := 135) (hq (136, 1) (by decide))))
        (blueAt (p := 137) (hq (138, 1) (by decide))))
      hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) bundle2.2.1
      (fact_or (fact_or (redAt (p := 111) hr)
        (redAt (p := 139) (hq (140, 0) (by decide))))
        (redAt (p := 116) (hq (117, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb)
        (blueAt (p := 117) (hq (118, 1) (by decide))))
        (blueAt (p := 115) (hq (116, 1) (by decide))))
        (blueAt (p := 127) (hq (128, 1) (by decide))))
        (blueAt (p := 109) (hq (110, 1) (by decide))))
        (blueAt (p := 131) (hq (132, 1) (by decide))))
        (blueAt (p := 103) (hq (104, 1) (by decide))))
        (blueAt (p := 135) (hq (136, 1) (by decide))))
        (blueAt (p := 137) (hq (138, 1) (by decide))))
        (blueAt (p := 129) (hq (130, 1) (by decide))))
      hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) bundle2.2.2.1
      (fact_or (fact_or (redAt (p := 111) hr)
        (redAt (p := 139) (hq (140, 0) (by decide))))
        (redAt (p := 99) (hq (100, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb)
        (blueAt (p := 117) (hq (118, 1) (by decide))))
        (blueAt (p := 115) (hq (116, 1) (by decide))))
        (blueAt (p := 127) (hq (128, 1) (by decide))))
        (blueAt (p := 109) (hq (110, 1) (by decide))))
        (blueAt (p := 131) (hq (132, 1) (by decide))))
        (blueAt (p := 103) (hq (104, 1) (by decide))))
        (blueAt (p := 135) (hq (136, 1) (by decide))))
        (blueAt (p := 137) (hq (138, 1) (by decide))))
        (blueAt (p := 129) (hq (130, 1) (by decide))))
        (blueAt (p := 116) (hq (117, 1) (by decide))))
      hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) bundle2.2.2.2.1
      (fact_or (fact_or (redAt (p := 111) hr)
        (redAt (p := 139) (hq (140, 0) (by decide))))
        (redAt (p := 57) (hq (58, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb)
        (blueAt (p := 117) (hq (118, 1) (by decide))))
        (blueAt (p := 115) (hq (116, 1) (by decide))))
        (blueAt (p := 127) (hq (128, 1) (by decide))))
        (blueAt (p := 109) (hq (110, 1) (by decide))))
        (blueAt (p := 131) (hq (132, 1) (by decide))))
        (blueAt (p := 103) (hq (104, 1) (by decide))))
        (blueAt (p := 135) (hq (136, 1) (by decide))))
        (blueAt (p := 137) (hq (138, 1) (by decide))))
        (blueAt (p := 129) (hq (130, 1) (by decide))))
        (blueAt (p := 116) (hq (117, 1) (by decide))))
        (blueAt (p := 99) (hq (100, 1) (by decide))))
      hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) bundle2.2.2.2.2.1
      (fact_or (fact_or (redAt (p := 111) hr)
        (redAt (p := 139) (hq (140, 0) (by decide))))
        (redAt (p := 118) (hq (119, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb)
        (blueAt (p := 117) (hq (118, 1) (by decide))))
        (blueAt (p := 115) (hq (116, 1) (by decide))))
        (blueAt (p := 127) (hq (128, 1) (by decide))))
        (blueAt (p := 109) (hq (110, 1) (by decide))))
        (blueAt (p := 131) (hq (132, 1) (by decide))))
        (blueAt (p := 103) (hq (104, 1) (by decide))))
        (blueAt (p := 135) (hq (136, 1) (by decide))))
        (blueAt (p := 137) (hq (138, 1) (by decide))))
        (blueAt (p := 129) (hq (130, 1) (by decide))))
        (blueAt (p := 116) (hq (117, 1) (by decide))))
        (blueAt (p := 99) (hq (100, 1) (by decide))))
        (blueAt (p := 57) (hq (58, 1) (by decide))))
      hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) bundle2.2.2.2.2.2
      (fact_or (fact_or (redAt (p := 111) hr)
        (redAt (p := 139) (hq (140, 0) (by decide))))
        (redAt (p := 114) (hq (115, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb)
        (blueAt (p := 117) (hq (118, 1) (by decide))))
        (blueAt (p := 115) (hq (116, 1) (by decide))))
        (blueAt (p := 127) (hq (128, 1) (by decide))))
        (blueAt (p := 109) (hq (110, 1) (by decide))))
        (blueAt (p := 131) (hq (132, 1) (by decide))))
        (blueAt (p := 103) (hq (104, 1) (by decide))))
        (blueAt (p := 135) (hq (136, 1) (by decide))))
        (blueAt (p := 137) (hq (138, 1) (by decide))))
        (blueAt (p := 129) (hq (130, 1) (by decide))))
        (blueAt (p := 116) (hq (117, 1) (by decide))))
        (blueAt (p := 99) (hq (100, 1) (by decide))))
        (blueAt (p := 57) (hq (58, 1) (by decide))))
        (blueAt (p := 118) (hq (119, 1) (by decide))))
      hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1.H4 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4.result
