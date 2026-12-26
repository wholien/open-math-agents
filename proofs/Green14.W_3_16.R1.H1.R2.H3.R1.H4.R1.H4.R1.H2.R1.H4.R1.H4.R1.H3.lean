import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-
New certificates for the fixed red endpoints and blue pair 111/126. Branch on the
two possible colours, propagate the forced cells and retain unresolved
boards for up to seven further choices. The picker favours a cell in
several short residual windows, then cells near the centre. Only the
one-cell-per-board property matters to soundness.

The 238-cell checker and compaction argument follow #361492 (11311945),
based on Michael Siebert's lane-parallel propagation. As in #358276,
mask only after combining the red-pair deductions. The window scoring
adapts @para1lel's W(3,15) step-six reduction to progressions of length 16.
-/
namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H3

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
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (360 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (360 * off))) (360 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 360 * (k + off) - 360 * off = 360 * k by rw [Nat.mul_add]; omega]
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

private def trail : List Nat → Nat → Nat → (Nat × Nat) → Bool
  | [], _, _, _ => false
  | fuel :: tail, g, a, s =>
    let t := advance 0 g (tiles g (low 238)) fuel s
    let a' := unresolved a t
    match Nat.beq a' 0 with
    | true => true
    | false =>
      let z := compact g a' t
      let g' := width z.count
      let u := active g' z.count
      trail tail (Nat.add g' 1) (Nat.lor u (Nat.shiftLeft u (Nat.shiftLeft 360 g')))
        (splitLanes g' (tiles g' (low 238)) (clipped g' z.red z.blue))

private lemma trail_sound {c : Nat → Bool} (hn : ¬ Goal 0 238 c) :
    ∀ (rounds : List Nat) (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → StateOk 238 g j c s → Bit a (360 * j) →
      trail rounds g a s = true → False := by
  intro rounds
  induction rounds with
  | nil =>
    intro g a s j hj hs ha h
    simp [trail] at h
  | cons fuel rounds ih =>
    intro g a s j hj hs ha h
    let t := advance 0 g (tiles g (low 238)) fuel s
    let a' := unresolved a t
    let z := compact g a' t
    let g' := width z.count
    let u := active g' z.count
    have ht : StateOk 238 g j c t := advance_sound (by decide) hj hn fuel s hs
    have ha' : Bit a' (360 * j) := unresolved_bit hj ht ha
    obtain ⟨k, hk, hfr, hfb⟩ := compact_cover g a' t j hj ha' ht.1 ht.2.1
    change k < z.count at hk
    have hk' : k < 2 ^ g' := lt_of_lt_of_le hk (width_ge z.count)
    have hclip : StateOk 238 g' k c (clipped g' z.red z.blue) := clip_sound hfr hfb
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
    trail [3, 2, 2, 2, 2, 2, 2, 5] g (active g z.size) (clipped g z.red z.blue)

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
  exact trail_sound hn [3, 2, 2, 2, 2, 2, 2, 5] _ _ _ j hj' (clip_sound hfr hfb) (active_bit hj' hj) htrail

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


set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem bundle0 :
    ClosedState 0 238 (0x200000000000000000000000000020004000000000000000000000000001, 0x455dd448000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000000200004000000000000000000000000001, 0x11ffc48000000000000000000000000000) :=
  ⟨(br 142
(br 129
(br 96
(k 8 13 0x38a8cbb1dc699762e5ce4ee0e9732e5db5c62a7ac7172718e34f63624ebe286e331449b5e9e1c693276ab2a6c38388d1cf1b31cb91c65daae4e46cc58babc58972579393158e4c5211aa5cd452e1931728e5cb0d4f0f0b3709266297628cc51aabb3b855aec468db55926e357888b1461956bb242b14b8e112664b8c6489371d4c73986b924f1b242ab53cbc38db6157276391730d2e25f5353c7c355ae738c754c54a4e3e272db0736b996e124255b9d8a225491ae40d4cab589472e4ab5396554c506a2968e79cb54708b36aae444aad769f)
(br 104
(k 8 14 0x172af0fe15a559ec5c93d51ebe7f0ad49d0c5295aef5a88712baf9fc8d0973dd0d8e3545a92a22d2da387999de465a244a96a2bd4b3d2736554b3c518b567851a1c9731c7f18ecfa78db8786706741d468733e5e126ad12a5594aa314a712a29957b8c519562cd9e2adde54c88932e32a31b2e55e2e52eb128a4a952444e233c6728a5e9c60e224a96590731d461439c88796aa2cf19e970fec76aaec83a5e514d524f2d3c85194b390bb28daaaad44779132d48953668cf4c46ad256a19e5cce4a2c1d2f12d58e72a0939a4b55531f)
(br 152
(k 7 12 0x31c71972cd2a6b51ae5a9c49699a3353992a149e8cdab8b5a794f588cf5384bd3dc626acf38d113895b2936524297aecaba9c53b8d0b1b2221a6d22ac91284b19c9514e521648912d4baa6acd2b6a8c85725d4a3a3f79236335395cd9470cf552ad0b16b8ef2ac91b1d7643cc7538c915e5dcbcc7718bd8fa8c55d4f4be366385ab3d56cb)
(br 100
(k 8 13 0x2bd1b1763bdab491568d91b6a9b451a546a935524aa31c95ba8a331c51b5495369e4719765d45797785368632ee9228d2a850e346d465788d9b5762546aaed0a2151b12f4fb54cb23e838bb738e353a8c8d98a55abc6a94625556eb48d4450549638bd13ed5102cb5dd144cd1fa092f47d65a496119f41a28af0f3450a7bcb1c62962d523e4595eab12fa392fb2c6e72a91434d6a22eab492553ea3352a2958891f29f1119f4314767c6e822552519e8fa642bea2a315ea2aa285a4b3428cf28d8af0c2c714f8daec9db8c51b16b625e62a8c50e3655abca2aaacd07951996bba88a8ab47395ea332e6721)
(br 144
(k 8 15 0x4e54514f5314e44aac3d8935691b65865b3d764e58a28a65b3d4ea915ea798e55911628cf2bd7632caf53a848ba9e19e712b6a653cef55ac497aaa2d48544444962ad25ea3a78ad2ec44b14ac8bbb3e86a9a76b90ad6795646dcea119e97ac6f22b43ca8467ac67ae31235d95327d8a234b516ae32934515b5329e8b8d36390771a8431e0e6588519a93234a58daa44e6361d62214b792468956ae59e272a4b3d1715b532e483b8d6241cba9c6b916154e24a9a4759296a0da57a1cc67a84b12364fae5875b28a19b6919b79448cba48bb31467d644298b4918a89508cd20e5e636795256246d1115e4d60e7117666a1438d0a5866aa325aad5cd4433cb138879428a112e33d5fa1ae4a95685ea5a57ae4e331cab5199733)
(br 92
(k 8 14 0xccaaab525f2d2665dd1410e59a8caf34e5b511464bcdba294750e5b4910a6dd0428dc247e8228d2231c56a8ad30e2af14270a8c5193228c99b09a131542b50992c65aa296a919a8a128c28d422bcef22a144ca470a1e4c712f6aaec58a8c4cad43c92233d778519e8f8c3ac8c72d68e33d1f918d56deb4da30c630c7318a3354f3ad16a57b9c978e124d46bba48db3546291aa10c22ec93b2b84b38d5a39135da6633e3f4154ce434eea2ecda28c57977851b549428a32ec6396228d767919e4cd5e63976859690709739b4c69abc36aec62a6b391a6584bcd6e6a39eab2d488932caa38db2d15b9ace56a58c910919acb4d8dd49a8d7a4d459b11)
(br 136
(k 8 12 0x4a9e4569352556b3910a39d9b490c73c8bba4969546b25d56a3543cda559968569865d98e790c5c29aa852a651d336a93d63ad672a118e6a9478d9c619e628c552ce45798f2d334b22eca515ec5266b51a6cd0e233cc5b4ab32d348d52f46ace4bc99f2d25ab527a38b34f291102ac86aa443566a51d2ab59c939a48bb34c969ab5319a9cb8cbcc6cf2b12a6558d30d352a4467a1672236cf236a3957395a89ad8d8d1cf5123697dd4a8d2467aa35915e5598f696694f31c73aae5a99)
(k 8 13 0x28c66de4a299a24535336d20dad512acd216f2890d328d224d54366a6466a363346299a79b48d55152d23640b35124d5890c566a8b791c7994c9452b6b28d59eb3c67ccc99a8abb54d848d8bb6a8d5a88e3584ab19e57c6d9a2a381236e75546a996bba28c547c9ab8c73a374728e53d6e5b4911f2ee6a19eb513ebba38cf918b52cc62a8d262b49eb0c57b144f9a64bd76d5a9824d66a91866aad467966d32ee8a24c9aabc5aac449946c5091568876590a51aee362c6a689f6989f6aad49aacc4fb14bb7186a9323be36b52bc62a8cbb19659aa557391624d52d515222ecbd428bb27b1b0bbbcce48fcb467d155238c57c6d9b41))))))))
(br 117
(br 135
(k 8 13 0x972bd3b1766b8972bd62152d3292bba38d5326768715e2cce35e8cb25daa64c5c60a8a25ca12a64251d170e357d4dc22a456c84579c6e10878dc45622a6ef6a8cb25eaf64a4c6094711283ca496a42e35e8e312d68a2ebb6a95147c6ad4c83ca4354f25a922e35885db5465ca451922e364a7cb49c288ab2a893d2c566514458c52957a64ca4429535ecf4a2d46422844de7a4ed62d30ee9ea62384ca930ca102a79eace2e315372729ba77292a69dcf490d4449a26336a6a1d1dde2734716b519aadca2a422c5de47cfe3bc812f460943212cd4e48498a4295146ef2cd6e4f477ca49a8d1a9b8d5e24288d4458a231b166af4b86551ca720e68ca483921a1b8c51c7d3ec3)
(br 137
(k 7 11 0x60aac45d5e31cfe57d474bd3e4b5de31caf17a64aae3e890e797866adcaf779ae2ad178f8b718296c5cd12672122e6bd4e5293093485873c939578af27d824e6a20a15bcbcaf23e9f96aec4c92228eef24265b9929324afc867a3a4c1324e11cf21448e74db14439ae55c7f5b9214b8c92ad5e45d2f23e97aad3eb1)
(br 136
(k 7 10 0x2dc97b9c95b5c5ba8e2549f12b60adc609359cabe5ee318e599477192b31e9627c9399c7c4fa0e4e5de4e63ea72a2578c7544af9c95327c55bbcaf96aec839c64e49f2564fb5ccaadc43956af9789e957397785ab5460aae3eb1)
(br 141
(k 7 13 0x153242b724294a2454d56598c93356e931d2a70ab25c64aaeb7498b550ac48baa6619ce2cab724c90b9ede45dde2c4e71cea7af9fc558c57392939d2e1529319ac538c40ac4948935e8cb599522f3bc3b9fd6e192c517ab16bcbc48dc216655c85396498232552324a918651a2652254e74bc4858b171d23a58a651823be5299aad26142c35384849f6f22e619a339156a916e975889ccbdc6af)
(k 8 15 0x16f2ca65d1c2dce3a3dcca39c73b2be7793e9795f53282252c1b489f9cc9c8f96a12594da58230c4fb2d2f1aab79c99b4b11f749291c66728e7b32c5dadd3e1769f2de5e3146896f2957cb45789eb14a525ea6d56522ddc64a4cb25e578afb0adeb721139719764a4bdce54d8f92134e671ecb2adcfe384d1778930c149ca4a9aec60b1470b8e5f4527249d2d778979795f57146a9921498a326c69a4cbb439ce54dae4a52e0c190a0425e424868abd0a32ed0e4bb445daa45e24e87252971f867176a286755d2755a1ca2a5ca2a52a71a6c78f88712e53b84d51215091749996b7242a2b9cfe1c694b44c752c4294a34e6e1c32f7198e4bd572125271cb55e54c83242c328ca2a4c63a8b1f28a0f2d19ca42e318250e42a7145618d14a65a4d67257d5190aec71929969299c8ab90ac53f07)))))
(br 141
(br 96
(k 8 15 0x384ab8da939219b89b83adc45d762dd62d728ec718e2ec51a4c8896249b0d2e26c32cc6c35393d4a4546435327aa38d35394f49c5c94b456f0f12e6b8a325dce4589cadc4b94253b9d2a31473d2552598e118677242851875716ea129e4ba4c4aa42e78b8f32aeafadc99b9e56252e71c65cadda239c53d7d4f639fc799562a499738bb6184aa24a94e442946928a95dca46392ac512ab126ee35b8b138cab08d45b9e2230abb1772524355648e731ca19534916ed154e4625cb7151959674ad2a4855268b9c738b768c1c2de7a2ecc3949214b58b1749abc4a9522ecee15c7b28dae2c459c8c4ac44c91a28ba4d5e11740aeca8a4c73b148b9aeb14b955514a92ccb8a8a90b44aa84daed7a599a3531c6318af3fc5c498d62ccaf3fcad6e4a4619366998a549315dd6f212433722e95b242534993acd4f2f)
(br 99
(k 8 17 0xa2ba43196e55bbc6a992779173fd3c4c56e59d4761c3c64a42484ea4d431d0d5329f2344c9bb0d12324abba463eae5c65b21526f22dc42942a9142e915e5e9ce53eaea4b249ca92d12aea7c467a5dc2bd1239ef35f43c558f62253757222ab953dda274f9994125b3945d2b2735325a50d9b49a39350e950ce45dd24a4cc496a9311b2b3c3f8c3879de51cafc3c6494aaf2425b9525a9fc6abbd122a490a5ab72729294fa2b2457aca2865aa522ea4d1d9f29302514cda0840aa6522a4819092329450b9c90add72264a1132cd2d467a4622c51aa2f64624556444af61896cd523293472e454c8529142c92caa3c459ea70a3d0d864d456e42a4cdc66c5c64c1c9ca93476789b24264dfcfe4dc88b9c25adc50b0ca1c8d5e45c889a2cf3269ee3)
(br 105
(k 8 14 0x16f0f33c5e939505522eabd14234a549ea9ea9908634846b99ea9a48931fc9aa5da38f0e94a9472bd5233e9243c5bcdd4f9094f24eaf689dc4852a4a49b54937579453f8d729254b3e9e524a8952af17ad715290ade5f2b296708cfb9955a19695569e53dc65152d344a5a9ea99489ca9e714dc5c9a34db792d2c47096994aa4b921ee9b29691fc4da9e38a9acfa3c5c8b94f44443a949bcd59e57c90b3c1ba9c678cc679ed6eb316e5bd9e21d771213badc8b986d7242a78797f29c4a97a2c552d7978bd1265babc709fc9a9495497acf8392f09b5497acfa391717645d62b72e6a4a8ecf2d296db45bd7c33ee743a7d4c3f9115893d53a2e35488ac65e2537710ebd16a88ac44397797b55262733514e94a429326ea8c459eef)
(br 102
(br 119
(k 8 13 0xa716e53a2c3baec49a5c90a62384a0de55233d315c89715749abca72aecf748b75cca1b9e7224c49abd93331397394155d6e2e48bb84e732444add76538932ed62484e94e58a26243a4cbb2aee78b7c08c6a69628b24298a929767d6c5d92116e53ce4e7498beba4c90ef6119e5b9af411d331ab8a93256118a58d0474cc462ce55e384b134492b26933d1124ca9224d424e5a24e549588e72649ab3d7212335484955259351)
(k 8 14 0x12b0e195a5471b4490aa44ab5c4a9526b96f3712a68c9c689530729218b2112a55d5cb59ec5c5bce39b8a1838a3b249bba6562934338c3a54e931c2749de2e384c91d264c8451dd32b1c3174a8a72948ba66af26e24d2d9093da495b8b9cc2d6624dd1790a5d5257d2d4ad355249e8e71759b3c8b9ae45cc95792d55c459dcb354cb7cac90c5d4967d3c384e916e818b8e932474c5c909c229c9364cd52a0e6932bc9735ccb2a6b75483babc9729c27add662dcaf68c3c739394862e24ce945c9c993214ad2a25a732a2bb19e49abcb70e693a9c61a5d6645caf112976893948490a6693314b11d290a9d532f))
(br 135
(k 8 15 0x13522e930a152864a971a1d2bd192a125293a294916e3a527453c89ecd450d14589429536c846796e3a487142b729cf221c68adca736cb45c9924aaaa3254a484b39c8e92e45bb268a3a4872e65a8522e53947968bd344efa88c9384e9a2a444984728e499dd9e292cf19f074394e54ca2c84a9cf489cbd6ea9262a497952576525524d4e13bc5e96ed1a88a72caa4aa465b44b3162ef9c8a5b8467b468a4e529222d11865b8b794a8461a92949119cac47992d678cf9e8932de52a912661ae642b51658ba922c4a134452b246796ea9306a99535b9e633e6297a6f5b16e68952978c9a4ca47992661b8e424dd1754c49b84b119e3162ec93ccaf953328f6b72cac39c8b33449a9264a555428c95d8c350c934bc845b9a3392624457a779a291a88ef30ca8a673518651a5eb72a68b8e12c4a962921679869325290a965aaf)
(br 87
(k 8 13 0x2e47494b8d18a3a495c69e41a4b93266a3452a6d08b649422acbd1dcb36292a2f6aa3bd4a8511264a442944a9a2553c84a9e4da39cef19f172cd0a45c688db3548ce4529262c4e1d2929284e12450a2dc9336989314498f34a9b42959e5565262a1642255351d2708e1b49419092299a1672a91d25c895294f23a50a5a56f4a5521262a52b2117258927693684a9b4bcb1f2116ecf2ab51596ae2cc95142a999867ba497c446898a93295232d)
(br 119
(k 7 14 0x4a456d4f428d7254da5adbc64ccc689923ceb624cb367d5c9e8952d53567d8c67942215922dd8a315a51929ea52851926d54da449a262856729cb7ad8a12de662de532d189325499093749dd2284909428514ea994967998e92e673c8448d267b452922d5358892666465504a75b8853a5933916e2457a56939509398893931335688b558885445722dd9351)
(k 8 13 0x1395247396e2ddaf211cf5125652521b3895b9e0e485175b8c93a54f5f0abc848bcdd6e2a47f8386d1e45baa4919fdaf4f1a226ac94897152470da4a9ce55228f51183a4ce426f072d5893551d5314154d149a9673913545cb5d234553898872cc3690a26c87c2a548b966549432dcabaa70aa522296aae56cb6d5f4a2172ab52c6bb943bc9579ea5241ea3452aea29079ea66a8cd642cf151a48a8d5cb7cdd6655d47a9953959358b95115290e3c90aaf17242548e93b9215450f67366b9cadce54d2b16f90b9cb4c5d2e2849090abd137171429510e51aa5ae5e53922e1372968cb422529509624e5a21ad93212727093390aa56e1c72145d532432b2cd4f2f))))))))
(br 147
(br 139
(k 8 12 0x61cd758cada932d12145a5abb1665cabc70929584e9b48b13a457d265a4a4e39c841abcb9986572525e929316c2811864bd4ee30e35bae45c93e57aae42c128232859a5c97a9dc638d655c89ca927f2bd56cd0e1a290b5c8e95044fce5aa21ec52c6bb2d29cac4b0a86a79488729c9771b4cad96329cf65fd6ea194316ee316f0fa78d51829ca14a18f6e707ea13f8c32b22f64274ca4bb4f861a9ca1ca55ec7)
(br 135
(k 8 15 0x16538460aa4cd29f2d12da7a8eabce497a8a296c1a889727caf2f466aa5c29c8e115edb2f4b1748db25ca2d6497d1da2544cd1c74564d24c8aa25cc38d6a48d45a2545451c7397089caeccd64cd4a498e296998c14b95f8f216871469f15170dddb61aa9faf9351c64cd3ed136e5e306b1b6c58dc33531c4f92e5798ed161d9c50d76579336da8e13ec5272b19d88fb84d14a586ef2aa5296a5bd8a2f4a5292b5589495d8bd51479d253b538b51b6c51e6bb15594ac46197aa79e8e9584a69a7452e4c78585db2497af4a2aaf0bad8aaca45090b6094932576525a74520eb0ae6a230c70986971c2a7162b9a844bd4ebd17a6dabdc721)
(k 7 11 0xb725c538c34bcbca4aa29f0f3718d155abc459c253d6f47db638d214a8db54855c7c57ac44bd86bb68b3448dc605ea32764b6c6c38f9432ad233f8c51b651ca41ad871f4f93b25290b0d5ec70a78f98f36e5e30d5ed3167a08a769868d04a6ca58e28cb714632d2ecd16ed31a31fa78e91cf2116ed1282214cb39e42c114960a52524e790b1cfe30c9b2e4648b56892d9494d32e42c70a740a5263b4d3f0b)))
(br 144
(br 99
(br 148
(k 7 12 0x9b5bae44b56ec11b65ba8457907a4b2487a0ea914674865a1542284ab15eb7608c154b1420e855e94373907a4996304e92a65b5522e658b77491732e7253ce72f4cba694353e0f4520e5b9075c93b649a24b4ab54a94b0a86535175b9435694933cbd16f2d8390f2bd96b5)
(k 8 15 0x33cb7a1699aa4a2b244296ab914260911306721e4a3305725bc67d6d3316ec1d09d454a0e6450f5b8a4c1c87adc9aba6b62dc50e5b5b5d8a110c68a2c5b996509a32d30454a0e6488560e842a56e51a0e65983b58594320f6f19e87c2c8796f5b7184fc2e668920e17b43879de26c428f2c910a74a843cb44579a6a9678d5a2c839df635d8a7b24a1ce5c61e4af15ee930467a8464aa54f3d28650e2650e1e50450d0e0e5245be5a55d42504cb688b754d0c77cee162864d4c0d0e0ecf286abc2eb634468aae20ea1a1b3c45aec67a9e7a284bb44c4fc2e6615a519d4874ec51b445b94383a85c7792665e8cd215122dcf227d07102428973cadca35c9592c61ad5e96adc3fb2ca3508db32c4fc1ca35493d39c87a2eb72ad82c5))
(br 105
(k 8 15 0x179524c13a4a9272ba993c29754e55213e5b986bb142838a187b3c5eb16b61031199cdc498b1a58c13a879196a95554a41ca9628b722e53dcc83e04b0cb49ccecc514bb0e54346965d8cb54d556b29286a79178598741eb6a89074f5339b94d65483b1483a2f55949512ec56976a7252a8a672f10e5bd3c87a7ca48b7509fd0353176af9596798a5254e20f4f8588799f7921f29316b643d3753cef9e94f4bea34512daa97357e8a2bd6a5254f8594542c5aaeaa2b3c97a86bb17ac5ad85dcbc4ba97072874fa89114de66b91c25794b5e84bc4449ab59e273374bc4bc5d6ee3)
(br 96
(k 8 13 0x1455dadc5db5c55e2e445577394b4de0e55cb96ba5c2ad26889116b8e73145b98b119b89356c50eaa2dd6a62ca62e0b7a19539bb8cb797729152b9256ab83abc7988153c79cddae26f291569bc444aabf0b738b726eaba8c9b96ea7aec559ceaf838aba5c29eaebb26e36e52af8b9fc42dae1cd8a45cd74b88524c8bac483a2ec5578e74dd46173074dc94adf175d853cb55c956e714f3799a7c5b96a6294b3152e56d764e54928a55545b7aec71d2e0e12ae32aab1172c588cbc5d893116b710aaf16e9f16ea717a36e929da5c156aa62926522c5291528588594adc4da7c255762d53b94a5c61952428c32c52e25576a71665896ec54089ba529709b2a8814289b5a8e14e52a5668aa7718e31c629ceb5513e5b9b6c51c661ad46192d70d15730f)
(br 102
(k 8 13 0x42ca199e971ae859c641d1167d2c7399e45ccfabaec88a6633f0e41c9ca0f3d0b3679775b19f339b867d6c5accd7248d132268bd6c8bade5dcf468a2733558851b653c3cc1c1dc6af1ce83917678e741e9e4cdde1fc83a8c9e9c70f162a98a771956972a8bb1ce83d3ca2bbca5a225db3d1656d0718a6520f53176b919eab20ee357d8c839162e61e3a576081a1c3e163845161f0b17257916cf1422ddd25caeeb633d1316ebb156af9990f2bc87a9dc72d10271ab2256920e31112e3fa04b11ce8d5c9355559351)
(k 8 14 0x9f1364fe4d7b15a889fc6795a731b671a8c5ca239925233ce39c8cf4a55235ccfb78cf16e9dca467ae4e3d59112e7328b19e8899641d591c6892a8cf4a434ae4e33cd8c588a12e6de3150a3155226a59b3cc51e6e3398c533c94aa51642d472d28a2c692ac912654d12c652205115cd44b9a9233e2210e6bd0cbbd3d372a68b8cba79439be651616f531c34f28b0b143a2b3c3ce6e554c550ea65dd59a28e15cd6c1c53e53b8e5a2b72f2a6ac97264d0c88d3ea2bb1d283907a88cf35eb62dcc912e2dd0a54b145e9a254d545b98a54a9453562b5948b73a4a9ce50718a288a3c2a2e55d533d143398cf599475b9b8cf554b516162aaa5ad6c62977515c8c30b9889c450a14aaa6a50ab497a8dc6af)))))
(br 135
(br 168
(k 8 15 0x23f2952539186ef1329ccd4bd1024e5ab11222718cb524bd94ac4679ae599317783cce66ab92167194341c5ca5d9e355295b91f5989765b444c9c298a52688db3bc97d24d1b78db17271cd672d30a3a491125e51a4438ad495222bd9a9531934959943444b132451ae5de52529224b91ab3917221cb73ccb4146d53c89f4497232d929168aec709a22d5354b49ad84aadf45a97668d4d721a2b51a32d9489ccd4db20ed171abc38d29a58bdb7a7225d4b4e6ce25ee24a51314794af45cacea62df292f44f972b3a48c3272b72bc3557671a5da2c1)
(br 162
(k 7 13 0x509e48b34c5d89163b2461cf22ed16315a6b9276599b66898ec120e22e71b898525e45f02b8aa5424b4c4ad5a23150b25f1759c4d98692dc5832916a689de36e6a36cc56648b16ecd2ecd3306722a6db4bcc89836794b84c09c24b6c213edb286c7b393934c5d9a7913846d98ec1a98ef2f467b1ee2e90db5096334ccd2edc21b6c72b2bb748e15c8e92ec70ab225db72960939305a2116bb1ae94b059349)
(br 150
(k 8 15 0x33463976d10e666a44b11824d86d96291304d3692aab286958d642d6de5e50a5d95966ae469b0231ede2d4c24299a991c6639aa56d225893209b63b3ca1b8c9a9aabb28e2bdc66aac5a21b561344b15c8b131ca3b55833930ab097318a5b8db30d84b0a045aa2e51d8aa154824ef6db25e315b7531b7176089ba9f1709b4f95edb5885d936b53045296aa968ca4669721b72f0af6d9df4d9485a9cc40a148baec9a9b6a918acdb089a98a5ce14c2ab76d16e6dd8672e129aa79591aab18b8b9779592a4b2b46e33118a5889cac2c55543368f7b18a53e15de18edbb396531469d1e2e2156526e244c1a695597aaf69162a3acb111ab3929f590a962acb61a9ba4639537499a153295a8e94a84d9a3292257913274ac6aa4e4e19a8f31532913ec115b408c1a3ba58b49)
(br 156
(br 96
(k 5 8 0x344b8a2e68ca46d96a36e4ab9186e31b668b54619aa45dc6c7)
(br 87
(k 7 11 0xd13146d9a33d1935b4cc8b9862c4ef2b8a92a6db45ce737192598e16d8cb1c28ba14a53155229467ad5a3291a254cd1998db8f8db314b594ae46997156c0e11a8530a66344914486b6291130d4ec716a5998e2c463b3463ad66a53db6e3)
(k 8 12 0x1351a28be344a9aa6d21431552a49b5595a29aad46789b9b8a95c9c6cd262888c930d9a33cd5368d15ab1c949c6525355c8c33149da9ce36399c65a2238d136385b8d31f1aa5ca4cb2c44778d188a92bb0cf36b1cf3991aa68a52718d14a4e3d5929445312234d1c268c1f32524ef4d51716e77a2fab0b73444e5259e59a0f995d888a14889b6912d433d225ae658e8b292688b13444a3a4e12a9532c45890ed126ab0ae56a314629c65526a68ad522345292e470b546a9292e77a3d1c25c94754e52b5548b322e451d254db677aa4951c349428e11a2778b329ce73730a2a66ab938d9ad3)))
(k 8 14 0xc54c477ca4e128e566a64be938d0b1748b32f6526d142708b14c4e19b897b6c79d4c979e717949255cabc3a4da5250a194d51aa6d25270a14f24c529292854593754cb957aecaaa7ab096141e52a4a62c7262749652bc5ea5e52384c5446ce4c462ca49eb54e3b88c52537116194d9d8e2dcaf2cc99a9ac720ebd2c2e135aaac444098ee9a98e32c45e996126b734ee626f2f536cb291c6e1216e98b8c918bad1c65caec47e6e7197355a4b04aca6252531ab91732464d244c5595266e446a64458e32531719e6c64f49e9114c6c65269699cdc98b1ce3578aca9337222acd4ce3698ef34470a22444e940d4c444f27498559693371b668a2ee30b388ae71a4453122298b2438c76aca2e192a945d593cd8c888e145e6e639724c5c6af292888b99891770b4c40a22385c65cb06d2cd)))))
(k 8 17 0xbd23e2dee2db18e68cd44f9a25398e33cd14ac9cd4e6e6b8c7a38e31af5397c4467a9e6bc2c49976244a72bd622c52f0e95bdbd9e4e4e9316ca67d6f0b5a7dcc19f615aa8a63d2ca58a59b99d30545a7dec5399f639489f5fcac99eb732e8e2552f718cf36cacbbc77d1c5e9b6778c168cbe224ed1726b37152b726a578c15b9aeb10c18bb1467b06bb898a6adc5ba8e3462e9f262cf859470c72ddd251e52cf22e6b98e8f9394a59f4f1298b9399a8874e6932f1d2a4abe0e45d07176e735c629c6c70878388b1a2bb28d6e3a4b9638c73a54f1f26688899085509221d53311142b96390744c9b9c7b71c79f172a9a936f698c725576cf14168863ba4bcb449cae6268bbbc5bd11698e934576445472f172639611c6e718e9ad3c1d59e5d8b3629633712b2f888b4cdcb918aab1a2c78b91113250b1ca91c6d183abd9b2d)))))))
(br 136
(br 150
(br 108
(br 156
(k 6 10 0x1aea512a52aac9aa8234ea6991ae9f0cd228594a6e22d5a21d6ba2e4912966ae717152aba3149f26d2a244999ab0c4bda24acd3ae8d14a96d0eab99aac469863956954d91b2666acf)
(br 165
(k 7 13 0x11341c66c5c16495136d129e79a629f578af315663354e23c8726498a7d8ee71a2578cd3460e2e62eb11ce4d4d38b88f26a9f63b0cbb8a728ed3778f334e2e34e0e1747318698a7d4f63af42f2559a8b931dde27e1624a6913e56a55363bc812275b277714bda6cf)
(br 102
(k 7 11 0x2369511ec73446396a7119e6388b20463a74bc902952a8874fcd71ce5aabce33512b3896633d4f9ad449f9162b59f0b172264c32048b95887264ab6390f2bda22bd669b1ae24c997383992131e9ee742d562bd86c5)
(br 174
(k 8 11 0x5c9e45cb1c3c936b51d6898cf4da2c639ae77a8c328a31c4ef3a8bd3bd2a2e66a9112a39c59c3c52b1cd34e8c332c5ebac5eb4ca7996c7488e735c85bbd463d13b8792f9a85ec3d513896731c61c3e1629c55b1dde31ca31cf1317a63b5d364ed1717a67cbd07699cc22ea6559c644c95d9498963553a8b913e98af4ad9286725ea332d4a58438d4cab27b292e56a4bd4f29f139aaec5e8bd50c5dbbc51e9451cd54a21ea519f4f11ecbb6869a946baf5223bcab38e6261)
(br 93
(k 7 12 0x67ba44795f2160c63cf45e87db18bd296da6456245d3726aaadb65e65465db4699df639eb5cb6aa2495a64ae1645d8a1d4a55cd64a1aa61ae719a929778a3a7ce74dbac1ccab629534d917778abcbe6a28d214d4b133d7225477aa32f4f5ae156bd39dd74f0577795967847af48b6b8ef3162e33cc363c4cb88b0a17550e2b55e9a22aaef1139b98e9b26ea9c2d2b31)
(k 8 15 0x4ad1741c99a0e9f21656e2e9b893abbbc4fa264dd1754daf2f15b77a0e266e3739336bd3c97a16798ef35c77a9d7a35d0b61c3c9da1644d3658da6cf21e6989f2d57222e9498f95244b913731d2b6d6b8d71de951516bad67634cef2469b988d724467ab6262f47998eef0af79b146ba6e9e18662a544da1e9f1868114a304b9738d75599eef15e43ccf90877a9ed7a9af45394f54daf2b0f32ad5e44da7172768b93b558b97391353d9e42d86c71ce43e1630d13a18954d9a6d1398d343c1cd7a12abdb69173bec6d72869f8c3a9c4c7798a45e2633cab6bd3c558b56990f858af62cec779a21a7755ecc4c36f))))))
(br 76
(br 102
(k 7 11 0x22d1b40c47b6c5bb1c628c753a165908a36cc71b7794e8c7566c3710c56d88363895b3f0a3155919f69b8a0435ccf818cf8b93342db619f0b63cd49fa1e2dd2646c45adc57a1e9b678752b54e31d2b85a544e962d1)
(k 8 15 0xe3330c52c66e4cea6c133239cd7628cf2bd3a50d3558ad44e93e2c57255a8c69d9e30d4e30d3ac72c6ac936529374a5ae30ccf7093542d722d4b95193708594a4c61a9c67a744e936b1578c32e50313a68a15396090b33c28d86a72758f0f146584a5bc9d29c869296522f462962b53045ea46b233c8f0dacc97a68d657219ebd18b7134451a53350c73996a9cae45395aaf09d43a96763044091ecf24c4fc2c23d9e74a75c229d294bc9ca52b16b8369635a97148b3c9b94ac518e56a74579aeb189b4c708bd9484fca53a274ab1c33329729538b52ac4e66b2958bac53e062272949913226c73058a2dc779a663b5ceb5393525469c0d6220481dc439a07353453b1b))
(br 92
(br 102
(k 6 9 0xcf3443e8cf4e923350dbb2a4236e6a6911643d4647aba2b2c52d64221c93116ab116b79a9d492a42688459d66ab110a3158e33ce74390f2ad6e2151e81)
(br 135
(k 7 12 0x35ccf266af18e2bcda29cc55a8c548e04a793bad96d5568e23d551829f53ea30329a4a55e7595936d824a471d5499a17592f2acd37262c32931551c08c533e0685162949d626ad34e8eb38cd3518a3aa2cf5a94763d7433ce633ca75a8b72158233d293149d63dbc4f8d7439215658623c9f6a9593a59e5649f53d62bb155ac8d59792f518c733db64d56339)
(br 141
(k 6 8 0x1291a6a398ecf18e2ec74b1d9f4f182758b7898eba7cbc2cacf368cfba9062ee668f14f4bd9e3056e3455648d7a2f562af)
(k 8 13 0xc6b8495943c288322e9d9a89f40b149d92fc194fb2b8c3a6f6608ef35d466dccf3156a21cbd63d1cac8bb2bcd77093659547a1858a0c62a44a3a766b3331a5fca3b293a778e92c4a3628a5ad467abc9ca8e6a41d4754e875b1c67794f3bcab226cf5d953205823bc97af49bcd55f511ae35d465d8cf35caa95b5117b5b5782d1ae35ce74f9564ad6e7516e6bd358233c9a9592eceb790bd42b1452883428c535d6a60ca4aa94f2d4ea53d4a9d63c844d59e6b8d52745da1722274bd91e6d13a60c8467b1c5399e47a44e6204a31025889b1889b399b4b1a629d1b6c1b292f17656b3c67a6ad55a92f51c47a9cb735c97abdc22cc6bb1ca318a67ad4aeb0458a4672d310a578af35e662dcc72bdc631d294e863ab27913ee9484a3a8d4e27c4d53ec313e73b557626c8b16e579e49d14e6ba4562eb))))
(br 116
(k 8 13 0x10709f62996af20ea309d708c32adde274ab57aec38461b3c97abd771b0a723c6293a9f5d84faed4627d31488b719f314d85bb14cf32c62aed5f0f21e5d98a244bb4e91b53b1c5696a33d22316b210aa113567ab497a2e4de422cd029d7093d26a62962c327a31f0a4a6429aabe7658cc513e9d2c6b12ee2613e40a745dab49bac662d30a19490f4cc4fca53a30caf1deb72a25bc1c53e8ec75d86aab5334a491aec5a93e2f61e3be7f475389511e4fad487a749aa4562eb15e1c55618e955b845a849126e956792b29e87aec4ab3d260bb4aadcd338433d2a92a053a22c13abb20c5934a549109d215564cd66816289d2544aab44aa454ecd)
(br 148
(k 8 17 0x2d4a31b64bd4f565762f4a52755f0f1662d49d348a325eb52f4a527502d314e4bcf24096a25e79529614ebac429ae564ebb5d76274c52b2bb578e12145dc4cd718341cb35a881368494e92f42f5c70a279b698c521eb52bcd38d94f1ae90e543c90b6d2275914e42a958e1b45baec9ea9c9d75a84354da25ed314ac710650aed0a33c3e9d6bb5a869984a589f42924594eb446b94f35d5e35d76186349b461ad434a75a62943a8d26d1161c576791a25e9915553eb513e34a75d6b122644cebb6885ac8750c736a4226c728518a36cfa5944ddb47d428a75216b6f2c68510abb2cb4b185428c34095a4eea4ae85b6d16a1a50b59bc9653146adb46195f591f5421f5a2c1)
(br 156
(k 8 13 0xd529463b8c9799a0b56a0b54a1d4d36aaec56e6a779a633536a70ea668cf528a72edaac519acc95a0c2596b42b4b39923735d48b519aa598b844a96e1654a31d9e4d46aab46a93eb55db446a859698956693d18669d958e30c0e55ecd34c5bb1dc66147089516b336516ea529f355d8d54dca1b8c66aa32b41c669c22cd6f3d538c733466aec579d49fb84d50d2a562a84709a62556e30a852544db5576254931c29f2ac9b966b71174ab554e285712558ac10b5ae8a1ad52a2ecc1368e33566a3149adb5590facd0db311c8aa9aa6d2365b84fad4e35d136a1b448d99a6acd4f22d53513ea315e5ac3c369463556aeb34c4793659b3492b1)
(br 172
(k 8 15 0x5e4709861c2856095e2dcb2b1aa8b844790e21cda41a0ec32a6af5dc3c87aca2be7a596a230ce34d93d77c0cb88cf2689b3a89b40e7ab2b1c2dcef11e6ad4cc75d8c131d4e5892f28eb771bac68982b68a5708c12956e4bcb185aa2cd0952171321eaf11ecd6095d0ea6aa043ca7abd102c50d53c88f66a95c23acc718e665a675a1475b04699c26d18acd5084d073698a5858cf70cf45e92b51051a960666b15225916e5d925314da137794f4c55a8c73159a2545ab6a75067b36173d22666b15220ca3a89b79156aed945ba173d3158243c8799ab72ab0b12236b4c69b156269)
(br 180
(k 8 12 0x5d9562558e6d0d339a741e6c539a9ecd17635caf368d33ad3a4d54f66ac41846dd955a2eceb10eaf16ecd4e90362b8497a2635d135d9035789d3158e226bb2c5d61c4d3174e153d9a912866a97536cd5998e12dc97a6dc65e68e574cd859133358ac112f25e4de271b5d8e11c6af1c277a8e06274913458e385031c258c6d822dcb12c2719aa63aedd626ab119e913049ab84d16689894f44e36bb2a2a3c0c719aa38636c129a44ceab293ac72a6a394fa8bacb0aa629dc62758ecdcd91b334e117666a4458b44b292a928b16ab05ce79)
(k 7 11 0x10f3ac879d65521e75cc4619ab6d17675a94798b22055acd0ad26e064ddb63ae7e30ccd9aac4638e233dde30d362c6c3146d70e2af878c34d6362c49ab0dd62b47127f0b11e9b66a44aa9715572a186bbb69653ae624d54d12b711659ad11de8597127669b689b2ed0b488e346e6226d9ac1)))))))))
(br 170
(br 156
(br 108
(k 7 12 0x60c5910a2e51a5a8c552c84a79d698b44a998e546535d25e89cd4878b9439834c9234d69a345352a2b3949359db0c5c8ef4a8a51d4619c452ae64239c73dec989dda22e4e322729ae9432e52938e6ab11d694a7623e9525f5d4d6f24dcc74d55d3895f57662c9252958b235cef909532b32127b2b4a8c326da238c51ae6ba44e6af3)
(k 8 15 0x68cf454cc79ea9c89ab24bea26167aadb148bab29589f98b8c778c3638e11fcd36a85caeeb660c95a3ed5a89232ba53d4c4894ed5176c79e93544c69a1454f0a4beba68b046896253ad6522df172a31f18210d6f2f71bac6d58253d7229cc5639639b853a8ca7a96b1abc4294e62aec29d82304a557bacb694e3058ac709b3c875315825ab4e5216e9baecc52c6ac9d729ad97d2c58115a3c92ae119268a967a58c8bbac5c987591d667cad57d3dc7211aa2ecaf38d515c9594c8b5252e113e63b046da642bda238e4230cd55a982b12e93d47ca7ac4e33b8a7ca46dc7c35f0656e62b118679b8ef622ebb172adac49dc7cacb8d2247c305c36d2a74f2533b62c3c71951c08e7b68b2db5ae47c8bb5ec660d2f2df533ce262cc779a73d2bf1f38e62163534bc8ba56a0adc6bbce9f1b))
(br 141
(k 8 14 0x1175fc9a96f1f16aa89970f0e69189b1df696093d5d56a3cce75952332c95e3431d7a9fdd439997696ccc44f4694c2d95470213d8babca727ee72dede48cb11a25cc8473a44a4996c10b794ad6ba3249eb045e96f2117ad914eb5428e91a32116751262b54bbac4b967978d9738f312f9eb9d5e32d6e54d4763c4c588a4ac4b7ab6b99096d2cb6927aa3d75825b43e8bd91996c12d45896a91a890310e4c935799867325ec68c3a8931baad4cb25e2f4eb9fc8db2d722eb789735e5e35e8e246af31cd76485dbbc8babc5ea2ed75888735daa176639d7212d490972c15b931182af35de74f)
(br 144
(br 172
(k 7 11 0x47cbcaf7291cf4f44c5b91a4abac3e8b25d52a4a460a050a5a871a525a94b793cb84384ea94b44708bbd2c6096b6f292a1d8e5225f2947c4bd1f3ab8ef21b4c1143bda145e9c2752971a31ca7a56c1102b562ae439a265e495609292e61e4bd4925f1f56ce375ac4879634fdce5d5623cd7a5354315e63a7c57ad49fc8ccb61873976afa78bd54ca1b0c5cb9dd639e26d9)
(br 167
(k 7 13 0x5b52f94b043cac4c93a4a9a465bcbb73b646396d60894b9db31327a4a460e5379609294de1ee122e7391713ee725c7094ab79493d366a62f551b08c9639174bdc6eb27a2c652315925bd0b39c94b24b7ac5b2d70c52ed8e50d2f7593760937297295bc97ac4bd6c89ba5f8325ee126f5f1b2bda88bb8592345c12a2f374bdc64ace3183414be3eb9)
(br 137
(k 6 11 0x13723e31e7f73059af2c114ab1948b130c739e6a56c8c13644eb1d933d23ea88c7648c12ee5274951b49236cab48b9de9f9293666e9b1d26495731db361)
(br 117
(k 7 12 0xbdca56113a3652a52562304b73496f5a4e3584fb951b243cb794a94429434aca8c8f2a64549bd93fb0ae497af256d768fa7a25f95286b4dee52e12be4be5239d23a88a8cbeb652d3f9e8a5cbdc78b17222e9d31e7a7193fad96f8fe045f4e34ae964a56fa4891dbc97d455b38e86544adc7ca1a2ee3a09434be6b6d)
(k 8 13 0x1534a49f9538fe6c81ad24fdb24de527d23e94c5ca890b6391f6ca1f6f1de87d0c8f9296193518aa8a753f5d94324c3450abb5799512bb7b23492a76914eabde4a5976252af26ebb4292a38d8b6d2a225cb9b5349256a1ae65221f29bc937b4d8d826a5792924dd435dd449bd6d3d81929544c89d3690c13a96b49286cdde4a18e39a94b6d23ecda8647e2f632d29ee05a6e12c2183292c2d9ca89ba7e586f2d9327022d4b13254a2165be53614ac6ca16bdab5722b7491a779605c227a6a5b3371b3611376cd4cc71b295ae4b798eae92e3657729b192f43cd331d0b1a75b2929492f5cd44a1a829bb66dad7)))))
(br 129
(k 7 11 0x1474f431d92e327a29cbb25747aead4385c6262e3ae8a6aec70b8cb2b16d2c12625c931a993156c98cf57a5b531314cdcd5865949d38cc2b1d92d90d55d8e7718c52ec57b2473ae53a1c6e135471ae58253cc939db22ec57b14e31d264a74a4972c126ed9958eb44e4a314a395e9d27a62b0461b664751)
(br 117
(k 7 14 0x605471356194916ebb60da46c967384b716eb116e7092952563bd4e8e12c453a52b510ed969d74a3ace9e92b97d448f8b92c652a49d24a51fc3931ba9474a5a63a494e1c8fb4d755a9314f4949c7692624bcb194d758251c83b24a3972bd25ec3286e76c897cac71a5495accc1929a3bbc94972bda8d2c8f93d47d6a3553d1775d23ea3da58230c8f26ab96c97d4ac2f5ab6f13b611ae53ae6a33f)
(k 8 12 0x9498a2dce1278e1158af30d0a2533135ede4c5595d94918670d2c9490b932b36f252bb0ab049d9599293b4f65652c9398855e56bd6149eb471a17b3116257cecd7256b3b0c4c57a4a5622553561856d2d9262a48b7292e11c33b698d16393116253d4770ca45dae494a8e9dd256a4ec9ea5ebd16f98ac43396fb1b0db35d26a47c5ca578158c95a74749329125e95ac6c1708db252b0b0cb0a52af16a95ae6762bd3b47d2ba792b4a49dcbdaf51))))))
(br 154
(br 156
(br 108
(k 7 11 0x1474bc5698e71c7c5ce275b172a998e71d3c9da27432eaadb021ae63dcc73b445cab626176eb2a6af252d722e245ce79ae69e23f9b28f1722f43b1e74346367194f5c98b38ca7a2655de8a1abcad9af2e55f9f286cf668ade2cc723ee3ba91f31329116e3aedb41ea9e56e423443dc19812ce58a94bea44bcae74a124b154c9fae6ea264f31ce51ae4a9a956a46cc754c4a91a495f467ae59b85)
(k 8 14 0x2ecd132434ac46397634d4aa10b97594628456ae5766d16e5394f19e71c0c949c6eb57871c0c8f9aa538cb949c6eb518e30eb58ef48da6671dd454e7689d75a64bcaf30ce10aa354daeb22f135d8badb41d53e51ae490aeaa5639e49790f5788dc7c8d89f5cac48da9dd60b9a7cbc3bc4d7646ceb0adaeae5a630ccf29cbb3158e9122632f1f23f732db2b12aad346362bc489471b1ce53bad5622c8db3ce725e839ceaf21e57a9dc62428b16ed121e8bacd720e42de36752da75a1f651cec563b344be264bcc54869e46d0f29ed520e5d94eeb8f921252ebad93346e864bc75c6c81aac50b1c8f9135d95b53d8ab9ce94f55c5c9d7330eba7ca4699d75bc88b12367d2568da448da5246f52508d368b842c6f24c9a3811638d8b763b3450962346524ca9499ab629e5227d8a43ea246ecab9c28d11774f207634ee92b5))
(br 108
(br 117
(k 7 12 0x14714b5794f0f2772b1024fb5c29c97de8ab29ce625ef62ac90b5e9e21ee34a499aad3e60455cc56abd156146ab6b95e1c69d266ab4fb2411a9d8788d539174f94b2ed5ec30912e65ec9a36a193dab89d2e51b5691b518ab2e4f6e7)
(br 153
(k 7 12 0x33d1f1ceaf19e5f5cecd8c7a1d8c485ce31ce709373a867119a63a349798ec557859b9c4fabc97b3c81b1d734f29e5068e578b3738e742d8f1314e878cf27d8f3b12a3cca353c95a7f0a4bd0b39cf327f3642c9fa1838af45da544ba7d26d7)
(br 135
(k 7 12 0x4f44fe6c95c5ca3d0cbd91b1e6afc092bb4aba45cf3b1b349eaaea589724d9a52d5fcc93d27e63a94912e463b36ba50d4b196cdb4cc461a5e4991742ec62b499b693d98b5cde8c72bc5467bbd18fa73993d26eb0c84b0d75515a9434f93d5454b65cec529e658d2159d4b5e8d72ed634f)
(k 8 13 0x53d5729f29276e30f357857bcd2e57d775b2a6ab8d753e6e2aed79da5e47d5729f838b8bd29473b34d728e6c638612e7025d83d173752d52e28c5692e7518e71a6e9521664a359b8519a5ed636b8d158477ab62658c5ad5e7639cd733c71af4c9a7d0c9d93f6b9574fe9e1af3f89a4c4bd2ba78bb2e66224cb3898a36b8cd3bc53c5ca8a7ed75893145d3b35d92226b0a74c2926ab14ac712635d473d87524ce2b9678cf18ed72a69118e71a9453e8eadae57a56d3d66c35e7e4f99c4ea4d87032caa1849b3c3996ae72a6b2b1e2633cc723e47cbc9cd6532f024aeeb6d19b578e78f94367d8d9a69ccb106b52ae6f4732e957b2997810e63ccabb9f3638d5b8b92b49dd4a5aa647cd369dbd2e9a5b28a765da662594cf2ae7327f0315a5aaecbc84aabf0233eeaa8b35af1b))))
(br 144
(br 92
(k 7 11 0x2ec58652586a25521e638e15dd7463dd4539035787335da62c44bb5dd653c9f1d6a3156ad5d9b4546f65b5512a2c928649de4e93984babc5b562bcd8d3f3169bac351a7b34898d1bd8759ecf312ead14aa339887bad3e58c4f9ecb7336a318e5dab69e34d0f2edc29d21e2069f29f0f252d73d83eea4a19d4e243cf35189d27c34a4d5ab5)
(k 8 13 0x1c6c2927791965da746b9c68787132d76b1179568cd167332ed3ae1276898ad588af6889521e32d769d295c25449d1d6b10ead10eb2ed3ae1b49e45a8ad2cc9d295a643caeab576758b1976c316ad72965dabc34cf24ed6aa550879176619a47d13aa5588af3ac8798e5da74b568ca44f59ab0849b35e634cb54f870b3c94a4d0b2767599aa7568a11868fd8c63c4c5e95ae11568193f63d3c3cbad76e92b61b54b15399c0d5e53d135d89f38caf23ea32ec67f522b4b24f5a21769fb0a75d61e4a319e2b4a54ed3c34a7d8e33caf27e4eccc318ff5b27e4ec2c3d9475115e5185bea4e918dec1652a29d3ae10c72dc14ab7525453d509d227551b0d3d9ac9))
(br 90
(k 8 12 0xad9479f917b1949ab8a3c4e670326220c4cb5e071b103a394735e66eb0d781867d8cb98d8b175863a646a58ab9c0b344c4e187931818c733487923311dee18d8a3c0c9fa66eb1315d9631b7498928e9291b8fde4a3a6675a37650bb3a903c08514895b51f3256f129d5c830a94b0acee1344a594652ca3c0ae46bac487ccc52e622ecc79e93fb0c6c99a7eeb94d746d8e12c2296e1509632912f7093f48a64355b6576ce4969697ae61e2ecd71c247d9b631df138d8d520ee92374926474ca461ae5d751)
(br 102
(k 8 13 0x43c8fa1f1b1622c91b4c55a29495489e447ce646cc5b2a9e5e56d20692d9499a36c520675a7752b912a309314e873615622c71b27eeb9e8b2a7f0f3ac4a9c31be493f43c9e9c31bbcb2440e9e40d738912f29f3358c97d1c99cac9fb5e06324e91b44acccb2b1c35d5e5263ea3117399c2918d88fc6c97ccd4b1333f75dd434481216a3cdc2655ee32628bb1c6d9a28b84c9f49345ce64dd969d8797325ea9d1c63ccc70932e31c75b8192f40c38d3b0f23e63cfdd76905124e1e31e0643cc78d9033acbcb8431e1e79b48cf1c6ad28c398c72dd3b0f2669fbac39a0670c6d924cc53bac7395767c6dd21237947d5b206312063ad944ae0687d3d735d12529f2b14739cafa7cbe0655ca316f130af4a89167d8cbbb5e364bcb316e8fa55d751)
(k 8 11 0x44d2f0e18d95635d7253cb987abc2e65e2e62658ccf44e364f61ebb12f87a6638636d323e5592f4ad1b588cb538ab3544fa26b95dbac70873384b931c97aee1e43ca589f87a66c92968989f58ca4a3a1eb9758b93851321e5cbacc71c267b4e3630ce11c699b243884fb1d5a4ad46b98192925cbb13d5dc6ca7a768992f44d764bc4c973134ed5f03206b19339d94746e26d30e1bca92948b340ccb4c8e316481d8481a974964881b0cd35cbaea29d))))))
(br 146
(br 117
(k 8 12 0x1213bc91d446a8ab748ef648ef2ae3e3bcc15a49596751948b7324d350e669d28643d6a50d9a4fccd608e72ac97a069f1aebd25eb33bea24bd3f25f5b22f5390aec2bd8250d9a2f6a232a9db244fae642e31de7495928c3b96ee917b755a9474f45b9e4a3608e1668a3d2d3d1cecd28e4f9cf811039fddc95a0759a893b4f499d6642a709f26ea2a1859d45864849b1335115e77d0d924fc71b4c579de2e5a751173430e641d474fa4655a6d7ad9)
(br 129
(k 7 12 0x143292a1ccd5b2ae9f96129e6ea0a87510dba8ab69e8ae9b33d56c3be6f516194338c91987372836126e9fd4d9b632ba4f4efaf9514cece45ca1abecf3be7e35cefab8b922ebb3249f97c4cadaa25453da9867c3c62aa32b0af589516199ebb6697f26e48ce7a8caca1933a8c3cb1a664dea2bb5c97f89d6433cd9779a53646cd7cef62963364e356da635d5ba1cec3653325e60b8e8656ce327ecf699df31)
(br 144
(br 172
(k 7 10 0x38487ae46990f2ed722ec9b50899a7d0f1c6bb60de413e85609422f2e11a6b52f4f22ec50d770f296d3176cd5cd44609c22ee924acc75cb141c59a19a49a49c544cf210f39b34bb5cac4a19414cde6286f330d3b4f95d2d4c3116cd44d7650e1e186a599b514ccbadbe56d9)
(k 8 18 0x4bd3f22f6126652d4cb49b3372f2a0a92b9216c71176d8b7a2eb167917558b331d9242cc95291736ca532440e446252551216a8b64ba47d17bd8cf19eb95a8b7658b7917a1d349f9df411d264dc443ea2bdd4d86137af93fa6a825bd17a9b64529627915660d243999a63b248ba86206f65456a31d3eb96bd8c2a2bb2a238cb9bc92b27b53256e3a4b0423692cdbb85d6f254e9257572c119ba9b4ca9992cdb1b84a4a865c89d38c71ae5a658cd71af791af690e6c92e582604cd216a5266b96389750c5c95ed30975295eef17a61992c56ccec589d258592102735c8b96996f2164eb246bae58250d3f2af412df3b27a73d4db2604cd1aea5282b0ae58f13))
(k 8 13 0x35c9796eb327e9593a9f25e9fa3edb1825cb1c5ddae33cb19fa562e6a633ce7638bbb5caecc463ced3e4fcc74ad66d9292122b5122afa88b935369608b32f5b24cd695749bc5c5babeb31b642d71aead2c7668cd186d9292c127e6dd4448848ad6a24f5b26095331d9b636b8db5c4bd18b771336dd8c9fa5691161c08cfb19235d1b6b1b04c6b35c228677aecc713656a9236d72b529245d6645d8ecd1492f6d2c10afcfeba4bd7ad9988b1252e119eb91762ec5da52c31aab95ad44588b336ebab4b346d8ef61972544cdb4b0430cc7408c7256b9ae89126caeae5315eb66b30f))))
(br 166
(br 98
(br 129
(k 6 10 0x14f0c163ccc9e9ae38e73210c729eab73a8e3359e9d94733d872b2926491333d4f30e731b1ce2bd3fb18d9a793faca7723)
(k 8 15 0x11335c29ee735e5639c9eb5ea639d2b3244f4e2c8af3719cb642ac40aedd239e921267236c6b976815c86bd24a7ca452ce4e90b74097a33539c38813f9aeb9638d71562147ba7ab26bb9c4a8a34f9aec313e6baf46ba76c96c8ef2b32b1733927cbb35da6364708e75c9369f0815cb5c5c8b94b99aa5cac2e5cebb11a3e85d509633960c844adb22bcc12d29fd8d9a2f49cca47499a60cac95a7e9cc85c248490e0442db49592194d8dae4dd6f31ca8cac9e98e5c6c321197179d99912b66da4a9963390c93850a2e56a36d9a3853b21a7c3c90af231e72a4867b34559ce851b3752565ea43776b89d3344857639d836d24260dddc2182e71de5d98e87b5c6ca9257e72cd10f6cb0ec63bcc70c79ccf49098f7318e9b8985caecc717663ce45dad4518ab3cdae5cb645bb04bc9b2a49859cb369f1b))
(br 178
(k 8 15 0x13f34c57d8f1b0db98c3c98c0c3ca3631d03749722069564898af2c918e81ba4bd9a670d26ba3a4c92668dd271a4cd1b1d270c0eea34c95cdc9bc7ed2cd1d68191b19f0366d4463aba6071a34d03ba91b44cc0c3c67c0c61976eb4291b22e9fbac6d98f0f66ce44ce9240f024c487a62e919eb923663d245261e52dd729ae93346c99c0eea575635c470b4469a634916e70a567221e9f2c6dba8ad445e724a6964a67e3448fbada635cb4a54b4c5cb6b1e3648d1b2731731e064e4db256a7da55187b049f9a23447390268d7d1a31cd14d9634c487a367f20668a6c8da068da18d74c5a68588bdb4baadad725668bacc8aeb4f2ea68cc4ea2a76315f4f3acb1c8cafc5c53d36af963a1aa31b11a4da8685cc52a5b49e99a3348b8511766a975d15a31d569517255a0475a62d1428afa629b34c35ce240f4b4342c75d456ad9)
(br 186
(br 141
(k 7 11 0x2c49d244908b99896f6bb642c809a48af2dda2cd0cd34d9e3ad263453a334d37186baf4d16ca1431d6d9c8eb908596695f1ae98bbcd36ca94275d64e58e2dd5f5459a23463d7c6b9d6ef247516ca54619624c8c71e6d1bc8cfa48d35c86bbbcd3545b2b5)
(k 8 14 0x149292bd26e83b444c52b31d2a4dd2b68985b8991ae95d31c68d4d3f28e2bccf6697226e9e31cbd6bcae66d91ce54db247d535893171863c7c8fcae9651d5323f491ae2756f2b9993d1c2a8c7ca89c3339fbac62e661c645cd74ddb4e128eef34e6227ab12bed933e465453d146c738e57030699ea061558e4f5d64eceb35c46ae5b22927d12e34e76325d633e26365af6d1d66be546c98f5913fc9949b7aba30463b6672b93a89d2c4a49c64eb049d9d65458623daed918226caa34ab2c74a899bac346de26ea64fd395cb6439b4c64a7247db29eb1d4a5bd3d14f6c9d2a4d4c74a744cc756c9a6b919e4eb1d6b21))
(br 90
(br 202
(k 7 11 0x26242cb1a48b9ac9332c5d243d311c2eb94d7458e925e4b1c0abacd2c240d2bc08c0bac4acc473a6759cc961252999c494e96bad92c251e524ae6623f3f2c32b7595d4ae37512929f93da19612e4e95259a50d492669fca49993f5ca924fe53776b8e921eaeca5c24cd3f898ecb654918ee99d8b94a59d16794d2487d86b321)
(br 210
(k 7 12 0x3a495ab2292e135e535d2a6a4ce42e65656653511628f939948e1998b94a6a2eb27257e666068f03089ca6ba59d5f3be724e4b9a8c6cb9ae24a70235d61bb929898e99d90b2c487ac32917351acc8498873d7d3646d532771f51dde46c8d95f33a18d73ad591d6cda89314ae16d9)
(k 8 13 0xd136c5c99ad923646d91668eb4a6b35d1deacce46b8fa3659a336b2304d368473b657321236c08b9237792c489ca6ba22660ca4b1908d32e45cbbe7256495e04ac92b9919a5ca77214e5b2552162e6ee4e59a1732146c67c0e2644d39336b2575d7c13024a6ba46e7221e69977290f33d90b848f8e12b26bca61e2e5396c9232532b759535de3656495a669dae643511a25c96f1df4b40c54d5798c6c5c9de4cd4b9894b4ac85cceb3996c91b29f3111fbcae498b648fa66e923e31cb999d649fac243e6329ae8b73bce10b16996e779c35d19e779c3711037394b4f8bba98759c562d11866793156562959c8e1272b893350d615cd3c9ca6674c4c4e5a650d733b1294cd723673a5bec359908cd4f477a437724277921d4c4c8f97a39cb9958eb7793f67643592a69595990ceea3b5)))
(br 82
(k 8 13 0x99a1446d0b992528de3487a062af0f0ed745650b6c9793a67a5890346f1a5e4e9566bacd1b23085c9e4649871a286d9ae8b0b242adb2b917631dd72918f59428d16a5613a450ac2c95659b2119a4ad6319b6d4d90f3357b5b953344cf3cda64ad214a5c33918e75a065c48fda481963591d6e96692922e54e3e4ae6252e530f12b54ec62cd3a57ccc9ea6e99c0cccabe48dde58e871b6c93d253ab28799129187324a70e792a6b086121652af27aa58e799c6c186533f908af31c8d98e4a5d67918e5b5765b5d68527a9115daf936d99ce943a61e4a5d681899e64ea93a46d33cc8eb40f1a4a6d25521e9490b99a37a56c88fa668d9cc5d3846cc8d9a6158b13dc5aac9db0a364e99edbc68972644d16cb1c9ea471b2361a4d73c93d6453a58d596cca41af434fe52192c35de7a9990f2b30785d864395)
(br 74
(k 8 12 0x1c339183213029c9ae9db64163394891f46d82306424842abac79cecd76ce94a9a422ec70b06a23acbd6ca1464702306b270d7434b0254e72216e9308d0c848da83393a939bc8af15e3fd7c51d0c99c2db23ad0346c2cc86a2cd176525d6524751439eaf381257696693346c4ed7582275232570f2de91bac70c6ea247c9da63033aca1ccc98a6691c6db23446a4823349d2c89d509a2c915f9e8c33853a15563491835913dd496d4f4e22c73d47d0bc89a968b6499a3ea893b6cba64395)
(k 7 11 0x43c5d90f266eb13653e52c75c857b2489ca55a18eb94ecd73ad432121624d92ac9132eceb3865256521ae86b9cc90b86a2c10b9d493d2c78da48859d6b21c31fbc9a95e490d66a2cd1c26d9ce39c59c7c689a7294999b3cc75d4c9f19341242acb9d7634c87a7ce723741678b71d69f1d75371ce419f214eca7a1e9cd657228d2118255cf5ae2f4a3758cf39c67c2d9ad9)))))))
(br 174
(br 178
(br 108
(k 6 8 0x29f3125f3d2575127a39d519fa96eb1725460639da257c68b3e5639c98a26cf29ec963ccc9795f9493d58c94cfd4f98aa30f0c15d4d39889b8995f45ec650d2b4f6b339)
(k 8 14 0x13123ed123edb2266bb1c4e89d34d8e47cc72ae8bcc5130b78b8e363d66725cd1325e8bb84add0c8b986d31cf519f95f53c97e348bdc547a5bac6699e6b851aaecd3acb53052a19ecd1c258aec758eed3131c793ab1b062e4c589262a7d0c53d9a3ad735f26247e26d363c6c718cf262adce467a6633d1bd9b12bdd246593a46d2b5a94f60cf5c253d9b36d472929cc5c9ed4ca4cbe864bca7d26be25f494c5a644d4f25660e144be9f49a8c0c4adc253d3d7589534517292d3186eb40c61b1e621ae35e7b2913d9493d31dd2386b33154433dc2384ea58d591b731c6d256a47c9fd643cdd2ac8c764cc48ba5663d259a2369fcc46198f708cd58d66730f))
(br 186
(br 141
(k 6 9 0x35c77a4464a749cad451d6b031d245d36afaa24cdc2345175bb349c8cf5b9de4e6bec716aa49964c499c4e72d3)
(k 8 12 0x10b26cafa27410d74dcf45ed446baa244d3e33dc235cc765b4c566f27194735ce99e96338c95d1e824ac6796347262a3a56e31c26bcf6924bd47153a3c8c679af2ba8c0c26e662e4a7262e35193329cb15a98e4bc6898f336997d2346689b5c931589d4bead44692b4fd362e4e369a95b33927e999236497f40c8fd2c326bf3f98851ebf330cba3d2d3fa08b7cac81a674735e921de6bcbca3c8c779af2b27eb8c7ea20e73fc7c55986d923e519239ea9c1d5565c877a45aa53ea6b116e63b8e72eb17931dae324d9565d64e450d66264cca7d2479d6460a3e6cce5722e49d7084eb6499af2c12769c972899aec71921d4d96093aeb42861b64999c64eb044e93e546a64e5c6eb276275d6899aec74a8bccccabb6499a7b032c2d3172c75a9574ec6cc0ceb27ab0b4c958b99cb1d4b21))
(br 90
(br 194
(k 7 10 0x11b22634d6495ba4a9b642e61e43e668dd4453dc2294d79d874cfdd643e66147474f637290e1948d79992b4a533759918d9474ad3381d242e65646c5cd466644d59a19299e894b5c74b84b918ea59dc84679b64a5cea99676a8eb146bb28ecf7098951c95d4d9a664c7d4c6391494df49190f99b56b24a4d92c4e118e5c9b21d1c269b4494c854b39)
(br 202
(k 7 13 0x664c71d6691a6818c38dba43aec2d929642c274e230d233d122b174863cf4b1ac90f4ccb0e95b3311633173d6c93b74ab3211aa8d89dba73a48d3bb0d44b08791335c90f3c9d71a28ee12b6eb2173125685ced3a46cc11aa79182493a67a3ac50dd6d546d62584eba8d245b963386428d8b1385d62574b4ec99cfe6228487a42d3266c0b8495d46c24ed3135ce14cc45dc26bc851b15970bae9329)
(br 218
(k 8 13 0x1991a455b64529c24ae764feb2e90d13a887de57240c73ccc5ec3db23650318f0fac95b4cc6a97b3d585d3312669d866cedb250d3b5c887cedd24ceb3212369093344c99cedd21d6e9ac859b35b247cef484cde7483a43615cd44909666898e284d1564e19e8a7b5ebdc3d332be69c6e62121cbaf6d3384c09c351b0ca41ceb9236e125ea525ecda7933898a8d3cd141e7628e70d3d134ec63d648f9a2a5ce869acd211c470b467a54ceb44c5ccec99d672223e6cde45f5627113670ace6339)
(k 8 13 0x2e52924281252b11613ae52e11024a57219d17564eb70eb434ab24a5624a5c22e453dc32964470d2561d68b4a18e14c69226ce19c8c73aeb233ce729347243515c870c3c70bae52485592c3316c9d450e4253e52565291ded998843dc3291af5142e921b351b0df43c9036c91b40e62276d5a2d1b9086ca6c5c9138dd0cb7386722426ccf48d9b33158652a52c2524eb7095331d29ac922bd21e8d8e1b08eb43c69a1eb1989474cc95ac71b26703a4889ae489b84a534258cc48fa67499c93b2625c8e14c6529cc3c9ca923a66231d2989c6c488e1a49332c67303ea9394cc48d44748e194aa29cc3cacc0ca491f5c8e998c6f4ad5))))
(br 82
(k 8 15 0x4cd4125694cf499a1e18f0f4fd339893b1cceb4ce539521e9998b4cc63c3e624eceb4ce53a516216eeb748c36c8c331d9227cc736499c0c5c9a663a668d93381e5474b566231d3f40d1b162d5a08d916e70bac384c787a6631e36d5276398e975a3699e56529d21e4ae069fa364bcd93248d8c5233872a43c91cfc99c6f0a2870343ca1c6e626151ba0b34a9a8642e764ad29d592913bc3b1cf24a4a1cce364bc85a47412df3b1b24eedf9118e344a16497b7497b386533d13b3993e91d872a57c6495f94cf45df0e3bec656d6169cec8dd070b212065ca1e5187933d212458e23685245d611aa9e1caca87636c93b27f23287a55a471e44a3a7645cc794e6c47e8eacb9ca19c2645a75316e9fd070a206a313ed331c508eb948a19ea1445c3fb1e7a58a45ab39)
(br 74
(k 8 14 0x266eb226325d64c58f1b293031221769175d44245d610e915d89163ce49e93fa48e12cc98b244996672274b181931244e18db043ac63ba6624cd0f2bf1ba48b6a76c9286e92174990898bad991d7891a2e10c94d9c349207599e8bb31c70a068db0426e92cd1c2136759cc85c8ce164c84ea3ac8db0562242a12075920666ba46a9477193bbea3749a890f21f3d2de71b3a58f223be7b212df511de4eafa4fc9b558c46b8e3676a25be629f13d63921559c7236ce5447dd632426e7b4950495d459a4cd1f60854646eb31291aa6a0c6e72272c13ac5da0675aac2c9c275b8c4f59260b1cafaeea0c6e4231c89a7f4108a4697b3d26690d4458ce5b385)
(br 194
(k 8 17 0x334a127226ae4949c2c119a909c23ad425b44e76acd292e1608bb9a44cd234a736c49ec6dd4c89a42e724289d057233499a36b9489d4a89d248e92a08b9488cd1c264aec6d9c2a79c8b931c66aec45bae4216693256898b990aed0b192e360860b9cc96ca349ca8248ef25053bd093b485b23a5232bf212431ba88d93845cd66537d0c1909499e9219495924251e06cda8921324ab27cc4c8db3950e95c8ebac8d94893d44d82bd1d62ee568fa3647d031271b6082e522eb2068db048d9d6bb226c727675b4e72d5)
(k 8 10 0x11f1932910e58cfc6396f3325e1dee194870ba6630f1de4c5135d94f63873385a71b276709d22ecc3a48eba0c0c40d86206b95d99528ce913ec97590343c81a5627d9248da5a492b94bad3b5125e588a8a86b19f8d331e661c7492925dcf4998b997d460635c779ae9b0f25ca05031dea7d4636c111f136b14883bd630351877a8c48ac458c0c58a071b608eb45c9787f67a2e545af031224fc3d76236cf29d8e2e4590e3508e34a5728527689979709e5a739)))))))
(br 108
(br 98
(k 7 12 0x46cd71ae9cbbc57acd2b12b39a7257d3fb1ab24e69e4e4af156c72ce2624c4cac6a710e90aac8da95aee72062eca5909173b90f0e3212372b40d2a2fb3943d66c30596b8af2ce262be9e2be76c923e242a59d8af0c5231cdae3bcc7899a51c4b8dd69ebd)
(br 90
(k 7 11 0xe753d0f12b3940c618bb738736b868b9cbdafa6c3cd825d89cb5d9e46c8d9d7534bd7aef09dca88230d6324299ced4a2bd334e6b298b4cbb95e97903b295346d39588d74e5337986b9777d59dce27295618a5e3497ac690dc57b4326617a95e54aa1552bac99b51)
(br 178
(k 6 10 0x57c46d2b6d0d289e5463a0646f4a30d3a3ad0aa534b59266958c734481ded3646d1721f2b26703246d1a193169e04af8afa574a324d142967287174ac2ce148bdc4d166ce44acd1af9a775)
(br 74
(k 8 12 0x2bed6e64a1ce477b5a54f13790b19cd64bda6658e4646c9b256efc084e9575f0c34ee87632be77d5e425dc90ef455dec3ae3723a8e542bdce16cab588595e49c9af4f4ec58a8313ea84118491162ea9547a0a4b15e4d115977894acaa23dd294154d3b17ad73ad0a234798fe58d37214e55166e14589d6664bce25411ae75d7d1a4cc672669315eeb4d8d744c64c8433c0c64ce421592eb779a95c5394aea375)
(k 8 12 0xc933c914ec609815eb5c59992eb2fa39d1acd18630cc99087329c77d3d7a2f5a3750b24097a0c22ce65a26b457c849cb12d1bc8812f4bba269dc86c22c681ac877c6cacae30f2c7032864edde2367369e0498933bd96391e64418d750cfe2ecaf7787348d36585a721ca85926cabbbcd323699d0c34e3658e1f8d2668de6453e8255d4fbc8c956ee321136164c7a19a739c28c71fc689869b1d6988c990bbc9091b399969cb4eeaa5)))))
(br 168
(k 8 13 0x484d723713242caa06cd18290864c84b1c0d9a38cab7592146c4cab22eef490a5f7b19a8192b75c8c90a06e1caa5430d2b4be1e3a64227269b84caa44cd8d94917ae94e5d6b5242879498192140d2640cce40e86666b26645dd774920759176e93272a48495c0c9ca831bc2b1454d2b8d93969858b5d39818c94e4a499a9ca549cad5d77506240cb313ae93c85a9e6b235ce11aeeba487928475d26723ad92d5)
(br 156
(k 8 13 0x215652d4a99de9112254e562dda254d66cd0c53f9223bd46999315ab04a4acea9947a7b1c8d98a36d5756dae2d4a3d955b9898536ca9b1463b569e31caf162c2b34bd94a31d6a6ab0eb30f19e32d22254850596aa45762646a8f2a12458e2ec589867918691518bb57c6794ee125e98bbc98d0ca7a26c55a8bb1aeb12b2a71ae57a26c560c0ca792a614da8f2e15a95361450ae2b55295b3375f54c66dc58a54ca32b6a9b04a9b1eeb212266b8a118a91304cd16a451aa31b89535670a33498ad4a56896558e926157590b4c649475652a304589238d17653a15aa1426d2f2c1182ac8af68a149598ecdb295f31a384aa790b29116e6492268a149fb354a3bd290e19faec2bda24aac458966a75a8e70fe73c7c2de0ee32425a8b568ac443981e6af25aa9eeaeb)
(br 144
(k 8 12 0x619556a0b52b951e640cbb5ab84a98bb34d4234dc2a529ead94265489a764ed62691a6e15a8e132a57a84c2ac54a052c132a52a84b162ca436d0b5085eb5c799ae85ba88d33458a6d0b1e6e14a84d9a4cd06960b856a1636d1825db858b4911aba9632835f277571876119a5de943490b855d54a2eae153c8793b3b5a88fa0466a772b43c2754abb62ba4b78af3ac284e6cd16f75428bb3ac50ce6cd352e12de3c8c4dc4c4d259a26d0b8527e6389d75dd52a4a4a9b345793ac730b4119acadc45d9a22eccdcad8463dd54a2ed8ac9)
(k 7 11 0x45ee2688ac9e49dac7495a95922f496288fc3c91c0cb89931bc29331a27962481917b89174fd03c2ba4c2a3646d0f4ab2445c4ccae1e58e062072b256eb9fd6702cd1494aca4accb6b1ca3b463620c63b5d2b8188db24599a749758a4b4c988e120e8e315496ba570313a52cefa4bad6a384a48c95e67eeb13f4ae9244d2b4cc0d8375)))))))))))
(br 116
(br 148
(br 141
(k 8 13 0xcf1a633db29348c699b22beb92957663135578935d9b46999e3255e24ca55d9645597667897126e7176c928acf90849bacd93062e26c73abc24d76cf95a2c39d7633ca5438cf53867aed2e33c61b062e192759a745172d94b4c177870a745d99f213644bb06568112e6794e23ca796870b9e42759214d55e51d230ada2a6acf24e9ac5db239d474ad0f5a8e72bc9760af434c8f13949abe2e45c5de8acf25e8babd0e3cd354b898cf54e2ecd918664a9e4eb310626b1328b274c5ce285aa4c5214e450957456494f51caf23ea3c4c9acc59e22539112812be9fc8c42a42c928a5a8d59cd1d86c7)
(br 135
(br 150
(k 6 11 0xb72cc2ddde196b79089332c5a936b716eaf5eb8451aca28460b84812653a51d262bd62db1395b8e1428e122470a74b1aa8bdb28e162c5c628c7a2b3c2c9c231cb9166ebae858aed7ad5)
(br 162
(k 7 13 0x9f2cc6aadc5bb2c4398a5ba7e27cb7958a517293909de2dd66d316ea88b7315c227592eb09f7092b98947a894235470af56a9c85bb328b193511e73f126d3908b71929f3bc5bcacb34eaec284ad898cf5c9134d8b998b1c8996e1a5e651ca4a044b9ec931de9daddc216ee15e8b71269b3ad92c1)
(k 8 19 0xa52e4c50cb5bbac4fd3e59aec43b1c5958a438cb5b92e27e7e34e2e34cbb9596621cb7638b728ea4e252f41d7ab509344d6a1148d146bd6293b52c84508c5428c57589f595762858e2dc4fa94b15ace459a424ed1367867a95625eb647096e575623849fa16bb2257a1c22babd5bad6ca2ec7999ed927f212422cce54a364a48b72ee42486a29d24258ad58a3853130a5ed4498aa29d4e5ab4d142899d69894736d2ba89314e90b26db21b5491125daf4d960953256e122eeb1b260d6673252429c98a31cd91b29b272af17a6da72a59392116ec91169cb55d62bc5a9b6a59d8c1366633d0cb9e8db31e76a4849dcc709633b5256a5750b6c8bd3bd2b12657982dba892f4f4cb25ebd13675d264248449997172ca65b6c70b567355)))
(br 131
(k 7 11 0x2d49395f5527e3ce4f4523ea494f96a4e29252943212432d4085cc7ca149c93cb516d312b4592b3257a49cc924ed516f174fbac6794a8b8cf4594549ceb45d2b2ba5791761cfd3e49caf0a585aeccf5eb649089f6d96e5e9923644f91f27618c9355d630ceb1b66ac9d362dd5ec7)
(k 8 13 0x13eb51cec51cf551cf450c5b394b2b63e27ca1b3ca2b269e2d66e27c90a72a2a24bb1b664a764ec71764f8b331daa5153515f530b7afc8592eb2662bd3b908b79691f2dc96b1daa49dc2274a2c845bcb59ed3272908bb2cde6618bb4e477a6b334b59ed90c94e947325826c8aed1e7e27c7094279186851c25bb049e8c3ae8a59ab667213ec5294a4ad470cf4a79d627d3962d3458c70d3da644d4f639d73529eb1913638e158da653ccb2f54975d5642226c72725b89fa3bac75b64508b5569214d893d98c53649d2173a2b65e384b760b4e5a13a9f13f3918a4e897538b375b044b53e27e7252642d32c6648c5276ba27e5a35672c71e69a8a54f8b19c95ad993c5c4d92729c93ade8a24cb75a8e1629490872891f8b91749c85336987f45c33d768714a67a5c4d59f3317645cbb4fc9db30b))))
(br 144
(br 100
(k 8 12 0x1252ec928bb5549b8d21e44c57b3eb62548dd163e47d070a79ac6e6630447aee168919aa2917928bb48eb629a95176a51e7451e697c963e1cecd0c15068aaaa4abb858caa5463d3485a07552772599a744bc60c2d2a47e9a54c8fd04a9c2e4a2ed1b42eaa29c5e90b4a9234bd0abb3ac8da16cda28ab2ec5789a46d42cd3ae6b5125e879462744ec5d237588db8483c8d0b5db146288533d9a2758e28a40956cd858eb31e0e48c70d4c70d04b1cd63624b172a70b2162754a62cee1f3d)
(br 94
(k 8 14 0x29c9313622e976195e46d136791b59b6433d8e42d1748ccf6ca065144799ed97988dabc63a3eaa832167990b41cac4d62e1ce1631cb724e3e216d9678c762a7c3652a1e54a29cd942eaa3acc7a288bb1c4f99ed99aab4bea824c65e28acf918e714ae10daaf9a89aabca8b9d23818e1898c33cccf27a93c8e0e1cc812ac8f16e93b0616bb25e8589ec5ca2aa70b2a32f2173bbe8cf2168f2e4c717633ea231d8b45a694542c79cec75cbee30f)
(br 154
(k 8 12 0x2e49f0faab17655c4d17145418cf5693f071e62e5762ed5b1b19a619c222507678cd858a928450972bb5550628ca92e44aa7aa1798c73ac8bb653e48d0b12a4998461a242848b3d56a045c8e745c5cc6d0322f391725bd550624ccf34c57972d9798b93653e33cc32e55a8d1661cd1228c97408bb4f55234d6a2ed031121dd02cd2d4621350b11f66a24619773d3487713481b6a8915e205773d5088daeca2ce49f22ef30ad8db3c49a2e49e7ac319e22d76568814fc2db2a5)
(br 160
(k 8 13 0xbb22e81b6c4aafa2258a45eaa46d07a2a4c5d99f2323e6291f83adc568eb9e8b99691f364898c733e9a96e152a2dcdb20ed92475b236cf1866c8ad6697d2dd7636da70ba289f2ec85aa44d93eb9928a2986bb2169f28b2b628cd3ccdb1a6b715a62b0c6cae6aa8110bc28f39e95d3652a27d2b10695d353d628e142c4fb16aa36d0b23e85ade4a8d21669a063bd07aa8c533c7399e839c8d331483b653e27b1b1a651c2e5628b1b2072f10354b848dc8ca292f9f9a70b5d8cf36467a155aa5)
(k 8 13 0xbb47cad97d13af314aad9ec5c49ade4f5565c97d304dba29558b8e727ebb28ad3a9c2c5574240d0f6d90b56c8fd154a5156f2f2924e58a39d4a216cd177033aeaa2ec73c6d03a291b96c8caea162d61e2bac54f6a643e6e43c62a0771a28cd51469b3c8bcf6fb3b19a498e74ee2647d3b8194528a9dc7cc519649c2ccf8790b4bd238391f42ccf1b6919c22752331ee22dc9f40b14c298e286ea62a5434a666ca164a90b6290b92d551a314bb1865d90733c8399ec34084fb0d1e41d172ea20e8483a05724fc8b55b6445a7e23c5bd151240c40e55259e8a2a058acd1a68b8db2bcbb87a0e40cd91366916e81228cd2ccab2e465aed1647cbb1c2c51a687b2cfa9d18623ed34e8ab36d12274bb9ead54b4d)))))
(br 141
(k 7 11 0x3257d0d9409274c54a64c5c4ac6cbcd022649d30592176e73854b4121e638e1548e13ae2f4722e284b1738d979941b18cd4e5c22a26ca24679cf852a3738995375891176a8dce633514e57d8e31dde3849fd144dcc59f23)
(br 135
(k 7 12 0x1375149baf49bb6d3f5242edde6d89faed7b4725a54626b1951a2889515732ee9b4f6b3531d66295b6c8e11b7491a7594c68e14acd67c5c79a6628ebb364b7aa633daa771427094ee6514579b75917acb9b751449715467a44c70d14a9a3ca38bda8ae46da7536386572f182a28d349cb9a885ed169234d2729252d14cd2e6b2364a4a6e630b)
(k 8 15 0x57cdb09f6acbc9c9920fec34f8b194ec37792f4c5ce3bcc51735f63c8c959495a67e324708d59ea9c52b145899ed99c8649dc64a249c9b262d949ccf432a7b5b81870b34a393eeb40c6a8c15890352532d3969392742b2f3b7b645c98f4756e4f17266385766795134d6240d3a49ccf1ce67e5c5e9b631c9f3e8bd40d431f12da99aa49cd94cd47544faef206639b28f13e4897640cd92c46da74fa2c4bb6593333cb11c2bb47996e63acb11d699a749398ebb33c6797ad925a819d64ee8a40daa3658e325414ee5c99a06385235d99e3cdb3853b896b34999b6d325e8b89158977031c247e46eb1e673b65125454733c51dced919f334dc4c32d49698e76c85eb6493b4e670b)))))
(br 135
(br 133
(k 7 11 0x524ad95f56f27451775518aa28bd526ab2f1e62ed9653d5b14f2d60d5c4ed596095a2ed962d6ba54e5a2b285aad0c978a4cbc44a935f182a8d668a2d4bb34d1e4bd5f565724b460ab343a9c94a4ad24a4b4a9281be84bb05b63049fa5d264a489528b55144bae6b34d)
(br 157
(k 6 8 0x182979459cca44494e9c9539a84eadd53a6c7c968b5a699655d432274d5bb3c759962dd8253546c5)
(br 154
(k 7 10 0x7b30c79a5ea32d234ef633e5aad272186ad578f349de45793e28b0716b1b3d9961734d4e56e5a426de4752aa892c4a2953536d29d56c7c8d8792ec3e946b53525c9129da68b534cbd98aaf9c87f1b43693abb09dbdabc969074995eb556ca4bca5223f734c69a54c5eae4c99289d126b933b293255b51)
(k 8 13 0x2e7455bc9f9635123e9cd6c5d95957b8c96a7e9b9374b4af7185dc9496d16a238cafadd4c6d99e12f3f5293915f3f2b24093b495a861cfd395258a524a5ae95318ace9af4d968db2a7490bbb0692f30a9ade5a49e934d2a63ce3e0f3c7decc55789f65ce6aa2b4bd2d46d96ec115a4acced4cc35bc6c5c95336f3a47cc51d6bd32f2224edb4d16da9aaa54eb6f335f39a2ca4aaa9e24e86093a2d3cb6aaaf319739949552a6abb8ccfb78bb89dc4d1452576f32ab4355cc2949719536798b25adc5c648db2bb59bc8a2d249fb79595bd9e2934d18296b14aca5745196698bd57854abf2a5165a36d8b55949494b471e3c629c6db17192b24bbaaeb71962257a4a92d5a92da2d66a22a6569515899e565c72529296ad42be527195138cee5665b552e6a9b16b72f))))
(br 141
(br 105
(k 6 10 0x1838ba5c97b5c8b98645d26af1ae28b41273354a63e57e6e4f62e4d54597adc47d2f26aaf4b55a9593552672cf)
(br 117
(k 5 7 0xe728c94a66b70c247d0a54abc559de1cf4d578c91d56f391c6968c38fab4a99862be5f2b)
(br 102
(k 6 10 0x8520c4aa8af328aa98a0ab66a97de49293d19f7956a56a908119f235da5645d2310a9379d244d53d4951249662254a54d48fc9752614a0c9444d171225545a4b245aaf2628cfa2854de66b39)
(k 8 14 0xe7192af26aa28a5c489d29569a687932441aa64a47e72b729a62844d354a0cb891134d4e68a2a64acb1725b8ca4a5395a836d049ec5e4a8f1ae4bdce3bc9acbd6ea312e349522dcaf4e8a9929354968a2dd4a55d6aad1927395a23f855296a24cb7629412acbca52b52f294a945b8b777b16ba2838516ec5252a59688fd04326b717928b73bcb9ab62a4a50fe7c97a835716e6b9fc6798a6bcfc8b8c549a5e8a850a0adc772069a2dd17968932dc91979526533d4b4a4d356a2d54948c449c658d7464b0b4d4a8972dc94862a4cf422cb45ba474d62847eeeb745e4a39c8f136d72fa49a5c8f89b55d7653cfe47d2eb7a2b0467975215454989eb3d4a2733d28a52d6e2e1774f1de6297d67d6c5899f519192d28b51979392a467893578cf54ab45db2ca8a8e6b03))))
(br 137
(k 7 15 0x255752aeb53144e89d54d2a5a83162cf494976506ae2dce79c8a7b9e875528651cb4208b744b225c91fba844ca45da5285aa89d4a8b95a8236529f16ebb4e58b4d2b225ce7a98d72dd7249cb755c94a6a7633d5719f43569464dd9703246678ad3249a88f64df53a558b727ecfa983fade6ecd19657d6e2529f2de7213ee7a1a4aeb2764d48fd3539948b749572d3)
(br 133
(k 8 14 0xe71b6928f35396639e7e27e4e8b1ce49d4ea315347e4a23ca1a7caba4ea7a287527d8abb10aba8959e8e71af272aebba2842b9e9a32485146e7266cb929fc3ce7e2548527ab5176c51af2516a92e3ca2a9a4adf502081a2bcc61a7c8fa8abbac8bd32db63cc9f2ecd749a5c429a2348a733c9d176acd15123046790ead548bb33c6095a51a9d92cd15353a7e27e4e5549f8b9531975d55456a925e99745838229b652ab3459784bc7c40b5e9a11edb20e65d645ca964ad3)
(br 131
(br 105
(k 7 11 0xa7a4c49af45eabc97b2c07eaa4d57213ab725ea7a29034d45392e81a9c7c499061b4af56a72e324a5163e51653511862b4f3a985eca69a4a4a4d4d778b8a6d566a5a54912aa9a0cf4205e654cbd32d6e3cd27330bfc7d5a47caf9ca56cf)
(k 8 17 0xe333d3d1062b7359ca9a479395690ab52a2559c64cce3aa8c332e6a30ccb9eabcac8c5aa8e3a695556e6a9ea8c40d5997979918bd15e95a0941a88e3207538f89d48c5b95f53998975bc5ea932713e5ecce5238d4115f29629174bcaaca44f92f4a8e75accc4f91ac5ae923112949234a4eb5522ea08af91a5491a2e2f652b5062c59e84fcbc8f9c74192865893565173f1c72713f948b73168297a5e8ac125e9a84aa769a928b72be7a3054d49499a4ac94f85baa46296e8b27aa30ab9aabe72314c115e2556ec91c6538bd5b8952758675186928c3bd8bd3ba7c8b98683aa8c327b1723e9ccd471a3f2f568c32bcafadc54d5f414be56eb27e578ab2c49da68acc9457aa62df2aacd5495a7f4d257459793933c67a8b5b27264cf62e4cc9ccf49ca66acd54a4ab34d516464943a93f548692a6d24fd92ad4e66acd))
(br 139
(k 8 15 0x2ec9c95e4f686ad23ecb16347a5ea793f25ebb25ede17759296bd937b192fa7d54555762dd3757cb4ab84ed8d77458f9575144490a2e64a6349da2aec47a7e13d674bb8c92b16b629f2f12e53e965a577434e497d74accb45c89fd0e9345948a4d15752aa5d993573532515264a52b4d0ca2aa7399eb0423d2e55c4b55acfb784ab04aaa86ad3532528ab893fa9ce67a5149fc94ac95ef31e6718afb7945a9d5caa9c6a2ce63e2aac1186b715e9fd0c38eab2f2b2225932527e4e95ef3adb34649c632d764a4e34f8aac7d5a1174511ee32aa5bca45791f5696f3d9c94b12ee30c35d8bd7198b5b1929ccf64aeb2969c9595268a1e6b75c8f3516a613ead25e9caddc624aa95a549293399e8b6973aacbc2e9455694960d0c5695e65ce652d3)
(k 7 11 0x5d53915ebb27c4a8e355eaa4dd539d93755e4638c5dd352d0af718e35caa75597b04b4933648aac7caacb49a9c6a99793d47c69cbe7248d354beae4d4ef4be86ad0c1ab8e34de8639d3d9c8c555457a6ae30af71cce5ea30af27e6e2bd37558a0b3e8acb)))))))))),
    (br 116
(br 146
(br 143
(br 139
(k 6 8 0x5f8d5b8a4455d8630efe2d305356e29f0ee5f8d322e9ed70a561858d645cd057a285412c5ab391ae36e9e3acee2acafb1d12c9)
(k 8 14 0x284a54e446962c11aeb52e25da72a90c8d7d419c8a59086ba46a2d5064d453a5481b55e6c98291619312a46ca6f5f09d6d9a753089608a56cb0d3e274a918e9155c146592e17a58a5c9e83faf97a2bf4f1dd0ebb30dae196b11b2bd15c265aedb2c664b0c6d97a6cd4a61a1cab5f8b11d6619dca9a8a35e6ebf19636cb16bd3c529d652d4561a253e51535176b1afcb1aca2eeb33d1b67714a27d868953c2c55a162e5aa8290b2ad22274265b65eabc6ab1ca7648abb0c57a9a235563acc94cb6ca7c141dee65fb553f2f0eb2ee619dc559d757272519773719261a1d7e354c3638db19cab9d6771d6871d65cb1c36cee2c6c3448c34c57f374f8bd324ad97e2af35b9a7ac35384386741946bf1463d87328d7e771aaa2cf46a972416a254e622a371a0d3daf23))
(br 153
(k 8 14 0x54c63acc4e94ea314a58aec9391e44e7ec322a8788aabd9218cbd5db6c9594f63aac9394e544c0aed3a4e491122bb73857c9c5d94ae74fd8639cbb55c144b8bb2b2b3738668c975987372b3272ee938a3a7b9d7e39ca2c3d275395f354649ab7129e276bf650d9a893a60d35af0b1965d939638bf29e1e42c8caa2a6d3ca7d7dae2fd771668cd3dce5446d986bf39e7f2317e538d518ea9d3dce2bc5d9cf4f6b86db5e7f352a62cd53afa9e46485d3dae4d67e1ceaf93cec6a8c363905356aa39c89b6e1e196bf17aa71b655abc6193ac75d855afce70b96dabc9d982a715e4eb1d932f)
(br 158
(br 156
(k 5 6 0x5c4619cf59162284b1528c52c6b3172e2a293757eb323)
(br 93
(k 7 13 0x9bb5c82cfc6da470f17e879375ea7635e465590f2fc5eabc87a95b661e9c9392711e6a9b6d731e9e578d749e7e2f4d748c82b6e1e8728a415234792748cfe48e7e354a514adb2ad7e35d5e354db48e1e2acc363d7c5ea9a2be8257d2743eb214a66afcaf9d843a044eb54bd1aeb11b23893f4d98aa5a78b12f4b8ceca7c8e8ae712b2cca2a6dce2c45aa94ab5f92d2758e41515578c3276a52f54f2f)
(k 8 13 0x9389bc157e638cd2bc545454fc9dcbd1761afcc7b8a446a9ce5a55109d6d98e2752d73d657236c62af5d61956ad7ca8963590b552d364e668d52c68b0f16a549452a46aa8ab53f8afb562a26ca528288b0c3f93654af5b22645ab5436e42a54e89ab6c34921a2af426d7aa5276c3538c348c357026a52234d722a54b4f2a2a0c9c5a8d55f91557cec85d1562d71561acaf738afa762bf2ee7d592f2b257b9cfe44482a76e728b23ad8d726e97937a2afe172b)))
(br 138
(k 8 13 0x54d3726e8d09f5c8bb4eb6c3166e63aa6c315e73aac18d7e559190bf51c2ca1b6e762bf491ae87d449da864635cb8cdcc72ac73a762231c62cec871d66395eab978af1dc75d3c62a362bd3a9b272898bb245c9ae488915493f2870b2bf2318e57cbc26daf173f89f15e912a58a2cc8ca2ed726ca4ab2af44d3a3ad1344b54325222a4cd4088127759c0873d654243ce715e73cbea236cc926ec30b240aae2299149af97256662619370af8c98ae71576bb6e765c4c94ecb930e46276d75246b94681888a1b5c61cecb2a23312a7598b8db262e74348118698aa3712a65eb1)
(br 168
(k 8 14 0x2848b282db1cec30ab73c447389d438e74bd23afa9a55b241852249d2310eaecbd3ad514a648a524ec94e84560c1496879909824152f42af47599a244d517b45978a536c4ea64bd17a82a9e4e3345f8bbafc9d571a64e8d55dd3dae26f274c44893abb0995c956cd11ac1739212e45f992599729d2e2c187c2c738a7b9e6a4de0a30cd3919272bec623c989aebb1ceaf27e93b4e9228ad39791129a91968e720b631a66b992b891488d24aecbd3a24e7d0bf9ae555926aa6cc582b109f4898253cb924ed517f53888eb43ce79189b9aabf1726099ae79a861afce71aa52abc9ba8aa797b1410f3573a1648d354c91b26b232ba9ac2d625652f2825fa6b0b1ce54daf235e95317475c8c48cd46baa6a526e73d660a21d992ac6ba4ea1c3473a1e53daf37176b1d4e22d9)
(br 173
(k 8 13 0xd71279d9399ab9c274a1abea6cb5ce61a7711058a46725493b4e583051ce9bc8ca0962414a1232c10ff814c49fa869ad05ce2ecbf2be5fa7c93b0c5fcee22444e791847afc54efe9f13f632870f8bb646089d54d3e182e79a8c3332969715ab9e2217f1120ac0b9e763ac61c644188f61afc66a425665a9b242aca262e1164fafca2a9ee725b1743e46c51ce39d3749d174f927af8b117a34d629f16252ad67f0fe53c9cafc5c6bb9e9e2e2e70b1a78bd4db5d1e2564db5c73a8ab3262a2b2c6ab4e1e4d45a6ba566973724eb18b1a7c6c7395d228d33ca9353354ac937a0d157f0b)
(br 133
(br 135
(k 6 9 0x29b31262d9484a1b5498ab2b92d35313a61ed22c5b2668c960cdc5d8d739d1614ad5242c9176b14e8b12fc58ad4cdb186bac5a745)
(k 8 13 0x27693a6e9f24ea2a3ca4a8a30e765164e4666f5f1762d56217ab30cb5aa5c50962bb2be9b3f81f57ad927469ac53e2f4d516a5d982b147d3cb2976414d54e88b6c91b2e2a0d15625fc8dd9ca2caca0a8b4f93953564a99659893bacd74aa9934b282ac959b8d166e30cb92b337242d513a565a74597afc2c4c1a79194445d94abf9b8c3978acd3cbfafc64a249b93a9cab8a2c6c9da8ca9a96a2cdca9c9d7e50ca5a8b372af274f8bf2951e49cb8afa5954a485933b19a93d644ea86bad16be5d46c98a54f0e791275a9b22fd9a8b16661d275f8bf146b34f91e9d26e66972c1a7b9c26e9e4d56b137435f937af89d26d1e236bf24e7f23d0630d5710252b5d63555222aca7ae4a7d4c9da97374f8b13ac8db359317))
(k 8 12 0x43c48c5c66b9c5ea1ec72263060a336224e5718b92f18ee743f566b2224e49f8ba5e2d5ce87e0c5c5312c6724d56a39d9a7f0db5f94f2fdce6394f87aec1ce87cdd67263733b9431d69dcdc61c6d7e45d2f4da3239cbb43cc9a7a9c466825066a565912b258e85811af41828e74dcaca82c39193f27482a94ab0ae4fd354c98ac31aeb1ac6222ac872624da9462a82990b973c14539762bad788865a060ab11317393754dae6397f4e62ec3232a085d5660a27d3143c60ce62e4e57591af6cad9))))))))
(br 144
(br 100
(k 8 14 0x42cc2aaa8510a20485b545d91985a14c38d1726a91b2fc2294ab90c2d5232ab5d95546c5fd1616514499ab3542e3e2553724e83a3f351574553d44578a35463e51d4e858caa9c86c2eaaa28bb42d4a334bb47c409570b4a8bb5545dd150a8912a52941384a71aa2be825389f39d17512235b5d8c2a5451a94d54344ed7e53d1453a2f55858e14bca6c5e3e22eaf1c32f117aaa149515e3eb54a599a7473a0e8f8cd5f9114ed5e08d579fc579568910a55a4c57956234c29d8b8bf12e5d9e4c123e9d26a508d79dabe662744092a4530aa19742e92b7d0da35c79568d74acd48b9174ed5e8d53c544e9162748ba7a66385b6658a56189d2fdd627c8b13aa7518e745c97a8f554b455d3424c8d3ccd55ec5)
(br 94
(br 98
(k 6 8 0x1fc52a22a7222af17657cacae93b459118b89353c3c43d162a4a58b8e74ee66384e717f354454e830716190a2bd529f)
(k 8 16 0x51485aa49d8490ad57a1ea7a394f9990f152bf858491768b43e3e15e53d1c759455d9530b1773322f1fc69846b8a9284eb14a834acad43cfe15a23daf334988b2168b9fc45a1e938f873a2c459413fd3ca296a83a3c26d6b0f26b1f26aaf5d8c71fc5aa3c42abd1f2fe5f88d57a3e8314a8b8552966aad15e8faec85a230f53cf46b8d62bd2617e579fc61a4e3e1e48f26a6ac7d0f14a9aabc26d16e75d85da94caa5488ad697d54b8d143c9833553d447096aad88539ea22d67a2bcc79993b48c97a76528af4ab8452cd54e4d5450a59ab6c63a6f178f875d1445a945d9d6a0a1460a548da8a5061a55ad6168910650c8d9f68ea892f9995d2bf4f287414cc4f91ee7282bf116eb11e5fb0e160d29f28ee72570b9195d1ae52d343f8b94fcd62e29c9b27c86956eb13ec32ea9eb1e22d9))
(br 106
(br 78
(k 7 13 0x24dc2bb1c31f0aa349c2528bf27ae130c5c29a761ae69ca8832b49514d177094b331564186b9ec6ba1cd21a41aa9a9e8c7aab8448dc3450822ca94f20d28724d4235c6d93e31a76a538ad45a98a2957643cd72fe168b2169794f9d97e27d0b4cd1f5a95642d85277795292f4ec95a76b52fcab103612bb515262a2777d277715068a25f1f4cc294f21ed3334941294e247d3340aec38b169a7d)
(k 8 14 0xa3254388f22147223cab309638a88728cab9ead43dccc5589b10f1b5a94a2ad2a7d12e12ad74789b97851cd50b8f9514f95ec31722bd4a27eb6254a5a88bf1530f85a2c518795a9864d487c8eb6998b9296a22d473a2cafb0e7a27ca309f3cad4b1aa434a8aad22ea18a9332d4439174f1871727b0f286e716abf8588bdd461d8d1b34ca0a2f6743c8ba8452d463e7f29e878ab4ecc3bc8e1c690743eb61c285a88b5214c39e92b1170f186bf85870a26b51aec38a843b26a89433542c55cbe3e35cc727a9d9427925e9aa76af27670cb45c97f5199a4ca28abae857a0c9f8b93b4ac8ba7683998af27d864d4529c33d26a8bd6c73c2d16c5))
(br 82
(k 8 11 0x2ec5d95ed308724d761ed5350572d713e1e54ecb08d8f6bb6b88f69945659570b1362751b0f683a2c66a9d762ed3522270a6ad75c94d0f285a2c40a9d8a153414d57ee722e2ec9d53885d74fa1e56a2fc5f9767d1768b17699a7ab5a0857a748b27ab5156a2b14a2b2e9a284a7072508a344838aee7ab511299aa66adb0d76c8e74ed7635e16435554f62223c732ad0d25e73d169a2ec40b348bb646bad66ac3)
(br 70
(k 7 14 0x17d1a46398685182b8ce4739875121e4fae229d0a4a89d20e2b5d09daec3454d0662cf4979ce859174f50bca89ec5efa21f174bee35527a30d723853a5095a31c63dd45fc550a2852a2573d6284e98ae136c70b0eab112167389daa89f0fac7157535858b4d21642eea30c85aa8d94ad0429cb9568874193e2b55626e89a0e9f2168aa62ad61899a0c3ea7dcf35)
(br 136
(k 7 12 0x2ecb92b429dae5692a2d53a87147639ae51da69316a858b98a98a9f176256cd18f4f26ad744d264dc538fab9216952849d4390b22d15177474fb9c42a2a4550b5a88110a935689dcf5335090b287154e8a762b6c6b87f568bb9787918f8f20e8bcbd3e2ec3fab55e4ecad5fb0c738eb44e0e5f88b2d49798e5faee564ad4741d0629f151cf4742d3e41d5aab)
(br 64
(k 7 14 0xbb28f5522b892868bdc427e2e57e4627ca797826d4e99cbc41c5c9ec8c8b9527a29e2a4bd0baa8c316eb4aa8a722d8a4a9554555241d5a5d14e3e85da742a3290b51c8bc550a2b5154adf42a92a31d8b4d091a16db28e85b9e8a42c4ea8ae74a8872549f176c336eab4113e9791f858d720cad22a5da7dc230d0b5595f4bcbf1425fb5c83116a3a7dcf35)
(k 8 15 0x35c8ba3c879529722aaf2469aa5ea715a25c9b254d22ecf6c3098b5d1e2ee3e5050d5792b8795545cc5d68952aa732829eb1cc4a83451771b15560c34ba4f57f2fe7f1ae8bd7c9ea76af27691c3efa2d48f98ac74345ad169a1fcc718e53c7e6a9321662a3e28b410fa42d4f2f1473b6d90b28c42a2aa898a31497a9c75c5c2b9510b5a9174ed4f7d5368e5048b9318adf445e2a2d16b4d498b518f535144492b370f256ae66a9f2469a937ad88551487ad49ba5e9aa9e8e0e72bd6a9d13aa79e895a9f2327aa1c5c3353e57cd4a3a572f8a9452d45492653cd49ac5c63cbe3e39c2ee8a9d2868fd4d1b0cabe9431f48ab985a1c9d92b256a7d1dce4e451a6ae79b84eb9caf9789527cb5cbd0b1524acd63e214ad20c45a7ca0cae0eab))))))))
(br 136
(br 150
(br 98
(k 7 12 0x3844ea4cb11224ca048b932952c227499d69147085120eab0855de648bf05022c659c293f4bc9957c61c5d2b651173690230d2ad51324dc9d31d2a2ad034d0c22559a2fd1723661abcc74884aa7c832c2915acd44089f31d0abd)
(br 83
(k 7 13 0x1472f43857b3d1224ed444e8c730ae1a186d6989d1b5371513a435434649b18ed3b28ad2748a284ba385515ea1427dc2739565893d5ead47386351e4e2b4ba96255186638c856a64bd2ad369519a2ad76244cd638bf5196a2f3470dbbcccc9bc54b126f512a8a9cccb2d1e322d49bd45c230da735)
(k 8 13 0x1ece71ce5598430d045092a27ca12f66a8a9f48390731d1e9f87126cc74f93520e9523d5ec32f2c68e1b28bd27eb6998db30c4d91e9f2ae2a354ab2f67ab51aa9a86113491c3eb635d0f9ea2c45986434c3286b5a395f1af0fad88b142b59e8d7136c729a30cadbc8a9b9cc3a88719eabc6a96a8f2865a94f9a8d74dafe663546acf4a7a1f2b1c3311326dd0e2a930c2458495466a2ed2a11e36aec4aabca38a86513e57a546a8872be6a551d64aa6c6ab4d226054d564aecc4c0814ace344552a9aa1a915aac439cb5a38d516ae7ad8e11c2b51c2998a95139c65d1c98c556243cc739c709ce384dbad1ab991ce819e8cb2fc8f1c28b96a4cb1ca18c770b9e669d)))
(br 138
(br 170
(k 7 11 0x4dc878af97a46e11c24ddb73b15e5c937628912b5b64c5ce27497abceb64c5c739376d853cbd2b70a644dee2ae92a4c5ce4ed314ddb6b522e63a0e17eb0cdc56cf52bb8862dc5024bd1bae885cdd2b26f074a93b2eb3754e92c3)
(br 168
(k 6 9 0x176d7256eb1ae83d744de9e35e36334cb9793b3ae6aa72c2739ae4de9235e7a39ceb9593b27655cae0ec318632e1e34c9bb0e0e334eb5f895b35ce99)
(br 154
(k 8 15 0x14f39c9fafcb1a7e9f2d25fabc708795c848ae7162e76a8d96353e6e58ea630ce7146b6b84eb20b4fc996b51c73d5d531974fd497c978b59f8d74f93f58d5e12317192951b299042d48e735d22b52f848962c31c26ba9c35cb148ad43b7d11a589464a9171c269ad53e4929e41d3e1d7072c6d75784d18c9b9e4bb4fd7f3b1029fa36a998e4fd0b559077091b2bcc754dce2b51722e9526592cd29e41e5e35ce73f8cb31cd34f82ab84b1192a72ed5ea1)
(k 8 14 0x29e45cd742c6ba36daa198b332365fcec6b98639e9e30cafaca772b0b9a78c39d95f50cd36b8e73259b3706dc3c75ab483aec9db5e6629ec729e9fb5c6bb9c9da9ebf9197128e6bd3d6322f3b1226bb5ae19b8c31868127eb1e64bdac771172619d6245c35d978709ce58ad470a6457a7ec395cf46495a62881588b91b6b4abcb1228db2c4ab309371b65891473a6e5894c58956619992f1ae8f4fc69a7c9babc2f98a45d9a56e76bf6189d2b42e936a198a69c5ca198a69c14408452053a3352ae110f9e943568c35fcec8b9ce5faad4e39caf10630d222bd2acd186b919655a745face878c39dac4fa50c51936c31a66c4e29e5c29f1ce9315eab2a69bac56b31))))
(br 90
(k 8 14 0xb1cf54d1376167a262c5a6e046591b6b9494c57e4ad35738c34c53b26295c2eb64d42ad773f093639966aa766627d2f1cf2b4ec8ccd4a4ccd0b26aa7282a9ac68e1af0b1ce6a91b708c39d9565eaec638bf6d956385ce9d13b6d8e7558e15ea9c6aa3635d22b19ed7493899294fe4d53d588bd2c54e216d75546b9a665d1d062c531181a69659ab153e42cbd28e2fe7ab11cec595dd49ea629a87d26b3f4ac83aec9ba1a9f6184a93ee7558ab4344ea1b4d14b3d17f355889f133a6a6a9eb5d7ad9)
(br 108
(k 8 12 0x2e49d1162e54e8d0fa459358ba7c5693a8714693a645c88b5d8bb27ab982a945c9322953113752dfd1e4f483d1cbb4ae5e5c4d724e59cad7e26e83a94b326a41e8e5d9aea79f82ba94b929ac520e5fa56994fb0c9bab22662622e9e4d48b988c36388b1759acdc61cfd7e4c53d4cc65d1e2eab262868b93b9174089d574aed0461d3499cf60a1148b29a81528d730d2a5a5bd04a5fe945cd744fa2e5fdd66ab11319593545d074f89f434ab7587d32b05575414c42ad345450a4dd4b3d24e30e4615e63550fe27d17356b9355346bcf58ebd)
(br 102
(k 7 12 0xc32a75b2a25958eb0951a9ccca4a83470a9d96630b0d2a949b98765a8864a56922ee830d28e859474cd0b107a3d7485dd6f24cd0b28e85d7575b28494ac2fd87696290b30c73a4c93a9c5fb16a3350e74993330ca5267355d89d8584594f55976e717648b0d8b4d0c745dc22b2c2aea85176a509941b1453aa3357389f97e910bf62cac62aed873d)
(k 8 12 0x39cc521eb116256a9c6b831b5ccb3e8e732d1639cab53843a3c9f1ae83cfc9ecbd86bb177619569e873ccd264346125f3d538a71c24fb0ccb6284d4ba3d14f9a95432a7a6d58abc3e88f618bf858d5498ab18c2ad4c95916d558847c9d4eeb0b1294c561836ac5322fcd745886a946294a8553b4c988eb4bc53c9e16282bba3853cbc70cac70cc67a2fccb24e708ad8b8a62e53253b1e6618495a2ca70d58390d2ad7eeb17249d335d9055f92762b6c998bb29e1e49d7ecb13b5f94e2e52787b4ea29d))))))
(br 134
(br 133
(k 8 13 0xcb22c992d447a5ec328e2cc93a567faf858aec9b2cc4d8b15993e9e32cd316abb30c61a4e3e2a4b50b5ab935b594c5a9167b132cb4f93b16aa0a9f37283332c2a4c9d1ed726e4f9194569e36c9953c619dca89862d66a898f8c938acad849bd6452983352c2a79374993a9c4d8b527abe29e7e4d53f57cfe0ce4596b2b48c45c9d3e47b9c4ed59456a2aa92b584c91225eac36519371122b5965a892b2956359a2971304489635919a97d8495a3e3669f519a89f5c45c56264d7c97a3705162b8935a8a6475aac8da4f3ba48c325767123a7b5d3724695b9e82bf)
(br 145
(k 8 16 0x175193896556518670945489156094fb8cd4685b34d15f6b91f35f164cd9659863c14d524e70b24a2b6c5db9e9e2ed338391536493a0f334d87f266b124ed926a5a91661aeee660461dc4c120a8a93599ac57f491764991e4153e4157e39c5fdad1635ce7146db14a5fc154e274bd196d9335324549f13e3fc7c6cd7c2edaf3f13eb5afd86186d71ae6da9c6dafe675125a8a8adaed1f365164b4b12e71519ad94c91f4fc70cbc9ba7e97e1cb3ab76b28e8a9b34f5388fa44a8cb45db348f97f1517e25ebf4891f4f976d96191f51d6b5929ead8992ac4faf5b2264d58a8c9264a7a9cb51aec3a38e129ca3b2497b0e676119a2c49da890725ab1a3870d14cd1ae4ed463e11ec728a61afe6741)
(br 151
(k 8 13 0x5549d25a4913a5889d50e642ed864c96a911c2a90c3588c36ace41fc66952a770861b8499508a1b8da44c8af619b62d5ab61186535a11877173b64505766854e1f4b529db6384b516b1536426dc2a76384cc3ca7659715048ab6cd515e53962e161d1ca089929c516b25ce5ac3708c129a51493933525397c4694f670c24ea85b62b32d13f396ac7c7092d558a7324ab65896b858621e8aabc4dcb46196ac11c2a0a75b733)
(br 160
(k 6 10 0x25ae7256e14148c97e2765696d448da7253caf958ab96d1c9686ba74c1a88e74ac57cb68eb11aa5589d4fe0a13ea8b044fa74a6aa44f9954ecb44fb35c31f20a24c8fabdc24edb733)
(br 157
(k 7 11 0x83926c326a4b68ea72ba49d4e45986bb14e4f986b121e6392d57ccc63a6654461b85764ccd358b546192bad85398727a88eba3a67051324e9625757632457cd54e455656c915272a4e848ca5771a393512d5d92b4d62b59142b88af4556339526b62d6bb1625db0c8ca36a7a8b9c4e5624e5275388b30c255225153ab1176a7a8851b0c9aad464a9ca8a662a232d749e66db)
(k 8 15 0x13749c93a6e39d535dd6c8dab21224ed64d92c64f512a230d51a29374fe9a30e931f29a47d8647d5653ca8c9ea73312d52562286a71771925a5dd6549709392ab2bb889ba56c326ea7a88d0aed4f23e991b73328a8f93993a9e0b471165a8bb4558641cbf5590717b1f35d2622c99106a72a699a4c7596b63aac4a83fda551368c21b65a2544f94e89608330aa6ad448b2852231c83a9d9ac3708c147c9b8bf8fa44a894e9f1aea3a4ca3aae0a53cb8e4da91626096a8b2842d63e4e562244b553d1c2c51b132a7c7d2247d822c65b51162318635a8b15385f545331518e5f9136b8972fe4f336d85d9b28b1465d8b12ae2a2c5b2c32e23562ab522ab88e196a9dcf35))))))
(br 138
(br 76
(br 168
(k 6 10 0x2e5071871f1730f1c22e4fe4d4cb39c61a3fb14890539e1eaf0f2838bf4e8c311ebf47d2236ce12e33557bac3ad7e838d58f8c973a8c57a3e38646858c9565cecd)
(k 8 14 0x58c9db4cbcc6c44d1fb89072269dea463e15c213ec332d433526aa299a30c830ba912c72b70cf485a0a4cc57cbc49cadc35509329d357085d4d5421b5632d23e42d1fc2873dc7522c4cd23f7118ea19a857ac69125f4715f0f21e738e157cae7a256e11c248cf65a0b28510a5d0b281604a2a577117253a86ab592166d99226e0a30d3b6a8eb18666d6461b5502334c31873526a6a99a81b88af3ac57d9d0f17e2bd873b588c92e4c09b35928b711873550d2429f0aae8799a82d18a59b85021b50535a9ab85224ed234f44887597e3f35b890743d63191354dd8e4f54f27b598b89ab1d071d6acc5cbe45c44d22555c25fd493545c9ecbc95a5e9e97efa354af15f0525e95b86ce28ad50b931eaa34e8a48e5ae18792f4d483b0d0b668b53ac4fb2c4fb0c63aac42b554361))
(br 100
(k 8 12 0x26e9f2572f15f3fa7ed725e9ba7ee71ce4d53e9fa5f071c2508c582850a7e5e1fcc791c7c5453b4c5462ad9abf2629f93720b1f1c3074fe6a41e8e354ab978c79dabc8fa5e39c9248d2f87935668af508e79d82be6ae12849aac4c22bc5f924a115ecd25f3b61ccc9ba4631c95978cd18e959a93112fcdcdc919379a98c175224490251b891b186a313a49abc9aa62c7829233346695a57cd465cbd0e25ec75590725e9ba8a2be36e713ad715e97b6c4163227e6aa194346b1e76a727670a5a2beaa162b8abc70ae2c7306721363ba443fa8457aa6eb14ec7334cab0692554a9d0c9ac7c6689b63aa749ac91f15f7318a32e869aafc739d6658c555d3ca18cd9aab46092f50d8ea99438da6e6317)
(br 88
(br 97
(k 7 11 0x39c69a367f26f5715647cfca3a6eaf1463f9394c752491224fc8f6ba0e57df46b9397387fa388fcd493828af25457c145db9e5e35e4685d446ba32839079f8bb97840b657e26e912ed5f3b16a5186d4ad5ea1)
(k 8 15 0x9db5c65afc48daee11766999627c8175b544793e35d7f0b15e5fb9c1fd1f6b90b4be1e4ecd51af0b4157e136bb73d74488cb3acaf9b8d726e366a8d75c8c1a989bc3c9bb5c32e6e9f1366ca0c8a3849dcd46ba774926e70a0a35e6b312d22feca2fe6b39308abafcb8a0aacd9c98c3c578915fceca13ec5c5f8d7249079d94232cd71aa9b9162e4d46dafccb3093f1ceaf1ce578d72bc67671970f2a6a2ceca13eccc598b96b84fa8acb35c3eb4dc23051b738d335ccb2fe16314bf11ecb6da9c918d59d84fb4c8da6edb26a1f89edc68ed516554a6ae79c8e723e6dd4c75a262fe76d522745ac92351d352869aabceb1ab3ba491717f3b25ee122e70ab29ac2c4989b5db9e62b5))
(br 106
(k 8 13 0x4d4eb23e5f973511d74913b4f95e157515253a24d422bc4fbad734f12d13e4992f3fce48fd65c24bc93b09350e19ace491a17491ce5792d4ed652213a8727c9da4d42b517264ec2214ada8830ab5022bd7d1725693557d4462ced2227c8120e9350b0c8c8a99c9754b6d24e4e113a56a07021c4812be9b8bf35c6793293672730f2933bb894742c97d9c70a470fb090b2ac40a2455a745c9869350cccb88a15a66a3aca1a489126c59a86722449aa7b615258a4d45aa6b6126b39448d74b448d253b17)
(br 154
(k 8 14 0x25491122c122e57a84438d7498c34fb6c1a586244a1439454993ee7142304ad266a12e8a12b4d2ab0fe4492a1fcc62ecdb3d8a92ec4a9fc5ca9d0e1868928e95ccc4aad44a922a7558d753c558d750c7c6ba0e7f16a53966af498ab19a549f42458a0ccfe47d26b502a3e9b649a9c5a66e3ad73174fb842ec9f19a913ac4fb4c3f93ed77085d98a5f9f449c5c4f9aea7738c11762b4bf28c9f198ad24e4c8b97f3b13e62df448982cd12e9f92b97a3e2ed3ea161a046594e858913048fa84568c54898227caf50c5c4f8cd5f93f6bc8c4f9ae2057f0b61856b0cc5a9eab156519673715e61b1c61d4dce17257c5c56b0c5c98ea74cdb68d)
(br 70
(k 7 13 0x2e47d262a717ea9ccc3ea36e713e4890b998fa26d4eab262489596092323e9350b0c4987f598814c46b314419fc8a31cb33089513757946c5334b915ea16196910231cb35493a66cc4339232f29e9bc8c638c7a799b1f5396131c4dd5f6915f3d18e32e1e4ed0630d3b6bcc4508452cd5e60ce6662a55117260cc4fae1)
(br 112
(k 8 12 0xce8920e931ce5c55ec5126cd18eb926e57a3e8585d4492347d26a113d8f9374fe8e39d378593918e87cc487a6f2d9d8c310e2ed1c63a04b495edb9794f4649ca331f11fcd9d654cde46a725e2aea2174e79692d4beb220ac739e6227ca314399255864bc4ed8e73cc421d532d5383ae5f512caaccb497a7731ae9f44de6263c87a72db262b8a73471b6618a75586d43d665e1af318591b1264fcc4a2ae31915387a5e73d66762b21fd523692a8730c8faac8fa4e46b523e57897b1c611ce7d1ce979b6a74095f1231f1af3f2bd8639d0f18f3b48d264bc95b9c97c7d0725e9dabd573317758e6ea1a5a091b8db5819e85ccdd2d2e33db49432ff2d0c348cf6b21ae8130c9ea9e9304b4e89da38b34094349a7e6209bb8b0c6d8fe8727c2dac646d0e59a4e7317)
(k 7 9 0x5c90e49c5c638bf4091749ccc988c52fd3b40a9c54cc74990e2bd3ee7069488915c89148c48974579226956971574956089f50b0c5c8e226d42304c5152a12e8851c46298491284d21d7171225c9f44da9d02ab))))))))
(br 140
(br 154
(k 8 16 0x384a70c532d0238636558c9638bf41da634ca3c6c62b1c5daae72910accf74a2c4da4c7aa177a5b28c34cd7a3151b20e51e9e8f97f9323e9e91362a2c58df6ba654589923123f9d26262d96ea1f4c718f6d9cb04559aa45dbd1e933368b1584c1ba89135c4cd846baa741a2852ac672a90a56b8935688b4fa5622c4918e5ec5c5fc2c27d8ee1ae84c8d770de4a08a770d946bac470b168a14a6a9dca29ab7f28d5b186c51566accc35cc770a2e6ad1e72b51b62c49f29dc2385171d661c7d8a45cd51cebbad99329f3b6a666326d093bb4b52e1a3cb4619ae13ec31aebd8b8eb13ed72fe166849ba27710c352cc461d05ced918e4fa362455614ee118aab4c873aac98c6d4a2948fde592cd)
(br 150
(k 7 11 0x1335ac811626ad64898bda88d59ea66db0819e8bd206b699b8498937588c335d8570999514629635d4cc70a6447b0c558bd70ab2a773d1caca1e2f5264dcc929ac72b3533563e31c30d3ec5ad8e13567a1ae87d9559998d732c3854e4e98ac711f533568f17)
(br 158
(k 8 14 0x2a4911aee72726098ac30d248aaca29ce3ad56a0a04ae933a28a3d749162841976792456ae12e2a09c23844893b711c248d74b8aa3992c8e13648a39d41549810a7aea7461b64a2aa502a51c2244a91229d82861b654a364a9a28a2a36916295d1b50f4ed6ab1151529454295d4e8a554959669755156a991aeb29312b35142898a16721af0545c61c8db210b31295522ecd92a68a45cd94e5455aaf46068a0e29da8a7235d454e56ad5)
(br 166
(k 7 12 0x414549824ed6b4719aae9455a95d20ec3506a220ee741430e0f23adaec9c87928b07132a899ad71aa66a7e463055d2a60a16b5d1ab395a4cd8bc7cae932618b2b9c9cb1e0a41cc3919395446395f5b9d8b2ce45ad1d5b8bb145e91f2f62e156a57384114b5f3160ad926ea288f4de1e4dd318b8bd354a293a6aa9498a8b6b26e45986bb1d64ca469d8b598a3dae4dce10fa55cc43ec8dcf0b)
(br 162
(k 8 13 0x1331ce95df4cad7cbed4c5d702b08e71b2bd98951274e7998e130e57651438f92b73d644cdb62edce4ced62c3374e49fccebe47d314e4bfccea62669dacc148f9336b8bb13a99b1e0a2753f266e12c731545cf4713a548e15af2a2d48f9b39323e6ca2ccdc499957c5296295132a932abdb28c324f7924f6bbe89fe14a910abdacc8c8f98635d92655b641d272a3535e849b64a3a748faa60a161caaa6d72565766ebf85899a0f5d273852f5c21c29d1761f57ed913ac717a42d7e2a6a510ed75daa464b35cf4109dc0933a0873cfc63a7d0f24e638c773a1fc14a8c95f499d64ad9b341c28c52456120ab121741548852a249e82d931c6baa485ad57b3b)
(k 8 14 0x165165ba8b2da6b2a0b04baa76d90c5ba8bca9c6ba8385a38c75d6b651c9f2fcd71826c8c162c5c98922e7b2ce43c8428836d17b5960899af5412c5b22fc589b4296e259255222e2bf192d739d3b511337094f54eca171a9d967227e9bc7c4ecceb213b6b18b531c2a18d7a9d94af8ebb2d4498931be8bf52d2b5d5571c3439b9313ad33a9d66162af654cd5b13749d1fa98d72febe4decb51064cdd823ad2b49d3b5982863c1462ae2e716230dcf5118250ea64ad4341e6f59a391f274d92c43ad7e4ddaf0b13785ab699b84366ea384a5c289f2735f2fecae70a9a95b22ecbf1c2c74e93360c16835d))))))
(br 162
(k 8 15 0x4f499912bb34c458708bfb5a2c285aec31c333081938818f8818da9c6bd05764cd1f17699d953d638d717f1f17ebb10298a9da6850d72e6564acc789937186e724ea7156c7256bf8d93f53c93a9c4fb1c95afe46246d714b2b07161a7e3ed907dae8a55391f1fca739d8623e6649d1f2ec73ae423d6230d32bf6c8b92fc5c8b15fdac6b97e35e3ec314a598a75cd3da657c50b644c94f3d63a445c91b47e92b0898ac4b9a794925673dac5f9b34f458915449ed8435da7494c91b2bb2717663c7e8243ce71c2c79990f4cc9ea63271771f127b0c6d4e9d11b5f8e14c859b8449d7e8b0bd6c89f589f69e47d27196b124f6b24e8fd3d4e39c449e48792fa48bf98a753f9983eb1c8dafc3e92b638b95fc7e82a9)
(br 160
(k 7 11 0x5446391b0a2ac9271f6189bac48fa8e938b856c2c9bac4ab8dabb45b048f91f177c92491b47f020c78da3ebb28e8fae4c245c5da2c8fdd58215f1b19628daf1fa8a748f91f9589dc6c5798f1f5d91b45c45dd58226eb19caa4859869393d4e5478b89dd3cafb9c6bafc55a76c78d8d729463a7e3ed9)
(br 152
(k 7 11 0x2f59918b7d22e99b1c8faac8fd4c2ae7a47eca47d8a45d6253d1730c8fa9d332665963fb108f99e56eac11225c67aad8a553e8e246665948baa733499335d9472ac63cf463c3c87c8c63c9d4e1b4c1246a958ce45798239cbf9991f2fd4e4be9e2ec8fb088fb0d33a984fc7d5622c4aa9c8fccd3b51)
(br 154
(k 7 13 0x117117aed647094e224b11896d5eda470a3eacd44628b1315d5b492347c8fa275329247cbf17e3d18255618a3aec6c57aaea29122e46eb64ce8f392d29c9395a446a72b111faca72a1d08e75f53731d1bb88555d4ab102bdb08d711f9b8bf8d9569123f59a8b64236d291fba8c48dd24bdb49b245e72a9)
(k 8 12 0x35d624adc247eb24ed2b1b727b0853d85835d23e4ccebb891f7096231d1b102b91025b4da2e50bb12368fd7445de58369159b88d330ca3a3f6918b59c08c3576c2d91591830b9389d1864cb5cb0afe4654d23276d91b66196b6ba4636384ac93aaf0e1a9b5e3f5115e2bcc315f17489522ad8251cad93791a26c31ce46ed661a2d76084a51566911352dc44de2f596c92345c8b36262eba48d1ba48d53692a91236c123648e2ea958847b9c4989360b1c31e269389124e2eaf1828bafe6636d4727aa1ccd2f1ae9ec8c30e7a5f66f270d3a78db938d39dc6d4f39)))))))))))
(br 117
(br 136
(br 133
(k 8 12 0x38ca89c636d3a9718650eae93a3c4793f17286acc5c9b68fa7886cfeb62ec5aa6c8f16a5cace86e71c64c53d5e9624958643d3f1725d97151d834f0ae4c69e4c67f4327a98d6dce53d2529f3193a9c91a663268660d71a793daf8c912f4f2cf5312eb913164d861e2cd552828f25a9ac34a7ab731938b0a7a2661a672e233dac73973431b68f9f93162c546cea794f98a7b6110e3eb8e5ebf25e5397f132b3cbd7e2fd47718bf27b5f55cb4abb2f2bf47a1b1c4fa1e336ae2fd61287533569e53c6c99ca79ed5709558a3e1a39d0f17e58d3e3259c86d3c66d1e622a3191234921eaf88b5eae67ad7)
(br 108
(k 8 14 0x1465987d57d174f8a746ae44e96a34526468b34cc344f93228cad10eb52e5ae234872654e43577531175c83dae60aa50999789727e2e45d3a1d5172270514f3d45459917355c88e9194fa46bf11ebb1314fa9c478b54d5022d5314f92ad7a988f1ec6bc8c3e92a1e56a9f24e1ab114e545174f84fb8ec227cbf1176b9cc6ba06a624c6b94783a7e1a24c7b0a31ecfa45a7d72bd09f97a2e2fc4f9cea654c991c6cb20ea34eb248ca0e27cb52665196a598814648d53a7493aa28fb097f5cc979398caa223e4f0720ea7a985726a412573327647c1d7217f272770751c839cf3f86b0c609195988fa789f39c73a3e2e264c31332732e5691e97cfd7e4fc9ac5ca7a3298c9d4eab)
(br 138
(k 8 14 0x1e4d526261a5683ae49cb24589b619d1717279ba8d52e497b253a2fd0f22ec1d3e5a3548b9e458ae43262f072a6a38e397cc46aa472bb6a6caa93a2e4ab9c9170f24aa14a3a8c8b9ce30e1e8f22ecb9892d1ce4ca7473a8e31e9eaf95883ae48ba8eaf0e79cd3e7ae11559794f96857ce47911e59ae48b8bf53d5e4e6ea7f2b29ca3459ab683b867a4e4738fed14cca4a6457ad6575f1613593956cb0d24fa5d5ae62c73acc6ab5e562cd799e8b95d4b09e4589929d2b6b4abe63351615565e56e765868e20eabb0ca7a9e7a2f4a72c2993166ab0e5653c38eb2bb8d5a7cbd2b92d444795e2f4af11ec7979571c231d32265932f15e63d1d0e15e5e8bf589f49298e9929c70962b54f8bf57cd72aa56cbdb743)
(br 88
(br 158
(k 6 11 0x2eb5318268b54e32baaf93f544f35919a909753faa29ad24a895f50d1e26daa545c60e557390bf35c96a04879ae8f276a623d5645cb56a90f71c646b9054b48bc84f230d3a23d9a16c9d2cd22b9)
(k 8 15 0x276d522e61ae483c345197e4651f532ae35e4e57e7e2fe0e27d3a273052be9cd94a513a90cd43a94a9acb5724c493a0f8b2e49cc355635c96c644fc346bc1c4fcadaa4fc9397f6bc6493cc46bc1ea7330a79f4d79a9353565aa689c9395fc9c5fcfce717e3ca722553248692d78695d0d6275363f886b04cb6515f86a944e5ae55c142fea639d564ea5445a5ad58c8e717e4caacaeae43e9164d533538984ca770d175aea6ab90fa99b56575113517f279d8ab43ea62629f23246a3e2e41c9aabc5050ebf97b8c9a89f4e8d74892d2933509f6bcac9ac4daa43ca1a9c9694387a5eaf7182bd2618c994fc1c68986e70f60f69b579393f8992e53ed78689fa0f0d4c49a9af1315e53d0ea747))
(br 83
(k 8 14 0xe1102e727e73b0c3061a3853a478db4ed7241d57511b6a791e5d447d44c11b69d4f84f97ec32f60e23d072bb318b8bf2bd4f14fbea74a7aad53738a7b6ca7b9dae17e9d1cee109f5f9cf511973550e7f331318b94a5593b45d7ae31398b8c339d1e4142bb0cbd878c111b0f41c4ec5d5e21cb3b9d7e11a83b84bd2ac54daedb1c24eaa655b9e9e26a70ae43fa875358447aae7f3d121959ce4851a39d3630e4e52cab39f3e39d07c7863a4c7397cc397a7394382a7e9e30d1729673cd463a3449a6d5e4f46089f5eb8c9aa4e9ed4d61879074d5279f89f434e727a95b0c98aacff47)
(br 113
(k 7 9 0x2f48e855afe4f3b29e4f98724e1f530ab31d3e384ab31d5e2649308b90a7e1f4709f13249abe961a28f151929329f878bd0fa9f5f864a7c8f1a2af0fabf55cbc4bd8e2cd2e2cd1e4b48b1724ca753f17)
(br 78
(k 8 13 0x12f21e57d3c8cd0446942354c2298c927cab3ec9497a56c307d4f986565218b92b4d45fcb5cf5b0e72f961878659f53e4bc86c855f4709b5a95f50d512c8c31ce66aa3593c8a136cab1fd512bae14d69222e8d1263451adb116e1256c30c368a95723848baec83a44aec3e333d18e5f8559ab192a25fa43492e492a0e96a655a1c439ee35918652ae4839cf191aa61d25761ce7d1965fb0c36d725fd1960ad45f9b623d5a45ee2994f8bf25aaf1ce63a7cc3958c320b591ce61ae463a6495d268e39c959fc3e9969f26a32e324d92fa89a952642af2f241c89e2c83d9cfa35a8698afd9333)
(k 8 14 0x45cbc9548ea14d0af32126ab529e83abca7a5f2d24a39d07bc89f11eab3a95326ecac123235ce7bc94357ecb3f27e46461b06ba304d14fc6a956af9c8c3156af908db17248c649b142e196cf443d3e4f4414fa5aae50d17f537391923c66a42b98b89f61d6c3e8b98b9a25a8d5437424b50f22eafc69211c30d4c46bc4ef231d0d2acc241c95d6513b28b530c8bae67b4720ea4a32354db15e5faae9e39d0717e27e0e7d998ab3546b4fab9a08d511e6bd4c60ceab90c2ab9290d2e48f4ad87510b98b9866896a26c6a98f2b2bf13a395d4bc5cd04c3a889f43c8122e6bae483c348fad82ae261c52f12ed52ad662cd1ee70a123e9e57e5e53d13a3b1c6395f59ab71721a638b651cc74188f738c34b85e9749555c1c6a8fa8b890abca1298af4c8c147b5e6693))))))))
(br 130
(br 96
(k 8 15 0x24c4991ec7246bf08f3d9392bd1a438a321dce42ca96a90b6497a56c46d4439d1999a744791ac51ae49d519894f8c91da0c2c5fb648b250b34f8ad6b98e2a49bccc62d1d5e2c4db1af0b47913177332d30b26224d479cb149bac44fb648b170db39c73a4cab6284fb5c4fa3c64a6e1aec2a1afe1627cbd29eab6c88f216bf58a2c4e962ad8c72be6e6595b4ce56c325639d2611e6b97f3917f196291935e1612719126a3d056217f5909b20a451d6ca6427a9b93735ea3192ea54d0db4927a8cc6ae45c9ea7ec329e47aac90af6c25644091d55c6461c842fd5731928e12ac8ba662aed65d13e8797e9fc8c2ae6286d1c99a5735246869178ca56939c8bd1748595373a04a9cd487d1e86a7)
(br 101
(k 7 12 0x2630f17c98a3c70992af10f708bb2c51e4c519579ec2c5155798c71ab699919af84ecc5271b2d72631714ec7a3a7c4ba7a31cc9192af3d92b4c42a5b3251c2994fcbc6ca4a459324c48f1b2638b8c729c3866e8aa42a8abcf64ad314fc8c4f62e366462c4afa38c92be5e8713da5a564662e2746cafc87a3e4e21f391b2bf9b8479ac5797e7f4ce5ec3)
(br 151
(k 7 10 0x4e44dd931719a90c945fa56c30c98b921619311c6bcc864a85102919374ae4245c91abd724e52564b54495ce2e54157949484529f46cd0495b0d7ea314a22f6b70861cc5623852326721127395c8c324abf6ca3c2adce4e5235f97231caf4adc21b361055b657e57d459299)
(br 106
(k 7 9 0x1f49cb14c3272a2b1c8b93f35c91a66af9cae4588d78a90a31d3a27caf54c6422eaf31e7235caf26ec7a4b244ad3a15e9d6491726e92a748b548879e44ba2c8ba66af5c9250ea71cdd2b50917126af18a5da3d6321)
(k 8 13 0x36464c55271b257c8c566a25e63b0d17e2fc9f64c4c8aa472b1c62c4e3578c5a8c642c5215d4f22fd1628eb90e153cdc2fe668f38d5e1c33d38d479f864c66a2ad11e35ce7458e749c5966ebfba8c929c9bb66a2434d739c6bcdd5ea318e648d7518d731c8cb0c99b255b4d13a2459a334c5a894154885102b0c65410a96dcc572274a538c93ccc85d6c4e95ea92b6a8a864230291273612845997e1c57b51504187375f93e39e9ea3119b08c31e64252682851596189f5597d52a3db2365332670b2a4859422ccafa8a6427e1643dc6ad12726261cdd7e6b95ea364c943253e365ce545b6364db242bd27685b246c8a5326a2a0a645c9b63654a8f928bd2ae9f10e465b64fb5c64afc87c9c6c99a5d8d95e8994f57ee75190b12185d3d3f1334717b0f09d6697ae7177272169089f5889964afd5b43)))))
(br 134
(br 145
(k 6 9 0xc716b1918e9bc84132acd45a21869917aa36cc948ca422eed61b6d72fec21c3751c25ed4498d76ae3664a1b687a3c47a7cc7242afa6b04638af27daa5e92727eb0afd86cb)
(br 133
(k 6 7 0x8f23abf47c509555c9352f5b2554a0a3abf68c945d91e485ae3458ed514e53c3da7c58a3dae24e9f23d8e4dd7ec1)
(k 8 13 0x5152d29a4c92751ce44c547431c22c52d90b545895b928d9273194c93925a90af4a553546484d16a9334ac2c65a90b546a95f4318663b05c246492a87152634714d8ca72609196a907a1d445fccdb73b28655caf182c70e347e8e95c1dc24e470952bb139a894341e8eb173d0436519518cd4ad55256a3099a394761b2c4589f47d4e6392d57b05c2163393845a9c253632992a229e3e98a3270a8c9c98a27cafa38af2fe664e6a2c16d9412c4a89624b682c10b1a88798a8e796b8425d624a91f51c65ab350b14c483c853e47c68c1d2628d5616a90a7c9093ea9a4c63aadaa1162cd321634753a7c83a4c6689f60aadc2264b324ac52ec9c9394c94751a9dce272b11a2a313e5797ec16d94514ecd2d5212769fb644c9b33927e99927af8d94868ecb0a8afdb3251a2d520e5791f49d4e63b05871d)))
(br 138
(br 168
(br 76
(k 7 12 0x9d97afd0739c6a956af24aa1d24579c63548f92557b6d7339156588c329e1e41dce2accd2463e3544eb245865e91b2d5ee114e5f8e74b87126ca1a3ee157897a5c73a3aaf3c864cbd2b11e630bf39e5e7f1c50b4e8c332ca198c6aa3a711ce8e9fc24e5e9b42d2239d9ad12824de164e64719)
(k 8 15 0x9cb545cd74354db478439aa47562274d564cbc6aa3b1f5790b32d7e23c599932f137578b348ce5ce35455d1c8ccec5596250d5f1d83b448595a2f4ad9c8e74760e65a9c9ba56568e147935475891c2326ea5d1a3612b60e17ea31a3071c28f9c92b26b1f0c997abc9ac1daa4dd1f26f4726f2365b0c2b60e659aa2fcaf4486ab257239cbf162af9c99b4e632272b93e8a3a3a65c1c51afc73996354e197a863560eaf689393551925f3725ea3aab0761d045c5aa355923549b9375f9aec9858d527268b26463547395e22986c917e83b468325))
(br 87
(k 8 17 0xb92aca0cdc45d7a28491ae592ad22e8fa565491748c64c7d2b709479a91f48e329924268921a48c94d4e1a0890c7c45e433d246879af19b594752d5b5048ec4ca78e7a0c6470a463862f3d4ac91a8ea0cde724dd4710e4de7b17b0b54a0a6a243356a9418e9214d464b162e4e5594749ca7b470e39ccec28c7b6293d8fcd49c94647e8eaad05c30713e4f5371c290b54b1162c98b88fa6ee132646355171398bcdd86cb23e918e748e3239d8b252aa5b5365489bb557235495952d12daa126eb16494741d2b2a73d2aa9ea57592b241ce39ea576170959554b8a6b372b2aac7d2b496423156d1564dd46e14d662324aaab2e12c2a3cd4b3a7a89a6f5fa0cbc565c24be764bd35282e14387d47463b853e13b6ba3f4728298cbdb743)
(br 150
(k 7 13 0x17150ca1ac44db446a8bd355722e2993444fa8592122b958ce4ada9ea4a164d899a18c735c6ace57227d6253d4368d043266e629179c99651cdba1cc49b9aa2e2c92c67626ea1b6ce7132d59ac6431c9f4c91323e8f978bb166c72728f1669f6a947a1853b1c8ba7d96e1)
(br 78
(k 8 14 0x61dd497a6483a144c986d5286959434ad23aa9079e92f13f0f9ad846d892a04a1286d11aab164d240d3254292f5694665851dd428e5e65a15c233ac9312a913f4925f596a8bab246aaa483ae66a26b0726b2f58c84739aa5c8692e562265551cf476891f1aabb0db97d5451996a1d1dc24d4e108d8fb548fa6e3175faacbc549c2cb12f5492f85c943868f4364d046193e54d414edc24945db5458cd46bd05ce4dcd711ed5858e732e4719192324a09628f13ea397854993176589b95a519b68bb264b31)
(br 60
(k 8 14 0xa71ce6dafc6b9ce9f23c9794e3553e355ae355537391d5fe7c8395a3551e32531196e14655235531186e11ab195a8b1325b2464a19aa49697211c28e97997a473926a73da5470f1c627daa658d5478d5196e121719548bf4946da9c5fb0c99518bd325b27f17a648e14946d94cd11427d30ca75d8e126270da46a91f395199c9a986494d585a3a4d4acc9470992cb8b85e9726a9632126b3123e98b865e97125ac8e7988d548e324de924c51d1af192866ad269626b1925e65cc4989ab592e2739ab49b492532c6594e92aa427daa4788f3549238ce13550a9790e1c36e5e4e44bee2526cac912f98af4e1193359b899102bdb089f22e5faf5c64bd1d24a9cb9c9cc5ea62648fa2e45d1fa4a5dab75)
(k 8 12 0x12f354ad37262ac8c923c9ba66832f11f13ee1a0a9227e32d522e1b6c985a323258b250c9859c24bdb7430b18ba46cb172709a2504e136868b2447a84fe32db238464ab48f32d9a2e4a1344e11865eb650a45ce150c8b91f2f1c28c8c968b542b59325192cb4b8e12e45fd052511e7397ed120e9b88f73b0c47a3ea7518a13246a992d108f5ca32355a226e99649b47088f2fda223d8647d4e232d1384989c3811c24c98653ce4daa31c2838c942e323848cb448c89f47dc2491a28c92f47dc3992aa5c495ce42ce74b90b324c33fb64989a2708c946732324e1b48b938672324d13852e504c96ca14cf75))))))
(br 140
(br 145
(k 7 11 0xd94fcaf2bb5117e4de3ea327e576a29915e6b93731e734d2ba7093f9a965476ae42d1db08d742c3bc7e9ac109f408bf31532264a56d95627cbf6184eb5c4daecc564c9459e6685a7a486a227b8da78af13d4d946d79b93929aa8abc9f8f84fc7e56d513e7086b9ec9f6a8bf47d86cb)
(br 133
(k 8 12 0x9bd7487cd44d5928ed849da2e4d61e19252afc569463250f4c9fc8f9b8c927eae505712caa522e9b89d265aec9a7c944dd866b98e4dd4f9289f39c47b5c6bb1d834d0bf4c94f6d9712a299648bf25c5f94ee713f1f518bb3244d66ebf1415887364b5ca29b71f13227592c75691d2a671ac45da1ee126e63b6c7398ec960d0c53c875993f4d8832ccc3172e74788b166e711f1747d2e23c5496a9724243acc60a6dae5fc9ba3ca2c7d8ed5)
(br 154
(k 8 12 0xcd60c65d6c4e53e60ccc7198a6391f55c749c91fab96165858d148faacc78eb0cc1a7e26eaf38eca38eb629f074fe664e45ca7c83972c320eab8f8c19eb843253999a7aad8bf09da1ccca1cf55a2b36513e5fccc9fa1f3d2735b6093956c87cf546e72be5f8d4d3ca2862ae69e9fce4a2d3463d0e3e2e4a9176c19e93926463b0666db29e499077195915e612ae9fda449a56b954e6627c58b9eb6157ab2427713eb91b661a8e3e13b21304baad67ad5)
(br 160
(k 7 11 0x2eb5d23f451925d94b9cb0c58a3e4f53952b54a6971516ca4ac9fa8abbad8c12944ed16662caa2ac49cb64308bf92986bba898d17657b5e7ae7156638a9528cba28932a449b05aa28abb7388f97e81182d11b371525871d1454748e9fc63a4e3e28b515d9511ab3d58b6c9f8e747545998ab18f458f98d4767ae1)
(br 157
(k 7 11 0x15b4cc99145b5945ac8d52674540ac45d9b299b2499a7a2c4a72a866ac4e241d8a54a943468a38cd14cd924fd511769f6a93f43c49502bf4ad871d27a9993d6189ea045dab671dac999c6a56a88795f5b64c5c4794e15ebb28aa1ac67a4fc92d3e665845154f5ddb4d1e0c99a44b8a72a7a8b6c87a8a27caf7190f2bc60946bb38eb69995f53c9babe7ae1)
(k 8 13 0x5149cc1c9e976c113e2ed02cb15732e662ecc132eb627e3ec92726496530e4a2ecc913ec365848d955aa528a4f69a51448ce48fd355a4e5572a74d6094532596b127252ab64e52d999c6595455363e99023d0252aec549764e9fe7a54c5daaf3d162bed16662e2bb0fab121ec5ad87b27dc659d4f1ae52ad73d326b2d14cad363ed513e8b917316b62d473b067a39c9ca7e6626461b06a227dc62a4c9186d11b35122e27db625d86b119a27d6ae1a289f266db102c3b08bf0bf39d145898228d9270a04e312e6bb56a614b25d871f57cbf1769f23eaf639271669f12593a0ebf2bc569c24e53227d4627d8215f67545ab1f2d62fca73391f1f44fb8c48d460e39cbfabcfd571d))))))
(br 142
(br 85
(k 8 13 0x136509735d98a53d1ca0967a4b8c9797e2c4a1a48a7316c35112158860cfd4e2bdc64bd7e4fcbf59cf44295230d5a335325ad5114e63ce46a9c65dd0582124e116a891229915ea968871a8b4928a718ad45ce49aa8b411aa41d226099b51649574bc56a7c9729db31f2a26695222451a47391c741608c123e62ce438d2266d45920ee9f29c71aa6bf6cc944d4c56091f31592306a22a454966c126aa8b268227cc77085fc1e422a32f6cc4c4bcc729c73afd8239d3f14e63c7c6cafd5a4bd4731)
(br 99
(k 6 10 0x484e11aad126290e1c70870c7d214c4f3750c9386726720e29dc247da32d1aa2731f6491f688d590abc4e4a94392b11b1f4993d2fe16385c62bc8fb8483b0d4e4846ace58ac1)
(br 169
(k 7 10 0x30d3f097978d983afc8ba16247255e9336db5c8b89736e0e4fc9f6b9254c54e49c6dd0c6ccbca898a53c1d7e811ae544d19285fac4c529e0f4513f539074bd5e50e1628c9093e9fa9c9ca5eaf2fd7a25c9f64b8c2652f579361de261c64998aaf8389eb05aed5)
(k 8 13 0x9727cbf21e9321e5fc2c4861ea717ec523e24d51a08990774fc7d259c92d0935493673ce448a0f51688b52572d20f5110e4993f39708af0c9a8d248f8bb9ea4b391125194958d058230468aa2b13146ba1e24c9b2c55f3d162a198b131869793f2b90b544fd3e5ac4c926af1325aa7cbf978970d17097a345311a25ab8526af20e47e82999325aa2e9f21e4f90727d7aa7a389cabc97a7c97afe7629c47e86bf85b8ca0aa2265415f96217f4124b515e853a569914ecb282a4c1d8626a2657b514e4719ab41151929c749648e727b1722ea720f410b183b0e422ec8b8b183a5ce727e4c9278fa9c4cafda232ca7273434ac9fcf44f98627d1f53c1dc345))))
(k 8 13 0x31cad27c8b92d4d63e31e276b0aacc53d2628fcd463d0499c8ed6cb2925267a30d3d2bae7a3887d3c8f8d515ec1bcd1c449aa2755b559a9851ab4715e95cf55d28f4527a638af71d5683072aa32eb22bc99a8307648b142c659f54120f3318ed154883a5471d548fb54c5a4d3421c9f2baa3a7a9aa9d82354a318f7514e9eb04f227c91a769aa9d1641c8f9c75517d5c62e91cf456e0f3557ce45391f176e71aa9f18edba085750f4711665a7cdb9a8e727e762630f47e17430faa8863d566651555a38afa190b51e622babb38c5798f479b83ab1c83a5c6a9519a93738eaaaf1c6354fa2b5869f8f8af27e572f)))))))
(br 115
(br 140
(br 96
(br 71
(k 8 13 0x63c96a4c5fd6d0b276a71c691a1653d4e912162648b276a7bfa7c4c5724466e4ee3642d15b18812a31124efead0db3589f858bd5393b15e4bb6cc3998db49b5c718b138db62c485122c58893138517498a74cc45afe47390754a9aa629651c261a5470b16ba564709b6752b285254b2b145cb565a13e951b7653143eb569a264af34445a9e0a41d3714663c6d570fad58ad1c98a7228671d94c5172d5968d58a94345d0b9290b38ca3b569b0f)
(br 135
(k 7 11 0x99a8c48acc2f90ea708b5e90e49932af15e938c33854340d4c51ada18b1d127595791d438af265c2264a6a2aa33eb54a8917968999e9113546ad664a5653d9aae441cfa4d54e618d730c70932a72d87d2e52e38cce35ce1458d719c9da1c70a9d469d2564ed5b9c92ba6959484adce686c7)
(br 159
(k 8 14 0x10b12a62d4470c548d94e5761646e8e2e6b64e5c79f26a92a162652b628b946d4e204e17189904685e0c82a8f2b2bb6d112bd1ae5ca9cda1c261dfc6adac62c1d432d88ed45472230b12ae348da45d9862ccbb4385338d2e11c8b1ad4e156871669727a2393d5461656e86a727843aec6baccc31168d88e85a86a72f882d451551d5b4f91523b3d56ce35fd5cb59373389f5d48ec45aa4764a25c9597c9ba7c6bafeae66d478392b13f1da1ccc9389d6b8fa2750e46d865d53d27aa0c1572d9)
(br 95
(k 7 12 0x40a7c4f8e6912ae930874f88127d22176872148b2509124e862ae0e2aeae283431735722c5c6ba3a49d1d43849578ab2759a38c7109f40b15228b22a4ad264eb444993a45c63408b1126a31269d3a89309233a750e20491267112671d559f49d959889119aa0a50d055c8c957891314af9893338e3aa719a5c95d41515488b938e3a2e49d31c93b8d1b23853a458a1aeb918e71c74359f4c62055299)
(k 8 14 0x8730c4eae45d986ad1474ee0e51e26ab172a915195a764cd3bc99334ec9ca6b37ab89d4f533a1acc1729bace162adb231cab6287d54d372ad762ed992875320f3722eab539134acc70fabb1334989d5d90ba1acc2ed995c8ab9baa6a72fd3c6d966272b39b8d76aaa6638ad0c55ca3a8117297214629ae2e56653928d74cc599162e2acd74594710659ccc19d566b156b118e59a74419670b167154c92b2229d09382b32b933eabd4c929594d6af3753a7c708953692251c95908d599859a0a3995b63897415aa19d5733498329ac1ad168326a4b68e7d2868da55623549926e55c844c912a30fa9131e2a2cd252b7171567d1624dcda48a2d8a2548e9d468ccd2515651895439267d2d25ae4238546255228b122a39278ea65c61ac3a932b9272888e65ccdca1b8c9d99298c6d4eaf)))))
(br 81
(br 135
(k 7 15 0x53c4f537432733326638c4750b854544d91ea59caae2d6e3a687194f5b2eca7dae862bc8f6ad1c6a9722ed0a31cd59c8e32e5222e59a24f6518ea53553b1123a98a8ea794f99c2c6db0e287339695e51d0b4e9173513a6395b29f3950e1a2caadce468d0ea619ed128e994cdab3b)
(br 87
(k 8 13 0x1c72723a9aa0e4d64b33132a697264855ac450d7ae3488c90ca9930c88a9d3b510d1588b12a8d1264da1c2a742870b8c92a1ab11c6a748ce4679c653cdb2ae661667a192cf14a99ac4e3192a79d8bd192619d4b2a1471a7aa52b24ca545b53ad5a39a7172e38e94f28f339acb49aa7a2e5336b9334f8d12f45293a5e94ee120ab9a38a54cd932115f64a8e344996a93b3846ab2461a9ea0ac4489c2999c91b56ca8ab33b29ea3d046bcd60e46c489933b48e4b15)
(br 95
(k 7 14 0x1310ab88cccbaa728dcecbb91d4d9ae56e77430bb2ff1b19f399d8d754e662b30b3653d2ed33a1d7c4d67238d3d2a2bb26e8662e664ce269182659f3b26b3144e375711e2a733888b96a9134ce724349294ebba1d3c558918d9111e464c6db2504c95d8d9287332833d4e941475c7272ea4ea5a2ed6723cb3266d79295f56e36325aa5dc85dfc6cd7e8629f4148e73372266b9515653522b419da3b07)
(br 79
(k 6 10 0x544d519ca7a0f2d172364ce4ece33c8d92e45db55114e90733539969f4669924849d5c82ad44670919dcb4a65d4889e4909b25ca749dcb4fb251223c85eac65a2cd3a9919a6490723d7a8b)
(k 8 15 0xd914e3546351172498fa4899c4cd764994353cb466a2c2449d5994f50d064cc41d1cafc9c6ad3e26264abc6c1f50245a75ae274e12266bc6cab38e0e35cafc9c4ea274f0c38695671c1c4e9c626506c72391322641b6489916cd1024492b212a68d8d171a449e46cd720ce34b8e346c274fad707d5d95a44d7a8314a4ed8e71acd0e166e32870d2746b8cd9da631b53b3c9a8c3a389cd1e2623aa723b57a188114f0b2bb47187359b861d1d1d9385d9394dcdd0750c61c4c3ca2a5dc9cc9ea24593ad7af91b1af0715b1338c4597a83679fc7099a294e1b890b2d73bbf92530d1127631e9e2aca7678dbbfab52229cc32765351561d7c9d93389b3c4ce8633e0e8889b2e5ab4fa3907157134c452923271b629ca59ddfc50e7633e4f5f13b54d9e36e664994f4f9c91b137588d95293ac316254b34a3abea7ae5ae8f)))))
(br 84
(k 8 13 0x2c52128a5894542e434f0b9cf6424f57119f21409214e45ed1563170db29571408b6b5ca5589352752d90ccc2bcd7474b93093d4e62e19f4545d0447939476e6828c94ad2e2c49b2e68ed127a8e8d12068a5d62a2c65a38ca72c48aa468edcc62963052e268a821f563479ca646a9474cd7a649452646ac850245c8b1773329c4ce8e9958899e44b1489475351d6893d28f451af152665168f39176d9a0c1ca2a8235d41b5971506ae334a7364329224166268d145ea6b2da184997b3134463a444999f419c91d2448ad060e274d9a6ab4b8962989079088f4890750c679ec35d4a409628f20e9c88f3d8bf3250a7d2b6678ad215b22be422fccf9c99a8ba089313ab8a9447ac485b25a23257124441ac4969624b4b148dac9e962d119aa39138ad05321ecbd214a2a654f1b)
(br 99
(k 8 14 0x7925430a4430a7419cb96c8d12be724ce5a27b5d1872d4ea149c933488d94e9c44d92285a3c4e92d274f62ea67222792172d2bc5299240a0a9d4293943d1f2512533caf3d9471254dd7c649a2bf282af4289120d1f1b27227682256b399819e5687a7495688bb64b543091d4ccba93b176c8c34c4a0a67435c8614959225428b646ac550b2229d68ab43c95e2171ba289331462a14bc98a919c848b1447a1e66a4e5a4e52546c59cb448a4a8dabe2a494569112ae4a4f6375d0c9928ab8dd1492a37151065991b48cb53a99)
(br 87
(br 138
(k 6 10 0x8696751e26a79c2990b14789d3084dac4fa325394cb54a38b1b48d129c89a64fe1c28f22670a65231b2d6648e19a899ac461a6496b468e28f331572126691a0c1c17562649212468253e4725)
(k 8 15 0xd1384709a3751121c562475326d1052668e316b64d4ab99925295c6910c95d98a2e4997193d4154e851724c8992950a2647198b4d1731d2232513268c152224ad1166c320a86a6492a9d3b511c26896b2a2acc44acc5d1d1aa6dd1c709323449958da42a9073595a5668f7b368d5384991aa719b421d4e852b258a761e0f6c511e5c99f5b18a58d44ac933471a2e34887199c7b23ccf8adb599f2b6ead529e9dc1c71a3a9aa8f431a29dc96672d1a25d5070999ec6c88c9c8e8b992d44a1899a8dec26623693694714e64d445dab50731a2c4d1a8c94fe38c5313a7b23c9b95b4341c5666f25998954d4ad26b072572587b344e92a2569d6887d23c4a8fa52984829b49d589054b43ccf5724b55164951274851ae8f9293d58c5d94d565564d6d7478389bcf458d44275a258d5fa094e61d1e3721))
(br 102
(k 8 15 0xab0e39aae4a1a470d0bb4fcdc0fd56528d11dd3a7121a1ed4a4153a254e1245562ad728513e4893a458ab2c4ea27cb907eab42845aad2a56d5116347828bf52a645395643d8607482a7d622457e4b4855ca3c4dd4a51e0a4c5799a867a741f8f6ab19e96a3e9a2c4a48932466ab91b7371069d14e4da3e86ad17627572528b955891a6a9d122b90bf358b2ab568b126c58aace22c447556aeb14950e645a95154c97529488956991731d2a2c9186e14293728e87d64e10d1589574d47c1c4593a2760e173113d913514a293a1ad575319337568c530c58b8ca8a5ab917e9d27e489164eaad322944cd74529937119321122d1428ab2e2ad14dbf94fb8a7c58936d71870f47c942ecee2ed0e2b531538ab1ec36a659e2ecc320ecfaf888ab464a1436916995f98720c4f1cc969565fa2d1f1b)
(br 108
(k 8 13 0x10516540a0b511725ed04d11365c92249d2a3453a156a527ac521e48cbf9f8f2b91869d4288997d9e9c6b91669d2ad0d3dc444e9a22eb3f172bf17655d7d0a51d5f33cf71b136baa264a845a82a5282b19e89b27d7e1455da94a73d89f26c6ba74e2102a52749f242a742c1c4f905116bdb58b14089f4e54a4e4a5242bd2c74128f4d83899b0cbf102b91024ab1622122bf28e9b28e9d09361a94a0aac6b99ea78da3c6b88f22f362e62e2452659d75a18a722c52a4eb143943236a526d2a176b11aebd16252ae67a126cf2ac4793a9bace2612653ae48713a45a457ead)
(k 8 13 0x589e4588a51364a9b41f5c25c9e6421848b127339687d8a8d72943ea2ee1136c94eb544e936505726486113ad730c506424e922b9122c9838792449d889c422d3a5c99220490b260e1fe362449d889ec254499570522e49573450935c95155ce52226c439025c8bf55a465a2c551136535c25cd145897f2d4e89b8aab488a5a9890d27486ce6825050590896a05222b44ea3721565c204aacafc2744a872a29510e5fc859285))))))))
(br 134
(br 76
(k 8 15 0x26ea1963250b1339232f1368ec1c1632fa292f2be2a28f2f96b849699a4749dcb496a2aaf23a8ab35a24fca2d6467c8c599474323b071438e9231b6cd4492a365089f0ca82a4722b892514f1da888da748ea36cd2a46acb5c20eae119b7164d24456a22bd36a1a1620d1d5491515266c6c96d0c16543a3cbdc22bca925ee315252b3c51c2d934119e8a8cf2c515519436395215f475c863a44a0aa5925e451a84a3b22b12b2d123a8ddc49385d488ab29e3b516cce43c824d663a31543a490ba088f18c6d2564f96ccd973571aea313eb1a884f94e5461658b35222c4a39c8a3da45f94e58a44af28c62b1e5a33ca4a82cd2562fd22518cf57d446690b63cb53a5a53f56450c55cfeb2aac74599874d127488a329d9a4fd438ed449587d938b38ece5b24e4969ae4b5230b2ee85a874719e62d6d6b11)
(br 71
(k 8 12 0x579e4878f28914ea889f85ae46194ea122a3556a42d1653aa43c8b5509472bd5214f475cce48292546d7230c5055e5ac9485c6c9ca1f2f58cc4638a9334fa236a313a66c1d864bd4e3350745b844e95249c5799e7219a8922b5516a52ce4ea4bd2729d0b17b15488a34e45799a791aa46aa50625ee3139a3aa2b11371587b442c9720d2b119eb91e59a1874729c92b155e244c3638c529c3ac2c9cd6d6b112728d89f29e4a46c83ceca3cbd0b24b05588a3ce4b2a173154493a5f595e9274949ba0ec3a692530c30e4f3923668a9e92cdc30e732f10b2b98a3454f41cc622d9)
(br 81
(br 83
(k 7 11 0x13b2bccf26aa8a5b072424c4a90c9bab849226caf46c48cb4ba2b2e142cbc8da3a324579c389248af46c70cb4ba4746c953314b50b430cf98905a891d326869ac94a88bb978c9578634157e35d9f11111a88bd36d3626c91a18c99a89b35d5339)
(br 90
(k 6 8 0x11d28f4d17627db3590756cd2468d04476362c65e15f47a1cc4bc8d10f2b113ed9a38e3366b64c62b391362fe1613ed9ad91326e8f11)
(k 8 15 0x12d17685c85392d29ccc45f99b11111338f24eb646aa9a989494bd314b6222c6735d22a5c9154e5624b62217a676c84eb242bd064d966b110285ae466936a1228b917a4e562d93e8914445f9515eb6453e16b919e8aa844d976489ae4fa72b129c949794733d1d90857d1e2219f4719f1d2870fa89151b31d28688d1ca1c3e622bcab10acf09b6aac442b65159cb442fe362fca99693a4555e28eb92a4fa19a4eb24b912d64a72b19290b2a441ac454c549cb3da3411a26c915448d94544be2a89298d93b8896b83b9fe6e4ec64cd4454ce57a360e22a7f43d364d52733c9ac557ec317a5797e1e4a1166c92a59e09b57a0f4713ee320ecf588cf1924dafe1621649afc6bb3c6b9367f29e6ba7db28b)))
(br 106
(k 7 12 0x24f392434f13b90a732527290d047089164a2c5c92164c7b41d1654539928b92b296ac51568830c8458ce4369232d12315a0abc8889168b1c2c4cf908cf9c85acd1a38cf85c84a39a33945921325151c658a2ad12428ba0aa451eb2486822e69233d152b3212e6722e55b19e58d1e22b5)
(br 66
(k 8 13 0xc5136bd2a3052a2204a59889da0ae49c8c36c95190a848299aa6a82d11365a881538c328721508bd41541689514e53126365414ada17415c8b529d41548af22c6795f4170c6c1256693aa1186911a6b22d471a8672294a8a84f230d5b24a5ab3c5da9c5ab145aa5b0b5c83ea4c45b148d2449517253a74558f231516b56cc4430ccd708cd6888d3847922539508932d43aaed7213f1d14e8d136bd6c845c84e1344add055307)
(k 8 12 0xd93343c9b24e92d48c944899b411624891b57a2c535475465619ee64db0c5291a3653ad113e2e4d9858c32ae8e176cfadad429c255375f3f8d938c4da9e5e44ca7678d126c4da9d5e29c6894eb9216c725e3b8e335ca7a7aec22c9d5988b5592f53b644f89b29e8e1d49f6c8cf35eb6b50831b6a7a793668abe227b1255c8b126db249462cb4a0c555e384d122d5218668ce44768e29f47a6c846c9a35113624559928b1459a233d8633d6b111725889b5a85d2555341388c3242b9176529115c8b955b3453986d928636672a08c556e22b514e66aa4484c534541a394bad921a89212eae18aabcf707))))))
(br 130
(br 152
(k 8 11 0x578ab2bc1b542c79c83c9ec8566c442e6725798e116b113e49ae59a334b491d978939cae552ad122569394858e4550f2449cc44ad4955e2c4b90afa1ab43c9732f2a32566a3ca8921a48e34545dc84f224a57c85721e48b548709e45c976a117aa1ac467aa672a30a7ac9523867242ca19e4a193f592a4a19334795739a991722e61a4d8e19c5dd6430d7653ce45daa66e27f4317e61aec92a2ec50bb92c2c5a61642cc5998932ae8e9ea9d72c1)
(br 155
(br 164
(k 6 7 0xa3c6d3913251b648db44a796313f75668919caa3112a2a39474e51e0f2af31c45aa5aa3549f4e54721)
(k 8 14 0x454a6a6466ae4a6aaa53535bc8c3b8b64888b13048aa26f2444c15c9155495724e49573a10d14da4ea1c4447a5e30d324bd46a54d48dd1db3410a3a644cb844cb048ab46f22f26bc6c8dc4d2524a26623276cd44a3aa25153e304d127d1224a8da144fa3cc117e4fa8db227c3553ee3256a0ccca18856ad1d72146bb54c8470b0a3546294f9922e99933a7e14bbac6a7dc45c9432188870946591775d282bd267212b64c946a9528bb31490aa493b05b638457abb1b1c2a2cbc53a8a5ee9f21a3ce454576a08bd4ac4faec90d55b249da24ac71a56b897725ab951a691713e5dc94afa8e86177216a93356ca89b29118aa88b96ca7c95d1c509513653e546ca45dc2bb8885cb0460abca9286e3256545224453ed9286a71aa384c3608c151aee7359))
(br 146
(k 8 14 0x244aca4e27f6513aa7ccc71d6d9a1e46ba66a3111434fe4e5a69e13bc0a049da84b1a49350ba9aa86722744ed03812bb11146a1ac822e14476d249f325e599d6a054913685af535a096717a5299a89b8c89d4c5050252a6b1ba8b64b495d546b22e448d444f90e5ed65b22ec629b759267359c9514f493aec8eab30ba0b049392b556826648bac941287496695929d82174d91b266a04db1b2a51c759a8b445054313e95d64608e34fcee1642c71cec4f9c759bc857ce493cac6795ebb2aa4ad9a5295e9f9994f566a321)
(br 149
(k 7 10 0x9ab3466abc68b1c5294259461cf5724853d28e9ed06368528aa08b94ce72ad24251516a0a6650533162d15487d0ead163822e8f211a3150b399ce55ed519a5adb2ac91b36682244a92b2d99c88dd24af13ac7156d988a649ea9a5a45cd564250d47172d918aa1c44909324f6bae1ac89f2b2c327a8b172a712670a66722ac99ae485b1c5dc6e82c1)
(k 8 13 0x51c8ea8ed128e4bd278db64a3a6ac128e99933a6899ae4aab666b1113560897a66224bda228a9925f1b24ea2d5c99c45b3512229da4e9ad648893335f0a4cca8c9c639834725f57bc8c52a4a5a36d9ce88f266a11b267983792f2a8acc6c88b60aa6c5a7951172c73045ca36a9b391b2366cb1c999c2a9186c1ad8e113360b149aaa2d9aace49a9472ec998bf5db542fd72578af9da8e4244488d8d4f5153b979394ee36334508a151c8490ce42f546d98e91154c6d9b246d9e26d634115e549b33989d0c4c913135822f31d6891d25e8de248db0487d35b21b31dac92f4746263aa6b66922eca92a297b445da2a1331ba88bfaeb048eb668244cc32c6a7cd45dcce22454b9142bb13370b1c5093249d72a323645dc2a90995088b588a4c6ea2d90a78e8e12f4a94c8b9bc91baeb06733d)))))
(br 138
(br 152
(br 146
(k 5 8 0xc9182bf29eb135cada96a7a6c3c91acd192589718891185b14a98af5665f51)
(k 8 14 0x70a82e31524fb1d3726a47d4c52e1e3349bab8cd3169e4b4e126aaf6382cd6485d2466936d95598313f712acabab73513ebcdb4a4b1423592e19b8c93349fe0cab26e4ddb4c54d46493ee1a9c4426c64afeb6a98a74ac8b952af14e8f2a69dafece4d51718228cc39a98aa8afc569aecf22270a3eae26c539464dafc7097e8f26aa8abe6e444e115e53b044d8d99a935b6aa2ad9fc6c688c92c4a3a2e9b0b161a2e4dd4e8db68a12771b16a4ed1ec11c6284b58888fa384fb8e76a3708b8c448e9c2c16289da8ea339117649a230682304b1186648b153a345895a64a6eda46c2d6228515ea3a1e8f0eac12723ca366099b57a8dc23243e9865a95953b0448986ad15dd094bb6947a9a8e6a214648e23dc4487a3c5496a53b058a564c91c238592a727264b46a32f))
(br 155
(k 8 15 0x4f45acd4b68e1aa8a330e6ac90e1aaa64b6a9ed914f2db53969479a917aada4a59b6385921a28728c518552b69eaf2c6c329ed7888e130c88df4b6a8ac936e5e58c57946e1918afccc5dd3e8f3909f518a2b8451dd4f2384cd1c266a7caaa77b72ba9ad5c4fb1d822227f25ea7d5ec635c63aaea2b246baa53a2c6a7a8f392da52dc35529f3557c847091253d2511151a42c324a6ab45924b525192c31c25799ad1b48c954d11192d14c8a7cbd2351e73512c6bb8d72266ba8e9baf93b334979837b5486495f811926ba45452d2cda88d78586b146d72ce6a5e44ca732325e8db246bcd447aceaad1dc3410c14ed45618afac61f69f1109f46a7ec16693f16d88b34a5d3c64ced5e364d54e4af917b68ad356ee1ed0ba7c45af49)
(br 137
(k 8 14 0x59d3356c70d3d571a2708c1be8c3649b73b0c53269e326aa36cc9abcbc70a775328a43d6a0aa7d1c2b5a7cd47094fcea7a29e7d18ed1142c318f70ad6db47256a78c52a6762a6c12969ca8c5ab566a54c5ab568f211b228b2f2375f4d91b28f2f25f7b1aaa2a375f5495f5f49ca36932be97b24b3aab477092f4f4afd6c9c9674f9ad0428ec560854b2682494609527d152b524ac3909252e250dd4792836326ac16c89c889609f4ba982c32aa97a646aa5e31672b570d645a5a22864230cd16092f26a70983411c339484476d646d922451d49a8ed1518e12f2990ada0b259b51)
(br 146
(k 6 10 0x35ca49ae53e42564cd88a34909115059b0b25e4f5412f685d3d456695357d45618d56ba6c6a84f59b4f888cd2ec16622afacb1438e9e444c3282cdaca8b51)
(br 149
(k 7 13 0xc93049913233899366ae4458252d358395153e5e30551223392a29ca66faab29ea58e1ab89aabe724455d2b4aca665ee32b29cd145650a568af4c89930d57608d922359978c12bc97b0e72c7272908c24e4b323aa16891129f391af493e897a43595244dce56a38532d52d24d468d7d47a4897d8e72182c3346a31b)
(br 158
(k 8 13 0x29262b343351da4857c75325456d9c8c7336b2a12c69c8bbacac453d1da4887ac88d4c8a9336822a4a79cb04a4a722931135539508d558d52334d758c8442c5f94654a6e3a57c97d44a9136a8d3d3b579861d4992c497d059ad115241d356193f2fc5fb0d3658d3f46d9a26aa0c6daed914126712474d72aa41a641e5ab211124cd446093341bc94146ed2354a34456355547ac89314e8daa451a425e98946d53a9123478792a566aab4448cf24cd234c89348d537915e8d976638a75a91b54a8672e1)
(k 8 13 0x709c61c34b8d93ba9a8b3928a9dd6496abe4cd474bdc341272a0d44a091d27ecd2833b718d18d857cbd3330cacb34aca833ba99413868b55276a08c99a91d4edc64cc9ac753b6a8cd2373ba9921a2d24518f6545419d8af5d92f4d89ab353b2a37d4e897c74acce4689c37d62d562bc7b159a3aacbb26daa38c4ee72ab2729ba98e1484cda2d3ca08a0a8f1b9c93950666354d1969414e48bc444f8a357b866b5b)))))))
(br 142
(br 162
(k 8 15 0x4bd250ba2d491a44bce05714c9252855b4911b429254c92556893838c32e2a48d7aa2151b24aad41d0624a85172ad41f43512a249d3244e3617f25568b983d044c96322f1b4891b58d422fe822ea8da84b1d057339302a492544c4cd26a25e551a0b24a193d17f434289b5e5512f2a8a844f4e257d5142ae453e8e33e7aa9838a14f4c90c59eaa5ab2106529532568d948cb5678d931dc6264a194acf2a333498d9236549ecad53b44a891ba18a4b3ccd8392125e839636ad242651b5ace67ae1)
(br 85
(br 131
(k 6 11 0x272e15458b1a3791c27d2845c98248542bb1c2548e12e6ce4f716484a950b3c70942a725aa88b9908cd708c12a672c5)
(k 8 15 0x18753cb2a8f6b182b2d34d51b20fabf6099cc586b4fcbf60949569216ad5cb3aca59ea31b0c1344a716b6ca66a22be8f2f1c66c951538e329c8da16bf358e34bc4da9c8e4fd2f1c6bf19e5467f67c584c952bf272344e197b8c97a36a7bc899186979dc8326c88932e3222bf13260a9d8a33c4ccbc97cac9b236a7508d916354b3c339b254cfc60afc4c9395a9532f59cf46c97229ce33d888cacbf8d8b520c9ab8c27acc3165e4fa9c5493d9aafd8254466b653926aa8ae55a4e468afd47312ce518e1a78b517f519792f15e97ccd2646c9ccd4579a351166a96791b0cd88a64a797ec16297d55d5f2a2266b32f1328bafc97b3c5f56650d3db313136ba86738ea24ad164be7e2fe36204a10cf41237315c89924430c8b40b64b58889946ca11b251a44a8b348da4eb56886b2a2e326295aeca72226cb1471c2d8325))
(br 106
(k 8 13 0x9ed0488a7ab51c264927a0941bab04aaad238d79a0ab24ae932d070d3d3bbc93b4ae1616abb09f33e86e331a678a4d3d8b2b44e8e5543d927132b2b4cae6628450da44997618aafbc8cfb4aa4baac615e67ad4d14cef2b4ae46085fe556b499ec844d4a9678e1998a1304a96295b3144ce9ea3893a8eb6e3a18990f645ad4a913249ccc5193214749b856a60b8c50952c516a60aee7a304c992ce44f52b99a4a26c7f1a33d09b48c954621468cb44c8e3958c5928e383a445c9a3215793d15e9ea0e8b0c685b4471a649c98a85c958351)
(br 99
(k 8 13 0x9b0d99eacc92b8c56caf4dc6c308a1618a15a89ec845fce45fc5cc3287418d9751e51b334b52833992a14495b2968a922ed91532d9893d1a2d94b692112cd17e4fb64a6da52da08e321c68cf4689b3259cab4a087b9994f1dc3bacc9b2fe6226cbf1c7399285fb643cc8499ce67a3849da36cf28ea7b6435a369389a8cad93915f4744931b29399e8a32fc5367a95a4e66143351c695c9c3ea35b22fd25858751f53345c54a047b23495a7d8ac12ea9798246d7530259aead9257694b62203dccb6495da52da488db34c123660b6460da52da091b26646cbf71d0c708d14d8e3316373d14260c967299)
(br 141
(br 151
(k 6 8 0x26cd12a2a72caa8afc8b8c52a4aab8d4e545391a3495fcf424db24e56a545a24e533131b24d8d95a9a224cc12b54e545332b)
(k 8 13 0x132a7136b5132a91725e986a314790ace61d7c2a4a093c7096a6dace7f5d8b3aed361aebb26d862a4990cd568d96093c6c90a7f53cfc498d12657a504b549499608992d4a0c859a27b691fc912a25068f215d854cf50745c60cfc9aa874753849b8491192bd254a962abc5a9862d54655e6228e4a484c31428b2a24e5c268a42a30a19e96554686938391125c4e5215aa4ca3a8dc62d425ceec316a68a82939595b282a8d7c61d262d54151d1e26484adc5c6ccfc4588d49d5c486874753b3c6ca222a4ce26c40936b91b311176c91164daa50a24c4991ad91b2c91165ac455a56ca1ab650e776717a9d88d67d5c6c90b92d7c3ea8727518a911651a344a94e54a1c5a94e2be2e936093b216d11a264d2426db3411b254983392922d67aa1c4532bf))
(br 113
(br 76
(k 6 10 0x223511735930653d2488d04928bf66a442156653d2f0ff435fb6428e1e1ac8b578af29d7ec11c2b51165788549d4631582116e13056b39)
(k 8 14 0x2849124aa6aec6c8b5d3d2f5d9ec4f8d93e9162e4d95384888ba8b646cce64a852825d8a0942bb172af2d4e23642869fa7a5ebb24270ad4f611690aec50abc50ad50b07222246722e65a5a464d4464cc4a8a5b492d3416687f4d46690e48afc68acdb221c43c4446ae4e15d8d1365491b34107f49ce56aad10e509a750c4b90f0f4fc9ecbd6612a87069458fa8d0e118d6a3e97f41d169357844cbc2d9774321e9f87b97cd43dc2d4e15e97a4ca1a549aa9d7ec11339294b4e4ade1e8643d334ec2d61e6bd5e5dd3b6797f43b394356c9a93f3b8389ec3c9cc4c9ccec9accc9aa76678c9709334e75e4cd224cef65e65b43a784b90b3394387d3c7091a52abc3e96a9f276a1b3e8e4d53b2b29ccf4ad8d1bfa9e5fd0e4e2945faf43390e7b08e5fd65a1d2c938eadb29e43aec90a933b24a5a87f53a6e5ea3))
(k 8 13 0x3346c96a34513a3a66215ad0ead12a424d6b499ece4387124f4a99c93da0ab3752927089acbe62496836930e5d6c641ca35798d4f583211756c9134af361af3d29e68c4d2b18b074983ab4549a18c5acd441faa23386cdfca39e9754b662364cf898ba98b3116a4c9473d9c8a8c4459ebec11b26097551cc45aebe33db31316a4e551569322d4a72658257d473da19112cc99c4c42aeb31182569332b9786796a5b58b472736522260cf45398b51838ba9e45190b512a33f10a5ea4442977390409d47ac6aea1650ac118250eea9cad64b9924a2659a2223d29f75136850ad6ca44a9338a8c1c5aa2292a14a8ab45a89f6c97544e42a33c8a794341eead90d1baad4a90d1a8ad2cd9f8bb14e5d88736e1f4f14e87cbc6ca6613d0b43ea33f14653932bf0d6859075d931496669f60898b1498aeca7cce5b8b)))))))
(br 136
(br 158
(br 172
(k 7 12 0x13f143c092530ab8b36a22a2cd2e2c12d6ba57d07969312e4619824b156836ccac1872510ab5ae8a7b34109e6a226cb10dae1968c51ac9fb0d316caec6cac6172cd2bed9286b5ae8295729b968b9304c3a8c3c9faba2f77f96d1c31499429333c9553157650c79638a71e546265825c55d6c8e12ed6b39)
(br 152
(k 6 8 0x304e14b41e5c22d68631d8b390f25195d608a73465a668d15d55d2bb355aae4baaca15c45a0c6bdd66a17717a18952958ad9)
(br 177
(k 7 13 0x12d38485dd4710e2a52a231d379690b918c1cca644e8c52ed6a20ca5538b5335a22ed356191b05da4d6a61c8490eb535d492153c6b986b5ccae45d53f2eacd918c32bab5958c5172b528f7516ad590d2460986344c3638c35d853b84c0b14bed0d6b3918a6b8b3314cd35d2644d3723691b370a44c9bb5f362e4c746e86d9)
(k 8 12 0x167624969737937ac8af661ecad92ca62d2433cc345d72304cda488bae6724acbccddb2d715dc485d9e6f21a279172bc88b68ad6721213cde42eea3490a53c88b60ce6dae11162ccb5312ad19ed70c55ad543ad1d7235c3494b9915a6bae53223cb52ccaf9672b22e9bb5cafd546bd1db22c53318ac118ac71c6a31c21b58ab5286a8b6673132466b921878e1a39572d496aa2d710e8b951afc3c85a2e0eab570abf551215a9a3475c9471c26bde456abaa3ae5324ccbfa1ea3c855d2e351a4845aea3158267d372d78926f4757c8462aa650e8f2d18a89ccc4d94e62cbe722955511a4796662ae4a8a1ecd11a9bb5db34f))))
(br 166
(k 8 14 0x48d2521656666a8cacbcab31309d146cd5689f23d6228d6628ce1608cd4c487d3c96a629f1fd76314609a35910a60ce460d24669829957b8ca792bac81fcad074c933a48c324f316c8afcad4f364b3c2d51be93530451d1759183392574924ea4a64d971aac938a323e9e48e0e272e329ec5899332ac4fb8e62544a7b8e87530d1719275994f928aba9f3318ab3d9498d1e564b487c2cafccc4b59b6515f47a18c7ccc7198b652574789b1c678cf56cb6d1cb3d465651d5f2bea3b3e2638d13a1c6ca4a86566a226caba38c6a5664ccc96d1d3a2c4d106b59b0496b1e1653c8394658e0ca7b6c6095663d657653c668b32ce14669b7710b296992954d49c98266d258a09968a4aa0abc4b59a9f176668876096996d3dc635c23f072711e4fcc493d3cb89174c52a68d65b337)
(br 154
(br 108
(k 6 11 0x25c9327c5cacc66aac9d12a4f93ab5226654ab5c97198b0445a16adaa22cc8bd08b522ebe24b134191399ab4a78b38991738cab989ec5fa4a46e861775f5c66e5c662a3)
(k 8 14 0x24485ab638d5acd0e13a875588ab62b043895a3350b608cd4854251d5142c7f10e714884eb8ca3c1dc2146b12f298b0492a6291137bca62e1b49e497a2629449a36ad1c67b0e3a8a36a3668cd26eaf26ea329ec796839af27514e71d94bcac489d458249470d1c52d4642595a924ec4913d496492a277919a70a853ac926e46ef2c4ada58d89a089f4ac62b5cc092651b341093a267793ab06ea2f36513abcccc95ac75b28747ae94f29ca1ccd0b0ab8994f9bd1e4251c5f99b2b28699979adc4c99a8e38eb651d8b0728eadcde5a44c668c13348b2524aa730ea2b92ca5f93342d62628b6b0563668b129c9bb1499a8e6bad44993351d8251b36ea1234f24e9d29ecda8d24297335445f96b5b9596d5f55322ee3142ab838ab45c8da4462b0499a8ec714258a8cad96262ad62739))
(br 170
(k 7 13 0x192accb569306a4ce4968c19c95915d97a4ee15c6f21769b2423466ee117657b1706e31275f981ac8954e489b04baa5a9cad58a4c52726f2d71d6c9294960822dc2c11c2af719251c32f1c2a7c8577511214b5c64b6a68d8c72b2bb24268a9ea79bd1c9ba6236d215d9276392b4c496a656b0b131b6921629318596326f13a88e344c98c6f2a5d521546e226ed72a3271375fc4ebed9)
(br 150
(br 76
(k 6 7 0x4ac8db3c67a749ba9ca38e22e536b10c7958b8d666f0b1719b8ab6093a5c5395656a2050b51d8ec5)
(k 8 15 0x1134c48dc9c939279bc2c175227128e719a29b286385274c576384a3c9d4644daa4c543a992118b790a3bc999b8d944acc4a794e61d466e4c5378d899d9493987792758ec9312c893f51f0a51c89b1385369312c7ad66502644a1de531688a7cdc95d1c99a42595a343b693351ca394371c9c9893ae128e9bae95f1c471c9cb1c2c859c69ba08bfd3c62c4c859c3331ae70a9cc3a8ae421d4653ce15d98228cbb2e297b8e6e4bc7313ea1b8ea6245aa244c18d90b4cd8e24458922bb122cd24a8598ac1216c73492f58c92d7c89d6c67ab699d3c50dc699d4c9bcfcb6a9e98d1cbcd44f36914f29f537193150e8e33ca1936e32ecc2b16b6504a7a9cc3a8ce45c95319b37858e3674a7de4b3938e334485976b924a6aa453659428ebb3144cb2cddc23044894736a42b9117609227096452ce58b59))
(br 146
(k 8 13 0x575432b2a496a3356960b144fe4eac93f57c26d3a9f98343316cad9292a784ec9d362a7372574962849eba9d19ac12bc33e4e33eb379a1b8c38e9235e9e60ea6171a7d646b96a90d258a4ad9525e9fdc457976cfa194f176a7d66bf331532af419395d50d492d341a792b182275b2b92a6a0a6ecdac8aeb64b517eb892755b06630b15e38d49b48e34df024aeea49d434c54121f596c9591599394b85da495a17756099960495dd56a2fe9fc9d0b29743aed6c99a7e122bf9b8d92649130e628c5d6a5e62eeb6513722e424deea9f938cd57c5c9aacf1376bea45955d97dfcb5c3ca499371a7866982574af4ecacbfa8657e56bb1825d9870f08d2c95e54d8771ac8cf1b78b172ab266e317ea1d4e2751)
(k 8 13 0x12f266cd25ee1292ca8852953246d9e545c32704aa659a42d5f3858250d1b3048da656a35c6accca4d1e422bf3356e72236a1967270c1a1b34c30ce8db5e82704ac9b3853329cdb4a7adb49a8caca18bbdf4d538e925655338e7250cc3a094f29f211572ba8c1c5e68e49d2b2b7431c69ba0855946e328651b3cb12c6d99c8a9b6461de56d1826ce16a3130e329ecf147392c6d91c6c12c62c5834319e71b843d9b2244ab60c2eca1fd3f2ca64b34d0a6739528b92b33913971b04d9ba8bb364678c199b8459ab7432923cc2d6b31)))))))
(br 81
(k 7 12 0x4e52f2774715197d54a3d3487a8f2d28e9dcd485a9a53cb52965aaaa6b312a2574cfa38d599c4c4d5c64e4a7cd68e52e6707179718bb38e8e51e673723683a866a8d529d06aa8b51129d24ca76b97619e53ad467c8e733d)
(k 8 15 0x5cad4a927aaf1069cc6c59a165d8b1081a1a9cab107539435d9566397e9e51d39287354b4a1d5471d355e51d512a2a3d552d18f4d8789ba9d0b1728b8935a94f334f9071777926b514cc5dd1e5ec108b54ab2564a3e148bcf45ad55722bcc4a733d555a24f485da7225145daaa83d0ca7aab13266aecdc5496a48d473ca733dbc822e8ea8a672b41ca3cdc4e8bb35d52176b35acf692d51374f84fccc95d1eaa27e5a38c9da68a3cac67c4c5dcddaa4ad2f2a271cde362d44e9c75525e38e8f4d16b4583a149892fbc853a473924649b5c83a0e7a554c1336a226c8b12645956c116b4593655c1c4dcbc50d5e2c89b6b8af41c6e8e27ac146e168f))))))))
(br 136
(br 139
(br 108
(k 6 8 0x314b913eab10e5f91e2354e2e55b4faf42b49966a264d64ec924e49d7e50e9e21c48a9e5e49d314793b3353eb1)
(br 96
(k 6 9 0x1c2c717a6493958a9c13cab53827a0c4dcdd8e384b13145997d2f4f1b6498aab8498a6ab153898da52f0f18e49d4e4ed8f1c34f4b89b1b6cd3861e8f063235926a93149d6249d56bf)
(k 8 13 0x10f2cabf23c64a7c49d168d90f27d3b212b29889f29dc2385314dc548790f22d1b58d4e2c7374f8c946d7f3923249d4e18cc55f8e14c53f2d26aa38e1b29439e97520a7928f1b429371e5632631b488b93153d909375d49bc6e2a33ca5324611c252a9caaa64709924dc54648b9709964fc853a3844d9c28513670a44528a55091470b447091e93936a796b1c33f065649ea761732fb2a8f5d4e8b2a8e33caa2c6ea790b9b2a7aa3a144beba52555c19139ea8e919c92f27acf122bf27e5a33c4b8cb4fb845ca6e2ad32662748b55847a9c4f89f3d92f4291ebb26eb32b5c221c87a3c47a9db651c316b21a6923ca329128e56ae45c93ea117e878ab4fa659e19ea728e2761e8f12245969465964795a18d329f5887f22c2e8bfa79c498a9285292a0a6592cd)))
(br 147
(k 8 14 0x2865da9d4f0b153a3ca18835eabc5e8e132c331c30f5394314e5fe2cb1ead1b17a9b34e5eb2d0f2f0e1538a54782eabcbd9439cafd0f3b10e6394f4ad370fa97b2487ac49baf54e2ee911726329e5ea1d7f0b17a2f4bba794f2658e60c4d9229093b0f4b8cd1c2c3cbc419839bd3d4e55443aaa9cebd7f53c4ca630f21e246a290a5d5e4ec4ca445e8914e532af141579434e94e875fb6c54cfe4e51e2165f0ce1f89d2ecbf2f25e6d9fc58a1696a3d4e2c44eb4435a624b859a39f49ca8e8b28e99579532a63f06e6493253cbc97a76875faac275c2215211432d2750e26459a754a1e492a74aea3b3924a4594f2d488c521eb313a4c916ab055268ad318f252a9c45932bf18a8f6697314b0f13b53a0c97638911232520e5691ea708f4e88b9ca6450eca18673416995b51cd314665a0cb3ac66269ea3aac90a5d5ecf)
(br 131
(br 157
(k 7 11 0x53c8f33c63e6c4798e23d4e2c55e26a62e5c8e91f7b678af1326b36d3f4b0af8c8cf27c53abe6a2bd1a28caf70a0c92a3a36d3e9725e9695e2eca74fcdc47a5e2449d6788eaec9910aa74f8911827d182d12655eab)
(k 8 14 0x4753926a708bb89d3c9288729e9e334e14fcdc9bd0c89a9e1ec66dde665058d58d6b66d0f34e86cf15e5ae9e27caf33e669baacaa95550dc2b1943386b218ecb10ebb26cb6286a3364928cfa7abc688bda78bdacae44c88f28d9ecd1b64785ca653e2b4aaabd0ee1a58cf15e4d9768724da61b6e114644d966acbd5da1c4c9c29f9b94b5248eab36b2b3670c12be3a29efe4d6734f55cbc438c1c869e4787d4cc45933a718b4d26e8aaf53e50c5ae1f354989babc60ccd5627caf297a760c4da66bd0cd3f95eab97d4c2caa7242bd96b96d3c586972f23cb2a72a78d122daa1ac8b7094f5eabd0e534b1172bd3849994c5895e70a2c99162a74f8a7a9cd31a243d164dabd2617c4bd3ca7a7c70a3c45932265c23457aaf5588326a62d2c484b2ab23aa7a8c5391d4c916cd156a0b4d9f47))
(br 155
(k 8 13 0x38496963978e153e16a7176538bb365724e4d9989254cc9966a7c4cd534f92519c98a9ecb142a36d92514e5db84a525656576bd2c4469c29aa86db1b62f64a2f5329f1393e9694caae5eaf176528e16497a4b499a3a761766497b2f0e1a7cecf625a5ecbc709fe162644c96326d4f2f1434cabcc2a5b4f6d93150c6dc948aa6442eaa334a5a18d94b66250a9d3ec70a5a78cb8987329431d3e763345e99b4f85857d3ca7cec46cc445933136d93b28c48a5b31132cd1b7134f8cd2bc97c4ca7cc41396653ced56bf)
(br 163
(k 7 12 0x14b5043e932ab17227d4e305394ca6624c27d4ee1528b9cbd92106a713e995eb1c53e3a58d1d9a84395f673365a9989b56465d8e5e15f671a259dc3391c3354ce3214f0b10553a4c66a729f98853ac4d51a2bd9ec3c489c24b8712f50e5394346443919a5a1e55cb44c69650d31879573918aa1c855e10a48ce5210b668cb58e156459dca1a1c56a86435319a89f8ca9d9a22ca1a329923655a9c98d05a6cf)
(br 151
(k 8 14 0xe124c53b6c24c5e47e1c4b66a27aa7265c24958aa1892a1c4cb6cb7731263196d4d8a7858e136cbda1d2c264a77097ad317a70a66475321cc589c250d314d9ec59d2b709438e899aca1c5894a93539314cc990bbc395992a5627662a74f853b8468cc51f0f05b3b94326535538ad2c50e11e5b2161ae874b14e4cc3d8e4c4a50cf672cec725687a1c439732b5c2a7518991664ca1c2450a479254ca9da6cf18299a7644c611b27d1a69924a474cda1ddd0e1b7254cc649b699639414cca7a3a99b3866b149e95589d449899b35ab94355467956cd1264389f39c7431a173b21660a8669cc54ebf1a25f87d34556494bf267673b9252644ca7d8e5dc5de9e47d0c50939b391ed32cf0f06b5e89158afc70aad0e0ccbf0c6cf16365976872364da4d4eaf)
(k 8 13 0x1394ac70a449ca945dd0e4b89153c744bc4c45a3650c51c2d4e46c95d0d0ecd0965581f4ac8343863538a0a8721123154babc4ed4e4c94b999339a8996294ba1b1c70815d4e3850f8734e43d9d57a18bbcc4b1cd6965449d262d92625cb042bb369e57531494d12b29892566d2c5198e31caca638725b67b5d0c3b98e5ac7bb3ccd9e3055724b354f498ce4abd3c989776393153d2e4653db3ccdb61c29c925ace1cc395f6719a70d5c92a734b2169e97792d3c8cccea70f)))))))
(br 130
(br 87
(k 8 12 0x9ad249786d4f5a34122665cc51911f5666a6891f46c8da5ed1a08a92e66246e32cd1323c89948a6221c97a6449b35a247e3351097a64a7708a8a76870baab286db23e9798e93688d58cc549b8c72572f2870f708ab26e87b6c97a4c67d1d355c93110e7910e9158ce4384cf2aed69a875498c721ca7878934d44b90ecf43e9e4bc4d6eeb3a1c4fb1c978f8d15043a93e1ad3156b3c5684bd3d59a0c7c4c5170f15ac7a39431c2aca7687146979169f2ae6f21)
(br 95
(k 7 10 0x9112156b34c70ee399394c52252a8c668cd28e329924a1169955897d4451af448aae3a2ae26d90a4b244faad9a146c922f198984cc654aa91224d6262454ab104faa662184cd15258a76429c9aa4644ea372115731428245a7394c88b4dc85a364ecbd46b9)
(br 99
(k 8 12 0xcd25614ae16d8b0d3c4fd5e2e27ca71c2db29aaba94bda3b2c9ba8210f4128e998f93b4793d4dc67a8f41a7c6c9e99a51cb9a28bd1972b2eb3790847c5c6794ad115aa79891726535172cf2ea4eb26925acbb1224ea945cb3c90972bda0cbc688a94659a5651f324bd6c93bae8ad0e63253eb91929b90c946498a8c8a3709471c32f4deea4bd172b35d11e27aa9428e1368c5aee1c3865e28c9f9bdd4f22829acbcb9d3ccfb194b384a3cde3627a67d3c70a7b2f13253d1da739)
(br 103
(k 7 14 0x27ca7256ab13a8a91756a36c92369aac48dacc56a4432892cc44bc8539568978d8d542ae4709479c91e42a94496622c6828c88f2ae73130ab5c8918d859ce44ba2f41494a7568e14291ed309f24d4721c90a5698a9d5a3851b429472448bab51ecd0a5334ae2452e3251347d0f1c32f4392147466c3c70a3b2f5382f9398e99b7724266d3c8ea72871a299c4e8ea3)
(k 8 14 0xd336446d767f16215a5f549b34f1a634d5a2ed971f089b6d965d9662635151c3c5da262949895ae117659ac61e8f25e958a3a7843aae9bcbc5dd4cdb92890a8d5d17325458a33653254c51a5f47999414bc5ca8cd515b3313a335921f4b96cc945c94f56851d4e4a8b19a699926ca32998f82eb54ad1768f0f2cb0259e470a759634d5a325aa47914364791c29d658c96a8b1479f4175aa2048d65a2c669a66ca662e9f1561968d97c9c9fe9e4e455ab67e5ccd31a6ab1b3379789bb2c9bab53e2751e4948593f2f13a69c5c4f8ad334b9648bb5297c2b93f8baa634e8f4f132318a52b4994f987274f649a6c9b8d3978999c8c992a1e1ea7)))))
(br 142
(br 103
(br 81
(k 7 11 0x32464a24969678f85ab860e484914cc90ad68f8112645a424665a25525233394b52238438922c952464a662ad120e41d51a9868c1e765465e244cda3c4c58a322c4992cc93926b5708d120ee1398d116ab13e9394547d22c9924264a9d0e264a712715489e42448b64846d45a224562a5)
(k 8 14 0x791269114e59b848acc44c9231911653c8426549495a2988998c84c8f4355a2552ca6d15a4ceea26495369e445a16721b491122a71c298d3d414ce5a5049913263526d18a89712a56b446aa2b414cc8d996a790abcb0942a095951c56a174112749688ad2c662284891cc6a926b99088dce5490759cab49a9b641d267b1262568e8527249999a3a65c227c389570712a48b2cbaa4a1c672998cad470a6264947a4887a69212665e4fd319285ad24c914f2114e38c660e384a097f214c636cd15e538a746cf62d5074950a295310c2c9284d156849a8ee11c2c9272d12725ac6532c7))
(br 106
(k 8 14 0x9121e97b4c4d956c12769f8fe8f9191695049f4f2425a9fc99c7e2e28ce116a60c861e97127464ea22c975894a1b44d5170f29f270fb1f2324964edb24f3b14b295a23853292cbd0e29296d1d3b1b6658918391951c7c1f4cb28e8ea9a772713290cbd56283211a33b28eab22a90d4c51d19459b70f1561f5b71f28e56cbd26af1222448bb2443d0e46e2ec19c848b2493b06822d44cc7d27287178c94312b174bc9ec9e42bf27e9794347c4ccbd0e47d2e196e146448c349ad0c99cbc8cc7e8e48445aec3cad60e0919c8b190aec8cad62e9f)
(br 133
(k 7 11 0x34c7f47c2d5b70f1c25e94d50e3e3fb1c58460935648b558d0c66993258791b3f94349e7ea7087d0d5a25ca729f1765858c5c4bc7e4a9f2c26497747d171b2a0c9c6ca834f929172e48ba7ec9294db10e8bac686324b149c6ccfe36bf)
(br 100
(k 8 13 0xbb21e4ca4aa31a2ab176518bb47e2e4951787a5c6c93251c43c9451a2c998787d123251468b2663e196bb8ba7c4ed3e52cab978d99f821cb655cbd3f938d92b497b062e26c9f0c143d1c60a4b170bb3d93e49cbe1ea71223e88b264854389f2157629c8fa1e60d3b9386797a1c43a5e7322e916084ca4f2f1169dd0d1b6689951afc9294a4bc4fd6d1f4cca1a5f476c8a32b48bcd5454944c9a295132a51829289f3e93285448991c34f13f33494d1b296325ed923745106c3ce453cb6f24ec97dd52d17ec146e2ac7)
(br 112
(k 8 12 0xa310317106519ec28e1e2ce3e3fa4c5092f518b94c89b2aca3a5ea383a1c22d625251a28ca119a9936c6596b4ccbd0e1972711219d332f25e2e8c519e8e2866b0755899116a9c3ca6c7c9f8b52668e9d86d55c1d26af15e3d90f36d0e3051f43d2618307559691973f47c7f43e2e9724e8b9174ee0e4ed27578add0c60a731720e41d39a3a2e93879073f849c1c8bce67e1fc3da2e8130e50e9655b6c5195a50d0e4ad33351365d9574797a9c22e1e51e3e978b14862e2d4cd1395aa160e14ecd2d55a31c9c96b4719a3ccd466a053213950e9e3bc3c9cc1c83cbd469f)
(br 109
(k 8 14 0x4649109f38c852514a4d5439889dd0e42ad12298c6c98a4228f6b0e2795557a4c50252a8c4d52f47e8e3b87d9391911aa32428b939a6a6d8e23457a4c33aad7e2fc519368b147251467d4390f2bc87a2f3122e9fd04b4c652ec129e5588712aa1c7c49cbc5194155c9d5e13caf1470f4b907146af24f3f2a257cbd4ed125e518913b8c19394332cad5f8b54852e41caf28d4e244794fac43e90e1f52e4f927578cb4bd4e5454968843abc49b1c9f29e7225c5cb1c9f29e62a1)
(k 8 14 0x26c931427f2d70f11651c7c26e432f1398393948415d164dc3c536971f16b2fa395b4ec9caa2a094390d1c35cbd0e272a31a24d68290c1c51c9c5ccbd56af0bb21ea33d8a0b6450c8519438a11428cad457d0450c5c5ca329949b1c2b4994986ca650e28d56bf1369d9594853b090d0e1e50e5f474389b29445976878b8c12642a9b3352346c96a9b22e83c652626cb555a9c488990f2a34c572262a0ab443a8c25a8e99147076c8b12d463a0ea32a2a3a663228c28cf2b128451ae6429f)))))))
(br 134
(k 8 13 0x11ba3b1c27e430727e32e563568ecf2428d91b63a0e33cab9394f4b48389963d1c579465fc9db73b11b53465a659e46c57b052641ccb2653e33547132cb305564c44b54647d154cb8483a8f1918e4e55ec16d9192948aa2696b85ab3519a508af2658241c9cabca758939688a0a2628d4ac91464e48f98ac45495ed1678c733c3cd743e98ea4a433319e578c9534fa1f6674114643d1e57b442a66a53455d148acd6b22a49fa48a3b3c63a7cafa0a642a59628f872434b6d93b2c70f3d84dc3c994f9214b556a770860c4c36e43274ec5593ee16acbc6693f51c2d9572f538b1282a9236cd19293a959e27c6096c50dc229563d1d2cd31c31f12f2725e4bcc1a592f47638992623264e9123298a957f0b)
(br 138
(br 133
(k 7 11 0x2f4c95046a8c797a7f3b26a6a992a0d14988c9a0d3c609ab591824f8c94ad9e1472f0bd5196b4309953b061e32c265924f8c195cbd8ee11923268228c2ea9cd119f4113e5faf6622d4c126ec770a445390f6d8ad28d9e2fd5614f433051b21e8ba9f2564b346493e29c4c54ec9262bd879374c49f1557094364cbd8e9b)
(br 139
(k 8 13 0xad11adb272a4943a0b54265a66c89f24d52bd13e2658ec925e9a9aa5558226a64b2c64b066250d3127ba927b892aa4bd7769b08992369318e8f26a648c76d926a71aa9f9c9394d467a4c4cb2490a7e8231c851768f21e4390f4b89747b045e97653d3e5094f53b2c4f955a18db8fa7a99acb84a099213ebd06ec9989894b42edb73919341133a18b58fd65c2912625d6b223db62459e282ad2369913253b0592cd25e9993310faccbe86324db9b94f24cdb25f599e8c9484db20e4cd6572304db0ba6daf45398ec9988db3259a9b)
(br 154
(k 7 12 0x41d21324359564ecab3da361567d192a76590f21e53cbc3e94f7521e5d2368794f97ce5462bd3b2ad824e4cb20e9f20f411828393fa5ab75315e3d92b438cb4ad3f2f19e4b94e47d5eab19f3b4cb846787d2d6b22d68a9d93b8990725c3c9469f7089941c55a5c97cdd5ed52c6568e143c70d04fa1d425d46e112ec15a9779991318ec9272c118e8795e41d1f50d3ee14c897d0c7d4c54edb)
(k 8 15 0x993445457adb15e2bd0eab9314ad8e2ae0e0f49ca1e8720eab2e9554ad3d13f310b94cd445d93f214090f26457aa2912ec3c94e4ca7c9991b28d6a2bd322bd4f396d8812f457b6c838c732caac1e9eae9f43e8c153ccc95af29e8b908163aa4639b7995c6aa9915655532b5acb846394e10e4cb1c31d329f2869895983a9dc244d511c36d4953167b244ccd19c8b9909514e483a04515325ad65c2d52a257a86324d354498d0d9e173436a8cb26e9c8c913f892ef4397b1c4fd4f64ac636eab071376d907a990736caad665eaf13241ec624c57b6d599c8a94e592cf70d045c9a233592485396a84fcbc479374653f0720e55abc89a864be0e50d2b20f39a791b9fb3dc24948f27c9ca42a59415f9314f5572f12fa08bf31d3e2fcc757cdc4895e679315fcfdb73b))))
(br 140
(br 133
(k 6 9 0x12b5454111eb114e5a9375192d60b844d487a2f25aca8ab928e7084fa664a33e3627cab6590f60b349ba8e8d864a4451e2e53a948b98e9b6593529c55afca6a3d833117e6a89f9b917a3a7f3b)
(br 154
(k 8 12 0x2730747d574fc55d9eab2ee6097743d574dd46304ab4e533530cf658b12729f272af518872ad822bca1a1c8f95e932ac9f4cd1c3353e41d5e9fcec5d89f3d8bd38913384cd658e1608cd272e1324bd4cc5c2c4e24dd1b3d857ac596282cd162a90af9c93eb54c93b2630f2da98a7657d1d1f25a57cdd464fc87abcbf60b6c5e53e6285ab3c3c8a35aa7dc225c9f17f393257228aa912e2e53eb528a9d528b91165ab8483ced5ed5)
(k 8 15 0x2569cb3c41db64e59f4d060abe8f3d23e2d53967d14a093e589925054a515725149f709473259a27d3f09f5ea144f85dc4d7a8f928b129a13ea952b3c5294e27d62e11c24f8a6cc552bd22629b4554b25964c4aea7ae124e6392753af44ab2582272e12671327260c9ca09a627e0e2450f32597452821833970939589275ecf48999a4e64f4d1224f90f5e95b64c953227c4b90f2713ee113e387123852e27c8fa3d15ab1713f4ca0e27d3f264c15e9253059227cbf6a8cf27c27d5e49c9c9a3471ab3f67d348b88dd1d9e41d5f3d20e478cf4fa7f457089ca649ca8c67a3c93932bf13951e4eaf28a969252fe6e9f20e27e9a33cbfa2cfdb73b)))
(br 154
(k 7 12 0x17518e69ce467c6c499174b9075388fa1e932ad5ec10af6084e8bcaa46a9f326ea22e9a2c672cb152283174b88b2d53e24c43a2d5e0b37922e97d0c97cc54ead20e3f9754f8a7d1e1e24c9f579755059e4dc9f13f439795556c4fc4ca7d0e72a3139565555cb2220e57e746791f33e8e9be04459a6f2d5)
(k 8 18 0x14956cbe8d59bd1cbfccca1a0e4cd37659779c89f6ad54b5cb4bea6e50eb7452d2aa8b9ac4d5a38ad306a65a6e33d143a290fa691b28f43968a731e7a33cc79594d93c2c659760934bd3c55a3e0e30441a3e8f27a4f68f4f6394531c65c5d3e1669528e9cad4a3926d51ab45678d525449ad44ad346acb421cb5a4e8e6dd555f411336297351eea4e5755a90f6a8812d4c50b4bca725d11f8b9393e97951e867508553a668d15ed516923db142917608af6ae544f96a9994b858d52e775a38c1356f35921e2150f5390f3553e57dc44f96a57d06aa2b4a3a7c6894f53d0c638d54fcde5a27cc9505332ea6ab4458ad69a23c6798ed11624ead42359683a9e8b2f26e2d44b9a7434ad9e4bcc1638c729e5a28ecf49e9a45c569aacf19eaf9e8ad4be8b3b)))))))))))⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem bundle1 :
    ClosedState 0 238 (0x200000000000000000000000000000004000000000000000000000000001, 0x13ffc48000000000000000000000000000) :=
  (br 130
(br 116
(br 108
(br 135
(k 8 14 0x26c45926bb10e4c857ccd26b31362352256622b08ace048edc55217493226811368d508914453acf19e6996130492a66a1142998685c913b5a2c4f9432524a85d3c3ea6489cce56132d326c40952bb172b39f8b91d7112bb6127a858c18ed6469ce62eb711e4c8b926434a2d3a57473a2c69a7e9f13f17292c8aa494a9a48e732b3e849c5c2462e812a48e8e748a2d1a4ac49ce52ab12bab489b07aeba4913ac93325281b89815756934aaed247592739588aada55911b39608aeca453dd73d889a55742a8fad7302e7226cfa8af435d664999635da61d6bd2b29cc5c59cfd4e273172f494cacfa23c6baf492aba4ecfc8884794a72536d635e4a4a69f2b26e9c8b334e7b17458b71025bb4c88b2d32a5)
(br 156
(k 8 12 0x35c5eafca49a39fc8c5f846cdd2f5bcac5b95230c47acd4e305514fc9c28742286e26851b0ff81589376056551e82137618935eabc6294258a9c284ee5994145adc8691e9f75c5c55917474a8964bb5b8b116252b3c46916b719e48b1da65bc8697a7d167250a5a38d3b2c5c49a7e8b6bc4cac92651d7a2a4bd5b8bd5289f0fb411268b13e61c5dae4345492ab1295a61870d1a717524a0a2f2b678a12e44885d50b3cac982bd14246add8f0721a618a54d492c342ea1a57e568b23a9db1c8eaa6364d48b31cab08f99ace2e13ebb2569b21aa326695ace4e142598c75491667282a896459b5c6394a285519aa4626e7)
(br 138
(k 7 11 0x2842e942b3142839d69f18248c915889a95542951ce41d8e598e74a8a93089126a9561ccc27e0e73a9c618739d6a12c53e163494a85656f711ceb1549f439d8e2474241e222dec2991ae4f6d253c939d73db08ab4d6b22ace71ae4fac461a8665a869317)
(br 153
(k 7 12 0x49c5baf489aa475c5cc728e44c93738cf858cf8391730c937591f0a367c2c69c1c3bbac9628ca51037114a2fdd711226619d74117ec12ccac2cd6e2dca0b3e164fca726eaf75847d572b283174fdcf1d26e112c38f8af9389b296160eed38990d14567aa45eb1e0e2dd3f2bdd6bb18615ec32fdd6186bf858bb30ca583861257072568ec2d9e2849a8a55daa45d93561a548ba2289acdce91)
(br 147
(k 8 16 0x4ec449aca44d64a4d7424a543c892988d64d29a59a8c39ed84c88c1948bd4ac9292b60e8495e46b235d1717269929645599f9474ebac4fa9b0739e224650d2234d26e53e27354f6c239ccf25222ea5b0b22acd9c2f51731cfa5cab2b70a36bcee835d25255547536224a7224a54db092528e8dc5cb1d4e838d2ba494b123b5912b929598be85825555953722555594d475d36222234d34b3516683cf6c22cc9d31ca98b9b7cac759a7472a6639729f0fa1f57263aec4098f1da0da48c89f4ad1d6184c94f694a45098253d6722204a3a0ea713b1a60eafab2c313e48a66c22a45e89f31da67d22659a649a94ac3a0d144897613a61baca3c2ce70c375cfd354f8619330d1ae53cd52a30c48a64a75989939c6b9330b1764fbad7b51)
(br 141
(k 8 15 0x34c85a2e42d6642cb345f02731699a9bd1e943c69114d6ea22e8132abacd4e64d51730dbc50dce2ce16839255062f4b2a2638c74eea6544b39f93d8b94117a235728114323a4a14899d645cc722f6f6bd1c9a935b18c31f541a2981546764954130e165253b4fe0e41d2589aec409662e33d2c6d22f4e75c44688ba2ac485a869241c529531717e67d4c9bcfe831d0a1618c34594f2ad024d5076391317f0b598c74d52a29c85d2519549691d66bd246bcd62e9128e58e2e52ca2aec5f98a54aaca0a269328252a6dce30dd632649d05170bf49b0e0f2b)
(k 7 12 0x2831329295d3c505ae8e886ab2b089f53d72b795c5c2c32b5b92b8bcbc89a328e8a7ade573714d506570724651e564a4aecae0e265239790d52461cae6f452868994b91895ade6e5055d2be5e27cbd13ec38394323b0b13ea1cac92987235f96f56c59cf459dfc4fdc442a831d51e2f3f)))))))
(br 138
(br 76
(k 7 13 0xd512743ca8cddb641d0fa485f9669d46c5656f4f4cc4fb0e56324af9a8b4ac355564b0cd426d9262d262eeb2928b88596633ade568e84eadd0b163174f8b754511569112048bb844453ab713aa2a5227692b187b4c64861cee0e2b51d75a1e34c525d6738cc246668997c56adc55a84fe29ca91ce916288d964c910a5499c38a36914993d1b5592571920470a4470903610b2948b9a4c453ac7)
(br 62
(k 8 14 0xa3292489a6759133acaf998bf53a744e94e24ca36988f7595eb91b6659277394e41d86275136989d28aa79872b4d5d630d5e9f12e5893a14e7713a9f758d327d5f170915d8c375853a66db102a788199cad174e8b713ad30779a8674ce56bb5886bcd46b9872b20eaf3ad42951220c2672452a13f312926104fade8aa498139e523ae62811316a89f409c42fa1e914e88bcc4811b6915c89f43c95a52a4b9c55a724d8cf5191b5dc1c3f94eeb50b1c2ecab988bb488ab508e715e20cc467a848a27c875643d8e74f957312673970820cc49115675a851a4c49113ae7292a1408d31974546469977311d73917675d2562a9)
(br 97
(k 7 10 0x2b457a769111e24e5635d5924e6a9516e67a7c44d5a12e778b9174f861216b14ab4c5c95a4bd662bd274a9354ac57cbc5ca6b274f89f11e4fa5c559539babe2eeb2e2ae88d9a8739de2e2bce7599071af7122f5d0ca6d91b354f8891ce730b12b68a652a29c89357c6c24db68f4ab045c9664444d9b55a39d7d4ed222b4913051a4c4c914ec14a89a89b5d91b6789749c1c95b9c47bad42c7)
(br 139
(br 83
(k 6 9 0x1ae8e91d35cfe2e4d587b4c1056623caf629115b8b727d96eb1ae35c4ec1efa36c4e95ad72f8d72b5079d8cb50a1ec719643eb235e7239e62c1)
(k 8 12 0xb725c4db5c98b9c54b2c9984ab6d82af20e5989b48c70acd3a4cd8a2cc8fb6d0749b1c579666589d4d89b2744dd0d1f6d949858a4ae4af83816662a4a75aed3095578952852e5a5812d2acd542c93b4092b310cb6998b494e85ba744f92aaf2923172a973c8af31d0a2cc592b49f54bac598a18d89b35d3a256db166d741c6789d6dc3d5e1b45c89f598955889f55a742caa45989d998c949abdd626c8d0f22c8e12de1e6b8d74fa749521e6b89d4fac5a635c6d963651b75521e2bd265bcff5908f3f8db41d2639d63390936dd8582452662bc932669b16ecb26649aad8e26cb10b685ab46b949878b156a7470aa4569529569869c3c4b96e5f1567f0b14ea3c4e93552666a98db49abdd661))
(k 8 14 0xcb34ceb1a675cd4699d7491cf3f26e939375f89b6791f4dd1e44dce234eb26d6edb24e5b8912bdceb313636d5e32dd62bda6950bf758e76a49239c7b13aab2f867a0436d3a7b24e1e1029d136955b8cf17649bac559270750b1c5b90f5789d7589120448ab470972465229d16ea1638ceb847598f311d658d24a1548cf18a24d5e2053ac7162d34a984699272dc99a6ebf0634ee861fd4642e4646e66bb20e93a3ed36d8911b6699d6951d69f9a9311a65dd2475977351a69893639db73f548d724eeb39c758cf9fc3d6635c9129e2ae6e35e3627e4eeb23636cbe24ca39d943071c267c3d8ea7)))))
(br 135
(br 96
(k 8 12 0x4c54d2a64fd2bb492b98a5345192448db498e762ce4535b7510c95d98a214e7234c92f6d22b2dba88c52c442ab351136759595cda48b2527636ea24acb12572942e8a2c4c59c88fcc48dcf498d446d8db54e161fe5232d634516e5892962ce69e39cdb2b35192a2c515ae2c56628aeb35ca8b4e1a35d8e494d327b510e75dd14759a7399fa9c8ea4a274b116ea79e93da3869cf54d998b72c5471cec512653cce7317)
(br 156
(k 8 14 0x314868a12576b459319985ba864a14ad753aec4a8a12f462a54aa1c4a136abc5399e284e15d8c575a8ca895ad314216ee1ae9313868ac70bd92a2e4f549998a1639496992918e69ccd26142af44863a84709422ceba8b26250ccc26ca550c957622434cc4e12854e8519e29c43926539845d8cfa389399d95c233cbb2673d0d5b8b16624cc57a3692916bb176a7508bb28e99abc8da1a1f68ad358aa436d1692829b6c57a4e6634c57a2e6113e7d17669a2d9e1ab71324e1176529a58a184699f469a2d6213ed34dc69a2e870a63bacd4e91)
(br 162
(k 8 13 0x4aca922694a8464a4454ac4a3d84858e742e56295138fa524aca4d4d4320f23b5a2c599524890d524b34e8a912e5ba75b6256cf6587d275cf330bd739aea730e29d294592b2a28b21a9929d3a2930b2bb3d51d52eb14a265725692b2c4a49b76b196a4d3c586baa79f486ccc70a6470a9d3a256e123f711479fac44adc244ee35909d709634927ea4cc552594ae9625cc7c95a1a99cec5487b265634948b4c6d84caa491498699314f55248ccc8b67869d74a79c28b264176930a65da6dc259663334e8cf13167b4d4ec7)
(k 8 13 0x1131b55913386d3463a5e4ce1b4922e529874891753ee21b4a558cf46291323a81b88c548963250eb5c93f4adaa2568bdbc45e762c6937d24a6db553a31433e669d63cc42fc93a7c24ace5224cdb292b39e9294444fa4e44d172b1c289cfc5669a94a930d24a538e745acd76257111c34912788c9488a7658ca46d93b2c62e16f3b59cf5a64cc7093388d345cc944d973292c293cf58e303250ebc0cf434e4a3ae7b590915c8bcc95c275d25535d1d6699254c52716e5fbac92a62bb26293b4db6564a5598d4ac45d88faee92e10e2a514359868eb1762be7a25662db0a64c8cf53acc6a9665fc352351))))
(br 141
(br 96
(k 8 15 0xd71ae70cd4ca8d7b68d75cca4449c2658b6a2e528c9291d6a79ad845d98622daf4111730c8b92b45a769125f6d0a740ae67a4cd6322e35e9fb116262d563a116b13241b5c25c85435edabd9a8bb4ec70a168b21658c5c6d926c3a08859931d1929113ab992da46998a127715a4a1d9462d84a3d063a29cb12ba58ea4149cf1d488bb4cc4992ac5708c515e73a4ca75cce44297a186db11f6da2dc218685b6c4acd4d4c352239cd71c294a1494d946ba86db5105f638a94ed7e31c6d9cebf2166b8d78fd748f9af4f0e75d8d7a8a5235e17414591f10e47c1cc714249b9d8635cc318655bac5eb9d4f45)
(br 84
(k 8 12 0x13511333cac429271d24a42a4483ab41eaea2fe562fd222755aeb23a4952222f3d70ae224c39f262fa4b2b2b682c71b65253d998db53a4a204a53269da4a6d27673a269d276595c240a1682bb113698e141cd310eeb958d324a75d25194890b28e6da17411a9a0c9c5c9c33b1b7135dd746da0e41d6b3e85cb9e6639d4e4cc49936e70c2b2b6ccba093317248b6ca0a7b07639334ac70ab5d632c9919e7d2768ea9da74520e538db41c73b14a0a4ca7638e122c48ccc86a6f4129c70861a0b6c639cf075d8450afa0a1c499c5a739)
(br 78
(k 7 12 0x2e45592559afc898931ceb9959ae38511648e146522c70c750cb39386dd05c239cc79d90789aec759274652548887295ae2266d5db4c709ae2add65c5a636c9992635d6229d4abb1b6d3868db2ed67511aea1a4e709272d68b13649d053329e1a386565986d966bf7586bc64739695257259b8470c9d8e256529f459a646da9da745)
(k 8 13 0xa0ab4a70faa110261907a0af43c9025c8e750c3470cacb3142898a129e0e24dcec708b858a3b1d4eeb11f52853a04e15c8c356b4c296a241cd7136e7509c22bca3758bd24ea12e2711424ab858e385a64a4738e1499292854ec724ea8933285c236e2657551504a183889384a173aec678455694ad342ce4568c34ce7a1ce3222cc39a892cdd0b869664d50d254b3698bf17eb3758b324c61966a712ab10b362b4c23c8ea9d336d8db4a8e786966bb19223225b28939e86962b1e72384c3186a7217331873518645cac2c5cf0d2cc4da7ac721624cbe526a29db4e8a91))))
(br 105
(k 8 12 0x4bc8babaa922ec120f512164a4a9ae93b4a582446a33f18e63d2341d4e51ca95891394ce49d93f9493f9e923a3d1489a5651e2e31f6921b4585894ce55145d07578b328e4fea29d8885fac4a3a7aa745c488a9b489da2aa30b9d92b176db256b710d2e6d25189f2743e976a9a293d4d4a7cc454d646dd45230b28260aa22ecada2c4e3f2713a4e64651e564bc4b8ee47e4ea3b3c33c55aed521b6bb4e982b719e2453ac7898eb44c89d74899524894156a74658ab435b615ecf89ce4759b6c18b93f45c59cec97b2ca8d261643454abc559771f444429262ee3e88efc528a94e75249149575522827da2982152939cd9c8898256a724e576b70bb86d460f33)
(br 147
(k 8 13 0x384a714e8b14ea309f3b89f65844a2c44902a75e8a723d42c1112538bd5d8a19c8a74a582851124ed0d9c90d44485a86a2912568b9414f6d24f499a5311cc899c5cc255d1148877214cb2858254cdb17e65c36a24ac609970da2a745d8588c4189de762759d658db32d0a4c57a4fd42a909127d8a4f54e11f331b70747c99b9c65c5c9496621d77132267393347eea4ece7b4b053a1bd629179e9133ad3b6927a8c91f2ee835d548e70c33ca7e41d16bb0a1839cecf13e35e2e48d3b83a9e722eccf20f3d283292a6838cb8991373a768ac7)
(br 162
(k 7 10 0x1c2bb22c5d94e5d4aa18641caabb9f870b1cf242d16852b6949078c9374bca3b1e2635d2b29e53b1ca7afe469d18e9d88c963076188ec2caeca5164fd0b23a94c1d4ec114295941978a72758e4ccbb267198391d4ac45c8d7ea9)
(k 8 12 0x9ecaca3ca52f1668ca8651e273f22e64997256e157c8bc658e4657f3322e9790718e9d26279998af45c8598a77256bd17685a167e2fc89933466573faeaa46295d929862d31748d075385ec2cb290b4293d5eda4429299d9425657b5d9f92b41c63c5cc3262a713d8395f30c4ea9e2f692564dd072292b23e2e6194753d7666c12526d9114bc8697f23167139f8bf998d722650cfc5fa0f336092320f4b2473348d4483976474b9948892558a47531588a12254e284af26e8389563b1461a26bb12644d072a8a13692f41f1b2913e15b3d183338b93f35e46a73c8b3246bb1078b98ec526e4393791a0ea722e2cd26b1488bf12683917609713cccc97d6c45d82634f29fd1c314c12c62e45e5683cf5524ac95a46bb2be59ca199a8e27b3727f4791a0ea7246a1ca50b39))))))))
(br 117
(br 76
(br 108
(br 149
(k 8 14 0xa50c393d848ad5493a7e436674d35286915b0b033518a497225151526a91b08b35562218ab0c951d24f3528745608e350d6422eba436b227d82445624d4812bac1222b1d488b13a7d2228108b88ac4e24cd3fc88b730cb321e9fa7ec25748150ca44fa2a2dcc2083a9167912ea2f6b2669c62246c5eb8d0d488b713f456087d16e59e44ba935a299a71588c125466c3543391924e44fd85914894226c66cd52358d24276ba27d521cd7a4e66a2a4bd0b3408472227ca528a8b926bd30ec222c9d44854c6e9341)
(br 134
(k 7 12 0x11b116d0ce441f22ac95b24cb19ca44879254a466ce722a10828e85b99cd727e8a2da4194b04a291ba48ab5765230d1728ab722eab9cd8435c65ac44fb0cbd3e83d27287866b216e3bb5c94a469f66899a9e9f24e2de46d7a2827e943f95e4e41b8d1af751334fd14228eacd8e92513e53b0cab0babd48d441de4e2dc459d49124e9fa395157438cfdae0a6c5c9d1b48eaa4d44fb527d1869156448b367311)
(k 8 15 0x10f4bc92d0c87cdc4d97f1308b94951a1929899294e64a5848b19792d44c19b824ca494b8d1b204949c7431a922afa3c90f97c945f9af1310f6090fa8cdea6bd12258a8217f1b24a9bc3d661ce87c944896307139c0939a8a83375ed24504fe488a738eba4dd4b26e89ce6ea474a5102a7429273268a2ba2764f0721e55d2f918c393c953e14e8d95193c948da1f3725f13598712729120eb126f4154cfc46e724e666167272174917a60943392929ca8f4192961272a2d6462d246bd066e25f410b7ae8b75e92a54ce6271712f878a72726bc5c3499a9f2a43491b2ad2243d4ab3928c9166bf45c4e5662952a8bb5ca8c3e265245fd454714f552a30f2a2a4b5e6f35)))
(br 148
(br 84
(k 6 8 0x325450d69f18a35935326f20d71d8cb043147d1e89792e5612cb78e84b0fab748d3eb11c64dc5b92659958c72be3a38c3eadc42a0447b6d3f41)
(k 8 15 0x3244b966b11724757a2e5b66117a1b5922850d5889f44464accdb8a9e44458e2c4889433f4f873a04a1127116d9512c4792233f86b34358cd4e68241ccd4550246c9594f3928695c5622324cd445428526a2375da089f4347395da0cae3236c816492743c2fcfa4799586e7c27d7e649196399ca3dac5994a8107dae99f9aa1ab589f40b3427e1a27db659d4427cb395c56220fb2b0fb0d2324be56b358a7486aa21952b326ba14259d7487af4aecd45e92bae866b21433f16e55b6c4593a40cac2153e87c359a49cc52f46d942498d791d744dc50a7ebb9526a3691351d2baed644fb34d21d473a565989d319134ae668cd744e91a19d0b0d05b0f4ea39cca42a04a595f355c8c72cca8cfc2f6a242c89b4c3466cae3a27d1d1b65ea6b131b7190bf466ba61a665576257742a0cae8ac1))
(br 136
(k 8 14 0x1395e4a896c8722e4fa74a8979609790c89f24495b04b6598852a29121a95b348ca8e31d9259656c1499132e727283172b45f8ab29d3e8bd1c9aa9219ca529c9facc63a1a59afeba1ac33acca71b6bf60cac4ad3ec94eccc4f917326668d89f8788ba751b43d9a3350fa888b0ea309e41c8c7434ea30a143a8c2919cb8c1c62ae7e9f2728b6686d1a58222c8b97a5b21c89a66b34885f8cd3e8cb8691e9f1c68b256a8acd3ab12665e89f13a6b1a6599a92f17b07a18b6da4a1b536114fc2ce42f4a9d86d246e72acd54a18fe30da62cd1b4dd265715)
(br 140
(k 8 13 0xd733464b0464cfc6bc6c4edae4fe3a2a593452825489347582244a99c8d78586392a2ce4e89ce4979ce1ce933f8e75fcacc9adb144fd9a27d2b4e91d14a4d5c29d408cd4e4a299a9da087542c9c992c513e9d4890b18a3a89549ce444926c914e738af49cac6290db2c75822449ca7d1d1272b58ccc2749fcaeba3251d6692b4768a10ae10a554d04b118a58a4672e314e7395e32581525663350b6d8912746bd948ed261b5115aa48912bd9234caf54463cdc59cbc6db9e722bae118693d844fac65715)
(br 100
(k 6 10 0x2744566b5909f9ad44498e1b094348942a88c724e664d49118e57a85518a85fa44a962ce48399a9586ac552215f155088b2449d13b3313b0b315c2272e3316c24550718a4ec96a349)
(br 96
(k 7 13 0x13a4958b4742c62a564ae8a9ad648ed44bca1a45ece65893a0e95d9463a0e959d495a255125e83a56939990d4ac9596c6916517f333bd5c89a5e95a4c93a2e95b3231cb3ae83d19552e71cecb08a1566918e399d6ba4a8c786a858a4ac44d4d99e44a2de48958ce4898bf9588bc4d074ad2623a95a4c8ea573b16e59952e732d8a44c499ce5ed1c27dce5eb5c44c7616127915e449a256341)
(k 8 13 0xbcd44b0d0487d644fdc643d8a99aa3492ca3352b2bab1a495d2c682a91a65f843d259a4344fd26a2912a246e9244cad22e86d1c38ca1cceba46d9b2ba09172368bd1c54cac436a30f9aa7497a4e51ca8c761a27d1da1856a766e5846397ee34ce574528a2575daa94743e6a4d6a241c4ecaeb22274733355a0c54595c66299d8a9154dc54a148259493152a731495c54b218a92913a9abac728e62b6c54a2a57cd6f22451526a48b16c22bc53b5acd15e95c543f94e85508a3d9492de55127ea3a9c54ac48bccc59b1693392564cd0d187454e8af5644fd062a18f330c770b8cb29372c68e314d3998d371a4450ab61de8e999c6cd0c7215a626ec72ce362f48557c5672b9)))))))
(br 69
(br 108
(br 135
(k 8 14 0x455249aa92889848691e315698d8b923d8230cbda8ce48396292aa492a229711e2cdae64a724842354b3930921495524a52f8d07b27e9e9288f61a2e2c51108b8d0c8e32e447a945ee34c263459d44e62c51113e732c2589074ae238db79549087f35cae4a58aaf9262c59916751658c32dd1e294bd8382bae45f5f45ba4e235d11e5b92b888b7548b729483c452e9d1825cb4216f8b17a52e84822f45bcad13af8b72f60e4a483c863a2a69285)
(br 159
(k 7 13 0x13ebd1866722e578c383c443889f24eeaa28a713e4524eba44ca0c7494a8f2b32485a469f668c917264dd45c94b5d0e2cd26e86ac6721268bb348b9275d252a0d14c22864b20e9f32552b72ea2dc61c1eba4dcab1565cd7672c10c36491345e7242eba44cc22dd13668b754a3c44c61a47375b9230b746ebe8e9145f5257e4ac9f28f136b8c3738c317c50d4e3f23c5bafc71a7e0e85)
(k 8 13 0x50d4748c27d436b9cf2b23a50c4fd068e1d66e27d5f5be57071923266f1717e54e8e2a6aba7861242ab35c8ea1a95ade6e16f371215b986bf8393757ca9a56cb8be28e92bf05530952af2aa8f7394152491926af23e2f1b16ea385fd5e5654e264ad4935c91a261fca7e5e56b79b8bf4dc5ec4c5bcadce30469b0ca7ac449a8e504c3a1c844f9272b1cf491ae489434ad3ebd838718bf4f2dea79fc6b99232cb72a9532a491d1d65baabca9a569f0c98c8b36296e8f8bce45b9920ce6b9927faf8c935ce71af0728e738c383e5c7397c83d257e35c8cc5c9db1e51d7f074f8e735c4fc5d1e1ae95cdc6097557d6f17272e716e4fc1e9f45)))
(br 113
(k 8 17 0x1391fc69cfc8f1966988523d569f13e47a5c2b491aa9212bc4fcfe8e2c63a2acc318a4fd1e730718686a2e435bd2a8daa28a763453a5d5d10f45097589b44df1a16264e346d14f459c8a7b78ad4b9e64232426d7250c846497345428b124c64883abd263250f4715e43c8c208bda498b1717a62c2d521972113ec90d54bcc45cc453a1925cce470992a92235d48c3c90842d1d0e215114f8bd858916184fa167e17a55aa491ae4b19bafc386363252b9089f24488b24a19c8cb29e56b2470a868ac7)
(br 148
(br 84
(k 7 13 0x2752328cd31624517c92d24868d69324e6987122885a487f49c741f56e28d7e479662fcb38e853b9e564b1315b921296561fcbf8e8a72de725921e93a8632c899464991ca0e64939ecaf8385fc34539270720f2b9c9394fe4a9f1aa9cad65264a485399ba7e2764ec9)
(k 8 14 0x7524c4f90b1e91d27ce69399a810e74464e27ce61a59a9d136858b34653a49a141e9699ca4e36d9a1ac8f428a327c25af4c32aefa28cbe2bc753c886a7d26890e2a09818890f49c93d758244495c6d9a2248892685112cd9c9392bac1a292743c1e57a88a9224d5f0721e57cdcd98c257cae42b913e3990d9392bae94543537222a39d424dab1d107c0aba4bcac93a7e422430f17e9f0c25f92f2b4e89f4459a1843ab04a789641d3e7926e83b3672b10e258849a2582162ae9872b90838a428924d0a4fc59a4d9a31c88d5c659ec4990b2b4eb245890f16444b5cc913e6b9e4959b642444a323d9a29cd71cf2b4e90b2250a1755d2ba27cc903c9c6b93e731ce83b3444a1582a1))
(br 88
(k 8 15 0x304958912de2e5ece46690d4ac5bb34a99c84b24e4239c9360d6c888ad26c8ec1cf241c66ce51d1272ce728e9e6320e31920e87c85124dd2764d4448c4fa6e9fc1d2b436425a453aa490ae493b26625449595b21a48b94d50d21a98dac27e0e8da2693d3c5fd749ba2644e0f179c8609a49cae45b99679256c98897913ea9222b92265ca6e86ce483d2683470daa29454e4449935d609192cd2b4e85797b3948931276a4b249154cf4504d22fcb3739261e57a50883c845faa6930b)
(br 133
(k 7 13 0x314ad18e9d21456b3493a448cab2474691467924289738d751d0f9d94135eae2257ac1242465311439dc85ae494a4a7f310a741242e1a3aaa50cc187ae4608fe2257e385258793123b192772156887a7483a32894f91948aa4609864c4ad20e9f90a849e8a12f662515578c8c3494a12f64253d3749463b54a8d0e92c9)
(br 98
(k 7 13 0x294cd10fad893a3c8444a7447946910932564ad64b24c43392339157593487313ccd3c849aad1247473cae32c10c1958919c85bcfc8f1c30fad891274279493093b2127ecd12657b068e2449d9eae44ae721eccd5c8db21c8baac49cc58229e59273710f28190a84465218e8bf43c9639c73ae32146495d04b248aa4708e21ec8f489494e84797f395494921e8bd6c49d4649d1e42c9)
(k 8 12 0x8dae431e22c908f9fa4ee1464709594667e5051b46531b4b04708bf64aa464d4453dc2326322a663452f22f4814493a31d423546910a3aa04a1d64686424894350ce495a1e145595bcc5724852527f2345c65a872724292c1ca2cadc239c69d9ccb246699973924695a1aa1b8491a562742a48d43b3997316092121b391a6709a4709e48d939334ea2153ab9888b32ace716e499cf6732cb092250ae42ce2e958cb93b848b9c245d7331139475824e5724749154c6460972a889196d791828722eb39cc467aa7)))))))
(br 97
(br 99
(k 7 11 0x348ea23cf29d13a9510738d1e22a90a755a4454a2229d2231b4ab246688f2ce2223d1564a44446664467a4ae5213ac91c75520f2b9087f23c95c6e2a5350746c95cbe8a13e479e44a54e85454919cae4af88527c91a3dc22142e4f3392f294c844793f155b9494c48dca457e0f218589f14e4ea3e4ea111e26f394654e23cb9a4c23e4e83a7e1fe6ea79996555e1623cb32329ba9e52c1)
(br 79
(br 131
(k 8 14 0x25ca32569a9214d64e55c9799a74444a18a9b24cd4329297909e46ca7249e525ce66c124266e167199b9990f16db243cbf21e55a86533f1c63668625cab99abc509b2266e10d238ae4468e2d92453a21eb924455b343890ad99f9113846c947213c8bcb649f9573308f0b11e49ca5821431557934709228788cccc9fa1f29609431773f27e86c9d0f6c8b9364e3183299c8d92666cb068a13ae1504912862a673162fefeaa8d99ca1e24ec6b245fabf5527f0f90899a4b7f24f5543c50ce61a50d296d892aaac99ad4445529649b24a4a76086cd6455b24e127e60ca5431d)
(k 8 13 0x2229d2b50b223231aa929235b8bf99c366828aadd6612e69dfc8ad5c52db24e6664e4a18aade5634c609aa8899c8ca17571b22ce3298a56b75390d464af99d1e2569cb649aa622be333313b1565c5c9ca6a59d3f1c685d0e4a4a4ad2aee3122bf988a1b64e38696f26aa4acad90cb3549acf8e133c54659d32fca75bca6570f24a8796e42d0f5990f0cf174790f6590f2bc2dc9acfa3ab2b6471d6c8b8892856e2755f150e34856f299585bc2c9f96f56db28aa532b09171c8d7f2f1b25f8d0b645697f3342d4e194859dc33a246cafe1a222651dc59ab4bf9891727e4eafc6d95a5d8919ca3aa78c8869728eb64609b22453b330cb4ec565727))
(br 94
(k 6 9 0x2145294f070ee958af83a8c8397e1f4b3878e31b2bf41d231120e4866a2bd269189729e22b114e518917390f4bae44452ea11424fc9510e858ff0f5392f2ac46d4e7f7390729d5ec1)
(br 74
(k 8 15 0x524e125719117578b18d8af428e13cce465a3641e722149aa7622d922e83935a18ad46e5641e331524e9f9b7ad8e34e68643e1a326321431556c73cce572111b9c8a76cab623caf99a16c123613abf978b79f92b9393d5248acc49fd0d0d8792b46dce4fc9ea570f0fe28d1b5fc9d2f13a8db9f3e33048afe7e7388f32c4eafe4e15c71c353187860cd4578af5d90f2fd923055b2183dac8d85bafe7e48535242bb5fe0e435071b2bf9391b49dce4e4d950c88d24a49b26dc1c60c345897f3187d443a92254521568cb4847713a9fa159214739324aca7264c85423253958857b2c2cd9252a3c64a1464a56a36c9174ac90a3c959ce7f1b30f1764d5b2af60cdc9c82cc854225cbf648cb588bb4bd0f1fc86abd831d)
(br 89
(k 8 12 0xafb646cafca1b9c8d8a724caed6dce364b15fcfc9a8a4afc4ba6eaf8d888b653b2b6e7252af13a52afe572f13a46d4e4b89d222979789d39c608bea79f84eb6448a9c973f9372444899d1e18b3913b1557c5c276a79f8d925c9ca22a73f89111153ce4ad478b11b3115fc9c4690e2742fd3a4792ed91b248c54fe10a971628f718d952616294a12e4b12429ab0446c454e59d3516e62cacb3a57311c695c35270f)
(k 8 12 0x1a511112b1292aca725853994a22a1112478899cb042796e4b8e34dc39e0e56d371f9392fa9e7e31488a36a73f907142671764bcdd1e122c529d21232c112147b644dd43155789130442982558b739d4252cfc8396e48a3c5c922bf0c183848b666eaf869dc50a4e1ac5f21e8f16e2ecd34791153cfe0e21caf1dc62a5307172a795848b9caf8a79fc1e8628c8d8b95b8972862e73a3c2854e45c5da851f3f085216a147c3c1dd7653abe6e14a43c7f4eae456b245ca457edb))))))
(br 83
(br 108
(k 8 15 0x172452b29d147371ae8ec848c8f68ec5c8e93323b372430f868934cc7b8b9dc46d1a8e91b50902a90a143e3ab3090942d79596126d2513b190972b9389b494a1cae1e4653913b258b83ed0d3324e0e9f23a4a87324d3e24cb3878999524989359adc4f926c1958a924c7725636304a2acc88a4e2ee70f69c89311242adc83a4a7b28e425d47b0aa8da1443c9502204a3a888705b5b90e8d0fe439ec3e88d1fcf29f88873254891024485439873449212cd03674cd82bd0f6438857392541d3e45c429ceb313ed313e3dc8f2e1431713f3f4d44f869a7e4b21be9170e69f166670bb4fb2c1ce427b13e2ee42853c8b349a949087f15e7b23ca39c92111eb32f4950f29f888b32f43d8ce9560ac40fe671ed824cc599fd6e4789f10ab30854fcce4e0f72526ec124f11918b351c42983392421ccff1d24636ab)
(br 96
(br 88
(k 6 10 0x5e4f24dd132144459893de4f227d533110d2cc9f6b921568af8e89acce57190f227cb3bc90d266a2c644f92b3122859a449ed16bb390f63a898a7c88c64f221f7946531408bd23c36c351329)
(br 153
(k 7 12 0x2fc939318ba0e9f216932564fca1cad3e41caf2328f49b9c4a90b39d022bd173d84ec9c90c5c63c1d3e48c4fc1d26d522250a0e9b873a7e424dd079f89f4fe6a0e6e726f9b10a2e92c73a4e562844ea7c83cfc4fa3e2eb711d1de1a4e48f8b9474e58e45d5b26d3e39d1d59aac4496522493ca53e5a5594a67e1ed5ebd)
(k 8 15 0xa12f492aa2e728a90921a8b847397931552595575ccc44857234c444ae422f4a9b4aa24ae8b2927a8eaa221a9bd1c958a348e6ebc9673d167519c92748c9ec5cbacae62272bcd1d3d888a921c93a7c46d52e72d244aa2ae93da2af483aae539b27abcaa242c95d1e4224c93d6c91d4454e4747126559232aeca5957a73aaf3d9c95924f5b247512733d21e2dd4391d1cb28d39dc2e622573922e5e4cd91d1e236728e4f923439261cc47a4dce127472733d13f295eb2c938e713e8baeeb613ebba882ce76aba1435e42e726a938593924ca922eb323ac74d67a4fd2b35450e7ee72ae5319)))
(br 88
(k 7 11 0xbccc454c848c8da25caf8a90f0f49f54922d51464852a242b7126d34f8a35e87f23cd3244a359894c6c8d92c5bcac9fa2f1d2445ba7d53390816986d4f97aad13e13e4b9e642146798a87b11e4987b3fa7c5ba1eb36692311)
(br 80
(k 8 12 0x2872b4f52528a3cd846dd444ea8b490c73c8d52167e578a33843ca477526e34c6c70cfcaf5cce42a4f249d179c9151aa7728b2b38d733122a9c92b12b8d8939f9645eaec95a7e9f54ca45ba361e6ea13ecb14627cf257c1c95c6cba16ecb18f0718f1b42857c3c5493a5924ed716e5c9d49f6a8b75d4638c74ae531b2533f10eaf9c8531aaa356ca9d4459c2c5da564fcce4b2110e4fa862eea22f46918ea8ce490922b914b29468cd22e95ce5c2267594a429a5739939154848aa7494a8d6f11)
(br 84
(k 8 13 0x479ec8ba1c930a34690e31526e70ad474f62fd0e49b6cc4a3a45d0f9d89d46dce4ad260829d42adc2530f2b63624cad578899faf48aa7e698e70dad54ea7c4e9795789fae943a289f9a99d1aa8aa144fc96b23546aa1ca1a7e922ec83a7ad312643abc49cfe72e113a4fe9241c9d21e56c6e422b49f4acaea2b7113f218c91b16e8517b2594a048790f5b9472bc87a7493a1f3f22e95a3b756a8af22e9fb544ad3a4ae7eb7ab89f27f2b21f0b26f2313e91c9e864657521e59b4c6a95aaf4fe7245cdb11a4eadc6da529f92cc42253da488d9ca6227e3291)
(k 8 15 0x4ec645290b3905693e9d456328114710d63977112b427e8a4ae434911f194e86a97665a744fab50a1ec851a6ad2728d669a427d9a2dc65ab53a2b4772550a8918e11e8d6284f8d313ecd989338cc4427cdb5d95e63a153a13ecb19b111766395e85529e449a2223cfa2ecaf4691224c4ad471b4fcaf2728d95f15308c71ae63c6c1a51aaf0ce699298dd149ea662bcee1857a36c7b22293638699571159ce4519172cda6222db2ccce36cbd57a37154293514a6dc44c2a6ae127aa4cc4638e7479461a55a0eac735d0b2116e2edb64f97b152865b8e183a37453c8b727673c85311b68a8db90c44838bf88a7d3a16e4f8a34fdcf2123699846ca49fccd475b899a7dce55c4451e22908e74466aa4cc59ab908566aa28a8db27cb39c84ddb739465722b44693eb913e52a744f8e747946b313e59a1e2291))))))
(br 62
(br 160
(k 8 16 0x2bd261b7110c2a68e238e2321253454e9212f45113f112749c9862a0a349ce46d97b15489110ea2753eb727eab668932ac5da9485af50ab91122cd4926b1926a55a253a2254a274db0ce855cb849c8692e5291b444c54ba87b88b344ea453e0d2711768cc454d13ad5408bf39c349b4cd0d28cc549159848ae57ab111238e5612e3a2ad2227cc516eb16990717ab72167e39c89b2d252046591e92aec388716590b2b4e883a728aaec4560e9f2455ea908f5289d2c44ba944ec5d022dc5cc1d271273f1c64ea4b1716e29a99adc5ba8c52a171632ee25dcad3e11424a04c50a2b916e62b9c4865e49a945b9462e672b159857a942ee4227e2e4bc81082454ee56b75488da227b0ce4f913a288a8a92b49adc526eaae8b78aa8c33a364fa157ad9)
(br 139
(k 8 13 0x19c5b9e51b12e4db4c2dd7634d0f3f18e4bd3c0eeb35b89325c9f0f08725ce2284916a859c6c6713b07428d946450a226b1b2498d9509dcaaa622e4c9a2863a7b8c6ca32d75b9fc409425492a284b12a50e162b7498c94b89d21699c646512ee3598d7244c95597c2ddb2214589b2b79f8bb192d9338e12431522254ac490b64f222234ac4a9222d9698e124a389ab1911583a4b210ee6a8c965cc452666266b766a422c62a465211a7256cc453a9f1655d98a2a56227db21b33f2a8d93389b2e490aa41cd234f952b13c85d8b392c846492319192589b73116e5d8914dc453a36490cdc9cc1c71c96368f087ce45dc868e5dca920f21999111719c9549c8b799e948da6e47dd490a75b21c490c1c9ccdc5ccc62aaf)
(br 146
(k 8 14 0x294912220a29f21691a88bd13e1569f3da745e93a7909f4ea1642246722dc8f2227b2444fa259ac90bf36e224a51921b31668519844f94a89072528d227d9249e229d9092913ebb9cae43ca4248512325294e864c8616a104eb26622bccd27f5d9484ea063227f6527e57aed29316725e4bb1b6528e34cd9227d029d31642a9222275021029d285665488113ab321dce274a9648591d494a0495902b92a4a12a28888f1ee42c919a173114e942e74f8b90b21464250acc4b93f4fa0420aa54a28c4fc84409475129711273a51a627ca3a8d7448a422e47988a157ad9)
(br 153
(k 8 14 0x38c9fc64a792b2f86b2cc919dc9b4f92b1969d3f858c351f271b24acbd3f8d92f8c947cdca7a56284a92f4fe2432f1567f4b85daa51e2dc471922756e971356497aab4fc1c97849c1c4a542b7142d532cfe2dcd52f9573549094307242cb4f89f12298b251ec719a6c8c7338974bc8f8d8d92a4910892fa5e1ab2b41d3e47e646391f1b3c8b34bc7f16e485966a91944e229f23d3a13e5dcac48577071b2b39fb9c9b921428a92aa989245d17a6c9c490a62851a7395b8db27eb7242a4a872f479514845eaa3391ce71242858392b1ec3da7ce76584e9ce83dcc648c939d3a5525627d924a5b24ad62215773f20ebd88afc8c98e4d53f898c71b663cde4624c94cdc5bb9e564bc32672ab16264adce71929316e239ce1ed2e0c6c955a7e0eaf)
(br 167
(br 108
(k 7 13 0xa10a26692b5c9429f0a1276429f89d28e56812562057262942b32724fe56a928e35e1a9f87328e564845fa7d0227c5742c935989f4a85ba7d52b10e34f8b7598b754b244fa6e598a3ade5627e7ea512b4fc97a87215b8b749d4627cb78386ba4c839ec71a1a83a7e22bd0f62cc95a4d6e485275184fae622e7)
(k 8 14 0x27c4f8f640b243fa843890aa90b9908b7508cb54a246693a4849d2a307648a33349d50a4c1129d7089aa569f16eb312651af572253213844e89f49ae5423847f2528954c5427e42989c2485422fc915490727c9dadd930b1562cc9f3553a46d39668cb4e55226290a327116e8dce45b966d5146988cd83c462a20e898719aa7c38a049516e87accbda885b23271122d51af4d85889a429f2546b97f0d19664aa448952bd16e9494349e222bdab2ba3ac4a8a922ae72484b35892b17a95c844998f395c8af274916487b28d52c509f95854add7e2dca957828d3f47879579f84a552b72be6e2bc5ba6a9f196a90b957af60e2049cb844fa84a393eb92629cb258ee3))
(br 168
(k 6 8 0x52490ca42dd63191422529f1272183921a1a32c911e2048c93eb18688126ea53249bac64249d135997ad9)
(k 8 18 0x11126a9111194b64a19c24a4e1292509216c926c221b2152493c669a1a495b6483a5f29464e2324d90a27128490b850a485296a92f45495aab27129959c70f888c9384a11426c92b41e528c9c494a1494b543664251e523266a8c919a4c477a42d1925e4bd4725e83a7e57211c24457e41d1f1510790a524863251cbf88c9f56384b0a934d214d529a49e6b11cca748ca6a49d3722aa3cae42324e128e64c454916288c6448ce4aa445493645ece4cf750c55b8e3226b739c5f978db1925cb1c2c8ea49d92b72162deded73f8d718a85adc85ace1e4a51517ae316eb15f9292330b454e347c6c384b12e2d99c957364e32735b8c8509ab812568cdc44e9076cd865251c4ea332912b9496fa6b66233f083aa483ae64266549888a9316725263249ca30e388af490a948c91941e4227ca99caddb2d3)))))))
(br 139
(br 48
(k 8 14 0x1153243f91ed90c947883b1d262a52e48456b24cb35d364dd611b270ce49cd05115b89b24c649268f55c6c569262b4c536cd74d85c94285126ad1528f5d89b18e5f046aedae8f558bb192cd0a13bb64479428daa56f3f06cade1e24ce33f8e32f92324c56b8d1e2c4a127256b1c41ce390a2a970a540b648c94aa9cc863c848f20e93242971c254a6e362b447aec21d769b2726c99ab79f9e45698e35d365589b43856a4c8d14a892556e1728ec84d94bb4c2dca54d913438ad35d262ec9724e5e0f6b7152871195ba4c63a5c64a22ab2f893262b725e1e29292c846ab845b9b73144470992569226bc651e9d1c2284b95d9622333319262898ac47a136b136ce55227265cce422249b89347aa44892e479dc47a55b22e447aaa505499b8776584395ccc838c7531ae4e66e95c8c6b8d647a4e2aaf)
(br 34
(br 108
(k 7 13 0x3f9dc95962b32acaf1526289597d662c4856b8b1439ce57a4c498853b86b20572102b713a7f21c9597a8559a7c4dcd63061a282b96b86b6588162a344456627ccb3c8bd27da61dd5e970b36b92b41d3e3055e9525627d964760e60a4aa49374964246cc12be72a1)
(br 88
(k 7 10 0x111103450ca40c843992e578d34ec5420692649b41fc8f4f89323d662e4c940b34499479c93356ca2d96324653164b04a489b2848892691a3d3e24c7f22a8f598a2b548cb05021c57a79095648714f847c6576a9)
(br 80
(k 6 8 0x11556cae945ac8cb33692e1165a28af8acc44ea7a565498ac44548ab23d762cb8f499c62ac718ace4999c68a8c1454ea4cc83e65151ed3b21)
(k 8 13 0xa9c65472ba9cb148c8b720f6515675498b71ce95c653a2758b332ca595578c919acc2c4795e27d5a428af4a8bb2b5822ec516c28ca744e91e850ea953c9312622cd6427cad4ec6469d2502e106297685b044fb351a3049f40860a345b9cc2b52624d1e7518e5793e7b4e8810ea9b19a909b65e8c173a4c88a429718a4ea163562a8f3c8a3ccc56c2c4ec5444c8f99a1635e2a9312e24d1e57aec5bb8d0ab9216409399e898a148118e958a857a6cad254ea628cb2ecaf223992366a8b988c544cd3e57cac4f88f4c62a4c59a5268a60d5d3ac91c223dc6304724c44fe62e32ee7a0d7491764fd045da6e92c843252171a7a55e67311764f993194e8e113b2116e4e95f3113e5dd062a30447aec4396438b258aa9))))
(br 108
(k 7 12 0x13709f5bd645089558ce46b94a86c445b89d5888f52c646497b4926e2f4e22dd425a5495894527cb96088f14ab315e42a56222925e8d949839616084acd46b9673d5662395232ba92116f114e8d7222b79f859add076988ca434513eb913f5960d7413a4fa06c238d0b51c4fd6e422dcbd888b3608a950c949f8bd30433ae4cbb389f295ae2dca562849a7d1e16e812744985d2fa156741)
(br 84
(k 7 11 0x38c4e8cb498b771ab432d3a32e2a5893962b247195ebb0a14f9762cd19568792c4c564a04274af6489356898ac5154f86518d769b1c65988f17d3a31d8231e7e163391671557cdc85aca2ed122ae2a4858a0f5631d)
(k 8 13 0x27c47aecaf13e4aacc5d96e8117657a2427d6e5784ea7d667922a4b8973345e92157c54f246ce30b78aabd0a17c772cc57a62db27d3ab90cb18acac5462abcc73c8752ec8913e8d89b57c550a2b4896693338ca4a22446631523227c9598903574eb244b95e1c6c7454f20e67511ebb18ee3428c54fd9a292e10c924c44a4cc49bc853aa11315792e2228127eb36686921a6ba7c49acc34992814e93144d0d19a810ca698c94bacc98af4f2b12baa085f0ea59a7c8f156af136478cb2ad3e9d9982cabb3916e8cd14a9a1f5b22655d1c4f9362dd1f335d95d4e44f9372ce3264ccc4c6d239e335b2629c99347588a12c4b3254b08af9cae4b2c64b2a822bdcf596289313ee74ec44af499d5e16c1)))))
(br 146
(br 48
(k 7 11 0x142ab172a51b4708b0b644eb248da92b990a041294ed7464da59a14ab9266a1908e12e672c7292334af6489b33490a75722172150b6c42911a8864c2ca190838a45a51475d1562dcce25da63ca15b2bd21e6d90b3657e38ca15b88f17656afc44942b79f8bd32c5eb65a62dd8d292cd3c8b4a1a41e438d2523d1c2909b55e2dca53252946490cc53aa9)
(br 34
(k 8 14 0x2bc3ca5223c9b4089b4650a56aec2fe664ceb21669f948ab8ca744f95a2ad0a486765ec2c5989b4683caecad2350226cad42b8462a1611a9fae8469e4859c81e53e7515ec5909293159a12b2bd8e59adc15f21468f6db15d4851a4ba7d3ab91393050a3047b409212ac1ecd29f242c72329589f3da053ac9182336b6183391832193843672c13341e6665668651c858a4c4cd1365ec86163046db3486d4499997214ea849f9391c96994a7a23c7934c90b8c7f859394a4b29833f142609e4af5d88f0b287628b91928128541127b4cc4a49aa4cd5e50c853aa917228556274b95985993a43e42b7166c918290aad020d28507973ae4668815f972205669d16ea14f84fa75521826993e5192e852a57ad9)
(k 8 14 0xf6e1142c9146e71464e95950adc6b976ab0b7609392ad422849d11247aacee2749b172a1142e7384d51ae2e49d5faad030d1825088f2ac43a8d8a85887a3ca325693a857623d1111146ae447b248795ea14eb6c3656e738b72ec95a764e36549284e78590b8d8b742c85b9e1eb31723151e4b88f26290b253a485392ec97c2d42c705d4390b2edc215e639ec9098a4ea1d9218e8f10a9dafc4eabdb611e4eafc5dabd562ec4ecec4eabc94b2cd90ba46a856ea91360e2d91b351488c144951314448914d8674bb66ea244d911ac11b22458b7512260891448f74a0fec1368a8d64b914688a46ba42c2a5365192ed92250abd)))
(br 153
(br 48
(k 8 13 0x34ccb1928f26e978c52e693a790b478a92842e5271b3c8b923da615a50cbc8c94a8f4e89344483a26ab13764a3e7ec7256a89a6484bd9791b12b5f4bcbe32d1128e9bc6d5134cfe2ec8c97264b1cdb479430fe5091ec72e632557072326ccde7eb72264856f3fa5e2a51e57cdb23c5b91f1b3c8cb23d3a486a22ec959de7ee7152488d95b8731ed2e1ed362450d558b717b2f17b0769885485119f911a88771c4854453abf29e1ed7e738c736e6e39d0d223354fe264bce71925daac4a98eb717a5c98e9383863cbd3f1396397f37918c70ee83936b721a63a4e56af)
(k 8 15 0x12b4fc6cc2d2312e1dcdba792b2cc6593995a84fe2ed1f272272f27e919399591b44e5eaf0db2ae264acee29f2b1273f4bcaf5985f2cd962a4b347b9c5da562ad9215e9591e6d142559de1a4e4318ee5ccab9faec57a56c9192915489faec49abc5da722be56b74a8b725c4996eaf5ec1c658c9838b324e7e0f69b176bd12a4b89d50adc2df1332e8e978a17390b25e0e933f83aa367934c83cbc4d8b9c6d274f278b31ec8890b50adc4eaacbe2dcc538c36cab8a92f90a744562611e5659a0e935783dcdc73b5460adc9ca4c85a0e0ee5e4864ec947b1c9b8b17394731d5626edb2873543488cfe261c2a8cdc3fa7f432ef2f8599b19d3f18f2f26f47919111972118f0d2273554e4e0b7c798c70b1c85d4c55cfe0ebf))
(k 7 11 0xbb2322961a275396db8441e92869215eac4484b74084ea94a3a72b763885c6cd32529d13b3f272af6d84d62b395144555b215eae488a7e28c958bb8916f6115e51ce4699468510f115eb645c9c236519488b795a3a4650b56848c1c65c9c9597b2f6985da3cad1b2478b9aaa62b79f90735438cac49ab53a1633903d9ce346d1769d23a56c555ea9)))))))))
(br 108
(br 156
(k 8 15 0x15d4cc9f97d5eb0c2ed164fcaf4f921549414857ae328abca4a538a14c8b1cdd25122509624cc3457abf2b4589b21aa4c745ad3561a3b6315fb5a66a0d1438d5e4797f3b5e9374ac4dc745bd148cced8e2644cd7345132a0c7483a873b54c6c23d5e4598e3155626b1b4cca1cfdc650c8da867b2868526aa1b05764ac479333359c5ca1a76475361835931c95a2d865442655f4f286a8d65c64cd2b25656d51a1d653b59c3c4d886b0cb39d9372ec3d95eb39995345cc7282bd2a63630cb315f33237654f657270b74c9468b83e9145094b710a1228abb19835d12251d430d11b356395929457b8c56522ab26c5453548a8d7a3152b45c2455f0d122bd18a50cd457c3d162f45b947330ce519f41c52258a6449c5c8da2d5230e672b3631333322e63c9c4cabc60aa30f08aa314687a2d6713)
(br 147
(k 8 14 0x46c4c9a25055995c4c89848b04b795ccc264d645d1e23d7a4ac8f638c1257114a84c98f1b4cc3fcaceec3236285114293330d176093330d6ebb0d1859135e91b2269bb1c4faf6a644c89d6492a87518691f0fa5fc2e42223132367724a57afcd79aa8c99a5610ac15745dc86b28c90b4ae824dd33a88aac4ca89773b978a8cccaca8256d6f2b8890f554a0aa30b25e9ecec10b5960933888c35bcae9a1eca9c4caaa2f332ec4fcae86b31a259937858689d492a44acc3e26484b2c4489a86b795953232a2c34a0a26369b)
(br 138
(k 7 11 0x2d6af26c85a4c89a8c9da56c3252c49826750abb2564d63244cc121e9994899c4d3ba0cbc5d9862ed5e30e7e4a65e44c85d044ae27596089b1a22bc7563c4d0f5bd5c51a7a3468a2f4b4aaad1948a11a38914775126a3a66925c4d745d531af35a0c6c8b9666b96d5059a266b238e9f11)
(br 153
(k 8 15 0x2dc57a7c4793e6309f5b8754ad1d27d5e5f88f539cc4f883a7d6e5f94e7b0855390729d2e47868a5cee47caf16e9723d8e2457a2452ac318246d11b193e44d1ba38972149922657b04a2a9eb79591342c94c6e3aab2aa8ea1e5ac5c98657b0495a1687ade86186c10c39593e85a1eb7a690b2a285c3ca4aa35514f89cae4a23e2dd735953ca7c4e22b312b6892a474acc3d6615f1b558b32fe1617f2b1831d43c39a2e2fd8e4a9667513283a462693236243553a90b2a3132829aa2363237475552241c9dc7d3e5454d4863aa310a534a307b4a98e5eb0ec646d25534deb063a444a313ec124b1d222a8b344a97ac3ac92541c92a7b4d9d89309f42c1c97adc83aa34d14e5cb068abb)
(br 135
(k 7 12 0x7150a60d5447d86a7d349dac75d27e27ad18d89ac4c71d3e4a5753f52c68cec8dd1e5e38cc324eaf290a6caeda27a4d8d12ce86c3b189ab8e9f110c315253c6cf64bd1e42d4724d33491868995f2ba90d0d35928619672b4ed0b0cf135b92b2cc9ac4d0b2ed8224b4327a599772b88d648e8b1925acb0e864d4bcb5ca19a31d8da1627ac32ce764349eacc60cd62751)
(br 141
(br 142
(k 6 10 0x1790c3ba98355256a1d3431e4a61971555a3291424f5253d9895354651c934cd2471946524ba146bf2bccf3989b2af224843ba56b8a2f635249344d0420642495415e85527a732dea1d2c5fb35a351)
(k 8 15 0x4dc4ac9b4595b3b92ac312a4dd0c95899228f2bed4c83a8c3d94626ac3b796b0f58d69445dd4e6a59515050a5552b2aa9a92ba0e0451e8375117a0e355166db49aa82149b7a871f41c3fa6d761cc992eca0a14b2d2e56505494d52252cbd26a9526a95dac992a6a4a6a95d04a0c5dae1a25bcd555303494a495b022bcc79bd04619a35166d8c86aaa435ae4f54b2be9b88b4ed06564d4b1a6b410d19ad45231316e45d564d8d129c5bc84b2c65492b6b2d065635e8e4dd3526b190bb49545221892e9eca0adc486d68b8a5a0a14a0d348bb0577450c345953518a49d6aa58d19504b5d4522174a3112b714251c9454ebe8512a9fd344ab0576525515968f3b))
(k 6 10 0x4da7cbb18a5ec742ee86c30ea5da871f0c15dcec30cbb5b8c36092983cac9f97627743518932969fd0c9593b53e834d08b95d5d6e6094f2975928e5dcee4b0b1c642d7717)))))))
(br 96
(br 135
(k 8 14 0xa96a8c34957331126599ae474d1438a734451a0f335c844cd4acadd2761ca49892730e5254d299a9a95669b1112b94ab29891122f311256d952225a329b4b3445e6253cb6cac61cc65218729262e125311acc549d9a2286896191b839272a759928b345461ca50b958db31ca7ae6632113319649c1c68d5d2f948c34ae42344a18d369196a94a4bca7ab998d14479258d9aa4c535bc861d4c708a7479aa79ac890b84d14492524a98abc99a4a98b0e52344a74cd449a8e2598cb8b893618cb2ed1630c872cd4e30c4994f3317261cc49a917131865cc1c8a1733522ca7226c3bc894aec9ab1459a62a7252b1928911b66d166a92f53339)
(br 141
(br 156
(k 6 8 0x28cc318a9918a4d5273bc5c24e428b95b4a6568b1218e8bb48943a2af48e8c54593253aa42662a46526c7)
(k 8 16 0x1fd86bb2d72b26ad724b0b29aaaa564de3b3319a548e15cd1c688bcdb4708bb2a42a5eda66a4ad21132d7ae85cda45dc8495ac75da68bf19abb186d711668ab46da8649a468b190d73851d2da79908911e49968820db44cb3461d145ea46335124e628b2274e2bc8a31b624e568b45c6ba86c334449a2e2750b459a3890d2494c3909339a9a379449131ae6695d48a2d2534449b0e3233451a451d16e55cad322ec592b51d5484adb69fa6b6913a54c844f4e63451270933b2d7461933455cd04448db242b9aa8cd30d7627436a6461c8430edabd6b8a7126c31862059a75116bb17661b5e5630cd10af689864ca2492a8490a9e3a30c930c36dd946bb2c24d5e5d18654a255b2923e898b6da46b9235d54632485192a2a6da4f235cd130e5222eb29c35d26f215c8669d4d72453311))
(br 138
(k 8 14 0x12b0be2ae0eaba229cb8489abc41d2b4fd3e445b6cd2ba8ca445d89344907446b217ebb5067248488a63592573922c5c5188715748c6479227293f9292cc793a8912147914283ca5262452127b510a383ca512d127e56666518bb32e0e2cd391969dd662e2a6bb1fca9a5ca385a9c44a0e4ac938c8bb2232b476b217b1341e5241d179cb0c1b7571b7074453e4f449eb31944529958958c74fc4c66c5e72505294e63a0b7a0a72e11a2cd1a4a0c74ea505392ae9cc652299)
(br 144
(k 8 15 0x9f2a644a76bb14b45cac6da5611d315db349db5c4e9a213f3312f2b53ae4a18db465762dd431776b95b0c5d9b626ebb708bb578b35c85994c9ca566bb2c99a561fcab25ca117ea329aee4a47ccb4ad16225a22571f23f334a5872711fa589fb0e861872951e5614f6d26e5390227ccd5caec25d3ecb17a4ab0e67070a1ced7627d1d0ee6594347d071b98650d3153aee671720ea688b29d3a51cbb17f2ba991d50e52a28d545c226b32520e95a2c4aea6479194e8b355a8aa77092719a93aec53a4f2b0ab83c750e4aca397695c944fc5c46a52d11575da3a0ff3395a9d7258d5724b4b49daf0b)
(k 7 12 0x139c2d4ca0a728ca9f5d2873f13a495134fcd44e8bb32c994f9172b0bf23e6685c5c519294486b22e16d11b645d2e5784fc4d1626546a926661895acc55967751675d16645ce58a4c43aa8b414a6160914c987410b23153311267194a53ac7)))))
(br 99
(br 144
(k 8 13 0x2ac95266958939c9025e4753ca94578d58c92b27d193487d4091730cf29d2565d9392747953c4e91d8dd04fa272612563c95e27d3a7d998cb2762ea913a494bf1524d92b4653a94a163645d258893342d1e38c8fc948dccc8fb0d6e49446d76612363c9d52923e8ca7546b90f243d1bbc8858a91f2a652d125224cc34e8e33149d4561e42d153163a30c30d3b2b1c68ac748bce4b2494cb2da4ea528aa148fa8d764a5154f834dd51522e85186529e494a74eaa1)
(br 138
(k 7 11 0x4fc1f5475491b4cd04ab9ab592569f93d5e637391429891ba0ca4428612367d5483eaa52246d2b237394cc6497aae11d5493267ba8b355d2f9f9571524ccbd5e51c4ca3b412572923b498db4470931253592373950861564acce5222bcc349d3311)
(k 8 15 0x264b918b1930a435c25c87f68da4709a250519baaa4a396bb1a7e4bc4c97399c4529123194e9414652954d749894d8c8cb4bdc294d146d9965992b4fd7644488cad9f392924c93549e229492b4449914a918c8a0b849e9a329176958bba48918ca535d548b926b1924a4e89d8c9a349102a0ca48c891a4dd41229d8c92b5b53ba48a1596535d6691f4acd127e276564ccb95d95a24c9d48c64709a349095d05522b572475a329a29372f2b4946e32f2cf2f3330993c922c516e54cf4429223155231533190e3488e149d423153311142bc8ea4989117f3351d7623d9e244a9628e19eae41e57250553299cc6c9aa6294959495292622649188da59a24b4914268ca4b1a7e1732b4f53b11ae84c9a297ca45ccc48fa62e1a2842952488b74fe62b9266958e35d92b6789962b8499a629ec46730f)))
(br 93
(br 138
(k 6 10 0x3544f9669d09d316229123648929624989c2854e4fa23ee15393123f218baa499a223562e61ac4524d722f59889594295a43c58e2290c5e72a1)
(br 135
(k 7 11 0x26c9d0e38d9ec44a7294a1495926b71864ea8c4e84ec5cee5149d409334946ace53e4e52127516e126a116cba29319c8a9a2c57a9d179089b94aa422e9222c45adca3908c3949254cc95a2e62b1102488d5494f624a9fc8454ce5294c50a4c539568db1b69d51ae44e8e3257212529d5089f21451a757249d3158859ce451a752311)
(k 8 13 0x8ca94b111294a8449546b91c2928a3445426d22e32ca3588b728d4228d727931a5c8b9aea8a28ab10f6a13687b242b938445926b13cce445852c848c91942e427724aa0a8a815c9392f29c97294c85428516233dc2386a22c44fd1640b8470cee42465492e68a9d21a4ae8a9c8c55c8e18c8a4d44459b73988a4499a2e50ca3c7ca1d7545a08b949e320b9a0d16521f49d17e8b45ca094f4517e5295f3b137bc98914e854498a32e531d909434f4a094f1d2333b1c327172709294857f459caa44e89d2163e858cb22d6242c9fa14a35c885c1c45b2ca893a852a2a35083da843d9461ee2e770f624ca35c922db256485422b5624ad228b2a228cb1c4692147115c92194a06360c69d22c44a0428e229113e6595a4cd46b10ee36d46b923e958f66595a51a864ecd)))
(br 102
(br 138
(k 7 11 0xa12c42b49bc4532db1626da044c9c22c67232c95a66229f149248872044b8e3191374914e795694527eb4ca49fd05492a69fa93514c8ad2bd4246451c6d22d11460e29d15a79659132b56e4acad979194a63644cdb0b251c6e72a9)
(br 135
(k 7 12 0x32cc31966d8e330f567f1c6499865b22294dec6596e619cc68972ac8c388911a4a5234483ae485adc68b0cab6316e29ca5498a726c90adce6484b916f294b8c31a32944449643492533951c6c30e922dc9330c36d72a39085bb6c4c9b69f88921446529d0e34d89b35db62b2d161cfc38db64c4ad549494c42a6d290ca471d1da22652b36c58c4d3eaf)
(br 147
(k 7 15 0x27e263447d1542ad444a53e791329d6588bc4d36264ab12ba190d89addb6156d123e7736d867f25642c63a989147d0b2232913e95ac6263148f122b133c58ca5868b25627e26226ab459314ac55c4c94d0d961a3296d8d122d362951d61a5c4f98644db64a4b146d36af11285939227291871f33c70a630b86855a7c92c2e4247c75275b6485312a5294e66aa3)
(k 8 13 0xa309f71d2ca393e6dd4c68987431872b102958cb4fccc4f8c34b89f51865d8e6630cb79fc7c7190799c5c5fa4a65839ccc975b9071724593a9f51c2c438a72fc5396656204bf3a8ab2672f2fccf8e8db26dae2c4b917ed1488d145c8ca73875bc5b97e2fcdb5728e2de568e9af2123a6b8d156d14568bf33e324ae229145919252678924a4d136d5c9596f21117958d156a3b331723455a6bd1470a22914b868d1c549248ca5244529466ae6d25222cea6bc8495956126ad475b654ccd5e23c4ca442c51721132aa9196ba3a17f19488cf9cc344a51e1d4ad8fb6c8c9299ca3a2048756aa5471b))))
(k 7 11 0x252d10d571cc4708bd384aa4a4da33d0a2e4e14885cb8cb354ce4445866d8d159935385c71510d7096b41c4ca2a916892588d44959b6354c517a8f17285117477192b18a4ab8cdb2ccea6b868b8d3f21))))))))
(br 131
(br 116
(br 99
(br 136
(k 8 13 0x47c709a73323e94c9d0f12a2545ba74a7758bb87b34388958f8ad998cfbc82ad545699b3594899a46951d7554e8ad274baa86851423ccd45e9764ed567a176812e4669c58b210954e8d343eca19e6a9344899b652ca33ca74a9aa9d998d5177352866aaaa859492b257654a495ccd8a3346519f855d44e976d513b55172c59ecb449d763ad3a2775d10a539263853b2111e5390f4993b2d94890956bb29c5da4c5b9569d9993343c4ea9f211d72d9e89162ad449893a1451a26956785e93295555864b4c55556ed912654dd65592b35da624cb70a695aac5baee664ed532ec8eb4c56bad4e47470bac27d3a50e7e26e5adb1c21b51d5bb4d322ec41a7c991b6932ac5d956b75a91d50c57a7f3b27e94aec9db3c4d932d91424ba4d8715)
(br 148
(br 160
(k 7 11 0x23b2117b3924e70d7467cb457ebb6515e45cc33850a45ce1ae9a99cd54428c95764249e5ad523a27cd9ae9213670222f1d968aea14ae9b672c51265b9c26a87d5e94d53f0223e5eb6c45a4c5eadeba30cad968db38444af672b519e55ce115ac313acf3564255d3b24ecf354e1ae93b126d512d5cb3c4eb870a33c9336c70c8d672437d13f3b1b25aadd7b45)
(br 96
(k 7 10 0x519d6931269f23a4faac1fd3e1f5172728b4988b55b6c4292336c4295e93348ab4088aa4c8946b0c1f49d4289329e2a2848d9ab248b9178aa8a4e66a3856ab72ba4352d113551d765428932256a154b59a8db29f1d3868abd)
(br 80
(k 8 13 0x3332d16f2136453b0a5e8a1b3cd3c08c31f6422f5c22f469e0433d7b21384ab45156498f215b5d4eb541a65a25b39669952e46a9e4cd90cd466a1a4750db0b227088136c8eb24e1c28c3386aa14ec3174993868a2ad456aa1455864d649fc75864752d5b9531375dccc4ecac96cecafc6d9e2dcb986257e64616ca5f6baa2e05397088921e6115649a7464a15ab1511636d7a20c7f174575b8db4f9234c8eb0fedb2368ab8526b5)
(k 8 14 0x3645522e4ed3a4c95b1513a668ebc293336cc3a289b30e2a8523a4db142151b236cd126b5ae85b1725aa144e91aaf16a9a95599a4e2a136b50ab5a9f436b0a24eba5557a8508549a36724e44597a30d720bc4558d6a85126184795aa66aaa768ae123a898856d8c56a870d4cd5ae92318adb176cf136d5a78bd36ca2a6a6ad7470a6a275ab4f3e845a4cd310a8aa6c8a90aab8b88d176b9085aa9232ae8a9aaf442912ad61858ea6db126d3136b5976215b7231366d9636188557c6c8e93eeb539733546ac8caecdc4998653d6f55998d7126c30f224d3a28a9342b84524fa428e2226933cb543c94e26d12bd5ac842744ead6ba2bc938a8852f43cad6720932f56b5d36449aaa8ec546497a5ace4c2214d92aa8ea6b2d1494e90a6cc550215f15193551925ecd46553ad51aa3657ac51866a8695ead64361))))
(br 142
(k 8 15 0x1c35b4f490a7abb3651f27e254ab578913063e0971fcfc50a2a9f1431f5d91f0af9dc5526143891424fa048ad65b228455c8c455422352290cd450a4c455435967b0c33da627b21919531929b8d921758eb46e7622c6db844f9156dcec69a6a26e36cf2369f91b9daaef248c9f24c759a6ab1434be7a8fb6ed65553917260df46794346cc67091546a8425b5fa1a3691b3433e6a586a649d15a491f9fced86a71925e869c551921f497093d31470c56c2384c922653b3c8ab0d2246d2d36449ab263ec31550a6450d3b539434ecb0d4d124ecb7498c3276932361fe42a79e849bad2d8f869c5455c6c9aa2b216792116e93628d3102c36cc5c909564850f6d87d4ed76454c53123cb3da6484bb36626594679275b2429ccf48bc56374f1d63ad1f5d8adc859e5152d33d1f628cf9e8a328ab7236cf30db341)
(br 138
(k 8 11 0x5792ac935ca9ac2accac53927391866495f6b94595b5449a924cb6c4e8d3578ab4e5422d487a65b64e461a5735264c9678a14acb2a5761485ab2f26a5ad4525755b492b2aac3ac861a4e7230d2f679694e470b249c983350e14c95553987596d8e11ae70e049aa85ab3b3025dc69da6aa908932de7235c61ce66a35d2b6a9a160449943619b72119b49237396489acacd2b1f39156605866db2469a662dd923acd34cd56b317)
(k 8 14 0x12d14e87d2475d653925a9cd04246b6bb19235491d36c24d517a4a721aad3a0ccca289d5089d51487d96c22731ba0b3ca6b642dd3a9e9456792b6284e59e33cc95d98b5b18a55d9e6cdbca09aa214cf61cf4649aa18acfa6cce462833313f2d192275af3d27a4998b5513a3359e9e9b262d362e56ccf1aa64c7c709ab33978c94e4bb0e1448e1bcccc64b3cc523e5dcf66b2123e6b9459c945179a2a9a46eca3067adb9d8759a73935c3263edb176d59a92124299d8cc9242d713370993399191f23ee11b32321e62b3cd59791f0eb8fc8466cb4908c9759a7333662f19)))))
(br 105
(br 74
(k 8 12 0x12f4fca69d7171398f93996cd48f9b233ce13565e4b45ad362e30c8d2964630c6bc6d2da0896a2485ac466d9470a6ea6d466b0d1b667a162d29cb85598b857b8450b3c5b1c2871b7371af0b9ac548595e8f90b45e9a47c91a045ba34a5a0855abc67c7d2d9a8e11f470a7441d44c56ac849692d538cf5da168f8a1156b7242bbc691f46d0f1832db28b717654cb491305624bccf26440956a71425b8cf55c5c5ba174f8a9211172d24c87c7d8b1d)
(br 69
(k 8 16 0x47445c50aa63a95cfc5a93a4754e629234fd766791145cc323acf6c92918667b646b99f114988f25ccf50834ca4e115a5db555510eb5a4852956d716a9a94aad16f2b252bb8fc846d8cf6c91736c9ab3c46b8643390971b65bcfc4e976bf23c95b3e22176c32bedb2228ea524cadc9ca56cf8f9592c4a5aa6db11ec31765fc8c4768acfa4c9c8f9298b89d47453a0494ac4996d861962bf16253cfc8f888bb2dc75a9c48a3abf23daa58d2121aa0a432b4e495a428bc759f2d2a649836a4dc26a99e33e3a2dcae99f21292db888b55252b1c2a7c84a1c36470f)
(br 84
(k 7 12 0x11f1c31714270ac2aca72356933526a4d52610735409354691f45cb5528ad45cb511aa76ac848a8b78589ab862e4d4a5678b72d45da9dab0d19ea08c52926cc552d1264519e6a98a611b27d8b8e12c440914c510250b5424a154e26ab74cc74979236d93336ccf8b94d47e1645c8ecb5ab19)
(br 139
(k 8 14 0x52c474fe1fd268fa931522233d432123a17d26474cf50c6c539225bcb4909268f85f2de5a2d54224cb1ab28335d1d2461a6d19a6085b23a6b8cd569fc52e6a35e922deab691ae56bac9493223562d98a85896f1512e5bb645bb045b9364bb36662151d0fea1366362ac50c745299e8312650a3ead90866a6cbf1228713ab7142a796a0470aaa4f6c2a4a720ff2b55539ac93d4dd4b29a9accc6795f2d2673f88955504d72449ace61a4546cdf4679b260a8467b344d62a9f8d996a72b78e89fcb46b99a2756f334e6322da455724d59a575c2ad35c5a9aa8315a4993550c764277)
(br 134
(k 7 13 0x11ec312f4f10a60d044996eb52525da72a714e2bc937090b162c30d2b5186a7949151866bca458946be2348aa8446ac49d679b457cab4b8835b9ae28b2b678d7478d5176cf2ac6112e534ab5d9226bb0e6630485a0867d148aa5b35354a53e9555149123a55aed0f53a045b8b92bc8aaddc223a51386be514c30a2b5a690b4451d5588d2228ea8487a744eac59e77)
(k 8 13 0x1c26a8a12aca733142568a124e8a24ccf9a879285aa25d8a1cc9712e8f9e54ac310b5b8c35290b47556709aa7d1aa1aaa141845354a55697d2dca18e8cf3561ea715a4289324444946b71428716252a5c5d9298da5a8aa3d86454529c329112b70d242926368a1278ee875a8d5143114d44b90ec324296d047090f43ad49092d8ed3cfa10eb5081a2a1487c643ad6b1116a17f2b5544bab6a220d1f5b9494be1f15126678b54391e2756f2d4c856c744d62249a928fc548f8a3d16528ec6c9a96a514b5a49292ee3f271028f8a2d1c24ab45ad550647d76524a18ec849097d2863a24c93a86533913551461cbe864d51d8d9359191da5cb54edb))))))
(br 103
(br 108
(k 7 10 0x12d45c96a670d2668b93347656236c31768ea2ca790a94a49279598158499d461a48d1d08b52b0ca71174190d1430e5290a2e3b9524fc54a095d888a34f8bb176a0c844ec3502484ee475524ac51923475415dc848ea533943d16851762ed624363214b4d10252d06425662a2f48f275370835dc362295)
(k 8 13 0x216399172a6364b4909fcb7a6620e56af1024ac6d5623689a644a8ab869533329d4624288c2c51c8c90a568ec6d164b44fa8c28d2b1b07346d2a4553e254992961aaf0af9391d8da2d86cd13aa88954d59a586361a5113562a23a9dc6c8da6b15a78851365793c2548524aa2630b991a3a7723b2b276a885f549f6824d45e93526b0d3189ac84c5c34ee39d2995c6c8d8952065642e1a1e64315618a2c3426e5a446429524248d3528a9ae3cc6247414d4ee95c6c86a530f1352a4c64d4ee95935254a93e987159994f2324dec67350c55936c324c5161a9a94590c8c8da5a53c40b0ca7c8e42cd276a192191c3d16bb))
(br 109
(br 96
(k 8 14 0x94a7c96a3caa885a28b99ac842c64e4b89323d1f51c54146878f88d24c48ac51e23c979fc6ca2a32147298d851a0535146e18a8a2ca494cd6424d4c510f1b0fe47bacb2929a2c3e9e5753b544a2903211196290a24e8aeba092f04f51c7c5097c51a3d867d23e47e3a10a9f4e6522b4b14349ec742fcd7a29d624c97ab8fe51ca63613a50d772917a8f995551c221c9f17a9794a141acd42ae3ac59089328c5dc8c216536b87a2caba3e8c93b8a875a7ca4a5a9b2ac932269712e4989f25d0ae19490d13b291c29da53155891916215cab44927295ead45ba522dc9ea2c62a5e422de2a25c732ae3717)
(br 90
(k 8 14 0x13f47c85a2644d43450a15dcb4899439faa3392524e8ab96883252bf2ae7e2acbfa5c445f93e5695d5d93d9cc646b8a78f89330d3e51d295fc3424d4a2ba71a0ac25891f1fd4242c459439b10e5f9f49790941484b18c8ab4ee1a25c41a72bf14f0d1ab1975c6c27d263543fa1493526a2186c224ebb2f5424b4508bf22e14bd17f495893b2a32951e1a3549f13f2b1275318a70d1ca398b231272f9092951486a7f3b8c93b2c4931264dd6351242c524ea6c7c75cf6230f122584d243c48d4742354e79494512f3512761245321dc9ac6485a6b494e4525ce26d272958885a1487a4c8789351cec3fc7dc242cb72eed713a9fb8435e7f630bb419472718a1c4b75d8c351cee2315)
(br 93
(k 8 13 0xa2a744ecfc27e5a4654511f2d3c89f23e7ec3242a29292f65a27d865155118b2d2a68225d3b25252c4d43a79f49da7e4fc3d94cc390e86142552a47f41946a723a4a5724a626484a2ca44ea4254d0448d1d4391e49d2f4f3e8872433f2528f6193924485a6b212770d27f1d242508a54288f4eca516485351570d272484a15c88552ca494897a7a7f1d53c6c49a56546765462646ca8ceca2c4c90c8e9e1073b31e9dc4c9ec8d170f11e4b895276914f89147c8f5186d25d624855113b4ec446292e51962c33e8b94d488a16872ac4095988ca418d1d488634093f88ced4f15)
(k 7 14 0x314b713b5b9535f85fca511a08c5a79f420d7e2fe1a456229911e5bc5c4fa9c8e89b29c449b642354bf4e8bd13abf272c54290b29c61c7cf28b17e17f45428bd27493314a790888a64a78aa5c6488fb0e2a29ebd30ca7908afb0c9ba9e72314bd96a8c4c8a72748b5f858c55396184794e8bc549a9630d5c8a74658a910bd858bf8f96927f411aa62a9e3a4ee2a2fe32a9))))
(br 107
(br 135
(k 5 7 0x1291d6516474f21a5ead45e9473323a88a649d9d68b)
(br 102
(k 5 8 0x236a32369b1462ee1626ca51d68b888c18badc75932c91294e95126673adc97c2d76ab)
(br 138
(k 6 9 0x90aecd930485a374f1563561a355522ed2b331422b51d4a885a549f6091127db2c326a3ad3e2c4e1548c34452ab515e608c92ddd717)
(k 8 13 0x2d43ec84a8a332f2425b8fe27d622ed2711133869414cca1a2e430b12d1e57a408af2646aad53e242d542d17290bb176a9a09331d0b113f7341a262f4b7499294fea617aab126b716a9b99c5c999861fc49a6a8b858e748c94c75760fa5a9170b2831d0935b89358c5dd6c12664a4a55da2617695c2c5ac4489a17175b92b2164ac35175888145c949031115790a4e99c2d2324222e1a1f53b22e522a4a54091ebb1415d91647527135e89529495cb53928c25e435714390cfc869675e88f4accc91a224093e25d2b2761b649493320c90d0e162be2e1471f0ff0b23a8bac44da758246490cd4a1957474ec9fca4a3a524866a9db544ce1a94861d053590c2c86a9f232522be82a7c757648494a6c73c75171215d94f4dc2c8688b9fb0db31b))))
(br 117
(br 97
(k 8 13 0xa716abf16a4cabc46a3c579aa4ccab20e7e2ad1e4ec27cfc4cabc8f869dc8ea7e2fe56364cd11e913062e25c50c744ba5e9f97f471472b90a048ea72244d94e61a474ad908af146bf25e568b2162be2247e3a1aa4bc7c8894f3f10e4bcbca8a728aabe6a2bc593248fa22ad11e5592e22d5e9111e46a0e2e20ce123e88a1cb722a979591f23aa725c52a3c8e95a47506af90a5420ede25576428ab3867220cab0b241ca449907214450e2343bc7c46afa508d99dcfd4e4852e10b1d0a38ed9c85cec44a168b5faf44d521868b5948cda290d51c4294b1127e9cc5c2f68b1d6c8471826ca2a950e640a844bae49fa3d763546aaeca29ab1f21a32c2c2f4ca2168342ca51261c224d65b2a23ba5c5a92e83499294d4668ab4d58248c2c8e9c24a53585c6439adca8a354e9f)
(br 85
(k 7 11 0x17b1f242a2ca42164222cbdc6ab489a664853f24333859212fc89a7cbd88aec8f8a18a8854088545d3e53535267214a8a33057ac91538b91b282d516f17868e142d3329c4990717909334549997653c8449cb622484b9a2651a7e534722a9489390992252bd2de2f3918a20c9f18262a4e2e2ec62a8a852eaa2b04a294a62aa6823352d4c89f17a8324c5fd4d4f1d)
(br 95
(k 7 9 0x23a90a044edc2a921607395c456e8b0b78889d1f48b3188f962e1324e608b5388144b84c9418d9265469f08b2195d1b3413191d324458a6432162be8263a98a721c58a7d0b41890c2c85adc9f519212de66bd)
(k 8 13 0xd6c90b93550f5e8b54a9355486535516931aa24c54a733b4bd7a7b08b6291b48511283295ea1c8a9322c4d53e841b556a12f2945a7c8693f5488729d2a43c97126b529d3e27ca6a6b4f505336489f13eb521b335891142c96a7f414cc4fad443a9d7abb0b24559a27d8214590ca57a4bc90aab3515e4852b4589d29d3f296a8bd1849a9f499649214fc5192e9f252c927ead8587d26a6a93253a7c66c34869aa64a54878b68b2ba9e9b25a8b996af62242c9318a9910f5e8c14f96b2867ea71294f8d5579539fd063a4a4d926e8b18351ea66321635a26b99cc62d5a9587726d93331825e89d64840b24b61b35f238bd4ba4e2eb7))))
(k 8 16 0x4faec55abc9fa268b14ea32562ed8613f2351a26434c348d2b44e7245d2999b6445a7e22d134d93329d8620c9f51845c2cae9872b157331164fc8d764fca19635054f9191d95a66bb19aa31025ea469992947656c344db22fc66a3abb08b8991d95aac3e96aa31355d916c360c8457890b0c51d3590a968a4f490942a730c57a7e4f517418e90d2bc86cfe7626a64c8451e431d26b1908190ca59a464bd2429fd0434a2e2fd3f40949489425253fa0c74618c345ca5b2385352f4c912b458e15eca45157a5152a54c644ad1622cfe50495578bb9fc75831b1179591b25d8625d3630d4612ec36c91346c93226a32664ed1b4ab0d8213eab12ac315aa35a8c326a5acac66c2c4f8a361cec4855654ccd771525614f1d23a29d06a1cec9d921a7c8d335d88b1171311d53c6d363345eaed470f)))))))
(br 115
(br 138
(br 87
(k 8 16 0xeb27670a3290ac48ca6470a849db2419b699489951c75a8672242ebaa91759cb5a0894a5f534fc49cac75956649c4898c94add67fa8947524a0a8f672524e682a3d4d3f8c8eb56c66a7f79146498b571d9c5892e489f44e96b0d1c6a19a88da776727689d4c71cfc49cad6ed12aa908eba08e39c8ebac8d93858a59d1b1c68788f60d4c8dcfe321e4d925c8d26441a8d6e30c48912ab28c51b8e6abd26605366ccd761aca599b3f29666cdd331196ccedc620c3ed4c465633308368a8dd654ceb2532b0b59992975cd43e9d6344a15ac86269f0d23052144868cd692182e11832125711ac951305114c8b16c82eac44fb848691ebd17a998ca54324479ec5897e837588327c95a36cd2269eb05563ad134d959385414d5c64844fa7e4a5353eccc99c5c90a9d76a9)
(br 93
(k 8 14 0xa94849fa774153c94ad49d9472527695c5c9f89fca451cd49ad055225ca15e92a485118bccc9d9475cd064ec86d6d462d497c5d264a488863cca745ecb666eb2721b6c1286524949f27f3345d6229d210534fccd17649332742853f292db3738e22cd1264aca36b8a329d9a9b1c6286c658ca14992118228d53412774f3e929257214456a2768d9cc8f87f39d8ca3136e353c7421c95e1c5199c3ba5c58e425f17a3f9799f4cc3be1c978f8672b42ddb657d7a3f133908b18697c71a8b1f9f886cac6493b3b4ce1e2c59ec3)
(br 108
(k 7 10 0x106bf17e9f242b70f246666a726653b8c4fa3a2de269314e3c8d787a7e4fd2e2f6369b08d26e3616e1e234b7758c52549fadc86a6d2ec32165b875d2447d7446e2675d4d7a5251b549654a5598687b0c3b1954ac9e4c1908eb4853ea3)
(br 90
(k 8 14 0x1132dc959462fca34f8a35eb847088750aa436c9fb28715b45ec968a51499aaac430c73bf8d1ca8ada991d51b043ad323548ea25a21c266b450d27e688d175a7e53511c230d1d1898eb45120d28eb042cb844093eb19491d44cb1b8553411b60fb415483fc2ca9688a09fd83490a36d97a4f941548753acbd12249c75a22375345d2b0ce1dc9f51cd461cfdc213e7f13ea360ce4959c6498db12b474f24e9ce1e4ac9f998509832923a38a246baa52e2a426dc28e9e4618898eb049d51c846894f3ad559491d1869ba48db9c8eb36d3311)
(br 96
(k 8 12 0xe324c4991771b84399b671b34d717e4852922739558e144d2634586196ab38c65956e135c4f557133fccc24e562ae165152b618c329dc6257132c689b2c68a4ce3a589597c899ae7f1569f23eae26466aac93192e31a25eb0e669723e9f8bfab8a9998d1488ab35c5597f131a253c74fe17cc30bf5f1ae8e9fc8cc7c61a3d2f1b1a227ca765825a9dc64988724c9599c9da569761c3c5390f0fe46d031d1031121e3fa65a2277354852a344d70e1ce9433523749549390fb1d0fa97a1e47b84910ea9ab0d7a494c3236d70fe6187da0c75b64746bccc6bc9494a653ea3)
(br 102
(k 8 13 0xcb2fc5ce768325618d7e9792f47b0c68c4c6493e30d5a61f6e2b32fb789f44eaf531a2d5959526ea5265a5552d1a28bdbc4fd5c559873f39ccc688c9478e132468ca4e71b25a4e8b730c54922ad2d84fac49a98aa72c61c53a36e7eb739c3c29c6314ea6898a74191358c4c9369d878b711e71dd44fd8e6613f3342c3989f99aac5594edb38e7e7f1324798a2569955868b0c6da656232499548c349486a6494952d15b89946488ca55a971928c90b434db15a7f25247a5c68a9e55b1858b44689fca79a34b1a36314258956a22c494b444aa233529e92c3464b6d3a4a5111a243d3358cd4a9968952a51f33c64a3e36a3)
(k 8 14 0x65ab49499221a9365ac4a993e27c99498c94ae66b7135688714cd6244d32bf119689356d9212c61a385194452ac31966289b344c5588a727d7a2644c8e75324c40ccd6e4ac58c3c5bcbd1f16e8f61a5c3095127d397093926b4913e5ed05a230e222c49527e329107630c8f132bf318c33b847b0c4cafea620cc930cb76d85fb452a17ed11a2b1868c908661d446194e9d24a79909392ea792a68fc6d2d5e8bd4a52521aa99f44ea653ea31925b899899b64392a32cb7588d15f8a714ee113299ac4a1162d13c95352453dfd5f17c476ce246a695afc70c7c6ba3e36a9)))))))
(br 134
(br 108
(k 8 13 0x11f5cc9314ec328f5350c8ea9247d1dacd1492a9247d2ba8d2c9f89b7192f29e9bc8d465545ad0c5a9172316f2b5d96f116af18195a873f6189fd7c61a574d24abd28662ca5d7210b194862abdc648d432bb3b5d9252c4a8b44bd22c4ca9a9561c3c2f6aa23b3fa6a32595250bac92649dd36922569dc74d1af34da8c6c4a919b2871db451987632965ae86eb29671d3e2229e75133550e2b53165242cbb544af97a9b2a2a3d9466d545dd1488a5488b16b32d053526a6a1892abc92d452d5192149851d6ca3cec45cac5ed0d861233b1872b5d8a8a8f1d324a3a2f4d8d88eaec9b0eec317aaa98a5a95192abdc739)
(br 135
(k 7 12 0xa330c246a2b126ac52a24fe424e5a347162958b1ad9392a6a7290db5c89d3156e25b5912d51b4451a9c6dd3caca65624656325290a7468cb45b92f3f61b34909214e64a33cb724297618b924464a52a15392945aeca6a3a30c49cd5219c8a8936b92a49c8fa66ac6524e4eb68ad458a8e498eb4d8bd132cd2964dd3dc62f49dc6ca888b94c8c66b8d46495215d9295a471c84b52532d163392424ad4586af)
(br 102
(k 8 12 0x1654ecc1a52830855396ec328eaad4d432224d6a2a4d2c8ea3268d144a5754592951e7e5e537a8ce42aaaa2c529146a54e9294e494d8d165653710b29a892b52caca8ab72525ca14889c67e50c5a987234ad5f211624a68645c25622c913eb92c57652c95b0d23458c92c454a1648d43c38db42d23b7d8ca39199da86eb2b244539cf88fb7d2c44535464a94f8a96789b47d5d4628c54b8c90b0d5f2d23a35e321a31da89352a490b267226ac919e64b86931b)
(k 8 13 0x224a393f8eaa4a1125a093fa6ae4c92c65368a51677191ae8c9412a57224593392562ac4eafe3e4e58a4ed764ee52544a3c84a8ab73917657cb45f89cd45624ee524957773418b5d1d5b1b71b242abcac8f939629215d93f94dcc8f91f9ca5256d4b96e0d2651c2f63e3465b5b11f9cc6c4a4a79c8d14645dac65b3b1a2589834b63f4b5195127270d1c5da52a38bb4e4b5a8cec8f91fa3dac4b8b19f8b75f92957cac5da724e48f519514ad6d8648448563511199cb14485599cca49c98a4e49f35e428da565465347a99292431d1c2908d14b6535504fd053790a5b471418f959a393ba893f94cacd1a522be823169eaece686eb))))
(br 136
(br 108
(k 8 16 0x15313662a1d5f33ca993b9118a590fa35e4a5aae4588975a9c49e8b5949134793a52cbb9ba2c38d722eca59995329dd69f1d615e8719b4d718755f53a5555f536a65566e950e352e5a38e7230e1e596664948e9875516f4d90861dbc3f96eb9165acca6ba4cd3955499d36a6d10eb4f9a25545da2c50dd69f9490f2bb5f1ae57dd74da9899aee6f2b097619c629dd61d72129a4fccd771714e4cea627d7227cb5949334ad8627c5a9594fae5375d8eb2ee173f)
(br 135
(k 8 13 0xc30b961bac5d8e15393561b0495ad44d9465d8a36095358d4d618bb28ca4d3cfa574eb25ac14c977474a5d8c26ea74f5ab6c6a5924ce3230e9213ac319661da497d244ed66425444ed4cd595953275b695296305d6284c19192d4a8c36d8eb3045da746bd4cd595a2c949722eccb9f8cb3344cd76e39a8cd1d6bb9584c95394b345aae51d6da7c30d354ea7e4a65a4a49d758a31fc96a6aa726a96a758250c8b2a6c33aca9916a3578eb32d6ad1)
(br 117
(k 8 13 0x45c6495e5dc844d586a1cfc64a8f331519f93d908bb13ec927f2b99df49991f09564c8457ccede8f25e2b69620cc39f8959990b09f2cd649fa67191a299c590b17733beaaca5a1650d139e91f2d6a252c4e94a53c5cee4b51707d6ba5721409251af352945dad4a18d745e661ce7e23e438b26a92df53e4e52b2ba9ac7d0b24a29f1629edf4768ae44752d23f734192b14f8326b734994b8987d29c9ed2c8ecfd2da19170f258a7ca3a5666d525630e86555334fc9ccb5a235d2b51d025553f256adce44fcd1a1cb4b299289ab24d6424856256d7f334f94727f5b13f49cad1729155949174ae7a50ea25cd832ae8e2d455652b12aaa79c9475749aa438113994d3d599f9352569ccf470d1e9628e95b446bc5c39a7e49a7c95a566753)
(k 8 12 0x9f0b56d8c94a93738d3ebb13a4f92aaf1c638d2244d6a8b13e2dcdb1c75d6887d344db2566aa3292254d256549409296896d2d269525395884ae4b5912b4926b2930a9ace5424949f14647a55924d4b517651a7cd1146b1a5a26e7e815c90b32c4faac2ae667f13566a3a4e5c254e7e8b2164ad1da58cb2ae6622ca3aacc3aba5c9a8c94a9ae45c8127d7261861a9e3abb0fa4cc9cd2e6a326aa55d4b2ee4a3851d5a8c91c2754aa8c3a88d4ac50c8d162ad3e524794aabd8321))))
(br 140
(br 108
(k 7 13 0x12f5f492885aea8a1775f33d164953e2ed2b41147458a54ad342ee421c6bb968bb2ca9f9c8b1177414a667171d627a2de8b4111b52d3642a4aa459461d3562515024b4a2d04759238dd354a59e3ad129aa29535761e5255d96846f12d1304abd04b19c9453026898251563651472950666514a2d048da8b4d90af4a2921648eb38e3a27c99d14a8b16522a45c96f21186d124351a691d267452734d576833f)
(br 135
(k 8 15 0x1871f4a451a9c4bade2dd52b1272908a754b1492899245525144ecd492ca51d688d11b69aac462a453e4cd21344914ab344d57229c91548db4949dd3c4fccc8b58aec5664a30ce1a28a2aa35309f3868a96aa33f0dba2d26522a6a4d14a9cf676594a4c965e4fcdb8e92534446d8630e66929a230cd1968d190a723d17630e678f13992897619c45da2644d2e8b9ab0445aa634468b34a3a9f2d237399a896cd56526a95a493b3ac336b2e326a5eb0e7e54c8d9864e627474be42af)
(br 102
(k 7 13 0x2c5355449ece445d824d4c94eaa3331454189f998d74a6a647539a185da55873f12a8e89f255924c91d6444fa3ac14888b36ca958aa21c627d3aa513eb168cb4b69722c69f709331334e6da5389fabcd49cb149f977455898913f25214ca90aa6a55923449b93ab1116a93254b210bb5891f4d475cfc58a3db64d471d34a8ca5a226456cd453b252a2c4c94a5531b)
(k 8 14 0x7d1564589551b845d93f45b5c6a87d29d0228ceab912f5d9459fb0c38d1630d7644d56af1525348b192c3b1840c841cd2390ac4999414cd4aa9a288b36c54d9c9ccfe762ba9c95d4ab84ae8a32beee4b445cd6dad7189506ba316a625ca94e66b1326a548d196aa24d6733b23e3868e30d76274996b8b1488a925d5a2f6734560c6c8b9b62a49fc7efe4b41f6525763f7f4f981214c113e99a5a27d824a53354d7430e7a30e3e2dcaf99c84908952975264d815771b516492d5145cc8465c5c4ceba4ba7ca1a7a4f6364a67e5b4b155ca9d068a4844cd745fd1666a96b93350c4cd031713750e5a30e7ea2b6c60a2e45d3358a54267213e94e9f1439f921576664ce8aa95d95130c9b9772d0c36094354d163a24449962d123e53a7a2c6a2db18a4d5628b2665da7c46e3e2c6669eaa672eb))))
(br 142
(br 135
(k 8 13 0x286e328f292764a6a254462dee72db276b19a21a31b296e39c8dba8929accfc7097259d4f7189f1c6d1a8ab3351c66c8b914652a04b5af452a2c95618a8947546f367253551429197228d6354cf44aaf624e7e4fd0d6a365791c66ad0ca1ac661cf54e1c7670b571d0c94d55a226cb9176d528f450b94f943539354b8bb57b8e9f210d95d9214fd4e4859e10f5126c66a5ee1297350af6897a4fd0dc65cd5b2aa6dd8d3b94854ca4d125271b068a38c9b1b7251c7351b65dd157349)
(br 108
(k 8 13 0x12938c52dc72d272a8c6ca29432a6723aca9a08e3acc5c30d43a28af14b5fd0468d463652d5996cac26e8a28717282bd17ed1142a98d8a93465a344a99cd24a8a865ce5230e6e2a4c130253ca5415463646cd11a2c31a2e39c9493454196cfc216b513f9d2e8af25eea30d1b176b938e9a1531b2e4e39c82ee2475dd45ece48d9722d5c74d5b8a8a7ab512f750aa3a88b6291b38d6b4d15e54ce4e253c2a4ba544e21769a1d672b50cf8da9546143451167515e4fb1451871a8e969c92eb56090b1865391b5192ebd14e30d4230f8a326ea60a049f8a35f99e8b16a678a79f8d745aa494a569b8bb71a7d0b21)
(br 144
(k 8 13 0x214952be50e7e5f99e5055ea91463b89b1c50254ae42bf175ae7e6795ea112e558449f5462d4449428b0f295578618b75aa24aa9526a96a93948b746c4fa2c4a89f5aa8c9f93e9785875143171c6a793da0a2e8b12f5089557b0d7646c948d46b0554490b3a91b949f45b9519a93f85a8442d4f5d8b76194743538b6d3c5495741152a79f4a1c5c4b95e9cad485a46a762b04949c650c6e2bcc242c89c5c48eaf4f458c49744ab0450982852873953885252a1a844b946a910ab95a848eb2a114e57b0471b258662470b8c46eab29252acc2da2cd1a26194750e1628ac35d84295341156c3628a328661b0446b4451aa4a19439f93e57a854eeb)
(k 7 11 0x2a3394a494d244f682508a1505724e5924ac68ce445953291a254d259a254a0a928b28c9a8a9a08c5a28db346a2495179c9fc9293d5968a34529a88a945cb59ccfca0929a88d12a672af60c6c8d949544a2ce5c22174924a8bce454a1630d7645d8b41609453249589330e7e2862e51692c10c59f943a2a72a99488924c3f97f0b28a516a250e72a72de5a87f6693f54ca5a2eb))))
(br 135
(k 6 10 0x1554fca8cd52f16e4598622d3f53d1c8d8b74e8b79fb34a79461d6a726a8b12ec3aa85722cc3a2853d1e4ac11395392344d264d89726d8646d3926d46b51165e5519a92f92929276aaaf)
(k 8 13 0x2549f1c6558ab38e7e7f1571b10629c751569f35e9632ce39fa2c38cea29c936488f418ab4fa5ca7a725ad0625449a2d8655abc4cd2a35d6a5d49cad67a22c7d52eaa52c9f2bc4f8b545f545c8c4bd9a8bd92a8c94a6a3067a4ccc5a68af4a44589722e52a49d41de66a1a0eaa294810c34588b51845d750a75085558a35f95550d5e83a3849aa451ea68b9c857b443553a7d28e85a3e8b2664cd0622d26a74f9875744595e618af49d04a0a4a4cd25428bfaed1d2f95bac5155222c8114e548732bd56599588b1d6c12142aa8b6090b471832b4e4ea5344aea440a2451d259228b0b2aaa2943556af4714652c8ca392b35418eb5149fa8b0b1822053792929a6883a2d1c42a8b1712575cd53ecd)))))))
(br 136
(br 85
(br 107
(k 6 9 0x4cc99cb52117248c54245b62dd42bb2724f87d54e9e27cb5a089527e662449b234d38b86d2d532b110a5087d8a91f2172d4552293)
(br 80
(k 7 11 0x771fc4aa1caf18eb719a60a5a64a7c3493e1a6924cab44e89fb1c9f938db636a229ebe28d6ebb2528a8bb456e64cd2fa5929af8b727e5b4725a8a921349514569227d9231d331d0a736d0a49d514a891528bd31e2b39)
(br 71
(k 6 8 0x96b44689826d92136c6da165bcb736bb0fa8b9a24f851cb52ac91b636eca36c8b4286de152a54d178a94a30d6b39)
(br 134
(k 6 10 0x2c5073313353b0c99d4c58b8c5898225d331d12a58829948d1304b24b5215caec61a664cd5f5064219a9f2bc6196ebf9685fa6458ae6974710a5e8c13366a4a94a2c56b39)
(br 143
(k 7 12 0x4548aa5231d47c1a0ca393fb9a4ca0b8c5cdb39f93f93b0ca88bd5cd0654526519a6345c74b09f9098314e7e34e970b15d6a88727caf7195194cec8e94b4a583418439dd262fc77518bb252a72c58625caf69d6c8b890dfd3e5a4bf5d8af2fe7213e9d4fc58d459333)
(k 8 13 0x9929c61cfc42d7ec72167089d5f8ad44d0e2751551b446689d688ad60c848aa7adb1324189920cfe324bf20d3d17e41ccd3a20d26184d115e4ea662a2bc951329f71d9c2556e3450e28c5d8bb9fa1c4aadc48a9cbe2f48b21ca3a9cfe2744eb4439a732112294b6c8aaf57e18258af45a9828c9a6d11228b132955785d2646719256d463daec649b4324f6871a248b545899221d7e6a89aa75a221cbb1aab19f8bb6d8b990de4898bf9997d3a89b3f9535888e8945ea32591935d235c76728e49d7628e162669d3b90b0d29d2157e4d84e97c4e9dc9b7189953e2d3e7d))))))
(br 95
(br 91
(k 7 12 0xb93852925251d6112f29958b91cc70d84b2ca67e2c4a79aa7c27447902998aa169e84ed744ea044ecd652db2522766a4f50b6d8874a4e1908b9275292a6a715ab195a2c2c91e951728a9252d652bd296a1a7650d558593b4e65254c9db0d43a3894a769f2f4959993b29c9930d414cd630d)
(br 97
(k 7 12 0x951324aa8c47a1a94a7c38ad4b91721c48d4cc47c553227c46b0753439614d50d9d95509f4ccd45cb4d1913e7113e97902555168d94a744fa7627eaa56899a38a3c35212aa5acfdb213e9d17b6f4a44fa8f0d35c2c4ae529d8812f4db29848a7cd21cc8113a94a7eb64d6322750d4aa9c4c93b5c9212f48aa673ba988116adb2f48b948b52461ab1)
(k 8 14 0xe64192f4ee669f28e871fc4395129d3f1514e4363a568b94368e2d6ab0b26a2769d3e81f66a9d4c86b27c299ed8e4a44f9ec27652870a34ec2da20fa9d4ab2451e524092a45894cbc86cecf628f0d11e53b445aa54b7a2e1612335136346be9dd4c4c8c70d0873189d389214dca53eb11536c8a31b27f16ab1978b5294a714a8698c8aa5249d6a31e5a14d167b25222d4643686456a64b85897244c707a4ac349296a42ca53e5752514e56a050ebd27e23b3fb591f5850da59299d95152c9dca45893a3f9cee62d75513a58cac5393a2e561a8a7b4b6984ee644edbc85d8490c344cca4604b52c6aa8e95f9c94c4e8be2d50da889db389d4590c5895a9d98c4be562c6728e993aab4e862e4bb27ab12aa3ea76264fc9ad444594f3d13e4e56253ca4274a61fda639c56a6db)))
(br 75
(br 144
(k 8 17 0xb130c52a1494ac29e85ec550a565296a8b93864a4a855528c99a93d3445bc5ca713ec3c38b73446cb0c8ea9eea7916e33572364b1188b72e44f92ac33cd44bda4e49d818a913caa4a5566a2948d173352691736d3628525409591b64ae54d51b68b90f2519335cc8c31c69f22e53ab52b192589346395b6b2070e102b72c4a7ba8813650d16e53a5458b6ea29d26634517af95535d1d9790b30e3e47b4c5e96e29c935c94221eb76c8b730d628b13e4590d2556e5ac9ba992b1a4a1a3f5b26a956189f56c958b84fd654f4765eaf)
(k 8 18 0x12f47c6dd446496e29d62cd23e57aa2b509f5b97ad92164a4e33c90d4aea269935458bb36c869a6cd488db2552b26a94a56cd2aa6da57514e8276535d5d46d987515a89f4352b6cc9ca48d227d2f5d4ce2526caf227f1e4516ec942c6d9a27126a948ad29ede38e979917a61dd4f216ec916ead25e8faec4f8d1bd8eeb0d545bd1c6daa6285872b4e8c32544c986dba8917256a39fc63ada8ecbc8bc7c8f6989794358b44a1a7cbd11e9557c549a97a6c95336ea24bc61a7c6196e9513661926db4e8b74589ab452b57c3c68a2e45d2b6c8a7454b51ae6716e42db279ba8b718e8baec5b8c95da7c8bab45b8fe97d1c3f96f2b4e9412f49522e5bb64b55791717b4735da64bca39af0d12aa9caea333))
(br 135
(br 94
(k 6 10 0xd925a978c16189330d5e5ad4e4bd474fb8cce89f8f896a9c9b2a6e3aa89b6b8a738c8150ca42c94228652d512624d6e4553eb9)
(k 8 14 0xd70d95b9f428d6e35526a71c2478a13050ec32a69da8e20d5e4bd5322b3b47894a76af2768f3d8d528c6ad1d3b14e51d293665e47e3227582c343b442e5c60e6499f439b445ca659254d3b1c657b44b51c69929d622ecaf2d4a76a8af10f59286958e39ab3494a8c35a764d5c649cbc388a37089d43a9b21618c32a661c84a99464ed872b22a6594f355ba7c5792624daa24c9d23d864ac9f5894f51c58d0c53abb2b1469f5ba2c579822ecd1648e358959465aa2b4d1183214acb58e14e9196aabc4adc2a71c66ca2a9f12d68863534e190a3d8619250a74acb5461a3d6e95176589364a49b2529308d4eaed0e30c9daec97a8c45a6d1e2ec7f0e24eb0c8fa0c47a8c1ad6a2ecfa45a4d3e4d447cec58a5751256a5c5461cf56edb))
(br 105
(k 8 13 0x4746ccac8ba8f390b795a8621e8f151392c56f332829c941a389cade5624c4097a1e58eb799dfca9a866693da58a731e2a24cb736cc79c853b6c53ac48bb5424cad4098eb72fd7c42db632d7a4ac519264a536bd438816b88e9fc4ea6c52a669363cbc4592f4cd266b89945caf932db42c99a429353c7c499472b4859dc4e8d956a2c56942935b8b724dae1b69d11758b5450937532f26bca50e21c992430b24285ac44ca2e43b0c5562e4ad3945adc4f656356aa4f672db53cfc5a89930c49add8e21ab730cee24c990993d90e19d26b168852c5cc3115388c7a696b90a4c49adc4ca52875eabc6891f6d88b4548fb6e724bc4cadc8b1870d34494a3edbaa9ae8f)
(br 165
(br 65
(k 6 9 0x47ca707f28d3ecb2667089b267355444fb868e4d50d146e19dabc17a9f24e76384c98bb1c4d91f4f96f0af4353892a3d46db)
(k 8 16 0x12f1c25ea7ca714624c5f4f8d128d4edb0fa51c51c8451cac60cd53e13ec113ecd3561a54d331b2938b83ab044eb24d54a9b64bc519fc6ca7d7ab713a5386328d3e27cd933456ad56ecb1c63587f5b8e35551e1ac4fb8d362d533266b74993d4cce353b1c898bd3849fcbc70c5cb3ced260fae318f434f8a31a2e3438c72f4639c72f2674717b3b5babc3253e538589469f659531965ea1c2c431b8c9e9c8e38aa7d5e26c3d94c2653ee344d8e27c950e33b86357a6ca18c654ca627e267b09f71b2c408d913353b353e7309f9289f4c94ea35b89b29c4f91f53a8db61f12653835a728f13e9b24ca99c638d26a76389f13e5eb644ea2ec71755466661d2fa9939a1b344f8a638cd94c875474fa4ac752869f53b056e51c9f6589327c43a76d51829d89fa9a8ee113635af453dc627c9b9986ba1add5e5b))
(br 175
(k 7 12 0xcb176db13eb709f4fd7618d8e27ca714c636d86ca2b5d1b666a9c6ca72b51b3415bd0c6d96e36e1a434db968b734495a9e4236cb78aa8c659ae35cbb4f917478bb574d95bc4c9f93626d15162a76d919273294f493a7ed919b155b90b1826363d4c42c932867f4f8cd2d4bd5389922d130fea313e9b6b85f45c8b8be8713f68a2e8f1436da9d7622e8716294a7d9645d932432b2533b1b68fd0d8e83)
(br 65
(br 215
(k 7 10 0x2f457ca4e12268726a899c29315e59d263450e22b67335594fcec4384f29e7e50d293855e254cd4f9433851ec312a898c730cc6388c15b51a45521708af44d37171519f93f23e764fe566553b5ae8627e26db1826d93f1fd4e2ed3f4794347d0e27daf0b)
(br 205
(k 7 12 0x4ec27a2f1f1fc33427c8495619174ed8e4ed462d7296da7c4f8b18b96b618bb163192728d38676af2e651a2645c4ca7e66d727a8b9272367627cdb95ad64fc9f85a9c6a9925ad866d8bb4cc61c861644d1a31e9fb0e4e4e5c28f)
(k 8 12 0x1628f16263a7e9f1768711e9fa4cb594e252879f92b47c8fa7f6b1933b4f98d4e4b5d551ec327e1c58627d0e50d4e27daf4729e3f96d468c38c92170c5ccca7e4fd3ba89438a87127c7f94b6c30cb3dfe4e4cd8e2677f3f886c9d335bd1e51cbda872110ab7ccc95c555e38d43326a1c8463adf1513e63ccc21ca76196b6da17278f87b2bc9da27171268bd1d0ba7858cec9dd1d0b272aca3a274b129e4ec318e30d3e4ed4edb9ff0c4795e38ca34f9354998f4549db1c95a7ea71434feaa8f13fb58959da7d864fc7f07e9f8fea72869fa268f23e94a7db60ad2958671a7c5fe7ea78588acec9dcfe2f87)))
(br 205
(k 7 11 0x4bc6391e5395f3b2ae4f88aabc9f9d9672bed6c327e4e53d1c68aa552f9d99347ed648656930d65091e5653d5397925e7d434a122e8f5b89f2edae1c3214f49aa329557ccc4994f4cd3f1368bcbd6e1833f13a7f539333653e266b736d1e5bc71ce49aa3a4dc555f531ae4bc7b578c74790b4cd3f13)
(k 8 15 0x4bc4fdac1ad3e1acaf53cec1f92d21a6aa55214f95f5b16e8bb8c4f9214b54e186c721697a7cc1cfc5393edbaa92159cdbc688b6b89f95d0ca1a5e274a70d69f23c71abe2a27d4f29e4e5551d9fd4ce1b06216a62579360ce39689f36c4c9926ca562a23b534ae42930a14995e47c4c50ea68b893a391716f47bf89d276c7186a78f8a710e8b8bb49c851314edb9f89324e54e42669334a9b6b7a793b0d6234328ce851dc94a1d4e4e4cd48576484956cb0c4a95a364ee6b88fb84b7539cc359972dcbe2dd4e9344d3e11adb176d518ee11b27190d99add1f73))))))))))
(br 142
(br 100
(br 104
(k 6 10 0x5da447915e60599a485547c57a44a9a0c5448a4a2ed253c95315e549ad1f147432862b39051cb4f247cbf17e971c6bb2526aabe2a46ce32bc4a8e38faad23510a32bcc22a2972bcda548b1254f321)
(k 8 14 0x314d510edb15a5892147d2e3856e5fa544b5156a9c618252c852b9488fcd5569f25e558e34553e8f92957b1c5791f718ab47ee624c7f2bea61ccd91364f92ee30a13f9b2830e671a4c8a17ab71c72f47c364938d8ce3c9fc63abcc227cd92bce12aa6aca4b0c6425543491c68fce4fa25a9fcbc9fc7caf27ea4a728aa7d87171b233aa22f63e2f4c79f8c52f4c7578b7126af47c6393e5791463a3e364fe31d5e618b889554c5092a53542fe762489f2fd6e853e8bf1216a8e39a91f8aa7cc761d044f83e8bb42d0ac1336d25a71a3048cb66ea38c5850abaaf45daa471d267220470cd52b142dba8c946ca2a1126acfc44cd53e2dd2a58444d057a1cc8aa3e8916ee325e9363929959152454130462d848ab862e99))
(br 112
(br 73
(k 7 11 0x284a91a6285568714258adc6da9655a9c32d4e34d6e4f1325090b538c3116ab4393d4bc7c508a332d0e4b94145d6e7f16b6192e4856e2f54b28f2153c3c28ef22d94b859392c69a344a7356429f106bc94b4f4b62d4a0ce69a2546538c4aaad0e3144298ec315ad127ea745e42af)
(br 91
(k 6 9 0x264854644c943390c342942484a2aa5132917a4e55e264fe2645aa6e7e52d3ee32765f8bd3fa1e0f55e264af4fc544a89557942b12568688b6588b28d7a2fc94cfe764e542a7)
(br 154
(k 6 10 0x1795244895f5115f3d0a34383bb3457ad53ee30bfbc90e3f94550d1225d4371c7cb095232d414c8af2ac71a8e73151c647d458c915b09493344aa66a2514e39c97990a9c336d22ae32bc8ab2be72c5)
(k 8 13 0x1a6242a71fa1f3f1fc9093d8b956af07f4bcf62bd0e2bd1f558d14858617e5ab4460af45fa5ec70bf4493f52d4e4fd0d58a7c53c5c568894f9172ad4f2125dac5095622c952b49b10aab5f8bf224a323eab438bf1fd2e435292c5154f8bd4953b1a6526871f1fc3d9869f0c342cfd4edb1524f8ea3f9691fe3e2d4ad718b52662a28d21454a9448908ceab6294b244a4aa24f68ac11494a68a36ea2b528aa9454516932153a04a889fb3692949514a5a227f495a94d54c9fd44aa95e27d97215849f95590d26d65154928aaaa975113f5398b39928a927246e92db0b59c929a2b44a2c346299721bc8a5cfc609fc485869f27290abe2e28d1f152971525a94955afc85962719b69f11668a2e484c1618e34f91547cc555abe8347))))
(br 140
(k 8 11 0xd123f4513f2d1a24f9533f1b25d4d99f8d35245fb668a47c9f96ac45888113e49ac4995a89b116ab27c68a4d8215a8fd14b0da440a3ec154b545aa528b89dd4682146bb15aa727e936891f29c4f92e935892925255c7c932c33b54b6c27f418b91722f9934c86a9c6cd05824a53d5846cd046ab05525045fc2d322770b36c9fa7a9cc5d62b70e23c8bb42d2224c4aa9c5389f42a045db544f94ea19d5822445a94a9f6c8af2dca4ca45390e698e31f27e5fc2ca0b153212e81272d136c5aa5562c3)
(br 108
(k 8 13 0x2ec9f13ebf0bb8b9399288727c9c93e4ba092150442e92a089f9092ed6644d124a8b92d16cf749113414850222ed10729fac9594e44f95b4115f215291b35c57c34a094ee314e8149af4b5ab24f444a9e424a521608ad4acc8cfe82242bf2429f2d65a89fa0cfe164bd3d2be54e7aa6c84909633915e9f89f306fa59d1a27ebf5927e4fabf418badc389462657e284a3438991468d53875294934b8bf2b2a725e8fc5c43d2f0d09e8797f214089350c51d46bf14649a1c5794a9711aa75e8a74bd1f21aaf3b825d5e25d215fa3f5b1622657f453051643c938719fa56216432917a71921398854acd15248bc8503450ae1dce62fc71409c75324e518c190c353ec3)
(br 104
(k 8 17 0x675415647512a8129452ac4578a35d9626316212ea11c6af31d0c284ea588b128502528752948e43c9f2fcc7270ee2fcaf2b71f5393947d624fd26d312e1e56227c795d8c127739123418fa527111260a52a089f2c465a9c939c89f90a34a193e6363e5395b5d9454b4a3926b5589755862a1c68ace460d664222438d3e4cc5682162e32434747c4094e2053315a492128ac12d4a3c5652bd16227d4e514ab2c49fa9ea227c588ff4912658d45418a94552cb9a76ab8f851c9c53a3e50d0c518e351182a994b6c2a55e2655923e8aaa68250caf1c7270798a9fc50aa69249c8a98343126a99481fdb64ae2448d64286f257eb27922a9926ac48b13fd24a18ff29a8b542acbb4395550cba9324f53861a1c96a9e3e31ca11568fa9cfe4a5411875f52c6da0c5492d9a877a3aad3e5242acb65ecb496cec94c7d7f0b)
(br 96
(k 8 12 0x42c9f8fe1d48a459492bcfb17216196bd42ed62dcaf8ba9c4f95e2ab693c8579e6b242cb1a4b0c8f92f7190d5d886d1c4db6c4fb0c54e7ab78b8ab36c7194eb730e4b3917a6a8bf26da654eae4c885c845e90b6b53889af44d93ea8b6cd5929131529323eab2c44f96fa3b5441b6c4daca5cd4eb78b8732aab7d15395a8a328445adc97b1c42abc495124194e65a7d87290454ed0e4a4a94991f28d564a53e4fc9f17628d7eab1524fac61652455c7c43a927f18a94aa33f27db61768747ca49fc4cabc58a7daa27e4faf49eabc9fcec9f9772d5b92911f43cfc949769f0b19cabd8741)
(k 8 13 0x21b4d1b64f8995ed1436d6b3922e24ebd9f927a4cb49c9331511740b345653da299a45ccd15f154e6c2264a4a7b454e438af2a4ec56236ca2c5ca725eb508b34e8a54ccd9f945336369ce0487a73615093f49c54db73951515a0aa45e9492bccd12741458790c23c9c445a246ad262e21c8b25c499164aabd861e46dde4891ab4953862af4628bd9f95e2bcfa42d174108b5e93e176b757c5c6a88b2dd7a24e2ea75487b2f64faf458866a1c97878ab25e5e254c75785eb8d154fb0c5b8893150e36caa937ceaf43dd244bdccfe54d4b9789fca5152c53e30d5f1716e558838b8bdaf8b7b78cb2dc5b9fe7e1d4bd878bb22d3e57a9d4321)))))))
(br 134
(br 139
(k 7 11 0x4a49caf4a38e3a2b8431dc24e56e354a2b84f34b21628f294d58627cb74adc2cd28a9a939609596c8e18ca54a38c1126d71c2a78f98334e9e52c50a4cfe24d3947b6c5b9864cd2e1c2834f9194a46cab2516829cdfc6a25b291aea6d2494d0457ce4c24a4cd514d916f395c9594e499a7c8ca72912329cb5ea6504d8ce51ab1)
(br 109
(k 8 11 0x1272ab2d4dc8f926257510fe5fb44c19c90f4e63227d2b22b47555c335155af8abcd4b9cdc9098747b58a129e51d54ac8b9a7d1cafce68650cb9ce4d735660d1ea64dd472bf432a73995ca490a5a55515287392872d948b52aac117ed14666a17e4896f4723f2b555c3412322aae1504a0ce62a29b3914570d2470a33592ba274c3a2a97418f91f24c2e62ad126b392aa9cd04b289f29cb6504ee27cd749c66a22f2c4d455952468a9b39a384cc5470d745461f5713e54ca1a8983aec9c5d93eaa9ae3068f2d1a2509735889360ce6533b)
(br 106
(k 6 10 0x9f5544f9779584fa4ea62a4a11829f2e89f14ac31f483291ae305770b1c2386b213e24d1729909e448682464a59a8af1569f2dc1e642292429714f29642546b3479489716f4785ac46087590a3295)
(k 8 13 0xc72fc8aac4a0a52b725a4667e5354993a66c3242253215e9194a56e4a494d348f97b4158b5c5f8a314f4630c93c593630d0624c999278b16e5320efe30cb1252bdc68b16baec2a642242d136586252a8b656e564c4b62a6ca453b4563552b2a093325a5ed0499d3642242ab29ca0afda3470af2856e498af22ab724e6a544af2b2a2b0c3595153951adadc58a4e7619a2fe7f292524a6a2608e34ce8b3b2428fd0452893b0e6a4a461c7e770f4f9492948fd6493312494c322a92d16b24cd25a4cec5e9864996e4ed494fca429921c5aaf4125249529a8cd6aa2eeb70af6192630d3f3516e316a6316bf412a2454b14f9515b9273b959254dc9594d516c2516b2a4ceccc9725a579b0a9335266574cd186bf2c7065355d16f77909514feb329156588a34b842c8468d2d5e514c323e42aad7e2529f2532b5bd068ee1))))
(br 140
(br 139
(k 8 14 0x32c6196e7d1215bd9c565871f266384d58f92d4cece2168fb846dac496a671aad25a4b65251521a08b92a4a2b05aa1f46b588db28a6dac71a1571327e8327ec327eabccf36bb1225895d243671f66a484d94b54a23d2d9298125a99a3c96d9d2a5754d6295d3149ea3e56e9b2115647d3e1f58e5bcb4336ba9eccefe54c9ecfcb5cb55d2c35752cabaa662ebb33cd937524aca9b2d2de89d2cbaabb33c6b245c8af5293321d26314abccd536191f6d8b2a9452b8499a649e93eb15b95347d332a73d64ce44c89344db62e48fa66a928a996a9334a445902b925214ad94f529a0aa440b0455a66995b89316e9da045b9aaa92669f58885a0cc19229313b9ea53532962ac83aeccd92d7)
(br 109
(k 8 13 0x2172f28b2928254d43858bb94892c2d2f19329428a5c2cef491926ba7e3246b186bb978a1c54a5a9f659a860b24bb29e532d2862d67a9f8a6a86b5d7cb5cfca1d3e6a21c4f90f352724fb8682574d321ec32e685d7cc1d3d4394943316b7a52a397c7c9f8c74fe5a64c90b868229d5321f3f52c8fd3e6a25a5459146ee73f2ba9fd3c6093e649af539491552d49226a5cb51f97a4c8a854a24c1b1434ac4d628b7318b4322a58b0ca38f9292a29f92d545077313e4a67e59e922c66ac328a9cd0c3ba8d765fca8aec61ce54e5148fd9c879af352e6a8cfca8a2a9c9416bd4d273b)
(br 106
(k 7 13 0xa922a90cbc4ae3468a421839fa1cb727b5f9aa5f9b0e1688a91a297aef363471aad29a4aa521f51f979670fb2f26697aef364871a9f27e3452197a5226ad12ce58c548fa5f2126ac1cd92fc6b24242c31869f13eb79a94b344c1cfe764d521176d197c3c4be424a492cbc5590e24c87cda1f355484cac53ed7)
(k 8 14 0x14130463a4a6066a9f24a9aaa48a8bf2b72fae915a8b44948a54cd862956e5889fb0e3e18e54d0463d358d5689fcd49fca494a6ac318eb7186a51a29a952b15d88119a9924224d52b114aa689f9aaddae17eab57c61922276824b6c2215824b642c712121586494913e92d215329f1353e8776193295242215828d94f9faa442893639212cb2d1738d2cb9b4783ea7455a44a91865da153ed164c2c2bcb723f3b4bd2a30d3b688a315e52926454b7276af2973657521bfb1c57a6aae8af90b44909465b94a956487b133cf96ac312ab718644d8f41162499333452a24d8f3b26a63cbe724e458a16d126a85c855a5753348435e2c9da5f671024cd267d27e8ac7c9fa3ead23e10b3f9491f9d93597c3c3e84ecd59a47e423462ac922a61857b8ca2ac67638cb1a08e397ce53ee1))))
(br 138
(br 139
(br 87
(k 7 10 0x9b1acab0c97098c6491a4d843b25522347b1aa9f2b68770a0c909aa26487709294856ed30e1698e15b4c7531a65589f648952a56e242c72768f70a4c47aaa23e6e2555969847b851a56e6a3658a5bd6ec3)
(k 8 14 0x12b12f672c2b3a84c512a68d54d714e638c95bd3c71976558375bc64b1c69b5d265bcd318667438c31b265a4d2e15c4da1caa87750a5c7e2b454b2469b5cb78ce87256972fcbc9c956285264e5ae30d0e21c4e9b3592df215384ed64add0456977214bc7c5894e2c52f1a76f1a74fce9291aa7091b9c8bd94e05422dcb91b72917ad1b28bd1ae63a4ee642cd32aab39af6f2ca6baab5f26b4fa48bd0f2b76c8a72ac639c2938f9fc68941217494a4689538d649752dca7c6e7209d5d96ec91b6b11b65bb86aa52c836ba3c6c9924bc55dd4ce385294846c8e33f8ce32cc34be646a987753c9412aaa0b8461883659272112f49ca53a4d5411729b2de5a9f))
(br 109
(k 8 15 0xbd1273515551e764ee3e47d27512ea5554e2ab3b4c95592d644fa3e27eab4124a27ea249d3b4d6921c29ac6c8fa752d0bb511c32525e9a9498d893a8a5a992764de6aa9a92c3a0b242fd2f4c9615393b50d869293b286b0cd553a0ce49784ae6b2d26a4fa4caaa3e50d5564ceea235449a3f35236a9cee922f51f2a73b13f2f9c89d23e8725e9a93ba2a7c4f8fe97a5c979528fa0b446aa8257e6a2d71f498d1102795e941a4c84a089f5884c9c29d1935115250562699d8b0ae426b44b19686ba5c4cc3c4dcbc4b9a67f5e88dad49d17e3e91eb91864cb245c9465148f5389d4fb444c9a63c9398daa50a4ac61c3c8f2567f28e95a7c9dcbd2729)
(br 106
(k 7 11 0xe126b4125e858d127e524a5c3212429489f54929649214bda25d2529a9922a4c990870a9290cd4326432942ca89326489394cbda2870af9a92f95a924bd59949252f44f9427d1354fb0e42544c32d321689e49a94754caccae5226ad1a094732450ab329a48b92845057250e753d52642b1)
(br 112
(k 8 14 0x4bd39276978aba3d04ac97564941aa91b4be72c723628f5197842e0d2f44e52286a5abe8227694b244e93b57d5497ce58e2bd1b13e4b20493252aca36a32828d87d4fadc1d5a64a52f57844ca4f24e636855ed4c24eaa4a52f2eb415657a4a4a0b24932534768d74699293c94727e3e4a54113f476594127d2650c5c9534710a9f15250c9f42ca44293328d925b6724fcbd5f21157b09612bd32544c312a1d682346a29964864a83750a9a0a645e95259d434fd868e2aca309557a4c5398e20d52991569119f19eea24d1fa88d1106b557a7e733515e31d6e2bd2628c854f86595f614e48f95e999a8a32bc51b0c6195eb714761a7e5e4a4c39a2aed46772b)
(k 7 10 0x9f172bd19aa0a42c72a4bc94249c4fd0d7254499b6b4496abaa992d9a899175a0af4a0aa69231cbd17aa99494128254d25b2282d90fa1fcad699293caf457eb230cd3a0d26422044fd1c5fb0c508bf5c8a3c0929546da0ee8f48b245192f4394e38d294faf4478bf4fac5a30b)))))
(br 87
(k 7 12 0x13ee3314bca3e62cbd1728e2dede51d5230d2e54e7212ec349494b2ad1979371ab471ab338b8d525cb7aa442e0539a0d5454a3ea4949948aae05498bcf45ad16618c52acb730e8230d3326d5197d343093925c6a8974a5e4c2ce6ea2a4a8c3cc9173393686108956aa46a89356a5d3b35)
(br 164
(k 6 9 0x1292837525e9515a95b548f89f2f3418594f25167929174a9476acf4a0ace216874d2a64a65e8ba174517e5e8b129c47a4ca61634117f0b08560ca50e38d0b45c2158329d28a9275ab55)
(br 73
(k 7 12 0x554c518a95979a295313f474ceab2913e3587f43c9f3e89f4cece43d8a2b4c1356ab3526628f8b27e87aac5c71b3a3590f183353e8976294f13e53b8cd5aaaf45ad6e6189f43c8793f35a38ad12e9f8bb2c94a1630b4142d17a28a3da453ae66a21c9729e7a25ca718687356ab1f)
(k 8 12 0xd113f2916e556528928aaac2c4a6864a4893ea9caaa9a2e68ab11122151628cf2c5112495753e86bb3929079949a27daa8894ad0f62e3c295162b52e4e5462255222ca3146c536929314aacfd0a14e52ae591224d13ce04a395d0eb8b3eace4d54111329aa92951e861d4a343d8b7328e9c95b32454d1d5a29f4121f5127287d664a50cc31a671e1461a04a0d468a11ec3192971569fa69414e461b252b297479e8a9253a96446090a891aa63de48ba5ea39b79f18e69e146396f61dac3065351aac7c58a822a35f4f96b2b6b5ca44fd058629a9f13ec30774f9873514525d3e27d6e61d068e2aaad23ec920c7191f4cd3a58a7e2e27cc52c53318695e3ca2eac4fc7e5ecb)))))))))))
(br 136
(br 99
(br 143
(k 7 12 0x14b51cb8cfc649ae4a6e252e8f5d24a51ef2286ca94da493955918998694b325274f9473242fe8f7514f6960a744653d3025fc8fa588fb7cfc3594f271871bba91951c4a6e2a3aab3f122c5c6ca4a5327aead4a389da58b35acc5d5d439f9478db34a5aaaa089f24cbb324c2d55a23258627d492875f4589f1a250d554f21)
(br 107
(k 5 7 0x13332eaacc44fc4c928c25256a4ccbc9691324d3e5d65f5727a6a9135595344d9347)
(k 8 13 0x98a3c559a68c94b98cfd27192aacbc4f8b8a7c9aab4a4a331d263559f87f27e8ea725e5ea8e11d9ea633f12d98d1ea6157274fc4ccbd664bc9f21b479989d62c4794798a6c3597ad3136a3d4c25c8f4f4d61acabc584fcfc55d1d37330b59fa4e24ac997acecebf11e9897f524ad262a4dc4aea7b559789f3252fa3b8c5fe9652d33ab8a596e9f2ecc916aaed564e15aab52cd390e5313e264c1d399c5aa82304fe4fadc459325556a8f2ba2cd57579f89fd749fd5d55978a12d62996f211325cb34baabab4b045c932b5a3c4c5751bbf92dab97127d1d556be534bf25b4b2b296c749695d4b6624b453ad63257627712ba86d567e5654b2335f14bae95f96a437124296a7f55978b7a7c3a9321732d70971265ce2e53d5eafc9693d53d7c96cbe8f43)))
(br 107
(br 144
(k 7 11 0x14747c478b94f8c14d8b9528c150c9486a3e50d5392d3c23c9724a9b24aa129879434d330961183255254344cfb3328e2e64a46cc2304bf26cbad3cfb4124ea38c88c473434a1a7eba14c87a09532dc3faccaf9b743a7a2c2e4e94961e26e4ea3899c34a8c9491aab3da794f2b63ea7)
(k 8 15 0x25e8faac9eba498b24a8a642d6629eca4a19414f70a5054fcc93d2e57a132bf29c64b548ad84969828f11ba7ca6ba5054dbd93d4a49792999d3d4db8b6ca192d879319392727eae57533a7899afd0f2674f5e93349c93ad487a4e27eaf2d6dd4c4cd824cd1b5a93d8a9332ba48ad498b0448c557a24ec12ba608b9a8ad4a89a71559d24668d58f8739790fa795143c6c932b515ac14552d5e8bb22a9712e9929db623f1b26696aacd54a894c4cb334c89ccd1525f2d4fcd4a8aaa366d25a54d98935a489f29f2354e8e2ce7651d311673b29f418d89f57c2d53f5713f471762651b668ab2c5b259ca8df51957d6a36cbf60d3e6628ebf28e1dd19aba7ca0a3e5b0d))
(br 115
(br 89
(k 7 14 0xad2146ca9294ad4bfa2a5693daa93d87a74a9a2c4e90f5ab54b716a4b61e27ed1aaae4495a227ee227a8552e1e8e8a5d4d5ac108b3a89f0f245931589268f116d5a9972304d994b2427a1e99a3e53d3f14f3d2b686bb29e2ec5549e8f2269d2aea64c4afd2d3f868852ec8ad5652bf)
(k 8 13 0x59c773463069ea1a3cc986b1de2644e86344b12e51e9f2ae4fe8627e9e9b1722e4c14f91e0fe9bad933a787720c93306a38faac2653e17e9e13264a7d3627cc947adc4fe8664e3ebb252a9885455924f515a39498e92d46eaa2ceb92871b29f292cf536d93d2529f2629eb6e7e19499dc48729e4faac64aab299a953554a3943aac7cb896f5c94fa9c944e92a45cf6422bf4354c5aa4250d23710e15c64654521898e1a9921a1d1c519295053a265162649f5a8b938523551434c89fa656b1d2a6a1aee1abf0795a96e484a3b35724953d4d582263531334189951d9d7e24c9ea8c94c8e3e4344f2aadb0ae5f921afd4c4d4e64a4c141a7c2b90dbfae28eaab3fa193113f94c8c9fe0c87a7f532af3335e2e93548a8f43a789ea8d4320c932ba4fcfc3fc3451cd6b6a7))
(br 91
(k 8 12 0x15b23a6496751e1a5566254d4789afcaa8b3b38bfad8bd28ebf89a7c86aaa2fcad27d668f266167356495daa90d226bda3d3c69a9e26cd3192ab898bd989332772d09d8cdc45c9b2435314fd54aa96aad2aa56ea68d92355c744592ac921a6188b89a7b475fcfc399134a53e38c4cacc9f9a8bb32459d0e4227d351c6a52e44a6bb134f44fd0c9f96b315e94313371226a1d5433532ad2edb72f2624f5534848ca7b3fad89f484bd24a5fce655d3eb3a19213425e95c9a8e95ee2c539826d24a9913698b6e9f0f)
(br 83
(k 8 12 0x13f2ec71c8450e424a8b524d66d509f7192126487b3b0c335c669986b1286608794592d27d6659d865daf490a9259d8627d622e5295e8d354c9193e672fe30c564a4cf6b182ae99b1b1166197a274bb2d8c32f757439fafc99a7e53d5b4f88f53d5f2b69faa93f53e8e66d762674917f5b13f4f74855a7c99afce317e4b53f5b28f4f9294b14bbf95daad9cbf94627d674f28e30cd34fd6cc7b8e63271b66a8db27cb3156bb1b69ad453a52c346977527e8dda44fa8f5d60814e7f0d14b2946d9a292556524ee1b4b1466ac9c5c956555a73f122aac6d6a5b55d51ca1a6a9f2baad166bb13a8d94394d56431f)
(br 95
(br 75
(k 6 10 0x554e94c492d6c59b8c71aaaa3d3c649762f55faac4c909434653da88b14589936d3a2ce370f18627e6a30d1b868b55e8bd1732513ec30f64fa2e431f186454b55e91f496424556f0d71b4a5b72f)
(br 67
(k 7 10 0x4d49d95671c95132862c6324ee9236e7b0f13ea49439089f2ae6a245135ecbcaa93547632156c32d67a2752789cfc619b64fd1e49d217189f4fe5252d5643d558dc7c13b354f9164852a47cab688e9162e32ad7b47)
(br 163
(k 7 10 0x113434ab5ec61cfc4f957532d691a2c709864a87f5e94b0d76727e3e18c55a7e5e56c86c6e7e5713a47d5650e3617b5d7191f44cb3a6689cfe1a671324ed7228c71a7dc228c8b6192d13e56b6451b4c5457286a44b522d7a44d2526274cbc90a371f26689cfd5677)
(br 59
(k 7 9 0x27c91ab4aea42c9172b7d54aeaa256e431f29ea593d97c3c6191b2b8ab4f95d3365f3f0c65188f2e5566d8db17a6de9c7e274e34c44ed243dc4e5e364a30ab4ca745193a6b226bb4fc9c36e7a9d93543549938bb27451ae56f38e5e38e3e2f456b0e7f77)
(k 8 15 0x11b0995ec548aa368529250ec229f5d8dc3c576371f03d43c91d56ba2751b4293ba5cfc53da26d955a9a7e5566a27d5f2aab516aaaba6920acbfc749aa77552ee1a0fc5e9a22f4abec8e455aa671e945694cbb9288f4347b8f84326ac92b4afaec4795f5c9c7558982721b7757c44db67513a518b34d91e2765345b2498c3cbb87eafc741f9562f4fe47ab4478ab3a88f5886507e6322cb596c5f4ea7c47ad6bb1b95321a8fddc5259212d5a8ed7c5991654d362cd1e4cd5b47eee1ee5e227552b51daf89c2e2f44b30c5eaacdb26a9f951a4a272f2aaa48e38fddcb38fc4559227729aaa3b5f13a44d563a65244cc34cd3b5546cc761a9f29286ac255aeccf27)))))
(k 7 12 0x2c46d986b31b6162b3b3a1c599b636ece7706721d662cdb75716698c9c6184cb24a1a924f642c35988daccc35e91b2a34f6da5c496c21dd72a98832c2b3a1847aceb626c98a86b3a78bd1dca1a1c5ed1c6194b8cd5c97718ab287571567199c988d39fa1e38cd3908e32ae8e436ae7727e44d56466521872171a1c5ea1e1f4c390a5c5a90d614ee30c33acc8f688aaace9e5bca356c9e3e9f)))))))
(br 134
(br 107
(k 8 13 0x4845eb646da3c5ea645c97e55c8fafc8f559754848b13e5fd457a292d316b5117e9d58ba448e6ea38992945eac4fe4663e1ed211d2909235faacdb1b28fac69e4845fac51f1b2ce2ace99b921a39331dc45d4c484ef231b2b313645afe9e4ec4c9721cd532509b93a8e50521a7d34a89879494b48e33574f89924c739b3251b28cd346cc6cfe13774ca4949334d1d24cd0449a5ab147adc3a4a94869e116a9117213f92d46e3e2d48b127514b51ed51364f8694c84fca4949276513f570d32d13e5f933a7ced6e2d51b1b29dd3426d3e5051e48e9f575891f2527f2628f6a91f29ca794e5ad367f0895b88348cf64a47baba7d7ac1)
(br 163
(k 8 13 0x30c1864b52151c9455ba46dd0e3e9f1864ce9e5fdc6384e98b98553c50ea2d18fa9c28e3e385328d92344c3fd4daa28c53e42a723ebba1b9c73a6e44c90b9d3e1b31329cfe3a67eb72b2898a9a4913a0889b066238541688a147460a7cbb90b1c5c8e1aca922a68219cd92a273b453257473c54ac94a5ecb45ec85464856e525355058226a5a541a4b06c20a3709b3512a2589c34923e60d044ee3b218d92d524504b79096d8db9c51c7cb89328d982c7a18aca762d515a4cdc8da871f2d65bcfdd2bf)
(br 93
(k 7 11 0xe70e13c8e19693a0fee70ee9f5189f30cab47c942558e36d4e4852ed5097286a78f8d947c58cfd7ee911f1c3375f89f13e61c7d1753b04284be53c74c4cee26ee950d4e27cd94d9454b53f45c58c9d1eb7)
(br 170
(k 7 13 0x22a90b844e932d13645f9ce2fd47430c7909b31b242485b2b70c790b5445d1f538e90a970c7ca0cfd7e11ea32868dafdce8319a6c890ade7e364d58f88db6490ba57f1d1217394d55d6e4ec9aa8b4f24270c7c709332725317928bf53c8ac5dd29f132a19aa3551b29b41689496c866c5c9dafdd291)
(k 8 15 0x11926c3bc5d2724ea739c93a7e3058e364bd5b8bd739fc9286b63844b0451b454e3652f1f14b8f860d2e6e5a5499396739ca0cde3652d45296a8b9d1f0bd5bcfe864eec25a45496260cdcb4a8b1f1525596f3f74afc17a4be3cc7cec6c9de365664a565d246d5f6392325b253544dd7f1b7394f35458a3e2e3a492cb473b026394f1b8f8e70e7a5c7c4654e7f2a24de3654527518ab608cd74afe3a9125a8f92727f43253575b8bf24e5fa14b0a5493ad5821b2bf296b7d3c68d5c7096b5965a2fe772725b172529da4e9095996c7e4a1871f0bf9dc9dd2133435344cc9474a4a4b583170c374957608c192c7ee22a29916690a3e93a8c8b94e224bf93b04aba7e19e2e29d1f93ba49f97e93ade3a9f)))))
(br 138
(br 161
(k 7 12 0x12151cae9234d4494c6bdb3851af6a610b2d236bd6d93559cdc4ee422f4b39badcd38e119231aec31af6ce29ce32925eafcb7a99352f46899c9da75511c72d4f9874d49d2935116f2d59c3c57d9221cfe5fd7e57d559787f4dc50c4c9292d5ea76bf1c2a7a3b1c6d8bd232c7ae8d92833b909754b66a2d4a743cafd5c5f98e4fd1e92d7)
(br 116
(k 7 9 0x17f371af571573661e55db7531274be76495432127a4f5ae4eeb61a73b26353a78a9cec9ea3a94a84d99bc5c4de7645c9bafc5bd3c9f6c937abcd44f94f1668f186a727e2e3261e2e45dac4c96b8c926459cdd7f49)
(br 141
(k 7 11 0xa7166718b34b8771925f5b89dcc5196bcbc4a9569794e6b871c5d535bd3c5992f2cd8e2aae353d6e36ce722f5f53d4e20d6f53dae7f0c9a48c92467b192856886caf4aa9b7a3b44ee34d4726f6f57db61a25acdc6dcbca4d7ca4d3d661934956c73d7c68d1d8e2cee751d4fa9afc68962264b1568db18ee12c5222cc59a5ebf2dc6d97e4ab1d9245c41b6c31b1dae8f)
(br 106
(k 7 10 0x1272cc639673744c63a2ed7127598c98bd3c71a6e2cc90a864a56459c66ae29cb3b0c3c6ba6244d3728e438bd8e2cd1926d2f2f242a88b7988d794931b2937494a8a52bd253655093714e3edd4649a3257389d2dea7dd4a39af5134e927f0f2638d1464bfcc521568b745d762a4c7488db45ca99673787898b6c4ec85ae8f)
(br 151
(k 8 14 0x89a6c55acc5d8bc7f12d4d93abf35c5e9b69719290975689b69f13645d3e4c53524b2115671c5d924a496c5c6bcd57227cc92769d54931485424ed62b717245d21948d946896a44bb27d0f709332eb2136c4ea5b1713b5fb459236cd158a3c9b9662f4db5b93b4a46cc8451da290af4559372e57b355fa8c6d93148455a425d62f41649715445c9a254d057a34521588bab6468a62bd1a3571a32d9aab4554c72dcd32768217ed1a88db3265219270c5c50a52c71c2db14f5fb464a4b4339a294b1cb78985fb444fb1e3299)
(k 8 14 0x4b4a909173b448d12e6296a4ed52508e743cacceca14792143ce751b84a49b63469e5662f291b65b8a32a4d9a3867146d30ea793f9874a4d3173514b61e1e468ab494adc5ba8d3ebd13e5687f123490a631da267ba851a6cacc3c31e6e8ba1e8f08968a7e5a2f51736c989b75922f2926349146a4a7721262d13c93139c5950a4c55a51d245191e49cd74fcec4f98f2d0fea14e8db3443caf4a1129a7a8f49a8b24648fe31d1e384c92b27928b512a337738e1292c9938d11a27f18e9fa3864accbd17ed1a78ac99a9f1fc709b68f8b8d34a49bd449d26f2d87a646b93a385412e2aa9af751a29d5451e39d17a78791b656e1c68a74ac9c6b0cb46dd453e23ca7b646dca443e6a63c656f57))))))
(br 140
(br 107
(br 99
(k 5 7 0x2a449b0499a5a9909d5488f4bd32d512f4caacb2a5a8b949979438f92f44eaec9)
(k 8 13 0x43cafccd4f28a609452a4c142d9499a4c50d4daeae31f133c28d5b89374a6bb2d143879337396762c9bd7ca1a7eae46e9e514879276526e87cb5b75316e9d8934beae738998f84ccbe5a47c87cb5b63651f16ed316e8b17e979aa568934ca7447e76c1548a1d5ca1d2c4c96b33143abcb53f3529aa992554ca7a3f4d5868a57c9f16f539686c96d97acc5bb4d132df53a58d54be67171224d8995a88329c45a6e2e274851924a65e9915664ab421582d5598a1aaf4516247d834b0f260ccc6d956515926a87d515631b5486dc94a6aaec126b2f4fd245b84fadd0239c5f98aab28ab716f35a08a9a373522f453156246ce915a928e93e8b745d349d9ce8fd054a5854f135a7d0caecbc5f6ceaeac24eee3256494357c99d3ca1a5e62535a7cec64cb48bc7ca7d25ab21))
(br 135
(k 8 15 0x2cc9b1464e8b352ece671c2979dc38502588b161a1ca48856d8db2cc8e24cb10a39bb6c61b44ce5fc51c7c689b626587671666185b68cdc619a3574384b25adb1aa3f0d559cbc68a1cee2fa3a59258acc49aec215c662e6ec38ba3ca7892d3c60ab7571a25651f4359b9c618a936c90b0e3630d3a354749b6bf166c345921366a2970bb8b9459098f45ca19c67b1a2304aa2148f1dd023063656a1c54d66936a86916693588add5cb3ab71b29f2514a304d1a98c19f95929567437393f45c68a2e951aab361a9c438c317343568c323f4d1874316661d5d8247c58cedd25154b23a70993432929ad3e4a2ccc350c58932e397a7c36d172deb325ab58aeaceae45db3539b94d12d59c5caea5b3f0db21ad89939c9dc849d8d939d6735166ab9cf3fa18ab9b2b31b249e8cc5b4c9da6a535cf5329a9dd0e9eb7)
(br 93
(k 7 10 0x4beba66a74495cec11b75107d738e94bd7e5758e23ac13a54e24cd94ed6f3f13e5b94e4d4f24bce71ab1f4e92f23f4d9f94da8c84a6a4a4ced653eae45d6e304b76a592274c128721126db2c349c689f47c6a9d24dd6f3f13ec11cf518ed143045acbc73c957e2ced511f25638bf28d254f868b54a1b0525538c13256f2d)
(br 142
(k 7 12 0x5a676a49b2998cd96a8abf29655d4b4cd3f172662af454fb9c6a98250e5a306ae356a23a54322f57a2c7c5a9ce31ca9538a75344f9b273d0c5393f576094d1ce6ad0d5a29c6cafdd24b4e91b273d0c6cd3454a2e2ccc72a47e4fd5d6f3f)
(br 100
(k 8 11 0xd128b415b4e910a688952154bb399c9a95236e6e5849acde4a749dca4a422ae2e9714aa98a9a1a4a2a5364b4a1c84db5188f5ac51d5c90a9f252e34359b9c9f92e10a6d967257395725e3e19c97aacc38ba7c9e92d4f65e5bd579297526e97d96363552512b5725a9ecbc55eceafc6f36594d51538d861a1d74a1a5e4a9ab3d2ba8b96597c96fe296c0cb44aa6a92d748fc86e2c724a4c89fab892c869e2cc35b1e6e44cc727721979353649bd153d306abcb67e6bc9f1c73b14b92b6427dc64fe264b6b6a7d5e2eb7)
(k 8 12 0x39ce1594b29ab3d1a2b2cb4a0c949098f4d1c21c31f5396e355ce2c4a7132b78be345a868c7d4e484b1163355f84cea44c962cd27f315b95d335ce4c58f7125aa49352665e9f91b4d63e8b91f46d4e46dce2045ac6c5aa4a99638b54953522ee117eb10ca9918ea556a448fa5e4be962c64299897cfc58c869a31d179293f47d4317f251562958f2f29ab79696527e90d3470cb470c948b8e747dc2589174ce355a1d49525eb55943365f2d13236c90b8e3e7392d39d6e63d3451896cbd324fdd24a4995bcd4ae93599c96e29f))))))
(br 142
(br 79
(k 7 11 0x129286892c331252b0929abc4c516ae4c4e3a691f1933121e9fb8e86ad29a47e86a3252718c14a626b70ab8f8a0b1e8e35eae4a4d98b8d9284a4b04a4aa6e1a29454a45eb8e1e1c268a045fb1c51aae4e39cd72a32799c94a49314949f9cea6134b7224b1116619948f9ce8a5153f227219481fcfd56e9)
(br 95
(k 8 13 0x1515945395b491ce31cb79fcc49fabe3655f989455bcc1a4cdc938e19b8b74eca0d2583611522a50a4c8992a44ab24db296b1608e12f321364bfaa749568e747cba967a5cdd464dd0f24298cfd6f43262a09414c4519518db445a68298b1ece39d0fb89291a24c4f256b64b4ceea6296d9176938d95a983512cf45a4c945497a524b4a4250e93451b6a4d84909279d9b251e935340870aa41b685b293f9d8a9a48bd6ca049093b9f921a4926362f44cecaa93345ea6aa9a9345117213294536d21948a4cdc51e365bcfd56e9)
(br 143
(k 7 11 0x68a8a384acb450e354eeb322652e4aab1523453d27b5760949569751ddaa52686c72aeb89418b9519a858ab4a8cf692d71669a98e515758ba5c1472928ae99e9692872919ae9449455687f5d494c955729294d0da2a7)
(br 63
(k 7 13 0x54569263211d28524444aa4749924fd0a27b2127b695492381137b08c192a278f1661ab21639215b88b2a5ae51531244c6aa57aa1236668b7a289bba442ca453cc582a8d94908bd24b2718254c5d4e10ac1485456388513db5a4aa0b04a2a42a96bd2444c90a9e7a46d43449434d8a9568c12a5a2e722624c45a429b6b9252268923655ab4e35b8b334d2ed9)
(k 8 13 0x4a4588ee5d892d4c43d0d3649b5c4855b4a45eba67a56ca2b84e9929672535b38e624a4e9252c39b873b44ac952272a35322c68ace86a71d26c8e94c464987218d894aa4adc84d94593da8a5ca9a62304a9ba4d92c3319b93d486b648686b72b24f46dcde365269a4a6ae304992b68626e3f13743738e949c8db9c30636989579b9497491ba18fd4e504bd1d33d4c4749319bc4c5ad0c738c93a4569c7419b937989573a62639e863f5b8b3a6e7485739e86a72ae9893d54eb6a1ade1f3f)))))
(br 116
(br 144
(k 8 13 0x342613135111644889a8c944fa7f1317ed0a2653d5192e3c45a36a385364a791259e95f316868b878a7a2e2e27b0f9fe044ba1e22d3e5057e44d3130287d0d6e35d5627d86d91928786acf62e50c52cf5255e9b2a11ae5b8b7a79455f88f2a6bf29c53a9e9f9290f24ad729c97afe622fca716ed74be873b0d52adae35d434b94128f435f94f1c2559f517112c328ab4a1e8b4f8a2dc45da1ed51af294d54f1f09e975a78c9ada3f174b8aaa82bd176d513a4cd2ec913aab6b8c922cc3253174f9451ae8fb54a9a2e8fa1ee11aaaaca54e2148114549712c917aaaca46b967aad057f49)
(k 8 14 0x81304b2cc49bd44a08bf5744e9129f262a78f898aa444a82b53057a5145ad45595095928b7b2d35d141a2dc6aedb26e616ae26f576d94549ca8c3cbf27d7b531979b8bd9ea621670fac8d746d4ba0c5c9d9b2304d9a58c98d94f99cd42f5ae5389f43f0a2f51729d3617ad743e7a45c5e976d713a9f1ae87a9e9e2f46ba4f1b152a0dbcb5ab34521ea7d4d7f49126a891f29c4da4e8a43c4b94ea124d6a24d8251483428bb1b249b5caba762867ea4c3d665253517e87957aad745fa7a29daf87d145d97e5aa14aea924beaa5d89926e1ed912f4d92621e9b5b8a9b5d4ec15e8d721e59ad49ab0464b342ce9ed98b91f35c50dae3054e35d431789db5ccb4f2bb612ba599499f8d95e91f9aafc4e94542a24508a724d6a6688d428b76ca6d3f29))
(k 8 13 0x5754928eaacf51318e61c7c56483aa95b7513e87d34738e7988bf8fc6c6397e9d8c715a9f8fcbc3558e2eca327d5527b47738e725a4fb8e1e18ec146caab544bab63f431926392e224854f8c350e1e51cc9172b7d4696134bcdad51aa89f15ad4ae49eaa48798e4fb257a21ea3b24a8a9aa0ae4325122ed7252d665a23c5ea8c5f94ead21e4f9b4879175689f4490f3eb044491bbca7aa900d968bf8d8bd17e6394c6d21d16224c560a1692324c729cbcafa9f9d8d50a74fb0460a3c4d93e20d4e55a14598a1dbc5dd4d1b5f875a7a8dcf25)))))))))

set_option maxHeartbeats 4000000 in
theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1.H3 := by
  intro c hr hb fixed ⟨F, hF, hc⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · have closed : ClosedState 0 238 (0x200000000000000000000000000020004000000000000000000000000001, 0x455dd448000000000000000000000000000) := bundle0.1
    refine use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, false), (125, true), (138, false), (130, false), (118, false), (134, false)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    exact (List.mem_append.mp hq).elim (fixed q) (hc q)
  · have closed : ClosedState 0 238 (0x200000000000000000000000000000004000000000000000000000000001, 0x11ffc48000000000000000000000000000) := (br 129 bundle0.2 bundle1)
    refine use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, false), (125, false), (121, false), (119, false), (118, false)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    exact (List.mem_append.mp hq).elim (fixed q) (hc q)

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1.H3 := OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H3.result
