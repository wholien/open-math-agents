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
namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4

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
    ClosedState 0 238 (0x200000000000000000000000040020104200000000000000000000000001, 0x111dd048000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000000420004000000000000000000000000001, 0x411dd048000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000004020004000000000000000000000000001, 0x415dd448000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000000000804000000000000000000000000001, 0x11ff048000000000000000000000000000) :=
  ⟨(br 88
(k 7 12 0x6d8ea1c9b11731bac6796f130878b93f6791f838976a8ef3ad03530da818519b5b645d03408a759ae441c8a25ccf388f32ed0e45d671b096778ed42e1e44caf4f8975691d50d773719692a7a49d0b15f3ba893ba48eb2e45793f0598a74518a1368cf43d021fc930feaf6d8af1cc8ba6d3e26c874e56729)
(br 142
(k 8 13 0x26535253490a676aa42bd5a4dd0b5489b24d7331152314db2345ba66e27132629cb7878bb29e3e24cfe2dc5daa53e8116e5497249893a48ad2a6cf26f4f27e7665c844a70a45d022052a29e922544a94f9ace46ad2441e9329102639aa94d67424b48ba04acaa4ac9265dd243f97651d5f89cd6c23bd392b32b342accd47691b49c89690c6cb976a91aa4a9e467b34439025a66a55b88b75c44f9272916e8190a845b8c78f8fe31ca4a6d3ec1)
(br 154
(k 7 11 0x18f294fd133345a99a42d722066dae4cd30d4430ca9768c72e51b211aa24c39a355a42cd5415524dd1b4acc48999a2e4cd1087a5693b336e22b4b73366242c8fbce428122e94929ac91f4fe763550ba28b0a7c9593e87938bb66917277295786aa172b29ef32ec5bce5722052928e5693ed542e26a1)
(k 8 11 0x4d95a31e4f1722658d3721d874722f0b098d4d375790f898a1205873b10e2e4c3798f3a98eb4e52716e4dcc62e143171db31187519d8a185b5440aa2152cd4ec31d42555031724f0bac8af26dda9912b46d71408a2cad27b0861d658216e5b16e5dd8d0b14eb31e64093e2dd769d9893b27f1fa8c1426cc3a38c3266b218d314993b142a3b3ca3b0c284da2b642b76388511f3b17260cb4989369313249d2b4e95aaf6d8579c461a26c109d3491b2108a468453490ba2a844e86d56cc53e15e8bbb450d645655e9da5adb1d6b7598a13cc51b6c50adc6dc4c5c9328715a5386915542c310a5c8cf6c887498cf5091396a6c4ebad0329)))),
    (br 108
(br 156
(br 103
(k 7 12 0x2ac9fa2ea5136a12be5c891a1b5c8691e4fd6623cf354b34649174d47a48511bab1a5051720f21287115c8af2e5ae22d1711ea9236c766d3c4851a4d8b92455222e90aee8632e6a295a7452424dd11579374fd862a5230eb21435355c90d44454aa32566d648d9a640cd329e57d0935544d3c58b310aa0aa6ea1e6a922e9531d5e51d0331e6713)
(br 99
(k 7 11 0xaf1232bcf6234b7a7a7b8b854d1d0ea513b3d8af43b24266b25148bd651a23c7f4fd3645da6163afa3cafcfcaf9395b9ab0c3f89b28d4a38cbb56d0e29457a6d1a29499a8e911d532e724ea393549c7fa78a94d43ab355e2a53524e7f2be7eab0c34d88d2948bb0eb222cc134e8a4cd2b45e9e34ce326b2b9d8951fc91cfcd32be4e9f)
(br 87
(k 8 15 0x11739c93a1a77122b30e632d17a78539d8a54d64e9f09fc09221852752a5490a2e5f5854d52a4850d18a9ec5cee485172428b91793e1486a932524355223354f89128567bd19295a2e2eca53052a435173b94f49c60517c193c8ba447b1832b4f8e759e9422e31b8844a7cb39092745d2a27c958685288f54c5ca7aaa556b3212b293cac4a94f0d06e341d5865c54924e92c3469c5c61cd53e26ac332239a7cee44c62b9c69c5c4ac9d6632541548f435e4295a2e2568bc348bd24a18e34cd8a4d9a72122f354f92f1a6b2c5cee49490a272f45d66194d313ec53244fb2d53752429a8e795a2e30c62c5cee5988da4ef332552cd)
(k 8 12 0x8baec18295619a630d768f146558ab4588f22e86aac61a8caf9599faecee18b1b28c49e36bb5493324ea8cbd3f186771768724e8f59b9c3ac9fc9d455d92112290a572724e90a8d86658e3314c124a90aedce32c88966b91a6286cac3172a3a9495a1b278ba7c5191e29444aad1628ca507d86ac48baacee30c5d8fa48ac48d91ea5146a126a62aad2a324a52c43e91ab927eab4fb5c478c3839ae4d4d335d072369fb9f0245c8bd84a1a6aa123669c8469972c1a28c34fca8a7ee72ea69a7f17ac91739d2f15269cfe76256a112a3b88f13eab42b04a391f1b22e4fb4c27e1b51159c895db08cd566a290cfe4ea7))))
(br 147
(br 168
(k 7 10 0x3a492a449a992c31921769f868b19f850b0cb168c1c609556187f47d3f27d764954d59b9c43562515354a8e7818c9182b12ad3e2ac8f5eb5c4be0630cab86864b0c8dc8c91aae7e3ccc9494409936190945584cd5666aa708f58464aac9d909235361a48cacef49d3367e66d853349bd666aaf)
(br 160
(k 8 16 0x535252aaa3907ac947564abbd0a54092ba38b976a6a9d28e59c8932d4a76907596b28532a52a6a304b19832524a752c7674ec3aa76929577a59d2b153252573d14b4d2b3654293f45c60cacbbcd53a58d3566da46b95e46e06216a551d598be344298235c85c1ece41d1f9d99b5d286173559296f32e9a41d0a173a113a42a95025355d769579a82ed833724b6facc846998227d071e72b35f2641cd7b38d317ac19d99b45)
(br 148
(k 6 11 0x15d1239f97a8690dd0b04b12867992f51491d55822ab0742c84a2963912b2838afaa9072bd3e41caf5da8ed132a53f4a58d55429954e95550cd14371a436d229d0714b853ac9f9f6bb61)
(k 8 14 0x2049de443ce7a2be6b611433c96d1e6b96094b56d4f13f434e8c7699579a943256abbccafc1c79a4664b068a23eb7e2ca2d7d072deaf2f6676de61543be945b6e845154a31dda4cd5bbee44beade6a6b6294cbb38c9216db99a68b113aa53245150264d7c388af60c8c92cd44e96d5bf4231f234daa8f317a63a95352469a95f42d5b5e54a690c71f44790aa7529565bd7a8112f5353b27e9dd7ede23ca6dbceb50eb6c9b0c845764a9aa8a4354524aa2a47223322acbdaec947052a4aeba59d7b45608609e62ecd383d149bcf53568892a158d22e4fe0f45b095f41c5ed8c2953f5513e9f91e50d46659374fd4560aec42d8242d472b082b19829f88957b24619374f8c17394e57bce4359))))
(br 153
(k 8 14 0x13f1768f29c2e5255157665a7c8192ba794f979464bd455d9552ed2b5992153879aad1e50d112b3253ac5da953ee70bbb38f32ed2e2eeae53895a4c9da7e0e27c4898b3517a173114f9c4147214fa3490aa5ceaf0ab10b898fe7e19a89aae9e44d1e39d5e182a2947a7ae492ceca78e6af4fb1c5c8913ccf6244bb738b92ec66a76c7176af19aa7558398c79dabc5058a9a8bb54ae53f1f27e1c6566cd5b7992149511b1a8e2871124225c73889d24ae9aafa78d15d459ba54d2b25b682a5a28913cca39ec88a4a8f17681a1a59a159a4bc889764d525b1a44a8b24949967495192d1e26cf)
(br 144
(br 100
(k 7 13 0x9fe549ae049fd8c51a7f6d14655d3c1fd4f45103b690745d3fb1917a291727f07acb0c3f88f28c856bab228e9e46e8aa5146529568b8d730c51a7e0eeb0d7518d73d8cf31d0a50c9b2a51ecd14663ceca7a56a887f9a8b327d8a1ed3632d52af)
(br 149
(k 7 10 0x9735cd31aeaf1865e9745765231ede4ee3e4fd6f47e0e35cd313a972b2af799c475895286da4ed4f5c90b5be8a39c46ae4d2abeb2c109f3b5ae5bd5e5bd8e5653b8fa8cb1ab22f6afca5362949b13653d7d1a5bcbb13e67ca6863050711660aeca38591b2955285)
(br 121
(k 7 11 0x41d3f5bc839f49fd0ca8897a190726c42cfd37b693755d3fb1b5c26b1b2bc49d44238633fb691f33d432df3fb1b342f5ae53483a7e932873548d7233d9a5b494a7e8526a69dd54d26e83d854b4527e55d431473720f3f6195e50d2313e57cfc6993f1f5c8cf4fc8fabd9b590b3738d36b94347d5f3b)
(br 93
(k 7 11 0x30c9b8d2eb0c3a1a7f590c34f9d66bd149b99a286a5a29d6cb0a1ac95e2c49b6b89b2357241dd626d9a8f236918d79787f2ac9f9b90b8fa8c26cb92aaa5a288d26ec66b90746e7e23642d9aa514252956b9136d7458a517275a6c97a7f0b1368d3c90b26cb93ac49b5d8285)
(k 8 13 0x11b26ea323cc125eab8a77319e274ab11ea5328c1444836112e638a3458af4fd2a23d7b0717a6388b222bd31c5595e9532857c448212eb133cbd83d3c24d1630d2a2bd7a891233165e3168256e6a2c67e77162679431f6222f5da28c89528852bca39192f49a6c8da0e2c4e230cb92ad1e1dd5b11e571626b1fc935198230cc14293524c5c98e59b9c6bac43d98e30d1e42a96aa7518e9f8d35293626f4f23e65ced5e1a717758690fb4f25e3048fa794c50e969fc1c609468925e9f9dc60a5e9b6b86b8ee4fd36c115ecb25ea314a5ec46e258453efe3d93ba191f1113b88a8c57b2c6b97247e77250c75c94b5798707b188fae44d63ec33ac9f8d328e5e26e6e3ae46d7093a594f35ce64bd2e54abeaa9f)))))
(br 117
(k 7 11 0x11727cd722e47d5c4fd44559170c9b7984a957947538a94a451f0349545cf1b11e6b8af4465e4d53751e2e41d0d15f119592f94d2c589355593517ad74f93510ad75388f45c8bdd48ba755e54c8bb0c5da1c94a7e0e2227128e66a64c128e2ee528573cfc609595062e46dce46e0f45)
(br 141
(k 8 13 0x4d4af92b67cdc94adf1f282a1c1c2ee831727a4acc527f35a08bd9493f26b9515e7d20686a46a222e9aa1c9ad34949c49ea82a8cdeda30c52a92cf24a8f1e65dabec6d72a24d5492ea9ab1b41546da19f351c69592bbad249ab1b4119f51b1b344d5562455726b372a6e75792f26a32eeb47283376793f40ca8a52bd6b9533a49aaa7414a58f1326a4d507b08a11929ab5c3cd52cd2f2b2ae69223e73a0ec326e9ab5c61966cda8852af4afb1cd12cc52aa65226e9b27f5f20f51256d326e95937225727199aa91ae63cd683452ce838d128ab1a4494d1ca8b2445d7266cad9e4a469b3c4ad52ab638ab26c97a52c550cd3545af4f)
(k 7 11 0x1974128e2cce251d3256dd235d9735151889453262e2a31167cbc30d3e555ce4ed63638bad8ca1d659e4fc9b4f5492af4127f516bc9435ccf0cfa0d953d8896392cac2bf596393f5249fa9f516b91167c8c1d3451833d496b2494cda494733c9fa084f925326b2c3336a31f)))))))
(br 144
(br 99
(br 104
(k 5 7 0x2143cb24a488564bb43c9595daaa8ede4578a930467a160e29285306c25163729)
(br 84
(k 6 10 0xad2eced304cb23a57af23aca52be5219ead2ec9f4e860a7d8b07127768c94349da7ccb4e8a362c9433494add5a53d928ec6c718cf2eef24ecaf295da2949d9748e997af2ae5227d8b39)
(k 8 14 0x2910c42a048880f47f5e38c861753cebcba90c67d876a75061c29d633479586de27ca4c76b37919a27d6e1e546c52721d4aa44539aea8a4e4c24ac75c453946d0b2919e5787248d1b3489f4d68245c9ddbe222df1194a748b9793c8c53b6b218b1f13f335c89f29cc59c8b926c4fa1488a744293aa2ab652c10855ca9215a61172792168da14c11868fe84ea1829b13142ab456a55da4e5113044d95a859493354d032b699a52a4c8c889825bc343d90793a7c998b78f9071df0628e563beaf4f4eb2460939ba84fd650a23e71e14a29726667241e936f3ac83a3b59bc8af1925527265d749cd14474aa2dccbae907a29e4c10762c68ec1d39ac9d641d1b3ea1652334474f2b732c85a8c46b058a1a54926685989a7b24648725265653ca53aa1)))
(br 105
(br 84
(k 7 15 0x10713e49c7c4f95a3bcec4fc0c7993ecb1293b5e64fabc8b86d93f333b48eca55e29c9f9d90b4a59649e0627ca9abc5d9e6b98fe7446cf38f879c7e7e3cdde8b91f2ecaf83e04798cd2ecc224ca519e9f4e8c1768c11c5622bccb949a447d5b4489f6292f768e346d45c489f2638d1b55db48f33b6b233c5bcbd1b94af492aea4ce7349)
(k 8 16 0x1465b89f88a749aa62ba8936689336a722748da5f792a697a376944ab42bd123ca9492a623cce24ed5323b1bbc8ad4c432d3a7114fa98ad3cde4d2444a332e92434ad29f1b4493327d530ef1b22ee39c9114e48e94b8d57445a92610c38895a6d16656a7652b11178fa66858b0a048bc6ca9a76a2de4f21d6692facd29a8db845897685e2449a7647e8b794488fd16b224eed1df339c89fa4cb72f449bac24d12c317a9b94b045895a42de66d93b47d6e276631465ba2c5196e47d3b56a0494b6c38946bd3095b47c873bc8895e9da3e5e91f49eea36cb0c44bd12e346b91e2bca63cdde5514623cea6b933799775d17b453c8ef1e65ba2c56b6c5bacd3a30c5bc7d0316f3b60ae42dc1f56261305721c48d3046d94a92304a54489f46cc12f4588eab9254c4ab4f2d1))
(br 117
(br 148
(k 8 13 0xb7196839c45ec4457917392c23beba39eaa39c9f1a72a4442aa044da16da20e9f1cf2b24e77aeeb21fcaf25e4da7e3a4ecbda2b04458b727255635453c93a42831adcc3126ab60ae45189f3060e13b1110acb2f56e272b909e5ea24a527477a0e8557b24778c91ae23d776115f393686b9546d17b8d17b1d514f227cd716f4b113390fe7313e64c9ca1a7ea2aed821c4bb4e89f20ec913e8eb044fb2d0aa111d7389f5089f5789f9d8bb62883a7d7a15ebb24e9f6593952592a9)
(k 8 15 0xe15a470a244fd649792f5788b6bb249caa498a7673a6e2de5e4e45bb25ae2bea7a8e4f6f29273847a6d619793b2f64e2bc9d16e7fa7e0c27e5e2de4e2c5af7911e6689f578af2f49dc5c57cdd6e2a72f25ea9dbd7983b8c14e5d89fa1b045db14bd13ecb7395553ca7cbc478afafa47375b8bb08f608cb4eadca7938bb27d7715e53d572f0afb6d4e0e27657942b777ccc5364e50e5e9b88f2e78d11e6d19285514a1a8ac13c9374bd3a4be7e2ed2711eb716264b5dda23c6697b0725eb7718974fc5b9ae7f3bd8a177073bc9792f9dade675b1ae5c5822ed45475425bcc12aae1b481b4f21ce7950aed1dac8565765eb0424d9a336d21897ab12f258933aca85121aea12aab1a48a12f488976ef206449da62b5c81976af0d74a89d4fc1d9351))
(br 96
(br 148
(k 8 12 0xaab9c7397d34951586da4e4a1ddce7acc9c34893b69433ceb33b16e1a289284aa4e74a39ca7142bb368930d6bb29d0b1d24e4ecd258c93ceeda25caeaaa8920eb095685236b21a2bb13e97a2838abc7f17a9da7e3ac3123938e7444932849d9a72a14e812b449a86da2045195e49a24a72b445a863a284bd176cb4ee8ad71261e7270f39394f735790736cc32dad75e8d788a6c428ca3c8ab1b65da146da74ad348aab0a2508b5bd0c6d96f591ce6ba4cea18a4b8eae716f3b444cd92f1f40849ab2e713ec31e699add1ab9)
(br 143
(k 7 11 0x25c49992cb2dc3f96edb216535114f9595596e2dd26bb0b724d122ed2b3ceb22dc3bbcd522dd92cd13e3846d9a6d213e6ddbd1724d1266c449476f45c93648cbcdc225075da3cb9a5683aaeb2c31926d97636cbb1b68fa993153d3f27e47dbc64d4d563854f8d8449529f2ecad112c99babc4f95d556221ce6ddbca945d022252b5b8c32dcf328abb499554ac44a0ebb0ea5bbceb2b9)
(br 173
(k 6 9 0xbb176b713e8b9de5b927207175db84939735b973778ef49dda3bd621fe16c30cd448b724d762773962a16d722283957858d72dd8a3ce66b9)
(k 8 15 0x25d272dc9b8fe7388f1fe4e4ac895bb0c9da9e27ee15b69a112e1a088f14f4fcdeb25854f2b662af1de5798d8b8c32dc81de64e9b0af76885515762ed8a4448dbb4c5b48b710291dbc5bd0c931ae919261342a5eac4bcb151226c9fb1470861cdd53514f26152544aeeb21345ba6e50dde2bd59938cd83aec57bb593510bb3f91e77a0e2ec934ed6e39d4e4bc559fc4ea7cef26ea713773add077089f13e5dbbd3f41c5da0f530f62ed6f3712664a3c73c6c3499249e722ecc554926ab578a726eb7177072aeef4d840b9c5dacea7a5e2267e83a4c24dce5ba9c24d3e6d883a7d7636ddec51b61fd6e9d5cccc70a566b943494acd34a1a4b41515722ed1d35c479ae9326623d7624d2e851aebc8cdaca86ae39d1711ed76584bb5c47b0d7a16e8b23a619ae9728e770b))))
(br 102
(br 168
(k 6 9 0x12524c479423bd62ad1b6428ad50e246590b690bb509135911a285134915e8f92558857bcca319e850b177a3d422dc5191e2056f571eca74e893163855856d31ab6b0ba92629fe24b0da55ac9)
(br 159
(k 7 9 0xaf39c73a9261622cf2be2160e55d5b0b1624e8a938864a750a33d0747877da55b330ba5547538864a750a1d4c9478c929aa9da55b1f2222b4c36d5122e3575053a444aa9729cab467bcc6ba72715898b5b)
(br 141
(k 6 11 0x45b3c49a6b7931e50e7222d726495238543a48b1b3d4f71dbc8b911325035259e206a48f34bb3c83b8d1f5b2828388f2a5ce1e76d978afa7ccca28a7de572386923cd52515931f)
(k 8 15 0x3bce33144de96cf2ae95c7ca19c611ebbad94b29e67d5e1666c4aeaef38feac95937718a349e1623c47b3cb71ce67a5e662dd4fad8e71e78320f6d172654ae3e0ab3fccd0316e628b78fa8c689123cd72972a8a138c2ed9f5b1ce9dc2c719579ba8a41ea71f45d8ca1a462ce6e5592f48f5650f0e2eca5b18f31e654966b917667cdc5d9268f11e49aac28512344b35c8932c593bd1a25599224de656eac7397636d9f63998e74dc7995b2f1726895307718f32ec53716b91e6ab26a56b8c88a5f372061e68de78ad3cec7538fabc5e55a2b4d75883b902ad102a1449374d52753cd0d143495a888b72ce83791b649da57224f5b42d1f0b21c933958cf3d93153ea49d8bbb08bba68b7a2e24216165be3e5353199da59214a329c465c952b24ac923e1448198a6a2dccfa0ab55214647aec7520e92946c935e929d))))
(k 8 12 0xcf23d1726b1f2ae58d1e6550a2a5ce2748f152855788545d2e23f7722f635bb842253a4a489588a4db54221572d7172273a5128b71e8253c943142ad369334a552324a119254b3d0b1d1864d94a32d5223da22a549708b76488fa148f5cd14658c95684fb2c67ab666345c627cad23656a244fd244dd96428ed56b26a232c9f0a249ab63e5451f1731115f5cc946789d2851247c9d5cab48f88ecbd0e57d3e2bc9f91b2c1c963aea8a384a2a84b930861a84da186a14293149d3a8f5d9493247794ebb15e77b142ee4eed13ee30ad57ccc4f9de3be4f5b2b236d731f518af33c3852756946ed12f13ecb578c932d3b330f2659272e64a2ecc98dc7c45d9e77d6d5303))))))
(br 141
(br 96
(k 8 13 0x35ef2c4d04a68e9b0883a66b918ee91d6a9a09951af6d1a263ae6535d2ba47517495d245c99a3e9320e7398eed18e7394f4eac7470b995a3ab7a0933888b329e598af35ce2b1db4a9a9f1d266599a263ae6536925e6b9115794e2536d474915e92f2dd662645ba261a2d28926461ca5a3510e1b491fa8873a4c73d1c8fadc5bbb68254cd131ca7cac6b9933f94d149f91e28f176b881c9c8bc7486d154e2849329f2b5b91d434818e686a2c919dc49a4eb316e48a543fa3a99aa55e24545172c519255a9d8f39)
(br 102
(k 7 13 0x206b089aaa6837923b892f2629d699891ba90da8aba2ee8b492c624d66548b7126b32a57339266435326049130abcd3439cd5725b52b26e95d8c21d79b6ac633e9f5d1358196751a489987929e9936c34759468b19eb328ec79cc4481935888932b6b3222c719ea99c853acea250c8b95ee13425893aa9a4b241734d888b1224a9a08995145be26a22c4af54692d1)
(br 84
(k 8 14 0xb892270d1440dc24bd1db88bb58cf4708c71897b3524f2523a2e46aaedc238592689254f6ba15739d76e1246d11c2c9a2d24638abaee4e8e9d644eba19f930e75d97c8ba291d25656b4ceb135679355baec26ae72dd775d1968e9795dd15c240cb129f3d0d376d155d68d04a7a3a5c5413458e18f2b758bb192ebae9272948eae239da244d4247682c73ac6794ed3a2ca4629176489ba2e6d2149bd8c64c9c1b6931d15f1319e70965a0d15762bca3a8a51d455c992cf29e061da911925ba845b9d294d058e5145796248a1c5bacc499c5a739)
(k 8 15 0x5549c8be3470b1a6d16670da53319270d148b9664f471da606af0e781a8c86966255175792b51bac3b92a59b4c3894253e22c72a2509722dda22e4e9525c252495b84b764941524c08cb68ca58e758e922ed12f2e1698951723254239d2b45dc2bb192eb34cb0a222dd2750b1e728519e71946314952cdd621cb322e6bd8c67c4c5c9cf271671d5d8b90e167acda63ac76ba486a6ab9638508ad749a249cd764abc4495a4e62223b4968873c0dd234592bb112749a2d3166eba88d1142e91aab92a253b244e5dac71c2d3a2a44a0a22948c735e7e45e5e31e9e3252940c88b1c74b4cfe44d278f89aa92b1b84d716713222c729e89b4d9e292e11d288b1d03252d34791119e33e230d29251a2229dd264c0c819a6b3a88bca92214b72f8b92cd1ebb2f2a4b4c8ba92c920649d8e59ba44ad4259ca68a9d))))
(br 147
(br 102
(k 7 11 0x56d0b1df4728a5da6b5928a9ab12476d2496b220592103352cf4568d4486a6a14ee12c6d2294c1ac850c3463a0450cd5925d50b21a68da49ad157247cb154cc440856502c126ea2b451223ca8962d12a2b4a8ac14c885b44a2b0552574a923e85b448fcc5734127639cab609c251d3714aa3c35624c4b72e4a3b257618257ccc5bd6d511c264d1d4f39)
(br 105
(k 8 14 0x6ad049eb84d121a5893547d3b3121a83ca48f97a22529ea885b0c98a6cd71aee1369331db413a4e11872942870b2ca6a531f2833b4e8768914e8b75c89d6ad045b96331bab049e8a918e6aac25cb068241c85a7b61565c2275071e6a994d7486a52ba946999d63453143522504af4a5314ed445b9513845e55ac1244a976847c2c5baa31f1af294496123ee926b314a54e4c4e122f0311ebd32ca6c7d762dcb927681a3e47b848fa5681ba48fca53b4508f5398e45d03b28c52c25e582a721ab19d8a9658c74a55f39)
(br 99
(k 7 12 0x2ca64cc42763e628d176d0485947ab8ed275d2564c53b434a768230d619487493e68d052921655d3b3154da44fac226cd7284d113ee909f9dd86520ed4faca65b044faa6835d2c2ab8c1a69135653128f617484eba44e9dac1a090794d1456448973c111e4de4582146c1a0886b06620fe57d64b94746b9e439d829113650aa58a0a13cd8c8b2cb3f5d830e463553e4ed3f55b048395295a8464cc54f39)
(br 117
(k 8 16 0x2dcb3142748e1a8aec77a1aa30aa4dcda2ced23bea24949191339506ba284cb39e8a2ace15058a1429f16e8f769411fc73cc56248cef1430d4fe5240cb118655e3c4fde43fcdc5bacd4ec11c22e4c95d8b93a67250477a5686ce451e735d13769266bc966a717a86ca48b90353bb582850c9b48e13b6ba51c9ba9d572673b21aa118258b9e7230cd71d33b55ce714ea12f6a2911d245e829493325277d748ba1b69609473a45ca6b3150529a293b40c4c9d2648c498a7f65262a1a8a749e8bbac8792c45b96253b0473cfe72314ed2753fa089d45ca79893943652a9)
(k 7 13 0xe9324689923a523451d2588ad488b93250b391d264879172d711ea79ca8c585d22e4c921a5ca4672af1ce8b90d2733357898a836926e739575113e73ce5761aa9f8f8e90d74f8ed57ce58a1449cc349ca82d55884761a9bce4aca8e8bcc54ec126a7494545ec228ec1a08e9544c198a747385c9ab414c6d2274a7a28af31473ac432a9e72a9)))))
(br 117
(br 162
(k 7 13 0x2dd3d3b547272bb1daa3ae47689d98b2434cabcc5daa39535db049889da8ec195c34649d20b798a72c92aec118eb95dc4c1fd4e5d8bb29dd23859229c4faed831d2665d8ed4e5824e5335c9173bdc23bcb774c8cae8e7a9a6a284a9b063a4e64729)
(br 168
(k 7 12 0x2dca71ae77a8c35d6264abc589c24371a4c4a12aaecd31c2818e91dec99291189888abe46445a9247951d264e0652326629d24a778af9192544492a46e1ca881c46da1df251df291df23ac8ef2dc81c949cc36624e5538eb047789d579ce6b8bd132e11dab4ab2c13a44fa0e6bb264a3242ae5eaf192d717ae7898bb15e5e986ef0c99cb5e462ecc12c4c98ea4499a7e49491b5e06384c977966cd)
(br 102
(k 6 9 0x315471c75d162629c74b22ead917718b129c539dfab21ac134e8f391c64bd25ad8439cf574bd07a3cfc58a22384c92a863c45314e8e7609a639e7f33)
(br 96
(k 8 13 0x3b4c518b5711176cfc3be625c62247683332624767a628ef23b2b949314bc4767b4bab8bb51d2b22688cbc98c9492ca67e4bd2513f98a9b111de95ca51d99da45b9792b33720f330ab228efbca6f475391348cbccf47793186d1d621de4a95c5b957a92235b26e77ccc778b786d1d762cb171cea3c9463a1b1d2e24a95323628b331c6393e38495d65312ce64738ab4de2e91dc44ad3b8bc349ba1a2de4a91aa5da1150d13b86ae44970a446e22ed535947653391c299862d64acb864a2b311a68afcac9ba7f232665b963130ed97d3ca392f76cec4de2e899473164a91d66724dd2f2da88cae823b4448e7cdae4599df5918eb693b77ccc51d725feb34b22291cfe535d)
(k 8 15 0x27b2b28f2529e868d789ca49292b49692a0c0c889da27dd234d2394cfc31e22919114be53331ae6289f3bc4d6be8b29286a8c98b1f3229ce9192c79f9173bc8b9de451c250964951730dc68a12c470964889db0d16270cd488a6349ba835e2298ac2b93a44492ac9292989299aac443596458ef43546a12a9313244ab84949164a50d5190d4fd76b13685da845db8476a52c91c62ee1a22eba38e92b928e5dba50a3b4c519261954719da2e4c916271c44a118e70b9f327918e496b635cc531e8e23cef35cc79ecfc6b98a3b58e8b063c8dda718c53243698a3125462d267aaf18a63b4d23391ce274c94c529a59294bc63c7666384c918f134a67e3853126258dd43b4c54a59265abc538ef62929659928b1da628ef41d933f1c294917476ea27cefc692942b4e724948bd2c7799245da73925274cfebaa9)))))
(br 129
(br 96
(k 8 14 0xe12b311157538ef99cc44bdda2c4939991fa3d04a0a222bec62b333bab342aea1bb48fa7aa72aeb0aec50ea6b19894745ca7c7c98a772522f3d7496518f4756d3327ea1c954d888932c6a3bb457aae55e7ebb1254cea66aac683690b9749615667a4bcef4acacc7e835d1329895992a4648c61cbd5e4452f4951d7384cc8d1d163316b92f262a0cdc4f93d5395957d4cd58fd445792b49523126a3c5dda17255b9cd70a94fb1c739c2af628c34bca395f172c6e7126d75d89f26ed71319babd6250ca945c8ba475924686cec8bc754f39)
(br 102
(k 7 12 0x545351034128e699695669a35d5d14769a49474ce6a4c52ba0923a8c44adaa2ac93f648ef2c4b92a66325262958cf9291114e57cc4a9d0498a4b515691d51d0c192b4cd62244488d7545a48bcd5d3f2ae9fda5459893f33cafa09234c456c44d119ec9a8cbc5d98e47d11539aecb)
(br 84
(k 7 11 0x92972e923b4925e659537493368d047492532c578e467986ca496f258a7b311a215ae1a0917a185dd24bad05aa262cf6585d98f1f1972374d148994a354d319ecb70849ab467d9448bb433e8289315722eccf588cf2bc9bb1c56c5d9339)
(k 8 14 0x4bd1f35c619ce3259e384479aae98f88f6baecac9a24493223cc57492564abc92a3ed32f6718e3b48c99991135c50b2cad3a576444e917274deda613656ae44cb24e9638e331c4c50d58976d7226e7518c523c73ccc47cf4e313e748d5568ef35d1ebb1112a85c9650dc692faeb4c51c7a354daae83d5c99245cc574b1c6292f4f4afe64f235ea24592f57a8d22156cf38c67b1c71a8c30d42292a17095d4cc67d2572748c73bd92bb262748a55cb4d0b391d2226e91aab9344c9428c92e4e9488e927274d8c3a50b7563856856c7dd2851c252a45a7451c2a491758d4f44c99cee222e6822bd1f163a4933110f3311a68fba444d764449acc55ec9a8835692bb2e48fba498b268a9d))))
(k 7 11 0x9f29c889296897a9aadc6689da5ca2d9d3e38c66a6b451e695ae56e444b727d4f1f0d19d89fa39315391f496ceef23e3b89b5dd4e36c74a7294d3d6e47c5163ee94a539446ce4951d4468ecf1aa92aba2f49b608e9a288ed1e72c70e1548d166a9e47ce14a68b07))))))),
    (br 108
(br 100
(k 8 14 0x11359447c946bd153513228b6f9092bb88a39891b4968e28e6a4950724ea39db9ca2945b88afa69711274a9f46be0497d143a93f4cb36922bc6bb0493a66a31aecb9890720ea2c9eb32318e9f94665863b5d31998a2c85315664f0b26a4d5598783cd8447cc4b0d664e57c89c958524f452e2c518ae320e60d1e73172763366a3bc9b50e6235e9a52c951c73555498a9f4d8d84da5427e16a1c9451a974d19e6bcd6666a46bd544ed86422cc46ac44d94e9525f551ae2549966cd43a8e2c59cc44ca95f87a72b28555658a32ca39a8d70ab332c260c9c2ace6ab29)
(br 103
(k 8 14 0xea485364bac44853e4852eb5116bd162336428da7427d733b8b133656126afa79334e536952064be4220e6622c959c88bce488b5ca8a23478d9ec88a52274bd12a8d2429989b9cac5293892f25a90c445aca4f7071361fcea495021de930ce975a8cd4953a4a91115188c85135e91b469391372128f1394a141af2f5e896ab32f45d0b5889b12eb513ebd0ca4b88392ac44ce8e4fa743baa295888b544d2594a3c5a88f41d6243d0346d862a47f12b352b28d579114e4a3ca49ca8f3589b2c8192a25487cbdae2c53525425673595793924697b5cc34d93309b8893f419af3926b0f8993525f591063fa162bd254dc459a99)
(br 94
(k 8 12 0x41d2f2aa94a5f5925e48652812e2688a3a8896c9663474d4979254bd4650e0e13ca320e1235593abc93a5e51a7d872312f305ae83923638c75446bca65a25c83a7ca8a8e8f9392f1ae9f125409268f90c2c409825893544e6225b2f9483ca3c5dcbd07acc5c6ba2e45d079f85da6c9729e5e22e838732ee5e9320e46b0c979ec97962ab57898c6c8dcfc34ede28d76a5cb5de2970320e97ccc9793753ede31d7645d07a5cb41cc856b8b963c853e1cd4b18f0325c38ab235e62b51de29dae45d3e565764ce8f251ae8da42852a252cd7968d790a37550e22c94f98a551f11)
(br 88
(k 8 16 0x94aec9a906195a25c83bcbc7f27d76a3155488ea5c9a28f2463a9a2991516b8d713e77ae4d134ccb26623e5a27c38b9ea3653a8d73bc38932334eb391ae98d34739df5907d6bd456a48c9f1ec4f8f6b5aa84fb5c4fc84a189f69cb46bcce4a13ed135c699ae7b13e77a5ea313e8bb2c66a666a45c9f0c66091ebb26a3fb2d2b110914c8931fd4651c4db5c8329a91478a3276af12b070c626d2a4fceed7888d134c3aa3494c9ca4d0c4ccd62e35c554eeaf1ce6b9fe46c320e6b8d71768f96851a3c97a5c5ca7e4e25c9f3be670b)
(k 8 15 0xeaaf226b30ce51aec1c6222ed473520e5d91e34547292422054615f4b15e4ec845ca8c95888a39aa7c5783dabd8a4458e214a35da344bd6615f11669a22bc3355f1163a64a3a5e35ee24e62e1cf210a2a31ae95a688f31caf9d8e72bc83c2c3193a9da2f11468af0ce5995f1742c5564f232b273a1691d3475a363149f9cc453227c40a166896624e9f35cbc49c6b5a8cb62c8468937130994f92739d02a39484891a3dc4497a72256229915ecb2224bdcea39ab0c4c481518a3468972749118a8d1764fa548da5e7b2264e65e8515ea31368f8894d27263c45324452f9491748c2665f4d1468bcd45b65e4b53f9a93fa88674dc4497ca58631ca913f88c844ca532725e4fc9f63cce16ab)))))
(br 117
(br 148
(k 8 12 0x13f17254ce45b9c32d09d21ec17091130586274d1738c15e88bb0460972d509360af460a5ae11119cb9cf34b14b304a69ce88ad6a2444c1ae8bb2b311307439685d9e488986b52a473a2eae9878322e779874b0da2256a54d6672b1182498b7444a9304a3ad6ba2dcc1222b5a89731634b4dc6aa234754c4595ea8b9e721ce4dea7391c2a9d854396c4ca8aba305862d51128e88b06961835120f5d9393b2851130c5a8b13c95ee79c86bcec53d1ca3c8c51d3e50d1ee796a8c3056e23aa1b845094383996e713ac3628e12f4a1a72751868889f39d7a85aa865b8477c4468b0d4b21)
(br 153
(k 6 9 0x4ac93cd483cec58b545895627cbb4e56e13ab7638b744c318632656e1c556b16bc447084ca42b7778e1579273bd3f1d1c25e84dc44ef2dd6323)
(k 8 13 0x17952466d04224a9223595262e445ce45d37a991d5049ace52162d6c96a4255682256e1272d59a890d56464e496c1cef1729692d9ca92d78892135c9cc3c5bbbc70c9e3a24ec3256a0b9c88a3b5327e9b95793c8d7643d2b48d3b29260c748ec84958b990983411ab3962d44bba4e4fc9f49e764750fa993f91847b344e622952224f9114c51eb18bb8c275615656e558b730682544c19c92550c91d654918651d846094695cc53919a6185b26d2a41d47115392748c96a724ad9c385462f491b84f3590fe778e15bb347097a49d6f135d8b712b3f43c709a29f719310d5989598895730693752921e66222682335a235cef88d44a6a92a0d7493a7e879492230750d3f2d23a183175b98622eb70fe4fb5e2249c9f73ce56347)))
(br 135
(br 148
(br 96
(k 7 14 0x930f3aaa14a5a765bc938e8b779ad4b6b143cce1aa8d526662abc51d33aa9aa62a4ee62152f4957a24cc5659832a72f23b4bb2da424cdbbf98312edb838a398329e775514765146d5b09472dca5b6e4a1aa93262af24a6aaf462b2cd2d969b511b60cedb3246da846b95e35e26b6a4ee6325963556d1b7559dce457b2a30cd5b68932d4fa24d721132f18a5bd85c32d)
(k 8 15 0x58a94f22dcd142ce43450b2d1462dc932c6ba10b2f96a422dccf9caa45c88f39892ae50a4be4e2dd529d26252d3f97a260f3b0a9aa53146d9e755908f332ea2154629b452c8467a1467aa6723cd071a542a4e1ad532f22f3996abc5b99e625311ae8ed3433e9b211429dd7438a0e4ccb41acc35792644d1d509139d95996ce56224c67ce4679266ad4479c8497cb572294b11433919f2d1e721549211b6af32cbd15e67cec5b95f2d68ad4709923557251cb29975d17a2dd5251da25ccb454ce65e25f2d0a15b926a9142b51e62856e9d898cf32c6499eb7908cb1275116b2128e6587950ce46a94f9ccb56261d510e14fcb4799929d51aec508d1ae8af1b664a8672968c9272b732e42c7))
(br 168
(k 7 10 0x484db25a9cd6428d77471c2516429cd3499a8a2252748a42172b598879b04ac96eb99c8b72c49cb3da31d1653545ac75623553999860b8489ce58a2d470b4d9f3b1625d899969612653a2c6621aa67ce5315c891162ac972b5275a335)
(br 164
(k 7 11 0xbb31c70aa6a6a3a3866a4bcc9183451828ed56dee309f7094564977799812e48db266a32677330b97097a19ae1c7921be8f322ee149921386b23cd17254a9d1457b15935b25e2ee8a67499b054db4925ae8e32ec71b066225f6918345575936511e4eeaa2eca925ecdb48c4b36ba27ca733e5a182cd5a66236e72153251836927e62ce466d759347)
(br 144
(k 6 9 0x2372f2af1d18f3b23aa991d2b2e19795357c9cd344756e565973b25aabcbd9e2d31d62d6c9f8c911f6f2b35b9792f18b394c63ae3)
(k 8 13 0x5e5773529ac10a1cbd819a94b92b345dd742f26489f54aecabb065e2f2c1a58bb29c5de248eda452b259b4531e9a92f448bb33c52a75524cccd4ccb4b485dc959a34c9799abba295729ee326f5b18f5d8bb66d1e5b592b28e864a87692c35d9796925b3b9994556496ac4a2b444ed9ac9286a6a776f1924ed45b9945b092f68d6d336787089d34da49aaa46688fa2b24b4a5b59719651929d3044e96560897d953566da46885dcbd923cd734524a334bb79cb68f311824edaa305b632d3b7993132498ac4d12a62d69b33678b89e48db348e9aaa6b045358298ae48b8b567b444eee26892535662b1a38bb28e9db24688d158b3c5bb1230547b8931ac8c93069af314e6495765cd1585aa3459f2fad8c33544795eb120650b248bb05c739)))))
(br 105
(br 147
(k 7 12 0x5a485b8cadaec9aad22dcafbcccc5b93544973510bb4789f9a9b74913e588b77192f5dd64b0a2e2ee5e9acc45b89f5e90b27dc24edb636ccb2f2b78ec848b93b6dce4979b630e3a8b8b785b44708e1658e16a92d2d253a7d1d14f5bb5c5baee5e42d1d26ac336e0e4854923b51a689f474979b75522ebba18b136c6ab0e7329)
(br 141
(k 6 9 0x3bc59e5eb714a498af53d6e222b797ccc9ca42c51e64dd4f5bd44474a79792f8bb8c97a2e52622222b912690aa63a4852f9593f445e647463ae490aa44dac672cf)
(br 129
(k 5 7 0x10727ea99399d9394fd9f5b18a7189fc459f6520e445de3559f51)
(br 150
(k 7 12 0x4a511252639ae9f1c2af1e695a72cf1aa2c4954f9652972957c5c66a8a3cd175792947c1c57a524cd296b8c3639433cc88a3d9f3f1518893b94bbc2c54e384f3aa8b745c70abc88a9d7638d221c268c5c9492154adc70936a74f929384588b770a249b6b889ca46acee732f2724a5e6315336d82ed6f2f35dc21c2b731daa4a5393859f4f)
(k 8 13 0x5f44c5ea22d72225bb1c889114db3c6ba8a4459f07252272b76798e838a6c74a5ca5af4f23a4a4cf1e670b5eba476ea182e123aa7aa6d24768a1ac67d74cbdce732f1c229311385ae6392f23cf367cfc9889d304a994bbca2a962bccf99977266c3acecf2e75fa191d4445e955528cf2a7395a90762ca479911c28cf2be0e68d6c446a6a08c5948f39dd466e42c70a3ca722242e76b72b2516929db3cac94d5a8c5ad9c616f1d4ee66af12685961ad90b474b9dde66d7978574bc385868f29c3ce0eaf1e6a8a52d731c979971dd377991147b3e7e5344dca44ede66188967d6c9dd45de3bc8f21667c1c8597aa32766795e2d5455eade9f21)))))
(br 99
(br 144
(k 8 13 0xd12847b1a28f494a1a3b0713ba18832ee4659adc3359e9d8c94ed6e13ac99185b90acf8e91d6dccc998c930e464fe8227cc39d8a11434f8eb8ca1a7632cfe23eae27d2baf8a0c74c313f45838cb30464a3e4e55ca96b8c113a60b25de21461c1c64b04cb9fc2c67986284c919ebd30e3a24e9fa7cd724a4eb26175b16e5499e2adb62dcc115e4da84a96284497227d42549a46d9395b9d4b6952bd5a8bd23a47996a113ed1146c919ea9529114ac5e93ac913a429115ab0457a5ad12a6ab29)
(k 8 12 0xa119e61a6423cb7888b74cae45bb443a945b08956086db246db06723249c992a11b6a68bd596d236e5a9cb06521395196ec91aa94b0485ae6624749ca964b5472921694cc5a327192275b644ccd6793144488b3eca39c68b3eb612d88aec60b1488a9c33622cfa38e733c33e234771c0c47847b249544d9e444262c966a26cfb2888b3488a54a3718c926eb71724aa26cf99866cb43259b4129e47a7e44c9b67ce45193966d268f1b))
(br 102
(br 147
(k 8 14 0x1559ada4a2e2454adf7923a4756928b794491d625335126a3163a29d3f286e7a38af122b1aa8a32c4ab5dd24a18a2cbd432de8e246aa494b79588f1dea32dd775914254949554a9708e3546b32123a2964220f35476a2d10b75da564bd172862464b59588ac9e4a9528cb162b79acc44ed175891739cc38e8a31ced19ace4baa8aac8e72dca12be6242d5b4ee420fea72ec73961539774715f33a48e3262b0d1e72c9)
(br 129
(k 7 13 0xbb17d4f4fc4ac7b55986519767f0a3588b12ee0e8f11e3867e2c444937472daa4a430797a9c719762acbb838db23ae397abc9998225ee1a3bbc12711589332235151db64cd92d72b250d922757256521838a729290c1ca2aaf1b3d8a514eb925652a850a20cd72ed1e46c5394730cfe5a4e3111c288b2532cf)
(br 141
(k 8 14 0x2a2b1126d106e36922e11a2908bb2c6825453518530a85709a260d06f28916e316a233e5a6096f24dc2688d1c4a647091d26ae3988cf51d891c667de682a92f29a8b75e589346a2546424758998867d4460d954718a26d9f7962682b916e2c33588824ade2868acf16f3338e6255545908bb19e934449999eafa0b24a898a4cd45678c538c88962cf458cf1269aac4a52e6c95d91132455c8462911679c6b5137679e7335792d1af1130cc92a2a3b9d47390a3b29394c63a9a899a0873b142c4921d57233d3f23d329b8888f25c79a5eaf2a2ef41ca2a8ecf709334d44a873a2b3c67d1d9349)
(k 8 13 0x6db5c4cb3c4788f172cf9fa2c5ba6a244d1bc8c534452966b2a48d1294565353cac67223c5bb04d1448cf5caec8baa27199e384991c249b4870d6c2c662264e1b78e1adb3c7399e1ad7358d44838f397b8eae29e97b84a92e460de549998a8c456aaf1575b9ae35ce7578e1222d7272a71e6af97854ac51e2ecc5304b977a8c8889b7989530e0e0dca55b92320f631732d5d8f358d2e222f325e8f9f89cc447999f412aa9cac660c74476d254955a4b84aaac22752ac9998ef33c649fc79a2c739dea313a284c1275123bd72bb182a793a971562ed2e4459e53cfe16444e124ac90f3779574e43ab256ebb25e9fc2c8592f70b14275764442a9870716b4f5791153e7ecfad93b0752ad5f2f1928ec1c57a7ecf7191d614628c5a08aca8325588c58ea24428c5282bcab2da9d6221d5558eae6a321))))
(br 129
(br 113
(k 6 11 0xab176771474f1773f1927f1b69714a73a3c5d92183a7c5e982a70e154b3c3067641d1bb389dc1c99a36cfa7a7e315655dc909c30725a9cd9c67a9e5e38460b6e4eaf)
(br 163
(k 7 11 0xef14ea08c3316a29d1ae6294f390e14f92f53cb41e5c26895519f415453a4be8a1ab2f079acc4531172d1968e73546aaac3cb3e72bb186147332ec70b15ae38470c9d4e2aac32eddec10efa4a5a4eeba22c8ea846aa44990cf88ae4c19c939688b1287394b54598ad433eb233cc198893da46acb69233cd7a08c91a25cb3e72a9)
(br 173
(k 7 9 0xc34ec61996af304acace4458653ea60ff4f2429f1c2af91aec4f95e7789f3be764fd273bebea9ccc6b8e12271173911618c3a985194a9f0d788abe76305115247793f2191b14ab90790ace20f394b4a0c855e56441e23394c4a1c84d15a9394cc89d04accd483cec90c8d52cf)
(k 8 13 0x27caf0af15f5315f5f4993f24d072229da8c8f4fb5c5792f918efa9aec55a0e2bf274fb2c27ebe2769e1ae974dd27578a353b6c88a9241e7253d39273075794f2229d2bd3f1c32d5d9214e490d0552cf1ae344c30fed5588c30fed73bd8a24c3e92a4e66a2f64ab129a8891190a72c50a9c860e3131146e9e9fb3d5e5055926e9fb0caca3acf14f588c590921b3891acc8c59dab535d8b12af3f0c5918b19dd3c5898a316770712358c9c445c20f2b191bbd835119e2bd11a88d1a28b4b3c4bd7268aec99a8e5a5254123665d1473a632d548b122223db65d8b165ccca4b158365))))
(br 141
(k 8 13 0x7f3bca8a5a45d279c8b528699d7470cb4a3a2e93ce706b1192a48e1a0898d2488ad4a9ae8b0952e12e4d1969474c464d0549a287396f5b166e34ccc7d1e732f25aa2891a892f3269239cd59cd9c2adae579394c4c91e6a95b9534fc7092f4f31f3719688d1d9f130b75a86ba170a92867c7467c8c649c32f3ce662dcbb986a9c7467c44f320e4dd9f2316a2dd8aaacbeb65a4b4a3a89524c78cf88ae6a230ca2a3b2f71c84779464e5623ce26b3844b54b9d54b4d965e54d1d444c1c8c44ddef322244911a4a72b1a88b74fd071e6ef2da5b9df2f9996944488d2449ce45b9e73316e296b779d448896f656288ec1c5bc5c22536518c3578b753cbdc6146525395893a62b5ca791e177414e65eb70d788a9e8ec1)
(k 8 14 0x186a318a9723aa2aec2d562224b1718e1ad8979498aaf0c530c88aaebb5bcdc4d94e2db3351885927334b8bd4a55e4cd7654488a6c9daa32b9b91136c3fadc4792e5dc2c57d6c44972a4d46ae4a50b162858e15dc7488a52859745da1694d3458976bda791132444d4479d6d299fb5c4f9292f49fabf63177776b9552544fb1430d5f7715e4a53f637095f27c21652af8e8abb6cbb2669fb5e9e2af41a2c1c6d857b6cc39486595edb15ec38e81ddae53d2453a5f571473b0bb5b9b6af708b112e97a245a9b7295e89d5149564c9c589465da7e44459ced2e4ec4ed35412929cac49db2666535111765cd04a4ac6a22ed11534a298b4112ab1326b64e4bb2229cb145dd5652ef))))))))),
    (br 130
(br 138
(br 96
(br 76
(k 7 11 0x1574f5350959ad64429a3512aa618aade6a229ea1c8caacaeb3111b6618af53ca15c8a7d84d222747287551872bac89aabca166ca4546c65668e56657191726692f2af33b18b92c6aa2247f0d267a38b7444acd1c61d54ea625592c31948d0491a564cc9ab0ec6384b9a78e12e6261d46944434af49ab0aa1ac9352859b39)
(br 104
(k 6 10 0x47ef2812069121490a6218711222a1cc6f2790cd22789a88915145dde46a90ab9a0a24c488733682a913d51712244a9a095726d03190bd4083591eaf2f51226c8f4288930d4329)
(br 139
(k 7 12 0x2bc99a16b32ae54933ac93354e72bb2ae9b216ab2628fb4cb095255d11ac8af74933266bb9c9149395e4ac9b98bb44e6664cd0b599a64d8d355a9cb09722eb632ab452a73150672748bd2aa9892443e2263272abcceb2c3)
(br 83
(k 7 15 0x39c4ace69f2f4b70b25e94352c3fcad0bcd843cad0342cc62eb2b8c962224328eb591225d48c5ca524ecd4abade66c30c610ec39589ab0e664ce0616e5b1124e9ec5bcae4639cbd85a8c2f6c215f3340d0ba7903444ca26731445399e8af4e632b30d58f88788b4cab98627481818694c6229b26aa385627d392ba0e4ad8aab)
(k 8 14 0x4e451a446d913738db48ee6af146a1c7c9c9ab030e75da162f29cb349c9d489df5b642d6f57216578b326e62bd2a255c9b94945a089cacc9ca1459c451f7092316739504aec4451c7ca2a8572172db1d2910d650a6e4e2e50316647a444a57a9b988a9c7c2a54394957a0a631313655c0c73a724c5394f96f3329f2357bb449d2b35a3e4e66623435a6c4ea546b8857497294ec4a24e44eae2591ce88d74489424653b352f48c881cd57249d319498e4453b9b0a1444a891431ae9315166a4c57bb1338aba24a0a6ab926a98ba44acc658d31cd96251667392e69597a88ca6de2349125458642b8957ae934276062455e6908974a52988459ca845d912bd256254fe4ad3b11ac88f24494a84429227f272a0a2434a329d6a9414ac5095e4cca14ad5c15d515063e23d5e255437320e9ea56569631111e94af686c3)))))
(br 102
(k 8 11 0xb94a44e9a6a3162759528b8b149a3ca8a529913a8f8e150929578e12c51e2752f4c8812a4a12c4bc98624d62d11864ce932956d0c90aa256551738b134461a3269a48acb0c61ca5420ba95b0c73a7d171a74757c1c8c986519318985d0ea8c9c4ad1c23ca65262eca323254d5c99cbdce2532b2531341c89d0d5e4ad2f50e3eb716e28dc224ce7146af26f495889316eaf52552177070aa57a8cad5082295f850c770cd4a95253339)
(br 99
(br 87
(k 6 10 0x1392f44c8e19c9ec91a1c999d69589917b1191895b568e9322248dd643c87ce6962849d95b0c44d3653d13a5868a4e56e7068a6e26446465ad3312ac395adc4c8693a85f1d4a1489aeab)
(k 8 14 0x48a6c5c9d268a9c4894ead0e94458648d0b539a2a123a30ce1474c2384a12dd0a21cb348a645b93970a628e8992de26a90ea4d9226297a4c453ba54214eb9122bd122ad1d25c94e68a845050a2e4e19c9398ea64a094f70947989595062626e3aa933dd44c4bb4989928494cdd8623aa9a4cb3292acb0e1642c476d69796eab1393394947ed65ad1e9796ec39193116ebb2cc74a5e90b0e664e4bd1277347ca398685d5e2644c8ec1c8eaaf2f1414c8e15089954ce5c73f15a26ca0af44db0d7268939465112226d22268a1532524bd54b4c74921708e92a69e25298ae48cb84a922291768d54444db3c48aad4e24c8d41c5cadc94cbc53922d5999214446ba1ee124470a52a16189125687b84619c293c45329d))
(br 93
(br 91
(k 6 10 0x12f3144eba4810c570a24899112252a56b4470a22ac96144933748ed29c89b465239d352c733256a745e72a11399b8e94e68a2b51194ac42527d899d61b7577089eb448fd055ea9)
(br 136
(k 7 13 0x35cb956495b846dc9c27cab5c97a50962565db5d09b7089f2348513e9d5c86738c9acac93d0ca1bad4216c74a933711e9d4884e8c49bce562c304ed0cf613ab92850a3ad1e5a55b170f64295138d2250d634111a6d93e5589d748792146d9d29d7087927481d4483ce54216c9d48a9c5c8a330ec614685285c250e4ed1)
(k 8 13 0x1a25d1727089f688d150a1470973611625e943390bab0850ae672152689744992950d8457963393d85c9a36117261963394787d18640ae494902d12850b070914e881588e1548cf508812e449ac4a9284509494a48f58d74fa39c489ec932c4384f6384a1498a1589f4274f655d26ed998b924436926b109b3e8ab4288f369434ad2aa16184e9ec4ea7c709b6811a6ab53ba4998e1a192183881748c329e72584a118968d0c48942e916339a892b4ccce8edb0cbcb0c1c5c94271d0c999131e4fe2c4cf39b184926650ba436dc2854ea8c2caaa4851e4a5424ad271b733142c329dd23a4ed1871914253ca448b465e2e4b124e53ba4579416194f2917239b46864d461ba489aa4b128672ad)))
(br 105
(k 8 16 0xa725459a7416d8659ab4498378b8a725d1a146930ee8f25cfa44911146c313653c5c519f4f25049b23c909c43a97a791465394999a2e810a34991e4b9f456a24c22668ca0418a2e156eb538fb110ab5e911a4cc49ca2341428444eadb0a388b0d3ab91268f8a7888713555e1d52e0667d1d5463a4ab0fa44b5457987293689b0e294a4c8d2545cabc5791a49a8c2fa5cc22f4ad0fb1120545273290fa4db54f230c75186ad27d3ab109d5891db0aa207b4121eb121672205412149d3a41857ab1948b94ac9f2b43cce6321729d256276b243d17b1b0c4a53e91c9e229923a949454644cca5621265927ca4a8aad9093329e622b5291268ba0739a0aa45e91da4856a3abd40c98c7e5e21d31173278894908751af45ca52b111143b0e86d1)
(br 117
(k 8 14 0x35c5cafc87942c30fa2f53253a5c888d73169e2e4b1a09394654e1d4a1618c52f52e2f5110b13e94c6b98aa7142c3488509f44c9b4429865e8c329e2244542911325ea5ccf7505ecdd27246384b19bdd5860eac318775538c52f5321426bb1488af52e2f5521622872ac3166509f462a6522790fa0fab76b9030fa4ca4ca11d349628a940c5c8db538ab48d33115f90324c3c9434acad5c92b55532588e348d23110b256a85869d091548ad45e4248d174ae920a73345d6e27c91c5d4129eb76b9231aa9312ab72ad8a254e92244ea449aa32992229c92ab106971a065588f4aa8586504992665196331163290fa4887d589594cc457a4a4a1a2323226ab5fabc5098a5e8bf2f6ba244af2f54e316822c4b70f2c515588af5322c487a84a19429d2629ba86af14248dd248d2788a628ca458751)
(k 8 13 0xc327cafb5c618eab12f45e912c50b26ba8461962628c35e895b0d4229cc33693738cc26713747d864dd6259947628c35e93726eb9272b12cc98af49cb1732792728c8c3449d235498cdcce26ec31c2c53cd444458650dae526629d1aa38cd5ba8d5b185cb3c6aaccf24e4e99f93aa91a250d86286c33591327b2312761d4c5cccdb6344a1c8c62b8c5eb6c6aacc56942445436894370962c3a5868b6c3549a2471133ad69bb0c4c9869316eb58c36da46a39585889988a0ebd1b6bf4d84fa8cc31a2618c3a59ac918e748daa4e8c52ccbbb0e967b1ce346469b146619372b068d1d46479373daae06af)))))))
(br 147
(br 102
(br 143
(k 6 11 0x186e1324d1192852a692a8e2ae9f2868b6d9ce274a5d5d4d50d8630d0ec115e698db92a6468a5230cdb26f4d60937264a992a8c928aaca49497341a18c31026dd069aad)
(br 168
(k 7 11 0x4bcc90f66d8c381d5c99a4641f1e81aaeaf0c32bd82838811b55b3b1122056268b9c6d8ad3260641e764e4c90ae99578e1345ce3113a5389d5a4794e5c2385324a53317681649a28518283864c85853451e2ed294e61a2ed2940898b2464ca53aa1)
(k 8 16 0x15ec334cb308f908db9c88f9893ba0b144deb223ed223eba2e48f9c979a28c130cdb5cc8ccec5cb9ec63049cc348ba3d5e69aec988c3515826998f45d5ea70c94d5791924fd664232632496629d2ae2853140e66cf26633e72819214cc4be428c8d39caee764c5ce40cc358531267194e6af5b35255d0db4925bc8cf28ae1b08bb21ae1ac94d49492d65618c8a3162c1988e7206b133e823acaf1775739c23d773b9cd1c36d824bcc1286ad182859d9074ec619b655e77430c3609474ed63395786189929e72176c360dcc6d8ad30587571824e95b3b50933183434bc6dce5cf29)))
(br 99
(k 8 13 0x13110f4714e439194ec7c88bb42458a3254e2b4d37691f55c43cece74eda476a7e18269368cf3b50a325314e9414c6eaa92464f529538a3325da0e99eb84a39da8fc44326c248e232922295ac3194e9254a423d05535d17264942314a13b58229ca128e8e8a112e946794a76dd45394a50d74f22de7523e67de456bb499ca50a5757517685548c31869992b67ae4a3976e1246a389b99b245997656aa499a4695a853b2116651891738992a556304c310e46646a32ead31824fd52ab76891146599ec87a462f67ac312245aad4e17ac339c4cd876322c61cfd7626c539424cec630eea7922d3f34d9f391861a68fde44fd873d1a729539794f59e3a48b4fd7622c9b2acbb152d3768e12aec1253071772f2528fa66d529e90ab53b45)
(br 105
(br 143
(k 6 10 0x29c6b22c5d8a52bc77619ec51848a8ceedb1aa2451e494f61dd46ab1724e99148b3c619ae2223896691a8860c4488a33514e8e9575523a4c3a28b12a6429f)
(k 8 13 0x2146d5d4a3d74a6a6a2536960a745565233cb1346b627e8f211622653a28f231564ea6a9f0f30d48d44679822e5621650d4893339272a290d54d45bc9755170619f6b2a69b1329caac2758667956bba88bb2c4989db2317753172cfad8b9355459e9533545ce34609ab2143c6ad168f0308f43632688894a4bb60894b068a1db112325c9e48ca14449dac19c929253414c552bd1a2988b12e494a62a99c90d2eb3916288a76a2146b115aa990abc4a53e112873690a4a6ba466ea44474c64d1232acb06a215174a44a1a1ac1a29111478891958a4488a14a38919990da2b06724a4d7344949aab118299ae6422c4a2c854112299a8f392429cca5521aec12e49eaa2e9246a8c44909a1a2945a8c64b0969a1ca53b3b))
(br 117
(k 8 15 0x90b0c90aaca989faac9dcdd864d62ebb186608c39d8ab21abf30e22508995e818c0c55cec30672a12f58a4449791155c944f956a7182569039daae23d42276225eb0c5e88148d05775125e8e8c39190351464a835d14f519d8b129c98a7551ab8c129d7b3d09093b60aac5eafd8a274a318254aac26622bf588d71479b17e7d2c54e21490a7325156a7505175dd1c61861a9eea30cc517e91a9d8226ec3187571833b176a12f6a25ccb321a30e32496433b2b2a14eccca8899608c13a53a4fd5214e4cb044c9924d58222e426a555a8a762230486a429d18227cc14ec4460d5d0a304852a57a2ac4ed844cc9f61c1c619765e937aba243ea6d4329)
(br 135
(k 8 14 0x2669f25c5ca068b12b5389d2c422a9cce21ca74acfe2e44eca4b145b0c35a6621d4eb30a1768c3589034e92353a6c9c98a30d3a2a699b6c94b0c5ad86445b75128e50d87212525894f3960a8c9187b26ca36d8e759aa4988db112c3949292cd52247292d66dc7c6dd1e420ab2926a6db84949ab592533127691937619b7210c96a8db9ba1a2250a91162628db648db5fa76a230c61b144d93761ac4919376d92961bb44358659a9e72af15d29e86a9a66598531932529c929a3134cd2b14e3a5253462640e67472ba68ced3e55c4f8f655e27530f7332cc92a8db64ac7d2072522c94a8b337385895a7f21a3dabc2ba9c83a8626d0a1ad469f11f4ced668e7609ea669d3b2b95dbb9434cd3b4fa3d8650cc32ce2ebb)
(br 129
(br 84
(k 6 9 0x2cc8c92f988cf2e4d5a0da44f99e435da32523ad88b2ae8e17aab4de7b391466a93b51f3a13ac13489d428b321c9b50c845697f45)
(br 81
(k 7 12 0x2ec4ca0461c3444b548caacaaa8e1da4553487b48d718662aecaba88769b476a64c51ce91ccebac11aa5c9ce919599b8cf18a4f7327918a76a2caf21a6a91955d45224cd5b17ebb29d82384a742ce45c942a88a73b45cccd82354c51731d3c8b919e6d172c54751648cab57c84888e115b1119f19a89194448ca23516089b2b28946462ae6429d)
(k 8 14 0x74a3c8c91f111d2ad1514291e56d1456992172e917a8f0daad488bd284c942ce42e50a284b9478ab56c848ca22444e9a889fa2911326429d23ea38618c326d775147c5dd6c5dd1e4230c61aacbf116449624958a769245d98b21b48e11c28b1ce3b572ab26c54cd5559ce243839bb0eae4f4a3d0476a7aa3ce459993692b264959d0932628c9b489dcdc71324aca76af514893713eb91ceb313e53b0ca986791a6e66c126651d0d1ab33b49693544ee6e30d3b869aa46556911569da76a25ac48e344dd1c2461aed1733d26e4dcce7207f6b26e889476a95a7b1774328e8f89756a3e42af)))
(k 7 11 0xed47c5de6e73aec57a2266cad8f88b28eed13ec5a5b6c4dc4babe8612f436d925598ed0779baec50d7629d929cabd873b117579724d82ee52af15e51ae49b6d8e729d6629c509cebb11eaf272a361ccc36ca1458ed518ab26c51957734448cced5f232667391f5196f4cd872b)))))))
(br 144
(br 105
(k 8 18 0x3ac949c48ea1e2bce30712e4e8eb559174e68a24d1f94ab44d95ed50875793930d26888cd8fa8c9195a679b61624bb5439a3e1dd765790750d164d93b4b912ad2724eccd56a3c8787da48b1579318fa8cc226c889c44db544da3cba94a45e8aad22224cc24ba8cf223cbb17687c4461a8c349b658ab53ab91d63b5866b8ed818d7252cd156b98f8eb4a4b935c639622554ec39db0483a5e8b8b9296062ecad5788f2ac959728eb54ad9d9251aa55ae4a52be3e43c62a3ad5126a30c2949daada4aa45891f6092f4789350c5cc7d462f25123eb1173410da57a3f295685ccee22d1)
(br 99
(br 78
(k 7 12 0x12f40c61ccc5ba0eb920e568c395a8475a66a9186c11725698230ca118e44839114cd921d4a75090f549830d13397982888c387861cbc97a57115d9070bb45c44d5304ea6bb849793b44516216446532b1ed863550727711538ad769074bc75ab66723146768a7759478189328e56325257192f356674f)
(k 8 16 0x13310ac91753c95ea90593256e1f60e33d5ab915a509722a8b920e5bc7452aecd7186ad3c8a52e453a851651d1f578b19e5392170f0555195f1d2328fb5c7213383a22b919ea125ed1216c126de4219415c8b92b29ca4a68dd4f242d826654118245b245d9824cd4339428ad66883885b19074595e41c88a9cf2b91725d4553c8c342a84428b9254f2d12168fb06f2055308a719e8b4284325f473cae48894a38d5a4ab24c1d09d49288568861ab592235390d2ad205823045b9467926ca52bd52ed0a12a949a28a16691d20e99a8461b24d14293941d5219eb932451875cae0ea145844539c39615167eb9126458a33e92f9994ea107d9faa4f22e43a94ea12a55e28ac360ca4a48a3254f2334a316e519e5722558222ca75090730552c5))
(br 96
(br 153
(k 7 15 0x1cc73d8cb7cec2ed3e4bb6c50acc5b9b6a317e2de6e4dca7599b651b848b8a6eb176538bb1315da34a39b8db868c56a8e74ae52af12b6289f8592b40d764ed3a0e6bb2ce2e235a227cd553ae45dae642cdbab8af818ed50a6c818770694793a5ca52bb13ac914f3915f2bac93741cabae6da16f1f39c9bd5ec62ecd126d2b988bb32676c3)
(br 118
(k 6 10 0xad5dc0c8194e4bcec5d956852464ed234aede444a328870ab4d15852ba18a114689acb0ca5886c3e7611b378193750e46af1376195e40e629b)
(k 8 15 0x11f42c9dc8c5f957032472b24639d3b859231ab032070b20685cad8a28c55c0d0b1572b58d3c40d8a5892394864cee1655e3f5d0bb6da0e50e064a6564ed0385d0495866cee164ed0b40e3e2574727681c2c9dc7c8a3149d9af0b27685c7d172515981a765652fa192b2aeb65653b4ad431727f16bb795752eb24352ba1a242351256a322e6569d8f9d5276a1c7d5b5892b40c5096f5716f3b8590b3acab9d66bdb4a1a575920f451769595b3b94b0ca590f9daae50d3b286af8f8eb1439daeeb650e8f171d647d0b61929918a3296c3958e74bc97d1e064ed0b2e688c8c5c94755c0ece444bb1773b2bc5d97f0331881c2d1f51e3220691de4819468928b1910331588b34ec64c0d2b4ba9ca192b4484fb0c4fae49b858ab5383aae4446b66d96f372574511a6195eab5d8b928c95abc9b2b29db0e52d1)))
(br 117
(br 80
(k 7 13 0xb72868b20e3bb0c4bdc62dcaf25e0e7d18625cc3a89175794345883b0d1749461ccf5e22c8b9e42bd866d217324f2a25793324a611115b9f457a1ec3c183c8eac31ae7d13a99a8a611863ea17323924a619172ec5d5927d11243b0d3a2dd332e72519ac3a893340d5e1dd0b38d167b146978bb88db44596e4dc83d6d86928af99cac51a5622ca39c85d9f46aa73811ab492be0e35c95aee224ce4aa7)
(k 8 14 0x2b44ec65391aa2d2c34e92a690b234a042558a13ec34e94a792922bc81ab6862765e2ee4a8913a48d2b40d261ec9324a8525ea1a4a8f13a85b54ad9d86a9769d07b5da2485a66ada489d0c34e91f334a55e25ca1a569d15652ca44953abb88b24206a49846b94d8592371a5285458c535c88aec5d9ae9729e6194ea33c93b133a4c1ca3186ad22e9dcbc64987114e94115653d244e94f3b253119f84594f4711683a83290796accd5eb91164794d4e5466a9392b49c9ab03a489f29c45a3c4ba7e50d3aad116d59d93f2b495947390a3a4cbd070b730b55264e52b286998e3070c63e92a22c933c8c93693ad518a6ba8d5e1c5491866d22e64986790e245a2e9d88ac4928934ec6aac451b1449ca516604ad1a4929dc64a146ac0c929aa36d5b4924d3a4ac6a95b491aa97a4b3b9f86294f471b6355924fccc6aca55ea9))
(br 102
(br 86
(k 7 12 0x47984c3172d12164a51fa59478190b47c6dd5ca1aaebb40f562ec8bb8d0b1731fb1a2c9b8e3a38b938e3e4acb74e50794abca29625c5422c459a48a194a321cc8b2bd93510c342ca6c7c61ed5125b5072af454d6521fc3ba5c40a2d6242d074eca6c7ea33f24a36c85ccc34c949aa7717ab86da2f4f385451733b3d89336cca4ccb4b0e5623e81b24a1b846daa54e9d)
(k 8 11 0xe35853ac93444ea8429d924fa2e51e1e28606207512669d1773f97a3c619662571f23f3f45836ce73f186324e69d8789d1334eb249cac4d15d8bb10a38a4d2e47ca1a7695aed2323e94b0d5eb72969983d9dc61a16ae2ec5d9728f13e85a48ada2c8ed445da1e33ec68f11664902851c54223c3daec94a6695b0d5f070b18f8e734572508a6a5ee71aea11731f218a147c61a3e95d5c92c0caba564de3f63458d1062a4ac444a86a24ad4714d58972751629f35d5e2dce709238ac45d90ae12853aa3))
(k 8 13 0x12b2b4ada56286c324cb3d5a2c50d6e24cc356cfc56531a1ab628511286ad9dd449589fb0eb22dd07a2a622854d257111aead9da7435e3e354c530c619524d697637196b1637691da89638fb0e864a494a8f4b28685263392a6460d1a1aec7694d8fb0cb39d861ca656af1c21ae4ec450a314ac9af251365cc451e1b45c9128b187511a2791869d568d10a16ba3a6112b5ca14688b118d446298630d42165a24cca70c5a7ab35d1aa855c9e470871b55722e4b3162c53c88eb446ba84da1aab942a2c38586588d75ca754653d5118a6bd1c47c94a189bac6a21ec8fa389399a3ed5172648b9428c94eab44991d6192b6897e256a1d1d3347d72a35785c94a7917e929aa8b18a64a4a56abc578bf56a755303))))))
(br 117
(br 162
(k 8 12 0xa12c450b1c58a2cd317a4a8bb5296116f31253415c8a4d84a4a0531648790e45c9349f916897084d1d261176891732950a143ea569992f48dc222ee11d28bd25922dca4ba6625fcc9262d74ae3243cd513340cec74992930e940a14185925ca86529d123a19359c8c923e5e25f3b252709474a563575b9192e440ac60ecd1622ecc24c4b18b8fa2dcad5392b184649f4a4c5ca74e8ad126611f49596294d048ea5258a9e7e29da642cd516f47162709933d2822156f2945aa461aba998bb8b9174ac86ccd4e509232831722ea75e8c34acadc5eaec1)
(br 168
(k 8 15 0x284954644f19303192551c288dd499a3292aec748a1619294ca8c2c58664a2cd31665f907287234bd2561976272c34bc3154a50c95d230cbb272589772f10e58c8e221c72f1162c58699c8c285862cdc640e1623d772529283c75923a4d598933222ad1115f90761ac423cda41d2a40b26329127688893444c22652527729ae9254b91344576223232165c50b44cc38114243d47889239dd744a5864be4abb9f892b54d3252445324a64ac9142c524a4be2250b0e963a488c8c64cbd3126e98c66064d474c942fdd3230ff291862ecaf64c66669d16222cc3818c318a539dcafab8a74a43bc8e7648d292749cac45664abb8896d26494d65315e8acce422eb2b6ca53150b0497a7e9c8c2c6676324b18194d2332f4e52624d03272c9a4949247394c52913394b0542cd)
(br 102
(k 8 12 0x11d13a509832918224a9d306af312d292abb4910b51eae466bb03232988a4c648ccc5294e88c9295050b5726294a473b1b6a1609a73325e92850b854124b31ba9252f294d5c97a0f49c388187342d5ca116e43e533b608b169d2c8ca62a0923a4892a6b3b24b032c2948c398a835723349b492b214a4a53074954dc084ec65495045b95760ca6bb3f2462c486b04d3998c12c65243eb648e8e44d2b2469795b3b4993b30c53a1483a2d3fab871a2cadb04ad9633f508b12b68b132d34fe9339)
(br 156
(br 84
(k 7 15 0x246c522464ac4459737906d29c64a4cc232562629123845eac4f22c5822f5a7330d3192bb29cc24c4b93258a29d122ad234bc98a931758d1c9793f34e3a326335b22e5651d0d2648651e8b13690b81578b15e92545eae24cab818c9384b1a4cf44998215e7d589812e68229c62a2d4329)
(br 66
(k 7 10 0x172af34c449322bdc245c91a2f491a670d75722bcb950b8c14323bc92bad9112e68e244d3119bc86460914b3998dd966b9262c19ea9c5098e324b95791756c53cf54760861cf4a3a267ebb132444bd5c91d648ab21ab9608b94754329)
(k 8 14 0xe94fc5094ec728cada7a48e528b0b238d162f5a630d291264f12a6117ab8aec539628b172d306e34a391d94a7a1d288abd3f5d92928464ac51630c91ead46222b9222a49075eac43a57651916a1de85ca1aaf186a3172508b28692a8b34f1a55142708e12846aac48ca1a4f1c29ec0c50aed5e4a4bb31e7e284b119303459b448d62ad8c94648bd1d5b0f6539a77971931384c7262d399dd49187f23e2e1dd3e32511438af1175cb8ca722ebb2628b90e9b992b1a3864a2c4595ec30b957b1492aecae8dab117243966a79e91d25f6b25f5d2334f23341ad850b0c6296250dd45c96238e6e5983f64abc41f1e38966d399a446191731445ac491af243966a79e8a140cb12ec9892550e46a7a388f1c245e62b10a623d5f8b93743586bb2568ba462dc8abc966a79993b58453af51114eb90a7cd8a1ae92399d6652c1)))
(br 96
(k 7 11 0xc329c4ad4f4756c40e17572173f14e9a9598c89d24a95a9e62a0ccc2f6166292b949254ac5e9525d8c318d0b298791956d478191951c5e9525d8bb4e8b942ca67e45d7d25298a14538bf173735d83342abc95c0c5da525ce2f3b24abd99da46548cae5599492bad9119e8a127a58c468e42d3d819114650b56c91d1c91a22ab9115eca67e44c959c3591079d9a1509135eca49dd044fc66675d)
(k 8 15 0x12f2ab3d19263d1c4f547888c93850b5707d94a8495a5e9ed2497a473b2524f62256d23a4949384a4ab24ad3dd8935b492311de9252b294c47321631169c3c7492356d4788973446322147107d6492351d325cc4488b02a1246b194cfc9793d51e2251d23a4a330329aa4891ac652385498cccc928b8d1e5245d434966243e06494495929d13ed3a591d21f6b20f4f25297c9494d067e3848ba2627d1740f56cc91727a94eac70e674a316ea4a50aaf0db129294290bbacfc8b93ed32624093164a7666384b1232d30a194a2c70a828c9714954194cfebaa9))))))
(br 129
(br 102
(k 7 10 0xd14d48fd2495a3f4115111eb12a632584a4a159238cc2d45a3251255188ed24a4d44a8d055b431259893313b1f51e9226492b248eb46a2264a3a0cbc2a69a8c9a8d5c5dd848fd36322a5591637509b6928650d4662186bb2c682c1)
(br 96
(br 156
(k 6 10 0x1312626b2235b2634724a51a47331da868ed479314cd2f9b92555aec30ca3c4cd72a33b488ab48dc23b52598ac473a4a4ad254cd3e26556c525e48d259d93d21a6750cbf2a6624452527e99c8eb2a7)
(k 8 14 0x1195048ca837b1598f931a3a8c929258598ac7262a09413158e56d4750ef7634fc4d6165663e42eb6a3d5c8c89b30e624ae833328285a7a42d3d226abbb4b1316624f53128f199a8ed2624fc94a3c465e262a0c2d471ab5b9593f14ec7316b929aa0c34aca63538f91325670d6426e4b3128e5dc6489d06676929a2673523f3dac851e473d4d5c22b33d2a747888a6c7c9bcf5472265c9c3338c90d47d0b2668faec6aa76b1a0d74b1a2648e7621a5126e673548ca82d71934f2a66183b55c4c2be333b4893329c9ec8dc243541186bd444a1b69192bc7694ebd186a126f11ac8b129b1932439cf28c9923b3325ed65430ed42afe6351))
(br 84
(k 7 9 0x9dc9497a3b4923e33cd5708d547d2568d0497a3e2164b3113b92a9b190bb4ac44d76bd14abf748c93a5191c341569491668b0c3416ad14898e17692b19e64c6476c8eb63845c9c244c9b3cdd4768c74993eaf99851c748ea6233e671328228d631926276c8e8e4745ecc453b867b39)
(br 78
(k 7 10 0x4944be469ab849d8bb28e569aa4a56d470b33d91c4451947888bb74c64445865f9136291146492a22c9578e94c4c91871126292c65764bd3124b1969d448fa565f91e56876a3ee92b4d563845ba5a745)
(br 162
(k 6 9 0x22489a3e912a28f8c93c916850f28f1d2344894287922e72ad2725e5d26a8e92f29ece6c63a4bcce6eac712f23ea4ba4d5488a514eb93450ad3)
(br 156
(k 8 12 0xed18ab32b41b70e326eaa718e434bd99864c445cb54aa2f4c936abc4bd1e1ec9f7495abb1755c8b9aeb4c4c9da3873230d162f6a22c4c333c70b1488af6ea46462b84da11e6aac46197ab92a913266e1566baa31626486ac768e768c925737998bd30e7a21a44cf6e91d259a3c5ca6ead5d8c53b49b8b3c39e4768c39ed8c316669eabd8e444e90ed88a7a5525e38e335d23238919438b959e35a651c87262ed2baa39da30e7a1da629555dcc9e46296274847ac633510e243a6eaf1ae48d8a5f99e8b51a442e5c64c5da53856b8ca71c62e54e7914eaf638cf14971ae5463b44c94e67ae4e96989326ebd222b9222a124aa8b257685)
(k 6 11 0x4bc89986d14c489c4447d86e91631926264861c348f2add2344ada18d13265e4dc61cbd1988aec4dda24dd0d748c346464c8e224c53ba18c947daaaf1869792f47dd2989258c9a2d3)))))))
(br 135
(br 102
(k 8 12 0x125182a2d64548a3588d120464a849dac60e55caf5b89dd844eeaf592b24ee0e44eae55d3bb0da48fd1583290a95a51e61d63173810c3aba87695156e275465bd1f39c61d5c8f925b0da54560cc44cdc2989a22df29838e1a694349531346d2324709a325ae870ab68b490ad7184cb8e8e075709af29d63331352a563290fa2ecf6266ae28d4f475792909949ac5a62e53b14f4eede5fab254ca55b1764cd1d825c55b51e7f39)
(br 96
(k 8 14 0x1253842edce8f97a45cc39d8b7b0eaf3118630eb2356d64ee0e2db3bb08db15ea330eaf290ed619314a5771123eac931738c39d9294c5423a5435e93b88868929619b4551664a51161d2ede3a5294c4a6a224a6634b22294a636f42889a66db42d2e384acc944edc333276286b329227315dd44b0a9e2ecc39d94f44c91ced2218b1322699d3c999773b5c91744d3b708991725998669bb44cd86a7129618455caeeb24953711ac521ab125669966a798ce426eb217759708abc7ea2534bd55e622e4d513661c1c4fd5e52187292569996b94aec9da9c9dac67345)
(br 156
(k 8 15 0x38cc312a6117244d6e6a889a4ce33991338cc255222869aa6d2e25e92b44f0e444a1459113a4ad06888adc619c2a31925eba4aa284e1112c93693b1c313ae8b13868abb0bd5c8b94454558b4c709424eca1226e1ae8a13868ac72665c9da718e9538958f6e322270a4c38586a7638e11c2b9112c919261a8576445a6851c68e89324ae3a38d52e67a3846a9c25c8f464a16663a55117258a23bb146a8e3c9290ac92cc8ea2f375d83157ab91452dac49da63116993734275186539773d256ed222c563a4449a62355c6598c91c2284e1368a142abc64a2c6dcfd7614279126af1c73f6385ca445eac5a6a9)
(k 8 13 0x5349dcf52538440aae495a23556329277491765b96b55daaa18bb2de4b31111ac894c4676246263a4e1186709299dc458e4a4245862e677116992518f2954d740acc91a2748f69638d2e3250a137688c364c94ad41c98ba461c45763446bc45a630cc52e2c919285192972264ee3e3265235e62bb1d24ee22d34ed442f4db9faa25aca94593347c98913294e850ca4d183895ba45fca4d1568c938498a5285252a95b92b4cc3465307186d513a98d358e2e45fa94a3ac474ab458c1c48b55a745))))
(k 7 12 0x20f19187172268392950d9a354a922eb122e83e3c6d987739c90748ea2af107a2891162b99c9454a53123a98ce55228abb4c582bd0cd30d82475412865dd65d23a6323a6a229d6798c7c8c95120ecdb1ab2122a8b0c9cb368a4bc91b369e1d32398d244989f2a497b392324d8e69c74c7d4e0ce3553f13a385995b39182d52fee98b8931a294a5cc714a4fa9e5f3b)))))))
(br 134
(br 96
(br 100
(br 74
(k 6 9 0x10f1dc53c0c4c89f266162664627e2ed908240840e5470d548a465119a911a6a749da064c5b240e22b11762ecee6c97a89)
(k 8 17 0x244cd282505395d6fa4e4a1769395e921a69f4386428d2429d2522ba9b204991b2a13e97a5a55d469214a4ed2353a4512226d12115425059a2249dbb52946961234b4d353a5508a0a2b12ac489b2811b2993e97a3b51a1f4ed2353a351226688d3b44a4a5a91714e9a4e12291148c63c9c71c848b9db1b17a46b64ab551623b4a72a90344d3b243270b128672a0ef4fa1130343eda2254950522485290dab198b54899133a46a825235da6ca53bd0d98193187e9449d0f7694944a526d15794b348783db364e9db48d95a5572266ccccb499a3b58f27ba893ca4d917e29c8122a765a22476911357a29120636e1f6d2f2cd9ccd4b8a824e88d9a51a102ed25a54cd226d422ecee9d0d24dac44c5366bb648a13650c6c7693b211764d9870f0e65da9ad92a9212c44ea2e770fa46b646b45))
(br 136
(br 156
(k 7 13 0x509da58b546c9ab552ea952eb352aa618ed5a8c3254b53eea469c991626aced5fbc8ed2ca323acaad2c8ba33754bc6194313de85d2345aaf46dbb752911aa768a7978996d8993b53e3b4c51633555929254a8dd4d54d5876d1b236d8a1b71b76ae4588d95a8ab29d8b31)
(k 8 15 0xe124e8baac5ce42c31326c885b68af30caa47cd934881a9dc35515d0e14ca525cad34b75a4e31cc38184d95e6197970c845a49936696236ba3653f42bac58a2e4855661c9c7195f0341d1c94a62aa8c32168e47d4734cd9938d95b492aaa690f2858c594b8462ae6420d6ed186b1c2c57ae35b1d7478193528ea7274c517ad996a7c526e247eaa4c68e4eca8972639b363162a89b3551d66cd1e4e26aaada491a168cd44769624ad76063ac55a07479f8b54d4a0aa3631aa5e9516da2f558d861de4bcae4d912b1996a449092f2deb76c9213f8c32dc955384ca8d8a4fd5d1d61f469db6a25b6432725caeab64d56da88d5a3c0d62d70ab909296d8e15f92f2771b4fc90972486526ca16aa4ed6920690d252917ad9928d91225cd452d9a9214b4b4d258a3652abb))
(br 139
(k 8 15 0x252891769d0c52f6967914e4e5354493ae912d948ab6286d96c5e9c496c2d1255d354ec4ca2a54a5a4e6a4914c6724ecbd5268ab113961a8a989292864e2452e4a45ed048fce5495d9272629c8bb93b6c99a4ec357c549c94930c61cec9c9da94af66626d492e62a1b6a1d249caf53b939352f65ad31d65257627d2238652292e118741177294089f4c8bb2445dc9d62cd11328b355356e2bd27768e908f9cc4c9ca557a267311db3958b645784ddc349137415d8b10bd70d849a9633119ab497341488b4b84669633111262963416b8db3549a96f6f0db57bb47696e4c55f339cc6c7191638cbd4d8b3157a2a72b11c6992629ca35b64a4b116294af4d51c64eb84579729dbb4f62bc9dbb45794ee117ed5318eb2ed3e1d6b316698a6cbb5b8e32ecb8ac49ca86cd255870f)
(br 133
(br 93
(k 7 11 0xb74d54d24329262928973d92d29c8b4f937619252434755b847089f2aeae30e929dbb4a292999a5a26e364d60628cc3253138aaf44d6fe61cbf25c964c5464549acdea6b11b2256425c5214a6d246e6e4548540e828d)
(k 8 13 0xe12acdb30c8fa5a6c8c33862a4c4c38192d1fc6c9368b0c353bad0341d1c9d915366a23869216349988994568231c4c58eab206c317adbb18eb3648c9b31525e5058f03a3a443ad6e40ceb53a0e1c2b31d6b736eae22c9689b53bacc3a6f032ce9d92953a6f33136708a36694f75d5ee225a8b19a9d8a742952eb1d703a38a340cdb14681b0ec69f1324f84125951a991a27c459877f1624b9324b28b6913e4cae4819d7538c85bbacdb30c5b8968b448b30a7251c26aa9c34a069916e8b206c3b08993646a90a2f4d904da45e9b28193351f56b492c5ea0696d4ca49b28d4d95f48c5ea9a4d1626324a2c4d9b8b12a69e4a594181dac5e8996cca69ed7))
(br 118
(br 72
(k 5 8 0x1c281d8420735749256cd4493a5e49c93aae773926a559695ea77310c39c9694e51246d7341)
(k 8 15 0x49d1336444d870305b579274d84c91aaf2e45a57a9b6d8e1146af2e54514229b275791e44d2edb4ecf625cb317aa32669b5b8a313ba4c845ce2693a772961c3c49d566d890c9d862bc93a767b36c4dadc90b0e1e29655abc9096ee1206939b65ba6c5164229e2ac3a391315e9d9ec87adc4db6cc3aaa0c9988521f3340dc24842a8db34c4c6dd3c919c3271b3315788ab6c51c0d72385030ce5bc4c89a073125e4868e4861eaac9d362dc3394f6120629d0a6aa24b78ce9b41d869f1b69387b9da6213e55c9d314d91f0bd3ec9c93cec5ed1531618db46d3b5cce48d89f81a7627ca713e79428852a45095251d29559f4a99ce26252db2266dd4c536266dd1cc6a82216a2216733b579034a493ac283d2451ce58640c98a272f14789adc4cdd2c34d8ab2268d2363862b555149da0f3531572bb))
(br 109
(br 148
(k 7 12 0x12d2ae8921442a3ca31129b10a9d27655881215154e48b25089579464d84d9143fcd53a22542c30bd2857653cd51424bc961e274974188922a9d25dae7d10a7585ca149dd2c978796d2e672092c52765a15ca10d242a7e4e8b10a6b8894f907418c51126293b6d24a7d10ab9878c525b356684bc4c3497957c9e2a99)
(k 8 13 0x2ec9122a5ea5b1315725a9f5d9ae4568eaac7d070af47dc2524e147d625c4e122a9928eaba08a39c74947e9a1d2b10e9a89fc74a257b231224aa8a505555d8995058a25c93a7c4fa92c513e4baec4ca76662ec31673851626b8e95d93b7324aa489fa08bd35461d367289139589455dc663e314aa923b8ac4d52f4758c55161f4da38af4e444a732115ecd71cec1f6ae4e57a147157192112e6bd252d2848aaf4a0a425ad5e664e45d9467738c484fa89177198f9392ecab8a35ec5496b368f2f12a7184889966ce48f89199d15620999ca4f1f145588b1515773319ae34490f4b44b5c22ae7277132559a44ca858a47d2d099ceaae31692969dc5d99d58abca112258a8a98af6a223e1ecef494c53a524b68fb330c65597ab517ac3282709139ca662b35))
(br 106
(k 8 13 0x27c81d1c719125384fc85633b29a2aab1a487f1af492a4b9909512c662162d72c34755682454a8b5cb6d1e332319dbc9695e6c224eb1a48b12ac4f98628d569112d4f9152c5576d1125fae6721471522ab18c91f25a8938cc52c68245663350c39c8a36b8c31c6a3aad2230ca74fcbc9d9862e84fc4c89c3d6e27d4b146265571338c44a2ac3a386727c96a9b0f2c2d70a35395158d56462847913e27ca144c4cbf2c66b29)
(k 8 14 0x1032bc51a0459af48aa345393a8aa6446d46a38b128e1e38ca7419331633b147351534122b2f5dadc7191ba090f9a9492a3355145b962215075512951b5c4c916919188b29c53cd453b5c4ea44a8a8b0f1d687d567628c8aa4a25d4ebb13291979ec9d9474ed76599354ec4a576459293b3ad3249c87a76bb40d4e50d131770345a7c8a9134ee4a40d4e44d16264a74f893d8c9388b9491e1fc8b89d1c4594ebb4188ad05450fa53cd522ab23e41d6e40d1f1128acb65e5449516f252a3551025ba8f459d92d085a38e340d565202a4aa249d4a438e4f7514647f3a41e922557b515143395e5ec5474a8697cb66a50470c545e91543e3e7f146a6a7465d3fa38af3ad3b4fe668f8e94657a27ee14666aa7121a392187b8c40d1548903455ae455065461eb12e25262a52e6a2c29d242e3aaca646c3))))))))
(br 108
(br 100
(k 8 17 0x16126c91a4b4f262a289b9cbb4739ae8b0516695e49536a70cd2bd8eab94f3316222c9b2849d9890b4be423349db084ed8539242b0c94284e65da7255a2939514acc96aa274af9a845cc439c853915f3513a565394d8bb579af25273553a98ab704fcbc4dc4d224686b93e7d13f174a925589552755d1225893b2512a4da9c5791b48a2cf646c45a744da428d5bc449da067196144536494ea19ccd1c488c94669d6aa629114ac1c489c644917669615e931444fa4e891262889f4bd2746a485331365589b9392d4e6266bc944da6676917553a9136292f35c53c45074aa3c6693512d89d6453b342ccea91b09395549ccd4c5256e22bc2bd273aa44ba92a7d4762299)
(br 103
(k 8 15 0xa311b5197558c94a8a6250a142dd4229d634512324d464289f3896eb52162544bce77358d5326a2d63aa38d91123c994849528e0625ebb42d1b9989529c832ac931625ba8e46d70e92292f5a93946e2a2366a2427113a7b25e8f2dcea2431d30a5ac452942ae44bd39247595889f2365c9d451ac4998e8752a28108b51ac4999a92545652cd0fa5451b1273f6b95922494d3c9aa53731736922e88cb57646d312a333267218e8b08995443dc469f7d1465b92928526266237313369222285332d9c95b4ecab2e2a88b1be8b9b4aee8f1326220e1635d1d1472791845aec97a22d70ea42a4b1d8d897dc497a634d24eed27f29272a28b792c766651c2ba66bb2724e4eb1d28e5d9299ca0e269b)
(br 91
(k 8 16 0xe312151c8c2669e266b25657a26c8b58a6b1314d97a6b1b1139c913908b529e36264b527e81132ac8bf40d44a692f38cc57b1d13a2c48a274bd2534d4d490aa31d26a3aac49a9166617b7517a94c943ad635d0b1ba929a893a9f8d78dd3cfa4c46ba76a6ac4a88a3a69559d9571d1266bcd56a55d2924ab123aeb29a58c6d2d4595947438d84b128411335669338ed45330b2162e46bacc8eaee662cca347458abc4c69a8ea6c9cae636264a92a2b92a2bd162bf17a50aee26ed21650eaa4ee8e48c852ee7e0eab9176b1216b515e53b164227d6f172418eb4fd2c5c9335d226bb9687328c4d4e642c742e4bf3989942a97551215a962bb8d91b22676af4c5226b52269aac45e626999cc4444d8a66959b084ed6466a33715850244cb950896a731333487afe6246499a373117657ce5624e4bb46e2317)
(br 88
(k 8 14 0x25cbb2fcb924e495764bd2966972a319b0716a8999a5ca3c1f6464e52966891c9d7e9924a2d60e24c9f25f25518654cc743d9462ac8da5e9b24a915e93b2ac9f1227b24a97a3c4da8ca6c1d763a4995f897c5572ed17e1d2d3769491d7592b2564b99ca33a11267491f814c57b17236a89c6244d7598eb559154cc98a8d1b1368ca3c99c1d7628d1b669155c8674748d9ec97a6475c1d7f0b0fa5f91b4ca2e4fc90d6420da635d774d24e3e8bb8ed442ace24cce56a5445cd3c5da2c8ea64a8a7249e3ab5aa89dd74aea9b0317f21929792723d2361c6737514698ad45fa766a4c49113e22cf6bf0e246555aeaed2b11)
(br 85
(k 7 11 0x27f032722657e44573131333b24a264a78884cde5518e8b52669b1b22256e362cd1e28c97c456a102e91ec8f53891253171d31d10a4095148c464abd20648c5ac9e2249e721a71348e4a6149d2a4730955ea4454abc9b146b98dbb49097e2e45d966b518e9988903455211332d928d744e5e12a97b5c8b972911aebb0995fc76370b)
(br 94
(k 8 12 0x14d24a51d25194a48ed648ea928c8993b6b24753546492d6702911ce266a38e9da28d2f1ae4dba502264ed48dc44ca9a4095938959488e93ac94a6d138589cb5c6ba04712729176d845f89524cbea9a94c950a16b2f2164dc951e4cd2524a9cb9c5c6371d2529a92992bb5473124a9a8914c90348c8da4c4ca367b27dda24c7394e49a8c8192351a26998e8a352c1f4b938ba475931818bf99a5b2585d445a8974c89126c96236b5318d79689296a4c88d5398e462ce2e2bca7a9c8dc2c7693253cbc5be3693a5b2315e59c5cf640c519032cd4e475334f262ed15e3ead49cc5d265c5472c6a3947a5923a8c0c759764bda654647271c6698915fce4388bb8b923a794792cb53f11)
(k 7 11 0x18c53546b545c2898a1f53a214a35ac442d547351c689ca49c9d251a6a41e52242c588a7c3e9522ed4e8d25a127398e93946ee215ec7508b312d8995593a3abf27249d5ec788859b1493a5219b038eafea29910b5c8b50eb0342c94ccd765f945262889d444572b51315ca744292aa923a53572a1498bb2fc5f91645536b946891d8459c448895e49d134dafd32ed)))))))
(br 102
(br 100
(k 8 15 0x2549492544922102454e89d4a94c155122254a5d09a494c22eca54492594885914a54e84aa6a49e4a9d206792429292950cb4948a127586af838638511d54e31cb945c2c508d24d6b6cf18e4591d4bc50ced4ee30d2184a7499421d55f338d9ec588cfa08a58ca72295d258539839c42863638c9126d07162891628ba522c45bad236509594e914878e24a49f5485d488794e8d64a48491a2f1b3a48dcbc71c1d4a2955512daacbc52c1cea1d49d4aa3c3093a5e41aa766a4a5692372d52883a9ca0c6d393a92a991863858e42d16578712557613a951124ec964247c952d29ccd44ed161e2ec49a83331419dc2c9cc7e36b7)
(br 88
(k 8 15 0x4c51915ee114f0b23acf0e73851254972176520e790a24a94a64a2f2892e4a926b198d91534c3e94f1b2529d978e74bc495cf29252cf9ca8cc4aea2be4a33e72124baa525d11294c9539519214e4e3071ce9c93b21e9da46e11c3411c729928e148d17106919c28bd06364844de8e8bb84aaa73298387940c9d4fc51c6e5e8f22e485451d68dd443caa3892e91b4c6ea116891a53115290c64e245427d132113a87ca64a276db4bc8aca51d33c45c5e72b7236c49254d49fb16924bcaec96b2546821231b4be3222d1b23636e6b199c939315250eb9ccd436d5e4ec565299)
(br 92
(k 5 7 0x28450c7451a0e36e524e5758e9d48a85bd04e2504b742a04509294d6a242ccf36e8299)
(br 84
(k 6 8 0x4a4a52524cc744c94a45652e713249852a8c995f8935994727d5ee11c23863a27d1da08a329652b7)
(br 80
(k 7 12 0x264679cf350c244c749a8af8a93a48d7d14735a892d147350e99ad0c57c1c5da3b2fb484b6c289113512771222b35246a32ab072a228d8a50e2b2517648cbeb2274551772513e5d95e8514653b1692e11462be0e978c355461c944fcd45da95d329042b3d3b8e91520483a965321)
(k 8 13 0x33c9d861226821153a48a0422e768b91f23b3b45d2961894c850f5b9414cd2746d9ea50c35787524d4622c795a44954e51ca492d250a4544f903c504574e542ab8924ac2429d45b8a3226c3354e8b741c8dc5c42c9475a2c20d0721f25538832dd16890893d9414954628cea5a61e610c27491681528b7166878a38eba424c42475d3610b78ea152a12c931024994a5d0935988b529ec27d6630d4e52a3c2ea4a0d49aa4ca5748a52c89317632a32a2296368548b8497a3a92a5a15f1b2768ee26a25a48da2b89a09254d45464a1369127e5f2dac896afc41d3a26e5a9fa9c29e4aafa48932bc8ab9d0b33c9693f41a3ac325a3caa2b77494743c83a7d1d26a968c36116e8e8cfb09c46389d295865aa448aa5241e3b511958d9398ad063299))))))
(br 105
(br 84
(k 6 9 0x13b18b1d13f2f12652ca44b94f171265f91d5593b1445d93eab908af45c93aae32354a394bb452a5226d3e4bc9b9c898da4acce474d1452c863acf23a4bced8c8613b652bd)
(br 92
(k 7 12 0x22d171d2242bb1629188a2e484b58eb0c485268b929aa91124e7212f21117398e824cab58d45331271f48b549c875176ab57c88d34a2ceea24e48ec6451a263e4e5412731d2733524f4d999110c53c95142ce4459394da9f5547652db13197a522962224c2d4eb110f3359c88524eb50f23dc863acf0619c93945cf214688ce49ccb5454288cd4424e733347d22bd)
(br 88
(k 8 13 0x25f5d23f4527676d443c89b3ad1ba88691e6bb1113e8e9334eea249ebaa2c6446547311368387699dd227ca1225aa4454649ceb12551cc4518af6aa8b194a4f33909f3c879838970d23cc4461c1cf61a46118a6789b36aba791394dad5aa184c313e679e44d9128cad5472118667833ba5071daa35a8d74e487c649caab29309194a4f315149748a31ec48cc6558b349c8dcde76e9a884d5b6e941c62a62d5232a39c87692361ba68a9122235c769ec3199e53748ed46d0713eaac44e21d4e9223194a5469d)
(k 8 14 0x13911218cab112937686988ad44995e4ed0a0e2ed0e31f1db335aa948b93e558b520cbb6d99e9d15e126ed5a93a51551528ed38c4ed179cb148ca946d9274e5da1b7278fad476a76229108eaedb625c42aec93ad5da115b18852d89f9ba9a8922b071aa7729a9b618bb4759e1aa4fc8c76cec4dcbc6a9d22d5471d0616a8db8391d51ca6422748f9dab52aa768c35d89b2d53f2119e94cb467a3e719174d8bd83ce622a1))))
(br 99
(br 138
(k 8 14 0x224610d24bc6144922bd2369514683a7438559227294e8ed5aba44697aaaa726b874c3c49d56464851985855926e1a392f35d47555214668227ebb2274725b554e652a92aaa08a3cb6b251d712936174961948e116a918ca64619325d491c9499aca621ab231c32f1565dcd5d2147471869ca1e5dba49294ea994857ca642a128e498a3769473b56e44ce941d43242a1c8ced61870d545196f47858bb44d9eb9)
(br 162
(k 7 14 0x1732126676b84a08ab4591d465524841a4c3793b452a2455a7592505215c9ec909522a4a53dc944985d648ab2a4b095691768bb2f447d56e124293b0ccf15630d6aed44855b241edc2ed4eba470992899212864a324bd7482edc264c6c529af2113699c9e5e8f1868c95b0a18da43632670f13b55708bf48573071c22969d648793163a42dd613ac9555398d9333b61eb7)
(br 150
(k 8 14 0x1314844c972911325cc44889aa4454a4d2821e491ac9119c939505114d572217114c91148432522e1d09112226aa445be229922267ae6f27528256491d05d28c87925ea0a1442aa45a50a3253742d2254e848c8914d6b2a0ed5c21c2d08d754a964246521133415ca242285bc94ea52932146429d497d5491a5ea57081e97648c2c2ec8a494ea2fd4b4712250b8e2225ee121671c466a9d2d242d2fa4947ac8d5909215c8b926622c514a2950a187552953a548b9142a3a14709e474a75d63561e2e4a7b8470d8467a864f29)
(br 156
(k 7 12 0x1931116a22d76e712653b5454b3c5a8a96a88d4959203548b2490aa472444d5172cf26de42556a649323a511488af5846ad0455a3291548915cbb45393216b1150876a4e91122796488da45212224cad476d5488e1448cd572752c2356822152f508ed2d6421ce911e592354998c941615728925e2369188876a4cb75cb14908b9242a14293f2bd5329)
(br 90
(k 6 8 0x1311328d89993c4440d33191da4c4eb46c8fc9e2233d118cd746a9121ae9fa95522954223ae730d7321)
(k 8 13 0x26caf24a94a9cc508d9ed92a510f74a54538e15298a890d594a844bd4a28cea62ae422cb7448894a85da254a748a524ce72eac311b8eadc5db3d722243e9872950a14578a6b152a35c3a97685529d225453bb457ca59247555252a508f458a3539d48eab2c55c8b7509e44ee2298a323a53146498c463651cc3758e92928cb84baa4a4ece1aac4488cc64e24b232772939e1e465292226914e5b9e45da2448e3629e2230d1e5d5554956ec911a277954aaaa92ba45d9ae35d8a2ed29aa9072dd113aae492a52a190a744952f748e1a4a323ae5231525989250da42c6ceba08e1325191127698b411294993173c3c649317392955c9cebae8e1126d517d4996e532ba29d0452c942ddc24967627ebb55a527d1aa43cd71371d8d8d7126853c8852967e2b37515685579954953aed1923852949a9e42a9))))))
(br 117
(br 97
(k 8 13 0x4448b11d83abc57a5aa3162508b1578a12c5462849912a62a8e5a6d142107589b4749855e224a1142708b9284ce968a1579b49aa5a48d5e6151c5474a7e1d32d12950c8450c555e142af2528793f2d518e33145c94b2d515168523e5d8a1498834c5625c838ce4b923ab18c8bb2fe22b51479a8db2c65241d19a68e1243071c250a8e8692842afc195329f1324f8992c6aa83162bb88a744c850a8e4a494a3a1844a84a52d5d241c9aba48ba0f395887496351296b51c32d1c658ce6221b73916b115c89923a5ac44e911558ce63291)
(br 95
(k 7 11 0x8dd0499a8f3b2324e66646e822c5479db6c9d9562f53e274af6dca45492228e8e28eaa274aac6d2550db723121549295e8916dc7454a6294937819294752510b4328aaac6c70c1e922ecb996833ba50726b1b1d2b79dc2c98955908b92ee5a5756a2c5c65c44e9735538cbb1323c93a909195aac6a214b2d099aaa75399492d38485af4a596a2d50a9cadc5aa7290ac68f11)
(br 94
(k 7 12 0xaf2c44c892ba576264e151cb42dcaf24aa33c8c236c3569ea35c894abc9ca0e7958c54948a396a8a888930e339515d24e53128d728523e2c4d59a92524b418591f8b86124e46988a12ec74ac49988ad4989461f54916a9928258ce6221ab3545ca7cc5115ca443a5ae5d8892b3295b870c5458ce55e515398d8e94a67ea9)
(br 98
(k 6 10 0x35487a745dc549296f2d23b4516e2de8e524798e88b50c848d8d5879225d8912bd072ba8aadc5bd0e8e4d52945e72b92422468b948ab85aa48a95247483a9c5ba1e8b90931146db45e72b1)
(k 8 14 0x4852d14f45d5e59c3c4da9f55129519222c44fa2e7f29c8aa5a93579152455747113948a7888912ae6a2c62f391624d5264d49aae6724750f1b7398c8a72aaa3a72b188851ae434952b198ad422d629688b4b445ce4f2142a325e2a2429cae4a14288c926b12856a22ca74e485c7552b713e3e9114d91e133193a8e92a54e5444cc65124cca7247290da4e5233527658848933394c66a3a652db26258c5c4b9d2aba9a486370b1264a6321e5290f74742e9f115c89d13a8ba16b9102992826aaa491a2e42e7635526b121658c456ed71622d70e23e88ad492c85151d288a46a210a8aca53125321277114e8e92dd5e38488ae48894f94a8450a965a2d49d222ab2165a93948622b122654addaebb)))))
(br 135
(br 93
(k 8 13 0x121192276528ba3c495132a733949458e84e6263b666db22693a38bf356c92f45eb9c4191edb05723dae474eea3a4c45a9e9f9dba44e63a9a9ce2631d4d5260eee91628f1da7b11e4ba4c74b9e76525398bc6c948dba3903618db3a46dc649cb2474963299dc1c968e95e8d7498e173876a4b53273336d90761a8c94a3213ab11c2e99992145d358d8c92aedb1935910661ac441a662752da9ba67632490b0e862e6db13994d4c949da575c2515933b1b67491d6492170d1e26b7)
(k 8 14 0x39cb32fc628e75e97e1ab6b26d86a3142989194c4a1b0ca3a475b17258b6c5fa6e2a2c4e128e4dcb76dc546298630d7e74a628ca46a2194c517a509540c9426d25236d728512958a2f151da2663a36e6a24cdb30e7630e2e9129a39e268d96671aa6723145198ab71123858a46d62718b935cbf324fa276b776d3d25192a720e2dd0750962c390846dc290c8ca9a672917244e3735252618db99cec6dc5e5aaf1aa6188ea65225094d45c59cec4eea2d7246bf1455894d44d3ba8af5d21da58c8c355ce2fddb4718636ca358c747695224d633b9084796e51ac4b99893909929aa2ac5b73b2725ccd44b53317179588d52e6a2a2c7632b5))
(br 138
(br 93
(k 8 13 0x20d465664a7924436d0a891462532544b148187946ec21f50a9d029e5ee112640ca53ae926a428af0fa93768ed384ea41d2f0da42ba5025051ab9112ac92f267259491326c739da9a88194b0dd24d4ed20f295ca42a122e4951724a99b3c8dafdc22349796ee1a0896ccc67c4e524bc97d055946493ab289ca57aa91865259d2e9594a476c64e214248cd49ac644666b59217491432974889282a952497ba457a6729928db19eb8cbc99ca48dc5e72b1)
(k 7 13 0x51d132e42732fac93989b0ca3cc4678b99ab5c7095633e622f5aea92be41d8655898b9cc3a095b35453e0eaba38e191abc35692356722455253c9b1176a91b28533395c8bf16e49849a4556d512650957352e29a8d79cab25b97e40ca361ac4a88832458654461a457e99748e928e97952d5504564e23b52f9cac64225e85a6ab91516b9d226ce29cac45eaa45e92f49d865ca6632b5))
(br 129
(br 84
(k 7 12 0x356923568298a3369156838cf3847099f633c8bf33c3db24d78d9274c45f99f414dc8d8f674ced161aa8dcec47aad5e384ed4ec8432467a3c909c2858d931928cf839411aebd1dabf74d142d541a389933c51abf5b47c6a97b338e8af2449b2e5da4c46aae65f39246738d57090b38467a16391c26a9346aa26832d)
(br 87
(k 7 12 0x6aa6ab9112e11865fba5314648ca229d149888e38ca62b507f738ed28d262f53e3b49dae50a38cd50c55cc744c9d247572ed18aad955719db114891d51ced09976c456b3918a719412aebe47586354c9192632634d28261b846299283aae8e22292841b15aa7b18aa8c6c619768f26f439d849b5462a3c58a8ca3c1c62c6e47211925e8c91774773873b15aa29cc328733505c229d3347e472d)
(br 81
(k 7 12 0x46ce90f245ac462a84628c62151b22cea55ae45e9355c8c52c8c5265c226ac374a3298a44989111ae8cd7433d63213c95535e3627cd71632145ad4266222f4d730d6235dd224cab2f5722c4d51728caf5233924688a3235e624456a3a4a1c45194c6a230d5535e429d142354bd5ca9e898cf6ba6230cafb5c4da5f471873728e4da9dc233d2f48d3519e53b864f2d)
(k 8 13 0xb925e912746487d368b93c8b14890b4bd3a254794e52d16289a44978c990a76227b089908a1968c919250974711726b9ed2235c64cec9d94a5f98cab4eba45093630e421b65a30c5597a71488c31c53b07112488cf5086ba94a0a7224e5abd74853c4467d0572850ed74862b865e4e4c518b2d2762230cd785a3c6189b5e8ed2c49227c971da9b0f29c911488d450925aa26c5594ab9284911215cb544f89f5eba45d89f61c1ce20a25597ae92844863a33e2242c8ba0ae50a254359113c87789ae4619765eba45c9d288a8488a6227ec37486bc4632b1478911726b8c3ae8d796c446191b5cce4aca7296c6532b5))))
(br 150
(k 6 8 0x4845767697b848b92f64dc4a7a2e42cab539515ac4474a664462e53cd4449922d5d21c4855c8a53255341)
(k 8 18 0x12555499a628c876d04a6ac48c8b1a4c456a385191d25aaaa62d05535d045d0552509415c9614447128cc68a1446ba79192a914d56e824eebab092f4ed315874a8529a9d528c9152a54a8e123b734dc3097254d058a1f51d1d254942a526c5b55da0ae56a2faa4cec6bad34d19258953419291d5c46bd36ab211da07d44a155d7098a4451d5096214a85555722628cac4858e79d91355ba47392624d9e1f556b95a8e95c54d1db0b44499cd53a174b11471117e2966ae9222b946523511618e8919a93752561b88892e438962b52768faa6825266222455ba52f2fc42aa474a5e9d10a45a45c22848f1d29d2a5924fd2f4dc215d247cbf5499247d7341556424ec9d8a9739c3414d63345192898e92adae325172a55e39c5adc488af4a296aab45d222f4c933d174d8b124d3b45c9a96aa8aad7339)))))))))))
(br 129
(br 142
(br 81
(br 141
(k 8 12 0x59d3957c56eef4349c638a55d8bd53d5ca192e25cbfa7943af8bbabc2ca48e79ca62384b1122afb666a2cc9121dda12f5712f4f2ae43d7e22364894c54acf17621c83b3ebe31c90b3d2e41ccf5f93d57c5fc1cb392d4e6bf430e689d5dce9319ea994d1a276cf45fcc49ea6353b38cf4c4b3d44a8cb69e2735b222a7939254d6bf2312e9197357c53d4c9e97f576795155d49738e712b07d3c719cc7392f13498cf2d4a743cbc6792f525253591542cfa18e5dce52d22b2fb38e12e58a13335133395092f25e62ab)
(br 85
(k 7 10 0x50a24589c250ce43b90ed90d1908b13862a489b224489364635113e44d1f3b9234ae0e25721438c533d1f93a2c344c33b97e51d9f4f8d12f50e2648fa8f671d468a858e2ecc51c2ed47e4f2d10ea793522a62ce48a97a62c1e8e316462c656224b138e4e232d54963eaf)
(br 92
(k 8 16 0x6aa4470932853349383ac8666366d22be429ecbb26e721ce36c84356be29dc229d7b39c38e12a4988c388c546aabe354ea1d48570c84438d62f4f621d3739ba9351aa6ca73750bd356721d6426d10b3e92f41d86354b16888776c54408c370a16a279186918c34c4ccc44f248cc217b35166d53146897a48c873692330c567224c76d7c871264daf5b24e4d56349c9b471c55225499ca39ae63939539230eabd38439ce19ca86838e3889eca1a8e6bad85dd8e38d0f43859111875f126e15d94f2cca14c5364455f41e572d10e668c5488593c8d5264ed39cca2654224c7093f43444d617b234d92395abc38daa21ee1498e13b53e38d2d858d52fe464852d18a70ce462c1d868b)
(br 106
(k 7 14 0x5d52d1875122a54d04a3936a789322e862567b3927296d24ba86194dbd887ad9ec61bac9b19e8b9c8cf3b43c9129118657c56a2265591da8fce4449534996b4448ad22d6b2a4871b442ca4468ac4a7a26a19cc4449962429395a8d1968cf4b553190f2a48c3295a221d5910e5915e96d2445ce542314344f3390b53cd256231c8b4b55321)
(k 8 13 0x4848ab45190c38a966e1186ed0b34c9528caf42f4bf56e869994f56e4e4b51f2a34f8594314b0b24e9cd6ca1a2d2b6784665b112f266967a48bdac8876cd0c96c1c678d92d5355e8e162ce68e16d7310e4db9cbf4b65ee31a2344bf35ea22f4c33c92f35e5a29d5e22a33463511865f9ae791872d4085ece45e99e2f4cf18d4427c97a72875e99e79126af1a243a332d71d4c4397aac8d944a3233cbd1db272a442943210e1428da152a7bace4f22837510bbad5ca928298c5462b325ac8728e9b56eeb3933868a4c4c9ec9b4ad5e39ccf294a1a92e11da42d331120f191c250c865ac7)))))
(br 76
(br 108
(k 7 11 0x4fafc5ea9c4ed7a85acc5e8a740885ac4c971d4c5994226d991664dd8c43a2375338cf21da6c72e25d569aaa6aa68bf122cf2c4c9a48a7c44d10ea8aa44a119eb19c87d26c43afc5face8208a2f592a717e67a16b3a8c6c488628c6a2245a62fd162cc5fa4636ab)
(k 8 15 0x11524c49a143f8bf4293548b4c48b1c9a942a0ad46571a3690a579d62ea8526a9ea46721427918685166589b4eb17e24636c71475e986af8a9133ac5eabc3a8c576b1e5a33d992e458d642ae7e46cabb1c5476a165cab32d0c55c8b13b6364f557395ac4421e2a9691b2c3150d638d1624e37392c32d5a8c531dd6354c75784a9da3f94ec716621d26cf548c72b44fcbc4dc6d9ae1292184ed3acacabe724e45fbacacabd224b44a98b3954857a374114f4966b245386d1d55e69844a5479968b12fc4a97e43b1c97222d30eb579e62a10ed51c655bac5fa4b391ab2d07157c55222ac4ab552529258c5476cb55225461a374118673d454966b445798e29d0a4e525488b94959a0b3298b3b58d5abdd45899e83ce56a24ca7272c69845eac5525444495b4d12a53ce51141e5b19))
(br 66
(br 146
(k 6 9 0x629235ed445ecc433e2631cbd9e97e66d04204a8af5b25ac446c9025055254481156a95f96733c48afd0e157512a65e5055166b2459d7a488bd295922f55319)
(br 141
(k 7 12 0x13b1133d19252c849514acd0e18a8bb366a2ada164845dd46827d19e2aca5156a91aaa1908b924e222f49310eab6c843c54a7c2c4bb8dc2b51b2918ab858b3678a933c67b66821c2c538c6bb650bb58cf2ac3bb656a8b139708b36c8d35084ab8463c8552167414e490d853164bb45e90e678d9489232d6bd17aab24652b9d7233d4248552a7)
(k 8 13 0x1211da90b6467aa476b8459b24a12f25491f648c76cd349c9923b6422eced70cbc398ed908bd5c8612045ca2d9233cb970d0c46453b64c922a96a44a16388b3643657aa7718c3324709b2731868113e76b8ea62fcc90bd709936b07e6cd5c9ea264a9ec619b25acbd56364d31ceaf1a65db0c559b27d176709b28b3321e48b908e1a4ad5731117644463c84a3aa3413e8e13643cb3d6a21ce11b2bd1263d956cf538d919ae117255b3d1615ee11a6b912a90a8462b25862a4a0b245fb65db0715e25c9b5a89548897294d316a3849b99916af5c84ac4461ce46396b215089097eaf142c76489b0fe44ad443bb462a2d52d5)))
(br 106
(br 84
(k 7 13 0x12f4f44a823d9d4347da250d1f2c5934119e4551f6889b4bd9349147628b3678c5858c5b58b168895d644d95f6128abacf44dd25da31ccf1a2b1a093d286a08879e96379126769634915658d656a59c49abd2d99c842c56a25666122c726caf0b2ab688e10f7130da875c8af534ab649330d2898d12b6877926676d843492b3d11676d2643390712c93d6b8952c5662d63f19)
(k 8 14 0xab0c343a444d8a1256ea27c95368d11b65a4cc689425517276dd45ccb4628ed648a19c8a10f2935c9844a8d7325626d90868ae458b245897e1726d0c8ed438b12ad93391c6628d176cb5221267d2b44397e91186a117255a92b18aabc4d889968d1284629426190a2a15643ce455b851123ec948b1c9e9435553d90921b095529e9e89b29733212424dd849a93b90d05722fd12143110755c94258c86b25053d27b454b4348755c90b455422856321a489b11626ca77f1176b10624d1675d0c45a7757276285372f22a499da24e7b1b9c97f26c35d1fbf8fc5993f6b17258d5c9ec1e32b507d5a55916b49908a3c848ad26728c8791166191b5ac8542227394887d1262c56b458a51b682619155ac85190fa5088748ce572d3))
(br 86
(br 85
(k 6 10 0x3ac91a5f8b22a6c8ec7590e8325ee327a2e64231d7e4a8bf24a4bbac6cb1c5cad6ce5918eab8f6978938dacc4898e49a5aa124e246d64e513ab8e32a3253d92d5265f1f)
(k 8 15 0x1410bd6cac4a8a3291186a1b4466b8467a2aa91a6545c242cc990a046697a33e428c9a2335c233ca8b659273192708ca384bd3b4c940d846b8eda18932fcaf34c5394ac31b2d7398cd244d340d4c8a8ed187396895221ca52f5b230d425e443b648910eed64b1c9c99e33e424e467a462209f6699f494e49aa25c22456218e872c453a4abd6c8c709b53916d912153a4a45b3592e312fa78b5a48752967a2448b28b394bc4b9862d52645966ce22cd36b889cb490951385215246a23cbeaa21d2f8f85b42c669ec679ae4855e9314a468bf49aecd31c2648e185a2e86b91a624a9712ea72cd9e1c2bb1c28b19a9b738b129c64b9c5794f2312f2f1da53b3cf61b2ed17e8b2d438db24da9d0e2bf791a33d1b3251765497f4f19e64963498585e993551226c99221ce723d0c5a97e578b569964669a6a12cd271b))
(br 61
(k 8 12 0x5c9b41d572790c73cce4254da31cbb3ccb45787d5c8d32bd4234cab58c542f54e1f445aa3992eae35c95122d562958e2d27934c3ed46a6d917252a72315b234cc7968c38aa445389daec53af5c639cc51a6bd102c3a28e32bc5eb4ea634ccd1a6750fa30d431514261a8745222c51b2a55c8bb0fa6d0db2d28f150fe3255e69a4469aa5562aa4d952529e42d94a671da8acb4d31daaf63c1c2ce26908e3588c92959a5d5131c26491167a174f3e897156c716655b6462b4c62abca0895908959caa5da1fc63a4c9b18e9712a3b4a554aac5894aaf688ab1dab115242d9ac93464a4847915667b641e58aaf14a57b3424d9e57aa516106791568b192c70fa52aec5890eaf1b2524876499ecd1ce67aa54f1b)
(k 8 12 0x2e4c718eaf136d314231cd13ccb45e9c65d4c55c8cf8d98ed928a578c3698cf30d8e9114e2ecaf618b938d3e46d0f1519e4089b5c8cf8d8cf3858ea90d91623f1925894c699b34324b2f7184fb6469b8ea617648ce445da443b646cb263651c6c9936b0c91fd5c6c96b2f1a264c6d563b47d1228aaec48b4c5eabc4f98624556b55c8c92765ca7c2c5729328a5e89b24d728dafc6489f24d7aaf0935eb4c4588b4f8a129526cf0bb5cb0c5a8b12a45de2cd62d45aa2b8b3e9152444896a549ac489527d19e59b38b56292150aae0e71)))))))
(br 140
(br 145
(br 166
(k 6 9 0xc3304334c1a8a8eb11866396353ca2d7dae28cc7a3c2c738d139d7a1f48b64b644e67a35e164e53b326b64e4cda89453568ecf0c3c98ebb596d514f631ceb47939565471f)
(k 8 16 0x175354badc4749aa2a6e735506335236317a2d63627eb58894148458b05516ab5c58e0f472ea33d6a16ab16ace42f54615ee14c8eb2a77d2c6999864cdd42cd73610a36bdadaa2fb390c36bd8582272e1748a0b5cb18b533e72e18dc542e5b2257754e8c75856a54c70d8582312bedd467ad672504d71af3d2c49fb3c70c563628ecf272a3a3e0f5d3125ae82be975ac8c99c8b52c695dd4b1ce45a953612be93dadaa19f413846bb546cb26362c56319f4783d146a93e3ac9eab367256a2d7c27daf4f858b399b0b1aa64a746bb64669865eac4fe4f49e9876717b3f538bd3549bd666628cc328a9da94a0b359f252726092b42ca799f2635d7324a60d3d1f57ed6336d75c5393d93f35d5f8d94b4ad3951a0f35))
(br 136
(k 8 13 0xb0d2c9bd65531864e961679775b276e3146a78e3a59d2356b34714ea7d449f939a3898a7485a16ea505474c54a28e51e73852a3952829cdd52a18f0b2835b2a7475ad74baabe505c635d2d2ba9d17261b0435eae31ebab5859635743ea6f4b16a6be0ce9a38e9237391c6c119eb5099ae8e396a745aaead9adcd49ba761d73b26ec3858d95752d718a7cdd3f102615826cd06a3251928399e2ac6c9837971852b6431eeaaea5ab51464a8d758a96acb06161c66ce549da94a0db460d66a21b385167752166ccd452576b5ad9852d46c932e31325ab1d61a3d34858b16093b1a261db5750e65a8a7708c34889d4cdc4d38bb9baa7599695f51c98a4a9d12535d31a99638dad49fa8ec1ae89135c4ee6f7b0eb489748dd3ea239d3b33d071af7526f5f6c86796375162b5356733d)
(br 133
(br 106
(k 6 10 0x9d25c61a8e38656a315651da22153264b1c6198eb18e13a55a2c56b4d5ae28e562aec3a3ad428cab3a84cb5d622aca344895a8d3ac11456b8d75154a35d72a9)
(k 8 13 0x952629ba94b513bc487d30efa55c95dae82326b345162acc54a2a6e5ecf45e91540957352a68aa6a4aca7a82accf425a8f5d3065597b35ab95d5052d19a51d865ecd6c2c113713a2756161a6451a96b22c4c326495ac6a5a08afa056b28aa55e89ddfc54e82acd5c4edac5f9d2671d62759a588bb749ed924ed2b0c1abcdc6bd3e6b25276a9921b58cd2d6e1588a7cece1263715e852aec9dd8c33d020954ad7a093b58c2c6ae9bb5e6a163a0a9e53d14a4cb4a0a8b5d27639cd5931b102528c15d42ed8235dd38b2086baec709aec11525aaf4cf19ed141861d0496a56e10956093792a36b11aea2af6be20492a36b14d6922d49d3a46bc6c3e99a9ab05334d))
(br 154
(k 8 12 0x11f11f398a34ed8e408b555ba456aa69d9571b1864ce1e30d922be8f070932f4b1748b5838bb5686bad5322d51b1aeb92b6bd51ce43a9625ad4e5d8874e8674b4a5a1e8e53cc39d9534dc8fae4a69769d4f895c553d0fb4755b0474939a09376193f538c127ee314660b66f23853114660b5c60acc5894ae99e8a9d7d4f12b60d5e664e4bca62c115653ba68e29c8131c409378d94d4e5837908bbfac78b123311d2b3adb9c33dc24cccf1638a921a389f99e746798230666484c1a3de4fa2d4b116b33748e333c64aaf334f56624ca7aae51ccc9dd1c8acf5ae3ac61e4d0f172a3b8e3ed5)
(k 8 12 0x38c899aeacd446c9635d8bb6bcf4bc8cd9e8d9a8ab74d14d52b0a4e6eb5d27e718d92c6a24c539ada67452724cc5e976d644c8db5d022651b49ab3152b22f2a9b8caccce4a354952e25e9aaa55667a5448db2445b546c9c6335625dd04b39aa74d668a3653d2a2bb14a57b8c599875ba6cecc4a8217aa0c55459c98545464a8345749152a345ab84dc54a7ad73d18f456a8a51c6951a2d520f45a6d1ca694a3052a4f5aa4fc9d31cd5273534dc9bd6e2aa295b16b471396363e576b74d18e354b1dd56a6091b66cf49cac64e4ab2e89fce51b49ab22bd072b25db068f15116b197666d16824cc5a8e333e8e33eb74d0d76a8cd51d2a4b575242ab176c35a8cd4b54b3d166ad8bb9e89fdad79a397d99d1676e1)))))
(br 136
(br 138
(br 107
(k 6 11 0x5244f923305aa176a39ba374f0d517257ac4fb4116267c946a9c24f91b6797a4f53758ad42c64631e8e67a9c9594948c5dcd5419b8b59f93f4aca8cde8ec3)
(br 117
(k 6 12 0x91a4c57b4424d6a59b54a592650d3e0fb7517e439e463cb443d465e2e68e31e46bd0bd979399192f4c68eab2568792fab92b5249ca855517255cc68ec31a2619324e9475589f2adaa52d2f4c6a6b1)
(br 97
(k 7 12 0x4ac91a6b3714b959554e66f7714b958a328eaaae497ce66e4e67b6d147bd93790937b4a1e55c9d0ceb16083755c73a0e7334c438fa7f5a82d41c9fdfc955d96b2ecab57d8c9e8519e6d25d50f315722e4b8922b52c5d2384c72fabd33c9faae7226f712aeaba4cc45de5662ed661ec6a992f8394918e9cd2e1e4c4a5aa32bab89167c98a0f0f55e7e664e935483d4c98b2687d868f59)
(br 152
(k 7 11 0x6997e58b3c7696aab16651af468ab29e8a7638bd17ad1126a7518519f463946a7608b95649aba56ae116a7696228cb31829f5e8b5274a36793f1b49fa0ca7d2556912165e983588e72c453af4e149860af53e58d3927d4755a6c384b1498c14f96b2a7374fc9bd1d56af)
(k 8 13 0xc71278317e63d7c43b5459ac495a8eab2a65f966272b36c89363af4959b21f576cf19e4f732ae9555e8c7554a7292aa9f460a6467ad65628cb516299918cf57463af65a354a71aab590d6426d2b738d554d3e2e47b2e349918ced6d2b2ee8e4dd2b2d7475592328e39e5626e474facabc5c8b95e8519e5826785ecbc5cacc9cb044d559484e9a7935aeaecfa19d2d18ea32bc6397abb10e3c881254b924279ac8879cb054e2ac9f27a9aa4c749e463a7aaaae4a7ae29e8bdaace4aaa422e673595a85dda49692faaae45e9421d4835a977396887384fd3d665595ec113a2ab43bb9394d52da792dacb1c55946cf13a57b4532e1)))))
(br 168
(br 108
(k 7 10 0x2e48de5493e149da27752269da4f55276a78e32ae561cd4f8da468b0752264ecd5222ccbd3154aaca644de9a49d2bae897d3c46fb3411c621e36c9172edaa9f453d2b24e9517a85ae93b53cc59e88da46bd326aa4bcbacae6aa719e558e3a796166d5389871af4ab7588f4ddaf25)
(br 96
(k 8 13 0x58db4589869112a76b847d0bd508c33549ab86f3692ea6293738d53928d50c3a9c94f3590ab538ed2c4f238c71cd4c52cce4aaa4a2af2a5575216271c95353152226e558c58dde4c2aaba97097516271c9448b16b2992aa354954d5221627dca8bb7095db68e31767d2c8859f542494cad554dd4b24538eb26ac3488c329f3528f5d3e8e34f4aad7497cd5c25d53d12f76d543b5ab5db6d24a390b4283e902ed42daa1333d6283abb448efae13549db0eaa264ab39cd542c32b0e6ab9)
(br 78
(k 7 9 0x564b9216bf13293b3c678a54cb14648995f92b14b3d2c586eb132628a764891564c924a9924a9ed2586af1923b4c3bd95519335494c5a78caa94c508b64d543dcd424593254faec6190e256c3399594ed27918992c53ed3)
(k 8 15 0x2ed5ec92b2354758fb355c8af2ed926d0d75c8bf30dd63255e5548dd7576294c32e5a6791865c8c92e55e284a52aae1116b95da144dd862f4b249cbf748c538d32354c54d5723a452d744ece1978b989d54a4a5f3d25e55973352c26bc95762f493a47552473d1865d957251721f49f5886d6294f3557858b5497d553d1c66494f251765894f357588d8c36ad744bd8a6acf4619326bc9431587550e644d3f3569a4453ed249eb251dd233cc54c8a7122c55c8b9186a7758bd1862f556e922649d56c917b5908b528799a89f6290ab95d8b9494c338c74972ed1d261ab224572c52a68da9d5e35467ae4539da9969cb46aa6a1726a93558a8c76abc57eaabb1aad33c8b117671d543b54669b54aaa7ac50ab898eb5565f35488d518a992845eae4a69da5554eaf22635522d31c289aed0b39))))
(br 163
(br 155
(k 7 11 0xba70bb49aaee26d3d87b0c2eef6555c2d118a5198e324ab5dd3c58d4fbcab25652bb4864de5592634b27b63bab0453d32605d26352fac9754bec65d55930696b5262a5b64768a7de6b211f3b35ce153e7a176e1aa8519f5411c2b52c658b0e6b2125e3b4c52ee5a1b3671c261b14d79e8a7cc69b39)
(br 169
(k 6 9 0x2eab4a9335554b997352d699a94baacbc6c93faacc4baa72385daaa90753ebb2315bacadab195b988e9a18e314eeb27a97aec87d6e9f2d)
(br 176
(k 6 8 0x48c50955918c344ced4f955a7c849a931316462f53e57555a7b646aa6a30e42505b235c90d550f29b4b506bab5)
(br 113
(k 8 11 0x15524e4ec637b2aa60949aea5ae12426293d6a9439ace429dd689a7c6aa6a4855daa95557495cb6eb4f17b9e95b2d2c12d6a0ce66a43d2b1db69a6898d9c68d6c98d6455a565d6b74f96896d3c9aa5ae1aee642f279324c4a82b90f25ed665a324baa7aaa9e4bca16421d77b1da4cabae125abd955aed3d822545c92a2650b75286d5314a7cd673b524e9a883354a795eab34e5a56451a7e1e2d68324eab95eab34e83a7)
(k 8 13 0x5a90ba0adb2d121528d71af4fba8c353d8a39c90a94ed5acf44b54a1d7234b56b5d2ba6c8d95769e33e727095b5055f5756b350a1a5f6352c90ce67a59c5eecf314ac95a5f4f2cf439694f504a7abeb59a89942c96b0c96bb49ca5aa1ad69a58ce14e495d3c95ad6ba33ced15676a34919d72f1234a90f529235ab0c96a563ae8698923a4c2cd49da3b4cfb3d074ec71da5e53a50457bb65a25b592bab9325824b43b642e9286a7a7b595a897d3c90cf6721db2d29e276935d2ba9c9133ae421d75996a5630ce997cf4909824e90b5acd73235d0b256cf127aebb483a9f2d16a51a7233c4e98aab968af2accfaf8e9a093b87cf453d16a095f5acd74ed5)))))
(br 173
(br 150
(k 7 13 0x5ad64acd7caed045dcd47394176a178b13b31457aed8630d3e304c5186bb738acad461a8e173728259d5f73a171b1415c55f4edda39c9e946c3628bf5661634ca129ea367b544dc48bb461b16763b6be41cc5918aca2c93b4ca32ed9e386176129aac863c7971c199e859379db8c9e8e7718a16298d2aba927a62ce57229ec54c8bb649416349bbb451b16d2276bb4f4a6a9ec574876d54d5314c3dd6b353)
(k 8 12 0x3646aa364aeeb3929260841247416c8a9bb53b2b2b5a46e157e7230d0b90d546caaa3a4d95a971ba90f908bab54e31c7539c89cc8cb09c73ba49554fe835d2d6af8c13658a365d24de36304d931f399894f304d92cf5d2e257eb3399186bc8c74cec5c9b2cf1aa9bb0e433d2b26b89dd66425d53b26ed719e9dc9ceb6c8c9276d913b4ead6ba1b2afcdce324f539c9750c59ccdd1b272e313993d4d834d10b9591b6b8c960927b49271c6c1236b5ae94b57498dd4a0da5b238cc5292afc6e7257d4f42c9bb0e4335))
(br 158
(br 156
(k 7 12 0x14f19e9529ea991b4bec633e624c543ac8d157459d676a2b2e72c70ab52b248d2f7095f48cafcbd7a4dd875525e898c32d6c638ca7708a7d4c5adaf0257d4fb695d4fd4f98dd4b58c122699739312aea62f65e2bd622653761b146198a2d5625655371858a8d9ed5)
(br 108
(k 6 9 0x29eb910731172d71a62ee26246a55ca62ed1a69792f4392f4ad262ed2b5593135c5ca9e46bd1854a8999a8b9528d75aac448a762ed725d6622e5aecf)
(k 8 15 0x3846ad542e58b2b2a657ec633e7e4c6aed725630e46555c23869e2e5d6237551870f1d32b5197b2ab23698b130ce15d8e12c4958d9cbe764ee9e5550f98ba4709aecca64ccafe95a4698ae42e7324adaaa9d6458676a7ab3495ad7495aaa24453f1230ef2b92f2992c65da575925692d26bac11ae568d56096d68955186d72edc2294d527661a9eb53149d9d69d748b1e5442db46b88d62b86922accf2aaa4b444e8bb35e1633e82b52aea7a9c95a6e4de76c35cc8430d2260853ef25ff133b2ab2f16a68d7ccc86bdd713531766bd057243c9116abb1c29d1da61b1453ea697a9dd2294d51da5917a5a9e42caa69bb04554f2d11a22cb845d95d5a937aa98ab913ae9ac8d71ae618aab0d23792c21d6f2b918ae91715552242e1e95d65332d)))
(br 133
(k 8 14 0x2e6868b19250b1c61a8c5c91622ec6bb2aaae8ab3454a4fc5713f7520d36236a9a9676262e32add654c7d2369922dae3b5355cb64649864c5464c523638c9564aad25761d74950d3b4d6422e46798f316ca744f9312b270d26aa46e9a35e6a4c435d7b55173356c8a7a8355277359094f156618d78daa6e91d298d64d923699099639996a94f8dd26bab52ea3aca5cc4b4923591ae61ac74192943277252ea7592b619af4917e31eea5256b312c741ae8d753cb930e6a256e1136d7256c3a6b046494b505866b94b54c47cfe625653f95848da475b246ba64b0aceb9a18c72e464cc4b4b84d71c2618a35ad666f2d)
(br 113
(k 8 14 0x13129ea5cd54126e96d6498a9f4d14f9aa6255dacaa963d393565556b8890d544ccd4a59575d70cbc4894a49da61233951b3c48a824b4b1d74fa325a25552d53848bb4a72827693553957821ab392bb7125f5558c764e56329a96a4caba5eab2ae9fd38c92accf1b29f9292d576b33b2629a92f4e6ba4d54d2ab750e197d75825353525e98b25b35326252642526ba38448d64acae65a4c44cd56721416cc94a5ab32d192969c3551b260d3492a92aad76f38d125978c99a8c510e7324f7b0a764dd453e5e3acab9dd75822aa75cbccf2925d4c564cee42505370e6a587ba7cbc97aac55a5f5310e5888764cedb24dc3ad63a7cbca5a6f3b33ca0992b48e7acd4e5b83)
(k 8 13 0xa69aa556eac1276b6c84a7949ba92faa8b5a6ce42ab4f9c975616924e69a34ab598d749d956555395c4979af2e4dcab5d9392729167883cec748c548d3d314992f0c3b0ced4f2d12529aabdd58229a6268230d594c692b528255692c1ae9430d59dd2559908c52aaa6ba4244b3592b29da82b9155aca665a2fd4d131aead4b6b549da9b751827096748d56738d31a6093b9089bc84a0a635d2c2b4879ac8a35ccb576524b4b044c86d2f57231d772daa92d4fc35cde1e4c4aa9369fa96a08bb43e9f2d48e0c46d27aa9394c6baa692716a53d3e6a0b59893b92d7498a722e69f351ae49d35624ecc2ce4bacc46bc949fa8649ca5a7cd498d359e12b4d29a55d7497a72a7cd5922b2a6c9c929733b2db1314b312aa46c9d938a59d8b0ad5250ea68d56638d24e2b555a0907a698b98e0ddad9))))))))
(br 138
(br 145
(k 8 13 0x3b45c9594acc0cf5c29917a59ca0aa3377091faca8ca8a423ac63956e11d6d14c85ab84d10f71f1c266cdd1e334b9091a787f9b96127656e151cbc67937519415897e4f44d87b579e4a79479b96b95a8c50ac5c251cd727aa7b84a0ac4a4a845aaa6422938927b7d50451943612c72f27295dada2d52c653e8235ed6256e115570b0ccd978ed30caaab3410c5aca6e2a559a7a56e1b095b35c9ba7a47ec6e116d4f5864f5c3599cb04d0887618959639ed845596751256be8c7316e231f5b3970899b844da9e3dd7c61aac61a65aa2e32f1ce6199ca7a936b1ae7b29e53a8e6a10e4995629d66e119ae71d6d5091708914cb0eb23ad451874918630d47511875958ba4588bbce4acd058235db230ceb68c94aa95e2c4d533dae39d9a59c58e83372c66bd3dc31b)
(br 160
(br 112
(k 8 14 0x5844a8a36091b4d5455a8c1183796a48db473a12b79162d1c296baa8bb2d4c1b0ce44994628c21c9351ce451b54c13e91b468a32ad0ab92625591b28c9c9565db5842c6d0728d262725dc6d0725aa313ec1768a3136d541c5db068ea925e8f861b5526305639a961355070fac1a3863d1dda8911e6a6724f507b1897cc68e28cc141eab5926a4f8b097459a4c6199f359c84796c96a1ca1cdd0ba38c146d2d4d6c618f2f47eaa99)
(k 8 14 0x2ec5daad471365885dcbd262ed3ea393946d56b913e4855644e8eaf25e5194955cc4518b1aab594c5824dd62c31529883da445eae531236cd6ca424c5625ad4768891344c311356ae5dacf2b233d7253d5e618a91d661b445cc8489b065e5f4b11ae58b066ad5236989ae2659a59c4cabcc3335316889cc6c89b452154841a8e7d139a98ee912bea38a3a7abcd725aacb0caccc44fb3582644b1c8447b446b98666b04a7cc562e71465d54f50c33c94a7a6f1b6c8a1d8e424956326266d3da24bd472626bd3c55d64739ae61d8d830b))
(br 163
(k 8 16 0x2574b169cacdcc39999baec9cab226d0ec71d663976ab14b146ab7093d5897acf16d5f672908d3a88c329761acb544f95e558af8392f5a408586e918f39518c34e5823a4c713a60aad32133611d2586d2e11d35116a55c84a7956266c22d6db3929f496a939132e167cd49b98f4de62a8a0e4c5825a545978c716a99df4a7a7ba16267226f391872f2a298a8ae15897115660cc496d457a2d498afac729298d4c74d1483cde6a4bc97a67531d2609325eb1d45ac8ab44c63a6c70a56af35daae7146678e98989f29ec733dc256d7f226b1e7474aa36d2726aab36123f491d297d558644d4f344a7ce461956e126670c855e3a5611c2b088f5e89b55b049990673956a398bb44ad762edae5594b4dcab618c3b0cc70d695aae5e384c34bcacd5c9a97aacd85822569bb0cd76a94f16ac735e870b)
(br 154
(k 8 13 0xe94c49144c2e5454fd7caf8bb4c53f5309789a6246d5eab10e5155628c5eb06724de4298b0c5c959608bf27ec3186ab74843bb4bd2adb23b6430b2b2a8937526be53d45558b114e899866bb06723a474b06623a539182a19091335ccd6cb9c639da988ad908ad265b2cf162b0afa30c992ad42566a2244a32faa88ab50ba457ac4a79ae10e8961b06723a461a8467956b990b5419e0e1729f176b10be19892b51022ac9363a844993ecd748af13e2aeb2b56a8a1dd43c98630d1361186545724aeb2d525a6b93795ba4a58c38994f56e0e114879595ba1ce54627c61d84538fb5125e74ae483a86676a22d4c3b0a63790592257a53e5b5910e4f8ab4892b39608ab286ad91f4dee29f0c3b0cacabd8c3aec30f22655aea4bd135d6c233f0acece532e1)
(br 133
(k 8 15 0x9929d891552e951d693346e84bd2c4d50d95e9ab7d151708b12f6624c586ed1da589aa93161555c23a521c78d558461d46fa30c99a36e12c4bd49863b8470b0ddb5f11e9594f978a3a193150d828d9451d28ddc56218f3128ab928ac376835e3692983311a25cd457a3a461d246bd45ab6b25aa88e926c8da8660b845ca86bd11e60ac663531d2618c731a9ea0497a7a314b5821c2c1262b9292c376861ba4c1588aacbc5cba4d94c92d186e9485ab59)
(br 106
(k 6 8 0x12b27c4f89327eb22b49fb0ba44ad4674d44618c33ad3e56c84b6a8a587422c56bbe8c3264559d6b54ceb23acd1485264addb39)
(k 8 13 0x6c97298af44c6e24c6b2b12622057a244aace46ca62bd262b1acb9c748a3a889928ab0ce428e7274d645dd457215c679a2910935ea6e62564d1182a2ce43acc443c8586ed10e2cc55aec83a44639d71e144671e851ce6ea4848738a4f72a5745a41d4f3ac47a9152ae987ca8c34cc99b8841267138f2c61f6e2267123d1a19cdd4964ac266f2266d2265d37127a68e24a2aa2264c3c493326575b8dacb8a4230d074cc9ea671e2ec99176a72baeba140963262bb4ac2ecce4e552544bba1a5b891791836d33b759ca4212ebba8eb45d8676189d4b58e53d392bb5160e85da31c9ea72aab045da3ca8aaa991825a8c11c933408c12e95576934838c7518c347932a127229e7aaa89f2ee9f2d2a638ceb2ab53518b5478a383af6b2e1)))))))
(br 146
(br 116
(k 8 15 0x1139a91ba0d4497ccc8dcf490aa231c2bd769f226ab30e9a2bc9faa7130bb55c6c4fc7e8244d3118ec39a8c91222467b1b44e76ed242504fe3b67aa88decd461cbe3e4ecc399b545a93e294c94d93713a58dc41fd7c205634d13a5293f3b083529314daf57635c52a76bb539450d56b99a5145e35cd532d3c5d99b3d2666aa6d665c464a751b2bf530a352cdcd55f8912746299295a9460a6d5614656583371825aaacd561c2c8597e2949b738d7262a55e8d76a89131ccd6488f9fc28ceec513e9ca1689182b118e55a9d8723)
(k 8 14 0x99217592762c6c16193b2a260b0da3491222ed45548af31c246d249e8aa96486d1929da564bf527d12d44992912c6a88bb96d65834123e9a953578a3141acb0455b24b161891abc2bd83794ce7739156536762ac67a76871529d9f62629c7d0ab44d6456b4456b2456912a111eb16195f29e93d347393e324b161d04584f62acc35d8a74ce7256ced5e42c4cd874d24f2f4d8b11764faa54b212b2a08bf31d0e4bd3610f511cf352a73b236a98bb4ad5741898bb31ca2d54589769ec84cca2627e4f5111f5952b64579621629130c9097e58abca7a9a5e92355a6d8226c911364f97ec1192d1182a109f4d94ad94284e642d1584609b29b4784893e79156d94e54731))
(br 144
(br 118
(br 82
(k 6 12 0xc324e2feaea18f647d153718a4e91f2f2163da5621d0626ca94fb54215764be571b18e6aa36a318e308d9428e9284f2ad)
(k 8 14 0xc11aad30cf56a0c8b11eab0ab63a8c24d8e2cd35608a73144aba454c6cf62ec4b976c115644c6d0a304bb2731b2e72f478c116aa92ed5a3449d18aab46c878eac751b842adce33e6a49c5dd7c51b9ccfa0860a5e7613e871767da3c4c538e915a3fb58b5304499aa3f12653ab85ab04ad16ad597853b0499926ad3d8b13448916aa2ab51e3a561354aca62c751b0c23d2b63976599755152b2c73d18337618c339e2646c9528e97ad6624f491a8f831624f8d561d3447aae4e9b175b096174975569518d97550c9cad6824e64643cbb1aaad1265dd0438673231d2548b16a8d5a1d1e7a50d612ec53dab4748c5de37419683ab8cc758463ba49e841d26762c33b2769ed3f0252543acb546a98ead18a6a8ab63a8c9893ba7c6e9a4dd1b15650ba428702286b2d51865b592509c22853aad09fa19d29ca8e6aaf))
(br 112
(br 154
(k 7 14 0xc74e49cc6cbca7228ea1de45aeae83d6539ce8bb2e462116a70ea971569f274d25665ac10ab6287d1569f2957614caf1ed262e54ee90b141951878a54f8834eb54ba9aab48bbac8a1e75695651230c5d94ec113ed55c85aaedd2172b109371ad46aa5672a31aa4f8bb33e82354619989d2ed6a27c9d13a93618bb276e3275452ad4ead)
(br 170
(k 7 12 0x26ee91c69bb0495c1c4db549e97d27b457493d16b2b6a93350d4d56c2c525aa4f69a4f6724cc9314ec58393127b7d516d723182ae8e32ee6628ee35398b514d56190b5a8c14ac2754660aec6aa7f2a29569324a9b88e331e9a27468c7ccccccc394f475e6b32f172ac8bb38cd55171a2bd0b126e3bc860ae6a23567b41)
(br 162
(k 7 11 0x51c668e95ddac5dd74a3a76978cd56a0ea712642d2f4788fde441ac441cf5aa51d231ae613150a1849d1ab3d56ad4679475665e50d795654d9db4429cb57494d4b55a275aa51e0ec3112bc96235ea2958d73548da2cd128eb5a78bb9ba0f41)
(br 150
(k 6 9 0x1750c755d349d8a3d05722958e9bd0c53e4653e7653ca5a0c6c74b224ee7a35c459a34756692d514fa38c75d8a55685ae1d3f2f)
(k 8 14 0x2548518a67a162d6faab1464bcc14e8952951242d4762b1c6092f5052a628b15ab8cc893a1ae9d2c4c5a4b54adaa2506d65a69e2a56a6355b545a31b1aa98a6612aba98ac91d26aa36932fb5926e8da967638c9bd649ba965e4cc95c2cc2d6c74ab351a08d525f0b1af3320e9c92b6ad6e464ace9182a1ae495aac589d642ccf5a8d760b541834953f4e306fac7172ba941c290f5069220f7dbcb8c74975a0cde8f5d2fa2ecada69633a6be1d45da576b2862d5aa810a756a4c8d95aa59d92b4e46ba7295951dab545aae31b06bd2c6bd6ece3a6be2d64f7d1af3791830e463a4d1dab54b4a86a5ae6e31aa3a5492af795a874b9d4e355862f2d568df537a3856b5456a545d552a50d55c86d54ad6833d)))))
(k 6 8 0x3645da94a2d346b91a22ca752cd440a46c311651537a3937998c591b24618ab30e822ae6a13b7128b3b282ab64c2c55a9a30c9dccc1fa5f1f498c3193351034d10b716292f42c9dccd3ad5)))
(k 8 14 0x2e49d93bc0a4461a843e972c109f5c8d49733b8793b8d861c1e27610e78793b27691898a18fd649da268d851a5f2327651c3d1325ea79699bc6ec242ca6ba48fcbeb2e10879d897c1e4e918e754e264d52f8d88daec74a36a3246af70899294ce9ab952277156464d35a3510c3918b987a3e20ec321f276485ac8c91a1ec1246a324f2f7091f515a34919e564a997f3b8789127b274ecba9559eb864629b2729650d733b25e9eb863649ca3a5f591d29eaaae18fce497857b260e3052f738c92eece2ed4319e60e7707938d50fa74c1d2f20e8f24ea3919594bc64c9d458f8c9192952957524f35122d51c230572b518e5dd163646e17411924291e2c32344dd244c89a36b51c2c5609494e45aba54731)))))))
(br 131
(br 138
(br 160
(br 170
(k 6 10 0x591d6639a69928a90aa42ee1646caf73913769293ac94c74af5bb6489a4e49ced51586c128a8d91d36e524a4eba4ac46c95e1c6bd7589947545618db93b445789936d6a30cdb608a92bd8ee1)
(br 98
(k 6 10 0x304608d94fd8c365c6366ce3656e444eba8c745195e698e175d1c51952385322651a36ceb30cce3ac6cb8d518e860cd52236d3f391465c8db39d522bd82bb)
(br 161
(k 7 13 0xd3754ab9b257df46dd9c6cb8c8d96f96add510af7196e34c6dd9c69b8c75add518eab4acaf238c67d5d518e9112d6755f499adc5b9b6e3c6aec5bade386663aeaf472b6b3951567223acbb1d6acb6f0a1875f2aedbbc8b7a1cbbde537b0ce4889b22e4d5c890b3873a4467a1b30b2dedb2eece2e4e18b91136559ae96719e61b8e9363)
(br 71
(k 6 10 0x49d0b22693ab2bb1864f95a2bdb228cc35a9a642d5f25ecf45d776313361a264bdd6496b228ceb31dc33926642cd3618a31daaf252bb34e2628dc347)
(br 62
(k 8 14 0x18f21c608a7dd5d669d1c699753a8d97195b5baa31d133b592fadaba4a4b92f6d2bb30e54eae5deb656d53b4ce48d9455b8db1aa7545caeaf4e15a892a0caea44bece58238cbd1b7175d89336da7630e1a39392fb63ce8bb4e632475392eb639b91d5dca5a5f630e38ea738528f19ad90b2ecd31599ca8f8523719a789f9a7471d739226b1aee4b8b1769392944cd3cce8e49ceb8e9132a6eb34d339c92d3649986775d1c9392d75c7485b36bb31e998eb43ce45d9b652d0b36dc6a9a8a6ad8f3a2974719e85aec73ce4859c3638c857d1cbb58e4a42ceba4d9c6c8d12e475aa46c952b58e812ae46cad47399ea916e61b057636461ae44c9c2c11ce70ad476aa67224e36cbbb3a7ed116a60e6443aa46094654c84b3d26c779)
(k 8 12 0x51cbb614b1a8e49e3a22f635dd848e8d3b1cdc63976475633a8c3be93f1d6bb5b963a8d6c489c22ec689c2b5305b625224ea44c93e7523ab1d457e2e456b050e23adb39ccf17260b0c5ab85463645f91d689c2b5186386725db04679c28eaa4d77922644e3a28c89bac6ab4e8e22e75d4ca3d6d339c93f49c67ccd761730b27e69b6cbbb18eb1c33927f1d14675d1c93a66bb12252cbb7191da9a8b633593349c38d21898d3a2ab45c95ebb296709335bdd74728e44ea6446b65d66739226a9c74899a628e165dd8cb367))))))
(br 136
(br 117
(k 7 11 0x11d16a95d4c8b95f95cf457e5655e2f490c795ce454ca19592b568bf878bdaa92f9cd2c879539c953aad3c6196aa789d3596952ca4a9ee92b6b6e2cfa2fcaf2a6d32dece5bc68ca6aa156c318658b4d434716a42d470fb2f5e8872529f588b92f45c9f469a646a972b56d863a644ea9c31ce6b55b93d5645ea1e15ee65b12a58a4e8305753962d313a94afd8743)
(k 8 14 0x286b51068baec95abca496ba1ab64f539a9b4c50873538b16889333cab4c85cb0ca7172d15d8bd2ed5e34c5eb8db22ab2b15f431a75363961364aac2caad6c36e6e30cdb5c89963d0c9f98660da7535ac74618fe1e4675192e4ad5e5e443d4657db430d726a5329cd8d8242c419572b63b84a192b4ca2e0c72236cbb398972bd3e1a7179c8ab5ac63bb469a663a16f2b2534356c4c946656b65eea64bd5ba1b4ca194e6993f8794351b04878bba1abc9f8af15e86c76193f4949ea5c71abc9cb1dc35917652cc72725dae51d1ceaf71d3c3d9436792b5585694628d3ec11435caec5590654d46b56d8b5cac9bd4ce32521465d698e35790f608a76396b5ad0d8727))
(br 154
(br 80
(k 7 11 0x39d6915e66933491764f9456888744ca33358234d632918628ac349e5630cd38e8d3a3855b0c20586cf5dba45e6a26690f13b2b638e328cab57b8443ca72d5022d4b730ce7349625cd0facc844c9338b8d32d458aed9e304af738af46dc339)
(br 164
(k 6 11 0xa3e0ca5b6d752a28c919589273345db8c66a4e6b1265e975ad9f5a233583670e724e6b23a879f5a249d837919a9c8bf1b6eb335456891d4e56260d0caca72a39272c4922ed47b399a51ea2e9)
(k 8 17 0x1192b28c9514e73a7d2c2908db9cb1460ad69f976e923a679861b6b9256c37593f5442adc2589a339485193a56a30cafbb4cf5d939638db30c6d986bb272c71565d98eebaba4c5454646ccd1c6e130d8227d1d2b6c35d8d14844f8c151ce56ae716aa889fc653228f811439c92b74d84a38cf9cd45722a28110256ca44e92699688e71aa6dae4cd139acb0d2760cb468868e0ca8aac95951a3ca5aa16c9f272ab1d655adc75a564ae86c317227aeb6195747708bb2dca1b0d477688da1c60ca4a796aab1c661b85ce3acd328ea1b0c61aee2eaf286ac8b1384acb06520c1ce9f43868f678c85d9d7673145d9a61f5825b15e8e9c46996a60a1e72bd)))
(br 142
(br 104
(k 7 11 0x56d1455d322bd5b551aa4a6ab2130aa38db287891265bb847596e99bc857b84a3e2475ac6ea57d4f22747b6ce4266aa9092d4bd3751e52133432365ed9c5b932a19cd842ecb5498b0ca539509473555e4fcaf7394f51e5b511266d9513368e36ef251cdb25aaf9aece28d0f17e6d9d5511d7673e8a351c9cac54210249ab493e24c1a66ab49)
(k 8 13 0x5149126ea12c4489624fd2750d64c0899187a16454243d634925aa492d52502488ed12aa4b0d1711a9950d84b08c0a0467e14678c727d8749508613345e8d3334c2a1143515c8ed1c48bac2a1548d3302a124c6aabd63290c35096152467d445ea85721c529172b0a85522bc69ae4a7ca5633914e4a8db1866dd243cd5caf5c93f2bc9fad55216e31c95408a3acb0c69c5c6995e356b231ceb408b734a9c43ad54228c61a4c5196aa122eaf58c8461aae28ca16689ede521127612ae559425ece56a19cbaa7f576389e956e346c9ea72eb2aaa8cad5ee1132ac90b33e423b52224c85a2eb7252ed0ae63b3d4260481273a148562d9))
(br 139
(k 7 12 0xd92e4556924856da38a4ac59a2f4698b7afae4a4b345eaaec3a28d33ac67b34afa7ca49492b485d6484d36194753d5ed529257bb414ec3758db4b89326ca3b0d5ee118630cbd758eb4b860b0cbd3b461972b15d92136c9caf490a92c3698eb11e55b0d5f59)
(br 163
(k 7 11 0x139514484eb97b546d99557e1643cc32bdcf590c1ab899a8dce272bd97b8456586898c39591350c5eaae96bac96b35b644cc321eaf13a4b49f57952eb6a8a133428d7ac115961abdc21723387f66b4c99aed9f292263f8bd285466c85ca8d6a56539161abc4cac8e950ae5764a53330d5eed)
(br 151
(k 7 10 0x4a4acbb4cf19e564e1256d5186ed508db2ac4e6c69fc4c69b0d277313f6d929ac92721653d375dae49fb0dda545ab2d0739992e24546252c35db9cce9554ac9f98345948e1586322ab29464e1ac8cf3b476d64acb8672bd)
(k 8 15 0x1552f470bb461b549597a6a92d4dddb5f2929b9639995195d4c39d55998bb31cd995a5b592a65249b6196e3ad496d8acb0c8993f61c2c2c6869bb6c9995e61b9c998c3a194f56537cdafecf5d8db4cca18af99a1e42c6dd0f36bb2a77f4f9334dc99cfca2a264dc739b3452b33fc59f4998a361932e92ae2f4d930e8a2be7ec50c12c4cd1dae9a28a2dcceba4a6e5667ea12a2ac959336d23aebf439591331b2719e8995e66d3c938d55c9134d99a2f4c131d8745568bd3449ba265255e4dd86e722656586ed24e1a353a294955e8649e6edb0eba2957a18bd9bb86aa2677d24c61a275916ea994f1cec3acb8461bb48d8c3698c35db3cababeac8d3a9b6e7329))))))))
(br 136
(br 105
(k 8 14 0x15151ca5923a394352d5a5d95530d47758d536c95b0ec65755520cbbac868e045296abb25e3b212566ca522c68e36d59252c390cfc909b238d2919e91364c12e91d244a89c755918555625dd44959435dd6cd95ac9c5892b50ca1d1d863549eb0e46474bd28ec34989ad44accf5b70f17694947538a12658a26ac54a475cf5b64a48ba52a71868bb14e3186936a92b2ecadd8c5cd6461a831d0ba9196f5ac9d9e33c6298233c637b2525d9746ca53232d57b2d23a7587d33cb1216ea2c42ae3b755a858c8496af58a1a2b122694af494b0eaa54490c4cadc74a9c9e6b39)
(br 108
(k 8 13 0xa58e38ea8c52cbd71abc8ea2644eba28e96c708fa195e5c9378e8a525676bb282aa9632c6865be8e52c95ae6b238cc7176b91365dabe9e38caf4dc62b1e3b212968e9721062e5273b5dc3c5c92d89896c4c94ced773f2aa639364746399f132532b518c54ed7628c9515e4598f7517ac513ba7d55c739057ced761363dc8d4614f2314f3b71c9c38eaa2e4bba6a7a4b54b25a9fca453a045fae57a23cbf11eaf64874dcd9b2435f1921f5550f8b74b172a9afc39a5649c3ca092f4ae9687a5d6eeb)
(br 99
(k 7 13 0x2bf3d4a45f9c620cab9e8bb94cb455616305c74b25e2165339183619562f2c31469c9edc630671cb4b54e59e48c919872d304aace653270c39582863a3ad5b79193a12b25aa74c5859a10c350de470a74c57184eba461956c90c32d70e3fae461956c19e89d2945da568b2aa9cb0caaa56a794c84147292573d619592b250e7b3b5d95352dc70f)
(br 135
(k 8 12 0x28c5193ebf4f427d86e31865653d5ba4c51d6e0e69d61a9c9093e9cac46198a38d23302c3908c09cc9d8b971a1527968a9d55351c6c59cabc618eb958e3ad864d34bd57e864dcb913e2e587510c3a8d75399daec968b11d2c5a8a7a314a8b6d462c5d652491272a4ac49cb1435a773d23a75a7747618c31b69bced76b52a226e9fd464a4a4a393b94da4a49c638e53512a739aa893da5391467196761d466a30c9d987514e67a214e34e471dbc9daee5ac1)
(br 96
(k 7 11 0xaccfc55a5ca31b655aec5695638d2e2742cd2c85d5d4642e7ee11c65d8e370873b8cacc8e9eaf29653ce19e8bb27e5a2ed399aae48b8bb578bb25546c324653cc3948e392a6a186e3aec9c38eea4a5aa2ed2a5a8e317694ce490d1d2b9a871d2ca5d1c38e975192947354175564e6964ed06e328f299694b4bd5b1c7471c66ad445d89f45d0636ebe5fca6aa30c6b59ca59769ca3cbcab35525a9cd0e7aeb)
(k 8 18 0xb72fc4ee532727a94cfc254949c697186a33c92917650d47948c395d54c3d348bcf43d9765a529aaa8f3514764c953a2c4b930c94afd162753d2aa53a4aa7aee7e2d6c345ca193fb4a82a5d1d5f2125e4952f9f89f53e4e2e4bb2aaa0a4ac90b94eafc2c5065f94755b0e42384bb27a588ab5dcfc5f9634b48d445f9566a8c95c8a1d8461d445cac35b5d885ae68e51c9da8eab1925ea0c64d2dc61c6c914164d8461ae67a324bf26a9f0abad97ba1d1c5b97a2f5062eebe3257f5594cb497ab65d52d9e885d2e8e54d4330c58afc9397ebba8ad45597e45d2a2525d9e45d95f21162919a8910f2b117aa7ba8e31065fca6aa23d6b39))))))
(br 140
(br 71
(k 8 15 0x10b4cc70b345eb0489b64d32166c9a642cd931c6db34d34191b49d2228d3f6324296868cb491c858e1dcaf49c57a5b211624ac6d82115210d4969d496a42a521453a559a3ac751d68514ea5255b2c91266d97a7690b17abd8b12390b449274fc9476a5485ad7362d636d17bd8db4489d3993f252168ba559246c6cc2c66c5ec6bb15e968e71472d66867c4db24cda747127a28b54c875d346cd05623ac8512325255922d52733c9299ab124ea7709db3928a9993344dda49c549b3251ce49d14548db60b549699a6ca965224c73a92c336c76aee770f)
(br 116
(k 7 12 0x1293b4a0cf52d47476dd464a3a45d41a695d3648ea372dca8ed2c6ea951d62be5ad525291aba2c5513e8eb1b28b1525e9f68242c759a71d25b591c258ca54e3844dd047397b59999273ad2161d14a2861d15d651521879a621667aec99adcbd6c8714859aa510f7690f6a8bb3646393b5dcf68243c6dc9d2d4869ab523a908c12ee364b467c6d9a4ccb0cb5a735)
(br 62
(br 188
(k 7 12 0xc12ec60a8b0f12127299baee6931823259a4d51d273451c74d758c1514cd939335154d87cec528bb649522953208173cd52960cb49492d485ce43dda545aaaf0e78d99a4ed298785dc2dd690d5c8e9457392767893d047510e852959244ddad9)
(br 197
(k 7 12 0x45cc333c85986851766da3a324cd46e163465231ddb2d24e4761e266b169af48d9351a32d28b1b66b9c3258e18f2d12f57759a69317651dce919353365243ddaaf0cf39c93c9475d76824945dd165249ceba692d273415463a4cca0c4ddad9)
(br 179
(k 7 14 0x12ac9264699b28118e3ad2743d3a3271a475b246cd933652d128a9c9691db3926694d1762b11d64e525267276cd049c8b766b84b4ab2366ba43e6a4d487ca65a2c68ac10d34290f475264a55e474ed272cf6cd4464a665046cb261644c9fc2d33738d99189d24dc24d5ab21)
(br 167
(k 5 11 0x2c521272e1217411935125aa8a948eb4ab518290cd485a677529a9490b5ed14879a6d5)
(k 8 18 0x2836b2eebad5c9cd8c90d64c4d74d8aa36924256592244c9549514c9415649db9cd56092134ca2a3ad958939335c37f16b94a666c9da2c4e1252992526db04489c260f0a1772a851c276dd535182b52165ed14d643cd923b513b54726631d8669861c950aba8bda28e15a8eb9a9af762c4bd28270b04969a69929a36cbd27c93aae4a1772a852fa76dd5352a6b51625ed1475b55064cd5346c66a4e70f1c589c24c92760eec8e9c2851c276dd48dad48ed1475b55374928a5d66a515aa2c72334c69ccca39da28db23b266519a66b2a29daae4fec64b4d9aeb8f2e204c92bb41362b1282aca6ac12ba9ac84a3a52e1c2cdc5372a54595529393b6ea4e52121e9cb066a186b12c6a521ebda28eb305ab6d2a6918cd4b55dc19236c94524270c3d2d296d9a38cd46d2d49e52565633566649dda1ab2948c6ac745dbb6a373)))))
(br 53
(br 197
(k 8 15 0x27caf2f4859dad939c55a2e67d5c6c97a9684fcb4e71ce67d5ecf851b27389d2d5259689f2acc322e67d9eaf7f13e739b37914a9090a45d6b5b19e73a1699a8e384e742f0a39d3351c63c2eda4b4e7bc92d55ce7ad9dc908c9ae902548d95e95739c64cb4bd9a92d5f473a5b9525a8ee9490cd54a27c76b26ea55cbda28bd364ed5aa245d9823b53230c93ab8cf6c95e49d1b5e90f73a6c6c8eb968eb8e8cd3ae6a4b4bda2afc9aa2e5e933738ed6c93522ec94748dbb65a3b5471d717476ae95)
(k 8 16 0x2049d16335122755146998ea521440ad44b54546d9a4851b608a316ebb6c8c3759a639cbb176c3878b733d8e830eb34d0233ce630cd34e95642d8e42e36bf1624c8992f49d128c92a91b3a89d2ad0a2c4c9216ea2c4c12766a2bd2d54473c848e9dad9528d93068a42cbd17a6cc74ed5aa244e9ce45d5e49d7a304a9192549c325428c93b51dba92d364bd528e747517156c3a2861bb4879571d5aa6c4c9da384ed45d5e46d7a33db24cd0f7392d1c699bac67b649cc6e763b45d982e733eae9511d528eb335924bd294755246ceb4c90b608c313ac92ec58976a725a71a4ecd27293b1c6095f5dc6ca289d3066a3856b0f9d890933c790f9db8494b246198eed57848a428db34bb13b8d8a787b05ce42c85a3ac9226ed6c8cf30c9da9aa0b9c61bb4aea8b2922675c76af79))
(br 44
(br 179
(br 74
(k 5 8 0xb5334739aa5eb046aaa4409829918224d86c91dad9)
(br 95
(k 4 7 0xaea5aa51c28edd43acc14ecd4d52166c97745)
(br 65
(k 6 11 0x51c6c5daac9d18e42ced1b31dd28e126434a072ab513a5d91b34ceb43f2a3acab46d53d2a9466a1e2ad83351864f8c78e89364dd45297a70d14758c3879a6d5)
(br 68
(k 7 13 0x26669cb4619a78f39c73d5c5499239d8270db44296a6a9044c9823b5351834535482e31224c921648e755d8270c4c4d59a518d54387535482504a0b2485b04e1898d336c949173b5b24b59f1319270aa241b98bc33ced6c93250592264d5608cf305c23b182709478793339cd9c592951ced366e60c2c910299366265f)
(k 8 15 0x11669b34699e470a8c5bb6c6da1c699862ad0e1d73551d6c67976769451ccc76cc4c28db25d8d967dcc48a3a708851d6ea2766a335215291b5a8d9a28d36a92d2bce71475715e738eb34db21125a7389d6c89364952609c24d15e739da474eb6c8af39c39b646db2476aa4c13849a0bc5941324e1306b6470d3a08d9a88c9909c2608ec6caae3667630dce24cd919f5739cc09b2ab9cf97c58c1384919d78b1d8d92ec93b3ee642ccf3b4d91c236c7930881b4a4e3659e51e5c4094a1a552609c24d8997c4899224582355355149a99a28c873345199b5b118a3474911a6a533626534d513b35515c62f1d65799a4b49d23ad915661d5f16514cd24449a96262d4a57191ca299a488935297da271)))))
(k 7 11 0xbb31c5d8a987b9c709399aa9a3b4d551f1e4d4d5c091b485ceaf1766494d27335192a9758d1939355161f3b14a4ea523ad923b552544914c84ecd5832d1274854a2a4c1928e1476ea28ee1a28a0c85ab5711d529da49592d9))
(br 74
(k 6 9 0x266a38e7a88c96c90b51c699873325b51e98cf4b458d44ed36513131da5e8ed6c8993065a43dce45cc3ab899bae775b17a558bb46dce42d474765a364eb9d8c327eae83)
(br 65
(k 6 10 0x57a36c10e6718cf4b53a25e36cd07b8da4e90b1c28d6e498735db645db4c4f8c7618af73c3c70871cee3a27e2e30e16eb)
(br 68
(k 7 13 0x13352c99bad1b14b96953738eb6ce2c7691d2f5b246dce364ed1929113e8148485b055196a7630ce7abc4c40a42296ea484eb9a921182c3a28d3325aa21e8117ab1273415ad6c5754a34d1b13261c3e6a33c7f5a8c96a8a527e8ae3)
(br 56
(k 8 13 0x8727c9aabc66b9cbd17a5ab64669b33b12e3653f5715e73933ab91d515b22f55739c5eb645e364bd19a6ccec99d5c9a474d5516f228ad913a5dcb44fd5d3b898e72bc6c9272d22f5717ac09337389d24e5a27eae4dc594d3551d23687cd45ed15c6d12363b5b2738d946e7627eae2672d23a96b64a2b9c4fd5c8e9d6ab92747457bac220bc594148490a822f48db9d5708e2c7651494a3b2d22f5717b3badab42465aab8d336461b9d57088d31daabd4541484a29d68e91730ced26e2c762448daf4e755c75ceeb6bf)
(br 47
(k 7 10 0x30d572bc8db9c6c99e738eb9dde4969ce9dcf4499b230d5e73e2cab9ce9d94733c932ee7ac58ec499daab893738af3642235475cd46cd149aa1ea2844a2a76354c35acf7462bd57176b1a8fbb186699773d1dae475a369daae3adb25791b738af39cd9176a38db87844763ac73d14aca6a55ce7a293716bf)
(k 8 13 0x47490a946dad487b5475a1f350ce60d14a597a6c9ce4ceae124a32dcd53048526e2c4fa1e34ccda38cd8e8e75db8c4f9225d9473b49accf16244bb9e86727c91718ec30e1e3353e3b57630d23130cf5da3a384ed9ca8e3b61f5b06d2a94a21c973a90b3b50a275aa3856a3650b21699cb4e7237570736c8d924e5a335ce42eae0bc583fa743fb3cbb24c758938d8eb2ee678b1d91750496a42c31aab5ad9213649da66eb17ad321673c6c969267391d2f5b255ce717ad910228962609522bdc24d05e2c6a9c28e8679c8db2eec6a393336e1e54521304e12689d2c4d93b7163b1864854a264e15aaea6a8eb9ad6ccaad)))))))))))
(br 142
(br 108
(br 168
(k 6 9 0xcf3b48d87d649da265253b7822649fb9cedcca045191b7693f4b61646d9ed114252852adcb1859925357567c847399e4a64a3b68a334ed326ab49)
(br 160
(k 8 17 0x52451a14649cc2977a2f50a1daa32c4bfcc8d15271a2ab8717a7f3b6eab4dbc9e9d24958db1aaeb4aec524bce6420da50a2dcbcc96ea4f469dd56aa91725d54aaa98a1843e9548b428b12dc8db3d6b211d25d9133a55242ccf908bf75d145f96e2dcc99093b2ddd73f18e294c5519a6286a3719453a4ad5d8e930aa53148dad5532d17a4d9da5d5674287d59e4a19ea916ebd1d2b1a28a362917146cf3b4bd5ace49d92334d9f27)
(k 8 12 0x46c8dd24238e72917b591d22f69224aa2d255917a76ce702911852a6523b6924b6b2174b739cc99c8813a45659e76d272246ced29339c0a842f4ed9c892d255929339d0892af44e57b49c8ac42f56aa292d312a6d1555948af2c45b97b45494c496e58ad6724b4b3c947396f4521755acb443d92e4f91b538e3578935f8a6ad5464a48dd34a294fa6c2c8d9d7175b85bc2d62214a7648d346c8da2c52a9c439729bad59f21)))
(br 105
(k 7 10 0xcd27b4518aa384cb3eb72d2924b5495c8af588c533d5218667d6c5d99e33d53470f2aca935150c845259e618792a57a292cf2c5d2524a4b0e433915a529212bd515c86aa146d98667c854249d391b657b356225ca7126d5142bd24250b3d5329077a8a522ed29618b12ed7ad1)
(br 99
(k 8 12 0x38450ca4b5276a48a194d1450b34a094118b5357981508bf9da93392824a4cd9f93d1d254ca4d1a28c9282b72b6c39cbac4ec41aa6d230d231873b9c8c338e8b272d2324b730d3b9c8bd30e8b0f19e668ab768892948dbb5921db395c8e31349ca24a4bb5a23254112655586a1346532d0cfbc98a30e52314e357894b0c61aec1d586cd17250a146aad444aa65a126cf10b61d5470957451c2b5152d5a4829dc26a9570b33c4a6564de8689b0eaf21)
(br 102
(k 8 13 0x89947571c655ca15d93d38d2f632864a6af51073619c6af17630d4230eaea48bb57cfcbaaa29f92b4fc409c77328b3b508d14e53fab9454fe92eb1c2679634fc94d46763246da2caad8d3f252216865fd469254c94b0eae186e357c9c948e3b18e32ed5e36c94b0e7f0f28a3a6aa3269a284e9b08c51cf550cf50d165228c9b0e353a8494abe7250c345cf5b14345256a2192a70f6bb14664ac451b3e931b0d2524a7648a2b0dd2484c954572315552a652525514a5a32d)
(br 135
(k 7 11 0x2f458afcb5854b554eb716251b0c49461b167253cd129c29b0e4230d2724b3918a6497291a88c329c51b14e396abc49839b6c9329eb78d9290939497b4716f5f898e339eb61d4bd5349cd7e864b4ed1d3451235118aa2ce676bb1da30d325c8c3a48b1a28b1688c53b471b44708bb61ae67229abb14650952c529c51ac642b5)
(br 117
(k 8 14 0x25c58d248b8c912a44e04c22c57650d2eaf27e458a725ca3b9861578b1a4a84629762eb37578d1518c3506433912a484a750945688e9458a72ed5e1a2a151cb4a4894b84c95788b29d4231455976e92868a282c91d264a865a5042558ae126462b2492a867285292a08bb56c5e992e32bf3d9c93f2fcc528e85b445898ac9a8a4418b419489918b419fa4e3148b906af52642236bd14353afc9faeca0a42c53468a2ecbd22e92b1672a9093a8949a28c3156c59c8449ab512174128b4912655ce5a2b5)
(k 7 12 0xc93149f98aaaca4d2b1a634f2695522bcda19e8b143172e6a4aab4f29d0a55ce719f495ac844f55233d2228250aa65236ce333e42505a3452b6718c93468233d3b7494155c749a34514aa394929324e3a4cb42c5b639d295c87d245a24849564d4444d21282e93e8c524c9dd15355c86d1fd2157855b249aa8ab93a5223253739)))))))
(br 144
(br 112
(k 8 15 0x4fa8c61cfc9991627d56618834e49f51b044598652d470f16e559064cd2e515352d61e5acc509d5bca53363a4c6488522ca3619555f963116539874517f5524651986e72468b9dcba947aaa8a5064a856088510a1869d5386958d5458987456689727c4e9a47721491a5ecd43d6a29ccf2ab0b2aca2a1627586559a45399e859dc4e9529363d2426aa3253492367714e30e1628e8e4e62e85668ab20cc3116618c329d47a49a44fa6a772d6a3a828560941085648472ae570b63d5c759863ae8250e8e286c716acd919292ac4ab0c62b34a0bac9cb1e7a43c8b96eeb2b693a8e4e6828bb0c4590e22c569ed862750f51c8eaa38c58e834745e4a3049f2726068eeb23656e8e91a8ca19d64e547adb0c75aae6aaf)
(k 8 14 0x1271b63e90b5397d11587451875529e5392b61945428bb62913aaa04878c3aaa34a389f29c509f4c3a28d99e8dbaaa945155a4a49f75857ca61e21f2963b54998d551d7d21789ae8d59e86394b2921653df6aac911a525d661a4e324eb3565a4b5271766cd3e7a32a691936d296aa214ad2ae73a0469b5473a968b4118630c6cb1541408d945caf1277339d57528a539c9593ec5468eb20c699473e96b0f252c76a8af45d2f2530f31c75b35934d19a6188bbace7498a3a04c99691349ce71132d5089f45c49b54e7578cf5152753eaf35))
(br 146
(k 6 10 0x514b4d04a0d444dce4898b115ea9a0a72bb25271946385364a5396189f272c3272a31829b578899a351525395dc3c9c9465161e4f53393b1c2862646d5e4bd13529162671349d362ecaf49d46d9)
(br 148
(br 118
(k 7 12 0x89cb48517e689929d226a92a64b53e5d9c649d464b53935496a73551769cd158618696d1536c10c3609234ee5a274a31364bb06a24d672af1464e4509a32d1729d28a6294aa95d8732dc5ba1c51ae4e12725d95651abc57a6d831b146565860f251b0cab938e114a93a8e36c7113a2aaa20d13528a294a546ab13498af28a52c6d3644d2712e93a9546d9)
(k 8 13 0xd91c3951c37d17264a3460af42299e2e90f5ecb45ccf470a824ed824e4e19e94113a4518ebd9689d3369ac516e2dea213aeb142c796b549d9b22859aa51421e547969392bb1b31cd36097f51c568c328d433925aa4d459b351426c887a751bae8e13648db36a2335590c5d0b056118751968bd2b4b114e5ea1470962c5143359cd5493976386ba2ed391a673c3e9e43d5d0bb2c702a8d3cfa46cd51b72342d4e2ecd3998cd31cd36191b34d2d1025eb6473b068345))
(k 6 10 0x51d4d29b6129b59276d128a9ad249dce415ee912a2bdd268d05395d8af28a48d05831b2824ec97b446498655d064ec722657959528b9458a0c4d0b4991b247134d8a0c4c95c9d46d9))))))))
(br 133
(br 138
(br 99
(br 96
(k 6 9 0x56531283132b4286c3ac8c328e6250e8b0f18650dc244cc3a28a32ae632b26239e261f53144d3624556265195258747292254a4a1c94a3d8648c94b0d36d7)
(k 8 14 0x50ca1262d924ae71c239e264ad5c948e130d331117a6894117b43495b20eab98885eb8489a62d9257191331133dd48ea264aeb239d491c3576a8ce91ed9256a3aab579792910ed924294d5d49a184397e99133492529eb84a4967311c22d532265875988cfcaca522e47696b374ac489333d888a3aa5111c2bd1c341152ed2b254955898c575a664a27f1323a898894d89948a8c70a528722248afdaa4654144489ab489a6ebb2975513dacd1cb6a26d7978d51c2385331115251cc4bc95a59d7630e8e6bd043b5a34923a5b9af29a1cb45b9192645b8d749ca6ae28d591da6ac65312872996919495ce152d5a494326443dc25acc47688f265875913270922eb88a7488a32385d6669574c4a9cf4b0a534327e9ed263a3ac88c755a28c5f5dc98a6d762e44c99ae726294adcedaa9371c2b312b3350daf1b))
(br 93
(br 136
(k 7 13 0x4ed3cb1c94a7bb4b529c2f4a79f953b1a6c9b957a192646ec6d729eb097126ea62d66e285571d11e509820fa9d748a1286d1b495d494a7346522ad5314329acb845f9622fcd72c697768b1a08db33cab5a8499dda225c47a349f2ad4eb90b7a78972f4b7a18e1a3bacc3a8e55d478788f4a50655d47559992566ec3)
(br 141
(k 7 14 0x25eceaba9f33106a7d8c4bacca0d0c6ca823a66a1756225eb1233350c158d05ae911b2365da3668239cb7949336ba6c6c8a3589d24a4e96b929344e94d850b45231d2669b84bcbf3a28f0215c7b23c6d946850f67724eae3b5425ac3ea0493738a32fc9396b846c95636cb1a4987968a350ae4708e12c5ce234b16c8e139d26385422de5acd)
(br 161
(k 7 11 0x412252b344ad0e9708c32de524d4e13446196f2950868ca4e949d5cb19634fd624dc60ca56e58d9ed91b258ed22a3574fe52bd146a8961a093f24d35152b794cb49ba4a4a5415695f4a5d2504a2b0d8349)
(k 8 14 0x2ac61953291af192569fb64a792989b44464a95e8671c33f968d730e9257d291572d25a9acf44cd874917a70c644bb3a6b8cd5092962cac66a26566674f1c2a7cdeaec12a6bf95f38537b593d53d37102558c3589dc4f88176a528528e55a669aa4eae2c4af956ed27eb523a949f5b24fd351da5a9872b0fb375092b27f1d0fb291373e96a61ac535a4ba4a28ee508acd4dce18359968e1344a3c4c33a5ac3768db3853d233135e8a3a67451b3532d3371ae61aad625449d2a65e9b253d55abd144eaa337187499482a713abb04a7a8f51159a9cb48b94525aaba3d8e832522e24d13c3893af87b24d2e45d561ee6e3b4af97255d8c55b04d59573f6c88f51428d2f2933a59cdcafa7eab5e9512fc8cae52930e9faacc5cde5b2f))))
(br 102
(k 8 12 0x384b126a791c3511629d4fc70c6c949464b929a19357493313297978b38da4c94a6a132a8adca0b06ae26497252a0a8e4a24c4895aaba8c94a32978db9c2048edd43cd8d3f09b3989951c6d6e25440a6ca0a8d9e2b53f08151c6d62d916628cad678a33ad86a11524a5324a55a264e16095750c949ce1e36c8eade361c2997591d2535f4bc8ecdc4ce861dcb78da4b6f0d1306822de521ddc3571c294c3d472d)
(br 108
(k 8 16 0x51afc1cd0f5e92658acc5eb3c8dac6ab1522cce646c5b9c6bd156d13069e4f8bd16f115aa6c3f9664dd4627d0f4b8a346c27d464c536b7146e3146ab2aa9facccfa78a0ab55551d2ba28a34fcaaccc88c3eb2b91ce38d6f19cb7d2c47ccc555475b91e3bd5d4628d473f89b33c55a445ba6aad2af2b16e61d7f554bc4c589414a8915584a9cd363045ea6c73a4c4dc6e662dc9b878812e49b2ac62a4d2ed727e9993726e4bcfe222f53f12e5194f59cce864cc33d6e88a5c5eac650e5aa3ab8bf38c731562ac9b5f9fca494398855ade9e38cbaadcab9ba8e371d236518c399c949e451cb51b5f843a8c33a14ad0f28da65662524ca2225c5ea670e44499ba9e46289f4b8812f4f238d37ba99c4c93751cb4979471b5b86ba3b1b28e8ecb55619cd717e5bc6d62eb)
(br 96
(k 8 13 0x61d5ce72b2708b35cc44b1a6251d73490a7708b74d888a1c9b2869f618b329c70a629b29698911ac9434c67a58b0cce38471a6c6baccac9114a6ae56485a49715eb0cff0f131a492d284b61ae70a7c4f89f29dae56acc568bd6b94e9b1295665a35e92565425eb0ce64c4d71aeb31aa851875739ca10b38c8b394af4ff332da48933505c221ed59890f1c2a3ae44dac7310b7b1b0e2209a9b9cee125655dcf1311ea1b0c95a8e87cc65a58c526c6c328e54a53130c39493354cc57a4a531152b929289a62c350a8c6b8a5c4c4fb845ad66d7738b11ce42b5e925093132a2ce7a46b5c5192babc4d7a0d291262b1b847095ab914ed788a5c438a30a7a4cc42ae63634895a13ab326c5094e20d367f10659a5daf1b)
(br 90
(br 75
(k 6 11 0x71d5ca491e73a22384b9ab88eb54e323ccf630d5ab911a58932f5d655cbd218e94451933d445c9d2356ae2f6869791d2e6233f1aa4657a7386aba45cc6692244991aeb988c6c499ce3ae229d)
(k 8 16 0xb31a25fa6c26622c30e14188759926354832cca72dcbf4dc6c5b9862de7e4f5599691d30cce384c34e919222d747459b846bae636384db1a29b24c8c9d2c3999cc88a86354991868f3c8d530cce2648f4e9491869bd5c478d230d721ad331116661d0c5caaf2f0ab61ba67e264e71876316661cfc499ce9d9988f17f8f23ae71d3492335715a749724cc46367f13a718e3a785fd8d4f258739d28cd8d770ce55d3cfa21e7727d2b398b3439312f53626458952449f490a1c88a6e3a232bd1575789862b6cbf2ad72355510ee4466e790937499c50cb4509729d61a8ca0ab22e5a2565424c57a625591734118687c66ae1aaa1b44a0c64e9a48d118655ba4a8a6b490f35913e61956b90b95fa6622eb))
(k 8 14 0xb72b43b9ae3a5435718662d246897270cb455cad27b47618ab2e4a1a64b15fc442657e2dca7618c33144ca1493a48ab28ec3508b9292496d25a6ea790935ca524c943355253cd448ec6d7a24b4b4dc9491161a74618775ed449bc6eae23aa399ca3c3c6894b4dd875796a8c58972384a11af49628992c5495f8a311b94ac494ae43c9625c91d4cc457a9718a4750a22499262b95e8992e519968b9186e91aaa1b4519a48c33a4b95084caf4a0932b930e53aae524a1a3b0e22910f26b8d78d89289f35e52795e8e917a58c6e92a9)))))))
(br 141
(br 142
(br 102
(k 8 15 0x22e5ad146cd554d2c69d9893a6af3d2af4f2e2a697932676509552dcc0d35b25e65b3126eadac650ebe2c76f57ca9c9454cc4b7abf372eac7d3db229f6f58e7612f4353c3a4d1398c5449c3811436c8c9bcb1274dd4648975ce34b1d16ae1b3854c65b411c2a79d2485423865a3446499f213a4a2b86af610b0d5eaa5e54a50ca5c0941c69619693d53ca7a04a7aa47396371a2ca4bca825f5236896b989573267a55cd9929573445bb669f51)
(br 93
(k 8 14 0x53d5713da1ac6b0a937d29aa4a9f5f18557e8650e9e2ce93411ceb192953eae36e935514aaa8f214b4f126c55550a61555368c512512e944893d4dce62f69e4493770a14ccaaa2c64a2c52a6d54da4a0a9ea4aaa1fccf12677748aad3c4dad56254d491734353cc1cdd4624c9126d7ed9242a78a52ac9325552175614895f1b49d8e6a929e5fb641ddd2913d8e11d253d2450ca492d04a1ac653eab21428e94f45fca541286a4c855a287215bd14529493c8a1254da29f5517ea1d150a344e12aab95a8a4c8473a8cbf6c8989dc649729739ca748d449daa65854116ed12b4bfa1870a8e6e126852b453a8e932d)
(br 99
(k 7 10 0x5d48914256c849ed1488a6255ced2d6420a36cc8c8938702484d9242b5c9a14438871ed662632326290ccc3dacd361da5aacc96c8d565249f9573d4984b1329b2828751aa4449c2225724cd42285572468a4eca2b848954842c856a97)
(k 8 13 0xb7214a32929714e504e118a8b42d145b97e51cb44b97e911c236c5d224e1429313274aba94d1af499093d50d571665fd268aa91ceab8a3a48bf4c5492a65a2f4a1a936f2625ca5ea22fce1a28a8d2489264a975ad4749462c49128e46448b924c9b1667497e8b17e9117e749fc43a9e26efaa4926a314f908b72d562315d22f4ab1265cadc5b956cf51986de0a1a1957a7adc88a428719ee926e4c45edd5215b8b7678cf1a2b731702a3399491264d99e53d5721136504c55599ee9093558814c86722d36bf1ce4c54f5b8ab3b8455266ea3428a099ee91666794f5bc8459887559234dafc4c96ab110e5d5215ba8d52d9))))
(br 136
(k 8 13 0xa70e6b717ea314f64a5c5b94f5f8bf908b7a8a7435eba324bfaaa6a4ea444c95a324b74593a265232d1ae2e6a235d3b23291ae8b92665a25d5517a8c94f35e92245335d2de53eba5dd2f511332d75ad4649c2324e135e422645d384a19c35d24670d2e5a2c691172d74852d0f28c8d74cd756ac70ba285ae57d72535c253ce14853a1aee946497a77491c255573215a850c9eced6ad727ae12daaed3ea22a73125ed716ae196aecaaa6a5a9722ab231cca6ad536555224dd4122c9ba649aa62b56b96b2af4129ab575876974a09cc52ad6764dc5f90e4eceb2e56e545216bd545064220cd7bad369ed90a0d5c6bd8c4a90b519e84bb5e6a35cad2f22d553c9a1498d2c98dbcbb968b93842cd0a4bb5c70aee9a3553b16ae12ae7387d4b87f91b5ebac1)
(br 118
(k 8 11 0x3645baecc718e5db846394f58470cf576a51ae9b0b3708e92f44db9c90953a2d5c7094b3b5d8bd5058e53cad4c463976a51ae9092198a6db3252a24ece1639374d431d4b3b16b312e5b2364a9aaed72e4e11b34f34659858b5d073b5dc649d9c2384489c22cdaf4b2622d5c35d0d77089b90a82a963859b84b926e31e629b6086bdbc22dae63d2c6baa5b21469b29490b5cb91b3450ab4dd1e27aa363b85772d)
(br 116
(k 8 14 0x12f3549db249da93410bb5a8a75ad926aa8345176334bb6493b6a94f55cb5a0cf473d547599256855a95773529e608c9669213367a166852745285fa950a29ca54eaec6ba662e54ec129ed927aa7b368a19ad714ebb9a9571ae52aec73b345eb66ab291aa64860a9e5263563a0852aecc10a952b345ead67a33464982e71525aaf499aa757ae8d92946ca44cd9ac64a898a5f8d717b312a2eb5a84bb5c649429b15653a458253cab1029b43d6317f556c8cf6689d2c45594222552e11929aa444e8a140b3451945263532bf330cf3b4184114f3d2fe8619566a505d5e8bd385023854152a6d7725)
(br 140
(br 93
(k 7 12 0x1b358ca7a8c6beae35e3ea7d4c70a4c99aa6a7eecb08d7a9ac651e8c528c6398abb854f5195f39ec639d278b16225dc23252236cb76b8429f451ad48b29d4a831b63984731ca73d8913648531926b312639e622c4b76b9663851e9b)
(k 8 13 0x2fc5993b5f96eb512d5c9c24db04d916e4c9c247d4558b347097a9db1c7094d5c851cd59a3854d4d8e130452b64738a0a956ecd41d8c518c7c58b741945ad8cd3847094b672c8eb28c938f8d919b7143d66304e147ab45252e19d3a5494b29292c8454a635d2c6a0d158e36c9b0e72d16e539a4598714ba143992e4ed8e53a4c5994f1f6684ca147390acd3845ea6d8228b4119b251373319b4f6cb24909524cd6e4b4a95c8992e4eb5a85ba6442a9c1f5b621516972ae36842a5e9296a6d820f6b31528b116ab29653e8a55e9a96a6db21cca70e69b1369714a8b668d517a5287b64a6c8b15291aad8ed7162429954a866d752d5295d3352d5a85ab849e99ac91b266d064a182c918ee12c6c6d068a2accd19aad1cec119aa3162608eb5aa666a91))
(k 7 12 0xe7334ab92d4ed7e28b4914b5d4958f0f15255824d4a92b1ccd3d925608b312ac747b24919495a8b325e9b63b5c4b8d76092d6696aad12e20cc5286a53d93309d41d8c4ba4ca792f43429432cc34a0c93478bf35c419dc6d92697568932ae7739d46bb))))))
(br 135
(br 116
(k 8 13 0x1374945b97e54d749292350d1616f3b4ea7f210fa4e8a92754e126b345d145c8bf4e923512565ca9a35c4ecc6ba3ac4ecc46ba6351171a8a92acd164a4c4989376bd446bd16322945994638526d50d252ae642b5136495231ae91a2c5ca4c6ba6d6e2745aae48ea4abd0b7a7ac2c559931474a9c957ed912a4456a57545768e14a54e4dc9bb6447e4a94d170e23c3eb6492a444656a489549087323e4a8c8a7949e6a22d47096a1273b76c8452c646b8c7250a5ae94fa2a43294e9292523663b532cc90a3b439f8a52cc2b8936b92e9b96f4345aecb0937948a2adec6325211332516f294e89b102bb2ce7ecd1dacaa9a314a996699d16524ccb54f54d8c9a917b452925257aeb19526e8a4a6a2e128a4dcc470b364ac1)
(br 136
(br 108
(k 6 10 0xb908b5ca3ab723ac913653ceb598ed4c58f6726226cb95e9da2744bae56ebf14d3094323d764d4b54b89d48ebab12861a2b7988eba78eb9dd2c475da554bb589312e56f59)
(br 96
(k 6 10 0x4953526a61d446b9864dcb49284fd465a5a69a494b6cb461da7263b5251874db7a1461adaa6a6a4d529b496d29f3d2b34d4d6a34b1534de4a4a94f9a92d62aec928e129ed790892b84bdb5ea297)
(br 90
(k 7 10 0x13146498a335952430d8e9917e6a93d2eeb24de921af538c8bf27495cdd32332a5cf4c2d35355cd445098e30eb2a493f13a9dd346dcf451cd573211aa5355d8c8733545991ebbac8c9946566de7313e47aec90a157235cb93329ae04c0984ac97f6f2146bd75332d)
(k 8 13 0x1292529fa14acd745ba8c1b6a2972aa6a8bd92a6a912b2127624c525b48c3488bf2df324a531c38d52fe7e246611cc8525e425dd4726b6f07a648c95fd7453a5ea29d17238d29428e3ae85bd0d4630c709335d2aa6aa4a854e8c32e464d75232d0b9a89292e51650e7e564b923d221cca34a450ab28114eb924a2852a28d8a8f969312fce119253d7270c8427d8751172619c236d3f2d4eaec9e8d74eebab793d2fc9e15d761873d1326292b671324dafd0a1c2a31333d173593693d2e4bf12b59488acc8caab845ed772d4e92952450972526c63867e85095649875c9494a5427915570a7642c7))))
(br 140
(k 8 12 0x1874515a38582639511d670d4c7099b47968c311ebb30470b1e922d54528ac71c2beb057a33460d25516cc9454e5a325b24ec54b1daa2ec8528b490e1a2cecd960d846b8a35d8cd598b526f2d2f5861e56126b3f152bb1924c986eb242d926aacad56e2b325276948e37094b5ed14669ae4bcd582514a925a5b92661ad425d6651986c16ad5c215c230d1e30d32172a28e196ad449b1daa4b52117666b8466ac45dd455a162d919adb2e26c89558c74589768319a995b85163e7384d96b6c6b93627d868318630e5a4aeaf5f25b4926a968bda8a65834d)
(k 8 13 0x2bf494ec5acb495d5ca796b4d1c62a58e38d2d31d8212ec12ecb5186c747c9455dc66197e63b54a1a4a53692354a92d2a4d0e5a4aeaea3149929494b6861dcd7a6ab42c254ab345708e1a89b2524c723ea4d1460d645acec6568a31d46569492ecc792b8470a6ca2986a51aa1853d568b55bb5e422855935ca51829b183512b26bd245491e29c6daa44daed8231d632924c9772530546e1182d996bb4948bf36516b18bfa89592a7514c8b317e29ca590ad42a642c76a8d12a2e10e763c84a8c949092d1e56a63b5546484224b6ced57366423249fc86921a2b5364a3aeea343292366a3252526c94990d355a4dc2d4bb1a23db1e865869f212c24869b3113f2c69a4fc9fd4eaf291b26ad456f1d))))
(br 108
(br 153
(k 8 11 0x1414d4b18a5266b29ac942754f0f29b6b8b795858d453f5d8a55155b291366b98e50d2f136c128e5a35cc72262154abb28c23e261cdae1cd2327e629b92bb476a2629f5116e9d948b39a9412cf351d69dc96ae23c5ba749aae44bca46bb1e5e5b4ae8bda2d0458a8b2925335748c917b412baa2ca45ccd583192629495f4a6a24a54517a5cdd53f1465dd8dd2252e718ea8a5cbacdc3aea3252c6e9ab9514b4bed1468cdc5196eb912bbaa4a4dd6e5053228d5ac7a194f27e4c6ea96cdcacd149faa32909b5b8b751ae451936908d1acb1e9b1d)
(br 150
(k 8 12 0xa322ead1a245cc9ba91741adcb0a9a94b04a28a3344bda6c94495d62dd5726289b1d3fb793112555bac264e691b1c75cfeba58d550835bcc42de264dcb798a2c4c9225c9139da62c710e27c995bbae9614a4d93f251023e8ab45d04d111e9bad5771113f4dede26eb55d8a0b1d3f3acbb17711146a0ab69a177134dc90ab45aa8311ab873a8c52adcad17a31cb752b445b9c6b52520e6a32a58e99a1c7444d435b8b99f8ac9cd5d1734b2a58e44c2458f3128654c75462d450936b71365ca3ca3a3aa330576ed)
(br 117
(k 7 11 0xab2c2a69719ac64a396222d256494f4956f110b7a1c744c97a908a7b5e52122b126ab713ac98c871afc64aae43acc43a8eab07d2b8b5ba95532532b788d2c2f64a494bf53e52162b72b4bb14192b26322f491a86494f2506ea5352350d1650ea2b728292aa2ad8ed142dcc98c8b716b5d28f4d16f55888e9137458854c9115aade3b3f)
(k 8 15 0x5142e69a19b4192ac45191e568baa8ab71465d98f25a0a94a29412ec5ddf64ac91574198227f7520d5a2e5473510a19f451172911735408b725ca355c5caed3f172a28ab5d8b79fd0420cab4596b351765756e8b8fb295285bd3445cd51ae916e2ecfa2b4b091ebb126c76b8ab15ac715641aed4a176d72971329663cc536ed071d064a2ed47ae9414fcb1aa8832d4a59ccaaa966a2dcc1abf4f143a7d3452e9f355c97d18ea0a94b99d96f2aeb7aeca0b1daf1118e1468b2ec639773f5b845b1c4baec4bcfd5a2df3f29ebb143a0b1e222e4918c7a08c7aaadc9f98f1117250d8eada6858d16bb0b72ad162e4fa76cfdd24a489985a1d055518f111415d8ab4bba45b91350d2e2ad8ead28694a8eaf1d))))
(br 102
(br 150
(k 7 9 0x27c54a52a31c694ab49a9751cf35609354a4a2b06c2214e11a270a94638fa99928b71a329252e125235d3a5c98e99a68649aeeb132c7252bb132295c2a397c6494a42282c9146a92f2d125268d356e29d291a255652a3252991a228c995c94164ade871d)
(k 8 15 0x13b297531934528a8f93351677292663da8a1d29d544c10ee64d2c5bcfc4959345ab9375163f1926e9d953a88e116e30dd28b5468a2aee9132b79fc74b0836983574bc60c9592183452e4a6a4a9d5889d528a294513e85ab89f9db0473926a328a4a5458f8a725e76ad708a127ea50d2449947099e3ba7a8126b6113b9a873d2c62aaa2352e51d5cbb45955296a24ad359fca422d022159227d1ab91ce46822d14a2a4a52e244aa8b7d64852aec53d15c214f453155594a75d21a34d18e5c8b99f945a8d5cb18b9aba8cab93bb18e74ed292e67ee91163b9452e52650ce95055f9d8e94a53b50ab63b21))
(br 117
(br 142
(k 8 12 0x4445bdbc4ca148c953b4aa43a6ea9f9195accc5696e5da663553348d449f9593268622d3f4454256d5129b312eb439d8d5a768b222a1cfd51a4c84928bb293712af41117617488b2fdc23a5425253b9091f52494e1c92dd456a66354b753cfc6497e50d6e8b548612c4a4b856b4518e4c8d1518e15a8d532522354912c2a330873344344e6b50e69ba8c6aa47263254d147434446196a51923932ae88e950a50c88add772d)
(br 136
(br 150
(k 7 12 0x2ad231af5f2a25567e50ebe344992d4c38130eaf987a38ab51eae54cbc9a2a0d7cad95a5e6ab3f2ce54e7b47c0860de4a3a9ac314ad12872513a99d2a149d943326fe50d2f55cbad7ee248d436b89d31d6926529aa9594f46ad0e8f5d23238c6b16e9d648b954d2f57cb0d5d3e264639329d38c8ca9d5a193674fcb0d5eaa38d3154e8f4b0abab898a7aab2fe7e50e8e1b6a750463ad6bebb)
(k 8 12 0x2535517e5bb254726a52a8f99132948c72dd93871d2a4931495937527a556ee55535b3a8e4953527a9ad9c92aab7751d235115392ae231ca115d3eadd925693d4956f54e8ec124a4649fb89491aa53d455a5255357551aa9595bc9ed4e8eb513d4d46392f875d4f22e4bf0da971aebba888fa5c5695daf9066119257ce65552e6d126528c930a52246b93aa1516354bcaa3251aea3cf46ba8f4d2db35609435d464aeb3d53457e5230ed1978d19ed54649d29e8c99dc9464973354ec84609472ee4247ea24f44e96ec92ecbaa624656b7151eba324c1151489825adc5479a98118ebb51e9a4d45b97e6395f5dc8497a62b5123489234e8bf5ad46ab3f))
(br 140
(k 8 12 0x14b4bce92b299c946acd452daf4d35232b615371b4515fa6ab63a4d5a586bd36a25745dd367e3a68b1f2e252d926b89ea14acd2c71d74bb978d5264bfb06c24ec9bd64576e353928995c4ad35c70aee9b2d1592d535978e14b4c310aa2a5aa8b264a4b4a9182c928aa8a5ad76a93f2b32da6d244d56a5d587ae91f608c335cb8a9a850d1648adb89af4b1924dee26bd749a982bb9689ea6a9d26ac12e2acabf2d2bf519992d2ba54b246096ebb9f8c1192588b75de3489929a9b5e8b57)
(k 8 12 0x4fc6bd1422c9f2ee8a851924ee669f982296a222caaa9e8a9d1525d56a1424eb249dd1d822f6a24ecbd294949ae9f187bea6e54e82bb04fb048b4293b4eb245fa9f55226a8aa747a299d2ab4917b570c94ecec5353aa199c94929aa4954d5689d514a0c94aab54bb95fa3d0c5692f4da48c7176c114ed514ea3292ad968d510a4fc945392ead9d9472829a8c3a2a245dcf4a0ab494a7e8fa844589ddbb3e50c99a86c15d551b7a7f3b27aaaa52a6a8235daa354c5514bec945697f5564d25d321))))
(br 99
(k 8 15 0x5154d0a764d5c9594b1769b47cbc5e5499e8ee55d36293553a85ad24a995b5426d82524892a50a2a4d72ed1f2513a52557a38854bd76183490975795a8c5ad921cd725a913325861e529524a4d1c9fa86a4b245ca92609472b13a5294624d1e3daedc22974718b2b186bbac8c92bea52e461a4ae1172b59d8b4d0caf9575719231693631565adbdaf1124aa38a3959255d8c9224a2a76ad2ed8649464a56c325f314d8852a54a23ead1264eaa5aeed182275aa2e65e2264a3b444b2656126d51528f10ec16b9252dd761ae0add464d7d331ab4956c6425ca730d726494250cf64f4d1324bca52a1136598d13caa5aa10ab925aa9152d51731151943186b90ee5db44a1a84a9568398c342ae49d956c90d1aba56a124655aa56f1d)
(k 8 14 0x39e2616f6fb191130ee29f09b418e14fd1c3e92570917618574db2443a8a53ab49aa5230d4328a94d5dc232632d71c26a8c330f933992d2dc89b9ede2b55222241d1c96a229f2b6961cf1316ec32c6e1aba8c2ad3e5149b223136491136d5a39dae1cf63518b74ac8c9f44453d648dbb1b8464a6cb914e445666d936d7aba5c478b7c985bcace621cb7b78c926aada58b72b55239ca69da85186731cea93f911226c9222ad4bcfc35d6627ca7618ed4d95735ce7284fe58ca1518e15253b2852f33226749ae5349da875d7085725c4d89b446fa9d2ae28dc245d86ab1db619293d4a84fa572912f1313eb935d8a2dc3fb0cd71ceb99a9192866192c4d94970a3470afa96a333d14370ae68abb))))))))
(br 136
(br 105
(br 109
(k 6 10 0x15f4ec958aac54c51db3dbba1c91d9c33939b5a4619e7717163a996b9dcdc5ae565fe762527b5aea727)
(br 88
(k 7 15 0x564b5067b59d68da8649ceba997f46cc62bc75ce50e50caaa87393dc5c33853ad53943891274f73b115189535a9512e8b99cb0c19ef6484ba276d55a93b1331546ce30f329252d59ca4c4995e4e53b2564de4c9cdacce2746aa4e8622c4d93a871ae3ba4d4624d498d9215748f9d4aea9457b55251324993b153dc8c4e93748448a764e13727475318a8a1464e34a5379c8e350d769f)
(k 8 13 0x15317752c8c9308da650e35d2654d3f1d2a62fe4629b534fc9c5f91d4685aabd2621ca71665f9ed4b3b1364ed2314b17172931227688f6c8b33f8b949a1eb22bd1724c3d9744ec8fa98b33d91a8ea1e7a27d371d69da4e99132b913e62a457e10f2327c5ca4d46bd0f64991d274f213aa53889d408b516b5915ea3508a727645a4d7215943c9cb96089e8bfa8ba462da4aed64b90b5acce522d524e2d53932b510af151da1832b2929b8aa1eb22864dd9c76a724ae2b595188d25267e2a9914eb918362a457e176ad2d651cac9b15a52b4495a72c128695a76b99093b16a6d2771d3148ad248aa72d113647e569da644c93b48ea22665a9ca448aa725db067ac3)))
(br 99
(k 8 12 0x15c76a4c4d94ba39398f87b5384ccad261ac3b69e938da8ca5a7622c9b498d553887276649aa932de36b31725791d76848d2e4a49d2b459394ad3226c8f1365298c2d8e146d164753687087a196ba7aa67b9196b26d4b136a5c8c4da96e710e739ee8e29e95c8c95937531174749b8c1cd4a7393b5b91b4ec9dad45ba2d26bb1374e6b25aec645498a736ba593d56494cc459ef67b2b298d2c769c649a2e463b559146272d135dacb093a2553d7196b49a2c438d65b9cf4b2424e8c99eaee86454a7163b5c844ea525aca5a75218ad64576b298cf6562ab2d1935d13b4b27ac0ad2aea735914a2d53a4987b53c8676c3)
(br 96
(br 97
(k 8 13 0x5eeb3251c2949294fd54275c24fcd4d49294aeaa9ad343b6b226ee3157a4ca4b5a4747aa8a3d54b5a69632e67a38cbb9ac84ac93d172719794895495252d5aa93d5aa6b3915950ccac9cacaee4a4a49ca6ee327694ab49b2972baa8e12545cad69a554a9a774b132a4dbd392ee7a274b527d399ad444393a3ad3b5393d4adda27b25192954d5772d2b2b187f2c6a62b298d2ca5d8dc64fd471373d9189d26e4886b27ef67f296af1724eaec408fea3958b9264aca97270e3ac95e8715)
(br 81
(k 7 14 0x489d44e8fe87172811154c9021dc811994f1fdab5322a4e976174fe7b1ae98ac4b4a728d2969c9d7471494e54fa59314b6b62b34b54db6495762d5318db9ca99313f8872edd64c4eb2ee569f1722ee5653d318d8a72edd6b713da88eb4b6de384d78a8eb385319c8a4c554d4b64f23)
(k 8 15 0x1acb70fe2dd4c5b87f4fa0c57a4e1fd3f230f64e8b7495160c66b48ea651cbf0a6b7a18a72fd06eb29e264d653d0653d254594f29e6324e6b159a5a2db622c6ba385093249d1e3b98cb5a2c93a0e465652712f4f4c458c5c5795a8bd1c759163dc8d7e38527256830e74099246d0e58a2c3853142a2a4b9ed4ee31da3f87b296af296b922f317194335d312969cae43f91727918d74c457d2c6ba7698ce4978d8871629f29eb775acc36e9e2e4e18b96ba385ca7c68a753d2544fafc6d92b59162e32b27098ea636d1b0f73b598db384a993b17236206767b2e6b7418e73b471a77170a69f1c2b7a1aec6d8b746cc654ec62ec6bc6d062a6db46d662634b0ff531b692a2a4ac5cacd1dc636c53aa255236b529259c5459c948da56469b)))
(br 108
(k 8 13 0x27c8317e418b9579ec5ca4c4393e2fe462f526b113e57b2453abe1ac8e94e73a99892c28ecec39d4d47a18a72e4439ec8b918873a4b1155a7c855949adc18c73a98bd0ae4c68e274d753ade462f5262a641adc5fa4c4b69e2f663238da6c4f97e27d9250ca7d6c42a9c935b8929ec214b15cd0c2157226d3ab7918b118c5ea2e7b0b19ca4c1ed0a4b4934593ab78dacca192627b535b9433229e8afacd4c578ad5c90293958e74c45aa4ca789b9e93558ade363b48d2c4c92a7170ed2b92e9317a9f041a967a749623aeb2b79daec22d8a215725d88724c98c5c57a4a21cb327d4f230f252d5e5dd1d7a51c91c9d3126a90c75922ec95166ad166539ec93a3c9aa6562e3)
(br 90
(br 156
(k 6 11 0x24d5b1a2a71b6bb1aeed142c51b6628bb498a36191531532b91768f9da28d8a28cc558c6ca19d6466a64ed723ae368f1263b5b62c4db1b6a1518ed6191f28566d5166a196b28e562c63737)
(br 144
(k 6 8 0x11b4ecdea3ab11b6d11aa5f9a230cd3590d3491aa5b89b4f8bb4991b52ba47391524c6bcf5b61774318b2b4ed86b9)
(br 150
(k 6 10 0xb92566da4c4f936598db518912e586ed2b230d7e688a1b0cbf7684c97273187159ea74455d659a9c6da7a5349f26ebd748db30c4fceeb2bb09f519d230d3528d32c5)
(br 174
(k 7 13 0x1e4c31c2551c21c4b34c899a4a3213edb5d8b12644ca457e36da29d13175966bc8599e6b2d50c3918c3758c39da3c4c53d6d8bb28e569d8d52fe46544a4ab3152b248c7cb3d1cb19329dcf586b913ba896353c58cc459972a4cee7a35cb74ee3f1b)
(k 8 13 0x9336c619b64aeae50d231d6acd2f32791664796b618eb5669630e4eaf0af355b64ac5665667256af61d8ca9972499665d9615e559136b961cfc355d649d31354c56d966285492e4566565866a99618c34fc4f987275da746d8bb5f8db5091d588c3489434dc95a375527695cf423d7b251ae5ed35d23847124aa124a9eba6b24749117ae923a3e926920db618815fb8475a371d09d06749a05356197a9129427587594c8935fc9593baa8999ea3a6d15f9e91b8e8c3a693d566fe36c5a30e96812aa8e92330e7b490933af0e36d2b3f8876bcd57254cd54942e6771d1865ed363351)))))
(br 93
(br 78
(k 7 12 0x74a7a8da7f55192a51b63267b35122aca63250c3428735552a528eb928a7d3525628c92e4a1b866b21192276dbaa85bb0d4a5558a3ad5992851a7c95d3e6b511a236d0a3a9911d67327c61d552a529594c64a3a4749154d2958a36cbf14ea39acb449db64ddc636ed62141713e532b2b71c2a395ab6564acb84b12de8715)
(k 8 17 0x76a949dd74649d222c7a294e1c68e1ae984a18c32e4c99a98a30ce93252a6d27a958e32e4a19c7ab57864cecaeb849ba7b4f8d8c52848e92ac91ceb9a8870adce7252c39fa146da7a3452a2e4e314258b6cbf29b594f45c96275186951869e97e8510a9f92b21aa8db287219a8db15e50c858b392524a8bd2b4409d46d8811eda22b5d264a545e992a51b634547351424095b253c8d1284751032513e51cd447902c50b75099268a54da2fc5fa7ac917ae90f24e5296d94674a845e92ad10f64994ab942cb422cf64748b498bf276db4f9ce28cb11af3d0e359619513b48bafc8bb0b3d17b599c8a9a76db126e919261cf44f57b5996a4461aa21a2e156492c9ca48d1a7bac28e6e9eb8ea64f54f2a7870e671abc61a7b5127a5ccb45bcfc6d96f37958933264f6a72b17ee3ad8e32b25ea2ec32de8715))
(br 117
(br 78
(k 7 14 0x1f4a714ea3b848aa84a3ac44f92345562d128e9e94707bb112b94da491de91f4f7324a5479f9992e33150c50f2b49296a1cd4abcf4aca7b478a8a3294a1b8494a84b12569eae6425dc5b94f5d16e1e89930dbc9ea6b150674f9675264727a88e34a53d2871596b0c5455e4d5214b49ad45864d53d5bb248a9354b5154c8995c8994892927db638d922645714f4cc556e2a3554f4a3cd43ec5562bf)
(k 8 12 0x87186e31aa5b986a70d742859a2d9228d869330250c8f93955578d127d2e30d46b11552a8da1c7554d6424a53d428b16346d16249a6a2dd2b211c653a151630cd14d45c9632112645a1547390c35794615f4f38d264f48b2529ea8d4f2d1422f4d12865230c877189926c931b6855c858b0d1e2dc9930c345aa5c9c647abc6a9722e57e2c57161d442dd4e49cb5462f4b72a7511a25babd2f1518624f434f4acd1dc621d4e555350bd4fd75623548b8b5b0eaae3186a71c69aac6723249eb0c9ea9e5a45c6dae44cafca3a8638d5e21c9a97a7f5c495a88b996b0e2a91))
(br 150
(k 6 11 0x50eb653ca796c62a2c4ea6d2b51c8c4996e10ea71da93598ed4dc6c4e85ebb51549b6c4f6763b68e4f52b4993d53b0c628c36889327d7230d4230c61af522e3)
(k 8 14 0x13d3b476e34629b4649293a4c92a8c92c71a36984928b336cb1b0d3b308e326c5bb0ce74b1a2648e35c8a7c6c64cef4a0dbaab8492d3d3ba5a142e5c63b5b6598b0dad3761c9c9e9c6971925c8c54ec50b0e9638d2e38cdb142c3938c326464935325867329e6118a9d971d2a1471a5c919c3274e8bd464386aa50e4a9ea6b4b186929da851da91a3a9ac9c6da5d23510fe346a645e562974326d2b23edb2869face46354e729e68d4cc9a87237193f4dc98ab2a1d2c9b86ba5a8691daca8a6ea4931948a34c8952c4a1accad871523e76a7a4a868986719542e4326daa85538e6a1729eb54538d12fdc7551c664942c5428194d49ee3448c61b8caa6127a53eaa9a9b438eaa2858a859096b2cc4c656c32a6db1c25c9594c8c350b8e2a1c6c2c54629871d22eb38bd6d95b5f91facd5476a2e61cf461cd52339)))))))))
(br 142
(br 141
(br 91
(k 7 11 0x117344a722ed9059d5e7a57e8aed2aab4d6c7693da99694f69a3b525af8bd57eb73922e16aa976945709334f6736113299ac2364a9ccc6dcfe4a55d2d13990abcb8b64c722ecda7890d5490b142c5b2b39eca45858a2ecb129e6653c9b6c8c92c4b9117a6b667a5c4d994cc44b8b19c8b15a8b57589ca42e1272d1272b1272c95d9714f4e73249abb5b351)
(br 115
(k 6 9 0x22c9099aaf10e5a99aa715edb11a528a1295d24f490a7b433d94956aec6496a26713638c953876abd769317a3856a27b396394929d29669494f576a309598a922d67a4c6464f5519f8bb24eae9b)
(k 8 13 0x64aecd30e9649329b16633448936af648bb7098c4094a6a8bf708bb365da7b1c632452d4d663b5a634d36870bb319333b4a6af4ab94ec93ac6c9dad318e57d4eb33d835acc325663b5a6a743cec648b5769b228c77588c92f54e2cc77132d71c62bb1c59992a73d9212e42d6a29c9d2bd2de53dc6e114e759c636536c943c8c508a112a8ba14fe284ad3b8b52557e54d51177291425cbb42a4f6b138d5e2fcaf2ae509fc76a1d662b47595f21292912a4b50f6cd4b8ed18a7f15ee32aebb12f3351b6c649c25394f3b6ee4cd4f166ed638ed2cca7aeeae53c64a9c6ca7b771dabb94953ecec71a653ced63e1ca4d5ea62bc7097a326ee871dc76a726a94f64b1c5eb0e26d92a7918672ee770ae3b6ee971da876d8c51525e9da2fd4f2259226dc28528a4a9b6769c27b1b23a67a386924e686ad19252a662e93)))
(br 81
(k 8 16 0x8a9731322b23334a1b1c499395eb4c6399a2be26698ed272e7719ac899c626449b8e8e31dce1dac729aaf336461395c92d4e58e66c8c5c9a25e99b1338ca39dad33d857c4cd335d6c47d865acb50a94e68e73d6e2615f5b13eed15ee139dc62bc76b1c62e72b991a2c498d14fa4629d6e27c932a294addc2344931a29f48cb75e890b546aa33534a490aa73761bac38dce31ceb5b876b1ca6ae646335869b1395e8bd499ce30f0e1c73913e73d0c9cadea239cc32869f27299921a1ade5abb26a51e6e253390ad3b672af1479cb4c92a7b5113968a9b2da994d49474d4ec63a49ca9ab99192d5448f9594a54d578b94a6a269ce469ba666db)
(br 91
(k 8 14 0x264ed2667696a6b1c2278b12d4d9ab8c574a2c6a9b2669ec495b26696a273152669363a6c908758a8abc551235562384d126eb15a8b147d9adb2724d93b54e2691917668991433363acc9b89e4ece61cc8b5a87b2f69dca499a7737579151ec50a769363b0c948a6284a53988fd6454ba44f5599b8e994abc749c32d1d24a559a6cfc94d46661699493fa2d7ca88bd5c672b09454f6ae30e9b531574087b22d519498f47898a2c4c9eb0c9ed4ca298f3911396aa29fd3496a8ae99d83850361276486a34527e45b1cb0ab337a1aecaba864fc70d448ca5a81a989ed4ca9d1c9e94b3f9493d2a250c9470d0e8a314b145454a9daa17656ce7531b3432cc50b0e6eeb)
(br 86
(br 161
(k 7 11 0x344b11c6e12f33d13d6894270db457d174528a30cc99c9394b5c3611d62fce32edda5e586588d93ad9238dc3211c6384c3668bb7494532642484c928e5db857e34cbb58d24909c65c8b95a947698e148496b25d63857654db351)
(k 8 14 0x51551155578e39691550d84b5ab699a46485511c6e1226385d6345b7672c8db484e11ab511a6b16b9671a75b57c5ad463e5852128ab1598db2da6a8e763dac8999ca29aa7b50ce4b08db45c699d7a7339230bb7691528aeddd9534cf4f6126676ce4f64ccd336efe36cd30f649aeed6e91b62d4eb26cce36efe3ac591b2d7252a12a31fb58689233917644aa4cd162d91226cd44f7251d236dc29093b4cc49b6c619b653bf9210cacd242b5277451025d8db30d7234dc6638fc6da4253b589338cd92c4ce22cb4a42af10ad31265d9c66ccb490d44f74d24a5a8bb30c9f39e2654d13162d5758e944c5dd367757))
(br 76
(k 7 11 0x34c89dac699c75b186508d959a6ceb1729b9ce38cd92c74a3862ab5166618c7458c975b143848b718b55c93b1da8b63cd4499a6272d3272b315e9eb0e7624c8cb4cc73d858abca9458d12548cd6459c4c68ac5d6d515e698d9334a88d969decf650c70c8d16564af272bf192cd75889b64a92d470b35372518e9684acb5aa14a49ccc96c8d663652d898bd4b5d6e9)
(k 8 14 0xcd3149ca84639535153994a32a90bf5eb649c957526c22f6a2c912245491589331479ca2c9994adb498b956c58a2dc610ab917290aa4a1598912847094248a2c9cced86285151c2851a242a2c539a2a911668a5c6199230d3e21d4e917589f29a9c99c9ca437f12661dac89d5c58bac68a3224e733b126508bf539da24d628b5a9214a42d642a12765288729d2648ae427e528c8a72d49390aa5a62433b1ec59a2d8ed52729ba5a2e6763b515a98c522c44c94409aaa77585eaa62c5729325c45a7c5ea6c45936c7898d536c63c4c63c8c33afe12648abcf6a1ccd662669327c6d8af4fe669ddaca29d653e2653e775722ac38bd4dc732e55e3b513969167b1927393b4f92d22d27435d93b2c447e8aa51769f10294a4c588a112a5894f3b4393b4f83f1ed26d508be9cce0fb533d927bf94914abb2a6b9b5b6da6e9))))))
(br 138
(br 154
(k 8 14 0x1331c6c131c89b4cb98bd6194f71d2c546b32b131609535455e69b6ca89375e94f49a3eeb1224c931499199694214373364a8ab32d159768d761d2583611ce296c371861a8d632a294d4c98ab34b6d8b50bf71d2c4a55edb2528caa6eb6a8b52bc70aec51961a9a96db256a9bad6f570fa46942345223aca15a8b96998e2bc5e922a722e9522644cb35ca7c4a5865ea858230c899872b1c259d2c2c5aa70bac1e8e24f9195f966db4c8a3b54acb0ca49aeacb6c31d82e729eacaf4ce9ae55e32a78bb4b626e1518eb132bc964afc7c8b962d7162b3256a1569515642ed47b0c4c75a571947c759674f5bce430586a396e17ec39194b3acb59d7394c5aa3556b16ebb8b99d35444adcc11d699173bcf0c759766095c5dafdc343)
(br 163
(k 8 14 0x9f2dcab97b1318333292ac847d4ca35e949b0949749133054bab899abd379cb6c4396e498b59eda652d8611e98abdb63456113f4f4c5d6d51a6252af758a1a8c96a6dc2384e92536117aa29a25aa67396d97317370d65492b29ea9339142a4d84acd0d87230f65e89b5b9596993324699a6c98afc99adc936d8672dc3396f3931ea4d855750d8636d335dc5c5796e2bc236269b698bd47cd3226b526e5a55189913ac8c193abdb653c5e9a65f89d5bc4ca4b6d4644caf45c49ea689b6c4d95eb75d8aca32a4c946aa936116189a97572b3391395dd0d86ed0c74d8d1274d5272b72d6c72732351892b349c9259493aaf6d870a73335d959121acdccacd253d2535729263ce586e7)
(br 139
(k 7 11 0x252e1057708db5e9628f1b6698b958ba46d8e93864aa18b12f55919a57b86729917626cb3768a4b6ced588bf36c99a86bb709291c647ce498d5c59d0d7a55cb1297292c65ce7252ec258d4bab8bda1d6586c124e3a471d3c60d1652ad096ce5263649cbad662bdb61cd3350d764b458d5d86b717e2bdd62dcaf6d95b3ad662bd576194f50da6d5)
(br 145
(k 8 14 0xe10a3a4bb4991469ea9c39e8a4a4eda48a29ecd39d68f28ca2adea24a4c328ae1366b3252b2af95f2ce3aebfa7339671c35b2b75323e70d7c526bf932ce36ebfa73d97d70caca523d0af6d8db39d3657226712275b479792ce53c9470bb533519453035f2bf5956d6f39292a8945ac88f946e13b463e5652e3ea4b0e7231dd230d132971f56d4f23f2b6adaca494b125a4d6586344934b49ca85aa292d716da4d3d457689fdcc65702a12b299cb5c361127ca93252f06af93957daa4e5624e5732bec3ac97a2bc6096ec30c143b8c66a4c53a5aada8dc343)
(k 8 14 0x44d272269ca4c2af5960b0c5d88d99adc304c338e9630e564d8a32c57652d332672b748a5c4c61caeae54cada8cbe926e315e6bacc71a66bb30e72e713e27caf9288509373a8e7238d1330d82484c0b0cb098733273131425ebad6ee1131608e74c6923aca5d655e5649b16297264a35e95926e96933a4b06c24dcad49473ccc4995e2bd627d22699748eb2c45d95ee92a6a5adc9ba262bca39596f28ae3a5b06ae0e7266a7132d75516e739af2b1d7379cb6c998b730e9644d316d931126c39591338c6ba4edb2425eb0d8224d2769913146c363857b6c930af3e98653addd6d5)))))
(br 140
(br 154
(k 8 12 0x1c33b13348b6c99b9c76967498e1738db13ae1166b1a6859484d72ce4a26673c6c76a66b931e72ad058b6c66b9e364864a266e11d6b19ca8c6064a4b46da4e3647ce331c63a3e58ad672991336d95d7695d515ce4851f23e52b348fad4d9a6868b9cbd3664a23f2b1471b25a9ebaeae23f1b5148fae4c79cadc588e34c8235e93b0b69cc7c71a8e7727296abc1ea72bd709334a4db6494d2767b30c9f8b9572669daeca6a4aa4b3453a9a92aae971c64fce5cec10eb9696a28c6dad496986de1a7211d69d1daa2ad4e614eaf1c7572f6961b6c11d7214b94754c24d6b332ceabc7e72d5)
(br 157
(k 7 12 0x15148454ce7a8c6c6ace4586667697151c4855eed18e8dccdaa186ed4a8bb0d261bb56a1daabb54999db1b52cb4355b616b5153dda73890b5476a946dad5d22f3852d449986d5abcf42a5da2c4ed1db854a8ed1da61adcad176b5a9f1b528db18652bb476b856a16a57bb4a3ac4a89871f6ad34618b530d62182d555e5256e2e30c74a72bb738eb2f299aec99b0dc345)
(br 139
(k 7 12 0x12b56d33266355a6355c638cbb0d3a6b047f6b2b69993330efe4cf4e34ce33aed6670c3354eb272e3a98c199a96356b67b0990f64db05c635494b0dd75718635652ad94b6d8cd58c993542eea6adb05c64e6668f2a6365450db3d759b636e66b7)
(k 8 12 0x4b53d19a364cd738b4d4c73ac56e5a4a34f9692758725182a882a69f612375796b542deba334bd3664a1aaa99e8d596a9424ea64cdce2f4e729d6e0e160b9c64af64a19ae713a930fabd7489316ebdb5895a7cb71c6e7182c3abd145d96e4adce2bab7182db39d16514669c3251b6a5354fa5453235496d158616a5c893d4d76db17289b9c959a69f136958bb6d8932a69eaee26b716a5c89d58b0ddb4d11392a8a2b32524b45649457085ea5ac131daa4e4d31c689a7c2e55e3556a54d76db12d4e64a4e5aac316a89a66b77692556c51539a9b6c30cb76d9254d9271c66cce531b58c7adc4c57546516d657d459cccdcf47))))
(br 116
(br 148
(br 82
(k 6 9 0x8b4ec53b4c5788b29d262dd42276bb42c8442a3e384b1a88e1a2849aec9eabe429d09f5d9022f62ed914ecd)
(br 162
(k 7 13 0xbf29c588a72cdaa8b16e970a13164226d33276a79689727d0a27c6bbb43db9c49a62c927653a66e14eaec4f9762b53659913458e122c7da789d25ca9a849f928eb2cd4e39ce199b0424e26276e12dd763b4d559b1c999aad30b8915924cdc2cd)
(k 8 14 0x48444eff512a2648bb31dc35d192498e1769395ea268f91b626932d27664cf44289d4846393e66b8446cc4b1ae864a345db9d532c67a2cc22d4c28ddb772c29f146bd968c118e60cb47399236d164ca668ba7473b369ac529a5095110b3d079499a74d908b334ccac84aed453a2dccca42af2a290b4c50b1e5ad50bb508bd29d0a61475d6442a9254d595ed45824c4bba624c6b3514e88db9d176c8e73845db259b2513a2748b205ce1c2ed29c66c5ea6484d9469624cc99226e11164cb6c6caf50a39c992344c94e9f1c3532c58a4e4cd5464a38442ce4a8cb42157270c85ab55)))
(k 8 15 0x11b147491ae5cd8470ce46a8692e4e1b0985a8a7218a911555db84616a381d087d32569ca895356b33b2aa35b3bb0a92acc5c62982604c5a48db9c92b386b2514b5b08952e72b2e6b0d0d37a8d34a1b02625c253ea347226999a6304d9ac89d5c46caf6a2a498136475dbcb8afb3919231dc27599b49146a797e4dcc434e3e99a7a6cd6646182db1b69b1a68994636d3644d76ed18e6d8e15db9e8e634d9143b48cda48dbaccf46dd1e2f2516ea586ad15b61ae9309369b54295767b1a68d27a5769a1a449b548d76b6c3b5762ed66e728aae8c544eb6515dae19d8d53242b8a3ad8d73f8d349bb4709923adaaa7918d3364698eb648af34dab3d0d559d6e2e294918aeced76e11b6918bb5be26ed07b2fda67594639d26d50e75db268f21))
(br 118
(br 150
(k 8 17 0xa2c4c60cf46d9834f0c12de26284a2b05b6305474d22653d3d609b3571379d8b929626182b91aaa5a785da4adb18254c4c27d82bf2862269aa370d84349ce36d1e3845dabc9db1cf630d47928c934c69a84d16a94344cb329adb17646d5e63f4c61e7c5dcdc6cad48da6d6e0a934abc9d976c324a9b2fe646d2e1608a9186e151c8453d57608b7294b524aaf1464a4b95da4ec17087d0b2e128aa128a70b26421938149c92aecb893294b04d3688d7276bb575276cd442edc24d5826a89d976c10af54a42d5b093d4ad130bb9a96ac125244e42d5ab9773642edc3471c71792d6431dc249ce147932384a3d0d46256c32aea6c9c3864e8524aa2aa492921a6935b0a86bb60d249e8c11466dae49aa464e45cbf12268b6e9e246a32568d89ba7b6c6dafdc230c5cb6e7626cdb23eaacad5b4eeb339)
(br 144
(br 166
(k 7 13 0x51c9c6d93eaf13a4f92b51b0ca4a6c2dcd224ca3738a52bd39565aa34c9b176af3d8af4faa46193e4a569c8851986af448c5a4b84a498e2cc42b0c9b57841585495db2492ab22a4b538862b04a2ad51249692b1192a2a7638d2b26f2a2dcaf1833bbf9474d4a7ceed226c8f494a494aad186d59387d5b494d6546a12eea791b9da4ed9)
(k 8 12 0x11b1aa5bcf4b5873986c1ab8e19cd146b9c2305c62bdb62b5a71710a9c8e72d582234a5569691a6d52b444d771bae8d72bc656f3431ab6122661d5c30d6e6a95aa59e9612b493b0461962b5186c71aad3a2ceca19279c8a8c6cc0d0c6ad846aa967a4ecb524e49d42c1a28a3152d54e49dc6ebb23149546864dce3a596f54561898524aa26eaf952ae9d98781286a59e8a12b469b549cadeba47ca11829dd8461a2757a2d1c578b12bc9f15e970da4a586a16083c96b811874518693d65aa15e6be049c9ae345876d22745182e1569431b2d72765ac4eaee86c315e4b94351577135b88924f1f1827092758abc44a4c44a854735))
(k 8 13 0x28c46e8a8513b8d8d5aaa7a2069a584bb226d3ae88f2dc8db1c8db4e8a31672a92764d63626f3bb094f4deae204a9a68b91721f4aa53d3b6ad549db142be9f359c93b2765e9c31b1869dce453f0a44edb4d1666d9c25253d61d5e8a5654918a6adb444d275c957b69c3551ab4d276a4d16a2c116e23f55143356088daeeba29f1b14f60d3430d8357a28a9c6c8da9aaf2ae49d1350b04d3a8a748d91b44e6a55d1b22655aa89ec6d4ad911329e30eb2c1526d234c8132469b44a11ce27d86c12c250ab2e1186708c791d268a5bc56696c317ae11cf272b270a4e51d222c4c94eabcbc94538652565a25654564aecaca52d3a892932460864e8ec1324b1acb0cd722f271862ed7e2b494aa445aedb648d4636cbd47eb2e19c91b34c5d887a7b5d271ce5bc4db325)))
(k 8 13 0x1f46917651b9c9f2ba9694f2975d3e9456894eb7139ab94b3169a24daac3272524c3a68b7d0c4dc6c57b54a4ab5c62ba58d0c58d36a2524af26c96962a3adc8c49ade55e5252471d5d43adc5c6195e5a55924cabcb6de28c9314656abef244d37948b527c929ecd52d6b72be5b9b6ad8f8d135453c94c8a4b4d1698dd5ea335272a29376a945ab939514759874d8f87b354a2a4eaed0cd2a6aa2d5c6aabb4da8856d0ceb44eb73b28a39eaaae871b9e4a2774529f359c9231b69debc73a9399276306d61d6b95b8e751e0e9a2dc71977af25a4b66b991c65192d7593b5de0c719d628cbb9aa9e8652cdb4ec71a6b432aa73c4eaf47))))))))))))⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem bundle1 :
    ClosedState 0 238 (0x200000000000000000000000000000404000000000000000000000000001, 0x11ff848000000000000000000000000000) :=
  (br 129
(br 150
(br 103
(k 8 15 0x2d44e55ed111157a8463b243d9aa47ae4284c60ab395ca43352b2989424c8c32fc239aa4e636a9abc43aec4394a4cb1da22d4d111e2ac45315c868c9463d2457cc593271324e8cb273434f5315791b23d7646c8527a8f2c295a656a2ccb3cac43c4d3d16b3151b841b62270a4246c8db85115191b2e436c9548c458e146e1133115ab144e67a13a34a729127aa12569988843a8642d311e23e825243e92b416494f24b2714b431734910a518a32964ebd96146e87416891f26442ac31b2369ea8dc228c89abce114647a9642a9)
(br 83
(br 144
(k 7 12 0x12f1d661c9470b1475cd48ead49294330ea69e854986af8d859889ec2398a4d94226da22252f708db38552851258791f4192f4f8e15da3ca3a5e47d37b4a229eb2c2ed0fa7a7a4493b20d5e27d864c536e90e330e1e26d1b73a5e46e3ea3)
(br 152
(k 7 14 0x50c8f2164fcdc4fa7a38d826588574a163a5a653d7f2733d6285f1d29f2bd37171a642e6ebf13e4451b628a34d93b2f686e70c13a58a3a5c246da71f0ea91865c8dc21b71151c74c8d7a3051b558d34fc71a3c41abc9f2fe2f27)
(br 116
(k 6 11 0x132c750ca298f351b6a90db4d69e39cc734e76af0a687865cdd431b71fa78b59e89d21512e12362fd595ca8a43dc29b26e5f94546da6385174458e3859727146578a32bd2249d3f5d9072ed3ec3)
(k 8 15 0x11d1d70b21e4765e9b23ad324a428db4cc9c32e3a45e4e41d25618eb53d45097b0e166991793d64a1c75a34924e9d94f3ac9ac9cc3153a93e8c526f271a6c3ac97124f5d4d52246d1f8e90745d3b26a5ae44a1d845e98351186c48a3ac9329114631ac57243c54eb24c96327122d30d695a869b12aa96885528d4323a9b314609472715ea964ce4a18794f49b8c56da667243d4649d1f22f3d6585791e8a88f87cdc5ca72a4c7c8ba725663f3d97b8461937938b14d8b118337142688e19b9e6d249cc73842852aae9a44de4e645c259ac89330d5d1d66718e4dd3e2c61e7b10b9ea0e8f0c58390f928e743e7a95a8d721b74328645dc33d18655cac70a4f379c88ec2c9bc9c9ba7ae1146c513e31d229b13a2773793b4d3311))))
(br 79
(br 152
(k 6 11 0x38c629c21c34f26d2b38e8ec728ea1a7ee718642ca3b2d8e26dcf3717f42d3631cc1628e331dc230511136e969c5c8f8cb3a69e1d4ab45d7e2fe56284b930463ba53727)
(br 144
(k 6 11 0x11f494a18a9294b9abcc38f92538e5ec71a6304af30e3e2bcc3748d4b1e57471966a8e1749452be4b1728692a56e722287865d3d5e52975444b4ba5c223f2f32d8737)
(br 112
(k 7 11 0x5caef1f1451d3538fd1c51dd2a4847cbc6da645eb2cb9a9ee98f8e943c88d1e56c71778a897b4c608e397b6cb0b0e1e38d5e6a559525398fcdc898db32cc38f86d97b1f4dc2fcad8e2248357c9c7499634e2631ce32c2748e988b2e6f17)
(br 116
(k 7 11 0x2fcab24ac72468fb6ca4a6e4d5ce2458f5928263d1443d768b8c173c4c9b8e741e2632c5d95269e2465dcc2fd1e9eaf18e36cc72e6af1aa9bac850cdcfa32d531b73722e92a22c7488c1a8edb2b2a0b1d726455120f41a2c9c8aa3e47eb24de2634e8a3066318f4d17e5366e8718e9baf64ec3)
(k 8 12 0xa324f511d661d8457a842bd96b1127aca3ac118e244a9b48a1c1d72a990721654c7cb35183ec1d4393893aa7592d2518c993a445c68659c7458f0624b8b58553af8db55ae583411527586aa6f5923e9ba464e49d1f6191f8e9532ac8fabc83c74acc9c8fa4a9bb0d92264a920f5116a31d522cc83411aa4752752d4638e5e21c996da448f961a491f9a91fae952c10e35188f5dac573390c52f5222bd4218650a555d0da608c550da4d231ce324f3715593a1625537592f230d37693c9374acc1286b19c83187544d0250d55aed7c1b74e31cc6858c74da1c95a4e2fe6eab26e93c5c5198ebd5c8b931c5ca4f2506b93cdc63cac8bab699c4d3311)))))
(br 99
(br 71
(k 8 13 0x993044e8f2e113226449ae6222e5d2294c39091f3a54370c3c879374f6b24f571a08af1e44ea6435ae6221ad5b23f0f0d59ed55d236ca3296629122e738e13a6aa38571488b947e1e8329e9397b9ba0e4ec49e6e83e0cd61a72f1c31714adb30e3e4ece724e70b0eb650d2f182709d53b1c30f4985eb049eb85c7390db708e19397243d862e4c356c4da766dd3c60b8c52b2e7a53ccb54ce3a48c326c88d3c90ced459b85ca92e127b274ee8628cc3146a598d1c619396886928c9d708e126dd221cc313a935c89eb8552bb)
(br 87
(k 7 16 0x3149b1a4a1986939f44de4f5920f1d24ec914683ae44d9a621c8393887a1b4453d360849912a60d645492b3920f6148ba4b48e932eb22cccb9b947a18a958497d667ae10b99c94349da25cd3d10f4730dc34929e71a4a24e0e306619ace34cd479b89325ee34cd47a1c447093b83923b1ae246d1f49d9250d078e854c7c8fcf68f4113b87883a3a3a2a49b64c844dd3624ca56289169893a189b20e4f31)
(br 151
(k 7 11 0x32c74899838e13a937878b9324a57195532461aee4a9b1672230f83a3e274a55f91171a4c2a5c6274995f9962e45dc3c75182e3193254da1c26ce32ee6e4468630e4a4e51d8f95543cbb1a670ce67ab327653d3b929398f8b94ed11504a0d260e49cd14ec4db867aa3)
(k 8 15 0x485111868d9472b16b73acc9dd0c7093d93b2c5597651c1c384a50912fa0e7b1124a9cc225c24f64e83558d12649d1c2a509147506a943967384e34993d484951528da1d664c5390eb1d2be345572751c7c43a5621dc621c9bb8d254d9962ec9b839662e4e1294274f6bb276b3136a3aac9da4ea314345d377089b2ae4e38d4a26d435ca1cbe244a5172a312ab30ea71a4c3a5722ae4e505c2878fd3c4c9d64dd310eb1d1926d957274d91d197274389cb4451aa54a2648fa1c4ca4c73926a35cafc5c8929c76b0fa7b17f43438e12649d418b91c29d295264ac939864dca62e4cf7f17f9b8b9928e1749eca3a3b4312661c1d365fd3b50d6618b4f292c327288c9ca1c74839873b149a1b85470f))))
(br 95
(k 8 16 0x42c92cbca29870f1531f2224790b4ed4654e862268eb5489ae492d4d45af91126ca94d4a9a3b43a78a950e7e474bb2269b97b9c619358f8c338e5e50e7e43d0b186475c72fb39254ac54c7eee50c5ab5457b8c74d15ce871727485da96fe444e9978b926d1e26ca565c5c8ea6a50552275352a73244c9aae5562bc9b2d5aa31424d72db32c62b0ec2a2c1c8889926db6274a32a7322648b1868f1765aa6c8f9cea36a939294b911ed5559495046d986e90a651cc5132171fa99392722ad934144488cc5c65249aba5414c68b2709dc4461c84e9878c14d59226c88a4274a1c88aad7629f2f16b119c93b4d65737)
(br 71
(k 8 13 0x28254a1d3718261952628c369d1c91870ce4709a6912ed0e58d550f661aee6e48c30e6f63a3cbc4c5c24d93126dd65951b3143aa6d97171aa48cab6988faadc647d872726e2c576598eb53d13147a79c2af28cc5a8a51e9e89a6db62bc899274bd0ebb1c261ca4d1d0e49a8cb37192f0e197a7685cdc919372726e4dd1da6137114e45d982e1484a3c7d132cd870f2725c887a2e4e305522c4a524d8a3545ca42bd1a2db4d925304b51b6b909b9c95274972bd518cca8b0f13a831829126f3959844a4493a6f3926f475593d26d86e718a758e94d9271d231572db1a29cbad7624c75a76db236e7518c527673ce454d1d561a2b91d2c52728793746d77270bb74a2246d3760a6d8707)
(br 87
(k 8 16 0x43d3d112531a25f0b99a939628ab54c1c2a6b6838c52eea3afe24ebf1b23753a1a0c54a6eb326e52c68a4ca0d6e2648449e7c88e2547a791134537938d18e8852ae629b1c29b85518e6a41cd5628a32cc73a0ed51aa9789973cdc92a7473aad36eb26aa08bb938e10d7278f8bd21f1350c97a8ea1cdd36db0a35e88328d625289b28db621460aa451889505824de23273850e18ae71a297c1d2628c6a9472728f0755b8c9e92238e6a6284eb849b9aa2ee7a9b8b86319335838908e73729343123353149b9792336cacb5497b8ca69c638e8eab4de4ecb10e5991f41d8a23f37272a0c1e6a20e6b47c8fa6ecb93b0c9788dcbd0e38e8e2ec9b1225da1c89c3c709571f9b86b091b4a7acb23615e6e4eacc65a6e5da8e9b8b8899ec74a1ca3a0c55a6e4ed3)
(k 7 12 0x3acb330cbb1465d8c12fd3c5d98649ca955cfc6085caed3650d1351cbc32546304a9599870f12a4e94a14b2f71883295d643d2f4d8b946c878c1a390f97b8d463054f1a31f27247dd73f5592f4fc9b6591f147511469c8a374cd45da1e9b61860aac93aecc31c650d3b5c8d5a2c3c6d8b949d764749b599574f14a3a5366194326d462eca32a5672f14a5998655cfdce87))))))))
(br 142
(br 108
(br 99
(k 7 12 0x28ad1055b4a2ac12ea2fec628e36698b8d8c42c6cb8b4d224953560ce49aae24cc1ece44cd15756883ab4495cd5490fb7160d6492a56436aa5c4599ec44566562b44da1ea59ec84ad94f9594733e7a33cbf8382add446a4ec134e3f4111a4d5154884da87a55289b2950b31)
(k 8 17 0xbf39c738cb16abf31d7d7116a7512f61cec1f485a6d7e27d969914261b3c4c9222448e2c8faa1843922ad265a2264d319f5159891294994589f33c56a144f92567a642959ecb16261c1ce6624992148397f514845fd050229d072a29986d141329f5f89b16abf27c42a9d8649d1f50da61ccb567d4c4193624c92a8a9f5f8793054e28d6641c839d48394e28c83a0549d3b2a8720f5f25f3b618a1504a0a62ad33286c459eb927e618c34394727aa8c1c35cac43916cb22eb36794f1cf3f1268bcbca894a90b3d4f1b172a78a79f93e49432e7b3f2274f197476792b26ca7a9e4e1973d4c5138b93b21b4f18665cfd1710e4da565167b275f94114165d5c619454ceb228e8298c944f97e2fe8a86ce63eab))
(br 144
(k 8 16 0xa1214599c6d514e42c6c5099254a8c97a1e4bd6ac127233e5ecb152c48e751e92355923255fac8c12c4a3917384a1345138910a284b13c8a144de449d4243d824bd634922e50ae234d9f590a34397621d1b63b25c74319e7097568879352e11435a9aa62b048bac67243cbad9cc5384b11c6a1b486ab049cac46aa869243caf17eb1384d1236a1448e715e9b19e73acc4295aa72fd533d2866a88dd3c6592e2850f47678a1166a944454c6c6aa8c6aa36c1738609ec9eb2e2f130bf608549834763873986bf28a55a7e4e524c6aa2bf9788518e8da1cc32959f2b1615f95e4f9172b58e3249ab05ce3248da859e3145aab2c1344b123667a8467b265f31)
(br 84
(k 8 12 0x454a3da48ad5483cf483d148a9d64968a255457091508a6ad15a34918e5148a46e2a50cb36a883b1d2a2cca32fd4a1076385d2364ad12c45d60f61648d56255919f615c8b3b3cbc946c718f1f0b0dd52a33d6b3d708c72e43ea6a4298b0718e6a8af62cf44f9d61ad1b639a72518b0d60ce4839462b4a35f8ab23e57b1c83b9c3ea3656b3d925d51f19e8fc5431e0e33d5b4568831ccf0721445a8ca2ab5c223ed52c28526a47e4a6ada492a3f3928683c558341)
(br 90
(k 7 12 0x304cf2f24eeaa31eb37521a1c5222ad625244d97f0d244a4d8572264cc97136965a4cf4a1c1c93927b58b93ca7f1f14e3193f0d60ce42868fce5722e55923f1523f3960d0450c9b5c96228335608a1946b928686b04b19ccc4b0961ba9075068a0f3674fc83af3432f224d731f2e2a4cf42ca924acc672e1)
(br 96
(br 156
(k 8 12 0x8d63c6d98763324b328659b9c598e18f86da8c61ae51b15eab8393515e59d0dce87286739438393151ca3956afa790d41e5e2ccab112ad08346a8e3e41c9b23e4da8cad26a4dace1ec718e11aaf2b52623471558ab2bd322349351973435314dafcb08d313685ba92750c4cb4e4a50e2a0c6639f42fcfb252cd4347c55c366a2369362a9ca18bf18f432ce4a1e58b1b6b9316ab3563e18ac72ae624bd5f2ac75a661a9f)
(k 8 14 0x4349798a4bd079aaaa52c93cfcb29ab2f64d244b89b2aea72bc9f8b855cd5ce4bd1f1a74f6389ac949acbc86d5c9ad857f312ca1e6aa5c6b241d0d20e491a65910e79a492f565554cc44638e747cb3c9cd3928ea954a49b66a49dab412d25c9334beb225f6170834b1c518d555f12b93169a9aab09855cda49a8e2b0b244fe6ad39272ccb6c7d5631ebf59a0dd45f9756649ab846ab449acc46aa6b415c8810e3439b497e3471964719aa43d0a790e7368e7c6ae6922ac7928268ae6b26649ad044d5c62c5ab4964825434c518a7521e73a1465b8442b24a48ea6ab4533512224d499e666247e82625121474164961287514c9314bc8fd06b24ad1f2ae63cc69315))
(br 138
(k 7 14 0x35aaa50aec6a8cf7091a4da6aaf25ebab1c3ea8e8da6a2e479172af978cf2a2af9da8c67a764ed5e519752bd8e28487a7e4eef2c4a92d113b1e4bf578e15d946b928243d464ed76c971d0c4c94639ccf3468241c5db3dc31335228cb9a88b9ac8a331e932b0e1579a651ab234692344e1a0c7c5c8d333c7119e858d91b658912bcc92c463ae55a25f5125f1b1925cabd4731)
(k 8 16 0x11114a589c235486d65a27918a33d2768a643d92f36c9f5190d28692b455eb920e41c4ab3d4641dd64953557b246a9c234e8228469976e142d14b89a29a8c5136d1324e1c38d143576164d1758c95186ab45654d46290d758d522d47a51e851a94d51aa51b24b118b11384aa164629730d24a6a865b2b4464a571a264a32c45cd9464cd463a544d972d5368d138468c6c86aec65b4e8a264d13849aaec86bac68a3e2c61aa3122588d543592709544c9222e69228c912666a3452a18651ae64a5f468a6daa6d0fe71ad2998c9758ad255113858e47c688e49a8736d1c2689ec68a4aa751863b45a77515a4c9d63457669d14f21644ab14991074c52a35531a4b241a4915693162b850b39)))))))
(br 144
(br 82
(k 8 16 0x14598ce428b310cb796594f26d0a26d467913a568c742a24878751641655e859c85927451a1512d117643cb53489f20cad13e714c4f234cb544ac45dab2136ad21467a3f790d5a7d64f221512a113b32d7e27ca7276bf5d8552b55e32d4643c2fcf2bb17e65912af4287b0832a9c44f85f4ed7e539e44da56a1106895a895b2cb30a34fa1ebf24e8794e57aed3ae907f5d92b3a88f8793e26c4d94e8523c95a8f1626d3113e89d09253a4356c32ee4a8da1426cb363ab463a8c6789f15b2763b2ebe31c75186659369f17151d3b63ab6ea1fd0f136518bb65b1c56a9c8fa6e9f20855b9ceb17651b3ccb418ab27666d921e2bc63a7c6798e3ca164a104d110a5dcf52b13e9b6a84fb4c57976e72824bd41a2afdd22fc8fa2d4633c47ce48328e73cae36a9)
(br 87
(br 152
(k 7 14 0x6d427535569a46293a7908d9a9254d44fde4f213e5927aa69c27913e8a96a699c8618d285272a3a349c93eb5ac8a1c9515a4b04428ad4ab44478d22759639d0638d3eb11864f96226b69349892b69251c92996bb1969faca84a694d51d062f5764555a31c794fba460936544f226c42a84ad828856283eb1c5f9b66a32c4db1cab8a88bc94939370523651cd53ac9)
(br 172
(k 8 13 0x10f27d4749c39d276485d25f7b32cd4d3d764cd2f4f8a7d0e1e1ce87b04d122ea92c67325147a186ab9e7638464e357929f47978a1a1455a3c3db5464942a313e64b2e4f0d2ce39e9e8794333e8e5353350cbcd0465cd64e54e2f1329a9c94108d63b048f9289f23e5e32471a7ca3a0d9651d39344a3a849398ec9518c751c55c9c9aa1dab1f13960975889392ed964453932e1a4bd172bf414ee4a3243d91ec1176cb8297f4bcb0b2cb0b566b37)
(br 112
(k 7 11 0x18525e87a4f0d28e878a39768797a4e535d213f2786d0cb6882e1456dd464db682505392d647c9e9a1e51b3a4cb1c64eab66b1f22ab6888dd4b6c150da48c93ac47c3d27a89055b6822b4e99acdc164759c89518675a38614d4b5569773d)
(br 62
(k 8 14 0x10f22f252724bc7bbb8c9b6cdc4193ea3c7c5c5a18a8c98293950511928e94e66a2737520a8891fa0c9499a734d19335d49b532497996545d37325e9aa5d0546eda43ca932487992e9c0d3c4698a4bc6594e5fcdd250cb9ac7ec6c31713c8754489f43dd23051b549414d4cb64c4c348a92c89bc5ca198a54cbd7617ea7b9c8d9d31741847cdd130aae9878a72fcc764cec9c9415464a829915466a2a66389771c94a4a9b0d14192cdca096ba6c7f525cc55c35512874d1d335ca8a4aed0f13a9f13e62a6b3910d65b26db27)
(br 52
(k 8 15 0x21492a3e869d2649428d28258b4c49a2e6990d7591789a6c8fa92a099ba68e331e7b2722a4a94d4bd0a8d88d1ec9da164aa91923d9961ecc746dd3350ada789d9d88f589434f5355094d4d59241441b5492a3c6a9ed538113e5e89326a82a35824148546d5232ccf509624dd92234bf618e334c74a6e8d4d45866ea99d88f13e648e9c2a1474a545693e50ad5054d64e2b49ba4ec129aa12c460aa465b26276d11a4ed5229ad5508c1589d21aaa11aa74c3e8e2373b2770f26a93d1d06234929aaa913ab128461ba57626ec124ee94f92526ae929ad546d9395)
(k 8 14 0x8926a53692235d30f16a7488d4489568a0c759629f26a9b8b0d0e765264ec92a213e791667223515a48c75249f44889186794e473a0c4ac3dd252456ce5a24dd6232c7323ec72ac62c3474a6a9d6489c9d264cd4250a21d4e927ec61d6721d593751353c8ad7496222542b51372a4f24a97144c54899d2455359b8e98fa745a27b8918a9ace428d2444a92a10b23cb444de82a691f9794d4bd8247e36a918e506ea4e49f5a93b8a9616288d9aba49b9439aa0a2362a4d53ac920db4ba9d28a91347d3a0953cb44a6912e9115899394d69e43676c92a8b4a842555a283396aaa473a1a4d63ec914356e7643cc9a7ba48381))))))
(br 137
(k 8 12 0xd323c8fb2c6d9256189ed1c439873b47c3c6090f4ad0e20ca330cfe1670f47b9c5154193aae50e6e3accb38cd330e8e34c61a6f470d5a3cd61e156c128c88acdce3ac0d4f6d3176608874eb2e2e9f0a993a2e47ce715b1739895c9c88ab3476196750c326831f39c569ab272c2a1a7a2d6f34743b3c49e4a4de86ab8c1354a324ecb9a88f50c9f1967d19647a1c4fa6e2e3054328c8bab6761a4d913e959e622bf)
(br 77
(br 147
(k 7 14 0x2fe7f0be3fd3cd69772f145568ea8f176618c936d8e42cdb30d2f0f2869e8754792521e5dcf4a7cc52f171aa4dcfe28e1e494e9192e39791ee719243552928ea22ca9738d353d2b4de1e494d38ba7c3a93d26e9ee5486a6f6d139929f49bd644bd7745af885aec44a7ca928e0a22d7a1ab258b88f55afc2acbe1ecfe5f9230f71787865b046322e79196bb4f98b13fad18271aec86b465ea7)
(k 8 12 0x183471a254cbc519923565ee71ce97afc6498a15ad9a88c94e943458a760c3c9ca5e18b2f9287932e7b1713e1b74f1fc74a7c4fa3e8e38c2d51e759792f18e5393f3712f3d8b897b8c4fc3463cac8a95b3787b849592f23e6e5668e27d7e494accacac91ea3cde1e46c87d1495d65cec30ea47a4a11f5950e8e2b49f9b88f4bc8d91e3265e9724a2f8fe97a9c34cd22d4c13c8c7649d29f8b91b28c8f1169f739231a62c597170ea82cbd7f31))
(br 112
(k 8 13 0x107472fe7f0cba38ff4f12a4b9664e56a1d53b1f26e9c8c510ea92d68e8f0bb4e92b548bb51cbc5992f3a5522ed3a1d49baec65ab52f170934e9464b93925f4347c5898e699873747c3c32e2e3248712e4f938e945cfe50c4e71ea390f2727a9bc5d1e4dd2b44539176e9878b1aed2b32486a872731663945a498b0f2622ee6f179793532c41ba469cbc5aab63ea721a314a3958e34c451dc7434ae5e1ed1117acb1768f9b8cb31432a3ca188986a564ae6ea79384d08363dac793262f9c645b2c2f8a924916e92d65a952ad0a61989d2a4ad249c636cea30d168f8f94725f0d1829cc7c749472b1c62ed1f37878892a71f272e91a6a789d56cc453d965dcde2e9f2362750a2548325697a72a7272b35182cce4bb20c4ea7d1e224bb65882a8b4923739324891c695aa55acf)
(br 97
(k 8 13 0x49cb52749f39ca38ada8a4e62c3c73a1e2859f2b11a1cd4628d0f4b99e09d51a24ad4ad3e2b44aeb2a3079519d649a7ccf358ad33ca6c3c2aceb4495a9f47c7c558d967b2c26b1f11b2f6399e235ce55c9d23e1eb3192988c13488f28f1f21e9ca8ad121f611969c88f9ba2451caeb22229bc3c9f47dd628c4293e304ea893e90f5149ec7d26a71925884fa144fa4ecb3a49ca3db23a48f6992f39c649ab275188f13ee92c56abf)
(br 117
(k 8 14 0x92946c915a51b44478ad42946d915624c46b1d0e0ad43a34a35f93918ead15251c3d1e154691566ac7c63c352b24e63cc53e5248913f2713ea921f353154ec117e659a22b5b22f4cb508a2ab5922b4649b69f28c63b2c6c952a713b4bd5a51afeea24c54a3c47afc98a4a95aa6869aa9f10e4353e49a9d8213e1ac8f56b1c8fb6c63a22a718ecb2a697a6ebfc39e45d9ce4ac59c7d8e49443a1497ab443c44cb28d7e31c9b9670f0f643926ad4786912593d248924ed90e7a1a3e47e62c925655a62b123e5f8d547aa53e18263c94cb2571153a741c659c3d1f5390f478ab47cdb26e8739d7e304c90ab93afccb4fa2c4dc874793e3548f73892c3ca1c9d4e304d113156a5687b64569824ddb2689e49b95a65b257f51)
(k 8 13 0xcb13e5a952c71359ba74a6a6ae327aa18db8f8b59591f4e8752544ae15357195f39ca1b6e6e29d2b47d576d0bda189f5f8c96a8bf26ee92148f17ed53485fcdd1f4aedb950bfa08c7a4aa24e60a47e6a18f412574d26f0514735d48ab255054d6da4ad3717f35ca9f4bc9b52568695a3e50d2bbe94f4ac479965d5471f6392b54451c7daa57ce7272db9bd6427c71dd4f22b4cb458c923c5f976a1a3e9ba56ad152d513e6d8c6afdcee94e841b24a3b66a24953917e6dba450b55a745))))))))
(br 136
(br 90
(br 156
(k 7 14 0x53c48a6245ece4c4af3aa1e4bc525734f25759afa6c5285fae4a7d644da9473a461a244b9295599b8b2d56562f35d17e4dd949bed55598c9c9584aa444fb04b1988912c54a4ac5f6635d2bf0d276a3d257343091989311230d5264e9db4ca1a7a9b83493295d488bd757218e67d74bd2566250c41dd555a4b84304912661ab8885a48832452ac5)
(k 8 13 0xa49495368e4dd2f55493d345cd053e4eca3c9d334194d24e5cd24a4d065775132709d2624c4d7d435c8afcbd33ac8e749c93b32b913e5f9ce93ba495ae24cf6a39f2a286a7df6cb599899120f7927670a62e92564c52763d669a2fc74b32b91d24bd275cd668221a6ac9c86bad3b2bea18e9434ab93ae49390dc6d649592b30959cc982e119e5f8b9b2aab31a4d74b885724f3319e83ae943b2927aa93149e9a26caed0cd39e9272e45cb3e82d90cf2fcafa18cf7091739d361e5a63a44e9728dcac85cc470a6337aa84dae461d64a19a731a48e74de8315))
(br 156
(br 108
(k 6 9 0x30c73d4caab1c2e6da8dcac4d9a62c495b291b52aab3114a7597534d8620b5d5ccf44c94a4c57a2b2c34aae3371724c8c3ba8b9246ab0d)
(br 72
(k 7 12 0x4a94a79264939d624f2b18f07b6aaa3ae7a5917a628a51324186883db462cf4bd1d65298a95434b3a915d12b371c33d4365e31cc34ee361654312b3718b0d93de4b89554557a2eceb21b3b20ec35298a711058692a2f5552c482ab44697a4ab147212aad2f4a19a6a52c8ad454b118ea53ccc46a915554d5369314f505ae8af05557d54c55e8c718f553561ab9)
(k 8 17 0x2bc354aaad2b6bd11e29ca510e82a7c9b5d9052b250ecaaa8e382d746d13652dd58e4cd0526e99dd46a90d479b55e1fc6d87f14ebc739377b1c661d1d46b91862aa755c85cdd57a18ecb2627b28d4ae118e5795a5e9a55d54a991864c4d38287d2568745d3b6a94ab12864d89b4a879709074dc98abcc715e3ca8d724dd324dd3134ca358c54938d35288714669a949230cbd3c8d12f463a944a8d2c5708bd314639a6a54ca1421cc61d5c21ed36554d324e699e55a5b4d331453b842c94e21d3e3915a66575454c53569236aba26e1a6911e5b536709e50a2bcbf18f0d1a2ae8da86944314da8690d288e4ba86b1889fae88736a1a6908a3686d578d551a1a794693158843a145790e51ae4709362f546793e8eb0d193d644298a7d26ed4885a4b843aa2a4693662ae532c1)))
(br 108
(br 152
(k 7 11 0x9129ca7d1c52cac93d54939369f17e488cf29e565953e5c6ab8b29e4be5655d3eaae846789b4f93f17ac724ea733cc6a7f1663515d0904a78b1d0cd38b94b33e8e39cd39f8ab17b25254a55564e8324e2871560a7e33d3b33)
(k 8 15 0x2d3272174f27ea1c4c43cbb689756661a4ad155ed64af9a76113b95a6e2749924e81186d122a69af64b551a655ca74dc75cbc56972aac9d7e226bf2ec928ea4f8755995540ae42ae56c37393f50d2b24f37878e72ec9b92343a76c3186afb2e0e15a95c4c898fea1ae53b156495732767d445d93e29ebb30c938c395aadce63455a6f2b173555f92b58c95c9cc326f3b6391350c2fd2b3191b3fc9c56b4d9f4122e31c8321a8f32c63c1c2f58e55a6e4e21f2b21f372a24fc1d874d29e759993a45cd7d1a4bd2517597db4899d75f4d93324b81a185fb0da633c87a0ec320eeb1ce67ae6a33d))
(br 138
(k 8 12 0x584eb2be58cbda1a775920e92848a86d2385d24952bac892abc95bad3238c75987072bca1a76bf276cf5cd444cc6790b95d65722bd439d873cadd62db592a73b61d242f5c2af857c1c63ba6868da464fd4f2873b92875ae45cba54918e71d66562933b2bf4f2f2b4b866f551d65794f41c99d0c9dcdd734115e588d339ccf2fc7397f793c8e318e912ba57b048b99ea12c6b22849bac6923849b18e4dab457ac5d222e9594ba3b1caf0c1469374fe864dafca1b3d7331)
(br 96
(br 174
(k 7 10 0x49ce117f3112f9e92fa0893b57324f531bcae434a9b691338994197a622e5755950595d6470ab224f59a8959a6a64939179892b3a8c74c44fdd5854289b27693ae493ac76d287596a90748d2b4c6ab49)
(k 8 13 0x10b31431a84b898a2e9aa5ea447d0d59398a495026456531b41c2840cc75a2fd415554d869a44146db286daa98308d989542be62555366d32a3e97b2f6b285929a5a69e44690a236ca31d8a6a90daa9551c26d1c38d2488534cc52c8619b446ada853cd2458d0fac90daa885316924958d20a85a6a648b97f12f5c66f49535414f927314d338492a7c93a0eaa4bd3725f3d24f4d18f41a398926493adb4927669e9231e82a6d6657751c2579654952218d422bcfa49d3a2f440955d286aa44daba90b790da42a84f210e7d107aab843553b6d18a494aa30cfa590aaba9e69210475ad25924b7925e87b8418d5e3161e5f9f493925c2ae25ccda5ed6532594c524b852da46c3dc291492a7a5cd5551d1bc29b49e849ef32521ec5d696d55565e0a0492aea49d63b292baad245fc357351))
(k 8 14 0x125414579a6a52f486b14439ce6590751897a4ec336ccb5792743da6e91aa389055086d25ecb24a6ab0ccfbc855286d22bcd5749e45797a49ccf69a6423d0f6a98a3a88f678c351873b55d611ed5314cf1b65924ebd4355eb916d26e0e2edd24ecc386a462ec59b0ca3bae562e45db86663a4e10d242d94bedd4b6b54868f35593927524e928e44e66244b193d669a1645fba4aab0251f3248ae6822ec5c9d22452a5e50b651c25c9d2a524ea4d566234c57b2c57a84898ad699965fba4428e1509d212b6d1f56349095495225891b708cf32c9bb0ce119e61a84b1ac8cf2c6922bccb2fdd2791275792b29495a8caf5f927698af67a64869256183ad7492aab492be9dc357e1c4af67ae6a29d))))))
(br 138
(br 152
(k 8 14 0x304e126ed31d669a9c719961972f4d8cb244eb0fe9b538d313a1e536cb4fc5c5689b7492f344c929ea1936e94e8619372f1d28f53d1f8d8d12d5a624d4f3166dcbc74a928f1b64185f4da7d82c729e7593627260a348da6eda0fae9186c19a8e925ea3122c1a8b9c4bd924e56236c833a449956c11564faa28f13ea35c8c92e6262d4a34d451a344bb4d862f4c939c6c99660cdc659a7174dafc525d26492f1968dc5d3636c9f26ec718274c7c9b9b653d9717708790835ab84a116ab16985c9936911eeb28c648fee71cebfa8874cdca751cbf31c58596638b0cddb632d7f17a1863ab4649729dba44198e51b066aaf0ad4d5221fda228641aa2ad25e8f5c851a443fabd9223ccb29e9ca8dc2cf)
(br 160
(k 8 15 0x9fc7c9b29e2be3e4be0e58e6f5f2b286cd48fa8e47d9e9dd0c9a95f512723af5244f022bcc712e639b4a38a3a8a74678faa95c841ea233e864da16b918e891d64ed9ea9488b933c5f99ea9a2b44bab022fcab4eaa241c56b1ccf5c8bb39c73afc51552cf8992f16750d9f1319eb99d8aac1cbf47d860d548d7c9b8632f8eb351225cd4449a762e59f4357b244eda93e8af30c4db252244d354eeb241caf25e8fd645fcec9bb8c9ab0ca3ab29db1d72c10731f492a459e1231324b455658634e765d5d641d3723ec724a2355acf5cb64a3a8623ccb29ec19b9430cb3065f3757847ce45c8b3abed22bd1a57c9751cbcaaa7333272a1cd60e46d2f272aac1c53e724de8e59d924e6aaaf2722e5824e51e9f8f85865f132731f2f2b1a8f071929c985a3d0d9ee1)
(br 168
(k 7 11 0x89cbc2065f691959793b3ad224be8a99226a290733d022bd322bd62b92574919e4ed464bce72fdd64dd4357935a4b244c8e3a196160871a9f2f578c319660cbca3983358392f41d434ad9ee125e305ce4d49a946c3838bb5f8488cb4acbc7092251cd55ee91355c897d658643c6095f0720ecf70883aec61a8cd32be764bcbf39c5f962649c2bb17264a4462e6e92abdd739)
(br 164
(k 7 10 0x19c85b4449a76c11d24ceb226ec19db6c68b8c68b3c60a6c5d4796c97524a85a869d1766597e79688b8dd4a194258a745f9e592eb0e94e4d357c6099335a7857e2ed1142c975874a8441e6aa1b049bac676af15f91a16284c19a8b175869942e9324d1a28e923e54e8ec120ea3ac6b24ac74cd4d342e76c3)
(br 172
(k 8 12 0x13f1833525e60d544ee1a4bd7a54c942f8b930f2639d4241e7620f1325669b0e8a1432f45c63cee4a2772f287331872baaba4b19b2b88c71e44390764abc64573632c33f4891f28e36e6ab915f3b23e69b0d8208f86b0c86abc5195eb958ce4a1883b254650db14c93f32ec231da920f932853b7489d1f483d94bd60895d9454965a193595d846092bb28e942db67223e8f4e497a3ee918ecb41e8a2eac717554d0c64982618c728d7aa3c1ca3c4cba9824ca7e9cc7c8f8bd83ccc52d8e83caeaae1)
(br 156
(k 8 13 0xc14d51b25ee32c2cf19e26ebe698d1978e750cd3a3a0a585072c66aaf16110edb26ae32c2cf8d9612d6c7450a9688afb445595251ac6ea4bca193748ae447d22c921a64ac55eeb1a1c89a214754b1ce3609627589141c83b04a1ac55f3b256b196d3051a58d3b3066a58d362fda6c328ab68bd346aa51ccb8d822992af19f75306661f4e99a8a7e747494fd4db4a2a6a91de468d563e0bbb9b1c63aa68f155bbac623e9e2cb1748edaaf15e51d4b54e2e919718fa9c2e72f548cb8ba7e6e1b6570f4b0dd5054ec99a3f47067c1ef25d6c335a192f41c83a9c6a65e9f13251b3e56e1)
(k 7 11 0x2e4285a9898a9324a17089babe773511f41e36b190f69d1450a8a4bcb970d54b89074ad3228ca925e99d493f44ef250c51d1ed22cc8f26e95c6ccb16397c1e8a53ca9d0c5171307287131a197cdd2319683ccc97caeaa58d1320f4f1c3a9196a108f9b8a725ec787a0e5fd145dd632ef2b7098643e2638571a2d55d361)))))))
(br 146
(br 156
(br 157
(k 6 9 0x14f127438a347c1c4191747a9ec729e39e7ea7107758c126446aa5726194abf2bea78e39f90d38e4e31b438b8aab0527314a983abc28d2246c6dae552cf)
(br 154
(k 7 11 0x1f4aca446d9625d6a21b6825448fdd482d869e5451f182551b6549b447d8375acae499a3e172912a473956c1a78911568bb045caa64eaf0a3489052ac991f4dea44999ce55a2f59608ab54d922adb2eb146589d2244f2172eb21e2ae3f59608bd2c5b2c3)
(k 8 13 0x1272e56319260cc4638e93066264498b046cd4447ac64eb19891cf715869f5318254ac6244a4ae69f5f152585722f4a96c9276489912257af4a8dc49baa5835923e364b91a6a5a28a8cdd1f9893717e9bd4455b14a975c8c6098e31dd2648d1588c12a5611a25e8d12c2a936d657231cd90d368a968a28a48ab2d1172c1891686cac1182a49a2b1938c12c4a498ab9286a49a6af17a68a943c89f60a6e622bc9eb045c8c1bdaa4a79972707960b15d71724e5188741493a8d7237aa3649620e2491a689146e9146c94288fc9c939a4939f46897a57e3f5923ecc8ab68a1ab9608619d7752154515667b45b228b5f18eafaac9b8af31e3e306b983b6d2324e4fd5f23f2750d7257b3d5341)))
(br 168
(br 108
(k 7 12 0x2172b22652acc4da56c3166af92f4daec918c393a9ca994386a8a44c649336154e5e2acc31d6b99b9494dd53293451864fc364e5552b44e7ebf21613ebf25eb3758b327c9ba14afa3d8627c47b0da70f0e21f5025169268a465568230e9b0728a1732f2f34189a624bccd8fa95d064e54cb9a192730d319a913514b9227313889749da6cf)
(k 8 15 0x10541c44d5e991864bd5e791768592f57ae433d464bd5e41caba0b2448d722bd93311055792769ba44ca8a34467d15921c4d325e9174a143e893a654916540ae4978b24bd325cd65a224e9117e7d24f592e5d22447d163ce836aeecab9a092f324a4992e7102674ea52556bf98b0439d5f5c94d4bca2a5e48d32588af33e82b92821865ca1cc4a64a2d7ccf97907a6d6491a17496892f5342ca9b591d6938eb3ea8b4928a5c89157d05922b241592bf25eaf1a2cf988bf3045cb6c5264e97b2c25f0f93b4dd29d))
(br 162
(k 7 11 0x2f52b60469923610f254a8465ac48ba5e5db4430d81508c358ac24ed272f62b762b0ae493b0da2284b112f42b4461a5f6164d24a98a997a7631d81a68245a650e4487dc581ac92730e92e918e2ecbf5499919ebb19e5fd8c67cac6397f556c873c2c63c9c5d98f5f6492b24e52afcc774d047398e2c5a612341a662b54abd345496c8bd34463b24e9428b129267ae485b2493ba53b31)
(br 108
(k 8 14 0x2279126ba11878126a9b9354ae96266c642d351a231e6a9d99991344b11c1608f4a18b1b4782c890fd0e9414b632eda2508c760a16d24ed3326633ec7a52c699a770230d631d6c929699cac85d56eb5918e2b2c11327d758e725f274d9272c5813035924e589f5866343a8abe0b043aa844eac42acead1186c6d85734917e6497b9597baa861c1ec64fd070aac9312ce9991e8c741d0b63b489f32467a7b2b2aeacd56ea4ac73841e8a4461976a52ae7591f618ad67ae71a29f631cf8d5570341176b0959526c653595aa8914d4ca8f42af5426ec664a145866ba5b485718749c6873ac48be8473d070331)
(k 8 16 0x5fa7c40ab48d902bb26a5fd549a86d4087397e6d18a50e96e245d352f5625c50a791221b5a513e853c93534d6482b1a5f475cd50d348bb556b2b908d9a93fb8a1aea935deb1a26d0ac906931a7d6484fc2cc92c663491a193a7653d274893b44dbd24fa93e8652fc45d234f22e9b98863986815c9712f4b897ba517a9bef46395685acba457e0e6a4856493531c85afca4c1ec647ce7b894342cd3c6d0418ec95552bac89f1274ff2a7075249eb2c915ad1a49692c647eaa95ae442ec759a0dd48994244d27698a7a4e9163842b2692244aca0ebb10aad1275dba4214fa33d22acb26821d7753444089f18e5cda6b2e91d61c7635c9634aeb216441d767d0bf5d90556ae559b4d0582a9)))))
(br 152
(k 8 11 0xe9324978a774a4431d5a33d962fdd29d0e9488bf15b274ed447495a2f4c9428c92b52231caf33c5ea1464a464739068b9cabafe2654c48b1c6897eb98f957136abb1cabae4b1d862e15f2726e5fc8ea249cbf156cc88f31ee226d7b179cb04a495e89a462743cb44b13245fb659631ca733c5cabc6cb2c6ca14589b28f8d867a744beca4be6ad92d44164e95ce54627cc307d4e64eaf24eb4b1c829569dafd830d)
(br 130
(br 156
(k 7 10 0x3845c8c75193b2e58239d331cf5b86cac56e7a33cc795a6e58c29d22c154448945d0aa2b186c9c4ce8653d3318f279e8b917254b04b11828788f32d5e31ccb538c14fb866f170b32fc70b2d5b9e90f33e563049f1c297a7ea71d660afcc58a993abe6f2317238cc4d3e7a959452e52728f4f9b91731c49d8f37578c126e8f24e9b73861b0493d3ca1ced4e3849ed0c70cad9f1b)
(k 8 13 0x304ea9125e8bf5493b6ccd463a365c8e149d5230db33d23e938bb24ec748d14264b4b04d99a93b3667a46ccb0e163ba68b610ae952e922e32e3ed99e8bab0447ebab48c154ba44dd61608c3585d244ca165b666a1cf2b1c32714263c7c939d231dc2cba2d64878993a43a64ec12a644d8b57d335d92748b667a43cc110d39d22e925e8db666a29cd1324eb132d324e5f91367b668b5125e47c61cf5b24f51f365523848f9a2ad21e8f1a62ecc956d0c91a568fba495a3ecba2d24639c24888918e31e8aa8ba53a46d2721b2f23ee923e93b444ae3623cad6891f74d155225667c4c65c9ca3c7c618bb51d9e4f53763c6db251c9b972db30c99a4e95a36e70acc7eea47ebab4b1c5662644d1f5cafc49e368f893c7eeaa8abd8341))
(br 156
(k 8 13 0x564b99b253c519b74728b3b1b74d688d1244d9a894726a64a44a92d4d9589a117e36d3627d5e27d876d25e7d09b6d8c3578b53553e53a4463932b960c9c558db48907305862acaf2e668b0ccfa6861b44b19792719e29f82d11a25295961dc68e0a960bac51d5f4f516831f1565458631ce733e9a30ce733e822e4c1978cf30c5fd46772b122609b23156a1aaa8d1c5c987351a252d364e28ea099eaf2e69e136c328ea0ae474a968a39ca18c360992af282b9296771b)
(k 8 13 0x49cab44ca936454b02b8d146c9834d1d25c5b241c93952e91d61d31f6199193b669a5350726a9590b658c72ec47aa65ee11c231cc3132b9958c331e3e29a58e445db864ee9a2d644bed241dd26c95d3669a0992a65ee110f7090761ba68b6120e4c899565a241dd23ad276c867a7483b0441d22e924e5cb666a41cd11ce5f9a6e917e3a63644d962fe0ed9a2d44838e730dd231dc238545648c14ec34dc3452ea21ee1a2c8e5e155baa8a9d2a44f906c113e306bab4aa22768ae92c6c88955887d60955a8b647489f1873535582c99392f296b4b0470ba455986d91c2c98fd24b28e9aa8c32e56a3a470c6ed219ea93124299ee10d34e8c32e56a276c754ba474996c9a284eba4c4ae6a22e5491d6bf2366a91b9ada483d458341))))))))))
(br 131
(br 108
(br 101
(k 8 14 0x9d1624e9034524e30b279da472946c49e529b9274568b5d13a4565242e6e48e8b491d64885798f1e2bc91bd8af246ce19f5112f333ad1b409374bd154e4619d7334f8cf1624c9264f15e5398c619d69f4a8236773919f1b45c345fa4e5b88d5392f4b91b49d022dccf45861cdc67a730d46d2a2049992f9cc3419d87372668aca53f2b1135b8a2a0d0e46d2625d022bf1b435162750d4a82fdd6c31d640a0c9329a4cccd3f3f1164f8eb44c4fcce3258489d7cb746a17170afc9d22265361a2910fa998e92722e8d2dd5e13e9198ca31cc8ca4d4ac7)
(br 99
(br 133
(k 7 12 0x23b2d29a4ed1d96c4448e4e49d3b5165a4b555999634b6ba4149da8c9322ea630e7e4cd3b95d042edae61a2a25ec13464e49ca0c754596d2450546476a6295864753f8a905496662be9db0ca5abf63147834ce5b59)
(k 8 14 0xaf1a31d2773323b2d15e5059e4f9413dc9c5f981444f25165a9f9432dc4da3a9395893a83632227922c5064f2d91927234469231d21e2465a9fa9676bb272baa2a9689f8ec7d22260d64aecb64e4555f1823ec9d1a4349d5b8a512e5d89541c9c52a6f190f69badc3c9062752e2566e9b999630ce57a67192c296d7ca0c9e464e411dec87db487911455368d0a335c9c295a25861a44561aeade5616d3721e4f2925d222791364fba48a8f35911549cb6436be91a8c88a3249d3b96a544eeba4b57a4652b3da1b0c5c94e5289d3a53d13a95618c32730d17a409055492b5321f2b4d94d246499276196f6714b5789cd0d9e33e3e47d4c8fcad471b))
(br 103
(k 8 13 0x49d0d149346ce3451650e2e2a268945a4c9c68ce4a2cb646575451ae57c346895f4928657c5e6649cb913e526c6792468b09f93d445ccb656bb0939590d2948ecad465b5272a30d26e8ecad371b1765085194196d748d927535e9198b88da8c87a369326e5713272999459391523451c9eba46527a994521e93d74a1a4f535e89d49c8d24e4daf6924a433aa32711a4464f3b24f231424e881a893733081a8c6e1a46d0f21e4e4e35113e4590d51a6c94a728a9378da343394e51c9e56c3)
(br 107
(k 8 13 0x133252b099c792532d21e8b272619199290f4e6220f2eb94d4c5f9721029322a8d5d8612c45d952815ed245d913498b5618b714fa0aec935485ea0c9330d3f3f133a48a2a2ac0d24d0b0339588c334339489274cc9d97b398886197a5aa042ee727144488a46c2264a6ac48594661a7c9ca2c58a56a30d1461fc970fe935e92326c8aa4d5230d2321a934a84db0c5fa4c1fe824fe22166a2b742d16266730e68b0b775a4c50dd69b252a992691a8c9f92ec34fcac1cc834f95e458b744d0b4993346d1922248ac33913340d257717)
(br 97
(k 8 12 0x1332733b47420e66b715d3193f5bd0c519c494a3450e7228b518da470d21e4090f4592b2b2a64e54d9da2643442c6471a190f4daf4888a392a324a515ae91d28a9bc9d0ba492951d1da9939234719f9610eb5d28a94d2438947531294292d47eba4a55393a733f4f89121e8120a58a2c948b92860a51a7c31a724e527a68ea958689f25c4f946444e34312f0b5e8a325ca389f38d0c4353e4bc9c4b94e4153e8d21a45ade56eb)
(br 117
(k 8 16 0x9510d49a3c6892a971a247a2e23e7e8703d90c8698e864352b5193f4ad261cc9799a7c4a95228d7a2ecd113aa9161a48a3a0af6164fc44936458852ecc74311e4d86b1829b31ccc409438693994a8c87894c352bd2a0c86a564aea6734f852572a9af4589521e6a6d10ce444f245899a8c34f613ed12f427d2941cfd0ebf1425067e46cc10fb1127f415e8b11ec3f90d21d0c3d8873326617e568b9cc2f47fc592f5d91550a4c2e656a34f8b11ed3f08a5ccad1721688af516b72562f45f9cea617e9f13eb71ce5316e27e5673a193d45cc1a7c7b1a2874188d21d4626c4fadd26a71268d8b750c4a6868cb46a64a4bd11e5caa6922f492aa45ca7e7e2ec4eaa48d8b8992f51711a7b2dc99a529f1529489f99a4e1aaf)
(k 6 7 0x46cbf89a4c96a262dd0d8da8c89a369b22e54899ae6b24ce9e48c4e53eb9282a5a285caa45ca9676bb)))))))
(br 141
(br 96
(br 156
(k 7 9 0x2bc8f1ce3ae2e4eccb86a2c7098641448a8c8bcf5d6bd0c6456ce47696d127a589772c5c63ad1d73aa424cbb1ce95a8c2faad0e1c299112a95b8a32ec51b84c347b6c5c95a558af0feab7491d9e91d38470cee9632c49d953b828af13449956e926c9ac7546c7)
(k 8 18 0x36cc743473a2f1d28b2d23a57d1faa95331ef239d1dd48972ecbdc495f5562a5b4619d7a9176b1e242edb779ae9555765a4746d9cca2a1e6495a8ea248bb2ed236d452d2a2cd48ec5c8fcacca93d4aeda5c8bb2b68b5dd08cb48c39c4d0512e575465b62682f45a20d29f93b5cd74b1a568793d8e8e75d8692f55b451ce6897f399454491d65da7620ad9ada4bcd1435a7e24d1f5d70ca4b4a2a2f283a288d4f5531b6c347447a7ea7d74475b71523b2d9483faec9aa2a30e5aa2b1dd3612be6163a2f66a496a636d4b868a92e4b1c34aad4d358a85d04b9f6449fc4cbcac49aa57052a74b1ce63ba68a6b53d1ce63ba42c8ea489770532282c546396f0dae8c92c75d4ae5b41126a092d7494723b3f54c9fd74aacd6521264bca45ba2e56264b9869132bc791b6b922642a65a351))
(br 99
(br 160
(k 7 12 0x11d295054f4a32ba49d3b9cc64aea7e2d6c619f532335d4d6724f63a51656e11064993924e0a24c9aabd46b9272454a9a57755192b829632a7394ae96d112633d5f093a9a577551a7a1ac931269515ea3a5b24b2a8a26d3a415195493f2770d4a56a5765ae9)
(k 8 13 0x15d13a82d14b5257151614d552324d74962a27ee15856a29f3b2c35d2973596c649692d4d4afa3b8148915709818c93526a9dd148e8c319f1d48cb6c2e91ae4e8b92968a3a62a4f65a25c9d156e94f45a62aa3709352aa4f4a35493b3a56b5d27f151d254cb6c24b51568ca44c8a34157223ba174882986b93a4759868eb2702464e92e4b2b24475724ec4acd59291152518c32e59271b08bd1534aabb4d07b5acd45290a4889b54c148ba6a5855325152749472912653e762d495579971d14554f1e23ea9bc8bd23c9564a6f1570864dd461aa68e915557063251dbaa8c9d91aa9d2da339))
(br 90
(k 7 11 0x1154b5615045862ae129aa094743e6a5461a36d354351610f2d27abd21f35b39153aea63847097b5d5d5519fc644a9b64c8eb54873a5abb455d224d6115e8b21a6d0e248aa572214bd21f1d1865ec55c3391d239d415c8ad47dc22dce90febb3ad421fc5bb848b958bb8b8e914275b857a54d2b4fc2e5b68ea8489a2a9c93596d8467b855329)
(br 87
(k 7 11 0x8c89159e730d2264ece91d38f318913a5164e474b5ccbb3cd4949d2196919ccfd17226276a2434a917b351ced19c889cd65b0f2c24168254d190a3a9d062a17258af5172329ab4430da2951a26489a4d8d18ea6ea99c89526a12b538a8ab25672d1a8868a833545e5aeb)
(k 8 14 0x11516f4514636d3a36e5a284e12145b9af4518150ac2709a35d4555329135968d745464d75531920a3462a35c6ba3286d7468c555236cd1a2a5b412325c90d49942658db23e2a172d121f19488d196d443c9a22c4b91b643aac5ca9d222e5351230d14d24d1e53b444396e53af45b94f2b518c92f44796ea326c6b9925eaac41a9d5339312649724d52b152d1a089d2852b45cc910a4ea5ad11ce8e91326cb9475424fe824d55d26b2d1b715b08cf68aa65210a5f1566b20c9aa7ea713a9718689a3c878fe30e7ee71524351ea79155467ed725a15341869512a656284959ab3dd22a29d21a9a8b19fc547396239eba505618aaa453d5d6d9a243e6b2d8c834ab4a8a944892695a2e86ae4c92ba5152d74919488e328271ceec2a912635d2223e5a1fe2a39d52b119e58b4672bb)))))
(br 135
(br 99
(br 93
(k 6 8 0x4dca44dd249dc6426dd24b451ced7264d844989f2144da3a937489acee32911432bb2d4e57250d3b2772b2773f48c44a4a72454b9888b94465ad1)
(br 113
(k 7 11 0xac894b6d836922226c9ad2d5e36d824bcdb9fc5494a4e2d561a489d88d74444bdab7873c89138491e1d161aca522c67a6cb9d6d5e47461d4e7e36d4b60ce44464e49eb24fd438ea9f2d2ca29cd1a491f1b6c1949655267345)
(k 8 13 0x20a5692760ce49493b5d24e4da7695cb43d9364791f458c622d2b0798fd4c9d95367d8ce6524609231f33c5159f4b0d6234ae67cec5c9634dcad065152d25b615244593f39918e125a8895c465224e5831f518a2a734f29f3f23e97d2c8e94a474da245aa5767b3b13e14d3d5c94a385372b49b6ca2a2a47d82524709594b6f67b13a4158296a6e6636d391c28b18270a6e4658d594f488a936b2b28b14997a6e8622b29584a2a5b5930e1c5829fa5b391c29b8ad64d265615e6b24c3274a369aaa717249b6c9caba4e52d978c16da8cb0a730513a608c12728a87c5c98239df8d144482b04da6ad64a2cf676c3)))
(br 96
(br 113
(k 6 10 0x9489d4d946872528f2529712961932287672b29ccd4a191b4943b446da46708e14569248d2d9caa494a930d0d14b5459495343443cd6725152da495352622bd)
(k 8 14 0x125153aaca49fa6b5927f6123a9d92b4dd244a68e9aa924f62625f49a58e9366bfca6776923eb091d12292b86b254c49c7cbd153572a73b949234a49497561a4d14b2953256a596c409343eadf498882524a94d64949f54225d13136631327d42935264519763852f2949d4474a52a494544cb4ab22dd99131ad2b23acb2d12651a1a51ca7a4c49d9c49ac6a649d4528a8f918632c6764ec9351537436973909330c9dcd4578c32bd0b53949558891d4950da48b69944192661c345bcdc2d53eb924a68a1a8f9c94b24c94cac4ae229ca7c4f942415270d252d1a89495448989f4992761ca44998739a292952413f3594a92bb252852573996bac226a78db9da67691d65d987451772d9497b3836d27695d7ccfcd45cba6b24a4b910a8ab46a2296db4ae223ad4513e51ae459db68f9c8a32bc5caec9ca8646b0e92e7))
(br 90
(k 8 16 0x27c6a86dd34f24f4c2a118153449d9db6958d586d44628db4d53e95d8435d5a36ca5a2a5a1d7810e675937450e24fd2ba6ae51d508671d73f2768ecb6c2a926a4ed492929dcad351873f292bd15a499164fd3f514546297e36ece2f65f4594824db75109fa4953458eb84a28bf8a885584aea8450d444ad425eb5c4d8bba8b9e5235c94a76b0b6e5ae92cab0961a494d2447194d6dd865a132c0a449a97ae125aa4d86ba27642b6d3fa8c649d91da993da494f2a73bae9378a9234ee5a15d9da96db9f85ca93511c25cd752d29275a7c61a2c95958a123d154b57b1125633c9597a79c392936d16578c34ee7e15eb9126e1a88a910a7123a94b86c21894fae471b84e948848b6c952529f2f6222fc8f1b70d5153738d6339)
(br 87
(k 8 14 0x1434a45ea0c70a4ca49a2bb44c689c2e30c3a494b9a8c31a25e93bab935a5bac52d9ee3a98a4aec67b8ece176e30e19abacc34f8e79fc544a52514294cd5a238475b461a63c75d4d3f1870d1764d5d69f26a958a892a328e8b99ab4474c3523510b7a990d3190d27d462e5064a48f499330c73b5d8871ce9aaf448b148e97293b3dc61169bd0d334ed8623ad12533591ce4a38e35868627ce32a67e344a9177514e66a2f47197675b46932d)
(br 93
(br 69
(k 6 11 0xe711350ac248dd22063268aa4509a21432944519ae929496d23a68a9d21a5462239e32911b65889dc4ca8c8dd24ed23948db4ae2248c9db6c50b3da32d28636cc39d8db2a4e733e4739)
(k 8 14 0x2d3812469dce4509378894968c5413554a8652605d268d144acb134672292b11d2a18a8a13468b9913b216722e4ad172254b13690a312566d9a2798a9114d42e6232b2b30d10ad148d44a6ad62a48f9d9299194d12794c8ece29b131533b48eba2235d5e93b19267a3248e7294d9c48b025cab35d6885493f2917224448aa6c31909f5cce66a28c6baa4bd2c242b4692675111529bce5491d6a4b46572d2c21b49f0e2a932436d52a19492f24f3b48c9dc3454d24a893e2e52396cadd25863216f3b11a2852a4fcae2236c4399f2d252969294b6928ca1467a84a4a5b1168a748689d2a4bd4386325e95b0d134f9195b85f1928f499196cc96e0c5c96974c4ca29294651e5cd7e23d6e5152f3b2529ccadb62a491252a12c48ca7351273117391d5849eca4749631925b11222b0ce5ae2672929aab97b19187494e5c73f))
(k 8 14 0x9492b88949465391c345549474d468aa46284d689c3395185c9b52222aa4aa4a4d170e7926a5565227cc3326924d5294344ee528caa6d227729464b0d249dc449d88cb0e929aef494a2399ae94916f29a2a742fe327092968911464629c268a32a9ae999152a110ad110ab0b868a2c4a9d1ca3a147093bb0aa46b9869124e2465639c93ade66728b17e5ba926f48511e53a4454d7ea99c9114645f96ea915339ae8719a32925349a2cfc959a2344935189332449a2e72344c92528c992e71731122286a848ca22934e888a728cb0c68ae48cb1468b252351162688d1444f24289946468ca461c453a30cbd29d2226a95ae49ad849ab8d472d))))))
(br 138
(br 90
(k 8 13 0x28cdb0a36d8db6397ac1113b0aa4b18935c92d4a442e3b4914663ae58341292304998e86ba3edb1b6c75c89b2652311186518711fca8a232724e9728db635cbb30d8ee90c7266aa276bcadb5d183451d236e2355949852f51d1273517b451d294d56c2444b927e931b69fa6a9f256a2214b0aa682e117248863ae4d73f8c15b8e92e4bd4d82ce6421d3f351c661a544aaf5c23847958d2d1733f54ce4588389636d208a92c4d21268112741545724d4bd26a9fce5c2604af2c32d1c2b2ce4b195e4fd5258d044cd452319)
(br 99
(br 87
(k 6 9 0x13b2fca19272f26648c1449a54359a50d7794de722dc70a7eaa1ac958eb8c38e964be661ee76cb0839996ba18cf2f50d52460cd441cfe76c3)
(br 150
(k 6 9 0xfad1141938a338e3a912728e8935f9d242d3b4ad46b917250e4e59cc138e3a9b17254b5c609727493b2ad463452ac3)
(k 8 13 0xdb27685b8c8fa76c193b71a4c418d75d9d6475c64ee174313e958bd97b0caaa222e49db2448b468232692126c935e322e5d22ac64a72e113770cec70b5c4edb695ae4539471d0c94f99e57d1ec333dd42f93375a4e618eb30d5a2a4bf3a45ca2274dfd761865cb448fb844a9c341245922c2e13a451c6470953296b8e918668d24385b6748d751ca656504b0b8470ca4e913229dc22352311aaa74858c9aa873958db9c83867295b6d0b126bb5c849aa449ae471c9d22384b91c6918e92b444bb32dae384911a248c1453cbc4895ae911e5b98156a55873f14611f41b6c51b2eaa14685d6485d865636e7224d1111b395c8e142cb94893955488ae44fa57274d89f146c913e8fcac25b3a567075511a5bce586136db0e3a59aca9926bf13661ba48fa8e3ac1)))
(br 96
(k 8 13 0x24c39b85130e655c744789327e8a3f87330c5cc4c46c76ae23d22bb13e5f88344cff2713e1068524cbda291d3f84fc4c9330eae23d229723e27c8f2d8e15e85f23d26a32a25192b156972dea38e935578db61b9c5d8af21e9689841d4d4627e9728db628c51c35174082157656ca49dd2421d7656d045cce5520ff272ae48abc5791e6da8d7ae323a266a24bc999393f5844ba734526a95ca4bc9433714693c353e1fc44d5a9713e8ea8db6146e107f9493fa4c9d7acb)
(br 93
(br 159
(k 6 11 0x2f494aa4a8a222e4b13692744d7b3f9614dd22444b1d8489cdd29ab929a2b6c8895e43586e71a2a08a92e6329cb8c93a26cb)
(br 139
(k 5 6 0xb92bea10eb688eb2c593491726892d5892d48c448895e2e56339)
(br 149
(k 6 10 0x143acc4475868a4d726489354873aa475a7d43290db27ea2254e72a2dbac89d286c2e91053a53e5554335d7e126791d3513f86bdccb1d7d2d4dd9f491720cab9b19354eea22e65b39)
(k 8 13 0x196d119f4925f35146828cfae8e3a4871cd52a3a49cac458b4474962812561a27657cd458e770d1729da16285d671d25524bcd7162af5e98c21dd6718874e4cf32c57b8c4e3ace31a271ac2a9a494532ce315e5089c57a546797e3ace357aa66a39ccf28643152a3266a1a4ce30e75f99e3ad435798c658ee1a1fc8f28acf1a2af0fe5798c579623b5ed9c9699e4a5967194113b29446ba28eeba4894d7461d257a3ac65cce1a44d4326ea1dec9bd5d272c29ccce6a9f11e23d5a444854e96d4752a2869bc4447cec7594e5193b2d2761fe5e935c86d2549d222ad748934eca493a2e65b6113b526c64ea5b415492d25a9dba4a1ce49dc4454aa31948897a6f5f2ac5191f3b2f562db))))
(br 87
(k 7 13 0x464e150c952929caa4a3c345ba1abd1c2868ec8c952a189caa6924e49928c55af48ea54a3a76a99a93b51e1a6323a97a922e4e32a2d54a66a1a34786a7c51a5e23e324bc559fea21ac7d9aa864d4ad4f9354a8c92fd521d49f86886b8456cd5435ed4c9ca52a994b4ec4a9c333418d13252717)
(k 8 15 0x870c74718653d5461cad172330d13258955889c2db1454a57e4a5115c91917f114c8cb70840cd5174ad92524e12a711465629f15156893db551689c25fe322fe22951495891138732384a4ac492324a3aaad1b490d0bf68b245fa2625587471a26dd54d72232b4e8aaa56c31625c8b12e4da42dd46b97e2c5869d3390d13568d24275c329464619a25ec44f24d465aaad12530d1a288caea29719244549248d12e6d250c4d4749b9c8b90e264af45c94e6d33871973391731146468d2497a522e6569ae64f24945fca49dc3468cd4db25250cad3a186d125e9da5693186cb11ea1a89492e44f9733513238d3ebd17adb4ae5aa311e28c6bb6d7235562658a9a3c6aa1a9f619113245cb0e671c6794b57a910855f9416493b10abd2c4a1272a4b44f2a9))))))
(br 99
(br 147
(br 150
(k 7 12 0xb948c6d883474a1a7e522775d4d52b18650d3e4ed57c1277919c9234e491956c9a4b044f99e56539272b9296e933299b38919569130491a648c8835aae6ba50c41b0e7e50e57110914a57223b29548b3d8c91ce451c74a1cad8248d43749255649fd94d51d251cd5934112214617cfa634f861a7cab3582653e48a8c954589130caf47855a8c22d2cbf25506d1)
(br 162
(k 6 10 0x273993c9054a5165553a3a5499fb848e9d2556721969f4746d986ad94b049c8e13a60a3063a2753f94d0430e3e2dd964e50ad1)
(k 8 14 0x58cc9414659d31d25654d419291f8ed64a091d4aeb3111c2648e98689f4ae23490e91c3498894d1874152632b50eb4f94956529b19254a59215adb26e74b0eaa2175338c85a8c2ae3ec38e8a4b8494a92c10d560a0a54e534115ed154da46489b4ad55173411d295d3622245355060a344a594891384d78c9192528ca74792533f548911d3292924c8295c923115a8e13a50d0eb5fd3e58ccb418b7b0d5a64ca4bfa562e6831160d7474a3a17a6591932f32474a5ba9e471986af17a528bd4292248d6a8b28622d873f708a312ab50da4296a9920a528835aae49b8a52d4f24dc5edd452e651650cab9f8c357a46222f4414e14896a8b18641cfc61996afa08c333c4aa44a914a92a15a232c75a7c4d8b54c93edb13d41abe9186b2be6ec310638e6eb708a51905388d19baad8339)))
(br 150
(k 6 9 0x13a4891da0b246d84da5f39488dba0ae49591f9cb045e95635d7242d822728ed0d331125e9d9199a94b2ee164e686d1)
(k 8 13 0x1194a494b448ed049489d23b75b796947552c111d8cad4649196b91f4befeaa88395d748ca8250519232a9ae955475491838e911aada55d609194756b4b2964a97e4652917f5d549755a8a4c9482da488d7583331792d5c23251148911688b944488a145cad44651d708b5888a94dda279ba91129453b447092568a144f92641556912329292526a3a9baa470926a08992de22b59f8ccb844ab4468a145ca2291222a9ad5162e4d108e4195645e6e9120a5291d4147a2dd0536aa430ef22948a30e6e34529a688330d92852322ae225cad55e2570d18a8bca44ed2fbc92b50cb616c8b112a68ba766dc94a192f6ec8ac793b648c39bc758339266aa90d5265617f498e8c1476824748ea3ec19c89caaae15048ba564be3ac1948929e4bf4bda345)))
(br 150
(k 8 14 0x445612c460c2ca4a7343216af94561c9c5898249d29c2abab70b12459249d2923f395c92744d2960cd4889199aa5448a5288a7211ebb1569f29d022c48cc4d16324a14ac5c245762e5622453226aa1ae672204992865235494a84990d55da72b9888b923ad9ca443a3aa3d053960b6cc0893b065249d259c8912c4a28fac1a08b94a622bd0d750d72a48bd2c2c11aac9a097362d614de732b172474e3a4925a08e3217494a42e523419a8834bc89946bf2525c9295192941a7c2858651a3c51a16a79391d14a3063a51e4a71186134a14f94e47c9ca5a4eaec2ea25e54727f2926ea2d2471a6f39a185da54c0871495769d09f8e8d52e4955d9e42557685172408999ba4632d1)
(br 162
(k 8 11 0x4cd2b434a8c94afb4f1d25651c60d544cab32b868bea2c5eaa42f6b255692c1928c354c53aaec113e54d85512f3418eb848ba56306a230d495464a5645faa63ad10a4b8454a3ad145925476ea32c9aa4e8bc3454e8325276a1aaf1d60ce44957e2d4bb2f4c5508db4fe821aa5a93aa122741227515c8c8afd3d2ab2f28e9cd65c22fca12a451d7e24e9d5da15a250c2d9ce5fcbc39d3e6595dabc4ca1a565cef25cd1da49494aeab59256525522857b3d13e5ec158329)
(br 156
(br 90
(k 6 10 0x2fc9117248b0447db636d164d52a24cbb4f89322d5319122938bfa991e29c4ca9a9f22d721b72755c448b93e27d32215522fdc2264ab888db27d831d179585c24758222d115c95329)
(br 84
(k 7 12 0x2e436e4e8bca4689830d2963c9164ece357c64998b738e765cdb72521a628c51f448a963236c439b66b26a29106558fc4fa83472b64a4d1499290d578db45a6c73a7e4355ea4cdc2ad29928ab2a651c950a4352a5287324d8b1d)
(k 8 14 0x27cc915ad121a4f84ac6444c95a2af10d88919688bd7090d286e7a89114950d1ce8f13ee32566d9ceea3449557a8c8893218719588c52f5c24750d495a28b24e25e52b449db6c1d5729f196958c84391ed11969f1c655af64a1e4a3282a6c645e8a362a4a22cbd82ae61a2ed0d21ac31365caf62245c86abc869a2a721a9f8ea444ce2e57468abb6522f051c755888a99538bd54c517a4fcd652156a8b4455b6c4795e8fa929f2aa3eaf64a0999ab44db27e3a2e45fa0a52cdbdd96c5f90536cb62ac8b8f24a93a3f7913e7118b3786b045e88b24abd70891255925d495252a511f256896d13f1d2a7651b636cbd5bc94ac92227dc3053158285)))
(br 168
(k 8 13 0x4642864a97dfc92d1d55252a4a4b2b0bf3264a4be324951195d2c9f84cb6e2220cb5b0d136591150c9c889764ed29495a29a8cb35e1a2fe57331b6959324ad255c8c3315c22b25cc9456c75a215ed11571d648d132cdb1b664ea499e3486c7632912524a4d1369294e9294352bb7911ae8ab20c86b2c6d9a2a1939114ac92a56db2f2a4c349a8e75264ad1a5888a569f2b2d199b04172db93a665265649e1a27f118e88ec348eb6e3236e52b5)
(br 90
(k 6 10 0xb16b9358e9419389f2831d9f8d799c64a5a922df499394d99c4449e92c104d9c34926622444c117e70cfd33948a4c9c5f9116bcfe335d)
(k 8 12 0x11d50468c6458ac27092f47692a090535482a7441a3a8594cfc709a22938d459415267e2851f4ec9c70935949193c8b0c649aca53a4645fca67f3317e86a324449aa3e6bc64aca5f299f84f973494150d12f68c64aa8d14fca64e0d7134148ca54688b994afe661c2346333320a8cc9c8ca2c49d1f9493510b41346333f54d749faaa45d35ac895d66224ad1d23a49ea6496574b26a8291f6263b3f4ce8252cd14fc99aab1113f0da491d4f48edbc8ea92bb28e7091da0a92a922650486d26fe50529649292a63a2a729526ab272b24750da08a0c74c9556934b24a17749889534d65333b4832e4f4113e649179f91399ca49da825552ba58a1d25299f89f99c445fe0a4a54ba08d5a4c36bac1)))))))))))
(br 130
(br 96
(br 115
(k 8 16 0x2726911e2ce168ba1f592829c939a2cf493a3656cdcc5921b684490a9f1668d2729924eb24868b2b2422ce2e95cc4a093e9889f214aa27d293488aa372b22a9f39c4c2fe862ed4628b432ab3708d59a861fd272b7589f4ac56c6c59c3e26872ea8a887a2b132090f1136d2a93d2d39521f6d349131670fac89f45d2798abc9e91347d5a5da722cc8f1a3138786cdb4a1a734523e3f94f5924f3195b0c85a7244c9cc5c468fe40a4a8b89f89cadd62fc2ed3ed909f5f8811fe5647bae4e2349ada494d1459ce61e0e72915341153398dae427e72204c388a622ac49986989ae3e36c32abcab1566d94c2b5565f8991f24a49656eb13aa2a730f21655c5566194b31568918ead24e98b451e565394c54e91)
(br 117
(br 99
(k 7 10 0x49c64c849394f391459ca8e2cd230d12246d652371155e72a2cf451cc99393b32e425cccb17b2711e5fc8e7245ca3b2e8b31282908c9a288f55c51e468dabccb136bd9ccdcac8acca45cd06ba26d371272f1673f9c8a7446424c53f4a68b2b)
(k 8 12 0x13acb1398693998a6c55a3c9cae64e622b3226599132ccdb4d93f4f493c35131b33747c3c27e2e4f61e28511282898995924eb9314509b31322ea2a5e2366eb39588794c4f99450a251e0b94fc9c5153f174bc86a56566430f4dadc4e48b146bd2a4a1a469f13e275872b9392129e2de579b1a64992b6189359d9c59ac61e514d91964ad669bce459a7b114849088b2ce73318ba9c9c96617339549394286195390c3e6e2f4b397892a7a4ce6f394844dcbd9ca43318babc9c84ec359611a9f6c8814849cb6c4f90f2b889212629cc344ecad0a2ec34ced11272af21a9c94595a161e49cd92ca6caae8521acb1396dabe6e4c49f276b32a65e27c8b26227db248eae8524695cec34ab2167825ca631108b91abe7ebf))
(k 8 13 0x1211134bc5ca290ebf1321e536c718e2152bb287946e3e2b4a79d89f14f2b236e14388f94f274889f6192757c8dadc98a231710e4ee2abf898851ac40a1aa72b4b0a2486a3c9ea5689a1c29e4e89a444f9454353b53b0c929268892b618d9266bd93a269b87b4c998af13fabafc47eaeb78a85fc9c8f9532118f15858b923c3a8ad32e4eaf0ea9cade362fc4cd8f271222e51f1b135aca722e49b98c5457a6e4dc862e4f474d64346da49d7254eb3294446191e47c9acdd5e4dc84ac9d2b0c5470a3e49c48b86b230e421375794d1451ca2d5d3b899135f913a7929252a7d64aca666f5124a4ce9e31c9f9594f24f3330cb39bce61edb)))
(br 108
(br 133
(k 7 11 0x9b166a2a944ceb24fe82b924b132a22ecb78a8b323cb79085bd044dd464e12120e844de2c55a9e485377526636d726e519194bd6e8d8d710fa7acc2ee429b16e5da3ca0aa2bf92bac5064e4cca2adc86a8c992928fa3e5e43c8ca568fade9a242d717e44c9c89cce4a53c8cc7e36d313a25cbb528c38a91731e66294c78d88fc84689435928a528d158d046bd464ecb)
(br 117
(k 8 16 0x14d4a44cd3e26ca95b8bf518919c89f65c9d171325194765c8c908655846ba6e72166d7a8c6c2756e54d3f478bd2cd324fd214289b284812a2bd2a64e2f5272cca98d89f2bca8afe4634c5e994898bc94a799227cbf9193913b214fe4e214b7192cb13959a668f8bc64459a187a2e43cc3233174791714f1b4292349d9617b611535ed453337088d7545236855e92f46d664e5415491132c54a3c6596eb38bcf44dd438685597ebd25eb3a98b712aa332ca8a666a2fc8f17ab79f89ec462f131175e9174e9394f5622745892e7f12ebd0795c8799492724385126674e84eafe664da7c86a364a51bc28899baa4468fa4872e43d26444f28b5b89b2745e9862fcb34fc944f936195665484545adc5b9671b4294f4bcbf09d8ba4e9f65890a729f13e5fcbc2ed3f275196113e73943291965fd6446e224881158ce4a2d25332b)
(br 135
(k 7 11 0x9d9592f68622e56c3276bb125222b9aca9e4ce76b317a6189ad4567132861d32b13733ac89b9384da14a8ba4b2ade26cf14e6388f459263a48523cb75d925276274e343133350f6429fc4e932b7598275672b2c72316ea1c6d36d715b3d96e21c93b1897d4eda5dc47d8c5396f59618b32dc4e4b78dabe9e50d5324286a6c53cae4e29cb1275271669eabcc3256445519ea96763a49ad4626d3)
(k 8 13 0x4ac5c987332724fe869993b5d85bb0c8896ebb95c9ca192b50d362ec90a6c95a42266da8b2049aaa2956b94328ca99ae95a6e4e1572b1ae95a869ba284a94ad71a255a3c57946a79dc6c4c93a5b8c7246af658cb54c47cf7231968d9cc935591544448899486ee46e5e2456234ea7395988f2e447ac442a94a15d9272ccbb73c5c5e93f599354a85daf4a0a564e4a5418a8a3a8c88aac5ea6c5e9a230e571b26aaaa8e2fe573323674c55ce2f4a9157174ac4a8875799e3456f1b17a58c548b92745d222acb35dccda713))))
(br 105
(br 84
(k 7 14 0x8693b9ea6ae923f4911f70d0448a4f192321771ba0a92d125e8dca49e933a48e9a091b68849bae3244e535d11f979418d8e15068715322bc90fa494124da231c852d33b1369321e4dd25d246d1394d144f84fc7caf24c87af56e2dc8f8d9275194324c71a4ae123692abc92a6d5b212562cca7242e38d8959265797751692e149c86cee1e2fcaf242a724a9ea336b13e56a6dd739)
(br 72
(k 6 10 0x46453c4435d5e44468abe4e49d9e4f44cb446dba61f511c21671714b0f748a511e5698a592fa8caf48b98b0d888bd43d6339059c3dd2589a345)
(k 8 14 0x5341e917baab48c8da2b4f2d115a1a45b8e289368812ec6596e9f1c6ad3cac42556221ee92646b9314353eb13cce43c9135e840ba48b913689e55a28ad115a5e9e53244d0b29274d148ba175322eab58c5444a3244c40a62e9568a8b453246c184b227d5ae114a999c9492248797e2055ae922e8992f87917938a58db468a85222a690a56865c86922ccad8c856d2445c64c232c59c650221486a9b7928b31243193c84f9245ba148fa8aad44889cc4aca63551af4912987a3699a4f5d09f3c8e35124e4ec71878cb8dd15d22b51712b85a1e8bba425d5a45c9274d24568e246eba8a911a8c642b53e79588a1d1489a3f350b1a2a4ae94a4938e18aaa31922e8da4e87913a89498ac45329d)))
(br 99
(br 162
(k 7 10 0x3cb8470aa44c62ec925685a3e4a4c93a53a47e7f15172748c9386723ae52256e11cee9346831b1723865ea686d91b4db84b7748b9386730f256386664c6464c4d161c9c9c9a2274a4ab59219295c6cb72b55321)
(br 156
(k 7 12 0x1e4991194c91956a44b8aa4889112b67e446eb2b095324f22e511488e154c8c758b748d53211d62e4c98bc5470923458c39f9238b8b92a5cf2716627ad74ac70a4f3709147d3db653d2b16699dcc6bc8c5994eab2665e997377589bbac5794ba3a7ee12333b1729bd3dc6126eb49d3b73c6ca79364857e38511153597189bb859e2229173885176adddc70ced4f49daf0f)
(k 8 12 0x44488a5f3f23297ccc4be329a85cc668294c6c29f4d88919a0c9c86a530f25e50471cee36245417594193875adca79358c8eb94927a0c6ebaa92ea1ae6107d429e54a2ed1b444a4a3261204d4a62794e88ca14429e5a216eeb10a3acf2ad09bc6d0a950b7719ae4bcaf75a759238495a771b13b719374add72f21e958cf15f1b28e5e2cce35b95b4d23e5e89da748fa92794289f57c9553210b9889d250495baccf39e5e658b923ea4a8267ba91747ca49cee91d24cb2c90a828f8eb98cbc165722e5322e523114e871adc7394987ba498cbe7e244992dc8ba66e923f2f22e4cb2d5e385611d695ca4949d35523e71d063715)))
(br 93
(br 138
(k 7 12 0x5452921f115846dac2e91d6b1ce44e4e3162b71c6cb8b8d785cc436ef21b7179893f42dd226e5fc5c51c3dc743272a1891c44cb9b90f74d2435e3635cb985c6475a4e4e4b93a4889d25156e65e1cf245ce3b185ba14ad1aee919667c453a3a487ab4b79f8cf39e372b10f11aad1a2b76d9d62cd3b2f5ae276b7718bd27d9713)
(br 135
(k 7 13 0x4a5492523a4b0ca5354ed742cd0d748d164892ba46dc45293253b510a9b6ab24d464bad2713b59928acc94b7868a346cad27eb7958d71b675a1461a3c9dadc38692ad9bc8421dc61c2852268f8d84da84932f44dd244eb5c4e95228522db10ae7748b0a92e9345292932156951256e94a495a6f215bd1474962908693250a4dd3f08f6d9c6e12c55244447946b91ae6dba52339)
(k 8 13 0x1b7112322fe23334fc9399248d448cabaa9192478c94f8e1324a92865e284611429da88d757959524549174fa74af24e6bd44f24951122e8f13aad9fc842a56e6b92335d5e446a245c64a144890aad9fce415321568db3256e3852b272b113ac965d1436dd22bce733e32649414a473b3c445b659d453a44ce738c93d75524dcc323258b5c9b9ce4ddaf3b908b90f22b4a748952db1ae588b12a64e2e676e738e7228695966122a16ba2e4854e2a56edb1af0b26ee3122a0a723a65290b9e8b1b)))
(br 117
(br 84
(k 6 9 0xad4bc50e4239e728b10e4ae76485ce4e4ad42cfc9295aaf137285419492b38c28e4a9f26ea2ab642bd21e26f592427d5b89d1a45e90b3f5f8a4ce45666f2157b2428e421ec9928e72c5)
(br 72
(k 6 10 0x4444ca3264d447395d2cc56cd4c35c89939d8a132b90e3115e88b966af1329f64ce45ea6223d8645d9315)
(k 8 14 0xb76b8cb4fac46592751b245195ea11c226d92508c94b8c9518b13255e6116e126d7889924c9c227d622c46b992551626d5d55e4ad0d1c6bd518cb32461a843088f64abc6198a7089564a5c6b93e7094264a8e42791922e488dd4aa32d11a89198d8bd32cf244d2b1925e9e546464c91926d1726117a7957c54589614c57227cb74bc8cc9c35d2b8c8f235e92b126e35e3249d2b8892794a6488a4294a85962549f24e73cac4792b88a530f619312ba1a516b910d4ae222ce32995f925256cb2bc9313e32e568b09f569565fa0432c9356ac222f21a6a55929d1b62fc8b112cb5694a28c5b97e8b17aaf0a327d1657ce44ac542f4ad45d14939169fa2e2dc93afe569d648a497b113849cb25322742252b90a8a27e2ac311657b254285)))
(k 6 8 0x8dca44a66e3a6931521a6d899325223a62b511232cdae49461a4f376d91571ce4a19ce4ddae53c9da8f370a9a9c7db60bf56946e156468d3dc721)))))))
(br 133
(br 108
(br 101
(k 8 12 0x2ac93a23210bb97a9e46cfeb311e435213fa544e8fe4852e9f24228c5895661c9c51cb53f1f09e43a564853346c4bcfd6609d93d34994fadc4d9864389d13a8726d3e43443a7c93937334b443a3b214093b26c89a1d2abf23617d6623d2a3456e5f91513b272ed3e2549f4bc5c9994358e42242a5a284ae4296a96761469128e5ba6c4a92590a966221d218e91d21caf9a763156528fa4d90ea3222a48bf98a6f330bf98c8e4ec7)
(br 105
(k 8 14 0x7f27c4f83fc851f4717b2726a4d5498c89f2b44cacec22b512516572f25e8d9215d92146d2f5a8e94bd674f11646d21a789d21a4fa3d2b14a95ace5e23c879392b22297c4c68a3c8da6646e3ab39badca9a5626725a79331864ed846bc3425ad345978eb474c323a879f9252be9dc3495a4b451af53939152aa99a5b111d36125aa2cbc4e87e21f5660c966ebf08529f1b598eb49d7e35d2729a97cb4529871b5b8a294b2121a23cab9285388c9c97cb53f1f12f1fd664bd76498833448b1ae98a568eacd6e17c95a0c9294a494e998a3ab34f8872757e24ee924f252272f4bc5c6b9198d91949443c9d3a264598fe45afc43916b724e9f9b9491af192432547d1f0f1324855a2552f9588b25492a228d97c44a2297a366b8f888ab57e4644fafc978b72950f371231f4791d25e4393191a9566c7)
(br 107
(br 141
(k 6 9 0x2ccbb1128c9376f2c254d358ca6f0f22e2ad177492a55d0f90a3cb3a1a98cbc30d1646566638b3a9c7c13ece4bd6610eb3908b12832124295a9a2f4f)
(k 8 14 0x7b25c3caec5dc5490a3b0f17ea78bb4791987ccc5f9214dc9ca58c393a1e2a6662fc551e44f97e8b1569d4294927c5e8bb4593f2113aa79334dc3421d771713ec747c94103491355fd464a9917e8e88f2ee423ad1d2c6bac545d9454790f31ea721a194926731117411275ed44a4949beb42276829ac864a5451917627cab63c869aad13247849a75521fc4ec3d66242eb49d3e2ae869d65dc844f91f2d2324ee430f45adc24e4257c99a429317eafaec57e4295a6ec6292a0ccc2958e4bc86ea4cc5498f1912e63c853a242a4a3c9996896903494ac4ccd44790321a8cbcb09195594f544aeac62fc9fa8cce1a4952711f2d2a30d0feb3a993b4552d21e4fccc5d957279588b21c99a5a9525b2f638b098e31cab6321a792da52d442d6864ae828b4b64311))
(k 8 15 0x1371828ba6eb324a24ab38b90d24a88aae3e9f0b38ba1e972aa89a1e4c67e434b98f931247616090f16737a18d12f4d2a5a43a7c9ac3cb7a1a4868b1f1a25ecde4a21c5e952632c2a2a7c514ce2f66eb34fe5ebf11764a1e2649bafc87a6d7a2fd0d23d3e4fd215493f26447c5d16b724a27c7313e876091312243a0c52a3c9b5e94f44c51c7d374ad7214690a7c8708775a3c5464abd24a89933988878eb0428d21928a3a1b244b5464393343d1e4bae56623ca791eeb23a47c8f899f48c8a34dda2a51465493343d66b91162f61e9b5b8a3146968a3a5a7e99d0c8695627e4e43521518eb3f917113028a89f13a4da8c7f22e9634aa3938eb99c957e14a5cd0c518734f8b94b90eb30935c91143afc3a4814fa1e46cfe28d7e9b5db9c51a42959275f91d43cb9599594c4b322c9347887c748dcc451c9d36c7))))
(br 99
(br 144
(br 100
(k 6 11 0x42b0460cbd1b12e4fc94538975b95ac325b1d25e4bd7a4752f96a6c92a8650d4796842c9492d0e9213ee35e92524cb8d0e3eeb11e49d254db9c6a89d46f2e46c9dc0845a8ead3c84fa6c8b24d1ed7)
(k 8 15 0x30ceb1471d24e7589f262ad3cde43ad314f927879578eda475875a7e4a4768627e6226d1d95d64959314d8d328b0f6184fd1dd643d4327eafcad314363b4909528a46d6a2154b793c8850c597a3d2505da158a2152b5292a2153acb28e87a8e322154513ebd2544fb1432d0aa51569d448615142328142b142170a51eea27d0f9292ba2b04a189b97a22b50ea2ef0aa2a76922d4491565194a4ea24294a72d53e878a3958a52757679acb844f90d4953a2949f2b63230c952b519a48eb4744fa949507a2ca7512234851769514e5da7488ab4f2d117a5d91f2b53e4d91f28a4b693252ec518794b64a9f22a38d0a495472b7090f27c9dcad4a43d3d21f1f1c72b9393f1ab2b8e89d1e487c6c4d92ad51aa3864a25e368f1aa5eab5aea9))
(br 138
(k 8 12 0x4b4cb2ab0d26f432ab2b13254c9456ccb9292595885a1d6495937554c0c94a1d65722ab372ab2b172acc9533110c326c8ea644ea7eb9888eb24b2724b3b68d24304cb8e91b938bda292f9d8305a767277711cf5318349928c9344c186864cdcd751e87411827089b34692182bf28c6ba55922232f2bea5b6c4eafca35ccc4a4a5e46dce5dd81505c2524abddd6d6b9715a497ad3254d54925e6bd067625ed12e6624c4e12e6b319)
(br 150
(k 8 14 0x2b311193310992450b8109f51d82565194c9aa5b91938e234b23e6aa5e5b8b8c66235d1aa889194951e5baec6d95d6b8a6a8c97a4a305b7610a992d65c22e4e7172b1a3aacb8c5a932d78886da5ee134470b06930f08f9b82d50a5db849790f48b5e325754b21f3d16787d0d37888e72ab1f9895357d2fa0c6c4c9c221da2464e61664cc446088f5a8912654aaab844c632d1ae81a946e10914cc6442b448c93311b7892b8498b044cc444ca92d1a588525e58e4b4905b92d6435e4b4124ad12771954b4c47946aba9a5be5e665960ab28c71aa64a38e9a9794d65b84929c2a6b469259c719a7372b32b8894d5e46bc9451cc992d2492a9b2b122689933da091112295b044fb446bb244797f6096e51ae66327)
(k 8 14 0x384c91650f34dac859b86923ad331116e3ae66385318d8d787c64a0a224f67e29686d248fa3b591c25c992246224963b419392534cacc9e6652c4fd244fd0493a830d125988c943e9224b2746e831d26217e9f93892afe668d8e387c46d25c5332c6526572746c3ae930daeb049392f496821af0f1d669ccc245af1b8c91b2b44be36d72830dae899c9492d249389b8ed0582a91332aa2e6572727b1b8892f23b3f223330d74795b1b8c835d3221f4d70c6475ab21ae87c652249ceb708eb35d274cc46ba464aecfc3ae33331328cc3f02b52362f64a304cb8e8a910b0dac94310f60c94a18e13064a86b26922971b2371d1928d92b3264f25a092f3246097264c966345))))
(br 90
(br 138
(k 7 13 0x21a4124e59d14b92569118673d646d93627dae5c987492b25884db6c6ba7dd236d733117e538b99891350eb2e11c23ae1e2c4a92e5ae2656f191525c9c22dd8341127524439c37f22f6b7491727c6ab5eae2f46bcee5e32c87a66d7a1c84a185cb6e624ec4ed6455d24992e65626c6dba470a64b91b65cd266f11)
(br 144
(k 7 11 0xa93a453cbc54a3c8b97e30d6e2ddc60ab8ea1dce29d96c11c24391f29493a1d6e11ea5538e14bc93c453e23ee9112b128447a3697aa5aed31c2618a947d4a28b2b24f1f6d8a324ec326dc629c9b166a57389e9aa26cada2e86e91d28928aab869a688b3a68622e5622e3ea91d34913b7486954c65af0f)
(k 8 13 0x12d17f4121b3123e97a7e35e664beba13eb796aa3191275c94fa98a70b75fa7e7e5454b2eaa8cfc6bcce1a47cbf5997b11222978e92924acbfae8bf35ea3119393153424632465c32f0d7246324dcb74cc465a4bd112222f51ed724e97a7c74a22b799b4c5faa2aca3a0b99ea6e264b913b4d95d4495a7aa4d749e8bb9bcb62223cd7222a33546badc4d6a69b88f71d744c8db5891148973518cc3cba97a968e136c4f5b64d61ae9a890d3a496ae6623a4b9a08e31664bd2e4390f3f90d47aea4d4b3968bd2cea2d717687a9c34ade331b)))
(br 93
(br 105
(k 8 12 0xa39fc5495a8f12e3a5213f91f4f09e5265621c9759cbc1e6429688b0cb2fcfd2f1068f19695a7e4ea70937090e6b8a2b2c52cbe42384d714aa4cde664856515f92d2443c4495cee4e0b2c124aa996afc2fe62306422fd5228ae1486b248492a42e135e924b633171ae8989f23c54cb66e4fc8f22e9f938d717a99a5b131af2b97adc48490cf5ae24f25b38e13a5192433da788f1c22311fa31c29397e539ae531aeb39b8a294e1fdac531ae90cbca2ade570f)
(br 101
(k 6 9 0x4fd2739c4793a50e8b1712f23dae4fdce4fc875b89d1c29f2557e50d592af498bc54868b325e429a97f4fdce1af218b8e75384f4fd6f1b)
(br 115
(k 7 12 0x24a96cc54127f1917e96c444fdaa6493f508a1bac8ea1d832109097a872de86484a2d452d2928b0b795a75ae2748b23a5ca1c4593a971d29f598a91af5327474ae44867b455392d1d345274b94dc3c88a32484fe4ed3f5396f276a2c3c98d7c98cfe869bc6c8e88343c8c9fdae58ca3538a2b5c88cc51d5991d5f92743c9f2fd3715)
(k 8 14 0x872dd1712745d4f1b26e21c9323b1124f2d5f8875b8bf8bc5441870d3c1cdc337478e126f1124e91d2497a572d5fc3c4b8a4aaf4325b374795325c92a7e2e28b21146a7c6490a333d287371469bc9c4dd6717538a7a6e8f29c5ea6d6e49460973111824952f4292788d245fe4e97cec87a4e5165e9bcb57eeb28a153214e888c8491a88b9968a92436f14248952485113fd3c4b5b636d528698f55c41d3e428ba3c9ea6e4652f2f8d9252568ca8a912d25263a8caa49d1661532570cb45853d7494f8c8834ec5ba855215d9ec6cf21431b32abd9e6a252447aa65a286e917a96aa492a56a1459431268cd5d2d257494ec861e2c4958915694255d2b4eba48889d749e46da2e86ae455d62489731926288931445725096325459a75d34913574a92a0834a76421f4918caa62ad7))))
(br 105
(br 135
(k 8 13 0x15274d8493a5ee3354708a974d14132e124aa5438fe45cdc43a2e21e4e9d24a888a997962102e1133276091520495618e918321628eb29566a71024e94e2fd2648586275194452159b5c4e890c955224a8ab8490c9d8244453a3ed123f21619194858a2fd2110ea324d7a3ac9959a3c4194e599477194549eb63869e4bdd2304a530c4ec9e5617ae130e325252144493ba4a2d363e25ac12f4b128aa525a8ac748cb0c5ae23279ba7c276a945458a76321425ecf52b29b1f908a113a9bd644ea66222a450a948ac744ec9dd2b7)
(br 107
(k 7 11 0xe9099a8a4470897ccd1b8ca743a61a8e93346e32a9135b090da883face923a4a9505c213ae9988b12f4a4aa6324ae2315117b088fa4a6223c2c53e992c248aa63254e232d17e2dcb34e89f2b49d7089d524890cb4f9e562524e92a68d9e49d5083993e8dadc5297e5fc5a3092a8f24a8dab55321)
(br 139
(k 7 10 0x59a2ae122b314648f9968ec84969d24b66220cad47642b724a474a93e9454b54a4b4a549d0ebf1c2758e1474ad9093109ebf1233f4be5a476363a5214c64ea725e4c5454762a32d2f998e91d74993860a5ee11d719233319691347c93b2c89adca4ab465ba6429f)
(k 8 15 0x32ca34bc84a3a6f2d1a2909414c4c2c864a485d22b6232725a8f8a5c9470a673f09d56cbd2e14ccb23caaa572f439611ab6b25a8f13ecb19675a5b1f13a456c2719aa4b68b2fa3892a929d9195e91d65a2315152a497a65ccc70a3a2a4c14fcb66e4b46092171885868a50a643a7cad478d14ec94d51b64353f2f09da48e18f8819dba44cd824acad90a5a10e9f4ec464ebf2226a9961871522265cb66e4553b4b65e186a294b2115297cb48caaa56c6e3e4352f1254bea2a4b44488d2346923449d3c92b4cc448ea22e90d14aebe4b545709573124a51e224463e5fc50a8d2f9d89f65c864ea71d24362244d4530c4869b2d1871b8f898c74c33ac56c6c5e9533323a4fa632d9b8c31329f0c390cac4cab65e4c44e8a790a944ea4220c4ca7e26758998e9f423e763a69ac327e95a1e4eb7))))
(br 96
(br 101
(k 6 8 0x17f271cc739275f84fc9d4e7f28a27dce49d4e28d7e4f53f49d338ba5c9b898a4495a1dce27d7e166978bc547395a34498c9c8ec5d4f1b)
(br 115
(k 7 12 0x24f51297492eaa2d0454d3ea3cb498a831d15a4cda251e929f91d2b5671113e5189f4b885113711254fd1ca1b251d759474acc93ac6ac74fa1d693a7c4bcacab8bf6a94f3a68b1d43c84a294392a7a38e4e4b474d1443b8e3a3a5115cc3c7191e5591d5b9212431d1233153c6c999461fc8e9d3133e92728d0e2cc59cc52315)
(k 8 12 0x7f24e43afc23ca393a9c4fd4e5262e97052d4e5f9fe4e518bf4bc549b92e45d4f1b1218a854b851d428a9486964ae4e112a922c7d25a93a1cb95f92d28c21d4e51c9c49c9ec347870d249bc452f0f186444975f89b30d6e2ae978b8bf25c4c52f178a9178d854b8445a1c96ae45ca6c3864a3850a8aa3c93861d163e28e5649cc39ba7c5c986b713695937618e94de3a9787b6c61847598a3d1449d5ac3083898a347aac43acc969670f1254c567174f911484b31c6599452ce9654c3c71a7e4fd872723a38e4246e6317538a1cec4fcb45e93f3129f1124e9bd056e434a2a623868697c7c90a5e242a924e53d2d5d348a9c953d42d24928ab29d0aaecb456ac2a1a5f3b23e9e90db292751e4a27454cd34911e7921a9942c457eeb)))
(br 84
(k 7 13 0x1151925b98a1168da9b3d738b4c946b91b53cf6766bca317e7b29e3e2acb723ea721a8d9254f7526494db49e487a4aa1a2c53cfd7b212422fa4ec84d13c8c93442fc9d929ab2145a7f4912192892afd3a35e369fd043c93a2de969f91d9989135e3627cb71924ef5e4f17e7b1ce5bd045ba9e422dd2f1326496f1bae8e735c6bc6e2b19)
(br 72
(k 6 9 0x1191662e54e27d1d4661e2e4c96bd4422e68c3d1e2ad116b92f2a68bc953e264c5132b953cb46497a538b329e1e6b8b13862f15)
(br 78
(k 7 10 0xab1ce2651f4f8a723e1eb316213f196badc478a3539516bae419d371c29f25e1e3849093f0f13f275396ec3162569191e434ac4a8aaa96a64a8ae62211e8890ad112d68a32999289f2e42dac48ca665ebf0a35f8bf16e8b90a2e5748bc545bcb45bc652a28cb708568c953ec9)
(k 8 11 0xc91435121f1b17e5b8c94f9e492a5e19d2f22255a88bf17ee74bcf28dc54739665b8a989959c3c73a3c5cc7d4e43d1f0f3114bd7e2f47397b1517a7917a4ca153f2d11e5b88f2dce646d11ae9252dd119389f13e5b8646b96e611ae5b9ccf22844f9cd2715a8c8b72ad922dd12610a11aed5938d72dcc235cb7399e642156c928452b442657ee114e254ad6888f2fd9227d432112127d9224abf70d150a8b292a08692366a9e45ea22e1047a2c7992a5e2cce747e36c90bd3c8c92263632516a1908e12c4588c94470e671328c9493089339cab511865f9aa889e46b91e97c6e2a97))))))))))
(br 135
(br 105
(br 91
(k 8 16 0x4acc322ea6d0c61afc8d986a72766cacc54e42d71d29794d9994d9d9518d9171673ba192b50c688daa7242d713ab30da6da3c5e94e5991e3312653966485ae4ed1f9b0ea90a2e8dd78a46093b53642576324ed55536524847128b25152d53a450d36b3952d23a52f94857ac4c19c9295351da892f4749caa33b2774d90dec548af3ae2a2a9152a4c1368e12850a4e4e927721a2974ac8e9498eb6c88323aa72cc8f5092f579215147095450b0c54c6cd932aaad76776115d90850c8451542e9276d9ac850c84d9b09351434da88b5cec5ed365313)
(k 8 15 0xa8a8ae1272d1364978d7464cf242c73dc6c459022153e2bd1a22ac7498af2269f18e59a343da4d3a2429dafcaf122b35289b29c8a9365dabcb3508af24e9f24d6a4ec93126bf16aaf24e9f236a758ba46da4635c49b649114a5eb845ea76d1121939299b8e353a865e1ec9f18e9374863ced231aea2cbe368f1224a8e914f21548e926f215091948562d522a54870b3c58a7c35a76af1864fa3e4e276a923ae93458e2a436a4dae284a1a72c324d4ea309b44e4e8b8c39b89dc9c4dcdc4f937175f8e12f49130d8e12f70a7c9db0c429c28a8eb9ca4d4e38470a773729c7592f618a13dc9d1ec1))
(br 113
(k 7 11 0x51af451afc8d870aa50a22ca711b97a3d7a46ca350aec2663290ad41ed5225ee1478a4b853217ae151b1c708a5cbc9ad0e2a13ad123719a893f4942354258b549fa5e8f24ea390891264a92c672af26a4bd6110657d36423145797a8f92fabda49fc56521b69917aabca6a236d5124697d14ca97aa6c848aca470b269249d1d24e53b0e72c1)
(br 103
(k 8 13 0x28454e1c508aa142e93cd445e919908e9465524ee731b242508b348d528b09f748e1428a15bcfc4093e498d73d9219288524e3624e5727d462849b5ba74599721365093a859292144d6e35d321af2126b138db648991b6c8acb8561176a18a89db46722dd25226a1c54d94e6a228f1313fa6c6c5862661cec4db6ca1c8e42af22a418e228d1b688a2acc619674328b2bb08c34ed2b2372336e42c72425c852c855248542b5)
(br 109
(k 8 15 0xd546c3ca2aa317e28ca190a2c28c9f9ca4468a369d11542939488912a8e728474e1c2168a8a9229cd44f23448cc846bce63624ca14588f1c28539c3aa8494a4d3abb1611265ed445d97b4574848ba4b19c8b124449d463210644a945ea6cb116e4ea8642b50b909994b44acac4918a892ae43464a8da745cad491a889d22492b84acb44a6ac447966a1908993445fc8447936b11a25ca4672af1362954516e8da75c248939385325649ca4572c7276938af516c20a1216e68f97a2e3374d6af29165a2ba6d229e31677612764ed1345276a2d36424ecd15a468ae468a6425ee69d88f4dd354eeaf2926644e8e49e9a2be76e9a889331d171277f26a94d9d1f242b325f37135a8a8b4fa489f30c4c89949ae49d97e47966af1375797a53d269b15e59a4672c1)
(br 107
(k 8 13 0x146bb146b32369b242355662d5462331b4d93b294d512a97a1458a8d76e70bb8d88d98d67171aa2335323290acc5aa8c5ea6e361d25faec9da8c9b918b536626354a3759ec11d54c86a689822d526cc84e12c5762bca9192951d68b518bb4d8b113ad959adc274af48d2b5992f1517496e518b197cec74a5f231d2978a95b95151cad76242d517290addd62ecd51766cadd2f89a4c8d96e2c5762c4d95a8e14858ec3)
(k 8 13 0xb7a3890c76369b1d22e6564bd352bcb589acca8a4226e369191b638b35aa8c22d6e46d1e28d216393b1465bd0d5e2dca34e56ac30ca2454f5393b59891ba5364ec6cb0cb995aec5997e13ebf27490abc5994e27d7e992428f928a8c646293a57c842f6a290c942cd1639ea226ad157ce5463448ac645c95d58ce4688af58943216a85ec8460e7231642af0b15393747b0c90ace36146c324c919216189b49abc42a7226d76619669f242619468f1452733b3d8a4d1d3ebf609512fc5fd6430626304b3518855fca4a5ac222cbf24ab3a8b645c89b28cbf6089db056339139588b2ac6a238c649c9434e460d86764e5618e8a194c6ca6cbfa387d0ca8f18ab31b29ba6c856eeb))))))
(br 117
(br 143
(br 156
(k 8 12 0x954848da9490aac2cc59a8cce2c49928cfe28c58a2d1ee71622c519558b1498b91ec93172ab51b5c608b128c8ecdca1d2da251c8d9675f52d55a78b11325ac4468c744cc5d358c8db52cc395a9ca38d38b91b45d261fcd323468c65b651d5f16337619212544191eb12bea3a8d56af1620fe996d899295ce2e586304a32e651cec4c9474b26f3355afc6591e8b943738756da8e182550b3489826b10b5d17e73b65473385199c488b129eea792e236a2c4a9633f24ea1935b6b06d6304ab11a38a663a0998cc4441c9c3896260a8d6a9f)
(k 7 12 0xcb2b28ca93112aaa4b049284fc9e524ce923168251d1b54da46a8a9466b2a48a346e83152b25a9594fe3214719276c1a091117ec1a48d3183274fe535d19632c54b06824969345127a694b556524d4a5d363253452d3ecb28f25ac8cb30692d918e538ab44444ca4a0dc4a1cad3e2fc5198e53aacdb1c2519d4a1cac32dc249cf65a6862a5469fa391b2a5af21))
(br 139
(k 8 12 0xd915f70d1465c544c9733911132d5e4e44fb2ebe27cb79f8af28e6b9ec3594f5709b4655ecb1c24e622b73cd2cb589729cb33f85f46c9c96e7fa7869ce442acd5e46c5c9833947b6c98aba9a8d955cb4d3555999572d3612bb112bb59a588fa29614467f131b2888cb446b22bab58c8d94469229e6714f3f1665b9fc419768f08a65a9a54cd39babc8c8b632d473894551e9a455669f9cac43484c86326d2339889157084cad4a98c84fb2c5ec6db295)
(br 147
(br 79
(k 8 12 0x4e9322157acb16aab286bb17a61946304891425f8984ccad19658d347860d0c60ccc60c4d36b72222158292939364b616b1126357306a9ce460c96f24444092588a329922242ca488aad3a253431771117b252be55ce642bf1822524cd0c7b5f883958a3d0cb72427b4d8d126494b04916589547b1c5a9115c9114c952272b94652232c32cf263264ab2f562d717aa588f22329698a1c44cb17ac19186dd0c8f4186b23d86a7)
(k 8 13 0x48ca32ac65b9c3594e25536b7054a6d8e18e9b5b8db2ad4e36c91b5c959aeb71aee727d3c6b8be30cab17d4f3f106958b122d9651d3f1b25dc4c5497ae313245b2d6e17adb2564aebec32be9badcab53895b6c53953212429563953222db2229fc8c51912b76b9fc8eaaa255210ab42b0452551bcad44a96a95aaa305769d8893b2a2a4c749da3b551b6bb2522d923908e730cb74ed1e866943adcca2ab34b2caa8caca8c7488aa35535c6daee4a293751629d16e5a8ab6cd44a4aa2c1ab86ca647398657cc19d94f59d49a9de45ea768c8c1516bf21183379cafc948cb918b92fd56254f65b8d91868324494b5eaa162e718e5fb0c5492ab71b25197eab9c8a730c63add768f))
(br 137
(k 7 12 0x12b2bc65a7c8f262948b2d355b95d7c6dade2dccbaf8a918b215791532d3e544cb50d7f47256948d1a2d5c5064250e96a2d3c98854abc6ca227f27c88afe8e4c511abb5c366a224e422ae9f28eab296aeadd7f3f1aa5c996365ae3057e5346c92e54c74b58d9a1a9b472ed6f37)
(br 141
(k 7 12 0x4ac95c8461895d1d3726e8e8a365d7c539976f3f8cb4ac959f8d146490a0c4e6b6536869ba6d5e2869bce44dd551ee71394789ccfc5393747909114ab1cbfa6e28d37173471b3575780e6b754c8444556b19f8a32de7b36c909fc1ed6225db6afa7891cdd3f2ee5bd3c6dd5d1ed7)
(k 8 13 0x4ccdb172b7222c30d6498915389316f4727288d7cfe54c276875f51c9c933574f8a92946ca14cb286995f890acc516a34324353a7b9c1ad47a589f909114a8bab2cb30955bb0c536a343738cb19cc327665947c592951f4aabadd7f3f1962cca797c61aa69c9fd6e4ccc36395156460ce43056f575fcdc26c39946bf2be5197c549627f5b95728db612b3f0959f9fd26445471b258cfc9c975276664991159d5ccb272a34fb5caea2a356424c4cba28cb16a478d9928636086398cc365afe7e3044c9825d596bf9b863b544fa9ea332c92c545e6cea7d2c5f9512d5973f515ce28d2112a9fa43111b288c94489b24cb2daf23))))))
(br 113
(k 8 13 0x12f15e52c7c9cafa38513b4949aac5d2314e44441b058e898c934c42952305863054757b1e3f210afa39698f91d919554e51316e63d4f1748da6264a91823e8a9528c14d8a9295231715e8e94a4889561c7c978c9556ba3068b2363c9c4855e38454b9ca72be5e1fc8f2be4e8b9452249cb445d6229116653b24245119ca64a28919ca8220e42a96391d23b4b23e831399789330e9623d46c724e8fa2e9728231e4236ea22de72af1464e65ea76085da3b2f47d2711d5b9ed232724ee3e9333c9c92b1769c6c5e93e6891327d395489f29d4216e91cbc979ce46e472717e48937175d92f48c4fc7ca0c6c64b0c61a4e9b13eaf25e989278ca458e252a15a91b2445fcfc52647271229cc7c6dc5d8315)
(br 115
(br 99
(k 7 10 0x16a152e924711488ab30da22d663272563252b6189d2963e24e9b146af146c329647210914e95f150b98f89150d1f418996591d4c474a42cf08e6587fb3cbc4e63a4e662af4d895132db2629b32c9394398a8d1f1b)
(k 8 14 0x14b50c5f89515f7b54d3fa1c9c8a874b0e4f2b252988c32bc2be8e546aa64a569b24aab938acc95431ae3ad5e431315150e4215e5f93ea393c8c3d91e29a958c8e99592144913498bd0bda8c4c47ac457c84955592f23c6be3c8cae68fd4c8ca636715e8b518af23c9ccbc97a6f8f15e98d9c6b9433f92f4c55f5315297cac6795e8b4dc6c1d62626e4630c952ae4e9c88f2244c57a9b8d834ba474c4c51a269b10ac31429cabc61a62918aad43a65628e768b95109f74c9e462e4a1a0ccb2a225562255b26510a4fcaf15e9fd0d066593f4e54f191d265a7e30d9e32e5f2b057b3921678cf2f51797836ce52157a6e3626c61cec6b8bd9792f679199f8d726d5f1b13a54890c9d364898657c8c64c5e2abb))
(br 137
(k 8 13 0x2c2e90cf17a65b98c3958e1b08b12e49d926a98aaec4c97a549162d45da548b2f4909515ee14ca2dd7e2a7214c4b799e57e7f519588d2a5152631b28f21b08b744b6474a8a5c8b749d8227c2bd3f2712960aee4247d271334f922af2529d8c1429265eaec5b9622bd822a2af5cad62adb28aa0937a888bb05519496527f511358bb0474d16d24c5512ccbd255b25a4749834115e6cca55223b3f0cf8e9761cca94fcdc9ba3e970e69b844d063ed79089f19e3a51f4fcdc4dd761553e4bd37aaadc27caf9784fa84a967a3e971d29f9694a65ed78a8958ca4bb3ca7a568eaaab726e1d33f9d8a31ee5ed78d85799e8f95f36d2f45efe9f2c654a445eae636d23578db4bd6e4a62e27d7ebb22e4d5175b97f2b262a6a8a1b35fa8b5cb48d994923a8d564ed3)
(k 8 14 0x13955c3f91e4855f4f0e62e51957919478795bcdc4e92ba3b3c2f5ae5796e53cbc244fe57c9c49cfe9799e30c98ac4b98aad47088f678b32428f5789ccec9dc7d4ed315d3c94512ab5275d22f4e144939384e948847c65114c9151269d2d449932915cb1c93a3e47ccb23d8e47d391228f2cd5ec122232c8cacc4aaec958af6597739163276c8b14443389327d964ed315bccc70939748b1888b14c56f27699394bcbb2965d9616593559b645c6722766288b4e3646ccb0915993655b1c252e14e931588e954b4c659624dad44a65e4c562bb8a8c12dc2d6224e522286836089ca9ca1a6da727131a2857da58234d11306731b0b74e9224c9315c8e1698b92c56a585494e4916088511eaf5dc55b717))))))))))

set_option maxHeartbeats 4000000 in
theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1.H4 := by
  intro c hr hb fixed ⟨F, hF, hc⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · have closed : ClosedState 0 238 (0x200000000000000000000000040020104200000000000000000000000001, 0x111dd048000000000000000000000000000) := bundle0.1
    refine use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, false), (125, true), (138, true), (105, true), (136, false), (116, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    exact (List.mem_append.mp hq).elim (fixed q) (hc q)
  · have closed : ClosedState 0 238 (0x200000000000000000000000000420004000000000000000000000000001, 0x411dd048000000000000000000000000000) := bundle0.2.1
    refine use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, false), (125, true), (138, false), (130, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    exact (List.mem_append.mp hq).elim (fixed q) (hc q)
  · have closed : ClosedState 0 238 (0x200000000000000000000000004020004000000000000000000000000001, 0x415dd448000000000000000000000000000) := bundle0.2.2.1
    refine use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, false), (125, true), (138, false), (130, false), (118, false), (134, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    exact (List.mem_append.mp hq).elim (fixed q) (hc q)
  · have closed : ClosedState 0 238 (0x200000000000000000000000000000804000000000000000000000000001, 0x11ff048000000000000000000000000000) := bundle0.2.2.2
    refine use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, false), (125, false), (121, false), (119, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    exact (List.mem_append.mp hq).elim (fixed q) (hc q)
  · have closed : ClosedState 0 238 (0x200000000000000000000000000000404000000000000000000000000001, 0x11ff848000000000000000000000000000) := bundle1
    refine use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, false), (125, false), (121, false), (119, false), (118, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    exact (List.mem_append.mp hq).elim (fixed q) (hc q)

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1.H4 := OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4.result
