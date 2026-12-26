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
namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2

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
    ClosedState 0 238 (0x200000000000000000000000050020004200000000000000000000000001, 0x11dd048000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000040020004001000000000000000000000001, 0x11dd048200000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000000020404000000000000000000000000001, 0x415dd048000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000000202004000000000000000000000000001, 0x11fd048000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000000002004000000000000000000000000001, 0x13fd048000000000000000000000000000) :=
  ⟨(br 107
(k 6 11 0x4dd3eb52b44f95abd1465e96eb909f252bd11ec32de425199a30e7aa11464d9263cd3e5e96ec10e6568a1c5cbd27e90a7e5251e3626cad2f44da7e6eb1)
(br 117
(k 6 11 0x31c31d3b14f535795f15f533f9534e471ae33b4fc5c9e89fa98c3a1849adc4fa9e770f22e45cb1a9bbc8b9266193b31d3f1f16e25c77a7f1e21eef21e9f438d116ec747d0f3bc7498e68a7d3b47)
(br 102
(k 7 10 0x36cc31b64ca3c4b95915ed1618a723db70711e588794c93f51e062e447c0c50c850259b3c28db624da259c7c2cd364989b0ee99234935789943899539595a4398ba7f4bc5c18a6e2651e8b8b923c8ea65a2242312d50243d66b7)
(br 157
(k 7 11 0x9721e639cc8799e63ce436d4eb514e28d8e4e44ea7e2e27cc718e4fadc81a9e1e23c56a7e6e2969f27ab54e68e33cc79fb0c2dea654e3e23e9f33e6e27e8f1d0ee6389f71873a98d3b1c4796e53d4e1e30ccf10e679cc569b2b532c6c93a7187b67a7e6e2ab3754c4fa743cae62e3cc8f32e7eaf)
(br 142
(k 7 9 0x18363d0cb18cfa597754d5fa1c1c6d95f3f8d136d5e186b7136c74f9ad18f435059f3723643cc7a1953286db33ca19469f9bbbc258f333ec654ce652c7198f535794b18f536196518e734e4b55cc7c4f99e27cef2f4cf618b74e4b55c8e916aef16acf1aa9f4390f33d3747)
(br 152
(k 7 11 0x8111e56b0451b6451b444bac45a92bac96223d465e67aa11a236d5a29cadc8937344c718e31b2849a9cc73988f28d6a345499cae4b0a7a5a95a2f4b56c89f274b5688932dd7225c9bb453d588c32c4a34f542af14e524b1d0e2e2f71729c56b1e7e2768e33d179b943146c729d3751e1e9b)
(k 8 12 0x26a94a64d117a1cd6213a509cc9b97450a7f2a551324a49d11a651328fd49695248bd0c74d1d41ca9a46898211eb57484ea86d24dc8f6c87321e9d2048f4c88f9c9f4a9a92c8805346ca3bca725ce623d6a36e72b91359b94950d538b9175468e27e3f6d16e4c8933cd362f4c6d249fd552dc894b47c4da5641e5b3f1e65ed0ce645c8bc0c95a3ec7b284793223e42cf2969f883a1b6c77b556a36c4fdb699e146dc86725dd3925295d4c102f38bd2cc3a0e87d0cbb92b41e524f49996979586433f2562e92b4956a9c92bc7ac685d1c9598e9c9639ec7d8759))))))),
    (br 87
(br 91
(k 8 15 0x11d2e450f124cc71d0c5aceeb232559aa91d0d2c99ec845c461d662e3264631e0a1a2ed22f059d8e31a29daa6c718f1723edb8ece4ac962564db3488f38cf227cd15c8db5c4d12368ea54bd4c8bd64c445c48f2291d31e423b5055492ae9065446426561a12144a7db657c3ea229dc8496c358e1f47520a2e9331d688b2aa2597527d23655c7483a87595e846ae48293932d64359f455c75532910d9488d2c5921ce9bc4d4f2af3b1b7271b63f98e3252990e54d21a3392645198f290ce4baa4fa344952a59a1cf2946c3b8ea3493254b1c6393222552ab242a9b8e3a4845da3caa9928eb1ce3ac89f0d32122f0d20aa95cd04689524454115329778e326f050ef3b9094f2aeef0eb37a98b0ca61a2ec68b0c8d972f32c6bad0c8da4e2e434c72e4348feab38e5731)
(br 100
(k 8 14 0x56a1b3118f591774f18f1d0db479179ba528d8a336c90ccd8e35e1a8d0d79b88f46e2e4a61e9b18e4f88f0eac718f292770d46849b5c79c3d074ddb43369235e726d57d98931484c7a093145ca4a8286d5c5dc94f346ebe2648d29298a16daa90d74f9292ed7a6d82bc5c9d9ecc327edb63d0c35d3e15d6623d292adb61c4bb5ed449193d22f494c49da3b416384fe86c79493f2a63645d1e484bd2a4db559494ee1b27)
(br 109
(k 8 15 0x4a53735caba7e9b9313a539738f32661e6ba343f8a5c5ec21da8eb1e722c48bae57d22f61ab91d2c4b0ca6daa92da48d17b19578991750529988772728f2e49faac98ca6b2ef20a94913768d74488f4a5621ae892529bac46ba4d361dc5edd4713cc398ceed24235e82890e6b121a8ba4d1a3b4d71aeb15491112b8bd8c8bd64a9c4c63a0a4a62f313fd7c88a5244dda4a51248d295892941444ac4e22b30f25249b5d361dc47b9cd72768ec3d1a47ce7252d73fd44aba6e126b92bf296b93f6396311e938bd0c828798e93b50eb25454968905748ab98979132c715ae31e68eaac4f932b9a0899946891967f132e3163a4a62f309bd38a34cd3b4fa2f4313658ba65327)
(br 73
(k 6 9 0xe329c61c1c799870f2be2635f163435d88d61c5c4f98a23d5111d8da549f3f88f2551a4c48ea536d252c511e8dd7d52e72522e50d4f97ad7)
(br 145
(k 7 12 0x31c28d665492ae71297788f2cc7728695469292ed1d93b0c9392149dda3bd8628d1173a7cac9121dd1a3bcfe5051d939da49de653cb6a34519fd272a5ce991ae94ab256529af8efa887b46ca4ab3579387b4de86bd24e4a55117a549760a49d4666aac4451e17b1b22f372728f434ee0d329287374f93946c82ca55255d0d1871b23d2ab1)
(br 136
(k 7 10 0x13ed716255cc49e8ab95d644f962415574f05ab0d3230d6230cb92bf2931d3e3bd37559fc485de0eae75990528cab638791ce55c84a34f8f3364791e6994a8792649f5ea344c8b18b8ed3cd3e485569b032b9d3e46d622c556c5)
(k 8 14 0x1b29cd045897ae70c7265ce49d871d1519c93b475312cc98aa5e65eca461927a0a524a57b170e66197a224a955933052624e463b0c73a6249d869f24e54bcc51aae524c4b0aa3532a29c9e75f26365828d139c49e42c71ceb31cea98e879a4e73c4cd4a3b2117254c1473a8c54ac6824dd5f50c486bea1c74779623be873149e2e524b890d525668d2bea99dbb44c9629d8bd486821df2724ea92ce5227c992f493b0e3a2c52724f433bc5d89f94bcc4798e94af62e2f44c9625eaac5eb8c8eb1cbf9219ca0f291628ba3aa08e926507948e44f91a1e57a31e3a2ad624b739270e62ed1a4cb9c6392ac3045b887f5489fa7c3faa642ab2a255a52bd82816465c85565c9174fc93c86529f08d74a0a2869f90b1c272e745d1a3f936b329e4d89b93af482a761ecf3949294753b9c905a0aa5db59)))))))
(br 107
(br 135
(k 6 10 0x525651722dd2bb892bb2c4488aee35511b8939b2c5c3258617a9b28c88a5c51a4db64456f292529b9438596e55d5f619438bc74236222dedbab92b45d49a186a986a32de733b)
(br 71
(k 8 13 0x4e4b89ab491aa28933af89f3a8975ed044693aa196e152a373cec9fa7aa7a4235454dc444992752f53ba095f2c4a2b2673232463fa4e2c52e5d947192db2558f0b1525e8bb46d626a8a49fd93171434fd3b9085bc868255e621464a98ccb2c6730526685a7e1473d272ad1474f17a9b9b82cd242cce4c96a8a353d722546b639172de371112e518793be96262b1266796d8792c4ad898b1ac395276889937d286b0a0e750f2bd9089f31c3fb6e0b29)
(br 79
(k 8 14 0x2773e1f28ea78dc65cfc738c9a4a8250ca4d8d4b9486d926531aa36e5288bcc49c1cb2a22324db94d0ca296d94b2e7e3cc58d946d9cf731e636e534925311999fc36ca679965446868393f50e0629e4a4b59fbcc9f95fbf95f7994c88a174328307999cc32442af6424453b0ff296d9114e60a30cbd4a88389b1ca3a963bcb51ce949e6379989bccccfa6e1fdb9374ec8ea774b1ce7992b8eccede4dd4f4ac95d2c9499688cccfe234c553d8e252d91b6cb2532d1aae793a8c4167636cf3292451e65330e82204b9283498e8a11cf47106812869315adb948d52e463ca62297)
(k 8 14 0x12a54a8d031b6c712681aec45e7248d6222f315e979147398289ba937126e63c8c5198f5f17747888b1246408b988a0aa329254a6c859ce97a084451a20512a3112a70ca44a0c5ba0a9b162889b69794bbc30cdb4d94736d2e2ec974992324d4e1b69717654a4ca72f8bb25ca3a9ddf3f040d25528683aa532712688ccdb62ed1b8b85ab0d8e36c9395c484c66db9c90adc869414e449ca5b64a65663d1c30e4f17b79471866dd5c89d2c5b9b66195553955435294dc9c54a2ebb1576da1a4a6573314e94b1ebe3550517651d045b5464ae63111ce6da2250ca5de1aa9b1ab230d55db9c5894f172521d52edb176205364b9232548153b0c36e524ae6236cc94a68a89a4e7e22249a16b112651b547993f4990d51b24b2ade9e7f))))
(br 102
(k 8 13 0x6da8c5597d4f4fc2a4799973f49d56204955d8a936c4cb45467f117a090536ceeef24236e2236c4a9a31f53c559533f73858cfc26de6619767f47e2e15959b6c46a3ac32b298ac61e292b177a5c3249916255d05ce36e462449912e73ac430e1ec98b8e721e8d1929b888ef4e46dc1e0a8f22e8ea0a265ce0fe3d90b3aa547721623dcea924eb364927558c33bd62a71e64e86dc7c969393abbc9ca3a88c3d4626c44a1aa322e74a74479e5764ecef08179a0a8ea2f1f0f3114b90545c54de68ba471f23a4a9b62765668b9c87976931a26da46a7c44feb7)
(br 92
(br 91
(k 7 12 0x11d2b30524c7798ea12569c84fb1c90c3eb236e628e8ae902a31e69f110d1204fe31ca14fa9e47d9498a824c48ece435d055229f311b7413a50229f419089f4444fcc5215448b9333968c7c4f89f23d8e13a49a7c6da5690c7d46545212575987cec6390236d59878d113e77a04a9435472d)
(k 8 16 0xdb2ac88b0c4463e878a340e8e3bd1f9b895c7e4e24ea31ccb19fe0e47d1728e51c3c87947276190f45d3710251c9d660cf474dd272ba0cb593c92b51893909d3071da79c3c88a0a205e71f1318287390c5d769f1174f9c627cd51de8baad7611a9f13f1711b1f13e51c3d8697127838a38784924e631467d156b377851a0a9f0ad77aac83b557647d17147070ae3887551c3db68f24e3a5024ac87a7c8198c51a05de4a476a7c93aacd55d8c31765199493cad661e5c6a71064d92751882a6d1a4a53242d110c71d2b235c8448e528eba4ac87590959aec148ea77130ea4490b3bd02a36187f2530f0ea8f95543d3147622968899da7c8893614d074fa0c4fa768fa8c8593642cd63f88d44a3db6c7))
(br 77
(br 142
(k 7 10 0xee50c5c90942344a1a48abb293788b1c4458ea7292858b72ee2e29288b1e6e1fc31b1e0e2dc59e92c72ee4e9f0925e8c336e6e41c90adc4f96ea722e5b986974086da5dc61746b17a4a5073a513a909a5389f265123d14e519498595c94c9d8f0f)
(br 137
(k 5 8 0x13f47176771532ba5c69e161fe4648d0ba387f4b53ec71e627d7a2ee5ab728e366530f)
(br 147
(k 8 16 0xc327cb31664799c4893e64b1c43e52a090f76a8e970b18b8894faec4c931649d2506b21566189f79ca427c7ad4bb44fb54b38bf410fec9a4894952db1e49518f05b2a1482898d662e31e46504c919323a4941346ca770c78584fbccc99485da7e0a1fcef91b64618bb2c6977789728d1e2cc42922bb10ac74f9174a61ebd0d22acbdac92128d9231d3250c4f96749242bd18ed914682d9652a10db43d3e2656e36c95638ef28f0f5d8c723d472d)
(k 8 11 0x9f0a34793f071375d88f8192351bbc6d929a5a7a4a51790c3c919554ae7e28c5da433f8393f27c5da3c4b9fe2e40c3d92b2345c51ac690cadde45d2b18f2d17ba5949a39659f8b1d86572987d6474a0a5266e2850ba396e5949fd262e18f3f0d68f29263a7e0e2f549778f34e4a3ca61f45176a3903619336d8b0a230b252ef19242ebe414db4fcdc518a182965414b585d1d8e20b574452d2aec7177375b8a4a7e9711e525d22ce0a4ab1c63c6c5b92e29cfe4793ebb27e4fc0e2e594f313d565931718e71abe7997b111c62c517ac93724db636c9374ca61f31))))
(br 72
(br 142
(k 6 9 0x67146c718a74a5ca7166255ce42cab192b3638953254e7f0d1a49d21d297638c740d4f0f18e8887922712648d120e2d146d551561a48d12aca1b1e7249cc72c3953b5d29f)
(br 137
(k 6 10 0x30c4b9765595d5f11f470ce4b8ef47861b44fee717a40d27738f33a491ce63e9f1e70f272176826d893d0646274c5828994c616c7)
(k 8 13 0x43d17176479235191787bbc87d0c51a1f0b23e87aa222f3d12b3927f417789f3bd1a22f25a19174b463cae1759097468acb1e173b282beaa245e862ad1a4ae164e54177d144f98e29cc773a1e2547fa894f4acbb2c31712b88c3c4f622b0b1e162ec8bab30f2166db1e8645c40966e719651a7c519d2a1a16c746874bb4415d2812565d949a7c44a49d2539564e58f471174ce7a29e562ee9e416c35914687b6ddf312be51da26c471e5491db4afd1427f2a28da2d5a4989b08bd2659117a71905a2e8491a2f613421c68135545a4b24649dae9ac8e72ae345da79d1c5dd921b6bd2c6b3171d305988d52c5791675194782962d918e51d31aeb0a4a8b328d7b5932a45eb239e8e3be461fdb7491465897a51da29917a23cb3639074fb268327)))
(br 137
(k 8 12 0x49c4b8fee727e42d41ab898a8cbb40e8eef0ea4e5477792351e4e51cab85857a1b1c4f9de55f2e47c8fa37973b8efb092157e7a4754568adc9d9613ce522de3b0f1b62d49c93923d468192eb31a247b2c8f9333f93940d3eab7388f48d0b0fe77aac3fb6c62a169f639cc19cbe132d13f86753d1e29eb30a139cfe4792eab08fb99a2c3778618ae9723e1e17a318971ff2e89112748a3cb9dc5ed844b5df4f13254a529cb456e48c9494111f293394f41d1ca0a526ace50f0fe3ac758e7d)
(br 142
(k 8 11 0x29c5192eb71461b6a32656e2252e2551f2cd4e0ee88dbc4cd7c5bc7d8e7f1034ae8e28e3e2dcbb8b8632349723ea31d2bb9b9210a38399647d2f490fe5dc5e4e9f1463f927354a1cdd3e166815b86728d8e564d1224992c3294bc3c2c58a28ce95b85ba8c51a5c74b1c5e204e310251adc40a0e6a9c636cc317a5c5193ba1a7274b1e1e45c55d5c6a9a31f444519b628d5228d2ae71b636dce49e2e972422652aa712a558ab6db1cfe7d)
(br 162
(k 7 13 0x4fcb9a3ec739d5115b63a365d8c7b6907a8a347393e47c9f6389f4b9172429f5d9172ac94a8e4a532a73fc9c4f93f8b93f57c8f8391763d0c29cb0a7e2e2c6525769f838c94ad4763c2c1d37f2876f1775fb284c9feae27e7652d2746c95a5c82aee3eb728e41485d65761f58e5054731c94aee4eef1b6ac9174a75e325392eac24a68f0f)
(br 172
(k 8 13 0x51b1c90c1c4bc3c949ce28c9f51d8e87d7caba1f5118e2531727a95b1c94c3ebe4fca3c3ea27f097638c747e7e20cc917b4711abb4785525c90aec63a8d3e4ed472c3178788f27c8ba52a72530f28e95b1cff2713e2529f8384a93e972ee2e27c94a5cb0a3e1e2c29f2ae9dcad0f1474763c2c5855f2c33f8b89f57e0e51d5f5fc95aab3f639172f485b1e1f432629d92b2289f222b8c5c94cad0225c9ca56c74a91713ec7ae94356c8fd556190adc639aa24aa4ea51252c91a433924aaad0463d0ee62acd512ac79e83d2078f58d0b48656207712f4a1a07210c794a42a0d26c2ef)
(br 157
(k 7 11 0x74a72c741c63c3c24e1f5104f9ac98d1d8e87d7c4793e5048f8d94fa8caa25c692536d1f51b27051b1d1e31d274f8a32361f430979f8c947907286c74f86725e1f0b1468789f43c87a5cd219d0f3e89f43e62b7)
(k 8 12 0x4f48fd44a0adc889d2ef27f0b253431768790f5b8978584badca0bbc4bc2c4ba1f43ca9a4afa164dcfe5463e5cd2b40dde4dd438788fa1eb742c5262228e82efd490747c7f146ef2530fca9f44acfe46d0b8387f8f91151d3f222bb40dde4850b4a61f6d23e8b8ad2558e2c61e4a6a257c88b1e862be9fb9c9491751ebea1b1c63c3d1a11eb0c3ca4b1e1616251d24e92222c68f39147297789e946c94a49eba4889e682ce56f312929193da38a13665239cc9d24d9a089ec8490acb290c76da0a58d045554951e5236cb148683a934965364255934720a749b7290a3649b341988a4d7c6a9e74748c83a0a585d22cdb729b690b1d2b0d1d231b6518e977ca48f8952dcfe246a377d04fb27)))))))))))),
    (br 144
(br 99
(br 100
(k 7 12 0x45d3b3acd715b8d949a1917ab9d31d0b78b8c38da164f559207618e88b9476d14dd49a47d147593add4b09413acd721b3b3e9411473b3aeb226d0b98c94539435696e749a91b3613a48a2b4ab23b1b21698adc87ba50a49d4123f4d2770b92d144e90b1a4a1a178147475d1457cc55a30caf5b9177491f35d47350855b9318d89b7489b35f0a2dca323b1b3a6ea2b4a93a66a95)
(br 104
(k 6 11 0x2bc2e8af2b4eb7534a54b2a184ad274a93590f519394ad1d43a9457a3a528a52728da2e8327c3c9531dba91bcaa54528ad53460c77124754d94ab246d1da0d144e52a2b5522bd3b35)
(br 84
(k 7 12 0x2193a878ad8ba1639c74a4a9f2ad37272822256e28e7627d3993a949194a9a9172730f9d88313e41a14aba764eaf276494b78b923868ad8dbac45c85a3e4a45d5a51b5c738af4b50a26c7d255d2214b55689f3144dd15822ac9f518a539c30abc5dcb56f1d)
(k 8 13 0x8f1069715a959434e52b42dd4aca1f2513b87a374516eb895a15a8d15a9f9c8b795bac5161e0d34922f0313ebd9389f758b598a6c98a0611a8bdd44dad6725b55a4449b287174f8b727a9cc9e1eaf0e7448ab29c4d8f2c5428891174fa16ea27cac9129b5a89ba2c74429274d8a32b298c944f9af75237454d57a28a85a7c1e53e872ea98abc93a6d5a28c4fb5c6ba6c6ba1c87abd3a223572c3432a71b1398d843584ab569ec8d9121ad568513e439114aa3ca093e85b2c8fa4e8da8d4ad90db878ad8b90316b0f13b5685787d3c4fa2e5b61f27207315789f2ec5ac445aa8b1b618ef21e4e62f2713f314d88922ead11742b063ae9))))
(br 117
(br 91
(k 7 12 0x879a45e9174e895529e49ba5e8914d50c8bdd50a43cbb4e64a22d8a27c4fcb53ba2b04348f227d12b10e35e4f223cabac89f9492f2f512a117a5ccaf2f44ecee1e27cb0977538988b2762ec91295090f4bd5e5150d45e76739254bd7aa9)
(k 8 14 0x21abb23aab23651a1c2ee6e4ee4e2ee2e305ce8f11d8d91b4d6724bcc325ee79b84750a56c6ccb1167b11a548d14da3e2e23c952367b272a319262976852364eab50eaf1a65d8d32ee5e5149aa7481658a5b4cf611abb26d1e2ec8f296a321acb7392528b2f2b71719697c7c5db9d0e44d1f28b0f2b65d9571793a7c31451a36c387851aedce46c4795b2f5791d1a665ab44793abb8ba5c27c855e8bd5d9754d4c5588952ac8daf54228c56af55232c549471b13e51c4c49c3d92d711e6590fa19534ed359282ad0a56b044f95ad92c460aa67250c65c5c46cfc94c7e2231456a72d926ab1256a10c549aa636a7))
(br 108
(br 82
(k 7 12 0xd32a446e8abb2f48db0c8d89f2cda6688d140c9b618af25ca95ea3c59893bcd7a43d43619ec5988227c8125d861cc8f25d7a55cb0a571b08295cfc4da26795da14418af12ed35e87f599624a48de943fd1439c9576ad1865da06186e78da8c798af28a9f8b91727e862b55d1e73d15b454689f29e4e25e16cb)
(br 77
(k 7 11 0xc31666b8d7baa1446d7a5795961a262f4a9253599391b2372f42e62b50a3a68a9748a92ad0a888c930c73c4eea24ebb30cd35a91bc2a542ee2639e6246c816b8bb93d145e90fb191ba295e35c67d65868995f42c85d664e39c4fcbe6325)
(k 8 13 0x1767f23c65a1e971e62b47b2359e73a1e871de7d0ab8d9114b90b6996222ead12a4fac4ab6588da1ead0f651aac79946a9648a122eb128a98aac519374aa1ca2a4d76445a512e50d2b951a68ddd423e3646d5b450ad479114fc942a497569e7355eb5c659465d8ad5e8bd3e8d328a3caed0f270978790f2ada22d44fb5c9aa4b0fb091146c4f92eb51ae8ddd48dd144f947259588d12a9a8d3bac6c255af1340c4aa6b0f9e89f13e9d09740ad4519d453a145a897348f3aca5512c322e4ba7227cef13e619fc6193f275a8411a47d13e56e0468d645676a21cfe45e4eb512d348faace148d8653451e74947954a8f326f430ad94c5c22ca96b986156631b2362755b0f9a89db245eb4d3515a4fc9c459274f9fc89aa64aaf)))
(br 135
(br 87
(k 8 14 0x9345c79adc8baecd11429d93acf35c8ea9a1a67ac9142689527493746f0a952723c9b549cbd7489f23c719d44d9e44fab4c2a25822929e9a444c744d96f59508e3224acce562b51c2344c342885548252c28527454cb70a2856a2153dcaa9424a9a25ca12a44393ee94450a6089f5193d25e9cc6d3729b0d5bb14a5953535c22874d899176b92f93893cbd394b6b3251425488938429b25e612a54c6d372756e46c326da9d568e31a3292754735)
(br 96
(k 7 12 0x1452ec6d9fc5aa8a698855da9c53a4e5aa3c53946970c532883a7a56564c512f4544adc9296e214978e8a2adc9da5c8f899f44796e5652e53497c9d599289f10a49adc44a9caca763cd61a4a5e8ac329a2063a25c34937acc9d1312f1d5a8b7226bd16e89926508c35ed5c49d3e30d4e3852f4914e89cb68a534aca92e129abdc9d139285ba5d8a9b)
(br 90
(k 7 15 0x97a142c94dd491fbcca4bcd643485194e79bcce426de647947492daa293f4bc61936691732de9a97d145bc743ca96523cc8fa48c326d1128c61adc4dcbeb223ca316ead44a846999e5e96e2dca312667ab6861ec9f9c88123d3f979174d496cbc67c7636a912a9393623d2752a2621d763858a11e89a4ebb36d7ae913723c889a6b2446924f55228c8f4485d694c54d672b1)
(k 8 13 0x9f29c4ab5c5e9352dcc3810f23866a2dcbda298b5d1a3391375b88f5e8bd4590d518b74ec9c4b4a126b1f24d6e2dd6223cb75e89362aa42b51e24aad548c351c0c509d26992744c7494345458e92b67e4a65a4d4ac98a9aa849aa34b114274a54da0945664a3266a6d1a662a6b5d16e1f5422dd4a56d145e98a5352a5894b2d3c8f333d0b18a6888f6492950c6c628b74a5426894547592515d35115a899ae3a54b3f18a748b7509a32d429492f4931e63cd3524f0bd5a2c97942499452957b1b28a9aa264bdae8e94b2d28a45dae8994b3f54917292c2a5493a94939432525e326ae3a6923865b4514251cd53abb))))
(br 129
(k 8 16 0x8f11e43d7c286c94394f3b0a34394f23043c749cced5e30cfe44cc39b8649fc8fab899b249bb0c649831d51451ceebe3244dd5ec128e9ee7087618c9598c35d85db0ca2c75ce274bb272c195a5dcdc8e976a70935da5c9c9928757cbc739522b457a84c915ea9978709529711eb08853263687a7b3c6096153c56d4cab4dc8f2929d578d132576304ad548ad19674a7c4f9f427dc28714e3053e9b27254a944ea3647abf062a6af19ead1525855357c74b4952bb9e8cf27c475962a59eafadc5c478a330c60a5c8f7392f39d3e0fe9727e2e384a313ebd24aa1cdcbf88f28e72ab09f6599256a7447946e35792326eaf23c8ba7c4d93b7193b2f53c9c45ca72367520e7249c97aa6af29d5a46ca764a5657c65d148bd4c5795b3738d3f1f)
(br 105
(br 139
(k 7 14 0x1592ed39514585d2586d24ed2d54963a4a748ea8b1b2d2a4a044fa9ee32ea548e925b756152a53553928c16295952456aa68b8d25aa68a1b6857a6f2a1af4dc2860687856554a53d43126d79a9814b4a1d268a1e4a962ca4b09d22bc54c755a2dd762bde61eca96b8cb44454eeaaf9ccf49c95a515392a53e494ad4b945899372b450d154a4bd3716f5357c7c224a9a284f9cca2a06a671865a7d3b0b)
(k 8 11 0x1de2bd9e9715ea71862d55e33e9e4ee6eb728a22539588f32dd52d709f519962bccb2f56f270b58fa5e4dcb726e5ad65863bc9cabc3ca9676314b58e9494e45aa85af1112d678c330a54b3d2e3849cabd0e47d315391d514cfc7c2be3b372568f8a167a6f4f5b89510244ac44a912a125e5baa5af1b24e49d1f5b98f23f5f619276d8973844ba8456aa59e26ead9dc4c70a4e2752f5b83ce8b1f11da29c72753927274a2d3daf0b))
(br 96
(br 98
(k 6 10 0x9ba7c8ba5ca7073a7e26730aa39d1145d3e5b4e15d9599c8e727cb3112a98eabc4b94f57973898b7116af8e9f45ba2e9b)
(k 8 15 0x236888adb689fcaabca7a2e93a6c5359524f6d579274d90489a4e7d1ce44e9aaed644ba6e9388949c9dcdd6e8bb844f8af27e2e46dce45e4f1d24e53d1d889593851d8b92723a8911e792dac9899271ce30e4e44e7e7f159558e747853ce62254e2e3cd1d86abc4d8e3275e656a564de3a9742dd4738e72dd8627cad166a723dc21ce779cc79a3a8514e8ed2c20d6e9722e7396f3923a4788f8bc9d5e4ad374bc57a97172264a62f274dad44f91b216a7292449574bc5caba36b77091325cbb46d861669720cc91debb21a8db0c5b94f1d3e91b16e978978bd5c2debb8bd2497a9f2d4dd148b8bb4b8e313ebb5391b5b8b7434b1ab31146d8639c8baec93a7cad8991708942ac2c922297a2ebb226b0a7c54ab41ce2f395791b29d3716f272172f1064f89f18d395dc5d3725))
(k 7 12 0x2849d09520542205624d5a23154f30ae12c4d1b49e42c885d4af230cd710ac54d44296e56d154268ca4578d758ce41433713697679312be5e4749ed15cee918a26b613688d254f21369523ac52632516f45428c32bd3ac919e4d48f27aa0a1497a8cad6b847a5ed727aa5a28b733ca9a8297b5e9e21c499ceb729c4296eaf8e8afade26a9))))))))
(br 150
(br 108
(br 133
(k 6 10 0x25ed720e26e622eca393a7c294c3688d728ec249e0e5251243d274da3cac9115c8bb558bba290f20ebbb0a1c4a8c349d4630d2713e529e49521eb2244aca629f35e96c7)
(k 8 14 0x5052329a97e3c535df711ae6894f63d9c73cac9895253e8653da63bd474bea35314b6ba8a5464e75cd423d4a31dae53ca5ced5e28cbb2bd722629d883a7bbc639c686276efa888731c5eb5da60915eb5ceb564aba8e2c66f3115e2f8a321cea50ecea8d3d371115d38897b04acb4463a8b41939454aea25746bcac61b1d36294c7292b518e9554c1c4c63653d31578d75d8eb4c465976d71ae346725dabda6345619a869a84b1122c1252d127aaccc64e35cb512258a9468a4e9554c5ca8aa628e9ae2dd61cec6524d14a447973519396124ee9252cacf4b19d8952c53da7875a4e5c8b9caad4888bb49f4aa52dea4953251869d93b93d545466e3058f652c335acc3c338ab93a6e3be2e2aa831a291739272a45ebbcb1b9d0e39d5d54cabcfd1747869a4447aec74c3d9e2d4488a547932bd22c9aa5447aa5af13))
(br 117
(k 8 15 0x9cd0c9b2b2d30b7ac8b394a845e8c74d9174bda69927aa49592ed4ba992faea7e11e3eadcd322e52d329b8893d1e5499892745ca3a6c98ab251dc483d743ed26724451328e82c11764be1e45d372cd5e45d1e40c9fa1ebd21e812cd4e1c679196871331328c6588fa789d448b34dcbd3ee109f44a924768213b497087112b392662235434ce54913e7998ac44d53e5ea9247c45e2279a588baecaf2229117a6b20679978b72bcbb11e9127562156712753521f2b252bd2cd464c4b735c8b96e6ba7e26b918628ce743848cd442b4c9b579172a2e7177070bb97a2f0f4788922e87a4e9d14610f0f1c3175d9e48ba4e898994e61e911a65d91793a153e25459cf58ed1)
(br 99
(br 104
(k 7 13 0x10f26443d4a43daa2450a5066a2071d4ec9da52a4c9ece47527ba93b2730f15703aca8c5b91b49d46264f34b11f32e06878a58890f28703518a5264d312303ac911a5a1c93a765d5798e855a248daa682216222be921e66295122245862555e4e485a454b3d)
(k 8 13 0x32240c8ee06b213ec526ac0ad6729123b612364293b4109b8b8d38dcc44d9034a93a16a2bcb35914e4d89b1c61e8d9e44ea76e916a4ed8b3948840cec34b5c4a94b1d4cc449ca2e28e623a474a44ab2742464e87a8c478f252d129f6189f43cac9475267227d0f94a832709f3ccc53628c859869f1470f8e8c316f0f16f1b0991788a5a70a1f5315e94145e932757b044ed1d4891d356c241d1ba089f47442abd8246d2720e57b048dd0652a9152103817484f8e76f2ab5d2ee225553547448d3c9acee7245c8bd844c95d4d5233929e28d8a4adde51e87111373126aa1d06063a48116a45e7241e52c120674a174122f31938cf264679113cd2c9c89d74a1ca09414c5ce61a8e36b9))
(br 105
(br 104
(k 6 10 0x42932608a3445de42e3e10e852462e9f11b5491343cc321d0ab70c338497c9e1e21d1b5ba3c2ed3a23d1b5491b32d2243cbb1329cd950aaf)
(br 96
(k 6 9 0x1c33725e61d1c4493727112489312272f4dc5c8ba1e49d31488e18e98613f0f3bd36a71322f512275133e986b718636cefa38ef9394e36d6e8f)
(k 8 16 0x8b8b79788f296366255392aa45b97a891665b8b72bc57c6f3221481c4a6481a6b5111b5491342d13411629e88f54c999788f9294628c8565d2443dc638e8a112f32dccb9b84de5f0f42d1347d6423d1b5488daa6c22d6933912f5d9625b8b72464e21d274d89d4dd5e3863e2a4a78e8cf1b72715eb0cdcb78984cabccf23ca8a9e3629eb32dc46d1d48ce41cd63591c24ed242d55e6298d2053d5996f618bba49c88ba36b50cf8ba75d216ee926eaf272d71d2a758cc426d6a29ab52154217a855289f4e8890db5a91742a84a8a64598b38ba75d2584a4cbd3916e6aa73172c251c4ca28a19791743a2651c6d532912243962284899629130a23ebab52c24da75d22c55d18aae9a438d2259ac8b327489ba4aca86522467223a23c855093a589b4529646baf489a053311)))
(br 135
(br 87
(k 7 13 0xdb3024cd446da5f4908fa99255c93b4be6f591c28d8e153ea6cd94da88bb306b233d37a48c510b851b6a9526c2e914d2745257a852a5c21e499a88bb30d4227cbd1b7272a4bb60ca46295236dd2276cf5c9622cd652a57152583391b64f8c1584add3c4c9833d77917183294e58a2f5395b8d70d6779b44caf4954dc445b922b2870e150a4452a2dd39528a32666ad1)
(k 8 13 0x995445865f4916f5917ab084fc1c4fc9d7241d2f1aa53d85532913294972186b9ae89933c67d64e6264c24a50b11122315497096233c83b6d2f5646da8d73390b93553e23c9b5b88759ba47098633cc3398ef458cf54871ae4b3139a3b0d470329a4bec223ca3a487933eb253c50a3a70d64acae6220e2a3a7cb724ed506547a2693af470b3dd256493ba497a8e8b99eb99c88f28c4f93ae925e889d2a11aa51ae46a98a5eaa65220e889116a94630d0a9f2222e5464bd1d8399e871c2a29724bd1793a3c23cf242952b768aec275c2194852753649d72275713458649d4d26e41b849ca449ba0e4ccce9b2724dadc24d72194814daecb31294e45a4e48e4e6cac34f89b28c89adcb338c1474f7089f9393789aec5093e488b33389f2c57651b0d1e3bc58946e32cc475364a64ebb1de5e945a4b0d4ec1))
(br 141
(k 8 13 0x13d29c83a6ea38e92a67a89b3c6ba0e44dde21d1367d3c748e92c6d2444e90deae32d2216f5399abc459297793d53d47a98e12c62e8f252384b9778b7516a65a5398b89b2bda32f19e538e120f614c56a3a49c972aaa3a4e49369222748c570a445c9d2b557893a5eaf28e8f25ea7518e9384a39cf4154c0c4d8ef4592b4bd4649d4e39ca6a5291bbca696753344b49de3152317579170d685514aa9d45aa5f391c261a0c5aa2e42a451ec1)
(k 8 15 0x2456119ee113230c8f778e74d8ef29d8a33e871124e445c2245615cce467cc47789b41d1e23edb32c9bb0d3e2a6ef26ecb25ee353b044e4e93bce71c3174f9073bd1e3a4b11869f39d0e3859e4fce922e8ecbd4ebb24e4ddde215c22acef54c97a2f3724ee3bd8bb1174f92f5dcdc88b8c4466f5322e88a3b61b48e126eef0e13bd3eaaa3b7b18a314e14f8e3418b98eda4924dc52a22e11115ebbc3a92a9b13e71b144c8a174cd52218641ba4939733918a4dc4477a4f315a89d4de66af17a5d8c5489354e96a24ee71ce5dcbf1662d5639d0710f2747dc624c3391ee71de9f6a8c323a9ccbec2a322e5d8db2eeb2b091712359708e1072d1a48acae4e119f3b1aa52c767225ee73bc73a7c5cb3c42abe82a9)))))))
(br 142
(br 96
(k 8 18 0x1034448198f5909f8184fc0e4f4122e868db22ea3dcc9ec7d3b276e12aae9444aad261e4a55516ed33ae6625f111c3494c5418182ad244ed8ee91b72921649607419392f25274c5c97c0c519d2c78dda450e06939a61b4a94350a52457e0645e365a64eaf2066dc3c31e1e564a1a8cb181a7e4a112c71b7990f34921ecb9ce5dc96ca3a487dc4cba530d13e1eb1a42aa5496283fb1c87a9c345264dadc75a1e26c8981a7daa36c7927a1e7326d103cea2243ecb710c7318f294c34639cf495ace4a195e27dd652e36354eb1a2af236b7978b9354eb1a31b738e714981a7c8dabe4e2529cb6c6ac0c58652215259cc3492966aad24d187d4485927698d10c661d246da2eb7149949d29729286966a725274b1e1e16e6b13e879e45253f2f44dd639d570e15bcbe3745)
(br 84
(k 8 14 0x5a9762ed0a3bd5974868c0c74b4ceba48c72c68dc0cd33ae8235c8daecc70a13ca36eb22e8db4e53451456991f638c799a4e26abb142d315ec78d9031771b25e939d7496485d1a745254579768570897a84e11a7332832715350c6c2862eeb94da44986d2155e43e4e38467992495677509967842a1c77a54db33d8c5c9ce5da2c6898e7917255abe0607f63b9c5d89563abcb09465c8bb708d5255a3038d8c9095689e442abc50d5f1b7594546c87a36e1236d116a9dca5a739)
(br 90
(k 7 12 0x236a886d436729921e4bc34aea959ca444ca9246e5234eea66549a29995c46796e63132a4e04818959a935d4a62794a436aee72e114994a22a28a4a4caf9c828d113c8c54595f39516063bc81947398d8ad2658eb92228788dde481a93111038dcc672b1)
(k 8 14 0x68cbc64a7c62aaaaf0d16a867b26363464ebb0a38189957c3c58932d30d13c90764bac5990f28576142bb64843aedc246c6899243dd2bb1969d9c268b4d23450b12a935368c5324998185c9a262c0d46324d120638da286a8dd6254d11628893549c3c2a9a2444d536a8b031a257bad7621c950ec8916f59236a31731114b31638d11622dda38d15a74dd545698ad3845058e40e92c9428c52e49a98a52c3c73a4a2e53e538af87a8c3a55e32d4e254b10dab9444e1346060f3032be1ebb1aa4d572888a3254e92e462c46363444ac461e2374128abab464ec710dba8b35d66a344956489f588d170a22eb0b27085925535748c768b4d2339))))
(br 148
(br 108
(br 156
(k 5 7 0x9daa421da2a514a28e1a1c552b52ce838878bd1452a8a236ba5855228cb586d54a5ab22a54735)
(k 8 16 0x34d1341c50e7a97cfc86a2f4b20e89a5e1d34529439cd7024953f1df551873520e9eace89a5f4522e59ad5764f54d1de95d56de44ceb2265918689af461a0489b450a35c98abe45e6ba715fa292faae44cb22eb528aaad3e96227254d468a94852e2b554c6c89963186eb44c42b4b59928af44c2ad444f9fc5ea6c97aa56a584ac9e6979d35d2b22f702584d1aead33d1a58889b50d34b0c954a5c4d1147b791ba593bb1e34b1ae24bec35d2c2688990ada4b7913b692f3e94744d7351aa91317261bcc4eaa2ad9ac3c928ef29487a6dd218f11a592543d1b978af41c63c451b518a39af2f26a8d29e68b9c77d06273316a528b551722434aed5483d1444e8ba16096922f4513ea528697907aaf045294daae45a216b1722f1b988ef27c656aad114f8daf6a25b4a5514aed568327))
(br 147
(k 8 13 0x63b1463a363acea62d5475b547485cb1d59608e99888daf5494edc2b5142748eb2eda236d1ba091b45d829d1466d9e63165e385418daa46091729ad3898c72dc5bb2c48ebaafb9c63a6ab3dce364ec4fb1e0e17b73186799d34925f3b87d14699923cc83a374523686b148da76d517a6190f46d5e5363e73a775560862cbc5dbcc9a8a363c1c42a6a2955e2edce2dcf38fc6d524bcc734c63d1457a76a9041a2aaa26daac14eda47791b32d0d17a86c3d821a2eb2e657c3d3a21edb43487af56b510af5491715ea9434b6a8ad12768ba1ba16090f34dc25151ba08c143ea339)
(br 117
(k 8 12 0x2770f21a54ce487925386724fea217b0f45e8a4e492aa4b54395d2573951d64549822dc9d95f392776117b4d878c1545398889d139609e49ca1e2f4b03cd15825756a43c3ca7f071425e95e73a3f1b548c11e457982a99ccf48d90f2bc8f8b38ba7d82344e79c870af4b32929f5a90f45c5261e8ba7cb34e8a495e5ec3c57c5d1f1af1b54cbc45c8da66a9b49734ccb0d2eba494bd0c15ed4c73b4535a28c12cc5cad6a313)
(br 141
(k 7 12 0x4442f4c9384d114ac71c2d3a2a146291392963aa861d5497b54c5ae8d19c8bd3bc98d56a22dcc316e89dcc63b9ccba2b04779a2578b3698cb638ef186a344d829d12b4590f59887b857a638e139c74c7e8a304e19c9111c2bda8ad46b8c7384d70c13cd3e962848fa94af28ae19e8d738546504e1142d71ae57d3e5e18268a6b691ae609a7451766b8cf69d7626a9)
(br 135
(k 8 15 0xa1344c71c2c0a92bb15e888d142ce426dd24d561444afd8d3f5c8b725cb9a22216929f13f17256126929da2c88a92bd7085da8435542b92e630e3e3a6929d8a15eb868a1331109fae89f9ab86722bd2f12f50a7c4fcacbd185a6aab111c25b95ee92c26a907b9a929d867b6e221b70721d262655eb9a8ad44d5e692a0e34e5e5cd3b1ae63977072b29da26f3161345a634e7f2fae92538450c1c70a772fa28bb47c4d5c2af16b3b9caa45b850b856a28ce95d9494458e4449da5ea9b48aab84285c2b51b6649a2428d14b9135dabea216aa11c31f4ec5dd268a9d2c22f5c2385722e3596193747e264f6762dc9db0c27e4a526aa4369b4b1c22bf4a8516e4d8c54955e1e4bd61a5caca26a7aeea253c5b69eaf30ce12da62cee7244c9c92ec31b6e1226a58db498b950dcc70a26bd35e25cbb7093d61d244498670cee8ac1)
(k 4 5 0x1c251aa4989af111c2529af13))))))
(br 136
(br 156
(br 108
(k 7 10 0x2bc58a548513d469a64d95d237431374a95d9ea3498a369bd2a944bcb18683a8750dae8bb30d2ab52ea5d485186b54a959ae8a54c6e36510e28d1a528ea4dda5187752d52a2e553262c7ae89dcbe1b55)
(k 8 14 0x186a5262c72ea52abc6aa8c6a895579312bd8e4bd46911c261a144690a5b485b28c329a9f15e75aa9aa4bd3b62b043bec64bccfa7886cbeb233c9ebbd43988ef9dad4678cf5a9462da9116b3d28c48ac576554b530ce10af5bd3d82244c32974f10e4c972d763c6c1b499b288d1d6aa28daa136b91a375254434aa4ad5427d7235d62d518e4ca94f22b49510dbc8b631d0ed50b3469c2a1a952225ec11a23cd94d51a2a54292f2b26b90760d7c61b8495d4463d0c4f98eb75abac97863ad6621ab318d89f1aa7913e91149b29aa852bab5758b74dd2f51e66d31494f5551238175885304b29aaeb25ed7b68aead48fb5461d948bd56b23231b4ac6dc7e9e4cc68d54a8d76770f))
(br 108
(k 8 13 0x4bd534dc89a4a554cfa8ae4978b6d6656c32aedbb421378b2bba1208cf31d073119e528a5699862958f3b262ab92fa892b25e46d4447b4c97d0e7e2bd1747e96eb143b68c7256ca4feaa3bd4f28ed30aa5b74a4ad0b81113779a7759e8989314adaeef0d777a6c98d0c9bb4e9a257752bf652a695d568233cef2ab2f0736bcaea31b23e52d599591747c619af9925e8fd767a58d59928eb2a659cbd1b1869d9af2ba8c3c5c98e255ae2db410af63cf51a2b2c721eaf29ecf17a5798ed74d8b53a55927aacd7431e6369a189f33c4fb5da628f1319ee72bc4ab5ea333)
(br 96
(k 7 12 0x4ed2b25e95d2d572573f2627795917749978e195d748993b918c39594f44caf97d44899553be62354a4d5470d1e5f692265798e4dda733256c489bab959526663867e23f4b24b3f2e2a3cced2296b927a5ca9b59136a1d26ba4ac46b9c4f96f2fa8bac97a9a385693c94b25f515c92f4cc6c97a4a4969a385592aa40d3e5997b2f29227d732b46ea30f)
(k 8 11 0x2e4748d533d72bb25e92abc355771b1595d86bc955f0f25687a364be66d30a12f4f2256d5555724cbac978e96393369a0631dd65d5653a69a3a6822e4e11c25cbac70c3e922bccf1971b25f0f21e61a763be26d31721ab033c92f4cbaea29d12b81a364cdd6264d39e92f4ad333ae925348198f3127a8f8d331c63c6e62e921e57c6dc0ceb98ae487a6650cd327eeb989333ae9b5909b564e130e064ad5947e1e385d749ae9592e49dab32f25e4cb4c2eddf1b132ac92f5cbaea2b5))))
(br 146
(br 156
(k 7 14 0xa8ac3350af4390323e87cd546b90af5cac48bb848ba1e45e6ae9046d6457ac48bcc48dd45722c487d45316493b7490f709e446dd2851d63ad22aca8a43ceb2971b70836e07411d7613857249ce174aa4b2903ac9b64c5277490358931918b2c3c8bbacd324f1ba391f49c81c1d0da09171472715e77c0cd39db0430d46588c1262b1a484fe4438947612c491a37415481e994a09d48bab66ad9)
(br 108
(k 8 13 0xa6e448be05a1276758c4d14c4e045ca8ba15093349d6209be09f4b917345608eb2e4a28aa81306c34917a528ef14a42aa50dc891343d33226759c6c22ad0d34a42e8487a1b6115686e4542605755887d22687af4baa8b4960d648990744e8a40c9d216898a94ee6477e3489d164e49dd62aeef28eabc4c95a27631dec6c9ceb0e7898e774d1637411a6938bb294ca1df13b093544d5a54d0325e588bd51c3493d25373125e49c9faf4645aeef2ce36192ef266b3147739356b99ebd899271766b994a3a9761113a3a6d2b8691349e1640cb926693a7e9f8394b162d712b5cc9ca9a6aa3c4cc1aa6a3bac9ab4a42d661f51)
(k 8 12 0x93c0c75d248788dd064e9dba48198e3ae921e4548f2eb10f45eb2a0887aa692d370877a1e52606bb24ec72a643d03aca92a0b4dd244cd331ceb98d1461a7627f174ee624ed2734c5364f0f46dd25c56318f2720eeb1ce77c6e823ad031276491770d24859d6564b1ae60741ba847e1f5923623f0facba418b2f879922e5d34922e8d9d73123741a2b0443eb24c90f20f41649031a6b198889c0d0f236d374959236c923687ba50a2847595ec924e87ba53a43cbc9a68521f491372e61e8dba481a37311de938b98190375d058351)))
(br 156
(k 7 11 0x60d146c9833b2621cf451b34f979314a8e71b2eb25f31518951ce6cbac6cd8c6bd3c6bcc5631b236609a64d468a62b1758d7254b16cc5c6890f6093b6c9571a73b276d9b78d99985196ab930451b66a32b2b2579b2566622b2af1aa52a6aa336da239cdb344d9a88d313ec316aa313e63b6d822953524469ad4a922e35676c116a4fb656327)
(k 8 12 0x21e5dcbc4ae8b4d25f351033ac69c9e8a4d45754593d35b3591764c9756092246c992ea4ca466aa28eb34c48933350f2acd15a249d2b24695dd44ad9499d149393246d97356cd445a6ca2e6a25a4b93268a25eb95a897da4c928ab96089792f479a152d0b1b25ecb0d7b29435856a46e6aa328ac16ccc42ee8a6c9456489bb04eb8b842b8451996d93ae461a7755146d98a5d6aaa2b0483aa427cbb60cc4a294f9893558aa25554560b64609b2c993d2416560c8c60cae065454525e5cb04b49c23168aa98d8c128dd741)))))))),
    (br 140
(br 87
(br 141
(k 6 9 0x22a5dc62a9dae2e6d7246a767d3ca690e5ddae4ad2e21d4f1f069d3e3e11779296b553cb5d05af470da4f482d44c8cb52233d4726441a9cc3b48c329cb9c7d464f56b27)
(br 85
(k 6 10 0x95b9ccfa470712dac96b4adde4cd2b73d1ca894a135164ac8b4395154e0e4ad074b951434b925aa8d4e8f1f0b1d35538f94f47d539ea6647e8f1728e9992b6293a2e6ef5d94d132d52e482d4e3f27)
(br 78
(k 7 13 0x4cd3d49c4c8995190f41cef51e962830725ca735ca7b9c98d1e664ecb5b1c545895b33d152229aa2f33b08c93545d96495262a914ea3cd6a651c649627517ea51324acd61b2d29a32cb31a6b526ac3709255491726a92ccca1a63152a71f648cf1cec95c8d55049ed345cc9563211256a8c922a9930ea0e144b5ab713689dd4cb224a61b2461ac64222299986b10c652a661b51)
(br 92
(k 7 13 0x1c46d8fa6d24a9a9259ea44a4a1a852ca2f64a4353d9cd449caa642871162c999935a090f9287136cb321cfa1b4cf10e854cc54438da22c7d126999aa1ac118a4f4b3a487121e6a36e1ab517a8290ea9266708cf47d47a083e90b412d61a292a0d1cacc7e0a4564a4cca1ac71f2835b2c7479a86ab848ba4ab12f53524ea3d067b21)
(br 71
(k 7 12 0x1210c22f4f24ec8b5aac45d8795a8b196a2ae111692aa48aa3e2fd26990bd30e8e2ff21998bd30d4e51d4f8aa3e5e54722f4d62887d1ca1c9c58c5d775328e99911629078ad84c7a9eaf8c341d1f16a62b5e8e454a3b15cf0d)
(k 8 14 0x1211766916a7122a136b5254f224c9530b84369591b46190861282519f62a0ea831c4a69f56ab110e3891f0fa7121cb38aa64308da42b245191f2647d5881ca549b5d94725c4da647d4989562b049da4a8b9154c96545869474a530aa49ea8e1f62a20e3e49d7626c8b6287b2659e1ae62ccca79363d916a721e8bd6cada0e50e9ecf2b26d9171f39d4ca8897ad94b5de6691987a193339ebe41d5b52d432ee64cce1e56c2aae7152625dd444c5af3316254b3e9e564a5282a79870728267d05a7aa6d729e48eee67a9c54682978f95915258a9c64a644c87158ccc70d0460b0c6d94ab5276959215d9b65369635c95a6c07c320a43d4b242e7538713253253e664e6822458630cd75a8ec6b8829f69e53e6633d325a921a091f52d87a7296ac8d76d9335dd4e8f0d))))))
(br 84
(br 157
(k 7 12 0x21c9717269a9c5da4e345ce39e0e12f4753dae8f2163254e2e56629576ef1458e9754c459c8451cd659d2c8ab6dae54c93c6d2252d2136d7235cb328e93a3c599dd4acf172594a0a6f0b14f15183336b8d7698b128c458f26b678ef29c9a9ad764ddb69f26e5d9576789d35cb98a97f30f3757c87d3e1641cafa0f531df6118b37ad95753c8eb0666bf)
(br 146
(k 6 10 0x5e4aca0f5b2b3330a7b295399c9c41d1739975409aa3bd571d102458a74553aeb19e5dc8dd3ca5cde16584c533eca0b1a7d062a23a794b49d99b5c34921276b25d48ac85022ee93b3e82b9)
(br 135
(k 7 10 0xb2a44a7a2eb122f21344a2a8647e7247cc13666a39cc199c7445a2e22cc12766a4d54d9bbac8e8b0cb440a2c58b4d225654d28abd4753629a9ad14a2a754b3128e968d58e8b522e9b272b25e9318e840a9c5fc5cb54ce6ab9)
(k 8 14 0x146d722e2966e45d156bafc5ca4e22ecb36dae8f2ae19d57a788f29e4ecf14f4cd4a5c9aeef0bf4d89726c878e9313454a1ed3529452b6d7241c8f305d622a5ad0460c754d6b8812c66493261173150d798982c526290b644290245d4a2427d828eb4ca7752491ae276fe4769e2e4a5196d7478d7779052653e2e4a734499678a707d6ba2e9f172314cb6ba3c6ba36a38b3264a793b3c35cfa2654aef198d72748b94e4ca7c6bb3c5654a45d7a4ca3c325b22653aef24df429d3e478cb1226bc9d9e41d371ce6b8a58bd95b233c939de45d274f8cf4ba945d99e8713e6789f98a448693eeb13e205b632546d7135408cf27e0a36d7ab98f92b344479df270ef52937311b65859e77ae4a08a723db633e96d7a38d72f48fa3c26487485ae9f1aeef1778f935a7b3e168b))))
(br 90
(br 157
(k 7 12 0x43aec9b976a71764852e27ca55394b5155b18659cf4c59bafc4b8b0a9e9e50d2ba3b3c59aee4cd4e294a7ab8872ee6e2ee8eef09d4ccc55f8d52e468a1aa5678b128b1d162a55d896afc62dd496cf44fba5870726ea79652790b45547c393d11f474b94b46c9add4bca832117e9097b3dabb5c33ca79e8a71a6cfb29453be8e35e6727)
(br 146
(k 7 11 0x4dc4ce04589f458a446ad146aac624533a79895668aa5137b1941a285fcdca9c5eb2c3222355a231532eb266b19633468a315571d17e4f8cf19e99b5e9e4d5338390727cbf9b95d4d4aed661eb914d5667a2bb3d2b2cf316ca2766727)
(br 69
(k 8 14 0x24e61a7c8f35ca9a361c572cf26a474a6dfc6a27d1b475419392767870c844c94adb5c8939af2d2b26dcdd411866bcd6a649ca7172d721d471f1459aa3a445234ac67cd6ca54cb928c95a46b18fb6445c35c1d1e49ca2aa78f165a2aa7175389d28c8f2a6a76b92750c47a3f174b8d726e6bc7c83c3c6bbbd0e35d451732767cf48f9ae50cd790917a094554d4f1af439a953968a59ae699aca2acc9b50e6e35ccf95c2c6890f36c8faedc223ed336cacb3d7245d2d2434519f596186da9c8fa5ca2a42cf2c2ef938bd384b5a5aa19ab3d28cbfabe67d2c62b6daf47)
(br 135
(k 7 13 0x145294b2c7447b848aa7251e4f8719e599476193727ca717e4f8ddd6194b13550d1866aa3d762fd3719e8729ce649c47ac28729d472d2ca53d458e8a726dc2565864d5395c8cf23c9f93b4c5666e514d5222b99e8a72fe6a23ca723a61b4c6d9867396d8c4dd3e2cd4e102d328d0e2e52ec12ca4c92d12f3512f37758992c431a1d8635453b4c83b0dc213f355c88f27c599fca2a5ca3a8e4e9d)
(br 58
(br 212
(k 7 12 0x9f3bc8ba9e23e0e3ad1d6ba4e47c88a82d718747ccae451eb2a08e1445599e8e14465a2b4993666a30e9b3726e7799e564bfbc9173ad274791d38470b6e3e535392eb11304fa17f5d26a7d13aeb4b5ae1b447a058b5328270937b18d7a792d93c6c88962505330d)
(k 8 14 0x2c3352cb1150460a42a08b136c6a9733db18b114b1117341a7b5c6094a51d3d296c6c33321b73dba91f699174b4abc7eda4f54725b1fb193d27adba7b84b1a0e4f5394ceea6c8ab21e5b1d28e9992d5d54647d2d6d8d54b67a51d3d90c9c53a0e237415344e8d560db4659366dd8c65936445b74f6b890db458a7b636193726f0712f170f24ea7ad77589709d3f9474793da7b5c36d4e4bc7c4f5aeef1b64dc1dc258d2d1829cb550d0d39cae48faae3a4cd752eaa3292db1aa96cf4a3c864fbf1ae8e8d3cf8d7476ea25d5b2fc6b9c293dd5464e496a2b8329a70dd5624ccd526e704bd6b95353e7c6b9fcaea36972a7571aa96c9e7a4d458b5c6b94e41cd747b85279085fc5d27176bfbbc93b3eb251c6ba674f13252c7db793))
(k 8 13 0x7f51c619665194f47b5c35cfe35d47cfa9c3ae3e58c9d8b8d7a3a5c619ae51d8235ec75712e25c8f678ab7795353c9c6d85d4b89d0d28fa9e9e56435a1dde264973459e204408968710e6b92e6314a4ca0d7e344539aee14789d4746ca0460af4409a2a51826293a9908725e3e1cdde274bb4f92d274c52471547b875249049d057268893609332445d8889735c49a7c8f9264fa9dc22ac9319e4fcd449b549ec448f9762ee662ee8e35e2ae1408b930c90d154f1d288c9c5d9a6e15291511e31a74931aec513acf4c8e924c49b0453a9e77b84619262edc31118655a6a2e5aa30cd9888d729dc28126e8b99e344e18f8a733e8e25e66205b2a50c628c9d8fa2a628d767a672630cb9182275995c8a79b92747d47a9a36e11b25c92d26f3d1b74770a04619ae5657234dc2a5034a953a27d8a50527678cf49a67525f))))))
(br 81
(br 78
(k 8 15 0x51c779ae54d7f3720e9bd2c7392b6b8bf609b3331c247d864c8e153c5473a0e709536bcb45393e30d31679074dd7e23c878f883a7c4fafc6ba0e9ba3c8fa1c4387ea70fe1c738bb4f8a58d570b0cd74c5de35d07678d72e4a089982a7a29535ae9359698337277075f8a71aad714a5893eb98f99c4590735d3e266c326ed71cea7778c341cef27ca78f858b5c62b0d31678811244c97c8d9d4c120a88d44309331513e53c857f571568f8bf6b94747c53bacd7618ef485c21dcd717ea7989fc564e19b94f3866a5966230d334f53b29b31a88bf1673b147aca76c32cb3114ee196898d1c6acec5c933358a9374c53b90c3ca0959506665368e4de7a614679935d1326496464a04aea9ad1a889913f5d18b7560847b0cd129db26151f173051932535642594cf1ab1f4f4acd1e5b27)
(br 150
(k 7 12 0x73d3c4c4d7868e76aaa74717e6b94f370ab33d1ba78e73bc8594ebf9b8ab4de3e3bce1a399caf9ae8394f3563e35d1fa38c3216bf13e6bc7e6f872764ec95b5e9e2fc9f2c43bb144da9e6e4ee0e54d1d8f847b5c86b3e8f9f10251d1e39c5298747868772fc31a9c61a1c62a7e6e4dc87b08a5474e16ac3c8f93e2228f0fa9f5d877d4cd5679474dd4f27)
(br 138
(k 7 13 0x354bd28ea7b8425d72276b926ce1308bed5d1f618cf47d4e162d741d1f33870ae46a986b1264f3752825e8d5649412f5620815c9f4c329c990b35c9846497a91338811865eac4993cd4461abea3867b5e9e4f5318fc6cafa8e41d3e8fa1e1dc9721c8397cbb90f1f43c6aafcfa41c73d3c6bc7cbf1c25cc3d4e5254f4ed32c1)
(br 108
(k 7 10 0x61cdc6b94f1b24ab92ac5c8cf29e4e33e768ee1429eae3be4e27c4fb5e6e4dc8f83e6c5fe6e4f8bba7a3eeb0e627ca54790233c93c963618673175bea3ca7c6ca488a81a9905b090527c6b94f2523f1d5c9f435d7293)
(br 144
(k 6 10 0x30c589262c63e611b4538da324beae4c22e463510c3589352c461d65722e5c220ab1689e4bba629dc6c958ef41d625399e294acae4c98fa2c6491f8288b6a8c34a8acc7e6ac1)
(k 8 13 0xd123a2e4ea29d1b42d94618995e9930508f2ad86155a24c8b145a94598c35893753d1b5d9536792b53c943d8bf46ce6264ca43d721d49f47b146b8b1778996797e4c63e29482a7ab92925eac4aa47c5c9a35126a92e1c5c9c31b368b131458b3c9ac7eea172d728e52c9c5cb8433d4b31ae85c9931f0bd3ca36bb1c2c517a70a9d0a33d1f18a5ca1a558850eac516305494620cac52acab511621d5722f4b1479e435d7247d1e55a2c5f92723d9e5963f1b48ce44f8992fcea264d5588ef27c4ab44b29f5762551f23e9f26b0f23e8b0374763e99266a8a727d448bb0e73eafc45932d74989bb9ca991b4a9479abbc9ec3c5ca36868eb9bc7c49afd4e1f48b29d8ac1))))))
(br 108
(br 158
(k 8 15 0x2c4c30bd408812c4e71d14a9d97b652c6a8c14889622c4c3528c3a2a74af9119a963a088fb290529e75b5c93a2eb326b312a22f69e666bf43316fa475654168a23cd743c52c7c45b3f16b923e22f4f47d4e77aaca6a769aa22295112a2b8af5ce13a889a2a52f6ca277852229de6ca6bacb8c5d6230caba0cdc7794e4dc67d5f362f4a5c28e749c6cb989b83a6e2f33b23e67b5f0a43d4f758d757ca6c7c6bd3e2e29c8bb4cbb1165db3e8753)
(br 165
(k 6 10 0x17f4ecbfd1c4f91f3717227cfa2e5274f1ae9b91e32cc5b5ebe5955ba7c5c3153e51597071375856629b3761c3c22dae4dd66ef1ae41f362947b27698a3c4b9c4fa1aebd116b3498abae686cf)
(br 74
(k 6 10 0x444bd0c348a949390b4559229507a6927a0861d7e6b2134a8d93a4dcabae89d46ca0cee8a54d1b8aac48b99241ce7445d6314c9162989a34d2635d18698cd54a27d377526e57e4e8f8c349d9f05)
(br 88
(k 8 14 0x222a0d75152baa0c9488e64a8a924855fa19155d6838b172399335d51e34d759291f23e7323e8f4591d50492a56812468f9cc8eae4a1a8e8fa88cf1029f2a28f9dd145295d929655c822d7449b44a6a832110664a0a81a2a744f94e77aacb29855294d504a3a2cc1a83514ee8a3074d5064a39c8129d1f82cdc9d8ad11f4d4754a44468a948e9d6ca115932835122c83cee8a60c9de6c5951e22cf6389f5172a27495fbad0e4a27ca7102cf828c33ae2b53102a494e2cca723f36294b31ae8f11ea73e9271b)
(k 8 12 0x1151564eb248d8afb0c9d54c73c6caba6a94408ad0ca815c93a2a661d7c64a0d3352cd4ae95b1ae83d34a8b24afd068a50d514ce4a2e62a29ca59aaf4529114f8a0a7eaea38bd1fc39a7c8fa78c318a7f2569ba7c2baa59ba8e8f17250d4f4f7388f2ca9f11d4f95da7a9e4e4acb317aa7166a991ea524e59a759e25cab0fa9d2a6a70d79a94a91a7e3f0526a24e0a4d5022ac40956bb13ecb18a8bacc17ebe41d5f479274f9054d63ec3528a72cc4795651502a51374cd0747a3e4fb0c55a3645a6d7ae9)))))
(br 96
(br 95
(k 7 12 0x13723e9b93373a9c499567d3444ec5c2c50d2ad4e688ab3e8911f532eb1764de629b13e47d171f42253e819a8754f62227649cce0a6a89d2667d267432a2a79d71f4cae44992e4d89d3e8b326e2e2cc49ae532d71265d732264b36a9174cec25d4990eab914e73266d5a991f4cca8c3e1a1331f0913ac5d571d)
(br 135
(k 6 10 0x3b986e723e998bb8b9154c89552d869f25a8a935b093d27a90cd66e52d478694b48572324e94853aa722ab08bb2066e24daa4d5155c88aaed3a87172869aa53535908b9a88c354e2a97)
(k 8 15 0x12b1dc4eb5c6b9668ba5c4e92627493438991336b172a390f0716259c5d2e272a4c344b9a6474875dd4c22eb245c875d8bd68cdc64a0b1b53c7c4557622dae35c6b977170c68ec9c55a2e5f2a68dc7d4e116a72ec95aac24d6621cb933f535397dcf4f0b635936659766d97f2d2a9d3c5caa6e725a2a79f2875773cdc55c1ca8aa69bc7c58aca8f8ab99c9d4e41c246a2c52569b9cf0b21a36cbb5c9279b96b4d6a71f45899c1d270d540a6b1f6191f1b66ba4e1bdac1956285a2a7920e6326685a2ae74c89b9722ad171f14f9b92da99730b1765998b5b12a58cce2e9f1721453e4d89d2c49b0d64ea7d8626da60eec312ee75594752c9ab4ca39053c867b5b5c5caa68db9d4e2647d2168a9d49ea7491a76a75984f937051024da54539371508bafa9299cd576ef)))
(br 93
(br 78
(k 8 13 0x6497274c84749648aa5487c348b9ce4dd315f8a530d3e1c5de49d9f8b192494a7163177591f3ac58992919388f27cef708bf32572384d54d9b4a1a6e3a54a2c51f619352c53d4857230c68cb5159d8b127ccf19f3d47e4f071de49d1e4ddd249d375992151cada7b454573e27ccb0ce8f198ef23c9f35917156eb125a1ae57f5f0ee47d4e478814f8eb5fb14758e9384bebe959878eb9293524f25cc9053a474a0a2c505308ad3c96548ef68a26ce120e9128f998a96138444a4a972b35720b27908a5222b926e8fa5c888e758c3c98d5c889d258c9ea230d311627099e5b33)
(br 138
(k 5 8 0x3ad6270883a7c59a5d727d12f251367794727e3ec31c26d8a9a4592a7)
(br 66
(k 7 11 0xe11727099c5e8c5709e4649a248dc28b282689c2d328270c6c36d02688b9648c92f440b4d1b48d44888bd324a5748e127db62e60a2e4c95fce487893b6dc2688ab6491113ebd355d32d0b9384f217970c7c5cd1d0b1d351458e13265a3bc5cafe3721)
(k 8 14 0x36d3144438ba4d1172e10ef4d93e22d0549ac47797e41da62bab1a88e729e362b4891de83a9495458b90b921d444d572d316227d255c8b94da2c70c6cda4ccdb12a3557248c34d7d4936d6270d145c917495626d1365297270d74f3211aa295624a84fb8427d62eb15b1d17a41d629b36893ab44fb846ab44528bf4d92622d3eb13ccb47096217c8fa8e970662fd5c989c25514e529e6c64dcb928e91a3cab1d29e90542f6239f27991ce77d8d1641d171625cc3ca18db8fa8f27698ef29c38afe362c492e1c7797e8f9259ed8c828b92ae7a23e3e8b0ca5c956d317e53c6e722b4d1222bd324588bf828cb6516264d144091b515625e9932519655a944f97ec5a893739c53aac4788f3a53d06a36371621ed535850224ab1478e986c3c9b93e3851e3a61a2fe378714773d022c51e8d8db55c9e5a91))))
(br 117
(k 8 14 0x31429d6232cdb211622c63e186b1968d130e427916662a14688b1524589b6a242d1f458c3344f23848fc850a47c8f99c5f962792768fd462a971a22e4aa314a7458d72fc61a16a71628fc35610b162a7b5317eab9696154c58cb62a454d1216a5314a0a0a56966538c31930b52cdc8ad84529a241d8629d8a64d4c83a3eab16247e2a6290b92ae6a29110e529622c44fae5ae17c8720e8890752a3c8fa7d862649f1a24093e8fb0d4e3446892d35ebf3d187150f2c514e4fc7d6630cc55585c99d872675f26757099a7aaed72a6ab9539da870715a2af594154113723999355954f226160fe99628e99ecdc4c899aca222666b0f0c22acee9e8735cc7d7e9d)
(br 78
(k 7 11 0x14735c5c9c26d1c25c94a2fda34523ea3c845889935d7e629371af17619fc9291741e422e55148e1c132bf9b8bf838bf2c63e1871f8ba5c4ed7e47d866288758935295730f18630e7a628a727e3e2659f27)
(k 8 16 0xb15ec8fc3c67dd4588fe87d744f54758d147091f25d7225483a2e971de67a2d62294529b61c34541a92b114e85aa26567ab93c86bac470af453a6a4dae4db211c26889b35c62a2cdb2d0be45a1e23b1f14ab19e877ac68e53d1726ebf17f0f858ad2659e3a49f16252a658a2c42fd633d2ca9eb144cb3c4997e53db649dd25967b1f9c93d42d6116267d4d0d2ad1b16262a168f99f9f1a24dd624f8bf29d4a5599c62a3e32cca2c488b150247a1b0f23ea3c9e5a2cab106d5897a7510f48d628599f2524ea3c1430eba2665a30c99a2a94839532e6c65c6f22c49da7e6ea6b16a291132385122fd262e468d1ca98d161cf54e2e4709315cd144ccb616264b962a144949b23ec35889aa9c8514e975c9077090f47c9b3853315))))))))))
(br 142
(br 92
(br 144
(k 7 13 0x4ed414bc45912b99bb4cd5a55d7e24da24cec34325e29cbb5068628210ef3436c92f25e68a8343a887d28343adc1ca19414eeb63be670d18748d3b538b9de4c33465e4556b34477b0c77cceae2fcd72b35b8bcc4ab8b530e2a61cd1506a255d07ad8c12a2af99cac3664e29eae30cbc926a78789729c936785ad5d0f2aa69c5d7e4cd0f49c49c5d5f3d)
(br 152
(k 8 13 0x4d44b94673c94ad1468510b3689b8790f4cc915790f0edd69b4369233529ea9d25763bc43ea35735d47152664295a10aa719f2550497c5ca7a7f33b4aa454a6a5f50fcc90fac8bf28e924143ad9476b16d23448f97e8111a3929697b8462d66a24cc85a9eeac1266b48bf488bf1b65fd24d15d85b699232ca82a4c8fb6c99a95524546db1505608ef2fc77d5ce7162d751ce48794345e7a24ca52ea4f9789b4f4bad2c92aeb593c87512ed15256239cd751b64679de2feae287250934fa2dae4ccd1738af27e2ecd)
(br 136
(k 7 12 0x277071ae2fd324fd8643d3353cf49faaa4ceb32b27a958bf27a6daec6d98aaf10f92b4d2218b3d565835113d518959d5822fc9ab3c68cf5335add4398b55d5513c94f438a733d07a586897a7927a87ac8bd2056241d46d909f2bf1a4f54126759ba97b4cc67a2c679ce99a8b34a88db2fe86ad97330e922c5752b759779434fd3386883d0ca730a4ff328db9c9fb5e7b39)
(br 160
(k 7 11 0x4ec91c943ec1c9fc34768cf5796a698db2fd77431465f90d2a5771f17611345548bf6696ad11529e93d5ab846b97e1af15839518690b9583451a45552870d5a8ad2711af0b146b38fb04838b128dde2c4936784593725147074ad3e564a910e85e2c69d4c66d163ed9)
(br 112
(k 6 9 0x2648fa1a9ab0497946a2a149e9b635485b48b536e8b4927a27a791b62a54a8a4cc9ed156b611daad9de2c68628adb8f9492f67b39)
(br 156
(k 8 14 0x144bd0bd9ee247694f5918a99286ad9433167a1d4cde2cd58f95b86b0421ab5349322d53d366b24551f0b33d25e9e9a48fa7b59d09074f582a1122369828a975594b2c574212252a9cc3494234a553a4a2fd86768271224a6d29eafab73514e6caf4429230dac848a8c42b4c9eb0533511972eee66195b5464a4d4ed41d491575fd0dde524bd9ed845a98229ca51aa6d94a0924a28d4a5a887121f4752f45fb545fa96b24cb445d9a243d5e5d4779b5465253d8a88dabcb1b4c57a8d223bc49d25b2b1)
(k 7 11 0x42a84b12969eb042eb53509755889ea053560d64d08c14945664a1e55942e6452aea668a724d0bad409253372310a933b69227a66e6cbaa4cbaa8b599a861e54451ae52c94539f57b5116a6964a608cfba8a3594d315a928a5c483d40838c7eb2d927a675aac117ecda89d11da6a891334b5d8965b0d146c98266d4692d1)))))))
(br 85
(k 8 15 0x33466962e1242d122a77a845092b2fe624c5418fb04688c570890a1543391da1a666a44b5688d139c83df4d554d8215f1148542244cd22aa1282b590b738e19fb069216ad115e48b8498a1ac118a99a86725922a16a4922ccd7089120e778dc5aa633f23ebb5888b14e5ad248f87d98d648fce5822442454f151ce77c2c8fccd426923e578af3bce19891712f1f42d336893147c62a2b07608b53b53390aa450a564f453a0e86ce427d538fa1b41608c12ae8745c5f8ff07256e707d5dbbc83a5c8fa9da223e491766095f510ee53a2c8aa85c2891225499a39cef29c86abdc239d1f23f3934582186ef20ebf18a5f94ee788a649f8b3a794f4ac768cda2aa71f4f81de2f1f4b862c5c2ce7a95c9c6192743973a2973a9c7d4e4f52f25c5ea449b21dded9)
(br 141
(k 8 12 0x45c93aae2d4c39fb5c4fe2e5053fad860cfdaeb32428895768afc8b8e1305ae36511539115fd3c4b859d8e4e978b5366ae49c6c99b3f14e68cbc2ce7a3465f57a48c52fc6b98ae11622ce5e35e7a66b64abb469eef12e738cfab95b9fa5e55cd7a7c344b97e2fcd78b8509536912e911aed99f88bafcb4a82ef186d7ab877d5d1717ed716260952315b2a7a7cc4bc95228cb31ae9b29e58a9db23bca727abf68c94678b129ed255d5b1835116b1510f65a4915524c1384d14c8cf5489b14649b3c67a9db32b)
(br 162
(k 8 14 0x56c6999f1514aed179a18ef2b6925ae562e7794e67ab10a93345aa67122a28920e9ed86d23349ec849ed848fd06f234cb115acd27a86aec8f8c534e7a4f51f328d73987f6aad69247d3d27b6116a7335672e11da99af2524ed17751a18b53e96616b3915a4cd255119b418f858b4c658a55faa458b346599eb5398b533c4baedaa13351565411224f51f5ad2502152bf33c90a9ce786b445c522495622642ecb39291666d6477ce5a250d3d4ac5abbe42344bd11f4cacc66ae24cab425da2346425eac6a247d254ae82344a8962d716241cd15056acf14e67b2c4f8d353b0ce65c49ee04d12c45394a295252ccbd97a0a668cdc95635124a54468c9d4e29dce30ca89a2bb83858e4aa6aecb377d648393e22ddf2124a958b1a7d0502d9)
(br 169
(k 8 14 0x4c47799e4fc98c7d2e47d0f771de33e9e50d4f9788b42c98dde3ea712f6995e4ed5961911484a8b457e2c5213459f0720e778d92fe3e3be875711f6998657d7f1729e8ba7e4f49fb84d9b5921384abb666a53d3f889b6d70a8c9c977788b25d4e27c68a5ca78f84f54e524a74fc1c5dc7c5d96aef6192725c6cbbc345de5463ea70fe22d4f076989f1c31f1a68fa9db62aa45e62c11832120e77907315331125a52b457e1e490d2499242a927a22951484f24ed35a4b65ae8129e8f93f4b8c15445fb151f33e0e4e54f2432f47d4e1da99a3ebf1debb272cfab9212a5494e5af0d23e20f3d909391766bdac54a048acd5c23bc5aafda2d5)
(br 106
(k 7 11 0x2d455e7b791da8b87d5ad24618b5bc8ed2d6b23b48aa7ab5a48cf9ca8476a0e3b656a90a34c915c48a113d8ad846297689b49212d6f24b521a48ef1225acf672e127a22499a892f4f69227b6927b49908d72cc6b97e61c7d0d9c8af434aacfca8afc44892524eaa8c7e82c125a5471247c48d449ec86f226c51cb483b0496d0477c86b24f477cb45198351a48a939c4dafc67bbe72d1)
(k 8 12 0x20f1516a9117e5a8d766a64348aa30cf22d5532121e83915a090f0d3592a662c10a998a5630ced3160e4b4b319abb77b84123793c8c144932d11696693f9c8ef2fccd488b517e6bb35321753c953392eacd2a25a8d766c45624bd49186859da99a84a0a6633ddaa9908b12a454c844f95ecd708a721f2117ecd2d44d8bf5296b39688e119aa931a9912ba89332674f9890788a424d6836919a8f91f556a34923e30e0e3b55e47d515f8a7ccdae4cd1f53ce5830d)))))))
(br 136
(br 155
(br 108
(k 8 14 0x49cac94a5caec3053627d72b317615c99478c332c994b84d95cc5264ac987334fc3cb291e4957227d9a9d9596992713393a7d8627d97071254c61e4ec7f23c829214d5969da564d9569f2734f93a9c49502544b55c94f49d3111759559510fa68ae49acc5664c54e27f270ce8f61b9c5993d4d586176e70fe9f6693d4d573172be7784f94ab526a9ea6460e9ea72fe9d98bb1c94baa7b33c28a7d448da474d29eb2921b0c944a94656e43553e9630b115d378342c49d3ea713733cd9252ab21a195b53e2ed7)
(br 81
(k 7 14 0x2cce71725a84fb34c12d4d63fafc49d1e4f94f1729f8385c983511c35b51d3d7792d305ce565314ed7ebb11e488911230711696c3d3e132cd5f8b523ca56bb146193e49dde54477b0cdb2ce1e6146724a7d4b5aeb110e738872351e30ce91e46d986b9186994f899216a7ae452cec64cc57e9d0db938c16b9ce35d27479312f496a4ec32ce1e244b94ec96cc57ea7)
(br 90
(k 7 13 0x3446b94a93ba4c09c252a6461a835924e7792761a761859970d24a0b36c28faac9335fae4a493b9593593b04b18c542cb1c084fd24bbc2cb1bab349a9ae93893a55d226a6694b793a5322aae111eef49c61a4e6912ae91667397e99accb49e927275d24b6b21a555a48adaed732124e5c93d588db27ac35d89927a5fb0cb96289eb84b2c9d4f39)
(br 102
(k 7 12 0x23d5127ea7b9cb2917ad9074b6669f1564fafc618ab3f8a5116e743d1e30d171775122e4b5325cccc8bd6d3e6b84fba499133495fb142651e2ad3d7384cb1452cf4468ff335f95b55c4c973334fa744d9254b53e24a9f1329b21caca627f5f89f265af0b0fe438db2930f479492cdae293651335b24a4cccc92c2d3eb1)
(k 8 15 0x58cb91d2829076dc9d1b20f23135ab94f878afc9e669d21a5658627ccb2b2ed4ce4e21ec39d8854d5c3210f29099249c87b8493b0dd249c30e4a2754a546ca79142589a493ba6b32d20a528c52964e4f5c25549124282a157243d3d2429f61ce43a71a314da4950a634acc3d3a14258ba42c92716523590bf4890a4ea665a1b4ed1425ca9c92ac4938e15ca76421424ca142c58a919cb4caa83baecb142d864c890aee8268870bbebe41462cb4556b2a5da4739af574ce9e39d391af2d1de8598b69263574ce7e2ec96a424b60e8bbb4a898a5dd94909175d8b162d6d0b24e739af334f90b2ca41586598e169a9c85883a446da6c4ab0cae56521409594e9729f16230e4297879551221da5f43d37311333b21662b5d7ec1)))))
(br 169
(k 8 14 0x4fd4727c9d9cea727e93aacc593373abc93b6c90a4ed309755e7e4fdce5662e4fc5ee6317b9899db49fd6492cee0ebf13f92a364ee5a35f5751e625558324ad9293511774793bbc9fa664c68e45d4e4c49dcf493d4496ccd47629331df3d27e9da67254c5b257e16d720e2fc83ced599f9594c68e5656d2dae13149ed7e2f5b22e20d473ad5e4f453c9c47c5ca398393bbd7626c93a66ab12d49d36bb25a99a9dce49db626619d7c93916e7162929b61fe7a836b93f276a721c85b9c62b5c92a63175fd3c8ba0e4f5ce365ae29f391cf3f1ae9fd5e6221e8bd74a7da55111598cfe4a1df1529f252beabc866a29c908efc6bb45dd945dd44bdd1e4e29cef28f2735c908bb74b9e5b43)
(br 141
(k 7 11 0x15b58467adb471ae35d6d708e7b18cf51e773d141ada4e56c4e762b4a44b0b667e4fc68982ef22a66afeaf310af4fdae55eb65b53b5f898d5ddf4912253a4e49ca72ec60abdde2a2b1314d914653dcc779b6314d99ea0dae1df2352d9e27667a9c77d5d1727a85b5d7f4f1de6696d51dae2bcd7708e95445399f65938d733e9f2b)
(br 176
(br 85
(k 5 9 0x13f1874728e4ceda759334b6b24ce9f071de83afc26dd6b1a62a7c5c5460e485df27)
(br 134
(k 5 7 0x30c91aecc527ea3b3c99a9e25d579fafc66922d72424c96aef)
(br 92
(k 8 13 0xbf2bca31d65193d28f026d0bf28e6a9d1468b8a3cd5864c66657e4a79176999ab759469127a82a4a2fcd320ea38ad749a94b9293549d3a1d72b8ad449292520a4524a1dae893688794157a5553313f25408e94f66ad92aa21d63a48eb9a9154949dcf541ae93d4d5b24d53d49eeab526a9993f267498a93d5271a2d4d126b8113a79366ea4c5254f6ba4ad5d4f49fc96a2cd13e4ed33bb8d74cd17cd92529e1633cbf2769f10f34ad58721)
(k 8 14 0x454cd1c2b50cd5d91524f595a9c22fcb5489a45a869c56b23ae622d59a68915334b5708cd2f48aad5227922a5d91528e5a2fd9ae91224b5595a86bad44fafd9a9913e598d75e89f3bd8a27cc3286cd3ad275ab642bd42265b22ecb3669271024cb347d3856a1425ec549127ad9338a1364cd2929e8d9a0ad6ea14248ba46897a7926693b65468f0736180d488cd344538af61a4483b841158630da2455c24c43ecb523593c893902db17e8ba4c4a99a908f231502385229f15e5fa35d219ab319e28e4e8bb0db217eeb385270bf9aa7a49e4a28ddf791418a9073be5a66d644ad86d919666ba5322553531496d0c5799a6ccc4679472b0bf9aa4268c946cbbd929d))))
(br 134
(k 8 11 0x4ed5150ca0a865467648ccf286bf99ddca894b99a777f2762d5da5458a3b50b7796519aadd0dcf5f0eb5f95b54533839314b885b345dd6c95d45ce1d6b12a2b4b14b4b3daf3f176778cd6793b2bc9db3e0e2570b2469696995d44679775b73885bbc85b9ccf538c14ac95b3c9fb150b1519183fd76bf336bd3c2766a336a24cccf989495049fa662e59f5191907266d790d5c4b4acc8d5e48d1e2bd4f186c528695a9dce4ec3165a90abc83b0dde2bc265d6334fa4995196ac4c529e95a9dae2bd2d25ab52566294fa88bba1b359f47)
(br 85
(k 8 11 0x157accac336562be674f2169192b4c67eef12bac923a7c1c9e9962bd31a7c5c2be9e7793f928cb3be6242d6509973cce57272622b32b217572174f0bfa7ccdce292bf0a79ed3e2e4cd252bf3d08f99d3e0e41c73cac6ca0e858a799d3c988af959df4993e2c77a4e4ce0e2bf5918b27958c121c92a4453b646dad69e49cef27e92c1c9f9074964e8bd3c618c1738af93caefa2a2e725699c1ca7c5ca095136533a7935a4c9f16b9)
(br 92
(br 197
(k 7 11 0x3bcb5a6b43256a1c1cbb9ce41e864ae964f6475f13643d632b3214e6864f45fd6e97172be6797e4ad31a192b486964862f572a270a8242d5f504a899f43929152eca5c966a42c5797f170c56cb9c85bbccf98951454b2b3e574f296878adabc5fa762e52ccfab85d9ae42d9f6517667d669f3333253c95cd555a88bb769352bf2b15e69d0eca5061620e6727)
(br 204
(k 8 12 0x484a3a829a94b49ddf4f2ba8a91548d217494f49d3577d2483a2e4d4e999941415359090593d0ca79815b62e5655f9995b314db29f593acadb5e4657d6390cf49fa866b96b9389fb5ec652c87a4f43ac8bb18a9d1334ed749994715216aead45190ed9a7c949295db689ed7d474fdd6485c250cbbcfcbba0f5f18674d1eb22a35d5949ad7e4e50ca32c4e919ebfa7caca590f45eb251ec628d33ae8b6ccc51a677529f5d6094f22a9aa0cae94b333149add5b229e5ec54adac73d5767331)
(k 8 11 0x4d4ae90f45e6a455df4f19eb2a6a245d248ddf491d28b9414d4e990921998c55964f4328261a2e2bd179995143d5f45d3f9195f55cafd8e433d21e8b8bbae8d727b176688bc5499dd55d609154ccaaaf4d12f3356c8b5d3cb2d7549346733130a9f8a35e8a1c56ba27f156346bdd46ba4e699375d6c8db5d421d9e619446c98a8118a995a87343cb524e8ba7e4325125bb89f35eae5dd072b2e7af9573ac4f6b2b54ce7e4cc45b3c7499a67ebed7a78acaeb652bf0b14657cce4f2b)))
(k 7 13 0x186e14c46da44cd15e538ef1a666cc5c230da22ba2124a755893d24f314889f34461a8449ca240a44b359127698af45d962458a66ba4a199a3367a33c83b0e4a49ccf45e62d926a5564e74891928cb33e6222aaf2dacf958bb77b24939439993d55656364919294f49c8ade4c93666a99))))))))
(br 130
(br 104
(k 8 13 0xa1c3cb2b9c49e1e91cf54513b2b745c491f23ea3d154d58861aed922ac9ba8ac324e9b24e54a94269b230512b917ecdacc844dc9bc7cbaa6721ac91fa294334c50eb2d9053d666f212b273cf4449b269d164e2b2c32967630cef23ebf66d44b0af20ab60a44cd18679ac921514a364885266acb04cd5c98918930de4469576519ab154cc4516622ecd90f32111aa95c90f242a31debb34d864dce7126bf66d242c5a647d255d9511229729e8fa1c8f9b73723f575f8d942c66a4dce28cd92562ce4e98aa59f41)
(br 108
(k 8 13 0x9f0bec315992aac669872b26e618c555a6c2966e49d4f55a3c2e45da8337928c390a2ab30ada42b91775327f619289739e7a116c32cc4d92159a5c26d766592759a7e6f0f2868d95953e4a48d3724a2cd875924b4f4ee1e4bc90d0c5169f3d0fe2b88747877224ab26d3ea7cdd2b93a9c92a6a48d2526e599febe24b270fa92a47374f852cdd4714e52c9d1e2f453acc53a162064a516464f22a4d4a592a7c8aa3e9e4dd3d2b62c6a3259fb5c6bac257eb223c53c9ca0b5e9e5d599243451271b0a75c96761958a7a4f8b24b5f525339eb3ca997223d9919b1b2aebad144bd4d9e14a8b2829bacc52a5ca36b8274d79b8cb559255ca24176b2334999a94a919dc49e8b4f0c35ccad3e28b2114f6bd24a796b54e4f510d35c9379385ddccabcf52b61d654f1f)
(br 144
(br 84
(k 6 9 0xef2a71f26e4dbb442e4e14b2726eb98f937adc947391f495724dcbf24ecf66893c7d5f4117e3bce749d5e4ed3724f7911f57d653b3317e0c28124a6913b595c91f5791f4ad37939274c48b49536a7)
(br 80
(k 7 15 0x166af35d1f17286a4a9b892aed153b483610bb358bb51cafcce6e4dd478f91f6b8ef35eb622d270f325192a7c28bbb091f4dcadc946da9ee67719a565823bd4624f3357cac33cef648af33692ad23645951929516187976a669b137669ae4ddd654c9acde4e3bcd74ae7649c8f9de29dcf371870d2868fd4eb289)
(k 8 12 0x1348b21aed1d434a66436d27926e49cc3b6875a9c8fa2cd230d3766a245392a2749b3489b254f254c8fcdd13590ab98931acce4778ef6193149d3643c870bf98a6d8213abf75892a746ba2d9a2fcd742c9bcd42057e9b19f2751844c3444aac99947319253ba755ec9125a992524f5d514a1da4f227460aea368bf9990d57cc59256caba6e55cc46095e719c8d321eeb2626babc92a9acda48d7116cd23e6bd4c75aac92a829ca93371871b14eb5d1512b124a55d41a18c195852d5753cc52b8a84e6d68b1266b93b4c6864be569ba9ca1a6e95d068e1acb31aa29ccb732869a94ebf116389414286993b5992a24a09aa49927a1ab4a3893566832b8f85197634e92a726aabb0c50e3f2528e9b949abd06b64c467946791de53b048f97eaf15593a6aa091f25cafaca7666b9)))
(br 160
(k 7 13 0x92ce44cd5ea91ae57a7493a4a4548aa3ea998ac447d25548af64d3b256a92929b8935489d9ab348fa2b459892524aa99cae49597e27eab9572eea7690b9b48d75188bab8c399a7f750b993d74458cd2beb3518f91f186589daaf8d95930caca662ac1)
(br 156
(k 8 14 0xa50fa489528a884508e44897a24485529315496350dc4244a157947698a149d766914262915594a1548a7454a142d645797e5191b5162a2bd27514a55490d24a9128b1522a53a4aa998ac42c44da85766990f4cd5e144a11de6bac5461e498abc99aeca4a6aa38a8d718635d168da8cb1a4a459379fa36bb0e28a96643abcb1a8ed3488679773119ea14287d2ca8acc43ea8552b910d46ca8a36768ef99a446ba571522a85578a728677a45151de855d8af43ccf09b48afd463bca724a55cc552c904fcdd2f8789eae5379189aa6654ae4d52ae2a35e36c1)
(br 152
(k 8 14 0x144a510256c543b5338aa7492a2aa91a65e94a29d3a2fd53450a53083d62927b28678a3499b6a7176ed1a6c32ee53aaea3cce2a2d255c94aca933323e8b6688b3b4b0e844e99b7528f331ae8fa4edb23e6999b49a2ae4868af1f485a2cc3668bf204ab102cd1d228d022bcbf2b66a9da88cd2a4938bf54a768a136ed15ec313aa78ab249b8c3a292524e69d153a29c97aac61d1453dd256d4e2a4949989b45d1499c55525e4b918657b2491a3e92d244f8cb9991f45a4aa966ac45f95e27caf2fced9992743457a4f752aea990f4e957152c24d6b22449b64d454e47c8a99ceb21e8fd65865a55324e4de3f752b28fd4516c1)
(k 8 14 0x48c94c0c5430ee22ec65aa56345256a6845c6caeae67ac124e6b91b2e2311d6599e963868bf2b4c515ec92866a25e9baa655cf535609270e2eb1d70d14e4ccf53a53cd750e2a23ec33ac8fa6ad3a2d4449c85a884ee050231493d744dcc5929279e8c54366b51177451869ac552213561d448fc554222a61cf447e6e47ea73560d6449e6a46c9d9e8eb20446d7691a293d28b4317f2b8ad849d9d6143592674f35ceb2373b8a88a962bb172d3a2857c5448d155235c8faa7151774512b679518fa2a49562cd0cf66aa59349)))))))
(br 134
(br 104
(k 8 13 0x69d2f09b5d987470b95d8cd2d55628cb161c1ca88bb29444b0e42276a3c853187a5c3363e505332b29d88da0d460e4e48fa175927298dc49da176507f8f8c376a1699d066e4855125f332b31f4b91f4cca0d46aebf24266a8e5fd371474f24a95aac90ace16e715185a7623d4f83891a5b8f24a9195c61d1e1e0ff0b1465ad1dce5954742d33978acb8428eb3514e63ea710b4e9524e44868aa952846a8d86cf)
(br 96
(br 83
(k 6 9 0x4b44bd2d70d84969234d5d3511da2552f2eb2d7093b35d93492aa42955619476b947758e1326772128e619539d9532764cae66b392463bc51d3dae9b94f978589dd4f878ed4557f31)
(k 8 14 0x162bb2ac4d91258b0c22ce133433976ef1670fab8c319b1f2430f9b8ed2c475aacbb32c9a9dac383a7c5189b778c52f84ca253e27c8b1465f26858e5c9331857146671465f2c6a78994e4b5aba7c51bbed628c9f13e933c8c92648fa244fa4eaa4cc4d8814fac44fa4e7ed71b6506463249aa24c507d2aa4dae53cbb9417099a36e9eb1c7c58a2a22d7662bbc65cbc4c87d4fd6262895ccd26d7a38a3242a0aa2b11d66195689276bb31441a4e0eaf1266a962277574ddda24c75c1c9a9d64dd5c7593651cdc4989346b5cfa13a58d046b8935cce5324d5375aafc57a1e10aed1f48bb69214dec621e7d619332a290a2a85a244cac490a74858b33e93245a4dae5248da574109f6b8ef57c86763bcbf43e6297))
(br 100
(br 102
(k 6 8 0x136bb09b5db9c2edde7f0a54d94159b5c598a9a0a92cf13a5489d248912e94130d4650532bf2665063e26dce47dae2c5218389922b4130e8eaf)
(br 84
(k 6 9 0xd49512a22c92bbc8aa66bf98a44499315194f3be96595415f883c9642d718a24e72564b13c94f2c65e4c57e4c53b90abc5f9c2494bf485ae4cc999f425492a721e8b98a6c22e624ce42a5)
(k 8 13 0xd513650c5453921619b445572708e718c934d9e43bcee43d2e3a44d974cb5385394c8a974cb5fa44a2ac226e82495234b6625847b32e429d0f2449314e8b0b8492d249ad0531489355549ad6430d234929e6d963410ba38cc62a314284aa2349936c549aa8e5291f4cd7e47d339786d49515295626da443e8a54ec8f9db8148947b08ef5893345662799c8e12673b13b46c54319338aaaa6d22a92931999da790ef929611dcf655477c94a5249969d90abc989ae3c8e18d93550531578af3a4ac9c3491af411c29bcc65a0c350a631517e738a739d5e912e258ab217e919d92f989e67218657c545791a6d1c279908c325f611ae8a89b96d0496a1f3115e6b90b98c853aa3)))
(br 152
(k 8 14 0x274a517a6688534da439c8b3b4f35919b491daa697e454cd14d579a48a8a7b36ca76a9a79a492113a6925e495513e8bf538cf4589bafdda79ac89db4c348da535223b5253cabc92a8a24aec679aea39cac4879cea484dbb642484494f35922a3aca53cce562a127651682595599292b4b666335162fd595394122c6ba9d337092f1155ea9d3390aa470a829b8cf336b66b93735c979ae77b991b28e66d6d7320c679aeb326aaca5e3ad6224d9a6d94c589c252a8277a79350914b93e3b51e274a9339472516276925392b2855f892b9c69bbc91c3caca8276afd362c4491c467a82854e656b9)
(br 144
(k 8 14 0x30c40a545da748d0c37689da6a942bf1a2fdda296a2294a3abd12bd042abc3a8c33ac99aed0a895e8acabcd53352a15e792254a2bcbb564659e4a6976894eb845a99a575450af9dd64f2384cd15e5a99a6927679a489b34c929c49dd267223cd712e7128c678af2e8e2519b45d96a7914a41e4acd44ac49c8d3274a3a6d0bac90b2ec73af4cb758b1668ef5842bdde8919b2b9da846989522d961da5664aa5a2839d5ebd32ca0afdd628eaf16a99a967629525669333545ea46a3927411634d6baa4579aeb19499d84daa37d5e8751865ea1445b54a2abb95293ad26e99a577d7095728a429aa58efa55ed68120ebba5e46eae9323e9b8cfabb6cabc8cb19ae3a68b47a087520e4552626d515d99ed51164955e6688b1f4f24953ab110a6ab842ed0a47e4a9ca945388b54af6b2b9)
(br 156
(k 7 10 0x17a5fbac738bda39d646d479dabc468a353562d7176508a3244a3ad562c32a21871f3b5222ed422d52558a949a851c49324952bac9353b49a9da5126a992a28f8bdc8d65223544994b591a1a791faccd5421844befa496b27925e47eb29158846aeca31465da146d935518bf5d8b3579a6911de1d66a33d32b511a51aa682b9)
(br 112
(k 8 15 0xdb10797a574514266cd48fd34998b353cb44ad864e845af49d9692313b4d13b451332d58896abcd3a584d63ebb2bdb64552b21f2d51935176ef26ae72bd9b511ce61d4f47d234aeaa2bca32644ca44659329d2a439d86cd9a89d2475da6887cbc83c8c8fcae8a5dce75ac3bcfb4f1875d1124d8dba7a9e5b5918aa291f5484fc7c9bc6d9a35c5da246ba669b1df7318b4f96d2495a66918bb4b61e2ed2d778bb41c5dc3ca795266a5aaf978d328daf610af2c499146b98a8eba291f4d44cc55455753a5f53b22a45da44cd15523bcd715f47968993bca3abd9b41)
(k 8 13 0x5f45b66a4ca449aa9aa112266dc47689d2a50247d1553430e2b351332d50866a945dcb46193234ddb4525a8acd444d35224ed4d17e5c9d647d87451872d58d649990b25b355352230c61bb5421a73b1aea923eb5186b2ae3450ebaccb563490a1768c34c93b4ad6229476b4e8a23ec31da52aec5889952bac9d89938966a6abc28ac35292558b4d22122acac4bd9684ecd358d94659a7591a6ed1a74d4e8ab2bc8fa6aa566d443545da165a47c619aec0d14bccb56a53ceb5152d548d72e4759735d28a769254c92546d446bcb53a47cb92746b87d8f92d2be669966d0461945999154ce5a35e4630e369594725ac33365f61))))))))
(br 138
(br 169
(br 161
(k 6 10 0x53c3c53c7c4bbbc4d89b23ea77099ad3262243254c6b24c4e99a8b93ad3133592bf098afd364945fc5d769d90775abc978a72be3edb1b2a2a76a7a624859a4ed5ecf)
(br 167
(k 7 11 0x385453625d6e24ef024d4b9cf5c2305b35926a6cd84648d333e0e46c9aae5de236e19ece43b53574935609596c85dba593491875392fa38d32f664afe2e2bd3f3853573cc42fe2e7792585abe2fe6b41)
(k 8 13 0x5148bc848bd248bcf4aab0e9faae5549ecb62f3128aa493f55c8dc5e62565179edcc90aa2a0917565395067a1b662d875926a909b2eb26a99b844cdc2cdb09254cca0cd6924ccbd302c92c25feb24be4239e66e1506ab072b2928bed6539504d92ba479515658a57d57bcb867a41d47aa933a495728e9b28eab92f4ddfcc3aaf8b98bbc25caf8b931565ce1ce57c5d4e524a4c5cc39cf3f5f9334fc5fabf35839334c5df5b1d24d541314efac8bbb19215045dee6b4a82aad64acd8d722d65d9495057359578bf5cc5a57ea0ae4b9aeea0a44d3a2eaf988b551c4c96359594b2abec92eea3977988c9a2d059a55d415544feee4c6ae8bdcc6d93569c1c69977851a65dcf5c31f)))
(br 141
(k 8 13 0xc34ec499712866a3553b58d244c9454ed6276d446bd846a96a45d3b58895bb495d953529f415cce414ead9a8b4aaf353b46bacaa7d05721872f102499db171af3b21677d05633128e59935ad8d725e6bcf69e3bcaf53e6212eaf35e3e35e56e112b9c93ba4a825248fd045f94f31ab8e729c5faec5057e7327a8f87198abca087d98a5d2217f4f4ec539873151b041864bd4ebf186ad17e9fa6c8bd3e6251462cfc28daf4f92870d052f14f478f853d4f2f51e56c91474ee7233c286e2b1326924bd3b1af359886bd3c77a9f251cf314f4afc7e82d9)
(br 162
(br 168
(k 6 8 0x38474ac4c91d270921588d764a5c485723b4c3709254c56229d3164aec2f57230cd74c56251d0770b4c748c32ad92cd)
(br 159
(k 6 8 0x4ec66963591aa76d8430ccda0993132cdacb64504bf5c97d58cc47499a4adbb47eb247e8258662e12fa76986a0955a4ab2c9)
(k 8 14 0x1313a4e11925ea6226562d91c2384c9bea4aa90b1758d52c572325862671f70aec26e425890f5f5c2b5162b08cd27a8fd65c23b4e9384b12e46ab247091757ce6385764f51f87eac709923a4e15de664253c7099b1fa0876ae476ba45c962a9117d5b26629d24a8f8e117f1713725506621c2a0a3c67daca0d55729d8d749447ad6b922e8fb0c83cedb232433a0e45d07ab8a1c952eb924a39e629b1dee10b1839358fb0d7623c9a962c32c2b93846b9625c93b709e470ab29d5a90739c649c2791c264a74589930f262265414ed5d9b631862a5aa2a57a484e23549a94ee92fad94091f50c9da8ee91ae9db645ca77395893b3648fa4ab9a08a0ae46baf4a3a2e49682b1988a3c7d1712f5391e4bc1c61b5dc2d3)))
(br 176
(br 112
(k 7 11 0x4bd35175a395b9f94f5454128e40d565e4d54199c1c87a2e34caf8393577d0c9796a4bd4761a825652a28f6d28f5958ee24bd3fae89ae0497d657b3d14327caf13f4ba3e2e27d5b1974f17657d0e1e4cced25ea777857c5d416bcc42eec3779475660e4cc9fcf5af2b)
(k 8 13 0x4bced1d695cd56512b9793558d22264bd50d64a1a4b41042568a73a8bf30d1a5ad3522f59147655e88bafdda17abf36ca326acda0cc48392351daeb1ab25469e30d317694f5f551284a7bb4b1a62684695ca349f8a9be8bb5099a819a93525a669423ad03592b257d3d32e91431d6a1a05595c943508cd235524ac5dbac8b9876325654d65aa30dda5646995eb90f257aa57b212aa6184fa066a355635664241d4f26ad712bacb0e721334f2b2b1a9f074f6821f475122a727ec326a8bbb4aeab254d04bd98b043bcc333dda30d41468cf29d7a1d6ed11b410d798af51e27a77a57353b49eaf49e97592d050229d56d9))
(br 85
(k 8 13 0x2fc97a8eef17ea794f8394777a3c8391fd192329f2fb993335aec5656b3f2462bca8c951741e9630f1fb19514954920f3d20f2baf91f0fea71d64f53197a2ebf2a2a0c1c95b9ca5a82efab9231575f94f2f0c15f97357c5c5daaeef2828bc1c98a6aa092f4cdc2e7a7e2ca8a8228dde45cef1337392f77d3e624bd3f1ce98d3e4a32c97a2f4f282acc1ca79c298bbe7a51c619c2ef1c2988b566b9e577d28295a929e92f928c14844863e9ed8d8624a5cea31f2cdd6324bf17351dd21dd8264abc5793eeba791f41c5a9333d15e4fcadc2d5)
(br 106
(k 8 13 0xb95b42865a910b9929359d8ef61d645187d494a3b0cda24bad24b7112575d746228caf2287d30c4cd666b512b2619ae41e762c43f926a1547323bc6bc5f1645d1f14628562a89839922f8b64d2426d2251d3b588b330d4221c779a6b126aa3d4451eb29aa85724958123eb125692d4492a859251c77d3c99b5d3b256c360ce48fa4a25f431aeacc946dab31f649632bcac87ba7ae46bb0d3b60d04999722bd393e941c09431f4a8ae4a8a837715f817585ae048bae49c9f49aa7ac3b194950d2b9d8ef143505729dc94b9ab65463f7924a9dd26b3212765444dbbe9e1dd2129f5925ea3a9e4cd4458d063e45cb9a9f1f26b070f6efa18ef2d4ace44a7e749adb6561af93544a125f3b159c9aa241d4239e77b516a91941999328bdf45a62e34e0e73e2e7ae1)
(br 78
(k 7 11 0xeb26ae11624d5c3591c23866b211598fa4a9ed04709da45e6a64e833125e2c4979659ab86b24cc60cd6421532f29f1711a61cd6624f4649531f23f2526b31a0e2c9594f495d24d432e56e9326a21532b1d33d3b454ac4bccd4aaa564ee4ac99090f21f47152a7c5c74bb44ba8eb111a54cd44955e4bcada9f0f5392567b2662385354f453dae67cc498c96837d)
(br 197
(k 7 13 0x1210bb8fce53d2864d8b1a7cc45d937330eb1d6a7eb439e6d1a55d4b2bf2b2973361959385514c6cb3510fa18efab8ef43e9f0b092d2d4f554a5d5e62324bd17ad919258ba498a7ae1ac8c92b3352a49eaf6724e53517530686aad664252d071db4324b5f55ca5d3ea32f17725917759b64bd174dc8cada9e45e7a45d4f98857bac6bb6c57aee3e565312174f778a8baca1a7b59136e12876353e0f41)
(k 8 15 0xeb2724bea251e624ad31ca92f22f31c4b849f8c19c93fa896b51e62ed2b657dc2487022a29fa794f50c74d253db187d0928d2a250814579d44ba42ad98cd43e8353a95530a286639510bad1d5c2215321e470a159231ea793197a9c8796a9726317133079a9311c26c9d42c9527d1c2b5768b1364aab84a3cc483c857b591434ad6920f59708b1ce5596095953c8fbaea36514370943386ee47d3d2d692d56b241d43b196936477afcb11ae83a8e9e64cd71b72598d045454125e3a66a4be82efa79172432f283332733513570ba499ae6a7bbe861c2ef22e97dcc43d4e43ccfa393b6ba2f4f0b38b8a777a6e62277594e48bae73122f2122ea7a7f41928e926275af49aa42e135a4bd315ed649792157d067a18b071a690bbc90a7264b5c578af98b3e577d)))))))))
(br 144
(br 118
(k 8 14 0x11f2745a977452ac53cdc2cd0f4b89bc3d1e1769ed15532ac8fa1f37538b517649ca7731a654ab45ea252b4fb846d8b343d2e47d3e27d0f47d4e47d2f08d6087354cdd7eeb09d60959518b1274fe4dc5ad1c9bc9d1e28c9706d5266e59a3e1e2842ad131f15b0f4f9370fb3513a55bbc4d66f0f159a2a6f2753851b449dab2a1678a33ac4b96ab15fb0c0af3761a6234e4e2ccbb24a9f8b8e127c9bb0e1e26e9f4bc759870f1a6ef5392f54cc328b315fa6c4d8ef4793e2fca2a629f8b88fa7c13b3e4e1435915a55b64589b2791de54d7ee917a95aa52e2d4bf1aa5f9045fb6ca2a4e83438eb2d43a53a2d63641176db13a5aa0d4ea521e979538f91f4bd0e4bd535393d13a9acc62e4c477d35351de9dcf68e49450a3c77a3e9d2624daae4eaf)
(br 112
(br 158
(k 7 9 0xd71d2a716624dae35cff5f1437390b6b8d7538b51869d29e0e8f13a3054e558b14b58657c9d49d375991b183375dbbc9b8d34b9172d5ae30ccb5560e5545daab5322f3753c7c525622d53a62cb122ed55c98b558d78d95f23ea1d1ea6af)
(br 153
(k 6 12 0x1372d45c9aac11ae77d44748d5aca7457907a99ab4d28e4c52b1ce8f93f374e91f23e6ba76a64dd1f4acd4a579513f7d23e95d044f95f595c8d72bdab551374f8d557cb4a99532ecd52ae3e5f68735)
(br 173
(k 6 10 0x9bd4c4c68a516a2b1262a1a570b2a6a094754d41968b954ca9d6571326a8d06aa514d1a68b51e4a9d54a9a945cdae6b1f13b9b9414d63e47d47155a0cddde47c8fcde2ebb)
(k 8 13 0x4fc5d59131b9d4c4fab3412be504d1a9cb45d94356453d4ef254c56ed4acde4ea5149bf24a08ada9de512304abaa65dab4d54ecd4a98bb225862ed6ba089d5a8d368d34afa824be8a113439b89d345aa36c939a2bba9d54a68cb98953aa92d25e9daaeef26249b5ccba494554c5ab5ccba18d7354abd16570b2aea192f52454e1e4d5df3721e77d0d762af3526eaa8892b66ac328a2f36b9a937aad04a296354e6aa71a6aaa9ad18f8d50f25cd1563510db3aee6545799b96b959739892b4c453cdcc2d2452d0e5a3bca08ef5d90f53cdc58cac5daa743ae85ad14d546e9a30cab24c65a86bb143a996397986a79a895ae497d4d4519687cdc979aa5e68a9baa71f1315c9496aa8aa9c2ca495e658a7a19439b96b77aeeab47))))
(br 100
(k 6 8 0x12523e858bb29cc38d15e2fe164ccab4988522ca15d898cd54553d44409258d95689141495765ec51c9616514cb8f857dc49bd0497d36669d)
(k 8 12 0x6dab7450a92e50b5517325176a289faaa542a9424a9ce334893653e35c5195ab94985fb3557351862d63e3acaf13d5cc9cadaa29ed1447ced76117454cd2617e6915f810bbaea4a7d1d7454eb5447e7a30ccd448b9336a230db26a8c130e9a27cc313b2715e5fbad3ba0a345a84d1173d5d8bf0e2b52e27d22d3a4ed262d45a8bb22d3ad520e4be6275aac56d865dd4c659162ee4a47c895a98745a68d5204692848d916cd24e29d3b9e8a344ad45faa446cd235c9faf8b941a66d99aa94a290b2fc932ec579778d3086bd6c24a77474cc6b9771f6c95f1b28f0fe53c7c5d94f0f2fc8d976af9e9352946b9d63ae8b7128b890e25cd06a230d4516a4a94aa2cd447a8b4d1569b8bfa2d0512bd))))
(br 146
(br 116
(br 141
(k 6 9 0x9124e9dac4a127a9a91f28b4fa98ef53e776926a3557158d245fa161b3279a95f58ea7512e629cafa790b4d448d957e42d373113a3f931b48d7a293b53d4642d6a26db341)
(br 145
(k 6 9 0x1512744394f6b8cd7394f53d14a88afd154a545ae545d65045dd459b37066cdd7e2454eab2b25894f26e62a089d39c6b9cfb729f871cf3f09bacc3ea2b9)
(br 139
(k 7 11 0x244b52a46c93998962a0ae498a74c59965997e65c579ab1f42ca7a7aac56e9e58ccd342d9b48d934e722b74f19b7127a488894f5325ee0475a846c972b1aca8337306334ab8593d4dd4e4fd598f92d4feb753)
(k 8 13 0x32eef13a576623accda8a82bf19ab4aa2a08bb2aca77793319d9f17387739312c541545af4f145738ab3bcbaaa2bf9b95319349505af5f12e598a7959a5cdc75a5c9ba1d7e156bf53cbca886cd3d665454115252d3dae53d4f2729e4b94e5cd632e6938bb3ba7c9ea9c9aa82bf9b86cd449ec2ca8cbc9bd057252427c6d488af4ed4422683396a95b2b35f2e25c6ee5654f2f0efb9d34ac99341a286daf69f15f5dabc939a6a72b244931b1cdc3bee642cbb5fa9f7717ea0b5ea71f149a28a799b37354ccae49bd16b25f44ed16be26f31b2899354b49377599b71172528bb34e4eb12d26ca72a11364de4e2c4d3a28bf75d46a66457124f51524589b2b88aeae6a3592cb3197866d4cacdf45464e73d14b989fa7cde9b0f))))
(k 8 12 0x24e9128a99047b0cf243d3359246a9ae411ab954d248389b24483ae553411d6548a361a764ed4a2c4a317623d1f51a44469224d6c241cbfa0aa573391d6a28852a6922bc33d2351516822ecaf21457aa672c90c33c8a34bc5fa75920db3917a912756247caca44a8a757331133b096398875c1ea2584b9a090f45e9643c5497a3449e2ecbb2f11f618a15d9e4619661c4b35ca1eb22e42e60ebb13ecb23e8794ec3588852c7591a33925ea9d45419e85dc1c61a9d46d9))
(k 8 15 0x1b7533bc87889aacdd2b14f3d27a27e6f611431773746dc23870243d3726f5315f1b488bba28af20f3b30ec2284af26f272762edc23564f0f21e93c5eb2e923e93a2e4eec227aaf4ae364f6a653d274ad562c29f21eeb30ca9c9e6f391377094f2bdd22f33726f3d688e19195326a68c1c83c8e4e3852b49e1653ccf8dd44648ef11f6095243d0aa726e2ee2e9f709373544f9df531d34593864b555e26e53c7cacc3c9baa72761d248f945838d51c29f33cc58cf8dabe4e41c8fabe8f4113e5794f15685c9d4e2bd45a391f9b8d32fc3c9d29f1a68dabe2f31))))))))),
    (br 135
(br 108
(br 140
(br 154
(k 7 12 0x5bd632e298da453dd52a8add28d15ae045c9a654dd75d454c595e286a52c2b92c2af9d953585d62e4a598c845c89d75859e949bad63a2e4c1a7871a7cc398d2ca5996758c18e8b9276632f16e2546bbc8974dcbdae49da189d25cb74dd669898b13)
(br 164
(k 7 12 0x15322a912e51d1715455d6956a3b6ca2ccd19291d4a58b2f17d5e92564893a77535853776c84ca97222e8fc58b58f85cc94b529a9545566244c162cf42c4c38e8b333e5230cc5b595d2531d498c37694f49d934b)
(br 139
(k 7 10 0x55ccb12f9ea975b14b62cdc5d96123d96718e358488ae6872724e59d8c74ae254d4d5895355e7a2cd7132e971d29a5767a51f2a4a8e94bd3db29574bcb8cf58b3118a4c6ca274aec94a1ad4c52e6a9d967a494b526f655889d58cc12be974f)
(k 8 14 0x25f3729689b8ca3ae49e92f52e4e3a4b18e88341ca8a9e76594b115f3da78cf4946792ec32a2b7899394dc4dd62a5c9ca5d8c969da29cb59ecec494b5409724ddc71d2ae5b8ee9bc4c5796a4f58a57561928ed8ad3d6753049529665a96e54d375e982474b528f25455624ccb92d5272f31d2ba59d3d319e9252765768ebb23ab328e9dade26316b3172af262b7a5bbc2e62241e5e44d4fa393d41c9ea0d3394898cf5de595251d68ee0c9caf24768659c4cbe93b50d4aa3cbc8eabb4b24ab28bd5950a2056a4acf6a625a44f0a1772aa52722950b6512f8ead49ea56e2d10eb10489a7693d7c93a8e545619da0c8d91eaf769252af5d27aa8bb4aea7b715e841454aea4b5f27aaf6495d34aed34ac308bcab0a851daae8b0e55869524f2516f93874a0caf9dad69b21))))
(br 138
(br 113
(k 7 9 0xa91314f89b2f67ebb1425e89b4a8accfc5dcd53ec31227790e55d174f931478c34fd2eb3163a1854d657218296d0d3d8e89119c26d0e7f13697938469e662a70909f57a30d254f9356589930d3317a5fe666196c90b2e9616c8d126a9222c517b43ad92117a9927c4ca4d36af)
(br 71
(k 7 13 0xacd25213bc65a9f170bd5c581ac8a599ab129f71606924ce7250d2d25b3d27a49215398886915493a86af2b33f24ed390d4c4c552335317793f2b53e44d3159ca4668ef27e9f132b3948cd888c376a0b6122e77905548ee3b4b730d3e2c49f598539e439ac57ab9)
(k 8 12 0x13661935c38bdb19e43bd763bd214d9079dabca493d888efb0cb477a2e4db4c5e474e849e9df71606b21d292dcca3c1c8ecf6424f4ef27eb31767116466ba622485634b461b4c5d93661b06924d45d966cd26aeb26ac3135acc4ec28114218b074948bcc53e5552527f315489927653e6b1329325163315989b4851334c57a62c1314284b157a5a9fb35df292224fcb73bc61c5d022dd21127173b9052428babc7799cb0cfd521c4c11373f0a61ed33779d6af14ecf14e8b8ed9fa6ab730d3e3bc9a8c5a491d44732791362d8674bd8c4f94ec110e1f526af10e5b8a1e9d2f3f5994b4f447e222464b591633915958d2488893ac95958a27310799287353c857ab9)))
(br 130
(br 154
(k 7 12 0x9bc9c9ea6f3b44c93a734f1d6898a52ec9e2e64e2bca139a7246d29302a8cdc53b8c7bbd0b95089f2555e112b9af8d12f69299873183371671b2424df024ba66b92b2e31291b4a42bcdce31ee94b6a7a53d13b0913a98b347d7227dc627d212a75913bb0a9b519bd744f8b312655b18e32ce7e8d8b357b34718a72953e49cc333457a5d6624b21549592bd2a9d)
(br 144
(k 7 11 0xb70e6d113f4fb0c97aa64a672a71d69fa2c6189fd6563a1b8ca196d9f973344b6a26771f25e5ccb9d0d3993947334c3b1827d7b5c8cd576a7434e6b32523a61857587592b36308b53c74aecee866bd611976323ab0b049d9388d0b945e75112bb6113e53b06da0bb274ecb0baea337)
(k 8 13 0x223251659bd449b917391133ac75cf51da88add453d2871dac91f2a325888e324a8d91492df489cbe722875124e9bc451d16153e6f292b247dce9ba9f3d1ce38cc922927bea5f3959d4c4ceb24dcd3949999e8acc94b0cf6a25453d476e249d432871d2af3d0d392c448d98269ca46095944e4a3063a30e7b51a9b4494ac24a5612529bd6702445591a23156729b494f4f4c4ada4eda2495522656729ae91f4951d29e30ebab323aaeaf48eb46a2494a7a4aaeaf44dd7a4aabab32869b94f50aa6733f246408cd3029ca848123ab15491d2b2c311e42ae5a25654f34a4090b1d1d33d23aa8ce57a23d1f11f8727ac39dc54ab2e71865488162a9c94a7a9718a8ea7a9ccdd6749)))
(br 118
(br 146
(k 8 14 0x272b3293591a32f0b3a8c4ca8ba4acc8458858b45355d89f484e62949f938b19c91d1df272974f16713ea9543e8bd3292f46cea2c290abc579df511865c94789a2c549173ec6c4a14ed1484aba522657a4245c5d2425c99494ab41a34539243492ae3489889a4eb1a3c7598681a98eb49e6e5463653d13b0cb42057626cb7759534de4e33ca8adcb38985ed4d4961a1458966779139f8c98b859d6459d466a49c898af44d66429d)
(k 8 13 0x93ba54b1df590ef93d449ba973914f7794f3ae3e91a2f3d0899572a654fa2553548889cd4a4d544f8c344ce7530c35a8d1526aa344b5b2a3c9aa4e54a76b21873d27a4ea6f591a35127b3952cb474a265256a3a477a6e89d7477d352d1673d528a7a7abb26eb325ed125eacd26aa26f4b1673d1de548b759c4e6b291367793761856cf420d762649d13136b54291f082b0cf461a4e25e26b515e93e152a2bb1f2c296c4d3718623ebe47d1349d062d52d57cf54a4dc54d6f131129b89d898979eb0c9493aaf9ac844f9a2679864d4a5408899172dd673d2a34f8d8c12262ee7a5a70aa527ab52e355949594f461e9430f4aa510b8516a52d94b8d54aca93359b8a5544a8ad5731d))
(br 142
(br 155
(k 8 17 0x359212e4ee1fc875989097253e268b22468a35523a4d3509314855a24ad10ef17183354c8bd0d6b32f3214dadc2e8ee132509cc8714a8b5b95516a9ea42b74d8872dd66ef1764957a688d145865599119ab3c9096e5f4b50ba5ad645aa431127e4dadc66cd4ae1f45dc1c5d9dca4a429b3994d1a32929b492aa92ba4ccc45214088726c5db0c9fa96b3718c122c67ad5729f2262861aec6cd24a8ba14f230ccb33899197712429aa2e69458d10ef174cd829710e5b5272f2b3a985d18a8118359a485689f42d54aaa94d78872ea5ab59087353cd9b4c69db49eb149cab7438b93d25b2f05dc093217583592debcc866aa7)
(br 92
(k 6 11 0x1354949ce1c92d6c88962693043aa4a226c52977a3d01a4458a5454992e345b8bd2a67e2f69254513779318b8a729461d56428526a92b340b39ec84d221c68a429f3a89721c719869f4088b99d4ab5)
(br 113
(k 7 10 0x9b226ef09b5999c77899599dc53cbb0feef59a1c2c57a39d1621c9959abc5d866abca4b0e0e2ecaf3b92f30d0e3bd438ba7c2d5862949f5d95e30c9fc5d66971763050e2cc619e460a1e7a32e963bd27588b7d24add4c5dcd65e2f44dad49ecd642a7)
(k 8 14 0x1211215b9334b94f53af4a193d55e3e2a2b78993983b44ad8795d911579a6ef1dea1c5c8897a306a29092553cacc7d13242612267b45d76494b724ad12b7171834f5989ed0c4fc7c90c1d136189ea9cef14f0769a0490ab20fea5688a14c5522ecb7315de2d42ecbb6b0ea4296b59242b714e932b85392ed116a92acc5a9a28b08b68a62a932898aa46299aef1255b925ac89091ab733cc32b54ad13994949492994908c59fc1ccaa4b3d142b8aa34f27ea49669b2aa60b4503290c5336923366245c5da9caaade7a494d10d19ebbca48d19ea4aa7ad868a9cabd6c66bbc2d5179e951929942dcef9ea4a8159854cca597325557ab716a61d5e2626cb110eb327a54626b717a5b93f526ae8babc43976588c5a5a9e9f1b))))
(br 136
(br 154
(k 7 10 0x16f4ec68bac8f9d7432c725343371d6a1925a796f53e6e1a271a7c6893a79256634b0ceb78c3187815455d9d8a72ccb0b2dd63ac94abe9e52cd2e044e92b5d98cf4408cb22f31197374f8af4c5374a89ba3e9f25c5aabd66cd)
(br 170
(k 7 11 0x204952964ae3c9eab26053d5669f8529f71276c2937b8b44c594b51dd6187434de4e49d3728657b0eb32111651d8650e4e296b9779392c73d52da24c474ae57b5d15e2732758cc395f59908d31c6b94eca1a0ec36884aa947d5b4b924b595e92d2877b2769f27a9bad49ba7b4f29f3959d4c49572496a649531b093b8da6f3f)
(br 146
(k 8 12 0xe3172b09df5d13e50eb3212ba409de9f89bd66424f4bd3bc4ec845ccfca7b316a5c89d2f41a3396913e779675d15d74964276b321349173bcb32f4d10b34ec847b9d2ba4c7225cca9a7f4f748aebae4245cafacca1b459a19677d1c90cdcbd8b92bdc69b9855a6a743ace1cb789ba38b39b8b327c3cd659a45caf314a595150ea7591c69bc9d8647c2f6a7434fdd626ceb27ecd13eafa78b3162d12f6627f1a22bca9ae6b24fe622c7171675332f3fa791734474a429f2f5d75b)
(k 8 13 0x11f1c6748cd9bc5ca78b95abbcb0a6e50cefa7cfc998e9c293750d6a50d1f62acb5327633553a19593be9e2cb5922e68b366e294c598cb45460e8f94b5b662584ef1c668cc74a4ec9399b070f671c7c8fd3c90a5285c2871ac39523e90a73854a89dbbc90c1c90972a9c7ca8b4a47f0b4f5a898c5c58b46cb5d16e9d8d37599a5752129e989fc4c5de4c4fe346b62bce7286c3b8e54a795f3362e9995b68e154a4cceb4ec5ea3f4f22e3bcd19dac63bcd1ace542f5d69d99b8536630cfe1a583a55a96157c61a6cef23696a6e38f2aa515e66e145bd53a193677ad52a4dc98a2c98a5461a62d1b2857d3c66b0b171ce618cda9acc4aaf58b3d))))
(k 7 10 0x575172d445a34ae92a5a97daaaf4428631654a4845bc5d020695298aef16e57c5d1647c83936a52ba8bb1490a153e314b526e5aa2e2069e8b27a62a9c9959ca449e4298aca284efac84fa9450a06522744c62f5d2a6a917349205622a759167294c83ec8531227652a298d3454d629bd657b25)))))))
(br 102
(br 136
(br 89
(k 7 12 0x13116e21cb78f9299bd3c9f857e1d0e2752d9389d2e56e4fc9d4b9352752d9bc944c60a4fd2d2764a13a9f9a89d52b444793e4f50e27e6e1827f4bb0c85a864964e1fc8f9b8c34bad49a9433a62a455c625c7f2be7a2c69bd0ca9d7c5cb16b717)
(br 74
(k 7 10 0xe91771f20e7493d18a8ac7ea68126a2bca19e8af34517a18a32be3ee322e4f67e4f65a57a3c8b9694d4d24b470a63691c3593c839b0c7d45d9274a74a4a721235d4849ace63f1b0999aab25644f9328bcd6d222f6922f590e699324e99689f2d48bb16724f64337)
(br 104
(k 7 12 0x1374944d66e92ca498a4b5b12e61d1c47cf46995bab92958c5dcdcff1f079b1a369689760b8c5f89b23e995b93125b374fc2c1468f2169f0f70e574a526f652ba96a7f2528705ad93754c92a0b3f3fac4968ca3a8b9133650f28d9289e96499528ad2fc299e45a53e992e66a9d)
(k 8 14 0xa493b25142588e3aca92c3142ac972b515e9b8e15b9314dcc213a6916e7f25a9be1c50a5a6113a4d94253929811c62de3f5d1422bd73252bb4f3e84bc1c67cdd6a136a7cf465c945756e2bd1f1f26ab8cdd32db1534de4a38d864b56a4dc9b972508a7250f250869589727d0d69bad492a6e996d91f5254b292af1433120f7d2ca98d8492a3e26d5ea5d4c4ca4a98ae460539526ca4966242e97379f84ec1c14c695c9224e5427d123251075098248b0c94a6eb52524ea3e34e4a7198138d2d9ba666a9f19618a8fa7a6e494af2dc5b89d46d1f4f32ca9a36bf262e31764d92f373b87726c4e936bf1534dadc245763165a454ad3ca368f172b1a36608994ea5d025249493fad96371c94ad9c64a53a275733118a5b549a68c55b65a9acdd3f17))))
(br 116
(k 8 14 0x2845bb8450ca4a6a528d1de59b244a4a55d937434fe5952967881628c94e9144696e9489d6498450857adc8ea4ca61272915f1d30857c744694b3f548932ca4ab242dca6451c26186ccc77a422de5227d4ab51498694992a424849f22a92a06524952946925484a2c3490a55927d1966989b23d0b3f89f3250b103294490d102578af4f90b4b56729498bf2dc64abd330ae57a664525298984949f53a4dc70cc4988b340ca4579534962c5caca5a928a19488112662bbe922dcaf23a92aa45663a94a7e7e5a5495c4912843862a67d861a2848ada4449264ed6494d262e99)
(br 130
(k 8 13 0x4ca7e64a0432e4a3bd32b126e21abf1b686a2449a6d3227d0d61b04609524d7024949923761ae87d8aa8458555609a68d90b46c50cfeba47c9da3ec123f3fb48c126a69c7e8ad10b958d3a4a6366988fc9caf942578b165d8c578c92853b599289f324b11de598894fa85861778920ea28cb9bca4448ea6567f592aab168c84589925c921c68b9c094b50ed25a458a2a5c68a7da793b5c4a7ae2db2caa2c3456a4aa2cfe663044d966c9619592e49fc7c59b8c9ba530b152b168cc492961132a15c8cb1a6992b5624953f9093324ab128e99ae66226c4c9873f46c94a2aaf648aea8ab19e458b4c61aca51d633f46da3490ef4358250929152509164a2448da664c64ab1252a127e51d3357b24fa2c4c921a99b05862a448ae4c926e24e1a5cb053339)
(br 134
(br 156
(k 7 11 0xaf28e56f56772675328ccf18a3068b1d0d34c4a3a632d2d73f17298abd63591a6495151dec525a57d55622a4b129542264beb155560ca4265a245c2df1ebca658224573350b78b93261b0a2b25d4a4a5928a13066a3068ac9)
(br 164
(k 7 14 0x973bcc534c4c94217562a9302b92ca45d4b8a89f96b04579522c4a918a96a8ac124a4cabcb6314b1228af494a2b06f2314b093596929c6935b4eb49198a94e454b1c759b19453066ee118292c84609c2159d6a3ab2c9462b056331050953151524b9ec919293251565b084dc553551582c9)
(k 8 13 0x9ac5496a2b89302a2de497a6696da4a2b244fe5e29f15312b0d965a50c2ee8f2d5764a15e49a6457c7c57b8e6a4948908958a644eb0e8b59322595a22954251d6214317344ba344e7296cb2aaaf2d2c08e13d9a6a1928c527497a944e9a65bb4450ae50a6457128454b453228ec31427d0fa628cf24cc225d42a919650b4492a6ac9b09170ba8525f652a653ec24ceaa2decb151325956e45ca34f97f28d5f2d1864c98a4d4c553ecb6960ca4252a95a8c12c458a84a2b25862c442a95a24b5712b2e10a1aca94a289dacb264b2126a60965b4893125b2ac4a547535548792a4ceb12b1ac9692749ab44ae9a2a110252aa4acac440b065214257c94a3ccc7398958c5c96946c3649352c48ab257331)))
(br 138
(k 8 15 0xa90d250ad4c30e2204a161a2f351435164a8eae2b12aa929714b496b6c5e5533f107bc907b4cd6c2266a7c1c618a9cd5331f2f238d82b0d0c96a2e909536dc96b2e10994d45bcfd5217460943354f9496d9330a16089f2c666102c161857b04b14cd243062e524fa136c12c5334f778b0ad477b0c3066a5e5b6998989913f54b843bd5e658ef2ce92b114977966a192ca4565625854309aa655e9684b9fb8c2a50e90a3cbcd15c22a52129e44ac4929dea194853caf2917928d32e3609852432916b1d16a8b8a14ccd5733922e2e54f9a88eaa45b8791d4b9a047d8b986c19489b182e31829d31e51e7e9ad845bd15c22e451cc14d859c969e56ca4a7ae2b2a934558cc45f9c64c471ce67a24e8622ec19984097f172929faa496b6ca4a4294ace4a155172429ca544b95eb36191736d32c9)
(br 142
(k 8 15 0x26aa2de499da4ada2e38d8a55cdb28b918f8c6922e34f4b18c1a28c1c6a5b1f68d24a48a9594a5508c18f8af495666b492aa450dc6d2204b35249b94aa9112d19688ba048bd2492ac249692e12929284fa058a52aa702494b91865aac44b692e13044c982d1a2ca44a5c2225294f5422a562236579a44f9d5724a496cdca18af52572305433d8b85aca44b93ee342c94cf5a226f5514258a24509635910246dc667a7b4961c843bca95889ad4ca31df254ccc323e71a6471c5dc2162b59085da3ed31598f9c73f0e3b2cb51b688c546ce3608692d468a34b11a2995cce4495529c965a48c313f170f297718d125ec24d4a92cb3918258d65499b9251a36511754da445d5381949694e57331)
(k 7 13 0x4e53122e9cd549695f432922752daa92da1dbc97aba4e66b792265a8efa482750b559bca4719435d91b5154d24b2d3297944c65d55314dc96d0f0641ca2cc45dd0eae32cbb69d1c2c4e3688a1a6f55293458b8932c56a2bc57ac496aee4b5b0a9564ca4fcafc189f69856a7ca9a5586514a5253556889f2a492a9b49565395ac7c96a625664a54e870b)))))))
(br 105
(br 147
(br 119
(k 7 11 0x8713aaf14a9f147c5a2c35a876b1224595e09c8895e5297cb99ed3e2954e243111a2bd47aec9c88ae6c6da438b2ee9245529508db968a123d7a2c48f57a6cb78a7dd84f587bb1d83da7c4fe7c87b989f29d062236f5accdd8c43dfe873b)
(k 8 15 0x121444afa23352e7491a25e9654ceaa4a4dba4d4c5156e4153e28f73173a2cec6aa53639093b242a714ab72e69da7eba13e94cec9dd8d33a4857b6c2faec0bedb5de8c4f91e231722de1633c8f5d9aca2abab68db3a6938b0b76da166171683312928d19ddcea71f1a29a877136b128ea5909255ce2e4848ca63732431f4f88ca048ba748ba43295b93545d5e3443b93f2147b2c8c89f1dc88af48ca22d1a99532a7593a447cf6923b66a23b732ff3b2236b29288911a8a3f5390cdc8297a4749ea3e67f2e4251ccfa48d144426d764454e67a3f212de9bd253e445472333b2d31f242a3d244d8bb26d1e5baf4479762c56ed1a998b27a5f48c2fa7cb7136af8bd0c8c9a24e515197059a91f2dcaf23f352f456632d1a9898e746ad9498a8f738b93723cac8836da7c5654e5cd76872be934f))
(br 155
(br 144
(k 8 15 0x14913665ca49dcf49dc7c4f6aa4756b5b23a3548e972709b47089b60cb49d9c29db48cacec61a6a5cd6531a88aac745cd65319f9472a29dd655ba2aec9493d3854e2e59e31a611c29ea526d0bd708e19dad5764448e99f5b2233d2b69aca4e7811d630d31509a230d62435721624eab465c94a3b55c35d2aa6aabaa2850b54c244450c756a4f45ed14d560ce452949708a7494a3a76b133eb65145fced49136a114abd7693b3acb92963e136b5272a54d652a9)
(br 136
(k 6 11 0x67962384ada44e63150a2446893e731a277a172638535b78439b658d64e95dcb436d764750a22e851b6bb96b0413adb709723bcdb9dd44a98a770a6261461d56b339)
(br 134
(k 7 12 0x4ed534c494aa65454558947832624c4e1968b147c94b3cedae8b2b868a2e448ac4bca9b811a36f25b5da88b114ab99cd647094a34545c089f23ede5353b29aa9d66ba535536b583143599cb6c588b11da9f0e6b7708b77591d5153b5291f5248eced72e913e5392d14b3b94931628b1678b4a7eb72f)
(k 8 16 0xd154ca9c5cef277351658b9de30e6a54cef5893151e0cc6949b791753498cd6d22532dc08ef30e8aa895342c618b17597242dc29925a5e9c45ec954daed647091227d622928f27d8a4c59edb1c254d49ae953a8a732f28a36dd63bcbd618bd5ccf450a62708a4cc71a4c49dca4da18462a64a4ac4b094258ca49fa93312c2d113e4d54ee19694922ebb162629594bd772d60965315353bcacd24a4b868a2fc68a9499a3edb1a25bcf447da2595825cd64a2aa72f9cc74a68e19491d4a6e2464e124b51a9896c75de36d29a493327c8ec949693f299f92d24a8e9424a65aa70ee96adc45a7e2ee909b2dc6da3cb4936546a69f292a77094974868bacb4a6a1d32dae9539cb8470962c38c88cb0c4fe5a9cb864a182852c2a49c274cb429dd24d5c345153b2965a4ce63a3acaab84c311ea12731f1c2aeaa34911e53cee52ed))))
(br 139
(k 8 11 0x11b4bc9fa924c6c7332664f693532529eb064fe5e526a61ab31a3dcc4c498d8e6625359242b1cc545a3874c744da4a27a715d933b5d66a6ef149998bf2dcafa385fccefe4fc3b89d5397f47b9b2c5cd262e4bb5790b2c68d8eca491585a0c4a526a3dcd7e3ac85a7a232928310f735387f1d287129ac9d29f1d24ea9c5d90a3f87121d264c68ebf25a9e85ad3672af4d97f2fc4ed653d094cc53ae965d3c9ca3aa28bdc1945272c5b28ad32e4454e2e55e9b26277aec4eb2e2a35457972710e94dd8d4d2229d99888a6c53a2c53aeca2b2e7a15ed52d2aea7445af65d8bfb5ae68f43)
(br 91
(br 161
(k 7 12 0x8f33f3b21acb11e5c93c51642515a247c9d1d6ed33e1a8b11e9a935486d2454e946a229f14f3848eb0e1a53d31b08cb23c90c1e8a5ad733f1d2455d647e3a47d35ac8e9a791f9d98b4ec5bc4e20e7eed17f1523f5133f4e4949dc5490a775b2775133f0e3ad3d83896bae8f53)
(br 101
(k 6 9 0xd12670d4d4bfcfca3c8486a431d13d9d88ba3a7eeb2ba8684fcee422766a4748f9fa94b0a6a4ce1aaf)
(br 167
(k 6 9 0x4c49327b3b23b2d0ce3855913aadae4ee2e470de46dd350b41c7c2a779868eb13b594153d9aa9c385196d9292e67e3b5a213ae122ab986a3c869a22249d2c5b62bd7647ce1459154b5d707)
(k 8 17 0xeb4ccb0a625bca73b21aa99314f67e4ee8f732764648dcc6422a65dcee1a4ec9da62d128f210bd92cfd7f5b119a985d8dc56dda4c9554e5a2732425edda99cedc212a54d16519ac4b4d68f32a516ba99a0d4a464d1277335c84e5da99a3c835789dd4c4fcfd862373316f2995db995d41cec576525ce1a8dcff2e22cc3139a8856e069a4cd3facb84ad873436a6536524e5731d27f312fe272ed576e64e6b73bdb94523a4feb262d7730e8b5328aa9d7c23ca614d554c57f41cef4e54d632a6c5a94bbae48dabc9fb0e8f1f2ee36d3da9953ad95b56494a6aeb25a9ad168e1735f9188fb84ad9731d2b759165add14a386badd8e7e3866707))))
(br 163
(br 119
(k 6 11 0x16b2529c98baea662ed391394d88f5d9178b61d643165210f15465734f23e5e91961d14485aa3165216329444a1c8447c657220d435292910f2161cec4e93353d72495222a54a524bd4d9154e58731)
(k 8 14 0x1db5922b0520b2f14592a622fe3e83cfc769534b549928eb3860e1fd3b316cf23c5aabe3e4ecb48eebf1263babc3b5d292a0a87a7b6c8ca5e465b63852b35232888e1859434c6c644531678a7ae55e2a7194c5112234d2630b47af4618ee6793b479535793b2ec70926a922c95538c4a9c54e4a6190e384ee2554953afee614eeb2aa9cabae12f2aed6461a5a5ed160e2fc57972a72367d1c2b5172aead6574fa769075aa04759c2950b95164a49545769535aaf6b60969d9457593652a9c52a3c3babd963844793b7d09e5497ab91728399e8b1d654939acd4e87211868287f2390533911838a33b8ed23f190c645861a9c4505538371c33b1c29b23e88b0d1e4b45397707172a2a0e316e18cd6c47a0b4f14fa9d0d0ed1))
(br 67
(k 7 11 0x68a433d4644f9a35b23620e764ee324ecb94fe92ef0e95f88e9729377d3cb9a325252f5fe4a2933f2929bad9494fdde28a9ac64a495f252b6c1bbe9e2231913e9b13e8324a8f12661bbe8787082dbc279372fa197f7793504eef3469e4ec92d6c9a9a34f0d13a6a645d0c9c9368dbbf0ea715b549a226c779a35b919493452fa191123adfa4c9ee0c549375b18668aee7e2e45daa447526db3469f07)
(br 83
(br 131
(k 6 9 0x12322c8699ea9136ef16297b44ad91d91959097459995b97e3c869a29d25e45949549de68d8ca1a6a4f6465465f21)
(k 8 13 0x86ced33bfb2cbda665bcb7a7c8b272bfdee765645dd153310d485073ba9c7c4be6a54d19689592333513ed14e93b57d7f1972f9089dcbec7430934593b18d5fa9905524a4a3f531a28d4fd3c27e764ed53c7899aeca197625a9f3b2424ec6c4e53f264ed4f2669b91bbc5ca368c83bd3c56e778f2776314f9da761a32d7b14fb4a229f22c589dda22b73b09fadc8c8ad0c5253bbd93b4fcbe42474a4c8d4f2be2e4c32985789d06b998fadceddf9725e5fe7650c65ceec64e55bc794328b3b4e92f495294c4a7c3456d538f2a69493b5661b63a49392745f94697aa4619435fa0a97a7c8aa566a56d5323eadd7d632758f7794f4eca7e0cc7e7c9da8c94a72b1186576f247ec685b1f592f3054bda2515234bc4f94932eba3b51f5492548f03432feb997f659b727d53a189f54eb73b2869798647d5b9dce64387))
(k 8 12 0x17eb9276ef32c229bb2d89fa690d4ea174f11f4f911478af2e48f308bf2bccba331f13f4f1d2cb3eccc385114e63e2e67a29f397794f11ebd3be329911f5c8cb4799e8b17e5889d42d1e23abb4fb4426d7226ca53f891294399ecb58a59989da1a0ca9a7e58e4699a6c3867e4ca4c75a8d7e2434358c1f5724cd87591732f57226d4a61d159e30c7729e5dbbc90af490a54a78ef999194caa55e2534f12661ccca7a6650d3348ca1a6753d389c8f8d153ce1df8fc7592627f59619c25711f5c9875f18670cbd1f07))))))))
(br 87
(br 144
(br 139
(k 7 10 0x2af291d33d0c96a9734713a2973d539264f5deb32c63b5312db3db9afc6a93a2edda274b9a38bb4767b4313a354bba3858b5493a767a94b2c70a4a2e5298e8a712b3d465d6524b0c548c9d3471925ccf6635b)
(br 97
(k 7 12 0x1c43494b318479a4daef10e3bcf61a4edaba2c9e9c6b30ae6a88b71a7c29aed349153b6b24e53d88a544a94221c45a544aa9c977183da2c3fa7e5238d138d834d1cb786b044f88f08547a257a27d6a3bc9f5686d27d3a32ced16b1514e5ad1c45a371f4ab8428d1228444a0e7b4587307b8a9272256a8f5e84e98dde38d0716a8932b194aac49eac247e5222a6d868479ed1646d66c9)
(br 90
(k 7 11 0x10d25c94ba49492e9cac441daaa11aa868e3272d532d42565152f3392529758c74498ef5f97a65894ce46aa5d8229ccf508ef4f423d2e9cc65633b1da28daa354a7748cf23ad55088f4a563272868f834a2c8f23e832b5aa1d234af48fb6c955fb84499191276ad64ea888934a53544477c74d21ec8b27dc2b9)
(br 83
(k 8 14 0x31b84932c4989c210a6956d2f5c8e126a96cc442a7b3b60b5458a6a564ee4d5524aafc2848d6a8d558b2ca1ab2474b19894351e764a64ecf2729394728f3928f271237095f93e2d1651eb651ca18bf98a4f8b56d36263477593949c9798c4aa1a7728e8fa2cb3659472fca3b2d7321b5b21a6ac7e7787262a99474c6aa49d3b2fa2c57331828779c7318e91d455432aea1c1ca9c7c4ec666a19f8117a4aaeca3a6aa996dac2a4a16a98f55ca1e1ea64365e5890d254a54d5c2355d6435491ab3d8e8e34653d93bb45e846aa5d6524a4a6aeb08942953592869ad8dc21924eaa45caf48b3bc57d63054d45ea1a59cbe62152c913acb33c71af64f25)
(br 146
(k 8 12 0x2c511196e120a7094c2ed92659f45bbb424edb27d6235486a3ecb1c252afccf548cf2fd7265272a189d2e45b9b70d3bc65973acaaaa4aa68e27e2213ecb2e232eb37339e5f1524e385aa51d724f4ef166ed1671522a93a0e4bc7d922e477a1ca39dc54a5d7e4350728f2725d964d55949cb095b31679eca1a7a27498b2454b84eda38b92a47694a9da6a2232cbf97ba45c952112e113644aa48dac471ae4da50c38742751775123e51dc667a244b96e93bb53d429594f4ac9aa6057347173accbcacc462a604225c2bb2a65abd)
(k 8 12 0x55caaa93290a1ae4ca5e931abb8c7193144eae4651341d7b4712a528e19aa5a2aee1aa93b2532782c7c8aa7650e3a454958993b2a33d464609aa3bd9267e1c7196757438e122ab117ea517e4d49589ab24d5c2571de45626759c287a38ef4651f182831155ea3c9ca6d6e54d4923e2dc95296273f0bf86a322a4a58994d8fceca4a332f2e64ee3e47e333512a9a9aa52cf52e5b53d13e64c7c8f27ad519e9d26a6a99e5eb8e4eed))))))
(br 150
(br 134
(k 7 11 0x5fa64b29aa53eb2b1122284b9ac6b2e9132619520a5632914256ec258a2617ea74ce761b586c91924c8b1324fa187152fe85348d559522c1161c1877cf89928e937494f3a49dac6bfac94727661d656245d332c72530e5e53ca3ccc58c95b656ce318a8551b84a78a79d9498b8455624ad64a3152cfafc8bb6e8f31)
(br 113
(k 6 11 0xed10a8aa3a2c51d9cb053105dd668e47eae53a4e4d4db8a9438eb846d92736d6236d494d58254c64ac9b64f543a9a6b11)
(br 141
(k 7 14 0x55314952225735462a3c6292a9a9b488a329114e739b64f62e29d1718a9aa2e6dc09cc708bf4f58f27b5327a5fdc488a55de3bdb6445318b8dba4a14929b64f62e9a8ed29dde54d673929e53db6598ed39ca77793d8ba9247e6abb1498e94f76877d3e32a9)
(k 8 14 0x474ed29b5b17b3b22c749da70cfc8c9274cf3246716db14f9888acf67251d3d8cc5c8f9c3351da3866a3b5b69f94f4f62e23288bbc4f4da49d524ac5c43926db1c3494786d2a488cfc9fa7b17222db4d53b61117588cf2f5d2454c364892bbc53d0c6d97f1f708bb4cd4322f5b88871304b123aacac2a8ba474983391de8fb85aa524a4a265464ae928ead939525433bd1f768a93bcdb8ab84c0861266a21b6c9192a926522388bf3bcdb7085daf4db254a958c645e97e494b3ada8649ddf11478992c5611935922e54c646da32e11b636d43d68bf36cb2b88c54aa6b114ed4c8c86d2aa304f75b11247aec369823b66b3b1929b14fb98e99da2dde51d27226778b58f9b470965712333517e8f997496d8db0c5779b46d96428583351de8fd253e126c1182b8a929aa64a1598992271d1b6306263be3eed2c260c655329))))
(br 156
(br 90
(k 7 10 0x8b1c6948d538e3a54cdb252a386b0447e1a26c9f2ce52354bd92ba4779254a6a61df2551a4ee11c251e6a2ce52928b336c599df358e89b1c49186ae42450d29562474d560893acc8726a714c82f21c9ad35c24d4e15cc644794f56e36948db2cd7311)
(br 138
(k 8 14 0xef46492b84565c299a5e3b4c9386323b6c28f31e4648ca4abd24ab3a994f62ca7d4d61a491d23a994967e4c4b9d3c5dd0e2e1b6ef1d71f44ca7933199aae424b47a58ef24aa92f67e52cbd2cea6495336d8bf44d4f167434666a4c48ed0c43d3e2ed51d2544a14c57228e186e25b17d566624524a8b9c5624d49a9da61ced316095351d132e2999873b26b59186be973accc5930d182b08c16a87d628c12cc9aa64c3899354ce0e1934f29ec129eb1868db434b313f70aa64b2921a6d8ef36c5e1f4a11c2a913e549b779228349870729e6dd5c5eb9cb653c99388ef36d0e53d66e3)
(br 66
(k 7 14 0x2b31d23b114148c9c3250e79e9512864ab320a4a5524a8d54a71e3a505496e22531dc291d2530519270c96a6ef0b927a8292988a2e9e4a5326188da52e9929294152576cfc47a0a2ce36305c647525415734923247ce3a7929769294c9052de663a4e12864adb06aa9c8eb167a54e8e99911769114965317067a85d24c4a324572546324a517116c517e6db54a8a9b5525276c15830d)
(br 84
(k 7 12 0xb91df290ef949d3251ab1912a25505388955990564c34949da4d4958694d4d632354c5928b130531828ed314949c353232771c271c9c4cb3c949324154e8b8c592871cd5dbab2522454e8b9357681f7a474ed2630520b291725656250a630dc68f41c2ed92894c9492a62d58e93109960a625b1c494accc9868ed28f351aa58c963238d1b304a4b2450ca60a6d)
(br 96
(k 7 13 0xc945ca730c8ea1a4521a7d25286bb46a9c6474d511a53937295dc9c868a16a90d6292a2e4d5254a7a52436664762e2f54e2558626dda6d5d86aca64e0d0ee53c953e88d768d5539294362e255862e48ea1a7d45c5ea1aa712a6ab0c1f51a44bb43213eb938cd5939549a93571972535358c8aaa6ae32e6222e60a4151720adb2db35948aaef47692a82c745198b6d4c482ae61a3d)
(k 8 16 0x354c5222450b122e148ca22bd233492542e5622966250c34888b95e91da492a1c4a1868a129ced30c299423254e619db9924a61cfc5c9424a5d28b0e2589424d5c2190b24aa925562e4466b271294371e286f23890e4359273de91141428ba48691b889633b21b1317b1d0b982a4b312aa2ca6a4ab87aa5528e28462ae4d5c78b1264e22e50e3156644592284709738f1427113e872cc9eb2576414aaae46498b290e2e33564e6d24a828bd479255c9aa2f5c6314ed464e92b6b9868929d30d38cd521ab917a6aa1a43573d5308d54946db8e4e4656124ad523252622e317ab918a749730d1aa82972414b986892a0b1b162e3354b9437aa551c2928954d6324d4958891b2e60a26ac920ab986ef47a2228cb8c8f24a88ae45cc3476a324153586b24649c482a4a71acc928c98c8c588a1cda91))))))
(br 168
(br 134
(k 7 11 0x50d3b4d46d92e2662a4d696c118a4d6c636c992da9a912748f9059292599ba451d724953f588c529eb15a8b91b6e129eb14e842a2a4747d4bbb4a58b95da2b4f2c33360ca445562495724a4a730d833129e8e8c38d94f94848cec58c76662766319)
(br 109
(k 6 10 0x24c9f52c5d8faa5a144ca5c53e532711f948b9888b69b5492f632b511f4d6224c63a2d632910ed3264a4c527829254f4a7cd6229d25252494a6b6b3b5324648cc7d6a51d492a73f4c64b15)
(k 8 16 0x9d314b518a5dc5492976446964a53d46525c791550d3da985b1869d252873267e4a4a5d1caaa4b7b252a1d4cad9833fcc9b4948b188a3292929414a5c548b8522a649113b916495154a48a445154a4b37127a829314a62a3a56a3b5834922a29ec194a626494f2d6233523a38c5fae6221dce33bd498c91d355822648ca928f2a6709259fae498a22e324ad58a911071a9c656abd0ee49d294cc4971f31778c1a49593a45cc4474a3f2922b319f91529697b84829c7119aa7c476224766239d31a19194a6763b492a3f3d2b72f2229398755e3343a994f414c12529dc548ca22b5a49112223bd5c619da9722294a1c98a52e79f88aca47193a5fc466ab3)))
(br 96
(k 8 15 0x748c34cce398c7474897b84c9a4947316630d1aa8690d45e9a4cca3af34b26671a5ca99ac6421552584dab88a13144fc7e6a2626d29e99aa49edc553262db1de59cfc44baa27cb334cd60a26259cfd178e9358c905264389421e57244aec3147a415534b0a78297e6da14989b651e269786ca498a32534b2cd5c61b5712633594c446d84dbbd523bd3e5248ba7c4d97653acc3e95aa9329290fa2f4999ac646194e8bcc5aa4cc8ca62a9262592529896d8ccd42ed334f8b34989f468db4cd25722875926a6d967292862666b1125e52e6b1917a61cc5c652ca39579aacb292ae4cec355296a7d24a39655262e52d4e61cc61b15)
(br 138
(br 140
(k 6 10 0x316a1d64a5cf49dacc4f8a3a872fac8a730e630d18694925297314f68eef2762d525a39479eb6ca786136ec29889d192997096115a9d15ab948cd4434c9489592e454ca56349)
(br 152
(k 7 11 0x13f4d50d172585dea4a1a36d475250d308b936d49434fb332524bc5fa9747869477792928f652536128f559f9474a6932513e488954d44acfdc258992c30632ce6a52e1a4d54717a7b2ec9b77a9cb59960e92c68e0ad4ecb1365cafee655d63a78e92cc952b2b14bc94972bf1733dad8bf1925fd6cb09aacb19258aee8717)
(k 8 13 0x1551aa50c6ac753d588d5488b950d6448d845cac3492e2284b11d30da4b245e9869d9614f4b0933354e899a4f535851e4fcef27b5518a469433c92748d24298d3355c9571df431b650cd5c711077a6643553a1d64998db9fd864a434a1c44a190d2e8ee49e8e48d479fd6497a664bd339fd86aa25f611b61e5aa53d1f1df434cd666ae10c92c6a68b9619f8aaafca4976c51629f98c70965de18a65d8443a26a121a4fe4ae11dea4ac55254cacc94aac3493d25b61f4e915267a8477c446d98ae11de62ac53e292611df112269aa856729)))
(k 7 11 0x47d33434489622c686978b999c944d61ae1142929351970d709934912538c4eae60a4ccb98e9472e61b312daaa9139a8a7c94a5309c24ed3326292cfe3a12577a7e9acc462a7eb182897d84a1296a7cc61b2922e9293522e86ca49a9c6c22949948929354a7c956229c5ecd66319)))))))
(br 96
(br 156
(br 92
(k 7 13 0x28c618ed518ef30e0e871264c9863bd46e71da8a92624e9a8c91f9991f34449bb488ccd175d876a3f9b5351959949445869f2f26191124d6624d0e9b8931ce87264c317870a1c9326477b0cfa52d3d8ca66a7049bb4150e3334653e2355224d361dc4f96c4f3ad323849351afc509324151221a8b45d33498a926b1f4edda47488a3f9b21a549f48ec65335389d952672a661a8e2ab7)
(br 106
(k 6 10 0xc328c8e87d45d66e70776d8ed45d6647d869f1ce499213acfa284a927aeb233274390d48919117217087f3bc44af4489a4a161a9c4388d3e89f2443b9f63a98895485c2bf)
(br 113
(k 6 9 0x9b3844db0c6d94677186475661f546e716251850a8e0e28d2773a1ca2a2a50d37aa870a1ca1a6e3a4849111642a1c8eaaa9b938bb13667117a1a1a599fd864855598a9c4c952519178ea6226626bf)
(k 8 13 0x11f3b445d624cc642edc2526623b587151364c987052426d9a24749b548e1778db264c33462627c8729c89b0e3e3bcd19e89b0faadc1c2662a74c4c909d31f2e33d32ca426ca2b0dde4cced11699b6ccb1dac34f89524282aa476a269f28d7e3ac8ea429b226c35b92d524d11864fc847698b175392928aa6c65211c293c44999870532cdc8b87760c3b9264f2f56e27b1d30d4e21cb71d3175f8618d14dadc6891d8bafc8ea6261a9cae13698adc88afc59a6261a9ccb1b23a9885f1a53e4a4b510651bb57e3b53119669538516a6a7132bf1625f9534d54f1d13249935519de5fc4cfa5b5452a2949575f8cb53c74a38b55156f1326662a2b314d876a6a65a7c899518ea0abf1da64a9d22142b716e76a7c58a0a51a9d870d))))
(br 138
(br 81
(k 7 13 0x8313eb91de59a1c50a6c910bd258bd434aa2f88924d721dcef438772f53639c50c3522a70b35c8ef438bd4dad47092639ce3b58e72f56a44c94cd493d25da4b53118c77262a4acca4d4e9e3bc95136a9262bd23edb999f4436524d5c24f535888bd43489cd5498ca64318a739c4da1dde47d3ec3)
(br 75
(k 8 14 0x2fcb710b4fa449b16e6d9367d09b598e9435b65b93b4d44f903293544dc46f2136b732ed636c9b99ad471ac228e97d5cbd16f3b899292a61a2fe3e49cb9a4bb418d027793b1ac86cccee204fa1e4935c8c9488cb4da9c6da1a29e6a2a51d167133e8db438b329d223bd0d5ca649a871d0e4e4f63a2fc719f45d93a2cc8a3e8e353a6ca499291989434c449d2573170fe26cc626e7e8689b8b85b232cb127a4a6d6626d53232d52430d5e817ea6810f659a749fb8d0d27b174a82faed0b32d3ec3)
(br 51
(k 7 10 0x9d27e8716a8f87b26d329f13ecb0fa55d3e1dadb4388d4188544536bf2324d94f3e8e749d3227757768e727e2eb31136d8773e91d4388722e835c89d434bd4dadc719968b8cb3e825acc4eb2d222dce34d8ef0d6b32dd72a710e2c8ef4089d2dc2e996a75988ca9d7a5cc9b4644da5f0744d3ec3)
(br 63
(k 7 11 0x132bf22e9310665a7c44906b7262446c654e9e254be3bccb93a9c5f9322656e1dd263563a3b499899f477a622d4994f8b34354e9114e5b8b5598e9355298e8bb2de262fcb724dc2871da45cdb2cd3e524bd22ebb2cdde27d0d32c9eb8d4e264cb102934457e9b09b9389ba39498b90e484bd12a6317a88bbc25a2317111a590d65acd4e274bd06b53a05ce4645e9972723477c453e47d6ec3)
(k 8 12 0x4dc5c3d8814d89f39d0ea713649bb44a88921d3ec308d7090e2e48716e7d3caa427c4fa6c17a9287538873e89f2dc89a1dda27c868ee9b2e4878b88727d86851de21cb926d4e3bc9b9989b385da17e9b21e2e2547b21c2fa7d869d0ed30d3e51d7e27c9a99277166649ad4e43a444c84c95e8e83898a44206629b8b8bf222998b92b586244db4cc1ce717e61c5d3e27c779f470a6448937173b84f89f6dbb4779b69945c7792a2851f4fb0d0e132274eee1126871da4cae499a5a8e9724351798a6c1d5063bd3643b0d6e5b)))))
(br 150
(br 147
(k 6 11 0xeb539655bd4ca3aa6ef2e71728a62d247786dd4d1752652e91ce30cdb4f874d253545d4e5bc74285de524e930d4e4dc70a52bb30d3e4d5175bbb477953518ef54eb24c56311)
(br 84
(k 6 11 0x146ed17e53c7462862915028d9296a89f13e3163b293a44cc66268714e5687d474a2a92ed3a50d42921328ed9a8a76ab841f4e94350a3289f266262fc9f13ec52563a242a727e629b)
(br 66
(k 8 14 0x538a7409c64e8a76ac64525c294c344a54ee90ae4a50b40919719ab1d0962dea69ebb4ac9923ae53111b68e913769d252569869378890d17e6514e4f9da5358a813546196618d6e3722e88a1a67758b30ed4d926b716e989173bdc24f48361a9c62a169f278ad21662a7c4d9ceb30ca4eadcb79309b5f8eb0bee10ae86a6c2bb0d3e26d17136bd0be9f35435b0d4e22ebf1c2a71da68a7d0e11d90a269b1369f28435a7aa75baec4649094574a1b690815396f7f10e5f90d5bd4cc8c45c221c8c9ce9f8988bda45bdfc4396f534463a29d1d434a1c45876f)
(k 8 13 0x4744dbbc499464dd174dafc22ced488d222dc24dd173153625288c1c2264289a5f3745d869f08b17cacd3c90a1b3b708918e8d527dd619432a7d3612a9b0c69f1024a9ac409ed86a7051b851d44cfa112e134913262b29948ca3a953153628c44a7c8692a9b0ca8b61adc1a25b1c27739c938c9d22cd1712ac33463a274917691d30e22870872dc73a449498a9b8e88714e4fafca7b2c515434daddc21269f8989f2dca1c4451c358629c3b68a62a6c5390e88d3c4f9173b17e5a511439371d0fa4f90f130ef4450d5391d4356e435114fb0d776f))))
(br 162
(br 134
(k 8 12 0x5fcb9243d92feec98d1325f55344539da629c61872126719243494c7261dabf12fb4a9c8cadede85107a497a9d89f658b1524c538c9e2cb195253142d2c348b74d485255c2474fa20acb2fcb34d972a9186689353b92183a2e345473b4b2c5d7e3851f5253b262bd778eb2429b30d6e0e97096e649dc485c28513ecb13645af54ebb2323b4e9898cb4bc4f997632664b14e9797c589da32d4f3b709194bc99c751322f314d85db85134c5225bd21192899f51761876cec90c7c70d257297)
(br 130
(k 6 9 0x29d711db534fc4493247523acb448f9d64dd365c86ac7c93cdd0761c845b9668e9357590732d364d521112974cd725e5554f51361ca4459360934dc8494cd54e4844ecd58731)
(br 140
(k 8 12 0x49ce714e5acec4f8bf6a91f38d32d109f8f8d19db6c8fa7a9da66bd12a3463e356ae30dce4ecc35e93b4cf0a30d3d1cf331873ba9bbc709534ed4e68893b856a27a8327b5f41d87210b99498a16e932f6961dc64a7461ca4bd12261d952e675591c3652f5762647d2e55335126989314f57a2ec61a86a727cbf6586dcc49898743316ca565212af3d73c5c6898636cd136299d663e30cacc7cfa2ecbd3255132aa5ca475986b15997d266b2d654ba188bcf4b5d2d8b49)
(k 8 15 0x147263170ae9891f83955418e7a48e3214ca9736f49f0e5253731331b58898ba9c7195a25d3683b0cbca865457213692b527aa989ede676499435e861a7c972264f9e44bcfc43b463e29d591de9bebc778a771e5561a4bb4658954dc9d324bd5396a14e5fb849b76ba458d4e2fd6aad8b5a4957524adc7eaa1f54f41d3d2269313eb78e127c5fae55236e4e2cd2f1f0bf2de2630e3e30e7b3b059d2d5977a7a4863e62d25da32c5ba2c4b926db0bb2154eef2a62156a47dda53a7c5c9da53d4eb374ca4a18aad2d2fa493d1c69bd649eab626ea771d24a8a7ab9908449322f6b3510812e63e71d25a21a2db31262cf429ea662c1ca8c4e5212e4f88159bb43b692a727e2ccbfa4ac34f4cdd31d))))
(br 168
(br 147
(k 7 10 0x4dcb6a7ab513a3b66f052529b9115cd548eaaad5186539da2860a20ed18e90738c4c9733788cd44a494e160a51d31aaa7a2d4c3a6877252ed26305187119abbcb299d4466a4dd354460a5e56150e9a50e3b530ed948c31c74b29edb88a3254d4323f292e63b49)
(br 75
(k 7 11 0x5e66a486223a652535351db2986b84a5a86446de2ab21435c243490d0c7d9d9054d6b2c3061c85c248490c3676446b2b91d21e5da828ed41652554aaca468cd61a8cc4c908918293586cc490a229a92136d6a4c50520a5acfc71cd6d62e5594a461a9c46b8caca6ab5c7da23553552cada86bb999071aa9ac35db1d)
(br 66
(k 7 13 0x4a5134c4769053a61a476926714e4d9a21f5da4f2aa3e90d4653268929475da5b105476a62fd318690d4f69363136618ed53ca727c6c2de3a474fa222b75c844ca5c2416628b2329889f29c53b2cb2addc22de2624cbf2dd7227ce70fea761d2c4844fc35c2414919889b4663a4a54f898e75c8acc148ed5443b5586bb1211d32913f0d708ed43505899212cb11435865554d435724f50d5263b6f)
(br 165
(k 8 15 0x15523a70a1b351870512673b548ca22c5172464e14c8c53e986415a241535b58a124dda21ca4a6498a9c869f45cde4c31c694dac94a22ed1965eb444ba52aa4c60a2e4c3385aa36d8b8d1264f9297391d5e99646c5fae622b523298a263557224dc229d8615c99afc7718687172b72d8a727c619b6598ed344da90a8c8396e5b759112e486b0c4766a1de1a6d2268698636d737b17e5bcfcce21c53996e116eb913ec3458f45ea2248488a1aa7266f239d864ec5cc44bd768b721682b9ccb688cb5dc88cdc71c1c9d97a4a622b726288b9e9e4f)
(k 8 12 0x4a486b144f97ad51361f5262249b112499f546444c5355224dc9b1aa82a9c770ee87136b7458f428e1a4363a888d1434c382894c7477c44a4c36aa27d8a27c8c94f9d14e4d2f5aa551334d90d6191d44475c14759d6aa47475b28ed41498c748ec4461c366a27d8a244c30eea76a9b474921416524d55588a323b5054d61a9d1494d69e445da619056886b26a869353ed3c49bb488a0a86b0c6ab44da28c4d9d6a733aa4a225ebb473996d11ce82b0caa2f471c751926a65ca449c345cc456a18b0d0eb1d2230526a27d11768ef4354e475bd415a2474d5435865510e27cb77690d2e488c754e27cef435862dda26d2aa8289f88a324153586a75776f)))))
(br 144
(br 90
(k 7 11 0x5f96ee12b31d13f131c6b9136c3216899474a5c22fc8b5c8e761d2c4d99616ec326cfe274a729a9f12ab74588727c8fadd472707d5390e5b8934f9131371d384c33f8e121cb727d168516e474fa3a5355345fd55c25350d1631d4d8e3224459672927aaad249ec658624cd512644a057297)
(br 130
(k 6 9 0x2dc9b1125cb444dbb475a6e214975c9314da9cb6907ac889a68449973747d0d94a164dc8fd65dac3)
(k 8 14 0x13b06976cf48b89f3b49b93ea7a48edacc750d1499489eaddda8bd348ea1a4667a4753dc2a54948ea4a898d1c97aa6565727595327c2aac64f7929654cb19ba4e98dad4e4dca5ca49ba535b287471d2939295ccf62e4a559292bca3e22f3712eb9a391f52652e113a4b853b849f4292b112525bc35861e5292e4286531d435a35523a5651d718e13b66e948e15c847cb4cdddb594c51d11276a52e10e1448892f5da2851194ef47a1da61d2c2249f284ff271793b6963b64ea32321ecb9538812f5da972a8a747444a52c32c2508a1acbb4da27c9711f93bb4769799ba86194a78f8e398b841f4e15d8b94b953194ecd4565a22fe2e4645ca635543471c7468cf54e13a9727caa91f9ea9d865347d1531d23aa6d65dad5)))
(br 136
(k 6 10 0x98c1445ca7708e14894b465864a5d7351de9b94ba4995252e19a9292529b1c6c398d5493949769355258636e662ce2f4d0db719494fc71cd66e36e371d)
(k 8 14 0xa72268fcc48fac24cc62cdc73c6c9eae5d238c6a9631726ab2a9c9fccc58b0e631d27ab692655535ab8a6aa73524e61d544fb163e47d611b76d11270d545cab33d9d96d1b72726aeb1269b2a627e6a9fb0c29f7b54c2acd53fcd91f2cd2e36e66b9828ed27659d4c1b4a19e94f98c5c76905cc95b4f7064153dab8edb6cfe3b290d5778993562ea4917103498e93d224c52621adc22f522292652f44ba513e227aaa497a5514e8b9526d0815d92e549132a7aa566ca9d9a9534d54f26ac32cb17a6c6499aae4cdd2384c33ad4d8c86dc7c4fa4c53b2c9789989a6c5b91d5f94eeb23ec316e29c8ba4ca1ab9358fae6524a5472537320acb2f44d8bf4295b5d9474bd966258c99a5e326629ad948ed545db16930d))))))))
(br 90
(br 144
(br 92
(k 7 12 0x1516848c9a57d0d34d2328ad649388186ca4536762335912729868bf4a5d2a523e499464ed4d272938ccd45f8c3a48819d9494ecd2355ce116bb0d697274a78f84093ebf36d26e11aa67a92206762fccf34897295ce36c3ca36bf33d2621ca720ecf50c74498cf3a8bf408531e4299d73a42c679cc67a2ca3c388b27e8eafc4ea16cf348acafeb711)
(br 112
(k 8 13 0x38d192b49c8529644f9e50a2ee222ec9714a5ba9e3ed110627cb74d92a149a1b8c8c9d34513737538792a452562bb47af44b95a1b51e4648fb9c4eaed4e12e47b8d46d52922f4524a6f64a6262c529102bb969294bc624f2352f26113ed513e54ba72a55c96dfc4d9844b14a499fc4d93e49aef56464e926ea1d5c8dd248da273b14a23c315d8bb2c4e72d24a9f88796907b1a371fa98a8cdc8fca43ca3d1b8889da227946caa9d32d51afc839364a9555b65217f7916458ca6b226d1b9c8bd46d2d12da9a4f1f8c8591164a9a434ac692c3)
(k 8 15 0x284b1116d116653b541a4894a54242d29548e332cbf588cf2fcd126ea112d5fac50f1d0a13493e344a18e89328562474cb8388eaddce2dc8f1a29f9b8cf32d2e1d434aa444a3224e3ab11264f92ea1252e93e856b3ce923ab1284d143c4c5e8bf32d6241d5216ed12f4cb50850b4494b2c4495274af62611ecb08f45af64e9b1437687129b19589196891f51c5e94f891719e9a52974889232b1112d1112a119694ba62619468a3254a7229dd35f15258996831d2a38b78fb6e763b5111d2d5142811968f1969d938cf42ced11294b4488ac46aa72a18ea944f91e1a476a7c8745949154894b8874a45bd644fc749ecece626d075189b524ac97e6927aa6ca4349428dce43887ba697b9ca24a6ae213a83acc6562c3)))
(br 136
(br 156
(k 6 9 0x15b41c4fe3aef1de9ea2e4ed27a9a3c688db8fa7b2929e75c6c6d8db8f94b2fdde1b75d8c8ef3467ab9286628d15645258adb708ef6193d5557236e4f37)
(br 138
(k 6 10 0x15924461a643be5a36cc32f4f217f591c2aca6448d2503531b6315d24953dac8c5385329d142bc9d23ae92244e14ca3c83a932910217f3f4f8a359892a7c77afdb6b9)
(k 8 14 0x4f53526a8c9e447e7a9da6bb122e9aa44a1ab29d92936e6b872869a8bd458d136e9e4d4bd709435f5334a6b3991365e9c2346765c8bd5645ecf587630e1a9935386523bce9b093d3bd355ccfc61a9e47e771b26e8f92574894afe6a24a46e3abf17e9e97f4f6b24ee32c37788713f0713eef13e48936c5102ac89d75a7624d355c8b98eafc9ba4ecf32db6296c324a9ed249bb6c6191d5f98b5323a9dcfc14d724ccd56649c61a331b24a6da929fa6b3724e9aaf649d225268f535ed443ada23bd224d4db2cad11d68ea7a2cc9f6da448bac6324f4db2329eb4468ac65251c6da7661cf451ea72527a6d6a6ef165a98c38b93d11ebb778e19fcdeb221cc51c2bf32c9ba36bd7491d19f5d1868e8cb758a1519849a99e5e9cc33e6e8519e5ec9d332d)))
(br 116
(k 8 15 0x6736c349aa7911f6da748f8cb899733f0bb36c4790ebf708b3898d52de4e2fc59b562b2d14a7084dafd0e2eccb5b89332d2e2dd174591f524511c434ac4a145c8fcfd3e32ca159ca42656e2ed3e9d8a524e9f8f852afd0a499962c4bf778ef5987f12a2ecf2e15e85fcb4b2ce62f190db589aa4c97a2fd364fd3927251cec5f997455284baecbfb2e265cc345e94e36cbd1365e9845f9b77f0bd5f8c55b9b75317aa3708bd17a9cbac6597b45529295fc6da8f5328e261ab5117665d64a2ce4acd264e5257325)
(br 140
(br 104
(k 6 10 0x286e128a3eac43e93aa533a2cc8f6a95a9c87125cad26c7c4a92225c59a3c58a2d4a29536cb09a594ea116522044fd15aa14e6722d1b52a1447dc227c40c4cfa5453d528952952224536bd)
(br 92
(k 5 8 0x813853b29236ea248a143c95913edba89c2205231f0dbb08d516662d8486d450236dc233d2293)
(k 8 13 0x6932c3e9d7711da24ca5348939492d4eee2610ad3168a4b6ba22d3b32c93b0ae28123a938ed2065a33d13459718da44a69278b94d6da1a65525a4849b6cef24e29cf25347144af6a24dc6d8846597a712925ec96ba24b592462a4ed892774d17b2535440b326753b548db434c3a112d109172e8bd388bd929abb114d5e88f77a1b51a29651f4a690e4ef52912926597a49c7486a76a52caa694d595168dd1672b12ae658cf498a5a88eb30c4f90f1d10a5997aa54093922e86b2c3faf4e243447b2c8faf475a4d6222c970ca7193a8d89f869a46198a8519e9310b4786958926bd48a64399aa4b53b47d862fc409a44798a45a144e58a938b81a53f2d47c939a97947c0e69b5b89b28d0e4b4a34fb1435893454fa56aedb62c51516249d3728f0bc5891cea3c5fa731f2ba54e6ea6d0d7ae1)))
(br 104
(k 7 14 0xbb49c891c7495652932a8992250c7c5c94a94b9c89a92bd1c652e52cb26e719372cd7a38d297393722d9638c22a535126e94a2c9ba533f16f1b50ce44094a488a1ce459d257a236a7739394a597452e21c6b247ccf2c6724fcb0b36a139e522b6932d17a26ca54489b4d4ea44d475888eae3392f22f712891aa474b24de721c53727513592e6a22e55d16f2d1d68e987899365cd46530d)
(k 8 13 0x4b486a3a456e28127e8a91d44d0d96d84438698a89b868874563aa10937693b15293b089faa489e050d24b155089f24d1523f1d1133894f628bf4dc36a2b9276618c3968a5356a243549293458e90d525258aac4474e21b71d508cf54c26e1a5ed531d1b715588713b462c751511d30d846a9264ca44a79363562a29c8746c77cfe3aa15cce45f89ae7561ac9379c89918adb4bca6d669218adb0bf6dc4c2ed429ccdd1f9485b97f3f1433518a5d972db2f44de523be932d2e217262b6c5fd2ca8cbe9247c92d265252493b0d14538bf2586da14bd16ea1a9a4e52471cd5462fcdb5cce63a4949fa6a6da648fae44d555898e3a1877b54998f9634b4db92d649fa2692ca47390e5e467c39352f4dba8a5a1135dd4cb99fce43bd8641d264fd4396d862ae1))))))
(br 117
(br 72
(k 8 13 0x4f44f66b1113d8ba1a4f51f9a90d8dc6488cc474a62215311318cd76361966de9473d7516a920a5ca1a6a90d4f4ed186769b49eab67693caa51c47b1474c7c8eac4ed9f88f162c32cca74593728ebf166a78dce4648c94c60a24a8dacc8fb6cbd888bd19670962d51631b8e8c524ad136e321e4991255d86dcd63ed12c49a9dab93a49d98b1986d44868bb438b3344db3a45d88759bb51123f0d478d136ce94451d18b0d5f8d12c486c7ca9986ed42d3e22f3726f0d21a88cd4889a2b353cb459a1a4d5312a65cd24f22f447acc2cd1f4c9dadb1628cc36a245c4f94e479ab5358470c365a2229f14eb311edb27b171d298c353b15)
(br 78
(br 150
(k 7 14 0xcb196b71dabf27a708d1264e18c8d186919385da565d22c4e7192b713274afc689c2a7308b7314a1a3ec31a258afce75d117354d18c8d14a49ed4e221668f23270a7ca7768e18692529dd2bb23e14e62986e18692932468b84998c853b44e17692954e223851174a148c96632e2e6da6b271c25890d8b943598e19a8e14c5b715)
(br 138
(k 7 10 0x30cbf24a6aaa42b58695196385869f24a538bf316a6b311347ced3ea4a2fd32db0712e4fa2b58627ca9538cb445333528a30cadca51948676386862c6625866b0d2629e93d599312633dad93d0e998ef69f17)
(br 168
(k 7 9 0xe72dc70962811da5ec778cb44748ed2ee7e495a23b66a9f2327687732e22b324249e4a485da4a60a4d53d88b6c9b986628e730905594b2a3e7318a53986ba32c9339e96284709e450ae462a25193a57647c4fb2c3bafc5fb0d2f0d)
(k 8 17 0x2052524b0526268c3459a1a345319ac64989116d8c4c466a445318b93b4c61a2964de32d1222db252444b98ccd494c5c98c36d24eced32a989699ac4505142649d32524b0d30a444e19ac67621aaed4d5314949ba621de6b1954870c3470a3f37535250bf88cd4aba5e47cc59ac645fa2e5961b31c38db4942967a2e66b113b50522e3866b1914794a630dcc8ed1b194ba4e125292c443a653319f868c4461a1b3121b198dd748685dd65c244d053a6524a470c366217e59d4d0d2969ec5c98cd6334528e869262fcb30ee59cdc689aa50a9e7650d3f21a3854f4721a3a66f291d33d658a72bb3d17653d1dce50c539873d17274ab325888938ee8f186871669733274afc88916769869f1aa4453b4f8ed59a9e3f21))))
(br 84
(br 141
(k 5 9 0x21a4498a51e16265621dd4ebf2528f94eb3232b7)
(br 159
(k 7 12 0x414ed24a6891f76ce42c5a3211da47cb13161a4a60b5d24a3b64223e59bb4c59c9b423e3e85893525da48531588e9628ed49653451625945cbb672276ed29ae1524e94c48fca68a49468a24c50835fbb50a7923a769292c4ed9c8993b468a6339428b70e15fc344cc16ba38529a28c44f96e2dd668b)
(k 8 14 0x1252530d263491a2769198ba9234561869654a468bb4db391299a931a4931869494c474c362f152a6584ed9a919586923861a4c5198b91d68d144de1a8b91da49253b48cd2476c5cd1429354948ba6b272769a8a1a4dbc9aa9e565da8bd5e2a494b0a2f1921ae910daca52e120b311c2d1a28cb2fcd12925bbb48f8e1658b1688e75ea9e43871a26d8bd5b8a731426d4f47658c53b56632cb3196598ed475174944ba521aa4e345396e8523e5b91f59d1432e8e32e3f2118a29e3e76ce7562933728f312529ae94a39da4a4edd2ce424d1f8ca0a3461b5d11f6592959d17328b)))
(br 69
(k 8 15 0x2c4a517aa710e539846d94e7322e8693d4a4edcc949436a22de3623cb7308b729ce60d1499e9da4a549437562f549a88a78d8bd2c45398673de954539726d2528b9da344a70c88f29cc24f5293b7324de374511e588a553886adca7398749dab727c5ba9e72524db17aa7938e9162495445b89f29c33392227689f29c332716e568c5539845893e539ccdb2d0a1a3d3709f076199616297598c35b91f21ab32525090da3b2d4e61c9514e76d4476a5c2c6d239ce46a9378d88ccf49de1ede13d1f42ced2aaa718653a8e4e554d59ce34538ed47ce647d474b93d42ced1365398447ce7873066557b51b7861ac4ed29e4e47d293b6734516232ca739cb4f22dccb17a49acc5b9a24f596a736c845396e76a7e2de3623c64adc9f1d2a7968648bd74a04e134531a28ed30c709a26a94765a9c5ea4e4285)
(br 81
(k 8 13 0x295114d48fb546891f619da5517a6d9666124a768d5196a229cc3c38bf3b4a70c6c32a8bd29c8fbb4c336929429e45f9da618bf538bf29eba324b72fcc3368c329c318a73b4c336a5cf23b4a742c6c5f97a599b6868bd53c5ea9c6dc94ed30c5f97a599b64d61a7917e3550d5999ea3152223161a344bd2644ab0c49bb4da1dc8eaf5111d286a84aa2f4db4362a2f4d11a29a8d1869b46891d556929a9193461a551aa54d7a4956715a88b72fc5b97e2fcda7918a53a16373917e23db6264a759a6a284c58691117e5e8d1599b7531a274d248fa23351a258c34f22dcc326a92aec50d745f96e39cbfa99b65998423da230ca7398c317aa7309e64211eb318b0d8a8b3143291d29e8d1a78b789d4c689d33717a90b545e91962c350b2d)
(br 75
(k 8 11 0x415252aa82f3c8f9da3b529e78c347d291a2edde9549291d618a1769b46490b3b57a7392630e3f451922e57a2f4db7689f2cd8620477538c94c8599975b8bc5468881539da30cede78a123e539dbcf368b9344a71624fb0c5ebb4622e450b0c64b44688ee59a9c89bb4f229c5ec945e966c31425ebb4929422c5da551315e9b66717a5c877538c94c8b3618bd769e62b511665f8b3538c9162bf30c61adcda3850d1aa828947698630d4f4516e619b4f24a5311665bc850b1b)
(br 159
(k 6 8 0x475173b4c3172509b476a223b5113a4f32d24a76893a28ed30e5a224929da31368a12b4769872d24a76d14f3212227491134488a1aa19c9253b6423a49f2e68a85)
(br 168
(k 7 10 0xdb34468a92232d136cbdde954869b66d0fa5692550876b6c4fb4468c34f32d172829aa9a8ad284509120d1aa6d9692529c9294e619b450cb4689923b69224d7b453cc845c9da53986434bd968db2ccbd2a87d26c5ebb450a9c4fb0cf315)
(k 8 14 0x13d4c4a3d0ca1a6ea4a7b6f24a82955416de51cb9526f6250a192986769b468a4a6da2ea48c5868d1494db45d491730d068db45d491730d1c258a2244543bd2a89f252a136ce453a3e5e8d1a48d1324e12c673451422f4fa53e2e2854e2c4a1768a147d87151425398636d359390d45eae30d171d2988a7709a285a2e1c5091e2f4e626c9316e952844796e53834c2324e92c47494261112509114ac8435562435433913e538a1478c4989a2324b12872623cd54345393e47e4c622f4a19c954da26ca1112409869f2fc4fa1c45d3e494c55092a4495a8f17a688e1509d2a73c8a72945994ac917a92ba48694ea112a4fb450b2d)))))))))
(br 78
(br 138
(k 7 15 0x232549431326c47a44888ea58ae49a9aa62b846297e6ad3c709361dee126cfb3312e439224d8db5c897708db93bb450a3e4864e5c89b246632513e1aae1908e19a8e926cb91933186a9ca7925938acc457236cbf1365c9f44da9e63171c2508a317248a9c70a3dde50e2e204b09b61a32439c452a21483c453ec3)
(br 144
(k 8 15 0x6ad314346aa1ae122e45aa461ae445a4ae91aa93a2643513a38c91875944e8655c96d1e62354e11c3590926ab24eda2a7b8b1114d8ed8991128450c150d619115c9453a535709b44457226f274d898a6f4535535708a73bc9b618d1095abbb52521ac3898cb5ac70a9c65c944dbb517172c3d0870a4b1326cb9142c31d26ae8470a226aa0bcd368e919727222b928ac30d532e6e5ce6286b84abc4f16571d247c92ba53b2333122259a3f275288bb257228b19216adcc468a6b1f709312334313f1f619573b46ad1cabc9e275f1a25cd196188b30c61ae68a55cabd0d2393a270720a86855dda7d899274392522ced45d4a4c4aac4c76cdc4fc7dc2db)
(br 150
(k 7 11 0x1aa70b4464bbcb09c33514a70c5c589c23be7a45d270d13cb0cb2b86b2385b71122659913385de4967ee905514674d84629b685708e1528aeade2638586594b1296630d09f23c68a1cb78995927d863bd1713f571b68526aa39389f2ca42a3c9aa9dc2ed)
(k 8 15 0x117192b293352aab3126252cf44f59221cbf5ccd49e94a2dc62bbc9da7e9f2cdd217f4f4dc50c4ddb291b66464e2e4db988c3ac9312cdd3250b34ee222233b94c1418b1310a62b8652172c549470d96630d22e70a26989312629a9b49bc1c47e6b5f1c2c5c39655648bc9498b145c9c335de9318dc6426aed2c270c36524349b9893126b138c93b49429e630512970913296630d24e9da6319b4aa4298a5778db4f96636e4a2155524cb2c95da1d3294c60a30d4f1869f1c29a93b93b6c6dace22575252cc3b6cad18c933226e90db7088d2957258ca4aca26d103dceb0eadcc452c661b5114f778db4f9661b71f92885495da3bd2927f31828588eda8ac2e925e36ea24bec245eb2e10e2428c94959622d273186847ea6d12fa708c352a9aef1630d2ca9e957acc5c89cd63345))))
(br 69
(br 72
(k 8 14 0x325111730d4648e97274a33bd112142d18289f888d186a32551d2869373244e27ca6344e9b88a1768bd8c9b4928752962249d318c8e14661b5d1da4f60a2862226ca58c8b144e1a4448ec144fb6c77ba44fc4c4451e44505719aa36e1ba51ce475139b8e7598e243ef4aa27a7489389c6493c1482c4498a270dae8a713e53cdc7121c73accdb390e18e913928e946447e3a3a64a3dd29494d5254148ca630dae8e33b48993186d7672a929232cdb2e48fb44e18e8e9292c9345318299111edb44c6da2623d6399149479c65ceac479cf1b1a3518c8c32f493162cb86d144aa266d88f2b5622c5d2344e929ccf8e8b3284689d29f21ccf29dda4f4bd36e2222658a3c9f29e1b2d)
(br 84
(br 150
(k 6 9 0x254cf2421dd0a36cca6ab848394e8726224abd909d29b232869193b642a50ed4756e3b4ad4789bda42bd4d274f8d127d0f13)
(br 159
(k 6 9 0x4750521a829db391c23565276c844d8655c9c23851d3b6423d226205d25e51d3b642414e93b672850c586d748ea0a226ed25305ab921328a3c857a47dd345)
(br 141
(k 4 7 0x12923ee10eea511eb90ee8723a98a6c8f91f13)
(br 213
(k 8 12 0x4c4e120a9b21c8ccec76c4c8ea6289a1476a5244d1db49293b6ae4753144c7094a89da44ded68b89b76d5f4a2952526e89a7769c69374ec9ba8f2942c8474a5212c5bc9c83ced4a3a4d1439613457223e4b23e77c9c8723f3b709074a483c94a3cc5374d8ed4a627451da529298e97226e623b4d57090d3be768984dc74bb937311dee123f3b26a92c4f4a3148724aa51a2b91da52a6c77a3ee1a28871a2709747090f4728e449dcc544d0b39)
(k 8 12 0xef2270517289c64709d30d23a948e9988e14c45623b31ab9052e4e12529d917526638d1e9314a494c36ba384db41447c4d0b692528c9374edd2899493a5311dae1248b94c4d13850a4651d41513abd14aca3a828ed47dd241db62dc8789ce49b955989313874a4c5492e4e11e889c6489c36ba564e91d29b263132522c4e18f97a3a5ce491c24669eaf91942e869bec68a584a14c4e12a71326270e948ca1b5d226989a270d167399)))))
(br 150
(k 7 12 0x2f45eb8461cf43a8a54770647493aca7ab1142db13e76a1b1317a50ba44494a4a9293a55a2271958942474ed142c317a52b84f3211422429f708e14388f1629f898a12c5313845ec4d360f6a1619b44d94a224ad24264d64db11256c4dc227c952b5a227d423851321dd285)
(br 66
(k 8 12 0x57d5929aac959a394789dbc3d97b691da4a8bd346aa2860a6ad5c4d8c92f73a3a4a1b88a1325da356335123a598959889b2de271b1c28e9da414649c357b68ca384c95e9d33f226568492054a23274a6ca7acc28a959229e8121aa8a3645e7f21233315c8bd2e45ec64ed1370d688a72942ea8f5146ca4cfc8f9de86ba447b6c5e9c65cd65c34512a329193857a748cf5993e2f54e242e911ac91aae15289f2354339)
(br 144
(k 8 14 0x49cc31731d38492c4caaa8e414d5abc6c98a3b3f125a18a1254fa6a926384b98beac509729da623b626224a5708a18e8f454e4aaa96d4c60a39daa54d478d8d5415552629dda4069726ace7562e555414d5a8e34708b7898e1324b9a8d745e8b9529194a88fb84b95392651cb69cf5327a76d7f3211a511725e9f517354938d84d6745cd24a4af6a2384c923ae92e67f450ca554ed528b9828cb6a8c94a8bd494d524a5e8e13a5abab24aaac6c4a57ce117a7089b29ae28c9db51ae91d30c82b243b54a56ba43b8d2b911a5e996d108a3287752b868a791422c50e3b6263a4cb2ae5eb453628469142bd1de479ed8613725136ad709253546a9a456c65726d)
(k 7 12 0x3bcdb45d491730d142538a1748b144c70ba70e344db5250dd58bd3a636252223557a4aa9236d138691d38470ba450c4faa2c51d36c5ccf470ba45ec4f7a550b13a64e446b24367644586446624362617b1970d745090e4d986285c26d1726889b29562565c345))))))
(br 159
(br 97
(k 7 11 0x13113f1d4450d1a27084fb4523452363c8e72f68a2550515a509e43ec6cda1368dd5c509736d2f50b21090de5494a54227cad5c90d2559243490a3d631521a4457a26d6220e8f5094a45d074453f391de3453e2230715988a2ab745d1e27d0f2d)
(br 139
(k 6 13 0x434932dc8f2b69f708bf8e8bf5288f5c9cc50cadc35377092944490984d198915445721a29f1a2b70fabf8ea6c476b6446863b5494466e870bf564db709493463a454d19889323d734f)
(br 104
(k 7 10 0x5cc148ea8a1dcbd3c89526c4393679368c92e50b2124a4d9422aa6d9090b392622e68a7688913f39113458e9594e61a9119e8387d58890c74e15b9391059b87c709e53e4750ea910a29ee1479664749bb853e474a94d848b844dc750f2d)
(k 8 16 0x4a494922585c3151c22c4b936931a494583c3441d73111534b5455463a4b5395161a10ee11d2b10eeb98a9152e494cb6234f2423a4bd10a548a943ddcb0c4dc23a4b9a78e9172a4a52e1a2843aa63a4348ed14528f339143a2c8470a3a1e94936931ae8a3ba68aa914721dc32d308a94445353e23cb75495a4e542e128e73a22b9298731d29b21c27cb7398bf4bd364850f771114894a25349315373122298d3c51e42485d3131479894b450a970a264569ea2ae4adabe216a2a2c74fb251d28890d1d270a468a2e5470a725107588db5c9f62a5dca512f70a628ea6e5a23ae95244d8c2475473ecc48396e8eca553332429d8854b45e8a921cda26ea9285b6326bf21898932274711e89cdc1e51eb717e970a95fa1dc213f37223072dc8393e2a5668714248a5e3a285494e49127649aa572ed))))
(br 141
(br 84
(k 7 14 0x5f8ed3a51ee1112a50ee47ae43b94f1d1723bddc8c8bf4c54a24d7226e8f2fdc2242ef26ebf8e9cc748e92fdc22fe3a4cd17344a798a6c7691f709498ea1c4797e4dcbf29c8ea1dd34f14e4787729ca647cd647d29b987759cec8ca1a51c8caddda21cb7a78a9d1c64ade4a33c46adda313)
(br 72
(k 7 11 0x7720adb24ad126aa68e30d24a53acc629119abbc2fe6e4392f296764f50d989864d62644ce98ecb42fe8e5248f3be6e4394f8b8ef739312cd4f3910d7491d29d725451d6890d709312f4e15954d4d63345)
(br 66
(k 7 10 0x30c52a4ae127b1d24a6acc450a4a255a261c4c2f5361f4a7529131d2a564861c8490d45315c85fa6c76986ad24aa5708e12e5a34517a5b9721c2bd3a5365994e2f4e1528d16147d23b1750ce45289b11ead1025ba95c2475d22dc89a6da226c869d28f29d432d)
(k 8 14 0x92c4c52c74a4a8eaa89345ed244cc345eae25262a4aaa4eede3853bb48d5a8e34989c21ce275d14e30e3e30dce498e13257b45226709255544a4c45bc4c2f54ae1ae8e92c464b4482a3ab9136e1a29e42c5c23b525898a144d36355174957247d866d0d15babe3bdc21a31d12b4f2cb313841a344a552482a5498a27991364a93c88a76495c298a27d52a88738468a6cc33693b44513222e1ae89b2cc73a94a7a2913384899c24971a0d1c35d17a49d14af9c244eba24ca7a29e44d8ef588c34a91d509b64339136529424652a2951228449b8470942a50a35bc4c68992316269b23ec33c847a844796f131431d17a496269b26e89b0cdb2d))))
(br 150
(br 97
(k 7 12 0x81142950bd9b86bc1a8c509232f13b88cf44a911384f3211a2cf2428694e4dd4628ce6b70ad6889590a2e8711390a1a4851123288b445096f0da984aa8490a6cad28dde3bd378ba3c2257a2143ca3244a45a248542344bd486229f)
(br 137
(k 7 11 0x4a4b145521434b2ba48ea1a16f534d6334f14f6da6a29e83a7eae4ed0e26c8f2ba9aa7e6e23c489c29f938931425889590a3d6eed1b60b14f99f5393a0e50c13b0e466b64e59f535bc943d9027787b2cd7e38442c1c42a7337233274f8892156e26c4f922ed16256c750ed1)
(br 82
(k 7 11 0x22e86ac46d94e1f61a28e2221ddae1262c92323241a38444c9470a9ced3cc84949293992929d026a921648c950a1430a224454e76a444c69e27cb7484ada531d2630d8b93b1df1d999219288ec65daa9)
(br 77
(k 7 12 0xb1152e9081ac8a94fcbd2109f2a5d221465ac8bf23c871da9f978892b4a9908345e8852f48a995522fce94887c49992589421b5a2629e4485da2fd21538a92862e1029568c746292129dc64866e594e9a289cac61b3112946692525a229ee924b594bea648e2e3a5df27)
(k 8 16 0x77284a2a142a8f29516253a24930f61dd6e1f46522a6d9daa93153e1dc3ca7d421d2a717e29d42a3115548e350a7d020fabd0bd42a9c408e6a316eb288130a521a47d17a74a15da36e2aa91256d855519251ddd24de5ea121aafa2a1f55230ac4689118bab51e2a48549ca3142550f64f8bd539e5121dc509f458c5ced49b841ed7e3b47687739953a7a77372234d42d3e434869db3714656d1c9796317479591024fcdd0b53858c648bc44649630d9887d33c409da9f1193e9da3b5a24662e8f08f6493ea793877bb5172b2d11b61c5a245dde739dc6ab3c355a28bafc6a9a2a78ea441f51708f6ab4632355d20fad12c5da2c62217eed242a715b170aa568d548b463a204429469108a2fd152e9aa494e942885454faa92c45392168ab5c287)))))
(br 168
(br 24
(k 8 12 0x495051a2d524e9da261d4d570d7450874c94fa384d5688d55391376925355866d081228e1538b9284bd3e9da2e5a22e494c14d561a1468a928689b4448eb0cda27ca126c41cfa93ae913384c91d2a11b6b93450b391925c8b92848a13eb9143251734f3e8b138436d26b9768c91c24fae54e29c632430d2f44dbbc50a7d87151665e8b926e663a5112233317b250775c88e83d3cfa0db9ba7c70a5c59b3dda354b3539112263f90547bbc5cc358646444c145cc743560ac9385a291)
(br 60
(k 8 13 0x2f48cae4c917a52b845eb44748b93845c9148889f5e9f64a4749b17ae16889f344c9082bd5384d57b1347488942a5768a11c250a043250ad11429f11254d1e89af58721172708d18e8c389925988c54f55514335de882af5491730d1a2476922e61a0dc689aa7c4d926b12f49b966a13694924c8d21aa5292b11c2a1226bdae8b936cbd3450b391922e4a1228b90e2b117a6ac945ed3cfa27cc5276bd3254e172932b4a12f5da2c4a1286ef27c90af587150d5688c953905618bd769112270518a41dab1d26a709d30dde8d124b1117b1924a6ac74589a30d36911464525a30526270c36ba5245e9c31d1d30d4668a2845e9627d29c16ddec31b65ebb62a91)
(k 7 12 0x3a482b24b9172748c95ece4262a4b24b13a60a192ef2f4db888415a2898e8c9102ef344bd172db8c870a25192e4e986a447494236d622c4bda78db1f64a27d0d2f54e172932f5da2b289bbd0d2f58715)))
(br 195
(br 162
(k 7 12 0x13146465a6c86b84949d28c9a241662475c3932929487d8cd5c389d2464c35891f4650d689199891f1371970ce43a5022f6624a5173b4c35892521aa770c545c517325022e662294a77090d68a1486a92324b198a32474ed688a7748ed29dc291)
(k 8 17 0xd14c4929b4709da8b91968a149aa0a4c4a6b861a4c468c4e335d36a82a1a45d0d5264a4a66a4a50daa94943486b44ed2ab1724a7094e595a226dda618c468905555de8b965a493186e64aaa4a495de828bd61dec7792a4462ea491386954495a241525779118b955a49132e61a0dc690d1362ccfb2523b171aa86b448e936a717a9dbb488b0cda2e48f90571c449aacb1924a94ba488bb498c36ba23a74cc4a13448b97ae117e82c450b392329a8b9a48bf2c69e2a4a11c2532869c9f64a5651d0e650e4e7d8b9114ed35223491c339768acb2470afd4e44cb12f53545d8715))
(k 8 15 0x44474c7492a3ae124b3124b1330a6764a45e7a5666aaaef42294254d7a475a2496924c61a255111a30d18b492a858c7468c4c88d6482cc450b841b8d10d5c8b98ea62496264458647535709b494a224669e416b24651170a62464e989d7494a6270959384da5851318b3138468942496627083498972709b6723b53123276c4c94b86baa914a8e9c2ac8ed4967253513564e1474b0cc6f61a30526270c9474d54d51287d3845ca9c8ec5c449c2c312650bb4db210bfa78e7438cb4d919899314a458c6762465311dae1c98a4d853123ad12528694d59632b123e5eb8672384931a261c7c92b9c709a261af4689db49909491d31d1871914e76c352345152142e1928a149cb94762e26c5eb8470a62b1136a10694f942b93e8c917a46b851d538bd285da2845c942ef25450a7c47962bd081a1c5d8715)))))))))))))))
(br 108
(br 130
(br 144
(br 146
(k 8 12 0x2bf4b46c95cfc9793e57895d1d371572f2573fbb9472b73f4df02eb2823236ba689bdcc4edbea254d3727eb9102599529daa9515bc598a74fa74d3ae96f5cc5c97a7db0c9c4d8d15289f2bcfa2cd435c93f2836f17a7d19f43618b72bc3919ea49948399e7b25f416689d2e43ea92812368b24eb30fabd6bd8c8f953575ce25c8b2f5ae26f1f27ee74f91f49d4e47cb323e9f166a957cec57c50a7c2753ea7166af938b731e8f26695a7c4fabe0e186b72762f64e69a7c4e972a71c65cabe3e2bc9bb0cb0916cd36647f0eadae59e0f2bd156a528461a75cf59)
(br 155
(k 8 13 0x1fc2fa5c5ea3c45956116bb23eab2ccee22cd14fd0e2cca324eab47b9c45a3abf89b1668e9febe30d331daa0e14a0a67555867e444a2c6c52d170727f334793322cb34fe3eb708baca921db452b2c3476ea26ac3889634fe7251559b0b3c26e662ed1ba28739fc8f7591b47e765fd2f33e3a32c3fb05512764ea706353a8225c75a9d664ad412af1f459773b476b0c45d75415e92b2243ea6d2ad724e9588fd5ef249d1f24e88de5a2177275394b48cac986a32c253c9eba304a8adb1124eb74d68235c5597727768ab2dc9f8b760aec5c94a55a5c5c8b761a8e669f)
(br 143
(k 8 13 0x4d53f13f6f29a7d13e59d0cb7a364a6ae5467e34ca1a53572831b4feda18735576c6d709f544a4a828bb693f4d44095333b1b346493e29d3f6b881534a0add7221497dd4b6d354a504d166d14266bb2bc764a70a2ec53ae68625caba8c61aec59abede514a3aa3111c45c93a852de5cd34fa274b72855327186478a3295ae4fcb322d6e46cd34cd4e172bb21ca14f9531824fd444f9c74d57cec224952aabd0e294a8459a758655533529352dc55c9ca9ced5e5b438e2464e7511266c5d359a56c8b0b74594f7b20e71a567316e40a7c45982a6a257359)
(br 140
(k 6 10 0x17a7d29ccf1334b94eaf25e6bb9c2be664bd86a287d6bc1c8387d276bd2568da2daf5711653907a2a774728253561408a8c1c2aabd1e29d332bd7235d566a5512bf455853b27)
(k 8 16 0x2bd2f2c6b596fae9332fb3fac97d17bb1d7499d34b7aaf51c88eb33eaf843aea7caba2cb7dec97d4ef25ec58e66afa7c566828b2673fc2857dec9495e9f2fb531a33f2de5ae7e8bb69334e5472be57deca1a968b1275468a50d3394a7cb794171cfc5ad8630da66b93357d4eaa5ad2f30cd11c6a9d0433e97332da68847a5d8699cfeb62bca9624a99c6a2dd4618bd3c9168516d7193f50572a9d3453a8b39a48bb2e49fa5e38d7ac32deae869cfed68b24e8893faca52d10974e64e49e8aa7b0c1c16e6195ec59f4579024ed546993f5bd0c5b8c32beb2a1838b716f3f0fa45d749fa36c32dea713e42e5e9f9775168f416b857d5d1542c9d9d74727e57ccdce282d71166995f4308b9faccaca3aa1678b0a044fd3e57ae4b79da9989f53a7450aae4f2b)))))
(br 104
(k 8 15 0x13725ca71a68f11e7194ee711e2e53f4ae0e51450cad3f9badc2e4c34dd3e1ac5d9dcab5b85cd145b9a75913f3b1c71d4b8c32dc4fae51e1153753c7cad919a2925445864fe3acf08b26c8f6191f5592b28a9fa571f28a8e9639a94f9f8b395cdd6e25ea39519bc4c8fa6e59d145c8a189d3ca8c759e11454acca4cdd4f1b286979194a5415849bac243b18914449ba8b59584f22f39b15653dbd4323e50d658241c9f698a1982a6cdc53966ab2fec4ca49ba7b61a8888d645ca528528294ac35d23e50d3bacd14898974c94183abf6916e47d254c9458eabe142bb83d467e2e49b95550e9a47d67412c22cd3d9f8c32e58269d6427f17199589723cb30496b288e64958fa7d07151c496392951a6ac2cf1599289f9d91f4dea2a7a999b2675916eac95594da4acd14529861571f4f891739796793753d466b27)
(br 154
(k 8 14 0x5bceb28ab6c6ca7a5e9f8c329c998a89b937d3975238d889cfd2f9c857a5c4eb0c978c35b89d57a6448cc66592ea793acc97a3247c5cbb4a7256998a82ee3e67d5ca2adc29b9c4ea9e66494e733d2f9c84eb5ccb1aea7176285512af4144951a78a713253aacef1f0891dd86768a34c892aed4f3714288a7247e832b93a7c27d3213e6b1564fb5c5b84a529dce3448a3294b726e9f628914e44fd0445c457230c7b22c57a65662cd2724f3753af4a0a22446d24cf0244ce39c893e6453a67814e47a3ac9bc9c50ccc75891999323dd2857d4c586dac093329d231b0e750aace38a875d4c8f9ceab4dce3ae845d846be0473b046bd068a49d1b15f334ea543899a39ccfc09594e57123781508cf3347199aaf0895c99659ade82a9)
(br 159
(br 84
(k 7 9 0x494cf1d22de72b12b2a12669291fa4ab267492a865239d079ce04ae8cf47e9e769454a6677104f90ebb838e32cdce564b3678b92cc8ddd492a7459b3466c555e34ce93228f19a43a24288c219d02b92cd6f41)
(br 89
(k 7 12 0x2269badc95b9caf15f26d0b6795e2828552ccd5bc6c8e95e333410a751928a2d0491a9e57d44fa1ac8727c8f0be4fbad1b1ae972bd332716e8d95e525413e90b7688f2bd33152364a64e214a15b823c9dce49ca8c6cafaec8ea2d9e35ce749d5f39)
(k 8 13 0x8a49adce72bc9b95671ce4b8abeb6c6c67939529562ad5e952ba47d862bdda2ad3224c4a60e928c58faecd31c655abe6623b072232b16e5dc95d648ced12914b2516f41cc964a0a5223d5f8894a76a475d1764d8bb9293233dda810bba0a564e4954924aaeca44595d5dcdc92a3cab246e39ca7c408af48d72495564966e4954542ca89c4a499e4456f371aec98d85b9dc83a6ce326e8fa3e665145dd046b9651c9255da7a91d464e23c71a3f41162a0d2447a87598a8cf38c479615c92555e3cab8ed744aa23e2a428b9ae9c447a2671d8c839ae3051127d6e2959f3716e676c2a4b2672bd)))
(br 164
(k 7 14 0x8f9931b2ae39dd633e663b6729f11b6b95e951ce4a5238a84fd8cd32828cabe663148e9ceb122aa19c94f33467a56e729eaf19b1f8daa48ea8a53d1f8a8d79c8af192d711d29d9f3747e36b328a85859a5e3fa3e47b5c64a3eaf2c649575a78a9a2b3c5d66ea3b9e361324938c73cee2a236839ce911ae49523510fa53ec6599239bac67219eb920ec323e83abe66bd)
(br 169
(k 8 13 0x12f1462ee2651e4a8e91d97ce49ca23152ae978d7a79514ee3f1b0af34e0e5453b8f90753d9f331255662258e8211f1347cb699f3726f43a893954559b0c9c4f9a652d5e2563639c538cf6995f2709f4592757ce46795f3323e7388b67c6c8a2333314d88c9c45c6cf239c5eabc73a7c4ab3e2a4e65f2b0e79c94f8a9512745794caf95ec313a8f91fa88bd579f48f95e9915e8a9294e62250d39a8a9e4e49ca7b3c2964eaf29e23a9e36b3)
(k 8 14 0x1252831523288919b097ba091958476aaea327159506c62dda660875cdea3330c335e328892733e4639ccf8989bd456192ce45069e4765e83929739199b89f1cf4fa285ca7c33e96a313e60a5c4f952d325271abe2a313111655ca8b19322515835912a5496627cb35c9873066e53caf5589f2ccc1a2d04618a0dbd6657495282814f8b92057b6193975172c114f39d1635d834b14f4593e22d4e67a8c5cc9c97a4ed329e5e95229f719494f5594f71abe7269455a4a7116e67cdca2b24af96fa7947578b74659e4f63e8b16f47d6e4dd39679395395eb323e22d9e539ce4e54157a54519ce33d1f5b927539294954157aa63638c69a3e41d1f57aa4678e357a544e8ab29dce67842d6e7325c4ea8e6e2e5452872983945465418fa7e672b)))))))
(br 137
(br 138
(br 94
(k 8 14 0x5ed275c4608b796d7458cc92c8c958d1258d7249ec3530eac28b72e67a58cb3b0cd4555122df2258d722ecb3b0cfca2ae2504a0d86a6496565052dae8d79ac646b9272ad5e678a327aaf479715563e33caf0fabb9fc844292a58cb3ec84dadcc128f61769531c73f18249d748cac2ed3e85d619612b4a3a8c9727e9b92cc43e98616f53398a326c4aeaa98a3eaf718a325d722bc975594b49ca096a4cbbc4bd7450d5f2120e4853b4bcfd1f592e6b0953484b33e8b328e5b9f69e484a3d4ca3cfe4a2dce723d6a23d861c45bd853339)
(k 8 13 0x13f1aea32e21cc9960972af296b70ea114933e8af0a122a6ac14c9dc7687d4991a5909b2ae36938992d4b9236abadd462c4b72ad2e0fab10e6b55d8b51542ddde28e3ec10a3abdd45c96a791434b8ed2d5773f90a042457219d0a56858a7f414a64a35d2f1ae971ae5bd5dda1fc2da5caf6189319eed47425dce815a91d08a4dac450bb439d462dd2e813e9292ac4b8c45192e95a044b8c193cd532b311f908e32ee6a28cbb778bb2dd2b19f353382dddea31debb968992c4599335324a9dc8459cd43a4b34ccad5e272b8d04a7ca457d6e49d67531da4ccac2ce825a933358d8679967f19f1b13223499a09daaf16e2dd2176aec4c9da11eb72ace3a0a5e7ea919a33c62cd490ac56a4852b2366788d57cd58633c98a36b13e8678e357d6457ce47799f414c9531deb0a3c67a631b2adda95))
(br 140
(br 156
(k 6 11 0x4acf45ad745c62e45d5d88a94b291e2fa67d155da0ae2b11de23ccf4192d22e0e2d5255789162af45d62e2c2919292753ccfa2b248ba9e35ccfa99252eddf1d0ef8b8d73bccfa3947978b751e9f35)
(k 8 14 0x2a75f23c47a0f4f2be5792e1fdae838b79bd2ca78b77794f29f5d7588b96645e6b6f1de71a6a45d2b4b24a8ba6aa9578a79df4b2a69adbca794fabd74a7aa54623ca9adcbdb3c8babd772d0b3778b73f91e1fcafbbccf1daa094177d5d2e3bd5f16e505de47d8c96d5d4625c22d7f5b9fca09728f758ef2dca0aaf075d8ed193251925ecf4b78b9a3cd55f2125aa88ab176b70c92cebe41a5c54abe2e1fca1966cf16f176887d3b4c92be6795f4190931282a3e2ca7c1c67956832829eabdde2c741584a0a9f5d15176db4a895168d94b294f60941a8d1457adf2da995f28a5aea341324a0bb46ba9e6795e62d96572729e9d941c2873b46e24dd654b433e8f2529f459589ed5cabcec67d1e423bcb7a5ea3b5c45986e72be9ea9eb72eaa5927afb3ea654c549af4714167cdca3cbe6b1b))
(br 142
(br 156
(k 7 11 0x12f26eb727ecf27e67c846b8af5b96f9a9a235cef171352d557578b92ae7e2a31b1ce55d8d57519172dd76ef0b5948659ba3628caf5c88b3bd56b311757917778936b91b678ef4fc57c7cb8cf4aba7f511519fd956ebd0ef5d92da98a35c8ef2bc77a7e8d559795b45bd0e6e1af3f4dc5bd3e36514a99df8518b6d49652a9)
(k 8 14 0x2dd4b2c6718ef55a52af2a67785bcd477d4ec6a30afbbcabc7c4dcfd6e38d5e5159ebb15312f2f2a24bc7e8a2be962cc54503451795bcdc5e96eab9fbaca5aa645c9ba8eae35d171d737af907146d7b785a9fd3d2b650855d6d6f4bc5c499763f85aaecc332d2e2dccb30d0f070fe5292ed79f894adc25d6f3f28c2acb79f897a1a76bb7785aca4aab8cba89b5aae48b96aab5793f4a4599533767c84598aba5eab30dce2be2d5ce97d5d5e262546b6ef13d515df572834f15f2ad7654cfcb2a7f375b93d4ec5b95b57d5d37116598af55cfd2f6b8c392b73d7d2f0475bcfd4f28aa7cdd9f1b))
(br 118
(k 8 18 0x11724a94d2c958ab2de4b3f0b1408d2d457a16f51688a2d055954937494b2d055524751888bb204aea6ad12a6532726e4ad379eaca166b7aa82be7e2a66a49e562eddf4124ea98cfa3d4493cc64a5c4812aeb31df3516f2b19ed124ab6a6aa994c6c948735e996619173bd0e2825dbbc49d3c4ecfc9fc7d6e1debb1533f17717479715045da4f534fc77c5ca0ab335282acaa55e1cc9b1de9a88f2dea6a324a438a95b9539baed9f2d1363ac8b11654946c90febd27e8d946c36b89f95c3ac73a291fa9ac28d91b26c6646c8e47d562ed272a66f5f1564ddd6604a98d947752be9fa4e835b93f49cbac7c8f96626d76ef07d24cc3af93f2a6ea41b5caf9565988d65977174b94b1fcb7a8c972f6bb2c6a88b54ec9c4b9773f67846b24bb26a325ae54e2e8b07349d1ebd22e4bacc54e8249cab9ea5a9aa54968959aaa55f21)
(br 136
(br 156
(k 7 11 0x2645bdd4b9a544ca2ea530a4a97ac513f8bd94909a24dd2a5ead4b28b245ee2688d733c55aa6ef4a971283755ecb4518e34a91f22e71e154a53d3fba8b7b28ab166b95ad74738b9283211775d778b957457c856638c9bb5d2a49c77b8d371aeb95ed54b99a247e9e7194f12a4ce049123e5a922b91ae73a973a53d5b173731de54daeab16ae7c28a7a96ab46ce3b687753ce32e6ab35)
(br 141
(k 6 10 0x35ce726e5aadc2e96b5116a9f93f95b145a96b5054f95937908ef68927a9cb46193211b41d389bd04e618695b287324e69334b91aea55acd42bf4139aca204909a4909f4b9256a55a8ef55e9f55)
(br 150
(k 7 13 0x1669d244c1166b51de2dcef35e7e8b25222d1718a61a546baf6de29ee72df174fd0733e9645cb322e4da559a166594d471a54bd93abc47a4e23cafa9bac52ede52ebe2a6efab8ef19f35938a9bbccfa794f9ba8c4799e58553afa46255563466ebb)
(k 8 13 0x1073bc5ba3c8395f7799e971de83947504a3cd445cdec6a32fa2f64aaa97d9a93d56d35556962548fa2f352972523f55b1abc54e2e4dd17b792326ea9d7cafb1aec5ed2a45d4a2ccd72ecaf5a8c3a94afa3eb51c78527775ae9434dc71d06ab5715fa9a8e28f53a095fa18a9d7e6a53c2cd6f1741e96eb2f254d6a2eb532e7519289d282cb282a9ad66a54c4e95e5cad6aa26b171721c556d775cfcc2a4277859599214ac77d1ca0cfd434093150da26957a0623459657e9f25286bd95f6595fa7a46a5282952be9597d52e8647e8257d419fad495a62505a365ae94159457e832115654ef651d4b65acb692deb29615a8b3a7d745a97b519a8d71ae5dbbcd5a3e32cd785976b30c390a54bda465aaf6ab27))))
(k 8 12 0x15d5548f9877111661aba96aaa5cd6d2a35d4b449d557a46d048b9862ad6a54ce730d4a12f172e644a2cc340857a2c5c9971730d1b3526a3e93245cc324e9959885216a515e8d3ac3bd1b3946c9acb51655cbb3acaac9c77c6ca2cb503290a88b990a633512298d65295295d09b5c98a2dd3b4124f594a50245c47a83272b32d1531b4c893d74acaa4aca3681588b9c853924298cd496a7365155909662e6c7411519c9459392796d657b25))))))
(br 136
(br 144
(br 155
(k 7 11 0xcf554b7cd4afa6a4f535b6b349ea4a6066aaa93334d2dbb93d4d555b6b5cb9abe176b9a0ac27689b1dca9ad70713f8b136529735faa96d614d0dbe6b270a52fad2b0c8f96a2dd434fae4a893acd92a5a13707aad649a96dd09355b6be3bcbcb4eeb3b13e4f54a5053d6956a66d414b49ee6469dfce3ba88b9a96f1373f0875abbcbfa7eab1d)
(br 146
(k 8 11 0x4dccc83a3e5ccb7d54a3d870245caf2673f23e9fbbbacafaaa1572a204a6ac29d668bd584598cb5853e9d3e8872ec8f316a9a742faad4a4fcaf0b64fcf24e89d57a7c34902b55cc9cca89b2f4fa5bd4a27cb35c88b584ab1a75311655ae5ae12f074cca5abd8615e6453b6f2e4e331b535859b632825054d5864e5be8e4acb99f9df3b20e42d412b7334ed1e54c58973418f8733bc75176618f4fa49d3b598a3a4eb924ee32f753a192b3bc93d0eab59)
(br 149
(k 7 13 0x47cd71613e973618811f48d53c545c94e1cd5a649598a8eb35eea850faae8b7768c34a439d4cc3ae4ab46f4a5855d5b4b6a773d4b72a35ce727a9cdcd2d48eeaa51168d88b4b9532e63a2e561ac9619d95d5864eb51865bccf4e8d7276a63bdc62bd568da5457a3e46dce654b93ac94db5ae1cf1b8e842ec29d186e3938e35acb79c795506b355)
(br 143
(k 7 13 0x50c654b99395d56dd661535b693d38d539d85cc56b34127675a36614aecd51512a8a95f422a7912a676dec29a7c8dce493ab2b54189f2a3471775754f165049fd360e4fd571de71ceeeb731ae4f4939d78b5c877abc56aac9aa749ea2ab9b7a3627b3b49c5ab36a75f2a6ba8d138c5dd4e4e2e4ad27b536b88b4a51b7595338eb355)
(k 8 14 0x1332eeb52737527e99c544b55352e66a39595352d9fd8493a72a389d16a8f9fd54bda7e24f4d4b5559485ea3c5297a5aa06c230cb513f554e83ea7cbd214aeb4aa51ae5463ab55c8af2b33f1d75fa98cd27e8b2cc5859a5ea044b907459664fd024fd7ab924f5324e9d749552742ee4f6120e45eb29d84baee4eb977877c9d330bd93abdc74311d10655b5eaea38b59f89dbbd5f1af3f9186b9d73f998cb2a6b32dacd14334eee46edad78b8e71024588f4abac409164ab5c22d4a2952acd116a9c760f3d)))))
(br 154
(br 102
(k 7 11 0xaf33c4e97235d5e4b93f4e5162dcb940c5c65a6e4951f38d060a72b38d722a6d74c51f147373b87522c7923e9956a7c49ef249e62a18c32724cadc9f25e3ed111b8f8eb93a6e2dc94a7e2eb315e205ae679691164ea376d169c29d638cafb7de63e54e8639d1f35ccf9e9172751b9893f49e6e95)
(k 8 14 0x38c256731f0978f8ef98c9c6b985938a796cdd330cb93893a7dce166eb49e2e779276791926f7922f432368acc48ba3642dd6b324f553c92746c75c5d0e4acb324eef24f3751893cad37287314ad2c9ba2e5e5313c9374393717339133151659b8b6dbe3f1b1ae73ccd4626ed71af4f1aeeb1534de3e6bcec19e73257658dcc52b752529f8b4ef5a5256235735d2d64e2db3729f1796857a348bb145bab48fa64b58a8bd6f454e3e5be6e8b9cd651d6b58d84c92ebd2869da5666e9181de9bdd293a47cb5cdeea8b91d23ba71a28bef4ba256ca2a31d26f3b5a87322f4b29e8fcfdd633d1f1ce6ba56662bd4f1d68122ea7bbc53e2eb311f39af6a796abd0d7b6941988ab48a562b3d))
(br 159
(br 74
(k 7 10 0x5dc1c75cf4ef23e6bd4c49e0e2ee3e3bc8acc533b08c323eb3a9a3c6599e49efa19f27b0927a9a7449e3e54d179896f95aac505398a927a68e72ead7aa8ef9ec6c2d32735e9a35c66aee5a35e7a2cc8db5eab37)
(br 94
(k 6 10 0x1535553719e7791741d373cd2c5c89b2967235ceb5a8312974f48cb53c931156c32ecf498941575593533d8a88f46d6a4cd15929272e447c6cbaaa337aaac4a8a9a758979993d556362d65ae9)
(br 104
(k 7 11 0x11d59452d55252ba9296a46eab832763092e4dd1b9cdd4aeb2a4deca5a64a5752d28725c88b725c4bc1f064dd07bab3421d856554a4c50a5751d5a92d50d31b292d4e6ab5911d5aa4a4deca41d3946eea5d507aad2c1a7375b943739317799f3d)
(br 64
(k 7 11 0x3accf20e49e6e172b123a96ba73241c95a6ecd26e92ac493a5ae9bf9073ae969f14347c8dcdd6e46d276b92746d9e25c8b24ebb27aeb73acc5d63a53555a7a762c4b98aa5a3a5591574b93bbc3aeee4b6c64b4eb2e6b250e4e3ad1b49e9f17)
(k 8 12 0xa6ba48ad653d1594f92910aebc089fa892b4f7324ae72b908b66885336b245e7b3725622aef2a2b39ec6c4f99e41e2e4b51559887779654b54d748d71d68b3bcaface7a25a9f22cb31374f91b11f2d45b3453e2e49517315673dc29648aa6e4ad4b45c9eace362cc8b3bcca315654e8eb2728a91559cf48aaab5926e8b9df4b08f4f95f50e2ecd1895514f8b9154e5673d23677a2f4b11623d3e4dd438bb34b3712c233d6154c92ab2a5ca48fa0e8f107a1907af89793ae449e3eab4f8cb1a6b92bec4a2c8f91e83a7e2e24f6124e8fd4c93ca48b88393ae5664b42cd6aa7c9caace5df5d)))))
(br 139
(br 147
(k 7 11 0x9ccad31173432deb9d3d2528671a9f83125a396fa092b2be863acb7b2e9ee91ae534af9592ba7931928afa1b349289f3bcaf958b32be864a4a7a7d2c779c63be8627caf958ef1e462a7443b0455abe9f59)
(k 8 13 0x4954d29eb351c3f91e59cf453e4b41252a3840ca6862ed472c74f988eb11eababc43b4e7a2f51f1d7232c731a0c54b08ab54d6e252b752d1614b5296452d1ebd0ab62a555e4f4afadc9ba7ac55d86ba7caf69cb4539435b92e19c55adc5ea5cc9a9e3e27458af427a8d5593a955793123eeb35cafd0ca0a964e8d7afa868d1a240adc66b151e534af92b5917275ac45bd2c47d315b97546b353f33045614d1132bd1d6699ae7a4f4eb3450e35c3fb445d96b5d172bd58855964d126e9edc45dd759a4cd1917661d4ce318a618af2ed1aab267374ace4b69de3365656c8f2c4e9334779a362a56622dad79b8a5abc2967ad72e45cdb477d7cbaa9666adcc8a967499a116d74ab169f1b))
(br 104
(k 8 13 0x2464c59e38d437388d34e3f3329e167835894f1f543a589d4959a4a4a1a3ea7b8eb32713e27ca7938e37393b4a59f2d2de8f85bc7d5649dc6566533913d4ef1e46d1d9695526e725054310e52e0c5aaab590cf439734b93bbc2e4aeaaf5914fb2d2c4eb364e26eb71d6a733e5a4dd5f14f4f24ecf15fbac7e66594aaca4a5b8c52aacaccde7252cb514f5b99f7529eafd56372b0ef2965dcde5a1873d2768e92b7519f4b336363bc9bc6c67cac46eeb1f9c8cd33c5b96ae727b1f99dc496840a7cb1a3c1fd3e47a9e4e15f9394f99a368f21629e669f7394b4cca5a668f839592d54b4e42d64f2d14b1b778cd333592be69ccca7c6e3f53)
(br 169
(k 8 14 0x2545aa4b831024aba469d2cae973592625054352e4f1515e85cb45664f390d39e8c52c9391d33b53ee223b3d53d02304c94ac6c93a9e2e62a5c4818d9859c873c6d39458b134cacb34e938cb29d218662d2ce9cc96458a9630e4e35e5a9ca2b5d23e6b93966dc4ac9d23aefe49ce7a59c6814f88fb0c39abc93b8cab13d46c8a334f256b5d2b2b29e9d94f8a9579c94f55e364ec8dcb44ace44accdae27d399b937262a1ac447a6ee91df4b11e2651d7792550d5e304efa7d664e52c49d1f151ae2dcadb4d1e25d3f3311e8e8b15cce60e15ee934ab1d64d2aa2ba937acccc9eaeb1b28269563acc563ebd15f314af18377a862663f7b17a5292a5d0f65792d574fa4c9862b27f53a7ca1a5a566bb4f2964aad64e16e50dde23d5f2724eb1aaf1f8a8cd564afcae7229cd729f272ea55c7e36b3)
(br 149
(k 8 13 0x46d3d564a5a2a5913d8da737126238e4f5d1de719d63ac94aca71d74669c7719c93d27a52ce9cc9649ea9666dc6368b2de9c8eb94a6e7189ca6ecd26e948c33154649dd3992c93738c9bd2c94a6ecdb894b2672924e4cdce1e4a3a78d766ae46ba4eab186e3aea7c93a364f493e64b24e453e6f1bb888fbaccc95671c9ebab31ae35e363a64e5645cac4e92b225d9a4ddd37f26e73a2a29b614de4f4b266e34f8cd3ac4748b1b458d729655a6e47dc7271af1b59a04a7a3e9b91b2369ca6f755892746dd23bce32372741d37a58ef584c5aaca5a3e2ae4ee324f37ac8af23f1b14aab38c8dcde7abd1ae938cf0cf93dbd3a25ae715f277192738c96a9422d8ae755896b5c96c9c93ce66e1cf311d3273ac93a6e31556d719e57b363695)
(k 8 13 0x2f6acc9c9da4e2972740d846ba62ab24ee320e8f859c7e2a47e723a4a334b5993ae4a5a3a14b4b8584aabc55a8c98b4e4647c2ad5f238a8952833713d9bc74a09d2172d714e5ab14e99ed3ca78e65d96f55dd22bd2b3b16e9b91d4595147532276d75a89ea951529b752769be169f8f2629e93d8e8ed5ac8ead6764c54b2aa8acf69f718d846af45cac3852c29ddec94a775d0b9a3a6e5043d91b474c4a6cdf06a3276bd929ae94f5345ad7706554952835dc8ac45865a48c9f2d6ba2bcabbdd2c4dce35d9a9b59569d89da044faf4a7a571e17667a044c96a951c6bdbd88349507aed664e2e494d64aaa7aa59272c6f61953dc2af4454b59ea962d6b37127aacd74a7a622eb1b6b95993a5672ef))))))))
(br 131
(br 138
(br 94
(k 6 9 0x474c314ba99619fa9290abc5894e26ceba98d7b08a371a04428813c89b25d622bd1f51ae4518a3565022e4e256495172a3488b91762f1770b1c562155271769fd14c91c6a2d0493d66428f)
(k 8 16 0xd316345162b938c64a3c8ea4e2e4732b321228bb19eb933692236ba11450c744cd04ee172931da8d2cbbc76ab22c63a2c4999391d4a59a30ca72b6ae821b09ce574b5b98c1aaca4618b928563591825a91958d0428d125094ec9908b911e5d9595ba848e9a6a71866985b3ad6e970eb5ba662e8112e66a3a578a0aee4e19c66962bb0cf3325e972be2e604b9a5b2916294d6494ce458d0412e8194d867e54cc119ab91d72995871b0ca9ad49f92e738b7aa8c3b9ca45c8a794ac45185d5a95a1f5634190a7c204c9645425241765391589274a467b4c94abc46a3a64cfe4217657bb49fa42206b266ca6c249c8eab258d245c92957c845c95f1725e698d72be4258cfe82a9186595175068a504c98b1a0d14a09a75340857d04ed3251e30dc695))
(br 140
(k 8 13 0x1752829bd2c51447e4562595824bd4bb0cb43b93e2ecaf4ace4a088f4a94b4fccc9ba5a24ab19ca66204c9272b1a4aa499a8a2e6722c45d9ac54562609f45797229d928f93bbc54d5da098252ec228c9e9729130476945a0ac6722fb250e348d9449ebaa2d0666244c122eaed865abd28e9991f1868f2a74325a9ce0d624e533266a328252a56ea4eca7a7733172a9ce49dc9e5e24f7919e5756e7d28e5ba3c71d0e96d112a42861adcb9a289f2a64a174ad28b254f5622d4c328a9c88b2ae816b95350dd65464ea50812a5ae54dd62d64e674d747cb7d0e8ab1a695d11e93d1425dae9389734e8b4d0b9a2d057a102d70b1409524abac4ec9d9321)
(br 142
(br 144
(k 8 13 0x27c60a345b976a916ead2f427c8d5897a35d5a551365887d17a8b548d145d5a1fccf53994b59c622d7228c979b9d44f95ba08bb3054e27d8616f411424fc5c4fa9f0a3ad571873fbaa14459524dd3e22c4f9865db597556ca1cdc27ce3a1e44a18cb791173d5b88b38c45ae64622ce315250ca467ae52622435d2e508b954cfc4992f2f176ef2965da4e9f40ad45aab695a7a5e66e30b734dd2d2b2a89965234c972af2911696cdc6795f533993d4a55327a772872d4089eae64feaf7b27a775ca946090a4bc9f61a8234d4b3996f0a74fc9c77cad2f9493d18669a0457ca6a661d2927e4fde49f93f419b88b5d4a08810856b4d126ad11661a15c755)
(k 8 12 0xb95044b9515da049b9732b28acc881a8bbc718b720682bd042ba54ba0aa4516525558d24b45ac8a5d168228b4928aaccfd2b2b353a8b4419b815a44fd467e29d2f2b2a0a7c97c5cbca82a88b7accfc5e96214e8160aa349a29174bc305415bcfe6e4ad2f1a3272de57d2c40ab25a6533fa9bac74a92a892b3bce62c4c11d3415450234ca09a33f14aef94959524aca92c19b851bbc26d6b4971cb43b93e2eda25e9692e55228ca0aa45caf468a8385779592a4a09a3371a25eae458b8e7e1a3453033738e9227e9f302a91465394b5bb445baf6a739))
(k 8 12 0xcf51445ae422cd29d1168f22e3e9455cd5561a042e58633d2a8d3125750216a45a3caea069abd1825c885117455e91b4115e52933318b2186aaa94a2bbd2b18b17409394b4a290a2aa66d14d719a7f52c85162ec1656eb524e30c9cd75455564245d3f40a949fb145d986854fca493936b093f45c93d268a29b279b8b09f458d14b91de2dea9b464e4ac5dbbe675916393a5a5167f411a252e5652e7f5117a518b9a48af28d533992823c9c93a5c27e4ee91a295a8d3d22e45843c9da254d6652ed))))
(br 138
(k 8 14 0x15f4bca197c61a3c748cb38e6250ccb929574b6569f07790a2e2ae6a9592f4acbe34c4ae6616b4f699cc60a4e974f869d1493ca4619371b3f83baf43b93f2111b55c5d1ed7256a38a7d044794f4fcc52b12f438b8e311e4fcc496ad32b93adc4793e4c5c64c525ad92517d3f23e9e25d3f95b9c4797253d4b5b83baacb719e364fcfe4c4b329ecd4754657c5c9495e9e4671ae98b053f4b94f26c4bae44ce9ea1c743ea4acd5dbbc9894946dae6598f57459d2454d4c8ccd41f6633fa78abcccaf9773fa193f34e56cf)
(br 140
(k 8 13 0x2a6a7ac49512e45d356b9375bd2c26e9f698d1758b14a8b1e0caba6f75518d7978a491ed7182ef29277b3c77a8ceb34e972d141a294361a7628eabb5c77b3cafa765169297a594625d172c32f23f47698a530c52ae5764bcb350c479565cc7dd7211662a63baac338feb32429b6b86baaca2aedce2431f32e5d66ea7d2cb8ac56e4853528b8b28aa68a39add4a2a9f5f1af4967c6c4bd7a12f2f5492117a9acbd3e1dc8f0eb4c4ea35efa25ca52fa7e2e45d3726e8ba3d4f5b84aa7c4ad3dce2e449a5c4ba6c8eaec8e96251a96b7778e71dea5cdca1cbc39a3b5733e35cce27edeabd3d9f33)
(br 142
(k 8 14 0xcfcadaf5726299c5cab92b45e67370b9958acade6f272629b845cdc75accbb739373452b50c939364de5698a864f26e9f5bcfc56d2e4dcbb738e32828dcdd6e4851b26f276b9fc1fdae4dc5666e50656b7256d79384dadcd799d3ca4a7e3a4c10eba8b344ad3eb11664fd51345534ad3e5a5415bd664e2ec758d15d546295622eca366a7cd70a3a09272a6b2b796c7c55976262b72ed9a2dcab589492eaa4cdd464ac6696655cfca327e58e86bb908cd34495a6ea3969450ef3746c9ba8c9ba7e9726ea7a86bb13e4d92ed799bbcbaa4a496524dc90a626510ab91a2909cd4a4dc549a33349c98cb4a2c856e4cd372931b266b99a937484baa532d15268cceb2cf)
(k 8 13 0x54c8bd2c5893527566275522762e5a495d457b270ef51d17a0aca9ac6cac8b1549655eccc32936959619a88916b8917273a9630eaa6928695a043b95b35528c350477cd51a4955532f1f2935b28b4327f2b5ec8499a3614b21293274f9175852b26d0213656c851b4583494b2129e9bc9c6bc6d67291ae6892faf8d73be9235e86236a52b7454d6622a6d79588bd2c6b8efa5c844ba562f52b5b8cb4acb1aa71f4fc9c8b9317794b5bc6c4bd7a4dd6e35cbb77cce4a11e5889b97a96d72968f9172c51e9fadc8fa8a45e6247d3793a7e5aed))))))))
(br 105
(br 133
(br 147
(k 8 14 0x77146a9c1c88cdc8e9538fd3c4fb5c47c8a9af49548afd24cbb5cafc7e4223c8b2dda229cd717f9fac65be771f4f94c5e92e978be4859e4851e4f490a3dae2f66e29cb7a2c4792e67cfc5b9dc909a229ccfdf921344da50d4e3e6b1a251c5d9dc5b86b68d4c29adea9a7e3e345111db499b84f2428f27dae2bb1f02353d269f8b16e2f99e4851e5245fe428f6b95f1dc90a7cb7cfc749214b55a4860f538f91f454eda7a0c479213449e3b89bcd498c844863e53d253e62ca4a7c94d3e2e5acb1a76b79fb2c304b9538556a6b72ba5ba5c6a8b5a9a9e3e30c90941a296ab79f874adca7a79314846bcdc74a9e226c267ca3a9a6e810536591f4592dcf94643a746894eab4f911484b5ecd452559f2b)
(br 150
(br 159
(k 6 8 0x12948468a3c9d9262a51e2952143afc6582fafe6e9f21a28499888c3a08eb988adc7652b71319b96ecf)
(k 8 16 0x538edaf93f172bea5c1c7091dc6a8a54dd635e668d847e3e973720f2f2323451f472425b9532a75f41d375f91e32d3e27e5e4dd2f6784aa9c4190a49afc8ba6f5f23e83a3c8fa6e9f26ecf1af2f27edc4a93e27c9eb06a5e3c31a570726f475f99345d0726ed7af8bda375f1c347175c9d6cada8f638f84f35c6bc5c9ba7e5e4bd9e670d7a994b83953a38a952ca39babe22cb72a654a9e3e4dc6ba2d1e9799e5fd2b0cbc9cdd2f4f91738447af44dd0e8fa5e4799ea90bf8bb445396e67a2ca59539ba5e9f1b93723e8b26eafcaca5c5c5fa7cce5dd5f17e448bf52d3e3451f372f635ea71f326a5abf0723e6bcbc6b84c914e124d7eaf91f47a5f4727e7c23e65c5d3e475470873198b21d3e10e9f95cdd7e17eed33e5265ea591fa9c644fc4445ca5ae4dd1d2a71f5b88ccdd9f6f))
(br 144
(br 139
(k 5 7 0x5644f87d1ad7ebd0d64757e6bd24668a7c59452e45396f533595f2835341c7c25ebe5668ecb)
(k 8 15 0x57d7f17e526ef331334d6224f4cfa488f33d7b4b20ab496dbb9450ee678eb4fa0e97292a28bb9ea9ca09561de8a5cb5ebe62d454eec64ec9a9af7b1aaa2b272b26a2e4a9c09253c94129eaa479a2771da5a5ae5154e5ba7eb65644454e83b844c54e5ba0ea533425c835f9413e89754b5ea71f282525865656316aa132cbd5b8c3173111565ad24a4b2d0e30d112f51e504b4aaab727e3e30cb18cd61c1ca4a1c88a768fadc958ef775f92b5dd1f67cfc9e955958a757ca99555eafcac9c33f1c2515868f839632f6959059f8c33baa6bf2d2b72324f545af953b493daaa9e3e5a54112f551027f28b5f12e2e57a2255246d2abf09e548a94ba3daf471075e95b5ee9258d9631e9723ea7112b0b5ccf2790732e7e146bf276d733cae952a79581aad2d721c67a9d3f2f))
(br 141
(k 7 11 0x33c4799e1533709754b5cb733c9f8f26a8896e16f4f6b98f19b4f678d12f48caa63e7721a67a8e4ecbd2549aaa4d18fd4ca39494466e47c8f6793b47c60cdd6f3f1495f94f53843a92bf3586bafc5fd3d0717)
(br 138
(k 7 12 0xcf1dcb297b5312a67cac5ed2ca59494ed3503ea353e5257f2b6b8b967d3c47952524a4aa5af471ae23d0d5e8d79a9551ae9527665aa4bd95854a569ab5ca74fcbc669864391e5dc8751d7e444668bd5cafd6e5f57f2634f67cfc74a52989314954120ea7a84a7a8253e6293b294753c4fda4a7d05964c57a27d414a45fcc69317)
(k 8 15 0x11d1496bd3d474bc2f49e3baa73725f1727a49919435358f937465359d8c10d71726eb792ea9a491f4c57b4523a2551e475295f9314f92923d6f3f2569790d16a4fc44a7b2c86d24a2af66e12a52a0c319ec2fa8c9317a54a5ca984fa7a5ea722268a3e0e54d2b25683cfc8e99647542346223ad7b375b89f3348cadc95a4caea84bd233490bfbbb2e2e5bcbd284cb2ff4912a5257e4a51f072deaf8bd25d7e2f51e14c634fcdc4657e2f51f4717ac090d4aeca27e7617f19a4d3c4b9264653f2f6b92b2230716e53d3c86a925ecdd9f33))))))
(br 130
(br 141
(k 7 9 0x28acf14f2723b5b28e25d472de7ebf18297a42182714857a4ab5c292cf6d8d7868b13057a122a0b3ca3cbd27549a34f242306da25d9a2dd8714e532ee5bdce7651ca9a9cb9abea3adc5392ad7a285b95e711a3791834d2764e274a91524eba4c14a4a0b469f1f)
(br 147
(br 143
(k 8 12 0x334888c1a98b12a6524c4d15c8a933447977532d8cd58c6b9529d36da4a09562ad355c9aa276a9304cd546a73313a17b53458274af3bd4db6304d519a9d9588f29e76a31aa478d5222abb18a93569a334d5388ef26a98a329f4ea445d8ee1a24519b29c78a934454ac4cf388335a3535745c95335bc84f9533f3bcdb263354e8a0ba53128298b469b451126b8cd295a251444ca562514a52bd5214f910fa7788f5da257321)
(k 7 13 0x30519252d105d48d39778cf245b650e42305a213b2b13a47d0c95b5d3f112a29ca524ae422e5292732b4fd351625cc86e62a6ca45448b6c9f88abca8a4a5767a6ec763b53db99ae5bd47242a7958974a490a3cd72ba2e642a7a1cec14e9f13aaf95898a7c4cd3ec115e55aa4d19089d2ae6acb15d8c9a223e224671e2e460e3c8a444c515eb127288b3ce223c97162b4d1cbb33ca8a6b33b18b133e42bd))
(br 144
(k 8 13 0x29299a462a711a1c1c929da3b52e3b525439314ed4f2f2a66692f98a7622e8b47133516925151241e72526533f0a9b5e92514f22be32334a5448af94c7c8f85bc7d867694716e66c7d1635d3b1af1f53b045394394943ad88f9992b41d5b4cebe276812f65e283291875b1debb9598396f339f941494a711245cac4c5de5eccd2f0cf53a6723a387d24a53b6c6a94e2de1a6d9dc6a8613e8c13554e81126bd12633ca7c5941778a75da2e3eb90ee22c566ef338383eabc9dbbca4b3e8e4ad2548c41d5e41e93339f91d266a4a5c98d1c76a1c9da9e5e25d2515a8b1f4ac87b2273e22d02b92765b99eaf1daa58faa42ee0e292efa384997b072a294afe7e17e93979595145494544b3424ca726853d173eb9252c5a963ed1)
(br 153
(k 8 12 0x1513345cb3c4ad7e67cfc6090d4ac98a769f8f91f0aeef9f868cee5e19a9f33caf13f2f2562ae3f3fbba5ca89a25249c9a363668d1336b22a4bd255d6294496fc60df4cd0b168d468a2bc8f3469f072728a91f608af5494f47c57cbc86c1c33e9e4ee5e564eb83e3c8a17298c7ccf3bd2f4ea9c5e8bf689159f92563cc7af4a7a9b491233b7791997895abcbed251167d1c668cd2bcee3353e2e58b30caf958c7c35351d6a2cae0e28652d150d0be47ae4948dbcb92b53eeea3afca0a53079f8af17a6dae59eb7)
(k 7 12 0x12912995a0f4f2534721a445475f8459532983894b5e473f2472f272549294645ecd6864a5459f91d186d713253c1caed7cae8d7539db4713261cfc3169229dae67e7e2c59f4f95829dde67d3c5e99f474fe4661c2c6569f1d2989829510a9daa45c982bd978a2b5c88946af0a7779452653ec3182cd2d236e8a2f4a951ae63f15)))))
(br 136
(br 147
(br 103
(k 7 11 0x275372045a89d95a2cb496a48bbc94a6e9f2529bc84958877792b4591f4f895b6cb4bbc4e66e9f26f2134ecc2b42ea6d424ad224acbd4cbb49c8b0d0eba3bc77a6e5ead569a488f3be7e3bc9f9a8ad4a477d86438716a9c89d2d539958ef1654ecacbdae89bad69319)
(br 71
(k 6 9 0x13719b1f1761f56a5a491ac89d18ab5a58b951bbc568b5708ef5c82ebbc8b1769f50c8420ecd5d8a527d3a1df4b28c55c854ed10f23b54634642bd)
(br 87
(k 6 9 0x4acd70ab2ea469c8a52ad6aef16f4ce560ae9ba1a3edb0bb36a429a93f47e522ed2955a7c62972bd)
(k 8 12 0x4ac99a349bac4a5272ab14ed711a4e906b714a7692b8a9769725a8a929908911dd21d391b0b98aa5231c88a351e4628c55bb4619571513a55d1c58b5c8a94a52556a75a8acb1458a42a79cbbc4582e9ddde1ac831da14d3a5da2c4aeca70a72775b8d12a7213bd2e139bca6e4eb6c51b444ebbc949779b861a9c854f1f1624a5150b555bbd0e2c49b6b8ed455470bebb17a32e425ac7d6e4a51f1292e89d70997212452f3f1628f8b52154e2c4bb1da62a9d331171f2b9150a7959de2447b8fd4c25aa7768b54863e4766737409171359ba62a713652bbc588f71f9486b8c57795c90a2f332ec2850e90a9c688b15da7e948bb4a6a71f558770c595a871710e52bbc4c92bac8833c8836da4214dd2a719a3c92b748711dc6620db61f47751c7d3a9f))))
(br 141
(k 8 13 0x8754c21e564e52da9b5c4f54e4f5af3b2623b6775f153579216797763c51957536b8b9cec67ddc436eed74b93b27698b6c98b4475c849da754e2bee11b7313773b5bc7c8f93361c90ddd2e4ad0e1630d16aef16a90af5ae43470a631f5bcfc27a755f8db2d52d6787729d6e21b6d6692116aef16262af5ae1764eaddc24e5494b66212fd3146538ec5a9c3739dcdc5a9373ac8fb849fced7a2771f68d1c539ae17f817084d98a53b5eee35d392922ed7ecdb693974494ad29d2734d26676cde6317)
(br 153
(br 163
(k 5 8 0x35d3716acf1869f8cd5f95f256af4fcbf3bc5c479319b921a988ace572bd15f5b97e47a7ed1)
(br 159
(k 7 11 0x21a95afc95b3c257775f97f67a5c5cad23acdb2879721aa1ddd7e4ad9eb717212eb12426d18a81869292ac4ae52b14f9495eb5c8696932efe8f93d57c86da6871719a45cbb4f8c52a2b16b85f4acc31c298a6d7e56d2b0bebb5b96323a98a6d9f372fab4953504d1ac84dc5cbee3cadadec707)
(br 155
(k 7 14 0x1532e45393ee119b3109f668ab988a77095325e2c4f92e25d7513eb5295c2565722ee624e44f91d3ad944fb14a899aa51b91f33c977719a8392154d175b94967d8c19b4d4fa0e2051d273315f890b3496cc59e9b17e5ba424362e13abf688bf5e8cf47ca3122bf4fb0c4d8b5485025bd7a19b754853ed7)
(k 8 11 0x15f0d13e57d4c4e61a558db345725055fa9adc518f25290d5c84d29556484a5a9b5c30b772dcd7869354aede27cd7a9a5c86977a98ab2ef53b48c14e49d8c96f91a9c619c247ea62471f2a667dfcee0feeb35ce119b6314b5f99e5663e33cd7bfc85022930d2e4ab2b28f18b535e8a719a61afc61a3e8f68c1c2dc86a9e566b969526fe16ea6dbcb4d8cbdd4e3e2ac56656a1a5cc793aa71aeb1adebe2c44da62db22a2c4bb5592b4e9dc58af55e0e353297292426bae498aa69d5f8bf19ab092ba9a04cfa425fca466a42ab19a90931588cd5fa753f17))))
(br 138
(k 8 13 0x485352f430d6377858dbc4ce1d5f6d97b432b2a096a30d597784cb85b62d57b3f14e4757e679211fccf4097a564a99566b94952eb36f1ae98d7dde2b25abbcbda3892decbbab3211022e63a576b29dad67f2b2c65e8dbafa822f521c58ef2c6a0ae5564eca71724bbbc4b91e9f2f6de58d73187690ed5e6ee83a8f5513e6dd06a71f09f508ef52ca5a7e5fa044e6863369658e7e9f9489b10f7b13240ad48fbac57879499362c4a74bc857226ca72f65abbc5ca96770a7399c25aa04beac252e529f4e9491594c5de5ad5f471df4b4fd564fd2b2fc5dc7c4e9722e662ef12e188c3334eb399312e9c25aa04526de8fa7c558e2b1af6a71723a6b8385974b172a4d7d6350e2e28c9eaac4791753dbe3e2828bdec7789f6bad477c867e0bf8ba04518c16bbbc5caf68f23)
(br 144
(k 8 14 0x15356c5ad449aca4aa959a898529e7a4fe5230d9f3714a5a93fad8bba88ef57e7a67d0c54dc23aeee4b54db18c3556b34727a9499e2e5de3b52916acf9f959252b117270a745fa9cadb3e6e5ecbda9470d54a599eb5a3cac70972ae8b1284ab2b3371d2acd4c5899e1a53ab9929295b4ccae45053f373029dac7539a89f2a6e12529b97ba9cec539af6319b595a868a730d1735316a2de1a1871635ea7730f24eda4ba93f37529391725dd6563176b1ca4566b6b1cdcbdac753aac7c70a3a50eb23bd3727b47ca93938559c29594e4c0aba9cad6ea35c9ecdd3f1aeacd1eaa22cd13bd3f253472eaaacdd4b2314da19639ba923ac609af775b67a4f4eb302d77689bd0c9b957632eaaad4e3e2e58b14b9294baad6462e3e77d8e8f17)
(k 8 12 0x4f44fabf171629485eb5c22a9e3e29b5f2534b54e2e47e8f3909d958bf45ced24e5235ca8a530748ca4c5d6215e4fc344f95f2913ab98fcfc539aeaf953a397719f614367e3bc9f1de54732566cabfdbc67d2c6299f3f9b90d1df471596199b372f67588b669af430bb17ac54a6b235d614a6c73f838d123aef51c679de6bcfe46565311822fd3a3ad56384d79bcf42d66e409315594b4ebb4778bf2bea7470d79f85fcdd3e77ca62f2d))))))
(br 131
(br 138
(br 112
(k 7 11 0x49ac48d0929d26aa123e9987f47ca3abe2e770a75c96a23c95d9526286b723e3edb28eb9853abd965153910a50d6444d063ea927e45d425a5512a3592b3195563e8104ed952610a9d23cab5782d956b7334758f8b72ad9626a9ed848b8999ad653950a54a0a7223d1912647d645091f39c7844a5c8c9fc3aa1aaf16a8f9089325f0d136d50ea810f66da3ec6bd)
(br 140
(k 6 10 0xb1434a1a9ebd1333b8eb6d9df4124a4868aa795e57549619af471476d9497794954ca4524bd5c95e565866bcd490aca2828f43543a48db2be3e26460b0d7b53)
(br 148
(k 7 11 0x49ac45891aa115e2d6af24d62264a7508a4cac2e9275b318af2b290a84b2ef0b93ad26968b950692db23a6b9d621493a49611df691218bdcc8bd25422748ba84c12c65a810eb4997d51d5524b73578cd2fd9649541a48af2dcb0b365aa9)
(k 8 13 0x525512936525a336931d132409824752750aa335186999558b8c32854f8e8a16a9611dea1545322dc4c90ea15466b592fa2e5d6938cba294b30c50996a7152b58e8aab0ca2c5caaccca3a8b2522f1d0c35098254b56b23ac5cdf4a4c7430d425857254983595e8b52bc28d024995e5eae48fb04bca4eaca848f942a99ac8436e3e33d7a64e9221a8923eb93266ad256219e6592475ab32528ab75494516ed71564cc746da92b92928fb0d834110e2a250cd5de505b65cd521438f162509c451d8d7a2ac8d2a6b2ac5d254c8ed6454d0450cd41e5722e4af54af6421ccdb1deab0be66d158339))))
(br 144
(br 142
(k 6 10 0x16b3f1429f95e514b55d8a510657ad5264bcaf53ca42f4cb28b49589495d9492bd4f3d1292d54958896d2d4e4bca2d24795dd442bd6a285862a3494b54ecf)
(k 8 14 0x50543286b1d34aca9a565455d8cd5159f5b1aa256822bcd7a6ccca6b0a152d75a8cd2bcd7aa8c36aca4949aa356b25769b5128e3054e434ee2ab475e85fac499a74a3a7aa76588b2ac558cb4b8a947a24529562dcab4b9fc1dcab1fd6e56d85544814b91e9d1529393554ee654cd5236aa4f535b4a9e3e435291524ac7c5291f4aa744aa9d5e1359fca4aa94f4714ea4cf49f97b331aa4d72654a722dcb1a2d2f1f49b849789fdcd4229c93186cfa497d1775512aaae0494dcd49578db28a81142d59696d49c9aad457dc213b4140d145b91a950be50b5454eba49cd54d6bea58fba4a0aa64b6b258d3311655d4e3e3854d5648f96345a388fe4cbaa6aa2df4709d67531ea9add25ad88f47ca9ba4c11538fae48fac67a2c5452e696ab2a50935c90d60b56a319))
(br 147
(k 6 7 0xef304a4b84508b929e3ed128236d524b5de2845aa9da32925a9e8bb29e3e5244da92db94ba4c78db3bcbdae94323c67c8e922bcbd1456dc7ea719)
(k 8 13 0xc5286536722fe7f1f23e56d4315e30d7f3f86ca48fc94336523454118254ca68a47c9325257a9e7222c4994ed1a8c748ba3e126c5a591f24d3d9cc6430ccd8b8b1354a0b0435d8222ca5588b154ca494b461a2dc50b3c45b145898aa8b042ddb6315de3145b984cf28d53291621268794b463a544b11293a92933d165baa31d0a7a7a969790da1bacb190d47eb65168ea1b0c54b5cb091758abe332d16e618cd2a2b10cf66aa6524a4cd1654ed85412468fd45c22d35119a96ca45bd05a22e45bb06722d2a8d3475a9f352caa48af5bd049690277ca5d22a458b4486976575492f71e632925e49d9a88f68dec5e9c253e6a77296272e13a94b564b7ac65f292ac9d7524befa2bca55bc5c57a922bb5b8f8b15ed4ca492dac8bda7bbe3333))))
(br 139
(br 150
(k 6 11 0x4bd41524a0a92e92a71932e5d89f9fb042c53ed11595a5c22c66258d83153142c6322dd5238541748c128693331ae35f565ed6bca854d64b0a956b1d6b7a9860b36d329)
(k 8 14 0x4a49f1aeb98b1768af27e533912647d3e5b95f3f14e565da62d148ca8a536d2535559c875172cd13ab72324d6831f119ae91f4b92b98a4eca4a43fce454d951f508a92e45ca62cd5793930457add7a16e579c4bfe3c4d97f3728227e52256629d25274d3596304e11d4a5df498a84cb9294d9295fb3693331422a7295885fb8529548bf53d822a4eb7493f52d452e74f14f74982255c2452e62ee9e5bc79311db3915e98ca4988a994f442e6538f3894f1766de8c559762ec478b1de8f9ac989976b9315969e9b09f4d8a15389b57d0c949bfbd9293056ab4dcec62d24beb2e1162508af4989f65ca42c58341172548c1b9cc53b1517ac793a4c4a6a62af2d74999939769695244ed04a4ba6cb1b))
(br 155
(k 8 14 0x2dc76afd231b622d4e9ca7f1f2769493ba899e2853b2772956e5e33d292ef5156e4656c9ddccbb93bb9941ade1c948d13849dae6b222d4b632b66bbad3f8fc844f9da529ae2756e6793913fbfd046d9a34d2fea6d4e3e224949d2cf1c294acab72731f5088eda4a8a8719262a0ce57a27cb19694dafc4e8966badd96352206a6bf28a66bbcb5b5c9899acfa4ccc5b99e262ef2fc90b3cb75e93f3bc3a6a33528a6bd363e47c53eec7799f739d9a75451f2bea717290b3e924e4a723a98b3c98add431b2660dd4bdb933cfa7e5467629435ed733948c33ad2b46e6a5bc52aecc51de6bca4a2b3e5f2d)
(br 91
(k 8 11 0x13550539282ade4c9da566d8c3a9dbca9ab64b95b4a4b9d4cb9abf3bbdc8470941ac97b5be8b2d2565054d2837770953534adb5e8a35d7730e3a0b75b32e77332425054d708a9ddd5fa28bca0d739dc6c5953b999339194d52e36504b4ccc566a651cb45fa7266c6e3e2e45c963331631b1632d67d3c948b1484cbcec70cb6663b6364cd299186d2524b4a64b4db3346c8aa53235f94128aaaad3210894ac74d36833328290a72b4c6c5a5c25de8a56eb32d8f91d14a98ac490ae59f3f)
(br 75
(k 8 16 0x90d7c6b8a0e5ebf331966ba4aa28af32ef235eb65565213eaf196a7233770d64db5e6624ca93bc95a76cf1965388f29e4299abc4994e9ab5e2a56d2b2fca7266d78dcbc5f9294ec22e7694d641ce76a5908af9dd2b8a9454ee3612a6ab1e3adda506b2515264bd3b52c8468a33330e19d9a1566831519e4994b1bbb84f9df3b13f4309f9d97ba0c5495c6c4f9da4ad2652ccf2e2045c98fcb8dc769e4306835523638642a54a5af1f2b694a5615ccf2e777186d78f84dbbc95a3f772529593e97b5e66504c351457daf3313394caca9a6b1f8a898bbcbf33c4de1ca8a3f771da58b5e373f)
(br 83
(k 8 13 0x474cbceca4c6d232a296921276364ed3599d7c91a764752923b979984f93b334acbbc6dae162bbccc5cc6d9f4f252708e160885689254a48aa373b0c9334e52d0e18aa5a30e7245c793b90899b85354a53a625392722fcdb9d93964c8b792765fe67631c294a74998ed9da5321bb8450e19d8e19ac549cc6cbf95e515598ca5321c3919146452776327495a53216bc7ca2a7247e36304cb8a9453465a35caf272778ef2bf2ebbccca28a56b95f2dc78e126cd713b6bccca295e286ee6bcb6c628a9de7c9d997871967f22a9c97654abe4247c70a378723e8ddbca29fc46abd3b2f)
(k 8 14 0x2d7332a253e46ef126619214cd5948d5e2667d30c90b453e0fa4ed0440ccc4eb44c35fc7c5063e47e7e5051b1d333a7b3c15c9327e660964dccebe4ac4e6564854db9a475f2aa50529959414a6e75b29a99d8c8ca524e51b5f9394cdd2669514e555ba84fa0493296433b1d229636152ed2964296d4e3e2f52d2b7bf32eadd7c589829f25a5372f771521dd262fe6a528eb4b71f1f1d2187b21dbbf0f96b3b4a624cdb2b2424e8b1df8ab26f1e2bc9b30eef1b1d265dc227d8224e5224d73239f877903154b47693b8aa5b2b2729f93b5062a96c7cc78e9bbc6ca98b1304e14f8b2cc539af975536ef33a797b1364999c49e7c49a6b6f0da5aabc5ccfc29961ad99623d56525373315e4651e4cd371b0b52944fdb89f24f3e2f4939f92524d5f2126a49cb65ed7))))))))))
(br 102
(br 130
(br 141
(k 8 14 0xc333142959f4b1c942e451ce5498889b908b76082de233913749324da182b9524c940c34588cf5c982649252a3370e24696f1f908af49c9c93594b3c648c594a931f95a2c559216792e26b1f49d5e30511222995bb6c9ca9e4e6824a521928a4cdc88b5c8fadcaf458bf61acc73a3e5545f9f48fa2caac96422c48923e92de457b044863f29a08bf0adb6c84c9a48e72dcbf2be72a90ab3b91e4dca0a422ce531f23e8f5b93f1518fa52892ec8fc2d7ed1)
(br 138
(k 8 13 0x33cbf11f908cf95907a48ab9faa4a1a3e565079f8afa48a7c1d1f9a8b733eaf95a7c578932dd52112af47d82ef1de1fe4e47d6edb077ab6521e66288975a48b927e4a55ea9a098498931388b713f5c92150a7e2250c77a86af9c828e6ab92c4ef172b30879caa69e23e98ae488ac438a529caa6827d2b2588a1608891299a90788a853e2bc9759b0c52622196c117e5bc466a28d3926ac17789fd0552444ef0ab88c7db699)
(br 147
(br 104
(k 7 9 0x5055315265cdc54aa34516650d966dca45c94626ab794a2432c9ba52b725240a7cfe0eeb72cd170b0f2948b7545462e494a3cab45825137432a52eb110e4795122250ca4206ae2368223d231f4f8ad1647911a895b840a7ddebb)
(br 84
(k 7 11 0x11f4dc25d3a5555f331969f88957c942763e4ae16589f4568e72bc994cd82588c150ca48f9962755e3150b16f33265824dcef23f3f94d048fa5211f1fa78a795b1f42e8215b21999533be4b310893be522aca5589652bd9f39)
(k 8 14 0x94c4459b046d91ec91329f8cb9894d546224a68247cbc9331113b6d94f77a7f29d6a04a9a562048faa2c1a092b19e9f93f2cae4b2a66c19ce145be3e47ea23bc59582c51deb111e5cb3e72555134dd1f23f3f2cc91ac2ef9490b4a49cc448fae6835d05bcdc9d4495a4d8690b7a0a25162ac9d6188b155bcca4408fa24a8f45a244fa8f395891f4ac88d748f84730d04578c33319e4e88144c945d95e27cb14e9f5722048faba8b112ae9f477b0c77a3f336491f20e95d741c9513da572527247d07298c333179aa95d649339c9f422d1e599294fb0d43211124c84cc7c4cca5393488956445ca5391889d24462a56998884cca5392731107d94907aca7321508572ecab1128115790a759244529272889f48fc94991212b63f412568fccd7335)))
(br 117
(k 7 11 0x26458913293149dc2c90a7e4592b4f92954b9c27c859fa8a27c47cce2230511266a113ecb9093f242b1a48c5486730713f94a164a53313f94cadce6bd1124299e0c61a672b8389cebc9dcac99d049cd5e6eb7085a65824cca94e899a892155c859773b5244ca144f89f5dc467ebf)
(br 87
(k 7 13 0x2ae448cb1f2da32c1c94a8e9fadf2b23e25f573b8cf192ef4b89f0974fd660e4c50747d6e23ca92869f738c91ce64bbc38b3a56aa4c227c2253ea12529cac4c90e22c69a9caa4fb33192999332c69993f064bc8fa5eacaa4ca2b3333d8cf95c9497a563be664ae3e225920e68960844a2c47bbd62c321a559594ee3e4fe569791f1128b30d822db2b13f1f5890d28f2b4bc5b9859dc7d5341)
(br 69
(k 7 10 0x13b4ad232da67c1c9587799f2b2bf0708e5c99298c7d2f5720e41c658f8e741e961af2b13f07186b1a626bc7eaea3151b1937a18b1a39af5b45592f7b2da344ca2e6836f11a4b8c95bd5e3e4ec77d0e1627e46bb20eb693748eae33d6f95859ca483ae4a914a8968844c1c526532b6191f9291f4a6833f)
(br 159
(k 7 12 0xdb26c3e983410939491258b444ec9464962c3112929292fda261855e6e91adccf30c5293a4dafc7397eab999cc5b936558c93e92922455ac5a21729d2de54ac64a2c4b361a5c608ab2757241d422c4c2534fa234a122494ac5a21df572aea4e0c4fab36d619494c53b92860c7c9bae682bb)
(k 8 13 0x41c6d14a6120e5bdbc23e619291f41da22c4a93e91f61a8c97a0e61a5c9b91f41ede4dd075193726eb713f073f89ba0e53162d11f4c34bccc495722e4896890d618b75bc5f96f57156619fc688e72dd7264942a3998b7143251f4c3112d14b9542349b2dd7627c77a6cfe3bcbf23f074b84d0934687342ca4399d44688d3aa25a226c8fa8c94a5c4693e5bccd86c10d15d846986c12c46090799a86524ccb1a488f98642b0492982a4ac456a4aa1448a4c94aba926dccd9351107192a3172bb928b726c54a96a0a4a9725250a8cfa6192530c8fa2261a5c3da836f155b4a53572ae779538f91f928c927cfa61d648fcc486cee669d))))))))
(br 134
(br 141
(br 164
(k 7 13 0x11f2fc63282608e98e95549592ef0bf2bdc6244a15d8af8f8e751562e1176578e1589722fd825bc9388b146491124601d8c719de45223211c6c919f373993f45c8e9c2ef35f2244470e547099365ae849afcd760a6c60a6a2bdc24e63a25592a9)
(br 156
(k 6 9 0x11f2c6b92425c95e544cf3bee2b126671aa31d0935b8cf38d365e4bad7c99aeb511476d62c446b8954cd455b89554b245195e8b8cf2fe8e265ae2e5453256f35)
(br 116
(k 6 9 0x14517e3be66274938f8932bd76324a34749967d048592d4da6b110ef33eae33dae3bc90cfc49cbd2e35ccfa3d8424dc21dcaf3bd3238439cd54b51)
(k 8 14 0x1171116e75b849ab044c56ed1362928a51632518685708e124cb16091d68a2451d4f9689b1aea51aec5a8a3a4de6a26a2ad0b5128b4116f61708429de5f88557d049fc45822c4bf68a64455822dec2496424d565988499c268d045894b3119592a3b21bcaa427582506a25151d908c50ea62d44b6a6f3588849b04e2a15252c4eaa6462937a8aba98c444c623650d26055188a63352229894590c76f2b9262709a22c2e1058a8d1da0b04a8b45124554525a25545a0b84d14c82662ac10b168d449ac44baacaa2cc57212d4ca3b4110252cc5538926a8f87119e7317777575ce4cc731828b348cf25c51a645fb05261b535166a3578ef12657d06c233c8a99ee716e8ba4c77a843be66af98885d9498a54a517e71cd6224954524aa2f2492869a2e2642c9))))
(br 138
(br 100
(k 7 11 0x8f1fc3babc8fa5c5789a2a93a27434a848b25252908712be82612665b8b34b8b75d8b3578bb2dcaf0af988e3a0a52a4a5c8a0e2af30c5c4ccfe2dca95197328254d1d5e1dc9d1b4754ba645251f4b89b23d7641d1f518a12dc509326d2cd5ec3)
(br 88
(k 7 10 0x1312e42a682496421531798e242bd124b52550834c96426266359282b28c3c49413235516e54d964a6c4a919e77d453224caf60ca4779334fe4a45f123bd322eb1798a4235d175c4c4aab41595834915e989334bc4cb06e2304a315eb9a09516447792da9946891de49ae4be9de59a865339)
(k 8 13 0x5b955a0aa43f92ea11564fb04b09429892d1075da42a119592ae4b0a4aa913b999718b986c1948a34a46ba2f4913a58e5227cb760aa417e7d45d82b9a0a048f8d2948a139caf448890abaca4425cafac8af94a864a3bc77a7f2915e5baa4a5afaafde42bdd255ec247d55bada6662bc612b3250775d907519f69e16e4955e89126308b73eaa6823049aa5369166548a157d644e89f54cc460953418bb8424848ce5295c9d42bed24bef24b7122dcaaa8b650f2a10e72dac8b7136b0abe824fc9716ea323eafa8849d848fa475119e3f8e1a1cd4489522bcaba8d65d20db5113a3eaa6522844ed05725e55113e41d47390812e8b72a4fa32d3b290bf3f9462fd2e1fc6957d058299)))
(br 144
(k 8 15 0x2e47d13a8b344578a0ba5594e98950864a24b9284a49425c9175a0e22bc9725a6544ac4a8839aca84a38b12beb2a92e96f58d69313490af588c94ed6561cac94409823a42d1745bdf592274c1708938e83025dacae2b12c6b8b242bd6254b864a1a4beb8460c750a214d115f39584eb5515e4472aaa89d2c4449864a4a41fd12b112e4fa8477b25863a4a90d25b9576b12974992c31629f977254592947c5b957449fc5bd6cab23f2f68a945d869888451568b27ec32e3330fab09d489648e9708e38e86152844b24e12945da171daaa5410a691d6522a24dae4a8a86222aab9284a98e8bb08f94a84a95294915e548a1349c42951325116839479f9473bd5f3958ad42dc8a608cf549722e53908b2e834914b5cad6571588549746088a4ae55c20b72ed3a4508a9564845d644b91f45b8444b254a1170b38c60d463b45)
(br 117
(br 159
(k 8 13 0xc52ac52aec3155624d76772ae30cb317655a762e11c42aae0e10abb73a7c2153e4d869215564a4bb274419370b7389d316ae2a4a525629b9d573b87f10a4d8993baae6e294c30fa85aae8ebf1410ef375f8c32acbb83a3c3a52999929629294b6162e72952c88aae0e4a44dc2c38a532b48dce29655d6cb32534f8b9513a442d04d7cc66eb718a5c85bb066647c409829d13e891529394899167114e4b2cc562d7)
(k 8 15 0x1113a4a3dd4a9a86a3da49ba8f5118a5d90758a164dd478fe4ca7abf7b12b2cc47216775f891ca51f4790b50ca7a2d3f8721665d1e216bf2be9f23e8f0f8d71c2c51c24fc2c4793eb127e7c8f9ce4788f47c9f1b8e735cafa3e50547b4eac62a179f27edc8b88bca4a1c2c9ac7d3e4a51f5fd5c2a5ce27c8f8b8e7448b7498949827f1c2bf2528f628519663bafc73a6e7f1ce4b60e8ba7e1622e839fc3ea2e83a7c94a3d634b1325f87f57e8e4ed11524b2cc69e274ab2a2aac945f93f2b31e2c53ea78b147cb60e2923bafcab9d2b735e6e1fc4ad3a9f2be8f8b84fd4470d245f953418fccc859358f92b48cac9e462a2c5fcb483a5751708e11556b97f41608acb848f9cf51689691525cac663450aa588e723f474591111eb19691f18b1d18b292c5822ec94b9c58b5c4f9cf1f25252cdea339))
(br 87
(k 7 12 0x2532f23f172530725e83d2c41efe3bea622e2236d9f6f20e929861de2ebb28e8b8c9838c35d8d74bd0725317b789945c619336319e95cfc93690ea156224ad23459294c8e1594c49df292635b16298d1e2e31462aca5b26a49a0d5c3273e1c35322e9f12b41778c13a5295246bd44b692abbd068e324ef2549f618b12a663330c9458b1a08c93864a4a4ef4c907618e11b7473bcc34c666a31d22c622b5)
(br 81
(k 8 13 0x1074dc91dec739df691de26dce62e0e3bccf25f0735ef64bd47b48e73a5115ae1c26dce83894b9d6b6f25e778ef5a93741c6bcbc6b93e77a5f8720e859079787f3e1df3741c77adcd7b7d2c39e6e33ce7bd888c1ce725e5bdef0e47d071b668cdc6dadedebb129839ae3a66e444a9222a0b2497a6f2916e67ba73e25f07222d72dca3a9337b7ccc858e118b3741d7e1ddde252bf739114a43bac5ae133110faa9102e96791f2674f165a09299bc4c9ba673b4c56f57)
(k 8 14 0x55afc7094a559b641d869f1de8f09d5588f27d62d709958b3c98a824c4e1b495253e524a5416489d74adc4f923678c56b8ef384e94c5490968a3bc9f48911273295a86ba0e8f1ce6ba7c5bbbe968b19e5f8bf33c83a3f0e224952790733ede3a45f99e2dd1f8713c0f93e505174789f6329e27e2e68dbed22fcbfd3d411114f96f1734445d3e1f4d15f99e62d6e37ab8ef272748893a6ae9f24a13e9b3e996bf17e83a3d220f244b844953a59956c929438ac68a3bcc1adc4a53a41d3652afc4f99f23222949114a549c19b674cdc9496eab99850a73113a56abb)))))))
(br 136
(br 141
(k 8 14 0x38cd72dc8fabcb894a2dd6acf11f9a94a4acb95a91f5ac5055f8fa6f350b734ad48fa6ea545c844ae9e3148fadcaf35d162e4611ae57a2e824dd86172cf12ebf142af5aacc48867a2d9247cc94c8af2b5d22fe920ef1f9c8912733523f5319e6bd256624c9d18ae92ea61e2b491ae2659f39959390c2a4de4649d49d90a5462a6a28e4e4b8712353529e47b15ae49d1f5781ad16b94e48fca48fa6e4d5724567247e52995bb6c35d1e55d5e2bc975f875ade9e53ce9a48972665f96aaf9582557e4bccca7baca795e324b95fd5c4b992919887329ebb25e6f171864a5174b8b123c49c7d6e1cc8faec9d42d7ed1)
(br 138
(br 74
(k 7 13 0x284e93249aa5a8bdbc9f8b78b9b64853a8f23e5f92b578af39c8f28e4bcfede4f4c927f2bbeaac8b8bb8f8691e4c93a53a16a509e46929ee909f60d24519b699408c915ee74fc48aed564cd271b6b9c7ca4c1d1f530d216a795093519ec3262909f4b5748cf23d33611ce83873cd4b324f2b618a1309393e92b4c850aee2ee3)
(br 89
(k 6 9 0xa09c62bd865ac9c5264e6bd3c9296a4b97657cfc578bf2dea71f27e11e9d758bf5d9312e49d578a09c25ad4c4fb8cb6ad25fca52f17)
(br 109
(k 6 8 0x2bc2be562be6327276a18975ac1c4adae25c9983cfc38d76265332d6de5ccaba9c7c5b9764c4ad579434c52f17)
(k 8 14 0x274eb142bb1d6b90bb5093a5cdf457d565d9714856e1fc975fd4c5db8c9f95a47d822fd3a3a4b99291f49682284c1619295a963274becfd2708f5bbacafa7e35dd67310e5f91e5baec26d7623d565b97e978ba042c92e49494957ad3693133cd7b893139ce3409273142d48ba52665b24e57a1e924a5715244d88152652a98e7559fcbea525f4c398aec4cd72a992b5c65247cd755a5c30eae5c6665aabe7e1430747c8f9627d50471b2a2e8e946c9457b0c58942b590883a84b92448fa0e50ce12849199a827d2869f9499389d8fb0ca5a6650e7e67929938798fa645255318b618392d95a3eb59a8a7c1d254c49f983490b9a19399594f276637d292276564d63f6f1d6579865d85b5b89d5fd4cb1b8e2e9f))))
(br 150
(k 8 15 0x27c8f0b113295a7e6eb713a62a6ebf29e2aca54fc1c4c5b6cf25224d296d92ad7074add3a589c7172162c569a98bf16f0bb08b53a45a97f1316b3d94bac6189fa1dce13d372534f5b8ab6b93922ec5156e3478596dec52df2924c989ae585375bc2ce34f9854d490d2c47a533f67a2c22f4f4390714b370bf5f26e68a2f4f5b89bcfd210b69bcd44866eb72529aa42e7133aca7294c5d3e18a998594a53f1722e68c1d1e4a4b54d44ac84b312ad12ae628c94dc5d7e26c4da6b371923cd8450ca59ebb0995b84ae6eb735e9e13ad12cd7e2544a9c72b12b9bcd458c859e164911a3293a4589b642ccf9aa653e34462b6d1ea318a285c62ace32c9174ac32966e22c4b5142a59088b9a467a84c12652a2ec9d38c4a89d4fc1c62cac71d0e6aaf)
(br 144
(br 154
(k 7 13 0x47c4eb0441d3aa115a5a83ede5821f445a345997e9d6887d2d430caa5a9a42296a810af4fa34a550ca44588b17e7f8584acfc83a2caf5d8956791749ba4718db4e951188957087d22ce6c91426883ac7d5622dc7390810e7499544ec9447d26751b6408c6f6274a1204459d4e620c5b6f274a3445a4a6925233caa3aa053e1467d286721a449a056ab9)
(k 8 14 0x22c71d448b9a2326a34d1266d89bdad41458e38b9a33d4748e9921928b3467a176e923ec95846112b649d461b1247e933d1434f6de3a559c58c9718c9b0d351dcaa54a3aa2c293b50f2a64483d858516d948e9b0e569a30d17137caca439a2ec94e67a8ea941d63e588b9b1aa24a5494e450a52e90ea67ae69a4fc50d8caf0d3494e4b1ba467a16b99e86919e49ae63ab52f2d4a9a5854227e4593e9d23eab23e85d4c4ecddd213aa10fa4e877509a6b227ccf24e5daac8fd4c70b8d61a494126e55b6c26d1e7090b39a2c47acd9258d3f062bb38c6491a9d09d3490223c2a5ed41a68b72ad1a7308a4dcfa0b7a6a74d242c9b40847a751a9f2d57325))
(br 117
(k 8 14 0x9aa74a4aac58ae4689531574f9ac2c9aa2f4711fae96a529699aca4a7a5647d662edb7512d242cb93c91f17f2b356bac5cdb356bacd53a4aea227468aea751a26da149516e4fcd583331ce8389f5f8bf479493a48ea6b6923e9ee0551558bf27c4f96f515c93d23c74aac99a7ab9be8615e442a6ac129a5ceba36e6b8113e6dd44ae94a9aa4b699484ec1cd724a85afec217f291cebb1415fc2c8eac6a73f1d220ed12f33536d17998bf1671794868afe162dd264ad652d48ba95634b1564f9654d459d448bb0a2e4ab5aa6b3f5d93f54423ceb75156b5295622e4b723e9eca52739)
(br 142
(k 6 10 0x1871b763166af1c626ec5132928970a4d4af3046dcfede38d37acda47199e2e49928953b783acac8fcfeb37512bd68b39a8b35be93511499b8d15248fcdd5636dc739)
(br 154
(k 8 13 0x62aac4fa752938c0966e22d495589971e1447d3a38d5e1c6993458241d259fdbd172c22f2c542d560fb791a31f2d2c5166cf9b848b15721f457dbd177188b132511727d5bd174edd4a092938f364a45b63e9d29e83aec4eb3ce3b78b924467b24e92fab9ca4fa8bd74649d2a48abca428a0451976b91322e576ab07f3ea753e524e32529d15e5aae5b62825ae145b95e7d59d44b9a0e256c5226bb5589f33c4faed722ac61abdc739)
(k 8 14 0x38cd1166688a25beb28b89d33ce342dd422e566d92b38e2e38c249443fac5a227d3f1c655b6c949c7172525b855b9d165252e47d76d13a89d45c8faf2db176d142d94baaca38ccfa497d988e39ca54aca7e2ce522ae72a511fbc8b1a092ba48b99c8e994ad438eba33d025669261c74ab3754e52a2a28b1727d172b518ac34f9610e93f95d30d22545294e56a9f9f9592bb532a28fcfc94d25662bc612ba25549ba9f4ae93f6285b4292a8b102948c55cad5b65bd7d29329293472dee38b88b2ca79296aca935d13f526cb692c69f937c296b3916f3ca925cdd5a34d169628af588b9679c65755133c3fa164dd624ecad3e173852d2a8a0471d244ced35d6d9691ae67d44a9c2ce3598a4d1c4bb8e2e2654922e5c88b4cac4999694ca75a325))))))))
(br 133
(br 138
(k 8 13 0x27f592d28ecd4b4955276b29922ec92c225aefa892561495dc459aa6b2e125645c9fcac50983354f94f4fd35102c0a843e932934b5de2d525599073bc60cad3520f3f54ca4779ce39cafbbc3bd533f99a4a4b5862ecab1562e6ca9327ecb196a11532d8bcc49897ea195746dde4c4e79a898b9c77cb53ba98cb3bc5fc4c98d3e7f412668b8b1cccb5495ce1f517256d727ae7498a3d8d3f1ae6196a8bd5c5db9d424bd3f26692a7e764cd3f1cc9491a972ed9721)
(br 142
(k 8 13 0x514b328b3520e2ad3e4ed6e214d14ed7f3f18232d53b09c24ac54cfce13449a989baa8ac1a093f9489aaa6d1a8c9cbca624585dd0ec6236a24cd824ad3f16ae75096150c3be8787287631425cd44a2b0430cbba295622cbb5caa73fab89551495ad67649c948bba29c73f65c849b9562acbf2c255a7dd626eb716f1f3bc93a6e6b9569f33d1624289102a92e3291a29951929345772d12e9b9375b9319f925277375f9374c59e2fccf5969f1b)
(k 8 12 0x27cb32ba509668bc9c8fa2e55d671b12b4d517938bb2ce372526a5a8b5aa97d2372523e95d144ad5445aab2923694a7a24caa4acd50214273cd450885abd548fa772513a4dd1444a5592154351a48393ea1156a9a37251568516e65d54aaa551a22c659169d08b408bf55cd4c91968b96a4ee9632eab29528bb3bc295ce7723e26ca32cdde32cb38b91f83a5c8f91f83a1c4aa4a21545494b54094a2ed269f25a719554b6a6558972ee8a12f258dafdc321)))
(br 131
(br 138
(k 8 14 0xb7027d868123444a66c2a8cd4969178e93f275514cd645095e285865856a45ca295325476b252c5cc5cacb0c74ad66b210af8b83053e751728b9868d9a851a66c14c917304aac85633927e495de47db64e5598b8acbbcdb27e6da075a28f614e5594a9612fa1368a92d64a296271ce5522bc2755f611613a53e6dd442bca14c851a7d862a4fa8bd645195f399a8c14fc9992f1f13373d5c55b2c469564e91eaf90b848f942a4a664be4a555594e5490a190a92818b93b12e9945db64e52b243352733314317146994a8acc8447ce460a6b4954b2446921b58c1486b245d6e3a44e932c12425ca866a30c9d93f738ab50a5a9f29250a5b1740933133908c19aabcac9022ee6aa10a140cb41eee6aaa5b497793b32db622e1fe6693b045266651d8c999329d17d3f8cb4bcfcb08c251cfa26cad8b8e1928ad4cabcb0cb55329)
(k 8 13 0x2bc852945bd144d95225c8b5588b2154613e46d548f13f4357b8c4f91e4cd564acdba993fa2873aac4fabdc627c39d4c4ab8c8f515131f1129c877568652d69a2267a38caf2ad379288d22549a2ac46194627e999ac4a9f596ab8d130c55a5caacce3e0d51757a748b8af708b74f44ea8b1f14abb116cfa694512d40aeccf9a8af1772726b2d186778c58ba04618bb2664e225d618a8196a7c779761868933c5b94abb908c57585ba049996a2e52e916fa88a92d4e13067247c9974881116a99489cb8cb7aab51183b9ca5a22fca29571f0db949d2c512968aeca2aa245eb29c929a4ac5d622d4515ea52d468a2e5a8c12867a12ea12beb62e6a2bb16a27c57b0f065bcf6e3116688af3aa8a529294e56ab111650b3e4215627d7667ba46d96154ca42862e4a5865ac8445850a057649cb758b465b1d))
(br 138
(k 8 13 0x28e42b915ec915ea985d909319a9219faa45093f549214f92977877193276d92127254ac49cb84409666db24a3ca48a4a498a52a919270c84c3251ce5b93158a5248428ef29ca52c111a484e1bca722f6db2ab2194aa4486f227e7294ae6822af393a45b9cf29a79f4584a9ce5c24d4a12c4e1909d236d21102a3cd652b50813a49525b71778b325e562be7e12d40ba451956c13266a23c8fb044093f51142949929d15e5fcfe42c315e49caf54860c9d3e25c64aa67e4a48127295958a315ee9096a8d834116f3928e2a54633e4e24d2f297785b8af60d048fce45bca5b699)
(k 8 14 0x9530c608812b44ea16aa1b4835a94b2923e529352948bd56d213f55296522aac113f25bca242758612a89a08bb2762e92b245a97e3be8e2d6524d52524f558faa4ae96a47e4a38d1faa8a99ace440a9aa2935514fe46d45499454e8812955123f5b0fa5ad1d762059e274b724e8db144ba4e2ce3696b3c4d64e2756e2be8ebb9288b8b5296ae972aa44abc30e6aa32aebb23e5bbac1fcbb15fadaa8cb2ce8a294b3ae840a256123f4f2b66b2724a458d759c6c2164224c999a93522ec540cb652e91225a929579172fc74add7647cd726b375195522ea5a4c8bb8c8ba8a5293d5aac4a1a7e2b7578ba6ebb142cf9092f1cf572be5d955a7a7eb719f3719ed70b14a6de33d7e22c994992954a5e362fc5ba4c9f97ec522eb12ec9a9459fc7dd71d)))))))
(br 138
(br 90
(br 136
(br 92
(k 7 12 0xc31264c98c9f92b08ae909777d66921debf27f59ae8e952cda18ae91ae9dafe6a2bcbb1767590a7c4da421c66a28c932648a1324524f4948455907354f8d7314da21d2731b6c3a94e29e364ad5e48d76758ef5189335d2eb311e488db2ec31c6cce36cbf398bf75895a4abf4b8ef24d4681)
(k 8 13 0x8f4cd7e27cb361b8440b0454d7e3be7a911b64a8bb31461c6ea649c48b153a24eef4794f2cd56e919e6189edbd1e17ee1b087322ebf52ce7a98cb3156118662d4cab3486917f5312a8f2add359162488ef12a779a49e9df1d0ca4acf274a46361251b3a43486940a46c230c19b044d92462ba556284a59f475a769130e60d6477c76a7491866286dde43ad644892f61408693145fa3ee123e74a463630c6dde436ef238971b0d64e94e8eb1669122ee1478c516662cfc8f55a648f859c767a9592b4cc77c6ea647cef46c8dd4d1e24434ac4c10da9955ce493897838eb9593f928e1565021866ba4a690c334962509f45fa86586564fe4ae14f9270ada7cac8bc956729))
(br 133
(k 8 15 0x28c48912991dea1d64b91de9fd244f9de3b5663b449d2d55a492730c93aaa9914335acba47797239d32495271df2dac8ef51c5f976a925b592e682e10c14ac509830d409251270d21b3f2fa51cac93cd53e4ace9256e112eb959834a848ea7f41256a4ac4e154ca42e61a41d2b978c1176e1146c32e5de27d1b13e7f1de4fa5ceb6b84bb5cb967c6460a26619c2474e19989f1ce791cf3f2764e73d3b2a75717a35eae938b938487512a63bd53a592b938ef27e66c110e708e9384622fd8221cc321861d26961d2851deaad5c5bb06c63853b99cfc50a52659269d4b8cf25e7795360877d5d3a30ccf9fa5c659593c9073bd822accf9f8b94ed3b333994317e79276a3a4f51107afa8254eab3f19650a75762f439ec6284bda89e45eb046aa754721)
(br 134
(k 8 13 0x4ec61a92ed2e2b093ba8b547598630dda30d324ec716ad644f8c3768c34ccd4489350bf4990751d5f4128672b90d230d422649f204499427d0c33e8b70cd6462a864f9a5621a4d7548a12bc3495f415cca43491232c3eab2d52db390d27158820abc58b0c9b186914c869548b195f4125351132915cc642e4c31af1b39894b2ad713ec33f825e548ca537f11ba7a7753126b9579134ed191af294b8af1267d126b951b0415333399461a492aa52e28cbb1d23ea5e2654cb12858665460b0d134d8d51aa30cd2c1272a4871ac8891c4d2b1276a157853d64a19372912640d057321)
(br 137
(br 144
(k 7 12 0x2844fb04509e48f9429d1965589332ef6a589b2aec73f1ae839cc4f9564a84e9c43ec6489589297484f9d5723bc9f25542af276658e747c659372717b3fbd9731ae6b1ce7b186ab32e9623eaf23e73d5c6b941abcfce62f57347c6d9ae659595ed5ec69728e284b9a89072fcab172979f8e132c932853abb2ae5e91fb193d27a9cd8c6797b513c84d24ca12f5822c4b913eab26d5e2c4b92853aa3)
(k 8 14 0xaf3bc1fea6691466d92a5ea24599533bef21a5122f4cbb0a6477966b910a1368524ca14c89321572165892a69ade44fae477955b18bb43966a9a094155451cb4779724ca8451a4ec249d1f51c5ea5c9393254adc9a8e34d5462f52ee7acb84979274bc57977477789324e46ca3b1966bdae89db6cb31273e8972dd1ea194f59af6a61df4b12f2f1df4f17a57d1e6a1aa709f4a3a6ad7314a7ace57190e19a89fa8e59b84a9a5eed1264ccd6a228e4bbbc97a6aaf13577adc51a6ae7ac89332ce126449942d5b0ba44b8934eeba41c73acea62bcb314f8daa656143272cc96aa66b290afc29763bdb647ccf236a3ae4738e7a7a5ea3a8e6a53d072aeb71de33d7b4717a6086b59b9ea641d2f53e5654cc12aeaf1725bc6ca3aee7f39))
(k 8 13 0x1615e493a3a99146b9127c4a6b492f25c9274fd5236c508af4f9b699296b9a88db146b91aaa9a0b8412ec138449ac5b628cdb12e51b0434a9250ac53e1c27958c93cb425db73f54ca41cea638c8f518959e8a928e5254d3d2528ea8d8236c519269f2a573392a2a3941a4947ae8eba985db6c6095e9f9a8a0d25355487163c5195f535e8709f45ea3ddf19186938992c92d13a51c7c349328524c43cedb64ad3b2529da335d1c2588e2509b46096493d244b9463564f354f8e15855228d192a7615252ae91362aca92863a26dc226e6626c4fa0c58aae4e26ad71ae24dc333398a2ae450c757617a2e6dab1b5cc32ae5eb84509534a582524cb9f93b27172508b9a88a12e6c64a4b960c752e35c5eb851d51855a7c952f55f21)))))
(br 96
(br 136
(br 81
(k 7 11 0x7396e58bbc4ea369524e73acc57af4526624c64e838b98fbb46d8911c257d65392c91b126e33c85bbbc77b6d72262812ccdb949f48d947a4a7a3be0e52d071c657c9e562e5554763e990e63b8ef1750247d7a47d2a2b53ec3)
(br 72
(k 7 12 0xc323ebb11d18731ac8a7bc8bb30e92811de999173bd2e524b3254bd57b8c4096636cca3bcd2204408fa59a48999667249c40cfd3264aac618c329cc69e69221d179c8a7648ef4cc6c263272c9274c93164a7436c9fae9170996dde47792f59409331f4c310e99a491717f7929699d246dce66ab9)
(br 153
(k 7 11 0x1592fcb12b28f8d7a4949564b18ba045795652c795c95ba99178f8a4afd17988c34a4af92eb92ac98a76569f23e83a2e26d0247d431872b45dc64e9498da54ab93247e2e50e7e47e4e58daedb29255ab2bd)
(br 144
(k 6 10 0xab1c64e95650d0794c9c708ab27d8645d274da3a11a9f5caec8393fac8d72e54130cfa7691f2ec77c9d4e385278ba5c8b92747d41718b327e5224d723b556af)
(k 8 13 0x11f45c8b91f4ad179fa5ca9a3a53e52474c3252afa5895a2eafb7871993a9d6471a6471b24a7ca64e23a45e6339166c94a493a66361175591fa9a533f136bb1325654b719493255613e9b94c9ef6252b7abc54ec6bb25698c6f1a7f17a3be4e3bc4da2ebf5d89f2cc49b6cbd578bf0bf171c26bbbc9f192bd1328bb6d2e47c4dc5c4ca2e254edda89536cfa58abc8f95695a164d62e972d95b62c26dbc64a743c93236d931b12e618db9389929d5ee323e1cf4950e4e2bcc39891f7091f8ed4c41d3e52d66385b7293f89f38ca5bbc408ef559c650e527f23b3f1ae5f8bd254e71b13a1e51d5ace7a98ab5e6de1f4bf8d89b2fdc65249f94a5c5f99248d1dac89b30e92414db94aec9357)))))
(br 134
(br 81
(k 7 11 0xd70ee57ceca4cc4499aa525635d15e5ba0e1ec44cedaf4f2ae224936b8bf8388fc4d315b88d57d0457a5e44e3e4ee0eed12d7091f4e62655ce123eb741d5e275729925a2fc8dabc8fae69e47e7624dae51d2f35e62a7113a39ae2be5e5be0e46c55d8e3ec3)
(br 75
(k 7 13 0xb6c1c5bc7c5ebbcd494bbe91f32e76d713e4c5de4ee0e2fc59942af97844d05498fbb49f8ef206522adaa2aca94a666585494a5da1ac9d8d7212fc6bb6c5b95294c4c95a09f42c5ae27c952c60e16e7d355438fb0c5f931778bf2be5e3bdae4ee3ea72668fa5e25f3b5798624d7223e2be5f414a626991c2be8e3a297d1c7412ea5fdce6317)
(br 87
(k 8 13 0x151296b6d3d1329ed722e53cc497a364a6fe4a531ca93158ea78d13624d324bd4e27c7b768b753e2e44cb31df4f113a0a6411c9b97a0eed29e5bc5cb65e446d3c46952ed29e97a647085f98c5ca73fd5ca399f25291bbd1b51e9e26d1717a7d29dae58d862fc9fd1cc39d84dac49511abf98ccc5c9232aeae36e664644ca2f57157330187713e1fd3219bc877162a79f450c5c9cbb42e8ca990eec32d9173b4a75987d388b31dcbd64a449d8fa4c5da4ec499527d3b68251cb76189b2554f21)
(k 8 13 0x17ea71deb71175fa7c98a445ba629b1de45ca75fae48bb0ca5aaaa78bf33965526de5f46d9f4a7abb5c8f9de4f94f5ba621248fadc5fc5c4996e7d29dae5251f619fc4f9215b93b2ad7e0ee6591f7793e47d6ee117e8fc4c26c9317ab73e94b8bb5c8fa2e5bb0cff3f27e2aca9a0877a78ab26e6624dda1262e26c5ea3e509fca0a664cd862c62e777795717283bb490b0d174f91f61c99aad235b88ca048faac8fc8d4ebb22e136bf22e8fadcd7ab8b7126bfa28ab48897a8e8bafca72dd7645c9b151abafc1dd3661b5c6ba9c6ba2661adcff1b))))
(br 133
(k 8 15 0xa7146e71ae9fd246194135e9273a5b171464cdc2989ae2ed0a39e92384a396851b84619af492672d31933262a3264538e15050b57187492844c5472d2cbbca499639e5625ca35f8cb2dc9d996bf9f93f32d2b978a0a62e7284a0d24989af2d77aa49f92732e8a10aef4beae4fcef2fd225ec9129f27338a149ccb22e93d24fe2fce75d92739d46b30c639e56598792c62e25cb79f899aa49912e4c4fa4cc64a0d25de25cd7132a797af47783ca6e2e0bd4bcf45da3b5328c5ec9d4e1fc5267f3d17727234a3618e317a5bd4c71c9c5e926a3234fa17e77d0470c6532951ce106c31ce476aed72fea991a7f998a12fc5fa2f5313ab91266185f8b9328d4b9292744e9877f54c9dae4989868d5d8ab4ac83a6239cab959fcafaec839ae9793873a65469f)
(br 130
(k 8 13 0xa11274fca4d546c65aac3bd3e55d7eb91de5fa44939de9b20e5b8bf146b711a975c8b73bc65c9d0e36d2244d274d849d3e54ca455e6ab913e98aad1b57bb45490e49c2be4f535986bd5c48a8443abdde4657a32c4b946d72665dae45da6c215aaaf9084fae4912bc4fa52d79aa9c4495e1572157433889accd4ee244a31129d146a12c89746c90abd665c46ac84b891f90bb44a642b72b2659311a6764a53150cd53e0ba9ac64b5ce4448e7595e8b72d6a1933a29cc8ca748cc6d2ac31463beba2dd5249cef9a893409275b493937450e759a446da6ab98c93b5151d173a15449a97b619c82e63edb16634bbc838b32e63f3f0af5c979a2cd68299)
(br 131
(br 81
(k 6 11 0x276e12f45792a385525ed3c3baa644d277787f6dd044092a5eccc47c93548934f97aed15e50855bbe6a5489f9593b24db626d7a991ce4ec9b548e74a97aa715357cabaadde4a8972ad3e2bd7ac3)
(br 87
(k 7 11 0x1494ac8ba961daab9fe7c61a2e45dde4a97a45ce32f46e2ac992a6e33fd5c2dd3b5488d264b17785c9e53e38cab5e96b38d2b3313e1e57a4aa445f9565c9ae938b98b85e92b4145cfa254733544f942ab6194b2f54f21)
(br 75
(k 8 13 0x385492524a63a899ae7f16e26cb98b8ab25587210aba09414a5da47e2e44d3227d87451863ea445b9964edda4d5322dcb98b8ef53d2c30e7e2f4c3a09538f93f36e3a47521959592e474c766a2aca91869f9489f9dd5c9f917b18a727e8a9d8c389876a7d7222f210fb418eaec5596e2acb70bb5596f41256ed3e8810ee55a7d8647cef538a92f4914cc9c399962de8ab1936524bd2549f618795c92f1869f9389f1f5ae4fe7733)
(k 7 12 0x16e4517a47513558955b9f4a9a3aed16e558cb89a642dd3be18a730dce4be9626cd70b6b91c33b5f89f558cb27cab156bf17ab2adc5ea2e3eb5cff3314e23e9f558cb11c4c94e8310e4f94e5baacff2728e9989fab89b9f84f96ec647d434cc4f9573fa28bd9d8470fa48aae4e5043f90e5f9f42853ec38994110e4dc5c4fbb48f8a14fb0c90a9e3a18676a7ca723e47d56870db49afd72bb))))
(br 76
(k 7 12 0x3bcb585ba0a5216e323bcaf938b72be363bd6124e97d0477ca495c652f5728e4b8e7938cbbd91b12e57986ef2b29ccac4bd1ba0a529cb6c9caf6ae7f17e738e78d88fafd2f4513eb08ef2be82166722bcbd8ca4440a6a54966958738b79cbbc57cd52bce8ad8d6ef4d52b96935508a0b8d7aa3)
(br 97
(k 6 10 0x2bc28e4228d3f9a9dcab942225465903ba8dde810fe32d2e57acc28cafac8af8c8af28e72bd0fe25e8a50497719194e6362dd3a951de579576b91f2ec51abe4e2ed6e9f)
(k 8 15 0x26c8710a971662ae3e9f2a64392e28e8e4c5478fa5e2532128e4eaf15e28d1f1273fab8ef145abcfd1f4b91fa3afc25eae9f89746e3e47cbd93adcaba6a91a8e4a4a3a8dae61c98a535735d475f8bd4ec8d2c56e1cc8ca5297147a5a8dce39c2b9537391b50d6eef0af3bca3ab8db54e371f2e25ee6a55c976dcbc2a7578f897979574b5de46d5373d7c2adde6daa64c4a9a8ec612957bbd53a5a37472ae5e9ae16697156a37391f2f56e1372124455a8d5f2716e5f8b711a96bbcbd44a721248da5ab711f5bb8c8dced522ec54abd733fa087f284aba8e2f4a98fa5e25e4eaf13f27e6721eae2a51f4b8afa3afcab8a98f91f93addda55c43857aba8eef1594aeaea3afc8fa5a55e4eb71224a4b7cd494d755351b9e9e7d))))))))
(br 93
(br 139
(k 8 12 0x4bc5e8795093b5917a4ea246a8815f8bf94aa45f9314d9313855e2bd86c913a13b314d9222b2e1579d661ac45892e10a754957eb918a62c5c9de9b5f8bf4f69e4fd4f6595f2fc9ecfe870b17225d622e6722ae57ae43c93ab123a65a86422ac47d49acae452539ac88fb1b0d4f64c1cac98a5653a30ce71869509b25d87212b29ccf542275271b63729ea730d924f52115eab13e972b699afd721967915f3d17253afc71972db488bf2beab26261ca4a7c6c619315fd4d6311)
(br 97
(k 8 17 0x10c97a3e679e489a744b9422856e7399f3f22222242a8c9b5c8ab47c8fa5f050ab9fac68e8ab93c1c11c8a156409dcb64d6431308e55c2d4249c88b36514b543568b92444698c469566d0b64446254cba44a056223ca1af631384889cc894ebbc3a56247e228c8509e450cfc1cd42af1429d9087944483b2444dd227642a19aa54445721c7434e5335093a4444a6a216cf22ad5ea1276422fee94844b9d3112bcb733cb992f1f9f882a2614ca388ae428e229d102c512e4a9112a8e3444f241d22a19aa7c93a260f32150889aac8cd15620f3592e64bd2483ce622bd28667857e1cab2aaadb9c8393e9797897c1c9692d42d07b1a66ef2e6cfa387f169b1a67b730eef2c7531729f8f99b227731deab1d267a3e972b290b9e7f0d)
(br 83
(k 7 11 0x13109d9895757a3b1f2632f262486864863e77c9c5c8e94a4c9408a932522508b9286430726a6d91b738bf7793362cc5aacb58bd99d4d1b8f9211b75f17a9748c6daae4f1128e2e60e54cab93a5e2f44e922c577c2c4f91b4cdde3acaf8384eb9c8ca4490a76b917e9b11a738e14ba46af978c39236d98a99b8470aaa38646b91aa46abe3f0d)
(br 62
(br 136
(k 6 9 0x1e493a421a58ae923ea4a7232d3a36d3962a4485a427783bc7c55c1db627cab6289312e9f2cd9eb90b97789d659215ea845ca0e1a4da2e53a2e539488ef2f43bb6cf2b1)
(k 8 16 0x1193a490a62a928474bac589529112f98a6c2fe66162bf342c5b9e5e495338fb847089ca3ebf1aaaf142cfab9573bc8fabc50b3e8e354cf4bae4172db54c709733f5f85cd063e2fc3b973412535d2b34f779534fc36e3f57438c52831f246cf5b91f1deb91daa14b94f47c6d9522a5399fafca9adcaeaa69fb3cc6a42506ae575219fbbe8e4d44657aef31a3b642af1425c8db94a32cf26a5e956b793c4c979423a64e2dc9aa42b9242b1a08a12425097285232a1ce4d526233d52e99991915277ba6bb052426292a2049d96f4117b215490d1966dca46aa4b21588a957458c344990b292a2e90ef5fce46aa83215c85c96d2150c1c628bf708bd1aa929b465a7473a4439e4a795888733c8ea62709248399f3b20f252dd524a444e52cf50854a92bf1029ab3d730b))
(br 146
(k 8 13 0x13f58ceb1df3327f1b1725589fdce8e738e13bd2f2f242484cf0e19fafcefa389fd7d6e33c9f122bd4bc4c93a8e2c5df0b24248491549425253b5cc1c599de47d7a3adb7111215795f3bcab5b8bd2e4a14b93f2f4efa3858b84325c2a123e5f8cfa3870cbd2eb98689dac44d95ea9242a113b6da1ab9838e117f2127ca92f4b33be163a4c917ae11b69f966b988914979de4fd0e4fccf226efa38ef5b8db136bd1b71142e4e4345cd2488cfe0eed)
(k 8 13 0x4ecb7284eb09f5f95777ae44ba6c3a6c66493a911362fddf0b17e47db65e97f50c5fc7d3f111213bd5e38d224d93f2a5730713e5b849a6b573523aa77475f8b94bce94b92f55c34a7a2625b1342c89a166717ab717a9715e2fe6747778af21c57a5c43d1ca18872de26cf12189a66ef9f91309b48e1aaf3bc4d97e6715e33d1c8710e4989b678a17791326b0d57a5e5e14254c4c2f4a989abc89a32b71492859e4457aef938b9266bf2c277d2499a5e9dc344f95250cd455af44bd3b5c9525888f25d22db0c95c927439335791148cfe0eed))))))
(br 84
(k 8 15 0x14e8fcec83a2eb720e4845f9975970ac298c946b996a110dbe8bd4c64a45d0721ae75b8b94a5439901dbe8bf2b298c367617f0d1ae8f5b8bd196b0b84814c64a2f4b950dd4589ce658c932c3a39d6e9da4a5084868393196b728490c9626484abcd6164852f0fae78293b1ce8fafc45ecacb3161a9d25e5095318aa10ba64c94a4cec65ade0e277072432f8287d45c70a42292c22fdc2a091f90d1c5f97a5ba5c89cc61aaf0fe5fa0a15f93494a12de2645cbf47e1b1b)
(br 72
(k 8 11 0xb91114eb0c4c53a2fca730d73352226489d2b51b95a54989c2888bf444e22fe164cca9956613b49964af489888d3c95cbdae22289d4dce54c6591ea7939494d63eb315e324bd11a38ae63e938af828d73b47d266262645f4ec47d726498b5183b6c649325e84fa75862acb91965f4944aa860e27d0735c64a374f85c5cbc85b266b274859ba48bcc5624d42fcb6389673911e8bcc5721329d132c51ae42ae6330d)
(br 81
(k 7 11 0x12b4151315e5fd1c4f8bf52e574f0bd858bf89a46e72a654cbd898c525a9521abd36e8e18b0d36cbd9d886afc5ea7e57071ae35d073f8b7a78b92f53e35d1f27242958c94d47395ebd89a1627c5caf60f2f1926189f0ab355c98b5be0e4d4afc86262e4713a458c861b1f)
(br 75
(k 8 16 0x1dac917e4fa3eb90c383a0a54e22b12a66197247a1aa11075f907979174363e45d1e354b91731f23c5c8b997a3e2e51e5517285ba99c618b730cfe25517978cb2dd3e2cd0d18717478c34363e1b64ac445ca14cb35c42cbc9dc7d7e9d1861db476b8bd222bf24e9f23e0e27cc3738bd3262e242bd979a9445134363e434811966ba7c5eafc5fcbc73a2e8f1722ce1b1fc385ed4c58a3c8f93e59ae46da0ad51aa508d758c36ea27cbf17e4453e4acac64967351971736c5bc353a790cb5f92b32d3e29ccb9392b13f271135fd1dae4ac9f23dce2f5071dad7132e797886cacb317a61a7e3f51266a394716ebd2669f1425591e95839134adce4d50728313978bd13b86acc5ea7d2b8f8bd13b2b47c478934f92b0713a5c9630d8babc8b89ec5caf97f2b47e2239e0a54d2b898b147e1b1b)
(k 8 14 0x2fc42d6e314b740c5c648889629dc1c83d1c469631f23f2f5fb6c49a3e2e56e1c2b722290ac5962648d14388a632b223212224ccd57e22335172aacaca5c5d869f0fa8894e27d19619b64466a3244fc462e162cb1dac923e4fb0c8fafe42950b173a3e3153585850c9ce78292b2fca7a568fb2e22b311a2529aa7d722c51f5f8a723cb917f19628b7464e928483a2eb1658e745c951ceb161c344e94b658b3296cb2f6b6252cba793326b4f51c5cd5dae738db17a9aae4ab1671b8f8a739c95a6b2f829732ac61a0c20d7255af46597a285869f135709564851e958391f1b636d7258d049597b251b695a6626112bd2744298a953a474a64a3921838bf4863e4c62eb922e24c8a45cc32d951388cb30e4211b8f22e5b17a710e3213093345cdb1c2bd27cf21c5314eac46299631495838c3739478fa861aaf))))))))
(br 141
(br 96
(br 130
(k 7 12 0x9513a62a2c5187f4ba6495842cbc45a574f6b89ab0cd78fa9c29eba47e4230c45a9e6a1dda230cafa9e5630e7ee71a253893a771f53cb4a4299cfd722e79b2a44ba4cadd7c55561a0a533f26f4fa293f4de3ab726a8c8db2ce5239c5ba9b1f35c6bace824662247c8fcfca0cd499c36a235e722ccd790abc9b91d54d2b5383d216850d2a91529721a54ce5321528e9cc9126da2bf)
(br 133
(k 8 13 0xab1c29b936ef1de51a1ca2a62519563849b5d8ab73898bbc4dcde2e972be3a69e53e5e1a29ea5eb38f92d26c73ae5dea72a61cf577788b54e3e5754ba7a5e20c8b61843a3ea7a2c9ea967f5991920d36119446ae5ae6eef1aa908fa54c7c94cbd2ed711926c86ae5de484872e63e435379f91123aa2d2e9eb71a24a8d14284f54875d7473a234b1c25263a8510aa93f89b93ca95188e9fc9321c98a6d764850d1668524d6510e9fc7c77a7e8ecec4ac452ebf)
(br 136
(br 98
(k 7 11 0x2558d149c69b4c6932911553698524cbfe1899c6a8c9a955368bf5992ab512b3313f13abf6d937132d7868a0ae52914699778a323ab729caf59d444c9ce23a4cc4cdbc28db1df1352ede498a329d7f6912a22ed21cc77a8d3235e324d6532d)
(br 178
(k 6 9 0x4f54b0776b8aec7c6bcdd6e4dd3f5fb6ca5a7a2fd376dc5c6d9ae35cbf329319ac342fe628e8914f435cc6ba3265a45e7295)
(br 170
(k 7 14 0x89de54926ab6ca48fa7a26cbf2d5231df4f948d8cc5924d53dbc9274c6935d09b6493d4c94f94cb449d13ca94913269b68619da7326a5d53e628eda477a925247197f95163a93e87398749b6a3a22cef2d476c3486c8c86d3d735124e869210b3a93e92739cd70fabfb69b55f66244ceb132a32d57339)
(k 8 12 0x574d74743e9c61e5da47e53131de6b96e4352edb2a2c88d74dce6476724de9f3d14e44d4fae89329e1a96a3abf292bea5a52493c66ba27f79526a25050d5745ba9ca0a4cbc972edc290d35c8faa2ef27ab32f4d1da870aba5ccf50d2925cd3493c774ab52ba71a662ed471c2e34cf6a2d4994cc2d63e695c6999d6f21193996b5d9e9795b452ce65ad749fada2e9c3694b48fce6521f4911de5faec5194247532e327e73a4c939868ea9ea210eef22e9723259972b712ea70eb39afd3b3515d8f9c65b68e65666524c91328cd74b696b392db2d9e88cd75394b4616ba96de4d2891386ba2de5bb53a8c92648ead5624349ecd473c653a95))))
(br 134
(br 95
(k 7 11 0x8ba6a5f15e492dc579af3b0779b8e1324925155d9d95753d534d53b5bc7c9ba2e26517628492de3f652262c4bb25b651af492f869384af249134e54f5b8a325e7747132274998996548a3a4cd5ee30b13563e156bb5754b26b3914e973b8e112e5dd051d428b30eeb92ae245134ba8f3f499351798fd1d5f51)
(k 8 12 0x1372cc2ecb955936519dc18a77518b16192320c9d0fec54db5c398c55bcfe44d1735e9e163372ae5f9f91331489aec98a8c9da2dde2a5392ae730fa1fe6ed709d398bb45b849db0c45946b98fadc89966285365c86aac454a75ae2e4a127650cdc2427d546271f5b8bb5746dd162e9717f53dae8b8bb9789b35dde35c68b0cb98fa9c4d53b1deae5554f4c53b5b9512c49dccd2e1633b539391563bd5c9c977470b989a76b729ea72765b962748b4d0626978f8b72464bac4c528e91a9dae38cc329c7092aaa96b2128f3928f2d979474e458cb62eaf))
(k 7 12 0xb95e4bcd745b91f429aa4aa2c6bb0c94a72b51362152e4394512e54c7ca78ab25e3f292a628e3e54e9f2d5b89ac9c9a96d25e3f2128297a4f2d57bb4739ae47d761deed9688b1ceaf23e9794ba4968af2a2a3d15623846b2ae97935ce8db2bef27d4c5c60e69ab9c5f9dc94a1497a4d3a55caf29eb75d8b32bd3562c644dca8cfd7e4f56e38cc5738b5315af1d)))))
(br 117
(br 137
(k 7 13 0x2950d2424e9633f4bc8f21aa3172b325e8fa5c22c7f55b9c31497a3aae7392925e5e2734755c978fabc4c921449219489bc658a3444fe231f4a53a1f49128e88a6488ad562bf28e31557578a3b16bea789bbb49bac67eb7)
(br 130
(k 6 9 0xc517ac916e738db2557e444b3a8a74739624dce7518bd26ebf39d2229d0b3917a5b93f649334a5724dd43211ae2e52e30c9dafd3b451565796e2929ccdc92cfc85cbd7ea9)
(k 8 12 0x23e4d4b35fa52e90976b93f3857e47c6ba3ee9adc846b85fd25662fd2a1dda2172d724abf2dd53192be9f9494fd7f1d14e74854a42bd15e8cb1458946b96b92111e53a56b173873ac4bd1b658b14c35b851ae422d5651b9c61a3c519216ba5c3468e464d19d8d19aa9c909d24e68e2f5522f52eaf8f873d4485d3c99aa253cb32d67785cdc545624d6173f29e1a29cd466a36c9da095f4fc58ace771f28258945709a24fe429cd1d7f0d0a757a7e59873d7d3f2beaf95890c5c9ca7ed7ad8b74e4b517a64c5c5596f27a789128c58aac5aa5c27586e71a2738b35e89d61a9c5390eaf9562cd2eaf8f885d3d4721a3468ee714725e4217b514892b2cb514e90b5ac7c39d394890b5a9814c4854ecfd7f11)))
(br 137
(k 8 13 0x8ecfca294a276db4febf471b646511af8334fee7271222351e4850e26c9e5bd512334f5989161c5493c599fcee475219fcdc6d945435219f87d3ba5ca08fe54d2f11cab9387d24486a429d1d2b528b8725e26c912b92147ebf57253274bbbc88a7e4bcc3cfc9fc7d2e21a8e95c8cd7ca0a1b2f2231f22290cfeae46488a77412a2d12429fad66e2ca9db6c90a4a47d11689dcabd4c90a233fa3afc8fa5e33e424b52f2429fa3e97d0497d3cc3ab85597f211055fce68e4c44e9df511db2d4e64eaf2a24b6b62a6472529eaac4ea5eae48551514b527a54d5e7e28c49a7eaba798711e4bcfcbcd3c3bd1d9e23cb9a224e48d86a0aab2435f0e190a5e3e54c4d83f5f0be47aac9793847b6ca091f689867723e8b11db9921afcfe6eb7)
(br 130
(k 7 12 0x16f1f1173723e36d3a4645f9ceb930c97a6ea5908af39c5fa95529ccec9b95f9c95b54c74246724dca72bd6627494aa63f270eea4ab65993530ca5167278f8d149d4e17aa9738db0929daa49b294afc757e33c64c7d6f45)
(br 133
(k 7 11 0xa723c27c7c67d3ca794f3ba2ebf0bfa2874d15224de3a23cbf709215cbbc9f8774fe3e5ddde1d337a78b1d1d4f5fe8c4e8918f8971531d13ab9245de5dccf478ef5385492ee112e54ae48ca22435728ea457e532be8e848af498b252ea7886d1476cf496cbe6e1ceef53c86a7f375fa6c938a2b3e6e57d4e2452e1d28ecdc90c5d7eb3)
(br 134
(k 8 13 0xa725c5392f3712f1713ab726ecf2e69b9571f19e8f8ef39f06a31de8b9458f89d2449caddb64c4a2a5b37c1ac44753b2a2b79b9310d567cdce7ab945a396d267373be7e1733b24a52b845c9c3458fc84aba6e5053ba8a66476b626b3723a976791d56dce25a25d5ee11c3450d6b9ced4f8fba43f87f136cf29e6e3bd171df372771f15b61a2e5aa6c9da9dce53caf9191f2e6af29d56694d5274b523f454bcbc23d524b492aa4a8cc52245ca948470acb4526662cec9ba4a8b94f31528a9097a8a463a55c97a2f3328b1f13f55f1e679cf512766ce9f475c82b94a8527ea3b9c70c44934d94f39ca0a5c73a9ca7a774745d5ebf)
(k 7 12 0x594a79875527e59a948f97f3514f5950a5293d628b32fe6a53cb34ed44938ef49e9e3be761725fbbcbd1b65facea2b514f778ef45e623bce99b91715eef9ecb447d73173376d94f63453a8d3315e911c28ead67a25470a148ba6a912d57f3923e2a7351deb517aa5708bf19e5f8bf5ccdc9bd263a2e71f52461cde7721)))))))
(br 117
(br 130
(br 144
(k 8 12 0xd72846b9595b97f372573f13b4e95f2f0a7a1a4e30e7e1db2b97841d1e8b08f93a6a9d4fe6f2920e7687d3b422e0f2950897bb5924c5231db2f062a497a55cdca0c1d63512a25067e28329959412765eafe5f5b0a5b9ebe9383cd265e117079fc2c9589f13e63d5e972fe4faac6095ebf8395315f6f49c54e575f7395f13c65a3c60afe6e2aca1abca1afe5e4dca88bfacc1c9ba56e79fcccbd9ae93925738a736c83b9c85b5ede182a7256b724e6b92b739febe283079f8cb2bae79792b28653a83072672f57873a74c120eaf18351262a093392cfd7f47)
(br 162
(k 7 10 0x5eac4459325045ecc57235d928517e43499a66322332b1970d589192630d4d57264a7432c86afc93addda35d4f16e55c1c59b9d162529f2dd8644c36e67190b195ca476ce53226f0d13394cd44ce732b53b04919338c93594a6216e993b473a76a7608e74c43f91eb73c8b74c495cee7e2f547183293b516a9)
(br 156
(k 8 13 0x4dca71dad716307256e710d8391173a5eaf25e9f8b92c450963bd2a90dc68a136aec768194598da885894788e645e9935124695abcaa284b1368c5baa8c22d72498af17ac35d92b17ebd2a2b358851b5c5ea7c91abdda2e4b353a448696518b292c5164a5514cc48ac53227cb161923768bd434939cf2b4d54ec11164f892cfd7641d2622caf256c1538bd21ac176a147396e39c9f4589f39d2f2fd8224a94c1ca4cbd5e2b6c52baa0ca492bb67ea9)
(k 8 12 0x4ac95cdd0721ae74bc8ca232727aa0935434b32229f94cfc4d57e4652a232bf868b76dccc5f9231873f1d333869115993f4445fb25b617ee924f191865ec445e97ec948d444ac9bc6497d05324ad0b5398642ced1b6958bd9ada45e9cf5120ebf8889febe4a53e4a69e97d764e41caf16e739075d6de42ced4292939eba8b10d9490b4a6829921a88b0e7e5051914f272324a60e9fa5e54e4f69137869b7511375b9ce276ed252995f9194ad4f5d99b049789d4be664752514183ca67e1973193853cc426667191334112b9388b3b67e2dced29e6769608e7304a0a6a465833323294c9ca48c0c1ce794cfebaa9))))
(br 136
(br 156
(k 8 15 0xc114e52a44a12ea5aac448982474915aaaaed1425889f769775b16aa18b5958918f8bf89d445d95157d418f8bf89a2f4720e41a9651d17af95135d7f3317e122d710ebf5897639d17538bf26683ac483a9cbb86d4c284f22850a14b174888cc5c8cb456a2c452a445aa648ba861a4cced2eca7a9a3c4891628caf2c46dccd2623caf16e45eaac12446195e5fad5da214c1146a5e3c608ed51f1e2f24f7927ab315f21538ed4d44fb046dd445fcfc5fabd76b916f8f9215391f3689f2f52222c5fa9c3e92153e150a132c11b6751768ba16ca29cbb193214a8852454a26693122bb29e6a2670d13e5794f1f35c8f2cd6aab1764f89eb054e0d2c1172869e43c8732e5827515e8ba16aa1826d1946d97685b289905549ae66a116579e468a154a1826ba2c6bb6c6d97e61a6a9f14ed122e93acd6b29)
(br 144
(br 154
(k 6 9 0x1a252ca439a53531924a982ab14e2ec5997ed12f2c19487d3c8951164a9645fb44399976164a744f94e2eca33c89f33294a4d8247cbf27e731825da7d3ab9)
(br 74
(k 6 8 0xbcac461a844e857a84d3591c24b561bc89d436b27913f86ac2a989b55d24e91162fc8f95b555d53a4fd56c9)
(k 8 13 0xa4992ab2e4a48af5c9b4bca1a5c9e4689725657e64a74508bb29d72324ad284c2075aca84ad14e5dae4f211ea117ee91a2c927e5f8bb4fae53b2513e86947525561a55a3054222d924fcaea9c57a4d72324e12b2a11415d86956d3ab9928acaacbd324a121699ae45f8d22fd7264a76ea85216117292e56222d261cc8f252975390b0f71f0fa3d23e6120e8fa5c95a3f274e860943291a250a3d0d0b32fe522feb23c88b64a742fd3a24d823cae4ea51d1f286a728e8fa764a4348f0d25f4a13c91f649d29d216539179eae434686a3a4f2942d54588af22d9232485a2c64abd0a252d11a2c33249ea3f751a21a57325123688695c8cb74d553a1c274c346186559ca44b94274a0461a4a9d0d29f8a76bae4f2a5)))
(br 150
(k 8 13 0xe736c53e325bc5ca7cd46ba9641c4fa7ebf09f5f9aea716e939994b2975f55c83d1d3f35e164cd81232546174b2b28cd7562565173a49dc65770d15f8589f4ae669e8db2ad765653d156bb17676afe7e2969d4f4a5bb48ca7abb8b8ab6b93f93d84859512bea7938bb13a5dadcafa9e2e0e685d7cbf192ab6b95f4fca1a7a99a749eaa2b128e4ae668ba9c5faedcf5322e738b35b9ae36c6d9a34f4795d16ae735d7e41d4326683b9c9ac9ca98c1a7c5d3e52cb336d355794f2b2595b70713ae91ae83cf67f29)
(br 96
(k 8 11 0x12b53d2326a3b6570727a28653172168f9554d57246485d4ca5ae498a8eab0b1a7a3e297354fca6ba2de9aa748faac9da6b29b49495946da56b5257551665e9b735a8c9c7690da59234d6de4d64e5f4aad4c76c3486ca6d227b6f23eab23e5dae49ad4c98c345ba4e5670a3856a2e66b29ae93d54c36ceb6523e9491f93ad486d544c8bb5ccd6a33f1ce6b8bf35ede435532828cdbd0a4d517a59539393d1298691f68afc5fb6c1d53e5656ab12325e6a686a56ba474689b64a4d13a89f36ccb6529b752ba4ea545f9b735b493f0cb651b6a6ad4a59276dcd6a333)
(br 90
(k 8 12 0x12b4d49ec5c8fa173f28234616a38b92f63f2710dbc94117f354e8e92e69a41d4f85ccc4794783847ca5ce2c3751a29d2528fa2c94aebb11848fa464e2fd1f1a28fe645feacbca9a858bf4edd66623e85ba49ed64b0d247397eb910770a4e2fe6a5f617299fd7486a8e4ae0e32cbd2f26117e7392b42c9e30dbc83a174b16235e528fd744f9cebb9f88fa04739ae9f1aebd27e8fb6e6630c559075db6cb32f64f51)
(k 8 13 0x13d13e61c5c4d652e71b6186b78ba3e3b52349498a6b3b5f8bf4f55973cfc2651976931948c985892dbc6dae5298fc9c8ba7a7493f4ec68a8641e6a9f2530d5f85fdd4a5589756553d23f354a94347db73327e5997a32cca2472732c9fafcc92f45997b2513e2edb7653a93f2969fc354a2f499aad0d24e53ae66a4ac4fb9c869132532b13f235f84fd746daee3e27c8b73cfc83886a6abf2c53e55db73316222e565989f6d8c99ac9d3b51))))))
(br 133
(br 144
(k 8 13 0x29c27d8214d7620d87492969fcb42dcfe4353ebd2be4fa7e23d665d89f4fd6f13141a39419fa5e4652d25a97a7ea3d24bd839412ab474fe26bf2a61834b17f538393b9388b14ec1276c9282b92febe434ed292bfa39193b65ed72765092d1176f57e0e2fe8e17e8339e7e2f53b97d0c27e965bc60d4e2e41e8e27cb713abf9f90735ca497abf97d6c7390e45d2e30d3e25d7e30f45253551772d538b926b6f1565368b4128aa6d7dd217f6f35496a92a0d15da50425d3e59d0c6b9cf3b0d74fd6ca0a5b4711e30d7f3f868c2a9a4f68a356a35f1aaa2adf3b27622d674313e558b95fd6e331f)
(br 142
(k 7 10 0xb1214bb293272323a4c1868e9a4a6b450f2489372df4526b2728733609fc39d822a6c1a295345cbb969179991f93a7ca88c19babe5255396937998c12a3494d68abf18668860a1c68aacbb7390d2ec2d6b276a6aab4f8c14c56e3053b2975125298add7f3f)
(br 140
(k 8 14 0x29ca521a54d5f30e048b88fa989bb4692344c186a1447ed64f6b64dd0daf90da1886afc64d7ea657c8fa7d2fabd749baa629ebe27eaebb1350a930676434779686b2ce933726b2f5f8c14b4c38b92d494a4ced516b93729f35276abd4cb2c5d6f4b11e26abf0b196a04778683b90abf1cea7688d11cec111eb54a8bf1a2b510a9ab053e274d126ac154ccca59374cebeb793d4de3e52e9e4c473aaeb3a98a526f415342766e96d661a2a4aba7c83a3ebf2a74f9a858ad4b7937a5aba2cd76c1162acaa69345)
(k 7 12 0xe117e68d245397e47d3f3128ab0aa741085598c15153f291175265a11749a2953a89492a34b4cca9d15d3251373844dea2a0b464a0bf4ed745ad44a7b0652495479885053e5057f1f0bf306a216ebfaeca45bcc67e3a45f9af2926f259989bc7d2510a8ba4ae12268bb045fcc68a27c52afc5391e45d3e294994a57ed11164e8bf709a298ac4a595d52d3e215475fb065b0d))))
(br 134
(br 143
(br 144
(k 7 11 0x22cac953252b2306be24eb7452a2d52b2235275530a5ad5baa9555454b290a73b68aa4971354a5a8929ae92b1dc9f2bcd7ad8d109f4bb84929aaa9accec5893a274af3b96b57dce274bb177072bd2e545af4d2565151a2fda515e46aec46d76a24e4bda5e8664c2acaf3b9169715ebb70853cecb9c945e94157a2c6aa855347)
(br 153
(k 6 9 0x3ba9caf23c8ba5c304a174a54358b5408a7aeb6c5450227c8ca9eba6192eb1155a8951918e98e84fe4c9fabf51a089f1de76bf)
(k 8 14 0x344b11ce688c32353e35cd11869fcca2c6857227ca714e93688c51e5621fd437514e458b146546564992b2b93a458c65221c4c55ad445454322f5f505d20a4c526a5551d722c4bf30e32af093518991ae8ba4ced30c2eee6afd1d5e4ec8b9af731475f2ba831b6ab4f8b35393b2357ec11411a335163433894f5644ccd632122c1628c517e7315e4ea14ada8e4deaebb70cb44f8db10b4913a615762c553597089d22c70953411b65fa5a5a98351688e111695126bab06276b2b124659676bf16adb8c889a2c58dd42f9169db067230ccb14a4ea9c54976bf13a971768f74d144f976578e1272d71228f1529f1c2af588af4a95135ca3972af8985c9566187d5da7c8f26a5068eaf748e1304709d4a7abb25292accec4e8d1295225a8bb60d457f3f)))
(br 139
(k 8 11 0xcb2d2c11633f152589734d5833929e4651e5fd694f99557cb4948a92bcc19c9314a67e2153913b31a2bb44c4c19ca8a183391832d948bfcb435a6261d16cac5125b4aba60894da494d767e27caf29657b143ca26bb96860add25a2d6c96a72305393f8b754c53d169e2c498ade7e3042e4b1b9a964c6a7391c25dcb55f4716f4e89f23caf3c8a5b052a11ea724c9d748c995e4919651d5e5f16a7518296adc96a856229caf23db733)
(br 107
(k 7 11 0x96a432925a69d264a6b73b25274a4347093a0941a7919485da53d3716a52cfe521827f2bc60afd8a2e49fd04a5ca4a5cc68f2b05aac67e315519b8c115f29ab857ca498ac68f131da6054b29f5da894b55caecfe523a4a927f5da3c8c5795f4e89693a998c8af4b496a4438a5c94a329d588912d44f8ee9d4857248490a627928eaf23298a429d5489326c9d15e7d2524ea644dad44fa9d8333)
(br 155
(k 7 11 0xdb25c9d8db50a5a8f25a9f8c52f92b5bc95d7d3f3f862c1d1ee717252d822f67e27499b04215835f10b3f2f8409325893354b2c74a52a10bb90af4fe2ec91a66cb1d2c347adc31929545b654539a98a9ca67e19642bb476982c510a65ca4a8a523b643479587f5956f196bb25347898ed51c42c84b7a4b3f91929504a38c39fb2c609963bd5c91aa349152bd1c2386a626ca594cb666bf)
(br 159
(k 7 11 0x2daec74962ab242238edaf8c5a5956b724223a963b5064a492c8556af25290a3c4b6524a64a4a67627cafa88ee3049dca46096a4ed53335b891e0c959ac4faeca792ba894f5bcceae4a52d15323106618ee575372b2429c8afa896f13a3afc54e425452194890ca44e96b511635b282aed1e56484a8ca646e7)
(k 8 15 0x54457ea2ad85b2fe53390ed8ea4b4515e628d13048cac4c5a889fadcb4a58b99c9219483f95f514a5622fd8b2b31ea59295057e17f3b16b4fb4695d044853f4d17a57d4efe63d2b16f53b7842a529695195afcafab8aba7cccc39514ed7e61cbf57857ddcb2e9cb297ab7b78af4b6ae3b6be2369f4314e998b7b792dafa9e4e5254b455a962af1630eb3215792b504a0c9458cb494c857f471629492d29321a39214b6862fd4f17294b14a3a5ab189898d6c4e6beaba9e1fd8b512ae2769f291966187faf8a5c855ea7945484a95fd1e56344a8d5c484d15fd1e46e7))))))
(br 137
(br 142
(k 7 11 0x16922e9bcb4b4cfc65c8468d148ba5e2dc90abc54afd1252d574bd272925aa28af32cbf4be522bcc19e8ab516a2b11522de7e39e5e2ad29578992a57ec52e64fd3e4b8d54a55e4fd6e4fd375faec629174d672a89514d4e9a28e92bcb7afe7f1f)
(br 140
(k 7 14 0x2bb4b26f210d641cb75d9272d14d1ac4f96ebb24e5a5a493a5895d5c7f23c5b96f73d3cbfa2ca4ab87f2fe8a1ac939686b768932a45786b96a8a8b1c295b2b1460a5a2acb72bd163b8c14a8932bdb69a88f24cbf12aaf909813072d15e4bd5d66274972fda33d132578a9cb5b61fc939590768858b9e435125a4b557182af8b917978a7d742fd3b454e5cf5b)
(k 8 11 0xaed5c2fe3e2fc4fa4eae2fd97451ae57d2c4c4bda289da8c949b8892fec2346a22fd7916f6926f59988a9b244f95e5bd645e9a289a08bf1429f26eb317ed194cb4aea4e4b6a616b3952c4f9032d8b8af1129f9a84fce65635cb75988922ea392d5bb14a3aee4ae916e32c93948bf2f44eb2c934b5624dd7622cbf15593a7c8ba529ba5e3e2bf4b25b5316f2716e35d5f471ae5488f35d5e54d452ad6e51d7f3f17e5ba5b3714551ebe2fd41ac8d12a6ba2fcd7adc7dda27caf24e9baec2753e5355f578771729f4bc7dd321)))
(br 142
(k 8 13 0x8fa536918262d2c62929504acdd5825acfc9d9163a4acca67e3b5413850a292e125f2923e94b456a4652913e73e4c9493d24df44f97653cec558fe2c53e8b1da9ea52b760d148f9b6594bb7488fb068247d41689492c49fb6c4fb46532d1736d88b26b75276c1a28734a6a654c2a56f3f9b9174dca4cfd4b1299fd6c76a535355ce46084e5833f157354f92d3849c999a0b05b61e44d63eb519635576911565be3e28652355455db05a35112615e85548d55889f215423454a2a4d10b72fe7e57aeeb62f4cb2d6e714e50d267a284a294ab127e50aeea321)
(br 144
(k 8 12 0x22c6aabcaa8af116ab116a8d163e8916e4cc7d6589f30e3e32d5e9d2b639d492be5254d439e95954caf998cb1cf6f2ab5f182a1afc5492f1f0b2afa3a9c9ba52528894a9aa32cbd2567a47d47116cb2f68a30d49a6ac4ad95f544b9a2e3e2dc65a7457b548faaa4ca297e2a2a2c7d1223e7d45c8b1ab334e8a89f48b4cd264b44092ac30d53ed049fccd7615f4754c5f93f291518fa5a3555f3553ba4a2ad61d48ba195f50cafa93539e9495ad612835916f4e95f539989accd3d3523ac7eb6494ae937a2d046894558d36a319)
(k 8 13 0xa2b04a8a928bb4428da24bd3e36d52344e10af9daa49a8c1dfb265ad1650a7e3e305592a72f8b92d5745bc5c5392f2713a8ba044793f4b62e95a2c5c91a3064e2de2e9f74ca494a829692723ee1a28db246a222c5ca449d91657aa67325091ab94db98b12deb64b4b527ac19993d2d65bac462a3f59a295719276d4e723142be67a94944a93eb7a594b51497cb4979dc8b0e14e8815a939488c54ccd560a54515767695d9489d2d44cb06669f9a8b53054b29247d41429292ed83450b5ba893458bb6093ba8ce44c899488c56092958cb5b624c94a73170c15766647cc1a288b9ccd4949296095f4954935277292a73328aa9899d4ef26b1739684fae6724d66636c9dd668b1f11f4ceba6bd29a494b4b62e276a68f07f22e93558a36193b5d89f39c855f9f4be88fd167657553a891f45d0da319))))))))
(br 130
(br 97
(k 7 13 0x49d291122bcb75dc7c57ccc4a4d24a519a2a3a512e64ecd267eda2268a5ca1a5448ecfd3383893a249aca493b2539112b99b94549e576f23e4cd279b8850c9939279ddb51d15b459491f2be1a58d3b11b454c53a25c8b5cd0c28e3e2ee6629c892a353514e639c45c7c5d936a117685558a125c4fa1652112755c843a2c46666952cc28a6a5e6229f4ed64b58a7276b247d92d5)
(k 8 13 0x55cc48fa24931765f9264ed3ab91de8e8972de4e9b20e5ba3a2ac9dca55e2bd361271f5c8a128ad726c8fae6ba35caf1764993ab91aeacd446bd1c35e0e15f1f5cca4939370ba0a2c4688d1d5261d493448891d4bb42c46912b92171d438934db448f9164dd76518a38e8bca5c4bd2c3c9434b947276b94b49c4598c8fc646aa4e971265d8d54b947335c92f19694a172724e4de628eccd362e5512b25cc7c9da4f291aa49ccd5ea726e5ba5650c97a4f314d9592a6b0cec55cc55eed))
(br 136
(br 154
(k 7 11 0x53a74a8853a6ee1bc9e44e89d57453e549393b6dbc9a24f5070ea7d15e93db543292da3982ca77b22bc7350b24718e3bc893286533928635e7a1d53a2aba526693dd493a675d14eb5296998a327e4e9dbc9555b4aaadb79113aad465228c50aeca7093bcca672b9)
(br 74
(k 6 9 0x70d54be91fa49079c9794e6a62ec1e5c2a79bcf471a1a64a72b12929c85f3c87d38473a99020f31d4b66e751024ece11c293d5450dd5929d)
(br 90
(k 7 11 0x54d1d43455a6e576a75907d399555266e869e4535552174913693a84d2554a9aaaaede4d2a9aaad25c22aaa69a41ceaa793e88fd56b32927a3e93d70ab22c63b391ce4f95629d4d859334f50b26d2622d3ab9)
(k 8 14 0x284a4a04939461f55ee3142142872be4e8eaac53a3a96cdc49e269d1469395e47d3f45ae4348fa45dc29d9728e9134749ba1b574b9413b67e45d1f29d5e4ecd7998525575d12955d351d9397b43477a2c9bd8c9ea3f3f1c28e9ae284fe2851f4bccc6494e29d1d4591f4dd2f271da4cdc624d4eafbaa147193a162a3173413e89d4fe2e2bcbd13a971025192f27538bd6883452e57b8c8f89b6189b3ea823862e68aecaca3a9317a938bb49f6a4a4fa3852ea725229cb970861aeeb21a4972b264aee4e9d428b92cc5cd045d8ad2e48a27517171765693a48d722049d2e64e6b8e38ea9c276824a539ae8972862e2e4e735d1d539f48eb44eb55))))
(br 134
(br 74
(k 5 8 0x57b84326921f5521c67218e32b1116578c33b893518af46a24899c230ce1228e13269a9d)
(k 8 14 0x29c7928445a2625e76690af4b8936b8b1899f429d525e551409493e91ae10ed2c5de2057e29daf3110254c7435cfa5d88fa054eb92529d9ae5c8af2a425e3e83a2c2dd167d252a7709578e8ed2f55714e8e9fca68b73f8ef45cfc719da1deed9f94d2f666972664cd2f76abeea635514a453ae46b9db3117e83c75aa851721c741574fa28c9d618e12f457c754e688d72f457a7e5448926657ca6da47e264cce3b1b8494c750a116b4b843492324dc36323f132531d6ad548395d23e8b26e8ebb49ba9c8fb449d9c74b4b913384c314eb916e4d994978ef2de82a6a3a855d91d344c31de6ba2c2e63e47d8647cbf76a5c7796e3b51d4291332aee7f4517e6b83fb5e6635c619af3f459490fa3525e4b1ae8fd4c49ae52e24d4635c692321a56f3b1ae83c755eb5))
(br 133
(k 8 16 0x5d41d692d50ea4ea54a4ab2b517224f492f3695f44e97f4b6a9533552a47c498d5348755cd249fca56b3d1aa5d8ef51cb4998976a92a39d495ad34a095b41ca4a0e8ba5859a5c8b9f9494ae4e47c8bd0d774511f5b8a2adcfa2145fad4938bf9f9435dd15c23bca72dd8623e9728cbb27e97b0c4b68ae123f27439174bd274dbb4aea4e49d3dba92925255db53127ab99a9353844fbb4bd5a89fa5e5be4f7d0c993a7e384c35dd7c939774111673a4f4ba289d4aba4a09173be7a4f57247d2f1ce61d5d4635c61a7c6aa925ea5ca3a5870d74abcf45c987359989523ed5267351c261973455dc64739ae50cd739ede29cd739ebe08e38e0e9715643b9c4b8feb79f8e926ca4942a1c1c5aa4f2b4c53e32d3322e9728c9faed7f1d)
(br 131
(br 142
(k 7 11 0x4bcdacfca4b6a10a7f2bd12c69636f15ea4946102891423e9d4b15dd6c688bb49cea56c5798755428cb24c45a168a2a4a16a94334b6d14693d5449d856b2916aa4949538b12ee7e1d57e35d4357cf468a82143271469fa4e5238d4e5248b588a130cd15057751)
(k 8 16 0x50d4715f2f24697d642a96b4113e36c3d3a93349d0a22d6b291465a8e347d023996f49e535314e9392e51cdcaba7e47d3fb7933a5a4e9d15149e924cd4bbcb5454d162f453a8275aa9395252a0b28b6a8b923f294e440a3e6bd256b3d0fe5494b32d3a24f552966b0eaa4972bc9f543538a722e4fccd275d1c69f8ab2828b1575713ecb2f4aaabe4e4a41ce6655d16579a457e74b4af6da2deab95599e74bdaccd4a198625e9622e97326aa9532e6de8b9f8ab2525ce3e8b27a53a5e4f45151ba89d4a96a22c952d46bb548fe546bdb48fae67a07d999866bdb45caf22df1fce97b599a9479688fa969723f2724e5e962bba2c645da5a4a53d5a89329c94973279a92713a53b842a9c3952524edb6aa2ed2a3849d4d41a5769f94993ca4a3af68ae9))
(br 142
(k 5 8 0x4f6ae97252a1abc5ab5c71b9c719da4a5465dcdc2b2bf7693d56d76565633f)
(br 140
(k 6 8 0x1572a47396e7f2fc3eabcab97e1ab5716a61a8e7a9d18628daa22d2a49d435aac4283577792d55e2e2be4ebb)
(k 8 14 0x4fc7c8fadcd72964a45ba74b193dac4a8756bd7473871c9cbb1163bdc65dcd444d352da0893b8c9a9debbae9f44a53f458932dc44a7d7649cbb4f45dcd494d752f1724e4fa7e49c9d3f8b12ad2e5189f2dd76c304ea2e4e22e7e39d4647cb91b7294bad4a394249ca3439574ec4c6ae8fc5d2e19622e4e4b9471f0a15dc5d3e2ac8ba76a3aec598fa1f6768fa5ca35f9372acc2a7a8524e499422257b3523ea588fa5ca99f8ab2f64e5e577450898f942b55b9872975751cb79294bc7c7792e25d7f3f27aa995955c5cac9521f6522db752d49e94335559ab2757bb4a2a6e939358b8652b44a8b555a8a8928a579fc9328a9d8f89313e5bc9c4f8b59389fa5a5c44a8c2d5123f88d49abe522dc7785bd14953ed044ab0d76e9)))))))))))))))⟩

set_option maxHeartbeats 4000000 in
theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1.H2 := by
  intro c hr hb fixed ⟨F, hF, hc⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · have closed : ClosedState 0 238 (0x200000000000000000000000050020004200000000000000000000000001, 0x11dd048000000000000000000000000000) := bundle0.1
    refine use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, false), (125, true), (138, true), (105, true), (136, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    exact (List.mem_append.mp hq).elim (fixed q) (hc q)
  · have closed : ClosedState 0 238 (0x200000000000000000000000040020004001000000000000000000000001, 0x11dd048200000000000000000000000000) := bundle0.2.1
    refine use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, false), (125, true), (138, true), (105, false), (96, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    exact (List.mem_append.mp hq).elim (fixed q) (hc q)
  · have closed : ClosedState 0 238 (0x200000000000000000000000000020404000000000000000000000000001, 0x415dd048000000000000000000000000000) := bundle0.2.2.1
    refine use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, false), (125, true), (138, false), (130, false), (118, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    exact (List.mem_append.mp hq).elim (fixed q) (hc q)
  · have closed : ClosedState 0 238 (0x200000000000000000000000000002004000000000000000000000000001, 0x11fd048000000000000000000000000000) := (br 129 bundle0.2.2.2.1 bundle0.2.2.2.2)
    refine use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, false), (125, false), (121, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    exact (List.mem_append.mp hq).elim (fixed q) (hc q)

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1.H2 := OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2.result
