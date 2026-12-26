import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1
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
namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1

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
    ClosedState 0 238 (0x200000000000000000000000000005014000000000000000000000000001, 0x10ac0008000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000000001404000000000000000000000000001, 0xd4018400000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000000001004000000000000000000000000001, 0xd641a400000000000000000000000000) :=
  ⟨(br 135
(br 154
(k 7 11 0x2e45ca649c9724c8c3a1119de84ab04609334c8974a32cd514699ae8e3a2ac4ae8c1296325cb522656f0c371b06d253430d62c1a4a244492a664c1604da3ed1b584609326dd28c132e8a6a539aed9427e92ac8959c973511196a8f738d825a4a31c665c6461d65329d)
(k 8 13 0x11b16245b0c26ddebd0cfb38bb30ea6c728e6593e678ef31d873f2865b4b99cc842164a50d8251c49cc5f624c92d0c2ecad335d8d551d612435761858c95212cb318dc5c535659b943959499994d8e93727e95b2e2a58495d356918e4a97ea92c35929b4998c2c6398227cb1afc60abcd627c992b45fa3ce608f63b8c63c2d1b44d3638c85a569f1c6c71f6bd6185eb8c7b95ec719f2151840c2c85d1c53933592dd972f29aa893f9c94d32cd718ecf8c85d9873f0bb54c5d2b25f492575d988f78a939197451aa9cd76433b13f51471d8499ab74992a3a496724e45ca735d51642484bcaa4aed64a2af3492766323))
(br 137
(br 139
(k 5 8 0x4a49b25abb1f65db54ba8ef96b045ca3a8c8b794d0c4491927f71aeac24fcdbb2c9494a5b2f)
(br 95
(k 7 10 0x27aef16ea3cfc5cc8422dee6dd4cb09aa456870b0d2ac8f7286ef2ccdb4c93949449d0d73412ae31d217b89ec868e36e3e47492a3c92c7d552ce7e2ed539bcec35493ab64228dde28cada9ca477aa627e7e38d0b3a8db1b6e342d1f3f897295632f)
(k 8 12 0x9fb4c4facc4392e4783eb553ebb0a313eb36089c9f57a36cc15d93912943d9c459774713f3f87751d5d86ef0c17792e49469b553f1f0bb9b830aee3e1fe4e20d3916a60aecd515dabb0dde3dd275991d3ec6122d7a153251b64952fbd9fd6919661d5c5ead67e5044faf4bcb5445bbc9ccfc6d9aa2f53d949259dc7c61cdcaa8ad356832790adc5b8c1496a64e521a38c14b49fb2e162252516eb9a08932ac9f8fc8fa7228576b711e92a3f471b6495ee5fcb9a3a6e8fa7e762dc51902bd0fa5964aa91eeb5102a59492b10e619254fb8c18572751c692a3e7f0c2548a361a265ec7)))
(br 138
(k 8 16 0x49c5dc5d3b48c27dc6918914ec5fc2c4f922e348d1e17a7d17a99a56ef13e48c2c48c8d4636c57cacd31dec309f6dafd332f12236d3247d231616d9865dc5d6e1332f25eef163b3aa695c2d2351d0c9484f9b4b55485b8bb368bb468faa92d4a1176b9478a3ae4b0aa50a4acb93bc54c8d46575650595ad0454d8533251665e971566562572f23b1f23f23718e31472b504a3a5723778a938c95a645dd662e0d2256324fd33610bb51dde71d5c5998f4385b0497a8e2a57e2d6a79399e49e46cb16a5f95d2a477d4cc4cad464959645c9194f8baec6da2ed7244b0d1d1e262a9225825855142848de56927b2524b5d4b5331b)
(br 133
(k 8 13 0x28460ae4a19024aa24b0a9aa90bf54a9a50ccba08d5aaa648d9374beea46eca46c8de2cb350eba3556529697a875dac8b133d1b19f5726f4ba68a1b04d532e8b1912aae861204752bb652ca9d8c95d25519ac89d1024a95a5915a49a48a71f4539348b89a27ca512d945aab2b4cf4659769d54cc4958894c97255552574a9d485f996992e4a9cc985236a6dc43ad763231cfb1ab171868b8c1aee2445e3646eae51d2397e5493d0458d36922cca913f2f2565db0495b2eb32d2ae99a5a2c47baf5492a46798e96d0c63d345ed5daa2c4bd4aca6a7e5e3bc51aec5fd8e3629c9d6588f30c8ba5c61a7c2d65ea71265895228d2f40afd5b29)
(k 7 12 0x23ebb08f21d524592ad7186af1394a64247e6ab71824955750ca1c6d7e23d8e2dc8f15abd10647b1db62fd1b13ec15985b982e3182b32571b4d88917450a462a56e242698da3cab91a4657a5fab4b0923a4b5421c8faba8ac15d8672645da52b71865da3c33cbb5bd5c678f72bcbb5b8bd56d0c9497a25d871b2865e8af61cbc488a95b986152f7292b15db543de6249e3a96b05f717))))),
    (br 132
(br 74
(br 76
(k 7 13 0xaf16aeb11254b6c51bdc5548f1fa8e408b741d2f5493d10e81d555a5d52f4651d0cf2d52b1c9c95a5f8b55bb5c4756e2b5559c9178d8c72a65ed310d578aab5c39a0d6a22c872bd5acb1462dc8b3587d21cfe22cae17459188871a56a1cc31eea47ecb392eaaecf439cb4c2bd)
(br 64
(k 7 11 0xbf146bd18e5ead48396a5ee244d9220fe49dd493e256a509742a947294a11b6b5ba8b52f4a1c48d4559662fd4a21cab5a89f4e9c4d48cb508cb1eca327c63a4cab5a8bf4e9a9197495ec445da5e41d2f4458e2fda627d13658492457aad)
(k 8 15 0x3988d49d04690aa5bd6421d8e659af110cb438878888fa7cba03f6da1ca227c43916b734ad4c293b1c711ae8c51d6ea9685bd64839574118f111894141cb2c44c241d112aa949c8931ae63e746ba0f81a08bf10e090aa5988ab4878695f8ad27d9632c936ba748396e8e91d526ea2ec9d2d4e22dc83ad4ba1a435ccb04cb404c771250ccb17665cbd07ac84fb2c30af44ad765ab5e22a10d2628a352855ad441eea096cabd17a51a96722ec2c8d2bd012b52e8d71ec50a7c4daac1958ea510b63af622174a0af55a911422886b946ea1272f46ca094a49c1c5d9a653daeb73889318a31d270746c878ce5d9416badcba47446d055aa90cb5255a2d6722bc18d6eb517e71174d2314c732c2dd8a5d16a490bf2ad4a5ace4216a5639a66b89f65ab68216eb518a43924629742ad6a4e9c4a289)))
(br 82
(br 84
(k 7 11 0xf66911e8d1467d11bba902468d42d90143c49a5296a8e5e134abc7c2dcb56e2833b40c62a4c71cb60e33e367113e488d21c4979a4389f44a2f4cf466ea2dcd28fb2facd34585193481ecb6351062507b5f8b4e24bcfa99)
(k 8 13 0x4e51b4c463931819392ccd33b0e2ba95a2fc4ca8e731f11e5c93228d23111a61a522a123e1f53213e711124c911264fed313e9895759a8c1c53e6da5c44a2eba312ba24c04984698c447e2234eb430e44a6d646b4922229f188b930e14e221c308d35d509141b653cbd1e2768c9c48916aa15b8c71365d93f2f2fe0e13e63c0d1f18a930c2b922459a4546514a2afd330d3223aca33a92d3e8889845b9a47d509190e63d1242392f1ecd66107a329a4a29f5324bc831332b09934c643d91e41c1c21cf72aab522bd0aa23c97c1e9a18f558893223f455692d0491c68296e7483a3aa2e1428d8e45c89c45075fd5428e5b19ba92f46ca0c1c9791983a36712649891baaab44b6f257555388cf50c475a81))
(br 162
(br 86
(k 6 10 0x11a590973891447d1aa912622a04258c30e51250571468b54c8650ba45408c410a52408c35a95d8aa843dc872a8611562a22ccabd276be8f72fee349)
(k 8 14 0xbf292b913e50af4a4ad443d152d6c2c48ebbaa9aa92ae34c42db6978b8db47d3d1532f639175389f1f4498d28913eaba057e23cbf142e323e4ae1647d4db6abedb878d32ec5fd7a7d1499ea04699b68913e5da35eec10fa22abb5088d25b415c89f31d824349b5256a50c3d90250a6c4bb157a2837517b610ba388cfa6ad42871248d59b098231e9a452265fc5553071a61942ea058221aa1628351566d92c81b3ca4cf56a41c259f45aa047b90b2ea9a9ca457acb25a27d7a5c8658c4c2a84549a485952bd5a8a156475c1c50cbcac97acb8aa64368349161a21e4198a691857a0d2bd04b154c86dad51521ac54492f1331f13371126348bb50c351a24c499c4bd161348e25d133476c22ea341757a474ab9da3eb52269d8e38fc5552b7))
(br 98
(k 8 13 0x4449eb044b93e71141555727d18e3695d208873489f2491111136d05722066d16651a075d06da0c34e28d19e5261a19e438d755cac43c5d0d4586592b97d2434cc45dcb5294f8694a49e99f115ea841b49eaf65e0750d519077b89f1ec4393e8f0da5657a86a8e7227c4f93d538a3599b4518cf9eaf62227c6191a6d434e2910a3498a35b956504c7869718183de737116e6921689d049cca53e2dc51dc43886d2ed0495ca5168926e9ea5a24eae28e8627c91cb52912bbaac260d060e4f5418d83eaf440d1e51a7c4f4ba6094138a4e5ea9)
(br 170
(br 138
(k 7 11 0x4a428e564ee3e89a1c51a0436d8238d1788a7c8da16c309d6d98e30566274a18686d41cb52b4479125d54adc36e2e305ee45ca92dc60b4e3e45ca983a4c759826590b1028728d8e45d4713f1f6d9172b5a699)
(k 8 15 0x52445da6b71b640b0c445b640aec4391e50dee818d349d3e29c5bca45bdc5414485b9b496dc45bd75321fcd340b04888d75b8715d86dadd829d13e30cc1ae89f10ec7ba840a7d3aad13a24489264da265412c8c1a489986ae46092765a2232c449b549438a746c3fb0465a8c6b97f1140895d0c6b9fc81a6c81b5a5661a36e93272230b6189b5348fa53074e46b9b7114f93144cc2a3f670da22d4d712824fcfc8fc5c43b1c3a9425c5130d0e38faa56e45c7b9b67f1ee9b22eb72a46595b0b4989f272445d60db396dafc6da16cb22265b5c49a169e9396d93d2050ec74cad4489494490b24d0746c6dc450227c4996e2fd3e89136538d326d3e81608368b2868bf409c49893e24e8249e92c12062ddb7114e84ad414a6ba7113e49a24915692d0daa4c444986d5bd057255))
(br 138
(k 8 14 0x22e674508995489444b0ab6906bb292268cb222a4c1bc8c4e143693b9d35b792ea60e46ba143851157113a60d744f97626d22bd25e83aa6c32d21a19e915e9952b6d251eda2dcc16b440af6ca205610d240b0440ab6bb3111fb38a99f91f4fc5ecdeba1c4c12b42a4e24120e9beb456dd70a44d2f15d5ecdc63c1ec25f56535b5d988d89c43893354d8428d764fb061b412ea56895dd4a0ab60e51cbb17651d07d6a047ba0f411ef716090b6594b38cdb1825aafc83a8e234917a56865a1a9d2d4ad388b5222bd408bd4445eca47ba05422fc7bacd0d13e518568552e578595aaf533510b56594912b6da7483a35825851d28e959475bd0cb0a1b2f13b5da5707548d8c645c65b614c8bd25a9f20ebb51c32e9241e5b2b1ef1d508469c45857a5d25e994452359)
(br 90
(br 178
(k 7 11 0x161545411634cce49ea161a63244539504db9923ea0e144f61624f3dc2860cf75a811199c889a0dc46791b35c63cbe7a35e9a36d3fa0aa4a08cb2c33d10f394c96119f315094d4c502164412848c8f450a0e4d48af4609525c46944865a0f7524f4d30483c450349)
(br 166
(k 8 13 0x4648c9074890750af44c4ba4c5819ea0434889b13c9048830d2721061b7113d508815ea069daa48c9896061aa4919226bd2a454d24ba63ca8a04b0af45ea06a917d93d267a1c511208bd5250dace5488a8244e669491150549938bd52cf79b8a11c491252a4f24125054319f372089fca4a8c9e7a46487c9eb38522e4bd13869432a6064fd419e8bd61486e2444dc482232bd5c4a925f0daced4a18a4d0543223479395149e76544d75c5479b90d2267265c40e1aa4a3ca0c4e5f75)
(k 8 13 0x196bad6551127bad244492236ca32072fbace4624c1c2d0432e3220e60a04609a4cad66921471b6d662624ad292c10d36156438871208a36075aaced4b18cb50e4ea8a3775a08bd6d45edd6736d088dc4b084ce7511b8ed41a61b759c8abac3ad33a164c6c0dd68226465c3442d3371664a969428e1a4dee254dd6b22645099681a8c743897952440e5f59609032a55a23a89d7d51b095f204b0af44dd26225e559161445425853258522bd2322c711bc93149efa50f02446a28116eb095aa9d28812a4c0ac33f286939532b17aa197d408ad54c0f6a42ca5aa26d682cca04c08cf24e82a928e9c94195af493a8288d26ea54cbb8eba9c4493a3e446be446b30b0e250d82888b756d070b3d)))
(k 8 14 0x57b2c96adc18b0c758a3638c72c826ce4c0d361a28e92b927a56541c28968c6e22653d14e4fce54d5044c9645b8c6ba45cd349cb8d0c8da491f0faa31469f0c6a740b04759861969f959398b941087a0d258e21ca4b1d02ad27241cfa1f57228c975092d2c2212c3110a34d91f394885920e7bd24a140af48690e26d5e21d515388b4f90227c87cf451a244797657a34879619c91f96a658227c18cb227d7a4e6ba990bec288daea44a0a257240cc117653b6c619768b1328888b60a7d3b65))))))))
(br 92
(br 136
(br 164
(k 7 13 0xc53045897a6d25e40d7e6b8869edb623d9e5592b3ad3b4989f21cbd509d43f89faaab443925478cf3d8db2fc31b3cea13e8bd945fc544ed8658c94ca10ec333cda9d24e8c84f9472713f191ae7f928db1467f42e2a1d685afeaa30cd7629f410ec7b2856b5c63c9d4f4ee4a35c93a76db2c62a3058a8d)
(br 94
(k 7 11 0x14d1374da4e912843a97518f3d18e57cb426aeb39488a33eb142a97e1545674a5470b5d13f2d3287f22cbaa5ac73a851dd52d3ea941ecfa2b50f488a31f54a0dac76287d13956954d918e3d1b447d8e913ad546a5890b78fd66aa2449b9f6824aea315)
(br 174
(k 7 12 0x17f1714660b6c67c0c1b53248b1c6ba06639398689d2c9d44e9b245d1628d66464bf63939595852288b226b3189514e61aa529ec88cf9e97b45d3623e4ceb33d276acce6864fc6b99f2b29e67c6d2fa89b56449cd343aa7297d444ccf4a88cf99d6632b520e4fcb3a8c54a8a822bf2f2871f18f2dbc92f47ca7c5e7355)
(br 134
(k 7 13 0x9b6049fe246da7e52d3f2963b5913a679072fcfa41d1a5a8d7528cf628db1466ddd45197f253ad446798e33db50e2992456a1d58a52ce4af907a8985529855a8b56295f33cc5296cb4116227cc75192b898ba9d5256dd34938d731e5636cc716ed7a787d54493a7249ea2755f9272fc81cbd3755)
(k 8 15 0x753043e8f4af99e49ccf8194d2cea65362e495b78d0c518cea534a34f4e2b517e518a3235b663c544686b4ea5a6753d3a99720644c63b6e83272066d89f6b71a40ecb51928afd04d6d44a8d662a0f69113f136295517e9e9b7516446da7a2448da0b23990256d9078997e1d4c59ede43e94d3a8ca2fe2b59c29642764a8a96a23c92a2696cac5b98a496ca45525e4ab258cfd3e1ae47e4adb27b2b4581293f9ec94a0c55664655918b618b83191e99282aca7a8d2458e30ccf27ec718e5e6ca43d2733ea231ccfa088ed44b7466c32522621ec245eca33cc79e8692c65ac50c74cad4b089f2a8b16296b551b66795563c575a2a2284ea3296ac11c6c52324fec222adb2cea24aeaa2ce7ad727a6db3c555b6456b2518999eb1f0a6d)))))
(br 150
(br 133
(k 6 11 0xbf47c22d7e438c727747518eb3dc1c97c6c31e0e18e9f22abb97a368f0ea518a322d3e8eadc49e922ee2a27ccaa28c7629374ac8397f499ab045f9d64ac5666b8951d8e99)
(k 8 13 0x23ca3a86b716ec115e4e92f478af4c98317141978bd439631b1ae35d174fc4c4e94a27697c5c9da5f1544d1e17a36e4a97c545fc4d4645d1923b154cbdc49cb729682ac8eb4c9412945f99f2b17f174587d5649916e71cfc8c98b171324d98b2b10e9396224d47354f8d919e9117e71936a30eb3eabd7a26cbb3dcbf24661919aea9248cbb9aa56a3638b09b4ac9593e8d41f6b24fd3556682c5035134e24acfa34a95530726a2f7124ceba31586a38c331ce22bc61a1cf633e365ecc33ac35b1d33609392bca195247d279ae248fa3b5924aa18a3aa54a46d279ad0457ac5465044fa7426e4a55175939554d9d434913acb145498ea547838b1c6798f2711d63a6d3303))
(br 142
(br 84
(k 6 10 0x40c692b4349f4348fa8d0e23051a3e846b044b150a74389f4184f894a2d64fa4d5454951a0e3455691433ce28c989a0903b09468d95ab50fab08a39291f28c9fa76b746ce2a5)
(k 8 14 0x18d143151434522a5a8c72a2b5364ea695759283ed041f58359c296446eea8c90347c92aaaa28846c9225d63e09c48528c47daa39d4c87111b655546c8c13add460d16b215a3eceb755148fc5682d12a2228b4c951a09449528c68f428c999c863a8eb22fcd9a8dd4ea1247146cc10eaa317eaca656b0d122588c74c8991a9252292519e9932979554ea224995a90f434869a3031a6764e4aa96b0d13222499aaeb43aab2d18f90d2645a8ebad509b4388b4c94fa4684cd64ea28cc118e990c1266d233eb216f69aac7c43ed2a8cec1a48aaca84da132fb8a88da163545431df647e1628cc7819d47d94628cc7818bf859f6ea25cbb06a9918eb72d2c1a284958486ce49cc6c228c73ab044f926a317e6ba656b35))
(br 140
(k 8 16 0x38d3d12ebb1d6548e34ed8e2957a46c9d9aa8c4f9592a73b798935d89f61afc679766b95949dc6871aeb117a1532f13e4ccd46dc5c62d35d636cb72652f267171b6b6d35ae4bd3d15f4d9389f17ef336e9e2d4b09534c963359d8a523e5e93bd89952473a710da1e79d9aa642ce6b6114b4dacc3ca7ab253c97d661e126accbc93c8c55d1e2a24b4f1e75929b318bbdc294fa448391d428cea49ba8b5277751753acd672144752ca6925e2d73abad64e22ea1c48904e241d6eba11e66925e6dd64b1a692f0db352a2b52942bc93ce8bf349d5330d10f2a5b22fcc30fae336d7a43c54ab479a1e7117a994990f2a677132a29ea623ad514d5b212f4d2caac9c45eab499498acbccbaa3cada48bf16eeb38cc79d935564bacf63f0b)
(br 152
(br 172
(k 6 10 0x2865fc5d1f44d1519e5f85fcd71242cf7b0a723de9af30c542e3e16af726abf8b955899432775d4d62ac118e3de2a2fe264e63ea31ee858755090d5289f4353ab7)
(br 158
(k 4 5 0x4bd2326b1f1ae7bc4c2d7330b)
(k 8 14 0x2f53511a368932361a4366a2457b8916a25d4a52539469a49caaa2748db2a6a524a4b049288da4d9479903929a560cd4d2604349815f64a31d5b9911bae8a386ce41091b456bb79d093522abcd848190346d3a27cfa4550346c9489a2a85ab4cc999c6935ceb06822844688d488a530b44a28c14995e33d430d13a3e8a32b47230943492068b8bf798f32fd9f3504256a72bdc489426b692ca516fb49608b79c939a688ade48ba3645e1b39d09454e410a7256a9b4928a56a9abd28a4bd82a6cd7139113a5967228e4a554712349d5691b17e2ab2f46f324d515a4b04b4a3659627612c2a4c944dce4d20d29295b990db798c5b1de48ba1b39d096d2949caa3251d5689154e57a42e93551e63065e49d465fcd712312aa9c49ad844f8d94891f4694b250da8a8fa24f554d53ac12caae915aaab683ad)))
(br 146
(br 164
(k 8 15 0x274870faab276c311e56a34618bf534a2a1c4b99de613edb0f75da34c3608db2fd073d86da3493a7cafb3c9797ec35351e691125189d568f31ec8fa8c4eab47241c8d3486360727142eb2074f0fb450aa368243e93a508845f92f51d1e691292f246a39819ac1c979470d24f15ba94313eeb186558fba3c9f5b8923e58c67b5e40d57271473515661d7e0e28c93bde2a53cbf105ad86d046c88b3ce0e24e7d5187d49d1e1955ab1)
(br 168
(k 7 10 0x1870720ecf1d6a0d4ca7a8b2313230f326251368cbc8799d5564e43d89a7cd46d8db40cb2275a21d47d86886dd46da069d9aabc688e2344ad16ea53a927434fad90725889922cb1368752c98936e1a132755566aa1)
(br 156
(k 6 9 0x54ceb08f83cec9dc7c40d7d4c8a2c5d47c49272cf07a0b4481a9e53e3f9922e2be821a68e2bd7d1a5d0dd4315125fde6770d23e2642aac6d22feca60cbfb091f29e63c0c51c1eeb35)
(k 8 14 0x435350da4e94a1170a1154d8688d1966a6927e36cbf8b9032a4d197a761b49922fa122e97e26aa15389a2965183a52cba11d661e2487a06999a89489a8a435033465e9d91b41e6b7529a9a821d093b4ccf48b8d79aac43492f4ee2e1b48ba76a6aa499686f60d953d5269af91328456c0d5f1b2b720f2b14f40d5268cbc508d345c48a96293f17e6c8d750c3c28e7658e9f039ad84798f72ff3a53c7bcff0257d27b2879afc93a86cf3484e927549a4bdc0c8697581de483da67617f1327e9ac1c7da0e9a8fc7995b0319e35cbf548d74b9a63e18e2370a591b63167e81aa4d10fa46875234821d75a58c348da07355790330a5b96483b441ed3a27cfaa94d5b341))))
(br 138
(br 168
(k 6 9 0x304ad0754e95923582568c14ca4caca8489a1a2b47d6893527f2f4f8f359abc5fa5e1f4615787f1f52ebd)
(k 8 13 0x1add4c4ab499a6e42e7644e5e990392c449ba90d4ccd44cd149790b6c9426857a304db20ea3216bf9a92f38c8bcdcc4caeab6109d388f358eea50d07b0907608bf17a4d53f3dce38921a9926a95d846151a646ba43e6ac1a29274ad331c695a67430f3c493242eeab0cbc54b0ac1aad6449d2b7993f839474ac1f5474312e51bceea147431f63de56f3b08bd3cc95e24b15692713e2868d7b8f74ad0e6907bc5d474ee5636e6650e4e4ae6b5960d242fe3e4fdb21f57a6655925e8f90d5ee243463e6a4bd2093bd6e74e21f4752928d0bd1d4553e98546924c492faa9c6ea2d4a92345a8d47117a248bd1a9049b8eb9aa47751ef59b087ba4c2cde71f24e83abc5b8af5dced82164168f346aa483a16d107583af55b41))
(k 8 12 0x73750d29917e93b044c86960d145172244c36ceb1bbad345b9072d6ea47d27c49321478914679dd44aeea5aa666a16e83c9c83cac4eaea5e6ba5e4f7a2cbe9b590b2313753a92b29e41d465f9d48da57a95566a25c6b97f072dc4cb068b5112bac91fce92b47ca2af495a3e5e9c712314b526a9deb582514b1a6d04a28acd165e41cbf25e51c9c6b94723ba92f2fc93a5f8926b416090f14660c9e9b4927628cc314660d1c608af51cd46dd346d96236d7f3b938b517e9325ed90db5aabc59af62e26adb146eb116f3162519456de2cd69629ae942a88a6296a6d26a59ab3578f8bf1c445bcc63a645f94ec113e35ca73192f3f9362258aa3958db28c264eb5514653cd451962c514697ad45da963739))))))))
(br 76
(br 82
(br 142
(k 6 9 0x8b2a4698712559eb32d4328494a9522161ab70895190d7b87d439110eb395652d4ab1c206492063168885868f74b43f96b032150244469216128c52d4a835bcd2512a3ecbd52bf)
(br 133
(k 5 7 0xb75fd1489a4f1123e2f62631cbf9dc6434d1f5b89149d8e4ed27146a2e2c89a763921d7f2d)
(br 151
(k 7 11 0xd112d5159e1f4ad5794ebd08f5e88528da235e1a1fd2a54adc4097ab527e83886b6c88bad1e5153634d27538db6bb1c5a9a6404ad5e8f33acf655487a072543480cb4724e50d153451e689cb7162570d15eaec645ea8b291c7111e689cb74a45c86bcc4da1a49c4ca8c0eae34c932021ae06331366995c699ed0ebf)
(k 8 14 0x4492a3997c5f9ac4494e6317e7d0635f9d4444d61d4a731924288b612c9310663189c4888e22fd028692d4a9846998e31e961c6b24ad112072d207255191151c9dc5d7e43d17435ee0e31116e54cb52a2550d18e5fc947da06186032d17e86c46ca2f487a0691a8c2f98e49afc8da1af72226ba546b8e35fc4ea6571a634ce31857a40d2724a86b6ca29aef70c287092956390d44c89a1b4311986ce48ca27071e683a1b251a686c457e7b22222c6247c1e8746797e7d54880ab3290fa32cb443e4e9da27195e89ca4adb272f744ca2a32bf869110c254cb424c652a69))))
(br 142
(br 74
(k 7 11 0xf71d64dafc9f8fecf136c7236a8af24d7124353f9cb5c4388194eaf659ae0dcd316e21d5f3f67a8432d5e15ebf5a857afd16b10cb5787dce58e1cc9b5a8c78aab440d5e8aa5a28c7d206af1889b36b4433de6568d755c89abd6e4f4d18d86397f6116f692267dd6469c665ea9)
(br 66
(k 8 13 0x13d22f3928b5927a21c7dace142cdd63ee645fad443a0622e87c2a844497e31c9bd688bcc8870d6538a4b89363513e8918e7d6089b40c7d509b47589b1f6e2369990d66bdc56a27c5bacc67c0d42311475f89ba8859ac8bf5668a16eb318e44d7f79225b22bccf508a3b13450fb511275157e7ba5f3960c3450833a1d7e165828116e4182f5386b2bd7e21c164d6b30d69b16ea7148d331c58e4a44e5ebf2023fb04faa9)
(br 58
(k 6 13 0x2fc1ad5e3118e5be045b90357a843456e35d13558aaaa224833750952d4557ed91ae6397e18e59128bf8aab44588b35c81a6d7e1c59e3acf763ad45793e0d65b17f0b4ddd61eec7204fac1)
(k 8 13 0x40cb10d6c110343b445482caa50e4197435af2688e28d18e353035f962165826c9f4549a22cab4509a234468a6c8196287369712064db451a0c4fa1c4d71668710eaf0b32c50e6d18236a34c086256542a28a136959969f66a350b3148d9388b231c49b44da3645faa471b1c57b44fa468d1568871fc50a049a9a27d1a26d2342cab46b15069448c7308892c8b72fce217e32ce2565433526a1c7325911b59aa45f922812e8610b2409525d568579425918e40d0e810e240c346a1ccc71166912644a1c6397e9b36ad44952d598b31f57e44c935b9652455e44c2de1681cd45947a2de8b0d18e816c88b2bcb7116cf08b7588b4dafc43a5e40b1d6a27cbf179598cb4f9b429d965fc356228a592055a65))))
(br 62
(br 107
(k 5 7 0xdb25454accd31b2195622755659b2c2cdb2c70d2428b334db21a52f4e962bf)
(br 137
(k 7 13 0x8d1fc54b8c3abad5e5192555966c1182d321a49495939258f8592560e245eecb2c2a889325c69a7d0a3289f4aaf4aaa8a4bcb1ca89fb4945153294647bcb4a3a0f25a9915495194a64e3cc9f2072f5184fa144fc9622bf)
(k 8 14 0xd13044ab2c34d3e539074baf454b1c466161fc128d41292d5317aa383925818a926a92a74c18787113b3f24b0f13f2f88afc4f98e4bd7e9b1b6439399792925a9cd4caccbc5241d0f12a29c4883aac87b6c88a0ecba38d332d570cea310a92a450f8d911435256c8d34b8bf194a8a5a9529a86a144bea296c546097f25046c1c60c3d03a386334cd643e364bcd5d628d3517a58c6488b4c3ce6a2b2f38aa4aa924a86a3676af17a658318e29f1467b2ad7e2a58e29c538e351af451ac492b1c4ea0644503538a958afd0e19e69af4cb0fe47b0454946bf21ec74d8c713ebd488a6b455522e4fea2968c12f6b3150c688a5a3cf0a565518aa146d8b254c944397e285013591747e8e43d2e55e373522aaaa6a28ca996a555f27)))
(br 72
(k 7 12 0x111166cb33c6cb1c5995ed1111568db588b32be6a44ca70d6af2b4b192869ac68a650bd9c9279a83d0e265868af21a85b2c26cbabd24ecf8c8bd27a810a232c3622b50595e935164ba31d5a468d12cc38ab45795a469642a2b4af329592bccf5ac542d4a9598f744d06538bd29c3587ad1088b329c4d9a46d1482babcb532a144f82799ed15798e21a85b2d6a75)
(br 162
(k 8 13 0xd65f91f8090141e522c50b8a8db2fd2f92886ad480994978cb2517b15168bf21a9699497c951521ab50c85b92e6517a86a145f90794ad469c54d2eb0b6858652d45a194b50c8cb0e285afcbe455392ab2934967252556b31520f2517a42cb43296a42c050e41c42c3486c052d2a3250f7acc55372718232d2d5f9294345b9ef15183250655b8d34f8b432a2a5a864e613e97ca4689b61865715196609035fc9445cb50e116654545ea52b513e32a0216e6586832b062a2fccb92814928cb5a865360b2850715857a5a61a65183151368a8b332e52b534c4c44e4a808cb3661a2846cad45a2852516e6526a94ad432d7)
(br 52
(br 137
(k 7 11 0x10b4f49da22276c32515227d7a88cb43697a9eabb2925aaec648aa224354db48aaabadb4ae5235cbd8ce544a9522d596575a64952d5f9294f57b810599493d8ca2b6d27a196b5948b534cbd8c8752165a49c1fea6bd3062b59)
(br 107
(k 7 14 0x15724b552ab532c3472524952da99355767a436ae36cfba3895aad8c928b59cad243e52888b58cd3cb4a324a6ab2716a58a1a255533b21a928b59486513b0db48b58888fa22b58ce545f90d276322d4ca31d114a8955350b6d111252b5ae92a25525368fb13e63c1c92c3e6b81)
(br 77
(k 6 11 0x852a50d2524450b838c74ae5e304bd8b857af445afe1eeb232153194f5255352d3191540511aa875479552a65327)
(k 8 13 0x2eb3924b692225ad54889559494d8ce545ea6b6d09d328bf29d0a2f5198a8834656b590a6e66c253525b48bf4d6528c9395a49ca235512a4b57f53272456c3470bd5b91963925465295fcec466cab49254a6ab271a6588d331db649d0b2165f2d288e5cc74bd7f4fd48d32f44ab1c92a5abfc090d214ae8b586cd54d0ea4290f5aca45f8bf3cd6b192064a88fafcea42cb469c56b2eb0bd5b952405a61f7619a9758c94d26ab5456da25483a3335c09154b59126aa117b011e719ac8b5196639a73522a8caf418e330d21ea99d929495192aea99695867e5868e34cbd2a6762247ba7ea42fe6a5ee0494a2a968b58cd65d62322d6eabece5352729ada494cf49ca2294d549a8a994a22536339511594a224e6336d21a8a92dc88f38c8bd8091550d664eaf))))
(k 8 14 0xbb294645ece444a4e1acd48c96a0c6229509f5766a4a93518e85c656a6513a27d5e3acafa8856896521c488c9d131a2afaac541ccba3292d3a865234759d8752d41c63e2d51786cd4aaa6b2912a85cb42f50d38af250ac3157587f17e6397c368ca4a89d5a9791c62a870ce22c953aabc1b50d5a9432862a9b939115343acb43697b15898808a94a9195a9618a84da548cad5152e85fa545ec54e20e24b16e3f97c55a6cea4645ecd495216b5454caeb14e45865418659fc832f8952d47117a369950e1948ae243aa2b7316a6b36537270e649cfe27cd1254ea21c7b32abc27e5a8c8bd254ca2550d3a94d4656a21cbd166af2669b8ac4c5b59)))))))
(br 68
(br 82
(br 86
(k 6 11 0x12ad304fabe4240b0c45c624e5194a945534aea9a517a2511f647d4781dc4a3d05299092923283c7c33c0d02c722e0e71f638f740d4649d5ebf)
(br 66
(k 8 12 0x1254044dc0d130ae5a894cbc87c94a0a53076390121ec71ae97cfcb8c5d6e2e32520741282a2ca48593e3dcb57ea920228b4128b71c4869504a6dc6d218992b1c8b27e7234b398c92f41c2dd89a0989b0c944ed7192b4b39d6989312b8d346398992ce45c7934504c349c939051548ab7192a5a44d012f32d25a9c90392eb68207e4d20e5594b440a34f9525c54145b5c28a82d15b8af28c8fadc81c958e22c1a516d731d6a25aa3272f321e4faaf255f8c707bd2a8b0f1e7130f393c0c63c2d8721)
(br 56
(k 6 9 0xa331c5fd5d2311e6916a6384ea8cb627cd2146b72d451b1c9b1f0a307551b1cb6348a3152b730c48b1c9b2d17e6185fe2479aa6422a60231c51b0cb59cc0c51921618956297e93)
(k 8 14 0x27c61c1c86a32808c32c63630ccf798d183a3c638e64089d9cc9a30cca484c2a31a235cc76198a7b242348a99694243db2b72822077996889a8aaede56990a3244d45206a2c3481a8b1d21e83ca5191076390b909794a55230b414acb7125145111b96d06c24b45badab0a1b2107a40c669a4915e44d7e2a519838db0695f90361bcc68a446298e751f66ca069f0d96192f5f98f0f4788195e3d20e556077515e9d2072d518af0a74792983b1c4fb1451a1e83afcf644d0f252d11ee7da1f2110620c9aa913b0d5bc944a97e2bcb586863a548195f0d838bf3151b18e4ac1cf6186d115e6396b2116ad68b5909630d478952032113e40e42495a23d2364ee1a8cd748390740d2b2d19eb55188ec848ba0ed11d6951a5554aa36d6b0d18e4a9a2434d33b15e4752a4751634d3e3ece363c7c83a032d12187b656f39))))
(br 142
(br 74
(k 7 10 0x49a1442e251916e5ac4998d3f168a32aca3391962bc972e8cb2fe72b116e538db5785b8dd3f5558e44dae1cc3fa1cd72bd7ead0714988d638b74bd7e1e73f67aa409228dd4a0e76f22fcb7c48af43e72d1)
(k 8 15 0x2e8cb9c8cb92ac41b64e2364a2341513e699a971a299d1a4b4d5545c49034344fc95459c8a794b04929b227c979084b8e4b2ad16e5f9425885faa492388c4dc446d046dca58217ea923f415682be422cab44bac4b0b04ab151561465bc95424b49fa877115e55d0436903292c249c6daaa4a17f0323f0f9ada450e0647d0f9ace5824e4a0982592c29cc848ca82811b242c31e83992c9419095494a8315569d457865c9465ce562650a213f256385d1ed7e1ae5d5b886adc4f8e44f9d54224ca70b730e42227412c9d415e9f2c952395683db6c9f30c2bc7d5489b30cda16d41869744d89b5b9a4b88da7560a14a0881d0712b09795845bd1416f13908cba2a2b414a50a4d46919651204e2464b8964a90a249c8424cea8156886dc4bfd049eca58226cc71b6fb06e3ecc69fc0cb598240cc69fc3672b5))
(br 62
(k 7 12 0xbf17e5897436de65c61ec10a74e8911214593f391225fc95622c4af17582550d24d4a76089f4544f98248c95626504fc95425d52d293150ab252e294e5451ea5827519e2bd822acc1a08bf3065233c18d3ebf15ea105931a74720f69d2889f34a141b6064090344d3e2c4ab54885d24a4de440aa65a236af23628a1481b2c4fa1e8f9093520f952449ae06321b51320efb13e54c3e52c5)
(br 162
(k 8 15 0x928c71d62e8d728a2cc4a5e422e2eb20ec3a4ab427d6e32c935594e4a55ac12baa4875a2c979090343e4a2465ab118e6c9b64885d60989525620935baa4a1196b10ba43b042b1514e5b8cb24a9712e4fb049158994a08e25258224ca79c8c7292c18a8559c428986ad18739908a911739808710b445a9b912733d94ad42dd52216eb60861adca7292b534856a7c63982ab13636ca97589f6badc6d95ac31c84dad45baa44996e40d86ad28a14548b79c8d7a4941227710baa91d661d264a10b794e549909215265a2ba9ac1c4fc3e52c5)
(br 72
(k 7 12 0x214549ec505a2274d15589356b2c9392741d5607228a1449c55522ad5ac715e155565c541168853a8af1c857c953a0eb2524a855095ac30879ca1a31e322b62ab515221a93a26af4f8d74652621a9f61b140bb3513e929b496a55964d46d618651b58ab1)
(br 182
(k 8 15 0xdb18c9d1275aa2aad15643a54c504fc555a6293513e94d25825d06c9c56a6292960a04a69290c4856094d4e88ad255a628e44a865b1cc18aa345689f2d60241e3241e2ab121a126ad30539216a69212c6725118e6107a495a8a32c494b04ca3dccb42d0f20e9cc650d4a90f27ca0ae29cc3483ca58a12960abc61982932769a8c194b2cb8b662a2d20219c6e1ccb19f91531652aa971235412c48aca6764a501554524b12a96a4552a62a1cb5a8231aaa94a6e4e304cb13e4358e27cb121a51cb85d237023720260a333f16a6322b5522b2975831ad463c5428a144fb158655490da44aa2b893651918b298990427d7e226619c4499868518686ce56a236af4a58a175421748396b395894918689c3431e1f2909ba491394c558269)
(br 52
(k 8 15 0x305552af2916253a1c80a0627e52478c1aaabc839035f98e6790d18247aab494a5194064ec30c52c4ba4b4e242b5c27ca4e5c6e3ce7e42d1e4b6aa4f65229294b0453c947116a85c585d4944969294b064eeb0c557925588b1456d22d6326c95d94cec49515b49b2316321655d4852b36e53130ea3289b25d6e21d4e1648ac355e36c953044f8cb252c28521a25489c94854fafc9297ea713e30d0aaf4e8c1508b730aa4a6a2561aaf2858a4e426c939c93942c342067a4d4e29c90b2918238c556a315152022d4653161b3921a8a97432a6a36c9563a91ae4a57e629194a49b5a883b0ca11a6b1292c592917284578aac52e8b72c4c524294ad69a2bcd730c6ca3294ad457b150b81)
(k 8 16 0x24d034b47da14d92926c880c0d2d3653655549684569445aa2b292c55e40c639a2af15a5b13ad943c9c1f8ad4058624a60dc5a11f7292c55f3b26aaa90713e9d96c56962275211f8c12dc0c86a428aabc93a485891b1f24aaf1830324c62968c52550a1029d6cbac249074a58a16d4d5891556b5ca692546449ca46296971429b31315a3169a2175217692315258c9352d492ab4928cb21542569744aa2a2d2371221462c6449485a4a33d128824a5465ad4c558839a1486a2a46d245693a428755ae2442a4a2362b692268ab66821d4548ba850da42a9ac5948bf31c56c3c21c8d4a8ad6d8ad4f9a34f18a4a96241cbf43d873b0515a8512058a29ad35884fc555ad72aaa690da08c52c492826d22d4d92c67a5c44a9744a9448124ab17d86badcd12f2c5a992546c4cab81))))))))
(br 84
(br 142
(br 86
(k 6 11 0x1051ad28944398e6b941388bf4083135c7da07251c49112d143f91fa09414692247c932528d2444b1510248ad41fc6b4bd8e1fca76089f5f89329c35a34395ba142dc8aa4eaa24e7a23e57ade8295)
(br 96
(k 6 8 0x6d2261b48d438fb450454384b894fb251665793625cfa21d1b150a77589327d362ccbf1ee9317ea7438533ac9b2fd5e284fa85)
(br 146
(k 7 9 0x692044f8a340d0e6d17e519f4508da8d17e5d8bf3888d5b8af2dd1b3d90f19f03518942dc911f47a40eea2fcb7a2a945053d678d34f55e4f541283a92e3614658e53d3d4656e0ce57c3cf728240c3450ee249e82b0c0d7e85)
(k 8 13 0xfabf12a2557e5ae246796a2fcb5ce9748a8a15a9761251f14b3b5f9c48790f5d891b3d5e454a54ed7e126cf5ad840224dacc4dabd9e0a5d49249fc3d3b5fa1467a1e204ab5f8c733cbfa1a8c538f729d7640c81e4d0f12f3b5f9031eebb2d4b11e6bf51cbc8c91a257120d6952e93753ec22fcb51f695294e22fca34286d2344396616649a1d2a5d10e498d7368b346d844f8d72fca5439c45fa7e85ab89512b891420d6870d6af4a97485a2644dae7594a71117c4ab28cd84179ae4357e34d3d8ca168621cbf0fb43a54a797adc344ba2ccb5b08a0acce22ed0f16acf518bb12a8a96acf3d8cf12b4f3441a52a5acf56e0a64d93b4a52d4f5662cd6acf1ae9eadd0b1b))))
(br 82
(br 146
(k 7 11 0x711166923420a4231a7b349021a5223d0d21c4959a307a090740d71aa90744ec37511e3d8b3469022fcfa2cd1f38a749d86b2cc435a66ba0d6e136d73aca0ced276388bdc5194a56124e83d057e850b728c68a42f3899f649d218193f15f95d060f2d09f81a1e2fd3b17f037992120686b1c87a1abf428fb43d6e2fcb12f3614a60f45)
(br 150
(k 7 12 0x20c1c5f9ec8f27693a8c16ec246c29a688451867478f33d924418951f43e9063d926c21ec8fa69a44787334a44ba8528ca046b97e35de650cd7518c7146e311e5fcee0e8d8d71ec2fc9a8709a2da0d6e710bf2bde6276c72fe5e243012330b5b8c72fc5f8fc959ae6b277472060e33c41ade3685)
(k 8 13 0x33eea3527e8d93f46eaa666ca47e8a712d291d3446eca46e9a44e8a85069b093b3891323765236b54292f5a45ad54a0ad29111342c069a312bf41c10cd7b19a623d079fcbc4297eb7a2c344ad277b9166984928c2fcfa7b256850d77b8a2afe7e6993a717989b35caea8af31a6a3978690be41a14ab97a55e3e715b842d84a0b449b4ae372110d348af4bc83a1eeb27e50d2f5ec4c1a55f270fa31c934293aba96b3ba693721f3b49c9da8c9da26b734aae913a6aeb2f26e9da4f07acc6413aafa691f4ecc4c1ca2c047ba3641c4ed5c2fa1e3e41d2621f9d9dd54e246d9d6246360e89a034d1e68986783d150b29)))
(br 87
(br 72
(k 6 8 0x2b4f3042c519e950cf1a28f0a13dc1cba33e4a5055b150be9e941868c78a85117b594f63229ecf92889bcd0728e79bdc83c565a85)
(br 62
(k 7 11 0x8d33c928973987f22cc64ecfb49c8d338c509f928944693634d2f1510f2d2ebcc7597e2ed8a33c9719f2517a67c54c5798cf454c58d9ec5891b49d8a0d48d1e68d87b839762a36ca09275faac5da364a8f0522ae8e33e5e27c878388727c4f974599a64a2f50f8da149382ede65d5592d24f154d57a4b51558893a8e4bc551ac1)
(k 8 13 0x2e2c494d41c3db1515949074068221e3394480a5a31e4a4513e5b9e683977028516d15cba952529a9494a62a15a7319e7bc0a343390e2d08710e4507a1fc8712974399068d9284f9744f8732e8942eac2928f460cb58a0fe0aa3425d19479421ed365d8a858b1a5d56e33e5a49059439752a34cd70d689a6cb3126832fc60a2a203491a7294845ec672a21b495052127b19d4964678eb4993ec50f3438835ba550a690479762a25af36293a10ef30b2b70bb2ec1d2a41d0f0e6624cef312f878591f63f798b729e8e6942897c545dc1d1b59)))
(br 147
(br 72
(k 5 7 0x2f50116a638cf31e2a6a45e60ec796d0431ccf8a8c596d641450a9e8c5968f741eb319)
(k 8 15 0x4f97c798aba7cbf5924a2fe7e1c51627c8d13e8b2fd145f9b63cd015b91a13abf4f9a45f98a31e2a2af49968f390895316024963216e55d7e852929519eb519ec5ca8bf274952325f9c48d102388b479a3669b68f31e6838a728583151e6a6ca42dde631d82a6cb483c66b22fccf1e6818f355cfc79b4c83a4a80b04809e65064a8b24a838f34050a33cc762cb68a8711e3ed6e464c57984fb148ca7a85ca834c1eda20c7db4c86a0f3f20e42a2d2da2b5c1450a315292d49518267db447a5a4652d79a36292c592ea4d24bc3ad3f071b667bceb236c869e6d32028689f2b62a92b04839e65264a8b12b35d0b2da2a6c8d8a76096228d8a4bd256390341d7e10ebd314c71564fafdd63acdb24a97afe2633cc131cbf0f779a363cd83152929088b96b1463a545599e63c95362ac8520ec713e55afdae7d))
(br 107
(k 8 14 0x62a044a98a71080dc483d050a5c5293692d2824b5492ba146d288b8914b895c38a7c5a90d42d04ba4956245d294050d469046782ea7c93628835f86724c4f94d679c60e2848391490a548fad45a92b9514f4a9195a9134662a22c8d92ea56e2dc9dea434cbad49144694f5b98f1525a5fa548d99ec5478d31665fcfc7997e37107130c72ff2a4b541d49645964a2cc9ba68bfa08bf969c44b56e951254fb150a6908b5b91e0656a24c8f62893568f33ec6297f07408b73126734cc4cb4da5c422e2486a0f41107a08eb34e5e05428bb15a311255d8f32dc326721ad31e65da2d1b4508f8a8ad4958e435a6454b5678a323c679c449a158a9117e27d8a33ca13648796d46234cf0b64fafcc716296b160e23467b64978d26ccec55cb51e31451e0e9f0ae41d1ba0aad0a7d)
(br 137
(k 8 15 0x27cb71834521e5a8f73f89d5f9294f85eafc4f8b6da1c4c52542156e3153e410da4a8b6b223c47afc4fc1c208bd368a121f254686b2160542ade8a731ee719a62fcb76d8d32eed22fc5fb6ea636e7a3ddf64688f17abf25c6997e9f759a46292a144bf4289527cda46929235190e22db69214a52d1825fc5490a5a2f4c18a8648a8ba2dac8db34c47afc5f98a494c504da45f9ef3d17afb1828d348bf43d0710a2172a351b643e4a8ada480a0f3d0d35bbec599a641d768da2a1c6d97a4bd375f89f2adee176bd83850d14a18ab81dfc9793fab10b6954c4bbee2e9b17636c5ec1d1e4b9072ad3e2f4d37b8bd27c4fcbd6913e1ed2fca907b48d48790392a0f5313ea35f9f4688c5478d37b8d34b8c541c62c953e91)
(k 8 15 0x10b2033745d2f21e23e1a4366a2ae5bc3c8fc1d1794883d147d92b048684fc3d179488f4a44fc660e1829f10f079290720e5fa3e5e41c92afde622f250bfa2c8519568854949092f87d156f3f08d23f810e260d64821c45a2ec92afcd22148f304fa9d17a8f86dc957e3062e54ca3aae0e494bd5ba2c47d4e47d2e21e0e1a56f1b18243cc5478c54b879ac49faf48faad7e41d8e2fc3061e5d9a44fe1f591e687d156f3b)))))))
(br 140
(br 88
(k 8 16 0x41a2a9aa1a21cda9107aa522213522b692d529258ea044095a9d17e23c9a245155e9f45d869a054a57459aba32e1a1fd7a9ad34ad495224953a0cb1ecaa328cb30c448e862ad082579752a23b1126b4d22a5d13f253e8a44a83dd132a90d20a542aa76da4d51526a95488658e845176812554a177252542ec54fad90ba21a28ce4ad0913f8e65d4a93a21c95274da2556d11547935b6954338b6a526b1d409250c23660e6718a5d26a9298aa329a8aa4a8f3e864b298aae8b532cc5ac895968952ce7a116eb2bc47db486c74baa6a4d58a434bd5aa44868953d8c347a944a9f6722d461a941f53e59c44b698b39a68550ca62a048995e951f4ba1b48ba6a9111e48a74a491e7d2964a69)
(br 72
(br 52
(k 7 10 0x57a4c359767b9134aa7c5388f19c85408252161a314c74aa94838cf27cb230ccb86885314659750221c88b3c9f4aad47195e4f8f71869f0ea4190aaf7990f44e3631d963cc9b186b524e89a7c4792aa583af433ce2296225d64a9d)
(br 44
(k 7 10 0x2d4a722aad16636d5a4ec4442a235918643e2645483b3a8510f5ad36b23149f88af45797a43d6a44d5a45447996b5ac8ad889748a8af6293a495152555a5116a2ad314b50a2d4ba1964a36c198f4b5126652555a81)
(k 8 14 0x2543a8952e87abd08f528652d4ba9295b7117a254ade89446289d0b4a509a36af4e21c50da68d11eeb52ed64898c5868da094b55ec449e85a9969a2d4ba928b51955a810334aaea1b49524a9c8b4878a386a9487a26bdb893d0ea9ed3417e7a5d69aad1969ec95025749529a4ab148692ab51b6ad16da69715765a2be7abd8889d3446293a2d10aaea1a4aa948398644ec23df3a1559d429854f52d8887d25eb4a5aae954b48f44da6af6b22904a3aa2a1865b0eacb186629342b49a854082eabcb5102c52766a30c296b32f16a61b6c65bde1a27c9d368f72b4272a52d51e2bd36454fa56cbc8893d878a344c8783b0c98a270b07d3a9137189b87a7d7a390a32e935537122150228cd109a812554a42c95568f344c61c1cf75e9254d53ad9)))
(br 64
(k 8 14 0x1152ac9b0fb27147132262cc85cc4539a50ac531229cab6891362a5432cba24ccbbaa9a1c5751274d087aea9b1120e938cb89db461a23812a8679c4eb1d6a729a4294d596229f18a9322289a54d23de6221cceaa2f321ea321e6b855ace7b118ead45a9653de62444cb1ee9316a4aa4a85217758eab4308bf25511227812a92509f5a9c44b57e85254d20d511223253e99d44cb2a154d2caad98a74b29659885a9d45a8f4ada684fd365a4b4bd24a4ed5a850e24b4552d94d5e864928f728e9a42b64ae9073de9a929a722624b2abb11276ad111a8c975a5742ce2230db3511ee41e764de234d2ca618c7a6cb6ea4351317a938f342e774d2172d9095114688cb52aa5)
(br 56
(k 8 12 0x41d514d489aca28e2a8526a066b213e51c4c989469b5ea545e9561868b4b88b1ae8323d3e22c47a1abd4d8d70ea41474358c34b9a50a196eb0d2938cb758cb8ea1c98a6d2ab5175c0851ca97512b953128adb45a3dc4dc2e624a4c4a563aad0b331e22575758f92131e5a2275d2732d21e43ad57a34456af451c850d4285525a950923f0a6d65a26961a850614a90a9307f2a8c71d50a23c855aaf4525752d25a949846187f21d8e5d8934b95423c875ead432254971661fd116389f4b9548892e8513659ad4d2a50324a8854d5b230cd72227d0bf2a8fa4d8594d5875922b313a8aca4d112b24a8a4d91686b2543ad254fafc4faec4dad461a4a888d767accd257486a429f09314b454a9d)
(k 7 13 0x89c7494ad4bd23a751f45ea544f8fa9d2625a90b43c21c85599154a18ea54a9847989b0a745a156a226bd4a8f744c1174d5761e89a17211e6839ee58626bd17663a554a43c92a9a9f29a92a2c954e9a44555a5745529a24a14279d4ac9f54a2b4854e8494a8ad0a21d6b2988fa9d2c8ae8fa12e094288529ac310a1c9b27b476e22da852a32594a948ea722951dc4a543e83952a74c2d1)))))
(br 156
(br 88
(k 8 12 0x1f49109a489b4495353e91a1113e489454689f2ccfa244819f4db7909a27cda1b49f122bd3e8551b51b0117518b6d3e87da2d244352a2d4950889119695d488d25490a1a7d246f222e2ce4a7da4b644345d623495e42f4af80d64486f31d4a8b327c410aa96a554a474a2a1b79524368ab01469246b95e5b63a4354a434fa5650d4b51d0fea524a4a9f492a1a34a86d656d1971d4a8d93e8472223c36b146518d578056ea2aabeb234d22950ca4a9f457a96023132734cc54d490a1b6d17632cd63ae8e619f69269)
(br 72
(k 8 14 0x4042b4aa26a942a9ee87a0f252aa52907929d4628d110a9f978cb6d847a94c57bc342a8ea2629f629b46591f3a8c327d8a4056b3512f2db27c487545c93c3d1fac917989173130796847d657186a22bd0af2e8a7468a7166578872ed3e8d628f71275950a9a98a38c574aabc71a4e3de1e9f5e89525e4ac35311971d5a845d1b2510a49eab110af818c3538c77bc755a590954f86b2544fc344acd55e21b2f21cf72554e18663c3447a554a10e4fa55351866292b0d5a8719e645cf649d0aaf12723a7c8392aa51278da3e8bcc449e368fa2e2bc8f26e0f2d0f345d5e47d274fc357a69051c36b243f12a092d57459a554a0ebaac44839ef0d5e9114755ad9)
(br 96
(k 7 12 0x2cc0481cc488c744f96d1671d5789f6196d155450e253c750e9484a4829b0b298a3c8e91d22f0d20a7c721865b85bc3526af21a5786b5ea6c41f322be1a2bcc5a497a9f13e618c3868875ea9cd28515653852474c33484396442936695e9f4ba8889650a38ab47595a619034d95e495452889b11e21d669f0aa86abcd28d)
(br 108
(k 7 12 0x12d05588a5b5551475a0e26e8ab2a142eb114c57a9517a27e7e26d160c338d6531474ea49c9b4c52ab511a3ee6245d07a287bdc63aad0c78192d839258790341d0f2e245256194d1b6a4a98ac32120e88af4b8a82953090f40c479ef5d262bd1763da54d2a5)
(k 8 15 0x42a949a83d2343a8fa469854a1d42951a61568e4308bac758923b414a87521442ca44aa5a4287519682949454a1d4494ea429455a4908f3e88d4c55a590a35e863b4442af54a2f56a2155a12946b1421d2a10ea32eaeb3eaf45e89548ce64350a43461c448392b88dd45b97a850c38390781cb54621c8d2aaf707f486237521a7ba1428d2b2d63883c0c4aa4311166bd5da944750e2550a27cea11ebd4354ab52ba8f9216590a5e88d254a2295254768255652ad248eb254255d61a69f3eaf46bad4a29298eab4b231c2153e1d4854daf43f90a40d11217169183f92486a42856392109481a235d10639cb4909244995576a510e1f71d2224fb5c4fbad2a214754d88352ad4d271)))))
(br 148
(br 108
(k 8 11 0x12524a75234929f443d66850aa62496d55453e88744d452231542af483a3a41c348aa7122685c495d5562227b0f10b0732b11a6ad41a4825562264483b4531a691341d112634d1e683d151d4287bb448192a9468a3a2423a9854a21c9b14530a950a1a2293454598432d0e59468f70855bacc8ba7c52a2d4222cbd05948516638f74fb5c4f91a8ea1c6397a9b38ab4929134445b97f0f5986921488a0e714f91b45d1114a92c4d1630c38ad442afd029d)
(br 64
(k 8 16 0xad22e7bcc4aa93e5552d61a945ac743d913142f7988a106b4fa1c4f942eb18a9ba28852d4ad8e851b04fa5d087ab68a284fa8ec84304fa304a18eeb4304ada2a623463b3d1f62d4aa8e98518a5ea853120e8eb454a27c50b5c50bac5e9f45095a872e8a1514a2af488b1452ab64211a439549a98a7d21f1dd68eb17a87222d79e9245295a689133de621a23d274c52db112625098a851766296a5ed34a288ab4d0a5a93aadc88a513b4923aa1909311f487c775a15450a0f454c487c767a391f6456261a68516a5e86531a28b32d45a90e9d2a8c38e82da74fa591862ed361eeb3136bf4f9494c54e0c35da6c3290aa75e8d350842a9c53a629b2858a18a88a7c4fa4c609d6a70ba43d07a6a22a15a8389544d4e2b522a854e8712142aa4a8890b91222a6c854a69)
(br 96
(k 8 13 0x1346511e38a843a97aad0551c4579fd7a7d26aa495d4d53e4d58e8d0e6114e22855a524a118638838a4c599269f29c824513138af50a226410b53a3dcc310adb31c8a8e21c68a9aaf4fa290731ef314748eab4b53a8da51461542451366d14ebd42822d153528ad11b4228da32e6a9f262c746842db468d65314e8e44b8b54f9434992b494d4ad43153d50e641068a2760250e14da49c75a4c5089b5789d75a7c5161e2ce2ac322a92a36924ad1522a62a844dad4619368dae8c713aeb09f5091aaf21e83b0e6a44c439d44dc545994e25ceab527a6a4715a841a290f8aa1444e8a1c62a9a9f57a69)
(br 80
(k 8 16 0x35ccf0d72957644d967b2baa294b2f0da90c744d61e88b0c1e831389312e935494da30caf3e8af3150a9f24a34d0a214d30da71228871684552acc3f83d3a8da23c872e8a527d0ad108298856a5d4a3eaf4568ea2b51a3e9252e95914a569849a9748ea8a85176619f5b60f4b5067228ba85196619f53e29426a34a29748e91169913659868507f4293a7d598a55e8e42297a21d6a21d21528454448ec94da4742d19daca42a53892130a450b768a950a2ecc322ab326257a7d1a085d69c42290a7f234fa490854544550a62db456d1482404929e71313557bde62197856742de1f2516aad8e96422b5a20eb54d4e21c4ba1b73a1871524e4dad496b14aea96220f467ad48794ab30922dd075aaf4445075a94a4f58a8ba685930a629666d13662d248bcd64a69)
(k 8 12 0x362490d290a144ba3e576221366942ad41a5314d89b22c83b1c55492a33e824dd69f1d661a8ca28d334a6d0abd10a444d24452d1499d08a2fc62690a318904cea2359ae9855b45d96a639a642222871468f13e8530aa2aaa2baa32148228cc2c459dac8a447a0e8d9a57aa504fd16425157a22aa2c84c2914a2af4522f46b9873112f1d2cab427e420754a1548fa9489c545fa22a68c49695d8ac845b987353487d0aa429a42fd3e35d1675234b29d06a388715150a4551d28a8e9c41668a8d115ca89f26cc3a2a6285568469849690a1d421d46712085bc4d0f909241fc7b4299d24cbd4b434c826144aaca14e229529851f5254b4ac944988fa752341655e3924a154c2126a5388a53ad1)))))
(br 164
(br 108
(k 7 11 0x6148fa5f9522e61d14535236592748e0e35c4fd654597c3432ac28fa563ee86162fb6593b26f754fcaf83c546190227d5a30c6ba4e7d5884095430d627d4ec944a883c551718693c2cfa45d27aca8b2d15a42d15a0ab331)
(br 52
(br 88
(k 7 13 0x15e9532c57cbc5ac1c4a91e2560e255978909b869154b53a19461c54fac1015752bf32abb4a92756485a4f955a89b2164dad44a956aa34c95aecc38a893bcd3b62c448a98a1d69726cd7408bf35c26d06af4a895304fa5d16a2d5424453a3ed3426d2e30d4223c6be049a93632ea53a274c11826b9151515e65314fb25)
(k 8 14 0x5850d1365d01b4d21a8ac9453c86a2b75187612489b314ba2d69a18aaf92bcc5d9a63389b2e92729c57d64619f56d6592726cc3314f71124e5d89f618bb5ec1c6286d618c35797a8f10e21caf3a98a2bcc31d68a9d56a11e9b1662fd3eeb2864d98aaf12e5793d53b0d0a30c29d86a11d621536bd3e88f26c4fa4e870db87b0d3a2ec87142c30aa7b90e31e2aaf46b044456a538b529c60b6c83a4c21d7e4c56a9f7586514ebd314a116650ad44957e9d6187baec834ac60bcc60a62c3183271424fbad362cc88b1488a1a83ad5ae81))
(br 44
(k 7 11 0xd7444315d643d07618a79e6839053157d64286b20aa9f428359d4ab24d3a3e9114947d2da10a9fac96da0c9d0e0aa85085aca62751267d5789ec3c2a8fb111319a8db8ad643ad0586c12168a88bc0d0d17e9ac2dd66b85fb0c6096aeb13ad712a628c335e1a316428adb48a9af312a89715a60925b8aca9abac8aa424be0e9ab0c56b5e8a1d6c107353af461a74fa81)
(k 8 14 0x5fac440a7c98b6c8faac368354c44f98b45408ea4292c40942254854f895285565f1561764792d484f69558858a5c9f16a8f22286a62954095414653a057a629822f5427d142204aa2d68a25446b06b228440b04fa104888bd409546598250d646094242d14509827d75a1c3a95a4c47d10a49cfb5905b11508751f4baa35820c220c5a1fccb2aa544aa3562af22a1455a11485a1467a1e83d643ec454235a4521453b142fcaa1d4c53e855a2af42aad442a8aad40856c9c408fac71025648143c1c2aa8aacc3d8216a41caa810aa6d11e8d58b0c2d6225687d43c8aa0e8118711508c51045d90e25502368b3469545dd1562d7))))
(br 172
(br 44
(br 72
(k 7 11 0x2ecb31ee4560e33d07bab3abd2346890b4bc5ae7486a5b756583915ebd23b7523b9d798af83a142f5e64ad96454e217a9526ab5ba8952d507ce97489931798f323e5e10b2d83d344298615f275e92715f2d4f4bcd358a4553b11)
(br 104
(k 5 6 0xbd514429f4368af42a848d12d609214b50a154e24d69a9d)
(k 8 16 0xaf44c57cc441c751514e15f3d536223cd7534aa2dc5ad2da4be14b2933c2e444f94f018e9719693324f915e62a456628508b5595e21d4e4d5275e9f4a084fc9e6a44e6230d278a95d4d65a9d22a3689727f0a484690d22aa5436a358a10e9f0c34f9f4155d6955e9213ac32d86751d642a556a16a499a427d7e752348a911234d22a8b7398bf3ec4c214d255cea46b0d3a7112f5cd6e36e2e7ba1e838a73049e9214f64e97adc71a2295c5c60a3b0f17b0775889c3c9388b4461ee319f2b23a88cf49ea27076182ebccc12434d10d5b8cb4f9035586346b8c79a5e27d8250d2fce9214be9a25c97d1e234f10a88cf43493520c1d5e0fe4e9d48d22a2e87a4e9a493a7a276424865a2ccbd8a904609178ad14468b72cc26b3cc34287a28a1170a851854b5b67560c750ea1)))
(br 108
(k 8 14 0x951f49109ea55624f523a927a96e4442a2a1d56a4e9c44470ac89a95e562488b6974a2a3a855094530aa2c8489c544296b1d1f686cd48993b2d38e24838b6c854a255354e9214d4b75a875af44dad489a6a96a74e226ad129441e2a4b622bd48883c353525e599134ac544aa2b2d50d8465a5e6a6222272b1d7472829ddb41c4eb5d1e745909552862a30e6a2149ba6ba95e45a9c4d18e90b44c9acac68de46996f5596dd493a82254b525f0d137bad764210b212e30d3463a2f48ea2f6523ba52bb955566242cc323e7ba8c7badc98bce6a254a51074ae5483d548ecd65b9d25e4d5459395549e2243c57c349394b2b908f742d1798898c5d1141e5b4d)
(br 96
(k 6 10 0x1150e31d14eb2898cb58a5a8c5cc91dc29b44f83aa847d8e845a748d75843a848aa355e4ad0f455873510a9a89b44e62214989f443936a18a8851d65abd0e2314b5455424d52d4e862cc489c551b5d)
(br 88
(k 6 10 0x26aa122a8e90dd4883a56037523a8a88ea553dd49154f7231118a1b457a1fa925a8ee45014a9223e9748080d447234d)
(br 80
(k 7 13 0xcf10e679c4438af679ee4919e5d5344aa6a43cf721c61a3acf388a51765ae24528fa43d844a98b752486797b6113775674ba2eccf2be9af309d868b514a5a90f6112e5add4921fc97274e21ccb52e8bda6adc57a9a38d962944aa42e315e530da8aa6d3d9794f45486a42e34f5e68f0a56992f1b727658954559e2d5156198b1129a9e89d9a8c32f62a1b4bd4d4aea579b17a9ed7e5b07)
(k 8 12 0x1fc88e2c0faae21622c712a1e78b137575f9869712d4a88a444b790aec5d8b72cd0a2ecfa3cc33a0ec72ed4abd13e34cbb52b144290621c854b9212153614367c74babac62c4c33a6d2a0cef308b1152ad47593526d96678b76184aa7c4aa5b214d57e4449a99e65d5c53598cb33d6a25452c85355da744b57a8a8bd8690d12a86ad48faf49d6590f1970d16a43cf75e9c43896a5d16a86a148ba1b4d798c54344aac3a916a71888af1369392d57af44be1a4aa960e91))))))
(br 108
(br 180
(k 7 12 0x93aab51534348fa184b11670a1848988483d05a2206b128483a265961ed140c94c08a1928915b6aa2f563a2c54978c1c96aaa8889a868a28c5ecbe9b0d2ea625618a887b442fe1e9d92cd49794a44d3a44d3542e83312264da9e9e832a05625c481528a09655b1d)
(br 188
(k 8 14 0x83d05715748f90f8ea622862a41da3532c25690b43e9e3dd7e4952d8391541da2554c2c9489c542c6829ec7438a172d4c5673f27a759115b5f6194bf13a5fa2cd116a5fa046b97e958982abee2a3dcd12fe161561f2115597a4e4dd1f4f6420a5a8b322975a81614a2a87219295144c589433d47e3a2ba28e854198c0c474a2a056a4a9252556253551245314ec3498846a62591c446a455a4c52a4749122283a054ac7)
(br 196
(k 8 13 0x11bb6cd4a18cb86893bceda28410ab70a0e2ad92d1451e565165e9aa5b5d14f5a89b4e95a5b52b43542294752b7225b5a34d25a4bc38b232dae92d25ba925b9127e5696a4e9c6ab1128e456869faaa52d472be2756f3f928a525f2527f0da690f1f6d7242eb53e6a28489ea483a162f626a59690344c89c545ec349094b254d52da2d844768aa68d7474a2c8e8644d154767e284d19a87bd865b710a512345c2b3a476da256aa24aa55b45ed16c249493c548aa05a3410551f4e21634586842a8a38b450d14249d4a4ea064a5166a20535969131c4c8a063b51)
(br 212
(k 8 13 0x16b75162ad13652c952d23ebaa4b35342978515694fced74349633d25a17b7529e5d6a7919e895436ab112aeaaa36434ba2dc50a5a5dce92111b1d568bab2c90cf50a164aacb623711224a8853e9954944dcb54a26d155a99516f254d44aa6b2d4e8caa94b52749ea5a952428a9c596af492c362251485cb492cd7422d4b6a95451f43e94aa126a42e5a91b8d84b2a4a296ba2448d96e9d0928da94b2ac28513e52c942de6a53eca4beba42eab9d3499d21b612fb45025b08a2bcd5b5d2a65ea6b55d0cc45ea062f4a25d59d8682fe077525698a1b9d8ea5a684b1928451644f9663ae069524e1c67a96af43e9022cc362351)
(br 204
(k 7 13 0x2745353b610ea15a716b871a7941556265529a27513b092113a3087538d84ab952c2aaa6a4d561348954445b6d2c25c61a5064a4465a912e292a5aa0861a1525a6941aa84ec96a27d2a226635e574d90890d84d6d464a1a59124f4d2eaaa8d4a0aa32596a94505515693d54722594e22b55168c74c69a5a692fae9352142766b9d4944296a9ed34d22b52517a56d34a6a4a69d09255745697b554d68331)
(k 8 12 0x1372fa56d153d30a35ca1c08209a44ea07234d13d2ea9e93daa9c7024b499933cad3456cf7231117aa694555d4db6aaa1a41c97b4d55722674a78b77ba7b4d0bda6af7a6aaba1c0cc4b68ad2c9c19892524b752979d15a4e8ad489038168d049090d4f45d22a9ea16ea16485b22a08f39eaab1d4555a88890a869b71122429254c5354e89ac349acc5155a9174852524ad6cb54a4953d24bbd06190a9622262bd2629516a2f68b0d1a54ecd74251496a94a294aa1246e2184950d18aa468361))))))
(k 8 17 0x22b115345d52a8a9741288a9ac944a9214f48ecd4a5316ea4768a29445316ba2f489aee2a491b64f89f1646dcd55e3ad163d226174954446dc957614ed30fa6712a92c6d2e255166d12a26adb1b64592a7430cea8a8cf4a8951672521b116291344459c954d4e847c349552893cf48d8ba5950b3133a49e9b0d107b0c557a9122a11b2524b3162842cc54a1665f96492cc53a2943d24a6d27542811a9aa935454410bdbac04924d42a8a488a848a8fa4106d8ec04ba4869a11322e1450c8481cd64ab1127428c588862d0497a2745868810a797a1489d548fa2f4515ec59890d2be6a16481b2aa6a2f9961487a9b0d32a98cd64a2343e9144989b29c52614823ea1453975509d63ac1)))))))))))),
    (br 136
(br 103
(br 135
(br 142
(k 7 11 0xa1a8f59132a1d44c2a874d296a68bd1344ce04a5b3b1ca39f64667a17351928b529c52bed25a1c0c3a9225f56227db2655251aea1e04929b2a54ca72585515ccd4a184aa9e7a1f6e330e6f210cb819035f9ae2d4954d56630d7927b338c93d30c65987871ae63cce86545352aebb8f8a8acca5b0c5ab2c38aee4a32d0b30e6f3f)
(br 147
(k 7 12 0x4ad6128e2475a94d2495d44a392b40ea32528642692266a240e4a3962b652c64ae962e6a252d0b273ad4a693351862cc9b10a7d186639175997b9710b95a0e59e6fc3318a5c24b9269032a32b35c9b2da84b2ed6233499488335ca8a32b317ae318e72a6d4b4d)
(br 157
(k 6 9 0x544a4c2cb732255d43b6943486c2a4cd47da6e8385ac2e562cc61b1462a96334d17238a325b92a40d814a58a35c62a32c32fab19acf43498a4f5515c8a36b92b4f55f15)
(k 8 14 0x2ec5993f61cac90bec4ae7ea8c0c9aaa239521a6c6ca48c34d55e4d42666a7314a9f594c4c8d3a4d4e526a958d86926a7b62490a7ac3207656bdb4a493fb2925526ba2cd039e87b2e5499a8b33a492da492ca49493749a6892da490ae419cd34927a1c5b25ca93350c68392f38d0c61ce231d44a1a9219e7b0b162909211a4a6266e297a6d862cd6b4bc715446c8aa30ce33511659692c5166b72423d91b8ba6daf631491d33fae881cfcaf9e9170b79fad458b969a544a19433d27aa8a334d23264519a6a9448a922ce9ae52869e9cb652564868627536a8c558614e26e92a8c542667aaea9ab52724869aa55cd64525a52575f0a172967512de4a5452f2a339ae8b318ac7122bd9e838d4452a6c5ac2c8bade9b09))))
(br 129
(br 76
(k 8 14 0x4255f50caca9f191726bbbca7c2c5799a54612710d658b4cbc8b6858b330cd77789125c51abce215e451c4873f893c95a61f4b908a439fc95c2c489275c8b5ac9c4489aeef14393b4ed650cd71ae5abbca79ae7f20ed3c08dc5c99a1ad6a2fc3ac648e9233d858b91625092acb19a35a0c95bec5a845459025e92abf3f8b5274d916a4e922391724e86748874559865c9fdde1acaf3349e9b28712357a548e8b527c8a49a5ebf3881fa869124aa1da48eb65a73f17e358d93e942395064a875544d927431cea4e8745f9867f778b90fe7d1666520da6063510ee639d44392a5f9ae61274e2a519a2d4872549792a1d13a3977858d3c77c244aa4b273f8ef8593d18ecd25430a1cbf38892d8c97c2492cec92c9da68f)
(br 101
(k 7 11 0xa10694a9428716250a444f65e18b599f919545634768ec3081518c52d52250cc54a86950b5c1fcd28c8690d27f508692849d38939164a7c6522af1424ea16496a22450762c245a8c34e9434892550f5a5454d50f8625c91122631b94750ca096531f0ca6a73ad2690d5652550c48c66d6123251af19478b546457da44ab667f27)
(br 81
(k 7 13 0xfa7128462a44578e55292a4e8b52950229c9a9f44d4fa18cc2408649293a39589351c49ab145e94a2917a590c3628e523191023e818b473ec65623152748d243954a1b53a1fcef408579d438975424953d48c248e98a185194254a565095a85a97475508a106152c65622f445a12c548ce45893bba831a887d4f4a78d84ab5c9dc1d164eca5cad3ad9)
(br 71
(k 7 13 0x13936492c646993d50eb2274b2122c51fcd3a49b213e918cb342452d2ece52a339ac93d3ed07b1862a44bb9db0c9c90e296da5fc52d1e7627d390836690f47a78b118e9fb3429a1ec6b925a9193f24b43b18bb22c9c9ee9e3bcb946676d713d978c566891284ba4957e3bd0f092c233692394952fea246539266a8c36ca22ce52ca71d8e4a2453920ecd48487a689c95b8ca449db1e5b27)
(br 66
(k 7 13 0x8124461c9c5e972ef10e7f1267116a5cc2c5a95e2aca7619ae334d9488459d4bd5c89ed65494e44eb645a97ab91086919a85d24b2a7b593644597ab91bdac5093a22d6a27448926752f5726309153891508b52e8a2275024d0bd244628cd9e9a6b235ca127a91a48c59c89513ebd275b225c87077539d4bd5ccfc3494d6c90d2f572a5)
(k 8 14 0x4893b2f1433d0c34593a48ac49d9ae95149489654eafc57aae2e52227db287116558bf4b89f25ebd12e97ad4fa27cd74087f24a9a86b97a42971723ea12932325c92b84a1d4a17275232a52f5220d2cd27292cbc34c84a3aa285a1c5aa733d50866964b298a690eb193652a1fc7724b210ea729095dafc48a553a711ae254d74b8a7498af508694643aae4d9488ab2845c9ae9724c48a744e8b548927418a772eb49a2e50b16a5593a71162ef12258a32c534c4a91d35db251c915c8dc489622453a4dc08a3906b1c1c83b8c8c93993a16a728e84a4eef25e4f672b8883b18c5a3d3c668835796393d0c4bb5ed624a7d0fa4e92b0d1225a92afb1ca2bcea9292a5aa842452e12e8357d0c4b906d73189d26aa124aef0b941d0c63a2eb32362bb5d767b))))))
(br 133
(br 142
(k 8 15 0x7324ec71c69734c8d8ef4d4219b8b58fe042acbd489624d48550934a0897779594f45ad354352e6e4cc4bc6c4be5e9e6322a364b12570a61d79ba9950d95c91558e16824658553e6a9686cc34a1cd52db28a1af28539486ad565a68455f57912b19a88751de50d7a26d8e9917a91132b118ea1a844ca567b3f09b588a33e8e90f6695088ccd5222c5190b1ac9a52abb056184e24c8b2ba45f92a9933893c34a0c7c59a67375b8d93bcb12454621a9acdc86a6f4f8d8c72f33f17e53d3cc38c77794d9f86ca6e6fab27e6c69f5729f3b47e86a5)
(br 93
(k 7 12 0x1f565116a190d7da54b512a4ae6e5463f6d0fba1a5e4f67e4d63f631354ea365c52b4d6a225472aca712de7f4f08acacef50ec628c9d39441ad472a9565acb0c3ea6a4f5354a90d4d53d5a89bcd5436194316a55a0cb352cec3484f9d4a5388c72d51e22cb53dae45e93a2f5cab293727f3d5356a4ad4b09)
(br 149
(k 8 15 0x5ad5731d332f663a679911629da62858f7f38c3489731c8b9f9de5465f632829092950551ae93f9e95750c5adfce3a6899969434dd1fb69334bc5352e63cfec61573f22c5aa5e9ecd1a65dd5731e7e4844bcfd9a25d514fd4b3b09255c9731cacccce221c972f4459d4a5428374ccc296b3f29532b927628e9225ea254541ae8bd2ae51ad67a32e5b092d62bf498a8d970ca7e5ca7dacc8a966a5ad515065a5244592fb3186719fcb5a9f5b282a7aae9b27)
(k 8 13 0x30ca528696a2c5a94a5cc34c3a3e4ec86c9eb6b8af466a544bbbc4c8b7b191950c96cdeb222cb32c69e464a1d8ca1919978992c66f596188b25b0d53c7493331cb5accdc58d251f93858b345ab0c83a325a91ba7a96760255669b3747d4984b94458cd296c36393f4253b6993b4de660a5acb354f13652c9c9ba3f091862d54b3b7293b4649b27e29d3b9bb345a93b09b893f49c93d6ca5a462e6c2adc1c619365cd24a4a6b1f11651d3ec69f12d6392f6993b99897d0c4665acd20ea78e9a4a3f271864654b3b26f097291527a77cec4fd8e12f4f9ab349ba9b09b894315d83cb45c8cd2e58f3d534a7a7b3526a99a4e5cd26c691))))
(br 113
(br 142
(k 6 10 0xaf25c919fc77a444cb1c4297a174359d5424a8a11debd4888d9ed626307518e84e5c84eb5422f5224e5624d1225e89958e04488b98d891428912671b2a32f4c88531c7f5b89942445c6d46a5)
(br 72
(k 7 14 0x25b5925aa6c9c77a92aecec66a4f4f109728c37792f53e46464ef8d87d4663e2fcc310a45eb2cd12e57ceca19734f1b8669a4b918b0910daca7a368f899165190bf5eae46e10e04b29622ea9a2e57a524a4a732724b3b2e509d685930c3dae509b58b9c0934938952f4e2425273d8592e50a6317e6389746d8631e761666926458933631df474e64e84a3c49d3b8ca1253532a5)
(k 8 14 0x275090fa84a944a93a4654a8119a84a84578c33346e478c32ba86d0491d35355287d33652990619a6929489b4a532b120e998cd2c646276a58f84dccc2786977c9c5c86758c7c5cc5ec68319aa4a9e8489930d094a4a59d89bd6499c2466d3c57a663158f3bbf8a326466a86e2276fb18f170e269a6b1f212efb1a7c638a346d622c54a24297618c353c90c7ca7c8d1b5791925aa6d645090e57d252918e45a664e27457a84998492131c63a7d7347057b352a5e88510a7527c5ea0d4a21a4aa6a5d2f4579d48490aa550836b34af142a3588c33348fa2f6b19a8f4a4979063aa953231c508fac52ca21e9a5965a850fb35295733912e21d4a15f7730c9f4bd4229eaf4a9414843493ebf2553a2f495274a50976694a8113e52a8422cd2b94287f3bc91a3e47f023715f2910e4aa5ea54c8a7a131b25e55c7d462bd972b)))
(br 125
(br 142
(k 7 11 0x126af1fc9d926971ded312a48b1c38e0445a666692227c916989accc5cc6d2e2858e63122638915c97a24497589349a8fa4893526d2a2e469389215b93565aec5c871264c22e44aa64ea436ca3a562a5)
(br 167
(k 7 12 0x9fce4bb236d728e8fa0c3bd3f293576b93f4bee231e8e55e572316e505362d31b172bb25cc73192118e77c8c57c5c9bd7ce651d3f45c9ac7cabcad07630af488af4f91b2c4a6d0672546561c5355dacca6a5a1729bb692f2def658ebe596a24e44bb5c90ae66b3316e3d8635d93f45cef22dae27e8b10ec72f57245d2b25491b1cb8af55e61e7743)
(br 157
(k 7 14 0x1212cc9113ec7172971479faae25e67a530252a536d2669ed7c1c6575111e4f4956393f4bbbc5798f432ee6b848b1c38abd862bd622cd4b31d334fcd4a395e9cadc5894a25f2bc889139a1a16297abd092953e65e72d3)
(k 8 15 0x1354ac63a1b470c65d89952ce49aa5a91a3648e561de915887d50cb159d0e20d6f4e4b7cae424ad3746e964dcb33be7a11f3f47c63d1ca091e5baec61a832b16a4fe6a4ad41ba917b2ce4a1a6a4aa459b6325a25638d0e7e117438d91b4aeae4849b0e29527e665bca3c6c61a475712b33b689f09b86b344d95e1ed160952f21176872729aa924ca54949df3db1b5c296562452b122d31fc97628912d5de31c7f2ec974d8b53151559686454b5a892b25f392575127e9caa35d27e97cf44a98a2656f2d186628f658d359a4ad1f4cc4fc84454da5ea432d1764d8b195c343aaca41d4a5ad749187d6290a484b1529335ad35735927a9b93d978b527a8b958749373f12f92aba96cad3e334a5102875985d132cd2b295a1c62cf58e4f44fe1c43dc55b4bd7b09))))
(br 131
(br 101
(k 6 7 0x1515bc86a93271765056b93cac94951849865ae4f330c5b192328e4e1ce673b06b5796359e4e2be774b)
(br 97
(k 7 14 0x5653935c4e6b2849765798f7b21263d5c9ea9214d065666f6329aa0c9ca3a4252672a8890d6c9cb34d7b68aea95652a257b16b257612524d793c8ca489b3b8bb19a6bc3469c850256d7a4d5274f89b2ad8f33266a898a2acabaecc713f339a92b21a611ecaf93cec6b94d6296349d6a434c7b28ef2f4c78aa6b43)
(k 8 13 0x3949395f4124e95a76b118e4dcbc2969695a7c4cef6868adcac91b188b5968e296724cc58a5f2b11747243391ca9ca8f6d0d2adb0f636697b294b4946595234b28252c8c5ecce124cd232cf4325e4192363366adcaca0a573993b4c4cd9a849279d890d5d276b88b1fcafa392121359243274ee724cd092932751cb6a673969842ae56d146a0c24abcec58c9e56ab12d1ca52db455906a8d3c4d9a763077d18e5bda2ed706d8693e63ae4bdc266626c5bb5c389af6d11e5cd6499aa2545ae57d3c8babaa4c2646564a52eeb1b5c3f93d3894709959510e3191893d9624353f35126ef117bd88399ade76bb)))
(br 139
(k 7 11 0xa1d2ca5d8c5894b52cec4e88ab0d22252c3528d34dc9c4f8c395a7248e8e4ed76b9252a6c2448d498d927959334ec91c6d862868aa531b4fca4923ada532724f33598b122caf4d9434bc5f9ec4da3c919199dadd76d7)
(br 145
(k 8 15 0x8d8b7b4cc74fd87631635198e4ae7e51d395cd64236a36bd3c51a5631d5631d3657d632a251d3e371d136518a38d91d51d1630d2dadc9c272c3b18c32d6b228e9e26cb7c6e3a53c86d6e4e2c4d316eab24ea3116c309ecc748b1a8dae14763618b52663a1c499938911026c92247542a314630ed646e7e52a5299282619c451adf9a146b11331d4bc4dab6c3d98b44be3629b4193a762f49913251ac451a963a4bc45ac495a3aa361984b5a924beb258d722e4b5b0e7693d2c45946475562f53695)
(k 8 12 0x4dd0916392c9c9ec7ca088f2dd764745aa4abb176c3978b531c92a325bec251d7ed393cec4753b3229cc9da6544bf4f49dad639547b0c9d874324e8495d23a31bd91d424ba49d7f4f8b99c8c709797a4c3e94aa35589ba4427ccf2726e5de7e5ee4e7f127b5947a1a2c8ab1cc88a1294ba2656a4f94d4f672a3618b10a77b1425d1869f53c3b9474eda653d0642526285862e49da19c46b9864aa8d772b1462d66e4b8a3b69414bc39a5c5d93737b198f16651aac97a5c5896737176b9a7951147412735d1324e96b3d16b4d84851966d72832b1464dd8ca6ac7399394314a6bacc9334e762948694a9927b0927aa727a5586351ad439a8656d3d598b11d2a551d3e3b1b)))))))))
(br 94
(br 101
(k 8 17 0x113129899545093d44eba2c527d8897308c70ff072271f1870f12abf16895464836d13d5545bad45ac55d620e81a1c7196a9b9384ca7cfb16aeb0b2731169b898a741c5ac3d8759132748e645485adc8ca9c7193e7dc7c5aafd0e216bf2330f618b7464e94dc74869d64bdc610e285d625e269f8f838ce54909e3f8974fca458a660e24c72b0c61932970ce45a7c8f8782ca5281252749c4995f9f43e93d4a93f0ff1527a3ae2a6d0c5474b718b0729c9f439153991341d0f4d9d48f9f427d1d438c7398fa955092b23ea6b94a4a545b93da4ad50218529254b50fba893f41ec3154cc245a90745461d2462ce4b236a752173d07b9eb1485a0f1584838ad4acc553243c838328b2644761683ad63291)
(br 105
(br 132
(k 6 12 0x8fa9ae50971ccc1204ea0734393eef42c9ec1cfe41c2e8e6874993d5dc5449a3e5da94529074f54242c83cf522c5)
(br 147
(k 6 12 0xa32449cc1d0344d0b1355fb6457922b11b24c8d94f8aab8c2cb14b19c9435264741272a39036ca2a48d628587d4e682365354c9176b2de52543a3955948ef8ac5c8fa465f91f44d3f33)
(br 142
(k 6 9 0x44d413ec9c9f75f2464e4fb77d1c918d94558e2e56e42d7f3722aa096e4cd8e42d154cd7f3f1365f99d554aab0d32999f72f0fa44ca54c90b5c8eb999152e5f71f)
(br 117
(k 7 11 0x2735d13efb2731722c869339eaea851b221494d752dc2899baa94508da3e87db6522122fb20e7789327e3e7d163173a8b90e329528614f4a0b652942d542e6562db7b27e8e25a91aa89129673352523523117e7348d7251c9dd549f3e88fa7ca4a534722e4cd56b315)
(k 8 13 0x42c9f91e8ac1c629768abbcbb8c74de5e4b62e4f5152c64627ac525b554560e2c442cf60631529295157d897aea9110a47cfb8a95147eea5754b2b14d456474727a536eb39272819478ba3f555cd642edde26f0b5f871a646c9334145cac8fa4ca9294bed5e3bc5fdd456c5477cd4c38913986286a73555c8c72dc2790f2f48463a8c4c9debf52cec99a3e4f6165453920e63cf48398f2d2728cd358a18551252c5272366824b6164fe154a4cc9913294d749cd35ca20cb7a5a7525ea3a2ee327a535419cb1496c2c4e6ba9ec7eea21a8bae49d86239a1ad923e58a7a4b5b3591024c92db692d13f4bacca42c51f8b9179d8c723eef18f895465e5bce6ab13)))))
(br 125
(br 99
(k 7 11 0x4248585329d7238f42752b227e9e1dea59d885cb626d913e246a3ae69e284a527e8fabe768492d89b14b89564b549ac86b3669626a5316f712acc1518d9265094aa43151828f922285d24c8bb38ca715ec5ac848ced136c9091d2bba4cf4389554d6da2bcb52ab13ac915848811c54b29)
(k 8 15 0x10f23c89a3a9729c9584ba4c8eaaea62b74f8b89ba56d94f51f4a43dac6764dc8729e46af12e8f9358b93d45c58cec9fc8c518912acd48ba5e9b25e4393d4a5265562a7127a6066a27e2a8d5794712e5791f4fb64a3ac4a3c54a3a9d56eb14a4d89b24d2e20c9357894a4c4fa9dd6b72a29695116e59ac84ad452d7489f2de5250e92257532a72f48ca8a7a1c66a4bd29968d98ad3d5e28d3d3048a94a5aa044f91e918491f25d1723e43abc4ba7c2c9d229652b7898b513e9aba63abb0674248f21c33a9d462c55e4d54711f375d8b13aca894ebb1769aabe5e1b35b2971513656ca44bd1e2e4d4accbc38abc5c90b6c88d4d6528aa7c50a868f838a312e5d8934251eb5292849744994e7312653a7e1ec31464ed171870f14b1f4f89f538a35b90f478b748c9ac3c9aaa71f18a9ea869acbd5ee3))
(br 117
(br 138
(k 7 12 0x1f57126ab325e85d54a3959c8951ce981b08a7bbc61c9c97d46ab2b2ce51cbae75613e9334b5424bd752bc94cb6ab072529a8a395867424af83d244d52f5f947b0955a792d568879592d10eaf838a746d2d54443abdc7432b26194743d72146912861259e933d18e578b3143ad268e329c43b1c9aa42af2ced649d752bd51aa87d425771f)
(br 154
(k 7 12 0x2642ca9255453e85727524e5aa2e3be9e45d2f958efa19972d63ed90824c92b10e7d7488795465122755c87d2543eae692b11de29d5593a9e2bcbf43c61a9f2f9584c957970e2931472f8f8c165436ae6935125e5a88d748b1245725b4b9a4cf42a8ea5256a207521f46d1835d29f2db687dc08993a54b29)
(br 170
(k 8 13 0xe92642ce34968599ca9242ca75c9d4979414bca19872d859414bc61a82aecfede4ad0f2833f49cd1a832fad92b43495decb524e97d3e8e27d0b282878fb644889b282d90fab93a8d94e56a4e4993a52ab10595843e98615e7d5a9c5b229ed9b48a54bdd2294459d5724eca53076d0eab99c8c11f56d216b9a4d445a922284857490b30d7230d2daca733d18238897428715a92b53f522846c98285b68711d485286b5ac83e9c45a916a10e241a654b29)
(k 8 14 0x5ca5b4f322a4d7463a3e8b1b28fc5d0917250a9ca09414b4c24352d3a9814b6522476b53d414ce7a2c31b53475186204c153cf6ea852124a42ae7445e44a8d869a4a4d90c36d23f910e361ae8a72536d1336196a1a26450d2bc692942d346c8e9a8871948a19cd74545298997e265472dc28d94acc89d4586ba96d472a15653b64849d44bebb51baa942d6d99c89cad775a8a9248c4bcac50f0b1f1232c70a17ed92c6eb39484a8d26ba544b18e8991d45b72a50d71c28ef42eead930a52d4450ac65a117392164ccb34923ed9166508b7c2aeb099ea545d932a09599ca923650d133ced6539505618e91f4ad610e341143394a49ca5349ae94928695b64a8aec57a0eb1a68a16042dd43091025b8e3591b31d2467ab5))))
(br 113
(br 92
(k 7 13 0xb2a78d8ce8510a5fa2c21c5b0cf070ce9f106bf3e8852d7154c90b2dd4e42c8fa7d16a313219eea4cc8ccf6c6146a7968429d435b153d45b1c15d0a10e38d0428d574f3e8a7a144fc553221d4eaf2ea45e5a49cc53a8a3154519d6aa30c99428af27c4fa8c93afe2a91)
(br 137
(k 7 12 0x28252aeb2d1173d1514ad743e92661d54314618e53e924e21c7221ca4950838a3a7d15e93a44b33907d2c4a1248559c5b2244489f4b3592da2170a1c5ca6446090b6d14359aa87d20445a854b2912a2bd861f6664e54d8b91745c6451aaa141bac752a47491428833954a99)
(k 8 14 0xef1de83cbc6c86223ef64d4e621d3f0f2c695838aee2e31e464bc90abd33838a1c5495d561f590fa43d1b27e8e16c9f9789922a8727e4647d565bd3c41d766389cc1c1c50f4f122555b3410e24d5153e92299578c31f448c6461ca45795a9952cec555222b7524b53dc88852aa7d2c8853883e966b250ca53948da7a8fdd487a864ce3f359c9511cac31b2a718e8fcce3228caf2fc87a9c9eb1c878d9428b14a8d99a8871ae2a21cc72fcb1cb8ef4df023722a428d65f9154a98c308af8a9b2acd541c4c2a54cc7457a5e8c94946483dec52c3523ca8ef43c8b15a7f2969babf0e4bcc3c8d4e30cc72869b256a529a96a462e4d57b48cbdd64389852cce42ea47490b1bda722564699a089b29491999172646cc74bdd64519558e9f43e9b22dd329b16e97a46af1b24ca448b942b0a969f27)))
(br 129
(k 8 14 0x53d091624c8d9a094e84d449da475b1325a94f3d18a464c529e8e2467aaf10e58ab62e5098590b16a872ae7abf226ae8899f68225c8113e918493b5a91d2bd4ebb0919692baa8afa68bf9a92745db24dd175d8adafd1924f37858a3232bb233270e2af127aa955629624ae16bf25f0fa893518aef10e579ac8ca26246c583a3c9ca32a7a390723c93a9c96ababf9990b272778815fa1ec51598cad4ac97355172b1cd67ac3075968d93161614e752ea52b64a7a12c5a388e9876323a61dd52d3044a94e62c2453abe7ac7)
(br 131
(k 7 9 0x18a55653132964d9572315589afc89adc49d63518a192494ced5e48e1ec309ec2656106c3a193d2c4a59d855cb4a0cfcaa9573989aec8f94e559272d616425235d8d907fa6cccaa88b27d4b2917657972315233d898d907152ca46ca6b3d2669dc5586c7)
(br 97
(k 7 12 0xb1aae9fa1f51123a3a9c5aaaa48d554d54f3d1462beaa9aca4638af28d4e425592b2b0d0cfe43ca349c543e90a0fa71285461fca343d22c516a6092325689d2c95d5c95c9d461fcc127291878992349157ac4419359793758a7a4be163a52f9d92f4f68631d1751e26bb)
(k 8 14 0x3647b094a5e7693183172dc4256e53e5ea31261b34f5ba6c8e9225b8a35f89122f394755eab27a8fa5e536529691b4f4a7c3c9b92a9eadc9ba1e2467ebf1264db1e3a31d4f17f09232a59d94118e9e9230912f3b0b351d3d730b0a321ebf8590929c3eafc389265051f5194f45ec6af55cac5195646ca723ab94ec3fa2b275994f2d4b94ed6e0f68dc7446cfa86d3c21e36454f72729e9b10e3d94eb311e1dd273eaad5f2316218a872ab27519174d94d28258a1c2da5d261468745c55c9c8da52975989ec2449a64b5638751844c96a933156e1f51718f0b13329282c5132b15fc4c4ac9eb049ea5a8127a918492f27b0b50c749264fcae3a4f48babc84a967627c4bd3c63c246ca12164fb410e59cc5c4796e4fad626bb)))))))))
(br 91
(br 119
(br 95
(k 7 10 0x2269f10e4aad43db049c89d898b997a148390a102eb97840bae26a3107a1a2644e9647507216a3c4e7e8b23a4f913ab8932ce7e97045a9a7622e8e2749ed0d864f52129f3585c3c5c94a4a539898eb2e6762c44592e998e869206131b)
(br 96
(k 7 10 0x4e6fab484118b69ca9a41b50a8a899216aa28e6ab9087216b53a84b9d53227cb54e95d4681acf4292ea594093d5042c9032d4ac24c292a5a90923eb59e9298a9394a48acbeaa574e522a4518a728b65a48ce54669b59)
(br 97
(k 7 11 0x2b4b51732d9174e5f62c4a50db134189f23c8d9baec396168a88d2957645526c7092a767a2e5599093d0e6aca750e2746d58c3c3493a4c8875088358abc5a98a498a55d8654e8811b51958a2c424a54c89cac50e42c32ac4c5a690929652a3)
(k 8 14 0x48c2c8cb4f10aaad048da9caea6b170b53a91a0ea8314e812354abb11a8a895589263ec58a6c6caad6a2d4c0aaa89c75092e4265b2a5518a345d1521e51a9c9342851c6c9fc4ca722693458951164a8a340ad43492f44e124263aa1095348b58eac4458a394a32a55db5c505561626924759a786946d236b8d748c6ca533b528fb12f3b10e8b8b145d3d7228cb1ae66538ca0a4b072a25665a55d41aa90b4a547a6a4b4f2825acf6264f44951a46d6a1653a529c4948a396a84b984b144be1222c9589843c753244c40c244cc755a1767123e991268ca056a1a48a91f5ad6485a528f91597c2426eae2662b1d50830aec4093275314a0932d9132278f6abca54a3ec4cc24858a68ca2d72c7))))
(br 113
(br 139
(k 7 11 0x7f127a79558fd6456a4e4d973210ee25c834796334c96a679f4f9332ae3e176c727e9f131d6899415572a4ed135284daec89a7eb25ccbc4653a23c9f4b8ad29576b117642484a2aa1126996385512e759370960a549da122f697938d3999434e636bf)
(k 8 16 0x4bc93a36256473707f93a770710e4255e52c7ca6947ba98a424fb2aa7d9670a4b515554da3ec99b886b2b43aa1ca34089ba3f0923a994ccc0aaafb4a88fa1c8ea669523ea34bdca5bc48e6eaf26e51a7c1895e9193f1f28699cbc7d9714a9469792d89d3ea652d4f13ea7d1c50a264e54a465731f1325ccbebac71ca247539b91d14ae50624fd4e3eb3142588d9c0899ca72a2863a13ac318a58bec50a9eb231d732113941cb8a774761827d3ad99286925f397d927539550cb1d13a9cd64a54cc344f995939276189f2555e204a10c6998e89f3651912b3913f2918e99528a52cc7da7d7335))
(br 125
(k 8 13 0x13ae91866bca5591762ee6e34e3e8b2664a65e878c334e6e8fa7c565422ee72575d2951425192a23d0f23e878a34f9ae164e441d1c89a1e47d075321eaac858a4dc8ea42554a5a9c7c44e8ec523a4ce8f0b3f8a7c8d0f47c8ec84a7a1e5063e45959b1a5b535db1c6185cb1e3e18ac79bacc9c93b5a491d662a12f1512dacaeeb626ceb177631865dd64759af4f9494d4b4e917287c94a7a275523761a3883172d32ee3f1728e48462966b253d722ed512373318a5391d5dd1e721ae99ac4a742d330d12a3153e869950af96b348fc7499a95d23349f554a54c89f102d713eaf29ea59494f12a4cb348f9771d12a314e22ed424ca967227cc718f0753d7335)
(br 105
(k 8 13 0x11924a97c8c495b24368727133266c6aca4e48d33848c3394a1aa691a2e423ad59868d94558f072c69398e0eaa78689f4bd478ca7a29c9919a5cd05098f8992948713e56c9c5ca3a31d86a089f99d6461cec56aa7099bc2c4c87f92a662649d116b12ed3e186a52764fc941d51692d56422942867e2951e9793f0b14a42cff1f639332ec4eb0c8fa2e1b132329ba4699a8693a122bc8b2ee764bca1aed4b30a52d9b59116a5c260e163072cea72cdd6117650d6459566cc7c4593e1fe4aaaac456a7441aee2717)
(br 101
(k 8 14 0x254b3103210b1908995861b132265989524f259089913a99c9c53a666b97f47868bb4a58e49d0f9abac44e42639ca868951b26512a63a1b83242869ec4fd32a76692131c389b3690d31913b2913e99c093b12a9eb1c4fa673f8492f4cc50b1c8ac8491c3499b96b30727aa7a6e394c2186822056a53891a863998f3f4a53219c4fa4e7f2324ca5d861849930c6392e73898ad186e52544bacc33b1d0e43c93c349f132c74d8a6cdc4de7e9f0feb326eaa9379eb1e130b)
(br 117
(k 8 14 0x12d21e91c94318bf61a4699c649397f1328e8594b28e30d3e5dcb49dc960e1b31d226a7d1ca8987551b253ce64e2148123493102b109551e46a714ebb6bc34899394961e364d78684eafc9d87f29e4b0f13a85a53279facc2566627d15618d75555d0d7aad3c5fb0d1630d430a30d21f3d5386ca744eae64b212723665a304bba6aaa4cd4b25c4baa75f8394d267472ee1a44c8f2cc9fa9d1519b2919abb9295b11e21567291769ccce331713219b074a8d75c84e9170d10f409169f132955f90723693c345cc8499a7c83c5d4e23b272329cc5c9ea4b0f59cd49fa8e59a0e52e8615585c4d074990750e2a27a27d3fa3c4c89a674f2469fd0d76c7)
(k 8 11 0x2ac4bd9a26d099188112acd29676bb12f48c50ced760ef3b49b0c6c91658d2d18a9ecfd7652cbb49c4c4c9ca2557626eaa1ad5b0b1168d95646d662432323f331b33b5d883424ab27e8bcec4197ec30bbb18bb99a4f238393b48c9e9464dc6c8b9ca45b0c4964629e3628c7f99ace1e142bb204950d99fa2c9f11b4092a4f8d914abb24d172113f6c91b58926b31b2559764984091a77298d924cca2648b5f899b0c3626d7)))))))
(br 88
(br 139
(br 76
(k 6 10 0x18134c56b356d25aaad648aa1a2d4bf3366a290ca368fa3bc8b2cda64d57ee90b561869cd59aa117e3be2a6064a17e6be0433753411a7399aae4594b5aea1a2067198c71dac6bcfd299a92b19)
(br 86
(k 5 9 0x48916c32fd392da35dd3290cdaeb642054a1b64b1912252521468cd3a8cd35cdab9)
(br 96
(k 6 10 0x1a956449753290d2d4ce42696a3288b25c32a3cea26d3a4951514e49cd47db14fa1ae7524e69e5475a9b5911ecd248651263ae527d25453491022554d5749a864fa066b319)
(k 8 15 0x2845fa046290e651866d25457a1e8d09b3bcaf25d866289140d7e5d0959fc9729caf122ef618ef0eed75c848b4d8a031a0c932adaebb159698776bae469b142ae5e579dec38399c9389123245bbc6b9fc6b9c70f618e5116088af50ce42aad7348d724d2457ba430da66bca46187f6bc658a4cd5913e27cd724d2435e8e27dc699ce471a0f2907d20b644f9d651daf196684bb8c57bbcaa99aeb0fec30fe2cd22d75c8d320c4fb8c9a91f27da644dde771ae8dd3c27cfa16cee565065992b195d93b46c9389f89b4c69a36d71764b848c9d16e35f9ec72a8e276661228cb0c932669b0b6ab11a1a5368caedae26c4d87746aedf62ec9b1ae5dc65d620e43e32c32e48aaedde232a7097488814961e72b0c66aec4b956c529245afdc68f))))
(br 95
(br 85
(k 6 11 0xc513e27c8b9a88b1ec8f2652a8abac3e8ba2448b3d89a9f58256875274954cbbc8993529e06cb099778558f875a2c912764ee3122d7)
(br 148
(k 6 9 0xa4d5472d94aeaca4ee54b288b20e048a8c34edb42e921394ea4c9153953b5909d6196a92a942ec9d778e34588f598bb2753e7d)
(br 157
(k 7 13 0xc12648b1c74f0c65dad4731333912acb10e568b34353240cb34793d3bd16c3116318c5909ca598c51d4a525c950ca4aa65de7b20e8c98a698c312a992b5de93206898d7998bb34c913e9035a903182ef12b192bad34c90334d169f13e9391f4ba0e4391d2929ad3cb3d055d77895c0c87bbd8626a99305c62647b4cda6475970b)
(k 8 13 0x25c7d21e56a7477cbc81a269323a938c387a5f0b1d6568cb2b58632c4fbac9cbbe8e54cad2b29a94b419790323eeb27b131d31d8584d60672b0c77d1c4a9dea0cbca79970bc188f2b4732264ad6b470ee539035a92b44e832f1165ac2f2a870ee20440d04959df474391334c759a72f18a69a1d3e38d331c75949d1d21aaec4c8688b3de0c8ea2634f2ac1a1e167527232ceb2267b979331172b41cef0b56ca670317232e33134f91d44d262e43d907319211f90343baca4972d312acb85d7c3a8fa1a4348fa450d73a876ba53c5d23a49c0cd39c6afa7c2ea2c328fab39a891494b50c66509d4f8ef27e16758688b2bc609f43ec652a99))))
(br 135
(k 8 13 0xc127c18c9560bac628cd75acc518935797223c8ea9c45abd8213f4f62b8c4a95a3d9214799a3ed82bb0a32ec5da1e762cc34b045d982871827b9193329ca8bec9949b5c49e0690966207234ecf626c8f8588b4993520e1f4ca50d7c75ca4a7a4e8ed347dced3ecb0d224a870ce3e87d439329d98c4ca7a6d81887304912922ea726309d4394e4a4fe6d08f3488f8ca05de04ea70fed722a8f0ca975985abbc95a3a7f24281a3c48a42af25d161a4bc9ae17452990d29dd25cac3)
(br 87
(k 8 17 0x83122c324c2da9a53e427b182618c1a4a42870919f4a75c9764e490c9c4c9472b44d862648d6098c534f64395116a97d1ce330a5a9144f56a58e4b4914d95a32a7927ad94f35ea2718d79ecd4a3c84c70313b65927899f624f232adc6494629823068e9daac629832312260a1c488cec3778a3b5c4ba764cb0c6b9762ecf661c8ca3a0e5265eab08a90a1e067724e1f5de34e7e2d6063343abec3a973250ea32a661a1d74f10365a64b515181c943f8aafb9a8659c72518265bec69947818cb7d935759f6921f4a5172a332e429f0997189f48d962add623c27cf624e76c50fac117641b0dde246ef18a2ab8c4fbae3e31481b2c95b0ca3a46e393a2c30e563064648cd38384cb4c28532d78984fd6c4cd4469987478186922c32ce447a6447ca5c6e51164788f629031d73b24286c8c81a0eab0fa4ca7d960fa994658295)
(br 143
(k 7 12 0xc52e460972ab07d3d95649aec658bb4b8eb47c1c5a99a598ef5d855116c5718b31221f4373b0d2752ad291223959a996988b0ceeb1a7271d71d2431365a7c304757587524c56a7c8395aab6989f2beeb49c85c7596a71568d8970fabb9d862aae564fe46176869b45aa044cacc9519660a7dd6434e525475a7e0e2529f13f73132ad11a77926439dc5acf626d7)
(br 119
(k 8 15 0x7b13f3b1ca92c8c3e90b27e3a24e2623e761f44fe4a2548f3eaac3a6827da4dae35d1314a92ceda6bb1763e8314ec9daab392ea5762b236987b1fc51a9c2ed261d5227d1479aa65aeb91d61dc694661a22cba26d195a8519167729c539fc72a4a8f5589d3944974f2318333ad53943999494a895138e3ae516a92d744596a92c34c89912d7061fd57354c893142a30ce51a2c4d481a8a7a1f4b9a39fc72a4a8f177a8852a8e8e9eb5c2656a5be463967287a68911ca83a2c9c8835aa1c1ed76d7206459768f9d8bb1ca18decaea4a35e2b230d33994b0c4c849208fb073952a89d0ca21cea4ed24d249492a5229136539a4bc9358ca64fa0d39124f790ea30cd34907319acb044689149c61c4c55cedd224469d64489af493483aa8c9ea6a915c85c8c39eaac69d7c50d3448cee721a4c30f6d729652c5)
(br 107
(k 8 13 0x12350c47926558932acda5249340c349da464cb9465a7c95996950d26c87f34e92235492644c9266d2061a276d30fe698c597ccd3e0d2bb4abec24c8ca061a4644ce0f350a793965296470d48465cad3e4ad661fc91aecc14abac8c8f648d0e50d199d84b94ec3246a3a1c25532939f8a31f45d9ec9e8cba3a1c3eb0c72a7e933f8cb57c319ec990c6c323246a1c9310e49ced1e2a2631b2750fa3ad343e8519f68e87133759513ea5a9912251ced3f0313372a1a30c72aac46a4c39556465265f9f89c932e54365e29a43b0c43c8c4ae8e54d239fa4cfe30c3fc84254ca2acef0d2524cb951e28c9b9251f68ed3172545322ce527f0b91fd326acfb2724aaec653f13)
(k 7 12 0x2accb15a75c849a92b51e7e3acff03196953944c8916594f719724fd864849575a9c729135d92140d2f618cd7592171a5c1230361895758cd40d21395c68f1764d50b26abb09351b15c61764f1fc41cfca5bad3b24292c4d969f2724bdc621da61028f619030693e87f4c9169f658ab0ad4fc2c2661641d2b55a52cb1479f91e23e0e85b0c57da646556eb0a3978c347b8d4f27))))))))
(br 97
(br 82
(br 148
(k 7 11 0x264508fb5513fc889d334e99298964450dc6aa1d677a7c5d86b4fb1e5a8111635c69c5c8ccfd3e35d6642d196387f276730e29f48ddf5d0ef38d32226d72aaef2265fb8ce213aef2b297b8d02e522656adaae86996871204274bb389a439ba442b66ab212562659a27c4fc1dd21c64213a712657e1c54735)
(br 98
(k 6 8 0x1552d21dd728c8719cc34478e94e4e250c849c8cd49dd2484cda692f49d562ccef0e938a7e77350e255975495554d5d222e7b23e3281)
(br 78
(k 6 10 0x4f9c427ce35910a47b644853e2fca39aae44794e27e5e27d9a1c4915f95d8988149d47191029799a2cc2da057e43d463bc9789a647297e2fd0309)
(k 8 13 0x18e691d683ccc50a32bb24ea18998ca6ae3156818e5a6c2c5da162847117685ba45dda4d229ae514e81849215c83b92353d1c465564669a2e4bb9dc2c8c959d29cb33bc9031358b92d4d666a722e51e5e50e7e87aec93a125c8bf23e32e323287a9a55c2eca4d093748bb11b355c8ef508a70c624c6502464bb2bb092661167f8588b2cdc6991769aae4116ba49e1a9aa842241ca71de3bd3250c2c57b8c4b5126ab28509a6724d43eaecae9cab2a444d65e5f90f51a063226cb326632a9c668d68997ee30e2c89421c4e5bc9352fed2575358cc2d322fd710bb3890b48b941cef281849848c8691886950c8d13e858fe469142668f3493224a8f48876ba41c928d396b1c8ba0ee925e49dd25762651c6502214838ba1550a4790f3d9a48791e6120e93a064229c6523491204979ec2bdd29928e6ad9))))
(br 70
(br 138
(k 7 11 0x4d52518e56cf47d9d62ac9f778d724ac724aef9789db1e7a6b1ca3ad8e2e5de43ceb129939d6efa592941c32e932bac8eb43c56972ef2ce7a871361fd3e31d422e53245caf41d8a4a47f56ba4ac91727d7231c9d5095b2105697450933231cdde304ad4f8a13058ea3)
(br 154
(k 7 12 0xe29d0e2c52ca4ecef62ba4489d221d3a5ac636696d6092f28d774914e41d5643e765949d8b89da6ae4b290d2672b41d8b392669e8b985863718870e3692e53a9918a1c59a29d3229d3ad913a3ad9a43d214e4add76da28483b34fa2770329)
(k 8 12 0x1215443bd3b4d17258e923bee240a433d14271c744f95a42e068ba1a2e44ec0c5ca074d2e285c744e9825cc350b6520e519d20b317b88cd3a502334a33a69242d4727e57e957590883c0c43acc4890259d4de28a7babbe7a3bc8394eab20e6bcec97c5e1ac515e2455a5c95119a84a3aa12ca9eae42aab54e0a348d2477ba5290e2459230909f43d2e27d22b96288b9df2b1034725253a7c778a357a44246c627e1293c3d3a2a2ad8e245c24b18a3848ef9dd248ba269e94390ae4ad91638ca577251091a4e21a5025254d488712459a29d0b4c8af0b29120453a653a22c38e127120453a455a166e324c77aed82e5)))
(br 76
(br 138
(k 7 14 0x544b30fec70fabe8ba1f63aef45c599a62a2b5778958fa8ebbc56b4c4ec2cb24ad1715aef18dc45a95a18e3a2753e5987f63a2e0fec7122698675a93aef13b17d690bb89b44747d7789f0baad2c8ad748a324d428118e699ad1d6ac914a1df5df5d1c6778ef4e8ef56b945c86cba49dcdc50d6f523a54bb68e9474c0dd6c22e67b35)
(br 154
(k 7 12 0x2d4a113e2a2b55f8b92d4fe43cef49c2c4b942094e54a4fa4f4caa704a308c1336a29e8bf94b8c1295e2ccaf1a87dabca329cca18c2e87a7115e6533435ce31d5ab645c4ef2570f5f98b978539644f9f50e27d463ad0f66843c3c53bbec62bc38d3e659198696abf9d83be1a59da4ccae4d94a64e9d)
(k 8 14 0x85a330331caec5c2bdb30d20e50c8ec9db228d0f0ee33afd071278198e1a51327b1d779fc4590f11f234bdde83a4c86b66165746917e81067779b448c353ab52063bd0bba88bd955527a2cc4fa167daa877c2d6a450935a8c6e224d0345c94a16b8d5435ad4da29c6b09f0eb643396a910d650b35024cca88c30b2a2e320e44cce8d916d929ab2a761a852a2a193f4b64e535438687dae8ef34d2923a5c8676ca528504fb36a21fdb2949f493972650da77ab54e45c7795195a2e6d15a8119b7122e77d750d718ef44c699de8728c779b4819a64f50977dc483a1e8b97d77d74ba99a8116593c353b250a89f48daccab0cd3f82d9fd5e2bd22ad7188195aef11f0f858ca9f51d20685b3466922ad5390b0af7192581c3d172522b50e51bbd3ae5)))
(br 64
(br 80
(k 7 10 0x9ab1ca735c5d9216b8975393c8b90d538a76b8e31265393d8f2f18a5586b8a862c1cd749c8bcd6529f1218398e3162e8f09a4e85d14687256ab13b178a8439a58a0a3959cc5da7c51c8e52ef14631965315359492b9d89b8b884d34669472917662cec84c5f365645a9a43594666ca5090a8c5496470f)
(k 8 12 0x96a14e521246442aaca32694942477c667a24b790d29ad2459c66521666b16653a1c3ea8e2ac10ba3487111ecd13e389a556598d910e69538652ec4390f23e2ea714e879deb348b146c94640ce58486b156bf1461acbf34ca451a4b09a484fafc53b045f88753a144b97ecb1caa32c8bb0d69f166ef26a16afce23bc728e2bf1671319642a1ca38ca7435d8a2764e42c658490b9497921729148c512e6518a4918a85ca49e90b8ac269243c5f9546bc748ea9a7d10e4f93d276b26942419497348d92a9072fcfb293888f103629762ecfe970d6628fe5da7c7596677a4c5fa743bcfaa38cad49286521c2e93f1524ae5bc8e51142ec54b2389154f432c941752266966920592d75a194b59ec248398ecd9484296a9110b5ac76323955505f84c55d2ad))
(br 52
(br 72
(k 7 12 0xef43447994b2a141c55e9f26c40e2e778bf87acc6590e2148f8ba9c5da4a42e2a2bd8aa111e3d90723d0e38cef27e2623c9a9c57e9d14e628a7328977289f2cd0acd10a2e8c5454455d265d2462c65399a8a6b161a1c50b4cdcab5)
(k 8 12 0x9b26ac51f7294544fa4218e1ad91364f92e71304435b22aca76284ba7e2ab906b4f89f3391e3d8871ec4fa3d723bc9f08f4fb344f89f22e1e6b24b13608bf19cbb0b39a88b90c3c1fe421ae264d57e9f1768c8bf948bf3be12e538a74274e642c36ca436cf49d13a9e9566a4a443a744f9dea792877a6abb2744f9df0b5a8af1debb24c4792e6d0e69d13e7d1deb58a87110e9f11e770b65aa1e8b62a845f8aab943fd246d748af1df0d388cca429f09f90919729c53a2744d93b211de6298f491670d1566d5c862a7c35cfe9b0ce9720677a4d6a38d0b1df3d125209ca21c6ba4ca47793e9d29272c558285))
(k 8 14 0x3944590eb9176710b2164da22c871265913e27d0e6d5c9b23644fc849296420d3e479b48cc343be12e538a74629663082ab1420a74e207f4399a5960a1429d3a4941653ac509f6c90b869cab53884796449608b510ec511f2518a21e2b5914e2cdd44594e4553ee95c9f4329723a56a2d4e90ca62d949ed345c8f622ab5315d21da48253bcad1f4b293a650ee45d2628d0e3db144fa9a5699a8518b152c831e2ab90b28aa74cd10e4facac53696513e9d29ac51d2a6ad61a29ac5454274c5a496449565629594ec644e9470972a44364e227c611c649b050a2d44993e71568853144588b31a163bd26e926a628850f6c524ce462b3242e930910e4fa16475c63bcda38965421652512685cd42cc54b2a4a43dca06ad99ab348593d928ef0fe779662a5950b1c71572ab4779761fe2a728bb4e5199aad5225d))))))
(k 8 16 0x5aaeca3a7652e264f61251d4ac51133ad0e4bb045689f3ed76718e36284fbad822e48f6989f13f134ed970713e7289b41c425972b53c9c60947628952d43ba4f0d27f1d4d53e38ccb838cd16690b4c8db2d4f1f292b3909af93b52eae3bcfb256898ef2ccfbbf94c7593e672564f5de75d5c84862cad494f4d244d23dd93dc3b2e7e267593ac4c8fe2653f132564fcee0e27cfb1137d89165cfc898cd659fc899d69dbbe8e12b3d28286a6a474cd3ae7b3f20e9ed2c9e9d7218f9634f4eb13d4cc4c5a9333b2ca4ad1f9ec265e1b30d282b0c4c998ff2b47e4ec713a538955c522173215689529d764f51f8e92113f3354e8e2568717707226a7aa7471d6a7778772431f4bc868a595c9dc64fc4ea551512b93cd59627f330ea8fa6475a4ea72268b4258ebf))))))
(br 133
(br 88
(br 166
(br 150
(k 6 10 0x34c75b042f4a9978cb9f9273ad3e38d1f071a63154565bdc7b9d6938d39b8c14788b554459973750e7e2ece52a65eb7232519591874549c8ccee0e4ee3647596504fb5b84539532cf)
(br 142
(k 6 9 0xd327c7dc3c276bd748b9568cd2ae36ef0bb5e9a64fc3a9fc8765bdc39487b0cc1ab8a1a050d6c8ad4653f16a72d3e7643596b71d240ccb918e9ac859d5c529533b32d6ecf)
(k 8 14 0x4ed812274518648dd2bc9734124e8d893b3e57511722d5b252d271332b9d85ab3cc5aba0630d975913665cacc1d8646dd64d5734910732eb20bab50fb556c8b6d5d3b1a70332ca9107b6aab69448468fa0ebd9c0a8255732d916e83da43a8a7addb24beae9dd65725653b0d25199656b0c5c98aeba4c84668ef61917166c3498cd1dec3818bb5b461d8c66a6b4f1d256d15b23bd072e477c4d7a21ec36585da1e305de4356ec30b79a8b72b54a6458b17121528cb62d3c5b97611ea56799633d56b59d93b41c62bacb9a4c6443d2ba296a6291b9a913146e321eeb0cd7793e59a86ae3ad6d1de41f0249eaf455e85de155528a61ba45a8cfc297a54e4466a8b196c887a2493af47bacc9aa4e9f2a596564cf24e87b0c87bae93291a6618c34649727e1e34cc3838619f73b32d6e28a258e99a90f91b0c4796ea53359f01)))
(br 96
(k 8 14 0x94a0224c4f94f0113e5dca66a2ae5dca459c068a1f46924745868a9cd4a3aa7455665aeb1299aa1a968719972917b151d72d43865cf475cb537271d64a477d5d7a1f50d8f87d6589f252870ba7d9d9072de5b1310f728694f56a19729293411df598a8449a4879f477db477a1f599a894d5c1a5de49d2447ced2d21ecba2b0c4a52d7289dca52d6291f4648396f3b14f2da284fa52057ab1943444cb66acd10e3e8955f8994f8eb12acb1873b7490343c5bbacfb2b25dbdeae38c81afe865b5515a6371d)
(br 86
(k 7 11 0x669136ccb46c8ef61a7630e8b1519b210eb4a8b78ac6443c77dc6428cdf41d655a48a5449434bd455c8e5808d927c4aafcb7969812aa7dae5458ad04c0891b0e2a0bb6d0ea77b36aa32c9b132cd1dec3a28c323e9dd544491a28503451f72d52ca49d96ba2a7aa08d9465962ec1b59ab713ecbab9292524acf5378d8d911659a5ca71168badc3ad2e1b5225dafe871d)
(br 76
(br 148
(k 6 11 0x11d3952728aeb3344f966779cb590fa669ca3accdac97432d451f586405d627d9b350ca72915396b24563a27ce5a28753959ab70fa9a8ca32d6a2a62a34ccd72a4c8d92b43d86758cb3959b23)
(br 142
(k 7 10 0x9f33cd930c2e8fa1b45d728353962a30cbf152b743cca4aba44a8ca0febf2dcf726f0fb583fa1f3f544f74b6aecb19e364bf74996284cb22b3b4b56f431d22b73753d43a09993a454927699e8bf2ae4aadeaa96893454a7dd6a31b)
(k 8 15 0xeb1875519a75d14348c33363244e2b3d08b618f7898bd7595566cb4c48c3228c332cba30d1a44e7a30c952ae30d6a4ac353d1d665d16320ef5719f3b36489a4ecb8a8a29524a9cb0728acb12286a2e819cb2f96d6480a5a2fd224b4cb1ca8790f3bec641d0f9d8bf939a483a1a32d638ca44779a64893a7d19697a864ae0f4561850d643e883a7c6220c659d4b534c644f9cb2d6689f17b012034720296d548cc3dd64ed592ae556b30d2565fcb483a3697c65733519e5f8cfab8cf819793a5962d57a57545136619966918665e74ae927b68fabd8094713eb92262a41c4a9cb79146890ea72ae65b41)))
(br 186
(k 8 15 0x4d559197454ec5ebaca487d3ae422fcb732e3a4762ad91863ac83b3465b0e6a41cb732eb232e3b1920e5391b394f61856e4bd4147ae45a4a99a8cd294c3ac93b2fcc3a08eb11d67a8e862acbf13e67a8c1a5863ad7e8f97935166116eb5f9ec3f92ea30ebb88eba0a3e3614b1f19a58e333b1172d106d95b82a4fb1d122c32329b335965d27630db248490a03352aa2e61a80a6a30e2a2e53596d64618d33acc31f8b93991b41838c347467c1c968a33de76b7a1890a5b411d65bcd4a4aaa8aa5a80d665e49c6caa31d186a8cd475a3a8a96396a03418d8a72d451b0d96492aab892ba297158d512c7599a92719e61cd448cf465d16024ec61d8c9f1872b8c88b87d619733512b61a77598a8a5194a2a6a1f495a0af4678cf61d5c69ac6a58fb9388ba2c7c538facb26aa294f4f6d245d3d8c873a0cee3ae9)
(br 116
(br 142
(k 7 11 0x5c55b4a49aa3f591cb4126b3d0aa52a2a2f52b5513f22db22eceb5ea3e2fcf765dac778a2b3c4b956c618477b0dca2668bb3c4bb0c99986ef3ae7e2ecd90aacb7bd5cb4a822245e9974faa8cf3be7b1b22a7593f6591532f0217acf45d0fab88b5163e5167743)
(k 8 12 0xeb30c97d14698cb4892b4bcbf61927758c352cd4938bd75935555873d2764a8c35a9ca30ccbaa8c3254e517f55a48b71d71f1732b24697dc45a99e57d3bc48a554aa359a285f9726d1223d0bf75ad48fa4e30e57459ac342fdd64ed49515863acb1a77692c653cc331ad65dd245cd466a45c99aaa2e66ad919e50d875726633e4e758e561d24cb24e75a673bacc549e9d64ec9f2ec81a76a520641ccf3be7651e8ac39a84fbad132a24d60665b0c8b8ef435873bacc6445c77aec3ea7dd645c4d53e72a2e8717e65a6e4e404e50b777aecb1aa29d8efa2cad8627c779cb4517a65d562625672cec5765672d145fd5449e3e0fa9f9dcd54b29))
(br 46
(k 8 13 0x394f712f430fe55986565295f8972ac52a02bf3d89f51c1c2fceb3d9471b0aab0cbf97890949a0b0cbf839558da3c284ea47d2d082d94662e3bc96c5c409848b3ee52334c31872f1d661c1caac6c8c97f439dadc5f9365559a232f72fe2624586cb19e18d135f89ab3cef618bb33475afcf6554fb30d462ecbf2f496a2b4119f294789b30c6997e7b11250936a311543d864559e38d7e8f97945294479d63ad7f0718667a8e8630c5f9d67b12e7ba8c8a9d68f8d9171f661cd48fd0466ca4868fb96a3f2f1f66795561d5c9a8d3aac6c80a2aaa8a5968c3a2d0d6e28a668c341122c326a44d19a2ad489bed9789)
(k 7 13 0x25296b34d930c86a3e22e5a173354547dcb5461f72d25a91d045ecd4aaa6b293d8bd2fc5fa945e9de5261ac3338c3364bd17b2947c1c86a522d4fb3d8b9295464b46ccd439d0472ca56e2551515561d04bd10252ca51f2f17e678cf2f5462fcac97b074791547c30e6b3b4b56f43155296523951523e80d568247caac1e6b1b13623ca3618fb30e2627d9acb))))))))
(br 103
(br 101
(br 77
(k 6 11 0x4fd0f1335917b451d2546e23a6ca5169a20682626524ad33091222a5ca4f86327e024861e5054d95c9c9ea8a1a4e9b28e9a68bda08bd468a32a49f94cc4264a1ac8a32ee462556f1d)
(br 72
(k 7 13 0x13127a8c8baa9b09283310bb27b59192a502424a946646bd262465313a898c6503351279a8c50b2549d33598a344d62a4fd458c90396896d652317a43dae125ac5ac249fc545196781cb64e991a216a9909954a56255a2729747296a39ac8e91caa31428717a95918a92d4bd1d430dd28d16a6c88768a666b1d)
(k 8 12 0x28c559324ad644c92a449d3351d3231b2214c508d9aa8441cfa8ea654623c938ee995a9290e54a502b50a340af440ab24bcd99aa648ea564a47d9aa852e1c499142750ce8111b211321c4999aafd3ac316a4c8992052e2653a20c50a044baa54117e7bca454c745fad65acba394b35ba46993494553541312a6ca42ec745ea2a993e8bd4748123a87a64e7091635192e8d94581851a054114540ca44b9034ad6a99848a720625ca341d8cb1a7c5192f0128aa0a9a9acae4e2d44c9b35912e2656b3512eb70fe51c8e3a87)))
(br 131
(k 8 13 0x22c9125ae511669cac45c0459516252bd1071f3886321c7323243a0cbf3389b20c735baec4344365a99ac85db952b9a9014644ccb69a16aa120c63a6a9f1332b94b3420cf7b19763348507e9995ae45e8992f65a51452a932d2924ccf45097b35809652b74d1371529aa0cb6c64ccd12434d25b4195c9c4c91a3be521c691939355c84591e58cd6ad847a192d95a8ca8a4e2ee5a28e0228e3250e52831ca8db8d4b3b1469992f2b6a3293274cc93a0c4ca2a91b189494b632a29ad649acec96b0e26ca5b1d157616abd25aa52924b67735808d30ce3a5765195f63d8c6c94596a936f24251d5c699573326aa0c9e56c3)
(br 141
(br 142
(k 7 10 0x53cef26ce312a1869b29d0a4dca75189ee049ecfcd14cc8c538d95183eaf5d20e4b2aa33f2878134533350b37b99a5d6422cd7e1b3410ef354a5d20cab326cbf38d4650ce913ba0cdca6c3532a52627198b26ce327ab3a78a7a1aa526296a6c59662b9ad854cf49ed2e6e2fca714e871166ca6c45ae686b7)
(k 8 12 0x13d5252926f4d29ecd19a2d54b3b2ae5a93d3fc9c45eb64253b9ba86c30ea212bd24e94a9a5db58a7424b2a9a8d4a484a66464f48492e9b5b89b13ba0c3451cb4909464ee6f4d52c045ea6a424ba2e50922a9ae24e2425414d4a5b08bd4a461a12a57488f2dc5e94b4f27a7bcde9abb12d918a92650252498a4e4252d2edacb89152e90a4ca04479724cc8d7a4245dcb54a25a84c8c53d7b6b2628126e8ca969a26274aec8cdc498a3f639aa4498a52187299e9314a6ca263895848ca666a4c452663372ca66d6e9b0f))
(br 91
(br 161
(k 7 11 0x10143c41aec5da1f3110653d7620cb387cec5d916176bd21f654b6629b1b2878b32167622cbb8f9632ee5acd3565f8a7968a32ceae58d4b8f8a343e7636445cec45c7c51cb59a2ccbb23e9da2c9fcb50e4fc25d7a50d946ac86d927e8bd5c4ccb5371d0c74cc6ca3e8b27f2d8e94d4d61eb9)
(k 8 15 0xa31465da6c8ec24b912952e04849298e973652624d84dc769e4766ed914a6c93db2a8429f3fa28bb9a895a0a621a73f4f6fe3945a6c73f52c8ec9eea394bbb5c7c7294f9a8cd9e8894751934b4fc48549471d396ea394bb302529771db0cec59a4e3a61247d9a424a3439454d877a0ec62e51f106fb1dea31069b9194df2647d37a98959993753e46b31337b8e64dd2d518a14ba6e3a21ca323a4db1c9b8ff271f671a5e022351d106a50a18ea6d764f459c7c275673787d5c519a618ee31c6a380a1e3ec9b5dcbc9093d8ea625c96153c94d148ea1f315e88ecdc9891d9be05b24745d9418ed3c4d9733d23a87d6c87a3a4750a5ccdeae04a8b90147d3c8eb8c8ea8a71cdc68a6286a2efbb28bb0cf1d1470123b192329891d39c244dca98ea4e871f64753f59b3445e3a87ae676167190a38ecdc4197680cc65b4d))
(br 161
(k 8 14 0x2952926e8fd6453d8c94d3c5e9032f5224a499b652d1ef0352cc46c87510f033651fac89921c5e9325da466a4a4a92af4f43c99cdc7792f1f5290f29f5791c748ea1e39551176f747caecdd0f52cec5e942ab8998791d55d3b9bb0c30e0226cb95d9652a2a51b298b0c72a5acd12b52ced4631ccd1b296a76c32e5332f176619ee4753543929475154d52e2fcc38ba6e5d4aee1494a3b4545494a3a61a846be3a98a9e4a56b5f45dc8e8abdc08b918685176a12626193f8e972bdb28bd18ac32e69229ccd21e519771d0979f976c323ab9ab90f2babb9d91d28c45aee3ee9)
(br 151
(k 8 12 0x2844ed0453943290ab619728d0c36c84bb0d33ab8d39d8bb8fa947d9634053648c9b5daf45a98a26d2718693dac5da04b19365dc8d7a2e49b17280d351a30c9b948d338c1571fb1a4440e9a96c045e93761b954a8f27a9889112d61a066a28652244989536b17584a0461cd49894f235e9411ca8aa042153723187354690917598ac35d1095ea7681d3444c353523e5666f2d52a8ca68d12845593f53b1c8aa1a5968abf13d6199a93ad48ca5ab9ac93d47c8ccb4a2a7abd23e96d0484a4f29b596528b0128b0d19195a032929f191472d52896aca5152d52b0c84946b52e45c94a93af64612359514b5b3496a02a52032725a87ae66a99)
(k 8 15 0x244a1535291cabd0729f4a124e855e85eb95154c861af4992edac6c942284d227652364e51751a214b911d428e4435b25d4cd64508cd948b3534b2942c34684da145d9f498aa4a12557a30c61af486ae533231426691919b294c890b169a17e9f18b2b23ebba0850976c328b09257275ea04b297a595ab6c8b32eca5c8c8cb0c4ca1e7d95625d865d8aeae22ca959494a1495a9e4ad76d924694a851f2628f93b948d94ee677f2569992b466768fe4c2149d59897618fb5dd5cce0ca49ce249d02bd17a852ba5fcec5d97a45c7d4634c7da1b6313e8328a910775eb9490a1b0147a94599762f4fa0fabd17a51a644b946a16191d2fc51942c3438a12343ba04b5a652255d6b2f49fa65721865d8c325c2f572762657a23ab36c929508c58f99c9d9868fa8d4b35)))))))
(br 97
(br 82
(br 131
(k 8 13 0x54565257452aaa6aa21469921a8113248b44ba9335dac9615754321aae8c795a8c4fc4c75afe832d09996c0450d51516ca27c5bdfc4b65f6351d01a6945266d114796d76b31928a4bcbf8b874a7e7e555de2865638cacb1c50bbc63caeba5fd0112f4facb4d2c695d742159a49e5f556888f28c939472f2fd7b291129489f4fc9fd64a6d0462b03296c88f27d7a58caa9952168b292aaa2a8f5928abcd065a5044bcfc39946ef3eeaf211d24b65e233474ad55778c72aeeb19b4517b271d33b4f8ab2033b24d7f35)
(br 141
(k 5 7 0x2dc669d690a9cb2a5296965698bd7195b4d606bf)
(br 161
(k 6 10 0x129c0af45d95f4a75611ea349cb45196e4b52956d5c87cec3bd4623c7f568a14b56efb10f9788b56b8c4c91e7490f5188f2fd5aeb)
(k 8 15 0x284d91f647947778e39fcb456dde719a243cd38ccec8094b43c51cddde28dd64748f43df75714623d13a3a7e8b881a8dde40d218789fc4d6e27cfb2268cbbd0f1f690adeaead1d63bcb56394e3ee1e21ee33bc9e4b48cbbc9b92f1743cba51cef89881d6481d05295f9132124ad29ab94731d3796bbc9493796a7681afc27df70f5188ccb486a6b8314238eae6c9194865b4d1b23eeae274bb96c5cab90a6c9374665b290d6399473b5b9411cb01206a2c3448a032d1a677c642fe024de5a58e33351f677a023be57294c84ca33652124c8ef8cd343ece58492d4cd04b28fb96aae2fe772956cbc7daae478eb979614b903147371475717a47529ab9fc9b89aa24c53395797898c0c8cd5d467722e9095d5363294a3dde464d9112a108b77ced6e40cb72ae81c5c5ec9d4e3bca0a562466b0316a518d348ced7ee9))))
(br 142
(k 8 12 0x51ce31473591355e7ec150c304e955d3e4bc5ca193f55e2e3a44cd975f2d73f19674a7e4ea70fb8ba4e44ccb9b91736465c9cfe065a1b1d2714d6999632cfe196cd4fcde7eb70fb3a9574ed6a686aa44e8a2f43f921518675dd5c27d773b749413a4419f628c859bd5d6e28c4cd46bd26a53947568995bcb475ceca3a2e29ca35bd5e86ef1f617aa31c698d94d915b3ba184f5deb72cec1ab84fb04466aeb72ae9d97a90ab69a57d47246a34849ba7c51a8690a5c72a42b76589ea9c65a5e370f15f938972467e21327b093f51c9fcc45567e87a8f3d16622dc6265a651d97378d93726e2667eeb3bc5eb2dd217b3f13256b8c9aa7eeb25aa3bbe86bf)
(br 154
(br 76
(k 8 14 0x10729717171ac903959638bcbc5ba0e32d7e59c8bd565f2716e32e1f230c23353a2ddb21df3b32c5fb646597f032286b32c639dea3236bf3a89d17b2f13a95afcca4ac5fd45415ac342b2a12566b97937438ef43d464bc5ed0d7e32d3b748935653b9ec548387dc1d3e3ecaaa8f079792b55497ae4aae65de2f486cbc93b2cb8c6c51d0d7f2d1de3bd3f13a699d86b41c5fcec87d95264bcc725ea6bbe5a41d7a3060628ebf2870f41d971919632c51c1d3e3051b8790138c49d3ecb5f8abd64abceddf29)
(k 8 14 0x25aef092a7206bf24f1b143430715a88b4e8fb3bd42b729227cbf9d8b9938a12e6b3070ba4b51912331c18a75589fa68a39db2c348fa40ccb4e86b1f57232d6a1644f2e542c125e5f92d3881aa7477ad4a1518890e29d0d2449b2a15b85f90f8320eab20e87cec8c9314656f4d6589122aa17489d1df3b1472d14e9321a59c0c83b2d82811723aca78d90fa19492fe0e25ca365898c643e94349608c514e81202a174af432d6a1c53a1c69f182ef508a113e509c45096a5199ac13a84e96a509c44e94227d974d3a477a5a4990765b050217e81196608cb749f4749dea15eca450eae43e766c8bb508a72dcef7485e942ef29d4612ee32cc50a7681bbd8214653c3c3fa1eb765851ca443afebb1972b51c4fc060e8d))
(br 148
(br 145
(k 5 6 0x16f2729a5bcdc516be31d3f072629ec3c5268a3965aef)
(br 91
(k 7 14 0x224c10e29d085638854853e77a84508fb4f916ad0ad2167627d4243d966c8b54c47296b7d16898a14c11de8aab4ea345451d674c5c83b1eca196cd1cb091ca62d65311cb45a6a044f8909ca712aa72a153a59472ced823949f5a8591b462bbca6c8542691b25a89f1646d196e5348b545e1245cef3943590672a14b5669174fe8a9927e425a24589f638d93290a3bd8a4ddca4c62a45cc72c7213968a8d)
(k 8 14 0x2d4e52aa9694550cabd578a4518e878e977af4a2a4223cef6290972d3441e8a8a9ca8d1a6182d363895a1c4ae5e9729caaa3cb1a8a659d69f8388339483ab483a7e4e4f466ebc65decc5878e91435727b4913f3b77df49f89f83890b2e1e30435c1d8e55cbd778b513ebd17a755f8cd18e5957ed317eeb20e5fb8c50946ef21e2f57e25e0ecb40dac7d9a638d8e34d175f88f14ec13ac28d2e3054ecb12efb878fb146971769fb1c97a9c69a3c90a26749469f146bf838a718ea1a8c53ab451c1c72ba5de930e9539654e96a41ccb3a5422142854e4b0e228582933a8659465560e8520e87d34348ef729498a917396cac122ee9408bdacac128c45e8a27ecb0720ecb20ee9468a10fb2d36472966cb2aeb28e5659713965a6c92c729073a78a454cb3a8b5a68cd396ca8121e63a0e77a4d3359)))
(br 76
(k 8 13 0x115544b0a132d2133d0a7a2a7b1927e8d92d5165e27b2f639517793d87dc493a5e4ae1255ccb1964debb65196aed1481c363243d270699396597a47010ba32d6aa2acb199e9173649f9cb3b55ca1a0e659b32b2aaa2c9c659df332aeb2c8e2a5c4e528e8690daaa8b0714683d5c436fe436e23bc69a7eaa4368e5944ed554521515488ef1f6a772cbc93a06cb96d6449d1b22e87d161240c7dadca2c1cef8693b2145c90b650ef43ee255eba8697ab526e95d16321a6b71ca6cb1c80aaaa2c1cbaa56ef96d3493a2e3293724f3d5a8ef237553a8d115a7516ee520641d2232d5daca8ab58085ca4c95a373b17ecb2a2bd2c7038692f1132f4babaab36128e9ba364de475b20e5150d978b949e26acd5477d0c77cf62a434fb31c4f58e8693dba9d4418d1baa1460d1489ab29ea86a8c54638a377b965b41)
(br 70
(k 7 13 0x5b8c5ac9732f20ea32cb133a501107ac8b9d2b2a2e4c5ba8cb3a5ca41cb9a2c846ca9243cef628693a6caa2cc4b2a625c68b091036087db052e32cfb1cb371a6ab9b3171a290c9d6e2dc8ab043bab58e27aa2c84b2c345d95b15839151ca56cec8aa7b5740ddf410d6748a4b1cef1d307918a368484dc45c9b341498e927aa293db284ba69a4a4dc49098e455df41a386b25e90d2451c24d93a502bd)
(br 94
(br 160
(k 6 9 0x27cc108f9798238e86c72424851597921454519d293173234f94928ce92e51f0715a5190341d2659d07197271c737b596732c8a9646595b5d50e8ebf24628d7245d2da48752568aa0612ef)
(k 8 14 0x51468d250922aaa93123284cbca2a2b3b499454550749ed6455551d26cd168f8923283907778d987e84749075090a3bd2220ea4976d623c48a7cb92d4659d2a112ea7a38c127b07919a451874c5c84c9d4e5260e525098793d464e977a044890a464d9b5a4624456947424c498a322165a9327e98dac98a8a4bcd996d1f1221441cbb6b1565385d4896a3a5434720e87c8cd2214e90d22161a8ad246397e87c645fa1f0940d948c91942490a3284df52641ed6246461f4850fa51d08e94248c9d24b48f839de46509be8efd0a4c4b60e2b58e4c5de4861f47c48b521431cef2edac8392e514c550d1c41d8e77c8cd2182c71d28cc1c3ee128cc3c98a32ef40d34a693d46509978a3a19154244f65f19779432862b52b97a04b3a7e4266f6b2927491baf957475f909232853061f71))
(k 7 12 0x5245b9caad2749e97e32d12a4ad429275b288d9d6aaa2881d64c6d256a62cc4978d2595127491ba4c345b93a4289db2a8a629cb2d16e658753953a568ad36457eab495ac844e94641d6a4ed495693b5258315))))))))
(br 91
(br 82
(br 125
(k 7 12 0x4a50f2978128452ede3369e87d94a3a6e51d373bd3e2751f2d1ee22dde4851e87cec9497634cbb8f91f508c59dba434d42425292538f1c7655e8d38f8d39d8d3226bb96cbca291f9089f1a759969355153b94c1c3bd0f5e8bb5086888d2f23e5a23ca318b0f9dd0c8ba5a2148e90aa325dde475211fc2254659c7c3fa3d8e4252d718e923e892a57757)
(br 113
(k 7 15 0x3bd2f47c449dc5b106a91121ae528ca1421f0e27e327323a989014764e7f23a474859491d4a682611a65f92a18a712146293b89d34ad2288744da215b2f2528ec4c952fcc31718e9d9291144a98496b44c5ab91f8d8c7a1c248da4e47d45848d1868e520e3255451b95012b6521fca38ea6451a5e27c831067f1cda22af132972f6387b50d7eb510e4a97ea7)
(br 105
(k 7 10 0x8bb64538b2dd62f1f10da7847af52d0be9fcee261ac89a3e6f4d1218f91f51cd634468a7ead2ee261acbf29eb72f25a90913a392d72945484539172d5688fefca121d0622d135dc1c839314dc4611f37c7a7654d3f2ce3f1b)
(br 117
(k 7 13 0x265091331d0e253ca49ba6a4de538120294a5e8395d8de3ca2a6a4de3a3a653652423bd0f459138b8ad4cb648b91d4d4bb31447b1cee43456c25295ed5c4096631d0db291d26438ca57a434ef4a6ae8516a868c78ea4244d2194a8443e862fd4653d0117f1d27cad59cec50e3a41e8e3355a5d9372eca1976ef9f9134de5e52d3e31d1e132a32757f2d)
(k 8 14 0x12923a2d68b1941c51c343a9771328a94a3a4d51d8c846b4662d92624c519436ca4744fc4d7a4750d17a94c4eae852b683a1a4749f8991798cb468a844197e22e273b11729d0a43d3a2041cd9a850ce39ad49d0c2974d87327497559314248e9844faaa4c66a46e3ad917226f1d44d7a4cc2fcdcee4dd2942d5c9491da0a66334a1a6f1d4c89f84cb44496a8492968c7d4620d0f2b474e3c34a87ab146419dc6ca866898b3b112a1a371f14d46d9a0d6a36887762cb5161dd1f11653b14185022a506bd0c24098350d1345b6576ef26248c8b4796619c56cfc9f23e2644c4de5a772273b00dc4d56516964252e26e6f570ea5dcbcb093228da22828b56d0dde117130aa5d9167320245a8e0ec7)))))
(br 76
(br 92
(k 7 11 0xad39463c641d65a4b63286d347ba7aa2a9a1b4e58a86d10a45b965a18e7586d64b297a2b67624d1f0febd848ad1df47276acb965a3bcb297b472375586d049e9578989fd351b6991f7d88b1271518e4b59a5fa141dd0b557796547d1b71c745097a878ef46e3a31e1a20c31d16750ea6d2765a21e8e994779d475a763335)
(br 102
(k 8 15 0x3ed1b27e639ee3ed5526dde46dd757137359593aeaa7d8efa1a3f4112a65ba49ba7a8fb4c77937658d38fa9c91a8a3967a197451973d1cb518e88936a7523e63a773d1969d9a89331ccba6c64109419f91f46eaa2873f5ad131df553a8aad0477c752a23eef30b3d5ac24113779d47792695518ad112419d4e612a4f20ed328741458814e897b948cd344fd044f9dea8c750b2d23e54d23968a8d5ce9196a78e95151c3beae53c7477a0c45a7e6a5e565136391de7bd44779f689276830d1d6638d131c77d06aa20c9b34c3fb2dca27c7794f555141ad964db950a2fcd31de74a0c49a9e6a31d6b29)
(br 77
(k 6 10 0xc131c4f89580871a7e8a3048334c4c969b2394ada28c122cd3271d6659172786093e9e3ecf74f8f732e1e28c6b0d6d1142abb1dde364cb5fc74254ea31cbd5a895518936091709)
(k 8 13 0x4541915a34ec6aa8d380d1434e0234d3e691ee8f89e31cf734cfe22d3e5551577c745e8cb4bdca1c62a31d2a32cc13a8c727abf07f9fb2d6a32c32d5b1505d2b58e7513d718832f4c765ad4e70913f9ba9e28cc714f1b7791f46dc634df64f5ee26f3f18f1f25abf658cb5543ed7a1fd96e517a5693f8ec543fa7eaa91e9519663ad612454a2c04659ee31e12ad1468329e698c77797f1d898d921e72ca5154b4a38e5948c79690732e034521e31e524d52980901969a49b8fe46d7e87a3f1d1c669c264e8718e2f68a3bc3ab1e1244cef43e3a31c8787f5fc74a18bd748d397d145f8eb09258598d69f17e44cca2cd0a4ac04a0a6a2fe5b471824a835c6d435fc745fc3cd22cd2d13ea3b0456b1cbe26a5987f63c04ad2870f1191f8fe77a1e50ce95fc750eeb))))
(br 70
(br 92
(k 6 9 0xd31165393a3dd07471d67b8f738ec63ac8ba3a7ca689ec848ac2682ad2423acc79ac3c43a263bc421d485348f72aea1b649fced1fa0957536b31d)
(k 8 14 0x15a31e6661262d11664291d229a22ecc31723e315ee8b13a609293646c95b413088f0feb31b2275d24515a8e9862e538e94a56529e77cec25b6516eb0fb60996226bd284cb249592846090b29348d132d12116bd748a309e40984d120e8b6ca6c144a3a03591f687a026921e80d164e20d1510656ca469c062613b80a2ca7758e31165389f3f1ee658896c8cba78d19fade7f43c5e9a2ef28665c7e3a870d99a84fba48b941a1a0ed95669a3ee02594acb66620e2692ca9aba4bca76891a24db663a32c72984a6b444d9a3171368b29e52cd0c59e8c1a28454a6c133a712b6521d474b14e51c7650a7150ad7798f3d17a2f6c345a08e90e67b8ef75d5c77c6c515df438e8bd344a0a52e51825ed169b09))
(br 142
(br 52
(k 7 11 0x20c5da6ca711638a142a9ca22ca7428e343512c117e25c65408cb27c45a6ce226cbf19719428459c4465de8530512b50bf75897848bf29d0ea90e2425d2286659c45dba59a232815a91b54a542f67a2f52a2d62629c952d5d62f469c5c8fbeca7182b5438fb184c4a52b54da84a68da2ccb291630a5c7b9169b1a6a7428455086c8da8519512b9)
(br 64
(k 7 12 0x2f484a844487f568754a889116ad1b897112952ab34508a3688bd7b89f699c625d96224a77589316a6b3a477a8c65bde1224cad669cc5d9ee4ddd64dcfb0a15ebbc7dc3e9a23f3f2fc3fd5c31d434d6588b28c4594eeb18ee316a5db2c3fbee8625ca72a4c1284ad17a95748d327aef0ee54cde36871f668a626ca12216321eebb749094a8933ad2d609093454222c4fc25193a55a9b)
(k 8 16 0xad1b2549123a47755ca1c7ccb0c1b8d9444cb52a3050a4fd0f47cef50a1c5997e66895284aa2a450ad50eeb0e23444f9b55a34436ad542429cc38868ca542254a144a6c21cb55489317654ab4e23a5291d2154b5949844d90e71508d944c4595260a1c4d95222ca794bacb58423dca729efbc487b98543a0ae50a28438a6d2abd112518e20ee611c477a255a3452a608ad1164a9c47bb0484a5a6c855af652a11824aa250e2254d2275712e53d0dd62d49f11661252428b56c85984a84c11de45a24e613eb546494b65091de612247b889779573dd3ea14d8a1a9ca114d42824968844d9f627cab4491b34d5b412aea6d657275)))
(br 148
(k 8 13 0xc2c0955591ef3105950913091a24582ab464e2b4e584a1c284aaac8a132e1293831d42d198a6c4b5162858e24ea14fbac18459568ad2d5b2608b52b512cd0aa5a92f45e621d4ad18eb5848832b44190fa2c9c5095a3956b0943863aedd61435914256d1450c244e94265cc5363bc45b14749ca9d2d4699de5a9653289b22d0a20ccb3bdcaad66a04809ca2a4abc3c9f14ebb7581f1844f976eb16a5da1e266244e9895a9c4a1b043956b4d848c11169d13eb50da4096aa14d844b0474a9a3950a9d112b5669a4a2a1e2d5450ad719557789765cc53622c30d1469cc4c0906a2a1c2d4d2142bba296398a6e2620445e04ae97646eab3114287d15d631260869a6a844f4ba812a48aab612bd)
(br 154
(k 6 9 0x752044a903595146c9310e3195a92d4652a564c13653a25496d6434da4aa93ad9112e940b345aa2e30512176952a57a4c49f0c28b94ebb2630f40bac348a330475926719a67da7469a84eab9)
(br 160
(k 7 11 0x55468a7c62aecad0bb908d12b65a4552d93a1c315126c8c13a61a988753665acd112749b29b22ea395a184b55dbac4a965668cb4e883548cb17665a1c499cc96a6d5a1a4cd1cacb5ac247491754854c9d0e242e910a98b65364c4693a4a97589e95a2ecad988bb74a044ab044188f34aa6123ec833947daa435a861f7553333d908d3849614f65a45d3f98ab572bd)
(k 8 13 0x44c97a86868eb436c226cebaecc49993f908cb2e6635512f8aa3351131487421d309409692e4b0c24d33d0e92e6624f64250e322632f84d144d9b23dc8ca1c4c6329b898694b4609b274cc474a1f45759435450d4b47bc64a19d3315c8a2a62692c27522a72aa49527a8c8e63a4e54da0613650e98992d4f4a1a5b45758c8ac3451032d84dc42a51934834baf023652d4668a32ceb0d22b5d23be329b988ad1448ba3245e5b8910f429a5725d498a32b514240d16134d))))))))
(br 85
(br 131
(k 8 14 0x15718b2d26c96bac96a57271218a8eb4668a46493a1b49b28609034924e75aa4e922691ae6823a5494052d25b19a6af4348bf2464e244c1758e334d7260c6097f4725b2712bacb35022a5010c7271c6b95ecd46597a314cba68e59a93512256977418a8eb4acb9869592f53580a3466959968cb9a94548c75a4c74a4f35808a34cc99a7691c4c50b3576154cd5689f1ee7d1a68713e9b13365b36572925632e325161a136e518f2b1a74796a022fccb15a549732da08cb46442cb69a56463c04ad2772b948cb38ce51972b51c65a445abac69ae66a99202568cd28ebd315c611ead25b474ada61fc5f47c94bbd762649dc648ca52ad06789aec9d8ef9693b94cac3fa3f016388312a54bdc89b1c56bbd7ea5)
(br 141
(k 6 9 0x12e3f91e5dbdc4d48eb2e4e34e3e4c4bb7ba9c5c8bd8e86cc74ad5988e94c8ba0d76ef24e9aa8e45ca777852cc54f28e77a9f3b49c9b7b89351c93cd596bf)
(br 151
(k 8 13 0x2ecd1264a2ca45ccd4608c1ac91338d029a8d34bc5c21c3acacad2564391e91658e93ec8f5dbdcb89235687727c87a388f172a371850af52914a4ba8c40b042f4eead11a84a528f5dbbc9aa3e40e4e1973523f29698a54a5762953571a9c53612998d1226bda08bd468cd9a8e54ae5232d293bca72269b60884b2d1f1a7130e689bbd464245e903411df292568f9dea55684f597130fa9b29c48a76ef21281a772b0ef948ef52c7d32c71d631f4258d2bac8cba38910eba0d1d7a44c75c55452b2638efa394749d053232ce394898c0cae9d7414a54a3accb146811d2bd19a8fa6475a966abf)
(br 101
(k 8 14 0xcd44c89a6a334a0c4cfe283134fd5c8488e9743fb36464f4cdaca6b4d2628e91d66891b345ea8313ab93d27e99c4c8eb369b470e64750eb091d4269a25c9b19a4da9c8ea6a8723a3ed0e4d54f4f2789e93d4891d44dca56cfcaba6a26dca5691948cccbba5255e7e5353511a81a7cac53cfa53d221f50f473f94747bdc4749944d3e5067e48d133f95f27eae4a47da569f226609fca4a7b3fa69350979f9134fcfe47d35ee1a33526a94d5d4f2727e526564653d4895a58e8e44d09253274f90320691c75275388755c8ea9dd31f27e1ad1dac91da38992629121e6a59481d15154d5d2bf)
(k 8 11 0x12d21a4b533410d21f68e91af463a4e51d7f1d24e639ee77cd442443a9e3e16b1338cfb8b9ee4b44d9d7294d5de3ac4d2573f257291323f91d7d92b7789f75c4d8f571a67188f7b9473ac89aedde26c5f2ae7bcfc7b9fcef63847a5c3f91e5dbdc33a4e1de8e2f8f73ec94cae7e3ed3ec71a26088f5d93b2952351d8eef56d344fa7e538914785ecfc3ba7c94a3d762f5290ad5eacc5e957529199a93d3663a25e52bb7788ea8eeb09f59b4e2e2f51d1478914e9edfca393f5719ad311e538a5bf8bdabaee3e4744d5471f19a59c8e8dec628d51a794f27b5b9d87b4dbdc8e8f651bbd7ee9)))))
(br 101
(br 72
(k 7 10 0xfb13ba09154c4d3490bf3dc7bd256a27cb8c54c53e88f3ddf6a92628993d44d6b1908aafc9ebdd0f8e896e6496e25198986b4ece306671d856993a64a2a2a3dc752fc72a2a3aa1e5db58b5394519d50221c3aa7c4cc3e464bd1f2fca6c3c8abdd2709)
(k 8 15 0x7f0976b227231425392a81080a8ca8da532404bf548a317e93948614a5d213e5fdac728ea8112b230bf2589f3de76938489f2825fc248397f2911ee9899f463a1e18e87dac18d2a8125e8f8771461e938489323c4bb1e2673146748a33a53e1fd19638499fdee25d7e1f4b522a96b3231d2394a644cc6447ba626243490a12e8e5408a39aa472912d4a6d64ad69a38f71fe6a91a645397ee99384b8a16397f6b1cabe93d2fed68123e5387f7b97e9313e53c8e12870a34ce4e3de262850f848f743c9fcc451c9c87c249597e28e4e27cbf8992b98976d628cf741cbf25626697879316393153a0e5f95c7b91e03d2d5398c638fe7b2265fa1d024fc9f26299c9c5f64ea714e97884cc51e4bd3f0f41e4621cf743c4bcbf878bf7bc24639533118e5fc4d269b))
(br 95
(br 151
(k 7 11 0x77a8cd338c849363ace3b5a0496a3258d6b09490d7543a08ef34c74d744fcb54594a9463936425a6688d38fa4c25aa37596753da6a890d525c628ca4b4ce3b292d4248cc4ee3470a3759315c8a32964f35)
(k 8 15 0x2443e9227513648a044ba945296a20c8a4d6c62462a991224cab471a3c519014353228eeb252a59d871a0cb3a78eb4d95c4a5de49cba1c69126c56bad02244a9bacf7116e3a38eb3be6a62ceb38c94bbd09529ec4f4ba5aceb408d352854b4e8e34c8ea666a871de21b638e8e329471ae676476129312221eeb12281b58f7498ef4a54a2e4eb9a941096ef38ca890d96bae8e3ac7ba4ca8aca94a9475a3b3510f75d1e363ac91122812129323294a943be82595c74756d0c8ea1228d724ad494d9294d48ea4c5163a9b7787d17484a52a511d4ccd4cb95a812a299d1dd6e912da392d898a59384922e8a406764b5132d72728f4528e7bceeca3ac9328a93a76a59483ad1c45c9d4526649cee6b07))
(br 105
(k 7 9 0x9f49d3f45c3fbdc1fd8e1cc7d7b87d45c84bde9ac146c1ad462850e265094791f23c35c5d2e44d1714653d1f1f4f84fbec84a9e8f7bcbc4388724254e3294a968a0fe8715a97a5dd628c245468f12252a5e4e23c7d2ec3ba5e2707)
(br 93
(k 8 14 0x5854d26e60a87312871d28a53862d161228a7d8e91d4a536e9109b386174a544b92225d3606e974dd4b2f1094d9233d21241c97498831d23da5d020ae975287f27e8f13040c25292a30f2feabc7dd23bd5a47d1d44d8244c8fa1f0922e8fcc65e4a60efb1de44d4356847bbe5e07149c4e0ec70e98c90794a76312a693753d1f2f286a6ab4b2961a2b049ba56e9848a927a87a7e4fba43eb063a50c3b9294f92947ba43463223e53071294787d43b0626f712f4b9134a49fc3c9fa9e9ec7dd247443b1c9729d5a2273f276a4cb60e27c4aa9d82eb)
(br 89
(k 7 12 0x21c7f23a850ce49a5c2466219443d3c48cf63a28e129dc6c8e853a8e9e4267b43226c1126245173fab453d45439174793e21d4ee3182488a33f917126c14f90f13287c6c87ab52e43c4cc6c87b048ed0d4eeb)
(k 8 13 0xce4b1070726e499dc28f438ea2653d2f2027f83a1c8ca267788b87a3c4a60e44d3143e5e9f2363ae1e9b92d83a4e41cad9088ec6d0723647c9d0e1a5194a851cc43dc9e5ea72523dcef2125db58911854a1fc8f0ea874087536646424e33ae8e0e71d44c49a3c8ec3c8ec7c359461cc9b4eceb3d88b424a3bec89c5d0eada187b29c9ea4c98a4e43e129b2624ae12282e3279312570929f0e8fa8cc393d3bd3645dc68f83ac25d6ad2129e89fb8e269d87b938e375a665e081519264589f899cc84ad60f67f9193d4550244d269b23a584ea476527d0f784a3a38ca389a4e8712a21eca3aa522a5299ebad8222d2909b7bae4948994a6aaeb1025293d58cc6999019189151c9c5189928c8b31897116a5257234f92916d4b203231329749c4c75a524d57250451a572952cee0ec7)))))))))))
(br 103
(br 148
(br 132
(k 8 15 0x3947d0cb72a0432c749eb14394d28ead45ba7472a3447e8a8ea945154223d5728b071cb1b1655155250b2cba514b728aaecbcae97f1b2462a4ba40b2ce3892022f4a2a95158385abec72cf5019790f1c691d5ca2c1c95cbd9643c9ead4a54563699296838b37da46698fb3dc4796e599a4779a71f9d8a326428e56779673dd3de399c9eb323dd3dae9a36f10385146a89f422acaa295f9eaa5421749f15f54a0454a65964c5692bf3d0fac2d455f250fa30a41d6a6950862a857a154453944984950912c5468d30da66c945ba4eb54c91d1655670b5d18a5bd1471cb4b89a32552ce47da8a3ed075a887529174c53d49859344a93955e614e51f6b51f7655157a27ae55749e9f671cfd96344a7d165b4d)
(br 131
(br 107
(k 6 10 0x1c4e9292a1d34b1c5c8d94a3ee2e50d53146c395a2c30cfb9aa2e3de569f11551446cd7125049da9ea2d25174d64a46d2122f33286b6a8b2ba68cb45d32a9)
(k 8 14 0x8d34c51b1462a660d6a1266b15d921639212ac2ad16b169d14959a24b51b5e9de59d8f3b142588a362945b292b8a8c72ec9cb4c9d9ad6420d966985ec04a9a6b3918f0f0a391a7d872718a8a85eaee8a17745316b21870f10a8327e4e9b2423de569995661ca1bdc8fd8c43cb5f622e45aec8fa4b2b24339699c64bd21116b122eae9a228d7a4b64363119aea9a4e65a4b66b59618486734d1c72d0a19ccd64e31c9ccb477c9474d74c48e951d2bd4a0256e73359da9446aa23144ccd515ac9232470123747116bb2425ece47da469fa78bd26b0125a9ace465c3c65a7e4e1873dd3e63cd492d242d5153e98abd26aa9a4aa99dabc2853b5d93b95883276ef1a7171328dcad16242a143c5aa0c5d9464c8c542cad0228ce31399acec5da5b330af51cad3e4b4a31169db0c4094ae314abb2c657cad8ecd))
(br 125
(k 7 12 0x12f4ec95c7457c7c44a3a2be9e9888ec950a514d74792d187251a73934aa2cbd322f52d4c48ea629b35c20e3a20e5aaf5bc5ca391d295d24bcaf6589ac945ace4a8cbd32294af35c92a6d6f0f256c492b2bc98a6e4a35c57adccba1c54959173bc90aa68b14a5b8cb4caa5ae58d865944850eb722a50d6a9351c4297a96acaa58e91d2949ad2ca6cbd3d3a6631b)
(br 135
(k 8 15 0x47449ec651a6cb9966d728aac8bf28d024995717f73a3b0c35e4a4967209b35e5e5ee729932aa36194528d7657417546d71679ab5e28d8a25ef6c365cac35e5e748aeb5c9aabc9b9ae97b0d964ae733b2564c5274d8854bc6898f25535396193129250c946596f4d2a339598cb2dd773309b749254c94d1ae98c9493ce5464c51f5b8b1146c314658abc93a629b65c8c5ad862be9a474cd19b31928af23a93a8c8c89b93a665e2a29928e72e30fa4ad33c08a3528b327a65cd495d46c64f6da0c59ed8d861665bd8c62db59a25e9b25ec313a579426915e6198a8d29a57af442946a5988d7116cb1a29eace7665d514f45bcc63b1b)
(k 7 10 0x9f2629bc74509962a4a13e96ad70c2575233e9a24ca6c689525264a2cd32af0bf25698accbb528bf13e5dacd9a2cd2b19a5dc6d364ad4f57c5c578d1257192771d45c335ca5a8bdb292d2434d52c6dee50cb7243231462656a6150a52d2d52c6dc701)))))
(br 142
(br 135
(br 81
(k 7 13 0x46d512ae65a9a74cf4a19d5152c4235526697a588752f472ac75a4d1965e88d1754246d03548819d51230cbd488cb40d62630a1c4935b88b5ac97a24495469475645bd44652465bc94b2cd49545532d10bd8d87584aeca59c64d9768d8992249ca3ed10af44c95092e9434ec93b08bb116e3a38bf20d22a5)
(br 141
(k 7 12 0x1310c64d8e559926584b4cc712b713db8917b2979a695739565b0d0c6caca0cb65136e5152954994d4c646a39212654b6d1398693950e9a4fd6598d7cb0a7251f1252ee2588fb1b2b35b889365396594b5843ef0238e7e52da5394ccd45990d2ce7e4f6a65866a495a351)
(br 76
(k 7 13 0x931479db0c65a6b2316651d1649c0c91a5ee330e50e065b9d25c450d97359287dcd42366b253a49aadc438130649a964d4b7a19199d89b24e464f5374645ea6d864d4c328733137235994b56cac9839aa4656e8ecb818a5cbc3fce5c73f1224f4b73584f26c5794e6b978e5207254394722d7e32d2ad10bf619194960652dc63449b225f6a5)
(k 8 16 0x26c4d952a51c747167230ce4d844aa468a4468a54818899aa84f60faa9212a14f909498711ca4f926a924249a84d20e297212564d968a449513e4a8d15a94e4dcf75da84ea2ecaf24a5d8d149566a9468712a425523391f74d5e890a674748c2a52291a8f252b34d58b2c929624944994b335993f4cd762daafd4ca19371722b217dba44a94e1cd235789348e1228536604a9d0c4dccc509964d98c588c61dd4a68a0c5eb024d49a2a4c6937d90911a52ccc54bec92a763653723598af24cabaa265d0c9ba873b27ea8ccc4da128fc8d76b7))))
(br 125
(br 101
(k 7 13 0x14325ea1d64b6953231435a8b55dd1c9c897c0d522445651a49aa49a1744dd689eaa5695670240c2f636913189f11648aa454a244a96b395dcd43587f40d0e4a89724481abc8797b4457857aa4d19784cdcd2a565630d1525885d1528d12ab15798646d0f21)
(br 91
(k 8 13 0x18f2770d12659cd4ef15e499371710a175422857a2bc8754962214892f4b1d693421d525889519a711de8ba6a9911b43aa4b11088735c9b1be045496a2e50a2e4a94989b0eea99688da1c9b5e98c419c63bcd3a9883558d338e76284c631d57809574ccabce61a2f4c784890af5574b636a50954e509509213a48bce50938917588a131295549572bc54a4d1f0bb2d44aec8b893978994a8995c844c848da554a224974d91f4bd0ed1)
(k 8 14 0x13922e194d15c8a7448b154cd45a83953d1c2e46e2e49a68a4c54a422ccef8d8b351c938b91f186a1a84abcee2a28454c8c348e48a9625d24c9a2c56516658cb4931654baf4c60cb3512258c54ab8c695d68cd12aa92f44aac7022549f12a12aa44a9a44b66a12b578aac44aaf5764d521257452ae908899cc5c22c24595421dd5e266674997b1b52ba48bb021ecc66b49a4854a2a43189ac0c8c4b9874717ac08cd268cd31a4c5997a2248b54a96361532322f470cd86a964a852d2455d29287f22430913250fe4dce45797a5492b2f1521dc953f8bd999231b5288746cab922548af4bcbda299)))
(br 123
(k 8 15 0x13752ca6966516121b267a08d9a7cac84c8c84a2f3b1a645d67332ae86a2e4ac919712a54b032571742c9481a46266b322ad326abfc94599a73912b55cbe7e45d332ae84a2f25c08b34e459aa32512b819372f52a6484a464ae769988198ca52ee7248d2b35c9b9795126a509575454b0316b0992a8c5fa7659e46212b326e66b70c65f976294af519572a3352dd66146a52dd3626c99accbf4ad264ac8b152b324c779ec3ea565f92359a8c49b024952b52a6606215751174f16651912b530222d2b52a660210b2b126bf24e9a96eb31662dd269b8b85baa4a3ae4c0a662b1b132a789faa4495666254298cd4a7a8299a5f592f29f97747818b524c504bba3a6aac9267d24aa0abc4ca6e1a4ed2b8a89925654a67592dc50a4e12cb)
(br 129
(br 81
(k 8 12 0x15749cabd6496a94396728d8b52ee864645ace49ec6caba9f259186c95381272632ee6a4c4389514cd0c388c3250e339529144c987546ae3649917652aa63657c9ad5ca0c9e4a162631cad11aebb1a2a59c93314a43d3c6b9cb5749c57abe265625dd1e877d0c6424af9286751e86c71de21cbb8f8d755ca9c7e862fd478da4c29cb52fc5e943ad319252bc38a4492a1da219ccb2fd7647c5592aef38cabafd4b2f)
(br 101
(k 8 14 0x9ea86544b1abcfc99c9c9e92b4f2bea1aa254cbc21efa49d1fb1868a64b19796110e4bd0c5a72e466fab1d5c4c9679393f2852e43cbcba1428527a50b943190e54a32b525e689439fd14735914b92a9e4fcc3ab8b1a9c92b5d8724a99d5d4f0bfabc7f062447d122950c6c1a1eee30e495af3f09b1f387272e74faf987494a198c4ceb498cfcbb97cd4b39974e4abdf493d8d622ce7f97a422bc7d14e914a8914ad2511a53cf446c7c4ac650f2316150e8221d43c38a70bb43bc83dd0e9e1ad212545096a87229514849ece49ec6c5daf35710e58d0efa34498a878724ea1de4868b1a1d04a1976245a34fb197b49c98cd498d445dd0e5f47)
(k 8 15 0x2cc599de71cd41c9c74724c4be465c50d2a54a14f472ae53c8c53a2e93166668b32ad7e53cbf90a96368527634cba1c91949a460a79317e9edfc8cd5cbcd0e7e244af6886997f194349d97f43528b321cb28dd813449d85fd6d4b21b65364a19f95750f033532661c8c5499a4ed0ea5928d348c9317e546573f1de5fa969d95195a945f986718912a526d1978b327b3514f472af2324c59aa235d439aa46a397950d273f1519a93d49a4638e8f8114e25d7e9799a4aa944ab463699)))
(k 8 13 0xa312f5d937331a68fd0c979356989961cecc9a8630d0a4c96e4cd47230a3176cd2e46c9269bb78b314aa314a49a6e6665ca0dcd8f6049ab1f57ad8bf132cda8c6c4ee6614ed98d9534ed2b237338bb5c4c89dcbe2e32d2f91828ec73914659d0c65cbe3e0a39d8a32fee73919a6894a992e6b28975e676898db8c4c4b6d363632c5aadd171894fd794c868e25131b71c048f897aec9b23f5b998bd29497a64a3958a92949ca6497ade762f450adc9ea56938d8e92dcd78b8bf11f9ca8c8fa4ab732c50a964ed7e51c6dc709)))))
(br 139
(br 76
(br 104
(k 5 9 0x10343c9c92559936f71f68183fb0d03358af26c55a44ba7bcbc6196681afc5f95e95)
(br 71
(k 7 12 0x4644da4f251372d2ba40d079284da4e1a2dd27809272562a26d2796d0466a5a49519b288b19ab724e61c8e82b1272849092c493c0682bd22a2032fa2871c36724be323dd0396d642c539868fb40e4a2a52796852c0e3248c61cbe034d)
(br 82
(k 7 11 0x30aa6ce54516e729693a69a50e8a5166a1d5359cc348692a4be8aa696538c6bd045fa4ec39ac0448eca575452cb392734d349656196534ce397c649d8a9938d74669a2725717ec324f2f9a9ad334e9a0c945f96e1b2d326e724e64a2463635e5f2d)
(k 8 12 0xb7454b2c6466962455d2a6a372d2d23de8248e9a2fcf79ac9471a3626cb3142e38789338c96b4e0e30cd78092333448b4dee47cd720f194b6063350f1ef034550126a5ec647ba3281cb70237206578cd5c92d51492d946697335589454d57a2cc9b3348cae481abeb22cc6bac4e91038cb369a4646bdc486a8a96d64598b949e07352724350158909669d34d108b31725f9274dbdc96a330743c4d9af012e2808b98ca5b031bdac599f643d6e5a47bafc9a9f635e32b121ea3d347dd064a3ec84b34f716ebf2d62ccce47eae566865bac672495152773521b395363635d5b16f254644dd0e5f3f))))
(br 88
(k 8 13 0x2bcd71ae43cfb1c8d7122892ecd425c7243d4d2ed1c1a492548656c89b44a049c9254053927234cbba6d1c81977591c8a919b2115e9ccdc5089beb88b1cd5646d34ba244cd35d025948192529eb2ce48b8f27227ca5a08b9acd8c9d232434ab5c9ae35d3b57850aecaf116ab61d34cf0726a3dd01a090d4552dac88da68c34e4b8a023ee93351876524e7dd64c6a5b4d2e90715eab1ee87accce1356b26a5c8e44d9f66b9744d9ae813dba491893a9444a8281233238193b7d86194591aeca19194069b034ce0e2ccfb7487da06811f6a520650df759978a950ca1a4f6524a748c549e8e40e47410ef49e4a96a1a80d36368f1167b91b2bc83c94839ae1dd5f4d08352ce57615f1b4d90d40566718af5642955f4f15e87cedf6b7)
(br 94
(k 7 14 0xf71c7033ecb1a762ec8520669936579ac5d9a61dd5e5d9785a90ac3116b90fba7abe4222caf26d2a34d7f0712151c579365d1729da1293136813d87b8af96d042e64297d345f92b654286b3ecf7206b2afc9547c6c7d8b32eea6366821ce5e3dd0f5c8f78484abed5e4e4af262bb4dadc87885618a6abd664849fcd457cb5f6e9)
(br 70
(k 8 13 0x1a56f311d3250d2838e9b8ce4ab96e5868a4be4218b5d9cd645492625481a9466c6c66c951e51ca53342cdef1b15f2f42895bdd09405652867bc9459c35d20d72f29f2125486ba60e4953130a4ee4af72726bc3471c24909d3071ee9799b015bd0497a427b88959448c550d15e6bc045794f59bddd24bd8f172449c46199a7b22a80ba60e40527242b925ed71762e5f6af1f6cd5bcd42ea8e334f7498c5408b91530d19b0127280c845995eb49475c8b354c950a2e4bb1ef250c3528c549933406b32f47884a032f10acd2069c9b22bcf62bcc34291f2183887c84399a6345f72f21e1de0284b347d8832ce9e4dbdd6e41c62cac4d90983b4c86b0c2bd8a3161e4d602b30ada964243d359893b92bedd34d)
(br 64
(k 7 11 0x237752d28cc94851f6e916e43dd3592369091921a8ccbc7dc84d64651b7b909668b31a659cecd9285d34d1ae8795219a5f9ec5298671838b330dd2334d75bcd44897640cfb4949099a4ac6d1e1ac5b4e2bf2560e3ed031ee819531b14b07428cd35c9b2eb095b8b316695bdc61bec84c1dd341)
(br 82
(k 8 15 0x1018c9a48ca5f65057ce4a3352729aa13412422a6124ed642acd39792d1a739177194a99c22c891129534869494d2a6f3912e45d6434ccd34d36a61c6890c695978951f67192abd8bb778d9a1a4e6912a210e64acbe82b71032dcb4c6e6223761969434664a5b448e846692a69233719c8719232f1f681a426b236f72728c939464d2cda68819ef2f18e4660707ac91b40d211664dbdc8da4acd28693afc8da56828f172406d246d25485016c8b734e724948d97192da434ae339b28fb1f64c527ccaa459732b91ad3464a8094390b643464a50e1a2465a90ce68225a97adc90c1eb2852627d8fb30e7213943ebb3121eb2c66b210f98a735d1f680c850d394a9a66699864e5217de8480a4a4e61a84dc49ca1e48e1b59a681ca247dd947d96f7112f80d666a34c9395eb321a84bbcd724a2bc899abec80c1e82e9)
(k 5 7 0x1632bc87cc52719aa48cd9d8b9336b2564953369f0725e6b9392259a22d72b7)))))))
(br 145
(br 88
(br 135
(k 6 10 0xc4d2492cd45a9334d3344d9464cb0c4d499619735913580a425ae2b27125658b3748a94c96f45292a69354f60230e422de2b3b)
(br 129
(k 8 12 0x7f20cab22c50b0ca727249519a78bb27ec64b551a28915158658cc30fe90d3d5e21c9128f4d93b2cc495246501a68bb9c89cb5c48b0d9659486a334d24f398d8ab32cbb978c55146bd3c77a333b92a3c9c87d244969b28cb34afa7877b0cafac9192349aa9e4e41d25236c511ea99da8c4e632968d7929794b70219c8329c5999635e32370fa5972e4b6c697886d64ed3928aa7b2c92cbc92c6e7e2a47f13a48c651e99)
(k 8 14 0x5246bcd4a0a6aa29499dc94a0932566926dd399a96b506572d2829a8bb28cb732e9b211d28c96d516925e98f2752b9a895945b1d4499d2499c869a53d63176c3266b22d43b97ae92772528b4d266824ec51b5c831469f117477788f2ddc70d1ae1af25172997bc5495a421aecb2dc998689933447987632834f8d9252dcb91ae5babcc34ee2afb165969759e973154c39a88b30c99a68cd22cb51ae997b8cb1ae8f236b71ae997d85ab2c93a3c8da4e992ddc701)))
(br 94
(br 160
(k 7 14 0x11b4345c8a36290969851cb451c250d486da4052d9392d4ee8649e6b072768a8a32ce12f71368aa1aef17143909748a54a92b90884aeca7abe5efb14677a6a49cb920f098d92b3ee5e1df074ad1f9c9392659703)
(br 178
(k 7 12 0x46c9543453e7a5153b8ca6a4e55d968a6aee1a2047f17651cbc5dba4a4a8a8784c1c28d0a4c927425319c9d243434cc69b0f0ee425362bb094551ef721a254a323697d3d1e4e63e21d4e2329eb0c8765c0c8495e4eee22b357b1909a38c342576fb)
(k 8 13 0x45472cc486c9c9cc249ca4298909a29154349cc26b215f2120f09a6874c26e39b12dac90946496c869a2be6a4849921293a8e7242527658bb3bcfb74a7c8382794d42c1ccb9090328a9ac1d0e27327292316b249d399ac1c9ca930f256ef51862a6b073edd2c321e7d89b62ed64b503242fbbd95d4549ea8b91b991555cb0cb6de4accb3eeea51d492e7151f654606a4cf48ca635d27258e6345be8fb4347dc254f21a3ee1345b89752dd3921ae928a7d95e5ca4e999a89b5252b11ebb21281b2c5dbec618e626da65d909659a46192284dc498a1a4c612810af809a299a6cbc9c8714c483a36851b2e9348b9ce4e9d08e9409194e5324ac5dadc7d9334321f3921a8cc1c4668ae9ac9074e487a72b71868397293a647dba66a3ed0321f0953c84d16e249c42a030721240a8ca28f784adc9ca32991467dba69b53)))
(br 76
(br 154
(k 7 13 0x5bb5c2ce064060ec32e44060e2e4a119b0d47e0630e1e35cb520e87abc87ae483a1ec3058d72028cc0c80bdc619c70f10dac80a1a53d3d8191587cfc59a8a6695920ea0dccd946d5e46d076190f5ce04465461c55e4050f93972d120281a1a39519207012290d406a608aab24cd328e5e41d0143682175190e2a33a586a5)
(k 8 14 0x10d28b192da848e58cce487a063361a68953251367ba067dcb4958b3a18b924e5ac067a435070e583d963219b0d1731514b09a295d143099c8c74ac4db94ef3dc86bec979529c9970396d648d961546065461e2a33f2dc9db4ca92a34520f3984945584a2d64c2ce51b1530320f099686bce483a132d808a92b25293c818af24d4aa31dee98690340440d6a3116a54a1a6921a2a607658cd3416ed14ae0e3bca981812947071de2e5a703928af16ed154d2b1c71b16593c0d1f80883a034d15252d752d516122b2a33a45ba545ba86cd868fb236a1bde2b41))
(br 82
(br 154
(k 6 9 0x1273dc8ca546b95e872429c972114c38c95271232868fb8088b87adc969262770780a1a153074949dce6064953987a8c30e02869f6e9)
(br 160
(k 6 11 0x344e53bcb0caca28d796c849dc9468979909318dbec97a42ac8a3549724ecef74c34438e248525429254792d49547030d1a68d120ea996a1b01087839075b95b2a3033dd46435d309)
(br 172
(k 6 12 0x1033ec868c38ca429c86993c5cbdc951f6873388b2e448b0d1e4852d42c1c22e0e2bcbb7d88b87adc90a72969197b92d4e60677a1ea30e5848bb43e1ae9)
(k 8 15 0x28496912b72068f1b2a3242853a44b60e749254847dce51a344fb40d2d978d7aaeb71b2a31f6851f6e9a992133483a8ce9618247b9093892d2851e4e50a1c519364a95190d285d2212ba8c9392dc8f2165e1f68523c839f6b790890a3c6cadd9a43ce5435d2692128d90d4290943d4621a9cbed0f5b884a4b0f74dc4839192dc4293dee485094399a40cd920f2d5190d3edd2812ea4296343e4a28b5d25444b967221c95232711a272a1ab711f44936a310e519ee4aa3c869b2853a4439ca4a9454e52538854ad51e31c6bc0c5abdd0f5190f428e574824689ca39672549b240d72574e543632395d221c490717484a72cd1caf720e95176e93487dc248792f28e072525e849d30d1c719b88fb20ea8a1a5d65aa2c24849d3312069dc650365))))
(k 8 13 0x1ae30d970311661c3c838aecc61e316072508532c99d5e0e30e065161f210baac889364a9519d30d0af728a9b28713a58b012a2749a64356e62552ba88f20668c94c4ae275b28b72ec6bc0ce320f0f728a1a2c242e461c860e25477aa325173218191b3443eaa4c5808a3254e9868b924af78a87bb1428ebacd2ca72a74519d2a9848d730c6b9f71b2625495192c0c6b94966c3449def1513a8a99a41d6b0940d042be024e4e224a9c953030d761c1c9c9530f5186cabcd7334b95b91b41d0d748bb274908a151abc80a4e871424eb0c2a60683a45964ed4f2728c90dac9c483986225ae1c50653a8c93919669ae5cadc2a8c3366b2224fa3ed03465223651998b2cea20e74b343347bacd464c50d465965b9d2d721a81c9c9599640d0743d4674b0d0335)))))
(br 88
(k 8 13 0x12b3949ac64a0a6b2d2924ce5b211a69da5654d2b1aecb34dee4cc52b4c559471b30dde41d1f71c349294f23d3b86bec53e362be3e2665652495ae30d47e4a4e4369470d1a71f46e5a23cc332c44a8e430313ba489930eb2516722653b8c963293272e345928c328e430f2364accb2ee0e2eca9cacd37b8992ee1f152ca9a9352e949564909747da3235ba96551449d964ad465bcd67241dd220ec3242fba68f740c71a076b23c6bcfd3301)
(br 94
(k 8 13 0x28c48c6c8f93b21d1ed323ea6aec5d9370d27e988af86b8c45495c35a64ed764eca1c9d96f70c79d9632d927a5a6e58d4f51c99ce52b6991549d3325a99a8ca3a56d31a69babd8623269ccc8cced764ed2765c1c9593650c9b4c93b50e0e2ca9b8d9594c451c9d457189728c4b9469b272a28e5a6c249894d84a4596197092129b5dc3c4ca5a1a76b27b3b21a17612cb93884cf52b27aa3d3c366c7318d85c9c45ca136321e3e435318786cb0cb990c0c5da562d54d0e29bcc495a8f4f8d945292a6c2474cc61e1c49ea02874de3e1d5012ee42fb)
(br 76
(k 8 14 0x40c49d0387c9469c6481cb48cce45d67223f3d5161221b4524f3d8092b47c95d4487d162a2a49519ae55d45cad45caae9d9968f9a4879ef658c8ef3dc7796793c0cfb96d64ae893dae7a4f545808d32032746e5a28b2b929251aea925aef50e1a2cf073de2b4110361a9ea2903938c31f481a4496b34b921f4519a6b9032e69e4568a0b15e2bca93e9196691548a8a5c886d643496d65275167e564af1c72721eb96883aaca50c351921e50c0469a372d52cd46b8c387a0e8090343d1b1df191c67d91bb28fb46e76226070d5290349d1b4648da0674c351e4ac81c244d9970f1af1b1de7bc667e495272771b465a34d)
(br 82
(k 8 14 0x465ca495a24b61b0724a5da36495c70f1315161a68beca78fb8f93186a363ed1b4294554539839094e5470313943c81c86ba23c5cc851918b39868bb23ebca6f0d14f21a291f1c67da728f212b71728518681a8e5b5920e95a364245dc3d1b5090f46d5e25707263736c92b38c86bec8dc3eae4247dc3d1bb28bb1d2fb24a8cc1c51c3c71c6e76465211f70946e5a4ac92a4e4e50b0721a8da3c4ee0e2265671a8e074d12b2768fbbc8dbec51b8e1a46d1f8091f3ee1253d314948f8e58da1486a4aa3818852c72b48481a43252772726681c7e0f412e68194f8f8d7515273393338cd35b893c1d011530f1130351893c1dd335)
(k 8 14 0x109212a9344c50c34261e2a4f78d97590a4c8190d3bca91092139442c944264b6524b45c48c549c3eaa4d2426e34726284a1a90884b0d4619b253957642552811f6938d141e4287d64718ef848bb7d9a2b70af549155c9a26698a2bc84aa44e4550d2428ad1eb24250713b1f28b2117315499073bce3236fb5b861c1c49643034545a9493a59a314a96bc343293a624b1dd54d5ac25034121e81a4e12243d735915e6bd3c559a7278389d3643ea24aca62a120e87a45465647db34b95b84ed6444b5c81d3c5793a4a923312b248c9d96454464e9ac8cb3a66241e8ac31464c61e4ae0e4c4b77db5c395862a5226bc9c1c61a4956e74b350224265c0c35e4b070cb28e6232e430f1464e959579ae2dd730d0e95960e879ef150c3508af54c051b35)))))))))
(br 139
(br 94
(br 91
(br 117
(k 6 9 0x2531d18a8ad554725abb13e9c913a58754a9d30d2aa56896b8c935d89322d334f9331772d26f299cc1c5d93144e8e59d13177379991394c2490a5e4a5670f)
(k 8 14 0x15a5f84f23cbf4988d2b51d0d69f4dc4c4dc6c91a7623c9726e26bb2268e91b6093346d2eb309b29627070839d8932ee369196315e931269b0e64b936bb8991b1369759bbca19362fcb98f9452cf1d137278c85693f571b3391574d8987b25e9d94d8992aa524e8d8f789a1c9093e8992f9386998a6e0225aa526cb98385aa94349329b86b8c4a92912f43c245f90eb929e84abe0e4640bcd71f0873faccbf7b85dc1c86aba3651dba88cd76ca5968a49eab3906b2cdee1d602285774d2d6234f63dd165da774320f2f89b4c5d95238d323bd0750d2f948a7749291de8790134e5f1d25e47c9c978ef4be5296c4d0e22cbb07b21d0c80976831065dc8c7ba4c49b4d5e184750cac521e9329c97b8d7216a711c769093579c6b925ae91ee80a6438d438e9074bd43a28b2a5f439392d5162698ca536fb))
(br 96
(k 8 15 0x44c4792e979097bd148cb9413989d66ba24e61d65494c6aa5a4718fb38d27598e95538e9a21caf206c39ac045d9c69a89b2e90711d7189471c050e43ceb7489b4a8aca6d092bdef651c6408e3498ba34ceb21ee343853c75097b95940498c248eabb198983996469c2477c652a751c63bc71c1eb2a58e320e7dd6487a0e811a6719d6424ba4250e9397827e8abb38c63a4e261d6a71d693748e316669c74aba8627c47aee8b1333ab2c241f6aaaf7bca47787f17659c249dabc95a4e9b7b8bb15984bbc3fb8c3fc1c639df0f439491df091a6994ac542bb2921b953495516a9aca519187151c72dac894ad4579d735187153e83946471d1c71cd63a353291ee83c6493d268ab1)
(br 76
(k 8 12 0x9b22c80b0c7d986ef14e6cbacbf25a24c63d1480962651a6e5a68c72fc71a1c2fda6931dec3a1ab44b849c4c80a558e21cb1142976994e1a6619246ccec8b5784922d7f071c68f89b7b8e3276f71c8f73bc49e348fd94c22fc61b1c89bdc4a91989a76e326a2858e99b4e021d70d0717bc752d6c883a1c38e031320ebf17e63bde524748d2e4a113569c04515a71958ce47b98625d4e2cc49bac3fb0d5e1fc83ac484a55a62cd033dc869eee35fc6c2849b6990120669b645ab8d8634c4b97e7b1c669a1c35b0d4a31c69a069f0d6871b271901be89b52b0cba30c4db1cbf18e43a9d0238c83b4c809c6c39a8972324db1ca72bc71afc8ea52286128cb4d272f)
(br 86
(k 8 16 0x2549cd544871a625316cd14273a115389206625162a1a739968bb2265160ed322623d43a2bde33652728c9391b284a3274a869ca4c8f939a1d1f123bc49a8f392629cd0f424e521588a940c748ca42514749ee2bdb2932727193930e026cd1f12244e32034b232f73a46c95321d0949465024743ac65634d1624bdb274915549551de54cb45cc560e294b91c66ccc458c74939532d818912a6022a430c7c54aec77c56134128a938e38ea1224640c4c40c24e634c22e8b131531d4c5094d863a0469c8caad1d864c4a91ee989c55e22c1045d149458c9c44b8e2a13223da4274a054b29)
(br 116
(k 7 11 0xfb4b495a4c58a6c5790a27d2eb32724f8428e29321a45a1e8325b035795b4cc56e1f2959bac2148d57849404a14b84bbed0d425d611394abdde4d44f9949b13f1981b0c4d9861fca6c4d5624c27d37137b9130d6ab2fa50a6c8343e0629c9b4a5d626c96a52c515ed91134dbdc83a9df6c71297784dc6cb37b8852049db1c4fbde06bf)
(br 141
(k 7 12 0x71a1e7f21c59bdc77aea2a6c238cef9ca9c618fb69a5c759f63ee4234e5e53deeaf21e435017191d7bafc3f95ea593b4a83fbac589d6af2fcf629e4aa42af2fce3071c63bca76c92155496d947ba43415c87bd348aaab412d6aad96923dc7b9271d2ab41263659c8eb28ebf548971df0f4050729e93bde528517e8384db0df67b85fcc53b1232771927425de8f)
(br 131
(br 66
(k 6 12 0x13945427e5a2fe1a2332d434ea2fdb2808af30e2b592329992d4cd19629b280d34998acb165a30e2a80d04aa8e323ed38ca02244b918f1923339968d38ad9425d86484a9758eb578af2962729)
(br 71
(k 6 10 0x25972b4c64b4a669b2344997222c938992f4651361b1c48d862c67626cab23626e3176252c34dbec619363f9135792eef)
(br 56
(k 6 11 0x1264dcbc61c843fc4c951a64053634ceb5598687123718eb2e45a91713639292531355845c85131272f61a7c24d2a4f90e3fbbc1ad8e24dd613675698874a5de4a52f11b2161abc50e2640586bf)
(k 8 13 0x24c3b94227d3634c4fb0c61bac49abcd60d69f26c7da4c9f2f1a6819d62ecaf206c3ac8509ac9b978d3a5a1c4d9033bd864dd2d454a691b2975ac44989f21dd6204d33be1221d5e95276172159a8b52590940880aa4a4b642ac75a393e8094572926ea26b2f484a0c4c952fc969528c9155c9236c8d450952364a75289591926c22eca12129f40484b94a093f630b6898a92850e2848a4d6438922a969454b6c64550e2a643750d2508a1128a1366ee1f6a5a1d84ba51480d2c238ee4d90318e933589b284ba43cbc5795575973211c64a5de212bb758af1427f69c4c759a677ac69a2341a54ad910eb91de4a93631e7621dc645a44919c63ad169dac42acfe53a86727b))))
(k 6 10 0x93aacbf8687baacbf8089b2ee1ee309b639016189b44dc70312250d135dbbc4d94326d7650dc6fb))))))))
(br 91
(br 88
(br 125
(k 7 14 0x53d1d44da67f1d643d8662a5c30ecabb1729d2722e6b24bd3525f438ea26932529b8c3ad833a79553dd5b1234f95329b9894cdc9aa53432522662b41c09290ef1b43ca1a8315253271ca92ce6caaf15e5d886a4c7766877629414e5835715e22cda2ed2f2bdd615289908cdabcb434c8b448d75497230dd2456d22d4af9c90118a8ad3ce341eb33b2724382db4d5e5c9230ee932cd9b1f)
(k 8 14 0x17ee31269b19a4dacc47c613d89f9d88fa9c52a0d16d32262259a20da6bb06953475c75d2624e94c8a16c94b4b55d5149fa8b4d8c9233aca6b4c4d986e3ac8891ae44aa5591ae75ba46b9d6b9a091f2b2451a65b1d68ee946c916b323f371c66ca674d9cc34509434ed664957646ca1b0c99aedde464bb7b894c6459d3cb99673775c3c619435348994f9dce5764ed6626cb319abb7b8af1dc3393b3b3dc486aa4ee8b136993b30c39a4dc7010398fe8357cb1c8d765146ba274b12a47e46606861fe66bb102618c27b2831b0836c9218fa2da6276bb7788334c619729713f619cdc6554951424a952d72b46b9829f25a60aedd707))
(br 70
(br 142
(k 7 12 0x34cadaec5d88549ca44865ee30d39caae4bcc7a5c7ca1b029497715176539c6264ea53471449132e4a91c6996cc3436499cbdae4cd59778bb455d70f1b244ee61828329c50ace9e166c714ad32ed5a2e5c62ac639849929d123051318eaf4dbdc86a6e3bce3a18d738e3f0928a599334bc9fc4dae515217d8cd26dee1dcb327dc701)
(br 154
(k 7 12 0x99cbc52ba47594a95276566b627dc64e68e65cbb8a8a12be5215f218fbec3ad2653d5e4a5598fa77071394c5271b2b2ced4a6694f57bdc46dde59929455f624cb375c3c2852f6b890b4d5e13afb618d738d4b01)
(br 148
(k 7 11 0xf738caf1f71f30aca84e96442aa6ca3ec7d9c6937292139472a2d8b4d0fb898cd31662272a5102c5508cd31484a963e294c56cd746299a4c5014288131581508b3142e33bcebab9434c4b1ace4fe87076c8f72267dce47dcbc84a034341e3f452728789bab8a5334fb41e3e21efb5790f514f741d43251d2ab8a9579b315)
(k 8 14 0xa90d73ecd242503312e274c944a925394d2b8ce49cad284862e756123e7bcc47bc844aa6262c06ba614b2aaf090d39c8fb97a0f01a291f2ece32ca4e63e58d399d8c157bdc8fc1e4a3bc9092afb13b92c1c8dc045cbde2a28b25203391d74b08a2d8b9388af9b93b2f1365c95ef72120dd524ca544e94ae986d04389859090f3950d9890959484d150d9c8fb2435d20e31603452ca2e58a4ea030d0a91b9f661c56821b30d085a2c04a0a03154cd64879717b893b6459667131b2ad91399cbce91b29cbde1a28ed91d2fb1f689a4af728f0f908b28b99d8cd3a52653d5e2b5b2f71d26c8b37bc3e6212733226e32caf78489b24cb320e42b4c89a629790dacb8c4c6724c5d24c6b2fb10966909899337494597b5e034d))))
(br 76
(br 142
(k 7 12 0x2846995e9319aa710e4ab8c4e5a71f12a63c543a9c629d123ad133bce36cc344a5ae3bca7758872fdc7091157d8d96b8a724dd70f18e5991f2fdc6304bf8d8cd26cbf366261fc53e731f0d7131b250c95a6f7097b0df621c9f2fdc63ed13698d346c39ccdaf01)
(br 154
(k 7 11 0x236d720eeb1aeaf17eb91f687b34838cd35df67189543dd61eed307f69bec5fb8c87bac8b652023bcfba58fb7499a43d7ec3186758f7c08c3aca8a5c99a9f20ea28eb868af80d04719a68d9257d9d72f)
(br 148
(k 7 12 0x574b519487c95153946197e3a5d689e04899ca44cd3979912fce961a949395e20313a98fb3ae5e41d011ca19202a561d645c65e3dd07b28a1cbefa35c96b4e9a1b2652ca850c2a512971404e52e94341c8fcbeb3452261b481508759685957a3f091a67589384a1ecd)
(k 8 14 0x7bd851923e50e134518e8ca1234603391ee9c9b32d27683841a948f95eb9335457b83a63f5d2768fd5545849093ac43bec93a8af78a9092666cc1ca79572ce72f7968ef22659bdce3213151ae66a761a2aab2c24618d7aa8fb86a944ee726cd1603411ee51e5a3ac71bdd0f8c91f21f1923f2d128f71c67bc24ae9c71928e99cb4ea3dd0d4b53a4e4eb6c8871f75525f0d2275d21f192ba52d047ba6644da64bdf745809074049d95e8fd5493a5f4520eaacb62b5910d898b33ec7db348cb048cb4449b4dee44d452124ec344ecb66630d0f4b50d6c86bce450c249ba5f451f697d66034d))))
(br 64
(br 154
(k 6 9 0x24e98a94cd06a19aeb3b8ebb4a4f0d1ae6993b6194775c1c5089d536d2ac8d730e5229552285d2fb19a618a1598a124df6365d70f)
(br 142
(k 7 12 0x69a4c908c12a65abb287150fea72864b65ee319b1f0e96997e1a6a5398a52259a3ec74c7c63c9519438c72fd36f70a12a4548e6ca55cea285b2494b49c537535130d126599298d8893bd864bcf75d850ca51575c3c719338c93b9ba3e23e5fb8e8709)
(k 8 14 0x87c9464633451258ccb48c9c674cc43de12426d255d2d8c89d7483d3dc59c3db34d232988bb3149d388c53669a43487c64d9429d35911f9889f1ee264b64e2fd2f27d360f6ad4bc98a7d9a27c56e8a93186b996335ecaa114a61a36748c55165f2d1a71f7d8c31d693176d91124d9a2a18795347c4995a34daf2f19a285ae7b15a58d4251cd76c8bb2b48396b0c999c63a5d69f8393144caa8baa107152cb472c7e13291aea193b46d43718932edde35d377582e95a89212593448f9b38525ae92ca9da3f550ba54a43258389519ab4a248fca46baa44fa3ee925b597d929564e9089529cc5d94a4964e8713e5db3449e770925aaca6dee3346692b0913a4ada42cd642eaa4275a67bba61b41)))
(br 142
(br 82
(k 8 14 0xd918eb92a44288986a42729523918e69965548d39087513e8fd9490a25f64e450a9e1a152bb2ce1e34e1246cfb38e026917e2cdb20b37bb64c2226d923e7bce4e9508bb4cc7b9c74d1f76321287cdc4aa1ce6c85122fc952147d99553711ee0d225612a1176719c4b93a871bec69bdc71df47daaeca80871bddb359112718e3868d91a671eac5d9663f112309cdee38ca1c7e123ed1b80d044490a3ec8968896bee42728d12255329)
(k 8 13 0x12194a82711b235d261dcdaa9049905822fd52851d67b8fb3ad5224d5a891263b83bdc529308d91850a1553726e8544a847d943848a1176d726e022147734512224d130a5420c9b60965365155c8fb35cbf136c70b2458eb86a6a22cdac110ab944849914b50ba34cca8b1d67da9d524344518f1508a729b43dd8e6bad5424e42ed12cd1c680a846ba2aa94a9a4688f72ac42a6c6ba9d1225cbf26ce235c7ba143ad3e896088b1844db44688d794a82711f631cb224cda5c54190a255a1dc871de930fb619016b9ec47df75710e7bc5480a42899eed31d643a9d423dc458fb498c74da147d9ee891f621dc63b936a15c8bb46455c24ad15e89212d130434a852a75))
(br 148
(k 8 13 0x19487ad4638af4fb14369ca1cafb62841b1c9f5aa14879ca1c52d365161acc51d28f10aa72fd3e43cd759a742e90a5f889995165a90953aa436a6a3a49f8aa4a2bd0f1ae9f20ea95a86d20e9f62a842c8c71eed15789f6c8fb8f8d130427ce2c5428850f7654d21b61266b04126697da1e84b15124b5272aacd2ab091a3315693910f90b0c89a4e84a632f262acb443490e6190997bbc4e5258990f57509978fb43c699089b7ba7d4224cd9142ef39469a7d3a750d94595222ce5083699077db446997ea93d95d1172139459aa4639b27287128487a25a22ccbf549eea65752d2ab212a4749553a642729a2344bf549ee8234ce33945dbbc759c6c710aa9978d9136d108323e3e9690a7112d7d91338e3e47d0a8911e5faa489907909d234d5d2672197a853e22c68a423ee6aaf214689379095d899d2a12427dcb586a5)
(br 154
(k 8 14 0x3ad3915f191d6d91d653982629196688b21aa75ca247da6252c71d647dcc586939ae41d72a12b2435b2434d35ca74ac99a5a5121a47db3672334eb8ca5471a3e3bd1f7d93b838eb878bf3a6023644a9a4424e50f202d93a47daa6e23dce9172510c371273591ee668713a52a6912a669d22e43a52a691090d406e241cd33ac9caac98c8eb27bb285fb8c8fb4cb33ac4a9d2fb4f91b1f6d317293b8ceb978fb435071f7011b22121e7ddc480a0f596192d2631f24e96bdc8fa5b0d2670715ea1c0682a5)
(br 160
(k 8 13 0x1133dc25576e327696bec7d9098f8a5bdd09cbb4c34e0e47df75f0f77dc9c5d9eeef10d4491f749b2214d95c9094046caed522724ee1290d5474a134d23e9dd145d9f72d1f8944edc63eebe4252d6990193907779474cd1f1a68393b71e5c7d9d75f1a2629b2ef1ee71c9c163ece3276a2c25211a67195777c3442cb44bab0b32edee7593b2037b718f720f1f38da638cbb779cc4e5091f731486766c93920e71c25211f7318f98543484d853196d74ab8f738d5b9d9396c862bec9caed5e434839debb2cc9db8e3f43)
(k 8 14 0x494d4cc48f9ca4b762ccce42e48a4261a72952254a90e9389145c9129f1b2c3288e521286ae4a910e843dc87da487c664a2fc2d57ea92270d1f75d1f695989612a65a0fbce9c484dd48520361a283f92d3dd1663d747b976e51ae6391657a567269169928a99692543d099c90da2dc43a8c243477448d95c88554844a7c5c9522287f4fcbc44b0c3ddb24653996f44a2334e91078ca6296a135d1769989b7b88b3ecc780c84629ee80c344d8eee51a663aa4d24649cc3480912e9176a1232d927284b4487a5aa9b8d3450aae3eceb9c8d97492d47e0e555311d29cc3498d74629b32dd690d4e498d744e6034518a4ecb6a64ec54a13451c643df7312c25dcb48fa02396625765b39b28b936442a847193a71618c518a314e34a89d909c4719b238b4469a1242531b29b2808e362a844faa47b9f64367287ae65f59)))))))))
(br 131
(br 154
(k 7 10 0xc521caac849f95eb12cb2f272a4a061ec99b6b345f8bfb6b5c5893e778b13bd5e40d7f3b2424a59a3bd3358933979035fd147d8eb4ce564b495ca672207952777f2b671a36024857f3ecbda429ff5d5f506ab59)
(br 172
(k 7 14 0x2748c8c5869026750d466ba5554740642a52428a965528adc8501a6a34466ca43501a292daa9558aa645749da69d2429821dea11a963bf965456d2514b2d5515a98d3315f657565293452931546ca49690220d0190896d5475c54c498345a492d4e477d161ab1)
(k 8 14 0xa2c64749a3392329293351d23a4ac43be1a6895b90884a5b2f44c8aafc62c84e94091522b433bd321dea1cbd133a48aa8b214691527657c3477a474922a812aa9295b2158d0451542494a76c8a7429454b742514a0cb4929b296d74aac849092faab454a4551332a90d14a2a4289df468a26a5332316ba31643a14995528ad91df572ab2d5268e23d2d18e9f3bcaf91ca494a12669194a626749093a61a4a513689294e501909252529ca0321252d143499945469325dbe88098aafade8f1769f2deaf3be46424e92032113e77ca4699de9912e8998d90a3477ac52618e759ace3292969b2bb18a931b2d092dc7a47651d24f8eb979df5b11a6998a77dbc6b93e8685d848c59695535e43334093946477a6469a4274ca466a52496428d2064867e5788177ac68f4d)))
(br 129
(k 8 13 0x23c9aa3a990fe9888f8cba492c6c8c88b2454d1f73524ab17488f2c636c51365566a39535468bf588aa9632f47893a96362c51d29aa55694d4d582555372ab4124f452771d2731912f7d8b1cbe6f354cc044d5d260a3646c8f19ac15d8992be9fba51b6c88f1015289158ba51b62d6caf8999c8afc4e5e17e4c54ee54b53f7495f49d3560cccb39212c45da0258d355a226af13e4d54e670c55292d58a3cad94f577488999c8f23357608b1cde3747)
(br 135
(k 7 13 0x1168da6445a368f26a58d244e9655253645a56296368510e4c89f5698223e5ea12564c9434d636930fe5791d4294714a94cbc52c6d1e1b258c9443c6c9295980a532f4c9293344bac5824a4b151d5afb15a1ec3fc6d4e4bd2e16329578e329d3747bac8e91e2bd324a5335688f2528728e9dac582ef2969a8c146d624a447936a54d46095a93979019093524d7ed7)
(br 128
(k 7 16 0x1fc970719a8468e2772cc9f5289f49abc97c6c749273454397a3c5891ac122a9385891aaf9c89b6094b15e9a94b2797a369924e49c8d57ab41fd824e52f4c8bf8d8bf56b8c264ad5797f4f9592bd2389b4c295d248ca58d8a1163494ed824d53b1164da8452a4d32d7)
(br 132
(k 6 11 0x9727c4996d56c4c4fa1c31636bf1d2554a1d044be674d127295688d455820ff3313b2722aaf4cbbca19d2609294c8bb89b4c295d23051b4392997bac469235094d17f2947526d7)
(br 134
(k 7 10 0x8d294a09654e5623bcd71deb197a3c9787f5f8c54292f1c66bac51f1b26a122d73ac58bbe662bc53bae8e1af358aba444a929aa3a38d1a24c6b94f49127392cb1958b045f8ef3ad622c48dbacef9993956446bac9aa5ed76c9253be2a28455cbc6cc4c9fac445afdc699)
(k 8 12 0x5754524a69a634d2da23ca79398a23d5927f06e329632e9fba66a28735ac955524a4b0440d0d63150a544ac29895d4d65a4c5257184ccd440ac62a2bc854b58b6513574ab22bd6258c97b5c9aa7db211ecd12f43718ad25ec15d8e962d6c98a5e25e864bcad4d55e3ac97b4c69d2d3f4984ea36a1236afc089f25d59112af10291ab2851a29889faaa2693b291b15f2b6c8af14597d5497d6caccde5a214e9126c1a4ca4778fe6ed3744c4ba1efe1a6ef126a49fcf64d42154e7f176efab8439fe3631d5f292efa18748cd4bc9cef1628a89394a3458d0d1f47)))))))))
(br 142
(br 97
(br 135
(br 107
(k 6 11 0x59a068cac421d8240c81a8c97589035dcf4659762854e19611e0c5c9945197f6d29d27330ef508e5485272910d4088546d666389945b64779cb15)
(k 8 15 0xe5538914f8754bb2cb5a8ea68a1a6f4b26e5e116d932c32922af928af4945ed95359ca642154e4dd47579654bc6c5a97a24c42a1cb15387f26aa129ca5a369357850b34872c52ec10bda99435467e90ab42c57e2dd16264bf132deb1a8aabc51a5da210ea725c24686bf5e91b12e8b908e349465a62a74f853d0c2c53224d6f53115a1d7c58ced66eb052a655e51d5924e5215f2f15a44d1c98ca44c98e4857b3d53953183578a8c15445eabd7630449b9456af4b358bec58a6a0c4a12164a2d4a122aaf1633b126578a15dd5d6e29c8a962af28ebd11544a84545d7575194d22aaf28aa12f53b1768ad5d5aef18e55c9acbcb3c8c65a7260d1c265969f89b60ccd4e4bd392e45695e4658351183332268cd1d6222cc15d8b11665fa65b303))
(br 129
(k 8 12 0x11b32c9eaaefb102529fcb5a373f25e9f071a8a6a5d8775889ecd54e505352cc8cac4a3a7aa793abc554a3a8d7628d551473927b25539254cc53ab4a696a44e5e55e4a9958bbc998ef1332b44e5e4be4e46495cbc97ce47db068ec7266938bad5ebe133391632577880d1c60d5d3e24c8752c4c9833d10e4955a4658265ac67ed71392a2b114e8d95f65b6492cce7e5ad1b27aa71324948a496c6d913286ac64e264a36b893a8c53a5699132b1099a8a6b010d94c899589254d54f3d1b24b9514d54e55513abcce5ebf)
(br 125
(k 7 11 0x8510a8ab1c5b9154290d65c9c42926d721a9a9019d8d129529af921296464548726a91c9c4058e25da2b79babc9589adfc8aa02b735e6e2bca793a7c5ba564b66e4354e286abc4d6228cb7a8f139494551cabadca39d251d5a5bd0e2aef176ab9012ee1a4a5ca909014f83b96ebb2c5de28c9f2032725aef538e546c546aeef2529f6b8992ec89b94809224ae525db4493a6abd0fe9a9c65da7d5f2f)
(k 8 13 0xb716e4bd265d87f58b5ca397e13f5b95f2314b5bc6e5e31caf16251d7f1b93b8c13295afe7e38c6c9fc95a7c65db24ed62bf938d91b2a3afe6eeb18e4fd7651d62146b129e4638d3b29e4e2dca12f53b97bbc95a6e4ae5e22b431732852d999d64b6862de772f17a928a3978bb456872b7793b4ac93c8c4ad7f1b71c24364c71225ba7c2c5d2346ae8dafe4e28e3b98f2b26a90a56bf9787721abf9b85b9332346c132af91a372718e8dd1c8d9439793e5fcddc62fd1369897c35af01))))
(br 135
(br 73
(k 7 13 0x172e3196bf2769c939a19392fe3e26e1a38e32990d9428595455916f29197194c8e34a5821dea2dae72b511b50cebc3875ebc97e5471dec75d1ed6a71768d848b2c4dacdee81ccc237532a72f94843abd522dc4cddf5325321748ef32c43add325cbec32dee4353d7593d53543435f709)
(k 8 14 0x12e63a0477a0690d1c8d98335166a52062ec81976a72fcc7408e32e4eb2be6a38d4b2f0f76389ca54a32c4f7579393dcef538305c665a9c7bb1c779eeaf3dc8c6590d44d36185095990907189a6c89a8c9994eb37789b0ce611334d9d44a53650d4a0cd5ebb136a77d88b212bb4544a96b399354854659a46a775adc778a1a9dd6106bb7d8539625bbacbb1d7031355dbecb5a3655565a1b8e8e3acb13dcbb9d85fbac53a86e30a35dbee5e4f4f731c59bbc8d8a74cb8e468714681898dadd23a4b7ab865aecd938c56ac69a146b510b851d689a63652334519663cd67240ca3a6ae319671bee5e9f))
(br 132
(k 8 11 0x31c93abc74c7c13e43adcaf5dcbc91ad61fd0e50c74c7e8e48d1f9b88fb1cb72fe7e50d1f286b72564dabcbf97bac32d275392709b75cbd5e254a31372f17649cf58e404935fc0c4095a47d433f8ab27c8dadd4e2ace927c8d8951429b97add760a19ca8c8dadc4392aad102e92669ea522de2a9949bbc26da69c92b256d32ec4a94ab2ce5462edd22c32f1234d4e55a26c4d966d313ba2aed8227e8124c40a572f4ed963bc7dd4d4b27aa7cec1ce8a5a92a2cd4b3348d6ef7)
(br 134
(k 8 12 0xf73bc71a26bf122578b99a8d9408993a54b2f0fe7791b4bd5e38cef538ef38c77a5eaf3dc8c2c489c8d46364b516a58a8e7231d270553e9231f6593548d8274a7c9a9752d4a59c8f717e858d891123392a51965919608eb32ca0bbdd2ab15e5f88cafc5faa64ccbfa39fc9f26aaf7b9332bea3266e916251a65de152cb0b551933393a63e5acef1de69ccc89b44fb97a4c6c8bf2bc9194f3f26f47267277584d89989cbc5f95f271971f7184dad44da368b1361ccafa89b299136a77b8f72bc349365ccbdf610a21532d91b2539d4409721ccd94cd45deb7)
(br 129
(k 8 16 0x8755c77cfc99a7ef747c77877ce55a0faf74d59629d8227aef8d8cb46caca045fa369317ea519735af91b4fcc1a9aac3ae3e1d71f578cb7b89cc7c4c9fcaf638af778ad31c7bb051b558a714126672ef15ef71c6c749d1c2b5de638ef3dd5e49d3950d7f3b1471518ca26993165ac63d1e3e98a8e7223e9ad7c508a755e3f47658a73dc63c9d829f08b162a713177a8c77a7a999c87bbbe3647cc76085194f93a9cc765c8c578eb2be6a26d02264af29d4a13671a6457a8cc11f6aa8efb08ef31c4f470cb2fc71d3d322edf632cbb539395acd41c6b22d4a74c9b254a042fd325689b51a950e2a47d1461c5033514e2fd46a555865b1c21d96a72be4614ead1729c952a33043ad5e21da64cd8e31cb55fa65262d465bec5f9df33152a72a250a8e4fcd910e508e66a91a653f2f)
(br 125
(k 7 12 0x28ec7090ade6e2de4eaf137748f7a6a7ca59531eeb7abc7c5d95157935538692a353133355bcbc5d8c7579de2dec254c91bbe87150e35b843aac625ee94952b777843bbc179365c8a924ddeb7176a797877aac7badd231a65d9535bcbd5f1b0f7266ef5b8f74f877a4ca525215f4f7b9318f9579badea61ee5cadca59d91f3be462dcabbbe8e3bc237535dadcababe5f13)
(br 128
(k 8 12 0x266b725628323a3b1c919339f913638b55fcdc4ca8624c5fa64a94a56a48e672f13e27d4e50d33638a748cb54cd6f2717e4fd357494714f23ab9519793ba1c7c93a3e31cb789b4c48e8e0d98dadcbf9b85ba33130a75bc6caca3221c954cc8e5e2771b18e3f89957c8e4ee32762fe36658cb31c65cfc7197f5319697cd5321c7231972b46c9ee1d4e4ad611365dd5c6596e2855597dac6ca33955a87d23e7b0e397a7634e8e8713653ade9e1967d29e5567e95a6caca441856ea59993546c9aa8ecb1964dade82f7)
(k 7 12 0xb72bcbf0d69f47c7787fa391f918ef5b9234fa64559672a2871ee8e54d3f1de995bd3c26dd26589b2e52d5b9672771b3a4cb304fa51ccb2ce9fadd1610a59514a54cd044f96e4fcb7af8bf27e763945bae4a52ce91a3ccc9f9538d89b2856e1f48760ad4252acd3cfa18359136a923729538cb2dc5baa5295a897e74cc923accf49b959b5b2ec08cb89d853315))))))))
(br 135
(k 8 16 0x1492929cb1471a07651c662d1490ab2e503fb050a27d123bd3a314cd50893b8c92bbcd73a9073bc839de304a104ea472a4a7122a9ec9c439468b3651a39435c9f1320e77b34839c68724277a8d032921aa2a024ac71c4ca31decd1c73d949074050943477c56b2990c1508eb41c909474d15e51cec65947291de7194e87469071de8396e8748457b3424dde2854e65a8cea4bd213345396e8726672652a34096750c80cf441d0f2f21acd20265652a34ccd42bc9393e5e90a26305275150e2bc51b1ea77593d14f2b8192927a94d94c52534518e57cd60e4a5debd24a83a0631d2740ceb35e5e41d2951e4241d2535e2631cef102d751a94729599a8c5396925268a52495a93351ca9acf6024d471a029ed34ad9089ad2477c4c77a733d29a83cae5232cef8a97115f13206a3d8c81d164ab1)
(br 131
(br 87
(k 6 11 0x94a72d123294af4426cb492ea5892f51d4a4ad6b21252365324a642594c55ea932d0bd4ee8e5d96f95c345897511eb53157b3d2523361aa4c9453ab69d951958e34a67255d7735)
(k 8 15 0x344d72dc51a9cb78815d93553b1c4850d34682314c7103212430d3469a4f458d14a28fba4d945d96262d34719a662d057a2c4a48819098e869a34d13952d6428d8f291622d4c55d9652952653af6be10ebd1a263d9c5dc850db7a3c6b8a71473ba3e0628ad711f032c66bc8502404b729c55a3da24d46cd7c80a56992ac5d846aeec695a034d638935ac4daec699768733a2ece33293240e028f13662a6aa75ecbc809263654631d215d845aec9351e0626b5b9389ab352199893a774112131527529214051a38d334d28aa088728e9abd1469099b35c796b206a32b24e65280b1c45c9c748e9819217daeebe2ece32a293d04868bb40d27a6903afa9471a645dcd481a4e32e66bd97a7c949415649997a9dca6724b451ca65640c674ce8e5653b28e58d36c6ef))
(br 119
(k 7 10 0x18f290bdb0a4a257292f6871525eac8c54ce9a5bd3324a9129a97a7ee224d4d6b95b1d3150bd4dccec6514b893255d0497d6438e7654533b9927a4d34609d2a1af68f0d125588c5ad8c549462a6aa79e9751d297ac45eb168e59d473149aa9c92a6a9d25e92ac66703)
(br 107
(k 7 9 0x14114b4749d571464cf3e9f28e404a5b29614f69a32d279ad7c5290e2327f2ca99a3d629ecfc9b90349d3e4dd2149ebe206b14f67e46d0997bec7295749ebe40451ca53e34d5731e5e2ec86ac4a8d067f13)
(k 8 13 0x50e2afb1c669c4c22a8d0e3437d915758c171a07472128a9c64fc8f758bb57c47a7e065ece3202d389cdc539d611f0d71a272f27275a06435139f91544c84b8ceb40e6e16789a624653586b8c89aa240509ac9352f662fb1a284bacdf97623e8e4d54f0397abc22afba38b892180b8d13212226e2af90d46e9a439094cbee5e23d0d44c27e02e31213f8c72eebe46e5e4f8d131d5efb9badc23d2f7190d455f6465d623e0644c86bac1dcfe3465e4fbed6e4853513243c244c8b12f68f0d27e909212b921434864551b7194346ca6dbc9cd7cbdcbeb64550d202c72cc9ca7cfefb34cdfa8e2c6b70357847c349a8b186a12e321aa2a6afb32a4d53d2bd3f5ec0d4f27))))))))))⟩

set_option maxHeartbeats 4000000 in
theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intro c hr hb fixed ⟨F, hF, hc⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · have closed : ClosedState 0 238 (0x200000000000000000000000000005014000000000000000000000000001, 0x10ac0008000000000000000000000000000) := bundle0.1
    refine use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, true), (122, true), (112, true), (136, false), (131, false), (129, false)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    exact (List.mem_append.mp hq).elim (fixed q) (hc q)
  · have closed : ClosedState 0 238 (0x200000000000000000000000000001404000000000000000000000000001, 0xd4018400000000000000000000000000) := bundle0.2.1
    refine use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, true), (122, false), (124, false), (112, false), (106, false), (118, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    exact (List.mem_append.mp hq).elim (fixed q) (hc q)
  · have closed : ClosedState 0 238 (0x200000000000000000000000000001004000000000000000000000000001, 0xd641a400000000000000000000000000) := bundle0.2.2
    refine use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, true), (122, false), (124, false), (112, false), (106, false), (118, false), (121, false), (109, false)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    exact (List.mem_append.mp hq).elim (fixed q) (hc q)

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1.H1 := OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1.result
