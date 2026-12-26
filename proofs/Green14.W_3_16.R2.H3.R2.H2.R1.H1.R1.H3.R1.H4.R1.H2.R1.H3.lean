import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-
New certificates for the first agreement at index one. Branch on the
two possible colours, propagate the forced cells and retain unresolved
boards for up to seven further choices. The picker favours a cell in
several short residual windows, then cells near the centre. Only the
one-cell-per-board property matters to soundness.

The 238-cell checker and compaction argument follow #361492 (11311945),
based on Michael Siebert's lane-parallel propagation. As in #358276,
mask only after combining the red-pair deductions. The window scoring
adapts @para1lel's W(3,15) step-six reduction to progressions of length 16.
-/
namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3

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
    ClosedState 0 238 (0x40000104000040000000000000000000000, 0x10c1049040000000000000000000000000) ∧
    ClosedState 0 238 (0x40000104001000000000000000000000000, 0x10c1049040040000000000000000000000) ∧
    ClosedState 0 238 (0x40000104000000000000000000000000000, 0x10c1049041040000000000000000000000) :=
  ⟨(br 136
(br 74
(br 152
(k 7 11 0x4cc49d8eeb236d718e45cc7a18d70af30b1dc21749fac2acad37d628cb31461b9c47b5cc79ac0c5d93f55891439324de1eef0fe779375b9375d9894d4289c4912029963996fb0db628e7658ef6191b2ddaf0b)
(br 62
(k 7 10 0x3ec911dee11564794470c8495aa2acca45daa2284e12c4709a5863cd97651966b9610bbb8aad1b242b2ac3a93486106230ac3a9245620e6db35c498fec370cd4738eb1b6d75d834962ab0ae7088b55cdc6bc6c0bd628f618eb40d965d)
(br 72
(k 8 14 0x151124819866287f1e45ae113e618e1b28c35950a2ec6a2bce1168713165a30e9230e423149f176558b4659a9a42428f3191b2428f37862a3cdb3d86391e31636c3236db26e63b850e3bd0b206c72eccb5593731c9bd95354f944709073d93e3bc188926b1850b13630c04199167f619514fc6d91e55cb439a2c6dc6d7640cab659748d8ab1249aa168f15ecb328cb694c50cb353497d59461cd4c223d3742cbb13685b2cbab1)
(k 8 12 0x619d66bcd46b9713ce6bb128ebc93bd8ac2b28a7d966a491963bf121774a49d8a35d2db290720e5d666c21af659a9842beaa4dd079ac8449d3b4deaa4a52d5946ba4e31ebab8d57125745d997553892b20f2718593d858b811e6479070ed3c8d7859ac9591b23e02612527f13e80a4d861266713a8313a9f35c3acc21d6619a92faac050f25623e6a4ea37036382e8e7be85d4c8799844ea6f81349b517430df4e3554a443cc35120679cd58ae1075d44a21766d19465975620a2c74c97d4b4a4e9438e64b895500e041ca923898a4934862a64189c5c359))))
(br 154
(br 152
(k 7 12 0x49cd7256eb1ae126790fe24cd2912e69fa658645d5717f376d8ef2bd560fa69136791864990e55a45ce5844917e610e24cda48da2e0cd5e45d169158c0c579724acd8d5c9ed778231cd332f4e25c911d65ce9c31c7148f044234cc7136e71871fb98c339d461863c8c348dc465f769ed85651aa619635d9fbecae9ae53d27759631569bdc4b1d9455a975d13655da5de3bdf70b)
(br 92
(k 7 11 0x51cbb976eb53c519872707da8cec6b8fa3527d188629f46b9d4923bcdb13ec33c9634ee4235d2303176d493249d6554cea264d74886bd8c6bc9c6bcec8198a5fd3ee62c693a7cb1a9f6518b53af94f49e96f30fe75862a7ec3a78c79dbec25f63bc8bf1d477ab4bc9aa91a49772936317f4fb286d94436ca29115675266a30b)
(br 72
(k 8 14 0x18ee71deb11e6117033cdde8f88f25e2e45d0b4f8ef4fd0b1de31a2ed51423bd16691269922eb1a7b0ca488f83887858af8089f2ecc342cf322f01b18870fec327c79aac9bac69ed723640d8e2fc38b1d362ec712068da6c9bc2dae354c557cec6b98e41cc32c5de2ecb34d8f3354e21aaef2fe16eb18630e0e30c9f7993785c9c6b9de314c74ee6e31e862ad379591f23de627c31cabc3a2c4b98f510caaf4fe0e5746393f49dce8ba0e799d76118e75d4602e1)
(br 62
(k 8 12 0x1574958483944b109f40dae3ce4e2ad29759d48d87da7ea240c9fb08844dec61a481b5c4fabe9e35cc39d8ab1c5d7711622c51630d3f010d56b9d6292eb20f2720f3b6d8eb4046bb6c4d9ae75c0cee2c4bbb5c5595f4f0836abad277793b3cc79abc40cd221d4241d0138b5c79a032725247bad16142124d2c326ea7b5c6a91eeb0d794a6e41dab3b2529bc9d3fbd1428f903589036b86941cd52c44fabc8393e77b5e9e1af5120f699d8ef2a3615a64e36d032960c6e2b09a485a0eb113e5f6d27175ea493a763bcdb29e9f7994f4ac286e235ec3378183cc0c3ca7e02e1)
(k 8 11 0xa7de4af9566394f296ad1ae75bc8779d7134929eab8758673253cc39094f3cdc41e6e215ac7c8d748d9ae30cd7a7a4e2add7612c64fc79a9763bc95b4fc9bd5c7995e4a587211866b87575e66e226e8fd8c3cdae31c9f61d3eca55cf335c6a8ad618f36bd3d2727aebb0ea44396e49863a7c93348bf2ece223c958eb4fc1c34d3f010936a9a7033c8c713ef309230cf250d3bb4c0d4240c63a56611a65f9fc51d8e751064797e930ab798ef81b1532e1)))))
(br 144
(br 72
(k 7 11 0x6342c6ae2479d44c52164d95dc490fa88e2206d5216c32569fbbb5c30de621d5f83c9c63857c0daa1f6af768af5585d3b476e9485a3f51315874f1b662a162adf617e9f79cec53dde798db8386b8d757c0cf326f079e83fc0c40dabb55f4639562d12b63a76ba41cbe8e74ec0eaae1)
(br 92
(k 7 11 0x2fb3d0f22747110d74228e23bd0b550a724dde1e55d1af6152606d513a3ea7a3bc9d216aa31ca10427d27472554a1d293d554e26909fc29a14ecb1a77951ab491de57daf7d9e879abe7de14cd8c63edf6a236cf3b08f313e34c9381b86aa4ed5675)
(br 62
(k 7 11 0x77ac2a4e146b9de20e71c0881cadc35d29eb48d7386a253ec2206d50f3691c26bd4493d844226e70d4434a4f61d4e549da56b8ad230ce15c6a24dd431e727b0df493857d4561b883cd44425d1a63ce4e6b9952869236d49b48d31b679b5ec275)
(k 8 13 0x2e2d5136751c4a9a24d48c7aa859d4481cf5553a9695e46d90763d7495cf43d9a7554e86392e1577d13ed513ede9d53b3d17627cbb13e83b1d3b5d0ea9493b553889bb2a41c85a0f29c297dcea4b511aa36d3a3545d8840a13b2bb8d74538b34e89d206d506a1cdf449976e213ed74dc9d3acf481a5254d1e40d3b553cb846b9434eeba5574a2fb5d0bb553893b35c9fa4e9ed846ba9e93b4a49ce355d48d753cbb98629707938393ee9f6110a4e97318e55b5ceb4913ab094fb8842043274ef1235ce35dca8b3082851369d0c74e8d731ceb3d126428d33a881b1cd34ed55c269))))
(br 164
(br 172
(k 7 11 0x31a652067d0eba50c3d2a643b5324e8513eae4cab1ab1039188315c9621aa450754249156d29014c8d5695421d46d8fa20ae4d2a843aac4920f4990745693a588b94ce9463991bdca865262751de79d94819ded518e79943b28ba27eef6a8274a2deb931c9fb1ad527712629952176535454db640daa750bf3aac481a1622dde639743a91)
(br 152
(k 7 12 0x3b44517428ae4858ba912c423c9f288db32c77b5cea30c9f2e8651d56242c85dc42acba26ccb8d1368588f77e5522123655c874ca97243cad2747793ab13088d9042d2ca511864f974b2aaa5b9146d3c875c2c639738d187bd2e23beca55f2a6c6aa1d48e2443dde30c639ce43d1795a6c8bdcd4f7d8db42ce72164edc4779a7534ee065949180e94caae25a6aac5)
(br 92
(k 7 10 0x4dd0721e858db42eee45d1fb1bac36d372570bbb9433bc43e570bb1b5c31d36354a8cddde256d727ebf8599562d3c314ed798d7859291e75f83c9c428fa6544ff638557461d54922ec26d3e6d9d485ab479d54f23ecdb2ccc7a88c342c4db55233b)
(br 72
(k 8 11 0x4ebac87c9cb1ef4ce9e643f0a30a7529ec2d95adde8a1baca1b5d3b1e677c9f2b512064dc8f6189bb5ce2b0e9e3cd0b9d93b93e9415f9516b14779a76393b49c81e2daa24f891f75124ec58d8c349cd79b9654ac95a37951df8526e6564e6156526f95a8e244e98e30d3b6ae9446f2ac5e894f2acc74dc55a6e492777a09186328c32ac5a36c651564918693d84ba0fe3511e650fe939de40e165d6a8ef42c79c9cea0c4491ae329d47798449daa9b933b08ef8d975622ac3acead52be939273f8eb30dde35ceb85974274a635c7a30cc22fceb30cca595a52078510485924612eac7a218e2d17e638923bec25d1d43a88f2eac77a1d)
(k 7 10 0x274751aa27c62369e45889b3a9244988a610ea1a69d9d49d309711d44e9b4f3891e68196342dd61d5611aad8dc69e58e76312f33be4fa517161b14778923087798712635276289316e35d3e395441c9b4f2545425a43bea275362624c218ed38d405620ea49274c50394793a79072a89654eac42e86596389314c2236b1a88277a7d)))))
(br 174
(br 54
(k 8 12 0x8924e92a5ad522e545aa3ad274eac4c4a52589f494953a18c79da7a691914f4968f29e8e4d24a477b0b513ee5450cd7108996b6024ecbcac3079487f9289598ea11dab8a0279266a21e4a19eb84949622c43a40c4e984819de7913e997089b0a29f1deb713a4d8d78da52b12029938cc47793d63afaa9a5207231127623cd3d1df0b0d2fb0e301cc8d520731b493d2b50b3ccc2bed01a8d643489d708db31cf63b4d731c5db553e3cc4dc1ced22e7f6189d3b532b9)
(br 34
(k 8 15 0x51aa31e03510e210cf46393b4ed5431d3baaa7a27c993893dca9a48d9aa41d01a8953276aa13b2b1df2f4cc739df1b9e8219495511e792650a354b710e7911e8523680a64c24a46058e94d54142d5b8cf4d223c5f98f550d33ccf52938b84bc810e142665701a8841264e10e2699ed642fcf23ef8240caaa14692067911b80a65c22c5291629f13e8f28c81a64e3312622747a1a6791c44228695c0ca1a56f33eeaab9)
(br 24
(k 8 13 0x13b4951f4f493a769e8934a49d27c1c49dd683c2c48a76fb20234df652d073edb6772167093b2ac9e2c4990a21d2b25c8e44c92e711ce6bb84c62742894e1d1aa6bb846d9c4ef0313249885b5481a16ab1868f17293a749e46c69c3c6bc0c75986fb1ab0b31925122588749eb846d927839f685d44713bbbc30c891e4a2588690f42acd27d275c21ec9d176ab264e2144b10a2859f6db1864c962efa8a2c4e8e12c44c9c258afc70a5247b4c3fb0efa54d311ae8f132b910b9fca6ca132b94a5da0f4652062d9443ecfab90fab11c2791f627606716aa7c3c9da244797089d15a3913e713491b40c65c2d32b3)
(k 8 14 0x7f224508ca214ef44924207251df51054618852242e62612b24f89f2090b3be621c84271131488568ab32a4498a0630dde79127c0a245a1cbb49998e57a763cd0b759511873d5872a06b7921e79d453d494651c4619e57213eef1df0b1c49495a269e6620b45f8f33fa4e4bdde85a46b2511420ce8f214c20c71a87a5112661985221844f91b2e46a512524e951b2929768e4498b4f228480a44309293c8e44792221144e2e1071ac8ab1363d13e4391e6508f38a76620fe7798436cc64f99522b1))))
(br 184
(br 54
(k 7 11 0x1511e420ea11b679a8879a3ca11c447a36799eb8431ea21d6d5448d2b0c80b842d4c899104e138d64aa959cc93d274bed5702584f269095a7c83b6ea27d103c084fa74e230c385a7031af0b1ae23d87013c857cd37da1680e944d9c53331)
(br 34
(k 8 14 0x63cec95cdc30d324dd1238cf495a6f550ef3a93f2ccf24fcc74c89b90a34cea9925e34e6e7926e71aa8a8994699d4b984a41d17bb8ef40c7e2ccbb3994e790ba818eaa109f2ecf2719eb848389d0c39be06aa355990024ee04659aa799e9a41a67a246e11c4694a44ea5755c08190c732b493d4ec61c7d2f132e10b6a35908596e9b188859d6d216efb2746ae04d23847d8c40c9df8118a7d8ef85da53234ceb13ed732c4f92b3be1680b0cf331)
(k 8 14 0x53ceb23663d1c615c247d4f619af3f1778391b31e9f2f10b709863bdaf371b69f8fbca92b31f0b3b26ea793753f0270881a173b51eb229f37a8c94a7ac25450b22e57beeb23ed0713a9f3eca44e8af35d222a73b1af37c09474fca5a9f2f20e81a77377093f24569acd54618ea3546d9e685bac3bcba3bdaac31e677b5d222be1d1e7511de89264759de579c6b2354af18639186c53487b0932e99453934750ea85a642e9aa4c93a35cea690694e89f3a86ac0d07489c44793a3a9076a9e5c33d0d78589b0ca9dd28852758a3849d6544042ad53b45d0d52acb74d8d5759ae7510a42dd635537811016a8fb40ceb693886ad7c618db30df687bbcb38db3884eb6c3a1b6d517e9dd2c2c81b152224c9146c4fca461a3c708d29d3c863c0c4da065f89b699967118e2b5a68789fa6cc37d8c385e9430c9b8188f85b153331)))
(br 54
(br 204
(k 7 12 0xb10c73a9855084d4c9013cb84c2851568d53cceab930a7d29e43d0198879ae6a21d6f33d30aa78709d6a203ad2bee62174b19ed849684cbeca9c2e62544fb690d2698d56b97663861a872929e9d27a8f27e9eae5e631cbb162c330247e4aa8ae49491eaf16eadbadf63ace735c354ea9ebbe165f461cf60359)
(k 8 14 0x14331c5988f404f24fcc7508c74cb842675236c4fb5cc73a86d9d55ab9042459a94fd3e355b67d2361d5722e4708faa3c1c70bce521e64cb844be0e56ae49f9f6a36112f27751709a93eda41a48f0d2c7c08db3cc991dac35cd54654d25f483d45c25444f932755ccf4695f64ec5d92a7a2a727aa97d3b48f1627db54a1ca477a467dae41fdf6c7a8857d4d5125f55b4d644e89d265c2274d25c86913ae12e71238581302b9bc84918627cc33cae6aa1e4b110bc198cf32569fcec6189f76877ab5aa4cae43cc57a844243d07d48b34fe02e1a88a9a764eea2e1b484cdf470a74b91e664d437dca44cc941093b2d0826345cd54ad1895563493b130a3cc2d109473ef5256a035125a7d947aada6b3ad))
(k 8 16 0x1434f4808eb5105b5513b4cb1c9db5463a864ad43b493fb089b2144fd1b354ea809e441d8ea135280a66a20f30758453e0f65948a1a7f5309230849509734cb1c6dca6aa12485a0f510ca6ade67ae1302286e19483cca6c24ec3cb843890751d8f81aa8d48e270de4bee267a691f66d48f354c79e92731eaa3ec38963a998f3dcc92fb48fb0657db1c38912d5216e10db448b6a359302ac879b284cea4a1a5e4ad2f51e0e41df675a892f10b9fa8f2b0f23bea23bd032492740f03430f2fbaa9632feef0d2f327ea8caca8c6c709872f4ce7ab9))))))))
(br 148
(br 125
(br 88
(k 7 10 0x4db6ca79d7170b225c93abdb649c4bb6d2b4593518b815b52a3146090f2744ceb4f9a44ee5627e6a4eca495f276d869c9cc33ae2f590778b8e74a8b72bdb63ac57b153e7d1064589b4adb64ad0f4a8db24c4db053f31)
(br 76
(k 7 10 0x31ceb22e65abc4f8c2596b236c619844f9ce26ac7308168a2bd2d4d57351096cd4c3610c730cc21ccf231c27cc7a88b3c08168a30d72a115e39cc73684d8c426c63811e6e251c9f1a72b18663a6e922bcc31da99b1ccb4a89f2bc9732e6b31)
(k 8 16 0x43c9394eaf24231dce870db57a4c90a0e38a6226dce17257b04a179a7c8389b225ce79a16ab18e1fd0e3046da170f18a9f4d8717589d242f339c79a4e98c5d5eb709313f496084f9fc932ee621365f2de4212ebb0be3ba249350b0c484f22844e5a6b098250abc49ee621d129b182908b750b0cd249cc744c50b0c27cf22b48960805a8942afa2822a24710d2a1ac84da54a4b044a9c49589b4f9e66213adb5cbb46396627cb911261a892744c1858e31cd3452e41fd3e7d509711f4e226c4fae45d90a4e9c662d513f4d92113ea1619d61874924289d872a44c50a769b24231d42c31864d8b6da04561b048ba84b89c6b236c9318e611c430d8430e92c10c74fa846392761c857230c638b750cd45084fb0ee231186590e76389f61c84fa1b430eda1b76d288c25c8f260d246d8e7639973518e658f260dc66275)))
(br 131
(br 92
(k 7 12 0xc32644c899499ae264fe2ae854ec4daa32d1c290a4d0e24d2153b6c75826546870dea76d8e135e2e7713624dc221d82214e21d46db04a1868ab3cc69a4e56126e11aea18b8a1384499d46da6a6990a2cb385915e6d1263cd743c8fb357093b1aa4cd44e21b6790fe4fe6a75608bb0eb49176932be4224c7bb5d429f13e8d8711ec384ea93126996d89f24dda0eae11265da6d86c7)
(br 62
(k 8 13 0x31c24c9e3b98e39cdb45b04859ce35cc3ca8af31cba39e6b21182739c424d86a116e26c26ca289a889b4d4619e64248493d44e222c9f50b542c8a718e619deae4d55125627e6b6518663d5d26186952668b1469f739654ac38a6f352a64f8d7638936d92b9ad767630d42e1126618ee4ad0d4a8f31e655cad160fc6a9ae6b177474f92d1374924c89b9c6b986776d8eb2bc5bb0e2eb114e2ee1e184fe1a493278972c8878fedb45cee0fe691632d22661b9c93458b11a461a853e2dc448e2db0939ab8475c5d8e75)
(br 162
(k 7 11 0xaf30430dceb1142558934d722aab84709ce3dcd3210c35897d5555d70861ac4167329caa2e19a957126619a642950c23564249c429a5820fe932bb5716f3b708931ae77186e758b6c499821dd6239d0b2ec70b0e7e0c33cb845f98ab11c258b0461a86561e49cb0473ac4a19a8931b6619a473b56429f1424ac95a369d11b49a14a1708e1618c10c14850a4eb84996d8c3385dac7)
(br 112
(k 8 14 0x8b9bc3a93f3f94edb0c790887cfd47ae8c74a8a3b6cc325661b1cef57069adc69a1c6baac8bb0d2a2569d638ab1e51630ceb4fabc27ea65766e31e869989fa38799a92b4d4c30d2c71468b27d5e1e4619b6639378ba555d2724fcd6ca10baac846d91b63a546dd744aa9f35aba4c4cc4dcad1635c9fcac99a57354a92b4fb9c588c327c4f926db0ea4eb1f0a30d3f1ae53b6caaaa2c74a84fdb4538e24fcf24ad95519a95318628d172b155428eb4eb1c41926dbaecec4f8b730e2e2549f9a83fadc9a9539ca4d8ea1)
(k 8 14 0x434890c74c8edb098449c846db04498ee1ddb64f8778bac4909429f8eb878d33155e1a695276c73095d29f6127f65bf89de2473a8eabcd4a7a7f0b315193b860c4cd8cec8ca76c316238baea6484db5864e2924b57d596c2610c2b1045aeb0486c645794245cdbb29799c9c4b0a4ec5c095709d6094229fa990d7460a4227ca19a873493129b8e79aa325c58b611b62ca9365ca93b1363b98e35d2b6111330f3245e72308db4343ad27021af814e6e21249d18539b0ac425d3625cee36d16435354f89f30d8ec11276d95e39d4961c86da69)))))
(br 123
(br 88
(k 7 13 0x75224449324b4af0cd646b996609a41b49f6a89f5261649dce7d0d226cee2bc49b84e72930b4a87392c9317eb70af70d1c499cf3125d3e20c9b136bf45cac8588b958d742d3f3f0fa1cf2b458cb4a8e14ac57b9c60c2d3f35126255d62de6232d43938eb2fd5f17)
(br 76
(k 6 9 0x32c1a6769b0d2af0d5256308168a3ccd331d73511da18e6930d841858e34c73b1e8a5ca8465a760629b63895b1d171a69f6a8cb42d561969b7389b45d6f31)
(br 91
(k 6 10 0x35422e1855e93b2cd234dc2950eb5f8eb2be56486269f0fa24d132594b4aefe32c36c4cc24ac4f90713a9b1c4da2632e4239ccb2bce20fad53c9128b)
(k 8 14 0x8b9dc70a2e90a2c75936c71a61a61a384d74594348d8e7b2a21a5173b92b1c465c851628441a6d8e1675718e9aa848baa72d1d6af708a7226cb1c2c773a1c5c91331caf2e5da2847f2168b6a869738579b436a429d28469c5c1a58e12b579e57eb318e8b11320d8e69a55c293142484c79d892cec9dedc9de84ae55d3b24c9dcd6be0e4959bc69d1c69a4c69cd5065792b24c95cd4508d72bd82691a65f8b9609d5e6166a11af491e7571c250cb4af7687d1364adc234cd7909e49daca1ad5e711a689a85aa1c4c75255f136af73a7c6395e1167d1069512ab09840c72a354e13b935254c234ea7311c244caf3baa7213484a936572269bd7c6a97665a0c45abce226c9f2bd820ee69448712143561a909d572ab))))
(k 8 16 0x16751cb30b1a29164f967251b62de4e53dd63b4b1578bf3157349151578afa9865d1d3bae857d4d662cce715ed79584f9432712ae79a8d72dc2755f270da57b9e43130ea224c260855e275d1136bd8489b0457a84d2286b2304d75c85915e89162991ce43d5e309194d6fe4d49d8da4656639d164b0d4448da26d6661ca88be5460db45be06a6690d2a8873a244da64950afc089b968649c9a56230d3950d64a8942304d54d4d226c4d96e50db643d164fe54a1aa250df56235cea7d286698bf4dae5e70d1ae5c91735d2b458d716e6bcec37a1429daea122e934f89328473b84608e21fd0f509a44d4d25c9d461a6566384d722eb128a994a89aaa75713235ca22dcc2a889f58d245b8d79a93559cec5b8d38ba4c1263bd25378ba85d70b))))
(br 88
(br 154
(br 133
(k 8 13 0x10d13e559524ecfa36cea4ccc4b6ae23bc9fb48d5a8a32912ae1ae91b8903ae8cb354aba77451ae738bb3ae7691a89712ad5d24c5591ecb13648a2ee72b6bf9538dcee639d2766c432a46e22366a9f446dae2771bc897db8a449dd16d232c499079d9ce9127673d16a22a2b8c349db5440d068f1aeabac8c4188c21d771488750e249206611ce6598a9127a55b06621ae73e64cc8ea4930455a1a91ac9a47b89f2ee6221cfb9389f51cbb75931276a911e9511e558cb4ee8a6a9f5ae65d6b23c479debb618ef1864f98c35d876b1863ecee65a3c98a3693b9c778fb3bdee49d163be36bb48d2423e8a30cd7a8847b5cc3a48d723eb2a1)
(br 125
(k 7 13 0xd54e4248eb27e8988375e644910661b08d546e726915e27cb0c4c43c9daa355278b84ab9d864dd2b6d9f493b324edd639d56226e71aaf7a996324fb12a461ce6c35914e7598a5d88bc9d962acaf27ea8cdd1b61a443b9de24d3e264917684fa6c4db0ccb738b732c9fb0e2e196912adb731)
(br 128
(k 7 12 0xeb26f992a424953311a640c9157907498f796d8448d64899d7390719d88b43895206619ce8a44d59292afd1461a461a22c9db0c22d871332d1e44d071865d9dc8998753206a34f55635d3152448a27619bb9c4ed71738e735d87231ce1c53e27cda08b4f9f422cfbb118871248ac8fa771ee9f0fa16cba8b48857c0c69c4e72d51ae1ab031ce98aac81cdcee245319e9613564f17)
(br 123
(k 7 13 0xd30bb24ccb371271b1828f14769aac9d855a55964dcab69891608d75fbb4a3883559471b421cfa7786848df449284b4cee062772b458489ae651c224e626d0fe5d548a12449d9a7872be54cb7a392f6b0b226c773893b329614acfb5d4fb5447d49778bb8dc8c4d99626d762575d2073125d3e16f132be8e22c9b48c9348b9cb48cb2ae564f8bf3ad224c68f17)
(br 131
(k 7 12 0x15127ca9ac33912a3053e4ed7625673451de6b93fa78d7768eb35daa3ae2e2bd2b44dce12a2ad061d4d747b84738d73aec2a49a4265aa5adc273d148b8f17e6b942208a15b4fa2868a6a43ae376d18b459c9654b4698c8dba89c48988b0e6d335ed635e9e27cbb35d4f6a881b0dda1af032372b27ebb7394f3ac55ce49dd24bba77698ba1c738c35444ed877148869dac6dc4e563bcdb4f8c32457737)
(br 134
(k 7 12 0xaf1596bc5ca8ac31312a348b099522e70c35788dcec9db6cc36b8db5f8af5146195635ebf6126e57d2455a775973c0c2868e4fa72272ca94fd4d8439ec34918660dc4d25c434ae339247511b1b6d24fa30ca4b6c61b9e8a063991aeb1925511d650ce6b217c491d51931eb1d64c2d445598647ce71e92a30ceb9d15e619826924e5d92361d2522ef)
(k 8 14 0x9f2fc55a46ef11f1729e89a56e711e5389523dce39d1b34cac8e1b0cff52491c22ad2b7381d30b651c231b493f3bc89a7ee712a6b874479ce49b092b47d431cf4f9cdf473a2e164288967d176e2418e72469bdc48b91f634f8ef30d1739e724dd57958e75da2c4797e25db630c4189f47b5ca77091b23e2e44c4495651d3947b0cbf12255aedce7511e4f8af2333f6a92b5649bd2455a6f31738c32d33727ad58b95745c48cdd3f5fcec5794e30c3a8c73239c92308d71d4709046a9f46a9cf45b4827daed51ae8fac8d7a488f13ed545c6ab9e72a1)))))))
(br 172
(br 134
(k 8 13 0x12f48c97a723dd0396dfc97a5b9525e35501919dc36e46a32066d92d0d72a40d0fa98f734cee5195d2077f10b819dc96e54769b6a36bcec5d9b64bc51addae0838b1ee3de766d1ee9936d961af2f69c4c53e463dd1f36e768592d8bbaca292d4ace7a39512dced36ce79d92d8b95566476a4469ce65eaf1b63dcdb1da51b9e763dca997a463b4c0b2e2e4ec872444d9464ed22f73ae172712ba393f97a2e3cce745c8a1153920691df4919d493bb4255e68be3cb60e4e708b172872324e97bb50e605ad3037d654919d497bb6c64952f2dca4b5c81a92bf45e16c3)
(br 162
(k 8 13 0x12748c738ef2555f2b23e25e4edb23f3f1525fa7e44c799cf4724e70c8ddf0f23e2fc48942af1c273a7470abf3f9791f1af2b09250cbc97cce8e5ac9fb0e4618ae727ebf2aea3b5e770314397873cec61cbe564ae7f011ce21d2fae93b9f89d4fd162852f7792f3133b48e06f70d58190365927739259d92b4feae30c6ba4b03206cb1aee725f3b12b16d5f725549dd0c92a576b2575716b55e5771287991de8193f43e575dc0838e059927a9393f3bf22c0d7461dc495348d51cd4248d573ac47b0c9fc9e930b)
(br 78
(k 7 12 0xef4e477cfc579972b1136d8f3182a9c5c6bc8ddf0f1d63cd2da3870b5c96b9e7613ed30eebf3bc9eb9e5e4646bb848cbac6bcee4632cab1a7530daa1d862f030d7818db778d7959312935d4945fa9355b78abbbc9ea63031b73f1da81caefa35d564c4eb25727a9c2c418ee5f8d79f885a472b4593148c69cbdde35ca4d1d234bc1de4b3b819273043bb2cbf8bbdc7b9ce1432f1af238193d958e12de2f01)
(br 71
(k 7 12 0x7546498dc48f93b9288a312623fa32306165908a464ca4c4fb5d1ee35e5aa923e6ba5442d22988fb42cfa4ec85cc607491ae42cfb548cb30c91b5e073f0f343e8e1af33859033de5e35ce720685b0e46ef16e4d93d629ae58d0b6187730d3d55893b2c75a02c5206bf206c3a989ec0c4ac0461beec317)
(k 8 14 0x11744c9d8e78bbec799c239e762bcd344c5fcfe5e91c0c818c38b93b9fc0453a2f0b21e898fb8594747c7bc8ca79d72f1ce4b4d6c4a8e35d2faecee0612779d1ca1c2c81cbc4e4da54c8dde4044f9e6819b639d533b0d3819517bcbcb1c8c6ba263dc8bdc891349430b959814e44fb0a592a2a38af4b7326d29e98a77712169dd7424462b292f226f396aa67e40c9589198c2c81a163ddd61df6193c8c48e066d90b54cee92d52a673a7e3cc6194757cbc95936e71ce61c5e0625624676e71869dc7c65987177d93f2bc22d871780876d1c54cec779cf2f1af231cf177b898a2f891ae8bd5d430ef2c95235e932522e3bcbe16ab)))))
(br 178
(br 145
(k 6 12 0x29639cd54de93032daf722e81c04165aa8b9b6eb232a491775cec779b7131ae26e921370380847bbdf6c321e6d8c34ee065adef45)
(br 157
(k 7 14 0x5a49d544b69c339232544e24e551b18d34653a5920e5b8adce473cc5458187bdbc6dd4c6daad452a337958a9a37391cf315467e2025bcc483ce62e950ed2de2e514ed2df4795869a8b478189cc0d07186fb6ddc470a4a3dd03a28f38089122e6d9c41256981a02e1988f74dd3fa8d7476a2e43db63b4dba1887b6d45698db1f7175bd244fd2b808958fb631c4874ddee21ebb0ded323676afe0644df6a9)
(k 8 13 0x41d2b25675933a2945546fa5d186ed1de1ce56b7226db1864c52d7b9f6879391eea4cc49cb0e06514838b789b6c2be562766644e4a8fbbc8d901a2a921648ca55499cc0c6ba3689aa5e641d3f1872b1f6db226a91498da5a30e630373d1c24e0e127073ddde3bc739de5493ef7113a8aaa9cc1d01959612a469c3c87cb4c29a65152a54ce44a9ce54cc525818899c15c4a9a2d8492a27512db390e781cc67f2f11b1b65914e60a54a99c84eb4eaa9292526f493869e1a6a4c1ca4a8f0326f016b869d549bd2483ce5d611eb71559b90347a4c8da0641d039bd1d8636c618d7525a636e8654c0c9f96e3aca9a3bdc6096e2dd86fb286498fb5bc066317)))
(br 118
(k 8 15 0x13916457a3235d892ea544da648693bb8aaa890ba4c89b38951aa84e9869230e72412fa448e28ca9d264a4a77550dab0cb49fa7649c38c355395a5b5125a448e33920e04b4969aa897bbc3dcee50cac9d9433fa88c312b039cb84d49c296a32274d70e426e4e435376b9869ddb69246d0d5249dd5469703a125e7096d9ddf672691032a517b4895b08c30bb61aa886a54658af4a964189969687a5113f4acee256c315ecb4a93e650b24a976a230cbea770d20e86dc4a99ca449590d2a65e164a9b493ba48a1526a21b418e64a930ad4da539be8999039b9039cd1c9cd4c4363e36d3995ceca898723b88e74dc89c8d2f5a4aad4491aa749c4d144aa5e9d92b2462e0ef1717e931224c92ae71718bcec6b937498593f10648c5c4a8cb43d1c41cedf639c4d92317292256fa244bbb3d1c24acf2f17ea4cee0731)
(br 184
(br 145
(k 7 12 0x206509749ceb49cdf4809d4998b0d2539516fe273033b8e73cd4636ce151477c2d0f4067ad729245cdb2e848d2539d68dbbe8db3abac708d246d514e45a2ad452e9514e6fa40ceb3b26e304778db3911669d144d9df498196d4f60227f4985851bbdf6c3)
(br 157
(k 7 11 0x46ce720ea3b544656e4bdaa1bdce3ad4985c346b8f74bd2635c7bc2cba34cd71aea2b8492ad6e737857c6d31a3c0c839f65ac6f29347818e742ce154cfc34c7bc0d07708f741c51a07478596b2ff0d54cc0ad7451ee9d799035ac79add4773cac6b8de0bae130d2635cd320ec3a39013ec7dcc5395bc5c97a1e29c9b14f378193f1ae711d737838a72ddf6db)
(br 151
(k 7 14 0x53c911df5120f39494779a64fe02355ee23e173121e7096e386024acb7b49034050f1d67a928e1aa90b3dea2310ef53ea253eaa40e7242d0321692aa49129e81da53998e74839314f72641c98876fa41d0b5b89ed1481cc61e40e4a5a486a0f391c33d3aee487abe5b907aa90f9e91f8c90b40e623bcf343c73c1e72691c29e86ad16c24f46ad16d230e72256a2a1)
(k 8 14 0x4cc8f897b59748694595adc75b6cc090da8a92436aa5167e5a481cae7a555699993d464a2ccc81c6e723de4a2a32b53c81b8481a56d72368690740e6ec31337d8c58190f7bcc5cf47155b4973496a227aa3cad3729283abf336b849ccdd63bd3f1df372675f2565266f476195351c77a4c5f8592a5226bb9c7baa6cb1472c6db4fd2b4891bb487be5475b55521759560d26630b1636b8eb35e569f887baca7b0ca7b5e6e5a4759c3332d337aa96392881cdc4cd37b6b5c48a924dec2eb2d2b5a3f4f9e92b1aaeb0bac335ca79d69120ea7b84bf9ae35d079e9377ddb6721c5472369b94fb4937a98912a64a46d61b690b406aa23d0b9e9747b957ae8fb9eb54a393da9953ab8b746d6155e9e244b5aaf69a4e54b590ba390f6d8cb5b9d66317))))
(br 112
(br 202
(k 6 10 0x1454dd51256a8d7c2ae564f5b63bf322074536eba39d5154d1c22e564f5b640ca9262e7a39691cf31546175328ab090ba8951cc95736c98c0eba40ce754cbcae8d70fa4ed766317)
(k 8 13 0x5856925b5d2a2b08591b7321df691564deab394c5514a8b72ed525d2a29e9618b891ce4b0cf606d52ba2ab172875312d81ceed260487b6ea3ad22e819032c903369d49ea4a959b639d5328a98da4ab943518592b20739257512069f8a940e56e72aab48bfa8c2e8e2064a90354ce453d536121f51919511b6b49034ff5a6d27eb49074fe724066295216b4a7267662a92d25ae635d9ddf458481da6d68b896aaaa28afa8e64b225b6954473a5a1d6a21c68b991819e89d4fea3ad369032fb6958454c83cded239ec3550be5ba76be93b22d14859eec0d452a4c446e7a39ec3b92629ba5e5556b9d9558ba4b9d1ee356072d5482293ba2a7b6958519181be8f76ad46bb89))
(k 8 14 0x1b635d5d488591e638d74d4871c8aa599a2da4c8ad215369a2c64549852a65e244692a67b6121642d012173bae90b4b5533115e988d71d6dbbb8959bc93b6c7dadebe4c527858afa9877a2e3bde685b5c1bbac6d9e7274c68e36d01236aee4493e047bcc6774924e4ecf36d92f7792f2776b2a679b9e57510858a99da02c0d16d2b090d3bcae8eb8113b868dbae8a13a9f43ed1493a764ed4f868fb606ba91a894760435e07232072f30a86cee723bc85d7439f3aa998df498aa24ae9240c989af49af9314ac93bcea649d3124a5260644dde49d52f320628e4e28e624c68a89b9e8e5249292d2a692d727a5de932715228e91a4cc62e4b458d225486ba45d645ca993d2475d44548f7a4d164610ba2da4a2c6531256aea1a9fd44819b64fd03c092336ea211e9154d267789)))))))
(br 76
(br 154
(br 152
(k 7 10 0x31cd312b63bb517136cb91e9f8cb4ee26d518e3dd3e32cbf768d33844b87f4fa8ec38b8c72fc5fa7c8fd1db7030c6699963bc31b1db647c63bdc8f93e7f24daa1a6ed27e49b0c9732c63ade2efb1ee97a2631e0630cab8b91318efb6ac04659ee40c9bb0d7e2acb3a9749778c332d6f0b)
(br 80
(k 7 12 0x30acc9d89b938d5898b72bc39c1dc23bd72d30937796e4f95e3cd0b112ef1789f2250b3188f9989f4bb0c448613481ef2bb0ab3990ea498757bda551708e1919591c23eeb23118470da62ec70c3ac96134a8acb)
(br 128
(k 7 13 0x8f4342bda66597e2bd274bd8745564599865fa4465987230822b2b0b0d23170598b4f2116599e4b09844fd468a3eeb20f4cb48b548f859b0c9a61f7217f9f17f7320ec325eca47eda41d03ae91f24ca91031ce8a3de6e2cdaa79b88751ef2d1a6a91a6619e47598e91b093b18e69c7c2cabc31e3e3aeae5793455d8e151e641d2631e3f6518e585a72da888facb5117e63a46b2e1)
(br 112
(k 7 14 0x4ad4755d2661e764ad5e34c9f51e3e36c9da7c6dd1e3255cf3b09474ac8f9276712697a8c1c4f8d344e8e2fcd31089f126698878234cc737a7e355461acef28a38d7497acbdc62ac61e475b894358c6a92bb59474ee27852568fea53d2e631d17c2a7a6318a7b8c76ac64629069718f33b489f20c6398a5f29e314bfa918a4bdf4a79ee8ba2c4798e75b08d52c60ce648fa865be7b692a463a46b303)
(k 8 12 0x6a864516769b0d5acabc7b97e42dd61aa7f24c59996ed578459fc45a4cbeb1445a6e8da7e7561a4440d863ce4e2b5d640cf3898c33b72a51cd5082498c534bcc31df6adb68959e65f18f671f6b7a286344d7d2565f59c799d57231507093bdcca1847ad512662bcc3f8c541d16c3166a7a263bd72ed20e778c793a2645cbf5c9d5236118e36dd631d3631d5e1b6c718e36e3e052166a904c213ed5388c74345598e86946b25fcf312663bec77c350b1da639f686a165120e2c8ea715c85f986f30c78390731df61fe1adb12763bb4498931687f1eb545f92665c2d2351)))))
(br 172
(br 128
(k 7 10 0x5fc9ebcc61c8c2bd87172aa36a1a4acbc515c21d6aa45ca1a4871384da1752a615951e69dd14938b370cf45866693d5403811c27395348c6a9869f958b8c8c89cbd8e4ad310b32f1ce61c8d6639d2a2152386d447385d05b4505b551e7491e68bd74b25b61a91)
(br 80
(k 7 10 0xd530ca4a1b6118ee1075208c72bdc249445f4b6118e368eae10ce643a8ba2e74a2bce242d170733ab846a9c4321c45d1a6639b4024ae04638cbae83fb8463dc49ed748a385452e4da1752a86da49590f6392b18e77e148a31cda116ba4a8c75161b51)
(br 152
(k 7 10 0x9fb565e27ee13b67634c95ade2e2451373bdc9d8ea618bf1a64ecbdb60c495245da315cf0333226dce9d87f50cb72e2a4b0c5cb4c48b2e2efb0bf30c6999753478d316f534e873b2d56664e71df5d1df491eea96a8cad25730b)
(br 72
(k 7 12 0x40cb33ecbf32c38a7636cead520685b0c79871818cb85d748198a7b889b9ea231d037090345c61c2eba1fc639aae10fe85b0c63baee25918a7b9d61da85c9c62c4ceba88652fdc23852744ec2a91aa328ba42cf72c995514ca8ba01e08cb30c79b574a629253dc9dabc95bacc3b88c339ca9b0d24a297d2fa919d479a143b6fa4d28f2da896d466c30d)
(k 8 14 0x1692a4bfa4b811b66a86a8c4d2eb14fa3a7640cf7978bf8babc3548a44d52356ba3561a1b6595750d5c8619dac710b0d21a31ced02d149d90d6598a2d1b6859dab928d44739861d4850571091f214ea32b2bb891434c19cc8c7b48c7a89b4c78c735462166c7a89648b92f2c92b3696342d7444d8ea97b85c89363bdcef879234bcb8eb497d749512da39559da2e31e478112f9592b50eab9923e1fc75228d3ae93d368c74ada469a56a9819174ac5fd949ea5703187570bf7bcec59b9e16e1)))))
(br 118
(k 8 12 0x31cb8d143692250cb4919422dd0d2a65e2e4188eae1aa83934254b865b611c3191272c8c72892f44c32e1b27604825c51321b27142afa28af24ec72e249e1acb488f7216bf1237bb1dc22bc6da1abf1f6c75cd4454edaa28db5c9271b6b928830ae6c234d4349196858b92bce12c92b13670c0c4d8db0bae90b1e49d9f646e169b1f6276cb489644f9034d9b6e242d47136411737d83185db485a5751a489f40ccb0fb4d88381b1d2b31)
(br 112
(br 74
(k 6 9 0x101302b49745c4bb892577d2c28c98f650fe628db85848efa6918a5db0937246c780d54638c3a386f4fe5e4057d1a70f91a17512022cb01978f79d863c0e2e23e1731)
(br 84
(k 5 8 0xb320648d17498b313698985ee107033fb1c3091e3588f49b4c9b87739cc22171b23cd623cfebf)
(br 44
(k 7 10 0x145574b88c4a2984176e2911664eeaa3165a48d173094548c043bedaaa887a4eba21687d743a9aa40efacae64633109fe14839ef710df5d9d96b3be5e39cc71e78516677dc459d768e2cc96b424af2abee648098b71918bf24c5fb6e1751)
(br 54
(k 7 11 0x4ec5fc2c22da68c945b08efa8bcc31cb37b92f51e0e30e166718e4ee0e81951858a8b0de65a477d44a8e6481aa371a39d463a76898758392f45d3181a169f0f34b6c266479988d536cc7a8c3c3cf8a2e93bbe9530bb619695d1230c95d11ec33cdc5619e8611e66230c619aab325e73b1ea301)
(k 8 15 0x12b39c9bc8c95da49d9e65dc269e497a165d216128c71faee6d9d6d240ec33d1ef2528a7992b4ded35511e8d93a1a8f742cba3dd0b428c743c97c1ceb5128e9da1e31cd38187940e173108513a716a8bf5e4d4cb5190d587cc442cc23cd46ca207172a34721f3bbe8691847135298afa4d26e2ae1685cad744068eb09899e92b18f23216db20289a9f47a8901a2863cac80a072f21683e25a1aa93b0ea2543c730fe5d2768badccca064051960469f0b699e9372639920f69aa8bf354b313ac7a28efa8d1c40e024050faaa8a27ec7a8c8ee24ecc71a659c5d0b0ee3dcc53894559cf24293d55602656c28c8599e485a16a34713b629073fb6c3b9171ccf23487f38adeba45)))))
(k 8 13 0x27b5d0a997d14b49c442cb230ee242ceb1273b51485879e972a2b4650ee7528a3de4e59c4e069232b23575710caa92930db0a44b88b8d16c23ccb6c8d6515e9ddc692a11236195342dd648d0b9392336d659d8612b45a48d0b0b70221b230db0b4bc49ced726546d13661dc491d243faa68a42cef1b75d0a21ce6504d2465a4ea92770d48d44b8927a886f48e922a36d169472a32fa289b147a49650d48c044da761493fd1c3fc3c41bdc26e8f018b8779bd0197875d1c75b6c7b9bc30ce777a4e1731)))))
(br 154
(br 58
(br 112
(k 8 19 0x24c50a3cb90fe44d194788f5089bb5c47b9d464dc8f26f174b89b36cf608b4c47f6bae4af9ae3bcae45d068f11e5dcdc6d98f969a6c74f89fb5c45bbd171cc6bcdcc70e68f18e47a6c39a8446cb5cfdae73a8c3bd72a70c1638c78da6e974389f31c4fb04d318ea3a2e73d6cf322d270318269889da445d4ccfa633d638d323c7389b50b1d0e31d6e116c723d26f7139545615c881b0d8e30d0351ea69b89fb0c63d5c63cec9fb9d3623c7718f1f11ee74b8d3538b9236ab9dc61cec47b9d4611ec334c41936c7508699cc22e26c71828f11e5453e798a39591ba3ae527070e74d86722751509033889724d22199508e25453f48b1ea6122c30ef6118753122508e2c747883967511423cdc463de459d866f01)
(br 172
(k 7 12 0x30cb71e63bc916196e2dea63b440c9f61c5c48bcec28f09fbec80a7e81c5d8630d037687140db6c722e42cd244d8236d0b38840e2ec32a6ed36c6bc2d22ab18635c5db6c26d1696ac69faa2c3488c72a2b7388779a6c350c341e650d2be0b047794222d23612e731819512861a584a1187514c5f624c77b046bd446bcc616b9)
(br 152
(k 7 12 0xab12689b9c6192613e4db0e2e1567f13e7126db60c69115663a6c4d9567173c0c5da6e559725455346c4996e8f2e4422ac5d9876d2c6b6d245c96f65348db20649afccb2891b296526d251cdc6baaee30b04f9722127e6927e3cdc5861473eb9c73a7f1709f9fb6d8e51c499569165bec3884231ca2b88c72de2f01)
(br 92
(k 7 12 0x8393b53936870a1b089b2845194221d0860a8f1231c90a6cd2c31429c8fbb0a42284c1183211c84da167dd45614e450bcca22c2c12764ed1f61c84d29f2168b8c74ec77c4db653c69768d32fde6932a227cc11c86b9a7511a7612884fb04d2ab)
(br 72
(k 7 12 0x1b62cc9f6198c7990328586ef13e710d79b98e3ccc310ee74b8c74994e15c651cec718e9faac13890fe498db55889b9c7db6c5fc2d3e5113e35d8636e4e27cab1fc83a6e2636d0b2e66ba16c3a489b3acb0b22c39c861d86321af37186ab1867bb1e426909b27cab6b9172fc8d9dcb1da48bcf50709b3b896b4c348b9df0b2c28d8c74fe9e9dbed8642c4fb0dd771)
(k 8 12 0x518c30c4f3212e3012c222459c48f33b74242cd7b8b04638393058926e63dc58639c9b142c3938638e480e2460946267590435d8249e4230455c8519b89632c6d720f272de81a6713b09a16449cdc44358631d2e498c344d423cd0760d849b9a639c799cf13558f744d8f21b689b9ae35cc363c8431e42a11ce9c89bb0e4230c339265b90449ab4c361d49a46d936116c38082104161dc4459464230c9316e4ed5636ce763c84d221677b0c42d2e40d471316f27608e71deb718e759aeab11763a7ce224c15cee40d1763b0c61a7d427d))))))
(br 112
(br 128
(k 8 13 0x26cbf34c4da7c47a4c5f90316e9f13e619ce8a0d63fa6c41a8c59a4daa13f671251e1528727c59a4e6e791372ada625c9b0d68763847b4c7392e49b1c63c5cc227c34d3ed50f74fcdcf2136c704231e729f389f46392623c739063baac298ce34cc3b2945dca1c73a7230cd3a88e798adc6995e9330849b4c1966e14ce6c33c83135ccea72c738a5427c7713712d3e499940bd8e7d0f440d8e95288d5356578f7a9aac57af22d9039b8bf59a7c598ca3ea4c5a23ec71aa7b1164ab0c4a8c38186596a1c3e97e932ea441fce21fc5d3c81ca7cfa2068717653a7a9f0feb70da2da4d8e24c9f18e69d4c61d14e60bc69947070e29b12a369dc3ccf51e4bd0722683d443ba0e9edc66ea1)
(br 131
(k 8 13 0x12b778f345a4c22de6339069b16e459b6a328ea70f36a91f5f92761a7c958ce1dd3e39d033f9474edee2ad2b3cc830f29f4993923d4726e9f539f44789f2888318a53aac6b8d3579ce8711e93308c313e7346c4fcdcf2314c73891329cbe90e27e6f611a64193f19484d29513e768c7498d329cf231ca73e8934aaa40bdda30cc71ce7f29d563b4db1fcf62bc6ad8461a07450e6639da7b94f531b7374f89f1dc4592aaf39d0e30c6389b61dac4f9e460986e718f1349a44819ae24d8624d8e51da64ee7a18e7f3b4a711e73a269309395cdec230cd734ea231cd329e72a1)
(br 123
(k 8 14 0x9726c8b2a45d9a631c9729cfa26c771e4639f5524acd74a8f311ed350834acc8b08b57bacbb48a1c2ecbf3c8e235d4247caf488794ec95b568a44c5fe868987c5dd4c81cf58e4f5192a69d95cc523e50a0d1e256bb0fed328e6e9f0bb4f89528489d1d8e1e68a2ecd347adc1ae57116c520c73a7646f53c52563b8f44593e593e92b20c91b5cd34a8e728e57b1c8faec41b0522ab2568d9a66089b6a8419b5521e469304fa27cc74a87d1a5422ec95a8e3eb1c79a36bf3052293)
(k 8 16 0x35c4f92f1f296e74ec61a8451a4c39d2639d3624d4624c8f1fd3e24d4e27cc70694b8ef1dd3e51936bb13e2f89f459fc77a7645a4c3cd564fa9cfa26e9f24c8708f57862a7ca7248c131cbf9318e31cbe2eca724ea4b1a7e15cee9e8c7a994318429e3e77287539c96390849c6d6318aafb4df44f9ae73a2f3b0b344dce6b8d78fa2e8b488a30fe9f11e931e4639f41f58e91548c72ac6190e39d2624ca7c98c7d497c31e7230c5f3f89f4989f1dd4f7d18b3b093619a68b4a89bbbc8d98e4793ebb0714f53e1c50e7f29c7786acb58e69a4d4303))))
(br 118
(br 172
(k 7 16 0x6d2e27118e44d1f23f0d22686e1c89a1bbd4591f3ed0d578fb968d757dee44c61c34a1bdc5cbeec249c7bc4c7dd3d0da884fb5c81abc2eb0ee2910bf8abd3aa6b0bec3ed8ef718e57c0d23311133dd120be9dc0d0b3dd22c12aea989340c489a4891c5aa2c2192451e35473912c3868691b572a1)
(br 184
(k 7 10 0x619e450986412921c5ae0c4c1042a16193f3044de42609e44fa855f4516927dae0cb9b8778fd153b2067dd3d5e20e7dcec7da0f510d53288425ad2285f65d61a443eca2a6cf24ec28c0c2f9169dbec9face9dc2d2331)
(br 52
(k 8 12 0x1f76d18f1932ac8a845094568672c10c3272c7b686531cd4b56ba44cfb2b78923f990bb439399d94b79de45ff22627535d13b3998f6da2c84af9e63ecf31f75fa28fb60c31d7cf31e76306344d3d861130d6b90d0d7309a73b8917da1ca29f641ea6f3050dfcfba2b2b5f8986ba85736113b276c8becbfc0c819f76d08781d9495a0632df761489a93dd9166451cae35d8f6d0c7488c3650e7491ef614a8c310e731871b2e4f331)
(k 8 13 0x224411261c5ae28536484a157d14a885db6caf439610feaf558cb49a447da924ec93a88d7b0ae44acc4142613068a585721ae0c2d70c27dabd221aa915cd849d983392725e5612275d48c843ed0b488b93ccc4a3b9113434aeadb212fe6bd85394884995751277391af615c8791aa6ba466225442c4b9aa63618c34fa449c861b0ae4619723bc9327d233110e84a29121c4c10ca21ea215f516a824e628b15683d44ba91048af24c24e4248bcc48c5c4389))))
(br 172
(k 8 14 0x9b30cd71ce61c8b6bce463d441a5f7311ee0c6e254501448bb1370117257d44fa7113e0c44daece21ec189c44994e59104fa24c339ef6713f3b0635113e24c9f328827d13e4931e59ec6859645a0af499942b9c4539f4423bc96abe989234b6a2b8bdc7394e49bec439a14fc04578d721d161ae770324e81c2cba0ca4b49c56bec3291644ecf612562face3de777108b7dcc4d291112498c3b887b9f67d272691c430df63faf84116f26a249c92269206809ae4f9f4818fe714393924421c9a891c4779864f9f5e63ccaebdd034044489f3ed446b9eeabdc676a1)
(br 184
(k 8 12 0x1c435e42a120e35ec6242d72be9e2bd211f7519d9d61e50b06241cf3012feb49c45791230e76a1d49f4cc89dc0cf21866915e539f5422027d38db43c95226c41d8622cb3579e60223e9d986792a64240caf12641c6944b0d422847d1129b3acaf38d144389f3b8859767a58c95a6f452ff4f5789f29c9f93e9b2be761167f41c9d8d30d29241ed30b18e4fbed863ec58d519e90742ed230ca77d9747b8f438a167d75a447d8e23ed0b1c552126f70e6618e749bed2331)
(br 52
(k 7 13 0x8929c439e69305db694542e921562e97d7d07a328ef671568bb0a44a28833cf523cc7a568f724c3222c933c87f175221e42ea469244d031f64991379e45a19ca84458af498d749d2e41d134d8934ed5a21c933c8799efa9217452e54240c8b3dc459365d0b45799523212562edee3be162cd5a24d0b1b645bed2331)
(br 196
(k 7 13 0xe3510411c68b212a3010cb13e909e4a89c4fa0fe56d457215257c843ee7657d468a27b2720eeb1e6a1c4c439574524ea290b51723490c64d927a4c049395e18d0b9d901b193b2be8b5111354f3a51553dcc85223ecf709f2adee8089f7da4662510a9908ef2762bce25c9f6a25143ee8b4915e3fc049f9ce2be0277cc4be99dae8ab4ec83ee68b210a236c7a24cfa3bd3f2ed452209)
(br 208
(k 7 12 0x10480926389427d0f74387d29d3e30c3ec4d26910bb9093950893b0ae424d233114224ca89c41fd3ea13e8a124d723908222c89a7c579c435ea2a13e89b2bc5d8a72bcba2bc7a32a1c578feab15e3ce4e7594789a7d225256121a7dd44a15c8fb1c4b1a1627df680a466251)
(k 8 14 0x79d24a12169c8fb42c6d93ef3488deb5ceb2bcb93e883cecab15ef3a2d4426c89a28af15e6b51cfa06b4fe7d472b52301117b1843bce4e1574789877758890872ea44a1b690320650d7c48aac9395ef3a28a12a26b2a250d1cfa1fd736113644ca13e883a03612737d2175148c84b08e3310499f4499e642184b907f4f9f5421042bcf34527658d427d8087d24e2be7210fa90b643e4c3d8a743a2c3de077db0a444489f48891a49450fb919ca844488226e8a67c13f6d9ca84793e88995e27ec258e92bcdcc4fe7cad48c044d83fa7c35e8aa13e99d273453537d0afa2de457d75232115f404b0bed0b48cc4a3b9)))))))))
(br 118
(br 172
(br 139
(k 6 9 0x11f4ad61286868fb93a6635cb94ee5755122609c33921a2bcc74ed2760d246994923cab2e6161c4751369f246060ea9b156912e5f731)
(k 8 15 0x10f4cc5fcac8f949879ef2721ec498bab8b930e7e2fcd7a19813069255ccb5264e5255750e665243891e32d034e8e7a995f5cdfc5cdaca7d0e630b1865087bd45ae524a15c90b28503709038f84ea4581173bfaae31cdba1d446d98ec123ee1938b730c63d0e661ee7de244adf681dfc87d5e5a40c70e256120695206abdc4c6b33499890f10d489716087770c7c77cce734713e508c3b08595758227d1324ea230551263953a8f72630312286e5461aa260bcd0e2c7453dc69b42a121a50d84c2b05514c6be1934f8aeb1d0f031430b1a660bddc32f11f898b339c6ba92a98591f2cc93a62c72a47396f2b7d90f55c958fba1b1c6dc8395a92a97b92f0c16397f2b287318189b0e3511ae30e5e8f8c393a329118697a861b3b))
(br 184
(k 8 13 0xc313b575122775d3cc84448f2c1272216932dcaf9d9231373b61904b18c3a7921284c12bcd72a2c39d8412426195d16ceedb812664e57f95890d1c87c8c5ba173b6b89cd1c485a647d6f3b578a9a160c4f321276a9b041b68e1e46d0ca858745133b49233b8a793747578ab2d2d72be762a29cd1d3b207232a30b61a449da6e59d37257615a68a45d2b26ea9c3c9f89330e7630e8f079c90b1079d9814ef0b2ba8937586aae109b2bdf627e064dc26edf030f25bd22fba38f73867654c9d1af371ae70e246bdad1b13b6b83ab54cb4d9c449936c10b26592a24cc3116d5bf8c336e3639ccbb5a461731)
(br 52
(br 164
(k 7 11 0x56924999878124e26cb79d93b187adc0b62c10c2b299751c93a8f73cacc43998e50e1a49c4dced53d689bcac846b98618733cad844d95e21b956b953618afa291751e622a64ec9c5ca6f31216a9d15821d4b724c9716e49a749530e245b89b0b21769b3ae56422daa2c854239)
(k 8 16 0x1331c29b937a7cbc9ba1a3cf5a2772a65472389c33b27663a6f17071d49c244f1235703472269d947618f770d4c2c8e2386bacc891dacb1cec79d4ef2194e11c70248d2f2ecb9d8cbfa5f9126f990e2b6e06fa51c24e4697a8e8712657bcc97a6f5f1269bb8713451a9c49895c8a13135d18e957095d0a1cc92fc49b497c368a6859957461a565a44c7ba5ea3d14b19af7d28a57e2640c8bea421206751c8af35f4a44d4fb6e5643611c2664da6b5a10e2912db6186861a443bd8e236c383b852a21a7ddb457d164339060ab6da386aa55561369472a64e53626fa156db47da0640f4a3dedb619090b40d73584afa779514e3c90b4eb844f9c6ba51c9f1773b13e49bdc5b8af8b8c7a3bec3998624e362dd3b0b4acc4a989ddb6724e531b28f718e9bc847bcc6ba4bd6532b4748ec319))
(br 40
(br 208
(k 7 10 0xa943486c854958452447c84f22d26e4dd07a88a94dec21370341e72e112f4eea2304a1a48e19cae47084ab86aa31d0b276a91de951279dc36a235c952a30d9c8a7995a1a5f512869bd7642911221272f7b9551272f1a73b818d748481ab455a461731)
(k 8 14 0x9522463a1a9cac21e6924118552497cb57d0eb95596a21b6c2b90e7b095363d3ba8a926a5514e6fab2d1436cc7a89551cebed461a30cbe9b642d57514a8c34e46dd14beb2b5190a443991e2b5725f4e3311aa4ed455b58212a919c8915f4a195d978b9a4e56c2584596a431df4ca8afae81d5757958431df68a9ca464230c81a3caeae4aea2e42d2a9198ee4bea0631c9dde6ba30d571ec9ba575313b85957978ab24ea7ad28e97e542fd5254d1621d8e42d2b65a8881db443903619033d955a9df4549034ad2b659c93909197d945092fa8e56c24ec3ac0c81c2e62e1))
(br 112
(k 8 13 0x90b0d5525e968a1a389d5b91b45c639a74723f2343895d1d234ed562a32318f3b49bdc6d89fbcd174f923227474393b3cd270f226a784eb1c3cb4cc3a289ba8631e9f2d18e9bd548fd16d24bd552bb45b089318e6d2872128649a544b58e2568569aa6725749522e4ad1caecee63031aea392fb0836e649d92f2458695276a99c93331c61ce561aa92f09261cec51d1ea3072ae24d4f2a769a293b24eaa26f2b25693256a11ae35cee49d5d3ba889f22e934ee630b)
(k 8 13 0x5b45795238d143a84dd1642c112d5c857a1436aa68b511493a835536751366ba54e214c715ccc4908c3184166ba356424a9945a4b50f1364a953512e8c7131cad44ea910d760642608a112661db4824b44a98e4ee1b51187611af390c26a9434bea29cc85225c8f722f6d2768bd741c67695989211aeb2861c8703454c41368a584af544c260a6230c328c321254a9488b449986254712a5568b97448972244c3989d712211613071208530d84c100a20991bec8426cf244ac218471a8887a14c2a1b510c36160e268a15e612aa1d4a1b0ee57239))))))
(br 112
(br 133
(br 172
(k 7 12 0x4bc5c58254cc455ccc6b93f2b26262e564c45fcad3342d9477a1e8b917818a9b2a4c958d530ab92a4ee4ad17428ef49d5c214e2548a9cac99c9522e712bc292b45ee24ad17ae92a2ac9354cec3a8d76a9534ada611eef45d86a1)
(br 168
(k 7 11 0xbf41cef54cdb1a72b262978d39595f9f9b63bc2cdef2b49d946b9762ecc33b8ef3acf743d275714e3cd665d89f2558248d4711e935fb9ca797d30cab3792b2fd2613f2ba3cec97a6ea989330e5641e7ea1)
(br 152
(k 7 10 0x4f9876b36c248ea34cdb4396f61957471b6618d3ae887548c317f7d1df6b0f2145534742d942fd537b89baed0f1d6063dcc11835d2a495b2a4ca98de21ed6a38b311ebf49b9c558bea7cde3ad43a388f2fd273b)
(k 8 13 0x20e5d286d51269d96b55e56839574ee877d29eaba87952ae83a9e4ed5792dc46192641ce627ce7176934e93b4bd1e2af471ce9355d74a5a9e5f4d7a3a2e54cc0d1c6d98677ab8af9ec872d69f2adce174d52a469a747ba4473972a99d5262ac4fa4c4fd1e773d2d6a18b92aeae2fdce2fdad174a19d527550597796555eba1225d30ad5206aee54959b643d2b65a286bb54b5d5c934ee7b1928ea992b9d8a9624274a9256566d884b28f46a9529116b95dc68a4ac95aa4a3a765c93a55c845f642056ba1145d54e8435642c2aba1b5538920640d170eae73c93b5f52240ce7548a3c5caecad43719e9032a7ad35a2d26ea99742e88b8935a2acbb7126e750b99593b9bd96ab69))))
(br 145
(k 8 15 0x28cb72a24acf631c63dc439d36519b52117669aa48fa550e3bc8f2a4955b89512ba8c7c9fcb53b559434f4548e759d444396759464a197e25491a2aab2149bdc2a44aadc95a86a3a1c2fe42937b8c71464d942b718e5fa4ddf0f27a28cc29b4951ce9baa6fa30c619a73d17f9ecdd2bb88aba6ea7d15550c3b78d7af95357cc347953a7cf6421955c68aaacac5c68a53eab371d6a2ac635c9154cf6c2615611ae53cf4ca9af458c8c7187712ff850f6a9185514ee1b4a99ec7c548639ec97b0ed72b15635e7b4f0e263c66b3032a2c48b329cf2564ab3895527b59508a318eab127992c843a6c81a8ca88a33ca4c24d8ea1368c712635d433d0f21154355b889b34c96afc47adc1ed8e9318eab54861d84c2d64a9a0661d54c4afaaad452b01)
(br 157
(br 131
(k 7 11 0x62d1b1b6a8e84a8e2451d639ca3236d2ba89648d8dba88c31b75118f39d68b4cf7126d30299a8a30f7d16e61d96721872b1862e9f6a2952a655a364deaa4ad3f236dba892b605674ce8a1d4d728e7b712566244df126275b551ab3db489f4dc8dacadb09395b1ea35d13e5b926a9)
(k 8 15 0x4fc7c5fd0c4f9535bc4c5149d13e89b4cf318657b9e5630c4eb4e2e1e654adcab9fc04a3ab2174f635cbb2be5f6ba276626f12b3593dae89d98d642d936518a37388f6988ca0c9b2ed8e75d1c63a5e9bb6d3e1bcc511e63aecc298e23ca3b886f909d5861bca723d3713627537638c74794f0f1866988f27e7b174989d2374713d37cdc9babc9ba564fe8ee755c0c8b9215ac81d64f640d132426b495a6f7dae92131c63dac6394f8f35943989bc1af0a40d2bae891b884554d644192545c95a75a6899255d8a375d1d3e15e8b13e45a745da3c4a91f452569eb1d6e4c44f92a27d3a27ec631e6f2b1a663c0c8dc5c37a262549b29c8f1d5a627c8f31d7644d6e27cbb5fc852644c89a6f031766bac649537a3c849793e5792f2dd072b206afcfd56f7))
(br 139
(br 128
(k 7 11 0x51cd6adaac9b44f926590d330efa176c2ac8c730eca950d34396ea9093ae88f4a89b2cce223c9d3c90354cc4a7ab25f559c290326e499e497a66a1b889d2dc5c5816a9e428a46ba40cd354cf498a664789334d3a52ca3b0e6f55)
(k 8 14 0xaf36ca7893a1bcc4f89f599474fd3627c47a4e9e13a47dcca3a7e770de49d3e3e51ca5a7eaad8461a8e2cd274f9b9591536126249a6c98d3e865b5592722c891ace1499a6e46e6213e79228d3368b34dcb37116fadaaa52d53b686ba766230d47a7c8428415ca89f6ad7449aa67b0313d3d86f40c638714ed6469d1d3e20ca705d63acc4ae9e28686d3438f334d6e4ad1b27a4eb4c56656c1236bf49bdc9b8bbaa77d185bed84bba376d316a7b1a53ec253d53c297fb6dc4a384fa4cb221ca711e934ad96723ccd71a7470f248dc4af94eb6953b8ce45c66e54d84b59d6b6957bb8c346e9f699e85b93d49b1c5f98f3712a1b6959c8d7b489336e429d1869ba3eab07))
(br 163
(k 8 17 0xb981a1c81a7449a0721232b89a4819264851934e244fd0e26dde40d6617653a1d52d51aa21db62fd662ac45256d5548d34ad94819524a8bf3a90747d5647d6f531463bc75819664052ac3043b0c2b90eb313a6fc4edc5213a89d26c7513a87b389f50b1c439372853f1f29c2f90e27d42af8186b965698a95d863a856657a1c9b8834b5a675a7c9892b53c663ce4a55ea2ab1a6b77b831d0f03878ab30c9fd944fabc69a849ec7e0e14287314d515ec3103559676718f534fc6197e98ab22fe7b2b80cbc44c93cae023cc95a6f1346dee1fc4793626cfe2eceeab26e26e569f26e9886623cbe23d1bb39429330a68533b88da24e42758184dc0cbb8789f2568da4ca8a7e609aeab26e4ab0e0ee7)
(br 151
(k 8 16 0x40c6997640dd6871035da562fdd69f20e28606c31032f93d40507b38eba8a4aab1d61fc751ee53c87b38bb508b33adcd3f818b9a87031ef2b4fe021d461dccd71873f83889a57071d66997f5153d27b69c78c11d47a114d538c0c3554210f03b38b330e569fc04de2cc25606c31d61d6062a495808c383a1c5d94e57dee2460e4b53f80aacbb6b07547e0e13a5794f932270f20e3dd9c4ba3e539d606db1a6578db8fa1e13b2b4fe023bc50cadeeb727e39c0e29d6395e275ce53e4c4e94e34cf62750f6713a4f8c37794e751aa4fc3c3a9a661a86062067790336842c0eba40cd354a1cb8982286d2a892b549032594340cde9f0924ae9e9292ba8aacb77b88525481a8b990eb390ba91166619514aee231cda4aa860359)
(k 7 11 0x16669a1c2555640d21ca92bb884aa42871de752067b23e95aaefa5d1de9f9032cc7baa4951d47221ca9152ab2ed6455a0641c9ec7d0e41cf6db22643db647d2d9f8731de60a748faae5627f1f2be42b7)))))))
(br 172
(br 152
(k 5 8 0x3dc3a89b73cec0e2c73bc9da564fd22a97ba032f1de105525c93b388ef156a4aa5230b)
(k 8 13 0x12710f470fa35e6693949546570b2d2215520fb91ae903b8879ce61b2f292868851f6be27de72310a448896970239d332072fb88893dc7da8cec0c8efa8a723ad0bb88194e479d461a42c9190bc0866927515e549459387f49ca939e8e39d4349c739b6a99d896c34ab89b96a7e5781d4ec0c4d85d54bde5e0b63daa426e061877f7797f6854234aef276c3492f21df81b1c36462072536d2b544618c395dc45594ea9116515ee40d3a9fd24928d249ea30d85a44a5a8e44e765750d9285d2075da295d4ef0221cfb1d6210f4759d4758ba3eeba3ce1a911ee488ef3aae4ae9de4ee1a7da881d114a9216979273fc354215f472670b21a18f037587f57cbc8592f36d3642dae40d5f3bb89c481a2630e1a045428f33a864a89f54257426e07492a30d488d72bc911f448cf49d90397d14e301))
(br 184
(br 157
(k 7 11 0x2d345187514e47bcc443d523dda6a8a321a6f7273172edac27d3626ca99789b85a4c26e0627e9b7d87183b6c7584fa6dee30e022a6714046ba860eb720e243032a5ce26d1927eb32a5e62077b2dc7db4ca98b93f10f98aa475ace1747)
(k 8 12 0x26ceb2ee9e8ef20ed7a28b3a7871758ef6190353c81b5c4dcc5cf472669b89bbb92b5a6c62246934a7d1c499952917587f2db472dc79a3695b5c9bbae9e4e4db13677d1cb1add8626c9d1069115f0f4049f9a6f798c5ca7a4a58d459596d998a19b937284698db48ccdd61334fe92a8a4499a56a128a9fc85861dee732c77e05211c47baa4779d63bceb6d8934588524d529198c2c2e8fa246ee16751b690712154523632036d618914cc48adaaf2a2b692554522c3a7850d44a89f4b090b2a6a291758f741c4d8a169907a896eaf1695090fa8bac50a4280b0e8a1a65b8cb26d52f71ef0b406632f))
(br 196
(br 52
(k 7 13 0x2746d434ab92739e8ea9a2e107938f3b1a7626ca395a49174acafd4d3bae8f328f274ee7a3cd3b093799842eca74d9444e9c68b2122e9084d946933110b4ed451de568af32e047dcc45598659a49233cc7bc5c93cf4b1a4e9da634924e89a775d1b6738ab91d164291)
(br 40
(k 7 12 0x4ed0b32b4728a25aa922e45c819ef2351c3b4948d84ae90a0f7cd8f7319073e9e44d9c68a50d950d7cad249dd7493a773d10391a163dea74548c8445d5d2c66b831a6e77492933d48c0493ac69d8b96a4389733b3e93b1df950ef919856d824a3a175d1479390b9daa4939869dc85222169d9dcaf1e642d228524e57b9e8b511f6122fb4062e2a56532c568eb51d2349858a92167731)
(k 8 12 0x14513b5cd44ae9522dcd49e4619868b2109f2168a1f50da89c41c4fb011364ec4e8919f75345388c09844f97241cfa3a9c6a20daa922e859c6622467d2468980893a4ac8a020b6a35d145176a23bd1798aa4538632c8bb274e21ec933e82727c1f4976b1e69333b231693b27685d1485d44ba27642d449dcf4eb210631689f0e7208b22d3e92332875c8c91cec819df0b0d635cff172e86724c851b65c8f44d89b208933e9749d89f298ce653ad252209)))
(br 52
(k 7 13 0x2b59109da67816474a914645d8e2cc93b51f024bc91bc86bde67a0e4d7a489309710e442cd2448b5271aec844f52f2067bc8c6bc5e42275454f4c22468baa721123a9d274a49c0a4354352349b6879c8633610efb6ac23dd0bae8f7a4cc48ba764ece243c31af2391de71a28939c67a4853b2da919c92f45da5207394f6c20e7b6e655d98df42c8b0a447bcc69365)
(br 40
(k 8 14 0x54a763ed2b36d449196d85891c88791ce9180d24a290ba8c84b6cc4a88e740e5e28b5f2ae4640c99d253d4c62f6125a13b3c90d45d23498094527a9dde4a2d764250d2b2073d29299c5c618a1a2a7b2fb08aea4663b92021532339d9110d2a522a111748c069207461d764242d172035d586621df2f17248c8ca4c2ea3a10a14f6423cc48e1a7d18657a03452e4809ee42e1a91a89174bec228a4d152859ca6210b48de5991535d1533d2f3010fa4892fa2ce497a7e746722aea99ed84aecc7724e55110d9c90da893d42e42914c7437d226a2889d8672684b9a887be86624c4b230c85cc6ba24649617512663de4761123011f7312c2988d7586465bee442cb1a6795489174ceda074a95c89198e869365)
(k 7 11 0x5157d081a7a1d69395596c2a1276a49619e8f35242cd74fa5750f16f6135379a2893cf43c893aea727d0fa716f24f5539cd16fb211121687913f3ba29614e4b1d24fb01122388a19686ba44aeae67a25f5d9890b25e85d7485c86a24f4389f49e9aeb927224d524e4c327b2744e42912bb31be81c5235d0f748aa6ca655010b4a4875a887510b7d90ae42ca1a655a92bab9909f473a1))))))))))))),
    (br 142
(br 164
(br 133
(k 8 14 0x58aaf7357c4dd2c9492755ee6af8bf35e96f31a6908e748aaf070ab2a6c22a60e958739768113e732ac5da3d2227c93a0e95add7236c8f2bebb4dbeca9a3652ec24deae13f292b2b92aeb0d2cabdcd5f7989b3cc3dce7408b74ba8f612e3577d8e72dc5da7c7396ea983d3c539922a5625b90f29ca2dcc5cd7de653d3f5cd5f1cf37838b739c59a445bae479a6df76b09755846b9d522fca7408afaac8f1029191f451a66da4f374385da0493a3d3615a9f1527d1e65fa3572ed13e27e6e41dae242a132e4e1fc91297578b8934ed6ec3)
(br 125
(k 8 15 0x1468d1ce3faacb1102204ab54891b9cf3908d331e2eb714631e3e878fe2a51edb0639d5a631d1f57cd34685712e5092ac71661dca74a849a5cfa811174ba3d6e2bf0745e8611e4f94e589667528e3badc63a84a2cee4ec30a93e89f49cc52a50a1ccb14a95f2ac6d939ab8a99e8b48d98e47d84909664aee22dd432946abc619e628eac9474ed02c32c4db17658b264e31cab204619cf5f23663c9d1a13ee736cb1628c7586869115212eb7408f36290a30cdb12627e0e2069e2849395adcea284ed16e59bcc4f91edb13ec346ae46389f11e57b6ec636c115b65d18e6d9f461a374a2dcc70f340c3c4f96e61c9d662ec93b6c40a2eb72bec3908bb284579768523453a55929b)
(br 131
(k 7 12 0x26cc91a634c4faa49b6d9451364bb6d6e3cdce4ed4f6b18e4b93f798b74d8973ccaf952e731d563cd2169c5c46aae63d724d8a34388727643afc55adde631c43a8c43992ab9592727d2b276a95dbb435c9faa5029da362dda74f25622cd31229f45cc71a679c86be50d3b1e72727ed3b98b7a8c79a442db1e5a4fc95b9c9d916c718e47b4e6e2449db1d211a650d3b63dac4f98eed242abc5eaac3)
(k 8 12 0x32c53924b5a2e4ecbfa794345c8bd3d3645d2226cd3afcfa8108d7695b8bad624e9eb913e46dce649231665bb9cc9b58870d390a0495a6eb31964d89b95b1c1f49b918f39d8a12e49b95aa5da2a49da56ed2dc9db9cc9a78f311b79a4c4d9da9f0a92cde6ab10276ac42457e31d6665b9c9ab24aaa96b78bbdc8d8db236626969b8b48da4263e649596f618b895b9c8fa9c5be4232d2236d8eabc5ed646c63956e71e6b73269e47cdb11e55dcf173cd8701))))
(br 144
(br 101
(k 5 7 0x44c63c5c4cd56f31db0b0c7a7864d4e2e3cd4ef715647851a34fa286db2ad5e27cab48986fb)
(br 157
(k 7 11 0x1f7a118663957891f69c895becb5ea47bce70a29c6487ba14619ce7dbebef13451e63ecf326f899e8f71f6999a480b24a1e449be266231da99cdb4a9a6e2defb4093fbe898bee72404c74dd7d9a96b9e8fb4dc7dcf68b7116d9b9372af891f65be9e42ea7719e94f2b6a7bee620e73ebee7375)
(br 87
(k 7 10 0xc336c539335cbcc30d17638f33997245d1efb1f622e524cca5ca45092b4539844a9efb638db0fafb478db3cd072664fbed56e711a798f3839ee30d33286732e473a3c83aadf7732523cc8d808ab1e6c3839137b86191e5cd7c9ea871731299a864dc8bafaadf757)
(br 171
(k 8 14 0x9710e619d4c50fb2fd46539f43ec7d518a3558fb27d4e8907b9f6813eaa43a9da62885aacfa91189b08c727c7da16ab2684ddf6ab3490b3ef728d20e519f63ec623ccfbdca5436e0e41c61d15e62c2ed7ba0236c53b0c63a9eab7da14808bb35cc783895bb5ee45c46a2ec32ac4daddf67729e538a3618ed85887c5d33798db31c89a3e0266c91a576722e7d7b84b94e8122eab2e48ba668f7da4c7d9da41ced1c8f33ecd218e7bd86523ed6d22f7d9c93726f6117d7dce535516e2a1)
(k 8 17 0x459870740487bec5fa2e97bcc8b9f64dd4f76bdc859374f4b5a629edc441c5faa4a728c8baacfa6b88d42cc549d2257d8761a58b721735267312473d0c79ca7b6d26e9e96b6393555dd476a567b8498bb519f49130df63ee0f61a7842d5775216538ed489ae41d8761a392b2733d2fe9cd3c3eec63eece44ebf7d0c8a04fa3536b4292b710a253c3ebed0229cd242ddb61a28bb1f683a8c70aac79ada35f32234c5b88b329ec2290fb408853ed523ecc3468fb41d2bb1aab9c6b9563ddda2e30720f296199244d45216469470e7722acc734d844dec241e6a31e7aa2dc451ec32915f7dce5cea1)))))
(br 154
(k 8 14 0x14f28ca78db0fec3b7a3ca794f30ef699946ab1b699987451b617586c729e30cf311661c4c9b91f178094315f4555c7396c89a364515e3b6e696a1c61a265cda655db655dcf378394f41c46e0e44de69329ecb1e639e0ea18593d166a38e7ab923a9bb417ca19b9133cefaafd3c9ec5def6129636ce72edda34e9e5388f1925c6bec718e9f6184fae48baac45c4de63b463c7d137bce4699ae52d172a74f196a77b97b2375722e9128de62777b0f373a44a385cc4a784a91ad2a8a45156639f60239d4b1b67398eed1e669c5c699774f16e69a9c69957af9134ae5ac32a6c983907296e729647a861657d4f296a745def59)
(br 74
(br 62
(k 6 10 0xe11863dcfb948f728d032b20e998a3618af2a5f6db153838db13b61c1cf7404b64044a587079b90ec71893ed71948f32bcb72a4a7dc6623dd314b6c23ecb79c9293ec7d93983f045896f712a6b317)
(br 48
(k 7 12 0x41d33958c32de2e30ea64ccc736e8a41e5b611b6685892cc73b1ca1b1317aa98d137bdec4c295be0955d8e249ba864ff538125639cdb29b1631d0f99b290736c95966f322ef7b08d72dcb3186c72567db6e8b291ce54e2e45d663ed8e5f55236cc7b69293ec7da3d5320ac722e5691731d37c104aa9b291754cf7b0cc446cfb6d8f39f829e0ec320ab76397d4a48398f751b67bd862f39)
(br 20
(k 7 11 0x10f2af7d6649598f892969994b6ddc46d917aacb422d33959718b9076dd94619f6599076d90763d145b98e64907709070c770dc463dd545c290731edb391eea9817c5d5331e9e3dcfb1f6c7959173cc8bbecf73b8f33dd5346cc74dcc4959b62dcdb2c62e4ad17798db1626bc5e0e45def61)
(k 8 13 0x9b1167390753a660a763c1d0b61cfc828a34fd862bc9b458c32bdf6db1e649c4d94707102f342d8631e6615e7331d162dc94abdf72b1c22dca7459f6998a71395858e6da570761d4c6498960662615899485bb8254cc416ce453ca6ca4dc5b93631efb3116f3914329b88fb41d532732920e8fac90b36cf341c9bc04f7b0c5c324dbaa93fa295331c69d16e225641e2f371029bd0ca1adeabcbd3312761916205b74511783cb6c23ed072c2a1a0482a3c9f8a1e3e0e50df6c72d67d9339faa64fcfbb8d16b24dc7da7edb1f68dcac40a6e46dad2a6aaacac317226858e17bd4e62186db21e8588da1a26f30c79ba8aa78db4594e4b5578bc1c45c85619174d8932c55efb11795bde53b1))))
(br 84
(br 152
(k 7 11 0x439564ce365d126268aa43d0b136f73ecba39d5a81153204ba629e4739332e84fbcd02415c28505d558fb146f7408f7589f439dee858f71fde635e021f68f3131b31cb907d7da1653dee8091455dee80856ca24cab3cd0a8d)
(k 8 13 0xda9748ba3421d1b3d1f65b93f22963451f6a3887d2e5e1b6fb1b7074066e20f17a1846c06663ec83a027dcacc7a28d741cf711736d5efb9e86d87d8b93755bed01296a1c1e5b610388aa85409621451a0fe22d565d0ba8509b2e89a4cc8bb9d0a3eeca810db2c62e99a376215699a141f6ab448e25d04d2e91739d0a811078ba668d228ad1c45c90e8d136638f343a15da25aab1ec5ca1c4b556438b441cf7266fb559742a8f75591eb11f6558e785a34b68c73ddce1165a813ed647b83854383bb442936fb21e79ccdb60fafb41d051f65bd4c76b6d8e0af7ddc47bdd483a9fa91ce9ba8663e0f61171829ef3d8b8ed0f7468f344cfa3dd0ae10e73ce9e2770776dc67f39))
(br 64
(br 172
(k 8 12 0x11718b1f15ae711a1e72b42e1445c6a6051a6058a4ccc31b6fb42f045f62e21cc31ef178f88735dce3ed055b6ca1e6c31cf3312747e5647ea6fb2fa9894bb08bed5ce79ec5f824ad0b2af3f12d79d4f5a55d2f0b795a2e9fb9c43c7ee3b11f68ba5a5f66255ce71f765516c230cfbb69174cc499f7652cab6c7c53b9f32605651f645d3349d5c43c7c43b9c559ee55de685c28c7172a9bccf72a6fbd6843b9c839f698d5c8bc7ee24523e4b4f31cefb6d90714efb126f78b92d23f073dd8e7d)
(br 176
(k 7 10 0x13326f7117f2b54c7ba1e4ccf7cc887d2ee31722e8390f7d8c745dee30d312972920e7dd150b651f63ccf78b9533ec9e91f173b9173ed0a51d435170a53d331537dcc47d9ee7720a851db45b8d5c7d937b8967638db122b32b47d9da9f959332166b8f7439873d1f74f8bb9c2de2ea1953798878388ba864dea6fb0dba1c1f832d)
(k 8 12 0x1053ec45d33829177b88dc5ca1caca1d4df7651f65f6eb3d31254cc7b68f73eeabad1338ba3e1f75573e6445c6a034b30a98a39cc3428ab3dcfb468fb22ec71e753ca8ab1ef531272b1ce7db1c8a4dca9bec8daaef73cdda22efb3edc45ef0241e5a27696e1495ec4879b65edcf991076da2e55e5789aa8619f64ecbdbef0b89286a990750f0b812567d937738f729d0b99b28bef05652569fe2495b3259d5fc2e068a29ee720a7bd5c6d98f3b0c3ab94b739579dd54958db2deab4531e41d6e1cefb6dd96e329)))
(br 184
(k 8 13 0x15e4d986850eaa11b63147ddce7aa295faca444889b42eb2ad29694891a290f252dba984cee7612665ed23314a62e515314a58f9512230c9b4289b568a42cc9b489295087f5684d142391450a2630b3abb4558ab2bdb62c45b9de2e2242de6f074058e7d0c5428c72b4839a6ed21e639f67242c54e17951ee4ce16ed2167d9889120e852b47518e85bb4629a67dac9647b873216a7216ed216c31da99ace7e26c44942ab0ed3ed569f14655ace56266ab26c69a8450a6642cfbaba1e8b11a55acc16dee2acfe87a7e2e187070fb518ed28a347688d11ac3838b72349b7da2426cfb6195f738c35ba858e45)
(br 44
(k 7 14 0x34cc510a538c754da615edb27cb331e865158b3905d14e4fa148a4ac2168a31cebc1685da1868b31c51b6cfb5910a5885394f4f4d229ca2851f4a1a24ad0ba3eac67215e89156216ab2e48f228f33245dd892776a14639b13b50aad18e448f73ef6244dda7515630d1650db67dac89eaaa2acc7aca14459f4aa8fab10ea3cab66399)
(k 8 12 0x3ec1fd0a31d1a43dc22672bd8d543ee865adc22f68d1f76241f03651f6664e16c495aceafe050a36cc73ed14968c9a2c04a5af636e864cea6625474bc7d9b6a9d0d33aa8a12265a31c7db6e8b6118e6d8e147c7dd0eca1f71736c7dd4ec2286c71f6dba2ce439d8e2ac733a8fb4158a31c35d8e75509434fdbd27fa54e44fd2fcc8fb9cd94a19724cd61de8fb9ca849ca8642e7f8146857aac3faae27e8a732166da3c64a027ba0ec715661ae50a43c42e568b16e619cec714655b6cfb59)))))))))
(br 154
(br 153
(br 128
(k 7 13 0x8d54c50b1c468ea585628f2ba4f54fb8af22be9222cb314e752c6c2692964e549167535851e27e8d868e72bc59b0d56226754158f6d1ce4795645d531528f18645aad1a2265b2a68bd8c71589f4284ea2ccab469171ceb358a448294f4ec59b0d5635d032cc8baad531cf61478c312b0512a3ab258f59095bc8b736eb241ee2071549634a966e7588892559345)
(br 129
(k 7 12 0x39c44a16c3186a9a4c9c96139eee3cc7398b6197e9e31caf0a779a72c31e6b9ac92f28ee789e4cb0ade23d8e41dbfac8b3177532b2c77089331cb7a3dae39ca5b1cab8986ba4c70956a75c9d47395e20f7720f4f15647d658636d724348d23dae39cab89a2cbf9074fe1a53d565c8e728fa728f6f4358e39ea73b0ba25c90a168f2e4ea31ced498d731c61b9d1a2bd9241cb92bd3b12f73c4d56a1)
(br 133
(k 6 9 0xcb1765b8e752de639cb777b5cb095624526509969dc4c5cdde6588b2554235d26c309b77a763cd2623542b9)
(k 8 15 0xb68c3236baba8e158f325d7423bd45bc94f1cf75173799c877b0c89a56af2e65209157b9c2e8eac323e77d4c3da2e45d1a53d397392ba9ee49cb6218ec3b89a4899e6174752568d0eab777a86b3050e7498e15b8ef28d861e68d2324e6b2a4b0c6197689b9c2355e34d7239e262548145d865b2da8c96d9c85cbcc61ce473caeb24e529b8945a49171e2ad131e7192db29185acadb3918773a962aee7713893908179873d6c9b25a205cebb61bbc61a7717113738f3469c2a9bc91730ca5a9e89b9e422e6386568da26c70aaa98e7ac8c7708e748a5593071b618655b1cd3838b0b8497a0461ac6596524bcc3409f45195e549942dd9229d02951aea5923a7a35e663c3d8a32bd864694958e4c45d5f671636191a8b23e1a4afa7a8a89adc61a85df0d))))
(br 83
(br 58
(k 8 16 0xb70331c638fe1ec8220480b1cab6d0fe3be42639a4a39ce809e6859f481a2e79a16912f6ab93d90a0285d8c51a4245cfa26e6342d2222e6363cec81848bbd5640d1e3cd0294894cec8bc0d8f59157585020aee79b9173bc834789f51d8e1ed4b2069baec40cedee2049db9e0a2533b27663c0ca5bccd383b845d9264ec4f60761478a31c28f40481c150b3de6e2970b949573dc7b946918d877a2ec327c1be06c963b5c5190b9098e30cbb2c4309e6957084994c519648dac49520a79ab5ae3bc73a1641103564823252bb12e2ed186859267d48cc4618919da5a3be3e3ccf73b8f33dd96244d731d432722e18c61a4c9f186ab18ee181849a4481d5c49c861630c51a42f31c279ce481d1e0eb9)
(br 86
(k 7 11 0x738b481cc4b90e63f9a41a4ed6190b649e4819ce58a444f9521e47a30cab2e881174498c426d22691ac1490aae4488134861bcc31b9c7398705186ed2c522150c72c522252c32c51230cc93c954829292a8f32c68a42eb239cb14890b40c39d03b11866295)
(br 74
(k 7 13 0xf310e9b93e3cc9f49c0c245870710b738873845f1477d1ae4fcee063cd3b434f71e7033b89f35d2681206918c3738e72462e24616b12063b91f45cf3404ae26f032071718e7995eea39ebe30d2726e9231c489373b1ce79b848dc9e0ec9107949c253d61a29034896d22f619891b31c81aae6390346cc7db8e1d095cc523e9dc1c43abf720b2c335caf1869118877ab2552454305)
(k 8 15 0x1c24d8c36b8592489b35c8f9268a5c4593f91f24c2bc0c61c1e4263a0454de65d91b51483c84c7618cb1173b4d85720434cf5ae4847732e4e46cc757a24a2936384fe26e423851221c9b2bd5279069618791a60aa124e3bd864c5ce405620aea9c0cafbdd07708e746c9daacc7828619e6811e65c606e11de209121cd4305d886bbcce7206639030e8ab44b86f242c398aa4b27670a63531e72776a44819e69d90e245265b8458eeb95588b18ed721abb1cea902a24e0eb927622d5649a45c23cc93a8483ae6520c3738b8c0e42bb2ae7391f24d46384c390bcc90a1628cc781d1c81a767bb5c7093639d073dd0b0a861c0c932aa450239d0320747206d713b81ce42d9de40d179b90385a4473c05627d081b8502242813c843863dc536811064d952792e8819e648a0470ac4fac5))))
(br 139
(br 72
(k 7 13 0x3dc45a7e2c63663ab2d71566590d24dae235053b4a4ac676af1265956640d3e4dd5958b84ac9923bd013f91b15e83a2c9cced6240d3746c4bacc9f2068da8447996ab3a88149b0c4fc86d3d47b08c7ac90ba4c9c3a9da31d2611eb34f88f57c85c6d62126c746c8f578b0a36b124d5a3dc819264b15e2174f4edce3dcc61fcb19fa3481a0b3d55cc42bdda35cc31f4ad4998a27c61a84eab9)
(k 8 16 0x8f46c4993ee11c26ba6ca5a7e4a53ec314b6b92961901938a7abc4dc9cfa42eb2585c22ad1b9890742d722e46bb9d2d286f67f15e549715088f20461a34619613aa84d210355b0c55a5276abcfa41c59cddc209381cdc6dac28f186ab98861c0d0b5cc843a93d4487560c3ad6d4719293319ce27cbeabcb9b583ab5c61dc5392763b663474783add4a7d853937224cd250d660a53cd715b318094310361d64579874f2b281cee0e4ee1a136e17bb1c80a765c53b57855a534f217634ed862ad3b49c81b0cfa594a7a1b61709034f4ab27661b1c7b94f47a7f6118729ac8e157c6395705989611b7074350b18663c0d7357))
(br 97
(br 133
(k 6 8 0x8b28465942f328e4789fabc0c27e7612e9f0ea955089f49c1c2ae4251d464deae26f03a49575644faec3aa8d42ef11e9d9263bd42b7)
(br 134
(k 7 14 0x2dc809293b51223526c71ae4b5de7f142589025c4811da4094255ca88148c204aa2069250a3483a56da41d0312695708455ca8c1a8aa2ec7f2e22e8a3108d2ed2068397d77ac49cb2477a04ca5c451b849b9deb1204fa2c4ed24d1a20677ac4814aa448f91f285de276e126edb838af32ca4a55e745)
(br 128
(k 7 12 0x1af37146a2c1c1d51f1308f5695f4a95f40c48cecab58851aa68f32ac70fa9892337206ab3a848cdc579468f15eab46b9c978c718e4ac9dce24ee78f8d336c50922c783c148397132473a28af55bcc53d8e1667511f7111f3b738db34e2723)
(br 131
(br 73
(k 5 11 0xdb11e9bade4ecdbab9a68da8c5095e8989f47b1c4f8db39d2a1555b4518e4f9369114673a5321)
(k 8 15 0x912045597463ab47d0a3409425251a61083206ad4882f4685d508a128cfa6b1163096e27cc7579032bd4625c9f116af2dca12e8771a451bb479a04fa1545bacb6d1e67d147594686924477c14648d255568a3244579236f147432ca48d652d4aa243e8a2a54ac9742da8a489a60a2844f8d291768772dc5ba7c3bd46e7116ed408b6ca592bb12a3853e2345da4e9f116a7aaca1ab83b91ead284508b69ba7cab6388f4dc3585cb86063ce5a2e63e5b0614089f1c279d94c94488b5692a7708f3beda3bcdb3e89570b9c8192aa15188f0fa4a96c318aa7712a9ba7cb0972a10ed7794f73aad226cd1f17655b2494a56427512a53d59248779b6e708f3a8e73e9dcaf5196f22cc915647a1cb8961a8a933748869e3c4aa1ca4cde8ab1))
(br 129
(k 8 14 0x1bc478e727cea4647dbe89325759525424de764fc8f27e47b9caccbc9f91ea9a6eef1c277c7f6216647b9ef6911194f67e23e8e1c291a3c9f9b8d72de35e6e9c949a3a3dce5792b48c6bcfd472da98cddde46cb94de3ea32462a6a311ea107da3aadce23d234bc2eeeb377793727e3e23cab57c845bd662451e23c46ae447977376b8a9a6e9f8f84dc2b7526e5726eb196facd7c9bd25df5711a48a7606747ab418d221951e53d2a16d1aa311e73a8451922ab12231a7c3b96650a5cea5b48f4e51f0aa48ab4a7a76ab1139dabc73992a14494f23e4fdac4fc4c3aa3d26c7)
(k 7 10 0x31cb99965663ed713ed31576d95f1b0c7ac891a89372a2a1c7eae49c5b88945cad5e4ad6f2bc9fc7d5750bbc8f96dc292b139a5c4cce4a5612628ddc48fd8d39b78c747d2649d4f47c639572bacb9c8f840a8c57aad1b4492723e50a8cea49cab12b1b3f92d27d762449b284898871fe568b2cc49d5e113458fa7ca1ab20ef3a2dc6250a560af3))))))
(br 118
(br 58
(k 7 10 0x2063cce62ecfb2113e909fc839ce484fa39ccb39a8c398a31dca143c9c838934b502e11535588b5988f32d4627cb370a4e57c63b72a311e6daae629120e5f9073f89f2dd4636d2220e9f20ebb2cc77afcb7ab90324d8eb9)
(br 62
(k 8 12 0xef40c8397e55d2d5b8bf32c3d9274b1df5f4b55ef3102548a326ca11e8b11089325c47abca92c913b8aec65946938c71eea37092f49d363bcf35ccac50927a4a52988895ec98d5cbac84c71e8811635110873c4c81abce1b8855a3c972cd1c40dc251503578a33bcc75cce4518db17556584494696342d6239d0b12ca32e4779b6b10ab98b728d204ca2c48115e588c49dee4aa1ce25d760b512ab116932e249a346dac42a91)
(k 8 15 0x9b13928a9b38ac42adc25151b31c7f4855e46c63d4c6149d36891125249d8ef714da0443a4e485362ad5ea11665088b31c250e2552589b2cc8d8835598eaf15f31a98a193a444c4e1b8a7227c693c91313ee113b98a6c81ae5025c48f9215855f452e2e11c29d87f9394759448772cca30e7b3aa2564ba0b5c22bcb334a7c4f98e39d66c90d639c9f2b93b2bea64c5465caac8989f9883bace42811ee20dde2071320654e26afb0945586b247c81abe723bcbb36e62b1489945f91f39e261132aa2422d3e792855e1ee811e5360a373c4c6dabcacc9c7ba065798f314889f15e915cab4a4ac218e40d2757d24aa2c31324e90abcd211f1319327ac9135c431e06af988ad31c41eb3395c82126e85cc4599a414937b929e988c7348c732f722ad4225126828afdf866248e79d82134954899723dd71988b94993158855228d)))
(br 174
(k 8 12 0x70c0c2be06e7102569294a8b946bcc4dd456b8b149d230b12b44871588c73cd0222451129449a45591f39de68120648b24ca1ae49bccc9216b1569715645094485b2473ac489a0ee14a8b8ab2988935c85119440c1523b906548973650f328a84102f33f90731526858a1809a51a8b0af81a0224d29798b78584116eb8923b9594b0a524a6b2a173880aacf31ce79ca4d220628deee710b5b89b49bcd021af0324e7b95781b9c77c2d621ce126e75588f58c0c44a764ad2707176498f34adce28ca931e7658559abbddc27d)
(br 167
(k 8 15 0x18e27a89328ef6293b4a8eb0341c5597241e523a886a7d024349346bcc93a5e838d731e0677c1431e062ed274892b2edae3cd5ee710d798f3112e181b242eccad5d21127456b93b2ed274d881b5c6b9df3149d225cc2c7796e3bd07708af32c93cac9389389c048096f9084095d46586af0309389c1dce44c6ba4303649134345b9cf7b20e8f8814c76241ce7bda8c6ba4e49d0746aca73d5c224cb3298a4a8e756d15e649cd316ef31ceef09f498935b992d785a2c6b946116ab435de2ad2b55c5dcec937b903838932ac7b1464a4ab468e15cd9457cbc23546a2d4de631cb108151d4610e815d8754989127649c4caf55c0c24626f32424adc228c9789a4e2555ef72065b9ae22d5e5dc1dce27650adc6bb9c73a6240d724daac939036b8ef48ac6167d)
(k 7 13 0x7f27ca2bbd1f11f6d85ba35e61a45cc7ca17796f2734b227272331b1e71f2a6a2cadcf0513f79c349591f798a2c9c5cd8f1f2c2a5cde27011ae1d51f5dc77b9d4625ce790898bbc739b6d7abc0c899ae16e811227524e8d798af0d7a5c4dce4ec739634531c49956918284fbccd728a4fdc4549a72b70c1c9892735dce55d2650a070b))))))))
(br 148
(br 134
(br 123
(k 5 9 0xa3c4c3bced272763b69e35c95204fa4ed4ef30813e951928d753c2ca7a171714ec9)
(br 118
(k 7 11 0x4dcec59ae44fabc70cfcbba9f1715e55d6650d3f2f226a1a66605275090f297134ceae2e4c349e92ef10f9d90f93a26d33022675710aaf8992f2e4c3b18cb55c42d264e43e76db15e4589f559576d976267730a363cec9dd258707)
(k 8 13 0x57cccab8bf22e674f0af99d1c524af22e9e17f4f2e66652cb0acb3329e9da6caf2e54f0f2ee51cd730ec62bd0fa7c5c4ec4bb5e662ecd3a798655d332bd4f2f1161af2d998d7a48c34ccbb22e99ac55f3f13e4cd3a2744fd5cee2ac9f4285bccd5e1427f186a715e558c3328f33e89f42a2455a925248a386ca9d3493305db08e1aacb427daf4914e348aa5ca150215e7f1868910a9d4693344c6ba4f491332e8f33e913469171f52aaf58bbc53aae51d2631d5e34c79946c3b193f2e7472b7496b8af30c6b99261ccc999a7531e64cdaf0b25a57d0e9e42cdb9393322d3f30c58aecbf2164cd46d7146db18649b1e7707)))
(br 164
(br 131
(k 7 13 0x3ecc72426d8c736d37271de9d92726663d3f2a55c63c9caba8e63d3c63cef0226663d3c63a67274eeda0fa77a56a312d77cccafd5c3b6f21d592c7ac995594b29a4afaaaed2c68ac316b4592b27d86a78c734e2ed711a8b88d458654f88d45d8e4aabc6d85a22aca45c53914619b765409171465090b4fb0c8baac8badcea4ad7710f79a569f1b7532e6afa6ec37692b42c77bcd1ab9)
(br 123
(k 6 8 0x27d1712679a763b4b793a6c79992d72561470b5584fcac4fc2cb092627d43175b91729de6b90f339d6611ac9639173cd3e45d2aaf)
(k 8 14 0xa3c9ca299451d7f50e4f732772b163939272ceb3611de638ae79917ad8bb27e4f4f0ef76a2e27c3d18676d54c993a6c9387d5092a3bc955898d2769f2672b13e63b251aaf16e247476394f9b88d1d44db6e4e30c61a8ec74862eb90bda467b54d656d84d95edb4f9332bdce146e72bd624cca31b6b32ed6e27c6dcec4f9933118e6d8c764abc54d6e5ec9f6dae5f64ec7794e6256e2cd594f9219d8933bc5faccaca7e629b08d7792a2353e2c48508a8d254caaf0a15b8b349893468ef49c8d0f246e045dd9c974fae5e70f1276185dc9d360b34d8a7add730f24e878b345d3f7324e5f94f6189f2fdaf4b7990f21426d6e4f82e9a56227d1a50b5c4f90f25d6e55923428b750ae43a91a53d0a50b0ddf0b)))
(br 74
(br 62
(k 6 11 0xdb1466da422dcaf36d174861ef30c761840b0de62ec61cad21738b728db6162c38bc1c6d92b798a177c2c31c799dc4bcad8639d5e4ed36fb0a77092b7992b73a2ef7)
(br 152
(k 6 9 0x29f0f29cc321e959b61970f8bbcca7a168b882d5cee428b157bbc499572be2ef70cb1fc936189345d36414930fe49a355efb)
(br 162
(k 7 12 0xb7ab249b0c61b9c498c35989f57b6c499b626caf5b9742ddde575b663831596e22dc9314e9fd88b7a89446b8c37d9eec90b724d36439076b8e71277d595868122641e664ad07618ef30cdb57ac42bd2b77a1612653df45b9744ce32ced960e29deee1)
(k 8 15 0xd715f331361c4b157beca71ce36e0e8590731d217d8af485e6c318e2e2ef588fb408fb204ba146db186ef18664b1e0a3ec61bbc29a851a38a4515d22b2430c8a81076408e7338c329d27050f6b08fba8974a88fb5870a5871a30eba8ba37025507995eef878930ee738a7b0d3349a8c225868dabc639a6a7838aebcd6554616167171e6a77bb8439cca2256220b3b2c37d187654b492124652889692424944e0ac2650379a14581214d4d9442a338d4b48290a96d57623ed131f68dbc84906251324b110bb2a36ba29cc08622bf8ab127673a044d8c9145862725157c141cd5e5d1b17d905c09428d2a8c749c79b5c3891a43d62af16887bbca1c2c738e75195e4cccc8379a5f58d26755d893b4ccafaec1dc359))))
(br 144
(k 8 16 0xf71a7071e67bae46d9e6d71ee63c4c70b0c8587d1266da7439acc7da66ab0fa99a8e2621e4e4adae53c225470761b9c769e645d0722f0b6188735c79a0ec373a847b9177d94544c50dda9f798fb6d870c1c878c389bcc79a4e6194564bec89a56f7b988b13e55974c524e7d0697da0e85156a11865993e1a5168d73abc459da1dcaf61951226ef8784fbcc99b9cc90fadb16b5f50a569273a8e746b0e0e36cb0966f32a2a294f50bbe164dc7d45ca1a9d4f7bd5ca19da13e46abcc37d853acdeecb14353c409f463a9dee2c76d17fb68fa3cd73511ee49eb6a1d147bd75f73b)
(br 64
(k 8 15 0x22c832cc5da1e29f0b798577b8a728e0ee11e643d4628cdb31e267d1663b62653e4e8727ea794585a0a7991783b5c28c977d89fa8d1783b0c3e879bbd077090e495176b88f41d8636d051de87bcc4d8c354db630d8f0722e63bdeae771134e9363ece7518f33ec92a8c839f6db4f90f42cfb5988b3ec83a8e5644ca793f4d88d61bec519561f4d21aca73bc1c5596e73bdd8f3b1ae798fb30d3e3dcfb5984d93b45c1c87bccfb6d8e709d41bdca2a665c67623eaf076387bacc5390f98a6c7d9eeb2ae4d730e2e931ee70a2661853b8487a4e8730dce22687bbc779b6f31865c8ab30d8f0717283bdeae20e9f11e4fb6c7d89b838b97bb1e7636c839dee10c77d8a783b0c779866dae6ca85266898619a4a39f461a2eb98395530c89a7f6d1df590c3779f5e60fec330aae9610f45a9b1656d8c7619dab9172619f5f72d)
(br 184
(br 24
(k 7 11 0xb33bcc716e2ddb6639f41a4b111242a7dde1f689284779f56e1de8913eb162abc649da3bcdba28db284a398f731e676d5ccb898fb31c7da0edb9d8ed16e64a76629b13a3a89d1b67787efe2746a1e69d3bb5c579165e4a2c1c77c2d0a2dcb11de8505b31caaa13a8ef26cf342cfac3)
(k 8 11 0x3ec7b83bd5dde4cc7d63c4c9595f5953331537311f63ed536383b60e9f9f8e73cc83b155f958e74cc515e6ab09626cbab128a45a7dde2aeef1f7318babc2c49f7798e3de7e8bb5c4cd2b48dde1164fc4de64dc50912c745df65955726e95a2c9f11ac713717838ef29e16c31ce2bcc51af3f4f86f187472ae799435928a99a62ed779132275715f42d1533598fb41c7da0ec96390735e2e3bc7d8c37794b6d8e7bd94753f1a7f2266193b85876c4d071b94b51d313fd5c619162bc51828ad7692564d144ad0757907618f36bccc3b5d))
(br 174
(br 24
(k 7 13 0x3bcdb1de3b4c96d8dc2286a8296c49a0a29cd70a83fbcc5226ce12089f5c9a42ecd70efca954d26643d76a0a71224618af6d897c15663ecef36c36e0e386163bdee3be0b5717e598c32bd3e6dd146e45c37bbc57b6c4d98628a7cfe8501ca7cd228855648d727d0516eed3253a13ec9302ed0af4f8d7c098db09a5123bd62651f679a0a0d37d4291258b143bce242cf36291316f073ddc23bd627d)
(br 14
(k 8 14 0xb33bc45e2d07226db226c51177d8af7792d52db64ac77b0cc0ae531bd857a34cb27ee7c69fc858fb42e568b8c31867dabc83cb47696ea1778ef59ccca5a8e4acd0ac2ef2aadb8292b4cd1727e9db6e0e3bcb336e1645d252569f256ef7bd5c7ba0e6a4a3df70224e621ce850d236c3942ec46d926108d4a14d3818284f973a9085c12bfb14c49d912651dead7689f314bea15c23ecdb64d14739424eca2cac55b260e2b473992a17d84e93eed39c95c5c7db25eec7)
(k 8 15 0x14730c57a2c8b89f285df0b0f35593e51c9f70863a7c4fa75da3cd4735c61a7d1b071866d885d08c331ec298857a15da2bc99bcd1a45d62fb0d79f8bf2be56274ab6d8c314699abc4f91aa177850cacd751d8f050a7348ca3c8e13e832a7d125087d15641d725089f449a483912ede28144e9073dcfa19d0b146d71f69f13a49bcd1a1848d2b28982879a34459f4895884f9728d768848393e27dee22c79cccafd5cc7348a113e9d195da27cab2b2898289f22d623d0fb6d8ef5b455ae60a41dc244cf741c5ca14709626113e894e8fb4158a20ee11e699ae479cc51b5513e2244d95483b8531428893289f18efb1864fc1d1ac9)))
(k 8 13 0x413dc5091707226db226c51de3edb645d3f1272b458e149489a1c6d834a24caaf1b69dae53e4ed132e5670f20e7b8c36d90727e2e27eaf285de4b4c344ef645c6dd1c77d2ca7cfe1e7f28e5792d9c8ed598fb41db65ad59216b315edb1f692a7e7e2cc9332c468faaf1dea195a8c216c37791349cd76d8ef8b90b15efb59ccc3bdce2ac46b0c6197250a7c61a26c97d87d24c5594e8518664a860e10ae1236c97bb1c4e858bbf52285921deb1326fa112ef0d27390730a7427c8285256109f5da27c9309f57a24a10fa99ac4bb45))))))))
(br 88
(br 162
(k 8 15 0x131186a7cac8dce4658cb2bd49acc9c49e922beb333202a794e4ad2747ccb6196541ccb99879c3c6da5707257013ddce3dd0d1614dd5e73a3f0f0f357a3f0776d1c98aa2435c243d315471229ca98ba451b677e56e25c539546fa44c57c1c99c04f71ee44cef3bb2a386a639e4fb91272bcb236cef22902ae9a6b220eed53c65a9d330ef83b0ecb2f256a98f7ab8779db3158476d4492ad6656c2a8dc495a6693d65ce4cd9630c4cdae4dd877125759a4c2c436e249d0f7693349de62cdef23116594b353949999656188dcccc32ba61bcc99a4ee78082ddb6c321b338393f1f5ee41ca91665961a54d45391274dd25db3b24e879134cc89d5c61c7c1952aaf778c34cc54a669d0734191647ccb99a544aab6561c293986e7152a3c7d3b0c34aabe7f05)
(br 153
(br 172
(k 7 10 0x48ca3d7c7510f35e073b2167790f9ea4f172628090f9d9079390b8990370a744ee0642e2e206e741c80cbc83c5edeab08d3bc9b9890726e4e42c9d7092b40d07619071f68f20eab57d4c6b90f4088f41c879f681b18ab40cfb598a4bcc6bc0d53206a4a3c61aae161f49ec5c4f6e24ab853120f2744d3b61)
(k 8 13 0xaa8eb612ab39103b0e548b93b6194f4ed5e68555b0886dd454eb67246d532a6b6a92b0e5662ed2069da4a385072a67245d55b09171aea7a77950f36bdb69245d3b2c30f3ee63650d7b695d30e7a24640dc240d873db096140d531ce779615acb7d4e0665c2cbda168790b81c5c40ede3eea73b9889bc0c950baa94345850db68efc291470a629dbb49dc96723ec79a6c2dd074dcec46e76af10d918ef8b8f39d89bc0d073ce16d721a4d9175b947779a648d4b85b0e93712aa30cef1ce8baac8b8e73bcafb596dabd4c39cefb89554a97154cde6261440d31b2a5498aa4c293176dc67305))
(br 72
(br 134
(k 6 11 0x384ed2c6768e11e77d15eed2c9171eeed2088b2e9f4578de2b8212e8a28d0a2654ba35cc324a9caa289dc4e13e8d4596c24967245e923cc5d42c9d95eeda8994b0aa2be923555c24e6e295)
(br 64
(k 8 16 0x5d1f72711b6b89b3cd071df0b61dc473a2f650fbca8a71f66289b0ae544d8474dc73bdcca8d22e3e97485a064be4a75b89810fa51d53738f33167771be8db39eca42d175948bd7473aaa5576855a3445a2f95176ed82cc48b8859d58622f9598a26234cacc60a1ce82cc6ca4b432abb3176d8485a76899951d446a16ab2ba3ea76de1de858e77d9ef31206c32bb1320e7bc9ea61ce7d20691c95551f73dbe8beb0c34c9d1322e9ee547db0d643285d206c3ca8c34b4fa42eba40e4b19)
(br 74
(k 7 10 0xc3b2d449da2f5527685d242ecb48da0a22f6529e8cdf481a63052c881a3c16a931b2884b4c440d866f45cbebecca2926256465be86f406ca82d743789648cb223ca240ca8946fa0628f0ae513a839c6cba7d)
(k 8 15 0xe11f4386a28caaca99568c95a36cfa8f274075c29d861bbc819dc8b3e8e13164a0fae11c289d5481cf6c22473d1575325e3e90b92a3c3e9da9dac87d04a0a974569de2a2ef3e8b43bd250efced45313edf41df9d619f64adda3847d9c897d449dd664a2bd179e9251b70b98994989ae4c50585a74b37104ec16c28c82aa3c559f489a029dac840c5aad0aa9d0fb25861c0cde20751769948190b77a2e7d2c873a74169daad234819177d84b36ee21dd9221731545da650ed743a8ca3bd6f2635322e779b71b2468bcdc579de655259899442e2e9d24695d86e248d0b0ba4edbc9892742ce649d0b4793b5327e95a5a93d86b236cf314f2328677c5ecb49))))
(br 81
(k 8 14 0x10e4526223c8a42e1a651161db593283bcaa5956a246b8ca0a931dc8db35c47bbc73acc8b2292535d52604ed23693db5590c331a488b1da85a476d1aee186a34709314b62627e4e378871c51626df648d0b2773192a745c692496b208a9b234928fb4d98665988872346b9594d994aa8114e458c33870a6c481c96e2384c311eac870c0f32591863864685dc48a35c47a16c3a486bcc436d8655409d43b9b64088dc0c80b6ca9738772069d46c96c3498a0495a5a3be4e36d5f537984592640bcc2de5654bb454b9c839016b90d43d5edb9d8e11c27393f4ade677d3c73c9477bec73bb64611f0332c8cb9c6da4e167d)
(br 171
(br 135
(k 6 10 0x40d135246d8db898db70892d6495b86fa9d1558b959a79f615f171f7715251e51cd749d1340d8489a4a9d92593d4c3ea76524d225f612775170c3497a1737)
(br 63
(k 7 11 0x3dc8b9f73122ec310b778ef9f9b7131363dd2726313b0a047da1624f17216efb78fb4150bb0a3cb09ae36d3f898f742dc2524ef5864e9d216a392f6d9de3ee2e48d71a4c6c7792b85cdc6b93f545c289a4f0d)
(k 8 16 0xbb22ef71ee7790397cc47396e438ef4d83bbbcfb131032287d0e683914458c6e21f49d4dd522dd2a56531ae8a7d461ae10f3438f34d90b41dc32725e9193b574fa4dd1b5390392b5c6ba3e5993b4bdb619dde11e9746e2ec31de6d8891e67d55a369b94f29d1786abc5b8f73be62414799f4918ef85c944aa9dae3b48b11ea714f1713e4e92af71af05232104dba8c2c8ca070d708e11def725f011df0522efb57845aac6da93371b68bc6c77a1681618b327caf35c76bdc6dc7c95a6230e5eef8996c5b470914235c2a90aa951c30da88ed20ab2d552d4f6c21368b9c365226ed22e54c1662a489b384859ee4c60644d5644ce14edbc9da622a5c225e9761d4c35e06a8a7b7d27e9ea6296d86b249)))
(br 135
(k 8 12 0x12f928933be2ed70aaa497149cd21b6a90658ba554998a6c2289b32d16254cb8bb84b899da88e19c8b5a6d13b794f26317b08e74ed131df27a99f4709de35e7e3ecef1366bc0c4dd26de42c4957713276af49ea649c53d1a3b4faa925e98dc48ba169524749b0a3cac95914934c9d130f74e90bb0cc5365bc8f26253d85ae13bbea74a4d4c9689b98d84fa81117388ca3cd1a11aa3d45c217549348a7d847998176ae3514e5493ec3453e1645d059da4e1f6264ec931970557903206cb12ebb22e4ea4dc337)
(k 8 13 0xa4c2c2dde67d2069ba37170fa54a9c9da2f2525e7389f8b91722e0a27b0339c95a4c95cee1658481d461a615712075d255eee125e8b876cbc81c5e6245cf316ef79da6c4ece712f17a78e79790b9f840c0ddec31ae778f7c58ef6d8e73bd0662c4c47e1a3edce3dd07769013dcef1c30d978fb828f71c2e71af49858a7b5d271dec39189b5248db846da6e4c636af32a5269e70ab2c3293278b90d495171ee4e63e3dd2696b846ba2f312924390565c9c3be923ee5a4991773b0c73a3f13bd87095e5926239cfaa90ca3ed7442e6349095b28fb496e24c6ba53e931b12646d8689a04a4a2e41ede41cfb42ec23dcef8da3c5b9de3bdae45d5e89cdc34939329614e5493ec371a7f)))))))
(br 130
(br 74
(br 152
(k 8 13 0x1ce8b0c363c5cfb4cc598794dadc4587950d8631df639c9b99a8c4d90ea9186548f228c5ba6d02a70621fc93388932dcf2af0ea595ad6485dac818d642ab855215e42d646bb248ba66e1388a745c1dceb59488f30f329cccea96f171224dbec49ca63b95a2dd36a740ec45b9262dc932344ed3d1643c9b2dc6395e6f15370a2e6626df639c932dd4e0ed4312b2ca4d862a77d16e54d265393b552a64ed945bd862e291ae5795a4ad175b8c32dc5d0e75196e539d4aa9172a6ca8dc4849abc49a8c89a2eb71365b926a7708930e64da8c73a9d0261)
(br 162
(k 7 14 0x31c5babc288e747eb2a1a162565124e95d6477d0d760ef57d0c77dbc578e759448db34cb38088cb6c73cad26c31714fc95d6539619274d8514889f2dd5efb10e498492e8b7288db649710b3591f65d152639446bb240a145222dca9146c357495d3dc28b127778d730caf9f8c327d8ea71c2649432449b2bf725c6021dee15c67230c49e5689dac61c1ce6ce45bd0eb333)
(k 8 12 0x624c924445d2f14727206abc8dc236cc348d84b0b321ce99b1c9d0c9994cdc2bc95311f2716ba9ccf621bcaf13a8b2a6aeb0c93a9e3359342b8b025c4618a6a114fb893f64e04aa0cb3716e53984919649ba9f6518e857084ea142aa8430e7e31e771f27f23ac92f47c23ca285284b29c23ed935d06f288c3648a52351153b899218aaf0df4f27641d26c31665489d51a2c9ba9ccea0e6649daaccdc21867db1c9d2cb232cb3304524d8e4ea4611667cdac8439452339)))
(br 64
(br 172
(k 8 15 0x5c45caa42cd4512f537093b24d722cc79ae395488db40d365dce712eb91569126cdf3313d4c6e247d27cc93b4c55218e2a4b3398832ccbee118e5b9e6b92da41f2a9126e664cd851cea9a7a2c81a3e7396155c5972b7520673e6571126a9988e7385715e4b29ce45aac5c8f89f2dd7241cb74d898f0449e5522fb27623269b8481a6e6640c81b5e3e3864e40c73c3cc71e7331a673c5cfb20673e648b9a526c8b712a662a72be8f8e140e565be4e49d138c873a3e8b29c739166526653a168b5d)
(br 176
(k 7 10 0x44d2f48d2727e9be04b1b0a55ebab90aa4ad13b89274beba912ae7390355e2e2dee776849a449b7d99543c70b9f3229cfb2aea5e54c5abe629148b98d44dce696ca3bd5fabbb6e3312628b92629dce4c55dabcf424771ab8853ec95dc6ca44c539f7314ad2f49dcf45)
(k 8 13 0x1ae8b20663a9c555b59913bd6933169332ae046ba447793626d4f378d7382aeb84914592331d4f4513364499ee476df6da16754efeabe056da28b7ccc49c5cb7bb44dbec99a8a3bcfbab933bae04b793355ea642cfba2ec6ca5f4a3db462c8a76d545f553b694f1df53b2e049fa9e1ce97d57163b4b29cf4fbe89fd9499b376d556a7b1d687d849d7f03450e776a667d91fb5db4b5dd449a5e4cc8773d57325b4d8d94b28149da2ee2aca40ce7cc93b55c4ed972355136ad5489326c4d9bca7ad68b1ae4dc5cfb0ba2ad0aa72ae3796b459534cd4e39cef54e9e26df65bc87d3d5355e2f952d6aba2624c8d4890b439574dbb4859a68990344d0e6b95722e934d916e331)))
(br 84
(k 8 12 0x51428937b2937428ed2a88dd942c903539168570876c4caaae247d3fc4abc6db868b5108d288b2a34499564684532a740e4a7bc92b53dda5e48a85709b95c43290ae1a2ce41374528c64899337098a56899abcba2ca3f974e22724528a45dc36515e3853bb9328b908a2773313b27aaa33b91c25cd951a3b4558dba2abc4f9363b55f1318e898e731e4e87143aa90ba297d55672e10ab2291ab942d641953a24d0a0c4b89944da74b89e43cd2626d3e1ad5685228ab2e279126852e8af38432865578655cd951b31)
(br 174
(k 8 13 0x13b4cd6d24434ae33d1926daf24cee3452862ef179b86dd4e4e385132465e4bd2722ee1186319e873d1c57cbe8b610a264865449614893a604c99ec643488d2158e24e69214a1b791fa992b1b6855c89d214b22ad5310ab91889117e73a145cb5245a7483ccc6396b1cf7f95a2655ece2be872713e4592236c76ae5134e84fc9d0b1fa28ab3149123e958c7be8ca85256738e793a74a988a8d8cd644692fbd8fe284c96391b27d3723e97dec9b9fc51d1a1047142942c7228a71ae9d1c28909328a44b351)
(br 184
(k 8 14 0x26e9d14e912bcacb0c629c2b089dc28a4a7de4a3a9e3bea634c5231dda30c2a8ab2ee5429e6eed488711a414b5c914e86934d5b311de1fc9134d0b6189d2970b34cef6b90347c2922e538a799a75c33d15e988b76b81d1d4713628529e4ceb29170d54579c23bd4e3bc51568c3508ab29c77d7c24e630b10a32b852230c57995121a485a4438b853b4510f123a7a26e1b08b0cacb5cceb21f71f29e70cdca786361cbea25858514f46e046394231e6653d23bed66720d39fa5630dde851565646577a2470a569da2873126c723cab15629c7520a745993626d3a16e8f3c82d26c6538a3662451224995a2453a085b0e6e3be5f5113db5d644f94f1754e1565d488d734d5a35d3b31ca97730c4ce26215875913791d44619c242d2331768e11de27dc26ba9c778654f9035394551a246ba748a59)
(k 8 12 0x95a248d23e0c2e14e92f449274bd435126646aa225f571479590f97b8581b08a7cfd4b2a663c9cd0cceb35513a1a7022328b1b6a3a35c21c48ba24a11ae9d18e61cceb2274b28752892f70e844e94215e8d99d6573390ca30c70986ab05d559174990343a9c29e8a29cfe63a7d0a05f989a4479448f8c2751e55a464ef1c3512020caa32293976d65120d7228eb590d72cb91ac8b935e62694e8c08458c899916ab59091148b92248a30ce4564e1b289dc0d470a59))))))
(br 100
(br 139
(k 8 13 0x49d3b127c0cf45ba4e2873b28737ca86dcddc241cfb235224ed2715f7124f7d38493a467a20ee124a91aac843de4e42e7676937b893b3dc93bb5712a8d71ee4058f271373b18eed1af71c08d7274cac9caf9af7148d245243fb0cbeb5ebea18afac7711866bdf70214f032069570ce4859f6aaa9215e4d9c35d5d72a57c54ee7572a78d4b4ca8b7a4dd45babf55c48b9c0c43cfbbda6c8d973a994f9bc2c3ed5e85a1e54d1b7bd7c7dadee235a26e43552b6a9b524ed033d103708a754e165b8af43ebf7115e15c7f274ca2eb0315efb3dd0a4ad76fb311438193b36e0e7b89f2444693e5babc4494e9b7d85bb0c9b1f7011b7073dc9395e1d6027ba0e2ce176f478cb206c720685df53a3dd0b2073b166708c74dcc4a1abc4d96ec30bf7bc9ea631c7d9034d95f3115f3fa8685b0d5759)
(br 151
(k 7 12 0x24ee71aef31570715e2851a4da17032fa40d0bae903a8a725b49f2daaaa0481d7662186c7acbb46590379903859034e457cc44fd65da40caf2070761d3c819dab293d51481a8ac3b88c740cedacccc26caf81c944fa0640d072a7314094247c40c0c26e06c727d3a2cc40a1703206c73a9035687992c32dc3531367749d2aa7)
(br 133
(k 8 12 0x4f4a3a863de7654cab9e86dabe57cfbc8df47392630e77892766bdc68b211ae5c455b68892349d255c25bcab0ca41e435d16653a552224e9f95c9092a8308590d7cdba2d4440c9f4e9564cd27a98ed3de8b590db4e8f74795639e8a40d3b2e7450533d1f6a98ab54f5b65133a9d650239cf713a4ee6f0314f7ba6f531ce81cfca9a8b2b36ee22dee71ee9ba4ccb1cf031ae9bceeba3ecf724c4fc0d2b3128ac49333cee2ac8a723ca7afc59b5cc4c9d2241d311f7274d881b5d8749)
(br 145
(k 6 10 0x1165254ef31ce538c329ee2b2ab30124a5386b93e8d618a8a72a77089f1af0f4fd370311e1d457d8e7f2772724295add86286c314eacc9d2230d3b16f274dbec9caa2245f620459b5c9dc9d4ef7)
(br 163
(k 8 11 0xaf6247da8b590a230ea3712067d8fb489376b9d47d90146d0361d7c2cd3329e06e128a4b61a2cd0d20686b0e9e25b034354e7d85f96e87dc486d94409b75999bcc4f8a361959839ee1f77d2076f10351cdd4546dce102a71674546de640d072564da4efb4947dccdb73b186879ce40c9b3b8cb3dcfb4f857bdd0f59898aa2a194328663263554dc0c4491a0d3494d922fb3dd8e206c71eea2c84469274dd2502ed)
(k 8 14 0x4fd3920f3323ec312d7090d57d3c8790d57d1490a73131ee579032563f310e640933959666dc9c112af2b6c30ea4edb4988c746d8645d451a0cefb146af5b959255078c8b309144becf793861a345798657e4a54e670315e23c71a8936a189f93bec4fd1f5191f7dc1db62bf3712b4f13a8b1cf3313a4dcea4aa9c578a349a9e4e6664e54f0714f53bddc236c9596626d4e81242242a736ea629d2b40cdbb7a74b2aaa5b67226e930d21e7d90f2cd4e47d8643667451ce61a6653c6de62ec7bafc869367721a8b2e286a56224a1a4493a6df62354326e0641e36c71ee31c9b98883a6e92811f62068d9b89b87acddb3b))))))
(br 118
(br 172
(br 164
(k 7 14 0x30d3149c1f72b13b2d4fd335c8fb988f393c5c5b9b6928f3999339889b2e64e41cab61c2c2dd5f5548b96f331f7314951f1f72d5c8db31e4e4cd075791f2c283a3c46a3eb9206c761d1c266b931f1624f755b6de21e5dae45babcc3a992b49e8b3b)
(br 174
(k 7 11 0x4cd7318e9fa67431e685a764ecf338581c29073ec9ddcf532b2771f2862e4c7277a92bebee16565bc9131e5f511e6188b241d1244d074e90341d0b2d0b2072313890b3490b1a49d488312ac4f9150a42c95a761d4695342d5b31)
(k 8 13 0x2e53b4cc7db33473022e94241cdb217670ba42f0753451de4ec9dd945ca844ea165628a8528aa197d44a293b9393f5165e23667551561fc8f10ec71e685d150a494a72aaaf448aaa24a8a155a42c9349c49c4d3a6649d2175314742db64ecc318631217b9e090770d14274ab9589d31e5e9284e9872b496cb5113a2774355c29641a9652064d1551a47c8d3e8969f48184d8fa3497a8a514aa31c8da3a15c210aab2068d28ea79f55e4b49fa8b2f2ae81a3f478989d18e7b23e2eadca38e785a1c85a364e24c739f45d2568d24aaa9543dc965990747d2bcf9ac6da2e3dcc795dcc469ee859cf4712746ab676a9157a390b51dc2615455567651cc761843e8a95d1c63cee4a18f6d2a695d163e51c57a7661d1457a7679a2f559989d0854d9c4afa169129e5f4754295a4e964958e24e97d429166371)))
(br 164
(k 8 14 0xa345c46cec8598f2321b4708b88479c8f422dcc73490b3cc59a350257d230c7348bb31f134793869151c48a1b2c8cc4d4e8a3cd0314f7d94381d1c5b91749c2e622b48d16e31d1a3dd331266db1c421f463a3413a11b631d1a691b6858b346a0676b910e839339ba4e436a63ed0b1df4f49e4640d0b41c8fa173132a4dcc7348d3235025b531b8d3c7dc9e8e41c739f683b1c85ade76c311a40869a293331d076185ce8436e1e4858e69087c3553ca90d1e70251eda4ce8b7117e515ee43d8e819d89f1723d13a2851b5510b34ab64e0c78ba76859a44edf6859174edee8111a45d037198a6c968fb988f3939454c52726693c5ea625a99d3c4d9ef3121f27a386521ab68f33e88d5ce844d96e1946dae51a6915f2de1aa2dc676af)
(br 152
(br 184
(k 7 11 0x11f53cbf206739f618e95bec779ce57c0cfa5f8e715643c0edf4726e5f9531665fd950a499960fa568672150223ca73a8b32051a9173c2c7b8855389fa9e53c2c31def5f4887dbbc245f75f2dd5e244af57c81aaf3920657d1d334dc5c7097d34c9b2ddf626c49922c7205ee799172fc8da2e173b)
(k 8 12 0x851c22b6daaa885a2e244ea16692a6195224e84d9c3951e6a390370df6a223e5fa175320656cbc70ceeda28eaf51485db442e8e26d0a4e85528e799a5239518dc48f740cd37db0c8451cee27cc7569035f9474d8b9df4a9a8f81a2851a67471de73c2c6390b4ed864dbec4fcae1c2654196351ebef72663df6247c77c2d47c0eb6ca51d89207b118e73e66aa57d471533dece39d176522f9527ea594b73df465607991cea2ada1cf47ca97b296a3b9efb21b0a04469723cd3e634f35690b2072f4ed761f67bc5d2f1f73bd6857c5d5f2173bbe89f1c48db28ad13e9d1265b9549ddb4488491a8f332a428d2062bcb98ba1631d7d9d8e77242d031ee7113629cd222a14cc84d0e9a990a35c21f7174bd3b1ee3de5e46e17ad22e45d26245ce554f39ddf4b18b97b8e785d95035d))
(br 156
(k 8 13 0x99a147d10e9b9074692b41d3a3cec648d2fb6aa4bbadb2126e8b96d24b77a3981a9dc4b8a425c60e28e83dc52120e8fc36c6c313e4691b50c8d9f75f57972302af2e499bcea66045bada709073ed87712377da3879d54aaeb486df65f4f09b2678134991dc8c89a4c0ee6fa494cfae661dd430d2243d3b55d088693b755b4baa865cedb7d909652be9108a4961b8120ee11f62bcc386db6e211af72fb071269b11a5f4faaf0baaca8dd090770ae5533b3722a4a1c86fa30d1b21b532568fceee345)
(br 168
(br 184
(k 7 9 0xe730ce128f4b2429192370a9f3f25653d139197732cb9c4ca7abc63adec3a3cdcb592ba9885c94aa9872b25737a38f791d14b990f3deb63376fa784e891cedd66e436463dce729e3866ec78d88d54cab987652d67b16e63dfe573b)
(br 196
(k 6 10 0x4bd234b491a5b812164fe461df2b48c73cde8e1e6a95765f1312f9b87bcdca1d1dc24dd87632869b9134347999743a3c9c2e98510a4e947c2ea5552441215e2c95a851c8afa444345)
(k 8 13 0x23485276555143a8d4e16ca2e4a9d69144293b48863db75a20691bec8443d224ef5a4ac48ae6cb0d0c74351a3288d5f50d2e42db6857b2a852a863a6f210ca0ed7442c35220f44890b213325796495a6f0d3e8c3604c093a5509ace85519485c86ba49e1a9115e49e1a2ad527d10e8485a464b56d2075d97921256aa8f7b9e14c2adaaaaa46390b5d9d93f0c39088d54885aecec87a4e9b93b95d4c2c91a29d2b9093b54c8c1972b60495f27224ad37ceb3347be863a8f2b0c79d99d257a95548a0ca8520e7d2ce14a2a6e97e6440c773e92b4bd1a66497a57a942aa44ad0a46d76ca44d2b0c795c1ca7cbc3de763de4631e5f432f23cd2b4293bb292bc0cff5a31c9b9034b68fa929e839648194f4deaf2111a42d772ae1)))
(br 176
(k 7 12 0x14b1ce5b8e748d1ca3d4c999ce2dec6c322648d864dd2fcad3cb29722e6be3cccb1df5739c2be1f8921a878e154d965e3dcb8b0c7bb84b9918e13bcc9a1e5be2486903650c3998e7958af9bdc68f4515f899c28baa6196e11c3479b857d9517303539994f29e89aa4aba2661c3432dc371918ef2664deaec4acae11c29115fa795789ae47396f4597d548b91322691f05023ccef2e47d548c4cbebb2d)
(k 8 12 0x55ca7c8c49de75321eabac73b2c65ce8e19485af8a5ceef242f33852c652d5791a5e42ce1a995758d2f25747276ada875fc88851f7337d1579195797897dcebe4bc79db479df6a65cc95a6f7da3e2495aa655ce72bcc3a39531eee1136af30e7771171a3810e449be2443863a6caf9dea4d24dccb4ec930be9b92fb391631e76853122fe564bd3e4ad4b41a35c217679cec79879a174252f132fb68e7226ad10d268d28d0694e92b4685434afa468c740a148991357995224bca1a5ebcdf495aa64ae8f8912b9ddc68b5d)))))))
(br 131
(k 8 12 0x48453c7cb5cad27342b58ef4aeb3332ae243334dd2b739371472b49c2cb294e4ac9ba56e742d864e69e2bd551df454e42adcf5999d1c53e0626cab9988195e891d5863bc63c0c81c7caf156e753cbc9e95e53eaa26f55b09214cd57137810c349ddc4da374f9c91f1b6a5ce42be6755acc5c9e98e2a4a714e28c93868a72bee229d2ac32564892f5c58f5d25f4fa892b4cc6197251d578b2bb7d24e9e8c34ceab531b695d16b230ca72365b97d53a5432a36bea8b7126653aa6733b)
(br 123
(k 8 12 0x594e724c959cf4718e90a6e8dcec8191e69cbc4289324295b9e8e39c93918b2cac699865e5f428c8ac728a9b98e314af95a7e9f11a42aa6772523e4fd032068524e1640c81a04b7978aca0440b9c8cd5c9fc7c8fa6e93496462628125490b1c2fb4f98a5e91c0ca7a4b3f9da9c9ba1640ce7979379d93b2fabacc48592b9da5f5125613b3154d669e156c718e8110aa99290324c95d4c90d1cab9cf2f1b3be89398895596a2acceeba7d23e102bf14f034191f14e5bceda613b2b263031dc4893eaf5990331cab9dc8dabc8dced361364ad668dce4928c795d64a98819ed8446d0fb38b32bcc62cd2e3ecc52717)
(br 129
(br 139
(k 7 12 0xab8dba3dcc59aa631e8f612ae204b3c588f31c59a76ea2cd8a57d3c21d3a2054e59c8f49a6ca79471665fd274f989474b4658f755b08c0dcc58d53612974f9ccdcb8a7251d39acc7c3a93e18e8126e9f4e94f27d26263215c89d27c8909dbe9212e8ea81538a7c855e24c4ea7c314b5533d18e262b0a6fb71034f538b2ce497d553d548c71b68da4d5e31c48abc9da7d6743)
(br 153
(k 7 11 0x53d532575d4f4bcc64c0a77392aa97a7b6121651d2fae8a3cc6c39528ea9a6e4852faa849d867a15249d1d534ee6213b4729f2f4ed539cdc49d92faa96f2e224d5239d2b4754d3b9893b4be73651ce4f54715f2f14f3b638a325f79216b31ce97a7497b1ec239ca75590b4ed724bd5b0fa46986ef47ea759)
(k 8 12 0x4c5371e62cd2b73d1c5995e2cdce2cc8f63cec7398e24d1b23156598c757cbc5188f26d7613e63aacb6a8c31e5e9dabd122e42452a4bacc9ba4648dde257236388f11f4773a8cea23c28dae57cec3b88d599372342d26c31ae5c86ba1c6ba055235c90b9d4625eef0be47b9d561769128e11f3b639377794773a8d861473b0aba3b1c97bbc4848f5593151b9eba7d23e21f312869ecae1628cae93f5714655b9c478811ded70f9d84eb9e468b27a14f87cc5378592d0a398a6f0b156484a39bb9e8e1028f9573f122244d729ea331d0254cf45196f7398e8fcde4651c2b8abc598a57d3c488eeb31029e8819bb9e5e434b9233371194f5024f85d55b9c989ce35d264fc3c27e9e27e1e26caba39194c66ec715640cbe76a7)))
(k 8 13 0xb739c28ea628e8e9db0c8f8a39da2ca7a2e26696a8c9b9194f23e51e9e254a9998cb50e2e9d29e4c52db092da98a74ee8a8125e24e2e99a9eb979c3c5865a14f1910aabd865e8b92326755574c88c0d96da65499d968a666bb192fea9b1245d4fb2893a29334bc97a668daad8447d3f9d90fa992d2574f30e8f5179c345595345c90cfc55cadce13f315149fd6453d450a39c93a9c53a7e761cf214ac98c5d2625c9d27a98873a9a9c9eaa499a4a1f69ea31468712e8d28a92a6e9f24aac94fa3aac51487539564dc87a673126e98d46ca484c313f51aba15df0b))))))))))),
    (br 84
(br 76
(br 117
(br 91
(k 6 8 0x771f4959673b11e42c9f474ef4911e43905524eebf0ee49b1c9aa564d480a6f2b82905918e14ae3a3ccf74ae2ecb)
(k 8 15 0x1dd0f20e15f4721e1fe5f5906653ca7a8a7735799254ce46163034d6164bc771ee850fa41d5e4ad0a435353bcec36e765a66a95c7dc21c285de5338e8e120eab0ca53d3a631c217557551623fa3e0abf21e9d90f53d6611f4947c8fa06bf17eb379849c1483cd5596d91740d1f5891f11f7ba0d0112e77c7556c5122388f718491b089da3af7989474aea251d1d27d2b43447e6a97c04978f79dc1c4ed3a51ca7cbd234eea3037091d2aa98831a8b842153a9f12620e624de02ab8289f2b498c144e9270726697a6b016db1c29e6a263177d89d8191f48c9acbc3d93f03709434eca9a56f72067bcbca3a6b1f1ef272c215f314e90f47a1b17798aaa92b125f0121e978d58bcc44be061f462a4d460acb))
(br 129
(br 137
(k 6 10 0x2bc99898b86761fc9da744ea8f5913ad5978ab27c3fb6e6a26c27e629d2a29382b1c3997120f356d8a9d65ce1f60ac509f43c92b565e47e0acb)
(k 8 13 0x266ed0e2cb26a7d1ceb09624d6a35926a769378286f34d6651d35659593b5354157f450196d9a629c3eac486a37514057e1c43094f51638ac8ed416a2c70e243d6280afd5f3b1554dc2fcd4b892faa91fa3a1e5ae575909b2f947b392f27d2b25747a894787d3c9792fb592f275da18e9e276674527a9589f51d2bac90f51ea33b6385f13b510fe4ea6ec725e50d2ba889daaa5b0f266a7c7caaa7b1765b8413af32564fc159654d174144ed65355f91763873c141fd5639d1f591e7351b649b1c31cdbac86582a6ac508f79a16cb489471cf6514e2158a798e7859176dd645f99624d8f051e7354d85796b978af8ba3ecb13663d5b4eed64bd3b27e9e4050f26e2e45d3b99b1dc331))
(br 123
(br 112
(k 7 11 0x9b2bc1dcda1cc8d4894669acc918658d88514645d4c51cdc51c6d024ac929473f559352bc85cfd1ebf1a64797eb72868f9479d84ee6eab2d6b39593d2e29dd4495d66461672b26aa3aac43a6e2644c9334e92acc9b0fa4aa8e36c7)
(br 152
(k 7 11 0x7f2dd2f22e7d8b397b9c4893a45d5619717b0bcc33cc548a2623cab4dc2c24d222bc91cea923cd171e72fb292b45c48d242c9232dacac45899e32d566396e2445bb1ccb7d8c728ce742c65956f32de9e42cf353c74237174bd9e1fc9128de6122cb24e17351962ac42b2d221f6c743837b2d5e1947128e852b536d5)
(k 8 13 0x4b5351da9aa4476a6a7d17e658f339e567dd64388e732d225650f18e65a44ada886d28c65a45628094940479a44489f431ea2245635957cec9d8419a88118e578cb314e3511ce57ac496d86b2404659ceb13e8e7136af28e9ab1cc526a2c52585b2d231305a2fcfa2fccb3f959518e72fc859e6cb48c9c1e6498d5b58659a8fb91d24a58ab9aa5f5948839d8b491aa5bd650219f794b53d0fa4b8ab798c77387f5bd260212a871269b19e65abc2150e31d36314fa8129e7993728dce31d6f012d689947bb8e64d6fa44ce715ed52f873b1cbf0cacb1cec5b3949878bf3151691b08d526a49d843551b318d5b5885a444a9fd0f4796b9fd249aae2194cbb0d65631d)))
(br 99
(k 8 13 0x4cc89937232564e8db9e92b4d6b244c73a2677d1c576275524eb5a5f0fa889d9cf170db4993b36d3b0f15e2be67131a6ef98c1444ce20cb1d18b13488e71354ae769b0c5438db4887f4dc9c82a6b13a884d90e63d0239c67cb50f48c7417dce5bc9c8ec4ec244c4f923170dea396f1d2773520a899438b9439a9fca720a9d98bec89896c4c65c3e5e2a2e7556464c62e113b287f42d45491336d93389949275f731828cb27f230fe5559e5bbec7dc4e3a4745bc5c6991f4dc9bcbdb7139ac045450f80889d1ddf0d1a69589f1272b9d8db46c9dc9d224acfb57869aac70c6e3a1b73b1264513e5b25a714d9571b72d2d233ce1a8cee2707)
(k 8 15 0x3ec7d89fbcccb4514e59cdc9d20e89c34d51479f92f51e8a495174ee1a4fd1727e7f29d1e1c30d2e73f263174e8e18089d829f6cb1016d892a669dc341edda584fe8f2766da75e6bf16e6290a658ef14efb41c7da0e4171a6d20283ccc9b89dac8f322e82b55379893723e3b0f1f61dd62414e22caf347602414b71e73598d155e2dcbf46c4ec5d132869f92b45d2380c3c1961e89c1453c2c5b97f07708bf3148edec5f94ebd8b72ff1a6d1aa2bc6aac3594c64e899c2384d5204a4a3e3b0f1732fd5e2feca414fb406761031d203274c693450ee408aea34392d0671ce1e1630f19705988b73890533e02af0bf9d899ade3e4065a27596e117e658cf3ec80c1d0b5b94519efb9d8679cc8f14e8187c7477901276775b91f62997133e90f1f683abc3ed0f9d8cf2630fa48fb96b143ba1eb30854091ebf08f87b2d36d3)))))
(br 88
(br 129
(k 8 15 0xd72761d66fa78f745a6626e4a4d5f64bc8b06f579174f3ec9dc95a61c32326f0b1ce7d1ce91a7626b7585ccc5fe17256b88f11e57ccd256daec7391e29e8a14ee70e269abe7639c57a4426dce4153757d252d988af45c578f38ba3dd634cdb29e7db9c9aaa30589b144da6a3b65e82a2e36c2eddb2f267354168a2372528a85ccc479358da6f176b8a9ce4409daa714940a0a8dd3d251ef1728b3329eaca2e51666d70db48a1e4e525a299f99abe76276a9a5ee71366bc2c4da6b05081738e7a7a9cc7a0a293656d896d4d61ac88b4ee6b172a6b292dacc94a9aca9d9654eeb3339890b1bca72164e9173375afc9994ea986bb6e6a4cd2511e53b8479bae461c2a74cc98c965e24a9aa66d713a29f3aa4cc6164bc97a7cbf136a78290f27c579234f15e4889d46d37311aa9f8ac924b4d9c85c3d2547b5c27d164ebae2ecb)
(br 117
(k 7 11 0x1172ccbb1a65dd944597645d8b570955b8ef6297749085b5d6e5d98a2fca73cc5f94f0117e5b94f0b16efb2dcec839aa45dae36d764bd4f1e69dccd7e26b05474f312279c5d8aaf03ec1533958b73ec5ba6f059aa1a14f87c1491a4ef3a490f20c9f3cd0d3ec47bde2ecb1aa8b8fb45d9618c8f5f8fb36d771f)
(br 123
(k 8 16 0xded72463ee3a3ee62cf314559e6bf12f48cd75d93523afb29e8b49517678b3628915fcb43e9e633d0e51cf32575919f3598891bb5ae1dabb93d2447906378fa43d1635d2f928952a691d5c4a9b489a450f678ab6286d35c915fcec3e9574edf64bd3b1471349e9e2369b8b91323c7d906bb2ddaa14f31117276286d53c368fe93a6c237314ee2e42e9e915fb9c45d7e156bf3b8bf73c7c419ae4d4ef629531e73b4ac8bc6d7e54cf323b491f73545d9e5babc3ed362051e24525418951b46f217256b8875b86f21b0f28da693089bce8e44c93a56f39d8a7c4c9b0714594ed59a94f29c86c965e35c92a6c92a6249df626b3b53a44a495d2ae6a7d8586d2749d86d9886d93a6c4c61659a462e42d491569d9f446e6a42d27a4bec9ba368b2929fa9c3886f24c7d26e1659c5e3acb)
(br 93
(br 125
(k 6 11 0x4fd3511f9f91f2de6b1319e8f891a389b8289b44e161dcaba6caf9acc47793151c9696e46d5f370fb1f2af079a881244679f49ba569226caf95c7457e7e246926999727)
(br 146
(k 5 8 0x48c709b69894993843c7ca2a5eaf2b33b868cb13a22994a9a1a5b2ae26f31269d9970b)
(k 8 16 0xe73bc40893d144edae714e8591c4e1474910aa48a3b9d083579597390d13986d6677b927f2d1352be8a49eb28ed24da24c91136812e90d2925510d6bd643ba444ee171d4abb469a5a434f35788742c9b9ded32fcee2449b21b3b233277393543c69a7e39e6aa8a93051276d9655467ea4bcc82a16efae93b44d0f0d785bb49799e54d3b9f90f49e92f315eef1a6579cf07a79f4838ef41c812e89b4752a4e8db3e87715ee7768812744da6295106559f6ba39c28bccef41e9e8b20e3cce7248e712673c1cbe27483b5ce11cd6e3ccdb0c7079d8419226d1265d0ee951ae579c29d7690d2748ea2673c048789d73c1424e16ef3790b41c6790b41dce39d963320a85840b9e0e5f13a8991247adc829a63cce14e9595267e4365b0f10b41e8a39ea641d498d94986cecfa0e2779025d19e4da549d17e659f51733)))
(br 135
(k 7 13 0xbf10e9b35d1321b2d23a6b8ed4ad1935e761031d35e927722e4ae0a276027db2ca9a264943bcfdc26bc7c3856e3851d318e1aaa4cb5905959059d88bb148687b276b6a59594fe76bf27ecf798cf3162609d0e7455fbcc45c05b649444e8e9dc345468f3f5244ea1b1722f011e667c15962753723df6af)
(k 8 15 0xd726c799ae89ced1f1e6cb21a3cd016b90d4d9013ee3a8984dd5e4dbec3ecdb8bc049d94f0b20b13b496c8e9379690ba48cb3cc7dcec8ecb48e9af49b590740457d24c64155926e9d8cb204c31daa9358990b44c89c7c89cb5492268e9139da3ea49dc931ae89b2ef6435731f6cb1f683cb4869aaaad271a6d19e2dcee8f92665a8c89a0e2fccf19e5f1e6b74946dced5e4350b13b076b90d41c41cfd134d8b74348e95e6327665dac62c4c16d6e2dd5e65cfcfb331367791f49c67c6e024fcef86876d2497a7f3b858af4cc5bd260e20aaf20b3b32e2745))))))
(br 142
(br 117
(k 8 12 0xa9dc42ed0f6113e9dcc42edaaab0a1293316aadc55926599962249db5ccb5b89daddf68b0285aaf713b49c1c83c158e2ccdb3cc98902ab629494eca4a76d71a649b1d6e24c47926b765c5c629052168d2028f926816d8af47c639665da04639669318e5d9edaa5e4918f6c732cb30f257aedc21ccc71e63caeccb4f88b9aaa11ae17a4c5f9dc8bb2d6ea72aa45e7a4f4a19cab245cb72ae6236d3b2ac6da76b7808ab7d927415e62dcbb4ee1733)
(br 99
(br 128
(k 7 14 0x5c439cdb3d1364acc55520e46d313ea2f4f22673ccc7ba9c9a92d47f5221f1e136395c69e8b94e47ca74cc99c5db645d3329dc24ccf72672d4fdce224a7a2e7d21d6e5d266a794534d492e95541cb8cf489cc48b05117708fb24db63ec6f45c6d95733738e121c7d9ee8b9f56e81)
(br 130
(k 6 10 0x13d29ca7ce49594f9c8932929fcdcb323687489592374940dc4ba93f4f6e223771a48ef2369fdc672a122e24ca76992b44cd3ba8db34e7e167333ec87a9d5f31)
(br 131
(k 6 9 0x13b2b73d5148bd5453e76abce4aaa2e55e7245d5927f49409792a73748dc455513ab917179b3a465a4dc91a4d848d8ab7d94e286ab8ba84aba9321)
(k 8 14 0x8726c2ae4624da68f89ba049dc86922ab61486562432b1471b15334e564dcad26b472062654e366f0d3d091b34dc2ac8b0b85027da78cb17f1b1a66d59b59cae2e246e12768da4c9da7d4ef7136438fa236e721e56abd1a21c3d90ed509f9b91727ef2598854397439caa2ad5e8d488b736c96a14770ab968737ba36e7408532ac3fb9c40b5410e53678a4a1c9b6a88710e5d0ce8d205cf615089c8b4c791743a36d531e5d19e6da34438876a869b3c59c5d1aa11429d8e734d1bc78f7ada06e209b67bdc1fd336d96eaf34c7393e26c59a1eae5c5395167663e92ed2c2509551cf75338b344c41ab4ef578ed39dee1dda68d1ce819088726c5590e9119e288cf1fdce6da343f92d46f1e36ce70ff4fada0662fb))))
(br 93
(br 118
(k 7 10 0x55d6455d249b8f79cb8454eaa52e6a3ec9f923079c889cd455caeb24dc3ea0693712569a90a3e8d72e495a143ea55421b67d256a4a1449954a49ced5408852cc3ba0f352372b20edb0af9aa56d548d846aaa64ecfb9b9133ccfba28f33ee724dc24dee11d4b458fb57d5c7b9f77339ec26e4558844392a510fa3da069321)
(br 153
(k 6 11 0xe14aca12168fcc454e6236cb7879571426da047b1c2932de16ef21e42e62a1bcc48936909023bd351372b485265b8e715f2b48556fb1ce3d926515135b8d739d5701)
(br 83
(k 7 12 0x859f7311e7211aa8db9c83b6c828fae123690873d2c22e936148485a0a7dcc5aa4d5211f5c241c83b9db6811053e896a1cd71f502b71b636dc24c5216a9ec438f326c6aa44ba242d5414da1e7670f770924cb4282e9cc3ba04fa9f)
(k 8 14 0x65bcc83b6c79c2c738ef7990f47db6811e6e127a9898a699970520e3cebe485319fa1ed519e2929123731227216a889cadc244ca32dd022633521f3f1ab49798f3385de3cce720602254515e63ce17710f767944a9d647ba422450f98b54779e6e11ae738d777a0e354d379a05162844790b10e844c450c1d9f710f355d649fa02798b777b8448dce1dcbf79a04fb4f1224783f9cce728a8dbcd2611ecf43873d1479a3d3e33d6e25450922389f480b155626f49172a11712ea45318288388ba4a564dd491272bb8a449a93627e5653e93316a84fb9c24a42ab10e79891b891f4ae62d516e96b4d02fb))))
(br 123
(br 83
(k 5 10 0x126d71c2d310e08b43a05ce2053ec5126b30ba39d1a42d3ebf1aacb1025c89da1daa5f996b7)
(k 8 14 0x11311a70857d26c2b92362ae565c8a169acc569aa585a6b71c255885b09614de42bf122438930e6ab5796e16761485da142b3013a927298dd51a0ef5250eb76a8b969873aacd51ce8162891122d51228d65bec6793e5596e2e47346902314cb6a870ae4509a6b32dc38a42bf768d758473b14b3126b732ed68b2c62e45ca4c55a16126918da56b367893102b9256b36987f4858a56ca5d8479ae44dc6c9fa965861651c818d87b95aad7e0fa54cb348aac479532dd5e4db54485568d65c5c399e68986a9daacb3c4fde6d719e49b4d723b5592b28b156244be6312b55d9cd7156d35989b09b6aa1c6a9ec90ab2ab0e6816291b2044593179a3442e623ce5655636ab5f93724c4890b28917b8953acaac26cf6484fb45d561ed5ed51227387d559e68d658a109a49b4c87887338d356b548fafc54cfa57b2d6f4f))
(k 8 15 0x2eb14bf17e79a0adb1e6b31ae62c4c4793782b2c51531234e6234ca5148f6598afb22e95a6a23f079c93941ca7b0a2765daa85d9e91f4beb23ed059c9c4b2ab22dc970ee7da4a06e241cf31aa55d6485a1e2360f491f679ce48bb848599e42d6665dc5420f340c3c6a8b3768b924d42292c52dd02fb14279996256f326e55bb6930b10fb98b7356922ae5b07b0862a4c1ccb97d8fbb9abc4f54f19f457dceccb14e49945769aa3b483a4d0349908a7ae435e9e9fc2c858cf24e6642cc5a79a52cca4aa70b53c143548d67881255262dd4efb20a24e92ef98847adccb266bf2cc5253d2e34522c144dd0729f45398bf27c93328db8d94f2b4c52fcb34794f41d335597436cb79b8cf8d8b74cd1e1f5568d20e23e3e3b9333594e499075f89f628fb59a0602d3)))))
(br 130
(br 152
(br 167
(k 7 11 0x2ad8a2ad970317e3f9174dd9624d8aeb0b8adc8121ee14e8af47c5cd259e2668bae4cb498b72e45cc2c5ca1cb35383133ca9d258ad30e71269f13aab8192b27dd634d17878d32adde13657b3cb8a75f6c7)
(br 83
(k 7 12 0x73c0ca4a7e4fe770f1e71f49c9aa069fc2ccda066589333c6796f973b8d340cc7568eb246324d92747e7b6b1222ed5a49d3639e7afb0bf81953698d5758eb40d8f171766a89bafd1f39c63b84d54099e34ccf1a663d945fd251a31ceb26d264f56f33)
(br 139
(k 6 10 0x1371362bce14e849c3d7255b4c1fcab5f997030b36a98a65bac498932ada6156912e449a6cce51d5908ae1126513543fa6e8d578311846da1ee12e2d523e42a04309028d4e8af4ee7ec7)
(br 153
(k 8 15 0x1551a66ad94b293a41404a3937aa863b3cb90fed5b29475b446aa75511a67d97a2512761a7a76478a3af5a2077b35b91b696908ebdd1d3bba87318e9b27691aa8cf3ac9b16e4dab463d5422d7691b2a044d9132446de4cbe57e1e5956e2fc4aabc62a4487a6cde26df6244af458c9d94afdad5708d579224d9bc9bbec9ba2f2a2a65fabceb26c8a1ecb70d322aac73a3e81091b2a34fb71093408fa31d2a1dcafdc53a274b8aa7d50a92b4ed53ce8ab24c9d9bc81a2c739f50a2ecd313a45abc5d58e40d5f7328e87a6c5dafecae1172488459d68119e6aa44ca2acba31d5a34cc74a8814e8e75b4fa2a6cf40c50d9f3f09373b1d0a51c9fa1fa72569fdbc9caaf53b296b19e8fdd467d0c65d5e9359)
(k 6 8 0xdb3ac499ded340c43a6e21d372890b6a86f216ef43d02bb15e2e59e6584d922cf0ce95a7e7f1aab88eb40a758e39c9f1ce9b9565d27e4fd22d51ce6796e45a0576fb)))))
(br 168
(k 8 15 0x10f32c2ddc21ecb793aec93b4c4fa060ca450ba9f2358e2dda631c9b8c734e6b4557a761deab7585dcd4ef4fe4efb26a9b92636c6aa6e7631c83cd5d64dc69a071f1a681cbc8fcd5c2144e109f708c421db6489c28519ea193a9c938d54889ddb47d9aa911f7425b4ebb89734ec9da271f14335ac9274d49aa2cb28d39d9f5c35d093b1cebb68c7488c7a290f0d5819de4de936d0d528a44678727dd095f2072f4d4818cf3ec4f91a7d63c4c63901315566abaee224ccf2dcb3206cb2fc3bd0363a9c77a2c34d036397e7d7090327b2349c758ad63cd6b34f12713789913a293593b3d762bca769891cdc9ba5eaf20e70cec4886251d0b276393b2bd7eed)
(br 128
(k 7 12 0x2a6e12875d0e7a99562bd8f6d1478996f34e9e24dd7710c79a869cd5024d4db7092b1b64cd8e8129e958b345b86d226ac734c99a6eeb0b79592f1a69f9a8a7b3e7eaf12f9994e45b86e3452a645d2fb4913b88a9ccc63de454e67697092f127dcda4a9dc68a31d235529e758c74aed33d08a2a74f15e4d7427d1c8bf16e55ccc8ba2c83a9c699d74f70ce41150f17e6393e817593b2e3452355f49)
(br 80
(k 7 12 0x99aec95a66c732c9993329d17638bacad9755103638cf5d8af3aee22aec3b1f433d172659754fc73a56af63cd42cd8e116cfa28bb31d722bccb9d8b732dd7491453857633cb76a9455653b1727095e33e3624c8d4eccc46e264989b4ed3c75a771719ea76394f3ac8798f5926a43dc34519e469f59739)
(br 72
(k 8 13 0x5ca0431d034531233c633522645a063ed8e29d33578bb28bb99a8e7234edaad643ac63d1502514bfb1eb3190af234639f4edac9b13b4a33918e1468a36c9b9d85143c3557759578db355d7490fb63887b3c9cbb4a497e5119e5db568a2ac6a91eaf0bf1b22dd60fa57926c70af99916bb316277117563845aee8a2eccf1d6bf9a8c72cc638c67a5d445aecaf206b323e57afeb224d3721caf18eb31d6bf0fa32aee72e1)
(br 112
(k 8 14 0xef41c63aa72f1de63c9cb7aa633d1650e9f2b23e95844e7722112439743092b3ca74dc9b495a54424ad4fb89071cf2baad148ba8e9592f4f95d5d8652ec4f8c75da74633d322d492b54c8f93d73aecaea7f7235265176539f49518cd431e2e50d3b93975107072cb4399943919432ef3328642bb44ee3f7925677a0f55a286f2ec5d95e8b2564fc5c8fa9c4f9761953a319e863b9c2ecfa32a7c3e9a6319ad644e99e32cc74987f2569ea74c223473a4c69936cf18e69a74de33c9d3e8819fc63965aca764fa7463a4e2e085b2b3a24d03aacac81a8b37177437693333d1721f4344d071773d4590748c83cdd4e196c734c639a72b20624d3f63964999a70f25669a7e9f39)
(k 6 10 0x5145d3eb1c43c85ac8c53e935898cf2ac6797437916d518e42d649a87dc8a7b39a2abc2093a3144ae8ad51064f91462ce8c742bac4ce8a5166a4cd35ac9194d45d9534d6daac8bf31e8a3ed25d681)))))))
(br 154
(br 64
(br 128
(k 7 11 0xc53dc4d93b6baec93a26c704da7cd35d89b5fbcc9d875b5de68badc629a626c3ce9e459f44dbed761f71363b3c63a060d4455d99324cda40c8b1173345cca31c8b1ee49a9d172e93345c6b822a858e4ed6e7d1769997e40d1763994738f3a28c72feda5dbc93b4ccba96e35d767d25e5d0d33e9038b89b998bb45996e239c5dd3d1722c5da9e62e1)
(br 86
(k 7 12 0x31c8bae463d647588b2e5f7312628d18e5c8c7488f73ee626d05231c821f641ac92148861989743ac82207611d7711f721a282d33eb21dce73cccf489915857229d0b176f340c7396efb988d4818823eeb23ece733d221e76112667c85721768b916f71770b40c5d96efb988542e533378f340d163cc918b89131df665)
(br 72
(k 7 10 0x76a5afb1aa29d8a234ab5fc0ca79ae39e6289832b3d6631c8b2cd8a1674f19e5591f175fbdc639c2eb1aa2a95d33cfa42ce73854e41d2d46e66355da39cf313fc7a4e5f0fa497d87da0ee71aa6bc0d1f24d16bb)
(k 8 14 0x103103b0ae5591ee83b84499f7311ee8190345eb213503b08cf2dc8bb1d4247ca19089339e626d14239d0318ea14868a40ca1ac8bb4845dd845dd65c22ed032fe625d25a739132e4b731d4250d0339c50dee83da431dee35e075970903989f4908f740e62c51f641cf340d723dd036b92b3cc9339d03898bb45cb7126f3758b95b43e9db4919e3ce266bd645ca2631e8a2e455ac8f328ad7a4e44678f39390b3ddae1f6cf3ce2761508eb35c759f4799ae75d146b9e6b9908840a33e9da45aec5db4e0e39e067b90b0f7638f7629665151b5dcec8ba0640ca3858c72cdf7314d8d32ec62aacf313e2d8bb3cceeb7758e733c3ed9e3551f2aa62bb1f673b1c79916b31e673a3eb78986746cb318e8f94ebb1aa418b3328baf71aaf309f63c1dc371))))
(br 70
(br 80
(k 6 8 0xcb2dcc718e7d8f76b8c741d039dabc33da639d8f271f6658cf2ada68183bbeccf0ad7db9d8f1321a1cdf641e7263a06b9)
(k 8 14 0x1f4ed0c2390c22dcc73e97231d23890fa33e0231ccf48dc475879ae64217f0348a024c5011c92131c63cc457c0467a47121f4758fb0119e6a8eb80cc47b8a71aeed63a46e22fc7d9dac71167d98f310fe42dd6638674890398ae4a23ed1340c6d8c79894476863b6ced818c77ba46b24d216104adb68c715f033e9a91963b58e7d072b99085cbec65bac6397f0318e19e76946728c90740cf7ace44818c7c48c728c8418f0319ef7578bf758c789dc5221f5612c255db49180ee4818ebb69a91af5910b75ae6a23cc45d8e6597f032b25faa23b6e2f74888be243ed8f5918e67dc48594e3adf6510c71c8c72b4a2610b98197117f177ba466235caf246036515e31d721af61308639ae24d5f0311767bdd2235c91808bf32cd734c6d9cf032067db1e6349))
(br 118
(k 8 19 0x91137133ec4392624556b319eb716e1c556bf12127d7f031f63ccfb2930b4356e23d0d5f89559b4c2c8b947936498cf514f24a821227592e4969f426d1424e0e566264ddc4e262429e551749db726d6aa8a1561b590d72893bacce486c646b8951b4a21075c954148be6d6a8ad2ed841ed5a1266d1345d0a881ab4aa4a8d725467854898874205a09c497353d131af2b436b3510ee4d82cb555e33c6aabd0389dc5222e4af15a9b0f626d072ea4489b4c1f60e85b5d4240c89d147d0fb6791340daa919088dbdc1edee489744ddee819f5c2bb12248c958eee12bc91a573b7b91f4ec9cc6c96cac93aee0e122b91219c93eaf09fa8c9df653ca789fd492423d0e4f97c4f92b5128e3549f2faa2af0da1b53e49ae439d0e1bca1abd5649cee06c7)
(br 112
(k 8 14 0x24c5fa5ebb44c8fa2e48c3d9cf1725a7389fa7a671363899c8caec9c5fa4ef31a66bc4d7632d3322c93a9dd7010d72cc4f956c718ecb04b9469f639727d22e9e40434e028707f57a7c47972938b839d769328e73aae6627c9b1749553c0c4789b842a119e776393b39d7e33c8f176ab256c72273719e4391f5f96e7da7826d0e50d3e49b1cb7126b32fe2e2dc48a42bb1a6b32fd1618e5d1367d2554ef709792f99aac53a4c808ce7b0da40cfa9f6391f3cce74ed6e20c6d1947594e7d5c91f2bd7f07)
(br 172
(k 7 12 0x40d0b4cc83a168b1721aee2a8bec7d82d2cab424df653863bec8599e8b29c2a24c831168710954998be3ee763ed0396843a9e926d1f62d8c735cafbc974575167d89157495a9eaea2c939d6fba88b71bc459f66526645974379162287de96f24db89c41552732cb74488b4cce2a11f642c4dacafb388b1bdd0b176a4bed2331)
(br 184
(k 7 11 0x13320627cbb4d8a757cec818fb58d763ed9662bac5d90341d5e3eccb75d3c9ba6631d397d9171315e4ce2644e7218aeb4ee924cce253cd72731350db45f60631ceb7d8bb40d1641d4e3ec1c55e91286674529e2089b145f629ef71764dbece219efb1ee7d8a52331)
(k 8 14 0x4f8ba368ab21caa11687568c529e4ed45a4de7229120656a92a11f6568f320675a2c939d6fb489031d6fba2d442473b210a7568e3311121c8fb1032a8ba5f0f7579968b2077d216ae863a1e721af79a4e452240cf728a48e45422e4a10c24def2aea4643b92ba2bec23eea2508210e6da1566517643954a7ab46d1d6c88d750d2453dee7dce4439033ae9e7dabb5137241f3b210de4cd263ad133686f2bc5da4d5a0e3792e885223cd492930b05336922fb22e3998e84839f65693756ca70c2ada2844a8a61b080990851353171c6623dc9f1ee53aba8b172758eba88b9a48bb98bec98a431723e3f865175161ee87539038b8252389)))))))
(br 118
(br 92
(k 8 15 0x5fa347ba072d51495a4a4ed03968c746889a072d3ed64be9031b4794e9033cd1a4ed033ece415456d54206aa8b451368fb2dac8978f6469441885196d66729128aaa88d1b6b243cbb2165db5cd51764acbb6b9aba1a4a844893b27648e1467dd443923952077d36867a455a40cc7469031031c903d68872ca726d20692a562ca72be957ca9f46796663a35c210e3d96e6d13b48ab495a0663a348193b3690331d1a40cfae1d08452068d15e390e2aa855488271240c89d1cb2a073b0c7818f3ab99f2b6772f15e3ee772712fb2c947da5e40e772dacd4450a0640e663dd0344e5e24e4640d659b8abcbc97ac72b1aea7c8ea22070b0c781ab32f17e63c8e8a4bc97df446d94978db599c8a140c6bcdca7ccc4094323a4889e2481d665b61)
(br 95
(k 7 12 0x10b41c39d036121673c8448eda3ea8a3deb35126634e164ddeeab90b247573b90b1ee41d568521a9b9de76272d38f9474eda52cd371ee77c3e5ae11ee267654b5c21eecf206871ec81aae769b09ba48e7a2885cedc24ec739ef231cf0ba8c9c3cc25b8676458485e659a34f638446ced0e40d56af)
(br 91
(k 7 10 0x3ea8b0b12b838872433b85aec3ee9e3ecf31f6a1232acd46764ee8aaf15ea88a9c86da49551ac89daecd3a2867a85213ec4cb6a922bd4fa285168495b4359508a9b436d1f54527657d66a32723e1149f8b8bb3de8e23ed3979653dc34caf534bc699ee76e1)
(br 89
(k 7 9 0x10b1ef6d18e912175916d2e2915669eaf2da908ab2bc3daed2233c91acc4c85a92a895124371206da31d2221ac71566b9c486a86b33b057868a134e163ccd340e2635c9119e4bd8e9b9d8f340cb8ced5f4524697850c2c95c0da62166d1de7ba42815d87708d9b88da18a7d56570312f81c358ee1)
(br 99
(k 8 15 0x122f710a7d126a4a1a87a5e8b8f7a3db491a2f4f2a3590fb4844dd1d2fa7abc95a3620c8f819034d8f711edb07b21e066da0c556069b14f21e06bb9793725777257591564dd3c95ab24ae9ef729e5dc3c546070da39514e52d2068fdb4aad3e46e108781843c0d5e25ee19189593f0355d1f35c47d3781abe8f451f6708fb13723a8c9c9c8420bd022bd2dac88c8bd371074d9c4a49ee81b896d57c7dd74b6d2545908f720696a8b69136818db4bc8daae0f3912b469564acf759708aa9557d594b7adb9513635cfbca89bbeaca9151435c21488af2b4d7b68fba129e8391b579af712061f65641e5a93d64a792f9592f83b86a33b)
(k 8 15 0x13b0e66a8f344e1a838737dc3c97a3650e261233b7dbdc70a264fd499394914f3bcacafccca2a57372562b2d7998d79bb8495a6713293278594f41c95a0e85b5caba6659503959219bc4c564d5a894590c9c679694850242d0e3dccf4fb868e093a2c2c4fdcf0d216e10a1679263ee5b1325a33e932791921122aca4c90a7e33d2195a1c4869eaf2c2798acb3d4240ea3132ae50c9c28a96d8521408cf3d92b33d0e26ccf36d3ee19782bc34e70d5b6ab25668a42c7d908555c559389034aca2c8489a177125686d65228724211f21679ec44cd7b68d74891ba292b286b29320e6aa1641d5e242cf41e26ab2e214e6bd164251692811b62ad373b93635e9e0facf95b8676bb))))))
(br 112
(br 146
(k 7 11 0xc743c17eeb25ebbac8bf514b917e6a8fe49abc21a87a39479796528b1fa9aee1e16ebb89bcc9d8bf172f3698ac885b2bbc77bcd770b08d9d8b9ced5e4aeae2e2a7cee7aaa94323f2f07bb8c8c9fa564bee347a890b3ccc7cbcb2aaa5f5174fc89b1ee33b9897117e638c7b8c5c79d1cb192b31ee33b9c97931ebcced5d246ef1a650cb363c5c4b53bdb8ab4bc9dadf1631cab4192f57caeb2f7)
(br 153
(br 172
(k 6 11 0x6dbcc4ef1e24d75bc8e72a7174ed3a29cab6592f234cb5993b36c9d9ec9da4cab5d89d36c46b5cd55cc0c45926799a63544eae60675c2c40d1715f3b639454f57234d7e47d6f07)
(br 178
(k 6 8 0x5550f126aa88b9888375c2c698b736e1ef327636ec253d3b29f61aa90b5a68a28e9db1ccb2a6bb9889b2e5534bd3b17255d1e7303)
(k 8 15 0x40ce74b483cf480d748195353cceaa769968409572f2070b25a81d4c2fd0263b9eaa40c81da42ae5e54ef355484a9cc6da3bc63c0c9dc1e7a5d0a9a56aa2a63ca749a4053b969534f44a8c25af63551436d03918ea1aaa7b792e93d2a620f53b4b23552aaa9db487d748bad2762e49ddd67240e62263033ac48e0683b1c9db4eaa4ed0b9ea3483903968bb9e9479ca62d50bb7794f81865d3de639c80a0ea1cbc5790b4be0640dcf6118f97a465a6a779a290141e7a3ac81cf64240d5320687d1c81c2e639528eaaa8a39d179e9e61a7553bc8fbce1e24c8ba76af0f69191397a769d277752469793b3d8f349956bb1b654cf655b2e064bd1f4eccf276bf23eb7838959de9e90398aec5160675acc65afe1771)))
(br 62
(k 8 14 0x3dd6f3b48d0b16146dee3ac8d1a6874b42749b819037bcc5216384fc0d723dcf33ad6f1723e21cb7919434dc81de480dae5e48d951145d09a8d908c741c83d0c81cde7231cbf17e639dc9b988f3277033dc449376b2071796a9ca3a6e1a665c0c31e8f2b226ef9783be072f42e4640d3f2172b9d98d51c63a8e9ddf431e0683dc444e5e95d667240d1713f5110339c2eceed240ec2176a3a12069dac240ea365043b1ccb818d3799233cddf5996863dc497e54c2ae33990826e07172a663c5781cbc5f5ee11ac781cec5d996f327640d3b5d9970b98d3c3cc7bcbeca658db3132b46c7bd947ba3676114cb2767bdf47ba36422fd591e75732c2ee16e717d7ba164fde73b9895945c45dee799145d93b2dd177b8d379d965b5d)
(br 69
(k 7 13 0x11f21ebb32c868d7242d35c8d332d662057e23ed35bc5c95a2e8984ec3d76578b37590f16ed321ebb798b75ad4f176106d64869f2b1271725689cfdee3de0e24cd32cc6ba9ebb81cec4986bc0c6ba4e62938f7958d79d8cf34d662eaa1a0e75ced7e4fcae903b5903a7cc527286574ae53ebe41cad770b13b69901679962ed03177871a76b53869accbf8b8bb46e9f23)
(br 139
(br 91
(k 5 7 0x10649bdcf34349592f256aa31c9f9ca7b0123f07)
(k 8 17 0x4ecc44851212d3b0313b0121e809ec4ea7c65b3ca7a965852d4e66e51c56e8f611d74f29e9b9896d10f5914e53d1a564a7df97c1bd3a2054f7d262a7e4c4d9124bd4f3b1224fa867a53c4ee5c29e72631436b556864bd37136658cba7a573115e4f9267390350cf42e95329c9fbe947256cb398095b24c95b4c9ca56eb26240e8695a6dee4acb8cec6da575527f2111a23d264fce60ec713a7588124d9e2349329d3728f3150c81c0449ab646e9ea18a195bdd8e13a80c0d0b206f769acca1a569684fbdd039e88d59481cf52db08f72068525681a173d4b6b21b44690f3ba5624e9e9e96481a1634d1b8d20679863c0d1b559894f13f3d1e75d11a42d564234c639b63d89d439264fc0c819b70f21ef31a663c1e72b91e6839532be1e26cb363879a349692b59a0479a7deebf))
(br 83
(k 8 16 0x10f49ca791f98a5a939cf471666d8bf17e6daede613ec713e43aec378f6cb81cbc81b729f9032fe5e938932cc27d0a35d3abb196bf98c2c35c9b408aa35d3a484e74692a4850b13d63c0c6dc1c8a564db2dc9fc7d212069fcc4599b727d88c740cdb16990a724f6637d1ee81e845bd94c241cf726e26cb3a1a7b212a22fd3f7ba0283c7c7ba0327bc90d3dc31e7b031b707b59011ae63a7ef717f0b41eba4bc90bdd0b1760f68163c0d07a7cec206029b853b98cb4490331e7a47c75cdcee50d362073f4ec9dd0d3727e47e765d66e3be8751137aac8481d1481a03391de39e073dbc91f4046ba0279e844692d0add4639775f20ed618f0320680dcc32e07473be9f23)
(k 7 12 0x32cd50bb95b9c34de6224d311a51d1f4fb2e0631e0240e0e3ccd37bcbc49903478d74d8d75c8d7599963accb5fc2c5996e2dd0b698931262749227cc639ecf0341d8e3dcf35f895bdd9e65cec798c74f60243dde35c479dec732c40ace65ace0723)))))))
(br 152
(k 7 13 0x36c478cb3b8b3abd4e99a9e29cc52ccb98b8cb978b8a9e7651c8b89bcc5394fa393f29c5bb9e761572b31c4eee32517669a9e5e3144eb1e6f1d6b71e69fd1c75a062ef713652473d4de616e27d96eb2e4419969126e2e26c5356c75937712ae76fb0b94889126d965b9494ec8744da65945c96f4922e5bcedd6524934cc7bc949f85bdc69239cb79da9c7392b7ba2c244cb9fa561ee91a4bed770b)
(br 72
(br 64
(k 6 9 0x4b4b95147da8a42cc592d64819452173b5d98e31c6562d245c9d635d163ce5a2ee8a42d039ed844ed036393322c85c95777120662845bdd765d58f21)
(br 184
(k 6 8 0x13b24a81cbc448ff1715ecf0f357a2e85b2c4ce8e4967640c57c965e1d66f44e16bb25e7991742ca49b485759031b63dbae7622d0b49626c5)
(br 172
(k 7 9 0x7ba16a724e2ee4685bec6d8eb91a168b25e328ab1b4423acaf2e91b251f64587118e5514e5d50e8497a061d70742d4e40ceb177277d8a7bcc75c8c5cc2d1640d231e677a072f42e4b5125e918eb49df64b47dc2e9e41cfb42e6761)
(k 8 12 0x1232470336c91a8b610f791a161b73bc894720717b0d2440ec231cbba4a8b21276859493ad45b089ddac63c8e43b90a747c9dbeea23ee8a45cb08c48ba16723ac57c846397657ce7737d216a390344c7bd254529f2db090b26e1be174f18f25a8d948ba4e3acd71430ba49175764248c6bc2ea240c7da175115e6bce521be88bce47ba174911685d46ca3cc40ec33d4b424d172a85f59cda11ebb2ed2457a4e48dd75111a197952ed9425f9d484da2ed3d2edf443a11ae3dcfb9da1642e8a45cfb4b5451af3db093b42c65c5c57a2d259094742c85a468b24e75bec93c96a24b493a5b6122e6590b53a4b212768592342d1631ceb7d8eb92d441389))))
(br 162
(k 7 11 0x10b4e47da0759216206612892340d02207b910b81a5e81b292710323c492724efb20679ccc83a06a1acd849290b288c2947a24ec5cbcd0229c929739114f39be90f27691a2c31a9f13212169d88b568a7be8afb290742c4ee4e75bec859f6adc490318e7d88497a16a1acd449592544ce7a3850abc4bc953329ef3196999e70f15e53c1e5e4cc6996eeb1d7138590740c89bee7771)
(br 172
(k 8 10 0x42d2f0cf3790481a5eb906f97903918eb859542095a44d2732c9a21caa8908d5c8412e4392687b228af21caa851ae31d12428af214892a9746392d24e5ccf74229ceb19e79ccc75bec99a46969239eae4a492f24ef3c68a4ae4eb10956c21d733524859e7251259d92589956e28120629f3b4593b3adf625f4b4f47bd1e4a24f3b24a1bc62eb35c4225f4f1d64da7b332668590b9dc949e879bae664ec9d954cc9064a4d11642cf399a16e21bcb912696a7a2e4c7929554271)
(k 8 17 0x45cbbb5c53e07751ee539e629c87d3c39073b9144816273a21e512050b5d127a39e66bd249d93b35e4218ec892bcec86ba35e9371079e865a5a4b9a6f712073d908b731c4ac4256e4475dc692a128635e9e39d0321fb928841c49034092f45ee235d171f683c9e7a484af216d70e740c9e936114e9d8af108f73ed5a35d273ac75ab7123ac5d9d6a721681a464bd23288cf3cc734fd08eb10397d3c6d9f73bb8d44d08d75969245d23246c4cf4beaca4f4aaa12fa89989524aa81b08fb4bd7d5943ce8e3ae463ae5fa1a893b21e75a269d8b72ace4a78fb9dd44759af49b8db4257a1596925967222fa120435d3bbccf46869e3cd0349042276819ea737d9093322e85840886474916d8bcf4819179edf4a4a5b891334092396d96c249497e8446d94798519de24a7a5e147423aeca42d3bc4ab47dce6a2b9))))))))))))
(br 87
(br 78
(br 136
(br 74
(k 6 10 0x13119e48bb45592640d8a40c876599ee124e2acb727c3790e93638fb41d9e3621f6623118491628fb40c7d8fa9f2ad966910f40d963ed9eb1)
(br 144
(k 7 12 0xeb0692c6878cf95d746b286ad9d8cb0c7aeb24ed21e77a369efb21e4f51f7594327e4e1a4b327e76f31a67791729d8e3ed3f07266978be94f3d27a53d55c239c4fd7c64c5c46a1caa8dee11554893e64976aba7859d0c70cf47694f5121e5fd267703)
(br 164
(k 7 12 0x87a67031333493346eda39ccf489035cb1c81aec6da0632e9e4cd252674fcc92b2e523590db2dc34d6f1795a4a43c8bc1e5241e66eb0bf6447d9467332db641c34e448d9f74f132cb638ed599032dc81a353f3b0d3879177590f7790f8091716f2b53df63b4991339919279162612da9181cc46da0f27)
(br 44
(k 8 13 0x32c699924cd7628d961a68d3bc0c648cf838e77da02c71f6658fb8b8eb638cb31e069f1e6769f6b310343d7e6a98eef1aa1a4d5d88c93088d4c8fb7688d2c4ed0894695464932651de80b56ba6d24a2accb2ec739970f15665b1e9e29ef340507938be9da9913e77a06b121e819a465a366213e4519258d946d93e8d355d799206388b6c0d1a4058a495de2064cb4c81a345f98e5dbbe624cc81a647118e69a3479b16763cc46b24ab355d771)
(br 184
(k 8 15 0x40cef384348d538bac80a06405663ed3f3b0e13b4f243ed243d23310ef8189f3561e2a3033bd8e25e95d543793239e673d708391e64149f8798e40cc7c09a4348fa6560a769e43bcd2910fa42a666218c6a92f4c9c47098e31cb7af8bb779a4215c26a9e45b9f5d645c4fbcc9b9d62658f030c7349dafb9d8c4819de4f8411f54234ceb1ce758ef031c2b30e1658fa9f3bcf2194c50ca1e73118e648191747dd6ab90399e04819664f9de79348eb27cb33bc33e62fb1a70119634de664c0d324521e3ee76758eb196354c9759de2e3ed0f3ad66494fb1f68bb4c79aec8286f8bbad3e3ac998699d9d626662fb1c298c058e1cf2b27695d549b9a62658e629773d29f251c248cc6066d)
(br 54
(k 8 15 0x4ac3beda3ad7246d229924e97a9ca7a5eed202779033bd01a8cb4b6a3e4eca7a88bb22eeb22f3bbc8ebc4cf47790320327b696919f3b49ceb4889dbed735525a3eeab2913645cef2a6fbb48ef18b4f0c29b29f2b2b6aa3037d9ecc48b91729ced799a920e95a62918195180d6479a3e8090f7d8cb0fb878f3759de2e2edde3cc45d9667b4c65bac959f677aed3e43cd52ec79b2ccf598b92624c65ecb1aa99aecaaa62c9818e11a4991c4324d2b69c240e62611f683da4649da2356d2e6aa3867a32e6292a443f873c0c82ace9e385123ed3e40d975163d74ceac29e8db13e6597d75976f322f07252a9bec2666305d48d32ec4cb1e024f4db6483141430b555b99)
(br 24
(k 7 10 0x2fc8f27b0521f0121efb27a809f61fc929f70f16eeb8b9dc4ce1e979ce4cd3120e913196d38464bac6d9c2913bc0c659f633ccb8b90f405073cc5dbee561cf2b81a7c3ada643d6e2c4935fbbc1c5572453e33c879fd33244f6355263cd32b3)
(k 8 14 0xbf32c5dc15013ec4f21e7598c7d879c3c64bae2e772563ad2b839534ec87cc5f64cd3180b1c324c2768bf3794e197171972f6d88d25e98984469c2911f692d458e234c91f75f34c99b84ef0316e24cb15f976ef0e21c5961a51256a7c32922808db3d8696788d4f87119526b30b1348e14490114269cc8651f463a84aa9f68920a99b480ea066918e5520294e549ea0294db4808c7aaa522dcb39eb8426c651e8efaa8d580cc4c23cc5cc0c1f5b636dde4f9670f29e7f1f610899226aa80b1c449252a8ca3ebaea23eccb3bc67acc0ff173b966778b34f53ed31de1f61e99aeca7a622fd463f8b399c0cf245))))))))
(br 148
(br 144
(k 8 14 0x24ecf0b77d8db33ca122eb45d89b678cf36c5a43cf31b62eddf5d167450ae547d9ce67df47d8652c82296c3e9948223c7716e7b1767d108cf3dc63a4c87308fb1457db1cbf32d123ec229044f90b4517e7d0d3678955d996693c87d10e6950bb4a79e63bd4327dee31ca7a7e0ed51766d89b0fe379273da2483a4e856385bbed3ec90f33be1a4ccf329e0e7bb8479a0e1da64bed0763879bb49dbee1e29d177594f227391f755525ee8d)
(br 80
(k 6 9 0x1a6cf0bb679a66d1073acef17087b556eef06f235ee11aab45e0e26c690aa8d7d846a8c5bcce0ac710f354f61f7511da614e51ab30cb0cb3c9a56e38469558d3438b732d6295)
(br 88
(k 6 9 0x1153316e7ba0e770998789dc3df6db17e5d85fc3db62ecd55bbbc32a9e379323de4a32ceb7da7c2ec67d3cfa4acef998db7da54ab9de32cdb878b91f6cb325d717)
(br 112
(k 6 9 0x3bcdb22e46887538f331dda77c34768186bac70cf95a56663ad3731e2e3ad4f0718e31e2e4ad2af7)
(k 8 15 0x10543c43cd2969b47d875afdde43cd7114a79b58e24efb59d7483a1e3bdae2de4e75d24679da2cd1a6a56d4cc34839ee828b776a544c85fbbc76c3477acc9587864c1c6491afb638f3415d7510de8b93b3ac67d15f63ecfa1df955957d1de7b867323ad133dd0d0bf05c09ad22f6521f059c90f15349bbc54cfa0c4df053ddaa1bd173ed1a3dcd51953239c6520a8d20e9294f41ebad5a89c4228b233d053b44fa34f245d9223469992791f7511653243cfb1f7496b4778b29521e33cb77d9172ddee5f55582e647d9d64adef811f6c917dae9da82ae47990f679924ccfb828db769e43bd2787a0a1df0f4adf62cc9f7ba646221e99077b6e1e31cef7b8639a5f75d19e6dd245b8bf4c9b434c799eeb734a54c23dcfb1b636dde45cb77b8db235f75d1e62a877bddaa590f7ae932469b4878b7606ca82a54e331)))))
(br 130
(br 74
(k 7 12 0x5c49f06f98985012243790ea1122ed0f227c4f9ce6f3883b883558eb43d0e61156a118a8922869adc4ae66ab1da1c62e9f0d38b94e871093319649c3c81b5c49a0c72e118e12cdb19e629bd5631ccb4386f1da5586f8b8c4639153e0cee14046118e679c5266917607744e568badda64cd17678a7a672b2065bc5d96b1)
(br 164
(k 7 11 0xeb3145b8eb8089945d222dd3b588b73ed432b28a958c73166e18a912c6771b1d65886ab15233314f809033bd6240d4236cef1769f48c7c6993234a023bd6236c62c0cc21a445404768c7349844fac43a0f2451923c8e4af93ea19de629a43bcd3591a61847243ea299188b12dc5b9637526f55514db31)
(br 54
(k 8 13 0x4ed3f27e59cbc49ea35922e5894fa896980a324aeb33d161c08995850148848c9eb355232464a3e870227b177086acceb3393024ed2f4893b4fdc22a34f19319303019e8b4a46aa244bb1038b93b99b86726c5392d6a9a7a54f2b5112fa992b29f17beda4b38d5b48699cdd49f9de8b8693258e53cad9baa75598eb4c89454bdc2515622c4778e197d14a98c797cf6c236c63967451c2b0cf6025a44fa02912024cd233dac8c71fcd893b63c6c1c5b64f9de2658f1f0fa5984d63cbea238427d8e9118ec98cd7446962438fb2fd264cca797931385b6354cf1da93599193843e9c4379a45ba858e29e7d3b4fb4f8eb53d592b35529eacce4698cb3c88d388cb58923318bdc40a5324cc891d6a2a65c21143d88724c82709a427c62405c299988e11c298b6c34bbc98c5cc2176ef1f7175885bb1d4399)
(br 174
(k 8 13 0x22ee11c258d848bc0449c9d8d39392f99da5c24cd6127769c0d544ad3d70ac2384b380d145a4e359167190c9c08c770ab3511539593ba1899cae8a32497984799e8ef58877cac8b8c33718f2725f452d230cf6c21848b9c3550e18bcf602514a1ac87d18f270a770cbc5898f1fa8914779664aec236e023bcb38c92f4aca9c9c1de2e6d8bb77da499c06aa1c4b125693d848bc044cc667a0fb0f1624ca4481baea254470a033328a8ccac87c9eb231)
(k 7 14 0x184c0c9c4bdc258da50130280cf470a3e3ed44605435929e638e18d8c7978a199ce4639d631c679a4b13e8ef43cb7284b1206599b66f18e508d2589f66631c75a9f3d564b4a02acd54298f248891378cf3245233cfb318b8db1b67b538cf31463b24b17d87d1e5da273171a63adc227c6331404b0847b146490437b8662302c7809a44fa028913e8b8bf27cfa40d1a40cd2b11594e5516396677a848b71)))))
(br 139
(br 88
(k 6 9 0x10712a5b21a808b9b49fc65a0f331de4eda6658b92dc469ab3179965325f70f1e65592718c5ba5596f717e32c65ec52232d438793b172e12735f1af4399c0c5b90365992eb)
(br 76
(k 7 10 0x83a069e8f7969032d32dacb8470aaa712c23f8d5469de938c770a448798e384da2c927a490faac0481a02206e1406e22cd0321e77a0771188d5a48bebcc40d96e1062c90c2ed1a67bb54da3cc7108f6a87f768c47698479a44b331)
(br 106
(k 7 11 0x15798a9e771963dacc9f1a6ef1b6738db6989cb6c99b4e1f0109b419de3ac65d4c658de631cc658de833b93ef714957d1a236862346f27a4fd1dc24e49b93655a4470abf21a79475854975947324a1ce677031a675a5a27e9307)
(br 100
(k 7 10 0x40426df653cf775b1c9897d809f6db0f365893b2cfb2adee2430712162bdc41bedd6772729892624d8a1dcfe5dc7f18f534be862ad2f31c349ce630d2774d8d73ac31b6c4d9123999c70a02850e1404ee4c5b61373131b2d1b031ae26e48c0d962ddd69f)
(k 8 14 0x6b9a4699aea110f40e7621efb18f03a7a4f2118e24cd25852146a443c8ad6391b3cdee4849b19663d0e0731202638c7a18b0c354399865c0c6dc066e3ccf7938b320e7bd84839ef599596940480ab3852661160231def711227b8ebb486132cc72de025a587acd767a43d5926e43c8b7118e40da120759c2b3231c4fc0ee26d1ee32d0e498cb4fa56723dd0d1ef59207399699519e40d0f229e44f9c4b4ada4073240c819da791c6e26d03ca34931d69f8190f7b8b732c9f80d7480a0640ce29598812c65c3c6599ca38de8318e36d96914688fb1d4f498a1acecb4385f4ed3f0313667bdc69c1e42e1)))))
(br 151
(br 76
(k 7 14 0x24acb06d87c043860e3545980b1c988ed1b56232ce243d1a21e7731cdb0ee638c44898e5c9b5c231c44afebe0dacb2fc65b1e863cc6dc3da7031ee6586b0639b459a88be4de1e92b2e069f09f878d323448a66e18189f808cb33deeb30c7acae26656210363d9c65c3cb7b0861236030d)
(k 8 14 0x207250db81a9c1fe07331ee34321546062b2a3c0c3198e4f9666fa78a1864d16425c6a303206f7928db43cb30c962957039994ed50f3928f3538f39989f16681c9481ccca76aa341dc9b8196634c3d90f0312181b6d4e32486a7f010a9bad8f072ce685656482f985564e52146c0e66e109f899555646d8d3799cf2128b611b64aa4467a861a28446acc9dc85ee4e4a28c7a8b846a9c29c97d436c231ccba8a4443a844f90ea7967708e123677211c25758e4888d3249190cc6062a2c783bb44c4a8c961e43e024a869831ac8d39cbb476d3c5da329cccd258690d4953e544910fe878cb48bb4659d74f145a8c944ed25acac29ccce06b1))
(br 157
(k 8 13 0x2345da4a35e670312581b54698bf81a6434c92adcee4a95d24d3e2fe06b121e1f70f50c7da6d276489f17669a67010fb036a8eb4cc87c049bc0c5ba4efb58b6c6289b639b64f9030c32529daa3ec369514cd8f0327c4db6c81b551a564f74c899c0c9527d62e70b9649274c8c736c34ab29b21a31e068d21b27465222fccb1a6772545fb6c5f9a7035895140cb35084dbecf708d63c0e62126245b65dc3c46c4c4e54387bcc59834a344e51a9163becaf8ee638b74abdc325361eda651c4495426d8e69272914c51b0390bb48d9ee26cb381a0e2425d9e70f3dd0726e90a6303769011670320785207712063120231e066d15963c35323cd0721a36c8d6b8d759c0e661aa599eccf12ae736d4ee1)
(k 8 13 0x33c9117f31242564eb23f3181b249c8ef40e623dc7bb2d224b54227f4549e42ed091819b63153e53d6640c9f90b54648db53883c0d0f99b845653916e773be1a2e4b74f8cf4a8972670f49db61db1f21e98c94afcce06b1091868a7a9d338184690ea724e468773becaa9ccdc23bc32e4adb1132ee4ab36a92b4b4819df4f1b686c94869de3be073358865a6644c3c759ef0d098c3d965cc0cef19670acd321275dc345d96e19edb868bb17e89b6c9528ab379c3c434b389a36f705cc7c64c867247c65c866e385599693799896887a1b1e630313e81c1dda27d4f4cd2529c40e9ec920631cc66790355bb47ba06b11ee81a4e992062ee6653b85cf47)))))))
(br 72
(br 123
(br 139
(k 7 12 0x6a8de2931b23e6ac51264c8b37088d2e5da50daac70b626aa14386f4d4a13b51a4c9562865b26a8758b2c819e6558e758afca1a7231eb246c1498e8d98846ce559c2895ce46298f31556e222ccb18e7f23662a35430d565c9e9232ca18654c5671b12659b1c63a3cab9a92b23695d3d278693b3ad03166c71d6b923cab90b246487b2e5f618d961da9aacc938d956cf)
(br 151
(k 6 10 0x64b2c9531c639f4a18c98190332ca19a9a14ecd8ac561868bb90bb48199632d1b59a9c4f8e1509722ed63250cb59a562cccb818d3acc19b1e6a31e1a99)
(k 8 15 0x12b50cb31c29926290a9ca188b385662acb395d3c9391aed1922cd322c64a0c74cd3c59c95ce614a1a630331ca8a4f0d1969526f2176d1c2e93e53c46a9d9240d624c83bb2c3ed1a4db1c64c0c33d1a93c85da206c915a9b1064ad7e8d29e58b1495c9dce2731b1e72b1930308b64c85c33b226a995631cef4c93b1deaba794e29ec9236a72f299798ab53cf3678c933ca3d3ca7192a3a65c24ac2c593132063ed3c1c58e3291e58898b1d1afb236a77383b907268d520855449b431cb3298e75191e6516641d063ba349518e2cd92991033257621d96b107da1d8e46d9ead19e156cf0a9aa4aa85db35236b59f63145710e569948f1c2ab2e6423ec8d9f6a310f530ab9ac4c64972936385c942ab7793524ce719e4691b49a2c8d9359bbb4a71c239d5a5ca6566314679cefb18eed19e994f8cf2b49aac52b1d)))
(br 135
(br 134
(k 6 12 0x70a86c9162bf0cb2ce4aa7a663cdda3cdcf470539cef341c57642ed648cb50972384cb1e69b1e665a35633b15928a9ce448cdc49dc859232d425c8db14ecb58cbc32de717)
(br 92
(k 7 10 0x75a2c49accc71b66495d4990537951525624bcd523e44474da11ac990879c7693392a61aa933b67624c64acde63acfb262f38bd3c1c4ca1bd113e8371bcc51da8d0e8cf3143598a46eb426ddb5d368ed2347de14679db5d2c8b13169241e429f)
(k 8 15 0x38462996b125e5746d25f21798db8293b7db246797ead19e45d923ad8a36d7e2623eee2546ba45ced90943a4b2465976b11b6ad32cdc629173bcee36cef197174593e32cef36c65a7c658993b606899dc4ad8a3bcfa3ccca8b19245cee4ed17458651f53e49db75d1883cd8a3891b03132db28e5fbbc659e69f1d67994365c5cda32cbf20680a2245e72c5264ad2c88bc0c75a4c629e683b24a7ab44f996a190b5470a9e4ad138289320b131b6996a889a6c4da24a713705137071362ce2efb6490521c4e5da53a3436a655a136cf22542c714579a9241cda2164236cf63cc3e9f6db18b175891729cfb438b1165328f)))
(br 93
(br 134
(k 6 9 0x5d11e5cbb493842d526a538e77686d0ba32c7d3f136e77986d83b24419aa658f61bced10e8f32893bb52a1b67398c6acec3dbccfa3bc708d4739df530f64b49cbab1)
(br 125
(k 6 9 0x26e588ab324cf32ddb351de5099e27d9262c145c91e27c9555c444f9de324b99089330e5639d671d)
(k 8 16 0x59c6c77a3cab13e679de2c63e27cb113f3593c4c53859995ce1b4db9791f1ce618e7998773ecd427dcf3b19292a663e9872f6a8c34dc99a4c97a36c915647a85c23246497e4dd5ad51aab923c64aae220ee73d8c328fec9116871c288a7630e5f375893728657c873f88f709372f76c0c8d9376194e40cb3999da162cf9d7511133d556ba40c9f1166dc6c6499462b548f3691f26e8fd74a7206c326e62cce9230c619b659c6c2b4ae324cb3713e56ae4ab18659a3e6a1a431a1c9bac4c50a6a14ac141ee063cd3e4a8d522d5a23d422066d1946da544fa067d58c046a90e0fad526aed31823b0cee3cc58aadde0d5ae9867d3b53e3b450aac67c6d2a2b4f313e95cecb11ae9dbb49ac14619db1d19e4793755c451707)))
(br 117
(br 134
(k 4 6 0x2c483883b85633b0c3589915ccd4aca6b17)
(br 125
(k 5 9 0xa8ab463a842e43f97247d7c5ccd62ec908964aac9b88b23e2eb1)
(br 128
(k 4 5 0x11ec323647ac46198ead186a1)
(br 130
(k 7 13 0x5d2c4ad11ec52a281ab298e546198a2906f629f4195611367aaa92fa8d74628936391e5b55526297d475a46d2f27b372628bab2a8e543558a291427db892f0c73d556ba6d126445622c536a18bf2375f1af435444dcc6093f83be2f390c98bd3d8b4913e2cd2622c8f3f864cdc8ba3d8a0fa8f5887f568b12343ece49f5ccd44798e30c45a1d8a95)
(k 8 15 0x15627d731f11b649731718b13099a39478892b11363d1c6298e36d72558b147c7c619b670cde6a5f495d1c6dcde76324a11dd672974721d3726e4dd86c522261a2420d136a8c3888d54ca4c9bac65e26cc91aa47b849e9929bd7c2c4ad31937268f2354b147cd470a5e292c96a890b551a4dd62c58bc0c4c93746c45a3d623547727d92193171432f0da3794256a248ba764ca4c50a9d8e25ec75f89a98cef206772768b13b545ab3722f1b0de4bd1d6ab1c30cf39aa3d8a2c46b89f79cd47993f2f16224c9f64c5c498ab96c457307)))))
(br 129
(br 92
(k 7 11 0x45c43a6e4dd623f8ab22d261169f62bbc3f8938b88d24c46a1c3da7ddac71de79afc45d1a22c31b5445bcd261948d1fd3e24d3758b5c978c9588310ff490ca46cd6ca52436af276cd6724be1a35d3edb)
(br 98
(k 8 15 0x1dc3db9c30cf6ef06327dce58861cd5c252d3b11a8528c38966e72fc82bbc70b2e6e651de45d056188bb0c889c23ec7d9aa4c599de8d2b863186b10fe8fa348b8e745a4ccb1b11770841c5c37a6ae7468e74153ec718e41d2f619690c3acd765a1a49bdc6723cd3ba286f24d11929450c3a8eb4a8a8a92dc44de5e39e768bd743a267451873d26f390ee3ec94a885261672929b4b0a02a8d74624ed6322337126459c4b21e53320e8b2c31706961a6653e2e39d1665372348ef30d13d88c28d18e186f25a6c6444e232c6f9b9f66a47c45d9246ccb9bd3d451ce9bcee920e72fe9f1110745cd44f94561cbc4969f171cf3b90b5425842b86221c282cd4be9171134937222d53d84b0bc45cdd628f)
(br 86
(k 6 9 0x769113fa328f0d68088d49837a2cfe6522e7693b3592622cfed513b31863378db3d8a1bb4891fd0e1bc9a9347f1b6a7468871fd32c70fe4c877a4c6a9fd1abf)
(br 80
(k 6 10 0x1ce8d08b8db5c8f94b539123b422d12552022e98e6a4dd0729c2ea25de184a746b0c76a2e8687f6a87f255562248747b2c70a220de511a4709668d3f9354bd1753837b8512c7)
(br 88
(k 8 14 0x950c645c1cef45c97a4a4973e45c8fa0f1bb491f41e8b631564788f4aa1c29e654366a8c9de194e11fc9abbd1236c319744ee6a7d479194d54e5f5514ec9aa228f0fa779752b3725e45c5e1573526b1711b3795641cbd0e4d49a91b17286576a292cbe6ecb0c63b857368369b68920c6b9dcca117491068cc34ba1b71b1070d46b246d8ee22cef9b917414efc08437028d3bc424d4db0d64d9b46aa2dce116c924b63116871868bcde7e0fa8b1dd1ebf)
(k 8 14 0x119224710e25d21473a3414d0641dda5385346471448bf2fa7f2244dbb50a1b5490fe76c84ba14e833b43b9fd1ac70e24d9062349b7687718cfe30c37cec2fc5c35a1d1239ca3a5e9318e43a24309f67fa2907464bf29e65bb434951388c3709358ca24959967f9b9944658e1fcba18c92a4cca14e1698e8d1da65119328c6ba1bc711c3432a298a3482c64da24ca70d74495c1c512c71162249b7690726cb3498613f9943f88e65a366a4ec7f1375f50c98cd6931b2fa768933b476e466a22c53a432f04b472a676cecba4cd253b49aa9c7f14e6d8d47989b7688b26d2617cfe55468b320c9aa8e9311a3b9fc8c9c290a24cb0d12f8687f26e4231ced24c309f67f13e873295d26d490c69dc850aab1362348b24a9b4986b1c445a6c8ba0c773f86132c1c4fa7f06d4d92b2fcc33ea4d32d5))))))
(k 8 13 0x1b55d525352549b9266bc5c8d98a2ce4ee73bc6288b368cf116c59a92b130a177c34568db49dce26c56c149989c045099233c76a8c41946931514d59222542ab8d8458d62f1119dcdd2124e9514e99054dda831068f26a899d9431072b2771ba8b2470a3620c0ca37790d7374859e256698086944a85862ad3b13e49c14679331d136285572f89c1c8293e166e74692119e909ec9b8fe6f29e4764e20dde3fa1c3fa642c89c9366a164a7cd59e1bd4e4d5173fa355a10e4d87126e0a88974559a49a8de538fe8d508ed1ecdb0fe9f5c829a243d9b4175121bc8f270d23d88932a6c3693b449c434a42474ba18669329fc20cd21a54e0cb2113f357687b3fa3592fb))))))
(br 60
(br 80
(k 8 12 0xcf26a1fcfad50c3428632dcfa18c6f4abb44f8c34292a0de5519e7d6a8c327ceb16e4fc3c4793f03828bb32c3d93e6d13e2ddaa27c892b88b5c9f45b93e95769142b91e0f65723c3793e957084f9ac45b3daa1145ba546193e7d2b5da211036189b27c478aeb70bb47b0cda3bcb35689f30c5bcd4fa17669b0c5d91eb727d2a6910d23c850a69512a7d658d329d8641cfb08b2bbdd0d67a645d90e678bb1770317665ca445a071b2b82bbddaa3b4bb18721398ef478ed1da7bb3e1a5d)
(br 92
(br 136
(k 7 11 0x15341477bcc1c59efb1e6b30b379a0e7d9de4faec6d9263edde59b4c6d96635d1653dde5d86f414fb3f94eeb0ef0d2851da65592354b2651aa6d9f5263b4c925edb3d8779d64dcb399a4ced1266d9fd1a2fcdb43845994469fced2ed3f03)
(br 144
(k 7 11 0x15d40d490f7458ef2a849bbcf73e8a89f45a1169322ca43d90e24c4f92665108931bc5ae126a5693528c9f3290311e7b1e6b71bc8ba7c8a40d2526afb16b246d853df46798a36d4e21648819ef172072f1ef3b475c23ec6299e16eef4994c8794f5b4bc679fe528d0ef1e7a50828d6a89f45c81afb470ce329dc79a5f95708b71b6931262d1264f9157d0fe8d948f31b65dbec7d94ef78e8fb11653c0e6a69)
(k 8 13 0x20e6528a4f9039a86faa87b27e7a450933287b368b443d0daa9179ea344298a1148ee14b23b495df51d368ef4ad074166b390bb778a73b4ef868aacac27e575d7b88b3bc9f83ca44685108a7691bad36879d9445dee45ca781b84228ef46ca47dbb6ba08b292346791b1d206ed08a1fcb73146305a491719246c0c6999efb9acc4388fb1167d9c47b9b68198592768cf146871069f7087d3b432b246d8cae11689f36c3cd1692b5481926ed288fb09338ca44f94486a06e146d44538de3dc37a2f85369331ee53c5eba40ca74166a09322a6ad508a6ac74229b7053088b14e9ab8475a36a21ee94d7481cd66361)))
(br 86
(br 144
(k 7 13 0xd3404f70ba3ed13768d38887bdb66a3ecd38e8ed40c81c44819ef359b8cf13e81bb68a732e20dc5d992ed34867a5cba650c336e3a2366a2de222dca776a3c64a2230c6191a4dea4d241d0f3de3a1768b1eeeda2b549d96e79a0e33cb72fe1e41c5bbed764ecfb2edef29)
(k 8 13 0x41433e0a951a66a97e67cd41642366b952a895166da3b4592544a8c3819d735a2831254410edca9546199e0e703649326a85976d14a35111a2c8da214350fed520a598bb7788d21e062ed2a2db68eb1aa478e70321e30e063adf7951033683ba34b24ae04aa40d3d136478749e9b43fcd40e8da4ae04829f681db4d234d071a6fb8ec443260633dee30df634cf71ef1b1a622d177bca4ae3dc5fbb44c93e7bcdc649331b132348c32932859bdc818b7454cc82c3ca33990310361984828c43fa071147cc481862368d34a93b0bb39c1433d3222d9239cd427cca39c768a2648d23a951b71b0d34c87f649945d9a6739b8db1b469a5469987354789b22c3fa3a6d176818c34cc8ba2cd5ab01))
(br 98
(k 8 13 0xc48bc8440de64965e5f62ec90694586f3b8f351ddee120e6a9f7291de61a922c8fb3de431d21e7b82bbacf74586abac7595c79a3e2e48449b84691263b9f438946324e72bcdc519871b136519cc878ee8f81849b5443d265395c730968f77a341cd8623c7349895adc679bc54ce27085728a4e0a404cf20a8088f1cdc2931c2b7348eb0968d8f39495c2de6a24dc21c6523ae3a8f096499cd1a95117458f71cc87c1c23c5d49c0dc248461bbc772563a5b49a89bd8772e18291710f70ee51a89)
(k 8 13 0x711bc388aa5723c2dc8b0d0da2b82545d1e40d218697422d264fa143cc5d458e1475b630c169c34528b1d4f99439a023b5076a8ed41d018689594e23df6b31967714e17cae399aa8b27dee3ec45caf1b3547ba3dd61dca714e3bc5c38926d532a654e1519473fc6c4493624c899a9cc39e764d6023892f70c36068d2545989f388f7076718d8b347a1a207350772b90f3991e454351a1cc3f9c42293470c34ba15c73428fb404eb1370324ef708f24dd62cceb28def351ee818f74c4e26d2030d32840cfa114c3510fa8c86d1f6a27110f658bf49b841c30f428fa207452075136851a8b033de6a86c05aa99)))))
(br 66
(br 86
(k 7 12 0x149232448611b4769647218482c443fa8412c91218ca4e33d3644505509114851251129474c219f4918667c854236d728d07f29e0a8e8c7768313b4a231c8231c2c84423cca5c8331865fcc8c427c322093115463818884ac14ed08d61cc447993113096514e4fc143266630c748d8086dbec638cf8789b9da32ed061648db6790761a364269)
(br 92
(br 144
(k 7 10 0x45da1045d0cefca9a422c2368693c5efac91e64590736c46c0e2e40cf39db8422903708559de43c0daa35d073ecf33bcd224cc746c44779e624dee3cdc241c3fbdd921b6931e6cf31cd23acc51d67d94ef746ca42ede6325f624d133cdef1d)
(br 134
(k 4 5 0x3bc1bdaa1bd1aa11e6a8899ac8f33be52e1)
(k 8 13 0xd498499b84929691cb24b4871a8a3447a62691422a2d5445051b6e11c92f1b682d84648db45893599df1120677b84d2415070db87bbc64aa30321ef74c8c4b0881b56a2708312a267a647a40c79d443ee1ecf206bb24ea8bdd9220a7bb847b8e130aa329302a8c46aa354ab1eec911a324d5388d530d4450d846d9aa40d923cd9f112063ccef40deee1c2914649aa4bd1d234d5388c240c4adee45e0f290635914e7ba0e494a7c2ce5c249432516e107f3093b70a64949b68da88fb1aa6051a190fb41c819df5d3487266532312067dd462259136648e1354de114e143888a0ecf1b67f19e37bdd3212d1d4c4189331113647b84d21047f29c50b3d1a6d19e6aa3a50c99828b29ef291f71d0c7b0c14c23cc41d926a91b291f679c7464a3b05508b289b475926a93224ccf2291d3548ea6445cc8c44c8f3a7d462349)))
(br 80
(br 93
(k 6 9 0xda7320a7090f1f72194820bb61a484c939a7c1c29f2b8e1868e66f206778e67b06e778779990d3f8c37591147642ab)
(k 8 14 0xa713e8b8de889fc81a23010ae206ab9786f8b8eb4f90ee109b2a2ab3fc1430a023ecfe27d12e709f8191d45e0222d29798894ac4f91701708fb1564fc0c99cad1782827e5f030daf776b2c40daa2358e206d569acc8290d799a63cdee44c4fbdc7d91386b4cae43cd320f1b13f1320a8891afb6392b23afb25690bdc8eb4d56cf0ab3f8d65448d268452888d3684d1744ceaa9ca4a156c7c291440ed2666a294903189510ed745665a45e72949b5c23ec8dd0c4a70a6d0c23dceb94d24afa8693c863a0de311168b8c714c6ac1c77378cf15d1a450b33f88d7bd2499ae241e3a356221eec722e53212a84cc043865659bdc26e3a2acaafb1ce225c303a2b2438527839f6474fb698f323437c74638ee83538ef1f6d376837b1c516d21b6a30349c868da4fb4c818f64fbbd12c3))
(br 98
(k 8 14 0x3ec51606e111b0120711090a8e0630cfb4f9448ba22a2880a2e3a41c8b94f030de1c86f188d590d744784b20d1a6d15629d1a5915637a55c2610c73bc958885925602708a4b0240ca311129ae8f74ab84a4c04323cc8bb2479c74798eb839ee2639981b84879de4c4c76c60631d1d7dc4445daa4c467d263b01188f3474412068386d256f292b85019c88f324469363851e6d06f70a229518749309a4326e227e221bc8b7086d4a43ecd3111e681b86fa227290de708fa22c121de9334dc46d13e1e688a2d26591174f9290e527216a901126444d227d172cdc41bcd228a547bc863a1173119e4127230b84185c234a3a5910370a3a88a5321469c42e95122f7d12a49975c21a4c994828df43e86f3688f3be424a976221648788b7bc863a89)
(k 8 15 0x14f0f20a758c77bcc48783d21e7d1374528822904c35117e53936e105f22823904879b649807021646d308db4bc6d96645436a30120a839ee4a4f720f81252612c837e6437ca437a0a83da48a18e9f13f2d5644993f29368b4c0c228aa4144534dc4e218e4995428d144f8de276f745a4ae1a88c71266f23a82a2c93bec63c5e0231c5908a94880915052a99534d7418955b490331ea3711266d888229db0329e8bbdc8b93f070e14f9fc5193f2732b192667d90f3edb63cd163ed3e9b90822a6c4dc0481a03451663fa4e8c9514dcc44c4ff1d05941c398d645449034dd96206ab097c0d12c713f449cca8994ee0e6454db85321dc8f2644d9a4599064d88f41e3a1ee8f348f740dc2354c718f29386a2612067d90349c4434a6e479038dc0445e627da0224c8f7b8fb679c51ac9)))))
(br 48
(br 86
(br 80
(k 7 9 0x1a463ca4312c2768cf30e8a1565349103828b733e3a6d0c71fcd20fe8d0f746db430d8e692a87db1cb09aaf78e8cf0aa59bdc61c0e8b350639441bcaa698e83528a5116e619a66a4f467db444c76223bd1711b071168bc3c63bde5321)
(br 68
(k 6 11 0x23494d444798e8ec44469da9481d4d6235d0c96d88f7688d8e89db1c5b9e68f8887bb1e53210f659073176222665258430d8f218e89481945474db050d2444ed2a2db39d8e2226915d6e95)
(k 8 13 0x5b45d20290d1490a231d2e42dd1e40d2629c63a6c6a30e0a69076adc5b8bec33b899b3cc346c61a3d06276c324ce695073818b2b69295b64240d818893580890bee3a203350e6c0a632118e31a9236c678c6831bc7f909546388f3dd1b4189db1d0f39a54d28d0bf87875d2461a55358291d11d63cd5f626b372ce0633cd517e6f7b859059b690497a5240e6ab930a416922c92a1fc6ac0c5bbde6b45a883fa6b050da30ccf4aa6afb0c79b967031668197ef79881adb431eda2d0c333c6a31d2a690c7828954d5f650e07310ef638df1d888f71d66520a26cb38e9b46399e30e0a514ca40d316acd432a6a4d4d24d68a16ec78ea560299)))
(br 80
(br 74
(k 7 12 0x30279ca481c44c0c1476879e353994a0a3cc5cde65318677b68a3a4e3dd6f292523bbb463c4463cd7526916e31e6a33c17a0e8d949358287376903889f47b94f1ee87ca47bd84a61cc3796ec7838cf186c73b8f75f4839177bd8463ca6571d10f9487db3e3a4046735c63bad0f40e0b45)
(br 62
(k 6 11 0x11617463491866788d1068291a512028e9a4469af2963cd4a38ba3dc8d9a8619445b9a63a40dda3dcef1da8b1de5222e2321186589b46a97d4a4ba31d299a8cb43ddb0d)
(br 70
(k 8 14 0x4856521aed0ae638730a90d12ca5051ded51922b90f3261a324639cc2a3cccf129296adb4778c73bc81a02b31068b909039a8a3934459761a2dd111ae59cd461bbc4ee4231e53810f34365233e42c687bca511aaa036d128cf8288922223e526d1aa67a22585db2115594a7280c3490a7280cd42a6928e3cd9241cef1eeb31ee8b948a75b62219c44c4494c148a3dd391f619e06c94066a1ef291ef3586954378837d9ee829de325163dd6631cef1de149b4598d377c8444cd42a252c72c230dde599172118f490fb63cd4ab1d)
(br 46
(k 8 13 0x1ef2b187071da9b22490aca769aa4341535652828c931c4595c77854398d50524e9ab56da2dced414d5a2904c2b024a6923dcef9089b869291de829b47bd243b5370d1e676c86da4a44d96e2dddb2111749136479b419d370d0e8b331c7bc844d9df0d1c879b4cb79a9a48b9ce3ec449ef211ee58d2477c36522c66a19e3bc8b44c85494d622829547ba1e3eed23dc899c8f74aec24f62231c8391e454143be7288eb4da0aa8941cf71127722cb318eef90867bdc77b1e921f644b1e6b1d)
(k 8 15 0x45c9719288a2c58a3c478c43b9ee256c94586f12cb74450e4506f22ec8d75452033d348cb23c7223ca23bc8b8e90722ef79490388c8434e024048b81863a2def352c241e524a66b0d20ad4b2a2dc8f0f6478543518f050e8451e729416da23c64b1e6a324349970d08ac704a589cc82099be88b2916f3519eed5c9350997dca464a06ed0cf2dd8e819df05a2869136b1045a658e22cae5c835add1e3891488992264b7349623516e77c163a6d)))))
(br 74
(k 8 13 0x3ecc691d2e9b47f4cc3e8fe45c3b418654c93515d0d2e90d3cc9ac751eeb2563f88b5f5e70326e43c8bc7443cdd453290747adc4790544432cbe063dc9ba1f059589b4ac759ef611378e99443de7298b8e13b48bca61acb23a20e6619c73434fe4ad174361e3ec8b4d50d45deecf101d6931468ba23dad1564792fa8974618de8dd090351c4ad173b18e9cc5efa1d66922eb10de5b83723d564e5034873a23ce725f01dc9313cc80ce4d2e19a91b4044798f0743c21dc2469c4878c390a2433ec243e622dceb809a43ae563ae6a3cddeb18e89a9f447cc49b9df1d1de107174add68792b81b845591e157310eb55d84ba2acf3a3883378e19a9a498afa3873a189c48eaa28982823a697d9de83b1c28d564dc4dcc4691f51a43d3358c0e22c5)
(br 68
(k 8 17 0x4cc4c93647da57549430e0f3d20e81d4476a6aa895481d14b4a42445219e843c868a26e731d1037090d0f721a29018eb6c81a1a35a0a20682b868a15c38a4c3f8be7b2a9054443dc863a8b18631d46478150e893264818950500847e069923c47c9d1923873a3a454146f1a4873f8f31c28ea4c87388eb28c23e428b133175b9b4aaa520438ebed0344c4d9a64241ea210c4cc0e2228d11434888d3033691b2a221a2703086fb6da3440dc240c998885723d1136834a069b12e5711622a3c81916ab9092f207218697424b3b45c81e557d709611ee25c8f81b866a384ef1c287a2e0a1cf610e11f6c9458ef218e89b103d69b41b4a38198f351a6234c381c8622c5)
(br 76
(k 8 14 0x21a819c4475965f96443c5e1de020fe8e9dc5f1e86919670c3c59c745f96701269310cb98c3c34e6301474e217e7bcc434e63012cb54808eb2fc7bacc75a3dc22cd0106a4151938b868a2ce3ac91da8b903979173dd0d948b129c3bb4c4bafc59b3de645c3fcd43dd6329958f73ed032a2e16487d9e7614c63ab9093405c21eebf988cb8e83ded29e8f740ea2e130a869814be021f6c72cd03a8d1488a031d649033dc3d92647c3d1d588f7192679627bd7443d24384f71163d878b319e7b22de622d922c63a6d04263893649618ecd4818f3475de595c994818ce26cbf9588b3861e8e880db49ea1a11e59a8b851d649012db3516db0c343de62596aa3423cda86a32386a2106220bc879c5625d)
(br 70
(k 8 12 0x31cef40c8188f2cc4f4710f9084b20cda5d103639bc237512572181c443124d9aa0a8e84b1746f70898c0c5920735889c437847b5441b844790711368fb15731445019a9112ac63cd6926913b23ca8c6d13838ed545f6484ed41c63a52fb1b7018788b88f7dacc7d94ec717e5392b70865386a2436028b7b8933dd013ec7bb1cdb1e68b758ed434a4c05112329aa024ed53a88c4ced11c0954c0a92a88d531e236d09b29eaa1b67229ea2e12024354e4190d4d9a606c921e186eb2525bc3cf7778eb26d0f4589b1363f9471b1461b54f3707d519d61c666ab0c622a924ce6a18cb28f819514a426c8320db487a528cb84819de095167d08232d261ab1)
(k 8 15 0x1de8f12e55a2c0de8b22e8f22b141bc873b847915356da1a6510336d1115c445064598c874b85f9ed3622d17499b4819161cd36498ab24c8a3dd039a96d5161a5d07124c8f3edb61ee5594e871ee6197e9326c8f778bf28a30d3547d8c65cdc499c44994687818a320c41946f72562dde624cb241bac20f0a2b8e636c93ae88fa48b30f4582da6c8f22c47a1c4db2c819d6c31e6cf8686dd1c3fc5c87ca46dcd418cb71de7b478b736d1643d0e4b845b5c77a623bc8b909648349b54878f758c74498b7106b19ac146b97e31ec231e623bd0331ea2ed08fa48939488f1b66d18e81cd6c20dab74d66226a93909a5727d)))))))
(br 42
(br 80
(br 74
(k 7 12 0x65ac4f72ec7bb3c7f19e9a8738e8cf468cf8294533d0da790d40c63c16c253116619057d8cb8b8acc44639f7352b2a4c173218e87c145dc0c8ba6af7b0870cd4559869cc147da0b1da286f2ac2ddee34df73921e7dd447dc86523de1b2b0d32ed1e2ec835583ef1e3e91646b3ca71fd8f071e62ddf6758bb819ae3cd1720653b85a64bcf729c7f63846c343dc6eab10669b1c5d95d9e77)
(br 70
(k 8 16 0x585290eb948cf5cce443e3a88da461a562e5661fcb981d44929554f6d240e72384b3a88aaa3a40e7b6918e82d47a233ec234c67967511377b9a78194dc441d8e458a78191b59903324449dc3fa2c8dacee3992c204b9eb8511b4833b1cb3a8d74566062e54e808d77b8b33fd242258e40606414a4913810c8c9206e12071120eb0c76d20e7171eeb33bc70c0e7241c7bcac67acc4458703a89b4538fe51e021fcf7b8999355925b4a79fcb6a26222e33d52430d1267d863a45cc91f67f18ecf20ea705d459174195af794c843264233ea2828ab1fc61a24a7838775a455bbcb3698d744c478c345d8e8918699ac463a42a7818f31cfb51168bb54638c990ca5ef3508321ef321f0721f01678f33253529f2f1e7173f93508ba794c29a5e7718f075389ab0c61b25130d)
(k 8 14 0x64b1c8b23c638ee3fadc638c9458573b8c73f9bc45cc345ac46388318e5d2289b36929868b133d3521a4591e6d2b40e91686959474da56e043211643847a2cba45192619b422d03998efab861c0e8b351861fd923de529ac367251c6f2dc8b96f710feb8b246796f291063f96631cee779171d19e3fc4440cfe40d4e39def35909a411ec71ee778b8f792883378ab19e589bc65a1d1633cda0f3589568b1f65d82f35a0c5ba3c358fb67a1cba7122e1cec91967dadcc0a42c334844586691356186b739358b89e30cee8756887aa2459ac515511c882771925b9b45896e438c331ea2206c39ccd46191d1dd6e23ac34386955c846998e9490764c34ba890c61ac8b55863cd4b74383fb1cde22e63136ef589351036ada481d45218884595c229bc8198c63a1e0a19e82b1c6398c4499e439dc6785db3d5643a2cba7d)))
(br 68
(br 86
(k 7 12 0x12924c1cdda11ac7208ed47431186649a4a3210872e9da2551ac085bb1d1d908db3242ca36a22db350be39a348225c93242654539e6774866a8e9a4ed1893d252324d28ec847da0645d44a31118e146228e91b01)
(br 98
(k 7 11 0x43cf70ef1708b799598ba0b0310f79887ca60a8ebbc818516487d82d44b0ab220619c08c31039d8458ea0a8bb490327694a2ea2e11467798e40d05a890530aef146829de720ba93369291170518873bec63a2d174a9c43b98e31c458c6e225cb240c16eb56927a311c263d44da544c74ac4487a062528b6488b8e873c0e2321)
(k 8 12 0x43d1328a23e6f013ec32946234bf17f358d8a72fc92b0c47aedb7030fa1645f25751495862ed6e5fbbc1b68f7785d4942eaeccb11ebf8190329c978b9dc6986b5445f1d73b10eb717586414b3c0cf722efb65a543985d0e69bc0c2ebad861f45116d961757e8b07630e1a54c83c458e1c4a31f6b72b9033b451bec20a9d0e0b6a70e6973491131c44d8ec33b4369b6a306e9b0fb90a2244428a227b518531ec71499368b328e12c49b22ea70ae6d14e2890355c84539170d2e8e14341ce0686b6cc09c20bb0788b1c4b9dd1ac9)))
(br 74
(br 56
(k 7 10 0x53176d734c1f60a459f622d0f8bb2c2ba2e34cdb2673545f3a34a22cf22245a2e1c2451ef1d0e655c14889168b8be561eeab0d282b1c732991735a889147088b9a6523ce225d29f1d11e94c160e162fb0d28b1a7171bceec5)
(br 88
(k 8 14 0x1740cd971b176ab1032e8a6730e65b91b51596651ae9a8cb81a3c82a1e2ad615170a47505d6887c5c70e1445f63ad105a2cd73a5b5451866dc76924750f96ce43ea566ba1f5112d478fb0ce451f487bb4338ba196774797132e745b596415874926aaccb67267503a8944339261ccba17414a3c3214481cd4288af050a255bb43b8fe5d178458ceab07f2e929879cc2e8a63ba3c8a1ee771d71b2ac731945b9768f2d8570a6651cc559f42e8a68b21e5d9dc358e630cee8f9b8c48785d43cee3ad0f0ee47e043243c9996e23e1e7717679a2c6222c33a1c8bcdc45a0a21e6a16f3506f344785b3991465bb672690ca194739daa2458732ac81995960de651ccce1d63fb0c81b2d1e59)
(k 6 10 0xc79a8931f6a2b3e3a43c6394653211218ec04aa8b718a43111ee9496d1460a20c7721e207550ce6494e04479573970833f031d0df058090f181aa8cf8e8c622c5)))
(br 70
(k 8 12 0x9329c6db3c33e42510b790c4467c0476823a4cca29e1a35465434b4a9219703312090321a4d25381207517091b29c7bc3602206a71c29388859a4c3ba9c868d590c0419ebae107f90c44d2c90933bc3ba9e520e4699a93522e7d94e33cff2920829c842993481929dc87b1bc9a591954bc79ca64241e72697088196469206ed18e1ec82165c2930b224cb7209fe224d5390c781d44a2b9172539372e48a4a44d916721cc774a4b909b819b7022e46d17335889031378197369236828f35cce479d469223c80b6c3686d3bc0c5fbbc721b45cada8eaa3492887ba9c5f994459373d83dc0cceb920645aac0fec31de0677a3cb2b1)
(br 86
(k 6 7 0x1030d641a4c1946247642889641c8cf28ae449867c7449ca64224c61e046792631127218884db54c0c760269)
(k 8 13 0x26c8f09336c5c8b9f61cc8f6d89b2fc973bc0c298c57d89326e2eef21e2e91741606415171366dce90347481cd65a3148f8885940d351466d0c8bb40c4ede69ae749acb4819d711a887311e8eb1462976728b13621e9b0b779a3db62fc7121edb0d635d075d98c3186536a6a24ad52ac8a38a6c5f90754ca3444c658cbf26b373ba3c5194e87818db4a46ac3ca8a72f30c6d720e53964878f75ba6c3ad865b90f4994e8705d5d8c39c9ee8f778570da114b717f359c92b3cea25109b6a82f29ce618c5d478bb3cd56310ab9a9512ed39229c4355261ddb629c8f888cb76965164d4391a149877966532112641ced2cc446b8fb6d8633dc328f659778ab2563d965164d4ef47ac40b2ef36d26478db08a3da2c8f58a0a71063498930f6311aa88d449ace51611707156bf16e7747945727d))))))
(br 80
(br 74
(k 6 12 0x45e066194c61cac7719e2dd761f5872919e618cf958f72bc6c2e91a174693b9032bc34469ee3588d538993fb1c469ae638468bac3699cc3ccbb6182b9dd6e8f)
(br 130
(k 6 10 0x7998703097b2cc381861c0e362cd0f9495c618f330e06731f643d1a27cd61068d538c9264e72dcfec70c377a068f)
(br 26
(k 7 10 0x12efb3bc3487b70c0c6499ef71ee3847d819de1e6b345cef1c3032bc6c6194e324c345ce19b8e73243fb868a326367313e2c4e16987ba7c88a2d9e40c3cd174f41c67cad92b90c91871d107071c2f74059e106c333d4e32c7db3cb739cfec7)
(br 34
(k 8 13 0xf30cf7bacc618fa3f94630ce7a2c0cef08b8189abdd9e2dc891da8d6988d19e9b6588d1ef2b16e771ce8964c347093e22cfa1787d3bcee28cd344861bec59992f79490332473d144691677c74779f636235450d37988d1fe06e11327d8695c3ed9e324cf53838b3d16474fa41c70b3d1a40cc90a3709a67786f46b0c20e3a888f78badc4d946e74490311a4fb244cb3c41adc4db9cfec719e4c8cf3ece212c6327c6f2dd0622c993e89b34cf61e67b8537db3c45ac4698f6a746ae473a2e31d1a45cf33bd6e34c8d5148197676b847694e6908d44c75868f)
(br 10
(k 8 13 0x146890c68b0ba8d17622def291ee1c2a2b0e0633c7b599de1ee8b0cf2ea34af1b0993e8c322c77235c20a45d484d21928b186890d28d2bc342c5961c246c0d8618c8d0d65db8480c742396f45648176d223642c32dda6731863e916469662248b235921746f1f48b2366e38b1c6491a41e8a065290a761c84d21a477adc44a6465a35c231e3a8f1a69b8c74c8570f663648691e8c91488f268e14d41913e63d4467ce4a2b9)
(k 8 13 0x1bc2b8f654442c92c2708e1648c99484b1bd2926a64678c3708c9192399ec82b12b20c8c9909a4ac894b84624a51111ee1a88c390944384a64d8993b864c3434c6c7622eb1302691163fb84e6264c95c8b730d1eed1a6998b3519111f6c9638c92c29916281ec46227c8f09f10b247ba06b10cb23e0699b488b20640c9a33c6299206b1206c91723ed03a2946a2144c990cd43b6522dc86c84d22245d84230d1f691622ed164d51e3121e8188964d45c25d0730ca4232453c847bb84ba33ca719e70d442bc84a219267c34699967313e324f6b931c828d))))))
(br 86
(k 8 13 0x14e4998c98c644fadc0c4fe5918e19f35a290318efb0fe9321ea71aaf7126465ee519888b11d0ce046a9a751808cf0c73fcc46999e328c7b0c76229907f07f8287f8eec46241441c091d7367224c110fe5387f7d99931c77b5762310311fcba4f60a0c63a40dab818894935414c7461935474d5d88c461ce60214ed51925b93b889cc7792b2922e4d5868f909a4678f740e6233c67b62316043ce6b518884109f8e9a642b90d28e905808c91764289)
(br 92
(br 62
(k 7 12 0x1cc39c3d1d1d69f0b2a31de871b634a2c34cb21ee9918cc434c844d43228ea236c8f18a81a7c6311135988bb8889922c4ccc44c93f1118826606d5207111f6ed0de768f46d99e59a88a30fe9f9c9444f88b23c67a5daa36cf34c89919f4f0d74fc1e2271)
(k 8 15 0x2072517e4bc5c519364bbec7ba0e5452e36d114d8f751a2c9a8eb888d516ef7989251f7111c23ae23610fe7bcc440d62708eb3ec70c0e623bd0388ec46240cf71a67f1a181ac470a07611622cdee2fd35818b17dcc6d233c81a8e9d8ed8ba52b11c22aab1aca52712da38cc46787f33ce633e9e4fc470233c67a5e36d0d94b5488bb475903a38679c3ad2075d4361e34d031a6cf79843bdc79b3c7f95ea43cda63cd7e3ecf7679643f8b71fe6221c7f33ce2888ed70b243ce5231d0388d56a2990fb3b622a48ed2c47327ce143481929388670214981ac4818e33127ae1b4935384949c3811e74920676c46a20e38118a695267232453ca475c443fb847d9c6428d))
(br 74
(k 8 15 0x60463819f67bb2cbb286cf20a81b0c3ed9e61ca434c63618d33dd9e4bcf73ed9619cbb1eecf176c32bc6c4a6ba45cba43dda468698ed65d4c83b3c3490e77234762ec76b2c5db0caf0d27230d394349ac6d29708ed98882a6480a6a2249982b0e8a1445916f3721ca29c461bb44ded2998e9946d8fb1a6530bacea227167843cbccf36c87c5d96174991322ec0d867325694851174578d85d32ce61c399063c44b1387020126a9486f22dc21be2220f29237112aa98c17021cc82cc4e129311cc8c45890740c87a07790ce828a5c3393482f22c87a36638e65308b3991f07162459dce21a5291c238a2245caf1b116c70a6389cd12c5)
(br 76
(br 100
(k 8 13 0x4785b590bf02d14aa8cb2cc62606da2de8a31d0318f6d16745a8a3a710f79e91b3dca5a77039a8f723f03a29032ce5a20ec72070d21a8f21b45ac98140e323cd2b23675c1c83c149aa3e5159659c0ea2e11c28e87f384939c3810c90525e478899ba36e10715266b45a8c047580aacdee2fe060fe7da0631c086340cb71ee81b847ba0671b492b3ac97c0c80a075d20618d247b9d653e0735a8cc424c8da5a891d68f7088f989073ee3b11)
(k 8 14 0x27c81c5cef1ef290d31d88932ca2afe071b10f818cb6989b45d9e1c280c0d8673016818a2c0c6e206cb31903898fb40c515965151201c08f332c65a6e5fc0c79986efa8994948356c46256479b0ccf1dacba8c348790f006021948f708cb5895921e7bcc4e21367f0c69319681ac43f92640d6251535b88cb989c6d220a9322eb14c49894900c041fccf259b631c73499c70240c87a3acb33c3b867148b22cc9ae10fe32cbfb89c42ce1e32c93828cb7bcc462197032067999c4d92f659669f21a8199f2b19663a1a0fe70a6232cfb5d16695e650dd4870afc7a2cccbb8c3c40e7640e6a6744d97c06a2d5))
(br 68
(br 98
(k 7 11 0x43c7ba071b2b2651cc839295670230c8f22ed2206931bd25207812072da8b847da4a23e2e2c516710659e881d656dd69374948f31ed218e479a47d1889d94703186ef31ea31113723dc240d9294847c0e2321)
(k 8 17 0x40cef115051a661ca436d7e40c8d6199640caf1b0a3819cc0c96e0b5761d69329c94a8d860b45d1cc4a2ecbf30c8b0d17694881da461d45c24a49b196a33e93332c9b9bc81c9465bb486a06c3a286bbbe3a652324a56e4687bb02192069990d41d8640dda45da441e6b5170845a1ab70d24688481a1ee190893cd4d8a36021a5298880dd271718efb22ce24d521126348c75666a48481882e146d747098e546b213e4344efa31d1a2eec4545c379128531c48b95c61c348691738a4c2b98e2361aa30fe4751aa710d4692634a3c8a40d1b12e7323e0a24d034a463cf423d87510e294863da463d45c3590e2908b702861a7dc34528a6d9016390545c74cac9))
(br 70
(k 8 10 0x23d5935481b8482ca481a4a46d167dc4427ca20842093e70a0201c088389b23ee223f0ae11c3019c9a48686ac8482055b9708d5524acc348f808410ff3111ee14762230281c5c407028b1260abec629e7113890110424dc3390a76a8a7a9e1a4351f2134b2428e0640c5153931474ca26d1712f373988ba2cdb3bca49010b6da4ed492d311989c3038d82bbbc879ef17948712526050f9caa241082193861ab1)
(k 8 16 0x1766585d91432c8ad515c73a2935868db3ae5220acb9b8d53ad294347341a7c0181794c622dc722fc033d8531eca2434533487b94c6706618872631a4399443edda5b8db0e46a518b7a7c5733e948a3cc6945cef2da6c629766d8c51a65fb54731765fc6c5dcde0631482b5482a2e7bcdc7b8af2946dde5fd81302a8adcbf9861f16f5328e1a930238be9f24c7b1a40c7324d67236ea25118a49965aa0c43b8685129c23964ae14ce68b1aa3da1a22c75bbc3fc0c61c35462fd4e40cb749a1c419260dc43d069b25c5fa4e2e3cc49c0c5fc5c4190e2ecbf499164a20c6b4347328c2ed0d2d97e932067b903398cf94a364e61a9b3e89b11762cdc1953e34d372946df624c9b2063ce623dcfa8e8cb1ee9b24c321f493a8b544f92633d36730329cc351671))))))))))))))
(br 99
(br 78
(br 92
(br 134
(k 6 8 0x1514bc3e94f0312ba8c1c8b92181b248393ba8a6440c81ab33ba88c09d522ed20eac8db1b707a8949908ef41d4329)
(br 144
(k 6 9 0x9cc5d2f117342a7cedee13ea7286ca93dbec5e064be0ee10a67588d539de2bae153e0e19e99d3ca7cedf71119b4bc9cd4c5da7c8d8393b0eab736c50b25f627d172a646b2445b3c49addef29)
(br 164
(k 7 11 0xcf2dc9399f29103a7bb49d8c994d443ee5207f34bed03768629a60a3ec7da06ed19e4d96f0530cc411b2345d92324752068d82a447d846beccf948b782a8453c821d54227c46b6cb711a10bb492055992ca36a647d9076d89b648fb5b9a4154d232bb462192fb40c839db3b49c81baea211adb09b81b252311)
(k 8 14 0x1695152914f41e7641d0a81ce44292b8189330d84819da32529126ed30d4440e464bd2364834b3e5233cb782a8488819493113487da1455122656490f3dc34a2c81a9c49a071711b33708308d4488710ee613495423522657695520e772155910f30ca497981818c3612765944cc0dc3510e18ba0a1855194a848193b2770370cc4208d2cc837a14aa9a465248fba8c448b5d0ef76aba4a47d86181bb6a23b46d9da8d4895149c81a0edb21e83b3ca7bb47d8221a59e2075176d7622591224f49da07a91ee8192b45e0e7529e46e2f3970869246771f634ced1f122ac9512475a24531aec0dda5a53910370d4481cc431a448ba85920c27d830d760f3b1f72d2a65b87146a865213fa892b4eeaa98beca9a870722e235da1fd93031f6a8887a57514f60f990697d88d1160e21c9f384c981d76226d))))
(br 137
(br 86
(k 5 8 0x9b48c9d9ce97b244d922325161028ba7850a6e67050ef409ae2053322d372910e1b52299)
(br 89
(k 5 7 0x267032067db54a3a021dc9197a46991ee73ca44e6662dc917d847b9d164ad55206eb2453305)
(k 8 14 0xd5384a8a6233e722a2fb2a2991c28ccce8e4fd391c28ccceb24ad31a9c142ab5d7086f29e9f819f64ccdb838a8d3d1f1f73f2629f82ceca890520e6fa788328e546567d106914c8e120683db5434666692cbc82905a78f7435329284dc15f72318a77932868e7494aba0c997b89dd3c8b27695ccc99839513ac8729e9b7dca4a784f9f6066d8a7c0c40dc3334965e918a122c4fbeca2893a3a762ae5f3382907102249b6a8a4253cdf5d22c83ccd2519efb94aec4c936284e70e7878e186bbc4db6e0fba1208e736932f71024cd4296c1e52494ef404a3bee4623c871c29b29e43936fb0a1949b7079d899c0499a7707978aaccd5d0de4592b3e95d758754d9c4778ab26dce1567d49a3e81116c91593474f3e9397d92f1c33999a844789f1b4fa43a660ab7)))
(br 147
(k 8 17 0x9938498922546aa1973119ea11673211551584aaaa2910d79ea870a2ec46acc4ae7653e2250bac9db5c5da1c8b9ce45e9e9b30a91409173ac73afc3e91fa991124666bb1aa1972b7399eb310f99966b7ae83b1de73d64509f46dbaca9c5d2b051764d8a777c349188289988adc99b25d645c9f6b8cb1c24cc8c5d9233373c046793e29ceb1b69119e9b888bf2dca1a7e5213f431b65da0c53a8d339d8aaa76a9b6c88b4cbb97c1c5b93e45d924a46924250ab444a46bb438db48c56bb491b247394305488a4c8d3b16eed1430522e9188f5d94ec91aa468e764ca536fb)
(br 107
(k 8 13 0x256ab4345192625693708e136e1a24c9f14edb81838d44db27ee183cec5989b7ba1e808812449dd150d1270f768bb20687d3d3321e40cf6a77090f64c8c3a93e48dc224daa648bb878b386a022ed3383cbc4888d11ab304d1ed6656b54c98189f2cc59a92d5206c98088d83c5c9d91a4f89348daa4eca7709924acef87871384db3261a17cd329f2f27c49afc38aecad83ca491a362461e46e0e236ab2fc48902ed3e877cac87a3f3b27d1628d233ad072fcad10f37ace9e3bcdb47d0f2470353840acc599fc988a4a0556d3139598bf2ada62cebe8d13f5990353a6e2f05)
(br 152
(br 72
(k 7 10 0x349ee26487818a1bdca7c0e76ed23e4988d36cc981a1e80cbc1a5aa3ec56c0dda26d93170ada18a72ed36136db8089b3260640ddf111de8c869234b21a4c91f77136849a6c55bbc6db1481c65023148d1d636a6c95bbe92193031dc4d9a52b05)
(k 8 14 0x34cdb21f01176ef1a68b9298d855cac41a9e76f714fa394f97a76276ed2ba7d4cd761932f45ca397ca78ee2ee333b53833cbcaac5ca7ced670314f978d5948cb3262e2ccab25edb25ec9818ad2ac8895d8badcc97d9898093b257333bc54df7370fa4ccbc4196e5587f568ab53c5e0aeb156538f70f6519034ad568319e5baec5d8fb679b65bc3c5baa6384b72b8fb6a8f740e5e750cf43df67ba06ad1b62de2e82a5f014088d24c7db3c0c4ea3391180aac49833955f632e1e3ee02b70fb40cea36d2f8090387a9c5b9aa43c61828fb416522dddaad1434cd9e49aecd2384d50ea87b3c7d87bca6563ecf7aa8fb9c8fb80aaca312b7d8ef338fb879174be02b71f63ed9e49aece243c4452a9093f349174ed02fb0c65d8bb97c0d929b))
(br 117
(br 100
(k 6 10 0x4bcaf92f419fc8f9f743107192668ba6c23e66bb13e45cf712707a992b28f4f11737918fb26e86414359fca1cbc83a3e66b70f63ed513f8994ce8623d368cab41fd3250e66bf)
(k 8 13 0x6f25e0b3117d92f7bd1c0f64fc8e8ea70ea95acc9d9118ba5e91ab495a220df0397a52bb04ccbe022d703a388b2649dcceaa1bc37cbc37c5d662aca38df230dea3c5c83a529f5387782481a9c9da464be527d0de80ccd76e10f73565e4ac5560ee19494f0717db564648c3496f5b646526664a6774725699a5f011f64c92f99c1e2251ca7cac4fa4627e52fb434a995a4fc1e2eb708bc46aa29c55b548d1771113e48a660626495c4602db13b53887569195d897cac95aedc24dd2928e7f1295468e4f537aaa034f26ebf29eaa9328bcbd5651c99cddb64a52f4f92b136598fb11a97cccee8125697a024f9c49992646a845691a4fa656f05))
(br 157
(k 8 16 0x53c3c87a566dc143b54f9594f2ba76cac4fa3d7653ce728e97a648cccca3c5d6627c5466e8910f9b9dc4793e5757197cf4a7a1f1953c0c47937484fa4ad161072b47d565b8a1a247725e90cf54ef7155151af93e97a7e20ed64fddb2b08b39559554e420e5f0353c1c879668b85fcaca1d1c2457656c3ca1cbc5edda97c9476ccc5f9567d15659c5c3262e3861e324bb97a9e064ac49a4453a5f212e251e926057140981389425c4691c642d5176e124240841cacfa2ee4a2b51653ca5ee36cbf27aa4c0e0a33c38a4c5594f1b122555563262f032069690f94b6c498fa45a2f2b8394339cf741caa8b392933b9b3c5b8862b4c928e44aac9e4a55167d3c67cfc5b92b8887d9486964c3c1a55a59a3df69b)
(k 8 15 0x28497c1c959dc9596b2869bd56064ad237b888cae0eed23682a5e20e524bd5125b23a794708a90ce5da7d1059592b948f791a2c41aee2448ba792b4144ae07232fa6417d4726e064e5114a424cbe0f331118390f8f888c1c83b4e564159641d336d90f1cf0122f053de46b72064bdde43d1e46c43cbc52def292725454397a5291d3cfa30aae893909a47b89f81923869c43e90686a443ea0624d0681768ef4443de5729136a7c8d161ce5f1ce81ddc77a1f4f1269b99aec7391e45c45a2ef72064ae2f9f2f89340c8b25f3325655607174d923133918e75968e1bd439793d8bc0c95a5e4ae2ef7a7acc8f917839ee3deee22247e2f0322f07246f72f907117658c932cbb0de5d83e5f03055c0e5f3325e46a1e1eddf23a78db1732246d98cbb819ef2f21e11b03779ef2320e5553d81c5d36a7))))))))
(br 72
(br 80
(br 130
(k 8 12 0x599fc3a966ef093619668d1765993dac8fe19c8b778e11c4618a497e54979f6a21269bbbe9231186709517791a30d27176ef14e8d9b9b5648779c27524c67a3566389b49d9264d864c4d5659895a27611865c9618999eea24ccf0cf46dd4779ce89e1d162276120e73d6489ce67e56523145709af031f683cec6495a59c4ea218659d84aed44a9d2483a77398dcd475a3602e5639c43baca628cee26ec326a53aae0e95)
(br 136
(k 7 13 0x28e287590c74f619350a7ba99c9e8cfa492b1b1564fa2c67cb63a0c6892349b9d8535cbec4d58630c1b5866708d618c32b8e255a88c305d61cd4959686ad3ca794f3b8dc0c49e921c4da53d49257519a97d4ac045592a26aab1d77533875a9c4686d157212a8ce12b3b9bb0c67beea229e4d5124d576c39f817587352565a33ce111a4a93b9bb0d1707)
(br 142
(k 7 16 0x166e73542ad1b379373ed3c8da9c59c5c354ba10e34d8467dc461993212a92d24255a18c91564e354c306761dfc2acd261255de1d4c93f8cf484c94d859b9c3f8eb390d26d19f490ce7398664c851afb1f656c3c9a856cd47d9ab49288cf354d23547dacc04175866a9c21bce128735236930ea6a866f211a6ad2446cd43fa55922d649d24b5dc43ecd5b0ad2b8cd470a566e5ad711a4b4b264307)
(k 8 14 0x12702ed65f681c8d2f2865c5074da4f170778ff2320eaea1a3ad3b90cbc9dc5d563ed175387f4855ad50a629f5146e068792f8392fae837cbc7bcec37c8c91a8c3aaccda45c1d65e28e770308797bbd0786875a9c53aac97acd2ae1186568691d7719087dc8c81a0f174bd9210353c34599b5c28d09b4acd755971538714dc49a737918441d86a72e8b8c4cc320e9ba42a73e85d2e26ba77790fb319de3fa1c61cdc7bc855a48d1345c55bbc5a5532c3399686f1867d29ea28dc0ca793e53bdc5e42e9c4b8cdd564dd4f077091330c818e245df66d1f695648e139c8d90359c5c206e145d862ad9e30dcf610ce8b8e17b8e1186e71cec9818a780df470851c0d07136ef61c347d8b38bae4ea0ab67927538fefb1562ce26f712630ea27ba370312653a5e564d78bc1d1b35))))
(br 92
(br 118
(k 7 12 0x871c40c6a2495073b90341c81d66220dba8a64469dc2369e236b226cef98c0c8191b11d69b4b29919689b2bef71f63be07ad9892555622445452872d616c2812069b93140c4093f2d25e2cd44ca40c81d451a444ef2864eea303236819dcdb5d11b9c98fb083bcec9da4ea229f6109b1f7d91f27293829973231b4b498a562668aacd46073508d302759c87bc0eb221d59266a30d)
(k 8 13 0x9aa64f710a8fbec469ee7da0f1714fa8a361d4a77d8750ce9383c444dc744daba27e9ba4953262759ac14544266a3359189dd451b88a1a4d53f1763ac8c4d53b96a3f1d0652b4ff117d89314e4992db0a431d26f11838458ea4dd244c992585313acd60ac31328889bc465a276a726a99a88a38d8754bd1709327cea4688d4ccd4b288b4fc444dc760e1c4939368110f5d2be6293f4dd241d5924466f358291140c56936a703f3189b429d44691f4453e7f7db6c6291d27c9bcb4fe2668a265de5d46da1f3f1f68b46e0a27d131363d1364f9fc89935a8cbd45838a2c75eecf))
(br 86
(br 144
(k 6 10 0x3dc49c9b3de768f93b81bb47b88ba48cf3de771d1b63b5518186940c76bde761eed58fcd4618ab3ed1633c41d865d23461b547dbb6a311)
(br 67
(k 7 14 0xa289116f740461c0c4596722df71d0d3110d2988e747dee81bb44591d3b5f727464768de5d99e116fb3ae0233ced8295146e061ce9dbec76c164e30c87bed03a1a3263206409272b9ee077a8bed9e23e88bec81bb512ef11f40e6a2c9232b85940cd62a29abed9e3b48f88b7399f35525ee8d11139e0a39d6712a409242c9335122df635c889d64cd4473cb60622dee7f)
(br 89
(k 6 8 0x2ac33d57110fe30e22691ce61a04205f630cfe7ba348ea0239dee9911d1cf3126a9fcedf6256e77ba1e30e06ed)
(br 155
(k 7 10 0x4151113faa9033de62811da3f86dc9e22952063b6a25b461d44afa051a475117793130e337125e4eddb5d11da18c3778c33dd1a41e4f49105a49313dc75c063e4065a46d2d1da1eeb65fd460636c9da360fea2c323a98aaca8b3e220c69da0ac314edb2464ed86ed1237db3cee47481cc52711a55c4dcf35)
(k 8 17 0x73aaccf13b1748b619da73844c7d2f5591b679326310f544839d70121efb40cc7430e73ec8e276c333c9931c9c30c8e3b4c7190c64090544d5630d323ed9eef0ba64cd222d0244cfb558c33ed327f1b64586b0748123e81cd5da43d1b678c33ecfe44ce77ba349a8fe768ef39ced8e9072065d13b889518193b3bb5493a0e81bb431c758630cfb36c8c90aed2e226e7626e2ed5409114ec778df1d20f27678eb19efb43c75c0475bdd32102db46d0f13b9abec8ebdd1a4443ae221fdda4d4ef8eaac475de3f9bc4d949188da26c7f9aa643de3a1fcfb1cef79aa343379)))))
(br 98
(k 7 12 0x24c575c20e181d3cde1bcf7415074591d415f640e4a36d035fa7c3d90e3dd7ea31f6758eb7099e40cfb6d903276d523a7db6c7db3c4ca3a19bc8eb11a41d26e12a2989d641d039da4edb20ecf9b881a3a9f206930e181903839ee8d90a9c7b88d81889bdc2563afb43d9e1366913619d26811ee8d2e249862166920f64d1f66540a65ceb3)
(br 76
(k 7 12 0x498f724d7ea326a20e8e808a4c34064cb35bc8932fe6e11a59226468fb352a30d38aac3ee7e968ce2adee1b48d0d48e9f4a4a3a19bc8633dc7f0c68d9ba9c24d7e13624c388c6a21d65a24d2f8dc0c0b46d205353a89b67bec49a068e935899d623662f75988309b409073b4f79aa1a650fe8697440d3675558150d46d20e0af0396883b0cce26e367b9d42691b81a354ec9)
(br 74
(k 7 11 0x20afb067bed05348e740893b9cea9b1da7d86f2247d9d586a30d288a064450310af77084fd12fb20eed4d86b3b47d94ca8907889bc89a2ce2415038caac758751fe0639c857b82b9769b07173cd5270f67f7dacc7da0e26d27a491d969073de3e1cd3525a8da6c8b9fc82c660613e44bec70c0c348aa4d8ff07888c31bceea7)
(br 83
(k 8 15 0x44c1c8f9513bbec3bbdc204938fe4d8f9214344ed074d91793d24d23ec90a93078889b4b43fd45198197454e0e4be0636c34a6e76276a195925a6306f9db866a4dc1c8f8ff0323efb6191b29e8dc0cf76b949204979fc546067bcd66218697c1c90a3efb939d48e94f988691f681b0d1d1f6a7cc49d9ae41e3a989566a0aafb15131c1e4e40d318c9b424d3f06f3393b9f877a8b0c4dc6e0e26c6741d1f27711246777d93b53c9da6b511371b8189f40dee8d)
(k 8 14 0x61c1c30d27030756194f7394391bec8391d7d8fb2069f9953626c71479175fa7c7692327df644c9b09b46df626a7583a3c7689fcd5f627c9dc7e0e89619034957ea32063ae668b8690ed268d738974768ed4987f3dcd246e0620e7f889943b4623ecf790a15063ed0723e3ee224ed032a227d1d88bec49bdcca14c7b3acd450df64fe0e4d5ef2120f0d4489dc5ced2369ac1497a37034343f87533947a887f8d8cf2267efb4daac6b89348d1b1268b14f49c5dee4ece11cf331db2525e4d84d3fb0c979ef1781897c5d1343c76c0e0a57d350eb6f2629faa3593ac7399c348cf30cea768ff171ce938f6a32bea89039aaadf6b3))))))))
(br 66
(br 92
(br 100
(k 7 14 0x6652923694d741853749091a7f43277174d871235424c89b1a44da8471204ea10243a6d7628450a4240a6c4da64fefb22226cbb24c9ddd4ce0e249c8c61c46a226c4d9327f222938d8709d470d965b032361551b518a1478c34d9516784d97d33102fb5d84ca6cfe0fe9928d270708b21d424994638532f7)
(k 8 16 0xde4cc8c8190240d33171325191a7b11728c997b9178289981a1c21e2e3dc9da4703538f741d46544310ca8ea050d4ca4c51e521d4a745c499464dc8c5191f3b2468ba645d9324ad2711818aca8e66ca72ec7f91ca43489b264ff1106150a422772d408754c91b1d7d833c744da3abb2a237861485027523a88a4e0e44435e235d0ea98a234982b0c1ecaaa424792e539a42b8d2752620c6b299136908a10c461485021172b4c8691fd1b2931a46a46264deacc75f626d2f0d226d214091b290df1d0e187840ca6568ea65ee2ec70a3a88a6c9ca3aa72b48ea5699838284ad18945b48c2811375d22226d0226cea46d260acf11d4d846ce54e186750c28151849c3d3223ca31c2a8a644d9464cc460644422d744d94e4ca0426d03498282050e90a6c46936a7102a312b8887540a65f6db))
(br 86
(k 8 16 0x2026d0fe1d622590ab135da136fb67890a6cea510ed4d89b8e8f7a298494ae245c559170519f1113b7d9ef291862768bbdd36ed988ed0ea778ed4460e4b5f680da461956311da7d8ed30ec239ced9889b809247b98616cc94d9d66108b839ef218e8c333c43bb44391d0e873469243123a46c8482810ed148c31e8c9464ed1895910f291f676d8492524cc98fa4c1482a52476c281308eb43c4dbdc40b32ae843a6d2afb1db039887511a5136a9fa5a17c75cc8c44da1e9d8cf7786734e0a26e0f8113640d058d8fb9f986221d42dc7527192eb23b1312a8ba1e023b4664ea476ea671f73f09b76bde42692b2b28611027f136cf2422060ec31f6e78e8c38881d4dafb3dc33d8707949592931d292409060aa123a28929349293a8c3475da89)
(br 80
(br 89
(k 7 10 0x3ec67a6480b551127e45c147787d9d50e678fb1813abbd8626c33c4d27739043ed0245ee251eb240cfb22e7bd659248d0f1d661becf79484955418cf418d246b8c961d460a5509991899978c321e521fca782d1414d361d64e468c933cfe21c9b43dde1fc314e60a3ac7da2e9b8089b3bdef1d)
(br 83
(k 8 14 0x10327c75b5475c148391a4bc6777b0c55b3c83a0650d3b222ef24efb40d861a6c3758c341c61bac61c74fa2adae450aa1dec38e8d53e907254b4862817082594c188bf070de772246191a6b9d6551c219d1b3ed0561c7481855839f48a3850511a6a93f709bc6b86f70c8c9395170c4433790de40439b55054f90315482a0e434eaef13983a0686a35863bc77b551124619e06e1415563847d6796c40d3e14f7ba0e81b85564744ee0e19cab2bb2d81b8483c9c83a3a8d6191d1f59f370eb6a99f21)
(br 93
(k 7 16 0x75c8d2f1332361f5614e55996811b0ea3033de5e103039188b18699c0e76e114f809493bc90c9c7d22e0e25a8db0ce7136cf7dc7422c205c3257b92719277b0df60be2563ac333e0f2916d6184dd870370883b0eb22d3074863b11206959074d92b77a4e49c9b7d86746d3f99870b0ca8aac9f3e8ef4ad1705)
(k 8 14 0x1072721218e94c2aa435b7d91b4b606475298385546e0a751033190341cea891ee48e2624675618c3759ae45d2b35c4d8fe1fe5ec9107619d72920f110813ac14aa2643bc944ae0e7ba024ae0acf2566b1071ac8a1561a8912f258e692887379fdc226c64a07231f64adc273cec838f74053264cbc89a0f2919e77c168a484e720e80cbc75c5c255719790d91a76e11f641dc3290b64fa5680a641dee1679133fc14fa19243bec2e8de64c1c6b90f012724153718dc44f99e3f9a641e864690777d247b9de950ea4ccd68113618707a190777c863aab))))
(br 98
(k 8 14 0xfb132254998189922e024ed3383880b853640cd51c3594a5d638483cec266b32f48c679f729899212044c9170110efb2f21f66e90c1e3aab0a6205f61071d80a064749b23b138394f22cfb49576475075fa7c3e97e384e21f5121cd32a3103558f60e12c96c8ede4819d7374c9033ac475d73710370c850240ceb1037091d0cde441d037096c40d0770cdcd2a70997da028187da6d9e2064ca6c48e027ba1dceb3)
(k 8 16 0x26c871363ea8ca2947a89719887d1650d80aac7d931758c31eee122882b8461404b6406f24749f9ba9c26c623083abed034092780acc41c83bb53322c1250e27f113493f40bed3641c67a4c80a2e33cd6499da9b0de8b916769c449c65560d6e11025d926c3519034441f6694dc043acfe8ca4e810de9786f2a893349c5661a4fb2067d97e9f1114867e968618d855a895130e060eee1545ee475178083fa6df6ab1563989f3ec2ac1d86a3448e108da0dc2618833981499c1fdf73f4b47dc6d36ab1314da32b34c8479235fa8c3088146cf781acd1ac9)))))
(br 48
(br 80
(br 92
(k 6 9 0xd24cca43fcd47b9331d22e40ccf1f7179a8fb10764b0c61c5e5220ec30fecf8e939272b0cd45ba6b49829d41d63a2de0a7d)
(br 62
(k 7 11 0x26a909d482944414eb290c31ce6aee66a6860a35c6acd4518ff1d2887f2273526b1d0ff0534889d1c82cac45b5c4ac7652ab1498e87582901414a21ee36c74368cf353489b43c3ad4495cfc75bde52b71128288eaacd2474a3b0e52a7)
(br 142
(k 8 14 0x1811064050e1eeb3459743dcce2dcfe8d166539292ad467520e12efb27eb3116ab29cba22c5bd5d3b4455a07f33916fb16ef741d1a4cc7dd5d3b1dee7444eb211662dc8db0c8a828c34a4ea1873927f29d69b4449324b8a32ad0e224e61fc894d8d516e59a1c9b7b839277112651335c5ba6e0e26ca2aeb7980cd47b96e4d54e404839555a26cc3414da054c3468991868d9ef6116e61ca4eb4907f298b73ec39df6b3958f729cee1d446a9c51adc39aae0e95)
(br 162
(k 6 9 0x1230e764df565055288ab30cd2187511eead1b592355333514e61a56568d526c20daad77b8ef878d783ca4809354fd6e4d49555927539353ad5b05)
(k 8 13 0xe7beb25051665256e5395b2921e14c3d1935b1fdf6325ee818b72b60b6d2426485bd553d8886abacd71665bc4c7dcec9fc9e5229d0129ed711661887739931314e45c9c9c9ee81cee6a2b49fbbc818c382b5c7d8e62adae3ed373b1f677c9c2de6a64a0b13b693d2429db25651864da1e868b77ba0f2924e558eb56c17023553511a40d073a8c369880a0e75ba99c8b94ef722f2a6928e45eba929010e67a1ae51a88751868d19990db4d0875ca8e4438cf4d9446a5aa24ee73a87535cad51e425e602324e7a49a66a43c45936f72766195a2370251d0f34bec5b937ca8c9c0c1e524d5274f43adf6112c381a036d0ad83a062b603958884526a4aadc379353a8feab0c32adae75a9e0a55)))))
(br 86
(br 92
(k 6 8 0x20a0d465a88fb20a5b2073798a6482a0636d0326a6d9dea240c6d207359890347529909d4a2881bb6921a65216ec240c5b4de6226e4281)
(br 77
(k 7 11 0x104819ce552428d106398679cd1a445611ce4fe2298cd473a544b9a63f88f20683a34ce7bc84ea30d0116cda692765993b2d873bed074067e4049da8e3633dee4751681069888e75143233c3a9b4618f7739fc73a268b2d951475923bcf740c12c056699)
(k 8 14 0x39d5127ea8c449895fa8c7cba8909a53169899326a223f3523f27262d39fcec1de7f1d53222f3134c148d89aa371f445f626a91a2dcf010ce47c8b8088b9091fa8844a7f3b2869f9174f1171d88c1c24869154be234ea156a24442ad44a3c86764d551a2867546630311e1551a2231d1ef454c50219cab254839b6236068f25cd20d388aa3071a6f715188c0d12d726a8293541482d5cee485079d9314863e1d47f819056b82672134ced0315699916405331f39c4c479514687b9d469a5c950fe3aa34d219c9523480a2d024c5511f6988ab819fc8d8d5a8a9c47da6414fe19d6f013dd3236d2f26b2345d1d23a40d0165469474aa4ac4512eb)))
(br 92
(k 8 12 0x691ed1d26a8e934818ee1c48196440ea2c9958f747d03879313863a6d0da4ad039a91b23a6d4d66241d0320e22a6a86a4c8387f819dea222e6d28e8ecd6c27508a4ae6a257351ef1d98935b0923206e1126eda8994228ee1264c5169926c49a5c499eea332833e92691ef1f1c303368730af030fe2fd464d96c22a5e46d07618f741e3a932367b89b3f88ea64ce773aa043483b8b6750873a877499ec9d9ee8f90549c75461d449c1cbf1dd4e7d)
(br 98
(k 8 14 0x24a41d332c881d1ebaab2cc8386781a9c0cf1d5594e4da04242e1559c4419363ac67539a439ea220245c290151c25966ba2cc7340898c0455cae6a43d0e404a7256b32ddd60d32b2dca3a6ab328e26102e129240c4440e03354d8e73bc73bdc4d9d6b7135708814daac89a8c82a9e3a9935a81b12555892e8f741d1a25681ceca8c8c59c5efa3848bcc498adc70a8c4fdc2a78287399d390ce59cac738e7988ab524d3019a833a6c8f8a4c04d2408814caac9da8c3b936a712b73ace3a20f554d495d447d9568720e7d9669b88a544d8991c2831217b92183c75562ad4689)
(k 8 15 0x22c889165d19439d364badc6188730cca21cbf2dcdaa32766b8d72064dc8481a050d2e89db0cdaa70fe819364b8fb2066bafc4491ec35189b41d6e1fca88d2c326c4dbec70bdc4edc24654f6194f4dc0d4e8d08bb48da29cea928f79e969aa8b30b281e14819b55d0da32cd6a241cf7554aa8da2270aaed446160241c09014449f9ee47ea2751666d236da38501151405665b94e6d1ee808cecd549a89968a29c1950381292368b732c0432a0f118e87325d1d1d675234778e1819352a27580acc2f90e3990161a8c649513a91aa76aa6495)))))
(br 42
(br 80
(br 168
(br 130
(k 7 14 0x4bce705732473498d7478b74195516e8308a8725293206973a86d46849aed014ab0c2eeb21ce2630d0e235d6325014dbec979016189fa3e9bb0c7dd4c8fcbd763ec3ab5d567d19e44d7644c7f55a2c839f628b03708fb9389dc0dae385d6a7)
(k 8 14 0x15310fd08ebacc8cca881b0ee32f0c3b898528b7114e95ac8b8d1c4dcedce1875997b247b8c936a1a2347db88a74a92530c61b9e8e1b436e8436d65ad10361dc47b86d81d74959792b25664c1c478de3e94f039db849da4ea28e235cfa41c4992b03176f72064a9033e8841f6067ba0f710dea791653c05c22e4a3a0e40e9e24d4ee125ecf27653dc2e73a8ad186d533c379137da06e7468e70ea97a3e1130335e0224e0ec32268b206a7186a79134d8835cbed933528e878469568b1567d07570c9497a9dee354c319230d27739d44d827c38c9ad95644cfe4aa35f635c24c89618b77d9952e54ec91376191630d4ee11f661b3e0f29036d3c46bac44cec29ae5f60bac314655b8497ae45dd660e11249b0d2506361956a7818fb0da4ab0c5da2c70a9e0311))
(br 144
(k 7 11 0x14e527a2511668094e811568b94e6922e6bdc493897d7caadb6e2c91ce3acb97b89fb2461cacad7d8c945e0f290ad45ca77b8bab0cba8fee733c45a92c97d94539c73cf47b9cf498096b24cc912664d2461d5e0f1d0b92eb1d7d9951871d2e60e5d4d381c444d98619c951468d64861db51d5155a32464b5d13838d539c919aa30dcf751aad38191d324d72769b7b8751f665adc4da7ab32b46ba9e0335)
(br 180
(k 8 16 0x384619ee3dd59a2881dfe7a40ca7a7ba129f599694546d2d6a87bd6492dc5932f2061bc95c1c2ed864f54f037088b3edcf3b26e96a4a4f52d7092b4f4c927ad5b892d20e81a5ae1acc5c22d53a78b729eb38b94e3be1e1d495a2e810ea40dc447e56951cf4980895a7b711aa4ad646a90e738d329d8655a044db25f64f49e957ac993852b29eeb49ea6f7116e277376188164d249d949648b730e6e9583c7446c3a95744c74d523acf19e97ccc6a9935d1c24999e8b23aa727647c5e0e47d3b1572f10e53ddca3d4c568fed50c39dc5c89a76e781889aac708bb3ed74709371729dee474738c38ea049db248ed844753b6193651d3b89dc5f7351374b4a7a779513653d876d566065555d0eb498093514f61e544ad871d25b598391d23aacb0c44cedf711)
(br 192
(k 8 13 0x3550711a648c96ac8c7093d9db9c41a0e64c5cbf93f5d6aa5fe7b051ee838fb6b4da3ecf728ea1a7bc11cfad4093db892b41d2b1d1c28b93dca9071f68392bc2a04958e92b153aacdce0cf60b6115a40c83ae31739d9241cef35c61a6cb98285bbdc50c936189553a2f070fe53bee3b491c26a83eb9e8e1aab327b598b86d384369595548b711868bd2443a0e958e86196f45267555244dcf60b0118524e8125489a775d525f68688d23aaea0495435497b92d4ed6108b5d5260e30ccf1ae7f8284696e30d0221d92fb11a5243a45d02f74348b8cf6193fa9840b0e3a115ab0716e5b5278d8c39fc140243c4d9aa26d92fb31e869434eeb2356922ae8b070ae6a8fb8e91373bdc5c9865b8c393c146329)
(br 24
(k 8 13 0x1351f683c747da1ad541464986102fb8e87d3ae0b7113d4d5ee5560e4f60ae11ee4f5aa3ece741e3a35d13257074343eafe8bbee6a2574530b554f46bcd60b612a69a8b8b0c83b263a4ddce1fc9316653a048e9f5aa5d49bbbd3582d245b94f2eca72b66a4beaa39e7a4b54510335bc88bb0c61b5505a4c043266a82a521fd053569233c8eb628129305b09294d482b1b597095518749809242e87fb8873d8489d6461a2f716a840e8b7110391896c0e5e8bd65c2514959922de0253c5dc0d0770d6439cab35606839f76129e5692339cd5899ae1770341dc37108161d266a43c228e7b8becc8c1e524fc4aea759202acd1480d54c89af4932283ca493cf60b99)
(k 8 17 0x1d57129239d0db8b54256e24b481a0f2f45eb2e11ce53cd7b89037086adc60241c819d46ac4c3ac9c83b86b21d693350fa34895aa86d9e9479a89b5e6024069247c899d68bacc149e8eb3a9053686d1733d4948a384b99ac443266a8ea1e4d51d7b89ab560e82a1a4151dd089ea6af741d057088fcd6021f76d2a71d2e45b66a656ba41eab9115583d662255439f5256cd4a792d7da0f1d26b05b091d20b0123a82adc82aac8e9ae20602d5186e7a485e6aa35e7b110fb8ea225560b611ee869951dfa911b61ae90d2ba86d86da436ab2927694a223ec83b0cd539e3a2de0b49e4844903d495b35352a38e7aaa7b0521e355f62ece1819358393f4f60b5920e828c33ac82db555c88ef43dc32920b4908a4a85dc69354f7521af3564c446aa0a176221bc8714e0aa0436d553dac9351aed5a4c073249))))))
(br 92
(k 7 13 0x9b1144db144d9949790f4b86db154e1c4c93b5354d8c48b9037089b5dc70d4d2f828a324c4993675768a31d66b6918a4d8a324c9b3ac84678313489b23c41c84eaad1c24591117e277033b9218399c878f68b20636e8e6b94f649fd4e4c43fc4410883215685112676c453633ca73852e8d1268388d3b9050a240a42c31da90907459067b518a31ed2e7d)
(br 86
(k 8 12 0x13522626df626e07310874a873cd4eb011363ed1629cda2069b1368b3a9444c48240d07889643784a936497da061d453136a73b4622523394433ce69511e5393623cce4d4fe3b52e7590843944468872540381075478fb4b89b30d2a311a69fc862230c9b1b18ea540c48723f21478fb4b9d602690624584126a4f5557593dc08c4839073ee6a5765b6929e18c8d83981818fb4389529c8b7590722daf518886dc7c76c0c4790e22dee3b6073b08b83b0230cd28ec464218c512231726a7544c47bac49d468ba1e0289)
(br 74
(k 8 13 0x16c679a49320443df60d3074badc978933b4ce2a22fd3d3f136cf398ed4b841bdcfb45aac40cf6338e724831384768cf2134953226e70de3fa4ce22ec9325a7f40acc379ae44ce616e774d9070a2e1404a7a3f110a32120586a3135819112060e0fe777d8a1a770716bba889a8c0cf770881a25ae144691f681a0f110d249c0481a0536a735a2e93182a224151d23253d1770acc45a6c24dc2a734882a0d1d2dc9b2067d8678bacc475c2a74088eadd12c5)
(k 7 12 0x1f68b0ba13388c1d6e970fe3ece75b90341c88bed769b10230ea2555352aa1918751187213a88fb0cda3b4711871132a8c466065453b8383b9fdf640c83176f70f66d93f839ee75708e18e90f3ddae4ec9320f114da9c38489c75162dd114b8ab3ec55c4536206e151b144b9c24447baccbf518fb5b9070bf03033b860e7d92144606c313181b5c908a340a6d4e8d)))))
(br 80
(br 115
(k 7 12 0x77a468b20a81ccd25266b708bd18d69dacc14d761d566899cc5b9063bc8dba831c05164044bc0c818bb22c335913b8290440dc345a88fb4367e10649c15038db0c5d93f618bb1d43230cfb28c7b9f6b722867a048d24d662ec1938a6c20d024993e4153624e3a2ed1b6190d27689bdd6e7d)
(br 100
(k 8 13 0x2351d5d47dcfc5263b2d1c294c6c9a8fbcc93d4b47dc7702172b6a8b819494547602104b718161c7692311054b6b2888c3a48cc9af5933349188c348d17474918c39fa5b5920b49c08648e9ee828f741c8a2352a604c3808411f71d9491d1999ae4529889249da0e187039784135c7bae62e177074048dbee3a476236916624e9e4ae2e2cd4e0eac345d3308d61a9e0e11a95ae44fbac9f86746b0df645d2d818e1116a2cd60b3918675883a561d606c31d659a6475a2dc227c1d587071063fa221fe46fb40d723ed031d75314e81b0c53cbe8b51)
(br 103
(k 8 13 0x990de45aec44deeb312b828bb11b1a8eb7903d519148d96c34a3b378391d106ef22e4098c59a35f6c305313e9dcac3f85fbfa962362f4f7d88b20dee1868b276830d2bb83ae47d9355c9465b89dbec929863ed355c9465456e45222ac866f211a9910646bec29a2c899f72545cb63dc3fbec8ec05055989f2ece29b2faca8e1264ccaa39520e7bdf65241cf70bb7ba0281202999a90f16e4a9a449946998e883aeca72de0a7d)
(br 91
(k 7 11 0x12f51c3e9328f9139dbdc9f89f9dc1c8693725afb61c8c89a0e5a49527e57e5a4b52b0761c74a89724d9de112d383c447092b8e89720c7b9ac7f23a9ba25f620c9dcfc8e9132d83c5c498fe2644f875618c467a88952265dbbe7f05)
(k 8 15 0x1066f2a68ea4c3deba92a7c22d254f8de3de2eb9103379032362e49acc29e3a47517809de176e18191d45df61d48d0ceef8291d23a8b9d43a87545e3afb23b011c30314f33a3645c16f20ead30d263176e1116ef20e7da3470a022e6221d4958e86722c49c6e0b790c90341c4792645c14319018884198e0a5a63aa71761bceab920e8889382a8c359f649cef20e4598d76444409d5723851d415478f08d829358e8fb5fc3391d4b5d87540d72384fb4150351de48a41c51a77034045a4ea2392a5fdf65a6031d2061d5f638603232d2818830d4c64bc449aa2256c5c3e8ef1f483338830ba4b9d67e8d917052d88ea9c23e065c86f51b84948a3708bb1248eda5519a91da198c83907829f72726a41e3a5c90751a348e8ea66526ef9b88d1f625e06779d4819ac77a4d66c3)))))
(br 86
(br 152
(k 7 10 0x7320a410ff010fe5916e510877d9ee3ec9b136c33a847b0cfe18c7f26d4e6911e6193630cfb186a71ee9b188809a46b90f1f136e71a703249030fefbc0a04889119a911819eeb90e65b9367b8fb40d011ce81a04fe2a2c326d4e99)
(k 8 13 0x40e6ab907b538fb41d9e9923a2e418c75f63de9281887c8ce70828189b34c14878c32660e225597dc741a4e700ca70216d451a48fc748ce6434863811ce3ee3b69b8a045b5a9348998e972554b8bed052ceb20a2b913e6917228a64afae226f35b0869c1e923ed4f9e8eb20e7d96cb3ac8c73221cb9224c2ada99104211599eaaa5543a4dc64cf555b68c48e869205862e4815393201c089b1f683c7496aab59b496d1867d8514cd64679923ed033a8c99aae6a3110ea7d869225a62643aa24249a4c64b4e740cfe264692e27f19e73898891a40ca6491a7c69b6dd622444d0c4a9fd0e24ec3064b316c28a1c24845b9e3aa2a0434a653701))
(br 92
(br 62
(k 6 9 0x8f20e20e069f13e9709f81a8c8190326421d464cbb6a2510d24c8f77089f264a3310c54f929267024753526b03b4a04709da27d324b4839ed4627d2e71)
(k 8 12 0xeb222fb2c2f740c17966444b681a6c27ccf7da069720688a9c8b9c555622116525249b76870914888a394815553246487e228c332bb4038109f41c7ba0e5b968fb3de3e4ec96a76ed13f3581da4768c33b83bbb4c3818493487dc7d11222690c333c0d3e1dc83a07112d28153881445034ba34b0a6207efb14f07888f729281935474839db59ccc44768fe1fcf7cccc447535ccd84621d4009023b4e2fb0ae538ea3fc0c8b92d888e307c08f71ef2d1a71f09f3a8ff0316196a3e45ced81a041d606205357d8ed7bcc49a8fe71b492f1db3b21f1f1923fc0c878633108b1ec3d95dda3f90747d9e711b640cfe26c3f9dc97c7d9e40c657694426c5329e7f7d867cae0e51c7506a7f81c46a299))
(k 8 17 0xf71d43dcfa39d3624d86a320621f03498fb988ed43ce243d0224e02b321e408c380a9c40c6949c7f4647159875a7c34a5d6e38446dc2c3518819fd4e11616c9310ea8cb5ee17e063ae4e24ce21d4c63de32b312d7b87321d1e3ad074aadc3ecfea74c881b0c43becbf0b6c1d272068898d865fa8c70a0ea89513ee22b70fe6b8d71fe22a744889146bf0937b898c6e06b30e240adc20902a746b24518eb2cca74089b3488d10359b8422d37111c2714a870a225fa7c4da22b728d12c5)))))))))
(br 93
(br 78
(br 125
(k 7 12 0x94b3c96a7d0319e48acc79c84484c58889f76834b3cb127e5227d92484ad89876b3c50b268ab912b4fa463250794bacaba3e122cf059d5d9e5ba6e222e49b1365cbb4f3a3888a4477ae4a1a6e16136cf2dd1f8284dbbc679732b94cc4af949a38811972194864c864727)
(br 146
(k 8 15 0x1d41d5af712e25c421a28e2514d32121681ae33128a899499389da4d3642e628125e909e64361e4356e1d51349956a10cf484ea4c4d240a44979164f91309b89c85e619f3b525571065fa4cb591395a2c49b6c6b9d6b385890bdc21eb290b9d2f1213a90e9195948676d71ae4793eeb44e06d51223cc9f36e1644e1a2165cc847394e9128429de73181b246d9024ec739a6872ae1a4fcdb16ea8a730d798b9302488eda4a730d2625cacc89a4e9f7b879d1c6baaf0b2172f778afb9d2f17e9cbdcc0959a8a72a4ae456487858e714facc2cdb9db5d132a697cc606b113642dae355d62e4d5a89591e486a163be2781408b944c87a26ef588f7136ef9885ca2c67acc85a2675bbd432924e50dd64fc5facc93c85e62fd2721e55badde3ad0f13677cc60711)
(br 153
(br 83
(k 6 10 0x21f0321eef10b81b5cd3222948ef709273db6c59a0ed510343521709035c8a2c0d36c9242758c94a61ab721a81922759aeab)
(br 69
(k 7 13 0x10b0ef768bf6ac9c958cb404b340d217391f43d6e42d6377b84839c242e6241cef93a6c0e2d50cf77a06e18583bc2d0794b5c888ed3a883b3d6220e76b3cdb3d9073bca1a0f0f49992b91da8289341e1713)
(br 62
(k 7 11 0x1073ac83c2c525da708ed1ae5fa06530d0eb5f8d56bc0c939d64065a416523ae924accf2fe62db10248913137317686bae28120e6ba8531948cf21accca46dcc539708d74c423e522e692312529886470da45fa453958bbc77a5235daa36cd53a96140ddb21)
(k 8 13 0x85a0f211135b9e633e0a85b6c5facc25dc241ceb94c34838db26d7e1630b6bc0c499e62de5e52479a4cabade522049bb8491828db47c932dd62ef0ea4995642e1e15545869278390b1de5b9ce2644c93bbc86b5c6ba5cb7708bf2cc67cacb290b2a92f70881a2c346bc85034d883b3c6da1ad71de6aa3d2223c779ae93048bbd9e7b5cbb45c9223acd7809e623cbf858b294233d2258c146d9af0f1ce2859e4152635d6e1dc9339ca158c2dde3bcf34064236c49a5250bbceb1af0f1c25c93675c146bc0566354ef26eeb17e9126ca3926385aa48d3b58b5e0642d2f24250922ed28a5c922b11e6c91b6798eb284aa324b15cca61a6f))))
(br 83
(k 8 16 0x87a8b0336cef13e7786943c29a44637110f968ef36e5e94d747b91943c48c7e062071f6d8db77a0447ca62463208373a0469a8479196913b97544c348fa063bcf74f481c647bd3e863cd3b6a9371df514a481ce4fa276f733c841a6ba2aef714f81c3ca34087940c6a8ea6990903445051ef431ee5590387c2c76a0b193bd23311666d8d52770b3dcef90a1a13b7b8d579c844fa16db1930d4386abdc42e42f33bc8893e85a1adb48c9c53cb391881a06163bd3b435da36daa23eef40e0a3be52d71033a903348914850d4390d10790b6cf640c93bbc48a52f74fae43850e4b496a770f41c83cbd92778d527642a2281a0435d0221ef341d92691a67b9de83a067590819691485019da4ec905734d02324b73ab861a9b2168f9039189f1e6b36a8db2073148e0a3bc50db7271b71f8889f1b6ef43493acc6b8ea6ac8652eb)
(br 69
(br 167
(k 7 12 0x64c0c7b91b81b846a99226cb39dbcc40e624ac3893bb8c85aa40c95a62811ae3be56937092b1ef0364c2c5c9e68390b25659bdcf31cf07ab8b125640bdc77bcd07a28e742c77966f341e1e33cd538473bbd0790ca47090d79895b8603231033bdc21c2ef98907939213cd7311)
(br 118
(k 8 15 0x1c4a113ee11df31222508ef9886494a924ee624922683d453924e988ef434db6912a5653138494a62a4e0462324a1a893b4c6d23867219eb935c6ba4ee12489b1c4d72e491a96e11ef311c33936d5ca4931b4871a8a721c4d708a40b84925259926270924108b2389435124f694e4db45276508cf4d90b1c572129ac9519d8cfa2cadc24b46aca523898db384a8cae4f0f1ee86a06435e633cdb8293b4c46dc9e1633e4641d3188a44194d5262753884d904499f53140895b5c91a17132169b348cf5087bcec6a9af0b4452321)
(k 8 18 0x2ae492770f23e3dcb7959de4ed2356481cb49dce75a5df326d13d8f93f2770f95dc4599ee8f9de8111f799df0d1ee8f9df212567ba427790f4ad079da6c7ba3e4fc7bcad1fac92b48c90ca495c168a19ef71b7079dae4838e7598e7444a2c2e5641db6445de4ee1a20f2920f1120ed590c9c1a72b8794985a065dc3ea176349c9b77cc4819273bc8796e595032b1b7038290f2dc93b5495b8616204a194b5c6a864a6c93ac5ce4ace71319589390bdc87c0dc247d13162599922cdab3b798d74c51320689ac444e7643ccf95a4ee13261616e3bd0f708e19da265ccac284e7958e75993b6d9df2724e9d973372565ca271f828b944d071ae708e120f81368d738493571ae89d1470a262e66244f324c489b849241ea30f20e799c2648f7325ab2194840e56e11de41d0e7090548c9c7992782a0eb920677cc6235d)))
(br 62
(br 118
(k 8 15 0xd332c2852d89a3642dae5f9a6ef22693939524f743d0b6b97e698f71971328f274f891946d72a3134c5274acacb890a50d2641e761730796913206524ec81a28ef42e6243cb9a4b6c4a4f21268799751181a8d15492e3395889346529515393886d276d3508e11d5221374940c34958db5c90f4b62626e630321e899135b8d73852635ce1438db4c539388931de4dd2442dae4dd147bcc502525611374520739348b7508ef39c40b5d2321)
(br 167
(k 7 14 0x4edaf0320e81ae32108735ce73b8c64090142d3e48ce742c40bde4235ccf8695951cf377b844ede64edc24ed31859ce48d0b27e7e1cf0309181c2e56595471af7128ee1868cf284e724ef377ac44f9072c48110b70b14bf35dde226811ded72fe1a1dee190ca470a562fceb818cf49c70b15de157073be4311)
(k 8 13 0x1511a415702819038c8d7a4a0448b02a8a92988f32032b4f93b526062070b39c98a76f313e81cbe42d525e4bcf39693b25a6bc0d0d216efa889bcbc9ba577d26e95b56421270b2072f13fbecee62e12b293a5a51d05a4a624b473a0b49189013dcdb216a4bbed23bcdb206a31aa82bac4ee063561682c3ea23cd0d1ae73c0c8591eef48ac44c5071130b6d87ba547ba7e561a49ba6236e16e12922dc6224ea2b1779133cc229c226eca81102188f726f81ca8f3b2ac61a36c9bb84d590ca44d9494a5213be4e3bd4913e81b54cb1b6bf758b1415723ccef40e6311)))
(br 118
(br 92
(k 7 13 0x871427530269142792a21c50324f11cc9642fd3b3b8d21a54241e222fe064ecef28464c0f0a447326d122498f341db6245660e2934452d4f8db50e075d19e5fad21c491ac93b24ca1949519cc34328ef508db8886bc2e6349)
(br 72
(k 7 12 0x8f33c50bdc709969b2169f895246771dea3958f7256421472b86b5c6593b4bd2629e9ba4c4dd0eaa42c77cbeb23be8a32c6ba6e93908ef40e5b132866589f6a8ef968ef25adb1970dacc9c938b340dee2770b6b91124ddf31)
(br 77
(k 7 9 0x10f42c899ae44e6244cb193bbc4097e2c4714c52a1cef742d672b146104da42cf21dc795080cac475388c0ca54540c3417e5b28d0f9da263be63032d2a4a720c493a2641b692f709033bc5f8d7499aa81a287940c4edee81a066249c77dcc77b5c6f1aea28c998c2cd321)
(k 8 14 0x1054ec9d9066d1a44a60e86893d66161273b2ad62435472570bb89c47794985cc48693138849c2cd32121628cb31469595a42a108242d292a981348ef525291ee85c868a4ecb2a770b98a0498a5a3bd0b6d9059f8ef2a2a29dd2728e5642c939093b16e93868b124c4f8ef499c44292696a0459a8423e772139c4c284ee2850a2770f1de7bacc77a1aa1498791de1a5376d914779136da066d0f2389270d0779a527214783bccab10da86a8487a42711de499e5061df2b0757b90b6bacc7b898a4dae77126379ae4b9473ba0d02e121642e1a98a42435214090b16eb1216818992d32c85a0636cb186a3c7ba0dc2324bf20e5661ab10bf3b90d41a064e87))))
(k 7 13 0x13712b85df495a0691e544095645103a187949a4648566d721659a42d3166cf1c2738e175870b3dee31462a7de72920669877263031d6bf126d385881678d773ac475923d19a62050a24703598e725e91c0e424bd3ed51aa4f8753861a47ce71ee892fc205ce9b81b2450d0f778ef27de6808e73bc5fcc60711))))))))
(br 72
(br 80
(k 8 14 0x21a52eae772664365ea711e86d1c2ba1a4b51f3711123d37435df2712729c771c256a3dde40c47bbd3f1f26e8288f76937434a725c4aa3cba11eef13eb8cd4ea28a9bcd4d3070ae39903434de4bb9c4788f23647c4447cd45cc16061bc8f4151623d2a18cb90da459cd264ac76a428b11195a5556d70953d9354585d4f8769ed723ec6f1f683a7c1fcfa8b10b416560bb3583a55562931d44441dda7d90b99cd44acba8b05d9a97144656950ea9a87549ace362b4378f67722c9aa54798759aa7c7dc851ecf13e49b2c478e24ad2142839c84ba1eeb925b3714f1b5987315c8f16690975163dcab46e060e25d1543196623cf73b9d61a1fc27ca74f21e478e6869dc399572b0fb3b66e49e3686c1d2ac9)
(br 86
(br 118
(k 7 13 0x36d5312628cdcd506bc2c3bd26acc66e2590475887322ca23bcf24c4d227646e5e5c66f514c46dd54624dc8b2cd032cd742625d6a89347459cc4ca5153142a0485911206c223ccfa983b26295a065127681d0e3607b7794477a07439ba54619aa56507738cf36d2b2ce763dc83b6c6ba2cb349907136d536e073510236d0a9da0622cd78890f3dd2721)
(k 8 14 0x17e491de5f4ed0f08f819b639d2140c56502ef20677ea49239c6dc0d0b32a9b87f2e90758c442e96281c146d8c6d5a889aa3c81a16d7216cf26a8eb9e76c3111354d241cf30be6342c36e229540d0e18c85a0aef0c7035588ca16db1ce82c0c31c84ef40a9c31885cd421c1485a1f1d2162fa1f117789abbe423bc9b063a78d53294f8d91e40b5c4cd6235e233144e066f073cd4920ba58c448fa0705a8883cd5aa12488d44959374466a952a32123ab367bec858951b423d8618cf647d0e3bd26510a221c61a4f2a5d828e724c43926511b6b18e8f32ac6b94f610c643927b50e6478d78d8bf35ec25d1de5fac62241d2742c6b8f6318fe4d9374ce170306349d0e18e6e40d3f43cbf85cac8187f49a23216a8e71ce207056b98c39dae7f1ae9b1b661bbd028b))
(br 92
(br 58
(k 8 16 0x818e73330c39bec39bb47b9df1d1ee7d91d77cb4818fb95c94476aa9e903b68db40ed22c44fb551daceb46dab2b085b88e1440cc61e4fe445de23d3630cb1136d5117111df1dc487716c42b2a41206350fe4d946da324db4146dc44aa136c9216d52371147442daa49d3388a3b791b64f92642d51819f46aa232504842e06d50f781b244d9f627d4e92c446d8bf77c743b4920627dda43d921dd622c63a40c888ef96a3a92f05022069b0ee88bbf0a42cc91ab111df1da49b44f85b3ee5a1df0b13ea4c142393f073b8c34163e3bc9f2cd2626e8397e6bd848397e6bd445fcc6062aca79ae8b19275a9cfb1b73388cd4ca8819f692df592126818e89340e6a1f73f14e7d9e47d9de8b88c84b290bac8f7485922063bd253921751588c0d65da5a46d8fb49116b1026b0eb258d466b0d)
(br 66
(k 4 6 0x2ac91f6485aa1bca7888db8e8ef3ee0a81)
(br 62
(k 7 10 0x9f6244f8178e29f81d6483a0a18e07111b627cda27d8925a81d666a2ae1aed0c37794e40c319b7115586314f0520e41ef23bec63ed039b93585c453e511352a8cf3185f0a68b77882a7d8a811ae35dde0a6ef1ae93888631fc3fc2e060a6ef434b6545271af0b0aa79a3c6da16a31ee368632a94ceeb1)
(k 8 13 0x204409494f9441de060eea76d9812ac3bd461a355054458a551da5389f33c4d968fb11735107ac8a240bb48397ec913643ac60627c6f09f26eb228bb43dc740553ec90aa30d463bcf6154a6b13b8f34bc91a5ec920e40cd491ac440c763e27c4f8ef16bb4818fb4fb2477867e6c634f9446d8f333d3e8113e2986f3bcf6b1889b440d864d5f6378fb1368b1a86bb0c4faba26cef40a6aed1de6f5184fd647db24aebb477a3e30e06b108b3b8c322e06512485b0bf408fe37906931023f87f22d3f0329845d6483b24818c927731ae9079abb4e265))))
(br 98
(br 77
(k 6 12 0x29c53a0ec310a3ddaa70a228296639cb32566a116e130e563dce730e428124e216f320679d4d023ed030b72b192144fb351ef216a90747841e6b3f22c4d54ef7a2a7c2cdce30e0e93)
(k 8 16 0x1513bc73cfc838773cc9bbbc26e6d6ac1ea226f079f9034ee5ac322220e93d4473cfcf76a9514b49bb0c73d3dc220683cfd2d3dd027d11e41507206216a8f764870a6e41d1e653485f11e79995028b27e0d28b1032d8e8b0bce4e35626fb0f7708fb888f744dab251f649daa4ce3a354c9888d53260a126ef70a8c445031de81b0cd223cde4d507276799cc318ae39cdc7b9de8f4f8fb20edb1aa4acd46ac850e384f31c28e9549aa76951e64d5c27d1072a8e790b546d90327cdb486a642e8a8d8db3cd2730ceb36907237033bcaa36cf346d2a531ee77a068f17d7097d8890b4863a8540a9c398ca708f711e871ec399f69f24cd23dc971c27920d3323688c9449a2c4fbed02b3))
(br 88
(br 62
(k 8 13 0x779dc23e06d7127071b72709f1987745a76e70da354591b6e232d2a1748f3566a24ee71de1a1908f8192635c7d975ce1dea31de7b23cee41d0313e2fb9c3d8db329dec62f11e5f8db3bc3797e2adde43a887f3bc79b6c952a847c0c2e91eef206db11e39cef0f88f3bc870d9f9031ae5fc365a1af033bc957b96c40cd720edb1ce4f98e6a4349f938db18e321ae5313e5d23cfe27cf72330d70899afc49b5c3f9565d0ae559ec61a8c99a068f77cdc33cc317e618ef6bd247bcecee35cf71af574ec6bd252629e6b9b65328c5f9565d738779b7495746ba54838d755cd62223cbf3dca891e49636d78188f40d9640cdb2a2929646d1dea2a4b5d1de35e0688cd43b92673c35130b)
(br 146
(k 7 11 0x3dcfb2464c617032165fbbcac8a69ca930d18614c7ba045a768816a95427cefb890b1f677d645997f3126f114089da17030a6b3222efa48f724f5124f49869746788b40daa40cf71028ba28e19b88b3be362a3595261a6d186206d53691b3be923ec6b9ab0323e88bbd0252485d461a75)
(br 118
(k 7 10 0x6da3c2988b4d8d73b87341486b54822cc832c9b42490e13ed54d886a06490fe5341897a7f0d40c9f65846e1a7740ccb1b72d479943f9034790d2088341cb21fcab136813297426b2d7b9ce40c3bb9c9bbbd8639d0b43db621a3d9dc9bc45ae1ece735d9695)
(br 125
(k 6 10 0x25491bac7b8952ae6a77c74679df1325677c9c26e56818cb3256611ec377e5423c67accca186ef19eb33a855b3c859de8f26acb4a8a449c77cd50b3289f3bcda3cd1119e65cd52b5d)
(k 8 14 0x42dae42dee4ddcf030ee3a8d7368632ec34818896b8f767bbc778ef2ae364ece7968bf3bc6bd767e1b73f1ae80cb473c6cdf330ea4d4a7a0f038d90d2543b92b3721a7790c7795481c6ea23bd0d20e9ba37039f90721a81cec83a6f51968ef33c9fdf46bcec2a91e3bc732cd44248ee46d3636d0d3bd1e6512e40d1e4d8db4dc81a051b0ff0d3b9d45239c4ddae47c0c8588fa8bbc8da5b0dca90336c4dea2ef21640dce4d5de951de519b6bac32164d55343482a564e36cef8e9032cccb196551926da3a9514864a6e59a165d196419b493a628e9d72a46d0319e813bc3a9364a8a4819de3bc812a8ef42cb32e881354db95a7841b9c47a6eef10e3b93747c1d8647477c2cb31de838ab354aa39cef4a8a440d072e8ef3a90733cdb9599903053739de6d0cb7390b77a56ba8b)))))
(br 74
(k 7 11 0xdb0eee720f331ee4792b8d9138692d9b90355bb418e0e4363e21b3b4d873bcca1a32f7988f78e8a9bcca1bde4ea71ce26d0219e93cfc73d444fbde8a13e5150e6e1c50b559354ae36fb1ce8787347434c9d4e33d0f4d9568b)
(k 8 15 0x1ce7b9318dc0c7b9ce23ca623df61e6ed4b833c989f6f732d143dccb3708b3edef1b49acc7d9021074498c7d90341e6a711fdaa10247bb4fb30c7d966851125d196319c22cce23f9966e40c8ea4efb23a459277dbde8a9f09f40dce30e0e3cc29e818192b7db9c819f647c3ea61dcbf08b818517db9c7da1449e9230ae79097481a9222d0255a2822dcf032ce369b08783873885cc606811ee26e0649db749102929db212e829a0e15c81a04ab351b64f9072ac9c53cb32fe626189f8ec2c2aa3693c64da2629dc0c7323c22e42d51f6858b37098693cdc26b31819671b3aa9c3ecf74f9b6485022fca745aac5385722dce0aea727e1e14ef38f8e71746529e3cd7e978f38794983ced3628c50de71f0aa9a937076194f8990b3b64f0d)))))))
(br 66
(br 86
(k 8 12 0x95404a11724594e7da041bcc4ae3213a92134842cf377b0c42ddeab186e711e538ef45b6d031d142908872244988b08ae4ea30d590623c96d90ae461cc4798c36d921558c373c75020bec308f2f94e30df6011b659864619e47dc84d31109b24e75888fb1b6759094236c6d98679069779b6491f636ceb2140ca4318723a9374a4c0a4226c83451366bcc47b8ef618d73987f439371d408ef464a2a936110f312923cc44618d730f128cc84d210290b0c77aad42ed)
(br 80
(br 85
(k 6 15 0x4844fa3e1113bd8c18d443ba2c83946abcb417418d949552d2d3b8909dd1e53cfdde12b3bbbdcec3216778ef709073bd7227d130ee83bbd0d3eb3c41cb6474eda28fe99b4c8584ac16563be42d7)
(k 8 14 0x22c411f48db5c77ae42b9ae0daef0ee77c35c25c9ec31966869d49993381885a2e566990544c86cecd71f64865282ae44cd257790520a8b95b859e811ee42cf7a4a7e39c379028b958b6a051d908e181b24949da414fb4dc3bc2cde15cb9112733d8949b4ea0eefb0ee33c2c94a8675c1d024dd0b20e33e168b1024ba1695958f310329143839f6631073ed029b10214e8194c2e423bc838de25ae177a3e8123f1b1c28f818e72165a65eef12f779ce83bb4207024847d7690b39ceb2986b0c22e52106269d8fb8e8cf51432caf370968f1df291db0d7088fb84c9399d633c33dc30d11d67ca4733e842df6cf21642eae4ad29a39454164e144a2d9447d2c959bbbc9b8811da7d94a1a1cd054a68b0720686c7d869f))
(br 92
(k 8 13 0x414f31f625e1e40dae4cdde3bdee932161f6063861a25ac37787140c34bbc7da0526384ef12b3beae490b234951389034520f331ae3391d4a5ee4a54b9fc8516116ef1de40cacbea523dc818ec8470c352eab055bbc6bc3491a670370881b5c228eaef888451b67538883b0d331e7251eefb40a8c909050f643b848a1b7111b640ceee13a8b0b6c77c84d2146db4347083743d1614d1e310ef7089eb6e0a8eda4819866d9e4be9aa1e53f888f74ce3a94c8502a713f7d8cf24e1e4fdee41421df67ba0e8b958bf0f388c1e06186838c97d9ee810cf7d834a05ee30e0e8b18688c0e4233c408cec324dde12d77b8440ca61a9b)
(k 8 15 0x8b1d661a7c7da6c3c8eb0fb30e8a98a7d0227ce225c9f1078088b3ccfb40a6d9222ca896438c847ba368112f4f88b95b549d9b6262e713153bdd1f8184fc0e5654d4777df4449021de25e0681538814d975c2116f31564f89f40bbc3bd02fb0814f861d5e43079488f2521b46983a3e9f1e641cd2a728c22dde15177df4d54f94643c9bc0c779a54ee120e8709f34927448fb1cf034ad2140a6e220d29f1ee7d88b388fb22d132109755879a2c4860ec33ed3e485334d8eb4fcef1869dc854e8107bbec61a9d0226cf227cd3498eb144d8739074fa6c5993f46d36877d93119e4fa6c8d956877691306543a6d1627d211034db9d8626c988bb29069619554c6fb1122227ca73489f10ea71defb40c758a95))))
(br 60
(br 80
(br 97
(k 8 12 0x6cad23a5d1e6451f6839d44486915c734185d499071743ac921a666772164f479072b48e97483914229544d6167540bbc33e0e23c83cdc56a0e9bc2dde222691e68190a2c4788f3486740870a0a5c8af291ccfa4441ac7447c14ba2048f3aa7c4a545287377787d5166a25269908930faed1297792923e6a4d5113b642690d228c638ea04ee1a51d514409f63ac84a64143a9cc42cd32920b1b0c68195a541ee764de464bdde73a3e3845d11f3b888814ec779cee1172999d66a23d07236e77688f47e0b03)
(k 7 11 0x7d1da3cd363ea7c385da931de22ca72e8ef3a899a16ef5b86f1f4b70ea39b9c77a164a642ed49b5c7688f15d3ecb20e1a44085d86b844f91e86a6c408eab97685c936ef434415c333136908e186bb4de2043490214ceab97d84788ae10864f92635cf66917222853415c24a5056ba04479024ad0d7088124dae5d255163b48b09b37bbc3cc57949729f15176c34facf))
(br 86
(k 8 14 0xd73ac9b2028591f909117791181887205461d4cf41428ca440c744785f4750223cd3114a840c84409cf030a288bbd36c30f390937818817789511e7b20480a32858f393a1db620edb1b721222ef5b89b4a443a05cea711f0eaef6191125c3aa559e0eac3739214456efb10353881a0521187114051e0ea8f448874b9033bc678d76a9ce814d9bc26c53c44a240d2113643c44ea484874c44dc44ba40c6aa6d028b12a518953bc20a3b71408db40e6212edb40c4ba2c6ba6e4da562226c871ee85cec474ee43cd3493031140e42ed)
(br 74
(k 7 10 0x8f27c73a0e4b881c1c89102969dd4e49d1f4fb0c399f61cc73a4e81a2851256711ce81948e741e362061a9b20e23d5311f297da66eb1868e8b74c60a57461c04d20699aa3a1ddd6a72cc73927618fb5ba6d02c5)
(br 68
(k 5 7 0x30c618ba114c332a7c86a9c3a8ca9b09370936c5)
(br 77
(k 6 11 0x21c76c0c619aa818b711222379dc41d8614c4523d9e33daa6908f22b146788b61926551f63848a11721349030fc8194ca3409943bc9f888c327c3260e3f10e5b81867c4433e23213490719d2675)
(k 8 12 0xfb20ad720a47c3c29916ef3dc3292679a5c888db3a83f9d4619b6554086aa052e3143ba0ad71aaf70b63bc1d0e36d031ed0617e7bc0c83b6c328c33e8593abbc3ac3526a30c936c3bd873d0ea3dc1d1e1866d4b85f9d41b5b6811b62f9ed1636c38606753146d9f50ea71c218cd222c2d1a44a484458c651205aa1da771c4288e287204478e28b228e14c470c947790740b0c3888a43d02fb1c238a2cca0fe49b0c3294e8b11e6f186fb10788bb45fa23253a83f865818774992123f0324c4211e770cb0322b84768ed0c67149ca4ae8636a8bf1349311e7722c44819071ddaa1c43bd1e450d62226b1182944838ca384ef478ef339a4fa9f))))))
(br 42
(br 80
(br 134
(k 7 12 0xc326d7125ad68a7cb5452e30108ba7883324ee3bd1359181aa92f96d8456587512e92f1de85d6561217513ab8466464e047dca8ab226812e8c0b0c85997514e4eb290cf708ef9984db3cd3a794e1dc499f48925e4ab2424f07b4a04798f3998f3519d58735)
(br 74
(k 7 14 0x3ebbcc30ba8884ddf6c38e9138287d8f346e3e3be6ec323ed70ef61c4e6a39d1122705819dc3ecf3618cf899668194c888732ac45ca4a1cdd8611e2050bb0873a2879ce6521ce36474a1d166ec32ba1145b42d864a516d70a34ed8645c4e6a30d1181c1c3ed9e2acb72228b6b8829f6261f5d61de7311b2ea2c8d902a30c694a5d872b)
(br 89
(k 6 8 0x15c711923f9a422d9e116cf348e26f19e7524c739a62e245414b4cd59e33c6ba2cacc94a72e86f29c7dda4ea81)
(k 8 15 0x10b12640a667d21688c945b956a7136474b97d92926e4a2e48ea6c4d69e83a04facf0630d273448751cc2e8de6d0ee4f4786d23d0619c57047398ae7711e4f499114a485cd4899118393f85dfc7da234b40b0c4a59e29cab88847b0de6d30e1588cf4090742c3799c34a3d8649820b5c49616c32e840ac4125865d3e86d56837b3c58a0440a4c33a5219e16c31f63bb24409de3bd0b19f07618c91c50b4da2630cccc2dae5d0ae6185d498d730d0219e5d1fd567d0baad95a2c738d7858c339d0bac87d1023e91455885a3cda1f4a74097461926757087397475648318fa4527655aa246c81249746b9d62235c6b9cf330faa31ce56d1477a6e7b94e30e224edce8593b7993b64da423dde5388f24dae65993510c3478755c8e755ce66a2669b91b73a3ec332c4585761b5e0b03))))
(br 74
(br 86
(k 6 11 0x2065d0e65468aaccd44de0e1fc531d206398a7330922e877b0e3a8b073618c38ebec838fe4ddae4d85b438d739bb43990e7d8319891d80818b0e22690e628a025462289)
(k 8 16 0xe69b89344e0a44e025461641d0b6d8cf25c8ec049fc1482c2e562527726e6d1267f778d73be06c31a66191330d1e4c4d310e5125e363bc2d90e771af1155839db46bcc47b9df1d9b8c3a9bb473a0e4dd1f95a06779294dda64d53110e88c751367832a1d96fb08f4a44796e451de81cdc77c2d8634ccb15c67c6c734d8d307369cacb340d0e8b0a22a2512b85d0ee675583139d2b36ce6145030ceef478b488a1896d027d14647c9aa1ab708173a5c605024d60288a9d8639c55a3aed23a9395649d66fb23a5996e125568b0fe2051193a3aa7438c316e3fbedd61ce7319e8e853cfd0239d147da0e5987dc1e572925673a0f1b0c340a030d4db24a288b988479a6022571d388c3136618fb1d1370525677ca50229c81097409f48723681a6e22c5))
(br 86
(k 7 11 0xd781a666f10e4db0cfb0d54da2c4588b11e5188ae43ba6241cef40e2236e026920699881c2d8630df626c85b0d1626c44516591b698849d462349126988ef26d623ee23355c881b0c81cc40cc44d2751de8fa06999f6206c34583105b0dbb8b54623ae6b51288c3186ef10761c0c1edae8b88853b6e0289)
(br 68
(k 7 14 0xe724cab25c1d46d618e743c31a6c36a4c4d5028f3e90f7d8c344e4a30d1345c0c8190324d86928e723cfa25d16db1164b90b3860630c9b738a34763e2fc1d14447c1cd349847b0e22ef05b478e73dd1d30d13458ef444b74b82cc4488b6c6ac0d461ee88c0d36c50e7618815388722280a9db64ac9b45883b0c710a779b842dc8753c061ac9)
(br 92
(k 8 13 0xb316481926454d46d126650ef3b8ef47888a2c67cd536751364b9b629e1a28c9b3689762858a4c77a8c49a6cca17cb343d25053328d531566931ae558833554e8b0ef628da8f20640c93298c9388d547a6c6216c2d85332ac422e0635d66971263aaac61865498e14790b41a8c1ec459d6063ba9c3b9073de069bb4a0441e062fcef2d8db3f90320e6bc443f8f670a628887f289dd1614c408fe710f341db61dd161ec838e27f22ddeb1498619dc3b5debf16255b5cf71b65cd07778513861a8f20d4623c858773da2d4e21a3905f77a052e7d)
(k 8 13 0x9b0de972768f1f67b8fb9aa4c76b6c6b86bacd26478d51dc7d9b5370313635d263ed1eef0734990343a261b4125aa94cacef40d368b0ca35ca30536ba4d6612ed75f87bbb4fb1f7251ce39c7195a2c8892624cca4444b8b631124baef0da18cba4edee4949d9ef69009130b73b1893b17493034d8eb35cb49da3ecc3189944d8fb389751e8106bc0cbf4b91340c61a5c619f6a3479073ecf71ab0b1165f8cf39df6b3069a49ce88bbc6b86f1cf534090b30d1e4ecc38dc0d36751ee5b87f42d363ed5641c298a33b8d7319029306f3693b514ca144638d85d40a6c73a2c899ae35d0245a3e061076b9ce9310f49a3db641470a0b370a3292ac3d95d1b204619268b0b65a50235c8194a369b045aacee28cca3b6324d8c383a3dde7d))))))
(br 86
(k 8 14 0xd711d839b6195de81b0c8189b619bc4a966fb0d54d8e71cd868b1ae21c731de932069b1de8f6187325c77a069b2068f378ef18688a55037d8db0955bc844396f114054e691ae40d8636d4e1943ab0ca723c4451b778a781a6c62445051f620d144d9b636eba40f63311361eddf1db490306f73a069b136a31b68f24834d153123e49cd430cfb49c74b68f33ee3b112768eca642811b6444d51036d25359208b13568a204c0c444ac053911e40c84d2204b08c390de63a89047c14f32530b23b2111f036191d10647b0c94903212cd037d91d10281b0c859ee81b5cde10577840bbe3ac345a8483911778db08f88a064226ac3818589dc9ac0d1f1b658c4516b9)
(br 74
(k 8 16 0x8fa06516a24dc739f929968e742e360b4a28d3b1068399a481cc6bac31864dd1334885b0e8a1a51b1ce3a26c248bac318705068c3aea2c73839ec55d9b89ab0e5244e36fb2361ccc398816c36b21af371ef1b8ebb4a88c31d86b99e3b8d82191c544ee5116cae399f4459f61fd4e3eca78e8713ec989f6738984391efb7592911d5bcfc8f90c3fa1b2d22d1b61b24889d62c84fb0c87288e24485126c59c041253e439294dc44d2c5075868c901961c168a41ca713f9492b8d8ef17d1ec33ac4993e30cea738e88b0ee572171b1a6968c36b9d68f11e6985d779ccd20e25713e5b8771d951484ae511ae8d9a4faa1)
(br 80
(br 58
(k 6 11 0xef19e3ccef619d70d0d33f95c94ab2b685d2ddc28e8d713e9eb851db48c313f1d90a04698c334dde59849b0e1a4f9cc9a89f3bdc211e3a33c9f40cd28f14e4f8f627cfe33d061a467d9c86ccd1eb9)
(br 130
(k 6 10 0xfa8123c778ef4087d2b9374799c1de9f2ce523bce64d50347d443e8e630e6e106c3948ef47cfc238585c2cf35d021de4f8672bb0c55d86d79482ebbce6186ef40d1e8b1c223d1f819671b)
(br 26
(k 8 14 0x18c4b8fee11c33b11620c8b5889f34cb31ae61a2cd26487d1fc4da7c4d98630cfa8b2bca430d062c4f635c37b3cc33499230c70c0c4dbbcae1f467bbc771b0cf3e9c235cc90ba80b842f89622ca67d23a94ada35c3a709046230c319c3451da8ed24598ef4d8f795a0f291867091d7998d67d84caada8e9c3111c295c04924d407482d726c35e767d0c981b86d230d350ba6489b0e8d7b685d26e6a6932a30c3a5c6da4109fa58f664c741ecb7318d79489b799f6428113e116636193b3ccba35c45b0cd22cc9f70881649cc9caba5272a7688b8e867c1e6a27c83228cf2b29aa523b51da48c4769e76914b6197d4d59f214091d5b476874e14d4be8cf94a3a9ac84949498ea6b393484f94e8119e95a2c83a0d92b9)
(br 18
(k 8 13 0x58e9415f4b290fa7107f2b8c95c89f3bd1ee121a33eb20853d247397099919f218887d9c339082708fb34e04aec86520feb910345b85937d07f5c91e20c868d949969590e3810c83b21a290fa70886d2192b902194b8462144618e6691f642ed039ca477ce4d22731b0b1459265718677a3c779cdc25d07db4a7233cc38687d9b869948ef4dc45ca4769930d1d834ca4f313e77b84e60a34513e6920677a72e1478f306441d93694844adc264ce57335)
(br 10
(k 8 16 0x42d0148467ca430e6a94ac441863399ae4dbb4c91de398f320e8fa2c94bbc9da6e9f6189f7591b11c4fd2d371d1da2369b4593742d123bd1b1061ad123bd170d1d91b434499dcae1dec311635cde9b13e4d53d28b594a511458533797d0230d031de9b4790d0eeef1169f39b840ec571cd622b2c324c28a3dda18ceb6488b0de1bd170d15c459cc4f9de8f7086444d662048f0e877ca5c2525591c3999a829a048323c77adb81008cccd432444ed187290d794db418d2961cd64226cef38494cd672690a2588a31de938d91d19e33ca6288c489a763ddc369094b0e6b21408e1084348a4409c24d0d24d5023d1024f944ae2c47b1a6e1399f4779354084f348d77087b1bc79a5cd758815d16b103a691666f26a94a0483943769ed9e564fb1443d9f440916c34f83d9030b1ee4198c7bb844593e7d9c592b9)
(br 92
(k 6 11 0x27c6f1de3793e670f74f94c4f9c441d9e7b10f4f8de9b19e26ce11c46227c9ab3ed20ce3db3cc990a0441c9f40d0d288c91bcce3bd03ac9d68f0f74359e83)
(k 8 16 0x38430d0644bbc4d8ef6189f3ea2cb31f62c4c9819de35d671b19e5643222cef1a689708c31bc70bb4fb0d1162ccef8d867a6c26dda64b0ceb08b73b861a3b0d26b8cf3ea3a35dc235c678ce7d13f1d0cfb08ef9493d56602e1188cf3ac679e627e524a5da88a027d07e799a44fc743dcf3ae8cfb083d326b240e2280b849233c9da6c44d9e7d32a26e6a8e8ef2de5a9eb86d21db45252691f46bc747d86788db43cd87351c6428108167873a2c1913f1d618191671d6b86b86b4da04779ae3bd0b948cf86a2c2c5367f7086f2dc7f19e3da2c8da4c4f84fb3ed21ac8b24a42813e95c4d9da13eed0c93f3bceb35c9b8e89f3bc61c0dc21164fa065d1367093cd28f)))))))
(br 92
(k 8 14 0x9f26c96a5d331364bc944fbec1f92e8b06f4f92510669186379dd367513e539111a4a7339118d89b698c329c4fbb65a40c6bacc34a22819036a897388ef47a6c9da063dcfb988cf41e223cccf16298c7f324452324e91bcc83cec88ca7029f1b640de69489f9da9c621ee7dcb43be8e35cf7858b19789f9d8759ac0c3853f1fb48d51ef3b1aa64c0c79a6b1f1a6539073ee7e30ca73383d13e9745c4642811ae839061dd1e4b445902384a20f49a1fc8f18c0c22c8f298fb9588f11c459de5183c443795d288c5438533f9dc478de1eca2694f829903888818dee1444ee34a7d2e27c3ba628894483a054e7d)
(br 68
(k 8 14 0x42c49dcf0d186ef0ca5f8c33ec2630c7d168874348f03103194811974f3e95d2051638477c4e4a44d1d7da7c8190320586354c3459f647cc392a5c4f9f630cf36d8d744c3e9944d986811c31b818619951b7788b1f429d4c379de1a931ae12751ae9039981fe1a674b483c6d863dcc3929f6a308f3e88145a4a53c87938249ab1148477a05861a43de5ae1898811028fb0d1310270add2e13b958e181a049da07111cf214d85bb844fc4546c5043add2e1cec351883a06c31ee8b0ce1ad0efb4f86da06c34754ec9)
(br 58
(k 6 10 0x106a310637907619f63ee4a972063bccb10281a634f45885a2e662cccf1e6d37d88140c81c35861a40cec6436161ad0e41262348764a9b)
(br 62
(k 8 15 0x14dae38c0c6bb6c619d60c7021dad7a88c39cc341696e388f73dbbc438f74b4aeb2c23b32007029cb9ccaa4c7b96e339de1a39d0715d6aa1a4c6366706f23a62531aecb1ae5f9c6061bcb72366716e7177a6cb19d6544d641e8e8288722c0624d0321ea626b139b8194e475a72d586845414339fc871ce65d14aec34499cf2922670cdcca21c590ee51196691a6712b8bf1276917e5b8c50239c7b39a7c439263890240cb7b490d46c3236d031ae6d9dccba88e727c61a370d3be72a3)
(k 8 12 0x17c9b1034450e1ce875193b38486a1d2621d2e21c8686486a0654e635117f394dbb44992e435034d86aa4c9b2984fa1c4da4c8b25087598934dbec4992e1c2d51cc779dd1140c8db2d368b2164986924d0e1ace6758eb3dd0d1de61a4ca3419253ad7e0d2d32071b4b43551b73926083451873181da43796d0de4f9a4798c71d0b4a616c2d87440d2e352e96e3109f1aa760d44f9de698888b3ecc37397f0b531819253681)))))))))))))
(br 123
(br 78
(br 148
(k 8 15 0x41a846b92a1599da629b4593f2b22651a4f0d45c4ac95c9495a2dae4ad2d45c39e568b708a1cacf343cad4d84db3da6b322e959077092b43a2624d2d0959da629b096e149d9e2264f0e795a428b27daab709f6b92138450a2eeb5b962216d722eeb55b2449d62226b7458b726cb14a9391dad712b4c92b8bbad66cb1169590b9d88b4352149a5a204b342cc975886ceceb1972710a49cc536bf16e5f90b778b72fe2e162cf598a186877ac4e1117612bb3109f9da5a32555a4955708bed76c21df5d19f4998ec462284590d32dc6bbbe568b9174f9454dd675d0cf588d7508ed98d24a4a5a50c37022cd6113f31126a13c9571de32547853030d9c845b3ce116e750b745b2445d9e5fa3642b9)
(br 88
(k 8 18 0x9f24eb7196ab2562e61a81bcc5bb844364e70b9c49dce2446799632d03a7a2ca299640e629916e559f5e75317d197611f4b4d3c83a2c65a668a2e759aa8d7a487dabb491a7031f64ab2e622654955481cc66e39ca12b349938bf35498dc49392ba29432e76232ed224f4948d664b0b196136cf798d385867a6dce146cf7084db3d2a2174925696945494924b57339f0232d235928f39868bf1c28b19eb5a64fb19f254f89f28a488914dafe073b1a63859e2ccbf768a4b3d327d9592e48d9734992c8c5993b658de32c86d3c27eb35d3e8cf32d32245694653192cbca19965b91b5f824e16bf11ecb102cf12d236776791b5f8ed255969b989694c4c4cec2fe161dd9e4ad67595c8b3166cf7089b5844d8cb36867a6cb7691667f0ed65a464e52495accd5256c929247b2dd717)
(br 76
(k 7 11 0x1593ac2ceb243859a2f59758fa81075b150239d17a4859c4ee2911d65c9272e5236114e39cc95589d93f2b45d6e5654528a49a5acf34d66e11922dcc57094928a2ce0491acc045997e818c924ccb29248c0e1640c48bb68e2e4ed27e9f40e762ccac992eb0fea48dab9156598c940a462e33cb719e65ace5f31)
(br 112
(k 7 12 0x13f117032b233d1639e9e42d4e4ac95b3ceb64aac6789f45cda34ca7ae89da4cd733e42b90ed11341c9b9d91391a2e56136691e71f1aae724e421aa9d926eb0d62563ed38badc55d2f6794313f2d698910ef574b44b6364b44f9075712a911fe56cf206a1b4e2e19e69c2c1cf2b679a71719e95c8d1620681142d335d4eb3)
(k 8 12 0x98a5491a926992b4bd9650c95d1cd311acb8992f1262059e911a69b98acc9d996276cf4d9212864eb72ca27e464c53b10a53a0536bf142989a1244aea936122ea4cc59e24d7eb91027392132d565689f22c49455c5e6293a44378c6539569b5f93144c759239083abae2e8112b9d92b918eb26e2e8b1d69f5bb543fa1622d7e4ac8b465562b422d6e879382168b39adc5baae2629ebf4ac4c4cb1268f5b957177592708129e9e27e2ebf1ae758813fa32ab4890d14f2122e910ee1e68ba2d03188bf48cc572c9)))))
(br 81
(br 72
(k 7 14 0x13f35c79c3c9f1f645a3c8688b3ed66b112a75aac478b148dae35d66b917238477ae53239c386168e871216773790353b243552185a3ab91de1c50d6489b4757299a78989729992afc819161930b11ef359b14509562ccb1a789510a50acdda314b10e642acd322c64acf1273b90d458ab81873cd44cc741d4ce54eb2a1c2d661d52acb)
(br 66
(k 6 9 0x3248111627d9e5f996ab13e22d7ead1da5088106143a2c4fbed924c532b322619f3b7089f2fc4cacca78eb145091d5f9ae2530b5588124de640cd710eb36485fcacaba772140dc2b9)
(br 60
(k 7 11 0x70a34779369912a6a8950fb40b5440b3d42b712a0ca7314332a1ceb4c8cf50acc3bc3b9df3525532c508b6bab485881c2d0242d3e1f481994859d5263cd2311692a7dae4ec9369890a3e1fd268b23e4749347e42869de8127649a7d6e28566b9)
(br 42
(k 7 11 0x1d6bf1c239d668d23e659de21ce719677598ab81ac43b87740d12c50d74590358912ad08e458d764996354cf0fa4087d67bbc64c356e0c25710ea73ec4a59f2559a842286140d210eeb13a845b554222c79a4c22d26e11ae81ac481a52869d495a1aed3e90b19440de65661676da442dc23ce5321103708bf24dda35e526140ae4559d633d5a628b72ad4295)
(k 8 14 0x59ee47096e890fa4d96e21c7359a6465a54126d55b88735d9222d2d1323eb9d9e1f486a2c85acd0365ac4648810beef678492165f11d2b9a69b1cd66254208facf34d6ea111a8192a44b145994ead2425f93e5461a354e12465b9695347477c8e3e264d72ce0634cad1f4389a6993b840adcd335d42b9049b857250864ae55a33cb72fc3eaac3b8bf4c942484fab92b656354ad1722257e772424c95a35d62932471f0da42d723556ea17787d21c5fa4c475922fc708fe9347d73211ae8f8b94c95a3b562ef4092339c769929d9ae4dafccb818b68d70eecb3e8eda2ac43eaac2fcd33a9293b4fab98687b19464a4a751ce5ca0473a345f8811e6771365a7394765a06991364c8b933cea3ac1dc751aa1136ad5991d3152a61)))))
(br 75
(br 92
(k 8 14 0x1031668199e8b1f45fbb48fa9c45992768aacaeb21b48148476d25424952128495967494989bd7c95d660654481a933110a48caca1c96cb0b1325b90d7989b1aeb376d1c4690a629312728fb846aa6485ac5a6192eb558b11a72d2849347d6e1a4854b493a849367893262f309998c0c64c6d7f171a62ccd349885434a1b28409624cb4e061c2d3968eb256d32de3f2f16634d423ee3e3cc428db312c8d72fd651a71f1672d4091b1163cd6e3cd7f171ae9f1621fd6e34d432b1a63cdaeb3a48d321679a567dd26431d1322acfa2c4811f4aa29cf234cb34287d21a791de40a1a85b28d3162d7126551a6851027d1163e90b81595420aa811a66114f67c84a88f21947d308ab1f642770ca234aa23b213ca4c054ed368faa1132469aa2359285a48599b459a267f43c59bae5b29)
(br 98
(k 6 10 0x26cd30991d647c5d9240dc2132731324aea649ec28122e4ca3dceb31964788f12b5396a3eb70e6738cb438e13e8814d8c90cb8ea24aa1f4e121c9b42aac739c221ee732e1634e5ea7)
(k 8 15 0x8f4a6168b29ccf089244cb12a48b3ceb64aac4994e27d5626cfb26a49cd73683bbed23490de45887308ef2aa844d9f72d67ac4a4a5644caccc5e60e713738489497594c11e9ad252b759862e35c6bc2d0346d4e3ac49d3c79cfca1c3c8f4582fa448712b3990ee71264a65a42bad3240d49136ad0c67691770a85a60daed0e31722e89a344890e9510d4890e9912f4393249a8596b313228426626c933c58b565a284ad354cf13243b26923263e193136585999eb11029288126df6378813ea84758de2548945b24aa23c9932c50b4c7095a4c89b58a2c6abbc8f8b3589328116234c5723d42953089f13e40b4ccb226cf102950e699136ad132254997589943b24f2b7061488eb4f8935387d0aeeb1264fa45323cc77216931e71f1af035892908f8ba455abf)))
(br 72
(k 6 11 0x79a6425ac423c46d268b22e9abec4393e27d1e99598b348447c5d56c92423cd2f2c566292ef35c3fb2556b91aa64b2c5994ea7a4abf)
(br 69
(k 8 14 0x1d42ac408dae159a842fc49b5529708cf22eb34d91d26c813e8cb2dd0e1cc24e3a7d16665a1d1319e3ce529b2a8811671d15640da470a3b0f30ac41c5568991d44d0e102b14db146bab43f9495393b4d8cf1c255216b245c53b84b10d287929aab3c5091ef319eab4088f099348f33ba6c3baacde29c266573b2ca2626d8ecb490c7d6e26c959b4959fcaca76a4c3c95967452929dc86461d47d1fc356b27088d28652551e44ca1526b9081799361a47f49890ce4799239caaad3558d524dae292aba4253d398baad8a099968aba4b156611eb1658b12b57e132c522e5c8994758a5f8b92c5ab2d1aa6297e45d0d968d5314d33b1f66aa4c8b92a4cb2d6e53cfb17e4f8fb53d572116256895558bf4fcd4479539a893286528e8992843fa4e16b311e658771267f25a8f5987f2a659d3d1f55c5d92eb)
(br 66
(k 6 9 0x23a1ab1d53b144fafc33c949ae2063aed50acc3554e45ca1b853645c6f5591d49867ca41bcee26c7f40c5c546b30310285acd32b919e4c5daad)
(k 8 15 0x8ba04952cc5c98a2dd43211622e5024a8ed2dd670f17e285661de993b8cb4a8ed3546296f1d40da43e90219e814d94e2fd261dc43acd322cccf4a86ba161029f1ddc2b310270a26b75089f29d8a06b5ba8437a6c20566995c85cb3c4fadd5a6d11a4998a24c9b5c8b3568cb3b4ad3152a2e421c7d40adc21d6eb3509544d94e2fd264a52a2fcb74c89b252b7057948eb38502b35098a33cb7568b340c4d96f4947c6792947d6ea15c9032cc5ba5459ab444b149491e4d926b919e385722e45ba054e0db2992840addf63ea84aa1029b2345ba545fa6449936ad11359867ace3aa123ac512f6a8d54c8937087535652484b38eae4c27f1c21b48f1d61d42abae2e8110e678751b5c2b350895a26b72cd5a62840a9c29cfb40a842362e70a6c8e88f538814da4d7279)))))))
(br 117
(br 78
(br 95
(k 8 16 0x2caf30e240d016dcbc595e7232763ce0642c2c23676157039784fa9e99cec90d2487a5e4c4919bc0e161e74f4953391b249d8b73e87d09f95a5f5d4c895adc37b24a492f81aae9e36d035388132477adca1aae670521a85a0a42d1636cfa24631c0d1f32e9e26e97c0c91c7ccb99ac4998b3a78991f48388d8fa5e4523e9787498a0e5565f0311fc098b318b9aacac2dd324c55558bbc93a5e22d22b3ae8b714f98c3c3bd3292a672f1171fb890f60477a66631de791165392399cf43cea72d0798795725409332a69925693adc83b2493a9e99ac485aae921e69f1028388b46adc81b2497aaaab90c44858db82a0e4350521642d6e55993493b89f32498aad0a4bc91aaa43e8eef16e5195d495b69f21e83cac2de1699acc53a9e3ec8622544b1444c91b6f39699729)
(br 101
(k 7 12 0x40ca3846bce2e3cd17498a724e708e18195982c5d3eb32025255d0e1aea65333cc22d2387a5f019588b404fb909310d298a7c53e622551e97846cc53f050ee4988ba78634792527b2129f314fbee2e4a53b86adc10f45a672b1164ac5d0d5b89396f174790329e18d29959f493a3e8b3ec415a64c4fb5b90593c5d3eb1)
(br 98
(k 7 10 0x3bcd31b628e934bdde53c8f8bacc959de25eef45d262cd212a297cacacc5e76115593565a20b2b2170f40692b722e42db6276b3708f648ce1439172068fb6d1a3cc8bacc54dc247e46db4c90f2428bced2d5ba9c8390b415de202a78f883b24f320e2eab)
(br 100
(k 7 12 0x4bc4594927e2ed713e2169f6bae41bc9f8b9176dac487a223f9052028b28afb223334a8fb4953e117111117da673b25349908f348c839cca7a5e930c237a6c21c7f3590b2b5265252f4da04115269f10ba9a5241cfb4994f43c85ca5369512324df63560a26e168b8badc26707818d727d1f90897c2c859034ba6c53ea697ade2eab)
(br 92
(k 7 10 0x6f1d4569fc8b8deb125679a5c82a3ca4890b851aa721e4156622e4222e564acfb0fe778b90f86adc4ec5993f17ac95916450d7436e6227d6349828509214c4d2b7121859213aa0a932429f13e5989f8bac450a3652d7)
(br 91
(k 8 13 0xdb1f7211e70d07d7da0b2b2669687d54cfb4ce5707147959424352b9d90d96929a4c9c47a173720a1d6be51c59d3c94cdc35cae1e53d0f1e646cac859f62354e594ee750d2ad3f858bec34a772b3781f622fb28e49cad3f1720f2f1663c898c5cee1c440c5d262cd175087d26258531b2ab31722e9dccd62205172669594f49d5c9990f414ee3c90f4c5073490b58d24409b6a4a5690cec1dd0577a424be566062ea122f2d94b5ca5aa6a3a864a6ca29f2945eae29d4f9694f48c98a9d33222db2e255eba99cac53d3b98c5c4cdde48d318bd260a0d6a11171126e99d5c40d24a3b6c49937a488b56929878db5268eb3302a488f9dc8453e9223e77178586dc3c51e232112156c5c87cac4ad16539638ba7e0e247472b487acc77a7c948ce4b531879315693f170c65160a9d9311ae2e5264619d171268b2cc9f94cadf6d5)
(k 5 8 0x35cef11f0f4bc4f8a4c156b1f8ef64ca60de9729e363be5f17)))))))
(br 72
(br 101
(k 5 7 0x13ea7236b321a45d274788f6b91714e8f4353eb11e6bf)
(br 95
(k 8 12 0x4850d47c42d6242d925248182c0c4094f111924c95a7714e4591b4dd8629c779fd561fd321d47f166996488da6439a8c8da9d8a0aa4c9214d51aa713e485115389aa34714c9d48890b48d327f5c9348591f8e8c31028d2655a13f355c859cdd3326f2526e99649e458859b24b1162739b8db2c6364450b415721655d1df494855686d545c9624d53e30c9b89bcb5024f90b45ac43f98a998184ccbc8593f2726a1fe17375989db24b92b6420b6aeac61a8f)
(br 98
(k 7 10 0x8f8383ea3ddec312e47ae419c829327721c8f08b778b147c1d86a30929290547e0611e818b91f4764223d1f46d2a4ed39216ef0fe40d1f1749c81c7db6a710a4792f0a749c2dde11eb14761e2c4871c242d724b66e416369716270a9c828998792d81a3e2eb3)
(br 92
(k 8 14 0x23c82a0ea713253a7c45cfe5ad4e1fd1e18d2e1fc754faac22f1229ca24088b29eb23548387579a7c85926ab888812ac4594f498287b2d689a4ca88931ad169f11a2171124ceaab9a82adac3fa3c539bc59927171564f863499f481ccd62d71261fd165191722d5611ab34b8db478559953ec916224c753b8992ac3aaccfe45c2649ab5aaa3cbbc4095f779bc88a5a7f1df1f53885a041fd5a9e8753bbbcb19630747907093174b81bd1aa72464ca0a47ca79a9d433a4ca3a4e0ca678b8fb8f9fd3ec3)
(k 8 12 0x5ac8f28cab32642d034588724c439327fa888f9268711144a3e0e1aa85a3a4922e8fcec21c9977d454ead24e4b89377824aa245bbc7790f07b587f21a8725cc63bc93aa95721c9aa5f072c71705525e2e525de4b433cec3aa2e0e6913583a2f1120e8b85543c7d1eb11263b8d51bc5592d86bbc4ac7d4e45c9b956ef4392715653bbd1e45d2e35477a3d0d2cc43512ab4fa8447a3e22c85885c6d2e42d1e4fc5c11b179b86947c3d6623c8727c4fa6622516d70958393f1f0634d89723e6a23c8b27e1717558ab4dc31a1c378635562e971b6598972ce2e8f1ae45a7d62c9)))))
(br 81
(br 66
(k 7 11 0xbf30c9097e8913e9517e3bdaa9920e2249c9d5de20ec355966a12fa30c77c75c23bdaa4c8ef29d1ac51b634cdb8789314e939032acee75778ef8f8db14e47b0e0e256e132477a6445aad7e29c936bae45c8c95f94e7d907414778a190c7477c4586ad)
(br 60
(k 8 12 0x27cbf20e5f96e8d10e3bd6e5f8931df0347d1ac502f9dd6e1270747d8624c539055b9dd8a95107619035f85992a5716e8f9cc3be6a656289f6aa649294e0ea538ff111b71f1f8444ea8b13e8f25c3f8b727c6bace8f3aa049a1f49f18a6f204ee3bc8f0b222b144593e92994889aa7d11e539ae7549ae46190751488a9c6d887445868b12161bec9a1de53b0c7e2049f3bab46989935c929f6d55b99629c448813abbd86a1)
(br 42
(k 8 14 0x24ce158424e62b09844d447c451f1dcea3cd2721246c487724e6a41d03708d72052d20e7794881828479d47f25693889f477a3e2768f23e3f8188b0c377a066d9f447a052665ac47788f49a0665903205253ec5fa2d9241caba3eef117031dfb94b58a89126818b7445928d0ab7088b0fe4de56909dcd725d92950757788f83830ceab92c43ba2516234b15391148df6ad2464b4d75b83692b1d0ee409d4ad61891b0ccb818b710e40b0c5cc0c43a2c959597116e55c44205871d10245ca6422dd3b3cc87c2d6624ec3216d518685ca61aa1)
(br 48
(k 8 15 0xc32645bcec4cc44868b93bc7ccb0ab35d722055a9323a59a8424db6868772b502285664a8c318649b6c6da1a770a13a8fa6295aef15ab3256a241c5b94249bbc1d4ee30d268125443acec6671723563e2b4b74999623c95508b735c61c1c30d4249bbc61c7cbfb184495a1f542ef126db11ab316e95a890c83a3e315de2c4a1868c54a8a12fd671b1722b507618c321e996d870cd464a761f66a67818b93561a21d6630d2b2d0db314284ce2b4ab3b90ec3778a12e43bb160e24ccb53853ae4b36b8b10ef4c9dc589de935b8770ca992b57e8b)
(k 8 16 0x8f264b943440b54409aa6da1a204d5434cf631de509b64961ad30936da1b1b1422c75a2c72a29e3a3ec996acb43266e6a8652e50db189543482a235d1630f1726aa1b6f1726add4709aa86d8d162c499285a636d0d8d9492fc64c7c6188b588c956c4486a8732191865f8bf22c5c9931117f1f1f861a0489268c93b8956587dadc225dec350924629261ac61a545ba348897e8964877c45030fa53a4c53b2d6230c88a06354e13ba64136222c6061fcee7d5c8bf3243a962c3568f33245394777b0ccb50d446188b10219516896487529c7d5c844b252a32440a3ac35688eb0c8eadcc950c842dc89648a71264521a7d588c3568b15c877b0d4339)))))
(br 69
(br 60
(k 8 12 0xaac90ee8d136950e64051e4d4ca409374d43fa171764a646293ebf0816d88146a9c649aa29c8588149b251a2dc2288f87b252a474c91933711f1712642d1f0f192bf1aaef4cacc445058788b9fdae45dde43c9321eb74b849bcc429394687f3db6c3a9e6445056badd4e20e5f90b415ae7522e2ddae931b65b9fc3da9d3e43c649aa750de8d27d36b912661a8427dae0ead736d722e46bcb43bc8f6b917698ef6ac44448fe775b87f1d5661d48726e3fadc9396e9f2223fbbd860ef0b20640e173513285c7430d0241d7241d1e8dc457ead)
(br 66
(k 7 14 0x3848ea046b88ec1c85a7241bbd8a45d1f1d586ab24e42d8a4cafc8b84a592499570b30c87bcd8a2ad2a30cef4c942b310f41d8a1de691b687a04799c247db68d1b67b5382cc44810d78890f408bf70a9c88a645fa6cea10b59a5c9ca1ea715659b5d26b91662046bc45722048d27c82912ab5f87522586ad)
(br 42
(k 8 16 0x1d487a4c43d269712623de6444e187a9c53a6c799ae1270721e772fd4e24d2e7d0976a822b155632c6d4d8d541cd32fc598c347a5c34aac6591e45cef88a069b3a862847031368b96c38a4c1fca62fcbe445034d879b1501478c45397e1a5363cd1e4914e2f8f34793661408bf16e89a4c40e72ab17e9b3eac40971d3cc835590312688adc23d2ec314ecb12e53afd6216e970cb5ba6c8faad92891ae43c9da3ed335cbf538b729d2e4d89319711588b743c9b64a340d28f3bd862dc8f6588f10f58ca45996e23cbae11665bc14498ee448ef23cd31d628d72529b93755add92950733690330cea4687b23eb1246ac8b19a8d32fe2275242484c388a35722dc55a167517e8d64847c44909117796ec31035885188afc4bb2512ad0ab24da62adae11ad734d6642c859ae97648b365823d630712637bbd86a1)
(br 48
(k 8 13 0x810ef8eaac53907559368d08faadc220eab2dcd29522e5f88bb848bc756e45d0b598ef6aa6435d5645c9ba1e8badd3224cbf126b746b248392645cc34b9072cc1a60ec322ecb4791740cb324649b2d4e4dd05256499b70f102479e624e17170d3070eaef5b9050c647c0d7eb106aa9c9b3a90f134859266517e3f9b45b8775f9d53229c4d14e969b43f99426e06499d5023bcd73cc5b9398397e3ba9c5ba4c49a5cfab91868f926324990c8b12648bb245bacc478eec38e85fb248209340adc82afe6220a24e6a99126b28939a89329e0a811ae2fc7e2d8a74993144cee755cab43250b598d55c8b925c58bbd86a1)
(k 8 17 0xb722453a549910f46847a543fa16995b88f10344afd3ec916e24c9f398992b8cb265aa4344fa4c83cb51f1aa65c4732104c34745f9f43beba22475ca874208d2204fac50fae117e8f91f1d89f29cae2fcc5408b73bdabb107d24e921a65a43d962fe3e4a4d588e646214c8322f1f0d261c4442d7f0316ecb2490347c888ec64996491926195c87a8a708ef9889f3eb56a241494a34d517e379de8fec45b9144f97e7d9cac43bd8624cc359a8459861a5cb720e9f2fd6242c81a6d8a30c205ae9f26cfe064bf26c619ae9f3a91f35490943292433521e27daf1153ae46b9aa10239a4c771ae47c456e18cb711e8fa7c51502ef6188f4b464c0c47c7c479dd7e2c4a714e8bb5458a173520626cee13ed7889d572ad)))))
(br 75
(br 60
(k 7 12 0x193170758b90f62a348ba540bec58b88eb261e990c5215324fafc24d9211e34b252a24c53d66c94cadc4090b24dc224c996da9c49840b4c3aa42868931fd02d55b89f25449a2eb323e3862ea761a8422eb3648d522f115b88da64a75fab46489f13e6909f6aa044fa34fe2071726cb76283cd02c35390f34c79942d713ec313e87add26b9)
(br 66
(k 7 11 0xb327c878c98b833a52815388ec5d56c515645d92951173bd6618ad5538c955a6464a160aaa761a84649562ccd61a479a6481a3447de6879ae81538e12ac87ca58a42c649a66ba04631aeef49ae445d92ad)
(br 42
(k 8 13 0x8122e5b88bc0cb746b245590222eab222b764a544a8ea186fb1f6619a65a8f89530c4ac5cef888c530c7129c894991722ec923e8bb0cb0aa6bf81ac4184a71ae64917b397c339e6b743c53c950243c70d5c8bc446194f0322f1f4688124c81a34fab908d16675308b334c5b94c889862e539f6ad04b8586343496a048e8b396a22d35b8932c458a0470854499f48bc15722b492a1e42d058bacc42d664aadd922dc9365859c9c4aa1b0747c8187717e9e2565e8f90b47c5d86a1)
(br 48
(k 8 13 0x2c43ed671132c4092b1f16e9316e868b74aa841b4754c903588b72e55a435422dd2a2dcef1430d255a751156324936d8752b4a15985cc0c93408c5324ee32d2a444b324ccb0eea169847a22db172771174cacc5c96eef18a619924a5728116e95b1881b6c47acc5bbbc53942569dc6b99695a899c888c347c9358911325562c51f538932657245cbf568c3325431b064acc64add322cd032067120699222349178e90398a05620ca9918a811f572324751728ea64895688eacd0d5081d51d61ac4c51865ba852b2d)
(br 141
(k 6 16 0x10d47d1132c58d9c88ea45894f7d4948ba844c8bf12d4451f4092a4c97c889d5623255a45d0d5c8c930d42310ea187115894e32572568c3325424916677a1b5109347d623154e569723254339)
(k 8 15 0x8f98c58ca48f44c5cd54509962c6239914e568bf5b8b72fd551aa9f18ab918e045b97e569724915a32d43210b319450a066e478b1265aa2c61a5cdd45091e2e622658d53150d18ab9162479aa868a75c8c7022c4448eac3186a7248a12b6422de7363192385423ec6da06c3588d532c58b0d32194b14348f2e4cf511f64c8fb5c95a2644aadc5c933111de92658c349886ae4ad8f91721a90adc409378ba1ac350b4c8b9c24066a888c33563a1d5119491116250c1c5f96664bcc628b16abecb0c0732354e10816ac44879ab1d16e51de6354c37dca7021862de222529534ac4ad2e4a1248e13cc50ca45c9c311a88d538479ca461c76732d))))))
(br 66
(k 7 10 0x166a723e41e2e4c5de3ed6642d56c510247c81469114990724d561dea72fc8f4d898903172cc3b94eef1debf4cae453c95252ef1c30d1deab618812acef5c89f2ad66a1172204b38e885ae4bf2ce22ad)
(br 60
(k 7 10 0x23ea712659a5436d4e990e14688f3bd26126ef4dae46193e27d7e29c8f5c9015989aadc85b0c479331111d4a885add3277a490b4449bc049a9b68ba9c899d8a727c8893ebf2e63ead13e4a88f868d54ac2aa17174350213e7509f8b91d77a9d864755a24c30d3d3aa0572252810fed538566a1)
(k 8 12 0x264bf13250bbc5c95a509dc569364ca0452616809f6b3166619429513e2dcb35393232d2a6288f5c91727cb9126b72fc3aacd5a27d0d2e4cb2cc23b1785add426d0c549893588b34a91729cfb568479dc47bbc43d4e811de9516eb3509547789b2258a2228d1029b5c8fb3152a2cc95568a4c5c9521640ae4cb1f60a74985acd4226c47b144998a951aa588c555a64205261d532b920a3bc5b1872140853c5cee4dd2a59ab45592a42d66a130865a9c7d9969f24c49b1458a549910f4cae48b89fa489f888a78f926ad1298b90795a1a658755c88b92985adce159a84da7f))))))))
(br 129
(br 81
(br 95
(k 8 14 0x10b4644fe6b3b2175926e8cd144994e26f3f85a329114eac9072a28dcdd3f9da343c90a1446a9bc85a0a931168d489214d4b6c4488c148d44b140f2c548ab212282cdd0718b3f9d90b1927f246c5a2a6488911c093f26b37b68814890b2a335a289aa3696cdc8ccfe76ad1028d98a1b4853153239d1f21737569653cc99ced5919255c444ec147389356cd5233126e46c8b20a53cfe164ed3f2637f2232b4e66a1d4a7c2ca8a7f357993712ba4d944bd7d532ae9ccd43b503451024e8c348d64ac9da9acc5deb90c59f8755c90720ec310222c2aa9d1a43512204908c61ac6f45b253a24532e79d93f122e798a6c30cea23502498f3ac9252349b136a888d92b244ed6646234d5116ad888ad3260a1848d2444fa2d330c33aae4a88934593b99ab66ad7)
(br 101
(k 6 10 0x26a91a248d27e9506347a7ea124ab306336c9f9aa224cc31d3c6da3c9f91ac45993127d630f20a30ca79a94f35e471f)
(br 98
(k 6 12 0xb913f1f132a289f9dc1c85a7e0ef3fab8790b667a389f08b3b93533d3d452a7319b8915383793e4793f6d88f79cd4ac8a9cdd3fa7c441bd37478914fcee0e414f348e3ec309f3cddeb3)
(br 92
(k 8 15 0x17926b0b484959399fa1c999559fa9c2d94e16cce48ea21d4a71c27f3c92b969239fd1c57e6642e7f57177a39234d69ea293998cdc26e8e2be6311e4e4fa154eae12b253bce6a13679a3c9f9d84da9c9388c1ca3a463f8a3bbca79ac7c1fe3e26a4db0e0edb266709470c395d7d4382861d955911692a675f26e53a67478899513f4f29d3326630c87a88b11f450c9533af9fc9ead65389fb0e9e53e66e1111929c6461027513e49a2c96a0e959f43da9d3313e7129e4fd0e76204a10aa489d42a8fe24c91cb53fa78930da48ac6ba7d09f30cea0fe5549a2c23caa45a5a9fccc9b88b4ee9e1b67a1d55aa79ab5c3d93e7984b50e4fb55deb3)
(br 97
(br 143
(k 6 9 0xef1aa5895f76d1c648975092d46c9f6a90727ca7768d72c49f6dcd4bc90e9b959127376b92e4dd4e4fc14a283fd453f4b4796b8b12b54e1e53f23)
(br 131
(k 7 11 0x13723637d7c26cde25cbf4f0ee4495953cfc1e5129f0e1a3a2221c55a6f4f21aef29e9ccfc4a8ea8f9a8ab57c9acfc4aa3e76a11364adda5b48da4450d166a26b4f88ab453e7e10e89cd53b2db11378814ddde4d43e9147da368714f9a8613867688cdd1eb1)
(k 8 14 0x4ecfb2269d87b11afb10d9da6e9e6f26e3ed13589315155a7f113c78774396d4e496a466e5e45896d9acdc4693687569234cc4ee9e5be265b66f3550a3ca297f3ec86d3d362735b1034f5389aa9e6f3f27e46d1a1353f93e9fdb48c84fd466f054e5121cd0d1371b2469acdd2a26c8d28b050ff1126288923355688119d1b4b431d3c6d9022066e8f0c91126d1f8891f4b61b4873bcfd621d48126e18e7e5f1c24586d469234cd368f50b5c51d124d96d4d4888794089348d3c47c4c28844a2d0345569394cd2b1af372569bd443a902384da309374aea2670636a8931d5027921623d1221d268b2164d559266793a8b6cd5394488153cfc4feeea39359bcb5424ad3726e4799c9191e48c9acdcab5121a2050e15557859354e66f3f10b559399ba2d62ef)))
(k 6 10 0x879ec8da349d9459aa2c9a91b330db35e7698a6d1312227f1b1453094f3327688c95ae515251ae9114e9b6dac4ab125798a74393e4c52d09b9d9bca286f4d87570cfc9f73891a6cd73ce1eb3))))))
(br 92
(br 144
(k 6 8 0x26cab25d7d1ae42d2e21e8d246499d54ee126e6b8d79dc44778934b91f23fad29f6b23d4e2049b5f9af35)
(k 8 13 0x21c5513253a14499c29d18679136599174b84cd657e30d4e604d538488b0359c69b46a92f829256ba3e4be0e42c5694ec35f8d729c70a6b395562e5555916253986d718670cac8ba0c1d66a35e9288a62adcf861c449595b310d724b03592b285d2470a0b39c69fc5653b4c8e16046bdad551e44ea3d265993b13258d65053853626445a0ab124618502e153c3c9788151e9e89a764bc9710f40a9dc26141fe8eaaa0497d748f9af49828492c44094e7f102851e6ca22c9712e539c26a8bf29c754c9b49789998a16b22849917e8b0fa3a9fc3a875284fe551427928e6b89b3a95a6d9ada4284b1ca93bc488129d5d14e58d260a1e4b1b298112e4ed0b48cda3cd3ab120a97d84ca9ab51ac90723ea7708a117e539b4539e66b45))
(k 8 16 0x611ae1036db48d51543a9a4da20488cdd1f35c80c5cfe302ed11e4dd53b6cd49bc464244427f3553c5e6220499a2ab41029722ed246cef1367791b53984fe22ea7117539cc8b26e4be0e8ba5cda1fc42d2e5454e4ddde4d60e6da2ac41ccaa27d0a1f4f22145393f692d84f9ae4292e3ca9c2aab4da1a4ab13b9aa9e4229c9f216d7a2a843848b23e6b90f89a753e4dd1b53842a7d56cb0c225d6241c9f10a90c5d4e10f98a9d3641e26c511216d3226f6d081b6d3cc0a433b26e9fcc44cd155a25c4992e4dd3b1b86da2e044690b4b98c4ba8b3f588b132e4c93b3125e8bced362467325c515629d11a4f962ad6bafc53cde4464a285372762e51d2f8990b22c27ed20daa12543d93e9d3f83f92e9d90c5dc21db4728e87cbc7093a98c5d36b3)))
(br 78
(br 92
(k 8 12 0x48c89aa729222b1434aca3e5961628c928a3c5f5a6d0693b9314ce2f5d1c321889695648fa769cac443e764cc8b50ca61af31b68b9178f90b4cc4e52dacc5d620db174c8e122e86aca931218b916a122e6dd246dcb6522bb211173693dae8adcae935924299c9e2307131116b71d449a3498a649d926b194895b6cb31373b88bec9d931444b22ca94ac451a1f11586ba2a6248b79dc4487945779174587759ac45f92b678995b90f21f1758cc69305)
(br 137
(k 6 10 0x11f4346b8fb50895b5e763ee5ab32161ae9f58956cb13340656868fb5095942d0526695a6f013ee7641e5a20a39b6d214363eb7166c5)
(br 77
(k 6 9 0x959f73b1de87cc482c9c0ff058b8cf3b61e4c50f7dacc9da5a4c4ef888d549afc58a2e87b2c53956c5)
(k 8 14 0x515212c46d876c2d3e43d1758afc918a7c3e2e86889434a348450d1656b708f9d92b21a5accb95cee0247ccb828cb50c4fc9ca290d99a9f1f7996527d0d2a64fc044ee1f058b895d749307b4ae2ea122ea794599c7e0e14f8fbcccb5584ac1479c3498a0b1725c8790f2de2e9f33c435430758886c5c4fc2d66e113e3b83bc5c45e169f58894a4653d1f79a0e85c3498a1a07d4ac161e1da9529e9f1128b8592983cac42ddb21149296f3869492773110fa4ac5298589f2669dac602385654a60e1046d29262e765263f69292b0c3ca49fe0b175b89790a5bd319d8fe4ee1a4ed05276b180c5c9d93b82c3c9888bd3f02b594925759aa8854ac40d260b0b5988d2761c5270b14586885a770d1b88ba4c799deaa45e7eb1217290f31028b9589310f1b8bc157ed7))))
(br 66
(br 86
(k 7 11 0xa11f68120f111db372223ed3f3f1de8f91d4460edb1ae9bcac7d86d889423ee631722216d0227daebf0fb1f7174d94927cab6bacc2ae52414d23bc679d622988ef3ec4ccfb779165b2568bc2c83cdd02b9)
(br 80
(k 7 10 0x36a671720eef1e70d0757da0e41e5641e1aa32162052b4348fc5e0e65aac6783a9331d2568788179ca511778949b42ae0e7f13983ccc85c3e2e3845660e3cddf2986ae47d8924090f45c475f6ef405aa5590b1cc40b5c7da6ddab3)
(k 8 15 0xe126c3e8815454ec320eab1f640536b320e4462e3ed3e41d4641d5620f1110755c74fa3cc41d562ccfb8789f3f9471d14e3ed6651c9d0e17f114048b94645d66fb41d3623eab89b147d8e151c2cce60e24ca728e43c1d320c21921e7da0e451f69394983a1c839c5361263854e1d48147c1d46273075592314f79ca420b07a490751d0f4150361292b2a53310f343e53510f326cda3fa1e35d47117783fc1c83afc6a94f55840a1d363ed0743d32ef20e25ce14c88119e874d87720eef55a2e5620e6d20b0f13182a0f33186709fc4b9054ee660cc75494fe1fc9387a64889c2102fb41cefb19111fd0e1d4e29b040c14fe41e66ab8b8db14e47443a64a76787f29db6fb067d250229e622ae2305598a72530710f94a04839aa1470794d461ab9)))
(br 60
(br 80
(k 7 13 0x4a44ed13869dc7090d89a7c47a544c85535e2e257178088735de61d5f6810f33a88fbed3e12435926818b82fa052a3cc3ba7a9f2361d60e950ee204fb3691d9090799c5c40bbd4e41c8b11e951f683bbd46c3116445021ec19d9e2a85322a04da444933e861bec1b49b838737dc5c94c344d926ef3aae489843adc1d50ecf7d8439d443b3ddeb30a2c1dde458cf8b867bed0b4f87da7d175b966ad)
(k 8 15 0x1869f136a4acc5f8235873518729081a49059da3f1d5389b59b1480a0e4056e41d16404b73482da2f0126b512a7312633720f218f90536c53a6e4fd9e8bbec90c2e7642d954748bcc44f9de630d54f9de54d3790e046dcce2216c7320239c7e264442052a47adc9da2259a3423e22486169f6b90719f3b1e699c448092788acd36ad116598d529c82a1f61408db33cd516e6dc764229cad9890b43453c1c45e63053b81fdb68723c83a1e41e668b16e4c51ead11677a5c3fa0e41cfb494eaa321e41cfe21c8d5390724692c9cea9b88888a9c45a6c5bc14679174d86953bee761f68f20a888cf22eb745a9c45a5c6a92140a8e3e43440a3c839f66725c3ce4223db622251204439ae75778ef86a8c29db645cee1d51177a6d26b9))
(br 42
(br 80
(k 8 14 0x3cc83a3ec32acb91e62048f83907678775cbbc7da16b325279870973079ac3420586405c29511f839722dc778685b9b44996d0f1723ed2f47d872120e53c350241cfb2e5de4bd1f0baef23ccb4a96673085c5d02869174a8956799611a26d031726b0d1aaef3ed7223a8bbed667f1361112ae0e85b3cd71468720e8f61885a1e6bbcc40a1e368b1444fa20d1b0722efb5c9963ed668b07dc2c839de2e42e1a4a8fb2554626a9507536c5c7db3d6241c7dc5c85c3443a556e569291029582b951e645da9368fb355c91742d6697)
(br 86
(k 6 10 0x8b1864587739a5439a228d1367502da2d621dd112888b3bd1a0eeb106da4d3b94c8490c44eab911e49859c851a44d2e242ef2ccfe6911e41cef14e95399013f88f4590b117116ba2689)
(br 92
(k 7 11 0x9b0d2972ba930d22d8ef558a73bd36751464b8970eea3498934d853a2c9762879a5c49a8c519568b328fb14e2281445d54da146931ae3f9dc5192624d376914e9d885a8d2624d37213aa044443a9dc838eea720e6b8a779aad163bd0d47883881a29aea31e6958cfb58c68b1627f4988b16e814b9f45591f41c88aac77a4cfe4453b47c79aac19d4e19d629326d161dc33a4d1124286c7d2e8d)
(k 8 12 0x2042062265a6c8d9568d0fa6d9de9319e4449333dde21d66a31ae4d83ea4c9b409076d8fb235667318622e77968c388a3e3bd269721683912469172ace13e8812fd273850e3bcbf61a2633c59ca4348ef2da043b9cd368b0934393689877a1ce222c9b29228d26ef3e888a5c47ddea32ad12c518630c87328b747d0224cb321c24966a7136cf398cf2ac7345845cb51f4b89724f0510e398d2388a740c74398a74dca58a95))))
(br 54
(br 80
(k 8 13 0x41c41d169b1f4cb0570fa81839de39839a5485c3417a6e41e17174b8953cd0d20e90c5c94bbc45e0e41d2a86a5d4e22ccf2270d21a47a548389b47bbd46c312a38513868e141cfe24281434e11c27d4b843e270d11740a1af30d71de2e42e1b0739adc11e7322d8641d6ead13751616808d7899c227d0143536b308b42ca7c3c5b8a725e529ac35e62cc5ed02311cc4750225e6b4f7d885a2c2c5e6ef1062c52e30ca745c5c42eb2526529ac360eb9)
(br 86
(k 7 15 0x45c29d2a1d51e0ccb7499a44f8ef498f6991f64c90b49a04208d28904144a8c0bc34cdd217d917859fc45e16204b183a2c51a764ed1f39c4c1a51782a1e4ec88a76f38586945e0ed70ee2d87f3ed864b53b1df1159a6c45c51a43117988b8592d22c8bc7c4587539c460e14e4d0fe39c4490a2f1f4edf6b9)
(br 92
(k 8 11 0xd54443fac4566930d1de4ad1635d462c52e43c86a2e761328b1de90c4458a2f0f0d23bc369222ca325e3ef319e5387f1cd360ff2b4b94625c4b94e812568ba665a22ea7256998f8a323e1a5365194e81111539f45892e8d19e1372b4588b8ba6693070a3b093626ca30ef18a5ef628c38a6f224ac9b3997b4848ee44989cc4d8e626c99459a6920fe5194e811f422ef633ce61a69e99968a31ce76243071472b53e3efb)
(k 8 16 0x204b9c44889dccb21a4686943a9c3ea6e868cba48fb968fb8890d8fa7c32c816b9c22063a61a4c8f8a74b461c451f2d89f21cb33b9071dec3498d765a8c4190e4091f3e829a254e444cf1dccb4d85f93f170cb6b93661c3480b6d2673186438204fb1d53839c74e144d3e2fc34a774919f2d1871132d364343890f1d20ec349a2c4d98635cee106538b27522435cea779688b916c335e2245d138f90721cb72528bb0d269726e458978d8b325cca2dc4da2c3ea7c43acce627c4db3c24d0e4dafc3bd4e1f71f4fb0c4b50e1dd1339936b36aa64658cf32cee0cab7498c314e3bc930d458869a4434d32d47d2e20e97092a726e434d24ed1f3bb3cb310e3ed4ecb39a54445164b94625449a5c4a902a727c44a8d861cc399a420cd2498b646a0483a25363bc9723ea32ce26c5))))
(br 69
(k 8 14 0x870ee659c22ce3a0b69b34873136812e85b24d1a20ec309283c34ab1cd2a41c67dac8e9866313641d473f44cfab10ef588a312b1d43883aad8641e262c536c516282907408932565b1270f0b6264ab49a04ca20e7710f539a477c7c3bcb241cf39aa643ecb619526813a8812c483a422dceea723a3be0a858a779aac268f341ed631a4c40a5cfab920e478824066247e260e6816b93629c839f69347c588773fa642431f2d90726cee3ccfb499d572ad0b16189b598a72ac77b0ccb3e87daccc346883b0d2a35d5aa1)
(br 75
(k 6 12 0x204d70c3384ee2ccd27523461a6440912c50b32428fa04ca0f6773eae44dab425a7726f1f5887762a545c9de21d662dc7d10e398c347c752aa1)
(br 81
(k 7 13 0x2c50723489172992b44c935173493b8471c42da2499888c32e63e1323eae52611e3eb0c79ae542ef0ea5b9ae41d364c8931fc3b87f4c5268fbbc49a17215c89b1ae9336d62811361d49b7da02b31e624d1a1dccb3e8f342c589f5721f5430d1366b8c342d4295)
(k 8 14 0x444db0fa509dc4c94e812cc379de2854e95102264a1778b76d8d74a8ef434b30cedb162951b8c3434b315adb2545992a33db62e4a17781f0e11edb1de812cc95b78b329ca19389b2b447d62950faa124da426db626c5c95b173bd0d3b8932649b408992e45ba8566314b34ac3c5389330c8d2255a628b33152a30cb31869550c8436cb3262814d87d4991a4a47d087408c324e531d4a89530d320fb53956c31324ac75136294f0b690a04859f6771f69512a478b749b5d1319e59a6d5a10307136fb11e26c99348ef41cef490754cc7c26905408d71c4ca3ec8ea04ea3ea4d721decf1f64195a1cd1ab30b78ea55427f))))))))))))))))⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem bundle1 :
    ClosedState 0 238 (0x1002000304000000000000000000000000000, 0x410c1049040000000000000000000000000) ∧
    ClosedState 0 238 (0x8104000000000000000000000000000, 0x410c1249040000000000000000000000000) :=
  ⟨(br 157
(br 83
(k 8 17 0xc317aa383c976bd42dd443d4fcb94fc091e94976d50b3429a630d76488d54ea94a0a52a3b149e911c28caca52a4a51b6290f18a3146f8116e8f4a427966bb6a82ecd244a74619516a9c29152d746197dba9294a94f465aa214912754b0d1561825ea16ea5845ecf5296a9492ed2a1e4b0a454a56cbf1876150d8b1d1224e91d5d52a2e4d32445fa754a17b0f49d3f5858a2a2912eaa908f5b9769d6ad34a594111f9e97eb91eeab1a647d569dbe84ec7daa47e3627d27a9c94a89634fcda47eea2aeba23f5d2a48faec9ec9ee647cbb1eebf4fed22ee3249d29a5cd44597628cbb3c8bf2cd0a3553a30d1d17254b5462a8ee114d8f97ebd308ef176d7206ab21eb70a651afcf657d5349d61202ad0bb8f9dc61a25194a90f2c6a6c7cb1bbe9745)
(br 95
(k 8 16 0x4ea7c8dc344ed24529929a8b762d0d310636497a708afb248faf68a2266a3258a8b336a697922479a76ba1c264a0d75b1aa63dd7524f47ad96751c5497af72ceef28f27b989d52493ae51b09fa6dbd53b4a3220c64aa69d146c134e972527a23e85ba855e045ba3c7baee4a10a9d16e8eaa54a2c7251931f4655ba298f29455b24b762d048d8de949432bf751165eb1437a96ba5d4b6a961a294b7a696f54e4a5866b4f1c24953a4d55a49442bdc41cfd2f5588538470a444bd569d52ccc23ead458ad28ea548947101adc9d46c3)
(k 8 13 0x3243b9165095a5bc8718649c5c5490f475588ba3c62a1d6653d6751d76ef00ce9345922c922ebd5993324abd5d844a1437a529d11e912cc50d52bd0cea88774eaec48976b955b5ca19de11f7311f6324c64d3c64a9e53d72d755bdc778c9a0a9e5054f3789d53cd31927baad16274d32ec5e9eeab2ce4a32447aae2e17651c9c3ca1d473bc44c5d869f2fe8b9275bd473795d4f844d761e4965e5055d193252e6c309d1bee65ce97331561cd3a4955293778d524c37cccc30c98ba5e2a75d87a3c5d96722e6614ea6d7a78c31bd0f29ea0aac18516274a679b5e8624c37a1e8b0a13ab4c1ab1739925314c24f4a193a74a30d649aa566b7)))
(br 164
(br 160
(k 8 13 0x2b452e533d32abed74b18c92e53a5488b2fa35e9a2ecc99ea745daa70aa51920aa812367ba144f96e6d5c91b3dd7a24f793173d548b93858217f8122e58d6ea516e55b253b252dea98ab45d3a58cb1acf8b107a78bbbf97f535f67a2dcc10a96ba969a2dea54f6bb752525e85534cda528b91b55a284c90c294af43bee622c975fae50a385525b45da94e11168bb253b550c97b8bfa38bf3bcb9c5917949731ef851c27bafd4fb788549ca7c5ea6c5)
(br 166
(k 8 15 0x13d253732535512a23a35daa5eeaa2ed2a7930652155259e93f8090f245011222562e94c898a4f9071ab9545d866555522eb7dce664a4952a655b14ca922d5a78a52e6ccb557d1ee60dbc8bd4e4b8d27e8f9952fc5596ec52d29198ad5a78bf1ab691af731aa70d56662dcc5122a58b9555a45fac649d6e4bd56a54464a9d27e38555446668b84e9f498e571a2e499d4cbeb567a4fcbd808b9e2d5362dd42971a0ab57d76d512f5f97d5ba953a808a13565257d8b5d)
(br 142
(k 7 9 0x2dcbf2fea1885222bb17aa99f94b4c46a95fa2cfed6a709118592554a95e895608caa5494d5494a956e2b6b33bd8b17041aee7e2f35f2cea79396e10b3f2e7275f8afcfc55d1dde4fca5d7c5bd1e2ec3)
(br 148
(k 8 14 0x14f1a642b2aa52c6afb54839531777348c2ee1e35d4248ea254cb1c8d6e7d16e5ad924f9ae80a2e9e5dcb6ac683a374f19787dad4e53cafc1cb710abf61d145cd271ae93a2e9e56d3f52e2e354a2879529242754a6a98b8129e97538852ec5dac6a561cf45cf2abe85fa74a5b0497b24328a33e887955423dd0abda2864ad653ee79523f7d21ebd4a88b1765f9929d5285da755f6a887d8cc162d749998f3bca99dee6324c324ebb0fe4faf60e22c6b9df330d25ca9d361e44ba9499a757f55)
(br 136
(k 6 11 0x16d654a3a7f752de55ad653ea654e8f2516197a675d2be307235f445b24caa74878f2bdba94b57daa43d4b2be91a1453a4a61a445fa754b3d172a1a5e30e7f55)
(br 94
(k 6 9 0x13d5ac9ed7446e1f252ba1ee85aa8aaa149510aa9ca8a9d1452a7b5f24f7352f12e11427093f4f54bc4b54a393f27e8bb589edd62e32b3d24f5514e83d15861ef7915ba3cf64a4bebb7d)
(k 8 13 0x494aeb142e90b5526697a945468a2b67a5153a214bb528a2aed8b89236979554f7161d61a2ecc12a487a74952968a36cb32fea7951a6574a3c95825ac9eaa7255757e2b49561df416baf9569d2d751156c5a29532468b2ea62c5cafb0e7a54ca3dce4a2bb251735528a5167b892aa4e8a5a2e55c22eb172f6c31874512f8bd54a28a597d743068e60d174e9539ec96fac9169ae8bb9e8a9aa9534bcbcc34779433bee683d5491abf452be9794ba8d74b38b1ad74fb9953a58a9dfd61afcf72a49ca79c33d27a6bc8c92a8636e5dd3e7b7324a57d6b9eabb4bc48709d4a1a7f79123511ee4beba2ed4792a748ba3e9297b61cf6fad5)))))))
(br 80
(br 146
(k 7 14 0xa71665d9dc5ea245e8bd305566987baacc95d8973bd86410611455ed4429ca69da789d5048fcbcee445122dcc14d8d7304c9182bb27e7adb282a18d72ecbf92e7f23c5ec3cf710a9f9e8f727c9ec9c5393f4b1872f3b8c313ac9448d72ed36831a630e82141a8ae48146d7a6d2e68892fb88ef35e9b33)
(br 162
(k 7 12 0x354a52beb9a06c909d648d76a8bb304b716e25576bd948dba68d51015b98329ae9f42f46bb24c12beb3a789eb24c1aea2c5d94a2de3a34daa49d2910fb9cf455cfc9ea7f1f5ea9c5691f1169f0a594a5c60a1e0e27b2713f1f5392928dde49d815bb0c205b61851f16ea95e86147d9235c5ce0e8faf489b24aa1ee8fb250a2ed4b41)
(k 8 15 0x8b29c5c9b63bd863bc6f64dcc3dd165cc3f9b4c7a22794b97350552bd22f030e61cd2e3244a2ccc31e8f74348da5c81a8c5c986d336859b4c4baf494b0cf22e48bb252216ed32ec77b253a750c2246a250e3a5c52903d99e9434cd21a4f2549238daa9732669fe94a1a3e9989722ca92469f8da688d30225186791869117299aa4538a3634ea1a55a3d14f4b90f548a948a2225e0629e3e559e91f1332d73d2ae55812667d2a491ae88b27a409176d83aa0666b7155999a6b34eb54b08c38e8c123e93b0c35d72c99e9414a6ba1565c922122ab8eb2422e0e77a2ec3aa87513ac9116b314619d4ec36aa1444986236c34b8ab5d840ccc77b0c5e97624d86971865bb4c5e96661a2cf26551111ec92ccbb48a94af8ef2ce665cc36a674f2986aa9b330bb61c4494c7c94af60e14b3f20f2f17641d862dd925ecccee95)))
(br 143
(br 83
(k 8 15 0x12a5193d4d522ad0e645d3548a945068a4f652c109d928c1152d513aa52c6a0cd54508179840b55221d9e9454d49fa449f838d52943a95735568a32523ab4c54922d53bae4a294646c794b8a6a8a7910aa5117296b8852a5b64a5014fd56bd1355054528b2960842af44fb04ce4344fae45ea6b293c8e12941dd024a952d54e94b296bbd0e7ebb12e9398517b3d428e14a46da7ebda294535a46ed6bd28f1113ea2d34c0ad741928bd4a45e93eb92ae6a274911e64713a94d2c7b52afc9898716748dc67a34cbba6a6a28e8155869a833d1223bd3441cd5728d84fee347173a3d3452cd541a287943c3caee52c5)
(br 139
(k 5 9 0x35461a5c4d5729f163a7a8e56d4f14b4752eba5cd4b928b93069a57d5d53d3f52e7aab)
(br 97
(k 7 11 0x9520ca3122ab2945d9468719248891528bd51a5c53522558c919291519355155abf0ab4383ba8e8eef1753aa4a4a92915a5ccd52526a7519295368731263aae48f0a59392f293c90d2ad294283aae5229f)
(k 8 13 0x94a744d556c9192c5146c112e4faf488a4e9aa6228e52bf1564b8c936cd34f90334d7e17b511d5ae23cbb176d7145648ab5ca7ca1afcdf4f176648ef479513bd2e296931529729eab6b8db23486af4a28895493d42922a51929d1925150d5ea8c4e943b4943b9a96ab5f864d143cae4ab14a9d1c25157a1d49d5c897649f46b947649bd3f250ad9a8d715251afe8a51d8a17664952a50ab4094a27d7a2fd93450c1558d72ed53352ce64b14fa5144f9465293529552bf28e6bae49397e6baecc53786d867559a69f29ed713a93947a794f56e8abf92d04214c94f8bd32450d7a9f6b8e169877a5c4994364972d718264a7d5650481a7c56b84a28974f946c90835483f1dd465153ebd2e681925a1aad7e8b))))
(br 129
(k 8 13 0x28b4b4cc55d0c43dbca0a675f0a9c94a7a59255342e57aa7a1c3c5854e325334b8a2a7a9729e1e2054d504bf8f65143f93eb9a1af41ee7a4d6865c87f5eb549993550686c96bd3c53864aec9ea62c314ea1aadde29f330df4129daf4716626c9d1aab317aafa5c47a7dae535a729ac321a548b943546bd5f95129e47b84a3c445ecd4a9a8a5fd354153c9c274a7acc2752e43aadde2ad3e0c33bd9d27156a1a1c4786b5c93a975fcbc6b9562e4afab66669e9713a9f599532829aae4a7aad4f17)
(br 136
(br 78
(k 6 8 0x2ac9527ea0885294bb9edd45fa5e27e821b6bf539270d242afd175525e4feaa20eb79eb54a18d34ce4e17f43778d52ae5f25)
(br 72
(k 6 10 0x27ca324a4593eab0c227c7564a544cd7e494bb3789f956bf17ebb5391641ca761a942048b5f89e916ef1debf11f0761ab45582acd5552695520ed54967a1366f1f48b0856d8b355a9ceab9)
(k 8 12 0xab1668d1aa4d525409354951a44af48e96d9a88b226aaad0695d8555e86956a549493d4950213e8b448b32259225c5c66a811aa929f57227a22d73350d22ed7355568a72ec9496651b24ad4a9b44d93e1fc814bd4a26d5a1a47d4a89f2b5a64bc6b8bb378bd3ed3c4f57325112c30755e92a30d4a2e55aa74b8bf11e5fb0c5f9df250ea56a9d4635c6a9845e992c98d7b79ccaa9079a8d799c9c5f8a79a90f9e8bf99a5d16791253c88f3bec61875514f3d9f8bd30c29ec6ba99c99925aa92530e7a7927a5fc6d2e21ea727cab0a7b5d56c913d6bae453926b330caaa4a649721735556afd1630c9f94f59c3ca3c9c55987070f28d9074591d1173d9fafd4685)))
(br 94
(br 185
(k 8 13 0x226adc5d0727b27177471ae4ccab8394793dbc7b8b39393d8b8bb83d7c2ed363b89b22dae35ca930439aed4e2cc83d8c5b9e464a4d2e2eca712e5386145b5c5994f1717630d4f27156649aef73fd3c2b5ee2ae0e29e4e14f0712559a66f71162b50661c9d2e18441c1c56bdc86c9d52bf14b545aa544c55c8b325c4d94d598d58bd3cb8d74629aa53d4b4994a30646a74967a17ec5544bacf45997ea6c968a172bf15392acca29aa49572a7a3809e975fd9c39a4b531124d94f6b8815fa2cae94e92ace870f1863988b4b97622cbf3c9291cd822ec93c3445a8b2942892ae445d1493c3445aad529f)
(br 192
(k 8 13 0x28c40b146aa4a251023d15a5058aaa97d92d7413d43d16650bac540822a2c32a5d120bec515651994fb451ae21ca79f89326e1e15a81157235f8c34f8d727d0f17e6b8b350e1f1b1265592920566f710f349024499d2e27c87bdc4493f3f5d88b1475f9419f93ef714e52c3c619562fd030751a1443d36082b910a92a0440a254e499291cd3e2ccb727c8b8b353e1f1b14e8d99d2e102675d8a74941857f3f0bf45c9c5693d40c1d466d10a398853168a928b3498b35295a2dcc34f90f24c9f5d9294c46b96e3f21e5393e9329e8793e774b8bf1f43a85f42a9c83b0ca390f9ec95467920e8b892d045fccca0d0c6bcf5ee18b4117f332464fa1f3d10b3124e6bd15163145fb844f573710d59e8bf62a04f235c5fa2e7f27b0f17f4f8d88da835514a20d8b4d2673d0c253d167ea9)
(k 8 14 0x7f2ec9789b5d95f55b5ccd93f5587f4fe9635e1eb7117a7a8654c30cbf4f0abaacbe0e504a56ba5c8ba4e49d172f94f45ebe53cd71436bd7cfe4061e5155556e7ea70daa78d75394f2ad1635e4a61a7c4fd4ea093f9989f92898a7ea730c30d047bc954641c7b9af2516ba088392a9e999f44c61ea7172c34b899c1ca1c3cb7cfd16bf0b72b49593935516de14f55ae883cbcaa913569af4f16641ca6c590ebf2630f4b94120f631135114f3f5d82fa0f4f1ef3f2aa91afd0f5190f24ea724c5c8e69f0d227c694689f4494140a5c44a524fd02bb11a41ca5afd02a336880a633520e44d1444c95824c4a5d7464a5222e6225e2680d544fef2629129493f89a63450bcd068b0d0eaa08bb6290f44c950a296a2a4b792baaa941c69414d6f26115392933a7a2686d44cac042fe4a20f453290142a245fb15539d)))
(k 8 11 0x1bc91a8e4ceea1d69b4f09fa3a965165251c55d3e6a23c4f99c1c2ce6627e8e11ed52dc47b269ef71ae41ede3debe314b3378f735c5b93c4b9be9e3dc9d478a7adc92b2447b0d3f1727a2e51b514cc855b26373d15735a789ad553d2bf5112e54d045c8d7548d74ed366630c4eade4631492a7462aa45ca7a92aee8eef29a12ec98b94f458d55394716b649ab4f9895332459a9f451aa64cc64a5ac4592e53cf6530f)))))))),
    (br 96
(br 146
(br 94
(br 142
(k 6 12 0x5054929231c55d2691d2463d644ba528227e819e957595495665285216acdd4205352247a2370b36840c3537bada499a2e5c46391375566273923231d3f94863a2494a927d128bb27e85cf50b45)
(k 8 14 0x599261d4bb478a94492b4a537131f611a9b918a324e8e97c3c2ce369b9495765255c2c4d96e31d271715624c8d176854d9291772122685d451223485a93711aeb115d899af29c090444e9a3867a15eb5a08812348ba169244d49ba85dc4c8dd26ba46cab089ba90b952822ae168bea64245cab1578be067269146738fb5b91f11f0b5d95e4fc591172cce50f2ee9195785aec23eea758991358c86a2657cac95d1c8b8ea2adc3399d8cb21a85aee4e1354d90249c2c85c8dae7d12b708bb1575dca44fb1c4fb9c55a52ed8994739e3232c89aac899f6c722657ca62f5909f578bb0b75dd044da7e2613f0f708bb9184fc4dce2148913ea3cec0d902d714653d5f5d9af1329aa0c9e1745))
(br 91
(k 8 12 0xa2bbc50a7c5c956e148c95c747091a5992b4f9354ad02e7172898934a5c28e92b73c3c7393e57c6408aa1286af2e693898939989f959134ae770d1c25c8af24c4094249a6df627c5cbec5cacc5ca76ab9584fc7c26d1aaf156548a931e722526d29ec72d69690a4c31c9f468eaa189855c4c4fa6ca0a72b991c5c5088121a54c74fa157310da1cd3e0e69f2dcec41976114b54fa4c5993ea14d89d106a124d0d11aa912649d4d469178ea529f136485ce9d926815c8b34ec4da26932850f0b)
(br 115
(k 8 14 0x24ca5aac44ce1518aea8d0e14746c4d5632c3e9353ac4d26c71721c5274387544e6a2bc2455f3515f4d4691b44d63030ea8788f2bd0631c9d4890b44d562352b23a9109146b8446abd2621689bb476d64a1a273516a42a4c87c8d0e3854512287c4c9bc9d62b31261cc3fa4d13559472fd2b4d45cc5c8bc645250f0f25713598a3226ab2758e42d2744e062fcb3226ab21ea713148bb45cd044894f3590a04a18b32ae568ca2e878aba4f2b24f2107359c5c85a830343d721732b31c7092e52d3539aae2611e5f91d49e5644c2c939571743c59a6b132271948839a06ab23a9ba061ae269190b2173795acc59a8c9ba0687aed0e1f71726a49c4d5e9f)
(br 88
(k 8 13 0x10f2464989f9dc4c6997f17262de94951f1a63559d29334ec4dcc5274e91743eea45c9ddbd7d4dc9da2f1bb482462eab27693c345c5964ed771b28f3715693a767206589aad0d4dc9ac6ea25c55143c7796713a2bb48989159a1a44d52274754352721b755748ea4f451666b8d754b2e924d437d3c9b977592b24de824dea32717e5a52246c914dcc6061ae812a4275aeb313a9f26e98c0d26524abe9458d2257eae51a669d2d499a9652e9249e837513aa5a6e1af038dda44d976384b22075913f29d49594a6e35d113778a34fd16770b)
(br 85
(k 7 11 0x1311373b048cee071b2bea392ba7941a29392369b10aaf2e6770d1a6958914767646d5e5c93f2376913b39486631713e1228d1429f2531d28b41698b32059657caf4ed771316627c469dcb5c7cab9769313e47c9f63cee26e108eacc47a7da626c47c4c5169f1d6581b88540d73631c240c9f9890d2a63a9b10348d3c819de548834fced7e1dee11a4819d427e768188f4288f49a05770b)
(k 8 12 0xbf19632e76a31a6a9122a122e4897255ccb8989126e62b309b419214891ba39173ee7697abc50a0642d2b8e8912ec4dafe4e42d172068ba6e62514a310ab3206afaee2631c94c4d5e9f1765f8bb2368518eaca44539f48da16878e9170eabb13e85afd721370323a4fc2c4f97259c5e624ecbf276bb5790b57ccb89a4c639174ae1e8c85da528517651cee161dd1f4ee2613ed318e4fa6c57a46b328d1a17e2fd3e538ef491464fa368b89f89cec7d91b242bb4da151f4092b081859233bd2434d8e4ad768547caf43863c3c2153e5488d4852b59c2c4fc644ad3b63c4c27d7e245662569f1531b27295acd1363c5d26e1))))))
(br 134
(br 139
(k 7 14 0x14b1845ba25652977529739189256b3cd6d2bad5494a72586ea85266aa889b49334d6ea9ca54ba9759c9292731b1932b57d3c95a6a6052bab9555d49ada55d998b74d67e34c8f9233555673132528996a4750ab90bf598d317ab74d89ab2497af59727127aa94da49575968216e55d56721573913749ba949594aad06bb3b)
(br 142
(k 8 13 0x6f29c538c2448932addb6908d3b6d2b895fb0dd42de66768eda0e041f56e2f4b74084da4cab1569176a021da6d0b7409f51224c69a84b3a7628cfa811725e8bd3ed95010bda08af76a028922d14b296252cbdb88a12c6820d493d86ea2bca147cdc9435729749267a110bab88a8906b65b4826ee2ba92254bb43693b2ec8a890fa5eac673352ea5b96234cde276bd162598b34fbcc9dadc52e8b0b538af16665af4c927279a16b12524dade662dc891766d4d42ad54c685e97c5dcec3eadd6345a0a5450afa15f334993e2be63e05611264f89fb0dd45995657d3f45595da3b49b28a9f28290a8aab85885a7626d02a7252aaa8b331a1c2d057a85)
(br 133
(k 7 12 0x12a9aa8ab1175b29475a93329e8abd17a9f0bda2b245896a4a54e4f9814a48d92957f564b162959846ba345ea8d373b276514fa5a8ed50448ad65654449ad6522f4d71969727eb71ae48a3e671317e4d56235d9214ed714653aed7a51d6f270814ee8a3cd0ab9)
(br 148
(k 6 9 0x2dcb32ac5aa7c53cde998fa8d16a4d85b9f52ab122642a6a8129ea893bc08fa2dccaced272e56a4ed2711b3954424cd2a8ad6aa9abb42276daa9134aa6ac9)
(k 8 13 0x14516b2f28b472565396b4d0aa349653e895dae8b41272beacea8cd45a8939991b1277726b63a091b069a0cac64cbc46cd69e1b4c0ac4a3a6a2ccb7a0af68aaf11a9a87d28e5643d2f17aa0cac53c6d3626cbb2832113e5bc7ca2cbc9c945a0cad5f3b23e090ade8a9ad04fa504b15ac4c3e91ab9236177351e72fa294111a659455dc6c32e8b2f28a1848d5fa1e5165f2b28224d43a288d5164246e3e5165eaf9d93b143410d2a6d5427e8e2dea62e2b154e762dc95e044195f5d14295aed4ba0d149da8a1a65dd1682852be59d3316f1fb485aa4545a8cd62646d2b126b51025589327c59a048a5ad15722c52f1625a65e162cb2ee8e871769f2565dade4eed)))))
(br 140
(br 142
(k 7 12 0x10b256227455e9522f58e7d2162f54b2970b9a96b2f67ea727e32c6129c952a6a928abd8592b2f53f89ccc73a8a998a9af4a918ac73e873a7f751ce1f57b45858aba8b35136c74fe0f4125252ec25047996f595858a614a3d852a52c73cf6ca297352ca95b484da3c42aae725bc558d432ea60ee8732a9155933479d4cc8f326d65585595050254a144091e63a56eb17)
(br 162
(k 7 10 0x9f10a49c2c79a8f0f266485e644d563cd6e1c30b0fb1373a047984ab2e1627c39acdceb10d7386161f4ef4ce26c915e54432adde6738b75aa6615f298782056ef38385aa66b4a7ad71ae5196a99c4e16bd)
(br 158
(k 7 11 0x1334089db29d453a2eaecd45d89d818ee2ee3ec5166174ee8f89113e754997ab50a7819355a88d24c9f799351c2b55e88541d92d716a8b8e73ce9e3cdaeaf2823855db294d5058a45c919a95d5acc4276ea4cd8a27d6b27)
(br 166
(k 7 11 0x3144a5cf1312b0b0af9a959629356b93542c62d766293a9cb298a8596543c739e7132270b3e8ab43c70c2d4f4f0cb9a9752445ba6e622455918b31578cb3164f1713970951ca9134c4989d6ea576ca44d3162d042f8ee57a3e2552149898c2c57c5d622c4ea40cb6c4d5949d7ab5)
(k 8 14 0x45d2724f590beca995b387dbeb84386fa46dd46062617a58d04a5ca5c222499ac55122f29ca97d1c2bed06ea951ae98829efa40d172f917b3b8455dc331428b3b02e12164d95f314ad94caa2e2877d2de6251e7229d334bc79c5eb255d651ce93a0457a36822831358b145675a4a72a17c4922f672deca38489c5d7a2070b13a47c5d62b517a46d264dd592d2ae94129c6623cbf931755d8a723da675139a7df60653cbeb1c95ca48f8b89327d170ab3e8c799b9c1f4b5aea72bd1365ab2e2616a99c0c81c5c2fafa32e2e83d3c2c533738c98ba531357893324f31270b1c25b64223ca7b49d45968242d4ea7df424e1642eaf676b88b96b6915e7550b5890b45eca0158b5d33a2268162957b2dd66335)))))
(br 142
(br 162
(br 74
(k 7 11 0x83af50142c5ea16808bb83dac4a5278585bc9cde26abd39cc912b94adc17d7ab13ed3c2cdc21f56e5243e937295ebec5b85eca4fa26d1b7d8f316ebd838c529e89ca45eac617412165b91342e9644f029ca4f33)
(k 8 15 0x5596e9749d3511e938bb76893449144bb144ed5625d4e8516f858e789873314859f89b44e4244cf39a90131469a473f21735539494ec85cadf642cc52177130a89cfc89c8440cd6829f2468d93f54cb9cac17d024294349293378593529ecb2bc9ba7f57898d3127a7a6e2449fa1465b167b0b4054e39c8514f85cac26e17491a65bd4df61849a8c313216fba090b10b3f4d666b31367399229d0f708891f56ec707323d6e35d421f50242c4990742d4e9988730a044da867a136a114e4d887a0a0495ace4ae9a4ff02ac851c2e927d9486f2167d58895bed3325638d049fab242d3fc2971aa8859f693290fb508b73ed948a26643e173d2262ee172929e7dd950abd))
(br 186
(br 74
(k 7 9 0x10b2eccb34c9094e8b85d94d07a9880cd6c28f12b22643d06a653d2124f4119659c5ec28126a9f88926b012ae9fc2d07398e14fc53cd51e087a0c2d0f41d033720e0fb133ed7a1fca9738bd53c7d937175b992c7)
(br 66
(k 7 12 0x614bd1ce4f5564066e57d8f211132f6822a6b3530bd3989f21d8e45d372aba9479214cc89a62c7c99592b3b120395184ea2173d55531b3e64a09594c7326749ed06e21373d9090b2168ba35537d0e1368873855242c9b91eed90885d4c7d8fb214ac55c5d7b6110b59ae44ce825967e506a65f4a750531586423b6264860e1db218796527a99c84bed055909b9e95795d862e81)
(k 8 13 0x3b480af4504ed639019b901a9ed445d522c57a2a58e490b7369011a57b612d241cc2a0891504ed3689b2251a810479b45905373941abc856627eaba42ed2429fa9c89a434112247c5d3e23436a42b7166e16385314147b84a9b5c87a8229e2e8718e4789723c9244f3211f0b49ce1b09f57a54c98c8473a7c538fabd2a62ee430f2421767d5ec1c186823ec4c1849749d0e24dc223cfa1cc9748c5d027517a31e2e808ab22680d4c5ecdc44a02c716858aac7097b5317b370e68bb1c9245cc71f4509372c4fabdb08e714ebd17a7694f0711276c4cc5ade4eec3174094b2ed6f2637d27241d1340d844f9035329e76961a0cdc44ede5a6969cb1c6a32c930fabd27c5591e4f98f07242684eda096199c4c99a970114b5bd562ad57b08a0d2d3963c5ceb35)))
(br 156
(k 7 10 0x2528d18ee134d270d77088f45d6e31da654e4e950e72c44794e9f878f3838e789846ae51b2668f1da214ea9d96eab8bb145e863a15da4c66631df6214bd838e12dc48b1ac51c26993d524bdafa145ba562f6518e4f8bb3b54e55e82a791b8b91f1f4b0d3cb4c5c1b58e55cce2735)
(br 192
(br 66
(k 7 13 0x5c49e8b331e522f470a9ced3ed034914b4ce5216c7f31d03412ae666a66394b4ce5359256a993b49e924ad3349eb36105eca69226729a09014a489caa54548c732a694f8e73850e1c3491da46d37411cf611cf594089f46b142a4bdb089f9f681988c745d339491727aa92f6b36513156473d862e564e17d90722f57a090156470d866755)
(k 8 13 0xe122e3d27e5bd8e31d49548b15e839dc457aa54918f54a3493a7ebd8b880ed44f62e76a074a4ad49102b091b4697b17de8bd1a670923170944cd02769bda08f4eb551123b5522449b136a9408ed0559ec5c8bcac26d024887b49de88122f3127b592b22a663c5cfb40afb49d284fa2455962a91ce47d5239d1f06a0495a7e2ddf655dda45e8349c6b1446d07a0917a4893ac48bca489ca9171370127e89aa8b76292b1f7491124eec317149c29492ff17aaaca3dde88bd344ae2f491338ba0f4116e70b14a69318bd948b929b0e571a95))
(br 180
(br 154
(k 7 10 0x5da9c99c4c5497b0b2924f49e96361d69275beab171766984fbb4a5a9d33858cb2fc409976123c59b1e2e22e31286266d0aadb91bb78cb9391b4f6963cced297418389f35c47a6ca5a46164ce27bd1e62ed0b44dda5951b09b8d8bd0f55652d8e8132646ceb9927a12df62fa5)
(k 8 14 0x1f4451c2228f44683b51aa931c236029eaf49243c2ae2f3d17ab122e30a2426c62a4bb50231c2046d8baa695aa4a9a8f854843ce7a58af6c22dd17102b0845128611eb8432cb98b8d780a0f273ad543b5522dcb331c85aa5024accec845487b49de854a1642df6811125c8f4548974a4c451dcf21216a0cac70d4c998a9a7a833f1da42e9e42df6a0d271ac518e2f54924f8522f555885bd8602204c7448b76294908f588c780913951c2c511ecb91793d546293731eaa46eca3dde840ac254d61a0e1452563950faa6d971a1934112239cb1309139522e64d54da95))
(k 8 15 0x3eca391742eaf7d2669fdc47d8637099242ddb49236b796f55efb41276a3993610fbb7a4e3ed174b8b72860255da12e7711e7855867a2051724f951f7414491734a49cdb9522e36ec48bd04ea45c5f6be54a4ee71f6c9101b689baf91793af47db850b5512b94947534751f689a09632eeb1abf8d0926d214369d464c069253d33b08c916e708e14bca483a245d8ea449b4949c285ca893917368e142ca46496f011f68b86d1c285ca870bee8289aaa54599c239c854688bb9c89bb53e3b4cb0a239d024928e6590bab90ba4d9c751522050b3b558972bd6ec5282646aa5bcbd27aa9b8937556c249d37142a92aa9b850aa4bbb88f77a5848bc9c7694f6f20276aa44054ebb369175f48bdc74b35))))))
(br 148
(br 162
(k 8 14 0x738ef55abc9b2e425df64ada63ed463ed4f242a75d8fb4ac77cec95cc5364bdae2f479ce477d2c5392abb1924393e851664aa5d5e12673a0487166b71e698a7d730f0837d858a55a646d462049f55863becab246bb7685da7c9a9629579c1c7389f64c0428e7bc485daac4badea64ac1f57abba08732aed315e4daec5aadd3e204b331cbd16e55cac56a67357389527c76acd357989f2bc2bddefb10e2dd5f410b157ccca78c2d4cf6285ce588778972556ebda09f593130b77d8d749d4e2e4fa13655cec4da844d956857784d9af331c2fb1e6b51de24cd7a78939ea9d6638495d049393642a9c49c9370962b54f89f39cc912b4993565ac4499cee14a853aec5d84fade769b0a70bbab3094f10ea62d67ad70c253ea67d87d51c4c919926bc9d7b0b)
(br 154
(k 7 13 0x1a553c73a5c85a2e6d2aab50aaaa889cccda42d6b6d2aab6b845e86d12fbd5b6c2a69f4799271e7311e669b862e2db2152ca5c5c31dce7d1c232e4e8d8bd4ee96b527673cce264ed574dd7d57e0e13f3727b4b85d7473ab23cd332d6768f8c727e0e2267d137311375985d445962e44d5a4cd622276115651b84fa48d13b69131c263c5eb339)
(br 170
(k 8 13 0xb739c5b8e7939af9529e35de6154d764db4b792e266e789a1e286fb8bb848995649e2eb9126256e11a727838f3808ef16e4ceae31e76e11c2938b35bb9cf3898a48b357c9ca09474cf2b132923bcc7a59134293352d2a2f5495ab8455f5255ecebe9575bcc42b52b46879b850a2cd6ab98bd741b5578b8c97791744d7a2db1322ee130ab93a8b95b4c918eaeb848baf50a13b838fb878b72be2ee14ace418efb13b6495f70ccc56bb495ad6262552117749256e73cc7797aed878c74ae0f51)
(br 178
(k 6 9 0x70a048baf5390931c307406361ce9516a4aa6c4ab5e16525332ce9512aa7abcb3afa5bcc44096ab98bd7470a722f6a2808d75461648e2f4d)
(k 8 14 0x13f52489a93512272110745d5e2f64e154f326663d647d898899b4779fc5da932123689b1dc23cd135cd742089b9d87f938e75ccf45997a44c3bc5c5b96624f1710f0b4f9a4558e7276c789a361ceb3858a3a4ca4a7cb78bb84b116e939ae42d17d292b35d59c2af6ba384d721727070acc34e9470e169243d7b810e12e507768d75657b5d9e8bd4845992725e421f57b1312639d3e27d7b0b13149e925e91349e422cc9faec5e9ab50bd39eda23517c091744c89a2e8d2764fe565ee9e31e937d7088bac4648878ba34739636d2164ce2f310e7908b78b9f48396e53d492de2ee1ca89f18e932dc4adc2bd27e24e2eb15a9170ab6d242524a787a16e118e3cce1879278ba167d18e2bd278b8a76946b9c38d27642156a23bc4dc5c5bc0449c2ebb952be87a164ad7a16f1758ad69a95)))))
(br 128
(k 7 9 0x64a9b21262a2c7c55a9e5ac4c4a9624f57b1b2768788d488af47e4e2634717b3b1566387d5166623c489d4b15acd626e724e5897a35d3364c8c49e722be622f464cc6aa4fc5bcec5b95f3909d4699331a6893af493b267a2f4af196638932cec28f0fa4d9222355e44e7698aae6b17)
(br 154
(k 8 17 0x4f4ad26f7d09f9e9752493d2d4ea56efa4f6a363137771619e8bb39e6f2713e79992d71ae23cb513ea79b8831363ed7473a9cb5a1cec9d9532adc254d9211ee173d3c4d89f2ad2226d1a4dd5a26c7dae9230e748bb49ed754e4ee9e39c9f5acc4449962470a2ad454d849aecaf569372469e4ece726e73112af26c328ea91b088926c5d953611125f70a4dd055d1da2adcf4f3e89db1d6116173aae6627c63956e109f8192e751e6bd5ac4c69a362f53629c91558af23f45798a72badaa25514f593071415a4b5126559f6261962b54e5aa9f311db13488bb2dcbd2ad36204478fabd6bc2c4d8fa32ce7488b332d1e53cbead29ecec9dcc58e3bc55e7a62cc6365847d24489cec62abc9d8ea2b67a62cc55717)
(br 166
(k 8 13 0xe711e79a462bdce950c9a0923a9ac23a8e14ad542ad3b54dc227dcec512654d7d2fa5f59c4e9273b70849b86825ead45b87d28eb59d96f54c4fad44fb14dfaa624d5da0d15da4cd2b2a63e895bea8b4116aa795f3b73881081a292a7d2d5e62349dbb43ea8b412d64713246798af4ecfb5ac76d3d761c2a73b672226ed4b9530f1da204d75e9952e6822cc81926e1157412f56a2ac27e76e1103411ce8d628815bca8af48d4a873acc49b849d9c28129e5bd4fc59a9ba913afaf68b0b0ea0554ed0f132de9b106afca8c51d4fa26c57a3455b2662126b53248d488c55057317)
(br 162
(k 8 13 0x9da0e859748788525cbb892468d94924e17950b38593b53893c2c73a753d5adf44bd3b5d92e4ed365789755d3b1ce91149988bf9da6c4fc9e161670b8d8e7126a9a0491867a3a7e26ed13b48e1e2fca717e39e6227e4e9135e1627c73a76fb1f54f89b2487a264bc9ec2dc224f5f24f2f27e83d4c93d1d3bc493b48cd71371b13b76c4c95a7a50e264f5ae256ed10b3d93c2c79c1efa2764dc3c9dc4c2edc26b93f89c2d07b8af4499720a12157614493aebb45b85b9f5e673a46bd0b75d85dbb64ec98989f3cc79af60e4eced12673a047db2493864d3eeaaf8d783af61741)
(br 170
(k 8 13 0x81ad4e714e29cfb226b591d4c40d6a44e6747156a994f37a662dc44ae281267235389f5a8c7838d387cbc55c935995e5f5a65b97d54d7b3dab631537170b8afb0346e5e3ee462bce11c37d8bb24a3a2e26f2f51d17ca92721e2de2ee116b6dbe8b553c919f76db8af445e266b8d7b691326cd7348fb13b4955cb1a9e2ec59becb5a9cb5b7885254b5be8af53ea70329e2756b1308f7dab71770849abd1b44ca7c5d7341)
(br 174
(k 7 12 0xaf4ecbed0446b247689e9a72ab68fabd113205da2ed3a3b57d4493ba8b8427463bb5951179d889a0df5c38524eb689334a621144793aed0932dd3b952760847d276694e953a8df5c25b4be8fae1a08e14acd75ead4be8e708ae14e941059beb86a20c7ba845cab8512950aa5c481988812dce2d1c408bb51f2a1513b40bb431dda37902a3a35c2176453b48123682c5)
(k 8 15 0x1534eca9a771349ca4a764eec26d49ba09432776152489d070a8529ea494398963b7913504b1cc50a5052e27e4eb52e2b0a8253d394c561428e11889fa4b148ba7685a4e2e245cd224c62e11c28baf7622167db848bb245d9aebdca90345c70c9c83ae4d7a091749c45e766baf4939ae18f1798b246bada5cd0432d2264a83854284dced270d33111e639ce1a50e559314f94754d17b794742e4e27c4fd1d2ee113e4b8712fa694e90b76d047090f6ba4ebd5a89dabcb8cc4a3875147caa046242d17a4b8485d058b3d))))))))))))
(br 90
(br 140
(br 139
(k 7 11 0x11f24cc51362ccbd0f32bafebb2920654d7e8f2968f9294295b8192b59b1c79a062a6bf12959cad0315d79b2e9eaf12d4e885558ef5e98a485412972b11e90d1d9648496926e1126b72f58f132de2965226c91558b7628b35f9471da9d4a490aad9626c87a4c81a269f1f276a64499daab19654add8f311a64d97e2959632c5ea5b6119753478cb94a1b27)
(br 133
(k 8 16 0x81d74aea149b94e9326ec5126bf29a15c4d8b147aec5d93d4a4f2b3ae937b4af4958874292b4998a4dd7e2cc4790abb5e87cc0c5f847c0d2651d0ad304fa8963a08714f642bd2a287883a08631dd223e562cb52d14918775293e27d3234d5d5156227cbb1625589f699deae4a4b12c7411636908ba0d14b184ca52a521a41514979f4e248d4558d443fa1a13d56224a547a8b215e92b40c8697757163a0a8a08341a8820cf54590af50a2a2a0af45497a990b33b95926552ab11e869475e95154ac596d709f23da65047c98b65429262c537177291ae59aac949c2589354ce428f5e921244439524a9bc4896e7f28e9593b3f14a9093648a3d97132567c8d327ca5122ab17eaeac6062376517370922d349899162157294a9529b1627ca443c922819662ad3d54a959731)
(br 145
(k 6 10 0x177032ef57206d74c5272af132a6a694dab93d5352644d4d20f3d5ec84498b2bb627512064c931ab89f2fd2617ea51f2851229347de631cbb24c2fdf35747dc248490bcc5db857b45)
(br 121
(k 8 14 0x3e5372545393747c0c9ab1446df259afc598b39b8712dd1ebd09b96a0640e6a9598a29cb711eb35e89bbe57e23c9593586afc81a1ecb57d3c9a8bd32e6e2953a29f1b4cd1e2a448a64b11354fb4c9693ebf0faa094190962bd86858afc21556bd83b5c2792b4de06429356288f27d7e166795e84d53258afc4c9f2cb11e5056e59af55e434e12c4a0962bd6b82cb84a3aa65e66b212a651df25661a386425e4899aa449b90d95ac54b4529e6297a32c6f2a64ed644869aa517a58d1e0634c5baf60f270ab21495abd8a2c47cd4c3f887a795f2b14b2124335658bcc843ecdca0c6c1f53e3f95eab26aa095e4ca3d7b13)
(br 112
(k 8 14 0x5dcdd132065d85dc4d1b4cebeab21e18e93899292ac69dae56b709baec47b4c47c4d2b9a863c0e825765214f9aa830341c6bc4d564b52b08f5ec4d6e2831b1229988b89a56c72565d94f81b4c4f962bd49d4ca1a6e2f5578990344e5635c4ae06c711eab8a1cd6062f63695aec81a8a50e5ad34391334d6e266bd326a0c0c81c1d562dc2ce36bf2269985dbe66a44e523e521a0b1ca2a6e2ee6a52e5240e82d349d1c5d88569a0e34e1f2f)
(k 8 12 0xbf196579358994544cb1cc6beab2269a865cae82294afb5889aeebeb7196578cb13291988cb89848cc463c4c4d52251656af55857b2c5e997135bd4c65a62177215e848b2d4a2ec5dabacb5889919658c4c5fabc4b58e52cc52618f134c44ec9d3e44c4995e52d1527197315bd1c2b52b8991332d6e1968d93599aaebe5049fc4d0727c4fabc9585b904899c4b1a0a9498a264993e91a991326e90a8629ed749e365750d95a1c63adca0885228bdb195a83a1aaba3bb4ae95787a0e57a4e988658992bebb3118b277ccbc51d3621c265364ad5eb72acc244d271965d927a8d15622e29684fa96a27122696879a8985db29))))))
(br 148
(br 150
(k 8 14 0x34c8726e458a128d7a2ed3b4f98f0f23e559666397f1b14b699f618567170d38b8cb46c8ba1ad343c9c23d7a27da652d8e17ab713ebb176cb13e8bb4c4cb1d0e2ac34956bb1e6cb176c73ec4c53cbf8b8f33ee1e2fe361c273b1c6a997212025d93e79cd50d13f17898f917abf20e86913b7907437024f1a66590d5fa1489a0e43c70c4f5644cee1f49551a7abb2274b9d9232fd1b1ab131962cd43171ab0d93a6c26d7a27e0e3853b878bd1a6a8aac69a7e262aca8a6af386b5c4d93527c4fa02b75e84f23685638d56b89b23ef92cc49a2f1b5f9173e47cdb47d1f34521f5965abc868c71f2d3498d53e4ed39d0e1a6f939d3241d134f90d41d56b9)
(br 162
(br 137
(k 8 14 0x4044da622ee82a88612ed6218d42cb142ab94a5cb4c6a9a62dc9db4d1632cd74a89b4fcac26d7622c9f5b85d9175f1e6af658a527dae3e52714a4faeda72115f659012fb2b458f34a8b72ecd34fcd4509963cdaeb32562dd0b5d8714f90b6b8879843891321a889f0e2bb35e822ed4235c26daabb58af450936574bda0943989432bc69a0e420ad34abc4da64a1ccdce50d3516ea997fa3c04a3cc45d9a741545f2c7)
(br 128
(k 6 10 0x5b895aedc36b18f2f297571a70712a2ed3e3858f1f13695855b858e51cf359c6c22c93a6daa27c65be44fbcd4b21)
(k 8 15 0x39cf31265e9e64ad467db843eea27f1663857e3cd969b1f227d21196a693eba3847b4c50a4ac9513b4da7cb35db4c5e895958bda797e32d36284bd52845b2d5eb715d9592ba79666a847a46bb5e8499e43c9a57e126bd10abf1f65253d28d9627d435fcec4f92b3e597314d8bd29e65a1c5ea6e4e2fc5f964659dc5ba2c15d3b5fa7c5f9e6b312e7090f38844aed42bd5289a932952569f142b302eeacc248cee93a7a22ca54d523a9af5ae28423c8424d76132935fbe4909ae9f2cd730b16631cbd7095d39c2cd26bb17a9752d3612652afc1dd36cb293214d42ee92bd17eb385870a4ebd7dc6c2ba939dda62e4a52bd7e2fc852ec5d9a7212565b9765fbe5162152735d2a2dc38a4e57536bf24ed74f9332564fadc85926bf24e51aed7a5bc70d744d9a6852ed8f07)))
(br 168
(br 134
(k 7 10 0x494769aa71284899961dcbd6b8cb5791335c51a4e9b112af2adb45e95e32e2635458a8cb0a6b539d84fb5c89bb47f93a942f62642e760daf314b0b6b8d7939f4768ed42dae6167635d474d64f590da11d493a8f23e88518e990d33baacc2908d35089d95ed53b50b39ce2b9)
(k 8 14 0x524a51c279949b592b979854fc3e97349c484acecd72774f1cf31b0d749bab26b92b98d3495a463cd3e63967252da7d937a7870cae7618ee12c6626b8d5263672573325d73550bd9b95935e5617ae135e922ccd7988e1316accac32e57311af43a689f2ccae9aebd9285517e65a6c9da6293a1c37b5c9d8d795a94a4a5629ed32fdf2b9aa85ea6c5ea62d714253e76a59ac2ca792f989daaa8e79295d15d7ccc52550e161c2bd7dc6c2a90b23e9d9b4858faacd7d7618450a3cab5b8f92beed0ca7f2569509979aad962bcb3277214d42adda29616bd6b8854ec9da172b2768fc849dcd5a6262992ba4f89f41a66e130ea0be58f131874ed7e215a6384f92772b458ab242d74a85ca4ebf256d74f889dbc6a89f5d2ec89a158f07))
(br 144
(br 92
(k 6 10 0x2ad491a655ad62ecd34988bb8527a38d30eee152d74a194235d5e7391342d67ab8d549e935511635d3e31d0e12ebf2871349877528d755d3427dc2156bb27e1634e2f3d)
(br 82
(k 7 13 0x25d270ee3fd749da4f3d1164bcd45f8ee5924e9d8d46a9a5ae8bd3566a7d24e579444da164ec77386ba3844597b3b5d8cb4ecbd938bf429e4658d72ed7a3b8f32892780a246a8cb21485aed7a2ecd34f843aec70c9c85599c465885d75ae354cb4364e0ef5d4f47dcd676a1)
(br 62
(k 7 11 0x1aec2d04b6d84859ce44c9da829b28f276a8d52fdf251ca4b53a55e9074acd4afba50d5d4e54a3a938570d7431d472ee260215eaecaeb1c52616bf708bd9397d48daf4d24e6b95f4b9132ec97b08e135e9a3547da6c79abcd7386bb35)
(k 8 14 0xc730ab78bdae92e5523e27cd3af8da83906690cb2a8bb34c56b54d32718e31cbd2a8a1d7cafccd35348ed4d4308ed2f6ba551953eeba0c3951de1a27e7a57e6a699d8cb2f45e93e2d13e6a8cb89a0e3561a6993a6c8694748c34c2d7a4d48915f859a55617e4b9a53ed71275b85b97b5d1ab4d4f7020b4cbb68ad3cc4395620d6e6125c27d368519686c9cd2af0bd2173d4d44997b553a843d0763d753d21f4d157554e89335c6baf489b1d2a18f5d11363d550a3541270b9e8c7aa9d45590f63a54699ae4f5aa2ccd72b469a56aa9d089b1eba226c7aaa14d212f6d5548593b6990f63a545b93bae8c747e9a2eeaa9d18e5da14e22173d256838bda39474ae9e42e7b5d17e6a90fb7895d1eba9390f5dd3457859dcd7a42cbbabd54f2e1))))
(br 192
(k 8 12 0x79d3d132263ce1f3b4c487a2f6d172988d727de643dda21f3b4c443c4df2d32762ee2644cfe44cc2be489bb5a75f1e652ca3cccd4b0ab6d062643c6a9e713296762bc8bc4e62b713b7c9375e98e2a6bb9593b34e0e51c4eebf5718eafd2c6a94f63cce262fca58d5a494f4aeaed318eb38bb8449893295a624ca55f9375062644c5e93e9b17ac3956a59d8b31bc50a56a521b596b865dfc59d36630b2022ddf24353e44d7a51d010e29f226bdea93347d374f4a0a8f7f21b0720f61da8898bd9ea3f6b21689a677f2934d30f61c28bf197172930d2cf2b27)
(br 60
(k 8 14 0x49cd71aba908b953522bcd749eda2d15e552265e9f45997aa52e41969b2e6766b89da94e3711264c9276a93b5b97a26b1317b2735c9ae548bdb46a97a7d2e4899e68ba9543611f24ee5649e0e31d3727695d5c4dd2d27277338985f97a930ae97a961620e5fa4ca521c43926bd8d842b4cbd27a95afe2ee12266b8d524caa21c49b0e5318e7f1269535dc22dc9f0bb63b8426d8ef93ec04698f922e14d7ee13b526126e143873c4cd30f94db2cbf5b876b1c65abc65a1cd74c85fbe4ed2dd4b31)
(br 204
(k 8 13 0xf32035f1e6b74d44d4fa3cca3d5eb22676d17a26b6d30e854252c7d6c563131e642ca1b890b58a02d71f6998d3958b2ae6afd2c63a6f5716eafcce2644e0e1426f2949997a938586a8eed31e659afcbd1a689b1e2e39ca3d3c9ad4c95acf4b18e598c7b1d2636e110e3e89b248d51a6afe9459db5351884da4c3eadcc224c9d2548b9ce46e9257913ab9a5c2214a526aaf47ce215a9b4047115e34d0f4d9ae310b74d985322172b1a7173e56331)
(br 216
(k 8 14 0xf32bc86ae44a9ae35f2a2bcd4e54fa43517ac8f952ac4ca88b97a712c54a654fb410f33ec042f4fa2f50a1b535255621f4855c93b1a68511b5daf4e2e116643cd7d4aaa55d1bb291b22ebfbe90b2dce1c687d5c8ed354e235c8596f0f4ccc44d444d3549cd3953527d2e6c26259516e7d24eb9a08d49a4869f56212659a2e9d1265ea14878935e883639f445d8e35d7a9570826d267690b9a8c75be5485a6a5b90f2df2b6522e7691b709174cdf6626110e3e84a9548dcd49aa4f61063411133eb84d242d0112a52d045e8c742b84e244837a6a692764eb8435f53592956249)
(br 36
(k 7 11 0x8926c5e927b08d7a09626910e388c72f50ae10de1c56f310e1258c79a851af4c72556e7d0b34e8773e90a49c6b8a3411135b9139acc42acf320cfa0d4ad42b84d22143e89f42ea476b1ad0cc46ac04d48a55571a384a5ca98db2d04e20debd1aeed1363e91370adc95a95424d4c2adb0117f315245ea2e52d04b6d8563c9)
(k 8 15 0x2f44de241cdf46989b4d6263ce4e6bd846aac45fd04285f2588b73548996e9a8b793d845bd0486ac4d3951ae578bd21caf35c5a35cbd2a8d51aa5b97a2d808ed2dc93a27733ec7ccdec242caf35c99c4e82435636d1066b99549c63adc8dcd6c242d2718f1335e8216ef926abd809f46b8d3b0927a0ae420c49a26c71a7172cd3a216bf10f498a343936bd16f1723689956c73e8f91174d94ec715624d76bd4292b156bd10f20e2643cb38db1d2ae12165fa0234ccb8b90f1574cd37172a61f56f136390b0ed95b2cd722e73932c74a9174d56731))))))))))
(br 146
(br 139
(k 8 13 0x11b708e14fe764d64f492962fb3bab90d2764f59093dbd3a4ed566c473b86364ece0c4d8f410f94e95558e3632d5626ce12ae8da658f31276534548bf5c92b63b86922f463b8449e1ab1ac93f26b551a65fa7c7dc3e635d18e3ccb9a78d3938e10d55bcac9f24f47a090d32c9d2ac89b1c70ae6b21aaa7d5449a7d4798cb424c8f3c90a4886ab4c87b1c8dafc3b8d531d3646cb95fed4ea27cab628d35dca3d3c6aa8f3b1ab279e9134ed125f44d931378f3a396ed51e65f8774f5aa7c871a0a953b2112265943958a0a946997e911036aa3c65a750d3431b938af2dc95b2c818b755b4c4f97fa0b1e2646ca918e9f1aa44eaf2b1aab8a37551a6638bfbea37639d84994ad32aac712256682bf5c86ad8c6aa7c4e8cb58d566369)
(br 135
(k 7 13 0xacc34a1a7f21524a29434dea246e92526b2384bd528b58df51525596b849cad495c8ef526630b26e2f68a98972524a4a7ebd2cde628abd136c718eb373d1c28dc242dae384b9a486a9732b526b2292c798c8cb185ed4549a28c74b46b99970d745ed46b2356632f)
(br 134
(k 8 13 0x12b5a490a4e35e5a49d4fb4cbc296765a722b89592249d50959516825657124f2d14b4558be4528bf2be76485ae8986995f451671323622e9ed7bf94144c3794d49a6aaf3089b53ca6d149ac4ed216e89a6c5babc38962a5518f92b27c9d4a8a94995cbcc9a94151ec62c557a7957ac8588cb3b959506d22f546a5a28bf26c48984565ae51521529dca2a8e764ecb491ecb242a0941a8af6262a2d5175acaa2b128ea4af465ade4e27cb8aa2d5242a52a2995cc2c556829a941a397f51cb9ac8992a31325689abe9e1515ea94a894b4da2881a264b1dcb91764fa8e761370327665d0c5d996a31325eace4ee7)
(br 137
(br 167
(k 6 9 0x1452aaa6e847cb149d1725d63636f472ecf3a2d04af9ce51616355e769142639475a6fa4d547b7d647996f73a1751)
(br 68
(k 6 10 0x17a8724c63adc4896257e82ab1425a66ad50ea95b9c56702a8c8c5d8bb20c91558d54ec2c7c855add7a35552f3)
(k 8 14 0x3e4c23cd3a3ac8442d636918158d6427de6516164d5cf5114763afa35d478d8f9a2d04859de34caf479763e50b48ec64853f7989f98e8f356efa3941196f329aa0a47631e6859699da46bb1de34e8a506a25155190d1ccb731de384d56394118f211c27c8c7dd8c72dee7553a870a46c7419755147caa52118eaacd52216cb32bcb72a2384fe498853ab1d3e1a4a296ef94d4b4ced231ab0b5d8a927ec528a55a36bd11654b2de69b18a4e86298f3f1329f28aef2ceafa08751c2c51aab11229dac9353e521276a11e68593b9aac493aef41b48f32f50b39c5e9cf9126a31dcf5da8cac2ad3e2f49fa38d328b474ad559d93b0934ed1c5893bb4cd5aa11b9ad7c9a8c7a0d1c498bb558854fcedc223c9aaac4d556d7276d511e59af454abecb859414fc9fcb4ac9634521751918b32aca3b1dce77)))
(br 141
(k 7 14 0x126f32633517a4d4af6a9ce2fd4f79cec98c8c24df240ce129f213b8d719c775e82ba9552264b1458932f56629691a6cab122bf2cc588ee35d5625d26bb7794f103a7943b7b5c498a33b92735d162c552bf276818b154b2cde17a4d8b3a7b5cb38e79889151e9e51e4ebf1aecb3f8a3d75212761b1968317e9d47c2c5ea8efb)
(br 133
(br 92
(k 6 9 0x284a52e236a64699415f8c5a28775c4a10c341b4be424df24c96b266d21768aa8d246668a1aa9128493d06d2166a32b2d64f92624df222ca7a4daa1d5512746acf54b21)
(br 78
(k 6 7 0xf927c7c9625252193a44818912adf22fd3158a6c818aec0c95a7d621bd32d7103cc92b3beba2b2912c5f235cbf0d245b545fbe45fd0642a5)
(br 155
(k 6 9 0x4ac95a1ca2ceca8d3c9a9c3311a65750e5449acc69e2ecbf9da944f85097b695fe9e2f57e4d541207599eb5c3793e2fcbb3287f6a8bd3e47993d1f27)
(k 8 13 0x49b03490a95894b38d65312b2a5a661beae244ef2aed7162a59d959294a7a84a49f291938ef98da44889b0c33bbc9473a8a4afc37d7c9dbbc6bd3e7b210bd5f9762f4776b8bd4d64e26e63511de8195749c58a635d28f2126a77d449e5b8d72fd06545211469186c4d9c26b90334e763ccb39393cb71ae5fa0ede8f04fafdc2484f9529415353235c18d7ef92766ba7c6bbbd621a458be458d346bdc470d057a1dc2c955938bf6bc0c959ae4ee428b1c26baf45fa62ef6a8bd2c481d6477d1c77c8c5fa4c2b93299a94329035fa0cb747d144bcd3b18b3439362ccc5a78c51f25ea968a3bc37a6c95976a59d8b316948d3c65a6e624cc4d9666117b692c66994599945919dcb4869be84fc8716a2cf5aeab))))
(k 7 11 0x1634d1ae5ca8b411f29aa7cab1456acbc5e89d31d3e34d561373b0d714b799dcd49d9274ecbdaa13d6a95552c9ca69af630bf2269aa0d14136d5498b94f97a34cbf2bd4b3b7993753452ceca6a822fd4b4513649d234f26b3173c849895926d3196949284739f371136b15044dcc68b23)))))))
(br 134
(br 92
(k 7 12 0xeb55277510d32d13ba8d2424ea253d27a4a8af9292ed2a2a2d641dad52927548a421273b122f909195bb449daa75a8d346392b5592b152932adda4ac9d9cf2126695da45a71a1c6f32d2566b8933b677516ad0426671a8871a286a9c439ce3691ae39e57511a745a0879d34429cf4190a942ad492b3454b52252489d352da88d729e6bda4639e685d468299)
(br 147
(k 8 12 0x14729aa528e6252d9ab54f92565d9556a92b2edf2162ed176d5a3a1ca8826d773b177477c8d31774776a7c898bba693344e8e34cbb9d8cb133a8b566ab7292a2865a9642142d37c843b2c81aec4893ed36acbc57545ac84dec46bd7545a4969525423035913551563494899d4ec5eabf451969dd34b6a8a48d26a22a2a4b544eddaa516ea383fa8a92a28a5aaaf6430b09f4d9015e88b42d6e09433ddd4359859a1c9794fa1a6c448474db55761768711e51a9452a443190b3f91e9b6587f40cb31668194727e869b16691202af5fb9c65969a68cb2ccd313ea3d745eda69220caab4c50ace5b17)
(br 87
(k 8 11 0xa0a5af30ed8dcd49acbc4ce9a3e52b3cc95c5e8252d1b1e68bcb5519ac4c4065a8789795895a6cb76a9131da9143d2b639474ad2f6b93554caed1ce7283175fd3c589352ccb75e89b5f9434d48dcbdda4d44ca6c8db1c95af479afdf24d52b256c709b95afdcf452de808f3a58b11e64b818bd3b4ef28e76d0d353084f1370324250de69592ca39de3be869a9875646cbd35cbf2965552ba1a6acba9855be455bb476c5cee26ce72dd473b)
(br 82
(k 8 13 0x4cd2b51c9991fa6bcc99aaf0b29ab4885af6432f0d58f891b4cd49a8cb2868223e95d06ba4accb2675525685d348da3f35a8873d1c9fd4c2f67e42e674d2165e9cf4190c4c2a6b220cca946492578117e9592b1c5da4bd62a9a0849cac8f8bf27e575323e46d2ba08d72ee6aa3a886a92c6aeac769dc73d4c85a8c4896e42d465779a2d2ba15c835d9411de77428f32ad2f39d52471da27c962dcbfa98a8c2cee519ee433b16e47d2ba092b4ce8e6547b28d539d8d356469d065e24446e7697dc4a9a778925697ad2a8d3434e5697d6480cd5e617eb48bba0cac5bcbc5dc6c9788341e83218593b4d48797b3316e2fd764292f2b12250cbdf24ac9b1363fb1abc92b47ea2bd26a85a368fafdcf45)
(br 107
(k 8 13 0x46ca0aa7210d3a0c7d2b1ec1dc83242a39d92ba3a1c69a7c9089b5468226e764852b2828da262fe576b2596915245d4c5ed34de54d3b2829dc7ca095da8caeb25b495a425255996a6c99d7c9687d5ed468ef31764f91f257472a33b27daa2244daf454aac51559c8871244b2992a69f79cd4999624c93e17a9b4d5e6156a94d48da5a9b6acbc4d6924eea25745eda49dd168246ca2cbd332766f14f6a93b5157b479093389881a76bf17b4f4bc81a7e570b)
(k 8 14 0x40ca4d748dd147cab32d1523d8a96a97b210c78da5645cf9163599688daf643ab0c0d15621e5da2c53a28a8dac40d39590bb458a775635236504c0a574dae9414ae8a6047cd065a1ce6929abd9088db1cbb10b49a8e485dabf242d3d598417d034ad8e40c935d8478bb97a1e9325e8322f336592b43da67717e0e2bd9086f34c4cafcb7958bf3565aa3196112b70fee73e50b45d7a27cb76a89f1a46aa845da24ea4ad331cf2d1a65ed1465d45622dc4f92b5996ebd25a9a8f942d7abb1324852db9935b09514fe5642ceecb2822a5ce7ca2ec70ed9d941486168bb4d0e1a7451971b050742411975f5e8756ac8479a2f2d16e9d9aa3be2e32e17332d240430bce5a46e8a566a3354d89334c99a8af924299b54289aa27cea34cd499a5ab11332c3355152d658d563a652313))))))
(br 144
(br 94
(br 162
(k 8 12 0x3293e1ed4a69136479a95c50a7124e294afc889f2fedaa49e4898d78da843894220ee149cf22e2529c447a84b9a9e79768369f4b992fa78d7839e46ba844d92fa787d839c47244c55bcc89d1c4db5c3298f0f30de43c94225cfb8d8d7296161c52789d442de2643dda3b6462ed031ae5798452d4c4796f27798d72fc9746c89a3c6baae168920e27c10d4d5f8586914a8ddf4819af71918696a487a0691dc676312b8c2c57c1c85c3e8f3d)
(br 147
(k 7 12 0x4041e4eb4d2033508270d543c94226ca134cf42a95e35c9ea0e791c5c21c479a243aa854a44ca33e89e9e5aa20e7120e792845da26a61542ec427d1e439f127ca246ba86c28f2c29e8d72ee6a15eaa2260223d4f89a0f37)
(br 157
(k 8 16 0x2ed0f5245ce267d913a9ac243d139b8bb1966bc3d1f1768f2bc44afe3626cfb45d032f313638d71cf01293474ac9f558e1545ab5d1695b5c2a088da6d41ca9aa44c3091221226b09d6eb2d2267d973526a6b090f0eb032a313638a92ed03559136ad342aa1e31d1b34854a3dc22470311f0f6b8f335d5e2bc5d97f1b4dc5d8d2ab52cf45d847db4809f4639a53644d0b6b8bb27dc24055e2a480aac79cdc89c6d4b35)
(k 8 14 0x21c63a6caea5a7d17e4da149503baecda18eed21751428215e4faa92f27691b4a863a6cea6926a1dcbfbc8bb7688f3a91ba88b31768f9e9e4aa89b3088f4ddda4b46ad55353a88f27c819d67a711365060685a1e26cbb14b0128f0343c9a9564f51f0bbb93350441de7351e72f17655c8c479570bb69350f70728e3ce6a91c0c4d5aa4f51f0b25f0fb1b5c97a1642e3642eaa8785fc2c85aee8e5765611f0b1c223d5185d1d2f6b89ac055f4f0bba087ccdd3311f23ea62ee3635cbb9b98e6ad06ba4cd3f1e62ad75a998e6ad065a4ccc715f9fdf49ba86e10d2d50448eb534dd563ce362a543639ab41aa8ae97631c3aaaf2a690a28b94f5877a23dbd108973a9f4448fa0ea8955a361d58f6d08fa78754db8439d5647a36a59a8389d45da566ba2444d445784b9f5128f136d511270b1e9b13))))
(br 82
(br 101
(k 7 11 0x225454d421d1b5d90a6308745ca1a62f925698c2ca2a4ef331c0c959364d495a630b8193d49e2e771124c537aa88924489ee66a2ae9a11e55c2c47c5e7aa92767693343dce5144793b132a70343de61ac48a3d1b2762e8b216515f23b4e72ae9a42e6a42e82b3)
(k 8 16 0x7729c40cab77abc3b91f9e8afb42839e49d9c4694d84da7c8b3e90327695a3e7725d061a54ebb2165dadc9d90726d3e29c9b4590b548a78e49ac044f89f26cd63cd233fcf4419169d81863156e10a987bb440eae2ad4f4bd0f9d9430b5d9474ec9ec8d2f27681bcc2167aa2a9a4ee830b5cb5c4f8752173d2e85f2e4e22249b3d89127d1e27ca90f2a789f23e8a98c0d261a4478d30b13f1313b1705a27cf68ba63039d9272e53713e8f5089f2572f28b071db0f44c4fc5e3ed311e39d26514ef2a44ea7e761a4911063f13b1f4753c95218d12a30c627cbe3a8af9d9c491a76850eaa6a3e0624c81a7e0e55c8547caf1de5d93e54cee1e276f908f819379dcd602206d513659a3c54c6e2ebf))
(br 58
(br 154
(k 5 7 0x31c1c30363a4cb78bfa98d32fe6e1db03226bb63a7cb7176989aeab)
(br 166
(k 6 11 0x31cab18e871a69135c499274d903246d70ee8724e4d9f44dcc4e21a4553c9034c44f936525172715699c4d22185275cb549991331e7653d722069b9889f39e4ef9)
(br 158
(k 7 12 0x9311763cc52735cbb9dea786ba86429769b9d97135c51e174f5c845c2e6252481cec81d1c34c2c4f96f1793b5469893a98e727e8e09f49ae42ed16d5127538593b3ee361272351e0e206d30a781b1e2ee10d76a94748c5393669a4c9f70863a3ee18391b54e1631c4fb562f41)
(k 8 14 0x4dc0d1323689d445f9af610c7709af4918e4f9af3118e6b89d286a7e8491e5427e068bda4698c74992f4f96f4909f87d45c22fd4f5a45d973517c8d0c0c70d2498d849dd45aa0e3034eca3ae491b5c35ea654dab13a0cb45c87228923116710e4d260439546fa42ee224f17263532072f22e73d1c51eae45d2631dcf7122e4cd2f54ed622c9ba1e462fd1749863a1c85a7e8e54d6f952569b8c0d249fd5ce74e9434df4252557a8df5c224c911ceb91aa4f94749b846397e2ee8f317c845d72d51265c9ce2eeae2e58a44ea22e49313e714eb868355))))
(br 106
(br 79
(k 7 12 0x711c2393b4b1879a464e54d47a28d79dcf4384f22fd229d1776b891b5d3da293d93c1ca29ae25f453889b5093b0a29dcf4c3cd523010e23c94526879245da4d6021c4774ec4c2ecaf9d85caee622eca989c3c44e021dd3a4ee7b17)
(br 91
(k 5 10 0xd30f45c45a769b256af217271de13ca111e27526c708f4ebbc8bae8c722d765e5522ee4f13)
(br 73
(k 7 12 0x31c4daf30342d0f23ebc9074e92342e7b810ef8588f2be0687d8c9b8611e53a22ea2247039e8f354ca0cad5e185511173d5cd145692b858ab83937879034ad5e4bd4121ea6e8551176a0cf5734f15e2bc95b1c3cafcaa50ce1d39462ec41ae4af878bf0635fa6e1680cec275c22eca922d221762ed23514f49d87a03311225589122d961229dde448cc29d4058e0ee9d0a676aa49ac2cafa6d7713)
(br 61
(k 6 12 0xaf17620c9b9a8ab25c9b2ea4626df2630a326c4d9a6066d1221a47d27685a460632e2e7709d708bb256ab4889d9af030f2854db1c4e87d508f20de55aed228b1365e4aad44ed13128cf522a9)
(k 8 13 0x87a03a11975327430a0242c65c5d419e951406aa54c8b9e73d25e85d549ecb6d65d2a640e5e32e2e274a8a03450c24c6a35522eafcf430aa34dbe8e12bd1317727b59bc2889d9e471c09814ecd214269276791c68a44e624b5132173d24e89d3522ed19613abb819de26d170be1e5f2bb3b8a306b4f4ee42aed5220ccb2269b136bb63d1c3b9453845d90661bc85dc4d317691fa88509a42be06914c67a26caf9c43e9e45392e9180cd429c77ae44da62a90c669429030c23be7a852e2198cb7caa27f20e548c78191377a0c41a2d221de9b0968b2264d93b5ca62a90bbb3aa231e7645a44e20fe459a430a4431a76459c53a28ea8d34459df450e24885980cd4faab)))))
(br 112
(k 8 14 0x23ebb20685896c8c85d1d72d713a63d1e23d37ab891a488f96b4c198a7d1cbe7c891a6e1e50547898918bb1c5d97e40c6569913639034dc9d1ae48a3cc7768710f2b9113699ae9d20669a3d371a6c7378bb28a91216d711ebf13657626c722ea290b43ea69bb4e8e4dc83aa68f09b81b1e6a9f10a3bc42ae626838bb2e44e8fa716289120c1989b9d9c40ea1448ee63b93b9587f4d947a7c4c95a47076393b52448af24ea7b0308f81a928fc1caea069688f276768fc4da6ab23e3789d959434ad0614c7d215224f8ab838e7107792a6a093f5113b48cce0851e9d898832469b247138793b8b91f53ca7a6e7b11e8fc1c479570b0b95494554d37ae9770f1364ec5da620eb790bae89b5d9e44792e7d176912aa0a9da855fa4c5595e2fd26274a9106c78788f8a957526c709d63d4e2634e2eb7)
(k 8 14 0x65cd45cc8c5f88f32e8a2449aa62c72fdce930d227e9b638cb4793a2267998a4e31ccb57adc42c9b2457e24489a3c3ea7489cdda645d45207312264dced8e9f18e404fa25480a253631d2b5797244cd3226cb488912bc48b4c4481548b2cd2ab18e32d2232cc709d89a1ca2abd6e12b53d8e658c75f88d9e6624ae269b112af13a4c4af63a452627463a6caf8c531e624de4e912bcd74f8892264eb5c989529b2bc42c7f659036997634ccb18e53884ba40c4db2cbb28a4556ed))))))
(br 128
(br 158
(k 7 12 0x26ad54bc506c6355ae21ca593a6235cbd9694b35cb0c9c54d452d83c8c25ebd5d95325b474bd8e26d7e51d2317b2f6a8bf2cc57536bd79c6d0f2369a91b998d546c47d064e384c0c9e9e354b7989332fc97a4e9da6243b548d8b76ad042ddaa40d7ea524eac91b9daf6d21ab3b4c432cbd93a1c5b9325eabc1e5aa8d90363b86bb17)
(br 152
(k 7 12 0x54d1b2a689cd4aecec28f452bf5d898b78f8934ee36f911b545f32f296a8933aa8a91f28da64ab2c65a47d6f231566584dd044dcd58e32e3e31e4628ec787b9cae89b4c9134889d26a912269aa658e4ed234595d26b1343d3ed517d355365fa9e384d5b496355e6a5f49b5646595eb704db1cbf7096234c329569b4ca4c6acd6bb17)
(br 160
(k 8 13 0xb11c38f12e7158d372564fcb6c9f3e47d2e26e9724f47e49244ba8e49c710d6e13e8abb872a354a5b1c8baaeda6120e8b961899176391f55a6ea914f49e3e47c8fb1e275127e998bb9385ec9c70cceda45d4aac92746ea3551627391313ad724e73a1c7cabeda11ebd236b122658b9c93be4fa584638ab49d4fa9c7c2a499b08bd2acb9b1ea71328e59843af4935d8a110ea9638715fc6dc32d28e26e269d9ae5acbe88fb09614aea64ce6f1325699c5c4ecde2ae8e23cbf49c6dc213fb0aa7132c226e4e9ac5cb58e1a38bf49c6c2bd131fb69611c3331c32b1c2738d783c9c939e69d8f36bc7c31dc31b161998b79389b4adc255e77173e9374ac9dd46b35d2765d8c7264309339ab546a98ae7256f3898c73cc4be062dd2ae1256e78f89b0bb63b8495a5ed520659bce3745)
(k 8 17 0x46d4708dd4e9246ea3232368190f546a72f28e2d71b978bd2a71b9d9032accaa06c791e249dad231d552476128f69a9863cbc52ed631f2a62aab2324747a49472273baee8469a4653cbb12ebf8d8bf8f92351e4e46c8d9569b9d91b4ed5ef91c246df253d0fa39372d71b9d91b978e791d9469976525516a8e75146aa8b3317b2d266938d725cf316263b9e5a4b45e88f31cb170b2a7d0bd17ae796b0f6dae8f9a2d842ae5a7c896a3cab7988f31dcf5112295aa359898e75145498f511c32d1f69b9549d95e89a4e96903a29371f293d4481d1493cb73e6b2be738d53ce8a3ce5a3e4e14dc28d3ed5a8a5c2f90e3552257ab435527438bf578ab6bd763e292aca4f9f62489a4ead2c32d2764ecd741c55c4f3e1cf13c491356d464624f611234916eb794fb0a3c70b1cab0fb7085e962fb5f555b094bacd762f35))))
(br 150
(br 124
(k 8 12 0x2e68695da4a7d2465947a1d053118e578bb938875ca631f17e8fa5626c4fafe63232562fc5fc8e76544bd2bcb72fc9596ed393c1c8da6e4e88751c95d36a234d374aeb256450e8a9b9d89757869b229128421d7621da659d457226cbf53559137470d332d224d95e34d7234d473b98c3c8d981c69624e859d4caf302b9a78d329e4e40d2b12f709734f28f274eed2384b92c6b2524579732ba089b2068db1c959662aeaad30874db2e6317)
(br 139
(k 7 9 0xc72c4a11966998e9130232cd389848d545fcae762ab132e69f6118e31d55c08b9a78e12c64f4910e2845fd84c7479135586d5253a31cbf5cd6426eba49d2aa496f2555d0f349aa89b21c4ad545bcad3e2bc6d18e6ad244da568f31)
(k 8 17 0x48bcc709625153bb08e1a094934e63231222ae6a3cce1a98e19d8ab38427cbd589c34d112a7d4c23d525eceeb23cc48a8aab09faf9ce5b8d579d34549ae2dc7b5d8ef2e65679cec575ab5317a69c8ec216e9dd746ba46959889f2f495cdcae9e635ea68f1324892ba695d9da4635ea6ab0b3a9ae6a22569faa53511e112a9aca625cd849a8895ed145d46ad7dae5797353a0c4ca3942588bb2e6825153bb093b988a129f5129f614c5f63ccbd1e65dd042f5773b89c6c58a26508bb18f1b17e89c8ec235e9222693e04899ae57d146aae68218ed72572744ea30728a6147dd744acac63acb3f9da5e122a95769a44c63b84b9a99655354759c6057b5d0e79d9134ee9b2b1c2578bd4bdae27d7353a889d604c0b5ca6d3c91d16923cd131af2f1f7470b25e8c74dcb954ceeb30f)))
(br 154
(k 8 14 0x4ed23246a0c7c91a966455f48933ac8c7b094798844ec46398498a36386a6a9a0c4ca4ac249e830727646e6246e830b1768f8e72bca3b2ca5cad1f123338990347eb21c2508cb58c6d2b47e7644d373564f6924ea78d34c498a362a556cb28e4ed525db1e264c4d525665cee17512c2989415460e295232a3278593150cb1c2d078d89127c98aecf30bb2c6c252cbba098798eac2c596592c34389d145bd36b095a2dcad998c72ece12f2b0aa33b226b0d148595b318d90334d3b938ad3cc63d8e3f5d)
(k 8 15 0x14f0d2c50934d94a5c923308a7d7d22752c44cd038b94b15563ccd418993b8f90b47e4f4d2b231465c2eca48d2b0d52e65653cbf8dc2ca3c4eaa4ec658c7ca94799c4c9dc2e9b51236858a524e0631e26236898c72e62e9310b65a944dadc899635923632d372f878639a71317e89a3f0317f0b4f87944c9f2770faa88f153b98934d93bb0c4c43c9c1a54a40d0b49c6d1f5d85bb1cbf56d744ada66389b5f8cb14697eac97aab772ca5dee74317e5b973baa5ea1c8c4fc9e164bc2fd2232d770b8d8cb4ac65d3547296af89bb2aae31ca1aef0e99c8c9196e5296f50f0e2cebb2f878e72bc91947abb4c57926d50916a956cb246a3b1e2745)))))))))
(br 72
(br 168
(br 134
(k 8 12 0x14754cb891f4ccec9dd652753c6591b53d0e44c5894b3b22753499134f95944c8994e32e67532d69a8994994b3b55be444c59558af5889953d451373b5f96614eaf5d8a7b55590eb4d5cbcc9394519663dad322bd4e35535928bf40cc7a7b9c8ca8e24e7623690cec43c9daa49cb36989b1764ad5649d5ea524a9391349ee621e3658d27a3ac457a85962ac46e76a963895b5572ed09f5088f4fcb9945a3a36b1659454945894ad72571329e9fc9d76147a7aec3792549b5c4990ad35c8994ec25d63271718da423564ab9242539454ca957f0b)
(br 140
(k 8 12 0x85254ad10a599716288531d5aed113768ed256ca1537689391c4ee2166ed30a3bdda59ac8bb34c5dd145dcf5f2a50c79294a5691362a34ac8ab4290b928c7568ed0f955b2c59b3c3e51ebf528e73cd8a99196ba8ab12aa7196eda69373bc9faad1b928f91af5396879e146594f2a94af91a695a2ac49e94a0e2854b54db2842ccd4fa293d0557cd14da1f3654f54db88b6bb4c3a9cbaccd4f909651da96a9f3112db291699a9e63c4c76c9d2ac9)
(br 146
(k 8 11 0x163355452b2b924659d8e3b67e90d34639e64fdcf47292515665253e5258f2f1c2355477dc6c9094597949176d7918d094b2f48dda35ca54c48fa432f24e53e633524e98d35e64bc5cc8dcf0328a559e6738b7b3c5daac53dcec79a8b939cf3a69452e4709cec791c4c285a62a44d552ab65849b5455a84909569aa9576177711aea93bd0319673cd4989aea2d25622ccacaa45d9a70315258d25215c8525c2a90dea52e29a8d551692b1206a4ae57f0b)
(br 128
(k 7 13 0x534cacb42ecc78f8c589cd53d11626a5d235524cc6aa2c65a9d4a2ecbf56be451d4d4f493cd5aa468bb528899773526a56cb53d70856b55f25126a6a93d23e9dcd49ade47ca6b6b5392d23e89cd69e23ed57de2441c5298a56c7ca7c4e6b5929a43d1b9e85adf3655365a35d2719e79c4c3cd7e3e59663c7e6a99)
(br 144
(br 118
(k 8 12 0xc5614a7a7670cb462cf46a94b4d27a192afa79a56f4ad98cd46493e19242abc9eb695f14ec941943a9d146a8d56393164947658a9cd464cbdf71b175316765cea66165a5845daae9a2076153c4db14a91a6a12b66a27c4f9f2a52b49a89f62b268b13085254a2b55761f259a95962ac9e8a1a2aed930b09f628d74a93b4f42694345528c514a6a8c5b6aed0a35ce118aa331ede6554f12a6acb46bcf54d548af2a72d39d2f0f)
(k 8 12 0x81a948790ba2b84b6a5a81ceca1a3e83c9c62993132aa237776ba4e354e135d3127b3b818c92947cae3554d54d858e153455cd627330b3176c570885cd51a0c69f216ab1cea331c4d5ceaf64bec558ab649ce8d891b54c3bccbcb9c699f6e187855b1c79d145fc9e0e4c4528a96acf4648bb52d145cd3459a633585a9c958b99e887cf6be354e11f3451cf2da38e13567623683b54c91cee11c264cb43e72a356e34597855b8477b54e7207070c531dcf1319673c2e6b4f))
(k 8 14 0x2674d30a87cf4b5a2676d5487a161235da4f0b03d29456a16ca2e6c92968a4eeab13216a2c6dda44c8992ba6d1491b2b554f66659457e8b1b2770f47e9f3120635cad1525dc1e462654f177078f96b2ee93a8b078d84baab4f207271af232631b858c91076495256bb46598e99196648ab63ccc6798f4f89cd434d325ad438d8b953e3e31cb914e5ca9f272d6a7c6c5fc7e0e2c4b90d3327022cd2e35553331aa4392aa728a32daa42a649d9925a4b9a3d3e1e193314f453d9239daa2774f4c58e6594549df71b1456b8af51cd78d89f48caf35c95b3e4f071457c893a79454d8f953d5e48d3b2772b277536b8c770c3ca6a7681857cedde314a9157771764ad94b1196e727e6a28a6d2a495aca950bb3be5633ec335a9c4ddb2d))))))
(br 144
(br 146
(br 154
(k 5 10 0xaf35457a77791c2891af3d15f4dd695e5553691bbab142fcaa27a4d17669baa94659664f58ea1)
(br 166
(k 7 14 0x9f29c89acc63902ab0d2af20642c3a44ce242d4e5588140d0f45d7e31d5ed5136599565f8bb418d7afa6633d5ef918e1bc935f86157a3457867c9d661a631a7470b1a1c53a44d157627d0b45c8593ea75fa944698e175da3b5122ad3b9eaa45484a49c52c4f1a9688195489dbd1e3549f17e67a053a4ed476389f3845da0470ae21895740f02a5a2b144f855b88a93150244cb9c2df22a449a751ab9)
(k 8 14 0xaf2e28d22e9f25a898e751c63c5e724bc65a177198a744ec85a28cf9ea8445e7a9caa4be91b27cba4f5025e53d46847aec89b1d4244c67aec9db1c8591abf4e8cf1273d274aaa16755cbe42768aaaa1a8797d5144e5da408f349c0d0d9d89eae43093b2ad3abf0e257d4710281874714e952bb2d69d8bba3b16162aa4f5421bd034eabc9898ea715eab29e5558a4c58ea90d3b8902b98b9552a432e069d34240ae2c597b54858bb30b2fa2a7232b4f9889da5ebb0bb7691242e7acb1459dafdf21dcbb15e5dcf41dd765fa7445f0244c8118b15aaa52169d889aee8e4bc8931424e173d17f39217555288dc5c8ba374928e85cf48bd5552e1)))
(br 62
(k 8 13 0x3bca732c858ea40aec3297e4f870afd5631d1a2bd2a42aa4559f22edc24e440aeccb102bf10fc4d15aa9d1aa4742882a945cf3514fa2be58e14576a118e42ca70eaef3846a92a4298d7644d35464e11c26aa74989c2bb12a975596129a8e9849d0fb4e8ef49dda3bd13450d5b09a532855955133507fa28938ea5a8557b245d9462fcf61bc73abd92042d51d4739443ed76e129a1adf63d916c94f8ed4749d1ce47a6c81afc4f8de7387e1dd961dcce47a9c73aa50214dbaa9c379daaf46b143a845d351d649f268428daa7531502b9)
(br 118
(br 98
(k 7 13 0x73c74518c9a2c4c85a07310d55185b6de4ae8703216e712b89cb53e2069f4daec516065190b1966f4b8e742c59e8b031033b5da94738a3b9d2d25a858e8512944da06762a68193aa48186592e1642d173793173853214a3439454c53ea708d3542f9169f8190320645b1c9e8f71b23e2e11b1b2ee1e237354c4b9d344fd1626af)
(br 99
(k 7 11 0x1310d52a9033a91b3515e0bb032ad148d966385565da14559032aca764a5440caf4a9036a90f27657c0d0da2a744ed9e26d5627ac2a1481cd51aad15e7390f8e91d15e8690f45e3b614b49dcf50a384af3566a21b1d23a70a1d2aa9)
(br 101
(k 7 13 0x8526a4aa5c4be06a52844aa8a9d06551831b252a5091340c34a54654e828c851ee169390b8c98c978f6d328a40e7a7152aec398d54652e232955193f1fd3aab27a1548d9a87f3568a40d0a21d2a2354244c86c648ba1b272354a21c7b2353aaf)
(k 8 12 0x9529489a144b6269d142a3097508e113f45818ab2765ad321e1531b43df61dc6111a852761ee6a96a9aa925c4dc9e26af25a8191d4292b42c854b8831de6a8ef49ccb4520640cfb49ccb35236968ef40e8a855784aa7496a5c40ddeaf55b242389b4e8d733d5a146c99a92d4ecc92769ea841dd4e4f543353a8a12267b20473a1c50aac89a7c9da1642e3a4d64ec94a91b2c2d728a67ab4899aea12dac29314a8633868ac94290f4751312a9d94249b4c4f469a5f45878ab5162628b3b8593b86b5d4a34c7127aa7aa4a19434f6764f6af0b256a794593c0c4a92d699535a456cd49d92b4d5488f0ee41d35353893b1d49f24d371324e2a4a5b09a5a6c35aabb))))
(br 139
(br 154
(k 6 9 0x355270ad6a8b347a3655a5c4793d6586525a67a04baa958a2ad7ea91e6658c94c6363151e33d56af05d54901314a7cf5aa2bd4f4b59e6489326dc2c7)
(br 150
(k 6 9 0x4acc46798b1d2aaa3a3a32e9e53e7618626d51660c2b362a32c918e42830d258a1a75318e6a8a481e56aae1)
(br 166
(k 7 11 0x2e4af1274ea946aa543560635552c51924a8ad6a8b931464b42404c9c08d2d5d286595ed51aac50eac9ba9553e4c917e1ed5ed54e98429ca9226af15253c742ad3b312e5aa0af4eb546ad5473b151a2bcab196c5648a49e840d92c51aa3ae844bc074a34c6aaa48e94a475aa3257255c68a52ac65aa46a94ac5ba8af1aa39ade29607312de39a074f14a598f957c9d3b95)
(k 8 13 0xcf1535fa94658a3b2d5e19747406762fcaf28ecb938af31c57da50f57e9ed519623685578af9388531e7632cfba7b2431daa15f95528ef31d8ae118aa98615b47dde69e19e638af31d928518e57b545599ea50c765b167a2a454b5495294c7b16626143cef2a52029527a69a02d528e64b16c2324658ead51aa950de42d02a3992c5a4c748995e2637d6a893df59228ecf196d50859eb263a31cc535459a75c24fc7c93d49d9e73c749993fa7b546797e40d8ee1bc8a3b3ce72d6a38c72a6fa4c513b8b54468c58e8972bee2c909b4e94e5495a57b84521f2b0b2432d0ad510a64a92a3c748e94357865dfd57586623e65f4f13a15ecb34dab2716f2a96f4eb872b55))))
(br 83
(br 20
(k 7 13 0x4ec9306f5d93e49cbd3520e80c8c274962ecea468b5aed0e49c2c434bb2fdaa2549f24e3a2fe6af31076aaaca7a8a3169a32cbf8e9319ab9c9e843a74aa9a8b942c4bb5c85c9cea216754a8e719693c2d1d62b242758e4f58a8c8c7838bf3161e09d6aaec40afe16e1)
(br 188
(k 7 9 0xab0d72fe8a42e7aa52464f52fa792f0c30ba28af4b53d9db546a98a21f234bc5fc2eaa15ad53167ae10e1428bb40456cf5aa354c74a8d352895294e120252b9d8b1d1ae4edaa599012ad9663869a957e5158b35)
(k 8 16 0x404c714a9d10a54cf44f8e785b144d54a224c5708c92be763550127ac58e864bcd0b93dac6a9c24edce0bb49dab3d22464b153585d3c8e9c2fb27a3169a3563a3566b33246798e7658f34d9353cd1d8d8d3558852a473c0462c0c64c367650c93afca98590725f0342c91a6a9790f4bdc2579734527a2fd1b9ba5f1d28a3bd3a2560286a073b27634de685c9ed6136e725ee11970b7d8a9aac81cbc7c9cf3b2d61573d64870d0cd52fd4a2fca949a6b0ba78c529485b5463b845fbcc6297ee712eab99e54629760ee369bc42e4e0d5c26b9d59232c9d8c70b23a79b2491a1e214bf798bb85b846a90b2fdc2e7408811a64050d42ed64bc5dc2e9ed51aae143879a16d513ae74685357232e7a80b54639d485498d50c78ea84b91ae6aa755661)))
(br 125
(k 8 12 0xa28df7d142555532310a9318f55d3bbca9491d345495e3a979528a92951a276a9918a932e5f3517663893176a56589f2958a32aa5a686588d63976a92f2a1176c59ab9c4d55e4bd1d25ed35d8e71374f90e4d48540aed8ae1152558ad3143aaedc22ecbcc754a34ccf156cba68cf196ab9ac2c628bec2c9eac31da28af28d3d9a88daec8d9131d4ec5da3a83cd4cda86518bb4ec2f2a31462a7a8525e31e3b5508942cc58e93dbe89da6d145795735308752628ea6abb176b91764eaac4ed8a97abc52c9)
(br 153
(k 8 15 0x263554f448d0baa891d572ae10ab9e9132e6aaf911a685aa2b4c5326ea40d139688d354c912af94ed34558cf18e64aac64a4e263561a2ce171d15e119d2aa4d2a84ad638cf5f8af628b364cd49a94a4e857a958a42c6a8b9aabe46a90b436ea96857b553b4d18e5591b57cd46a98a80a1686c74c255440b263551b4d324355531d18ae10cf548c955cd452206bf1c28eaa49d996af093658d53858eab0f985ae72a5c46aaaaf90c7aab846397280a7a44d8b1d15633c89aad8e49ca95f98b35bc9bc6397239cea3d862a05c22fcb9468bf17ea3216b364864a145c9d45c97ed515335498f93247c98ed51d46599295192226c7548d54bcd556531aa9d9f242e3a35489a1a6122629227799c9131567c9c29d398b932c31676af1569d818bf2e4d31e6af2169d938cf23467996d519ea5385528b)
(br 167
(k 8 14 0x46c40c9d5d89d5fc2ca9a6a2ecbf85a4c4d90d5dcbc5f99615ecb2fdf2a518e32cb9142c77c849b2cb92fe16ab15589913498cb9a85d95e2bd9713227078e8cb28d5752616cf176558c520686aecab85a6a2acc58e86197b249790e9d903a1a2644d034d8bf31da617681c2d3b519134ec9ec2d2628d0355b843d90b518b9498c50816aaec81afd362eca52fd96e70648e16a91b34d5667d4c43e7aa6cedf24ac709933b33c31e26ab8e93b40ccf0c989aae6a54c63c4c5dc0dce24c49ab483a9449aaca1166558c9126d5295764c6065264e9d0c56a97e49b4c5f94993a8c4d5765c97e62aa6168b)
(k 7 11 0x46c4e98a4d53dca8cbbca947cae46a9563ce1e176d5839374ae1a356171d12d5351d878c9818bf8384ecac5fcfd4385b8470a3a4de5a6851fa68cb2ee023bcbf8191d86cec628295e435672b798473638b32a597132463ccc94ece7818f32b6aab560232e2627ccf83a1a5161727)))))))))
(br 150
(br 134
(k 7 9 0x952aa5d1ae9d9815c9d49d84bd634930369cab54549725a5136a8654046ad85195891964d9445d65648d54c880be55232542194e72c2d545d63350ea9a9aa1d48cb2479b570249cd55087c9ce65196798b98b9d4798a797a6ad558935276a7bcccfb9c64c5ec359)
(br 140
(k 8 13 0x890550aa7db0cd44c5664d5764d5467530a303657c893acd02852261771349ec218f6598a543b53e44d325656136895a5cbb1e62ed669f2a68ba9d0244c44d3f1d25ec94a889c7481946e19ab14215da49d021ce6531462a15321aef91f2992a63b50a4ac770220453fa231d02acbb4799da99b084293440c74428f362a6662a91852c833d32651662cd31b29d4645af257c864b14ac8abb2a4a75408cf204c94aa74264f9328f94292a1328b8bb3292b652266aad11d7c88195aab19e812068f9a877256a28b345e6acf1f2bb11b2f9f287b2cca45d0f22f3122fb122625e2e5f3852f6294745c8ba5fb10dae1929533245dd952511bba9b425e3a4cdae45e273522e7389d2fa5e813a8d319f1311eaf4c444d766997c9995e93cbc8bab52ab1)
(br 146
(k 7 11 0x1f2f34bcac9595c8b96b9652c663231694e4b19d9f71b292988c7a38c7a6a5f0f2d2679811db595c8f935591284699728dac64e3e5691db91196a12aab19d91b31c6996749565c219e65dccaa9e74f0d35c8f94e9529b2360e7236aafe63170e1ac9310b9aceb4dac2917133594092b3cc9cc5c6ac8c63a2e98d355313)
(br 128
(k 8 13 0x9520493a844aa7442ab442891a14755093a5684f8b58ae10a7d9491b15c34d1664f879a7d0227c2a88742a05522fcc7568851d5431d23a274ea33d2a2fccf39c8e8ba49a2c679967da78c57d8cb2fe6639cbf53ac4314cb8ea2644e3e62458d857949c255629c8b1bcc4c70c7e9e3845863a91b3df65e4b199879af31d1c32715643c7d4f351623e4e12b481952b1b288eaa4799c3490b38ea058a12eb123ac53a859be459979b2c74a39c2c5428c523acf3cc639e64752367de43163a6bd266a99)
(br 142
(br 131
(k 7 12 0x1f2ed18a99292fb1f29fa9c5499e33da65fac49a8b5d547dd1d4f536d2264fb29c95bb6b22c67210eb1a4e444a8bb324c7d08cfc8a845d94f5ad2a2ec974f80cde467cdc4aa1d522ab3b29c9953dde5e41fd92c7276efb3935a4864bb463dae5761)
(br 137
(k 7 12 0x57ac4c2902615538129a9ae4cc28c570955d0945c8dbcb99363869e7daec7798e698c73bd0218f6f196971de4faee6a4d4bb1769b1dad34a93554cef0da3290a4a9ccbc8bb5e67699a9b771df0f54d84778b136856e444bd84b19a8ad684b126a4d463d54aa42d855239cb140d64a99de16335b58b306f67bbe9e12ea5cd46d2c2a9192958bce4cc87f3150234c9b4a8cf4cd5331)
(k 8 14 0xc50ef5d8a4e4ca9a2c5992aa154b3ccb2465e556c70fb5999e3cd7e2cd9613524d66cf2f23569a33d66cb16662afd5233cc9192cb1494ad96d519664a3cb919e6597eab578a14cc65d4c932367da56b3638a4b14ad2fc5897e534cb2fd03610e6768c5255035314e59b1c6aae4779968faada717276698708efbc8efaaadb694e5591df619b8cf3bc62d4ca399ec77d8c75663e0cf54d947cac463a7ec59889568469ac459932709ce6792364b16930f)))
(br 118
(br 152
(k 6 9 0x27462b4d1f276649f71b0da4ec95d3502315235352b1310a31c69b54639aa25f3355368d3555f235417d8a9731c9d408c52ac4ba9c58abd2b17)
(br 176
(k 7 11 0x1454ec6bc1c9db324ef0a3bce1408af15e628b9386aa5509b9da155235d2b0f196c29e69190313b2325681d3553408b32bc19576b19a85c9b45daaa33e6a5517685548bb2cd0315277d4c3266a3bea7b10d32a5765f4ac4c44cc7193039d8ef978f32ca81ceea65153b286a9c4e6b1b12b7085cd553d4ae762c4555a6b32bcb98989aabc679e7131665ccac57bbe9f17)
(k 8 13 0xa1d144f61e26e368bcec8da2f4f49ca2a765564e40d9d26a8bd574222683a54559d5423bc9da4f4347c54e2644e763564e812268b9ae2ecc593a5463849d54aa2658a2ecc74aaa7025154715583c9c54e86a28b9a7c3c87c7c77c5cb39039da9a2ecb3a99538bc4f2240c4fc3c9b865a9c4d1770da449caf4a85d5491b2e483c9ca1b5c579ae4e9734fc8862d3c9a91baac9c839733b588c52a5c3390d52c5762bd078f89d4ec7dabc4dae62e55599136f915e35d0aa98795345cc89c2591765088f708bb58cd45c858b5447cd4aa42aa62759)))
(k 8 12 0x17ea710a98a64176f32ae9e3854e2fd331f1474be9e4c89553c6c565722a6365ad7953e4e8f849ed68b24e9927691a9f2246d3318ea75092329d1b58c1c69965708ad4d8e154873172851669717235662a9998c932c6abcca9b4c34d273312635ea6355e673a2c709f69e32c9d1de4d887709d46a93e8519295538bcd94d51625c9d454a15330f1666998e1a731152e12e44e9625c9d6ca53d3b1a7271a64dcc5aa11e615e4639d4d5aa869acc2a662c70d598ae4c9428cf34d2b17)))))))
(br 162
(br 134
(k 8 14 0xc71da8112732a645d9ce42c59b4c93a6a34d0b99932cb2fcca2ecbf27739216b8d24af8971cebbac971a4f064a24e99b2d2ab125e49c97c2c53b4d764cc9ab9cf9143328b193bb455b22565630b6594f3bc465024f9ce7c89749e16a712e995fa94598e76598ea105db885d2a95942ae42c4fa25c95dc43be448eb0234d8476984606b2b8927a6a742e91db0a24aa163272ccab2364edde46cfe93abc769568b1653b6c2b8b034f18e938f357ccc93a1699328bb2c4894a8631124ea2c57962a72654ac9)
(br 140
(k 8 13 0x42cf947457b245799642e3ab10ca4e8d33254a4a90362b8481903369034090332d2b61103c28a57c86509aa53166a2942fd4af91c2b0e1455dc2b0cd6d69918a528b120681378fa206f32168e9bc7d4a9270d352b842765693e0424d3a1bd62274b152cc5f2584e70ca2bd4a56a246797e31d5a094951f59365216678bb39c57be4de324fa4cac439e06b0851c2e6270b166b4f10341c939c25894f98be54a0e14093785c0c8ea473f31c386073562879a0465be50a1ce4fb147cb2c4c576c931d2aa70da8e885b855916663c750231442f336521f1d4a959c2855a62c92944ba06b17c8af166a518ead206c5206b19accc5654d4c91d6658a1765f8bf70be4819ce3cccfc89c281528af57d234745db847ce1481a056325)
(br 146
(br 137
(k 7 12 0x1a4d54e93219eed27572f929a276b38511db489d316b28123aa6959c28b32ed03912b2778d715ecf1a6cb2764accfaca3bb17c8f933d02b11565289a448730d2bb4e869aec97588971773b1f273d345dc2ed22e64daec971962ed8b2b176ef246c727673c0eb22c4c59cdc4b989d2c53731)
(k 8 13 0xef27ea6891d665648dde2c4b3a4c3c2657e17eb12ceb8aee76262bb6598132d425c6ae2ec6650217f817c8d325c4faeee3591629d96f17558aeee369958a1aec2ed3a2fcd732d62f917e5ca7c4e8bb708b92052324c5d588972e45dac63ab3a489d2926baec3149da4a76bf77c2c85af25249cdf4a4e26760bf7cb32276930b0994ec8eb223f59a694d0b97c9e6565cf232871b04f275730bb884ee929cb543164635ca585d6449d02b4d37223e452d366208f594c4af9265cca5d8a62f91ae69a637115fbead64ad5bacd24b88af97c7c2fe771b1364c5a6518d75dc8d6303))
(br 128
(k 7 11 0x4bce11474bf0b5959470d348d8bec6e9e2954ef91f2a394f97cc48792f8dcf4af85dcbc7d98ee114f5dbcc4a98ee78f8c72ecbcbe4cf3cc7da66e789cd4658e75d8cb33ca1295f23ecc516b5866abb4a8d31a699176fb1a6a74f8993147399efb1e6a74cd662542bdce67b1473ab4709499aa858f1d)
(br 142
(k 8 11 0xcf52467a2c67a54578a4abd9eb317662a96c714969847da73f4f94915ad326d8e292c51dad35988748c6498e932a691a7ddf0f19e1f2b969877b4c95b1576264a75f80ca6a69de43d9276314669cdc6ad358f072e25d92a25ca79f6bb9a89da6abb778932cb991df711429526f35b492b3bc5ad6677e6450aaf711ceabcd6b2126b33129913559a564d5df4f1aa658bb34c9aa561bdd895966bb162d3349234aea76b27a29cb962bee930b27e324999a8edac9673be7216459a54f9c08d32cea7b14b2e449a8b97cde46998b55b88bb15e4a92e5dda45dd6477a67395889519e5dcd44d9a6c7276a798199bbec313)
(k 7 12 0x4da6676a9e2964697c3c5fc1c4d94a53e0683c6c49e666054da7c4c919038d9794cd395662641dc33512b49d7326e2625e9332e1642e3626ced538cb554a4c9c2a6afaec9d85c6d0fa791b40cafc4e6731))))))
(br 156
(br 146
(br 112
(k 6 9 0x28cd3226bb22ebf0c724e2e0bcbb2ce2631d3787aa4578b343d8e1d576a12268ba9446e2e44ee246e6a43e92c5)
(br 88
(k 8 13 0x524bcb7a44d7955cd48b8b3559738537b5505e3a93b45e1a3bcb3559174357248e6e2cc5c5798bb54b94dcaba51498695f1deaac4d272aa46ee34f4c62e263715268f8d19f4ce1a5c61e33ccb434ab8ba337526a22e5b58c6245cd2a48cf22e4b96c2fee36323a9dde440d96872ce363cc51b2c21e7679aee1a3e66e50ccf2b3272e2c55c9b42e70d40cb8c6e7640d13919134368e33c659deafdc465d662e5c6329d)
(k 8 13 0x4e9730d1aa27692869a48e91a4ed275293b15f752937d5953af923a2269d7c8f92970a22e8d29489b5552174a51f29d86d647685dbb6b25246f5ab350d247693a118f59628a3be489a1b594e91731ad527481aacac8ea2ed3b0d52e4433dda2371d226f92e876b1c76aad37468af226bb6a99d22f8d1178ddd4378d7768d353a154a1df1735c6994b1311a2bdaa52ced3a45cb7a3b4f1476ac4c818d58bced8a53caca77433149db548d9a662c75737109b2bd8e658cf5989f5d889b1caf6a8d519ed33bd278e82cceba10b322742b8c7463acb599a88daed4aa122e0ba6ad9552474ed5658a45c2be2ed51362fca78bbe53a0652cc5d0322ef92a54b31)))
(br 140
(k 7 11 0x2e2ed29a750ed65a544752b853627694d1171d8692a19e8bc753d54865c5ca9256ea474a7c2a9476a2e2ec76996a52c84c62ea55493122f1d4ad942273f45cc78e863a07712a67a45c53ee25929e8ba5476aeaa9a6b1486a0e41ee232d6231d177090716663956afa7899b9c4798eaf29ecb8988b2a4beac4ad295af35)
(br 134
(br 82
(k 6 10 0x8b29c291928bde465bb4d89a649dda2ec8b1531729c65bb41b8d116448bb2cdda1dcbf539545f9da34d4e8522e7ca9a50d27c2876b2eaa9d)
(k 8 17 0xc714793b248b8fab118eb905154a1422ea3b2d624ed9295292bc94349c30a34a936889428b123ab8ab2552c27c8bb8eae2ac9b4b89daaca16da302a5ac27c8d7b8ab36d24e51972509548b93345d2f58e94ac962a9c69530f95c63695a4e99cec93d1c549761536b4596126d4e54e66a7c743255e34d8f17ba8d32a5271a693954475a693e969ad51922a51280933174c69f493b726d5891d1ce3251d308e73edd4ea2b2d53e50b851565d8ed1175fa0f7911b7695fbcd847691789dc5921ab61405521934f29c9d95ee7236abd2c65d7d622247518f0150cd497a3632c57b262e35450aacb17c92722ca72574f7389b2e487cad07064cee364ecbb93a578113b368d34aac48dd85db55))
(br 142
(k 8 14 0x34cf91314de7ea4aa44eda634d76ef067d4ce63251e1d572b30c916765428ea10ea96a8a94a89f62b1ca9a92525de25435692a9292b30b1a4cd43569273b1df71b17e498d5558af31ac77d8c5798d51f6ef1aabf6989aac437992c5658bf0bf59c6c62bcc5c9ded318a63bec31d8a2ad52cb9e869b55352a679b1462996315a62cd8efb0a5b4ee270cf42cd5e315a6efa78a934c699df6516256dd42fda6a51521552ac5988f32969db4c6a98ecb8fc5c55dde4ecc5a993b47e6a31c2acad6395777dad16196d51528f152ab2e4699314d95ac78b8ab2e4f92da70b1c9d99eef2c2adab2a5cd6665e4e11aa64bbc6a94ad30bb3a861448975f6f232d6335117588efb89c2c5a7c4c28d8e3bc49cd5762bc62b1df64d477a6abb18ad327656b1e9e1c2c72ec55afd4f07)
(k 8 13 0x49d1319e5fc5c97a2e1a71770df44c62f651ab5905222ed52b48f962c5a489b31463b852a4dce154d34a689d2a5c22fd4b3d12e5792345e062bd1647d2a45d3e44ea641d3347c62c5d1e2fcbb5591747c8be7c8bd1c4dab58f351c29893342917b2829d3ad517664a569a44c8fd3c58ccc58a9e6a40c58acb3323f4f07536a9c91a2e2770a2fb31b28bb2fccb52cf76247d1b44c639132c6aa9e91349e9b3323e898e747e6b4f1525889d9e89d2c69b170ea4e8874a90aa73093119663c5c26e76a7c3c8d98f07768c70cb4a91744dab4d24631d4f898e18dcd4faf9)))))
(br 146
(k 8 13 0x11d2046ae2485d64474ca52ab2aabe42eb124dcd54c8d57c832c747ba51aa8e8f342d324750bc485d5554d7ce3433ceda691734b4dc49a5476b2634acbb5f25517e45daa9b90b45f1a42d5522645dab4d564aa565352928e8d55674a524d5dea3e551174ee377533a4ee36565496a9b762b129e4ed498d94f87949316ae4dcd51496a9542e84f2abb4890aa40b174a554cea6e4ee36b11da6aa245ccf4c536885b5caba2f4f14fa6c4f1a55d194fc9d8ede4c6eeb712caa690f9792fb1ab259440d65a5965aaa7f351624ff1b4d898d521697b5d13a798d46e4e2ed6f2ad1f1aab7c4cb8c5c9a955899738bc6e77911355d485e36ca33c9b9ab7314985d3c6a8558da6c9aa2ebf588f33558b31)
(br 134
(k 5 7 0x1595946a9d5354aa24f91bad3426a2650913266c33523b49)
(br 140
(k 6 9 0x2662c54a42d8a42cc598c749798e44d1d12fa7b16e2316c34d1da85ac242e3a20565362b1267715862698cd46b8cb8e90bc0a633d)
(k 8 17 0x33c439265d384b120e2ac5a24a34639968107a568816e4dad50b15d86f2ad8e2c596950aa40b147c93b459da2bdf6052cb8ba948b8991eb1a45ce7aa88db2daa196b122f474a837ac485a642c4aa8162d248b91a5ad2a529aa33a652d640b14a4b54b89134ae668ba974a2036521640b14d2b571a5c501bad349f9a55d54a27e83e958ab286adc70a45eda2ac9fb54c0a94c5aad645599e70971384ca6351721e4ad7645d96556a97162869c5d712eb61528e13e6033d292498cf578b1659422ac58b2c7da3ec727abf8b95322f4b4cd3f898a5a8f3b5244990f5747e0e32ca112a9e8b1a4dc4738cb8d917aba67618588e9762fe3f070b14c84aaedda32d1b31e671324f0b7ccd446cd51973f0cb588d59ebec62a9c9fa1e354f327901c3aa68fd3c62aaa2568e4fc58c5cfb2ea9952cce3b31)))))))))
(br 78
(br 150
(br 92
(k 8 15 0x484b11c2c9352a4bb43e6434d1ae484e194931525da45d923b56355282508b243e924ad1f41c70c3c67c6df20c929f13a0b8451e06f939e428688d8d38bbe47399f0db28949b4a3a9a32653212530daa9d443df2486523e5da3869a227312468da2ef922f29b284ca0e87be445df3653a9940732170870a4c877c895b84ef595924c53245c40e429328250b24185f2cf1c2e7264ea851233269ac5236435037c88d98487cc53245c5522e6519e7c9d56325)
(br 77
(br 88
(k 7 10 0x3b8ed6b91b6aaec8b90f44e5244c54c5e4a4c5598c8652552528e409d61acf1f22be1a6aadc1e72f4a4a0b9e1a436563b6062bc606f64aed32721f3b153318bb2c4355e46d0f252a298487da47cb3e7648d1798875119bd96c6ada4919fc91d164ebf)
(k 8 15 0x10d176f32268badc89a4ee718e598693d8bb37921214a92fc51acd02484e731d0e4ed13102a912b89acc9dafc3498eaf498b345d41277214c4a15b93b16e5f9c444e82892849d9968155bb42cd024354545d425164243d1b9890d31d0e0cf5dcec67abc8bcc5262bccf2cc98afd5649c80cc56ef924a35c5d9173b90891bb521838f9486362833b49c5b97e2b503318b8a1204959e63ce768ba462ee832189b54b28579567118e86a268235d3b176768ea2edab13908b72ae0233cf922e59bb489b55422ecb72ac8696f2717651966558f35bc4d03290d343865215261d490a1502485aa45d5e1d4ed22c43dda32aa4af0a6ab29d8e1a7175148b956655988b9d4c71ced55b91b0b38bc645b90f40c858ae1))
(br 87
(k 8 14 0x90c0c90b9d2f2431712167885285932917649cb729e8a31ccf428cf92be4a0a2e44c8ba27811766920f451e7319091345e521a445ce3414c4a192b5477a8a226a9a0887d3c0869aa0c4c2ad52355de43d6f3b0fe7796f45908349048c986623248728aab12ab750bb46a849aa4639c434986823e602214d522f2598a644058e13e5059262c0e423e4fb18f018f93b28cf33ee1e5963218afb8bb846597e40daaaa90308af9a288321a76b2d2a2fccb207431965fc9d192de4ab1)
(br 137
(br 67
(k 7 10 0x3cc4fbb440ca470c8c355763858ea91aa6787f45d96b1119648e163917658e162aac6798ead176459217d9213ed56314698f9194949a163174a59618e7d16254a5483a3cad498c5cec64d7ca0c1d42b7)
(k 8 15 0x49adc2469f599293556ed3242549195884ca0440aaa87bb44c95b23598ef2cd6ecf156769262a519ac82d15479d15315bb2c91b14559961deed5d8c50d647a2c9f5bb24679e633c9f768cf08b79a2ec9142a2bb45b4a683a3231eca32e8b29196995b863a65521de65bb42dd52990f390a46c912a205de8cca55633c5b87f4ad969525286d1479c95627d19e29ebb90917408754a6ca18e6d283216a894867d0642bb25248d7654b1d0a1d50116663ca45365321aa8a0d342ee7654e83214658ae119e32d564c4b1a995379863b8433d66eda0877895485264855658952ed3ce763bd4531cb394867acd412529949646d7))
(br 112
(k 8 15 0xc70da27d8e76c7c2268aaa8936b8ad20daa10abb649412acaaaa49da9d8e5985d914d529e59d358b211ae628caa14a0d14a4b163f010c7314ad256ab2ce42106c776929485f608aa2b1c63b16031b1f223d3e15245a4dae50d292d7216a895a2d9e5749dbb49dd3c91926a914620646a763885224ad29d922ecd328a34daaa71de90bed6e3e56227c97a472162c3c54c5094ed33cd6e63947554b2aaad329ec7315671722e798b32ec59e1467a04679762ad8ec2996ca176c7429470a71e8b340d945ada74da295d167474bc5392b59c5d8b19)
(k 7 12 0x45d0d65ac4ad28232cad58a02356623e50d1b9031f307434b6324d551aecc512b8384ab2e2e4ae1ab713e798d5326462a4b1176ed24f294860e4ed5333d6115269a8464cc47c966b1879330b354bcca0cbc93ca61a24cb117ef3326022a6a6c8495a8a799db311333a8f992ac632d7))))))
(br 156
(br 146
(k 8 14 0x44d4518e44d72b28eb290d75594735d72ed18a678c58b917465da45df6a514a5de2ea3876cec348a7abee3176a863a073b15f177cc848b8b786957308d72bc89a345f99e2be2ea5909651f293a6c76b5c34abc5f9666296ea5388bb2dc55a6c89a2ea522f2718e4f9f2af448d544cab9aa5522f591f43e4419090d38a955240c91a8e435e68d22f2918a38a9447caf8badd734114713eaf8b8566e633d371318e5fc5df24844dc5cb8aa5aa40d17276c522e792b2b92b27caa48b8f9908f25c8848193e3c952411da34e2e7152cc48b9e635c49956bb0ab4db1c4daddf218eab2268baddaa1761b56f1335caf11346ae652a11724362635df23e50da389dc0c659335fc34a4c3d17af8b943c5cc5c33ca17cc4da6153131f30d27689c5d6e176d70bf9d867c5e629b2bdde2b3131da7cced411f2acc5e4e5c4a0c5e32b1)
(br 140
(k 8 15 0x14149c98d944a863a56ca45d3d2274d62903a28a0d145b8c73150b5d08aa29414bebb851b42ad8e67a54c25944f99e951d4e219e9519f85514c53cb848692a35f0a45d3d5358a38513b28bb0afa0a8f7d2a765246899c34da290345e62c91da32cea44f0a21475b2840cc22ccd23cb8470cc58a8d15d1927da69da45c97a2ec920686a2473aa68259432e2eb729acf3b434b2662117599e5c2384ed196b795686c5c5f9f4e2a51313a9272bd2a45c45c8a54d3444d318bd748bc354a434e1206e748e8ab1)
(br 134
(k 8 12 0x1a458927266b1a6a549385bb26263cd727524e22e33e528d3e50b851ce3cd6224ea12c5f228ea98e3715645c96f41236938938e46be948ab176869256f91dec91a69391f4ad27228f94aac69b4505bc4c2151aaf2bed722e6b96d34cee89ae6822c5411418be044ae82b9a692b49eb21545ccc9899416b973406776d14258d64a09ae5891350ae65355116a2aaa33cc91e7551da57d27a6d164235d45237411772119e6f1f459c5ce245cb726653afe024ed2f17ef922e45ca49da274d15d4ccfa8b8cf45e14379da3b6ba8dd548fa4e34e5e7cd1562a5)
(br 148
(br 178
(k 6 10 0x15d29a384d3aea0ca0abc959f277ccc4cd6e44eba3e4ef58ac23eee30f0cf4aa7e384a0b3d8e575de575337cc1ca28e1639457790f5995d7cc6cae955536262e6b317)
(br 170
(k 7 9 0x10141c939c29522673a7c67acc739c2406ce226e150ea64ed1b13b70c4ebac71c221ee1d2a872b0a1898fb57899c4d0f9d913abbbcae8b7938cf31c5bb2e265b5593844ac9c2dedaac94b135791328459abc63b9c89d5d7317)
(k 8 13 0x226939171df13b689dd3dc2406b35d1c33d05b6aeacc044d95e12b135ba8489ac45d8b12ec9dade268ba36e1ae913352e12c69ba515656592386fa38489ae51a2bcc92c52a44ca0ac36d18e9593b3c94258b85596a864db45895e8fb848096d316e11891748702d5a6927324939c2d59ee1470a7a0e244d635d22f7117ef9d29271c49db8489a3f41256b115e65d3432e433dc2a948fa564ac71b892b3edc24ad4234d1f5892b18e77966fb8d92f18f0f47c6a9f31b809213247cac45059e5894164df44da562e74f22e42a0877aac7cadd4227d62d50c76a8937c9924ccf958d347d966a58985793b7c8bb778ef50e56cf19ed3282bf08a4adc276b1e0f45)))
(br 128
(k 8 14 0x1754c4afeb451daad6b8451d3b3487d7c96254e6216ed52a62ee76a3b15c37d05bb54c5b68c7226c570d042de26428d52347162d644bcb76a8b74ed4a4bc34a94b1116e1be87cb549392b47dc37d236a5a092b49cc2c7ca3c3eb3451318b8a5d096231c6298f1718e1fe2f7d70863c8d1b27717a094124e8be16b3551173492345df245d1b70917accf43791a18a65e5d6e45cb7698c5356da48c485ab3b18a484b16acc53618eb71135b8f2d517e65a34b1578f36b8b11ab211e6a9528c74c53316e97c3c27d8a3556e4bd8f1f166638c74a8c754c8dc34d)
(br 124
(br 158
(k 5 8 0xa52430723e908c799870c8d4f030934d855d66c513ec77089b4ad5e40e4f17)
(k 8 14 0xa0dd498a94584b19d92b98d942adc25ad1a4c6fa26d0f07d4986255d3b348c72dd43131c250c0daa49c649f4c2d64898e224cc331089dd585638695f58a44d76e1428d545d1f28235513315c31b2b28f9133569b8bcc6ca1e4691125b8c53c8c5648c45f96e594f22fd52648b7324433116ee117e769438b88bafcfa7117e8dac54b5d1c254eba256b17692b2ce66384a553a9e3b498a872118e5fc6e0631caf282a7df46bbb451e37652425b962a5838ab2ca45d741c58a33d6e22da615ecf93d04939a634e8e6a6a74f2b29dcce27450c78f870c9c3155f218392b23ef329ed32ce1e31cb70b79895b4dd175d18a2de563563e47e4f41199908b9c868b4f0ab628e128f316a931a28d39bcce2616f7347d4f2da7118e4ad5e43d373116e95d0457ac62f4d))
(br 166
(k 7 13 0x14914970d7452676a7256ed1459dbed4f153116d5314a59d86acec93918e1798629ab9713f271936d73c4c62aa65058e38455d15da4eced48d9232cbf7992757dce31c39d4f5d97e659a48f94ac915fae9e4a0aa5ab032264a8a9b258a2262a9a54115ec9aa8ba9a489a4f8113657cc5aa44d312da5baaa69262898846296e649723119e769c54b1719e40e5e2aee1918c94cde707)
(k 8 14 0x14f5248d2948bb55b51f652a8e43e5e53e2f852a64de8e8bdd4979f643cfb1cf339189b57c89dae2f5528e31d538bcf43c89ec5c5294e391368d3481cc5ca39318bd753dd089db9c53cbc44eaa9ec5d9254c879f6a98c734e2f55143296764eea6a3d74ae9f654d4f4570df4a9a8e197176a89db6ae108570dd489a7a45d4a6d662d5ae8fb5f481b844594ea53568b7111a11b42b870a41d8a44d0345d4a44daa48d431c3070c7708e16ac0d1b16d7d94fa1c5eaa18f7d127beb248fa26d51c24591359a968b4135253d3b5049d855a15c240d1752d76ea2766928ec928ea9b84a9a777124e4dd04649f71b26ea4977b8c3e8aed))))))))
(br 144
(br 146
(br 106
(k 7 14 0x1e6af0bf7992773d3462852aee4f2f1ae9995e26c4da957626d8e2058b3b16e2ede618a579c452aa4a1a0877196f339e8e14abb09b5d96eed39cf39dc4c2058a5a55510f270cb3ba7a53ccf95a94a7c4c8191633c6f25e49cc50217c8f3c95240d5538a6d76116bb2be98a4e6ce76a5176a4b5d7e44c752ed6f0b14a2fde61d6aa20c93abe8e40d3f170f34bca7cc513529ae45d5f0f)
(br 166
(k 8 15 0x792a45f8b4750e25495438b127d126679a4504ea35cfa27c9334ea4c49732766bdf49ddbcd3951ae1ae57dc4f21551233cd3450d74993e40c9f3c97338cc43b93e40d0b1964d449810fb8925f41548395c8ed13e3bafc81b2c4bb3cd239cb3314b90ed3eaa4c498a3cc9a891da658d3798cb2bd9e69108b911262dc46596e579a5411885b8935fbb45d9035f98a679bc67bec7389f818bf779527d38a949d9665f8ab6598e2762fd5f2ad970b10f4bd96f31e7170772297d9db3d4a35c6597e35d565bc2c2951385a5ecf45c9dbce828119624ccb17eab858a527689c5c65cbd9e2dc67a073b17e55973317985fc9c62a671313ea3cedce8d0e73e8c54391324d3640cab176936b867c4c63c0d17578e724d170d749c2d72f9)
(k 8 12 0xd722639e17471ce2065f98e81be90b296e33b2068590bbecbc2de4e51d5e17f0b43daf4928e9786bc2e9245c81b494742ca3a168128e71b8cc48c88327d1a49efa34cb7cecbed1c6bcdd4a654938bf9da944ee16b99e95f15e39d5789a3685d1c8995b4dc5dc2d1352cecaba072fa295f42d3728f7d5144bd4abed7662f9172348b7ca91335efa1542d09b448cf50d145f98e169f44f97e5989f579a5da49c4d9ae7128467a6e63be4ea2ecab0bb6598a39d8f1310e89c9c8593e3ccf94990b44d9ed740843adc4ef029b0cf2aabc32e2627d5e6919e7993b5bae51a40c6b92b5f996ed17e9db9c89a7697b3c35ccb5d9662acd9ced7e5b8d333d7249d3b62c2c67ade8dc5d4b41)))
(br 170
(br 112
(k 8 15 0x48c53d0cb5cac58df64be9e20ca1aecd74294329f2b73d5c999435d9669312fc28bb35ee6315414ce562ecc54d96b56d249e9ce5165e24cd7286c91ae6498e6fa092f2ac5bd7691b14d37d90b4dc77849297262f96f31ceb2f28323538c9246c7999335355328695d045dc8d170329e18f73499414cca0a14a0a6693ab92b3ec6f257331aa8b73c4c53d8e2ad262acc5ab8ab2de49ade922acf357c1c97a52314c753a9e48d2945c3c40c3aacda639d4921eaf678af648af2dcb3629035aca3d6d8f17)
(br 148
(k 7 11 0x2acafa163bd43ca9a4659376d1f6a519e6494a57d4316f6d29626af21673863b9e26b9192658fb579953257214f5732caf52d1467830c2e823cd0b45885d7455a5e663254ed71ae354d72e6922ed495783cd6e695b54510245a959617e9b2e5cf27)
(br 166
(k 7 10 0x28f172a66598e6ad0446a1657dcf3322e15b172072f578a5325734f1aa648b72e692354bf738b726c45a82a5658c939cf34bd5f27103a790b998af53b5c5b99e4cde62ae99bcccfca90b26691a5ecf0cb8bbcd1a1e6cb196a753c85ccdaa15f1722e57e559331)
(k 8 13 0x2ee16b927e99c4c8190b48f2a3bd4b4510b5c89f4bd5e45d4b3108b284a785b5c22e1642e5e117278bdf48b897d3c99c4c5d90e3bd5f27349131961a51653c9d4a42c85a2c93a46a7a293314765aae55e9317988b5c2c85a4649caf97a9c348af528b74fe26136cb98c5efa29c8988b4cdaf0b14e99cbc9f943a78a9236af28f5798c5ee2d52da69a862dcab4390d355363555e5c90b48c4dc5d4a216c93542adcea5a28cb39d17216a52e673a5e8bae48babe9e39c73993131930719e3150e5c94b0b196bdadea99ab179384f99e33c5f93eab6494b0b19267c8c64cbdaf41))))
(br 134
(k 8 14 0x276ed1934924e9d91364d34606eab0a9244cd72068215f412e65285069d085b9a473b269a3245b8ea408b749d927d136638b7559663cd5e69caa54429562a84ddc45796e8916ea122879abcd226cbf2cc8990b6bd050215335ddb7116f410e79daa644e1644e839522693a5e282af3292b4d64d14a1b1227e9dbb49da5e3269e7d2768b2bea721733a68ed39cc95c6c232ca7d7465d86523b432ddb132ae57d3c2395232cf65794364cee822e2abcec6bcbcb8d1c79b2439d0f9d8ed9993b35ca797d348789ddcc69cdebb29266898c9938ed57e7761192558b1cedcf41ca8109a42ce5f891cf7113fb9a1eaf8f339ced3e927a78cb4592753d343e916c90af768ab91cc9858cf97d068aa5)
(br 162
(br 160
(k 8 13 0x67b84c2a9ab1acead8d33ee9e1ae24d8ee149c97b4e6e54c69972f34be3f0305db3c5dd7d361f24fabcb92ce4e2bc7328f5d1269727632ef631eda3e6bebb19657c9d6e14b752af5f20da62ad3b102e748d8b132764bee6276a517f4d5aece29a6595dabd9cabdcc9fdb6265d4c5192abc4c76992fba78cb3eeb70b20633cb72289f2dcabb3cd234cd713ec72ddc2408b731481285aa40d1f2bd4b0711f7088fb1ae119e6ba0470a2639c6557b26fa07ac6b846798a811238192789b269a23e812467d25633d028b21670a9d4b19)
(br 118
(k 8 13 0xb72ccf30ee49877a4dae5792b4bd362fcfb1672b53d3752aec2fd4a2b4b7708cf2fd376f25c6a8c92fac7708e118f2f1de70ced5e2ec5f966932ad3626c9ba56a99439dafc9ba5ecb256b352c0c5b8cb1aabb2fcb36b8d74acab102a78cb98995a1afcb717e39d02b3528d532c318819d956bf4d8a1822d25aebb2cdc30b13b6399617743878cf7d8a535e171b21635d0b6495a3e49f578713bc50a76d30776aa6c9d93babc2d762844dbbc65a2c9f5b8a132c65b4d6713)
(br 83
(k 7 11 0x10b1e685e545cdf42acb7228c9bebe49dae27c92341c73c2f2a31efae1156708e7216c948f2a324939c295216fb2913b938a7b861e24f6b0bb40a6e162be0ed50c5276c7708f348d9241e5243d4f41dab4d2a683881d0d3f49e1640cfb17ee79190716e87a0ebb21f6f1f30321727978f94043e912c91765b9ecaf9d8c932c41a033b2be52a5)
(br 125
(k 7 11 0x5c936cf1968117244d0b21693ca72a15f294befa24f2948e9ac92529d8cf2a6b5c2c64ca52f0bb6496e45ca92948d3b2be9da52c934efa34d0f3249db169ae11ce97a76384e722687b3e9a22c9f6490b32652a5)
(k 8 13 0xf3072638e26914a79a0424c6931cb71cdf4a4e240e471348f340907c4855c2c5fa0632c25afd02f339d4b4d1ce3cd19beb1239cf3a6b24bc880cef2abe927a693bc4be45b9564ad5f38913508c0c4ce742cf3349f24090b6490b2054b2909b295f221f4370949294a1d7e1642c9da4ef921e83b86a6107529c2f33e4afc2ce7a697d33c65afa8122670a4c83adcc92be838d589a96522dc9b15a559671319e126699490352592b913b95a3226cb3858b9838e781b847395f9d8e72ce0665a96d68b1a68994716e87e5454e06a52e74d8590b2170f1a667d7e52315037390346c81d7ce74de5e40c93d34172c9127b5b872a3855f6a8e757d4a55e9b0b1ce2170fca913a6834c4daa52ca51662481d342edab2f25ee729a4bd56f919235e162de1e32d0baf91373ca4fb4f)))))
(br 166
(br 98
(k 8 14 0xf91772f1f242d0e4d90347d4b2707cc0503578d54d8ab11654c3c91c5d011f691c0d4b3b156648af19241c083916e811cec93e941266c9b68e7266a0a331748d4b1319e33d4a28d9239c7146ae4898d585a1e44d0bafa4640d924ed331030b2e626d0264c5d23ba90b0e22dd0264c5c64a9d33dacc49d99551dc527b8d326d22042936b5db890b48d1fcc8b714a71a094f1cf4120647d0389cec89ccf3a0fb5d3eca3ccd412264c607950ceb7f149a39c9dc0c5da8f0bc09472be91c0c5dc3e92e1)
(br 106
(br 152
(k 6 9 0x26cb717e5bceca797f4929e5b89b4a952cb13b5f8bf4d8f357c5cbeb9a5cd7dca93b217731375fae8cb2be2e2be67132de69869c5efa45d134bebe91c045d95e55d162be2e47caf538cb5869f0f)
(k 8 13 0x2266118ea91528115e5b9c441892408212055232cb738e5457952193131769b0c249cf238abc76b5f0241077c4cd7b991749efa2ee462bd4928650e7791ba8559769b16e1cc8b5dc4c5d94ed724e7693b9994eafca82ed0f1326693abc9388b9da6c2ee16d7d49a45756e2ed136b8a0c4c5db5e9e2dc9b206d7192af9d881a0ebb2fe4e2bc4d9ae579a4b9ca449cc2409544de245d93648dae579c7022173b137271965db5f527d17e40ca9a78bb50c65adcc98991317691c0c5db9c65abd1f9390b40c5f96e4fa06779f427d7e64c5c5da2c3ba9e76a508b44cb9abe89a1f4f0fa1be27415d8d323e73c4d6e29ea0a6703282458ab99c4c91c3d8ee1))
(br 74
(k 7 12 0x192791da71102649546b996649f4679132830363992e12669d93b938693e8ed22644e4e692267dc087119e690af34be418b26da33d0f13e87b1c2dcd244d02c9708be98ee1226c998dd4388cb2bcc92a8bb35ccb324fa07d5b9415d967131135dc9c59b5c50d9e44dda7cabcd231caf19e5b9e46b9c489a0467be45db2662126cf1565062687b1c5b90355b25c395)
(k 8 14 0xcf324638b72ed373b0cf4dcc44dc9c76855408bb389032ad92d721e738e749873468ef64ae470a021dd293888b1f43edf5615495d648cf1e667b2d0244d72282cb28699a82d722e73d3c769cf272e6a09a15c6fa61f163ece7b0cef7240c42d76d71ce9db3c49d4140b2c81b246223449ae46b9936f20f29587021c3334fc91cc48bcec9d9318b96b3ec5bc5cfa44c2ef533b7694721e3ef533b081859718bcc6ba103132c670c648ba773da0df44c59645d232633b3b9314ed563b68e2ec76b2e276f26643e76938d74ed5642ce149d3bbd8cf282cb89d4c458e1a08e7ae87739cfab9ba8c5c0d1f21eb723eb92cc858817696642d72d7172499177395e2ecaf9db3c45e763b4a90fa5390479a0606838ed29e1e80afc45d6643c87c5d023cd178191754834add16cb077386067790345b272aa5))))
(br 158
(br 98
(k 7 11 0x42c8ba8ea0c9c43d3640d5e2ec4594f0f28f1722f03528c95ccec81aea45ca96a8af64cc4b89475051a42d17ca9036a877a0c7c881859f6bb1f685a7c85b27721aa813252b22e8321640a7c6220f412071751c8da073bc088b984c6a0692e1)
(k 8 14 0x2ace71075c8cf6bd0485b2424d762ed9e2ec6f6b837aed0745d8e42d92e11ae31cb97c8692e59249c939f2550e77c94f35d92b9c2a145794e6b8b735c65c9c1bd42af2a823aec7f117271179d8b72ee4e9b1178194eaf3488329c4fabc37a9e26d1657c47d3e16bb2ddc222c8b93345d02389529b1e6af98b5424e1642da62fe061236bc0c2edae64c2e822fcb7998c932c69b8464d3c659573b49c5f8cb648caafcb76a864cece11934fc29149d99234d725796e6f8b8d73e46bd049db24818f9505765996e64997951266793b6b8bb649978509b1a5765bb55162bd3b34c93b2c57b25f6276f9277792766bd049da4e22cab6493b47da640dae45d97951ae3c8af648e75ce1432cbb4092708ebb196b734b554ea5))
(br 174
(br 98
(k 7 12 0x16e452342ee764dd3e40e8ea50af2168ba96765c4a5899173e64e44cb8a0662d525639e7698a4e45c5d8ef81ced2752972c925ea7a6e4dd2ba9895cbe9221fc514e8d192a53e487976b1e24a7a869bdc4b594ab890fc4cae761765b9f49bccd17a3b8446dce2ae6e5bd17177139d91742e4e2ed2b226b91c44290757a25c341)
(br 82
(br 106
(k 6 11 0x1363b87720cde1c28127cfa1a51641d4ebb2268795657b2c43c7d45e7643d17a79179395350e62bf0a74c61e42e56b720645c622ec42c9)
(k 8 14 0x1c34119699c4c62e5634e6eb9ceca3a1e42dae385934f27640d0f768cf7097da095351c99d3f5229ea0c4cb7a8f0fb88f342ca0b85939113741ce210471448bb104599c50a2fc9f13e891c2792e445d12c9188a7bb485a66c929e9bca46bd04d36d116224c59a4817694f51e5242d93612be2fc769933b2072fa188bd849da16bf4aea63e485b269f3122e2a4af2dc898e2bb9d92b57d37a393b2e445e76bf276d37c8a7cec57a2ecf206d37085954d6f19667c644ed763e5af6da090b45c4f91a77884c8ada310773eb8593751039792b1da978bf7c8af64d0c7ca275b9d93b4a46597e4ee56ed4cc7ca3317a38c94acafa8f8b1aea3dbc7c9936127645e5f29a790b4ec70a771b31210841428637d23e9dca68385))
(br 106
(k 8 12 0x81cec6596f130e240b5c54993272162fc9b9d881abe9e31c50ade2632c80adcbf93e54819aea7a262dcbf938a4a6c85b5c2eddb131da53d3c579766b8812dd3727c09047794f4d90b6b85bced338995b53d479388d276af2869bb5c3b67699a6f1328e5693b51d7644d6f27c08bb22e81abc5d95653b5c8197e42ca75d90b5bc9c6394743d6e50d5f5dc4f2a692169790b51c81abc1ea029b9d92b28677b5c77a86afa78b093e95adcbb8986250ebb20251d2989adcbf939f44dd4f25ea1c2c95a9f0f0dea3c4d7626c41abc95a8eab1139daeca76390f116499cf135bb8485a86384a787a0253ca7a930baf857d0d498b86b9c30b45ca1a6f13a99972ee5f31)
(k 8 13 0x93b24d4b8445d31649f233ca0b1c5c85d9f492c970df40c59240981208b326caf348c92268bb3cc770bb47695e27df22bdc21dcbf2e5928d0c9ca9414685fa344a702812086bb24fa234c95c92f2e4be87757972cf0de20f41d4b1ac70309f4895d93b2255645d7256b25c3850e250502648b729c5b98eed0a73c89db1cc37d708311ae89954899134df42c49a46998ee11137686496e639a451d8e6170df6ea34271021638724095449d7626d6e21c93579a4b896e35c9f3492740cc45bd0465885ced366b947938551ae939a5da35d2740ca42ee4ec91f65996e4ad1345d0f638b764b872a95))))
(k 7 10 0x181898cb8d8d7ad913a7d044294b611ae104e142d249ba8644d1927681cdebe46c89b24d7a789d9a4850d2a5b093b45c951c287a1693750d71c26ba544aa7685a491316f5252a2550a52cec579af4fb087755c5fa966395))))))))
(br 162
(br 140
(br 82
(k 7 13 0x248cf314f2e10f938492b48f206381be5614c57e3cce75996e812c4859377c8f9948f939e82264cc9e68117ef998963a92d25b90d4a5e618a5fc0df243495be5ce05fbe492811ce71a0881bcc40be4b798879da562592169888970962c9)
(br 166
(k 6 11 0x1995a4819e6315692575d2174f45969315323cd2353b84408e10d713192798f995abcc34113273a8234ccb1e6e7938e139c7cabe6e40e47611f2859323e54e1f261a0881be69f31)
(k 8 13 0x1f2a38d7b0a04858f9308051ce6b8046b9248f9850341282196616bac45d90f73a3ee1159494c9899294d842be5ae3e4634d24ad928b2645ae46a770864d3c42ea75d98895082125c3b1206264812c8d722669d4857a4ef9649845798a98893409c244caf4c4e1ae889a052b81a08d33841883145e6459a4a32cca4a9856958df44ae524cd924a45590af96b894ab23d1338d0f231cc9429474ad8b5d1ce428b362a04a3a16957095350c48f0ea71816a5f34f1c26a4af7ccce6251c6bcac7ca173314f85cc46bc8ec250d6138432a624a98479da562324a59761f59231cc90c9d4df591ae867b5d023e52a4dcaf869844d8af324c24cdc226d020c2f94a9034c4c74aeba86e068365)))
(br 134
(br 82
(k 7 13 0xcb1a66f264678d22cdce9796933ce34113647c20e8239ec249317691e5765049dc2c85b9c73be57e3cce75b8bf3164ccac65c6c67ccd2759a049d9b1704859370d2ed958bb93e06b24bd2b19327b08710cbb121781a0ac48f9f301)
(br 166
(k 6 12 0xcf4ed0b1a685876a1f3b4d8a7c2dae3cd5e505732b1ae50de673c7c4a8af4d92b6b9732f2d20e2c4d656234c85b5c2aae44dabe8325052f0359588a5ac6c327)
(k 8 14 0x32235ec3891815894252503711c10e32558943591a62770b6b881166d744d361557226d5f410d7217896498124f0128e2e54258dc430e25f22bc4d9841c8b130b62492da2c4c9c4e068249c1d1627ce24409410e46224ec4e0e66b20af44e0426e82611715059e26d6e2e52634d562e50ea11f2a0941624c49a7021a73224835d374130ac435e822cccb4da4e817691467861205f22dd0b49d9216f4126434be430b24ca217413245d95ef94a8f30625c4858e4a3e2682604e70030bacac4a097299127738b944e16c90426489ba090f2ed425846797e21325022c22132418dc56249d2f80be48a292b1092308e265286585025576e54858a3c1c3bec3779d8ef1569b2c285c4e665063e504b90fa57972b7277431625cb4c4edda2bcd72fdf23e5629b9594310ab91daa0a6c95b5e5f65)))
(br 146
(k 8 17 0xb8a82f31632f102588c51a662a95314d89b6b931315732308f5885fcacf93bc9dda495ca47cd045354181cc4458bf819de4edf2b1528285f2bb0a15d8bb7793e18606b10cfa78b133e569eaccaca8252e7650e92bf6b840984428bb2c6762ed2650be458a624ed315d8a562c0c20d9e5fbbc529aeb34d81857f3b55c9da843099950cac2fd623e68298c0c76895e05714c563495cc2c5d92677949598a4ceca7abf41818cf51df71b14a57902355421296b94ab327cef5884a692b327cc798c3c2af991e5f2665231ab81ac8f939ed21f36918e1f2bb6a933590c767ca473a1771409691766b98462a04499164fcac57acc9d9973f40c6998ac7a096928e6b8cf35ee2f9176177817cca451cbb35df25a6e341508b343c69a7c679a6ef4fcacc0c5d9576987739caf67be56242c8198f731f281a6e6313)
(br 152
(k 8 12 0x1493b45fdcc4997f4129a97a93272922652626cb0d053381c8c99a5f0f292498bb246bf8192f87c6c8599e14c931dee624d571daafb096512657d0533958d52829340c5babd371315e26d8e598a5256a19662fcb72ceca932565f65f491aecb8594b3cc659e67d1965ba6479a9aa3d3c52926a3bec63966a719e2defe5769b3387867a6c879a72b136ef136b32a6a3b1e272918e4cd135b97d2de8244e9a46d1fa98f9a38a543c63c7e5f01)
(br 148
(br 137
(k 7 12 0x1c4b11da26cd3a094345aec808bb679a6b70da4f90b6b9a6b919e2ecc08f371508cf2dd0242ccf58bbcb58c92edde2549daeccb4d94f27cbb52c49b3c4f92ac932d6e2e4cb69cac4da9e50ea6778d395acc4d8b741cf9326021bc80be4c95087d26d02302a5976b734e82c7)
(k 8 14 0x27cc712eaf8afcc8ed3c8a540a0253c6abbc5195e1063ba2d772b31dc2176599247796e599e45b9854214a1c32bb5a2d4f1df33265630f13b9398191833e468b1c2959593f4f9de2e470a832363c1c678e150d2a1da9b11699b8470d0d8e126cf2770f18f07778a7b3c2be0ec7202bf7c8e143d0159c6c53d763853633d723254a2eca56b864b5d2a284709428b29c67d049d976b130230ae449adc4ad4958a82bf7c893116bb5c49da04385765ca845cd57a787dae8a54ee66b17785cb84709ae811af412baa0ac53e204b7ab2d32662c52650996d71ae9b132b913265a95670b))
(k 6 8 0x2dc73cac5b9e640e0f271f68185db86564bd8f1f1e65f93b7ca56266f94bd8e59c6c69a1e4ee373d))))))
(br 180
(k 8 13 0x1951cf3d22f31202615331ae32d9495a0a930d117528af4c85db5d27127131ae42e27714088d3b442eb2d5508b932c93aaf0b1ae79c3495a4e6bc6c658556a89f638ed8dc4e8242ca4aae999495072a552168ba949da4e4ae2687a2f5921e8da2e7d588cb24cf321f2f1aa32de624d3f1798c9444d27a6a7a2049bac64a42e63190f98993b197278b8bb8d92722f954a840c4d1b629175567a44cf30af6aaab1798893a0495065c4d4a32b134ad054986879d64e124e226b1386b254e639d2a785226ac9179891322f3132d9485a5452ac24cd2b0c7ab9dcaf70a62c58c88ba949da2eb927685d64ac9f2534d58989dbe5ae27f3b566e28122e9b8d72091722f3b52877c2d173e4fa3cd175c849e16f92772b45eb2b11aa7c8f93e8b15c87ca2eb8ac6b2a12162dd0b6a92f45eca45cf3be917accc64b5d)
(br 146
(k 8 13 0xaf2322cdaf9922781129898f98ca94cc9811e652b920644c19cc90bc091354d642fe0628df2949594a53651d1927699d6427d8f29898f928e3e4d5bda6759938f317663be479ca5ae25313276188312a5af59b8a04c08d749f52c69812e6e213b85e047ca2eb9a48d71f48bae424a26a527699869d1e278126e9f9474ff0371949b1296324dd3b226529aa5925e9b8a39dea4658f342f52492066a92bab913998ab257574cc4250d374cee3812964bd17aba1e99aa6b2b113b51df22bc49c4c85b5e525243c8b71c703293e88bb3cb72c430ca5723ccd716ed5117c0ca487a6640ee2b1aca8435cd55d98e31d9e52d3b49c8b96eaf2b2b922e639947ca1644d9e77b992f0bb6bc2c65c5c3562f0fa782770b81a368787f1ab0f8ba94b9206af5f90b45c40e2e5953b8dbcc6aaecd716e45cc767c3d3731)
(br 140
(br 98
(k 7 9 0x29a30337a0c4c8bac21cf812a683271ce89aae5790349c87aaf2ba68a990395863a066f81ac8e71599bc0e7ae10c9be94a2bd03a69413e470a3485ae264d36ea2068119e70a9465adc24d64c9da8afd04566a6f32670b16f174becb31)
(k 8 13 0x1034118138682564c998df431cc9a08c9989c28d24e8597d8991356502b092970e14939ae70832504e11f2711f25079281249714f73245d0b25679ccd524a4e11ae22f0f2173398aa444c8b90b31388b7409c279d29271aed49c4c0a4e89a04a0ac43c992e1c2a94bbab258917204b1a78c91e5c232d338988109240d0238e048d9178791799aa45b9173e73abe8ed2dee2c8917c09e66244cd71af811ae67d043eac424d665b97644d17639933132889dc44af0231e274112f5d992e122e5992f5d88bbcced5f91742d96295933142d9419f65303411934d70840a6f410c7b2ca62632e4e3850b0cb898cf21ecb4d8cf57d966295))
(br 152
(br 128
(k 6 10 0x2ac89a3644d8e54e5631d3e2bc4cd3657ade2ed52faac8ab26d0245c87648b344d1f43d6ec51e6384d5948af22657ade2e952365f46aaeaabadc57b262f55)
(br 148
(k 8 16 0x26ce116e6492444d265b9848989f8be0426cef4ae262b52b15ec73be1e2bcc98be544c9171f39526752648933bc89adcc255cb9a9f0fcce947ca2e2fc9dc2cb255caf32d1fc69923e6fa25689d5f321af1342cf23e5171964921e34eaf9917e57917aba3e659e48de042fdf28b8cb2490f127322fcb31aeef197173cea48da2ec0dc4c9ca8b745c5932455e1f990e24913f816aa946998e49e36256cf8792b858b733c70b1e2e1a677a4c89adcc96aa5422e56525f6998bf7990f63d7d21f598b8a50a5bfcfc5b967338598f3ec43f1ea5324779c37d8d895d344dd5d5356627652163432b31cef87863abc69d5c8dd249396e42d2b4cd36cb8b8c754c63d5e2755)
(k 7 12 0xad6a4c91928d22e87df447e1e44c70a27a9085021c6b23cd6e45d92c51768b90f8d97323cab8cf639dcad26e26d518e428b7629aa40d0f27f7310aad27e9b8989dc3d038f8c722e64a1489936d5316376505fbcc9f206c98b9178f8d31dc9b89879afe362dcbf2648be348da5e5932599176579248ba3ea90bf9db6ab29e61ea5)))
(br 128
(k 7 12 0x32445c8fdb4e16a8c94aaaa354d73844d8b75b6266b8b7708c76218a4a9132ae54899f27d23e26e2e5edf36d0c78d9278bb84c21f463b85534116e26c5bc4d8e31c89addf22be2e44d3b4f8e144c639262adf24fb550a136c71175bb84236c770e14899a64da4e3248db1cb370e552a24e5522e64db489966e1aaca48d93343c70c6daa35d27386ab3d)
(br 134
(k 8 12 0x81276a78bb32f2a6549de04ca96f7140913362b09f48b58a945c8afa97024ed4bb8d9449942648b349d025b562606ca95226204a5286e20d255e5493a96c245c9558d544ec87b3255f0294ac57121e1033358d854a43cc098958ca52b4d08a1da414693b3242e762491579de04a9226252d7c095754e154a2a4c922669162899f48fd6489895b5f02ac8995ca148993b2492b2ae99cef0254a96ca1e6d716294c4c4ed622bcd3654a92b22ea5236af25652ae495a6655e52d71ce58855768b7469721254b13aad042bd622bc40b5ccac9d2a2774149eab49)
(br 170
(k 6 10 0x3cc699df3b166d71a663b84959f71b2568dc1c4ee563853b77c2c4cc9d9977b42e562673b778b733ce71064ee66e163c4c958b1d2c69d5c77ccdc2524cb938cb50441cce2717)
(br 74
(k 8 14 0x1c457a4e2dce22dd4216fa9589a4b09f43be2644e2f810ab6391712652e57135bb84a0961b6889954899627dc0889a2eb7146b332487a36c770e14639175789b2bc99e74859a7610b73094258902551df6d25640a2e779f62634c64c2dae32440ace4e45c8b9a6b322e49a1eb716e598838da1e065138bb1cc970e544dee245e823e85bdc48bd04959f72a0d31329f17c092b2cc87a2ec71f64ce265262eb7325c365)
(k 8 12 0x77c2c9b2368babc9598e858b78ba36e11768bc9ca09475b89daddde13e5db8449a846b97741638cb8b8b726d173bc65a2c9f95c4c3248d508b915e5cc4e82184a1206c22bcd321ec921e89b1dc226d2715e5dc4c5395e31d76e16aa142ed8e2570f5b9133870243d17588898c47c96f95606e246cb596f13a08f945c89e046bb325ff0263d7222e3158dc49dd04ca20457dc457e274113e43d5e4ad135d88d5c90b64b850b6513e4ae263be3644e2e44cb322659a2e71a082ecef5717659a4c77a573b22eaf7093b13b5f9244ed7e5b9663113b5f9e5023bd172168be04578af89e649d92562a5)))))))))))))
(br 66
(br 84
(br 150
(br 112
(k 7 12 0x11d2ca4d28e92a2481d443d8a3264de2e8c7a38bf40c045d89f89a06ed11e738d344c89a8d8e40489d5d7643c1ee1ebb2bd9e06b015f92522431c97012caedd29146388ed949a43ea2102bb2568bb1dda35c47902bd06f3e89b4cb1e0287262448b5a8f651f687d560220765555f2929474eddb37181aa8dadd4dad749b947dad551252541768d53ccfb32a51eab0344ea321)
(br 76
(k 6 10 0x7cc046aa836d21a0ca8240d643cce7196f9809f48989bb089fde459aa76d1f67997b492a663d84818084d10e59c048990ec5a0c74739e65951716643b163a2cb0110f3d7c9ab31)
(k 8 15 0x41125a8d6497913485ce1552179a2f4112621f6526912808ab79941585ce2a7012025554762c841c6ea62953314a9dd603415ec74389421444d98a2bef24391738d045ca863a3a2512f31d22e8ee24c09138e93d285734190b5480845a9f952a95120f41ac8bd3e94748ca0d6422caa506b23eced36604507034f1aa547033b17a7d1aa3568359578ab18eaf10e808ab9ea6e622eca3938b5c04bc9253956424a03658e84d0e572f9051596a223703071c0ab307302b0959a9c4c5860e314b389c768235ca088b811f45d45d946c31d9086b93ebb2cd42ed1aa76913564809e65519e6acc422aca80893768b344d8b1d4d85517aac8d52ac4c2ac9c7ccc43ed176397a43cc762c750e21b410bb6abe439ef2b28e762c757281)))
(br 144
(br 146
(k 7 10 0x4ecb89547d1aea5113c08f34685544c67ae50242d4b4115662889654aa988fa2ed4a33d72f93526291344a7a3e4f35c8ed2ba9ca25512e33d528413eaf41766387b5f8e6f221741769414bc8dd1ea246c8bb1d12e1)
(br 134
(k 7 11 0x8e905a12a2b09515741389082276ab24c899cc76a6c878e8bf2f4449bc6aa2d4a511aa5e899de45ed85498ea042bd9e6058e53d7e1c6f235ea24743ea951213663bb432f1a4d545aa35d1d0d75ea26ab41)
(br 158
(k 8 12 0x21e418ed57ced271f276b5c3ecba9aa9b9d90b505ae93e0420ae36d21e24c8e19efb29cf62fcb38b8355764718e5d9ed174390f5fdae45ccb1ab0f41c87a84a3926712e30157c746795620473d54c58e89b45dab3122e408e745e3a28c71116815e90345c999c467a048ba85f22f50b45e82b910f42ca227c8f40a0215f4f2173323b4137846d4f5dc3c6bc2d0376847566cf17aa0afc8e8e6a790151e7693b2e2e2bcbd2faa0b2df6a5)
(br 170
(k 8 12 0xf935467a846b8a745e3a8117a5d97ee10fb655c253d957c85fdfc6ba26af29f17a08d51548ba9465907239075794f8bc745697e8b95ee1bc93499a8e3ee5e42cb5a2c85a9daa51cb8cbd7a51d2f29df244cfb18e528946597e4da0d445c86f988d57c91343d7a2bc8726c26d7a4115e718e89f29c4d93f1d40b142bcaa45c53b5d275e92735c89be54a26c8bbe47d9965fa9468491a8f4124ac2bd8e8e717abb33cbf10337b1dc2891162478113731295f217c8d1f24926ea3d844d9ae93a063b01)
(br 142
(k 7 14 0x2f37529413626d53145298f62cc4c28cf355da21c9f628a7e14951964d29e7daea1772a8918e44d765fbb47d94743b14a231a4d1f2893b542135173b44db150233ca3aa6bd294a39ce8180d845e4722edda1da514a84d3b5aa1da511568162d246a8932cf757094240975294ca883d3eeb79268bf1535dc4dda2f2a5236bc8cabd2278530a5ee55121856a944711364fa058b41)
(k 8 13 0x511157d2ea8d2a2a516b2088bb898130371ba87ca24b8d454abd0bb5d57a4690244cd752d041bd0f51d8a54c5dc1d0ba8b546ab0a2696b42c5d8faa5216932263ed1ea2176a551cbab0b7d2ea378afc292512e1113288d740889a058531462b545e8e244d0255c08d72bcb322641aecbf5293721689dd49517e63e15c215b3b2072f4e4cad2444d4fa093bd09496b489d070a6294fca924798a1ceee27086bc6d1940e829ced44ef0acadf42a94a44ee2c4d86daed))))))
(br 156
(k 8 17 0x7126297a3e46cac8e12acdf3317662a2c5e94a7d899592960e564a53862f5d1c22871346cde4ad2346d1643d4e384890bac58bd546b865c5e6252cf4be9176a913ba87dde49a7685dc3cfb22f13b2863947998cf7dd9487a373d0878bb16622f5171f331388c7314fb0efbc85ebbd1262c4c8fc5e82615652ea45cadb29348919e6acf5431d0aa528c690ec2c74a51da8b87dc292b45eaa41a08a0a94e21bc8ea25430d0768b952dc4e245c27ecaf92966217486bb479a34a523a8b9447697a71a085e8a0a776554432de58f131e626e4631d37a3c3c24ca3a6d8f17708b28faf92831d06f43d17639235db85432514a23aa538a622271d2968319181116aaaea7a262aebe6ca68517594b5a8f5d7096d234ba8c7aab8432f6a86a968301)
(br 168
(k 8 13 0x11b44c4ee6653d5481cf463c9326f472266563755a08bd9ec04c28a355c79cdd338d86ab5ce78f94f5bca794a28d736518ed514b5595a930d1132a693bb49b98e51e1a41ac8ed2f4aa23cf32bc65c4d275283ce1a595da9eb5c739db132bb270d7ac90b5294682157594f6623b44517e65a948995986a7a566cabd38c646b86bd057a1fc28af45297b5917b417985954b0b14189c8d2f67885c34af17a4cd5620d1e8dc4c86c9dda31d372562ed565c565332b2cad730b156a0c4c5264631e8ea0c6dc325)
(k 8 11 0x11705da6d0245eb2c52e64d9578b9578f94f2ecad8dd9434e2e85cf423f8576897b5cac94b1314a40ae6ca29512356930d0b29c281276a9a4e6245e7a0cf98a048d8fa991ce8baf498a3413b8de3cde49927a3b8683010a540942227712f285d648da2f4922e897088bab3652fac598c944fc9f9e7371da85933798bd38b5c798e327a094156462a4b13266b0c9d0226c87114b2a047cafa44eb2992347c8ab9ea966319)))))
(br 150
(br 75
(k 8 17 0x29ea726cbf02d906821576b51dc21c36b3b48e9c3479089b809a423a9b3085596c89cddc224e021e655926e128e76a6e428910e9088929c9f10ea3709e428c3096c30a26b31565dc853640c1fe3ab343a0457aa290a027090215c8f1c257aac55a7ca344b244cd565194e28ebd3b46497b1d3555e282bd0c21cb844cd56c93e8ab156814d8c91de711e459a050ec50d26a43190899d1e02628af6a8ab648bd0bd59a6d02950fa205926a8b362a646492b2074773864c865e3862e243791a73d21ea0a0f5112b86a0e8bd95f253d073ed33272d319313948cf0fe9993390c5c4ca667dc3c485571341e3ab923a4da023266226d1d90889ca4498de6917a8b929909845592689325c2ad19e4f89b1e6c92655e33d175c9172649f5995aa1)
(br 105
(k 7 10 0x2ac55a643b47d898ab354814d830a049943b143848123acb558ed38418936815d84cbe48ebb566a1149949594be1a2050d2931d67929137177089919e4994155c344c9570708791c0ca3a57177cae44089f709e6ad)
(br 81
(k 8 16 0x39cbf1365784da1c822bc9b3e8fb4863a27c5da3c73a6c50602bf709c4388ed8988793a3a27c29a328f1e6a72fdc279073c9d1d4390f25279c4c5da032714e7dc75364048f10e73a6c87afdc28109b8e929474f223a9b4089b6aa545797e2cc809e69b2027d102a088180c757a9910f5e9de8186133cd51235eb84f210e4fc745595e44d3ee1388ab448f326c30a631d18ea4b8532c51124c8738c7449544fa4f1d4c55e3b495265ae2cc45b14994391b03a8f17667b14459568918e81a65c2c90c2408af1ce5fb849b458af35c5fb849b99873a048724d4e176e17dab435d7631cab0deaf226b36786f2ad962bc55474e164a845e9c2474de48cf915f3b438ef55903177291ab232865dbe470a271d49820e4303252909671313692c3ca0c35ceb9)
(br 87
(br 80
(k 6 7 0xf9384679766f1c2154e12ed642cd322e5aa40dc3471c23be523bd277c8ef40e42c919240d96598ef2ad76ed)
(br 86
(k 5 6 0x48464a2f291367d85daf642e1131ca8c922901b2be464a423edc226e031d)
(k 8 17 0x4d904195da8c89b28c844d91ee1136a3c0412c5d4d84e6369b709843e8f351d3612c7f4f89b2a230b5c3292c3e97e5927d267113e2e95dac89f76a8e24ae12a24adc2476038f22951bc9559b84b1bc20a4ce2504e11f294a3b4513f2522e8e92b70d5642890e228ac2466422edc254440d26e147879b854e3853e790ef4ad192fcb34987d4f951385014792122eef18e389218c985515de931c22ed268f1569f44b245e9456486953879af490a02ab16687478809a45e9ecbcaad36504c9202909c42ad7a894fb143cac20d28925271a08630d25123a719086f24c4dd1e021e637a8f1d3b58a1bc790d2989c5aa95232164c2b096d5468226e023e531385aa3bc610ff01206e164a6423a7cbbc319fd26538c94793635cc94c89b24c8222c7c9ce8ea4c9b3889345c2a34190c0dc2b9)))
(br 93
(k 8 17 0x4ed03465c2938814663aa723e499134790344ea24748f778d78caac87a3293a3a385191daef89a7c76a5244d39a090f8093b28b2351e424ed1322686d0476b843ec047d913ccc84e21c30f3092351cd0a1f514e461236a3c851243c4794e3125eccc8443985029b08f2064a6268955913226894fb248990344d1e4ec90966875390140d2721f1d0c9a0a47134f830af470a7c878f28705e2d93190a0536c518a46527438ed315191da9f246b3898ab6b89f202949a430a249da3a810d240b5435502c54da541c28b2066291377a3d565394724a8123a6aa1c934dae449844b8481458e12044da1d4e22673ca47099f1d7dab4768ea2e50222c81708b9648c71c41cd92ef55877c4c89b8470a6d3ea1)
(k 8 16 0x1f4899c48920438a26931128b0ef8991d20536c51133e9131de8b44b2490a024a49b3891340a546aa3a1aee11f592990694d870a4e0626df641d032a2356ba9890313559035fa7c8c9c21e63a3552a2053223a9b62a9ca08998e91964acc8e9133e53626d2344d037094e26d66a107f898e733ca111b7ca522ce3a814dab44588129d2650494a3acf09989a06e11178991d4cb9c4c94e48606f94d91d324e722e4cbe566b9))))))
(br 144
(br 75
(br 80
(k 5 9 0x127324d726c7d1de204fb6788b6bae426d9e3cd92af1da4faccad)
(br 86
(k 6 9 0x34a163c912bb1160c2ab23d7a24d7624d72d71f68b825a6d5e4ce92cf08b8588b2965222e3a2ce2ebf)
(br 82
(k 6 11 0x1c465a04358cf3b91e6f0bb13641404d220cf232ccf408bd40d728b0cf5e90b65bec5e97e40cbf5c894924f21961fd7ef32025fc0d02a717a24cf22f4bf208bf2f525708e22f6027d)
(br 92
(k 8 15 0x18aab1c28d21c5eb3c5e94e2f62e7d84daf64a1ceab22e55b3ed65d0675990b558b3998b38b8b30ceab458fac915626cab5e829af66622685af4f992a2e3ed1c458d7559466f1de8ba267d8f945cfb00a1e164e733c85b5d5635d4625ed753845a821fe56c924a79af566930fb23a2e154ca8e4351c35d17b254346bc7450752354f32feaa2acbd8ede4556f3b5308a72ac9a29cab29f0f41c5fc0c67c5e7a23a55b9ccf2ed8a14559b24cf2fe5281)
(k 8 15 0x45c7d3845167a27e5280974404fb471766f13670bb489a3a47489d1652096af86825abcae6a84b1bd562ac5d9da9b2fdc26114e3e87d6a870abeaa51d0b929e434a7a76a1a51c938e89b0ae4d90455984a19265fb868a2bd6b17ee1aa86904b2ad36af92a245d90e252a2a6e263cc308616a4d229e8b0b1672f6b8e71767dc2c5fa8f5f49c3fb5c7da1e3a1d440d4ebb35c4dafdc2810ab5d9da2acde2ae8e2f432a1c5db84f22bc871bce21c2a38634daac40d5e9f44873c0c89aac39d6639d56870963a8e15da6d02c50e1408949c250c5d95cab308ab809a4709e44d8d2892029389b6b9c217ca78ea057a0615e9a4790de4f9c42ed4e816aa545e9262f556126ab708226c540acd0e1bcbd1de890aea28d22363a6108b8bc0444956e15785e9843f9de70aacfac9)))))
(br 87
(br 82
(k 7 12 0x12713b7da2e4a4faef2cc46516e71c2379293e8ab6b87d1c5aabb1c28c86f388ab3cdae1c56623c6b1fc7173af45193b819177790345cee59afc3597e1dce20ee57468ed112f3939178cb2c598732769f7d89f92841a35273851632d1b2ae2ecf)
(br 86
(k 7 9 0x3ccf945c4ddc20873bb6bb49da2f3d1f65d93b44e723bc9bb08bb98c743251a23d297085db85da227395263a33c9f9ee1449c81b86763ee5e33c4daf652324e18ed148b8bd2263a45c7db3cf3948933bdf23edc355)
(br 80
(k 6 9 0xfe4fb545ca344f8cf27d1a5d0ef27daa57e3a1aa8327d1b47106354ab6789b5dbb4a2a0e27cab29f5150cfe2ba552e61debf1d4691327c83d1c44d573b45dde3551327694c051741e4ec9)
(br 92
(k 7 14 0x1031e717176518ef2268b9c28b28d56c91565d8f34d9748b9f292a1a45e3a45c8ed04f9bc8d521f551066bde47250ce1268818c973d047c9c33b1772fa88d52931d1e70d1f689d54779f67c8bf83d16523e50f1e7179ea4c5394624d566f1c2778875191e2f53644c79d550d4766624ca3378a318e77a4c73956713ea4a26e2f47)
(br 74
(k 7 11 0x43cd23e97170d744dc743b4e1aea1a505278edd4cd8892e8de2ed2650529a3d142aa3a7089b3486f24d121bcf3552065e89b18cef3488b1368bd1c638ca931564f9bce223a779c29319e6f3cb546aa3a2e9da2ac9f21e8e2acdec5)
(k 8 16 0x10370d74585df1d4f48b9372075d76a7a11eef8edd444dde4754721ee1465263ed1e24d463bce14fd144fd54554aa1948f8e88323dc227c8f80a347cafa4edc28b8e1136479a44da25da51c34cee7a51e1a26d2724f395847dd063a26c4f92f385267143429cd33d13693c75aa384fb13f291e63b60627df686d051d1464fa1f47276958ed869474ae1e4ad0f7dddc4d97627d2b81a1e8cbe47c9e6a38f9384c9a095f8ed6c7999e97a8f07a28cf3cca7c5c539bc709365d0e25d8d744a4c47956c921a3791d99a2f47aa8f33e52f2274728e8989b9da5f7122ea0a7a51d133922e12cbb44d564abd1362edda37883a38251de8b9248ba3a5919e28a8c8b9c245cb24751728a7c65a662ad1789a3d924eca70969b10e8f3c8e122f1d1c24fd1c20d3e6f38864864a2cbaab08b559ec6f113558bb8ea7d12c5))))))
(br 81
(br 92
(k 7 13 0x1431bc7d4953b103a09f63ec7d4387d2fcdf231aa3854929ea083f9295c3a88128ebda48c981a76635f9670b14e10252c2c31a6d7e22dae59bcc324de28f4317ec9354ea1fc5fa8663e1c378fe3857e3528653d4d1f408b33547d438bf52b9c379414950740c85c357e385ae28f0b1fdceab2168e90b22d9253d1d56885d3d25474ea5d88b3bdae2edce3851d1c2f939d8e93)
(br 82
(k 7 12 0xcb1f44f9debf2b45f95a3eaf4b309b33d7a27cef5f85daf45f9dd961cccb4c4fb599c45da16679968921e819035d90f6785739d991ed7a2ed960e640e9ea0afc55a32cb3790b4ec5dd045f914659be4a1ad1621ecb7da04289162edf6c9)
(k 8 15 0xa15d89f28566ed17a6f15673bed2518a42c1c57ac52b68a0e2bdb68bd142b32b4aa98871204c92847cb14ad4c64e32cc918ea118ead1aa648bd38b163a8717e2ccab508f956b5c43d7e226c713ebb40c5f9773b17749628c7314a74a9190ee8ca3c85a9c41d2a1bd4e4ed1ec718e53d4ee713e524aa2f9258794183afd7a14fa494f9d88129e1e4ce0ebf2aacf0a2bb50244aed5ae10ed21c6ac758a43c7395d7086f939418e9c4c68d5495c244e4e49e3a795e8bb509f451d8e46c258fb472763abb48da8b233893b0c289a4e5530f4521ee117f1d40879a1e813552a1aeb3508bf19e792258a2eccf3855a9b)))
(br 99
(k 8 16 0x185231268923a8117e4091d3fa5e47d194591d3852646aac2adc248e3aa7226708e14491345ce244cf29f16b8991341c87469072ec7923a5991d5da04a3a25363854e2631310e89a044da253ec5113448ef4596644d3ec91237793b55441c0c95c1dc2385ae53cc51f6ef8e91d0fad531434aed3623abb1369daad3e384c5102d55391d59a547c96635536355ae246ab2cc7d9fc919669b14e8d8ea844691711a77c750e28b1d19f290d2ed206f94dab473a2e4587f1f6cf286e75094e47451e2e24d478eaf48b88ba4e2645e06e128e9190349be45e913929138b91d7db9d3633d5ab9)
(br 146
(k 6 12 0x81349478da1a9b1474da7c85a9c23e26ab11e44d3e28a814db1426e1619e81a090b7cae4afa3642d131ee823e47c9bc65bb4869f68e1dc859ed319d8cb1126947c8397a940d5da35df2a1)
(br 125
(k 7 12 0x1dd0b2cc44a7c4fa843193e42ceea517242cb91ce9b5088ec2c85b86ae26c9528692cf0814d88595b4512fa2d7497a0687d55c228b0b2174120e80cbe4e4fd451364fd0626384539672711e40a6e3abd0ee5392a2a6e144c3ec753e474e14db144390b49d4acb)
(br 62
(k 7 12 0x314575c22bb134757a8f23a5ea4c8ca3a9515d5157a21d033b88743d1638431afc979dddea507176838c4cefa085eb844ac4c2ba52a5aea7c42d7a4a98a5ca9c47a1e3889f4a89f1c54a62a6c6b89f0733bbbd92a1)
(br 83
(k 6 12 0x166988bf1c8bf23c2c5ec64ef1aa52956d70811461635e3262a1c35616778ab62ae4258274bde648d0e3553e9b07b9d8ad91862d24408bdaaabb4385a3235c37b1606e1)
(br 160
(k 7 12 0x3bc779028f25449acc5e9029b192a113625434902b9315564f8832e54a35c6b94f70d548193e8395f85d144793e83c748ec378619e4fc8c81142c923285992a51ea2c1029b5e89b629421971342c7797e471ed4aed17a5c9261dcc91127b5291329455b5d4244d3e6f)
(k 8 13 0x859dea51aa23323938479da6c649aa26e3a5ce7693ae44d94a8e90faab84809e6738a57093b44ea626c56b8444956a5858ef42c52b86535d0d270838a26185029b2ae8a102e10e643aac6eda140a6d8a1aa9b4c426d8b1d4a8a9a3a81136691c385081498814dd155a1049b50881a0cab2268ca7b990ee4191c8da0731092d08bf2b89baf90322d063be3a790b226c5928857354822cce26928e26e8a42e7a2073d5873242d1d988cb3da04238816ba854aed11e14b532875f858b9c2d138e8ab29489c744dcf50d9d847a0467a4c47b2470a96522be2bed54a88762a6cab136c2893a2ab46597e4f5374c47b4085f26cad1dcf233cd2a50eea176881926711de890f6770c689926ab15647926ad07364a84df4f))))))))))
(br 156
(br 81
(k 8 15 0x40492943438e45fa347511d55a54ad0f963895c6c73c4e5244e4a3bd071265dc4e3abd13e384cf62894ac2610fa48e3253d138e899c4e522470f44e4ae15e8f92f55a22d253848ecc45fc054a79226a389ba289b2a96516b94d05013e8ef12989d063a0fa4fb1c3eb9c8ea02bf07747936bb708cf10f5994349ce15ebb440d964f9bc435015e9f24f9f4fb528e12f41f50e2f4bb709471bd5ef914189c949f941899f71d629c42ed035295a62a2428913388af309131447da26e1948e151d4148e32266e14c5418eb243849339cc96396638473a3abd2964a2f4fb1df0711d639de59c4e521ce712768e9e626dcf4186ae4638ab1668d16639a381c506c72263eaecb93791318eb92ecb39193d3e463c7592a1)
(br 75
(k 8 19 0x2e4354d30115ee118a712842f4c9558b92f54a2acb9538b956966509311dee12844057a5694a5c9436323b7919f371c4b31137cb24922ac9b2e4411567114b01156e1284b62f4c9136b929cb32b4a136ccc2cce2325c222602508ab35cb329452a2eb9286662ac93136cb2fc4dacf3e7f21a11d49d7a4a5722bd9261a08f932452dc4e254e6224ea5809033e5c2294f932543451366b8c92e6c209b5dbcd1324afb708f9315194966231464ae4a53889b2b4a58089b1c2bb2b4b32e5430f)
(br 105
(k 7 11 0x11d32ca723abb2621aaab156354fa9f89838aad0e2acb31ab011e4894db143889f20e86d144fc3d764ad035f87910f76a2e7d9c566a5262708f33561a43ca52631d28b419285962e86a6c3fa9c998feab94ae43e4779752351ccb5589f1c3451f30f5d94111663ca421d8f255c822a948bc7447556f959a845f9da3850126250c759ead)
(br 93
(k 8 15 0x3848091222ce2bd2b489b24b923a64a848e913475364753e3854e44d016287d64830c752a5689b15680a06e1508cf39cc95cb1c8c87d2e456973613094f3b494c942a992629724954b51388aecaca7be47d94e24d5b1d25651d7a52c9479c65c229d259889b314ad0e2a580864b84aea4a9f50c3cb6a7a9290d2e6862853124b51253432075f4d89f3e50113e5ec4d0370889c74f95955523b257791f1c2a0c744fc950162889e14c52bb65227258cd5c8e9da50e4a3e4ed14f65b082f5f32711240ce2648935cbbc89b1438c66823e6623e45ca9f29247253ed032a7197096b1c2a0a94ad80943156f92267cb248098e81b854345)
(br 87
(k 8 16 0x26c64956ef30a5eca443d8af917b0d464929124a4f92e4c35109b30841628415291d2944fb151223c89649131e70d1372518b1d19e92905734113e30a32929478e8ab4a95a32d4a1bcad294f2156c514592185733119e739264ad19798bd47519558a0c660624ce73145cb3df6e11ce5591637919928f92b27da8830d1ca2a3a931be822ad037091d4a498a3455a259244c8f2ac9b1270d0de2529346c94709df1d5c8ab2352512a4fc758a08ab31bc7d3ed4a712baac86f51eca29d55468d524d2a46c8d8de0e4abac887d768e6912655893d66aa24d5986a7a711e63ea257a2f4bf568bf33c65c3d4b011ce0ee9b6a86f70947226b31363dbcc37a4afb226ab678c2a8a559e659ca477c759211a43ca4869df1d19f255c855d1c31a9494b2596a1)
(k 8 16 0x1f49b405032fe46916691268911a4a525709c41be26116e1468f922536c509b8e845a3ae16a91962a548ea26475121c5194ab24458fa44e064c47120e6baf434a54c95591d5fa7c8e99e64acc4da3a1569b6289b3852aa72a21371d98a02ad1de28b294d9011bc37c95c26b89b38483a9eef8e87dc755a32486abe77c756653a8489a2e29df6525662b48b9f69b142575ceb39491d39e1a11b7091d439262831b40d7a9b23aa129e4ab9))))))
(br 87
(br 140
(k 6 11 0x4ad310e341196af9e623cc7a393308995d0531a99810e29bd46b2f91e63891364ca4266715e861b0c747c96ba3a5232662b085eb145eb24a5a0b9c6b8f38da5624ef95d94156499d1e06e1)
(k 8 16 0x76aa6a3c4d0f25e4be7a2ed3114264892296a31b1e61863683c9c63c7e83012925e861692e11c477a861e26c99876d8676ef1374ee82c58992b26c70b1479c9c50556ef83879c9c67b8459b14386cec713693864ccd8af91f2959674980c744a9de1c4e15e98e5989b1f263a842ecc7302c97789f3b53633cb393d045e92b54c9f3b5de2a677b24a9b3d8e2f5f35113656cc6266054f3ec7f04faee56e10c94ed474993b51d0e4fbbc2f5264c93e9b8789527c9b50c70936a1b1cb313e26d2a4c94af98085dbbc95a8654543639765f8ab779144f9765f8a1638935e9c4a19de8783ca476a822f51f8191d0379c682a8af494a3ab926444a9467a862617b292ba77d1ca4aa32f87c944c8891a6824cca8d04e20717cd441853626ce3415c95919e9919e4fbb5421f27128493c054b0d))
(br 99
(k 8 14 0x10256c1d0d49448d8b3121a48ca17cb5c64a322859917a808f9355438119e605415e942611aa794d87f20f41117011a64da84fa21e80e045997a611027943c74699193e4a0c7498c8d8a35d51508f946592474f93248ea32ab181a08cfa8a7d7a3e53b15650ca492c8d7653ca132566184739932956c4c4da4a46546539294752a4648eb54bf29d3223683ca483c7491c957a405296491d14f87aeca750b84898ef26cd30e78dbec4194226cd34cc4c409f228dc30794913664b09c2a0984649c2798e92f39cfb1328e97b1340e4a3e51d1514db9e1ab9)
(br 105
(k 8 14 0xf90989f5571313e558ed2ad029b3023b502604e23ca1c8091910238c758a9523a26d1d32d565f88759a64389021644fbe48ca0e811030d1025b262252568689b40c3d76435035f843a9c87a1a81bb47693255c2c94b3d66a5206495374a46792b94e747094b4f103015d8870e694bb440a52cf0fe4063aab59a8487a2641cef10270be418ace3a505039290b12344cb3c3f024c6a2f923a87bbc87ace5229449a824d102a0d947cd461ab913e598bf2ce3a8ca02ad)
(br 81
(k 8 19 0x2f4658bd256bf33dc22cd43492a650d645d90729656a49f20d8bf3146a4ad07610c5958b317abb899f63160f41136314bb898cb81a1f310bf709de4accb4d8a5384cf282bb2cccb1de5049dafcb39589565e245257e59c6c95d5c648c92cd722f54b438586a992bb2cccb7d827d7acf1417c89b7794195aec8e9f295b2c50c99678e765ace262ec9b1724f8a3b85415eafe0f2909f958bf778e77d92b3be2613eef1c32b8793f21f49292b307789be487a7c79c0c362fc39b14b92846a33c81996a5418e78fc9440d7e2fc9906f5d8bba89c442e529ea057a102bd658544e2a5132d717ae10c28764913176e162c64a0a56315f23153e294c559c04308e63ea3a938309c536196599c42f4e3410f2814054a508612f5730d)
(br 75
(k 8 16 0x10eab2069f1254a481a86691e5c226c49c74c24a44a6869b40af4ae8a11f69e464f94768276b2442e628e89b94b54a1a567da3e18481226c53555623abd3154ee71024a942568a713261133475124cd041863a815e879a5f0d283252169ec75722571d46592d70a526cbd46c5d97b131730f948bb808bb142ef2f63a256b93145c94abd92845902a52a2b2ae430af61acf1434090e26d42434bd528d73cc79a52bb3154e18440932f9232954344dc0d56cb1415e90f13245ca5923b4993cc5e95a932ac9f6b8bd3b4569da6d17a7f23a6bc3d0e184f31f6e71e6ab4dacc318c23d86147503434b379886a6d9e0fa70d3c8594a708e18e97c56a3ad7498e11f53ebf)
(br 134
(k 6 11 0x9ba88aba09c438a24248b330a044d89b20c2c9f4419bc6bc94e2505122fc4940a9426cfa50c45a0d4a65a842959e545f2b9)
(br 140
(k 6 12 0x136f912353936e11165389b23aafa9dc21bc538d7389c240e068214ee1b0913a8af41f53e23d56c90e247427cfa379c451a085998859325c21965f9245fa1e7940a94385164754ead)
(k 8 15 0x4dae24ac9fc3cfb708cf50d248589f7d834af45eace92185f241c932cd1320ddf610493ed0242d43590c5256bdc092b3bcc34110e7092a2ad72092ed29d4b310ef2cc77a574f25652d7516284fa54c97cae82286bd538bd2a6a0aa36b4bc7797b430bd778ef50e5659c6df64ac7cd446797a2253ee113e5fbbc679e62956691a6e1e1374113650be4c2a9e53d9e26d7aef15fa7acc76cae2609b5ea05512266a8bd528ef5cd04a09f2a183ca483a261cf418194126ca77c9535754f18a94bec316a3419589b59c04708a4925514f84f9c44da041129b8594987a2787226a09c2124794f8815387d559a51f5e8f929cab1f2935c8a0a56a8a630b283032831325677c3d4a1df8720c67956d732d4325))))))))))))
(br 84
(br 150
(br 74
(k 8 17 0x14499282b11366bbe46b86be8589a892135f021269b35d277c88ca1f9520381589546a92624d6239d321136aadc2e9136a98e9302c9464250a0235489bb6827caaca099e5b9355dac458a1e80a655e21e63a029322680aac5dac465a02996b86a8bb6798eaf05f6a90f6290f6798e77282698fb505016798e9319e5992363b9c41d6e63a850e3152120235576629971b10e49a02c710639f562bce6ab4dc7435d562ac4396e19661559763a35ccb7c862c053244c67c748e9ae6d13767ccc6b9fc6ba3b0f589f4c4872809170a289c85aa51cb7465623cc63a8e9196f1d22e8ec653233cb729c65ccc65c5c5bd05f331)
(br 98
(k 8 14 0x799056d1ce79d653111e658c74adce13e8126c741094d1c68245e4227d217688f25c4792eab22e79a7d024cca31fc5fc3d623ec87d8463d049dc048bcc53223d2118e8dd0455bb46591eb111d478f34f8e74ba046799673a66267d0e21bdaa39d62404b1202ab478b143d2e47489d0444e82ed1e68eac51244d210e31d4c53eaf1e61f5592f431d56e72b2af898e79892128c798b17dc3c1fdf628e365f1076a8ab3e8f24c8d340a2c8b8bb9088f2ee1e5191763cee3a5646a97aa31ce7f93a1c58a366a8d51ce8d9f463d6626205215b4739e64c8c71767990681769f5599d9012367f28e4e39ccb46c6397644d01738b357845535977715e8091317a9a5989f909cc2a9aa639078da9cb096290c3e3a3cc79c743bb5473a069998a6c369592268dd05da26d7a14634ce3418e93b2cca0c852509a32c7502b9)
(br 146
(k 8 13 0x4ec44b54350711e9516a8995048abd132919946ba262c72253ea244cd72c68250444daa8121eb1c09542ac9598f4189891b1cb2a9f474be1e35459c6ca4966c78bb845d99e33cf96b8f32731748e2650446e8258a6cd711ba0abe7645c76c6d37938c748d1b28290c4c4dc5dc27d11244d0d21e559aa86e456215486e454234c91a6f0f1656a98f13709474bc95a2723a8857c5c8bc4c449630da0d643ee929c8f91422a9aaed1033dc0979909234bea244c3f94765236ed0bbbcaca395453da0ae47c8f917e5ba64799747c9327db2923a891746d6331)
(br 154
(br 50
(k 7 13 0x204b1102639325884549d361855e132f36b9f42f4c7898c74de3e47df253c8bad289141899f75190b848b94f526024654926701588a9bed1718e51d3c57a02452022069f791ae1f8bd264e7372cec244ca7de489da45ed86424cca318ebb102b4914899ae1848122833792f271227212ce831d0b7de68244d6247df21c48186889ac63359)
(br 106
(k 6 10 0x4844e4d7a0942226c235df36d2267c9792c61b5914f2c257bb44dec221e828929e4d95b53ce656d4f18e9bbbde440ac62629c9d98e3faaf612d263d049191653c860e18e8916189de489ac62f1d)
(br 26
(k 7 12 0x50c4c5ec9cd70c2509f21af014cdb479873c0467bb45d9e68119e99898ed2645fa6c76abe764345da8e4e3cc83bb443be4996b9f42ee268b86395613ec7a887f9ca83131571f809f23eca7936ed26f5190b84868a1385da436f21c6a359)
(br 42
(k 8 16 0x21c6998e932dc67be444a0444dda31d1224cfb80b844990e40a6eb12426d5f221c7b226b72adc218ee117e5daac89b3c8e92189add0254c4d9b480ccc67996a3589f435d1e3b50245ca7b489b2acaf1a6e135c589c26b9b6ae474b0b3c89b4c59b5e662dc58b2c9219eb32c2b7908e11366b97689257511f253dc301639743b51e4dc87209372c9011372123abc90131d0ea68e19b8f390d84a088f8092451c34fa35c51a1c8e98e3b63686a6c8ea4ce22ec639e7130c258c741f4a7809045d9c5023b4613c86b9848e91da09c3011e75150af43c96e404a15e847c0489285c231df2ad)
(k 8 13 0x4649916e9091ba09f2409331d1065f89b1488240d01448ed40542e120e7ca3359136a484950865a044da86c22fcc7a0887226af2369b908a12ccbf13657db48231c509ac6397f1b22f4718e5fa05c228471206b25d0b750a024845da85597691b484576028bb1c4058eb72fdc23848e95eab7c863c05326255d6d5615891719f1307a80b847096e5d9175f9971d20327409f445d0170901112639ae5fd8449943218eab2ad)))))
(br 170
(k 8 13 0x21c931da80ac4ca90344ddb5129e8ec844590e22ce2a10d77ca9a1863a3b5c2790ed2031d4d9014750e5c9012fdc2811da4863a43cd7588af1571d17a7150886a664c62ef91271d1e69caa2ed3c8f94753d11370c0463a9243dc238513b0bb47cac50235c43be4ed2c45f98ee14497416e35cb928d45da3b5332e5f22043799f018e91b40444cdd626d11b1e4897c8bcd863aad142408a9d84f94848a684acaa290921989c41463a13721709e4439335c93d70a04475366b9c2892e8810bb448fbbcc74d0c855a47445cb18e8615cd8440d73511178ec8458cc4dad5)
(br 178
(k 7 11 0x48e267d2473110fa791ba0b84878d38b9236b8c725698c6d3620572f910244eb245cb198c6435d133e89b35cafacc347c869a0489a1e99708996148116e87cc44c9df613093922e4ccc47da1e8bd8472465312265861e51a647da2e7d20562264a9bec5198ebcac34f80c74898af35c4dc5c91a37037c96d0ca40d642eae61ad5)
(br 144
(k 6 9 0x11721ed71af130556ba9e4f677812822ed0253cf2e122ea38a7be44ed7741bc8f9a888bcee7ab928e56e820e39da68815054905361c6913584afa9f41526f213f89aecb776c7489a7b31)
(k 8 14 0x44d4927e5d62e83a9341352a4e0489a6ea688143d84a08af21e2e2836926f6195984b4917508ef2764ee7f0731ea3c5d1ba091359d17b0de48ba2644d594084dea7a15653950877c4c4dc5d2bb089f984a991b639bc9fa2c43a36fb19e21d6f171df07a0a2434e2e16f139fa9232c5b95e6d4cca395ac443ea2505123c8bb21eb9408b918ea89c45ba24791765ca04ba2dc40923185736122647513ac843aed73412468dd44daed1565d8bb17a22d76d714621d76b919679abe1e1730f8d81bd765cc7c6bc8d1b8194f4ad318bbe435e82504410d7a08612097450956da3e53b2266bd0702227412f243a2ca7162a8a66b21471c6f341545730d))))))))
(br 156
(br 146
(br 152
(k 5 9 0x3e4c68651dee65f8711f5376554457a3a2fd4ac50cf4ee3645daa44c999f55646e6eb1)
(k 8 14 0x18af911abad04236eab118d22e9dac6e255d0da08a34846aa85f25506d57562a88b49b463dd68210e8d508b1142871aa53abc6aa6cab592263148717a711ae8d0aac691b468d546cdbb122645daa9b94f8ddc562154368aa6adc5424ec1b5aa2f58e8dc4cfb2aec693b63c5e831d2fa3b45b8aa8d2265f517baaf6823b6b223471322a131b217c8818bb3286a3890f0d14667aac7c9db1b23a6595f37589f4b78bf8da6e21b35a8840caa4771b5721a89a8c4df1a33eea7fa09174dc8da2e9b95481dd4799f28bd75623e5172f33522ebccee42a5151ac9131177693d8e97a7128521b888e9848d8c781bb4c5a0ae44859e136c69fc69c84595a66ad5c36b1e2e5cc4798e1bd36bd2765e89fab9dc4da42439669304db2935a8a86263cc2f48b232371715e2854f43a429bd1e1ee1))
(br 140
(k 7 11 0x5ec74589da197758ea5453562166b18eb147688d2c5ae5b62658446aeb412264bac63b3527a9a8ed2088ea2f713896510662575172f29e9db2158476d445d55db2cc4a218a552275d1ce8bdd68239d0d3b465c5d62a5)
(br 134
(k 8 14 0x1b90a28dd445c89a2e51a1b45544d041971d36ac457912566a2a1181208515cab23e5b95348b88dc08ed2357341564ab551aaba8c0942f92a8fa0f4a0b726d1966e642184b1b0943758ea54a08bdb1855438e21e6d75342aa1f5216327282d717a58c4eda6857d112a137a44cb332cdb418e8769548fd46b33511690979a7871769338b8cb2ac7ca2e76865c747e1c45373282769aca0a5c8bd1c6b985354d2c5ee6505173592e5068e25c68711557687126933809bc289128b267172a9591ab2111245eab4112f9d9ae35d464aeae3f94d99ac6baa5)
(br 142
(k 8 13 0x4dc9b942d526e638ef6aa549093e2367d58b148fa7aa52ca529496a98a14f90a959633cd5638cf142d5314a587bec6a8cb31eea31d8a778bf14ad332e3e3849531ad518e65cd41c962c5a491b3ec90b14d2a967a34c46eea95196d505f896ca2de7a58a948d996ac962c598c5c709a6134b72c42f68258a245e71a5e6427934263512a16a8932bccb07a384dad51c2638d52def224d13751962deeb654a9171aab6adcd35294153c5ed842f4a1b0941daa242697a54d4fbab4b792b6b0d949986da39418d92eb19a9411ce658e73bccb731f699937a0a24a0a629b236a9a8232d634f62c4c46cda1e85197a8f46c51aaeab2a94b23f41328678ed63dd45d9a663cd52a3cc9aaf53b16279abd1f62869d3cfb1575ed054b07)
(br 128
(k 7 10 0x22698d753d26e47953a6937a0d544395d5587d4f8a0db4899f57a2cb5d0e34d58b142bcc77093111763b86aa18b3113363b869a9515e6b9572ac8bb1f7a45d132ac2562ec7709210fb610faaeaac9197ac7b6cd4234527098dbe917b28e71fd574ce8224299aaca7cde9a117486c25d6a68f22e51a42ab9a94f3ec55c5e7aa5)
(br 144
(k 8 12 0x384a3af2d52f25044d2f512a509dee54a39cbdb88a5a0b148d98a21ea5aebb435ea6606626e444d754a1745ea3481a558d0ab79708d5296fa1c26ae3433ce745d4a891c2898fb52de42f626c5a0d54aa97a45d416a8384faa5113a0b571a20ea5448a5769311ce76a943294a5caf452b558b4d11a35c8d285aa629175d48ba37b92fab89346baf54b3d11a76881a545e8bf3c92b793b5c23e513206ed27689af45d97a2fcbdbc9dae13e8a79c37922626b14bcaf54b35)
(k 8 11 0x3b45d98e55c7c6b8a7aae3e2955393c1c578a7aee5635ca5918d797c3c708ab35666a78ef50e82314709ab3331b4153e9a2caa998f4115a25d573353e6a4d4e11aaa50c5ac9413e94b1f18b270fa99cc6bb131aa44c6597ea5ae8a0b84504c7899f4a59a90f44ca520731aac6c388fa4f54d6a89b4c47093355956aa1664193eaf262a0a6c63a1d8a23655d5455d352a23655d5499a26a1a3f5d0ab98cf54b17)))))))
(br 144
(br 146
(br 152
(k 4 5 0x29eab3135128e42cd552a6ac5)
(br 62
(k 6 10 0x6249d9af4114a63a042e5a95e96e13f8720cb755c2c537124ed13a08a51dad740bcc55973170da44f1a16f699a855a688dc4ebaf915d23652dd46d217a95e91b2e4bb236bf31ceee1)
(k 8 13 0x31444a1c769e64edf2af0c2628ba32a6c76b5c6a9477c8b71daaf35e8226cc71e6af35e9a18a871aa44de687abc7c8c76aa6c55b5f2a551aa5f8d75e8bb4986a9dc4498ebd2aa5598e93898bb17f0b3ee3642d2f8791b126c78bb8440d17a08c5226aba684da894d37b3d276c5112a09479ee045f98a24e82226aa32ea215081768af378b3459f64d2a8bb204c6a3c20d1235d02ab37a9dc6d371e855c2ca8a371343c3b8f9238f32f4f63e55e6f2269da2c8d997173eeba51d3b1179ddf48990b9d88335d1f6f1ae44d3b458bd32cde7dc6d37baa9411b4117e475fc328ee5fc5caeafa51c38955751b68261bc887d1d2f11b85d043097b4da896b43cc594dbea3624c8b236a7bf8ab2f4c30b13f179e91742d8ab9)))
(br 154
(br 80
(k 6 11 0x1132bc42d7ad70732f62646d362355e3b5af6d1774d85b97a8727ad718e6597a9b2bcaa1db136a8ed4052b1d1564759644d6e5d88ec058e7d)
(br 94
(k 8 13 0x44c478e7194714dc0485a82d709b9d8389545db162621c9b939af6d1764d97e27c81a2eb8dd45d9b4558f5122ec9b354459f6651550227cf2e10bb708f36b879b5c5797e35d2e468d4c5108cb176af26c89bcc5b95717809f4506ea4dc72103793093754cc714e4da060213653217711375b2acd79e8a9bec46e7b4129e9e9532a6b7dd683792f2a7a7b7109b28902b8d846967b69328b0a0e9bde4bacf5aa48d8b1d19644d1da09619983f23b1b0a2a09c2651ae8e8971afb30988e23cf6811e5165851346e2e5846ba025e63b752275d3e92f1cf0134a2aeeb1d0e647a7df6a5)
(br 206
(k 7 12 0x57a346bbb4b0873bec6aa4d0e41dae55d3b4d901226809b5a52829bdd55f1d2264691335d1d558c71aebf4f8e75b9f4154c2404957c9411134ad742add5da49c30c4c2ac051b6d055409aa26e0229e8d356a33126e5d95553e2640e0e54df646e2ee1)
(k 8 14 0xcb18e870414491d38abc6397e40b844697e475967d202b6913234fa9887d70d74204d4902e13295a5b51d4685ba0463b84fb7508d578ab6b89eb5c46abe62156cb18a2aa1c80b5c388d52aaea33cdaaf8e91d35c6595f331ae32d5f41176628cf44a2c578776288f5997f1715367a16fb5289f47465a942a8bf40a820f4bf7caacfa3ec81a9e47e26bb22eb30aa53cfac72fdc24d15e798ab6b8cf2360221cc517f3b22663b9c5d9ce9da4c4a936cb27a46cda5553dd2832a347117989a0295baabe3a4746b9762ee6f4f18b410a24767a628c580a2c47c9a4ce7a33e025d58b1729e54d8767a165bbed4a29ec2dd55d2bb55117504ca2dd5a31d2a39d0347c8bcec722ecc7128fb26de429ebb818a7b1e2f3d236ed708c72dc8195e39c5db84724649b791ae63bb44193e8eb147396ea6c04fbb9))))
(br 74
(br 80
(k 4 6 0x550aa1dd75308d71b5da556031d)
(br 164
(k 6 8 0xcf3541af952a8d73ebb4739da1afbd1e8bb19e6119e6abb5013698531443b571b1d15e5b90745d8ee1)
(br 206
(k 7 14 0x15e6118a2bd715855115e1cd372aed3126549b169f25351b6d137c483d5d5f226f0fb893b8094f51cb5b1455a2501aa88d1366abb4c50aa65d793b467a36ea2ecb7369842dcc56a9da71a09734058da6c7435c2ec74f95596e5351a7d32aba933545ab3122e34d66156d55b8bac7489a1f5d20689d3444d558ee1)
(k 8 14 0x8d3e48eb8470aab311f4528513876a891aaaad447cde4a6976ed40476a1a18b418ea62234fa07ac770e342243167693944769c54a2fad5988fa226c770d7476a3a4748d30aed3569a57595c48b69848993f8b861a7d54bab1b4d7c845d4762d541c5db5d0e280d36e22ea2dcba46c747c91a5d467a363a89055ba8d538bb4aa8a58e9aac5a091b276b71a6b3266bc9852075532b5d449dac770e04ca92fde8b73693b4ceea1751c85ddd69f79226ed3168263436a036186828bb435471768e762a947d2f276b86ba1f71d384899a11b63a3557970984529bd8eb146b9338ec06aa11335f2aed2343b87738899c4ca7ced8a48e02a514a7d0c78092362c769bb9))))
(br 98
(br 142
(k 7 13 0x6f146d5294bd11e39d0e711475e9f42acee6590119d7a8115657996890ee328d52e4e24495551cc0cf5310e740d245294e832aef4a985caf4af32ce79ba7e53d330226a8969a294819e86ae06621f473a0693a52625ae9aa394f2273329ea3d8452cf44df6b415e9134cd5e0caa52c36b0aa3ea0485d1d960846a9012aa06938d)
(k 8 14 0xbb27d2b28f3312b73cdc9b9734f081405362bce705540a6f0226cfa44d2b08e97c3c41c5d4a51d0f5ccec6a92b769474de83271716a9534ecd55c54b31137b591727d4a586e22e68253c4d95f3b49ddb6d133988aba794f4dd7a53d2b49c40cc5aa2f49f2bc6ac9c89a574fa0d548590b45e4e0ce87b02b6a6c8babc459f68b8ed8790f35571507022ec9f5ea9485a2eb99d94798cf4206761db3b95913aaa024ad4f11252ced31128c0d0473ccc528a5b08a5a99415cc9c5da4e4ad734f0e752cc71a172529c46a972811da7d1aa49d3b528e75c9413b4fbb929e5da4e19e76bd13b528655e8716a889a77735055540e043ed26ea4cd2b53c559011070239c813e92f42c89c5d4b3b302b0aa7272268bae440cc6bb4d))
(br 82
(br 94
(k 8 13 0x29eb0d341e69a3867a550712fdda25ebb20e85cac32e2685b5d1263c76ceea242cfb45e7b5d1124ee9e4ad01999a18b88f1c4817686ba774d1db0db09a116199d36a253d3723615c8e27cf33d95e8bceeba35d0136b1d0f94489443e775d9ee94a0885a2cfb45e7a07fb1237418e8510cf6f584378f6ab17680a3a7327b3722e8e8f3768d745c6d124f45dbb48ea82fb13f173895d2565dbb455aba42e7a0fe3a8b23b174095d2b647870c4d565cd34b686ba06c31d3edd4708821963f26e6b46c87d751650d138b91d46df62bc7b3ec8ec5ce2474449368b0d6fb23b17408894f4f355)
(br 220
(k 7 11 0x2e4651f4a787da0a1a5d6ba2fc71aa97522639f234d1cf55c69349d97e2be8e1028fd7682576c22fc8fa068117e7931a7da6bb48195e47447b5d0fa78d72be6642d0323465a04859e5161270b17657c3c59c0dda43c9f0cb34f4a24ccbbac762e216cb7dcf445eaa2eb1d9e88bade9b01)
(k 8 14 0x19542c70d051d2bb0d20632d162ddf68bd5486a822dccb458e734ccb3ea2f4d0bb9d8aedd682206c240cb710281aecb3112afa6bb4819b385a9e0ee49c2d1635d03998af32df621ed527c659022a775a0c762e206bf0ee38aecb32bddb3d13d267558e933a6c042287123432a2c1c9f6a2126e115e5dbe44799622d1755ac34d2830d0d745a2e7dd546595f1d448bf15d5fa243b9035f9667117e7d768553ec5bc5e02575172dca0aec1cd5ecf024afd123e93b504e2ed29b01c08541dd766595e5f8d30d541aec819cebf226cb19e65abe823e46bae473a3abf112af998ab47d032bc43aec49acdda33c81ae43bacc679cecb458d306f55b2c69acc8ea7620c8a32cab37afe2e2bcbb34c67a82cb7d8bb10339e9a86a3abf282a6b2cfa4d)))
(br 170
(k 8 14 0xcf28f130cf498cb559ce31d6e21c4cd9eaf4681c8c379133b8c04d0a8e42ee33d5e887266d71015ea6d031d15e4d867abc5e91a6115e5c9be664fc9b27aaf15ab98b8d70928d2b44097516f916e44902405f245c65abcb94691d1038d404a79ae93cf57b4d1026b9f233cab468930be5ca048d09b205af795446b95e4d22f3d5ed041686f51f1a31ef231ea240c499e8499745f98ebd3c8bd22c5e8ee1cde4caaf24d1ce818935ecf5022fc2eb1d12e134a29c795e92722f1d4c4da3851a5348d568811c4c090446b871a4cd4125ea0d3c48d7a42d1717b414ccda2dca7ccf4a2f541bac742e8720f49a469174ccf2e1bc881d3d2718e3cb84a3cc6a2504ad0bd408b946dd446a635d24e2051770e367ad5)
(k 8 16 0x45c4190b6b88370e5444e822be665073ac2e0417713a0a5e4ae8e8bae4a9cc42f5377093b5f572385331cde423702ed2763860e386175118e5e6c23b692a093b507025757d276a8d05730d29e4bcda4deea1974fc68bb205da16e550aa39dd4ce9b4478da1546dbce8453c9b8d16eed18d154e2174554089b2e4498e2af36c341c71a2ac6d126579bc5e9028b29ef30728e4da9f17a08a742d171021ce94268d38be345da168bbb69298c74389724091d14681328b95e8935688329d1a0f39d47499ac240e939519e154e240d071a2dc711af95768c712795e5485ae531a8d34958816b89dabc76a46d721727c08a3b1c8b9e485a2e81708e10d745a670329e6b8d72354f0b15f4ee9f0f1a7175c98d09a5ea04710aaa12825d94f0718d53953a7c3c4d997178e9172344cee22bd1a2e49b40e06633d)))))))
(br 168
(br 146
(k 8 15 0x1233028195485a94435627d0aa8690d5290f42cfb772164350fc390d4190d8fd6451e1a154a5564c6d049b95986cd4bba1b474bd1f6bd3ca097a564afa398da68cb2f465a3c65aac5ec6de655ccb1968f25699aae1633cc791c4c59571506c651ca1bcc67c8c95c2e262f53d57c9bd9495a0741216a4d1ca4cbe9e4bc6aa1f2b217032170dacae48696e6a94d4d5e62fc3e972bd1734916252b2c5ea86162e65f271de2ed262eccf5095d23d7a5bcd507746ae69248c9f90b4be56b90bb91b1c97a8f378790f4cc9abee3617aab16f9fae49ac6c51d6ba0a6ac789b84918b9136cb859358d9358991f17658c2e0731)
(br 140
(k 7 12 0x26693a275d1332f45795389dc465ea6bb950993b4e258a9e26f4d8994d98e94b89da2264da69274c67b7521a989133e50dac95d3e81e44ba5133389624be9e1f533899534be635d2ba76dd54b6515e2f49bb9e269882962698d76ca565274c69a9eb1439c575cf2b48e26576625364e95)
(k 8 13 0x2565692346eaa9eccc978c589a175d21f4f24e23cc78fa364ae1647d1b23ec7899310a355c4c8fc1c91c2c70c6c7a44d2346eaa31d5b35113aa933a68518e799c4c539328389989c8c23cc7708a7988ab52c7e6a29f1f37a369f431dc2551338fa9483a3e8dd744a863c4e474d2468dd568249c70d5491a36a59ec041454a266f38f83b54b1315d52cec87d66563b451b564e3b50b29e1aa6d1aa6ba8c769aec79da671b1ae73c7cae8a5b2852d3daa146a50c2b9aacae8235c2a9415e943bd23ea786f144aaa5282a78f38f8a393d666a5951f1aa9ac9e930d)))
(br 174
(br 146
(k 8 13 0x2f5375244997b172b2c690f62bcc6b95909a62cecee44e3e1aa5549be46c7524ed2f25f91266b4be51952885aacd52ae28d0f3ec3489a6e43e1a435134df53b1ac93b45c8da6e46ed2f925650e1a9bd646aa2f49c0ac48d90f409134ed6227689ac485a2e81c090b44c89ccd0fac93d5cdc42291a224aa112f93e9655c84d4d4894f6b2a10ee5cca58993f8b93b8d9134cee261c932ae99adf130c797c3c8798f17ac94b2ac63c5c97c3ca3a771ba4b849a9f235d3246d4a44d0b468cb2bcfa42d17c690b27e8bb545daad371768bc6d621e6cb2bd8b31)
(br 140
(k 7 11 0x4aca0865a7a8123eb120e85d054a14ab15849fd066ad71418d8bd9f8c746c5ed86662973518b591cf41959594d4b8ac4998d7aba7f419bc4cbaa8245c898fe51a6741629174ac9c504b0c5c3b9f4abcd495588cf2369b22eaf1964cc4a54d62a51138dcd489a6a3cd4a43d1a3cd6295b289b2a6a59e90f44caba1e99a942046d4d88152b2c6592b55d4a770bb52c7c52abd8b31)
(k 8 13 0x62d611aa9dc9c58ac22be829b8bba1a0f1b18ea0c7c659a65ecb0ccc5c9ab577993e569650fa594ca354ef731ab6115e49a6c9aab6262366ad944d9174bcdec527697d548da7eac91746e76136cb27e9ea665ea587843d4a46d3689b2c8da4e17312f23845ec1e4e2af61226c72ae2e8f93346c9d9ae2273546f2a49f7a7d18eaa9339ab844ce6a46d8b6da091b1362369b40b148b96e951f29daa65f6835513735989171618bcd67b0124e1da9792fca9ab595881273358a944cc7d58a56c24ad33808cb47cb294b3325737256aa9554cd2b4d91b5791f4cd4b3b21631ccb8d8cb9589518e5db563ed72663691a1b6aa256ed2ae99d954ab9a087695958b541f562950aa93d56930d)))
(br 146
(br 152
(k 6 11 0x564d519e7996f7526a5f5358da6e42c5f99f1b10238b55372a8cb36879c6c81cdeeab122e45eca42cc7a0e348799e4d49ac0e16c5)
(br 160
(k 8 13 0x6509b32c7420d645e8cab91da7c9f42097aa510633d5e8f94244d1d10649ab90d1af035187cc4d1d6383547ca12266bd5c86a36a30898e9dac7de954578cec4eb223686b0e41a6c4997a8723689abe3a2371d2bd133e8bf2845fe157d1037931485cf5726d27e42e9647d0b6b8a1d5c81a174b26f3fa790345e4e69cb9206a58cbabc3444b1e278d2968b8abc2d722b3176399529eabc746ba3a3e546a51e695ae63646e6f75)
(k 8 13 0x1132e4295971d04d476ca40dda44a7a3b74a3b5374f71a3d0ed9d91da49179e97b45c8b917b7a6f8d27a6be969a3153dac9545e8c72f50e42ca59d98d43dae1549fe35758991759485b1481cf5722665289b896cb8d36a44f1a892369d93b5ccf48ea16c538dc4aba1e4ed032274b21689ccc89cfcab9476f2077d5586d12ec697144cdb1d196a523a4ad17a692b9a8d7a4955aa4cc93a8655eab3521693d2436aaa99cee3624f0b43c6595e4ed4a35276aa90f4eee2c0e1d1f9bac46a9f23e5a51f47a4f4aa4771a2349dab34f5948ee34aca248790f45d733db887d56722a1)))
(br 140
(k 6 10 0xedceac4195636523a2665540b14a9a6e2cb1d0b1d2aeaa5b88c5206c34d0a9ccca76b91b8990b10258c4c8eaced7b896d47499a7f13b0cd48b91d1c6e33d2664a917b291362a6a42e7b31)
(br 134
(k 7 11 0x4ccd510e9526781133979a522d4a4cd2b0128e51e67615644deaad2933554aa895998392069fa55d60220501227a5b0d34c493232c73c9d132af1d295024745549d4335127585023554224f5580d24bc9122352a528712da76c7467c4e6a32ad5227351da3dde9331958e94b4ce56d52566ae145c93389d971a31ccaa543093357933899335cb54db41)
(br 128
(k 7 14 0x13f0c7c2a54b5a8e17a5540b149ba36ba96b51c9254cc729337409274dd2fb084da058a26624954639b473dd52a267170de8ba054b5516b29e6e4dd172774f9f92ba5953316674d18e5b91bca947628a9e1495dd54a4ccc559499dd69b4123651cb74a98a4cd4a54d172a6a52deb729f47aacc4ba8f94fcb8e0423e2ee14c6aa4ad1b2668dc5d4b3d)
(br 152
(k 7 12 0x3ecb722ecb0da4683d1b5ab552369fcd432cda46c499572a24cb7aaa6a4fc65c5eea9533a22cfbd290bba91722c1a23775a083d5d4faa522e3ce669a9173ed4a565351cea526a32ef47a4cd1b3929527ea5bad949fa1e45cb122f7527f65529175952b8d29e61ce727ecb85a26c51de5ccd2967338b93524df64d4932369fb2e173d)
(br 154
(k 8 13 0xcf1619e8b3adbb42ad76639ac51e245ed54598d3aa88dccc65b4c7d996b39e95b2673d16f50963552c659d865646c499bc6597e6395479af6928fc5c439ae26ce24ed2b293a125771588955c5424f53707d36d26826f49e9b57526e9dc6c4fa2eb7d5d33b0c2c2b6928f8f39d88324e3642e9642c49beca75aca3a3741ab9419fc1ca394173aca55676658b5ea4b5d556da594b51d619993b32e7f132aa8f881c9c5fc6c63c7e0e176ed18e9916239ec235cad50cccde96d586ea134db4189899cee16f9)
(br 82
(k 7 10 0x13f2649b96589cccfb175aac5c43d554f47a4f4d2c5caa54c73c4c65c5ee2112555d48baeb3d536c2811334bea66a9a59b9371969bcec95abc95a4eaa4ad3f10317a6ac45e92b4de164cd3f898ab4cd1b17565b562f41)
(br 74
(k 7 13 0x99e84f91c4a399649ac463b847ca84589421c4a13847bbd10e388cb24c57cdd62509b424f6232ee23b5422dcc77094749ec37516e628b71a6c770895e345d996552365d9b5620e543491de3851232d622c4cbca865926b13871a27685b8571bad3459af258927c683d4cc5d99d4fe268b9b5aa31cb110b684c24489351d626dca93f46c9fc2c47d8f0712795c5eea6358b41)
(br 98
(k 6 10 0x9b21c4da278d21e43caa2f4993ecaba1f4f2d73338dc49fa1644c89aa9a544e9a0fb0b43e92b110b4094921e812c77a61495ac71b612666390b4ff1b41)
(k 8 13 0x1532364ae7f0719e63a569fc4c95a8f171465cc9fe14858818bf54aa59d2b0e3177144ca8385c691b4ad3f10f17bacf4d0a826750230b2b58d647092b388f232d0245d2b0aaa0ac2bce571a4fd0b2db1345eea22eb15b444963a9d2d3434cda41e362845b99681196b18b865ac41546d5d9965ba04a185d2489a3e0f58da4849c2e7a2dd3d3890f6f58d2664f6e3754093345c4cd2455a6f5958d944696218e35e6653a844993d4691744b845e893468fb36ac45a17bb117ba111aa11da44b84920b11857a9b18e870ed87a26d7117639534dd7ae1408639e430cf4b10c28910244ef43cab442d023caf4408d74dd626db09792c45892bd087112e9440a2e1355b7509b256a4e845ba177158810e845e57a81256b1b09b5ab55)))))))))))))))
(br 60
(br 150
(br 75
(k 8 14 0x1512dc5ba4ae111d5b8aa177134766a928bb62c84206b3708b321e3a194b389a043a88793e5155e53b84a29c2928a73ac857a18c7562a245786126b130fb1d35e42408cb35d9226d8a16eaf6aa543cdae49c3ab857626c8710f135b8951555e384d759a8428cca3aa4a2bdaa3848762a649aa322cea233e0233cb75087dd3cd71e68bc4c7d8fb5b8f34dc76422de62ad1da2cd079490f206ed253172072faa8bb0dafb6a8ed17689ca440b5489d94ca17ae123a81628bd4be4ab9)
(br 87
(k 8 13 0xc51c497a4a19516439844a4c3611465d8f39a89f92c844045b9f66a1264f9168a4849f29c5da3a38529a29947cc957a3858a8917639cb73085b986c2464b7253552268ecd6422f58a13345cc3611135b94fa28f38ec85aa950711e641a28fa1e661b0901648bd1b5aa990aa2645e864cd63a8cd84c22f4b71948ea543fb54898c9b6a8a8ecd6422546493335808a3c7662ad1c276a5e3b4e1a295122699a2f216a9651a46aa8b29328a326d8a4864ab90de19ef9384eda287c9c24cb3ccb9a9331965d146ad6a8d5928691aa5dadc5da7d2aa1)
(br 81
(k 7 11 0x8b3146aa54378771ce2ce3a8711e459033ab8502243130b790c7447b84fabd22610f515e9aa26c7d206e162a6444d7a2045ea4c3eb3d76474d50e643c4d6e2dccf59a844750e6b936ad0fba389f1434948525918e71aaed9d82bd1477a1ad522675196523145b97653e731341e3ab9)
(k 8 14 0x48d131f6b311d7d99644c89a2f235987da6c4c942b332f027317226cd57d9963856613713252fb32c4c9c2b32789b3ecb339d7427cb90e65ca6e262269b22eb97d91d3845c93c898a18b9cd6665d2c5c8b9173134d91d2e5f66591d1c2a159ce45e8992cdc2898d54d8e113eed5cc0c909139288f5389da9d021f4871ae3aa9c3eb24c54483ed3e7d08ebb5aa9b35d2a11e33cd54090339d0e102ed49a6c408ed3aa4a9f1cea75c88b1ae1bcfb19e769b5362f4fa3e48194ee12ad14708639f626204c732d37351c29a8fbb29d433e2633dae951c3255088726c4da2c475364850efb29d5abb))))
(br 156
(br 75
(br 80
(k 6 10 0x11707d2a92af91175cb545c9171f626bd061899d45ea2e405459a8d33cc4a916cf94a94809aa2e4bb2f4b3948d792b84a294a2dda66b90744d7a3edab1d)
(br 128
(k 5 9 0x2bc9a96e4ab143b8fa45879a2e662be2e354af7d87353a9427d9ead)
(k 8 17 0x1a5293eaf43e89b6a99295136ad2e294ae4739964a5791f486bb74a694ed1e8c525262c9c67b5c7cc4eba44d3d1cec5206eda2a9425276abcd7113134757a2358a23495649373548b94f7917a7d494939ae3ee8aed5291d45c6aca4a3a3ac55c8844698a15426a357226a8b0ee12729459f653d752516e7d528cf3555a410d25c8d512a9aaf489ae4aa2e4951e8bd18ab92536dae8c9065adcfa44af467ab495a28b7252b92528cab46796e95b09131ae7f1f25ca8c89a9f0fa89844f94668483cf4c522e62c746aca45e927255c88b3eca71f4ed1363ebe489a2f292069ba8b192262fe2f255285fa94c91ce81b148da0689af51a44d031a71f19eaf4ab84929da39cb7628552559224ce70ee4d9bc4f8bb4a9f44f8eefb529c415f1b6292a45d255c8a31db452423162f1b2433718ab9529175555b31)))
(br 105
(k 7 16 0xc52429885396e76354aea7c8b8f95138454e8a20c7e3583144eba1be8f21207315d886a2e932633b22e9f11790a63035f93b40d8a2dd66a509324ab7539031a54a3849321ad54d890b5546b906aa4c75295723ec4fbcce15d8732263ab1c8b8fa52a5489a569f5b852b3c8bb848ba26b759a841d58e4851d6a9175b890a95daad)
(br 81
(br 80
(k 5 7 0x1f4b70f65c9135bb544992ae11c25da26267452f3354963abd2664d94e7d85eb564a75)
(k 8 17 0x11332cbb2268f9294755eb71ae578658e8e14a8713851ac91aa1c2798ed98d74989b51a11aaf44b1437845b5427e26c72cdc233cf32271d578c09551d12a9994e44e4ae1468f944c474c36110f3ce2644e3b2111e4a85dc4daa39e6a1771392b84fabd12a2549b9992919e6593ba784199859ca6bb21236e1197014c51638490be438913708cb2f643290d55b97a8b0b76aa3a73d3c9497e3e56e5ecccfa2ecb7256c50f99dd445d8cb2ee1a8c8bf32e072138531769512fc76a6b21252e14c64a324cb7da9453a661f5e65168e3167655476dc61a44c89a4686d1c1d6e227dc33b92877913a99139fb845ea8b211c3614c63a3bca51e75518f2514b073ec38c34779c2648ea528e713eb72cd7b1394ae49485dcec37b3c9f908cf39cc24666233e02ad))
(br 93
(k 8 18 0x90a4c47a9c3292192a7c1955e4754e22ca727d9262a247c97a53cfb3b52590886929a79f626dda6ac844be9e539f6485db8d128ed1c249203691f25997b0f2a8e11253892b70a630f1123e5da35e524ed291f6eddc893ca4d2315295ec86ba3b50d136449b9628d54a49e96e62ee4459a48249c692f4a240c7d494fb38c844a525878f981a32e10c5909294d69e4354e7dc047691b7ccc68aa514a5b88e9e70f4de9e1ab29ae86bd4463481d754b214c5da1aab73b46aa6c2de9e546baa527cfa3ccb727d4e193217da547094a22daa5169a13e4dc3d0728b13948b33bd0744e3a4a61a1369329470a7e4ab90c24a86aa6c6aade42988b729602ad0f9474e1a294a4866a1c28ec3d0d40c6792626d4a44e6b5d17a49d4a33e6b4f4596538470a2ca29299ad3cfa2951d5389aa943e9cf1d28ae17d8e132cd71ae52af64aa1)
(br 87
(k 8 14 0x27c9519241d9e29e8f5b8c923dce8b0cf529424aa0c6a9174357a45d729309f4494a509ec31572155423547b18a80a345ca4e369b0e617af3192e73bcbf458a522e9f21d06232bd254a5242b94989f2e5370308f4589f418a53d8e720e0622c6b9e6bd0fa46b246aa94a18d577aa2b9498f92b4b913e2de021f47f50b5425602c54dc4c9a8ad73895285e62844a94a934bc46b9e6655446b1464cd44857a9511d8d8cf94a1aa58b89339c948bd8dbcd4e22eb9284a592acc768226434524246cd4a56488ba951d40525629174d49ac044a94224cb352ca45989352a6b1d67bec6a992325121455bb552a082928c51da9eee4419a6ba2532744f1a3ccf94be8b210694d4aa43c7a3e68b0122e3e9c48b9f3315283eadc4db5441a7a44a9542cb)
(k 7 12 0xbd24a1d5729f172538e150907030ea39d1d24b295c94e2b49dae6060fa30a842364aa6a525963ab90618bab6269b06aa6d4228494a3a9b56929284989318ea6d7253bec3a94e44c9b50b2c819924954529d724a8d75685bb8470c7542b3))))))
(br 75
(br 162
(k 8 16 0x9b35c67a8c40d4a57b2c50a4c4a972d31f257d4d859012266a49d2b9492b20f19434b9942a49cf0b19673c4c85a27032b71bb58bd38450a4c898a585adccf226e7a7a2c5b8c52f389216659a57a7c99215ea5256bd202c99492942c349f22dd9242d1394dad1616f4d0da8717264ca444d7644d962dcbb4990b51af69e7d0816596e32d8a40d7e0c55e32c81226528c224c627d5e85e96ea5508bd448bd42d0356bb4858e12dd8a42d96294b9678e121687adc8795a5516ec51ce3ea5485a3a32cde24d16314faa55ebec4a8cb528b90e62fd025ca95e63cc798c6a5978b9192e11c279a95ce2f4b949a9c5c93e2f50f628e12e427af6be19657aa262a945298abd2e69a172bd0fa62a965e14a8114695893898938daf68f25)
(br 174
(k 8 15 0x8d1aa94e043ed7a509a4aadb4469f45e88162a1c5095a9b28e2ec9b3793d3b529459f64a4fa4a54ea50d594ae4508bd3150e4d52f51c5fab4c94ad4a1cf032cc64a0287b2c73cac8bbed5e2071739d734f07f5e95a24cd5aa8bd29d2a24d332168b17a7d216a75294d92b5c7c8aadb47d2966a24b8139e8e2f4cf39e6651cf328eed9bc4c2bd925c95a1f285b147ca6b3d16e40a369bbb54b3111b4dcb9225765985fa95261e6b3216998938dafc4ab5c40aed7a35467a347da9495578c919295116a5355cee1)
(br 54
(k 6 10 0x3e84f9f4cabd2b4082c91ae57af4aa2f4eb5516e950e19a8bd9e8afaab144a94faaa1a25485af63ad51131f57a508c54f57325)
(br 42
(k 8 13 0xb32dd850bd2e69a2063a9eb1493a628e931475f6204b9102ed17b0d15f1d378e14a494d3470bb45bc74a6c3516535293b51d4354ea521e45e4e3b5ae295c242c85c9cd73869a2961a2dcad0fabd8eb546497a7c9c22e4e12f493299134049313649d3cde54cf92171d227291962dd0385d3c678bd8e9c36b458812e51b192568f35e94c6494244d7aa48e181a2c679966f8b8cb1175baf5f624ca51aebd216818bd49b854f5507d1dc95648bf29c5b97e6952903568cb5085bc4c79abce11f673c757b35236385722e54325)
(k 8 16 0x27aa6a9453d498ea9a3867ac506f998a51c31d459798b9dad5095949c2354523546ab86f3550b970c9476a3a4758a3cd1d9a8c5aa93535d1d3846297a7329e8e95c658d9254d51d9b8952f41f4cb2b8cf2fe36a59486c4ed94a95554961a1ae8eaf4ad284c9478469a44d64e6ba9456c74e16a85ea945bb1445a2ed5217255ce945e54a4758a17b7921a7d3b5aa25470de6aa2e51f2864a4d51d0bd8ed847687d6ba3a70b542073d708bd8eae4286aa2966b2912b0dde89b32c7da2676aec3857a739968b23ea4996d3117c087d3b6a30317a4a9aa354c5149352931dbc8e19283da95da3ee4c5c895509550a5253b57a1a4a5658a52e5ce2b1423e8ed1f54a5c91f2545c9aae7708945e8a6197333794e39df63e8bd929311f5daa3172254522e6f22e64a2f5da3e9ff4a3d)))))
(br 87
(br 93
(k 8 16 0x135474a723a738de538fb4f19e70bec4a95aed1732527a39c499bc899f69e5391d7d913768a592e343e4c53b441ca5164f4ed18b81439263146a9f57a3e4c91c292af47cb15121957222d422955a2f49a919769f653a94879134ddda7d94e692524f8d5739e67d0ad76cc52b5d14a949379a92b4ec73c0ed639e9e2256b1134f378c52272917af317ee72523cd2945dac979cf4f3e8bd32486b9d4e2f464927291cf351ce5b8ef49c75f622c8311ebd2b4a17683b98a9ea944fa24b92864b4511e38849a3cc54497256942144949a49f24d2a6d)
(br 147
(k 6 11 0xbf26c23d7a5c96e15545c1d1967bcc7384fb3cb739d4617a8b798ad27d37130e7648a35ebec92a2e33cf3459f653acc1dc9da2e8b529174a834a9542cb)
(br 129
(k 7 13 0x44d351db3112a9a8d752cec5cb84569ae26ae789a6249535192e73ec76cde76555c24f5554944dd9335de873b249da6ad52628ba4af9192ed2aae1d29544d5929595a32441992c71aa4ad4abf192ef9d89f18ae73b6264edae18aed192a5988bd35c44b24b970d744692a569423ccd75e8c9385726d17e2f5e6575257c8b9315ce22d3b708c92b5db45)
(br 57
(k 8 12 0x474678c965a952513665b549e8a12b53d6a93d1e659d354a928f338517aa9544f5558ba3a50d313bce1a6e343b4f99d9572dc4dd3e5226cf32cccb3ee9a3be3b4519e315f659901325962f4ad798cb40480bec9da6b1324a8bbcc499176589339e2633d257d837a2de7a52a8e116e70a946aa1a9525ec529e70d5525c68f349489b2c89bee8b6f19e2f4cf35de61bc73bcc4f98a9b1725ea4e26202e707152b3df6062a5254a165845a9473cd5675d)
(k 8 13 0x3ec6aa4cf31967d84dbccfbb18b326c79a4e362cc9324a8bbcd1624c4994b132cc8ba4af3d28cb24c89bcf1a550f649966659b4799967dd146789333e2626c5729c67a4de61e68b598cf26aa2b24e115aed7d8c93cd975d11aaa9aa5349e95ad5494649f3552a873c4cf328e2cdf273d3c5ea9c5ec940bac9948cf2f63afb0ca5e95a50bb68a26c92beccb2cc92bcc599f632c64beec620c73c4c9aa4af3458a7c4cfb5195532c64c4cb322e76a4af329e899f6929daa3d2954a78ed799967dd16de31428d8a890932dc34b2daa951136aae476a843556e33d1aad117798937d917598a335cad89af6ba61)))))
(br 93
(br 146
(k 7 14 0x538a744889a7cfabd2a22aa0dc685fc0c9dc6c73cdd0dae8c510376d35472173b04b2796e4ed06bc95f51e7a62ee451d2f2796e8faf427c8b20dda57e7a69a2a94859262049f6a8c5a68c51d54ab90bd528a57ca6aa1)
(br 125
(k 7 11 0x254474fa12a9f89af489936a12b49499262893aaae43b69a23b291ce70c6cb927a76e344a4d49ede48e9464f77a453b4659f47a42d294748596e33ccba9a3fb919e692521f8d6569438d86540af48e8cf2f4cb47e52a1a2840a630b237351c243ddb2f1135e9968fca6baa5)
(br 83
(k 7 14 0x64ae470af45e9d4438e75cb145ecd4c69729da3a1eccb17465a0650f349ea024527a62e545e9f68a474b72f4e7386f26948d89485e345e90e5ba5e73d169e0bf2a70b43e8a814dd290cba2c6d0d768ed1371b2e4a2a5257e370b18b1912f4a6364f53b409730f2170d41ebaa5081af8e71dd8a2f60e8e89f3e9362f5ae95)
(br 62
(k 7 11 0xb91de35a946aa6ca109b6a8e15c89542d7a39cd55445e9cec50e68930245895188d24ad7b29528bd50d744f8a68941c97a22cd345528d750bb40c6bd438bd32d2642cb739d163b495315361aa73a94b9216709478eaf546295434f)
(k 8 16 0x731963ba1c5f8d533cee93102a308120903afa3a1cd8a205729b09b6aab433d4a9aa8441cbe31507938778e87740e762b50e2851d49ca1a1b3b4d8d55c893232a2a95c227cad136a11f24ecd51070b9e8b76283b1cd1247c49a3f3b20f3d4d53794a96ba23a2048a4f4e7126f20efa51290b39f1a39c93a28f92dc49ca6baa50e7528a549acc5eab45286f679cea1a7a2c21662a6d2a5353121ab496d98a7ac6894439a5a690b9e8778e8f44d97e26d812f43d9a44d907161c49dafc87a6e45a54ae286d54dc65c6ebe2760d17e87a361b22d064ec45d4d1b4dd8b5d0cb279a346c8b4196e32d3b24c49c3c5f906afc0d0dc08713157a22c3ba0cd345528a52266913677524bd0a543c0d5a0da9b126954d42778b26f5f20eba346830f68b24e8a46d039ea9542ed)))))
(br 99
(k 8 14 0x70a54285f3554944d9722518a569424a8f45e9425694e285674518a568a7508fb2cc9b17aad1c2a716ea12a8bd17aad17a9517a5ba847a292c535465d5525c6889b54679c355494aa996251aa53a4a3d113949378e8a13ee463ed0d9dd17027323a2e6267d8e144cfb3988b2cccb12afb1e8b3278fb173132267d9cc6593c599557d8d7658942b626658f74a44ca1bec4d9964fc6845c4cb332c5c936fba2dbc5689b0faa12cc5bab43993e56af626325ae3144996ebd708c93145ec95735d1ae5692b2cdc22b53645d7303)
(br 81
(k 8 16 0xbf17f1f17ecb09f52972e716ea1062d154a27dc22fd72bd12a204e1aa93d475aa928bd29c92ae45e9c24a573a5b785697ad5343554945c97a39ca12f74b6f1e85bb5432b24325722fdc2bd1c2438bd384899f6c95cdbe8a3142dc815eb844aa6cd7129435aa73ae6ba610fb24a7dc2d0d1de763ee3e294b9738bf2dc8717e94a1aa50bf85ae45f8c27d5e8b3192bd658cf136b750c9c658ed5286f53ced6aa4a35c9516e5317e659bc7d17e5bbb4fb1c262a9c85c942fdce658cf4657a2dd43272a8e7324cb15a44d2a47af45ba847a2b6a7196ed3ed2517aa78bf315da7d94d92e045399692c9e8a4cc2f5e74d1965bcec59c2c5e97233d4b290b32f54a4d9c335ae9cc1e725081a2bb41e9f40eb7185a4649676b914a9b5f83eafc70ae5ae3ccbd2fd663259703)
(k 7 13 0x398951a6761167320f278f89332c3d1179da3e731972726e4988924e8b035f8a759a94296ba3989f2064e294cf0e6b759a845994ec51163ccb75388b24aa74989347449ca5424a449b5445a3af3276e14dae4529271f6a144d6e598a51dd72ad))))))))
(br 144
(br 54
(br 87
(k 8 14 0x11e499a5310d244dab550b28093d4777232cd33526e4ee6223c4b91ec9708e138b143092534935354e2bd1254d8cf10c7f29c8226ce2b90933ce6a124fb1868a4d44d91f250bb4db54d226c470f34996c4dafce21e6b75c9f42351e46d292a87d23cca23c49954878a327c6265a28b706249956aa2269b0e2fb40c499764de3a1769f21c3890f5b8e183a4e8a6523633d3b51d2fa2c957a26c4392d4fd153722e8f62a24226b70c2cb3889b1075dadc308decb113768cb99a2ecf3484f9aa712258a951299a87dca53daa9133ee8a3ec4520735176d525481889ca68a5163ac93089326c67d1494867ca4ab5516e5dcd467a2e95348a8d7445d142ad55721fc471266796e5516e9544ab41fdce26c556793e2ed6e33cb70de39ccf4696e55aa87b0d4739bc3db3c7399e23d968d27cb79a8a2bb64a0ee8d27c51add2aa1)
(br 75
(br 86
(k 6 10 0x22d030ea439642ed265745bcd437d157a0ae753559261176385138b85b9846f998c95388f7d9a446dc22fcaa4aa2422dae26acf2dd36a109a308692a8cab9)
(k 8 15 0xfab71167513e40d1396b141d50e3858a8d16e21c695984d90b34addaa2cd8a950ca47a521951f28ae125239c9c898eb1d5b8534a53e1254e1a49b11e1968b1314e79b5c21689aed3623ca9cd5250ca7dd15661d48f51b842269b1367321d6e4d475598fb5193335d4f1d408b321c1d566e10c234c4c3a94f1d468bb1c26109327e8a1cd8a24c9f92a241a9aa691e64749ac4d6e44d1d5191d3cd4e813eaf421779268c23ec7f1e6a72a85994745328708ca2f6f26122f3d929032822d13681a3e5d16633af58a27d1d17a4fd145bb145ba8f253e859af46f1a6fb0d659a2c8ea9d1ab90e60febd6b8bd4d8b719e6baf4458de538cf44e2f5514e6496f352a85dc4c8db5c5eae64a1841a57a1863a9b23647b5cea1f52aa1))
(br 81
(k 8 13 0x2ecb710e8d0e164a5421d12c5192708d511e5b9c4fa26c32987154d54dd143994e2dd0f1d17e47b845da3a2ee8a23daa929f502bd1ae2fcc24d44d94e7dd1439977311771d4089344ab43799617a2a95a59b3cd3102cb0aab74d8cf6b8bb2dcfaa125aa0a1a2f464956aa22ca7342616a97918481cf45ea5b29a290b1e640e16bf35c79a1ebd929451ce5b9d52550881474a0c34308b75ed14204c325314fa1770b27d5ab9)
(k 8 16 0x14526a6aa5213c94adcc53568a1bcd21bd4128afb8ea6c42e3aa708f3486523c6aa026f408e223c511a4714f88126d4e7d2067d875928d506a1bd06e740c299aa694d8d539d4e515251aaa73eae42486f3ec7da73353282dccb4546e4a23a6f3a844e4a8f0fba283ed164a654f875538408e132a7d924b4479f48728a47a6d8a8908789a3a16c17cd29b2629f6a98a9523a8991d46d7a2f4ed658c93e8cf24dae27c815c893a6cd72526b889ca536359a86788146cd29b28ed71f4b9928b912547837a3d9e9b19ed73a87713e5b8698e9f43bb5d2aa1126439365c8d5ae8932dc3a8d54d9422f519499be9e26c5eadd4e474aa89b9a8891968abd7dab43a96e6288723434a061a51a9b5c84da7c928d78ea4cb913eb3125398fab75085ba4c8ba7c9544c49b5c40a6c408754dae55ad3))))
(br 86
(k 8 15 0x3849b4744993633d4663d145f98e28c6998e9b9a8d44d8fb2f5c28c870aee6a6514622cd7478e149b542edc23bcb757863d145db846bc766a44c70d16aa31ce11471d08b5b98f4515f552aa24348349555e4d8a318f131e6af6a88938440d8f4d0b75797b291363cd5f3508b5ea2657b56aa8d0bd2a9aa3b46aa2c5b66b336b84bca4459db450c75e8a32acd5362dcd519e5996f3557a842086aa36970775fa8c7697a7daedc222c9743d0b2173309785d3ca76b82f58e6918ea118e814d9232173d5349e98f1d5c823e7a8eb84b90d79e972d50bb70d544a1268b10645d365cb1c399424a572a317a9a8b7898bd6b936972a8b940ca794e385f6bb172898bb539f6a322e538c9899ae4da5e5a7511b578f35e96e2ec5ea6c5db5d0207367976af176d74484d9aec71263b536bb0732359e3556eaf19e5d8ab5ba5cd295)
(br 80
(br 87
(k 7 12 0x8b11679a1c37a6a18d6e830ef64a3a504f92a8c91e68e9f255aa8ab3cc5b9de836a9513b64a20cd79a9745b87f49ced226b76a879b24bb9aa4a7d129648c70d28b6a8d51925b9566a92a34798c74ac3ee0ecf419076b97695)
(k 8 14 0x2544dacc3aae45c9662cd6e7308d59a2c19c779cc45a1d5619c29a1c499563a9cd6e2356624d3b2cc77aadae2dd350fe778f9598fb2256e8735c2347f5594e5d5455b9f63a35d1d227350ceab19eb322e45ce6b74d8b719226c8b4511b4aeaa751cf255cb1c1557a2ad6e4ad662f4b7938bd2dc5bb54639d63a49c5988d24d6f13398c72f52717a354c75bc74fa324b36b8cf31c7519eb30eab74d8d3136bd1267d2821be1a8ea7a42e4a3565a755ca8c768632dd360de9b5e8d70d4bd23a4d9f66a2ac4daf47d928bab5c39a4a8321a8d8fa9b0d73b98e8f3a8ed0ed3b9a48e90b899cc2de3a7d4aaec598f332c659270b19ebb23643acdae4a49ab5d3633c39b5c43926b317abb07539ade2626c858d79a936bd17a4d92ab710d43ace3a4a4b70b75ed14858ee42c6f45b546ac957297))
(br 92
(k 8 14 0x6711622da6ab1163a8fe1748f5d98ea70b73a8819d4fe45d1623da61067528a5d5da6c2391647906324498d743b543fc94ca39d554c54d27683a1e4ee073d207b516e708e740daa3564a3d20649929868ab3564a5520694cb4ea29c9ea8217e9baa9d421f2932d145fb5470a17255ea8c14e53137454942fb557a154bca7b252e94f17b4123afb354559ce384d5bc8e79ec94ca1ce0143c4d9945993453541a29758a9724a628d5698d72ec858f32acfba2879a2e4ab74b8d31aabf1a707126775388fe84478e78793b81d7485c34506eb1d0d38e8f942d1d435aa7510f5bb14949f2155021f30f3cd394757b450bd7388f7c8812de1725518a1a4cb72274d2530d3431d126a888b156bd16e77b546594d142e8c645d0ec51267cc955e7d)
(br 74
(br 94
(k 8 14 0x44c6b9c235d1f45aac70a9c4d94e1951243c511f65b08ea710eb32acd20a30f29cab3e88b22686d04a2bec27aac45acc9191226cab40a9e3abb10f3ccaa084739e6bb35cfa49d392ea5516f2d25287d163a39cf343c83b5dc22345d907358634d9f418d76871367734879b8444d6e69202498f3a287f0e2bb96c7512af06f2a894a6c80abe3a2acfa1bc4d8d587adc87b9cb37083786f8ea6c5b9f437b8502a321e798ab6b8b322639956126361761a9b07d579012ee26531ae8591d5bcac44d6e42d770709b559dcd250c8721e2dcd22ecfb130fad7166e11aa9a89ae849ade501ba87f2a913176c516e3eca68a2dc4d9f45da1e5b1d408d70255b9a4e114e8b9010f77a2ee8a2dcbb96c751297)
(k 8 13 0x2bca31469b11f2bd57b50ab1e851bae646399e5bd14a28c728b4f298730deaf958e1838ee710e155855b868a37aab4b63a891564d9a61f49b26270a3aab29d2e39d768108b0e70729f031c27122e379a58e5047d216695d92e1767d384975b91320644d6ee15193345c505765068b1d17329893958d72ecb7839f4958d7819e6e1176116bb3bec21f69e44c499f5339588b2dd33838ee69578e72bc5341c34d0e579dd4ed5))
(br 94
(br 70
(k 6 9 0x44c55a6ca72da17e757087d8e8e12a86ab8513aea8c6a98126ba51286ac044dc3c38bccc9ae89ab24aaaf1929383aacc85a36bf708c51d46064a2557455898e126cc51d45bcd63a97)
(br 64
(k 7 12 0xea6b91207b1d43a9c1e8279f58a089c768ab7328e13aa6c89889adc32a3abb4d88ea6d4ec70d24d5660d30b5394529d362cc870fa9b938859ce5da9c8da6c85aa6b30caab7089b1f42facc4d4faa2ade2622643e8a7d0faab226999769b16e3f88787acc2aa1e39cfa35ceaa78ea5c22d4e1dc2de3aa743887c4c5bc74fa0de8e9948ea1e7503a554c71f4ea61c7d2de8a2fd1d9a95536a3)
(k 8 12 0x89a2c38a6ca70ab4588db8536bb0c97d8e75387b0aa5bcd42adae3557671498b718e5da4ca7438d74dabc87a4a21ed5494754590f31d0e4a5363151d4947538a8c44d8a44cbb4766a226b7a28bb1564dcd483b545bc95c223655c9455b54869567534a5c6b94e384d704a930e692a9c868e69284993ca29bcca1cd8a9b5d8928fc62c6c1c5c21956eaa87d9aa4a930d72ee8a1bc25314ba3e8bb1f4a2c74ca9b236a75789b156e110e2e85d21cfac515621eb7a28ab7092d1135bd1473a5b358e9952e89)))
(k 8 12 0x9716e4b88f40c8b450ab2dd5e4a52e24c7d8c7116b74994eaf15649a5e8a7d093475762acb71168f1de22cc71ec45add2622d1f4557881abc5b87b31d5f4551994408731f516384c916e7d2268b97445a3d5e0fa8ea04e747c3e8732ee262063aab0ee45abd2e1dc64abc7d0a2b715e419ec57a1d462ac5598c8b176814db1459912206c722eaf0e643841aad5e710b7c0a244da06ea16e7d224579da28e8e40daae112b70a06ba0a644d1d9a91340daa1951e3553553abc6293535463a6b3b578cb0aaaf898af8e90370a8c22cb3578b3708cb2be2644d358ea5d928d)))))))
(br 75
(br 74
(k 5 9 0x13110e6a98a7140432b132a8cf35c67c4cd22528b21b4129e8a5066234cbb1f6af8eac46795ea1)
(br 98
(k 4 5 0x51ae492a26b1226989695ca0457a2689)
(br 146
(k 6 9 0x2edc289204ac9c2354bf3891b1bcea2369b44d02b117a2cd62991aa384fa34d325053140ae4479724bd171a8e12a8eaa1)
(k 8 14 0x83ac4bd2827c8a12c450af76249112508f9589195eda4509625ed442f4f91ae71589174489b13667ac4b4ae5024ccf9126a72271750d5422d6e538495e8894055a46d132068910e7113681588b14048bda45ece45ed45421a426ec270a0489902386362051b8e873808bb94a843edc24cd4221e02ad0e1648cf80850bb5292ba1a40a646b351da3e4ed5889938541132b11c2815e843a245ba645ba046797e2fd32b120245d6235d32ad9a9945991e285029b8e12f6263cced6b91b22e5b1dab34d9410deb1438b317e116bd598bf9b91740592e11668711d408b7508cf588b356a6c5897a33e3647b5e6a0a12c4b62dd669b11245d628711d50962d7aa9d47da1a26d1622cea0ea6907dc5e3ab1252611a731568bd0c28721a9b0bb5eb851226c819a6b9236bd408b947431abc7d9968738532d5))))
(br 87
(k 8 16 0x3145f8f6184fb3f8d545a6c5d8f95fa4c808c2494e24a427ce62b91449994949f240cf92a8a327ccb451dac52827cc9562177255c9f464a1a252bd328e15a4819966113187a1b516a82d1371d2025886464963690fa94d466a2f5310b28bac64a990c2209c21fe02404a72a90d46c8b95465589012c47d9771d5e9032ec55113a089b2527132af445929a889f29c92b1a28550d22aac4bdaa889d049ca1ab19288da6c8f62a24a29aa2528c986c22ccf9466a29884918e89cd602ad101678611a42ee3a716a91d0f35e45e43a6ecf22e5391d0891da490d43e5e7db2d624c58a9516e588cb22663a1acf27cb71f255a28f345c79b2c8998e86b3cb716e949544ddda808d66a22ecf26463a7cb7928cf2dd2aa1)
(br 81
(k 8 15 0x142bd2b44facc4cadc46d06324b15688b2f502324d5448fb12989a368ecd480d1525508d51cd32e119e3cccf39d7a284b1315c21c5452c463a8aa12563a7d1253a8b3408fa27c7540e267089f8e8cb0e2309f48089230a057a33ccb324c54486540c309c335494d54c8b329d5a871162fd324a94524ab31330d40c9f5884fa2d5a2647b1629350b5c4748ed043ab848ec05021f51d355324a8bb26acf30e45caca2a36f921eb30ea9a9ab0d197035887d628cf23a81a055a33cb719e550b6aa9d42ed9e7986f33e464356f3522686c95429b132478d33791b40c69cec3ac8d0e3ecf9163134356e2f447c0d130eb0d739232ec91c0c62c1c8ea53134353eb9)
(br 105
(k 7 15 0x45c45967451030d0d32921a439021c487204e626cbf458fe9f23a4da9c70a8a1fdae3e63a931ae1f2739ba1a1ce522268726daa9515d2cd310e67f08739a2d629925220470a4c92a269f5d94e44ccf2268bb856649486c4d6ea123a8c8b319e709ce266b8bb252c725245dc2b34dab4256262c536c507cadc40a1d4e2043a9bc874d894b54a8c953249542b9)
(br 93
(k 8 16 0x7111e6905134a7ca723a7091d406d228a87308875991d53a043089ac74ca6a8ea928d5226809953e1854e3859227d8a890872de262f63a0faed6b8873548b17a819f4ae91644e4a7da248e8f92ced2194c2811060e85b449d5363b535136d51da6523289c944d9d53eb114e1c5aa35486a6c9a9363ec74948fa46dda7dc4cd75898a9510e899260b6814d8871aa8920516202e11c24d52b4dc75f653ab4769e62ae44ed263cd4476d23b6a345495c24d54522692b84bc8cfa291b4ac74fa0cfb48eda88cf23cc23e4ab4511e409965a4aa31c811acd422a1a599d48998e86c953648cb111647b3c8e88f76a4a936ba844d8d521b690a66116247525b4a7c6aa9d02314a73e8f9568aa9d470c9542b9)
(k 7 11 0x1170e6fb136a88e113d671332c50a62284ad32c40acc924c53b20313b48b944c899cea35d1015991d7d9962e450acccb398a14c4e11426a9c231cc8b928450972fb1c2b332c923845565313a8d2c4492a5683547449996752552550ce4899175094e3856635d5a4943aa0d7303))))))))))))))⟩

set_option maxHeartbeats 4000000 in
theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H3 := by
  intro c hr hb p hp h111 h126 earlier h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  have edge : c 110 = true ∧ c 127 = false := earlier 0 (by decide)
  obtain ⟨F, hF, hc⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · have closed : ClosedState 0 238 (0x40000104000000000000000000000000000, 0x10c1049040000000000000000000000000) := (br 90 bundle0.1 (br 96 bundle0.2.1 bundle0.2.2))
    refine use ([(110, true), (127, false), (111, false), (126, false)] ++ [(120, false), (116, true), (114, false), (108, false), (132, false), (102, false), (138, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [edge.1, edge.2, h111, h126]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x1002000304000000000000000000000000000, 0x410c1049040000000000000000000000000) := bundle1.1
    refine use ([(110, true), (127, false), (111, false), (126, false)] ++ [(120, false), (116, true), (114, false), (108, false), (132, false), (102, false), (138, false), (117, true), (144, true), (133, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [edge.1, edge.2, h111, h126]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x8104000000000000000000000000000, 0x410c1249040000000000000000000000000) := bundle1.2
    refine use ([(110, true), (127, false), (111, false), (126, false)] ++ [(120, false), (116, true), (114, false), (108, false), (132, false), (102, false), (138, false), (117, false), (123, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [edge.1, edge.2, h111, h126]
    · exact hc q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H3 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3.result
