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
namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1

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
    trail [3, 2, 2, 2, 2, 2, 2, 2] g (active g z.size) (clipped g z.red z.blue)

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
    ClosedState 0 238 (0x8400105000000000000000000000000000, 0x4010c1248000000000000000000000000000) ∧
    ClosedState 0 238 (0x400105000000000000000000000000000, 0x90c1048000000000000000000000000000) ∧
    ClosedState 0 238 (0x105000000000000000000000000000, 0x4c1048000000000000000000000000000) ∧
    ClosedState 0 238 (0x1400104000000000000000000000000000, 0xc1049000000000000000000000000000) ∧
    ClosedState 0 238 (0x11000104000000000000000000000000000, 0x4c1049000000000000000000000000000) :=
  ⟨(br 157
(k 8 15 0x1534ac5998f5112739ea254581b08e7ac93f4ac95d76234d16234d3634d5e17eb15c8c72676f54d378ad24589034ad0111740d8434e0759296b18d3528a54c91bc4ab2266d358d27024bd2b4054925634f03591e631d273032b69d86ba4ad1b11a9140495b0440d728dac42062e4acafaed86d249c5ea3f532065ed74245324bf124bd6349a8cf49585ea0459ac463a86925ad4bac949be93f2f6da34d2b9e9a5216ca34c6b8b750963498a8d734c50d2476a973f266b6d4ea255c55657110fa88d449596b55f0231ea2a116bd4859b4f0288aa2b1196959512c5664ae7f61aeca4a895d2ff512fbb1589424056122693ac4868bb959f7522349327c4797eb1488a1244799a46994955636b121b29c085127ca6b05611e6a11ceb15c8a939c95acab71e69f20260af6b21970111e62a444f9524bd2baeac45ba854b39)
(br 137
(k 7 11 0x54cc0d8499d64a1953b28cf4bcb3d1c8698f3fa896f2a2a9d0c67ccc63aa747acc9457c24dae67adcc5a5863b3d4b999512c2b319ebd13669b1e8e126cf2ce6f292b2a9881ac70a2875a2257a1a7592a6b1548e72dc7996f6b459591732f2df2b30b292a65085bd66a3251e68bae863b9c95a1acf1a68689bd66bab79995118eb7116136e75b9e7591ce63d1c73d4e9f39)
(br 167
(k 7 12 0x58a4c81a169b256255175894ad313a45d62cb13a496869f92518f4995858d253f948e754e724a66eb310b4ada631ca3b4d362dc81a959648cb724a99a6c4ca4469a1c4ea6ea9a9567272062944ad6e4ae8650e16b36b9434cc26654ace564a6169327e8595b42e569b7388b15d92a7e4a523a4acde60f685adca522e40891598b34ad16b169ae47391b31d2b698e74a49fbcd6631d96af)
(k 9 14 0x12b4552924654e169b1175892352b4c69a06a592545e475f13a24b2b59adc494915995348d7a63a075109b48d1b59881d74fa2d72b16f2945897a473d0d252ca5324ae2e50c9b2bf2927e9eda44a7024a7234911b9ea869bd464b630a9cf65e42e6e54e536d286a3943b493714788c96aa0b9afa8f691966993240d4eaed867a287910c795e04952875d28695a1a9eda4a1979869179ed869a574c728e88d349b937654a5a994763c944e89963cf6a22970d267539488d13ab0ac458562a89b94a77a7d0d34a5366b94d54d5f8109d588f34a542b9152468b327cd2574a21727b23d62911512a6b3ae953549374a97aa59cc9c4e486a9e462649d16ea4c5ca9d76562875313b39928d330250d2491cfc95d2e524ad0b9b88d2dc4ad5e2456631d6e9d19e7988121d664356ea11da4356e990cb508d34890d17da9ce53da8aa44ad5359a94919ae799374a566bd9389d30273c94c49cf1709f679cf5d2a649d4373ccd231164f88b99a46bb1226b8a1c949ea732b73c0c489020ea8124a91a99335b88ba054ad31664f929a489f9f97af3142608cf8a96b94c2d7359)))),
    (br 156
(br 172
(k 9 20 0x11744c8bc748e895d751a45c519144fc34a93e8739147542ae481933899138e90791af4898958b91dc891322f07c28b95f67ac521a236269d33a9293d76865528654688d3684ee152a11ab9869234744e8da295533d13a5c89d50ea6be947e68a93ee147693b0db88ed22ad8a4a7686528925529b146aa46293a6d24e5be2e92d74952de768ab5493b0dc89171b452a548aa2e6294b35436c29113d368914a846d866a49c955e8855f442d154d13e951721cd124ee144a91a47512bd0aa44cd48a4acbd769851d46baf64a4ecbd09d95a6e0b74253d3db896fc8c5c4293a2174213b6f51f232511a24d35b7927a39372be6713aeb044893a116850aa8d5e89daf49d10a154855e93a0de6889314bd0d244a748a2fa86af4fa31c5e89fa2c55b0e564de67134347397a4dd8a4ec5ebb0109d17ac11ce9b99f33899433ac4370a54eba59f1a30efb1309f63c1e4e24ea924e899276293a7114a9130a5eb064a40c61cfd3591d442f60241eb651d37998bd104a2944c10cf548b7639555ec1e4e4d4c72ea5130ac1929852e499aa44e94a2ad130114aa99375e93749552510abaea6a5957ac18b99d20ea928f858ed042acc78a9272bc9598f4fd293a45c81a2ec75f56124e9fa57293688bd0c3eadc9fd449590344d8e50e2e4511dafaa2a192345d6e6db88b718e369147396e45d034fd7224cab639745596e3ed8e8d548c32069fa564ad03998c794c4cc8893b1d032294b2518650cb72295f1d6b749d1a4dd4b17ae86bc54a8c8c9bc5cc28c34f92b6794b274a89b29e9397b5464b1324f2b45c30e4e8bbac50d272b72b6192b5dc1c56d869595192c0e1a11a36a2ae735c89cfc0dae7c286db0c9cbaade5862a99c5e6aa1)
(br 142
(br 164
(k 5 8 0x12317aa7c1c61bac5bc5cd28f35498a41d4a45d62910f345ebe46ef6a184dd0f423cd62a1)
(k 8 13 0xc135cb8a8307172536821548a614da1cf4f534b3a9e34e7b4b2275711743b88cf2e29119ea11ce52d04b1548eb35cc15ec5c758d734d1634d3e3ad5245cd73cd1359850c1d8e1e67590730d04378eb49913a3a46b120e79b057b5322e45e82228a12c4da44c75a2c83a469f1179ea9eb3246c7b88bad0416b045add6b15e94f45c67ac4ad9a74154cfc5b9135c90730cab224839a68d60835d378bbac2dd8649c1c6bc4d622acb920eb14894346c50d87072be93bad430d))
(br 162
(k 9 15 0x3e9144a8aa014bdc8b0495a1a9a89a9152a52c04b29356090d4d5436104292abd406c22fc95a6aa548889c3475af582690d20d2bd609444a97552481de66651d4e435da21b5528ea9d777240c8da26bd526fa40d2ba68d2c3497d24afaf44aa465eee41f57b6512a50cd6c241c89a4e5e533d2c35491ae3e949af91b93af452a468994f93aa702b126650cc89d6a92742e87d5494a911072f9074d6ce646fa4d516b118e5fa6ac12f6a9abe9aa863654d3528e5bc3434e5f91257618999124495b04a4ac4afa6aa18a9352c4a4a569a8cc4ae0e8b27b7d2569aa8483ade477116e5e899aa4cba5eb734c6392a4ad525ec9c5e561ceaeb3589895a06952bebd18e938e781aa4adcd6362c4a525791634952566784563aa4bccd4bc913c8b1a164896087d58af63341136ae93e41d434a9235995f4f493d7450a558e50d411ce6bb04afa86b15ea6b29)
(br 82
(k 9 17 0x552ec9716653a74c291240cb7c5cb22671718d746599e2e889b3d0a46cfa3accaa922e22e365d55d5ccd4898af1cea62f473aa63640c44af4a7aa66e9491919e578652bd1f530b29a9552cd7a07aaf54c6c1e917549755e88ddd66aaeae4676ba33ccb5495d495555ecdd29a09440768645cfa45cca40d173a92b45d3d2d22349f3e895a675324f6f4a683852c844d673f1172b1ae5fe6f0311662d72496a6076c21666f17ae90348c46b4a22d6ea1c5e9219419462274822c9f5522a48b0978b91b81952651ce5be2e75171819164f9a66a196678f48d99e9ba525511947a6e94d752ab122e45d1ba08ba9f49ba3741548a98c332e2e675858dd051227c8da2e154cabeaf42aa547392747cd4d21653726a8f28c0435e2e35e5e45e4e44cb10ba4aabd9e28627d172cdc459afa18d7457e2f4907a45caaaea5445ee244d1e5c63735618e72465764f3720659c6d761d62be27712e24792a9a9a58a9122e899170b78b876ba1f4468769245c22e2e8195467a2e48dd48bd766a49ca6907b08d741c92949552aa1)
(br 92
(k 9 17 0xd0d753516e154d30d0d279a741a6ba8521a2a51a154c12e89ae843eaba2361a5d7a39128a443e92e287176b8d725f1b16f1775875a569ac5cafc6e9e22e9f90dbdadc4e95622d86d316ec529f4304a4bd53358986ba6a4d5d7171ae7595f50e9f1b18675c8c176ce459353ac4d221d426c8a45e6a27e1a8d25e89a7455a1583710fa819135ba4e22cb2adc4fc9c8a0d338a74ba9f48d8683e91ad30eb8badc4ed7e9214f3fd7c518fb275e8a69543e93ba5234ba8fa35d3a5351b0d0d38b91727c8a45e924cc8d86e14939038986520632a762f5d2ea155753a91b351469a88ba195d469a53eaf7422577521a22e1491a3749286baaf4869a18bd772245d0311646b4a27c3b4922608a9d8bd74a19a65751b0d0554d893a1849468553eaf76241c9bc6d1722e0ef17b1b5c9ba362362eeb1358b9758dd3c22d23699175b907a180d5766b13b8ac43489b25729428429a44fcd5822eaaecd4189179adc522614452eb492f445a2e3a8745c55d8b97ba50452f4928d048c5d1a44ceb3558d840944593454a065546855634ba115128ab350aa4ec34ea15463967350e22ac344581da48e79a8e786a34b28aac6974459f4a240c9f2070d206b0cd56244c89aa42a57b8b8eb91adc6b9494f6c64ad1ba7d7c91a26a7d0c8d91b6b9474ae265e495c4e9f35b892b30a18dc45bd74b89d70d0ab3594a8462aeaa6834cea2dd629d24e8d0fa4688b9577a1946922e92ac43a90446a853a45c282dd8e59c4c6996ea3c5eba154c516e50d628d13693a157a5d433d0a412ea45e265110e428b7469252ea85525d48b8a28d2a4bcb7a53eeaaea866b41)
(br 72
(br 88
(k 8 14 0x1a51549ed4422d1a592324d9034dc9dd69b4ba923d2923a891b491275faa430b6276a5430efa234d776925a38eb39d270d22ace9a5b49b13b6e22366d36315be8e745eeb352063e86d4970a194819f4544ca544fa469648b93a6dae8679f473995521bd23186ed4a88c94da8a666f18683bb475d1c75a0693869756c486d448b9db619aea48d952254a919e8d695a626ed73ac61d3c6bceebe4fc819db1b44c9fc96a24958514d379db0d0aa9517e67aa64f8112a3a8b3256de25475be96f2551e44d4f1528b96c54a2f6322e871438bace364bc610da41d2a3e8eb7f206899dc83a8caea2e45d7e60a361a45caf15f3b44d3bbd)
(k 7 12 0x1b49d31455c9461182ed12750861549745093a54a34608a118e50b5c7d8cf6b9874f3ac5594254c4d1a3b4d70c789aa45f77aa12e8fb31450d3c50c4ceb3adc4328622aced8689f26c8d3699d5c57d1cfbd9a847a36c30c757b9c92a7d8a29c9b49c67c4c639664aa1aaf4e9a4319365195e1b50d498b328d0e46836b0c2ec353e3b444eebd119e197a3910ca24e2771548c31f47390db8ef54251))
(br 62
(k 9 15 0x5f5293149d2a4ba8b7468aa5d53728879d753a2dd270455b905534113fa195d548ae9a58a4ec04448c72086b9e6bd3897580d446ba768990345c4d97a656d6ea6956592892a9f3f526fa27f132068bc6d1e45c6bad63ad2639ceb3790c819dc8da062fdd74725e8bc4e1a35cb744c86a57274e90d57652b122e589272de6e19f51107a0c9d8e33cc74e8c32dc73ac61a24ec71d70d94a84549755e8b2ca4c5b08b716e16aa4825d6022fabd1a44eaa3293892943475aa48ba1a27d0dbdadc45d2b6b917585d635e9e4357d9dd7c436ea24ad744d3ad31d661a2643503389252a483c34835121a948b74ad3a4364a54561be88ba769b275886d27437c34bea1a2dce3710aa33cb754d04c28e24a8eb86ca543810a75e8b72eabd1c927288aeaf489b0838e8529a890345c4da0e41d5f3b1ce4ad1761d3c79a068b8f340d17bb91b2eca39d92f4ad0722f1ba7b5c56d79c296b45cb7ae9470bdbca8f53be92b4dc83a769b272d649a46194aec36f64a68e434a8d76c2eb588a92550d0e786ee41561a5122e3ae1ab12caa8ca543a9)
(k 9 14 0x1b50d24e851568d27455893d750a5751a26d3b9121a2558a2ba9521a8d2157a2ac934ec04beabe45e6a5758a4e88d24f5d1570d2be9391abd60d842549d17aedaaa9a25492a76ba7143690749d2b851164aaf436aab350d745d2a2fd3b5dd891719e45d0769a4e44e6a9524675b0ac445e02a88e730d4241d1715f61d3c9189d57e2ed7236b0cec46da6a8c4c54f0a4a9175557a45c53cdd5327588952742cb0445e9e6ba26b121a8ba86e217a6112a3088d25492b130a2a4b74e85aa1a08a130a9522a9eacc83af50d94816a7436936a1136548a9398a924e1a35ccb1af1302a869c53a6150d2a49d32893e15490713796f0d3aac4b086d0c736a870a126b127483a861b2913a5548a31a6d768ba2875a18ea91625ba7422a870b4120876c357109b9389b808872acc227ce2bd08c8df6b48c4dd1d7a1858a8d0858080d49cc241c7162a5424f0a60845daf71388f3246ab80a745e92a868450776ba7467a0e9522fa56989b34c86a2f4f17e69ceebe2f48b89b86a745d93a9593ac4d381))))))))
(br 138
(br 164
(k 9 16 0x5b8ba236af46aa45bab23af322dcab254ca4dce7a2a643ad526287d29e59a2f0b22e9f137532aa8d23a9923a75b170217eeb316e28104239e025655e758b77145b8f44f9367516e3e90a22cea615c8b94dd8b612c23a8af6398115e7588555252b6ab275208c726b6d23f591ae931465d98ee7135619367596150d5eab18eb72a85bb0c61c0426d877116e753e9712dc8196ed70bb3ea6ceb23683abe8a2046b8aa15702096c22111b551d6818eb4f8b7599032dd8e755c90b53c858af9fa7cc7172a910ba7acc2490242d73178ea849a8bb0aa7515657a36c25c49a9468a45cc88ca51102049d44f99e40cd7559e68d5c8cf0ca511ce1955e5d1728d548c71444fa358a31cc51ce195456198b8126e8395e75d85329122e8e9174ed2230d3235ca1102c0954aa8a12a85b6d1ae61a448b8d79ba5245f2a308654cc74da146b711717176738d75fc0c95a7694a6e9f28a53d178eaa4fa41ce71ae4090b45c5c67aa42458639e764ec916bc0d1a26ceb08b5cc5c1bd86204b95fc0c489364ec92188c335d1d1488a4cacc6b8eb2e69e9f3a8cf0bb6b96dc095494917b69f43ba0e8f93567d144584b61a452ab1)
(br 172
(k 9 14 0x39d4f29ea9ccc5caa74315747142368f339d0231ee254cfc758e76095313301304938abc58c5a9e070a0c7509b45c93281cc8ab30d5325662d53c0ae6ba474c11369597fafa86e254cf420561958c739ea68198118e5cee5a99f88d1b47da668114240a573218f3315631d8b2bb8863a8495a277154d543e8cf5093231d825847db047da84d2a67322049108a5c84fcad82851321c8815c9f6ba4ac998ed95b06e231c328ba911d69fdc55230c95956a12a469a652b4519e41dae52dce53d5d4f8d7142af4a8e751ca3a4f5359895b9ca2c1d8e2c29f0b97dd6cbf9da41ed630cb9c6a8a206ca6a6bb2b1f69592bb8abb4f12a3cd3e59d0e7f2912249d1f4c89f254b7a249122675a8aa9b8893a645c932811e66294f4fd7291b086d186a995491257451024fcd763a525e68b71286a78e72a84157e84a2aae44eea49ec61f7272571757971615759fd8542514a2b5c4a98f132870b18e6bc0c61c5c95942404c5489032ad1a2352b1871f4ab9d8335)
(br 148
(k 8 13 0x111103611464db044d90746867a6cda39cfab115ec519ea79436b95ea116e991615757225ce75889b50d424c8b88eab1264b68eaa19a927116cf132af2fea635c39ceab11f6a1a847da667eb30cf5893bc08b13e8d72be8a49c93e0493a7f6d16345598e726e6b99f6d2e3459aa5473857d3cc0d84619735515e6b8c55cd7483d165641cfb2874f162508fb5cd742bf022c4fa2bcd7b68815cd845090a30d2ab8d167e24f6d142b99aa7c4cd5d0ce9934cd7898c120499256a17d8a9b0c9f33c95ade0ec7)
(br 170
(k 7 10 0x39c54e0ec7123b8cfc30d2a489322548dacd6225649d1b8510a7dd75731124e1031d103810b1b8d1446ae6564047db14b92658e51cb8cbe0769113918a7c9e8e9e95d2566e1374aac448d2b8124e4aa4752624c51628d11b5d1164289f31d1a62a057207461dc461a0663a568b61)
(br 158
(k 7 11 0x1b4195635d16e31499b68a9ae6ba2ba99286038113e4c88d195737906d235425b55288dc42058254875dc5631928a4ac99c091d316e2237b122f8123a6d1028d9728d58da44c8992c46b9d69109146ae66a29c739632722eeb1179aae50226b6322e75c9c939d72f2da5ccdeba2976d20f6316eeb516e361)
(k 9 19 0x22680982353695c440d85622c693d854230480a64b115e584af4a863d85321d44ad8563a9348c526e1542d80de450a23713621a4a9b8c648f99912abb1864158da4809132558225475104d48ea69589013cd321d414b625550d86da6c4ba98b110c35898a88dc461a2e149da17475b6b2a30c8d226a1aa7b1186613b433cda6c4ea46db436e545f99fa9588e72358a2fcc74c82edc463a35436107dc453219f7b19e7327d63694896d287791022c5226284f8844fa2e914687d91ca1c8c7327cd08492c6eac5abf4f3ad8425f43b0da573350990d34ca566a264b3a9885136a10a19aa5433d2a2acb7328ab428b73acba34c5bc7502a9b8850dc463a670212b895e44ad3f5897d2575d48e444ad03818c92b16663a0480e446385d19e5b8b72e9c491322819592f9adc425681c0ae495a644f9164be06574b340cca4ec53e57716052ab1b493f3b42e5da48df7c118240903508c12c45f98e9932cd4409622cd324bcfa2e50b5d1f64890a40c41abe852be7d508b31f563711716189aa465f5749ad3ca72568b588550e79adc4810aa53ac54249cc74ca56c345))))))
(br 153
(br 162
(br 168
(k 7 13 0x11f41c9398e818af3ad07470cf449494d5035285ea2454906822b29512ba920e739d652dc555508bd4d58220e9519e579f562bb18e978c38f93554e4f0129e53e6a4f54f5ea06f332a42c2eabd13166a5b890344eb231cc34c8b34353540d6291)
(k 9 19 0x4fd2b14aa3db55d11f9f9195e94741c93d365681da495ca479a5295aab491ce6794a30cbf4c8b340d62162cf2ba9d2963231c85a46a924e8fd7495ac9654ec63c8c85d6692912562a54d23e9fd0eb255692a1162409a99488516e39cb7d48f32df3abaa044e92ab1b48f351c5e9e658da6f22cd13254bdac8812449397ab11ce5b97a4acbd58da4e097b59c8b04679367597a51d3a33cbd528cf206a5488b760889aac89a4ecf256bd0fa75a26b724e73a94759e71d0fa528d348a648390b49d5d23693a56568197ab1b4895d4c9923691ac69253d5d254b30cf40af483b1e525d483aeb2b2474717a95bccba97b1d113bad547694a2ccc740aba41e924aa4483aea5ae3aa12aa5eb06b38119e33ca58d8b74d63e176b739e264fe3a20c9fc7437822d5245328a3474fa20cbab927495a8e8fa3abd388ed4742059eb927469a952239ca1a6ac318eb71d6bd6096726b1f41c5991342e5647d7a81e448ea27554f56233cc32d6bac4c5dca12de8630cf3a6aeb1f1528f9665d57a63c74baa0f23ac94f5fca792a39d664fd7a59d8f911776d25663d565247c55aec85a0f2b25e73a94eb24641d1f5d95942e56a111b48d767993595ac491a5e5663e42f022a50bc895948f4a91a4dc46391326caf55863a5483a844a98e9961849dd6579711a6813eaa4758eb3ea84a48a9328d33ea64979029d5b8a92bcb332c73966c352c045c90bae955b8852b3c93a32af4a8bb13693972cf10793a32af216bf1565c8eb4656e3ad7e3ecf367cfd5249cbf1f68dcfc75d4d663cd2746467adc678f344d1f5b90b44d528ccfc5b62641e335d0e78ca3f535e91f27e95c4c95a024657707226fb6391981846dc1b6ab39d11f5673b752c6ada3e8cde66b41))
(br 168
(br 72
(k 6 8 0x2cd132067592759d4c5f9671b24e5f8eb5490359cdc30503618fb578e733e4e26461cd626c7083b1d862fd5620e93bac5fb4d630d)
(k 8 14 0x79a36ab22661b1c51d8f291d693d4c49ccf4d90316355405862dc54afdd61745ed1cf3283554055e216506aa79a02c327e40e4e9b24e7d9e6af2ae045ea1a47e0640cc3898fb3cd3641cfb3cd5e222bf292b77590312a3d1e63ccb74d93775903405866d2228cdd463a1a465295ed745a33cb197a80b0c61a0e4364e9b0f35e86d2eabc5e94e264895fbac836d18640cc7a389f98f132073b18663c9c5bbad762a6bd798c72f6027d0c38f8e70c38fc0483952bb29f47638c74d6525753f9b88f93779b0c8fabceba9d64a99534fd5242d6630e0623f532b33718675d04a9c449bc057aa5))
(br 174
(br 172
(k 7 15 0xc33ac63aa7852a79117b5cd1c85aecb3937ced8c93bcc63a861ce6f0122e63adf4d1d68fd249f881ae479a06c38f85ccae2e93cf49d9438b92b8991323e89aaede44d8e3ed1744d72a9cd4a99271cec7888c739c40cdf02275424acc751d83252264954f5b62244d8241d4253ee329)
(k 8 14 0x13527b1f28294a3307232f320f0b0cf4acbdb1ccbae481a0240d7737a08911ccbdb1cb91cf6f9a9811cf19287699290739e53131629e8c1a6a022a7251e74d889534f6323cd3718e608f39bd9c5ca6eb7172aaa02a1a08fb51c7d9cebb3ce532723244e52536d2a48b93ec89a072ba38aada483c45494894926a81b0c9a97a54abde647e034f08b23e2e45d4e29248c5c45d232f5794f57c5da036d22e2f5499ba527d14f4fe56b925694a956e49cbd12733adcab5fbac79a0258d8b638a6da4a3a0379504d0d26de3ae1a3cd41406a641cf321683aee533b))
(br 186
(k 8 14 0x204a7c4569073d1ca7c06f23acb1226c1b48a1a8f1327eeb0cfb791163d3ee33526eb28e7af947a5aae2ad37604a3aec8ca2ec3b18b745dd639c9badf1726f3f1e753232c78e8a9c75639dd0439e3a54ce7808eb1d72b19e9b98f13a0d54b892ba79d62a5811d779808c314fb8c76d25c4eb2568baa6834d15676ab648c8dcdc5bc5dd62ac41e1b812179123f419d94728e80c34b8cd69f490cf31c73c0c4dd4c73d264a4dcafa7f1320695c7ca4a8eb1c5e8247ccf4fcb8ae49f8b97393f53f1644f32c723e89a576f257539a88faacb7ae4c7142c98eb42ede597033f16e42d562f6de63c5ca7d4e3b59)
(br 180
(k 9 18 0x44d3b23f1d24ad4963506f2d6cd4b1b0b4917295a929282d2063b55095c090d8e94f333535290d5cd34759733d1d62293538901506164f6f22456644c7127b7926b0b309554051d398c32f48f25673aac95ae4c7435764f5412829e98459aeca0a2e734370231c9aa7ab94364e44ca7ae448afc8ba4ea715560b1e062f50328f173024a9178184d58675cfc89b04afb7aac2f6de277355dc6c4898650532c72be8e9179e8812947da0ae50d1eef4a9a96b89254369a496922c5019e89edbc40b1c9eae553ac8ace04acdc4264919aa9aacc445cb32b14044a1355598e6d599a9a1a5cabc8b9716391d5c949496a686d8c9aa7b1b1ee949f98689a3a16669c4c89987073ed036393b26b132c6c3476362829b28292abc40e8292b0d1da98b7869b47399e18e5ce74a1a3f6d59682654b5a26b2c74b198325ac8eb30d25a491339c67c9549aa91d156911ce80a946091db891da0ae67a850e7554a9d664a46cf31d701596824953ba492b50449dd70da68c745e7a9d)
(br 192
(k 9 15 0x54c49ea78524b4924e58e8280d34b1a0ea79635270a5269a5075b3d24e89a02a4d549dada6b549226afe1479c7682524cc93f94e1439b0b1dac85ca045922e81d267a40c83d06aa204a7ca55514b3d11740881d68eb294995e875a06e226c7d4ad045051d14b3d4092b5921626ca59d89bc2dd7491eef446d2928ec724f53c288b9ccb1a8f912b77b2a6cbb68a09d78523e436536da4925524a7a932921694a3b532d692e56b245c75a9f1b1365792740d86c724e8e96d61cdc619d648da64ed4fb6d4e7a43454f4e40ce646ef665d048393792d648dd26aa6d29e73881923194067a12b2b24e73d8cf318b7109301a6839e572526e63c745ca6e8ba074d0eb958ebb19e68e8d380cf6b248d6d2c6a6c34a7c949d932588c5accf693a51372574f29e69cfe522f4812af9505d1cd7a54d3f54881b8db454ae365a08f334d25596b22836da489b1e719256d329e75aa4acc9e7a26473d6489a4e2e6e34128349aaa14b58eba39e64aeb2a490b39c85d264a53c9b9cf29564bdabeada6e2be3341b288140c952932524f0d25679d069a2e4f322eeb1ce80c9e7a4054921641e4f414f6aa9d)
(k 8 13 0x48c4ceb28e75db4b1d94d8848baee33d2261d66d226a394b75dc66a22eeb9e852ae3a52769b1116db889bdc6aa48d1d9ec0473a4e47454f2a436dac114ade971654da4eac47394ab6a86aa30486e9479a76cb2926a42f42c8a022c53521b9175d245c97a638bd4d488aae4fb789545e4e4f549444e65c5254f51181840b048ea7b714448ec047a4d5714449ac042e491b893550845254bd88a025511d40a023dd292526c958c1839e685b0c8b97aeb26b1317a26d831d368c75954918e95c945b481b88f3808e72f5831d1ce7595f20743b8a022ad833d429a130493c4495ca488cf53b59)))))))
(br 129
(br 95
(br 92
(k 7 10 0x1552141d58258da49ba875934aac8554fed25a561ba865236bb351165398b2b917586be1db5924b6941cf440ae230eb250d23b0d142c4ab5d875aa92545d3e30cae8b44d9848dd96561cc399856545d074122eb889f2ad2230ec2244919f48d22e929d492cad622c49fdd48fa57695768349)
(k 9 14 0x9f13e9d166992a68b9259193f4ad37bb88dacc95a6c95a4e9e4deda48d35a2ac44c92e45d6622d3ebd07d444714f89f9587d156891662a337a7937aca458a0e63692322c6d3385547a4455a36a2cad6213eaa95d95d3c3491b23c4faad236326aa8a3e50657591ae4fa57454cb0c30c55e9f2312261c952b9f8c32a7251565ec8c8ccae6e2449f4465eeb1552ed3e1029f4d8a326c28d224da648d176877389d2830b13b17133230ea4da7c4d90626d23630da544fa27e82bb1372b58873a0c4d9d69f13f2b5e89f122b113ec512b3282ea7d1e9961c9c4d9274fd8628cbd13a2cc9348ac4aca7e4d6eab4aa2a2dfc28dce22d7a1029127563a96b8e7136bfac5761af7f13f3750c6b9876f24b5b24e97c2c930ed4d956bbb193f30c61aaf752c2558e7acd756918691d1656505255249fdd492d7488da497a4f512464ed16ab3b))
(br 99
(k 8 13 0x26c5492b5ca349a9369325624525898bb2dea7d550e44d1a28f2722ea94cb9c8f8a94aca0a6e4e49441c9c9b73a7c4d43ad25225d6224d549b0a820ca2ccda28cea9109f4da1451a35825b5594a93b0ba66cea1b4c6564e3352b23693553d3da8a83270fa4bcea9b15926e6a47e821b52b5267a8d5089b27c3ba44a892f4d96393acc2fa3ea34cb0c4653524cbb51c49a0d4e1448ca3c4eea2d711ab90e2874f8835487d4ac4fae51313e875195f27c4fa3c339af4f13f2f4daf453843cd54229e97ced3626e7f087a3d3c5d9232f47e26ab)
(br 83
(k 8 15 0x4fca78c526e7725048a949b9dc644f69e235439b89bdbc43cfe6a2f53f16252981d0aea4ecdb371165ea77358c8b389d9dc645e8fe295a74f11b9fa6e4a2fe9f27a23446a8b3da8a6b4f232236c3a8a6b3f91b5c9aa772f13f618eb55c28587714f9411a73526aa7c6c5bd1e1ecff4b232a18a7a3e6b3f6b89bb5c59cee8f1713b9b92f6988f315961bc7f2a32f598478fc9191e5726e9da461b537619bc2967b176b93750d3d2d6a9a7653e46d7132768c352a4483aa85724a509b4c50fe9f91e23e5ebd0de97a957632c9ba8ac326e23d864ed66f326e658c3599a7550a56588d9d8f64db5c48a1a34d024fd7214d1947aed3e13b6baf4a0a32a51ae698c165ac68f271565c8c12ec5466a912e6b232c4893ec3a296b15361aec489869f51e4e2f421d7b191865ed3c9b9722764ea78b9ac8b1a2cf461a25af1f)
(br 139
(k 7 11 0x186a4956910cb45848a94cb4784647f3f14f5288b5e9867f09d8d9bd6614b5d29e47d2d26d7050b0cab17161acd2234e8e971f627b273ad664eda614b2765860ac42953a9bacc92a6a22e7ab928647af5ae1965fce7372829aa7ab913f59996ab13529522428f214b3545a3d869f)
(k 9 15 0x62c1fd4a8f26c88892a84eb5511e5152fb88fbb18b9112a5aaa44b189b24d6222d4a26d432b28213725a794f11f59618a3cd4a8a832f8992b226bd30e8a4ad2f9daac88a168985257289d3c5cd64a7a7f3b9291326ec38c848c4d11978bd0c54f9599595baac9462a643789147b0e4eb327eaf9552cc4fd375b2c2a0cac8d973430773f93f379389fcac9ba1b27ac9371415c9872b2fa3c8c3a8c9e8a27c8327e8ca5e9b9daec4587d52891cdd86264a55e821d4abb30c5293ab32569321a294b39b927a293b5f37893a7ac32649aa6f2513a49e8a166c3162bb14abd9b9254f5735f1419b8a355c5dd1e5639e4a1f4a330e4f6f3f8c32f2a0cdc5066e9ac644a935af8da4dcfa42d6fa08c34cc9c9d9354f64e4ec774f6ae2f66f25478295873717aa091161cac43532a090d46587271721cd332310d2744eae64e2f52b10b95ae6ae465412b73d9bc953e49d4d5253d12361559a8adeade8c8cd748ca4628cfa458c34cdacaf965c4b225be324349ea7ed260692162911867d296a3251ce46525c88c344aca4653f419f85728492a6e22c958da949f91e3f8971fcda24d2a24a9d1fca365ac427b232774b8d9279b92ba28b1515960de9d69acc4f8acc9542155462a26f137a8c9562c128a4fa8227cfa13e9ad05692bb5926b499292534d1b45ae426cfe4b95146c4acdc49d15665c8889fc3fd054a0f2abc34b90e27323d3ebda7b5c4888b21d42284c3102a318637a5d6226f0b176b10959bb0c45ae54a1dc9129448ac532176a55e8659255dc9c9297ad71165dae4294c12a250a92a083ede11ea50e72326e6f289515c4a1504fa24a9126a9ed445c976a11734117647a4aa0a7ac1acb0d3f1f)))))
(br 147
(br 139
(k 9 15 0xa3d34b18b9ac68e26ba52329da6895996d73ace79ed8454e8e404adcfe6a2769a31c75d867b59039d0239ceb5ed867a58d1b54cbc97a2057234e7b6118e63d63c98ea23d6f6da0961464b7ac341a69431f73d2c24fcbd2a7262e4ea35d6f41ace342df2b21747476b2132b6c04ada8e3acc35ed84cc9ce31f0a5e953599e92b2de9ed8495b4ac6d669a51d631f71b1f6c714fc2a7a8c95957e576f28f53a0e044ac40c74b096e496f28094f4aede2f4b750e8f85226a1db6822748114a5e932b339c61a8efb1614f9415b8b1a3bae7a15488962910b14897252f543068fbd256b1e966a50d1d2df4117263cf460cd6b2434a92549ae94a9ac38d1a68592b51dd67da769b69122738d7759478c8ada76d7b48a9d1eb21f6c7256b927ea791e3ed8e53d73619a901182c71aeb9256659ce7d96b4ad4775d867a60519302a1da4a396e4ae225be324ae6b6129e95d669a256a3a949f91f6d256b91f6c72168c84ea96576f54e835d)
(br 149
(br 162
(k 7 13 0x15263a64264b59f6a7a0702296026095d654c353d63692ba4fd4217e995ac57b0cfb8097f216995ac50b0ced15efbc084ab0d835914da7987191e653d7332f67858b4dfe8e0d3aca9aa9254b3aff5dc88b5d7451f3b698096b5be3242d6faad04ada763ce8e2dd351e673dad325bca6a6a452167931d8651c42ebab3202b7a54c5976bd31e826ccae97b472176b4d69e42df761)
(k 9 16 0x52a361847b5cd04102b9a0d342f4be5cc7dae6aa46e7aa6d84a5af658d6faa850b0cb5a82998ea9a5067b591a94f4993eec2475950e78896f508e760c948893292dac50bb4fbace6431cbd28ea91531d04fae4c7afa965ad6fa796b5bc83a76a785a0947147b798e42e6f2524a4de8256ed71dac8a5a8e5497b59474a98a97697ba390b41d1bb7d06aa2c741202598e740b0a58d7a3ed53599e95b3ac5490763aa74113a56e6f5910da7d869b811473ad5b4d473d36224dd9518e89aa7811a62de6ea50bd3991f4fae68227e41edea3a94b917fa0a8f4d16f529475ccd53db095330341536322cd5333b371225de8e51edf251825c9079bcf489a17352165c91f63a6f4dacd74606de4890b6096f58892d74fa4ed0d12b1b13eb920ec7618acc4461b229127b61236b14c8992c660d4c679cf1b18b4f8998d8d7b7a7447ce646d61bd98d4fae48db1e824fd4d24a54c8d98f8d5bf0aa6d069e31d1b4d5f769))
(br 154
(br 162
(k 7 11 0x11356425532528c129ca5acc04254bfd66025fcade248fda7522b66b9e7892ce3ed0657d64b132a4a8f35e94a99bcd44c4979626265e66e20313cb97959d365f8d75e69f4135248efe2276f79913a390d2960361)
(k 9 16 0x539017dd846556d948998891329c48a64fbb08751f6a11327dd84899da39e4ac1ac9b4aa84cc049eaaac1acef44f553b099b684abc0561ace94638fb4052a39cf3548ed24a76e247d99e51444338ae39ac4b08ed4370ba913263e54ca952589543991e86937435666552a3ed8fa54895f4a49b93f8911e4a97a549544aa6e4f88fa794e35caf25533a5528d731c7dca489d4cbf850c94addacfbcc8c33cd4129f120b6f3b518e5e55ba991f94e542655786858e4b3713254c34c7c48a130463e153dcc8554a72bbd11fccaf266579b7a5213f25a985ebed8fa5acd44589612f72a494a9528812a444d86a09f76d1ce549622fd3291132a090b60d64da5552527a88a836d1112c636a510286d644f682b9de85890d4ca449e9f6a52c2b918359d2da494ac25875210b44952bd17a60a3450ac295282b09a4408f35e906da09585d842571247f2b51489134f429d036124b5329eb0a833713258943295291313f1158489d057224a89913e0913d0b0458e6e63aa658cc79291f9e977bcd44cea7b410899b98ea9c06b35d))
(br 169
(k 8 12 0xa12c2ae929a8ac44c853d856281107618c332d6246dce7714e578bb50d62951d66b9ce0af5dbcce717e5dc2c83bae7e9f1ce2fd0b23ab9314505e6859cebb9faa46191324b0b678a75444f92ed71064791b1edaeaf28292941516a2cf13e1cd4e23d5ebb79852b0c3597ea31464955e9b28692a6ebb7389f2ec4f92ed7202bf75af4b18cf6996b3b636516462662628f1b4edcec7226b38479b90d44d37a795d564798f37394caeab2a89be4a33cd70e6e73ad8642ceb2fc79986af22685b9d321bc9f2c233ccb27e322bceea7bcd4eb3)
(br 159
(k 9 18 0x2c2929514892e51d4eb11d69d252a1264475d634d6244d9e42dce810a330dd6304b1699ce7716239d7660a5420c768b1c1e6e5063e3151ebb17692cec94a6de6505ce0ae5c91ec334ca1a824f6be2065e23e3e92a46bb7d88fb0cbf26e2c7077d9cebb18a5f96ed317ecf858a714253b0c51ae450d62bf13a2e58628cc3ae8a3a08c3a789d92addd69f16e35c36a7a91a7ca0c758635c4091ef33eceb418af2245899e950ca8da521f502a525247a7c91a9d7646d2344c46de691a2646d0d2e48a3eceb17e3c759ce870bf3f8fb579c4799f76317667c2d362bccf2fc5a559de9595071a194b9428a0d868b7b1d70d53c799d69f1e65fc8d46bd1d62de2627cf3a79415a4a096f7994c7595179a266f92892bcd1b1e71319f0b3ad8628aaf23a2457eeb17ad70bf85b9c5bb4d3213e47adc5ba768721ac3539412ecb7c945da9c8dabdf6b323631e506c6a6b0e764dd3b738bd8bac32768720e9ea7c6197b237d8c32de26c728a49492ad65169a8128b9114f0113a41e8ab1b498153e3220ea6a3a41e7b81ac9bd5f473d65191d73d13f2528e5d9e74da88873ac5b9669d22683ae47db1cb7a9eb49471776d556a31b2e65cd678985bc1eaa3ae325ae9f451765ec9f5190b59cde82a9)
(k 9 15 0x3acb12865236329cc91dc0ad35528eaad84a19435871a277022bc75d0e3a42c40e056992d64b08eb4e93bc08ebb4d34b68eb91925af8d75b6b2a68eb39c7398eed22248a6483a9e761d6b5a9b6d1d759a1892b9ca6c2c5b966eba3d4427e162bcbd2e43eac4739d6a1618c313a285862057a25562eb538b0c2c80942a8e3ca6dee9e15eacc047398619c792bd6f6116b6b96bac947a6d45334529a9d85db0e8a514a8b3c61b4e0e177458994d4ec53d6e34eb34514f377589da36c3276bb1a71317630d3e15f61cf64627e76fb63d9ca39a64ed372b24cd14a2a8ea8ad2286b34d8594717f0b52c5dd0c5357661cedce296d383880c2c3ea8e7b0814ea7ca3a346ba9e27d3253ac480976c3758c356cfb24a88ceca2a6f432825053789941a19259d91f495f6af10b9489b4ed0b13efb338f3282fb57d8c94885a0511b09e425441b6885ca5413494127729ac8a72248ce047dd8541a2b0489ac247e52565419bd457a09fb18b75d9cf3b1ce28ee7a28d339e831327a2453b28a9da7e0e5062692bed8f5d))))))
(br 141
(br 84
(k 8 15 0x12b27e92d5444ed2509693aee3352564893f58917b89718c98180cf427ae71e73f4af024f6d226e53afd07759171ce9128439f0e55a04839ceb11e6738eb41d636930258dd6764f492a7b691e775a7d2469aa651e6a33e7e758b91d65ccae9e39ca39572b8e8e74fd179d91d1db750bb8e9b4798f354e2624d3d2963a758e73ce7641226799d631cbf8e8e72ecf39da0434e26758738e9074fe76b113f678af5993b5d98e65a870244c53f265f11795a2c79a2f2523e3ce7e39e2f3bb4d049e94f9593b4ff224d52f1f73db899517a48a648eac4205f63ccb1538914ae9f711f6a7e4692176a78c9133cc31e9eab17e99176a58085f99e97cfc73892624be458cf50cac4def22f8af4594335a0d148f867cfe4a15e919a913a79412932f12279cd4868cf39cc79ac4ca7a82a5a28b5a8ee73ce76122bf41dd751)
(br 165
(k 7 12 0xcf2bee719e739ae4ecd71cea1d166a952165ca0e514a493ba8b0dcf0d23e44ca2aec61caca0c75ce14ac326aaf29c096de80a86ab29e54dce83a6dae494b6aa3531af3f186a2cd46ba3aa2d259ebd1860af0ba78c39793f10b9f9dca7216a4cdca9a6b476792f35d5eb3135698afb0df64ed238393b44cafd949ac35cec727aa0935b689aaac9aa82c3b19254f49ed063a1a6d79d92518e50daf414f69f17)
(br 93
(k 8 14 0x9db9c8cc7c7dcbc45851b9d0e85913514a39bcfc7d8a7295ae226269d8a52268b3514e506c641e3a26e762068b49040b9d7a22c2fcda9111661a4a7d26a929d562445355c8e741d430d1ae9d8d75167e30d45a49192cf6921751186538f4608d73eca7528d3a52da348a1489b4738fb33961a1927459a8498fa50b0c8b29e1a950fb6787db3e7e35e6e3cc9abed4129e5e5facc41d366287da6d7224c7dcd542c709ea9259e86254c77da0ec3b18c341e26315418e8d3126a0c649ad0e8b2b)
(br 66
(k 8 15 0x89cfc83d4d490cf182bf9f929a9885b5d37a4acc3cd1d1f4a3afd019f883ceea61846ba0501a4af4a4925526765145ed266f0d085cee92156d39e8a7c2c9ea34d3a0c5c6797e3ad4faf8ab69a332b156538c7284a7292b9868d7106b929e5f9ceab19e35ce79f89ba4a957a17ac0aeab4d0450d2fb48c3bad24b8b3230e7e50ed33d8b8b915743466560cf2f53cc71ae89a16cf12f69a32a713785afd67932c28092f63aa650d2f958c725ea1cae52928f32c31728669cae7a4ec599e753a890b234bcdc41ed845ea7633d4b01136a1a8479d4693a52a235c8d4650d14e35d1d5591d51cfc6b88146d257a4649bd253f161a490b9fb3c75afd6641cbf959652ea67d244ee9230d1b6d23aa0859a9692d357e2f6f)
(k 9 16 0xe71cf3f20f531cf491499d9559b91da2c34579423ccc54651686941555454acac49676172d33167a2848d25683171e61f467c8ca4c349dd3c91a9f5f2776d4d95f39ca4a7b6d468bf33e164954162af46b90b2fc8ccbea60ff4f33cbfa49512aa6f6a25523aa7e346d24a8fdd48c88cb5d164754753102d28dabad257a4bcaf33cbf08b6baf461b4a35cda959a8a3cd44466b5524a9ad448e9d6a7d261a35cc333cbf958499a662cf46292669d0454e16af98a33da749277358b8cf1699aaaa30ce7a4c34618ab29cee33d023153545c5c468892468d5387f4c9261068b4ed46bd26aa09a520eda55702504d23e93548a54c36f15e6786d53c8395e951cea7a2e1a4dc6ba9f531ce979019bd257a196af2fe5658495a3b6924a9ad8c8597b758b91742c8bd3c6ba17375983bb5caaa4a4eea239ccfa4c346ba7697963116d79a90b8689ab7a5523a3d1b49ddd692bd19e35e5e2fd0d9bacc7997f2b0d7858a4daca56996d58e6b17b791d29f370e7a48d7a791d9baf49490b9bacc255195797f2b1414eda685c5f0273)))))
(br 162
(k 7 9 0x44c5e932302bda7c8cae8c0c8e9f2b0bd9d8c3216a4af6525bd0d44e570713b8396b948c3475199596b27ea8d3d4791afc9f8c3a493f8c89917ab728ebf9194153cc4aa5351415bc66573727e2f52b2824c95154abc5ea56b789859b0e3a2de472f)
(k 9 15 0x15348ca0cac86a6a536575715d94935918c0d045ec8e574f2830717247aa635c57c767635c1e51e34d571d9e8971812956e21ab7af9fc5b97aaf16e2cc933053a15eb75ca7caca92586b74f958b10c1d289faeae46b93ea3aae6a53c1732b5baae27a9d65935a7a7e471710b13b175b861a56b735efe44d071ae8ec5d1e51d0716248c5d5e35c9ec5d2ba7cdc599255ea0e257114651d578b4911aecad352ba91d256e316b72929119795ac69f232a0b5ca6c762f2f0b1216bd16e4298729d769f94947113aeade5616f290b72f64b131325e8ab27d4e1374ba7c8c2953a24a4cadeba2c2b7a0891ade9f2b6b85ea56c31861865652d66302615754b5e8a724abd2e552b717a50656d79b8b730ca09358c89f2ee530b16e5e855aa4a8af6d668d862144fdbca9a7c8cae861146acd7492aa56e16f6f61cad7e35c6121492a82bb16e61d2c889135e92a2bd675d0ab5797e5056ea99793d4944f96ea39bd524a49b49ee34c36f1a65e8ab27ede8528227e4a5253d9796335e6b5d26e35cc347961979231571d24b4726a91a7d6f4b15e4faa62f3f)))))))),
    (br 136
(br 134
(br 129
(k 8 12 0xbb24e59a744ad275fa64669354f932b52be14d0e27d6a3e92553ae44c97e57d5925627c8daa89f21e4b515cbb45450a4a844d34255ae1c53e695a8215366313e83cec4950a875c927534ac8a329d0a4ad44ba99a1b523354cb0c5f9ce4a84fb9d6a39d3a18f5906561a4463b35325652b2a34f3bc42afd72ab0f254555449022555124e6bd549786142d2a3ce54aa1199aa9c9aa6c4aaeaaa8b4a8906da2bf752ea6a56b4d1862ecc32feea1664b513e8d72a218e8592d5446cd57252c9593f51eea92d445ad36b2bd1632769b8d7bad643288a30ecb5d928c313299933b29d4baa546b9279fa66a1c96a25746bdd46b9d44ec946ba4eb5a69a52d446daeb686d5cdd4d295f3686d5cd466ab1)
(br 128
(k 6 10 0x7515e8b9358589fdd4b6cd44b64f5575af4369652dcca16f751b52d3a9514292d4aa6435d7a2f4ea52d327387d3365a9aad45ba169d)
(k 9 13 0x61caca8c8d171ae698d71cf2525755a8c4c4ea3a574d7a698551cc0d56a30b0d724f0b24e95b9ea31b2ea39c5529a695a93b2124e5948da89a68b95d16a55d345c96b5116a459a665afcb29515aade17331332e5562e5622d4991464baf49faac5aaaab15f94b07721e3f3f1324757a58c9d3e08b5a69ea3cccaa93255551a3c9caaa8e53e4f3f5bbacb790b5e9235b88bac492a6abd09f5f93b5dade962cc59a649f132cf0c6d1dd65462655646bd302a88bbaa8bd4aa6a2fcbb5aac64e4fc9faa6a5dd569132a7a6b5524626d855567616a58ced35bc955b5855cdcaa9ae24d773b24f43a7d46360ab552ba22d5685106a392722eaa9d13e2ed5644d6eb5908c713f231764cb3c9193a2ed6a4cadc8d89daee5e51c57aecf62eb6d24b592e6a649d234faf65aef29e35d51999379089f2f4b6ac65a16e58cb44cccc4fe9e2ecb1999d6ca4fcb92a33328f21267750bb99d950a49c5ec845ecb4caa4230c2196d74739876930a76927be8d73bc9f3b4e70eeb13ad444f9333a8459f48c9a7522f43a97a7133a2ae9475d47025cd356a5754b17b331d66a586b4aba2eeb32d17b211519993f908bb30e5b750b1998a7aeca1936c396d9449d51618932c576b54a93b50c9bd344cd4463d2c50d8634d6a4ec8457e4e3ae433f069ad45e8bd4a93a55ca81558695b692252c55accb6ab07)))
(br 128
(br 154
(k 8 14 0x14ec723d5314693cdc4dd4ef30ca818af4a8cb4ccb379a16ab1139691793b3c13eeb3a88f46adc96a06262b6c551a40cf313ee7488af227952eb311ce914ab1428d022643a98a410fb9691a55b684fdd7758e85598f5d1337598af47d97a5b8bf31ea61549519ec717b534791318e919b84dd744dc5479cb556ad17a2f4bacdcaed4cab98ad4b08a9f54aa5948bd874a35d6a4cd3726e999612ac4ba512a8195447ad6a213761c0c73ac2a9cceeaa5)
(k 9 17 0xb70ba7923a46cf2a52b41f69a9d09f52a248aa061331522499a06455667327a659b861a9636264c32158e315554e89fb3ca8b0c2dc9ea7cb339d4c4b4854cb1f0a4511740d1a5358a4753d0b465175a6a7a4f76a32e142cc8d9ee654a554a56653a5908ba3d3e31426566c77388f15562a4489234ba8af8aa6586166aaa659e6d0ca3a90a27b154691523a9123a856293d5b4456da2d16e638c795c7496862cb6c239d15aca447d4c8b34dc93d5440d17bab1b4d22e59995c691b4ceeb3d528b71715bd3473aab2d4ea04639434feca13699ba89918e26c3ea659e55cac5989967cfc639e753968ab216a8b0c73d4c5dcfca0893cc532c7aa94327495da49992bb4e942df336290385abf752768fd44b09316395f9faa72da6a5418e81656d23aeea1d7759893f3aeb226e63aa2b0cac98aeb3f1af53969754b41f489ba9d4479122a7752ea5540a942ab2a5449bbaa5a95a68fb236978a731c5aafe62654a5a8c0cb08cf9b94135c9dd3e363ed563ed8f3f13f98927c6aea2665b53aa98154447537750e24cad4819435450b55039a15321fc9b2dd125d53f40a967abd25a40cad988b31b41691aad8a839e63532ac076621146daca6447951449313eaf56a18e4e9156517e8d256938fa2ae62bd428ab18e85ab49d175184a99c6621c4fabd1864e97a8125a0b6b231cc32ae623ea6466a352b5d))
(br 129
(br 88
(k 9 17 0x61495505311952a9414c54b6d1ae564da26ebb4ac54a1a76558b9a991e50cefb2893a3d2a1168f2756a595335bc9dd4d4a2ae322fc6187a952dea9a9447ad6824ac93a5495aa6a5a8d744c4ab5d8a76588f4dd862744ddd4ea1775317661cdd4a22cb1a6ebd26255a6e4ea556b4d2ea2e6ba6242e9861851a8111bd69b4ace14368bf46d762a23c5e9c49d5a845b0c5d8d3618d7e09a5d6a05852de9993ba9d754b3d0555c965504a7d4c546a68f2acb22b2a0ae42466e565415ceb4da454c34f4b1a2765172bad04b18da8a93b506ebad4093113e9d2ac73a4e53c73996fa17e65b7ae4699632766234c9dac95134d7353ae8b9172c399c8b2625ccfc23daf515ec94479569d937698555e89f21c59a2d7253d5f15753d864fea6afdf44d91e4393e751579b963a9c949b93d8dd4453d765a9473b6b93727e4cb0d3b3bc65a7e4e35c47b0c43abeb97388f24ce71a65ca5c65a7e2e45c8317a9f1cead26ebe94f92aa224676d72ea27c9224676a8d1d4e244ad27e8d93f9295d9daa2d71ae4088b4cd22bb1729dcad7f35)
(br 94
(k 9 16 0x52aeb5130b414c4a08b9a8898dc6ea0b39524e90c25590b27d18ebacc52a4c461a62b92ac6bb0b5352898a3cab5ad745f8c74db2a2af3aba8831ae42e635313ec714a98aaca9a5eafae6ba35cbc8cf6326e5583d18e89e28ef3ac24a1a2eb255ca988333d8c6ba2cb7cfe822825fae46b973531866bcdcab1124f932c7a8c944c5ae314a1a4a62d4d0222c9b136bb1f6c3186bf0ab6124e9294f99a6353478d7494c51ae61a8e2948b398711e51eb51ae95a63759b8eb187172fd5630c9b287094c44c6ea753144dabb2563d3491a669586b95495a370915653ae4505deb6cc6ea11e8bb0c639769b186b96286b9374fc241b7535918e6bae64a4dc449af091ae5526f59237315a92f26ebb3ac83b0c26ea627d72506361fe6ed752cf490a4a49cd73a8c3628c714ed72566bc4c519372711644cc32c91335d0230c8f3ce54aa1276bd4c5d94f50daf1b24e6197f6bcdd4a29c4298e7689f4dd4e4ad8645d449191b4be9f3d143539f6168d72fc8e49c418eac73dd04879ae54c752157f255c8d729e9bc6c5bec68d94351ea3272c662c6fa8cbeda2546b9542a9b493ad48d9164c8991d4c513738ad6fa29c8b5c8bf29c992e6c38d0aa3696a276bfda90bb0da455927388ef46adb5d13d778a7c6c6bafe1630d8a5bedb75989615d48b27aa69279893d49f0253537baad3632829ea62c0aeab4cfeb3550c22acbb28ea3408d7136c74a83557489dd4ba8da411ae52c83137bdcc96322ed253c9bba956da6f46bad426caa3695b5556b690d72fd1e63d74639ae23cc74a93731d3375989371162d4999bb5ca9a6f271866bc5d4a754d714b5122e9397112e9427e426d1dea794727d8e5fdd40e28d2046a31cca52d757335)
(br 85
(k 9 16 0x1314eca7b14116752449f599d6b915a2869729f4729e9dcde1679aec4a94a1fe6a1d49f5a9434ac53d356d257590774f93f95d3caaa57130a54a8a59acc58a545332a35d29eaca635549492875496ab0926e98a4aed0eaae87527e6ab510a48a9d7229e8f0c5264cf470ae4ca445465e9f93351e9f2b6192f12f9ba870908b9593d8493761d8c9b8b550e7e9793f312ba4ad64778b90cf371163dcacee4fd4353d3d76e707f7da4a25532485338495d496263ecaea66625544da649ba7425533311224dcedda2449b26aa8a6586c729e3f90618d221fca1ae55a30c5ca3c19d87472b44d5869120d4e26444dcead63899b0c61a452e32c62972e7122ed1022067a262c5469a665d2529e9dcfc899a8cd8cb0d3f1726a27d2ba7ab22661229c915c832d75359893121245d3c73d9c45a1caa9029acde162e49b7688522c9aa2aaaa442f8999b89997cad86bf)
(br 97
(br 76
(br 79
(k 5 9 0x1c4311b45f94f3520e9517e938d329e6e34ca3a9a0441e6e7317e8a9311b56a4aa3c9a946c7)
(k 6 12 0xc723c23ca7295a623c47c964e4de164dea22fca711e53947311a6a59ab5c26abf9b8a38d8a363cac54e9e1ccfe20498a6ea52cd1ef309e0c57e26d1e1b5270fe46cd54e4d53f5188f5749bcd54a91))
(k 9 13 0x29c47a6a9f06a3289f29c8d9a92542a44538eb468a340a5428897598bb1649bbcc3188523cd25f5254ed0232d1a91538bf17e45c519b8bfa9a044dd7e939cc48a3d3e2fc39a368d51b144f89513e79079a9944ed4789ab5ca31ae971073c8459c4769e4e61751e9f9b84aa4ed745cbf8dad48b8b54b93b494aaa344ed22c50c546d4492c9c3692246cd54e1f4ed26a815188518d3b08733d1c31cac31e769127ef34d8c724e9abcc3696a8727a3ed4b22e6b1736e42d25a796649c9fa366b3b4fae46ba4e8b8d741cb9bcc9ec5c319e69da2f8b14b79dbd7227c379ce49d3e97a0449d3e7312e65d63798fb45d3e314d348a3ea611e3fbcc3991f4d1357988ccfcc64fc8fa694f25676d729a9dc9c18cf34ee7a5feaa49d3fa6c1c4fe9a34d3f9e95b4841cd3f755a66b179b89b45c4794faa8a78ff759eb5c205179e93b9aa9e36a5))
(k 9 17 0x54ca32b49292e27d1b51ae49aa365a88f2448311f316289327c4698d1710a98a4a26e6a875ca9c5293223c9b0fb3aa2e9f22e545554d4ea931f6859254da1d72b3122af8ad3189d8b8d7a69554c4ea2449d4386ba8c5c91ead468aadc55d146814c85b26c498c5a99ccae97284a4e9d1224e972494a74ca04a5a2e4d64e8f4fafc4d8ea0ea7f4f82e98ca8a6a75499211372524b5524692cf498a4f354384a8ee43a949aa424950eb99b8b954caaa6a752123aa7c5c8ea9308a4a8a1a17534dd4a874095f5c49893150eaa4be7a8713d8493798a4e36bb0ea15f5cc953626d3a5189b254174d63fab45ca750e26cad106a3469312ab271154dab4a34c835afc29f5f92ae44d972ad4fb1c26ca75c8d7468c524a48d5f2367a45d279a95f3bc8fc588b3bedeb9172539276999611677a057753172659272e576116c51fd673726a5d8b553eab1b5283345db16a68119a5a866acc66b150239cdc93917245669d14e6b96626d768f0b53caa228e7e4d56f24b0b4584d9e473c95175992327e4da1f251f498a2d7643d37136e7116d7102b353ae53e05308e9ba2d3e1f52eb90d723d725ab4c4d89f6b93b6996a53d8aa721e2d49a9170b1167126d72494a745d8ab31de839259b89b40a3626d1ebb499271a665ad4ad13665acd32f310e4794e49d3e204a527d662cd9625e9d92f98a64255324f8954ed0ead0994888d4da9d8e26c4dab49387d25493a066e27aef8da957627c9913a93a1c4ea6d7e25c870c64d9553aa7c9787573a0e4961e9314a92893bcd76a711e4387545d3e39c9145d26b32aa0d69b20d1a29f254f95d2a3554552549b1c929095543acc5594ed261d50e1075546afd72ed)))))
(br 131
(br 99
(k 7 13 0xfb2644faec5785cd0df622cad29c4ed5a4557253bed36254215723352a9b5d8bb48d462e44cd751d15b5589b3c4d89da6df613b6793e9b5d89b55626bd0912362a2429b4289b12742d557a2459a27ca313e8d0832aaf52a2144f9069513b53c5532c3112177753a889986651a675b285534c90b16aa26422d32c32ee2ab7)
(br 94
(k 8 13 0x34b5d2bad2d341d6ea62cb452c8552cf451a4e96d542952e2dca5458eb51d4c34b212663ae9628c9793d351d1e64ba973d5289749d8a5d461cf50ab90fa9689fd750a2664cf4b5d10fd2d34d2cf54a071a69f4a55a8bb628a1c84aecb420642a5566ab2913f8e89b52e4e4fd4b968f32c2bb9d8af12e45b0cbb998a0d74b0cb51d2824fe5b55899411e667c8467cce1626df68f25aa6a7a6952b16f3d528f35a9211df2dba9212bc90a96ab37)
(br 139
(k 7 11 0x336962da8b99adca725a90abca78c589a4c90bec2b4a513d94921536a6cd29612e65b29334f54ab95bbac6b895a945a8f67713375929aca268b5b90944d9e2268b1d68aa0562d314e758b727ea54b8eb3ed2b3b88f27e47b5c47a76831a6a1caca6a451629494d0ca3c652a242eb1f6a1cfd3ec3)
(k 9 18 0x54c2ee772913b5dcdc69c8c9dc2475d2c5da6e97a531518a2be52204bb575729bcb42ede61e6bb528bb2e59e45467d55632716a4c909cc85aae70a426e22dd41408b296ab916a9d4a6ba14abb266b722aa32c496a962969a4b5412beb8cf4a5d37164b54b2bb41b79235054db0ae45be2a53667291a65f8f3579339490f2bd7243d0353115664da2bc61c550fb889940cdc368b74092d426ba9d45927314969d78b24e8a9554b541535036119e9d17e6194b49d7230d024ed4c75a7687ca4454da456e24b52740cdd3e33496ac4a6903532aa879432be672913e5792d49d87370b157a752b2b14a34e6e4ee523ccb75c875add3a2ec699155dac475a264dd76b7778c34dc73bbd2a28cf31e72722a93a5f531e6af8619e47d5a8c339d8a4b5153a92752ae4aea5e30e4e28ea6454d73ed728f1d69d0bb5290a3ac4ad353d4b56a1cf2d6297329f0f29f2db28a78b9a1946bb2bc57adcbf2167db0cd78aca47991642d87374fcfc5d853ae4a7a74a7cdd6e297096789eaea851869eabb1533426d86c523a6793f1e475c247d29d6e3cc7daab614a5375d941246a0d349fa469bcf51d29e34c8e3dd558662a941d56e9d408bb1725d9cea50fa26ca22d45aab49d3a853ae50229f1546891ccd41474699773d133a9a535d1ae9bd554ab708eae499a96b72bd4a4eb3c4288f5a92350467cdd4ac3458b942cfb176a31ae49c93a9576f30ea2e5e63cd76504b58594b2ee46b70a55cb3ca6a6e27aa529ab5cc88d2aa9ba94b52395ec34f8cd2169f2ba62a945689d4dd5ecf0cf528af24eb52048d1f6ae8afaaa965215c469cc81a989f2d46ba951e33d2d9bb0d2b21))))
(br 125
(br 99
(br 94
(k 6 9 0xc544c4693e9ab0c5555a4fae4234958492d8988d5ca1c11b813092d43d33398aaa36ba20c98a7e96af276848ad27c91bbe9e262558d48da668327699d4e7e33c4acee1e4ac98c3ca7a473346e8e9b)
(k 8 18 0x792449512e9d2124a92e23c85244aca54b686d484d21445341ab5362e4b34e9d4348ae1a4e24790a4b94e4892d4a93a810834d8cd23c8aaca59ce60a333a7a6d5a1229b10a9d136955993528641a6d4e27491579ec4a89d26eee26c9d21e95b28ad2bcf646d21a0841ae42565a8aab5ce8726a569332455e15ead22ab976a345995e254a7348b312aaf29eca4ecb329caf3d92da092d4c48babdda334b3136af73a64a7a622874f137090694dcec4ecc439abd9e212b94c5ce9f23e4f499cfec64b6b209f331471fa7856c7c46cce12235592874f578912b4a7d55478988d26c99a666213698ab426d5a951134a9029aa644a90a26d0226cea9d6789b4b4af76aac5da564d515488af29d1a1544ad3632a044d8ba9113e8d23690a157228d150b325cac36a6a9126a830898a92596a7d32c3))
(br 94
(k 8 16 0x20c97109758a325e5a56e36b30ab23d37849414dca9cbe5a55d378daeca38849d69f61897bbc9ea429f5dc7ca3a764f6624c5e651dd60a6a1cdd1b1368f13eeb25647cc5770f04fa5d864b51b4d4c559c5c9889ecae124c5558d87314e8b90e2b52655d4c9d9ec56d0494a7e5a49430c6c8b93f292add643c9326a38c5d2f599350e31f0e32f6193727c9b93f0f15661c7c43839a3689628872c489389372f5dabc4b972173513892924292d355585857ae445a3c92ca495a7e53a8f1b4d84ce4aaaae5294dc4dc6e864dc39c6c4deda1d5732d14789cce6acf)
(br 154
(k 9 15 0x2ba2be2a4852d4b94fa5ae44bb1446e622acb1a7aec2957658c75c6c6194b2919a8f15e7592b4baae2e770935891b0a3b119a4fe9f8515a4dd224ccb48da4d9e0ce96b3ca72be5e2e44bb0c46d22cf1a64bac62e244bb28c52c8515091a7ccdceb316216658c5d2e25c9126496a76b112e3363699a959e47c51c4c5da2ecd0cd4b9474f73848c5c8fbac8fced4e8114a4c8bb12f0b5590b1a717588a72bc55a9ec514a98aedce14acd12331176aa92d95d3d9e8b0bb678a5d8d861dc8ba3f63669d650d4b5566228caf1469fc5499a7e4bd2bab90ea394ebb0bb8a89b90df44ad9a1ccbb899d62ee631b558673528919a4ba2a2ee434f05566ab52b9b8e7243950adca95496db461cc4a5949134c499d3ca7bbc95a9f2f29e30f0b1fa9a548b8b126c4cb0c579876d19e235864dcc46195e910b17789d9d59e8fae62a314b190b33e9e2be76b91ce26f63619d61ce76a590862c5c57db42bd329113f136cfa79869dae65a9f)
(br 149
(k 8 12 0x216bb2aeab0934d87f529864fd592669fd3d3155899ae566e717258a2e136b92c50243c3fd7c87c2c9db4caca13515991b2c661a62bb4a842a6c9baac5c936bb137858fe6991b4dacc5cac516cf27e2e4a5a7848aadde2ee3e878ef16553d7258a2c95678d32ce2e9721212eb9678d3136cf598b9558ac90f47d47a7ae4eb17255cc576294a8c7d1761a7c2e62e8f8d30ab3ba6c92d448b917436788d12b592662362b4f19b317395123e97a7cb3618b91dc4b9768b1729f28646d375da5562af)
(br 139
(k 7 12 0x21e8d8a7c555eb91e64f91b528b922aaf678cc9b5851d68ad7452a05621dc8961b4ca68e73f88aac5a75f057bcd264c8b94f94a46caf559474b49ea444a6b29084596a7d86c50ed39d5e3b4cb558af32d625b4d32443162a9f61a34576c633c53ec656abe2a2c4cb172cf8794f17266a9f159fa3743)
(k 9 15 0xf333c9889b454976794639d4e24475558f324d3b2ad5eb921211f0f46ceb5897120456a55564b442ae455ad498ac526495374bc9bd2c85cfd0f2631b52aec579ce55b14679d64f484cde2a4c61e31467ae65a2469da5acf2a262c7ca79da1a6bb589294ed9f0f15f2f9fa7c9ba964c62a2bab9163318792f48c67cde5a21d3129c9ecde362369b2ab0b2629db4c216675113a4c9235290b5593158bbc4e9321a50b5285cbcd3e2bb313ad3b58c3caaa6627d5f2f10b98a5a99b9e7e3b48dac45da5a99b9c7395f2f09f798eb4ed630fa9acc39ca7a4c67a9428ceaab5c96a2e49b94f5ca4ca7a6e4dceea55d98a176ef2aa42576e704dae54a3353acf4587539c24cea2e96a62a143aa1e9d1264d8ef55ab462a1634c9ea6e7f1ce9b3494d49497d75724ed2f3ccc339cf2a559887a4a186e71cf4faaae4619414bd4d1ce77cf455c957633e1e3bc4121e3a95c73d7c83aaa9443d669d083738e761b15025441d6db2d0d2669024690f2ed4b5d176568e7a1ab639ccfa7d3473875678e730ccf52d552a1365693752b3c5daac173638fb0ceb03aae4af739564dcaf678c561d3c439869bced3f21))))))
(br 133
(br 94
(k 8 15 0x1272372126693aab5308f99a4f5d2824de5626f752a325a99855d447c96bb0924a8e937151928abaedbc40a63632a69bd2d76177315184badca59555466e4251e94aec495319ba525cacc98a6e1e4249b9f93b29f1d1773513653d324c4a55ad5636ef0d77789bb5d1e11f274b9378789bc9d3e54d3f21f2126e4c6c64dea29fc9c87a6f335bbcc7794d2775d1256bc842ad2c98ccc4396751d7e22d6f3f5588fa952511755117355c85ad5636243355548f935a8933b19162de7f5d949254c49993177d3c92a7c8ecfd2715da1c3c2d6865766292afea6eb12b5c96f4792b9b9378d9357798527f4d2a29bc9612cf)
(br 154
(k 7 13 0x8fa948fa568b0675464e8d93739e7eb31336b8bb116b32b59e950bba78c561a4a2ccad4c96a4fd438a856c7e429f1ae45897adc94956bf5992a2d46ba5eb711e5ca5ebf18630ca3976ab9fc7d3eeb14f5d9472e6965042ed4a5d57262a2c4ed4b251726bad6422c425cab176ad314b1a7aba8b19e99172b58a931262a5d049913b5dad636ef)
(br 144
(br 170
(k 7 12 0x1af470b967cfc1af1ba08a35867e89d3ca396f9f8a3a7eab779e72b13e5f86bd4d6e12f3f55846ddf09a0853d8a87adc5bafc4769ecf282d745845aacb73cca55a987431d623ca1ae475a76de4befa51ea725)
(k 8 13 0xb95d45e6de176efbaa945e5dec50c5a1db4759725d4efb78d3a98b9bec94778a1bb6db6114a1e6b9274b7aac7593f5392d443ad2a52c8f176424a0a2edeb0aac3cd6e55967531dea5ca54a13345a94954555a0d2ab4a56a2dc955d4b52a6bec953b5d24e9d8616dea9a9449d3e2973b45ad46199656a54c58f8a0c7c9fbbe9e63476966ab4a4779dba50bb77967952de39d9a266a5d2875aaf2a95172778efc8ad45ab16862d4c531b532fa6298b52aaca389b7994175afab90bfb78cf55aa6bea764b4d))
(br 159
(k 8 14 0x5645da3b6517694931acc541b62a4c4ed1474f2d491d46e22ad3bc2d548e8bb75d34758a54a5775d25298915558ab2dc8e957435f891ae59e21ef344d435d85bbcc2dd73150bb4dd6e13b5567c26568b155455764dce7266cf95a54998eb26f591d662d063a3bc3bf365fdc5291de94a87598a8814549390995a878510a4de2a15acf3b44296a62d3e6252ea3711de95aa9754ac75eb495e1491dc477a569a2faab262c893ba79976154c95ca6bab326e98898d5515678ab658b310ed332dda5ad294c487a871530a8a96aaac9de62d4ab29430e3ea1d3442c74a1d55d69f)
(k 8 13 0x58498a4aa8925aeaeca1a6ea31559bd5c2e49da7a8e4c686534aecc5299d849adc5bafc49ae2bb18a47525abace6f0f1555766292a5e2bb31262bf878972c4aa976b775d2c97a521565ccc6962e68e4c529a190f2e4b8d2c92d5e6f151515d85dd3d298a9418e89559c5fa762e4bf9ba87712cea1e16ab1b10f2ad72628b4cdc9da6e296630926275d2c98c54a0a871b5d8a5bad1b5f8d33ac1e7599ba764253748e870f262a1c54a0c6c87a9e35e1275ccc6156e7985fa9eb775c9d67531564593759946595552c3692ca4ad44295575d5d89f28c6b99e97ab876cdc9baba698efb1aeca19375d947578a892adca89164a9ce4dda6ed0a6ae56e2044f96f3750d764ed7eef878d743c9b9ce4dd9ef31ae67c24a797e878b733e12b30ab6b99e95998cc9db371e667ae479aba9d19e5f98619de6b32a64ea564f2b)))))
(br 132
(br 117
(k 7 12 0x4953144c5ccbc77acc928b0c3d4b210b56b90f408aa9d44094b5f4ed7232cb94ecac5d8a5ae89f2ce973f11a4c94d3a86d23d6a4ad3352c5c5d4852a2a1937255c96f27a9dc3c9ec5cae8b792cbc4d90f92ae4ba92a45d4a5ecd750c95bbe4a81a992525f132faa6941a19473f91b1f2a72326246c5d56093ba94a5acf636bd13e9591f8b9572dc51e3f519f94354495ade5ec3)
(br 115
(br 153
(k 4 7 0xa1aac5d5022ed164ac84a1a26c722e5ba4eb3)
(k 7 9 0x9b47d1709f0a5a1c85764fc4ec854654d51136a589bcfd774359c8c2bd724f57e5c4955d93d8b84d96b3d0b99b8c32ee87559093d30b552aa9563c6c4b5724b62e35c6bd56422b5250ea5455b556384ab1ca8ab727156459554dd5c61d2d6713))
(k 9 15 0x9926626e46bd17a95966b726e27d3759a564dc9095b531719b9025ccad6ed313b32e42ae9252ecae8d39ea94b0d945c93b559589badc5ca369b25f519fb3c2d45acf49eb3c54d3752adda62dc29d6acb0e626485a199e5e96eb316e18cb7a191aab069cf50a27d6a50d2ac36bc5c558990dab5a98b8c5e96172cf25e4f89ba94ad678c72057a1124998f532c2810c549cdd6ebb12a4e96a2b5762ed725f852aec97ae59e2ab711735d14a46c845da056e2863196fa996c2356f630859e87392cdd7aab9587317aaf06d5a897a959ed312752927678c7127372ac4da3c53a057a2d454d4a2b5264fcac4f8a555c7c40cbd6ebb9d84525eb3132c7166b91415593749aec8eaea5c6ca2eb3d5289b214429373aab459a6455a748ea82a5aab3ca08b32ec43b142ceea5d50aa5176b59eaf636ef28e4bd762ec31eaaad1324e92752acc9794bb2941aaae59e2ea2552fa8d745d95b2d0aba9c957a185b2cb45dd7420576a3c9476acaa894ba3d556e655650bd5a9274acb42f4ad4a9855950b5d2862acee95c943a8b74c96a3b55b556b840a94992aa5455a1569bacc81528aea5a92accaf4cb3c57a2ec314a6395595adda713)))
(br 135
(br 119
(k 8 15 0xaf1665d8c7738b52ec5a947a7a8698a6eb979a4c69862abde68d16a34d1d599ce475e699166314d31763a95eb97985caedce9f26e4756635c4db4c3d89e459ce76acd7222c9f0579da4c9483ba2c3ba14975c9372bce647502f313f5ca36e75d8af116bb262e762a94a785b2465be96296768b22a9324698a6d7223c5ad4ca996abf1263a875aa89e9cd4ab97588b1315cbac5cc8d663ac5aab4419024ee6ea55dadc4ec831ed5e25c92adc25c85a99ec8da0dd612e5556eeb498af3cc5797f1b4d8b92365391b228eb4fd4c8dc74216467b5989ba36931e69d82b96b3b49d4c3ec745394a296367b26e1f65247a7d76bd24e5b87f1d498ac24feba45e7b15045c2abb555c8929675d1d6815f8eb12ab35e88b29e4ed17291e7371e645a04a7c6c98a768da3d76b1)
(k 8 13 0x172b716e62a9c738a7ae54f430a55bcdc5792a4083badc93a7ca725d3a51c369033d478739bb2ca7a4e50d9a4dc9ba369895f4f49d8a22d435c8b129457a3ac527694927a19599bae44f9255bb36a6b32862bd9619a9d125659254dca45d88b56d36b91365da3c53d7665cdd3e14f4f92552932c529e2e55f92a6c8e925988c51fe9e3366eb724b5119a495729bd0d673f19a3b6b652cb56593b54c7599b3d8f8bb16a45ae45a972aaa745d8b35aaab53a18a528e93ac6b924e66a764a545559bc842144d90b5d2973f5c93f8d9179b8528ee50d3647aec26eb626c8fa2e9e4ec45a9e8622e6eb7081528975cacea6bd))
(br 144
(k 9 21 0x4f9373527ab0c549a88b3289f2e8a71750a3e84f9b4a0954a09948b927a189f8f96195c549ad5424ef62e8e64ad3e4dc9424dde4da15022ac39a8c45a7c45a6cea25ca727c751868523e4fc5445d551ab91721576316f131373b458931d56634c8fd8c3ca572724695ced3eb516e5d8b72bc7b318b92c839956830e6a72527d16e8f2369b0e627ab732a56591372991d35e7a474eb328ef95936b92aa1763123e472d5235c8bb8d8cf398cb26c97329e41590a26ec3399375da251635ce71873724eef16e47d87173b8af49c49c62739279aae491a6e7316a8f4f88326c8f11639eba939948da4e3f9368524e5d9d4539165765232a36795989ea67614a493a2f53267370cf45946134434b91f33ce635d0ab904bc5ee649ccfa591baa9175566ec319a8e91747d8665aac49c8244eea496be8e9274de66bb0fe26d0a5d8a793acd02a526e559661dd5e0e64f84dc4d56691756a24e8fd34a5a869bcd4479575d23653d554a951339e87f25c8db3e8e2676f25c52b3e7e14f5315eb91668f939351732526ab6cf455d0e2e224bea833d4ac529765bdce3e5b52d1866b97952cd49e94b251ae93d566ebd27a27eba4dc6ba2f3d0d246d774a45d5d1725de150a19f854a85ca7d6a27d172a75f5048b8cda096b1323e6b96d8ba673d16aa0cdca094e8ba67439a96d4d48fd745ccf62a24ea72d4daa3ab687527c695cd06aaad27a544e7a68cf4a84fcec69c9d6a3acefba8752e77d1d73d24f510e752d4abed7426e4e9dd364a4dc65c9eaa9d)
(br 153
(br 94
(k 6 11 0x2bca9d1c46925a9a6b4f0c2429354bcfc2169ea38b99fb3c14a9fdbd56665728d8a726ad72ec3992eb7a9c7c2e6c20b995abd4fa9c9c2bd1a5388f25d862ad535bc5c57e56172b7a989750e7f37)
(k 8 13 0x30c94956b526eb90993783bd3e6e2e63eb71722963eaf26e578315954f5c8a558b3c9a95615b4f47d6e2ad5ee723e4b8ab2dc55a52cb35ca747d5e4de7e2dc97478b917275c7c4b9566f2c73f0854ba3d023acd712e5c9372ad6e162b953c7c5c93747d6e6f23f3f18a32d1f2c7375ba3c9894e5665657e3ea1abd1717232a198a30cc50ab31746b7abc4ea4ecf958af49d19282a78cd163b4a96a71f1566bd0e6a95))
(br 141
(k 8 14 0x29c499361be8259d734ed4eb90af5954ec514a1a4dab514e23a4527b634dd4a23d565883edc53549aec262af628a72acaf5c85894b5723aa714f5ccdd76186d70fe8fabc66b3e568b19e628c331426d9f55958932ec8f99a33d4ac315e9915ebad0461a6262a9c314bb348af66ad66a951764288510aa7126875c8870dea5d5ca3cd52b2bea8cfd9e334505dea8a15ae4648e972ef26ad729e6e30caaa6acf14a4cabca793acc4d96624e4aacc4d516ab0e648cfe9b6b8b535d1e5044294b2b0b9aacfc4dcd59e0e69ab5ca3b3d1f25aa892b51eab2757951172b315fb192759d4c9ba4f3553af4a3a6218b315069e4d5419b866db4adcc42ccaf62d3e7b17)
(br 138
(k 8 13 0x14b169a38d732e7f312beba95f51d3557925a59259fd3c4594f29f4b558ebb092da99315ccf4b189fae6624fd4b9489faac45ae66b432528b967a989f2cd725655d92861acc8baa69f07b5cbbcacc969e296b9297171733f13f9493f5cace87272ba19b4f1164ad669633d59aa94b13e588b759d850252cef39c699cf290ef5ba06a649cb308bc789fd74e245d3f59d7cac90222cb3aea6b4b29e5996fd690249ebb555c94f1ae8b96c9893f52e9e712cd572b18653e7e53cbd93f4d53f7329e9e8a7de66b5f5c93d177430bb2be9fa7a8e2ee87354ac5bee65653d18aa1a7c95becfd5622f3f3bcbcabb350cd9ada45d92b7329e9ad7ea71f27ea1acaaa8a7ca6c223f2b1a69ec5c4d8ed51cfd724fcef2555723)
(br 150
(br 155
(k 6 9 0x92aab3f167531665a96d53cd4a98b39fc4c618d324469b0ede2de962f51d13ec34b9695459b2b08b668c51164bb369652da717)
(br 148
(k 5 5 0xb2bbc6689993cd49ecfca5ab630cc5a79593167b17)
(k 8 11 0x12553c93c4c458e730e97171278b8af44e56334af9fa745799a3369615f8bd2e26918d72274b959350c38988b3153fa7c5c224956ba2f2b48edeab27e5764e49d4b8b8bd17aa5c5cae97b2b48d562f45ea5466cd43be4ec5555023bc67cfd174ed845b92e3bdae738b7ab2bd1de495475ea3c5ea8e812764e49cbd2b2628975bbbce7959652967d2bb311a66198a91113778af25d6e3bda652d8b5929f6d0815bb362f53)))
(k 9 15 0xbd13f2b15e2d4abd0c66977354fc7c1b492dbccbd756e334b917252d766a576bf1727e369025e85bca6ba2bf2ba683692540e65712529fd74bd9e89f2bc4ca3c89aacb2ae22bebab99ad2c2e457d038d5a68213f993338522e812a6bdac89baa65cd5f30b539fa7c5ca6eb330a9b99d5caf6a22a2bdb68a9c945eb14369de5996f5ed663a494ef29e95b142cd72694b3851724e8ef6b4a3c5cb35285533459b5a9d62a04a98a1a6fa56354a628a9a3d6abd1de959a545c95a6eb5c0995296d295a69514a4a8a9698a77a52a294e543344ba944ca048b9cea64ad4f2f6b312e4daf5722e56f5f53b2528294929528a52f64a851325c92b4f8b94a5660fa8f5ead4586824ed4a5872a5056a95ae8b12529f2cca0a042e553205de5e55159e142e5de10b514a5675d2dec292bb4aba950a1d4d5dbc94311f3fb7925a388f27737a8af6aa2beb0a3c5993e47d3f4ad4cb7cdc336a69b96352cbc95f4fb684da9ecd6969a32ca7de4a7a6f6fb0e645695544cc3ae63aeaab6d3e5253c81b0866e6ceb19ab6dbea627cef2f3175cd74629721e44cb3492ae45391e914f84fa94b95e89910eb914e9159d466b27))))))))))))))
(br 142
(br 128
(br 94
(br 154
(k 7 10 0xeb159938c799ef4b8aae3ae4e264aade667a51275e66e6388b5e6a66d08f1a1a99b6da4ccab05337102c7b894f2aa6dbcc84a98b3504eba594148c4ca82eb9f9532968698f7129e63aa7792dea9d6666246afaac89b1ca794f3729e53d4e4375081cc999b694fba8970f340dbc89b1ca1a7737bc851b1c4090e54aacba9d753a0873a0475a66932d)
(br 82
(k 7 13 0x3cd3324f0b44c9995f53e42216e73ae7e1ef3f1af332aa48e7b21b7aac594752247ba2e732168f27eabda87d22499cc8991545b95375329655249f8c44591e55146a91ae8540cdcaaa8224e7be147bd971a0447ba050a2ec9edb49b27aa0aa499c2c67d0eeb531523f8bb30ece33c399ee691ee67a2481459551ae819d845b3ceb1b)
(k 9 16 0x524f7292848f4c0ab298dd459d8ea9cb423647b32248a6ed41b8d171a4ab3a50c7c48a2a08c723cd32d3e8254688d89432a62a48f495aa63ce932d4c87b9f429d1654d1b4d926551534d8b7328bb31cfb2d40b143091a12e4dcb50225cc1136610c7518b74d93e7d07d26d2e42d4d2a69b39a968912e4da96504c79684d892971ee7352c61a68f7aca06ea4dcd29123d2df2d24698ab375b29d454e1251d6bb4895c3455e4f53ac91b2acc7303539e89917c409d44da2cb4aa73ba484d956652163788daae8e491d64da8617d528111b48d362eceb5491ba1cf40e3712673257d4332cc484a8759ba9071ae5b67a5ae931b199a496b9ebdc6b953ac91b9ec26ca3acb34c417f0a84907b4d047398d348e26656940d658a852e23789d9bcda14f1b0de39a3c539464dc351a31c63a8c9313645aa4799eea74099918e991ee3ce5a81628caa249984f25d16813a87517c6f1368b31e29e4646d53b5dc426e67591678da64378eb42e6649d330d26626c37e04458df7934a824cd75ac9247b9672468ddd569137216b8e744ce642cf743a050b55)))
(br 133
(k 8 11 0x264eb16f3f1555bccc939279f9279a95530e422a49986a3c4267e33e9630ca526ac517ea7d564e2dcc52955599cdc6b9323149f93799dd462e3475996cd5b895c24a7c859f53117619752fb65045a66475505959952a567c6c598cf266b7b88c3ac935a08913481556ea11414cd6e73aa49140893c342de4e9f0455baa42fc8d914ba5690ab34c88b4ac95a6a9f24ea91ae39d023991eb352d14a28bf5067e50d2b1479fa7ca59a6b3849171ae9f943a5d3e422cc1dd4acf0a5a7b5e360cba7b5ca793f9badc4ddd665afc2a6eaa1b9e66ab)
(br 97
(br 82
(k 6 10 0x13746c73847cce2e3aca79cc8f90a2c1e6b725f0728a55b9c9392ed79093346c3fc9e2e811366b95323e4eb326e9397524f454091e9f)
(k 8 14 0x149564b720eac9718a8d349cab4522a90cd44366a455428926a60a44518968da2d137b51ce8b9dc4dacc968da9f2270d5094914489d65227511341c3e9168a22e0f2b72a97449d4e6d2428b9f62a242e7242f31e66d9a89728c2cd6f9112e51d0c83a4e699ccea628c548a0450913558a139d02204ab22b1715721458a1242ab1d68f4f8e786a34938f3a496722aa9c1d136388141c6516e7522ac58b863c554518e55e14799cf4932227e8628ce68115e6d9581ce4e9f2cc99a4f1712e99c4c5988f4fbae6a39c93bae1a99))
(br 115
(k 7 13 0x132b318262a2c62884a7d76519331dd2b599cc5d96e6517e44d8a10ea9295768115226d415987526d46136b39584ca4666284b328c9aa6e26c72265793359a3c5d95249d330d0a95b94f5052b20f3b127335d92724f2b4cd6631cb32574189d148fa762bc9918a63a2d41898a7aa4908c563c4c48aecb39988b2bd172268bd3c4dd0452cce56ab)
(k 9 15 0x19aab22e60a2c6292f5da0449c54e66a094f8baad9626c5594e9924c55a958a5daa45d9024d454a068a264a715f175592125abb9b83eaed1e9f1ee2053249c9393e775391524e62a048f8b847a6462aae82b324e41c6bccca2aa64ce6f2b458b8cd499872a0d149aa668d29e9a8a79f68a29c7d8a93314fa29f48a53d411f4ca810cb2286f23c47abc1ae8a7d32a64b593f26b4599a955247d2703eaa4a540d1452cdc90a6e8f4f93f24e9927aa71434159865ccc63aa713226b3081bab4c50e2a9391529666d727e57893dbd1e34c6698a8127e99a3ea611f339bbcc26f1569c1e2eb71665694a34ccb23691de5321531b4acd3a78b30ea99256a512b52aa68228aa9aa49f08f5ba9c5c48d2945795a995493f4f15259d05e646c8dd14a5153212372b1222b4ea48d1b4cb1e0e152ab34c95a36b30738db5c4cc1e2e3dd1b18f2d26a90c5c4d465a65521f469a658f4f18e8d8f759d0626cf)))))
(br 132
(br 160
(br 170
(k 7 12 0x50c27e0ec31073a90b2bd4acf0b94294346cea1557d52b9c4ad073a975528b32649bae461a14609425536883dd4baadeb6b2bb12175940eb4a2ab2514c0b6281529073a8a510254cb93aec47794b911c873b3a28762aca0483d14aa56f1262e143a94a18b6f172bb334a22b4daa946239d823b4e71ee73ae483a95037108d294aa26485ab446ae461954da35c6bb0c8db3d0a2dee73dd9b49)
(k 9 16 0x1173bc63aa71f2a7070efb7aa68dd0c48cd3b7aa68dd3cb7a96af91b54e8651d4b83a3e484b90c25caf69f912168fa9e2f51b2a7219bdb460c646097a19ea10d2ad264379262cd02bd8d8abc2c8c9df7d1ce77c6cb5afa24d6b48caac4943b6a336f558bd30461a16810bd248ca2cc47af503811da83da6a642c73986750ef558e761a04378c23bd02bd5c832e15710ab39e2e2aced959de811025690b608ef2da8123573211262ac4115661328ef156511563798492256ef2f73d67490a9f6d408b6c8572bdbaa14be885de949c6877c6c67966ab2e642092852e5891de55508b92ec699865d8b71cb822ec1b8d1465d8ebea954618efa98ef39d5616572850f765b3502186c29643bd662de5619ab720ec38ba04a19de27aef40af45c95f20f4fc296f3bc95a5cbb9ec86eaa51665f9de6d490c2d6e5656d4b446c826352330e14194b942e557a10a96bacd31170761b1485a42155b9534958dbcad76c9a97691d677d657a1debd27f072deb5ab233e972b2561772bb8ad24acefc4d3f0a42cadab2ef10b5ec7cad9a6b3c1c3be564ad7b4fc8852e14b5aaea6af63345))
(br 80
(k 8 15 0x36e24a4a5636d643be8a516d231eb25f5592b3ad368a515463874b2a34214755590b4785d63d643a94a99a48512caa3a7e4ced35505dc4d1430d33492ca216aaa2d661b9136a2157da48c7368554eb0dc49533bcc710ae885abed24a4b0a1558e6d08a4dd2b3ac36b25d5152944ae6e16f2b55c2cc292b859d623f4329e0ec323650d86598bb2cd8ee714aa48d39ebb503812ca8a8753b525256bea94a25942dac959085288215cafb49c28ef1f48d0e78a9d485a14336ca45d2bc2a9473acb250ef55895d25858bd646158634e174d0eb8acb50230c2062f153068a8cfc2d6440cb4da0da811ce52eb239e4ab29d46199e8586e842a876d150a5d4ea5541d186552354a5f486d34429de2ad4b45c48e718e3ed142dcabaa9d441d176190b39d56850abc28eb187851cf759e90b176abaaa9a156e7a2a950321)
(br 72
(k 7 11 0x1a452e1492925aa8515c95a6d0c3ac9730d22a628e75154a3dcef18ac324ee71570b4c8ab29475b0c91b9eb34907baae1641d0b618b331d1728685d25cec12ea4ae2a614815298a50c9da46e7256838a573a16c322a5694acfa48d31dea529691a66e710d83b0c77852bbd5a5cb3c9f9721574f778cf95c2eaa1eed330c5694acf21a77936e71dea493f0ba28738c74c9d48ca969b71)
(br 96
(k 7 11 0x8d13e559d4225452aa75166857ba0eed28a0eb4d103495156e3ac429d6b322c69a3e9f55c2c42e2e5151731c42ace7e08f409d47d2368da482ad554528a8590b9c4ac5cc1cea24cda28a811b45b946559d5121af1741c55b9d0a5948508183c551ac329aac8a3b28d2d241e9d47ba247d9286b8b33dd034933254cab40cf47582240d650a1cf4b10b22a240e69b228a31d69b2a9f45c616839ee73a168abd)
(k 9 16 0xb717e63a4a27b15228c345c77aac618ee95accea39cab3295313ec31361cd86ab42a642ac352bea6ab3a506a9edd4ac9b64a23cc4dd4398db49123bad341e8aa52ecb593a94357c9fe251913ba99a592d246192639cf7b588dd968f3d11eafa8693d650abd1655d8bb4f8d32ac69a0e73b0e2e2accb958d3156a4bb4c339d6622e95aaca6a924f6eb3712577855bbe7b1b0b3565de7bd4d7aa522aaa87319a1ac54a6a16aa94630c399b43d455660f556750da6517e29d8626c6555a153207a45d0b651874d1363690b42d54858b3328ef39d0b455c883b4c5c9965dbb45157659b9c5362ec3529230ea4b8ef48d0b6525e4acefb2a94758d28f477a87753ad34a192b50d4a6150b59146b79995d9073dd0ba583d13c4daecca1fce71464bbbcf752943176ef2569fc2d0b455e94325715097bad3433ccb30ceb5508a2acba3ed14a691acd13e216ab30d0aa688119473a168ab912b5654545d6e27d86c538dc450cb7ae69a2047384da86bd2e6eb3d428850ca1cec342a045bc4ba16654087bdc455995122ec75a369b2930b3e8bca6d4327f0b42af45e8a5dc5121a50aada28ab28c7506baad0a33d1a10b711de26d4f73a04eab91dea28ab3a90a4ae1608a10b3ee2adaa8c32dcb69799e98925771a2af58a46d5331461e14ad9d646f0b7d18654f262dcc3b788130d0a2ad2e43d1b5ddd4c0953c6885946fa6289de840f57255a070b4917a5bce7b88bd5bcd219e731de7388b19cd241d12bb17667a1483d2ca242ce71675d92eef16e85af44234cef17ab724685b9d034520e27b81a99495d5723bd56a2d3428839a0e42d1ecf17659b9cd241d2b1d6c3246e7b88ef18643956e740d554b21)))))
(br 134
(br 131
(br 170
(k 6 9 0x40a34a7aa440b049112761a842648b4511a448a7a7e6064ec3509624c9d42859e73848536bd244c12d6a12658685)
(k 7 12 0xb927cb1284b8972589434d29e61d645ea523aeb253ccd3ad942e2c39c85d98ea118691ac8c351ced1d759ba867a84c14a450d66ca8514f2e461b04fa146c140971186c144840b0c249da39d027d5093229c61a043ac91618c35eb04a90b7618bb40a84aa29ebd26420586b132863af490b9ccf1b92890bb88a1ac8eb40b0c75a650b45))
(br 117
(k 7 12 0x27f1726451d7f331822fcbb3a8cab1182304b1286664ccb1285321427516260cd62eb716b2168a9483d1ee42d169221545ac9354a53921749608a299562204205164cdac8595f9ca5333b885fccca2a9e42bd1464b93f4f850a3d6ec3)
(br 119
(k 8 13 0x9328d17236a709bb4ccc73a8a237453289b42aa4cd10a2ec999f57a669325a45d94599af4cd2d29940dc4564da524acce4fa26c2ee72aca527d1288ca6c8de849cdc5259a9333034956494d94d0ab22f673352b29c91b4e7024e6e3453295963446e73750cf4d9326d3aac4267691ce9ace7424e4cd27285b883d1023ed148595476956850fa753b8b7154ac9759c9d45da15362147544a84639762fcb92ccbb738b955939588b12ee16912e20a250dd50a1daa105f9448142aa68a29c24e9ecf0a945aac66adeab21)
(k 9 14 0x92ac45c52223685549321376926a752d28550b9c50850da66633e43130b110b759c8a1a48c0dd6b210ad3b28451545a54275aac3c508a1a495f246b28d8d3998bf90c2c37912998aca15726693528a651d532292aaaa4a2a52a4ab2bd0ed2b2855c89b2dd323628b10a37ccca72657b7140851a4c9f1354692585aac2158ebd102aa8bd2066a1f68ab7608932a459a64b9132898a995b9c5154d28b592774955c2d222b26d0b79ca5233e927d28a9c90b1b6b23509b24448936a2d6467ce46b35216ac94b69575b2975524a5d645ece66a24b592b240e0571a299452d4d0bda5d648dce6ea27e9cdd71a27c970e64bb3c4dadcda75589a54e43699a9ccd45c4ba204fb450cf9a8b7a290242d554695440876b4d562ad9e8509cb3d66214731cf4b4e55621c3ecac8918e9b5b975589d5421f4a15342775fbaa928519e5596e42cb719e6fa79331376b4589b53d544f88b42d7a5c8ed50d1642f7))))
(br 131
(br 160
(br 170
(k 8 12 0xb898a31f0b6f18f2730aa9216548409d4a51eef45e89719ead3a9b41cf1b306de33ce730ec63ccbdab8c39fa140e6a59093d939279f91b0bd8da6e204c3639577a205892436d176908ed30e4e5536830af4c3137738d730e4e7ba04679537d42e04478d31857f2be6e2ed1363937ab9533ae7e31ca12c454916bd162185767517a4fd76a508b2057a858ddd44489b2a44c9157a34c5d98681152892654a30cc7081859debd13263aa50a1368118e89102a926473a958b45)
(br 98
(k 7 11 0xa95c4408f75295381153395a4548e72a51226490a3c5ec6c3eb1c30ae41a11ebd11ea918e20994b91ee34499767989f738bd61a143ea422e502204f3548f3e28c717a8125299102a9c2cb45195e2ed8e24de631cef126eb27e95bcc5e9df0b5b889c852b4fdce4844fcad8745)
(k 9 16 0x1211de9cafa4853f4aedeb917a9f87b9a7910e77927f6d90d4c7b85dde643371de185462f55a5092b58c6c8d9da44d175b8a32859e4b53961b1c61860d4e4e49cf7ab91ba58e727e7e2f4a9c9c619cf3f24f572374bc68b6a571b19e61c9ed219f5317651d9e739878f1de8706d3086d39d43799c860b9c2b4eacf24e57d4260b0e4245c89b1d572a74b1a675cfc5c9ce6189348c815ec6c5d8bf31c63aed7a2f547678a10c29b61c86ea852529f8bd8d93f1ae5d9871bc08bb34ca3b3c1cd024fb0e4245ca92f67222640d4c69a72b92725dcdc35d722a576205865b53b4f57b1bbaa9458942186a16385723c30b1c2fcc75196253a057a2c48f2848907d5b9235ea055228489216990731e681548c7608a930479a05724fd327d0734cab410449b04fa44932bd228411de579393dd6e610c21bd2e312b749d1957a245d83eadd2e2fcc751a04ad12618e77a8c63a6d02b9146778bb40ac4a78ba588499845d448498fc5eddd02a9051add7a638cf31d5299328ed1657119f21146609724ca04074558596b9389d985de4fe32bd17a5c8bd40aa50a176ef1d72b10e678891ce8161c847392167aa461a56779273ac8249e4230ca740af54b45)))
(br 144
(k 9 15 0x13e9eaec3368a336aa2ed4a4ad3f85adc4d9ee25dd6296b75790b5f9375d89f63af49eade2be6ee71e6758eb9e8f334e921d6ea428b76281cdd622e7eb70e6af2929eb4d4b172920dab93053d408a123cb9143391425cab749468812e4c1143391799ca9b753a8810b7469b3286c73aa842a8eac12f6aa5c4c12e45182a9f582115728113693af68a2e48124e46a8ccca7c638c7499023da6d0a25caf1029b27d8a2521cc776795e1451e8b0573c91b44af4519d623ef2b58eb578eb8ba7c5ba5e4f8b725c9f12e8f1132fcc9271d69f4bc8e23cf61cc978ba054ac30fa4594b8b92329691b1d7a2dca1a6f237384d98e6f21626d5391a2d9e1774325e91a36d70a32aaa12950256d0b45b4c4d88d4593ecf10a26e8a26cb7aab1d874f1e630ceb9e8f3a48bd3cc4d9868118715aa8a11f4891a45b9ce6182ab0ce73ea043e879204aabda284daf451b9c50b3c2851a4db0d0a13f231a940b0cb76292939c459867323c948c3428d230c8a3e9048b97a3ccbb458845d916a10d3918bb5b8f346dce25ceb61a054aa7)
(br 96
(k 7 11 0xd73ac79bb44d9af4f29c8a9aec31454a5861ce96a376b1729b9d696a36c345cac5195f0a1a4cdc8ad54b89034509ca35424fa149ca924fd39525464b93949d3e7561b1c5d89c9d44d88b4521586136449232ad144da154e5545da1545a7af49c97134c81ac8c709746b4e9208b69d2463d64b892dacdd42c8eb2c502b897a187154e693653a8d3116a118e9f29d0a3cd8b17)
(br 88
(k 8 14 0xa7bbc3e916bd1daa7aa445986958ed54d54525da5388daec8db3e9e08d6181cd2ed3b5a2e5634c5b9868b1e624d867716e34d534de922de5211bb1aca062e3ad3f10245aeca7a7f0b4f87d2ec5b976ace846794946c4a33d452adc5531516ba484bb4c4b9de2e53d52292ed1862dd031718657e9ebdb28811774f126a7932bd2e2a7aa68a651e622cbd27e9fa78bd46d864c89722c619036525b758b9d4a79da2ed3e958165173946e2e1f4cf45d52a5)
(br 80
(br 184
(k 6 11 0x6794abb2bc428bb52ae45dadc758bb3ae7e9f28a428b99faa446d7646c9f618bb46ed72b26e9ea9634e7e5253d8d8d330e731713246d39a7a2e2349b292a1c6c46a8739618baa7e9cb0c9cc5d6ec7)
(k 8 11 0x14530c8ad6463da4aca2f39272b4863d64852d355d69b47692baa8c34b6caa692b22f2d536d230d4527fad37a30e8b85aca04618b92bcbb2ddde46c9f5aca2bb6562df2918765214a58b84e50a2062ac322ab763d242ecc39483ab0d8e4f44c93f94e14da0bb94a7c5dbbc6996f1709961b1e9213e8bb0c77a2eb717f939275bb1d0254e0494ab256d2f22aed18676cac5b9a71711a1d5865bb1e922ec45cac2e5a71724e45d6ec74088d18e5cd2476d6463d544fa1553a1))
(k 8 13 0x176ed08d459da272b946cfb4f2645b89953cc35ed4c5b8a32657a4f8b754cfc4ca3661cac4c95e4f5531717a9f8a730c639525acc35ed147998676d5454d36d21175b8c353a642154ebd1865ea96525acc713e53b0c2de8aa9186aa8f711e8abd24e8792746f0a5e6aa3b4c3a2a96923cc93af47984fbcce72f5336b16e73a9c52c5c4f5324add619e4ec3ac879adc9f94abb34c628bda79454c94e76bdc5acbac5d6e2645ba9d7a5944fd1586eb13e27ca76289f9498badc5fa8c61a9d3227b591cf4954c545e8a92d6a7af69239cc3276bdb4c6ee28109954899554da30cc74091531c549744ca04619d461a96922bcbb23628d4e3bc91b1e9e2962ecf2724e68a5ad178db9c6393945576ed13e3ad1b8b89b63b0ee2514c745ca2a7259172669b45c94e8c863b0eb2810996791b738853358652d272291))))))
(br 133
(br 117
(k 9 17 0xd724a4f848a3d8a60accbb1de879255349dd249fd0d02143712833f1714ca825c666b32928a941998c1a5a7f170a1698814cd165d67ea99b9191de9fcc49da7f491823be624d4c1a493f89d4c408c598a8250983374787518a8d08192a8490a8250a94454da4dd024569299948a152454a2c89a329bd0477967331419b89f2869299a2adc62a6aa98bf306921379fa6b5917f4917f254c84f91b69acc98b1477a7eb71ee5bb062e2dcb31762ee928f9dc5a51e8f8a9294ca236ef11eb33bdcc909762ed6e60a247791fa58c19f8ef54e8b1918a9b242ad10a54a42264859f8c12668aa5afe822dd5f1ee8ba3c9aafc50d7e5bcfe66ab26e4fed22156b277251eeb5d16924cd49b88b727d8244e424951b2e656c5c5fcce622dc92acc47d568923ea49dca2a362dcb33f93e8fdcc7b9254c5de93a6c9b8efa2ab4a293791a8e4fe6a25c8b40afe82bd17e2dc8cb04bd8b93f11bb4cd4a55542fdde5e8659ad168213e7517e654c85e97f3717f3126a4de8b1926f4399ac49b823cee44c7d3e4dc2066e8f5b8bd132a1acc4fcd49393e4fd7b494857ec3)
(br 119
(br 144
(k 7 13 0x13f0aaa2c40a2f995b93f67d3c919739a8b73ccb8b3eaa5d69b333163dca4cfedf410e7a1a9eaa88bb3e931b29e6294f316923de9a2af430a6ccd6f4faaca4aa99e26e628f25650cbf7693f2ab2ba0859b9c9f93f43adccfa7d1457d7619e95dbc62aa49fa5ca1a7ebba094125e2e2cc37a8c554bfb79531b1168a9533f19e62a5ca1aaeb1a7e8daee9eab)
(br 153
(k 8 13 0x13529e146bf171bad3e6e16e599cd37a99715b458953755c85ea6d1f312be4c571302a1b284ddc44de66aa30b81a6ca4a9937aa8a5628abc6c5da575317bcf8a96bcdeeb41025d624d6e39929e9fdbd725c461d52b8dd45199f819b8b129b81948cf4fd63a9d644c69e2e33129ab7cac98ae34f5c9312c7250f27bcac496eaac971a6d3ea628ccf23276955b8e2caaae6d72ea55491b8942455634f9bda45d97a1628148881508f31e65e84758da45e943290f340d670253d4d554aaca41ce6e57e8759b897328f2b4653746c8ca6f6b5368345)
(k 8 13 0xa32ac9192951adc26e824de9eb315f51d6b3b70226f4fb896b4fc5c8975edbc2dcb15eae381336834519a53c99b88cf488b35096f2a562277812e76f28acda0d5c204830a13c9314ba4c9b0975ca2d6e4c462a2c4966f6914f9bd5ca7cfd665d4ed14f9ba629da868b131a7cfd76117372e5295fc3c2de62a19439b92b5194558d76524c3e0461e8b71116b1ab898bb45b9776b159b8929c8937292b92ae634f9fc549f858d3e8a22ebf26cb597a4553fb8995454d0dd6ab4f9882c56b152bba7cc4abcd49d97e4eceda7d545fa9f45b48cf13bb9aacbf5acb997648d365fc949197a628a95fa64b88b18a8b1296de514a54fd524dd774fa4859af4bf0e6c51255e98a2e459b171a1aebd2fca7ae6ea2f4c5b4dbc2ff02246cf136bfba94fa2aa454966cd2c654dae5566e69c4997a7326f4f26a89abaee831b)))
(br 118
(k 8 13 0x46465d245c9315b9dc26ca1196a540c844cd6e1f57e35c8bccc5fcfe562b49b176a5176a190a2c9a87f4de9617349a28d745e2a2049ba1cb92945bc567e57cbf4d46bd4ca1c5c5292f3f999353de3639c5fab45ba848ba8aa59085cd24206935526f5987acca28a14dcb1a488f2ae622fc95a6f4512b3990b571454d5aeb19374b7b9373026087358d247b91e2866f5926aa2d064e293378788f54c7b95aab90a7c52a4251487294a294a2a8ce45b5d6e50572525211274f2569fb9c9f2930f10e47add764dca2915b8a04b124e9ad04a4c857ea9)
(br 123
(k 9 17 0x34c5c92e39aac34ccb5b89fb2c65a3c92afd560deab0c2b705bd16822de9f2b10b4990a0424c949d45ba0498a56a2ac6920c2b19a8a588b494d4126c1408c54287526d4261a089f9355596e49984508974fd5654d62539989ab3c5ca3c5b9622dcc29726a90a8442a969307f98a564c48aa58b90f10250a627929a5bd27ac97124b45a494f98a449392239a8c6b92243a5ca48e640a1532b314f5c8b95f9294c53314f988cf9bd4ca794f8c8b78986d98cfcac96220559504a5a3731ba9372fc9bb4a8b3526e4dc9ba5a364a535ab8859f848a668b495995319b4f1715f96f2d771a7d14adade59e6629acda78b1b5cfc53ee23352233d425bd6357958558b927dbc5c98a7317e6798a8518a5694a50a5e428b11e3790e4c4a12448914245a155621d6e2e4b74989fa6a90837d3d254cc7e1bce6ab24c2ae4ab74093f5245bd542457f3517e45a151a4ac3790a3e98d22ca240d045d4a222f33ac93fa0cc4aac854a1539bd65490f36293742a6b7114f4fd5652ea64fe6e4d6373117e4c6a65d66e5a5758dd053219655d249fd545a4aa2fc7319e5fa4467a6ccb350cb3788f458faa558aa495a322dcbfa48b9caca2d264239a812d290dac94ad33309b40a66e2495456085fcad194a492a8b495882aef45faaa308bf4098285293212ae8d94fa99539bdd491aea2dd8a52e3446e4a9baa76927e2dd6724c90e052e0c32b4dede4ae4ea5d1682bd1360f745183571025089b49ca2d5ca62e4df4926e6bcd64a10a9a95792a3298acc526af2b8b89b2144a6572516f173e8832fc8f2d6d725692a6d1623d4512959c945ba524092555cacb8942588cda0cdc92cc5329f)
(k 8 13 0xe729223d9e6bd3c50e9653e7e525434bc5c53d4b9b94f29eaaae5299f8b323c4c69eb92caa7cde922a5172f4a7a7eb3a9c3c286aa6068a514a2a449fa849bac46869ec1a489fa6eb3948d31919fa849fa449f952b122e9b935a7b06b24dc306a6305736924a62e3427cbd9f9a64d58345a0c9c6188f26d7a23c9b29e4db5d520ce6f1fc524de53d4a9ab3c37a1e8f59c6c5bdae35d9e116d721e971ae8f8b88127f3127f415e82de9e67cac47c5c8ccd439e9e2de56a1cfd53332829f89fa6ca5a1f7327eada193f9893349ca2d06561666bc5c4feab410ee95b0e9321)))))
(br 135
(br 119
(k 8 13 0x242c718e9b09db1cbf4c8811ccb9529534facc5c4a12eb3b4995f4faec9c91b4d91b4ed7648d332465d666b959b9c22d72214a127aa7b154e4c55331424526b9578b94dc96a04409722e66290a94a793d3b8571de6e4ba4d7623d4f26ebb102a9b143b517498ed4f850d3d4ab959bcc5c97e46d3b5d88aae493a6e1dd374587723cfabb79ac44a5364a5764cd661433376849542529336698162ca4999362949fc8516b918a1e5022ed6226d4353172628b14594f9dcdde61ac5ca2c4dd26b18d7316a6eb0c575a66b38badc8da3227b534de922ccbb536522ed55ac9331f4991762cc6f998fa2ed1b538972153281b88934dc9e8b946e9eb326e8daec214a59991ba78c792a6e622bcbb177551533689bbac943f9d562bd)
(br 121
(k 8 14 0x4f46598aa718ab327b1b27a628c5b7a368f1ce9891e5988b2ce86b918a116772b6a5a3d6e4e54d0e74b2974f65866adc9cb14a950d673730ab89525556929759cc88f1769f1769298a4ceaaa913ebd10223d52a1ace6e53c6791eb38d88f1964da7c5956e2058ab394cfc92a9e665729b88f14a3ad8a3056ea716e588c19bb2e2e34c216e2b90bb53c6cc094a4c6ca296ab375482658a335368116231503370c540c6c22e2e56e4a295da26caf0f2b72a527a7ae4c094a46e622952258a3d6617659a9f1b16eb9103375ed24ba8cb528cb09ba18cb9bdad164f48f768b917b551724da145c91e49cb79ba954f2111653d6e53ca7a873f4f89b95b4d95a2c69f492d2c0cfd522e25da04b13057a50c206869ba9e423153d4648ccdd43136ed1da5e9337913f46d6246d432511940919be8c15b89b7697bacd3d6753)
(k 6 9 0x63b4c9b246a993eb30c54cd66297296592176adc898c74cd66e708bc6c3d96f33599134dda631d494d91765b3c5b9134982fe931b44d363ad1b4cd66bd)))
(br 137
(br 123
(br 94
(k 8 14 0x214acccc95a7e8b2ea991662cf45949454feb25645ba66e2812beaa89ad56668b89bcd4b78fb4518e5bd569f2110a9b9755543e933451564d89b59a14514c2409cf0214c9f9845bc84a3e04a2ca49fb03531e7374b890d4ca3a424af0296c6c62aaa9acdd524d49baa654e6a2268a510b3428ef5b945629459a95b4deda619c95319f8f236a9a52a2d8ca2ace97411361366199889928978b8b726cfac10eaa788dce66a92959aa93550477c968ab1)
(k 9 15 0x55c5c315568118aa09371335365aa4204fe2e51e1025ca2d4a304b91965ca2d264cacc5588510ea527e9910a4cb2d6610ab326a81608ef2a4af1deb35cbb465972609172a4b979ac4a088b49499598b5a8353549471033f2ea66df46991622c875589959926c7171b29999294ab92ca9cca4a38a12c6ca484996294b4854b538b8733bcc0a968b2a5dab70a7a6cb8a4d724d56208529556499de2e2952126aa108576d04a58b1284c33326a50c945f4b954d224986147c5c516e215f4b9a93536a6566242ad1414dae456a44558854689b29735484eaa1302506e252e6a504da99639310e224c912e9414696228541229412d254e829932cd4a5a822ad632502d4696222a4b551323e8b94de822251790a9455a825058e175728554b3c5b95211f412e34f4d862952ab2829314f54ace2e26ccf16654abcb8a6ea2d3e5631c66a044e58ea14c4509534122e59b066a51547282a2d5cbda6645d545be6a4deaaa2d3e42e7))
(k 8 12 0x1352645dd3c98a9e3be568b2a69f929a7acc9a89fdc4b1aca62a91411aeab16e8f9f8ab4de965ad41282afa2bac45cbd609a12969bd6529508bd4ad1758953989534a425d7a2dc731655345a0cb45d8d7295665c4b1548d72976b494c3988a2bbe524fd4f2f3574de831b2ae616825c4c52e2b1a78b11b42c54a4fecb712965ccd62e16f8bdc4509b446d4335599351731728b4f2f28fd0498a9457a828d1de9fac55230c8bcc454ef34127eb13057b3926e2dd574de8a39cefb59374a457f2e57ee62a70b791459f85bbbeaf5ba0850a8667cfc73d5cb796f37618a5ab73527f752ea9aa962f21))
(k 9 14 0xbd18aa708345858a3e9e5388329656b718a54d1e57bac96a7e18a8fa78c12e54e22ca797a8f29d6e08f6297b1f1822157aa7758ef12f73a9c9997a67afe3631481284c117e5b17262919668ef489c45296f4d282466ae33c50ade9699d8e56ab0b98f85ca9e9e31dda58894a9445d3c54d072b2fd6e4cc4b5732b2565fd3d9ed32d6c598b459192833da58b7d2ece16c3151e335293faac5059a5cd2e9e19a7f19a8f0d6b927f53ad8a911ea9b14c118aa093d60adc3f9419eaf5d61175316e2969f4b6988f264a53b4b10a577a6a5ce4ecf0ef43af6362452931c5b8a5a998e5ccf45c6ca2375b52cc6664a4a516f531526998ab916ec72d262c6c67ccc9a9a6604a5a58d3b98ab8cd5c98a832d1415cc9e56b3102a595b4fd4bbe9199487714240a42a515e52a66a624459a6299284398915795359a95da257534a562242a920449a66c7142526ca2054a22d8b530819284ba054b295b8a95f49aa4f1b4a425ca95289142d4d9ecb))))))))
(br 133
(br 148
(br 125
(k 8 14 0x19e830b167ab4bb1f45888b23ca2a7d9e2048b26e83a7d7639c93a569f27ea8ac4bd598a2bdc8acfd3355ae42c7210c25dcfc59c5467c3d721ce5eacc2b57a2f4b14faee4e8713e2c448572976795627d962de9dc3d3321e39d2c95a1e99a428549d6627e8f9debb93f12acf2f60f4544ca293777a0f3327e45c3c4b8b1514bd4fc9d76a527e27e0e2043c9592f60e9f93927878ef2aa87a2c9f13195a6ab126a44d0220f2152aec128fa25d33a1af59e3dc79a4f0f06f0ce9f93b9c128f743ca24ceb2cf598b31fd569b1353b85dcfc12f454fd8c27ec6aad3e0e06752aec7f11f52a5d9e52e2e12f3f13e4fd2f1727e4a860cfc3aa5c9fa8d3f078a89517a529638ba5c4094a455459f9235e95d514c2cd63e204a7a95358ba7e4ec3)
(br 131
(br 170
(k 7 11 0xa11766ba942d4a36188f52a543489b274ad5b88f286cf52a2c10ca19e58639d6a33d169f0a8b34eb5b97e1e46123689a2d76ef12e22d7661e2a575ee1454093acf28abf99cac49c5b9572a35cb15c43ad46da2dcb56694facc342c49324eb7b68f70f245c854a2d4eb2c4c6881c8b13411168ddc68abd)
(k 9 14 0x13f254c6afa30db52c499a8ad42ee6627e7f6513eb88e76089f9f4beb34b9509634cc58efb434dc6189fa7a4f3fb08b131e30d26b5dcc9dcde9216334e929da877330a9fadb5f28627cbb9fdf6b31509dad72a5053fbe933b288aa849516e9fd944fb1502142951464f9431513ec5468a0adcb52b5324cd3f2049fadc6ba4d7a4acbd8f74fec281266618ef2898540d0418b6da0a6630d6124fa565693211216196a27cef5ba854b5d12a2dcf30c3beaed0227ef319ebb18627ec3798cf5da0435d86955294105db3cf7b9a4617f33a0a2c4cee633e82959584ce5656adcbf162998a1295162c682bb778bb0c1be8ba810f3618b522d76a509b5b88b5d8bebcd873f2aeef2e691cad3e39c5894a22d2ed710a9f116ad0c36091b4fd6248e4258d3fa0aecb98b7d06672b0a346d764ccb74babb715ed1475aa2334bb1764bb0cf70bb4fc9c459de35ccd8bccc69acb3f2baa0af54a33493a42bb097529469f8a0e1466e564e5ce66c34a8cd243271ae3dd3e8b9dc336424acd799a2c34a5499a82bd5a8b5186458314aa94b18a55da045b8f73ad3f3f2e6a08b77b97399cac679995dbbca7aba5a92bc09624cd27a0af68a3cd4158473c858b4d))
(br 119
(br 76
(k 7 12 0x28c92a361ce6646e762949b988a389acc30b3495a765543986d27517330ca4e8a545c3dae544aea6b315044d8fa8166adc4089f13ab12add627d0f4dafc9a84facdd6556264d8b352af42956e599564c4e22751540a82c5)
(k 9 21 0x14b2ec5cac46ba965268a98b3ca5a8a43cad309573ad2e5d84fa0475ac49193e8d2b62ab721e2ef15a594d22a75d66af1729a8d8f72c6a22dcb9cdd354ec8ad24c5ab84dc5479cd4c59f8bb1d68117679a948dac68a08a8126aa6a946796e2dd4d52887adccfdb95c4d49fd662a8688d20458edeaa6d0b72362ab2a6aa2879ae53616715515ae43dd643d4b492a2a58d7a2d7c2356e2e5564553e2ab2152b15164549ac851b22b5717286a6b4b8b93f27f5927e6bd244853f5d9654fc349fd342375f29749315764f9e62c4bd6bd14fb4f16e3ad1a35d622ecc5528eb3de2e3146099a8d22ab10c5988bb2dc5d944a29e64250962a5458f32f48aac4988f39094258a94fb5d0815d8b9484ad2aa23d361362e517554e91514f44eab215688f1f5427512e44d3626d825093a8108b4d8cdb2913628d79a875c8489936569ae8baaa356e484710451f5424a93a8113641a359e0de9712e3ec4caaa6a2768ab912eeb226a69357b8b722b552554529735a79355561a91a6d622c46ba5459a4ca2a8c5b92e55545309713ea6d7a0ad4d93751b3c22daeb313a4b9462849737a2e3ccfa2bb31257212c48145adc1e52e9b841d447996e7946d3f378cad7495d14fa2ae2ea6ecf12e9bac490a9240add16bb52ccc26d6e14781514546aa85182989f57a3050f17e389d44d9ae814e88b2ccb716e3ad8275508bb182971f44ba1c5d93a4ce264ccf748c9f98a769b588b711b314879f69e2ed373129a6692ba2a04a596e57576b119e5896ea152c946363635eaea895113f75e369a5bd1b55c7baaf8d1335d99ab7d46aa2b49513f5c971608cd4a98a8131a4ce56aaa9499ae24aac41aeeb3e92b99af68a12ceb1d6b711655a4c2ed162ddee166a29fa96bb41))
(br 117
(k 9 17 0xb10b92055658bdc52c3c61956bf29e4547f6b9732feaa30260497a5c955d87adc7b9456b8bf3dc9397ed7aa9762bab787d4c588fe47858932d73de9e5557f351375b95d879773f13a469322d4b3588a8ccc4ed2d5620cb1b18b11429fadd761d4a12967b8bb9baacc329e2656645ac6ab0d0b318a8121e8b5b82ce9e45add4a20459d047ba5f33559872114f5995d1168f24e8aacd6e2e6b34b8d30e69ba3c2756e34d322854a58ace1e274a494a274734c9dc99a2c508cd528794cacc274a15b94a4d562931154593aab6b8f725d071702eccab129432976ab6b859ac61e2c4c34ba543f92f22d664a94a2d4815592f498b52fd2f1167f4d8bf4bd511263b99c989e452a2d2e24ebf2ae97419331f5530eeb75d87f25e3fbdc3a976b70b53a906bfaa852983495444b8ee525365fd345996e52d742de6290d561ebd093a97731275b50dae2dcd359893add1e0f38ba1eb30b28a8fad72093550c295ae47d3ec24fcb326a2d64ec31163eac49290a9aaf445aad7e435172baa2cfc58cd6322dcbf8b743e9eb316a4c8715eb5c9f97a55afc2d4a561867558715ec7cee2ec5a8da3e93f459354cadc9f966b110d5a9162e64abd2ad369f)
(br 123
(k 9 16 0x2b4f31a6278b367d3c6f19ea79fc69a3c59845acc2cd16f34c8c14f897504991270d0de951669aa7d6225434ad4408de9d16a46c9d5fa2c65a5d5622c5aabb8116b5adb44c897499560c29920517455eb5c658b127dae7d24234d065685e899c09844c91673132558935ed742ccca976b8a2bcc9f5564e87085b292b2626ba77492ae1d495a0693592622c52b55d63a4e348688b5897b51928a4a572513e18556b5a69492d489a4e5be9f2116e4f91a435621c57b51aa89710245acc9f1ae5693ebda2ae4a099913f51504ea2dcbf13e4aaad320a2bf468429264facc95933255664ad7eab0eaa0add02cd28a3e8bf2e49ab5caa9ae8116a5c9de1a57c3a96333075a486d95a6b251ae99598469664ad62cf132bf21e33ca2ae4cd95a4244e1ab7458d726a9592b65ac44099eab4a8b52bb352934516d6bd54678a39d9455ccac99ab491c3d7a2c5271bc5fa1a2fe62990ea7d16e8b19a5ea6b254fa6c4d479ad49390faea6b1705bcc6ba4ae6a99598cf2ae43964878a195a2f5d19f351a7214589b227171ae5156f2110f8b8831cd1635d32b3408b135c8bacc26e56b74f8812844b902ab11665ac52a1af211ae4ca057aa5)
(br 79
(k 7 11 0x2e4525af574fd2f28635e97171318b9319fc3c30d514fd66294a8cd5ae27f176591726ad7282619328bace621dcad151be985b9cd63e4fc6b94f5bd865a8d74ccd66f270ee528b7568b30a593b5d3b5169225cada1a5721)
(k 7 12 0xab21e30cfeb727e970a7c9d6e4793349d2e25ca326a99a849d12e6ba2e9995d3ea96428116e6b8d75bccf1ae67c549bcfe565ccaad2447c4c9fcac9fd0e428b0d7a597633e7e45cbb4fe4229f352aa60a7e5cea3492b28bcc4529325acde4e1fca4b3e3614992ae4cd08b5b91ea513fa7a6e1eb31761871b22f27257336b91b4fd2b1033514b21678d745c61c5461a2f271ae9bccd2e45e1e95)))))))
(br 154
(br 128
(k 8 14 0x4c52313291055a8a9f8f95111f1f5f88f0ce3051f5d8bb0c9b0d761a2ea522e26531294b0ab255de886aa76d19f59369950fb3066f591322654b61d290d26461a8219f594ccdc488b7266b230c9952a3ea2554988cfaccdc5b88d48adb61132c4aaf53ae949314679861e469cdd6e992c2664f2266a29fa968b2724e28a52c7d3e4fc34d519392791b0c53e46ab5f8a8854a668a266bb275bbaca6a8e58d3faa8b5a58b9db48baeaa50d2aaa3ec21d48d116691021ce6b9d56b6d34a30eea2dd6aa5558d714a5d4c545d3cfb1313a88f52ad6a6254c5112dc91f1aec322d0234a968b2112f2de8f242b9a474f6b94f1ae59a3dce45c2a5af4f166a0a3d3f15235e42a8a8b2f5b8eb2f493a2ec324e9124e55a6d7f33)
(br 144
(br 82
(k 9 17 0x33d1f19e5e8cf1ca82348799868319f7539d142d5de67c6c6791a1ccb5448f3548bd34a3c1547d9948dd08459557551477ad4d22065a9d45b9a48da0ae43b99e2243b946592b4ca1068b3a91a22cbb348eb40ca5df42a96a3cd176f478a1b5c8bcc4abceceb8d8f747c7b99eab1ef1b15745a3ea61ae570f3458bb7da0ca78bba096a66df7753168a511e61546595a511af410b26b9946692e40d12750773cd1635d2e69558c31aea952e362ea5ae845d4eb412ea695c90453eda496a2113993a85ddd4ca3c95d584aa8bd3c947722d4c317a155721128b5591e831562e506411aeaa8bb30f163bcf74195ca995654ef23bec3330d7b98c37dafa91dd4d21f75351435d76ab0ef559753a8ca30d2a591863ed5669a08c47ba3e7792528aae904929f661a0d33798c30c327a2c79aa445972976b8f31457db9cd72dc1fd124cc8b39bbd7630ca19f76123cb1d4cbaa7eb94f91308a77c942ede63bd566f1564bc5c79b0e8e1df611f677927de9546be94b09f6a9a36cd1e67bd76aa812061dcad0a66195c3f92e41c58618e4459445d92e45a047d95b41419b90aa66aba8150666a1)
(br 70
(k 7 10 0xc3196a92848997a569a45e8c34f8bf5689f2b4d22f4b72adb461869b08eba991730d568dcc4628eb3cd563cea68db343c93622d3e27d2e2dd523cd03608b720c7da7d0225c618ef26d169f3888fa7d42b9)
(k 9 16 0x2ec4a88b5b8ab285264fb5c46ca16ba4e871455ab0c32aa61551e8d9569b0b72853e678d72cc9b17644d8262a2426eda6686998ab41a4c22eac538a544da855624cab136ad2863629e8a95c6d153b9dd4c55c461aeb411ae44cbf56982509545f982690d7b892a35d5b31478ef12661873a7cf227d5a6909f5a8b739cf239d8226ce253d437129e18499adccf5694f50d0572750652a461a8461b168a2a66d1862a9d49516e4fb14208553a92a584daa1b685f8b72a98aa90da618bb8a8aaa10bb338c32ae7e8da559a44d1f13f4329e8fc0c8f9254fbac99a828f8a327ce70deab176cfa7bbc67897286e75d88b4fbed728116a1ae71548559d45593e951253ed56a9a37a9349031e4ae9569522ead2e27daa6624c4b995a1853128edebeaac5d9194797d3ed5761226679033ddae75d4c4d9ee52d8675c6eda1aeed3ec6b986282ed3ecae20e2c8f9f628ca92a89f4a8d75aa0c6b8d74a91fd48c3b895b75186c5a28f31e65c4e2184daa91464f9e43c88ba0ab572bd)))
(br 138
(br 152
(k 7 11 0x15656a4495182b891b1565118655dc5595a89f2d4b4a45722064f944691db715655a751525c8f32a45fab516314c222c4fae4e22e4c3488ab0d2b8a7d828d1224a86d4f8d739c6b98717818b545dd622d171729f156b57789fb3c67a2df6b126e32c8f4f91b23cab5f9de2ad371e74b5b97352d9e99)
(k 9 15 0x19a5c9d42aa342ddd62dd9a9918a2dc79a35721aef3152cf66866add3233c99186ac86d5c8178a1e6991e859a644f9460fd1eb93aa047d9e62fcef33cc23cccfd88c5ae8cf1464fae4ea1deb97685ca04679cf594689fc5c61b3d329111a6186195410b343a96eb9408e733c459a773ac8cf33532084510a7d859a3eeb28118656a3456a6742a132a2e422d73852e62b732dedb6922da553525fa4436ae6d2524759230d116b954eb22dad70aa6bda42a9d7491ae3ae1aa9d676226ebb46c89986d31225fb2ce726635d17618c35cc0c99a264cd4f5cbbca7917a3bac44d9e61a4efbb0ac42569e9fa8eb4899315695268a336da26545314a4aa6b22d4a5a8b6929e53e1aa2d64e222cc32c37923646e546791aa92b473b14619375f8c367a65225851b31652e936d16a3aec26922e9d9d6898d745d869127e3ed3fb097352e1b591869b93facad230e9345589130bb4514f67b348991e3be8a86d649ba1b690916bd2543711ae488d749c6be5489a4f6d1e74511a5f4eab9b09c13bc3ad848ddc5231ae61cdc7993661d2e921da77913d08d744ec2b8dcd232de89a8aa9d2eb2c1))
(br 140
(br 162
(k 6 9 0xc32f453d165a9865e8eb2ceb530d63310b1ae8c5ac69e2dccf182bd19e9dac66661d84629d619eef5288b2d4c35e81ea04a5186952b56341)
(k 9 13 0x157594a7a962d742684b5609634fc75a374b98db49983d64f7a29ea9ccd57d293346cda1a59b61236469333b4c334b13488eb2967123661a472a3acc9ef46d0e2b5b68768da5acfc8dd2e622ac2b9c48d66dc48b91e4ee1a23ec2a98b15b46b94166bdeae55d3b17f43282b0d4e361af6f1aea0d5d4321a35c67dfec22acebb8d3c40dae7599b53998cf3dc75a068f171759317bcdc6b9822c6e30d20675a83531625f99f1ba594d2624fdfc30d8244e825be623aec36311330d222c4c39899b719fdd430c738d899a4556295534786551c36db475a9742234d88da9118655d5399db582624aba66b111b58e543bcb199a948b8b7d1d5399db4cdb08b1cfd4b988a5ac49998662a448da97311574891746b36e36914a294bd0d758dd4c50c340d84a79d68f18a7589f6188b66aac7599b538190326353a596d294cd0e7669172fd87030c345ec6316e2eb9f8a7a7e336deab2da52834a4556244a547d84b0d4e675d))
(br 134
(k 8 13 0x49c5b9560851a1557ac11d66b8eb46d7244d9a4ad1fa2dc47585fec5225ca8a2c5422d36d16261a4476ae46bd15822374b187690b7919698fd16e3491da24e6d1d6b5296d0dd54558873d5c75ad34b18675d16e35924e999277393351ee61329124ea1122acac6aa4fce71de33637735f6ea1ae77c8c33e6693dce8a254a11d64ca445d8eb93db449d3235d2b5ed1499b36d3610f20e3895c57a07a4124e99a54a1588f70e2d74c8791de509d4289428d266468eb27cdab15c85d5c42e6e2751ce8d2664a85fcccc31e93b0efbd24ab936933ba8c3a2ac435d7e47d8699488b52242dd6a712441c56e1c55699668f728460e4eed19e618b72894248a6440ee640e4617c939b927a5ac46185fc0cda2aa36b351)
(k 9 14 0x15511669d642ac9b9d4edacb042d41d51b5ad56fa26491a4f6326e7b9d74baccc47ba3627d974d92746ee649e560da9131759122a505d2a91b5648dae4da5ae8562226b1a9452d6b5924e27cda39d6ab930acda0877c6c54e4e8ddccb1899246363dc93ac696bf2c69396732e369b9891f336d71766bdfc2ad7e566a7632072b60da4a98d7ab85cd3d53a58b98d91b14ad0da49ba67592068dd056253ca1ab71b0bf55a6e4dce7818997589b8dd2e621727bd5c4f9ee51cc375d2cacccd83750f34c93754d4a2ad625cc8f2c753939033acab54e962942ad33311a6b1122c1b495352c9b9ee93a947ba849bb0435e6ea9ac6b35d2963ce4e53d1f818997594f55531334899ae66e2c4c94aeb17e738e7c5c0ca799b335585cd1f271af0328eeba99312fed7334a7bdc818a7a3d3e5497a33cd71cc6b9947da3d33270b34c8d75ebae6e0eaf32a4bd14aeb0bd6b8b792f4f738b15fc0c54a0658ccd722d277225731a96b96367a6c779d660afe3751))))))
(br 160
(br 146
(k 9 16 0x14730ac6d24898f317ad7a4df4b384fdbcefc29752646bbbd7b4528e5156377a93570baaf68a9b94577d444e8b945ede20c9dbe917a99371373b5645caec6bd8c6bd56ae2e4d3172f31af631824e8d779ac77d2b353a588b2fc9d07bac4b3851ae5faa41cd164adeeb1af68a145a7e14a91866baf6a303113c086ba8461b04a9a285dd147d19ea9b5c2ecc5a2a6cc32c64eb346093b2fb457bae5023ec33e9e58e776f1eec5ae45199ec69474af563dc76aece63dcd71debb2c8f73beab4513b558c3b19631ef475568b7d1a75352844d143996aa52e4a88f435ea61a5565d5727529e35e8b555ec842ed5235d179094213e5dc845dd256e6189f13e5299a629823bd76484bb5157eab0bab5c9d93b7d54e42524c12937d54e963be8ab72c6c34085597f6f4dd4516e79d4d3245c409a490a95310dabaaa2b94dd531ae5445dd8d55778d790aa7455ebac4097a908c158e06305638b8ed28e60af46b9a70319e264e63dcc540cae8a2d569256556424ad5fc692bb4dbcd997b45162d316e2fcd3b7d8cc58ed81d440da9f40b05723b52b40c58a06b91da2de2e2fe062dd662dced548b716e60dec8bd1cc540dbca496635e2e204a581df53a3ac90afb8709d589dad31e6b4d8c5eb04b9a5751a9840cac4caa47baf4c6aa3539bc9ca9932514ee54e322948b30c77aac81a3e9e2c4bd5f8bfaa62cf1b4f2a75749d362ac5edf4678a35edaced08759a4de61debf29e679235fb5c67bcec62aed71d7170d7a7d2475d4e8e53cbf0d7bdbbcb1a9f2124ea3d24779276bd4eaa39c5154fc2bbc529db211ae55ddf531ae77d25771b)
(br 140
(k 9 18 0x121243531de09f6bd4e437516199890aee778516e4bcb0ccd765fa576509d408815b4bdc28811316b93f5d8bbb1a56591ae98ac658e5621176ad28ebf95351e663170995e14b18591aea3c8441558a9a8f212c51f95528812948999b8517b954a97d15698dbc5e9d737b28eb19a2c51f6f1da98933589315ed4c75a67375a865a3473a56a5262bd62d74b896340aca4849f97d2c75319e65dbe422ed5375059ba96351212b092fb1d754a3353b103094a8b71762c51e4edbcca8d7ba909a8abb532af375a98b4d186518b7a986bacc6b99ebf27eb74e8eb628a9b5c5dbad521cc9d99e6928f850ef485135d2546796ea916e2a87354a0467865208cf408b719e812a467d74a23d0bbb194739cd755877aacb1a573b106875b9076196422c83ade42ad5289b2cc99adcbf30c83931a7a3f951521f485224a92895d1cc548f4849648242502770a2144733e92a30d825487d30d02a320639cd72fec63dd33a3931798bb95d4c5b93fcd9e6c68f795b3d7a1849d44c4ebacc32c6a3a56a5193ae92a44d521d6a902f146796e40ca3d4ccf528e7256f7a68952e97a3d0bd988d79ba578d2b56345)
(br 144
(br 170
(br 94
(k 6 9 0x27e6b8d73988b47d4c899d6ab1161ae8b208f73ed022dc49a14c530ae4205ae758d7a7c6c798812560e35c8b2d4c3958f733df745)
(k 8 14 0x35cc513e5b9522ed426283931572450a12e4a94292b7d0c3848d74e855a559a53cc28f7d8ae28529e3d10a6d1425f96f499544da9f6d5c87bae58a751ae3bd9a2852714f2aadab93a92a2dd8b4d11641d1e26d4f5c9074ae8a50d9741efa53543a98ef8d8b946c5ca37831ae8713b4d0a346ddeabd986bbbc2ad16a9adc5c9ae53d56e72c6898fba7b3efe16e751ee6b8c52eddeab3d87799eab1f661884849862ed56812852aa50cd4e8bf3bd7d5584599b6f5f43cede8119ea15c8f741e36196cf28683adea68d))
(br 162
(k 8 13 0x3039d20f791ae16e9d3348a33d2a2dd8b4d17679986184fb558a93156e5d0c25498227477c4c4e9731f1735b2298d41d0a3bd074adf4af9de35cbf30e3e5d4c328f85958d7ad89f2ac6bdd46be2c619af5fa7bb4146a256c5bcaeba41f0230cab36641c8ea59446ba8e2ae56812c94d2c74f56f1a41ccf568b763431a765599f2b23ecda56c6b5caf9132e5574716e52d9eadc29c558c8fb5c5d9aea388439b2267e3467ab6f241c778cf83aeca9a9e33e0ed719e5bab6daa52ae10307b3967958b7dd69e5c5bd1ef5d1e8a8c7c83d6c5bd3f1a3ed5a20eaea2773112409476047a56d9c2b903ba98d838bb62d3c6b8cf2de0e2ff1662d6f3a0ad154b8aa4c5306cf070d733c5dade0e62d3c16e3f3060f5b2aec59064fe0e51eeb1fbc86bbb467bec6b95b1310252a365cc1edabd)
(k 8 12 0x54d4323ec58a7dfede8de144251f1af4fb7963226d7a9dd4c28814a8cf3bd4a5a98a294ed14aa48a3a9509c2aaefa23467a94b68d75b60e8fab68f2767d985316126159a47edaabb794320f9514a56dd4a1b148999b9d195a18ed5a98b6da9d746b94955953608d7568d72fd3a10273184bb5c97f33484e3455e2c6b99b7d2de26d2b5598d5c94935ea7951ae5d989a48c32ecb9c58d71aec4d26a647efb755285299aab12b5591a5ee54b18bd6ba1261dd52a1ae9d2da61aac478bb558d75ca942af6abd5a8ab13e5ddbc5dd4d8b4d)))
(br 128
(k 7 12 0xab2fa9524ec559461493a12c522927caaca9911e49ea624d56425659baf4b28c34a8b762a345453317f3f9184cacc58e929f8bda9e344c9035d5464e17ad7206bf2ae9fb3e37551574ff1a52d3fba93fa894b2a6a5276953163e4dd3114b338b93795d343ad5230e0613b2727f1b5982ec9e560faa91570324ea9acc679872b4c91b54c2dd533f1ce67cad4b45)
(k 9 16 0xbd47c8fe1499dd455a7e5858b9593f9194335e376522e51e3e234ed9593f2a72bc29435f455a2f6fb28ad0726926416f2b2ed569b985a9944a4947ba8c5927b0aa72bc2a0446840caf0aa152855a3e4edbc8ba4f6122e81cdc95a3f534a895d9477a341cca2a512b9b91ebd62d744291214f55caf0a2772bae8626575d2554a2cc5105d22e14114a595d7473a553240cbb19e8fbbcb888333f12ba8cfce8ed19e77a970b2b408a5ccc5b8eb6bcbc3be6f1b0815d9532ddae54d3fa3c7c8fa6f231de61d1f54dae3dd7e304a318af735d6e5acb767cad7b451539b8bed5e925267e30a56bbc5dcfc6b95a27c81246ab23d76bd8f84adc45fd8c9996a4ab5cbe94aad8b8811869517ab593d344c5de35cb310a818b7976cf2dcbf59cfe4635c988cf2fe6eef1564dd9eb38d8e71ee67a069f19e33d3b408a9b3d32b3938d72fca7943778f75faacc31965bd163dcd3598b9205deb729221475595020b2815288146b3e5755)))))
(br 166
(br 140
(k 8 16 0x26e4bd3b30e425c6a21a44e8f37198ad42ee12952772524a9d810ceea6206392ea5a966694e88b254a91868915a334ea511666785a904ee69558549473b4bd3f4788930a54909d0946a26846905b9a53a2426955904349212ac8f2c84591e691f6ba5494662424519e63cd9f4523c9da87531ae5b99eab2ba5d9861555d21345108c32575d029213ad850251481a048ba57615442075d34cc522a526e19ea5a294b98852d1452cc46bb0c92cee069f8a53dc5aa2f4b26f4512a5a94aa2cfdd614b751ae9da0d5f87ac45a92fb192fa7921b69371eea5a288f28b5127eb8a04c184881a9487a6c5d9de4859f099d85aa6e1f68a7316a4aa3c52aae6252ccf1456ba2f034fc6b99f0961af458a1a276ca30d2a35ccb30d4a2dc81b0d8a8d)
(br 134
(k 8 14 0xbf2764a85554c845489d53d573326632cbb9da6c7baa2b90b530448aed3e4856f2714550881c844fa84895a92ac327e52eea57d275c68a40c9524e95e4571ae97112b4ec95552ea819d46b9d61d64eb5c0893ad44ed559913391dd4caa4b5da4899d7493861c9d2b4524f55b09274ac7524e9512b93ad46b9459392799c96a2b1242a892a2e495a0290b325b6aa952a9232a32b2765cc8490d54b6a7695ba85bccc73cec60537271aec31876930349246b68fb515a9990d7b9e2581277712e369092d1f12114955892b4cee35124e958b1229274ad868abd039ae499ac6ea5953a24e9d16e2e4de458a161956aa2c4a94aa34a89254ae06245459992b4ed361d492adc48e8abd758b5162a4e444ad84d2a8a32d6b51939511ae8fc0ca8a573312ba2c9d8699)
(br 146
(br 88
(k 7 11 0x4ea943ee0493e44a2a5621f53c8aa4c0a8a5caf46070a49c4e9de959278be05522568128a27743a920691aed644cf0249d3a558555c9a1636a74921e93903c68b52078117f455497a2f452a3cab10fa797e4d9229daecc4a98b226d534ad525bd3720753ae895d157b51)
(k 9 18 0xc2bbca2cac9399b1725661d2baeda5091564ed246b9966786badefa19e99dbd1e33c5b94b67a042eccf4198a731ae8fa28751dc73a247b96e20d2b67a05561e44ad664588b3b9a41ea9228caa4ae8a815c97329f3b29f4329f334aea7211de564aa1e41c99a1e4aa81d0953517222ad490b740954a991e2ed578990a84409452075daca925a5492874245ca2d6549c8a448185594c7bae4779f44592234ca68fa78bb16f2145ca90aa636923bcb3ae8f7909534f1ee8b89d2e642a4953733b8ef2cc79166b92a537311de2a5853b9453bd120a3214d89bd6657511979884ed470a1865d8cb55a94528bb40a8460a4e6585321d7e9d909591665dc844ed4552294605038d0ea295029da4bb47b89da76de4acef9ba8a205695242068a3aea7914888114540e04a9e454254d0317e55aa7492a640d5667aa662144779563aea75d0fa27656a9a8a645c8ea1023cae4259087d60851a893121298aa68f2625cea3372426ba62ab5a93110998982666a33710940aac6454a35cf32ae6353ae8b98edaf98a2bf63c8b321e703213041a7522debac093331147c492b4cd468abd))
(br 152
(k 8 17 0x1f4154b55c93a6552a2118a3ec7d1cee47388f3a88b26c8f3e94425de6514b93988b478b74e8fb22e7726cad558cf45ccb2ecc3034599875d22eb5108cf20677aac8223ca26909b1ae8f0ea9d5a88b1d47d17679528bb30d2aed29e678b733ca7dd4c5a284d9c4692a51e1ae952a5566357551572bd1864e92a19eb930c5152855d3c5c99b3330eaa655a15c45162a345693acca924cc4ded6e213ab5a2971b28e7aa9554a83ce844793a1655623ca7967320c4abae8bb4a9a423cb9a78b91f4693b9274d944818ad8ba454a5c4819df55242a52551a1a4348a21a54a4add56523e4789b55ad4978739187d12b718fd157a22eb50e2a291443d4b5d1561d56a30d4b4914a5aaf40c57a55a55330918a4e8a5d149d0d2ab23c1a68a47a55492a54a23f3712aab29e97a3e8ba3d7a45c16b6b3711f5316e9d5153301)
(br 144
(k 9 16 0x750fa7928b012a6a10f23ed8467942086a63147916e894e83933ca92845a986895582147e242dc7d1c833cc35c93a791532c91e9516a22ca955a244208495aae03a11ce798831e6891e6699867da28ef3ec6b9dc5aa1275558c332cc518675196619f51e51186798c3678e732ca1b3ea612467a2e22cb320a02b74e884b3c7392efb25630e2e319dca1a7e8fd4d56554b732c838fec3478975f461d143ed4ca196a22e641572a228fb612da14d6a229041ccaa068971ec9de856a215c9a4a596fba99150e8a2dc6734cf716ea98a35c8c349c50946b9ea9546598a9d1865588bd28ef62b3450cf32acb97d90745849e0ecf2dc83b5d8745228772c2bb2c28fa864bccfa4adc8fb0c53eaaa3976ab8497b2ac99a77612c299e1495ac34526775316ba5d44e8d3d297dba88b62923a2adc3eca3a28a3479a55cb0cfa811ae4e91f13f6f2928f13e50daf531436b986ab5a8584ab23daeb727655aec5ba76cb30d4a1ae55aec93b2cc34a8fb3bc6b93e618d752c7c30df6afd3c5b9ce6b98743a2bb45261e4ee9e8f94950d9e47c8f99f8b1f667a0cb9dd4c5a28d73155509db5eea62aab532561ae7d5290733d2a62d1502524a7cecbacfd331f6a495599a7f5332a93aab611f69fd151e4bcd71ef2b0776b987331f6525d73f1d639cc235ceba99467dced5631a22cd39532a3e83ea04eb7529e35d866957599d54b8902c5116498791a48a22c815298b455caf484936618bd2ad2a089669a6b7143679422a502b916ecb18dc2897478555c956c3528bd08ba7ae42e48199b3445a86eb11e50972c31de2e68709aa8479f465956a516e45d56cd15660ae58a8d)
(k 6 11 0x2baa52e375196b29732b54a32d2a5acccab96a594d297aa52d61f2f14a9f92b1f137398ab8193f54d772314a2cc67aaa81c098234ab3256c3270bd3bee24fea240ca554e4745))))))
(br 172
(br 152
(k 8 13 0x1673724e49c9552d54585564789f15b495c867a5467aa477a076124e524c147d4c23495ba87799e952a6c245d3fa1a5eab13e9f8455bd53a4ae5620ef27f8bba8ef33ec24fe863be5eab1de8b848dd5561b4a9b08d3a9a3d33151ce4e903115b7d255635a65ecb5d2ca5baa66e27477aa4d6955d2d2481d76a6176772a681d3c9b1ee54553b996f4d8ab21eef54e9f5d206aed254a35b75091276fa2af5a13a1d54d4b5d1ee6a53a40d5640ea654d179baa56222f99525db25)
(br 146
(k 9 16 0x4ad3b4cc8491e4cc659d49dd953b6f0ab818d7778cb30e57370bb4517e40d33558c32ce6e1768a166f305d59b9ca2b0c7ba12abc8a449ba1a10aab15737517021a7535150dc8a84388d6cdcc297f53368d740c9bbbc55a272b548cf2a6b7d96ba28af73ad2786d441ef65b78c32de6e5c87bbbe8a2dcb919e4cd9a2253bc502933256b2dbc879de43e2e5d49d95cdc3cd3b7d14777a5745108459548ba1467a74ea40ccf28aef1e62eddea924e87d26aa2e45d88b6688b428b33be8a515ad117852aa04516562047220681c4d74558e72ad2542664e0d1467aa439e8b491453b9123bd53a78ab95d74a284ef06563bf5a2cd522057d516ba5169381285222beb910a51256778ab48aa430cef0a948cae6e3bea75da8a94699864e89d108b9434ea1b6aa274a534a750db55c886d14a4ed57421730d1a6a9488b92accc9b43ad258226e77e642748b8510f4de563bea6a926e55abf0da8bb4369022771650efa08b032a68a2ebad5766e13ad71ef631732b868aea9440e2caed4c36abb3713aaec37422fa9d6086d0daa957493c36a25144ebdcef0ef4e9377be844eb04b7a6654d7d8a985b49494ac6b987913068a05e29332074513a40d4ba297f52ea21f49dd8aa4998a5ba991a2a041f445d689dec4afe46fa40d4526f3352d74a8952575517b92b5464e6462b0dd49531747ba949b97540eb477a065165649e2ea92fa30eea8a85d2968b491561af03be879c9d4b5d28aa88ef22e2a6564e515ef0d48881824eb5726d17e40d3a8a90326f2bba8ab93b99dd515d6b0a812aea59431af4bbaa2a4dea30d2fa9992b43c77aa733ba96f54e2b493a95313a95aa45bdee93c343dd3649d45b99459590d5fd26aab1)
(k 8 14 0x1272569b8a132291529db5d26e2e28195a4f550cf488b38084099f2bb0aa2207232a25f93f4bd862159e1156f2b15d95c7d323bca4aab2b2571f76d144cd270bf3ad850233ce7558ef479531729fa8455a45da167332a64588b5ccac8991e1de6d31291eb44fe15733f588b92dc558c360ccc5cc9c3ad5626c61cac75c8c61c9d0233c8f17eab48a649f956a98b9d8cbb4fd555c847956d7206c33acaa9aeb99990727e7dd844fae553938fb91ac6922fc77ccd2f49c67a5e16e5d5945ba8467a46c212b2eaca81c0a64b1ad2aa8b0c4c60a7f6b50e664ae4e44d075565e91ac68b151da9793b4bd623dd011ee80e549bd9493ad63ad865d1ee9795f2664eed16a618eb4c889bdcafc9dda3dd2f2aa57f02b0c9f2a2652720675b0cbab1a290327e61c8d2f28aaac9caaa2a45542ed26e4fe464555593a66930d)))
(br 88
(k 9 15 0x9d96b45e6e99dc45c4fa48a544ccbd3ead41064e5e9334bee35522695b12228d7a4822c9ea2226ef4bc2dccf99c8d2b2669b8b92e9334ad7b512964be468fd26e3452a6624b9b093f4dc2665f9531369a292b4dca2ceca29372720e93b0c1565645a7eb9a48d69726d0e66b88d47d743eb2a2e75b4922e959893f45d2f0bf53ede254a3aa6c28f0d78194f7796b9fcdc35c6bbbe9e33e7ea5c6c5f9823b67e3be362fd36899d753246a3975959759b91720f37619952448dcddd64ac75e548da444df6f6d9d97508dbacdd532d639d271b98d247791335291b08eb26f6da4877a5eab1168f1df1b98d54408fa2067d3b48a4ac6b9dccf2e92bca95f0e64c9146ba549996a5ad165baa66225eef20eb5caed23ac989865d3b4b5e569345b8c5475abe3acfa46d1652e66619955a847bbdda3bc8ba7e5ebb6da157152d4bd2a65abb6ba4fc4a96b0d14a5ad76a222cc3a2c642a68a9897d4c4959874532a1575abe8b9d09826b6622113aba852e468a5914793a626068b8d0da4cd274ed569253d5529f0d26785256c282aa75539524e1f61a51d45c2e244dcdbada89514c4c4d14606d22376916381d155d9883ec6d27a4df57b25)
(br 94
(br 184
(k 8 15 0x5d4ed2eb5128654d754a9535a8c362d7430d130eba7a2669ca92b2473329f3fc0953b6845a273330cfb5cd54628ed1f55da8c6447f2a54c4cc26ca43c97a1e93212b72caedae8eb4ccc32d4fb246baa7e54c938dc06ab312daaa8814dc3be67234bd1f86d24499320b2bb40cfa1cd121ae4725f651ae7b4288fa547d2568da649589587532154fa27ca342946621e4d711620d464ad36551ae91913a38cf2fe56851469da55024cc5bc7c6bc6cbec8c6ba672b609431cf3f4ec9fa8e3ee5e61e7650d2b28f23554b5bec578b23eab931a38cf9fa0c8fa5e33e7e35d4733e635f27e2be5fd0d2b53f222bf47989234fcfbb0aab75186458b99f8c395c1c7b9f6c59091b2368124749227612669592347d2b38d448da46c1256768ed9dc861b45)
(br 178
(k 8 12 0x1036111bb69730d0b79591b16e7dcad0248d8250c81ae72ba8891a66959836126e35e4633e575186d14ae8fa4acefb093b4cd82266851370d0f73ed14328f23e8e286e86a31926e50d2b5761253d3b4dcb1a56851ef5db48d744c9bbac47a370926e4dcb228cea7d075baae46a4fa2157271a88c08fb19136073a184da549545832513246d0a2147d2565b8c528ee4679a4a3a5699a291316eab1af4529f53ae93746e024250f2c687d4446c514296a4debbb92ea8d937ae9a442b0246d33ba88520671a890f54ebba1133a98d72bb0f9b8d743c54ad63699929091af1b13734d7440db9288ef34d163331)
(k 9 16 0x812564aec2a8d14626c2666a248d27a4c34b0b02a49952555127749b68fb276ab5848f93ba1a8e99d4eba47cafcbca8c9d3f0afcbca4c9f120e7722dcbf34e568b21133ae828e86a31915b58d75c4ad2aa9751022068b21306921739514538e2428e843ea66a3250a54848d956b5ca9212a295342b5ae981929b92ba529a499a2aab3126e90a9248434ad6625d5512421472a1f4b9bad261a15b1568fa9447d4a952d6765865f2108190d242ad4adc9435848bdd74331ae95314f4666e17eab2c6a3d4e424dd47608d0cdcab2feb1d4e635d11b9d92f4ec9ddcc3eafe42165a19894760d264a28ea18c39fc84349f61a6033110a52b722770354d5dd091ba4875d1ccb97f4390c96aa40ceb3044975226d730e23e9477220e4bee65fd8c61e343ee47551ee61d1cd20ca35f2e51d2fb997e212c651d3fad927b993f47edba923e7dab48fa938dc48a91846ba2cd49f493bb4fb11241d1641d8633cbb7d8b73ea947b8ee8397e8520e9540c843de8e5265e51e765267e49497c8591608cee26a3090f246d63928d7849a9030ea50a51cfb090cf4dae721093a14c6426ce3e94772555471f667c84c898b0934cc4ae9471ef3f2073b90925186a324b5324b696095fa88779446998c668b7d)))
(br 82
(k 9 14 0x97d749585bcad49b0a02a8d14349452563125691ae84ad5603312563bd432132bb495d3bc99e4467c24c4d25221ee95a04a9c24aed254253c2ce1495d2481aa69bd74ba99a33f123ad324291344aa4a797661a44aea36a1a8917103a7cdd530ae9474243d1b4cd24818ab2dc9b4caa663252068b909958ef4ae8a40c77e45611862acc319e9dc8c952230ca95155d15291a88ef10a4883d2a7a9156411de9134d766319155288cb5550258551a293b23635d02c4d8414743510b72cd3a57d5662481b085dced33a9d746b8bb2dde62ecb7438fb5597356c6bc7c6b95b4916f43be85b904a10b3b91765117669cad164228a692649594459a44b98bbd091b654d2084692a7a525eb5ae81f4a234df68b21988d6cec97a675d2da61890db743511951865d96b21256da11e69aecc63245c93987490b291322a4a8465986624692dd7631345312b725ec3a4c84909521e4cb07d90a8491c48ef487424cd442dd5190921a4cc64aed)
(br 146
(k 7 12 0x5c9224354260da44f86be25422acb74e8d7548ef306d345303550d74e899936939969d28a4ef5abeae50227449f1345145c4ae542276a2a0583490d25c8b75253a6b53331142488a1caaca24ca10874235c1c946b91035ca4e9d0ba5baa712434a2afca2add3351)
(br 152
(k 8 13 0x5ad1b16aa9df45fda4908ad266e3612e3490c1266e268499a4846cd223c9dd0c844cd24a9a7e8da87715a8cb0d261932b54adb44f91a2355a34d322652a26cd72de558d7a9c8461c656b5d13a5aa2a264b5188b546515228d734cc34a884df49fdbc2de13531af37ae8992e72b48c4c97315a4d9417d43c8443ac75d3489b2e4ad2896146c2ded656c545a93e568394ec86e2257494cd144e97f5851bb88cb25532254790dab91aead2662b55)
(k 9 14 0x4acb892369142235855cd8445e664bcb51772318240caeca25537ae9532ca40cad27aa89bc2446ae45d9862346beb5890faa15ca0468572204c3998d7918a12e66f6117f9b9a15c98630e7693b062a3dd2726c50b0caaa2ab986d2447f22c0933b8927a4899c4d2bb08992669d95395dc46b95f93e26a22dc4ad52d730c4ad02b9312b093bb8da4b08b9c48d7b8d262a2bf89312a4e444f93227d724e92b27d023bd2b6091347c4fcad237112bccaca4ad37b8923c2995ae881a4d849591b52491aab2bb8d46134506bdd4c3868c34fd2f15b3bb69531ae9dc34508b561742c48c35d5036da49891528113621cc35a913568b3276b54e9a4a995babac235e863ed5f99861ad65f6d30a4ac26ba434c2afa05ab5d0ae36da88bba5ec1a1c2ed3e50d2661d7c5bbcc6baac9da4e1a51227d8210a39145422dd3a49d5395276ad8c34be3e4bcc3a18d724e61e26937d246618b730cafdd67644e7f71a2c848aada4bcd6cceba5b41f53a712446994410e86a319)))))))))))
(br 139
(br 94
(br 134
(k 7 11 0x4a559534accac3ae525d672106923dc7ba0eebacac44a6ca212eba694d9c9091f692c1212595356b92d958b6cd6722cb354a54da384a90ad71672b2eb47408b54e44fa8f654d58212a690d36d1ef591f563610ab273599a8c349e9235e9b01)
(br 146
(k 7 11 0x56572b329e9daac272ab4a682608b390bac77859bbdd62c48dcc5e70f102988af2e4e260521628a72e4a3c6c38b1e4e3ac98b3c5cb1d52fb156498589d67251df624296a7eab2b2a0ae45892da0d4de71305cacc3f9275387f4bb0de62fceb262f31724c541619d7634f8b387858c6450d322cd2671162a09438d9fc5393ea96b9793b5352868fcc4c12a6b11723ed067303)
(br 148
(k 7 11 0x12729695c4c1d626930c74ae26ab27aa78af95bac595de262ef75c3caea5a504b534aa593893a549fd951a3b6865852128f416296129eb0962bfa7c46ab52b51e6afb27250d1b619f657cc52ca52addd707)
(k 9 16 0x6a4b2aea2bd8b592ca819272d4c5accc4429894a8b75a93949d8b4118a4cd39a09034ce634d17e2ad86ab8aba59039f838b5cb7b0e6651d5718f4b1af3f097b098f270d7ac8b752ccf3249c6511a236c39515a1a4c52d6c2bcdb4a7a4f311035589563a6f59ae8f32d69dd842555e0b6da2bcb5ac8b72a54aab12ac79ccd44d5164dde64987f5995621527438ab24f355792726735618ab2973511f272a47badd4b3d0ef9892b594559669529475b14779076196575d24628b7ba8b7316cb31ae8ab57c75966ef2824052b2da7f0b2efb2856a36ea852829388598ad461965405022de8243e62a50eba090398b167a48d3159498986a511a98a5498956b5a6c2460a263dcf3b0a6212a89acc89aac759fcb28ab5aadc9598727156c584cb4b08d7ae92a5845496f5d24e5bcf54a40d432a455adeea5841e6815d54a1a4b72a56b3d098d0d274a99520eb71e6a95292730d6b5dbe8c516eb514a3de7256dd48998b2d1d651cd72b54a5acf682234b711a83a4e50c7fbaa5449cb72aaba3ac7dc9c205d6b72a74a5bc79adc81aa6eaa524e40cfb4790355ad475a0e2060627df6c5a6857aaca5a3ca0ae4479135596630c45aadae30c89a3d3779c044a9d6899132266b9572a21c8093ec305547b5cebb69133ac4ab0e625b57927ba52826d0cb5d5c88b1ae7f314a952c0c2dceb2bcd257d41b688f5054af71862ad8e30cab15b33ec283b19632fe67a34a95697f18e1b573634f846b0de6fb9ac8444d6e56c3da828f578a999e63c4d2623c9d88b2c3356ba9c4994ec71ae49afe063dd033cc39a1f5320679a3c5a53d81cdd6612f0714d9c93b52e8e19ca5a3d3f0313781bcd862bd411ae77c24a089ccd52d89bdc4e49f2bb4761a26262e752c0d5719))))
(br 97
(br 88
(k 7 12 0x1274b4af95f50eca234b312e81ac88325c4aa466a294f32372b12a25ca53ba0c2952e759493549c4bacc4ba064afb1656995f22c91d9433d651a1fc4fc8fb188f6ba4455ce43f92f479a8d34e446dae9ccd4b7c9e4a12225d4a49a8f3714a49d4ca3acb618cc0c50cb7a489126e5bd24b6cf6e223c4bae553ac88b51cb72465bcb53d27e96a734d9494d4e4b72665d6728d0759cd0e1a117391d645a5e3307)
(br 82
(k 8 13 0x44c45ab7072064e507a0c644ad37a0947acc2413eeb15f3318b391d73f83921283392c29cc9df72929e4e63e58eb653cab8193313945ae48f8384baac98a83372729fc1e323ac67cccc2ce445cfc9089f1dcd2d3e4e59ca19cbee5212bc2a933908d4795721808d326e83a7c9ba9298a4481c054784d3469a5634e8e0947f2734315eb711f27808b72e234a3c84aacb91e680a0481a8f4190840921a6947a0c0ca0acb078c8eb46c2face49d42fb94cf49f88fbcc47a7c2be3f3916108339908d349d3950ca5f62fe91504ab13d5c939558f34be6e8dc860627aa7a7249ec28f242998af2d672ab242a7cde03352422433549cee485274087f49d3e3ce2625d31142b1a4422e6a8cb5c8fa6b39232464a0cd66e5ca7e0725)
(br 148
(k 7 11 0x28f2726b2d13e428b54a9151a679a9c9f408b92361ed6ea13a8c118e75a7c40a9cb28beae4639f4cd8aa851a0b740c54a3cfc2d56f3346d33070fa1829f4292a1fc4f91f470e25092b5924234d433524cea25c38a7c4f893a7d0ac514ec113e9511b9a8a793a85024545ca9c8d95eab15e2bc7d8a8559aa851a4c457cd459a0c456629188540a7c9f9d64564e96d1c9acad32fb)
(k 9 14 0x5d45b943a991e40d2b5592b63c54b2c34a7a4e49c469a6fb40e2b3128e2de0e316062dcd35949bad6024051584cf4488d349d4298cb4939e622d6381c944650a4a98a175191a7653167a44e5a13f273cd03929c52576524f01156538baad6033d0b73acb493a2658e07254c8a3a1455a5480b1450909b298b3d46d04ba9094a98a2e64a2856519a8498295081908aec0e32c546971175a49d44fa5484a670109f35e07252ea5ac35334d12e4f88f5093924e9f13f479085c9569f272a1928b527e322d4a124a9f25c55c4de616b612632516a5cc85f611ec110d4b9261dd3eb50aaac90d48a86021829122a47a329f18229eb990a334727a49e4292a3228626f318a18c55508a727e4292bec4f85550c0502484a38915393e23d4229cc50a7b9a7e42316330309f48857d85422848327e42fb1155591e11eab608ab50c050d4696d1a6a115e2cee2910c74fcc44f847a7e6211ea72ad230315e29c33aac3398e45d644586755cc459a460635c57a466623c6bb1e4f0114217e9f35cfb3ce63254353335))))
(br 91
(br 131
(k 7 9 0x11516b6d4245c929b29153ad6435d16a5d3ca090940952a511545852a2eda1cd65668b92cb294b6b225a8b52e9ef31332532d698c725d271311a25a9cc34a4a5b155893f4e44e92ec513e3ac5434ad6521af294c9391af212729fca494a724cd3951e434d14f90a1294cf54aeb)
(k 9 16 0x589022359a5064e32d5e22c479445993123ca34110647ac4a3a568152c64204a5a08c14c6fa102f32751e272bed04a14c55612b29edf41166b127a28656a55c92b63c94235d62ae6a166106a69789f40d34b0cd49dade53ea74152c842ceba409493a84cbaccd2be6a1e74f282cd13a4cbac58abe4a3ad6a1fc9fa42a08b958a2c5ca7c9ea9e66a4e8152ca455a32252cb2ac52e4a750612a5569da0e8e4d52d283250aec9696596af29959352a648516a515db2ca67214258ca476c855a2cb4b49cb2a6b391ee93a73190a3a968d5066a625412a6a52d6bb210ab4a6824fd21a98af58c94b2921506a658cb5e71313b529297592933492a3290a956608d90a947595f29658949253dd4c5c93b232527309d286523153258a4c349624c89f529299992929646b3779292d466869cc4d3650a565a629388b49572b113a778a549d022951e9b8589ac94a2d729f2929e9259b937b58b9ad9254de9631460d3d175324229c38902c51165089d40a9652534c58ca35e70f116498cb8a8ab14375454ea34d1a0dab50a196d64075cbecb492e3313ad3532264c70d7a6d94a6ad45995d3ad1ac5a0843da6465664644fd25d74d08195996465372acb92828169937485d75d1d627e424cc69a7d472caa0cad0232d471032b50cf54b09133a68b99a8ef3b48aa358224b2929a4bd15b0a644ccd5023b52b16a9915f355092b4d527106af1a6b92b29cc4c3ba6657a4e2bd276596689bb4455357594b89bbd630d19a2a7311535acf4bad35322723dd2743c4c6993222e66d715635d32af9a8265eec51034d4f4b78c79c93349ebb35a0887a74a99cc8f12b7baacb31539cbcc5053a47933a98d755866a4ef724ed7599594c5e73d0a9559132cd1e9bcd54b01))
(br 103
(br 101
(k 6 13 0x2265491b9a8af24686fb143959062be2648450632a1a6a93ce42be532b131a0963475284ec9489a631948bdc489154d532534af1573552c0487840a964f09)
(br 137
(k 7 15 0x10710995a5c568f6418a1c847b11a3ba0d5e47bec2e473298b920cce3d91e31caf2733f7d9398689ccd60284aac4e4f6272a799c9c9ec48a3d564d55d123254b69651eb64b53913a7b958f74b53f253397d8a5466124d53986849d3252cd602b3091599722ccb9638b94b8b32e5094366650d1921b354955e93)
(k 8 15 0x262928b952bdc7bc344292b52c244cc044e6b22e49cabe9f0715a53d2d4954d14298ca541121a794392a942b6629d9214fe9f355c88b4954f4ec29517315884c93e2c52b311325888952d3c76cec4a8ed4c96252aa420d4a3b49cca52a26454ac45ca63298aa3429ea6a964294931163298a87f92d0c949729d9214043dce4e653d3b1727ba188d4192949cd55efb25a4d5439f895cd59a3b51b495224a54a272a92c7352c6456564d67343579251a692ae477a94af7b8ef2be1a1df2b2961234d4113252cd602ab29e206520a992d649cd3d7224695a36a52e49aa4a91988b928e95a964e4ac99578cd24b31878b9095a79219d89929662d324a90aa43a922528756689f2655f357d8ef1deb933499abe1a4548550439a3624475215a693a649e9414c495cf5a64cd2b8c90f93a961211ba1a944c96d52d0440cd602b3)))
(br 88
(k 8 13 0x4aa4b0d21b3b25b3124a96c4c4b5f62bd2744e1ab51f6b91a657b045790e5995681afc9c93e22693c6495c95ee5b5352575911b6bcec525af2744e1a4d606cb2321f6919889f57a4e2bcab898d749c57a06ab13781acd7e4a481a4e40cb3a1c9572e70ab0faafa7887938a39031914d4aca46ba6293c558232b271d693a6227e064b53787a27190d353487cb52a5750f4f54b29127948af1532747c54a7a265355993c95961164ba94b290f948ab14e4bb4c87d0d27acc54699162cd4193c9572f3)
(br 118
(k 9 15 0x931324253e29526a1212558fb425274fc84909c4539ee44d3784a0731122a987f3d91329295a7b0921281cc5324248d902949ec84d4c94a432f528fb2a651e964b6570913a55cc53eb30833992e49884b4d4e2b4872449acc448c4d56122d32124fcc49ac4d663cc8b27c931223bd1aab2cd5ec10ab548951a649acc4ca2a4aaae1234c90a6a4e676fb578af15a50d22fb0d71a695b2c2459957039888d13e20d5efb24b0393b1c9a90913a57b28d32bd43a9891425433d8ab44ca712aaf1ae89d0c48cd457c9d322a72115e84d0c10922a7a2684c644aa132752889d7c38d3d2f23d26157091f731213434d5191f7274f898a26ab24e9ca26485ee86abd1acb0738a89d21d6a26ed313eb31deab42886b4c27612ab6b884b4ccb5789f93afc549152bc94bcc639275fc0c1d5de4ae869aacd3e4547da267f16a2ce2a5264b430baa92364c6073549898898abde64e607150c77d8fb94a1b354688d21a751ae79c5496a2635e1b35113a1c95564a54ab9)
(br 121
(k 9 15 0x2bc9a96a314fa2d50a4a9314853a3355a9313a7baac908fb378f7918c1ac8b941d269aa7c698cd2acd74985d41c87c8c599bc934f8489ae7792eab19a5c8b365a4c6b8d75ca7e6a751276297590a5a31632152cd1564fae64a18266972ab18a609035ca4cb09155ca7e6a0ef5c8eb4e9423acf753a4c43d662cd729f19aab94a0457862abdf62be0e5acc520462a2a9322b47ae8853367a304b92424658a15f13608914c5964559aab2264a5722bd8a65a4c48572809f67ba7e6a4c521121498c5a39134066b5d19a62cf6822bc65c845c8af62ca43ad8b19a6a34628b3102cb9e89bb166a09d98a4ecb1164e956236a6cd20e7bae44696a2bd9a4c5135ccd642157311973d05f4c50326f0f6590f49caea4428cc58b4d0f7658f762cd6322aca1143b98f7a7cc4c89272e6422a465d3e634d22653e633517249d022beb324ec548859a4f7321f4f98d664a1670f18a4124a43d27ae8c48392744eba173279ea6b211de34cf63be5e43d3e32d1aa10a7698a76295627c3f93b272268559a0652a516a24ed39e93149e6a4c465aac8126262a3c2ad97358a865cc45998a196b3408ef5095334e6359157351963dd5e599813ed8b4192843d5ecd1135989f49c98cd55ecb16653b165299)
(k 8 14 0x11a66a9c46d1a4cafc9a8ad2e57e14a8153a0c4091a4c9292b4f645863ca446a2c48493ca51a835794efb172173352657e29499538c12e4a77d860932af152c789a4c818fb257192732118a5fc050d29e48903669ae4cd727525648572819a8a113e95a0281a09094b52553480d05324ac41a564d602c527292ae54a4aca788d57bed0d94aac6b9729682553f2721ab92266b9132852240d72759a85cbdc938eafb9489149cc520684afd3220719153212732529a4d64a84ae54ab3))))))))
(br 103
(br 148
(br 131
(k 9 18 0x2f55d0c399c34b08450f4a3a9c93a7d0253c61b351a26cef4aca7a7d6231d5a5843685d1547d5d9465396e811de22e56b10fe458fa66a3542226c72c72b4cc5445a422849d17681136b17785da0499638b12657a274b12832b48458976a0a42bd329712044ec84a09032b1424eb1c54cfa2ed2b40af4aa334b14ac9f142c74862b4517a434c7ca856c84b1b68692059a204b1ac9511415e9568a284909628d18ead8ad545797a25a49e8abd266820c2ad1369d15e1a55a8d093b6834a6d27a2af6425754508ba2c845797a99274e24ccbd13e4b5761257aa329d0229c49d02bb18eaf508bb1335dc344d8feef2b289941a2cad62950bb5e89b2345194ea12658613e4cb0c4f93258d7a9b9396511a40d554566850aec4d946bd899510c35d2e33d1429ea1b65242484a740841a6d7b451361bd1b155ca145889baee4e2c4a0aee662bebb8d8ef1465da057a3ed332678521e7de5435e9e30f0a53c91b0f2b3d14e32b430f32361845b4c4f9fc9b7d91b44e834532a0aa692ba791889522d423ec5e99c99dbc2c99b4340d342ec5d93e5111641348a32f4b74094f30c5d97a451f75d3c88122d4355908c30b790d743f93b87a668daec50e66cd09f2b88b5c93a484b940a14ae95e2852a5e95d4fce656a5)
(br 134
(k 7 9 0x1772712a2548aaab3b59c3c5845bd1e1e2764250e4e2c30f34e67132aa5d8a334e4631cd32ba92aee261af2f09b5dc9c9c9652c5764dc4e66ef09b6b9a62d67b14251cec6ba72ab2aa4ccab41a6e2628c9b0854db4c6b8855c99ab31724caae562743e9331349c4e87d4a8b145ced96f7)
(k 9 17 0x24252cab0ef49af43d94559d4c8c8ef35485ae2374b2aa9a8b3aed1d3714b4d8fb4f12a499513e9644a9666726a2cea2d795941254aa8bd308bd37ccc58c945e9367d9c885254908952bc36d7cdf4f12a66e42576625089558ccc638da4aa655a136b109d76985928ab4ad32b316692a043491a11532c715e588b14ca55062e4b11634b0dabb142274d22756246c6f30d4a49d2b24e51cd532b323649d351464b5767bd4c4dcad66236c390a041bc57d4d6624f3115ea19a8ad30e423dcaf95a55e7131514d4aed155a2cc59d2d0657456cd4a7977451062a73753d5b559089aa8aad1de8fa0c5696226d42bb968aea6a18e9bbfa5e4d686ad2c673a8e8329ea3a5ebb998b2ab44da744a92eb118e9aa349aa96722b4b7c84a3cd4aaa4b5328e9094747d876313d9587731d7656cc451de66954b4e6562949f94a8731d475d99314b7d544a156d14799769592b19c90ab5ee2cc59ab4a9ce44daed0e15b452735563953a3d3e3648459a147d1de9593e17c3da2ec2196428113e38895d3e428d0823e94f21469b0c8713e36a6c4d9f5022147f172419547d46a845d8ef9a8bb5987f2bc97959374ed3eb12624872624313b388d2c6762bd42ad28e2b4b14d9351a72b5793727d86998abec5e8b3a4a4965690c4d362e48b25676a64266a3252625b8669ed2f4dccd664c513698b3485964ec8b24e26d3ba48ed29d25a9acc9da633f7984daf44db1c9cd4ca8840b4d6d0cf5f54573591655e84c97a9ba4951137159f8c72d69b2bea595cc44aa261cd4a3889f2f51a4acacad6c716663a1c25a9d474dcedf70f)))
(br 145
(br 154
(k 7 11 0x3b4a2a8c76866aae4af726250e8a31cbb4962646c2ee92acdc45ca8b212264feb24de8a12533a7d844b572acac62afb24ea9a6239d4a3ec8124f4f24ec315293a66263ec46933598a9138fc0489959808cd2b35527ddf0d)
(k 9 18 0x86a13490699ca444ae8a9e90fa4a737127e49e1a21612a112a43532515130b384a64a2a748a952b94089943c95c247da8b15465224550d28a4acb5436110a4aa2a9ca9296a7a434a924e89a7489ab68b2117da292d4974248509142388e4908ada2887121230913b0db89134b5335128aaa9f65c6273117689a1e34d5584a32928a8a1f2527e5b9492974595c2477a5719b2a9441caacb459d16123ed092027da04848cd7dd4c31df6ab07f7dd162a3ecf743e4a49d01147073be1a081a2c252552d64838d749e1a2b4a18493b49e1e1874509f61c9c7d9174f24b0f24f1921e9f8f73ec619f68190c2418721409570152861c8493c251924e87a021f721848b986d5466a329518e1861a4050925450dd6428c9d51a1494958e1c52759c2431e130113b0d4cd3457eea92881aa8a4c8484a43614c48993351ca925557424fd4910f52cf5252ea226c318efb90a1a92d54136c326f09286fb908fb98aa345be842d4440d2453d314654b3d13da7a63551867da2652cbb849332ee1b45b88692124be9244e32812e2712bebca72a494f9ec04968a7d16128092538d4496a1287cc6ca232c328b0949ca7a32514fb84925879cc7dae4554aa48495ba921a2c347d8bb3ed8642483d165e46a069a0b7a2c24a2a5b0dacaf48d939566262262e557acbee2a44cf78c899a5a755548cab2951762ed7199d145163635e6693bbe1ab1153a2852c9c619774f0bb30d4a5ed164215b4553d3141df627345272a2c947bcb47d9ee3dd073eeab218996114a96d94a4aca5254b4d2324669e20ebb20f4b9596f9f8812dcd3a9d1473a26312f75b88544da641e4e2cac7a8d5612595611024ca54546134d272a490946d39a990946e7f554f60341))
(br 151
(br 154
(k 6 10 0xb0bb459a64a0a2b2d25b19494f711f26f450ef31908a949626fb23650961264b113371778cd5c5ef0d14552893a958625d4e86856bce2a49cfb1f699898bb31e3f01)
(k 9 17 0x4b53122aaad84a28fb92d4454e5a5548ca44aaa06c254c7dc96a21376d51642a90a2acd0244d2548893d164298a748ca1298a42ad0a4ac34586959257611021d6b3558a9152dca2acd4928b3f9690f14586e447bd464a1f74590a845090d2a486c56c21ef25a8a6243d09404a1c34598ef2cd4243ea298c94849091e681b0907b8a622bd3f80c56b299149599518c840a1f5d153459090f928a2c6d392733d2a28d93d4ad664fc2489a132525719b288793da4a8b092923be263232b87c96b2a514780a7aa4aa2989014350a4b4ea4c52d25b654a921262424fb90d74ae90b3d52907237014347da6721aa89b1af6113731263514b454861df60f212ca908f7b8c368a3ec466ca3ed13acd4487cc64abd2ba2cd078a889d945c92789a2b599289cdc492d6492a8aacbdc2ed870786ac484883c842aabb0d20f194048cd952a34a5e95393a3f092131921e839094091e558b921f091f70714f01cac854a2948fc243ee424cc0495c368a1867da03210c32ac36aa2f4ef1514ad72a9a6e63c3d1921e58c364b4d22647e9a3be7a4a8aec4c84c66ca4fc5d84daed7a8f93f8dc249fa57012da2f6122f60f21a291b2da49e0f21aaa4b41))
(br 154
(k 9 15 0x4f446d8d9a2f4a5a289b98c8473c949b8acb5e5a2a4ad12a918c951928768b1a0c652117b2573848d8d552a62ac83aa88d9c8a0aa6ad76c844d8c773c95f62a4a112eb38b6d4dda112811dc40a4e9b6196d4dcb927e9b2378526ea2972ada0c844c8c3b78bd2057254444c6c48ce43bc86a725296586a661a4aa794b516831979c4c23eca46961a989561961a78b3d84a9cc53253c61dc456a8b2126e77a8e54cc34de9f6115a4ed33312c2508b33a94546c8f4c84fae51a30ca7ae502f315e2bd422544857661936a1408ab2b4ea30c95106af2b51a2bc61d6448cc562e77dc5430e6e3cc65a9e4e0e69917b3715252a3c9096d96a568118e968a349d86204a5a088159c52a5e9ee7898a7d4c39903451163a91ae78a8952944cd142ee4f3724e5da7ee78fc04899ee15481286c22b313a88c3494939618d9ef3b1da7b95992c4c8dd0c44ea22bdee80cadcf0d)
(br 121
(k 9 17 0x8acfd2b1de9f9a477a567b2428d242c327e52d94a2915b2ac44de5a6548ddd545908f7929218caf49fa4a4ae2a80d6453e2a50d3f12a54c849b9eeb324f2b899371673b49e1e4660e49498a329289d96bb6ca44c89a1f2526295dc5625d59527f45554a2c6caea7b0f145b8c1c29495aea7aa2c6490a632d09fc8565898b987c9498a7235e7b015e92724ea29279c8712a2b387c945492a4c6e2a28779cc8151532285db1522b01acd4c44e422bd1a4848d292909ef12485863bc92a1eb322721a991b4642ce3696bb6ca46d192568c90f3be4b65588aec4c89a1f210b1beaca4c61e46df72525b015e895a725261f252261968a245722a47d265031522b01acd1cb19da30e4217abecfc46d672b1de53d665e8a98da73532565845ed15db2d185b689da28b76145b8f75ca6c5bcad02236a2a6c39ab449cad7a28e95d551b218985c88f13693d157a49d1b21838854ac5e8bd9fa57132aa2f6929fa571b47e0218745153ae8bd54e4a2bc811deb1a2c4e3341061aa76319aa1db46196faac9c93d16424b52b808538cd4088b3b53a3353ba9c849faa725878a514b2124e98c3e334d)
(br 160
(k 8 12 0xb1a8b2110616319033ae50252c85ef132ca1d4deac913a391b49d3224e852368cd1493a3755408a2c6d1326c8d9fc56c64a3c9d4b0911377854aec51d36bd1766191fa2a06422ed338cc1c54a562aa95c4e4e49e3f011192dc90bbe563be4e8f975594c2d149bd54baacaa2aaae78d82b6422ee5b4514b4f4c5f62ecb92425ca045293a20542b312dba92bb28d72068abd17a615662cc671d68eaa8cb13642952b32e65610ab32e506f7176ae8bbc2937a28bb9293f96bee262671b49d1f17689cac52c648d92a59d27a2cb60eed)
(k 9 16 0x109125516267d921496365d5332373d22755516e22131921325b2af48792525b073eeca3ed0db8ac441e5649e6649d311de6397b2589d645464a0d35d167459092198927176909ef2b24f331455da424dd2b23295dbd595985bd157b132431b848e72ba4de8b2124299a737122695d842ab27898a2c4c93b9e5639d458dd461a4242ee1b13879334ad3115389a632523687cb5f6434a4a73154652d83bb4235f69992726635ce795c3456656436667dc3c9390d4ad870776d34aaa8a20351b292151496d95025754523280d968e5d480d753d5548cc9490d16fa4652524e8c9019091392af54a0a386a5b073ecf7589090c74693154a4f152872523e84a4abd22a89ac444e12a5ac92741c93b0d3321f2b242fba689ea3e93a56ef0bb77c4c5d94250e364e54547c5dc9dde34d61546270d10d9589b8d9212f5312632589bdc51a1a2f48acad864352714b194b49bcad763bd2b89c1c5295e2730d8d8bd8992b31c408955494d50c357626ce712aaa9ce7b293652568cd4c4d96e46ecb0959c3c4862632a9b294595372d878a92844d93954db423d375f243438abeddb3b)))))))
(br 97
(br 145
(br 131
(k 8 16 0x14f032dc5196ec721a9081d536bb5bd8e5b8c7538d340c46b1cdf5f28a5e92719b2d4658e177555153d2f45dd046b8e663d3642554adb5c21d62bb132918691928a5be9b2118f0d17a868c7294eb552074718f012f881d1c9140493926d737d3c4d88d909214a90349cb95e893a06bd266b11634d2661a07e9b2658f2f2ae5068a40d0d999299c8c796c7c278f21d5461ccda2445ea8d0223435886436669b2569945afc529214d98a53632252fb5d90346546334aa8e2750e28ca542f64285639591034d0e6d71454e642fb0834a873a2b1e4e9f)
(br 125
(k 7 12 0x26c8d8e6771454a5364c946bd26a26d7a294a3202a190a044d91b4a4ee162bb438b1294fe9514f81acc40d1b9791b9f95f2be7f22b3f2132f939352f53d8fa9c4a4993f8bb2127f29a94d1c84a2b27af8bb50ca8d1cadc9c8095fa397c2864e469bc2e64e7fa794553c2ee524e66b1529a54683091435ea6b139f9091428aa5a9ccd63ec70b98aa124849bc2449e529ac558e45484d448ab143ccd63e9f)
(k 9 16 0x534c52569cd44a8a6a9b2a29c83faf66e5467e2ab5197afc4e54e4dcbb26b7f4e53f1f137af94d296a21c51b27eabd4d379a9514db5c59847d4275132559c66a47da6264fe57ce72a32f4db1ca48ab19a91276acb0463956a19a9611ce8fd65321d44da1d3b26ae7276a71369aa7ebf58c54939375f4a3a4f3d2bf455e937524a8cf545a084fafc4fb5ca78a36bcf45f9af319a8c735c6bcf455a4f49a6c8420546336814d9374989bd3c3b9673f738ab1224093649ac57e1ce93d3cbf2ea99cfc2b9571f5385eafc9b90255c7d274f84daf49aa358f1926a8d8a7a6e4226ca1938e78988757c5a92b4d1624d92735136bd13651a344fe92254b3a8a646b93253d2f4d86f4fd66e70fe51936484d7aa8a326656495450aba8cd54d11a9948afc47d4247d7a09e9b4693553532c71323fa3e3067e49e8e0feb126a8d26522284bd5da9c28463942759a850cd51a47ca75e84890c6722d329f81c3429b3f4c8994bc51c7d8e2f49931cc294db792bacc7d3e282d7099a6c9c5da331f5389913619d332b29aa09595063e9f29a915f8b526ca11362cd03410fe5189faeca1d1d36bd0a3a6a3426e5e9fa3ea524e9f93f3394d3a90626d4d48a65ce28cc7146e7282d38983ba329f17a46a9a55682bf132b775c249b84f1fe9e2863e102a125ebd0fe59a658e2044db1c53e9a2b35155d399ac7d3e27ca8d3c4db1c9e8812653b9ac9c2ee6b1f53915262bd0814c8a35ecd44d66f4d26a5ad057e29ebd2071f10222d5626b374bd274cafc3b956978bd93a7c93addd649d4f26b1f1425e932c70b51f57a469154cc3422ca728d7a468bd47d4a455274ccdc4b44da8d7a508bd4c85ec854a817394b4d49398ed723ea0b4e2701)))
(br 148
(br 134
(k 5 6 0x12b50ca5a4e69c4c2e58e2ed3f27f2b17651e5a9fd0dcf07)
(k 8 12 0x52caf1ce39c5864eaf4acd45bcac585ce8f83bc9d5f2111ea3873409354ad2a4d49b539355789b2542ec8eb2a72e76388da547393e12ee759c9c5c8ea51d424cb1e2a4d4b326a5eabc41a8ec789becbeaaaa290a58cbdcfd4a234811451894355542a54a9572f73f2bd1612a8124e8fa6e2ee5ea5060dad02535375b9274deb2204a152cfd3e23e8b27e4855e952429f9587526c4d942398bba7a045d98555545a3ab2bd09b4a89345cadce505192929b50c49ca891afb50e7e9f17a5c89f428714ab1c8a93e8dcaddb07))
(br 121
(br 137
(k 7 10 0xb722b3f1259384bc967239e5a494accb457ce6ba49e7ebd2367396e23d5e4652711b46abc8a8eed74a92d0fed724eaf5ecd49a87f12a458bf1e2548b3892f49c4cabd664666f2b1476b857df483dc4a2adea1d1d3b5e8b7c9d4b1468da4e23d5fa5b5c4792752d02b71121de3e93abe6a14b73a0f5f0fe4dd6e83cfc5eabe8321)
(k 9 15 0x53c4091b35256284b99ab5c4f9721433553c7c26a4db5c9ba9e3622c93a5e1c5319a951a693da0a7c76a9a133514c66a46e82a78fc9411f355066e958bd2944f6be4f6df356b92717a46845dbe6b1f4f89b4d45f6ce9bc9cc291254d419ec7d4f212be4faaea38bda788f1459b8ff5f13b3ed3dce4f4a7d04b0a6f4d9383169a4c66aa0a9c479029f8fc645864e54d2112d9aa7e3e2f41da544d52aaf22a9291f90a9e36fb095408c546853cd52f4c94550451973539734e4399dc2bd4a8914e73d3d2a2a74f14a890aba99dd3f350a5a29572b2723f96f4794149d2da992d9baf63e0aaa11428d15e25f615d4afd150255927117332bd1ea52ba576e223eab4dc295128f14e6ba066abd0eaa995fa29337391f6b88f2bc40d165f4d908b8acabd17a57d06370113d17b419389f40c9789595ac62a5152b968b116246d3458d042728fa98c15068a575539baf632205371737109ba2cbcb1a8b4727e4f947a2875d4c93d14e649d3f25f45479451cc9f22d7225ca396b93a3cb95e8a519a812e51b4d11e304a2a55022f4b946d064307))
(br 118
(k 9 16 0x14151c9bcfca1a8e48c7c6392a2ee432718e95a862be9b254a129ab196ba8cac4d97f439388fd8d275149ca4250d2bb097157ea347167b09373b26aa2cbe370d17a504956b8956995549cb095e5464ea5d1cac92116351a3a7697b5c49d1f9aa5ed386c4c92a42455254848998c53e56719a91329e6f28e8aa3cc592536886caebea4cbd364d49a94b371369aaa32b3f8634e45194275136910b986a432b4692f22a8dd1c4da4a4be56bd26a4de2a92ae58e4aca7a3c536b658e9e95a6c2e5362e53ec71374ecae4d4bd4ecda4354d4ee92a7938912ac9aa9c5e8254aede22ca3c243fc549aa7325ac8a13ea7e3e1219aa7c97927116b590ce49a96a455724ed632b5fc0cb185ace48fa7e422ed534ac50cd45ed1c97a6b2124e8f87f57cb6364952d898e72e417d2ab112293a84509358fa4e24f8f4dcc190eb963d1c8193957851a349b256b963cee2afb2368f88d2571b256aac9e8246e8a2a663c9e922d5552be8fd154924f2f0b5516728fa57471455464e2bf5195d361a2075511a4dce495d2424672566ab2f276af9365ba87478a8bd46ca2a7c4567649e82c7968506a6bd4fca6b1e3307)
(br 160
(k 8 13 0x149102a2c8433c4c93aa24e626254a512f5291b40a6c409365bd51529fc5bca7902b9334ea1547f52cd64251d3311e9b8a5254ff5f14d3e9274f102bf28ac2cfe33030ba26cdeac9755168e255654b48cd144da4f55408d724e754c91b49c8fa0c93a8a2f67b471364864f5552c2426c4596e62a9423d365ba064246c99af44797f032673f8cc1c81a56ab93599933a58c72bc5a94b099387f17b354ac4cb1e3f01)
(br 154
(k 9 15 0x51b043390ea106348937526be20676b111e5f8a1244aa4ad314d8913f9d425c91588954e546538631d49150a345d6726c6921168d204b15094f2731b4bcacab72bb8895a049112245afa4fee64febeb127e8d94fb7a86c257cafc9cb597f2ba8c34546ea49d3b8d95f53cd74e6272517626ca528e28ebe9fe6cada7fb1338a3a8b5f1833fc28a54981d562914c57f19112508a74088b1fd4a4dd4f544a5a36d7aa93b4dcb09664ee9e52e6e752768db5e8e26cd75d9339cc8450956469730a7979879dd3c98cde425161a4ad372c35f2df2f0924bd3ca7abc608955eb1c4795e5fd43af96fa7d2c14a59d851e2458e224b553d56a2cce266248994abd22687266585454dc818992b86d7c5ea433b938a111693cec63cac96d0c23d16a2aa628ca163cce3f0124e31e3e5564a28cb6ad42aa8447a4e4ba944aa0651636bb13f5da0c9b8bb406f2a8a7b5523739908950cea12e25a971509d4558a3245428d12a8dac62afb)
(br 157
(k 7 12 0x4b480a3243519b8dac4a9014244d9a490a3371378bb5550140df490a4a8093d2a29ca8b0db891b496cb472368ca4e46d19b890312319b2a9445939b89195ea56232b8ad66f22a8ca04a51365163347819f6b124e2a32786833c258e5452781915959132730d24f095e9253ec8ac1d624054b5911a51d559394b8088c9bc5163293dad59257472428ca9606425f64ae0f4d)
(k 8 14 0x46492df48ca1a4650db889546efa6f2328093d516e23ed01bea04818a8c0c40c1d015ea942e315496064560eb121292913454d72069122b2b4c895c0d624054b591f648602545098188f8392b86d34a290989840c64a8ade4debf21819317d901a190154483a63552fa8ccf54526e9ca570db88a2c64a8c9484c36ca2361fe0721404a2a7a8cdc4849518cd954a4552b3ec4dabe5c551868755f633035894547ca1a97093ed0724f03212a512b81ac484a2692af6b22ab274048fbeca1c1c4f5275448d29642294c58cc0e9b47))))))))
(br 118
(br 132
(br 166
(k 7 11 0x86cbd2747c4f9ef4b25e2564e2acef8f92d2dc96a4d2f87d4c988b52965e56c4ab1cbf8f85dad4a3a835593c0c2dc5eb9e1e9390d839511332781877c8463c7c5a92a2dd4b0f69cec4b5275d92d16f2159893bdda7331ae48aaa49ca581b2c49d51638835f91934ca5acca2afdee1214fd774313f27464638c74fe862ee6f517390326e63aee0e27cc735c86b4c435cea4ace1f23)
(br 160
(br 170
(k 6 9 0x77cac4acc440a562a6bb4a89bc0c9baec95dbee239f0b1b0a9a7ebe21e77272ae27da6a18b9a8a4f23)
(k 8 12 0x1a48925435ea7212437112b2d2da4ee433d0e78d91b999675ac7bd4c6b9035f9088d9212ca145d8ef5ea92a59e8c117b1f2562e63ea52428fa56ba246224b9c88efb09d42057a9596dd4909214cd6a2ad71428a12052a074b08ef958e75dad45d90250a565a2853b15195a1440a96ba2aca9a568524e95a967b8528e4fd4bb09331ee77cae324bd5f20d034fd2b8d94352489b4d5191d9462455c68ef5281d5b5122b50a47c77df55116a42db64210ac107dc8944288cb0eac2b6a26e226cef4085ecbd214ac69c7eba16ed741c5b9a71f2274f2a69d8455bcaf0b45))
(br 145
(k 7 10 0xa1dd47397b3111973953b2d444a8d329743ba8d38a93310b511af5f1cf4334ecb4931239cd3b0899a4cb451a0e7b9936b8e735c5d9af434d881b1ebe17ea5bdd136985f9535ea64a79074dd764dd07b7dc473979b88e7c2e26a34518e738a12bea1d865a204a19a77113351a28f739c69abf719882ae04295021d58298dc45fa669355)
(br 157
(k 8 16 0x26c8b28c3989b5e8bd5caac8d8ab77abc5ea3217b1b0eab977acc5e95659adc284f623d6e66d0725ea9cdc3eadd2646d474dd56464349029b28a90881485368c93d93a94b71deab13659a1dcebb1664ad2781afc57a062dc5fcad56f72569093d9390345483a8e364ac81c6d56257035989b2e4ad5db1c408f64bd2629d1f5590e29c409ec63a1c52adc638b590a4e1e30495ad4bf116b77b88f21cb789855a1c59a3c59b1c43a9cbf81b4c90a26cb)
(k 8 17 0x31c54545c49454f4d2454a229d029312a8d28a4aa7c9ea92a506128a2115a6921b5920526468cb4f89152865a7c5da9430890e24422e502456b2931f85aa4ca528d7cb092a29296a4c86a7d6a529d4879968989b1ceb1aee062ee368712a4f8ef49840aeca8a8b1b4d9510c2850d29514aa2a0566bd2924f52d2068dd16c235cb327d2b9895d52545a8a6452a262f4bb998a72ee3614e5995151536bd28aa5236515514c566999792743c1d58e49d77032be598815dcad3e17a9b34c3dacc5e98ebb5b89b24e5dc0c89a86d346d0e26290c4c98a3f0309151a86485a6465ee2aac7818d389cac9093f89a07332aaa8c6d5747)))))
(br 134
(br 92
(k 8 11 0x5154d113b8cd43e88d1d4468ea5148925275452f335588b547c95d14b7a5735b8ce489ae22bae750ca44d450aee7640cab99873cec99a2b4f49c93d16474911a4544e8fb252e335588bb1354da9f131ef2b5092515646954959d5235911a94873ca439e27475364a39c51d254d13a48d432524694d54ea46c9f24c38aad6a1f4afa264ce4646cb595dc43c8fb8920759a293b11b6bc4c1d636ef1560eaab959de2357e21c9124e8d63c0e6b51)
(br 137
(k 8 12 0xd748c6bd4c6b869a3d74a28a2b045ddc66b691ce35ce79daa691aaa2dc778d773993b2ced231ae5bcbe8a2f4c11622f752691a65da445ce8e2eed36d246264916b9cf459ad842ace7a296d173b8d167691893b2cbb304508f2126b1489274cd166b510bb9792f35e4a35c65977471a72fa28b72c56123f710e793d466b590b7ae86906960d872a4ad3bc098928e771a65dd3ca3977611ce5da6eda3e951286b329)
(br 87
(k 6 9 0x2530f52d43090a4e1e4e4916584d9df2712b0f1cf075dcec2dcf62ee5e43cb349957332e22567212339aa9712ed65a28912d545a889321c24576e79a8d728ca2aec739ec87286aba390f39e5f1b)
(k 9 17 0x10f2c48fa5e65d2ca2893978b3a389f51d2fa989fcbc59976a9d361e2ae3e83cac2edce4bd3f878ef39e4323252a39269785dcbdde918b18f85da46932de1e83ccca893fa29612c66a2c44daf499978b309b5db9d07a3c6c979ce21cbb272a8aac45b9e362c45e96eb30935489358aee1e2a44e63695aac55a36a37b89528e0e2ecd3236ef23c5dafc81a3695d7c8191b4aeca3bd6234cf62fdcf4f18e8dcbc4852987890c3e8e48c90c3eae46565232b139ebe5252923681c869e0cb5d1af45978bd24ab0a32b11525bc845db046b950aa9a869686425b47da4a3226652152c735c5db9c639a67b16669a1c30636abd595f21f4928b214a494ce519e09844390323dce2dcf635d62a320617697b5cd3879292731b77a0f5317e28cab608cb5ba35373b0e79084aaeccb176a3588b72eccba88bb13b699ec5daa2272bb8db9cc0b2a3ea8b232063a9962fc94a46bb32c862ee8e34ccb3ba7c73996b74d8bb272aa9772f17b4717e2dda6659035dcec6384da7da6276e734d7665d0c5da8f1b1769a8b5a6855aaaa25468b2343887206b1162c124a4a90e214754faed2327))))
(br 131
(k 8 13 0x95adc638a99c8bba4cecac89b576c2aa93f9ccbc7792baaa722ee934711b5792f8991b2eef65a54513f41c28afa76bb2765bb1ece17f3b12339277511ae3ccbda2d045da8f59958b94545ed66ba21f610a989d067e1f6b926f591e745a4cb43055e44d6e5f85ca4c284f6a55d913276bb2265da2c959591b12aa28a52148341226c1176711ce5fa057a50cd74ad2305ccfde617327a1a4695aed3e13f4512ad72bc4f955516462f457a4e369b63ca494894a96765f857cec40d7458d4d7a1371b126bb6391b44e7f19)
(br 135
(k 9 16 0x5baed2f1364b5df23126252b391a37632676d1519f9219b8a9c965e4dc27f53a8c9521a392d9184d97b474dc546aa2ecb9aed2e5313226495723dc5dd1c24e66e727cfb13e5c8b9a4a7ef3948b71155794992bcc8d9f6798a11e6c1579556ba2729a992534c96bec9ba53330a594a4ab91335db5e9a1ecb31e6555498aae51391d3ca3a5e16eb9054d45732f5345ca2747928c717657a26c10ef899ae712a6a3a6e274b9598e7958b99fa86523ccfb35c51df6b926f1396d64a9a264ad7627c34d36af0914f929529375e8812a4bda48a54de42bb17ab77989eabe9f2534d17b2f09f63d1df62ecc714997d4c63aa34d2de27d3652c86072707534a086eba130b71a89132957d65446a0571b0881a486917a49ad469976a59e8bd65442e045a97a2f52b6d0f65b8f35e9535da96ba2a69b18e5da542dea6b0a969a1f739257551f679d262a1364a96a1772152a2b6d14a5aa721df6dab8bb102a52d47de16c35d1361772152cf45aa2a9c873bbd2ba8d56520e2b52ba646a2b4e549ca2a4a9f463a443a96ab912a126ef18ea924ebda98fb2a6569f8a12c551aed665a2d48d94a9b14a5896e11e9bd9438d4cb149aecb68d2579224f54d52acc5b9213bd764dc5d96f535ebce333b)
(br 137
(k 9 15 0xd713b6b8bda3d747398135c83a0d145e941a395b35195546ba4ceca918c2aeb5d596822acb71aebd9ac645babe122aaaae6a546469d92110a4ad2ea5acc90af469aa68f252a2778bdb68bd2565ea9465a56ba4acbd28e95d044edae91d4e8a4c56d151a5d64a9d166a3bc8d15a9aa56a9acc56af6ab290ab9a8b9918952a67632d2313155d046596f3b958ab17b3b1432948eab2d115458b527e9aa2c96a4e975e88b1fc9a9de9b29443b049f88b25e2ab95986bacc59a543fa2c8f12a59a5d962ae9349c2b9fc93a3ca08b19392f486ae2968e7716226e5a93a5d7646c77a7f251dea0a632d11b1eea6a0c844cacc9aa629288d94ae44b9295551a59b0452966cb2a64ba8e9784aaf44aa964ebb5792528ea59ae4d67e8fc5451cd24dc4e8fa2255345a093f47c9fa6ea9a993546c847794554cd73deae54e9e585459f95312f454a63e52cbb9bcb42ed2ba9a8252d53275bbcc6992f49d475d8a9a5e5595349aecf73b9272cc55bdcfe34d0e10eb317a49aec59bdd1e26cb90e65cacdce2ec9354cab3dc5c956e74b8f31cf2917a4b5ce3cd574112e2f5ce3ccbb558bb49d4c90aab3b26a9fcbd5efb12e24e5e4be8e53dce2e469d8c2f5cf5525ebb9293b2ec7794a43d1e4303)
(k 9 15 0xf72f4af8c7a8873d469eb91394d8bf296933b1722c49913a6d156bd4d53731122529731f17e6391a2ecbf5e8c739c6388547a7c8d18e5f91e39d4f4385fbbd26469811395fb9ca7a3d573b13e558ab4a8b52f68a928ad9acc53623c4faccbd12f49d02a99315592733298bbca79baec53b2d4b211765bd2faa9a54f53590873dcc7ba6e4a54e5a1ce9b2825e8f32aea697abc5e8bb2f65231e4ab91de2ee422be52a5a28bd12b589355057a31d332d2daadace9f8bd9aca64e2bcc70af7792363ca452c869e39c738e75ca634109998cd48fa4ea7d4c448912ed4317aa7176b34d955a7cec77a9e4be621debb52c86071b4645a93113e55cd4508a193ca42b58f3b5789bcd454ceca3c9ca3a764dccb28ec79acc52225731055d1d8f3b0a75d921608ad63c9d364dc9349c4f91aaf13e49acc3e92221d2346b1d7228eef0bb7398f3528618e872665e2d4bb08f63d1c63cbe769b0ab27e6a4de5ea389f13f2f2634759a3e1949f10e98a768d63891bbc4dcbd3b5fae60715))))))
(br 121
(br 148
(br 131
(k 7 13 0x12751423572a71629388b4f89dc9d3352aeca094f4cd623151a2ed4a4cabc6295e294a75d8cd2e4a2a6ca599adc4cc5d91a8b266a2a056e514b7498cd2dc6b96e7514e812353e116b911653adc45b122ba79544af22d3e3d8af4ce5ebb52c84a294a2c42e62ab777862abc26eb67591f9dadc5650228521528a52e4813e8752956a4ed16bb4fcfc4f8b96988b3149f579332de57a3e8b27d6f2b)
(br 135
(k 8 14 0xdeb907f25d36284b14988126d3e2a24512f4d1164bcdd4abb1362c439b9d72262a55da9c275314985dd645092a5d51c93588c53051a26c954c84faed512c4a152abc8a94f616aa92ae22c899454a7c945c976a5ae8cd2944d95da7cc53ba48cd2e502b71715c93b5391527b9918a95273671155ce149edc69e1a4b1266ba928b910e92a7cb709f5087998a9499176b10c55c9275289f1d666c953681a4893a04508f740a94409624cd1c60ada2bdde3064ea8d64628c53369e92adea6b316634c9b29d2622cb55b8fb29c8f8eab54f841276af19a2e4ebc29894bf4b49163a4d34459762dd6b3d1f65ad554b210a526d6e24ab11368d264a557a4215ea518ab7265662629bd74fb27a14aafc289b8ad3c28551a78a598c953f3f)
(br 137
(k 8 12 0x141116ab126608aea4d7224d8aaf29ea5adcab84553f1e2c4b62c4ab2dce2bb17221c939be9e46d2da094b14657d3d1692932264e71dea51eeb7a9acc4ca4e29499a58569d48107950a941dd9699598af5c4a796b6118a8130452a852b3516a5048b4995624d6b282ab3a94123eb7408b923eb732d1a106b7116af52c8425dae3bcd7558d76587f0f745d3d6e504992ccc794bb78c52d6ae32e9e8b0fa6099662a555f2b)
(k 6 8 0x514bb10eb339c8f14a98a9ca78b393abc34d7253d3f578c515e59ac4990b37794e15cb957a7e4f15))))
(br 140
(k 9 13 0x1d1206778c52eeba548ef4aa44aecc49ea8a4c5134edde32c89bbcb3a9903958a9c54819673db8ac4b598a20e45dac81d3e8a4c5394dca8d1d2fae8a2a072128ab19293135d4721e83cf6e22bb132a34f0b1a3d14588b1a2cec5154a54dae89a1f31b2af42ee42314bb988aeb14bb4887ba4571408933044594ecb2ed622d74523c55902a517647a6d7a14ecb468814dc4e98a2d4a9b151e49462c9d3b40a9452d4f16aa7ceea69baf465a361e2ec912428116a77ac48d24257502bd83d349b97da98bd588bd4091a18327438a7758a2926bd1765ea048d4d89eac45d9a63043e85147abd7a35d5358d160e2ecc524e57d7b90ace2be561f4a9a9af4c28af958afa9ac45b98129e57d157a1df4558c941f68a9b91a3bcb5589035d89d043a8a74091a758d74889daf48d4d8bd1765ad1447cec9da8a81244a798a1cd4f31528d78a8f754ca9a975d17145d3c5e9822f5174128ea0c9435d7a52ad62735)
(br 146
(k 9 16 0x989fcef1a677a7c4d5724d5515db9c77a6e5165ea714f5c9519b8bd5668ad7055d444ccc66a204bd176b10b94f94298cd46597653cbc4f9a66bd4eb212250a62a51a6b12f69a2649eac4bda0c7c54865a7a5da969a13e81176558d75ca966a27a54d37351274dd0447d357b212622ccbb0934daf6822953b4c66a264bd29e9aaa75113741176b1b29452f4b9937317dc6c5b9024be4ea79479894f4c44ecbc75d4eca6844edbc4864e9fae4d0d4c62cdc4da62a7ac41375d5caa69baf69a2c4bd2742a35d5e854a9692b929a77cdc508b92cea234c45ae54f58d4eb30f3024c440d775958c545ce8a516624c5459c8b33bca11de54a45310b9ae8cb54ac42e553a891b98af6ca0bb58d145457b5d1635d8b153d6652d3928a9c9c455952b124f315ed4c6594a25f515e96f58caeb21524fd725153ab71de7baac7ba4c369451975354a6454f0a2dd023bd52b12429594728f2b2f2b1cfc5b95321a285bc8493de493accbcd8ea6bda09392fa8dd04b9937311724ac5cacc97aa54a32d321569cd645bae5315ed4454d853b8812f6e62dc40aad1239caf4dc866b13)
(br 138
(k 8 11 0x6b9ceab0b9779ce930b5478633ed729f16ab719a3eca75588b29d26172a71ae8b176fb4f8a744d6e81101998d74045592713459612acc5126b932df624cb753a344c5de33656818cd2cd0233556262ef1df3f40cb34790320f7115640e0483d868a2bc54e2633662ef18a658cbb094232e63271012cd5e53cbe6a9925655495d16c2614fb9c94725e5baa55d9893b4c455c8e924cd31207451d68991398d4c9ea26a2c8c65cbca9a8b3bb88fb4cc2eec28f2ac5da56818ef49d1e3bd5644d03531f6599332072345881d24fab912fae933838b981d16b2b1)
(br 144
(k 9 14 0x5ad791f62735351f4240d54b58b54bf724bca9a771313703c48a1a0ea73ed034526243e6e9c8b962489a067649cb5a386bc1e5f5d272ca9374e6ea5a9952dc9bad47ba1f759d8eb4ed95a3907978fb5747d90b7511b9dad67a3ad471336ba635316b2faa823f3baec4c26d6ab589baec0c5aaee29e463ee5e2bab5adea707a2dc45d8bb4086badd3a22c99add1e1d57128a692664aebaa2a05722ec8f16ab0927b7a74b58d35a87d206ba7dae49da4e66d4e1e514cd2ec4e956cb81839d6f333ee0215640a944da5499d54939ae0ab455c93349d1f071025589b47c0c7d839ced27a99730f5e87db34cb102b9161839f641d0152d54669569519a7546d34baa7a2e4cdaa8aba2849aec35d27a2ade0e514fb8d8931722a45d22adc5bcb48fd74185265bd56262e5551ae938329f432a244da056f451ae5c8d7a2c0c7dc6c4a95396927544c4a8e59d5bafe449fa3e49d362be0f792fa83db68a23c5b9735f1d73f2beab135e88517a2de275546d045795a54c811275e9a72a17a8f2ac54a06da988ab0b747956a9ccc49d0247a9c49d1eb552865a5ea5a291f1cea186ba7e3f5d0b94f9375e8ef11f5f23e8352ad46097213ed75e8b91de978ac55a0d4a46a9c39daf33127b68755c91f668b9a2d060635d411ae52a9c2955e27aafb188fa968a2f662fb8d8499275297aaf057b9d53b58e752c8f9ef53aea2c458e71ec4fd1753528b326c739a4449ec578e6b0937535ead47388b5b8f749866aac5cadc5da4cea172b74691f23f9515f45152b95ed062735)
(k 8 13 0x16e5dd049ed6453859d85024e95683c8c13a468b59bd06ba1ae2a50341a28c50c5a0a0481a942bd8abda68a50bb538bd57846af5ae98aac4c96e18ae74bc9f52d14295123aca5b995b370775cc399574f6b94549d4b539ac7c51682264a0d4d6616e46d06564dca9ce493d5447a6e4fe832d5e8bb0cb4cd1449d2d5bcdc5ea8aa58f79f834af65a2f497a948d9caac2dd324b5272ed7a2ad2a59a3c4598a659762f48b5ba066b131ee2bd394b49daa6b2cf57a2a69fb5c5ea9c5eabe831b))))))
(br 148
(k 8 12 0x53d3329ea394f4cd76932762bab789a369b2b6a592d16f5d9d89db5caf2bab999acc5e93914246d74aa850e86722655ba3d3e260c75989949d474f91c34638c722d4618eb718eaf4d8bd4cc8fa048b18e9555826cbf4f2bc4da3d662bc4856e8da6c5457222d234dace1e1f499147a8c945ead45cd7431d3622ca117e9955899102b959cae1af71064d87d46898942ad439322c4b925e9ca1c49a7256a6d663dc39936c74cd5624c5ea6aad17a2f53683579554d4af28e9a8694d55f4512b579354dcc4439355d8bb57c9e362ac6398a8709f4688d6384fa358a2c576af1474c9275d88162a6e2afb10d6b862a7d7227cb1578d722b3b2831b4d89b2c699c8c4fd7b1b5185ca7df617245abc5ea6c5b8b75ea8e2707)
(br 154
(k 9 17 0x29c55a2c22d7626cd75fac444c47cc56a304bf458cd999d4459ae9994e8d1464589b16ab94984dad48b558c11bc8b4f8a92541c5524492a9b2e57a334bd1773310e6f13e4da9c549368b4088b29d1a4dc5d4aa8d89b3cad42ad7a4dd768b11f33276778bb46e862ed4798a6ea752c84102bbba8bb3c9829f95733495ab635cab5d9132ad274f0bd9b89f9fa575d45851b5c45a44cd29666116d717a9b045d1576a53368222ccd1829117a9b081245765a57a62a954f19021d7244e62b52249da26a117255a44ea4646b8b9aac84bad0449956a1408b914f5d93e46eaa9cc84bbaaa95a7341177315293913f9dc64246762464e26e631b1571358c94669224ee4a27e424cc5ea2ca39061d673210ea4e54755c9626f70b0d8ca799b4324f55bc89b9e8bb998b9a89334e457abe8fd8c52d1454507318d93318e41d541d55652ce62648458a631b0abaa8c7a3c4e4a31462c856112a49a2643936a10ad63855b3576750a195947122a9226ad2b624666af63913256af29d8a8d08757ac62afb14a4c6a666502638752046b9768726e46abc53d124a88f2acea49d6d408bd46a6c23c891f6815e90348c99c9d761f74562a964249ca124e7518262a362a23c9318aab1164dadc2ad8a22d6e8116e59a945596e8d1524dd5e26c6fa78af1845995e6fa0851db455d64a5998a554c55a3d375a96f4dc57d7c55d3d16bd89822d8eab18e518a393a1c9185accd5644d46d7176910c54fd56277452a6ab2ea815d8bb51a963f01176342bd8190344dde7b8cd26c3360610ebd89d3d160bb44d65712b36128b51202b08b9a8942752367b86981ac56a2ec469031b1462f4b981a03235391b0912e672b10b958d464b0d)
(br 160
(k 9 16 0x25a892462269a7512d60927574c29530a46e7a8503a8dd949191b2dcfa26d0b4526696a3e26d4318eb7919558d91b15b8509563d564e9904ed2b27ae947246959691b48e8a287231df1b2be4cc9eaa8124e8d91b47c8dd1c49e9a59a0cc29d49f2884aaed42247450bb8dcf43bd7627f2746d735540a94baa46a2a36426265151323689a8e0e4f54726e8997355152afd16062554514391d5450eaa425457dc6cae92a35cb3af40a97a851726694f2f4c27519a95aa93749d2ba2c0ca39ee3dd332a74faac4c5d96e2a52b6b88fd157289c1d0210255aec9d85a155453da96b9136558febd2c6a28a2d55f71b2363148dd7d4d11b5da1c81946bda2c1cc2ae241e8a236b1aec9f51e7a1365b8ab51d331caa2bb0ea5bae6ab09316c28af4acd7a28b52cc99adc7dabeab1352c845ea4e9894528b510ef5458d6b9279ca565153baac6c938b96b95109f4dae54a1fd555ec86062f52b2a69cbec545566bc0e2725139a28bd57eba6152509b54d144da4a136bba2ac4a292517b456b94549d368114e9091b208a74088153c93a633727b1b2ad7666a9606535852bb6514627c513050a51d2b452baa385dd157a5952a4ea04baa8a57422efe46ec6bb27caed1ca22febb40a961227c48576a5206b1206a98bb2bd46bd14a40d74628bb52cf54d83c645b8952969a266aa9d9ae988aa96ebd25e26c4acb5324bd02c72564cebac5898c2d745fd542f499aaa7b232062debb1393889b1c899af5d2274517695d363f01)
(br 166
(br 145
(k 7 12 0x40c4dc2527213372324dd145ba4e0c30929efb49536c71464a9094d96193c34849f6b91338490946662939254268a464849ce6e4e8a5a4f095ca944d94e1732129df64248698e7518e95295468d059a06730b34ab1c9d84909928a2a6c5eb5d2786a645aa4e5464a2eb4f49632b1)
(k 7 15 0x53c5261286c9c50d7b2110386a0e80cac98a5a5264afb24e2ae433321e18aa590a4a2d525959091072cd4b217d9094948391b2199cbc1aebd296422f45ea9632485559292726490a948cac493ccd6649c97a4e1d6fa26ed647e8eacc250141c8c8a1c861e80a8a2131f559279b89b5ca9481a1e83ac57621a58aec4caaca3a02b39590949c84c94848c552c85f73b))
(br 172
(k 8 13 0x40c3362a92bec81a4b2b24e98a4a26d6e62c4c84a9487a1a3be4ab11278494586860c2493bee4abd2125261a315272072b8a9014ae6296913226aa91548e0463a85319289cd7493a8b091398fa570d21286c957a4053d143255290309b81c543bd367b9f72558cec938bf24e92a450f81915958425564952d40536c7316267d89ea8b0928b0d15643ea298c957a1279ec24a8a632552903207152072558cbca2a7a2a3030cb494b61a49d131f6cd31481afe2a2fc63e04a1207514c64a4dc50d51a2c2484aa22ee5a14f4aa06930d21222499a8a63255e85dcf42068b090bd81c954a545274b44e55181a1a89c9481c556323)
(br 88
(k 7 11 0x46c5768b1921a7b919918fba3a5f2513d81a1a9292d20715226869ee7dc94a297592a1e8693383c66761df15207259790328aa4c349dc54c1a9e435159dc6647652364c60687a5e43e462fcb79d85dc0e3214ea3a3e8c95195cec81cbc81c8e1b71)
(k 9 16 0x21f43404a297490adc60a0226d766f2c227321ae9214c64a436aba128a929494f5252c74590e2480a6299242a4901aeaaa2568a8123e5145aa13218192155441d1484c9626495f642484c84a2983258dd1c838aac85258190d8d90326e2628f257dcbca4898ad67a5264a1a4b94c525aa903182a8c268b2323257642575452430d2421c61a6fb59214aca2c4d6e12a62a7aa2c848fc35194090d514435678f17653df45aadcbeaaa2ee8a819784ec95ba96a62c8539272a8a930d11390d5498a333d2064ed1b8495f5461b45a38a1dd4a5d246ba625ccf489a1b5520e8985dadd51848a1c261b4591dc49295121286e8480a6480e26d6435255b896c044268b1949502237092064f613192570d0b3849823eea298c968e22626e37092930d2c298c64989af259787d2334524b3124a98c4c80881495455b8818c9535244fd7745a192513345a8c2492a1ab991d9440e628089bc0ca2c6e425850122692919a29033ed779ec8492a7b319d892cc4ae903aac865e494a2972aac8492841c868a819182ee123dd03979033168f2122698d544f91f51e622ed022865b9eea8c8c3ed1c81cee4345083d154f1ee53d1c98a022ee1e7dcee4241d5d8ccf6e24f4aa8bb51e3646e5e1763f8bb5bd1647092aaa39095092240d09a8899574a3d2663251455749e906625752246c91276b0d1499a4640ee33d40c66caa5))))))))))))))),
    (br 84
(br 72
(br 152
(k 7 12 0x1150b4308bb67974b2a34a52a24f50a2ab15ce889b3c63b9eca675650dbb7a3d3711ac718e308c78a98ad5d0944354de36cba2e51a27ca4b549ba958a21ccf0be42ece45b5436d765d2ca5fa362b713aa655a517d356ea2ec651ee86ca2fcc70bb678bf6d8db19d9c6d98e4ad195d8db5f97c63cec6a92b67a2e2a534ad1725d29443d9e8519e6dd967a810e73f94e5987d1b693639651f46da958a99)
(br 168
(k 8 14 0x36c85a6639d6547e7e196921cc8f6d8db525a640c43cfc08d25aabb1de2bc8cb9d651c246d259eb32729b94fa2877929718c84ab543d926ac9c25d0f651264621265113e499748d5088a977132e297c64329772529e8aa4a8cc7eca4bd1f23f630fe8711ab312347f1e46eeb37a4b1c9d8898184499ea5206579746223e5d236ca3bc47e365591edb11a69c0d0a2eaa50ba529949da5e918d38fdf4b5a5e8fa465c54b45a4afc529aa4bc5126462b28db0a267b54ba8caa506a32a6692c5)
(br 80
(k 6 8 0x49c599564787dcf4b2a7b390da2ed2742625390ba8ad2722cf0db234a2093129748db285126e5d2362a1767ac7)
(br 200
(br 146
(k 5 7 0xaa6794ac50ba52a2427f47b8851236ba33eea2350b65)
(k 7 12 0x14325699dc5591534798e33cbb55c6446895bb44aefb15b88cf2fc612eaaebb45f98f15288ab354edacce4679b636d7e308bb39c779ce6794467b846d99ed58a8cf31c9daedda2ec679b72b0ba5592733216c7cbc67c8c55e5647e765f65e33e47892167797f8fa6636e4759466cb4519e43c8f99f632cc6791b0b1c22891a61b2897b549911ea56289519467a3ed519e63887195765d17e63a362b49))
(br 184
(k 8 12 0x85b54e11f42fca2850cf328a28d2065d8cf1c55e42d262fccf429749fa6e3bcc79591f53ca1c8eda44eaa4ce3239e72ed10f9587719e6dc7d0323ae75d85d214a55fa2424d8e39d7e3ed9e31caf33efa524af10e3885d3f94ec708528865409372eaecb6a9e40eaa36ce7a4afcbe1c4871361948d59b3c9cb524aeaa4ce92bb2924391a4f99ebfb38cf2342e91abf45c54a4a4a328424e549169591272513e24d9f49289da47c57cdd4ac5)
(k 7 10 0x51447e4a4ae8b653b447e8a176ab150c2368cab2cf48a97e45d2717f1f2a6858c5659e8af4f64b5919e2ef1a0cabbb2937768b333cbf8a95d5f41b6fbb95967b3919e33d7e2b57633cab13265234951323e91a33d0a25b288fafc8595ecf14a32aee7b49))))))
(br 80
(br 94
(k 7 13 0x16547444ce4468db3d06dbb461c891fa8a3a5764a1746d0da099ee2422a3a26c73368eb468734494457433cda2ecab819e885976553b692810513431d44aa276875e848ee0436a4b519ed642eeca47ca2cac36b1b1d106a2ce467ab4c218421e56db0c2cf7687d2ba8108a12ed43ad6e2059e1cc878fd15121b4368eb2ecaa8131bb52e67b41)
(k 9 14 0x3b53d0da2e884a293dc4a72510e6438ab77844a3c9d6d9d75914e20c9f6d895bb42ea25de75d0442881aacba39c5791f5b94e7391b93a244787b42cf42756f2b6daec3e8a2408db2ae3e4f433aac3eb842a9b68d0ce20cad228712a867a0a053a46c878cf3331a95a3b1f1d6338e74193f154988f2545ba044e8b739cba930a640a7a1f67d95aac9f5d90336c9f53b1c9191b8987b31df631dde8586d2163a27efb1f71d08b4fdf73915e5ca172b33895a6c4290295acc31d364594628d261b5664b146678788126c4991e1b655455024acaf26d125d08b5588926cde184f63840dd1341409f44e8ba39c5d558ab3d92b55502855d92b42c6398c93136448c795c4c7dc8d3e09645214519b45d9742eabc1bc8a31d022ea6c2e88a8756b3c3e912216449b48e9545a13a7d12b4ea2a2767a43d12e1156308cf2167b891394ea2a274859e8ab44d642765616e6d9e90344d048a1cc8f21495288ab4ac5baec15d6e31d270f1266727cba1cc5d0ba67954850cf5d8cf25c67d06569d1175ba2502cb))
(br 152
(br 160
(k 7 12 0x1b4959777517620cad2ec5de4cbe3032b4fd6e4ac3faed178d0be1e9472eeea47d2b2ee8a47c85cac4ee3ebb1c89333c85a3e8321667a7c4650abb12d941b727aa917216cf2af1fb28db3ae9a9d26e4ac99c08995c57a2651fa4871634679d69db2913b69174ad27aab1481a5640c95a748faacc0ae6de47cb1e2c93a3e58d7b6f6391f45ea73d)
(br 76
(k 7 12 0x2dc69afcbd22e4fb2c23d7e4ac9b658cb31c9590e6128e4f8c795d9465cf63e2fc3e93e36e56c78a9fca398e4950b27b1f878cb2dc8ab1e5656a4c63aaa2fd5a31cad4f8e742e1ea70eb36c91a1c6d9f58e1f481b6c4faaca55f8834f46da7c9ea172b65a7463a4621ca5a38bf1c6aa31c6dd1d55339bd4dc52a761e1b63d1df7510e9d4f5492eb559583d174650736d9c53ec5)
(br 64
(br 78
(k 6 10 0x2344d9144f9b4308f443d66214cb358a5154ee43cbb4d8742ed9e33d7e20cbf7588329d0e07acf4d9045f85a20d0f2a8831e9c45f98e2ec33afcee2ac9f2ed967d1f6ad)
(k 8 12 0x23c7f21e8fa4c1ea9c4d8ca104fabb10f5b47a5685d5545d95b4d29ba12aa2ac8da6e071a1726521e2ed0fd089b174959f7023d37b55b298411633cac8318e9f1ce3289b2e8773eaeee21272b0ca830babb0ba36a7f1a214832d6bb0ba9faa8e718e5bdc55556c5417a5517a050f473ab6da33c31e3ebd28a56a14a795a20cadccb422be85d4dfc95af633d5b6bbe98d295a92a6c6e069a2acad294a6e048ba16aa5fc8ca155509f2e8b9428f6cb3d))
(br 40
(k 8 13 0x315152a623f51a2ada23e7abd0ca62867974f25d5154692b65145636ca1c4958ae7467945045762f44fd9ed5b28cf8a8bb17f4523e7a852aa526eaca86521555be92fc697563485a3f7d12865254498453c839af4d5428832bd1a25b284a91b8d12a46d94c224c5c88724e7233e566710abb0ca1c5aa830ca429493691a9f8a97d5256514a18d558bd10cf2e8ca15e9f16e8343d1a2f4e73550a234469cebd1c865adc4994e46b1c6dafc33d0a4aaee2a174bd2944f9c44da926d0e2651aa9562dc4596325ccee5f90fa7965534b2dbcc6df465115b2a35721548fa926d1266794e8aa348aa558e2f45450abb2db0f0efa8a7e6e5c4a8d2463a928d2ca950cf8ba15aba1)
(k 8 13 0x1b43690a4115a4d8cf4689b4a8fa6119e62aaa23cb92e9516a825529c411a9d10e6a8f4e4d56ca5953d0f246e343d2b57a6346da748797685a2b65ce8b71b65b9144993a8d2f582275451b73f18e276c68333a5d54511a59636cb2b0d54d93abb0cf42d544693aad208e72fa5d0cb4e8b2a767210e9d1e95a4507f33ccada93a8d11a4ea56d52ca234bd9b88d5586d215aa594b73548d4e907423910b2157a23c7d17e852e8bd2148a114933888d0fa22d14d52088d608469944287d2157a310fa428ca411c8b715a3eb3cd517e8d0ab8fb048f8cf529c53a5d45ea5e7934a6d8aa7d31a950ca27cda2ac9f3e904c110f6785ca7cba27cbacadaa43c9f529c58a27438aac498aba38a39c99c6796463a0c679ce9f09f6d89f32871478bb27cc10b24f9c5565d0da7390b1888324c95a7e9f38b54328c7b290a60a362b71)))))
(br 160
(br 168
(k 8 12 0x1390c2bb28a2f66f0b0bb638cf4fc73a6e9fb1e671318e4dc5ea6ec718e67d16272f0e74fe6e3bd134ddd50c49b976bd638bb4dd43a98bb13b036ac9c9395d20e8e2875d28e9bdd56527f559c86d9fc6d97ea313ac75d8bb2fc93d4cb59db3f56c6c8ca5e4fcc74f6fe4fc77a07330bd998db2dd149fa366a8db2fe8a7f0e64398d30a8c398fac75d93f31c4e97e8319e6397e9f28a51aee8e2ec679de21d8e411de5e9855b1f)
(br 91
(k 8 11 0x11947c8124e95a2e9d12bba8892ed024ad3a3bd171265da047da76deab12667933b29179e93a2671722f2723b1fb7ae4679767692745e7a3b572126611273d408db3ed3ac72569f91f22f33d091747eca3ad1f4e8eb39d12d50bb409aa4af1a4af6a39ceb1de56617b535512768e75353a3ac8ba57b51ce9d256b99ecdc5e9da3be6634c5ea7f0b95877a263a42d3f2763253477a56266efc6a245d8cf0c2bb3e97a21d2b65216ed27e95a763f45)
(br 157
(k 7 11 0x8ea9c6d956bb2163ed49998db8fa744ad7e6155d5e8eb3bd7644e66575458fa2445e7258e163bd76216cdaec7dcae3f650bf858db2c69f2c6ad4ad3a49c499536dc754e4cd271cea35dcf4c0aaa3eceb1b6aaf25394e985554da1f675cac6dd5539ae8ef5945dc7eeac52369c8ef9591b49ca35d846dd55aed)
(br 69
(k 7 12 0xbb4ac8f94e5d99e42d2b2ec40b3f422ed2bb29844992756d761766517a818f8e726ebf858cb13f99aec7da16bd1f6af67a24194c219482114d538b142fe6636d2b6792b36e3e9d1de8599e49d1f73bb42e8cf2ecaa2b4bb428c52fc8326e9f1572b2b42be6ebb328ad294758f4ab9d685da8ad49d2b4e893b6cd33ad733d)
(k 9 17 0x113a3b1c476164fd1399b9c24d8e73cbc7d8db8993785b3ca38ad858a7bad8a36c93678db3ae7b171b6628c7768fb5399e4ae17271025d96f499336d90b2ee8e127331774725653c7c9bc2f421ce93aec73a9c95b3c9baaa4df6b0b322ce94db68bfd1537c6937d0c7d1239c95aeca7256cf17645c8795c7eca26ea4ccca4c2c6d9d74731b650fb8e8955dc7d8a27ccb14999b9c939970b2924da56fb3ad3a3bd3724f131cf1f1df1928e9b98f2b19e63c6dda0da36cce194b91ec7467837338cf1ecac4e8c5638bf2be3631ea68323e93a6e9f31a7393a33d0aad9e90b266db1776b19e53d1c7394e5da17a1176538bb1c92b2ecc3651ce46d4e4cd9e4dd55858bd32c95946bb8fa24a790b3ad7a5791f658cf49b1499a2e818bb8592b7d895c5dd69d2068d91347dceed11b6791f32e064ddd64bdf73dc98bb49ca3b3c9bc2ca2abad09455371b1f08d8f85dc4ca29471f448bfadaa7aab472171713ea712d94ae89f2f4da6348f9b436d74a99d685409530515dd745dd3442d94ca1943d2a66d2a685da8a5256552375d0bd20a15733d089708cf1ce5fd1c932082ca94e20e6412065507d7389f1f4024540a748b8fb5797a27cbb8fb148192b638af5966624cbd51867c4cb2c7e8aedd497c275759991f476ae4bc99c7d1d26697a568e8fb93e2d8e42c5790abaccc8ba328fa7493a3ec72563ed0b938bb8fa3ab9b78a72ec6794e574c36522e8992a38b14a3a328ba4e3ee3e9d19e896a8c2a7a466eb3311d9ed5ea631c7398e931f67589333e6623d2f63aec73a06b32e633e5637b1d9eb2e6e3bc8593f8f9398c91f23ecf95d94679a98f8e78ca7497a3e95bb68b67)))))
(br 168
(br 56
(k 7 12 0x31d251de81cbc229db390ed6398a2fc41b1cc5e89448ae244993a92a645299e24a8fa7cba24d1f16e67abc8a27d0f6a89f3145f67b0f4c8bf13ecf12a3eb1c87b56b2310ed41885d5d3e4dca3cfe4a495599c89f29aaae2442d3e9ca1f599ee045f98e354a2496b21f4c54193f18f2f27f254f91f1b7258785d145599cd9427d7e2890b3bccf34c9cb2d4a33daa85)
(br 48
(k 8 14 0x33cbf2f43e91a254b2c6aaac713d5e87233dc215e37136c711aa30ba5e8e444d8e6597ee11124a944cf3918e1fcbf738c7778ed3bc998e44a9444eb867247d191deb72f4579dec523673afe8e39d273beaa830156048fd253a1e4ca40c873e949384a244d192fb490433dd089d25e5fd144ecf712bb165b9aaaa7a869b86527e5ee24468ca512164993a999292f0bfd78efad12ba52fb9518e2355b8d9659194397e84554da3145a556fa32944be8ca36d3a99a49272a7891b64ea667a36d1b19f2f0bfca9447598e5fa64b291fa9e268b0f2729e85fa646234c5db3e9226ca4a649ee257aad)
(br 40
(k 9 14 0x62a3c63a6c478e66aa24a289ba4a543f8cf39d124a99473a5e24ca52326a8de6623cb32d8bf3bd2710f3f518739cc5719449a3c43b54fe85236314bf478cf329aa44cfb1269b638876348fa6f4506242c548d8cb495dd1c4291219f3f31f6a2f5aa27ecf329670ca34cee36d12a797f1f19e9bcbe8a26cbf2ba46c8d3b8b431e5f7d0cf91a3e97d14528cf39ee265a49592931b25f530db8fa5f459ec3c15d7e36c87398a52bcca176879cea636c5d9cc6997e65a28bb254c51951e1b4871948d638e743c91a3f3f28f2f18f256aa0caba1e2eccb33c5d9276799673a98cf49c6d8db87aec739d6bd1ce52afe363ec73afca9b2cacafabd9b82d02da49b46505a8d2929563842912bb29287b3c5dc55ab391766294919f5347851a3c679966297e659b93d2fc67cdc67c8c2ed9f2fa2842aecc56a85f9366d1365d292652358e9f)
(k 7 10 0x12f4dc8fa5f4518f2519f39185938ed8d8cb27e25928c746d2520656c7e7b81053974f222ac74a8a5254ca207391764fc54fa31113978955b68a4cd2f9c91f2364b650db2cb251b7455d9963bd255fa14a98bf2749b8dba3b3c428fabb8d8cb26ebf206c72de4621ec29dd4f1cead21646afd3d8f833f2a653564b49))))
(br 64
(br 96
(k 8 14 0x1370ca4e91f5e9a92b5a17050b3d11f7792f46ece4f48fccc77cbea6aed1447e8b4d0e1ae83db2aaa2769b25063cad37476aa3bd371df3311f448bd7692b47d3ba91377691247e2b6d25755a28659b71f4769a594baaba890aa5ba764b71176ae98d1dea3de68a1969a15a85537431913a42ebaaa89d05a6d053a6cda1e974234da21c7aae8d4ae8bb51f2a54d0fd6a3a5507a498932a8a72ea1459576659e8bb4740e8cb3da6e0432aca464bb0db1d2aa8fd15120fe4983d5d8b753e056506a32af473a167a133aaee44dd94858a9551b41c9549593e1d2b4399c53b59)
(br 192
(k 8 16 0x13f28f7527f8d38ab695a24c92aee765d66e6149da6e6d15b47f4a55d0d248fa5647c9fd958d92d7424d039286d8ed548fa1e8b89fe349fd964a2ecb78ed34699b65e99646cab32c39c7cfe32c4195b331c31f498e71744d94a10e4d974a5d291fc68f452936174a5c689b197aa551d62dd4a39d7b5d1de36dce4fa15760b98f94793aecc3aa6594cbadc3cab8933f956496b72b24a9f23695ab59e1744991b4d9b44d8f433ce73688dae8d446d7a46c6a21c8217572550dbbf8e736e3692a154f3d1654ec67e9c63e4cb2ec4a3aa6556777f25656d5c569275ddae7a49e9a18f1f2169fc8c678b3638dba9cae92ed19ebfad628e33cc79fc8ca39771b17656c7c32eaeaa91baecae9232c6588393a7c4d90b5fcac5f89b6392746e6675aec5dab67a19f2b17e63a7c8f996831de36cef998b775aee4a9d)
(k 9 16 0x9dc7c77d0c77cdd5d26e8ed5440e3f4d11b20e8e575535d86d9953e568932945d2b4620f465b2cf463933a6975b28dbae8db5967b25106d08bade4725767a45dda1048326c6399e7d4e88543c4d89b5d86dd0984458721fcca42d944d93eb2adb3d13347c8796f2bb2867caeba9d25687bb47a194515766128b6528a539773d8e86159446bb43ba76aa1ce8faec3b90abf19eb756d2447e7a47e8a9288537aa2a74a1c549ba573daa832aec890ee6791f48e8a9d24eb2adb3d1e8958c72ee3e2ec5d18cf54dc694927493cf55b5923e54d439191b2b4b7a9b0f978cb2ecad9b885cbca1c8c67c6cb9a871f19eada289bc2cbb2671f8e86d2678d32ba526f5d92895dd423e1e8511fa4c741957a2ecfa3bd0b452eaaec96ca20c9f2669faec9fd346a9965e8cba686daac74a18ef9995d9b93f4ad0319e8f913bcaf44fe3e42d4795d97524fd37da9334dc9f9df1fb68cbaad14658cf5b9755757a594819557517b5d5dc95124ac73cfc8fa9e9b91353d37b6d149bd745d9ce33cbb958c733e6e33cc72cebb9fd242ece1998c72ae562b4bf9bd562a1436d96554e676d11b8f8ef95ea4898e79b8936e68b550db9f91743e6631e6e31c7797d7d28642c3c8b95d2463a32a4d35da4ad3723ea191325f1f1df2bd492332eab452669191fd4d345d87a26c73afc8a368b32dc2f8cb87b1c3ba1e95aec3b9ce4d9d6bf2084dafc87b2c958cf5faec3a0eebb21ec72662ee56cb3e8cf39d5b492ba3ae9b192669f933ac93fae93faa9335649fd74abd573a47c63916ca4bccf47c8da7fa5a48cf42c953b71)))
(br 56
(k 8 13 0x9f1a7191a7451ce5cce4928ed368931264498a9f328c73152a27cbf429446790a2dccf4e895add121b51d6283690b455662ad5093428aaa72cf19e559fc1b58e5ba4e2a1df1d12657c946389367ce58a31c36a4c55a15da1aab70dacb15ec5156bf449143f867965262caacc94b2913679256dce58a254659271d2725f964a296e2ae729f8a95518f45768ab0cf1ec749f13657c3d125d16e5f873afca2b2c659b65519e654e831174b72fc81b2d1223f5d21e97ce48baaa9cc758aa50da4f6b21b4650af49a14a2125629ce5b88576dc44f98a769442162a39d121cd8a2154576d648a3033d0efa2862aaced9cdc4be8c7a290f32d64628ed49944bac1)
(br 96
(br 70
(k 7 10 0x1251733d072556ca42c545b90a5e8bd46cff0b18e2e9251c8511767a594858a84130a4cb8ab21846d16861da93d3731532a244f9992acb99c9899ebb431c2e58e831f66743caa224b89046d8e4ca604da20cc29d)
(k 8 15 0x541cc615e95a4510e665a5267150f4979df45559151b7452b974779da1dcba551ce3845d558e15c53e2bc3915f715e99439c3fa1c8a2acb72a8550aa391262d272ed11e16d0339d0e49914c218eab1ce1fce14f914ca9d1daae82cbb489a294527f1f11f439264f8877387f5b9149b8e727e8aed28a5ddc89327cacbb49caaa4514e4d977024943093776ce41090bc48a732eb33d10bc4865c8979d8889b8d157a6d1ce21ec70e69bb9d2631c6391f57b6c5db9d0e126c718e47d147595f375ba54515561650e15473a1dda274779ce57aac1bdce9307273895d15da870574487347a7c8a2e22cab3253331d2f276ce447ef22e265b28e776d1424f1239eb33d5e8bd0931cd944f9271508fac8e74df433d17a49bb4a221c5f8cb9b95c4993e7689327e7a731124daac449369e9944dae4ba85))
(k 9 18 0x31ca998f2b19e65cdc2fe6e456f2456ca5e5131d31a31b793091f3beca4fd134d18e2fd5b5d8855387d2159e32c63a4c328fabb26ea7309431273310acfb289326c89d3c8b9df2b50c40eea3acefbe8e7aacde2a36cef1573750dda2dc99a56cb15b9392b878db4ae66bb1264da9e40e6e43e56c74ece4639de4fd3911aae98d2369aaade4c226453e3e574ee7d17e8d17e1ca16ca46cef2569f937aaa9b7113795d6513250cf368499b45a24cbb0dacf328bb2545f9266d2342fcc7368cf1e87d2a88d4aebba13081e87247eea31eba7d2546944a8d1765f8bb1ca16ca4ad232ac97a3c43d8f5320737768af15e5b8cb87b3c8f8cb47e1e23f4d99aec4d92a136958e42921e612ba12904fa47cda25e7753d2b2a895c7ccac74ed24738ef18f732b4bf8f8cf2e6c79b91f4de9e4ed2f26737257391652169d9592b9be2444a164ecabcae3f59ce8d359c638c74fd77732fc77a8e33eae16f65c488912f44ee46797e850cb65b8cac9fa575b1b6658ef5fd0c4ad7f4bee247f134fc88a390b4ee1f2b312bcc7467a6f23aa877cbd371f61771f99a5e31e462166f7124697a6f89b688f9b45da148f90f67994679848f83942d94678cf8d90f918ad8fa7433e1eeda4d144993e2e94a1851a5685d1b6fa47477974ad2968a31cdb4e863d9c6798f53328b9d5cad91dabdf4a9db4beadb4513b5d24f55c485da168bcac81a6f2717e5692bb5903bfa871f496b231b590cf3693a52df6721953913359188bcd148d2368f863c7ef2ac8cb9ca76ca234479266d31a11ecf042ed36df44697d33cbedb4dbb50c711ecf36867a371a634aa651174ad966784511a611544c93e6563a77020f49917e3ed0b679b46797e8d0cb8d863aee3e33cc795a76933d)))))))))
(br 96
(br 94
(k 9 18 0x9b0699e88b30a9c9308f29c859fc9a1cd41768490fe252161bcfe559e91f5e4858e623cb71fd4f3d10fc4bb4da32291de495d84ad23f3d49442ec2a2c743bcd253ce4a2ada0e88fd14aa5146d8e9379c82556d04c2a11362dc6ba5c6ba3c8b0b79e90b43cef30a6d7623cef12e4daed1f3f86d11e4b87345934a2898a4a9b25c8b8594f9b94743984c7a8a1ae6d2a6479555d2bb4585869598d725e6e1b4151d6659550f3d5382a9ae29cba56cf43992e4d09a26caa614992b1366d18f5d07a36cc40f6da2ecab411dea19374576a044cee2929479c95724eaece47391f4addf450aa3bd27b6d05da29c9b5e4c25c5391366b895dc68a6a48f23e87dc6623bd319c90b5863a391458590f98e24a2a3e98db442d1f4cc7319b289312687a9cab1263ed1e9f15643da11c89326d025e56128895a0683a909f3f89b27d762ac8f498d71d73f53c7435ceb1037b23869398479a53e3ae9ead14349cd2584a249eb3399ea144bd1f48e8a9c91d176dcb6243d2bb8ac34510253cc539b28c2a1647edb8d594c6c745dce44dac231ecb31102a08a7ae877c2ec223f89b291f48ef34530a546d9562dcd70ef558eb9b8d78d9fe1611ed712b63a1f332066bc7d268d23e53a664dd53177478e9751568528ed088db8d74a3a6759928e749c5dd1c4d9263bd4f330efa1bb67246c586b38d2728d91b4df8254f62236a7b09b45bab24df4219469b0d742b4d21fd37aca167a2dc99a7a252a69bdd4baa14acac26353daec6455a7a3bd27b7927a98492863646ca9ccceb9bdb446e3e27e168da0895c2c85c7c4add67dadc27f0b958db12f592b7438f895a67595be32ef0ef348a72dd023beb236cefb8c3e8a89)
(br 74
(k 8 14 0xd722ab322aa716657a1c8194e29d664dd5e93126598612255e8d1ae3d92635d6623ed75d91f22487a1c47a4d5e23542db13a4551f37902454a7a391f29d2613abb0eaa2c7c8f95f156da7c538a745e1628c7795f6b103b787f28a866f22f232ae8ba4ca2943598a93b474daaca18e539b4ea44d048cd34a6cc46da2627e7f458f9454dc3f926c725c8f926af2068591f91a9e66c3276aca8a28ca724e624dcb31273185849922a313aa129e3e262db1024ea7c935d88111f37ab2c323256a4caaa3666266b30a249b5c205b64553e9111b49abe8ee707762a3e3bd178a87724d023bd1915ec722685d851e4ac871d6c72622862b614e90b39d1f2668f93b47e7e47d3395a748fb1c3b93a47e328fa293f3bc75c5c6bcae6eb7)
(br 174
(br 66
(k 7 14 0x4dd6f5f45f27aa127f250db348329a4512c839c838b36c8a5d4db408b34ac50bbcfe29c8136dec3b67a4693d4097d0e66923476a06f6911475d9374ee16eb1de51cd7156591ae919e91f51e3251cd7a092b4f6aa4f673570e73b44faaa8d9e91f1ce811568d9284e9dba91573d5b493a5761a0da4978d73bc77abe5636e3f45)
(k 9 16 0x1a43bc77cad391569f22a249589f21d1238810984717685daac9c976871ce2fdb62fdda9f348c586f62aac1c8d2ed2c839a2c5b9ec9c8771c83bb6e822edc2871ae9318e36e82a28c5928c59c9a43bceb5d8ab2dcb20f6db6b8ef35ceb1d6694fa248a36c419646d8d289069358eb448b23d1c227c7395cdb57f023848db6f721d0b36d8d70d2a77096e4d0db1c8a723677708e18c870934520e493a8ae120719448b71ae45d3e5757c93a3edb0e89f35c4da0ce21512235cb72b8b3206e7418bb4ac5dc7ca9c95b6551367585bc7c42e832b23f256d8ed47cae27cb7af915029d08b1da5d89f73a1c4daac8a2ccab17645164d227c25cd2289652227caf12e4f89f2ec3a2ac9f2c9a42bd5635d8636d0e2bc51c64a0b14714f9151247c43966e718e73aac4497647cfe18e1d18e7176a7d026516e24c872ddc21cf417685fa4ca7348e714693206738bf2de169d16f1f12649d3eed0fe7696ea7409452748f8d739d0e49a8c519ce49adc4fabc45dda77a9d120b42bc5aed093269446289f29e7a24e4a29e8a691ce6d9da814889f24c5867a511144ae8239e7aed509b42ad8a55dda3be3e85869224348ee28b144e444c7db6125da654f91f2dc32bb45ca6e47d8f472b250903a0aaa92a332b16e76ce4ce40cac86b150ca44c7d0b6b8eb24c75adcef206bf22aaf31245c43c7e825c64a31632104ed9ca7cb88215063e28616d71619592b49c639af1fa08c5928218c893bb6726722989384c6d643b55e27d2b599a447d0b2aa8424cb7628c327e3e40d5346e172513a2dcce31caf2dd06275374fd042dd8a4dc6976ce43ad8a1d6c5c0c64da2dc5fb9c5b9546b9252fdcf0b1467396e4ad571f09f9ebb41a927ac895e0571aac55028d))
(br 64
(br 194
(k 8 12 0x2d6be81eaac620ea9db2da4ab86245cc734963b294b55d33a9de485871b294f55e760eb651738fdb6a7810ef36ef24ff025c42eee28c8e29db2c94658db00a328371a2ac6592675176652a92727ec0c95194eaeb4d2e2958e79f8eb16f334ec73cfd8e456fa4fc9da7ae127a65a76db24e92a7ae7a9ac359169384bfa37819e8934f473cee2b55176518b323e9f18e97a4dce176de8f4c68ca474ea5522e8ca7499dd55624d1f23e53dbd615b91f46c77caddb41)
(br 214
(k 8 17 0xab8b7d3cc6d5ce0d1e0655dde46c4fd5d47b391f23ee1a9de41d6b711b53edee1126ed268551266d1891b2de9db288de8455ec50b690b9858fb3be765ed2b5968e51e9e5bd6d266eba9e0443d579590b8e8a1b6c51d3ae72de4f611da7393f55ca7b1d561d4b2adb8b1ceafaaf995c97557c4e9574fbe94f2ca73d1c87cf4edb08e723e73a4c9fd0ceba9cc41548d2a685bc947c091912e38a323d1268d175666e2c0a16ca1d56598c949eacaa9947cc893d4ad21c29dc5525bc9252569fc551db892713a95a373d476c35523e4291b47d3a24ca998e9f768d724c93a3e8716154e4e9f738ed0f43bd06752ea8d2329d1b6855592b4fc73a756f4111f24db63bd563855a4c4709551a3bcb724e63a32e11968f93398913a0b6d3b4d)
(br 184
(br 138
(k 6 10 0xc734d5653c39a355f738afb9d3e26ca36d84dd5d6f3126295977b99333edce4aeca44c7796f2b1df37abd5413f314bdceb292b8f8ef36eaf45)
(k 8 12 0x42cb71567392bda9d43690a2feda47ca9d5e9aaabb41d47a47c389d6ea47ced42d94779da24d1f6d96e9d1b646dce46eae48c5d97542caeca16eef31c4f956db10a5dcae3f452568f91f4e85f23e8922e755589fc2c8bd7c8fd0dce26d2b2565bd0f1f46dda42ce71771f5bd04b0885b28e72ed1f3a89f4ad131d29a0e555bc83d2a7750e72ac7285b28e71c4738148591473a153a1cc651c2771565bcac65aca39e6636e3ea3d3cea2073751c77d34ba9cf655551325))
(k 9 17 0x11956499d5477a7f4d1de27e574511f5d9723eccb21e93598934d91511e44c7d462eca307a29106599648fa253adb23257d47594a9ec4abe0493a3b619e8bb24f3d22715aa84ec944f8db50dae2ece60750f3dac91f4bc2aec561a284d2c2da9d44f9273d1471598b9c4994e39c77aec8e90aa70aa42a4e7a24c49b265f5f43fa2e2a454c99165d1de739948d4493f3bc4db6c5f94f330aa2ca0d3a45ceb21698b9cc72ea6d906ef3aaac958a9d54a9a8ebedb66234d57a69791cf3125761a298109a756f41d74a5512bb0d144d94e6d34a9391a859ebb41d7171af2b4983990eef13f671a7171566bcfcaccae3e2e4a72666ddec5d98f672173f73adcca94713a4289f8ad86fa1cf15ba893bb4dc9d497a8f15b698d2141895b42f1463c74bd86dd5e3a5a78a0f4692be8515f42e874a455a14776a46c81c9c56d5f2b612c2af897dbea657d0fab8a5e9742584b5d4f8b7911d4569640ce7938b79f93f54e3656e5e24cafade9db58b739c9393e9d3025bc56af7d09f0d4da2acba714ea2a836d84d2afb79348c722b7dc089f2ad0b6d9e85a4a3e06fa26f5f1af53bccf64a1234defe95dd49ba8f7d10339e4e47c4fafb2b43eae5868666d1fb5cf4e28859e873244658ee591cebe874714e859b6c95adcab3ac948f9265d91f2acea45d1247e2b1dac8b72ae43d57b3b6c6b98e39d675321e5d5598f9334be76466aeef13bb484ee74cccf6b24bd5733b3b32ec32b23e9d8a1da56123f5973cfe8a17f1f23e81aec599ae9d0c7c6aea47e8a47cc75153ae111f568ef40e8e27cef5d93f8eaac59cd78f93fab93f3be76b713e9e90fa2bb69bc1))))
(br 54
(br 184
(k 6 10 0xc5262ed23e752de9c8ed16e769c702314d28d13e81873578b753a243987352e622de821cc69a2933616729d216127414c5458fab48f94ebc91f449da85)
(k 8 14 0x4e442d149ea8a6058e2851e0eb3d4e9c3892aa468e75d57d9c95592a3a312a11b6beb9c53a16c316650bb67a4e4ed2574ba29a49e9da10bc4cf53950939468a11de73a9ced42944739dabaafa1ce9d13b2b24e4dc9dc0c5c39a4f1f9e95331462b1c46a764a18ea9cf58d2263a4ad4ba2d644adda8f86128d263b4a74895a5054227c91284ad1ce284ad8f93d4e5db53398ed47cad244a1103aba8e55d47a0a725a541aadbc4c61636ce74993d76d4ca391d85846cc5db6147873a4c59a1424e7a910e749a84769663ad4624d428d8d89f1c36930236cd3790d36107224cd24f6724f6637d24eb78e79c8e7a0d553bad1558d8af27d1e42c53c7c47a4d5a0d33d2b31f3b5223b45bb1c49a1676a3c6d8e749c6d42054750e74993e69069acc94c0c646d9274f95a49eab410699e8e799ce53b85))
(br 184
(k 9 14 0x154314ed4f87f55994315461dd4e1c48f559d44993e2eced578754554e5d1265590b47d151ce413aab42ac6f328b713f1d13f251de5bd049baab153a851994a09d5da8913e558abb294528b951df538a8779a47227c8f23e245deab3a8931569f2e8b30ea9f28a142a8ed314ca27c93206a72e8ed262d291f55eea4c5558a9d55a0c5370a355894779551507a504eaad0aac50ef1fd565d12245d16505255153e35d46654485db6c779b64e52562aac1c45aed1ce7791f5b8ab3487321ce72ac3badeca754e829c9689126acc5485a7477aca4e8a77082ba1dda392aa92931126b6d0455c976a4e531be8a75c8ab4e9d445845aac654f9744993e51429644953915e4d955388a328c5455468455ae23477a4aab329154ccea410efc0877a1cca5918e709ce694e89351c81a73791564f9d4559df150ef738ab70a7498a663be8aed428e713f2b2823bc5c9b8afa09439c8af92c0c8a85ba764a4cd2ba2bbd1245)
(k 8 13 0xd2769945c93d559035397449959769592af752daacc54eaad1c25693d45470dbd7d3235338337031594ea8f0bb45aca244f88a2acba59495d155570853c545ceaa753b4beada177033d313653482fe16ab14e29cad2fd3e7315a2e9948ba063aa3eb226ea2a9ca28527a191a290b429147796e42aca75ac8bf39c6dbb46da1c56a4c7788fcf58aab34a74739418b8e19f90345edebe91729e3623eaba989f1951e1da348a26511f455565354e5d488108b7466822dda1c09d42cdb645d0b5590f3b50e2acc5499a53a0546504f927592eb4118959387024e49d349d55a1a4acc64b492bacc948f849b6e5649eaa42daf411194be2a3bd8a24cab99ce4738874e4eaad272505596947a475550d24ceb3398a8931dea326caa4644ceb325267390d7d8ad29cd053a890ac9d62a5e515174aa1a53923f414ea848b85)))))))
(br 87
(br 74
(k 8 16 0x41a062adde7db1476ab42f4d5ae88b2b62a2b68a294c524893106384ce8793ec5368612228aab50a69045c558624daa0f5455e8932a31514ed5368c342a64b887a454d23b5322eced35408a94c517b31288c52f44c8a35117a63cc4c20c63788f5b86d49b14a5708390fead07abd29622790f22146507a42c6ca23b4b72ec0fe870bbb6cde82bd0d2a0b14c23145d9b6aa8bda0c6c3bedb370c524aae2289126878cb528eb0aba794c5ba728ea82356632b0da878ce4f9dc36a258a71065308ed4548aa1d5a26e89186ed528631bc47a946aa7c959de7da1d8a910bb20715298c7186bb3ba56a10f2349221dc7d20c8bb2c77aec5db15563ac8fb2cbb3150e222790d26122a714986f1d611e45308d5889e465a246a9c422a856e9d)
(br 94
(k 8 13 0x6b93e7d0ce4fa3449a14498ed8793e9908f228b62ec81a7e6e35d1b1cc49a1e8f3c83fcdd0a8911b23c5454b3744899368ed2da4666e8942839a246d0d226d128520d0433d0a4f51f2153232f1f28633edaad5846b99f4f17676d2453c94468fe15abbc6cf4f20ff1b1768f266ab1df370b695a6f4121e33e6e47d572531a3c87f4289b23cdb3d44c4429cfe0c5267687d348a72daed4f476a64b9428c54641cee44798a6916676a642358e5d56d9b9134668a4111e229bb23cb635ced3166e2e48f59944c6c44f33118aa091d4287f0ed4d9f44d9568518a98a828d3494743c2d9fc5694e93226ed4c8c523442cf43288a2648d2d9494e5459b87d43cc41091a214a24cd4429d5b113c93d3144dd14928a724ca224d33511565b48a125452acb6234931af6d9b88319d0f411ae504bb8d89329e6e25cd755c451261)
(br 164
(k 9 18 0x46b142e8fa094ed46a8447542284c7569843e8a1308ad0f55d5167a17459a96a22e45b286469df372ce2a33c7796c6194b3762a4431e2e24c6f8da3e0fe8bb848d316821f465889723851f0cb114c87723cad0c537994629f52204a8d508db26c3d98cef0cb709de469947791ac530a748793e1a4b9bc8cb22c61bbc9f9b89928566444e12853a851224c4ed3e8ab42848b553230c6191fa8a44819d6489153ca644f8728556877872575c33d0b34dd224cd454a24467a94ad26e7791f3b5c28550898a9446d6630cb630c3391ea59ba458a310db23c8719e851b68d4e90f1841bcae21c7a36d61308c72ec9f88943316629d11e98a9442ab4d23b465c449891aad29430b14f215a4e8cf42c442e93b315c861196194c22e4cb888ad47e629d4c856976610ba7911a9d1c252a15421d2060772cc7aa0b84679964106588622791968ba062fdde614e82113a4690b1107a33d3a42cc435d3a42d05722e430d0a695682357e47d969d4c8c315367a2e215664f9df8f0cf4e8db27d0a36cc23c95c9b9da1f59e8b23a4ed0542452067d8f223c4458667cdc67a1d224c91f11f61a4c77a9c73b3d5a31ccb5053119ea0c442b9e410a64418d24c984468c76a97e67a453a32cc309f7db3d426d)
(br 54
(k 9 15 0x2823ed03b889f20771dc8c3889c487a567917941a1e4f9a4479aa4c51a7689f1bc4994462384c32690f0b44993e4394463a362218e6725681b548f34a4434a22328e624e3647a244fa1e51d4e2446149a642dc874c8d24dc878f877c7d121a4b710361ccc61c7d261de17606c35389b0d2b31f69f2271767ab4a38459c93d51c7dd177210f5d126418e49a2cc4fb2d3223c3be34ad514498c72ba4f3919f413486db2ccf44849cf5450ee4d1b73115a938db988932b68269196a0a248231caab2ccf13e678ae938e7a09a49913e67a262236cc721e4b1325f8cb7088d98b5c67ab49391283309390ca889ec1ca4c5ba1e36c834f8c736d26d5103a0925556e2574cfdc8d588a341f58e36d0f659415fa64e211c32ee43d93412883110f66913e34b145989b6d9f6cf1cebf48a748f8379ce6d96e8d11a5b9fca7638991b6b718e9f658ef47c46a9ced618b308d1fdf6c70fe4d88b45cf6122db46c6c2ccde43d173d8db46a759ea1)
(br 174
(k 9 15 0xe689236978c73b4ae1ec7a939a419ee19ea9a33e4a224cb110cb33cd2a11964fa2a2fccb8f88bb5c639670f3ed9e7109923c67a24439121ed32151dec5132d54e888a64ca17e67a7433a1ec519ea146984348e221c8f02a71225c223c870fe7122622184896289f1a4715289d5c83d9a433e7a8d19ea5509247093e36d3228465a644a136c700acf1dab9468ca3858a117dcb8467c447126ea1529e446a2233dc254511529325c93950a143e8679447d508694dcbe9c4679b633c7f8f9da49112768cf9e91b33ea29119e27acf8da8a544cf9b8ca795283ca9423d4a194a223dc227a6534a458a311558888726dc209f6599ee127a5f89f6599f114492b51465cf467a4a354824f5c3113c8e121e3d2373913d3cb1c448ef1718e1e8e175c0c70bbcc21de7921e77984272e1388e143cf28d2724f52570a82896293d19e7119e9e8cfa6c4421c933091a3e8bb42d05720f66919e3b9de891b636d0e790a25bceba08b921ecfaa95133e728519e43c6ba24920decf428c28d176248f2507529c9f54218463b85111264ec54085ae87c7d3245)
(k 8 11 0x712698a76ae42eab438666224ed9b91f3b68a1c636a504a065318d2c3116935691b23e891038fd449bbb54a3b48a9f44d0ca47a958a91071448917691f0e325a88791a55a5ca145095a5047a1323d14315308a13c8994ac9c9a43fa2449cd24f4f26a5152374144b847786dce5c236ea23ec89b6c6dc5ca8c0e82611335b86f1dd9e2dd561a50ea14e84114770a226913e8919e568ab5ca1447e8a3562233e621de9d2a2896294513b315c9e6e245))))))
(br 93
(br 74
(k 9 18 0x27c3b954b2a1429caa42944464ef639d636e1e31ce7a2862e34779b69d9884eb1d45a09844e8c76289d9389d4dc444f93643d0a0e6a3309452468523b61444a394948d610a33142d944d83112682a4bb44d961b2961a48a72de825a48989dd947b6131b41a29495063a615e915141c6961a298448d7a85568ef3b475073778e7769554a3bc3be5635d3650632126ef0dd9449a3ecb1de6d9cc8f94e36d6f2316e77a7d3a8117a2754d0ea768632dd3a5e46da768a8c8bd8ea2b7123ab29492dd3a524ea39e2b6117a4ecc502314a513e7726c29ac28118a5ecc4a2072c4d44738ea498c52756e2dca75ed844e8a72b57b313083aa6c3baf4a507a5bab477a4e9d889e43290a574552168228abd1cf5d0375ed846d954a28dba0a7502095af68a8128a879a5510fe5384dadd7a35d3a35d5a62d04c22147327f5d0e6311aa510871e98477c54559a1ae8aa2ad0a40d3b4113b4d88a2427c9b3a8773089f4ad12174692048a9ec63aac8aa1d5a0771ea2a9f62888b546a956690c6778aa8ca04779ce4da32754e90f3bc76912e713e524eb1f52a443f91f5b8b749ec217a49d8f3718e878c3938c736d6f1309da0a3a488eb1f3b89ca3a51541c1862ef1b67f28e4dcab6b92e4fc2c309864fc9c639021f556155414eade56a1)
(br 94
(br 68
(k 8 12 0x4fa94baa6c998ab4744da3eb2514d0c6ca2a108b55975514478e61d28b6d50839a36a528a8da6ca34111d56442e8aa5b08b08f41ea8b6d07b19a0a04818ab1eaba2ad5d929432c2ba87481db6822ad5d9ec441cd4a4f9420f5250e73d889e4a28690ff1b509411de40a4d5a35c9712645adce7558889cc88aaca0abad52221ce821553873a8a730ca811ce99a1f1b4d9843f9454f873529454f53612eef26c7594a46d0b539454d9468229cc250cfb26f414948dcf62285)
(br 80
(k 8 11 0x14504ab0cf4b0bb4458fe7698d9e87456db41a9615d54528a1d26877a834576a04696caa89da7d12b25e49c622e867658e712f53944a1cece73d4087f10b938acc9d0bc087347e833d349544591e7682e96f3dc488ecf4a29279ed84d2514a51619e955020ab510ff3d889e46249184995d868a2c2d09448d9a45bc467a1360a974ce92b4dec224e8a55a09271a412c44b691346e8b41568458aa692929e9444dc732aa8b418e8ef49c9ea6c22a6e46d913494489d067261)
(k 9 13 0x11b1367d28a23c3991f6511e55cf50b31082288eb9e94a184fb4111628c8ca7cfa29c41428850e65190a2155b6130885a8c28a7c22ca2a50613284f8fa513991e8509a208c2ad9884f9dc52ab5310c3250fa52d241cd5b3d889e4a5a66ae943a2ac21f74988865286ae91fa489b59e8ab08a4b5ce798a16ca0dc8b12f6f28a97de45195a4792422d4e2cd2e5192679269471e451aca85246958ef9890bb0d142f9162489b4650b4118187d25da22c9b11631136bd97446ec226e22cb0a34186f3b53b4d9cc0a4ba0de9b2a88f06a9bae91da29242aa7646d1d0ab27b095323f4598855889e4af9b6146511a89b43c8228c9b328a71ccb226d5a24e58ddf6123f418ea167a16e7590a32d0ea30b7b28532dcba9710f5395a55a2c1f55656a4ca187db290343ca1c9d960d40ec3a3e954852e8d729e461bc1a8fa151465539a6cc281)))
(br 164
(br 80
(br 64
(k 7 9 0x56cf4ed19f152aa454ea5155a529e414c9b25fa13a8b7294639b6759ea2a550db6b8b3679961dedb8e90f456aa33d5a850fa26cef1b6b7108ef40cc75690faa90f2dc819b6453a8cb16e212466d9d465d54aa9d)
(k 8 14 0x9111633cfa9d23a8509b2e95a014fa1d52b26f15488690db209d53a174511de75308ef42e94148fa56891454ba0105148885aa8db1369d3ad443a8534f4aa11e754283aa445515647a16b2214750aae10c2534f42dd15d28ab2b28a82311454594a569150ef479d4aa23c8b103479d4ad308b0a366913645c44f222c479d53a0ea20b843ad050a1d186274ad31897e3c57504ee0fecf458ef81893598532dc9ca82772373d09d6b90f5bcadb62153e45))
(br 86
(k 7 13 0x16f43d3327669ab6546871f222a18938fcbc9b9865b84eb849150492274a5c0a662452e1af0f10248bbd172b136779474ac9fc8dae24cef21ca55f8912aca530e3f0313a48c678e635e468521691a7502204a539d22216cf294e73cacc8fa5640d513f8872053626d6ec7)
(k 9 15 0xa326c731265d1b7231de4d8ef2e8ab5d4ea610ca4d8ba194edb893d1365d4ea61b084f936750aa5d8889b27c4f99662790aa4ad6d184d2cf4ba14d7519f15154539ce4553d2a824ea911de858db25e24656ef558db538ef1fd3e7d091b883bd4edb03177aaccf4086dd0c97986ef26e222368fd946dcf68285092308f224c1dd3e651b6499f431db6750db35434994754f8a30cb1f618c427c87288d25948b149198e4ad334f63e206c743d338d91b47e820db2cc2cef26e623ac8798ee118eef1dec51269b8887d2dc6d9ec4b867438747783d958c7328872143a391b67511e818ef459145590e3bd9e1b67d136cf0f647a4c1217edb229a4c2184e73b44d9d5723bc738d3610eb31256256db5bc44f21ec9f0de1dcf6690f6d51b626f4a5c511a89d4439652236c7391f4fdb64952359839b5c59b3e5633ce74fc2c2ce3648c59c6c6dc7cee1b71f9e887a7c8da1ec721ed795b847da1e39cfb638bf8192f43e569b25e6d8ab33c9592b5586eca4dd0f4bc6b8ef1f7091f36c88b3cbf3992b4bd3eef06d9dc4edde675698f9272b3e9965390f4dadd029d2821549d16685889311564ec44d24c51f1a667c44f23bc3bd7e4d1b63b8cf15742750771df2b6791f43db61970b5fa741b70f9590f91bb4678db188db34ce6514d325fa54f8d36595d5146d9548fa75c33d4089b8ee8db145f8122fc5f94cb29d1de8f93f4bd1bb085fd86233d23e8d91bd09370ef1f46ca219497afee246c9d88d4522a5)))
(br 174
(br 80
(k 7 13 0xab1e487956693b47787b23cd224cf21a4ef40d12450410e8a0cac9a2aae10742a49cb722870c0c67cac378e6db2aa045596e0aca0adc9b24951454aa514f25144ad3b41d4877a74551e67236c5118802a746d955027d2364493d3c8891e46233c6791f6dcf46795433e7a7940a940fadb3ae8250511aa947505599c8db5285723ca224f4127a95d550285)
(k 9 16 0x47b1c8b36c379b621cc224ec73ae8226d0f889a41a4c227cdb7086ab6e22890db7084481622791ce10f5f36dc231ce11062223c9b10e3b9345b9046daaa9c9a4c240cdb13e410b71a4e16d9de21e066124e5b9de4592b4fa0711448ed2dc63d7c83256db2061a6c26125ea68db92aaa2de7b113c91431cd240cc21a5221a5272de22591ce659d61f6c71ce53c0c8240c819074231ccf1272b40c67a7cae46c4598f2b21670889739db03af9194ac70997031c2b341881c9c87cac93c94a9a8627b41858895bc7db68109f23f41348f227c690694f92631488ef0b29127b611c3511df4144b149d9ce2373b448779cc45c6c69062792890f1667915377a26223bc77cec29ddf1f18a1dd7f03444539254f66e558db8d8c5224bc5052f5fa3f0317e4461e5ba3f2b19e85cfc9393d39e3edb40a9448a7213b2510b3d2774d888db0859e8c473136a1d949f4092729439a044e9f433d3a186ca0e6819ea1682b9))
(br 64
(br 80
(k 7 13 0xed20663c54a2ab4ba959a2a94d29f4454ba554ea529e4818736d85b40cdb4490316ec71decf8a8a9cf55525636e7b8122a9ed848aa3b59157413a8db29d4a3427539289454fa5526e49e9a92aaa36e7a53442d9e28e4f3dc09111b663cf497b8345b095527ba527a54eaa5508a0295a42cebc127b85ac8db16e55a0a74958ef27c5993f2b6799650c929dc8f85d1ce4f3d35acccadb685)
(br 78
(k 8 12 0xe743c99a773f24e33e7e9f1ce9390f3acfbb38e79fb1c979ae29e3ea189bb1c9b93ee71264fc7e3239d1f35e1648d2f39c9f939274bd370319649d0b8789332dae21cbb936c728ed78184db1c9f758937dcac9985b2462257c9f8f90a1cd264ad2f49442e844995c8f9cf5f126836b8ab1779e91fa692fa2b84338fa46732c29190a9115c48a384e73ad958e24c1b1cc89127c5893af8ae9f5fbbc4ce3e43c27e624ae831f859132232b0ee4ed131f778ef39c9ec7e864944f873b0cf439a3f3123e39d064e23e959f493a3e73a2485a9d6edb)
(k 8 15 0x6522a9e8ab29c5966375454eba503d3adb42987a27e2a27c9b2e86d874ca791de3f83eb6d4e36d2b559366114649936244a3188a719e9b2e88b1269b398b326e465521e24477a8db66785d1cdce0baef55a1439916479034d8a2a4cc71266bc0c739268b308e72aa9898431d5667cf4499ceed19e6a88ef04022ceda5c63315488d539cb73c870bbd031ae4f59f2b42ab48891958682989314473243f0a3b41a36cb09b77f2822d0ef449eca9ac3312064493d88e64b0957851e88cb9e8a28c51a2445a7eb312e45cac2e2895fc0c519162fe0622dce22e76db2a8db196739d473bb4679973d3c931444889612a91fa2cf4ed1ce75488ef23edb1de392b265919a09d436c622fce62c2bf26d194f89b65cf4738cf36ccb9e89fa0bb50aa5)))
(k 9 14 0xa2ab4a508fa74d3312329c94a312511034e9a66251555144a2a4b59c8a44489650ef4ed664a1728529420a74988a5aca467a244ada6c44879de49d3e43c9e9039c9e446e7a891c20b6db2664144d0436e7a40e722249eb86a21b739b08b70eedb1b66925681a2682614e89ec44738fb415c89d1a488a255a29ab09e44f67261116308ab44855e656111eb911b4991247f54ea1d4fa5507d6385b1de819d47d2a8f3150ab342db23f599e87d19e75928db11e3eb84a19a487d667246d27a0a75424f45c95b111124ed44528c22dcc09a4938db449853b4127256925554316b339c8831a88ad29622912ce142983ba7d1e5d45551891505123bc98b9cab17e6286544cdc6dc6d4a2a2652a25d122850a55362231e62795685517459522651da3b4aa7d04a4c5da2958a792157227ca30ca890ed2e82ecc4f21da913e83142ae477a624ae221de894293946d4514531113113c8628cb370cb4514eab46d22a50ed39d1fb38ef454be176a247ca54591f444328ef032cc8b428d54c498a9b113cab436cd2216692268231c8917f4314ab731622314478a6691dea548a74b23bc40e725868a53545348ef4488190489a09252a2a69e475a068988a7434a22ad09da0ae48b71))))))
(br 81
(br 117
(k 6 11 0x15b378594ec323a2ad2b49b144094ebd18a9e93d53c3c3553d5cb5c92a56126c587857ca195c553d6b8a11432b28ebd9badc40e6e2e4fe44a2a207376289f0e6b72ad3a46d2340d4ebf)
(br 105
(k 6 8 0x10f16e950e24c88f2fd22c5085598812ae5624ddea514e24d8e5989342e5649d1f122c32948ea3eab77ae4639662e44fc3c67c2e56ad)
(k 9 15 0x13749b0cbd1721572b858b94de664acafcdd272cd8a4acab5ebbc569470a5a88b9226e256a56c314acb4fc7c8f8e75e862a441dab48dce58665a9c4dd4247d5a5995f24aa1a4f1f0e7a1a4f3d5cb5c2764e465274fa722652546d27454b8ccd2226527223374e4ad11242a7c2a90b47d3e35516314da9161852c2c5cb0c9ba4c42e6e9f0ee9baadde2951f13b376589f1231f6bafc5684bb0c369025518661245422f4b946c21d323c89938922fb0aba389f9b8ab8fc0c43956ef6291f1223a8b73eae440d324c4f249d02bd1453cab5da10f40af477a1ead136205de26d2b899b62f4ad87a859e2dc77a845c8cf3bc40c5542550ef509b43bd7a39d6e226ef5c9e45c88d1b54291498a128e48cbe2351e5fa3f030f6ef2470f1864fd36fb538d7232e7126ef1df130fafb23e7da323ee564dd3b1b72b27d7473883778911ce4f9f5f61ceef89c54af9de48d3129f2b29f33a38e72ac91973339b8ab8fc0c244e11c399368db21c7b2dc9fae8b9222912c8871df591f4bf408b74ac9c5c926314a71e5c217e6d1ce59255222346d16e9538870adc22d654150ce53ac7)))
(br 105
(br 92
(k 9 15 0x2b4311442649ac8a445f5659ec44888611568222e144889119485b2838a14ea1e58a1c5790bb6514ac518838a148b7112e43c9a14f318a89353c739e89b2064da2cea14e24d6f3d0ba26d033f9034592f3112681a7b6111f1e8cfba90b2ad04c20eecf0ee4badca53c86d9568e9842a99f3d1d5220d755c5467d9498d546da3e6788f36c95b3ca5cccf44cee24aec345266758a79ed050a810ea4f5321d4469544d94a790fe47d3d208ef43c22858889329c4d9167519e29c933a8cf9e9e4998db33ec26110f99a564cccfb890f33ec224ccf88a150210b5aeeaa2ada45eab151365392b2050b650fa3cb16621549999e7519e8f88546885b6d9430d325990f4db14b69a5b0cf5224f430dd48fef44cd1fb28a733d819ea168349256a092f2becfa38916296518a9cd85419e8aac4497a4f618a92b43d7122255a4495d063f5d)
(k 9 14 0x8ba1e1d566a714eab097858db45cb353a54354da45c87a3d221a49909f47a4438a55660ea791aa8b9172cc878d8874651e910ce1b5aa1e430d26361e51e8d2a29888bb5522955387f22c4c8928d0d247ce2950e288a2556c522236ce24491f31522315453c8bf2cd0a31477aac8bc6c44aa34512670a6288e645f8b3478c5a9957852c91123e851e430cab5152230cb3429113c9642cce223ca8b148baccbf4888f2ad0a315453c8c6ba18b111de992627910347a3623cea444e19e84299eb330c81afea291a488b2a2491e423d8a3163e914a8ed45c3b6c243c93a1e539ea32a710f4288588b3c77996ab1da5152e19cfe12ba2bb429e1e4fcf50a2c33d48afc6587f22caa584f2b740a94a493b8888f96d224bc23d4f1f27b27818a7222ab0ef1b8b8ef1144fc2e56234951248f9b41170a4a915a48da990e64d9161fc8b248da8123e4449b6794954531769e45599e0bd1fb18ed33e9a9163885c5c3693224d024f52252c0ca2bbc9799e5148a516c65ae172b08d2c2851b5024c88f31cc242d23495f8a5354ab31c85d248f92633c8a43cb624cd551439aae172b5b8ed3bc9ec5476a1703081428989230f678eb8a88b9dd0315648a16174909176ced66ad))
(br 99
(br 78
(br 74
(k 7 12 0x12b44c2fa6c14c7738937510e281b1488915316623165e8fbbc4193e40d23190e22acea2acf638473c55020e24b1371149acc878ea3ac150e4498be15d36753889b444f21f49b1b64fc5489c7d024e51f50adc8f8ab4650220522ad0753485336d0236cf64653ea7)
(k 9 18 0x9b2cd392067090333cac55942d70a770913544e288a7c89c3c9caa21a45ba7261a08d71a4aca64b7206b3708871f4e11a55922e8fd05422dc5b91f2dcc3410c23496e23566e10f22068d1e5731121e16e8d9e8ab8aa3ea1ae82adc2889a4709e6e2451ae11b395053119f11348d539ccf3c8419ce8d33d4239d03489474cd153b5323acfb0a18a99c979113c9327513643c3c7da7d6e07d389229f5f84d9a44da84915689f33c46a22792646da4446984a1539b41f4d71d75d4c8672acad3487d24e699888d1b44cd445bd04c23b47516e990ab778ab629a4759e62236c17cac5596e5318a5b9dcbf167190d276903a086988aa35d1b492a721d6a24acd74e68385388ab28aa8a6239e2226a64466e298971b289a1242d88a349c8b3b89031b66229e2269489643d8ce6b96e538c51235991f53b844d98b110d77098b4134895923539665bb8432d44329d7112be5bd05323b446d05721154d92b77aac34a06a71ceb7acc3aae44cab5221566916ea89d54248c9954455cc44dd041a5565c8f3110d240e222de6226e82412664ad561856ee10ab3a8ab46a843a1de5bcc430d045b9b636d324ac43b14d21d4f31107f4c8d2172671249946a44b212ee128479244992fc67a9cad1d64cadcdb490be9791313e95c0ceb7092b35c95a5e837787d4cc65a06838c8eb1ae7389ed3c99cbe064bb8489bbc8a92f1927a67c9d662326b89177aac7584793a7d7e19c530e1338e12850626ca13ad1c939375523693a46d715641a469f43d4e2069b256ef19f271ce44e0719568eb32c5f21c3bcea87a6c6d9653a8fb24e5644e1e4f9f56e81))
(br 80
(k 8 13 0x1d53d25c5592b5e92a6127244c975b8b7599b4619665e9e4912561f73dae9852576f2569bd74c22a22cd6e6d0fb36d245596f5d1366daf67206189a6cc32ce4e3ec9f2e489adcad4bb3c5595a2f4b70c2ab4991b4acb924eb728e2467a95aac48ab4ff1f1561b549205f620c9b8a6b711a40acc40887204ce204e64b954619d65597261166913a867acc44c95ccdd6b708d2669223502ab3f8ab25495a2633c95599b4a3a56554e75b895205665c9549149c54a49f62547f298ef51ccf1963390453a786d154879849c923150aa369d4ee40c339033acda1b5221b4c28d2367d9fc2049f819f687c9e7aa7)
(br 86
(k 8 13 0x136a2c0c469247793679103b89024aa44558ef488a4a2221cda991a4458e61ccda811715266e235665255143a44fe2068113226d026d09b2d972254d22dd02613ac54245862835b4ad1b20c939de8b2a277aacb7a564c541d388fb99519f86dacbecfe30c20557152a2348923c8da7f3ac7c5993644e36998812ac48ccca0cadde1a49b1368111aa8a45f62461ecf0b62c8c3a491a2acea1fc694a9033ad37408c3505314444d8f699204da3ac759f74d232469d7374891b4cc8322c4aa6c2b93eeb18667becf2a7)
(k 9 14 0x164a70ea11ea73689269049559c43694e79126678eb2cd375390f29d3e910fe545262442d9666d53883075a4d1ca4cad1d1de75adc2ae92a71d640d669116e539e58a9923e126612454e26c75a64790da248533889cb84f248acc989aa2a93230922234f2a70e60b4e20d2712494f3bc3b91633a64ae8fb459a43ee563b9c4c2ab62a54584c25045393661468539852a4dd1d12a4dadc4750f4dd4e6d4c88d18a991264aa7c4fa8e234993084c96ca3a1f3798a22a73c8eb43c6ba3b7911b3719eb71475388376aad02bd28e7694e8a87503dc6a8abd16e32d266236d1347c8fa4ca7a087f29c8e8ca3aa6d0214cfa1cc7f26c38a5c289f492106458933aa6c19d362048b5390f4ba34539f4aa13c75a5c6788d76a7c9391a57cef49e22a719e3b55d228e71b6ed29d029b3c9154c4af98b7127b112e23119e24d365351a8103adb51a33d154d93d33dde13edb62d2522b9))))
(k 9 15 0xbd15ab717a2acb730aba7f1727517e8913e1856e2e4b799a4c6189f45d721aead1269bae56e5fc548b8c24741c63a41aacb37789eade1e4fd7ec527a658c5989de2a7172731b6b8bd35c47a7eb79b8bd5742ccb75e9973d3161e314ad0fab95fa9c5e8615f9135b8d722e2dcc243d02bd27a5ba84fe3a8d70e6b72fd122e4ad8a86124a97accab24a55ae4c3166b71de95ccc5cc55264ac3092a32ce22ce631712655bbc5b9670f2fd8a2f449bbc1971d9e8e19c8c32866e2b663172fc85840acd270f53a5c9990b3b92644c59d248ba6e45e7a55e2a930e68a8e2a0a85ae4bd3313e45a672b12f27e7a99acd9624ca72664994a59cac98a0c3096653c3d8a1c41852650adc30a82c55c91b2e4a721e2ccc54ce56b72461cd235ba7c214c251e2238818e06ad20c91a7d02ab12f4ce2227d472924fc2d3340a957e9d1370ef0f598ad87759c5d0f53853a3c4555a52cdcab15a52850a3c7f538a523d2e2953f176189884db896461d746a88abbd863558b4914e55a057242c9f0c38594e44ab4a494ea52364dd1b52b148a949205564cc2cd248152a757e91)))))))),
    (br 102
(br 97
(k 7 13 0x2a2b30993f8795ab1c8f93f29d8e9509eaec5bab63e5266e25493a195151e4250e2ee722a538a72bcada38293375fb1497a4e5627b371154f66ea74f92f26f275dc0c2ed5651cbbaea5a27ccf12abba6c4c4c94a4f52d51d1d27d8a50c1a52ac718e4aa0450cdc63a3d7640cc70da42a7d4f072ca8a88b4bcbf14f1f55a364f45fcac9ecfe6f0b)
(br 91
(k 8 16 0x14f32c65d0c4dc8c47e3a25571a384ac7d372668fd1ea64dc41a8747a4895aebecaec4c6592a3145dd4df70f23a4cd768994991c1c3491a0d27513b2527aa5458fb234a68bb42cad9e89b3aa950236a8f9d49d2a7512c285c7489a0ea3cb4cad752b2115d528bb53c439474711b3713b0f27a26e2a5ac1d8e674ab09767d3ca7cdc1cda6918cf4fd565dc1c295256789b6bc2d13459534dca3a3e4b60ec732c41d56d74acaca193148cc727a85b2cd79f883a7a692064242c9d216d795a7c69a4e908d3a98b99f86299f4719f374bdf627446aca75292a988f9ba946ba561e3ee26b31961a72b83893454b5255af17)
(k 9 16 0x29cb321ebb216bf13a4ab2c9ba5653515a38a74553e83b1c4994e2e5064f43ac555a14eafa388516a4e92a871024ea4d7609b43aec8aa7a9d1722849b25576936382d5768716a2ecb54aa4c8d9089343c9e936ad8b93113aa713abb17298a7e2fcb590c2c4da172318e5fb2d134fb9c90a9a40ccb9e8bb0a340cf465a069f0e24f4cb4096a10e815f95f2145dcea513d5358e7da2627ac7838a4cf451a0c9ea2aad2ba968ad8ad1c2054a4593351d2b2109b3a913454fe4f5154953a46d1349b1c90a6265a269f07f56c5dce495311064fc842d53f3f13d739219fa571f14690996bf03acf459ad43aa56422543ad5d3395b5e16ab0b99ea4a58434a173d4954d5291f18a144c54b5594d94d576a2fb0eb131770f12b8a92bb2c1d8e2e440a94285f683b1c6385d9b933a78bb27ab9276ab858a513a55d947b83cad1641d3b25687c8c4ea6e908bb48c35a8e7f0b25692a7f134f92b18b37242a8d3c639a62e693472ca4d89d62aa33f1612e492cde5629a8ea94b8aa31531495d967f0b125348a1408932b49d3a90b2ca8ec6ca4cdd4b0f14a92a5a4969b13598a5226ab10ab310f35e3635e5689a6e2ecf)))
(br 90
(br 74
(br 166
(k 8 15 0x24ec3126cb186aa9034c839dc461ab4f255439dc4e21bc9f48b1c3852224483aece2ab0c7488ad5c4f232ce28f13363834ab493c1d8665cdc50e462f49bb1e4e43d712b63e195712b4ba9da690495d9c473791715d90b47f4a708c32f6a1b1c98e94e1768c74b4736517a47c89a3f535851e0e4912655648d2712256c7d8e2e33f3be6f510790bba3a662ee3e69638bb65a745e9222ed0324ca716e77a4e2dcef49f3a3bd27bcc7d8e2dc912b49329c618d2bb42c278512f5763bf3a4fef31f558cb0e7639a53a47c61c0d1723eef1ae85af66e89)
(br 170
(k 9 15 0x7f28423d6e7910e9b90b55a24618722df122ae8e69216e10d23c8c385a6444839314a3a1689288c54ce545b98e3a2c713e9d24c89d68739c46d8f31527e8918e8dab62768e695d8288c770873088927122446db661937708c3ada8e696286dd4d1b0ef61cde164518e8da4620f895a66e51d7920f6922f899693b2ac999892b626a22b66928489a09432a76f1765592f832065dd1cbc96f46f221147927e69c4c54388779c4724aca24cd441c8d244d075a31c83a573f0b75458e558870a2ab24923456c34324e8dd070a3bc91cdc9593b510e252ca24ccc6e224ec71af371969d284658d2991ae2ed03639e692ed0bb5596f51c77cfd8e264510fb63d1ea2274c7a4828aad1ba0843ea2a4d0c63a933f2c341919a754cb4abf6f18e768c5106b755d0c77d2c30d563ed4363d1e5a2650f0b7348a2ab45c62a165be8e0b69f710d34998d945d937385da43d076283b2a38510f2d3ace231ced4c907508c30aa859076286220dc2690fe21dda910c376a845a1df1535aed26218b1455b84739da40d8a991dea11860f65176a46c22ec42d0e42d566918631d0776a44925d)
(k 8 11 0x19d12bb88511270a4aec29123699ea4b7d241465741071b8832dc523310fb28838c6c8a50dda29cc70c728a44a11c4ba5c46198a9911e792846da469235ca3b1d1f29eb0cbc95c8c1e6e21fd23490d230d224ccc6cb1522e227651c85da2b65288ba2dc5150838bb439b15321c4558bbb29451208761956550c3d68c3316b2624c5b29a4157ad76863956ed656b230c76aaeca51186558a71de4daec9b9fc718a975221a55b2d)))
(br 94
(k 9 13 0x29e92752de31cd55d865108a529ceb5113e1debbb0cb43b8ca2fc659af5317761478ef1970f2c2d79b89f1264fa9d8f4d1461ccc71771b5391b35d6624ced13e59aec47849438bb148731ae551b482a710877a167311e85a36bbc6cf4a788bb5d1e53e6e24d8e2eb373e8b09cc778a63ba3c61b1cf211e3be6f5113651d3363885a6d1e9b9d64a4dc20a6e23eb64de8e126c720e8f999d65a43cd72167da3c85cdc70a863fb1c40dae4798f1b21629d0bc291bbaa4a6d176858575b91b23cc73a87335d6fc69e67aa11a50e42ba165d1e5da42ea242e4a0ae399688d86b9bc2c2b93e8f94185ea67a991de4de563ae8e3ad0b14aef5d8998efa8aecbad1eb24cd0f2e277c7c6ba6e55c2c42c55bbd7649d0b6b8ef31e1ea3d4425d0f12ebba989b2ae1639a6877a1e2c3531cbb487a8ea71074d90f3beb65a68ebb968b746c8d8b78f8ef4bd4ed707f40cb7769532ae3f2b0dba98db3da5f0f23e53d1c558f66198f978afdf44928677d843a156ef3ec77c3c87c6ea2bb25647842977518d92b2ee6e2dc77a56d755c2e7a89)
(br 54
(br 158
(k 8 14 0x2128f7925eb5d455921e99933b9a83612c6568abdf702277123032ba888923c9dacc5476a6e132ed172db2de4bade563b4e78dd5424972bec9462875248ca5048fd46fa55496a66ed1124913265256768752b63e92df58e31465a2f6f1da4cb1d1e4ec5f65f5125f892ab418d89f29c4f932ed13ee718ac35ce14768d330c6ba3efa224ca22439adec24e8d730d732109f3a89f28865a361058e75186ad15a9d348b71275f0aabac5d4227ce22c2ba874be85dac9c53399196638b3709ce32c995b84cb0c4ba2ab70d24eb871a614e738442d32b71e8c76145bc555b49)
(br 170
(k 7 13 0x791c436e2b7f1b6af103a3e54769478a8ed40c9fc54c7832a214ec78acec938c32de2b172d234d15545da35e169922a4aea245507257519f95b2e430e36638755cc5551a18c52250ba0e14638e79b8db22a34e172ba88b70e2ed2be85a7487b166231c9d2e4d592dc40c5da32cc3508cb30cf24549b9aa791aa4e9a473ae4720f2ed2a8ed3bc6aacca3a2ac7a88b762d247394323751314892761721)
(k 8 14 0x2b291d0c83cec6395a6bcfc15ca73c87b5091269c7a4ff522e55bad13e6389fb6cf227d324aca3b1d1371382074b7167513a8c31a4e72dd5a22e7915a99b889b24c4f91e792643aae43c8755c8742de57513170a0ea4c87524cd227d72391421d3171b4903ae36c252c712640e885389337d16e4ce36e2076933121e5393a1a62658e47973852a6a7dd5da634a1aa7858a83a9a49596e896282eeb58509f4e9c44f986a11ae3aa24999858a93a99b4883dd44eccca70d2a3b16821da4e8b7448858d35abab3b99accb43aaea4fefa1345d18d6a8c75b9d4c5276921e45d2fa99b48a118f1518e893146aa76b20c744a643c93a18d12d51264c9742258e4cd7226489c6937ba9d6a325)))
(br 164
(br 158
(k 8 14 0x2745bb5c7396ec71b65bb2c4f98ec50d2659a6454736390b6b881b1cd370a646da0636d961a487b9d8ea118e4f89f5b9e4b98bb778d78d8db35d563bcc7768db73ae44b8415590a529654e84114bd08e142f4b652568f86562dd43298b854c8bb23c25db6cb0695bb1d421768727c6dbb46baace75c8f44f8bb048b74e94a18a9715385c0c4e93f62dbd154c8859740751b6d9ce75274a55c86927436cea1d508bb2fab73ce34778bb1764e92f2b21e9fccc69c7c9d96587a971b2a663c85b611e8daecc52fa51cca1a53a0918e5f874a990b4aefb2170937216a3a2a7f23ea3a4c3bcba708d252aec146fac561a448582e8d2bb619ce1d56e1a4ab17679264619145657642a9609ca92b54521216651439909161ae70a42e2aad)
(br 166
(k 7 10 0x30d532ca1c9a53ab1c93976044995f841245969d34a3a839768bb49ccb4ecdc6998627e755d92e615a51b77593ae44897636d7232cc73a8489345b9d6f20e4b90651c9e5da1771f14f8fe96ca312f2b0afa9b985cc885a74999338fd974a08279b4914638692fa79768e15553b21)
(br 170
(k 8 14 0x3844118ec507f6aab462a14a507563865974691684db16fa9906a9d5762acd5859a58a90b62a4436d0b6a89bd456e355da792161345d3552227ca53c9153550ab918a104e105ac54e94a0bfa8a2a31d8a76a64ba10463b148aa6427a564d8d531d67289bd31bb920ae4a8a84ea54435e161b7515d9d43aa742e8c73a875a8c543ab15220e4d2d9515022c534ab287bd692bcad450a0905abe90b23c39b14ea4288d8e736eb6a3aec6a9564ec2c4e986c50492e8eb154889d09b5db0c2666e2658e1451e36d3aed256275378588b8a937a3adcf210b9591f5328ec715a3b6573746c9d508744f8494294a17e414e89d13a2e8eac54c88f2754218a739d485976855c89d13a499aa3bd6f0b1aa8da6e36e4ebb07236ea228caaed3c914858b9a393742c4bd1ea22ed474e98b21)
(br 146
(k 7 12 0x1f4b7294d2b542fc829d17627daa3bcc5478739d58e18ed54ea4436d3aa10824558e1951e594754ea6431cea29cba559276a8bf619272ccc773ae439cea42d222cc9f136753c9033bc26a651e30cd522a9914e5d9e58e24d710bb5f4ec36cba9929572311ae39c9d2ae0630dde58d8e2dcc7274f242cef2753235c4eb6c8b262a39869f13273b1d721d07a5d57d488c76848fad3a55d44ddf4eb21)
(k 9 16 0x134d202441328ba99284048cab91c2074b93287325ca12e84edbc43aecf38d12e428c72e8a5a65721761d114f371132114f227c858f299132412855a48d3b0f24fda47393e694623548b6113f5912bb0d44ea35422a74851a56a8d52de6e2c737b09e439d8e27e6e51e36b0a66e21744dd612e971584eba51b677d44c50351aa5d1aa75d290b354e7a898a090d52aca2136479fca713eb0aecba35c4d93edb13685aac6ab9cea1d4886513e450d76a8c75b9cfa5314544822dc91a7c93188d530e3627cd74792b23ebb2b6a67908230c09568b762a641e8fa3549f2a649daa411ae63944eab903aa12767384db6c123547f1ce750ea3f8274a13e511760b68b3f9746389b6d9ce750e98a91c28a3917a1947698c75bccc3490b1dedb2dcea42c6b9e4d6a66e20fe77b6c3fb0d0b48cacb996e42e6639e3e1cf1b584b791cfc654e7488c7274792e4992bea1a474b31b285d1564989f3c832b5479289371ce2ea44d2594b94c850daa912165b9ce69264eba51361fcfa1aa9f3c9325c8e4264bac50751c8d527eb926415ad54589224ece36cea912874a1758a091b613e5d1b6753c85dac25d13e75488771b15)))))
(br 144
(br 166
(k 8 14 0x9b2ec6b976cb27a8fb4c9e976c3127a18c32446da5ca127a9f5d8a1266978f8912ec3aa844da252627d4ec71ae24dde27ac33b93e266b726644b0d8e5fd4f56c5d9af3d49485d56a64f5333b6c28f2c2b894a42ca59e84f8f649b6ceab911f488bb176911a4ea106711b6b92fab0a467a39d070ea5d9c46dae6a235c779868b1ce659ae771cedb16e738e776b1d12ab0e22e4713a9695c4b0e549ed544dc958e24ca55f8ed176879a5969d)
(br 170
(k 7 13 0x91cdcbbb06b5d0c8d9866ce46356bf3f20e89d043a93ec524ea58c39fa6e276821d58b5b10f3bc95912d7a185f99662dc5531df5f9f8ef57c73aae830b1a66396618ee116663de481a7489c09033190339d2e35cef858d342d4e1d58b471ce528754e937be8da90b1e7725befb5321642c89e8b2b47c092b27f5fa890722eafb6c57d76e715f5dadec26d49d2e4858d38117385217752368bdf6833d)
(k 9 13 0x5bc1d5aab7dc499d7c329aa5a4d513367f6a6a91f5cdc4eba52de5c5aa21d712ee74a393354cea52dd4a1a9e50d4f768edad8a1b1c61bbd1741ca1b9e8e2ad5f30a6d495a27855d52243c6ba57c544942ed0ea62848b1477dd78b5bb08629c48913b6925775a0cb46975a21795a38abe56be54cd72bf852ae42e8f953290b0c6db2ac4f9ce35d5675295721ce754953a55d5b18f952df85a096319fafe5432a4a7472a2ad3b5076b8912e9d89ddbe8385a8828ed4afe659518e31d1231d4234d371c2a8b1f6a314ca45d771a74710363d7f322bedb39d727513e2e57e4ad176191765a96ea08abb29c1c8b722a245f9c29d1864e85d9451235c5d50ea4b1aa657c4bd458e27cb7698b742c85d05ae751562dcf231d4244ab4638b954cafa7db635d0b5595358d8691be8beb135f45ca9a2eab1df3b183a990f9d8bb39c77ade8fb516e76876a24a1d48afb6c738d2b73a90318ac321eafb6d239516e54d477694a55c73d1f2a2beed2bebbbedd6c33d)))
(br 184
(k 9 15 0x4fd0b1deb989f5fa574b23e42e7e5866f532be6398b4f1ce77a7645cc7a38b3316af952161d68eab93f17475122eda9e348fa9e9b93bca8ef16f3f25795ce88fa0f3fc2d4446f3a35495e146d8c39fe762a54c4febfa51224f874b7aa69f99350cbe50d3f459874fece5bbb6636516f6a8c744af254c63ced478a88f3bc2e8e1136e73ab1cb90fb63897599b6d5a89731224cc545b9a56a9d44796ec59883ba5c8fa7c4bacc9fc0ca99de8f1226a9154c8f235512c70bb1285d1c98ab9b2c943be9631e7e9d8699ae3f1c37718aa79b90b20e85b543d966c71dab915663c8c73a571ba88b728e73b1c9ba7e8f1515db54b9929473544fe176513e7396f1517234d0b4891b3c8c70bab95f4d538bb485a1ec598d545d93381a9640c9f972bb9294b186ef156db2762449f5d8c2d0d2ec78f84bbb51f8b87542ca7ac265f6aaabb4dab4b6598d3463985274b33c861cad3230c4db1d1227c30d3e7913e991064f9a4ada964dce7abe56624ac3cbb413f0376cc6ca31c9d4fd3b13e27d322dd46314894ecdc9ba165c89f30d8e27461b1e4639e375116e6184d9c4819e5da1d49fbb5652761640d8b31aa93326eb331c6b84f9ccbb6393b2eddf1f26632e3f17296696ca32cea4ecc69a45)
(br 166
(k 6 8 0x11f2ec96b4c8fb0c8fb2c1272d768a199844a64938fb1c41d13768c78fa161c4b75da3c8b8bb41e4eb9)
(k 8 12 0x2372b20f3b0db8d91b49c996384cb6d73430c727e7654c51884b49f675a192b36cd79f8afcfc50bb6ca31c87d7c89c8c95a4f3b0ef9d93fb2d0eab511761b7512be9dbb495c2c4cb16ab412aeb196343e5e43cd78f941998e12cc9dd4495e246dd06365bc8bc6d1e18a4f9514fe2a41d772b22a264e65dc7cb797624ca127c993a95b2f132154ad5b98733638519424c8c735dda45d872b13e6189373cbc6dccd733d16e554e23c9121acad1e53e1fd335081fb15321d479498c32ec4cb149327a27dda27ca18aa66c7a994f177a7664aaa836f20f6127aa0d4d1f2d))))))))
(br 87
(br 78
(br 74
(k 6 8 0x2dccb0228f8bb48875c7ca3cb4a892662d54e2d514d0e355639156598ae11335b93313e38c558e2dcab658fb4558a69)
(br 54
(k 6 10 0x81d1cb59b72b1f69f256cb1b67db3c51c65c7ccfae881cac81d248bcc62a27ccb33e5ad5196a399e27cdb1b6cb33e2b551f640e7a1149f9688daab14819221b6c74689f33cd236d3325)
(k 9 15 0x2d234aa859b1cd2224e2151c2850cf9ea628a9944acbb3487b1a52247ccf38b546599ea50d25b90f4c94a43dab2527a529aa11b0f92867a848ab846aa4a611e9474543cb543ca952510869568cf19e8acb46a8c78a90f67cac30cc46d99f25aa914658cf19667c94d22dccf388ca1946598e790ca8926233e4aa69a48b710db40daa528fb62825294f233d0a1dec5308cf2fc4fb2cc53286d8776a8d536c82790ca3ea646d97155482194c5709a467a848a8cf9298a61228cf03ad52947db144c94a32e4a8a98a651225b62a36e4a7d24a62984679aa1047ab895a8504d243b6065b85bbac8ac0daa3b46dc55250fe469553cb546a91a5c88d294c5348843bd0a43cfe2fd325c8f21119e3c9841fcc5235aa91a48990cf928cb8a98a691b67694a1121e6119e9298a33d4a910b7348b76a8b7528d5469c732355152dc41a3477b1443d1a3556e628846a8cb354fe2956e6284492a2a62a4433e4a3bccb1ab2b18a6a94e9e354ee5f9c6e25925e49d071b6e75d94e6785fb6e3e25c7120f5d19f615065a206d55353d5289f2dc67cb58a27ca733c8186132c7170b14709b6851965b91b67a96aa49c75a446d956679c45ba3473922a51aa5f996679a64b21)))
(br 66
(k 9 17 0x30c619b6bd1a6c50932b61e90a66bb10fa8947768999ea3a45cbd38487b3d8a1a4cf255155555a1c2bb22636cb324b3d4234c6199e5722e619ce3ed9e7319e539254b1b044bbd86225da678d73bc5dc957a568bb33d422fcc3528e12aa7db0ce722a8e8bd9eaaa5717a2f67aaa926361467099e712246b9debd2a22f67aa50f28aab444976a13991f09161a2a3be3a96b14ad32cdc69a0e4854934e061ae75aec4de06c34a8615e8791c54ad50459a4518fe712c869a488b1f677a24709aa719095120e125f6485dec54a9324b496a3a4af1e5e5250c89b908ef1fd259ba257a2447d137778e2895282e8e729642bb13ecf50aac17e9323487568a7224bb50876bbcb3528ef0ef4995652a4a895e88920655a26ef122d362a3c47e7a1ed8a0fed7126eb6a8874544763e8aa4c9ea9c24cbabb6d917136bd13d6d9748ba4e99678a8aec59cf5ceb9)
(br 72
(br 74
(k 6 9 0xfecb20e52b0c41d86a718653c7c768ba1fd5b1507f56a241c49ba3663618db4f8db4382e9c4389066355aec46d073ed864dcc74f90ec5)
(k 8 12 0x1644d9b5da54467877965db65329514f64a33c6d0fe389f46da362ab90ab908da30c639726d8aa8440c81916616a8e73bc1fe065c77a5d1ce67d3c898aab476a625653d1ab855c4b240d3d908ef4569240c27e062122a3545ae102daabb423d8640d076a90f7694440daa554878d903479a4da34c36bb4cf3e84fc0c524ef819f6e113d36bb41c606454ca277038db0d1ac518a448a6995da61447957a516677a2f750d37688b3bd123558a3d2c881b1440e6f3da48ed29a19f8daa88f9e8947793d5d89f4b95593dd6423547790f9e88b44c6c65a3ebaa5))
(br 60
(k 8 12 0x11a67c6c2e9cc46a3c679869b8e647a84679b6b91123e86d2dd720e69321ea707abb12622576455ec9451d265957227d5a6504a525da5255109f3f9b48d8a83f98481a4b515e90322e8f9fc69b3cbb56b546598649a3e2a2632564fd7c75ced7625abb23e0a6935d9845d87b512668fa2453cb2ed5e8c315d61bb4890ef49d86a7061318d2bb568bb186ed50a545d9f6659a629ccf242ed19f55474879df3d8d867d5439aaa8e8bb92a245d69aed2062ed03ba8efa4877dd57b3d9b85d84b512428ebb5aaa5)
(k 9 17 0x15d315252f46a97a524aa9c25d4b2711a58a8d11e4688f228ef328cf1641748d12876a36ea27c651f65b211f63bc8fa0759928cf9e9033be5abd62a2446a844f55d18a4f24a9f0735599e2ee062adf675af48d8678964233d7a33eba8b448b327c55692c519f3d3482cbbc6a8259ba7c67aa6b338a942e99623ad529c77b14d21aa1aa11a8aeca8a3a30e5ac53891f3b42acee510e63ed7a65a948ea5ac544a54c69752dce25d4b22eae1a48ef0b7778ee45c85124ad070ff1f24ce11768e9a44ad033eeaa5552d454e222b55349752ab150a32d44b152a4c88fd344958a8d1063bd2e4d8bb5345dcb4bac752a51d1d92a2495a3a47e4a995e9031945d8a731cbb1131fae87a2de5a950c34a85d5744696461a553211a5ba551315568cf23431c8b15186658c3286ab5da55426115a6791a13e4983f99e5d19f1d4c8992dd12ad16b448c630e7e73865d2445912c79b8cf15c44b1e361fce645d1ea129e4f94e3ed9eb98a8691da4aefab0a844c99eb9356aa11e53a2440e6e46a648a8e76790353ae45b8c744d9e31c8f448cf53a864a1844f92b4f5256196e7120e819f6691f49bae240eaa40cefa38d31947354cc72071b958d332e1e896295118669081d54d213ec33893744b145445b4c8d21ccc744ab476a852a6d)))))
(br 93
(br 78
(br 74
(k 7 13 0x9b57491a9f552672d0e24d8b796bec8396e27eaa41e5aeb13e26f211d72b5b95f32b2173b2c1ddf62ae0e1f6b738873aac8aa4dde938ab39d2228ea8addd641cef39c3ca4d36204b749d0ec710e0ef2dadc8aa66ab34b145b897778b714f6111f4f2990f25eef29e8ac7c97c4cee2448f2769f43ca4a2b2f12243c9c4fc8d1f8388587a2dee248d744889387d544f923151462ce1e4fcb6562451553512db)
(br 164
(k 9 17 0x16f3318395a363be3f3d0ef768db9ea149390bb290b1368596e87216cf1d6a3cec95a4ee1166819d671485e564269136209653e804a1c8fa04aa2c8db40cd29118e8592f9396e42e7679aeb54679c232b212ccd28aa692e443822695027907767a46ba19fa5a68cf2fc3859f9516e70d967aa51438593f17f37918cf26c81dcc6a94abf24707939474dc6dc9e3636c67bbc6ac9cb9adc63a6e6233c355596797e46db6631025f90b6d924b293e9724ecb95d547388729c67a3e9751ca1b9e1636c48b3dde4bc97a46e74d8e742c5fa9edb2565ce1e739decf938db4cc36cfa538cf0a6c74da04909aa23db6639e4349a540a856f251de508b71646dbb4778876d9d4f242c151aa31ccf36c12754882cd9f0b15667bbc83a17271ce9b0eb639076dadd024ccdb3ac6a9b69116e4fd334da4ec734c54438d52952236d0f1b65bc947796f3d454d2c5)
(br 64
(k 9 15 0x4ed4716f6117185a8eadd542dd61ae947aad0442ca1b6eba26cdbaacc4738e2116e77090f22e4e4cd6e3acfb4dcb46d903a084dccc75cac73c0cdb968ef104c5a06571ce81a0c73c1ca0a62db25a9ea6241cdb95d746566371aa9542b37f2da81e65219690326cab286a5a9a2466371aa92b51c6dcf48fd346d933a6dc6ca750e1ae8bf96820b3c44d9e571de87d7d070d2dbaa8db3bce10ef96e646dd7571b2a145e4b0d0467cc6ba51d3719f4119f31aa89f9decf242bfa68e71de55b3c67afe7aa52bea7ab69b95b5a73a1df651f79b2bf7f257c1576c240cefb693f18f8920f6920f5927636e575d0db95dc6aa2670325699adc95b3c3ad3344b6c39936bf9e9033bc639df4f19e7319e3bee2aed9477a7e63151034da4e4cc4d8c75f15b4d9d44fa1dce5541ce4253e56ef15d95c9d9e27ce72430b558ef13e484c7db95c67d7c95ccd6e2a65517e2a88a2fd0a691ce5b95b54e4e7316e70471be9563bd2ba99f453e4e5ba1db725)
(br 184
(k 8 13 0x15553422d6f311b6af94b2514a3546dc56621cc7d112598b459aba988b7b29a45ba941a69e2dcb93b8ef5665675929030aaed19e92a2a6916e98a9414c221a453389d6aa17236e9e569d69a590d21d47797e639e46a85bb1e2a19f2baaa26a20ea209e427daa89266209a64a4cd0318f25a6914a3a7652ada1ab4351c678732069126eaf9e5aa4aceb519286943e9a42d232a287a8e36cc585cfc36e7e3be8ea5cac779ce62cdeab21)
(br 174
(k 8 14 0x39233d95168cf769a43882d0e5c21b743112eb28675954d3150d255a1448c9443d1521f31494d240c439b6550f66d9a5221a49f4acad8d2db0de45c0d1211e3d13e55d544f9569138b546790f40ebe2ba0ea510327d1240c6dc3c3d3c87938410a265a5449b2de82b28891e45b9432d112afcf62a50d1b0e16a8cfa08cf9e8898acac36d5f34893508413c8cf27d132daa82108710a24879a64a13e89166791a54a4528231c439165848221d5a3e9a4739031a95a36cfa791363e87ac691fbc92b5073a51eaa711163c951388e73e87126cd2916a88b2361a6c39519ea0d554a5f49d8b33490b488db38b54b7916a592c848f8e293a165b845c84879544859f254544fa14d221c9125b5512643c548576877b3c33dde83844428fa41a0e710ef67a454a59)
(k 8 14 0x89d49ea4aa69251df6508762cf54d209a45956d1573d534d21f45b93e532ca349dd3d3a8ef4f54a7124a628cf4f54a9125689933b0a820d255cf54a4cc22cf58a114bea146d8932cd9e692064594726ce251d5b3c8ab40d2251ccf34b544f89b6789eb3c9e9b61c88b36ce3c934893354db818fb256dbad8a1559d47099e1a4ab40ce233cab48a96aa04fa1cf238d4448d547396e53d8e679d4108cf448ef388e748a9454efa32cbeb3e9a33cdbaa9a64b21))))))
(br 72
(br 82
(k 7 12 0x3ac53bbc38b9c448fb4a92b458892fe06d5292928ef18b49292a6964316aa33e7a92c84952b877dc49ec84aaa7b49254e7371ce678cf3871ab28cf53477c75da1de83d8459987379e8e733cea8117e30d21318c32fcb21df3d40889818894a8a71070745aac4ad310e726d26ba3bd2b19e85c86aa61477a43555263a3bcbf1deb340e7b1b)
(k 9 16 0x2ad031da157552aa4a5d15d1b68ed262a7d06d99f3d1b715408ef29c9b2ea14a992db6a9a23b534acd51b696a9b6519f25cc99b53525b896139d2510e67cf5555370a28ca72aad5136cf12640d074f9434b536e71ce6788583aae4224643a9c9f2cc83a16ab11583b544f936cf29a2069b9292726eaae7a49d418f151f4679b6496a27513e6d9c2852eaaa8619762a27d0a1da493d3b4ab09f1bb3ce729a1de370d2611bd9e27d56545cf5529a9e86a3e8c719ee73ac946795633c633a8c327cba8590a8483876c1ea217cc6224e78582d98c319fcc710ba1a4f2153890a3f0b2763ac9d4639c576a2712a27f1b681c9d3e27c39c7a2b69f969d44ad3e894d87512b76a16ab0a20e6612e94d34b0c8a8ea9f50a540c5494c497a7721aea3a2065a0635d0d259524a891251e42d5aa8be9853d3b440966694290326c6a8ef2cbb4778c71df61a48d52c9742f9079d9a4c99de40e76206d545a062a4b4176a23be76c30c31a5de35e16ab21673a1d2aad1aa708a8a4a9f3a89f36c98bb526618518b4b88fa5113e692c89694440ca2851f436cc726eed25a69b553e438ef41d26759087331c8da4c873544f89f9ea2a1deaadb034935de4f63ec3a487b103289311db2d3a8d29f20e8713b4fb0d2ac5))
(br 66
(br 80
(br 74
(k 4 5 0x25d5f4ec1ddae30cba3b502ab)
(k 8 11 0x3bc77ae43793e8f11b22d7467956174a5a88ab23dc21deb905767c6c61a3c8a22cc327c3a91edb0ed242e47312d5cb3c31aac9f3a8d727b1b0e68f23a3be3627d1f751ce67d54a223cab18667d5467aab252e84fb3d4b2114faaa0e2955a39ccf1aee1b28db4952d1b7b529233e5a36ccf92d94ea35c95a42cf2be35e8669b6e7a4b467cac70c0cb327e2a4f52d20e878cfc386c708d44b5de6bd4c99a7aa1937526ea8a949b2db5da81))
(k 9 16 0x6927c4f94f850d2928ef0d3252cdc4aa9071f69f389132108b55847a7cd34912d5194e4d8291aabc9998e82e9dc70ed64a7509b9289b8eb6a612a6a0a5a1652dc2bb4a99438d89b1ae4dd3c4d9ceea29c9b92cf502384309f4832ba9e95d4f51dba92792a9c4b9deb30fa1dd1e9f3c91d1d647b5d07061bbd5616d0f47a7c5d63a3565a46c7f9e8ef92a9ca99d61751e33e369b44af48f8811a5da1a47913671b28b329cc24ec510d7ae9875b6aa71a889f23f2b13e55c0d123bc4d9846bbb45393e769e43989f8ea257a43c2890e349c425e0e8962a543192636cb30a843a8c43a6c8a0b2931b72b11e51cf46d9470726c4388e0deb3499360de8b55904298ef559464d9c4ea36c2ca4c970b2a71ce9b2e91d1142295443aba4d29292a5a4ad2d4976a752fa9289b3ac85a8cea216a326d9428db6678db2872128c6dccceb55cf42acfe36d4675c5502b919e598ef2aa30e7a312c8cf3b47519f5117a1d0d539ea22ce7a768442c97e3e944e13c855cf49e921768449e95651348a8b545ecdc538ee45a0629d7aab242818ef5ec6d122fc4dd7e590ab619dc3b8c7031129f1daa98d339d729b8ef8dacce24851d4945fa3b6530e33e4a8e9d4a48ef506ca8ebb45f95642c9b678a75e8b369cf502a51024be9250c2f4c2d09db49167415663a2ccbd50443d7a70d4440c86ba2c2d09122f6f35b10333968859e455a24691563bc9b398bd116efa7a067a2055123689474598bd448bd3c9722e489088cf26e7319f4f40cf54a1e45eb2b5d1032d10255c752a52461d024d0ab4091d709841a59e1c321da9d455a24679c35119e33e433daa8591666916645a062aad))
(br 60
(br 74
(k 7 12 0x1795541d6aa35c7a27c4fceebb5109faa897d7d3baed244aeeb1d02fa6cea26e76576bf2d0731f6ba1cd2765461aa630e6f75a689f0e65913e7596877146539847512e898eaf47390207b51475aa17b4d4766e3be36a50731a4c25351d768c38a8531a43494b2b3aa8476a2a4b5153a8aed444db54534f65ebb439a94619a45ea2a750883998c2a9a46a9d4c2574778eb2d45502ad)
(br 86
(k 6 10 0x5445e89754642206eda4d744ba42186bb2d0b24852d04ab73a8a8d24a8c85ab5524246c73a891233c75226aa2e481a6a3a46c5c9a540a923d116251218dd767aa51023a8bf21e064588723d6715)
(k 8 13 0x2aa27e4a5d10b2988f21d4e106db519614f52b1ce93c1d3e18e49b3ced1aae74d9d44953e7d19ea4849484819285b3ae2a3e81eb1d1b11e4d88f22d249ea4a5553d5a483d870a36d55495151b673dd455a4a0476881678c75b88f4f84193623cd2cf2deaa31ce792c84eaa12c242ea68e87b15c6bc754214c39a9c9f449490fba8a935d1464fcb5aa28c50b1c1f5128f27b371421f4a8a851e9b9145193ed512d9e9752054238487449d64abd16e24ca3779ce116c3094818ef67cf4459d46797eed5c8cf19e3bce7a98c321f5d21e83dd4979de55b0cf46599e5847a2f4aa7540895a92ed08b9090376d4422a06896a8ef19f552a6a492baaa3aed0a6839d490a24769861ed4b408c325775a4865dd57b3d9b8ef2256516690d549089ba4c746797e284fe1debd878fb998cf51cf636a5)))
(br 48
(k 9 15 0x4848f26c53846e7b0b1ae77d4c4dd0442d3641c7429e5ad53a89b136baa5a7512e42d2d3acf64a2dca31569726c3bd466a92d92a04fa25ca712ec503d55873539372544af46352657503479164bd034ac5ed051d1032d2562ad55122dae10d208f67cb642a4d54eaad0baa488f24c7d26c419cc4d8ef39af41cc9b9ed24638b71decf39e425f6935518e6dd94ea07155974126c71568f908cf229d463a6e8e8572aceabd92a8496b2a1df755752d26f1dbc859dd5da1fd0b146b76a89dd752d568a72430b2aa4badc63b1431a7620cc32a9214ce5aad348871f483d450b10e972cc968e66190ec538855d451d4b4aaa5ac52a22ae9a2db758e89b2ae5abd1565b8d74983d4081d2e95d34ab51246c348c6c30ee35e6e1a51eb70ee2e8775191e092ef318e223a7d25e750ee695b9a557616ab0c7299554b4ee2acef83a4d4295)
(br 42
(k 9 15 0x1f44d08796883a0c970eeab12e3ad0ea710e06cb754ceb0e9493ea6eea75146558a323c67a6cea36cef22ca71ce41c836da8cfab9206a494909f1511e4ba92c718f0334ab407f5fa4c5fa5c9b0e73bc0ce23ac7d9de8b1ab033488ea1c8b107791ce22cefaa8efa6a3aed09b778a70e68da6d7a39e073d1362c90722e5628dde819d502a5206778591dea325c63a6ee25545bdc420d74ef063aeaaa0c62b0322d5a5753746c3fa4a810816788177a2c5f9ce29cf70352a24458831fc933a861d563640d25478755c834916ba11e1da493d0db9ec94818ef7092640d5626dce31d9f1522a7d1c267925739551cf2577893818acc7496a9355266ad8736393d5c957256d9d477a95024f423a971d25a9ea6f410e64745ba1e67cf502a55ea841ea5a8e853dd5da52861bb42da771518e53936c5294d21a4970a2a315177a94e21a430cd2ad23a95a95122575512b475569dc554295)
(br 74
(k 7 14 0x5d4c2d744eebad55945e9aa1fc63aebb45345b5e9556a89f136bd2947a7545427751486aa8e9472ca0e75b512f31d1e84a3b40e47b51ae8cb0947552861d551d4558a71242aaa3a3a8ed529754558a6904869ba92575510795c755d7687112885aad5f4ee2aa11ad6a98a1287a2f4959413bd7a52dd63a0e654d37baaf69a3553b0ab2047a31cb2bdaea2a89)
(k 9 16 0x38d74a6aca751464fc5410c943a84f914559872144b144484a22c451699b8e122a062a293153ea8412ed512e35541bf8b6d352515f85a3b3dcc89ba580a64a9b2ac7a75409752a35d1564d89f29e3a1cc9727cab2169b9e9aa7527a4db1455862aac9b1e89b206c518f5113626cf6ea1ccab35445aec9512bd0e2535553b502242812f51220c9f236891362ad12751f4769a49eac234ea64ed254c48dcf5de5553d8193d4749ed8c5597c33e7a1d2aa3ae9656810e24394d3e8ef448891c267cf5025927a6949a32c67ae4ea3e84d1d4c534d243b475cf502535250ea77cf512bdba92b2fcaade443d94358a641d06ed0ed33cabd28bf32c3a584ab70cf42c975409f4738e133d027508b0e93d1d6422293d33d02691de16c73a2d564dc39a6eb08b755e942da0633875022fe36891e86920c165562ad4d4f57a8907f27b21114d23e830d568dc84bd44a2c4a38473c6c73bb4558cfb090b8dcf49e8b31371a2feaa712a27d1daa98cf9e9a4418e7a98ef41d0322d56545aa39c878da26baa5))))))))
(br 81
(br 117
(k 6 9 0x2f44dadc51e7ebf16e354c3a3a9c959ae2de0f1507f8796e5f8d78a842af4ad5393b3d23627d86658bd2ad7e30cbd2be6ab5c4faad731f)
(k 9 16 0x26490a74bd2b461a9a951da358c58f8ef4993b5390744d9e18a991e58d11a4add44acb41d58a24d724a9545c95a6dc09cc539da33daa2e4ca44d2b9289d4a8ed2b46523ed523f2514e9530895354e75d28e8fa6646cc535483a8f55768db6b8c329cc551d3347d2b270a13b4ea6a88d2258a29cbd4aa5c4e84e95b2317f1b7393d50c2355661cadde1d49d13371142ab136957d8b909d95aac5cb0cfb83c541650a13e971df4b1b64fc9d2248490aad122ac55a14914c8992044294e93b6cd50feb71deab5c84b966752ba4bc94599df151de85508ed3ed1d4b455a141d59e7692b85d547dc555a16ecf25c33e428b23e5853790a7c33c919390ab32365592761bbd4ad318e5c8a739c9f98f070c561bbc4c956bf488e7156bf418c72fc63c553d4f87541c738c57784cb9c62b0cab5f93383a4442d159290b9193731e629fb89370c54fc1c558c51724f14a9be1d864dd96bf15f358ed49a66c79584adde49e7e4fb0c93b1c5550a11ac38a8c352afd5a39c62a4e244ad22b3754dde3bd2754e7e4b424a5aef49d3ec318a538e12acbd3569e26d3b478ab596be3b53ec7a38ad354891aa2e6669317261a9daf03))
(br 117
(br 78
(k 7 13 0x10b093979475262f1528e95ccc2ba36ce116e7590d55259e895b545ba55259984aaae3e15ad536c9dae2aaaac3aaaa1de9799c31aaa75a392f4cd235692b4fade2ac709327d6627c9591597cf5335bb2c878a4cae2a27e4a27eaa554488efa3c2d5651c97c54b793f2516695a956ebf)
(k 9 16 0x1864aab4495729f13ea109f61a946197a5faac27cb3488d7458d52dd2e0b36b93eb913e1aab31deab4baf46997ab73a8b311b59972618b95f96e9718655a445f96e8b3fc2c7782aac725d6e55a846388134c4f92a9722d6ead13e42d5623c8b5bae4ea1221b53225c914fae44f91621daa31d561a4815bab44bc95a66c725d6ea13fc544b97e27d4a0976ad753d568ad1164bb0c5f52ebd2fd56063cdac725d6ea10fe0dac72448b6197e45cef2f21958c875bab62a1aeab102bf17a4bade168912b25cb32ad4225d551ae912157234d5a102b312e55ae4c3116b78585b9fc8f20e5bcbc4b98e23d6f5f12e2f58f4f99850b1ca518eab0f25291530d2222d0ab98fa4c8b8a11b62a309172cce645cdb428db2b48ba94f22f4a11424a93f23cfe35495399545e8ef398d52f4a13f984284bd17a2fbc955496c634c92a2a8d26cb6599b4384ea3864a51d2a79639550c72ac85a3d1b6196665a848a90b428d75592511e85618db6aae470a163850a5452a6aab44f5de34d6646d7e65a95220851d46e4949a811033a90a890c73a9e49925a9512aad0bd85885619176aae4859b6a115a55a952e0ea4967e810859ea2442aa6791155b8815fab4aa90a555560eb7521f255e8929cd155b93b4cdaab917aa118e5ba5443d7a65a9516a7))
(br 105
(br 82
(k 8 14 0x1661eb3242ef27c76a3a29d0b9e9554741a3b441b3c7a8118620d663553e1ccbf16e4f40d027f172818b21a555a493d30d0219e44c84678b734d245916661a047a524a10eab92244a8b06222c3d9084d1c4b22fccf40a5c3f82cc84279fc5ca5dde29ccf1365cc3c958e68e8ea7f19e3aa5d024f45b9d45b9da6916e61a04a1186568a9c856e89459545f88930dde172cf1aa9ba2eb74588fb54568bfa4cdd3e0febf32c4849f678cb53cf442d6e75408879d4a8a6e0c67acf11b9ea9d6679090a6ec32a61c51e629375f965de1353d27a77afccb4088fa3c47b14cb458731948f1de47a3e8bb0c18b039bafd3e45c9db3c89a2f4b11e5590b29e36a9d750308f46d9f2759a4495853a447f778a78b8ef40c3fc5d724f49f23676bbd035f889cac8da2f3d0ef338ef8b94943bb467a1f0b13d87a9d6685)
(br 86
(k 8 14 0x44d493c91f50d31504c23b487ceef247d12206912be7920689a8d74acc74a399999cb481877de45358e8967961768e19e94985921544a7292ed12759c2daa2e2cf0aaed10b3686d3cadc1b59e21e6d85acc678b7368f2b93ad54779035f8cf5c848c6cab598ef52470a9c95c2eaa85166779162048919e791ae8b10285b482c9d4890b2408cfa49858e234a111222c75408cf2de926116e6783a2dcd5408b279166853f8cc9025d47463b5463a564dd66cf2569b88b8badcda22cbcb1c9bcac85ace6715)
(br 80
(k 7 11 0xc72e4a9a7b992069392f210ed5bd245b97233caa3b4f2810971e6936527a8590b908cf256b72e69241c6196f0b0ea9eb3cab551de27d8e31c975b8859b4b75c82dcaa8111749558cf1c2308cf3c9d427cda8d59c546396e1cd661d53d5c8b9228c70dab9a48c726eb71deab90c949ba3623d5636c3a87f8bb3c42d02ab5c840a7cdb0995c92d40b3c77aad6685)
(k 8 15 0x77a9c4f94eb3107ab859494fe99aac2c81a53e59559c43f89f2c89f3686d12eab38a348d8619cc9a40cc645cdb486aa36d1e1cc8f09a4694934afd3e236cf28e47aa69f13edb59a4424b710c79593f2155a24c28730e6aba49254f43fe142daa64766f7115639d250a0c63986dd263647a9c33cb252cdba4acd229909110a92c7448d5462a4a36ca3c5d0ac30852e885408a4c750b5052f3ab3c6d9668bb54399158badd4e18e45c546794f251027529219f653290333e4a33cea911228b8a71fc8b0ceb321f1767843cad5543db6854c86326421532cf35485add2e5448ba1f3d2924f6da20506750f646932c508d1b8d54f6aa1d4f2a71223c8cf42a4c1fe5633d061e63a2aadb3ac5536165211167d08b3a92b469544750b3f95547447926ae4ae668512bb288524d259e9033aa4556b9))))
(br 78
(br 146
(k 5 7 0x36c4faac819f63ed9e9124e5b9153a8fb39d32b91aa5c46794f49484ea2acb729d029b)
(br 74
(k 6 9 0xdb1156d9a465a1c7da6c348ed4dab43087148955628978f8e712f2d998e10e2ed12234d9477936758aaac8198a998ef8aacc8189b6d93ea7)
(k 8 13 0x1511374928226c79a499e29e8e33ea243c872463f5d1da4ae6640e8f2d282a485929e5a165492fc48acc2c922b8a92b93286927a53a0495a0647e9b49267713ad944090720e98956ba40d4db888124e2e65675206d5a48832cce73bc9da9e8e48d132e25be4275246898e1a89559e40c34a363865698d74818b74499670c846da06759ed5425ee251ccf908db3eca3c0e92185990ab70c8427dc3499e86935493b326d4865ac52668196535a6d9b4a18ef988b79e8fba8d747093e36cef969033be62811b67d9653be7f49958ab26ca1a06ef2662adaa50d335bbec81936e7a38959a48d2b29926e938dbb49474ef1249eb23be62812767d99d54d91157892077d95a635d246257655a74a45d1bbcb3a40d072e4a1c8d26aa4fcef1f73716d7da062fddf311f640e56166919bd444ad362b52b27cd22acef48d26e315)))
(br 80
(k 7 13 0x175511b455a7aa72de81830dbc97678ab1fc6dc763e65d3d1068f538ab36ca7aa8cf29eca7521e1f75d2269721f27678931b623556898f90353c9451d4e41c93a9e3e950ba248a7be9722dc70de46796c67acc71c28acbef322dc61893599726d228b90da5ba34adae88d136cf26e59b9c3a91ab7a485b94e33ce7599b4618891d55655408b339c70a9d2b15)
(br 86
(k 8 13 0x524acc7495a9267a8e8f91f4aea35d13653cb42acaa23644984619e455a46ba354ab1167d9fc24595a6a3a898f830cab4d236819f75d1872d53a54a4891d2949c68ab49c9ec6c8bcc6ba26d510912e8c32acd255136899d59e40c91d447da07471873d53d540b2753495d2551207b4d8ea3ec9f3f94e6909b6794e991f63f89b3a94e8113e539274189945a24da25c8d16e9512a468734d8c345a044596d34903398fb2cd36992aa46aa2893094322c22d866791b790e7458739fd57371de7d956871de3facd2315)
(k 9 14 0x41c8187130acc399121ccc241c9b48aac9323a4bc7c3f8fb368e126d2230a9c5cd6e21c652c8b31cc6da9c8b89ab7a4870aaccc9648196f49083558e21ccd2491363b54e6d4690744c4dbec339153484b27c8e9a49259515474c2ab09926e061a5f6b3036c0c6134932a74a89f26c9ec5c4cb2c93c4c1b4974dbec154b225c8b0b73a9ce420927322d2aab0aa4fafd1250c8da067d8cb46cfb11b03b1a6e27c8d90a9c40dda3ed9eb348b14959f620436892894d8fb4c840a1ed523a6a91a26d12751f681c9487a8e1ccf29553892a343bcea29e4a8112a4ad1d4b8fe45883474c2895584d99c8b1fc8194e40c8e40e2e6d2648192a794faf41d5154d90f539254548aa069f25c3aa9cda25aaa9d47d94f250b3958fb4f91b8ec55323b49b1b6a7103aa90329e4a26cc336cb78a9b4455b640c75495154d9551a36ca195d4d9947694e4cd034d8edaa97540eca75494f227649c5459483c553e4553249d1553b6c8e89b27c7a1d4fe3152597b3c818b33294f0ba9b2a86d26e2a26c269b4eaed0aa9289b3ab9d22b9)))))))))))⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem bundle1 :
    ClosedState 0 238 (0x401000104000000000000000000000000000, 0x104c1049000000000000000000000000000) ∧
    ClosedState 0 238 (0x10000001000104000000000000000000000000000, 0x4104c1049000000000000000000000000000) ∧
    ClosedState 0 238 (0x1000104000000000000000000000000000, 0x100004104c1049000000000000000000000000000) :=
  ⟨(br 96
(br 94
(br 146
(k 7 12 0xd2b0b495a54d10211a7b896ea7450d46c29ea63915e6142d94558c2564d231d1b0d28f268d0e94fa47d1a29cda56d592e2ac8f47bd148f9b48a6856542a245d51a0eb36d6552273751a8ba94469333591525d95654d4e8142cf4a990b469753e89f29d12284aca24225d54d2a759da8a724885d4c5ba4c5996e972eaa32165baad0275)
(br 162
(k 8 12 0x126a311ea9282a11a45d92e49a0416e85d04695085ba17413e885d85026114e5057650616952667ba163dcbb102398c38d4a90a890d2564691464d3e9713231f42d1226c8150c28c2c12912e1161384c389323194a8f72a4499ee85964411ee6921e58543b39919d8e455885e26c26123ea3a168942d944b8975d82fa5d4e12e49a9c4ba8c9a20ca4a9cb25683b94e815488f362a49b1acac26950939216db4ad492b2c498fa4ec47ba93612868590fc4c850b3d)
(br 66
(k 8 11 0x1612774911e7ba6675161667428913ba4ab3012b2567325a47baac49dbc5d9ef5340cf41d6822a7419e89ea0692103492252b952a6ccac224f3925626d5741308859b761137b6e650d257c9448db51ca9cb4a9d660226cab26ea9e64558db47d845995645d2bb094fb78bb43ea6819edd4559868d88b45c42d33b7a3c5591f530939ec6f3210eab1ee99a3c52e7b1bb08f74fca3cee1a034a710f5994e35044a996443c6a144359e8353ad247b9531c8a73ad6453cb50365)
(k 8 15 0x10b53cc08b71fede29d2e66672484a793b1c3796e27d4f4ad173991f3ac4fb0ccb63cdc9e94141ea65c5219b8732242254d394f73229c5dab47d2349239d0745c9ec2ec28f10e47c8f3e89744875ade8636d2b3f91f46895ade16ab073113174854e54cc751830a9ca7acd2642cb72deb34b90750c7f2570b55a04638bb272a311ea73e9126d439a72891124b90b55a047a25ca30695ba84a9a248f9264ad76819689ea72c71b695dbc9ed4c8591b61bad94de88c8f48f9847ba24acc071a4cd1f4065a0e4512d260541c698445ea6486de5a5499bcb72a36c7bb1c90cdc29a56730623ac358e492811ee3dce763885ada39f6ac6d052d4088fd4ce63de1a6125a4ce9a54eb3010c614e37638eb1265723e579ce6e1844ba9c5da6d025361a89ba91b2c26123f392664fe9226eb29cb7a3d2877523e3991e54d1f40cb6ca95))))
(br 97
(br 146
(k 5 7 0x1654fa14498a742a048591f498c744a3425c9f8f844b1d4e5da1675)
(br 66
(k 7 12 0x11710299e1485dd48fa422ef0a752564368e29e6615e7f292a78f94547e176514224d3e458b313ea71b4a0d2453c84ea42c9f1771f0eb4de2e42e4242d66a74090b47d1b3d0572acba47c8a27cea8914e5589f2ccacd24ea70851468ab22e73acc9f40c548da16ed)
(k 9 14 0x13915a50973850a254eb39912631d17449644691f45e7247eb250e9b7120e47d8e31e5642c6b9cea78ba0493917af93e504bb53485d86df210b223f2d33439eea5d69aace65025b5735848fce6e2a4d9439dda14e812867a17d0d1ce7f11a8f4490718e9f90790cf450a4e49d230114e39d27330c783bb436d02bb3ad54ac95911742eb289244b270449d8495a7ea9e043ee76738db49d5454ec2614adc0cb48fa7e24ce78bd65022768927e8d2447da6e812a73927f59b885c8d7569d42cc8f1dcea41ce75699a8118e4092732cea9104918ca231cabac961b887724d028da4c54539da5092228512284b33695a0da812e240a248a18e8916e811b691122ad8ad142891753a1623c8bccd0bb28a7449374ae2a1774523639c045da1631f4231eca0e451809841858e8d8eb86a248389339c579b8af8d8e7152e8d745c838fb42e4225e2e8f0d7a99174566e730ee508a32b63e41d4e9989bc1e2ac720e1b542598e753c6cea5152d28e498c78f8cb859d445d4e29e3e5da16610975d89f8f91f85a24838a37386da8cee28d27154092b07539d262b4e744c7c1cc3ba3eab011af0b22e7dab23ee7212481a4c551a95)))
(br 118
(br 66
(k 7 12 0x17eab1075590f4d9428f1369721e43a7c49a36af12e2d7178588127ca993e8f87b4c27e16cb0ab8688d54848aad6618c97246bf256bb4f8b313e55afc48526bb32d02f71025588f11b54aac59a5a818b84f70aab10e55d167e50cb08bb9b9577528685d1642e7)
(k 8 15 0x1546d9727d2928d0db1e8a92aa5a8913e90a4465a5a21a9390d54a34c0ae2892444b9521351a811b6206762049ddc5cfa507baa426a051b7516e518e712687549b4ab5513e1a512236db3e86120e890e64d89b54a0421c93548a94090742d126d172448d34090739d527d1ee73ab48a26c8f1c47d2b46390e55a4424db665a24548ab26cba0c5493ea04ab450ab26d120d49b136539550227d425c4db488a1164b0a8a42eb2a909183dc473a04b68451b77110e8154d24fa31cd3569395644deab71152b8a049194b555b628da74946c54908911ea5a23cc727b992b236c637115a5927673a5a3de8236cbbb0c84e0969188c7c0981486c231e8296a06ea4e42cae359102699612e51b498a91516427d426d0da39cdb4495a39d23711262cc6224ce7c0a5a813325b4e140d26aa75))
(br 91
(br 133
(k 6 8 0x1ccab1124ae4a2933b8a9174ed2a8122a51512509a4a9a566293b8a91523d2a8d1429b8a12251e559215c93b4844fa2f1f09f958eb23e2e90a4d0275)
(k 8 12 0x1331f4368309f64a8a8b331cea810a37b86d1d5d62edf68912624eca24ca7a38f72be6641e2a4363e9511a4a90f0ea4ac1d7625446c1e021473b276fb8a8c7d14409d451a1c4067655889a6bec408754498b0f8fb6c5da2a47ece23481b891f1ee8f87353e4767639272ec468fb36c8d3ad554517695908a328f635cc8ad2d432ca8ac8c8a9773ba48ab26f231573b1b659cce7ee7081284ea1fe2a4a901204c56d9070817bcac4ce2adb55895a2af722ad712a80b6d6629c5994e7511e95315d717))
(br 115
(k 9 15 0xb323c49a4ab91034520e28e3eab46c8797250cea4f54343a9a9dd9c54a3e5151ba1dc453e3eb895b2771f13b54a32a1c8c2551afb13d8ac6ecec726e2ccad9e90bac91b36ce1166559a42ad528d0b316149dd67a24ca75652db28a72ce2a81429652e4b2914a0dc46d2165583559a5a42e82813a853b2c93b6ca1c6eaa31d1b266b34ac5c42e6e8d8a3639722cc5190b59a1c45546db4087348d370fec72e53e46c45636a326eb34694342c1d70a452877111aacaa42ed0b9e9554490b3aa05573f0e6938812ad7642d2e2245595fbe91bb4cf43a9432349da067b7542961225011439ea1450f6a236bb9e95f809d6aa42c2ac871566942cf68a161599d44693e894ac844690b1e99a0faa92be2ce6e9dc2c598bb4fc9c6395236c921a559cc93746d27b089340a362a2764dd1b15aa8b09850111f85554938934093746c54b0a37654a84095420553151c295a29430eab331e4b49)
(br 85
(k 8 14 0xc729248e7f1f2925164248d1f9f88d484aaaa437a7c46ace56f72428fbec2a5d63154518b3763c1c42893ad85fa9f5b5d8699e89da14a19d60227aa1dbe2a13fbb332a4a1a874848db1e8e17e80c6c9d88750d0a50c1e7e2ca50d01454b6454e290c1cfb17f1b9793f13e4788d1d48ba5085479c45ed768728623f4a4fd0d388851134543a9aeb18efb8f8c51f44595e4ba14428d3408409fd1b152862cd2e758bb6ca788f3ad66285524f9372cc75cfd7e27e3e27cb313e40b2c2054e4fbae2f0b)
(br 109
(br 58
(k 6 8 0x2e4951ae39a5ca592e23c8d8389347dae24d1f63a8c4798e5991f23e40a3d7642c8d0da815ca7c4f90b36885a49891a6421452aa1)
(k 8 12 0x47c548fa428a3236af4aa4c478da23d0a4aa7c3e92a2bd0a870735791f26caf2850e35cb926c4da2aaf0a2a1498854553e5d1222cca19c2af2852626caf2850e214734f9a427e9224cc5aa8a947c5c6cb0b13ec518a8bc050a42cbf21e5cc7e4a2eb1f42c36c052a27646d5e47d174982f9fd0aa9216b888f8b8939dd245188f57a562a8d04fd949fd1525254429ae1643c9b10aa928c4f62f0b09551c7d26154268c227e7a8520e30a55761f4a32eca291495448548ee2ccbebe9167f20ebb1664fa4c51a262a81))
(k 8 13 0x5245d966634aa9d489456466f115549670b12d254855395b1724a2292a429ec8b89522ce62b49ec84b30c64555259c5d028d9252cc40c844a9af1747883a8c75966810aaa930243ed6456aa3dd1547a558e22f3310a4ac7e1a930bb878c545c62cf491c7dd629e0e2ccc7153231662bd8f2b7b8812cc549cc59a3e168718a638479acad25cde09a8523e4291f5397675217154084d10286a145694e7514e3990b8aa55262922168a34ceba9a04699f68f434c7a3a7c9ba924ad3b63975556a61d66ba4e663ac953ee3e54cb2a1495858eb628b33033d26669d562a8d))))))))
(br 102
(br 133
(k 8 15 0x2dd4f1ce99cf42556e5dcec708874ed6f2b1ce5293daac8455dc2256822b757b084a9cc5ba06f6384aad844ad06ce4cd7318624d6f574eee217e4ada50f19650ccc67d2e2e17e9f33c28ddec314613357498d39d89f65ade56555152846196ecb9fcdc4f99627d762ccad47c51967376788d505211de404e73714f45d2634e3e25490b4c77bde762553f65a056f5327aa092127a8ba7ead738bb4ed4a10a6f26f230b23bd4f90952a5679174fd871b141284de9188145c28eab214fdce5541e4ea81585210eb415bae447ed247cfe5194f998372945bd56ae46c25493692e22e53ba094357142b7ccc409427f8b96955cb4a6632eaf1719eb3a9850b5c32ca59ea87170bf9eb9e422568b2cc9f0eea9142f713e9ba86e72fa29541aca465bb2e7eab)
(br 97
(k 8 13 0xa0c7ca1cfc8fd248f94228541a3c348d92799a871728650e8e29e7b2123e1771f63ac25061a5d4459771f177279b8bb56d3728240b4ea656c9527aa731499c5c99a7b2f2825089563c7e76204a118e50985a0c7c99aa71718e285375dcbe861424a89541b1c698c71cd07531425246386f7656d47c393355ea612b335bcde56ef10246e2e868a9cac5dceed220453a3f0d4fc77cad461431521480a54da45d431a667caeae2348511640a94779a695908409594cc5565055508813ad54808812862a4063e9563c1c4ed614792fa98bb2b6af102a39b839cdc2de6e959588126e95908812844487747d029510250a3440a658e3bd4710252c9d66fb)
(k 9 16 0x25645c40cad5a34c1ac8151d8e55ca95fcad562842850249cad3314249c8d664ed2b5dbdc4293e25f3359859a762ecb3a9a4e36ef0af698c731557070939d865548872ee5624e4215349bbcaf29d66fb142a08b37b9212b60e1675b8795752521a58a094290bbc9bc3c64d2f77a0e4861ebb9d8ef4352128e4dcd78b877a4dee87acc47d42bb9988d2944fb4c5caec389194bd262854aab1725dbbc6994135d57171764dd4729557079585c5572b1433f26f530a15995263d246398a5dc1c5c8a3a8d8f0f9189eacabe9bc2855a2b56610aad4d97626546932aea095738942a51ded7292142a337a4622d4a2a68f071429089ea6d8e1c4a159c3e362649ec6c50a3c50552b8cdc549dec72825d8a15058e1645795b7111aa9276499b567530b25655536955506e246cc72e438aad532b15e1268d294a1598a1638a1504bda95534918a3888548eaa0d2b315ea9aa54b217db3c3dc7d913251ef15548fb1de699d5321333ad555a15659bdc69c1c65c3c8fbbd2a264fb2244c848d8b49b0984166931de54ceee27115252c043ecea315df410557d9076287dced4b216787341c3dd2b0d2e435cf74b66624e56b312a5988141c52d0656ab0c7a087525502878816bb2e2eb70a7478af9b9722851f08199d9d8e2a515a4849cce42254b931d210c7b1895a188151a433b16e9b9723bd8e5067e25643335d89b14210f0d4a8814f89590aec8f8a786965a49412e67e51e42a3918994cca109badc34a49ef611215d8954556f3725e7d8938b8931fe3eab65839a6c5fa8c518ea4f513151de50666204a163899a96423bd2abb0754d8c75d89528251abcc745cb08bbaac86664f5498aa4c9091a26ca9a0a9e36e7)))
(br 84
(br 160
(br 98
(br 150
(k 6 8 0x19ef727695c1cb0917c691741edaa2b5483ac231f0a41e8a1050a3dc77bed12bd07326d9e3ed7a99)
(k 8 15 0x302bd614ed0c3611da9510b3b841498c78fa24da93b8d91f6a9c43e88f4492633d3f65973a48fb57889184710fb6126ea1a3fb52fe5e8c232e2e57994b936a2f4d645d0b36d2ec48db3ae8f9336acaea4be2ac20933b52e438b54529321c5aa3d1566a95516273c5133b5bee3427d5621c5399e15024396a8d576839b3d325ac8daed3f5e85d2f4625f47797c6a8aa4ff1241e365f5dfc91ab21288311960212628b54e28513b6d895c1d0b678fb4eceb6390b5f93f31cd30e2fb2766dbad0b8f93b2768fbb4859daa52c25aca59daf5df45))
(br 158
(k 8 17 0xb731c49a778128476ab4dc91b2845dc0b0bd518e679b45d8b32fec21c8412fd1a156bf32d0239d3254cab625b1064292169b8c49b9047d86320ebb49a8e2c6516dd846597e24ca76b956815e86da0420af572176ab21643af4604cfa98db8d92155994b7df4318632e8415eae70a33c5fd8455a0485841679ceb9aaa14679a73dcaa2dc9a33cdc9445926e2fe364d0f45544932468cf157b90a614af48d95614f623111b3f9570107f679c4ca2fcbb32c9b87f55af502156cf23ed3236a9aeca9b2efa2ed011b6811b6678cf658c45d97e8090285117298653f91755af6c247ce711a38ee467a1442af5725bd3320e3be67531da54d7bbac6c3897a33d0ab9c29176246da0fb119641f6231266758678864240b9254f638126ea991a5cee46c4a26c4e25f6c2408cf5ca148bb0ac0ef6aaa5)
(br 118
(k 8 13 0x6ba8d3310e4ed56bf2568698fb0b3c7387367acc59a3246d2b16639236c2256bf40dd42ae5a0b52d6391b2d648d1b4792746dcec708728aeeea951562e64634c95946bb7b8bb4ee0e36e36d52e24cdde3bea633d3b95a421446d9c473a05aa1c41e8b37519e5857e2056685c2a941de95984699c4499652a276ef4ad4a21699cec52b9c9baa61c489168e786873b1d03d52a8932dc6da36d51b65ba54db5523e8390734cda47cfa5690747c85b9ee22fc42ca1d491fc29f4adbe8ef2bd2d47f120fbb50db753538d2c3892a8db6a8cf41c77902bf216b34290717eef34d4b45)
(br 128
(k 7 12 0x2ac51aae99d850d2de42ec3bd0e7b0cb446d372a651d3718d857a4c8eb2ac5db6d03751b6368db2fd1a32cbf4350b551f6859ce18f7d3e8bf33cda4fd5a1266d1262250b5b9745ba04aa31cbb20ecf2570b3292b4fc5f97485a04859669942d1436d6e24d1f10e5b97473a658e39d76950aa2933fc6961de9614cc9b9d72b1b66599f5325632cbf99c5eea22ecb2eacfaa885b3e8aa5)
(br 68
(k 9 16 0x391adb0af4676ea9528e5851940a94a3a664de16656e2266ef29495e56ea675a9bed149ba9a51ec223e4ce566de76ea656e2237174fc8fb6d0db696123e65a148f9966d2b745beb542dd4e39d7639dee2959e50e17550bf468cf3bca5c2c7095483a328589342d0242d85709968a1347ba8e6514e679ee6d1ce5b95495cb5aa3dd0b4a8cb2fc29af45b976711de81303210a232d02de8f439d7e550bd77d154bb52663f82a1e947ce943b693339c8211b434a2bdc28cf05b638855e9965f17665d9c5daeb7d1aeb70ca2a88fa1cda4ae5a6117a17d0a968cf2a94447d7a21cda2ecaa96a05aa18e514a8db156bd2162ee33b526e8de74d511b356eb854843289a47c7a2aa054ba119e4acdb5d8470dc839846dc5c6d9961747b5de4c21d8e4ad77a92f8b9aeefa1b4eb1c25d1b675956555b8cb33cbb4591f3bcbeb84cf1023edc2552565c60ed5a29172049be74779f78517665b542f5f7455285bc7c52aed2b8d)
(k 7 12 0x998cb7509a5510f2d12647d4e28d9e24dee6d0f7256876aa5424c87208a233c937085bccd1f176f7408b34c8cb1eeb73888f2345da048b9739d07f2887f38b554a42c83aec41eb6a7933b091c539f77f1aa32abe8a146a71ce931f68b8878fa0467926991767d9c439d262854e20ed55d96185a545d8812f88145afa2c2679b45d6a87b2dc5d1268fa04711f624d76858baa12a8cb1aabb4ad14c38d))))))
(br 144
(br 98
(k 7 12 0x6d5734b42f50b952779d2778510b51f2a56d83c2d241749b9f4423ed07288d5aa8abd14650ba768e67a1747d184d2ace55e8a515542e9aa5cca385a4b03b9085cab021733bc29b5b681450b795b67ba10a52a93751f1a50e5a52ca5a6f956150a2f6da3b4ada877919e8593ba39db61a2876d14679da851615150abd9ee245eb7a4dd53c68a9e5483e150a196a52e6d5aa8db42ced2f68b71)
(br 74
(k 5 7 0x284708a76a8e16badc225ee8097576b1c6a9614b5da24ca51c8edb8aec0e69330912cb)
(br 82
(k 8 13 0x15f8d3021450b852a6a187393465a245f997011a6ed40873d0c76ceee37519e858bd42c27872cfbc91233c85afcb72bdda5c4cb80d1450d3b516025850d44d3485a8a4fc9328aa3aec42b3ef20caa28e45ea060231b45615db4937228a51287712049a17f71206025f473a6632ce75bdc47389a8144d540995e55ccbbe93b5145532945a48a299432d247254cbd90b7d1ee1cefb8d9b556e6e5c86594465d4d47bedd4bea3785d0842df4be8cf42e14b79738d8af9bdd476abe33c9a33d0a0857b45c48ed236e71066daecd31cecb0cb2eeeaa2af5033d)
(k 9 14 0x1262d28f871275328e3caec245770b27a738c780849b9d9d17f4985a0439e7a1c489678bb32e1642e025d21ea39619e85154d9e4fc8799f3d27a8985af47386dd1c8dcf54e156bf1aeb721ebd8586d22473aa6658a15c56e5d2e285af59e43cb08fa56b1c40afc6daddda550dbad877986161c45e9c38728eb727f53678bd24c7395a5eaec5857a2bdc2cf9e8cf42c6da045dd8467dc5125c46d9568180863a6cb72bc5796e6d2fea98ab519f4ad769145da16b89713695a36c2058e4f5015b974ad126206f2448cf80a34ab552ea8689b90b3c8b936d84a1d145d8da28b0b40d24958bb42e8643ea639d89a790b41e9a28e85d868a61c68bacdd4317a9b8e49b97bda907ca9349da878931b7120e678bda1d14968814ccda56d541096642c653c8f71550b408d09b453976556168126d26f22dc50d8e810aa910c7a18b79bd14368e740d25dad50cfa4aea204a1a6771196e1aa8e142c28b3e8a13ed51343569242e8a65153a2aaae10bf858e77b8d74989f5da04720ba3917e51ce75ea06020e4af2a64ac97db55320ec235692bb21628c9ddd6c2968e7a2afdda54ca290b76afc70a8abb1c2cb28ebd448bd5245cd7a5f70ba11752883eca2bda2e2467937105612e5455e8e45d839b6d7e658f728f5f1773714f455ea067a85))))
(br 80
(k 9 15 0x791b415d7a224ed368db31cbb790ff490ba36ce43bef233c51308511de28b3d0b449894ae7a1f477b3ddb611b61f6930112639ce13e95a18f6116f491c339564ba31c63ce5594684fa7a33ec29cb84b098e2ed02ac97441dc240ab27d10235c676787f63a348b1507a1af3d0c7a28dac0a25c3250a7af4adbc97b14e9bde440d25399e88b1e46d2b5120dabd216815e4398ba6121a77a168929295cf6c25e4c7808369c28902dd025dc09812b5c33d25a36c0436cc0ade7a31d1280a36aa22e245562891739eb36106d1f6c232e72e116e7390b55a0445d6e67a362a27e9ccf4a2a24448e19ee064a551335587723c9f06f228d74553d404ba2179b4cc57a66451222d975daab1de699b67b21e59485aadae49d2b18cab4edb6815d837bb439a35666842edb673a05722ac2bd565d1ce55a05968512624e2a514514042ace7b0c54ba2dc28ab2bb769591451a95)
(br 128
(k 9 18 0x49ca9a7e5f2a646d473b2ae51a2c91a8e49dce5b5b633d175bc549594318e276812647ba563473c54ca3dd431d72f2972b1ee36e373f42d943c90a28e855e9da3ed0b1d6bd2aced4cb14384996398a5d8554556e951436345fa16ca48c9fe342fa145b9570a39d7b26ea317aeb1ce91d2a9454f0a4a98a524db1ce8a907baa14951f65eb16c25256154ca9956853124cb16da31c63bdc47aa62558efbb2cb473ac231d0224c70a24910a94939c4a39cdb368bf27e55b3d1a18e8117663877438c74992d204759c475a256e5d1ce21d6e4357e8d2a85d19e996284533c678abb0a1a5d26e22d563ae1a990ab5850d5fa346d9a639d7639d968142849932c7126bb1ae838eb63add2a21b7923645e677111b9fa1b8907aba81142a647b91765a054b5525655db6ba93fdc863abccb39c408c6c236cb7a48c717e638f463953c098f42ec375b28db06361312626c255aa8baaf414edb5f8db5d99646ca9b13751af655ea046799646d7a99429751ce5e996992369fe248b8cbaa8012142117e45d968109a99bad8454f0a4fecb4952cf497885dacbe4ad3f4590739e763ed0b5b8e725fb923799b285b39d0b4dc409ce4531439d02a5be91b5f6aa4ec8dbb467a948f9f63ed079d8fb99b841665bcddc242c83cb50e194d323ebf23ecb9d84532c7398e5f994a52155681bc9074bc659772b2ce9d98e42c73c1e9241e5686a0483a163ee5686a66c242ce71f6b723683cec7dcbc8f9f641e76db236c720f5323e979d6384cf83a172b17b8d93b839d64de173fb8d14b7a1a6a71aba9619688d45eaa1c3072f7610e783dc68a6d50d1d7371029b8f450edeb0aa69be3497989d2989aa95499a6f7520f455288bb4cbb156499174cb1d2b4d)
(br 176
(br 72
(br 157
(k 7 12 0x5c46dd14a52164a9845999e7ba1642c859ce5cd9e4d4292a1345169295b3d4b650cf55885255c20bac76a8bb2fd4a891ce5d92da2855aed0a4acc76a86aaed2a33d4aed2ea42e8a134aa2acdb176ed42857b6c57966c4b3d4b3d08710a2aa4c99768ed52949515aac5)
(k 9 17 0x51c39b9c67c2c52a167d893839d72b1ee95a0f531ce76a8632cbf3991b171770d093839ce314938bb6c9592636cefb293d314771aa93a48cf36d5e49cf7217176588dcbca1cdcb2c8c6da2f33738fb5249bcac7bc5ca19f6ef968ed42ce712a625aa354cb39cba3554a251ce768e785d0c679a646dde46dce39df633ce73be1777093678cf969964ccef739cc4099619493254ba39d176a8cf45d4adb1da8dc997c838b332dee32dd633df650cfb2cb4926717435ce39c49b849ed345f98b176d8c72eccb246515f652616cf1f632dd685b545da16ed17ea489b498ef579963ee5adb25e9ba163bd1799b9c0e36c67d5c2fdb642d9f651f63edab490bf9b8fb9785fb6e66e725641d176d8cf7dcb47b9b64cd2b85b2cbe1cc33dcec719eb918e578cfa492b36e5abb12d6ab146d9ce7b94585b2c3b672929ba7a61467d2439e669bd54aa9da595b73d428c52a8d5254da3ec99b6c85d249ebbd0da29553146dbb48cd965b0f14b95876dd66e1663ae972b0efab9cf37aa965a48a3a147dc5476b54c52caa59c85d0e11891bb29942e8cf5588118db62edda853141350a6844d196eaa59edf459a9236ccf578cf29432b15263dc879f6cf36d9646d2717e77cdc5fccdce22b493bc67cac5d98a4ab6e5a8b))
(br 48
(br 76
(k 5 8 0x42c26b542e8cf3555b151267b8cb858cf8a994276ed39d8e42d6e2ad969525a679da51d7ac5)
(k 8 13 0x2572d19e5e8f7969b463512174fac50b71b4ba23dda46c545b8db39d2a6a8c55e8e7468e41954d6a98a314bd3c8da3b46a9ce874a8954687b2ac57a1c6a945448da39d2a5d0da25a874abb40ca62d151236af4aa92a8de894420d7a1e8cb217453689dd14ba4b42ed7a1367a859db45197552a88bb546d99976d148a6f4859767bdd52d0bd3ad761debd85d14d5328db292c72cc8bade2a810eda1a7a456ce5352d18b3d8b91528a6531485a55de55c9dad622ccb5dd142a98b3d19e769ab559585ed161b89))
(k 9 17 0x50d0b753554d2ce2edde33e1b450db42d5496a923bd0d10e850653c9338da2886a16aa4d21a3dd2b1de859688512bb5aa8bb4ac779f73320e7db3c5ec2e8a892724ae5a4ac992168925645a28c7a174928e85d15550935d90b5e8e423d7646d7e65934959de96a250a1eec74ad9442d552a8c75552a4b451d14af29261d39a2aed0aed0ef9b917a193741c5b9772ba292b968c726455a146592349d8e9515763a36ab150db31c7ba8f53ba889aa8895e477e2442cc7b399595a92652561debd3c91255a28f724ccb39c2e932318acf46d86dd173a514a55e86dd545dd150a1df33968c72870b0d739e8abaa5abb3dc1e9eea50ca969143bd2b858d721ae75d9ee85b297545c8d9b62edde86d14a3a2e64e675526e32d19a685d656924cc95a9285b546cd7655a294539d4b8d0bb7097239d2d22877aecf75290b39d0b652685e9d6228bd32d0b3685b514bad518e4ae8a236aa552ea968bb3ddaa36e8a651ce39e662fd45858cb7ba95121cebb2964cd4b2ecf7ba86dc2c778e16d8ef5cd7a57d8da4aee8a650da0ef5eaec77a92a7a2954738b932c43a76bb6d8733dc539ee5dd946b977455ea142ccfe2ad1228abd17a55b6d7632deea59e907176930fae71a65689da5abb2eb54a486d4b6aa31ce7a295428d7e21d7639e763ba9451aca267659ea5a34c77a289eafd664ac879679ee1d6d1af535da15da31d7d1b663d9c6997c5ca2cab8d5a4adc556ae26ed5a49dc6d8d75996524e55d25762ecab5ca148d9b64cd765b9374f58ee72567d9b6558d32ef263ed2bb38bf36d1645cab5bcb62a81)))
(br 184
(br 56
(k 8 15 0x27ecf31a40b6c1ddaa54c9fb56f233cdb2149549495976d5448db1268fa94599769530a857694f20f3f13483a162a53d79316bee149fdb52562d64bd98a314af32ce79b8811ab571df1b1b74b9d91736c2069eef26ea795365cae66594bb2569dbb4a5b16863dccf42c36a76ed19e6a9da8925692d945790ac50819ba0f159fd54314ed20e8fb3caba3f0b9590b4ccb717ee709325cba47d3352b3dde3ad0b216354a55db9c739578592b47ddecf9fd148aa8a594a22ecc5168bf2a69da2ecf2dc2e63e23c12ae52657b6cba3dc41ea6315728db6c128aa42cfcbcacabac5d4b391aa54e4a1ab45bc86533b8d1df75514a997239e8a4db28db32c77a165d1b68110b5bb55134d)
(br 72
(k 9 14 0x31c73a7c932162ea14550cb7088d2ad546588d67c9455545678cf73a949c8fb10349217251ce55a28f7196a2b9d4b8d1236792636c930bb454290b24e4a4a8511754a127790ba4cd2473c6485c948d8cb73a946791f5268a234815ca149b6517636daa33d4a34cc72eeb24ac499ce552945da56aa47d2b10a2a94b792568394b55a2bb4328aa8cacf0aa32b6c6d9770b2e82d7692b1ee738fb8fb1c2a92b2e89332aedaa33d1b256cb0debf52a2449855a28931685912b524a2850ee3d8c7499540a995aa0772cb54268a2731b6268db2aa3c479b6525aa655282531a651f4851f683d142c88532b54aabb532c529636d4b8fa9e5b5f636e0e3bd792661890b6dac8ef27f071cf4f1075f87dbbe9f79a288597665b9c9591adb21642cca48d321fd1acf1372face46d6b36e761966545b56920bb839f73b17667cac5f98a658ed48d9f370bf9b8db95cceab15)
(br 64
(k 9 15 0x15930a4ff4b250bb42d54168932ec65a163e31cbd99d14529b3928d5496b2a685f954d9aec6d9f67f0ae9334a6d85a4dd25ccc2cb9a9e47d4de68bfdab2b33a286aa7e2ac2c528da39d0b33aa934998aa2166592917528472a611dab592de329731ddaa52d3495b662cf79cc999858b9a9f7999d149b8d1ce7baea1271fa28e7528e72290b23755216bac948fa6745428bd292e11ceb91142f576a517221d762fdc247dce8526d94c6b6aba8cb2fca5aed4a54d65928a50d5d2954999ef8d26f75a68d5154a5aa8eb3bc195c2194ef6d8fb36dab1f0bd329ab0ba2a24958abb1caa1dd4a214d3176a5a4863a4c5fb9c21d8e5d96618a92d51ce18a92551b6a52165992b5da168aed2568f8bf428b1c7c99d3ef247f6a2fcbb216b717e5d98f3b16e5dcac8598e5dcfe921268d0ee5689346854498ba1351a551565b57685aa91f39cbc93449d246da16b315)
(k 8 13 0x8fe1442aa72504da9e34a5aae34e0e54cefa7c5483a3ebabb4ad98f5d4a9a164b652dea98c74a81d1964a236b9c949a4e4650dad52571a769530b449996cb491de58d538f907a78cf28697c7d1223f3b7689faae4bea71f246998c776d0cb1a0f3727e4bd23c691f2274abeacb4fbc8dec7c9bc2c2699f8d23f650ab2cebb42bb6925cd4f23e135333c8cf42de46d8eb36e3e4ae168992d14234aa31d2a5d45518eed4493b2165be473f12a42ccef22a65fa9f3741cab93b6394b4ed572b8a953b2d54a79aaa281ced41376a4ad16f236c32e3575516ca36c638f46074a5526691e357530adad15134d))))
(br 192
(k 9 14 0x6949b11b8d2f2d5254c6934ed31a869a55cc3be34d5269db491129f90b2d3424353f448639ab8d31a89929752252b4d0cb4a8aa2349284551d0a214aa8911a0c50a4dbc8ad2ea9576d541f44a6357530b3931b4d2572d3285dc6d3921b554b50a47d2b6504c8974a63d6754eea46d734dc9bed4639321748d18e6d12df64a1668d0b346ed6ab3d1c242ce118ee72f6ea0f48cdd6b24f51fa68f718e8996849bb489276658c7eacf44edb66d09a44a36aa32b492a74d5549fa938d13743486de42a8cb8da6aaa6127e4397a31e5a1746daa9751765518e65a6a24a4a5aed6a8555554d065a4984309278d17ac68efbad946d97a5d445b2aaaa6a246d8c75597a32c6d228db31cab3d928bf17e6dd545fd9432ca9aedb621dce21ea72cb3f1376b9946d082188f7ba9557b3d16621d762ee922ee5aed428b717abb1b67f0fe2f5ee46cab5dcf43289ac683bafccb1e8e72fc55b2caa8913d5fbb54a81)
(br 156
(br 178
(k 5 8 0x1f431dee23cab5d91f18e7949994baa3f251f6526361f6bba9893454ed55867d268a8518e95)
(k 8 14 0x2eba91966a825194329dc9b928c72ecbda28fb2f4228cf36d147b8f236cca3ec9431d269509f3288dc96fa2a6bba289f2f5aa851c94d2a65f5a53b91b5fc945197b3bd533c9222eccf42d149b790faa29aa31d2a33cbb2a69fb5463a54a494e678655dd14c231cd526659d533c9234526e34a18c73e92a53d532695742b3a59d433bcdb20f53ba89fcdd4f2b70750eda59d5320f7da2c5453efa50d57b6895216ea3bd7b20f49a2bb4be97d468c72ecca6158d5f45f98e5e9e432a468a4dd750ca8ddf64b3d))
(br 164
(k 8 14 0x13f19f2530a951aa92a144090753e3e2de8567d142048a33cca174ad09665428c74aef4328532a89b2fc5fab50a494fba5093de93fd292aaa86518e5dc7ccfa2984859d648d1b5f96fb98932ec2fd0acf1ae5e9675fc2e8a4fc8fd14859b4856a85157e85aa93430e84308bb23c9a194bc8ca392a64d2a8c72eca993446de44a0cb3f29a369324d6a9851fcb1ab6bb1326ab3c30a870ba28b728a394ae342371a236a5a5e95a7fa52878d3292f2f68a635454a8a1afc6baec24ca23dcb2bd236a9a8a3910b5f887205764d42d94578aa28c85d14af0db4be8abb4286d2dd2aed07ab186d5e432a04d28cb7d928ef0938589336d9e31ce75d99436937bc91440865bc9568b3d)
(k 9 16 0x2364ff1aba90d2364d4292b96d9453d73be91f2fa8f8bbad95fa1e162a47c85435da0be9de76cb452863c92b4883bb1d1a257375150a256c74a8931145518e9576895a1495b2d544a93fc685d99e8599495b2d3459893132b3328368964a36c9f9968aa6915aa8ef4fd2513fadd14d2a8b55dc8d28dbba8cf4fe8a65b285d994b99de95a7f455ecf4de95350c8dcfd0a4cc97a766176a4b8b9dee66ef2769988f4ed375e9472d6c3ccd2f4edb64953763d9c5e91224cbb4ccca55c87ceccb176bd2a891a66bf2bc51a66bd072cb4291f4ac344ec859d71fb191f42eae5f507ad96ba791f53d43b2cfc8fa7646d1f20f2f20f3bb98ef4bd334edf647d5b5d6466ed3bbed4e8a237172673f26eb9d4c5ce36a1865a78b999787a9934598f224d22204ba312a6ded9447ece5f67e42ea66e46d9962a1de5791ba9dccfb1df372291f4ecbd16efb2cf372ad14a29b62f4c723edbb39339f899bec5ec2d1ba9c967a0e70e94507492a2491dc822d1412c549a5d0aaad18e6993339c8a2fc2a929a52aa344ed8e515155b89365a548693b1b6af679332ca57cfd175f86b2059685aa96712a31594b395643d73a99434a9334fdab8d25e9daa64953bd795b59f0e47c85ccd3b2672fb98932b64d29eadaf6465ad67266ef2d73f9bd169b79))))))))))
(br 87
(br 72
(k 8 14 0x10730c699563ad86611cf011da368fa9913e3adaa3bd86ac88d1d661d2443a548791b21a381edd6d533cc3378651a4d523667865619aa59176469ab21498b321e83dc4952772176b14524a23b53211b49b086dd9462bb6e290ae4368158a8779745ca350a1c2c319661c5461bb52aa1166185aa1366d1866ad24af9da77dc62a2e50a1bc8aa1d2aad13e2cdde1948f628ed2ca45d8a448b33bddb7124f012c80e93450cf5012347799ec5a49012ec52ee2250ef6dd145991f2ec89b88d24ca161a36c809da1c512c32cccb1aa47b152a3bcc52863ee8b4b1a66d8ed7786562aec6a8d523f1a356eb2727aa2a5c6d93e11ec377a1642a5)
(br 66
(k 9 16 0x4593e2ad2a254f227d12c51761b7791c86f628bb29c37945498a2bae8ec53c8c791f2293324e6f4508a5b5619bcb512bd1761cc8f55512ad043d247790e95628872ecb59bc5d8ab28e6e2550f4736c9ba4d7a1755157b3756893314ad26ec48a24484b2cc6f36cd2bd0e75eae429d7a39d7299b09841bccf629322dabd4485e92a892667584acdd12c5708c53b45e914629755157b3712a2f572870c54f572b330d04558c34a9492acbcd157a5687d8ab684c2136bb9eaf4164a276a9467ab4d25153d1c29519ead1de468db76a94679da19f45708952f467a4ca214545b8b14f226d275049528e3fd145dab44f8c3778ef93a944f9de41d86679da27c935eb151236c35472615cc842ee8626e6641966136bd4a8f76287f2354a46cb356849a8296af4ad0ab26d7a6295a6930895294f22369b2b4a5448bd2cd33010db80947405850d2354b3712561bdc235586951474f8ab27c936a8ab46c858a24c6da828d5c8cf28a9293467d9461a254127aa1c8501529c4146db8d8a334e1a36cd3558735987b27c709daab156a55d84fb847bbb4225c2db6586f1c2ed112511b669907225de5d0e2a52647794e8d61972a1)
(br 60
(br 80
(k 5 8 0xe1484c49b47d2921748b15113250d334a946197630d3295)
(k 8 14 0x11f0f64988b450731289332c9431c8a116935eb1462a34992962dc39a4c721cd126a87bc549bce4778c75bd158a950a2b552a19492af2931b6c68a7d2c97a2a72952ea8d5e8ad0f76aa550d1454cc5baecf74a8ef3287baddaa29ca3266b762af6c2611aaa281299e47ccf44a946aae446a2e5152ac5b89c42c27d1c25bd157a5155a2354934a19512251132d17224d1345628933dced04cd6ebb3dcc244af4ad0bd968f7a2b152a224becf49eac23558534b495341b8d127449da1467b751b63ece657cc5112211c5764f6962e2c54bd154b211662ecc31b6714a88d628d52dc76986955687db1439adc6dd0c7dc9d4b01))
(br 54
(k 7 13 0x9310e5b9a4bc9c4504c27692b39cf780838bae2a9913212689a289323e4abd16624c7f4068a30d2a1f7151aa698c34ac0532404612546ac54d212a6144ab486a7231c67986452726d47f638e633e3647eb433ec2a2d262a186ed08f61c044c88d61c552a5e48919e3592a846a8699868238a423b542b9)
(k 9 18 0x8b3be42a52b45ea34a08631cc5bb54ad316029528e1f7438086f21c39914a988b411c321a284b16f014852a5364a2f4779275be821ccef234a321528c096437956bd0e112aaa5be5aa2c858a0c55a890d2869a51da67d246d93f2103b0d5288d928cb4b434c052aa106ac84fa46ae423411642896290d1b630cc54fc854a282890d36ac0446b152a7115563642636928a877b8445964518ee1bced175172144877aac55a1c90a568badc5b8de24345454ba46b0ced2021e9013deea41d2ba2834eaaa68c738673751672d2f280d14d25057920ea0b145ba8b0138b552a18676a55325344071a3d1f6a08f79cdd4539262dc6362d14379063dd01ba8871ce5a0ee1da29a4505215b9b67d065c691f496ea694d28d093535c22886918690a720dcbba0dd4006823d1572d4a93f09332da5611772116b70d068a26c7d976b716e25d1c4b9bd8a097a2de64a8925a46cd52865bd16c230cd551682995e85ed044997b2128aa0a6572224651864c9214043a1cc991a46a328992265a186e1a2a54618e7a48cf80c555a50cef186ad045a4c5422c945d8de5b8bb175b6738cb30d1576a554261)))))
(br 93
(br 72
(k 9 15 0xc72cb2555492ae43be2aad13e4dd1b77a9422c9f8a8fa428b35f4acd84ea074d51913a9aa512ca42c0e8f477a14eb715c86f51c871de9318e4ad3ed513e108a3a7cd26a8b327ceadb08f1d5dec3628c30d2ef11577cacb3568c32869391b62b6c5fcac6795633ce7b1a169bbbcb352d2416677e243b9ce1d328fa4543565a7387477db4ea16675428652ccb2aea36d0a752aaedb891511555bbc77cacb35689db6cb2bbc9dcac6d8ea3bddb711b70152a041b68510a539d454d0a1d15542db50210a75b8896aaa510c7ba9a4514a2855088b13d3b68a652155a21ca9a7c9ba4c2118e4f8b44fb5427e5aed34a36ced24e5a3bc9f429d58a36c77a845f94e33f4a62d24a1a4e51d557789f3bcfe3bce2e70ee7389bbbc9f238ef27cf634e973b21673b2d4b21071594ea1ee751ce81428309749c9390f56d154a25b6b2709d4ac9c2855090710e7bc9c76b4cb893b769714ed86ef159b094db8c654b0d11239d5f3f87521da64ee4e50e1634d1f42d5632c7f256d325a36d13274f873c9c95c2d4605f909d4539ce9f4d895c8c43bb44ed3e47d0edb0c627ceac36288f1ce95a7c83a16ab13e768c71de51257593ab0d4247cab1566a9495971a3d18a55286599597793b958e790dd48d8db628ef448fb80d154a34cc31df2d2174947c61b9d5a95)
(br 66
(br 92
(k 7 12 0x61315a1908e4272750ee3ad94c538dc4524b33a98a14adb143499ed044f5b60c6c327a3194343a7655b6c42ddf2bb08db5b5a10e7b6cf6420c64d332751336d91f858ef435cf65b886d9846193b6dcf68281)
(br 80
(k 8 13 0x41c3a94aef20edb14a958513849fd05b659c6c70a3c027422a97db689f36eb22ad55a08631568b236db27dc3491ae59850dda42e7a38602dba58a9bbca9ab276a7a80b6c4edb623edb1df2b70d26ca115709a6ef2cc4adc2db3da04aca824cc4dd6470d15da564699c24d1de1c5c27513628986ca38541448f780c3455a5a186f29e9795f56d08e7114a61e24a25b5452da8911e55cf68249cd71436dd2c619ed03211b61458630d025b477aadda95)
(br 86
(br 68
(k 4 5 0x1411c33f1c230bbc22d572b28a5b682104d321)
(k 7 13 0x8f236a2af449a2c3848d9853d11f015e8650c28f598e74a9a46b8eb3de923dd459f8f728ae127a76d84a9dc4709467b9842f9167b156957788f3b46bb9d6647c1dce6ef41c51bdcbf9588f2925eb5cbf1dec390a041debd1df6117b7140a02186815c64279))
(br 82
(br 64
(k 7 14 0x26f3d05f6105f715050106b2124e3bdceb3186348c625c9f29a6c6d8b336ec21a6422ce820f6357681aa9cb33a89b0c67f8097c3f8c34d8d3598635f9966b2ca0267a808cb0c4618e4ea32c809e44d9143aa8242e02511492136c3c8e44d9d45fbb46dc046a770c65985313f3f97c2a9bd4e21ccb3590b18c86c64ef3b934cc8db9e8e7515da47d3b808cb2feca71)
(k 7 10 0x1711a42ce7a4f4a211c289d4ed4f4f21de6907f2ae7aa29451c94513211aa55851a290b49cf249c9b44c041148e4cf322cdda2cc9f13377c36ca2cd712670d4f6825c50d808e74044f9674508f4119e55cf64271))
(br 74
(k 7 13 0xa1c8418d3b4094138bb45994e610f74d89b348f227d3b47ce3010a280a247792d9092d3bc32dc6ca3bca7a3f41484b0a8779292c0d94c249c73a6e0212f21594a790fd08efb29845385f4dc04d229d2114e613c90118512bd061a08f7808bd3c851448f71a4e2c5)
(k 9 14 0x9c9c48fd04515474fa023ae823bc69308f34915636cf227c753885d1d5132112e21ec51de7d20d464dd4f5394724d3611ea2c8d59236a0d1c8d9669724648cc23ad338091b516821bd3d51642a714e1bd1eab1c275a025054590a7cd23bc2f98c47a42751de93126a996123e5a3848f436824364280a7c51c93a2a5a308754ee821fe0241e42ab1de04c73b0c87c6e46ac8ef50521a383dd05216da9d121f4c50db47a9c1bd1249a7c5185770984585454f5461bd4e4f53f213c8a72ccbc9264ee924cc494eec24ec47ea7252cf45b8d9423d1fa595947f3224399bc95321655e0491a37712868590d70ac3494b559b29d4879de14d4e1fc6b5186b559494da4a17c6b161539dca2acc2c30ba2a6ef2524a48d48799477a8696d844fe4b81b298449ade9b90f3dea65593316577dd426ddf45b08659fc85abf459091b14f308f6a5dd6833d2665994639d36524a1d0420d65aa17d3dba89bb2c0502bd))))))
(br 60
(br 74
(k 8 12 0xfa49af4569d496a9a1d4b7309793b4a538c84a6b4218c3f529db010d730c44a7c931cea53b6421cea5809446a83d5d545908e72eaa2b546ab14e3711662cc975e863ade024dc405b68f0a6c746d4214f73aaa2853ba6dd46acb430d16426927630caa30d2b3a8638a949768a48f40f473452563dce790cb5aa28c51dc451c845baeab0d94538e6751465b8a3c08a32de42615e94339d71187210b7b8d94c6a9a39eea753b46dc054a3034d554b88c280d14618733aa032d4555a81)
(br 86
(k 6 8 0x284a284b9a4349d4a550af4184ea5c4a5a2a2a30cbd96a0433c1a67abdba8d51ab4914abda29751947bb565b21)
(k 9 15 0xa30816190129b21348e12d29ea054943444d54aa2050d9286927e2a514fa09634b1d1b5246d955169532eac746d61c28dba4a04aa873dd4d3212aa40c34eaa122a4f64227c1e86dcb4e7b08db909d4a4a42654089f1ce27ca2bb4ca8127721b8ae48fa763beea27cb322965554898688d9a5422cc2cee24510b6d8654f967492870d808288d2a2d24a6a8b3b1aa57e8ae72164f4ee349421a53d2029ed15ce514251263b9446d9a6924709fa494939c7a19e69a2d2c6d926349ee421b73b276ed16e751716d8db80d94769ce0f4eb4b07e404c67b40a945154e1154330c934f88f272a32ea9f3e821d467d308a3a9c9f34a6a8a3a8e8a7d18a1feea22465a2a964262441083479a4708c24ae7a55113250d22dce108fb09a6ea929d44dcd2a5508a31844b9891463dde41849a23e7b61133bcdc68a5514e478a1584a7a7b7511f2db29754b696309d42994665072418399ee559ea9502bd)))
(br 48
(br 74
(k 9 14 0x3e8e6a323e73a5aa71ceb325625b215589da5b2153885d8429c8501599a40b741559667116e288a74092b34a242aec221ce21a512c507a42d5f25e9bbbe8a3bcf79697550c8393f9ba572d5270223f2d073779858fdd4779752489b2f8ef47d6f8d343b5a08a1cb4a18fe87dd485d16425348fb134116e8f8fe3d0ab26d6f2d0975b9560257d2140541156908e6202b740cb44390625ca0aad0255136a989b3ecbe8fa1f751ee2f87320dde42e423bcc5a0d14d2102ef025349021a52eb7123a083187483db50234a6c2db751df454b5021cc0e8731ea04ab0e687a08d2a744af439e8239cc30e6ab0e86a3285baf447b0ce71cf0196861c8501a285e9cf2d0e7638bd43e437518f45348498e6bd174baa046a9a512ad25a1f68a3ac77a16ab0c65e90b3ab0c7598693288732acb71ae9316fa10ff01092ca8b7a2933d090d80974da8bdbaa5a75075babb68242c31a16ab20e5d4c73b91eb71a685a4cd2a1)
(k 9 18 0xc728c9b15696c845ba0e14d161dd0b24eb34b87720d464989728c4d8a628c9b61137410ee2cd2e4996151b568a19c3f9de9328cab27a4ec15b2c9da8e8a9b328ef18e87a5a3be9b811df6107f4dc8414c3a26ccb4112e51b54a9a364f7021372db0d94ea27b7528b7928b4914e4d95fbae064a1de45aac2996e9712e24e9e95a8c4958e51e369b0aaa294e106751952551546514755594549536810ee25a8b558ab515251d52e315254d9a4fa3dd0724c2984d584c55ba5ca2ac2505453e83d92a9c348810de24d14ca2dd8a5164a9b44af46da1a2dcab348dba089b1864de248d912695057a126a31743bc95a6eb75ed046d87f22d7a6921b552a81157a6992886dd4b0aa6959b53b6425d6ab410fa4d8ab23e424861a4b50db2949436aa5125a1cf75909755e9a4eaa101ec35413a8d0a83213e855936650ef969d45186d9ab2d3ac843ad0502b908a2eb214085ecb40e6a177893a9a560d2bd11ba0a847bcecb6af32d90873384b09075ec844dd34c097b411872d40dd4ea20c26d06379564517a35dc231e42a0a026518e46c63954d2a0a847089fb55415e8699086f40a268a284892826ac8473a761867596a0440d26aaad))
(br 42
(br 80
(k 8 14 0xa31fc3aa3c54e8a3e83fbbd2b294eabd14a31cea3ed247388da95455e87f9589eb5ca70ea8f6d9668105b2cc92e344ded4ea8094d695130d0ba3a87f22d56586361a51e20ca0a7a1fc223bc7fb0873529d57a2947d2c275a482d93647870d6d2e2f4e139cfe75404aa8a2528673aa261a470d24f57a4049faf42dd55250e1a9a5636eaa929d5021d623dd475c0489868b446db628b3d4047d2a655a94a9a36754ac70acd02202a9a9447a5636d2b529d57a342a54ac5eacc85a7adba48db1ce7b981dadd4685b6891b70186d2c6d8c736c93c34ee36ce7a78c78385eade562ac77b0e2a95)
(br 68
(k 6 10 0x3bca326c519de1c463712546da1a08aef1b6950eea28efa0c34e2504ef16f711d677ceca189577a1ae732d0236c93c3602a508a8092aad)
(k 8 15 0x9708b46e02a511e4bc7347c8f80a5451966587322ccf6585590e6f225e9b23c9325e4bd07ace64479ec4d9474b8089b2cc4da577525a8f981586eb992e243d2dd09534aeeb4b3a8b0e64519ec268eb146efb089728c39b8de4539460e6ef4aec33da2885bbc9f93347e8b7114eea84bade5a2dc9bca92b54c83d66eb014a90b0bd5ba6c3fa2c4f57a1ce65cf4ed1de75c0ae239cdb80e645389b1374236d2b9e8e77689b22e034b17a32d2e14cb3459ec30dde47ee24ed757698536e029552a044edde24c872289b32c3bd0501869991db710f741405024eccb40436d562de8280b152a71)))
(k 9 16 0x11f13e65c843140dc68586427520265496eaa286aa4b4d31a26eeb3d2863153db489fb0d140687554eea26d8da2d049eab65589f629615068b2107da089bac89b2ac83d94cb014488907a5ba5c1ce02664fa9b136a34944d9564f54dcc839b2a96494871c28b23c37a5c4b8b6584e69b2ac7a7540af4388392567123e6913baa93ba0a06ea48425cea4ee02811e84ece7408db34c0495a268a26cd0c84a683d5d682acc040e6ea28375809a4a4a8280901de85bc05aa16f01b28b72be7f23cb6d643bf025b6434d2da77a0341ba87328d792172101da0a4289a2a057a28b0162a546944aa7b7527a658ea5107d26d16219088da543fa8abd43446f42a08cf9d855dd5557393765c85120a2e713e6909f908e74aa1b413886d97a2f549de8894f71a3d0ef5e8ab95dd40f499d971a4acefba85ede465934b4a2434bb53da2d84d28c28746597ba51e95f12b3b20e9585f9eaf4256c2cbba93b54c73b2c9e89abda2c84c28953571a39d1f32c685129eaf6ea0ef44e34eda2d0502a508f25d7a4aa8a8a873956a59d477a948c8723bdda80a5490a024ad1473ac280c550209a0b68108e9dc84ea529214052b751028f8bd9dd1445c5512ad0d633916568e11a57a5848dc04893e8359a5490ef22a04408cfa49f4ad8a8691c2890d64a29a3d27a44d141ccd268502156db2ea699e8a2a05da29cab46c4534277a049ec850d44e944b83b3b51650c630eceb196ed1b65ecf5020e7411441ea05121d1026d9c54a0c31cd022dcd21d2ea349c48788f558c3af8719dbb442d2b558c3afa77154aa841c8e23b5421c682b9))))))
(br 117
(br 72
(k 7 12 0xef27e47b6c47899a38e14988f6dacc3bd8646db6a30ef435212548fa8d8613e44b0d5631d66a11de45c50cf54e49a0229c9723cab22f378f91f14e4bb14628878fafdb6584c5186b326ebf85a9447c95102851df156188f926c32fe16ad18e4e4c59f91e5594636c895283bb1d5ad5)
(br 81
(k 8 14 0xc30c33a9c430a428d1de8923e126792245b8ea469c58a95186599aa991de9f8db20eab3e91a2aca74a965216732d642c923dd1f3094536a5c5fd2c3dcbf1b90f2fcc63dd0b52e7e85408b727e5fa146d4c8bf3dc7bd1d0b4f4215df6114e85a963dd0a8113729e8e858b79ec84f2bd23e25c3b926711aa9ca24aa1870b1131f4050a12e4990b210d68fa05013ca9485a0e27d2b8f81d556811e57a10b42a057e2048759ab41d50b778a78f91f2ad7a2047335d6e2170f59996a1)
(br 75
(k 8 16 0xab2428d18e1c52155a245590a4687548459a14d265c930ea4d0d58590b308372866342acc2f916928373aaac3a87585add0229c9f2823d51490cb46a9b42dd8a610f7b582caacc6854489310a8118b210fe468ce1617ba052142acc7b8fa49a16b710a9f3caf447cc22dd0b13f6b0b74098c40a162254e795e8ab5545b8ee790c2891c58a950852c8c3a48930daa72adaa1bc5396e8118b414057a9913d1d4954957a22e34e3e85a9d863bc3fb84db30d663dd552023fa16754948b91e4087fa4c5486a556ea12361cc935584fd1c93598bd6397e284934046ac2c50c556ead061a9c5599675408e21fd422dc558ea810ee7110261a84aa2f42054ec3428bf142b723e8bb0cf2a5)
(k 9 16 0x8f89f5b89f42d66a11ee8fa16a51de2049f5b97ead0a538b145b91f0c2b72fc6aacd5a2049352855c5d0d1b6205c285acccb509fc7797e3150b355662b4a51de85a8586851de27d4a629215f9173556627a811aa9526485ab44f542a55b9e446895c68992844493250e346ae947a554ad3689512a812841e98a611425e8c5128a19693dba9e44aa026d17a808898f8a12dcab4998b93398b32b44994e1dd2aa11425e91e7f0b7568995e8a724d426d04da9d7a29d015694517a369d5252554222499629cc2ad2a384d54c89b0e63fa9c8f8feab5e9a55146da55255088fd155a61b7853a5462a640cec32925b9b502584c2ad1564ac3692ba4c5d6e19caca568b9b4950ea49d2586a18a855a34628a73ca542ad8a385375e95b615044f6ea3862a3868a4de4a4552aa19cb1c52912508d32fc32902bd30cf20f4a11332fd7a61dd45e98b45248e117a508a1d28f46a97a85a03750ea62cb434942384711290bba8c52f65a791125e9b45098a4051e4f97e27cad8fe4c6294a508ad5e8a531440af4a12a8c331444b7a4050bba90b3168abd248992843aa4abd36dbce62f49515a4ce944c92a594995e9423d17a6d0bd628d73ddab2d132c68b724abd1e8da314d5968adc99cc469493552a2cc4aadd321cc49acc9196ea706b9251b9faad7a2f542694859795ed155b6f308478db3852155b146aacc5595abf1561573f53846a9dae102a72257e4faf4448ef2cd8a49b0d0a254d50febd2b4428ab23cd54a8952145b966611e57a2dd5ae11c2308bd315134112a599c45698e385ee2f6662f67aa19c8ab0b25ba248d15646a541856e6aa6461a84808d311e4f926c32dd0224d0b50ab62a8b))))
(br 99
(br 80
(br 74
(k 6 8 0x29c7f16ef70531b733538791fc30a4e3e384e77b9d4604c2384e60ff2b4b94f4ac51c1e4f012465986d5b8c7a6f07256ef3ed862ddcf15)
(k 9 18 0x30c5c987390db29e4e3992e30e72470cea0a5a4aeb29cdfc2dcb339a4e36d2e3de7317126558d7368fe1cf1f3bd0f0ab7be4ca9a029edbce645ca71cc53a8c7d9fe4e39d1f33d0d3662d20e4711f174b9540bcb3c28e78687390a44539695865a5a5212f67a204db4369a1a47f9c9e42dd4d348a2a08558ff410ce51196b09a57a30a5ed04c28a3393689dd3434ce61a61272524971e9492f461cb4f2525236519e41cf71b6a7448e10dacf0e140a9e7a36c6d808ab0f23854e41e02730d2a08f7738e648d2bb79845995a51d3d53a03270a76d99e973ad546d81d404c22253d9c90122426cbd34a826107f406de7309a8f8c3448bd30a5cab450c2146553a8b73e8c32dc450d21562f7919e3ed176196c23a2eb322e384699e8693867245ce7aceb4da4dc351464513f2564745d8630d6e30dce6d146558b345d6e3bca73ec53c5d862cdce55409071de7d88d0a8eacf02f16cb5cde0e1d4cf7d9374addec32468d95f9db9e93150c20dabd9e89c9b4469848a0f740cf461956892a8a72441871375093709492f461469b436ab2a48e740954eb25))
(br 92
(k 7 11 0x115434288da86de44c9393ad8c3aa1c499ceb30da768651b661dbcb298b3925d23711328a8c52df455e86d1145d6de750c336e5b15408619b67722a931dae748d84206de33e4eaa8c6e857162a8b211263b64e3ece7b7a72aaa8a36d8b41)
(k 9 16 0x80a5c61a8c384c239d22ab30287849246aa24d1e36e7ea71ce3cacc30d4633c935987dc0449a054e33d1522aa31269da9c4b8e14aaacc22ccf22ac7b9f6a748a64659411670a3ed0fa48b33c8615051a2ac19d5677156202ab22eb329cc245492691c2a2a6447dc2794a82aaac55dc4950b2b08b74a98438556254c34108b0ee731f6975597f214489332d371b68dd2417a541d52f2109f235b6bf093d1d9e3dddab348b144b8e1156539d495a089729c4b9943ed2e7513e95808a72564214e9712e952428d34853c04a34943f8e6950e64b8a73ee5a25c73136ab1e9d5024048d12e3991b3f9261cd2a5be8a25c4da8c399b7753aa04aa14e7092780a2451a64b1a8a929271ccea9b96e51a04da43cfb1b6918897da6c4a9969919e187811b855268db49c974e4c636e7ea70971e88b328671cc4b916694a8f739c4ba246da46693e8f72243a98a69469011944d9de751ef4549502ab1ee538a72ad1a3dd074a92727ea73dc9340880a6d32a3308fb1021d51b618817da9c9f18a2550212ec590a8cf2bd132738959d9455e873c5692565552776723f5327b2b0ee6a89b738674f4c315186448c339cea3ccb41d5078a94e6d2de398d55396f515da3ec77cb44db9e2b6109b1f67336dc50227e6d24e39d243cd34a68e741c99d345ecb4ea32dd4aba5a50d1ba4c547d975a68e7a48c396a54698fb5b9494da87458087d9b52d2e2408a7124809ce6d08289264808d26114e76a04eb751da1db753091f186e71870780a541b5cea4d54809db45a0867dd46a9ee3dd2abd0d3490c2779aa5d4a74acec6789b26673b78cf2252f2d1de3eede4b52f459086a9db3b13243a92354c39d9dc8acb4456e31f1da48ec20ff15b889b80b9d22ad)))
(br 81
(k 8 15 0x32daa5cc9c32e573728227e571f0db67c6c2e56e2e63efb0cf3b4db938b93150a246730f2e22e5423154a4b4a19089cc7e1a2e4a5316570714e24e755c8b32fdda47c1893e8525650c552715a50ce586244a52b4a167bbc2f5a52a8b72ceea2f4d5968bd17e4fc8cb33ec77c2c85a32cb0c5c68b70cf5e986ea204b3284952a8cb4ae5b813990d102ad32c5fb1455996bd0d385ae4859ceb3242658811857a2fccb628e733d0d59e0456a16658ef62865a057a2f57239ccf59e950a246acaf490a9485949908959f8cf2de56d53122f5022f6562f4b717a953169277d850d196524bd5996f530bd9094239ec235682b9938cb19f3313d49d375e8cb4a93e2f5670b16e2ae42fb1a62fe1642d3f2fc30acc4cb2d7a17ab742daa27d9f2b4b8e12e4b718aef254316569f15a50972b38a8ef142bd050d2646386667dace72f7)
(br 105
(br 86
(k 8 13 0xda3b9ccab12a458c23c93d2931536a046ba864ee16c31aa8090f9ba36bf10aa0ae4498931fd714087f266823b493508854888119f415c9412457eef10233cbf102b7604e62fc6a9dca19390b514fba589f4bc841fc3bcddde3bd176b917284429e53e4bc9f12a559fc47d028b0d29713e42d45409e56e214a2c046bc543993f3d5f921454a0cf5732b2021b68a294cf4294535d0f3b86794a8511643daa4294da29deae2aaa2d246d2ab210da815094712230bb5014548a8ea43d4242c2e760c2cf45455c065ab3)
(k 9 17 0x12125661aac558fe1852e4acf2b7087878b785acc4ad7e19f0b43d66991174888da82ef1b717a488ba44ef4a83aa464212477a42910ef48a9d3e404710e63ca6442a343991e9512b9189f235b65c521255da91598b30b285d0480916950c28d0d21fc21eaa59b888b25d214a91a710e618d0a9955b144a88125f170e6ef0e64bc8439c34246568b8a722e0e85aad864346127a2a8c34b046a0657154e445c42e2f15409074e61a7913d8b82aa0442d026d3a9c11dc9f8aa4a7321a4fa4a4aa5d6e36c40a2a7f25c4d8e64b98476a429116e38502790e64c8b74088143477e256d16e55aa90da28b73862a929b41ccda554aa9287f8aa3476a1a43481298709fd2f95a543984d36d025546355a1566a1051234c6a669236a1a5246d21404c94a4c545550d3ae454225b1722aef2aa6dd4c85a2b2b28a5089929e5a5e53d9d9b4d09422d7172cca3bbd322dcdb59545126d540d26c2293a11553aa064225c3a89a1cc973ba3e911b46d84db2841434ea2ac93388c336d0285b88d50c38d0da33d0aaa9d4a4b1419f854298b3da0ae408b109a642277413887f16e5fc7c42d2ecb4083fadc5bbb4216815bcf5422545996e1d5163f92f2106da4c95398934b9c432dda22cb7538fe25cea8110230cb39e8b325ceaa12a86da4c4fc7c6da4e2dcd245c61d2c38a5d272110b34861dc63e811023faea2a9da13eb79ea84f2186558cb86a84c08b32e68247c919b661d9459996edb89c40a726ddb0f16c3b46a349fd6621ea0bb4a2cf57e42d7245d868142886a9c8f0fe95256a1143210ef13e31b888f0d3611df71a491f4a97190b1455b2c8b93b33cb2165de36d0245d0b4fafc47a161cced16e76658ed5088ca56ed27acf2c30b42acd22a5))
(k 8 12 0x2fcb70a7adce6418bf99a6c5f96b27c40afd7a3556e9318a35477a43331aa832a6935b94efb1535e8c5908d723e160c63991f99926b795aac43d2124d7a5f98a5150f315f6494b5926ef216d710abf16ec5998953143fb5c40afe56b322e86a167d93f9590b16f2bb192f2845f98aa5242a285586adc4fd7a95aae662f4ab18a2f56e730955b94253a98812fc5ba9506284812952649485254993145ba8566cb)))))))))),
    (br 170
(br 144
(br 106
(k 7 12 0x1c45daa4ad19e8d14749976679842dce72932345dee2dcb59cebb29e8e28f23679172dc5db9c2dcc24ace2e199a745aa4e1c9c20c2bb2e4adc69032061ca0481903dc90a714e9d48395a674855485fc0c7bd5ccb91833d3a5296a7133a41d0aa9286b973d4448dee5262ec5)
(br 70
(k 6 10 0x10731441eae41e92cf0ea41d3d5398a44c50bad6e44d9f1715e67485a88539d454a967a08224ceac7166cf4e84162b848b869a0c9f538856798adb0ab8187bb4ccf508d333d8b5bd1bab8d33de930b)
(k 9 15 0x36c85b2c4fafcad9eec108a9508aad10a4a9575689339d6a750af33ccb4292a668855696b5108f3a90d18e755352b8d0c73a89b9d55a18e499d56b3d0c118e2d112451ae56d34aa32cc1197ad15e32c2b9519e65df50a32c31c8b951af4d4a86d98e690d2715a8c733c5b9762cd57679a45d99e710e25db04ea9d19617ce2184459750a0cb22e545d4a89f20eaf1b757448eac515f42d3a17433d0b5486750a247389339d72174e750cf4678e72166dafc5a39d0b22885b5e9a9d2a84fb9c5f92b526168bb3cbe97edb2360d2bb19e55b5c93a7dce40cad8bcf50a292cf19e668cd5bc2c618d32856e3359f1709b6698e185762acbb3dd82508cd26cc74eb9cea51d3316f1711b6687527666305eee719a54d6e61c2d2a81196818cf2fd0a15ecf27467a1495548f71773d3147b99e9d388cb30c9fa4edb15ba4b3e462dcab1766698aef126bf149bfb3e162750b19b3d3dccf19e1eebf41d1c2482ac938d216939c3b544867a053a22483a0c9d2dea23670326e7f26e99aae7abb21642d3a32ccfa88cf32e7a9f08920576558bb5b840aa2bb6184eaed9e757390717e67cf457a74c52166199e2fccf41d1c3bd86699576798a7519e3accf4ea6e33d729f18667ab62ea5)))
(br 147
(br 164
(k 7 11 0x51c70aec9baa65cc2c42efa6ab3c46bdc3ece736e664cd9e39ccf7b8cb1365fd351b55e169d19e5391b6b98d55c859cf972eaabe14ee1871733d0b18ee74d89f838a90e74cb5473a957f012562bcbf9d95327483b1dc263d9d09dc6f2462d6fc6ee69a5bd0b51ebe1d4b967bb47d8db42c7ddccee42d3636d0b958d542d7ec5)
(br 174
(k 7 12 0x38481b9ca8a7a4edb640d3b76a164f4a527aed36ca3b9f3ea31ce40e0254d618598f2166dc6c73ae67a3b50b1b676b2ca1b9ede63d77a3dec8194240c2edce579fc73a0657a8d4a3841febeed4a8af62895abc6d9c2cb28680b9dab8d2767693b40dc240473a76ed4a8ed39d6f2775151daa3858ac71ce7099e40dda39e0245e8e5bcdb6161757)
(br 194
(k 8 13 0x20685dbc4a8e7532069eaa2c727aa895142d2a155529d06b226021a53a42d0119e4519e593a867ae45fa750a187014a90b36d8a99103b7867c04c5a990b39e36224b7a0259266a94e87133c8b8a25910338aa572a519e215b6256cf36ce727a45edf814e84ec5cc72df3f808a10ef739d473a2e39d42a522e95c6a0463a2e7391754f1a1cf8d7b90345c8bbdccfb79031966bc5c9db6c81b9e661c30336ea2d51019d93d546be6795f4ec39edf81257515a92b18f8b54c9dc6c819577790363dbeea093532bf1b092c71b681b54a699eb915281c68b3ccd6f1b6a999f8d25650d453aed)
(k 9 14 0x11742c9db3c62b6c9d97231cc14495f33d3aed117808cf39cea42a649999e40cb3858a557c57f1b3f16fc6d4cef738e74edb639c60a764e9d4afa76a576a046789d6d8c72842ba243da75c21ed5710ee776850adc55e2e9db6c4399ee74086dd353b384995a867b6c45d9e4ed176da04859ce99137da8cb4eb850a36c99628db32c959de4ce2f9d0cf518db5a8cb2a6e799e1c738efab8cf36e663d17e27cbb6dc0c818bf2edce7f1b6276db7395eed5291715f81bb46da0645d5a54d7695ccc6d9ce41e7f51206708e173d1daaa9081739b6585c276880b0c31ebe9dbb4409dae7276db19a5ab84d23b4e1312bacdc8093b612a31bce90a39d1728e858c780d846c4a229cf7a18f78b8e780d4ca69337092b9dcdc8bc6faa40463a345ba646da949da9a1693aed14d3871a18471ba89d9c48b984e1c08bb3dc73d1f3a42b555295))))
(br 141
(k 8 12 0x9edf49bd1ca520e9fc8c629ae52a8e2ecb2a92fb166d791b3c4de7e40ea63ae9240499c8ca52fa95d1e2ed518a35ca19989d314cf9590159450a94d59c8c520e67c04a8ce483aee7629cd32ff33152c51aa52aeca89426998e5db3e46db176a1923679432a68e3be7a1d49d29c3ab3d322469bd4458dde54ccd471773d19a2735154b3d4a56d37152a8b3c225533324663d1daae71463149daec41b05b657caf15f95d1cdb2764993b57c1d8e15e5dc1c57976db679371424ad449ca6c4cebf432469990d9baa5ce1b6e71b64aa84cb11aaf6b93f4eca8d3c50dbc4995e4fcc79da1c545579dacc5092b4c6be9dd8c73a773777bb45a9866d8cb4b93b77933206c31d6ab5f94908d99976db30dae35c4c8a352afca4a6ebb7394f10a9bb5cad16656b34d327e9baed9f0b)
(br 139
(br 149
(k 6 10 0xafadd732f6cb41c66af7430a13a8cd468ab529ab751eeb093342eea4ce0ea1d8cb294a3853a6158a31dee31d9f390f7c68d332ef633cf76398957dd75d)
(k 9 20 0x12a5a952c72de24d529d182668b336d3b0d21654e021c53a1015a8cf6393b6f1d64ea5c70c0c36b34ea33465a744eae50a4057f54d2a1d6ab19ac7274b962a6459a1a51cc719a63d65862fd56524950d7549493a88f4ad353f1d7075b9392f685adc83d65476796f4050d6da3467986a38db8086daa449a75ae334c71ae85aac60b0ce713a66b3cea35c66b9cc32f6cf1aedb428c1334ad4aa04659ce6797e19e97186cd2a46199f398693d33c83c3465aac739d69db7880dbc32e02a94e6c232cc5292839d473c0539a99471d5395c95aa50ad4590257d434e4ad5286797ecb1aeaf5b85bb5db636ca196eafa3b542df03b18c75beae40e7e2dd071aed31b77b0ebbf8c783db66641d3f20675d5e8e34c5bc4d4950dee36ccd3dc3aa02c7152abb4d9e2947bb346aaa483dbd8b232c2224a4c1d3d584ea286e7809614f4bf6b8a1c0c54b9cbfd255a2c2a71970b404c51aecf9f8a72746ac04c5266cf9c9491569dc04cf56ec61a685dec69e3452602c72b685baebb371aa65cbfa4a765cd3d6596d16f6be04172a9b7e369a2fc5fd1e5cd576f19ec7356ea31aa95bd03b095329466eb4cb8c7a696f4deeb4919e6d94a6a85aa4d3b5baa6c617f0b1d66ddb46ddec6596e235538919681903b7d867e51cbdb16c7152a3d8477abf6f14754a92d5ab8c75d4add5c9e8a562d86bb31))
(br 149
(k 8 12 0x6255118733152bb1269db14a88b3ae93b32d52cf15f618b5d467633cd7498a9255424fd96ed1429d8c770b6c9d8cf54506998afb1cbf818a8b3cd78993b30ca183899c0c55a6667c1ceb708c76dc344fd496a8c71515fbdca1adf077693f524a497e83bb4a7aea83a92d530cdb5d86abdcbf41d8a5ecd30a39d942b2a92f71429da92b2c1c49a92fb67c8c6294f6593f2de9fcdd6e3344dd8abb17651d46c336dde2754f28e55bbcb09ef3f1ee65cdd7e13aaedecb52de5cabe4dd7f331df456b8698f751cecb2a76a127ecb5259f0b)
(br 145
(br 164
(k 7 9 0x9bdfcc597f59d6b9bafc41eda85b3c2fe6e65cbf7b97f2ff6d83d8c858e7436fe4dd0d4f880c346a9a662df475997375f8c0bdc9b9cf7b42d9f571ae5f53639d0b5f8eb568c6b84b73150bab89d33b816369b3f)
(k 8 15 0x1db0739c3b71e9f1da83afc76d3c809d67b8c37da0f6f1f63ef0a4ec8e1d6ca98b3c4cd8e62dce6b8c1202c72ee0e51cd72a3071539f4f96151c58f2642eaeb5b9cf72daa8c1ede4dd471c30735e9e264a526e55c2c83a6eed26ec32a2d55fc0c6b93e35e9e58ede41ce72729f28e83dbd4f1cecf638a12dea7b9cb7b2d67532767683aa7c67976b331d0231ce74a90331c6bc4c6798efbc28cf176e71cf0326e7dade4dd76b3276c7b88f7176d71ee73997371ae858c7738993159f0118232d656798efb54cfc818abd1d8e40c54ddac74cca7a86bb738e726347203572a74f6b880aa4abe14626c22eedf672077129f538393f4ccc72ed9edb27e53ca3a66d71aebf818c714a63aa451a7eed18f470bf5189963b3c5bca8cfd47419b6bb738c129c5fccc63b3c28cb5b18b7a968a99aee0e4dcbf35dd70d))
(k 7 11 0x3bc678cf51e7ea91ae3bd8f7128eabc34c09576b8a99fa065150d585deed1452cb6177c2caf9aa29b617798ee7147a29aa39cafa7ed7276a3aeec2db1b6638e742d360efb2c2cb2b9c2775aaebb6c242d5b31)))))))
(br 162
(br 133
(br 94
(k 9 17 0xcf98aa4991162048e20420d02a9988b91f4f65516f2a8bb54a94988ee1954647ea6b516e5497212e5f0a35dadc8b408d247c6bb0449956a923e95aed421362f8c145a045d9f499328779ce26d6e2d673508e72dcd2bb1de538875bb052a610a19586912b409542298434a6230a15763bc5b9848fa57535a58244d1f17f2b518a511b34a856a23ee7176db0aaa5b5d52ed1764ac0a3399568daecaa61039956bb2a94a1ed6a7d061a78f795a554228c95ad53218441a8ceb5c8834ac77bb4739b676ecc4b92b2e6b5e35952df855089b1b499228cf32985535119e40cfb9194f2eb470d74eee640e9ebb8f8c9aa54b3929f8816daec97d7626146a90ca528ef5a935518c8a89c2bb2d4c119ea91de7b946678a97d8b5b49736b16a51d53752de33cb75d9836195d944a8a525433994ba9374ae666ded477d944cd56266ab4a8ca6128e6b9ee29d533eccf2885d208d730a15761948b23e89aedd623c5596e6154cfb1b6cf13e184816b97e2059e6512b5b937a3a943b9ae7d99e8554919196ed2d36560889e541ccab208bb2aca20aed7509dc95a6f6923e95d4d6a890a395847d0a691de25cc2895d853aec91b3c77afd52c5)
(br 82
(k 7 11 0x2ce5bcac4e96b010db8f8bf25e565936a95b1a1b6bb42881a56bf4e8891b7011b72bc2a0436d76698cb224929529e47c47f1b4f5d91f5f575a3951569635bc40ecf2f2e76b23e67dd657212364dd6326f8d5d95ba3921568cb40c67b16629b6bb19ed395d745f96e47cb71cf6316e9be357634c77afe8e2069fc7d1b8091f23e9db3c69ade56a9)
(k 9 18 0x4dca7c84a3a7e9da669bc645d9af2317d4e96a5689f36ed76370a18a852744eab6e22852a33cd329ac132cbf54c7c7b89f36d761ae9d3171219f65b593b32c6bd96c32b045428db5a48fd4d822757236d2b448ef48c809af1f050f5cee64d61d5946a99732bc28e71a651c7c28ddf4f12e5d9572b908f72568fb04598c142a8442b146b9a6adae8ef176611af5328c6bae495ab66351fd49a94076ab0954739765fa146b97eb51b6c554bb47b8d733c7399e2b26c99add7627cb335c36d3abb608b72cd4228c37b3c391ae5ba24ed19f010c27d9214ad9e9d16e679b4439565d54835d2b548872ed95722fcd739c30b3d5a2ec8fc04678cf2fdb69d0fa33cdb19f4d4e8b78091460952ed142405525d2a8e71cea32caab23e5f9ce26d562fcbb67aa4308bb135da19ea9b2ae467ab4ca2ecbf176a11a6a9256508db5c82ed0edb23ecf1ae393b553652568fc04609b64acdb5f8beaec95d959e9d428ef2dcb298461a246d96e9d1b635e02a12025bab52a8111f33d52152bf2e4c38189d23e33d8a5baa4b89316bad5b62a7191af2346d662750316fcb92f89e5440ee22dc9fb3d522debb651a6818bf549765699)))
(br 145
(br 98
(k 6 9 0x1072d652dbc63aa47bd2c31cbf95ce48f91f7d91f758b37ba0c305397b8db4860e33cc77da7c255563dd3f9d94a3ddda277217086916e539848faa57abb)
(br 168
(k 8 13 0xeb1ae76b1cd322669a1430c95afd4628dd63dd1f638e13b5a70317a3edc273873b5daa1ce6ad1d4e39cdb998e71f6bd1662d0fb5e9846ba5765679374ad1376aa47d8bd34dee33d2bb191f3dd4fb897334f6d53e8f6f242838a693467a1552276714a8db33c839ce67aa4b91cead8e7619c42690b211ce67a854a20d33156db19e73a84ba89a36cc2a95e90727483a26a92e49ba0ea17689d1b63ed0aa925e54d4fbaa6640db6890a944a85c2bb)
(br 178
(k 7 10 0x5c489c34bfa56b08ed8692f98aa4818852ec958691328f0320633e273f435536d32a36ef647ce723ec333e1a3de571923e33ca99596db884eaeccf868b6c4e7eb720667883aeced868ed30c7bb3ee2d3)
(br 118
(k 6 11 0xa3cac54e0e98a276d18e3060e2845de15eee12c26da2639c6b9b6872ac839b6cf226838db81d37122b70314720dcf0d2073714281c7c83c4eda40d2b70aa447e06305ee47e26d3)
(k 8 14 0x60a0499142e10bd36d0d5da72b71aa86b4c56d7624ca71f6cf2385ea66bb1aaa72267db3efe35ce71cecf98aa45baae2571f498e118e951d6d55389996ebd38499952d55d8a3152c7142bb67984ab96eadada47e6640cfb27f1f27f335396f2db472073320f5b5d8e17b9132666daecc734cf7678b72325bb54b8b0c6bb845b9af331ae2968e354a599a9cb7ada384d50955eb6e8e41d3799907adaec254bd6abdc5e865308a944ca33dcd3bfb3f1a1ae2968ea705b57adb18ee1a3ab6bb3dc7b8fb7091b8c889af6dacfdaa24a7ac2ac91f53ee2585855c45d96e15ca8bb56d333de9a2eca9be8c72543de424cd2a7116e4aa24a39762de3e20f8599aa5aa18cb717f3b10e7bb9c5d8bb4cd52db2662a5335d8e7639eecf408b530a73c643558e4ad7ea913f5496ab74c8e732c9b0bb38899b9d02a90e75dadc5db854a9d)))))
(br 118
(br 144
(k 8 14 0x12b5c42a4bfe0ae2a8e34b5ae6a6895d6eba327131938fa575d27e95ed477993dcf141c6a259f722a57bbdb884ad7aadd7444e9f4dc68ef40c5d96f131a658ddf2bbeea464d1247d47b996354656327132a32bb393b46c77df551ad989257512268d96f95dd69f911938994fb88aebdd032b6aebbe561ee9dcac8dd3c7b99f135d91b25689aa489ad48fa85ae4ad0319f1356e14899032c67bc4d3e4bc3bdb71b0bd2d51254cef136b8a14dcbd27e97a6e8527e89ad4c55d877c4c8fc0d5b6d)
(br 141
(k 8 13 0x4dc4e98234d436d1166c6ca57ca5b08a1a8e3495aa257d07b68e1b0e4495877cdd77891de638ef86a043bd123bc892054a26d3a3bd5a3bc9b5457239cad1debb60dc4306fa50a762845d9febea88449443099c44a4dc215e671766b9f463a4d3662af48fa564af262572f81899bbd3b256a7cbd764ae978515e639074d8bb2bdde4bd37708af628a13bda75d2762ec9ca66ef679074ec55a77036388941d135854f1dea8cadb64dd1f44d036986f2669baaca3a1d2f25e31d078f9659591fa7b6dae56cd72726bc7c9993f5dcddcea9)
(k 9 14 0x13b38589127513124eda665d6e6dea2f71a62758f031466393f4ad5631d8632cc331c51996638c770d7c5f82fa3d8ea932eb4aa6d38190318acb18252b4dee27d031b773206618c6a393e4cdae8926785063518ab9f8b721d4b2b12b21f0a2ff3bd4ab5de4fd3b4ccc732c56b0dcf1f17a0d2bd5a8e7608c5578db21a9fabcc121ad3c9873af45695ec332c5995ad38187110a591965c983711de4d8efb892b4b70a8126e9f8ef26cb797c3430877add822d5420aaef12e7ba6d02bd5d851cd77794781cccc4b0b2d0b75ecc467cae9635cad2e64dac256cc46b9632b5a658cd751d655dcbc77af651da72bae85bbbc83b3c9fb5c6d8b736dae51d3f2b59e40dcf330d52975234ec22f7822c37b594b1d77221ce5edfc9f9cecfb68d72ecabd770a1f5472af83547132f19e27ed744845b5ceea789356c7cab92bb28d335c6bad4c5c6991586ea5fcd71a66ba146bad477b170a47d2bc4cb55313)))
(br 115
(k 9 15 0x1ee2b6a9bd84caa6da36ebf1314a4ed335b8d73849fa045fa95531f25a1fe3e35ca79991b2328dd1c386375b2628cccd7623699aecaf679137b8cf2ec46d4228445adcfa708bb175025515a539335da546399e47d335db54c22a69fc7c54c4e038d18e4ce3246d4710f1f23733549371971f464ada3e99c6dc20c76dc7c99c4c56c6c7ba67194c95f23ea946490a0647eba4cec2b4ea48fa377118244d3648445548999156f950a98f9338cb548fa3647cb7177192291f4650b7d4088daa5013842a63e2ee8f2111f5488daee325ba054a9d20e4bd31152afcce2652c5e9524ed335b9c24e5714fca6204e132dcc99c1c54afd4f8f91f4cc67ce4b0d1c7798f4febe17b8fb6aee364cd1f2736757633651479b8d5a7829576519873b27f5b17a6193f7d9966dd4c294bd5dcce3e36ca52f626266a92f44cd52a52663251d3314754ab49b8955489d285c25e854c7c4ecdd5b52aee3751)
(br 112
(br 141
(k 7 14 0x23c65986af14fa3a7ec727e6dafcd71966183fb0c9db6c4e58e5f9de93cb93713b392a6ad478c9a06db30e7e2f4b552c7c758db54d2e9c8db4ed53331424e8856998e16665cad3910a37b5cad54b3c6d92e4aebaa59533be72c51866b94f47ca16389d21cd72bec723e63cbc5fa3f471739593354e3f3f1538f90da3d3db6635653144492650d45de2ccbead6af3bdf6bb)
(k 9 16 0x3149912b4cad4ad206a518e819014789d2d4ad318c39f9b45098f449032dca5d645ba953a5bcd340ea24527e9593f294bbda94f14a712cf8f21c4e9aa6d13e779172236ca9e5cbb1b6a52a73fc29032eedb710b5819b6206af206b5318eac0c62bbd1e1b76f40e7e52a54778bb818bba98bb228612725dcac30d6c5dbec81d4d0e2079da69032a36d9baf463da62669fa74874ddf60d6cb25ec71f630aa6bb8192b25699aec99cfdd655d6d2678d25699d44c790f6577aa44fa066ba8e29f2f11242bbc9dbad7623ebb31a6553a5ad526357b03968d333c6392f5dc0c47cbf4dd7647d4aeb95c34be99e5f547126f75e8cf51d0d52991568bb33c9bab6f7da8ad18e7d9537b90315481a154a2f55a89206a98fe4994e3ec32a94855d99ea9a887ba8ebd28e47d76678aa6aaa48f8caad28e95a54868892eccf548e2a5c68cb3aca733c639472faa6a5f1f4de067daec419ae4ad9e2ed8e2ed82f74e8ca96438a569d1ee9530a2acba3ecf75ea2438a958b212ea3dd7a2f55a3dca39eebd2b76a1331f1ef2b12b33c692b5744ad12bdb294741ceb18299bdd3a273070b795bdd8b19))
(br 151
(k 9 14 0x5da84a6acaa92265ba748f854aed574723e5ed5f54c04638ef2dd7647daf332ca5b92b2de4252e9a2dca72c654aee8e5343bcb72a6268faee662ce8f913a7aeea2177132cca3c858abd0c5638d7998b718e69e3d4d16e9d8f91f868809aea98da642dd76544c58395e44e564eca92dc6996e34d6a54e3c2dd765796a54d345fa763e51d5718aa78d8a3cac8fd3e42a52ce595a6a88cb5498f4cca5d35b6575035e8b73142d6ca62b4c5bd676990361d46563ac81aed8e31c5b4d35dd1c5789f4ed5236d6f1f16e4e9475797b34d8f3320e2bb6d63b16260db5db1c40da66d9d6af18e6dafc89b5e3647cb51a65dae46d94ea91a657d6ba8e345b91f1b6a9a88b77ba744add6839eec590b54448bb5c845634534ca42d94a6a0f015488931d5a226b722683aa446d764ad8e7b95483a153a2a5076a869c4c7d9510d7c9d94d55362683aa53222646e66a90db89b1c3e9422dc8f8caa9126854486129aa9b286dc4ea2bb1f65b8896dabd7a5bc97236853dc409965ea1a36d338f8ef8da42bb1664eabc485f653486b4e264860e4852b77aa54acf)
(k 7 10 0x15118ea6b4c6393ec517627c95902bb638bd53aa49c869aee26b714e5fd6e4ac2f626bb6385dc4cb0c6d9e47d7f3f16e256bb62971b28c580989ad88fb548fa36a5a8c1c8d92b47d7623f654091f14d8f96b90aecb7cad4aef)))))))
(br 158
(br 98
(k 8 14 0x46c99a4eef3dc8dcbc9b90b36e6642d2e3dece3dd9645d5920eed1568dafa42e6f970e642d174b89daeeb4c641cc313ab72fa49e76db17aa496f46f0ab2b849bc2c55952236eab2bb70217e9391b77a0eed20e7db8493906db2a69bc2ed60e2d3156cd15e9d1b64ce161c5daa952cac6992149e16295b642d07b196721663216275c25bf0ab28db2e6eb81073708c7769276d8f785dac51a96569f0759735d2a63e968eb5798d3857da492722e42e3e47f2e46d1e49c713854b5d0caa4c84779b65e91b5293146e1652557575c381ca94346c8ba4e3ae36e1236ab8c1a497b0b18b46f025f712edba88bb1cc5ae44c90abd2eb492165e92f5297d76aa6cb4708a5e91f5a91f3ed3a5754a214a910af741dda1264eb84bd1524ea95b648490952ed0aa668ef54a943dca754af616bb)
(br 178
(k 9 17 0x51d6114b6da0640e5639c9dd74b4d24bd5c84e94b76cac769ced71de4e8ab4edb673aeede384e72f78b2565ddbc709d49597aa487154ad58e4ac85d1ca3a0f4b206a3d5efb1f2baa187b98f9720f8114b6070aa497a752c24cceb5ca146d9c2a497a54ad44cd3a4cd565a4b55ca9656574999d6a918e669d4204db566662e5d68513a23d7a70ad5ae40d57153312de63cae0262d575bd612b6a1b1e8f172762ec9217b5d6095d5c88d6688d30b494e92b1338593ad71c28fd1c97c045198ebb548bb22e9db6c7788bccca354b3c95b0c8b976e71426690b36d529922e2a4b2286028d0cf2ed52ed0a35d8bb51f524be02bd42895e14609176790b6194773d247596d5d917baaf4ea3ac679db2b25e5e8ed95d1c97c04a19c23bce24bd1f3fa6651d46bb5295752c8ba56591865f595708e152d2442d12508c1708b7ec6dabd12f45d7a39d4a39dc23bd2b76aa56b1b26645d032676f5f5564cd3a1de81b5c54d1c51aee362f497aa476ad58f19)
(br 90
(br 194
(k 8 13 0x15334cc71d76f13a46e1642ca25091b2d6a99570b5e83a9430b3dca9a9c60a75c22ac77c6c42ea63bd538ddfc558ef8de6c99ea5dad718e8da1662d7d54d1b7091b54db646c8da5ebd0d2e16b85a63f7d1de738ab6ddbc36e3f5313b7796fa98a1a4c6efe2a43490b8daf4a4952a5c6aec1a4ea275425491f27493c2d322e51f46ddaad1ee52863c7c5da75c22ad3323635a7475a5ebb6d855df61624ec71538faacafae4b5c6ddb2b13a3858e95927276e1256ed8d91b2ea5ba64498c71cd42bd19673a962f01)
(br 186
(k 8 13 0x277570eb4d307532c74705144982ab11254f6bd12369d97f55df44f98235d473486956b847b93e42c5ca37631ce70dfd7630cd3a390b95a9451cb737ac13a97d509b124edc89f36ae4d8a85da23e859d4c69b77d3834d4c8991640e942b952d24808c09b54d7090117e6b945da39c6d9a665ed44f9763b65680df47ba37610db38ae54aa92422ee3e52d3b4cca3d4c99d851e22442d1242e8f1f121a3c5c85cad560eaed39c76a9b1f17f3ac84c091f176393b42c6ba8f1f277214ac99a43179b94709b28f0b11eef0e8e742eda35ea289216a3a64188bb1090b4ecb2a90fe3a8e78f91747a8636bd)
(k 9 14 0x1d1584be8932dcea28e8d9d582274be9d5434910b1c6fa1a53b212a44e903202e72364eb6c8dc2e9246d529913244889ac8b736fa223d1b2068db9c49d76db2b656e6e23d1fa988fa25570b2365492750b86fa21cc121449dce8598d6da24634d245d12a124870c9c5dc6c23e4e2ee37b1b0af420685c05124ad324ad47509570cb534dd89107b18d346e8e95df6421a4992e69236d0124293a377d584b954a94619b618669893609d49397f8fdf5c25a46391f817688dbb48dd1c5398e55adc8da1428a943994735cb242d193285951d0ac111726f1bb68e742ea22ed478ca24809b645d3785a644de0651e3e54e3626f4711bb4c062ea15e8e718e81e0c5dcec1d58f4d181448e2ab12e2ecb7348addf58235cbeb053a1a55ae109f3a8756082151c85ea51242cb710b3aea542bd2c66d9431b670df4ade2438da5765bd371b62e5a77d15f69a390b95a9642404db17680b9c8dad655e6f0b1266d98185a642fcc73692b4cb844ad1bbeb02b08d331ce26a48ddf5814493b0b2bd1aeab42bb4769274dc38c7d7636cd3a38d34f8ed2fd17958e780a9553b5)))
(br 82
(br 194
(k 7 12 0x61d4c8fdbc47d565caa629e97da4a34ce3647c8f9736f267531ce49ce7b493b51a671bbf873dbcb954c859c25465f1bc6aec558a18d82ac848ba148db36fe0aaa1102cdc6ab4b5a5e768db384bba2f1b20f8b2d266df55646ceba98a11542ea1485aa57232c9db6c44b853b2b1332764e3de2e2ec9d33497aa63701)
(br 186
(k 8 14 0x2dcbf206cb2a68caec699467591b5da144eda646d76552364ad018bb342ad6e2b59e5c8975f8ab286d31ce8dafc8da7651ea6db5d8bb4ad963dca3a56d32a895abc67871768ab6daed0b2108bcada64add62ccdb5d89ba2e7696495946758ab5da048ba57612e50a256af1da708e14ed7b3adb6bb0eb02b2c92146312568166d745190247d177588da0576206a312e8bbac2ae421b6ab8f90b38636bb31a8da8e958d2af248694c44b8595da042c9448bc050abd13b699d65d8cb2bcd22ece7508bb5c8a33ac9b93b8d8ef3863ebb2a9073b48fa4f0b1a717428e766d248ca3642c85d8d3e42d1f23f1b45c5f96e66a0c5ca7e8e17a57d570b0ab5f966ed19f179587baacb723e9db6c93a3e48519b18ab46efea3b9c13502484e2ed21628e362accae15d92b32d1b24e3dcb799c5e02a9)
(k 8 14 0x5d9a422dce8128f2123e69d248b88f93a42a914675885cada61c27f112a33ad7639ceb2c28da5e46e1670885e34b7af7a96daec2edc2508db38abc921ef211374fa570b2168c9378daed535d1720b2514057a4dd861770b6793b24e85a5e592ba55efab0ea5016d85927c99cac67ab5018b9330abbfc84f7102819eea32425eabc028b280aa5ce850db8ba1651c9f7389f13ef7256af678811c2cf0e2978a770b6d762ed4924e8d8b74ae6675aa45da572165a742cc819fc8fa8d57ae95313ee129a32c8daeec64f903a3b9d1790917103a3b9e9239c7ba2f2b19f471969f40552cd)))
(k 9 16 0x58c61a1647dce76ab476a8463881818eb2edc254d1b85a2e28c55bb42edce76a0423dc20c5daad1da8d6090345d4233c8d182e75cc844696e34ccd206739b4c68c32ddc26118e5d9a4669c299568eb16ec72da61102555088fa570b256ed24293b9ca1093ec5da70ab48f8a18ba358240c511a6933acd8a56ed27685a36e75cd249b8c363863c0e424ae3e184bb8d88123eeb12723e610a2494091b44aecb0a3e57e56c1858c75bc63bbc5d98f491766384931d1321176b7c7ca1c6dce40cc711a31d132126ea394763c7c39d771b7089f15aa3b0481b0246d1e73b1e2ebd1c173949117a4b0c8bb3c5fe42e73a8a4b0ca4b3c54982e71d6dbbe8812566baac478cd30d5717152cf2762cb6d1a1d46daa5322e50123e9588faec77cacea2eca95692780a04a98eb4ae3e9317e7b95247d824851b1d6ad5dd1c8db6c5489fc0860d1c3ab5d0147c5c5fd022ee8e58d475687bc5e02e75e92140c6922446d895d9ee236bb34912bd0bb40a848f93754e421ccab95b045591a1c8595e8438f420ab50140828aae1c92746d7a5919eadbe85dc6ec2a976a14859ce45cc72ad1254d1b19e0e616185ce8108131cc260bb55a3aca9b04638eb8592773a04638da07582895e85dbb463b9d723dc49d7ae707f5ec5c8b8bb46caae1508b9204639b440a56cd4c8d72577d18b85b0c54a563362e46d2b97b3c236a9176b9229532e4ba165a9beb6c9093e28d5a48459b0490b3490aa5ae80b9c45c7f28dae42cdb95a029911f45ea6404bb176db2172f45c6bb9e36202e745c46d022ed270b558d71ef2b5caf41a46da84619a6ad176c12d6ad8bb40afaa98d92b23e95c6c95df55655d1f4652ba9bb50b85)))))
(br 166
(br 106
(br 90
(k 7 12 0x1ee5913a7509332aa4328453a8869d48210642b913e2a29f7b87525a8190354a7dda6148f93f214e9c111571232a88f741d194ec84a8a470d12d768eda8acaa95d9c4819ae45ee207e4d0db43955524cc81a7ebb5e8e735c8bce61a5448687321db63f1524bee2552066b30c4dae2868378fc439546b54b5c8b91f899b586ce4a25c48fc3491a5e3dd062ac876baa4e289)
(br 84
(br 156
(k 6 8 0x63481abb851334edb439eea45f1a40d3b1931a4cd27c2a320c29db6c4cdaa2e44d758cadb372bb0d)
(k 8 13 0x4bd23089639072244e913718f907678a576a7c8f9ee47ccfb28cf18f1f16f334e91f11a5971a4ec8ea2266bd266c727e36e66b7448c72048916e9576b5c2888720e24dd659074379353a4cc91d4448ea265106a510747e426393b75a669d388c69ee35d8d4ec8c3df1a40cf74ecbc7ba0eed408819b6a324e1cd2d3292310edb2a8874eb1c40cca47d4a7f1cf334486b19452a243fa62311757693a4cd12711ce18ce60f445439852abb24634d9e1d78d1d69d2263e48ceba88309c38d18e75a7475d448999913225daad))
(k 9 16 0x33cf725e2ad123dc3a92e57966712252a1f572bb2ba3851757448dc246e357a39d1713f8f8e134e4650e2f8d23e2dca753e462be2f754ac042dd1247c518e6894a9733925e90a2e20ec718e57c0d211a717ba8812f48fd75216548cdd44ce171a47d2196ab45d9461845998e51c045389b206a391a2e75408c73855a2ec5d9a67d2b48d5c840d76810935d9c4116e75d8bb69a254a5531a2ac7da9c26eeaaeaec5da5d1229c4d89b97aed0215657c04d71da91aba36c4dc8f1abb34247cea2c94f2a31f45e021771fae8ab29c6daecf7186a310ed3c6a5a8923e768f73b491c06ea31c81a3ebbc6a5a814a844aec7b9cf630819c4815de3481ce54a2028faba40f1a96a045d5762ea814058e69a255a1c4c697a7d235724929e568c72cf0a49eba4052a2024d9aec709b5fbdceb1ee48489b1d03979b641c6dadc7ba67271ee81a6e46bb408f70fa40b1ccf1eebf4c9430cfc9f03850bb0ed7447cf74f899abdae3dcb9c7c4fa470722681c6577210b7638f71ee81cbcdb243235da044058e579691233e936c71ce91c85335da54e22ec5da3e4516463870884ad40420ce48a10519404b3852062eeba3df0a8120663dc45b8db5da55129d)))
(br 90
(k 9 19 0x4e4a50a15ee34528adb6e72568e72f45e932dbc6a2442ccb388b70b76b9c53218f1f42dc29d24269b1a44e5a52c36edf7f2a72d21a21b6f54eff810ef89a338d5d88f9c438a66bbb88b7dfcb793a22556639dc32956a32deb091fa9cb4b0a7e5bd27a9e3454d5f8f953ada9e31e8649d21286da70953816b8ab1c250953811438d56bb413adb42dae4fd5a5c4c321a83b9c285769f1a61c5cf3952873b6d0b25e99216a90beb5d12410e78fa857a35ccb0e2b921aa924ea17684cc7d9d133ad70d44898716a4a14a9132ec448a22ce370a42ca19731f466e24649d226a1a244fb048f8ef4657647d3e7113a47a864214469a248fa3263539289c55230c86843c7d27464e2206adb6c5cb0e429890d50aec6d8e2435869f15236ca93894339528a112a3ee34c6a2e968ab31e4223cc711ed75096335d82750a185d4463889bb4f72a70b6b8e7226db2330b5da257a2a29d22e39dae30d5b1f3dc34cdb4f9376b95156c2d320e2950694a85ea3c9b8d095348c71766990a742694a4a9423dc654cd45c3b514229552484c123ea1312b4a949922e73e8450b12286938d3a985294388d2e14e8285b63dcdb2a70b5eaec3927bdb5192a57ad72b5122a68c9215f5df0b1ae47d435eb9c54e164654a35d7adb30ae1a8e548b9722f499a4a3230d211ee0b3b585a649ca2e30e4685af4ea464b8a648589bc2c8fa1649b6af51238255d4c8fa86c72e49c9274cea647d8e54e6e5cdb4c6b73490e26395319769670e736ea648d8f1f24e4dcdbbf8edcda736d18719a8dd44c8ed818ed42dde47cbb6da9247c8bdfd6914342d1948efe4c72ab4aac6d92a45ee2a4a76de22e89dfc36e3e919dcd3e5470da58e45c5be3e22dc41cd2476aa5724fcd725a99aeec365)
(br 178
(k 8 18 0x18465a748fa164cd965f97645d9ea923e5db048bb3447d8245d1f33d526688910246b043062e91aa4cd558a945d494edbc709da2a62639e328b8b3b6ced33ce723e7399f1346517272a8c8f1636ced48c4ec6480c5edec71da85a4635e2ea4876e2d8e42d1748edeb925e48d3312f70aed3b0d089b5c99cff1a26470af4686268baa65b610e18f9018b9075ec96da55722f331b67391f386268c9398b91f4cced91b1f1623d011cec7274998db468c75ec5c63aea50da9c699a42d3b2313a5dc66de2ec709029d8688b9339fe34809432a6468bcb6c2952c2b191f0b98fe357645cb99c91f4e447ede5c913b0e34b7a625cdd5523dc5fa7c42db64cdc22670d38aec6dce53a2df035859aa531a19ad740460b0c96af62e31cc6af44ea95ce35c4e9576f23eb922f61858c71245d98e9d18eb0b359e75)
(br 186
(k 9 14 0x1331f19b0126f3316d63a922f642cf0c1908ef4855a4693225ca312740912bb292c15ec2c5d98247cdab056e4c4de40c4db1e464cb9c698a4b0d8235d425251a52440b353225c47a3e679eec723ea4b057b170a34dc93b1d02448a4b1c5d98e4dcc730a046158e8956942266bb24ec75c9274848fae38524f4960bb470a66918bb6d8bb2a5da23e7523f514045d952ed4797322691db5494655618235d7b0b266db14f5dbb50223f171015eb9c99b848fa4eed0bb8fa663853345e0249c47f6aa976d4d8e48cdb40469976ed2a2c698d7693380a3c919b676a04285a65797639d9a404bb54aac9191f99923466a245ca7c8e0215b072a5dac7c587ba464eea229f2380891af48fa4ea976b1c48c40e4eed63e3448d5a6b8a7c8e03570c1b19ae2f5235dc845b63e6369248e6333b78fb4cc40d8649d235ec2c5488fc057ae711f31e02e116e8590199c5cb68811855a2ed426d552ed9ba549c91914699aeea62eceb34ede2ed315c9194e47ba2f019b847ea65caec2ed025cab5391c24084d19e69d091f3b7731937240ca106976b4cafc6d253124834ea65ca6e9f2268f90246533559729baecc2ce454e3e19e65d4ca7aad37919538bc05524dc77927a9e15190eb315259aa5)
(br 82
(br 202
(k 7 11 0xcf3acb49234c549c6aec52542ad2d24dc81c6c043dda11375dd46ba58c98ac25faec5dab71a4915142eba58d4917244aa2bb2a6a49338bc071aa90f7b19171b6bf80838b9d0b38449ce250d02db5da74a1a921d5634f89d225765691742e02cd)
(k 7 14 0x18d31aa917e9d31acd0714e99b71093d4ea24bc97a4f51ae89b2a47d8a4b2e166da0491899b9d9641d9e47db6710896db853a1029d6693f44c9091f3ed3b6f14393a67530cf93d844eae71abb2c297923ab90b57e661b70d2478d071cea74cda8c04508b920492226ba484a12028166ab4ad8db45e1a56d6f2e71a1b689ae8fb66899b9d013853b39))
(br 202
(k 7 10 0x31a5523e99cb480b343de0222501468ad3358618481c057b170555756e154c19190147d32e716e23d860aa60e3430d757a4cc2c8091fae9239688fb1c8f9136f16f91a175326761c68874eb6c7b98d16e9d6b95a36c4799b230aa66c7e02e1)
(k 8 12 0x4cd572afab22691a16a3176fb27e182bd739018b9012b491a069d25aa9768f727f017088bce4d71b6bb4cc30aba385467dc044e952edc5b1c93a724e51f13b23cf885c7c9fc8ca7c9f1a36c5db9d1724ee127e91bb58e4051948c7bc9ef63031f59d49ab95f31b4923f5b99d4c739a96ba722f723808c735c5da049c982e14e90b3859a6a5534e501ae9232a77338280a0e7dd6cbba4e54f02b8d2485a465ae4f4323e55e463bcf793d3c49d7719c6dbc76869c8e023bd174fc5fe273320e859ef27c690b3b6bb61)))))))
(br 150
(br 106
(br 178
(k 7 11 0xb918a992562d45d96f1e4fec643a2431eda812068b8922053a092815ea541467540875aed120febb20469a252a15e854c943136a1a15730d0ca1c4a34a881248813523925ec5322713850a56d914c53b5d1b6aea569f8a3d9d2b4fe4640d2b28e95d9c44a56b78f93935c6dcae2e2544c8ba3dd2a610fe429345d88781a261aa9)
(br 186
(k 7 11 0x58782810e29523f211ce21d0239d934c931584993ae848b8e24c9032544a9c4b9264ea45d57256cf4cc91b234730e3491a2e4a8eb4c9333dd52c528647e2e7391f7091723e8ba578f2d91324f47b18952a4e24ac63b84e743a2495ace12ab3caf4e41f1644cd3a1c54b3d3bc8867aa45ca0692256aec4ec2ed)
(br 202
(k 8 12 0x1172e4d8c3433ec7c10e7a3da4b19c38117b59262acada4a96d568b34c94320e4cdb486e0497da4c3a1049b68973888139d724c96950cc093349268e145ca1da58130e34565ae5ed67a3a5647d432bb7f2de8fa86d74ac56edaace371e2d4bb1ae5daa4e250ca1d1c89a1acfb18e728ef7152bb29c7db3d0e891431769516e5dd74e219e485769b17687176eb40903575322051f16e95448bb2566596ef722698a56cf302acccd529d)
(br 234
(k 7 12 0x99963add84a4a8eadda456e1a56f5215240e3c8b902871c29d2f6a1d6c6b97733b09272b761a4e344a94e2050d1025c9338d3a82e646a962883a078f58ca3c5c99a8ee717654b85121c426d76811ae48e8e99aa53b6d117549172658a4ad5b25e8bd1c8baa71f4e94723ea3b9cbfa8ee1448b92a4cba4f915a495a0e81e9c89d4ddb5d)
(br 218
(k 8 13 0xf751c6da8e7088bbdc62d6d474493b256e14e890aa4892e5db9123e58ddaa3e048b9616cda6266865cd6193e842a58a48470aa44cd6e814e8cba5670d74b99138122695da4b220471224c51dad31ee8fc9c54a3ee11095b4cd5b9d31e247731c35b32343a994354ed224f7f56eb2705270be8b95345d163dd6ea9b0e345d94e264a9d0839d36b926424ebb40972bd20eb0961c4b43c13a91f20fc11172dd8e47e66a94e8992f445a0ea96292322e59e4693c1c9c93f999174beb71324670d0d136d)
(k 8 13 0x4ce844ea0447c40b1c83ccd3a40c5de4c8b2dd1236d8aa91174e98b4913223ea92dab4e9c99d853a1c4a9628a962dda4ac28932685530d44e74b68bb0713aa2440ae45aa661a5bd5322e76d8444d646469f812a6ada6669d0dc090dace4c9191276a2c45cc27693f4ad12b7548a1aa7915a6420829d0594ea64569434e9da81a4e347b889bdc95d1d5b1cf1f4e9475bd8a45c51e2fa123f814485da748923e89aa436ae5db5d))))))
(br 98
(k 8 11 0xf722663d4c89a3c31e5656d1f48dee31e0e41cf789aac3692344d52b90eb3a8479d50a30a692424f8f72ba6922eb5654e85d89f246ab95e14458f7638f7a9c8495a26b2d7512e12a6429391d657a1463a54d2176ab23d1244d2f1b67dc8c6dc5d523ac511ee851b642aa572bd22e6d9c21ad0118eb7d7489a2e9516167aa6ca58d0151c2762eb716e809c5a4913aeb844e99aa492354b3c8a114708eb8bd24953a91712b6daa57a99)
(br 178
(k 9 14 0x10333c5eb84e71526794f73c4ca399f17206769ce40d3a1cf033bc80b6d2b8997f51e2e40d17918e125f8f1c273a746d9cf132fea3c5ca3a87236388fa04bd3b5738b2fe6d95f2a455af5c24cd4b739392765ecc467aff2b23f0753e2e2a55714333d5299286ed16ea1af6476f15e185762bd1209260a257a26d023853251c40b3cb599e49b84b18cf44af5522ecb58efa3b0477a8449aa45d9ce274afaa59e8118670a0239d529917639d01b6875a66bb28dc239c77a2552bd428f7102c31a62eedacf19e4e8f731d322057ae71034e8a32257a3ad42e13a8db2248b9ce39eda8118654a652b0d0ed17681c28e736c63b857a63c9d2cc39cb651aae851ce6d9dab55498d2a4d5b6ce74a81d03b43186b7186d30cf9fdb46d9137698f2f6852d57aa99182dd76e136c819522a5762edeee713a3bd522ecea2ed2b42b3e1a2fef709d32b3e2f61)
(br 186
(k 8 13 0x1ce992541682d4c9c3951a1584ab4a8a9b9c54a3cab24e5b8e731e469523e738e791ad60239c70a76ab0a280a3c3de4614ba9c04bb73ad47b88131dce47e469544af4b7913409474c9072debd2659e3dc93b1c4d9de8f23e26d7a47c9f5b99e8118e6794931d6e998b8b551c56adcc118e479de5ba24b914647c855d94760947669335c8c745cb356a0466a92997391f0bb8fe35011038fa8e2431fb7ac28f142614b247e9247c5b28f63142875ea42c7709d4125124ac54cc2bb4084aec2816088f2045daad421f449cbba4ac2815c85918e691c4c289ba4ae41b47147972a12a66397238aa4a99274858e1d556895a8e73dc8fac28f23e9191fa9923b0aac585823dd420f50154a050a2bc4d9de8122454e0247cafa76c723ce2b531a44caf558f7b0a84479a6226ab5d93b63aa52aed)
(br 90
(br 202
(k 6 8 0xa396d80b9cdb18673a0223d23153809595d903a3b9d12bd2da47ea6049b69d71a5a6021b7851b7490d238c853ae1)
(k 8 11 0x6511f509530124222a74499124e881b1c63a92e707591b0e0299133348a12a60263c2ef1ee71ce8744af48192b2af1630d8b5c97f113692e6de23f7f24695d0c7bd245dda6a61ae892e469c8ec2ed2c25a5591893ad4cc0ae7065a5859d91f484b0ab2a95588f17f1f4048f93a8091376e14a9b5b21202a97091f6b461985708c7739d532164a90e11576154943011365594e6088fb8517509d445c5da4ee7b690154a257bb5))
(k 8 11 0x16d20569267610e1c7932891027388b8a373a04993a91744e844e63e7b845ca84faecea4cd2b4c92f36ce740a742ae4635cbfb592644d07678af1a6a12dea9aa5b65a4a32bc4ca74ad31e708b32f5022f532a973c045d891aac6b99e9db786ba02a918954c8ec235d2b266a9a9bb4308e736e0239d124cc809dec318e7b89f2b71a57cc780b9c8fa02db408ad1d4890eb014c81fcc21d103890ab389029d2a655a842ddae1458ea97683ed0791b0c4d9a966953202c756b9c50b6c7391f2acc0923b6c34c25a5278081d5b512bd11e335ce6da672a95))))))
(br 174
(br 98
(br 133
(k 7 12 0x47cab91f47dbc8faae939315592147d4c28e56a397680cdca39771b12e5d9572436f5588f47ea633e3627d2b2ee6e651ee1ee75915654c8eb36d1a33c959767152a743051a4dd2b1ee8d9b6f649ca3aad1b20337518611c6d251d01ab9474bdd77d1478d97b8b8ab4dc9da8e562eb7b13369132a355e4f61)
(k 9 15 0x63cac6aaec75ce495c4c809079cc6d21256b7aa327236b08932155646cbb5e854c6d4a27493aa48db1d321a4931ee639c4aba42a522663a647b98ebd6792b36c3ad76c72fa63a6f1320f271d66dc6c7b8c72be0e5c9a746d53216acbc638937591b31d9e5245cce49da732b405b6256eb618eb2ae63b3c9da5680b6c32cdb6389375add3244c80a56db0ab38adc6d9d7476a84addeaf2368999690aa44ed0e56d43b1a424ae0e257137bb1c95af6eb5e84faa47bcc43dcfe759c4548cb4fc854b172b6a495e4ed1a5291313f3720f27302a4caf2a08a80e54a5c29171b683c6eca20e41d27c5b1c95a2e31e4e45e336f326959274bea29dc6c41e429ca4e1d6af3be57532b67b921b68f78c91b80cdf6a275072276b2d66f1d7471767d9d67126463a25aa147e0883c6cc4c5f523dd17c28db8ca932b11b30753392368ccdc2cdeea3c9efa5f4bd22e75a74e29f4779ee951d68d1ee66a6495a4e8928e93b06c2e111f6394e4ec8fb2c6393b35642938c78fcadee4e5472a72b25632c84a9a565cc9c31d51958a94dd439c8a35dc6dde46d3b17695d4d3715ed5152b98988f8a98dce4a1d1c54c048da3f2b13b51ad263aee0eed))
(br 106
(br 118
(k 7 10 0x4d8e6bb1361454e59a5441d764adee2fda6a510363ab45b8c75d8d74e8f72ec9d529c46396e31d3a0c363c0d5a890bb958e78f8db83890abc97acc90a76bb899072bcb326ebb8daa41451a39cda0aabb2568daa5021fce2b9)
(br 151
(k 8 12 0xbeaa4679764adefb90b78f97bad85f2ddef9d1564ca145b94e1c45cc7d5b5d91367e349d8bbad8a933e8e4ad3720665d0d2745dee2fc63976a91f689adc5d997438fa7467859aed2a1c5725e8bb28640a54bd11ab92485d9a77b5a47bd5ceb4291f3dc4dae6388946791f4a91a5e9855244d1f2568dd7c2fe3f434ed9439cbd2275b5d85bb4c2dcfebb16ea190e39cd79bb1c50d8e9d8f90734cc76785d97b1f1971749dee8909bc0ef65ef1a30cbd7593b5ac8f0febb39d8e41c52a0641d3a7130aceaa440d0ab99092b3acfb1cf378d85dd0e4f51)
(k 8 13 0x3ac4ece50123e8da4ebb10227da636c4a96e715792734cc0a9e8e5ecc711e34e02b29fca70fe5b8a76992e31d52891436396e9d8f8b92a459626d36792b17a811969c8af95adc95ac6a551def170af33cbb4ec4ece63641d131527db3c9fa2ef71eebb95833c95bdcc22ed2b38a74819ee2ed5351908cf564c199f6b1aeb719f6f13a44bdc81a934720ec6903a1d464ee10af1c2bb4ec50d5b5d94f398d95f17663d0c5195b50e722266e31e76a91769f97b9bade3e50d8d059a54ad408c74cc0431cf740952405329d0415d99e40deea38bb31e3e8931e4ee6e3dcc7a1d464e15b012368fd966251d4323f8d0f74091f54a741771b548bd5cd4642e7)))
(br 178
(k 9 17 0x21ac1286bf2e501182c325e6db3c5f9830b216678615c90b39c4058ecf54a64558cf42c926091f42ea230632236e723663c5c6dc2d52bd22e45c55c2c3fb9d8247d7242d9a226db11f6dc5c8fb9c47d564ee370b54a042bc6918e869c53a46c3dd02712868da35822348da0572ed26239e7e22e8128f8717a509fc95a8ef6ab895a84c1276bdb48e145ca3c2dd64e4b4cac85cc49593b45ef6ab92bb49d71bc588146cc121651e36a910260a74ac9525a48d953494653102f15391de85a264ae322570b4e8db182ed276bd38637a9be91f11b958db8fa2e47d2b45cfe47d1b24dec97d5c51e568b8db3b4bd8fda48b9c246e16ebb791f22e76cac8f8bb2565d96c49bd8e1334c1b4aaf2f868c330433e56990bb6d94373a0467af5728521646e763b48f9ee859438bdec7b91b45c7bc2cfe092ed1970b51e349dbac3bcf770a2e3de176995854cac85a32bb176759032ece29d17654ae4d48f72ef1a33d47226bbbd92b40ed2abc34b4a1a36e3e2f72b8b9578cdbcb48a95268e2164eda5771b978a313a9f13a46cedbd93f36d46274f7b4cac769b60e4ed5597228e36bb98897a564ad438b96f8caac70a74bda3e2ed4675c6c46d17389a950ae672a523e5da3255e624651f23f8b63969257171ce4e51e40d8e39d3b1f17681c66de23f2f38480c5c98b9c2ee630b17a2ed42126c74e8a1b1d52ed8d84653e47dae5dcbc7b8f77691f6dcae1a95)
(br 82
(br 194
(k 7 12 0x47ced13b2f2362e4a7939692b68dc84eb9791b24e85a5f512be226db979c29d2428dbb6fe0eda1c9c85c7cada86b0a372fc6aec679ee486162432f1570bd08b7b3f1a4ecc6c2c86a36e1a887136c33ce233cf740c2c7bc5c1c59ee14e8d30855d9fc1c481d48712771aa310a3dd5632d3a8dc85db2b1c22172b19f8d44875a846797321a8ab4c79ee39d0e1ce55508e2276db146e7386a236d3b39)
(k 8 15 0x28481142710715d871579077b92495a92264e1d48e7b0b34679764c616a90e75d8db67a162edee28c8b35275aecaa1cebb242cf1770b1c2f74292122e73bdcd4c2d5241c95895df50a42d52ab2b685c6c4bd764bd9a54c379239c569548525ecd10b9baa48b96185cac5dab646e16585ef63d08bb13e5df045da561c2bb2a91746d9a4ad53a924e8bd871a8919e85917152db0a95db9d0213b5db6d1728e5dc2ce20db57996892647b9c5c29d0a32a4659c4b3aff21256a1858becbdb64dd272fe27e86b3943085525cc84d4a85ce2748de748da56093374eea5c3512569c9612de73bdc959d70bda91f46cb7aa7911ee58d2b85d87423dc90b4c38aec389124dd0246ec2850a35d919579245da7247cfe47d1b2567fbdaae47c5fc654990aa5da256ab2fe8fd4cb912b9b9375ee379d26e26f2173c66a375))
(k 9 14 0x1325908ead4e44defa4c94715773a16a926e7bb857a89055adb0b242e75e97b485c35110249ccf24ee70ff1726ee15ec0434902176692245da057a55c5fc848fa937d237611ae4dd7e1b4f75ea05524ac8d1215da05424ad5726f2160bb4859ee35d12436023529d54501ca92b2922ecd29d546fa4ac892579513aa8df422c05322e45cb5c8bab45d8a93dd9e47cf7ca852616cf352db1196bb9efa9d19e6d9cecac050242cb4b428910b51939bdd448b8a94790b55875c2c73aa503015e85b157212429396f5d9274855b7f0cf54e4e50d1b9096f1a76955e5ed713a19e9d1eec117e67aa6422cca92f469ab54634c4ebdc8dbbef72b24e33e570176e1444a0247db663456a255116f01858639eeb7182db11f4e92715b1f3dd1231e02e740830a02e719b0b4c94723e8be3446d76ad8498f9ee4de1689055938b78ba17010f7449422ee166dd457a48527182b093b0b1124ebdc30e3618d13959592756193c05c239c409330b073e55021830b468e722ef726e5dc2d7a890ad4c9c25b50b5ed4449dc22072a18f2718f1718ee142d7b01121348c74493b2ed0206e73b1cbb1ae698b5615481558e692da8909b63a057a2f70150bb6ea1ce5b9ee812164ce8436d028910b40c04449ee4ae026d53239cdb2570140e542570bc68e7272f742d1242cc7a891f2a663c9c63c6e02bd2564ec65a057631c89232815e91b2372b508349845da055a2ac55aec8da76c754bb70a95)))))
(br 134
(br 178
(k 9 18 0x9faaf1f1ae2c77b23ea3b68bb55da6a1c8c1c5232cdae1c31f287135dccc9991730ef628e872b2369f8c1918bb1b65de3c6797f5d9c451d525dd8c8ca26b39998f58c77acca39ae44d1f5da567f077b3d526993f5d96ef628e7bc5c95b852375891d1c60b5eae1773347c2eef6a1c8cafa872b51f242a4b1aec9fb3e4615253b5c8faee6650c8bdec839c2a395e0441e464ed2bbd91f1ee83cac35ed683c8d4650eae46d2b19ea148cdb31e54b8667511761248fa26bb23e6bb4c8fb065e45d47226bb998d72fccf2072f19f1795da43a8579944cd76754488128c6784d5d9c4678bb388954a1ee3d07a5ea045d8515ea24694a8f7112bb0e71c576252da95508a15c87d2e44d932650bb408e7509d480946539661c5760bee123f515e8ef1c54295308252668903d4087593512bd2564fd512d87bcaec62a2d53888159994ab8d3918bb9982cc048ba245d9c44aa52268f8f745e5645e4695548bb13e27d76892a46da2e1131f70a55838d1ae35cc12edb62051f7388157d511eea96792b304758eb4cc8abb708c11520c2c75d98231c43926bb12f4cd767119e89304421564bd0e6118267a248ae109f709a43895e5995247d825f87167a34999ce36d96544a96797e9932897aec75aa47b8db5da045999641ca896edb5d9c54a4646badc639335db8420576e73a87112b638559848ae11d440d8e690db5da052a9d1ce549334052a1769d3a8e713eef428952da42b3cc30cf91b9d022e48badcc319e61a14a3a667ba553223eef2265ee5ecf23ee72571715173c8d4acd)
(br 194
(br 82
(k 8 15 0xdb27469bb45ba5e8bbdc54dee6dccc7b9174b95266b3c10e715a95229e712b259428b339c41d4f42bb44eced38ae476aa442a86a219e771ce81133428cf2aa8491ae4ea25edb1b65b1cea58e7a7ab7212fe3df6a4bf1a710aa5aa1d121b6e11ce2bcb76d9c4739b6814eaec9d8ed1da4edc49fe36422ed51636462ed3f9791f36cf722ecf95a7c8b8eb7093f4cd6e5a4ebaf8e71cf2346d33a895133d530107396c451ce87448d33a8c32f6cf0895db6ce236e0212b44b6d4339)
(k 9 16 0x2bc5da423de5680a844857695b045d966189824ac43b5ca235cbaa9075225765791f608bb4ad01508cf2750154b8429dda39ea23aca9809333aca3228ed4cd511d7012d2518e754e3cb6544a925654c050e2e566bd19e739332f43aed4c2304f7176a11ae50aa5da1146ba32ed4e8bd39e02812661d5234f8db33e562a602990c32ad1211e4b9dc3aa8c99d4ce25c9522ff2148d3e246658c39d9c4a92857635c5bbdca8abf0795903284a9808893dc8bc04448d26d91f739338b8a991e3c4494222602870eab35e8a8c8c46dce9d3dc6bccca898657e2f014cad43dceb1850231e85448a31af01136511362dd46451362f4932089b2896c97a2e36ca28714b4d903478bb4f8774b876b5c8f9ef512d3014289f3e8e725d12715a8cf123b69c2afc05a11ce91d44808f72d6062d475b7e353250c2eceba10c38d0d791d4491902ed5c899e34919c2154c351083369021aebb19f2b42bb497897aecb6154e246d2f43a2552d5))
(br 202
(k 8 15 0x3bc66d1c0ac7d01186739b681181308a1146612aaf43859a990ea36c51246e7449234cad469976ad93a55d6a39d17668a9cacb1a57b5c0963287972af732c78b22eabac6aded4afea6d248d2bac8b5334a39235d93433d029d22f01a484e9b73322f2b1d699c8ec2a52c2c085e97cc22049210322d1238a945dae4c0ac233d12a92a873a64c0aa4b9369632c2511ee7114a38c056ad50bb698e754869952264713ae34739ee894059a224448c258d522e4db8d6a8d31321c8b7389d4919c96363e355ee892b669c056b7d2466d90105bb9cea895e849384709766119a3363e7b976890db40a752a2e4893925523e8094b405b15a512b52b6bdade405032f549b1933b4e35ab6d)
(k 9 15 0x9b44c81d1c285865b9d45a6b6aca1c44a3e54972ab2b659e97711c93495b4ccb1d1d122252314ba3a84ea224dba892380af43a92380a6489a3e8d92f4d8c336cab6992b5b8ab548d362465a36e71872345c47ea2db529234bc8fbbc52edac4adc91d442ed12a95e9513dc545cf014cdf4ada562a4692b28714481a7275c18512b2755597d047389d451b88c1123b6a32a8a248da46a11cea95e8db39d1716ea89525117aa14054a4048fb9cdb4ce34809c28c881f56a21d572352ed224547ab39548bd0bb41d52ed1a61876ba1172b8d44389325e8bb54a250a1d48923e80b4ce091f38adc448e229723dad441c6f6a884d1447144aa56a5cc1a75bb1f04ade44838a52a646112bb7395758dc3511ee54d77ab91f67591b58d3646b64fd372b733b1e04a18e1b192f4af9a3873a204e1d4da4c09334915b918f795a723856399d843894a1b5325c9a733cc0d7c2e9845d96e36a25525c4389d439ce2892e24cc056bc5137ab8d3386a634ce1ad96f2de9cd5c8b9c353b89234e499a735726f632b68f939a1d4f02226e115b97a5743b498b4643ae577f2335b2d343ac9a72f4cf27290a46e723ee1a8ed71a2f4b92645397a17d525c9326116a4f89b46d7258d3354bb4b1ab648d1f4e71a21c9516ea976a2420f378da3e2ed6350e47512464cd6a47d334cc0442912224bb308af4c8cf184819ce8954861635724cc7111f38bb48f93939ca258ce2892669cc056bc531e7593f5fc8bacca3a7f63919475448d94ebb9b9472fea3c8cb1a8eed152e199963113c9d6d5922eb8d2e5e112e79ced6dad5))))
(br 178
(br 78
(k 7 11 0x4fcd70c78dcac9fa062d4c1959641c91240c2dd6a7123ec12cdc47b863dfc1ca8c5d96e77388ab47c63adcc232d429519e11f63984679c5aa4ad5718267ccd0a356c74aaa45d90354867cac4dc0d0a40cf752885aed2a812c635d2b51e3e2976d2177d62e4749)
(br 186
(k 7 13 0x42ccea771f143818a7ceee2bdc6cbda724e6cf1923e608d5b3957bda062ce9563c8c46f5a408c5c7d6110a8135467ac2b91df1b236c75489347c99a36bda1454a365cad48fb06e218e53e379d14b912168dd857b2b14b9594f58e4749)
(k 8 14 0x60a2440ae44088122552a517295b54aba324e5232f72b0a18fdbc9fa629591f9cdf5564cd2b46498a0e2cd5789a328f27e4690b5493f958f728467aa6263be3281b091f50c54983711335d8a39cbbc67d335d98244d4f54cfc2bd4a54c0c67af72b8d8a5224529ee8127ea48cf40aa5aa8517a0c2bd16ea94a9490e2a9528a512b38aa5aa2248da845191b585422f549529aa4912a628876aaa440b041a1f4124c1449943dd0254a9444d52d51ee34638f7898e71768742e3631d2314a2257a284894a871b88ef54c6c44d5244b5463a263bd014ae37ab3b98b5f495a46a93049c90795a2477a3c7798f21e3ec728e8f899aed397798d4e5512a67e41e571b113548c744b56fe2243bce26093f20d12ab354389ae40d1235c7154c6d461431bb484ad131b71f549c44fa8572b5)))
(br 106
(k 7 11 0x1849d2145d937c13aa8909d818b3214dca744dad4e25ce1440d6a2071f449737123e44ece36ea644d1f20e4e63e87818adc7caf23e57ed48f90b859faa46d90e2ee0620ebb29cb34a8b8c0d5a40d72166e747c63c0d52811ce18d0733e468f88147c4099f235490347c81c8d7349)
(k 9 15 0x512acb3aa6508e2e1236288b21cd0a31cea609610ee695095327e81d1cb3c0512bd2969f95b52e3e1c6337125ea591bad96f50ea7211a617a51448d32fc5e9450a41c55944e2a9101478ef8d824ab58231d724e86bc6cc6b1c2f636a108a2bf7f908b29d348e735c5da74a110ebeaa4739538fdc418953013898f42c872bf2117aa11b671156b8ab493aa631e7f014493348499d4cb795649d218d91b584c7d4f365bd5b23e99d4f52d72469089741e662ac91dbd535853e23ca4a743ba84bd142a8aa5ae2431b5855356dfc52c815464646e4257c8fd4d6199dc4b7933b0889d4d61d892f49ed2126a3014282ce6c5093a54e35a90b22a6591d73641f52242a115f4e9c46da04a9c6aec4e8b5449274da0e46cab54d615d9535853f7f10a30902ad23e4e8519991b90dc52b850c21864222cbb0e661408c71844ba24525274857649d2163a057a204618b561508c31861264622e3e40e36c75c9392c6a5c8c639df2736a5d87bb18adbfc858249d234848da42a1127a4ae431e9235e4246ca9c85426911f4dd1b48c9ca4e755e8bd155522a6d790a2481a42715a89b88948d37a9af49b88fccea6a9232a1c849085d9a44596a895e9242f6365255391a33611de698a7a4690aed7a33c36d9ebb5092747d8228d1b4cc569af2154a050a46d211ae89153249c457cc210ec740ab418e510e6612c63a95b21348b522661485122b4918ad938e790aed02bd09265c753b923b08c6c9d232428dcde9ea11562ac38aec5a48ec2a94add4198e1272895a91f2a549be8cbb091f5c87154c34af489a362f67ea91538fdc44f97721da98d2a6919495ddfc91dc434c070a31d530bea4e4c83a6f671d430d448d91347d37a9a43b520f6117aa4ae6eac5)))))))))),
    (br 166
(br 139
(br 106
(br 152
(k 8 12 0xcf3dc5ca44bad1c4ace442eba2074a3dce7baab45f8d34b8952458e1a6915797109790a456aed2663b5276389b488eb3dd2e42cbd24e39bb42454fa15a9d426d8e234912769569830a54a1949aea455f01102754c0dd480d752a5c95d5e87b9a481294b92497115f5d15e61a54a52e2b94886123e678945b9392f54e4e59f750b78590f67d743097b2d548730c43f94ea92669cd24bd5ad945593344c5ac2d962bd0b679272a4af6b89b2664cad465a3ea917199a86af6d91925c99adcb532dd69d)
(br 184
(k 7 13 0x7916ea1bb475216a1a745fcb9b9ad25ed43a585ba76ab332de8f92e44d533f28680cbca58af32e66694b5978d325e6f0d13e9da5e52e6e31ca5cdd0219651e76ed2767528e67a7643191a62a9434e8d315463a74b9a6ea9408638db51d6a5c9d485a7523490f73b5a6276db39)
(k 9 15 0x34c99a3ea9077c68957698d154ea1d6b72fd3b4914e47e8e1d6aa878d34fcb44b68e879223dd435683fc7c57b3c758d322d5a5c8d352840e847b99f49549371a25caf0e2b50695aa441a52240ab4569661849163a549da322573a14692a9768bd16e5cb4c49d4e292692055ac71861555a9709b625da3b4a7d0ad4ea49ca918e812441a64e85e7493a0fa9312b4c648f8391a45ba069244d1fcee54898a1e263225b89d4ed4b98af47e869d8ad99e1461445d0c81d245b9af81348cb31d03554ec842dd9640d2e2b4998969b13989adc5e99640e9343638bf17eb6a3434adc8184b99a6c6598686d0d5e2ac9d986af2ccc4937a48a49a672ad2769969c047b846a743a94465a0666266c70d2af29699b4e0240499a7459aa6ed12ae894480a8f8918e35d9681a190133e0e196a90b59dbb42d54f4731acf8c8614043c894699795495434ad497d761a3dc9d152ed18e2dc18ab49d3c933010ea808c72a8db28eeb4e89d594ad54a0469aca49d034e8b52e4ea91a490f2049120e34d4f331a6206aa342ada4bdc466422a4d3408a948b3e5b61)))
(br 82
(k 9 16 0x267a53348f954ae8ab0d172a3cf4435a7390aa1561a49d379e8699a5599c875154ed274155a64ec3434e66a395316f37879694fcf5038128e3dd3e8793716a3dd3b1926ed39c9a52747bad61a4bd374343b5a666d25023dcb296ac32fc65aa54310d4cd8667b4d237113d658cd618c3678caaeb192674915a87cf55516e6199e8f0c36995266a06a611a5a987470d33ad54599962bd865fa446199aad558cf33466997952e2b5091658a967d553a5545f67ba112e54a05715cc843c8aa6590d7b887cec2de1ecb548bd758579a64e9a46997a27d968125e9ddc6424f49e9555d27aeb2bc76ad54234d0b1a6cf0eb53b0c6995e39d52bf48d844ba863dc8d13ab726f435789bc2c1acbe579664f49f42d6ecb2921f465d093233d02bd055b6ef640d33afa16bf548b7292c3216cf66c0433d52216cb30d6a578c3668d33dcbdabc76ad44e56a668ef57a3c779ee81a989120c30d6a751ef0126669cf45e8cd3dcea42e0240e7b6f206579a77d1eeab9a657d4d56102d3091b28559eaa455abcb5b08245dad343c57ee6b095a5fcce6e27aa934cb55c857b6c5495ecf10b7b8814cd522dd5ecb21665b353b31)
(br 70
(br 74
(k 6 9 0xc10c2549012a4ab8d0c14c60244d7480b3429261c6989606f23052144dd431e622dd52435425cc8cd4d0d23ec76089fe36c36519a6d8c3538b726ec1808cd39dee34e1755)
(k 8 13 0xc70c790af4cd18ea123e998859a6924c4a3cf642c119e5eb72a48a9c4863a7431d22a93346db06e220491cc702156c117aa93360240487a7f8d2e267a76c25d58d171639829d04598a92cd3ad9498a42305019d8c7ab8d342e92205015088335c69c2d56122bf27a55b049eb1dce29ccd2930b405862e298ccc54a433d1430b405b62733b24248b9c4893b98a03570ceb0a4280a859e3030d13398dc49897160d24d2b92274c7cc89db08a22ae9db8c84eb55))
(br 94
(k 8 13 0x12109740bac50897248c226ca150cfe1a56e2064ec7216938eb3bd5625d272dd8e49cb73bea64ccb71d6ef9bb0462602406c2204408ab858c78099ea9988813b4b0a258225c5d4c2c71123e93140b04eb6508223cca5269e3b8a74de323dec21d50b3e89327ab08e4b4ab3194489cd4c3fb1c44c343aa733714e99a17812ca42e7a44b046ba8f615090f32c3b5ae8787ba3b1c508c33a94744a3c42ca96b8b7a3aae42216590c7769a43a9f42888f539e449aa44790f85a6662b50e6458a12a87f2dcc2284f23ddd6404a747c51e16eb10280bdd2e4c56a16f012c3310fe5bc855e4049cd950b39c328c3b9072808c250e244da4e2bd1e5d66e1861a5123e5fe6f592165386156a058295)
(k 9 15 0x812724ce42c728425d5331e4227d0207692c11222749110eb32bcb89029f6095d5c5736512e548a1868a95c8914e8c732c26d8e86b6d0e4c4508e748d8c5ada6ad0732a5a70f183394981229b6397f0344c59c2c8587522d8e869499bb4d3e1de752e4a90d790a245c4b231cd390a1a31d52910d3466e260a620e4466a771909c55632c659564798f211a63ab0438953b8cc469a856eb52c25b8816090b5c883405615c47bcc53a568b71565b95a5cb1cd330a56692c13a8a1266a4dc4a493354ee33112286d856b5525e57880c345594eb513eb36989b40c3893e39d22b509b81ab4438af5596e4052149aa58e2acb71ae48ad4a165a5450d2231e62246e73564ce7adb26651c4ec3d665f85f63b3d521855d275724052d18eb916e7590363a74b8887dc662cd1864c4f231cb7509711865bcc59b751665095a5c9492e5a64c5d642c5b9873166d54ea42cda9b71f3b4652746592f0d13a698db858ed36e324661a1b7491db0db0a446850ba493386a8453cea7690b4ea7a20654e166d63f630b27bb3eba897334e2276db331db57b889d42cb293b6da489313553315a898984578af30a8487942196ed98ad4b285bd96624c4d380aa47b8e7216739d66250b352a99)))))
(br 133
(br 164
(br 147
(k 8 17 0x5542949a30e345a9d4aabb46796a33ce152931606aa33cbee145bc942657f55b7a74c09954a8bd40cd32a54a384c11c3a51c3755a8cf262bfaacdc4869e2a5c240cad05f94e812a57617e8156c845d96a911766b8d756b845f64254cc53a25581091206819089998a74ea1a4a90a34e92a56952276bbc0a053176b543555223452e8454a0642488b5508a92d4ed2766260ae42544bd8d0f26e98b5e9e53f0a1af4f4d98524676b555b532fe9e93a2770aca8b34f5a627552184d32752a2e41f4b92a9227516e0d3212de915d8bb54a75ab61)
(br 146
(br 169
(k 4 6 0x5c4c6a1f635a443e66c2ae76f31b57)
(k 7 13 0x1c3790a5988a999e34aed9433d1a3046b94ab7266cfb7a74bc8a9b298d3a8bb0bf1091f2ccb72f6bf4095f54c8490ae65995331176914eb54af92fb98bb48e9e2ed5f9e9212a5aa57d5757569be98d2777928e5ad9440d1a4c94752a76deab27a0aa752433dc696a2a53ab9))
(k 9 15 0x2bf4332aaa9ab47175a99752e68f3d34a17775408a3b5742275c25fd6130a76dbee67d8d51af57aaccc408e73b4ef33d4a6552a5bd6a3dccf6acec4895257d7dc292a5a88115b7d57daa26ccb2b452a02bfaacfc5493a2febbb99a5656be4fceb2f4b9b4969176d72dd2a33cbf3ac5fb4c77aa46599e9d5286ba756a15d850bd2fedf651376989d36d7632ccf2e552a517a70ad61f2f2aa33d3f36c87a6e9fe04e613f60b9c99b5c998d59fafe062d4b3ded750b92fcb716ecfa797f87a5e584bf34f73a3ccc5e95399d8c33cbf13a70e657d6a865a944893a76b5565b08f7559723559f2b4c39bcfd764c52f0d7a38a19b96135487e0575a7ccc33e9e2e4d598d8c2aaad9ba5f572ca33ccb1ad47528b76a9215acfd532321e3be6e97a769f97d55c91a7677c286ad8c6aadf3f2df3ba79571525db545d66e951de5753f5da942a5dab5569215944ddc25ead454e42695422adc2a59e98b17ab509dbea6ea524281b557f1f)))
(br 162
(br 94
(k 9 14 0x1254848fa4254d71a89314848fa275145bacb2865386a257d23b0923116bc9347bbb42949a769a4b0a84aa29c9508928d444494a8cb8497a67612e6449db210b9e26a227eca76cc4f248d2f31270d44a1aa32124699d8443d023bd1f4a8caa89da43ecb3130aec928988e74ee42709e4918552698d30923b29da810aea15d8a8c7c87aa33175850aec40dc48fd1e06a3179134ed3c8731b689386a21cc4d91351509516243eee289908a99467926662b507a4fd538fa5e50e464952fc498d9092f33c709124c9ec32996284a2225c24fd3261596a244d25246999548fb543dd448f95d92b84b9c86e257d2126f2327f19b0867a04990b743d02552943bad43e883408993298451d7b40d53c49034cd4497aa6819d1a8967b0b1254d0fb8d9662a9102348ca5a96148cc22045da1e7d769534955d12fc6952e123e9192548db65b553999177124761bc91f54ca9c8eca11c35d3e6521eb8c94569c2196e29521e6bad512c1)
(k 9 17 0x1655e490a545da842248f5957647d235f9255991f6091f4ec9fb2c9fafcc12e92aa924681a3e4ee42ad19e9b8b3659214bd231b71f60a741a6a96349a4beca2ec5faa6a24ead42e8b3568bf24240ee4694e972137b8ea46da47795855232c4f91647d3a3e91247d02c117e60986ad2468fae4ca32d03242a11de6d89f2ed0236d1250b04609a61854234d12ad23eb916e739ae39d7e69aa48a164458ef8fdc428d51a190332e63211a6a95abb4a1a4a39cdb21ecb33d3a50d2539f3247c9bb4c90b3c73a1ecb125c69da4851f44acabf708a1206591a6137121e5c321196678db33c5a36cf650ecaa918695a886199f7317267d3cad0cb1c953c4d9440aba2448fa071248f32ed16e47d7e678bb65a74754a9c4d46622468ccfcb9b6c65a1e4c5ce6258b9dc86c24bd132a239ec321242a33ac98ac2a980a946b9437ba5e384d313aa92563e49551738bdaecd599ea513ab3254a965aae50c6a53b7128f61287519d8b8a755129f8d40499acea6246bb24ae726e99b5c205764854a2456a48d5abf8188322c73a548fc0c91a1eb311f7391f67aa67e244952d298ee49f8d4c7e62b0a0447d3aa8a8654e629fe248fd648790f92879176a92d4b92563f716db54998bf122d311f5b92339d7ea9262496e2b56d8b324647d016591947d9ea99f8b5137918ab928ab8fafc6bb0e0699))
(br 152
(br 94
(k 7 11 0x1a475b542a9033052a545332e4a8d4ecb8d06a9846926e795d8b91e5d6242a52cad55492160dd429eb28d2612ca529e576495d654c6590fb2b54b2a955260d74909039b94f2a31f2a3370bb6ba3ea60d275559aab5)
(k 8 16 0x9115d40ab4756ea951ce751ce204bb56c04ce99dc4d447b9162fccf9d8d78f8b392e20ef6bb2cc8ca54a965a74698d533e3e13f259d8c173a34355ce3dce71eea7b3e7635455b3e3e23cab1023490f5993e9d65a944085dbdd3a276bb4a865aed4a4ece7116ab5abb4739564ed9e47d1a27cb5768e747cb52be5492acb6a9332ec67cec4fa4c99933a78d593b2d675329e1cdaa5f45fd2c87dbece2e74bb8854b54a79829dae96f24f4ba98732e4595aaa90ea5c57249ea6b512ac17394f09d5db5c4eafc5d982e7172b899fb3abaa9c7d260814ea945bb54878a3a98954ead4c165b6c2fca75a927aa8a917eab30d1a4dc32e4e17ebb6da7473d4c8f8bb2457eab5285aafc8fb345fb0d3303276b28d74aaaa13acd1ce8fb3c81902bf15651b0d4a3345fa74aaae46b9725faa49d92ac1468e73346196b3b40c5ac7d32ef))
(br 158
(k 8 14 0x33cc1554e10e119f252d55590921c2921cc9556e440a3f8154a9449502295475e8a52f5524945ed445eb05de2cd5523e54ad67f370bb92892a7cbf8f95f103528bd2a56b1f18256e4a51d1f176cf528bb35d6aaae2e4228f212071f2f73777832eaa5ac84c59331f9faac4b8d7569822a466e5487a8673dd54a19f81aa86bd0c56d1e55aa56a50cb54de326658930a5cd7b51928bcb0481e0436d6b511de34ec6305ae9317a2acbb529815445db84ab5aaa46bd0e3f530db50881c09a1205751275519e558722a51f40a9452952bd9098914499a8ae432cd30aaa93344ee544fd9639d1b55908cb0e79093f54d564f61)
(br 140
(k 8 12 0xe11c2a71c2d739c739aabf1765f957a9acc619518f8b55cd2673861ad6aeef0a32a6a25e5c22a6b560af43563e35eae2ac5ed76d56585da4dde07990aecb5242a92cac15e852997611262a6e2d56dcbc659ce39cab5757a35473997378192f6d97f26ed71cf0fa9d0c5e8cb484bed44e11615d91fb1a1f85528e747cc5b2d033acc68cf9090f51cada8aa5aa1d71f176cb5acfc3563e2fdd62dd961aabb738bb678cb39c67d4d66182e733d7a3044ebac909c2768c15eaedde39cbd2fe062c290a9467946759a554b5465ad67f3b)
(k 9 17 0x29f3350c60b0b3b13a2a4bb59e769f93f8994727fa5a792fad85d97e348c4c7efa9d2e6a191f50d761a55aab1ceb9c295b2675325e4bd33c2a7467a5eab8089dd3d133122071a87d0c66957012a64ee2680e5462d81659ce44d8b4ce7785b0a9497a7ead9474ec658f7b0cfe265cc4bd7701a78295a659d76615532f2e25d9d65e9531969d54cec6d9533f8f8ad206a8891a96bb28d3a35cb7549724ed5b8527e2edce274a965a0662e7761a1b54b9a9e4e8a55d477a3f8b559334eea64049de1454e862760395b08e714f9da7f1318652c73984a3c29334ed032dcc3122cb0c2bdb0d0c9da7f1f6aa5477a7651eceb6859f173f0d34495a2a6d31aabbb989db3cecb9adb2f8f91f0bf8fceeb65bcef2e4d0b569e43cfb2ac40d3bbf8ad51b54b92a65edb686b51de738e1294cb7da023bd0149e8e39cfb16a6ab2e7e35c6ab9c6bc0c5f9aacba1d54304b555833ede9d2e47b952598e745aad4a1ce67a7466ae422506488ea2053eab4685dae65ed7e9d09daed3a24d6ab31ce8b0c2a88f732d3aa96a8ab1123d2a244ad451e8651ea24bd5f4790f2e6afde4892f7519b8a916e612255155d757a4845aa877113644d445457197a662ee86b917e176d52e65e52e862e6669d6d860ccc5f893998e79d867ceefa9d05de5d122f6e6275a15769e146bd5fcdc5dafa1d4aeaee761d76fa185eaee6eab7789f2f4b997a2d444ababdb7a3c909521d4e7226e2a8b545d8f735d7e50c5fa34a5265ce4cdb69d1ee4885fa94bd5d88f2f45fa353e4deaaab8199713b4f17a77dcc908eb2eee2b1aab3b2e24dd1235d71c297f2d2ef4d873acb7124369a7ccca88ef17b4f878db35e064dd0f75d0ea725))))))
(br 145
(br 118
(k 9 17 0x13929751147431314d939659514858652547270e6b69014c537a89215264e5d4912f46aa54ad07141a76323545097edb17e9fa96b3136bd175a7a7e86bb272584958c92129331939194c4bacdea25bd935ec65cfca8c9e86c729ec48a2d44aa0fc49d0c7bb9989a3945569435144ac65b62e2550a52667eabdcc96e246a93347122ad5189d2549112ac70e2a34cc8b59aa43a94552d27a1b042d4c352c54a8dce2ecd367890a8c4e94256aec9fa4ea934daf1313610e5ea6d762ed4e31cd55989b1465da3c4790d4db1c609369f0eebf6d9132fc5994947d4a6aaa45d966c76789b0bd8692d898952f6862044da5692bb23ea189b5a949aa92a485aaa9286498db4d84ea4d461369359b1dae4ed45277212768fb6c8fb1cb296196aae8fd4c2b58e204a1ab6a74969c3c30cbf6d97a2fca8942cf35ca18afd8551bd961b3939b8b6c93d25764b53b285671cf711515dc35531024a9ab495492d2a29dac30d0b986dc4b0a76546865c6736725e9cd4c9c9522678140ae249dc22d6c34963c1ca192d5d931599614ecafaa293cc4abc64b0a7627cb3738bb4eca34997b439095f286a3176b32a2ab9f88b286bb25aab4fca19ceabc845da32bd1578c8e7a1acea61cc6aaa527081939214d8d52555270aec2a5aad32caab1a64d952b3a4bdc47893a8c87618bb305ee2cd2717a5d90d61a6d51739372a7071964dd074790749cff6f1365d9972f1a67094651cad93d3ca8a8a41eb65269e658bb9bd7c6994554c7d8e34cc720e9b14252aa49bd4426eb683a6f274f91f10797a3e39efe3517631d36699dc31dc2225a64dd4c5498ea329e4dda64bc60a7d8e4c5962b58727538979394854aa925e7b9469b13e9bb4c40a66296632728a98d457f03)
(br 103
(br 102
(k 5 6 0x4c487c94638a950cfc5558e3dd67530813a8b3928b352d244ece72854b21)
(k 9 15 0x8115a44d0f4ec843553a51542e11a527473a0f45869454cc97c3ca4bed662dc8cb9d0727efb908772851f6da94508d540945294aa1368130931204f2bd14a2eaa55989b5e855ea6a4acca48b76a94b214e8bf27c9cacc40af546f7091598815e9494690f21eb0947a8c3498b1aa89134ec8473a273f2f24ed25aa174869568d2924853a46b56aa292bb242a489bc048ca4566e744c24d66f716e1e90d2a8d5c6949277214c53b0f528a511959d4c898bb73cfca89cf2123e2f626dba28a9b85714c49f967a9d44879b713292f792aa4939ce1a6a62e549242a1468a14c9010a9a4aec9d976e713683a6ef7262a4bec519670f6a86daa48d14654af45b8a1469d45253a54b56ca21a98a344e9615c51a7509b4c4839cf214e9494693156b56aa204732a25eaec5ea1f6f0db26e1ea99290d21ee13543fa32bd1f687e4c708a15eaec6d95b7395336cb387aa539a2b1caba72968a9a48a4c1c908a186aa62b6935b142a4d9c9dc7e1e2e52154c56973497b92d276db13b6ac84a2c3626d3))
(br 97
(br 153
(k 6 9 0x11f24e2eebe57e7ed708d8fa4ea7136bf17a5b95370a4e304c746b9c31e3eeb1465d8bb868a528e422ed7a1c25bc7d6f11e5dcbd8f07)
(k 8 15 0x26260ab4ab2e44cb9cb715a81a7c4fb5c24606bf17a284ab6388d6084f91b03519034e5a666a24739d63ad7a3ae1a27d072a2bf81a4c9b93938483a6ceb518ab28ca113226536ad6389bab4a169873a358266c04758d76993f40cb7bad8e39d8241cc7668c70bd6389183a54d52960227c2560683b4c1cf023ed1e2648d3ca7ec711aa33044fb363ea71124d959206811a45b9844f94e912a23ed36794a94940483c855a41d722b44495b4718f5b40456d45c222441a0f1911e9789fa888fa3c9c2b5ae75895739fc7d92f738a151e0e9b5e9191273b9432e4fee71d647d0786adc9796e938d383a9d4abb))
(br 109
(k 9 15 0xc118e468892aca35e8eb652a63ad546396e31ca35ea542758ed504eafcb0af55275a94739f623c4fa5ec7818d72fdd634c5e9aac780a9c3558e3588d3a9571d663dbc4f97f03142518bd52ce41cd6a60d2c4a895354c2bf84ab1d1a2dd465caa4fe2725c68a27e4aa9153a8ad47091ac133e53e8ed311a5a96e60a8d121f6c720ed316aa31aa3ba325fbad4e2a5312e240a3443d7ea52a25b8d732cb754a64a294ae14ec7cc0a5a4c4eb13b2113b61a3848b9c4ec0eb62de02254245cfa120e3ba078912b59a894562450a8b2f113ad93f8fd4dc24654326293d4498a9f5b107a39315455b73cec3b9cf4915183c0c2049f8391241ceea121aa58d59ca7e2ca48dc4e14c68a43ea71f5288f2246391e6a9ec49e1a56e8ae7262dc94540945b8d94308a2a254230531545714a91f2f12a4c53f52e3e5c4a1dcd31a8887aa527add4d7abb18e28c32e9eb78f8d72fd761aad70eec711a8f11abf4e94711e54b5c63a3ea71aebf8188d0bb63d3c48976bf2a6356da47ebea8b5dd628ec77d931525531537b1aa4c8c146db52717eb0d45cf33)
(br 106
(br 128
(k 7 12 0x434a4a4279286910c23dd02bd16e7d8611e89b50c4dd2539c693324343baa547bab43089b408610f49989b9ca63750abb9b1240e352a4c9492929b56b1c4d96e137030d75b8e74dc857640c99a87214c44dce58e9d0e163848b9c4dbdc4dbed76544e117e9b81a8c40e9247cb72ecb34a932d3)
(br 143
(k 7 12 0x139139b3a7e2ee938d17a4fd250f2bd525537917563454d16f259eb2890955258e2dd4954a7432e1a13aa99f8b7a996d34e925e481a7f8d18e9297596a24a4a75c381176a38eb99a6e34e862acad356bb32c4eafc55952bd8196351d031d7374bece12ac71aebda990d1c25ba5499af439f3ec48bbb996da395aa99fd44738957b9a627692524fb2f6a731)
(k 9 14 0x10d18e86a92e125a50e1aa993ba4d84b3cc483a06286d73a90f4ec849ba1a9f84da4840d253fc08c9d153f43439e4e9fd26c23ae6211e39cc38d091d08811f491c69d450d4f7391375a764347079908e72fe1a20e7e5ce06153532870d07f03175a1c87424fd3109b2127ea1c37124fd3750cfb70854a1a71246b351272a8ac227495126a9988e154483d86064e4c68bd1772d40e0489a8b61207519f9372f4586272d514afcc6a65e45d9529d1322069d13a7540e042f4ea49c81a053ab2d845d95331a48b9c4d5b50c5494b8d2c226f1249d4917743d089b2b71a750939dd0726d7649d6a2be9b293075b93b26cab5fa7483a875190bdca79ce31e0e7d889246a257c5ed4c4e58e5e56554d24638b2d26c2a8cfcad93a176751765fa76924b60e1778d5fcd713b55a1c85ee1d663d24739af0d20e2a495738bb75c8473a933fa3a9c9288f2fe9235ea635ca99f907908e1484a79d67d895738ab2de0e3f29e839cd0f5d97b544a7d248197a639675320e819d70d20e57cd33aaa321498811d67529f7959439d7652507549072b58e59d4c839d70d0d3839cf2118eb78e75d8f754cfd4e384a78c7b0a6231dc3491614c58e59d4c59a073f1d6738c783c853b33)))
(br 112
(k 8 15 0x19528a266c78fc0c6b91fda8ebb9c3434e664b63f491457bc8490a922cd3a31d0118f0d14f214652a1770d2429d5293714a4ac04a4ccc86d6c8698f47aa85db1e4a4fc9fe3481a744fd7690a0751a2b9c4a8b5268bb25af71af5b47d3a808a2cfc4ec347bc85ce28b0315ba2c349dc84f789292908b74e8a4bdf0a31d7954481a429d5a85ed8432e92ab34b0d4dc66a754a26d0d2df3f1ef4992853de481a2481a7551a2cbca4a422f551226ea3ad4a2426354e31d3b3309da4bdc5fc06aa14f0d13fa8e945258f8d3364a8d0a2b5e1e1a6b5978a539c97d16a252497e54a4dd4a4a5ab52949690fa4d54a1d15ee61549654a525a9cd560239d0f1d67b90f5158e43dae811ae80a1fb526e43daf9f18269ab66646454c9487a948cad440d8dc48bb43ef22eca9a89030bbbcaa2bdb8d163f53)
(k 8 12 0x44aec4d8bb50b1cc12f226cea47d474493f4c6a2b5262448a13a9495ad948ca6e116898691e2b66916f01136f747d8e95242a9943bcaca142bba8d145d94325079398a15a94628abb548912929d166b524ea30bba89014eaa59620ca8a4f0310680a673f524a189da384d2f6a299c857e2759aa51464d8c7274bd599252cd7e2dc20d8ea38f859b0452afe022fd4e13afb17e2fd8ea3182639494eace668d09b639492943fa5552185031434daa43ed8ecd0c2bd136a4afdee53865b1c3999a29d52a38f8c75b498a075149e6699)))))))
(br 157
(br 118
(br 147
(k 7 13 0xc0aed2127a56b04518efa98c18187b21d76265536999651cef2a3071230361ad4435b639c6da744dd4cb94dd7654d03698e7659514853761a9487890aeea643d19b79a52d5696390f9ba5440a92266a2d52924346a9868118e61b84a4b070355)
(br 140
(k 6 11 0xca9215aaecb0ae2b78b0ad5525c6722f453a6ed326ecf2e234b9d76584ef2fc6a9cf5b16a6ad3db70f1b69089d738ad34ddf1f17a5455261848dc440d85770715e699474fcdb5d873c855313)
(k 9 14 0xbd4349bb1c5cd7eadb6c545ceb32f69c937a990dae995a4b4cae8bd3029377877d85b659835553532c35d69cb4b098225602256aa684a996b812aa6a96aa2d84e0da46ad657612b611ee696c2696e2594c3a8c34b8a7e4fec2add16662a4608b7679a70f21e2d4a99685bd8551a2aecb0ab65e40cef2f66313171545ce50d4f978bf2fb7727ac32a2cd883b195b2f778bf4b4a7da5332fab1cbdee2a45ddc5471825c586ef197a3b9c3dd3fbead2a5b3e263dcc133c585aa54e9ead97e31dde18e60d0c63d3dce67aeca8a26738b5a99619797b6ab6ca28a531d45bba5e58480d6c6395f4353daa29cb353ea6d387c8439a8e43ccf899866597741c6098f5344cc332dc227224d5edb2ac5a8ad639472633957b0dde44c63b0ccba18a4ddcb8d94b8a42d52ba6394e1deee9bd4c4a8ad2ad8e2d4a554bdcae8b76dc4c90942988c360bbda71f)))
(br 109
(k 9 19 0x17314954c3cb8cc470cb45f85fe9465a754a2968b2123231e4e80a9c5156e9690f90a6225b0f41c6aa4a98c4c87c9e8e4654349c90a4a9792193a948ca422bd0f93af45fa4ee1ad887c4c87c648ccbcc497b31232a1c9ea2bb086d94d5d2943356baa2951574b510eb925eab0efb895187a03532424895180d145454a20d6a20c8f548254c4b9a975d263755152ad50a945873a0d46204c14a8a94787750af4a996a244a1a2b857659454d7654a94b8b54528f42ed4a21ba54a8912a5aa550a9c3d3952a4a4e52a34d254e5ab5d1aa1aac79c9518c95390dd480a426159d285c2595474e57a4c84cd45ab450ee5bd8697951a9a8a2ed562e2a52857a2a6519535110e916a932b5448c728e31cefb9ad28cbac5d8bb3568e2a50e839655449f54d8f0f21e83d2d265c4eb089778e741ee2bb0a9758bb9f9734669693d1c739d7011d66aa8a41d8e2d5473953863c9438a5e489534097350d7e65a944c61e626a254a8693b5463a62992a6b2953a296a4e5456394560996e14ec7c4e5de404a497eadcbe1e2bc63a4c2a56e4e58e9d11e43c57cbd6e23d8ebb8990f39c399528096f9c973355695dadc449229c90f5db1c9c9cea78f887a72aaa7477aeca793ccc3848cd948788fc3ea649ec2485565ca974a21e57899c7c81a5f275d996a52c660c953a0bd8f9d4a991f5da96ea484bd38448a7c83a5f6323263d1c5d97b0f5a961aacf42a61e5e84ec3d1323e4be0e16f0f89aec4361e28626d31964e9f64856751e26af528b92842b8fa5eaec46acac73a8bb26713929070bb8fa745ba42285a644d07549212855ea51012290797a64b891fa8af68a49483c9eaacf)
(br 106
(k 8 13 0x87cb5252e2a48a95af4a5256aa2c7c678fb9297554ca9d163f79404295764352d40d5289081c4e5a40e321d6c78f90333e4e106bb2870f0778fa66eb40e429d17375a0ea9a7e40d399383aee71f1ef4390d449399e40d515da023ee3e9991f40c8faa321232a88899395154df54a44c98d4490ccc48576225522ed8f1f20293844aed138fdf47ba4e80839906bb8fa676b5b8276431324efb18f0323290863a0e3e26e4ebba38819c42a5c2891137928b0115d8fa3351acb9c839034053e4cd8658d31545011768faa280e3d263dd034045da02499494859fb35290f21e93ccc90a4ef717663c7c8fd4487c0465a1e89a0e7d9d7b323e7da038f5b890bdc69c7caed6d0111fb8d46fa6d4a4a74bc93ae125aa2d8501546b32f)
(br 103
(k 8 14 0x28a66bbc5d9231913f2724293a26a91de93899d1552991de2864e1434554af49399ab29135291992aaa8d28e8c93f96832e1a9f9df1f4645d997271815270a4f6eb2152913436aa31c9ba9434e26a9226a192887a7e266bb7798f1f13b212f325a2b8440526274cd3a8b75c4acd8e4a3bc879de552d290d742a8a4c3d66d31662cebaaf040c3d21d28bb43ebaa926e43d6690952cd21e2930f4090f27dc23ed224ce429d528b747cbea6443c90bbcb35d921698b7578ef44d52a52c2a8af68b2f)
(k 9 18 0x5250d49949b598ba3c7c87cb460c647b88cdbcc754e3e484309ef7923f5124286a26ea4bc7588d9c969a4c7c34e3f19b2a5499a3e7b937808cb486a24667a5253a0bf75c7c7bc9d1913b21c291317a66c7cd2c66ca2428caac3be3e5264f534deeaa514954e3e594b1cf5ee4854924e8ccf54e272392668fd948f8f790d443be4e31ceb8fcf57623f4909381c848fb053ab525a51e32304cb34c43d775315e27c8f5d979608932cabb61bbc75853bbd76c71535d99661cfe3e23f8919db9ab75190d14b28ef2d65a3ed3d1de9d18687aec6996ef793d54a2b4a4f4bcccc498b5515771f7785593ea715e937d93326669aee266ad2728c4893f7113e7dd1c44acb63555ef2518226d6a2ee8a26e4a2b4b54945da3f6b5f4a2a4b591768fd1d56142bb29d8647c5fad495227254f877aed3f09d5dc8449d1f869b762c51576835d5339090f47e9247d274ce7ecb1498f8a92ce4e49d962ce664c5271ee99c8606bf077c7c77c8576808bb53b0d4a31d450fa9fa8c5496e81a4e32e1e83a2c348b750982950c249d215086154a6c529828725a31d379394387a0e2853331cacb0499aa450952b58fa2487919a38732aca8ad4c12a4a38f8555d44fad67a1531f99a9c5dac249ce1a88b9ababb29f47908a925582f730a52947b2c057a5748997a2930f65bdc5ec04999335f99a405969d21e92a9d3249490c04485f625451af492b04cd89bdc9991f92927aaa748197e61a9d1ae7)))))
(br 118
(br 137
(k 9 16 0x3042969b2d34fa194b9fc9c33d1230571b999793cdc2bdb6678a55d6ca2ac5d9aeb7176cfbb8b7585aa1544add4b0ad58733312312a1d08bb2ddc26258229487982b51969d576c32f2ea5a8a9a560226e55ad569565c22f44099e9d10250aac3aae4d521eaa877a045ab875280d4f022055530227d7ab5608bb30a548bb4ad5467891274a94ad944a8a15e8d354ad44a8c3575222cd02d5b0cb45b98234e6e13fb29ce205876128e73987710db73b045c6ca7398751998815642a4bd34db62d4d34d886dcc30af57635d97611ce2a96a8086ddcce7b0b045dd465e6146d8db548815ed845e48a5ab065b4516ba78b5ad90f52e8651c6b99f7716ae721ab0956c32e65ccad586be39e96d599953055c484ed3ec3452c254a54a291e112d75584e9a6c2b510fb9a9e4d94fce869b0b565a1ae15ab7a99874519e65a942dcdba988f61ad4579964b552d59fc844856a2cb53b0a8e274d517b27a185ea94486a6b51aeb8b567e2d42f576ae89554d844793b51979511aab39bc64658d739d1616ad34f87bb54b54a8a52e4d325ebb05190ad457b05b62ec56936af818e72df4b16b190d260973611a660a6dde34c5a9047716aa3c64ad28e73a5e9b598812944f9829b91e55ad42ecf25ad145d8515ad957b31)
(br 153
(k 8 13 0x2a62d6922f4812a76112b49293595d953525a633cd32f6b750d665253d292868d7a18db5faeca59365f93d6b97b546b6a1acc52942d397c3ca18e131c5b953011315ab5c73a445cee277ce5b6384c12934312a2855aef6189eadd9618f0f1866dbbda71f1b66194f47c61abce7176bf818e72a2d332c2dd2a52acdee12652cbce723ec377c846a90f39c5acbd773546b8b577d4db62a697bbd0740c7797ee75d850c34ef3dda6131a9b9d9631c3bd4c2bc9b5a937529374a8bfaabbc9b9964d97f032aaa8c1d8727)
(br 161
(k 8 15 0x27a2adce136e76a98251c97a7b9325e66d36b5ab7675458e634c6aa32f5fc84605936397f1f26e6a98228f694dd55639375fc9c27b4714a2eddf2f908b58c896a8486aaaa9bbc356d2286ab0327a2f49f4d97e1d5aeaab9e4e31c90b5ca7c0477dc5478fb6c8184d93f531ab472dd0396a624666e26d9715e52aec5da92f71516ac0cef979032066acb487a6eaf1825f90f3bd5b49939972a78125e5fa963ed31019088c96ea8cbc73cddee5c4f718ee78f8bf1ab2f3dc29642a8a6260b9e4ecb1854bd3d146e78f9552fc5561a9b88363b9e4e4b50d155c0c9e0ec3)
(br 165
(k 7 13 0x4845f9aead9de83cbc6b8e148531398ef6195343d5e4846ace52f4f5524f5452d47560c7c6190d555724c6a64c5ab270c2b0cbf8f8e790c0c54d559390d2a2b37b92d81b2c52aa64c5de4f5ee434ef9b93923eef97a4ed3)
(br 129
(k 8 16 0x609392558e2b495618896597311eabb0d2f2fa9ba7b53157476989faac56aa75b27ab4dadde304e14bc808bd709833911f370a570cf6be2544fad46daf4c12fd531f177b18c33568e2d66230c4fad4a59e8599de5faec5fb6c77a022e6bb5997e9b1675d942a8b2e5f211424096f568c74dd8251c61a8e8f2429895ba39319689b484e1af891b4b1c9895a9cd4c739329d263375a9472635317e9d11e5fb9cbad7ca3da44c5873752898cb4616935f25b692a3374a8bf15ba3c8483d45aa51d3d30c6d92d51eb64f6f6a9e04cc986a4cc6ab27)
(k 8 15 0x46490a334f0ef96c1c5a893295362d57e26d515992d4660e77cbc5e95e2f5de4f60e3055173c9cb792d5161eab8952d64e2fd2d272ef69c7c11f01095c0ac260bbc80a6cb3968b59092141e7e2929edcc49d9c6bacca89675b17a5498f073be5e5c4c098954aba9ec3c70d5c609c28c8b731cc4b9ca2c1d52605df3f8f8c2c7c96a6c4e531d086bcc7124c532e70832256a4c52a5293faabbd079388f8db2929f119b9966b7a7cb5391033d1af2f25aaba924bd673709f4f63e4b4cb9792d47e6e32e4ef723e43d1f9ba5e284c193bbda753))))))
(br 151
(br 103
(k 8 13 0x112a12a67b92d89aa4336262269d5c8cd49d4244d528d1b62669db88cd2a6a254cc798a64186a298af4969132a2992f52643d33a391321e96a3ea92e457af5b62dc6690f54b84b79135498966923712df310dba9d464a3344e99a8d0f2bd3ad9456e1e2f59643c65a3f4b12e5792783a3e77d6db61670f47cb7a9634eb7217d8d313fb99fc5d9a7690a1b98a154eca7390d65c3c9fa46265246da1ae1040c3e922761b6110dd2dc5511f68f8bba4c8666a521e47d2d2f454c345990763d4d3f898bd34e962f549226c721eb3998bd7db5443ee6284d32bc9faa44e9a607adb1973f54a64d523e5bd47b096f98861a8af6264042dd76fb2f6d320e8790f4c90f5eb6ea64851f34c98a3edba590d24ae116d89a4a8fdc492d466745)
(br 106
(k 9 15 0x3ed0f24a8c8fb87dc486a8b6121e75961a597d81c8489cc45ce262f4cb34ce71ae5fb6e1e4b46dc860e7dd6c34e86596a654e4e838897d95981d447d9b650d0f24efba3a9cb3a1aa9a921545baa4a4a7481a92e113a869b658d5d639c42fcc74493a3aa46e2574758adcc8eb40c9b8d292c2afa34ee2752fa40e92b8a76425f47dd94afa7662464909b75b2e34b1b7431f7532a6a1c0ea31f10647ec64b53fa1921a993f54df6292b089b2869d9091f50ea2bb0bb8f8814db1e062549f242a909354ae490adc48552b51d6c7699612743096f2118f3117190d44c6aa247ee240ec66b921878acb1d5d3965bdcbca724b6925a4fb2070d2e686c4c4eaa70fb88b74343ac9ca2aa62d61b0fb085491f29cc38d1764997a5c8bb5690739d6a751d681ac2b8a7642207714e46da3f45286afc86a33319f2a7452a7335d8db4cd436393332ca1b6d5e2ecb3b2e1e27432e8a9ca62bb0db5ba8636d36af898999b6286a554606ada97a50a52557640cad6394336d5f8d14b4521e5ed5181a764301)
(br 109
(k 9 15 0x11f23ea4a743da3ea911231d5354889545432520286844c7d2523e65549820eb5d99660c7d0f2a3214ed1454a022bca98fa54244975d94e2553ab521e4c47515baea5b2510644ad45b9de2c3139990fa8d146094259662a8a557649c93a4b4724f334f54e31c5a8895454231d2641d1e4aaec579d74718250ce63e2a4752a69ca62869438f89b87a5602bd15251e3e538d727ac12fd3a2a4931830118e9d28ec68ab4ec943053a75b290115ec12848fa02a94aa3427aa9878c7538928e12d61f334e9032e29116a44d3a9f15275b5e3e2f4c71d42296147d534518e9580a647d86597eaf14b5f97aa9808a929c87a4c9ca1e9d998cb29c2a5969d9e8eb1a654d1c699965f57e911a653a7c44d45699523ed5e515d7398f913165248634895b404aa23e8914365ae8a114e895ac348fa275328699aa640cef90a3225e4a2de26ab1a6a1a66a98912057d57e262853192901546424ce1f4508fb9d26b920e1c55e1c4a9499338185bdc426c85313863e38481a4a7576a5)
(k 9 15 0x304cd1769d31e87a048c91f9699a44d3b47061539497b919448d732d3a80863aa71f4070a2931f14f0f466ca951d63bc779d747182545423bceb54adc66d657614b99bbc5ebed4e1d6ab31d377bc948188f2dc6998e6b2067f7b9331eea8a7ab71235913e5bd1e9b92152557475d8d323f03538bb31d214ead45a60634ceb1df3340875c7d332bafba392d3dc9fc3c4eaa3211765ac956e40d672bb0f2070d1df25acd145d95e40c5da42a489f86c7da65153d242f7133515765a952ef24a8fbad7a47d7e3ed0127440e3e99a020d55c81ce596a517651521113255b889aac5696ac3a387da26b55149ec96b240cbb44c5dccc8f8c723ecb2ce662edf689adc5456b7d31a43eca156bb5a8fb92913a2d1c809395456a2eca192a8b595e8b8ccd0f35c898c13364a40ccd3ad9453a0244eca954690f44c48a8f2510d7b8cb8fad46399a44d525aa5463a664ce3f454c899aec8fa72b51f6af242a91035d952cd0ef99afc8187797b4340ca2ccd76c3044aed7a4a9275994347d1354b2d4ae7))))
(k 8 12 0x4f4499871f1aa295772710f8f90d93d6cb88f7354ad9214db3e4e514d549d199c8cf3bc4d98f672cb719891f9bc4c56cd59b84ea9642515379886ac865a354c70c75e9496aaee4f0324a31d370c735577270a7c84f76acb455cc6064b4c71aa4ec9c2d4d593c7db658c5dc9d87431314f44f58f8752c51cfe3e32f3792844c7c9d12a525aabb93beca793928b71898e12d46dd3c355770711e4e98e6aac30315f55bde42484f72c2525aabb33e4e2cc7d956c72e2db2f64b33)))))))
(br 172
(br 133
(br 162
(k 9 18 0x3bca913a472074b11230485a4aba215521952a5112a608e45689f548e22b4a9448c11ce50c546090f65a7454cf495c049da0630d4289e29146097622542142bb11f5da2c95958ccaec6bad4c5818d709a6b912811ae8727e95b3d525d28e54cdbbc9125267a2458a13495aa4cee148a98b995771232cc523e7b9cfb310395e6492d2eae4deeb7d157584b5d745f9aea92d66bd2656167b9cac1b773a4c3e5e4bc95a7ea95263f6504d315524a919494a3caeba4bd57a48ef176d30ad4092b59b3c40952526cac694947e7a4fd12bf0bf5489f40c73acd76cb17ec292b3deba47e924ab15c2134891764f59e65b854243c4fdb71f19e5b9035196b2b808bb1c25916ee0a545fa562fda616e2d2cf6567aa6a233cdb26e9f9b72319e77c4c6dc6432d3b2e7495d93d525a64eccb1965fb842157e9154caec2a517e5c53b87a6eab8d34a8b0922bb39c4e88128ee2246c2a8afc21d6ad78188190f47e56bb2d44bd2b48e449593f388cf4893f2dd037119e292bb408c548d8433e5681d455247d3f07e80d7c2fe56876d9012564aee225695a89c46793a8097b32ee22fd0f27ecfb0a0566d51ee47c87a3ed31223dd6a9f2565632c9f16a405ce55afc28d7ec381862b4c5fbac5f887d252250ad5b612ed743c42922d31a6a309dca881576ca5454af724a9bbad66134bf3145562a40923711965993f4ad7ee12ca5996e135962cabf7084ad9f6525f1521f3d1aac548d845accf958ad9f9b681d45529916b36e265bca3bbc5b985c4aeb7d1825d8b7398d74e8bb6ac3c488cb386e3550f665aae4e88932d6f37959731329d85bceefa5866f2b292655666dc3c779af139794b40c30e072f27a70e2481dd45494b2a5c2b8d5e3eed)
(br 158
(br 176
(k 7 10 0xa95289faa6aa628aaaa4998accc266a918799d961e58e2b2f050b3ece33d0fbb973af8bf2ee9bb3c408cf54aae7e59cf7b18a93147dd96af2b2aa2ed8a28466953553153245d3b5549bd2440aa54b27)
(k 8 13 0x12b55d514042950233cd7958b58fb84669424fea28092b256a1545015294923e6bcadc227dda55d01257512922a65692b84606ae8fbb6faab173b49032a71252517b5957302a895770d74a89c2a9ca8a11ee50aa2a51bb54b8461c0cabbbe4a384a12aeb48e752e64aba57491ce5fd1770aa56a25651e92e11c2c162981384c0aa6ab371858f957958db1572b50a0236c8faa495d76a2233331476bc946b9572b2c69fc7dc24ad3325699b845b96aa14048fa6f514c8aba6e55cac509ae60c7ddb53))
(k 9 14 0x13f49c245aa4fc42b5553c2cac77a866ed531aeab1ae67a76564ec6b91f3349dda1c3531c2ab2867d93f95a4f614cd542d5564aea647867cad3a1712dd52811664bd52716a93f25f471de67cacad2de6785faa6c2914c85a93a712444e9514ed5365137b8b0b6d768a518a9fa8618b7d5bd3aa9cad2f05db84afd454a6552a32d8b37aec643ad43286a3afb2b558d72aea8dc487d74d0973a8cae6e35c99b04c51af2b296db19e6b8c173acea622ab52065aa7444b844e89354d4481881aeee240cb354a0435c51afee2a8854bde56916a89d8bb55a24559de6d8cf4de569d1967513747c93779b62acc595b842caa630671ae92b354daa6e511b67154d44709021572b5492b3bc5fb84a9a5751aea44335022ad51aea854a19e73a74628d34cca7a8e69a676f9591f39e06ab2e217e91818b517e912ae65d4656d513e4889d1814ea0491384c092681997512865616e61dc45ab84a135a54d45df3719a5a902314cb4885aacdc21a6b3256b7a88b550d4d33252e645e6611f0f97a3e26f0f2971f2eb27b689d36c5dae2a9123548cf95a449993350bb448d7e5b9862666595b93d8522204ab50a662a2a4b298aab1824ceca62d4cc0942594c0a76de314a1a9a645d6a6558914ea942ece15c5021772b2a522d59297340455e569292b6ae2c9293b2cabfcbee62ca8f879f76f24a274ab528c57684eb85016adf44072aba8f76a8913ad8b37ae8ab19e65a7455a6e6650a4ea640e55245eca5ff1a266bb32d3a2ec529d5152f6c6a770213ae1b8a046349a2ecea4dd8a1d4554e9534cc9d2ac9fb57223849d356e2910cb4e933de8bb4974ac6925274abc8927c0a8451e7e4de2e5bd372a77593c06ab49)))
(br 139
(br 94
(k 7 12 0x7b97960d74b298a32cdb548754094f4dca98d74fd4f332c695bb431d1e9fd1d8228ec75949508f1db373aad5432d1c2b689bdd61a284c196901202ab19737aed2418b5d63985578af5b4c2d7565449c20eb2d30b5d6090d50ce43041658280a14609d6ca40c57baca9528b326e851ee53a2454b849392b30c81a1d37448d740d330111e4cc81b1d378091f61672a15a98b3d)
(br 82
(k 8 11 0x27edead38512286d94d296f4ddc233d474093f4acba98b71385235d18d33e1a404618cfa9ccc679d63857f372df271024ecaeaa384a128e62a46bb49057c0462b8499e1448a544891ea9aa880d5430e3f8586848e4444a86bb3917e4ad6e619392569ca74759964ada753152aecddc21c295d4c36e56ab2ba87cdd4233cdb08aa9e1493d247ba0602214b534ceb16624e85699d68119633d374890f196cf1cef740aa6c33d)
(br 76
(k 8 14 0x2d44dee36d2ca5ac3448875a458b5d186a18e78093f91899b9e4e36ceb20ea195d549990f49eea11ee1b289d19e61a046d933738c761a44d2947b6a862a19b6527775868ed45463b16ba1ceab0e1b5d4c67b1ca1a7f232026297f3720270c9c4e9814089d48caeab4913a548a9574bad258e332b50caa95745ad26a62148fad4c59b859a761a6b432a6ea916b49436c23851515a4553b614096d55549434328ed5a8a931d8b9104d1a6ed548c5d6915a4a1b6148863dd4952db1533457966852ea6d515d69a1a492a86ad5432d15554955256a3ad4c2b142d6068f1b66b8c735e065552b65a744e92b8a9035a98aaad4d37708c72dc6193fc2999368b727f8559692b5186ad8082358e66c5455a1439cdb6391e4ce6eb55090113b65454c51c28a85ae66aa6d13a8118f48891428e7aa8e12462a3b56a62aa6c33d)
(br 118
(br 158
(k 6 9 0x2859917ea921fa511ecc86928692284e154e5419ea9428915ad94808d7558b5a9e14818c19c89b302ab958e1a3b14b492b1673224455ad4c554b0b55)
(k 8 12 0xad0abdc56a7115236c8f9976d5956a62a449996528467b2d3b95d541c4c1be881aa6da4544fa4f6d5a8ab17dd2d758a1970d19d62d74a5db6ea0c795aa454a555db29011c39913b9598aa92570d26e9399695aace431d3754869aa4c52aae14889bad4629a6314c754a46c231c9d25636d8aa92fe95d758234caaa7465a3c6096e679973716eab50cb44a8b55944ed55522972b32a2d6eb2d18a42d744cd8b6515631d37469372576b41d3a0e6d356d55822dcb52ae9b93355b4caab2d4349))
(k 8 14 0x122c528636d47938c750e6654ca3b1c50d6665a76575514786947a78639826691f6655a75ba8754548a93b992a56a21a75152896344084554a76aa224a16b4488cd4ee644353a44d0d3290a5aaa4b3d76ca0db9928f5d62cb4b297509f60b165a50c63aa62353b3318ea9acb4712ba9bdc2bd0acf0a22fd3748b16aa25475b16bb492024acbed4c8fa3450b3d8e47d4f479851676d4e8a16b48aaa65a31c8f22ab293aa924f850c7276666289d80a56aa59431d1a9bb16bb39256609036b850acf5a28457a7553c292b24e95a84c1ae92d31abece499b5ccbcac93d1d5209d96939b9afaa91d6ca0ba4e88331ceb166912aaa493e16aa13ac1186a116e4e7165a6faa9e143a93a4b5224cf4ac2acb4906d63aa56a2738513f4927295d758b3d)))))
(br 145
(br 94
(br 150
(k 6 9 0x2ee8e26ca9d295bb190e8917656aca1776144855146e11ab613aa0487a8a5963e30c73aee8e30e66c10e118eb53a912a1)
(k 8 12 0x31a81051e4f8d142b5ca8bb6349dde6ea286cb492ea5a8eb4c8cf5484d21a6ad44a99b6897083d2145d9d5021c2548f4399d4b19669bce54229c6d9ce89206a9de56560c9409b7b18743bc9121aabb13f5d93f2b49b79176a3d945da26c229440aa42691f29d3354de4c50f73146ba1576639536355b51c81ccd528970833d765aa2426dcea90855d8d539c819ed52e1a88b0954b0de422953115c289594548b52a47a56d45422ea5533a2ef6a8929250ea69fde456e868cd958345))
(br 82
(k 8 15 0xc094bad943a8e14a1d948092750c70b571a406cb4914e41c56b8571488cd21e83a4461a660230c73a662fe02bb202cf408a733d42206913844e9c24049d22e146da54c69c2a99cd5454b1a33c954492b50eca4e93f40d8a2fcadd24549494cc67c349b791965fa247399e39d969d206c570947286a493750d138d1ce7b91f6189dc7d336d8e12924faa4d367de4738e75f8b73859e9d0c3489c2c5b8867aa4878c5a4a1a9121a2682a576e72b6cbc694733cf7b28f732d121b64fcdb73aeceb3dd3a81b0870aec67a254236d03206952f26ddc4838c56d8db7392b36d9ea908336d765959f0da8d14679ce36c752a779315c22247ba747519e2a6f243ca1b9d3b7117636ef2e1408c52a48198a4edc522224869d54236ccf19e6ddc455e568190f6daa45d94e67c36a325)
(br 76
(k 9 14 0x9d27f85254638e7548cf4ea04c08cdb89c45486395ae730ee270a44978c335656b19756156db88eb39c67e156d2b5523852b510e75a90a4e8d536cc324ee74087db3c81b6cc324ee7488cf39d434922a4e94e6794733c739d715a8873ad4eb1aaa72971f33c4fdcf15a4c3451d4b4fe025d666274d56785fc0d8a3ed0333c63a664367ee78ad54196ca4e9035258a4542153a8122a33d8a91b88852b46a99e9d09a4e9933562a3ed8a91b08a92245696e40d665aa74a18c73de5648c54a498ec5708b9cac6dc65711529522a5cf3a20f2b42e150da89512a2b5215434512b1b44e96a62d244ea2aa91522ad3b0d7087513b491ce999153359e355ef611aa2b53ae1408592c216b274e98b4910e5996162aa50d488389b4b6d2461c35432d1ce6d9862a4b511f5a9d4891b6c5708759ce9d334e11d66559b714084eb54619ef7118e62b852219ac740cdb13a4cec695e1449953678b340daa47db6a926f0da88b730c3aacc8533486ad54325)
(br 106
(k 9 16 0x163234524db792c65991b152735106f3690a46a742dcab9692b9292ba290740d8a09aa91b53a5155a1b52a8918e8689daa89d4349fd55130112a808bb33c6156a155531502154c9463421548a96352b45a89c4b1a8a515636391f6584fe14519b44ed77490e22daa58a176891767513ec54a95f0d38530a6d206165275d92735903b9a8f49176954e915568c749475315152064aa75c240d0d27eba8b59cd56022d4c5153a521a17de4ad8c5a2855aa62b631732b6924aa74a4cdec219b38ac60c68a5964aa933a951d692c36a29118e3ad4e4952d2069695f33e8a33eab6128aa49159586f81b85015d90336c46577614057e33c5db1d1343c35dc303599454b43ee9226e5aa2aaacf15ba2cec5992d448eb4ee0416f1a455454e83d16d6e525250ae1ed1422d558e28ae744c41bed66e1548e71534927e31d522a4b3a4cb463581a4d542a57639d3b526c345568afd551914e5dac32d28e70d152a81)
(k 9 14 0xbeb0430d6a5f53b7113b851021153bad28e950a9b08952a6beaa4a993a9115395a870a13b1f44d43b6ce45093a2870a246e22852a44d3f32b2b1d74354d44256a9286a1a8850dd6930d27e5cd3b7b9d63173f21b3b4cdce31c9bad45a947bade493e345fea646a747bb16922348a93aa914254e148198a959cd547390e5bcab958a9869b639ea626e3ae2a14c9bdaa84ea2ac46a6e9790fa9aa4b50eea1bc8a336ccd2ce86a566da846da8e43f6aa9448b3434cd2e2b52a646a1aa9a88c736d4962c941ee5d21bad257955496d5a8f72065d508a95b42ad548aad42ee571a304978e231ec630d0e31d66a12b4ea0ba2293f43aa4b1a5e1150ea12b51253da5654a3db43a90254a9355292b54e9ad5258b2d0ca868ad36ea919456a55121b4c106532d524d20689bc8b52a4639cea18a8d2aa4ada88b5628a10da54a743b9f64365e61a242862a40d12a89748a2eca9a1b7915260c54c5257510f733f2e2fed629d7631d1f36f0f33cb3a99036189d525ce1515a2862a2a4ad4491f18263cbc6396753102e74eaa245ca93f5245d92bbb8c7c49ec81b0c878f743e569ca7f532a69fb9efb45)))))
(br 157
(br 118
(k 8 17 0x5d52b19d54d94ce99193a5e354c18fd748790d2a64f551eeaf92b9792b93848e467240ca7a7f2b20f27aac5430dde2074328659c3cb98ef2a4bd5dc4e5e4bcef2e23bf0a80df53719f5516f9796fa98a96a8b0aa55d2f6cb0f9597530cae8c7548db226bad4ce730ee291404a3a02a11b665986e11de4ad524ad7a809435ff0a5c46daa6f2c18fd1495a4e43c95a3e93aa5c24dd2b17a61c7c4a99daac9c81c55425946dacb2f0efaec7cd8c9c95c5583490bb1cf51c28b5ba8bb44c8fb9e2a256713844e8b54a96154a46cb192f6a4aba2a3454dcc79594918737122aab1e4e2f4a98c981384b196fbfb063f3d2c2709825d54218a6aa449ba852a20e89953958d52a677c3ec29121e89b8487b0436eca55ea636e5ea154893b045aa857a49c77cace1304a9a86bb2d)
(br 115
(k 9 17 0x3dd3d4045494532d029d27a92a249e84ea062a9292a3056a1039eabb152d49ca5b554948bad2a22ed8e4548181a1a205512271516b3d5497444c44d3b0d9690d153452c73d8f8c18c8c12d64b65115939152d63e5e4b53064b7d1514f62a49eaa30cc192a344559a13454c55252159e24e44ad6023351332dee334ad538812026689163c0c115022059f13122db12240b2d3a991525256621a6daecb51b6a90ef196a9a2abb49176275b739133779476dcf63e4ce26434ad95baaabb392de3bec29bcf64e176ad851c7ea385594868bf54d14c0981c290336d533d8c96951d551769986da74e371166e1176a11de4490332d3a9192a9442a7247eba4643863ebb23ef733c998e14663e9cd945d94351a2840aec385335da7230537a3a264a1195db057917640a265a2256109f60889708bb386a2590b593c048fab67abd28a8a8a74c95543525448bb40c93a648aa260217ea313a56b1c8090349cb72069b13381b853a106599b681a744ea94aa4650abb25a8f945b28bccb5124644dcb53a8aaa502176aaa744e89b5db842762a2069d9291fa2dc501389494044c99154a4f1509b639134960650db69d1279c90d96a4a894893916328e3e47e5e56e4f150919cd748fd16a2d5)
(br 109
(k 9 17 0x10f49d0711262a0e2758e93cbc4ea2b89182c327a9298b2d53e55569122c52d6a64046396a9d15544b148bad17622485254929f55224cbb6095d6287d5256a22b2b22687cb53328e9ec7d3b65083a8cb3608a331c40aed422456a4f451e1b2d4e9d4a2a4a214b5d69154944093b1f466ca44d2521e83c7c87c9ea649d1f61df49298a314b892b15609152bcc12fcb3548b2aaac72aac13153a8d0b3488a72154218e9f234a8cbc4f8e2c520e97a4c97a9d5231d2717e97a4f1518f33122a38a143c7d6a25687913a3b1ccb2e2a89c48a8ea4356a9108a1147563a0462c053a991654296aa4893e167247c86b0a93ce6ba49eaa4045ba7e2df0a59d2f30ee62dcc38397f1f0b797ccc579762ecb7898bb8690f8fcac48a6695c668a2c283cbd19151bfa1ea3c7c26d3b279e8eb28e709c447d768116a49d76a192a949793347e4a61481aa55d16b0da88a4a731551ca298b1f29257462d163e99dc493d848aa1a21f1fa2d45224b525554928ea2662a2dd3b7124f6140857cbcbd95f1f21f3380b549693351cd2cf51230b5d23e97d1447cf4a2b86a231ca323e87aa4496e251eca214ea448599eaed025942ed123d14675176a2ce54228e49c7c54ef25f6ca21f459eaed8257602bd)
(br 106
(k 8 14 0x9924f4925739202678cf31d7640e325bc75aa45d5769cb1cbd8fd14818f718e75c7d27a896b187071d71f4ce8a9cc5431e9bcacbd525ee47d37758bd4adf7250bb266a9448f78a9a5b2892d758a3ad0321ea94ecb4548f747d3e67915594ba1ee87b1c95a7c4ec0d0d4994952896a1e58eba4568b912caa493b9d2067b9158f969b2969ade14a2a4b797091f3dcbc8a9628f74ec94819d6514b7708a9489033ad03152930d11f734b4abe4a9cd76e24e487d160233ab2cb545b092b2cc4cc0c83a06a930aa1a6e8fd14bed76a32f)
(br 103
(k 7 12 0x30d55186515275dbbc4193f49d762a5a6f71196392d7ba0e31d0d69c4c51656fb15344c8d869452750d2af3f4f89d25a65d15521947563c3c2ecaf2c70d2cd42568bb44d3a515152348796f655482b58f1326669bbc69bec7d9a665bdc594cb0f4c92b44c4893a20576ef28a7bc34a29f64f4bb2a2af87acc93aae4f61e4f66620f1315f0fa2aa54a28a516a2bb2a2c72bd7b2f)
(br 97
(k 6 10 0x4bc86a56a4a7f1f28e4965e2d4c518a4aa9e4e6150d2a262d14a2a8f3d8fbbc69abb1326695a5e4b53d93c0c51e4e5163efb13d6292f2ab278a9159993f4363f07)
(br 151
(k 8 14 0x8aa4a4513a75177651de86a946597e59a649ea4a8d0ef40ceb5d99659af44796749cb3778bd578ef538eb5f89b3acb31034e97abb639ec759762bcb52a4d63dd15ae9272fdde5694531c9ea2a86eb45d98e86d945fa349617e759aca2a1b5d3bcad378f71f73d24e7bc954a2cc54b1c69a06759debb40a7c7788fbbd1363aae23eef538eb8385ed1495c5495c95eeab052e3e58e66bb779a67d9152edd62a641aeceb18eab34deeb7)
(k 9 17 0x83d247b9d72b23f0d40c959198197f758b4bae0ec718a4cd2b92927aabbc7ba0e3ad8e4dece49cc78192d496ba4049d86892dfd0f27a62cad5577e2480976102c732d3a515194b5254495d5258a5152747d191df255293d49463c34ea3acbb1ee9eaa43be4ac10da3aa857a5e56922a7ba8c69c9c8fbecd2cf48aafe8c9155564e3dcfb92df48fafe8c92b92a9496a1a615499e9f67517647d2754925575823ed3d50af73618e9d12ac522a86955938858f8c592df462a7a92a948a9d4a2af7124ad274055147c819ef151b55a8c762a2a61e4a4de3258e3f3dd6a7c5190f478ef32d4e294d3112bd578951745aafa992f58e47d0f1ee878bb8fb1c63a3e4651f198f741d1f3dabd2645465b148f8c77b86b2b472495024522a8c8c58f91f92df45d98e2ecb34989e93abb409d469996a50c15d9d663996bd4f895c1cf71ee83c7d5647c8cbac89bdc92bec87b4c968bda29013deaa43cbfc7d1949d25c2925ae9147588faf4c77b8a2c7c8fccdde7b176758d37b9f69f5bd4ca2a1a435732d3558a9472b6a3c3c7b98b139689fc56661df2d8c8c73de4a3dcd31d665a2669dfd6917669d4ca2becc2a925cd525ecf63f6516675915106eb2cd8e224a75f9a644c92bac4cd8e495deaf256b312563b4cbf49863c54699f659c9c8aa7b1f464779d7254f863c550d22a86c7d330f76388977c9492c65568d))))))))
(br 163
(br 118
(k 8 12 0x51481a8715173a2c4c6d8dba89139bc6481a925167e40d499b8c7206a1b6ca5a86c329e77b4e721c3039ec7c48886dd67257486dd69234cdb8a8dab1e7a2fd434553daac9c638c12929eb6ea647e9653cb3b848faa69bb0430e3ea181cb43065a3bcdb898ef1df071b661c0e2a5952d2a36d8c97593ccc9f8db5d863a1aab22a86aeca4aaa2463286acdee0d5abc64699af45899195ec9fd5c55d14438e2c725aa4a3e515429d4ddde1aabb34c9ba8ac30a1a1f2e4f7022457658543aab1e072b)
(br 115
(k 8 13 0x4f50d4652724b432061270f49d76a5ccc97a4efb139978c13de4b1314b30e6621ac325e2764aad9194db1e2626649d36adb1cc3818c324e9689b92b1df61224eb1cbf6da645da4e899f626c99b1cbf12238aec939f6e1af91f20e89a3e92a4499a5a929c55624b131f7332fca2a4ab54c8adb1cfb2273367b542de26555392c33d938cad75458c8a1aed138f8fb176b3176db92a946d88fdd672385494e6ba112e123ec19692747e7a4cc8c92f8fa5b791c2b0d953d26f51a287db8444d13510b51ea841e8bb448fbb28bb9eb064abd)
(k 9 18 0x63a8a18d7a2fd4abb28ad3206899f6b30d7598f76990354c62bed1311ed35da7c5f98e44cfb59847c55a644ceb1f77f25a92e648698e3dcd7a9d94af5da1c514fb3dcd75d8f75992b69925275d6b728a5b92d1df9723d3f1d6bb8aa3289903868eb44c5bbee4aab11f4ae0654d192c292d1492cdd0dcb88fc0cfb47a7e4662624b3323efb17b1318a9995f0314b92bad76c3103a298a5250d54475c94508fb54a9286a7c60b0c449493eadc4f53a4b48554a06ca274c5296bb142224b28091443d5365ca8c54951a284c52d4a4a74ea14e4989162aa447d3f63ad4759036390f4057e9d4c91923f3d37aa8c9469aa247cc5708af2fd5631533455292518270aa2bb4045772a4f6ca3164a2ed1f5468b8f31ab892547d82a8a037915e20576b314e41d615dd8d7adb166639033ec599021bcd8c735cd32590f44d3e40d2b3ec9f8855d8852bd0319e6c6396640cd35d92c639ee69d4d0e2a47d95e330ee5792c7596669d4d6e4550d1f7255590341d8624b4524a2e7975ee8a7115792a8a81b894334c752aca48eb952daa2dc45d98e44cd34f854a06bb43993495562ed86e148891516c251602207151f67b97b2523f45a8b54b990d524a9b290f44c899f6a99289d4cc86d968a628db21e7de5c3bda68f1f73f13a57a3f134c92b28b13256fb6a925434a895ea927a44e8b7321f571df1f2a699d254a525614042aa84a2d457acf)))
(br 118
(k 8 15 0x10ab516aa51769d15e56a242cd035a9034e8b542a6486a725965a9e91f10b0fa2aa48a9654b61e4552d449132dc5f9a70f4cd84869bfa597da79339695f9c8d331489b3c95a1cb3a1f5fa293743481a279323e539de83d9c751770f708f721a7528a8c8a98a895d161b6719e21d7659c3c86a7b7db0a4443565a490f1871f1365a97713a2881c9e7b0117a2a54bb289d31eba9c9852f67a2d47397d81aa481ac6998a881a14a193789aa4bda2d441866d11f5aaf443abe34dc25958db0a030d203371b65d9018195f99a3c22a768a24f6d24f8513a8fd9470a3f45a490f5148fa3c54cde7a52545292456c2a2a3c81cdc5da765aa1332a488ac0d1328b0f708c72730323f2b4399545481a3c8aa5a9d4dc8fd16be4f50f27a8518f65266634ad89d157ac1)
(br 106
(k 9 16 0x2ed7b2d18b2520663a4b451859c91f4ae8a45486a6e8913e9d969153de4aa925a39ece274be3aa1e928f74cc8aa3f6725a5f1d52543c96454c53792552a644fe2a47d3323f3713e62d3e4a2fb1f3dcb9c548198b2521e8fde457e2a47d3a2158b85a284ecb45a9672513a8198e5990f4ad15c2711762f4b2aa475a1e9d2b65a2f64a1d63ed6f1f49515a293f08fa76862a69f2552454b1a5fd1247d033dd3a13b258ad16e22cb152a63a933b39335b8cf87cb4b995f2de2687d16c281206a2a4a515435b6ca47ccf4e8bb3a93917689d15256294311a67ce4ae91354d162a6156d4355d5245e6fa41ece59d2b8a91f4ce2687d14188b544899ad4ea5253a4ad4962c96e20bb81a1f2d075c2ce483a2a87d146395325708cf4345cecebec5495a2745b0a441b45ac3486db5659c92b50ca1903be903b396f1f2065a95f50d5f1325627e870fa2c04be889244855970a214311b6a7a66e2134a7dc44bb8495a0e912b5520afcedc4ceacb8533e3ed034baa495b8413b03368af40d5291928fb38481922595c32517ba5c56ba0c57913325132598a5818db40f3a2650b851f67392b87a545daf495a3e67c97709033ed2256aa68b51)
(br 103
(k 8 13 0x96a96a9226998eaa10ea48a746da145485faa440a762a0f740a74cd3a92d42d94292c74dd0d5089e9743e90b652268d54c945d9333ed525690d13a43d5215ca8fb13a7ba16cb4515ea4b1458551548cd3a89733412865a8aa440aa29d928b9cac89a034f4fc73d2c89cce2a12b386caa8aa4a8c9454c568a16554566a9274cd428593354925638aa58a9923e43d1f408abb4d2747e9213340a4f61545524fd3721f3d226a9ce49bd26ba4e61a55c779c291267712a69bd44aea92a19291f435493dc77a3e47e925961abb18a5c5663861aaf21e1c491b8869c3c5fc7dc21a70f44ec243d33a8aa68aa5145bc896aeec2216025148f28abb31d01a889b8aabb2a2c72a542bd)
(br 115
(k 8 15 0xb8971a294f2758e4f552bb14254b2c5da4eb32a665d2c4cd764952765d0c8fa4efb13963c4c5d98e86a2693c0c8092d133a2c3c86c9c40aa3255d85aa5c9996a28551a2aec56e72284a95db1e3e214b549486d15eebd2667b9136b865c548fad45fa752224f3d18e8fd160231cdb44c4e94eb3879153ed5a992ca9c8f7ae8beaed191b71f1b70f9e94344c7797a2f56a7b8bd54c7e8a122546fe47d51b8aec99c3e4aa5)
(br 109
(k 8 16 0x4945da250111fa296a9d3144e96a628b5929852a52513ab5112c522eb4508c12c85da74c5808a109db5a26225769f11944f2650a4aa8aac428c74ea042b95119c9942a897f9290d285512572543d3e274d741c81b1c5498e86903479bcae92563a8a86ee4f62558609a8925a929f56e28432aa48f90a9d40d94598915a85dc950d5093d23e8a96b2d4e9d4ae93d8a98a47e4a8d17627abb5489eab6bb1771f6090f21e2a67a496b6bb31f1f4093d24a87cccc7a569cc7d422ec43e8aa90bba2a86a280af4509662c71518ec513e95c7d6a40d1f12538b14488e29329d525153d125a89c49e9518aa446b98e8128abec053a9910a9c8c52de9cc7eba2de50c7d1913b0f9e850aec21576ab2a29d928a8aec8093b0f1772514e5b92b404b396f4a3bcebc78a92e6bb406f2244a74ec7e8aa5)
(k 9 15 0xc71ef3f23eb2d4c2a542156efb69ab142b3d4f0a54e961df6dafce4d6a9e4fc65d4d6fa5abf51272b49034dd53528911766518fb52756a1b5492f58a5856f55c6395e4adee47ddf7306d6398bc2da62a18b030c581b1e4e59e333d1993a93a3dd99142bdda8a12745dac64f7828129e9ce6463e064e55389aa62a4f4c6a1f991de4fd3d328fb4f56a42aa49cac689a1ebdb289f5258b2d0a57b8c744d8a4f45ce576f25a9eaa3538ad7477a2653f324f549c588fb794925689b1c95dbd5644c2cdf65453377aec7da1ea71f6c5a987bcad5327aef9bc9459e065497a4acf71430320662af461bbf2e2ceb9c0cfb2074b54d1e27ca495227ca15e8f48198aa4e3c712fd761970317ea917695af431576ef5286d2d4c10da615024aa8459ee6a918f818efaf8ef64e9637248e1422e46d39532618e65914409525d50f14ca967b9ad3658a8a9af45e98f33256a1d461e284c51f6a910f548ef6098b9529295f144cef21667a2eea23ed8abd17a4acef44aa25258aa592d148398e8990331cef44e3e40c6194377a271f2275b5d857d16030d)))))))))))
(br 94
(br 184
(br 174
(k 9 15 0x103287515153f233391ee50e4250d37a888960c949f9032dd2b9092ba8a72ed18a29f75354519d654b1487a7e43e87659892ba8943287653142063f3f2bf3728eb2cae8a43cc51133729e35e366aa262055636d8b43236ad8a32a4a9b066e28e574709bd1ef22ece162d164b0b13132931528e12948590a2eca95290b4ac85392162bdc26095b3079325448e733d393548599e2ecb7216813063e2062687d1485a8ea183933c6aa25023dd0b7090b60c96f22ec8921687aa4b90bb3c8bb44b846da1731628a990b254e4a78b7bc8a9a86a7aa48592a0467a1663ca2c2d53312368fb06ca43c87abcc71b639d8f254e48599e39ccf44892b55523547b905732114a0e744ed454b564a9cb86a32f2b643d37769b5a882e79d54973516a844e54859db754a8e12ec47d764bd9e76aa453dce2edda22722b0dd49bb22b0e554a12ac723e85aec5da24858db97aa4a3ae58a50cada5e85b143ad0a4bd1b54983651deed9890b0bb7ba16e120419742c1216988a9a15c2c51b6214a94090b215c247cf760d9442cc14f8e142e8e22ca999e8926ca1dcd77799290b5944bd438fde4ed23e679b636d0b268cf36d1251d8a2a7432eea976c843b5379094395a362264ae11ee36e3e46dda50d2bb2b068a4c48d8f792b848fb06733b)
(br 146
(br 145
(k 7 12 0x46c81a8c61946eb112b7a72b52a6958a76d87da36475959ea91ee14e7328cf20d6470ca7b548539e4a99c8a8aa6922945190b54d44c51ee54d5263a268ae128ea1899aec26d195d9d50a23765163a9de69214a42de68a812de5250a54d6a2ec852d4ea43cc72ed8b3128a2e7393a94954ca9aaf45bc8a9c2c7ba34a9aa6cac1)
(k 8 13 0x4dc9baf255d8b452f349173a1a6661ceba2d449ba92988b5d445db168b5f1de5f573bc98a988a2de4c5a48a1b6cb791f90adc95a676ba8d4ca195250d8214e47a4c54d76958bb3aa050a50cc103b315ad9462a1647c855d43c9ee54ce45cd53492e65489f2ed122168562d15c23ac3dc7542a92a2aed022d5653166247c7529258d0ba2de45b9b76560cec9898210b6523f392fb457091b27f1f33c89bdc4deea46d0aa2aedce54d2b2a6c118aa9cc45becb491529592b4ddc265643513262a76a224b9d4ef264cbba88a962d1617472161dd4f7090bda9375cccbd9cc299f5333257d5ef242c5790ae16290d54cb48bb3aa04a3b04b7aa642d82b5b296521667b166242cb5065548a2c3d0219583793169236ca3b5487a6eaf206c7216b5216738b539cf23acdb23ecf548850c57321176528af36d1243cfb54b86a32f))
(br 162
(br 157
(k 8 15 0x10b18e57dbc47d234de1e4fa8e36d0b95aa433cdb548e75a8e757a15032929b91bb99472ce5642d124dc73ed497ccd52bb09f2bc62aee3e47d0d958bb8d8e7918bb28f6515ec53491f2e63bd2bc2885a4d446da16ed1f695d955223eaf31c5395e4f84b13e7754d0abb1de95a4647e36a944b844ce4651d678f88faa4ad23e91aec9a16e70aec47d0b5da148590a1354a6aaa6ca1ce39d2b2a94aa91472ab1ca188395aedda2ec6db546d44a044d90bb091f42ee650d1f268f751ccf2570b4497f4dc5da17731763de865ce6e42e27791b670c36a229ca52b487a24a1a0450dce67aa5da43cc7256bb1d68925e85aa485ae58b210f628cb7738ef6191f4aea65a553858f74ccb19db1f1cf23bc86da8f1f1b69c9075da8f1b16f231ee85caecac1)
(br 163
(k 8 13 0x42cb1aa71f217212172b10b548e742cc5908652977912354d9495bb50242ce760ea44adda738c59191347d2b85e4c97937644bfcc56d76885cc71a2da70c7ef23858b7d23e958ef2d2e19789b5e565738e72971f4851b23f2b85d9c2065e608bb27f0b8f91f1030b9590b3164220485a249ba9eaba3f7919e60d94c591adc91a1648eca25f7910b1cd9485bb4894092f42e4247d377093121673de49fbb497a24b9a9f6560c3cb990b3b66e47d23bc8e78693723e4de36bb40eda1cf375e473c3473ed64248cc6db5c351)
(br 133
(br 96
(k 6 9 0x4ba04519f4652d48f88148d4647ed24cd2ba9bb425a3e205f648ea7792f2b49577d923a9a248faa654d4922e3665cb4aec7bcfe5765)
(k 8 13 0x264189544be9e46ea6b508a24d0a1056a1f477a4c87a5f230f2b754d9495976ed0b75d8878c49590552c5095a156a7589f266959ec46e93655489529c3daa4b59378da25775117650ca39192f8f8a31766523623e95aeca987a16ca54c4ad536523f7917654cb954994b0923a4923bc9549a2ec919464dd235495443d234ad7628d5354a15da5e45d2a6652a6329b51281152525378d8db8f9431dcfb10fa1d4ca39187daa44daec77a8e56e11ce6b8d73b45ae1ec59891f4c65e2d4a928673a3ebb9f8d9aa444ad4a3246b9aee5721))
(k 8 13 0x18f33c70ccc90bdc5d9b62dc9a43dee2dd131c30f9991f31d2167de470aa654c7db8666385ee23f2167a246db1e39d6e2dca923ee123ec1999ee2959f6518f1770f708db33e42c52fa5f51b6a8bb738b736d9e36c7dde5b51b76d908c52ec6dada8923ea970d445b9522dca914a4dbc89533c85b285526d5f0a987d0dda2ed1250cb70b78f8b767d9467b166239c73b3ca1bde425248795353e66204a98fde487977a9bb4115526391f3dd7689176c5708e74dc709ce2556f1f1cef715222d6f33608739b6a91ce852576f13f030ee4494346d52bb1766291239ccf54973211764a8f7448bb266e754b86a323))))
(k 7 10 0x7917395840d8499d4e474929247d4770891a6ca1d1d833915e2468da656a46c46d195da050a6258331286a89619c885a491f316622a69f98b315445ad26164653924749a3db4ca94fc6ada50eea39c81d1c4a94b2316a39d23baa24baae46167618ee791c66a22ca386373b182a588138577231ee2cb0f409c209adb60cbe921ce791cf471859db06730d))))
(br 178
(br 145
(k 9 16 0x6e46918e30d844db04549538cd4454e022ec7396b3fb08c721e4cd4ea25b58349146638c75a98331101304548f4305435d9538d2a375176a890760a16930d17654aa2508c7989822365dd448daa7312168cb050a21b4318e8197da4cc49c90354c8918eb9d08c74cd4431d1a54a8463aa6c1ba8c342c54d1ba8a84a8953313056b250d24c8c754e72bc8bb31cad8c7af96e5e547a1883aeeda1955381408952d4c0db4a95086920463de4639db39608bb2a4c122e9f93fa9a87b51432d8cf4393359851a1473a560295a046097644cfe62b0ca9a1a3de8773b0880aa454887bdadc8194754ef6c528f6d2c2a9d7c73d0e632d2860c2bb2a692224a920e26d8e690c795a8e9929e9f9ee57cb7bf92f216e73df1a4fe8e42e5617cb76ba0442cd24c8bb528614a96a51eda54a86c225fa916e518fb638a9106815dcac39cd72f86bd1efa45c0c6b9ce47cd7c98d739cb5b1efa45885a956f5316a1a44115642984254c242a057618cc8a1e30a6450f1a8154d2662256a3dbd032deeb11f81a8c738bf33e1642d492172b2170398873194d530aa49587f3b66250ad4254a55d90ab7a0628d3253d434486b4cd195490f4ac95a92a9988952a46ba1e99308892549950f46a242cc88b798ee4508454490b429a45d92b4c52a42a058345)
(br 157
(br 96
(k 8 14 0x43c87ccc8798f47176468ab2bd125755246d2d22e8fdd4ea21e99d4c99dbd610a7c497db4ac31b4290b29cc4a368523234a24a15acf43848d2a63e9793d31e5610b3d57637490bb42e7a34887a14969d50331133428592256a51e5a47d1baece497a3e7b8ef6d88117747738a7176b70ab77d1e17250424bd19bc885257123dd0b1c234aecc4abab3d1c499da85caf225246dc7cc4c6c42f132bd891b466c345)
(k 9 17 0x2ec4592ab51d65790b5da1422d564954626caf15ea34295d25e8dd152a44c58eba42c947b92b63d24a3cf51a612a68d913ae8f724d6342e4a214b5969634ac8fab78923e8dda5392668fde68a2ed47256a518e8d9e9e4538615158e51d2b578c74b44aed250ef3452568dcf576892167b8a5aec86d1ef24ac32de48de267a51d899691f42ca3de68a47d2b9c8bb175329da7d28e539ee76a148da4aa475a5aa285dc2e7a4f55d07a8cd16f20bb1ed152db48751247ba1442aa6921ee77aec7795263d1d2b18e43cd51e44d966855d8ed355532d0a31e485aa4ca59d2b5754a54d2b2362caed0a28c5dcb485a14eb3dc0a042053d1df2d0e19690b8de6d763dccf4f54912f42ee67da33459591b46549a391b5145d9e4a925a3b636619cd845186dd4e1e2ec6da8c87aa61a2151b3b48390f3ad698dd769243cd0af2195535d9c897d4c54c5c5497619e85ae8eb5ac6e7b011a58692f13270c6eba1434bdc35d9c842aa63243ca3966e72e643d6e40e8f0b256ed3521e91f44d3244d0f17ea3c7f126110f958bf2de3ee1a2d4462a5676a0221467a367918a5daa495a7231e1e5d984349530110f2dd7639d5281438686bb0f4cc87a8c87bacb99da9e92f50ebabb1769ead61646d874cc8ba3eeb1179688bb14edaeb1c8d90f639d6a31ce8c8ef8daec85a7a46ddab5b186aa365cabc87a8c39d02bb21634ad5673113e2373d14a8dd1480a547bc94289454aa4a3a984b188da95c2386861c345859e5764e53d2547099f450bc9e5c325638954e475273255191f30cef2561a63f4523e92a3c92a3ec721677c6d6a1b7893843e94563a36b51ee979b6606169cc9552a1))
(br 163
(k 9 19 0xbb3128fb0499a7b6127b0128b3110fa2d4444d763acfb1773350d0323e8c85ec344f1e3ad031ee53aacc31f67b8f744d56bb43842c9487d7481d16f254cb54b545545394f6c629cf759b84496f2a4ac2574a5b86a28091398b5463a02b090f9895d626a2cf1038ca36899032871f25b013dc4db3ca1a6687a36516265b24a98a5a112bb708f74c9171e47d39226a1c9480cb45dccef246c99a73452868dcf48faa631e1a87cb6c61f7252871943c92c4d66e725643e5a4ad1b9e89ec7c6dc6e72a492b59c5da6696a92a1c89534f539c088921495b139131381609034f481ce549809132731b466c25147ba932ba88205765ac4e62ed0ab2672b312bc95d4af02811aa2ee564aea7512baa1256a9a36c1929532065a982ed988b91c3751728da1499a36b5266ed25f5da48c158501296385318f96195a37751f6606364aea75d2625a636b59e9894fc5a5518fa272f1678ca27332c635e064fd535d860aec6bdad618ca1e27ebb89cc451a06544a15a8ef284c4b8470d44779337dd85761ee6560cae8b0b103639822e7334ae9240d3321f5d9c92b3149888f60a1454843b1e568f93998dd40d3315591f4ad8e38636b59e8d52d45bb1c81aa495a62811b67598659b844ba8495a0699b065b17)
(br 133
(br 162
(k 8 14 0xa8c3c5d8656b85da15833d18250854b5cc6aee3658551898e12d3434f61f2f236898a34f8a9304a7a26eb23f036b840b5c54b3c978c554e9e9e953b9c7ca9a87192ce6bc4d7629e50ddf6723e1537397d24549435dcfcca859cbd435d92f2a5d75d87cc41df1944d7659c5ac6477c4dae3bc5d9c25255260c6c70cbe1f33322b0852c3d032064cd45612846bb855225c7797e67aa5035185d1f46b8d2951ae791024da1426d02a9312a4b842df1235dc3510735292aa130e7b8ef8cd8576134ed1124cd446bb84348a270a856a254850bab09945b9ae810a17baad832b)
(k 9 14 0x2155d18d1de855d8991ae34d4d6a29e856090f3ac54dbc4096eab0eb40b5453d52355d75121e205566acfcb49d6558eb6ad0ca79d753aecc4a9a5e54e3e54cb59582a485304a1aee3646d566acc446e1f2f1aab4caebb49156a88d7156bb1ae55aa6e10a58d9565cd442aeba5aa84b1a1ec1a1860aea5ab5c54adea9c3c546365594f2d6a6bb9989b5cc1eafcb9a5f511b6ae8a94cc3fad4c16b949574d52676f2ad764fd3c39e3655973432bab4d4e625445469235e86ab182a8a6753146b995c942a4b5989422d5824c4b4ad45766250bac5ab05ae5ed0321f5d526c62144cad455d6b2f8089743d7523f4330247ed35d2ef4b13360d2576292c116a43d831f1c25d58250ccc3061f2b2c6aecc6a64acabdd498ad4aea2e3de578b2629993395d4c6ba0239d771b559572671b2a63dd75abcaec22c295a14c0ac698dd5733d))
(br 139
(k 8 14 0xd758d4f1da509822a66796c70ace56306c74b14260cfca992b808612a6c228685609072fea9b848fb04a1969434aca13049fa5701aece4548651969f2a6ae94a54ce45496b2b7088511ae1102d727c428a9409c32bb08c73dc99a569cad54227cf72ea8f9d454ca1d85819c95387a56850b75388d9fd0a1a51250ad5821b7430895a9574e56942cbc63a0e678cb7bcae033d23632e7e35e6652ccb2733316363cadda304999828526695dd495a36b59e8a90c795c048f92ac1aed246b98e236991e56a609131af532b73f1d667d3e5a63c5b43c4a95f6290f3cb1c3153240aa49fa92eb0d2c1ae939404a1a663bcd743d5e4058e23d824e5015ae3c57a5a406ba406ea1d5015aa1c8787975885608a75aace7b31)
(br 96
(k 6 9 0x10f40440f1ebcc7c5e59158577332667b8f724b1fb590f6d93347cf7408b34cd6ee1266a2a32226364f61e92b9c8690f3291b43d0a43d6aed)
(k 9 16 0x852d5990f7a18c7a7a97891638fda47b8f710ac5c48bb2a74352ef3251638fa1e2c71f16e7bcad0fb4899c3ef3452326b9739595dbc94528b1bb4cf46357650dae46e562ecc518f431db5387d249e9454290f44cc24f4ed2dcdb27aa53c91b4ad1354ce4a9aaea7a9653d4bbc91fb48c6c3c853b6924ad1b2a72d9c8b31b6c710b1b9ec041848a1f5525a91343ef22d6d233e5a928bb2d4a9a48aea724ba9525075295764e525639e48791e8dad4a9708951d602a12fea9a5628701286a9aec5d89faed9f454e6260c5b38cf50d1439d0aa28fb5acf636206336117d39e8a465da47c7390f4acc250d15191ab254c835553ae90a2ed6b252924acb78fa1f45708bb287132871f0cf95c3c67ac62856b25c4d4419eb923eb729d8e25480a655e1aa8128a955d857b6c4bbacad9da50dce67aecf23eceb0c23c8e733d02bb428bb3142658b6313246ec6cf0cfa2b9c4994540b55525b4739e4a923e80a656b31)))))))
(br 190
(br 162
(br 157
(k 8 15 0x859445bbb487a8e408bb51e16176e78cde43b4434908caec42072812e64d98752568b555c87b9cdb9ee24c48c4de4edc8a8476a3247c9edfd0f23247f22ced1ef2294b5c4a924f5194aed20423093f575137925652cf4ede284ae7b8910b492c8f748c5dc7d3d10aed568ed2468fde672e10af4486da2552508c318a61285322de5d57689112a92845492146cf2a570879284e116ae70fadbc48a9b6c5dc2c62984b1a56919378db84b2152991aa42b855b513523869243c32aec40d1c40ea490ab539bc844952651b6a48dbc4a1442ad67ac1)
(k 9 16 0x5e5370d32b21e58e7f212e6308bb7694f9e85baed8b312565267a496f24c4b5c6b048d94fc49c3512a29895d9b937d4898c7ec618b3129698aa33d27b3f8788fcf71b5f21e35c6bb8470d463e62443c42d4de4c5928adc867e59ce7312b195b8d29ec6aa2d79894f47ca33225456a60c3cb4bdc5455260d5e575319e858bb768b52ec53e162a54b8d2c642ca98da5687cf454a1e33d8e294a95db166233c7dace8fc2c24e16645796a84d52e348590b4d8f75b9494dd52ed2167690b348a940a2642137132373d3dc526f215df65252b9e963b4c2d8217689216a914a2ed12549658d19e6d8d58f8cf89a644c8a742ca2308a12a450bb47697962b6ce7109975e71a33d0b56e26a32f1125ab1a46dda2ce5ba1e5ae3295c2c2a573859ce2656a4f54b8d1b62a4ef85b142d53695bb6626a45cdae7be245f9ee35d679ea7f791ae549aa5e54b8d17689167858b7448b3c2f1b2f26e3de7a35454a971ae71ee5a931af8b54d8ab5b8bdcf52b4dd52ed90898986ab921b98f72d71a59d9127b21bcc2c496f2e731290a623be56ed60810de4c523e47ef2b4cf53f312aecdcc8cac909038f91f95bb4859215a67a42f1ae77091f3b4e7206739314af2239d2bce937bce2473a56e1a8d1cb694a2df3f28f3726e524ca52e3495a6e89152afbb64248483a339117662d2453e7e9bde4629da636a73970854984b5216a50bb4dbb4819d643d8ec5988bb1ce7bbb4ad90ba48f79fde5822ea89284a4aa46b8fb449648dad78d25646e622b4a33ac6aaa4c22dd429916f959495b5799bb86a323))
(br 174
(br 146
(k 7 10 0xc526f5f26e95d4cbc9819b9579590b26e891829bde5cf47216304e1a38a19c98751d5b4c58a384b1c2d5b21673c85395a5124e4909832fdc260d1c3ae1763bccec1aab9884a5a8fa9644a3a16c1bc98b2f)
(k 8 13 0x4ac2368e4ed030128e1c33725f1f9dde551061d4895d1cada8e3855b3bbaa145468e47d2b35285256792b6a99d876d1d179b9514dd9597a94a8c642caa2384c1c293b06d9dc04a3d45aa694ed2777905928d454a5452f22f01256e162d24a883954575529a157ca7a7f171765497240d3242cd33b1b5b1a1e5dcbd8a52c42c424ef52c515b9dc05516acc4609c21b751c29916843de4f61545311ee9db85aa3b481c04dccc47b9da51c851e676e1629513854b39))
(br 146
(k 8 13 0x5a4bb4dcb1ae4909735f16a5492b709425e52160d4c8f90b1d77f4f8ef36e563aca92b6a12d3751ce60a14709ce31cdb50ad5773b242173212a6c1429672a656d5721ba9815a8b3a56e11d6db9d8f72ec675bcbf73d1c73cbc214b24ad273a97f296abd4c60953ba96a2ecb573d1c49e8e204850d2b55dced2f9e90b51d3b10a56d479db843aa843690b3ab06f24ed8b491a18590bb4cc45cdc252e3e678e12f2a98c760c8e8e384c50cfd098b7524e1a54260de67739)
(br 158
(br 98
(k 6 8 0x19431e2e28c799da34ba90bb4af28923645cf242ced2731730d848c8a96d9c236e5f51216144a93696922eeb25f95428ab4ec9cc5eeb31)
(br 82
(k 8 13 0xbb1d6891c22ee6e2ee365c9e4288b93c932a915270e1495a3e21f2126ea18b88bc043cb849ba372124e8da8676405539793746c95a37171ce558e78dd1c3c912508214c4d24cceca8cbf2a47d6b2031723e4790343e36484e19b9573b10b8d9219b9574715698cbf6a236e113b8dd448fa36a1c2ad48d870d4e2e1a5372268e1a5270e6a19d88154c75c5c25d022ed4242c8970d1c70a421ce85aec75a8d0226cd33b2493754c2c2bb858ef7391b70cec8d9c3471c2285d7173c83be575324f5f121738bf2de17472a6819034f903a390b95a7317176408f245c40a36a3c8531d48a32cced537521649c3a1c86998885a244c854966162249997d441a61731288a32a454e16bb2e4ad1463dc924ecd22ce04758f746d275dd84bacc50285)
(br 90
(k 9 14 0x55cb3cac55d2ca5a5646d4b809ee4c63f6b0cb639569bd7c4c6f646d2b708933ac53b2cab549394c5de3ad6f53236262d725680cded64ad1faf97f22e47c3cb3a7d3f4dc4fe2f310abb5e42508dba8a631f21f2ba9c2c93a3647e2e5fd1b8590f49c60c6dce40d2b21f1b1d6cd89bc0f123aea638587172068db9c485561a6370bba91f49c8193e46ea661c5c908d78d91b9b87555c2c478e18da3ee7dad1c1451249d3242ea249d0b144991db61217515095b2f2b09a48da4e24e594291b50e25821a4992b6a9933b598cbc7390b47c93a437f6a57649e5654ec6544c1878a122602544a1101859b6544a12e6a9109211ce8487ac61c9a48fa672a0d20e5121cd53211ce85c0442d53311ce97a3ea123e938419e55246d42e1da91f27c54d1d2b2430f112bb2a2484a1d09493490b1cf47c491f31dc2751472a439d093251f1247d1b2cf4770ea4544f260a6259ba91b2a70111b3cb848db045458e8da870b3b)
(k 8 13 0x11f4ac8ddac93a575f26eb5aa6256977b853d4dd649c9cd4c24d7d8f1724e31e363acc1236b0aee1647c8f99c63c056f738eb11e40d56c133653f1246ea657d86c78bd1c1c36f40cb7c9d8e40c615186da2440942792de509857621f2b18e77c9c87aff214c5833b2a654cab9791b5a6762642c85997946a22e490a575f1218fa575314626d764ad26176817392b49c40aa5da2edb73b0f735e42988f7b0982484c16d839604c1237617686dc851b47dcf4716b908adb09395ac85a4e8f6096198c5eea85))))
(k 7 12 0x525c285137616922966926434933b598a72b51da5e69662575a39a1050aeceb751dab51c2d0c8c5a989bad1ca3c66a2142b5202d51515ae14a9982284ed23f17a396130434a8677759c9012f2a8a02a50a140480ced6b950e75a8db0f323c690ad52468d8abc8e6e9c8b52144c9c3519ddd6930d)))))
(br 106
(k 9 13 0x635491ee50c56d2447e936d91886dd448dcf6da3cb496a924b52b4e68f5d123a49a5a890f1d642dcf47aec940d347c689ddd49796a3868f8da48a38c3310ea8b8810c244b865e5e677692624ccb9d1f02b48b925ee1c685da06f34996870de496da43089b54947d48eb519288ba17a12c38d276c8c04a1d452d12b1b73b80895e84e1a8d24af8996a58a2be0221e99a8cc6ba133614c4b0a2454891d1d02293234bc91d4cb3aa747709190f740c86c379123bc897de642293230c30b1c347b0e3442897cad1236c95d1c2163495a3e314424ad5a4af1a6121648edf314c8a9a2495ab58d70d468b950a9a892115250ef24af1a21f2ba8dac4fef22d72ba8d4e8a4aca1a8b25ae8a5cb462a5b5d8b867a4f5d1ee62cb4a8aba18579969375468a53d5192b9c5da564dd2b2a69fd468a54c5d98a26ef35d28aaed464b0ba39513dd251766d85d98e792a58a24c859d6b738a39eeb472b6dbbc86d95a791b656aa6a251e5a1b77992d744091f51dce2b71f6d90bb09c23858a1532b16e6dc7d1ba8d167789)
(br 118
(br 196
(k 9 13 0x9ba573d161b9a4298a37452624dd619e93f4dcb1cc68b5f25a2c2b521f753167a52d312ea286d74ad6a62cf6d62c72d16a62cf531afc5c5094352e6216b61968a1e54c52c32dae865a8863a36a88a8c6ec2b51c254a94c59e8bb4acafea490a3e4f582484bf9321689adc95c3c3491b5491b6094a41d4f0e63c9dd694f56aa1143908c72bcc2184a9708b550d468b2f0a1cc6da40d61968bb142953152d546ba43e7a2d51b287214c47ba0ec12368fb8495d468a5d49bcb48da5646d2b5acf4cacc62e3145ab0b5121ea7a6e8fa577527e9b887dd480ad67b6d12b47cc59e92ba8d74a1a3e35e623055721f7395d1617532c295a62a89319695d10b3d528dadb449e872d0c746ec22376926f61dacf56a4c470cf58a57c4294fb4cb4217521e4c73a8752955a2d4758094f43c55ad7021d52b2d58246c9bad4a5315c33d0e186d46ea52c9fc4d2b23e95e4c40e6fa925a35d526094a46d6aa127aaeb224858270c3c8fa1626e7d89886d8656b726ea9a361ed3795d468b47)
(br 202
(br 162
(k 7 14 0x90a935d2a689de48d94b69143908e157e365ce27612364adc3511aea597987ad25a487ad2732631b2e70630490aeeee26f6121f2146ed647d0faf9514c4bacaea70b10a90859c294364487b84a1aa6c1bc94331427c4256ddca4d7ec21e463a6450b86a3230695e6425d44095b795a5822b450902bb2172bb090f266a33b2ba284ad2be8121699236e1b08a10cac15848fb86f243531b492b40ea347)
(k 9 16 0x6925f8d0bb4092a294952675312a5ac8f1b49286a5860c9c918aa95314082693a8b09a542548f248d32b5065b866e48501306a64cec285a489921519a881a497a057651a542c98a8512a46cc73a9820b4f248c2151d014cad6636d056b1e2e204a30e740942bb9d8c14848fb868e21e959858fd4c9bd7ce8ada15353a49374aec31721e43f424c4d2405333b262bcac32f0756386570975dc933475a81e6a2386f251ec2b51123c8a12a62e204bb28676204e1a3dd54a2c26d2c2a8dd58a26269153d0dd44095b810c1a9957491025d583791335108f858898d8afc05478b91795d850b3d1314c8a49b55244851a0425c3295e6990aa2a4924288aa204ca791c2484bb40aa54a297611025a53bd486980c85511999bac3490bb52cc50a137b092fc693bd493b80c84639324ed026a4c73ccc44ad3b639272be6e486c3494ad7454c34e0579a48a3c0c99b49494ec4867651ef251ce145e9245ed275ba93d0e1bacdca4a6eab202ae8a9a4985b4d4d0a12f5da049927680d745d9025592750ea69bd252b2d))
(k 9 16 0xc128f3d2769b89fab943b695346e7b610b0a04b0ad2859e93d276b0c86ba2db395445a57924979cc95fb0cf56ba536a1a6c2a48a1c8497cc4485c3c5696ba0d3490f331b69d12a3a59eb14a38a1cdeda4dd3bae84ae2e2df4391d8448502586776996961386a25dd2b42c49e6695d1c93a568ba17531765495393961a19619b8852561a103273865b230ea5a937aecee9210a48ec2435826915f80ee491a86e19cdd49d93ba98b515389cbc4fc5ca1a0f23b0aa224f232468bd4c9388597842a06476da495316b6910aa9d257913270d467b85090ad74a4f70a4c56d629390b38dcf6ea18ec52d5855d45ab0a4f6eae716ac28a96295d4f6eb7713d81a7ed63dd031a49eb0ae70b0a6f3d81a7ebe10f9e939d2ad4a4e142ad8ec510335c99e05615e67a3867375a98b51de9b937b0daca891f4dcb1976a5ba81e61e99a6e8fdd56a3858b5316a62953c292166537586eb5f080d4d851a94cea69bad4c59e933a493da894b316636d137b59314debe2425298b3d54531a9d76165d412b33a489bdd6a250cc598db452eea214c5a48b5296a1dd463b16c32d9180d2c19cdd4b0ad25a5616d56a0b58dd4579c296155d8a52c3aab4a7a4ebb2422d6369bc3ca9ac32bbacf4a992362917c2887c844cd77614e6ea4e53dbc8c51215ddd6d32d1c244ac22ed0fda8a54e74a4ad0f31487a562ed4a2258a4ac844dd0a4acb4b0ce6ea214a9cb442d4549c2d7677a1)))
(br 196
(k 9 12 0xa796a1e56162cb55d18aaec9463ef2185ee2ed8a142bb14ac50def7a8d14c79431431b4656a3ad2b9298a3acb51d64f9e4a952cf44dd2b26ea9d764a1af1b12baf93f4aed73718b612428fa57539e85a952db27aa51256d94b4971f5f125308d74ae7a6292b46ea36b18d8f8a8c3e4a3de5753a2c2c4de5a35d010a180ad4c59ec5c4aaa24dc3a9f629e2f752dac59688f217372b6c746c4dc85da76a39c3c996eab52365a95346eeaa50cac59e9371539bdd473e545d97940b335d30254d1bbacf64a43d2521f8d4f45dd4446d2ac515d7d9638db9c30a4a4ad2523ea19e86943d8a5cd374aea30ba2d1ca88f73156996a4a254b0cb44097725ae8b72df471762d34723751da8bbbaad4a9ababfa562cf755768f2514224c815488129cf2a50c2c59e8458f440ab485a8e47d5a612423de5656ca7bf9196d48fdd47ba375da3cf4568c73de56978f71f7b336d478f830aee37510d22c92b4a88b52b168b3b)
(br 202
(k 9 15 0x50d3d5455d161c695b4511fa2a04a2a7a5e64a5151f206f740492b14de515036b23e514a2a3ca2a857680b6c5a65a6288923e5523eb523e953168a5164ab717923f514cc9bb1448576f7a28792a285928a2d7ca2de477d85499e8a4d44b0cf6baa523624d375a98a1e49bad4a9dd54a5e57526e4aea751929492544de7aa4a96ba43c5d952a5256b498d908bcc3ce64951e5a5518ddac26693c790fb598d6dd7cb1a1e5a65753a2c2c304c720253ad4c520254cadbaa967a2573d12b49ae9494f65b1708fa54a5a48a9de46ba1f51928928bb2d71a1ee8580d265a3dc8918d5d821635ae4ce1e5255356de495a1ec51766b983958c8cad752c92bc6895aed5b51a2c8c2ed27a48a1a6e39d4b2118a52d26ba42d1f30eafc8497952509613cad44089bc86ea4bebaa5092125614494ac59e9811cf4913f69214b4a7a80ad65a5e448eeb4918e5bcab429972feeb5192819432a2497aa49ea843ca9442c692f56de49ba5e42e57610cbc7ef262da4739239b9978f96195d468b47)
(k 9 14 0x3373b2469dd1eeac2d44b09ee8ba76296a3e0458e77611433922ea79479dda4a3a2e50d17b0a7251d3bb4a16ea23d474ec8f96191923a39615a676755a8a3cdc6391f23079b0961b4ced8b2d1ee202a1639212a717a391f24e8faec8fd1e7624ca9272a11a950c2c31d3e2068f5da033b2a68dac231d6d2363cda561dad1d6a4dcc696a47eeb531028d8eb9bc5c3c9125a91f2a68daeeeb3b10b46eeb47528baaecb0a34ba8f2a526f1713f0b62cf427e2e8593942d1a5d5c5277b51768bcf45da8f2d4493913711387ceeeb214a87bcec35e6f4728f2d4e4a9a3685a2ec52d69ce150a4eca190f51e6f7552462ce45d9ee2ed2b256a94491b3ccf54b5d26e4ad1b1af37af8d4dd55da985ddd53d26f5d0a31568da92bb29ec1ae93711e75d76a30ba397954c8f953bace466f4a696f246f0b4921618ef79587baf33715f6f46c9bb1e8e3de735d9d8a1147b3dd463939bc8bbc2d249ca6e4df4a36d0d27353ba977c2d464725))))))))
(br 82
(br 178
(br 145
(k 9 14 0x4ad71202a8979544b0a46e3392362ed0322eb5b88bb4acc4738a980834d536140a6250d241477231a95349ad54c8196355f123ece74c9534ad02a92ae1bede43f03719897151c8b99f3f2370f2a2b8b9cb8c1e935523654d1b678db7391f27d862cd031565baa43df1234d0319edbb895336cd5549c6a243c54a86afcfc67cac6da3e21ea96791f61dc5021cf7121ea90db2a46240d2662524baaa433d53511ee73dc481cc5220eb4950c94b88cf39d0a39d9a2ed3a5c49d8c8bb2860de81699528527ea895154e345d9229d2662de0250b36930d0a3e255239d2a34e1a41ce730e9243ce71665bb3cc32e64fe9e34ca99583fa142dd769d86854c7c839ef43bc869bb461a149d19e73aa6928129e6265636e8641d131a72bd490744ef2868e743e9291b887ddc44eccb5dc345da9f3f21641cb32765baa577490cf9d971429972b0cb2a65650e7e39cc5a48d386a46c240c9f25467c3455d9e2edcea929ea194fb892b30e1a7121e739894aa928687bdcc73d250db8a46a20b7958e7a9a06a910f3ee5634cbb6d8d381dc4bb94e33dce33ce75bd266234ccca9286b13615454345)
(br 139
(k 9 12 0x58eba4045f9a70f978b1cecbecfe3e55487d8469a8e43eaae10bf47c9d86a44aa99aa199887b4cb51d687d746795370943b8d5657490bca337138a0234c62aa49548883c6c355c32baa95723291256a4a36e1236a1aece4244af0b342b4c6a9a6228d518ad6e20952a5a4b5a4820491698b739d9a9527eabac28ddc46796e6295746c62af73fb88932750108a24616cf4c85bbdc99a750140aa443cd34d9035f8d32d495b6d7d8d90bb58699cd26aa2f63ded2abcac276d2ab8fe9f2f6abce45991e2bdaa292814ec3c6791b43d536986da36c554a46bb3112f13a978d32ee75d856995a07324cca9cac3350243f42a114b958cd9cb848dc070a4e45a657812569cb845be569c8d387cc6ba0b6879d72b256aa89d9cb8495842afc87b2d022fccf166852d5236119e329225bcd2d552b51d3221e99b3ce721edb1964fadd033125e2dd962cd756799b01548b92369ce949c93aa3b8495a664e48d50869c3ceb4093970d8485c06933d)
(br 151
(br 158
(k 7 11 0x81da6375d2a646ed29ce14c49739caa48d8e79ca8e46e57492ba4f90f598db46dc2a130e1b677d24b9aa6361b6bb16685d246797e39d6e33cbf48aa61f6113f5d90f68495da6ba32c5ce1e3ee7ecf23e1270f4cb6c87b9d533119e4fc6599f4554c8f878b31b624c9767aa63701)
(br 146
(k 7 13 0x8796755e3edb15743d3a51d0a66b3c6da1ee716647ceb6d84eaedaa2aea91decd67a044e8a72a59e7389f27487b3c5db9ee2910b54fd496a8ef36d5643c779ce858690f14f992aeb1e3487d76a6e12566d90bb78cf5c887b6c6db9c8c92b87b3ea636d49232879c2a96ad44354dbb88db40eba102bb43e92122cf2fadb2e2d554cc4959893a912526a2a1)
(br 152
(k 7 11 0x13f2554921e47db61b7714a8cf1a71f1b6859cf1b0d367c3e9242d1f16ed539cc6851c49672dee22bf011669d408b32172b4cb3d53451f6779576d9ce354b4922ab3524cd1469a071f859712b6afcac73aa69fdcc9b8997d24495decb3d15571a65dda63653e32102b7a363168acf2167b9719fb54e71525793b5db6e1f5d)
(k 9 17 0x28ed557485a5457aa405e73a445ba06e22bebb4a8ab39d52db1c234ee240ed30d02459f71386e619f7144bbc51d22205698094fa88bb166d539c5ba8e2cd22cfb897357c57db67daeec3130e15cccfb899d4a8fb548aeda4699ee7dd8616167b88d3b0dcc5b99f69899715854b5a61b2b1675da564356980aa239cdb33c6dc04679cf0d276a5de6e22577352ec31b10d36ee262467dc486997b8e2ca88cfb8dfe5620e59a273f12a5dcb754cac57d9e69c36c24acb34346dd442cdb771b38af1aa9f2a47bc3473ace870f2a62a4e2265225f553aec64644e128b7f5d8b4c0ca93b50d8090753d0db8a8e1b686c04738bf8089dc6891386e239e1a51551aeaed478d99142ca13845b99e8d8bf2de17452e68fbb6563150717662b8470adc858d35988759c972dd52cf19ee71ce2eca921cb367c345789d6788f205a6ed1762eca2a1ad350dc2434a119e91c889da8d761f4925636d5150973b892b44d1b2af197092b584a4c0483a36e17685b9a42a657611b673dc4679b65252b8d9738fb868b39))))
(br 163
(k 8 15 0x4e55121e47e8a47f02466c28129257454d153d8fa329994595a4492cc49ec046999e62576a10ef9290d12669d163e126bf22659b3e3643632e130247c9d9e945404a2a4a81cc8ef157314646d9df450bf6d96f3d54881b3254d152a284a7d14a99c33d546ba1865dbbc9ec7e930b0cf9890b10b5dacd0d92838b6c95276a98d8a2aeccf216bf10d5db0e3250d3b4353f3bccd292b527636e7aa98fb9ca2886a07731df4b10b192373d526561df3b4ad494f63e39c912e22cec2546568dd15499988399f1b1c31f9c8bb103899038fdc49552662ed)
(br 133
(k 9 14 0xa892b2850254d5333059c2881e050239cf7ae8ef54d0c77979708b1d752250ceca1a763bdc24892b4ecaea46a3192f247e7658c77c3e66574a92ae7b991b4b85010b733cef54d44428cf4ecef54d8657450bb8d96343e4a58c81aee3e62cb954e5646cc29531f2aeb4cadc22ecb31572b50a0221ea91ee3bcf7cc8cf2dcef0ababbdc679973f54caec33d0a97390f9990f19e87b84a121f51928a8ced3f16370cf63e33cb0afc9fa1e872c250b2e9715243e0243d42b795d2442aa632c6d8e777c6d13aa8bb2149d76903928d516f615ac33e7f1317e56dcf1b1b677c94678cfc4867934d4c0467a75024fc67c3d33452ce6267e43ce78d8ef2663253e3f3d54848bbc8fa7c245de47db650e7ebb16e4fd3d559aaa9aea2cf3fb5a872b19e7794553db62a67f0fae8bb33443d9bad1ee348f22ed2266d748f9eea94a8ef43c7799e2a5cf1b10f5d8a9a79755fc7c2fcee5dd0f4b89d2d4a95bcae9331)
(k 8 15 0x77c95395448fa1e5749d16ea938cc4496661531fa292547f024653db08a92ee62810b1c6dde2bca319e5470e8755e1e3167e1c44f91a8729e3e315191771f2932b83a44a4a7a17654c7c54a872ba2c047797f4e63e4f666525394f65692a8421f5d524629ee3153a4061b454f65641cc8af24ae924a8cf869534525677cf63e11fb3aaf451df3d8d85dd153d8c9133ecab94eef2baf792b84546ba1b677dcc5ac1c86afe8a9c9819e9639993f988cf5745dcc4aece44cd0d5d9493bd9f4529281cf6364347ba7c77a06bf933b8aec9999e7bd5481ce64a34292951a2a7abb2bc9eaa632e717659d071de73d8477a1f3d203398d8e11a6ef202a95253d1a7398f88dbbc77c7e623bd0d2731f19e77971a8943b08a99c8cfa49459ec3e562a495932710cfb8a4483ce473cc45dcf632ed))))))
(br 118
(br 158
(k 9 16 0x27f2b2e5614dcbea3e5f52b559434aec247d2b9b92b5cd7c9998a3dd964ac95c7da7531962fd6a1cc50aad37236a7a6f6b1575f0a15996f53699554e487d4d5e15f61266cf2c2d3315531710f5a91b3c88d94465a15222ed7d0e7722d485a6e43e36bb34885aed2b709a13842ee364ad56a2c84349670a2c2bf2f6c30db878e78d90f8ca4e49e56bb2a695a06a34092717e5bcacb09665bc3c42a06a332a2861eaf21e3bc69c3e364de4e54d612ce56bbae887a042061e9390f95aec4c8d2b524e8fa8c80abe9247d2743d2b1515861e2fe56d32a648a56cf085d08e71ed02bb0e248b15533b1ce80ad211ea12a259c2818942d30d270aec818b387abeba19643d6661b4c81a566592750aed020f2d324e27e1ebb23eafa48bf2ec80df4b0961aee5470d14709614c8c46797e5860285145409c34954cbc5d840aee423c8d34891b5845fa9321549b92a470ed5555a85f871c0ac375428cc99f21a28bb46cb0e64cc9031a6ea40cdb1a7936f4939ef77bc885387022d481b0c844eec2487035d11bbc8e7b0881c0aa45ee425a95370d272a2f2c08b557ec3953145ad575a23647c1caaeea55c81e6cbf5be8b210a15d91f69a04ba99b5be8ac0ac270d746991f40f7239d1fc090142aa71347)
(br 162
(br 196
(k 7 15 0x12117ee127f5f0ef95d4c34cd4a1f211ce81cc43b9524d1a4b89ce4af5285388d357c5da1e85197211ef3119f6140867e6c6332d2247ccb70865aed432323691a3e1ef0316aa147e562072b17f1f9f8739c46ab369123e8198d1c348cf57d31152afd44e257cafcc487d850264433cd32117657d748109aa9488bb33caf2d5422bccb1321507aa117e65a15c32f)
(k 9 15 0xa4cad312435f2435330a34d0e4859e64c87949c290fb0d7c8fa92cf348cb262286c2d32bef72bea940859b4c5db3c8fafcc523ecb708912d4af2c2a94ccbc8da92177855d49bde42ee4349049245019089186a9361348c2af321dc95f2f32128643cf7698ef54d85033b17e7b8f75196f525036996114e73c850d21683d257640c97b3c40b9d53232d240c77f05021c3795444ecd240d86423bd5f8689bd86ba2e7211ce42d84739c35154d1c54531438bf7092ba9abe47c90a3f2b4e481cc68e3223beb63be6e40e93211b690c7c349c2a896b41e929ccae762bd4926240d4931d7c1fa933b12b90a92cf322666622938333fa25119e43ca9a495f8095f3de628123e9997855e569b95fa4c84a4d44858db3daa6e1103408e79096ba4cc6477d1ce4fcef26f5120f338d873d9c73d8454e1f431ee87cde4234c69bbc6daa63e34d1f1ed7723e77d4c77b0e5639c40e6e9fc8490cac4e5cf1b0c56d98643cef69c7e8e36c43d7e2fcf77720e7ba7c83936a199b32ea2e71b6659a7532a269b0e4771))
(br 170
(k 8 13 0x244af8d55a93a691445f93a99176698f734c6997e551de9dd6a0412865a76bb102d32aa54af869a462e45d579dd74afa363dc3c96ad38b95f34e477116a69856b4e6216b013849d8816aa6e2d6a79528ea99519ddf64e0f2bb2a4659c29d2a270ad4274a980942988bf70eb4a3957c69014c56a4edf454aa62053b719190b4c4e117dc0917b8a04a195d24988a224501dc9c2203490e2a9918913867652454c8cae8d3b091b48e62809a44c62e25603b92a681b875b39)
(br 174
(k 9 17 0x17e6a98b470f740e8f2b1de818af1a6b719eb323ebf87854adcbf2c2c32c2c5a38b9a1f4347ec6122d328d5a57c69c3ca1c347ba8f132e2b0d3d761ab7d1abad2faa9e8486e0455f2250f6b712b6b9d86573b28655d5bd48b8ab6f256cf7b08ef21e7bced1f23e62c0ce7a3865a4481a1eaf13ea98bcdc4b95a186693c89db0c62acd222ddee57ccb137afb9c168f6a592b3b5d8e117662934855485da8e43f426921e50e24879eee157cbc2690a13579b889170943858a112f713868e4dc4dd23a130ae197865a6633512069589fa6f6b26f5f8590b2c251d8c9bade8fc3c69952255472b9d90b2eaa1c9c34d031f22f372fa40a6f2ba38791c2af242879c2bb17240aa45da1654ac2a8b5470b145f5024ac73c3f438597d2497ae21348f9a597a2edc9446297634ec26923e26ec58bdc52210f3162e47d1b9ddc5513889bdd495e95c3390cb3148b2dda64e4c55790344ca4abebb17681bdc8193a36d22273a13c932af97842922a9b4cafa9255aec2febea38592b1de912741a485a149d32a629e6424891b5c6d2bb2c240d1b5da72af2268fa8e7731)
(k 6 10 0x1952f3a5286af8b59de14a1a8f8d1a19d943085b8cef0a0e2850d3246e291e163351121c6869284ab981a18b4aed61978818b9215868f8dcad24808a9e94e258571488916d71b39)))))
(br 106
(br 146
(k 8 12 0x10f10298aeca4aa32b242910bb408bb6da06386921b6bf95d7c49d1f102cf5d8b387903488cf95d4c8f952a48db2bc9f176b373d1ca393e708249c41ea049a1c2f76282aa8ae125691448691b67120636ce75264240ee28115331102914ecec48a622769238499a896913f51387421538d0f751e8a40c8f95ea9aeb147b8a92d49bd755e47d03bfd445490336e8a39ea28911a51d511535d388db988b7575494c5021a5229db88a91ef210e248840a76434512185d244849b4ecc6fb2f26260692a88a4b84914c6fa5549d11f54d471323)
(br 162
(k 9 15 0x2570f4dc81d7c8fa6353242b0937bc9495e71a448e1485314e903152991524ab86a32323e3dc9d1cf799092b1ef21b08712a6a33b30a57d8da8949b0880a62db2030319eb3348bb2429f31aa92cdc240c87b6c95aa53209ab0de4999ee9d1c27bc048940cbc91a76404e11ce819092ba98809a4816d991465691535181d1c9fa6e2766246ebe33d3fa98a4b849ba57212924cd4447d3a62cc64655d1f10270b9e8e152a4b844090b2b49a4ad494ec8495a4301044aa5c3519d95148448d243de02405216d966692928f89d3de0229254a766281067aa6a298a665f7d1b6878e75a8cb5796f678db31e6de4c2fea48195240d8b7d12b2a6fa6dd9c699132bdb6b78f8cb2dcbe96f1f13f0f7b8db44d0f999030ebbe9b71f26e47db673c6c95a870fa88f72247ba7499a3ec50b387d445bd51958f79093f8fa36e116e2dcc58f88fc3ea229e66db1c247c54936f247c9b4e91f46ea2e79d9032dc54e3ec5382e12437b26f512268fb9c8fa423ea673ba3dc4708cf98a6e2a321af92119f2ba984d04db0e3481a3ec50e247ccf4090348a741c642135524ad4646215032630b26ee7a39730f56110233d524d1520cfd491f3df0b2125761409031e48fdc555709229d2162a4e242cdb4887940dc2c50e24892a4dd0754d467789)
(k 9 15 0x614a1e344650a0e3716270a6368e62647511c2246025c6a24cc80a0650ee32f0a926d1f1b492fa348a8dc52339069a3947978692166e51d0b0912a581c48473849bc5ee33b11f15e47d2231b8cbd8a1945c65e91055b89c44bd0db88c436ce21c61685a890b39c384f2624e2488db2cc5dafd0236caf34cec1c6e22a45f9668142881244d32f4e897aec95a4f4728e9d8bb10254c8481b8434a453a4bd17628289e499386a37d25e4adc2204e1176914e90339c28c2c99386a395a492f25e8b8bf23f511038bb149db8a44488f22468ee19c88bc3c87838aa5ef2f0a9bec2ca48db9d90b2bcf79790b256f78ba7436d335198d747391754e6648e5640d179b98113481a0436d3a69a39072023dc4bb167e3150f9bc5ee22af2b1cf372173fbe91751c51d3a9128e8109a4eb84839034e82ea456a3ed0b0112270d44739f657cbfc8e7e2fd172b66e5465642cbab84a8c06777d2025463695dc692404489c3232a33b9c81dce2a92eaaea442ed0a1c56b0129210b95aa7121c53351152206922ccdb9d90f2a4f7918f715f951617b9b7718ba766355)))
(br 158
(br 151
(k 7 12 0xa9de4bcaa495d7440ed52517bc589ba06d2ae881bc8eb62a4a46f0b491b65996a92867c6f0aa10bb6b585236a9bc893a36a915795d76c245d5d5085daff791738da2e3ee4f612bea9e142ee375da4e54b092b4948dd15522a4912079549485d16ba204cd2568dd754389)
(k 9 15 0x14914f525771b14bbe93fc4d149fd849fa933718a25c95e2d566254ba292b196a99b93fb0d7c4fdce8d9378c8cf92a562c6bfaecad4ae3f5326ea9a064847399f1b206ba90362cdec647c39ea63ae6ebb26e9f1deadbf93749e022eeb4cdd5324f619592b514aa99a8117692a8aaaaa4aa8bb95d74da95554abb812eab49534acaaeb5c1409554aca299a81c28cdd155249d5524285caebbb9206a1c48779b695b5a34ccdc2a04ad91b57d7536ec6245032169f2b6fe2fccf336572119a909792ab89a29274ac6249c95aff21dc9214ad25c0aa48d90b47c93a7c81ab6fe41e0249d0795d26fb3b17e17f1f908c5ae8d3548bfa4892cdc81dd4da88dc8549bb92185df44dd1b207459093749d1bae8cf2ecbaa178154e267632b21524a933c516168dafdcf470cd409552b469d1e422d4cd1a65a99b751d6c519b85a4939203752ea4ed54b5549492164aeee73c6c9c95dc2b6a51d39bad4c548c3cce93611965a8cfba98b37d084ad5254eea5beaa4debb810fe40b0a54de439ccb549734debb610cb34d2232d5250d272b17))
(br 162
(k 9 15 0x52c3993b2b12f33257372a29bd7c8fa6647e575311f9290d73d1c8f98a47cbf858f72a31f1ee8fe6c8fc2cf62edce47ccf25751a9c8c87a3e09a56de45dd44896988fde43bd7653d44215b673c0469a257e202a495f8faecf713373aa46d966af6785dde48fa669d256892ce5261f0120646d524ad459640c8fa92bb2ba59abd8b2f14e16f1f23f516990d47d5121f336590f177331b71f5f8d32028ff14b9951a4dac5791b8fb6d9e2445dc7d25628f740d571a65fc7ce7a39333dc4f9ce32ea71f1962ee5632e3e32e37011a66d95336d7628c92a7c5dcbd7e47cdb65a244f8e76585dc7ca3cad9e9d23e46d1fd899b6d48d9cecbc292b1971f1cf1bd2d44908bb8f93992b167647cf723e9999647f367b3265b8cb40ea32f16e658f767d4c545664fd21658a4aed7ee791dc48f91f3de7658e162ecf742e5e42d1b216db15257b3c97b4e8e47c5d9ef2f19e65c2c8599e47da747c68a928495a1b9d0a95f85167996850af32d0a2510b739b6484a96990347d0b65936a24bc26d7646d5ecf0bb9791b47e76242bb85b2d3a40c5d9ef0b0bb488bb268dbcecbc5d8bb40ce22ecf21359d2c92a4ac7946ebb3b62e24495372e6aba6f2bb590f1ef2ba9973256bf314e7a38bf46c81c6436d7665a146dad4858bf8faa4678e490ae22a721bca242bd396790b65a748da3f011ce9b8cb958bf32e3e39d378dd442491fb8925ae8bba4b16762ecf719e7b9495fc2c699b67b1a665a735327e909515fb9e477d)
(k 9 15 0xcf9d827d0b3bc2d4447d019da46103b4ae32fc688fa8e34cb0ad2bb10267a765f8dcad24ab99617f3373957246e7a3857cde2e52c73cdc83c5ca1c2c918bb73d1f2a4ad3725747be899d4c91a8f0d20e3162e5ae173727651d239f9232b66e95df433e6e2345fa1ae754e4695dc6923dc818f754c8c4ecee735508db9e8e51e2e5c58917665b2251ef251ca3af337a8dd456d7633f13851814491b3c93748855c49376d6e2c59d89bd6d0b3dd51171dab14b7b1385147a18a3ea66f959794709b2f8c89dd6d5117997ad70b11b48b145851b9d96f43e5f8512b46e764dd2b85927a3df49b917a391b19e9d21e9bd444cb165f95a48f74ac33d3a2b69d93a373b19e7b95303a9dc298a3dccfb8cbc40d8b479cd742ac65aa61639cafaa6ab197379799527e6ddc64646c39e8657e6f0b1ce4ad47d08f739ee32f28e7b9475f4721de6dd1c7bcac42f022fef37d19ead8bf7bdc5124dd1b62ceeba28e32ea70b26e9f9cf2321a436f23a8a9dc58b3baa86d9dc3bd22bf2169792fa9e34408a95c6f23928e978a3c6f2a48ee35116a2a6815d9d4c5a493736d7d15347236a9cee7325))))))
(br 106
(br 157
(br 196
(k 9 16 0x16f52d57117b8919beda46ddd4a395f1cf731b69b54d946d98740efaba83d1ee8510a48d1fce9b70a61445b890b54cdb40c8190b40d0a4af3a4aeca911658fdc4ad54d442bcb92d470aa439d524ac86a30d16e2dc205a70b5695f52cb08ee66d631caa48f91780ab6f247c4ddee67b848fa86e7176a386d5bc2c50e3edb4e90b2268589f24dc3471d6b70a987a96db628fb1d6e139d0b1ce6d85db6d0a32aa5b6c8fb9f3b21a8d746952a43caba7e48f4a16f0b5ad9485a74919b6c5548d2caca3c5d1bb8d547d9ce53cdbb484edc451d3a8113f63aa50db28f751c56f02b8b6c2dee22bcc7a3b9c36aca5498ae1ae90b1b77115d31d03810f7aeb86ab252d26757921e95d7495a1f6916b4e891a770645ef3557b891955c1bdca7ad36f247796791724b81302b39033ed8ae11ce6d881c089d70d548ca2a49ce14e90362da68e19f0d0bdaac9598b023dec2275c2a928e2869d70d76cb2d103918e7a388fb15b647c8fa8e95216b523ead1ee47c8fd1dce4ac9351cb7858b76da74b1a8e3deb65e6162ddb6c5908aaaa49bab420681569345990a1656a41d5315242819535a55d1e92b2ecb5488bb256b756aaa9d05947f0a246ba31d1f4ab1447d53657089fe3c4aa42b751c8fa8e47cc5c2aaa4564ae12d65bb9c176c58f85bc7d022a642dbb892b256f72568cd1c90b3c67c2c44e4233cdb8ca5b792463de423dcdb42d2270b1495d96c243d1b47c308e24527e32d0b95a360c6db20e56cfe3ea930aaaa360dadb8fdc495a7e8d8b74fcdb8fa545da8e3de7e678db2de3e43ceb39e6e214dba1c86a345)
(br 178
(br 64
(k 7 13 0x30cc71a675acc6189f29c8ca8d7645cbb14ec759885aec30936a35ba544da32465713024da634342ca2a92e15d8c740c95a9361217315f8e740cc73ad6620f15256b0bdc63ac23c9072daec97a1eeb5ba74759365c5533ad1f4289126cca43cf74e89b2e24397420d0e759c29d2628d6393f4bc7590f0f598731748d5baa43a92ba2891362b8aa6621532dc0816d532d516c2b9)
(k 9 16 0x59d0d246a3d244a92ba28a48eda198a5b21d0b48d848ba56a48a94acc48aa062a555a48aad270a4e495d152a4651586d440e90d5152b0112a4fe92554915242f695144e25cd76622f34513e4a9234943603b92ba1d48bb150ba48a3c542be57451da952aa48d4748d244be935d2565d4858ca930da88b52446d9572d6aa928db96aa4959da87d747b95e2bd0a29d2d54a56624fc9fa572d27ea3d1495a8a18662955250db0836ebb315147b91742d6b4980a64ae89b3dcd342ca3b16925548ab1c4eacc429762efaaa4a5476afa5f475f269231d6316f0fc88dbc0d766229cb318aa48d34aabc3dd2abb8090f4049ca6248cb48086114e9196eb58543549b09a4a4a1a5251f358958d949546ba31c95bdc86c3d0721a4969243ca2c7d537d1ee83dad262569d2baa4a8a9513a47d2aa95b92b24b5d09d4b58e4ac9f5d8e75989f5a96ea92ba1771bc8d268ee123e95a4a858afaa315136aece45490f62d145489d929c44556348871548c52a53b3114542c05b623e95d148fce447d79a29c44ae335128b011ee15f174897331768a2a02952e449463d14e21b67198a7492a8a1c48fd14b2a4ad48c8aed15253888970828a344e9c662a95b973464b0adf312de4cd678dd25392ce9fa574523631cb35a8e72453aaec968f71))
(br 184
(br 170
(k 6 9 0xdb1da2fccf85cac9f9b71b25642d5127f018dd24859572eab5d749faa62e274ed9590b8dcc43de16274f71b68973945315c325)
(br 146
(k 7 11 0x42c57c8591cb4af77f1ed3a81384489522dcea6287baec7db6d3b311ce2a4f770ce44896a1c552456f242ca9256858bb4d9035fa053a40c959c46dc84e1628711528138513452165390b3dd522fd1f2076b2dc59d1ca3b6d8a13ec508e9baa512206f71023aed65bcbc40d02e70d251d1f3894740b6d3b5d)
(br 162
(k 8 12 0x43ca1ac31325e758f7769b63dccf858d342cdb898c8d74a9abb831b665dbccf9766a6e75187cac979032bedb89ccc5d8e139c76a0f5320f5d63963574bb958a3dfe7e3150713aa1c044e9528115297aeaa1d45b71f292758e741d1350d4963863cde06152916d93750d671b3164dca3bf90b28fbdb39134bc8f9d77fb994750cbfa565ce86ed1763cc043de86c5c8869dccbf2b4c598b372e71319bb9d0ef25fd572bea8aeb1f217132e65cd0f0a12b01152ed0aa858cf54a74a1b16c321)
(k 9 15 0x16f2df5b52c8b9b7532bf5715bb4a9656e7e4fd4bbf93f8d93fb5df4739b77520636e3241d7f29f032173f32e5fee6adb6f3a53d1b0a96dc7ef24bc6dc7c36eff2b2d639db75bca84ae5e9307195adced2564bd2b54b6f0a51d2b314ad23642e56a9bad448394736e365bd1bc290b1b6911a642d5a5ed4b54a06eb4915fc89c257c8b9cea9988914ac4e952e1c28a89c2a92b6eb392e634e72456925248ca96db242e73848f9123851f465494c9737d1b6738db4c97385a8c34b9a3ea1a6e26e562ccbba7873aec5dc2d2a204911ee79568ad42e0265c5a723432c2c5c2ca194357caa8594358547c51ee50ce250d525cd2b70ed4b0ae658573a1e553a56c7594e45d4b54954879b6a323ea396f0b23e7b8f797ad7736288596ea9216ad15b010bbc78a9bead65bcdbc2d175b9436da747590f45db61c4b95bb145d8d34c8e748972ed9892b4dca79d71b26f2f1bb5af523146253d735e5b5429374bd73cec86a236c8fa1aed18a9d1da36d3b3103186d4495b86735d))))
(br 190
(br 170
(k 6 10 0x4fd0354d444adda45e0270ce47090b38703250d2408f74055156eba28e9d315533128e56d0b4e90749d1b19e99a895146e621ee76a070249d07809394fd172ea63c9d254adc349)
(k 9 14 0x4ac81b841c5012566d4c97f70e146da061b72b4c883cadc236d22a927e5fd0254cc4275c2544e154ce42d44adb63b4758ca64a38e7489034cb86a21b7519c9512a3471ef01a4c345e552234815e48ba170156885227b92b642ec24def269256e14e98525690b86a249c2764eb5a0e36e37012369389f3df5a47d1bca89138723470db24483b853a6290b585da45e032ba489125687a74ad172858a9217614ea047ba1e3b462b6e5680a6476a1e8dad7b99890124531202ad322b0a629d23e5bcf798ee487a4e8db86735d06de446dcc45da8f81ae870b146da6248d22605029da48bfd24b1aff31b4c9462a922444ad193492b42e929d21ea38b5699498589d8c8a4a055b799089d1a68598b791b73925f6923749809191662748cab6424deba4953754de44293a62a034925681aba54ce441e5769708c5224b54045aa449192b2d436a4459ab552a4a6495a424dd07256ad54901a4b86a345))
(br 202
(k 9 14 0x912c680de492e143b64280d1480a8a98d5448462a468aaad84819a9526ea57d6fc28db16e4df5231522a9242b528e2ed2280a568a46c85247454c6ab512a60e363614d4dd68a646ba2e65cd74b997355988b518657d1555808b1de5492935d0dba495d1db4590a4412379a2aab011761c4b9aecc4a3b915f90aea36c5a93b21bc8c54044ec848add4ba84192e04af91f4868a92e169228f4909da4c0442cc6aa404d7b0a75a7480a1e3b55a42d3b3123e2569d908911ee9d24248f06024ad5598d24878ed17e9d90e06ba20285a744e92280a548095b85524c2c355520250d3a24692217214be8a21ec598d76c2691ee7692530a92a769213b2d1775db490f172598c756a1a2764b4909d909472ee935d1527685fa769292d57025252b5d44ad0f4ed743dd3b559884daec4da8c7ba069d1a645ebaad808898ed69880c86868cd142768634e923b68a98d7495d56c2812926d856d2555c092b28f4955443e575d988aacc45a9a642ebb498092321f2b4654925731b0895a478530a85d24baaa4919b66152a5ecbacad5248e934520669c5fc6e9298d549b90ba490198d76a299)
(k 7 12 0x21b512928a9619c915a8dd453c4e9314a9a426d3a2ec91549535ca049fac695a66c213a4d9315ca0487a66d32d1bd9094337b212e731c8991a48b9c4c276430fb0846c870243cb4b025499d1538156c847bcc45d642b4d25022d30f36b913233126381dc92b5447bcc498d25335d26650d97c193f576f269ca1b2f61c88a1a0269257b99c901a48aed8442eba4ee466355))))))
(br 163
(br 139
(k 8 13 0x1a670a9eaf14357c9c5c58f57aae454ebb6969204beaa4216e2edb2cc44fee22daa92623ae3ea7dc62a2461a5857115315b28b0df481e856526f71386bb39127b0ae2b499515fb8a471a0d3952d371ba9312e7712e21a66231d02edb69234fcc9a86b3dcc4cda498ad2edb28992048094e913861a4fc93a577d24f692d627f2abecdebb4916d1ef692d695d77421ee3aed7312422a702275c34926270da4c0a435dca8814c4a5b843ae422070253dc35d256c0da71234d6d17381139d68d754cc48f952e1b2cb49ba86314cf103b8ccd274fd5e353035f6ae484cf60495b865a36ceb1ee85226b596f49ec2baabc699d687d5e6241cf71866d9d45cc6bafe4e9895d9b92795df4b7a56ae92b9388154adc656669bd9e9355)
(br 133
(br 84
(k 7 14 0xa4912515257092503c07944a4b86be1ae47b852639cf647d491fc8fa9c59c3ca4bdd0e2248f55aec25749b29215264a494a8d24a4cc6aa40d1f39e8ab528a126d714e51af8d739d561495dbdc95a4ad743ae4498bb7b91f53b142569327e6bc7d0e35d56b7)
(k 7 13 0x29243aecb72aea4ab4aaae4a48d222a929d6e22eca317e53a74146e73a913524f639d26b5af8b9093225769d23ea4ad50e2fceb23247e6224692b54cb6c51490a8a815d943738514dab52e44b8db4e9434daedaf030f74ad6e2575d121a4d54afa064ad0e4aee3455da5421549699311ae73dc40e2e7aa8e7a2c84aa8db5f9ce53d256a35c495ce28dc45250227526e112681a1d764bc97adcb2c3dd6b3))
(br 115
(k 9 16 0x5d4b4a932d4945d9f68dd745997e544892b496a929d5d8935ae545b65aa892546e8a4b6ab891495d93f5689f5a859cdd3954df48192d2dd524a96b650911024da757625e9b2458e29291136695a83fa42bb342b55c8a4aaa6913a811125c8b6947422ed2131d022ccb534e54a4a42275037d2daa8931aae27062072d55495206ad14e27e92b5709d440a7e2ed6626c9f1372124699acd3a484af5c8931ec9195b8da269b28c5d9218987b99acd52cf09b05b4dab426e26af0754dacd8e26d1b5f889a36af3dd722637d2a38926226d51a4e5459b856a992aa455314c95152496a92456a292b844e9ee4856a69262a2949a8a4a99ca9515248ca5a99a6292a64aea1a46e7ea4b86ca464b69a42a636e1be95d4b5252a29895167925525c365133a4aa29894992e5492aa298df742545452273120f2d2073f22725c4aacb0ab6a191926e5cc845dab727818a1aee664dc5da736317eaf24a9b49e364cd1f29327495f62bc90ae455642b589d7c47e7236d3f0fb5ed224fca970ce49ca6f5126657e37498a9491773709b48ce61a4dd032a24ece6ba29e83ccd3f52531aa91546c8da5c6d9f64de376718e819f42a62a89a3733a28bf2cc409664ce429d1b626e36b50dba8ae64b71)
(br 145
(k 9 17 0xa7af99e692c2afa048f9455252daf99e13a48d244795b552436112153901568bb4e9215ad7c86aaa55726242bb2d56e92aac4eb3cd22ed312cf81242a4d850125a511812769227501aa903b09d455eaa3ee92cf4088cd149292baba075528b51206929572e77f33cbfaad25c24c498d548192b5122ac09031c3813a981c9955456ce40cb3d56a246e4b494ce54baa4a5b65a1a717e80c5525c08e1b6d2493d8450e9292d472ba12568692f9092b4e5518f854d4539332a8d14a8a4ea2d5606257512334525692d54a2ce6ae24e839d70d25640d7f9f8bfbee4f5526325a4df440dc238543c0a62b090347d0d496a240c8fcfcb092b4fdc24ad3f67e6c4fe07192ae7da29511d6c8881c09c32d1c30326357aae244c5514a919549518684cd46924c50d22b4926226c9154a1a40e929912d4a95286955a4aaf2a2552d2069fa56a925b0d272b1d26be27463a562067ea94347dd259f65)
(k 9 16 0x47d571b655545ab8a2b5c8fa4edb57c4c9fa72968b36783bc85451b659ce52d69c3c9592d54c1c9ba66214bb1774995bdc5c895a1cab36d7626c57d1f9589b9389b96a1c8f9069f12bb89554b7124ad32ab63895b1d1f13f276992b0814fc7d072e243abd870316d09b3493140e9d0e44d9e4c52d4c903242a8e356d1ee484c381aae316923ad033ee5b5dd097314b54d448c8db59e62a4db50d08399ed0c84e1b490764475b86932d23f252ce8990fa88a8c0ec2666d34525a819a121f4325b67586422bea23dced17ec52567dd46935dca9315cc40e6f51434a5913b999332f675460643eae3ed678fd142f96e878c547e4243e722bce1b0ea5c0ea35d2ae1f745b9a3e6769325b882cdd6872e2ab26295a4a9928a3dd5f730c7a28a7deeba2a771a8c7c8a92b5b68a586a357062dc4b8dec62db68a585719c97f53d6d574bcd16a303103868b749c2893351aea4b49be949465611eea4cc501145b090fa890f98a028724aa4a622935128b3128b614050e4b4eb9528646549a8945b0a6251602ab2d2878389f6f643d0db6a8624ad78c94952ea37116143cb3c7e8a9ca5aa4b845d8bb44d66638fb1670f54b3ecb2f)))))
(br 133
(br 170
(k 8 12 0x53d2b2573f2d69f8abc8d2bcad0cab873c8e7e57e6e46e6617e67b2c34e9f032e3571ae35d972354e57450952cd766994f12eb35a8cf247511329d548b52e30122eed545ce4acf715f879ee9bb2c91b9d262148127e4ae9f7112b4ce9e10a49caea24ad172de7ea9b2cc4a2a86297311ceabd15436d8a8d94b8cdc5fd0e063136b19f712a2b8cccb5cdc7b9af439589094f5ab9c54b2cb8c0ea72526e50eee4cd7f22ebf13acfb593728695e3c93b6ebe4dc8dad6cfa992724fad769532be8bcc4939815696b5fcdcafcfca9a6270aa32bbe8912debacc5372ae9bc6d252ae8b97e9fcaee23dc5be63174fcb5caecb49)
(br 162
(k 9 15 0x43cf71666d8dbe18e240d7e40f06292ab15281a671f2f1ee48551659ce4bca9a496781949546af6b101586064c5259091f4bc5ac3db75f3729891f43d324adc353206292db102b313aa9988912a454a7f7908154e34185522bebb33cd2292bb1995db3d029d909534ad371b65996b2f80949a892b4949b8cf546576b24b5370df45490f40d265a502293c55b89d1ef0313aa5acc5ba96a9be8d743c511ae87a65b64ac6da4243ee6cb242e71378da4a4fd3795d242b5ee6b9cf03121928d733e5757b591b25e1af8f92c0d3f09d9896b92a7f211762edce485ae2a3258f91f87b6ebe47ccf1670f29ea8b5d332d62763f312873f14fa4aae8fcaea7710b732f57959b64ae065dc90d8e7e26f3f29695dcc4ad9e6d8952a67ecb17e4969e9fc0c5c65757b58cb39d4313b2523e91c0c73a860a1aed3b2113b715464adb1ce81aaf3faf8cb23e2d7713169f2523f3126287cfc7b8d38f8d3abcaea78921e9f91347ee20e74eaeca32e448ad6be262b54c84e96b314387bcbc5dcce065c44c9033140c5c66248e5f490e72dd7648d6187cfd521cf311b72f26691a5ebb404b3a7f0f5983853a811ee5ba546d92a59d57d490fb08b336f23711695f57e67881ad5ae2d4b95bd24b88b33145ba557669d74aba3e2cc97878875b89d2ce8567aa65765)
(k 9 14 0x47d531cf3f54497aa247d1798893aed03491665d5715495f1225dd4dce53d2640c97e157126e97a7ea9a8840db58d263ad17695aa22bea9ad6512566926523951ae1aea99b9172a76d5d662152812d69195dc69315133959da45e865c48bc56a62faa99f895a7e4addaa916e95a8839d23332473f13f489661769154cc48ba9e48e7f2b12ba887f2d2992e6624ad0140bb693651a62d3659588faedb62ee9617665cae865c51f29e95d967e2a52b5ec5da56a33aea657c8fcbc73a1e2bed79585ba3ebb97d0cb99ce1af1f97a874b9092f17d548db4ccc498a8721a893f4dc4adda4c4dbca875dfd57bed7c598b73b55a3de5616f4edf46d9279524e95bb5772f1ee9b91f2d32b22f37ca92f4ddda1766bcbd3f4dc35cf74e903568e154caefb6b23e9f87bda57b95d96935d0918197197903386a6a591f17e20523031af5312240cae865c427565a7b6cb2d4e6216b2b0db8519d4ec845da5e9b90322e87710ee57d53c49b3b88db4aecaa9a88db2a66daa3312634b08b5d9035f96e5993240d8a47d53432a655ca995cdeba1d65f4e15a97d54b5c58e06544c554a444e943459718189d6d8cf598b8a0552bb1766996924f5f6b8bb6796f53d275f92f5bcae9325)))
(br 139
(br 170
(k 8 12 0x6049b8f7c48a9436cb612ca62b8444e964cd6ba196b404b0b3e6e50cb754c50d6f3f1965bcdee2406fb2120240d57b0876d84489274e8795ac0495b86fa1c2a9256c0a0295b2ce4bf981b095a1a4769ef7d0d3659c91b15edb1ee76df45c6664cd5eb79f9619b86dbb4b1bdc57c048d86db155365a7cc44e932576625dd5f127639ee750698089d40901315c28b101b58eda9adc5ae665ae629bd9f2a274e14fcad98b31203371ef2bbe848e73010bfb596e3de56e115263d0a4cd6a104914ecc6ca1e49916e8118a9138446d974d96bb995a5fcc475a073718a7bcaee349)
(br 164
(k 8 13 0xd29b93750d814095f5a662584b4d7c6bc9c6db1523950814dda65cd4b629854aebf712d2103332d737b0a624e51f13f372a65fcc6e234c189e45a90a9915a48d325ccc4599a654a05db6d1a6408751ae9d315c227cb6cc44fa04b6a444ea3ee1cacb44a9715f53233dc234ca9408f74544cc05230d16e56ed650d394aca1eb5da206ad5e4adbb459a069d20640d2270b16fa55d371ef2b1ae62cbca5a5777202959918f98d7bd7f2b5d13e4c8b0ccd2b409332575f24743488e7286afb6cc3a876b2de62256b52be5ccc454a05da1232f1c33386848cac3de56e1236ad91ba1cc6bb65)
(k 9 13 0x11f2d6568db3de5f4323e65865bb6a634e9634cb7a7cdc2eeafe24add967e2c7652c72f312585db37a79632473f0d78ca5733069d85da34ed635d6f37a998919f6116f5d16f650cfb08d33aeba626cb6311333ec32ba5cb49fb2a54ed2b094fba8b1a673f54c6bd0c8daae4cea615f71a1bb6da10a95266b49739fdc416f3fb893f1b74354c56ca2cb3f26635ecb532d218a951b6a9b2d3e5a1b68d8c5be90f57ecb3f0dbb186346da636d6646cb7a9d3c6d92b53d96738db35c43e9ecb39ecb43aecc457501b092d9889548ba24c55ddc895e35792c296dd439d5fa18f740ea6abd7742615752eb2d157b5d75c2385850a23adc298aa4a7a9676db4ab9b948c348f84e9a6021ee69b09131ef53988f72ddc35dbe8bfd0d3116a4ad3a4ad525d4a7aa6a99886da74b5b1495a62baaa523151db0d1da4e8b5c7c5c98eed4889d70d76e2048cc5db71143d0913489534b66270aa450d53d6952b88f747e5a951c23dcd0cc6a639eae2e731a1d76cb39)))
(br 151
(br 184
(br 174
(k 7 13 0x23edb22a47db6b5e4caf98a31722bcdf4b292b8fadc27def0f0bbc9afa3dd6e15ebb33cf747d3a6848aadeca3dc6dc3d8b31081d0dee2de3e6785f5acdb1d6b762c8469952246ca153454fd432074f62859526a94493f53c8fe943de8a3de9f7b26e40e9f5f29f434ec944e98a23f935f4adc3d2244dc3392b650ef253ca7d2f3a4dd7d8aa7263c81d3e4b51)
(k 9 16 0x1d44edacb718e62913548c324d3e57db691256a598331e9e52d4fa98db39cf79fcc44890a27edb5a863a4532568eb2d656c0ca7a7e4cb1c9fb6cb3368b5274992290307e8d8934bdf495dac9fadca5a56db54d4464ee6545439b90344ed234c9f8791b5247ba272b2d2a8c0c62aa23b89f5cc852617c50ee69bad3671a70f4088a9735da272b226c71d73f1d6a8c848f91f65e569fa43c50b4aed1395a9239e7e3de438f5b9672a32b2cea89377bc848ac6c63aa7132664ad9673aaf0fb58eb20647d5231d6f6d2de8a91f40d537b11f44e06276421fceb639031d71554d7ca4af2448818ab4c67a3e47d4b48a023acf798b148d90195983a793f54c879ee80cad5e5bd3f54d6b23eb7bfd46fa13abb136a1abc4498a5ee2a1fd3a9122a8f91f1f88928932812266285b8fcc45bc845f63e8794353e43516dd1426e7252c739b71ba4c3456e7e2dd8f16e6da76864cd69a78a92564b986c712e61a7c8aacc50d3a3dd8b210c518a44678998a8b316f992077f4e8bb2dd1281256e1a2875314b5a74548bb33d3a811f6e1a49032cc759f64ae0623d6511eaf49e3c4f93a5991f54adc54a0640d5e40eff6b20687b6ea25246da8773226a1a6cbf53e6325))
(br 178
(k 8 13 0xd75fd6912b452bf2507527efe6ba574927ea28fba494b27f39514a2d24b4925a49bed65150f24b494089fcb5452bb395256ee1089de52a9c8ed514b5a4c04a9a1a3867e4cefe6b87dd4cd59f743879a1244e1256959c887a74b3a7e43e56a925691a2695a28bebb50da4d84289da2ee4a1c2a4d152a47d2b0d65fe929fe7c2b863cac9116a714c91f70a5c76a564ae8b1b5494945443e4a8aa6487b86bb5122a11f55933454a8912269d0ab95a548fa1e2fd8e9fa7c5d869558af4cb6c4c92a3ad3ab3ae8c7133a518e95e3c95a1c4fa74b3a48712541458faee846999e44cdbae8f78a89b92a641e8874891fd4a055331)
(br 190
(k 8 13 0x23e92d7434af3451274ed244354bb68455e569a29272d428891936b54cc3426e3745a4c043c9725e5523de4a2dcf717f2b97e47f22407335f18d26b4e8a5154b5e4a5a92a9292a5ab47b91f3debe32e4e9daec846d8c729f698a89d928db2a446d3701132ed2be6d8f74d9529d3168a36c7b953153b4759b6c509b659133dcfbb98db8f8f7a4a76bb3108a54895aa662b68685533920349868659cf3113b49aed84988a7cacd0a9f850db49f421b72b4caa62a40c9591fa48b7cac62e3d5299a28510791089128d247591f39e621af1fa4a66bb51)
(k 9 13 0x2a31527ea8923585514c6936d06936c87b6a81266c32d0f798979323432074990913b0aa2455514cd74b0ace24785a894986863d4d03434ada06276936d115a9a93699684cd464a524f72b68a84eaedee81286485ee8aaa36b12d7b99d526a2b7ae8a5e1449e92216a36d2d228753526c32d1432a6a1d7ca1e0e424e6c23dd139890f57c81abe51266a35d76e844855713370d4ed222b539886925731b08e11ce81903a1e1424e564aea66d97f81aa46da0676db46ba566864226431c28cb31a9954c96a254443aa3272beb4b2247d6970cb435ef213301b695f13301384bfd871b0d0a92a29d5d8f76b8f756e5725a496f59d992ae62a03492c6a991b678212ce91c89a52a7438092110fc7d4dc3792bec6891e1426e353257cb1e3c54add6b70d44afa62404c74089592b514c92b525c3690cba8aae2475181840c0c36ed70f20713b3876c0ce713a691ee7699e81908f726723a4d868a51495a276131a50ede50e3e34c5bad2b0d0d457bc8460d5fa28f7a98afe4c8fade961cef7a1cc4909272cf1f56d3a3dd2b62d24989314292ba493721f31257494c93770d46bb95))))
(br 178
(k 8 11 0x12d5e44ad7954d144fce7a1d24a7abe2ee8652d431533f9693f50c7ba8725aae044ea5a869835547bce495a7f454a90d1ef495e44c99e5b0d29d488a1e0c95a96cf2be9fd5495a7f4513f4e9674940d8457e724e462a373fa4c049f92b4fc67e84a2a878925643e7e4ae8a9954895d152a4ac5b28b632cccaabe67e842daaa4ad2280a66935129e6b4db29f2b12d57f5b534a94f36caf99f530cfa290faacad5209d63952f753c5ab9e9331)
(br 190
(k 8 14 0x151101122a913275c3521a895b5857954525aacdc7bac21af15a8cfc808ad54470c1cbfafeaa494605ee76d567e20e7bd5657491c25cb3258551c28d0d4428a4463a56e15496d768a8d24c2901489a42458bb90f7549032a692e1aa94992ce429e95b2ce70c75d5ee73d26aa92cc426552a48274a9c4b2247e732b257531ee15b1f54cfc9f9578fab7497093713f4ebdcafbb64223e3de929d1eec59889fe24b6991556563867e98aa470c8440d314c93f70d26a345)
(br 196
(k 8 11 0x4fc9fadea5b846dcc457ced0c77b98357ddb432574b9696d98d844e92b4fd524a8f74dc76aac73b3e42486624844ecac7ba3f3f0d38f9eeada2b537096f3dcb59972b256db13776c0c7bad65bebf3fb0d1456943c29374fd524fca9307438699d6148faa64a33a9d1ceb52b44293fcee1470932134990a8d743d0aa916bce8d742a568b5127e3033f7b8e14fc7bd8440d5351a295136cafcad53988f756e4b55)
(k 9 15 0x1555454926290d4ca7880db692a893f4c6aa4e448a626925a3de92aaa04ea5454967e0c569ee4b53152502557735f2aa96949dcaac54f0a50ea231b4986899a87611ce7b84ee9703493023de936d96899929210f7a4985a8c5436e6258551a4db44095753ca1d4d49b0cb5dba105fcdc497036718186d5c98a4b5ba4893ada86d2531b091b55c486df432af4b2c2928cfa4cdeaa243632635728761a299f4c48ae846d93724ebf33e9249f0a4aa64a4a42e1a8890a6f551011ee80a7f1e41cad2c29ba7c8fbf9311ce993857e58d578fd2481a4255e624ad21b0d14aab4240c56a63494c94570d46ee2c32152c81a5690d4495aa2546074510250cf7b38cf4ac95dfe0e27d2b152cfab85baec852a66e6150d4ae3f49b588195760687550cbaad84c0a02b691f5b579969072c6c098bc6bdced56eaa46e1a4c64b490f79087bd56934529240d32709378a93792899c0e8b51af880a86768b9a4f819697386a4b49303312067393776a1a90a636126e99a5a24e9f2035f236cfa4a4a49e63550a4cde2a39e4b5123ec894390a626357524ae1a8d16a795)))))))))
(br 118
(br 157
(br 184
(br 162
(k 8 13 0x3bc778a989d846396673dde65d54839df6718e57d6777d0c738c177cdc779038a862d950b39c77b0e273310f3deee18349b29514dd43739034fd87231a634cc339d8e50cc55dce72035330db636ce720f3f549672ff9718e9c87dbfa87730b530d238518670982ad77c7c21ebbbb8f718e77dcc5d88a3dc3eca34ccb8589126c67a8d861770f2aacfa9cac9b9371b77f21eaf52c43d767bbb8771979528e1619fb92145f976a918eb50a3439435596ec1738a330481946ad3158643ce74fea721)
(k 8 16 0x61aa630d5348ad49d0e230ce72e4c1bace439cc354cb9ba871186b5c2d4448eeb490a7b9d535493a6089138495b04adba8b540c69abec12a68daaf95988db20eb51759ca6e95aa49fab6a25ac9b8a35ed8375a4c548a9758f96152e465be562476f2675350ceda02a9d5c2d5223bd771b2de4aeae9fd866246c4d92a519c461a2416a4438aa6c53168d8ef47cb9cad2246dc2a90b25fc5a45d2b46ec2c109538922524a91525960a741c4a95a98ab99c91514f8da87190c35cf16216efa9a1b2ba8d945495f2bd82153754a863d0c87a97616297b55c952ae489435cd9455e6e246c2c5988a9486a22beb9d948fb16735d1524090760870c1e6653d139190d5d4cd9877d54e562fcbb2569d2feb52b473986a9b066e62c9f9565461a546fb230ad91cdcbacae922071748c7398f1b5ac77d5c4cd4bd28f7aed866355))
(br 178
(k 9 16 0x4ecc48dad355156509614c53a8516a2ed3a508e12c860c54275768540889081c0c56aa10a815a5799e92b466a3850a1a770221ec12e44ad3a43d2b60d868a2ec46ae463a76a30d0a2aa8c7466a231d019890138436dc3532368090f70eb672236bace43bd0b311175851e63cb58a1a42adc25546dcc502c74e89596e2eddf2d50a5426470903813037917689a0228cb39590f628514a8915ad865a2564ce0487a6695d84b0ad460b167a54cc14048db843ea462ed2b4296a62d868a53d2f18f2b2a6778ef95c644fd2b4c9c345a890150c4a88d60919a8944b0aa23910f95a3ee19caa4bd8956390fb490fbc86531432de460da67a58d0f23f011c369a295731d012ec97a3763988becac62cc6a250c95b848dc043491bdccc5519cd7477a2a2865f94356da634d4356d670f9793f1c30f1c3392c747153018f84e58f172031f989171ef0b2169fdf46390254ec6598c733d3b0f2175f18ea9d5656304a92723dd4643ee78b2a22e56b7d2a345151438814e94b59d864749)
(br 190
(k 9 17 0x51cba95b34ad44048dd856b391a6c283ae84a7ce56b512021768514260ad6eb4906b2a685dcc48b0e562172bb194f4ae8e9890d2a29592b70aa6731517651d82644c19c92149e92434b5cacb0ad749c2863cac95ac7318a92f18e60cad010d260b7246dc3390d2dc8639a495945224ccc58b5d0bfb0473a86424869215b60c84c0d24b0a4260aa4a895646d8385428a9aa2244bfab7a55474251f724dcd25d54770c84d08ef36ea2b4e1493a962e4c7c29216e6eb4925e8d9566d97e3858ea95a84bea38525749095a46a2246c2a962cf4609421c349ba8a8d253a545812a254ce5310a270a2e546469895195d256a49ce1123910c195ce45a9c244c65b9d33510d22af2baee0463abb318a8da953391616e6bb31137938c8dd6465d6574962d54bf9473be562a63e5feb6284d2b72b527aa91de9bab47793790a46c12ce58e3f9119e5b95d62c0490ace8fb86f26151b25697a6485a3690952e1a89854055db491f2a6720592d61e6e60256c847b99b54e1e85cac9ca571f187adc8e9345)
(br 202
(k 9 15 0x56d01bcd1422b9150af2c2d24c29478a92361e8b5126e2dd6a2d5ad36a925261a304a132680a97bb14243d8a54a0cb7a2d84316c2a8895d469298d54afa32246baaa967404a29433d556f2514609d4a2d5501a494998895186b5274d4aa448752aab0454aab01292aacc473b92ea5d42456a2dd3ac28ef86de68a2553112a62e06ba604a9cc6aa0845a90a24cdb4eb042768b014c42543a46a869251d4909b5a8da316933d09b5a94224c10add3a4070a2d61a084ada4d149889d17655a28912750a2ed3162d742ab0a4ae7a55e6355b09a4b08a9ac33d4b412561629494ad761e54c62d7486d249ed845867b51b18912c2a92a2b922aa195898a935d586022c33d0ad4ae92576a31522b751522e4892928daeb14425d49ed244aa2a62d7462a625767b6134e8450ad2486c2306922cc5595ac12a62fec2a4aa461a849e8e24f549aee150a257311729893360943498a8ef54c4e8ca2ed0b211a70117943d8280d25690da5c8694e830ab4b9328ef34c5faa50b61a29494acafd8487a8a2369298b04b4957c0ac2b929298a746065a9889da49d6aa31c6da745d9dea14aa04428d350927809554f4b7c070231cbbcac62a5e2d6573d12f87d2519b0895ad45858a4be935d127a4d54a493795c548a9494ad5345a884ed745ad566299)
(br 208
(k 9 14 0x5095354880922952a626553d2aa58b6116362a2b692d2548a9da8ded8426553a562cf44694643d1223522234cea4460a2499329724bcbb42cbdc5c34b3b1bb08a9e4480de49c924b90d225ea9c3e5a4b6724ae6361d2887d84bc9734892a44848a4c424adc3214c480973349c339da92d292b9949c0cac98d8e2b5d1578794354ec60eec10cf40aa453e3663b1455ede9528662f0258ef32d0bb548c162cf6ba43c95aa45da54b1ad487b16c258d6f2c73d28697ac35da48b9cad6316a8ac34a491b2650b3d22a9592a4854962d76a3851538799b43d0a58cc54a92b58d815e4314b58784ac3d7656e57610815dda65a18649d8321056d4f02bce1428636304a121f79a98ad2a6c2851370bba9ed64226552b512b9b9218d8bba99722eca9b0b167a26d192433d4549ea2a56dfc3167b0f18a5090d1090b4ccaea245456d6b0d10b5d11b5aa5a46ebb6112a1456a0862a49ebb5115330e1a54abac11ee9691baeb867375)
(k 9 15 0x284a90d2b51738ad44c0aa3490693a8879a56a43d4713315a899b544b0d1c91d8c61f0315a48879a5b9303159cdd4a789d284993845daa6a913a950d2708c7d4d57daad46188f254d27090f4cb14b78e7a78c9c3ea6abdd6c22ea8aa0487b0680b8462a66d32d3025494962949156496d4b92fe206366d556546a68508924972c5c2cf4a499db09722f361d2969604a1c8531da92d43d514e440d24b0a42c52c25869295ba981256b1cc49bd25518ad7457e662f65fcd3773275330ca19dee7c193f49ce12f6b1907aee4462f2280873c4ec32dbc8c738470cdc89d4c63c56d213ae11ce99a88b0a376905d997615463646e4f799e85dea2b5304b09225d6a2a916a275821d4ad2d6c2809a44358280ee454af2e19c84ee2cd8b230d1c35315a8bcdcc2a2b331c26461a5d7169bc8cc29825af232ba4840d8477933691d1c589d8d89da9e466355))))))
(br 163
(br 184
(k 9 13 0x12b2064a96162d7459877aa446dbe064fe4640cef226e7182af998c730caf12261b9e6f55143b2957908ab95b2b18e57cde2b5118e61913579ce39cc38f8b9b6cbeaacc32a7210bf8fc8e7e3bc89abc89a36e7187039985f2e7511de53c9f30d8f030fa4b85f428c381d5cb3a9f1f95d14ab97e2fd57b78b0ad45bb071a40c7395ec1be9033bc306163dd6ee70e7898ef8fabc91d5e8a45cb097ec12ae81ad48ae548196f452268fb16da5bcb7d5c4ce2e89abc85a46e7aa9034ad432beb0ea43be8a466de48ea64fc4eccd45b096355ca2dfc5fd0c48983612fe4cb0adea2a7f6722ab7b2cc438967548752fcb760891434ad206a9aa71a48d1b26291b048daa69dbe8c72fc81aa78d13ea9df4819ce30d538a8e786ed56a1871f6293747cad26ec120660c3481d76ea30d1b2371fa290f45ce72068bc1cbca4743156a2a36195731f11747f2648ece5bcc6cb39085d96669b9574345c98db0a1a4cea76510399977559184ccc481917569674dd5281155998e79187d9bb062a4fc9bc549cd963e204b9aa3652a2bad565749)
(br 178
(k 9 16 0x20ea2a5aaab84c4c044cec23865a2fe7244c40d8f2ba896115fc492b3853a624ba45a28a11c2a8a64738a22649a544992ea4447d8e792256a2ec959614b5422ed39a8aac404722891f70a3c70a750a47c40f130127b6110b5162aa460561cc846d85524cd314b460867d855345228ca4b4bb2629d332c12c226761a295396aa50a812c23866650e462072b48c4cc66a243ca1103810a963c065a264ab18e55b14599769d988c093a6922e186b580ee48f90f23f995a93a54b8672953124adc28091b13a81ccd2bb082ce6761aa87ba068ccaea30d2564ae7a194c120662b8462c0443d8eb790fa997391969074067233a8ccad39a8d7450da658485c54386e643ec317999534cd032fa4cd8f179893929f318f97d1724553351267912722ae669fd86464fca8a7ea32a29fad4c59737b29e575514e92359b1c6b907aacce5749)
(br 196
(k 9 15 0x1435d16f31544b4cb42057240d57b68bea06c218e54b844eb0470e4481da65a26ea926f5d15291df6a315095b699522ec6d4e5a436a2156b791b4ded21a6c32166439efaa912139ec2484a9bce567ab526257881ed480d765a47d213332d2068faaec0e567ac52562be6e2852a62842ea591317795a65a24ec11762858231c812a75756c84619722055a1a48160e64618adc0a0254c73cdcab60a14348c72af6a4dcabbe8c7164991a73224e9954ad4e898270b02c59e8852855d12bd4c56a37520e3855f63a469b859aa463c0eae63d5e739272bc7ba46e724f571178197e80eb4314ce40e2e80a566218f271432b29f1b9e9171279596743e461cf815ce6463a464ad578b2073726e33e4e919038b870b4e1f5396d545b9a639ccf3195747d2e39d57da9311ee812064298b2116f0d26e73d74678b733dce30c9eb1e064aeae31e3e67cd89126e156e4268e740f725524241eae2e63e386064dcab5791463903ab9ceb509a8f95ec51a630457b3f3640c6bb9cc65852bdaa1552434af247572431f5f92348489b9cb9abc638c741f362c393226a1dac0c34e5698d5ede2577538281664bca46a99692b15b4392b55abf2121a95e44909033115e73931abd84abd44fb45)
(br 190
(k 8 13 0x5a56d12370903b0ce42a5324ad2770d44a88abd261a2a55152531b68b7de56166493d24c0aa41a64260553b59ead440d372c35da491539d2ba89b91d4709828523eb59c8613845da36a10e190a4e95b04b92d21a499cc92747d2ba498154ad44dd82307021df21b0a167b7510b48e9211781ce4609c349ae8e0ac3759eb14629c230451264e12c88a38491a3f314093712370ce495d45524048fe46ba207a916b3d35256cc4709df9127a4f4cfcb93f4ddde40dc37954643452ea49eba42ec24aea2a2895e067a2fe6dd6d5316a9fc8d3716a9398b2ba49036b4b7d2473a2f6b5866355)
(br 214
(k 8 12 0x2435121f6116b8d2732d45462cf481893dd5914069298d54576ea644bace5825566227aaaed45aaab0d808ccd54baabb2125a9eaab0118f3128ee44e85b58f495762a5252321aa110ac1ba949063b06939118e54d3b31586aa039bac859113b812ea43d1b9ed856a525314dcae89598a329ea3d1b629a4938bb3065a247494b50a41d6726695ade2e4c15756996e04a18c7b49432fedb318a8ab10e98ab4a4a852a2ff0355d61406aa8125a52531aa89d2b45ce04579a62630363d462a2a50a25ab326254b1d2a1a70111b9ed8493a2b515a9314b442e0298d258a99)
(k 9 15 0x5e52d2ce042a1c8a02bcd244f6065494586915a4d84a4d54a4a8aaad4481881de481aaf6121b69a2881c549bd16a2aa9214dcaee067a55490a87699688512aad2749b92aa112a42aa44289d5a88d62927aab0692e10e23a9696096f989455b555809452ab69524a4ada2dca4aaa5b95eee5255561974a49d46295daaa35c227ab54644368a3867aaade4909722a4b9c59019b95d3850186d2481cc4a3b928a4a95322b61a48c319545097a492a2873d1774590b1c90c6cb0c356a28a31d45ba945b0c84a2d742362aaa8755a88f42d2447e8b0d60895b1cbf0f66097e67a6c468775b97e3dd9eb316190955a4aed3a4f4ccd54ae8c15b6931513a86ad49693a9550859254aad7463aaa556a627e6f49629a45b662143a9e0483999c0b04a1a5761a48b08d52d1865855a5257249c9ec84439c349609d45d85dd255a5255247d2d1372160a16ea206304ca3850b791a67787bd7dcf6123e96da68a5252d21eb92623bd0fa4a742766260527a49d6aa405310e755a745da852a8112a54a924bc4f91ef73bd0f598a334d6e5c857953151d485678a4b02666624ad43a8c5440d5240d31a4ad45256a5262a49eaa7512354a3298a5a9563915274a495286ad42ad52855f9452169ed258a99))))))
(br 133
(br 162
(k 9 16 0x5a46b8bb619694fb84a48b3bba1c54a644c8abc849bd27062a498b6d2b28721bbc8c9b949372a4944b0a92694392b32c95d247bd5dc22c32b1ee8ad25336b262289514849ed2dc24c49baab492436134931203034cd7c257514c92b47dc35306932d3e4dd8624349236a7cc4db8a147d0630cd315ca8afe9262cbc484d236cc32893140c8d0e06bd26569bdad5370957559314049890fa49a447e622150fa4ad281386bf7d26e47e569f93747eee1c32b27eabbe85cd0647d8a870be2eccb50aa2e11525aa665e13773aae8725681aae31e54959964f6aee1206b9a66d634ccb39c87b6c98a7aef31aaac0c485cf3faf8f74fc87cf4af957312ae70caea7892868f91fab92b704ee55ca4a3e352ae77ca8bf43cabc7d4647c61cfca1d25722570f13f43932e72569fb2c9ba624fe47493323be6e9fd5ed64fc8fcdc8dccc39ca39094f6d85db9ddf31af88b23e5be873123f3f4cc5be928f90fabcaea7711614ac32ae495a75022373329e8f91b77cc4989698fcfc7b9972ee1f2bb89714bc87a7f232e65b8bb3061e4bd6bbecac95c7e924fc34c9d87a7e43ddf2b2869fa7b1f1de10b496b99569cbcb88ab1ae85316c2264d3a896f335493125e54a146a6564acbb98a749797195b16bb65)
(br 158
(k 8 12 0x117256ab2a35326e45d2bbeb12292c1312bb5697234cbb1179b9374cd2ba9b04af98257d76a942dd424e2e4bca4daca8aeb5f9b9514c4a8b6b2f26254d7d7232c4852bbe92bc5a6f5f558a9116b72ec739b6c115645d4f1330f398a948b4c81966cba9ad48d9562cca5afcbb548b32ed4223eab524c2ae4ca16450aa470d256b652c29b8b92447b9a7618791b49c43c3d7618337262b92aea9aae5623eab2e477d4ec6c526e8d9179895f9395158553151afaae5755)
(br 170
(k 7 10 0x2c32b0efa7ccc659c2a88a9b0cdc32e5699a6f431b6699235ad7e29e54d37b8ad44c95f7b9465da7596254bf17eb92b5ce53d511de69dac77c6c5da9669d85273117e45c6bd4e661731748c5fdae622b498afe6e57d57938a8ae5375d45cd0c5cd5e5749)
(br 164
(k 8 14 0x15f48c5092354aa38530257d53c2981baeb45852bbb937b5937586be27d2b58ea79526230abf1464eaecc3409615bd532af3760dc4a9933b59535af5a1833713f60d86e254d6b183712465f6e33f0f791d0c5ab065a57fb790f256c25ccbf0a0a2a113a509a4289e49922e5592fc2a145ae6e58d71a9ac31526e5589db0a572a54c70cdc91a4eb5e56ea57c93d4c87cdcab176b962db44c52bbe90f4ccab0c1bf92bcba3e9db78bbcfcb5aa25f67f2b16f87983bdcbc2a4c58788534dae2ad7733b09334ac4e8f2b51460e576653157258c6bcccb7ac72ba9d949b9614fc95cded64ac9fe149bb16be2ecbe92b8521ec5978ab25697dbecb5d)
(k 7 13 0x4fd335d495286c516b12ab0cbe862ee975d14b256c22d74f17d5cd825f59753b891f2cf032bea5cfc6092a5cd215c428a556a5cd8b5316a45d53b9d0eda0ca9122e9d2a6ad25449a064cb16ba5bd611332dee24a8ab46ebb4f0bfccd43b894f4a943aed4c53ed239ebf3fb2cc45093fc28a14a8db549034fee26549930ba132a8adc6da2872f0b599953a1c6531b295f28c50b0a8519695596bb51)))))
(br 145
(br 162
(br 178
(k 7 9 0x83b04afa876113b512c3990b3508e7608e719f2b17713b086344c509f533a8aa454834dcc54a04c3b089943ea247ce798d244ce0e41eae39cc59f85f4c7522fce72870713a62bdd164344e88a8112b54a444f9cec187973287490bf9fdb6a371)
(k 9 15 0x57c2b5c3490c14299990dd470a1e57e635517390977c890f4ddc379132708e7c192f1cf43b59492df43206d3316ee43549afd8425785206a94c88540cbbd5ccb70d44818cf40f365876a39d31318e73e9215b4af90b61d489922681e0c8dd7c83b8490b3c39e42989c240ce7b097f262ae8733ca1d7c90a57912868faaee12ae73b0496a86435ce4aeaf618790f3dce708a41cf7178f73e997771ee73a0639e7f6b20e5592b67d4c31a1e65d7d16174bb1966ba7427d767d166ad12643abe70932b51564f8a9708bb30cad4093285508cdaa42655240c97aa42bd50724ca1461a061850a5aa86a38917e8d9335be0e2ec9b73a2641d1f44c5d936e72f881b4d6d57cc51a69b98b93d491f23e81c1caba3ef719e4db9d164e46daa71f0b3a1b9c34d3e50ea673d5c4cd522a5c234ce760d261e40ccb0a2e730cab933819961874332d3373ecc659ce196e7d9973176e730f9a2d20e8194f4cdce659eea371242988c72ec34e2466e567b206c318e9cd4dc248481a0f2b4c5361972b1c3215248d98771a889bc0d492e2a4ab47bb047ba85a624c9f257531039bb9c8f9895c48a46d215a8cf39d0b9b1892048a429f5521b591099a8e14aba3f71206a907d7bd258b7d))
(br 170
(br 152
(k 6 10 0x14f39cafe5462df44dd722a26d2053a5689f2e58bad0a78189f7b94f5a93a2ed5a950c78b8c522f7f55dee545cf492f6abade5be9771)
(k 8 17 0x5db9d131972b1ef4b312708e7b09835f6a22357f176e72bf5732ee3370e79bccc7b997430c51ef1317257ec32b9f96154c5a98b6530395a58b936c7b9cf3f1ae73d4e872d034eb4da545b9206e15490118ee12a3654ace44e9421a481405825dea2c883bddc54a34c31eeab2070d1ef372f3537088138421e0270aa2a9266c12e4ad1515d95a5c877609d42a6026089970899a8ad426e024cdc269ea29520260b172a2e4699c32b4dd3f1c29ba7eb51c260b16fa4fd51b28b3435532af432af2b2febecfc738bb2757e958c383cdee349))
(br 150
(k 8 13 0xabeb4b9a6273a5e618e11c29d314a9cc9855d4c3c5898a7cc3558813057226d732871515262903709013872a57ce1d6e1470973cadd6a749143c698ada94fd2843d0a4aa04c3c2943ba82fd02a9292a1dd450a5461aea50f6ab5163b998698b175a50ca1a2ab51579f93fa78d743e878529643e86c5c4d84614b22ed151a6a1a150231d3127455a848394f98b152a50c289326b22654e86227619fe249fa877308a4fd4342a055365)
(k 9 16 0xa15d49fa86b52549fa862af3718343ba9955fc30e67715a9952d52a4dd8b6d157b888cd5d4b2c353be95339eea55d7d2ae41d4b36b435a94362dc6da2a6b798a5cd6d18a31489731ce8b287672870f60dc45cec250c394297150d8a2c2915aaa454c9d246e212251b08ab80a56cb39286ba8cb2a7755f56a2d63255c86b3ba1143c2dc4beae3194e6da39c819ee2e6a9284a3a117354b84a1a2626f0395ac789206b1a6454c81a766e39ccb9fdc62a3133f237430db9992b5c687192564a98bb8ce6cb51157be8a94a9ad2d46b977371cf43ba95752c83d4454a4f4315b37176559873315a61996545715da549b9434ded629ee1a98e12070658d8f21f6b2c26b9075dcdca9d0f2a4dc81daf73750b92c263cbca9d0ccfcfc83b0d6a2a37d0ad97d845da8753429534bcccac3952c3ad5c52b852065f8aa40cbf3590f40ee661b16da266c1d8cb6a8619f53b0e3499aa38528635ce7509432ff6d57ec23dce760aa3950d339d42a8895bdce760eb42749ba66a9408e7326751ce8b10e4dd9d83718a8a19af6d2738b27f6318e0fd0141ea22ed424cd3f3177160e7cbdada629724e60254d0d11ab918a58d3261406a233ccb509396e46915246dc5837327e28c8a3289d133b88d73dd76a921ec14292a8120ec3b2d24ab8a19a64254c73d0ee21a499dc499a482ab1c9d176b894bd2851da932b54a8a1a97711ee9522e5fd258a1ce3dea62fd6fa1a9f710ab1b7715a8b54ea54a897240ea6bed26cb31))))
(br 151
(br 178
(k 8 15 0x47c80a264cd03b09135cd3cb7ac235d01a9973433520cf5dc4ec33f2c680d2c216565beba08aa9575422875f6090f6d4a1db5c21529130443c04b9b86f244d1fb48e117695a848dabec11c229cc12e503991de19f2b8790f4ae362ee26a9b0d145491b1030f103795a58212bc4982852d5422a685286b55a60204cd030f19f1b428915a98aa9b0cf427dc24f52b28b0130421656e15495315795a0f614052a46cd0b06bb391336b94b9c8d74e46dc063e47e562bcada4c2653b332b75308795a66bb22e2666631656b310ab08b32d54263c8760b4e1f491823dd1b286bb143328994eae44af7240b043490a55f4231d32c5ae95f232b518e9d4a8c52d4c7c7e93312862848a276324ad1312b87d144296b190e195ce55252d31237394652a1ac97a499f46495b1ca1c3ebb51)
(br 162
(k 9 15 0x161544a4ee4c2a9234cc5b09a4619de8116e2575da491f4dd0f21eabd2ef240d0d46ca4c3ec258d1b1b70fb4949a8b8487949546564ac70987734b569819038990330ce78da1c8da965cd0a6292b262711430d2ff062a3332934bbb9795a46988cbc9c50da9b3cdea6240e9259d995270a4c4a4b86d244d0f11b4393a81386c2526a35f1139890f4ac70c6d13b0963386d25a489a36a9a8a64819ae47d5a44d0347d57b1a5661d3721a89a375fd498323695a1c9933c6da5683b847392143932679037097f264ad2d1a6af39c6d96757878d343c77cad135b90f3045d8bb549825d19e65a746790e7d2b44983b9a50e7098d4f6be4cad467986175c234ccb30d024ca154243d5f29f8526e958db73aa6a3892926190344f7227cc52dc5fb0cd24095124298aa29d1a65fab4b924242aa434a92c56784fbdcef41d1b136a8951ca951c1c0c81c4d0e4c46395c712fc80a264c4c38dee46350fa491398a04b9a96546066359789af8a125689cc50125654d45337d)
(k 9 16 0x16328454dc369077a870a2ef325eeba2ed5244cb19af43c4d8452d0210340ab49db4903666c23dcaf18e57ab448902c1322dc8bbd0957409329daecc496b5a53eda2c2c12c2a9bece4638abae4a1c285dc0c6bb9c819b75754873dec2ee06c7aed44b09422dac10d240ab662304289c2a99c8a92cea228753102166814e94255d0f5494b50ca5a876d90d84a9a1e4acb4ac343236b0d3e435d2a643d795a58280cf42a6364853b510cb4cc8fb790f21f5db0859c3d3da9d270a8528652efa57cc6d867230501a481537db0ce4958cb55f0a54d462a2a66929652d43287a190cc453f5b3913270d443c90adc8bb304a1584d21c999275c24c8692d2c722f53182b9c2d26da6551566458e86a7e142eea7214e4386d224ec72e4c7a0353c2d2453d43c2a92285525254354ca1ed75a50d4b30a45484a9c4d865a684b0e54ca94f656fab497936e648095f406fa8c8e1bc88db86d239d19a8e14a8ac231d2b54f0b492a2266c2544b913361ca91b2e70aa99ead45e6924e54b263b52d2286ad27662a890743c93ab493aee93952c2585b913387e869385b684edb5614e452f0b518a8cb284a918640d3b311c35109d638d34ae6e636c34918e4e8ada8c5463a9e466a227561a4e16ba1236117665a7490aa46569230eba2ecc3b0a865a9529e9c85da566220287e857d21f9531e5ce169226ea9b4250d4fc49336921ed090352f13611a154f0b49968a4aa3032aea4a7f2b2c287d0c878a4b1e0689a3c9ca4250d2b6390344d1f5322681a1e546565dcdcb18af98aa254457a3f7d9cc6c2894f52772c4932b9ae979585952d270831a8e14d09512497215f0fb0d748790f60d24a498224499b0aa67ac5)))
(br 169
(k 8 13 0x39cd72971311f29c19a869317dada6d8f0320e47d3726f436393140cb2965b8ce63635e2631cd795aac7b9ce12e8d2dccf315de2bcb76b93935e36314b9a1ecf18ed79593f4c626b312a6394308f45adc63aad6a132b57385bd54a7caca1983397b8aaa644dd4e5555e9f0c7a189f4cd36ab81b2c47e564ad9e47cb4d0cabacd3e2aebe2ccaba789f2c6b729c9ea5ab31374f242a4d0cb5a93378788d956b50f6c51361dd562ad1ac12629ba5ab37781fa7cb715e42aac599494a90aa9166a4ab49ba4296a85ae1964db1c9b8aba7a9c9ba5c65a869ba7cbca429babe06d3)
(br 178
(k 8 11 0x4fcaba66236872b0d73136f30b612bab9a5867d867f2d2aa8f8b0c3c54b5e66316c12bb810c0a15536195cf4a590f18e585af430e1285ae18b6187db66615d63e5d432875f95d244acb7316b0d0caf98b3fb897313a698c762d3d3f4a92b40c60cf422cb7638c78dd0c8dabf3fae9035ac57f1743a4cc44a91a5591e1575d8d89523c28ae2ab18e62c6d5231454a924cee2ab2ae8f0e754943b8abb1b609434f48f1522af7fb8aaca5ae254c6d6a14363a5495aa4a1d7499a1e186624cd8349292d594955efe31d1a67dc53a1449d122628915adc57339)
(br 184
(k 7 12 0x1431975d12ba7957286c5ae84fcfd43b6cc46598d81a569f99b5b696236ae27ce717f7394352eee4fdb56a2349f09f81d758a46d4b50eeb390db34d0252d3757d825d61a4cce132b31b6d24659a69588d998b7c0c81cdc7398b3f988c7e6ce726737267311a665cae9355)
(k 9 16 0x29ea5cb4a7ada5a88dd758a32cbec0d4352eeb3929e50eda1014ae9e9fb16bb311b62af3358d434aeea5d58a58f0a5756d286b6e14b0b1742256c5be96d18f031aedb26eb0b4ccb2bb2bcad2469869a86c10bf5488160a16ea126c71269bb4c8cb2c69952ab5a89f2370f3023ccad8b3d2e629eb0cc498cde0619739a19318993926349959373632d12a93cc45ce56a1cf7124acae9c3391533d257492e64e6baa4cc6fa26e95d24b9a96a1cf72b5512d6293dc2aea50e2a2929ee149c9a59eadac513d9cdd4a5a6315bb92d32d1340c69a2681e6d3e27b8527b75455ce30b3d2674914343266a59494c686585015567b7726216b619e8ef35c43666db40c99b4c9bb2c9ecae939bca8a5ce465e57494c4aba973d25698a93552369ea6240e924c549aae6caa96ae7be9332c3432374f0ef99d24405566e5553a29ea4ca2454b0aba51d093d405314c8a12bccf266a7a869ea4ca4aaa99349492e681a274f267433dddca19362a51b2e4a1b04a2203b910e691c9614c532e726234949708c13a955216ea4f442a0749629613152a4e495d245c983318aa3434cab9592d8994f4fe069fd68a5cb444e5b5528640eab311024dd8542880e14a1a56a95a8aecad8a585850ab5daacf7136b2964feaa2ff039e863a042bd96992266988ae07425553dc4932ab1a68d9969318e69a06408a5e54611dd3d49881b1c5ab2d3269bb850d56c11378189999afc26e068db1ca1b2dce4e52b18e952737532ac494938495df5898a8993a8c74ad54a4a729e8abaab151a26f4318f2b25a98c4ca1b2c4e58e4dda6485614dd7e304c565c0d3f5f)))))))))
(br 145
(br 162
(k 9 17 0x147dcaa4ad15a32cdb549346397629d966090354d6b150ca5a84caa62a12aa930e3431cbf318bf33d53cd8bb65d445a98e4ab144a95a5e71a33cad99f7921b6d5553a58422d562bc507a42c852682fcca4dc690354e2a16f2f1765bd4c5fc2d121ec7733c63d4ea22a426e34bfaa7150d3a9d456a1b6b512ac72ed8a2a45490ac6a2515315825e5215455a2a44d1ee60c546798256a2454d535112a56a2a3acc119ea91e465a653a274a944f148b7115a554a95a919309615c5122dc738c69993365aa415552569844a90b2ed52568e453a0689bc8c71ae73aa481a862a4ac6dc3cbb628c52d439f362ed9636e66a918e65a56a22c74b5855b1068fa8e6ba1e4cd1540ee252ccf31887de55158423903bfdc49b970b7979473dd0fa9949af8bcc3eb6314a4ecca495261a8aec6396e31edeaf8f75f8fb42d9e52d0b18f5387dacb88b3bca2a4dd5b5853a48503a8b9c1a8bb33d3a1769d4292a43d0762d542a23ca1152610cb5495a392f2b0903b8c544ad03b085be2445de45bd8442292cf568adaed3342c73b3eaa33c56adc5dc3c8bb8a74aa8212b6f24ad03b890332ec289152819495088539c4e91f6640c73aa4c22a46dc7ce73d8f74ad448b951124853f34ef22eea256ca7ab7792162659f512763da255242d822ccc718e67d245daa53a4ac40a8495b04305714091f54a762a2163d8cf35cca47c7b36aa495a864a39c73afc3db2c48502ad1b6a12926d9969d2168a9214eb050a47cad9ee3dca7318b31cde49fa6e47ef240e724ad1fb8c5454d8e90a749d8fb168f7515a89924c6d132274db852564aea636d87710cf4290b4e8f74cd258b7d)
(br 170
(k 9 14 0x4dd571039f97551e6f611579bde486a065d54754d4454d8a4dd2b18e9d26e85202b554ce42766e24f4728f374290339d6b2114231cc127f212fe814e9475459a42cbb27e65de50a4dc9bd458d5e456cd29d5a8b3196b39dc9b1b6bf4ad8b4927e54a724fef24fcc5a4c9483886d5e8e17ee732d579b90b55c5db9ccba1886dac56d4ca9d1c3d927568c542d7f3719eb5cacaf8855fd0e92287472a62ff530eb914e8bfd4f1b49266a5a8e5cd5fa1e065a234c528ec6e04a9a6f795464b951ae32dce1cf0d2ae76a59276649faa48b9d70da390332d2b15265afccc9cf619b885afe862573f50cc19d6739b32ae7636e8640e97013169da86a5bdc4ad8e54903176e786d1e5a31463a0473c344fe2aa8aa64b892a686a565fc99976e755cbab2e6e5bc5db9ccba195739e7e45c6bd2c2a6ea31dce40d9631d2babcdcc48a7b1eae22f37baa973b1ae39d579bccc65a6ebf937b090144eaf3f8a89ba7f5726ecb1669fb9c9f98f3b92854cdc0b58e2a5439ba1b51196216a24374b792e6a189bcfcee4dd5356a569d21663aa69bb169371)
(br 150
(k 8 12 0x639d4ba98a5d4a99ee31dcf43c094f50c54a862e69d3ac5455aa6306ea8aa14a1a9e4ead431c913ab171216786957a1a9789cadb42d52763861202599d4c6eb6a60bfc06a785497021324e95342e145db16da1d5255b42ed0a31c992ad6b0105d9d6ea2eb995ae34668bb5aa772b490bad68bb3a886a84c1286b9aa4a5f144ea9e609d62a14340a1a75ba9012666d1874918ea95a8a19b45dee661d258a177013dc89aae4ae963de87150ea50d01368ab54d52b529e36b171361)
(k 9 16 0x2842eaa48f919aba8639d57b0e14284ea6b51b752ae2d45193a6dcc89d54f0a55d1f28f374ad537d11f39e8e47e966157d4deae31eb644d7525639e2785a9dc44e942337124fd39be953ca8b515359a849d2729fe175a4fcb6e8446eb4a796da9a7e31e577d0d754d2b9b937a3a879554835f0ba14a9955f4cade4beed56d33446912c518e9d1539ba7647d6d9fecc95ae6a7a767b2574b2564fea64fedabaa56e3510a928e28543b6e8435d47739d6669374fd437d5c467aeb21a890147c53db42ecea51efa306e375a4c3454f0a51d53142dbba8c5304afaeaa9be85191ac736c6291ab31ad46aa6a9b892b0bb50c34a986d50e144de1a695ad1668d549534ff0b893663d88d1ed5266816b1cb362dc4639423aea6285b795a890d18e86e0463b4b790b53ae14cb91b5f8c7b98c72ee5e5468660657950ca2a663aa4b5bc8a9a36a9a88ea0b58b7112b3a9392af1a4ed3fbc8c762df69325))))
(br 157
(br 178
(br 91
(k 7 13 0x22a64969155088928d82751134e5518a844b043dec6a92864a7d18e66822d7512c50f2348c73884558cb2554a99f72523f45b892545e9231d52b520e31ea22bac79ca32a491529654c7d19a2a544651e449891ef2d4f44621f2d4651f45945b892b44d3d2573922715516ba22f2d464aaa87155150231d190f7aaabb395152a12b5d47caac5e924e495d143ca5552555155454923e95d161a9d)
(k 9 15 0xbb4ac7510f548bb31cc13aa2a2fcbb42cb48fa36274ea177a586abb4917648c945263e4ae1e4cd1f24b4f29c8fd9c6297f577794f13b2d18f257b8ab314aab0463b3cbf8395355d5d20f5122e8fd248da3f3d1eed2ac6434a94e9672d2f28596725d0a4c45855ce58e518a32257649497c553328b1f1deb3aed824951b2674518e2ec8b8522a9523e8b977495a9791df5710f2d95f556f2b1b1ca72929ec5d5233d4521f334f48f956b398e53aed4223f5122f49152616aa2eebb3920e31d078f90f2ee57452933d13eae90f868c74091554cb53adb0bba4a7a39d074f68a2a55d09daece4aad253d21f4595939524b4cf4628e7274b3a14b554d163e61632244851f6c1256a4b148dad4c490b4690b5e4fa1df794296aa992df454a9246eba2ee1a45d0722a5db1c63a1bbb2d863e149cd750d38867b1d665554528b492ab0dbc89f25644d56c71eebb176cf4e863c5c43d8e7b13a628bb63a7c8fa6647d018392f47deeab18a2a58e698f75fa342c93f3bd52555458690d4951ba497d46d45aeb3c9633cef47d6719f5723647c5c62a2a4ad764963ec72565ac1db62fc5dbbd1f1de899258fb1c63a3e436371729254a8af723ea4c1d261468d18e454755da844f9eec111b9e90f968bba2979929558a8bf2ed0aa916663896b9cc72aaf75da75036b316aa92b3068a46c9fadf2517f8fa5745b8925254a8aaab799a46d9e39d552332d5da7492aa2b0a8496aaa2ee8ac1869511de63c9492a8b2b21a5590363cb6ba13b2b2165393f436f25ed2bc0ae3250ef92ce48f9f74523eb39819291f5acf4879f6c0a732d5487dc94ae99e929079ec6c9297e9ec7caecae9347))
(br 190
(k 9 16 0x4ad0140c95ab6314db2ce1420f9d959538fdc436e3e1ef8942c7bd4e56a923e47f0a23f792364ee144fe76e227f1f4ad533912b11f75aa4958eb0a90a3aceaa1486a251e930d1a144aa24acbba1749c2883cad278a89393a33e373928e9c90b8da2e2169d95d258b5d0bb4e95f609421b4c1d68c730495a870a14d033055b24fb92077918995d455249c2ed832115a60d2515ba85fc548d93a0c4b38510bbfa029592746f0a46eeb4915b5d97f2af9bc291b56c7bd5f6a156bb2b763bac8454cc7c38bb818bbad956a95a91554cb491b2ce1427efe95a8f4962cf45d96a51d5b314a12b6a9c49ad15ba3a565aaa7022a6afd8ca9dfd47bc8739f4859ee8d28eb8a1410af2a11ee859812a642dc5123dd0bbcaa463ab61572bc4863d1ef242cf7b8b16ba54d8518b711575d11fbcaa672304d2aea31d2b5acf485aa642d82508ab54d6b7911f55a3633ea646d8ec5a4c94c4907b8af29ea922175710babe04b1ad7510c14dc8ba76ba20cb35489d40e2442d533d11554ce4a8d265641d0d13b5120f7920f8118f3d18b3916a8397962d264e3dd0b10b5496bb518e5590bb8a92c5216509822ad8a5ade64b551897b8c72fdd627d772df5387862e26164ad37312f7292548efb8c2e4a51c83cf477cdccda02a993d73d26362d4ad2dec716a590c74ea04bfa566d95363d2461aa654c5db0d8a56dc431cf660d634f949858c7738c739ea6a98f90b336a4832d76915c6f20decfa889f42d126519e5fa144895b496f2c10d2042936398242a745d885de5515f867a050aad2cecd8725e5639e869e6ea218d3ab5909155e4608c74ec844890762e163345)
(br 184
(k 8 13 0x17323f4b5d4819b65b95fd68b73aaeb512a30d1376d58a2d65e51b15a892f9cd74afa362dea6264a918a54eb45490b8a95362a36ba2deceb0b79316932528e47d2b216c132d3a4362a2d4b780834b1cb0a0ea91768ab048fab51218f1530b514048f8af2649ca574a2dc5dc7d21c2b14269762558a4de2ac11266949a57d378a92f42c50e1f7926f15448b72fe022a7490315be16a2a923e80985a8ab4bb451d683a9241d495166640d6b19b83aaca396e31e0eb59b32deaf372d6abc355321654d0b628891ee9de2d1549958893dc515521756b791ee3be6ec51d64b55)
(br 196
(k 9 15 0x22aa18a38f2c590a4b5d16a80d8451d5a2545dd84a5de485a375d4e895d762b451ee808f713ac743495a1b378a851eba54a1a9d4b68a92d546397f51d8a4ae8a4deaa31532555525755a47d2550cf4b0893436a26945aaa4b4e167a58d692c2b18811861e1868e0c32156de4a3b0a5e5533d0a1318b73dd47cd8bb65d444d90a4c83d4ab168a11f1518f3d515251153165693e14a2a6e9522a456030daa9748aac2456ba676a21972b304c59ea4a26e9389d12ac595c542a98b3d496aa614b5584b08818ad75510cb4e89d5a8832657f62cf4aec948796b22e7badc95b6c17a062a2d4ab117aeb167a92d548a16b3d15210315968a99ea4b552eeb48aa026b4dab0ab5242c52a62cf37a3dd4ba881bf8c7a3de67a616a23dd3db095316493a2a4570a812569513a8bc3525aa9d44ac95c56ba13b5d5d45bc8dac35da3a56c59e9810cd16d764a49c6086db1d3a31d8b2b15d9384e98b5d2a6573d22662c96aa8d)
(k 8 14 0x1532dd4f55cd6dd46394f5cf5a2dcdb3aaeb5114748458e2b85a8c34adb5a33c2ec0456cf73add47bad420245c2b16c23147b95754e2bad1479bb5b75b4cb457d7636ec6b4961616a226e28ea9b064246f0a75ba8bf953a517680e145d8492eeb4808c79084fb1f0a755a99b28e3add4bceb4c5a37851769596351f8a5af0b4962cf450e4246e924067231d2a22c4f9a4c11e487a42950a327ca1a75b5909699ea2496a9299628c5a6f3d8a896d842dcc24a93349216b196187a03a528690ed575286c08b9a74c55a49bde67a57d63a8c575a3dc6468e51d3a46d2b9e86912487d8480e969246e72c5256bc963a8c551b5d13e4694b2eb47bc850e167230a4dd0dc0cac57a963149be0462de51b4728e7bce6ba2fe9ce949ce74adabe16abbd2e0446d74214b53ae169325)))))
(br 133
(br 162
(k 9 14 0x10f5a4c797e5db6caa9254df1f5f182659436dd4c55f2e5a5515d89daa9cf47242525822ed5235ccf398ef2a6365a561545214edac29ca16d89be3ebe4acdba98bf2eca12b4678e68d91ea9b5862a5521176a9a397487a024852b4dd5712a54974609862753e679bed64bd0f24b5f54db647cbf112c1a391432ed640d1faf860c7e8e4bccbae673aab470ca32d3b6b103b593d47e8e45ca93d36cab9214971f5f1765092b568bb2b5536b24a35e57533324a93d908d354d1cbb892be494cb40ed64968e32eafe3c92b6c8faaf470655d92b4e8bb8ddaca4abe2a5031824e9bed62031fa39172a2045ab6c928b56dd7c5dd4c5f976292bb5494956dac92a062fca78faaf472edc429e3e31b8952e7a9f9194966e52435e966269f250a98dcdcaba06398c1285023dccf4ecaed62e662bbcb9accdb14681cdc909522cf21bcad33d4fc5faaf2ba38e71ae5a98b1f1826594234cc15a91f62c9462cfc7ba3e658d332eaf2ba9df40cb895497d2fe7e36c59e931b1aec7969a3c7c1777334e930f978c7a9e9ea871b17f151df19999731965096754a04778bbc7a4c43887aedaeabb6c35d52abdf45d877548d739850982852550235ccf4edac2edde6b8a95fd1e5765)
(k 9 16 0x4dd4f2faa985daa5572b256a19272f72b486a24bd6b5f57525765137caa54609324692b24e95cdf2a51eca4dd47beb16935d3426b57d57582256b304581aec5daad3a20495a8eb3146c32ad4246c5dcdc658bb2872a55efb611ce49e24afd45525f44dd61608a9df589569d6ea2748d9579593f54e3ea9152958cf4ed242ed3a2a69dc291f4ae9275b28bf39d1717f2f2676517654d1c5fa4c6ba36485769d236498a9a3aac27dae36e3e9991f95d4c6191b45c52ed7a5117bedd69217e55df553375a97d12690aecb0a6e49a7c5197655cac8d927ae89be5493df565a4d1d8b3d1522fe8633db655d439596f4ac57ee333a98a93bd3715f90aac6b96351c90b5ef252f13539e9435bca186bd1e56ab14251d5795cdcb28ab39e869bd4eba57cb551c8f0a9a3aad372ca598d35ad4ea25f54b14f99a876557c739674711ba3dbcafafa4ad732ae95df68eab166284ab5d9271273d6088f34c47aed6a23cab62d4e93252d25a95713a2fd57472dec4d0e564ae4e0bb40d85532aca39474eaa655dc6661764fee2bea74a1aad53908d32cb332a721147b0c9c594a9b096b9b95f55aa72b9e9714dc274d754efb270cb4ea6e54e8633eaf2ba48a4943a3aac9597199a87532d6a9cde4b55))
(br 139
(br 170
(k 8 13 0x89ce436cb59ec84ad9a640dd645596a4cdca38c73de722a6a99e957a4caca98d383961a19079ca7a434d297f63dcc4ec1cbfa493d13b3921b619694b296a9d852d16b638db4ece4409533d2deb1aef4995d949994733e6e54d7f55e5a11a2cb7363aa7332a72d2d65aea72b28e80cde9254d0755d4302accd524dd77aed844e977614a9aa4aa62de67b951a65cc65d0cb0aa74b959033accb9b8eb52d653dc75a1b47968759a7532a7612b6a1c9cb0aa66145bd74beaa58f2b22a628ebd68d33ad53379ee24619a665947759471cf372d753999075cca5d94cb55e5651c56e6f331973f9089d595532973716b4ecae9371)
(k 9 16 0x950919bb145491fbc947ba9034fd5754c958cb5093b992af852ea59153a7a3e54ceb9ba56a9be85954ca5abe952e695953a1aa6ca54d6747ca5aa737185abcac9597fce8eb636f233f0a3ad1bb6d3ee2594f70f7b2a5451d1a40cf751efa18f1946ecac5aece499ada4ceea36c4e8d72575a35ed73314799cfeca33d65256655ee9513a4bd37ca92b4defa1672bb2b16bb492c251d616289badab4c54b52e953214b5256c5d68cf30ab69adb4c543df6ab52a6a5a8e52ec256ca9d1ed254e737529275b14ea53c8acfcb7d2c3aedaaed1f1221b472964668f6d14254d374e89d42d741eeb5c68c74ed272a43c54adc24ea7392c74f1ae958759aeb75aea74b1b73f232ae9523acc386d1ecb2d0b34e89f35d822a6b32dd422bcd717d599a15ba875a2726b8db5b94e9d3049cb42a1c299333c63a8eb318ea719675adcd69474ad81ca8eb46a844ac9f46b06ba0952b26e5999493ee4a3db4c7a5b5d1b639d7308a3111aa1ca92d287424aefb61095b1cc7a74c7966251666d996fb390babe95d52dae40d3f7954881036ee5537d1b9548a1aea3445440a9cb76096118321161cad255a31d85055cad254275ba89d102166c74ed24638c72292b24cb64e6f23dd664cc63cad471264fce53aa9063a744eb370a274c1182b7a49d6ca2bf7d2fa24ea63dd43b0ed4abe54b689db4901183395a6fa27437d944eda48a4acb2ce463e04b385153229374ad53be9391d6a9a37a1c2937ba8f7274a3b0493a9647a4447a6ea1ca93354d1b23c63a76cb4916e2a77d5d68f21195194ba1a69f2067b39efa24c9c8ca7918e91b2aa56a54d4b27422881d4efa31d1bb2d24a1d7465a7c4dd1a236f23ad1bae91b36e93472c231d65c28b727eba36d8116f6ba4cad8b3d))
(br 151
(br 178
(k 9 19 0x16150d3f25b3929f25544ababa54cf463a4a86d244ad03b9933b4a5a4ce1f4512529d8e575495d8c723e27d0f6391543d9eaf18e4b5394f6ba4cc81d161a2df1ba4aed3a13aab2bcb313a4faed822ed3d09f9caa25923253b0b992ce47d0fa28c792dc44ea549e98a92d256a28b5d25b0d2364050d42a4b4914e95508d731ca149463b3c47d8e4b94e7b20689a4a25e1e9f0cf2fe8a43e5a92a7a9924a8d54b6c49539c292a4b552454bbaea9229f2d6394924b532e6c7c58c74f4a4d763652d2d4f6c25cc73a971b19f0fa290349487d146bd261a52487a5ac7233612a2a4dbc40ca99eabb1b22a548c787d14a78a9a291fa4c34de3bd0f1425489777a2633e1ed71422ba9d315764f533608595256a7726689945b4913968bb87b1ca2c1db76b0c69ef4352cc5d3f125fd13227012a70fb084ed0d3f13a4fa034fb491f17ea923ec10cf4ea845d85f43d8221f79548bb32cc74ee3c5cef246c405530fb0dae8a63c549948da32759e90108a428eabb29e5f8e79ec7ca2cac36d3a21552639825157f0fa4858ef2686e21d692c1085b59b6a910aa4a864a8133233487c34b9a96a9c490f5cee216ac71d6aed4d0dbc88c89d40903869035494353ebb8910a4cd0f1b7038694faeda65a5a51f2e65a6566469f932368f92a5aa8495a5b6743e8a514b4dc4a5aa55da88b50c7b9a8a95182a2dc459ee6a2a5aa9576724644b63ea99e8fb32a86da492c3e93470a13e96344cd74e8549f6722d254a76a250d0d14999c3c758d7b4c568a31c66a1a2a542205827d928c722a86a846bae227d3d40a923be1a9d0a740b04ea4654925aa4a644b6ba89629515cd3d12e479648fdc431e4b490fa5faa56a5a495a1a3ece78f8c587d148ca3f3918aaea3e86d252ab7)
(br 184
(k 8 14 0x33d531d466a3453ed640d67a39196d8db5bdb4a9ae6a5e149596e2ceafa392b56e9652f0a4dd53b6d450d151bf951b496943d0218b932f2b1d9d0f2bf516d85f52457d9c9995f0f546d6327912cf6d23f8da391f21f4918a54abc43d52cb5b91f169c7914b5ac7931638fadc33d965e69231dcf0fe29c32ecb3aae5a6a38f15181aaf471964a91fab8a9a4adc6595181aae63d0da4dac87a66a88cb47ce71a757257495b93347cb49cf6743c3796f51c78eb40c818bd3338367a391487a062dd0f2e7472a2b4e3f2e292db51c4ea92b75d881d1cb77394930a7121ea8e3c80afd0db58572b450cb8a90308bb522a22d4539628a943ca194787e568b5d06da272a43d522ed6a47d8a1efad15262a36ba314af1f6cb21e57d5ce7a88cd10a5157326de43ed53511d4b9b169325)
(br 202
(k 9 19 0x8f5e4a29845748794361a2a42436929d2f33d1611968fa868a9292a89149aeb14154ab4e9422ed52304c5448a12644790e9d13a6398a895b8a113647a743692b4e98a89379490c24f9829d10e3caa47b98a992a23068a9298a89a38845762ab08a922b5d496a22750313a99206a1494c59eea44f6daa488f26495a8964614b5b496b54c4353b6921a5a91b54d868a30b8fa885d95c65e3cbf4b4b4c369262465d8431ea9b0d14a4ad67b0125aae88fe3d0fa2ab4c496a428cd614b5b491510db18fbb386ddcc80e3ea64deaf793225a90d2d60225585436f262da68a18b033bc5d9972b21e5b9822ec8950c36c235a57f0a4954554de45bd572068dd14b554d867a4045fb1a2038f2fef3451770d0c32511f5aa4b3d28ac5a48db18e6d95c4aed231e1f8f152bf1b632d5754c54125422ed53251375495fa4cf6a25d0e75484ea0349868cd13ab5214c2a1b69203499686dda481d84a8ad240ec218adb18267d1c5490d44adc6e2dd0d173b0ad38f26e5ca4ac2484e228503869155bd333df1e4cd7f6b23e5cd6323e36e1f67bc8bca044ec3486d26d236d6ba8aec81949586d646ccbc78a95bb9e8a62440d3b512a285242545ee9532e31cc14e94e5d96f6798f7bd149b961a290326ecba896b51e92c5ae8c128aa88d7bce1426f895453a39e8a49d5162d7413b1f5a91f62d267a17650952628ef9ede4c69426293dc2d2448a9232d5351928544858530a6d94790da487ad254f0b499689d5261a177ad6144e953c29531d71ba4ad446e92c59e8e713662b0b4930b51929d42a573b0af21666daa473d76a24f41bcdb81aaf5d2d6b0a7b49629494a951156a8d264a8d)
(k 9 19 0x17b13ba51423bcb595260d4f1a25a81d2974d29d4509826349154a32584a1143993adb454d3a0aa8109177c3481914759d543691b631ea914295c6af339182bc8c750881206608c750de75a234c6a8481db4d6b7250de5533d2c6b4b5a5cd2d13a95da48d8dbb1de67b5d2d211aa9b68e7aed44818ef40e9e5ae861425d1b6759c97352cabcf6f21d5574f6da50eba39ea250d39143490a196a92a897496eb4b7a2a122bb869d50a5cd5d4ae1437875c6af2616a243c1bc6d56cf74070a54f6a1b71554d848093a61549484eb6d22b69969696d42fe3f4922aa92a669ef3859ead4b0aa2274a5a24a7961a4eb46dad2b0ada75969034e48dd249514f90a2490eb481aa244e721efc5a4a36ba34ab5d249bb5a44932454db46d74a4af3859eb145f9362b67b9d70a2a7799e850e9463e34509b785a88cd2a616eb47d9ae87a36bb252021dcc1182758a89b9d5011b69d5a8756290113aa3c543ab0ac5b48b7305c51d4a1a97852863dcda40552b521ec5b089fb5b15206c515325ae94b14f8f99673c9481915d6d76a22a2408752070a40c8da57ad2568daea74c2abac126eb98e7dca5aa923655c6928495a026d1670a54ad4236bb2512b2068d586ba6e70ac59e8b714ec11475494256de4284fb43ef2b0e34509022852554cf45a86daeccf5492b5110a4ab142074747d3a5862a31f5d9e8b4c553d2ef168b89))))
(k 7 11 0x15d302577129fcb416abb9b8b59ec842ea815dc9c436aa8c88313ebb9392761d0ca5a4a5566e4955d9cc4c89913599072cca7c4d5640e966556524b0f2ab275dccc9f93f4de4a4f56193bec61a7a4dd76142bb8692a47c8988f9ba4c9b96a7d1369ed0c60afd8e4f53327ab5908bf49d494853917e99d144daca5f68a5acf5531b))))))))))))⟩

set_option maxHeartbeats 4000000 in
theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
  intro c hr hb p hp h111 h126 earlier h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  have edge : c 110 = true ∧ c 127 = false := earlier 0 (by decide)
  obtain ⟨F, hF, hc⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · have closed : ClosedState 0 238 (0x8400105000000000000000000000000000, 0x4010c1248000000000000000000000000000) := bundle0.1
    refine use ([(110, true), (127, false), (111, false), (126, false)] ++ [(120, false), (116, true), (114, false), (108, true), (130, true), (132, false), (135, true), (142, false), (117, false)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [edge.1, edge.2, h111, h126]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x400105000000000000000000000000000, 0x90c1048000000000000000000000000000) := bundle0.2.1
    refine use ([(110, true), (127, false), (111, false), (126, false)] ++ [(120, false), (116, true), (114, false), (108, true), (130, true), (132, false), (135, false)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [edge.1, edge.2, h111, h126]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x105000000000000000000000000000, 0x4c1048000000000000000000000000000) := bundle0.2.2.1
    refine use ([(110, true), (127, false), (111, false), (126, false)] ++ [(120, false), (116, true), (114, false), (108, true), (130, false)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [edge.1, edge.2, h111, h126]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x1000104000000000000000000000000000, 0xc1049000000000000000000000000000) := (br 130 bundle0.2.2.2.1 (br 136 bundle0.2.2.2.2 (br 142 bundle1.1 (br 160 bundle1.2.1 bundle1.2.2))))
    refine use ([(110, true), (127, false), (111, false), (126, false)] ++ [(120, false), (116, true), (114, false), (108, false), (132, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [edge.1, edge.2, h111, h126]
    · exact hc q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1.result
