import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-
New certificates for the first agreement at index one. Branch on the
two possible colours, propagate the forced cells and retain unresolved
boards for up to eight further choices. The picker favours a cell in
several short residual windows, then cells near the centre. Only the
one-cell-per-board property matters to soundness.

The 238-cell checker and compaction argument follow #361492 (11311945),
based on Michael Siebert's lane-parallel propagation. As in #358276,
mask only after combining the red-pair deductions. The window scoring
adapts @para1lel's W(3,15) step-six reduction to progressions of length 16.
-/
namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4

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
  | [], g, a, s => Nat.beq (unresolved a (advance 0 g (tiles g (low 238)) 2 s)) 0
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
    have ht := advance_sound (by decide) hj hn 2 s hs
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


set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem bundle0 :
    ClosedState 0 238 (0x101004000000000000000000000000000, 0xc4008000000000000000000000000000) ∧
    ClosedState 0 238 (0x410001005000040000000000000000000000, 0x1c4008000000000000000000000000000) ∧
    ClosedState 0 238 (0x410001005000000400000000000000000000, 0x1c4008000040000000000000000000000) ∧
    ClosedState 0 238 (0x21106000000000000000000000000000, 0x101c4009400000000000000000000000000) ∧
    ClosedState 0 238 (0x1001106000000000000000000000000000, 0x103e4009400000000000000000000000000) ∧
    ClosedState 0 238 (0x2001106000000000000000000000000000, 0x113e4009400000000000000000000000000) ∧
    ClosedState 0 238 (0x2001104000000000000000000000000000, 0x101c600b400000000000000000000000000) ∧
    ClosedState 0 238 (0x1104080000000000000000000000000, 0x121c600b400000000000000000000000000) :=
  ⟨(br 106
(br 142
(br 129
(br 68
(k 7 12 0xbcea58a1d3f7b14c51e38e54b175c1e79e00c9c3d17d31748788ba50c271da1b8393ac17ef9dda030bc58d8dd688f30f12dd8b86376b047a97abe75d9e2c8d7c362a484a2eb3dd92f58bbd74e7a8ba289f75e9321a0687a87c478e38b251bf3073c019385f4e6c597ef69a6d1a0f35d26b85fa7bb4c39d66b8946635cdc8c58a49389212d497818923d2c8bcf1)
(br 76
(k 9 16 0x62e397ab558eb9fbd8b9e5eb056a12876c74cc9234799bec7a81dede7521d17981d5451248c7170cc50fbb79e187ddbec7887dd820d1e76e0f52a582bcc1e2608f5372dd7c9922707d70c4b25f2128923b487bd4250768b83e9cf715abcd8a314798bd478e3953ae62b0c3c73c12eed1140e06108c4fc4917d38b31441bd609bb4d35ca1f94d798922f8620b047e241bdd72f54b9e6ed074941eb9a097769ae6e8217ae8b1579dbcf52d582bf0c57ac6a0917c824f6862271de2094c06a4511ed0086e3bf14c9609937e66b06943116d4aa8b2310946a063a1b924c1518d3046f7dda56af35f6608a38abe41e78fa63ef2897ec0a58947f58f33a4fb831fd69d33e46bd49647d04bc8685eabcc45c70779b9195add68aff4edf6cc5648b36a6ce098227018922e18a9e389218a099a1246824942fa628e789a4928966fc2ceed36cdc255f26681b823e2bcc1e2d1c7b79b)
(k 9 16 0x1da170bc4e2cb1c5941264d45c779520841f3d0c250a83a353f074bcad05f3f670882cfdf24e1a8f49e38e2e062a8fc6a4c11d628078e6f7d70fcbe41d2079e260985cb1cf05f1c1de2eb3302752379f476fc13d48a31a05ef5623bae14634aa1189c773c033f7938551e6662087a3bc5f1e78ced06e4e2c8b83bd3a50cc51049c7e1f8b8183ac56ed01952c52a434fc2e260a884dde033f0622107430c41a030c4aabbccc7924952621fce90c4533effac79128a9c5317e22f50f5de6628689952590b47e09914f5e880eb7bf28d6efbc4918d69186213179d60e8d446270740e9f8b48c4e330ccf5e406a84cc8b2d05c9c6a82628d49ca662305c9d4443591394a3ddfa28b0cdbc6289a998ceddb0246201e3b3c260f32701c5cc505f5c6ed2f27b80c5f4c19d18f131cbcf3e798626ef2289262289a9181a7d5a9bccc28988a24133118983a2f55d262aa68c41048181a7d5a916dc9c1de5117db9de508a38a2f5c90ddb3824f32f50dc62a62a924a22f8e0940cdde663441b3bc660681939326ef5e62f6e209241dea2034dd66fc3121809032f0922103271245f4cad144b37abfcf9b)))
(br 123
(k 9 17 0x24a644ea6d189b820197c54a56c59ef10c15332778b87e03230fc6617018deef08c060fc473af6c19cf10473976e7682e2d17c58661511cef05e99dda109f87e0636266c87e29ad0cc5b7a1180c5233b909551d43f05764f49a2497a7b32588b53f1de2180f3d72ba0a8465286fe91249ea193f0a40c49179da2682e093b4a29de254f6ae8c1e610944a528ecd6823b5a32f4a3325289bfa4ab08ed67689a0b82aa68a7797b567e94edc14cfef2b44d5eeed1175a35aac47827fbc4745514451c31076eb4bd0a3b6d73fd5134d564b5e7897c56bb74630d54c94dc1a92840ef1d2d53a3cc5093bf15d2f47ccaa2aca83b6b324c966b154848924faa5a8230bcf19da05c4e3bc3714918ceac0edaed82a068ecefa308c5d0de554a3a0de5424a54a93e09c81d62e2b4fcd12f138723d038b8185ddda24818922e16145ba4213da24df113d6801490a3bbc55093fd503aab823601b768f43d4f3179dfa65e87a4e1eaf41d1cec8c45c1c8f3230035e786018f30f13f2f4dda2e0f3233457a4d05f641e637230b9ea1f93441b30fc4dfd626ef30c5661a1f8c74e7b83a2d0b41ea213f20aa8bd3f4d9ea365cab4b15aff53fa988d51b8184c665aab48c25248da68121b077824fcd15d2b486841b1ea0d8461b07472067e0d908233f5dd9dbb7)
(br 107
(k 7 11 0x1284b465c825a9352a68f541b06d0c1b4d98db836410c8426e5a8dd0f0412ec952920d85eddf4231882fa6350e68e74a303437a36a96a37c13913defcd51e38a1899f83372a1e8417526d9b2a62ce9883a3e64a9889342465b93d4f49531bd99)
(br 137
(k 7 10 0x1429b08c746cc6be91a1b4d1824664a69a2c1d90968554a1609b2ba46a853499598c9d9c150aaa08491d3043f490fc7a0d8cc8e6499a1552108d3a11ad4fdbb292139e9b2b54ebe849234d00646183324611109ef08c2554e4231085a2260a778ba6c68ff35fe2932c11d3058aa175334cd2b71e64d11cdc93342278cc836dbc3c15531)
(br 125
(k 8 15 0x344991126817fde0106f6e99112974764b9367f689ad9d12656e220480918a95bb4d79952b7be21291a13b342346e48d6ce48122da127435a92f5578f32321a2c93f50af43d1aecd6892fc4530ccfcb9491aea92ecd9906c6b0de686b8e16e9dba89522aa88ad550f6dc8bd30936f534266af5533242569441115546e5626388e64fde24d698e23990fc476f521f31e96ebb4551ed696e162a97d094849170dcd54c91a28a1492c5323d12ec87e293529d0917cd74d1d527664db58db8e8bcc2503ec88cd9bd2739)
(k 9 15 0x182370943a7e129a8121989ea4371fdc8687e2e128223a0ba74aa124c8dc1725270747e26821f8cc1a1734c17b75ca841bc1412841b3f1148e64644dd884a4db4d836268ae69437088d6a54435038fc4732128fbcf4a9268f4241b4ef130d49e84842683aa36256a748372298846a1a81f64190e9f95a3523a91a2351e8fc1307d91148e64354c8bac24261a93d09482e4dd8a84fda3513d48c51ad4d195ab136e84511ad4e088226d07f698a4f32618524e231456200a282eb14cd98646c0bd086a4da91424363b658cddb9896a20b4ec421098fb4aad3292dda663420e98acd1ee0c8a6f983a7bccdd112684330d45c628e7be60eab4f78eacd62e8988b73d304e42adf3074f799ba26263ac48bcf0f71466f4395b83b7cc3e6cd2f678e894217b26283cedc5e7ae1cb5cd10ecf19da33d758fbc1c1dc7ab079a7982f573bc1d5b8591cc95a6bae5058ad31058a04dc9cceae97a1bd09323f190fc3da12906c7bc99450469205d24a77797a3de20b674424995085e9226aa088338224dc8540ecc87e9246304c1d1190f4a411b90458293b224b344912e39bbc2509d3a15d28cddeba0da2c2424848363a2e9244d0416898364ed0d89a4e48490d76c33d7c136dafb2128d71c2520e9d089da06048954c45350fc4a823922c417efbe204ec8363c526a5344dd2814e0b4c6edc3509a693d41ce09b78e60e9b3579982cdfe660e2d086eb7074e455d185c9ef412a996e7e0d9a83607490a44e0717d90d4924cdb8fc131723518d))))))
(br 154
(br 82
(br 78
(k 7 9 0x6f71de199f9c0c4281877ce59b174759b0e4fa665e8be66d96061f7ce5139da216648545106a4049e8228a2e9c88a9941bd0b11a00aea08ba20c2a292225351b10ad10d76d14212e8425d3aa29f6f43920d4cef)
(br 90
(k 7 11 0x463ef1e8d4779b61d6261e61479a55688ad6468fbe644106c2e585805035ac4c5da660e84c3b48c11af66485a1174826442eec06998d61a8ed231acfbc49508c6738ef034f220a485d590a5e8342c5e9759f13ed217049ce623bc7eb60c29f787c5837a07362486249104f6c290a1a1ed144779a83cc2aed2e9031b)
(br 42
(k 8 14 0x14299658fbcfa48c2ded1f5427cc6b4d8189b854c80796b22c664998545598214530596058ceee6459b5bd1040d11677ed822a1214566c7dea1228522b56429f47d019328aa99df96923aacc19cce58459db76248e6ac450bcd145d3d1de305046609039b26546d61c8cc5191a287a41bd54cef1907787688a069d47d82aba43b450ae8d54e768419903bcd40523459de622297a9ca11672cefdb1147ad6215048545076b0cf4149e9067683b48eec0b2080b9913b66514824ed491f604514a14c9ece5618923153cb13)
(k 9 16 0x1d6160594e768a66b1de4ed2ac7782c22988d88a463b451896f425a90949211ed833528b3bc31004a602c7d94e7383be72ced07b761b1da248eb0468b3bc4c48fe734f24330046c26099193606b206c270a214f898922518991a28ad2327792892ad31a900c36330bb22620fb519e946277bb9c3afe70c95a75c9002360314ad64ca842c7389911dd93336208d8ed294cb995189ac86cb4646b4912b6166cbb6580291d1991b291db244f882585d1a510a7c431265ad77a24ef6cedd1a281a22904859ee364288c62d618942d6428d88a519dfb6518eb43766c925b9c893ecef0fb3227975224543b64ca8dac992453dc7682a263766bcc7da26d14c4a63306c6246dd60688236531e9229b5498ced11485492847db367a063591419cedcb1e46756bb36403cb02cf376922442c664a14c8b3b4c4738ba252267c8c5448f71d67caf12857a98ad91e62e81a1b104a6622ee08f7092363c66c068729b25284f42c3da250c8ea85311b3155a19174c48eec768177d198e45d5aa08a244c285514628f37b4851901cc8baa1d11450a8a1c9d6d4d946832bdb42fa7a4cad42e91d587ea8a7d286d76ca12e8bcdf4a179bb2d51a5d285f72d249b518fa5da12d45494ad1746a1ae4cc8bba24495b0a7545319de518c5315e8ba465eb67c88923d188fa0f3e3422f54ed29d1dd9527d0f48b224e50dc68bd68f6c7d448923e31a0c6768cc064ed6e1dfa9ca5399cb13c7))))
(br 152
(k 9 12 0xea8d132640eddf6ed0f0740cfc08475899b87a1f7ab4c4791d9da0e818a13d131705c311b8c7311719f223e3bc48878622e4ed1f431653248b1d14913c989323a47562c421d9752a5f4792a4f2620b9e4fa27424eb1427cc3a4175a309b52289428249138d2f4522eab6f88b217df04df45d2ce8846430b88abe256e88fced37d7c4b2cfab91db1a26254b1c4cad0bcc8df44309bacb8f2fe23ad48d120bcec82e2c9183d9da0b818995a878f321286e8a249044c4d1d1798f8e3b4c51cd8dcb03f524f7b12b5e424a2be8350f988622609be892f342107047e279d93046ea96b104f3561888c6f9f711eccf7990a45163a295226288a4763414a28c454e98f733f7c9a25d20af30a2154509a6e260b9b2ba6226b15667b99a5d2c8637c41f2b4c73eac2e9f5143559134ba62268fcba2113db911b)
(br 87
(br 162
(k 8 13 0xd30f30f246371fb6145e8c85a91bbc2e3cc85d306f0e84852295275a32b4eb2e17512de531d70c89dfa107897aadbe27ea5e87d57b5bbf23b66e8789baf27505c537915afdc37111ec2d080ec2e887c57b425f1ad0768fdc3ca38b32177457acd1146a5dad078ab71646ec0d85cbd79a117b4312157145d20d69a39b32114bb5b2356429d4fee85a114ceb2e2a8ba55bda3a944645d4599cb0995d430a44a288ea5d9de43dde364eb3703499dde1b331543c6ea2aab7247519179b)
(br 157
(k 8 13 0xcd2ed57226f88e8c68baa144d79251b84a0f16ca44bc57f3648a24bc49144efd58be46f963d4429d68cdf5dc88ba68cc94f640dcd88a37ab658f526cdf0f1a337e445d175e41f75252443c4ab4cefb4f641de6fbbe7c9325d8ba9b1f911323e48efa5f6491037223e972507783bc67bbcdf789423ca14941f3ca14dca93c92ea989d92945954c2d189a33134ba44915fa9bcb950ef8ba79d13d22c9757e2877d45537cc5cef8b3a26f7de0f8f191db22522a910684ad1e24c82f46d66898a59991658aad911d686eca936553226f70f1a3084a7421f8f2425d97db07c1f1bcc83f420fb97cb13)
(br 147
(k 7 13 0xf16984c232449df3e77786e1fde20487c4eec910dc4c6c510968411ddd19a323b61683b33964290b3d451c2a45127cc991c8172d5132d869a55bda428d43f0dc4a2d2946119086a4dbde4c9af461a2696932a31d752449a6da8dd4ab9a2ec9144cf9dde48a277892289132858691dbad)
(k 9 17 0x6e149906c1b4dc2eef9f242a647a90a9913244ea4d86e7c9429b658f514376248d87df32a1cb133e24cb146b4dc294244b672c99ab4d84a374bbc442ded1485eda5853737982c55fae77c1ad0e1ed99aa32c5d44cdcc290aa5912144903e8e24df1bf5a29512b624df8591db4528d22245fd57984bbce6c25488d899092168c3c5ac1e756668ebb252c890a5dc890a4907c048591bd25187c76df91d523fcc1f37e8cbb910f1d5237e4ca859624a8d23764ef9b09522360f8c29223c485cb079e9af906d7d93208a455a75bb294eb564ba446f7c07cc84b42a54da4779eef9f2249bf4a9b0aa474642af9b362462d1bc92ea1751755a2ed2c8ed932a1264894ca852f3df7790a0f1277c49d6940f12d0ed8c18521734cd759b224f266a85d6ac97179e6e58f5334bbbe637334a2923aec8ea599b10a12249f11747e8485a51d5132e52ab647789bbdaea556a8428cc83f42919ee4491279a337d83429709259a522c8ed90a59365f783ca24cd1849855190a7c40f1fa110abb2376276dda5cbba102f3b68dac45335f783ca2a52ee849997cb13d1))))
(br 147
(br 77
(k 7 12 0xcc6e790b524bd04692fa288d5d65c171181b37fea5f21690d563bc4555dc90a55090dc2e3f122c8ea396cbef072fa7e157f58821bde62086c286b59bd124b2228b745aedd5691cc8994506d042342a48929a0d89246a31a3748cb2350ff5cbd9de118ddacc7ab1e5ba0ce1744dbd7bba3)
(k 9 15 0x997dbde1082137850d06f0a394d06d2e912f685464a52924b4a10374aa38548887326a1a85232551766a3e04b3dc6c236b0954776ab0941ee9eba6cb30d97bcc9da4f75d8daf39f3bbc4ed3f21832252310c4a361186dbbcdc891d6f44644966147f6cc310f2c6b48dd846dda428fcf713b72c89db9707e061b2648c251f5e7bc46ef1067683f3bf6c0fdf93bf6f2c892f1ab059dde4a44a76a08d8f503949234948c251b1798d61ad3370950f1d14118b52423198c9b2a31f03c41e33dc6c7551a46ec1e2d6ab2ec35cf5d327784a1f1b1e21146cd36b216ec3314e5af3078b2f79cf9dde249bbc2e3ac8524ced154cc1aeef1367b8d9b356237641f37129272c7a8cb05aac236b372651285d92850a4a42946444c9190b7a44293bc426d08230bced0945217032350a679644912ab562a8dc92256bc70945a12ba8a25f1c72ad2634c71cc48f289972f49250c29d68c5124c8ed84823d15089a235e614af10df5c4d4b8f1618be5860fa8f11e466bc44d50af31f8b375c7a87e50e181f85508fc7acf71b0b342108a534fbc1f1985a6f0a448bce44fc9ca3723066299ca6f29ced144673bc42968cc554691abb450c28fa090a6e097768dcfc6f6c1f148b4a337154419f6bfc2496ced28578942913f1e4374887f6c8eec292769983c5b66e1b91b58ea89145e43e229244d1f9328a497ee164dc93be4f685a2a864cdbbc79370dcf68f512475971f684858d114ab122c9241f4199110cc833bc4d09b1a7d45249054c7d4686e5389d7cb13))
(br 157
(k 8 13 0x2151a3e8a2cf3f319144fa210d507649bc903eba7d399106aba46a895a09c6a09368d39b92d52235906162448888aa72669083e5d41993fc8d4344943da6f0a128e41e26b234a488fa4235970366e3303a47c941b5d07d6a7511614d40d8b5c11f85219b0f2ba3d10d083ebb07da3b626ad5e4ea019ac1e3760f133f476e168c1f198411f9107c421a0f533e6c098fdd83e2dcb3d9959042b2094d95aacc2cd8c5ad5c95ab575165f65c6daac1bd5dcbc87a4185a3104c1518d01a3f972166c2cc2b3696245d0b3a20c888aa421e3c96479217de1cbe8fa4db2d767a1951991d)
(br 107
(k 9 15 0x69934bb4dc29aed3a12445e7427c4a50cc4ad38513576ab232d45d234883df4e87442eb5e6791750a3e1ea649948a847cf882e4db2d423e428ce899a2eb5e6488f90acb790bb43a64ca440b1f3a14d9f1244a34d2640d6f39b8526d23b20f32ed79b4e84a14be5e8eef9f24b93d5423644b3eac1f0dcd90aa12d6672c9150942366cb1543560586e6c793366543967c4235092299077d08d946d924535435642cd90a66cc96ad9a1cbd11ea509ac99136846ca14cdd9324cad6872c2350885a1bb215ac851b10a239950e59f108c850f2911eb4236276cc847222f311d0dd90ad64488d2e6f3a1cbd11317465ecb04cbd1216242e8daee46941ae5cb83e0ccdc8cbb1047b9a493f8906d72e641f305acc1488d923563c94afdc853e61aaf517453a25aa0dd9b23e21690ba24639cba10326e048f8cc1f9da0847c5d1bdca50a1777cdef12850a216645a9ed0dd8d9914c8dd5da1ab16a6fa10bce16672c1340cdc1543264cc850a8dcde389ad9176c45ccf90948646d34497e89629fbd9fa3234a2141b9d33e43d2ec89a27544918ba721b882291bd3a10fa463aae87d9d642359713ac7c661b83f3b40c7e20d5d83b3b44cd11ca24791d23a311512b52e9d43707e7c86e1f0d859bdb)
(br 162
(k 6 10 0x4b3bccb0851c4c699482a3512eef0943c6c1aaae4449972e577461c99b97324628934a34ca6c7d48bed5e64893699850d2e5322176e44f8b4cdc5d19ab199cb43)
(k 8 13 0x364fde41c95c933624dc88b19926e448d0a4a33255a6e467ceef3f7944b5411fbc8333920da6d5723bc49b334833262997339242a96e47a9461ad4423b11f7a0cc85322265189bbf28f56d58a119a77c4377d33cbcdb3be6bb3d136a12afe94850a76536d7cd08c9b8b2210b134a128529a569195ac53f914d98a75972147ec9df3dd9b47624d839a5d3668463e908de4489a3b9db2ec1b1bc2932d72319b229a0a492461b072ba3e27ac690a925183f0a239934c0fa3890dc5323bbe7c946429471aa246dc92e11d1c48a38507d36476c46a8a24cd1e86e2d859908cad8507c85254d91de24b9121b87e6441912ee8e148544a453451276d193b6ec8c2e89285cd994be5898992154b3d46cb548a5f6c912fa87e149b362448c9b565aa9428e6cce58f5d1))))))))
(br 170
(br 144
(k 9 16 0xc6e53cc2ae4cf12772cb31522609938dc460988ca7b8eed3cca9cbde66083dc3e467762ed672cb59e39e0c65455d1277b1e7992b3c47982626d998eb35ee1e6cf4f3325821e6126573e788b522ced1983a22d4ef367e596a4297c57b98ffbca35226b3ecf6e349decb2e55254ea9733ccc935cf12a4dfc96ae5af73052ac71e660972c5114a75255c9304aa304777188a3bf576cbb4ab6c99b3cf7506fb66d88f458e4f13476eccdb658a31a8e275fb99665a2c69c8c7de65990a4ed69e63571cb3960f8bef1d7f988aa3b7fbc2e94cc44d591345d3145c511ba2cb08b3dc26946144c79189488a7fb666b1576179cf717bee30fdcbde753626f92a2e2c998592283a67b8c4d2a8633c4778f831c55491a3ad4af7dde1f306e47091d4aa3b523a92ba262247449ce6eb2155963e3745db27783495279954c47791c1723853bbc8c108ef0348cdc1d45dbbd7c8aa8e678e4a8ba62a74c445153e62ea36841de370323b40e1f9da228ba0ea2e387c0f3bc212eb5ec8459da4ccefcb27ab)
(br 152
(k 9 17 0x1f4cb1f872bb3a24c6957220b8ea7d6b356c4f25eb1d76649d3c95396469e77ca946ea963823f5aa9f4493514855bba116abab159992a4b146a492a8d3f22d3a458df3a7255aab4cb18d5d1145d289c88a8e50a547dd955997de7cc1f0246c8d132d53c48d27aaec590c5d46898bad51b1548613004aa37be45c4caf62cbd2f19e23a97aa15ddf2062c7041eaba5d873b231991d49bab3dc996c85535af72ef79de93a433347c3637ab1ac72458e7c3df2341f271742e8fcc8188d17556644c8b43cb115520d9d4c41bc6899fa08cb6caf4b21f9d775722cac4fafdc755ea08c17d305b2ea2adead4f9cc8132186c5c7d03072fa7e305d4d6745500d62922e98932720e665e4df0e463327ccde660ba932d55d41952a56a65b7ee5624aa770634746ccc942315d264ea91074271a7e26779af41b1f24e8feaf7f44c16f97b22548fcba4f7498dbf)
(br 158
(k 6 10 0x1abb659314c485469b6bd5ddaca88d1ea0f5139d17b89a5f189db3a9bc9ee6b8d2257a6dc69b6a6277a78c6a4bf136f06a45d24b7a922a9db354ba53c7ab)
(br 160
(k 8 12 0x1bc8562d886a951892a0e7bb6f31cb3620e576f68460ef118a39bd5d05dbcd31cd8ce9a23c966f46291c9539bb5ed098e65a2c34c5bd3f122ce6e4d9628b3424a9f83a5923956f459d5b53f7d8cc81d3bec1d2bbde25f35db656a4e0fb7c6cae8b81f1cae8589237162645c1d0b3748d8cca78f56298c43160b2e253a952d4bdd565d58a23107c4e822ae08fa894904d4dbc0fed9acfc5820fe584118c2b0654859db11f5925de42b2cde27e0d98ef30fc41cb31cc434553a9f5f88e4cbbd99a9)
(k 9 16 0xc1082dd1e62ee7b79ff3235bc57b83ccbde78b5485b92d4ab3a60b656a2e956f68489179b6634de65e3335246b242aa16e42f7cbb599c7153be468d087cea4b531c7cfef18b421fbf8b2ea5f9ef3255522cfef2e495a97e60bb748720f161f8bf3de33d4594a9fdc79a9306762c95285539653271f8a7543bc5789bcc7cc6fcb22d789529975d50fe7bce6406e67798ba759ea2a8e578ce83f4714d32721d4c556849ea5e275215bea6f42f72cde27e4f5539d1bc4a7336b9e6d8742f15eacb1fa39fbd8e723790a4d65924db3fde64289253276daf1a969d8dd8aa892a73455b5225b2cf66ae634c5079b789789185d2bd49d638f30d4aa2e62156ecbdac9c766d09a2dda0e8b9a264e38f3d9991788ab424a91a4658af1316848b4d49134cd4697afbcf98b2825e8e9aea83a6d83f1645377988bc5423f1d9ddb3dc9de5e858cc311b0c48cc54aa343bbb42707df1f7884e8b63ee322c8b4ede93a8dd109d7af1d7c8e71e608c1c5dc58f98e8d5d20eeed5ea6c9424e98aa8bd8b13963b65e817b8f1ce48b01c2f148b13c687df323a2eba54874890ab53abb607574c9229a353326498ac9a9d5de27e50ae41d2ef4894231399913b12753c96bfbc79449c972bd8d7e26699bb66291744039c8751b7a508ea0f8e3ccc50f45cc55e93874bd45234f353aaa66c8ba91bd03bbb4bd1aa647cd11a2b36a0f8deec1dbddca27ade8e9de21251c991ddde4c88e921d229423923ac85d2a8bb778dcc71c1b5e8d9179e25eb647989d177643cd3dc5c7397bbde2f7c1ad4953bbca946ed8a1bd285648d4cd4ef1142b25ade8b220a986e6a58a4d4939122e9548b321f18dc7cbab)))))
(br 158
(br 152
(k 7 12 0x12a6daac8c91254f99887a9aa91d9092fc4db55b26b451d5009c6cf15e2db0dc6357827e1f978982608fb583e3fdb06fbcdbc48d6b2c47fb636065594ba27912a498dc13f7a34bba55ec8ef91a4890c9523ab11a959e246d58bdf6e7683bc1e2f39d2c6451a362e2ea343aef3bb276cf1a3)
(br 72
(k 8 17 0x4ea8ea4a3d536d2e9d4ae196a95cf28ca3168dd448549134fde48ede8988df618ab76360f51f324578edca892371e89352270c2974de3bea30185c74310f62ac91295246ecd62c9bc41e5554c4e581f1512cc2a543f8933d8b23b68b4a549974620ce8b228878b35255358b2658f54b8a3bfb74a2a83d8abb7a0fe742395255121fa543ff793c5b66d86cfc2e63a98fc5247d026272c89c1a90919eec7db3590a919e38b6202e62269982e173c4452c8a7537637e44df95db6f09163b2eb4d1a510674c7a3450789bc43d58f3c42494695922092779892535e3966585c7e24953dba90c1db49958d)
(br 162
(k 8 13 0x162a326d7a44d5ac4490df2c49032f88ba8e3424a8e3476a4392e9d4fdf1abd10473621f58a4485c8eacabbd3063449b1091138a7d1248c6a3b2a094933bc8524859466b4d99738c0c3bc031b1231a12de91291ab096c48c56aac79b7c8dcb4303b48c85568d82a850b36ca9cb0337451739254a8ef41acaa8eac97b1591475262c499aad912a4ad79449bcab54bae49466f05d96ea55aede8ad9114e5cad95b131)
(br 172
(k 8 14 0x3654a3ccb9828d0fb1b5a568df12288d4be2921ba9c684d48924297444551c918df46a4e29226a1f8f24624be8f252ac527146a3a7ef2a84446559a9f442d8e284ca89d63e1b885370f83675918873bc1f01a778e90dc1f1ac2922462147c1f1b8193ac8df483e9de0f8dc7e060ef6e90f51b2a52e47fcc910ba369a0f8de147e5483f6258a26948e7b803376faf19c6249be461b12e46862c5747e76a2972352166ca95897af32e116a54b122a6c42ea2b4694ad3654dbf7b224d9bec1215837d444ad23174d45ec2b04c1dfc5953114b2252c2836923aa94d4850a41c66371750a3e698b8e929439951765c1b01ce701b1fa5216a77892fa60fcdce306acb1f25489a5df4bee559)
(br 192
(k 8 14 0xab2f1234bd4d859373bc1e69de3e41f27794a370bcb1d62a5ac5902ea72ccc1e648aa778b3c75226f4b234766577ca90387c951f6059b889452c8923f95df5ea1092433077cf1a307981d748968964a31fca8aa5dbddf5f6518b39e3f9bf75f346ef8b224d4e5af7ab5d651aa45dbd3155248a358aba2caa4d431229f92a8d54a4d5875548bab268ca8ba8b562e9bef48d2368d721c9beac8da9c914f3e788f26f137ac9bc52e622750c891f451257a68e486b566f34593bcea72c249f9bd45c3f373b41e61f0922f3b4a546b58b20f85e7793a3cc45548623f3b49d296a4cf2cc5245f42f0fa289b592937d58e9)
(br 182
(k 8 12 0x1562ae448931d10bd41fcba51749356b2379e59979265c69975665e1d485d2477ead772a0fdac9d4be587e5a8f39b3653c6aef42e926949bab165237a2ac74430f84d48dfab468bc6ee545e6469248c365d91396860d9ab915d428fa28894883cc0fdf95ab0fca77a256ed36cba5319da091ab9f2489ac7c859ab5ea0cc47566b1672d7bef8ea48d5b0c9b16553561e6c35ea1e6ad822272c7d952cb9ee65e9af71f0b3969b0f908b979ec35e61772c3ce5f72956288fc4c744ab3eca86b792ae44a37a14dfbd7ac9cb2ed97bcc8d6f2f16181fcb60d5d48e9)
(k 8 14 0x1538658a347983cf4c3c48925d465298e894631bd2958646a957987b48d114efde64ef1e352296f9947fbc9dd307d626fa959cb153964891b463cc51e592a8d23dfab0c43a22a546217af6fa889526a0dd14855e98bf102c86b3360e4799523c46cef87b845a346af98f3ab274518e6f9803fbd64a51d7f78e4c42eb232750c891f4509fb92b15e62f36cb7aef32357894a44a48f1a9cb114365e88a7e7a4906cc66ca31145935de879a34afef1d0c48a952546255debf703f2295fde7265a56349e2ab07f2ea42907a067e0e8c4cca955956bd548c81d3f432a4c48c468f3278ef33642935ab1f5d64a879a31a263221fcafef14aba7248c693c41fcba90f1b3be03a2e1faba30f117490abc6788ef0cc7a248d87e6e7cced)))))))
(br 166
(br 152
(k 8 16 0x4e9e43991244d49e60d91d7bb2174d63e559784cc52a8d90cc45d48aec8e644a8da644d2f1335646924cb65564cb58d991dbad1ac5e7162f34597ad648edef811c8ae924b135d6ef90302732ab3585ca27761762cd64addb448d55c892a2ad59ac5dbb6ddcef93adb2e4ebbe48bf10bc266b2346c5528ddcc976dbad5e610654bbad147541cfc2ff7f7131f524bbd9104f36a3c8435d998b2d6345f2df4fd6f909c3ebcc41068a27e58965744c5d2c918f2873b964c87ed95e61f899d95e63dc6ccc933a33d41f07d3b47c93b67a8f51323e3a83c3a4fb47179aa898d19ea4aced23bb04e79032643d793a83f1a264c88eb2479637b45bdc5f3bcc913ca748391f9d6bdcbe245276c6af3dba3)
(br 160
(k 8 12 0x790df836a55d6824df339238ba53fde24e2d8ca95ab52ed6bbccb95aab40e9b5de6198f90311624868e88bfdede21e56aa8bd8bc55d379af4b507ef1364495365fef2390b8a4e1b23f160393977bc4bdc739990bcc94521f9a6bcc0e3669932723e449f4bc9507da7166b37acfd255a2bcd7b8b2950fc62d548e5ee2899a665aeda63e0fc7483982d35e7bc445a140e066ce58315caa64f4a059755602c7c2f13ef52f77f2c1329dd83ccde39607c72c7dbd670cfd314cb2707394d7d87ebc57293cc9e6475ee0593963162cef15e62c9965e7bc4bd27339d)
(br 144
(k 9 14 0x174ab57921beaf143f6c9bcdb53c10f24edbbb124f224b5aeed43595abb5e64e1ea58af71773255977325da4e4a46544937bb258ab532eae24c5911f48ba75428f8fa58abcc23c2989239b63b68a26554c14d09d4a923c9558a65aed8ac1992452ade48ab582c5a512512792ed8988aa4897724d9ad02733760f526e291b6a09d445ee20938fd463b70a11ae8924d89b145d117d855de7966b1758cc75345e4993a988ea8b960d5a2aa2aa372c339b9e21187dad7b92a916893268a88c5993122e581f9dad63d41887434b1b5245bcb148a2962c14883af2bec8d045e52a3ca44c455455efb64d8079b62ae992ea1ebc88a3c8c4265cabe48d4efdea075127bd156034ef1f0a4859da0e91f779996abd2313b4ddab1de9de47377a769993b462dde463d4192769993b48c492f66c7789db7a2f9cedcb095ac0ca5115ac4cde933a3962f3094e48f764a91d8b573bc9cbd1c9769237bcbb24514a5d13f7b46d4fa8b5cb29747649129db2ec6f4ca38663d7ef2251c746b65963b78a26b237b97846119f3157fa89bbd47b8d5dd2574489c51ea156b462ef8aa8a53dee3ca778f1db30499bd9b05224eef232c57a4e0ed2f6b264aa23b74ddfde392a8f72f55a3f4279bbbc7)
(br 156
(k 8 13 0x1652a1182c59558f9360fbc41b2647c1f1550c1e2c99c70e76c9925492c1db1f8b0533bc436c7c37bc43c990b3338edb4703716c79b9d64c97f92abc4a56e8bfc39ee62c5ccc92b5b8e1d654c1a5dbdf276b7789eadea3f45e6bd46c2337783246bac95458388ba55e7bc45522b445dbd172aafdf1625664951683ef1131bc644471d778caed9f972951e674de7320774404c79b1e41313a8878997909df4e54ca556a743f2943f3b4853e8ab3204d76767dc593c41cacd2ab4859b3445d599dde26f12f51c4cacd297b361f117ce8a2c5dbd9d27cb)
(k 9 16 0x2e8fc9e2825a93c716c45510b46e468ef11e562d139225a2aa3caf989a3f131ad27042c9247939c15e9f105ef262edef9bc4251cdcb0485b1d9a531499b90aa837a106341f8a574e420aefefb19d04917892a72b620f1278da90b73338e6f12e8ea4e366f49916405b20fe55270694492173499411293a8525705a6bdcd91f981c99bd031757aa62ce5938ea42d28bac1d1db36429332657a94f1ee4c168891bdde228a476c5148938bd4ea4ca9e3d6862210f90c5e4fd37386c87bd443073f22d224f12f3c100f4d7b8211e62e819b2bd532272c9cbd29b059622d686252d9254ff6ec66c451a924c7239891a4663ff51746a11a4a68ba5cc691c7a800ae84a6b311f1bc4c46c5907cc4ccd16383eb2473acb96888ac745aa9a29545c688a594707c97884648eeae459d11ea60c58b953cf1c492548c1f23d76f719328d07ce459479d617bca9bdf1cdd68972ba3d49dedf23e421245776c73ef92a4507d341ee4d12b8e8b075e26381cde23a4c71ee0e6576f64377e3cca741d62bc98ec58931531725ab277dab2a649226245d108cb55d64a83ef10f2cd95db0f21edde4eb070f3bbc5d07431927dcfc4df2eb277c9bc76c6e2cfc3cce9628a266d5b20c58aba359d59cbab)))))
(br 162
(br 160
(k 7 12 0x3a8a647217f7d88bb663e8725915526544aa4c4d58ab5889a1ffbcbd05cc554ad248d51c19ae9629235299c827852c8a663a7422486a492b68442edaae257a92a2e2c4fa759506c4dab8953a92cc0eae94ec65c0f04d548e2f32f9dd9c956bb5e21a8741e64aa9a3530a458ab57b24f32e8e6f42a8b88917ab17ab7c1de2e361305cccfdebb533199)
(br 148
(br 104
(k 7 11 0xf21e148c41c0f7dde0e859b8311da174e4893ca492a633b4753e8ef104921cae50b2703c5ea0c5e77b93a5788ef2f1245d3109ca12524512623dc894a98aa907db1b09c25951e4fa3aa90157995568029b5d3117)
(k 9 17 0x1ac4d60d480e23550bb6224df18d4d8420f1b86a9da1887a9b83c6c5d6662a9148e7591695164d595a1dda11b7780f161bb1564c54c88f5a620d91a992345254bc45d31654b3422eb06f4509f72252a0aa2965f892b22bdd910c3a0fbb4ad2a87cf14ad5f24aa64a162ae9bc4aac5bd67e59c7fd44aa483245992558aba7c4990657634c103a55add9629a8e7264a11f4071499458c48aaa24a6635748f312a924a8c6645f29b5d2f536a12f4c4a14c8f5136b841c95239e62c47ea7dd5492f8e08ea553ecc932b35d5e211936525e8fc4c556789321746f143ea49ba1e93912c539993151a5f35f29b5d5e20e92a8d4917ca6d743137714270e97766643c9d7648b4de2e0cf318a5e22abd276919328b319e2bfc0b468161b5e22aa85a2c523704d199316b57c839118c6655a1e3f1689235a629b35abe4490caf1471e64aa6c2493a2cb342266545f1554dd69884927235ea2e50a44991f3246b4cdb32651bbb7c49946ba851ad22d743923a495b33761551a92239543b5b1210b34752acc91a7ef99350ab2a4ac6a4831550e82e728d5dd9df1f44954c68753c98abafd4c5fde3e977366499890999ca5d24e2249c5c750097912162c974cc99189128a8737966e30e8ba4e0348e06878b8ba990c55a1a0c84231dde8a4e2a91432068d43cbe778622a8740d68988b88a9927074426e0689a559de9ca5e3bc5d46952c545254c55d312b51a22a657464ad1e654c12694634dc95251332a10a2932621d552309c551889c1d9deddaddebacd11498a373e6912558bfbd7c8aa954733a3))
(br 151
(k 8 17 0x268e406411e8db8d69a88c53d14635247d698394dc5533143d296cae8d31de0f3c50945213a884e2d498dad3148d493f7ae8add37ef137154e442e8f33f79757a86259171358aa72a1e413512c9e8f2512c8e892512d0e432ba214bb96d90e4c516649927893c779923b6bd4992f4ba722efef1774c7983ccc59e60f39e2a72e629a28d5ee23b147983e38bbcc370f8cf30dc788b2291b9147998a099bef36b3f79f891a3c41cb15126254af3de7962c8bcd1453311648b3a47508c75314537b8bc2ea73bc271d4a40b98a98623f16293912468b3b76e8c27daf5658cd1c473917fb2ff7885cba9019a3aa57aef31f25692aa95ea7ef53db2643f4fdea154e5872a6bc6ecde61b35823de74656a64ad218d9323f5462e46974791ba7691a99131e48c87bccc554af1cbb3)
(br 157
(k 8 11 0x2d484cb35285749e69e3324c944ba28dc8aa2ae2d09336b164f12e9788ea4cae95a5ddb03c6657896bbcf2c7556942ba2e4283a2775539b26c19d0ef9527950e58311b530ab3265a7994e8499a95e248eddd837304cc7897c5bd72cd60f12f8b640c673cc17cc9acc51c806339b115ae7993ec9b11ced1d4ceec46d4a641d79cbde64895a1b94ea41ea8952638a5575078c68c56f24434a6455ddb0743355078af91425e1e62a38de9d69dbb646b58f3a3)
(k 9 17 0xc121a90a4b2b556cd9537650d99762f76587ccfc76ea583465da2c51ddfef2ef54c526d3c5975a42da9be6ee5d999adda9153b218a2d67977c4cb6f98b4662d9936d965d4ad7f784f3bb855092aa9d91e4a9518182ea39f797abbccbe6a90f8878b766c9b2d567965ac2b66f895259878c59673c427189ba59a960ad66ff78a9852d72db3aabdc1545cfeb3c439cba937d8a10676cf1314be2c55dcbb30bb3662b56cc1da0ed0fb9da2a8d8fd2855233cb3177c138da9dd81b9e69e207ddd8aa319b0fdeec959b1fa2e216ef7cc50fcd76144f19bcdcb0c48aa772bc4238a25d31ad215436a1561543725aab65c6ce0d18f3992b4df54ddacc4aa176cde7774616a3c41e3360f142cf110b72b35acf35ee5987a87e3770a336ee847d54ab767799423cc01d987890a551fbef94eed78cc95ab510a99a95cad66cb9608d62cedd4d18d106e877992aa15e24aeddd8366bb375c91b3b69117664914ca8943922897704c936d8b4266ccdc9976a508b9145435bb6de6bd4a12f12842ab5274a8b9fbdbccc1db2f12e56a5f3db21578939728545cb9b114a20bb79b2c7ea37dba932c6f1bed879e0d195a379e583aa94aaf1be206cd61517518bdcb954af1cb5e62f1c5b38d)))))
(br 174
(br 152
(k 9 16 0x7cd16cb9da032e4dd991b2640bcedbb2551a363e45eb543f8b345aa68c6b598b3c4d15e97b1a68d2e5ced1a617a7caf38b14b4251ad6672c992875448e2deb58197c5aa68c5942d63e4be65f1c5267540efd30e93aaa48e2de92279a51bde66980daa52ec9b2267644cec81de8d9992f887cba9a31baad660a3415755f11a333b24e9bc9775304b5d999039e21fb9ef3cb449d0d5d6f41311c69474a2f31fe1e7f78b37c49dbd28cf34a07963c9a6c18d2f45db96b34cbe31b3dc6d7b895551d7f78aafdf960f8aae8b64514f11757c4f98365e27898e8e283a6ca445c31132445dbb2303d6768eb182c509523765f369c598ad6ba364cb14956f03bd142ba4acc9429575d52e4d15113c674bdc199305a742275331722958d18a79247462c4a9e474952fbb13b3b45d03cba55e25097250ddb1491d9285d4b950b7de8fa792b57c5a3234a66b4449c15c97b231bb61f9746e3c8dd0c550e8d95a5d23054cd6883a0f0f8ef3443a37fcdac5d7517a2e0bb598286469546cc1232441d56e0afb1bc7057b88dc15e37c41d0e47c0e5747c552f1f8e96d8f25d2a8b82e2e8f9bbd323bdac0f2657cc74994aaa8d9b6794c8f29917430e48e1d1e76c551723d9ab02f3a9907252988b9bb47c5f161fa641e3726542dca0f1f6b2576c9907f322e05d672db6305423f996b032945d996d94396262e88299265fb94a6ccc9e6f9aa93a752849eebb33fbc5e7bc499c51bc3)
(br 160
(k 9 17 0x2b582b91e43e60ae8f24a1758292249e8e45e94894eb78f25dab215125aa94413f1b93e28a05862d62a97262d29883c5e0b8f9721fd28183e16076988243a078d2e2bf78dc5956c52a956bdc18ccaae2f778ab1f214cc314295631a11ce50aaf7b932a51bbc6eacff788a1992877b855992946c6497664eb767e50b14994f1b95e2272a2142c18cc8b9563634e955635aad75af734d160d94a2e9d7bdc991ce7efcbdde4c973fbd8a265daac354ca14371ad08e7294b5abdee52aaf2f78ac96a3055b2ade0b9743912512b93136706543e6895917516976c1cb5816661e47caa5eb18df32ae78942b92531573b316059161b17175ac5d2ab148e67bbc1d22f145150aa91c4c1c8593d77292a5d3789816ab1d20e68532d60e8e49e2ab5f64caf733de24aa5cc15cb64d389a5dbbd)
(br 148
(k 9 16 0x1fbd9a3ca26f4392add8f22aa45b3923cde8aa471276c491cef1bb1573424493ceef364c93e2268f994797a228de8466c8f91cd90e6f4d1cb5d6bdcc9124bba22e734f89137a209ba7c491bd0e4ba49d19da1787c748f52ec1ea91c965af7789a2128791f77972c9126248d1f191db452245d44e8899bb668796c9f854bb6691dcca8d92094d5a5cb468d3af23ca887e9d89bd1d224b9db284bb2adc9fbcbb3ca24e421378ddaae4b3654752b49dde23a48fef1932a28cea94e47547284c9953a992c18955d12845c8e92a72f26f11e4a6513923c88a61d89bd31264ba0ce8c89494708cc165bf71833d43e6317ee489b2fde7cced305a26897a7cdfb8f50fafdf6c11c8b2c4260b2e649935de2725da25b25eeef255125cec8f52852bbc4a144edfef591745dc1176f456e4b0439bd8913bd7a8090782c36b8d7f81e2f55e8b8e71e4551b3f28578dd8f218934896eff74f1c13f7956f4fde4f1bdc907f739b7c4ad07d74b256bc93a52d0ab455ddc91543b9a2ea3704893cde8b2255247e3555b9d98b)
(br 144
(k 8 14 0x5cb593262ae676cf10ab3262d28d9999eb76326ecb917bab72c62ccdda29f12ecfde4ae493b694c40e5ad96bb62cca34cba545d12ed961ce4977aa659b23e3774ab227cced07ce7c83ed662a36788f20ecf9cb09f33b72c7f93b4be396064ed156ec1dcb33de66491adee3d44c898f3bbc450791aa33b72c132283bbbc5d46efb0341f9da3d5ac156644c68af9ddf773d418cc87cda33c499dde4688cc568b58f51e63f123765a25c8788a22aaee8b58ea3aa8a6450ae942ea624ca293a4759cb5ef7a4a976ea249138a4ae890a23a8a2889c559a51228b1a5ca8479288f2b38a075e452bcdca46f8972910dde764d11f3bbbddb)
(k 9 14 0xc55c964ea629d43148aede9a2296d572b22e9d5137a295645d2c8bb3b4990b265aef67a8bd9f2135e203aeb7bb63ca645f1b98d176f4176f2354a52deef32f12357a60ae425bd2f8c6af703f5bbccde29b79817136f31fb3b47f8f299266f4bd4cef33f7afab04c5bd5e24cb78191a62a257b4a5f1448a31abd37d6edc5e5831d13467450e8a55aaea1a6f3bcc130d8bd676cf517ab2d789142d3f78d8eafcdbc4853e2b22ab146c9f59ea27caa98b16bc6543e62f1e47f5a1fe2ae449168927e75952292ac559dba52b5aadde1313c59263a2689f134564d56cc594262b44c4cb50acb79420890514b92844dbbdbc6544ac298ad1a107c67cb78e5ac9a2c506d3b4b93f853458bfd4ad5f1d98b9ea314f88fc4556289ca8fe651a18b5e3324ed0990b165292a5f65a94bb2be459ddf3e4c9295433b45933276874aa36264ed8bde631674be6917efa10b2260eced1672e94994a872fdf420b874c553a55fa4f950a2d7ccf51f8a84594e88f42266ea799433d62d78829ad4faba3eb7d095a2f1f3a5dbbdbb)))))
(br 138
(k 9 15 0xde6d64d9ae768673bc5d2a4a9d57529459c15ea0d8be35aebbe4b13a8f315a6e11a2ad5aa115a2b51ea5a9f32d76694371d516c4593c974d15a9177a88bbcef68f6c8b54972b22ccf50bb72ad166d479972bc4a95f1006dba9d5144b23128d5a8b92ea4596459305e4758bccf27ef2f39f63fc7d07c62ba458c5e676952c111c6eb2062658a2edcac9328b3d41f609655260ab5f410acbaed9927910cbaa908d646382b95e34a5aa788314ebcd297cdfbd74890dd64d13122ba8ba1e62e9d67a8f289dbdea16664995f15d132ba3cc250a34a99371777acf53076f7893c462bc9f694377527426babc6f72c5ee5d17c72c7f59eabcdbce789b22c9772f78862ae9f8f25dcb5e24f1167788b2bc41fcf104c594ed032f9b6f2f78836cb314fd78aede85e146d568af72f19db3c41fced0bc0cc95f19ea11af1cb2d48a28eaed932351327ebc4d50eed8dba97a4edde62f72295abcf6c1f11b0181d5d3f5e3636632d826a3f2e83f1ad4ea95260b2cd47e116f9822b94892a78923b2bb7a14c7f3ec2c929740c451b32c1b532b57a979cf51a35bbcc18ef11e62d7889de1bdda3c9740cc13fdba514c363c9bbd740cb34597ab3d5de63587e5d8b247778f322cbabc49106d227e491e5776ec74c372946e174748f8bc0c992e80c992e8babcd7a899826a8bdf053dcc15eb3af6c3f4584a2f71f9d62662cba314fe748988aa60d6a4a92cce933cb0a9de6262e924531359ae51743f1762f77806264c8fecd79826660ff05665aac57aed8d84a5e637178bd1eae8f88a3d178cd758451fdde2672c8953130bc3)
(k 8 13 0xc15e97a1e6176f40f4c59266f42647e779321cced0b2640e2f2c5ea189537aa63549bc11e65ea44a9ed9324cd4e5d59bcdb6689b61dbd246a54c4edc92646fbcc0b9eb97764a8f980e1b412872c4cc59be46c230f8df2c0ecc2f38b2a466286142f2c65c4a992a3cc3f10b372af314f6c0b335eb865eae4d52c574bd53d31524e1766542698f8b06948d44b16a62f2c1b09b6cde2db26776cf7152bd270757a26db2650b162e099154c456f1164a1a92702e2f2eec249046c1b11893bb41b24838b9be40cdb01e5d989ef0a2ea162d760189f2c4aa749dbc40bc2c585e1af1)))))))))
(br 142
(br 166
(br 162
(k 9 15 0x15426e0a09b65ae4a48238f324b246a088332562778499de0e5e429648d26a085f325606136352f3650e64f215ac878924f355a6cbc79253593ae83d2f218212d9e85e29e6a43992b4d1b11627b32626980e0614e6c99fded3274116c412b2650d65d49b2a8864175468b2792089a417509a831abb407281a8d3c824e66305736a64ae744a65ce1825b1366e5f46edabc8f268daae5d43e8865532e09b2235db918782931a2a9562a249549e63d48c7961972ab7a5893cb5591e49d6c9bd90a6bb475ff2d96193b4661b553199392156a2ad7a5e6cad421bd3917aba50e6418927140f1dbfde56e98fad9369cd88ba1189e3cb145a6c7e28fdb2daf50fc4e45ea64e6f99338a2eb2e9551e61b6721e3e9b46c1b4593a9dc839232bccc458f3431d5624eb28a129ac992c49c6c5ced919b666138e43adcc7af51727242e2b4c5d20b4f0e4d6462c63c6c4f11ce663cc4c918d6392719d1972356c614ad754c959620f214d175275351)
(br 170
(k 9 17 0x9190b6723a0096c9252064e8983913b4e63c9da9de3cf7587a459c818721d4ba676ed92b563ab59f918395565f104ced0bd791d0481962263a89a07bbc9d26842417510544a361a2c8b5e65ad79ceeb2b2769bac2c2eb779fb4e775959b6ab377959fa1819209e40c264f16da780c84e78b6e8c27cf10317b3257bac5890cad3cd56dbdde661f89ca5d2a36b2da2c8c1f64cb0daccc55a798184c512c92a92464eb305accc8d1b0fd0ebc5c96c0c25131d5bbc9d42a29b6528b2c6648c231b279998261b5336d3c50d79814aeb2d8184c6b072932296b5d64f12d9ad16bcc8c3627682e78813996b28f6cccdb2789f8ba3cd0c5889979a9af904cdb4f1276d199a7aef03c68c792d8f502c560ef5d2034acb63ec3b6788826b8b2acd628d82724ee28ea56625ac29161d504b212a895de892b64ef01856161e8c4563bc0ef3f478d65b058f327a95ce50ad3d4d9ab2d8fb1573c4b63b46b8b5d6be41f666a747e3b3726d946722995d893d5b766bcc9e60749c816bac394d61de0660d198a751ca9a79822c47b83e2bb3d6ac9de1b305a2573cc3e9cc58f29e6b75e4e648a35aac9f47deaa2d50d942b3052634e405a78725923275a18794d1c83a925ed411389a14a08195ae85b3920872464f16da193c4720eced1049c41268195ba932d16195e3660b66798aa4cac499b92b9e207bcc9629e3aa7e23cac68eacc1248419d790e6c56c148196b3ac9e3563aad99a37b67e0f30963d461322d32464c93455cca2d864e1a934eb3b4acc311a52996195875d161ad9f93a99275630a7d1b5107)
(br 178
(br 66
(k 8 12 0x3242ae081bc1491653c49bd9254b3828b9939072a6c9e31e5f97b47286a1e272b1b31624ae6649e24f1d9d11e64585e4f9de1c904294926958185797818d1dd65756ba4a8fa3eb687d5d3120d885fe09c93a83725f1688b9c19e65f873631658d5bc8578dcf3305577c47960e89f524668fb0f52e6788b69e23a49e23dcb35e7327e279acc9e2cdb9306ae648f60967324f10dd10fc4e522f57d7513caf4f122e7a9581e24294a6516573b44ecc8b7a21283c58257163cc68cf52fd63165891b5f3cc6c2e958f22b0ef3fab51)
(k 9 15 0x1446c25249623dcd612819f849559ac0c1da451b2f07986c0666459abb219898a64a1fa4958558d9f8363cc9b532ac3e30a5eaaf053a0f58b699583b43bc1fa065327a95879d7af92649e6a64e727aa2e768823604d740cac0ed3598b3cd16362798d9584a0e8ed264da561ce067e304060da64ae79a6cb99e266bcc6aa146c1ee1da065ca9956531ad7a83ec788d19eaabb32b26d3c4cf7a9565ea4ed073998f329a78ba2310e758ab2326c4c667e6089ea7ef23ca089e6bd47d3f4903124ba8b1e6278999362624816ba3cc1eed35307e87b879d7af934cb32307e998996b2962cb35b3f13cc663f48b2d9f819a2c127adcafc7d4c8fd2788f71e658a79b4d4d7985d23cc6b030bc26a69ebbc8b4f10769368b133f16cd3b1629a38260dc8f33054c7e25ecc93236533162cac4edc849031acfc57622996ef49db3dea1c8360d8f70e93f304921ce3cc791e53bd2482065896d4cd14f322e778ccaebc8b174b047993cc9e26b1fa31664798188bb1266ad4d3c304c19e63662a79ad9ad167e4f34d9328b1e60d994d624ad9f8191669a79d8a99724f11fa60b167990a0d4cd995af327))
(br 82
(br 186
(k 8 13 0xb93922f15a658904b13c84a791c8ed5b13247165c83bf05ac3c978a28b9d35807c13907465c51974cd539b11b3f274d68b34c19c13e61f3232b4ad62d8c28b25d174ea3f4d31e6459acff643c86e798eb375e4c89256cc9fad818b2452488a58a488ab69e23b44ce88fba326592c10b73a3ae0dc8511d62983366ce98e6c54c6b2346d164ea98a2c31d664511b2c62cb1537e21a2a33a08966c4516bfd606b3a75511e94c34a551a2c313ae08f275af392b566b1d32b)
(k 9 17 0x6b0995ed308e76b4d32e9a692fc479076c6147942a2c1f33b323c87786c9daaf2327889e095e0ed1e4d68b0fb0ed5d669d79365586c7b839f9664ca6cc1b99e2de23f40c9d1c85d273b6288071f61da726f12bc0c1ee4739eacab9de0f51d446608f79ea60b78cf10b07aa7a8a20584d72efd6ef6b264bec790f51eede2b7460ef0941c366f116abac7ab580e1eb1620ac4233917581c2d164f56b9e31e1f32c57ba2b9255822fbd1306e47d6e8d6bd60e88d7737cc8f2e7767a9c98260a662c3e2b56b3076c852d6656f1468e09b3b65bde26c93c6c583a62bdd47e3aa640e6c798093107a8e726d1626276c546b65aef5104b1311d56d3c1e75ea6558d6ab1ea6996c798b0bb3bdac7983ccc15345cf537887332b59e26e15a96a9e2d3dee6cb4c7e93d55767bd451104936a1d4726b9e24f1358f50f3991462d758160c74544b51f8cc86d16824ca48383cd161eb5e563aa64254ea88032f4928d6465214d68a3ea893bcb660b5ba8d67d27996dd465511d0b6ea35a887fef0936ac1118c4fe27e23f19e68baf1f89ad17b25aae56c6cac774b560ca98258d7b64b7a2578f107a86cb68b55dcdf30927eaf25764c15bfde5787e2992766c5724ae0cf5392ac5ca5b5f21d76cb6ab07de21488a320fd5e1fe0dc9c95e825c85db964b04e524d1364cd9db9518d0a2368b2988d5135feb2c4a6fc475166d4b98b0c54c8d1b39144d61a565c95e8bb12c4d936e09ccdaf5))
(k 9 14 0x9e6218d88cdde4ef330d88c9de22b0ccc866d918e71e6215144d249628a4eb4d82724635a7999c78b12769193227162484a664c91b59394268b2f504eccd39e7b60977791a1de26b67e17505325793524263ca64794c9c932796b1ad17b6248e56cfc4cad8d8454aa48b73224ac919329e6db1366ccc0c25125322c45a3dd6c0c26076b5978512ca65ac555b4f117aed918729e267460186d98d88b73222a49782c2d9692a2ece988a44c9b430828a392e472a236a6218860eb2982c94d35592823ca6c5e68a1a4887323e9b6c4fc491f89582320c695536bbc9b0f0fc5e069581ae91e4eea92a5a825e7047e26d9946d41c113cf0526348b1587787e2c918fa86bbc9b0f2e4924f1788c092b035d03a6ea7966d4c16cd8a8e64e40197932461c904acdb55a1936b10756cfdd425279a793bcb6558791872290681b3b4c30f2b264ab118ae74a555a683b6236a24c93215852065a208568642ea13486566d90d77846209581ae8062c8128b4c818833b4ac7500d748c9da864c8d9c8fbc4a58a646c792c704c11fbd88dcf312472993059b7260d8ad93a995cac41fa9e65658adcf1344fa62ef12c6cc9d7bbcc19e6219836237b65cafd33167e0799183951627aa78e8a64411ce190b173b4ac59a7898218c2cf32762cacd12e70d32b67e1c91a7e56a951a854c958da8af307)))))
(br 176
(br 139
(k 9 16 0x5e6373168c62daeb96b6e1448b5262da8c943b71056e2dc4d44c75ba2d8c285e66d8962c531c55cd4edc8a8cdb1276e41d78952b707eafa8a5db14e8b74520b5836453796eba863e952aa72116a4c5b7316d4cd6bd8c2821ad1e46f6a219ac7939b71bb9ac7b1151455a5a9c83ec822e28ea53c31471ea43e254e68fb8a3f7cf92f9bf11f4e71ec422ba87d2719b59a2dd1f714e4c542a1db85e3ea8962c54536cc5452abad698a9d274e4cd0f47a9b69d5e2fa2ef1caa80f5d2893a72b37262649e47e26b3909c6f5a2f51bda91697b936465c50fa864bba9aeb43e2cdb15c9aa0f4bdaed9623935952b15c95d198a62cd87db13250ca9391b31562432b09346b56bb710cb52c6e67885d64e2e8b90c66d62789ac861a17505f888272563a86eca46ad53a7237ae7e1f9b2d6158b2726ba30ad866e5e2628aac5391e536164ae78a1e38829ea6c9c9aedc395f32f9cf5275633cc2d4f896a07d91f66cad47ab58331b8b91a5d2756a72564e8e4432b359fcf1d7bd)
(br 155
(k 9 15 0x2dcf23cac93a79511e4b12ea4835754106635754e833b76b51124d5552896e4eb768dd49d28ae9c8da79275445d3aac93682299d49d3ed1924e4544912546721c93aa227aef5d07d91e49b1ed1e61cb1536bbc39090d662874e5f4f228df42b5d9d5117485de360d93a986627a31f6dd14c52fe747d2c6545d9dd9274f9b7988a2359446f1c95d18a22f54bea9a8d60f3289ca483cd1a3acd872d63e8726f68a884ed1092b5d1447546958759ee589f8cf31b5326cb11b2c4a9750e634f256145f4364303e2a2fa79336bb7af27a87d51be63e9157e15eb8f31d47dcd2fcd7541e6c70e4d7aa37962bd4c51e63795bf149314f20ac66fa79d902b1a7d3ce388b2ea9b7314392b17cd53af3d46cabc6cbe6573cdb6a6bc4511145746229f574392a679a9916a3079857478ebdca36a9b89e63cd7ccbfd50aaa99e69eaa6bc441278879b557cd741b4f553d726c751ccf51f4f2d76f7a04dd4a94314ce45d3aac40d3921cf1162397e21ca48f262d7a798f3b7aa1e473523a9e6bedc54edd68d95a3eb17562cdea5e23f122d79b36f36219d4751c948eab19e6589d475417e230d7427a3154eb6e223aa754643dde5b8fc56f3d4be6d59e29e7ae1f4e4a2492c45d3929c52b0ea8d2769cb146d2e89cad798a9a3276ae8f241d5d7175aabc46d3c8fa2715d181b7dafb76b3f)
(br 163
(k 8 15 0x149989da6d4d328c46b4ea09f89e29a650bcc870a2ef4d188367e520f741453649a47a289a32ea8db6ea33f39036de5d1bbcacfc04b783785452d5740ddfadcfd0c18ae90ade450bc9a9b06d36867f8a2a52a7ed65aaa4d17efa5394934c312f12d3142ec29b52472416f1b47dd91b4c4d75bc2a290a34db4a965310570a26b69952495410c47d6cb69c9fd89fbd7adde56af4247215ce872b76b136d34d194e6c48b1a96fbbd0ca35b98f365aaf77880d9eba6baf27f52dd8abbc9d09178969a37a2698afa06ce675bc276aa8c497d23e74b719c2a2ac82b0dd48a75a51946d34dc509ba62f3c5b13146ea5652b48556a69a362f2528e4d969d8be80e1a8b97897bae27bb5cadfbd8a6e5e8bcf4e3cc31b92fa75a6f10a7b37ed769ea98abda39d51)
(br 123
(k 9 16 0x6ef05cb441211f88a9bb42e3635ef63cdde6b1ad689b465fad4d12f16bdeea8425ed1b3456a560a886366e2093db90a5bb3534336c856ea276958cd36b4c334dd41d39a519ba25bb58569a549cde8fa272b49a6e24a146ec4bf618551e7ed0aa3c6baa0e6f57f467ed13d6cea882e4b85c35072b17936430e4860bce95ced26c5ebbc5eec8a23e9cd8a749ca34f30e76c5b8b95a6ccd745a898e562431632e5febcf12c57a6ef5d24f54ed1053a39c307293c6769b29dc3fea3bcb758a7aa78d19a61bde93e45e37b633cc1e6330fbe1962bd9e25baf67a8ddbd9e67c408974733a431f6c424acddeb11757a54d889807bf438b0d51927179eef0f45cd55ba184d071f94136fbb4b7dde562ef377db99b595e5ab66de6cd50eb5e6ad8e699a37b51aba77a3a97aa59d1254a73860a5aafa111a9acfde137e37e588126ed4bafbbda69abe7a8122719b71b3f)
(br 151
(k 9 16 0xb74d2dc374d27988de6561b86edd362b4ad6fa68251add64149896a8262a6c9eac54dff509c724fa327aa6cf898b3cc7993d56e9b69af71b53a248e4f88c56995cf32be8cb4c7209ae737aba2de14c75b96e0d9ed8515236a662ae81e2f1949c531b213110b5229e990b6e9b412dc5de270c46d4c5e8586e3c650d909c93aa3592955a950746f0a928a2686c8f34edd0c1b530f48ab27ef69809fdeb705637a70a42d690aad954102c2b1b074db5a0d97eda4f565a549036fa47ce9cb7862bd0f57acd092f6799a2c52f74d527c4cd65334129cb4d74d3659d0721f32998ecb34d19d146ad2b06484f5f40b8d9a69e5b9b86e092f7b793e6768224d0f1246e36566db156e670aa24eadc1b4509594b71f50a8a009b6b7096a46d36ca01e56524f1190af6574db34c241b192df65b4c4bf2154a2a32ed87c4129bb71f8ab4fa65271f425295d510ad7e0ef15e9a6cd332836db6e8204c56229748246e146ef1b6d0ada72a9221a74db9504e561b7d116372b16baab71b6d393f)
(k 9 16 0x4d6691ad75a5b89a379ea12a2d294a56e6ce8317509b3d48b4a8d28d5b3a176bcdbb785c50ead727534b76bd91d4be6a39d7e63abf12ddae737a24a2c2926998d1093649a362d0a62235a089a437a72218a6b74d0ac174f312f5aa29db89a62de8c68ce5d413a988410db93be8dd4535bb29464f5b7853f68bbc6221c2eda945319db89ca4315f8bbdac7dc54931c92d50d6dc35dec784f46725b8cc7236b597b3a828a30d7f4a3a8d6da45be2429976c751589ad76e273750a06cd5d4aa22a6d94c4a55b96e0ddfa194b8a3eb5a49aeb74e9ad0426a49a31e1970f54bf5ed181da291b1589a6d6bb7393f0366e61ce80ddb9f9a33a5eb0ce4b72dcad3634c35e986c736edd34de6dbc5852dcbd6516f7d5345361d697abf36d6f86fc47ea4536d4f146dd687f6e533175745d546a4455f9aa85c5075d3b70baa38a229470e9439229aec575b510c2b35afb136ea3251cf522de8bf57ae8a3aa5fc295ebf0def68e742b0e46f6e2f4e68ca37efd516f0a8a2dd3a7edc58551a92a44db52def4b75a9a77aea5e866a22eb03e7aba8b743458515f0a629ab5ebd5aae95ebda39dd159))))))
(br 161
(br 107
(k 8 15 0xc1ab264d9358f3b71af1c5dd3079952bcf0c228ed26516faa92ac756bd52650aa3ae1b4d47522d18867d36675741eed7114a37cc453de66af199146144c938370a2e9bbd44ac5d1e8bab7639c8baed02f6e3e962b9be6c92c4b5747da30a245d735f0e643d19c2859f30bafa5881b82ea9d144491baf12cc6e62bd991d614b54294a51c1304a3522ed89b6b70dc2abc43d2be662855eccbf7264ba278e4a55dc1174399931275445db13e63a6b9d41f66b2f1070cc5d6b45af32146c5d45a1df93d5b6b7249fc56a37ab6578966af5e65ea8cafd5d79d5d2d4699f895e08b50d2f4c575d44f51e6bd17466ea4eb041b31198567aa30a36e8cb7178d4af31d4879a55e38729dc199d13769b63cc372286a6606264a38e42e9afcac0a54614b199b79b)
(br 103
(br 66
(k 8 15 0x1bc4c1db0ff4c60e98cad1db5f9b856b31faa647cc1bb302746609fcf333547bc76c2d9f90aa92bc304e360dcf52c4573ccb15bd307a9acb77ebccdb2345d5da24974741b659e6366ae641d13be885b32cf4c5e63fdb3059b57a2bc4c33eb44ca5d97234b17d234fafdc1d3e9742c351b9823a619f42cf9829253350a9d5d0e6343f752c57cdf41d4dd127684ab11b0feac9de138dedb291a8536d62fa2f3c3bfd707a8798cad10ad0a7ce798fd5461f31e7b63eb59a2995bc7)
(k 9 17 0x7992f3cc0913d58bc55a1d31cf994f6c535b1a66f36158944d0ace6dc2b374b8390b094fab12bd7378b6c2b02d562eb72ef5e26f161b6da66e979d33d42705c3f13215bbca611b7cef14e76ed8750893ad84e250989a67366889e6b8e49a573d4232986a8f99ce4e79ea332b9e64288c851ccef4eddb0e44a29b45d56c4521444b942928e4134d9bdd64ed4b9a67e0b276ad8bc5865b4ef9e61942ec333278dc09ceb3fdb0e46e2b9b9d2bcc264dd94a612cef05e768ac5322ad92e2714cde7982e1293d58252716fb66f3658a6cb69ce9dac331d3266af1ab1f6129bc5a65f26e4e8fc6ac53db0dcb7a6bc46f1cd02f06dc0e95cb83eacd5895aac755b37697cb4c2f5e7a90a428fc9430e7a95a7996e743105942ba4eb2a34e45de231f8ba569abcc779461f368e087e35cd062533a2283aa9d161ba9ae1fe695e29b928d9b622b4c57a63afc8c9a519fe8b25f49935e8cd114e08b6a1cd08ba38f1ad61881a1a934391dc1a909b834a3f1b114d875a04dd5324cab5573aca0fdac72568e4ad6ace9374439c9276e4adb17d1ac0209f04644a0e89524d1cd05c6f3b1a1b8c43719ce96e2ed0919a69a2af0623bea4ad57b3684949e61b84c7787e4909b1851b))
(br 91
(k 9 15 0x6aca8cad17efa51744d169ae5e23b42f34dbf0d49bab1a469757f4b822d55424be92e270f16c7d49fe6226c9d4b56525557f793a519f1638fbb3a20e8d41d3f0f988cdb2f13f5d1788b64eca55c11757e46dd1a758efa0fdd4c7552dd743cc66452b692a7d552d5d4a36531cbe75e070745e4651a74fc6501fe252a74d57d1b4fa0bb28092a5aba8fc597f6fef295322e9547688a7f15a8e9465e04a9be8b52ae3add2e1e224f302d78947ae255d4cb7e46bc6974aa65fe60f36d853c74b93d78879b66d9bd3cd788b7afab820f48a5197be98299552549731cbdf43aba51b1d3a4bd2b298dc89251a28fc312a916646f08da2c19928c4a23d474a627eca17e7e021117e173fc16d2f4112d8c68c5b18cc86a3fd50a63fbf2298fff882ecb82eb520fd325bda9e95e6bda98eb5950f46332ba548921be0d285b3d0fd266594329f48bbf06cbcfdb6c45302e7e4e3654c244331265828f1aa78a603213831a9a278a6c1955531da645ec8623e6d95a8aa93fcc97278312fc70f155820a4f76493aa255da1)
(br 87
(k 8 13 0x2143ea1916294f03d929a079eae89a4306d4dbcc91f5751436e95947d56865b45d64836da3d850145b29753f0956256ac495c15cae94a3edcac5140dc281b85529472b92b9609fa488f06d4d1456a29f82e4e8fb468a6db24fd944936c927f0a1a9143fd70fc575a1fe089b0aeb52268d4c15b9d5bcbd36eb45e492a86aea7e2ef1382e2f4a9d50bfccc71f30f0db924abb421f96ec70fc7aea5506e14451fdf91da0bcfcc717a79b2c7432a87e92219e81b1de2980a2be87a5b10db66f13f27ae8ea6397aa8c75d450f0ea8a55a999)
(k 9 14 0x332185aa196a7eba5a3a9741b3355053c17519453c108ae9a8fc4223a9747e5e9d1567e867a3ab443f1158a2855851a8374d21b78ea6d26c25b1097259475353f1b54636c7886ad3f004d51419a18bcc1d04a196cfc588bcfc9d4f5d10cea6a06cde86aa345d47d110fcbc867a218ea555b07b62461545991ac2535162ea7a1f9d4661989635347555094159f935798253f1a839ac129e8fc9a4f2f5da12910b4236d37046d50e49660494285b1372c4acd32f0bc8d25270129a64a8494b4bf5889455bc11a65ac2315a684604958564e4a459324c849582a092501c125a860e88513304740c132d344bfc1092641663d58af039b272f5d324db5e6098ac1c3642994655f8895a65368dd89a29b0f69173a57995e0d073446c94dde5fb328e83cdbc40160edd682e251742744a945917b77e2f19b431a33256b6932fad60bad65b0389c8b175e60d81b853ee895332bc48b2d87d090b8dcb979f87e8d0b9af2f01146463f08d0c4ddc92888866bfde3ea5533a22f136932af5db14549)))))
(br 171
(br 96
(br 97
(k 7 10 0x63b556e4f155ae81e9b5b97a4aae9cd895ab735e14b73918d49fbcda5bb1e352a52a34db85a9216c41ad6a572524852e83a851e606e16dd645aa5f6d6654af75cdbc70363ccd1dbb799)
(k 9 18 0x132410c4533b49920aef264621e13ed4a6076acdd325b82c99079da148b26e535de1826b321e42379e38bc6ccbe25e6608f52f887aebabcdda1594d72979e98bcd7c420eb8bd9cf5344b91ea2e47aeb8fb7e588df4cbe2d7b39ee104b37b47cc99199b05cad4c94ef8b798a62b560e8b242a0ded5993233b6362c96f3255a66f785653458468d99092ad16422f55b82a4ce3a5cac230b03ced13c8b0936de415de8256463bea2cc4b30c8cdb731990f0844a3ea78b6f4c4ceddb9331abbd7415a2db446a683a09a92922cd32df6dafbbcfda752a9fb4f46a15a2d7474b764af48b68aa9fada27a5d097916e7d3d16f62da69add74c41d4d83a6d4aff5344fabe4bde5d2b52a2a7c46d2edc9166d2174424d35b8377f1a922f14f10f4bbae178aa8bc56eba3ddb993f152fc4b363c791e53d51e56aa9b7274a12f46f44a629da8426f82075d4952dc75e45f8c6e5525cd8b69f8564ec594a9d29a2f44b32788aef5f4db116ab7eede2d3d74baded5741bad5b41b553e95eba2784a1342049b6a4b53ea4c687abd3041db75a96f8eea2f6555417118c4638ed1d5d31df664e49e25f399264738e46a6c5d7b76e4c932d7ab4d8d69e24cd5af717b5d51a366beef1735db72e14a6c1e6bdc854c8db77aef0fc726e66074842a077758593c4cc09276aeb174af479b4c1ea4c8f3ab2362c2f55d3b78e0fb8f36985d23cc0f2a8d8ba41e173d41b17487863bbf6edc17acebdb5fb4c19a3cc2e7a85e647b76e55a2c2e9c8587237aebbc3f1bf0e5bb4bda19027267597b473ed95e2e57aedaf10fc43d6fc9d6a9db2c74d7987cda61c8f355a2c992e9f8879ede3838928f0e4798851bb7376f))
(br 91
(br 86
(k 7 11 0x7d3c9731a58a844d3abf1532f4a56d09b42298fee5d4552783a4ab6986aa931b82468ac4f229a8fa55229bd247e20f685d4a17d5317ec35e6249e65cff546db1ee552552e47efa7946d18923d07cf058e59b770dd4b361be986c75599264c70b81c24b12e6bd66d3264da092b09c125cbaa676e778469ded65795e535e24ca371eac030b84d095ea670cc7ab0b5d)
(br 76
(k 8 14 0x9502efbc054175156346d0e9081d752a82eb16d3f16cf236aa864d4b906a3b522cda82e3f7d15425270ec694a3f1a958b694af36e469e4456d144b98d2a5b6dc04c692aa56dc149142ea2c908592b1b486dc192a8a20e28939a825512e5b4b9753e84af2553f09b1a3cbea4ea83a952e5ae5124c69b6b127aac5b76e248628afc4b9d57d530945926be952b514a9db9549fb68c33f791b4b9509e494a131274643f0b94bb66eea5c84a1d5107526363c208c5d4248e8d5e42f698a2925f47d17b2a7bc62455599)
(br 66
(k 8 14 0x27781231024ba5218825f404aec59fbc953f1c32fc7e386bcc2eb06bd7ebc47d4ae3b79593bc01030133b49daab6f2b1705d092c812a25aa4bef07c88b7debf41f2bcefc511d37598ede164620882ba058fbd4429418f084ba2bc11f40b5920d18ba7d49271342ba31f780e3cab28a49b986ab0e9105798626dbf1f68c9da7d178d5a6c778412b3f68deac37db35583166acd818da1e47476ad9f83a5a9a9443e63ef41750fc92fa2792482ba0b88256235599)
(br 116
(k 8 14 0x132af114fb8e97079db87d4935d6eba213ef5de18a5c3c8c058bad3213bac2cdb87959468f0d634bd0acc8b231027448c7de0f2b1703c11af35de3ca64da1e924741d31b70476a4a8bac740f5c369f36883b4521635e32061de3a2e7e549867a19254c49da3ef9de07bf5d7485982158675d564cd9819c1db5d6be4d54ca797218e1ef530546609e6cd7985254a2a2f1c9c1f6bef995efc495d54791b6e7ed14e08aa319933)
(br 196
(k 8 13 0x60918064fdb00d72538b07e06b69b156bbc4c819b82236aed2b179919163a9f8dcc3532651657d5918fbc0a02676b7958b899371f78b8a1175de6f0b08c5d6be5bd42b9702d3c3e74816189bc2a4ed5da562f31f7a2c5c8c6d024ad565b4d9f8fa191e8de18a9959568b1da4e28c2c798b4d8fda990b45a6c5c5e21e9e4c84d754c818fa6d3f1f7b79b8ef16c092542abfd5e5da0a8fbf5dbd4095e6af171e4515e6289e4b35f6e4ccb9588a532d9384eb70adf78bcd16afd10e8afb70b23165328b1e56c6dab4d9beeb)
(k 9 15 0x5b9189c2e369b827639184521051445c55eb8a28bc71bbef3e605ead163a4b8dc4e4ed17410ad8e5ccb93bd7785cc7270b25dae375307503379b12e5de464f72671c0b972b03b5f793b4ac0b45a792aa62e4f7276aac0660edaf934d87bd4d71462d369e4c94c8b8e6f1af2717cb7aa5cfc9ced702c753cada2d3606159e70c412987f368bdb3731cc74f14da738f92e5665b35cd7999e28b4dced1aeb60489cac998b031788c7172b37ab5c7960e3939bd4fc794c9bd593c45d8b278b7995e18fb1de1388c2e0640cd1239e21f97785c2308dbc17539da13846279ca6f29cefdb0224e235b05c19032648e2cb74ccd8564c945169b1722c534c9b8183d47df3ccd79e20bed99815ced198bb780b3076ccc53375de4ed0756cc38b0da9503db3f9d2509e4171be08060bb92dd475200c16ebfbc271196c5b5ee6da6c798fa6ffdebbc151065c150754c5c2b37114de464593848a61543372b12ce95f4f25fb25833a458de3544c9346dd866db46ce67759168d229bc8b37af708c9dabdd778fbfbc1173b4ac4efa1bbc82e278d5116ec37d36d86ba0c45d56643ea64acb63e9b76cfc77af3))))))
(br 116
(br 94
(k 7 13 0x997ef46aa4c13f7d79bc76cdb60df8d5609b73e7f584abbc6195bf15e60e15a34bbcab304742ed795a34abfde0ebc45a8eaa5560ed995260af3c3272cc49fde61c68a3522e2f55f9729ef46b32644e60d9ef12f1304f26691b83bb4b960af31e67eb27c9e47d235e65a93382be76edcc14c83a090ef1240c3eebd0706c064e56079d8a66dc794c9f7f7932c18d1d5326da9d7)
(k 8 14 0x284840da6988d4793d00e2f1b0a93d5fbc29b7274105c5e21e4c8d46c3d1a85420ae905492bb4a5071245c6c7d2fcd43cac751e4b964bea64d47a460540afa251f5326a412dc3dfa23ce19e93a881241274b79af40cc31a878a2291a8211707988427a460ac7db731234f4b55ba09380304a48aa825eba0b206264a57781e76e1e4624a646c152a65c1d4caf12a71cbc5d24c818fdfae54e3d18995aaf9085798438f6e4e8a268d49941099d7de2b7177aaae9862903cedd5afa2a8d66544550bd45c3db73075cc368e3a8c68ba1a3ae3231994533))
(br 141
(k 9 16 0x619560f314467bb678a2f5c20b7a8baf135e5c8d3714c7e5de2f14f12709d563f170fcbb2e15b0cdc158f927c8be52f3c67685679031fadbccaf0cd72f1ab1f63bcd705eac51139bca33f2b0de2c411b8a68a164bad85e2d3512289718904ad7461b4ef883e40cab5d35f24fe748d73d28cd40ab075da66e298d45795a0ae846376f1051775cf508c3f46cf104451d36bb0e2c235b1bc6ef2b5d02d149e2d73328cd769cf145986b67f3a4171391466549a9ae6e60cc8752b5906ed32b13475e442a2d32a242a29a6ba83bac6b85e7697789c1aa8b7856235d09d145de11987a6563cad9f8ef5e62a966bf1bd7ff8c5e8749cf797e22a204e560880a3544dc2b1b89da562751155a6ba8203c4ea24cb781e2ac8d5574c4550983d44ca0bf12789473d6f41e6c3d32b34caa36855056c5de28e9c58c15e3567e0e0acfc460df914e995504de4794c252b734c379236fcd4132c84a1927410257ea69ef16a95aa48501469ba883d464a88ea8247bce99a2b93cde8ea797e21b919f97ed73312ea66b89e146a58ace65146c1bc6cca6647d549573262158da7e54a2816ba82209567e5d792f)
(br 101
(br 86
(k 5 9 0x83821086c093f1997684090ad04924d98d88a36f024827e20a28cea41b04c3a7e5d79)
(k 9 14 0xcc2bb72ef056a228999b86651972ad8e36cfedcbbc5de451f9b8a32e03c7c9aec79da379e40c3a95e187e37ab1f63bc4f0ba563cb6d367f6e1f93f5c6b9fcb82b4d9f9b88d2b229777581f95db9bac9fae2fcaef229567e6e3a8dc7f2e3be7a92e0980c4f9dbb6334fe2cb69b1045da5dea25d2dd146bcf14f3042bbf6cccdded3305873d4379e66bb0e788069dbb601b0e2cfe7484a019b86f313512b0ea56462c88a37512ef33dd64ed2ef378828a11ae89daf23ca76ed9f8ef5e61a9bc2b0d48d749da0f0acdc352351377874da12884778027ed9da1bed842118b4d8981d2904c12f2067e0e1b856623ca082b35214f25f959b8ea45c2a0a8853311648d8b189bb7809850125352048524b4214a491610c2a087ccb104c56f680ebd03377ab725e4fc593c8bbcaa379ca60956f686e5137a3724cc549f11448259af2a62c7d31451b))
(br 151
(k 9 17 0x14cfa4d9b8328a14f4d3682508a66e3f064b28a51a6c37d3410fcc47793cd36ab16d529b2788efdee3ecb3278eb973b61bc7e57a630556bc42b5beb99ac1db0dd6fa73a67a802d35496f360e96c331f95aa5360e8fc032dcfcad36fb4d74f3066e47c5462284936b9c2b69a6e7fdef9d215874664d9b952594534d0775af304e4f311b4fc2b4d86f2bd34107174fa5ba6d147d2e9145d3f174fa3f1f63bc1ebe892512150574852e9f90a99459ea428149569ae8fa3e236d28832ade549b4fa954ca294a1d36df52a7ebcc491f544052e9f83889ae1be9aa53669b6d521bcd93c5363ec778b659958eab32d847b76e4f30fc77874dd657a63ed48ea959b5e637596edc7d1f1145e516af2b0dc5d289595a855b45e98eb523acdcf51745941174da7e0e4a6082afa054dade9205dd4dc95569449b34cdcc155a6d660ee98c4add50409c290a82665c9e4cd85075f42742a08ad85492f68a662496d3f0a4828b074250ca0abc62ea2dcc532fa6983c499b6d2ca28d82b4da082b4128525bc66149b40ec29b524a9413f2a4fdf0a18be9b514a3278af99583bc162bd35d2f)
(k 9 17 0x53065327a4c944ccb92ca28ad2b34d6d366e6d837bd279e9958b7379b410542b1f86b32421f1699537229e0a89324d8f4dde43759376a5c26172d5ae3f1992736cfca134e6cdd0427ccb0c8a619b988ef30d3dc9ce039e66b82f3b67897ed75b07ca76cd856311bd58b3bd09d8620ebcf14f3133ae5e3565bad98f360f54f30ae789aeb61bcd857563bf7b8fb35c3f29ed8821f9b8de3c8c49d7293c68c41138b95899d714d788deac411891485370b2648ab66f16dcd9423ea882ef20b9ae173d2798914174134dae61ed96d367e018fcde74cf504cb72302e9e35d5678ced09d6e2a48ee44519e88476629cf39de11a34aab6138cc53179b14c2885e84f2993d144cc530ad44b26e4c965146995a79b6ca14ccda0eeb13cf25d2769bd441731084ba8220944dc8a2fe78a79b6cccd76196fa661cf16d96cfe74af304ade7d619869e3c9648d344ad44dcad549540f4f3106990b78fc40cac6e2d4adfbcb5d331e6c9d04312749f884241bd074979e99586a295b34c3bb62f15fcd9f8384a0c89d4ca156b04aa624799835bda05ad864dc251e44c17270dc5203bc864d4790baa8f299313f074aa0e954ad4c9e33e63683a013709c3a4a2e5006758a44c993caaded094da4d899540c6d4ca14c14cd68c9a64ebb7154627e69adc9ecd048514ee429a8884635242ac8320136cc665146c5313caa6090cc9a23d790ba7a45291e4ab59ccaa4c40daa8427ed3f1bc6cacc73c85783a65698eb5999b412f)))))))
(br 116
(br 94
(k 9 18 0x2cc4a1b40c5e0c99e183a07704e47da9db04a06332a5fbc8efcc1304fe63cdf11f64cef51fbf0479a79982c99e3865a8a26da92d475a9de23e9b7f7ed982c9324937c43e7637e34704a160aa4be25dd130553923f7508bba295cd057f7e193c4c1c3b33f78fa75a9db2741e63e6fdc3d4a9be2111e706fd79839b66dacd79837b9c0d9cd78b959af32cf73812fde1daf5de50a2c79267788e83d566bf2b2fd571a57fef075e22bcc10f35ea548e4fdea9495e7864e83abd45d5e607579d9cf10e5520eaa579ed8da4c8ebf78a31abc45c3d3686dc12f8da9c8adc11d1b5835254982bc6ac4f1c113c70578d98b51f61e40e789529ddea2e67499cd1b6a45d285b70579e1938da49326bc7968e69a38268d9899d12a75593462f3019ba4ce8d1983663f7377057c46efd1a3306cd738d15e64fbc4bc468da9bab97efc11e4d19ee68d195abcf34799a20d9a3bbf7699ab9126a579962d15a9326dc15f3b76e589326a4c9e48d1c9adc87224d4be9349d588a26a36a6986cd7d2d6557a852790db52797de7cc28ce48a66a494664c13f9dabc9fbd6e3e9cd88f25bbe9b6b74d6ed48e8bd1b176743999174364d8d03782b92d6c5d49d13bca092ab5254f441288828a4c98952b5277507222288b9525ad18ebe8fa955d105520044a4e5d304e546374411aef082493c8e95266469e4ac793691aeb2a4bbd798c1fde8d07bfd7)
(br 97
(k 8 13 0x16c4605f46492edf9336618974cd99db972cc494caef2651ebb5788992309932064c999bb65c490849224ae918ba864c99aefd70b11e6462f2a4265c97818ba41e6b1ad478d952b133c70c4da5acc9531a1d40c5e73d43edcac4315acc8f31d533b64646a650c9933b71534699569528d4cdb8dab526573aeab639536e467ef6f131ea42ed8933536e62588a8a9d71f5538e0f3b7bd27)
(k 9 17 0x2650c0d148f46235232648220818861e5627904bc5951a64990108c74430f00d8e561896c4323b72d23d8621db8ab322a176988d4de67e2bd17a08d87a019bccd1bd2b2d6dd049c990842a128ac6d04a129043323693504b634310d41c2e1887892992bc24bd64d03908922a63af4bb4291a9349949070310c3cac0f6df7785c152de847d494ceeb0f492064caef10c3c8cb51884c990495a343a0f2f0ac5a959336e824eba11b3b4bbc4c310f0f43a09827326a1aa5c49179da3eaef17eb73136cd43c8cd70fbae6bcf51ca6386baf39cd74cb1c7987d61989866a1e561a9d5320ec681d3536cc48cb331d74882155da188b22a30cd69431c9071245cac6ca9304c39d7de4c8e8fac3ad0544a51896f5048b2dcb660d0af7445bc33d3f786ac71f70cad5254a645eb0f1df6dcc49d44c7618d47918906b40d18843bbf04590e942aa2c89f78add7404d750431439910c4d2909d7c4130da683a2a13b1ef50634d11392e46e08fb5ffcc5cabdf48d6de88d1c19e62697cd9b42afc34caf305d7e13ebce9327db1513331ca9d52846bcf31b0ac2f6a0696657a2158bf0f04a32f8da9a2b9c78f1bad6a5ab0c3cacb56da18a35923034824f6e2d54b824ae496a7db92d4fb6257b1cd131e5704fe76b42ba2a4c752ae553a20be1ba9424902d7e6ae8dcaf562faa25097a5ba92dc5e661dbe3dc85643178a78551b3ee2d89d7985e7868b16c9ba33d44126df1c18d0757a8b154dd4a87cd2a620261807b62f3235e8c67882fdb61ad8ba93823e9d6a4155e87cc63af466181d23d735edc7dcd7be2b1b59939)))
(br 141
(br 168
(k 8 13 0x6c4e3a9f84a8a228ea7e625f93ce464a285bad4294cfc8b5d35c852e9894827531949a7e0593574e6c42d3a8da652d5d4e4bf36ad57455169928a369fd48ea35db4fc8b5db14116a8256b545e8e67a882b63656959f8869de1885c4e56baf2083825685104d45e69eade06e146a8a1189cbf1395aeac9664f31d65e8f335f0c273047e46531af3c4adfd239299584eb60789c2e7a9921d656b267a97e3cc5695e1af309d1ec109eb4a65697f2e47ebcff2b4c9589284bbd4d158df32b4dc7946adaf31b51)
(br 170
(k 9 19 0xb96193356305fb982513e61baa5067897a2ee0ae62c1bcf12d8badde5ea4b8b82b5d64e3ea5cfd165b9da0b87e2e906798bae7b95a2c795b0322d0b865185cdde7e2f957938deac1ea66d58c12ee187ac597c48226516bac9d561c89c0cb15c8f99e260adef71de0ff0c1ea4ddd60f50d127119ca34aab9c3bd6c518b325620f3429aa852b3f215347ccb73c4c95889b860f564cef45986b73cd7982e2da28a6720ddb3b45cad742eb2b266acb67e458f996c2e8e45d67e560b4596e74af305d2e1e9b5bbc396f0e52e289b9f87e0628974a64e56648a37ab98b1f88deac6f1b8bd856093859721ea47cf35b1de2f4a71611d584a230b02d13888837bc4aa26895e824d5d1798dd5e7257bae7a87ed39174729335642e19589a461c9b8515596d16573b4159c9740c16ce5645b30d5656a22e705aad049c07c80cae7893946e0e92bab28d6cfc588f31770ccdab07789cbd6ef2c47c8823cc39032b55872173c43928982bb1660ae49ef86b7bdc034ff0cb11e60309a2eeef3243ccdcac270b9e226c5972c313882068b2c4073be799463cb0cfd6d798417505623990af04e4bd4c99a57e4c284f82a230d82209447490abccacc15b559f84a04d04ad1a5caaaecf5070e55e2e4798026d12cf52b0aaba9929d59325aae9162c071045d0a9c917759bc450242e11ae9c9557783adde4cd59bb4acfc5d6ef2ef1b9322e673c50cb15cabcc10fee47a89ad542a66ccc1106170cc1588bce645e6bd578f319a13990954c7a8b95e7873d4a930e649953ab2648a055044aa31658aa4c937e08bcf54b1852d48332539e620ac5522a4fca68f391930a8d515b1b)
(br 160
(k 8 15 0x1a33d4fcd17ef3453cd7e973bdcac3620a64bc0d81c79b7986215198fc5edcedea2e8bc1e7882b9e215979bd46d7a8b8629e6af27893cd041caf2f37a8d938b34aea972791e4e774bf0fde52ba27f513ce593fbca906c5fa20f34f3fdebecdcd12a75499532e9ba9e7832e1fe444be29e2fa2eac8aa1b13c5544157836623f26cf52bb32f896c6f278aeb0532573cc99294a73cc2b59de3a26f15f11f117d7456cc9346647eec9c19e39a1e4d4fa592a679ea8a2608fcb772951f533a228a66cff7af3)
(k 8 14 0x344fdbb5bd43f1c12c744a9cd1b7241c231781c9c233449c6ebe4569b80731175ee2e8f8af59a2a8b3a382bc4c9689a25ea4e68b24d15d6aaf1af1449daab0541cac39371a24ebe4dd68cb87e3e63767680cacb61f368e08fde565546e6af3354992897c775aacdc1de2267549e637378729937ee8ba5f114a0eae085b8f4f117987236209f8d596cfc411e63c79853f7ea8738226bf10c414ced558b89d74af4578d982caf1166f8cf11547987e6be2bce8c5f51e632966f8e080b3910eac9e3162c93c41c55172b5d172511e6a64f12f122d563660a2cde2b61bf0678af30e48d413c978b23943dd0babc5460bd59a25e22e914bcfea512157896d798bc58237439e392568a2a9de2278a8982bc5543f14128c6e682de0a08b3d15117cd79ac8de2563979d5bf))))
(br 151
(br 91
(k 8 12 0x34d5e344fc8b522189ed43e7821f8d53f3e20c4ff043e2c72f55e3fb55d2cca9520130524d1354fd7a7a306d5641f1c707fba24adf5f057664c7698992ed14e3b4cd3fe27a1297edd453449a7f52138a41d3fb57d10546b72e952a3451f8857826090c6cbfb5255734a51b4df4375f96baf527eda5a916458f35de27969aa29ab5e8cb325ea9544b51ef0b4bf7d346f4247d0b988460d9f444524e69af4a35ae896a5bd70dd6a1bdd1d3f79)
(br 168
(k 9 19 0x164836e09f443629852dc7a56add04ac1386d040929531347a1fa9282bdde2eb0c8e836609b84a69169b3d79012f27d2a536ca074dde56f27a524f30946e360ef5b4d88b3ebf106c2b2f092dc37adc90cb69167a620e81d11c583a365b15e8afc2bad01d85d1174826b5e42f7808746d36ca1783aad1b6d490249a12a2c04ded008db68311b6506c52ea827e249163bcbd61de0e0647983ce78b6d0c230fc949a1383c2cad3e81e52532b9ea01841fca0e8acfffa85a3f1de6894e79af32d4523e9597ae81b8507a1dd1569b4ba2db28865d95490365d1e60d9f8369b13a984e3ea146cb61f5f8eddb988b3ad06dd52a0946c5f0a5d412ca29ae0dadcfa976af790b5a21504a4b25285e178d97bd5a570a920d85e275310cac298d8aedcc5bc1d65b8f331f6c1d6298ff6c7783adb60e1595acd75328b2f21bbe95a532b614dd7912594d77ddee362f9ab47d37248d90a1729859825309e14ad795b0de208dba9a2f23abe95cf50ac7e3ca15425b8ef5f2215839a68afe9415c2d697faa125f360b5679af351)
(br 154
(k 8 12 0x3758bcd6c649a33d579b5cac26af30f89a25b5e266b44cd0f8cf75b5e60f8c2eb8d8d13e2dd217057e3aeb8a2c15e257661299a866e94c37d13075c3e666ad7441edcd0eebcf71b11411eeb1faf310a6d45289aecd3f1b5b37b9445d9ea289346c9ee86563cc2cabd82bcc4c96735789bdcdd68b0579831cd1b1e7360de7b8be4a1c704d788250756cde7b8ef28d3635cdd6e7a87e5b0dc8cd15090a515b4d8884529cef2da6c94ff66ef3327691a6af307df7696a793707c6a451c15f250e398250e387ce5e7f865c1304fe27dccb3dd2f3d46894d44376f1739a7e36a15529763a2af31b1af52428a7045f32e6ef0ba7784eb653f1b9ee2ca84cdb35e6c743db)
(k 9 17 0xb7a22f678dc93cebcd133578d593b4dd5e36608cf8b549e3a25aeedf8ba689469a689ebc95ad149174c4753ea89a2b3b65089af2291e4c41b36c9d049936d7f0a5ab699a5fa6bc9f89a42a48bb55a82de5a9167ea66a99b4c4af42a499a6d414514a194d124441975329f4f2a26f35981b412716f6c794589c9e2cd14efcfbb63cdf117e934a7e4c90a92596f214594945182eaa23a28cb99e38e28df84f66288ff6c3ff78bc5b61f8af51bcdf88b77c67983f1af9e6ab5e23a91f8f3c43e9f9d44d2dcf50c53d46c792f1f8a1885453a8f2753e9f8229abcf6f44c10bccf2ca68be9b76f744d3689e4d29ba8271de0893579816863aa6556428c76c6d140f8edaf614f260baa89fb44e1d57981c861b50e76ed8db5614ad8fac91f4dbb6ab1b3fd7344467f5d706f6c3f06fb6a652a4bf10b3b65f19e3837f526097a9aa7e25e93259cdab5e245b048b5e77e1167e0e2a57c938deebe4dccd5e2284b39a14dba9b82bcf6e6c6d3045c6e27172d1cd60af11a33d47d1e62ed59a2c19e75e2c862597510c92b95d0ebbdc755e61b51172519e3fbcd1a9c708cfc53cd7a975785d9e21f71e79a4c8dc3cc6f28cf3c11bce79fef134da51a9d70a3a251b352f7cc75fde2e97cdfbc6e29c15e266af437c17efd7b32141e69b5d13c614faa2305788fab5071b4dcabd73fbf2b))))
(br 101
(br 181
(k 9 15 0x17e6bd6bfbc5e7ae57adf54ad2b70d6a2edbe98737a07974093fcd16b86bd215f99a6b77e228ed7f78af5bd0ab41b968e6d4b7bd3f2b4b7a12b6f575e4a35e8e42096886430a2acb57a397d17ffbc317e2a32fd436e2994643aa14884635aea1f4444f2135cea61c29896e63ade150514751c9fd44409210b57acda11e4ad29024e4ad49fde22852da827e095243f55bf7948121d393f996a7eab35d8ffbd0636a44a96af4b72df4cbd69bc8f25be9df334cf88bb9b425b8527e0da295a397916ef20494842b7a1751147e22dbbe83f2931ce47e2b763a0c6d48a18559d11ae6223d05b41b8d3e90a5b3686f8529189047342048b4724f515aad74232182a56129046c95ab3f49055bbcad092ebc90a5aa2ace482a1d0895a12210ccc429d09c87cd7e0888457a2b23c8e504a126e942120ba9943320c2b78261507444135e84812423c824a4722b5e524853a90aa95e65adb90abc504fc2fea4a41b1fa48096f0dcfc7e21d33410fc924f13e2c3a731a2dcc4fda6896b35e47950da9435a24c68bccbc56ec7855dc1)
(k 9 15 0x1aa2eadc6d42e1e98fccfc4393e242ff335579e39fcc7259b515a6e56adf0cb763b5cd71c9f7b57930c7e76a0ace4bb420497fb62b4136c563c8ac6d442b1b86e36435902453189c81b108c824b53941064ad09510fced4adc3790cc561b8d90d67f98bc5b6d701dbcdb5bb5f0ca1531e4726f3d4db165bc5b0756e362b3736c0951530127256bc95aa26d8ad04b359c35e7820db0479a13566c1bef72181c331bd736eb4c16d8dbc15beb8b65b94c6efd365b8c7c3dbadfe656adcb729ebcf502151cf10b30f6c5336eb57e3619b34ad36bcea43c95a6d5615a941c2d1586e2b5fa52adc7d8d882792ca1809a12f166f252b0544c15bd490a4290f0567f987e35a57add6742528fc6b544d7599f99f892a73824f73556fb69b1e4aea4a50dc5782b2bcc60a98fcb369af1166bc4cd0270d7a8395a6e36f04bd5dd71537ccb6549bdbcf5d1))
(br 196
(k 9 16 0x6f115d992ea937e18b7c32f897c46c1e65bb7278b788a6375e35627adc17cf15ea97c3c1dd2a52e329bbc134f21ccb0cde2f92f321a995a131fd5e6f99fccdc3954b68d86e530dc275cabf41adca853ccb37e4532f37e61eeb783b66da6c41104232dedd6b0e646dd696eddc3792cc9e2dbad2677704be29e21f9e4b7b66083d4f36eaf2676d78dce69421f96cdbb75cd487cd665691b670abd0363cdb6ab5e39a0f27e2bd5bc67884f1075ea4f7370a2bd53cd79e197ccb76e4f1002362895af304c8f9e2bc6cc7f31b5f317acf11e53c56f6f041f1c34f317b0ac15e26196f78d7e88a1af07c5f887e0daf3c35caf6a4231f9bda201da26f9e22f129df336ed8861f3209b8d9bc47d4be6071e65ecf12f9e18584caedf34f130ca6da20aa4dcac68bc93d6f045f32d8df065c990dbd1518d1a382992b264faaa07adb94ea7375cb75e84a59d115a4acda917cedc6ef218af9882da54904df04a156843b7792b57b5261a3c6e53c10b2b453b75e96f862f6f89af8637792dc377903c4ea25eace88fc59b524bb3451be62eb13b680f3c479209be09590aad284b21fbcdb84e2c9b9788f24fd7c15bd3)
(br 186
(br 140
(k 6 10 0x2a4591f1b7374ddb75696e3f13e3724c86ea7538e568f8ae45b189435e3e36fa254df83e73220946e47e2b9d154e68adc7d3)
(k 9 17 0x182af336dc5ce6983ae3d437294fd39cb9dc6b7c31e59a12e8b5ecc250dc6ee0b3479a8edc054a15483ced1980e371b1ea50b4479e38c1d1b3304a1b706fbadba4bb46ca11f81e99aa346dcbe7ae3ccd1b33798e4128b8dc6c51304e4417e20e298fc4fcbf0e7b9595a6eb44d1cdb7305737e5ceb899c12fee68ccd1436f8ed71ea608cdb7d1b331c7c49925e855fa2d70e4aa5f1fde299147f6f3fc5f16be08f39a669f19ee60982a5d12e4f8cfbc32b4b7a130c7e53c10242956a8967474d6c5e2a914f4cd16bae429d4e3983665794285be2a5c31b1a2bc5aed35c8fdfa7665497229d4af1c7304be3a2d517cd33a2d53ee31f0532d5392cca9d17e2d3c32b35d8e60a970d6e798725de2731c9d29e2709cfc0c54d08c7a14f139527e266aae4d1b30fcbbefc8c0e8a47e0e5de865f12152e5efa203818d100f570573ae079e0e983e77242d497c6b71cc1698f995a6260c28ba7f8656548ddc103cf0553aed3a131c69e0e19f32b4adbf2a70e14b954af10b285724f34cb44bfbe382b73c45f21faeb0345dbbc2f9329f93c4c0a9b80e9e22b779f819bad4ccd0e46f826eb1bdb9184653032de0e170c4b3bbd0c54a980c464f2dd5253131727e6f00777ce917589c2623dd61f8380e532cd8fbbd0e7694211dcacc5f354cc87a436f28744a153c108a4e378e48c876f3bc52864412fc12a5fbee46eb69a2bd4252a5826f3e4d1de36e1b95aa53f2de170ccd6089c5e698db827f6654972ddb7c71b335666ab36e41e66ef03064a2a601972afd06d32370e54df9e093bc6e50ae41bae55fa0fc44f787e52364c8986e3923b75bdb))
(br 181
(k 9 15 0x2b27c8bd47f3c5373b45b1a3aec72b0313e4af0c2b208deac4f2e4f44f99378b0ce44f2abc89e9b05ac9fbda65bace143e279bd279d786e2515410f47e1fcc9423f39174724d9e954394f790e49b3722ac942ad31e64c4bd0f8b4e846d9bbc84e6f298df043799411dfbdc552ad3bd3cbf619f8de2252b4ef55a6d040b4dc724ed314f2a89e34f54b9252b0acdd042f1db1956c412b3366cff7b952c10e4629e55052992b04c564e0ab04626e825f93c4b7ae2aa6cd55faded9fafd07029ad0fed5e420848124f3930ca684c73f78ff054279155363695a0dc86da99c87e521f98d4982b90c50b8e3065ece64bca92ff0499552546aa6377908a4790952a4e6d391e4c4fc132a8f2011589479008987eab7b4376e9038267e15d7818265e2f16babecd0457dc8420118d4a28d97ab334c3e669dbb5cb9b31b9ee2a71c99d717a8a4c19eebc4c1de3566681eb9abc4568f5c769cd8a1b50736eb52b5e4b3a668e68465a8c4f486a5a0f517df3a906fbacbda5a2ebbe782c7db0f98bdc5c60d59823f5de6d8baf12fcbc4dcd354eb82a315ee3cf143)
(br 191
(k 9 17 0x1bcd3dc0195cf335d6c42a78823f2b2dcf106f8f362f163d58a2289989e2dbd7378db978b1d2e720ac4f8215a9a096e8a1186adde235b104acc79b3713c4ad8e1594c7e5cf6e6b978aef0a6553926504623f17279a78aac539b0e47e032b270fc832e5088cad3f1582b530ead856162e76e6cdc77ef719a7e4f1105a3ae6be1b1cac4f15482573bcde25aeb83e70d6c54a7d598f363e82b591193ce42b3109d6b60b4f02d44dc2734c52992b36cdd0459b35a6b666ed81abd6995a6cff7b89e16c9cc12b119c9fbc725530d3cc40330544dc01938c3c14c958bc4626e8216f5d3660b376cfd7e8399ac35983cd661be1ad841d763cf33557e2dabf5e7b98f36609144153ab02f8654e9accd34fd34e7cad9aa5be98deb76f330567fd75e7b9824be18838f3cca9668f3a7366ab04a75607ae0b34ad3375ea4a9d30fb6f8fb7bdc3f17efc71fbc79b79e19a2c7bf1bcc4f8e6a9b9436e50cbe990a5f9f96f5e1f9450ab62650679aaf5ca9609438e5bcbedcff1aeb66abf7cf727bd993dcd75bc3378b1d862f1d79e66885e38e3d53ce6cc12a54eac4f7c130f341ca9adf1c66e0cbedafd1b0275e2b62b1e4a339550a49531c24e54c211c98f3bc1663d5a79142931e649ded3174af045e2afb9412f10a3fd71436fa66f36f1379ebd98fdecdc75998e97d31423cd6ed39ee562f163b78d587e2a1c769cd9a65faf101cde2a90b2e57a56abd72b5321f5c1c79e254952b96f2855260dcbf50c5f46ee0cc952c1d1db43)
(k 9 17 0xc79e66bad932b535d8e565b9e24e74ed9b0d4625335c9c6f564c8534f12b11eb8352095db9778a64536f5c9c33104a6560b17132572e2e55ab600d04acc79b3705620e395623d75d609aef278b1c539b55956032b270a7b6ab4ef27689cac162e2645a572e568c4428ff0cdce065632874dbad5b0ac2cb79b371dfbdc7928856512a9c8a24f310ac16820ed0af0d327d3f1788f2b62b05a6cdc5b304aa512b119327d350acc403289b8c72b26c57323741178b5c6ef9d601aded9fafd13c5517bb1f0d661beb9583cc552b9de4f16b83e70d6c3928d598f363ec1cdd2d504415913cc3dd04c19514482fc68456bf1668be536addba91b63e38660b567981d41b57936d86209571e64267376cdbc76bdc83ccd568e39aad1bf0dc9f36e279e8e3a5f4c551896ac14b9f8b2ad68c2ed8aa3f1f8db982a1d5479a30baf3fc61fef2cf349e6de23f15facd78ea93cd56b3d11723d4cd61adaacde33cf5c9eeb52f987ae09fbf358e1f397db5fa6394b86b335d7e1bb5f0d6c1eeaf5988295d79e661a798b9fded71e73dc555694eacd16eb789537f363ec6cd70f9e99bcecc3f1c7598dfa60f369cf72b0b38ed726582bc6ac508623d71dbc4c75baf169cd95654ae75c9956e3cf1334f21f3b90b36b82598f99530ba3b68614cd4652e4dbc104f0c6664c1688034f18f82a909a130db60f32ae3dc9c96a5d0d8dde4c717704f21fd4982a9993107982c999b0246e56138db7e42709bf30f71b412f)))))))))))))
(br 118
(br 162
(br 156
(k 8 16 0x50936c4b16bdeb54914ce788f864ef4c8a9df650aa77a9382656aa46cdca14c90a1e67b66eb378879b626068f449112840d24859c83bcbd2146239c0f3bcab0b2527379aac50cefdb2f09a260b371fa9798bd18ef509c6e475e7b6286f563bcc594ce799d1831db0780e2600f3bf6d5650e1978995e218b77862260e36508c53941f1ab618580e364ea6132364c87a19460eb1ce5e25e5a82631a1332b54650a8c4c6d5699a3956a32f137df2f5bec0b9da2e9fbec47e65d22decfb1137a660bd63425ed48279da6f533995e39618a121f37f7fea35df6218c57d86e995f251a677c07a3942a943104dc993313289339f3bc410a6332a31ee4ca447c8f101fa862ed0f13307e9baf9244c5991f2bc4432148e660986cdc287779128e6605b54de7c88a51a84dc7caf3b7)
(br 172
(k 8 15 0x8f0bb6dc0f07532c43ccb1106f6831b1198f6f96231b73711ab18f271749323cc1cced0d83a3107532672dbe2c6551258c8df9626ca847995bbe07e5c5889a14c942c59128423a95f60786d7a81e1ea4488d7be5dba195a277a38266f6258a662c548ddd49a4ca37144718a4e377531664c5fdf63461739133e7779bbd3b51c1b4eb37b701ca6b7c35e62c63c99b714c722699d18ad43cb11c0765a1c593213adec4b747d68d8f12642389a671e62a66dca7622093491b7ad11c628e49c473b45ea3f156b157dcefa314d47579e2a8a11df160e71e64ef531175a2ad5ef98a2f33149b3cc4d19afb9f6dd20c48466bb42124938420e084933bc4757462ac22d59bae8d16bac3d2493cef038ba890fcb2f)
(br 164
(k 8 15 0x449589a893317cd1a6aef3a3459384e8e1340cdc19a38565b819bce903d2caeb2b08abaccc2b47152b14ca8c0cdf7595e3a8ea4e4707cd7acfb0f31d40d7b8bfb15e2449d46e629049eac18d5882b12ae24ab589c9383cd564651a2cdd7e9321591cbe73ec3aca903b10f311762bc5798381e5da26579839628e5897f52bc4a9de62297a8894c8fb2f8af72f88fd1eb6e5eab5323cca1578bade657adcb75e2de762419da458eb9f6158db4266cc845d991ab264ad48dfabc6d0b43cd7b932891ea07af5b733433551262cc932a9bd024c5ef32f103284164d1e9228a3a9249a45030eb9f633b1083422acc892418917646acbc9923533fbc4513262576e4caf105d658ced2b05af72dd78cfb2b55e3cc8f2c68c914cdb998f1)
(br 180
(k 8 13 0x17bec45e33ecb10300633b1bf08247b114d6246c4d091249a9c3134ea1788391d7990a3c41cd8e780e43bf05641b11120f421341ea70c5883d9ced08d664ad8807322f344d0c58825922e64c35cd08c32b0bd7a806a650978c7d886e618390c44e197d48598a50c491cc5271b882b1183624e3711afd132ea4aafe242b50e285631b1431557c4c189124a7624c94f14bc1f32bcfab)
(br 148
(k 8 16 0x725d2b70941e8e1ef3a88a164e25684fbc9a4fbdd6bf371d472c31244ac4a0962c539272c48ca337364bec39fee3aa24f98aabac490337598a564481a39626cd48a78a4e4589cdc7d838bb41e60f0e462560e62adcdc3de6caf79580c9c6faed2241c458f7370d4065ca4f3fc750dcbf8921255324ac4eaafd1b132a97512afc482bf892841e0faaa9b4ba44ba8ba99bee4254afd9afccb328679ea9228bb24ca27145fa79a99bccbd49960cf32bb1430ba6cb556655121d4c427254c76664996fc58fc4238f5232c764b13191cf2c58601cf907ca8586bd4fdec51e65187989de9abd47b8ba899e6488922715477842490ba32540f312b1ea2f52a89258a297689e8c0f085860f5d6372b9f6548798bb460ed0ef5303c92560e818389a55232f)
(k 9 13 0x4cb24c1d5264bc63c41548c6dca1af03ed045f865e98631a125463524a89ebc9530e841f2d361d483cd875fb2720c504995e6bf57841a117e1c491ea9256bd0c6c8f901d7a8bcf79946b72557891eb71f22c89c6c47331e20de98311f618b7a8f117e1d885e31e0f9df3657a3f1b92f532a1b52f8af58b5a5cab5435e3cca12b6c42b4733c955e64e179d89b95a58d097e199a26a66d45ea1936b55e1c9650a288db3b46d1b619591e5eebd6c47897ab3568952b33d86bd6c74e2ca903c4e3301d8982a9183b2720e6f7145e63e22f30f15eede76346208e444af317d08855e62fa9c3174411c90f0439a35496289a1af2f54219d48bc4bccbe68dcfb1066270faaf88f95e61cb778923aa093838c5b10f33177997d1839072c5bccbc2721c7b7ecc2f88f95e61c94f3c0743af9de30573426493ecd55e3b3520c6a431649c86239070633ecdccf27b12a46e4ef2733f7ecc29d48cc2b508392a4f5e364288766147658b42174a2560eb5ea5f36281d896246d0d7c5cf3))))))
(br 170
(br 152
(k 8 11 0x1b09237631a09dd56260aecc3d9589f30c49abb1d593b21f166d8a08756cac46d765ba1e8d085d27ab6f05d4c961ecb3ca91041f1bc1b19501fd898986a30a2e4e41b61ef872512cdf35d1627259334baa3aa5d84e37833a025d49d5d365760dd888e0f8dce495437de7cc1b2182762ca67886ba5a82f77b64e90c371bb11d33c9df760f89c6c86824593c46a8f9df1fddb3c31194dc6cb743d199)
(br 172
(k 8 14 0x893143a98872b36e2f6eed664bd1443e2da59b72f4b37e5e96ab33261cad88c11887c56ab36e0fcc4b25f93e83e6219acdb96e59b10aa3f3358982535e37b7636a1437c137adae1d087c5828f37a9d7547d3acc8398f104ca7e53bd2ec7e0d8f50ea991b072363d45918826ec7cdee5e21ea6e0ef0dc3e4499dd82e489b8d912a1435f36e2990f2c172147c3f12899bd54c67865d97ab743bfa90fc4e5bcef299bbc1de6e1f432c486264deec6c234f106d7c82fbd4bb4c86c7f7b8a6cbcfab)
(br 82
(k 8 14 0x2f48b1f2f4111cd8aeb07787892a360b077841951b9ee5f342872a950e081e79e1df3bc49298dcf345d799eb1cb32ccb1f9591c3f65ae70e4494ebf105d3bf54d9991de28754a9b1124a6b94bde1da2e2c8be526778dd587e4481962cb9da8b179e793a28d48a95e73cc959ee44c593a2f38b0b276ac7791645ca8f1c3175625ecc841bda92f6843d276c59b33bc0ef1da1327687ccefdc24293b6f5560d87caaf70af9264b1852a685799429daf034263acef05a2d758b93b458ced13162da0ede956329b6c6a46cfc4ea867a8bcf0c57ce5ab33cd50bd58bcf0c2cdce36a658b3ca93a962722485ced02e7a922a12d57aa99933cbbb)
(k 9 16 0x4f5558ba32d64e48a3e48a6499214307a089c821ab5fb2d0cac65a1872b94dee3a43dc7d75942cb2e425a11f8d4e18a985bf559b8892b11a38af5f9433a1670d57b24cdd9c89949890b4bbdbac3ac064a0735656371b173758aa1ee9ea2a67ae5a788788b89de3e1ee57878cf510f2d3c57791c1de67abc173d415a7ad7cf32c6788868f0fef3d6a6bf2c0fb7b8ef6795e9d9ea0fa1d5aeb13dedd9634e7a93d5539615a77b2e79d795e5d757bbc44e4af59e67b66bca154e595f7f16bdc5eaa4fc9d44999623e6f72c43ac5d9da7e1f5de08875822662e3057a99a9226dcdc0bced08532668e4e84ab1bbc30c1b13f11f7488ebc4bb8f33cbaebcb115e1cf308cbac2e61a398617378b2bd7ebdc4c2ebb522ccf2a7548b24e4cf5325ab3debc91668756d105668426764eafc47e618ba913b39b5215912131b9ef6e6296abda119a865e66f3331136f3d6a46d54d7e596e5ec599f3c6fc7a89e36a54e593b4a99ea0fe64ceec5aaee842b19d4e19bbc431f11412fc4431fcad593d433bb042491f8fc4ac8b0587f2ea56b866aa6597566e0dc83564f545aef0d1c376586e1f310dd64890e566642b06d96bb370363d421264ceec7ea40fddd5dbef1))))
(br 154
(br 152
(k 7 11 0x7c6d391463f3b53bdbac268f97ccf537c5d2cab5323f9e248c16d18d083b328654a66ac4f5dd66cb4d9a86cfcb1b7bb413df14a6246148e48f311b3bb4ddada315ce5de86508d486285b504a1549c8f88d4d264a9dbb1371b)
(br 147
(k 9 17 0xc31b4fa8ddb2348ddb1b376acd10bb0cd11274c6cc168b3433de235778e1863a6565fd583d43f569bf19ea4ed115726684ce9114b2535cebcc7e21247efc47a81ea5e6fc778a1e586211447bb4be49da3e8610f7682e595f218994b23e36248444609a396579edc4812b367ab4c6d563568dbc4d15e2c30c74cac2eb0fd42da7f5be6bcc6d66cf50dc4a87960ef13bd4646bcc0912a191299024646f6dd457b4e7a93d44128e58ca8ddb5e66f11b114293f114dc9931752748a15e7b60cca6bcc9db3d72d562867ab4ca1db558da68bcc19444a6bcf2c9da0ca451129af32ac82539eb96d35ee2fd79b4c5e7963d49ea5f165af30fef127a86c8d0f55f10f888812a6bcf6ce45f8ccbd404a09f8cf5cb6999abf19a33cb3367aaf327ae99788f507cd9b3d44166e5aaf788661f1b9433dc9142e99bdd4226bf15f246a848ebcf6d0f641295b0c4895e98fd4188487d7993b46d3fcecff51241f5113f729ec8487cbd452c68fcc7ccfc4243f1431f9eabdcfea8d1248a1f11492873d777e59969ea4f96a847967efdd5e64889afc48e862c9f891bba37b7620367e22a447d79942bc40b1981b9eba632cfc664714c3e2399cf95e7bbcdd7ef6a8eadd6a8ff1aafc41742eeaf1133f7af5fcc3e69ea1987d7d87cd79e8942d9354bee7a978bf110ca11f1367b89a479fcf517c4f9af3ad1f5fbc8544ef710a3e3df776c1b0347e6610cddc12247fbeccd7585d6665186c667e218fd1d79866131297bc66366e4c914330d8694c1321514b24298908fef1bb)
(br 107
(k 8 14 0x3e2b265224d2d625f996299269f11b3be5e22ef6583e17bb5e651a4478e88a3158f12f1bd02c3bc57d8a24ac9144999b23aa277ca3cf26d463c4b5cb9dabdc4123d221f15ecca84e49a0bc493b4dd616558ac778cc748991f224ea5665a24cd758f502f766eb1e665aed7995e26a24cc7894ba60ac788fcd765d9f12ed23a2bcc2bd39f228d798ea1b1e60f8f12c74d7b89a23096247aeef224bcc2bdf264421cae91f0366e129189d6bb10477ae70e5748fee51424d0845d1de16031f17aa1392fe24ac5d9c9331266bac5daeb2257984a1b1fddfbc4330cc8e1f9b0f44a561089489330c48f4d372244a3f761b8d899462ef265623626899b932a1266ac359b2f49b3ac755896b3236268dc4c7cb14489b4262ad56289993311332688768cc1a123db)
(br 157
(k 7 12 0x50c48362d2876d04913912211892ad127244a08912551450395d912894a6690cfc850d0b8ae240ca18ba73323a1ca246e4ed4484a27be44a676da64ed0df6d789228957a6d323c49b4ce78fac9da2b5e2268945541bde0f1049a66365da6475a14331)
(k 9 15 0x28c860886ec40a85a926aa691e6d57120c8db3f2d248259d243214bbc6c7de25bb2932cc94d0fe244d1aec87ede21f8976c6f7626d890d08bb7de51a27557e218ac9b2272e76af70bc685123a894748f50fc57743bc43657b89684a1a3db410f4821968362222c5046c64b4eec20edd8b1494ab32e768c5a1558f50d453bbcad20aaf7894210d8eda1c898291578fb5648d191a912f76dd89c83f0550c73221ca26e41f1284c250fbf3b109286b914c499b5dd89f11130a91144d956c8e58b5112c5f89238a48a3cd9135648a3c894889dde882312c88921f88e46244290c25219183bc4a5fb1444fe46c5364894451d15cd1844a1c8d5eda28920a58b4b22b92249a0cc6e4b762ed8bbe26aef2432360781e25ddedb43a12fa87ccb4daf7094911e228ff3b2432fcf77856bb1308322a13e23358b22a350edd88a59124537622450b627c469b35361ca14eb4763b68a03f469b5e629512563c405af3224ceec5ce5e2528f126543be3615a778568605aad361f1cb28c78ced5ee05a77b3c177ce95e6448f1678cd0b435d65099aa1752955650e5a19349166c4ced1ea22694a59b1d6644d168f89763f42314e68f788553acca6c489c9343325a30cc29dda8d227cc0fc2ef8da3343b6199945124c493bc2b11ec9b5d411d193a685341f32522664ef23250fd6228937f394291c90c8d8bad32ab2ee855e87bbc9f248ed8ea0b158ea379b9ea15b6c788c148cd946b1dbcf1140f751d62410d0a690a894892dd8a14d1b13d131)))))
(br 178
(br 90
(k 8 14 0x162df2c532dfdb00c21e28289357989a0e076317964f14d87e35221b143c6c62c43db26db61e2277e02c7493ac3f36a7b8da2e364ca142e2cde20eb17192d560d48db166ade9f8b3be262ed0ed0fb6a57a3bc4919e5939225ccc87343b7760e53a566e315b4c451de28838183bc56164298adca3f165c5d48564ec5aee877880315c2b7ca915e0898061641c651de561241c2c9c1304e876f0c01eeb0b9bfb64ebbb16207962353baa4ea36148d4ee08cb320ff75818a20e5b4fc991fa2edf1bb3)
(br 82
(k 9 14 0x6788b1df8605a2c1b1da1304d3dc5dcb9df765d86cbb9de13b313b4a18bc322c3f1bb3275a60ef8b2f499cb9df763467883be2c5369cd97a851f942a77627687586c5ecd7cae5162b9c9d0af4db6679a762a9cb9b2841d6da24905335250c58669da4ca6c094cd4cefcb0743bca9133f077a9dd98258b06748b65d48498b32c2c512ba52768768bc491debba1c35e6698cd54e5af319e1e397164ed278979179e1e386286a49b0ed130e41ce92330344a4fb4ed499df977636c6c06cbb3dce4e9a3621284b621cc5e593ab9162ba49d317aa65e9fed8d3b15e8eb53973652a853a25678ced142a9418b0e4822ca485e193b4261de0d95216a61244a169df9776249049da1de7e4ef030933bf2ecc1c5eb758b6216676e451a12752a2890685f88063cc6291b523ed0bf14907785e73ce778a112496c53a752b058a262a49046c1de326a57ab317bb8533c7e2264ed0701c92360b255a25652af6ed4c159c82c0b15cf92a5429d9b2e5a33dc509cc593a53bbd52a51abb06ec48d4ac482f69586c06548da139c1af)
(br 74
(k 8 14 0xa913b3c45e7964a8f1bf0b23c6bc579bf3a578617b6a4fc24cef47bb09e36211c4e5af72788c99eb5e4f127ad78e91ea2edb4b11da12a240c554ef4724499394e98629b12b2257e2ca26bc8e2c2f16664c5072beeed874223afc7e2a145a66ec33c3a90bcbcc9ead52f3a99bdb0ad16db0666eb2fdb9b00c8b54cf526ca23c6bc0c4fe76862a9331620ffa9459f8eb2c45f743b7760fc7787fb8c512b2ed1f0c4c9d64f52493d46a24c58ed1b2768993b4261633b5b7773bd1c2ec768d892419de5e4eac439188c19d3e6fbc1b06c7ecb9eba2bf23b3)
(k 9 17 0xc53b4bb06ca495129e93b56262262f7988f78340ed9928258b59eed2bd766fed97b4421294c5ce903b160ed98ed22d66067e6f1284a9bfdb18a4a57aef76a3e2c0eef5076bdbedda20a2e3ecc8b4ed0c6cc3c5dced2bdbae2c2d0cbb2748e91523bc36dd8d9bd677ed81da36cb01d98b1bb6180c4cbcbb2f917e9b1b2ee77ed886373988d8bdbb65cef01ced1761e031d22ea75a3c0880e151e8a08a3cf44ccc6edcb2ef6cbb376d9878a96da2f2c9df66af2313b517964ed9b13e676a2ebcde386564dacc0c0f1af5983fd3a4bb73cc3158ef265b66ed6fcf71bb4ccd54ced9fdd89a381f7969ea69cdaecaf1ea21877886479dfb60ea3c3104ae7156758aa1d032393aa11b4824726546c4ac1097eddb3dc1d2a9fdd9135e47abf3c1e796865e96396af238b26c3bc49031533e4a918df9421fd4af6ed5e2f51fb2e2d0c1d148a9bb106bc099b5ce5dce526e75b76862a68f1b0879603472c49e33654a6cc58bcb1169f3622c83aa33b7e4a8b33658c5d7962af4eb788a2398bc32b9da3f10d489489f922937e4da2cb18fcf22c1e29b531246a5660a2d1c475e11cbf58896a489488229b9d6478b17562dbbd3f06d4eec24a3952c121449c1fd60ef9d244de912fc4fc3553092565f86260750c460750cb112b6c8e3c4ed18a2ec4bbbf6d83a951de1454299bb2662c4c5ca2927687bb6d739bac3b394c14cef12a55e2ed6f5326be7a932bfbb45b6e7394a95d31b3f0948e2317818063f03a54a0ced6da184adb23cbb307))))
(br 90
(k 9 16 0x13db0b18b5e61b6bce748788bb50d7be583bdb61bb313cd7c81bdb5f606d1650cf34f169af9278963b6bef79859b122daa262685975131d562360999edaf3bb1b66def35f60e4779624e132876d7ae193d4bd508bcea40315d195ac58b17a4d0319cde58bcc23cb152ea3aeccded9165eab66f4cc14c85e43cb01f6eac3f51812bcc8e6f955826a3db36cbcdf99473d6f784e131242d149d6229f90c261b2104c7e4c8599dd93a51603096ac5e97d9fa3c06376601a3c1e27e21d677352a564f55d99b6c03958662b5f68e1163ec778959e265a2c7d93b3d41c412497878af5183968d2f8c5a54859d153960f1c1a509b124124946b40318a07962c944ae8579e1ef106c61af3030bd761630c3bc0c5e6330b34c3bd56bdc0b558f55d60189ea060e71de61aec2f7893d47a8e901abbc851f275a6d7587e3a4464d9992a86369b35636dd8ded81b244ccdefb7765de1899b26dddaac0e90a34215f25ee3767be05b2c0580f2d560187795af72ac850b164ac7a93a456018ac492885ef115a663d47497c4cb179878af72147c83603de76256aa7242b65de9bc53c6ac24979bc57d93a629f8b2ea4a9ad5e787162c644439522e353656a148546b077c92aad9eedf5f222d2aab4310c365ebd45490b62862f0f15efb64f10f10bc8b1e2bdc1b018f92ed47bcc8b0385e57864aa6f6c4c435d9b6ab215be36be4db54af7b3bf)
(br 98
(k 9 16 0xd56dd9b4c9e64ceddd83c4bdf2cdb2fdc334cddb96c304cc3dea098cc135d6bec198f15f377bcc0ac1f0d7a8399de1e2079c59a2b954ac676982a908ec76f2c19a768999299dbbb5e64ef5e9826cb168cad52c5e5982a335489c121ed947975601aaccb1f64ed01b2e7a90ecc434ed175998a39903bcfd97933d4754f75193eca14c9fa8d7c87ebcf6c07abbb32cbb4aef5056bdcd3f1226541c2b27680cbd4e9583afb03ec06d3075ea248575a6d8af0596bcf0f789724ed2740eacb94db4c7562e5b0d798bac22ba93ab966cf53047dd5983660991257863bc4edcb0af0c78946458b93b42555b6c3e778171f222d7e9fd542bce7a8fc47f863aa276c4c4c84a4dbd136f1284b299db33bb1b5164c82a5756048ceec99b343df03bc7e233bb21ef87993d74ca34690b623c46ef0f5cb04c6f72b1debb32c6687be1e64589f3a251a6ef4ac78afd03d426d31de65b4c1cd34314b161ea3c57a956c326d7630695864ede958f15f60a6342bc909d3e49da1eb3d48b1e7962c62c789be0989e7add856898a25716224ad764f86bcebc08972cda7883bead762f90f3156da4ae8af5af0ad3bf7a9866d2672caf5184b973627ae5ddaf31639658cf10a32258937044dd39b00c56272778af77d1831076fd5af727891f762ae77946cbdde28ead763a4ab9da0e51b0ccbbb5e7bc46e94f12c4a3464ad791a95c32b2be778065ee57a7a8ff276ce900c7e0f361b4fc998f0845f667464ed47a8c9c129fa8f78dd89982af4f34f12672ca357891950713b4af7eac7a8130ef2c50b3be8c139b2c55b7651b7eaf6c098fc4f59cf46dfbb10a6f59df46dfdb558a3dea46af7cbb3cf)
(br 82
(br 150
(k 9 15 0x28e7a87a8a6558261b3f29cf3bb113363ccc122694398d165a2c1bd2f49eafc4d1a307f3d706c47893d5768532479e9858cdb6962419507457a24d8ad645cb162c8561ee599b1ca4ef106549e7a28b02d640b1586b363a8e67ae589ddf21d386549674c1c44a08a6a3392493cd6459c30af4c77856298cc728c3890aec53a0e08912fc582352c8ef1e22e52980c952b1167e2b2c45c789be45124cf5d31b5ea0f7459a23f22dfbc899b03164ae7a81d033779594e798798729b23537b849b1ca0e951947620f9615a7a8b92c95849039bcf1a36215e7857bdc6f4d7b9a25898251248192aa60f32b9b27453959e64da562c39469ab361182e592b9ea1e61cab4d1a52c66f3ca92962454a48fc4ca82549fd891a3ad49c83e59aa0dd88799aa3e4788251147784e2c51249524a4aa2ec4599d254e4ac49124723bc2f0c49208390bc3092cf0b19e58a91de62a9552367e6ab3c6d50e1a9ddaf3)
(k 9 16 0x1a2078a79aeb379952999e26c8f1deb76d307cd98dea0b1e2b365af707889d0f13922c176386bd4c50f31981e337b6d328d3bc3f23ef54250aa47ca34ed0d83ef90fc60ded1eddd97a0968c7f77560daecd96dd1d98d51e2db0b29b07cb077aac3766d328c1deab0dd9895ab1fc478d18376673b23647893becda73a55c4af703c68cd56db2eac5944e1af50dbc1235b78b46165534a549427f92dbbb0ad28c48e45152ce9591216bbc35e7bc40b159173bc9e23a4664d8ac9de3943be8c51a293c4bda315b2c7a05a2ac9621ce582bb1a3410ad4c7c9d459b756b314429248c6c53a7fb2ccb3b22339a30727e96b565e96246ad4e72c9da3c68ccb1cd9ef51d4412c9462bb21c989470a0e770e595655ca9628f61ac93bca31636a5420d8acd19568b1ea2ce98389d6596a7266ad597fbc912bab03ef2e8c1d233c3deabd41de53276a2c739b6bb0c66c8f8b132ecdb4daae8e778bd1de2f5d4373b4ab9de56277d1946bb4bb11ae5dea23d145e9cac8ad8f411154c7cb14f12162c60898798ea06289d4ae6cb1178b1bf215ce8722fc19e2166c439c19ea18edd1856d8958921df47564efb327788a39a31fddaeb0c4720acc47362892f7b648fb15926512589ca984a09ced1086539b1511f48958b6965669208a8cbd51bf12769a9631e51ac94766820ebe428d690a68e59a2629642c573c46d32e77edd88ea0b16396578229a8ca33e66a8db5a20944b383b256a446d1f5c1cb9b314b1cb8b3450a099f88aa626e7ae5dd8b20ba572b6269892574a4ed6e1af3cf))
(br 74
(k 9 16 0x599759639665af4a1b54299782458b3464ad9946b375d927a964391e946acabb369ce93d536cb89df2ada6448f36d9b63bc9da3c4d94493a891b22d963c77c1e64eb4c7883df8ab14d363ec8b68912d11df3d4ab598def87981ebbdc595486259b1166267ae58364acf5d3af0778152b058f114aea36e28728bb1cb04a1da36130f93d47267765de98dbb93166c52b696517962c9b433130fe2c99dbbb07f16dbc3df1d49e74a15a79a2f249b1c87231d1296a45559072da52d48ea89599f2448f545e58361f89a2eec8b0f90f31e204c892b8bc3af225522a4ccac339b26c9ba926d524f165ef32788f99f33b49da1d23d49e29b1307f621f2274af0e2efd799163ad18b28b0c5d4956dc4d5913864f52a4b22c83e582ccf5cb61cf92768788f522423b18b0573a44ebc6f9798ef1799b6a6196733b4ac460e659bfb624c59795617ed8ddfaf5)
(br 66
(k 9 15 0x3150922a32498742896d28d96d3224fc70ea4cb4d9fbd5e1fdf86b9f563d49d6256fd0cbf1de1c8bc873bf6c1f112dbcb1347e094ae270f78846b50ac37624eb15d583e0b30d565623ec50c7491eab9de5aede78b94311a7787499f96218f161d78423f13f0d8a2391a964acdb65a18863523bf8b36c2bc322c3c4b551ed947964f11f8ea9d2bc3de215954a36d187a26251ac8623f0d90c512b8bcf2543d42c9590f2d86218f1af36c3bc559f8d87e174c5f4fc421110749aa193a43153964eef12362e75962a6678ef2bbf9da05f4658cde783d53c448e78bf6efc4de78563c6bc2a62cfc5e24b3c9e37e5786261d44c461e2548a1d12a725ab3e46d21c5952262a4da7e1fdbbb0592b9da031bbc873b43d67a879b6f2c51ab4ad5ee51a6e7ae5875a3db3174c594c87f4a5186d3fc952cf518b5217cceddd90a8d10654c58b4e8bb3f27582574224904418b2a5b52b5a1a912bb3fa5c3de25dae45eedbb16195ab12445eedbb1a3113bc6ed86da5c963b61ccd8c141a361ca946bb2c4ac46b22893b723157536c365d889d529fb2eee2f3c5927a975cf31b5364ed6ad49672c36ced2a4d99eba20f3590a59da7f760f91e33e49eacf0f11ea224fc36249588c4c1b449125615b650c47175e369649b8b0f534ca328db43f17f5b1a92ce583c67b8392b17cd88d2b2c5527e6981c5af72ec9e33b4b18b14c3ac06263e41ea3cc56aa4ac8b15ef109e1dfaf3)
(k 8 12 0x36cdb1de0977780e8e723c7692c5818bf9ce08ce90c6768da128e8db31c50957f537654976cf31224a54c4c530f3079cd8bf5d63d41ce5687c879cef134c549038b186cf1de5dcefdb2f33dbbc5113178d8af1b0c4bb9de8a26f6c2123c6e76a091e4ccd8ba9db3bc4ced8d9c8f82567dd8a90b0ddf93d5761f32c620f38b0b2758dd7a1916db314dd71f96077ced05edd73bf6e8c1b2162ca154e5d78cb9da13bf23))))))))))
(br 103
(br 148
(br 76
(k 9 16 0x450c7778754595eeb0c43c891494c19eed6ef57a28a12b590638e1591263bbd66ba6dc45929be6215676998919da6fd9882258b2b276a9856db2a463bbd676e276b739889a3a873626256188894c989599e3aed074621ea57aa777923b62ea762c250e8c54cdda5da5eedb1ccc9d2f70fbc01110eeeb0fd7683e2c8dc70d4f3bbcad9c4913b4ad644e95964331fd4acc749d24937e4475508d6ad911f6671c9da4ccefdb0adae4ed78578fbbc911f93a4766622e29924ce689235254a671c2b488077798299b3312343f274c49933d4ced35f7793a3f11d98e882310d5345feca7441cf394487215b119eaf5ea1f5777e5987ae7abd789f8bd5bb40647160e5d87a8b20b988023eacee5db01c4d3eac8ce8a008e4c71c8d11a395e2de61fcff5ddf89b8e33a675e2c46a69bead9d3555b62c5b337194c16b628c58d32d89baa19d266ec9b07983949a11184a0e060a872a931128b8a107532451ace104e44a46ab6c4af1cd911afc54c750e6751aba03a85222eceb39128d2c645163aceea98a0cb28d6fa66b1e345d66cecceb825189f8239de24838194c18d886a034ef072b22d3acf9e3e9127d1d574af1247543efd9224fc471a0c8c4152545b72c4f25eb0cec9128dc72751a023eaed6252c4a48ea20a288a8b8d25af27)
(br 166
(k 9 16 0x1164599d76813bbc1c988a6c18b071bbf1c8ccd0a491312303a381a31d344d034e46a0f1626b77ac89e27975e3809ddf6e1a83918b2911d41d1c0c8d058cf8e246778c107035e24485d6636e5183918d1a32658eb21cac62cac37cce62071de038181a212313cb213c346a633bd1c3c4e83846de244a476d14676f9639a20ac48a319db30bf8d488182b675e20940c5658b382903244ad7883c59f8060f22cb2165891859cb22ebc46b9ccb176d788f7580f3128c8c778fab9bb22cc545036345a46994e4031f8aca3492b48a623be24b9194fb623cc48ca0d278f2333a22188a6566494c5258a2d1ba9228b22d3bc54c345d781e518ef4ef31253059a89196ba4d918b2d7bd189e3ed9c8b58659d08c9df961cb0c0d3c9146922578e19e76ccb9588bb3a89105863f258b0727177329d17bb5c4f4633899d127264523d45d7bc47d6fedac89151b788ea25273e24c9bc68f4413d1eda28fbc6244a451c4eda302d3b72c9c9d48af12bd46cbd74f2649a449652246af224ea9931c733)
(br 66
(k 9 16 0x722ce2cac2b0f0e48e2462cac0c5e8e84b167e46a448d25186823f0acd6749c6b0a54c2e93113474469c9351316566eb225a2bc51c9d3aa249d4686339e7b8ea9d5def11333a45ae9d49945c6ec8727529174fa4fc30fa6ad64e208dc5308ef5663a1a8b5866eb374f2253a4ea2594ea208dd3c1bce9d6cc9d48de938725326a262c0c4cce9bc43a0e93b6ea41d188cd8d375ce93de91a488ed99feb93bc5d236578c5959661d13dd788fa6e238b08d3c0c3707ab6d663a4e9893ac5e2128fb030fabc4ae2cfc6598982bc43efc5f253074315d2dd648a2d7895856dd635aed78a391279264745895c59323a9ba78191a468971445b2c49523f58d751525d0d637648d3a94b0c7d82553224ea063aac4af7b875532c68eec356b2713c564ca8c5612a9ef70c6ec3f1c530e53a4e989591c8911c742e9c34f1362c0c22476a49d159884b167e4e9869e14b0f1c58ce8fc626a49d51de9128d8b27af)
(br 156
(k 8 12 0x9ea293918e551caa45c8cc748932ad23470dd325eb6c3a8e4c71c5c56a39ae0b375b82e0bc723132ceb7245328f3bc47246df779985d68b230b9be2676f5c3298dbeef3f07ddb2249d995f65ea8e6736c994733af15f932a32653c391291932913329e397ad1245338e119e4ad331fef137791489df29eddb879324cec8bb421f8a9de8cabd3f124a63f284f2cebc4ad3e95b7a672b53291170eb42bd432c49d54f1c7d266247d079c9a23775225424b6e4e9249d25af27)
(br 56
(k 9 15 0x6bc583b8e2f163aed6ef04431390bb4c54c5cb10ba38678b31c111d5dadde449be6846f39f61aaf14d225f79b8fbc5c4d4703012171ea2eb074ac2f6622567afbbcfc1704b3a5bb4319de8e1e2779c84489146bf57691a3914dd764bdc3c70eabdfd25eaf9a8d33b24c9770c51959feb822ec8f5234ea3f1895e244ebdb9381222c3a560fb30949c1d0fbf649c1eb94bd1705d461b818fc470fdf07f464498a7e0f1ea0e8c77c032249d78db8de28b5e22eb5b918ce1723ced2a4fc9d4597c99ad5dea1fadcdc5d62b393ebcf519c48988b88a25376878b731345aeb71d172df779f96e5d60f0b918626399c9efae39c313eaeb0a17d22e38fbaf3bc9dac8b6ef118ea8e244ea626b8e9645c5d639072b75d646172381833bef0c6b51c17230f19c6b62db9bc44e8ed9b6f5cfc8b35962c53a9af1c75265aedc45a649dd5dea4e9d4d6bad8e45b3eb93ef7)
(k 9 15 0x279a21ebdc5cd91fb393b4663f07a389e794582eb3675e237ca393b4064eddca3f1711c2ebc6bcde2372f102e3a4cc37c0f788454ddde7e17fb76ef11d513be5e21f6e1faf78bd39d90243a9a45d8b145ee2922298ea6947136e448b7de24eaf1d13ea2ebc12ce93a3a0e89daa64f5226778ac81a2c8bac740c47660dc0d3c9d19c6e06449189e2f5c54966249a752f67431f64e462ebcea26649d2757bd65f4bd579b2b9d709a892bc78b04a4e2768fc9ea4d78b53defbac1c8a4391a8185a3a9886a068e2e2459d7e2459d788ce0348845df2dcc677a3878b291094328a0e89433522658e2e0f17777989996e22eef2f5522e6c89491b3032258d44a283225a9033f3758fcdd628d1776953bbc595d78e6ed03c7ebac45c711553bbedc4c8a1b70f310c6a45c8c66c6a446cb1635123472c893ea286253465f114c8e38c7609e94689312846463e891496dc2f57593c3491519e8fb4c47de1d1917b3b4cc31232f4462f4344bb9c1911aeb030f98557a5eae90957bb0c2c488686a5d5b98852451912cefd7276b))))))
(br 154
(br 82
(br 76
(k 8 14 0x2649b75449acbd1f5438ea9bb164628554acc9de1e48376895e332fac50a6c355d2ea42d2ea84297a1d66cef20dda2664a9449ac1d25a54505922c4d28d654916ed13338632894650e9221d4ded99a9bd145214852dcc839db078ddc887c6871c250cac86522c885637a51b2bcd8e1f464de6543661fa450a1fb29d6a6c449035220cbef03774d0abcb18511932b66da146b2de390ba28a579d41eaa1dd20ba24dd0f1b107acf7359f8ea1d58ad819b11246fb6475263a646b67094826e60d7de90a54b0475852456c75a15e650e3805b137b38d)
(k 9 16 0xdcfa4e7478f90dc758b2c71e64ef1144f6c8d159633615a7786e9bdefbac22d19531a3c447d8a373c68d88a9a345115a24376fb4a551a6cdb0ac7abcf7591e2cd1aa47895a64d1e78175b11677946371e85962a323bb3d6159143122aeb2871ca1058f3361ef2b371de5e89df4a8a11694a566cc9e8265a1ec681a4d86e169de468dcadf68627add41da1ce119b8793727398cd86e4508a3199bb264bd379b0b1464e56efdb459de0243a3940663e1958ef89234172b277cd96c7de3ef11cef0666c235b1f788cb617bac1700a633bc164ef05cd91ab63c4410b8642f7db9de4f50b2f463363bc231242c564ce597b3648a656f3c5883c758cca550e183d9931df4533bc60decd96eece41de0b4d96c5bc516f3d76529f4450b1f4b232a86cd52569b2a50ab762069e4b1192851b52ea4daf40d24858ca85036f4ae24449ce068fca6565eb069167791ab6509d415af31991a1afdba257aa54c9b448b6ea8a03cf77958768ccdf7588d15c485948d2e295253277a28dec4a91b8168aea3c4455e8dd3bc1ca42e187e06565eb1e6c778c7532158fa246a7795f3656ada2e794a2ea98db48d2952ea8a164674a6e50912a1752ee8942a5c3bb252cc7d0c57b825e8c73664d9266ed9b5a468f89a3761e8c706840eb46cc58a34645e67a449287c512628a0c5f48b7b460f79f83ab61a84c8c129fd284b7a68a66b431228a5d6a4893646cc6e18a43a9ebed08d95ebe9125246a2d188aa1a9c76b))
(br 152
(k 8 13 0x5e66b131358a6e084c4451ccef277e584a395b231ac751737b963966e09a6e8a23cef27a962755e6cfcb23162295911ad6375c6a68524a6eb20ba899628d1d2b030ea8a48e781303cb0122e6790a4a26b6128748ddde234745dac1d2c44c6ef1d0fb3d44e738b11d2c44c0c018989a39378979cf51de6bc32b3f36cd646a77a382533e7b2c251cad9184bce79ea4f5036195878722c48775862450f0c4549643a8231215de142ea622e1287de020ed0f0bb63bbc75588b98932b21d65c748c13189521d5da128ea622e1893499b1973f24532a92c8b13aeef3116475312c47576862ba41d6c44cdde32d8988b94bb4765c35802ad7558988ea3a2e56629ae568499ab26bb044c1931b1371b)
(br 147
(k 9 16 0x2d128aa7e23036468a1f8dc24af1d05a4a2ff6464451f8bbd4c6e4f5292bd3bc6c4c2986c4c4a12ad864242b0c8ea68522d8d84a461296db611e38485629130327e5b118eb585b5d60d9faef10dc2fb6619371c1b2983474e4311188a1f88c943f1b88e585e67fb6094fcacdde130fc63b6363779f84a0976c8e24f2d62eb0276c8d6b23764e41306c049de0d89929460fb2da8c789b7b30a29b6c3fcb03c3a566d8dc49966d8f15f1910ad95345f5c324489132476cd9de23c47eb964494c12c2df1ddbba504a1a0456c845d9b9183bd1ca61962e5b1589856a30b8e8bb1315989f88e372842bd50ac85648d1c8d48e3a128842523450fcb64f5372357bcac4c0c15aeb0ff788baf779762615e3878257ea590083a8d172ce3db16c6e590e914a131c700463bbc3f1897e6e2636ea118ea1d2b0788d12b9ee44dd97cdac85cb0adae21478cf7235ac0903e372d7b87e3317987cf79b4f448d48bf16e8be51b973e77788965d2865d2a8d341dea32d850363c42f31b2de18ce9de6bcb8d0fd46bdecd0fe343f1d7513214d35d9acb7a20f13abf123467978e2f99897c644f26bb773425198366e1046c6eb60d91c688e8968c289acd7505a62cbb762329055a42994451bb10261d8d2cb58191d3999)
(br 107
(k 8 16 0x4c89810ed832219b1de0b1b736266e0fbd6cd7b64642a445d6391b30a9144894d62648a17778914d4d9af6e94890adf6c48503a7a7332661b97b36158f8b068412ba9f6c417158d642e8eef196dee48af337db215221992ef1274913bacd6cf13a507a858999031d5321368913a55891213993309522971ac520da11ae648c0e5f4c3dde128c4a694a567cd8eb423a9f6c4b135cc958794a50a646e44ac437990f8d0ce3db1d5423ea86c48519cce3866b1226945dd2ac64485a12156332261aca5b1311f79a9625298894cc011291eef1b)
(k 9 17 0x12e51c895a8951ba83d9ea245121ebc455034f48491449f4ce94d160c68131ab58463d3944cc825149b91c2f71bed8ebbbc8cbde251307a8dc4d8efdde109580525133f1ac264ef47077b3c756b2c6ec8c4d13478932a109b590b9e561e3a9a61bfe725d43be5b277b0cfcf6338f6c75529f9c49c90cd8eef224ea3ecba844c6ca3509bbcfb6262a14a3629ccc89b4d1f77e94cc75119124d2b0ad2250a25d47d44cc8bda560f28533bbc914c8b8dec46ca1488ca85b121436399933c737c2628d2eea658fb774a0d5ae648c7d1f5351209975acac2244d1c0ef21372ed3246bbca12846eea6ef06fb6bc4ddedb1b8ea26434a118dcd63944cc8d809ba856fcc3c1acb7b6130f5e23cdef2644a3e8ddd484fc91509123e8dce6947d449b2a3639ccc99de988ea56a177790a263ae4ae4192c46c1b6592c89bc4268d2146c2332569f4ca51ba8d9a551c284619d281918b77852331889d883b7636588a47eb8a4b22365f8b2c7eaa369ee922a3d507784a127546d6946d334d46636251b671624d946889a5d3668eb47724290a3135d3beec6ccd6b3652e7f1bb8999db113366689a179edc2d1d88aa1f8e6cd9b2cda38d1359a08b64d9b1850c49afa6f8d99b35d18461baf08f4e24a365a51b70a6ba35ac851b2958b1333a247abccd975189a42a4625734a57a8e342aa0862d64bc4ccde9325b235329723265366e29a348e44ac4dc9128d976299230326465d8a385bb1230f2449b5dcc93285266ec99cbb133c745)))))
(br 166
(br 88
(k 9 15 0x3aa6461c4a66945ee4293d88bb9d186bdcc52293d890b323e83d44f4a99266c4f898218abcc9c456730d1e9778ac976b928dae47a157999ec45dd29373228df53362b3b62b674dde12d1d88c14706d9c2527a5294a35d9c97637324d9bbec49d57a8e949d3068e65649d47a342f713cea3cdb64d1d8936af2268e9447ceaee651744ad5197e9b19eec2f161e5aecf8885cb4de888fb74a09c8d5f1a1b611bb892e46273322bd761cd1e89767c4855daff6ec53c448d6390d07ab6c6c8b4a518ae64a357c6ac460cd94b468f5d9762668f6dbc57d912396728d86bdd1c5ee9b23c7a8cebbde230e75769ebc46cb393b362f90741a7d3912d19a29baf03ecbc72d1e67bb1ac72255de19388f9d57ebde8891151f5a568a68dd461d6abe34ad2ed7273324788b465d86cc53999b1c7)
(br 76
(k 8 13 0x30cac1f3a4ecd8258b122625657a983d4255e6bbc9da578987ebb8b08f6d9c4ed57976b37d6bc4254da28ceafd519cd15e66bc3272ec9dd10c4c30e9a8e56485b319b7c43d5821c9388c892b8b07a536c8956986afbd271a34a5fae6755f164dabd14be6ad4eae447ceab746ce340e45e6d7874a31f0d3772ad2442b9d13a4ec739b30e4075d2b5e455cd07506ee645b6ef17ba6c4c3290a8ba22bf0d769bbd0c5649c579593bd5ebbc2695b384a2f5dea5e667579387247b749584a460e9049c1e2cd12ec9dae4c83976cfb66f500cbb579932dd215cef07124396993a2db1664bbad5e6329f43a0e7e6997c882ad5e6564e4cebd988f15c88592b22e358a3999c7b1)
(br 70
(k 9 15 0xad1648a24c3994f07a89a264ed231753d7793bc31a30ba726dd8d993b864482b337609916067e0962c890d2241b7a8d0f6c4891ccc919628f22f0c9d4cd995946a6ce119a218d186b76c34f30d32b245846ea47aec9d5db0e2e94cb3aa36cc15c5d889e30d3ce4279cd8a266578966619a8c47e1a959328b2329b383826110adac8b251f5d461aee241d3eba9e8b26b0347da34dba936a38937792988d62516c6b9de12a77ae5dea4db0c08ceda34f28c0d6b08aeb33a2982915d8ba539d19d23625ea2cdb24766cc46c5e194b77323172c62628c58dd129832fb7a3e8a6ce8d36724e1831a60aedd68c56bacd97256c4cc9463119546725da791e22d19194c992bb1c7113b6128e49b9648b592289bb2f66c8f3367536ea429f4b34f3291e50ba2c3b10d6cba3618a3cb6dd984f371a4ef5ef007463eddb0dac7d469c93bc4442956ed869b899947)
(br 160
(k 8 12 0x13a0e9e6389d5927532bc58ebb459cc89a418b072b09dcb1331cb2568e2649952a2e893c4b62ea654a2603ef1bd2c4099281d672b0944d449583d2abc1e8184c5733162fcbb3a45d89165bb90268333667e5cb048b5d1140e3917496c45eaed78d38dad13c623c88b62223f166c490a0ea262d764a07781e2c490b194f2565b5d9c91260c6b5d286a411831a476287e419d11335b2d658c4982c72ed724f3b32f6c6f9b78b14b38d399927)
(br 94
(k 8 15 0xaf52962d64ca972c9db76518d6bf5dd2a64bb5199ec76c9d4da9479992647d136dd884a8d2750b625dcc8d6dba545d12bcb157eb96299472959c09b2cd668ad93257469b1a2b69baf03b32532648fa3764e128d45f26b16ebc9c275e25deb99d14a32e97645a5276649929d898de88ac100e26dbbb5c9221cd2de9a25fdcabe349d9909d25030948c25130ac9d4c88a247d392bc949c0300d7791e9b4eabc9d78996bb6701d25030944c8f52abcac1ec62c1290baa3590d28259d64ae5d4ad1face98a721e916cb2dcee893b731a6596c8b5d07422820e9c91ad7320cf166b22cae7a8b66b2757e84fbcc7d14d283a7d390af26768729922c3a564ea2f2c8b6b032152299dbb1b3)
(k 9 17 0x252298ac1a309f3b429d507516745ce388ba336519a33a44b466c2f19d1f53baa215dbd0a4d627c5947a2531363bc6b15beb1ae768c18b1e6478fb6645a6cd6ba4799da06bc40d22da3123eb59364a423062cb24ed9ea9366b03be24951694a30eb14471126cbb275067687a6528db2299dbaa72228ac65dda3b15ac9d56872a3bb899918ed95ed192366628654a31e6ee4a3b3579c946ad7515b7251e89298aaf2e5336627a8d9b7b3a2968c3f14563af6be26348f2cca4a609c58b68b22cac729361f1a502df45222a98ce1315c5ce12b4d93596d37321ca3df40b0999ca44e95c598ea64da799f4528b298ba516539eb3841de3599e778c75345958e51f2088e51e44846143d2390936cb1c91a22924cb38228b2b112398b1d7458e57dea9ced072c5a3074bd639c91e3c999b13a7d394db4ca54e95c58f32744a0962c9dcb295aecc8b6384a0f1e659f44929094d68b464ea35475e1c894b2d114ef66c0c910739716bb27683a390e67796d7b862a7465e9464fcb9bdbb1))))))
(br 160
(br 139
(k 8 15 0x56471042e5d3f077878565d5d998035e21f9f4352387cb841271feb838bcc3bc8532ed866c55d0a97232e391b1e5d82c57ae4e0dc8ebcc9e171788828b5deb938ba650b9f88e970f0aca927ce95d99ce888355d0c45cb3790bbae826f12e998aa0f294744119d4dd88bdb105b64e1d21441270dc54ac6522d4865a9c5b11b234bd41d2c9e51a4ec7af10743f671645c0087a3ef8c99d6ed115bac5012497aa9d9d76b22cde37a9705cd7be1f12f6e75cadc7892f4dbbb2751b8218d49ba8d548624fc5d9116fe29e33a59a2f64596f1c117addc796262ac836621f86c765c792c81e334f05c66624f146924777c9d2c4caa9012740093b28f4dcbb54a487c41da906ecf675c555d8cb6289c739)
(br 133
(k 9 15 0xb66b298bc49e2645b1ccb6d98ebc573a7a81ef251cc5916163bc8b07371bbc779aca52e9072b43b7a03b1c261db337c813bcc9d58af1a92b276b2cd60e95a38ba5cb04746f3276abce476f4d71c85b0327696c574a2657afc76a44e9378b5818d65ba54502509674af3358251d070317ac1cc1df5793b49d1c83df9593a412d7afc1c4e2cfc374eb0e4927bc9d290720e2fd9c33df1073f13a7bcde2c1bce97f62638decc372497a76c5e25de0620fed1357f4b5226276f467a923d5b663a2a4dca9fea129526f7c4bf56ed8ceaf5fd2a28d8562ef057537e8f5e222e9435a10e6a51e52efb38d6df47a389f8e1e4eab4b157a95145e6db1b8bdebcde60fc732f5ea49e66116948b35d0963522f6758250af74e3cb932d83664e9ac651257eae50956233359ef0d47e5352095b3525f3bd305b3a343ae04b0b6212eca24893598273521296d135b8e449167212a24723c420a258a5645858384ac52a57b623f1891baf27)
(br 145
(k 8 15 0x3ef1523af226aee14668f8ef134597526de284fa7120fb2f35db283517159128e04e2c8922b587c6ec5f645af11e27f7378e8acc8942d4915799f88b11044723c4671cdd8166f90d472bccac1c9c1d1c9166b21579839779522b670745c5e685224562e4e362f511f7893c4e675e2c9a70a0ac8f624d274e5f4471b97881e62ea0e745963c9d21de0b9128e1e5f3143761e37a45599f8bcc3f672f5662e371b378a84cf7cd104d52455e6136a48a3c41591d79877952db458ea260e061f83c4ea561e68a7465a9228d93e454cf92b274ed95236672e2e8bcf2cd1599596ca964836d3d117986dd4d16db4d347e22b69d8c284a1d0ac6e2631315a77a1bac9b68b124f932c4c1bdb97bf)
(k 9 14 0x18e3a6498d698ead35f7998f7c5b639a909e665486e36de7fb4a92fd79953ae5fb7c3fd71f259aa779819722a5697f520cebd7ed7d1c92a57a4f0fecce6745ee8865e8b0676cc1d0f59a87ec9cb165b6c91ce0d4cb86e0c99856104ac6c1e1299ac8c1c70fecc35591306c3f170fc9447cf30e424ccc40f19a7d080b98e66620ba7d09ae03ac9a69eb39d4b8ce5913856171989d788072b364e4abae4ed78d99d096e65cc7ad1f98352b5937ee4353913dd4c766bed0deae97ccc713cf33f7b14247c48560b1eb45eebabc5eb29c8faad60a38725ea47af10f8ebabff78bdcd15ea4f72fd8f8b3af104ebd9e63e35e2c8742539bfbe62ea157fa73a23b6469c2a3d78839d145d790afde42e9e3966c72174f5e843de25172d1bd2cf34b3c579448bd2b0c574b3c175056ea18ceb2cb80db79af8b242527853272c5fc2df360ce9b669df11f92157a90a4d13ce14b5f8b2e2407e6f7eaf858ba9b1))))
(br 88
(k 9 15 0x345aebf6387c55e65e895f8e4dabcafd79ea1165cde35e4f14f7d7defbac4ef9e6578af2d362f72d2eaf6bafc9958e3eeb18b8e18afcad365e8b245976398f7f96b9c78932bd1163c97d71171cbd58dfb5862af04b5fbbc6b57e38d976358f32ecbfb1529963ccb15298e892ed71ad14625fb5cbf6b98ef3bd32d76469974a65d8df8bbb1d7a93f2e4af4bd48d163d784ec7bb13d8f724bb1ea724bb26d537c46b5de491e725d9387daf09e84af9b5dbd0f8aa4d122cba6c3e29d2344789583fde2131b378915ac508989e79d7826076f77eecbe6358f511778952d1131f53efe941cb165d3607acbeb9738e1bb64c55eef89e1350aa75cb92f4e71eee64a95d9a37e22b5c1e37ebdc6742982971b34552525d9ba644ca94d9337614d793952c11f6bcc1bf266ed3c755d942bb1b228dc655dcce3d8af10d1c1a5306c4b1a12f46b46d8d493d4b12c915798679de13ced1e234579ef86e995886fbdcb11e3af462f76eb345798bdc7895a22cc95ac5265a3534a2f7152ea899eb7b9651af4371d46ec75e5cdd662ac478982363aefcd8ea2651c58a29728999a31d66d7997aa92f5731a4ed22a3d2f623c40f4da5c6c456bc72f41b5cd88451b992f112236549beb8ea3397acce3872750bb437a096b6977eec7d25d1a35a446f4a54d88d9529725e9478837a5bbbfdb)
(br 172
(k 9 14 0xa4c462d1aa514a35994753aa25d528a5caa47417099886b315dbd2fd765dd490b6647afd2e0f1359bf76bc43c44de92f165fd484b66425c8cb52b3d52458a89226ecd68b4a0caa5163e9891e6bd9b5946976bc4cc88a1896ecc4754dd8a95e796119839622acd9d7888a8b2d81c9969af30c4b63c65ca92a5ac3c445d4dddf9764ca28bf8526594eb53af6245ae4234efb3226ec670393dc0f3bc3931677d18ea07245af2c23d89d6ee3cb14ca8596589d45dbaa356e8c5493dc527225b1359a2eb67ae27693713325c913464c87343167ef54ddd8942252a562c53932d1ed656c4c68be35a1cb758bcc620e5e81b1a3c68ca3bb2a57b36eb8e4e4da5ca94d9528a2b65c31a154a6ef41fd4a84c79bd575134ea3722445df1d65e6c5e242d49648935a2df85322df8ce37dfbb01791df094eb1f674a26d8e72628dc8f6705c7e37df1154229d4e383fb35082e41a9d7bb0aa41bb8999284d935d4a2cb99b2941aa688c6f537e3a9aece34b9296ec5e6be654af52a43f18965798bcc62c137b38f37688d1e20e2c8b95231304fc46ce46a44defc3117b84907279ce1885c6e3bc170f2a51b7e174ce4e469bc5953778e548458248e998b7e0e8ba63665b0c46ba923062ca6f2e12299a9244e6ecbb236a6fc914cd9875a997d7b11b)
(br 82
(k 9 16 0xb32c48e5eb760edcb32c9d2a6c4130e4dccf7b760daec9965b2579976bac2b37b3d71624d8ac9d1bbdaf1e62751b7a14a86c46bd713bbd4b19ea60aa47897ac12853322d62eb14a9b13a83c797a6291a3c6c49e258af30f1cb9b2768398b27695a778ef27a8ac6c9da25104ac9d0c49362360e6899403ce98ad7326c89d5d6b62de8918b4ef22c6e564eb5d8b393a45b641d68b5cc89e5d1bad19d6b8d1aa364ccf16596c8d6bb134542a975d7b319b16be2448e67a872459da458946c6b0f90e5b33b48b1b9929532449294a6f7a3ca146b1f21182e7a9533b49b376a46ec44ea15436250de8722245c01671acfc5dcb2a678878ced1fbb15523e4599c93b523733af765d852d66888e49449aac5329cd8977733246b148db111d1a7d5eb062c42d8996eb6619e64a7774216ec4ea6cc7933775202eeb5246a66e41b2e9d6ee6f1c66d484b423346cbcd7666a2e493a3eaede93d436a9052333a15d0916bd9bb1224251583cf75af322c7889d2b09513160b0722d43760949272228093a3a3aa74ac6e948b2cd16bcc8b2f5173d4bd45ced1e254af42575629733a5eb1ec512362e58eb323ef46c160f12b4583c6d7af1)
(k 9 15 0xd77e44dd8b1cb14bbf7623523637f1665aecb16b989765fd881bbfa545d132c8b9728c67bb65ef83d4b11b0f100daefcbb65a845ef63af7a5d88d5e79669cb8370a48a434a159ae3467078bf165d8df9765d97bd897733af520ef2c4dc1d17276a38ea14b75d88adb1d39711abcc036b1d46f7c8b0b93a45d89bdf9a254eab246bbd0bb7622b5cc9325b1972c9db766b2650a3763af6652abcb1bb136d3a54c97ecbb1162a5af5fa2e88dfbf5d936bdc9da3d4bf2fe9537bc4cb4d96376266594caf5ee4ed1ea57aff788b1af5f86f76266204ec4cda545bd3457e65afd7b8bf9da3d415d7a6c99bb2ed977fbc4974c9aa0dc6ac42b5dd2d7976cb3a83c6341b1bd8df89d489d66d880e1e24e9ac0ef452ce80307b12c5ac3c704b165e9889a54687dd134679a6c528d8f1b1af13a39a926ef44ee580e6b9e21e3637e2159c85af2157f629908c85afbdbb8b25d42549a2a1bd64ba98237d1744be37260d7a84bf6bd4c680d898742e18aeceb14170edd92246b177cc1189175dae6446929962e0eaed74d64e8fd6eefe942b11916361f88d91c2fbd41d188392260b25d65c14ae8530ace07c58236260da28c4d3608eeb9528dbfb1b35e25fb2c5fd8996bf45d11ac5e2af24546bde768d61b1ea33a97788b197dde0d8acc46b65a2de89d972952e03c7e584abd37489cb0f10dd8d7c58f3))))))))
(br 139
(br 94
(br 154
(k 9 16 0x628e5f4cd529467d04d461ea5c55d1ad622f73ea48f4830a60b64d94b9c83a0ef03c3bd6c5cf45eec1417533417751c866411b550c4ca85374827d078c2b58bb112ed0a376235832823598ba92248af71747aa196a65375f50a2e9550a3e83ec46c1117cf340f24daae9bb0ad62d6c54666908a4cd2aa094662ea28d7bbf98aa1f121accfbbc6e2eac48c364287a1ed98a851f50a0c8c46ec4cd1bbd3b445ae188349e141113aeb599a9720ba9965ee32d747a90a91db430ab462fcc2b16ed2f13a28a4f51142eb60e83bd04ac3d188ca0c96c912095eeb092912b1decf11b134418904d71d853e2106177c5d046176441315245d311f49f05ac310c5d449229823731b11b174ca1f328f44c4ab3586c74e4293050a62276ed9ac0fb11545c750ecc66a29044149162320798811198509d04230b8463185496b1240bb29e4ab76328ca9241b11b1626b988023129451e594130c8f2626aea005945db29d49c651d1d4c4e455068db291c924ea551d1b70ab119a28c50ea433ae994aa42815a35d17505ac3e938f21932cf4746cbe98aba55313905dbcae832aa3a6ca44c49110a2a18626589bd)
(br 166
(br 152
(k 8 15 0x22cb61d4d63a2de28b71a119c93a7522c7a3a1ae453b1a51e28ea7210674ac9c7d2153aca42ba916aa0ebccbe68b244f88cbb2bb08b49076c892bb2364581af322d77be1ca758a6ca7576bcc9c8d0e8e41f37620efaef0ab2a156ed041d789160f0e47409c5ad4ac2b4e83b76ca0a4419ea5635ef162c2922fa45a7472aace0e93ab5752aa38565f3bb11f7a8b1492d576db75255541c10e5946916b0f8ed9a376bcc13276adb6bb67d7)
(k 9 14 0x519e47d2ee14c3a501f478aba4ea09221cbe9770a92589af864f107ddba882239e8bbfc4abc9552d4131b6d8d7239124f6a0f5cdab16247c166cd867c527a872d782449aed68c3cef530562cd5e6dfc317895a3f12f32d75d540f39154f27547db1d4a33f7391251c072eb9b270265d6be442af504d78b5c8e0e52af306cd6cfbc6ee54b5518313393dd9762c49d7288d2723ef515b76bcdbe55aed9cf88bb4d9397675472edbd4bb5e7ae21886328dddb3ed9ae65aae74ab9110b63466f12548fb64e8ce3a474d93dde8a286bc31adb7764f107def10f526d7626bc47d3c9551c1eac336cab77ae159bd5bc70c7d2ed183b763eb229966c9ef4c33f7dd81d1caed88722a98abb8611ddb381b31274acc35db38bccb11332c8d77af107409d886262cedef00c56d62c40ce44d959762636ba5897641892e61524390dbc9382607ce8062b390a472191b0746a8621bc89dbb2eee56a3f1ab55078b))
(br 170
(br 148
(k 6 11 0x872a32d48895d9ac372a25575a28a0d5e41b65a9273157662a28659d074ca73525db67477883e776b5668ca55a92ed52625d9ad128bb64689291b11948a559d03aca55d9b3)
(k 9 14 0x1b162d7464f53aac43ae88d83724e8b5d981de0f96b1167681de6e364e5e8659d110d8997aa9de2549241f2ea0db296aba1caad9dd8bcd76194eabcd766b21d99777b964f3378e59bac860387b8ea2e362e9b3bd4751ead63a90c5d5895872d73c4b13ae5d98c595196a465bd1548e95196a44cbd274eb53bc455174ce3a1b9d4aa820d90d96ceed78952218c4b5459da1896352361d6a72cc5346c4a922ef71d58a3c475152bcd172e8c650e5633d4b15aa84bc464b53e63aa54c4431d6f88eb7cea45d32de9fbcfe78a5f35ed48ea8e34624ea1b5545bb15424a192a73621e90d3ac3d21ddba8ca18baac46c2e8e8eba2d767b65492a31752a4e43e2c15ac4872372249c8913ef10ab1213976744c45531d4ceec031bc674cf51d57a0e598e579e58622e8b8ba79270ba2e0e9741c5d1b938ef0e4ba1cb39240c37336b371877b778723154ed813dc6248ef2713a6e188e49d379eb665aacc552eddef11b0ca82393a8ca85b1075b2d64e962a131d10ea599ce0a149ee6bb5951753cc796b37d126bcbbd0cab141248ca2939a92bc3))
(br 174
(br 160
(k 7 11 0x1c84cbdcb95daf31acbe7b6135e25db14726e3a8e475bb4704c391b0ac3d85490311b09dd8a517395d315e62c2e988aa82429762c211d4dc8f2a6688f6a23dceda28ea3904472bcc4a959782e853050ace376b25c2e371bb31acc59d449b22e8e89e2ba553139bd)
(k 8 17 0x19c8e179846cf3e67682e47130728e11b3c5dd85e63723e29766bd1b319a175e6372ed1f2c9d0add49d3aaf3178bbd0cc54e8d82e1f23a8d83249036b1732a4a874953143a2e371bb305c6e3a914f88eb66bd1305c171b2cc8c17138bbb3457a04e7680eccbb8bcb5e210c496755628ea8e329c8ce37de23655417deede3162e84cad17887ca87517238dd5ab9d13119ef4b52d654373d453056a62c598a623aa25166c44a2a6cc58bcb18abcc37bd12f128a3aaecc68c131bc57982f762f7507462724a8750c1d4b85c6e362e9d5aecf6ccd17888fb6ddede376449546db78ddca9885e37647451aecc5daf12397647178bab))
(k 9 15 0x5499b62b9334cd5487ac3b178a68aa70573566f11253afa2544e56db2c58ad9ab652449201376c40ee0e2872be6de2fdec5d9053a2c59d5d27556cc2cf659bbd4fdec59e2044ac6cae91492d62eb15120e54a2c52363ec6b04cacbc8b0fd104d66cb1678b6ecd3cd799528b1e3864a8111b11c581b950372b3b4238bde21f33f10c5fd7143c573b625552bd1de249146c95232703aba0eb2d9dd868af39e24586cd945b0592bcc58b2836ea0ebc4c1548ea37b62e52eb1b97a91c131b952b31723af308aea2a9d6748ea3233238725523af5dbbb1d44e0f15ee470ab5223d9af31624ed4a2c47b35e60989f7a83ade24e89a2c9da4e0ebc45e675244e76f2c1f64f535ef5116f2753727a83ed1c6b375f66680e27bb304752a98e8914fde558b5ea45878b349d4583af1c38f16c68e2d9839b13f103b8a0e83a3782c95d0e4ea825e952260f18b1748641b3cb5e2448ea399da188eaa92f1538a8654af4e4fdf13963a872bcc5d431d56c759d621ac46ecf6cb1628415d0d49352262ea24ab163143739a91f4bb66628f36289bd1d01b5db331745522ede9882fc52c5d4b18945c397)))))
(br 88
(br 91
(br 87
(k 8 14 0x51d287c674050bde8742a1ebc83a5da193c210e978c020bded050aac962cf5d956863ef4f3d1a222050bbdfa53bc5de02221b7de8afa2e6948f9536c4e629eb1e252a5495529ebd14d98e51be96e5de3a8c3c2c012443616164f8ae52a22fbc2ce884e16638f5f7919fb411c54a9a2d9a5173148607977a78eae8d164b1419c7ab314d9db3473eec5ce06bef2ad8e1f822787b4a67d5e181a1d63d4ba82b17690858fbc213ef5de5b97b8e1e4617baeb16f473b49e260a5c05b26bd1ed8bb95c71727682c51ced28d53b6c71706442bbc170f0555)
(k 9 16 0x2ab6c7dd11949d55a91971c229e9565407aa93aba3ebaa789e23e6eb2b05cf49e2a30643fbc497db1756e0dd145157ae1570e5cb56cdbd481608aef33d1e4e474f11c0d13a29569f8e074f4551e89cd56096a7bbc4bb6096f23a20fedac92e6d8df5c55b7a9175526eace392247178ef8aa7dd7478ab8e9efbf2c2dd752f220f49c8a4f0f793e74a476497678cebb23a5f0c452cdbda8ca452449eba04aae399ec71147dbbb7a3006ca1a9545e8a174641945238f49c1f05d54114d9eac847790d5640d7d1d075369f7ac9d3f6815227a548f594fa278741a3d5d01fbd6b251ca93d55f7de83ef9d651557afa3e8e922044f522bc43d3ee588a551bb827b7ab235e7785e6b978ddef11d4f88f37a3ae3a78f23c89fb3461e80ca8a9aabd0ba03825ed00576d4bb629e8bb3d0dcbb1be39ef1e42654d76398fb66b85376bc4d71b81f6a2f3c7c34f16a5e7bacd63c978ba2c9edd93d088a4eac952453de2ef139548e322c8dd6068a6e1b6b7bb590bd768a3e0bc6c76c973efd11748228b8e62a759e3efbb59194b70f2ddacde82e27953d23))
(br 97
(k 9 16 0x1f40512274047d2dd76c4649d5887c624449d2aa093a2c913faf447515464b2025498e3259b12748d7d1fbd96243d591104c3235aa83504192099227166f7ce96a3d0688ea99d179a743f62221ea74dd6060e9043624553f59778c835acc72ef174aa59b7439db9658a940792abc6ec67c3df01e363466f16d9224f765a89f0f3c67cd9925dbb0bd63878e2087da26345778c888321a2086a9b68dd8d83268ae444191bb10441b122441a2244d8a1dbc280da76c4430dac4c591d1592156232278ae9f4cf4d9138e0350ede149d5896f120f69565f7888ba550d6aafbc2763974fe689b78541bd13a322aa147ac0dbde5d8d92e5e8210d64041d14a745e4d8dc881b411acfa8519214a44359b11041f4f107d9c6a03911f4b202222a174ea322c87c524eaec6419fd7a20cc89123aa1466c4371758fbc74f4a91d4b77d7de4eae8b1b785190f8d60ec4a4434448c5e2b72dc9c0b0886c1b552c4370ace6e99b6ec54d826dde0087b58110f1b06e745b88a1ae89deba44744a143cc72a8b111014dae8ad7530e14bd6f949d4daee4823753ed03ef78029b112707acbd09888fbb2d6568230b62432f626dc9d21a2695f793a10c45130a3ef750d31)
(k 9 15 0x6db3c4342886fbf2c55a1004fc454bb0f91843a511c9c5de3ee7e223db0fb98b4a5de48bbc9f44c4433346a8e05cc506541bddb0cc35d8df7ccb11eed4623e1e78b5ab09c6f76558aabbcfa3055b6c9c3d74f30c4f21ebd49b2a105564a14293c41e2ac94f36ea4851e8b5fd665412701a2a270b44f55c931c70629d3441ebd27564bb26ec654447de952f3d03ad65ba6c457bc3650af78ea224d8d83abde1b59d115a6207446c4362fc707435acadd361d111786ef4750e86c5f2a822d6dc852eef4f4915096f7a6a2164497208117de337a3a6daae549b5b97acc15d80a44b7d9d14a96e9703f66f44afef4d87c6dcadc5c7314307401592f7874c41d190745e21e4a84e3a61e2a6ec444df0473c1d5e2076af5cc5c74303e7455a6c443e88c758a9b19284fbca4bd3d74a111af442a093823178b4a13e9e9746a321a9947555210bd56529e0a554c3086dcd4b741a98d)))
(br 97
(br 154
(br 82
(k 8 18 0x1b26ebcb0590a65bb4d8fa655b062850778344c1de3eba118c67797a7f368c2a08629108c9de62fa2dac9a2db0f8dcc2d88d87de322eb2c41bd908bef1a884c43ef18ec9fad7a0dcd32ed574130089de26523ed04410af37da08b3a7783a1debad778a3d1fd6689a23a460d190461311379d898c2885370985b116286acb58b3a9316d40d3d13bcfb4641910adec95210e681a3e36a669ee58820f867f59f9c52bbc1b0a2c4645d63721230413f27ced71f68df793bc826a0d1f484c5d47d2a56cbb54b1cbb5b3efcb1f4ba2e8cad5523dbd064927da10866779198a5ed28c2c369de05805adf4ea6272589a242d8906ec37617445ee0fdba3082bcca331c789)
(k 9 18 0x18833c281a3a3ed2116912623bc1eadde161ac650cdc1de89224820894a38856b3aa24dc4c179d1b58d79668dd8688f36b2d952b5cb0798233b67c8cdcb1eabac3dabbdde276b5862ea89130e6cc85045749de5d08573af72ecbbfcc68b58e5f419024ba5b317de3a822865d9c822d753b64618862ea2e7034778bb76724ed4ef89276a1536863e10cd96b10cb9f7791c8ccb3650c7c311b86e5da4842914310cc48c43188faefab05defa89310c4557a1893bcbbb654b1f341542d8a1842b1168aa72234e431295da108b2725ed315de108b49de53bb56cbb124ba7f33eaa677ed90b66276af31b6878e97dd621a77eed10caa31dde46359627f30d218c45dacfb64290b9a42a090b638e2c4cf0a5ed20988544c0eb581a823ed8d99b8310910bfcc59a9410e49da85bb5d0a48235084e6778423e989a2b385b11f1b0523d29898aa6384d6c6c590330aea0d9c90b126e6ef0f46eea1ec4811179cefdb045ac6cbe9ae75a9a3390f47542af3194f88923d9df62461196cb58907d915ae79523bce458ad8d8f8187ee9de628d344630a1a8a40931750c4ea220c9d4e44298c48620854b3bca46c291aa986a0b148628575276a77888311aced0d44cb1b31b166247c3d0f8d884c1a174e47c09448445d61dad635ac574c48c7de217676d9a1c97646350446a62ba00b65ac1106ce465352e50a89319de119646285b1430f))
(br 148
(k 8 13 0xd98e6e0f88cba852415500232430d8bd7449489228e1c8df7c431ba275cc76ba24010eae95764c52e77c9d48e783d24938df5c9de4f3145553dbc75e22a3e8face51a387237df07c58bea24c57527d70d6ce13e38f522439751558ebbb213aa4b139529a2c5db44836aa63ba85e1de298daeaf13117c91dbe124c54307d1776bbc6e471d49f5c17aa8d1f3c4309e271c7a847cf1740f35dd117789d9513ae316241d5d0bd571f64b9275b7693c40f5d9e589b7be1e78ebc48c3aa385d71a9b28d7a946b135af90f8af128d1f3c27793c9dacde24e9f11bd4f8ece78a95de3743d70121e0a83c5d272fc7cb)
(br 160
(k 8 13 0x112791c1ce79ae3bc7c8522d77a5cbc8521579912751d4e77587790a5e6e299be01962a7ae6faf15de1c8623e6397b3962410c5765c9d365d4b24e874df35258c6c29b8d8622f0845e5de18b3af1164ea8f2ef3d1c189793c7547c71625f2e1e31675b636615ac5d8b316ecbd188d8bbbd1af2cc53e98c785ead9cb214d11f16ce5ef50b73acd5e642ad53b3c41c8c5748d7ef8544c58fdea656b3dde7802152f4190ab58ef099b2bd1b13b7b1e1ad130a6dde8191254b66ed4cdd62389e739e6bcbd71528d328cea91bb114cbc1ede8c4e4ad89c727)
(k 9 16 0x1cde85f0a0beccd1bbd913c865d97988862f2cd77966cebc46ddd85d67289231773bc165e4ed0f343c71acdb59478fa8544d199239658cf3d4671fac48e76eecb19b47378b15722e5788726fbe1899e3cbd2a48cce37d71789bb57a8ba77c37672b62c318fc707553c73156bbf36176c65c2efdf2a5be6e58a3c5ddf972ecebaf66478625b0f26f778bc4e8ab769b5e65da2d78aef0bcbb5e226d4f1d768311cddb3e78d847bb65912b1224a36f73106ca77a23bb1128b5e66bcb2ec856b3ad9eb9b28b0d8b254ec9c8fa5e2d72c3da347ba93662d1c49522f51bd1862a68f2159eef1cdb164d965888848541b51b33b442ced9e22f368e587c5ac3e2d15bb1044ba2d564fa722f08e62d77a3a8325e66c98b585e1ddb08cd6062d5ad9cd10c4467246978eab19da68ad9b2b56bcbb327686cd71e5e98b96c7076ccfde39651971afdf0a898b32c6b65ced28f6c851b0657a0dec9b2cbfde2267686f788e93ecb63aa26768d7b61e6c9bc4d6625b0c5b267478d7973b4d95eed8ce36722d89e3e9072d1f3b47d51a3f6d1eecd90f31a3766cd8af68c8531d0a62a65ea140cbb6ce5cde78b1670b949f1f960f16581772a9c72c475c72c73e6c393162cd65ecef6d86b5eb38193b4371e179e78ea2fc7cbb32a49da09875eb8391d67f59db8f96178e439188f91f475832399dadb2142a4d988db38629f61b6da9ddaf127))))
(br 91
(br 154
(k 8 17 0x561f169f7e596c8d2a9181b41bd28c42042aa465496c7d77946232383bc7c2e5e20fdef3170c753e90ac40cab04856a95ab587bb618f42560591ae96b621e008b6aa07885636aa92f6446d640d51a44cb3d36d622edd85da1d91b6ea3cb2ad9b25b176ec8cd95889377978e1d54ba2519f332d9483662d99447522c8b21e208dc5d3d5e28d1f47a437a4e0b87c6c8baf110811a4be82eea0887d744491aaaef29451968f41aea3c965f4110f41656058f8b27de46ba05b3c7d1f1f49db768923550f049c57d314a55ea9ae8ba7d3d0f48e1e90ba938432cae8c7497d2f6976c70abeaa8d9898e2488f660b87ea4fbf2c43152348e59124861bb31d4b13ea4d49193d48e2d50c591f0c8f43c19bde8d16486f41714d77843752e87c6b230f01e86531b311d)
(br 160
(br 76
(k 6 9 0x18ebd2f69e4c431e54f78b6a9090562e62aa5e89c07012d93a6e254c4aaa9c7590aa120ac35645d270ea092a3e939520e150244eb62eaa4277d3149)
(k 9 16 0x5b24974aa792c71c5de373de07c1f178dcf7825047a498b1944124848f7d487a0df7ccbd767b1dd40b01cbc6b4eb145d54d963be81de2eba9e196972c4d77b6a1f7e598342025b1f07d1cc525c7c00a0838babb4ac0d2c4f4dd64192389db6a659aef58f8bc746f32f14f1d51c0b9af5c67de66fe78f95254ecb7cd903af1364638e6c8c73cac590df2d422a57ba2f642c8ef179ac3e3bcf7c3cece38b2cb0bf673c549791c6ebc40c238166e2c8feb89f9e17efaefab062071de459ac0ca61e958cbb54eb04fdec53eec942bdbb8f174ca2ea85962e988087a65370bb5dbd18abb436a448bb96314916ac55d2f594bd59beeceb8b2491753c4652edade858acda9272c075eec8b27d3113ab2b79e448f289a1287649da0b2c4aef45cae962fabd311e4cab78e4e6083c6eca9012ee7889e60aaec8b25b12a4ebd48b6f5365769ebc4bd60976bc4bb316cb39bd5768f9e0ef0779389d592b299b28f1e2c93ab54f365b6bd405804db4eaed2ef4f5e22c8bb1de9ece0ef35976b68fbe1588e2f156ed6289a1153622adda26f4753c942aaa9d91e4aa17839d3c2c5958974acc4271592a5909589e5b667a7ade383d2e958b23e47970f))
(br 76
(k 8 14 0x2e5638e12574ac6ecd7b3178b64a99726d6a47d488259b1c705cfe6d70259cdf9dabc4bd52ae56baa068c43a42639543c653ed8dd882594b83117d71643bbf67b6314c49d65da2c8c4315ea2e671bef82e5daf12cd43aa5ac69523159d88b23121d714c062c8a8f34244ac48c8d24807491dd901c860f1548562638f5658ad46cc5962635648cd9b2676f12e563b65893dd80718d597b6a2f1b958e38598f0820e272b082bbc31c7dfb3cf)
(br 82
(k 9 14 0x2e562106c62f1cc748e58d91de459241cd9126778931636504acd6ce2e9947dd9174cb8a658add71c01b6678922d7af662094c4624cef0eb3547c87a59a4893b33b4cb05cce3e4488b802d96700493973b75c278eb2f4491fb3b4491f1cb299aac567c7bb2a42ecefb308c019df76039ab76cb8f178af4a62491943465e8c6cca32d5af2f5cd54683bc3c4b19df1e50b666c8901d762c2c996c4bc5ab778fb613c820e6cd08c47de249187da11de6cb1446312f364ca2e8c4560b5300d3bc8d0b4f1d5041cd528578dde389db9623364f25d365047d3aa98cad949073658a62ef73641c778bc5b376118c5af5eac6f19d378e097659912cd2a922ea7437574c15dbaa79ba5ef652ea09625d3ea483ec87d4f06a9e519e8ad641aac96a9e2796ab27a378ac95bef1626f1753ea783e6f12b592cd241f2c3d2987b6207e74b5191eb28539da6d83bc8a6fa2d47da6b225ace9aa5e27ab37a2c98afa27394eec7d2cdef1f453799dabc45d0f1092a7db131254177ae989bc57bcf5643d471abbc4d5d94923124bdeb258cd9462115d99a2c71668d9653bb5bcf)
(k 9 15 0x32dbacd91959d788bd71c7d2554d979e4719ebb44f070b1ad965ed6f75d82c916b5e2054dee2107c70331603d48c75d4c9de6b471732c955da2f69f781a2a3bc1563eeb1710c825336654792ec582a620e564eb65765ab591ace6f34732db265b67728d6bbde7ae2c8bd41c556723e78f83e59638bfcd13efdf638b8ea17472310c6e33886bc48f9e0b8bb235e20bea88e65af108db3ab7bc8b8d02f2a591962c877c5313c5c0150ea8cb175e22993c1f1714c2ebc45350eadef0f8aa49e4aed8bb676227aa63421ca87462594590ebaef13d163ab67548b2132f799778c96291c8c58ac93d53f2d4265b251a2158eceb8cb6c916462bd70759c5947cf13c27c6b5563b26eb17e5e382a9e4271c2a84d498e2b1bc582d4ebc89517552ea78ba47118e82e119bacaf103197769b147b32a3116d648f29563169b276dd9669b2cdbc6ed7693b49ebbd788862b5189e2ec583a592ab58ba562cedd9912529882a9e2b559bb671543119ecd369e4daec6259eca18b2b31895862598c554b2478e6587a068d9bd031d792d43a95364c5d44f6587bb6b14aaca38fa551bd49ebc45918b38ea8f9e15886bbc2b1d4bc53c4f432756ab22e2c8c59c4a96bb2ea8fbe50b64530bd54317d07b8959e37c47e3bcdd4cabc42b1945446a16583bb3aa2193e344abe994b559b1c7ab0f)))))
(br 109
(k 9 14 0x585c0ea1a74ac551f2dc8c1f0ac461f430913c434e9586a3d1f086bac2e462a09eea2e27839685e0b8bc46bc4492082e63ae04d046c98a1dbaef0462e6ce793bae17e38114f4eaf10d66a01d241d3a89da226bb12140f3a82566792415292fc30310c6c9e8625adda1b389b29979b2b343c72cd362cd0c6a65a7cf531d363cc35035e20c856b3753658e62889be48b1cc564bb48976db23168ea18078e3a1988863a48ac9adb8b70c4ac44ea0acc4bc3d299a98e0398a7e1878c507ba9233a2ad379e4ef46a6f1cbc9d0c4319d4f353141331008b33131d66521975176c546a6f3cc34da371cbcf40087796eba57896e31b116e637bc8b33cbe78656038e9671a42833a260d9af6ddacb307d779877a75254b75ac8966cabdb1112d5a25efb31b2bdc32cd789565ee1e79599667d9c6ce97a59c697a09664a98806522b137762ecbdf5665ede2e395663e2a6f3cbd249cb7062bc45b94def0756f865b9f9862bc48eec5de2d16662465e92bb104e23c728654cf4bd997916590e936c731d679e0ba6eac010057bbbc9100ed9bf8e00d9db989565631cc52a1d2d4309c150ed0fa18131498aa9a8029b0d6849bbd36d9e00e3c2825573af16c8399eb7852dcaab1bdfe61790c3a0063cb15edb938ed0c43159956dc31098636e55012cd2b1a13cdbef411b)
(br 85
(k 7 13 0x6e4108c621e9045c410e838b24f5df5613d539627d087ab685304a91be5a86ac65d4db8186a6396d1c23ef89e31c7ab13c62279e8d70c59344f46a43b70f03a860f8c5046c1aa78c70d0a4d51c5e20ad78ced16f825998d88577bd044720977b6ab16edcf49c43278b743650d5122919e8642aa4a89eea21be9e84e9d13cf4b121b2a080de7978cbc789498d)
(k 9 15 0x13c8e1590cc4430c4b356bbc4f59964552cd5adc0c0ca798e951578e9e622790c6ab21e218c43d2c89e820b9a8fa7de622a8aa82118dd6462bbeac3d2784fc709f4abc4314a92ac7599aa3e786a476eb143bedd77c4592392a59be22a06a8fbf4b56024f41d4307a626b6e1e2385b35ef81f8e65eba7aa455593650a1e87e78b2cf1e4aaa165e395263acd53b2a1d7ab0ac3a20ac86f536e06420521a2788c746eb20685ccf55a78dcc4c7479479e008454263accc45b0994826fd6428e28404225db0401a92131ca54cd4bb2f9aecb59bc727462608c71eaccb599762bc747af12747de9d274560fb24eaf1163470a3656b6659cb23c56639e0f2317e260867f59971c1f5904cc10e8c8c6cedd04c52af44bb9532cb7665997618a082e8f562d93b6ed561e6329588f96bc4bbdbc7178b2db71e6daac8d59a09a26dddacd1f5c5d91cb60c5f68f23bdf88fb4b61a65c7364c732ad81defc4ca83676e7a4e0278e6a0c71c5937f1c1d18d9db81559164d463b6863c982320eac8f261e0ca8262f1270ed98560745cb7351da0aef7bef31411b)))))))
(br 109
(br 154
(br 82
(k 8 15 0x1243c4915e65e8fa9dfb6ab1de2ae44910b15a6f3c5a8ef4ef1233bf2c169b15d89468d50e297a07d646a7d9150dd8322b2d6ac248ef0b245379e529e51aa1c5295423ccddd9222f11e26ef1de6eb50e58a3451154a3f9cf7648a842cb52b1166ec4440694ce4a114936a1b54104c627e346856a7aea488c491cf287144128578841a1d5106f7ba91e1163468a4c2d287e22d98da3f9ee1c958bc4723fdb912ccdb42668eb5f3762428b268d8cd8d15e6568d71c452d562723f22208d43f43763618af55e48a8764391eba892392f58f438a6881d459de2ccd8da56598629248a291ea1391bb10768fa50e183b54ff38b2bd9ca2c8ff24322c8fb228b764a0728b4a2091485b9a31866186ad4d146949e8da293f016132941a16b)
(br 152
(k 8 12 0x1b20e9187c0d0733ac4d9de4edcb08723563e2490c519cceb0e4873bcdd643cb116ac8d7794225d14a156e8e5922a1db08a3bc919de3e274d19473aca550e59193b4a13e94691d19eac32b0f143bbc2e134723bc91430c67586da16bdb08723966cd585248ce71f4533b5564be1959f94a5ee50df124543a25f150943bf3dc9150ed99f5656a941558c8a34595690684ac9150922bb45ca48ac5799733dcb92b2c76e5c1dadce48cb8b9f818d6876445948d29221d8d026848c48d89234a1c9a2434d0e6c684a115b22a15ca6c97c943a63dc18c89235a48d28724da15e73d49110522b22ccf5244b33e4ac136469431ad4b8726ca6ac6876c4dab1f1b)
(br 97
(k 8 14 0x431b6cb13b4663efaf649bc915bb2cf1931c08cda94310c926b47895a9b06eaf3ca506c3f2335a077bed5f106c76af650cd10c9b60f432b41e08cda946c098887496ec0b134a331331b2bb9da5d86f7897a6be8ed8f956bb2339910874a14a8f659251be84a5e837b2cf5d9985df960b3659f561b06eec7c5dd591c8ac8a549044111aa5f649b55e794a9248a95650ca32be344b8c547b3227263e2dc824c681e2d31b4dc89230a7c4089055abdc91dde2089b6946216955a9b51af726cb3bbc5dc29f51a27a20778f90c4d42998bcc8c6d177c88fa8533fde42b643da3e230472297431e60fa8c314ef2310c3cbb4299e791a0ac88db36971b122923ea44c491413fdb1b6971b036cf9133c7b1)
(k 9 16 0x3ef1f79e8126a5d8362b3f2910c1b5ee2ef07c6c7efbc1d57bd0e087e50b590ee4331f9423762820e90c3f5095a48afb9589c85308483a3b2cf5881b761f9cc883625244410dbe21ad774291df05742412901b159f9761e33a14b87f4b862c43c41eb5b1e2ef36c3c660f9bab26f583f5d62fb0ffdf14c9285c91de6c8f982b75df64848bcc3912dd89ac91b1fa13641fa1087b20ee7d2886251f88f8a6d6c88a5488897675a1285f88a179c59b1427e29a84e42ec8c561e6ef1499a68664a589427ed747a250942912b28537bbc53158b8a11bab1a3422195836461e10de4ada11344dd19133c7310ea56489181de72bb1f214a5911e4910cfedb5618163929214cf911e9bcc52c8e8a1eef28d2edb5584a72fa661c884252f58984a724104bbbd0ccc3310e75848a1cebcb07790eac7ca3428872246bbc0f924db4347d29b24d1b3a34a3ed8c88121cdc8d4012186291391fa1372b758bbf779bbc5de411333086bb401ddadde57363615a852e50a448c915087ccc9106cbb4dd0ef80d9b0c41b43a242a44339b0bbe465c251ad0daa182b974d96ac7a128563227226cf68449b251c9e87ac80dbb0864435d08ad04724b8a6a5094872e12d1bc9766f9a7a2ea14f14d1bb791d5f68412ec886069fdd9925e20f9c8fac3e1e211924a669b2248978a09885a353447da2591330f998fbe1f30cda8259b2ee87450ca1689ac4311129e96a2846cdfb59125df4e49150a0ac94a21cba8c975c9c8d14da18e564825f106f645312dd8f27de194d17c7f89e49bb539911dbd))))
(br 148
(br 170
(k 9 17 0x19c567e26cfef628c5b1593788ab8f920e57b89c496ddd9a23fb5b91b3926c98b7af3166c9929a6b1ab9e68df13557b765f1d91ac9e2c7b10ff3cbdd97ee2f76576659f16fcf52f56a5f1c92ef44cbd5fde0f83cc9c5e20fbc4e4592f131dfbec44d32ef7884665caf158ec96ad1cf2b1adb2b1355be7913562573d4bd5d815bdd92f5aef9976b136c4ed6d9fde4f56a8bc41c6b27de23b226c9926c8ccc453192b0f99044164e89929a722d4e42b1c9889e4ef259966fde56228ca2927116cc9e36bf7254d14f59fef39b106dbc4b32f88a593a26aaf4d1b12f725fb807bc4e4d907cf47571566742f71de071640c0ef395de2eb0e40e066db77aef2337b81cb1032b1f4de22ebdbcf174b66eccc12ed9f93a9114c8a3bcb14e839bc5b3765cb593d19b2356a95eb30833a75270833a63ecdf3275b3fbcc7367477895922752f9bf79bc6f5bb76b105c3a4fda0f8686c52fbc1f4107c2ca73a4eb441b756eec9c98e2086c45e4988a6744f45dd98ede2d1d9551aabe67cca327acf12759c292ceae898e5f39e2256aa9e2d09a24d3587ecbcf137642547988b462293df8b2ce445618fc46d2483621c9345eec768ec8938b4257ac58a6bb98d)
(br 162
(k 8 15 0x468e4dd65d250af1070e4589ca98b8ce06875bb4191caed6ef43244a1d90a472c9b1072b1bbd0cd66f33588639dd6bac3917230e41ca78926c936447491452f3759748722e27839184d6efcf17829412483958191a1aae90b542ce1c91abe5362e018aa0e488abb8c5c8c9b125145da625e31654fdf2262d0a9982592f8a344dcf912368462caa4439a10e636c4ac6c9104722c12f01d1a4897ec8955183e32b7cccffde724a8e8411b2b1679e072d4525e569046e36c45901d1a1bb128494791e4a7425f8a06e85d4509e8728a416b12ade2721d178e2dd938fda7264b15644d9b2c68c0ac3673631a0da3422aeb37da2be4312bfde9b910c4c50e58a1addfa226d649e6623636948722bc3a133)
(br 178
(k 9 15 0x35ae56258b162cc53147c4299e3a217ae8e1ce83a6b62ac48b9dc12756268e2e697a39469558a5c9177a3ccc35cdf3337548d188b23646e18a41acec5e0ec943764eb22cac1b19eed1bb6f9b2d7c93b4069e29976459553687bb5b9c914f5de0193a66488d85e1cc5accad9cdb5983645aeef9b2d7c9b8d3c5c6d4882b9107e7262a1d89e62c9da4581a783df89ea432b0779f86dbda48a376c91b3277c58d8950738597a959df3b49edb330e49d6b032549da4a8ef115b6067e4f6703be768da8b1b0a7227906d0cc12cceec8aafde4f6ddd83bc662cacc6dd49dad62e609227913f0674b950dd8aa29750862f2ee7a97f7cce4bffde50a5554c18dd95dfbe4e9ac8636943b2a61c92a2e4627aaed14c5c9d5de2183af7284f2178fc748f5285822cbc9420fbc4188d87e0d9437643235de1598aa139164943f46a18b8bba110487620f161c93bd778a15de66588925e3c8381a78f2a1254a1c5d91163bc41248392a36a367a8d92a5f6262a6dd4591f8d8ce8d995bb27af3789be158fe2c6cde2062be2c3cefd9996334f5de2799bad7e57162440ecc334f673452a488f54f15d9a2c52f52cc7c6f9966fc597bd45cac13072d7c8392cca88bb18d4e83de6ebc6701a7938da2ee54916d27086bb91244836262bcc5922b14f07cf)
(k 9 16 0x3653abb619a25f3d92c457164f2447aef317c58a3d49e3cc9da5df9645a376c1de5de17819167e4ab6c6c4f51de43179223f1b9d1fbe448d9ea9d6b0778bc36430e40621b6c6c9d335ee68af77993a4ed1b5de4aa2cff644fbbdf2ecb1279f113b964aefe883d5bf7b5e164cc56488f51a2669e0e40c913f0e4acc5158627e37161ca7781de9a489792256062440cfecc310f9233bc1f19818be47e37b79e4a9631665d780658c5e7891950fdb41f3b18b32c1e72a4ed2f76d45d791645d7ef12543a4236d1ab2230476c62f3d7a838364eef322d7793a4a8f5122d7b65dc5af511a509831a7275d903be768ccb31b9d35af706d3b4b15daf522c3119ce9169dd95ef7e3453659cb12ad1d94e92ad7be1c8734268ce9af0c6d12ad19dabdc951ea5dc5af51652a4f67af1722c072777a982dea3ef2c22e5a34b11da31e54c8b03959468b0b3963e24492da51caa2c1cd15c92397bd57a862231e5725da76c4fc9dd92453b5a64ac4b1d9a32c467824e9f4c5253a93bc463f5ce4883962d796be41d628fbc3a07d9255167e229672cc5518acc59cb5287653a4eb672c0ae79d89a33b864e93b96a30e54c592bcf255722f12b9ecbb1165d41ce896674536f1bb5ea08441cb070d8bd5625c8f8cf522c7ae78a6c1bb5f24a99fa2bb67af27))))
(br 160
(br 157
(k 8 13 0x18a1583a2995ecca8573a0d8fc672e1fab43104b627e2699cb84e1fb149a633a4bd2bc92e044c6754a3e95e4f35e2d713c7b8f2a228c65c9532ced898e6ccb827bd67f16d12cedc9c9ae19c647ea720e75f66741ccecb9b60cc647469bed06c64ac9539b12b52e6988a721889cae76e50423c9cc11cb159c12958fdce58ad35e22d4e75e74270ad788d9b5d70af1e5420958dd73d4ce5c088c7658257e8d2ac87a2989eaa4a934ac841b07eaa2b7e21f8498e12e28ade406d54573ac5b9310fc572aa5cb1cad043317898a2b253d68905644f3c87e335eb9e245a5c8b2094f5ed40b0146b3a4a1d7f99fbec479bbc739a1)
(br 133
(k 7 10 0x278da2731dafa25233e2c450f8d8258b36accfc07659a67f7209cfc3f09a13900e5605e2c8b2b3f22c03ca854ac5e3622e859e23d5e17d0ab46ec4d7c527490d7c1b123ebc6d59b046d13dcce8d75a4eb1c7ef27b1a141)
(br 145
(k 8 12 0x56158be5c358f9164d2b17b38921f79c8f8bc1c550745d20e9e53178b99e2b1792a22f3d788383e130c4ad9c9d3389ebc51ebf170778625526958be5c3c22b388aa626acc5936a2d6672196c41729492b05cbc6c654a8046d290d3bb62d081bd362d89892a18a2ec43d07794cc684d136e08dadbb9392c472f27e6f16d8c5596705ab32e0f4c45ccc392759cd35ea6993a8b675e20ef0feec49228ce290f9c8d8b29d2baf2749514988d139b90fde49522ac98a45dd92a392b49cf27)
(k 9 17 0x188375e5e65787f662e6281c33175e2368b236298793cc9e3533c702cc71b1f976176399ebd087e2bd66624f2c8b89da723103d3c1c3103ebce81e9c856649f98d095ea15ca093a0f8d83e1e33599508215956ce84596db1c950ed9e08721cacdacb8793f2853a4e0c6773c57d0a752f3cc255049c663e18afd8e22cfc8b2e1e7ef6587ef3f3106d26548b971d12eaf2798b71e841b167f58927dc491fbf1951727e2c8c5343ee2d46ff5b79a0ce84d248d892a12d254fc5917b9f656bc9d45e79823e3af3d43d2c8cf424a9965c9f23ee659dfde562bc1d79e0b81d6a3667abcbcc8b5e27f2a0646cf32e5a9e684d109f3c2293acc6c3e65a458c4fe740dce88b59b6c6c5a18874fe5c09d7b8d92a7f5e2f71feb982af0bcd964e65b3b5e773e7a8fa06d17b2168fed49e6c709f3f06543e60dca88ad7d107c23161fd9ce9b22535ed685fb96a1f1638f331df88bdd9ec76be083f1e579e65c1eca8af95b5a107c76495458093cd176a6d9dfde7257afc1bc700c37ae3f106cfcbb5e21ad7893cf671c0f8deb81f1b344aebc9c6d092362b27345788360f0acd64f8e13ebd083e3a24ae78bcc2f7e3778debce8bc45e3f0c5164aed92b8e361787cbe984fb5e35e5f95ebc5af2a2f9cacb92eafa1c5b1))))
(br 172
(br 133
(k 6 8 0x639aec77ef046722166d242f41cf273052226a0a84cc1373e6c9b50ab71c364e654a52c644928b7e67b5c2e27b31b)
(k 9 17 0x4ba546d3f1382e2f38f4bb5e7a96a394d99976bc4a12c92e9b508d9ae5ae393ea946adcf09efa5328cbdd16ce4ae3976cb32c1c2e2562c8f519760ebcccf9e4a98ace4aa6c5efc9526efd1ebc41d128a56a45971b52a68e2eb9f829dd9178eb3950b5cf22cfce4b363fef33f4e44628e6768eb3be8c1f4e71cc5d7a10fd965e3364e5da5c3ebef0c8a4f251a552e3a51a5c3ff79aec731e3d2a9750e299647afc7992e95fde4ae79c845979b332fcbfd32cc3c6398924745fa4e297ed723cd78e720397fa66bb1ff78d5bb079dfacce644c747d68d3c7a131c6d0f87788a1fa61f3c50a4f23a178caa84e65c36cb98a2fbf14c0e1f93e7cd8dd89764da8c173157899eef7c0efb32c72e3c1748922bc6fc09c59b48b2e2a964b12c88a0d913cb39162ed14cb5dd8af322d9cff3c7900ec58fcf142bbc49489645c956719f3eec21efa3cc55e24aa3c5ecc1f30f542b39622e60a1578df8f22f364a1c5d35fcb8d8a35def859a35d983379e5f8e59cbb629237ebc4bb4aa6c5c7d228fb6b2e660e68c8548d9916a3299167f7665a166ca359c78c5bb47af127a52553d48ab1117638e25c7992ece50ef96248d2ab542463285cbb5e2d75305cce20cb9791e0e5348b2e3e36246fd1e48b38f23c8e6c65cbf5d8bb91b34d92f620e6eccb9747d0af1073222ab16875cfc63fef2ed54b151ab54a6cac65c74a151e2962bb2469448b3d1977427263ac66cccdea6728d364897336a35f251b159f3c59b3af13f7a8439a34de391ea1d727bd))
(br 166
(br 151
(k 9 16 0x9213290ae2c4aa093d4c6735936a60e918ac729466b02df41f10b11948498f8b22c16a62b9c25780e6b5698a260b29e58268b1968a1618a9cf51d65da6c6b07585c793a8d670173d4d69ba326cac9b531f22080e2922c2c46533913d68f15a665959466ef0eb53124ae6c79807149c9a29241275668f08c0e258b0747d39cb9de65a3c1df16166ef2b1648a22a0b584514d7af40f36060b5369e1313ca33d2ed168a4d8ac452993c0c9b1f2bdc8f65a8d7a9384e2183917bd4cb4f5e213e8d76358aecc3ef391ec5b38310f9c8c58a7778e1e6b8d60ef9b15938721d179abcbb5788bac3b4464d959399c1d26cc491032450c9b5f9583c58bcc9504463160e6726c2f19b8b2ee70cf50c48237597b5149e6c7589b910ad048b49031322c1cc58418b275e64593d456bcd788918b676bd99f8bcd3665936bc4a3d72f59c4dbbcd1314d1cb5db3996bbd71977e4addaf14f277822bb0b35872fa277a2eef0e5776a2927072d6bbc73317ba6c2b0fd4c1c5eed7dde5d8ac21af35de0c6fd76ce074b2721ca183a293f23cb2820f164e87d87316228823f07f2b4a22906767984920cac5d787e20af31247e0e148027f5f361247e6e80e9895d919cfc5272298bd4fe6c111dbb27083b21347922d64a878c5aef1c2f2749d5daed5e2d72798bb4af1c8f2b52218b7384d799f892412b27b31b)
(br 157
(k 7 14 0x146333110c3633211153aa3390e49e4e86d368a59a6d7b93ace4e26b757e68ce8df95b34daf12d75cbb51e391ea314c9c9d196957895faec77909f3635efd66af1b66d8e7265bcdc94a65d9aecbb4daf163872450268abc49dd763998d5035ab6a7268ad4f49d45270757eb30aebd769b1b59036723f19836b528ccf04332746d641b276cd5a9bb941)
(k 8 15 0xc7579673a63cd89e63dcad42ef13ced98375b2259ad55a09ebf046d4ab1c9db3b94126c394d9385ead1b492cd1e5c93ccc6b459f886315c82315d9aed64f232e4572793f3788a359d13322c6d9c7de3122c43b31b2ecbb48d99f92ade24f33116bb0f32cf27e5799b38dfb307999cbb4f0f00c267e4899aef5e248916f2338ad64913c9f936bb1b071967e59dd8db7245acde49de9b2bd224de0ae4e44a1cae4b31bbb4906c3d292edf4394eda9662357a2ac93d289ec75996695b90de346954eebb1c2bed4e49c2f19d4d87ac853b94175)))
(br 178
(k 9 15 0x2e4a125706bc1cce92a6b5de4e8bd98da36acc2792ea1a6f38a24e082e6ad799eecbf45e881e2bf5da48bb393148ca97e14d093b6e5b4bb452ec9d5dc897742248a6e6ce944568996bdcc51898a31c9315fbd37a21f8b165f4c9d33e592a67bb177229bbf8b0c4c55fb2d77160c577a5d14bf4de88987cd7e1d0ad049118a283afa33e88a46b8b93d43a45458633ce5c6ecec49da4aa6c9539b106cbb131cd08bb0e98966cb5d9977e7265aed36bbc0e988a976d93d910743657aee2de49b26ee42bc114c37622a8ae8506f4b9306840f6d09773a9baf306cf249106c82913163f1c9548b1eec674e89dfde8a7d1492a8f6b8dd984939104c50ea48d84a628fa72371e2ec6d163eb4cae84229c8451bd315ced79424add91649115b6be6ec463c598e304e7149b4591e37629daf18362c51055f3b671a1f72cc54ed988b492548a37764e9a7671e248d139234962c311b5640114a49628a531b14d3a3394c6eecb1248f4a6575f4a0e674c54ed99437648873971e0a7437645b46cf5c58c5977378e167149d589c84a3a209593b375f7a4e4e8b2b9a10da85af26eec7db9c925c91bf5d82b9d4aa5ebc97638aa1b3eddd0976af9bbd2bd364a93abb390eb14af9b4527c95e9b13279aef1c6ca14a89df44f2bf458e5362228b2566f11644c6c7d3383a9b0353c4513dfbb2c47c45eefdda6c7d97cb115a24ddc827627ef91bfa533)
(k 8 13 0x13b549b2ce45431a2f34b8d6d95dc89e497a1a525dae4bb5de49dad76ad0de817b30e6ec27cb0368b0823767a72e1240c0dc5b381b8b9726c362f7e4b8377615b46cf5ec4955c8ce47a541c9da2e51a575e3446d795f2a57afdb4d32e6ff449145a522c8b9706cd50bce372e2c1b45095b6bc4532d7bdf88a95d7b12fcde21b2710491bf67104ead9037a6bfb19706d7faf7a3ccd74b89caf56e3827592871f54af2750522a18d0ce36cbe583c6bcc168ae41eb237f4a3689dd1cb26d975e3e98b2a6d68eb85e6975ee4da7df8953928e349e78b8f62122ce326d48b2f966f10d8ad375e4ba44c567bf122a1b5068a19e66b1b245171ccb1ad3d65c1e21b06e7ad79637faf7a4b8b1416d28dafa258ca85f1cb970775ef46bde97ebb48947af624bd0ef33f33)))))))
(br 133
(br 88
(k 9 16 0xfd461186eb73f2bd94b4753d094d73f0447e1a8a27914fde4f2930da212aa0487a429a2288a372d0fc8a3206d34843f1117f9626b5c428f1178371f8e22936ff6c6732ebc43c7ab2142e3705ebc3fd73055f8f860321dd1451b62422c288a1d3f43196c435108867e2196887569b6e535216954c307eda5a219e8d41b4d211d4865ba7883cb46a5b8d4134da91345e9e2729a10da865492863a1b69a8f417c28da851b0263506b29f4b185110fcab42a18fa85252746c65141327b1caba90f68d40f1b7a92a47444d75e837521d214d9128c6d26d3ebc9527df9478e27aeeb178fa656710cac65d4ae4d4bf6f89a55c7c1ab05d460f119eaf5cab1168f1c26e082e6b7e268ab8f1fb61168cc163dc88a7d9119c428fb1cf0aace27c784da9351548e67a7e0e18aa4d22432ced044550c7a0ba3b697a7de0d1aa282a7d268e88a4f6e7228c3417519494651d8c298ec32ad2206dcac6f5a16f4bf0bd6f46b1276d59f96ec730c0b8daf7bd24daae78d09866385d7b956c3fe6d55fd78afab2d43c5636e2ddaf6cd742b1f0cb75580b8621aa994294d0906fb644836554db735d6f862752608fc2a8d8344d37090bc9a272a6591eb7274dc3e28e1466c4bf31d7fb6ab618264d44827636f524791c8fd7214dca9b72171ee44d0fec44d9d91450f597eb73f2e4d5a9af27582ea36d6e4358a76a614090dc3611a94d1d275427edbd086bccf28ca5d4451796e230a652741)
(br 91
(br 76
(k 9 17 0x9c7b660892bbc05079da32d98372b30d251e35c72ac9c643db1056249c707e82b124d99622509563667bc430acb649c72dc9367fac2dabd04b74301a82173f08d2676b69aa5ca4893fac61e09bacaace0ba480a4d839fced0a9672c4fc6a9a55328bf373f4aef493df164ed1347db936ea41ba6d8b38222d90a448963d8a488291125222688ea44dabdb0b623a907e467684637c706b53676e58963531e8a6eb2a576952ce249b83e9523db4231b87c370fce3618ce4960df86e67ab47d4ed92215526544158b685bdb16c938633926aea71c91364b62d87c788927e1594c496b9fd593e4025b24e18ce49dba916c0e17951749768820e176d9da0fbd359d822a85cfc670345c6e93161f8da3fc12c6dc4d492a63ecc24629f57696e6e528465ba92a49b56248465ba9dcbb60b9531e671626f6f8e368bbc2e9224977868ce5b079da0b99e2c490fc8649c16a9b667d8c784da9b7b31d005625492b82ca12ba982cf0d4cb6e4e9963d048a548029d65245f54c1148817c1046c5940485c4411b16d0035e0d4ef894927)
(br 82
(k 8 14 0x2acd4ab30cd4352bcb0af892d48b639e65b1cb1afab33f6e8ccb17981cfc5627e38b6c3d70fc6b5f824ef15c789db9620ad5875e22de96a37148acfedcb108b746a0473d63720eb25838a058fc0d31cbc0d07ab1576ac32d254c165da8b1a35bb2d15879f1292579465bd7da9b23da1284af15a994641b52acdf04cb63abc14a286aa63fb7a923d5e29d588fc711453536f72ea32ea41109424c948e798f8a92509243f913d2a42255a472c1131ec6bca31b8648c21bd457d00901a92bcb7a9252f674b14503ae541f561d4aef27784442c131ec6ac8b09490aba959d883b4242e1bca9f96ec14165)
(br 70
(k 8 12 0x599173a63caa6c23d1c496a293e994db621f68e4427af10b8431a8b91f7c15af128d1f3ca922b7c4fcf6710d16278368c56549a962cf8f5608e070d6d37897582e679da01d78d98e81a553e8482f167e4a88b075e20e93c5c3e9353c8ace6f92b9e8f472a5422695e3e18d95514c3eea4d2d41a35854a5b425224350882c788b63bc7c210aa196235234507cda4d16e446db91b6246db11db7)
(k 9 15 0x9a5da5aa2c8e4611cd4550ef671f0342c2f1536599c14b69591c459b73c7c1c6fa98a633cf5dd6248a6121d1de158aa4f5e2dd60e0d53dac5cd719dbe6391cce3bc6db7d9c67c72f35ef306e8bd75781a67458df1f75858c58b917bac373e91c77892371189a560e6389a9e33a28fa3a5e6b5e22ed07c560e458ad9c1f3ea3e78182e8b0e88e1b909b64f17a30744d370b88a3ece0e93c5e175319eaf3ea44fe9115542dbde6baa49a17aa97edbb292bbc559b9661b85ed4170a94856148ad758f7882179da1ada3e82bc137c03290d3789bb68fa5facd788ce536bd5d4848bac48d5ef10367696ac195134337a4ed2f11977f57520372cb660aa562d658b7c65c1abb31d2c41eb9da5f8dc0c235de02432062b074d00c117d491a212aa2c41c17df304b1abbf2c5735edb167e3a94c293e85d1cc147952ce3e33a3c6709372a44d4931f05961ab582cbc4a9ef2f5b4552d80e92125627b1c37dd64593cd958e3af107c5660a3e78471ad3c5ccf6f31f05cda208a424ae7686f8fb394c6f9ba4aefab16c2b2bd7f3e6768076d2bdaf53bc458b05b49d608486bc11db30bbcda2f1671b818126d2b8b3fc302e461f14c3e1187d77d59bac6e1b8ef358181a373f07c171b93bc7d778322d8f98eb32b1b81841032768b8410d2b3f6d01121370862214b38347c219093b5248c0ef218f8461f5df562f5566e6f16d8f9bc5b6b3639181a2846172acb3233f0166b11aeb064473b46b11ed86f66bbc195eaccde28e1708a3bc7c4523031db7))))
(br 85
(k 9 17 0x3693c6be1adea41b55addac6bb68f6c4cd09a8c2168848a62e268fc788360981a941189db89a436504e262f68d8f96e86088ca2d886d3f13f0e74298b8861260a3d8e0989eddacc11af0e74b71396eea4dc558d0948da2a48a076e0b80e530bab456075650b04de615a86dea4fcc9528a645b70f1b49c56b06a43f550068e0dc0c3da267eda2790d946d3d32cfd67e8a32518243f173f6a782f8e7ed452f69aac1068485ea4a46196ea6290dd495e4f2dc4c3b6a3f6add0c5de2efb73f6d2bcab04a9b6f525bdaa2801aaeddb4f46d55b290809d49f90c4323b6826955505d2a7a5b8342504a9a288c4952b70d8bbd0c6d254c72fa1254db559790f07140d97836139b72a5e0ea2d0f073c0b9fce555229a79823a45ab2558245c30422e54898748b6e08e544a171b31c0b11bf7fed1fb654044f4ae08daa9a127890375a0d948748b148a6c14a92a7f864d8261dc3678d8b5a9b7379a2c230dedd5a6836da2d486d37e661b4e54bf22ed88ab5117f696a0260b4c86a43f1c35b996ab272dc6f1e26c5245de0704c0e06a2c5f242a07d9e0e3584d7785ca924a38feade6062284f242a7f86375ef30380e5de44924ea8e4e8b8198e60b1ec59fb6248ad585e6da768741f6189aef17b44c3a0e171b06ccb6ac483f622a6241b4dd8feb30c241b1f87e1f5de1f8b8986d890263f628a0d85c76dc6b325533a6594c1f92dbd8982cf2dcb34904d16c53b0a57b2ca3855696e29a106d9209c175354520f7b513c52b5752f5a2815af498903e29b1652741)
(br 94
(br 95
(k 8 15 0x2eb1786e8b2b1ae6e264ed17175812562f13a8b371b1526e5de26178b82b5e669af134d871e5599654e0af1bf2cf3c42d993b45626de3afbaef888e2eb45049223a0248a52de33b4251b97bd9eb15e2128dd141126832d6125cac476cc5e6039826e4730513af8605cbbc6f3a22d8a257880e47cf130a4feabe20e269b85e2c0caf3f5ef12bd9eb1b30ac373b41b178426e8a0ef06c533b4a9578f50df7883766122f35891eaf59af12a51e2f3af2577f0c59a3e78999f17921786c1222d24744706ecd2a8b131532d864ed0d99757ae48966bccb5489f11af4cc30da6c56ab9d2ad2b824ec5e7912b14d8ad164f365a2f3c6d14e1aaebc9c6989e85822f7b68941b13d0953723ae0b58c11d09a69420d8dd975260dec48da1b0ac37521596c1d35cf88dafb465c11bb3b1b7)
(k 9 15 0x2a1b5d4d4b73a90d627a0942495134d0d67a17a2994452956f529a0f796642d48e9527de269a459f4f47e942d889b46429284a68c284a28886e0a9668b1322c75344d5b9e8366eb0dd88249db460e844951466447de619e952aa12803529a09745628a027529a5a88613a945254a16d3d2116f523d30d52aa06c5eaa8a22368da1b5516b2a0dedea53426bf5e8952425b85e76f53622a5d445146624d7489561b44d8b24cd6199a2b210045e558bc86e4cfc91359e26e1e0a841b22987a60670f056b632a2ae8cc12b218bc090b95f6236da628bcc4d11d8d7987be58b16fc9512afc4d13d8e7c5982128bf14ad24487720d90f273c1b46edcc3cf06c7cf5cd360dfd8d9986b75f84aa35fec93b4561b1e24a96fb21e2862544b5e61eb9976e178aefe2445df97ebc4af449177f866bafeac232d8ac651bb7b1a94928caf3d2ad6f22579476e271ad088692449127e912c89f10941989d14517e9a1b35e9b422fec5262c3d09c251d651faa2d3421849164a8a6783a8bb1491b686cc32e580617bf2cf5c8b276e591eafb30ad164481dfaf10191b15d78b3030ae96fc6ef0313ebe1912378eb93b6fd5e065fd289eac0ca28069a4e93582e9da87964f724942b1250c9ac6c12946923a6d2b1b41b4dabb7a929))
(br 97
(k 9 17 0x215af7ec715ebc49c4d1190c0faef0789dd49ea4336442d611b2ec4fa8a6232748183c244d2144457a19ac84429ef2bc44cb62376e0d8bc43211ad586bcb2dd8f0a07c6c2f31fb74d09ebf0c2ef431360efab4d2509b565e5483c5b28626e786e25b11b17889a1083494370310c3edc00c9442354d118062b562685f0a36216c44a4e226380f1ae78beac1308c440faef4300c464b6e27376b778b3b767c296e276dbc28f8bbcbfb716f630a15132ac4385251b29134232519d6e1e0d536ac4e0873befc372fe14436209128d8cc884e9b61aacad9126cbf1bc90bbf3c5df560d88edd0cb71b727141ed6502cbc4a00d970c1132db847561289cdb2909eb4dd6094ef65368dd8a48cf273f7847a2520949c44d75b8bbc252711530246e4ed29888699e33c9e8cab26d684a3d3697e2526da95e219197ada1f592a6d4db9085de372313b50c6f6e18f47fbcad549096e61a8d6ecbcf31eaec4cf5b92abbc9512836ac449cdb0dc4a422dadd5b623693122390a1f9d635ef83e47290421de3e44852a64ef1f1336c0d1de6e3a84aa91f1b81db8b71f00cbeac9d2a76cdb531b78e429bd69b6cf8f1bb4849df6244a9821a93aa248f04d6643623e359d5628937b71b27693b0a4ed0d95f39d16ab1b5f9bef6490aaf4e948cb6d2761464855e8b759c2996c48f9da933d8ec32a55afcc9d358bca5577206e164408a98b7a921892741)
(k 8 13 0x887a4e1b1348e55a5447273d0bca32549e064a878fa4e7a04d2a060f14c9c366b424206e844721d983da127154473516e86351b1568e4f525257a5436d0db8374f304243b5605adc09ab15378abcab3e2db4a93ad7bd17e96ea7a255adcdcaf55aded447dc96a85c7286cca49c7de15ced2aff598e9daab2846fb695091778dc8559db8982baf6d9365094db98f564e6097b72891d1b41))))))
(br 97
(br 145
(br 135
(k 8 14 0xcf4308c6c0f1783bd52366203cbbd78a5c4e1f86edca4ab03c52364217b6dc23134fc2bfa5f88b11d490f43a420e9a952c90d112dc220a424367e5b8454c531c94622061c946221a1536e9a1f86c5e431c9496229ad0536e1e25bec9b39fa242da37d6e7e5b908721f888edc853455df8bb27cf32c4a65d4997a36e93122ff6c07ca46cd15ec497b766d8d4290f1d14336c3cdfbc7e0043a52369b6e346dc7e21e37e0d6feed7886ad104404114487976dbd304f1247948e9968f9f0a0583c251b054cc4e5b99c2699825b71b85dda173af336c778ce55d189b0b9e428d818361293a483a272dd561bbf3559)
(br 107
(k 8 15 0x1f8e8a2d2e68aa63c58b39b6cf03a328c84925b9b39e078b0d37b2c91fb5fd765725f9379f93fcc441b1386b618daf6a467af4136e1b6197a4fb213dc909721b8d866861e900a6fef10c254d0d609b71b16e3cc6b4ede9981312dba749c138ddac1e610df14dc32f49b9d09b25115f14d2d50f3f4614d54791efea491123ff781b47a8c9492424784e7a49b1950fbdfb7441ee8b769be062242ade8c1d2dec411fde08ad745244306d460d89edc9437492189)
(br 131
(k 8 14 0x196298070a3461577af12a425519c90a3a4e0f34736c8e0f336c4d92aef5e22f31fbf6eed1c6e7e238ddb787be1b6aa7e332c4d34d8423b0a62b4c9de1091b14223a5188ce5249c1b30e147e4ed490944f8513d25778218513c3a924ebc45d9897622045567eaa18a6a3e787e6f82208aef8506c0692bc4331f9bc70cdefc497ef0a42d49b130da6226e8b41f12a681a2949211f897fba62428946ac29a65e6936212ac7f990a11a496a49b1178b64b18511fe208764bb132ee8c5eedf49fde5db6449d33668cc76c092f8df503fdd6b036fa8885aff27f1bea46088f49df368e1f89e8a7bab5550f5941d0f411069f90c5de1b376b36cd77d4b57e27f157e2a4831233f123a6e89b2198dff787ba2128487a373476c23bf2136cc40910b296a314dbdb7)
(k 9 14 0x2dc1b3f23d364209d7791e68ae6dc4e3613adcb401089fc297ecb47a8c8551dbbe91eb7652dc671fbf114d769d7de0d9a81e435d9083653274fca34ebef274d4b706c4c6ea30d652a837b72fef883c50c3f9d2fd6f770a5495253fd2ad2dca3670444e7e13a9bef1475242364a64e9f4fdf8ab41b0895b2a51d9bef06c8594531fa8db414822fbd1cdb32744535230f3d5ebfd3044fe6d1a914ae6de16c4c451bef23df88d4bb210a6fc43151bef6a8d594aa086ddb47dea30fbd9c25531a885f52a5188596e40daa63cdb67d1836a628ea484a329946957ded50c48594db62721a823b77d0fdb52a5bb0ce412dba19fbdfc56f7655956553123f4714972dc73ba1f9e886025b94946ca1f8f4d9650c402ab2a0d89db43f06d0d76138956f9f0b725faec00d79aef33e790a65044fb2a7e6caef0c37ab15e5e3927c903a2207446dc11272544e9de3600844112dd9ba25b89eb476142719e365cb149c441b056db149))))
(k 9 16 0x2bcc736d7e436e5b83e82a6579f8db5f98edb3f141b7b52dcbf209fe4b14db079819d5b52f5db9f8621190d6cb87a319501e67889561feda0827db21b51541d21ad0456e1f98e283f5b9885a225bfef2bc7e83934601aada20e8c8ca7ef6594f0d5609e146b3fb7112b41dfe6076dcfa87d4f48bfb72ff0d560dc3e25b73eb7b4b712b46d484852de8c6bfde2dff6e887e1fbf7d180885c35583fa30fe26dc44890fa6c4487edd574642522f6ad86299a8d7aba31f4bf11c4847476e725e8d4dbad32614d70fd7bb66bd5d181b211f9fc624352ecfe8edcc6a4b531ea468af11073c03c39d193362f6cd83eb59721b72cc9757de93a19d7e4c782201084d903b710443565496e7efcf0ef032a43489549093d18019d30c0f138080243526ab2659355e13a983b0a51aa55e7e6296e0ed1c2946af3f15f36a9531128c24b728cf50a0f98fadeda92dd3697b5212741f0cd190a5bb158f46ad89290668eb72754656a8df7c281e1327686c9c5fce713ed95aa328d5e4f924ba6c1de13a3b73f23c65fda4aa3c9c9732913476e42623ef4285301d30267e13c78851c679f826a6219b0a4d942ab46474971f8cd87c418bf1db63ace8edd04ab6783f6e01c7819b72159b12a47effd6b11933cb7a329946a94a9f88946db2dea56a4229817466b95a66d1dbd49497a950cd5606dbd192b1e4e9a8a30eaf6a56a4272068040664ce852421ca555f1e6daac030f89ede8c8554884d5647de032984eb7211a8aa370c9f8cf6dd6c78d7db558bcc3c6de8c23f257890b8613acf3e743f9541b9))
(br 82
(br 154
(k 8 15 0x2cae4c7b117a215899f72835a2f4e42b1ca38727f521487c2912ac8dc7e109667e533505c17095b2a63fd527684aa6bc41e1f96484e49ea108a4f998e063ef14d98d1210c40f21bb5b18b7a0f8af3b33f3d2ac5e6bddaa10929763e2c75ea9966d1558d83bcc7d5370fc6c4426deada862095994a0d08b289094e4311c9e942188d484fc2553a50bba15ca08e41e90744c43d1c8378941bd0a6f23c95e83aa2850453b9210e453a1106e578e390a212841fb5410c4e5666c06ea884b51b9e8119c8d6a479bd179d99f863d09c9526aa650af4bd371f89b2215903c756f6d4b32941a3)
(k 9 17 0x2ec3cc6b331a3422cd893b68d66cbdb28562688a420838dd9af102cd658e58724116482bfd75872bd14d5a823e2c852820e3e83d892f50441034e566d40b254e54c5346106146a53104fc3558ca8835a42d28411d304e68eecad688825194d89a241591052b7366336542c95ce96a41034fab347561f842410bc57282dabd53148599d5de8cde79aab126c7d5f247bd11c82660f61429a096674cb2cd187dbb9506d355ea98a43f29e8cde7942509a93cd1264d0e09361b11ca6147d034ac411b8f0a401129c87221509a97a82a6bc41c943aaa6a308342a3c113cb397575e4f12d72ca96a8a9b1053523cceeaaf121543b66894d2b9f76508cccb2ee573c1b64b04d1d506c530a535e35e16baab14a8cc7981cda94db41cda9f4a69e95cf37789e539da1e8e56c3d20cefdba32c4cbcf104d5a3db13baabc6cca10dc834633cd747965e9534654d0a9d5eb856c78a74656ae4ad539bcf32c470a58aa74220ab6547d208826ab04e54e8c06a98835acb9bab06d0a558f31058256345635644d4839d5035f8cd80d5d9c976825d8a4d6854ca114d5737965787b625ed0c7af10a7422854eecb156c79125d9c8fa39fde299f714d5a9a30d5149a97282395333e8cb5cb9bdbc7))
(br 76
(br 148
(k 7 12 0x10684639b6854a0bce959425913704d4370c437a52115872551b2b26d18908d46d2ba108256352d5b4171d05cc66edc109a954a14aa692aa141ad13b5042f4e4c79b0d44b4213521c90654b11d53)
(br 172
(k 8 15 0x7fae1882e736e1a85231b72ff7c5b98c4d2986bd0e6cc218e46ab21ed008024ada108d44137130d44d108d47cc6dcc1164591b8f5b72a4637660adecf5c531c88631b72deef1e84171b982589bdf986b3d70d43953c7950742654876b43121906dc19d68696e2e1c872291d285b44d2089855c12a6b4b1b7313f0e4a9790778e684794135970835a42b56fc6f3d51f8943aaa78e5cab77c6aa0874851aac8addf31b79b2c55a1d166b2725baccad1d41104b131599f8821d538f)
(k 9 15 0x35d6637072a9b31717ed79da50eef1e60e8da314db5c31bf256ee7689539304c6cc1ad79beb3971b89af11bc6bc975feb9428fc705cfcc1479bc5aebf176ddced0bb6bc4c47e4952bbd558e3af13303a6e37d789be551fcb8df4bcf504117df01c2f3d4acdf6badaf703a3107de33b4df20882bbcc11e4fc832e5eb2084253209a8391e410741d313f37130e429b68c9c159154c684a157c795250ab534391aa99bebb419509b823597c7164c731177a5ccc170a4632e18eb9f92e4d35dde188bc97350c4fca102e56974ee08bc47f1e720e97b4ba4dd61701328a4ac2b1f062565e8367860d41f416d0e5642b1d0da9a4105cfcc49705db400d0ac94a35cb8f137d2f86368fe6d7b8cda51e48342970c4db363d428505b420d0ac81fa14d9883a3110e5ea43520882621d0c52f533b7788821a9068582b9588862a90c26a441187821eb42a9372cdac92e9b1d284b12095942bb4310cdcc71c1f1e44662129623a0bac4c50c55324aa6d313f1e49b5935dde44962625494cd4314b9f8b20847e84318f4ba08a9c3036f7ac47e47a8504dc4c1090c7f52410429a3f20d886218824e4353f013a22f358cf743056da6087c4c1f1298a0d087918e9843592c53616944bcf54f78fb3b7)))
(br 88
(k 9 15 0x5c22208c8e48f32d872e4791f5c97c7591bad047242885649763b5ef4748f638bacdb5090a3f5d3cc76bd49b6cb33c0c2e609084dc130d3b9656a35097ab515a8c9d51dca8552725e82b82a904ec439a1317d0de23cca5dbcb1a3b7765de18db9b51859db2f1bb28eac5e61cdde1ef83a4215e2a310d37b66eb6de1cb94297378aecfc3f15e093ab18f2ae8f5c209fa8c9d54a6e16fc2c80a622e2f1428589bdb2b70c4c6daf303c73709b4657aed56c3a11051ea1b92bd3aa12845de179da2ed158f33cbfa504674b961d0c28d43726d1ac98e3f04d8e6a648fc2135d50877ec785155574663d6d487ead2c557b61f85ca158be523c7f39f242a3ef158aa2e3fa531290129a15476f4ad4ea953cd74b95623e19a94a3f29a9254c34f2b435c354948aa14a68f4868447025541537593c1d6261d213442a129a3d30552cb123688e652a40b4d36be5c92a52e57b0686942a6218942b9254af04a1350746255177a7d183598d088e1db98f390d344fd23a47a780d9510cd4041291e543d1d278888667a7848c77de01d184d11008237a562ed1d8f0a158b98ec33559074b226964049768b0ca3370928c7e231214a029e52aa91c9b5492fb6a50a88e07122a91de46b979eeb2a5ac7dea9bba1211becf472acdd2e54a5c3f47ce7db26d526fb0e943f23ce7c91644a0b878a9890a8f0ad1221d0b685ce9cf9212d28ca2a6228f6cafc355d494eef)
(br 70
(k 9 13 0x27996c3e39629dda6c894e8a72a4ed9b5e25892b765a8a6cd368e2c654b15dd1972599bc711c7a17eeb11d2e2f14cd694474b818b26382f426a508422e973d1646a2947151778272e4f2842e973513cf40ef8f569966a8e5a50a549db1e25565961365704aca92849f8ea60ae552ea13539c314d9e2194c595ea29df8b8423567a3856351429ea6bc421158a6210c6b65453158728656dd8a65f422a53c560e97d1996539bc7ab0ac50b69e83a4b98a384a2c869421d53166d50c29299a8860ad0c6ab2130e8a1471e81a86622a2a87b8e2191db435958468e355903e63660f8428e299a81a87525a2ccac0d17034949bbf0522ba909134a17d31c561ac3312fcbd895c94752da54a25463a736e035124251aa4a4a93928ca3a1589423cdb8bddbbec74428ede84a16ef8958de8b7b1b32c4a3b7a9312c4a34bae5625bc4de9b56630efc2dd1dbd48e8bf0bf0e5c5ee8f4b8b9868e30e768a931b35e32a178049528e8484794a8c986074b84a9bb731133f)
(br 148
(k 8 14 0x679866a27a98b25ba393c31230754c5c0928d768a6dd62e4a8c41cac1f12a0ea62c8c4ac60a394c9e4117150ac4147072560e1a8ab46531048eba4535e220eeb285469bb7172d2ec39a9152da0694d3c9e263420e4ac39166dc7e8c0bd1ab4a953950ac3be6c842d1c93cad0d06e412d0bc3ac34ed39531536e5694c251e4c6de852a2c93c8237a32dd5f3642bbc6d0e9640ba98d4565183e1703cf59da639f56e35254aca613564a34f14c75f581fa3164ae76ea82e1289ac11f179a8af0ce4172382e079ea6589f422786ab2ba4508b81e76ea8bbc6ead0e4d4412bc32a4576227966f79685907d36a42f4e564da1d166a68ca91c96eda6ef59a10ac393529ab6541f4f56786a0e2f9b2103)
(br 64
(k 9 15 0x5c6ef2290746ab24eb05a082e0f84c972b41254123ca24f4ad2912ffb5051c133511d521ef1e92a82566e2a82cbc844f136a41f0acdc11048751c553d79134a4a98911ca18f1359782355903e8e1d15a09683e3703e2e659bc78dd6b22ce58826dc12b0d63e0e8b8ac5e6a02e54cb4ed1717a99c88e410ac509585d1c47371a9042b0fb6827660f91c6e35a92d0b12b471b86e82350e8a1170946ef1de7a351f1597e6eda2083a5947b30128e371ad49088e14257865a8d7b53ed182f529bd52856a5fd48948564c322485b4104778f946463a736e509045d69da7214852820b9c8c81a0c88c827bc4d84b122219ddf2a5c947121e8e43906c490654551e8e4194125e26f439b315512128223272328329a53523a25d6f5247b3e54548885a33127ed1baf52ab341133f)
(k 9 17 0x1489a841de3e2c9051c0fac80d1f6d43023db4328504ca6e1b9bbc6e8e118350cc40950d645094b6acc5da390cc4541bac813412850db44d1190ea45b21d99681f9ea0f8c67691e535d60ef298da2e0b8f8622123db0863f6672128ac172d05c9da3251d482efbc1eeef068025b12421e947125bbf6d49497e0a4368cb751d4986a3b9390943217410655206909043d03437a10dea57272413de1284a89110d44d89190ad362ed29d090eef952dcd5a36094641b95884257ab70c0715e793b4d5b939354adc30f4421b12419509dafbc32213d1f7aa9469a4e947727226d4a7a4d25ce624070b8ad06f41720d99865baa9469a299a89a5589276b054661eaadce451b296e9a299c94d48e962b30067597799e5db242a3b77796236acd7793ac1cb154eef43034297da111f7b581a0e61b3cd60ea1eef9da088155d67ed06ed8dabd6fda2ef7d9da61d98b8210d276be93b70c1c0d4d9783db14d8fb537425bb0e24355bd4eef1de178869f47920e18a10d1b4a4fb3b4a3649b25ed1dbeef034520e56621e84b521aca8dde5a619a86ac395011342d350aa3b7a952a52b12221bb0c379528c4da94ac48c8aa15ca84da936c2b2b125ba8c551ad482f6695a1210a742dd22ef3f1c1084974e8ede83a473466c572a15ad6cd04a105e76af788495b108563bbca13ca24421a106c57bcdca97d274076792e07db9d65b96f3aeec1aae767ad99e0d3e883fb676962412bc331133f))))))))))))))),
    (k 9 16 0xbf2b74410842a37e00946b704316999a35a74dd4936b7035645210ad41de7e7372188c1ad0d2b56e4213c042d1de6a139fd0942316fe8c211f89b42a70e6e7041a90a8f54cd06efedc353da8c211adba885fa29aacc887ea104a7269d688a6a044e406dfe2d1acca8bfb72fe6cd162952c559315044d299d1938a2913644f88a21d104b2ada90fc07366eb453628dfdb819510d56717041de3170504b76296e45c9590b229bf53c886c28a1211ca141b48952729a60982350944744c1079dbcd82113e086b6f42609427ee32618f8b4ea425d9ad043824786dca8c695210543824217e8b8220ea9a8822908453bb43ceb4bb0e46646a0e084214b5f4cd7108a706a42099d0c78722846c391d33e47513942c1039b0731e1615a368a2d1c8efb7377942391da1c8833cc0c8f508d81b411de7eda0bcf4190241506d1838164a04894449d138da88a2f602944411b377889997e648b44b4a049ae4b3a368344b2a5883b3a16ca83a27bd3d27544c946a752a82720e8fb44a3b4029284e0e9e608cd8193a0ed9e66ed9ca362092bbbc0707424942518909bbc441d188d8ef3f71),
    (br 154
(k 7 11 0x292288b4e129a229b90968439a70a5624f19ce59f21aa845e6b13916a6a5aac47494452c49f6a3ae8a9c466c1e6518fd75946be4754f23546bcdac7b2451a923a946e2592f524e468c68c544b92e494d6b151a2858d65d9234e5ca870d798d171af3b)
(br 64
(k 8 14 0x35075241122d88934638cef198e21c90a71a71d07ae3a21487ee2fbf7493dc95388e92a71084e34efbca1165c7443924b2ee317995f8a51b0ee42961d089f4ebb42c685798d171afdde2f96ef377e99825d2dde6fd7579a74e2e96ef146bcc655ef5d62283eb8f6bc459cf578f72844553b0f5c388869f4cc3de2388734ebc47e8e909f8256af32f904271a75e253975ab73c712ae18b25cba9575dac451759a2bcf4c5ea5f266af3cf126be6c2440514a329d1ae250bdabcf43912844fb43e971af490b)
(k 9 15 0x511149d5ab0d7632d7bf12506a725cebca83f53d55e1d47be7a78aed869e489c45aa795b3dcbe73d86d76b01c959da01cec5f25d63de7788a5f237b66f52149376af2ef6c85126ec71cf126bd7c92a852452582715e20e41c910e41d7c816bacadafd737aaed5e429c4bac9e589c6bd7c9a67137af33049138dcaf12f8973a256b7eb8e71e61c44d3b439279bbccc072f91da6babc6c01f5c7692a4f9da3a67c83927ced35cbe4bc6778bc4deaf1175c718f7176b77962a757893ae3609563ae3b438edabc71d7139e6335952a391c54e7a2ca285bd93ccd634778d793cf0c9512926ec9de13378ef5176761307db07b9ac1b21677952baca14883ed85d6de33bc37a64f358dd972712576cd3b1af5f2377d297a4958ca8e2b1ad305764f31de1d099e60ddb0ee57985206b457784bbbcbda1d64f3dde36344749533cc95588f71da688719529558cf31a20e7603b5cef152b19e627ae7e1c45132516b4c1578a35a6bd1cf1f88a249c51474452b8dc8e23d4d15682cd79e35ae778e18719e65681cef6c95bb2798b99e7b61c6b41dba39e4ea56ed7c99ec31641ce1b6dc744712cca8e2de21ce1aeee57997c55a46a549e7728a4298a859e64ae495b1ba20ed199bc4ec850bc3d7a3))),
    (br 103
(k 8 13 0x6798f422aa9ec4490fc2bd164da9937aad1543f190e4c6c67c3f689936a63e0d283137787cf8261d2b43edcb90d972c9b73b0f8a16ccf9937a672e1d8e49fb51f782404131f86808ed67d5a7e11998cc6992c525cc4a35dec83aad0fc173d47de1e3fdc4f16caa83a1a7cd939a0e8c967d7b64310ee6aee7f6c492a8bbf06cc2f1af0641b3e0fd986abb5684cc7447de390ad241324868d99f0544c15bb31bd9906362118741f358eb862b1bf2b9f17e1d2c4ae7f6c3f04c5e2573e15ed94e0f93e787f57664f507c67a95aac3627cacfc9f0593e398e4f51a9c8bc4ab5f8eef11788cd57fbcabd3bd91)
(k 9 18 0x4b93e4ccb9897cc9f2f25c74a49768a2c46aed1797616198761101d102c0b688091957961987ef49c558942c5da7e649fb1013125c24e4b954853326a1889431a7286bd9e07a670c1d25c64a1212cd52b90e572a9a15f98cf80f9f886644cb11d4953323adde628910b9da1b804dca9f176ef3331ab430b4114f9bbc26332211b521272098dca400ca9532e15cf89548d597f42364b8a5421e043572a5eaee4491974f9998a697a4ba7c946218e09b28d05e299739b916f2e0c89425d106c04e411d592e66625baac018d45a14a6a459c6802a915636acbf06634a6c40ad1acc5ecf8321bdb066de5c0104467242908cc9c1190c50ab2c9e8c0b3704e161b0131ab99450063ed24494e4122ac1d9125068881d910e44ae260cc8caef025911103b223231578911918d5998a1252c49fbf8b429527de1d992907bdc40498d0863320f7874441219afd5662468cc88a9f81d2f0bcecbd1b0741d2fab114a13bb706256b717e565f9173f86b7a107431049783a4eda9372a45e332475616529333e18db8adc30ac133e18a7ede8439264bc4dc0323ab011934a2fe7e2c1e6ab97114ab1d992949)),
    (br 160
(k 8 13 0x8d34ccebf072651a338a9b8bc42a2eddd2bf2b0dd1a47b5c1c7c8d07a2e15ee9dea0b9420e2b5e254ab4761e95e988d1b5095aa907bf3f02c4a468ce5dbbd4075e2dd2bf3f0075e3ba46bc6df8c7a10b2b234cebd1346710a08387a2e3e060a41c711703d3f17dea1c41efca10b9f32576018b23e148c46a56ce0039fbf5e61fafd788384f9f8ed6982c5c3c50b38e2568c6c71c65cceb94229104f4b12659d760a9e9427de0bba49da0f03805511f79e8ef5cabc4b146942b1288ef0f4a257a62887db422141228a239148242a31026f4f42c02c68b5992d63504a13d1f27)
(br 166
(k 8 14 0x71b11c67c11d89f92a71dd2f54a119fe98a95299aa51bcce49497a63d887df4a6a883bb626593e824da6997bb7b221a8230fa566876672a49dafbb32a253b45521f308d5e1f15455c4da538739723622687c1f6da5245522a8e656f43f0fc23670649c3f37150b21e3e08e3c27b32999b507e2ef1f9ec88a2a9bd06cda1bb8d8df841cb18acbb534583521eb2ec499177946443e6cbc92c4f6cc030ddf9f871c703f2c37bf231c4914cd98322926c7e83622a08e44a9598d886c59f4d8d)
(br 172
(k 8 12 0x4b92e5de0e0f317079ba47a1f516df86a431c4c43cac672858abbc6baef07df9198e95218c967284a59e78fba4070782e0f03ae500c57ba578806148bcc8c71039f073942bc4bcebd7798fa638a44a148d89537b7e7e2ef2644dad508fe6a16cdfd4c68568d17ae994237305c41f1bc8df9935e4aa371ec45e29938977942b1152fc7ef448e39421fafa51b1328f5e2236c77c2f18f2f55bbe5aebe58b16b98bbd7748cdb1316d582bc4489e94272455df3e3897a50d8ee903c4a538d6ee9dea6e9286c49128d2942c5b55e26e903e9e381fa1098bc48cd76f8efbb27)
(k 9 17 0xb664250942e849924684547a03c680edde6b8119ce538f3076ef5de0f3b18ad735cdda3e472aef0785e2ba435dda670f45e76846ebaef0f51a1648a36fc0c8ca5027748ce1f2394d7374a7ddf8c79e61e2163ac38b154f8e53eb8f335dbbc62e3abd7e0e82f5e79809bf1e339c04a443d4b8f3c75785215d7244a103848b43dbdbf0309e628838eb1443c67380efc3cacd719343666bb041513b72f5ecc1550946ee641eb88db42910c43da7d3245324881e587c4cea7b3284a3761e87a41a148e3d881f41104410ec8966cb99511aae212ceac43991324732a7a0f4e49d4ca0dade92250e59331e48d391a91c7a51454250a340f3dd3bd4030e23cd7297b39d7885231244a272628a5048a178e2898a522890686ecbd4e70a20ebc43d5de1e85ebcf938bdbb0df2c50b395a0e4ed371426f621ededf977be58a944f564d694251b10de977a95aa1bf27a8f74f1c488f6fc0b9e9a2c1df179dfd998f6a289435e33ddcc85650936515d238deb1f12fe367688d48e3abe7a82efe691338579219eccf88197eb31bb11a6a269c78c53d2c4a4a151c757d2976712eed42515a88560b8d676966af9ea38819edeaf114ab1cb2c6ecd3df2c54a23523626e9a59e61c6f471b1244a34abc4a1286f4ad48d887a51a5d3c71e62889471284bc724a4a1628a82e7a6f10f118ae2bc6bc8d0ae440646ac77491ac51da2ed1c77498a8d1dbbd462a85c49b913163578e380601856a15dabc45e62f323052bcc0d778294f10311e38522b4fb27990c75852319da1a8546d290307bf9f3f)))),
    (br 152
(k 9 16 0xedf957be2f76198b578e2ef06a7d861e8373bc6d0d69d5eb8ab679b97ebcc56e9e39bd59ed330eff5c7a93e2c5a3866e9cfdea6793d77aaef03d0dd7ab1567256d4ae74f7b96a510bcd778a38e1bad75e444ab4f1ee491b13e66a8f45e6f51beb9a2df910f889c6f6a144f8e397ccc76bbf16aadc3ddfd313c579b1dbe0e9be0af1074411f0748a6e569bd77cadd717bed96a265075d789386f861bdb82f1bd583a3bb71323e1758c8343d1f9da2ef4ed3b1623f3bc412289938761efbcd7177b5f3c3e20eebd596e4eb075cc11eefb1d7893d4c7abd33fcb3247cc2f1c166cf8fe6953d04cbc2591306b77cd16f8da6f7e2f16185e3a232578e1af358e3d08b51e9fb2cc94e9fc44519b127c8b7282026836a20b1676641f12af2c275e282430ec3a7f2227d044229a1150e41d2521826564ed06429b75de0250472366e098720f1d1f4d)
(br 148
(k 9 14 0x31c820508c375bdc87cda3b250b04a4f43914943b24232d04cb24764f458e39feb8153d364524a0d08c4d3689bb772725889b825adca08ad1999450e4cb410e419dde65a8572527a315827c4711ce898a152c72c71d9db45104326894922a1390a322c1be21c6b73c7150e2872c5284a6c4910dc534238d6b17671c9c191088a2526474291283853bbc1d148b9f8194505c2a3a63eef330940d092642a3a5e288bacabae2aaef038a1c717231bbc524cae40cdde3bc1906cef3f10454195c91972c5d90f41a3394d093cf83a2f19d6fa2064523a9a2648a3a5b8427c7445fba17bf986e19d741094256ce3ade8435ca74445268586de5eba088a5f721f8fbccb4131c4a528a085359614ec848413f08bfcd639622a688bb23b7f520057dfb27a5a8fda7ae2320f57342425c87a7e5aa643ddb629193455a13995)
(br 144
(k 7 11 0x5fb142a6288b7e2a8f4fda2951d72a71f649a63ab41bd4df8bcc9e65adfeb8a38f3e2c6799824548a86fc799f8461526962d917791922b115270781dbbd4a920df9fe781f31cbc0c9e6638ed15b52a1bf3f1143c512672c32f5c41c7dd33cc16288f93e197e68ec934bfa1b7)
(br 142
(br 160
(k 6 11 0x19c01e3cf333451dea63cf31da6082251c76b85ccc7168df8413f15374d15e620b44510bc1146a427304fca39b423894419a8ef331d82fc4993ee689f79334273b21483fdde1d2b4d)
(k 9 18 0x4d1f81526848fc3351c7334451f8f531d6b3cefcc1669222a4dcf1fdd6ba268ae764d9cd0fc268493cf77942629f86e88c1a1146e4a412b8a2e394262da8cd41305c514dd31d9b72a12908c093f0e534135f1a1d1bf344c568da8be6dd5a38a46fcd16c8a2368ba5c2699aef2558abc6d4c1ad136dcb9488bc49d4dd1bf1f62477696ab75f25c9a37e0ec75ee62b643570578b66e4be37f3cf5cc12e582ce2d577a79eb8a2b9c7cf1e61f36a8839a5cec8121e65c9f8665c9faf31a2bc52f3d71c5adf1228a9c930735ba28ec948455ea1f9588a83a37e5f82cbf11af110454514cec8269a5c9a2662a516fcff5c0f32e59d8e4660ad49e7ae54e39f92263a08a96a9b9f3c42f1b526972d1d9104e25a8a544716c9a3223cc7128883527f8e2e59c152a4fc9b8f9e63944c71e894ab39cd12b548bc45e27e5aec936e451ad07fbb6df5c512087e4145104343f086e552537e3c4711c482bbca1488496a232453471d9105a3423cc489788a9824323156844521eccc89ad917f833cccd60cc87ced4c15a8aaa9d966e8a88cd3e668ad7645dec74dcfdb))
(k 8 12 0xb1256d4a1d329734c35a8f88da45d16d9a25cedd4e587e951b34a0cd8ab70c275e2286798362f79ea66d306d78ede38394cda823b928d292ac7b12d5b219ae447963f04c829b5263906b73ccb36a54a95695bb2568a934d9154545fd4a68dedcb94250e4b5c9d32d14f883e39650e9d49ae5699343a7a22f16c95ba7b62b4ccad50e9978e388a54a689da7622aa4cc9da1f961da64db411597b70a40e1506e9a0cdc5322a0c8bc71cfd14039c5145e20f8ad578b4cfc5e20e488ae3938bc53239959b))))),
    (br 88
(br 142
(k 9 18 0x35344e27a191f44e264c9f41312b8a29721abc9a2ab995481272aa228f482339c42e3885f1e947eb38a44f48a14b69040c3d20e48c74eb14c71e2a2713e9b4cd3070c3f3b51c71c78a6f7b8fdce210b69f4f982551368d1713c9eecdb9f886551e51e82488390b4ca2957646d1e8422e7e2a5a8f78144a551f5143e9ca18425a868f4862a95a086ab50f472aa06982e239450f4aa82fbc135a86d0d1368226aa20944f46ed1d439da489c47941151e482158947b6e3e8a87b927f7a1e4f44ed27048fb4d962e89e85bda8e824644aa23ed1c96e4a0d23c65146713ab4d15c8da425c809f3024a26ef0119d338221d9144fa21bd552307a7e264e5fcc2ac9ce43d21d955305a2cd1fbf0da38efe6099f4dde7a2d2b497643d48b1d9b8aa230554dabe2c541a130c9d5de638b9529dd50fc8f131e8130e8b95e082e0be8944426886c8a835a10ca4116882282290f44a43bbc5114744792920882422628aa4741345b74d)
(br 148
(k 8 12 0x2b43f713d3443e25512d504095b8f27e214d225321a90644c36ef3d0d47fae1a904c1550d4fc85b44132f5c3909544821aa68481f51085049110a68ed4879351bbdc4f4aa1f8853654510fc0fcb0a8e37ace19c675c06b897863a89f87f2d100e70cf96e761872150d713d1b2b57101a46255126423511920d6a282a6e7232a4aa1f16dcb0ce150d48d152a38ab4d967bddf1967a910df0491351c46a5a8bd6851a11c5159f1c452a4da38e3e587a55d90d4e228d6deeb8fbce2152b43545231b6840d2a8424a37bdb727)
(br 140
(k 8 13 0x5b91cc52dee504314f88847b6e1e962bf41dba10f4aa2a0dedd6a68e787a04c4544914d1dbd2145dfa61e8d97130664f89b2991f93744c11c4f8b255a389ededb9a6428981337de39e3256e09a0a66145e6991a8550bb25cab4adfe6992e736f49bb61c4f412b8e49b241adc74537cfde415ee3845852b7648fbdcf07c4294cc285514a1c70f8b243d37bdb7271c44569ef88a4713e797a4dc795)
(k 9 15 0x325ae099b4a53b294b967452775c799421f1a916352bdc3e21cd4b3972bdd7db154854514464d489b5abcd7795a136a72ca96f1d3114dbb66e5eb7c22de8f1193539654ab74c9c65af6a43754daac55baf9e1d87c57a8a1737aab436546f4ad456736542bd49c391b49b7a4c8f49dc956a29b8bd13656d40f51d89ef674b5b134eb75f0c211749d8bd1e6262ef6f12a43e2ad1d0f5177797a6ddb1b49a26af5144c131e9deed04222e9eef094dbb6135144cd31176c9ee4d13ddbb9c3e2c93459a3ccd12a5828a3c49f23bd30f88f55bb6bcc3d208835220936f44138a29bdb87128d28db4214514775a1b55a3cc28d68f12a54222af8d6e9db89a3b2d6545ea8d6851a55488b5a3c4c91f15489a51add3cf0e34a26904a35a368fc7743861c4a34a37c8aa222a0d68aa4d30d4684511549baec9a9dbc714b966494b964cec93744ad1ab371c3e8f91f563bcc1283544823945bd08db24ea972cb9bd6d34c723c9371e54452b48f455de1a88b6aad5ee265177595244a9515f788a33515f7ec8b1452d72c45d9150ed52b131d960e896a544bf1c6d4ad3e6d92940dadcb4523114aa41114fa37a908aa362b5bd0956a5e91e13521cca9528a9bb60855a9a2a918aa3d0a8e215d9268d13da38df132444713dcb4507a4145135823c9e8ede87c47abd0ab68463d1f7ec87a68bef0a8bbc8f2c3dbd3bb797))))
(br 94
(br 148
(k 9 17 0xe41951208e2172f3906f88520d0d9c8fa4d1531cc7031e4794115ddf3e18af2723d268ad4d1e4e406bc9f4f42425042f263b89eeef952f398e89ddec5208ce2399f798a241be206679c456c49c5538f4a0427ae22a34dbe3889bbe38e9cf9dde218f7788a366095c482a9c7b745377ac4c154a28ce5fcf92aad0558b7a7a12aa505e4451fc40c46598545c5f1c70a6df779e87a48d98c8b59f377d9a5495c4a9038bac2e59adf779e8ce5b80cf491c94031288c65442515b2abd791bf66bd9110491b3c10f52362638537e1f110d9a56a53474054d9014513bc0777846527a18fbbc527a326ef02bbbc01459de1b250369de4a45334c5b544b057233d88fdeb1c766b0684c706b0644f5f46c962128c8240bb3677eef054dc7da890d2258a538e688a67c37bd3d0dc4a034f714e40086c942519417917893b40a1eb9de1a048153eb3015136a02a28021eb0281972464e99de1a3ef6781a068267799f1d6e3ed9fdde7a0298afc61a6ef3d0155a8a488343d9d20475d7581c0c055e92749f6a2cef0740556a2aa4172d777cf9189de8a0d1b190449d3bbcb50713a523bbc1a062097aaddf2280addf6a0d9de18f5b7cc91508335a7a46c95449c12a087debf29053a23a2381a2a6a14a0c884e60af12871e7c0693accb90e4d48322208284f3fae208342d22aef11404a52907454847de451aa1db6a373918312122c4f88fbf4cb59de324491419dde422ff358289183a32244a46e43e6bfa1293d6d)
(br 142
(k 9 16 0x116272e78f10af0c1ee1e26aab45167c3599383cc3c4c31582a36bb467e18363c49f1c0ee18da71b70f6af8acc1c1e9470d6628d79db8b82a0d004656e4ef1b77d83a095e62e269b41f5c4d053860e619445c27cb894473865c8f1c7dea3b4dd668ce6699c799b256af55e786b303dd79e784eb7218f1179b76834230182f867a11b768ceb8ce2e55abccce5aaa4b5548ef094861ebd70c2f59daa3678f119abcecf7aaef314715487b7a2ed518563d67dca3caa45ecef3d19372a91903be9315720c9bbc5437b949b208f41e6a91906be906ca26a9e8a21a5c8cdefdd23eb458aa3344e23c4c15f19e23b71c6297b3c5799524ada93c6f582c5672e55201879972bd9cefa41e77bcb906c78a788edc7cf1e4deaa967b3972a16e50bc36fa4ddf7bf1c1dec15de30579982ce0b5c4a2019c876538e3b70c0a80206baca30ef270941c0f4248a06118ef1823ce7781215ae9c700c364fba401aeb0745c4d071da2a49491289e86577ebcf30db7262a55aa0f35f2289c59ed49e25e77a278b3e08a21ca45937a07be8867711e20f1be20f3c5b51445167115c6e4d11a34a3cca19e3838e289a25ce098ac1b507b85f1c798d1d95a93bc3b71c78972c79e36e2de7896a0a8f32e57b3c41f5c43264e36a62b44debab3a1b41c6d1e93579e0d9af101d7c47215066768033d1e4529a0cb88561ed284b6ea241090a4159100ea419269c982913d00d04a91c85623b75106456004758545e2b3d711d0542541277807254101cd5c45daa2766084a0db16dd445cb1d6a4a3d7120a28bbc250701f1c21a32749e72248e4ae7543d0799ce09822bb76dbf)
(br 152
(br 166
(k 7 13 0x41a90866405644d45de3a488c92a4203644d75acc86f5252314a56223addaacba9416d1b4529f121254cba5c9074820c9ac896a95d70748b5a32654376fcdab4f5c4252c4a3913d7d08495549c801a39778ec88a937414d35c1d8ec88d39134eb4aca96b8fc6b4941d17e3a06dde2b3d51)
(k 9 15 0x7852061147ca768e22f030727388a0654af71c55abcd1c1d69da2b3709ca2288dc7695ac927cd89748defc6f59eba61f164b5485be242852e24d1ca2b5ab3d43e77c5633e51f1c1f224494273d00cad1c2893e9ef8bbc0e9de2b1d939c2893ef52386f7f3b4cd6483eccd4e9b84fba4852694476ef52b5328e0383bcdf4e7a84e097457795abec4d28a38fa4e8f44a8b7e06134bcd1c5e62e56a8c1dbe64afcdc7ceb8e2510575a8e1438fbd4ad47df2a53a128342e37dea1477aee904a3694436a56a0940c2a275f19d1b4a91de3b01afb5de4e95aa26d47d7142ad178a1715de56a3af30f592ad371c553af7f863557dcf4609ca6d2a7c44ab8b5724850734ab1cb60c89826d1b6c4fe6421c49c4eb8872a24d1d0e5b64438cea852a1bcd9e8727d2fdf07887d9823d49164cf128582bcca1c700c72c723ef88a648846cbbcdefc60ae504a20eb0596b19107d28838c8ac4137994aebaf11044a452684aa2209c4a20951c995e250aa6fca9d33e2423883a45fe60bc66dc4c7513e27a50b4d52109d89c14936a51724191c47ba606546a6b4ad1597ebac129f40c7d2b0deed28d5bbe278af108352add3104561bbf37d7b7))
(br 140
(k 7 13 0x6f93b48e4f1b10f78e36a33d8af1bf0f40a939826f62a5cf2b438daaf10e54b9e0a51cbc5a612b4d0433da9c8b55e2d3710d35e2ce5bd6a893e385e38e58978dfb3c3d1a24aa24e63adcb713a88369a3b7a0a8bc6644333d8e026ef01854f4b7178e392b89340e9e9726ef21569296e32a28a1c8dfb9569a6e27a67a2836394d95)
(br 134
(k 7 11 0x3703c71c9d237d7c331d4663e78da2709c8a13eef3d0dc3e38ed705dd33ccb72768f10dd3c70d461eb79ef530cc76b82803c33d9e63b4512df5cc701d8e8a2682e48b948406ca9eaf10db962557a9466d1debe19460cdb8a36d096f40f95c35f633c9c6d3b9e66584a19075e2bbc051e8e239953247251a530da21f141a10425ab4725af6e1f1cfa91e4c751add3)
(k 9 17 0x1f49d52e58dd3bd45eba6324ad1c1f3a15e24f309d1cadc300391b12c6f578e5ef86e17cc9834aa90bce643e2d9a5146a45e61e73cc2f646c4c1a55e3979e2789f35c89e2bc7143d1c582727f50c9e43d64b04e6d654cb136445cb6934e4c151a507b3cd824f3bd1b9cb1dd33ccc55c9051cc1d31e61e98a85d118abd3d289f330505789a651208def62bc43de0d324ac768f87420dc79904411da288ac7ead9de606e7c9b3963cf4c9f22b1e433969e21e85c7987b868f5b8e2889a51a900ccb91b13646e31c9415d5cb4f107ce9d0882dd6228a88392209440eb4510e59352338067b4210592bcc8e159bd6e187e77a0e53c646c44d368232ed03091d93b407960389a373c43dc3a15e209ace3c9bd4e7df8dadf09f5c03338dabb71cbd254da36b34ef1cc1d70ac6d1d87a8dbbedee448ef78e38da51d7c3122670693a4f40c3bc0d14982ad19083bbc96778f254a895e78fa139b40c451b48a7b3bc272b1ddba387a1299daf9e0c8f47786648ce339de796fbe1dadf5c7c996df6793b47787bd476952c127798339dba67a9ba40c031d8fbba4893ea3e1939cda451838a8e3ccc731c79ef939c3e495588f31758768563d47c3d79e6338da375f62f34727993b73c951e62886e3bc379da3bc3d72a4d76d0cfbbc768f6ebbc28bed208a24d2dd04158dde6f4741520944ec0799c872421a122253b5de67b0d1cc9d71223cf1ca1b7295ab686d108de241e8eb08df69a38aa2324644a374145bfa3))))))
(br 103
(br 80
(k 8 15 0xec332e8f18ebc42f1c78f519394a34c9e3c3d2fb6f507d1e781e7aebf13b71c7db7e1e9bad175c54eb83ceff79fed0791e66c8ee7684a378e1599cbbf3c2b56dfd289e65e25185e398aa3cf02c2fae4e0742e27c719c579e0eeb86b7e721a2cfba4b55e2639838b2e10ae422e0aa63c2ebbc0f3353041e561eb3dfedcf97a1e8587abc44536c9c1e1bd304c7a095c4421a8787a25030da2836772e4bafc191b3778bbc4f39c9cf3d427af14b8d8f11b32e0b5f98a5e2bf0f65d778fdcbfc1088784a363cc5a978aef07cf165c6c8fbbfdb9f314a95de0f39707980efe8edc0e9c842bf5695a4e06894243a6a7ed034bac2e06377de8e872ddf3e06bf69b9d221aab77a843bbdfb489488695b6ad7c74faf49cf42b48554ad0d1464e32069281adde2df76b778187dabda3273d45ab)
(br 143
(k 7 12 0xac26304f8a455a0681b5b8e1f79f156db9389e5a60a2c1102939575255956b7053e2277a768b8ac173ef279f09d3f227255b0c4f2cc4edc254c938260c8949c91c59f410b4420b8f8265644904190527c2c3ed0b02deb0347c40a1ebd5365234afbc6ca8f7c06d5e38c3179f9da4e7a2f10d98201f6d7889cadc79f2a53e1ea7f658ea3b73b)
(br 66
(k 8 12 0x6a47159468f0f3f6a94ad2fd8f1615d9a3f6c6c356ef2fcbc4ec13064eff68bc4c726958c559af13ba50bf352798277b20b882350d482360f2b0d45676bc76e7c9da0f048741a8b8061e9e178948d85e29e1d1fab2754a8b639236662ae4b560d9cf8c567ab173565583387462e55b3e63c7a8cad3efab3515a5677b262aac5ad59a8ad314d4773e4fd9959660627ed5b2c78f31e8ef459eba3c48d99af1fb600c77af8635c0cc722cefabcb27)
(k 9 16 0xf796a2d8e7ed6182db561d58a527c7084ad2e6d49e7cf427029af16c70f4ab3e722676c2109e88262f14f35593cf972ad8b22f1cd41b0c84c2d47014212b42cf49d1308499ad19274506cdb04d77cfb0c5ac7a8c9c1b2ef04e5d476e7623d32722d2dc3c211303d1c1306884ec0f10476361ed58f8823903d1db70315499b71c8d83cac3d244ad670f55b461e8b63c0c55129589147228ec340d129128a3d1d909380a8f1a884172d09f568e5192e3604cd43cb5549b63b563e3b2ad6a2455b66388d6af7cad37d6b665acd81936069c81a7a2e5ab1e3c0d0985f79ec35de0699d863e6fd5d193ced2440d1d108b46a16a393aa30d88e1e5a876ac7c1b0b4436e761e8e41d1c8d9bbc0c3b1c879592255cef1569d351f07bcd4ac3d6224f5da80a8a7a5eb0147b6a1e8ae8d221a0d5f68993befbd1563e04c7c761e6b87c990f47f3c915e2678268e48af1244addf0775c7ecc1ec896a5cb3a286b522b554191c9ee3d588a3d2a456d98fe799f87466b87e3c9c130e43c6ef1f1e8426706cef1d95a3d2b11c4c9c1303a1e3e3b04c91098f8cec751d593cedbd19c158ec3f0c47b7076ac054e8fb6447da1f1d8fb6779e8679da9de1a088fb40c7622946fb6778c94aad5b87b6610d19588a35264444c9df7e58290f03c9412977db89821133f68e8426385eef0192e5da3ef1d25f7786a2d5b898d9bbc3caca304c3c8b4b92f5236ab1f4d))))
(br 97
(br 95
(k 8 14 0x711c67c9f8f15ab3db0bc6ccc726553662ef8f2c68f3c9cb304a5e0659ab49f0c3747a8ca913a8c84990f30bc6cf5c548d80c4e7c44c1bd884f52b9adb78504eaacd265128f0276ae2bc456dc96b3200eb6c61454212e5521285c7827465584c44da93f82cd0d7109bdb1b0dca92156db95212d693c281b21146bbcbc4a0940e424eab7a2b43e2a98f04c55c3a319f0b664e25cec4f6e01d56af2c10c29831e10898362ef85374d)
(br 131
(k 7 13 0x5584c7da4ae22acc95660b690871ab28f641c4ced84e8fcf33cb9df0871cfe77e0f5c4f983d712d6657883d71d9ab156e22ab1d527cc8f55af1b7230e3563695406b8da9f30e35613c7842c7b75e228d56e221d9150231e306dc845bcd9a66fe0d5b8956fb7a1e932bbc0390a18bc6ec3034d38f0187123abb710c5e1e4eb4c6be1d1842711f788677d5821abb727cb)
(br 139
(k 8 13 0x16eab628cd1113ca4114d8680e5eb02ae4548bcb01b50036a367366d66cb0e4ab21351833660d9b2ca43532c46525eb2c4744df6697acb119c822323ef11b2ca6e5b42f1392f5a13dc89511bef391f795a0a324dacc5e2108bcb3c9cbd12ac2a2335f2ee4a5540107df34d1a3211f7946cb04c8c84535259aac538230f64352af2cb123a92af0465f4b32cc44b733447746a4dacee4b92e4fe611b79b36d8668db82fb1cfb3291a234577eb885936609c466c9bb91985)
(k 9 15 0x2ef6498e260dd98c91b3049c7e6d11fee4dbcd8fcc5e62dc907c7273c0f06e1d182506c87248bb901636135a172c79b2707c6d43bc19f1b429b5ab26c1b59e1c283992b91f792f727a08b3c536a36b1cb75c9e8522506d66cfc9316e6d5789a628f3cb914aef270199e1e4d8dc28a85df3e04ae6acad368b9abcd044d129b53e62ef8525cb99f0f4b59fb70956b56bc48cfda2121424a31b6ac12fccad519b4a362adc219f3dc927d9b737a11e3e34a64d693992a3c30461f1c997b70941266825f887a52128bee6af2cad042231686ede5cb5639be178daae46f6c27cf09c3d06c9c6efbc1b150f6f6de6c5fe88b4c5bd19c4a3e82d7791c27b707e783d2760e1d196a2ef3d0989e3b06c9c94270bbdf7992524a0e5a8f4da128d8a83e27b7a31411c13d1f79291cf8d76d16a9e43010840b1f7aef019187dafbc67178a939e80b2b5724e1b7de071192d5ec8273d04e164a6487cd936a1284b8bb22a21aac1d178169da4e7a609fc5837acb560829fc73436f4cf5193b40d27abcb13eb70fbd7780c0327ab3d27c948c67558d437713653eb7478a8e26747de9567dcb27cd712d58d4978f27c848c8f0420219c14db935c9b02eacf44d5eb3846b713704841383f3c4d6cb2eacbdc3a308c4f4d8fb1390046dcb156f436909188f1b074dc211a8ca684219c6c55908791c0355a1a699eabcb2fc6a3ed099467bcda42462ef0d91fb60de181b8f0f8d184e03b3cf8529a9))))
(br 91
(br 101
(k 7 13 0x322e0b146b71716e2ebbeac9db3e0768b87c0c55b399f4610db8781eb3e5fb46ac4db3e08bbc011700432436e27e6e3c6c4f30c4f0f8de768d833a7aef9f8b17e609f7cf8d83c6aa327e3c168ae7cc14d952fbc6eb672b1a8dc582ed1b9f953de0daad163ef4b83757520a88e7cab06c473e4fdb8b8050307a7e8c173506e3c2455c8aa40f3f681d18c1673f6db8b83f1e211d)
(br 80
(k 6 11 0x658431ea327132bd971b2558247b55324ce0dca84b9bf9f042da108d49c0509ab2f49debbc5dea3559384e14cf84db8c72ef9f05eac1db743)
(k 9 18 0xd4425ed4f817ab0f7819e8143de3a4aa6d46ab25712fd46fa6896a55dfae5c4fa8e60884fa4ad49a20d9081b5aed8af06e554212ae44069e957220db3cbf69db98b576ae23f4da80562f25aac5f48f26522da7d43133221ead5c4fa8e66ad5049922ec554b9589560367c0dabb52fe45c43d7d30cb59f316ad6e8f7926cfc58a893e82e4fdbb6a18e23d472453e458ec3af28210a3c6d99555e251a44194fda8e2a37d2fd36b1316ac9bb77927c429158b6932c53e96ab958b6a18c35baadc51c9b3e96f72abb22a6881a8255c484199c507cb51d8689127cf4da8067bc91068f41475c42f3447a6d4a3c51ef6d1e48610a3be85de1b41265f422aa0f8216b868c50d7927df4216d4f11e3a55b89b50c28c3e9e4371369e8f2c509e1a0a354102ebbc7a0b23cce3d1f559da1b87c051d3056a1a488167bc4a356d3e912306adc4fa8e084d49f2507dc504990f8161fb923ea555f79a63d2fbb240b6a0d83d572245908f26db12650c8e0de44b755bca088b47a0aa8ade8471b824b32390476aca90b8eedc47549543ca328d77932d7ab2ac7a8e4127116ab5b8184a550f1049c0fd58aa1e279db7a1e80d27713e8daaa13aad05f781e4110c436dab15cb0362a1f16086986b7559284a86364645de4a8e5b80c371f7a393812a37d3d208c11be378f5663a3cabc19f006ce6fa3c5c1bc7c305c1e60aac6edcc14da8c9fdb2af0d173b46ed1b31d3e5e148282c2f63c593f2a7bc1b4c93f6e765e86c54818520d9de4c8dd58ce8f5de1f0ad56338f4377481105908522d0328c34d9518bced2755a1)))
(k 9 14 0xa11d85e3b9917783c2164db85deb721ab2867d0c290e2bbf5ccf5be4a3821713f683e427199350ec3b9525444526896e460decb2cd43b07c864721344324badc84d400bed10d686a9b2ad66b1d1299900e8e430564e1b2b6dcee243b0bca44f0f89e8e4342aa066b4d112bf7fed0a4fb82559093eab1117a12d99384f6e36d590dc4d15b9f4b75190dc6c40308c9cbd27d5c48715e2239464f8610886553eaef1549edc6d10d58e2219fa13d1668f2b73c6c4ea7847ad2ef9509f5a360fc31369f6e346b57e569a85cfdb2a338ed581bc9089b7fbc56ef36db24b5b7d1017861ab0c57b65fdbb27067c9f2549f7da45949bbc24091921a14d2acab1f8a26f48fcbc10fb5129d0542836c92503716847de8510d893e61826148964de8992755adf2c9f128ab897eab09586638d8276f0a0887ccf88bbc7454b7cb13a3609db85e2b9f16f3a63d6a7cc35bd193aaef5e421004423610aac7c6eb9f2b4d41)))))),
    (br 148
(br 135
(k 8 13 0xbf07c49c052388e2a638e34cd3108a9887ef41d1387ecc238ccfda623b3a5a8cdbbc392f780c1e331f2a46474ad5198a68df1d2f49c0e1383e74f4a4cd68bc41dcb5e88ed53cbde4d29eb4471f693b2674c45ee276f12b76c9d569bc6d53c1b32ed6f4538793cdb312755a4e0e6768fb7bc76ccb5a91f05c3a1caa48d24d411da83a334d0fc4e1f99d286a1ade9beadb34fce9283ab32f4927ddde5697c7549d352b694343556d38c11d32cd4927efadb53d)
(k 9 15 0x9f0d1280112d69880d5901f5a6246377ec81adde06128c552661a8786c7c550a8b3ad2d07cd1018b88c9f1d0429e4e2dc0b5a626b321a9255a5f15b909460397cc9eec2719e6cf80e1fa48015193adcc431518ca2accdf2b5143f119463d279f07c7b673a188b93d4f95a3a4ed17587989188a661f977d1145a7d0aa9e07df4a39d3103c0e334504a494517a1e9e629882e3f277db761393c3e2fa13d285d91a481c9e6baec343f314505095642d09c254f2c9f12d432c34936ad34ba29676c250344a4e4f1f52e6259c737ef6b4166dea43122be83f16a487e1b25a5114a52531d26b4849da519c42e6eb2797585c1ddde0646109c4063e229981510db845a51d17a2e627e294fc0d4ed681f1cbc75a83a8a63915421b46034fabc4315e9981a42036953aa345b7273d89))
(br 139
(br 135
(k 7 12 0x9da2f19f199669f3f1aa5ce298b773e5189ebaf3ebbbd2e76c0c454f985e23a393e24f89c7f8b66fa35c72fdc1fde2076cf15360f11f30e9bc45daf1c59d02abdb3b59f37cdd9f27c6f6ca72384ebda537883a8f6a53ad6b73c1d569f936a7548ac9b133335)
(br 125
(k 9 14 0x29cdd2f1b72dcd9c96e96f466ed78cbb797453e25b8929e38261e68c51dd90cf270b2dd8a3a1fb3c78d18bc57656e1d783acb0bc67899cbde81e36e64e19ae21084279f460f303c47c4c6de5f44075b837ae1788ede93c492dc6514d71f98842452ef0189e37a09989987c5ae372fb65b85e3a2c967ed82f863447896fb61debcb96e5beed34404266bade78ce972d117ab5da3bb462f10d563a205b44ab7a6ea8cb76eebe195f9e57af724ddc5d9375b24a32736f7894633374bc678b0c33dbb72c55aa71d02e1b9725d7881a162a99958763113874e401078eee2e682e1d2738d1495de465bb14cc390e434b75c9a946420e82c5c9eee7cb733c7e1dbbd43903a327ebbc0646cac0d95db8011a8d8ef6e5c64aecf98b79f0fc14423a3667d93a22e442563c57886a2f1cf1fb3)
(k 9 16 0xbb27c27d75dce88227cccb73b0ee747455029a86b9386a2da93c57ccaf010663a15834b4138cc7ccf5b959adaac86a61e682706af154de88e0349d1405099ada88a2dad27d7223e18327f3a6db3c6b9ae1acc58765e9997c45f5d9085f88f9de93faa4de6a084e2b0744e138d9d9529f1b23b7a675a6cb2c0d118e6f439d517bc773744130a81c478a07744491d97a3da7c49b0c4f8829b3aa3ed1d8a8be23b6b5a599c43bada52d0fcc533569473e0c87d77876311327ce25e96f66825ad687bf44b674cb1f7b37558a45a9cdd0ed9b1694153458a1f8c77a80862279e25b93e337da1886ef7b144c97491546619cd8676ec5d9ad2ec3e6b39f029662654adeb6d49f3ed2cc3354acedc4e74d5e4619384ecf4f0c49e3bdb0c41ba21d93cd75de8897331f8b386b79d1d19d92bb17ac9b524d286618db97b873a0ef6d16bdad2d25d8aad01c2a938cc5de9e1a3df6a27ce92e076b8afdb2bef5a36e925bab497c5314589)))
(br 142
(br 135
(k 8 13 0x18a2f16a8a8bacdb3e6c9231f9aa6760de83a8b2ced4bfa72a4a7bda0d66af453ded598e92d28720f07a8d96a7e1f9196ac962c78392b0fca48bcd01b590e95d2af43eac952dae0a8d3415876f41a966574b4e478fcc50d1438b836a7a0e9bcc090e9c99abd0ff14546e8593d19ae1d2ff788bdfee3e7fbc311fe2eabe8fa056fc74d70d704b35fef103cccf7e2fd7bbcc4ec9d759df32b0d4fbfbcbf14a3cce53ad704bbd5c59d)
(k 9 16 0x508aa0a88cf4c9a950da892a11548b537a5aa87144931d7b449bddd2a4bd3531c943455128e8465b4a13b64c3529b36e6c8aff1364d13fdd35d4e6bcf10f15e33a2769cad178ce84b7ba2136b41893adc9e60b159dc30fc1d55324b4594d09c274f35b5792d4922ef139af7f5a52ab7045509d6a6a4dd50f43b1ed88764509cd41508c4f427b6a08962762d208d48a3242239a10262a27b13dbd09c0b11a28762b139e816bf2dad7117e5e211ef3fda5e96bae4e3f35c86bb22b3b166ed274acd1569195a276798d8af26d6b34b39d276f745e65c2f1b52e56b7ccd7689b342b15ea5a8fdf8ec3a135ef4798fe65e9c833636ad916afb41dd929ce525f88569d63d0bb4ec466395a49bab95e9a84e1d3457f8e7faa1584e3f5de18858477f5a11847bccd1a508c9cc35f8a85ea0e17177b79eb9b20b27a3334d93cee8d9d7b535c4f4f1d95e25c9c42bb1bf06b3c726dc68b17f88fced4d9bf36726b4192fcbc764b738b65fbde4711f9ae2f6213978e889a6e9a8ff2756740704c42bbcdf2d71a36e22364ef088782e1d0f67c93e67086a17fea4f502e623acaddb1de6e90a8043400cef3275c4d111b0a57a4ebdd23da03cef024443cac3d61709dfb36e5c8f15f8f3085b9e739b2177f362ed9bb43a179da1e97a5e2921e908122ebbc1e2db274f687a8443cdd29de111b230b9d94f134478b6edc0f1b73657a6baa364f4bdd7ad33977d))
(k 9 18 0x5aa853a09d8e7a7e228f76cbd4de795a3d2d6a70c1d87e27689e8a91d45b50b413d09ede97a3dc535c231f9e8323a1e96cec798a62ade9c3bb504e7a2f4f474ad2d31d529bbbcc72b4b46c4d56c58aa0ddb8bddde568d99cbbc8366adf135553ba50a6d7b7343a61d683f8b31d42a3c308c8f331f97ccb79b5193da9e9a28b0665093daaf4f45ecbd696992cb1789475ecb1367a7f6a5bb2f148f4b89ef42ac7d6a2c495a6d9393ccfc2167d38c71fd1c48df8b09cbc47f673afa1c88c158de78325a86474fc629884ccc15864fd4ea30aecdf42cc623a7e339d0c4762b40b2b8b2cd1fbbd4e3efb5273141d8b31ed4fcf644332285a1dc32f5539e0f81c3325590d44a0a248b72425096a48460b2f3ccbc32e55a7e5e8ce5de4bd2f437893af1cb346dc45cfb55496e332d73c22af1c3d315442229296a5a61914230303afbc46663f3dc70d327c31a79623e1af11fbcfc3d1fb383d8f1f9bd72c9c65b39243d6f13f5e39e1097a396765ab41c938186c39158bc4f4ff1e2c13ade84479396b6e38e796a677a0348e4527153778f43a5ba29fcd88a569d8424610b0c0c61c78b36e12d699817db678b267b71b0f41d251247a8a7f5e08c9d6e22e1849453fa3891144fad31c8b4601a9c1b0ac9c0e9e9fe384635074ff3e2c3b5b8ce5c5b9ecebe8358f034521cc5e5aecc1a70e6cc8b25d6637b62cc5212da9674e6a4d22ccb148fb6d4d3a7350d4949c4d04f1ea7351bcf0741ee5e786a25c70947a12e3c7a8c2500796bc6ccfcbd09f3c0f3b5c72a65c391344ecfc7a73391a5))))⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem bundle1 :
    ClosedState 0 238 (0x400001004000000000000000000000000000, 0x101c4109400400000000000000000000000) ∧
    ClosedState 0 238 (0x10000001004000000000000000000000000000, 0x4101c4109400400000000000000000000000) :=
  ⟨(br 133
(br 141
(br 155
(k 9 15 0xa6046cf9e5f978f30cc232bccd9cbe6a63c403ecaf49a3655f9e6b978f3265ae3f15333986e23c42523c1ccd57a1b3c1189d74d967a99c47883d1cecaf45d4dc39ea166c97f3e47e2d70b35d4c71133af5e5bec8fc5347885f9cec9fd46a9b8637d997a52e79b3ae33d78727f513de9b22a208d5370c1799cb39af3262905c4788a6c147d9cf31babc45e39e5f12f137eb96ecd678b73937eb8f31aea63c4bd0e46bb21ca6e1cf51b376afc57af776b897aa62eafd9cbd6cdb8d7151198acdbd35ebeccb77ef6e8f2391758a0e15d919ef70c1c904712e8a932c5235e20e914fe2dde0e152dc8f64d75bde8724135dc4a638b384b6f5e3ccec2f501d5f3cf3c1b37db8bdc5d250767b8173d4419e65b9deb8515e2bd0bc8cd74dbf364e213cd741c5d270e59f3c5f368ae8dea628b8eb8be6bb7e6bb66dc789fac5d3ef390e4545120de87dc729b8626974d760b44d14bcf93458a5d60cf35e366561f89f31f8de8fc4e3b24d09a4a4f20e18689cb39b3826cb8df83938de8bf71d926ebc585ea975ba2866bf3d218b7cd2647e79add678a9f314499b71a272ce34505c6f42eef73fbcf3179d984335bf0837e209f5147375c7f75d0a3aecfcd3c8a229bf232f9de8ba552297a4541155e23a96e6a2e9e8b751304e5545d451745287b22e8d4dde41372450c9da0aae998a2331c95a6cf1)
(br 152
(k 8 13 0x17993c462f32f12f179938e24c9a62ebc4178aa5d175e26a9f31514cd35f94c5c8c3cb457536ac97026a21ea69b88286209bc175e24e0d45c9723304dc2327ab9e238944be282688822a5b919f316e4e3789e798d3b79ea9e37a2893b504135de0c894824e609c6dd789af5e76478fc45b0a4d1541bc28bc57aca2f1554199114a64d9103229c14889e1799513443913a3d6e821aa6bc83b1ba88a60aabc5ce43b2096b88d8bd412685f1411b752142a4d5d156823d2e938d14d4c9c43d5f89d04b46890424b73b104ba4e721b93339c13048eb076ac37336accf2f3bf17ffb4ba39979da01f799754ac65b9fb41c3c8507d46ebc5a6abbd2d6bc9c3755a94bd391b512b)
(k 9 15 0x6a04535e45b93c706a4f25219444b5d113c6a704e41d1a934a526e19bcca31d328d49b7a3cdb86661e8867bb82a26085e6cf28e7a859a669cf51b28da656619dde879b560a157abc4c32f5e4a3c115152c11b2a582569a820dc476ab760986d7bd2798c3391b34ced3c27858acf45a8a876c3bd411444fd929704270a48c5d34cbd59e9e53d9b51fb5446bdef332f780cb44127074413e60eea882ca3539bdd1710d19ea5e88ced4408ede44722f664b7c1412acbcd2251e895782a2ca2acd43b19948bc57a178f98788a83b2faf3915e4f5e9ca98765d08d7a6e119981a2539510b4660a9282a232f174a222279222a727a1c84f33e209390a49e67c5f8bf7d7a14bd225048a85e7337a82e38a268dd5e382295344d111fe87d8aca66713577449e2ab2788ad3704a4750369e1d4d0240711a29b27a2283a729a221750cea2ea286e459c91534647501d144519a694c89a27f3689a85dd14f04643d13d3442215847a25a9af21757888a9a174dc7e2299e21157445155e2168cc09ae848a62b3964a6e08dd45278af15e96e9b5251876b72d7941052255d054cc1b06d57b2629ae3f1628daaf645415bd3902a25390dcb54c1c8d4222a7a0393ad0a2a0d9bad74252d42855788397e37a82e21b85e7fb54a08aee88d79e38206f440dcf11c46a5d52e793cd7987883af11c552179ef31058a73a37a1c8b5ff2221ceb853198890a5dd7d1214cfd7dd00ffb407710e4f99fb774d40f11dc2836371d83e2ec845ced0e46cdc1322c3a22c5294d4ac1b1499a69a21146d7a96e5306d166afb49e6abc501c0f1e2cf2b2351bf)))
(br 101
(br 166
(k 9 16 0xb93f36488a33065faef8b254bfbcc30ce6b7eb9d10b466221590c355280a14a355210ccdbad19c6ea315dfe096ac71b68ffde1115a5a43525496a3e3fbc4f213197724be21b8249e5f979aa76c9e29bc92d0466e2f055aa56bb82925f13442a2d744bf68e0ed9bbdfbcb5c168e49680a111f8a6c37b9c113cfc7457464af4dcbdc700cbbcd137d733793244527d495ea9b92a4a9b9113fb89e1da92130ca615dfa6c2eddcf8a8f0751e15df85736f23f15f547d485e5326cdd162f69b8bc66120d94c6e9e4f50c8e802670c8dd16e7043515832371586efb5215b545ea5abed2f8ed8af06e744e46d968e4035e9991e5db92b51ea3c90bb0a3f1278ebd695a45b9072571f5210a3c664517ec72d0dd14329b99ed813218cca6bbcdb62ae4abbf7e21b8af4d74370c8ace49e29b5fe4e0a093ac2f1b818acab278dcacc56fc42f3b935efc7997262bf1490362bbf0aecd8b0a016374508ce6fc3906d16e445c56713c85372f50e59c3cc132b2fe6c0d4faae8ba45be25f139b9125738b822aefd8ab3a3910dc413183cac25330f7852121d390dd16338da6cbf4daccae9433898264609846bbcbf1b3704c03dfced31d1e371b079586e2b33db51)
(br 161
(k 9 15 0x218bc4f2d2bc94323d07a1963214854f0c96e081b2b1486e2f6f2e9fbc097ea5a3f92be846f1128ff7e496aafb90dd560906c56c61a8bdbc9b1597e5e6dd47ed88bbf6f024fb55b4a4d9faad6dcb70524252485e63e29231dae4885090c80252048af852924ff31798ba851e8481b5b96a482a451904c36537e428647bab826a9fcc678372826883dea13f5491ead6e43de27a08ce53b90aed49528daa8233ad6e4640927adc9e8458f309074124f1b378a2cb46e72dab49c13904cad191e8bccad2b4f40985d90e5af6a1595bbcd6e3902574f8e8802232d4dcb5429586e170f7958c8127b821e8563dc10e6d6e544293778c946411521582a3630369e371289e4153279d18366a8a1293b4366e1e9183256a21b81bb7609496f9260dc9983aa313c53158d947041e692353991)
(br 176
(br 135
(k 6 12 0xb7d70bb6a3adbaf74419ed83cc2cc9528c9670d50cf3b63619874ac458bbf072632b0736e376631dae3cc5d6488aa6fc40b19c6c432bb7b92dda6228cc4445359b)
(k 8 13 0x2fc7e27e6111fdd66fc5041319a897c5affbed4d33f12d42d19bf1412d546b424a097ccfc544a3fdf7a638676eb31b72a598cf5cb311b528ef4534f50648c3d351e5f44f16996e7c4ac376619cda8e883ec511c959fccea29a88a7fbf6cbdaa314d6efc44511411048b14f77bf114c33ddfae114a4924628a2cfde56199446cd6b41c88884a3fde114e745f45bb1cacb534f1d7a371f526d8ac12c7a08e4130486cc656aa57a058ad37fcc63fea42318887c552b5025bcba3ed2196a09362b6a57a5a54b1fef4905a364d8488622098cd041b5ee88d720968cff7bce483301088427ef08885f88a6de21aea482a5d174cde43508d25520e914848b04888badbd13931cfd4f229976d45da9413457a391044aa61e918f2b53351b9))
(br 171
(br 135
(k 7 14 0x36c7649af7a1b866559ca78368b131bccf9a2872352ad143eafc43922ff322f770427d5853ab0da2e893c6f4a34f1c9bf34c6619db86613bf144c78ec9a10bc6ac1a916dd833c44f5b73075d8e3ccc13f10a68b7c43de29a29f517a9f3dbb9284c61ef0cc4cbea8b7b439114cc441322a2c45d1359b)
(br 103
(k 7 12 0x279a6c131de459b626bccad47a6cab1de0f7958398e131eaf3fee1a8f4260f6b5729b3708cc6559779baeb9ea0bcefea4bf5be88723db93e61ef0467da6e123ceef0b4fa54dc85b429b130d496f697ea31c9bbcbf4d89856139da0ef5de6d8d9b97e091c8f48c64255f946463345)
(k 9 16 0x2fd7256afff795ab9d13f78cf726bd6a3c844519888299693b4cc9d68b5cebcc0b9683812630a82e2b334307bcd4038b9682e66360b8ac5ea2b852e9786f09318a695004eba26a689fad2aaa68826144fa913c944f158c968266d8498cf416974521b4f15285433ed529163225092f00c860b8d84a5e6643420bc840b4d8a86e2f1b3f7b5cab2adaf86b734d162f39e37f424a8026b84a5684dde956b9095aa3fdf926d97993cad8f1bc6959261edca83e3924584d08abdb9b13e442795b9cbcc3dfbb7f825a6ba6d7e5fd086a25084ac4772a930d7e9bc9630072b21b18462f5de004dc6f2f093f6d5aea487e76a5fd68df7225437092dc916a2a1a8862ade3e93f13ef2b4a445874a44309fd20496b5a1efbf07df265404b4155d175a6cd74d9795a9bc933c10d44d8137f825a5cae8bac06c9331128c1e178d97ed730592025a2e40452ea1f36b99fef07cc5e3610c242917fed3052ad7012fd2a225a2f36d80c7cc352f332e57745e4b506f248fa92bc1e69255b912449b90748bfd44447d48a94f0e8ce8b724219cab7e338ae6c0b6d8ac1b2f755dfa3c0ecf35fb766d244a8f30ddfa4228b0f7a79143a366a97d48a0211090572a450eba9b61d0dd16aee704672e96a1114d477f520257cd9c755ae09b76f73a24f1056ac172d06402491b0dc491b06d3cf782e2d0f78dc582e671b9ab521788d242f1199d1e323d09a139)))
(br 181
(k 9 14 0x5fa78836c60cba856c10f8af9abf6cc19e3fbc2f75f3bfab094688ce08ba6f19d49a27a218f47c4fde63a902ec61b99e094d080b2f078122a5f86e123654ae45ef920c87c6b5666adce0ae9a67f3b906cb35f95e0972bfa908cb52b0de4b1a48431b8d8de3822a03a2f010dc446c7f3c11575044048ce08a9ab5c8fae8ae8b9c12dd920ee0852b90ee891ffbc04d15191e23c109344b964cd8899bc89da0b4317825dde008bc243a36608a9825a87e63382360870455d429098162e098a4af23ea4946cad6097842c701c6cad8cb9012322fc10ad3e212aba95d03719c111e37528a1f9d68fc6d5926496f1e5edbfc130684c16388b6b724f11780236aba9334102e5185a7914c1548e8660ef9da9b0580b9da335ee22ee44f45e08f35de3ed28d3c42d36619062c6985983368b5ee688469d7b69b05ba88250e08f30904352173869e1d0dd1704192490495af15bf91e4af208af4cc19e204d992f16bdc2b18f8260da926e409a11e6364aa84c70f8dfd4832415f83b36b3c12bd6a19f6f06e6ace4a951b247e2d36d9a36ec9a1079942d33471f04c9b79b084524282141c151b19a2c95d065928a279cd985ebea7e629a2b7467c70bcd74a6b7d76493c445c15f3d1b991)
(k 9 15 0x32a91bcdba6aede09b6b5fdef217fb66d95e08134231f0421b5b94111e3f115a0e08014f04d09820106686a4b537706e4e4c15c93b4464d8ac7d8ef36c2636158e41d447e25cad4b9c1db31c73ba2f704bd3e279d79107e7aaad7916ef3a2025047204a886eb52b5678656acf45e7041cda8411c809a2f255c1b93057ed1346e644ab30f4460bf7df313cefcf89a35bb753fcc1301d0c133702e6e14a186e2f9e616699aec39ee3055ab74131d6ebd435159e2361f12e5a38e68e9cd89e1485d0c17330a4f2264b8fad19f22f121a98bc6ce769a69708b82b76386f3967c8bd67994c4f09d98d97337b656a84b7b930da2a10cc5a82511ce095a1da92b5e65698752549e6f429ed821489e76d6e6f284e46c9529859bb565983786372995e08c3a90fcd3c76dfbdbb823f3c7b917cea42a9c956dbad35cbc6cd2ab9c11e49e4115e98ad035be3e8cf5))))))
(br 96
(br 166
(k 9 15 0x3926f7a92224d788eacd9428585d3e660b6d36c3d942df95e8f15f67bd49ee0ef4d81892561e77e0da3c2cd907e818af4d799569d65c93c675cf70e53c45d9b156737eb32b15279d32a4f23c4b99e31e174f2dd24f79d62297cd93d6cc91278ef030725db92d63cb5bf1e6bc42ce167b8761ee3cc9b599669baf5e8169b06ecc540ca95ea990ad903d586bd6758bd47983620af503072ad369d65c9173ae7b8824daf3532e57e3cc24a28f2a92d2bd366e90739035e2bbcc1158798bd43ccad2b0f9c78a9828f2323c577a018abaf5ea2f32f52acae6c9e31e174ad1e1e63c41cad2af657a6991aebc701c653650ac1191f48485299906aad150e41d7af27f70e48cdbb5638ea5dd9a90ba0aa2df88b72c5910760e2305447b23281ebc79bd4967082f233c893ac3b22aef0d8ba16bc42ebc95b321ac8ec9668f34c4ccd8197e3cd7886a4c81879a3f641c992497f165fa2c2c451b2d67888bb70a229227915117241e65339bd11e8a14ba8ba53392337)
(br 161
(k 8 11 0x652e8fa8a4281a96b68f684a41b01c468a199a8f43d05514a133110d4b7451991365825a932222ea6ccb837207c454b3235eba982db22347047a1eae84acb427212b6cc15eb199adb453f8b34a157e09c89108a2822913916be9fcc1188dc8239208b655f82118be8574fded508a46afc11745b4200e4b680e371f8afd8cba2d85492e459ff3176fcb916876ba7f35fba8aaf11825dbf30573aa249d89684c11db26bcb93a96ec96dbd264ea488d932ba609696a37338541)
(br 171
(k 9 15 0x90440a2554ae9fb422089697b4d4533d6d06cda5594c2316aa1e91e866aa428d514ad5d28419369a8f48a05e8433355521990248f298b7bf356d17781c33b718c5d54093d0247e2299ab690a42a3c85548510a2d482d6d1e90a8a2866cc7ad47aa9f664a40a81c84521086e2a230106a120a94846420b6fc4554ab054420268b0424b90488ae9fad1e119097eb95e88842527af260a3c33adefc8c5d33b054a1ada8d19bab07256f4353463c5790b05a20b88ca9a2fb321a9f51f522e9b6abc11d4c1db36eac8c6d2a93655c115084ba2ae0d78437b7230d325be8a7a2c5de76298360c85a78054d8c86b523d128495276ea4cbe801094c8fdead7684e429894b7369a8bd4c7753930453b73da13046efd150856dc75bd9b1bda23442453ab5d304095d1f5d4da7202a52fc4fa36e1745141a9748ba27d3dbf1bcfa1a9f4e43529a285321609e86a368aaedcc88257d1f44615578c6452eff10117b5f8972468f210d4a9dd4da3cbd2a812176d054afb55db91757efa08d7532c995112e57ffbc5d255f885235dd0bcd7eda22aa816bf2ac7576e49e257b1d54150eaed6e081625056fcbda2502c5ebf952d21417bf63084fa4cafc45747d39a149)
(k 9 15 0x851e82a02228f4a9429a823351ebc84611a14bd153591154b900467526a049ab727b4242076e57eb3479724c83b72bc4543705d54351def10178229d4e1d097268b4f78a5caa54e1de86e8f0badcaa97232846def1b9af39344551ee380a2b1b4842f826182473a63681200cc9831ebc41c1d6ef2ce64370b84c295a04d093260a98171ebc41d4c9b6130a2a27abc942721ea4424cdb9bd16b3259e09fcc4b735e825c8cb323287a3521a10fa3eedef15ef9130522b531d8332820dcfac33b1f697a99413047ddd159e22085cac914ccd90a9f2509da6d67b6bcc488f991982410aaf13755b0a60aa6bcc130778ab4c1c3a1be22e71c912f50b83ba568fc6874c56e0ae76e7a8c86a674796ab71f886b6722a98524404dbe985a551cd48390f51eaf3c7a11053204c88915e3726ed08a80e0b4ed08409450a8b5778bbdbb5bbc2e36465a9874256d49526db9af292d4b3106d4a5c7790445d413cdc8a5bf31ee567222995a0e5f97eba5fba8cc5cdd6a8cb923ce8db96aa90d6fd9e144f19da638d98e9705b7f6fb6638c739a94c8b7bf31d6f73227ccbf3457f6f0a464d82f6664df9ba5fc897eb77931d67320445ccd5de97b9152dd72339598ebf3b19d6e5bdfeda2c8c4923ea49b1f885dcd63ad6676ee4319585ecc5d0ad243cc2e1db3df83af12fcea331320e618baf32fd66bc479672641dcca447999f1cd32d66cd33b2d4df3c6def4c36a99b3633ca99afab33f9884c735574de926a8bbc445521392dc763692a0dc846c7265f4db6adcd4d78f1))))
(br 91
(br 161
(k 9 17 0xb9305b4ca1aba876e2128ec388f33745244c19ee38def03d7683e2e2529e089a6e291077bad2a2dc1491736acd0ac4f8291511b44a5c836ab714500b6dc12adc5242fc6d3c7d270496a193b51d922cbf4f5de236cb8e27a0d93316a6388c99e68b55ef136e5c1e2528a5ef378938a612a24bb6c3d2912fb624d599a3ccf88537136d4523a64ed1749c76ce24afe2d788e23d036e20de0a49a2248947476608642544b9388ed165cd5a2ec8ba38a287aa27cc8c117f89041e62dc12443cdae7c5c4fe25f8670594c148ba84a2f145182ca92465a8f783d06905c4eb227cc2d5569e1788da65568ae275d9152799a6cf6a8bcd3459f149124f41b45b698e5e36a06914271d9283cd876a229f99eff10943b0954c5efe40f11b2d4bd7887609c946c3de5a1ea885ec83b5bb1c799b2512d5c5fc84f712d544f796acd147644f7b55f137ff15e21abfcca2926aa98463b138242e5e60b8ed3c82e21772278f45aa799e7ae22d53c322b41176b789c4ca329d99c8bd5492cc524ddaa8e08257104ae23893d246c7e39e2496e4d783371688e2a2451bc5861a91764de204a2cb4f8b88fc47dd97f1110b572a2920f89d53c4f4502ae2825f97bdc5240711a8c889211a89282f4f3a95e91513d30db23f120dc8d5419164b6de97a0b4bcd9bf4936522a6176e08320d4f208f5d401424f4291e927041e699d9079a6735742dd24f883382cd65279b4452c336419d161a78a6dd2c33441c461230d24d9193b51a1)
(br 166
(br 157
(k 8 15 0x4797ebcc5e64e47e39babf670bcf7c9a2ce69c789e2553364da3cc638f134d4c0eb387c8f39de57b5cb95fb39a71e5ab1c3e4799d9a624c784aa6609738e3cc2c5ef598480e7668ae5664e6d2b9e60aa06674794c6c531ef2e53c2c536999cec951c49cda5634d1e16639d972d12b1f23f160a8f267a81e67e3721a9f8df97ec1d18b07ccc14195046d7713ee89461e77e2f32647ace1e638924aee6788aa1e978cc5e7be41f2089b8f331c6635704de3c3712a98a2412b9b)
(k 9 17 0x5ca2c9cf1e6726c0cab079ace7787782c38cf30f15982c6d3c60ae7f899ab559cc84a82761553606018f32f11438a0819823ccdc6d3c8a4c13c91652aa38b0566a20da49587a2522d8269b057c982bcc9cbf279724e12aef5e211772c12709577eb87e3728f30557378e5484a551d8aee40115dfb392a2e9e952a63ea2982923ea89b96a2ad74e3723ed2f56ddfa6c54c79f471b90aefd442f0d972bf3b1f44a169b491f78bc8f3ee88bb7e60cdaa97b41d29b271b4925e37172bfdb3b244bdae2364eb0b4507d9192e25acc96641912456ac7b902d166b9f56660a98d8e2995c83cd7382762ed2a9581b4f079e381603072f114715c97f82061c6fcc1b91e62b338e2b92e7054cdd7884f1d75ab245ae2356e983364c833832a8f3e8da7d3a82f7145298bf12b8a4822ab73b22a54b25820440372510a6abb9c15522c9dece0f3d7de22a94ca37bc2a9445dc1b9599486a7d2d63ccd95335166de09b6aa2494d9ee44f1d714cdc0767bfd914cb5992cc7b223f9aadc855b92643b6aa27ccc15c8575645b05f8855b9cd325832a1b41c8b3701c6ecf7ebc48cc9669b2e251325526cb24e28bba6c9aa5ab5765c4d93f120bc89e6fc706542314c15918f50f94f55ea377fb87cdbafc6798822bd72758fc5aa41030954c57164f51f8b1c7e2bc679857bdc8b4f3d71e607cd9dae43b627a9385e5d23cca60798ccec36ce138252a563c6e4b9255924ae0cf31043cc06531b4922294f64537b4c719ceb7e217b1cbbc5507124a63a95938882b076ced27359b1364e2f13b118d7030a24ea63606c1c9e64f55e2d3272bb3af))
(br 171
(br 143
(k 8 14 0x2445da91c4ba6e5ed2e9c494256d86a9115e36ab25713f68b5525bc881bbf058c96eaf25754f0ac9de0c8193bc01032f264ccdb03878fbcd1c1085a295991b4f277806108d83d3c2d2ef4cca9ef2bd362e76dd49b2d30d83562be64174ae08d9384a2ef2d305d4531a8d96e4de0cc9daa9a617baa646197d5817ab2d14c0b4f3de35dd41717ae849565d26456ab55273d0368bff64aaad9b32094240b1d8da64d55296be895094caad74951a82a7c5c52419148fbc923606e768369f166aaa4d1b715433821efb905c678661a67349c1e8967a8fbc1c251f1d7246f6864241b0cf457ea94892405193b51)
(br 155
(k 8 14 0x4a1d7105cceaa05811551b1b4ba3cd778927d079ae822aa12128a6671b7053cc14508555d467008db354927a9e8121755513f692b3d4551b8ef1d4da60aa9c46c5d2fab0d4255d06dc4373384ae28a277aef0d98356920459c2f1a8365782aa60bf8812bf2b22c6e9ea2a9f30ceda883842299267783cd1ed5278b1edd541e8e832492a848ed9c4a8a37f3c495154799d41d51db1b6af0438edc59183b119b6712f1e6115b41710aa84abda0b711b079b04245d175788e3af562996e422f3c1752d4d51f31d54a8d7837dd60717817712aaf70924f6d0bc6d45fdaa489e8a53712a8d8a5c13e982aa1213ca6e255ab03aa64a94f05d4547f10d5c5a29e129c54c7133a2825356aa88225155bd)
(k 9 15 0x27a954452a9183c71ca92881f0c5db5156f4c961ad4fe6c928d7986b5071545468cc9f8deeb8bd49245a29e5eb0c9ca945dd30d921f7bd2f7743d4887c704288ac8cfe24507b55ee8b8802279147a1128be8ea79608a2fa549f3351a6c33b2f8878cf155ee8ba5136c79670736c562f235ee897b4fa5a9175c2217982d71b558b454278d8b4a20e0ab54513522deb8df8db711b68a5a94ca24924516f6b44bd60eecf31e4578362b6ad12af04af7f95f716deb88e2c12894bf1144aa22249546eb4f249141c5568bef13c54d66cd11c6d42ae8e08d155a903c5a76a63d496aa5c1071a76e0d8eed4dbc12312546a50d31b24b8dab045411355c4156e8e8e26a5ae8dec786a2acc8ab921b4ab324205525923352664441570e6744231b46d12bef2f5561b153547cd6b5e9e5e87db51b09cb524bd2bda64aa608cf4b52545711d4ba5ab45549916a0eaaf21bbf696aa56d02332095d076978b4c1bbf55490337a278646ca32d71c195)))
(k 8 14 0x144c7106d66427908d4410495e08da0af059b722cef8dac785f1dbb95fb392215e08a22bd123ee47da09f36e4b34ae097352fbc4f344c7b9fe21abed368b91aa8972a6560c8dc552b419da1e63cb347e09bb465fb383de841992de44414aaf7043d2a842915ab1ccd5ae0af15edc8a8b9453f8b6d44bd971822104583b6bfb9552e4a95c8f11446c550729233547c4413747c5547a278649e27b7cc5f1266f9a78465da4e3453c82120210576b78c88c34f139be0982c303582178853c4eaba617ea782e4cadc9cd13b5509f823dc314e38ce371293c5541715a88675da4f15519d6f869f53425a9e44f0da362bb3c1548fe39a533398e25b73757c704c13f9b68a7bd441b514c9756e4183fdc058e254f3042420809838e2527a1af))))
(br 86
(br 161
(k 8 15 0x94463509c1111ae9e85a15530f45de4b85aac957ac2536839825c8a6d4251eec8a826c9097657264ae4441246bd45054b52917466641eb88335d0260601b189c5a753d29a10a4a604804230a8885e22a528b22369c4c12af7884d2ead17aaf11c7648c12818fa4ea560825feb7251e4d78e2b948b26f4993250a0e4cde986db139b63742de3253222059b6ab2357e083dada951b6de3709a15d1b532c102c36bd6073655e4603aaef4c90dc2b8852648948b09710259abf85a12d49156bf5d228b44e3a83ccc14516b89aaba2fe44f98a85d7e213977044938dc986b55c92726bc993692413127546dbf5da10662d71bd032ea3a8a9466f270137ea15d0a492992d04c769b338541)
(k 9 17 0x1729e328d644264d53c5de3355a107a4ca2c888835990a14f99551913c559b9a8f5e4a11e90a990387aa9af452909c279e0df83627b3026b61460cc84e13851515b3259ab704cd279e0ab6e6bcad2ac5782b9bd1a70a699a2ab5a04832131b7ed03cf1c5e227321d854df0685049b0d8257136d3c3749d936cdbd7af125a622cdaf1092460ef8b104c3490b364ec4f1b30c4f24edceb5ea0581ea9e77f162bd7898e2337ab2ad3d4c12ef5e638926bc5e6bf07124826f360f7166bbc9b5dabccbf366ac1c45568c14524ec88d0a16de9bef9166bccc1059b8c34daf322f5c12a45328a42a49bec9364f327981e6d799569e607d7af01c6ed33257336bc67b87a490e28a2d8b0f997fb3b6249070d7a818fa3ed68fba24f73b08c9ca67b66cafcd923aba30126e5cad4943eb5d145e26decae8d53c0b4ef3d2798d4356baa9465d3d790a4854500cba7a6b978aacc97c42f1c1a535f6cb926d3cc44b92108f0574c134f6cb5247960a645e372277818f9279df128c7642cdae85e75fb6823cc450d8154f2142a495e6bbc152f3d7136ab4904c92522785a4ae24e0b5c4926ea64288c2a2552482060387879552b57a82c6752bcf))
(br 161
(k 9 16 0x3d0d52211af51464a101d14a4178d9c2966bf5e966bf15912b5662cc1cb3155e2afc1264763f35f8ec64bf29a12bcb560ff31db56e504232e45211a8779fed364b5c16885637072d4190ee091f72461e866876c0cc28670dc6f6c8edcbd6c8563d09214a423508c98223b927510d48a1f15a87c455788ab4516ec9450a4a3c9413e214b246b6a229ed78670a1e8a4a60ab241b2b48c032b46ebca5176415d7956ad2306d5bb27ef038164667ad4fea23fe26e8374bfbebc7d078fed079b1ff7eca28a66c8aebcaf8514d6ead232d1bc5ffed529b28a05adcb5c46ca29f4ca1ac2fef18c443e2bd41c949124b3279058c671c4bc48db224dea28ca67223695e53b51741553d90b71107994caf118f1714507623115d4905447220fb5c51506e4bea7e6090164e06c9e16bcab0d83816532304fb22fc12e216d9882330a69a14ab56ec9190b7ba25faccbf0734ccab323912778a63303d788a670756f5e4772a22fd24290761292ba2e99809492d0a41b9ea57b8892295cded34452c31951a125)
(br 95
(k 9 14 0x18634df9dab34b3910676a7efcd2d56ea25f8376723a2279d9cc96e0d8bce798fcf4ecc336988a3259bf3ad0365e6cf7e37f8234ed46d9aba215ee9f8e09aad1b5b31e41e2fc6fc5f1b504c363b0f36a0daf6e09585ecc15c78422bc10a3826b726ddf83af12fd5a0f1fe24f5599875abf7e20963ff78fc48f79d11f9ace44298ec131e939863d2bb309c672a3c9bc1927adc115b8e3793d53c6df36e6f467d68c7adfe2fde6ea55660aed6b664dd178d99af5b8205c531b4f00c2ec15b9389e67dcac1733b9af30c42bf1b52b4cf7e37acd1676acd992f41303836335a06c9cb53bb307e232bc6ff043f1bf59c896ec714ef48f2f68656782bc4270bd7dc8a85da561494c9c26298b856271de1bcac1c68e097a4fc71a38322af0a74c6c42adcbd6d1f1c718ed5b7911f9add7e5c87afccd591db17e6e3cc6ee8d995ad5c3c113ebc5b9497afcf4d799223f53f34c8f8e39af5e6eb1f045361e99f70f898629d32fcb4daa5fb693c5a6fcc09bf32fdf8e88f8e0df1a1)
(k 9 18 0x4c98637077cef0358756022e43424d4355c9e8b9579e8d4b308ee45a2f1354f0f55401c4697dd7b60f48c0c0591db95e070f591a149d144f1bbc8f3520a7727a5faccbf5e88d4cd46c83972468b22024a913129a82f3dd6073516a78bcc76608c15e6b9cd39d2608ef533d0fbcf5568484af0f6843708cf6441e918b3852e48e451442bcaa8885ccc83bd23427a2d0dc210a8cd57326a1e8ad993b553643076ccc9de4f5e8530422463297247228a323cae433a134427a13d01a4ef1b679a842a13d33cdd4c855781cfd619232d566072fd724722006b43b11df86623b9a94529273aacab4d9affcf7b86e0e0f34f14daf30cd363c4279d9727a279a93b4bbc366e2acdc6ef350f0a577ef3fda56aa43b42838fab91141f6422dcd79a25e2972fcd5b9372314da260b4766841904a366a5a949720defe148c332ef2b6149e61de1a9d838bf374b91ec8fb5e1bb1c072e5826fb34339ca90dc777bc53064ec6e1211952a157af31a30aaf11e7972231e266158dc533d3778dcce7688a9b0ccf4133b1baef0743211a29bb44a29899a80e761a9b8dde90f4760b9b8a63d1bced08d77812ded599a8dc6ff6ed89de46508d4ac2b5f9b8462b3b0167a372844676bbc6f76ef3b4d9a6972b0f032133b14c466a159430a08919b8ddb91e6dcef669724aa30a51e660947e54c7960cf33e8560d034522625d135064115a959d96622abd7a5591dca84f456ae6f4850cd095ab90d9181aa307372751))))))))
(br 132
(br 97
(br 138
(k 6 9 0x2c9b4e27d264ad0f99066594677d15a1788ea494af69d8b8e2899413153b9a579c6c6e421ae95afa166c42f1cec8c5c4716dbf)
(br 93
(k 7 13 0x2cd88e2fa01c884e2c92876fabc407453624a1ba743bb111162e2992f21c297ead1b95ab95feb8724e369c69c2e9ee44712ca46c55a2cd29f32fca75ea5302c4e2f35df1ebc4bf2f7d8a66148c588e5c55a38a46e4911c532478b7a02a74b1488881e864c89c91d71c69d8e5e621c80cbc4c5d71bacbf1cb12e4e4c52527af)
(br 118
(k 6 7 0xa5062ba12acce97ebd10c5e2a088bc35433106b7e28dc91c8952b1046b12920df8a2b1ad85)
(br 83
(k 8 15 0x1623214bd1e0241c25131180e5ef6108543b45fc2abe7784a310b0220aaa8389db52450b7e4a76428420e1285a194e9d0ba9aa6262f30e20ea7dda244949a9d7b1353aa6588963c8d7788f6ed3d8399c230044ab10757de900eafdda8f3159e7389abb218bc47b6279bb41c38eed2163d778aace2a278e20b1c6fd560e33aef390bcbb45132838a2653daefa51b17784a13277d39fb4aa13072f2fc5df7b45f8390abbc244a86124ad255de2b4941c8c0c710bcbc5560e1284c132f1514e9d4f274ecbf2f850361e73ac5e621758fbc1e3c06461e14cbc4114d3c074e4c8da825d9d1549e72176d47d42e48e2b9abb127)
(k 9 16 0x2454e13ce98a191b9c8721143104411cbef1c49d4107bd0324e1ed046c491109e271bbb1534e54af6ec4eb5ea608f329e29781191432a4e4411ba447bb99d310e409d2d481b199110443729a26aecfa1c5743ea9e5497784b37145dedb66dc8935a54807237e462a7149b392e50c9b5e528199dc1276e4110ec642f089894ebf5e22326c8872c54ecc8b23647983bfbcafcf156f4bdebd1bb118a5e5d12446b3329d0e2ad2cd388299bb3f7925328664d8c2811b12c4e5b441128e2ba1288d6646d454115f9f4bfc14ef26c9c4a1d91e4e245f6918fa915290a2a38938d8827d110bfad714892d39923e9390add242ab7053bc56b89f49c6cbd4c90afa225a9a70a9125b10ec653e9397e46118b6f7882bf1b1f4b2225692ce9361d004912ef1de42858bbd7e266e12aa43a469aa2629229a56de9224314e74c55e389727d5bc471bdead2306c311741d0c48a68fa624c839b8fa712f24532de238ec8f699bde1b826b48c5d1c522ad251c4ada71ee38a787de4b3bc9c2c118bcc527b11635ada1894df4c9175f88e20fbf3575c4938dcc88e2d756cc882919d1508c9dc91f76c7d2751ab)))))
(br 118
(br 96
(k 8 16 0x55230783c42c55314bd7a81e1c9e42c799225603174c50307980f778065e0f9703bc210497e2bbb5bbcac0a9b4a15d2b079eed03cd7fae94e7376ced0b3778a4429d6158b4423bc0c0f1940e5c1e25098a163cc0652af5420f1912e95e3aeb13b4791b0567beed0433b58e0e6768583c49db76371e214c59d636217142c7997e4ed482b8a066e428bccd9d70c55e7b610e1af59d66cab5722ee28f330c3c4bdc5562ebeed30c32d48bb8a163c98bae3bc0d778dda1e7762f16f11b58ebd76485b12444d372c4f2528a445838ec38f082ba20c28ba6d8f2a4854165c53051e653cdc879c35783ccbccd936af5db264db8f5a7ef3f7cf717aeed275842791de06368125ec8a757455852bbf07)
(k 9 16 0x244d5bf0a26b6a4794332aa5cb690a6d26cf43d230aa824e42944dc4b9e9d83a410c554a106f5a82da362a97a7a910ac830a2f50a82da4a17b421588e65547a4cb69c86dd09430a9242a0849390461554bec4512d75d8612a64526cacd6ae4158c4038dcacd544512a9c8ec42959edfce8b101ebb327221444a1489c8c98548929326d096f46d31025330a5e92126145d393d2b42a9c8b1552f990f40e4c98ce93b22b2429224a509c9525936a449916c297a0e28a2609423bc5e994da824eac8da921672059290a5117aca6d42a0932b2366289406f4d7c8378f1e106778ba410b26c6c799220dcd89b490950685724daf11727124bc48f6ed373151e4e094723cf1cec852c8dee7b275f226e6455d542899179d62668479942f6bcca1c72fbb0745a0caef1e45c495295ada6d855e4a562c28d8f252a493b5a50bd98b0a1632a74363c968540c1d628f2a59b1e4c303a9130853aa50435a4ee0b68ad2d2b5422af22fc6cfdec52d0c48614bcad2ef03b4bc5d1a83ae9142bbc39372e58a0ef61b90a132d1aeed00ef2063c83bcdc5caf35de58b4cb15ced83c78311c956b33a58c2872ad7917234d))
(br 103
(br 101
(k 9 14 0xeb0a845bbc36cd3dde32255de3bc39072333b4191ca6d778582ddd65da26cc45d2d5de3c97e322ef52d49bacbbe6cdc4cad1e51e72088e48fd3012151f5242cd8d9b260e89a263276e0df8335a5fb0408e982ca9bf2d13b574d3db529097b5637bc5e20f1077eddf883a6370a6c9b2b968df97acba4721e86477ae6c5f4ab05b6c5d7fb43116def04c54725a80e39bf01eb572f6188b4191d267ceb04c323bd373b4a71769fb69d2ff9cbdbda191b7902c13530e6f99f88731e52857041e2bf3357f9e0a8e41dec5d47b18b950d591e9b5e25a8d43915bf9da2f14787cc833ac671de9b1b912b1bbcac39294fb55e0e16a5f77b19bb4a6489edba4ddf5616a16fd2e560ed8fdd631cad2e004ad563ed0b4b9b86eb13ceed076a5f77ced3768ddbbc6c6da96a5a64ed3ed34d221ddb57988261d2d064ce72339eaef23)
(br 141
(k 9 16 0x1046218a142b5391ae86e4f20832bbfb4231a8abb2bd1646a63922ef1186a56319b8a846190e8b1157b0543abbc5fee9074f692f829de1e2e8649c3eec83b2216574047d133107d2709968e2526ef4c8c80b71024a454dc276882b4e69d68762313a79a6b9cd0ba567ed0a93c6f3b6fcd40b4af758260b9da2e59c1916bed0993a08386e236f11941491af5b2e258bee88fb4292b03c169e32e6856834e5e88c3b4f29ce282cdd713c65cd58dc8feae2174aef9837710d565a3aa08e76e0df9c85a1502a3a72059b90a42d6817739a1d8e2359ee5ea673f69720915188dc71392bbf0c43a2fc74e6c4356c8ca91bd0d5222a6f313c2a08d97e8f2fcdc5f34f2a5059ab117562278af26fe147d2e86a9923c1a95dfae83982bf208826b0bb22089e5aaed39a37eb9bd1c4d97d3269c371ddf8fb722a5f8241ca1b175ecec4f372fc9e7a4622174ac4104d74bf91d92b40bbf36504413d294d61468c2de812596ef1c4e4428786cd4395c9e918e220dfab471b91529ca65490b92b161d68477eb93125)
(br 91
(k 8 12 0x23c7d48df972bf2d5788a8fabf23244c1a5310d57db94dd78e2793e8e27dbde68aff0c7d55bd02cbc47d1b0041e78e2f32f15de765ca84ce5ef47aef1544a0e46529f491311f47abc57a6e5e85342b927bb1939a508d6d41adf9ab42b90546b7a6b89c270107524336afa34542b97d553256a5eae4c4f291a5d92f4ca03a6b6af26ac88d927da87c59b426cdc835d91f8afcaef5f4a114892fa3f17932d2d3942791c6f59a095c754bd5a9e99aaaa527b832bd43cc070c8ddec3e6b55e9a2bc63c5a8cb88322753122bac0b5fd393b4366e0a9541cb5272b7db1)
(br 151
(k 8 16 0x5a0502c5415be9890a429ed6090a4e76428ad04d9074a12aabcf6d427bd0bfdd2bf4572aaa52f5246e578acf5e49b2482a7b32168dc373369cdbbfd1124552d154267a37a12f784ebde9237292a4aa830a3243aaa639584c320ae1401153716a56133d7d11214dee23553e90a119f557245515841853eef31f724542a9a70a7dde62ae4938aa188de14389bbeed8ad853ea46946c5911abcaa1184e6eba1ed6856919e8c4ad5e9bbc8dde7a38d085da7a5e9b88856cd2934c575a13b6506141d9125)
(k 9 15 0x562317ae23c959b8912b3134cecbd4109e6e429d9227935208520927862f2bf20ff33d60a8b415077939a8a12b410ac157b2ef0b43c85273b214c5f68fa850a81e7a67634df4c427b8857a6a9350ac4ed2b850ac6af29141d90dc150b50491312b0d46e46509ddef325564f325e4bd412fc5e2a5790dd3c71412944e7aff98761d8dc23357905492274f194fa1ae68490a2a93a0bed1042a3f3a0ded1f3154641a9f32b6f689b35c9791046ae291374b5df764653e87641fda278dc56f78d9b22e9aae5521a36a69e0ff5377f7853de65d0a8564f7b0a17ffd4b56efef8510596847164bf78f37a3dd087c6e5f4c75e86af27d32d28887a428d952a6428ddebbc2c151b372b42aa13748125eff5fda5d0a95b4b0a562b54af25ed85489191e0de3c2c8f1b098c785532b4c75ec295939281deab371d8fb48c6f38f0f32705de19853b1959a7d3704c66c2a99387a4622074aa622d208bd48560d39ba5820e2f15faef3b0aaa5311d81e6a461057e2234d9705566e26d748021d8f2159c9c6c0f214853106cd4a73d2317b0a3d94ea54a1ed91370fc66c5a3266c416ce986f530a5cbc94231912725bb)))))
(br 91
(br 139
(k 8 10 0x79208fc4a47a11854c36b9f8deb28c3652757ae3a22a8541ada948f45efbd2f582d5bb3573d966cbdecd335b76abd19ad12caa87f5149f3cd5db1154cd5dd9a12bc6a55925b4b5509b554bb3f120977b6cb7231d6a63ad4f53ab22d4f5c42ab652e020346342164d81a1aaad085646522f8d09eae812553788a5740ed04030ba1af10707c76cba41a1154822a3465cba7e241bd65c5)
(br 124
(k 8 13 0xa94efe92fcbfb95509a2ed708cdf78942a9bde2e849d552be8a94918b429d52dc88382ca02139d7bd35f53a48825d95ef7d1abb2914da109492ca162d4041a5faa8b24a6528562e2038d54a4d913649b3a521f53aa52d57f227ccb55e234ec47d914d0adbc409bde3e94d094291639896a58a9716bcf45595453625adca84a11f6d4b59d712d43d5aacc88de2bdf4238cea9594542e9a2aa1593d36d458c79b3425a9764d588bdfea8bba12856b7e2ad3e685ea7a579)
(k 9 16 0xea7785c230bded2778ed08c43176505cf29de020888c59618b9e8bac0e5ef174b80e1897581cae73846070bd580e50958ef0c2c4329d2e0c87783897558c8ca3a50949b859562c8f4778d90b4f02c52a62e136f686a090105cf4038494959bb415973d38dc3d17ab37585c240bbd239da6cb1c7d971e4ca0e12f7a322102c94a12937012164d5785929072b18a07ab01294e79b8da0f7e2eb1b69c2c8c0eb45e4a10b36534a138e297a71b12ae745c0c50ced2852e3bc1e6a125c533b4c5ab0b1352e290301c3208818da2c908943216863287b4a345e764a1552acf37bc3d3694919b229118aa29530250c5c654b8ca291ca08874250b9ce1941c163cced7797a9b01c74550aafa9101a127baf7b2862a12853c48d0a49042c11b88aac3a13d01c463cd09493865509b297dcb7a4e90ef194f23b479284e3aac1bf276858772e5a3ca452e52a9c7d3cec92f8b42120ef079a19b2a60f33b36ca646bbc3c1d1287a46369b85cb422e508a4aca1284dc7d2b1e603a84d9171e5426e509193aa12b7e2176d53a2c8dcf4071b9429d1b0558a354e8ba793a82e2028741d629b8d9431b342c54f172fd4246509589d59054ba3d4ea7b889e10de49a2e6baa0f36297ae2509e5f8817a138962f291d54902d422850c5c27948d85de7a460595c799a24e282f4a6d13d62e22e8f435659d016bb225aa94bb3d79c163)))
(br 112
(br 86
(k 7 12 0x2125148b5943105dc4d4ad148f26aaa1a85c0bebb0cbb1f2bbca135d642c6bb16641df5ac1ab0b2b1171e4dca11aea98e37ad1b706fd0c2d328fda4265246ac2c2a5490b625ab0694a5340982c7980b4f26bd88607ac9586e4f2ed2fd77819e8ca9d2f562e21c4db92539c4db7ab1ad0b4e2bd58e08aa659941)
(br 84
(k 7 12 0x49208bd490f554822a8397a410f9af4f494491b4ab3ac6e9c254286c6e1280504bf1b8bc46f9e3ef7e2dde11929ed880385a084a373d9d10436970c4a4429685962213d2445534d767a5d7e0f2bd17bf0f361ceb03a578a5c1761dfcf901e175e26bcb92e79bf1e22665ca163ae935cbfc72765d7582a20ae907123bad7bcfd6120f170b43)
(k 9 19 0x255de1aa7b82a3ce9c1ad394e3cd7889a41124a4a72d1b03be84b17d4884431168d8cb3a2445452ab25173768ddb8ebacd763ae9275a665c0a9282a252109442ba5bb57780aeeda70a442bbd2e364eb058bae9d8e97095222f3295de060f30f117d9423cf1c1e6bbd2e1e0c844d7852082ea14567590a3cc018f311748415108171e0329072f59350a50942f259208a9320a9a908ca058854afbc658515af29115251e4ab3c8786a972124465a155a5c3579092fd2e1a9f76448d0e2942bfbb4e8a9885edd50466454d558818b291078cc884110958e48bbe94a45d0c650caba5fa5cbb4bceb1503beacd904115d91b57ac5170a77c8f527ccf1bf35e5c0c50cbeef06d05210c8a577a181541376972977aac654ecba18393adbbcbbc3bca567b1449a7216c53a06131110c295e87b0a070f4540c94494e75fb4c43792ef28404bf104922e5faed150f2872e366e5ef29d62149296225114929c8f0704b7e2e9e538ba8f0844bdef4c81a3ec45d9d110bbd4e067b47929e90aa502cb41083a3c2114a5c5cc44f0a9e94a15354d23)))
(br 124
(k 9 15 0x2a50b4ca51d0a57bc2a569a046c54d350749e6e539d838f2509ed1e73c2bab0f46ebbc3d488193ac51584856509e8793a1e926c47924d0a44bb31152513c52314f48c3d5e87a551507593b577bc3d0f28424ac1d148ce4a3cd3a74ec44429f4429588c7937074ee9c442c9047a561ea86c5764a3e83a46429f4ad34a7195ae42d3a495a8242b4c561d4d2f2106ef23c8980301287143a466ef0a95846312d4fab22f695d0856311b9ae593ba7071e42ba10f4b5429f6fcd3a1155c6c4231d8b23d2b1b9069c44719d0ec6edde2c8dc1c41170dc2edde071d62c8dd7786e4909818e21e4a01c77892150b08c16388aaef04c2a1e278b2495de077aef0b81efc492c858197968e2589e882ca389493a3707154822c5243eaa9d9069c412ece889429120956792855e7b629d07abc4c96baf3104dc0e1eaaf1e9c1de790987a410bbb251427a58952fded3bb1b6ca85c5493155a9d3161504bc9c1ae282ba719424352f4befc155d9238a4a31616c52415194f26a3cafc79153b550b50a3ea48b13b554f0ac79307f6af479b110df100ffb4420e8aec77984606429969415bca445534a718aca53ee95e20de75879271df566298ab1a1d30774e008bdf858d0c286e01650b411b)
(br 101
(k 8 14 0x158337b4a9650225613012acb2161e4a62e29898f246123c8c4bda563c91def13d68484284ade4fa15c8a7454118537ad7c8322924904f88f20b1de008a4d40e9ed316aef79564217ef2561d14e6c54a108de45232e2a6c791d099da20a4491650b44a0b84ba66a5f8748c355ed01c04ade4410adf415c2d099425168ade42c08b4d361d793e86a37914e8a93a60a871458b073d57529b2986a072ff3cacab6ef0dc248ca40ca90b42c191de128642a0094818ad188c8842508cd84b8a860ef0054c862e2a68403049b898522d276eef0f25a47e7aaf6d5e16b6c2ba62c9246531c50e91aef)
(br 141
(k 7 11 0x561482d3c388aa1e27293b00c2a2b1d813652c4a49d04651480fb24cc28713d14c7a5246388a87a2983c56529731bde05504ab3125ca9c5158ca18711911846b20aac4a421b28872e624a699c46504a7ae38a148f42b41a70ec43910f5642b41bf11)
(k 9 15 0x13b4159de108188cd423310026aaa0e8c4524e7593b02c523b4109cf20e8541694a5d778bbc0e1e3c939d8c53b15a48262f45d3c313b2848ca12aefcacf485410c491249049c42a0942bf0aa489db7e244243cf4ac79188f22a489e852075de188f23d14ded6487841a114939d82b49314aabde07977949e8ec8e9c44074b93ac642315856337bc2305d9419011e9361650b665c244ce282f360ba5c749b50958a97e0b2b6ad2e4263b14c5370777786e6ef048e81de5a16aa427142c79064aa2abde1e474241d210702bbb5bbc088a842020e573b44114e32628a9a89279209693655679080e051e4d4423a2eb6eb4b81d1de9b072b030463b45ed5cabc403bf079858aa5ce2f10ed05ae902d75e3847a6de42a655e23cdf8383b5860b17078cb8785a558b48459193778f2463e90aa8220585cc443360552423191b392bda1931c55de8604964492c8f2591e848ca3d210aaf29115fce1e924492c848b37bc6d328f484593ca4457240727876233705c567ae22782e863225d0ca13d19c3d2b2994e8642a453f24119eb882a321e389427a490592b2f7919e8b24f37b12846a50812bd2b2ad7a467a02cbb4ac46934e164dd2e1743030c4310b1545562fe72a4aa9bc923dbb5c4ec4907695b5e7a4662854b15db14f4dc0350942ad9b00d5485c5435de38854bd4f2a992925e9e87a2798927149eaa92d5227cc853c8fc644939219bb124a63ef3db12725)))))))))
(br 138
(br 135
(br 161
(k 8 13 0x7a25288a2a61fb54a628a4c9c9787531918dca32f0b144e226a999c28a98f11f88a2a766363789459b19c8a51e26c878d98fc5aba6a2561797e4d1f4ea6314d474c2194cc4494db31b2fc4db309aea3ea8e995cf717a5e6388626978f119f4c2c28a98fc42558db99c788e267d31b2641e2b3752cd8c5b8f10a69b66d3512b9ea27d838bcfee3e2339f3144e3b23c4750ea2a7cd7a38ecd989271298023919b3e99d89a4ca08674d26476822a3317980e8638a64310ad197860989790e7781e761a9246d14991a925bc1b379c4b3249c664d105c7423452689a82ea725b8ac2b1b0576e0de0a6862a1599c8deb72551db)
(br 101
(k 7 13 0x163cc0bab0dd7785625210dcfa2a0f6958165e1e66ad41e218bc7d5095908523e958a96215e09a2bfb71b750aca969adc1db55d330ac661b8b3a306f056e621d7539305662e582576a326cca475d12cc6d8c370fa53cd326d54a752fd6666af5f764bdb12b14eacbf1f3b74db8eb8212a94cd528f158a98da880fab08ca6078cee4b77d5f8586a7d1b45)
(k 9 13 0x1d85e6eb5a12d6cd7e50b4c3b0646efc29b35106e35bd05782b55bd09a2b5b306efd04bf4a9661ebbf23450fabf512f41ba15f9a366821888d14a14c8763e918677d1518a289550ae932e2a61f572de2eb187a8ab2285759a1b966f4da822f5f425b95139d92f42e95e099ca649164ea1e94d74a24a9c8b7412ca2d98453e63aec8bb7b7e2ea548a1b9296e365f32f08a255d0dd64a27373625e835bd952f56ec72dd83a6638bcf076e8468eddf88a5f122e0857325fb45f89a36f66698577e17479dc88a14bad9d88fabf2857e763ecf513d46c992bb32e5a64a9f45db99ea3ccde2d7115336659dcd596ec1307788cd75b35fedec839b91b231b73b2e4fa5f9f4465facc54f99aa994fb1f67aec8d55adcacd78958fab3158ecb99ea365a88b7e4cd9ed8f143)))
(br 123
(br 171
(k 8 15 0x15ac10a4f4bd05733660db4c2b5f2a306cd6b437995b4f056f42bf4102b6f0af46b57ea22e99c38ae9e84a68afcd41b09988faab1f4f4ab3123172d79e2ab330ea112b0daacdc08959da88751b0a8b4b9333f6add921551419d052ba1bd64ec3d2ea4972252df4546c4b912878972bdc3056ccc3077b79774c9f2d3077e193366699f5723c4bd639723c4b9c369858ea6f1b9ea03f4c0795e19d9bc42b1aeb95b2a2f16f12b576ccd7b9ab2f8b4415d6addbc6660add4261d9afd776d0c118b9926a68946b71703cd4cd599a237ad06c674256ea36edc3714958740b3ee9ae9561b1a35a0adc9aabd7d2b514d1a241256ccd1a12f6fd8ca535c866aa4936852a12176cca57d4a8e82b434a82ed1512852a9a621aa94bf07a194425413b39)
(k 9 16 0x304c15b856351de19aa0f7c1db430a4762f2a876867a5b93d70437bd413041ae0a182b638df050654d7062362bd32df6c63ac9d9563b55285a617d796e62bd410ac765b9b8baf4546b4209593dc0e76432b4bc004ad046c434c932760d97cf530533fccd15695a7656b44a236bcecc431bb44c34f368ff330d7987a0dd0f6ef8df85e1b30da2560dd993cefc3530cae54db1496e6e7f7179d98365fa35a5693c6f4a12d304541695a546f16de0add8f5abf750862fa15f982312dca6b42f55862bd2bb95d2852a737c5343115a76b24c8ba5e2022e9b846bd2543166ba394d0ea361d9d4542b2d2e4ea66599ca086efbe7bb44d0a97cc1c0408cf113173a24a2f49a564cd59b96612966255e64f11de59839597b56466f7331aa0e762decccdb91c5ab7e11856b46d467431046356cd78abcad3bcdda393b0d42236a25782aa2599ca084163d693acd0c746cc3bbf751444663adccc68d6ed95ad12ddf4b95d1c95aea2e55aa2759da326e4ccac2d3a8585a68ba972a2369a5689ab91282a4d2f1492b0e4ec992f12b4cf3d4563b1b2a57e68dbeda18f131c3d28918b2620dd64463f5d74d2fa82b37d7bd13463bd178b8e89a6ad3475c6ade8bd2b230aaf10f4862e9b9f316492624f36d9bbcacc1158da6d99a2638f33449ab706f1cbd68ebcf13446fa63a9a6ba39dba113cc6c75269489a433a944defcfda1b2dca43d371467a4d6f10c76ba37998364d51b9b1))
(br 125
(br 171
(k 9 14 0x18af4494ca18953102c24e574189cb783959268f5d4092e534bf66ce9a2eaa22489a155d1647aea2c925bcc534e74ad751753544519f12b4798feaad5dd302572a331c79af51d413532188a75379b932a32f1e24c8b93108a85775c2c393a87125450dc9aa2373d4750cebd8e2ed98ce1cae8cf4c5d14d79e1872d11796ec35e7465794d6e671ae734638862331e2de621ebe183ad87a73e4956b8af5d2bccf9a5b945f88f1176cc7e3a73d4ec5d0f5d4496f064134d4e9d43d4eb789a110f51354ea24b78463897a289a531429a5e379bae85932752297ea2363a8468a26514f406cc4e5467798627494ea249caef0946c5d0e68c3cee798bf11735445934545d411a88d1512b1d47a4908c528a161897e8a3634d24ece4392a42cbd175453b49d332b0acce369b3c40ca89640bac8e25d2512423452fc5132921d86ea531512a4011b264ed14c51f8daac9c98ad16485ebfa1045a3529a2e8bb522eac95ab39943db)
(k 9 16 0x178ed547a5e95411d6a2d498663ab4febbb9b32048123b3908d14af63ab4b5b75916b6ead51d10df3208e64b72dd55788b3995b932a662722bce49931450c57e5ce697266a33a14863525fb456435f34046ec79919b333a578c3673b2e552991b264ba17666bcac638ce65921599ea76c78a196e69947af525be896e6de699a63a8f5cfe7bb521d6a744955ee481653125743e28b737c4189c8312b510ac37a228e48a37519d16a4788c92b9d4d174a3bd2f1118724501114ce222f45a332f4927229925168c1cd59d5f88255dad311155a249156744a92f4bd4549c92f56ed5092225eb543b09315d1fbce4fde234905e92628b72128e464d78c4db230bb5e151888cbcfe2b939457136c7ef5e22a229b672464e8e4c3179ede68a6373e2218dc7a8aa453e6668a66e495e26261decc99a56ba8095e23facc99b72625cb36bc64a4956f4e4bd19aa6668f1b94d51c5))
(k 7 12 0x1a3117754ce1589a86078acc40b1e81a37433904c6e00bf30ba6f2b0047bb63bd90ac1b159b914644d3941c10fccad60ec86e15228ca086e4531b1063b20dc57b35a134c68c010c80d2b034ef0c8a1dafc392b37c159))))
(br 135
(br 103
(br 101
(br 88
(k 8 12 0x3c9f7aa47206804b737795d3946b7291f787896e16fa1c8521e1486946795489ff75d64794e7d5d0ac52725a8bcc75885afb647d28bdc5ddadeb36da67c4a7355cdb9f305c0d3105f779463dadee44cc7034266e3615a3c213644f049e2bbb7a704ca762dbbf697e7df4a52014c47de7c57afb7b40d26c94129b94ac5292de9cc462a14a4bf4dae4dd4e62da96efa261b9774ea133df40d1ae296f73bbf24cf6b87bdf400db86b834e178dbdc97cda62d4aedefc7b5a992291adde2ce802099ed097769366a51826b7b90d45)
(k 9 18 0x1bda0d10464011ef6ef0e929b60daed0f781764524e93abdf8a4ed0da8ecc74d3dde2e26d4e4a10af79ecfdb3b410ded0baef3778d989522516b6e4282078844a7a4da769b6251b3513157bbc9da377aef1903494778179da12b77aef0b0943acc13eed81b8a5296bb60be2ac9825ed068096e3bd146c05df85fced2ef0d8ef06cbbc0714bb0ddb81905c76aff7594ebf9da5ed18aef0d46e6c190b9b63752266e6e9bbc8b6655d396f723da768297b0de7682e367ac789561b2dc4c1b55eef533f68367ddb375bed06f14390046d56b23d83c4c2545bf1778363706ca4c48aca6ef1282a013737589514193d314e42c375a99884a7a3a461888c0d058642142e9cc47bc1705eef0e97e27fb4310682c5ed0cdf82c4c3b7bc390dd36261d15053a7312738c9b93e85aaf778fbc7484bde150997bc266e6ef290e4276af604c3add2bc40b9c854371e94629cf53898a629310edf87bcb220eef0ed5ced0825220da8620f1b72c59b834ec6315f44ed5d3cd380edd65ae78299da53a7352d452313905d8e60ade9cf43ca729882b3c13067386e70d5da18a14820fba4b719b4ef9ca60e9e41d41c10dc6bafa6608bdd82a7350f79c806aed2141ef68fda522e793117b57681c5da1efc137130edf86e5ab394c31c1ab1b2b))
(br 81
(k 9 15 0x1394cdd7ea375b249c67a6629759c67164acc53313cef0cc5914d38b233c50d1047a1c9a9644ea9dc82b4101aa78b0b7a64a749d139a94e3a6e8753a522e8673ab20dd74539db91957bd4a298e90a45cd326f4531acee2988362906c7b5566e0d99c390b099383a5fa3e745f9ad297e752ea9764598511eb2b9279e2de958389d3514962ca2754a523dad4d4b51d0dc52cb8a13a12133501cce3a6286f3a45592d46eca06b345315ce94df839292788d826590e958853da531edd9b3574e0f99eb2986e22ac96e537e339778e836cb665b99cbbc2b22ac87aa72754cc5b535034a40ee2add96e48c2b11842822794892411bb28a83520de966b9dd1e96e19e9872cd1b5599a6eb66e98b21ac90995d387a39d9374539de104f68e43442eeb357a626e8b727b5377d3a79e9dd8c9dd197357a3dc5a1)
(br 91
(k 9 17 0x7bd9a5cde9b27c4236c9426e1ef58aed4c2b11d3ea94223b53243ee64b3cf8def068742308cf89ed324bdd92f542c9d50503a46a15eda8b2378a48e80a1d6c8381a1d177aabde0a620e834170682dee282e068bb45cc4320b88cdc5fea9a631b1035a78a5fd3958abe87dbd314c42a06d0819bd0a8ba7de050a87576ff93140da1074567b8bd7d05504bd0adc97a15c505c8343bc46f31456a65e75ed3147419051f78abe9426fb20e834a5d43da1f79ef5d2f4621a3ef14ba85ed0b0b9887dc7cc243104ba8a862de88f1b078f22e2a9e0d2f4672319034fbcc476740bd0862ea188a8623b4a0d834071493bc521e272768ba780d5eda80e235ecea94795e9746f9d5283e3b29d53be848bd5da761ef069395846b529e9524d4bd2d56646158a83aecee8e8465da15ec8461f484958abe87d31056b22a36414b37b8a0748c17629886223150543b7b720a8acd552ec94ab5c5a13d)
(br 76
(k 9 17 0x6e12792f7a093c530347781a315ef0a95804233e8e81e5eae4ac022e4ac74f19f30b91d2b26c4c1d3b08c2a6e0a87504db33bda1881a4e8a105737a2980457ba0ef15be8561a320748c214f00464351327995d98467b17bcc4521d8a482a629af15de14d798b8535d217c71f8b7889f3611992638a29d0db90a753749b4ce6af705566e2de6c0d013342e3bc3a4f763a904bde62acf359462e6af5145f98b15a66bb182a45010797bc2e56fa158c42b29be87cd954a451db10841e3cafcac1ddf9e46619be8680a24be97e7d3505466ca15a6dd43532d2ee8024eb9ee1b8c4851511db81ece0992462a62ce14297d215d4af34072658a62188f2562a231da70ecdde6205cc74c2798e286637630348215055140433228266a1e338ccdde0d05d4cc43533898e80e0f1039047dcd01d7a0398df9a8d5bf1768b8a45453e680f7e039897a66411d2b9d)
(br 141
(k 8 14 0xb93e8a45bdcde9a60eb4ff89f687a290eeef0d4ac8c3b0e8fa588e958761d174acf583a539a96a76411de2dcd5f68a8bfd93294e47ec9a87452620e8ce3d13c65372286e13351eaf10ec663d2e87ade7cc331b8f48bb24608f14232e4ac2e6b7a2785c09d39d8dc131b8ec7a562a6a8a4b7334b7bf3e66a1f79a8a4151db9354520a8e94e6bba1ef59034261d9a94e578a637bc148798a099a9148c14989383bc2355b18fbc167b55809b8264cb041a8aa94f998af460b157e6a5dd93b2d592b92e734baa329c537e5f956bf7d2fca4c15fd3989aea73b17e6a6e4ef2e824a727412b07)
(br 66
(k 7 10 0xb945270740f7d1481e6a6283d148c1d189d86a138ef036a4d301371bc20b7dc86a41a10743e6766698be83a29b32b02c2609c2cdc5d0e83a450b559183a5d03a3cf5c4e765fad4cd8533482ea3cac57efa5486a413ea69aa6f78d33e6c9d95d2ba7)
(br 61
(k 7 10 0x148b93eecbef0d45abefb77ed0fbcadbef43519885371e848322b3b1b2a9210353b4dc5627420e8ce329bed856de1b8f7f68ce3b016de00aef371edb918522fef4bfcd7d3f78a7742eec8ce840d15e2988193b136266e1e918767de1d2b15)
(k 9 17 0xadf78161b998829b2f478b3cacd96f10f45626460adf784efd205ef10984aa7fbaeb04c3a0e8789587627118121d2b08c4e9c23138823d2b530ac0a0108c0a1a6e6f10d7643f16caeb097d3e6198bd1d3d008bb43447a9834fa3e8f1153434ecf2b0a73b50a1e8368435232f58a89ded05c1a130243c4ac7e6158c765f441b504c574f66043737a312e5b2468a3e9fe42bfa4231def1084660e8dcad7681d6f22862fbb25ed3e8744c642726c310c879d84e190d45e778fbc8a0c834c5313b064b915370b1f43c9e86e019cfbc437548fa023e9143c191dd907b434a48c7e6b91f6c4411b972fbb23e907147d1bce91bc822ebe83a5edc9f4728fb3a47883a7920d394e29cf2b3d63f10f9b6684a11fdcf781e7c6f686b7af74229a9b2820a81f7b4a734d3628461e013358a56fa509f41e1a95de88a350aff49768a1009a89876521afb45e9085c7de15177a9c4cbd0e8c98ea7313b0c4311d4f1727d53bef175a9c249da9e29d046441133154e624e1a87a549081a334209df46a626e1aa14b33e8126b7a0684e4ef3d09a105c9db4e62508130b0ebead4dd74e2a561e9941e9f342a867397eab16e6f39f7886e2ef7de2f11d1317f6e1705dbc353722ec918ef))))))))
(br 97
(br 73
(k 9 17 0x91099a82648880d1b01a6e86320d8bc2f3e6058445e7940f17ef10dc5ebb4266203c1b354303a3608cd8ce166e0986d3a4e17add86cbd7885e9d230dc5e1b4d03de2332b9048641110462124d8ddabb495643733a9ce4431c8c8e27d6297b37b3a629c72162ec4594311f4e5768e25e38a099a21ae9350b37924d825ae0f304d38878e2e9c471a7174f78e12dbaed09436389cb393ac169b37bf3329d36190bc865390d620dceaf10d4c44610a6b29369d269c47ea4358be94e8f5cb691f0b920761e3ac2f2150c46bbc39388742485388fa491d1bbf2910d3601c2c76275dca6eed8c1910cc459230b2bbb24ac2aef0bc6ce6b14299d3ea2e9f50a49be2b116694242f3376c5942858eca39de9bfde2c6558a2cdc8bb377ade2c83b3bd3617892ba5da3d3617d99774eb26abe9c47d38e2e987d2ba26ce5c4a7c53789b4e3720477680c25217dc92f784606330eb36c673bc1088cd8e22f3b0bdeefcf44d08c9b351906504bd1292532221c8734e3ed1ee281b761f8d381a3dc52f8ddaf10f43a2f23079aeef5c4230bc4449710e87e34e52389a8b12941850bc4e096c4f993425174f9af4254d0957a7ed4d3ca7d44292864a73b178924ebb46717a99f3c234d19f17788bc49a1d2959b503ce9d3a0769c8cd7638dc6d3919c1686354fa1cb3e493c6e4cd99a718f2a4f70f3a7bb03afa59b13e61b89e372f00e066743174b9211f59c5d49b137689c4603bd0f76a75cf708c864d9b8187ecba3ce9cb94a86f3accd6aaf52e52a3cc5eabf7bbb194db3abc4410e867d57117564356dd91c44951d8a75777a0bd741decea34dab)
(br 101
(br 88
(k 6 11 0x54a8c8f1289b257b2c56f0a35d326cddab7518586c1317792addeefc25166f58f88bb9e068e6e46b6a069362ebf50357235bb028890a8f291c826839208d754635ab)
(k 7 14 0xdc5eba12884462f0303ff68da722eaa7241b147725eda91320831a906c263711e4888462f0bee4848f518860f09988ba46211965178816ce5dc799aa52136dfa4436241518327d06db48f851b6f6a8c2ed3da03ecda29b852520e485e0f68853c5317ded129046c1b21cd946410b06c5e237bbf192ce5bc29fa50b622790ef6836824292da8a67b1b48382a3ab29))
(br 87
(k 9 17 0xbcea649742fd33e619c6c110c858373bc9de1ebc44ecf31d678887b62de7aa7898a75db1709752ab3bb5e25eb32734f98113176e7785e110b1b59a13add72bc6ecf29f534d7e05e78178a752dcc7765dceef1044352ed62a606938d8110da997aed277822160d9627ce7987cc17925d8bb1b2a4454d7893a5de0f19c6efc4c028385df3c419bb0b2758768b921086759b3467b9de10a75a8cf6165e0882cdc2ed5388894073d9798a10baac53a6e266ef14c923a9085976c9131ee779384206b18421e0e679cef3d98a5ed3907ed91b78460f138ea36a74679eebc673836275da5def135c9ce7d46d38def2ed09f7897211ae8e2a95c93847fb495395e25cb247a9637a255c7642c431cac43d4b1bd6cb7d58bdabde22088c9fac3c265dbd8aba71c9bbc224ae21c46cbdebda224102b3825712f789576f38236ef9ce38814837bc1ef1102b77aed2ec0adde267b471022e241bde1286c4c34cc2ff44ea5da95c4bb42df1bde2fcf6719d65fa48d5f4bb0e23601531ab69925d20da154c65490377acea5ed853da079d4d7341b9d29016231108c261ef6ef11bce1c48c26a638814f6843de25da5c85ee37bc9d130d0167243213d)
(br 80
(k 9 17 0xb93886ebfde21bdef254e3b22494f3c47d9e6315ae0ed3cf32cf6e779b2193b0fab7894fb376128847d191c4e4851c4fa859911c90b207889f50e6f7b7890a276a51aedb65b8596ef6079ddf94ebf34d827ccbce9936b6d78af453e98b3822eceecd59e8bbc5debf9de178586d561d4842ea18c85e0cba81e861f5b1113e621aac21089c49d1927486794db13fe93ea4ef06c66f78863713adf7884d78b286a219b6f7b788ba35d91fa50c1dd92a40e2642129f684b3bc853b3d94ed9ab1d50a42eced8893bc4a1a9c81dd9432e57f3a34df6c40b55d38c979dbbdb66cbd98b4635596f13bc446e3d929621b1913ab21e51280fbffd2221286c64fa8bf32db86519271f6834dcdda372146577def0e213aee98ba85bf2ed4e6ddfd592ac55fe4ec998ab6501c4ea70b1c54c1b10f6d577e1290c2528cf67aea3dbe98235590954ee27cc0deed078364f07db81b38eed37687d389271071f43da399dec11ee743da86bbcb13a93af106ade3ee4aac0f369f4b37fb223f24a76f29ed4a736edcb10fbf8529)
(k 9 16 0x21864a75d88886a7950fb76539d477442f350945e82589f42509d38a51b1d806fda67d2978161b4dadd0efcbf5d9a2cf430bccf5bdf9f8d8e489e415ef1f88d734431db5290834e9510d3cc1e39e0d9ada8bb6dbe86ada089b4591dbe63e976b219fde079d3978b1c6f3617aedc44f1a7b7bf2ec9df4e272c59c1a53adca75929c450c750d90c674c5e6089c45f76048a50cbfb1c9331d4b153966b1077a6efd6a5f3bcbb176d383211332ecea4e6ed299b4bf4c0eac4ea2208a64bf589497e08112f0d2fc5d7ae5d9a3374e09453a36e867a12872750950c5dac72f0fa4a4ede3e9c41b410ce4ab23a9f4b23266096778721297e9873822c8850cf4bb208434a8f1165637e326ef44cc7f19510d33a2713d85bd1761b3506cdc09dd978821124836324e5897a99c3cc271b93b7a1bec85d58034900cc57b250983bc065ef1649425190b0844cdc853d84ad90b2ac0c856ccef1ec4c9c1d428850dbc1284dec1b06dc41b7d4f17b46c4db3cef272641d4db396b1e863ea9c2f1d8fa877e21884e26dab37ec936b126d0c4358da89e3b36d0efc436f852907)))))
(br 91
(br 83
(k 7 12 0x3a3d38932416d3e8794c98d3c9923dd50c75411e4b2378f2ea864e982da83b20e37932162ef37a194c8cb73c8fa55b257f72da0e9e455ccb6a79a6ab369336aa5590f7a7504541284a04a186ba976fa3d364eb4b421838a60daa95643a36ba91ea3634d)
(br 182
(k 9 14 0x2541d430d542824d2ec950ea1904314d7d65e96a7da864d1da12b54bd5be28eaa6096f42b074117581d0cc54908c6083a198a920440eea350bc41db504bd1884b761ef6a8976566f698a371ed6e4a05c954cbd50a480e863b5bc3f70d94c86621290c8cbb20862860e10d745d411d4c69b420498c07410dd35e404075d81d4301d05d421bef6d1aada1d08c0e4ab226a3de45933c035f66e5c9aab5955faf12f4bd2d536e75eac5add83de82ea5a9d494374da10b05d6e50bc80eda62a492aa15aaad64178ddd479954ea08b21d0358d34541de536ed02bbb4bc7de5587691859239da118ef1ed56063d859b86e99264de3aaf33114d323a3ab68ba2ea66f47d310a8eb42122e05b768a646432acde5e1bcad564ed0b3708c166ed1de4e80cbc866daf317d727889243dda3caecdc795faf3b72556aa1034f65e88dbd32b249273d)
(br 171
(k 9 16 0x251b90c822ea68a7cf5e99e268dbd8faeb7e3e9b49b921d474fa3a9a83a623ade8997d06e54543e63e2256aa5499dd1a8ea251ae8a18ea9d2f88aaf504751ef0e8c535e47de5926536864106d34753450c9d4107535e43753a64a74ca193b5321b412e4e2a6590ea535395904da9a161d46c7b2e5d4dc4f9915ab2f556250d44aea04b5409351292a03adc740a849aba92a4791972b71d088fbd7a07356d2541d3579430d4250244e0e1a89455d4bd792f78948f2f6e0838fdd8b7ada822f4d4c1588a92a15310f79b8013e66aded28d6f3a4ab2de5f133564b9608bcf75d4be2bda1a982fcc4359df117baacc7932a608bd6f8afbb27759a5f72dd92de15aacdc5b8082d4f55744f30cf45741b59a51edb6bb2edb77cc350adbb540112a997cc3cdaa86fa07c5d704755d17442c13112b82352e9ef2c836c69b422f4ab31ac9374c5d791ecea02a8577047b55ce84ac552846ea1197afbc5e679a1269be88b20257a89e646316d3542f188495aed3856c518cc7cf05425ec3ddfbabe97a0884811097b2857a3de6d947baab1d05d7a7de12eaa6138c1152b2acbbd8a2e2e5f784622ba3a85d4c5de11436f3547dc5993d)
(br 61
(k 8 14 0x268f5425093426bc8f4bba11e6bbc311b83af23dcf05ea2b0b1e9882b3d2306e665a85a699343563c895011ab4e1742539e848a11e61e8f6e78f20ad881a189f4df3c070c49c6f760aced58f23d097b1049a0ada89a3ea9c2ca315ab1c47d3111bc94e231b89a1ab53d02cb53d2f8a685f76c5a163062bd074466af236998fa3550d92da2a5eb14f6644314c354323254c4bba1142862f46376a72f71525f4a12543a09431e905e44a9897b4bd9d2505c2a7ab262854233d2558a86416d6f)
(br 50
(k 9 13 0x3e8764f19da4ebef6f132fbcc59da7a0dd788bc5bc790b0702e4929b78ce53ab0749549790bc2e2cafcaca67a623180195d58596a51d59983a31794d2d4fa01a7682cdc753ecc8c6bf1f6ac3b6f59178a486e9d411647d0eba856c69a2a6d8dcdb05a98d56de08c4f4823eacc759e34e36dd5342f5d11ed1f9afde0cdd557b7761347bb65938e2d08de3d2acde79304f6768de3d7de5e9f4161bb78381d12b78b3564cbc82e2b299e9891e7d0eaf68f370f6643d29eac316f591e53a8249151f41b06d4e1615ab182ea7a0e975e534ab4f12f98dc01533756e827f13d750544a609a982db750cc6e7a4f3a5bb18eea3edd8d175a74d2ec4ddb38e2d0ff90dc8259324799913d6482495e26292ab2531e87d795597ed355ac8ba7a533e63c9bc7a89937a8dead64bf55a7924a5535e26218c37ab150c46e665b97eb5753d07462f29a158ec6dae8624f3d20ba89eba22ed3a681e79a2e879952b575db1b6bcf45a63dfefbb1ec18a6bae2d0cf7)
(k 8 13 0x2e8946f9562a9436b79e46d3d3e62554a7a264f6ac3d6f3c8fa1d504354324b78ba95529a2eaf20ebc41ba64cc412758bfc4597ee35d0f745dc96f1d4ba3def21d54d324aae58ade7b7a355bd324cba92af2265e499ab4f1ecfa992650cf4924c97af271411503e21615ab2f4f4a7794d1566e4a9658bae6709e4e059924fae299b99cf981b299393acdccebc47d2669cbf3733892622787599a71c4fa6e675e22a03cac4a178558c5d12b79820585622255d13df417e09eba85e1b0f4deec75c5a10bcab178c656298dd389ebbc2b3d974dc1b674d1f4c94f2086a255e435ab4f2489e82bc4370bc2f3751734cacf41b5a99956b53e8a8360586c75e537f4cf7))))))
(br 118
(br 96
(k 9 17 0x210f454ac1d331246c5e1e812650cc295742150789887849fd20ddef1776453bbc1b1190a6f518cf71b4bbb21e0f30deef5ce0ef1246c5d2146f779763b0ef768789de191988c06bcc1bc72779940623dda0465236149980f77876492778eff49b63b9ee3aef136f64bbc708493bb43d73db84615178c615dde2e50ef76878a1632eea42bd36297a639ce11b157a10857fcfe927898b3254ea8563cef789f25ccf51e64c8f155aeca9dbd914e381e38e1d9438fbbc059580c2a209f790eed0ecbb2f50f1c702c77bb43edd7483cc3c40b07dd83ceaca969bf7cf12fc3ecfe2be48f5fe98788b55f8f30f19ee15ae67a81d29d61e25617cd74da566eda90c4742e788ba109883bc5d0b15ab28463b7ae108752b315e97b39c2b5efe90ad8a628f3bde2907983ce7a97f56bb6dece38d90b698788821e20598e3c4ae7a8dde563a92475413285cf1084a13302c3eecdda3307eddbaeb082762e67a8ec2cb71af3dc9ef6e363c4dda478de980e8a85892311bbb08eacdda011723632862ba476fb66e108ba7cc5b90d085e1284c28ba3d2303ef42508c3c31150bb42119e9726242794250a8ea154124fe904a125b9084a150798db6e42794190f692812a121fd3fe43717812952103c0f5cce731085fa45453d4ade867b8b75d055044a189e84a2f49142c650d490def0952a5ba64a6129098812bdabde250aa0842233dd906c9221295de5f86ac7d30bb4ec71e231478b4e7a97cca97efc70af4c5ea1e77f3c40d41e2114af30d71c09378f1723531074dc3521084a479dd8a15ea0869c798bf10919bac2c3bcaca703ab152bd4b13a9fbc549f21e2bc58e56639798f3db07)
(k 9 19 0x17a75743235012ba588a92895230c4326a09c76fbc2b9dbde18a6c9b192f128633b159949b0c69d7615cee885e2b35012bc49dbdb9111743162de88c2edc531cbcf6454270ec8c034ef5197def2749de466984efbc477a0af4c9b9de2a4a4a8990f312648ca3609a73abb62de94e2f1511593d08c1f4ac3b0a3ade88c2f191d446521e0ac8c2225210424a290245deca6207884f4ec0914e1e538d8c806938ed03cf4022206dd41b2729046aba704eec84d54c1beb8778e3676cd5bf9b13bee4a15598ec62ac1f78e09af7a31b6ed4ac4f1b95eafd6a3a378b66f495c15a85f7fa60779b8ba9b2b14242153b0dd7a2b1bb73741b5bc29820e5b9897219024d9330c43a762711152d95ef2b070a1092b2f5d0ec2f5d153759a1381254d081cad7484174af0475cd99183a6b701d7532549bb426097764842f15d50c4abd9c9a708466272fda66e4db4c6427310cc4f4e36862ea0d1d50a6e36285362e7b5197876272850a421525bb07aea12b69a6ba06c434e9506efe1475048564e66af78d9880b371d442561b2a5a64e0e5ba6c549b54b4ef6c4d91487b3214992da5932def0fab24857f31dafdd4b26509074764c988f4bd5909594571504a542a7a90b923e8c81d2725179b4dfbc5ed0afd73529b2957a3a5e5283cc2f1584c1d788569934694669590c2876292154b7bc8513310ba562b4e5f9042f4298862855e22cded8806a106c12621506c17d8af4589ee48497a2515852f542b2178bf2fbd7dc549))
(br 112
(br 99
(k 7 10 0x57fc8a42652994291ed888862108161e521e8a45d152b2942b210a91a68fb4625e9d94e46269592865a7254bc46585bb074f207614a6c4a120855346c1b128c453a94c542bd7901e74f4215a544b56165296a3702cab379ef39c79fd21789bef1195737bc546a8a8b29a64ac61485a52943)
(br 101
(k 8 14 0x624334421bb0d97815ae4c45e18a08082e29c84bc5d0b989042e846517d5b242be618bd8634606e085d597bc110f02ca7189589e46427a7ed068bb4e5289564d960ae4a95cbaaf56232d281aa5c91129c7e21a5ef1b410957a41b0694fbbf240d5ed1630aa3c917fed0349b3e2a35cdb909996a069596a4a12dea9415d38bb46c44c90ce9c5d3eda908baa321956563d1906d045433428876ea302eea423756a42df1fda21818cb6f6215266a38532ad48510d88da4315c917666030ad923615a529)
(k 9 16 0x223d807565e548cc05d38176a5e420a9566e3ed332529c5e523e8211b9ce1baed05ca45d539a332157919aca5dc92f54ebb62d093b56621086e4611def1bb454065e6ed13a37157de058193242222504246108677784631bde5094efbc2b3104846b3192f0545995878462f7de4e9b22ba76efd1195733253868885391b894e2211af6e49574232f783c124c8194f4a5aa9c54bc055293263d28577415ab2974c443729c8d7a1525593d0844a2ef02bb20ad0d38884a52857657a19eead45d1287a12628ae9a8564ec190b876220ac7d5385d083b158ada816151b80e57561b9990866ab5e96a2a29c222aca4a19af42a2d5740715191e5563ab21322e2a027241db1852c564a4b34785d0a2e455788155ddd27585c56995bbc8668f2ed6ef3a623c17de22965315b7246482f6eda29c54a50aecae9668412908ba566564c8bd5988ba0f315988bb420877683c5758a9bbcb56ef2b53eb8bc43cc25dda6b81aef17b1e9923cac3ead914e0e39bb4d933174958422e9d33b28678867776e7a86132ca062ee48de6b7753686eba3c83ec8ba75034069ee9852a7ab091b46cc4755581a5a909e96ade65eb18df15bb24cef4372f46c5e652304ad920242c22ba6a9521e6ba6adb90d38363aa9d74b7d5022bb93b2109ecbe36f763ae2d080185ef48ecdd6a039482e0714842ab37430ec2175174760f4e1b888065d8eb66c5991769c75b529cb3fe64cdef62868ea525e23c35bacd1edd52a361f79b834366abeb367fd9baab99174241bb2e4ce91e4aea8a347b2e48b979bd251541)))
(br 88
(k 9 14 0x15118c419108833a078acb71bcf79ce0a9f6fe91646ef1d3150def1e4992b0ad57a64cdb99ea5a9d94326c311dbe9569b1779e8ec9b41a702cddfa615db8bbc2f36864f10f5c45653e9ce8889b371d9762b4d833521ed5edba1936d30eff683ba7dde7a4a5394e0d3d1d904bb1d37685f4ca7218ec83524f70185e6cbc0b0c6aca70f12b164b536f47f6956bd37254cf130d9b16a2bcf55af6a47d0c5af3dc256ef189f5075bbc577bcbb0e83b57b3a62757b4373e9f53da1293c4f88fb72bbc9e2bbbdb74d0bc4a3ea75745d1f6ed3a624e9a8b2761f53a222e928b25d2f3d0542202434525e0a8da09365de993a5df6e5ba6c1f179bdf7a5b8f24e94fed1048531bdf622f5e47914d88f3922a2c8c6941b6ef3e90a6bd8fa350d7f78cb52c52f4622b16afbc32d9d31f499fde4ce2a79e86a21074649cebde2eec9891e35294306285372857bbbc19179497b46c0a9b97bc6c1d29d329d6a0d8a684671d8a97e2b312e6f71504dde7ef69834040ea6de40d6ef7deb904ea444304ac79a37f75d63ef53aa4f998836b9410ac3ab9216a4840680c5e2631034071e04c42070a6d9e556bfa3294d75)
(br 121
(br 73
(k 8 13 0x14e0cfef1f6dd8a6a5bb14c44c9a8944f128c8bdb51f5326a422acdc5d7d4c9881d652dcd4a50cdd5a81dc14cfef2e6dca1c52dc19352e56a99115d264fa867a538463517808fab92126cc5353779e81e5e2b1907572351e4f4446d0f26e51978986e3a529a5598ebb5f9b8fced54e12934a4bd4c8d9b6a15a942b50b0dc52a75aaf136efedcbf2fc6c4e3b2e57b365adb8e8120302c6e2f0779dd383a3613da89a1d29d31bb7a4995ab38537e3bc541)
(br 76
(k 7 12 0x3a148429e6204ca468bc87b4a50cd41906462ca1b8585e3519c6bb6dde5ed0c95bc8ab188b86a2f79294d074562f4ac3b7b418dbaef07425070329abda255ef04d080862ca62942bd37c425270943a0650896dc2c29af4ed94231b72849a06272941)
(k 9 17 0xe8f2a11e988621d4116a9a0ddbbd3462f23d19142f242ccae432222082b4114e8203421190d943508c749da5de99437905c5e089ed3b4acf424093ef0ac44791e8c942d341030c4992693de40350c764f3108d082b3113c317de11dc84295d384a6444327a1e2790c3e9b54c866a312a45e9a0250c9a0ad349e6253a08dd643279894e835616278026a0eadd05e411bef0c8bccfda3cd280ff7879b6d9379b6ecd4a0ba9c0c559b8a62fbc4d93cfef1d0dc18aed1baf11e45da70b1f794f7cc7dde356563568462db0ec57fb49da2b2650c0e6c9e26dafb1f42c7de192f6e5789e47e36a3666db6d11bad4faa7bfb70ac189f57e2792f53dc418518848463207adc562308c57a2019bece99e81334d366e2f34cee840f0e918c417118bd35940d11812171aa1886a30ba680e098740ca721dba094908ba049a8a4dde7de049f7908122eda74c98864f400684f2ab350a1b7212dc64f40659437a1b729ca7a1a96298a7932024634fa61788394eb7315ebc97b6a1bb657a31ab0c594bd35424b9049a616a605805766e60b4cd5b762d38ba3d5edad090a0e838c46da1294127)))
(br 109
(br 93
(k 8 12 0x55eef15919a60495988e2b91502b3acf08c074e05803cf53b88782e53275c4530fd314d9e29d396b63360690a6e69e38dd77bc1f4e0bce88362565e03c07365a8041700aef29c0c17d387e980307d394f8e172b37584216118843c171048459235df6e862643cbbc992efbb14d6e99d92673c0bdd8e39e5e1c48c03cf18fbacd9908cbde57561d8540f311793bc2a9da508780cac269cb5254acb5d3b112a62079183e74e69da8ace88886177a7777807fb7445dac74c230ace9b886b14eda8d3a1277a6e147107918e29b15a725)
(k 9 15 0xc844091d8dc941d209785e2727782282435e20e1284c25210f69778794e5303d0ca90797a7424c40f6788776b14e918621b8f303d769bcf4d0d45388988161d4d9784a4f3b04a1ea62178ad789bc6f5249b0f99789181e99311326a2103c97641d5b8aef50c235e8bc3117958353da004af3c3717aefbde0e8167d656069af20e9bc4bd2b492f78acd91d430bc431d076f7a685e4f2183a9a2a49cc4432691b284e4ede84e1129c842f08896f79885e435ef2303a8653815076441104ac5e0b9bbcaef79364f0eb7790a685d58ab009583cef79a61e18908419e25de548433ea56b30562f12f9ee6adef2f7d3090946eb138589a0257561189c3bb700c49093c84e09012b1e74e0b89441bde129089c0f0882227979888642538c45de863b1b9297a9a26a08589e5aa1bc84a2994a8612129fa50c7984a20e9d580dd83b53cc434f35de4ab259ad5ab0d55d21acef4309295aaf22189e4f10dcbc9eb3bd0c2410a1934799aa3eb5617b3421a8dc9b2f29c25593b03cc7456276e6a769d320e9ba1924d3079b3f353abd4d0f684a1d5de019c43b9e209366e1a26982b96a8f310c779e128bc269c437d10c3b32ca1084f032f1388c3d60ea4958bde3a4d7d0626eb2b4324904345f3439909b362cf7588c163a2b37ab002867d004dc37d901b7c534710ec04d96adb886492ba7a10cf712f03c4a4f6ef2149dafb4023a861e400aef21432f564ec67a199e2225490753a0997a082509cd85f3cf590644cac273978d565bbf4c2b178e88635b74db515))
(k 7 10 0xf2b11342c13616c42526d2948714f2ed241bcea0837793e9364d89e486f62a54d152d45aaf4f4bc5a9ed8835208d8597d24904bc3d25bb0f499419d272c412a4dd84f17948ac3d7d4d21)))))))))
(br 134
(br 88
(br 96
(k 7 10 0xdda5e66713b57382aa1dda6e2f33a8b9a6c30741ece5a9bb74c9f3862e562f32647898e3ce798e3c47522e99b84c8f1c7698bcd8de4503bbb41e21e4ebdde0f122ae7a7037bac3905eed1323c4161ece2e7208ba1c9677685b779b8995d2841e9b7517bb)
(br 76
(k 9 17 0x2898cf6509346d0d0ec9439228c84f7684a4d1149a7c4252f4a89341d45bd6069a9b679b9dd62889485450f0ec27bbc9f68531c3c5ec41229a61e29f3cc250984a8a3aa7ddd385126831fd682388542c51239d61d61c6758ed144573b4129c405391f7a14047de1c8f6deb1ef3e7d88a429640473ceb0fbc738ed1049b3b57389a26bef024fbd04453ef0e4822a28966850a162891eed370fbcb2721a87416dd8a7041d9de6eb1151177922ef254a39bd044ca622783a0bdda2a8ace50854a90e875c13c95815793702af24a3ef6ef1f7ded311e42a399d4d165bbcb71d1d41dc731134dc2b250144a32a22750a561318cb20904e74da323a98a086d9f636898e23da4a6eb104550a32095fa5c4c71bbef1c5a67b4c515768ce5110a768a2fbc12a8918a34214a68a2be2db1c41d5117983bbb5049bbac51a503aa24126fed034fbce41ca29ba53bd44a142a08fbc429bfd4144ecf7a69b02d377669ed8ffbd6668eb86428f1144eba635c9a3c471d37b04a375108d16ec251c514ebb65d8da794d9b3e2388ea8232a75766260aecd35dde8ea41d97de3898c513e24ddeb8513cea368dd068410988346d9d4d9e6095446d09a28e412a2b39a622cd9be78f6678f3135bd70c79db1149b7772bbc4e90e76e7638f26e3c868fa3cbd9d4ad34851d4754d958df0409068886faea22c9b47513674ac1cb6868ea9d314117)
(br 156
(k 9 15 0x17510ab7a2a2e8e37a460a54614452898962208a8a2463cde8b2b185132853e62cded05c67649b0795455078cd083b45117032b949c412d474450f2654231016734d7cca16980d38b950aa83c7f78338a13cde3eeb284411d8e94ede22ed33af93674d54310ed155f7942d367288088a7de3b28cd88a2ca887bed1047a510fbd045251bda2ca16748a2cae451a119bdeea42a841e174f4b74f16a325a9e90a6ea24da090a7ef310a88d16c40f3888245310a8a24f2319c26379bc2ce882512a4e2fbd3b451a108a3213074f46f0a078a8b22ea098e9e4ca2988d338ae832a3b26e923a71126c2729cde50bdac9e8625e9aaa93aa13a852f69e046f406c2b88a4b95898a29bbc4e0b4ef046c408c2de90a620488a295de3723194223d13d0a892932cf0b86e2723193322ab78aa95fda3a9b9ba8a288f2c9991e654454cd88b35264a56e4f998865993e9924c9e905768e227cc94479ff37bc6f4c94e15194e92a8aaa4c8b949c2337689d7d9799b86e99675bef109499372f98969d8f877a5caa47995368a2990c5b4d395bda5aaa437993e63a9b4645113e65c428bea54db93b23aa54a9166f5af91fbe64de0d0eba64cecbf7833bbbdc990f9ba9332bba6798ca9509264dd754adc89e0d35a13903c264503c264e96ef1744d76db84a3103a4a1e2e72ed4ed1311d38159f69da3ef14952622618919b89e65211a6c58cdaf3370ba1ed3a71fd5444509b75de4f36990b3654a847d1ce483c6dd31537b47ce6d7993a1ce1b9767688edc51c7174d)
(br 166
(k 8 12 0xb7b1d66cd30f74f30769467664cf308db3b612b649b364da79e9aef5e63f5134788ec9de2a82c3c2bdde0980d3bcdd676b9e798bd268f12c4399de3a858a2992b9e6294e66c4d4c8628bb6bb45e2c334c512285932563a9dcf327997a2b399b3676c9f1c139778f369b0cdd73dc054e6779a6166995cf334c7531f747d9833cf6d9c9ce0ae988551078cf72b176b78a7389a56388e4799bc47897aa9d37b28c4d3dce76989a57b662ac49da722ef4ed4d9b37)
(br 176
(k 9 16 0x3c9c49499392c53a223cba96ec94d0e5622f5d4a99d310dc8c714c8a8f23ce4a699aa935ceb8e54b474ef5ff51b36e3f5d32740b312c5f796e9b3a4b11d6f4793a98ae703d6e28d4d384825bd118ea1915269a8f222944947975105929a7c4a934ca90fc7153b39253a745e7af7a30d52b13134df7a14d331da6ea63b5ec41739dd60aa14a91cce713d8ca90f69d3858d5a735d4e6b9334e737a5497a73922969f1c2729f7198ec60fb19df3cc392693b41e63ff5bd628848751713d18999d3a98ed7b126cf3164624d7b1336e5ae38a206ba8da3139171638e4e67dd63a934dd6ddb3ccddaf63171c9c5137338e51d49a28b27fa8820f147778493b41e3aeef2657689cce6a0949bbb4590f6ef13899c75da377b13a721caa8ea3942a88227541152c95da374d9e74e56288a2450ac96c47931d8b62ea3354762a939371b7598ef63ab24ad376cb16c9624a62ac4b1bd3902f8e3c977eeb4d9b)
(k 9 14 0x17c84ddda3b1e60eb6a069c9629b3cf1cc7272859394191da6f3b2729bcac759b364ce5f1c79e7a66f52789b6e0e665638e4cb3ed8563ae3e1936c70eb33b63ea79e98829d36cf69a6d962f69b11137b9c5936959c8b899db1d74d9c12cdb5c9e6991166c6c9cdbed83b49b0edbd63ab2679e9aef0bd26cf39b1d9621e6f61c9363cedc1cfae0b86e52e0a77cf313cd77b779d98a4d9bd310a6521496c49926f149936ec9c98ec134f64c705f0684ad857504c379f21bcde6cb15ccf34ddb5ce58b5c5db463ea841ee0bbd62e75f26c848de5618a3b57783cec3eba97b3a4d9e7a65c8478a5086e4a4288c46c4b16c82f420bc293b48dd4172ef1733ae7c8573cc07ab45c8d376e74af3314d1b51c7642e57cda8abb3ae3c8a21623c70733a2e6d77a93c855e6b71b36bae3c944fded90e5e67d9fbc0f559f38e0f31bb479cfbc3094d95f2091a87db72f5e39a3bdc79953bd4a160af1344f262b277a80fc75e65ab0578cfbd33b1e4bd5bccc7d718ca21f6f5af31449bbd45da68eed6f55e3a6565e8f88f29a29754793e2dd311c7649de0b09aaa39c3e64dd5297647998236677a79b2fde6ce4af35e20af7783d7769fbcdcc96caf3154e38e5f37f10e2f25a906e7641c9543e6c73bc164ef058e7c71e7ae2790a42ecef51447263c737ab769d9bd44128e395e185defbc826caa415b56089f933bc3a90684458518c8a3aa08a942a96098858e220ba9bc8518a895e9cf3a7))))))
(br 68
(br 96
(k 9 18 0x4c94c4cdb804791d1e60e8867382a210b57485c9d1debb1f0c18b296ea9a108c6221026a421048ebcced0849b27a8ed7ed6ef670f25a3ca84c4462990aeb06339cdf786ba42e1e1e74c1d54cf14d8184a2116942b59e23b14242092d4fa2b39c154f115974b5cb7c70385f0c292e8c47920968bac3a433b465509bbf4c010dc172116dbcf1042bacacc767b4e6c0c29908f259c709462ce2f96ed338f38e4caf15d2109745c3c50e3852ce209b8ca290703aa141148b8dba8f2652843ca1031949e2079ce3ca84798d918db8baf1c0e188be18497907595423694ced194da3627aec8ad36062eb174cb4e048b87cc9763cce702573863c8420d14d0ced194f23631e842e1e4f12e9304dc151703753937681dadde299e26ef2b539a66eb9e3ae28678a6f1d75821ddaa7095baca10fc75d2208ba0dc2986db421c8b5944129071641d12b2863426e52e93650a06522ec636a54fda6f10a9c9524f756d898b296a6e8e6c4233ecc84ab27a0394a28211044125118a46d4ef21b7dda6c8eb3c57612a78aec74872bb9df8e078eb8fd63cc3c71c9ee6eb63e1958219da1fa20ef10f103cc3c579874d38219da1eadde21670eedd71d71e78872311b43a42290b4191087b77d39b231c7bb5d666b643e6a106c07b25a8f5d7638762e9d7638f30748bce788f16197c4853da20894448558e0dd9b8ba1e20f12c678e3802291069c1d370c5b38f766f96ebc3076f)
(br 76
(k 9 15 0x23dda29b76aef2ed0943b49c791448a4e129d8384a5ed456710425511d5e4de28988a246255bf6451851d4a3426e368794912ee70344a539d23ab38859d2bb449128ea793b070f22551145649d65141144921c8c505778b2791d4a2820e10595769baf33768c44a248941c151bc957799c5e6670c4cfb9c25ddaa624944068399e7488a3b49cdcedda128384abbc0d2723dd62484b3a4bb40e8f7a4834512537aae9077aeddce4a9144512a897675590e43ac3a98ceb07676a08ca51dca3a89565450354479491d565778a239145d57488a512f59150b3ec519dabb4dc45288e2592f6895146d229d504dc7542892f2761c84a921ca29183852091155aa27567df22482a51453a82a723ebd8ca23114a22a3cc2825511cd0eed14472288e7759383c53dc3cc5e33c43acf12a478eb93b861467459289e5d74c796c84e37151f4ca62a1bb5de3ed274eaa2a13c8a27514a84f33cc250c58c797b1956a8a753e22754475a13cdc8763aa08528b7ac1c752ec528ace9e5087504e08fc413aea2368750485490ea826b9d4c49d509e4b53cfe92754279c31b4a4e53c9d2672717)
(br 91
(k 9 16 0xf213a880d289bdd8cb363c924ec274c93aa53aa88fa75291d44ade1bb0c4a24895942b24a89327f136977324e3a959edebef0dca949299528a3ed1478a58d2815f47d99015d544110b8925127650fbd624aa8c349c5161958f6b95d993320d173d144954f1d8ade4c4716487d270644aeaa215b1dbc2527bc94a62be9d4951149c6d2b6f14594f262028942b751bc49d945f24f34d938adbc4f24bcde83cc49511485c563e8a4ed78838289277587951a7165768b20e560ef4ed16492562e1067687551174bd9bcb59db76289bc3ea8906768a2bbc1c0911479095de3cced1ec0e9cdc6eb5d212aef0349229125e41cec54c163853a66bb4d799a6c72c465c59ea1594d79eeb13ca22d5759a78e3aa79385da4e0c5d424de9cc7698ea953c977645d61e299b622ed38ef05aea2c8dd748eb721b8ec7783812ae9d862c1373142912835d4d36527bba1144f26c9e71c4ae38a212cf1e217bd75748a27914848a39fa61440f8e09d473e8c31128a75d3d3642a92148c516788a2562769cb1375848f17b1443e9d544270e9b4f7644ef3dbde4ed0f48a4eb7de229bb23)
(br 81
(k 8 14 0x365657220979b758623bcc707a106e822c9d86e7af238942a94f174f254b7a482a63229ed04389b8f20f231c50a3f5792751a70024f1bc4564f21eb88a6623ca086ebd10a6e0e1bae454452303c521d31519d355ae1b8c73c144c78f4e1edc73c79178b8838f329cde5bb3c7988a410301d8e788f2650573d73daf46229bc270de7a86e563ac5bcf51e60c4bbc8d8cd91eaf437317b1e25ab3e6ec4371e98c8a2c542e21bc286ecaa2188ddbc42a8958d3717b1bc45713b06e638536cde2892139e8dc3d1b94c3d1d73d43d298f30ec6f8603da4eb2763d2783a0141750a4468a1b83a464ea14c950ef10dc63fa437d92170c9d44249049c413b0c4826ede508c4413c9388a3d237bbb)
(br 71
(k 8 16 0x41270da7a4607874ec5d20bd8853ca48952b416f174764f630f4ca5317482da8a2e86e9e412147af2a2278c4188a4f49f420782a9ef218915647903c467aa20e8c43228484a12d01958de4c8f30ac249ca12883a2a6e5e98a19a11341750b51e61eae907afb43d9de7928cc57799c51073b0f4bb4ed135308242a2a488a2624914c49c51248a1513d0f50a8256208bd2751054068a13b79b93d4f21f131f7a8acf63c43d22d1892289e9fc578d16788ba5ef14a2dd91d886ca1412a26e0dd464f512e85251593b144b131450ac518513c56623889ea246288a9e85665054f41579419d)
(k 9 19 0x1e83a2896de89e3d22c286e2a1779e9182b511b82a41790de4e523c9c4f4c453278f24f064f5448a4f14d86f864f1d76986ed71474d798625169d3862231e33a418a88f2513d22e783210944f451276a79883a7645bb064a1289e91409d08437a8250904c41714c273ba114df7a142b139888c9b5bb5c2b14e9af30a33c451d3a71442b313ef4288c78ce91048a289b84e1d3b14476622791dd93265105e41893a8e7bed34cf23ea8572a20427a175d096958c53d27410344e289f4f42b41279886227451e4a218ae907a3abbc4515b383a2b273bdd663b4c3d1daf30f47893c53cca1d331d86a31456fa73d4412288c78ce9284f234e85043d51a72d4ca790ad473c189048a4e50944626e18964ec274f03c8a47777bc510e8213d09d44ec8a0c9b80f138dd44fd20cbef0685d3c8a623bdd4a334d765e615af75cdc2918a78270ac522a1d513b1c4c61685545040ea08a26e0ea78ec468a1748c65379749c792140527310c42a0abc9ba884e4918a7814a7ac49c31371c48d142e9449c1d22944dc6f2b4103a295d1a6fa0ac282af2a2453ba70c4138acdd4415ac83a19513b0ce1d0c66c9c1d289b8b59b3b1bc6f289395a084627457507))))))
(br 168
(br 143
(k 9 17 0xe44276024e45a268a958bac0e460ab778766e235de1288c152b030867e229ca95976463b0f2778b23bc411d838a62b9eaa7083b26daa9b653764e1593cc820220994f989a1ca099443208a8b24110424044129bda1c904129c802822a29031349b4113d9479189649b4115104721b848095a5232365a93403c530c525a8a8f22714853bbc2a41a70798530f431c82aebb2149c714ecb70dd376c14e9c79af43b148524eeb3bc150b96e172307985c6e0254c8d778a73e621a987876298ddd465149c83b4949eed7437106f56a20b78e08361eda8b57539d9082eb8a0a5798ad79328da68be46f76f63447cc2e3aa0b34ac751569ceca76189a75011b4825220882bbcbb4546d8c5d2688225bb2ed4ee21edb78a2788c4f76ca2a8944d938a7092b3fb91aeb104aa25bda36c9f7cc4fc73067887bb2259ea609f98e4c17e20daecd15e7b2593e609d04ad09129861b4f197551)
(br 103
(k 9 17 0x2304e362095c295a5e86e3b59d916fb2179ec8623db72df1d874a10766d45aece28ba0da795af37ba20fc8aba2c3ad0ad9f6a1f8848369f4b82ea3c89e752b43cde41c5d1761444ad2d55a9e3aa14941bdaaa4c913d6bc8d9ad411b0f47d2d7f490afd5e4ad411bc2a23252ba7037a2c96084a7dbd09479128323775d909436476a1146c4b53761253cf21185dd160ba82b3b79b5548bdd10f492fa0bb297ae34a720f4ac1b370dc23214aca6bcc942cec8a7525de4976c53657a5e3fdc3e6bcf4574bb0d83215056b43a76044ec111b5d9187a310d7f48bcc37bc45e6b7d50fba25da7256f23d8543dad41cec608a84a71318e6fb8776a191b4f06c5664837b21d8ad788397a0d977ecbef0ac370a0db04d79de2a833a1885de3bcc1548d9b82e2502237b65add91838c82273eef06cc4b51d792b4d)
(br 123
(k 8 13 0x5493504a726aef04492089243fbc4d208db4d0910e4887aa0ac761db54e97752721c8eef441087a20ddbb0c43bb9d0c4c3fe21d90a63a21fadbb1f66b46f5d8c7a7851b276077a68d8824d2badc12ec39208d882553b06d86372bbd06e039b5d87213875046c1d5e82f97e282d15e21bb5f64ec4d0e47794f3cc413e22f1138df3caed5d418d6af45e36a2f5067424da8c4e46c93dd85e9b8d85a569af66c98662078af12d53c53bb3a25db895aa90ee77f889d219deef0d443111d484e2108c6b4adbd2778ee7454cfdb5d)
(k 8 13 0x434a84d6f7d2f49ada5d8cd6f4326c2876bd1354f5a1cce92a350e475211d50454536a4e876627a319ec26ca83c675bc152f44482313d274458529c91b36a15ce8ea5229e14f745643e61da799a158f984f5b2a1c8ddb5bc523d98cf46d5e89ac785316b4853a8370dba8ada89d568d8733bc39436510a9d5aba9e90a9d294119462b6d696a0bb2d2a4e08b211934e4bd6287776622a976741b1582e26929883627418510a8220de8729a236d2ec4a4eaed4a6242a0841bd09cc49a37aec8ce594234e94a2d8517412a298e140da6b6e48fa12c2da90a67aec8c1c8da6b294d492ac50ac76c65d8e5ecba0d89d94370e53b6a53aec8a39c92912a4a4a9c8ba159d3d71))))
(br 178
(br 172
(k 8 17 0x14b6eb926704c928885a96f1799f4a12f365045b46f2e545438e50997346536e09ce2942653349e63e25aba254ac95111f4ca12249946dbc9b168cd651b450ba4f1dd5f3a9217643b2e45253391f88d8fc58adf8e629970546c462a94791edc83c4fc58b638e0ec7b725ce39630bb2378de3db91948b639a28a7897e8b2651f632af319c3bc1cb7838a2411b3758abcef68826f1e944ca5fabf237947146ee3a789b6f68a26f29fe79ea28996cc530d834416f190f51705d454a844c451e46d3c66bc9ec85512b0a9650e839522e672ef234d)
(br 180
(k 9 16 0xb127994714117c4ecbe352d92a49d4afef38dae88bd406451f310c1f2273b1bc6c57639a2ead42ea8ecb54553c88a79a92647cef9e6dc84d5ca4aa14ec46431bd9a28d883de2913544ac863a9da0838bb40e511448c79209d88a86bcc71114a2363b4fc11a2228f99798533d6e5d4a10861b9913d4ed04c92895e892a5f3cdb9b1c706c0ed1b1da798ffcca94e8bb4434f5ea66ac474be3361353c86cbba6ab34cd7506ca94f5ea9b27443791e8e8566d218ed06e4cd3759a9e6ab35799633d45d24f0ba19f3b73fa8a23a9b1bd04d95cea846671e4824e3c89c4528a78d8f24f2d504ec7913d572a895e0826289e7547958c28feb3a1cbcec8f36a1e979872f383a258b6726cc2313b67c958826530482a20e1c88c515a8d8ed3c038f90ea0ec60a41cac66b06c5b231addd53a363ecd9278073bd127553725cb6724654280e4f754e8462bb1c19ea0d83dc9f4e148631b65070ba1eb8393e67ef4107b948632b3d26cb12326d0d945e66735ce5e41b1193a791258f62413b19c2a5893962b94ad441fcd075cbe3a35220a6ec451b9c9cf)
(br 184
(k 8 14 0xd713daecfd9076a64a56508e84f26fc733cd7678f71e53ccf33c7b9399ea73dc33e797c8b539c719ea7072f9b397cd7b8e5f307dd3b1d3ca73be7981e41c8c9ce4f6a628724fb25a97ceb96b9e629371dec6eb1674d13f7e2da972c5d927a9633dc270ebb2cd071f7ae288fd47c5b2cd791d4f2ce2e8baf25ca899e7b80edb5075f25e79e2757c9a2cd5e76e5c873b25097994b3d6c41fb8a0a8e268baa89e73c3e66f4f94f543c73b0edbb4bcc85cf9b)
(br 176
(br 140
(k 5 7 0xe71ccf639596a2b0b866ccac4f43c791b43)
(k 8 13 0x68875651d544f26fc73356a27db82e7f528a7962b52883eb84a6e943076b3e7cf70f2b54f152cd5de2494455790723095663ca7835b507639389eb51448c5dec3faced51276ba93ac9631458f3d4b5075a76a8851a7639ee0396aa9a71c4bd5abc8fb7b07bc92918cf44f7b1214248541510eb3b4dda077b1380e36f3ba40a58ceb3dc3d3cbdce72d49eacddd60f2d58e0e2d41d8e4e3da7b8bb7959625ab467b97987527c709e36f62e50b8a26f2f9853933dc6f1ea0e28acd9cbcc75296c71cacbe61ea5acf72f3057625a8f9a94e71e77cf3))
(k 9 14 0x5a93a255de0e5e41c3881c8c754f132d5b228918b8724e8e5728799d4f2741c9cbe6289bcf8849688397cc923ca7af91e579e087d5101dbcfde3aa0bcec84f1f61cef50f33abcdec6c79288a2c91bde764d93657c8eabcf04d90f92f9b677a8cfb50df7ccd13f2d5d90f4f26fc11f73ec79289a23e76a3ce0bd9d93a0a8e5e47f7344967439299a253dd3b21faecaf9927054428ce8f36a1047de0bd8a79d365e4797ef1d746d592365e46cbcdab2774cf92b039071b2721d660cf501af90f52733da23798f6479c11b20e074824e2883ceaf9144f2bccec3c8397cd3cde63c9c872765da0e88a9e4ebe49d13aa2793b29af31b3656a3c9c87ac62f31769aac1d10758e8399d44acbe26eb4674d120ec8363c8741c1f64e0fb13dde41c3ce0b257995d3972a70ca9d07c103a0ebe43d75c2b0a93abcf3cb52d5d49b8ef73ccd15f1628f2853e20f514614b564bcec83d4b515af92159abcedca13c82922a18f5106799babd0fa82af3733d4794d0fc819439907a863d49968cf5c50c5413ccf5152733cf671c2e9e67a98a7e23dc54cf52a47baf91e4cabccb162cf7cf9b)))))
(br 188
(br 48
(k 8 12 0x311b0a2453a8d9b827bacef3d83bc6c9ca71446c1b6f1273b0ea36289773667bd99e063c936a2366e0888b361eaf798e4b3bc373a9146cb37b272ec1e2893a98529b99c6d3bcbb67aef1c47bd91461451bd50939def705c4d054c46c454d89e752744aa33bc362a915ec9c51135ec510e8d836759b37036a2155445d3c9ebd11445d7918ca5f781551174f6f23a760e13dec5dcd94ef64e02a1ddd60e678f61d0714477939d89a26948630e839d81d514d938dee9)
(br 58
(k 8 12 0x4d8ef27acef1d50a274e454453aa75949d429489a179baddd08d936bb130ce9d6b8992a1c945b664d9b3d79863ae36a664b0c1eb9e0c477936260e8d8a33beec9b284733bc9d3a8db39760e5046c1e73be9c1307d87206a8838d841079dfae4e0eb0e4759b031b35228a840f765db066c778ea67bd8eb36262288b2a751c485b5150ea9e2520a89524ebbb278ebb78729ba11b3718cbb61b78e25daf3510ded4bb53d081de9ebae6d9b3ba6daa5bc9dc9364eb42bcc7567dd229f0c60af3db3753c73e7d93a209741c98d043a2b6a518ab76cf1069cfe242e4af33657baea2538aa6341a1073b)
(br 38
(k 9 17 0x396703822009ca786f399d236ce66ca77b1de1d66c0c9c15148ea105d66cc77b2703cce27531330cdd6c61d60f10f37680c0967a748c77df4e1ebac155f79c8f29a5398cde394918ca13c9ca081d0ace7278b3c1da707c9edb6a3d7134eb8fbac20848eb0d43d441c0a83d44dd6188794206720f10e5478ec6bb403d3841079d29d3ade24bd83ca89a8deb5417513afbc05311bcf37a6dd09c9381575273a7ab6c392736c3d459cac5103a129aa884a3958a48cf794d1d4756f274eaa2821c88205511f7d093a85294f072d40abefa7284a38e535d21043aa212904a439318a872a6bb45daf937cb6c4936474515da0d38a9288927376be46da8eb838a2030e7758a539146c76c9b1c8f7c70920d51144a451a14f271b03c791b054533bcbb3a8ea9ddd0ac539218f5c1b29074722b6a0a8e41d1c8d872750f791d47541a1072748c31dfbd4bb1b7b2bd461ecaf543ae0e158ab623917473778e4e3aa847527673b)
(br 28
(br 220
(k 7 12 0x549c15a719f78827338384f4f864c93c5d46883d883b4f8e16a3cf1ca79e25e79e01e0e77b613cd89d073394cb113c573d38eace29f0cc9c76d83a789a61a2936ea6f37364b3754e9874e4e362cd3c992673cc159ba99e1e33a59878d393cef31c079d268791e34e09df4c713cc9c84edd29de54263daba8bacc70730e9dbc1bc1f1cc7a7632b)
(k 9 14 0x14e75114a23bcc703144822d505d451145067435a79de075b783da82ea189254431451b0e48a031453b3bc9d3a898c651144637b40a9c8e89a63291b4f09af66f13435513a976de36179b78ef1ec0cdc2900282ea0aa858c4950bd8621d0c6c4350e8493b3bc310c4768c9d1d6f49a82a2638a26da0eef31e75b7958589f33ef0e9044f68877749dc951344fbcdd61b1d1d505e41d33d44678a9f30c3d75103baeea63d92c616d43916aba8342760a20a8380e629e360a8334e670361d5107436f2a1073b0544f2c5141d75376b78d9b85d278723e4779ec375e3d39b39e76509761d6039d10462ea1e80e9e778278ea88a28a18ba9bc6c9c9901f7b44913eeb1d5043920cef5109ca70f3d02a0e3a8546e849d2693c43cdb0dc6dd40a83bd87672f22eb1b9b60ede5639cdd60745129071d59c6c1b0395da378ea663b0c5d36d9e0e8f9e3a899ec7b50a6841cecb51473c60edaf3072a2b5136871cc7598076fc3a736d9cac45158ea1cbd8ad360603878b0dbc60a89b6c3752edbc6cdcc70d9661e6f73cdb618a279c7d93936c671be7972bdc7750c46a3ef2ed3908aea50b0ce47783bd4c209e5d44c451c8ddd815e7b397a13bb9d2ed8e328f3777a2e9eca3b263bf78cb87422ed1d8778ad393ef7))
(k 8 12 0x5383beecbb9b0f492096ed0407249a2d7bd2ed7b42733bc1d038938e364e4eb4f50183a26077dd983b6106ec9d61d6db5e62749ce3838b26cd4a6c3a39c5f25ee3cfb1b371874220dc83c6f4c32871ca361b5f64e4208f47537c7345821c89d7a9738fb6d7b128d7a6be1ce8c37ee1c944f99621471df78f112474bd3650b86834e5630df797682376ae51d2a4738e370af9639383613373b)))))
(br 58
(br 198
(k 9 15 0x179a7a8bce6c5e6c614c4c51298d939d362a67da986212a88ef1446cdc514d8deedd23e475851079ea3a9be768a236767f55183d14cfb1e47cce7335aa3f41ba88ef374fc4ddefe245d19ea467f96e98a37745fbffa9ab7228a7a84d38fc5ba6ee6813aabcc2a9fb146a38a038edc536bd4798a91b0a2361e8ef371bd4276649186e4ed039d9fbcaa474e6c97c5b3521196a76aa9b5eb3c6ec335ec79648daf309a49231c4dccd9e24f118c45713e21b8a7fa8a63bc6e9c37147fa82437298ef2a4e29b1446e3bc230906e29c937ff55e66c87784612289e7faaf5bb08d3be8c7883ce698b3d4a96c8fb1de0ec3bcc6ec26e6b64a1bb1b0df767506c8a75853150acd096a6843cb273479376847eb737662ae6a534c5345e4c5c9d95e614c778dc60e5081c75dc7764eb1de464283bf64ec22918eca13c9bc795da8ce72166c511de36bd4850f52a5347564ecb3ed81e3b62883bcdeec1e2095449ca60f10ef371b31479bb1bc073931cf114ea2039c98c7980e67db3bc3)
(br 208
(k 9 15 0x25169769b391de032769ec4c08a88721ca8e793b41d9ce3c49ce2687676cf110a1ebbdc4d59af309abcd7d8a3afb61f5268a9190e8844b7bc859ef363a8eac51373e6cdb7b0309a3bc452edd9ec4cdc1de54bd8bce6c1e3a8bcdec4d4c1de33cf119c7250a14dde633a4399da53adc4eec1e8ef7b17a99ca6039b273343ccc93c99a791f63c40f531eb9af6e268778634ecf9db3c4b718abcc0767ceb4edcd0a24a509c8f29da9b53b62a80237511447955149c8bcc51311b8e5d42eb3d02594375114a28df2dbb709a0ebd4292294251375e6f63c862a2499da13431292ab294222e88a27ccf58a2fbe75dd918a26f274cf71b526c72f2649363979179b78a207b79f331144cd5aaa4511edd9f32316a79145933a54d38894e6307314f2ea1e9bcf24b0a4f56b9798bce8ccf0aa7abcc3d3c8f3bbbd2d425cd549b6278ba397dfa212cd8ea3941bba13b)
(k 9 16 0x14e9d310788623920af36ed1b077b0c9de0f10ef07a76b938b79e2265ec78862134efdb078877a76a778a637b9c1e21bdda072455e7b60e4610b3c41324eb836251c99aebb60d8f23949128922776bccb724b5f769d81ce235c8d977b61ea1186c78829bb0f72ed9b3dc3d4b91e65d8f1dee0959ab31b0f303dc6c78af7136361de06c8c766c8ef3366c399f3b60ef0d8f112485128d84a9d3b09477ddaf308c1ce235c8d8369da3bf5cdc753d83a391b08a511b4f07685aa11de0467d8993dc9d73b53ec6cdc0784bba67a822751cced092a2711b3b134509bbd86c64ae774c53c997f79427ef491768f467a82aced3d84a8d733e439077f79bba33ec8c1453c6c761f13f896afe3becf650af5d12f4fde9bd1dd284f2509ce686e4d0dce4671bae9bf66ec798bcc5e676367fa8d8bce8f5c131e50a1cd09d81c84cdc513a8ea7276bce74826277af33b0eb3bc6f6ef3b2df7691eeb285ba098dc793b1e455a1237504c37232537428919f36c8474272508a6371328592469b761c914a6128e4ec5d6dcfbec3d87a8fb298a22e131da798a3c9c99a4a6ca7ba6943763147d952a1bbde608ce451251153579839d3b75cdc7784dc12c48a75cd0e4ebb2629d4d926cf530439791c6877bcf71e5823a9346fd9dee509e48c7d84fb714451231d4ed798f2ce379bdd8ded81de6e09ac51debb37db0791de6e3607d84f7699c6e77864f51d436228e4994ef3d36c491b2f47ceed448c516c9a2be2f276bcc6ecd89ad9db0f71447989b2176c7783bc6e7b87efbdc65231f60ef044ee8c41268a4713d1d4ca4e977747dc9515add9be7afb)))
(br 48
(k 9 16 0x1c46272dc3a6e37685c7907231b80e4ef603d3b50c1d1244cdc3d8ef0c44c9eec0f3bb9de0799383bcde6c00a883ab1492cc2e4d231383137046620e86366ef4ed0943604cef5ce5d21246c266e3a8dc1e78e4e760f70dc789425133d6eea63b79193b49da1e170273b4dc08a896eea0bce90f44c9c0c41cba67385d9ce1e125744d519da045449c8eec3a88aba44922838ba45c8c112688a0e531356626033714cea1e9f3378dea849dec0577599e060e4e90f16ecf033710c5c1b915d4a125279b09462288430cced2d0a812fbe9c6e3ab393b463eeb5d267230cfbac4c2abc9362a11875441d01b3a110ea88f2eb3b4d77b1458c1c071188a53a89d614bb51de8c7751d496849cec7c84e7b2d46c5f264af31469e788fc45d14c465e8eaf9270f73b446a717486be4dc5d1438a4ebd4230d886254aaf912a3d92af92707cc4a1b275ebbc4d91549c55689fbf6499cda70ec51275eb3c4dde2e8b2294306c8c1cbb42e0eb1bc6c6f2eced375e7760f708c3ac439da218ddda8c3dddaf5264fe3fbce22898dec659ea3cf1c4e71e62189e7681391ced9e209cd82d0708cdc29d39385dec7113ca4dd24f4ef29c9d449b0eb78d8f129c1df764ed284c6dd60e131444a4e766683bcc53aa8a78de1ef5)
(br 198
(br 38
(k 9 14 0xd89e1b1e60e43d512b13d53c515ce363c42b28e18367527695cf108cbb9e2c30f2463cad4ac3694994f26f9511b1e26c8511b9e21598c9eebb1b1e22e92289cea22b1b01ed83b1b01e1af5174f26daed44514e77b1ecea3ac28dd8f63ed511e22edd48a54a8ed8d9b606bcc1c289593d46c752e9b66d9da88722b0ec5739c3adec7b6326c0c7918cf61da8bf71d6f881e2c6519de360e0393b5b61441dec8c432d5423cdb676146ed86509e4798f3b6548a4853aa8936f23c46d74e388a5307a631531cc63cced3918c0cac291c8598ea883c58cac6d768769dedb1b6a2563a84c6da895ced114262336cac0d9c1f79c8ef0ba0e463a8983be748bb759da14479acdb627a8f3c72770c25dde9da6d9873c4779d865451e5d40d005bbc011de39c0d2481b8e0e02ce9511b31d8a0f1b136dd43ca89c9593c42b124560e3c4d92a4ab76bd45d878bc97aca3dc77b27)
(k 8 15 0x4db14dc370e69e7883dc396ef3b284773c464993ba0de88fc53e7653c4533779d8f35f24e689044a07b98cf10f307493b4262e1e6becdc5ca628041c2e0b80e9b0eb1b276898a21b1de6ebceec9da7b11843071b3356a5ead41cbd272b26d7b93e53c43f79da4cac50ca776a35e65aa7b9b33c546bd47893b43bccd588d89d663765cb3592116c48c136758d8ea4d11ced27689952d91de6e0ef2c4ac9b1b2b552462ebcc3909b39c8c668ef0f10d93af5db13c426762f7659a564f5076ecdcd91b2573c5b63b5eb8617aecb0c2f5c31620e3c4773e40f9d88f11d8dd63c46e7a9a2d91541fab1fde4c9c8f17b13b436863b0779b8761ee3ccb10d90c78dd876130dc6cbb2f30e4788bb46e738724eb371d86c778ea0f1272c4dcacc55c83e478cf5dbc7))
(br 80
(k 7 14 0x13c4069de21eef36c3f1c3b21eed0722edbcf1268011b514eb01839db1de0299e2873b4061bdda10e76877ae937255623c8f351accc71e5ecc71b1e226873461ea1cae4c90746d34393da2af30a29a391548b638fb60e06e748dc7b07270373c49d21e7ae4ed3d8f13746a60a895aa94d0acf76c9d2510ef37278b6c1f69e3afbb4db0717)
(br 92
(k 7 13 0xa2084323ce7784c9e21f78f39de13dda092135e7760a8c5bcf0cc36f70e71e6287768873b6788789ce1e73ec9e33b4151cfbbc9d25dcef1f4bb85dde42b6d3c776836c301f763cc0f6ef9e34e0deb9423129dbb46c41278dbeef27a87bcefc75ce0ef0943bf1c5beed0748bd5b73ec39f1c3cdda0f3a70723cdb78f3bd7483bc0e9d67694200c2eed1d4778d84cdc9de37b8f3bb2f5426e5d83cc6cc11de6dcefc727)
(k 9 17 0x2c58ed72edb6b94c75da4ef179eef2ec1f4e6db76882394edc75da362e72758789fbe9cbcca1c7072ccb3049c8785d9e21e24eb1e60047584339c0e90ced4ef5e636842313da58b66f88827911077cefc701c9921188633b45e61e73bc3eec0f1dd635c78eed07883ddbbc1f3c69c9e21e38e00579acc5e6851e24eb27ccf11e478e3838da183a0e90ebbb074426f12f31702e9bb64ed9b1de4d81962a91e9629224a2899394411f19d64ebd727c8263df1c9f2d71e65acd8bd9d4289e23df1c1de3d8e7d71e20745c7542a08ea854d87784896ecbb27baec58af79e226adc788bd9854ce59f21e260cd8a23bca96083deec1e21de2e60eed136769833ecdda39edc1de9b276ee726c5c4def7ddabec1de5e60ef5f78e4eb0efd7db1b371b73b40f1276af9276e388a6f761cbd87a4ed6d9bcd8ef1ed360614c9376228966c4c512cd246dba8f6db25412843efbb0f353b5d75976a7072ec3bf1ce67783bcbb4b36d83892a914ce71c6c9c6bd380e75c72854e0b90b8eb79f23a49f20b8a79db3e75cb1c79d60e67ad18bac6f365b93de9c2e58af32c71c6e3cb25464ce3838ea593c8f27cc5420926c4ad790f493930a0e73592b7264a320d8e3b14c4fe2c93271cc74ebda6ef4788d907218827930779d387883bcb71b8f51ae3bc7d88541c79ea10404d08fda729e728bd54f3acb56c8f19e26fb3342a20b5d7585f7693e49d61debd41c1de6f3df0c31082311ece99f260ef303c505f887a1a3a92b42721c90a4b8a3f8eca84491ec28ea2731b1db2b)))))))))))
(br 137
(br 121
(br 143
(br 168
(k 7 12 0x53166f9b54c53457ec515b386e6d532fd8baa2eb5cde66e6aa78af1c19ee6a99c5d174e5f4bf279b6cfcc417eb826e27bae98abf670fbaf9b77074431cf43c2d01158bc41bc72fcdc4e7205705054f641edf31775441049b6ba0d9a882c71b93cd798bbae5782638dc5e637210dd054f0cc309cf468e099d34c1278b3a18d15eb0f041b61eaa0ef1)
(k 9 15 0x1e98c3d0ddba7c4e43e239c517cf0d8a61ead7801be66d4f11b843a20eff98babcf54790c967742790f744d21ef10f13cc3176eed9e2268797789b6d56eaed2f9b6c9e3bb86022ed6f127baef6c9e6dbc337390de67c6ecbf0c4737ccda3cc0cdf314d7e3b3736ede28a641098530130cf6739ae29ed88386de1c8ec39533442a9a29904f5788f6d50866d1e62f39e3aeaf355af86162690cccaf04d13f799efcde20d4e70da2c5af26420cce286a530941c3529af10f8938dce6ec219327a268c9ae6ec61bbbcd04b20f36d98e2882310d4ba5a14c642d314d02ea65d9b9e83d7f3ba722694c7a0b89dbc1bebb0c2c9e2b35e2269995e0ec8bd49f24f3a706af7040d50c9a62190f993566f983dbe64f13c853609edf3c317887b821e63fca68a67b7cf64e49eac30f89fd59e78b6ff787ad90568239364ec798d999bb14c5339dbc5c7))
(br 123
(br 101
(k 6 9 0x19ad931da7a20dc6d9ca71b94ecf8235dbbc463a118374eb40b8e83c03069cd1866688ce6c01d329c36dde1e3935054c1391826e664f31b8ccdbd31b2b)
(k 8 15 0x6684231ad51b5437c13041712836260db0c1d371284cce0fb2038e4dde6612826c19935583a24e159784a375e668e5a6fdeaf0279abc409cc95ac137d9152cd5a350d45c2f7ef011ef4c3a66b0cacc43708705a61b8e80e1b1bc9cac737a820882a422d364f45e2af353055a264f46b7cc747b2646a3a1ab0c3c3501fde208435a4f3c10059caf35d306caf01c2bb3323d8cd9915c1004d4e53c99265a21095b324ce08a81201265bbd04b24c9c83ec835ad2ce64c41b1b9195a67bd43))
(k 9 13 0x156450535e2d923364bc4544f22d79e8ca27d58468a178e0936228ed79e8c8ded3178bed0ac24450a8c87a1b86c8a666fd902c8a0e88645c5074af5d0750c8bba7a0796686df32623f37f131d763234cdfbbd6656ebec98e3798a62316acf7642b2bcc5ab3dcd99094af3d2759aca519b415d79e8579ade66b5c3335bfb9064cd368fbc2d2b310eda618958cb782a538dd8cd95f8e8de56366ff1463a788484e320a89f674cf46337853b79b37e03fbca72b0ac0deceb8d74cd35fe299e0a086215105bcd93799994af1198acd3108cc76cd7e89e93cc18b64f774370a9947de153341c12bd8e137047b3cc412998e533d5e209b833ccc14eaf1651a27c45e2d7d90947b9b5635c3dd9a36a9ec37088d4db1aa7bb247837f72726695ecdb9588723f78c8424a2bad0968cfe22509407576436802723b2b09c9a41314ecc4412284276321c8ac410137c105631d9264862e8e7642c311c987b22b562bc644a4ea8cc40decd585698ec93cd4f837e1a9ec7b15d894e37c1d33359)))
(br 123
(br 91
(k 9 15 0xfb40deed1b8aabc370aa08be3b25daf40adeec9b39efc5241b1a9b293aa0ad197a5e2538dd7a3d104863bb20dc549e60f9e3669da377826494bb26caa8462b4d2089a63b66fcd9bb6089a49a7d105bb255085437c44dfde31e4da9420ea68c441150d1549a0ebed00e9a566ca08b54f208a8d98e18ec82a31cf3f7acc621d4d166fb4a56a8aa7966c741377b2d5926caa9046c9aea81719a6d1846c95e886fdec96aaf76705bc5dac33541e20f1de29b2d334d4a1151f45a3bb22ed3345a4e1897817de2477616b342d1786c575e61de85a0d8e9899a3715cf324c3cd2f4bc7043127a9687c536188ef1501c3bc744de69aec82f00c741c2d311749ec0b0315cf1241b178a8167a2d3769ec7427079a93b4362f769e669a3761f3d930403d119a3621d95dd79a263d0de97a60af73c3bbb344212fd9071a34e68a8cc717bb23553748442d6c86b7742058041c1b1d8dc322a824f163993822d56664d5eb8bd9ea7f5be666fefc32acfc71c9bdbd930cd1bd1e2136b5d91527ade966639e1a97a420f9af517bb4399)
(br 118
(k 7 12 0x3650a03cc82aad3b0c4a511964444a7a178b1c6d7bc5f838f46242929694207212f45504359d28c078cc26f40104874031326c161d3704c4a37330741213232d2f45909ea8aa683dfde1ede97f922083dc95290d68c755157b2c73d993649baa00a7893210a0934a73dd9c143)
(k 9 16 0xc915bf78f438e497a3a5e8b41d1b2b4903a760ed353657a361d8897a4aaa4d8d916cd95444bd253659a509098e2a368201d24c73b06c826e20894cc6524892411b164b4665f9e1b8240f1a7074137a665086faa4d80457926aaf4cc54a117aad5adf1fda7eddb2d4de6dbfde4deaaf40cb5152d4d06c7a4103da3bc42d0be4cc6c23255506d6ad1d3bb0f40799848821d1517c504b67456e48fb5fcc5e5eb444704a1078de97c454479a054ac6e3b208fc449bd125c4bf5ee0889ae1e25e2f90798ad7994a5e33dc6c715694a924bb20f983e6d7c9d9ad0bc724d9a5c1d31922483ec8c15e21e9076454d960de8073b2794eaa16af8822a715412fcf02a7a2f4b406deb246c9bea8aa0ce8493b0b82da1126f41e9997a764c97ec8491e6474e278bbd7e762ef235e65e88249be2248f44912ea8a8822093e7b82a2483af51045f2578dd8420ceee64ad5ea48d3d9c1006420d80d79aef1834e69af3072ac1517b7795a9c9e2bbcd907d73645f624cf7dda126ad36678d819b8c19917bea9577a0aaf7254a278e484abceec2f51b1e29d174363)))
(br 125
(br 88
(k 8 13 0x14657b66c42d15fed054c925010dc4a1280932432b1102a22bef00824bc7b2288811aaa28d86a63024857de6c8a88d1495c401089b3622eb8a843d0d90e64644d388254d21aca64847efd9156e49db15093a35d50544ef154f22b88561180834b9195d13bd64d71bdcd185536dd9baa1cd1bd42139ed7cc9c87a0dec5429a5890dbc5dbd98a2f8aa90eacd9a16ecc9c94ed91a69e2233f6534d3435d1333ac9958bef4531)
(k 9 13 0xd30858c490ad342d435d2ec346ed8f32aa278cc93292a726e6976b1b51773231aa9aa9a4c8b46a095dd9390d45a0bd345599213f79b2c59910c091083d348b62622a9b2bd21cc862218f10c674fdebd6aec8aa4c98e2dc8d97b155b33362726697cf64315d367540c4e7668cc51dccacb79fbc7b29ac4e42ea1cc8727b1dac89931298ba336e4e534994334d3a17698e6a285a7e9392e592ba1f5451748b869356218365a74e56ba92168c62b210acc5341890d749929d768ba99d9493656a9a7342164c8b25a2105ab22bd0e65bc59324245a5890b187efd95933c13922688ccf31b11b2cd09a11c546c6169ab72de5d8c4c32fb8b6ee84bb13919b2d12ecfdafb99ed95dea8b6be64e40784c87764c89e778e2990b124bb2f26444870a2677471d309eaebcc90bd4ee20f329d8ae4ab53cc918c355cc8a762b931453d0c67a3145fd8977924a4c889ea288a268eed4129685ea763378dda5e2313a29eac96a1ed88bae237cc8c84a228b1b5431dac8df322e9368484533d8b2ab34e857469d8a2989325c8cf996d4ed58e222812f762b91789bccfaf2bf6664f4d964992b23dd8ae6d49926812993da13915))
(br 124
(br 107
(k 9 14 0x72048ddf9f789a5e4117b8e128c7342dc10aa469a159148217a894625e9a168624a73b21889a4b625f8ac4efd925c56f2ec3dfb20c76427c9cd09562316f214921ca9d8b9a538e4dfb3421d8bc27979f50bd82452c4ec72bb46731704bb13d9e5fa639d956da8a8760d914bc725a9142f1bab124d926aec6c3b1cdad098ab1134c5bc2c5d9397ccc111e2b79828a5d856d41de232fd7c9b2bb5e60a83776d399e118c6565d97d382b6fb1112d5629a138fb5774e58da9fbc4e23452518e3efa72b35d4e5e3069cd9c7230b4b1991729cb5a111939c9e8c1b5228574e37aec3ef5518d3929b2b1176e782f7608d54634e725a8d3b12d5347889b9e33dd982190acc4cf4e2219efbc6a175d6dda4f1294e325e678aa3126e39bb462b9c1928495bb4bb6eda7094338ebb43ef5567335a6bbc3de31171b33)
(br 105
(k 7 10 0x722c46c5a4e9c9d8923b036fb5b6993923162764108ce49c99162252732562252b4129d6a6ce089b7211d89cb78094d2c4e2223648c1709c8ec4e4f423189920498a689e9905dc4a735f769638e82362502e9a0d9897299233933)
(k 9 13 0xbc0cd0988668237a2962c90165a539084a2b429264853d9d304408e9ec83d2f18ade238260a76e504118bcf40aa68bead24188f986631d9b11246782275bc3133b9390b4a7111785e4d210566ce2e0aeda6820569ba66206fb3a63186e310916e0ad4e6857400a284d19a11f8813a607d09886e0898c749958cd85e37de20d86f9fa6920a942284dc470437cd16223365898203fbcb12497743a682178162537139822e578dda74b90dc762b3dff4832111788399a4da11343a9d155da1726f9e279b26e674a1138dbb964a6578ddef10f44a9dbde72ca2f524415da74c445378a491827bd1f89888cbd34f649d230e4466356165d893829d14c4a5d989a6935613ce40d450757a936a2a1c94e371108a237a0e6cc3964e28d44922888a8de255ecaf79c8bbc4e5e29d14444a465388a72627a27914c14e8229d7df7a044f4c5450f50454a74e89eddf7662094bb31452333124299e9b29e0d8b526ec0da797e921cb154f4c530f4bc3d39c1a171)))
(br 97
(k 7 12 0x1790459a719eb2867ef20d89f9c1e045f6bf1649767f17efd92ec8792178470564c90ccc9767ed1697962229258989e83b416f3f7bf689a5186447241508e081ba70dc5e2a8ddd8227e362e221cc8129958989624eb1b4133)
(k 8 13 0x588590250441312f364b20ccc8436286345041920cc81ea749266c444f42088222021583c2d113d0844116e28921e248f68862f09024925a56174258882113d082862097da8862d08482222097d08a8b150a19629903c3a86224c97882314d33094324b50deca683637b1134877643421e90c43320361742508a84a2b3d4902c373d2ec5de7a2a2f50b99acb187a056ba55430bc2f1b4d0cd554399213258a2acc832c910c26c4c419317641b21b166455698362aa1937647efd9c5c106c5562848ba32159b61b55d9b1416f))))))
(br 139
(br 123
(br 96
(k 9 14 0xbb292f42a00b1eecad1e21a884ad29d9552f459d6b34d7bd552b455d68a9a875046526d770a32578aacd5244e960cf12ef769bcd925de55eb95abbb7d900d6f8e7a1598cca3288c9e3ba3a66b74d4fe63115457a263af75dbafa6cac4d1bd2a46a635a6886a2a5698cd8152efdea15add7893b5766334ab623058ebe412159aec8cd354dadeee8574bb5b98e555bbf7af53747b9826cdbeb8bba13656a20dd82b6efc4c76c9acd835c73778d4c433f1d0415ebaa9566bb21a9548eb4fde33ef53642b5aebd58ce6f30a9745c9e36ebc6cdd4c963953aedd2dcaa5e8f32dd8e3c5560f35bddd396e58add8f3c45dab6d96f77421b98e3cc5bec8f10f9b676eb4d71b97b6f66de6caf40ad8af75dba32a741d5dde80b0ebe982ca9d5e8a86a4627474c69c6cdd85a2b148aa669afe51d4bdbb3d7a20d82476ca7f51f1194242ccd5ea0d08bc42abd1f4290f99ae8875ab1d02b3a555ea0ec8ea6520877046caf10a45eec1710476d6ccd92cc29a103aea55d9071d56a2a319b39)
(br 99
(k 7 11 0xe938ba273b074dc355691986d12af3582563e96e9b850a9946a0fae8936cb62227e75999abd215bc65631f5469c6516d88d823a76a8fb426cee8c37d36555aba211accbda72f5a37601af73d942ef45f4a7655a9a9c976bd2eed4bd5090b6203826bcd8f76de2ab3c4de88c474b16795ae966231aafb5e1f1310c5a37a538a727551557ab5bba1392f)
(br 95
(k 9 15 0x35cc15f13d30c9e36fba60adcb47e237078b3ebc6d84cb417c766da9a20bb79b05642679386c6093854f4b560b44153b1d1bc2bab2db330c0f1af61b5d9f6a50e396ec71a9379fb20ab3c639b5a5b8b41909ffbcd8d11d16d98279b09e856637765bb1c2d6ee087cc639a1d4ac1cbe2d92f59aaa5eb28ca1f335ad3458e1f3cd751b0f7b34dd2df35d41f13dbd26d94469cbd1d42a1d6799766a36324ad6e234e1599c275de0197bbccd53d9449d6ebc427abb318c6303ec8c61b31ad9d2a456212f4b39d29d4376c609abc0985e6c9c2b569099ac1153458ecd1b7526caf00ba968ea9b324ad15633330566138c69c55bb6f2f364e22ad98bbb32ece21599ecd4ebc40eacdd40ed9ce957641c4f0e83b9db32769c54159569c372ad9de87bc5a652fa85bb2bbb503554c7bda139)
(k 9 15 0xea3717bf76966060a8b978112156a152f5d290742f54add36ba5a0e936bb114e9365e07675c4c4bb7ef5b96f5ab303cff7adc0e04d8c469c3b5dce8eaa731eecbcd4cd5ead42edbda33744446ed98eba87acbb2cf64b33eed5157d07bf447d17862155a8ed9ce99a5dbead4b5508fa9bd9070ea7dd963ad6bc4ef7d5a8a9a9c9a2350a46a0c6b676f782a688d5c4a10f2866ca12b2f3446a119a22d2bb3375a2cda100cc73b15cd8885250b2846313e2725b8bc43b4e7efb30d6f7823bb055c47b1d4d9798e42d89574e58beacc157118cf63a53dba6c4450ba8547d14ea9ca79e976148521dd13d26c23d1366b4ecd7364034e1395ade6a0e3d8bb6f352c456bdd38c7a1753b1b02afbc525e8c9560addb194215750ea1d7de3a8c8ea3ad0949e9a2a11f7b198ed156ba9d801bb679a9798ed9366cdae53acd94c132884d42b5db3db29b59835af6c8399abb6c9b366367369c8c51bedee882e63a6d761b2f2f4d96ae89197ad12b06c6a5db645d3cd13347c6ec638198e2317108aec43e201a70f8b34cdd1d92707c4d4bb0d054acee84e554311b86215ad16efa56a9f34372d350b46a3a09ab41d3b054dcab0b5c5526a568c42b370ad566b4e0e6196fae64e882a5b9ad98763d214142a428ac3b1535a71f42a1d8f8e8d8888623b2dc1adb8adf43b5515431559ad6d38370d0f796854b51d0626e2f113359d06efa6cd6d88d8ba689687ccd70288c7887cdb20285f5744d50b7d0156a15110f888c2ab51d01c2303aa8c6272b353951))))
(br 124
(br 86
(k 8 14 0x121f4e4f43771375925a8c5a13d1aba8c51c9e89d1535714f00ab14f45b8342578c6acc10dcc99d15579537aca508021365851bb3ae2825e9522638994f47d32a17247d1b8fa63565cb14ca7542daa29ba5ed1977b65ea84a767d58f7346f1bc6ee8441298517b8a62a876cb962d8b2a48c5429e915bb43d2ecc44550df3010f5933c4b337b268c62dea486a629e8accf49b559)
(br 91
(br 119
(k 5 8 0x2ed5e7a2e7f889f5627af10f776743d4e93a526791766d49d31)
(k 8 15 0x13d7af69a21200854c4af198a42b5600b47243708db3a2689f7a78aad93b02eaa31c2c54cd05310ea885dd7978b67440caa814f89765db3ebdb3aa0e8ab14f457d198a0b075447b9a921989cab004cf2514090138ab3146aa7cc331444519e097377b6bc48cc92e6c40b11e78ceb959ddd78aa41248a882b5a1652bc9b0b08cf45507504543d292bc82ca0468ad93ddd13db36a02d76817b25ab054cc141a175192aa689f334542eadd2ed4e5481b42ebaa0ab546f53aa9d734011bc1c2f1551550e28352adc99f664f7a1b559))
(k 9 14 0x118dc371551228b33529c3a621914c28a23314952154165047fb4061d8a9bab527711f43357ec87a1493988b33d2309b274126cf454230ab2856652bc2a1a8d9c1b3211898a527bba208821ee2dd86341016139e8b504af0684451948410a294966d5d4492154276090848a188d542b23ea8e686a568d4cd3b2c4dd44712aa78ca8b3a22ba838a242b14f4bd24905943d1650a6637964bd65411650b9b4e328cc820b706845314382cd41229e87a4da2daba83ba32e46a2e62998a2cd53324bb514f0742319188a514ab32a0ce888a128e6813aab7a84855ea8594ad50ac9c504590ca35c9dd6305445941fda20b790a2a660b81751cd2d465512142a8a663e9c53c3704e2aca833a198c10ca08a8c541a13289f6aea24a84a1de655ad450a0b2df101942b5248ca82311c4dc4f20998a95e4950826cab5272798cb8e20cf10b38e3c5bec445168d46224918aa1304d04c50aa29987d29168cd3c513893c6338a09b88a41127146f32aa8df521d27bb1b)))
(br 129
(br 143
(k 8 16 0x1743d550cc2d4f3114c763202c6a9e42188d56409ae817273d31537ba09968ba1304c2a333d0af74f5813378bbc32090105938bbd4e35188a87a552104cb477a08160a876ba1596a097613aabf781616a095d3838ba4f0137b4c55d0ccf4c70996a09a2d97ef0bb778a24b341e84a08ccae9c6cdd87c75dfbc68a4b18a24166958a21f1dbc5b11113c5eddd04cb504534ef0484e37171d45a822dd44b24133bb1d4b75119d389255318cc15082565aa362363f166ac41f7909e84241150f4a5d4311259a1216a0b78d94918a5a825d98ae832590a433fd43acd9f10496a6a6686219642080882b115104a4410b751244962e68aa82de03d366284a484f57ae913cb37ac9b0784948ba412624d83cd878a82ba6387b76c3332f)
(k 9 14 0x18c3d0f4925e436f06d3aa222a746f2f1150f24a3678b751b11747a87ae326dd862f36d0f746ca182b750ad0d927a078ac58d941d31da9762b3798541c41158bc6c444bb178d88da882e35c5e1b27552ec3c4ef171d1d43658b6d0eddbecc14a096eb5dd18c5ba085d44b5333a8d99e648fc514a4453d0bc6d4cd0c5dda8ba3199a8a5233c92f9b124fc45537aa4e89fbcfc4666a279ebb64fdfaa60b34cdd93e61f5088d744fc504492dd0475199b25be0b4574f77421a08826608905759433669365ba7ac415af137b75044f1b7331b1041e3522e904ac1c3b0282d765b8cea4532e958c1dd9b1151a7062a6332198e766f163cf506d67b60887a1da4978761a8cc6cb111510f58c5124892ca6bd394f66df3cc4919aa60f73f11e74e1e924836624904112082292ba1e9258d94cd05c665dce882b3a7079d88d97607b8f3a7072ccbcc5e74e59d888a8af114e922196682fdec13d0a4c6ca1798896e331b1798eca39e73aa3ba1e83c50c5e0d90c412f6519c862fb3b5037516505c669d1b18c928614b44b514b1966de332fc9c5))
(br 103
(k 9 15 0xc90cc2e0c9b91856353114676371515427bb154312bcd2bdb25db76a7ac45195e68462f3a0e1578a6267de8bd1aeeec8be7a2bd0f887cd57645e93875247a0b8aa0a59ea80b5e22ad5e2854c6ec1d05d6246278a86e6227ecce8666183c6c59f465deed354aa020bb3d2464954142a356aecd797a119e9aac5619894eb162aa9ba151a9a2aad562ece383ad505c1aaa1f7aab54143b0f9972a6621d1505c1a4935176b95e20a876acfead9ddc5cd3902e9de622aec81d4f3245d245dadd3cd9b12ed622f8e2a8627222956c6bc7de373896e3917895d889e22a80988d46e2e119b36e39339d0938a19d386a0e8a9c98a55b10aa2b0105c573c433131b99fb33b9a360ccb713af2c466461b8a8d1052286e330d45d633bb20b93c44c151995872c50dcd09ec53903b9b4e921998a46a108cdda9e17153d11)
(br 163
(k 8 15 0x922e21ed8939a1e90ccc655097a9d6ccf1286cd867e2154a4af0a9ea78bc5421e26e8f9e78938a1e957676c091d81eddaaac90cbd50a7999facda5e9bc7f89084400ddb6685fbf34e45d90c5c212ece45e57ac82e86661c83c50c2108ace693dc3d1cdd8373c53d8c1133455d134524e438aa8ca225e2487c4450d74d1088863e666d7d59769d004db7dfb21ca76bc11150848ca4111765e43af3348c11153d13aaf0fbce45404235ee882319113345)
(br 143
(k 8 13 0x619ae7a5bd884f5513cf41489e3a2bd39551aa72622a8d1d5393db11549e5da7c71d42a9c9f11570c379f10f88f9fefdb0fe2727a1c8d524085d45d13ce78d89cdf355154927c746ecd136d3cf0cd729f0c9e7b78e2e8a6ea18b4554151e8925335be25b9b46d53219bc4db270e54d54f98394f3e377b229d243d63198864914ae85e29e2c75502d242f2a8f89e8aa2acf1156ec35c3a7062bd68aa87dcf6c4bbd939cd)
(br 148
(k 8 16 0x31caa490bc8649291142c3d248bc735b62ae780139219141f7808d554860da29982e2705ef9b1cf4cf49d1334cd1ed8a7433556f99b45d49cfd731c139e86514be68649ddaf0ab9a67811cdd727776bcb96297cebc55c70aa0108963fbce452114f41a439abc4542f1a8dc9231ce54c866294637051750ca605ce43e2ba9262836721786575142c552c8561eb174309c5e8a2a2ecea2e31eb89c271ea114ab9abc439114bebcf45d218868a52028558a68815546e014e4227a058e50c9d6713ef13854ba8a66621e8cca31b6878e6398f9f9a3d4b13168d5210e78e68163709c8b8aa7bb3e64e98a2f59e39a6d8dccdc553dd83dda38ebc4be207aaf16f1d56d8a649cf33f746785ef98ab8e49d1af23)
(k 9 17 0x452e97605e88a92aaef19ed87277fc4d11241e7998aaf153445dd799e7cff88bbd12c4dbd1af9e6467f154822d19e77a5c9541f1b9db67b1468e28dbc5235ed4972c527888f4674d76d967a35e628f883cf471d788b9cd0788ec5e7b78a2f3d70f493a2598f510cf987a03a1926bc1168de8ba218f744d1191488693b263b44fbc0e598f98a9720f16de293d566af14cf9e8b1cc4c766de8ba55299767a53a4ecef503d4c5760f1336c5775e5d977a27cc6be68bb8ebbd90bceec760f19e37bfc49d578af2bcae7b8c5668876256038dcf518b8e763c56629cfc7341e7aad902e5331c5bb02a925fb97ae6b56e5666cebb467899abb16f9ba2d70565eb9b8bb6bc40a9882ed14ef05c6c1e633bb31c0d63e2edaa81719dd9a8ec2702e0215311d8d54c3159976bc4c7d92eebcf4a95dabc5dbd315760e933cdbc064e674293157a73522e946af39492741a3b0e54c5d66a198a08b476525bca716f9abc453af1150e45c8f59d36f1c451c98edb5e39a626889dade273b63b274aebcb11a2c50b9e624958de765bcf1d93ddd))))))))
(br 140
(br 129
(br 97
(k 8 13 0x16aa9d106cbd25bb0446e699d84a4f4e29c4ca9609ba68fbc921c49564c1410942508d3a88a982d336c5e5d2a5a34a27871a7639790f06fc13aec8635a9279af897b5646bb2129074459c1b51f88a9cf2f13d34c124a1e49484a4914e60819784a86b27a3069c6e0d544649282232b260a0bd8b538b1d768b22884ae23ce9cad5eb04bd5e20cd3aef0799bceb2d57e1ae4db8117daddedb0a886520de9dc42f410333)
(br 103
(k 9 15 0x15a7e25a8ec5237a107637191083bbde5235a914d524f30cdaec86a0b81a567ac3bc33bde1a8c57bff386a59314b2199aaeb5f61a8ec1de6e539ea1eaa54a2ee29f31a656208f4133527b3d1066371f8de8538ba23f11486684375ed485a669043504ced34d4cacdd614aef370853d4a53e654b16f6864ec20a98776e05959386e52de501bfd53cc2b097ee2dc4f7999d38886a6686f7bcad3c67cc9e653bda1b8c8a635b30d1b70b9981ac1371e42e4e0ba9dd81e6339594c609594ff6ef33043bcc1090dcd6dc35148aa0d168894e94792c86ae22a058ac9e9c6ca914a7a95afce7cc29bda1594ecc3d19024b5331936e208d6d43520a99383605868c4deec594f50b55ae268ad5527cca50c6a6f68fb55a334e5e93cd3d57b47cc9de33523f3bf3a11f9cf98bc57ad5b30cc6744338de798ce377ea1b8d6d4bb69e8e4e29286253aef0266a3604cc45c3f7638d1bb172eedcfdab7a71329cf4115ed2533364cfc92841282549b2fdc1bfd7b60a4ba2650988bac1a2f131092ff2714dc357ed1e9ba43bca91e21a8db3ca57eda71303602608997ecfc7312b4d)
(br 112
(k 7 14 0x9989e4e2591549e4d0c50c4d24cf31b0bd41cbc4bb12db89a2e4f100d7884a06b77a193edc2fc7284860e2f5a18bdf1134c71e9799ec54f9e6525d81deb286268b8f2c1c73147a3c85d0d78da83cd7ec716b3dc3cd789764d1e542876e3a9761b3254a86522690ccc5f443d678b3761ee282a791e4250b94df8b2bbc59334337)
(k 9 16 0x341248f2490716444792f714940d998061b8a4d3d962d08123c8a50704b441284cc8534132ff643c410dfd38bd0aac942938a16b273cbc490a4ec820ec5541c11e493a2220cd645de5eb33bb2d4788938a3069c6f9e865a8b22924dd8434e33d64c949c5250dc0eb172987a371e61399dd841a92d7441eac86683834e608cc29d48b382522ff05073c3d5a8b392688dc5e2491b8f3104925b4229d04cf14bc330cc26a7324788b27d57783a298a44cb4cd2ec5f159c5d11e4b3823ccc1002a6209bd08c537094265e5212086a5a25f1c906ef219b14a7073d3574550167e21b999a3a68268a1936b46e9a6d968d68fcc11d12d064151de3a826887536d44d0881286004164e0b7f6da87bc33d1dde138554c5d1997e2a6e04de4377e23f3368c82a1236821549c4113ff504e5ebb0f574cf33fa9346dfda26bf33e205eba7a430865a9a568f46701410909c1b4335290663c9b85e521b41268123b432a9084d1b09a123529086bac7cc27b331cbf44c73731a119b5a7f7077f7da9b66de298ffbc69df1d5a12d47909c2e8455218dccc3702554a53b2194e896e0974684be2d1d306d7a9e6d1bf0be506d76564555696a9a4306ca602268368616268444d210f998998862690e844326e98b36a2e954432d1346c5921bf29a975))))
(k 9 16 0x5a49179b34f4cd15176bc57ae988253d0ed540b4d6d4a11ad29cec8aac9294ab9a1e94451550aa920fb26ca94cd64af1150dd49a50f6b4c69c2d1783c436660546c2d1bec83cc663c53c7efb10b7644c1e2111d0cc5e69d087c6ccbe26b5a579675a34478962261db5dd2d5820d97995ab1164276a5b7c4b71445ab2589444cb5ad0e466abb2598f1d529ca708d885637174d6e4350dc46d4d30f88c6f8813b3439a9a0f9972a74dcd334abaa2c46caf1b979a2354dadcf066aa5aabc94b552888bcc36272f5b66e5e69b64e4c70a82abc4625aaf7669c58ea8822534cbeb4a7bdcf713045e20e4f3089895a2a1ba84669a18abcd3710f49b4a36f34b52f3d3a1b12a45a928363739a1c52a4b15cbce7b29b6228397f7a0eefcc41eed86e2b4d37b9b6c54d1649a45070aaf1166f6d4b52dc795e3aa15952b55e3a22f3178979eaed822d4af1156560f9f5e5a8b2b5d10226e26d695f6b7214ebd7a2c98d48a24d208c6c73426d68b2bd146bc512298d484106ccebc3b22838a651150dcf29b721d9145acf3af2d4b29a22ab54a63a38e528bc6d4bd5788a6352298a4b54ff1b0b36a5e5eafd79d08fc4f23ca7f8d8bc46e5e5299b5aa95e6639357a3c7440daf30f49c41268c4dec74c4d1e8a1dd9e6134bef884d20cf3284837c46c6709aa42f2cd628251310a55421149ee8972a158826b14d2a544dc5156a28d3a11ea989a6f71de158384e331b9146c3c422af12fb5d975))
(br 141
(br 129
(br 95
(k 8 14 0x16d381b5bd99fc6b479dd1e467a60a8cefdd409d38566e0dc4cb209278d94c330d8f2a913278e2d1090456408e8824016ef2798a13b206acff5fda04cac7608998bbcbf1b314ccdc1b314cf0c2529b701112fe7094f78a69cd3c51e4bbcc52ef5e21594f4ecc2d34496b49c6094836323886f641b56bc8aa88aa4f1d3194b22ce9d3952d1c50dc0918a56b3a24f11be0ac45119d4dfae96ed10d3c1b7b32deb41134eb4cc3b1b8360e888d4cc1b29bf45)
(br 107
(k 8 14 0x2fccc1284a7a13921b8677bef4188d89cbf2929ccdd4d106ef229b3064fda66618dcf43d0245676537eba53b34b77ed6696ee3fc41e2d509dfb716a4370dcf4bb6f1045affb77998a5e94e7ad7bf5d378b4e943d1a9664a4fa21749e220d928640597bc6c442b05eb9b8bde52193b0f986ffb54a6a088c511fda3ed293cc64f764198661bbf370fd6fc35279e2139754bb38218afd4d79e66e0cdfaa79948bcc1b1de2b770c9e2fe3a2057fb41e39a19c368d697bc113d7dc9512a4325b89c94d10759541b1dff1bf0ed774e0dd69998221896fc5bdf9a35b92525fb4cbf2fc2f645168a8f2419c13d45)
(br 119
(k 7 12 0x17a0badcddffb42a139bbc291537276a779a8382a270a43266168ecdc131b9a8d832290a4340b2d02454bde153b2a4d41dec864f4098eefc095dd3b14cc440b5d827193d3f79a868dda77fed5b9a34a27332551)
(br 87
(k 8 13 0x5d0ba193c15ae9fbcb53413377def0adfbc1cfdeb34d294d47e75a138caa73e848fa4d792f793464c51594e883c43700eb8d46512e293cc68ddb0f14be69e3ae1bb34aa6b7f9256b2402648a4c95f8389819c537c1512b4fc4fa2e93cd46fc5f8d54417530cd1404bf5f72fff8b778378a6e56b146bcf16f508c1cbb37bf13176c35ed384e51ad174bd49e23bb702c5c2d53bf1771496a41e2652f1698a3ae1e9347de4d7e67e2098c87a1ddb8745653665b89a53114a404070badc4cb73705ca64b7e29b44296894d44c945adb1)
(k 9 14 0x2fc762e8d53c1d1a8c62ff4574450c0d8cc24d13d969a2ba9a1f13f32ed3c48b92678aa3713dd8a55e787a219a57620aec4376ec3d70acd3350ad343732d8846170d5542e51aaf12b14f4f44371ae0d99a61134cd465194d6a4cd1ae0952557ef699fbd34ca27aa4d7469c1b29cec556f13d34c17049599856232ec132b371922266fa1b9b26607885ac99e219cf3132b4d2dc9de660dc64ed9468b076461d2af6a42ab28aafa5dee93c577a3926b7e1286afcc2b7ed2e89c64bf1aec82e252fc7606af4cc449a13c5bfb44e6b52064cc129985d19376513c5e21b8498c9f3cc6f137bb19465371a9ddfe481913134dc9e7b3838a2cc8c6f3734ccc2d0f4c5379ea16268d4635489cdc6636669879266e99537e5fa683c57e6e5ef3d1f44e66561a8f4351e959526e6f36486b6e660586c9e7896e1906f937bc2d118564e0e2a9623236775aa2588d315d8a693c75430094d6f2fdd41344c9e2a9ddfae8dec9326b4434ef30c6c7668dddfa2d4866ad0ec15ee9f53aa96fc752a8babfd534c55bfa5d11a366548aefc4513d6d8856d70f6954d97dc506c56628493cb745194eefcd102c560e1a8ac6c1e39f5b921a8cca711134c9bf9e21ef68ec856054ac1cc51137c15129)))))
(br 103
(br 101
(k 7 10 0xac2792661ae6ac4098ba9856153440b68e29b8bdd7e5f94ba2bcc5cfdfaf463f31e764232986aa52bb916a7e57cec43e2452ecd726dc4f1b735ff793c4b779d935ca33d9594ec4d71777e6a3f353c9067463529839a32bd1d5)
(k 9 17 0x3f53f32c435569f9eabc8f2dd2fec4d529e898a69b35e4a75be499abfb91ea46039af466a9aa2b5a1abf7db87e78acf2dca7ba5b83cf7734b71ec1c15299c8f5b92dca76251ab435d5298fcca67cf44c44f0b9bad735ff8bc96e5e65be687d4be6fcf5c53cfb9071cf69b5774d30e7575ec461a799462b5e60e69a945c6f1396a8355a9c86dc41bad270dfabafa26eb5cd3b7569a7ab935e3f8e689ecdd10ccbd49e39b92314e4bf3507997a9194b5e3cbf799f622ae23c9ae0ab5e7899a6f725fd893c41e22b936e2f35f966f26bd897bcf635d134c1e2cd7b2fc7a6b93aabc40b688c933044ddf78bc4d7b12c59b92d1dda3a872311394a6efbc39be62c872237de18df3a3162fbd7cdecb13d97f47aa5ef0d9aeeb5a560c8a7fdbbcc23b71397bce43b1ef0f472fcc3eab1bea1d157101de565ef0b7de18df30c35f8ccacbde169defbc7509c2ef9d18b164bef5f37b0e43d15712ff54151b8f6b45c0a9599f5a03d195a0ddfea96ea5b90543c43a0adfb8946add102abfb75697fab926a279b0ee5a259b5c4e37b10e4622ebf0e5a2c9cd53d9))
(k 8 16 0x3b21ac425589c82739552c46e9a148ec72310d4088b8d4dc469a0d8ad56dd5a26872b2518aec7541d138bde27b131530c533390556a9e13c1c3f7b64e5549a4f171bd185b5a05d5ab2b105a8acf3178dda7b8ea84d1e8c53dcac1895872314d9e21a9c58b763bb763154dd07b5e1e824abb204a6d88aab1b9196a4e45aac572a94f26948650cc7a9b62b9317b0a657b66e4e40bd89882e3959753f88f4d9fde0094cd9675bd483367b13f78f635a917ebc6c4a4bb024d4bf532fc737255d8989463d5945)))
(br 97
(br 152
(k 7 10 0x1b6621da08e25b937444dc92dc9b821189ca33b06f6e531bb151053a71f48362a22ed66d45451388e2b264d68c65de49c6d4a72690f04491c4534119cc6fc3b5104f5a1da8876110db896e639362525896424d893cdc4cf599de19ec43759bb3d)
(br 146
(k 8 18 0x255a1d08ac42527793a089df52621283cca62c8c1bf23b7528aa1de4e362dc7c89ea4ea65b9c7542cc1548e2a669919524f7606504595ed20df99a12569f6c4ed446c964208dd8a887da49710ed66d4547b10c4f76129070d6258e08264327d9d88c5311fed1f6dc430308d749deb20db893c4fe2151b1dd89a65938e0df83612d28163bb113c4db7c12dc4f52a25485a4f2ec9433a6672dc3a8627e0da9483e552289c754dd608cf899a5169848d6dcfd2d5151b3041f1a916706789b2d11e2f628964588f9104e3aa165f1609834a20ac4546c5531c78983a73be7984e11305640d4104544ec13044a409312897ed3591a6822f169a89a6b3825a978b8dd9982258a8962921784417cf39debb712ecb55de88bc4bb43c1593d)
(br 149
(k 7 13 0xfde591aa88c410df1290425228acec8cd2aa8e88fd2de25351104cf043253c42c3654bde7978fda31277909487a2519ac992928618866b208dec12918dc6616298cc6d4469e0a0a68aab708dae270954c2f3d19d6e67a614451248dcf11f8ed8fc446777e058edbcd31c4673c47e2d71b1454676dbc9b1)
(k 9 16 0xbb69d484e495eaa4a392139766267b4cb131331e8d913f4c1129e4d8a8e899e1886c3714c6d46c75c4d3a84a8227993504cc08c6d35440da6803cf2f0fd578a799f46a0391dd86acf43292ec4d209997c57652208369a2f5bb51d110c6e51374a2522a5d467bb067539fa21490ca26999e876a21deecac83659178661b4d0cc3e2cf29431649a5da8f3e9443bdc9176522681b1a998a6ed040d46e37760d8dc469aa2064a2ea0ed0f64431be780e37bb59c10cc3219a88a23ed248026f3111d10e952630e8bd47e3b7a22186c421e98945f4a41b04a5233310dd4534153786e2f2dc44cc250b46ca506c6fc6e8537e16198d84a02637331b34c67b525d11788cca91498e671bda928ce19af1304dc0e377f76288a45ea5e0f6998d8331b066373cc148f494371b7e24f12f89d852fa19cf30a4dabd7e2237e1d8bc7d1bd7b171))))
(br 103
(br 101
(k 9 17 0x3bc5de6eb31010785abba92768a44a0ef02c049db52622e188241889d48d8313de0dbe9bce9c5964d69bbcdde0b1f6ec4c18ed9046edc0ddd81dfb60b5d826377e0dd39b75b5217d477aef03befcbbe76819137b3778095de3bc19344c42954adf044eec2ef5d37adc1918e4858b20905ea46f14dcdb4ed02d7669be7c702d3ac0bb7130fa552127906c5d7b4041b05928169db461bc7bb7db2df778f601177dd816378a6e2a546626e71f69e47793b6a44c1b05929696e5fe28c57bdb094a63662aa6768fdca7766a5b8c4b5632dc4c7dac528e78b6e76825d10c6feecaf62859e9181e2d2d69cc90d838fab564e3966a728484dd77bc411b104411bdd33cca71e4b1529f10f9e0d9826a718ecf74af10f26220908ddfbacb4a931def14e621e164e73d85a170f14c82360dac86ac658a9cc74ca7044f41b037f69a952790320dc52e8f7def10952b31523c437cfdb3f7ace78ced3f6bd80e1e54b04ce0d2a5e46c4cd3375af30db3d8c60b2404c553aa44c7d53e398b46637e5656b1413a914eba5ab041bdde2fed31f6cbfa50dcb76fb51886ec5be8ed93cd9e3dd395afb5d6344bbc11d577523ed8df89e2bbb7a70b2ba63edadf14dbad3e62c4a4013714b53865dd09f4a5166dda6278dbd4d385da902705638b7b4131b93ccb7d16c96f634263b6437bb58b3efc1e35a5d86ca35e65aaf10c4dcbbb7c5c933)
(br 81
(k 9 15 0x6a33fce37ded0c8a9fce0f70ef686e33425ed7e7bf06cd12f504273d2bb30dc330586e1b8c4f6d48c9270c8ef0f43c6571a10cd52319bdf9a7677624821dde7a1e9bbce33cc411de09a118c637e3779e8dcd33134d6e83660d8b9c1b05037a62ba1d134c123153adb10243bc3313b88c66fbf5084e232081a6f3d42ef2983cc9c27339e73bc531a96a66377b37552bd0cc825a0b99c9235208de7a853ad0dcb59b3dc3729bd8d87a0d588c604bd99b3defc1b2c74c0dc3a1034ded32fd86d39ee7bad15a351be49c4411ee8ac6ccaca92f11747a337ea4f30ac66fd53de778a9413357e6a330d3249e7b2c766b38b35e6298d59cbfc706d78e98a6291bb52361994e7798ed836344a6623d2d4d48c05868c4dc38db99c6e6629877994d1b327bbc504c621896ff9c2718ded0254a27710c8586e18ee96b94c4e3606cdc31048f4cc33048c426460d84c0bb727bb0bb7778b3277ea6e95f8cd9c20bf5790491e6c30d8cf7786a330f467bac5a4e09d30d482330d2ba7)
(br 76
(k 9 17 0x1ba628769e78ed71e663afc9da233c44f1bd5a8f1156cc1f1ad5e86afa14a482bbda6ef330c5e4530904d0779fed34d5a08b5ea4195311879351041cadbc17a8cdf81a821da787f3c108cf133278a7a9181defd542d52b36422c503504352b37b70927dc2959ff30d764a6248d466234a044dc792788d546ef3b188ef0ec82025ed3c86212562a2a89e1e6ba4131bdb99aa616b34413f54ed7904959386e412b684bd600868037bcbd678cf99821a8ec675a198defd8a0deb43dfbb437b4413757b7e1047786e4109ad1904c2b0aa08266b66ea20adcb77ce2f35bef9064262229d6f3c4b7133776704188cb8a67b71ecce08fed004cf6ea5a71bb4dda267c413bd6cf5de188b9993bc22064ccf58920098df892316505918130d186590d338894231dfacc09c5c137064a720898c54c2d19482aa189046e3bc9eec016ed0040e9e5ef1082b7a0ef2ad68c80eddaaf130540a2989cb4ad2b490b57bc10be84ed129d6e392468d6808015313310c731d71e44431339398aadc1372f5852adc10a5bbe7786e2b11330142a270af34551f98a4142b5a2dc4cdb2b2d41b1)
(br 71
(k 9 17 0x5c46331497a321387afc55219948823d19a116ba23f1a127884f06cc388766e53174a6fc071380e326d9b826662abf38423dc2b04879e8a633bf0a44e5b9b8567baefa2ab4c6d955a7a2fd63de1bae95f27eb1bac0e57a23df3cc4ef3b0c8ef014372d07b8566e7acd3e20def78427a134201efc070b29816169f133b04dc8205424f451af31f47887ddbcf330f4ba938a0389c52530a5249e67d299e8c6716282a566e158dd06cec4331bbc4e6f4137698ade0f3d34524dde0927989998126ef59a0826093d19ced152664f3599387a331317426840969a9959b249078ced279d094c46373f6adccdec271b88c4ebdde272758999dd97bc520249cdc1ef090989c6e820983cc5093d0e33ccb79e27b0a5521904d0a768b71304dd9985852a9055542aae8f785b8a3c93ff3cf50fa04d094cacbd60211aa85d2b1e4b74f1e8787bc04d1553c63c8a553f9cf9827412995259fca6ed0f589d540b138ef00ce91541a7b42b16aa4b1c514bf119ded1a6562f3b7b32f78cc4127193ba7)
(k 9 16 0x236f1bbcad74291502a5615b7c91ee902a7618918fa5908504acf6854948622a761082a76149897e6a5602f142d0a959b801311b8de6a4782598f7fb441058a816209588d775c0b1748f330d669e609af1105bc9ceadd31e48216564e548563f162848dfbbabd5ab156232821196e199590854c1548cac8f2bd3f7b4f042bc52f6a4d47e2d1291a6562e92907bcac66426384cc42b188a8621f31a852337cef787cc660c8cefa8682b7e25f5d903c561583df6877af78498637193d2ec31591748d4a4fc4b769b142955d92dc5669a77ed85c6633bb420581a660df3dcac6fdb5f6158cc3b1aff7fce29dbda605989041de6e1a8dc553b9ca208d7f3cf50769bda633208a73b208dc542b212a4a6f686ecf079d39b7861aa99f30f60b3730c162c69f4cec623319ad0dca6330c48c52628a7f3837bb0dc31feff9d7d87654908a935230dd62537b406908b737172a5b26dac9197bca10d293e636cdc662f3172d38dc37073b19bf05d46618084c5328cbcedc072b3b146b72729cb55e25ae995a0856b75ed16a4e827a0089cc50f3454209af12b35b375)))))
(br 112
(br 96
(k 8 14 0x5e2bbcdda0e56a845c4f7dd62e9dde2ebb72c42e9d361d09875a3cd98397e0aa857fa65fa870c292fc56cc5cac090cc5cc5163afa66be183dc7197acba40e5eb170b1af5a3c45de13f5f4cdf673dc2114977942ad171779bcf51b17782a29370396e070cc29bf172b2fd6e5fce50b3b214d8d996e0f5bf1e2365a96ac37535cd76f1b7d900e17d7b12c4bbc0e6bb645df40385c5d3a7ae2caf8dbd696e2ddbd778d71ea5e22f7e173c4dda5ce0a9e4dc2f3c32f50f32e96ed285636ebbc61bcad4520e760c4933ac5eabf5e20f31f5788ddafabd41c252f12841cf7ebd4bf2d57897ebd46cbf2f59de2e6f12c4b23ccbfdda0a8b9b9bdc2ec5b7bb)
(k 9 16 0x1919982aa7605986629e5b86f8604908c4527a549822f317d09e876aa09432373b59bf0c4794f2ad68553b2dcbbcf6cc59598f63d86e567a552fcf076b20ecf4163138809199d86e150a4177bcbf2bf2424f564bc5d174153d5907b92924b8a6386c33b71b96e03adc6c5e108425e6aaa2de84591671cbc4a7a1dacc6e38acd7e232549bb0dc03ae9489cead1b0bc4aba62047442e92910d08518794988229de9e7a0446c2d29056227a0885e5276aa6f90140509be211802573bc1d3f6949bf5c1ee886e678f4a6fc689b8ba6529b30a4778a220a6fcd10bd985629c51beb49526c4bb0b724528d85eea6388eed8a1219066bcc0b0981e565e058ac1c19d286207091b08d6f76525f856158bdf68fd59a522786c24337c42d13c724ceec2b1e8cf64843304cbc7a1b4bc5533064f484378caa11b0931465198de4816320cc122eb702f7e50d6af5094759435ec505caca4c6c4a50b97f6e2e826125e09968d44f02cb46a069981a2b292103c45e23bb0120f2f1988c2ca119b146c0d999598d482e2f3b14c55e36109637e5ad08f4ac5f1bf568bb29d12bc6cb757da91a482bbf084210497e482e15948212f1885d08067a2d744b53f6884aefd8a188f68417ad33594d))
(br 121
(br 152
(k 8 13 0x2094bfcc15a0bf1084b541d90f44db534c4f5ba219c410a46c043d1487e997c5aa09c9e12219aec8764f3e36e5db54d13e21d9fb4427c7655453cf3365aabc468bc8827a150123653a657421d90cb7158bd344d3d2dcd43d0d5e4840131364ad1788d8b4d127790bdbc130ac84fdab527169e87a6f0ed8b6a2a83820bc2f1577796e886c3d210944e2ad085468e99bcf5043c8127ba211b786cc42f284ec86509e87a433106c62e99e9a74269dfa094d88ba27938aad35b8d836270c46a2ea080d083b15da8d3be24f3d9a11510c2b3b2959)
(br 158
(k 8 13 0xd1094306c113b550369e43064226e2f4d30c9a6888874f4370042a9e0da19a8862a8ba4d2ad48646d1e87a9a55d9a1212b47f54d2a8aa3543a90329a4310cf4ab422dc3a9a55284f6c4a4ad1e44f3e63c9786684430529a7cc4d19134bea43d2689a322a90ca6c4c47e2d106c741d1ad68fc5af7a31c03a6077ec87b4a7144f06cdcd93bb717556841d0a9a25a0487464c55f17e23f7956788369e2fdfb60de983a37bbd9c10f998afc40de993c6dcabb200954d9b729b14110c3b20887b6421d96ebe45d33cc6a091b0940f0082c849e626808ba42c6e840cd394e3b45da360db6cdccc372a81e760d4850ca4411d8d3be3425a8bf04b5d91559)
(br 149
(k 8 12 0x3b2dc0d1d8f95de6e968ef51bbd04234d0b1649a1a9046c4d2098e774e1049c4d2dd10edaf87a66d841d161e983b45320aef06ca7a60207798a82362c90484412d0b2dd8a431afa78612a98dc56844d10850909596ed31b3f982e277de3c92ed9827682de0850c234d174b3d04a91db784ab134ffa86215a0848866b42521a2b2235536ea4c3de254b79bc4dfba638bd58fb742339bdc3c71c209dd3e9998c1108a534331b83bd0cfdecd3b590756e3f1d334d8b426985466b24f17ef628563bd3c141b5)
(br 146
(k 8 14 0x1d044ed54130486416e888874f4153502609918acb45d808441266098225ea3adbbcdde1d2b1b4d0ec351f99e934ab42422842b79284cd345bd0a787e219a1136c4f4c42982b4f35d04894f4d155a1064375314d56a454b4c629a1daa942313db1291f883cc7e7a6b7b51f9856fc455008c82b9e2158983b8e5b9bbc8dec5278b174cf419b51f8b142bd333c130cddc7345bb6e148fcc6714c7fde3caa98a2de78e1954b729d3a11f7a847e2c5092d49efa63263a856a1386f4ca6c5041d908823b270837b4062ef2f1b13482278ba8203421d8776a279068454a12d4eca45560841bba15a83cc062bd33359)
(k 9 17 0x3c954dd2134c0dd162ac96e01055043254b748406e8acaf91543208745644d2cfe5fea6187e24e629f8af1d30dd8e5ed1bcf987cc6578ed98e5f15e33c47798e2b548d9b7db30f4cdb4f1174c1be26efbe7a62095e8962698ed04b21d8acc714a97e2127ef6998efc4d3dd2fd9a6c35bdf12bef99a7bba227e29a84168dd98eb1d31faed98f3c4f88bc4530ccac331bc3374096f5c31bf1e788862f1b730d545e78b767f31293e446531f2316f68677a8de6822aa18d5bc5e69f223332788f9af1db5ea1f13f7955babccc7344bc6dc5e2aa3cc17ae8dd8fc4de54e8e3cf116ede2f53327aaa43e78abc76c5bcf710c01091f11a94e98f730d760675576db4d0be7049eb8eaf0a7529eb86566c8762bc3fde58b64d129e08663bbb0cc9e3bc35507cc83b6365baba2c998ce83761b9b2bcccf878a14bf9af7986bb670a6360dcf500ca65f8e628578668aa7646729aaaf3d39e662b542ee2882793f1d903cffb8bce7a84333379f3d1bb27984d091a8bce79e893cff7857ab860a83ef074309d05bcc51049cccd1208f9af1db10c0e68af130441b527d3de2608838a5f3367058e7ef012c7156e58aa8f32d43620ee92d58262cf35de5ab1ca65f3d16f31562bc76ca92a820b7a187c46edc3e3625baa6d4a9c79e2164836a377ae9b2552dd131d6a5263a982a411f8948de99a6c506c9ead31df7ec2f27a95952761b6d8489e3b179b67056b3cc1b35c3d7)))))
(br 118
(br 95
(k 8 14 0x1531424030d93ea5e1352064f693c40e01cad0c9a6caa5a6c52f09c110cb70ae844da90916eda06d345e3777e6cd69434ffbc84b7628d943a913443d9c12b4b729cae842b6cb1704bb139863eb4e04d6862d9bfa9be202456b762d0886048f8d3d48db83fbcb42f3f7a848426d4887425de296942c515d500dded32848f25b520b69c13837a176de81d368d83a665e9549ff682b17973d397685c0e0e9b98a1b218445e660e81c6d2f15566364e121483a54874faaef19b42a736eb7f79424d134444d0717849426d076cc1dad1b21154bdc13d68daf4d956fef15b1)
(k 9 16 0x1a80d8096ac40d99eef0e86e05ac592665d82c365e129a2f589a3d62e8588eef1543da223a36684aa16ac5346a12860e934ad1903a86120e8564dc10aec444f41589c22fadd177a36a3e94fa37a52d68111e63371424c72696fb26f117ddd2b545bec836368244e574e07806ecbe25fb6ff7b5714b6843f909086237aa5087b27ef12d384e43bb00714b6a42f1b9bab30bc5b4236dfdd8222501f4212861789c373f91b03ff7827092ede8560b0d96e2e497a13bc24bc7a2ef2cc74ec3d6280b42ad2b0f0ac540e83a2b7ac3b0e8ca5da171b97848d8ca69b6f155a4f62922a8ad433d0252f14e26669a5b86c7de766c8d46daa764b7bb5d07793b43d34250e842d47881205d6eca19ba06cac3e3fbe85534e03c4f4268afea6ec1b26825b72a80a57421d8aeb6c524842ad390ca5ad1478b920cd34d543c136486174ae9c17bb024aa24954b7168421218a74908c369a154250cb6a4a110c1d3eabbc13135547a1205474ca9c60ea719f1194aa1237625269aec7a5ba194f7a0245b8b920f88796661e693c4578f4e2684dfde1e2690edc9de3355bb354c914c24b7168404a6aed8b8236e84fde7f37e218ba0d9688643421bdfdd82b09134925abd134869cdb5e8a6175196e2d48924d03c555de69a79fef156f5749a650934fa8926d1b13432a75fb17f7af4f88cd15d0b1454a4a981e86296a437010f69f794a2e6654908667b0b87a681e7a05cbf234d08aa8484d7da3b131))
(br 109
(br 146
(k 9 15 0x16a2f8ace08b34218896a42954a08c168e9b14aa68b0482148665655fea6b893a6be6f58c5a1316c44d2ae0cf32c4d1793e20f9aef4c7955094aa5f9582bd3fea1d9bbc2d7cdeb0b2be63a19959638a559e65f9b2c1793e23ac79886410e983a620aa86e10a1896a4d35d9ae60db84e3bd32adeb07ba6559e6699e429c13e23cca92a95250aaff51673c4fea3bd35f269adcf89533cd7baef15456152a594c13d056861133bd134a9290bd040b5f82b9eba6285527603b69b2292aeefbd6be42a978b4ec44f18907046526d49f109b5250b6714aa0e8421103a095cf303a2254988864208a08ef2d0944d1790c11311ec4e3779588a08827d6ef210b14221d92a57ba26995705e40ef15d08a8222f208aa4d790ec3741bf2901f420baf4cac2c87e297829a110928d3c103ccacbeea50fa1113d1ab4262906a594242f2a53c43d1882a9241d3279e285801978f4833ce778b2151a76a07892077e525885e6388e09e8d34d332bcf)
(k 9 15 0xb1089765e5db3d0c4365064220ad0d64a931332d4a9bb2d57a8602de5939fba6c934b56de78764d34cc4a929b1d70bdcfe6a4332b3245a6084e993c5b76e5a8425a61b5d52121bbf4d778d1dde132d2dc253764149785e435de12954d32aff54f31e66f11785e43a914c531e7a61210edc2f2f8a1d484e29d30a554b6ec6f7d303caa2b09cdabe47e3fd4d334556798f3083a2088a6dc210995954b6c6847d298a40ef2d18862a61e4779b9a63daf5276ed9196ea9699987b41e25a1be795a69a624b4c19d485803372bcf062162a9d9a6be657626f127dd4b4c4119aadd9782b54a6853a9bb12462b7b1250476ea93056a0f0dc6752162eb0380f3e4fda0d078becf12b00fb2760dec41f5a91e23cec8679fb66f1024675255bb43bf0f4a6189496249252ec1e0e8aec4bc3b6d8ac171bb0cb7a1076d454cf65056ce175b9ea18d3b10af04d300d096eca698ac5e76e529b660949b421283c57643bf3d10542ca3fa8f6fdb22c827043e24110c5e9362369649268af8af91b49217acff52ec3da5f3cc3e6432fc560f2f09a11e6178265497d08aa2ec968421b28cea4c46efa1492c411a104cbd04b4bf0ad34291946752621897eb5b12d7447dc9491f57ec15917e5e1b8cd3486839e24904d9649e8764133bdc5))
(k 9 16 0x5a966a71b9947929b1056f3821b8a4132315d0856371e47955284032349a70717c53462279490444a926928f204e852413412f1f4652c524652f504469c492082b49a7250545abd124836262d394e5308ca10b4920dd97938f269b05434a04e48462929d42bdac93102506c450a6928b2048f3629a26a0888090aac8b252412f3316292248594133c12934e221248c1ed08a4acc156a9c82b113c5742669a0cc1a9a26aa69c3d1bdd928290ea494209198a534068a6a456825e421e5761dab46762aa69856b72de94a4bf3330469d685e2ba70decec43709791a6191598862b7628aca4331590d0a689e109799e2784998d4a53b590746a5eac6cc6484b297e12af7876c4b12d2a562425212952010909562421289cb684b16297be8455243285227199b343fb6c4796c8bbff680c2b19db8264e5a548b479bd1554362423ca8455b115411b)))))))))))))))),
    (br 133
(br 86
(br 82
(k 9 18 0x1d1ae06550102c1d3de3f98586c05248b1567493c9d2a61c8ed1989e161b0d114f21682d24824a2486c64069c8d9392c625242541a11e572208922492c4801499515493737b454b1e24b16cdceb8ba24e08ba838a2288a022490be89233110b1011700562420d0c8290e485540d5d32a7821553322465b162a489d55248644a823a975127b424eb64495e25887ac55e2ce194faf6533057898acf5e62a271ca13d9b29222a987b5baf7b7ac0b1148202115d6778ea1a59932ea599f5140b4124562ba7a016e28a3c9c504949de0ed38a08c8e2cb6c87b3e9d75ed3e81622a1891aea1893c836a15db1497de1ef2ef1778ba533949ca639965eaaa63904949b67db2bd8e5ed209283524eb86a9cb8eaa5eb38e918b3cc9e6b3cf17793ce739662aa9ce9458022d7bd71e59c79c74f19cf74606128ba2eb29aebbc4501491247200a999d542524a08ef27e98c017ed531247789ec7318923be738013ca78cecf094f3aea6338ef9ca29c58ed0bbce4bda2494a28719e69b177af68183a5ed3c5ed671146b96aa2297506778c54935dec4aaa5259c712a57a9212a0e586b9f500a485dc74f20d1858380e1e8ef104aa22a98ed1043b4cc5d1163b44a07410f41a8a16208646c5401808013921088020d677ef889210351a799acb3058f4265dc8b92e9df270b6c9e2acef0329a8d979e6092a9ef39caa5e884221dd90b6b62450e3abcd53cebe292a1f548ce72e7643de1155086b6c52432d75467b4919114ba3ef791f7974e425673c48038ab1177640096976b5245d193d23)
(br 77
(k 9 15 0x92750e4a5491629e5ca4aeec9223d1ed243d1e4e29e38885148962a49c872450e525f7de89e33e7b758724ba4aef0729e10a288a7a0891489210d8b526f585d4f1f44a8a0d977a4befaf1789b6228e75c4f5ee39129d2a4bda8b8e2e8b53c79b35e2279978a7acd1627e3e7818721da174429e16a4818923bc031152677aef1740d12a2b182d3ef3da494c3c1c2e8f4cd8e1240cc622878384a08a8bd7d956a48927abbc109745d495de1b371629224a28bc4455de06018d8a3450f19cb91872005c4911aba99462bcaea78ba864e8051427bc9c4f4547b1e432fdea53653b237e4b94eb401249e49f6a922c8dc8066306c7b9528937ee679953962ef530655222c48f35a3d8bb3cc03532a72ee5f4eb81b19975e41b16a4e2872458b5240721231144208644e40e7f8d895b8260dca49825d1682e2b1b79124565da9b34d)
(br 97
(br 70
(k 6 10 0xcf118fbcea4d0a8fbc2a4dcf672778940e9bf0709bb6cebc43932c8938ecbef17b575919343d2a8524a2a07bef6a48924a0f8e0380c3d7de4e90ed12575a2cc5b3232684a0d1597)
(br 76
(k 6 9 0xaa012778127bc109c88322029a338e267392a4fbc9bb77a0ef638ba58a6baef63a7a2ebc5ed22ec4dc6cab4df1c5df2e460f9c44f011c434895515)
(k 9 20 0x150857689d5fc5b39bed737134bf38b384f3dce4154877d89d42524e283b4fa6271cdb518dcb365e3eb8ce4d197b6b3d7df2ba41557bb61c764214d1c6f53cadb345eb823d713efcdc710548b4d2a6f6fdbece5893a48c9a449d4dcd926b393201149462a0f8fbcc62cb84a5da2ecb8e90e2671d23d495629bdcc544eb97b4475e4eb5edbf07055768ba6e9e0e5122a24bef19d34d74b939d9c748e2894fdb1af629d62d98cb136cc3e37f62249c62495448e37fb23899c711c8f3c5c75e26f11f3094aa3d44d8b378815d94f598e317ae1c47a8e2994f59af10154f59af15da388049ca6c582bb6ce11b6c1511a78cb5e36660c59b8e207279a6ebc56b88a8aa91096b48c894dc7cf0549a3ef0ab38cf675f89d69e24d9af10733c9a2cf3c8cdc118557582ab30717a062337d77b0e35e449c47b5e21057ad78399e895f9b8e238d6a643e6af26af5046ba46fbe097668cbe2db02b79846bdc5d6f15e3978e02a8b25244168b1f2a8383e47ade65ef8e54a24df5d8c23268495d77e1f131d79521eebf2f49ced39d654af6f69a38a9e2e9c471bf631341561e78ba49bfb32f49ee55b14499bb23aaa44f91bf27bd7edaf113449230fa2a4d17591e78411c90926fcdc5e9bda68aa574499de0681a1f9d64ebc5273ded0842abd530a42a050b08677a789a15124e62cc558b1996bd26d984a91224fa83d53249496b5a2d49362abb7ae2e8472a689758f52c62c492ed993ac1f0ace769a6c079de431256647b72ebbc155783e1693c011f2aaeb0a59f5c1f37297783ebac7a84a11af7de211edcb87103118e21605772af710452389557599f7982a1cd79342523cfc733)))
(br 112
(k 8 12 0x214d2b596822e5fac12824daf1344dd91072c895ea07dd093ed96bd6fc5cbd2189e43cf0069e50af504793dbf371f78822a23269127de48a68b81541279b9b22e89a2e371f66c9778dc7adf83e1c6f8922415d071045d4f37cf024424cad40c712ea65778994107af5e201599551a942ba8610816031700e8c17df4f0541557df16782aad892f54362388641b8abc97a4b8a822c57ae8467ad5768f26e2a2e9d5f7822b1233d2a4a3890bb42522a8947aa9411f4825194c8a6e38035d1a8f2cb578bb620557af31265abf3c5eabde59a4adae2a0842a3067628967a08d5548b084131245ad504b16c9636aa9290842b229a024779960e9232ebc71b87ac712ed8aef3dd7)
(br 102
(k 9 15 0xbf03e3ad788151d7ae26812ba068a4845d1501cfda4210ae8422b39c21dd6163389add6422f15d9de05afc9e75e4aacc9d33cc9cf7e4ebcf274a18bb3bc211242e725d0b5e20a82a166e108340d1341a422d0a8eb02a723b421035767784d21055467214855742f5d7782504b88469209ce02f2ea2a3f6a6922c7255273ca138d886a371342fae5fb3bd9320d094dcce2ae3ba9089a388a802bb415068383b4fbd7e2e273df9b83e5d285462a0087696abda2a0e3557895ea99ea2f162ef1698b8f215039beb8af109623e15a133ee4a1c56717699c5982d788b9322b8e7210924d107124f22e3c89abc4dc793d884539ea10e9842491ef22c241c9ea1e6657884a56e9aef171789beb8f2ce3c854792662415b162ef31e57893accfbac493ce7e3968183adfc4d7db629fc5b65ed2eecbef37bb7cc358ebafe8439bd1c5223ad08a94205a77ec9736a2e76c06bc62df89215079ae8b421759ce68b15673d4a159e9815990a574152e8e1376924f648a9952bb3d47100c72925dd3d75de6f14f36b89d6bdcdca06aefd7dee0a9137b58a27679d08debaf664f90eb7f3df78982b39ea4eb6f8aa62aeebe9af10033acba43de1ed340471b524af127982d36bbebc5c754e97b8921c9777488f5c10aedf87b24a6854479e6e4892b9ec5286c4fd63dec5054cf9e5a2e8495e22e0ab43b2b162b39139e723c95f320f5ad75c71b344d10ae79bdebc5d6bdbf374b71986c59ea6e9d31433ac460e43452167ed57cef0faeb3155e2e8345da33daeb3769ee7a8e3a6bbf5c0b1bce858b3d4a105e987103135be36ba4dda1081aedc733)
(k 8 15 0x492683ed3916855778ba664b878ce2e9b8f55d61c806971d26b886660f5d7bc41a99eb1492d01e66cba48a6a34d3912497d95ddb084721c878923626554cf1c791549a73660ac6563ac524d919ec554032c52e365de9a72092ba44d33e7818fbc7221dd605d3417555de3c9bac2e9a1aaa8d80e674b8796c58ba7d37cd7374b81e491d3bc47918a925a3e998a64136562927267aeed8922e82223375de330e52e1ebac4d1e8ba72331243c491bc72c52e58e3b36cc1b81ce46a4319c4a12a98dc1f1b894a4191b4d00ea15d06535041b31c4d391f4b73c1b26977641bb149a937586c49388f60b119b2370559d8e0607d9cbd62e369a41391b2171f49b629d0df3c6526eeb031b292bbc230f2d8b09))))))
(br 76
(br 149
(k 8 13 0x3c8f21ba4956c449893a8a263a289312752556227163aec731efd141c389253c58a4ca887161c6c5128a2bb2208543322ed9b6209171c9cb3431e482ea38b1f143ca09145113a4c4de882174a4492d16f8e6620ac4dd3c49156c5124f42388425fca8a466372dd7e4a9f331f657a8b12117b6272d31d2213de92e2a93eca28ccd9509bd886e3506515d4cf373db8bbc2137638e36e8a22ba8bd56e5a86461f16c883bbcb13de091ae6ef61bac54411d896241c52d1e41909505ecea1b89279155ba94b4b7334f3f6a24b13f896a496ab3419509e6faf5f8eef1275d8a1b9192216b3de6cc741f15a9284a3205402520ef1991454d)
(br 79
(k 9 17 0xb95092a25713c9b448895c514b9339427c4c3d7550942550a7a9865b950a48da5ed02d7f3b6bc350709e72059b4cc5b424a82d422edf91a189e531b49ec745936c7b335c6bb20e389f5375e598dc8c598396e46879e127044ada926e41c825268449305140ca7874e467521c825b34d833728b225487414ce4043225450e43b2a229ae724aa4801450ec8df88b365f100a729edde09a1d907372198e52a7d0e4537eb3a90e4395fa6d14331d91cf4d1428220a688ca10dc8c414d0d49a7dc7936ff313447b3b64a9b4414a9b6f68a22d1ad989a95368ceeb104412aa7fed0037e410055e431187583e778952a059f78dc4db9134be237a1bf26654008bd9a79b423038dcbdab34f2f43474e40fa797a8235228114a876f44faf1045b437acc70707c562780a686e4606ea1193d661ba5f758464dcf1049236998924d31dd40ffa8924d09a3a060750492375113c6eea3ef2cc1c9a2301c464dbd208c9abbcb36f721af108c9b9e068a6099ed83a20bd89aa13308c2313c1ef480e230345be2388fc5b20e209253441af1246e4636d0ae846268f7c597b53bcc1bf00e3707ceddb1fcefe2d8e1f126d9a28e24d0bc675bf1254e3ae24536cc25a14f0f79e47420caa6d66da736208d7d441752a75c33269d574db85241345536e248e75d7799eaf0e4078e1c4e75c1c5ed3917014dc4d2489225ddf2a19904244906a547900d26f44126d48e93b4412d1987160d7af44672da278e20381df100d8fb63058f5e4d01d9e3ad865e879c8fbc4612927f988225377968920d12878f30644a49369bc6a75edc638f31f1a54589)
(br 135
(k 9 15 0x3535cd19b335a7673d4339c8a24520ced105f7ff331d7e5fa78ce4e3e8d6f41c09149fa53c63a09bc53c9e8451052866a461a9420b9ca78a86a2cce4329e1594d823a198e424d98e9671659a6c7e3728b7c53426af53659d0ef8c15ed989f436e2f59a4db3d71740a9ca781539198e85dd145bf9d0e4861ce08724dc73778729e27135166c60af4e486e21a9166a8553ca611a29c8721aa2a689eb76f14ba1dc8721ef07ce534861ad485e27da3aed8e22a7233998ba6e9e22c9ea939198e96e134d4ba71db1745516ff64451662b6c8389e7d1517e92467203acc5de46863d86a5f9c9ef6ef082f6599c8cd3c010dc4af614b38d514bf278bb669b1d4dcf13c328a8ca46bd1829e3d9f88e91536cc6cef9a6675e22f1d7178e7dc9660aebbe9b6249443de72098b0cc52394f04aba03a48e82a1cae886a64945bfb1)
(br 121
(k 9 15 0x6e332e4d4aa128d54c039a88d0c671aa68722694c82123ceef95172a99da54e393366608d5124103441c139be25f81872089459cc71198bb33235db0a41f1b84a779044125b7451542095e08152bb70b92541114a54cc114982826ada218f2950e6a4db3b41aa1932662bc73052a29d4882da06a2ed85241dde298d41a2095896cc74b72dd04af2271c4a2d071340a1d3730439af043bf395de2e4e4549caefd7094b3005779cdba983efa1286e4e59c50874e43257a8506645ba0802a131cc766af107bd8f212d0b38a6c733e080150af12ef07cc89a7de54a7684c726d9db9c98279209681526db883326e2e9e33846bd50aa972b3366f52aa65e9137295598fbe853c072bd7a3e5c9bf7a4a0c9545cbef257b2bc2a2acef2f4945c69d096ebdf7aaf2b2d58f328230504a26e298a4b9d92f9963320d10706bc67bd11a286d411e44aa2453527)
(br 170
(k 9 13 0x19a1095c46cd49c73ca10a6e24b8a0cd548a0e53dc42b22a9c4942a91c4ba9e54a9914a1559d1f44555064522a97e9e72ba12955ecbd09d3c8ae228966722aa2a9d8819a9075444f892a49f429a4a8bf39a9052bf4f01dbbd14a1345146e4f6238a545bdf98e2ad4d088a8bb93913d8e22a2ee52a1cd0a6ec8db49124944f2e9c9429b8a2889c521b2a3164fbf62839bd719d1524e54a553c5d0a86e151de0b8b1729bb79ece166a9b15d094aa2849d75044d2980e3e2306492208a6253a4e2c5c49514710c97ab5629b655b14912534b428575040d279169a334f8967a762926e268a92938a7b778ba71db331424d4f1b29e412c542ab324aaccbf27acec427a697fb35215766e44d4aaa685740a9493a1517029a786278557a820f83515c40b25567627ed550749df3b4374c9c62c956293eca5c4fc349001a92f9ce8e36a9e27a4a99caef)
(k 9 16 0x13a7928872b72b0d94a9cd892a26a08a6a4b113c7cf15b2f23eacd8aa2ba0dd34aa0b89c4d3712a098ab10ea89828af66084b6226a087d39893c80ed957949454cb36388a391510d125ab14f9918aa89d91f6bc28aad0cc86e512e48ba93900514d1095a2e23ef5480471bd57dc812e3a7aa42ed484a5dc727a10dc3efb93896e15a14f2f68e8e28b7e0742545b93465416916f683e9522888d6fc490cd0a6972a11c66ca938dfa1ec85315508af508553c49451e6f4e43ca7a54af45431e572a128a6e293627e28516fc58729e4f31b93d095268aa53c4506e6aa3177f3a0f7508951ee9b9ea22d527254a483e4f01c2a4e8bbdc8622b6e5c2f1952548bb75e25444d160bf13440baf4e46e4f43be11654139cd08cb8b8e1b2731654edb1c7e23f15e29e22d77cff02d0efec44a8a83e24ec7af2557258ced63b6d3427dca541c938ef2a42c9553dee4aaa4d12558a9bb73cc7d1549b2a3dc1505ea9a151de0b8b27b873b2152f6a6a78c1d9dbbfcf67))))))
(br 166
(br 164
(k 9 17 0x3fba744c9c8c912249f15d6dde092fa893e2fdefe23d43e27548ef1037750e4f8818ce33b66c8fa7c43e2dd1f59c7a843213aa4489d7de229905fdcd7030f88ced8e855239c851d73a8ea4312085227229badc9397e3351904915a913b2df5d65190f7787d393a8cec14ebef1d48c67488393882519077b93a3701224b5ba1f5431ea5f3209fdd74bf2ecf70faafc7a89b47bc452bf16e9ae915d644eef0fabf7b747a8ba7548b5f7887e27258c4ae49ea421df8ccd7a32b5048954a4575913bbcbf0e48251ced3f62d6e90c7a9462268c82519eb3f668ab7745a48cd9393dcbe4a5489fb16a6c49431f8ebef13e237aaf904a0fae488e3ae3e58a38ea4d370dc679ca2e708ced01a899da1f344d7ce9331221cb38e3ae3e1f11f4e272250344a1283ba9396aa3479de488d49213ef7132357535c6e724d9da24894b4376b96aab627f1dd230259ca0e230fa983524ad6778710f0e41d9ca90f99d5f6e126769ba1eda28492b2448c861288c490721806751753b48c754e83ceb10487b9c433a97aef537224ea3aee7274ebbd49cb13a8e28626ceb03c0e1f1ca8e489d4493e210d757c44ebe5be2eef55e2113b3bc4de752137f8ed912dd3e3aec63ab5c8668ce87a8751d35f6c4a2690d747e63e63f322df30f541b517c841a9076775c7a2d5ba3a2ee88f27cc9e68323fc4269281ee726e491e5a25db51e4bb3a269d44543913e21d4b1912c6749c5f26e3aa451f7ecc29c48a415e09c972822f113966ea424eac4a3470477e865993b67baf7b7887252832244b44f893bd4644b170486449f108d6e47af3d2f9972892aff10cf647f389489f1d76d)
(br 150
(k 8 15 0x272251c3958892c1897e25888afa36b66277424aa51d6e4a8fc6a57aa79dc84e5b91f6cdb363688eb70947995319b57aa79dc9b66d31e79cd932b9dd1838e6dc5751f4fc4a9dd6292a7d26499953eee9838a3dcc1162fc4866cf88db4537ae3962d511dbd5f8ca98e5bed8f888e7ccc79e736218babbc5d633c700d120ef1f12f88f7a32f59593adc7147c5072893a93adc6d31a3dc9e8493e6549632bba6da54334aaf50e49b3cee41d1f1c5671778ccb120912415ee5a956fa912397e64e2640d46674f0ce66299f49c10c4a7d486c93b14fa8a5f11f49e5429c4a79f117791c9da3e11a8cb15ca99396e66da3ab1823628ace62c4d3f126654e254be87c5fc4daa989dbd7)
(br 101
(br 178
(k 7 12 0x3a96b2248846a63f16aae59c67352452460a462c91a94a982374f7fe0e8a4ce02d3d668e3f12322c6a3e5fa54ad7e9c97cc425caa54cb92fea59ca93515242923f16286701bfc1be2609e4bf00d143a1ba7c884a3e222c89083a4527b1d9c1f244dc7f1b327aefd75d17e51672a4f88a27a91a5)
(br 192
(k 7 13 0x6aad22cac86095148c1c9447c8b2b21b38c50b10c8c5df7e60aa47b8f6adb32b566bdc953051552bd4b909514bfa9673707b124e98d66a25face446751d4a3966213157eb34f0f89a35a2edcb14d17f321df9a2a9b345b7254c13cd6b1491b3c7)
(k 9 15 0x8a2d1a8ac86229196aa922cf41aa787352ea59916b40ca29529e1d91373047e2423ca24f4493c983135a608d5d4d11f8d6c8e38f6492b44f91248e52a4324948ceb08577a393a29ad489d14f0f8ad52352289f8aa5128b6e5cb14911593db77e5fae4b9c59e6228f76709e7220a2952a2119996a8b0a2cf525cafc51ad913f60f9e4cea34e97c5fbed4b93ccf1224b9a948a77f880952b5247f8d8892952d6c495792a624b75c7545ab445911e48668b06b4333d01c57238e1d6a55a60c8a398e2447d16dcd14a89e95db2e62d9c5ea3ee5b99d462cff7daa76f99668b19c7c8cfb7fc47f3b554a453a8b9e3afbdc1ca8cc75aa4d88923d2aa76248b05ba32a69ad4ad33e3a7bc867b5b935c3914a7966512fce62cb56bb18321a99ca4b5390dda7728b227cc392a5d4b122d689e19dfc88f4d14a8371cdfc597ea911679edb39bc536346fea41ee4f28d3c778936a944eda2db922952fea439549bdd3cd7b953b648ab778a29224963471bdeb4c19b2b47c6271c4f54e8e9fc65433ced2fcf8a29225aca95a913e208efd72add14f2b5723ccaef111cadb5631a2955cdf30f3a2955cbf18bd7d9)))
(br 178
(k 9 17 0x411d512a2209258c211286a67fda1081a2856238a60bae13deca64a95ba952c11b62cde2cd549521f8bd731d66ea3daa5827c484df2712f513cb31f7b22cae441eabf27a2d9ce445389249e6609c48522063f1448711f13944909bd4b344eb962c13e20a5ab4d82eaa6298493921488a6ea560eb2a0bdee4aa2f5cc59e6ce4e1a8441f3d88657225f9f4c1c53e20adba7238d8a775c3921b3ae912609f110d3cd9d234a4aa249b196257e8d1b90dc577e68caa6ce45c9ca7574d144d292a8926d12bf4bf2186f137c4c10f88fc5f68acdb7e7f395195a2956f136dca6ce4d14a86e43bf5d0f8a6e941f64389290d3a8931912ea38a24b4713aa751218c3bf7cc1449d54c56675fa4e3c98291754e9fcc7b137c4b30fa6f162087c8f2a0840c56da1c40cce2ef1ba9a79c8561f31494072ef4331471bf4dceae9121f1489c8b69454d5609ec5eb326089272124e6c44f5fa187d39449f1210e4b121dc8ba7bbf91094b30a52a6e4737c9ce53a4ed4331c7c624f43162d667259ce96b13ae14884bf51265122a079c99a95277523)
(br 171
(k 9 14 0x8a650cee2792b524947938a6e746d11cda3f1fe6dea7a144f4f89bbcfc4c147ad18c9e2791c7c9bc5526db7274f24faf126ef31cb9d73d0cc511293a28bf4f35224a28eea0775c33238dad19e6de2549b75ee4372388e8a15b6df84e371f11c75e54b7239238f36724f3448a6be48948889adde24ed2293efc359b370dc5643c72a4b1029f114532d560ba96b5a5f9c644033daef4722da29513c0b1eadbbf34582bf9e6ce0e92568cad672e512ad53007125f9a97e723e2e52a724aa49589eb94a8513e312ad371a20b4ef4f6f131a3eb83972952fd2a4a1f19d31cad99176450c714588f3658ca86dd7b939172c1354c8a5224a9cba92a5518d24711b44a42d7458915244861ceb87a752c6d43d9f1c79508b225b86f3cc7e3bc5d4275b9e872b729ebdc860a8ba90eb4c76084e253d2a4b768da8eaadc12b71c7b98e479e62a52b6ab9d789177ab46da2912434fb700c01a2ced0862c4e81a78a22133319b8a21d485147b2947bf23)
(k 8 15 0xb52cd2af2b92cd73224aa2caa459552a73622b4cef24cab56e67912d58f6286489a691b90f6c5d4b1388fcd637e38cdce8820dd058c58aaad514216ab6c487c4aa37aae4f4b5d7167627c41ee88a25db3278dfc89c8db493684256954f71cfe6552b4f8da95a3e3a7125889e3e322d37535cd7b3146fd133a2de7696ebbd0c096b514921295486495de7b0798c4c972a2ea60ae4a25ca49c83dd8a1eb06fe24866e2b57a9bd4be422dcacf7d46729d2a4c5a327c49393a253367690c9d0cd9af62b6f83dd7ebd472982568a5d44a22a44da953924676758bac86249baef471823d89344e4878e17744b968af50f76f10f8df8de3721f1bfa92fcba3a8ed9966c727344ad5cef10a2eb6644dfa7db8f523))))))
(br 96
(br 88
(k 7 12 0xc71138e62dbb6922489d6fea466cbafd8e44dba28da9518cdb7e3aac4631beeb0e4babdc911c87e3842a927dbd0912ad5897ec72c5b4b145cb19c5d22cb92ac51b6271cde36e48dfec9bacda4f0838f2b422a3e954a16cef95291bf1e4675fd88431222ec8e38b8e38b16def4319597479350a44ffda429a25cfb3205e65d4995b9e852ce1ca655213f0532b78921af)
(br 70
(k 8 14 0x9b22134946b5a159097e4b872e39e899190f59f4aa0e88d3403a99f4d95bcc9a90ba84a0d447a2118086b4236b1c1d4fc17504402cb1c4db7aa105c8cf45fd0a54da0aaf474991e474798b36ec8fa6d891b4fa53b1210746d45ec97f3ab19131450cf34da7812a1a967390f2b707465d44acc97ae27a125138ebf2c65d6f5a3c806b7993a8db124cd89092a71672d13249389768462d0841cbb6fd788e227b658a317676d78b3812c5124476233928e32a62b67365c994f92b49bbe119357a8e2488976c3d9de1adfe593cc92230243d9de4c85e58f3314b1bd0a9359f1cbda108423516cedbd02522252322454254db745)
(br 58
(k 8 17 0x1c80e8a108ba2d4d0441622cef4583845cb5987e7684217176551612a28a8253f9a5485148e5c754aa2cba449d4840b1b968379db9636a2c6d89226749531ec8039ce9da9deea2a0855a3d8914dd53a4f3d9bd084ea454d13b56610cb8dd143e2756d02e9d3d5682e431647be5480e4903492da950862c7133a79c8492690b19524d0f674c166e28255e26700a426fb2ba1088c4ed059c49252191282a0726909166ed0ef21235e20841c16ce56884dd1409eeb8242711352447ad02d9cb6fc993a8522796b38ce7119e76846ba7a0493c9da8b07074a6c7c751700c72a50b2769190d78a65d108a65a108b4292e8ab693c40bbf1d6cd3c5f8247c21bd276d798a2a0fa68e24936449095ed246fe7697b42c2138cef2345b7)
(br 52
(k 9 17 0x17688cbf4708cdcce4b91c0388cd4c72b01d4dd4976cac4d911dfc880eceb8c975788a5499f1f2c472c71ecc4f0928f5e0f311e3ef105ddf638e937c473bc9163ed98e97cb1978f66278bb2eafde2bdd748ba99039bf1242ab5fe61e6fcf8d88689f1bfd92fc3c9c9f129479c4908411c9bf324263958f29908a0f966a0737e0ea6ea18c632b0e4123e2e85aed1765c631ca39e8a1750f9d8b64457f3174a639b11767453d9bf1d562d997911d42d3653a3b520545a0e374505a0e0b4f675e20f474374b974642307464c77bc051e98ec6120e8ac37630d482ea2a12a6a2a4b99c671f6441cb303cef058e80e6715996163248919c89722eff64bf65d898e36df97f62389b624e4370dd2f2a6d1fb46f8e26cbabc75d4846c8f32ccacad1ee599ccb97043bc5975e1095a8e67084defcb775839cb0e4d9cb2b57acf915b97bd45ee1b835144d5ea5f93eef11e614e7cb7a92a3ce5cb11b9124d5ea1ee5ef856228f31b322ad197b21c9f6c512420e1e6b4199132c7d8921370847a249ca3df9b631578ef70394507158dc177e2f6fcb1a9cb67de614842ba0add4ce72373ba9697e4d1124238b157e721596de8157508773d98e8750a9c8eabf210847a5ada298b9d745a3914efd3c5ce65cef0580a4608d75a793bd7e0b5da5ed058527123dde5688465aed1ca2eacf738f8ba210e49123bf3745b7)
(br 112
(k 7 12 0x1d5788421a8ba695b7a6f12f11d4422e59958a8ea2f723e5892add905c4710a4a6847adbddf2cc252ccea3f45dbe6eb2b375b672c084545c3d15a0e568be5958e509e2ed1beeb031d4ad9ca8b17a978cef171433ccdd607cb2c6ccaf7ae395a225789095a1bd0de892c70ba68ad172b51cad109b8adf83575052062b3d2f58ac0bc74b89a8e0721af)
(k 8 13 0x214886edde6d2795e3b622799c7b8a05efc10df9ba5cce2457f3cc250b65e3ec89e679d2842a3c8e23cc6d3e25493e241d1b456c4840edeb1f454f41a83856440e9e53d9ce4338ea84dd6b7af197bcc1c0d129332a1f644023a6d1516e0d4f0d40eda5b9340726ed81a7dbd1d0837ac0e4d0921750d40a10c58826eb216d1338e108557ac0eda108f62c21a9091368bdb5b892412c46775eef1d40e23908e95a21339336e9e5a24884108b6f5d798e4f0862c5e33bc1c2101e246763c89bbd136e2a1096f522f10971cbfb7914d45))))))
(br 66
(br 196
(br 170
(k 8 14 0x1152482471e4dc412f4dc715699d148e4a2ef238fa710a44f3a4557e219214899ce4a11155a472514c8a32ca9a2c7a11744591064ca437273b26f32088b7c4530dc56bc44f7b2ef3912b7c4c74a93f7983ebbc0c472983e822a5089e557b152a7aa299448396675693ba8da1b81449ad33929163c8288ace723cbae289ebd22ca68247142a629e5873aa22955eecca165b89164fc59d18fbccbc421dd65993c7592a455d25c92366de21191f1c0f90a7818794a874ac914e9b91cad1f27ced1666e475de2487c492b634d)
(k 7 11 0xe911574857bacc5de6458eaba49ddd606269d5a6c64ed3189a411f5de1093b45cb36595962751f0fa3a450d939dd64acef273641df62c58b284279e69ecebc4a11755b8a109964a1f1489cd88be2d99103cf6562421b926b5342b2084a5547255429e2293c2b51ef51077393bae3962c517489e353daf113ba8da249289e458f31f13f9d89c882477507c569a426597ac32767af))
(br 216
(br 131
(k 8 13 0x632b0dc254f1f793872412bc707c519c9049ebca3bf0c65610556641c93a9852319b89e531f02c08a489f4671031554c9d77eb856535f845c7579f107c0d1154c9f5c14473c942d94d97a88a37cb3e2278f32548a6d05d3efc471147c08a29049ebc471c88eea1e72e0f93c1f5e207c6e8a1d0a6bc53c0c99519c58c4f1baef0a6cb451b9bdd04a3389c93eb9097a4aaf4bd4f32d7a8bae1f1bf124634705a8e9e24b04dc4d0fc7ad)
(k 9 16 0xb514892670fa28a28e1248522821b485226e2494c6e318b5041f1b946674893a28c6051459cd950d6e292806535187c4dc8e1f0dc15579f10509f5e2f10af1c798561f0740ccb27d731d420fa86bcf8908bd452794316ce5cb74c7cb9105d8e2f160a5c2b1e660a855ec73e24268a844faf4b85653bf670dc5622a2d9c0ea7916ce0627aef13ca6cb4a98ecba1174e2cbb927d7344d528dca6c8ba10bc53dc64764791964e14d3c4e0bae5e93cb58b67c5390724887a788a0740ca51c1cc5982c65648978afc9197578f95a913705a4eb0f4f0b403294705b16633778e9596a608f8dfa5d5e3e45914adc137b109da0331a78b94228d14e4512500ca49da03354712a72632b08a4ed47bf1144545ced2ef31eb9232eaf1f2455a5ed792fc8b826fb2459155e35577eb8a20a639e451d7adc54d07c1d2b29953bac455d20ea541db3034ad29ef34f03196ad4714c7d779b2ad633547e37a4f7229572cc565ec939963698cacbd1f9727c87a857b64f18a8a4e1caf8a456a3ee6b641f5de20856be4cd096c9398f5c55975e2209526d2a8951c9da512298cdc5681a7782d3c552853c8260b65149f1c0780d3c91128d48236a7794a380d9da4f3708b22209b7047efc16a78bbd1c17115749779327b5e23e299728a2640d04bde293527af75))
(br 206
(k 9 18 0x17ba283a552951d4737a4e314e4169e1ca7992aa64f34a95ed8b1a1287162c391d472560af7983bd788f8428b30d662aeeb750305ef5b3c58624e9978b1872630468a3ebbe5c490a1390b4f0e4751d4a9b49d8b2b077a2c208ef05af127b95a3bc390bde63e4593c477a384f995599529f3dc951c4469fa665d193b1633884568bdd611e7c89ea62289f273b245a6a24857881966532551c1cc5accacde646f6209964917ba2d34ac6f3451f1448a466f345a3b185d291c9045a17b955668a2a969189e51af761a3aef14c9e249368a76a913914cb54107d14941ef44fe372a1659cec8352514c0a6db39ce28ca71314d42b4122ce84f62a989ebd3514d04532f13d84b968aea148bbce4a94e9ed968a69aa506249f5c75072464ed1ec84af7584f9e60f5c30e4823e6b98c8d778f60ace4142299673622290465a2ebc49093cdb6ce27842254532d0495129aba93d782bde62a938d939268d3de60593c49089ab19112449b112a2b13a497a820948c4e8b1200c8c032b13c3d36b41c904ac03cd48e060b4f13940c412b2775c7)
(br 82
(k 8 13 0xaa32ea5227266af5424a28c94534aa84fe37273b201494b5298e2190539c50956aa92a7647b2f64499d99e265b6552be546ea4a996bd5f222ec8499ef526888b9624ecd1c485d41228e2a1052d56722759d0444a9d27998abd9b3172ce4a9491d53a6ace0852215e29c87c52202c852272658ac96c42b08a7c48415eb983975b121c904cb55264c1cb2568d15d71c39275120b45209629d116723d82d146bae0a5ca6c1cebd887cc5eeba2904cb39892114c9514a09820c8972d142527914d5d45eacb67af)
(k 9 16 0x338399de3a85a78a30e4eabe75c39288ef15a2ea328d5a5d248af1d74b859b82a4ea88c55face2d2a6d39274725a299552a288e9b5d4ac75197aebf05a77eeb0577e56ebef327281716bc51c392b4ac5eaad3395a4dd71365f798ce390add40b915e22088b3bc16ba47c118af5c475983e2478e59a7b89a9d8bd7de61343f164f59af135cd926b1c4a9b89a57afbcc33a38166e2fdd47c56bc676892269a9ae6e3a8dc3e8aba40b0b84246249585623352cd1628e39beeb7b3153e4a9db2462c279cb38722917ca7ba293b5f4d94f79e66ce1a393ccbdb3972a56654a78ebb697378b6c6691a7d189a9d8bd72644d230f89175a911055aea6e4f34595e38ea21084d44d2d1329e2e11517ae2788a4f75c7370d729451d4d4913aa08f8824d3695ae922c9e1c916c4d9278742524d8a68da1d6386e9f1228a847e3626898fb29a116fe76440ea281d39168b93b51c9e656cebc4129c87246134751656168da109eb99056ea1a7d470841ae3a78014f95369bc62cdf75819b2752f70c3e6bddb06e42913aaf10cb2156c49124a1695a565691a6882eb8e10d786e911c55a4a364971455248477a445051248261b2f79996715e243121248c41599587d342d1b90455ad75d76300c67128e44f0310471390b1b48b251df7e1c546721267780ca4150196eb8427561a2ebc9da6313ad4c16298baa31df3b49d8b17cd989d712c7ae6e248b437154e43d61489567621e68a1296eb8724e735d22baf6c5d8b126cefc1489516bc8c232249bae52d782271250749a5a279543ef6710a69c9ae4f08676a08faef)))))
(br 56
(br 206
(k 9 14 0x5e83a7241094b4269687bc8419391284d1c9080a752d12858adc70949a9d255d77c25670f4711447509e88a5a22a088245c5114823c97482222290496c44531ce8411d244cf161eaf5b41533a29c8ba1d19d6e8a1c91c39de65e2b703025911ca2aef1758c48a287a68f8da3d34536ce91254c7a102ee75c454899c415087a4722bef0b45d671525124d72999ef47d4ad7867d1154f684e6c4174549457eb99ce7144514c7a20aad08fbc53551047c3260914f6f45322942aa209e86447255047ebc5514c531da1f411575123665eadd5e7a3ef1a8f48ace5e9b4cdb3d79d271745a1eba9bac676cb162cda7235ce45a950ea68511d0e62e744d4e82e1d1d631e2f75bd8ea3a843521213544745d65da678b36818512507bb272c5144a6ea3894e74051247de7362c514d5eebbd428af4e47de7ace4e564b8727acd17de26ac4740e849fe673624d2103a9a5cd8a7644b1114b94a9ebd11a3629d7de144e4b94aa6a74775c45114094a9ebd11448afbc252dd4474caea2485a4511c8b624a75ad23)
(br 196
(k 9 18 0xf4a2629c92a8b2d1aeaa6ba08b4753d0d49219dd21071dbe1cb38723d5d73b475449160c8d4491145d97de38ab4dd2f6532eb5b8fa51a2e383e2bc4536e912676eb8ea9d1247b3b778ef87d629cb3de87d45a48faaa61a2d04890f78f4333b425dd20ca75f7a2d789261a2d046a3887a20cef894ea28a9382e6eb1d1377787de12268e9b463a6eef030db6e4cb79e398e5ee172ed5e263b73d982ebd43d168725117134ebbbf5e768af0acf3044c75e9cb38a68b105b2fbcdd275bd0a8eb5fae4e561c92445108a667224849c5de894ebef1442093baa749b62acc5333eb9ccedbd0745a458b8678b19c4a8a06048745a255de9a6e4a8924231928fa6d376a9514b49da12b68b85a26c59b4ac448433b4457df7a28d1534dc5ea175c49d71d6e449d6bc495de48a7475448e71c8b5bd7eb93a3872471626ddf19d789166d31ebd09ae19c0f798bd68b6e37884abbedcce2c5788833b467dd3ae4e0e867459da6fb5cce4e5de737a2e9468e5ea088225451535c2e1d2dd145b978a28185a2ea2aef0d58d34a162942b9de2335166c451043abbc712731ebd78f8275e21f126af52e77882e22938bc5bc51ebc268e8a3030267695ab35de8a1b9149edc512688a4d21224b16c9f13677a9ea441b915347b25adc7162754ebef11c8a4d17572953d622945f7e88ba71288f69a3a6f97b8938e631249e24456992a454d0b48a4a75add723)
(br 78
(k 8 15 0x1551629b69629d1d6fcc54eeb8eb2e5fadc451cebec92a5d09515788a882105d444512ace8a24a2292e83120e954b733a29cde87a254a93ad763177b68eab32f130cabae36db93d080459c671739004845b161d084ba8a0a2bc45d7af162399c25b74519c740c350bb18398b094bda728abbc44a287a68befbe31af57897e4ddb2640a7c42f15eaea228bc6c4b72f17518d3484b711c82459da276a2aef0d49ac62ea8d6e5327d7af)
(k 9 16 0x21268491e8e9c93b5524bca84b165a275a778a84a9a4587bef5a76916fbc35150b4729a01d78b82a208e4845de63251d5b9cbbc5dfae5a168e19d8ab13907a22154a875346d7519c123a8ece92a1d36865489ae9d3d398b17274214ddde3aa751c6ef9505c28b3af11371e2c3af6154549da3ef971449a26bae389b6e0f79cb3eeb1b51c9d3a85a9bbbc0cac0936842893152a733b4bbc10c4b5d8ec645a54da44b188a4ed2ef39146745124c4befd91145ed17059c8a204924da723aa2818491d105157795ac12c68d8ef445158722e1c8e82e8c8327be2dbbc2d17464ad25090ce5d1912a281801a28c8945d1d5de9a6e4aa24952c6e4493cc4eb9b2950f4ea3aac67c855d9628922a9cd8b3e38ce60baa24c39ddf19c8b7de4e99cc37debc463b14e53a6cba98e9d899da4599c4482aaee9d70fa98b7bcc7d9b7a12241eb3e4ce3153acebc4894e87a75b3df3653a62aef33db8cebd644b14c54aec956769aa371f8b3af112449b71459f74ebde8213de108081d5d67a4e8e43922aeb190bbf5c639cb384a3575dd20881139491d40a44909284249192245a7b7ac454e88a47250f5129244a7465f7d79222b0058a4a076a0ba8a14122ce88245891527))))
(br 46
(br 196
(k 9 15 0x1046fa63698f3552910f991caa49245071cd960cb8a35e1e916a21396af112596a10a88cc3972b44119d0b2f1c035e2af0a3423c90454ad2891e2928aa2ea78a7161e70c791ee3af6548b2f517a2e21b94c3735d2f1642299e87d646e491298de6ccb279672e36aa47b65d99964e1ba7eb986cbaf1332aa15989e23d11f72f1ec4511167cda2533d0e20a1f3299eeb89de4e29c5b3e29c8825110644d159a84f467488c3d10577acbb301ac327a11b7175ce45514caa0a1cc88378b3d110bbc9fae13b397b22689e92ce88e4f08c9c4763104a21c8a66fae0a1448c4a118aa5b2a608cc95396d0fa72511d196be21a7d1b98f864e7a319448230f1c9c0aa4def14c96b449208461d0949d52a24a93c49232d124491d369c90c48391691c5c29ced4a8f610968e98ec6562a67682bbbc115de27a2c0c8b0e959b8d98b0af44a9289b8b12ec5872d937c71663a4fb703b175e4663b779f44f569b889c7c3334d)
(k 9 18 0x390681932ce14d9d788a22cc74e4822bc82da1eca84a9d8b2d170ce755b8326d17030843d253f68349db167231874b42d1c29ba87a5a819ec2a58908225a44d489a41b31d08e422683c4d2381854b4725d951445d314b5345125244ce33e29ca762c3910485b426ef51d5758ea3dc7578bd269e89b5a9197632b17785c7de33dbabc391aeb8bc47212eb8eb0d492274e43676a982eb32f566a659a772c20d887a7265905d4751ec4e3962c537a99dd53abc44ed2085f7387acf6e0e482ea3ef211ed7958ea15d68eaf63acf9338c7755e2128e49da91044a3dbd36db97a6d0e57d8bed758d9391e624f9872c544ceeb8ea1093ce4de27b5e164e3a947fb43b43d5322434db8b0ad1606632e45d95155b43d24c585ac62e1d435168e1c974492d5de2497594c1e8ed6e77b1272c9c3d0251672248f4b4252c5447d109c9d40c1b575acce4491296aef1327a4e9ab1cb966250935a289ec4922351ea681dbae9139c70f4ea458198c89c700d1663971257787a75458b87b3d27af0e43d128e872754e93db918ce3a92a9b6a2a9d4343520a2422659ccc95a6f375c31553a2798c1ec4de87cc9b2a65b6da8fdadde448e5f7ec89f2e2ad3d99ef4dde9da13f6a753744c52d59ac5d91b72e644d7d17b6a5eec883a60fdc7c3d71d475368b8c611b2d7585f5c410f45c564e63b3d78a3de620936549ee172b4ad8c416d972d4416d1af129d27b733))
(br 80
(k 8 14 0x44932a33e24ad698fbe458ba6e47d7de6116c4454d0f8c486e47df5787123a2ebae913c45371445a2ebc41c4943e3468a6ed1e8e8ea048dd124d212cc4a8a1096a7db8921e9745a9e1158fbbd748395ae1f6eba7aeb042518922c44ea28a68126d391711421751788a38edf5b9c9b8ea8907544171b924e51e76889c71138e44eb9b825fda2e90352a3b18371c449b14e9e95e2f536abec4852272228bdc842d3d5ef0f40b21398909ea356ef89edf37f738be75edc19af750643de420cbaa44449c452ea644d210dcf4891b936b5223a8ba6e269d51c2fbe2aab4e227935775c476b946ea2783486bc27a698f12c5b733)
(br 101
(k 7 12 0x108b43d1285222ce4843de5a028d5753cdde8b471700a2d28ced07577b778054aa2c5c2228974645122974940c452ef2540c2cdc0305c076610ca8975dac65615894454a9b8429de0b4f33)
(k 9 16 0x9da4118e168e31e7d9789473b45c552091cacc73313dbe09c57662ee1ebce99a3e24eb375cde62708894671f139c73358ebc6c46f52719d7889f6e668f8ebe295209cf4273327e398fbe63ebc48721ea991c56319988914ce45c563aa386d294c99deb09c391262474a6c3d539da248725647094cf74842490c35c819aebbc9df3b53ce4032c44a390b470ca51891b4e4dc5de35d7785c74871459e67ed318228a16662f72b7dfb262a2562b30a7b35258b698c5de63fce2aacc7519d498f74952630ccdfb1111b4c6104649dd4171588a661985cde24331f4dc89598e8eac54493a89a9276cc9c5ee0c9991c6e8a6b8f88828eda733b46718e8a633327412a2c49b8eab14705c3a01b698cadf7e58a23313856171bbf689f6e0c882517da377a0def2a482791f46676883ba49dd46bb1c67fd437de61f127105233a23adc551b93ba888f27de23d082b0337bb2c41dd24f6248a6e758a4a0f96b9be29eb843fb7798a63c9b8acd733b734cc1c71e6dcc75bced1d77493c48a3bd6238b67684aa6068420dbd73bc8b22e779ae12ff1208cf8aa62e3393b52a3eff1208cf8aa66e085f785837328f5ba465bd64e3aca9b4ac388e909cbdf2c7511f16f59be9527d092a4f7de66737a24b0c218b1ed3b67782c0862c5dbbc3a4c6109042c4909514833bc9b0e90644527bacef9da279ae0a1aba98c393385ee927072060840d3bc9c44deb00df785a39628913c47392f593ba825892118f429562b388a410853f5ccc41238a2ea0e89c8455672baf))))))))))
(br 132
(br 103
(br 166
(k 9 14 0x3c9cac6ccb1bf5c8b1ff2292d4fb7bcab4e3c9f8c48f211294e438b3a44b33a892c49d1f8c8d38659dbf5c883122a1c471bf671548a35a76393a4e9a9175c9d5ca24dc1f64a7448ba48d38720f7bca71b94966c76bef12249d3d550ba5ee6e48d39138e4ca775f645d039aa6e44938f523274e2891bb627d0defc9d52d38a7122a37c391fa72249c99306fc9d7d2c624dc8ca726513ae210f7123ea76feec7b598ae4448d993a1bbf67075e22ab74655fe689eb35c85d65449e69e945ca9d6236249cbe94eb317adfce988030707322ce2fd775c91a7244f6172f616488640ce41dedd7a633a46a4dc67698bb7b39176a459ae8f8d962bf245746a5da994f82461f3328cec1a706ac1cd5adc9ba5f37efcdbf52962a7246fe74b95abca24ad3453225bab95ea1f49cbc47e2d1c79e6134cb127dd7af)
(br 146
(br 82
(k 7 10 0xfc43cc910783bf4c72715314c3bcac713574c2e9c4255d2163cc2ed911248458e99b3af5a564f5247f79126c8f9d6e99c54c7b816491246c1ce1b1e6045f781c1b23034f06cc1306ccad1de568842cac0712a9eeb)
(br 76
(k 7 14 0x2ed1a9bcf7793fc5eedd60fd32f10e39bae148d6fe7583a4107483bb4355da5093d58ed331dde3bc178e0c898eb23c92486cc0ef375978e9808b256247f48cbb29739373778a4dde551c8e31bbcc439071b85893669e00b4c9ee2939388ce6f31c83d72afc77872710b0ace24fb31f14a620f3778041e188ee98922f5311aaa80e5d1a9c85a357123)
(k 9 18 0x977997888925274c41d390b1ae5e2166e17581cdd21083ce7de60f8ad75c7d44e38019e77fbac128ef0581d74842bc4ac2777d669e2bfde66eaf7274ba5788f809470843a26eefdd64604262160f616726e193b2092e504ad791c4919eb9bae2e9df01d6258849228238af702491415d228504070959877eebc71b256fef4f7de6df36442df1eb7e01c732208934847abc4ac4ebde603af107abc6cc2eb67798ba415e23bc410e8b57b3923872e2163e5f93c5517676f78012b0ad1d341aff12fd7a8e23515244ace4291e8891ced35cad24858d72f10ef07372f78447b3885a29beefb45fac5ec3ceb978cf72949fbffc4392769b8ba0ebd41a8977686a3bc162a12eef23123bacbd4debbcc6f3ddfbe2e9abbacd510af7d324441188395ab95eeefd70ba67989d7bb417bcefcdda075e256c601c4ac6077eeb077af1d319c9119148124a72268bdd7de626ae92cd789bbc9a5e8bacdc708578cf30557ad31de609c6ccd30485eeb173ae10af10e90540e3bcdde1603b77d9ef91b8cbb4cf3cc351de128f785df9593c4d9d7173ee5135748e2075e2488722571bf174a78f8ba460af16b9b8255d3bbc0e1347cde7bbc0e3a44d128ad2b37168fb52273bac9d3edf822bde074f230304ab10f79be6239bf1de168c472160b46a39030c472169e53094070886273fc449148e2bde253d1892272fb43d278b24a2a3daf787a3525dde46246c40ab88cf224a0c4721623092d5e47c252f7802c70912e686a0d7904a7b621c892319d61e8e5bf2b0f)))
(br 156
(k 8 14 0xde6dd73bc335ecdf39c159da3bc25188623292eeb1be4aba42116b783a21224b6768593bc2b4947789d625df33cef0948a390b47298793a0e48bae0e3613b7ebc45d0373ac1f5c6bab7798f6bc49de1e8e176759c7c9da1eeeb17a85ea377e174b1802711c8deb8397e211f88fa91bf7b2c409d7579237f3b4db5f87a3889d76f109b5ab148df81e6da3ef8ba57a94f1c8c0e42c311b077942361ece42e76863de6dd60e129745ddd647ae18d33ae893eaf10a6738e10872161c91846c64f76f0f99aa72a91bbf370955e44e38ba44cf32f1226bc798220d094d47d5d2b4841288f3bd7a84a79d75d222542bd45d3cebee3df0aacaad5cb393dc52ad5327)
(br 76
(k 8 12 0xa14c97f220841c6e0293841072b4de75856390c4dc99271de1c49c7b370b1152e375f91c495a7d2b58f222fd8e230f83de566f225fae4dfad79d90252bad894d19cc7138ef25c8cc73e8f7224c726d69f57a95a971f71cbc6ccad4895ace2b4dccf3fefec42c6857895bbe2ecb8c9ad2c859a15996ac3ad5d2b5669e649b2d32ad69c4fb9bae0e35a91071aa566e0dc3e6a0394856220dcac7b8a9371de0b67bf9d)
(k 9 16 0xe776a39189dfbe4ef5e2af2713c4e6ed639187932715c8fc42b11ebc48a135679e3abc893eaf1b1378b445e958b247af3a0040c973371c53d7023673bc3dd9abf7798e2f16e9b3032b31cba469a1c8b431e45343e88d88bd971071e245e2bd9d2b142bc58e1e268e4d763a38f24ead6c65c8c57d89af1208ce93ef7dd6118c4adbd37d864f1bd7e241142915c9cec8add737895aa1d75d03e27a135ef42a833a33a5c5ea5e9f6871c38b3a8578d893b4066ca5c79d76398ef66bb658e0656169b2c703379b8f26ebc72b4566e06a391a69b9cce0a8792248835912edd94d134ad3ee3d892ebd30d7bae276b397691efe746f892b0fa9d191229a4a1ca24de1f7ce8441124465340cadbbc254ed37859b891d93893a56a393a7167bf0ce9a0e574364e5744a066f9dd7134823892cb8f8bab10a7138e33a775c9c7d94259488567d13b644f3b29a244944d470959c66d0e3825b3096857895b2f625684ece5688e5dbc49117ba268d0b3af117ac35d66ebceef71de38a84bf91194ad5cc884233573ae01e383711819eefe44ad79d94d15b2e1224fb330e859d7897a4f5c91059b226c9049e64b0d74d927add70bb22ad00d9efe74ad1c4bd63d6a08062757a79326bd6ed97a084aeb4e37e1c48422b0f5d2e15e3d6ef708a71214898e36d8c2b03d7094ab7f5a3ee247144966bc4ad2b62425a1c704a435e48ab4471f55a560191afdbfb107)))))
(br 97
(br 150
(k 7 13 0x4b9321debbc5e2165d814bbc420e0f317732168e448861debbc896dcb8bbc8999d7238c603299ec1c7cdca1e90cbf4f3bb17533aebbd2ec7073328e264897b5de448183918f6971749327b5de4ca573f5c63c72f0dda3e3bc4f0b0babbc710583a5c8c6ca52396aa57e25e8975cdd6bbe8bb5d2248bc0c9953952ed923d17e2838ebbd8dab199b927)
(br 101
(k 8 14 0x36df425369221b5a353141f2b564bd0e8c816bf3918f5a31e697f7bb32253ab41ba096674fb82538b20f9cca862fa006cd7f3b6201777ae7ef1879ed77e2d59533ecc31c512241be62c9fbdf4fdf22fc5837f52ba128a56a592b4fb823e9821589b911c6e278dc5e2a29917b2fcd9950953af63d92a1b5a2b624da42569ab793ac11b6e4653eb06a4c719e9c69bf1b356c88425389a5)
(br 157
(k 7 11 0x29cde69e217eb95a7e238ebef9032441a58b65c58212a492a6bbe53912bf638a84a412240c911262456f88a771154e3be38e39383cdbac729d8e4f92f62ee44a72b765c49dc107a7238b776439628c98a3d49b113b7f52ba54992fe264fef60a4a469441489aebf496f)
(br 178
(k 9 15 0x1e4ba181689371954e89272cd1c25079629d1f2253a4e1292a1e5f9f5123e256249c6f76095123e48a553a2544938df3c2513af6a51f0454a7b27124010337a7244e259a566491a51b24532862a3892460c8a74bb4f73394ea41b0fc42c22fa4114b16c574392eea59ac130675ecbb22716645dd492b2267b1e2694c46d3e92a2acc932e22e9c4175c0b1b933bb45f8f8dc5dddbbe441256c46a4acc9c57a9323cc894c83bc391f717b2654aa77607c0cc11ca64e2bd499530bb4e3cc7d66bdc88e29929c1fbf0e41bb1955d266945f9ca9c25897b212cd7e1f576c4552ece8947d058db38386dd529c93826fac4b1a7711a94e62ca8b33a629c455151647c53626b89c58a46fd7a94ea574dd35ca78a27bb7eee5664df2e8258948a48ca6a44b1665834a4e8726bb56ed8e6be2ca92a3709165239a62aa5237e7ef315c49d91257b23)
(br 171
(k 9 14 0x4e8432212c496aad07d8d32e223aa8257b249c47b910962564996d274912503bc9c6c86ba218dcaa54ae94aca58882b33a4aab43756aecc8baad710649238928f77edb8917532dafbc00a459c99109b90cc7319bcf63235ea441b135d5a1cd3afe44ad21ccae95a430bd820256c89af522eb155a4ae24a932e229a662554714c8baa6da0e37a5c4caeeb8934e264e3ae6f15f91c3538d38ba71d79d73dc9763a94a75d13c75e645ee389775d4f3dc5d388525da7df20618d2a922b495c46a38ae92ab399df224094bb5e64a75d5317b8e238928df5c9da72244b8ef646678e34e5682b33ae5f92a9d4c9735bae3255ae238c4d38890729c9c6f8ef60e3768e1258c0ab2bd922b15da70724e38978f63547c729e5cc92266471912b6e75f7c0729d4abbc4fda72671c714ceb93a9976c537dbc47a9bc4ad66e3bf126464799227125522995d6731)
(k 9 14 0x4e95df1f89232b8e489c75cad5cdf94a950dc947b52a64bca54ca1e788271255ec713eb1a969c593e873338a0f6717e24a489265471db20c48b23ea4574df6236c8fbe56a6553ae38e38be35a9554df85f347df2ed33ae9706ef78f12219932a5cb26245d99175134b9e4aab4ad633552aad5d192bb4b4e56a25526bcce28394aa4532bb62621bf2471c72e5ae59afcbcb94330573139e2d7f797e5dc12253262334bbaec771c51f889c6d13ef98a38d68e256bdb7e575c894ae38f77f7656a546a1c655ed4a0e644c9715da736c926f4c922954caed8918ad48a969cadc533d4f121ecbd46f55ea4f9e6791f7c2123df9b72e31574dee2e8197ae998244bde789260bd99a5dbee60a4454c15ea6ddf226fe9c8c9517704914f1cd01ec7a6bf1bd4ebf8929c5d2bd4a7df17aa9deca767cf22482a94cce8bd54e4cb3e2988f5))))))
(br 118
(br 166
(k 7 11 0x5d1190644bf449f1099de22195679ca9138ab3c7133b2058493e644a6ceb5ea175340c11eeb7b1f781cacdc490f77b841899e611d99392a5788643326c97492fc44aaeea9122f3645ebac23377bd7)
(br 158
(k 7 12 0xd71705c6a50909b912254e9585d0b1778848c9ee1e6b91c465687ef8421b242bb71c3517484dc0cd96395a21472b430428e1c904ac4d1f64e70ba35210311c4256860e6b87203a1918499d6562690c9156a49b8d85a634ef0783bc1c166fa7ba18bed3dc216a8b9bdd8318f5df039aa2a83af519465c1371ba57588f5c24af50840c952bc72f)
(br 170
(k 8 12 0x174ca6d2b5e41f17e212b6f54b55ebd8956d5acc97ad33f788536b6246d2482199266cc3e259a15c9c82f7b56952795d4d1926d5ab36645de215d27a8bb7bc9921ad43d9354bd5488659c35d15abb9b3a5f732b0cc31e60bcc4a1194637be7a862fce644cdf928496b439268aa371b17bd8ba0e5767a8954d1b1e47a86055e4bf57145d0f86e05cf7dda03def6b45f3a1276b57489275f98866489275355faa2e1042c248ef27224dcdea5ef65e8bb424ca84212ea69ab7a0befc8ba4bb35a3f1b9dfbb)
(k 9 16 0x1e6892641b5d0bd267883ddbcc17a6836626a91af5d33145e08cbd7a98b3cf6c9d448821e7b24f5135aa5e188d81f2f5ee2e90fa5c231b4f55ea2e268460361cf50bc824e9367885f7b217e2a76cc4ddb1b0ba061e6864fb0173ec179dadb5f7766e1090486449a6db175ee2e90cdc1f1c51b51386bd41cc31ec23370392976077e21c81d0456ddeda3ef1284dd73cc4f511ef1072465cb3cdec9d6628dc8e2f0b2554250e2cf306e39c2e9430183ef11e624895d54d2555b7c444a68bb4362568f40f3ad1ea1859352497e2af528495315e859a15ee28aa5d2857a9433cec43962a242125644b22f9e6284e4953f143de3b2578e17b04c19ea248d83bc4e8ef11af92712b6260c4cb8b11de6d89c128ef4ef1703c2eed1c5eaf927a8bf1c434f5479e622724c95ccb8d9adc70778568620b6cfc6ed1f7895ab960983866a8f236e0b3536f8a743697684552e9f305d8e474db15ea17b8bc97431b46ec4ad1e49f78e5fb367be224bdbbdf17c8f3304210f35efb62c86db130e277c3cc8928484b23dc75ea6391c7b8c96ccf521887b650b171c6293ddcf3af))))
(br 109
(br 82
(k 9 15 0x6895ed595598a90fca891c72a75e840f8a75c7df9e48ef8ab8f67b2249547db926b82942ce50a64167b8a64aa43e54be95ec7c53649e65ebbe2f13398af63ee1eb8925e35e10978b0f1e843928554fcec767b7d929250a085a3757816aa411de2b5248c6eec3d059c4557d1c71419d923bc95bbdf325778e5db26be842950d994210aa8c4a10aa080b95491112449208ef1255a162f52331d9f663762488b10b10d08a15885988059da2090de98a461c8c429490841591412453c447950852a13907b814d4a1550fb75c9da1ce3cc069e07c16fb4b1508293c485041c48ab5047b6eb0a4bbe77a493c6e9c6ca0a54a14ce281511b30d99e61e8aacfbdc7795a3650ddef8bc4411eeeb0bc506778fb53e9c1f3955399267c519c7b679e2798a61e48aafc5045de3d3913ca44f5410e578b56444f055047ae266966bb5e2c3990ce82535ed4ebce86215508fa3e9097a0a724887342a935016fa35550e3422edf6b6c2b229e1c4734262de8f35e7a0e8fbcad65a128644a17d4925)
(br 76
(br 80
(k 7 11 0x45fa497e9a4313376548a534bd62139174885be87aebbc432c93c15dd602c5292188753486bbc1d0a524dda87bbe9c56a18e4c73ef1a7bf5abf792a4214921b286a2a2680292522e3c97b4329a2ef10a183892568244965012642efc5a779009015d22f56ed9dabde7b0e6c42c1d1537)
(k 9 18 0x6ba689b7bca767d889a42488fbd24b20aa09b8d7294f284d74135d4e9a3da78f8a156a6842ad49285044124df8fbcad6ba6942154137042ca0bdfa78bb4135c429a53a78f8fd134bf6ba78625dac5045ed5ca9a18a9d3c7e7c853b284252820ba498e6703a68674d15a9baa20def1089229b19d6509fd4a124948e4652dd7275dfabc9d74e9e268e41701135e43de2a158820226bc83a2a38cdc11176a7314f0bc69daeaf4d2fd047c7b84919d35944108524794d011649a2a2ef0cf2218aef4ba68b9cbb5047c50a48bdaca2c922794bced588f37bc040cb380c7d34a15e9bb47d04dc779bb4715d22e937daebbdbbca76783ef931dafbac10aed276aef03df8bc4ba431dc62f598af91713426ea9ef5cbbc70769c4d264c5166f6866ecc53deceb89b2e2c578d3992b13e8ced7c52469f3f7c8b20117ac798e70d3d75eaba4d77b1f79f9d4292ceb94de24ed15259953e8121df42bc44ddcbae26cb8b92224962038a2698763521d27680edd2c3b139bf372ed4e0bb78deb29f3c1238824864a6b8f8824bbc0e5881e9ce45de67248e4a4bb264f8af58245dcf7bf539627bcf374f04a861b8c52e4eb0741244f2b15ef104f68323bc374b9ca694e9e3e1620a5cf229e859452248a9bbcbb45cb4e2c6b4432e6ed6faef1e56215174337dae188a69d3c4d0ad947b5de2b534588b9888205a101082021d153710c3921aef6b8864d278bc442834e269ecdc31971fb3))
(br 58
(br 80
(k 8 13 0x1cabc5ea26d789a39d71de1c8bd49a2a84a494d274f6fd7885250a7a8e3aa4a909c8d5a948a6eb952251245d29b7e6f7658acc09bf18abd6bc3553b7bc42b20ef09d72fdbe2a7141f108577693d77c4d027154f5e76821d70b4318a9a10a18a61cdd90efc12a690ebc1c436284d959e634f7ecc43bf14c860e2f12f55984229bf3710c71c5166fc43b3d7cf0b47a43134b2432483938fe95695459bdeb957a8113d02472161c8f8a5b42f19dab129872590650ef789253090e4b2491f4a4b4392681e286e5ef3d314aa862a3d85a3d2521eefa7)
(k 9 15 0xa968bc52eaf25024bb484190a8320d066c4b4d72aaf7929be388e69c9dbae56cb908580b2d02aa6620282c841c1d07983dc3d109ccf10da722ce287403635e2039374e9cc559872079e2db00c59a7d3972f41d1cd39533a109789ef644d1289a0e264650f14a10597bea4a199bbd7364194d4e8945300d341c4d3154e9c5310a19aa0e8a6c453248a57884a43777e14cc42a00452060b074123bd3479279529a4307cf370a49de0bbb1a69a6b9ae1f63bc3110dd9ca986b84854d71c857556262008549731455749f595a97b10ab4215bde4a0c52fb22cc96c43eaf10f75eec850c5ca13c80131a7784a951de9a6200c031f7def1de9a6e054441de4a7a1340e0614efbd64956a9be979da1edb12eef797e429a3bc0eddcef3905d39cdda4e19f23a4a60894cdde21030945c779b8c2e6fce74edb3431f))
(br 64
(br 80
(k 7 11 0x77abcc50de741f1645c6e9bae0dc1eb3ddd6726eb251e5371c0f47787bbac5f7b84d6efc70fa29df9c894654d37cf124bde1de1f3d1a892369c9bb4457581f39045bbcf5738ad4d1e4946d178df9c9bd38424d07)
(k 9 15 0x1e494a12105443ae2083a215d65da1e66ebbf2fcbd4a7b78e10b7785e2bb6fc5da5d29f4e1e8944212aed6ef9704d010a90839bbc0e374eeb17889a43a76eb5da3ed1099c1c4d50eef9e60a87abb415970234215a72847a3967104420e3bcdd61e9069c431ede8540135f77a6d98e231f758934f42128a863aceeb35f77a685958ca151e83a19390e4847dedde4d57854945d209578b5d0c35074f084194d1b5bbec42514e2872299d5317364ba4bd0acb8dc6b8cd75d21e87a915d2bc45c911c934599d082732e2690c6bee5df2268847a6cc8af11737789abf391eb38ef0555e0b535621567cf1043920a687a430e44a9b7e1c974a789a679df4e1c886420ea9821394d142c5675693b563221a90a0838f952654e89432df9c8c53675ce44a2f72f16393b75d0c108a4e4860493c969e84791041f9ea02a18834e721c92de8c62a35f758022cd4a18c19ea0fb1417ae0c8723e43064f7826fc778dd6020f9c82a0b2ba70f78b17e25fea97f82b258a7414be6c13dc8e7a68f2128ae444d208a6b4a7210737))
(br 124
(k 7 14 0x9de1eef713a39672ed1de2687b3bc3d1de0b287769b9c42bb45924eefa702cbb5bbf3c792a8397657b1c394eeba99b94ba44d1eeeb03958b8a62e94ed070e59e072b35cdf25e34e1c8398aa7cf0b3703bcd95d8b8dcd9a73907ace170f69c4417539289dabc4a60e3e0be7145615dd64ed1f6ef176722b4f69f5c1eeebc70f4d712dd8b84a3d679b89a550723)
(k 9 15 0x6e51774e0e370e48c3e0620e4608d78a5d5fbb67b9bb40e0ef370f5bb47c076ed235ea4b97bc4d58e38ddafbacd52f56f3375e981610eefd7376df815ddabc69c6efa71be78cf0b2a8162941085341cac1c9193c2bdde2b65c7f7c0f886426b934243515def5d22f107247766f8dce9a3e1c918efdca31562bdf8e0ef5ddf986bdfafbac5c0d0a83237dde109bb575815ddb4e29884dc8c0a8ef0aecc15d38dc8c7cdd6bde1b8a97bdbb4241f6ed210b08c561500b170f8a6842a1669c3d172307c6e637be741b8c8821a9de1f58bc4a67a3bc370f54f758b9bac321e804126e2f58277587781de7b762e4662b75a9cbd3f2919f114c243bc2c232758b22e06b38ef0822e1e9b99eecde64108c6ebc69c7ce4a72ed0434fbbca105493623c9c82b3bbac19174908589d3d2c54c9e2e2f78869c1085dd87a411047bbcc778f8dda4f0fd38facbbb10f6745c8c441de329e4bf15dd610eef0f20d1de16d383215dde6e0e8b41d1c9b858b8c15dd6058e477854859bdd8b821dd6dde04854dc290a8e45c8c2759c5a48def0a8439525c2b62423bc5ea33886fc2d1533acdca93c8b942cfaf766f32f1628bdce4d55f958769c7d340c9c8169e122a672008a504bda214ea69582a210742a21530843910bc8fb4422a3bc1de5eb2e9210b430e53ac150088412a632a9c778721d0ef0b370d41705a78623914843229a4e89948b39c8242a3890a08f83ced))))))
(br 112
(br 174
(k 9 16 0x476f16b918723d379b7c8ba45c1e8e335628e4d1f1b33cc9dfae4e3bc11f642a93d897b3a3bf7b8f62108577b7992a60df92abbd7884ade61caefd711d7f8e276af1077aef37c8716b9caef25578918bf5e29e2e1a912311c4464a8e1e6f31332abc4de7ae3e2ef0567786244a6473ae56ef71de24cf31249de72464f760bb7798e1e1749788d7215de2e6f92f12ef1f37bafc3c7781d23e0c674878ba41e1c578ce5179f25e9be41f769d132636263b5f667981e6f1dda5d25eef91789bb577df93cbd1afb22a373aef31268b85a184a1284454208a9349de62160a8715de16dde248d43d0c0a87a7871110da92522f44a923ca7934b4a5310bbd1c52aef49390e4d48c912e912483bcc12a490c3c4d07eef2b1626ef1518928aa724ef11a793d381e5c6dee2ef0d5357a89c2a918aa41312f9956f40b4d164f62b054d7669c4d1389e714cab764713dd3eb862bd2a8cbb22e94dc72f092564308d3c4d2a978e21ea49394a89c7cf)
(br 84
(k 8 15 0x15ab166e3afca763e78dde4203bdb54211ca2403b77eebc55380f9f3d75c67e39bac5faf862ed09a2bbac0f2f042824d0700215dda5dadde2f1944a5526838e31ee4a8150797e80fb9e9d789620493bf71b748e510dba77a9baf738716eb032fc737186e5e2c7dce039798ab1deb9e17382a21dda10aed1643e9cdea37cf06e065f7e1097885e070bb77bd89aa7d50bc714c9d999d79e60b86a08b77a49369c411c8380f490e49b839e2a85c1e5f3ac253759c94e089eaa9ae56ef71788442925a70e44b9e92055eca717e082a21ad4d230e49a638bb52e0e9172f1deadce05e675d0c5d64d2b4e3bd5b9c3f149154a141d3c70bb4c13d9e61eade77e48af11ec21ddfaf4e2497894b8e276be787221178b5d0c10d6a08384d2738385f5c090a5758122e07c70429a41a72f0b)
(br 74
(k 8 15 0x2f11f66f7dd66eb0717a978a19a2d55c85e4350e488624d6de8da7d2d44f7b0c6b625346d2f45b7c411ee50dc47bac2f5de2a278933b4bd07d78ee51b49299dd60faef3900e3bcdd66aaf523db27982a5d63bc492327bb0b4da3ca546baa4ed5ef0bc24712dad13dec650e556671495072ca5e8b43b2a64b69ba6d4adf33f171043fbc9e21ef7a21e4d685a20956f4c5489cb25ec1d0bd94433510db4cd36aacceceb9bdc1b49bb3421f8ef5c59e61e4838bbc47e2351b664c571d72758be4d59e7761f8a1807dd64627d71649e6861aaf7ac504b14d2f5fe448bc49432271127246377b0ba62424dd93af5c70843e6f1277cf3178a789a3e370e47960a48d49dad23bb15a2a07908bd5718bdc523d4bd6084249d55e2862f76b83bc3b4ad0b9f630d7b97a8f52fbf)
(k 9 15 0x37381c6ebc41ea5e237cf5784926918462f9bb472ed78df94e070c41ceeb471758789a0e466e74f3271be398e128398e1e8c775977b7789a0e462490455629c8c51de4a249069c9c071e48cdc4d1189ad30b2fd71bd46ebc43703e7abc4f373872bac0e460ef3642c9c79371349e5fae0941a12908383c6787a797603af13738e20edee1c7569f5c07cf2335c9da0e0a919b80e6a8875cbe75cf71788942317646bc6fd5e038a739231be389e0477672b10b22a2c9ceaaf136c465e32eaf9ee6a82c919c84637155e2248d74c251b85e3bdc8c3f2e2188c5521af115a868e219bdf88f5fbe7769ae35c779389a5e370f86ec73c8944dcd33ec41fbf231c46090fef4c95a0581c477a41190963fb424893c9c4921187ff696df111c6b4a08c84072ddb0d4b1412484a8e4eba43d8841c15038779b9ba46e084e57789a0e460d535821bcc97ceb07c37178a8860e29d24aa460f8d88bc6eebf76af51bad4e0723138bc3e35f759b9bdc11d394e6f9e2eb2793ccbc4f67b799189e35a56a49bdf8bf4937aa189e61edfae91357681cbc4e6f137c7364f626b3f55324c99ebe4dd7bdc3767ef59e20f83a32918bc6fbac279de11a7cf517b1264af7654f3e75c7e93cc075e22789ebc69ca797578bbc5de0756a784a2d01d0c5e37dd64480e47b7af3dccf6380e1f01cbc7484e070fcef1788bc3e639195a6f7e6384e5e6383b3f6d7a8461ecb9b9d2e1c90c891fd75d602c8412d3919ae3e2f5de0850c82388867bd72f07194bd36a4849d535104935a24bd9bef903))))
(br 139
(k 9 15 0xfb6ec2f1bb1df1211038925e12a93122f2111c0e67d893c82114e95e5e5a35c6aaa6389caa824aac5246cc75a9425a6696a5a639eca8d53a5f30f7341916246af3d0a4d6d4b31e8b46b3ae22190421299ae21431d1b32a43209685e21286947159da9a8f5e46ccab14212554ac53d89492edb22f11671f140d2cd999f72365779a266d08085e2215edcd01f7cef78342f2d0b3142f1c75add9a3627b2a25cbcb105c577bd3a2d17886859622a06948bc55ea13d89551c4d9b31778bc7b8a2f11ab5e54af1bb154c7bde29968863bb22a90c7b9f2a6c8f2471d326745ad79ebf10cfaf50b64841ee293b44376bc42f1c55db67576c55549b250856f7df101c2b3a2d416535592346bcd5312f1bb154579e346ec5521d91aba26aebae76c2c8e8953dd1356e6c464ebb44cfb9cd6d39)
(br 82
(k 8 14 0x1242c0753bb08c3be788ca6084a393d124ab7660b74869d788bc4ce5ea3ea777b8b1def3a45511c2ca6231e57add8925e2ed24aa362a86d3c251785f662a994bd4412a9269c713e978597a1f56ca489f37bd1caa3bc95325548947239dfbe276849523154566220957649d3e93a23c9092751222684492aece48a92289105fbe9cb93f3197f7dd908958905f86c566b8882f25a24942821f524825a8247c4f62423b895674490951cab763891271413553c5e716f75c416287a41b107d524149eaa97bc228e46154fc62455b12b6ec39648ab627ccc4410e283121ed88f376105e716f43f1deec51f8ddaf11c47244a3912923cac512abb38e128f49e4135c1de7a5e97e28cbb20bcf6c41e6d5335789427dd7bbaf)
(br 85
(k 9 16 0x59544d2ac49945924be8b23d248d482e22787a56f22558abbcc55aa75788f26c966573c7da372253abdc4f5df7a5787c4bdd749beaf5de26e7d89ae58af51b8360753af737c1da71e75d5ebbc953ce783a4f3caf1d50ac3e0707c2e162329c0e1b08f4eba57b94e071577c55af5de449648912df9049e795e226e7df113542410dde49e60df8ad95105956bfbc2aa6a86c779fed08e0e2b37681c2c039582e070b1d60f83e3bc47a707c1c23cf9da1b9e405071b08f421eaec8c55310f390dc070f654f24119f37f794f621c75ef40f09b4e072319c0e5e3a4390f849a7231c5ae073397df9ae9e27afd5e0ef03af1104aaba4bbc1e2e064aad4d3609c4ad79094bf713c994fb423165418d6df90626f88491eb88d989316095e6cb369e87545501dc4490bd0626f4ad34f656a1cbe8926aaac496aad7929c174720b8d88a8aaa1043129207f6565521262450ecacaa4949e0bd6734c779a5)
(br 79
(k 9 16 0x2f4471d17e92ca5ea94942b4e907c3ec779e87c54a2e56654a5609baee5f4399105cc7a531d83fbc47bd894d0dc492511d9463caa956a2a9954ab5bde19cd4ca55cd392b4a12a816b32a910ae253764b5669425fec9aeafdd6366fd7883ef880fdf579138f4a1f56bae6bb3b1cb566a9578fef164cd31337655f926f87a151c6f8ebdedd8e255094f26eb2f141be223954d771151040c4724d28d9249651c651e905c44918aae48fea9ebae9e60d8f30f67893cc47dcbbe44926aef284493122534ad4f3d9de6149247a1e01ad4b5fea668969578fef1048e24954f78d9953102b2a3ef255925474e69c3e248e69a36a2569cce27838826f7c44d2d7f6952c11944a79b52cd4f9a724892a914d57df12a56bbcff799a1ea1a994abb2afc9cf164411c9297a7a05d8e69dac48be72a2529ed5f5343103825311cbe84ae27955b1)
(k 9 16 0x2a6ed2b015dda8e160243a6e9310b3702a3bc470b1f03a9a4f2a838910727a97603a38b25618a9af10b23bd77b945cdd22b0b9760e6e10477882479de2c858f8eb07c5f17d639b82e1f1b918671719c7c77811ef3371f47e9c5a99c7cdce1f158fa466f9e35c65bf63ef30ac3da1df765fc88cacebc414958df3c1e7680d09e2a07251f4643a160e9b8329de0b2f13b75cdce2f1de1894c5e162e0b904114ef6ed038822f6637b8b81c748ce5953855312c8b8ef0def8e2e1ed381c2cac03a393b4b26ed471b81c5917d70acaa048ac2c12ae51b8ad387d47225229a254fab78af78fa563112ac8f9c7ad571c8f7589ea4611e38461f124561f5d74e1787d9c1f0729c11ced08c277582a9e6e1785fb941debc4231b8bf758b818deebf4733892591245447d9164aa4623924c69c3de2b094564623ac4566215ece38789232a089a3713c837bec4030f88249b129c6541124d46f92124495437492753ca724e489a492ade94e629b92483622a4a8942f1ba69be9e55a5134aa5ce50a459c25578df92baeaf2bcbc328aa2a3bd66562c918b889329e5349e41371b8cce05c8815344f5507391b))))))))))
(br 131
(br 103
(br 102
(k 9 16 0x1386227d709ebc7b3887b322971ccb3182c46bdc715e3be345f6b77846991ca1b8cf73db84e33af0f53a13bbc4aa1a4eeefd118aa53d10cc846d737dd73d4170788e170aa2e379da0951cfda2e1e0e664454c9088a924e160853262bd147a299a1579982e210c43c1d1e8f9324f3bcdb5795aa3c727883e3338eaf1b8f7379b758cc2d631d49f5cc91249e7984249bf23bb2d4211eb88c71f15e87c4c434b51f121ad07c6ed8f320942ca50881e4a461f691872fbd4206934e1d49c995e2a709cebae3ed089d456d3adc7da4e569be5bef0f62133094420d24858f6499de626ef07c486b46e1032a5b643464e96a8a6da38f5c4ad36674554edef08cc83e35ac536444472549230a30b014ea064e1f13b32a33300c473314afb4ea4e475f9e2a85c551b8aa27598ae904ae45c3102e634a436e5d885c45389d141bdd83a252148d2a49aea7275f69644332228dc491f11547c764c71ea46bd03d6e0baa874c5435a360e5d522a14e82545711940a5da46952432ced06eea32908186e9da10a749c2c0f0749c8e8c2d14892fb4451690cc93ab527664cb64af57b94699271145aa304e393a37bf00c9923274c46cebe5e787e79601b2f1c453e2bda7ad07)
(br 147
(k 8 13 0x63afc5eb3caf2c6d9593d45edc39228c4331d01c9e8c0d139154c1d0b83b4612a986781d183ee2329154c2349d706e1a170ddec6522a9836171ba49f1050dc46128487b3e69d3108c6e29dba28a63f12d134a6a30d38bed2fd461bdb94dd42485c8c7b0b8f8a649371142e4e0b7632d7a725e9387ccc4cb1d146bea1a118e997baca51875340d32ad453bd4536dba5bb3df888b7f4b222289d3a95e58a54e8b89dd52bb71d4cb06a2d1ac8a315a6866310d5ef0c4740724882254db52dc532fedcd7274517c6dd36f451988622b4d0c57e8a17b77453bd310396e3315a692862a32da521)
(br 107
(k 9 15 0xb16c8f36b4e2fef4d7b59150936915098a20bd87abf0f3fa8c4cf7de664ead49d3aecea958bf9d1f886d748fc5b63bc3d091f594b763e2e0be2634bb22bc96d486dc4e9589d4b958af7e36e6c9b2c72bdd73d40680f3e33dcd1971f8b57643e386561290d389d2d55f6e4e9393a6e579f96238ccbb1f07b8fbbac3d054969c9ee7d2a71de095342a6d9184f979e208d8a50ad3b0c1de3662564b86f9ebbac9ea9d1de5aa746f762082725311b173544a12b14c45a3d04b224ed977e253aeefc8222a5f6c34a51f114e152529cc7656a435a274c4d7b53fba7744475b8624e5b92f9662e898e6fbae7a9aedb2958a6263b78cf51de0b884a56287c534c4c5a12b443b376108ac662eb23175ebb1c3115abd1c23158843d0d2727688c9da1a1195846426f9f4651abcadfe22967a93d55bfc4f4579979ebb3db532cd16b9bf9746419d99)
(br 157
(k 8 12 0xad0f89f40ad6969b85a4d2b0cc7c2b4894ea5ad251223e3f15f8d7915334eb41de0729c5484941f1a70ceecf42136d2e46928a067222490959223e2488b5a4a3d93d4151de5ad3958e2ad4b919e8e8fc57e3cafc3d48a745ca748846f2436e1ea449ea488da9edcd327ae3e59596e1f153847221a48963bec31729c0f19db91c3a4248a9caeb4698ef1c8ac629f1077ecbf1316c41f0b81f6d4c11829720bbe9154a420de96ec6cd2d6a4988a610db9c4b70d88aa6712bce2bf576857d28f8bf1173227e2f20386c1df77b7bc41e9594a3753908429153389363d49d92970c48cf50388a3652b0eecdfa7ad27)
(br 87
(k 9 17 0x2edaa7d2ee743e67d25d56b4d7266b714796f730cbf41cd969e78b7a53c9437f77bc4d537d9e53dfd69be10e7e48f533ca3c9125320a1fb5f987bab1ad1fd68cdfad4c926ec7d213e215f468e06879545c86e280e7de518cc461a5f9f4b7ad21634501c21cf1f4de569f666ec13839a6b757e788e5184b6e4f76138da2ed875dd054ca051f484ea55d535664916e82ea3752ae483e6be6fa51ba8ebab623766423cf908eec7dcba332de4d964b2f6c23a4dfd2823a3589e44758846f2238dc7d8ef1f533bac231d4ac3a5501e8e551f6138af7b838562a88efc424f22c4aa4e4a108accd7f4e0fa2e3bd3bca30b11cfaa74c9194c6e6cbfa938ceecb7699d43a2fc779596233551b264db1e869464736d4646421f34911c465653cfad1f5ae65ba8fa53bb07c6f882f323ea9d685d938b93d59e56533dc5c726499af589ab423ee28fbae528ab325282e48f6d975354ca51ce9338a4cb5449c5052758afb4eb765197c4f8914a75bba9b2a39d31db20bade8e94a30aef994f14f45bba8f69911447a5a33e23ea4833a5d921d1)
(k 9 15 0x4a551567a85a0e199373c371993a557e62a9f10486e41096fa84a551246ef9df989a7c437097da134cccb37bd35a53874825285ca315392481a15371f47c0a88e7409078ce9496442f14ef25199b24caf137365423e5882e49128de7584afb52247760524a46068b44a6e1f0507c4dc333cbe92225ad01c46054dc66fa2d0945a9b6a42489aebc43335e8d7fb251e58472505425cb3719ef128d7e211f8c897e51aff3f247a922415184a3d7ea294ccd9028a5dda7a46aa128cc82b1d328ebf1ca32094e66488553a6e2655e66aa489774663ac6b4a356909297ea33d0a44a1b1ba49f1294d9992944afc453b1276fc1de4d07c697659747a2129bdc25cf096ec8c4ba641ca348997af9e03abeec7ca36384776660f88c6f6d14ad05ce4174108d5e661f68fccb6b5222149196ea211d644acbd6ad034822a20839295aa52b5e4dca1568aaad2f5a79ef7dd650954463bca30a94639232677ae79b2a11572e9c2ad0b64d95691dd9e86603882257db5a12c88aa0a0390b18aa4c9994f6232d568cad578cc8256d8807d933c4a07af04a3b97467c40940f5e62ec9939747a23ef579d422250ef277af687caa250708d5f760f83522251bdb4527))))))
(br 139
(br 97
(br 171
(k 8 15 0x16a638f92b56b6e4ead449c527528db926b8fbf78a9460ef11f1c9df20d9bc5bb9e6f35b818c79e65da9cf88aa6edbb2f3c9c3e247a533dae38e3e48f71bb6e5db44d73e24ec93ea5b9bac60c7171c62e0bf79f1317468c2d0495e42110446443493455413aa854c654656881531550b5c5f88aa15139ec5be883382609b4440c56aa9b4bb1398b8998621d2ec7c58a4db16fa9e8fc58ade37ccd565b45b41f1f131d96635bb60c8c403d6a74711d5541)
(br 164
(k 7 13 0x33ed45e237c135ebca55694ab71ef8e689836a01b6886cf33f04dc1eea5c73305f2dead7270f8874df3c3e2c90716455c72fa30f887c68cc5c77e2638ccc109374db3bcc736ab41c5aeeab4bc6edab073f6cb56096aadc7b13755a9d41)
(k 9 15 0xfa9e23736924d1648aa6dcf11f7cfe36f4636e08832e278aa8b1294936db455124dbaedf5bd19bf821573d6f6a5bb265c8cb560946da369932e38dad6982fa5ab07745441608db9737edc3e24ada87c704d11993e773cad2d5fa9a2aa6ee090f1c8c6ee78832e28df7ce96edfc11bb9236bf8d684627199ee3988f530453999f8a558e725d982c75fa63ef32731edcc768d296ac70f997ab5eef6c9718d2a413753c47c73931cbb63d88932a41272d694bb63a5f6c1cde627639f8982b13320a547d35db4c7609eed8a9aa3e24f124ed962dbc12c5b72e9d2c5ba7e23f11e67b29adf1cc5789ba6ea79a2c7b112654820f89187c3e6ddb1375a32a02c8d3c820a49c031f0a49e09235cebdcde227255bb8e058a63e0e94300cbc5de7b2300c5e66bdc60a9434a6305d47a2f03bf23b4b14a83e37cf7693a95a31bc704436a3f89e9a2aa3a8c8c71c13a787c473621f16eedb6bef183bb4c967da8d13d60e39727efdd35d3c66079eeedb696a4f4aa4ff3304b7d1589a2b104ed87a0e956c45bd1b1cc5f89466d337daf)))
(br 91
(k 9 15 0x3695455249aedb7668e0a752e105b6ea62dd8e2422fc70f8866da36ca8da2ae0ac93a60ed843db6d10c6d1f3156a1a7f1009eac8368687ed655788a9b61f10cccb11047e2aa58a4e3939766bda83bca67a1e80e7dfaeaa13a4ca833550047de667a689af9e2f5d96e271b1f2dd8e862ab053a56b263a545cebdcb50842eda49fe605af7ac4663b46d4a96aea7f100aabef4faf0be65f8e5f5bb60924c11eac81e2c4f89e8838258a48aac659270f98b4c13d3f8926949da3d1f796aaa7d080755304b563aa9258ccf169ba2db52d704c75a9e8d7a30aa66fbd5f3ab20e954c7076d43e38a7a5290cb4559d4f0ccea0a53cd7432113c7d433d05ca36dac5f7abcdb15596dcb07c57bb1c5523d1842d52ed78ed97666519a2a35ee3f133e8c7a8b10baae382e97db5905eaa10955b40105d627a3759273043e591f887c6c55460d8a4b1976c71b77668e3af11b47a1d1767d524b155af952307b3a0e81a9e1f786874f885a193d0322d4f11cccd5dbc17505e3aa9d07d744f8ac8752f9e2e8b6cddc73d7d2c4d73449f7ae78833078b8fafbc046fb0c5cc36aeba5ccfb7a33542fbde5287aca78a7a05969aac532ec5f71d54e26a9d42efd53add8957de1ed4a8bac92a7a2eda22e51bef55066bbdb58a1b695e3e828845e52842d56dbb4931)
(br 112
(k 7 12 0x5ab047de2f024154e8ca1aa81d435907b42a63b053ab219b8a398e19ac9c50c3ef554f3130415192b456629502a33ad02b7c6f782a3a2f78cc540e1aaa9d4109e42d72c6ec4f0de8d76cac535c476a1f1ad528bb27552ecbb159549)
(k 9 16 0x11cc4b51baca54049190d3c8213df7834552093c5d778da114a9640c6d2ca545b9180d3c3c4715482b2078ac1a62104f40d3195150469e592088e6221905362ca3aef0f47de1d4f10db4b2061bc4f53cc118a3879082e31154629e3703a628236034aa291b46d64e3abd82628e372ed6204846429e0c4538eaa7a6393b55e067f32b27686c15bde2e2141272d441248a83dbb233644658a8cbb491255e824f8e0544f762ed1c93a22a9d44aa394cf4923549d071cc47162904bb0380b311b16aa94a929e0e982084bc71cc51cb151a48aa820ef5d96a5ebde2aad4b4f565ec188aa3a01879438a9e2f14b89e31c74301eda6483cfbcc51c5918a55043128c7ab218977ae2ad7a785515578953d23104b23ef55295c4c71deccc1709cb23698d88471b7671c109ed7ca98e59164628e1eb1d0c3ebf36aac40db68ba4ed92a31416f))))
(br 118
(br 99
(k 8 15 0x42625e93934a55a84e1dbd2d054f42104e2b7a5082b5a02ab47b7a5a825085627bd2a4a50aff52942a3bc210a9f17e2284b5045c9714a6245de2189177794a2b631967edbd7da50cef1974a6252d7939420a884d154af49cc74a390fb40cd70b29e778625e1f7d3a1a2bf118c425e9f49de44d1ea09298ebd29cdfa11524396da2c8c43a9a164ac5dde939e8536fde93cd9f964dd7a2d894e57ddb3c0e11477952d9cf5d9b83107364bdc73058e9c651b2a73cac52b19b4df10a94c4cb01e77895150c2eb5ee228f50758a528acc71cbefc652f8ab4b4977ef19752fcce4971c8ad17df7bdf7a50a5c6d3e8c92ea93e64bef821312c97ea9babd27ba5db42117a68f6c4971973bc9cc72f45db)
(br 149
(k 7 14 0x6d6c864bd07793884ac6e609684210918463074dfbd64c61d2f1b4a4108c81795252d0745a6e9a318c760d0af4a1076d3f7b64d335766f65401318753415bcb04b5042c9049425190954c12c8b0437412758212190d0944b92a68da46318772c2392864dbb2428a2c9143f1a5d91142b59cb31c9158ac962da460a962429a0bd64bf3f1fde3cd883a53938b5046dc1bd3d)
(k 9 17 0x8cbb10815952d4b46392d2aca38c72b03bc545603069388c4aac9f57a8e7a1e8172f11ac837c70be7786c46620f48c6e3a9a119649a1187c370fbf1090442a232f5f4234d2511efd14d5268f24dbd2571504de2cf6b8838e0b92e7a3aa9412a68f4732a121957a721c9f4f43900a6904c43e2793a9049c08ea522d9c753809a9d7457e24f331c461203eef10c82da5ef11884c40f450c57a12a2842824e3cc0dced0622fbc4bd02a4ab1452542bbd412717584eb971c2718edef89a08505b475209384a414517a720d8b4429a5489514da62a098eaa984e39268097e2a7450bd04211c904256d98f62414510c2eda548473b47e3bc4a9ddedb08f1cc4250b94e824ea6245f4255fb68eaa65f94a2f0f61ac4a67a0259458e3af4f4c76d43244b26a90827d531d7a4aea10968f504af2c1eac97a625fa284518bf10468a272a58a636254a084e45db5311562539e88204d494ea94507c6eb21e938c653aa6fca9b1317527785d62ca57a84a765d89bc59fb62a50efdb4a729d64da0b9049ed48475298b16d432c45a8e5f9b4b14b9889cf4391086d9e2bd75168f504af04638584a6e12afc8c791f10c1f12905141b129763e62a66d8377e5f83cf4311e9b6da8636a997edb472440a5eaf7ba8f504ac48aa5d54a7910c46791f4466d09db2a4b221b188a1518bf13c83e1bdb2518ca16d1b41f4db54110db2366f8d4df90897310f4acdb3575c7d8d3d11d483520e5f8905667a9bc4a6134e47cde26f76298df3103b3b4dd346d411b17b7)))
(br 97
(br 145
(k 9 15 0x1b166543e22759884494bb5784bf11f8a797cc55c731c95237e1881c15dda17bf796ed5317de2a96afc5aafe23f1fde03c8819a2549896eaa18a686d181fbde0a88c341f1d07ef4fe20a71ea4c7b52a56bfcc63ff128ed47998f225e539521a5bb7d8fba2d2a58e5aedaf12f9d7af6ec0d1697b2263abd96aa67b1ed725c4bd3f8b16f983e3d0d6a84a392bd2212fc4911e98e632a148f4d9950f522121e87c524bb60f71c0fb71549e8d4c1f3ef3f681ebfc42315910903f22b22aa44a4c7314649f3fe2e23f8b8bef1554cc5377a68698d698e518f33f7dd847220e901f76ad4f05fba5d978a47f8ad494231f5ad49e778584662a78464a2448cad27a3316fca434f656afcc119f1390798f889e23fc451bef5783bda24ed1123fde69af644f47f1d55f84f46488c65423489fb4224e4a2a92248f41f148a6ca5ba6862110f48d253c535f3134932238d4ca87a911fbd48485adba68c40e3ef268932a03a78581e38abc2d1c6cde88e5dfb626ca8a8f494271f4e384e0a91df48bd46f3dccb9e0adb87ab7af2a48eaf0f6dcc68ca30538eaf4931c7c644072ed1c4729a9bf21)
(br 124
(br 82
(k 7 13 0x59523654a74bcbdbb31d520e1893cef4bb150aabc447bd157644915d72fda7987e9c31085948e648c4f40d15c79515411310aa08822442ef40b7eb7de5e92ef0851cdde3e62088843e0e5e9644995152516e3efc7a731eecccc72ec8cd5178a87a9bc5afb20ef04bae5e07afa3)
(k 9 17 0x161f1193aad33ed5f98a9231f58b96d909537f794ec707aaef13d2abc4de21eceb298ca1a49cf022460883935f58627120bf3146952357937f78fa652100e92310c51c31148f83e6e5ed14918463133fdb7c4372398e3762b779186e4ed1f0717e9db7a198dcc7bf23268675e0f93c1ef885e638def465072694e460fd78f90307c1f5ea27ff11d7142102c6534c72fd3a26b1d72ff131f148c9d086e45ea5f83a9c07c71f64eff13117a9229dfe241167172c0d83d79c84a08495f7934212ef7798863ddd19bb54edde4abf2328c591ee784631bb2e69ccc549193a62518ef13e48ca931bb0969c7c7de2b4c44663b45373c344c42c6623bb3069cdc25278a4ca639987510988f8ddb84d11b19227c5a20f83e230dc6cfdced2dd4e379b35d4e3cc0f59d28cf895fb253e0ee94ed75908c660c4f98363d4add9de6b7254fc5479f8f9260a44109c58c2138eef084e23ec8bf1252f46e1f17a09223e2c70daec5e1f114b1e9ccc9b6398f237e0f56f124582b2038dcf88331bd6e3d18a73d0f494ad31f64c43d59365942392a686e0d499515))
(k 9 15 0x231f78ef08d8e57977938df3c230e6bcbc20abc7c1cc102207271684607250b15e8208edc24bd111f00c1e9da08919e84a415694a98720908c97579fa53705222ef1e98d18a3c108ffc4c6b4346381bf68e4a72a48ebfbe2db1237e53a5d04e7041f1b83e1f460791eb40251c8c6e0ef1f2738dc095191aef03bd4e3e6ba19b646061f6a7afc4a18d1878430b0729a311f148ddb8a90b36c47a754e09524117afbc624b6e0f9827a29a356939086b8fa683f961b8a85e1d2448c91430540e198a6d5523e2a52e2ef9de4601b253bc1c1191c3f5a2a4a355b47e6c911d6952ad64e29537a62e2128b24d1503c6e621be58c5310a97bc8c91cb08c5b7ae209644827ed5e94796e2128064611e584846bda1531ad0d2f5524ef0f896d46d638c7db9de64b6c24c714eda72c96dd890418d3dfe084a2f35c7c0b0fe58379ee65d92d4da2a1787c7d0f85a7798d183e23094da1be594e6b929b7667b815257d236a552ffccfdadb64854c6b40d6781117b422bbc957e168609454dc0aa184a31cf2f463763e2791db9085de150b079620e4f0c4b70b094dbb15f9494e95152308d6e03cb80d9515374963)))
(br 112
(br 99
(k 9 15 0x8c56568789c27bde328cb7bef4290c452194c4bb5694fed08e637bc3c2527a529d2e0be19b64aa6c88232a9375c65059f1050c5420ca698b7b76725d9646d26be525437052c8ab77fd49526beb046d99536935f989bfbcb50292b76720dd9437209bbc4656f42694e4b220c5864b5a6ef5903c8623034524e37bba5150552a05855434a02da72a05b68aab3ae1181ca51b80f6ad3834526a9baf9bd64b88d82b51de11e7a81a271de6f707a30c49a118f53f7ecb2f3eb4191f6a7690c9e1e6393c5c95529b8fb4153ed1de4e2d51c2a569491dd96942c15896291dd0f880e3a0dd5377834a765bd0060e230b4b1431594e469b6a11b77a84a95aeb841a750a8cf8aedb42688ef88b4430388ec4d330e9c1baa3c8ac86d3bd951aada5eca92afda539434611e7819bfb6b72dad21)
(br 84
(k 8 15 0x161a63cf5dd606e78bd4e5080f960ab2d64270382962a32f5529d82149c4b33cc7131d4f8209443b9daf6e162a4bd6fc7ed5d232878b5dea2fde74e6fad47d7e2568befd638e6cb1d42a9d7164ea21b7cb4313b4e2f2541c2e168cf1c6eb0c416032fc70e458e3978ba5cc72c4f89fb4c53a0f460a94a6236ad4842329ad05cb14eafc0a9092d3866070e45f5ca31494f7e0599453627ed1499e3e5962bf03852396d94e29b15f9fb452678e21afc5cdb4eb97c12e5bbccb430e5bf9e6efa7b74d1d4622741d42facb76eb1883a9a06d0998f23129e840410bf6d3842390d29c129083a8777858bb42edde108382575cb189aabfa12941)
(br 79
(k 8 15 0x199825a38989426d393043eaf5f69463bca3073128c1a4a00ad4a95bb05d4e46571472d4911929cc431250ca0216ad42a324bb0c5eb4e7d3113d7e1a5a8fe083112a393bd9e666b854bc5fa38721527686eba5c7e8c0d0f96a4a0969c1a635a0f83e33cf2fe9c53999463f776e9a3a83bc2a4a0f81a620f92a6837a932ed58272b24a8ea155a9640d3937d4e6adfb6e094e3116a9a5a53acd681a3702db433538a5340b2db74301d7a489436e860a8c82a07252844eda4ed0386e0d15952b4b40b0bbc121a5e2ef334d41)
(br 119
(k 6 10 0x659c80929310bbfda48af434e45236ab4b4bde9156976ada717691a529314704a722d024722d31430e57a178ca8a80e2f2d41)
(k 9 15 0x13acc4112503e64aea72055bbc943e128c8fa13929cac83e138a48d54754f02c1e02494cca72f3f88547da1525230a49e0069c0f2931355624a7b407a38520f33064bdf7a69bbc5e0c42a4e33179ed02a6fbb50439238bc4f3705e6e820b51c0ef391f138826e2093c37c72fa3031646219a6839754f0545a8211cb413aa9c8b255208b255a115192da23ac9040f4f3113c83960a81e67a451d2e6663854bc19ced1f4da30bf3121ac954330554a525298a689abd16a0d6868821de3f1bb1341c3674453760197df9a27f1b5054832226d0eb88e4d11df4393651f442f209485f86209b87dbb104de78e5f7e1c93b467764ed5d8dc7786e47071bacbbf7b89a0e30f672cbf5cdee0797276a7a83e1b89cc4defb37603c633acc70b2fdfa330c86169b87d1bac86e51e1a09869b8e5e87d862411b8623723bb09a165e07a1ef847312f8a68c33136986ab4236506546d91d70a5be3797ad0b218a68f89c6e128c44e23dee3e93b44f9d63f41889a733bc4f9da1367599cf92845e2d74720934779a218ef7135be37d723bb0e45eb392728486e2baa3eb048fac5578852b53343b717)))))
(br 121
(br 149
(k 7 11 0x6f6ec52edb253e0ad51c310d83656508696a42860344262da508ccbf472853c2b3d98aa8b29502eb55929d3c31952d01a29be218d385386b5332dd8e52a845ca60c96e621a165bbe758f23bca6563660a8c1918ecad48534310e83117299425636519ec1b2b330c45669ca9698e030d5c7a165af54c53ea9581b14d0a545c9c13a54acd953a5edc3a472141)
(br 104
(k 8 14 0x27680c1e322534cd15390c6e41b702c82af39211a27a1183d4e021f2d073421cd287c69c6c234ed28c3c05db9373b43d0f26c2e0f032104a2941104b46c519e8ab68108689a1601390423e5a0d96e0fb0534aa5a6b802fcc795e21697a2d9dbaa7b276b1f0c27e3879c84852db520a8424a11b6c21153d1346d212d2f4af4f31424e415eef62a0ca8213702c05869f45b52519e71d2a3c95e420fbd39276abc0e50abd3cdd3c82da10b148571d2a628ac2557858549b1fbd4127)
(br 144
(k 7 13 0x2137581c3c5e0e9b976661c872211998856231da90421a0e8acde543d05ccdb43305466562d77885b523a0fdb8fab5128165a8f89c3431069b9cac8622d0354236e08c4e4188a49cf5545da06ef82f155b267ae1e87a464eb7b504dcf3300e72270b15242466e9e4a84e370dcbc1f0703054660f968524e2e2556a4e5a96958fc44f392bc74b9b72141)
(k 9 16 0x947948b645e230c43a6e0e88c6534313d0846c92ac84b5212af4746ef34778dd976cfd35480e0aafd62169de068a4cf1cc4d91e831df250f93a398ea531c19e3e49898e11a3d4aa87221169536a2680cdc0f04e0e061991e7786e1e9394266210b0d0cc5bbbc010e879431fd27218aa8da798a09cc6545d8da796218e4b171cc54d8363a53a3dea08724f1df164d10e71cc43127a70744e2098c88cf4f2a91ea44f10ca74bdf31d1229e00ac97e336d9894263d393a394e9731d2fb7a65e8c44f5789e845927d38832e721b8b2da6d80d347913c6c173739a921c1165526388cbd1f3133c31168da787a1f525071a798e03412713c8207c591df3b5788591dfaa27965ec1de230f164c731368a8461067a8ef6eb2a4825ef23bb2d02c4d18a78b218a76a79b8c931231b18e8e0ef2a9e8363d4f06d6a824e2e0f57e368fa68622c8483fb62c87d42c9431bf470c46e6588f3cde223bb0b46e0f988d87ab536af69d3c0f0189f6a2bc2c6c4f5f8b43479371b4a50ca72f42ab22d47db4371d0554e4e82436e5a95218aca382a7a0c964d3578d99558e398815951d4d29c54d898aa8c93129ef50409208e42a2a904b421b6882010aac81801d7062872e3450f1c6eb59a767998a763952c7432a9884a1763ac878aa28754a7254127cb2a4b22392825364c7446a9889f1d7a219347352fc44713447df2422c9348fabb610b5431c70844f7a836e6ef069b6c71bd0996bda7079a9c21209227b7a3a29d05b41e84b6c910a8e43236f1f24cc2ae3d885a82626588f42208737b4e4e368e4b1470c4da9a37a9c12b))))
(br 82
(k 9 16 0xf26ef65ef5310f423d11b8aab17d1f41211b2f7a92b3e77beeb27a94c778926507244410aacab46c4aaf10a62a56b24c57bbc4d51f1344a662bd6ec2ad48fab254836b2bd5f25eb0c59cb1647ba6bdc556893c7d5aac8ca3dbd5e23e8f71ebc3e85972a8d3bc315de63978ef53779f5bd4595e8315eb469de3ec77812a3deb1c7e22a8e677cf929822464a846c96aac8fc71d7a9394bd2fd1b97b8e162c88fbbcbd7d1de0aa9ef1bb164bd27af71652abc4bc591645995490c4e46e389553c4f11cef1bdf2f49de4f156e4c44f2f16faef0fa53dce6f163cf92d4a7bdf759bbc3ecbbc778b24f568d87d2a9bec720deb37c24591fdee5ea37e943d24deef1bbb70472a249bbd225ece9897b42af2752a3729eeb9ea29a747792a1f14ad892baa32986823e9a6c59549bdbb1a72a532a83a9e0e0e44915951b1247a5fae5888249950f4d9491e506f4473f7ec96b8218af5422491ddac8151de2b119622c9e82ab1054951c720a4c504748423908c567a18a382a3d41dd62c8e4594715506778b25533c7a7)
(br 79
(k 8 12 0x11846925ea087a120cd347141dde56af4a51996f6a9a26928a5492696a7873521c87c57a5eec9c51c9e299e41a52be9e858b29a691a5d10d9a35fd2e38c9c75f30f644c364ecca94e52e383be444725bd4d2c45a2ef2851c7d010ad297223df117791e9425b70adea49892aa9256f45e21c98af51cc73f6836544906dea68e23d14bbbd353c823a5894f7ab51469a150e88e5a11c57bbc4f1b25a50f8ad4d95e928625a6ef5a8a97aa90d9511d6a41ad59)
(k 9 14 0x53151187a230918a463a0bff882e82075a6838aac5cb3f8d093b5e9e1f426a415a76af705f789463d4fe25bd2a78bd449298a94e572a5d8bea4551f6ed223e8a74a7b8e625283f5252b17442fc307d9ec1b51356a0aca8698f4eb2188254a2c9c8721f2081d4d379da1c839152b024df1c0924907778a50b29404a5290b2722b6956262aa04872521f250c4523a9e366ed57859cb2542b9e1373cbda717af75d6528bf4d95549641ba69048f7bbc4cf578dca55aaf6dc3957af75d3c295651c4f0565409bd4d2f7a0eef13482095342479dde1294b6a1c89415119ed3ac8aa3aa92f54a9e0d89a52588b23da5d12ecdc411343dbbc7da8e37a731c7330bca60f45e924d315044956eef0321bd6a69042654cf53987bc4a733d1c7a8462f29c7a8e905c8e0b9047e7687a0ef05a39821e548be38af4d135428e41ddeb21abfb65495bd077a9c374a25414bd59d73641552eef0e4dfbdde22df557a5fb76971eec7d4aaf495c73d17f2a14d54dd0df66971c4d60ded69897a11816ec5552ac88252acaf6b45e3a2694aad28404a5290f8d9fb4ad1edb8374a661793479ad034f2d)))))))))
(br 135
(br 156
(br 157
(k 8 14 0xbc4c731f7ffc8df7bc7d43dcdb63ff30ebbe64859fbcdedf3e62f06e5123efa0ef137e798ba470e3b3bc42f1db238baa19e618cba4e3e9b8752747de3bf2a355f45138982dfbc4d301a8e63592e87d4721f547a13898e477ddf0c67d38efaf1dd3043e9b9bc4e28fbe3a8f66a250799b63dc1f3cef17d0e486e36fa20a23dc5118a290cdb1448a3dc94d14db70949ac716e4a4e189449a8fbe18f645d365a24a68a69b6876e146dcc7104a245b72517938c61d371649251219351f78d683eb7c4de1aa98ea1f55dbe60deddecde23ebbe0f69e2bb7cc5d0eef873ab2a0a89e27d4dbde36e1eca67d45dde3be11cfaeabe819252690c3d93e98b249218669a3e97b18fa45374f21098ae836a23a36944864d47ad378b64b5218bd8cf64571d7)
(br 178
(k 8 14 0x1425b97eba4cbf36d2dd7f520e552d95d2fdecd76ca2ca821aea74997e6da299b2ba3a9c516547ee5f150a575c53bfa94f172bab735db22c8e754df0df5dec6edf129f55c4391ba4ca8b9249c454b950924e56efcc20ae8bb9eb7a96329c452d6e542fcc596c8fbae6ba9c41055174d74d33502aba454934c72a72a14f5cd9b950d4938d94f32f89d6e4a96ebe8dd5d2e5ee575c6e98d7a8a9377bcf305fbc7d3f5dd6cdfef11c4fc47e3bc4952eee8dd5da13543ccd57bbfc71b42977cf98e2fc654b7a16e849633f718dc45d9550add7a9b3bc40bcf700e37635eab718ce2b707ca1375ea3bc1d17a852a46549f4b7a153d70fd6f99beea63a89aaa545bfdb)
(br 101
(k 8 14 0xd43a390a89e1d212a4374f5de4f52dc3a42362df45526badf6cde6b7c7333789ae9e4ae89bc5642dd74c71decd335c8eb74f2ddb447538a72a3a034e4b71b345b206a9ce43242621ae67461a87462bab7a97510cd76d9b36e3e2335d6ebbcb76db1c6cdb54b1ccc535b83e33357516e7dd12c96f8ef65398edbbf166b695147d1194649470cc60dcab51f7c108f9ec3e8fa857421ad24eb818e8beab6dc229890f1c0f24d3b195a23ef101cc95bbf3632ddae1bb5d176c56a9cc4f38ea951)
(br 171
(k 8 14 0x143be128e4ad18e577f788591157d8c67bcfde218cbef78ef89e2990f6c25676ef10776d7cdf9b97e951c4c6392b4dcad50929a2bf3d7ea378ae87342711145f5a549c6fcc43f1de2878e6d9520fbe21ed297c5b4229888ab26d06aa218a2ef131db628917789288a6f43ad03525ad0c5c746dcb70eb2bbe255fae392a3dd3cc52bf118e57789bc4a37e8e2e98e8a1f9a886aba28a2928ba86689158e5e6f1346f8ba8d3ad5f16d133a2c7145f9e686e37c6cbe2df375d04e46388a8c5165463285d4be254b794d74ad5fa8eeeb8ba2289cc72a2ca544f371637e618d749945d1174e253c7a7)
(k 9 20 0x71569ae455fac8eabf6d2b42f592fcb20d7ea31bc8c6b743c71647b2f7a9473bea70943739d76313dd42ca9d8c71a5451bec6d35d950fde5135d6a8a4a368d8b2862297d698e59bf0bbbab564ca8de371d51ee77896e2e9149d6fa2f5b9379b5e567c84a2c8f90cd763978ef2dc7bed96e45639b7ba10edd8edd1149dfdfaee21b91c5dc71140d7bd79514463a28d9ae8618d74df511754a6f1b7452518eba5f5a0c6bd49c45139b91cde2db2b77cf79f721b48bbc49e2e8baebb77e5bb1c9d6d7092bbf7c4563af55bb192ac727a7231aede2ba3788fae784a3db70e4ebbe2e9bc5d453ae38ca0e49c45633ea6d0fae380fb64f1de23f1a9d70bbbc5bec7dd7d1fbca524a39f52948e527ef54a78bd4a9371ec8a8fbc463ae9ba9237a9eddf8ea5d176b1821633349db42e8f36f94f1e9c1f52cb78bd8fc413b6f5411c9589c9bfa6248eae8badf2ed325537bc7b3eade28b2a6f16f9b6de2ca9518d32db724a94a6d6325421de20da576cb7c75d175620a5c495143f31b36d8e4aa35a6bb546db19bc4dbae1294f1eb46f15d5482a256db916464efe3d39bc428d2866ba75c754df8fa5931c63b6f5572c9392e4923a67b559352ba0e83a6aeb2bfd4c44913dc4a55909c3e63aa469aa49e7adef35cd7d154bd98e370943739549396ea9bee68b1d52fc484432dd3c39db0349c1b1be399ae8da2091c3952e398952412393965bc139c8a67a378e9a0839a91536e62865483ca71b9ca79be4107a436e1093f051dd4212385dd3a73f7b6edc431edd4d10f654ea73ae3f15be3b1836593f30976c7ea5bab4c71cdda951a1)))))
(br 166
(br 178
(br 145
(k 7 11 0x1c4d90bc72432332d7e6227839664f2cc7535744f175a20550df8d9a543533dfba8c7d1031676fbf1b307c47b9f8e5a54b3378cf70d4b2be4c11eb7e8a32d645fa2932cfc5fb996ccb32286a4929bf51)
(k 9 17 0xb39d2cd62fa0f8a7ac4c7cd6d1f53a3e9ca28a7d5344d1b53910d145f23695e58fa1cb88b257826a935258c22ad5322a038d5950f9e69bc6fdf4152683edd65fad74733ac96acd79392d439593c96a9a4a8cc5eb9afb7c5ec369b29a4213decc73513d9c414a9b4374ffea2a6381d822b13cd4b3671aa0edf658ac4f675fa1aa548660b2d34824ca7ff539167be4c91cac18a2b38c11ee7e3964e18ee44f06cc88a9509abb479293da5c89552421e86bd8b34d60b2cacb367be2ea1f159b2ccb0d989969a278383e43165327a4f1e41c99248a84f1f0a86af23d3112b7ccdf232d5a2be57e9a5487a82b661f12cc85fc5ae3e83b180703345ecce9e68e3afdbde3387c52a4e6e9527c6cc3a87d718eb7dd8c7ee633f8d49c53ca91f1598862713c7aae3054b9c2b1f0f8eadf75da68aa445209247a4e3ed38a7962d59f666b44cb31ae7345523e54eadf7bdffe4b9609838e5c9bf664f639664e4610d82c622939a2bf4f638397ec1345823e18ee754da6234f7d7cd821bb1c8cb560af95fa69f50f8854b9116a4c4451e918561f1a708c9cb937632e57e3d4b925552ca7f160e887c4375f37e9f3dcb90dcb9952c5834efdcb93747b668235ee4df339320b66ca3687a93b677e3f160e8ec8c67b138f63dc2f278fa1b07d8cbf4f3732c9e7b8635493d666e318389c7a82c98c4f72b33703e992a7bc7de2ba304f88ea4db918d8efa2c4fa3a136d47db15c9f313d949d4c994155d41b32a566c79b1bc565524e8e53c5db3bf51))
(br 164
(br 174
(k 8 13 0x1448a269a2ba28a08f51041e230bbbbccc412e97b18a27518cad1f13303cea462e8fef51d4728ba632f4f14e2218ac4fbc946327ba9667d588b2b37de0f8ac9887ddb23391c4c61518c8c715ea5988afc5634e5e4e4ed6d8469a2ce759b7bd57c8c6752ccdb7d399d21185d63df22c98ccc394fa718c9e01af72f3707a872873fdc652cdd49afc4254105767623ed1a381e2f1449cb12b53c7159331742c512b67)
(br 198
(k 8 14 0x3446d688b2fcf656a3f3fe24ed369645db31bdfbc5d391ea2e87cce53c21ae841b33f12c959258cf89fc47d2c9f13f78f8b195a3e3b6bd47e69d6d9f88c99b3e2158e4235687c4ac3e292c74e598beec61f58ff989a752950ef98fa591ea7c435fde176cdb7fc57c9521f17f1632976d7a9b87cd6a5f359bf32d6a4ad3faaa4b5394f3e27f11f1dbd70f996a2f2d5b2fd67796a1a354e47cd556988ba6329dd459599c94e5e7c468ff13f88f528cf8ce9381d1995a4eba68aa4721895ba9b6a95109e33397ef7b67)
(br 144
(k 6 10 0x18c4a31a688a5e288de28aea229523a589f31147a6a8f8ac8468fa2722e94535f4756f30b272471ea1a93b4dc8fbc4474fbf264452f294ba5f1453971)
(br 192
(k 8 13 0x13bd4e6a938c659795f93a1c918ba862b1748623a72389c2b118cc33078c6474e4713ae55f2268de6343074978c6231750c632fa70e4b341272fcc68e0e219647dd51d411dba18ba9a085769f7388a22964e44122ba8629b3ac6d54acc05ae9bc8ab2bbc63175af553979b8b55ee2f727144ea5faf7470e4ea4cce87cff89663adf9f15adb94a68df16e983fbc3f62ebf518f74b27c475fe23190c4fb9c3eb453a97407511ca31914be9d3cb3278e205baa28153313ae9ec9de0b5167)
(k 9 14 0x6f15385e4ed736c5d4d18c8a861759f159d387d20a768c4e49c7d36d676a2f9d69f1d72759051c7c17b18862f0f3b2b26dde2297045db537898ff897e79d9d11e44e4eb631f88be7a839590e48b3ac5fbc46336eb9f10e4394110514b11ca8d98be2c659df31f4633e2bd4b921db88bafb66e3a8eb3adbe4a97f1de66f9a7378b6c233f16da79ee717486bbc635397af7378bf88f8eba789a590cd743e2271f76dd49dadb13a8b397c4d15497c564f88fc47e67e27c67a8fccdbae1f89f9ec8fc4f8bf883dd7ccea018dd475c5fb3cecc2f73e253cf30f89d43e2a3ae9e5f3377647c4b7dfa2eac57a9627e65ad496a7c43e2dbae4e3f55f3294c1be26c9f32cc757e27dbe6bdcb5d73f8a798a2755ee5f30f74f35facfb63ec2ecf50f75a9affccb56edf337779bf88d919cf3fc67a8feffc57e79de7a26a8d59ebfc47dfdf522e9044e0f77f73c93cb31051c72866cf3d45690d74fe6be61ee9ea9e6aab504ad2cbceb9f11f56a56ec8fa3e63a8f8af5be2269f4861f375be65f17f55f3fe21f36eef3db1e5b647175b64e1184d031f4eac67f73cbd9b8da1b4e4eb7e41479d6118ea41471ca27ea7bae9fdcba8221bcb6f5f78af9)))))
(br 101
(br 103
(k 7 13 0xceb71bc6b4fb8e00e5647b31d2d4ad5bb069d7212a38524653ab57266238fb185f1cd3e60fcd68fce749466bf32ff74d4376cf7c6bd6d3af89f4f887ced4ad5fd2ac966bfa92fc1b8183c36ce1299c9b639bbd8323f267165ed461a129049b1b119093bc66a33545)
(k 9 14 0x231643a0656adc3a36118561f032dc31dde4f1b9ea2f51c952390e93c0ca9056cc2b6b99f6d8e37620fb778021f377aef31054748418dbaa43e2a91ea688dcbfb74f08d7e5fa6edf6cad4de399852db94f8256198e434a76ef6b80e5ccf5364cef794ec7b15d2c54e9251b056253b7783574ad6d28c598f88edd82fa42c6648856263bf113c69f7c7ed4f1747d2131084163ace5ef0e57e1e2e53cda2188c745fe89890db8c66d0e7447dbf1a2c66db9c135d7f46ea304ca1f47c476e425688c340b0d8662c8dfe310c3e108940c591caef0e482367acd1067f4b7880ea3bdead2300c16331fc6dc6cdb599f32dc7adf962df31e8c7c45934dfbefc9fbd96b4c97ef9d18d52fdedb63e6ecae83e0faef07c7e252060f27783e63a7906dc39c1210020fb70cf04d47e346ea5fab4390b0e4cca914b2946da36d9c7eeb55d1aacd2a2864ca83766bf390231d152fccc63ca8c772bf0b5d1a3bc43e62fb311c6f362cc749e11a2dc88a31bf75046256311c66293106452bf457d18e663ed881a29256d4e42f45597b))
(br 80
(k 9 18 0xd15f8e27b95279327bb31c52a5c9e8b3b74310d3a9e63b7587c654f6b259afd441f0c92a863d1c53c635125566b3fe43e2598f8ef96f8ebf6f7839456a9bcea2eadc9d7124b193c5ec24e9b04869dbee59a54f7fbc7b115d43c955fd29f52d5822e6dcbf479e2219c71c955ce998e711d53c6fe8f789a21271e9c754c9eecc75b9114f64fbf29174a21286ec45127ce88a2c9e924bc875a2c93cb73d29d44b35fff917a9bf6e2b5fa229ecdf60df737d83fbc750f528477b1f5d6738ba3921964754fbde7d4c117ae3b4cc75fd1ef105ec67b28d68a224d88a2ea520df5c2117a9b755626ef63bd9f52957215ca8377fbc41c90d747551bde09546b44329fea627f307a8a5e3274c593e2c1391bd0c472193e742eb175ceb5f21f159a9c5e4337374badb4aef88a2f4f9ee53ae47bb337baccbc713e9fbe79acf44b76511c3e76f7e2e8bc9d31a294ede4ebdfe93ea1c81662378c837395925427b90e514a74eac9e96e8609d74c69e53accb7bf51bde0f8a88ba369bd14945fa293c8f3a11564924f2f1bd0eb44f17e9c90c4e1be8c7d3921e384921d68c7726ed18df7ebd41ca3a9ee75a38754f27693efedf788e2431249f4e288946d9d21d68eb7228d98eb7e523d453ca93a27d118822bf6d075a2ad0e6e43165265b4b91a83242ea56b8a28ad63094a32f4e94762ba1baddd53c751c9c51c5d1d4752eb29c6dd0c3921873627ed1ea9514538e48abac62f791574bfa31ab79ed641f19d2c4f6751cd986a6aaed38eb72549649d45bf51d9)
(br 171
(k 9 17 0x2089e689e9326f41374de72ea344e5c4210a5d4a921b7b29aa20ba9ae4323b78e2ad636d1ecc6b2264e4a73529cbc9d3c9b94e3dac5aa72b218c0c1f1c9b9a37217e99e966059bb1c5de33b702d9d0c59938241f6d0e564deec682ba6f12e8744eacdef3a83a59529ca88426d19d647126cda7145991aa45712b4da422b6310cda596f15ab2f6198bc251967514254e94e5e7a31875041d0dedc560eb3a1ae8521a8d8b229250f4e544c9042650ce3a83322094d98db36bf0752a6db975150de5e2e98d326e4718ce3ae1c8b956cf5195146653aff5574453783eea37eb9a845251150c7222ba90db8ba5130442c620938a243b71748658ac8eaa3ae4710c3d5d06d048e51c72b2b45d28d39a23aedcd972c118ce38f3cc2b18c8aba2e91ca24367be1765475bfa32b459baa395b8e2eb23eb8ba75377b17b5141b06c4e8a415d0e544eace621c58c354dba932a22098e6a58eb84574ad3895aa71baeef9174de31a64ea2555362d55d410fc5678ea9511d4a28e56569747523df9c68c0e9c514271c83a5f3d10e6fd728aea0db6d74471328b66db54a8b38ea1cae8528e275d5149d517b07)
(br 87
(k 9 18 0x19ef9b76e0f82c661b67086425663b6cc7d14aafcb74cd9ff91bd6e6aae5928a5cb253cb24932572d33d164faa22dcf887c56f3c428d9ef93cf1d7e99ad52ff449928e4ff9bde5cafc676a9ab2a0f7ddc737abfbb7c9eb83a266b7f6ccd34563bf667d4c12dd7e7d3e217ed84933d38f73666bee39be7bb3290854a63acc1b49208f574be2f62e94a4ab14531c079d1149546b45eac11d68cb76bcf10fa3df1c2b3e9ef4f7883729d624e37d8faa27908cf623621904cd7421248bbfb4a50ae9dbe1a589480e6e2c975f58c0d9792a1b390f4833af62766c14e3d38bac9950bc863db901efdbc14a18e4b3638fbbc4528e63a545db35fa08b7a74f7518e363292966ea2c9c9ba5fac94addb39d51fea3ea5443ad6eae5bc57e56ae4592b573fccb9dda72b52bbdc1bbf6f19d63194427450ad2a53ff32974463dd5cef70448ebde28d6af52b52ab9de21bdf8ef2555a218bee4712e92afa47a704760bee884715e3d388e59ad05efb73bdcad4aae7788ba37be91cb37e161f31f16e96e593885eb8ec17dd1115932a12a745d2fad1bc5d5923df8f70c77260ff913e7b9927d68afd722eaed3ea539f4a7b95fdef1f57e52de33cc1b3d85627751d4df9de431946d141c95a8d98f5)
(k 8 14 0xc71f10f88e2cf2a22d983a97476cc713257654b34aa7822431cac514a72e87c6fc324e5ecce4eaeca8eab72d6642f5db35dbfe4394c944924aac54ab24f363b5cb9b3074d4fa3ea95657e8921f1452cd3d2a3f36333567fcdef0b93de20ae4258c1e9ef2cc253c5d19d04932a1f4e5aab152ac8ba756d0db4e51976af7b1842a36f35ded14fa8363194494159288237621e932833a378c69e4104ab28a5e369643763165150eb4655c8ea9e6da09c8b4e66cde394e6d18cda599b3e25cab76c59319d427451f53af766525ca94d5953e967ae5983d53e74451bf1dae5e5b8ad0c4ae4a958269dcbaef1)))))))
(br 151
(br 178
(k 9 18 0x7f30777447b96d31c2afa3e8b2c7272cf799529bdb4536d9a1ce381de8a59bedf996368f8aa57b9526ddd65fca8d595be65cacd2a07ce404394aacd7cc74bf59cd8acbfa95fb7bc7ee36d997edf33ed9529e4a9949c3e21c8f8ef936a9bf5da368f8aa4b959b6f4cd39f6de77bffc87c55226cf89b5533e46088cf8aa49c6d54a792a1f8dfdf369edcf7354d56bcf917cf4cd3c1b32cd2bb63f1c7971836654bf797d4fc5bb7cefc3e259e99bafe27259a54aee765743690966cbde64d89b524f1f4376669e3ae97a208f6cc9e69e38a96629a289b521145366953edf32cf4f6c5c8a514b32556656824c9e94e8e4eea5c8da7d1f54e46063e89cc739210e4822e6a8d91de4f72cef7b64bf7c95599aa7c69cb927be592baa59bf1d763ae8cacb1749a3a9f98f890d3e08d5a72e664792194edf5ee2c89df787e74f7cf2c9709a7c69f04ac435380e4e538f574b25cbca4b19723e8c77222df966b9dee3bc4e9d6cccb7d096e67a8ca7535df41ca9914523e8183efc1cfdea93eae4592f5bb667ddee5cb5e7a8d812271c9644f046ba4d633e21f3b3a751)
(br 158
(k 8 13 0x390cf5233a3ba94e530c46c639f32f494339b390dc4a989b4e41b189b4ac599b847b23b7ccbd37d3cd8e7cd960efd9fde6caf4a65f31ba95d03ef79b5dbe0fb4f36fb5d75a7c849477efc705459248d98e5e5f343db6f11c5f3a9532a4844324b78cb5ecd9b25f39f2268ef2f504e415118e92b52ba8a3e9147d5491418a69147d8387c5fbe9c9b2cd8ffbd52a736daa59b5e7fa9f6454ff96cab4ad33cffbd1b51)
(br 162
(k 8 13 0x93960265c7d4c4d519d1f6415b2949b2b21b76421def6c8a72c593f118c8e7ccc50475698ba7e249634d0f987d4ce3dde87d4529bae7ef0e55221dffbde268ce7231a1ff91348a31a194e5be84e1b0f8b784aa27b0c42329c8a624a2797996d74316445294d6335c8a4908bae3f57e3b26a879e583665b1944f66231945374c289b48a4a4307c545351eb428d69f8964653ae58ca750f8ec8ea47151948cf9865ad08b5bb25f1cb194517d2a5d4f99887e27cc636fe68ba7e2df3e22898eb536cc5fbd3548742f7030d8a94d3305e06330deeb139587c4e4d936552d35d02d4dd43e6d96f87ceb4d9536f1d4fa071bc66391b7b95)
(k 9 16 0x2f9ab5b24f34aeab24b9dd2555ac666b26ce7880e1b08b3c4bc0d95836a61e7bdc4d5ea17bd6ef3d30bc63dd354f99f88fc5bd499de76660b4d7b5a2b4cf7ac96acaed85d6a882266cf75aa7cc5ea2896705341f136e0eccf11745d3a8bac1634d166bbb3a6319d40f9eeae93cd94fdefa75b32f89abba3ad99a6d97e6db974e3ab652a3e265a79de8c131a69b6d5073678259ff531334dd56e0ec97cc319bcf3bd0de3e2b0b93969af7171141ece6c8fdef43e6c15e9887a464e3eab51f7b89ad93753cef67a8ef3fab24723a93964636d4a825cb1749539313f798d36cc5d3f1268eacd3e67c69c2cf048c653ea54cd4d9f3310ea7cc3dd9ffb1ecf4b3234d254be6fdf664f3dbd90ca67b32b537b7963e89c6e22b3de978ca754a99adb257faa6897b32c8e57ccb31ce0b54f98da4f3db0e57cdfbecf644f3b9376b4b96ed9de8def8b356b1aa463174e6e43e2651edd74ca74ae4859392b51ca759b186259a95a92b927cc9d0e45dbe39a1f36f30e4bf7c5dfe232bfcab5f99fc4fcc5db36d15ac6fdfb60a48afb539659ab4ad31e985d95c91fbb4ee45f1b336cc79a3f36ddcef71a6ba2ea8d5ac63f31f17bfea59ab4a7c93e61f329db73dca932916f78ea523f36dd6e5a68df3dd98375d7ef3f107d946f89bd7f88ea31b2bf3548fcdb72cfe222a8853be2fc4377b2f897c5972f4cb3c91ecea2eca9b43f19ea3ea7c6e764cb0f9ef8df1d67a958924563174e48f7237d75ab2a3d8fabe87c47d45115443e29e228fef1d06c4e6f3d944ac7d22b188a5147adbdd7))))
(br 171
(br 146
(k 9 17 0x2f16ab687c4da2c8eb0384a952543b7ccc7fde325b74c4f36db89e1b8e86a1512b6df713cc9950e456dbbe484dd3f7add64d39534dbb8e5f12c96e27befa26668a54d10f5b47a8e21f1b74f3757220e99bad169bff34cfc96fae4a89486ccb3346dcb3b9275e22f11bbefab692a7ef593e260bf78fc74f1f5574cd6a9ab926693c6f8b5495c9391041f0ab697c744118ef1c9f1b731ff79a2b30040cb3638d98e66128549f4ccd4ab5474c71f687c6fbb77ae95ada4a9f8acd2807650e22a6aa78e6b683e36e4f163fef5d994500eb94513ccb9d4a9c87decb3208c5e8a016371d66e9f96be587925df33023b93f2d73041d7898faaba1189c2313de91955a957de36a543c713f7d695b6e4a69974dbaa420895a6ab29c45e2156aae84a956d4305472b22e8e5923f12ceaa08bc45e2c95ee7de0f1749534ad8c956a886b7cd0e5ab7e4abc8c90875504952532f34d5bf6531c12a18da35bee20a577c908721f094bccb270748d14699f163eaae8ba39073aa56b2de134cc42450977cbc4ddd3035ad66acbf32fba94797e62eb357e7e3aa5fb35171c310954a6bb2e7564251ca78bdeba99134858c5ba7afcfc514f88bc4ba27b75942e90978d29927e632fefcdb351)
(br 96
(k 9 17 0x3d0087a121f79eb693b4744ed1d3916ebf3d1b63a2ef5f98fed2fc4ed058ea99c8cf4415196bf6d13b6cc74846652254544ed0ab6874624233372f997efc4de27e2a60e8c4be2d10754d788da1e2087462436e3f14aa85721adfea831b3076ff046c090848c0e064842c1d2fbb571cddfae5faf10302cbf5e2970c75d779aa35778e398f2e5f3d731db6bc4d7254121d21004092107676af1076f796faaa60575d425eca9aede75a5b8cabc443677c46c2f70aebb1c6d548b9d7378dbb1e7adef1b4790a8e908a1b72b71cb76f1bfd513b6fc1db35e26bae4cb63df999b839cb6f12f5bcf5c953ce397c47f1b7bef7bc012ef0f97e7a427ed2fbe3afdae6627a8f8864e36e669c4798a1a57e2bc745745d5ea945edb96fafbbcd515ab4e207c56ea425237cb2f5d8e2766cbb6e5b9aa2f5a5b909bb18ba59b6c711c966bb976e16fa3669b5e2369947e22f120aed99c463adc70fc465631e4e43f19da5e2bb662e9b6b75e641de0a8e41c01039b8ca3d2308c42166f72ce5c975e2118dc4f0bbf195664fd75de0e9340e15030950ba91b27982bae2696e177e38aff2ccc14a980265949a83a1a8f80f1d3d2dd7e5242ea6395b6ecb2dcd7cb7132c220ceb90b18ca6763a5410dbd6d28badb32d8efc4d16ab882b360c8a6b66514c931d4c1f8ef1c7d50bb966887cb73723ef11f8b54ddcb6f1c72dccdcbd7a12557a35c85b46545ad063def6e658f36e1ab6cdc8fbc45d3a92a422e8fab35175ee45e8e8526b8d485b45d32c5642620f5084ddaec745bf6f)
(br 101
(k 9 17 0x3a9747b5308431eef23958ea45084ce8e3395878fdba2453337788a1e4723114035d014ccdc19ae8f6a600c2aba5137dd73d410a38a241319ec6d3197747778da15caa993b4720749da5df3d6f7806bc574dc5ee59af68437208496b6dc56ced318c6bbf5c20ced2ed18d77af10d44a8e0f8948c51818d49da5de6505ae9ba28ef0844f393d85e2315118dd4f6523f6b77ba862797b1ec31fdabba20741d0331977eba5c1e6c15e21a8a51c6729879aec72345006ba5122845c77b37070fc4ac1f211a83aa62f8988759c315ce095a33d482e53b32846addf8e1888c74bf03edc15ad297056544de2df1778df5c9597639fbcd12ff6c8295345649e1d9dabc41d254c46a41bde2a41fd3310e909721ef4a9c857521f31d335d0291f211a842255100439648ef2e6a5745d4ad2a2815390e654bee07eef37d8e563aa0988a28a29473fd43bcde3bab2f6360e43e9e1c988363a0a8bbc1d1bbde27908cd74751ef06cc429597b153bdd8e6f74d8c1db0163ba862ca0faca282e07d175c5dc7632f)
(br 91
(k 9 15 0x1e4e2b90dd7aef40f198ba6efbc750854cc76fa114cfbc56620ad758e26d271c51c6e464e9c53217595b796eb30975d4cb70f9a6e64512c9b8f27128a9856df3d7758b299085423d976e5bc1f11a292aa62e99a41371e4ba53950a7a2e22554e846f1147c6f361b5bc3145299463137b99ea0944531270ea9b454c9b6de3e2984ede5637a397259145f783ab931042bb426e3ec77932138754c3714a08d1414a9ab728a6398f426f11143fae97b90641f378fbbf5d0746a4aa797a9d4179175c499265145d60a0b688263d08537e3adca8838a10eba80a048fb6e42c3aba990949e1d17da7484216970cae835a179175c54c0eee89f421a876e544150144a4e028484a3a1d5746ada824a8d45c85ae932da714507c165ca54a9db2871ccc1f1d54ea95445d6f0c52a59d2bd915646c992986a8a2289d04350d53c4f417911441c96392f66688f4837e1ef1b94c826b9ed0836fe2530c514fe27b72ba22b552a29de97f3ae219997aa1b9165433bd11674b3a5592f)
(k 9 17 0x4727799e769f784e2095988a1b7377eb918412b074dc7de23191153662fb4238ce84fbc5d199881e464a19d7b3b42b19d09f79bbcc43723bde25cf48efda20cc8412b6f1047aa7bdc45208820fa2d983dd1145bcc753a114c8a379b1147ebbe3f1d7b90c4de4c958bdf42313726c27b71f1364e094ad74f4b351153425fdea986f1f19cc514254aa85720adfa38fb26421377a849c9da6ef210a8fa099a6f512858ea64ab551c5cde88d177b8ef0ce4e54a783abd51074c429289b8b94d9b8de0e819593d4b94caf126d678e19e7a93243ae4e138847d041a9b88332294733482138de6cc718ca8bc41e7af7211c7ddfa28397aa931c650ed9afcc4a1371981229085b43aa612e57bbcb3346dc1f2f6d9959babdf364e1723e565bcdb683e5b8082b364d9598966b91d412847d352188e83d3c214ed0741e0e4a8a4c43123451b0746e07ea421188ea78624f3d0dc3d98cd8dfa62b410a57a1a98a297846272cd36fb44d89f976ede25e22eebdef378866312cc8edcbc45dd725174de226b944de31944945d111b4bc459e894cdfafbdf7581ef3c4d1df1676fbc4455e229882c95d05514b351d708b6660cd9673c44722df86e5fa2af11f9adc28d9af1d71f666af4c15eb4edc60efef126d788d1b322ebef71de26e78982bc4412f574bd5132d175c33a2df838621594c757b4c9666a959c575042fcc6cc412cd7e6a2ccac75654441328740f0ed6a6c359514efd146c171159c6e1777c22ef9bef15f97ad15faf11047545d72f9d)))))
(br 141
(br 158
(k 7 14 0xd41d0d5b46229a7ea86a530f29c5453278d84f353316495c90e29b0f8ef1d12cc9e6e208b2b36f15ef31278daf1254b203977988a7394f10c9e37aa2ca540e7f6e893b4dd0c5e1c93c6ccd742dce5f9862590f1649da1ea63aade0bcc45d4d19cbabc4689c9fc45eb37a1a88d4a5d0397ade2754337897e5a288a3f36a9147e69f4e5e8393b42f1de2b2451f983c8b664f1b51)
(br 170
(k 7 13 0xd52c8ea51b3177345d0bba2624f0cdb7242b53c5159b7344cd7e66eb45eecd6a7ccbe2451ba5d9ea238e53c9eab26aab514f89b4388a2b3aa7b1051778e588a5a9a3fbd92ba2ca8a69bad50fcf35ab6e68da9a6a168d9af10cc5137def17cc7b96ef3bc46aae9bcfa85e2ba45164dfde2bdea36611d049a6486656ba671e75654d171bd)
(br 178
(k 7 13 0x2cd96cd1b47e2c1d366b54fa866afdcbbde66b441398c9fa2334bac62c9393cf8e5cf71d43545289496add32c757e3a2d513f344d1ce08a57e25f1cd60af67a822e0af4fa9824d9ee3bcd160af4c15e8f517e865c13ea29b302a7a38a09149c6327bb8a79799abd34471c1b31bdf0827d4fc5fbcfe6304fad99f8e987c57ade3961f14db2f343e3ab6e7ef6eb54959ee5e916f7851b32967)
(k 9 17 0x1eccb544735505d42b0f8def2f889a594d8acf899993aaba09ff486ebb4522cdef164c6661f13a8787c754e47efb3175661aa784ab27c54426f24f89a3fc44f28992395dfde2e965f8a29325d1fe53cb27f9453e222b68f31d5aa6f0f9879b54950f8ac99ae86a95b18cb3e2b2a23f11a8d55dcb17535174c2ce699b6659a648a5936e0cf12859668b057abe49b5eaf72845da2956e5af51c56e59b89ebd672f7992ea6f9229c8c65d7de198e46d5d28d093cd661c914f89b4cb609f32ce84545118ca37bc5122928b222229c918bb45225726f78c6451132494b3609c988395d1f9a8996c69b4e50815adcd2842e22a6e0af4bd0ad7a3a4bd9de2f75e8b97a8e0e6f59f7b8a1c9137057b3d4d535592622291d38ef17459209358c5d29e5ab2c412649e620ed155ee0a88e9c9c5d4c97a8b8ba456717ac6b3279b978e2347045127a6cd83d45d22eef0f9a783d49e9c45288bd4122938bdbde6f6637be1f8d99aa59e6ef70f99f887cc3923989373592d5a73f99f8cf50db4e5e9347cc45c1b31b2cc56acc8c1cac98d66622ca6851b3bdcd6495a3e67e3ab3c4bd3f11e61648c6d319893463a1114453e26dad002f633545f983c2ca6a2d9e988a7e22c8294f2f8ac97c5147a94a3ccf8accda049fc6cd7a6ddee7f12f8de9b428ac8b28a278a2b33a46d2ceeb3e33d43e2d52b4ccea6aa64e429c7a9986faac62c9f8a2a1e5db9822c8b8a1c15e9391c3e621dee997ac1238c95ee3732c3bd1e7a8bdd532d7a996106f596bdc9c7b0f9af7548a6e5e5e97b875167557b8b966ad509b8def88a9eafde06e87242f8945649f422ed6ea9fc5bdc3722a1e5dbef1))))
(br 146
(br 101
(k 9 15 0x7cc1152dc6c5f8f90b685321304d41f10a3839215efb74f1a266159046c332786484c45333897bd6b9211d3442b5efdde5983e1bbde276e8acd7883e1b210ddebb439bdeadd10e71cccc47da1086e6c230d9a2676e394f0f89369534f1cddd13308d7dcb733bde4da55660f8074578ac8720c676af119459fca2ef1f1d6e6f7972594b8793e26ef1f5cd69982a423aba008741d00ac8021d1925441d13934d666699746e435336dcd368808955ea4139c903c29030d94c0f9c9736e4213c7c523335751fbf2433369c842520facd2a28cb5b894cc192f0648ca5ad2b4193efc1324c47dbd6198fbd755ab73e212ab6e4845e264df36f8945d18ebb4cc4a3f13ef12a0e581e4137c29c733c10cc836ead2b0841e12aca4b18ba15998cb6660b1d360dbef2d44a079f163d68bc4fcefd641f15ef5913b506cc74639290514210840b07999723964e68941eb3e28256236351)
(br 80
(k 9 17 0x6d07aacb1f346613c4e0e89df583a1ea54da733b57892a7f3fd2188e4faea8179f5be2391b44e22427e912998726d0e54c1f1b57782a36866ef0a804156ef1d056dd3ef787f5d519ff3354677c410a1def35496b574d11aa54391ea98352ccf6dd3c3947750c48e3691cb216678ced1ea21964532c9c91f1c31dde2993b7825110f99a2bc6e55a528945d4a9cac80e25470843ae09e8a4629e038bc495258c6d2e8ba7ac5d6f8e901207ccdef0249252166986c0d6392d68ba38d68e86fd317ab7f1cbc5dbf124635ea12eef4c92a2a297452a2ee3b88c6c7266cc4efa1e93c71255fb68b9212983e6aea7cc9e6350f94a3f15d3e85d1f597d62e9b4347e229750ba7c46a4f962e9a236a54f5ef71b4ea0f8c52a725ef1b9da4aa947993b56607a7a196aa518c1e5e5a8eafd6578a289e2514a5d2646c727c564291c85dad25632f7914451b0c62bad14928ba738e0e5f784a971db351)
(br 178
(k 9 15 0x278d6941ea27304d1cb03a7b68393e2219074439950867c52a4a8c537a2bdc154a8a5314ae882a436d1ea2088265854f8ac8823d6d4a938da659b4e49ee951d3441d0a9f1b74f3441d345f7a844f964ed1c83e36159049cc421e096ba62b66ba0a82abdd2a25504c4368e91ea208b94111f35b52a4e01d4cb7699a6d11f01d6e36824a8a51ecc15658bb5fb9677cccb1d13dcd51c3e2cdb74f750f887cea0f8ae9c81e86036ba0ef431bced59872a54f1327d57bc524e0e4d9b52ab332d9ad5991c4db4a2a0f8e887c5a3aa6882adb3275194534a628a3f36880f21159f11749ef82fbc2e927340ef43177f48bafd4da39c12d45ddd0e4db9a2ee996faf72218975454d56892a734268adcdddf0db7bcdf27db8da39b9cd32daa6adce98da5da294be0989aad33445d227c15ea10f35aed50dd7a9aa5ddf206688f8b4f2c992e92a9207ab4574da86560ec61f4357ef4f01d14f884a7f91483b1982b5b351)
(br 87
(br 164
(k 8 14 0x1aa08b69aafa20ba8da35a50d486451d61a8789eb7c4757e24cee8fc5bb8231e98a6430788639453e21cefcf706343216a87a51331c4c639455fa1f11ab54c910b543e3fe7741e93d74714517566945122be9a2b3278f4a2457514cb264a0b6def02cd52b0f8564528ced11566bbc513a878b2d133970fac6750954475332646a4945291240f31a88928a6a9328a8631978ba5125ad)
(k 9 18 0x4ab54ad63378caa256ae4c76f2b58c1b51fe62890c330d5446c5efb449257546663b798c1b51bde2787c4a5c759a892ade639b58c94d512654e465375447e63332755049eea1586c64ef99c6893db872412895def04ac6753789ea2fcc472656ede2493d8c631397bd3d443c4f2180b31a1945768163d28def11e5c6306d46b48459bf12dff78867c4391b8025e12938a24f1bdf0f89b47995a430f8e0973a33c4fde21b381e27df11c79e396e0defdfa28a21f11d70463c9df04bbe9e36e18ceafd40a5c9ce98ea391d473fd45eabe465568499add9e78e68914ea51bf331ea4f12ddbebf63a2966352116e2b1131f779f4ccbf1f8e3ea89ec72df7da60d89cbda66b8c99278798ed3a5ff213d663f7dd9e23a9474c5122efcf718cea0f094ebaa08a64bf75331f88dacdc91f665728a17ae38eba66acf11777d769f53254a5be69728a1a909a2b90f9998faa68a95c43d5c905b4997d0d49e45324f5d47d51bde0f5116e4dfc10cc431e62e924d5512b6f836a78e3f16fd9cb8c66d2ddd47551290f88378e23b5d8c634534c366392a8d69f3174ea6306c4f1c9082241330ac72ea6f0ad8c3931cacc6a2bb43d20886420dea886662eaddbc6aa0ba86ae9dbb1946f78da7529a1))
(br 164
(k 9 17 0xc86e4233158324e159483a2bbde068bb5049e47174b24f330646a4e105747c441f1b46e3a0f9a8270f8883e16369aff90dc8e0f9386a9e07c441f0b1aff99ce07c44fa3503e220fbe88a6bfe4370fafd5da158b24f1f07c6a4f7bc0eaccb86e3c8f9049e52722c9b4de3e97b83c65de62e9ab9abd437d76309c39b3e4688fbeb1f886a2a18ba5102441396d1a2862e9bce4a2b23a97415bad98eada1c945649c4f5337fcab574477528a793b41e3aff90433de7387a209caed176b43d0f8bc9aa824fbde1d5049e52c6fbc6318c7c4c96d2ccf717475411753c6490b68ea31afd275da3a974cd6d14c824f7bc7529a10742f21deb0f7886fce79886d519848ea253e23a87a2b632706aea1aae83a3abf3084ba7c58c752ee3a78a2389971c2521b1a28352e8868b8e52ab422d29f6f7bf31748a219a9f1592942f5d03dd47d392885e251650d16cc392c84a435d116fc034f6d150d55d0837fef78ca5220d6b18019beeb2b486ba41e9e3a974474b8825272da069b45d1b506f78495dad104a49c6d3e97686a410d7fcdef0e4ba41970849219ad10c757e24ed13a78943e37e41294507)
(k 8 15 0x5c8274c12ea8fc74daefccad2e9be9e0f32e938fe782676990d171cad31daec6375d49da215d4f26514f88e22498ed7c95d9506a8a108e46a9e139e9325d436d304471eba8da9939324412190ae83a215103bd74da7d28a2d987a10b683d6ea096e8e4e238f4dfb74f09e256820f86ce47159a54da1cac84127bef7bcd36ef06d3cc96d305a64e421c8b239c730747544102ab38e2796744cd745d3056eda124ac9cd5596f0babd44124958426acf7356f78ea53a62eadc63ae95ebb19fe452238a53cb26351a1))))))
(br 101
(br 181
(k 9 15 0xa319d82fcc29ced5e206a543c4f0e8a4546fbf33044f59dbaf119d6e1e3651998df23add529e598a5b4a30d9f8864c7a9312ccd7b91d2113c361c98972291d18e360e8a83a72f206f778332131ce4c5f42778dd283672b2f631dbef6c1519bdc5490a1db946fde63e48934aca5bae582da5681ad1bd1cac97aa365b7c3e2c1c7073bdeddf58c3901c7c0e9b8a83dcdde1d97568d8c70769c86c2c020f59790455ec0b0a99aad1667c6dcb964cb993bf7dcb32e5925ce6eb997be7f564aa71c59b79eb7bcb35a9aeb77d6ef036729e4baa43954ba9940b0092988152b1d210b954def56eb87d5da27aa6f7ab6dc9e621caab71c1eadb1f436be4314a8f32a4ddb9beb2e663eb788b26397335a37bcd7338436f39c3de1b3198f3cc1c85856e4592543a7218908f9eb345967f12f5e4cbdbb937e84be6df955f20e4fa82bbc4a15cdef23197a23cb7ef5524f11f1b9beabc574ad31c1f21dbab4844f2094c5bcef0e6f6a54338fa09097346ea5b99abd2f7275d964f30cd666cc737ef41e6dfc99527987785e2df076dc7790c363f661f125c6fbe6f7d72f9b7d7886f71f1de167350c391bb7b90778466f7d7b909564c77e35aba0d8540b19ba8251b8386c5efa11acbd95b4a8a377958c6451f2769b91cbd6b911c676a533e97ab3305648a7b04a3ec605c8c3c77ef731c25470ccdcad299f42337dd62ed6ef114c63e076dc8c8e4ed371df3d4cb59829630e84a8bae3f136cf35b8e5983c4163104748abc41c5c9ef52b1c9b32d9aa4214dab5140b4d88b5ab212a6d66ad1d1b51)
(k 9 16 0x18839316ef228f8724537066fa609973cc6ab9d1298312f11f2383a7b2b0748c77ef713c5ecc14508f7ec721114a663bd97798d7888a293071c5f9f514af11175c7d971f63765ccb5ceb97d71f7b8386229914845b90914643307484a50c450e83af2318720242109f46e45310842a32228c4a4bc6f9897cc319b2fea59c2f158a54c1d18bd88b8217fbe64e89893bdb43a0f93d16dc6ca90c5ec1b9881ac6bc4190fa28564f3d12989da5ef1d31af13f33d8461e451dfbdc22df89ea931e38fb2e3191f5cc70d19da721528af107d157e87d4cb973448baec7dee0e198c48a862e946c76318e1e621ba78fa45215856cc747b452f19c292e94c799bc58ef61174df897cc539b6f136f4f7c9dabe63def12e74f04d16f8029e1b8e86a8b6e37fcccb32d82bc47d14f35a622e583e4dae836f259a093f46dc3cb3578966229f724f27e67c5a627ee8de23e3961f1b725479b07471cb9508f3bc5364a9363e471b96e463bc5e24ae39798e5bdc99ac79b1bdf07d97cc7c4fc744bda1152bafa64992ce2fce4aeca93c4f22f768e985d3f6436e9f10f8efdcebcf5))
(br 181
(k 9 15 0xd5a10cf2a7d599f365862dd6430ddb87cd82509786f7c4332c9c7b15b19969e31a54537ddb5e218af47dcb0f9b2ffc9b61150f2cdb69d08541b14484a13eea914c6dccb4d9bdd7a4aa84c477882312f2f46f7c9b549f4994f5ff26f731e7a9b686598d8b3dee3f19ea228d9b687fe4319ef6e599147ee3eccd3f19ea189788237bebc57683e2d39ea7b2cd14086ccc71c68d09a6cd3e7ae50ef8d1b3508b7d17d13d75ee4d36683e372b5d70c5436e6f766ef92b8f39c95286ddbebb5789f511418aeca996d132d6e8afa1c8ba7a68a39448b672e6b9667dc7074a64f2e4f47e28e60a08a13d2385e37a31410c51477872472cd04cb51a283ef725451a132454a32577ef4452391879bd10684471598899df5191ce907a9aa51bee3a5dae0f3d40ea883a394f2e542070a8ba62822f54d146c3577d3c5ce1da256aa09468a5e34578972b5d52cd7aa631d772cc7c12847c4b341b743de21150c6d598fc4db20d98db727d5e20e219148c2f0d8f766620d91c214318d0454432cd44823da129)
(br 196
(k 9 16 0x9e22299b6796306848e2f523e59972fbc43e27e21f1d514d9ad59e2056e74cb309e7c4fc47e3fc72c7ea6fd31f88fc72daad1de33a4bd119422f47ae8ef12e4799be4f222a7845b9cd378bf1cb432cc9e699a3bc6f44f15378a6cc44f228a48c6edc60ef16983d953e98c9faa369f119d83ba6e8f88a84aef1d107ce549e736079aed0eab4cb34dbfaa84f88fab31f452cfba6235654539b6ede87c542de20f766ee88259958dc8e4f072a4f23eb77350c3e22ecd97e5e38cdb9279f78badd326549e698cdb68423cef1993ccacc407cf325778de9bc56e15a3918c727085b4460f56088e41a13114d3cc0acaef1bd1de4d8824fa10c72cc7bd2f26c63a0d0882b9bd1bdf1bf2ab319267951ed6e1509fa247667cc6898d5231e989fbf922edc9a2d5b719c5dd5c7a10a772de6649e5523d94d7e96ea9ff37bcd5972dc7c4df295dfde37a50ae5bc43e2cd070f8aa4a95ce69a6fc50c9913ee4bf2f5c1486cce3ce3b5f440f3c79e636b746e9ca7a9996beadd2f54f3374fa9f8ef85d1ee3ea3f8e596faeddcd1aba2fc5f46ae39aa7e3961f365e68a6cdbd9b2a4cd791e6f654cb608f241d131f741ead37e3666aa7e9f8b34cd4f0f88c6bdcd05654fc77c9e24f73c8ba7d52a7c5a60fab449ccb6327e6ebdcaf1)
(br 191
(k 9 16 0x1726ad08a23e8351c8a625fb5ef4bf1048b7bc50dbff9374fa8832ebc46be887231473453c3e66f510f9ad4de8269adca1d753354a2470ba411f3fc9384e5647bd1048e2a2e9448e45313448e45231dfbdc63bd827532fd3cde2a2475e25f8a139de2474dea85f3396d89d788b91e6c1bd65a28539b32d1c5122cb83e50a3df87d49722df314c8b526318d1d788d15eaf125f546345d71f62e4fa8637bc52de222cb84127144ac9e4aa3e38d19da3ebf31f754397b2f5968bafbdc1ca14a89c625eaa44ea631af462821886eb5390c4723a18d4a789ebd118c514bc3e6dd2f58c291513b4e47d4c8abf30c40718862122fc7462724c8aced265965adbb1af10c40318b18bc44a8cced05c565fa54749e317d673aa17e3a721a8c86a7d310f25ccb5eeb8999bc75f9987229066f44631454309c3a0f8a4d435054f2291d36939432b331432cc1d151f983b7eb3356e6f42b1a98a084dced27284c43113d9a881dde23789c83cbd1db734463529e1c86ac1bd07783c8cb731451b)
(k 9 16 0xd4a2450da6a391e9442547a1174b35fa393bd14c4319b51c544f3fbb04de27cd1cdd31df544391ea9942531f5446abf12f5739a9547254468a3bf7b842391b8d52f1391b8c53c373eae5442900cdc6f16f2325c7d142f9bf4ba38721ca789ea20fb2c1f5e28a2fd334faa5c9de528e3ec6ba9972a27f71f34725dae6393a2ef7070fa88ab70d578aed0765c5315ef118d2af24a9823a278752aba4a8fab71d3d2a4da299bc74d4951aa2908ceb71bcfab70df05327cca15bb07fb86b926ef4c952fb6645312fc7d6e9f519d8e22db96ebc57686eb7354fcf1c5e245d7de235576f78c839211a842637de658387b4204918541531294313639312f406b31d2cdaada2f4e41d139aa99422e42a7232874c778af7a78464daa4a119e398874de25cea9393d441089e768720e5bafc8cbd3d8526a2131451b254351b8f54c634a8ba3a37854c50cb90547d4bf63aed0d573bc4e4de25dabde3a0fd4a797a39119b63531452f)))))))))))
(br 138
(br 123
(br 112
(k 8 14 0x5cab6f462128e439512a8f83bd7a27473bacacdd666128e47e7a8315687aea128e4adb1231d58667bac4e9e8e424928e48c77ef7132376ef07ef9a2b9b7094ba2e4f35c9581e0b0a40256198845cc4ad4c8838a1ece93ac531265789bbc1e1aee337c8a46e0656a6d3bc162e4d996dc651495ec8a8de176195ba22b45cdef50c188543c07de8192abd1246a2a56989593a158bc40c542115de8c4dc4f9df2b6f49d6df31376a758a998ad12a895458928e5248e9c210185d4329d929264884e456ba95b4e9d412b0068210a4944dc2969d248c2b1f07)
(br 87
(k 8 17 0x2681c2b1081d0cdb2dd8b7a10cdc9d65f6621d4aef0855aa91bf5a210acbecc4317e38d98a39365bc58e863d330b46e33ac4d159b1eb46c66599c95a568d4fba74a53e21ab0c951bbd60b884dc19eef2a52a3602598845b8d9ae3842352543275627a314ccad1a8da0ba86e2b08447bdc7510a1872b318a921e212f1620a07978841c5d65d389275172925e211b6f0538da0ba8b40aecd0d74663e837432992714e6642b1f4cc24958423aced232e4cf7b89a370e45c391f1183c7782b9da0f0ad7ac733a703aa30b8dc3f3b4230f0719d666f7539bc5b7a211e393a12e2ac4ea21b3ad1b51)
(k 8 14 0xaa7265af401234319cba9a1a9366e335114c42a31343510d684883bbc3384867bbcd110a186751eef4175950492f0f2c40f2f15109bbc161f158bc370f9982a0ad89e9242cdf7ec98a2bbd2b4550d742f199826a569b8428610af42a82ea5884a661b95a563eeeb9ea0b82a56094541e3e26918ef0ac2a08af49a66096b48e9d45640dde9ae72539694e422482e1b10d6a8ec41cab4b335430ce2bad06a68f4431eaa842a30a6b4b79d41753149d0547a07c5505d44e838ea2a2339b39902a8626ec5341e5c558936a4752b76435248a97dc2f14eb6c536ccc16c8fbccc60d9ae419adb10dc72437aba198942523294fa1edc87a0d99d6de836269d4acbd62d128f806070d91d983e2ba9511d)))
(k 9 17 0x274ddd9648dfddece27433b35a4d8d97e3a6c51bbf659cd10851eb4c4089168c0c8d754ce0efa331a93246218b65f89b23cc3158882189b91766b4c903bcc7668d645e97afc56f52c960842a3b9147528a6bb7592c10627372ba5ca885511f1d666218b2d14432a864598cfa28a238e9c88a7d6518ddfb837cbfe2651159602621888e43cb0c6cca6a4391968e4c999a2c11dfbdcbd1348e3be7a8cd1bcc9fd592d1cb32eb4db6382e6f82862be65465ad686e45c12f590c56666b6eb4592b734fc467a259e4a8ba8625930da26adcb24e411966c731399914662334c664d15188782b2ea17aab4152f5930424af24854740f563a1934c75c8863e37def78864d1d46d78b5586219998ae8751d48c8e370704aba65b076c9963e6a1992ad4ca94ea3657a78866bc4a307ef159b1c2326af76cbd14ad22b4592689c8b29aa38a2c8cc689a2c53399379c8b21799a29bac4559e6a8ce8bd4a9323a2cee417e3e098ae9327526514bd63ae8babd64a8e692a3a924ad51bd2f71df88bab9251d4313e2304f8a2a5459bd33a77d))
(br 137
(br 123
(br 118
(k 8 11 0x5e97a697a7a5e88472822682f5ea2e3157a824e1c831cf4137104461080cbf1e8cde22bce4bd41270e44127315bbd7a8b8d9b3154824f4e5e87af63ab667ab0c3d50abc0f3cd1eec90e3a98d93908419109ca98f47e621074e54e62b1cbd04c535c6f90e3eca1cc841d92f453d96798a62e7af92717b934dcde2af09c9b9ebd4d35f106a9b9e2c89f140f628e7671cc5314d75f541ba68d34d0104e218a8b764d7bd4137788cc7d9366f74435d0c0e3a9645764552321ad)
(br 112
(k 8 15 0x493707a4e37df5f88675d72b4934e66b4c3e8b8defc218927376a71c546d5c5d7a12d415019460e6e218ddeea4e109bc454df7c33c54defc3ddf87bdea648f51f8ef3c3324157b377d69f8e795ba6529327b15dfa7264adc906732b51ec9f4e249b8727516e18a87acda10e2a3412b524c9569ed541f5f649d126ec4edf9b89e77e20ab4d949dfa70d925411e8dcc5042861fd9716a9a253ecb4eb41b8e76417bb62a4ebde8be4393ab175c24ef8aa25d71c74e9c27d3df918ea2853cc5413913ff789e41bd02a9e16af505c4c529d769e5d9765e317669dbe833233d7e824ca7ea97a1127a97b4ec567aece4d525495e226578932a3249385ecf3a8aa4939d7af)
(br 91
(k 8 14 0xa88c232798e1193bedbb284cdbb055abae057372414de25ee5f81a2a9e5fa986e629384e0d07490dd04bc27d08c4532314c54f4c75a87a31d9074639e0f6959211e6dd908fb58a1f11531c3200e6a68374d0aa09b25783464d9508098a2366e883a27410544642a629a84d43718f42a641a375124c5d92cd87be2f8ddb375c3e27d3673421049761b279da0d8bf74e38c3d70871c750bca76a62882eb8e6389eed788aa3513cb4410888477641c6c8f09f1084d43e208f98a6bc73c41299ef1c43d43091af3d421c31b2227d3e61e925788e8a9a2179d455d7cf27ab0c3d332f787484c7d5d913c93775e2a9a27a7ed2d124aa12085547a4e08524863a46108341d172f78f4fa5d8ea980a0ed1d490434e19e39be17d7433199)
(k 9 15 0x128dc55a51045f32248dc24416ef0bd3c540aa0882d7c503a55df0c71c17deebdd85ebb156941e957647cf240ea08def69c9c2f05f32825505de3e4848d7d5154d331247a7ef41186bd419d0bc1b17a49a683765d8bf3c2b08976b5287f79fd6f49bd5fda698ac0cd315a6c5534b4412489241d9104a78eb50540e2497e78532f0d46c4b76420247dfa22f111abd42028a8083edde1d21350ce620d8bd5ab25783c2f10f365a203a65ef66e28669de3a6a9e28494672d06c5a264041b21d91181da151b31350435ab2860c8d9b934f354202110fdace6200accc529ab71cbc1d629b94e37579587d662d1089a8d83a2b6a862cdad0de8cccbde15bd85635d50c6b42ba32d4d26415108e8be62b05c74854c114d0622a69a64850cf45fb3c5ef2719e39898ebc4ddeb300e4e330c47782a3301c7d9377d7821299386c5e2af0df666c1b1380e987b43bc351b2f4cc5e2af6c95f9a53a6cf45351de93e283616d394e07212cc376501c37a6a7094377a4e560f8dc99568d4cc9da37266bc3728d337bc1c9c534c89c6c9b699682a07211d4175))))
(br 125
(br 99
(k 7 11 0x29c4e10b14e45f1a10131cc75edd98f8a63b269cd564e7859927a0586c5500ba21d471864ec5538639e1653abcf4e6641b89eed4e074462f1c705eaa4f762f1c531d934e119aa4f9e16ba1398aaf679f532401995504e62afc333da6af3d45)
(br 87
(k 8 16 0x392987e29b4259166a4bb67dc8c75531cf6c4b15480e9d2e714a9cfa3142a917139438ea6356f1bc7a3477c6d6f13449db7ae2ae38c7cd1f1345ae8e432a94f3cbb6b99f8f6266b1e9ccf0ab8ebc43d714e664ff2a9284ce0f4045da2f1d10ee38de64d135471f8b440f8ce8ea5629a02e7263b34f664a93543750a7622c74cdbbb2671d0cc751816a608c042b618597cc02a31f2edae669a058cc671980a1d4810f3ef6867fc6a40dce6ed8b72dd3e2179437635004cd557462825f88e4c707abd8e29ee7b29939cbb59ef98bc55e2991f1daefc40fa3a927a9ae432bcbf3c2ee88739b76a7176bc71664530bc6a5742e83cf1d788ab5f33624c89aafa931734993db945)
(k 9 16 0x168f58c2d5d0040b0a95246af2532499af3d45114c92508d5e7a2a8f43d9e87a0212325547a4f4204686da31576465d9af9f5e7a2f10c327bba1559903e8a2a8f9822bc48c1129d79a27e23ad1a694653a1a90f44a36df1178abf142aaa68422d1bb1ec225ae8e7dc85d051b44a2988d56ec55c902227552f1ec9a6395664f6c4e4b55899c7ef7e258daae9fbe8cb10049d639f37de53a658e5e11f3cbc44d1747be38581b7e4663a65464cb6899068084734b12eda8a9523f354b8972224cff1264bb635e2adeac95e11178937446d0f79fa372318aaaf5db11543d0913d08c9fe23d976c56411a38a6397b10d75c4af1c88e4600376c93929b694211eec8cbbaf5514c462990c5f5e7b323217ccfc57686351f8a8d769b52cd36954195c98cc97b3d0c68608ea515c4bb1d49c151169c3d36ddb887e2ea11819a34d57e789a7b5194eeea43d1eca79e3558eeee411aa8a67bb53689b5362720cd541a5d2d59ca9a3156f4c910c736a6d151ec8c5daf590867a2769ca9d62aa00a841c1ca9d541a66a850c8c3d0e434543511c867a0bd54231c90cf6c4751150c3d369ce7845be6549547a026dbbaf9921)))
(br 121
(br 87
(k 9 17 0xc907bb2726cb24acd9c51040f37ce6ecbd6184bbfa6f615882d37b037b3aa6a3f16485dd10d8df659c64b6714d91e9c8ae8c5d34d5e3e3aa69b1cd3351bffc4c3cd7b0dd7c6b49eac5a3c9174721f30e46d86f61c8ae8c2115a6cd31b1bd6ecac872470f8e29a223917f88f515a1e7b1a2da2fd3e267fd42083cf44f89b47e3fc5788351c86b36c5433453cad68a383bc8e1d410d51764590f4352b5b445d90f0f9eaa39a26d168f4e44f13e2d9c511c826c9e8edd8b21d314568262a2d188a1aa08d9410dbbe450f1bf551c23fe92ed6c8fdf0ce45923904acd9638564517878824567c5cd05d361d10c8a9b15875f7815476718ed94715874d139d5af9918e2a3da0ab1d5ece4c932c7ad1736484370b84f5f3613b24a74d8d5d9015d09a015d56909ae12efbde98ba7b37791c5c74c764e28bc5b27f1219344dbe65699d1cc3d362e38d55d56ce8de99af2bb117af5c0ca6af50649e6bbf10469a4327ea8b85922ceb02c594717991140b2381a3345c71fd53c8e45bf7b08a171f3500caee3a18ba9a472b1948a0591c678e68994c945d909a459ce22aed5ef11533b2021a934c94537670dc390359e66234f1bc664ed199ba699e06ff145a3a9)
(k 9 16 0x8ca5a07d4c866a628544661876bcf457ff308ec4228a0c8d4a9134d945fe3fb4350dc4a364d5348bfcc268a86e431908c94af45fe20209aba3225b117532a311591f99fb46fb229dc8d34d1a84e7a3203cf44735251f9b65b4372e50c6d2d18ea69a0c94cd6a45311e841d218a976463358e8e118ed78474d9e9687a43346a4d4a91183fb66693a2cc8866d13c8a22929b764118688e25b9cd354f600cc98f4752b2422bd7ce646ccc81b47522bdb4371ae6dc8023da8c14bf00968d75fdc8f98ba0a0f834b6a44d0f88d47bcb44f9d14cafd5a9190346a6ca9987464a08c64199d14e995dade27c457a99aeafc31bec9ed08cd9913c0da3a91b59a66aa7fadc93aa9a1110320cecd08af509e9b2da0ae6cc87a1eec81a53cdb9064da36886467d47de4d0131daf43524231db2237b0bc4467d59265d50047b1f896d497cca67a25a109eda6c9e8233dcd99004993d12dce89c81e6df51d08d9d3b13555a1cd1dc9b21ef299c9be4f569ebe49a66a8dd5bb20ae857b92b219ca633cada6bbb25935cdfd9c9b19d18f3258de972d309e64d7b15d18d329b194aef7972374d34eb4013eb1d1723ea16d02b623ef0e4d6867464bd1f7884ba29eaec9a792174fbcbb7e6120544e127dfb26fa9f24334263aecc7239f11bf76c726df7ec84fd90768c3e20fecb26ec5447075778cf034faf01f338aec88f5f9b321395e15629f1354d7a3d928ccffc45362e6dc9e87de15d931c5663838fac7b7a0c9a6a75e6c8ad88531de3da387df7bcd9211686cac3539a128c7a3386a7bbb0e68f641d3e26c8f42115cdb92541))
(br 107
(k 9 15 0x1420a9f78c4bf230842731c7084476b4e18b4d526cdad884e6ef37c1aa727a1324b522ec97889e0d53d08a9b2649098742b1bd1bbf0c3e1386a9cc4636ef23bb2fc618a88eec5f83e837a6c89c3e2a23124c69c69b1f657a231555263622204a82491071c45b5a71b2a94105526c4c707b9987c46208043e4f763629c5ac5cd30c0d27bb2c5776a5396742008a9777a3141071cf5e262eba781e31434361601492ecbb628a88d14bc0f40562fb4bde821eb345a565d8f884a0dcd54d0845d905c7a1a2387c6f17250f41b6a2a1f12a94e561f05c948c6f31c6cc34cdd80d47cf2ec1bc7b117f9a23e3d3989c87cc331b35cbc15e6d39bc58e2f51ea5a8c4f994ffd73d8a62b788f9dd9fbc9eb9a6be285eb6a64e6e781633bbb911c2e0d8441d6a71590aa85647672d46195909f11af6a4537b0f4c1718ffc456364f963d3b0dbbcc7641f1bb699be0d85839a72fcda130d762a97e3e67c4150f995ece39ae3e61f3c7b5b14d)
(br 105
(k 8 13 0x1c53a4c85ce4a74e84a1084e0a720591d27641c331e8c7b14111c4e937a095c499085324124e4e682202d3d8e271b325724b765daa6740bcc97611a902f77727224aa41b08e39760394cde1bc73e66f8c32727a75a7ae078971f6423dd88211c7bdb13111c41b90660cfed378379262491cd8a68b93924836b1711f6842937dc2507b8f62a90848a93fc4589ce294e6f2b0d401ef8def34734cf3d169c872a71b9923)
(k 9 16 0xbca908cf45668bf787da8f42320394c94e40c9c8bb29928f68484d96984256538d31690b57651c7a1ca997666aece6e4d34e98e27268f4c753d9b1176724ea2d4989bc49eec3a73347a5eb25343e34fb21c88c5e0e8d8422f27bb062720a99a63939e6c8fd71d525ee9d8a494e648e674c9bb0e443b20bf252439991760f3d3d9094f89af3b625d8e6e49d114c6a5041794f9267d88b115ec8c84eb13d54a084d3674c57424d803a606cac3b8f62589053a0df3cbea4c45e217aecc44635e7464ce9ed089a3ed15907642f06484c6c467d48bb373109faf6b72725a8477653ecb3c2b13d8823109c98aa92f0ac443ed390ef0e9b2a1a91b0b1b3626ce49521be9d080872113d0ac220e8ac6c552574619e8825e069bccc4c51ecf12f1cd18b3c4689eaf1b50c6ecbd5a845c9cd29c7217ce938b1fe6279ecac7242511dda397ac313eed78ef8bc54e6c9788f87223dd98df89dd9334c4452f50713a2a1c98862468e30f7a97f76bc73c150e48c3e622eccef0e4342324844cf26415c9d93908472648e6ec94c4649cac74f1c20ab4bbb2589f3335789421e88a925892ec9421292765facef06a8e1ca789e833a50a757a1a6caec6ba612441cda74e81b1531ce6ec4f6f1cf31d771))))))
(br 140
(k 9 17 0xa45ee0a095a31512cec4c933d48bd2709b5e625adc8b51d1938e62a22ff6463bf166d687c5b2cda513433d109766d564cf6f852a71b98d884527114cd17d7af1174472ce680e317e38e0f8befc1f6383e8e37cfa97516762228c6a4cf2f7056222b4dbc4c9cf2f1a99d2a4bd337658a934a2a436622c6cc9e859423e385d621e998139e87a638e82089043531c6e82639a0e4ea82b12bc3666ca1071c3d2f12a8adcd31a737ec58a23e7accc85956e6892adc109c6639c70f49f3a0f67764a717d893a63d6e7b88924d2df788ce2f7a729c9cf894e3077c9c3e2c904bc00f3d04a203a49bb184e938208c5d49c6e364e97ef86e0398e78dfd337f656abc6cc679788e8a72b138eabc564394e81d8c5e22ddd684a7b15c96ecfad31d106c4e6f12693a376e09c6e5e4eb646f7cb1bf324c958ae41bad37cf4f1bdf4dbc57e0eb966f9e2994578d48337516465d962d28eb6a0ddd4331892866314dadc703c321e94822420b8bc71c170ceeb31e9ccca1042862a073710c223e1a84235431f7854f4cd2b7643df8aa7412f196af09a90bc4232d898f8a638df3c63e58fbca3b34e9e29c7531d8f65f787205d0c552f630e45e75b31509e43cb1bcc7b21090475b331af107578e8ea3aac4c7379e297d08c7d919d8ebc41c6ca08f4c7a75898e5e2a31dd5626c97d79398a33ecf642d19e38820786cd50c3d3ad298ea53446b9a31aa58f8aba31b4475d906c862fc7ad319979)
(br 139
(br 123
(br 87
(k 8 12 0x3e3765d927546a2754c9263a1eb9af963574596e214ce42f49288a67a6b9a229e39cb8e29aa68976ec20ba8cecd5dd90e4bb6209f3c45e2c7675d1a8bad13dc5a10eb8a1d5f9882493e2c62ee744e9ee293c5d74433e287b4a30d0df45d20bae3d38ea028ea2f6bcf11d4046f3a6aac43e2ea1ea97171c3d0b47ac59d0bc67c55d06a86149e93a0f8ea0baecd993c4c61f3371be249f1631d76c9e2cb6b8ebbeb7d1cd13cd7632dc43630124dd8a21790d8cb7b335d6fa3b22e8334175042296319a18ea1d1b082ea5d2fc7ad)
(br 147
(k 6 10 0xfc4fa739e2090c75c7c51d744d117cd9714be6fa3e9beb8aa71af33d6a04ce9c49d7d1d47d38ebe2e58bb7d0ca55d7c531c3e6cbd7b323)
(br 152
(k 9 15 0x17608b1c71056f3b96629f33158e68ceaf10bc1575d8e862fad1041520979e87211054bd74b720ceec9aab136cb71c9e974752dd91d704b101e21752b53ac65d28ec8522f10e5bef03c3918cbc0c9ca862183e7785e391b151d4750d4e8821b2d0713ac653ba9448d3c0da08bca71747362345d4d76897ec87b83420a45f5a14954b4659d29e840d144b4419d5e20e2085a9d1eba85a4111104ea360d978a875dee68d393a751b14c5d24ef97919387a56978dcad109a9bac561f0f4dc2131edc00eeb1d43c561f5d65da37430ea2137a18ba5efbf2cb53171c3ae38eb6a1c94675788431aba96a328cf4110badf30dc1120b3ce9c8cea23ab7ec838ea0f9c87265bde3aa9df98e265568795a42389f8b170d625387c6e2b084ea861e97e584175628394128ce8cf6a2c77f04f98fdf8ab10f9b170420baec8cf75b51ecea519d5e22a5898a21d6855d72f175d93643e2eb82b50e486519d231d)
(k 9 17 0x6cb343e37742034678eb73475f14d1a729c0bdda9cbcd4231c8fbcbca76299ac5d156ae9e976111c576721c8ccad37a75129d6e6d80c7e22eb7c735cbba115279885beb737c719e78e569429e27c43d7e7afb23f329cb5d71de0acf935c3e34f3cd7893a0103a213f31eadf326ddafb26bb7cdd6a588bafacad7529ffae3e5a187275054c70bd082f96074301d6e1f7ecd395865a1d68ca68ced39b8e26bd68334e63a9e84109ef7de0a8841d5e5e82014ac210f48ce46511084ad538a95a0b071bec7ad10b272d0d246bd0b154e350fd562ba7a11a886e568be855e1583a08aa5ef3908a487c41710d885e6a00ce4ba7a1ba985e390869d6292315d50424d8aec5da70f5230f4d1cd294cb4e3aa9eb4e20dc6c721c924bf17643d3f9ac686bcd90f8d8aec7dd10f4ea378d097e2af1c727275aa1096a5f966d8d501af05a7c4fe7ab8e1683c755b987ae865ed05e123e34a1e8b7559a73b26d9bc694689954a7a5b8e4b4f8b36ec65b1a12744363b36843ae393a751ee6f86c5e9dde231a745d2f1750f5f64071758e860f8ebb1cbf2c0ddb9763a9790f5c8eb4d72f996ae2bc47132ec8751771f643ab2af1070fcc7c75d6e1c8bf1f2c75174662eecb375c17ba8d15e2ba1e9c996678e1986c876f422890c2f21eb8632fc723c5193b260ef99627767fc8a5d95eebe6fcc5e23e6be6279b18e4c551d9305423a918bbb33c4c50b7047deb116e6873b26e288e524f898a56b176455231f99b27e2bdc750fcbc718cbc42d66d08ea9dcb1541d7523d1a74f))))
(br 124
(k 9 18 0x1af76c50f9e79c8625e0ab76c5679c8bc471973a8a0fbcc4e4f4244eaa8bbf115e35f44e554af599978e2f089ed89766b95ed73d630c67257b174514af0c72cbc71cc5a9cd1bad5431aa9887257b2f45155266054cb5c90952528e2a4c41f19e88a58a59dc98266dca781d4f0c4cc275ce6a398eb3533911cd74f29c74472793801d132f1d4ea13103a9e6cd8d99e856330c734ad4f2a54cd4af11b2c11e68ce9cddb9599b2af3644672060cb64cd31c91725490e694e66a3274532d4250b2dae60ef9735ec657a294f8e6794382054f71ecc35158c7426688f8f5a6c9bc7058f666282ea3a8ac331586e46173927492226b838bc492c6cc7460a09bf622080f638e11ec47de1ee0a7506cc9caf6e83d714cfb365d487a11b668c1bcea0872af0a99a2b284fd718cf466d38384f139e96a1a1e8c9769d52989c9b29d3369ca9b1111149eb3548d84fde222e888b525ee211904cf4f0547cb52b15ab1c71a95a9e66a09898e668ef0e38ed7c518efb623458faec5178dca86ec9e20eba39a0219e3d393c4ce53e3ad73ce4c52d5d5626588c634e220eb9a3ee0aa4054618cf12a6d4c5492f37699a7d2cccfaf55548095a53ab4c71c23b528482b1491b59)
(br 164
(k 8 12 0xc908f8e229bba88a22638dcb7368de7463ebd898f8a722de743162a74d76398f8b3d4e77586e11735d4331b51492220f89b7342f5cdc739a7059a3114ddd454d8889fc41f13f8e8ac8b2d76d0f8b5d168c5193926bc1f155b4921f1299bd49ce7813a2ba8cd459d174c736e6d38ca5333c31d70511c8aea6de488a11f5ec484e41c56e698b5258abcddb9bbd460d8845b1cd6d0bb826bd48ded753e69b99e920e4adc5cd114625f262aa679d887539318b962595dc743)
(br 150
(k 8 14 0xc61f8e3989b4591557cf6c23af1114f734dda1c90c5e1b01333f89f88671efb609ccf7c22db8664e1ca3ef1bb0ccde2fc44f55e2dfcd9d04e722f09c5e1ee6628ce5f884e335d1247e63dd3cf6f3c09ef9ef8bb7e25f3df2f15ea17be7b6cdeabc47b85dbf10f4dbbe4edb9e763a26fb6c5e3bc460ac9bc515d42f9ef978e899bb7625f336db4939f721c9a2c79eafe622803bd4cd335524e63be668a48722799c99b6dd87cd7c47f155db3f308a03525f103639fe2ab8e2f8b7ce5b6c40154946de2b266b2514db3a1c90ca333178a3bde519b5544936949397ccdbb79fae0ccf4db3130e74db079df317cce5b6c458b6cfe6028a1f1a30bf1c394911586296dcfdd)
(br 178
(k 8 14 0x33d7562db0da8ade26beddd801c5073af3c4925db14dea4c52edf88dfd1b19d0dc921caf718ba26bd499eda4e3a93bba54b47147a9ae0e9bb19be9e7b79a2df34bacf07bd885366dd2eccd3f1d110c74451c9794f171c6ddd9b6bb0fde63ab638e1898f36843694f6c5d6de08b34531ce8deac607a9cb69ae7519f176f342a9c974b1a16e982431fb94f37171c541bce83e3ab76668c6a1bbb71753a1f12ce6aee9c495d93b5666f9e218bc5dcf05d43762199ba20f3c5b1c7231b5665db1853a9270e71c4508baedda92ef1d746e98ea42f5de3bf13449da3d445126a4da4e3686e6dd76337b9d71f34c513c716a57658b4582cd5db38bb53c7db07)
(k 9 16 0x58a8cc76bdd85e2d158a54658e39eb045510f1f34b16d154639b7369c319c8ba63c319dd8639caa9b4393db1271aeaa05eabb68a2ab05656610f35b4550f49cdb422a1648a6dcf2a53a337456672228ddb976c1588eb5add59ef88a6d59d387a5bb1c3e22ed487c7373ce45ea51e7ce9be86124c656b6b1f343e2674e3d431e38aab10738f764f42465d9b61c93872b3370e51c7559b3e78633e2b3a736cfcc5db14e4cedcc3669bc7747511ec74567be689b4393ad187c4437e63ad88867533cd1d4de38b53ae518929d63f8e8b768cbb532b566cf9e7f11f528b0562ad0deccb1dddf1a36219e287c41f13917e2d1892fe26d2b4fe2c67c5bc41de6729eddd8555959ce8bb451467386388a716a75c510fa7468a77a2ba9bc5660f1bc714cc42346ed14e6dc2298cf8ace9cf9839c307be084533e6e399adb17c4fc4bba223d6e3ba83633115d4c7669c9b6879e2288e457533c6767e6aa445c7390bb8e878a33e8ca3278dbe6ce8f5066aa6bb193d71c63430e410ded0ce38d863d70aa738e5e0aca39a63ae8ce9c556d9b68e2ab6cf5d4cd538755566accdbbe1fbce5555a23e686739d5c7b1a131))))))
(br 103
(k 7 11 0xe437115d96207ad2fc7aadc93247a65d68b109004e4ad588c9e4c7444d357f88cfde27e782b12fd5b926584ebf27aef8cb37cf6bd1ab745643f32ce8b25628a0deb47a0b8dec43d56e687a9e237bfb3)
(k 7 12 0xabaf6218d987255a90cd05de47bb131d11ae636607c5f8a9b045d9cdbd4826969627346ad0e4ad65bc47138a5661aac56621956a4c44732c72372b597503da1589c8721cd4ac4c42505ca3bde8e5ab540b98d1adc9eaa767e59cac8722cd68726a0545c59a72b4328d6eb12c552625385d65540bac8d5a1589ca6b1867d119ff7812252914c6a62b114ac1a35945))))))))))⟩

set_option maxHeartbeats 4000000 in
theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H4 := by
  intro c hr hb p hp h111 h126 earlier h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  have edge : c 110 = true ∧ c 127 = false := earlier 0 (by decide)
  obtain ⟨F, hF, hc⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have closed : ClosedState 0 238 (0x101004000000000000000000000000000, 0xc4008000000000000000000000000000) := bundle0.1
    refine use ([(110, true), (127, false), (111, false), (126, false)] ++ [(120, true), (122, false), (128, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [edge.1, edge.2, h111, h126]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x410001005000040000000000000000000000, 0x1c4008000000000000000000000000000) := bundle0.2.1
    refine use ([(110, true), (127, false), (111, false), (126, false)] ++ [(120, true), (122, false), (128, false), (108, true), (136, true), (142, true), (90, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [edge.1, edge.2, h111, h126]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x410001005000000400000000000000000000, 0x1c4008000040000000000000000000000) := bundle0.2.2.1
    refine use ([(110, true), (127, false), (111, false), (126, false)] ++ [(120, true), (122, false), (128, false), (108, true), (136, true), (142, true), (90, false), (82, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [edge.1, edge.2, h111, h126]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x21106000000000000000000000000000, 0x101c4009400000000000000000000000000) := bundle0.2.2.2.1
    refine use ([(110, true), (127, false), (111, false), (126, false)] ++ [(120, true), (122, false), (128, false), (108, false), (106, false), (136, false), (116, true), (109, true), (125, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [edge.1, edge.2, h111, h126]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x1001106000000000000000000000000000, 0x103e4009400000000000000000000000000) := bundle0.2.2.2.2.1
    refine use ([(110, true), (127, false), (111, false), (126, false)] ++ [(120, true), (122, false), (128, false), (108, false), (106, false), (136, false), (116, true), (109, true), (125, false), (129, false), (132, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [edge.1, edge.2, h111, h126]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x2001106000000000000000000000000000, 0x113e4009400000000000000000000000000) := bundle0.2.2.2.2.2.1
    refine use ([(110, true), (127, false), (111, false), (126, false)] ++ [(120, true), (122, false), (128, false), (108, false), (106, false), (136, false), (116, true), (109, true), (125, false), (129, false), (132, false), (133, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [edge.1, edge.2, h111, h126]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x2001104000000000000000000000000000, 0x101c600b400000000000000000000000000) := bundle0.2.2.2.2.2.2.1
    refine use ([(110, true), (127, false), (111, false), (126, false)] ++ [(120, true), (122, false), (128, false), (108, false), (106, false), (136, false), (116, true), (109, false), (121, false), (133, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [edge.1, edge.2, h111, h126]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x1104080000000000000000000000000, 0x121c600b400000000000000000000000000) := bundle0.2.2.2.2.2.2.2
    refine use ([(110, true), (127, false), (111, false), (126, false)] ++ [(120, true), (122, false), (128, false), (108, false), (106, false), (136, false), (116, true), (109, false), (121, false), (133, false), (103, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [edge.1, edge.2, h111, h126]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x400001004000000000000000000000000000, 0x101c4109400400000000000000000000000) := bundle1.1
    refine use ([(110, true), (127, false), (111, false), (126, false)] ++ [(120, true), (122, false), (128, false), (108, false), (106, false), (136, false), (116, false), (94, false), (142, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [edge.1, edge.2, h111, h126]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x10000001004000000000000000000000000000, 0x4101c4109400400000000000000000000000) := bundle1.2
    refine use ([(110, true), (127, false), (111, false), (126, false)] ++ [(120, true), (122, false), (128, false), (108, false), (106, false), (136, false), (116, false), (94, false), (142, false), (148, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [edge.1, edge.2, h111, h126]
    · exact hc q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H4 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4.result
