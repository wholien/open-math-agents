import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3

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
  Nat.lor (Nat.lor (Nat.shiftRight (Nat.land r right) d) (Nat.land left right))
    (Nat.shiftLeft (Nat.land r left) d)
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
  · obtain ⟨hdx, hpair⟩ := rawL_at hN hj hx hd' (masked_and_left hmr) h3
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
    Run N c j d (p + q) (Nat.land a (shR1 (tiles g (low N)) (p * d) b)) := by
  intro x hx h
  obtain ⟨ha0, hb0⟩ := bit_and.mp h
  obtain ⟨hpa, hca⟩ := ha x hx ha0
  obtain ⟨hxp, hbb⟩ := shR1_at hN hj hx hpd hmb hb0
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
    Need N c j d p (Nat.land st (shR1 (tiles g (low N)) (p * d) r)) := by
  intro x hx h
  obtain ⟨hst, hsr⟩ := bit_and.mp h
  obtain ⟨hx1, t, ht, hct⟩ := hs x hx hst
  obtain ⟨hxp, hrx⟩ := shR1_at hN hj hx hpd hmr hsr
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
      (Nat.lor (Nat.land st (shR1 (tiles g (low N)) d b)) (shL1 (tiles g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := shR1_at hN hj hx hd hmb br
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
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st16 := shR1 M (7 * d) (shR1 M (8 * d) M)
  let st8 := Nat.lor (Nat.land st16 (shR1 M d8 b8)) (shL1 M d8 (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b))
lemma force15_sound {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M (2 * d) b2)
  let b8 := Nat.land b4 (shR1 M (4 * d) b4)
  let st16 := shR1 M (7 * d) (shR1 M (8 * d) M)
  let st8 := Nat.lor (Nat.land st16 (shR1 M (8 * d) b8)) (shL1 M (8 * d) (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M (4 * d) b4)) (shL1 M (4 * d) (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M (2 * d) b2)) (shL1 M (2 * d) (Nat.land st4 b2))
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
    ClosedState 0 238 (0x500044001000000000000000000000000, 0xd1188002000000000000000000000000) ∧
    ClosedState 0 238 (0x18500044000000000000000000000000000, 0x800000d1108001000000000000000000000000) ∧
    ClosedState 0 238 (0x1000044000000000000000000000000000, 0x1d1108000000000000000000000000000) ∧
    ClosedState 0 238 (0x10400044000000000000000000000000000, 0x11d1108000000000000000000000000000) :=
  ⟨(br 88
(k 7 12 0x8f2fc5796e2fd0737ccc49c898897a4995ea717e2ae0e0f3112f64e8b0d248a8a9909da6cab8b8af5381eabc48afc49ade662cd32f724649a368589d8a1cee3685a6c47a4e2e16f1b17b0b5387f0ca26cda3a9a4cca443bd1532d70fe3dd5e26f23252bd55c51cec91a52936b897a3e6f2528fc8c35e264352998a4d764a4b6a4d1f2729bcec9ca529bcc56efb)
(br 85
(br 133
(k 5 8 0x2844593647adc2864ea73ec112a793b2c65965285d65864ec7)
(br 131
(k 7 10 0x8b2449b0bf9994e4cbdca991e23d47a1844984979be6649c54994914587f5381668641143451a4914cbac44c872bcd6132af21ece44ccd227592db45aa8af49d42cb0594c83f9a545508411a50a14f3748522c7)
(k 8 14 0xc74dd1b15e123351269b17e4baa4d2136cd4ec9fcc6ca26d0d14fa1a329aa3c47afcb711e9746c5c538cba78932853b99895c5ca2a6465a9a97ccd5e32ca7438b1a471717727e7248e9a8dccc98912a729e9da6536534a726522f712725cb710aa7668a10d24493126469429fc1a4ca42aa48aa6e2ce5ddad232de4e49d438b8bb97a355e1422850ac711ab74d94331d22fb14f8d8d9998a929e7648ca8a6ac7a388d94ebf2c28db1e7e31c7b16e8d13f9193d8da3365247539b94714f42932d92a66396e53a84bd13f3b16e4ed0f1111e1b5162cd4e41869515331b17a2f50a9dd842b8d94dc9ba9a8e9d8851168d5bd0e4e46ca895e5bbeca29b288a773328a48a665eeb)))
(br 94
(k 8 14 0x9aa34a12a43ed52469422329924751133551d68c952569614651b3513e46952584358c35d0d7654cca483812324f51926aa92a89b1ee639cc836d0a1de66a90897ca46b91753e4e53d7daf95339236b8891d7672b4cf75208f62552b4cf449e2e57ed64de9f392369c88fabca483aae5d5559ccd702237815a463cd521b69a4104694c844cfe359a542104551a50a26b133ad271f66ba4e73a988d154a995e93a2669479133ec4c9f68d1f69f1237587dd0daf771b69d88bd0d35465af531af659b8850923ecd28d13e1a6fab28fbaea24538571aca72094334a665359069acad28c93236ceb31e6e35e361668db5cc73991315e4fb5d1e910d212f75a148bb32a19c91731ea631c592a51e594b2ce4a99b8539f6851ae7da346daa65331)
(br 91
(k 8 16 0x7724c3bb5c870fb94a32af23e26cee0e4594997449eb21e66275232b48519ca521d7290f3812a84d91e3ae6f3913e999166d8a77bca59a27c752d279466da08a8f0973d873b293e85cdc3acf329ac82cce47d9712e8ea790c27d8eb2998a1429c93215d6438932148aa91394c45142835e6f5911f313aa8443d5e4d91b23694a6caf15e877b84f9cc9ba4ed6a160cc732cdad17e83a7d0b29f2f3792b254c33313626e6e46e0e93a2dd62368591b42eba2be9e8b2468da17176b87728a8d90d3cce45d9d6a90bb23d5e4d9af297da34759392350b8d8fb2350b94ada4ac75cdc87a17290b2bae6e1f69f1368d42e5241ac843bac85926d726c4193e3ae163ae5e9515e3ae1620e5e651423f8ae6c89b1ccc247caf20a368a99)
(k 8 14 0x9b42c8d8ae26ca934a169315e519528d1d648e1e8fa7c4c55a1a4972448724c4e66e23c47d0e8a86a355e22490a6f591374d90da1a6b395081cd5f45143a2a1f3754c5c4792e518890d2712467f2a55e8f9291373b1373747d3e45d1f4984dcd3592566b9438bce451672486b2892a51afb0ca429451a47fa79f6174510fe549a4f61ac7f2ed0e43450b1c859cd26244ea0af2bcdc51c6c57a36734351a8b11e5f93955cb79d6a2ddd5e31c63d4d0b4988b91723f779b88586abc2bdee4c62e87a3c9ca8a4c55a599365146954afd1a276f743d0b10d4ddee85a1e6f1eefb18e8b4fccc19435ca55eb689b0ca59906b211f391d48d142194854d8753f93546abcb3136a93489b2548d03249a8cb3226a906b328899851a194824e48d34abe8a44c3fabd2299))))),
    (br 168
(k 6 9 0x23c5ba7461a946194249db35914a2cc923ad43490c7b69434cca9c9eb21d6bd13ab71c638d3ac33e847af4938a63f9aec3488e339cc352a64678aca74ad26ea5619332b7534dd7a89)
(br 166
(k 6 11 0xa1276cd5b4990cd248c75857d488c32573519ab7262d31436dba8d3336bb4916e488c32769bac2b7528d2a94914eb64a195d95a6231c61dbe664ae6f5914354e562de7633469b0e6769)
(k 8 16 0xe64be149d981276a5c2d849dd64334bd409121a69d2f53253d3f51c9de54a791ecd58d7453e7e9bd942744ec8e869f9539da6e27559295474de535529e9f8a7ca5374ad334eca7a7e9da575f2576d4d8e335c66d7c958cd99db51a26453cad334fc61aa73b698d7187592a699db46b9a73ba186694ab11aea1065106b2274c33e94a995bd2426d5a4e856b8d4a2b469a3cc72743494a1a51e4e86963da431ca512761a772a3ed652218f5918f49508e30c371a6f6555563312da589425c4b0aaab19489f1d66591ea51665854a9d6c85693a910c329365122cc3ad75755545edb44e8b1a74a1cc999949f45e586690ccb0ec2911aea54c8912c3951236d0c22494f58523a50b6d8d86264b1759af9922a988e730e9e5ad5352dd66bdd69335))),
    (br 130
(br 156
(br 80
(br 158
(k 7 12 0x11723a40e6299a5631e3617656c5d2bafa6c8e92f89d444f9b62adae45dcf4322a13a55b2cad8b85122e8da74bd22eacab59e39cc997aa49ba561ae38d937b27f8950e3663c3d9c467a962eb71cebd8fb9998e206ab2071b67899b6c37ab2a39b6cf0a2acadc108c734aac7db253a1671b40c97bed4f27)
(br 153
(k 7 13 0x4ac4ad1b752576556451a263be9ead8b9cdd4f64de48ad24738b7bd93745dde32e4f851de526fa1137d257a1287b9bab0a57eaa1dfb51df15146752269dace44bd8e720638f3b5f2de6e49d5f2de564dd65a1c4449c559966913ac9a68ef16f770e7b194bb5abfad117d092753d36ea2b6aa49c63b8c7194688a6ecb31067cdcadcaf0a22f652569daad047d8b791937316fb3be4e59e2751)
(k 8 14 0xdb2ac28d7aef236e7146c716e49c7796e77b992728cb7b091228c8dadd364c5115654156d1c39d4636d8e2dc91cdf063bc77baca33d93125f375ea835111b5d9516392f2e4cd32c4c8a32b5dec75583fb5c5d946ef146e72a27788f5d926c75e8a3505590fe4ea3475926510fecb25639d76bd25e739de46d237db1d6e25eb713626df6c764c548d8379ed1d27d922adde32c659569f25664ade2e4c53f2364fcdc9b26e4dcb2cfcfe4dd7cef05bcde475163b8c7da56a8898af4ab1f62b2d732e56b73262a23b3716f177191d45c5ee6f1b4bd27a3a9c49c4e94493a377b31d4528e261cf1b48d1328a2dd3fafa2e89a46e39b9411c648cd73bd3a49d136f2223a8bd449274ed6c939c628ddf6518e2ddde2caa9b8ebf159590338cab0cb3f9c69b9031967f55dec8b923a68e7b2d5c71b1c4fe2691a8c8b9174ed1662cf)))
(br 68
(br 136
(k 7 13 0x22a999c6af29ca1a8c57b2c57b3c4393e0feab1de9f348a346afc99946bb0d2546fa35eaaa69430d2bf2eca1b2dce0d32938c2eaec30afc939a6cb558a32bc7791444da66967ab438d7613d2b678e31c69bdd49bd576a33e5209b9bb9ce34ea946997b778af5255919e77d44925ed3329cca1debb33ce884465ba8d73bc77a92391d7a530aa4d46fa2537b252eb55ebabd)
(k 8 11 0x2fc6d17a7f186eb1365293a7b1b61554acb13a52a3ca3a8a8a81d23652ad05d24ca5618c36999639c49bbca734b155ea64518a327497a945f88a4694aad948759b6d713a71b0c4eb2ccd4c8e709f61a74718e76195ea50db38c6dccd46b91296199e1ad2952ab6e27117e5c5291ae9ea6ebd65897ed49d5f444efb295689d2944eb2c39e5248e6ebd4c8cb11acd1c61ac7d658cf30d1e4a532a517e1fd9644cfb2072351a7447a6ebd2886786d28d865fa741c68f5f92f57a9414596a9119b89321f77d94ab4e351))
(br 92
(br 160
(k 7 12 0x11529410e5d4a6ca8aa64529d438f1240e3254a743ad33428931df2f4789baf494e241d2ca71a2b194c8fb51c7da6e3ed2733342e32ab1522e9d5b89927485569840feb7428a3c644e8753256904aa9c66148bb8eca3ecdb8a8e71f6b7302991ce752953a71)
(k 8 13 0x26ca5274850fe2aca52765e8f11b718a7274a23ed922567d126852949d94adcad23aaa8d7d287dcad3718e9bd1c43917d2cf54e4f47dca53a2aaef0d7177191d1d7a54662a990c795a263ee3646ca3ca49b8c79ea65c61f6ab9b6998a88d8fb5b8a33a94b2924e8ab0aaaa7a44cdb38d15ce861904738e7618f461b2a653a710c72748f1c6858d8e35b95a1471316eabacae32ca4647dd95273325223e66146c33a92f52a74e37122a594751de9d0bd216ca9e8c430d3a71518fb0613ed26144eb15165958858ba46e325634e2e93a9c99917719f69d5b830dc55b31))
(br 84
(k 8 15 0xcb14acf19667ca467d942fe36a79f633e2655e6f15041679b62dca21854a9d1d61f43086149e9b7925f1517b6517a719573d206978a74dd27b9a759633c9d19e5962a9e8ef4eaac8bb8c718eb8ca47450cf38cc28a93b375b8bd19e1cde45baab1519e9d17b3d568394f44de2a9e9445ba7a7151cc439ccf1df6f47839eab9194873aeca733e6e33dc61fc5bd5c646fab2a93334e8d31265297acb1965ea64325f693adc5eab4c24dc93d949b842dd7a2512a62b4c38936a32ca2c9988b7196e324c778ad48dc63be6e39e52cf0b74c8e752a74e351302604b2c28ef2772259497c54819c69d8c88dd54aac545bd448dd9473a567da748216420d546d996294bd2ce442b57632d7e275455bc64c224ce3256cf0732956e3ed9a5f90367a74e341)
(br 76
(k 8 14 0x2b446d1d17b279e856bec6397aef39ceb94a9c2554a56b8c61a525ec543295a074ad368c903ab7ab877196a72b58ea2a745691726ea5334ad718cd8a8ef455855553d0c77d9de71a2b9d1b649d1538d6f654e9c4648ea2b495bbdc616e5694a5916594a2a7149877a527196599caca1cdd4e38c77ea44aeab9128f490ef36d15aa9c53b112663ecab2f47d926ad8a96515a9bca48cc554e30cab18e94a94b0ab5c646caaa672724e71d0c2dd43c2cdc7dcac818c771c653b412462dd92164464c2888e2ad26ecd324fe2bce731c3bce735e267dca4579ce63ccd2626f033eca38cd77c9d4e1f6c71de5bcddc66145b8c3599035391349d23c091320719b2a9251444659272dc81b2eae44cfb35d8e2fac332cc79998497a662dc89b9d962cca51f58e22333669136b9c53b51)
(k 8 12 0xeb222611de98a1433d964790323261a88e3646220c53d988a331d1717e932065995ecf38a943bd268a83badc5ba4ec244cef1df3724e311047792b49a2a71028ca6ab91888ef4f477a4c63c543ecf2a7988ef18e49ec255722510ef638c72ddc68a9c6a2951f64291e2aefb5b8e32aeef0efaae440e906224cc97a4e3bc5b847228c94493a5e48d6e61a88ef1de2116508d544f8ef10d3447973659463ed6e5109e8ed73658fb5b906629d))))))
(br 136
(br 68
(br 94
(k 7 12 0xdb5646b8d75d96167a3e51c5a4a7a1a9f2f47dde25e6b9970343c97bbe6f511de9b90f29eef1d6b48ef1c9134df4b610db3be4e1a7531c90fd2d649ba3e31f434dddf51c28eb1a76929f591d6b0d46fa28e35ec31334b2baeca48fa6e4ac1a6bba8cbddf49)
(br 93
(k 7 13 0x1ad032ac699291deab38c778842fd56718ef24984698aa813d91f1c75d1a6a8d5413e7b24ac34d4287793c7b4ad46a519e13e5142855bbc99c9c9b3a8e736d1a52a84234e6718454787322ee31a677a054a1747b0d730a35532a2a4cbd564cc8173895bbc47c9c8fd459ead13e45c8f2fc95b3dde4ce4e4d8ef23d1a9d)
(k 8 14 0x99c4d2b24f3708733ca5389a639cfead24e5087f5591f5293f4a51f4ac659373767abc3bd5e5385151849e6e28e3f5116d55e6e8fd353238c71d0c67a3e95c9c959432391e4ee3eef23e939de544ef49d324acef49d1aa712f49d3227c7b46aaca891f77a8d3a50cab22ae302234caf93a3c7788f69a4e50d27aa93725749b693b4cce3a691493a9250e9a55477d6652692a211c94d0d275791f4a5a622a30b51949847145a64699468d568abad2ac924a1a75611df210e37793669d244ce2639c77b3e6e1ce719243da763f512de93937aa92baeca54ac307f26c22c9b3bd275593e850c34f9c42293e408e746a8ca191a8f4e9292365d2526923477a4ecf0ae18c694e90249d1ee7103a19de22e4e46aad5a4cc91cdc65c7c9b831c7ccf24ac20c7554ed248fc8433e6648ca1ccdc639cd38fd34898efaeca54abf)))
(br 76
(br 164
(k 6 12 0xef23e3bd6e5594ae324c39e3ea718e38d4a7512b1c68d638e7568e76697b150b78f871c7d4365153186e38fd448f8ad4bdde4dea247d6e38cb7668e36588abbd8e9d)
(br 166
(k 6 10 0x13315199c4cef1423aaa20d78dd845b9c5b238d3a16161c0c73c6ca1c5d4f371b24e89de09653649d17d71adb511deb6da43293b413884eadc73a9c39ea23bd3aad2c875545431f)
(br 168
(k 7 12 0xa3a4f1312fcab1b43252baa2b3713b898c338e861ced938e6e1fce70b7255c64edde2ddce71226739046586171a863f8512f38d338988f266c738e3e39cef23ee39bdb44ee6e44e4e44d471cf37949430b771cde4755)
(k 8 14 0xef16e59c7c4ea348d9c64e9c4276567191b38e3f5d11f38cd9958e3a7dd40b775a06d938e56778e39bd847191b23c77d4c52b8e3e2bb8f1c6619c477ace8638e9e39c5bb8c40ec2d99be1471991c68e33aaca47c21e3f910eb95a6f616cdb44ace22c89d4eed2164a1ac8cb49c5b99737b085b9b32b1c630d3a207616ccdc254d75b9a653caeb8c73ab59627471ab5871fa0d547789fcac73cdefa1de73d0d37c2857cef95a2613671cedf4a7b028a8b732b91586de3bd3b4fd2f85b48ef1ae8fcfc779c7432d225638e3fa95a6964fc77da497ea69f9d12f64e149f9de898efa1d86ca27eecaca59286bee444fefa3becb612c693e16b23ad1f44c9f9de24e3e899a5237b25923e8984ecad1f44ed2712967794789d848f8eb9fe16ba13aaba4eef52c7185ba4ec934dde739af431565b9934708ab0dde32dce6bcdeab29))))
(br 72
(br 94
(k 6 11 0x50515136612269bd4430913a89431d6b888fb4aeb315262a34cdb8f9fc47cc2a89313be2a931434dec23ae82d9)
(br 86
(k 7 11 0x1c6acd04719034c59f55186738d367d34718715856da08cf55662584c333e9a1a6c489b534725d23742610ef31d5622e4db8d3b07f46a2d8638c4d9a48167c5423e6104a71528e339d1a10471a34719565d1c8e315552956c734c8f90f71b0c35937409552eb3cb35121e3bd8e1859e3bd7e31d029d)
(k 8 13 0x1c467aab2126e1c561a1d349b9de31ca31c6b3226af388efb0d443ae2a38ca3ed6ca26caf11eab3acc42acea26d5e50c731df3746caf1c6ab6487528c8f63a8426d9e638cf31d5633d5e39c679869b1565f8a761bbd4639c6d93773afc4d8cf4c57e690b3679d4e21c6c31de1458663accaf24e4dafd1e9d17e16495d04c32cdc6282bf2cd265388fd05b21cc711c68f0e3478351650ba1364c211eaf1a6b33a847dc67113333ce26996471a848f8cf15ee39bd5453d846397e6999f49a886911a3bd1e591335f927679c53aa5)))
(br 80
(br 168
(k 6 10 0x5d99f4997bbc6395a4cc50e669de1ca09fc9d8c7296669571c7c32dce77a1e30e3f89f4ac7c57c8dc73723e9983bd772fb093728f2f26f33b68e349eab13)
(br 78
(k 7 11 0xc724c2355e5991f49d76db1965790f29caf0d2ad939314d91377b3c4ba3e4ae2a9997614c719fd2f6786d94c7f4bc298fa38ce2510a64a8fe979d499a0596b719639cf66950236c8ab2cea36d1aab1131c6ef1c7611c6ad8bb0ed566203b55908ef1a455b82d29ee9ac9)
(br 58
(k 8 13 0xcb296a3a777517b2df2311e63a7e8e38c9f54c57d5e6e2b699aece3a18cb2ee976d18e50dc62ece32ac5a176ab2aee3b08b0adcd2aecab40d94a18af50e6635c4fb8c1db3c8b91aa79b8ef29e765b5751776515771b422dc9b11ad1c6e645b95681988bb236e317b28d0f988e39bb3ec24dd8dacd348d937918b738e3ebe9231ceaeee559133c2abbd15862a1d6b726c97bbda516e42db45b97d5d9e4c8999b6b0abe9674247c95bbc36d0a3bcc3a517bc794b2bb536d1b663a36cb4919e4ac8db8ec233c71ed495e36b2a6c8440caf53c9f679173ace71367123ca3638719fc5b9b4114eb39d6e559859741)
(br 178
(k 6 11 0x3bc758c7b091527e8fb79173bd4750dc627edba987d2345d98557311de2de3634863adca238c87b6d1b490710924d1851a2ecc91850b4d16e349b1186da31cb31b6af38847db6bb3346db1d1b41)
(k 8 15 0x38c77d6451eab31092568b746d34399022ecd23891b411559084daec34b3c9329e9a4cc73cde9379091cdeaa19e38d1a26d7b6d988e726e452f45eadaaaa36921c4569a454d0ac91ce4516e36d235da369a51c8f96dbcac3550ab4dd4326753b6aab3111abe8ad16e47cdbbca373256ec34d23e5d8832aaa6ab48f2395b38ce649d1f65d071a23463a6ea5db47782badc9b3bc71ddcf63be5e7392f1c76d46d244988a15cab5e8adaeac698fc2e245d97b6d23e71a349216ea510e451ae8d2cd0442931145ce5b6822dc639251b4dd098440e8e3ae8638e963ac46aaea64ac27e8ebbabf755b4759964fe56c22dc8dd7c8d26f434ec93a7e4ae8f913524ef63311024ad1a57efb6118f59aa8e71c6450eb5b944bd1ce40ce324ac28da48bd1a433cc7518eb38d6e551de3bd563ad6e8d0c75b9c68315)))))
(br 100
(br 74
(k 8 12 0x29cea8adb4819df650b73bc87a6e77d870a16eeb38ca58eb9fbbeca38c1c56195a9eefaeca42ed3a4acdb40ceb8a87f3acdb0f6a58bb89a3e93bbe53550ef36475b0ada47ceb3641edde9daac8463aeea98ef586ca14f5323e7b1a447c93653a9376c8491a42c96e410bb989453b4d1c64dcb6b0b33bc8879df79188bf1dee31947196e778c4b224e4592e63acca323ea52dce23bc591769bd8431dc6215268a9c4a351)
(k 8 15 0xef5753148477d443bd5d94a62a8a14778efb08efaea4249e622864adde75ca6aa1c4850ae13cd23d9d432caa30ce2613669a3bd61207551de751de308a22c9f43fb0631cf638cc32beae71a8a9449db650dd623d5d08fa1d95de2cf61908b71de2167ea98e313653bbe8e40c9594eefa1d966238c479d66dca4958e3a1c547796e1a53731082348b21f46916403c11c68fab626d3f27f438ae2408f29b0915bc81d0d2111045b9466205755a14a30aeb72c8e6aa2d25913e3c89b3489bd0d273bc4249cb73081de08428ca6108473792869bd844df62dcb5229c10de4591c821e0d545b8ca26c513d8bf32f0611eef49d5f2deae0e54f31a694d1de11186591de38e6e612269bd84938ef2cd56a29d))
(br 104
(k 8 14 0x390ae47a14590939498da69c4619262c88f21c9f3c89b24ce25d07b176c321cab4d84db3c872ad1e2bc77a1471498854553e69073b08b71cf6d98ab2456aa2ae9a8128644ec244eb238c9da9eefae8a1a6ee318f95bbeaa3bc958ef30d5642166b49d433cef94d56621c61d0fe38e66710e3389021c4c2144710c4d298471924eb8d24ed903a4f90ba1a68ae984c284928e8692a50ab71913739338188129ad90e3a6a926122643cefaaca54a16ea49843c91f18e73cc561308e73bef23bf434d18d3090f16e41bbce794d555a8d0c38f94346e6e8988fa2f43286a52ac51d654848ad55495363e48d1f9baddc6093a1a76c30af5b93726f29619572b1271314e23ca35593e4ec2da429bcad6ebb778af2948ab0e0695)
(k 7 10 0x28c4d98435ea2a094130a143ae8228cb28d15d9491fa88eba0a0461652790cf3b933505c65462626623e3ee3a18cf575211c6c2ac34121e90a8355959515842cdd4659ce2dcb216752b0d345d55f71a0626d4f73d566ea509b2c2aad46261335bb8e3e30ccf1574116e166835d25249ceba0d565639c73d446791346dcf5515f71a064cd1b73d366e9d)))))))
(br 166
(br 86
(br 68
(k 7 12 0x17926e0e3b91a6db712e217f3750e46372cf0c2c3b6d448da7633e5f6123693a5e26e1c49d32d331f1378fa1f2f13327a88a550cf48d85d585222656150d2469917678c37189333ca514a55d0d4f267497786bdc5591a4a52adf721)
(br 168
(k 8 14 0xdc8e57103951712b89c41c8bda3742ac9648fa4e38e62a2a046791a4c53d2629e93d27e0c65db47b24266d5d0210b3dac867849b6a7b1f30b27a0a8431ce78f931164ba2062e91ac32ac2fe3ecf398cf43ef61865596f67cc446db6469118fa08819c681988579971f4bcb7c9e7a11c5d235ce2054543c71c8d275baa48fac21c5812849fdb45ba86b6c9e8216e53c9c5ba2687cbc22ce6699ae1cd8e4f8529c4a165c7e7a99)
(br 158
(k 8 15 0x9dc6c5c9034ccbc489732710f9d8cb2963e2a4659736193e0467854902d0869b48732a6b3338b8cb52465ccd3b8d96f52c54d5c5b93ed08ef34da5810d34929e62eae9fe263e5848dda65e1967f47cbb206cf1a681a9e4ed118e15e696195642d27678c32dc38c5c739815bc6c5b93a53c9d3252c97adb1b0ba1c4e6a793f1f1a7275c84c9813ad02b72d659d025bb3d53410d2898e38b8e317b69936cf2ad2243d1f49d135c8b39c6cf2dd533119635d6e3094138893e2493d6424b13415285d996a5312c08e39896ba0b3c5daacd232c24e1e5d98ecf2ac49cf6008bbb68e254add0207371b1d32a1)
(br 78
(k 6 11 0x5b9866128230a841ccb730aa44c54167839e667f21c9355838e621be82cf27d5228650e6685b0c98b3c85aad22693824c4b754922812c21ce71a671b1ce6056f1f063ade3e99c9e8299)
(k 8 15 0x24c81124790d250e8a29662d12624c7060d249cc8311e4f6ab8bba0a846397e38c98c0d86739554dc81cc59e910ef348a1e771225f1f246e2287890cb9ba7697d868a1c6a52ac49adccf39c47ca5b887224d02b91275399e910e35b88f51481a059ea912734a86621c40e772c0ae449f3224a843285d6057250e14718b78fa4f311c650d868248c719cf1723e619ceb914a38cc746936912845b9cea92f65b6e24c7124dd2f25f3bb0d148f8216891f48c848b8b9c291bb0867cdc5156f1fb6d0442ce78f96747d2343e6e14239c7ddf49d098430caf8b8b98f868c7e761df1f23f71286661c4a123ed1918d11ce40d9e49a848fa4e918a523f715c8529a54238ce720673a1ecf549848fa4e918932aca55c840adc71b3d52399880e59f372d299c7d2316e91cc48da869379)))))
(br 91
(br 152
(k 8 14 0x9f3ec8ba4c8ba7aa70974091f42b8cb88a5388779c71f2bc9328a741fd0a38c3fae2851c6815291f4692711b1f29d2ad119e47dc69e91f54430d9465a753d2ce38e46938858be846891f71a7b89288e31ae850ae33e5e4f9d475cf42b8cf978bb4689b38a750218e99c5c99c9e82a11de16b99dc47f515c64be1e1d763145116ca1cd1a38e824fccc3adc69bcec71d0e2e45c758f6b293ee391a4ea922e48e1e2eca71029d7d9d627ca5c7dc6c9)
(br 158
(br 160
(k 7 10 0x12f25e6bc6c6b98663c9c479af170b2a4a948b93a39d4ad917b9ba5e3be3a4bcc5ccd4b8b9334bcd78f90b09dbdb9e4eb91678597b302b6d263629549297678f8b31f7430c7738cb859437dded679387324ce350c71cce2ea1292509270e31b2665fc5d3a294410fe5f99e712850247c49b4d72a9)
(k 8 14 0x4dc3fc7c389324dd531d0d7419a7270b98e8d9938b921ed99788dcdc6cc9d1d13245e867dcbcc24746cc9c5c99f2f38d843c8ea2052f42825e368ba4f872865261647df67f102ab19ec4ad2a4cbd4a4cc57a6e63c7c9bc5c8585161c6c8f9ce30e17274a90b294624fe9791bcc9728554b447393f8f84def635e7e818e97338e2e17fbda7f632b2c2a7eb39382ff6393ded17362216da549937917647d0f4cd2493e244de4f59d08994ecb1c748ec5c43d436590b4fc9c3aede4ee4e5ce7e43ec72fb08e710b21caf3f92a97a14308e742a95a2a121627e6593e7f0af6593e9535e3e2870f979372ad6f31d674fe4f51))
(br 155
(k 8 13 0x35cc937264b44548d7919464fdc6648754ce0430ad91d5426156d68d6447d722ae71ae4d9388715e56d68dc4a59c6a399f61117ac957172815b6e25c5a243c91db6a242d0f46c71c5ec3452868e9230cb47d23d08cb5653a5111f1d48d6ca654242ce7306b7aba28eae3ee67a1236acae37968d24186c24e8610c2cd54429f6f8d91749ec2d9216999c627e3e4ce4e47d338ba75321fce3267a10eb42b646ca3e8ba4e9d5c94f38c6592f6f4cc31ccfb794399c7432c9f718ef1f23e67a8699c9c8da8699c5d422e5510e233ce3aa90ba4a755341)
(k 8 14 0x4ed2f4cc69a7e2de97dc572639714fdc64cc952845c927235b24ee749fa675519297db6424ed69485792436da288d9dc4ab8cbf12f8da774f0d75095227d655cdb432cc2284b8ae6ca4fd3b4cc9db8d3a285b355a0c7c2e9413b933515a2485c658c93c7c4993b33266e3a789993b5cd06aafb0c7276e339da24cc995093b2374f2fc21d425c952e3a0885cec8dccc9991bb293b2f7d8b8c7c8fcbddf490a2dc541a7859b9da227ee735cdb5f90b4cd477d8a3d8490956a2b449dd3cbf778ef1212825d6beee5b54948499d074ea3c7c276424868aa0c5dc743))))
(br 151
(br 76
(k 6 9 0x10b0e250c77c9d4e334a2a96164f68e10393a8669cf5b3610cb13ac33246cb1e7b510c7408cb30d260c79b9df171a79e996a7c7c53c9d4b41)
(br 101
(k 6 11 0xa72c29eb647d88f2ae165864e38a24448e768a54b09212052344a742ee16738bb2bd9e18f0b0a752a472755a8440cfe09d53bed0f93b249e8cfa4864cf6a2246cf19f3d988a2a4c8fa9682a9)
(k 8 16 0x35d1f1d6afcdcfb28b1318fa08c32accfa48859a76114b411a6d19ea1443d66578ef3ad8e5f89d10a224df7d14e44a4c7d9726c8ef2383bae4e63ecb94f8908d310e85711a512a51a3236185089d2a71e9327a47ca72e93d2fce6a78a744a943ef4e44a9f7d167477393746ca731c6693a54aec5dafc859a227552b367853b0caf2fc2467a3aaa24ddb25d1b244f1e49e8f650a9679725797f4f14254a7c528855c95e5fa2489c8d5627aeb3ec3993db2bbd928f17e5d9523ec5fa4c5d98f47468bb438ef0895da3e4eafcaf31d4a4ccd9344388856899a4ea4c68df443e164e9b24f5724f5a226fa12877144a94a1aa2909a298c8d86284598a15d9865799c40e1450a4cbf166a9678ef0c37dc751b2a2508a1a2a6313263235587599e7f2a592a3)))
(br 101
(br 152
(k 7 10 0x73a5426c81b3d76274a533d5e59863a6c3fc9d56a124ea291f4a8855091f21e9b1f7274eb24408e3b283895ecf09b5da945ec5f2859eab30875c5c8bb8c39e2e89d4cab9e8a5255d123f4524e81a883d94a559a4229d68115e1a59e7113e55a153aa9)
(br 160
(k 6 10 0x58490a742946dabe3e294ab2be2e15edb0e2a593a642957642d275981c63e93a2edb33d5e4cc9ec9c93cdd56a11338f8abc7c2be6675c5c6dc9e7a2d6cf2aca4a966ea9)
(k 8 16 0x11f4ed430a5152b3d65a226cabb437922f5950871b892752ec33711f49d52d48ab20869afce2102a50c793a6e1c63a9928693b26c226d0b1b6ab8c9b694f270599567b28681db485a9e4f61133859362cc4eabc4caae4e14553a150885a4eab3242bccf39e669b8a750e3e364a793a945792a2bd4a42a842aefa39c89cc92a3250a1c757362acccc5fa8d4aa96891326e264d9beade3658e55d8f818c7b3c9c366de7198e5be0619254d5cd344ea638c64976cf1fa8cf4a795134e3e1431f9d899c9ca9c7ce3a1c8447c47da39d1336d998bcc7d619d8e3102b6dc471adad121691adb512168d95f8ed866f4519e8e9792753b23f3d0a59ba7699e848ed854219f1b14aa1c7c7da87236891f50e4349)))
(br 141
(br 76
(k 6 8 0x49d1d27a2173d52742a127618f3f5bd1d938c713dbd912c39bd845591f25c9ea9cd76193d4fd7b13d8fd954f6396741)
(k 8 13 0x29c4f54e7f18e89a6f0f26631e6f5f14e344ba35ce64f4c9b28db44c7c2ce7a49e26284a93266ecf127504d19e8db594898f8cf2266e89afc285619b9f624ebf17664a845c927c4993612c2488c950e848f97e42d3367b467a19e28a84d0ae291346923422255f4ec7cfb9091753ccf24ebf27a4f6ca2a69f1f1ce284a967cdc73bee828517e3448fae481a45862459e4f5b6648c72fc9e8a95fb3c9f8d34767a99b6c93b246797eaba78b0a3f3d2e239cfba0ccc9e943a0c9eca177373ee4647cd339d0f29c90aac739a66d9aeb91426d956bb2da33da290afd128f09d29eb6a8654cfc50d76668e7505533328669cee3e4cdf68997b302b8c742ad42685a34931a6c8cf4ed066e2e467a6d4312ea5b4c648bf688bfa0aa67aa3))
(k 6 11 0x87ccd3b2173713798c4c9e871cfd37b889b96657a94a59a6c3325a239e831f216514e38fa1f2123f23))))))
(br 151
(br 76
(br 80
(k 7 10 0xeb18e2de6f616162b511ae858b76c8c716ed9b0844dbc85a5d03a8d14859ce29d8e1b2b742dae32cd721761216639afa1c4885b2c85b1c85b5ea33d1de4f4ef53895adcc76c91b11b25d6ecb2f4b91d6b792ec785d2442d966b865c5463a4cd929dce454c727a8aa8d7a31c9bb651510aa718e935590b1c4859d5514f463b654b41)
(br 160
(k 8 16 0x32c8f8a36caf46b98e5c93766aac28d7a39c7d35cb9334c755a046389d7387dabc579275c975862747db65576b196638a94fd2964c63cec6bd4431a7e3bc81948ef35c8147e3c6ba776b5e8328ba42ae4ad2bc9d18e1465d5c93a669442746e73a7e910ea2e8c74e99a569c586334c719a63a0469a447d9df6b55a4c6b98e668c77387597d511a646527675ed1c23e3e5989eca469a6693dac39a3d963648dc5dae23e6b8c39bc6c4ec9dce167370d794cadd634c2c34b4cf0ab3ca4a7cac4ad3349887538c34ec6c8594f277d8eb35cc31d48aac2576529329ddeb72de5ea520e29d23f29b4a924dd19a899106242e84a1a66a391931e3e7526f51366ea2c33718e819d677cad19ae8d340ce732c0d57a6cf645397231ce3691df5115b49129aeade3be4f619e91f4ac699f69bd868aa5)
(br 168
(br 72
(k 5 8 0x42c6caf429cba15a9d498712b54a46646c31d677b2447a1e899ae4545295693779ce455d6c7)
(k 8 15 0x8ca9d1f454d91923270b290afb7a0654d142bcfe43d4e6ccdc5b86cadcfe364c9578d30cacb54a3c2156e2dd961959266a7419a932763242c8abbce7c28eba7b1c7d9263ed0353865a9616234a52dc65a06a742d3d4e8c78a92331cb71372ad96a9372cd11a5496e24cc753af42ca925ea97b24cc8ca1f49475452f6ab98f15ba85fd7d47545a78c79ee4494a2a9ed871247c63cf46698f152faa2a7a8aaf44551239cb78cee4779038fa4687d255a6123e3bcd79b85b9fc93398a52a4cd4790b24d8e2dcc70b73998e2dcc74ef542a334919195ba7469aa6ca2b51d2671915a4ecf7724f4c923ea32baa28eea7a7ab32ddb2711273355623ecb34cd75e853e5385287611d6739df191f73d5b865adc65a9449aac69a9d8e2ac4eb2ccd31d5a81))
(k 8 16 0x1b2366da4feca34eba35e325ac4917c7543ed33d1a61c5b229c69aced91ce9db4d14274a2d3f3a42cd9ba95b4914f50e2650cd723dde35c75b2cab9b86d15e4996f6516f7d7d8fb8e8779a642cef35d9c32d4e7395e3bd6f4321624d7d5595d5bb5c5beca40cb76ca3c6194a569565796efb9e95716eb2887adcc74ec2c8593b3d2564f636d9a495d1865b8b74e98f0b16ed951e8a11349b0c65a16779f6455579badc7d8ef49b246199657a946494b1d13a15ea518aca3ecb32ddb33d2066753a26eb76cd14e234c1ee155d1966389328d7a4acef1a6fb5b8e4454ef3ed6e28d7ba512b3bcfb5b95a711f71d13fb38d3a19f631d0e34cbd21e51addae2ad72214fb52cf45beca07d35e56b76c90b538d71c53b4540849df63ecb3778a7699af3d1b246e164750b9ed2489a7a2cdb2a3d152361))))
(br 86
(br 80
(k 7 11 0x4f48929467a344eaa231d0b27551a28b72f4a59ee249096d988d10e7319e89d4f692690c717727196b71c67a33c40eda3bf0b1518e6b94b3da889d1df519085bd446bc54d2aa22eedb3d276628130a0b75edb449e145b94ba13089b8c7c2c7d27a89454e88d10346d85518a832cbb93a676d5243ee3e93d467b41)
(br 68
(k 7 10 0x5f70a810e345524b88a5236521a7293884d2f42f6d32917667d150361042323715868a6848f93b71a4a4485a8e2f502616525bc5ea5c8faee8a5b58511e3bd3a69a4c842fc47974a52428d0e74235ccb3345d88773934438cb5593d67ee469952bd4097526f7d61490aa62171fa2db48593a5f52349b897d10f294815ee165351)
(br 84
(k 7 10 0xaf23640b2c8723424d3d9889bc55294f6823ac8520491a8af4818912768aa48d14c67a5149351e821748708a930e68d1466699681a8b3c9e8fb4f54998830dd56d51549a0887d1475cdc8fa6329a8adc20493678d33ed6e9f)
(k 8 13 0x14730b4915f45454858ef10361c292b1df5b53d8510b61be8931a76f2ee8b2911e4694a234b25148acdcc7388a329503510e223c9327cd224c7396f5f176835250e1a55e1a424ed2b0aa2850d34952cf42be6223e71a091f156528b738a4c498a0a4c8142898a154ba13089310a1c6d37d2d298d165220529103418a840da5455b54914a688a35b50238d848f94e5d8bbb091fb6cc42be811050a1869338d067a104b09853ab91de619ce30c3db9c81aae2a12355986d71d655b1c5e986559fe1664c55a6240d4152742614545f4ba409035254aa3cf4818c733b0a5f903b7d459e40c47e8a47e82988c3d098499a3e3bd9f3d10255d441d6b92ae829885faaea315498390b66f33cab0728724c811028d0b298885634c240ea242c874de7aa5539031de9348ce72ac25926cf1ce63a053a91))))
(br 91
(br 66
(br 80
(k 7 12 0x8dacc859cc832928f9926b99e7723e9bb4477a3633d519bd3c33e622cca514692366832b2ae5bdc9b6a625f69228d43216471f623e44a1d947591b59b2c859d6731f69fb0895d04a19468111e4e9639b94487a97622ac7597255d0caeacc8da8f133d)
(k 8 13 0x53a0479184b0aa2beaba2cc8f75a1e73a94a4881ae8208e3615467a9d1de4c43be52a4961a8df48d8ef3ee535d11e574ef948fb32d4f8da6f3d5285746c8f25211ea730974814ab4428dd6779f627aeb3bc49bed2a27a814845fd4440a7b314eb24a08939e93d879272170f6b941282a39652ce532b28285a8e94cdc858411c6c33d1264ecc5d625cab3acb32868fb0dce2753321699a8c49a5dde23e859d41068298d94be931b2abb29275f6b9137388570cf5295e5ccf5a245455ecb291d6a4a744fecb3d9885f973151f729252b6b133d2ca5f99e9da097d1de9d4a5371de9ee249bdd6a2a9))
(br 176
(k 8 14 0x12e6112e810fa25cf223d02a50eb125024a4959468138a7439c712951a34cef4ab446c9313ee524ad4985869a9ca30ba971de9f3c8d9528a310e29d26731f66c94e8a8d7858a3a3d3c4b91551d949f4086122a490fb2b8ef3eebe579c53ab91f61d69728d023ad721f661946214e8bb4ab249e86133c9d13b3d1471528873255921767320c9e93b431ae39a8d025745dc6c85c5c7dc9c85c56821770b1ae35ce76322a6c8eb4b95e3ad274553b4307d1cd0246d154690b4392ea30754391a4bacc4236490862bb49c4f5024c4a23ae831506223e443ed46598bba1d94758fb59a874f17673893758bb779cc6a3ec53216772172b0d9759ce7dcf4e2a1)
(br 56
(k 8 15 0x49a548d0618fa528a9313c94a1d4b8d7caf4eae44eb64c90d1a8951dc8d15447d99f31b2aa447e9e42d1d485315065633cee274cf4c465d44a8d067aa130ab49291f69d0afc2adb37a8839d5245edf655b6625b47dd94454ee95a844a5266793aa9a0897274a50afb2aa47598e67a867a1736f0c94993a67a5c175266793aa9a2ec4a58fbb894f346d2274499b2d1a283eee329ae8a2a528aa4c9d33e639d097b28eb8a9b23c9314091a172a8c2ccf528988fb6545485a6f515487d91729d3c519dc8fcad4375)
(k 8 13 0x4853a4ab24b6a62b907f528fb42d2ad110b47c68d0d4f2176da2aa29887753d2ba08731e4959ea84a794bb894f102d1b4a8a1726cb4692129515522a573659892123ea0ae424f6530895a8a82a91deb48e798a7a294a9236a2d1c497428ca2648f228d02184c92057a5244bb4447b654a3247920552515215443ae561dedb411763be2a3be3e67cc5495088f1e4bd0c25c839a3c3ca1e876ca942a2813e89f3694aa10cf23e8acad428d249412044c6ca3adb24c4f240ae48caa2505315c9a2a51b28d0fb98a9211a40d9515a08ab23481a8aa4bb75))))
(br 81
(br 66
(k 8 13 0x67a9438a742750b1de31908948eac3294e224c5fa1ebd05699aaca540ae45c586468934a8b9166a88efaeca4859273d52b440931dceac32ad7239c5fa4c8db3d7a33d4a910a51dea892268887423bd1d54521b887397e5d95ea5254b8a74a233c3acee9ba96528913140d7e8795e67b242cd9e2bd9235c7d55a8432650cc48dd062a39c738cbd8cdea250455a6fb11ce6663655973899e82fe6f514485f594b2e4415ecb3121ea0cf652a9)
(br 56
(k 7 12 0xa92bc3fa1c4ed7e8d13a5f90f57952cf0d15988fa52892757e6388957a944692a23c4a4e681a254a2954b1418f96185dd44b90ba5a075f2531d4cd721267326e91d2d034e99ac317e2855e63850c2d9ec9)
(br 176
(k 8 13 0x2848d0d36784ea35ce5ed1c4e8d9739566f17e235ce2859e2e57a8112e5d868bbccf43e169ea9485b24558b9618b92ac48b9cbd3782859e73e85414a68e42cbb3354a19e3bdce52aec449b2bf05f9f5b221d42bd4089e98f0b46592490cf4892966894a247952834cfa8110b3ea457a1874b262bb335035c903649741d50242d15344c948842d9e910fba88929da057a10691176811e54a3bcc94a85d9fc67c2c5ebbd4235)
(k 8 11 0x4c4d118e13d3a3259e910de91992a12ca31ea2a0a42095b2cc5514f5a242d31157515042f4c94ba2a819533d48985172c2b4439da36551428965b88cd3664246cab364a5d95a349129b28918acc73a5d1022e54a5e873a17192a2ef17ad3488559fc68956ef50828d4552625212ca90971595a349122648a517ea9a4b0a2a63351192515721d55651cabd45159bcc409572408bd2952254d04ba21668aed5d2cb490892054a6894264d44648c767cc413ea55c9024552250d049375))))
(br 71
(br 66
(k 8 14 0x1150a798db42e6db4111b68a5263d159896da0da4ca93d2de515c6fa2e6db493329487320cafa08d1286935d16d5966214fbea2b691df652275d948ab594559a250a24284a2b8b649da4e74686da54ecaae868d955d948b2aa45299e296629114a42cafab9b287b4455a867a15eb4cf56da0943169b2cc4659f6be8d928556456a73da8e2453eca5965233cb914a911266794ad12867a644a78bf98d957d11955aa640caf9bdb450b42284a22ad033da88b4cf4d4973655b6823436d4f48fd9693b10a79d5651925597315989214648caad5315743e628ccdea21437353cbf10b5c95319a0855d9448ee3512e246682d9a4dd42e6fab592624c7dabcb37385d204491a6753345da85562459e2244fa4455a057a33c8cc2ca0a535d14f94df51d226779f643d5d49e16275d73d52885bacfb33c5ebbd9361)
(br 176
(k 7 13 0x3642edf45cdac5393a931263ad5e5989353b9c46849aed42cf0ba129206fa244be5d122579d57239d9a2ed42ab1714497d51c6f4887f4748329d022046f24d42bd226a8913a38d3678ef2265245c7da8677d744ea5c4e9f7279e90f5d48319f6f21f4b49c33d22509729785a9449d0f232cf858a142dd61fdf6285dec9)
(k 8 13 0x9d142ab17255c8c6c942559bc33e162bcfe285dec91516c93a2a3033bd9e244c785a94262a92e4c2364a92896515743d535115e5c97d54cf5a219ebd2fc5fa1667aac6ca069f172a719ea91b2af488d123f6529f452d220d5f2becb311a1448ef4c6ca24485dc5b349ce974558ab5c97a292752826128a5063242e92d90ef3ad2240d454a1fc3f9ded1508409851517b515494f113210a264b0a29465aa6335112233e8a2466e2a5565ccc45e90f68a6224485a32b917aa9288d3490c75290b2fcbd4889114b195c86145553412e8912f448aac66a16324a8a259e1cc449fdb2a51416c976af0da19ebb46a84937517e5990e4686cacd9e1269f0de49a46b3122af618bf216a91267dabca16489333c8928244dd48c96921667e267a4e945449a44e9516489d42d220c6c32bd124d1a22864babb7194a639d2854a71)))
(br 101
(k 8 13 0x2bca4c8551097ba8c7b090b4113e8105fa06c233cab428e29d15619e9717e8552b4429d2e42897464859c485c9d4a23e87a7ca74a8858436108e3fa153ac9094c853e25d4e29cab4a842cfbb0aec34e4279252af242a8a1424f29579c54a2aca50c291a14714ea242769e9589d9e8a88ab1a9fd27ba943193271af0b063cf481d1541526161f6a53264e21b08cf2ccaf10393a16ab428cf1316494aaf38a84a8902499424c4205123453e49dd44be24ba274a50bf4b91249b3c2be529b93a9f3889f17e73e1d2755c4a575a8a8242c6e39c9f2dccc64a167d893739fc4ebac4c6524c53a9bc3d0aa9)
(k 7 10 0xa923f41524508a1c49245d844b5cfb5592153941529747394233ca5599c48c942244a1327222acb3166a1bd91924f3d3eeca29c9d285136128eae8d364561948528a5c4b4467a847d8eb859a7619e82fd4a9115652ae467aa45da868229c699d6bf13ad716654b3e9285)))))))
(br 161
(br 86
(br 91
(k 8 13 0x39176951647111e791c625c7f38a941c90a38914bcaa24ed4594a3438d4a6683fb8cef39a043f90b12e5d4990b525154a53d428c49853a2145d2f4f222a39d615067a8522acd2168b40ae4a2a7a726521df294f4e242d0225c65c544b91f49d3bb909330af430d268215e918c48fee43faf49bd26a29919aa290b388389748d6890b0e2af3accda88cd0e733216eba08eb39e62a914a1fc4c8e740d14ab65839aed7a13d505029d26223682bb24daea1)
(br 85
(k 7 11 0x2ae0c689478894f90ba7a7ed72268d87f9388924e52e70e7478cb39e9e38e7e3354748d3f170bb93a6e1a661a249910ab9948b930c44942bd95bbc429279e8938a8a0a0449a7a85126915c873aa28120677a4e9125677c8512bf)
(br 82
(k 7 13 0x3225dd142cac2c88bb50973411c6a2cc48fae290a6238cbd0e2b0a643897ab92868261292a29455c8cb47c6150de451d55177599097140c90aee8a586928911e7191948e6e27690a4f415270a2df49506aa5bc9740cbba2d447191f265de5855124e4c9c477a0425e3ed1c291f2e230da2efa2ca438c990e2b9a090f4a527b0873c7d27a88e31ceb9988e314eb932cb36889f2ed433d)
(k 8 16 0x2ec53a045da1e2ee2e47e776b1422ee77590892ee2e1d6bb2ce174705fb5d0234ca9242891ae99308d7488d750a4c94a162b2a12bd77231223bee2173891a6a6624699d8e3a087da9c87b5cb8aa6a0c5c45c9d46c73488455c97144941545338f4990f23ed704ce92a0c7d2977a1e6b97f3723e9d9517da2687c9ed62bc498c4939054125693a44bca7aa8a52d1ac871abc93a3e9f1c645d225cafc949225c932d791b0c266524a531a98bd30e8229c54d3e4cb2c50aed0245c9ea831f4c44b99a44ea259f1f294993728a4f6bea0ccc9bc7ed6237415b45fa82a4d545e9765fcf68e4dd2711268ca6b2e7))))
(br 91
(br 76
(br 168
(k 5 8 0x39c77c7471a6f2913794bec515ce7784bb0cd371c7d0f0a7a75677da1f271f632dc723)
(k 8 16 0x87a6e9dd24959b34521e9d96593885a2a852f63b3d216738af77a6f2926e8a8e713acb24e522767a4f5b2712aa2f4d9a290f22b1d49e7a46d3712eef49e52812163f87f22885b342fa743fb64ea214a92f43fa74b21d47f0fea738cd92e8cd45477aaac2ca48fb648f9ae9d3e87f38c94a3c8b9de39d1f3bf765b13638cb6451c763296999d70b10bb09368c9c7370d747a74c227a7f46495252d724e4a63e77e7c4e9065c966671b247ce73bcb64ce161f53a22c7d59e149988f93dac949c737288bd13ab6ac2411641c90bb6ae46b97b194089d0fec334cd70ea312ae1ce8b9fc95216d7d8927b087f4f6d365216719264653bb938d0447e8a2af1f4ad275667a47e924dd494544563a93cf6c21d64dcfecb23e93a7ad72f682a1))
(br 176
(k 8 14 0x184759ce81085d0529308cb0d47d40a944a4e21ae571b55f40a747788571921526163bca54690b0bb57bbce74ab445066e45c77cc5271f7378a93b2bf17718539b271a057126f41a3851a1f2b4dca0cee1642d5f17b1d13a390ba7110ad11ce3085d2f4f2529448593a45d4b4117a1fc734290b2ea067a09d77cac77c2d3749e52b91c61f6e32530b4288bb2cd92bc8595e6c9249395eafa153a674719d677a152a3ecef5eb24bb8db2f676514938abb5cea5297b3d1089ed7c4adaf474ec51d1743e5693d9445e7b89289514c5451771d24e689b25ec5442e568e8db93cf50238ceb3ec90bbd9222e77a1f2b2971d4dc9bc9eb245d311f68bcdc6b9b673c9e82a1)
(br 66
(k 8 15 0x22f41544504a23089b1c68f40a944a6aa5467a9d077ca5021c65c5b22fe5355526425d471db4939c76521f3d988d92ca464bf238932e915a79844b9b14e90435cea529c49e885c66ea2ff6281a0ae40ef94d548d8e33fcf54a263712aa3aca439f0eb88d33fa32815c8491c62ecfa38d375794471a052ad127a26c8f9264d95f51ae49d71931759277d894dc47193a95102ab77b243893d256ac8e3b28739fe7b296887dca42963ee34dc38e248edd6a20ef949c7651c76d22eb2aa33d9892b0efc8cf56d5d49ea53c51d789a0aa43acb927b1b4dc989213263e8bb8cfe344c92052a2169b2825ccac2af418d9733d6b828e7ad71ced9236cb21677b2556a1)
(br 56
(k 8 14 0x1152165563f7115d4e90b52d04948f26e485d952a5291ad10fe32c45177720feb88af516a298976caa9151455274a90b54b244853a46b648fa8a6b9b2515514c592a113a35e8217e9d739319d95e33469a5c6bc55262bc8aa4e951c6a5235a238c93a55921967f2a29d89745d376588f57b8c336ca5287d40a740e6d132cba4a93a9354828a544de82409fd451318ab5cc9508d12529d285b3b1042d527f25477d5477da65215293252e33668a09db4d55459098950855e3e77d9477a4355576e2152e31431598e74bd93128992594ba144f20c49f26d02468e352823dc638d153f9265d1c6a55487f35cd93254375)
(k 8 13 0x16551242c913ab90fa38c719f54a47ce74ab4447e568e9a29091fa886d34471d467a988b924f6f2bb1ba0a84555726c88fab2aaa06e22a4739369523440da455d6477a1690a2b552e3496885c97671d945ec56621415c9925454154984549725108aabcc230ca255459528795c8308b27d1e5521c72946b47125d0af308a328992144c93c8a32627540840b44308e3408f2d952861294a0a62815e92b38cd11de3eeee526ca570efa8c745db9c8f91f57d054218471a9450af55211e20cd1409193cb642899227c51a62a53a8f2b928240af440a340fe6d235b211f409f440a944da3576a1248514616ca9495992bd1a2185b2294ea3c8a0c6502b92825062a3bea250545468f21f51540aa4bb75)))))
(br 81
(k 8 16 0xc930c6751c2e5c681a5c618b1a95c7370912e90a4c99669986a719689abc9b94f42e6626f332ea7dc2e424ec5d97255ac33d0d185cde3a2a3374ec5e8d19bc2e5231e8f26f5f26f3f8d9371a2a8ca531898db14eb30febd31250444ceeea4653d42aec319b6a9a7ec38fb9c2764ba95c68191346c8dc7dce39e7e46c3653f91bace3277039bafc4c97644d7e38cb32ecbf528d3226bf558911224cd44a15e88fb9c5ca9c8594b5ae3f3761bbc38e8e9b92e51c54a7ceb216cb6490b5e864a9d3725d86293331873d73c3c5d9474f88fae53244d2612b8f9318aa525067ab90a18faedb643d6b36c87c8c4288938a74a8a829961898c4c4de8f1b14298c8c18df677cad56d7)
(br 101
(br 76
(k 7 10 0x38ca99c62f7133d5248a90b43e5643e7639e5240ce3365154a66e15f3d4547d9cf2993d8427e4e27499a7e2e6b8eb24ca52ad8629d7a35d661050335d1f45d5f411b654c57bee4e30d376b8eb49dce4f61f51)
(k 8 13 0x252a4b44525a290dc4b2cc4a89a222eaf35ce7508c91b2a52f4988a71fd0f688a2a92ee24a08e3688d1648ab5087d17ea55485faa4c95e86c9a244a944c592bd1455062e36e3e4ce4e545cea92e838d5e5f9cea52f436a4e2bce73f8bd4da84937509b5e93a5554a275210a375a88a0a95b230c8797e578e759a95a248498a4e9bafd0f1f6af6490f14a68d448ca0471a1e43dcf311ce4de663f9d74154873a9457b24939ae73aad428521e688e74490b27b0f5491739c648db4ea7c3d9454a51208494a42894e926a55f9270fb4eb0cc91377192944a955e43cd7152e7599c427cab2053a4dd0f49d4a22ebb4550b2429bca57a20487a95b242c5faace71ce71a16a56893d20640d7f3709d7dc9c27d0b52c3d9236c5ec5d0f39c2f6162f5364f64e210fe598d72bd56851c54361))
(k 8 12 0x30c8faec7190fb0881c7d0f2ea9c509665868e91b5c45cfe8f8e387a5cc4955484d1506ea2241cd26a538873a9cab2cc5da96c2bf1868793d1a661c7c9ec3c6dc9d4e192e327e55bacb8ac22744eaa68290b6d7e14aa72acbd13d52899a9526c31b247ed299aec9e94a4f526bf7385e9bc52557471122ad222ed42db48dae8517a61a4e8b88bb6ceb5f92334e1e36c50af4a38915e99a50aadae1b64dedeab13d52956c32ce87942bd2ce66afdce8f12ba28a79ea3aa48bd50894b5c53c5c69c3c9b8c35eb9ec21868ba9c1fc9361b9c5cb5e8299)))))
(br 141
(br 160
(br 84
(k 7 12 0x27b5d11f408d36d0b749d176599a99041334d35b9662dd7a2cc9e93abf0818a8cf9487f2967a2fc951043d4eadce3b101c4b9aaca44ecb7aac5438a8a3fa763e55656214292e4610eb28d7e7119e91196a19ee2439d3317c938f9f650873a771f17a39ce35bcde2a1cf1927749b2dd4498e75e828e6f152aa9d4a42f94271cf59e1967f55d335149bbad6ead)
(br 80
(k 8 13 0x8f53c388bd4c8a72ed0a1cd6f24d5b1f06f679875597a265612b54b370ad2f66e22a56b1ccb2ec63af4cf3fd7c33e6e36ebe29c8fd94d91d6da8d1f633cdea38bd2ad0233d2633d4a9b19e40c6792ed633d532ce8e2f4cf18e2a91aab40853cac429673d6d871584959b35519f3d52c9ca78e34ccb36587353e7a31c63b6e56196e336c24cee56b9e3e53ccb7d885cdd2b3ed5626eb19cc4fdd6908fe4eacc42a0c8fa8dae5953712e5d95b1f3ee8a1c4a5132872ec3eb2c51b5d2ab7)
(br 72
(k 7 12 0x11f49890a9ca32cdb624dce35c7da172755ae4479660fe5859fa92488aa8c99458bf9daf42cc8fb08b9388c34ca744e8755398e5e8a3184aaa4f3d2757e26ecf31cbf49d66a50d73991f8192e29e4e47c7724c6191f52934692f423edba1308e31671957c59ccd1f4ec8fc9e2a2f4a520671b3e7a18e5f9a53aad)
(br 76
(br 56
(k 6 10 0x45b6c8fb0c73a8c3f92628cea1fcfa6687f23ecb1f4c2a2e8f35d3ab708fadd3ab30419fc931ae31127b95b873adc73a4d86ad12e3f861335268b8c37387f0fa3fa756ea5)
(k 8 17 0x17273812876339fd45254935b8a519adb39d4f1f13a51c935387f5bbec7387fb596123f895291f1649bd843fadab95256f5518647d722954e0e61de148f9b36f1b29fbac9345d6e8f16e116b73f89ba92b76c94e2dd3ad70b92e8ab378c739e8e3ac9bb647f1371fdae759f671d3c3fd7c719af3f1c62770a38c95b78fb38cad338fb1f5b93f0eb4292ea738c7f0b78f87f95a75b64103f91ea528d865e89d24c8fb9c66a9cd75c8a5598d9254959f67f256a58e3526aa526ae276bb1f0fe9b8e39587fc291f35e928bd3c526aa38ce78f9f75f23e599af3f13f8f9f655d49575179e88b0c28ba766e8f5b944568b25c86c8b2b727a7daac6999a35d0ab92b4723653d3ec569045b964c6aca35e7ab9b6834d6e29ca563c7c8f2164eb5e3281))
(k 8 14 0x612344dd3bb0a0449991526ea0827da06c285175aaa7a05bd7d639ba9f758c8664c375a489bd54739f681b0a942dec26255542a74274c23427d2e86116e524c29d17b53cc2a5126518aaadca3398fba7aca81b088aadca724c4992e610bd30c8430873944613aa948f91e186daaa937b08ba81ba89b126739664b9f418d6e31d263aa748f8ea3ee5231d3a23ce72d234eabb15867aa5388d71745e9f7611177513a114bd266a52381bb298923f752e93d5549ddd69e612da1ae611f675bac849e91f3173db69553eec235d615556dbaa0435cea4094a714289d0935e94a8505fa2cc26696d42a0424d6e618e3529c55ab9)))))
(br 80
(br 164
(k 7 11 0x9b2dc67abf374f53b1ae36cea36d1a52a144486d2257a5291aad0bd3f84794a49468a2d7d475953b5b9652a6ea36c439ae4aadd0a5111f2a67397aa937244a355a6913d5e8976395f3f849b9d364686ba7b6b51d3b1af6512ee727b1d0ea6ca356e99)
(k 8 17 0x71102852649f913a3a77b95957924f6147434972c88d72f6c94295754d554c86b18b686f6a7d1d534ec2ad022ecd21ecb749d4b79569572f7374ec4eef645eda9b226d88b5c0e2e596df270e65953f5591d6b9654aadec224e73a96ab973a7957bbc7452ce6bd90b2f69f6b16e2dcab1d4513250a39c5cc2d325acc3adeaed3d5b55f221e43a8a264a14aba6742605a5666c365071c29264d9535318e87cef133d2da3885de855a2171f2cb2b0e7b2aa68ecf447c924ca7a9de8424b471240c44936097b2a8f6d5bcaca3917b5a3a2eebf374eec34515f9b8d952cafa5c626eab095abba28b747c6dcaeab21))
(br 72
(k 8 15 0x47d693443ee662af752b66f7126f612d28b919a3aa6113535952b9fa469998923f3313b37b898936489688d319e4ba9765073dae16afcdcb2ceec3454744c95a2ca99326d20a985dac42e3e575b193d9493c7429e3f53c488bda44793b1754629ccf42e25a25dc87ced532eea9a767328e8ee445e8a2892169d8d96c4b7e664f65b0cf48caea1a4a9428695689b4648d2a5322142e95b33115ba873c5454a249d56854b3d0b37b891d57c512653d1aeb89328ea8e33ebf372333bb082e91a167612b473a12662cd752b4859bdc48a9a5a3490cf5691e4650a57cafd5549b78891d49da5937276611d45ea252f21)
(br 144
(k 7 12 0x4fccecacfb2b651e7651e567d9195b55f9bd84958a74ad3b6993756d4f4593a2b451e32b93248599642e3e73a77934b8b75e56d2778958449ab6962f25d2da9591f9ddd48ca576121668ab577452324697d2476d428eb568a32543ed0aa5274a20e77210a42d5a8934d24ce95aa3a7e998d74fdf634c75d1d5315b5f958a3ded6d16173d7e6f55)
(br 104
(k 8 14 0x9fcac23ea516eadbe8a7ced3fc2da44fd71624e239d133eca3cad7942ac35d276958e7173b12d6c0ae2ad5866e1a75f51cfb4ae535516e25d815a54a11e248d228ce2a50d2248b738a54c59064a97d1a4baa9c48879a1ab977a7aa77910b529175c993690a72b9064ec835c8b74a85d95c8354e250a0b741a3ab92aa39a54a389de84ae54d7b2263a39d3f41a96c23423928e29676a9a045992661897529566910b0d3b720ce254ca55b3d1a65f722bc8a5b4864a5cbcaa76219ea50cf94a7aa91ce49c48a92bf371c73bba9374eec212e54ca4310ce8b917499344b9526956d1495a7621f5326e95d1c34ceeea4ec2faa59ba7a9de84a3dc6c217246adc30d4e685715b97ea5152cf428399a447a669da2ba10939d867c2c8d2bec339e6f7910f34cf55b49)
(br 176
(k 8 16 0x49a14a4a8a9ea52a514a4e84ba946b9749b9f4752769d5b91d27a4f6caa78e5711ce7dca50a2949eca51e2f7374ed3d5c52956ae4afa768e919a28d32fe7a114bd28ea5b88cd10aa517e9d2895f4acfb15a49f4b3d94a2421e3fcf51d5249ed149f9aece27ad92749fa27296b85bca46cc9c819b3374793d27b495149eaddf649cb727b2938315516aa9927e8e8b74ee8a4fd2714f0b1f6b79eb2449ca3cacfb9494717315aa91d2fc7051e9f99f0b1654799e596de20d7f2713b529b65599ed32ee27673d54e6659a5b2adc6c8d7c58bd479f76d9e90b216d94f4a38bbb2cac5fcee8a810c352d47959f651c95a6f15aaa3a294c58db40ece11eaa47966b91b6528e70f4359fc955ba6432d6ec99e91733c40ee28ecdcb2cf45fcee8a71)
(k 7 11 0x2e49de156528e39f3a389335d0d75b98e3ed195e8d335d722ca5baa4b90e2a986bd5d535ca6762104276de339269911e6796ea956cf44c8b92b40e2a9b2aa7b19ed549f90a56aba2a4c95e4894a6aa17e39d522a572ada289fd94a9a7e33e6e23f4794d548f98994d74a79af55cd3aaada47c6ccff12ba8a9266b956d14e371)))))))
(br 171
(br 91
(br 76
(k 8 15 0xe72572909f5c8a514bb12b4e33d27b1d0ea38cad9e8e34f6bb19117aa9f66ba4e9b90f126ef4de524f4a745494a4e3a28cd338ca293d3be529ba4e2963a390b99ea8b6d1ae93c650238d1d49c85ca4c1cdc8b91e7d927ea92b47527b29b33d38d8435d8662e6652c71a7b379489bd9c99a3cd78e885a671d7d91d8b8974a53f147370fefb1866ba534b1c69bcce3e156d30cb7d9ce6dccc65a3e1fe6e8c91f6bb0e4f412668787dc7d23bd93d4dc7dccd23b391d2671f23f239f915336b2abf1f07f7d9cf271c723c290b4ccbe946935110f95a6e8f93724f1fa092b0fb38d049bd462a4cd1f8e92354451ac25cc56923648fb8ca324c5ccce7aa1)
(br 86
(k 7 13 0x2ba1459216712e21fce74a8b238ce223cf25d11e26d37389147198624d362c8e23ca342154a24d9a43a0424ce30728a8c485a834f1299890ba4c8d0a38c3f974a5388d32f4f248c27d16930e77d9fce340ae42291a38871a889d6248bdc5299888d21471a08e33ac69b348740aa44e895a3f451c73dc48d72a4759ce9d4091524f3dac91f24c57cce82a1)
(br 66
(k 8 15 0xfb20cd338d3307f24ce33088224c69acb194097471979204c2476ca1fe2a42d37948c43f92b3ed265052969a6671d3c9092998c8c95a6e47c909025d25671d3d235c890984699c6811ce719454a4848127a2ba66714eb6442d1e47cef9490b9b9192167f719196248ca0485ca442e52a4dc57215d191fd1a1f634dc6512052ad11d6779f63acfb1652430b4b946e35c89e98471944814e84b946e3136ef0e2eb07f9bbed2ac915e5ca922e67a34c3fb8cef39e524a49bdc4e24749ba7b290e39bdc50259440c5443ce7aa92bb2ca43f9573d1d649a76621c43fa947dabc71a1c9bdd49da7f89a88ab29eb91de8fca475cde82a917236c32e3e8bb8cfe21cc94a92b146831ce8bccc51a6f23558fb26f2320daea1)
(br 176
(k 7 14 0x22a38f12b89374ad27949e49ba56a3a524ae7a28e2a24dc68125628e2a9493745dc67d1c61d4e29d21628ce3408e2126811267926e7d5c90b1df2b4a8529747146b448ba7a42e6e22e7d22ebd10275a9490a7656d919a3e8d928c7d8853a3ed7a1c451d2d274ab241fcaf22e979584adc67d8d495a8a3f9ae714190b04795c55461b24bcac989414b9c526a1)
(br 56
(k 8 15 0x3648b30d231b257b8c6887f1f5721fc4ab248fd054247d2911fa0a853b15216958e31c63f92b499b2b92e88fa6f0b4ecfb2193f4dd2bcaa5c4cd7264b344d92a1fd432711e20ce73ecfe4cc8f678a892b949f48f9b99ea9494a55c61a25d25526334a52053aa9165b4ae29096545471aa471a84c99889590bb8d5495da495877aa662b8d9652256b8ca6ba2537926391a2e749396d71a2a23f4523f3fb888f8ea9d24ea5a091d1e471a94719554f652a2a5471a35a21f49d6c87d12e95648256b92e87f52ca4175268f15ea59b9a2a822bd9e779239f8d38bb8c7194a9d5492347c6cae48f28a9d23e5165691a42e350e2425cba5050228c9723e9f3e91a38caeb454a4c53b14498a043eb248ba3e9bd054211ea88b924cc28a9746990ba8a955375)
(k 8 14 0x253710e347e5226729aa93fa4b44bc88fae6525248d6cc8494a8a2a62a0fe8cae47193f4a5025c8fba2aa6cb31232a89312f4956491513a615057222c9f1464d9e4546f65593d3aa94528e738cea95688cf38c5be568fa7aa0d746ca834b49d421c6a930a54d055108f54992554a9a088f366a2514849e8b23e828e7a795c842e52512aa42e52614a8679f479548e346b44bb89072288e34084f12e87984796c92332451944308a0d3d23529d4989e41c8a53e9413aa0572184d9324815e8a334475b8c91a1e574748fa934139d42184204793090ba8a95520c2d91a28d25664af4bc91fb29b23a9453c91f51502b90e350499d44c2455a2126cf34c98e651a2e4a4b44f225cb921c71c5502a92e9512ba751c68110eaea96d91c6505b2504a53a8f2b92a2bd2828d1c6aea96938e38aa849375))))))
(br 84
(k 8 16 0x1a467992409f44c48130aa2a511ea4af4a4999516620e794cc502524b8a8b310ca184fb511ce8f8e39bd049891281ba8e31578f58d5150411e691e67a9db4451c4974718fa25c9bc2d0367a2e2049328a9ba7ca8a5c9ea3e1e4dc3eb6c4b88ba3c815293638d2b4dcfacf1367f26e252a58fa24349ce1a53e39d029d5f84fb6c6da9471a1ecf579c4288cf4089b136a324c9e87d9b93a9f07f67a1e8f648a8a76e31ce8fca440a74759cf375f8e3204a1558e33ec719f61bccceb1c67f2629bc3d5e850e28c8a72be822bce743ea29909d21737127297389d0fe9f24c50a629b2bd9ead)
(br 76
(k 7 12 0x9d96471464a4a4e8e91d9b93b4de5249c5e8ab1cca453c748ed1519408ad38d8473a6627aa4af4ab2b6164ad334d8bd4764ea122e26e6e42e3e4cce740c57a9efb1ce81cdd1f4664f4104ea06b3cf64e87853bb21c71256cf5274a5338f8bd39c81a3ea723eec96f569652943e6f51)
(k 8 14 0x26e4cd0b478e394b0c81afc4baac67887b8ce2af14e529ce49d569519e2c8cf388f216463893949c54a2948f9fc93348cf19e712289494ee723ecf40ab45590b31c67aac7dabd4a10361156851c53ad91c65391749d1e38d7e5790b558a71464d9178ca4ebf24eab4a8878c39390f42c436117e57a153a14e7d19e3fa157ac915e3ec8fca4459468f2527190351afc4792938abcab528a520442d5590aa28509f5f887a3293a955e714e83fa049bd443f92e42d0b215e9293ec94dc43f8e249d035125645ce38f9f72156a2438d413252710e679927f19e9b5784d9ce7f216ba93d40ec235d032bc739fd0b275589b6245192710d857a33c9ec3c4b88e24d370b0d25e8e7409fc73881529c49ba625dca59e8a5a0c9d5aa1))))
(br 176
(br 147
(k 7 16 0x85a3a476d642eb2af894a3b0b39d03a9cdcaea1ed8a2e5f873d7c81d9cbde1c4c94363ac90b3ecb3abeb1a8481b445bebf555454bc995d5662a216952165f9fcabbb8a121e30ef681d65172076f2feb73d12a4f4bb649175955350cc485a56142952ad5b9ea321569f2bdf73b13a0a26d31d4e27503186fb3f8cf27ac69b420616739f67f2a68a9639eb1d422067da64a52a68ba067da85b341)
(k 8 13 0x85cec2aceb0ad57e06cf95a269dd3c286969da42217451a7672822be8ad72bea0d545156e33d36a19594f16ea198c5c7386b56d1d52e7a484b196650cf457d6f4b0b716e9716b5b9676f57616b6d144c9662dd43499584eb2495a76a198c3c81a1e2f438e2ea14c6da20629532a4d74a7903a0a936f17a1cd7631e568ed161613e61c5d0f3ec275f68be5c4aebaa296f5161e5dc2cac8c38bdb56e35c8f102d920659b24998c890913b7a0745af842f425783fbed0f4cca45d9f681d7c85afa64d4ea337))
(br 76
(k 7 10 0x13b0fe8fb6256cf421e99c2e9249c85a57496267a2174924f3dc093326693cf722a115f4ed294ce3e87a4f510b72f6af40c63ccc6bd2e3e2670b3ec85c7e6e2dc81abc81a3c5b93373a065cd037d9fe4f41)
(br 86
(k 7 12 0x11f42c4bb3cbb08525d9e5b91f739567f1ce931c685a8243d027390f10f4b946499cc87a629b678eb5eaa44285ea574524e95cf712294bdac85e9564998449a7467c5437926529573d3495124e8fa573d4085bc7c4de1681cac999f68195727a0a8427694a06a233e4249d4289)
(br 66
(k 7 13 0xa8a82b72ac4ad9e8ba1ea5129409379091fa890f136a512b289029d98b245b8e34ad4ad112a14575a89750f69d2f642890e79ba92449539e8b79485796f295c4e224f3d24e73aeb3324f3ba881db8d3754d992eea9a2a43eca9eca44788238a76624f49e93b312eb5140927127a9b9c99cde82a919e5296633c3fb6ca5578db54895a74e30b31ac873f8874a9636bcdd6e40c67c9d56a1)
(br 56
(k 7 14 0xaf12ec91c64f65654592a51265156e9d2e2a7857b3ce7a98a99cf314f53ba8894cc551a2885adc3fb9c93b3e825549dcc545ce93d5c55111f9490f45dc61eca54ecc493d07125042ed945bc5493d46eaa913a5488f256af52a249e91d4f41a2dc64837062a33d26cf65462a6254516f314865614ab30f6af1f685a4e95ade82a1)
(k 8 12 0x12b1c73b276814844a9152536554cc443d4a277514c592216a5689451c73b24e2ad7a95cf485a7647e565be4f41508505b24c53d68a942a33d1f73b52da264a541145b58cd114662a8a82a92ee24678fa544ea40917137376c90b6497a1c65069e4750f95adc8aa6295a269b0fb8a97727509451e4810cf34992409f4409949ba82bd54941292d1324bd0a28926e23d9922f4598865a8951514894091f4de82a92e95138c3ee42a8a82d9242c92a2892f42056e48d134d9514c54193a849375)))))))))))))
(br 125
(br 142
(br 94
(br 72
(k 6 10 0x41ccb18e658532ac9ec944f90ecb3ac2c41c9a1cc37a5cc731877ae451b1c7346ed625c59a64f2c50c543859bbd0f4b95e4fa4c6391f478ab36d0a89)
(br 64
(k 8 14 0x51c7c459468f146478a323c6a1279ea2aa12482a96f3d324b9a68472d443b2c2a52b26d4673928586a3651cc51b024bccba8a82a94287325c43a5e850da42a8d32a70a385a2a28d151474d21725509d428e7a6cc61cb685d942fa174bb08a311f4ba6897d2e4a23c43a6c4da8d9221c8f14643cbc209468512f9e92fa8c9552bb27a3acd741e5e4f5de4bc6a35d651374b1ecc9146b9a6895d45611473d0db21d53591765a8e6919e64a0caa91463ca42b942895a1c94cbc3ea8c32cf494d64794ca4c538a721f0b2a59622cf620f4d1245d9b643c951e31d3289)
(br 160
(k 6 10 0x32375584b6a34852949e85d926ea0daa3b0861a6a845b8b7184a1438c091bb5a52c528aa724d469912148c30d346dd0d6e24e364560eb910e1953228ca71450aa9)
(k 8 14 0x9b2944da1424d6e4cd0ab919692aa46860e6590a8913751d4b4386b9e84ba9c8916e9397a6442cd61ad921ae8f23485548b5a648f5c88f1972f15edb4492f2a4cb25e2e512851254385491253ca65e9930d44184699e92fac88956444d449588711e799eaa3892485f3bc9ba7a8f1b6510f389324a7861648c94f4a22ef122ed3d22444c54c5ac9245195923e5e35b091b0625a8974fa46b70e627d0ecb0bb9e90b3a8bb44a3c5398a144ea9ea8e4a14e44924b931230d15810892ee8e4bc93a9e7a28c4491aa724e6685d843092f32d1351a68978b73cb144f52ea718e890d7398a78d88747a4d32a10bb23ec213e2bc43611274d4690b529612c2bb24d0a0a45ddd428c8f5d8875392430a7b4d508c50e611d0aa71ae935c8db1962ed1e4909746d1e65d3429d968da151321))))
(br 97
(br 72
(k 6 9 0xc54548f8b93153247cbc8f98a5467a4bcb94289bb154647cb947c946292785a2a8fb2c3254e63a1f1b)
(br 76
(k 8 13 0x52c8d8b752cf447b34a398a94cbc878e31a6b93367216a8728695a8d3d3364a58466a252b4f65e314cd6592f324c5334c3511c618a93296522de3e8582118c7911228d272938c4bc2ec20d349ca49588f3f9122bd271f38c5bc2ea2710c51ae7a4392a5859a314cb2895747c51a96b923ec918e8fb34822dcaf294658a39eadb8123fb938d0452929ce8b95b471b28a54550a16e948cb44ad48fb3429e7a94a970238c9dc2d1f456e22af0b1131f38cb3a5eb918ec9336a20e3812168281)
(k 8 15 0x11f24c9b13738a7c4d93e4995e42a36242af26d1e5852b26d468d143948b79e8850a39e98a71a08949467114681a88a30b28590a5465a82a512628d9a47ca1b8d45273370713a91b2913e810fe4ba5e8f32d1b08d5d91f3f926a34a84bca33fc7c73a4c3fc2d4ad10935b89f126909e48fa06194929e5268113ea5518d126d1e21c8f0e692a044e5267108f3892550d2f40d4447a3656d47210ef51a374142ae4314cd12a5291ad113e57a5e8dc8450d1f42ee224d1f42ca224c57a34a5949c4a8a9a43e868d91f92a05464a42ed4494a3721428a514e8aae432ad51e314389a27512a812959689)))
(br 109
(k 8 14 0x24c62ad4a518e64912a718aa913e25c875a94a31d4e549ec4f94a27d52711920fea75c92f1c426d7254d44a12064a850c542d4220493294a72bc4baad1231cb32bcab295220e32915e73038ad6528115eab54b2c9492f5391f172909225d18e489d4a51f8a50e2a918e46a84912a85ca24a9172224a9a89c4558d731ceaa118e912729495741a38711d48d2952e50d2f29c4394e64aa4539a6b51c6ab40a8c29e9a38c71d647d4393329e76558a324221421509d4a527642a3e815c8a754adc26d722ae859392734f2263eb9b888f9ae4dadcaf22491324538932263e85ae69a51d4116f3d2e3394392f558a3936b925e8faa6528f)
(br 100
(br 83
(k 7 12 0x931ce991323eaa483a941fdce57a0649a3420887468cd21cc2628afce62a21c951b67aa10cd4c92a255521dce34f45dcad4218e992a48d30d44237022693d3098d545153153d50d044786d1f54241d4a5d4289752a19aa315e50a3d1a254792668da6c843f91e4598e26d4610e5d0ca9949552811ce5189f134afa3e6339ca565857cf50738d1e91)
(br 73
(k 7 13 0x4cd4755c32e66858afa1d7c65d3c27b4d99a7695932252b72ae36132cd1e48792bbc92956196bb7393e2eca35b8bb57cbc518e36292b32e2a0a35f286a3d34ab206a5a36875dc1c5999623ca34f8a35b8ef57c7c779213ad6e578a90caaba3d970f)
(k 8 16 0x2e4ab0ce5193719d1b28d0ab727618eb71472532cd70b16e8189f2dd0a2cc5bcf45bb345bcbc65a8e3e0e651b2e1641c9ba8c334c64ca525591f2bd0eb715643b2e2a7f0a34f8a315eb70f251a5e90a7c519bd0b09f83871a556e25596204b731d4663037ce6ca8a88f9e93d32d2fa8946be4bc4daca850429d6955bb2c97c7c4fabe52146a52349ea8e5199692a7c90c8c4691f4fcbc2bc9e27a95236da18d29a0ade9a11aa31021fd36584e747d5252c1c979ce32c92d2d3d4be3e9f31cb72bd0e2dc850cf0311e41d0aaf55aec2850a2849b51916265de25e5daac50a3e97add0f166ef43842aed0f1c71f2dcef4f81f9232f4844fa526b1228707e35a8d5ec5)))
(br 133
(k 8 13 0x4dc5dd84b9d35570bb51d0c5d8875cc949391a27743137349372053643d352a1fd294ec875289e895168d71ae813ad349ea9651cec24e9a65a4a87508a1297434948f90a5d19aa5a04a55c9431273b2ae875488fdace74a4a590e334a5d0d4da0aa26112e5c9c6479c4518e3a58d79ea8434c8b6b98e2547f24d9a1fc8765a0532b726653e9a25cc7a18c72bea793f2725d964f44cb364a32c77b1c63add46ab)
(k 8 12 0xaf29257a6451996a119a4f52328d6e19ab78f9fc35cea528c74f84f1d515468b721497a8d561428d2ac8732d520874094aa321572bb18e10e2359a2058ea32144f90ecb5d849d02b50baa90de28e8e28d02b994a3e89272508955b94b1433292fa79133325f295c85caac5793394a2a8fadcb3688a11767f0bb978732ad464aaa497933a7d0d9628ca14542651e8d8b75c8a955ccc5cc7d9a9314228499aa56e1d44c9949ca25722dca9658a913228d44a1153414859aa7))))))
(br 133
(br 151
(br 91
(k 7 16 0x28c69a64255a234d3212a2ed3e51b449924ca41c55253d322d53d57453d6a51d35a24ed435355d505211532524e77a56aecf6c230d2362c6d21e999b8c92649494aa0aa68a8116121f29295322672912f41548854a53b265929d13a28435aa443a5285698bd15299ca4875d929264fe1de994ba3c2e6a4dbd7648e6620c9793aac6d89313249a1440aa5a61df4b2a5463f8938fe26526d312652b0d2eb9)
(k 8 13 0x9313d5997acb36c4ca96264bda3a6e9389943b0c132b328db62e45ea649eca49ea9586970cd2534b518bd25c2ae4a852b49fa3d7628c9759bbc4a5a6524a5a4f4725c87129a89a337618996d93728e6dd2c47992bb8f85eaedde9f05d51d2e23c875d8b91ac879768710e5cdb44ca0d2624d3e17a5aa5db623c5456a25d72991124cab58648c27ce7270774795abb24e9755b5c47d024684ea054724d3224e994a5b623c87a64db5290f2d439aa487a8c54521878d7a5a7e93a5c47aed7a24d272ec9f92993a6439a3ea326e244bb9ea3d920cb939cc27ec3939fc972ed56a7))
(br 161
(k 8 13 0xe729ac88e721ea9d36a219ac71b73343ee29918e948c76490f26f4d2a3715ea3c5345dd164291a4a2e4bd13ebb9486f28e9ba7c8f1929994595a462f6533f6393d495290a163aac95af4c3779252f4a6a56c387a8c3994f55d3f519294b864ca5255d9ae2f55714a5ecdc4854a4a57b3f638c987b2c9286923652454a52434d1dea7a6e9fca491a6741559232434d4a5416188109728e4a90dc490921b5a8e91d35415eab44f9254a533252a5a676f778b2a4aef132d7ab89f24624d16d7252efa78a6c95234ce8e29b2548c99a97299b8bd29b2527aaccae1eb7)
(br 166
(br 91
(k 7 11 0x4f52954c38dc44ea524a64f6124e47865cde53511a652e521fd491b76f0ff1f53e4e334c74cca391d049b93d9096f2343ca664a0c74aa8aa51326921e3e49ca391a842f5b66688ba593b0d793a47414a47629f273354b2892949ae415e3e25523a4a424689524f3d4ce52d1)
(k 8 13 0x1411416394e9923463ca447e5250449ca53b52893aae894692748c49ca532c31419389fa96424864636652ab11228493a439b1d86b2534b1133d13d44c84ce51435d2c87ac321b791313e5dc7d26bd137a8ac220455a445164229d02545214f542485228f2d62ed022468e918ef49ab4204ce28926a35e8bb18ead14e5ea4423ca35e9b631d56a1468c70935e956a11276d95624d863bd7b61126ac9b69196f26f4b336f65aece516a7512b2a295955e7643e67714cc9430cad09fb0cab40a75121d5a214f21514db28a4a54ec30be4cdce93aad4a0ab52a4429d4aa1a0849ad43f92ead0975a966db27e1fc52d864ec326694a4644d2393aad3236d51081288a525cce27ede35d272127a23d0f29d0225ca36d92631e46a10614494e43d269923e4f91f504ea12eab23d1249a457acb))
(br 101
(k 8 13 0x15d1538fa42346533d52489a6f452422658e87cfc918b4ded6f9b91f9f89916f292f463d7e4f411b15945cebe9dd667a4f692334b19fcb190eaba08af9b74152439e8b132b3159989ba6439e9eadd94738a39b9639d963a0d549fd7449d3eaf95d878a72ae7f3d949b1193551934590d8443c9d2b45daa50251490a44a923e9ba852909f8fa6e879524dd23715e8a328a28ea32926630e6e4de4f594c8e727a5466f0f2a29dc9d93250e743e4a919374ee4e51493d654a1d49315aa112e8910f9e946a92be9fa7699dc493d957a1468f266b724ea764821d8f230db39c81324fe2551f2727a264ad53c7e8357)
(k 8 13 0x14f10e50c7d4528a9094529e814cd64938992ae7a9092ba2b249e8ad4ad23a2a42bd11e099b79fc4aa3c6bd3e4e326425fc30eff375246b9474f9186da6461a1c31d322650e9551454dc63f4108f489370c3455a4b493f3d1b651d25424f4478e728ebf4590873a7c22502ef34254d028fb0889d4d232cf47157a3a8aa4aa33308151cdcaba4251ceee22774b28a9d85e9b74540dc45e9565b8e73893317a619774b40d8417b67518a336e8a1cea336e662f45ecce97519486d899a591f51d148f8b7a9a8f3d1473b146146a1c889d15350cf555908532aca39fd5bb0df49da1e4ee6e28d4ba8ca4afa4654e6627ccd9b8abccc51d168e9ddc5922048790a43d212856e1ce8d244a147b244f722448b71b6c71a68f19aab508d715a2b78a451b22d482214b24497463ae275408c92ace748a66b325)))))
(br 109
(br 148
(br 76
(k 8 13 0x1274943fb2c4b8fe49da654cbc97adc4fe4a8a943143cc8f669cbeca4eeaa1ce49d8e6bce473c9449dceb7133c18ca49cf68ab2c329273d90f2dcaf959a72fb09c49284e94f2765863a7ce75b861a743f9a6a7979335ac8ac9489d0c43d6e69cbee24ecb09279ed0ca196f4d29725c0a04368d32e92fa28e74aca19eeaa1761a39d278a8b512744a74c099295a685bb0d0a31d1524e8fd954d21f2517acb13a61adc359864b87f9297ba68b7a2cbcc218e8fc94298eea7912cb21e6994f93a8a29d1fa6a4b2f408c323f6529e8fd549cd0c30f063da2acb0d7959a72f1ce43d268fc944e7062bcb51d4953d9a74d38d4493927b58add948f99f30c97939af5528e6bd1672276e735ca784edbd4fb0ad62ff654f6ce1fef727a191f50c73a668fade9a0bd579ae9316e4b99249d866ba745793d54a4e2e5a6a72669eb165f41)
(k 8 13 0x8b2bc92a144e9368f21e25471a8936a1a8c38902a18839784e9d4a59c845a747d2f451a04978719ca956e39ca30fe4865eb74289324a2be5ef553c9b47ae424230ca52f6c327314528711fd03430954956a1c4ea5ed4596204bd2949d478ae90a6296a71484a193a81286a551a246b93393a1e21e9749ed60ff27a18d79c90f50c38ce54629f335ac53dae2f64f4313a52ce56e204409314fc7e4a2bc5aa5ca723e4494e8f14e8510f4e94eb71ae628fe35d1253a8e5ea9))
(br 151
(k 8 12 0x4849f24aababcd72e6a391a5154a2a52149e8224aaf2ad27234a96492710fdc90b510b34cd0438902988b7a6a82a515ec99ea74598d35b854b268a2dea627c57a64a55c8b9172a339c9f04ca3cb9ababd2618646d34244a957af5122be46952c915f412662cd1a5bd353b1f15625cb75e9072de82c5062af440a8f4d27ac992852b4c505867f1924787f4ea8c3251e52abe3e2bcc508d578d751cce422644c8cb40ccc264a54e89955cf41dcf52253d4cd1e4ea7)
(k 8 16 0x24e5b94d4fe4b3327f1f2662de422669d9394d13252ce63f4108fa04a113f314a7938c72863f394c89fa1e4fc9c9394f1f23f2b838c518a69953252629588d133412963f3950d4649414a9d6185599c9d4324e5297aa0aa59629a316832714b2b4942f58e4e92540c7c5e97151682b924e538a362a845393aa95bcec27e8e578c31424c986b7938c74967e282929419c8cb494b7a6a766627246d7cab8e30af9ca4a494e2992369a534cba097b511964faa44ee9a9caf629b6f578992825eabca3ab94199ade3e31c9115e65a8751564bd09d5b8999c8d7a1d062a089a7ea124533591468396ebd10729eb7ab849d326495338d553f9c907a1d058b23)))
(br 145
(br 97
(k 8 15 0x5d89d468c94a45195a993fd4497a525dd0c94c9cb78a321c994a4773f91e9b12911b1f5688fab525478accfc8a9fc4e97a8f08f57cfe46c7d322f51f1767117647a6d46c70a6a823092299a88e7a1838ca0c7d2f4cd4451a7e5066e97d0ce2252e74dc49a4b1f08924e3e5dcbd1a1472f62844ca52f112ad2524e6829993abc264ad93899495396394116f97a34a08cbb6abe7f282c58fa7c2ed7a27e89236b9948bd2e68224b5150428e82c513f9ca4f294cb5c4787f27c8fa8d2a146c513e51a550a38c9b4e91f24f292b4a69268d295a247d2f5c91f2ceac91f6694697d041c5674aab25199a97d448aa0532b7)
(br 94
(k 6 12 0xa354451d0d1513e46d520e6a350aec496a248686892ea28db22b24be8375146566a3250375199626d6e479174d11e40a42855d8cb628bb41d26c9)
(br 100
(k 8 13 0x23c8f9fc49acc979254289b21ca89367f51aec2c67f5d89b214cb26e8d996a32ad0e23ebb47c1c5d85da8c21d772f8f8a69c650492dc54d9baec28576ab83a7c47d3a39cfe0c6a35d88f11f25598a355b1c5189399a524e52518a99cbdd610e3892142c1c21e5e83a3d7607e51ce44e90e47947250ff07638d118a9b90f2f1570724256d0f2765abc2153e4debe5451538e9e4c551c68c74cee62e73909b9cca475d3453d8e93a67410a18f91faf95e5069e87b389f4dd1f18f7509db892a3fd9d4613a5195f1f137331334e91abb6694d126d10eaa694643a8443939509a351176438e32090341ac82ed554509d93d36421d73314f75b1427475b8951af91f4391f51e9a2576555aee5eb7)
(k 7 13 0x28cb719a6c8a344aec548b7428a9c48b921d5b4125e07f5b95e56b362a32e3e6c9510cda896f1f3669a456b2990d9505762ee668fa94a88cb59c4ca8d599ca361725b9d444a3451ab2a0a669a16e83146af17265a668729))))
(br 148
(br 100
(br 151
(k 8 13 0x9d1322648742acc4291e4caac2153230c5d8ff5150d4628cbb4e8732cc51aed52e743c0a3af98abb8f8c587a7c498870a34e9335150cfe26e8f11f5150d1a3accb0e285629774dce754889a744ea3c9993abc7393913b2712aa9658e70ef5124e57953411b254a053215e3f9536111b313d43fa62a0cf51e1ce9c9768d1fd43102174bb43aa546a70994cd0f1d6a912aa31d6af498a3538710e2a30e2af6289f146850533e90aa9126429d61dc9f6190e950fa7595e43a357650d3325653cc3512861b546268c330d052111a2ca7db0a049ea562088740cc53ab7)
(br 156
(k 7 11 0x31c43d9d4b1ce2ed8ea304fa969521d3d5b88d23e46add46d10fe4ce9689857a74a92967a52d130655494b3d1cea3388871cea368d847597b5645bd2d0e18e9932e26344639c52a2747398e71172d151d44b19965552a39c616f71f1ce1c58f6751991236e73be9741)
(br 166
(k 7 12 0x4fc9fcdc28c51a9dce2828d26c9fd0cb3c9d86a39571b0e7778e7af8afd2e6230689dec409329fa8c947389321f9d24f8723ea09a29551696585431df4f908a5c7ca1adea5cdd27b391b43d27242a0a629d2f446e82999e93749eb2b723e43ca5cdd6e47c71a88bb4de8614ec32ae4ecb)
(k 8 12 0x484b3873adf3a712ce28ee7aa8b79eabb6109b73967297c529e1e8fe55d856e8516e16e30c833da0849d84e227ba51c473aa5029909343cb73887aadd0a505324fc99d7d511334f56f3726e5bc3c2cac3af9219dc9ec24f41fe4eaf24eb716f0fb5b2c52c857794b5b863d7c9ba1eb70e7c39563fbbd0239d3715e4f5cf8710a7f18b5b38862899b39c451846de561aca06e216e89a8c17ab7bdabe29ddf4b9890f32c2a481b3a8c73a8f135640f4e7ce8e7c3ab74ba8c9424d3b5b851d1d3f6393d24b6752c57c4c6893228ec292a8a53eab330b74e94f3b7384d89f73a8ccb2aa57caf518e7a5ade6e2cec32accb2ca584f20fe999eade4f43))))
(br 76
(k 8 12 0x13961d1c51a2a3fadc5198665a4c448bd5f4de30e8e498795b85c83961d1c3ea5ed7a2ab714661a4ce3610bd5f4de30e8e4bd6e498619275cd1d592dc5ca4ca230c37a24619969312649e5faf18665186379267b454e3510a95e98e5c89eaf4b93789d1469e9fc8da9d6e5552fa38b3236b70e2c327e6bae5274124e28eaa2de7a30c4eab249b2cb72b6864ed3d56420dc45bd8426e9643ab3519296528f691a9b2a8a9294baadc4a1a963bd3f9ed8447e962767b418d853d6f655155914b659276184ec9f5e52cb93d8b7538872257b610b9a7ac25bc411755992a8b5129ea2a1a9ed065e81)
(k 8 13 0x26d02a30a740a3c5189b40a141fc9b5187147ad426d4663a74988a698e7146ab42bd2a2549356865ad4953a9432ac5ba5449ad44e926ad408ab254ad46b443788f27e8e214a34989d5b8932dca29465b95b430872decaa2927aecbc3892f3f96e4dc95025f4a6d1ca1936a75eae42ec5187165a053a1a4127431fd27b0a4a815a8a3214c194e3d91e815c8638e28d0cb3f9de93a8646a055a4cc97d45210ab4788b56a057a8915646d966b93a0f2b73f92f5d8a3236b71268d8ab20e8613a3cadcab97b2d02126b73451a28d2f08b8da860f53110f4197a9c174ad40a257aa9)))
(br 160
(k 8 13 0x1433732c658bd5ec4ca735f5bccc649766c8d99e97f1154add45db3430ede77cf66e19254a9d47364ad952bb97853b24bb0a32954f479c96f2a4a4ab72f19297a544bd7654a72a313216e9d29d52cd99c6c5e8ada6a722ec8dade28ef6999febe17681196c93bc978ad4c9fea228c9d2365bd4b618819da9e9912a51a8463ae56e4bc51a5e9cb245bb3451af5531f0c35b8c3156cb13d61c7cfe30c2cca7d351e2bd332f2a2ad6c850ab450adc3f902cb5d8992548726650e8e2559247d4f4087152b354b1ae529926c8b7526665dcbd3b272ea1a4aa9843493d20a549ea8491a694f143851433d123554285ba4f1f0b9aaccc32d433d5293d1965c9c42867aaaa1502142bb29d7b21)
(br 157
(k 6 12 0xa7adc5babcbd0bd2c250a6d32839255688d1572797921a1b64a691f528ab47d155ea248f88fd1cb724ea524e8da6851abca918699add929d0b79988ba38b72867a564b78a8bd2de3e2de42a7)
(br 163
(k 8 14 0x11324e8f9ed5729cc5aea838a3496fa46d8b23775177070b734672a8df492e54ea2676154492a72a8e245caa3b924b954c91b226a1c948d99a89a7b7d20e46d279cd96be4cc51a668fce48acc4899898dd1451c96e2c90916198e2859a57d4344c5f5b3270a13d94e48c7d4a31c66a3f7116a6ca6653d8435cd992a4e30e3f51186914c849c7d333645c64a8daec5de4aa764d348a86c98e9917648b264a0913264a56b64a8aee4f5909b929438da3e4c64e49492a7a49546758a840cf492a374b24aa31472f5d8509dea1937252671525f1f53897c948dd2450cf512bd)
(k 8 14 0xd94f44ec4c1cc9c5b94f1f26249e7a2a48fe0d0e56ca2c7cd924f3daf8b347c53cf5324953d54449e7a8728a9eaa299266aea8a9caa2495279ed7efa46c9ea6429d5293aa2871279ea629cd7eca274a2aa2bb2baa8b64a2a4b33b8b24688a777a865b8d9938d147ccd2cc51aecb74697d2266ca3e9329493a7a8fadd324955b1de8d892add3a46d7653ccc3ae7265acaa7c7c3b8af1dcb3b0a9ed9127b097b47d1349ea298cf5934d166a1864d85215464e4689716e1cd1aa12a5762bcbb4497d234b70a59ec6c3992f1f23f2153af44953d538d14f525484929514c95b276c88d48450c9d7759)))))))))
(br 129
(br 94
(br 136
(br 166
(k 6 11 0x1272f29fc95310d74cd035322657d434fe4a989334c6c24cea68f0bf6c8db99a8e85aac778ef19f6f98c6c2fda66b8bf619135d8d785844b0d4f37)
(k 8 14 0x34d674cc2cddf4f50c5f857cbca311ebfb0cdc2a6bcab2494492b2ac6bcdd43390a323c95ed481489924bd42184c91de28d3691102a1ca87932451a86eb3112f2ae562ed2b35caf15648992bf9bd44b3855bbe9e27307a18a346c51aae571d25e20f4b2173b4cd3f5592719f6735c9391a7d0d78aa85023bd0b5bd4f29ea9ccc77a4e54ebf3f4794b186a318685adf2f9b841e96a1a3ca1a66ab2869da67531ae998c3adcdeb224e52d2f4092f47d8449d5652d1f6f15f7795e6bd4ca589f2ec5dabe5e519231972f5fcdea25ad7111eceaeb6998c949892fa8a824bc6ba06a61df6f27ea091798c546ca4f5151d0b559432275129ea188d9fc95392a67052331478a156c5f96f95a87414e6375d))
(br 80
(br 81
(k 7 10 0x2467d21c8ea3c8588f48c6c197152d2afcf63a36e5e91c1c43a364945cc746dcbd4e83c7c438bb858cf8ebbc206f219e85c951348ea24bd1b0fe7323c43aae2a53485c9429937393a8eb50c2a8f2a914f0b26e7ae7)
(br 86
(k 6 9 0x19e9787385cf459a2633e962055197867ac298c5ce70cf3590f0b9ed348a8cf5465e27c48a1c73cbe7b41)
(br 76
(k 6 11 0x11e4993e7f126790c20e66145443a247a1fd4a42cfa3133d2255136a5c44cd24488f3c89321d131e47a24d4a33c793691a8b23a33cb4a8a9bc2e7ab5)
(k 8 15 0x1566b126409e455a1c25ca75c897a24bd8a75acf50234c875592527625f75495619e8c59cdf433d2f9ec74a592fc68bb44859b3e7b4d0cf4ae5e47d3d6dd06367b18a858971bc85a1c9ea1621e5e57116498d83794f17399236349799f5114e752168ea24548878e879858a797cf50255b2c698c58ba167382460ecf39ccba592322469997630df271cc6993e5e17639cf5334c4a9a5e314b0ce52f83c741cec2a694f978f59c94d98c6c83a63231072f88ba78e71f1ae8f9ce25ccf39d1f85a4625e5f256d84cc9b65c5c67961a68cf45ce7accbe265854508a6da5e91c946d94539d2f48cd3390ea23649c2ce79ed3493a5e7390791d6452d612e4699c869244b9584921a6364f561978db92c74f233c8ea1636d0b3c8e6d314e8f88149616b51061b8de8fa168aa450e8f))))
(br 152
(k 8 12 0x1b68f28c93ab456d1c19e858d8bf545435195a6dcec54881649712a642d96d228ac9536964ecc951e8229c8aa4aa32b49399e53a2a8f73829d4b5055217f61535228f24ecb14e57a8db72f13617f41137655350a36d69153411766cd342a6e6b48dba0a9b2f478b0c654d17741324102a96798a91658c7cf4bf4bc5f88f9e88f4888d6cd355b1724a4968ab68cba08bf32c23ccbba95342cbc46d525cce6ca5445f9922fd52cf1b664aeca8a4c26ce655b669b23)
(br 160
(br 72
(k 8 13 0x12b12f85cf4bec5423d9e28e164be2a492365caa223f1b2e67a464b98a9b223d5118447b645cc542c8ba3690732cb352cf7b2474679651925eb9c4a648399627a47cbca9b2c4797307d886b9673d50c42e7b2f32f12851ce4ce864ac679673d8d851a569bd9d432cc6d99e85a3e5e13f0b22e9bc5597610cb39d235f88dc8d0b39e96518cf5448fb649ba8715978658932691e52c5c6599f0b9eab447c8dcf4309075223d1b27a85c9d1db0849907679b38521624f1b54d9f3d27a20f1b54d9e6cdb4b34d)
(br 64
(k 7 11 0x97a9b6d0a78d94620a333d14e50d476120e4651f50d46c904795a599e85195b3d3651527a3295b89b094311ec495b3d8ca64b2895d84c21679bd862a32cab1ae2ec83a94642b4cbb38cb6b9170e7674ee87619eaa48b8dba7aca9186b9d53b8d895d84b2db48b91747cf65e36d2f17ea32b686b9)
(k 8 13 0x534429648db249789ec6d456781d545b21cd371b71b53a643e91bb28cf136a22771b1ce2a1771b2ae7aa913225ea7428a33aae44287d11b51a14b228ca2a6f513651511d165195851e2cc1d466369bcf5322563491a26d944c89b5123228e3655a6e4bec3151a9232d4e64654288f19653c6d374c91b28c6595e99b0cf55225ea525eb09f4538db8aa65725123642d964284754e83a1446ab5b21b629cb39ec6c8fa5745217374c88b14a83a146d8ef41e7a39cd32be5e9922ead5c8234fe998f707236991b629e5e9eb2c35ab55261)))
(br 72
(br 168
(k 7 11 0x39c8aa569e94f19f61217452571d23b3d5191f24e85cf4919ce36d7f151b71d47cbcac971536162e473aa6a30de8f8e8ab2649ba8c739ae8f91c9492867d1444dc65e4dc89d153da6ab4939ae4f847b3e5e17e8f2ae4614acf2fe3acb)
(k 8 16 0x1792fa73cbc7395fa5a5e64c2caba8e4be2e35d1b4bcafb2e164bdb64ed2f24e8da570bb2cf49292f4aecb4513d514db9792573816e6697a6f3d5162f5922e24e36d1e59cf65e24e8f24e6639db224ed733d4526e73c96174d1de30cdb4793d0de6da3d9e33d3349925858b5abedacf62b1d14797847c8598a4997a578910b4af12b4a6561b292332d9221cb091718adb586fb2f0ba56ac246c5c91699586cb0b9e8c4d4d6b24c67cbd233264a4ac2493241ec223c99584be33d173d2f2316c3258e92f25e65d4c459b2ab13d4565e16d2f8b907265258e92f91a3eb39113b42c9191f97d7467d664a5bcdb39d472666dcec35e6e2b63e92c2c7a91f92c8e8a47d0b24725a694311f92933451438fd363b71))
(br 64
(k 8 17 0x17d476ea45c5cd95594753256cf4aeab223e3b25137938cb50e3a50d3b2371d48e4b4d13b4be4a15391a5f251131dac90b2a6bcc769a5e4d0959bcc9444db68b7122e7384d86b5bece28cfae7296c48a3b8c2c8590bb390b47cbe4a46d6b2a71710b41d1bb3ced47073d5d5351ece2a4b947cbc42d875cd0732e4e32e669593f50e5f6525e49d2f8b8b3cbd2550dcf599e892dc499a5e95d94739374965f59a289395a52e8b1727a12767cf547b3a8647cbc8da5e93a8a33cd792c2e9a087b9ad2a5cf49299651c2c32e1649ccc51a4a648a744aec2667b158ed844ed13738c32560d7618a8aca9c839ea8c6c8972a51239d1d5ca3e5e26f7115251d345c97e3bd4f5193239d4f47c7425ca94c8bb2a51e1cf7b19f4f51cbc67c8e4a35cab1470b2162259f2f48d9624b2322b2f19f7d21691d355b51)
(k 8 12 0x3d9724cabb7d2368bd942fb4b85855df57197c94c49b22bc97b6ce74c90732c36e364bd7299b2cf492867c94afc6ee241ccbb2d142ac5599e0e1fcc92250a21c89658afcf5331d27abc8bdc6d4521737b3899598b9d153da1d343e91a548abaad3728d0a4bc46aa48e8cf52ce797a251e47424c73972a38e93791c949da47392465c87f47a6f2f4c8c911e992a697a168965873ae4890fa428cf548d744b2c91952ad25e99891ce5254bd729b8a725ea9246afa2a64c351)))))))
(br 100
(br 76
(br 87
(k 7 11 0x6b1c448a0e1c62649e567d127a88eaa125eb321a36ccb2e53a39cef2e4b326d27331398ca4e22f3944488cbe8e172db28c51a22934be66a70e78c8b92849123aeb1729bda6a2a1c541ddb628497a6f5191a3a4662f1f)
(br 89
(k 6 12 0x19c7921d132228990f3f2268590d44d532f25f472764663a474b946d3797bbca0a86625195452f4e543a297242c3aa731529e6ee710e22d2a898cf21aa797c9c928b98e91b42d1d97a471f)
(k 8 15 0x45c46522db1221e4e6cf3bc4de3e3bc9bc9c778911fc7308e444e64a4be6e95a3e4110d3ba565922e8dc654e29d4ac30ee83a8e4bca3caea21f58a859413352f14313939138c8e344c97a3a33e47072268ac5d3e1f46d9fc50d17669276d87f97a7441e5e915391714397a9c1fdb635a267d4b96525492c2d1d0fa85a8e7590b61cbddeab1962289710ea72e8db468ca28ac545445d8b61388a2a329d45502515a11968ed948991d32b1515488a7634668e2488ef1c91f30d94358ca308a740a7418b5233e320c4b2194e315a08e732d2528b911ce2754e33ca7309649da5e33e3b6119e495b62059671a8aa4505174bc8bb8c97b0d4e4b92f22e8fb8c8fb0c83a2eeb4f9de28c53e4b0b12f53ccdceb9)))
(br 81
(br 151
(k 7 14 0x2747521c5faca99a3e2fca117f1f46d7c36d72a98bba28e79b850a7443922408e644d3b450bf73cdd1a33d371725929a679ac57a6ea14c4b32466dc7cff5129a9d8ea534754691f534ab3fd0c3c90a2fc3faf9233a91110abf558c39d88d274730e64ea369167b1468a62aca822669b9371a08759b3c8da9eca29c399034512eab4dea236c67a458aa90a747d9f0b)
(k 8 16 0x14d27cab2568d957112af2322244485a3a67ab9234389ca571d42d4e4ed0b4b91123a2cca533d5c4963a88a5c8ea1c4e63a88a9e7e47511a3b3c51459ccca79368590bafcec474b38c89bafcfe4a4c492abebf44e362fcb31522fe370d277312772513b139c8a39d55f5349295f3ba1b9c54886ce6329284ea37391b32510254a8e45683337389d15e55ccd2b8890d2ac869573f15f430cf50c6c5870658543baa9619ed1444b0d4446a8672a6915a0cec9c8e39fc9467cae3a46d394ac549766cd042ad973391c1c1b2c32ac9ca7c43c1e4629a1ce769195657d234fafe2226c7f1435f966d91255f835afcaf8a86b99a7492a36a6ab248d1ba094fa384f9d89b46c9d88aec8d91ba09159da9c4d96653c2dcf3726ea6854a6f715364a27461cde72504b983939176e3103532a29ca87451c6b98e892a7ca0a8692a9e171f))
(br 66
(br 101
(k 7 11 0xb0abb3922a2fee3311534d23293953411331fc83d4d3a27e6e2fc67a0f6f1b643d4d37558cf8dc8caf8919398a41d520a18aaa62e54d3746c5faae46505256dcbc5593f0b0ab535421c6ab15753a892b46e82545194952b50ec31d)
(br 141
(k 6 11 0xb2aac8736d2f1ce951ce43893aad9e910e347d7e24cb320eab67dec77942529663bd56d91662fd5647db64551f25ce7618ab0ce43acd9f571ce5c8bf4c5415294259862afd0733d5769)
(br 146
(k 7 11 0x5da74b90e3b0942db15e3ac99aecaf4e8939eca5d4c629229f13ac355c447789d6793f0b13a558ab21761c485998a85d86fa275312175d0eb51b8850b3ce7ac8ab36e9b2f13e61aa62bd534dd3a39d722fccf41d57231c63148390ea10874bea230a45561cf51585731d)
(k 8 17 0x1170ab97d45191c633d236897d28f65b08e748ea222b591574d50ce438c55ce54238c77922b4aaeaba88e312b55b3c55b16c31d2a612abb9b8eb2853a2664eafd72142cf55d0426252afc43acdc64bca1c75152873925e8acc491923a59b75508b9892f45d071c69f21c923bc8725cb20d6491de5918951454a2952aa95a8626e62a52aa5e7524bd415351db08ef98a44678af42cc2628ea8aa85562cc9ca82a8b0c399c652d575515649dc638db34d9b8a1d84abce4b3d04b9cc459e824acd9a88cf38e635d11ab2a82a8a631529e246ab0e355926ae75828aadb2156bf36cff552862aa5b1fcd993a46186bf2bccf98d353b11))))
(br 101
(br 151
(k 7 11 0x2851f22e4a9114c53a45d42c514e4a94248d3a27ce219e9d62d448ed0c5043ea459e5d98a5f4b3d0492d3543b795913b39535419997d54c988fe62a76a32712e45c55d154e275374fc2c8593a1c75233c952caa0a9a9129a9db391f28a9127c9dbe88aa449f2764a2ac9d2554213b8919e974c41859e4ea06a2a9)
(k 8 16 0x233314cc54ce527115baa7251527a68a2a9b314e712692724e52a4ceb247e975318ac3137a2a62a689d9ca7ca295b455334da4e27cbb2be862aa4ae349d0e31554d0429db25ecda99a865458a4d8ab156bf3f84fa9ca5a6eaf1436da26a5aacb3488af13f1352c875087126d4a2a2bf13f2717e5392e4fc5d2b110c30faab4889f0ee91528712848fa44a56d91f22e6b11f48afe964ad2728493a950e49d171031f4ac749386b489163c89da590e51445aa44cd3a4a87f48aaca55f855a7493b6c83d2c48a3e8aa1d5e49c3faac54976812b29c907a6a4a9d08b5f8d9accdd3f2323e26f1747d2b0b))
(br 61
(k 7 12 0x5486b558c529db72f25e276662be4ae71b613ee313e815d90d578db5c86155c745c9b7231762edce4392e42c95c748fcbd4e4bc49aa46da8a62a9c49e5eb30b397aad9f1b1275d966a98b31dea78d8ef176a729492a561cd8d2566f0e725b78c68df651cc9fb0927a9abd3a13ae7176ef30e6e44d4b1772f1df271c7072bc93b3d5711)
(k 8 14 0x13a81544912374124a58666a393346e82e72b215295a094112aa19cc5c20c930d69398aab678bb73951504916dcbcac8a19c8ab5869a091bda7eab1225094ab9a88adacf3b23f27a0c741772f4cc5dc953a2ee6e49d2f18a95284a524e9155c445095607f4aa5ebb2bdce20cab26d7e244bb47db72319e12645d2ebb5084351b38d373fa66bb23e5ca6ebf528e748cdb17635afd361027192386a6ebb17e1fd8aa94f88324c9b4dcb91cd5e21c4ba2e5d9669f28448966a554c77936508cf52c6c29a9559861afcb34f95e508e352cde2271))))))
(br 97
(br 160
(br 92
(k 6 10 0x39cdb23e9911f1d2b6a504ae3f0b518ef22f3747917568a4c7d2745d3247cdb48c53c5d2752cbc8fa2a8e91747d4b39)
(k 8 15 0x11b0e47523647e5f3d22247e364365ecd0ef2c92a4af1a29c391c519b28cd204713a88fce51126f2fa888dcbe7aa50973889fa3f0b4648fc9d4e42d6642c6d95197944714451e9d23e7aa8a34e9a23ecd4bf1a52ccd23e93cbd3a4ad4d51555a892f8a852c5ce723e73a2f2f9eab416561465023a89526295a7b2f52897a368126f114e93d4ac88a364af22411279ba7a95d8448e3647e5f494cb6451a7a8fa5621c53a0451c6c32ca3409514ad332f09b9b8bf95c453a14f0b0ef4dcee47d7e26f179ea572f23e2171f9ea571b257115292310f0b23f1b1664788fa3d332f11bb293b115a8209554f467a7a8aaaa15d691fbe92f2e90b24f3da6a04a594d9e9514ad1f97a649794d6849aa8a2a8d2568f9465265e527424aea29ea955a91))
(br 166
(br 76
(k 7 11 0x9bc2c6cb4c8f93792a3a24a89b8a0456a1691069b666e89899a264b1125e446caada8e49d2f6c853cde1642cef21a9bc9e6649d1724f2f22e97a3bc113a56e244e95a599c4611278b9258590b2ce5e8ea467b611674e64e4be264e491e163e4ee1a44447d4697b648fb349ba5e91ab64a47d3b24e55c2e7b51)
(k 8 14 0x12767cbd230ff17196a4c2c538ef4a893a0438a16a54ec445689515a4dc68cd28c5da2711b28ea33ea247c5390486d7c5f8c24e4f34914639e23334ea344f5495292f1471f4ac7442e2224f114a93724f311a73d5284fe4a24ea79bc445263688a353ad91ce1de69a3c9d4365e388a75150d4088fcbea2334389a29d0e32546c9289b91a16a3102ad4689514e8fa1aa5102b58e84dc5c6b97f1b2b24a97f273bc938c5a3cd799c4c4090b2048d4ec9622892161fd2734d0b32ca39793d34d0b8d92742d5a3644da169d09d99c4c17e692053b25226698ad4dcc6222fc99c442fd46d1146a514e3991f308cf47ea2ad468a71d48123465a948fad63a91))
(br 142
(k 8 14 0x8d27ab5236a50972348891b49a16712054a1968f2731f4ab44478c228c2eabce2888a3668d14a888a056a54c8fcbca8ce51b1571152a24388713a94a10f3d2971f524b88bf3890ea3979614ae36224711d46b8f647855d456142a064ab915621dde86a3e5c45b1c48751967314b90bf5ca14439725a8a73a9028f9295324eab2d453a1a5596a7524e5aa0497a95961a2b4a973d4952b8d88f88a443168eb5926257235645ca4c43ce4215de9588f8fcbc6294acb172658ef97986a247c32e3f4527ab591ba39276123e1472317257a4e4a2cd2b9796b29597513890d29c97b2c3994f2527b1b4091f4ac95a3eb3127b0ae239ea3252ae93a2ecb14f1b48897cac4bd56a9c962299)
(br 172
(k 8 12 0x11e4dd3b255443bd3924f494e92ad112b54c92cdc92a3d8a24a452ce89d94929a48118a3d93745d1e8d4e9654956a891464796a08fa4df45f65689d94928f6479a492a0451a353a9124a59d3d978a5a7725267132aa4bd6629d273bd3b2b0731a5532669d92cde2245d2344429e164de2291c948592528c4dd3aa7b38cd29d1e86cbd0249d231569baaf170ef858e791c945153dc893d544b231545b0853b6527436932f0d92764a8a8556569d2c94b456c249c95b16931148a644f62e54c9bd262221a9bd1449d673d24f499793744451b4672a5)
(br 136
(k 8 14 0x7326c5f92ad90d2568ef4ea442e8452352b4493339056afd2b3bd123bd224cd240ab628ef4c88d48cbe6e4bcad25e9d11a910a333d8a59a6657510b3dbe8e366a62a7134ae722debea74c5aac5294b4ec4ea2244c5a362fd572b15397bbe936527e2c251d572ba89479c92735c97bbd31a4d745949db649d8efa59b691989474ed398994724f1b17d67947778bf93a7477aae5648c56e629194b8bdc453ab64f9de5455f3b22b531de8bd1e6f551024690b49c4da0485a353a4dcb514ea8a75b2028ade411e5c54e95a450d2479612055a5d15655457a3d3a8d4490b14eab19e8f21642e66810e647b1462ad41df49586fa256251e4d25f5021c51a9d48852d6f97a3c9daaae2afa48ede3bd1a9d1de4b9ce93aac62d4c97897e849d19b53a88e7aacdd3325)
(k 6 9 0x13693c5c9ec2c59e3e9591fa48afdf4d19e8db32ca398cbc8fa631b0a324ecb68833d337d54ea339))))))
(br 115
(br 160
(k 7 11 0x10721d2f1de54a8c4667253ca997acc5994248952af1468d96a5689eb6c8dcbc55a8d4246c6ba0552bb2628e842a75022ac4555a5aa051d23227666a5488a71076791b4ea9447a46a1a5e33c51cf63656a0552bf2362163a56d43409334f4812731d6b9074bc8da5e812871d6c91b146bb286a713d40c748394329e7a50e66a55fae429d2f12743568bb07f5292f40ab5422048dab552099a8e3b434bd72cd)
(br 166
(k 8 14 0x98b3d472be27557330479e4755a8691d52a0d2bf4eb645d93a2885db3ceaa115e5d88715a4e9a57e892622744d9a57e9111e5794e28d6646d761c447a8cbb222b3222af67888abcad669274cc1caa49eaa24de228915149e66915fa94509164959a12555a1a8d9074bd3aa114a28d3a892a57628c3091222d22cf0ab569234eb646ba6e45d56a28d947ccd7e13abf24648b3c929139994385b45668d19e5f8cf2fd0a2ed46146a12a467ad488afe36122cf27aaf2fc92acd1e41ccf2bc50aec5192548afcb3558bb2becf46c33d1a52a8c8fa2c7449e2223d42488a8a5f2525f134f5662355f2a5275788ea9c20d1e8d8939fc8b55ab59a99)
(br 172
(k 7 11 0xa7a87252c249556a98cf47d245f99a2ed43514e45d8d12eeab37142578bb444f64bca1d8450d14678a1aa57eab518a1428a92bc48a2240ad4b347c744f666475764f55e4ce8644e224754552468cf65e4f551444a19ca944ed3d92a725848d2a5279789d57850cbd395a9374459a99)
(br 142
(k 8 13 0x51a4468a54204fe28d9e53aa451a2248a6653a944288695689529515151b21a40a8d5209e889c436636889ec9c9568519ea2956a350aec9c9762ed564bcbf478a894ecf2ee8aaf27a99854a3d4e578a7aac932b685952a36788da8c8f5f97144440a8ca194e7b5dad46793219454a668a44556444cf2fd1eb314e21c478fa4ece25117789b08d94889f0e429d1248946a22168714eab19a479469f25e1c49128546933a86b9425e5a33d0db3d9714f5463651f45276a184387f49a8c8f27e859296397d4502514d94f4a723d1b13d4e6a2a352853b3532b9)
(k 8 14 0x24a34a84286ab92a644c94e67abc49d9e3bd314e6ca42c93b3eaab522649ec228d1e2632f27313558ab68acc8aa662c32528755545b23655514f514084b21c31a7c33a04691335191e8d2541a55647902ad2d51224aab22a8123c499023488b46a74b548afc2aa5a93aa9a051b19b370fe51aad422b4ab045408d246a7512bb11954666a193d2449dcc63644d3d0b347947319784654697b45514c6723649126349176a9d45392635d12798d5622a5)))))
(br 109
(br 82
(k 8 13 0x1722d64e2d4bb9fc74388bb93cec2fc9d172bba09459dc8c718ab2e6a22ee82505452e467ad5424cce412331b28f6286912844797b6793aa9a087147d33918b516aa124e29e86910ab67aa63a27a9785b2c556e2488cb48e620e2bb2d49dafe9a605718e90b16a5c8cb30e34214cb2d52254973650e35f9765c99a9d0715a9765c93b474b92a57f3da0c6c48d762d59e57939172409231d8fa8c51502625594742fe3ea3a6771488bb2bd5947432eb39150844aec4eabc41ede47e8abf14eb9a88bbafca72bc5157e5160e86d9c2ff0a839ea86d3c8f8914ed248fa4f4305faa53a32c50c9d5649d7222e8f47ca18dcf68209d5fa3c4e94ecb28e632f)
(br 76
(k 7 12 0x10745c8b83894254b2c8fb365eaf143979ae23eaf25ea769ae46587249d2f9e84b973274ead449d225392f20ea124e49e2e91b2d5648c9157865d0497a0491a5e915ad64929070514f92e4954e9d10745d3acb5595d19f25578cf4956b1114e2762e224a928492a5ecd24649d1f97b2d5e49d0b47c444979fc4b9c64e5489785b3c8fb4d6b4d)
(br 136
(k 7 12 0x236d713e4e8e347c1d1711e62a9c38a3625d3ab519e4cd1e51aac5589b9992771abc27d6317e5b32c83a3d5613f83aad4629ca6946ab0d2bb24aaf4e847aecaf509074956a890af5084daac55afc65abd3a4c47b1c56a91)
(br 160
(k 7 15 0x1cd1b2ac3e946b9172912362d522509a44d8631ed6a13a4c533475236584bb2c8f978915147190a7f8dafc8388f8d91b51aec2fe7ab55492f11765cf4ab13d8d8d751aed421473d4ed2349d4317e53c6c549074f94f2f5ca0467883985511469d0a397abd421fca32ca51c6d2f1074bd1e47d0abf2bd528d)
(br 166
(k 6 8 0x286b517338aa24954b48d02a90d75d9562e6bb2acaf3aa845acab6595e2a57e9113a759076b847a849d44892b5c98a1d5233c2865e2859a8f5781351e42aa57e8d)
(k 8 15 0x11e51ca3511c457b3458502b50872551e46892d84e24f4a2c94b5236bf32d020e243a3c30aac1851e55a345160e97a4a41d7e65a06a2a911e388ab23c713a96928d25177454092f11e979d427c759c9c481b88479f489171479844f9c45187d308e2752aea293b518bf23c859288f97a06a2b910e38d1b3d91b116ab2ecaf4785d95f3d388710e2479965f71228ab33912f928699c89748e4e23da64de84579735124e52c8bdcca210a97cf525c49075cd4bacd84ea47cd32ac45e7a3aae6546d291aec50d254bea2a28712167ab9408ab0f6428cf4788f51aecaf46a845c8b95f8bf48c5fcbd1e312b0ad449d5634902a915e2bc713aa8596235461422fc659d481b0cf63691))))))
(br 103
(br 160
(br 84
(k 8 11 0xa32148d947390e68dab430a36569968123649c6b65946a516a669469915e5f85d8b352cf636658879cc744399a2cd461033d19aada68ab47c8fa8d970b048a0483a6426596a59e88b2b51b267072351d20e8da957e46d9b1719a17ccd28c7e28cad32eee32ce628d4e28d4d1668517e51ce443ab51a1664399a51dac5a90e66a3d3f4c8a4c7d2b2773130a98d148f96798d3428eca4ec3449d56b788728ccb8dcf54b2f)
(br 72
(k 7 11 0x123b2ad4cb2bc938cb2b61623caf11b52b2e3b3d2365694a2a2ad6584cd94750654094b3d5a95e27aab13246d4ab319688932b5222af27cbc264e35146595a8f5991d2b3234448d90234d1f2f5a8e357a1c2955a2748d28aa55988d4655ea3123468d69855145497cf5022aa8d0fe38c453a2b5114756a4ad1f237111a693c8c2ae4f1727aa8c754abf)
(k 8 12 0x534b28c92fb0a046590e44546a514a25e6146ab41a5318883fa32bf40a74578712ccad2bd0e29465c74879e865a048d21aa51235d8a56596a579ac4795a4456657a1e5e1475a6ba98c445dc6c34877ab502468ad52cbd9a544988ef8e9d45da1641d0b91a342167d5d95642d5a8151a843594621427aa54293b2f23685a32a3598d342c47a0e65cf46c91d9ea1c50a16a321a1cc47c9cd64f50e51cbd6a13a874f43590f2f2668da2247e5ecd56887535391469cc8d17157112a293cbd5e99)))
(br 166
(br 136
(k 6 9 0x15119b2713f2b35593bbc1c69fa8f55938adc9c6ba8e93d46671316777a4e69927546662bf275467f2509d2feaa28d4b778ad285a731)
(k 8 15 0x4c64ea8d9498a7c83d4c8d9de59e4e49c489274ee7aa96890d102d32a6e21572352e6259d3da8cbc98939699134f64f172a656a5e146d1286362cc8fa44a1a4a8b0b1272cb1b5f892a8531262a504ec9512cd21d7647c8dd1d5911e9359927578516a2bf2bc5d9c4688a98da145095f5457e5794559a8c8d9565b57659a3c978bf309126c945a8ab64646d2f15257d148dce62e23e4968abb24aa2ace168d11e938b35163e3363649d0b2348ddc4be92623eb2a3d8483a4a8fd465e34d0b60486b02a125e86d4646196a119657d854515f398ba6452892aa499366462bea2266c252c6594b54d44c252c3988f34aa451a34a8a164bd1f9191fafa96a5688a72bc51d6423ccbc4ab2a52ee2c9a4c0a643495e8d5092727a50ae2286c2b52e68facc55abc6884d3491b5295146afd231d))
(br 136
(br 78
(k 8 12 0x314a5a5693bbc62a47310bb77913449333931662c51d3d071b313ce95f49d2f2e733b0a93512161432bbd8ef42f1aaba625f6722fb2f292bd947519b32ba8d746894f2ae2bcbf48caea23bc91a4a631513215e66d855127e24692ac8d9a88b72a3bc9920457e7ea5a775d266a5a77590634893349be9512eca8c4c479768725e4bcbb85a8ceb251b2448a316a872b88921c792568da8cf6859312253e49d3f51c3dcc5025249da7313142790cb3fa16873492724f131e41667b42e568da469ca8d3238c571a49f42d4b55)
(k 8 13 0x5991d57a843a8b35095a2cd1d52a445f8a35789f56a2451d27579662cc9f56a642ef255555d5d83dc956a1ad3155450d455a71a0434ca7d966229f31aa97b2d45698aa39c92f4ec66a5e26491b2cacb2cc6931b24e24aa48bba8cbca8cfc8599a83a273318b31b089f925a4ad4ad14abf15abbb78b2cc5138da3c448a38e9134f979178b524452ccdb29a49394249f772f296a7907a4a4b1d1518999a519ec4887f3589189a7cb62a249e9f2f3349c8c54ba8f13b18ef227272274759835d255129f4b33439a8e16ab))
(br 142
(br 72
(k 7 11 0x55abc23d619ead49dafc256a5aaeae1f4c7ad49e9d499b0b2c598b554ce632ca1143632cd5616a5d51d2308555a951f2f16a2fdc616b4516b53398d12f25e4b325d646f48c93558b516a4cc975916a5f9bc9790f2347c94959322c32ba2a4a62c54ca15a9bc5e56a59d1c59a4cc4a967b1b)
(k 8 12 0x992b6a94942d53247c51c95534514634835a3cea224af21c8388f929a55223c44afcb34683590ecb27a5f90e53a3c2bd394491a15f4511f3d38a8d4ad10873e883dc5893891a2ac31526714486f24c23d6a578a33793d23e8e2bcb3499c53211e750fa43aa459a35a3610a33351228c8722421d12d11843991e7114652cbb2be0e23e5e8d548892bc51aec4f6aecb15e2bd1254ce46591f2f5298112691c952f32c47a7297acc43abc9798423cb35490d579c5335114649a461bcafc4843a8ca21470d38c8fac8b51eccb23cd21562cd1b25d1c3e8cb9f8f2479bc5591f2316a59a4d3215647c8c6f17693468af32c59c6c8391f2f13d3590e3cce54aa1))
(k 8 14 0xb515795a664f64ecb13dc891227452d665796a573645f67a92c9d222d5022ac8110e59a4d432f1965790713a47c9522409432302da46cb4bd222bd431710da4a8a4c527262a9659198d846a8ad14c5519c84c55293b2c93c6c5fa6268ce62e10255966206d73d46e16214d123e646e2122a968d1495b162cda33d0a968ce495adea998b57d6948e8a5f673511a62cea3918cbb4cc65e5151727a93a2e49e46cb09d95acea489934493d4465a867b2f24650ce6b2a5)))))
(k 6 10 0x1252e48892b51aec146992262244542c5236979c627f112b244974baa5e8110e5065ea565c9c5365e215274dc2967b3f1228f1332f65850847d051d40b2d3e3149eb2d2f17)))))))
(br 131
(br 115
(br 93
(br 92
(k 8 11 0x11928f3911f50cf44f69b2124aa1a764968e91d442a3199d91f97919a3951918a3942a8ce5212433d64830a475123eb09c4a126691c869aa52a2546962c29ea0547a18b0cf464d6d478d8a1d85711b13397e54a87519d9433065bcf6b6d4418cf6a191c74429192cf1f38933909512a438c64389513fd0db61f4856c83f9c49d246a18878fa14999f4a1a4251a85924fc6cc6cb1cec1b76fa8c8e3a2d4755942acf4a1aea5d1af61146758d7b691927b758fa146bab50341)
(br 84
(k 7 10 0x534adc744e54a31264d863a7112f4f59215c732ae3a1ccdb2551aa121a64891d34c94693b2763d94f451b6ab8ed44509232c2c4ab33d5e8a2a47595296128a50cf477a1a4ee8a55d463a8127aa494538945348a313b336485850a832549e93a7128a22e6661528a32ad7a2f46da7a4e9c451a141f62a9e97450ab50341)
(br 68
(k 7 12 0x28a429d2b4338af3d94ea111a1ec38a056a1ccab12fb0a4a8150c748d90da8942389614f5021fc7123721a6839945714dc9ec6cab27a1ace2818e9192849193b21024c651d4f6c256a06b2a52a2508931b6a14dd024cd561c4339b68d26d3b1124650ca18d9215583191a7b2b502bd)
(br 80
(k 8 13 0x4ed8f25f6736c9f25ea58a39d855cbd3b51e6628a7b2f6477b2de53451cee3e46c9348e8e9ee24a0a762428da9492b24bd1034199bbc4dcfe4692f6d8db32e962b71d51c77d063623b63236a39dd7cb189d4deb632438b2e962834b56db636275c749fcbe762ab2147c40c96664354529b3791d44a3a6ea58a324e369d92191a6c8e9214e61a4fe36558cd9b8712764869a8d2365193b2c2dbd7c751127891d645798952a34469028da6e55c7499c4448d37a6abe3aa76c93d91d3246d9de469ec66a8c46a154e46ca32de9bb6449b5c4e88555b6e8228d3d0ea8127aab4dd7b43)
(k 8 10 0x4ccb2aa230a3438a864ed1a595154ac34ad89ba588fbae86506765be464848ca836f24a4eeca88d86669d1233f94727a81505464fc9fd1e42504b750e671b07fb194b13f3b5196f2f7519193d5447d247792e2a8d56663ac3acea9dd6d3325f51a1cdc5e8bd296669d8952d61a504ad17140af41256140a968a18c31a873b2a217e9bb7951b1c8cbc8faa1aab339b84d92a45d4b212ca810b5a38a59dd8428d2a5854a56d0636d9)))))
(br 145
(k 7 11 0x44c2655e2f4ad8da6c5ed364e63228e1cde489548c92d50f26e4ee7254d5c97d2ea2a304ed2d1617b9c9459dd8c54c8da896e54a874b51c7c11685282a892fa1d2d4633c3255f130bd428e6a34db64205522da9d5b87fa88bf2f45ca6ea29452b51a1ecff5111bb2a8b1914b6c9731326b4e87346d26b72f2a88fe448d749aa54733)
(br 109
(k 7 13 0x8b16e5389dc1a0c5054b152a2cfd4e2dd3a44a8c544d75c97e9313a539459f8a78d91b282bd51d0c5192fa59450a3a8d067f53090c6e86a98a34984857a64a8c45890af547531199ca5f4324d4f470a3a194128d3fa99122a6b92d4bf49897a645cb245fa953a4ec8dd4c931428faaa47a8c8d9d64b8a1324cd51d0d4f3d11b11ebf549512fd562a56e276b0a042054f412457b15)
(br 101
(k 8 10 0x4e4b1a1f3b276adc6c486a34b1419c91d9b94f44c5096f4b97864a82a9544b79dc544e88da8b3bb18c1d2d1b498a52831b14a9d151b1d15461473b0bd54d2ea71f142156a3103638e96797844aa4b71925ba856123f519d897d8c8da8c8dd4e833d2ca5865e9d8aba08735b51910255cbc536e28ccec8cd055217ea59532f28a64cec9c91f54d06a22041c53252a7440892a654d4e957112ce4f9162663247ca9b694ba8d0443d4e544434eced6f33)
(br 137
(k 7 11 0x1728a93aaf2fc5ea2a4e95f2bf1b56d9e33e2219e7b22a2fd154e53b5b978bd116bf0e2a1abe76a32428a925275155f887a229da8c4eabd9e9b222236668d89ea5e9daf62a4453aab29a33d4a13347972af2fd92193334e62e2a333888b5035a3d925a972af2fc88aae5e93)
(br 141
(k 8 13 0x51cfe449414eafc5f92150d7aa70e623b3d254c650cbf51d3b99926b71435f96e4c94a17f633ad924843ea84915e885143a38a19ea9c4693d54b3c50c563a4641cd92a917a87abe60d153667eb719260489276ce1b2b7464a99f91d45afc32552cf9d9392fc9cd7c5fc6464d0c33e7aa91435e8b95f9924fdaeb7a0a8c28d7e1ac930f34726f411473b5b8a3b653a23451926b78a93b0a345d928ea0418e8f2117a28d93412454e15328d92a912128546bd2b59e9b28e28cad2d59e2f45fd0e7a2fca52f4a1d0666ab)
(k 8 11 0x8f2765e8aa7a44666b7097d354a26448502d9a0ae4438d216e9d8889f23e2453b41408a915f4ec440df1f4e94f4d4685122499a9c39a669d52afc50d3325f154786b9b92121d3a23c398834285151a757e494a196da9cbc92ceca8cdca98a39bc542769a27515af8a99ad479dcf45785f9cd3a27527335bb24a18b9a28a39b84ba8c92a6d0228e3e4cc51cdc51aae2a0fa8fa42a31412350255a0d3314290d0d4ebd)))))))
(br 119
(br 136
(k 8 13 0x25f1325e9ba2671d2c52a6e58502126aaaed3a44c2ecbe89a8d572b12f56d475dcec578cf38c579c6852648f5589da4c71169294a114295559214ea142e6952955663a6e48489c953a7b25e4be268f5db2490a7231d47979432c645e86496973771863b8c51e964aa5ebb9d8d9151afa7633d022553a4566ebb12f63ade54ca3a5965455479faae56b709bb3ede4bc4dda74b1d7430a1245572b8a892a0497a3c21e2a5398aaba3854d1228d4248aac55a0489a3eb6bd)
(br 151
(k 7 12 0x132c52ac99acabb15634cbbb0ae2176812445da845f88f5dd062ebd13b4f576558d91519daec50e76286bb4fe56ab8eb2456c3dd2d1e5392652d13518c95141f5925e87d528a1a0ccc4e9a74b08150cac9bace27e1a2949350ced7644d2b4ed56cf)
(br 139
(k 8 13 0x13d26499ab28ea949ea3a594ad272bf469334d2962a57f411d64193d2bc99cec5092e4ed3d4f9c49ca3aa089d4fa1499a3d762bc8d8e24291ebb49827cf55da8446e664bcec49abd3651ca1cf457a6489a3d56c913d24c9d648c9628953144a9419ec6ca0ccc9da422563697718c94d87aa7c4ed1b4d276a1c749e8a190d044194254a95764f45fcec5dcad56b723aa6937266a191f614088f11e6b2774b28655afc87a0823eb36132e5291f414888326f3911f13266899e455a1d42bd)
(k 7 11 0x276b7172a70a16c843adcaf62bac4a94e284af75a4c21db24994e9b27a2849fafa8e2854327ab727c939daec4f5764f54e18450c858aab16357c90a7b4f28a49d5e36073649374f54a2853d49c6eb651d1ba989b2acbb9d9411467d31449956a195b3c69a82244f220455a457e2ad1b126d34ad0e2e4959562ae8e8123695a443ae722ee6e19ebb95a8546bd))))
(br 122
(br 145
(k 7 12 0x3aaac4da75371768d2424de72a509d5687326d27579115aa64c4ada2742bd96559776f5964f4113a283275aa3e284a0a9576db10f509414c8a0a649ca86ca505176c88f34455a64d91b6bba3867d3451adf418fadc2250249c8b28d1e26c67a4e66112db28e3e44447a8576bd14624ea09d556504bb6d927364bb4cd96c9)
(br 139
(k 7 12 0x5045db248f976bd0715d9566b9414549daedb743132648895e9412f450b6e86506be8d08dc54a72ed7a4dd2b4cd924cd2b1136d67a6c32d9229cb0d157aa91b246c679cec625f15274a72de5399ecb19667a6c65aaea646c65cad0622a9ecbccb4ed1b142274aba0a8b2b498bb35c8fb6e86b7)
(br 151
(k 8 12 0x13769a3e53a84a0a8e8fa64264913fa3e455265391544af4504ab63996c914554ed6ad8c7142a7958a123e961ac2dd8e40cac87c4d2654c32d2c6991b135184ec9c4995eb72cea099252d45961fc46c4c50b4cbd8a0a85a62dcd3a5cad56cf09f648895e8bd4c8bda08a512547956a116ec71432716ea367849a8aa9b4c5054ac72a663a8c679474b8f8b7564a519f414e8519f4a5c7c69a7aa11a633d4628c97a5a3d4edb)
(k 8 13 0x5dd65504cb14244aeca69519b8ab9ca8f13146a4a829b9134e8cd505572b12555a6e4cd41a88bf4dcab938a1505374b2a65f48d4e8b5489320ea4e95647aed42db2bea088f9c8c71a66da3cea3094147c55c548aa4d2223d3226e7b2668f872b6d4c5da7c27d1e55a3512bd23e679264faa64e5334791332e6e33c759fd4325633e669b55b2447e5628f5324a6dd2c8fd0c272cfa8a3e2ac872562a2ee8f2b50863a6e55cad922571551ca9c7d32b70bf938ab4d84cd7653b1cab648cb5e8a119f5147d475b8c754c8f90a56e22a128a8d8cf93d844564a50e3f710c9515538f98354e4f5109f63aa646abe5ba8627f1f9595393d05b73b))))
(br 100
(br 136
(k 7 10 0xe32fcab08f5788fa3cbf2f6be8d12a578af1c6ab3f8c727447abcbf46d449fa5651e669b08f3d9b657ce354d3e38e76283214bd3355d0c4949b4e91e719414ad258a8bb25e9d13f97a642c9767192b8aa3497a56a224a97a74aba394b5b55150e66b7)
(k 8 15 0x2362a62d942fe8650d471f08ab1cab276fa28e36b0893a9cec5b976579a250a822a6a1484afd84408bd4bd5327d4227ec389181ba89354f12b0d049cd667a322af92fb6d042493b60ce354e82accf471ce6ba5c5372b32126739272b0b12accf44f6beb6d06aa4f48d24299a6c99a82a927ab68afcf682b7a6c5c42996b9aca8f850adca1a368f28737043a361fce6a11428f5b95f536c87d2829da34992769510a9daadc62842856f1b1c6a18b751cdc284995b9527316e4ca2e8f08750aa24ee8290aad8a4fc2552e4ee969f13e8711a5e53d14351b0a044f96e3db1c4f9615069a5bd0e8f146242b7a1cdc518a14853fa19439daad7607f5bb8c2656e3650227eb771d4c4f56f1b0995b897dbd7657a3c4795e5bb1c2850e285464aaad271d))
(br 94
(k 8 18 0x4951f454409424891f18a5dd0e833b16e52d124c8a1d355929b7111361409752f68527c42a264246c42aa48aa668228c499155b932c709fcf5768f93d8aa0451aad42314812ad231d2bab29398ea9a4f4a686b9ed85024dc5655d115acdcd5f4dd8e5c9573914b629768fa6647cab2e7224cec345169ba9a557d4b4de722f36555d3bb095b3d2674d508a527f8923e97a7b5f1724be7f6da093f23e8ea833d1265052e5da974514e50d36424754d1b652d052148c5c979418a8b799933454a1a24c728e4be2a99d4d02146a124a56a255711)
(br 91
(k 8 16 0x32a53a84b2cbc628a15d8a353cec25f892575f5093d5c93b548a093dac93d454d2256a0b64bb29d1540a84a98e8ad27415f618e8d3a6a84a94693d2ec69a7aa70e6998484fe97a84ad29c7d69976d92a46c85da0ae54a31462a2a99d2cb0a828a98a586672f25e99a2a2768736d2fa08e351d152833340d6533172664cd1e2048f5a8aea048f5292121c95a66bf4e89328c97d0c8eb8d47143978c79592f92c544965e3c9434accd4231d3b28f2b2a2478c723e2b2f276a39c65190b250ab97a964accd3311)
(k 7 11 0x1848fa949123e1c58a5a88f5daa411eab6294d2ad76a12969f94a486b2a689131cb525652ae4bba0c5c6396a08fa88aba1a8577112e257c8d294a193e51a668234d43a689d2d62250c50e945d98b8f2228ad8c316829d23f4db28a1b1cbf172bb17e9da4cbc499198aa7a21ca75644991f53a3a5551b416286314a7111a855f8710a78eab2a52be4b93e5190aa113eb92a5773b)))))))
(br 119
(br 136
(br 100
(br 76
(k 8 15 0x4eceb46c2af4351eaa50c50d5755928cecfca1d54a7c96a21047119ea19c94733e9b130a795a4e475273649396e8b2369396e85b387307345aaca589a54b0ae695a7e2ccab12b6c9d7c12f7731a5a18c39bc2eaa47eba4ec71cae824ac89a4e95d549da575da88e33ad579c91b704bddcd3f2f69a2167589764471ce94c2cdc675e1c95aae4b4b094a1491236c72167aa5d6612eb31d6b729d264fc50d44b2abb414e42ec951d5589d252c749d872f)
(br 71
(k 7 11 0xb310b29c71adece952c242c4a5c668d0eaa24f43a68a8d0e4b21043c9d0f718b726c2eaae364a53f495378595f47d1775d2cb29378594b495d62eceba1cbca59474a4b9ce4a1a5f51b294728e9c9ec98db46193155d5c91aa94750c55cfe4a2ac71284abcc54318f474fe9b13)
(br 61
(k 8 16 0x5348dace89dbca1a5f5d2a645d2c719572712a5594d1e53abb11b4292b2fd135d8aaaae4e4710a4995e38d3617f295292f29491558c4ae95da189d2ad53a5861316824a50f49c92aba276ab435048e4a5552ab472ab4b12b4118e447198657895559364a54114e156a59498b55de89b25355507225d2867595116ebf44ede50d4d505378d9438792b22697da4914850f25eeba58a521cbaa54a6a832144c9599e85d2d2fbd95518a8599f4b296aad077a4c494d54558ce4d99f4b25685ab741c89cc52ea2a09471be622af4321f4b9494729a4ad7e6f28650e8373938a5ca51d1662ed57412875197d94979c652e1650d1f4bdd638c732ac689569d89a7c4f8aaaccab29ca69544b9265398a6f4a89b29d1a4c57a254eb509134bd3b39)
(br 56
(k 7 16 0x21c9f12638c31a5d6e53ca1a62a8a72a0d94c1b2ab2d5489d34a8c75661bd57504654fa54398719ac7d0bf3e8d6bb4d89712eb72ed3e38c718e385a5ca0a7c9b12a935984dc4c8757a344b91f0eb65544aed04438eb254756657a449ba261ce5e25c8712b2f5b91b5995ea12829794bbc83fa3f4d474c2216c712f59c6eca5054d3a897b1c8fcdea230cb30ff8b57c758fe832be52a5)
(br 91
(k 7 12 0x978f2972bc5992e4f84bcbd7a8510a53642438eb216972148797a841cc79a590b9097e186e225c8dafd213487912e4d9cc4dcdca61669731e5e8d094a732b2a68703d4d9e6960c36295eafd554d908619572b16549c6d7e1d55d176a8a736597a745d52f10667136795d871d948dd349caa31d429514a51f314a8a530b4b8a731ca3a16ab4593912b2393f952a35d25e24e529cd948fd353a95)
(k 8 13 0x21b495590897a5dd69d29675898a6f6d505769f2844192f95a8223ae32aab2ca57e1c649e528361a94978bf1e4a6a54a7a1dc625443c6d2924895329271868da5f3712a50a1ce6b32ba4f9134daf427c2ba4e520e66b21c4dc4c5dc853aaf03f959658d91b262eb28f6912e5e94a6b49f4e9435719e918992742c8b8a218922bf06b2e9474e6caa6c4d2a46d1722ebfad6ab8878de5c95afeb58b2afc6baba377d0ee45ed2489d763a590b28f1d2374d49485a86424943fb14b350cb2cc43ba865eab))))))
(br 94
(br 72
(k 7 12 0x4dc8f4c5491474125f6d0a34b89f30cc79b90b28c61cdc97d4ce642d024bc63c2d561374b50ca5c4c51c2d1f250875598e8fa2e25f436193710e51aae5652c47a82a8cbc51cae16284248ea28d4341147498dc5469a2a85851dec56946730f68953d8e44c75c5497c2d564bd312163ad0636143a4cbca1a17251373147d742c32f5650e265593c8ab5f9371678a9cc85a9e4fa5cb0a15471d)
(br 80
(k 7 11 0xbb1a71b1768fbaca8cec5a91f0b0e63d91e4c8bb2d6966b09b2169318a73638895a92f2b47b3f8d3136b72b47b4ba1c6995d1a71511e8997859d1d5b456b20f45dcbc4cd6e967907392a7231ea23d8c54c844aec63a4cab26d1f1307d22b1b23c24e362eea28f937859ce5e23c43976811ccfe33c8110f3723eb654455e3621e571542d56a3)
(br 68
(k 8 12 0xeb42d1b1a759143578af43d2c6393e5451d52cbc6194a4fc4c9da36859134bdae2bad7127672c895a362cafd130e64a4b26bcbe86176c70f2732063ead055b1ce61ad135d89b126bf18687157948e7135786b0bf9ba1e6114452a265fa04fe18ea71d69f0920ea94f27b14794a4aa69295343d956529ac759e69627ca8d746194e1ad57254765e1fc75967aea9b294dd1b5fa1434e964dc5296b4b296529874346c49c2e5e4bd1b42c81438a5d745da8ea1a7f4d28e3167ea1c96268f)
(k 8 13 0x51849d3c5d4389ba8ce68511b23687518a34b9294991e7d10a3ea9498991aea9a8d12e5ec7312e7d294f61b48d568a544c872fc24d0f4f1750a6126e646d25d662ac89dcc6ba8e86389fa991f5d1d61cd0a5ad8421d5b599282fe6f7924e9ba4b6114731a69e428ec2ac943a08b3db4b397f515663a29628cb2bcd45591376192851934519644123692d869a8114792a3aae9373d4a8db494943a893baea9b2528228e9ab6852e5f515364ba924a8e92f94e448225f252b74d29692a3a6129650d13a689fa9f2f29eb391f4baeca4a593712ea5cbe4a53c4fd2eba8ed4411ece4dd1b5991e504a352e871511ba0aa28e90b92b16c22b54f257590d74b14e3f8b34b90b2f12662c4c4958a63d4d57652675258aa8cb25749d85d97e3431d46a5d4451ab2a5c545192b8a92f92b169299))))
(br 91
(br 76
(k 8 13 0x9d25645b14cf2a652e6e286532ae5214c29c2cc38f9378786394bc394cd714a46a3aab959654a4a5dc495aacd78da8c63a3e8b93935e362168ddc49b94cd75192545c6198a31cc5349af2bac8a34ad1b21653b0c59a36c5a5a1c8da3e8b89743c63cad17ac89d22ccfa588eb3cc335d467908f6192924d8e2d42ae368510a6b986a30d28b62a5451894a8c9492b51c6d9e12594c2c4a616972969ca2a8ec6d8a2cc399270b3ac47ebb3b6384ea8d872f)
(br 80
(k 8 12 0x2ec95a3ea394d2d616750d2979356512a51c541d656859591e88aa1ca69494ec84d2216a30e72155856656e32570b1471f1563acea43c552a2954715628e571547c3990e55a770b97b1c2565e90840cad1b518eb46c5da57152430b3a90b46c4296151cad4e4ad26d7047a0c935d9212cc938d92111e8324d2e46cab0754389d38cfa511658da168151b3c518a31ace657885438a4cad394c52f2168dc742ae57253a8932968aa3a9521655a1cd228d0b4ec1d54649cac1850e39b8d1ac5)
(k 8 14 0x17d14697d94399d4692524ad31b2a3a4aeaa50443957552c8aaa5ca72acc22bc9f34a3492a5e534f25f90e4bcbf29a22cae7921d1aad12f3a8fa3884d9cc8f3c84df52415847140ad41f4959c439a3494a5e69628559c7434ec73931b2c6c55a5e4beca1a49b46cad7e2cb1b4ad9e9d1062574b3c8590f6835195d9789b21d2f639294dc4d95b1b4ed2b67a9450c39cdd2f858758d83e9036595894a8c539364a5471b1472b30c09b2b51b8d4a15f46d5494d341694d46902792ba52cbc71a1d5a1c669296811c653616537426115e408afca94a25d1a654a50528dae8e32870ba6ca405b94aee564fe1671d943490b1a451a06ca8ec549589b8d88b859d52ad1)))
(br 97
(br 72
(k 8 14 0x494cf42c1693246c5426a2a30893c95024c843c54614691cbc95193a965e54b928aca97252b2bdd44439268b8a97419f255749a3082d26452e4a459748d8a9cc9382ec951534a2428e6e28ce6194894784291eaf348e31cd1a21ca728d32c5044c7e4e225555969619e4998a9923ce6b510657895c544f17e7351812a251e2fc4d8e2152577d2fa98d7438c479cefb2545495d94d249ca5cad2f24e52e5f5125697c54518e3456fb254c9214c44defb25095238a33993f1504da8a6365408d391c28e9298d949f17e7346a74989495e4c22d72b49ea22fc4cc9d3a49d2b10b97d248fa4f414c6ca25453cad2f146b0d04a5a3e97d2471cc6ba47c4ca3f272163aa5)
(br 76
(k 8 15 0x11f2a24ad0e3cd649493b44c4c5383a9dcbcac87f1e65e89b4ca5a564ad0e24e26af0c222b5944cfe17485a3f13449268b25685953256cf42c39a4ea24ac39a6e47c7c9bc2d12b5045448ce4f9294792b5393b26e94c2c11c8329eaa47d64bf8ebb396f8f91f4b4388f322236c249d2ba4d645389f7592b93d2cf2225254ad1f286c728623d2ba5a2d3f0e3358f655a564e51f45c9e263acc7287279786b1651f28695a9d469d0e6459430b7133f887599134bd2b24f1d26e95d5422e97255a87f53885aac95a749792552d3995cdc95a729294b42e2a1deab2951b14959374ad129fa161ccacabc9595194a2d2a4ac958e3293c893d44b48ff2989839937295194b49d752935d978a8a54a34be3aa5)
(br 68
(k 8 14 0x2acbf24c8f2fa1c41124f61a688f8a974adb4238d61a48731855e41a3428c5622cae454da41a04389464a4519ec8e1c494a8e3e2ba8d17440d355a95146b38a32c82f9767b21ea33581155e7b0fea495ea38f8a32bd1e2fd1f0d685095359ec2389f579c48f3492b47c358af8f9ec4f9c48f4683d454388ac5f94e5708e6d24a3da0d029d0a3cad2fa892fa48a5ca49fa3ea4d5c9d8af43e524a64e7b12a43d4ba1a9e9a49ca3a5652e3f2929697a575129693a5f49ae82be969f9695ce87292e68fa575125f49b28a71c68f9ee3aa510e4e9365295a0ca7352d39518cf55c6547ad43d92f4783ba524fd0f2b42d4651ca1974958abb9a9739296a19433493f46ca45188797d26ca2ec95a8c878aba888fa4ab2511468d8e94b1464ed8451d6451d244797423eb2a49a45791e52c8751a364ac5)
(k 8 13 0x13e79083a69c4455294793e499a497b4222c8f41861a4a341b64aaa887a6a043989f428833d88313eaf10a36a8ce20fcaf2ec85a8d1e1c43de844794e559b438a0c0c8c226cf349468a311c7327c3993e4110e5f95c518e66d20d029d15e4f84fd944ed350a27ce229cf62429d21e0b6aaa6ca495c554610a61156518c3152e8a31c479468a5d3498a2a41252a695d7520d1d408ad11e4f95ebb07157a4cd2950e257467d549b8e74d474c24bc71cc6ca5a485d2c1cf1629d5e41d542b95e41d3495d765250d3152498a935d17e1c54628e7190d54a58279c44aac87190d353aa5))))
(br 103
(br 76
(k 7 11 0xe326caaaaca712938e9621d2f9d9370a697a8e1615ba4a6e4a69f2f29f4b8d84ec9c97936c728d1b89acc95a962750b978a38991b0fa8da8c349268744d662cc9fa8c8753b1442eb23c8b349d399792b534b2aab398984951ed32ce96236974e546b5)
(br 72
(k 6 11 0xa30f61748734927408a352ab439c309a6aa38c8324cab28d4a44d3abf10a3488527d4f3a8754e83d8dc615688fa635d1c76524e8dd551d52acc5189f24d662ccd229ceac511659855d555a46d1eb5)
(k 8 15 0x13c8717e851e4499c43897425ce223cf2b506b348b31dcad2c82bab4f2a50f6b28a3859315954d8da569d22628d763a8a323d6a26c5d9a55a38c51afd4ad111b5191e28d5a1467321caa9f45198ed94e8bf3654a810de13d264190e1351531459a74e20b69d136b3314f62ed1e0d2a793f2128c5194ec710a27489ce546b33144e91eb53a89f1167b13a850bb8990e8f10e3ea8ca253c9f2f6a7b1c5188da8ceab5408b52cc8504730887a8ab48f52a84538851f469a56a50f651a75761044f174a50e68110e2ac81508a347b1d5a11328cfa9d0a3358faa55f89d25c21d3a4ad569b9658da8c34ab452da68f5a93952451ad495afc42d2b51c742e8d25a89f5fc958a89)))
(k 8 14 0x1374c95a26d6ac714abb1465a8a32848912f50a34935d839a8d7f1b085acca1a72ad2bd8e13b295fc4c50d7e2b57694863d0d2f4c45196628d8f29898732562867325e425765e50c872df212872f3d9434dc92c4c58e86599432f4c8a18d19f9cc9751b1c2e91a5a87b50d4a12a4e8fa7b28c8f6884a94647b45020c72cd0c9096ad71f48f448d72148f11aa350aec1ccb23082558e731c67d4c94b524a5d9451c743498f25448bb23c3b90ea350b1616ab))))))
(br 142
(br 81
(br 94
(k 7 11 0x9ca64a9097145325c8852365154d042c892a692f4287d6064a0d74d0d685177255484bd843cd342dec250ea2a0a157216ea709b8594e6b186931fd32812169588fb4cb0ccc4bcaceb9790b21440a56972a64a1d6369126e9290b4cc859069e25f151d4ee25f7508797a876126439c96562ed36a1)
(k 8 14 0x2654f3d13f9e941adaeca0c54ad85fa4cabade87290bf4996e52a6e5367a9287d484a12dc8d0d6a52a2a09431f1429ea4b1b5d8bf59ccc2ec9497659d853d53e86928710956897254ca4668cd40942992e2870a1638732e59a1cda34d5b8d126f1b0e751ebe55e829bd0c5a9432555c2c71850aec1d4a55dc7e66284aba6725858911523a9326f08726542b718a2451a3a871284914ca4c6c8b7389a248a963612250c6c284a58d891558a15dcbc389432595b3c4c885a688a8e7232b9345762cf3dadccc42bac2ed262249142cae5e18a5aa2485a6439a464a56d0b18b8111e4a8934c885a4d5347d12cd0a8a25ce0e25cd7d4149aecb995f1518a4891f64d152ed7285a18a8ccc68d0c27b513466675cbe72c3))
(br 76
(k 8 18 0x12b61b3443d9ab3ab2950d71c5265589f5993b61cf4545675652a4cd9a18e99d0442a1f61157519ed0c47ece505611af519e85ca4cc3668a1acd34a6a5217245952c8859d4d6356ce62a56a12eb72e90f41166288b339c49af4b730864d0cd759d0233ce36119233f222ccabb0a467a2dc2dce240942c94a850a9ca908f4dadd9b1b27630ca4a44c38b5cd8d72f6de1c52633d53612164ad922ad6f519e8958e7585713c92b43a443ca0442cf2a1ac8b7136579c461d44812859b2512a187179e89556494b3682254cd0c3669734ac9ea23ac2258664a5461b3461aa33d3895933464a5543391d64947592f591a68dd25220839dc9c95b1c628a167b4ca18b78daac4ec73d6e6628636b32728abaec263c99dac619c4335868123692ab291b896911ecf2ac69acc3f93b63a4e4ec47a4da6c32c2af8a56196164baea32f)
(br 71
(k 8 15 0x10f187373ace30953366e8f8d12ce7b332424598e4b85ab0cb39993d75d5c3451f99ce48590bb090b9e90b30da245dc74329a326865be6e50692192b7192cf192ab11248af45b9ce9093c2a56e26d9e32464c8485d0454a86d1245565d12219ea9245922e56e5e9e67a156908a9a08c7408cf48cf50e0bb49b24508eeb7126e74a8cf05dcf54349b259b1b0c9549222a48119e91358913c8a9204911ce32616939e6b243c9bc2d1b217675650e34c59c6d9b25050b2464adc8ab3c40af57618e7b2ed6656c40af4c30a15eccda62ec3d8bd5d956c3a196729b5b156325a248cf49ecdc678cfadd26362ecb32ac9eadc48b0dd72f)
(br 91
(k 8 13 0x8715621d364ba04a09171c50ac50e32ac9f25d0225ce2b51492ce425e502a50710a7b0a0430d04208b3b0c851a12e1e49f90b144f8d28ca5e8d428690d21755118c844293da0897a89c45d885a1a3e2ec8594897216a2814ab243490e3e8f22ad0226ccd4686b0d222d2657d0c5da167d07b71a171f4a93730ce32ac1f5171b52b442e8ab4bcc23889b25c2ac6149b244d9d64229c9b25c71136d10aba5cba26c9f3ac84f221ce32cc4b916ab3e8499c69705d4dd2b8da1a9b0ba9f1364b92145aad022368522c9752ae4499761ad562e4ab2ec4991a5292b61544c233cbb12a34a4ce24f4a72ec4a9845c92671a08cd2ec41a4c75a9d02a926e958eb1c69bc6d5943941515490923894142d0c528853aaa34d15659d5e422048da3f671032122f594a86b344b2c6c5ecec6387d498e72b256eb15131e568d9d6ab2ce5ea1)
(k 8 13 0xd92773320d4a49aec9b27a172a585aac68891284de49b3c68868a9cb6286bb26dce6c89117697984d9315424ec2cc9b538fc63944cf49b2448881244f22cca15c65e2057e2850ebd0a92cd4a4985497ea524d0b558a5176bf15649ae5ce38cb0942bb2ae4899955d412469e4be6e26f3b54e86b327a0feb3a78739b87fa1aad924f4890eb411365fa04b3a457a04f9c59254d84559535111a26d528117a13f6115751648cf54552911ce97a864a85)))))
(br 148
(br 100
(br 76
(k 8 13 0x9b2ac9eaccaaa9629cc79ece4a691b4389b668532ae7ab71ce2150d2987ab88fe55c94479565cd4b4dd672f10ba5a7a4a8af52d139c8932de362cc579eb871fe4a12e73accc3979392ca8dc4c9ca374b12625d6661cbee27112aa6a8621ccd8da72152b32acc39793d21c4db3450c4bf6539b2a1a616ba3acc3a6cbcc214d2556e8dd2c4acf424d8e54cbce34117d97889ae6724e6ba25644d7339aa92fa684521445975956a561928b2c4ca6adc26cab8990e66c94a594fae8eb92a9b2f30857c4d4b2dc57c9459a9b2f38d44a58719ea9a25ceba184bc2c4ebacc3085d288fa8952ab97871143b0871a0cf42ad43b0a834d18e44cabb8d5636694bd2a4712d3712c238d464a81)
(br 71
(k 8 15 0x9738ceb4cc99d3539145858bb8bd0c909411b440a0cc50a740d947ad555db09132e28995da5e749ed84e22ae5ed8471937652af552cb5d428abace9099a89decab97a57f024f6c2a0d969a24c3d9c541346731b0732e576262b775865286f50e33d598bb294b99ce9d1d685618eb2a47f1669755cbc15ed12c2614e8ab1947b23e57974689037d13e4bda20bb799892fa8d35523d489984a5a5e713445d94e814685da057b25)
(br 66
(k 8 14 0x6c8e7908b926cfebb1264e8574cd36cf06faba4e4b94143acc4b8a230a4240aac26d0f5f90e2759a5587107f57187434e52a2674f1272b3465e257614e55750ca78af09eae334bfa1dc446c81b28ba9514390aaeaa12b5750cb4cbc1e92a20d43559a55a65f614e67a5a4eb09598a8268895b0d5d391d72fae95f45d0f1363d13a9516653e672f2ae9ab70d624c4fb144daa4e21ad02275a52a7955854d0a63f9575523e97d76625745115e6115e5fa5e712aa81b889b314abaa489af6a21769d13e9ea5e43aa5a325)
(k 8 16 0x4c5450bf5494a33ca52cf3a71282a595f52e866dda114a59a0cc59e852b6455bd44a99e9339eaa0e37baed842fd4e5e86729c9721d524ec945c936a9931262b39789b2759e286d92f5574d16638ae22ada2a0ce455dc64bc954185dcc50d5144ad568625c5998b3d12e75c5c9ec3c988eb364afaacac668b3a7a5654d712ac95aa89d2567aaec6c30e56869312ce7aaecbc52e36336564fe5e4844995f2b30e4a9571b45eaa868a942d174be7b43b08972864397e24e5e8d09ebd4e74ba542fc9f3e92aa938843d44b0a0466897c392b2994b3468a2569729c9f97a3422cfa2cc8146aa41376140aa24be629d928e31868bd0c2ad2fd08b32552fc597350ce3af89541c6c61a363acb397cce9a2349d165a597e97893256c2711762ec934ab4466a5f512ca1252f4684b9c52a1047154d0672b7))))
(br 103
(br 76
(k 7 11 0x16f4b16ecd166a68d78dc4c4ad262cc8952a8e5bcbc24d525692f24d665291b5b89da371352c5994a5ba8f2fb89c4618b39292b49495d75159790b5b91328f2f19ab730849a9b1352c61a8e5bcbce3510b76692ba5887334ad23638ade7a4cd3912b2969626e7b1b5193330d651669332238a94a590b51a66b751e5f410933f98e2b451af453a3e47b1e5e30c51af64a11ebd8d899a8cab38c51c6d6e81)
(k 8 15 0x18451a145d85951a0413671349550b27146ab459913988ab46851add029d2662b69a23d339798b2635f4ce36a50935191e8d839a8d1b408930ba5193b43a042391e8fa355a28c4cd6f4d10b4cd472f13d5b97f1b52b442b49dc6f16628b722d2746c9354c24e36b30815691b2db4eae23e1f57a411262fd1a52881257315ed7cc5518ab8945da3cc5966afadc979a22fe82a8ab4204822fcbdaf98aa3a291b166571045eb14fe12f42c94aba5f1b0d24692540ab49d92645adc499ce5ea8e66a911318ad310325478bb1768f2163611b3d51f4e9528123e8da954623c31e3e6b9c45da7a34d57a6c848fa369e92110b9b85d8fd469a2ec8f92a055a89))
(br 133
(br 94
(k 7 12 0x17493236a51433c90e97a7ab716f510ba14b4f50ab90d651a6451aa56e4bc9eae44ba644caa4c3410999e885b28a32874b44e9a2ce6b15a5bb5ca5b1ab28a3a68999ed0c5db7a238c72eef657eca25d128fb09255a450d6e4cca5d0f1f651461e4a356d16e22a54b21c5c9eab0a8ca18974c8a354cf6822fac7ad72f286496ce3644556e992a65ea3147132862b69a6a48992d2ea281)
(br 85
(k 6 10 0x3448524250ca5688815c952b70c55b94397a4a8f11230c89468c33454a31d02ad2865b9766398618ab93a8812a51a2875f20d4aa318e18b3d0855bcbc3ac936298e61a8e8231ea22e456b1d0299)
(br 97
(k 7 13 0x4a93352adc4d84a91c7327d021fd4a1cd1aad14a8f15a2cb4d4a8934692f52a8c5356e5187310ab750c24d464fcbd022dc51cbd4ab909320447a948d568a6d6c8b12bafa66a551a24498f524c855b84eadc97a4ca53884ebd47714693214a68a344e8692e04a1a4b714094d10f4990ad0adcabdad59a8862cbcad14aa1a8e8299)
(k 8 13 0x932ec4d9665dc945dd3446c51ecd262eeb343161484972c29f468a3545211334da053a1748d568a1aed4a24c9f07d4d93e51a5424c874086921d1aad14b4cd164cd46a568866e2ca6a5ea195c759466d1169b85d2b68695cccb08a3429338a842b167a2c333a69d41753b21666a55c89312f51504ab89320d0246b5c4992f998a322d1a52b45523346c8ee49b5c97b1c629435196597839b1c97926c50f297b5ec27109366827a2dae23d8e0f4a1b5f0209bb0972cd35c8fb1ee28104ba8c8da6693669ae5855d5553d6292b126a34bc4dcf58f4115725c8b14733668532552f6390f6bd4532b7))))
(br 115
(k 8 12 0xbd17a991a29ea96a6ab4264499c6c228da2264abd1d59a8ce418757ad89912e51d5d572f093155aba8eb6a58a35593f2ec51ab65dd1c2665eb710249da24bd335961d0c4c8ad29c89618a1ab5773b15a17b4b2875b22d461468d11a952b4205468910f51ae43892514f7140937a8a8299618b0acaa2a4a2355ba7cbd275d818537b08c3a8a8299132b92a5673317a5045e9befa2748718e990e6bd17e4ca6c929525eaec2e4da2eebe2a5064caad0207dbb86cdc5454bce60ee996ba8c25ea626506364bb518a3a1aac4c89951a6d6e344688a0d7c39ccd72549128109bafa664e92a7518e5f9565d9368d0a25c8b963a65271b)
(k 7 13 0xbb0474e6ae8f893295725343c8e2a52348fa0512ad2c2535715055a4ce5e990714692f2ad3a2ed5a4bd4a2749b38c90b0cab10a4592e811b299a957246cab23e5691abb6889307368aecab548c30d9b09c4758c58dd046b89d61a0532b709b50d5a2ce8db5d434c91b5b88525e9916e5c95234d3261a08b3a148f15654ade621248523c24e369927a4d9564f576b7176a0ab502bd)))))
(br 151
(br 133
(br 100
(k 7 14 0x1371673d17557521a88baac3652375da08a784bd8e56bb17b6b2c2792873fa28955448bd867a17b454dcc7126ab1429d92adc2ee7a5745dac33d8d9372ae4a8524a29cea144c70e6c3af8c32ee2e6797a27a852ec75a6f1b1fc89a5d568f2c2232a599b6512b63a375da0863d048dd84c4d467a574aedc450d664a99)
(br 82
(k 7 14 0x624a127ac4903512fab097d344a1d867a28495d4561a294b5d56123685256b0e84692c250a66936511bb0aa2227615468a47e42342a134428c86934d146558466369f89951af439b1c47932c3ae88daf4cf30e961f4b92857611ecf5489966d04509453d493518732a49747889344912855a4dd3359)
(br 94
(k 8 13 0x2ec5a86731d462b586910c7488c7a88bba0dac23e4aa686ca8cada096149545b887d2848ca3c50ab6a230c8aa8a92dc44975a5d91f51c7851d44619774128b71b5a04a289ea06c22b4a3146b916b51a64586ca8a8ab9eaa68225c51ae4184fa42aa499a88c4d85511762ed1f4ad474150adc4c95228c99226a22bea2a4aa6d845c8ab54d043990a1688f5aeca3dd4502585510634c953413084b932c730cb3146ab4885dadc8f12ba0a8ca7d35252b4a8a65429318e5d8a111f0eb98a6a828118e5dd44b5559412ee6e4969747)
(k 7 13 0x49ae46b98ea12a40faa12a546cf14648b0c30d435c95a4554254aac6c8bb2b451b3c5b95aab508bb2ad5214251a05590ee31d425955268adc27512c31a223d263456eaba6a3418aa319a9bee571b591e9f8b5a8d9e31462a4cb751d5611e5698b1552ccd6193f24a52732c7056add0248943610f5a5aaf37ac889aac49ab2a3b0c524f29f89747ade9a99))))
(br 139
(k 7 11 0xb594abd282529924c4a55ea148a8a16791f5051a24c456b291284cb977415e828543a2ccca1cf54aad0bd3ad1355844e3ec9282bd5d94b297272cabb122eb61a3c9e961504a5958a0d953d9d8b0c35194f4b0d0e6617b532829ea4d33758eb282a1aec75c54399d65da873d558c93ad86b716e504911fc8fbaca689dcf522a0c9d8628440a6ecf14e5ca6ec369861b3cc52835b0e7a0c54a1cf55699)
(br 115
(k 8 14 0x4c4871b229c875e8cf4cd045f96f4d0e643a9433c7b5e93252c4c4c8a5066a64a5a0a8e369319ead850933418a8bd4c67a4c48aaf428532b1a4eabd6463d3626ab2721ac8f24a47a3f6b3d8a345527ad851c94a0d269614a939ec4f66693aaf5b2ae261329d4f51f146a7a18ad49e76c324ea18990f72725c35a8e2623c429532de762de96730993da76c7132a5a8e66b3112119a097a5853d47d2152a8cad08fa858e286a628525a293ab79994911f56ca7c593db1a4e224a946d3443542548d92a54b411ae2a6c693af43996e4f50ac98d8a528a9eccc99a4a8514e6c87353d4254adca0ab676bb)
(br 166
(k 7 12 0x9ba4b4b23e4949969852a65873b23e505aea388f93921132b997f3b56d4b598a3344996190d31d4769ccca2b3a8f9259d85d9c44cd84d0a84d1b99452aebe47d3bb4c4c388a9087beb4c4ca8cab4088d2f4b0a652616655a3c50a7aad11268a8c3894299528598aba797f650a75189959ccca09a33d5b93324c5491e42932b32ad931b)
(br 160
(k 7 15 0x2a454adca50cd409575b94aa308114297438a12dca59b89eb24a5598a32fd562a5777311f409264c51f56c8fcf54ad3142498bdcdd2151e0c9e9b228eae53d3db2d8c21cb2a04a5519652956646d4569d2c5297e2c71b519a6618bf2a577331422cd0a2ac2cd4ad330d324f5332acbb5b95d4f55b3b163b2a7a4c5a62c71b485562977334d635d9872b)
(k 8 13 0x5d10361312a10ba5b89128772247124651551503510a228ed60e71b23d265868e2eca95b821d475140d94a2aa24092524c8aaa281b58a35b9134ce8f7109b9751e23d714086cd4d454dea223c814dd43590ba408935091f57515a8847d44a5a9224e729ed86ca494add1ee2364c74dcb295d8993b9388f4cd5192a2a912569e8a39293b45525a88d3b8a04559660973989a86b29928e5b93210ea3142b72a250a66921875f123699891b2de8a585319e88dd244dea33d51447942466c223ea228e6365236a2dc57a15713435211568f2dc90a7aad137489194094299aca9454847ccc98a8a2467a5a5732fd4bb2c6d664dc9e88395a3699adc9ea1450a36276668f5d863c4d2b262ad9319ec6d56c9))))))
(br 133
(br 166
(k 8 12 0x4cadca8a9225463b368230d419e9414f4b5d0d461473f524a894ba0d14a0aa268cf56f1f0d9a09611474930666d066e1ae5c8bd54d04d1149226c2688a3a0cde7a31c4aa82a2adc9eb3c3467aa5aac9eaf6771b0852acd0add722dd4233c3d91eab2ea41869a4adc29e7655e7ea0ab4a198355e7ea0a8d4a2dcad1b33b29250d051b2117a6892a27abb17aa951961669452862dec268cf62e2e6b8aa2bd2953d28e2614f5b95a39d4955d46a518e56a3643330c3c68ea2ad3a1ce71448c70aeab508cd549334f44f56ecd0cd9ba7a28e66cf1665b956c713d40aa2c34c8bc973b0a04a58875b933b594ba3d441e6965193389a857b25)
(br 161
(k 7 12 0x18ea89432516e545872b2664ecb0c6cb0a37655667a1594f5219d93b4dd56b7a293d28aa9d44d15c450879478cd4cd664ac91612dd45526ca484a295f5193d56caeb2a524a256a316b48ac33db291f496e2bd0ab499215955d23f3d6494b19b3d38d4a23699a573d27652e3e95a5417d32409522666ba2d72cd10b215b9334846194a9516ecd568aecdc9eccc30e7b214ad4741)
(br 146
(k 7 13 0x5d1612e866adcc3228d73aa045987561a4435c8728d6e55a848fa8e29e53d5761575559da561768a4eca3c84509872aec34b11e54cf6fa4ed452be9dc849da8e9bb36e2315512a48d266a10a199a6e9ea3c4f5224f6a250a66b2c92beb5a8e4986751c9315651626c21b247d850252d6150859a3cb388fbed84a128b516494528b132a25153348a8ee2bd)
(k 8 13 0xc4a573d5149ec8447e7aa2a949b8b0b24a8a965690d6428e2a8b96f0a399c566e5164228e3f412664cd1f4ad46bd1492ab33b089ba425869745126242732c25d5ed4f9d93b2149da437527761be93b1579dd86cb3d64891284b094745133b08992776148cf57a53c295b262d54998c99ba42951a30baa2aab839b95f9988faee42a314232446c54c5aa98daeacacd0c5576774b16a33434b14d75b9562dd7a23ebd488992aca526ebd5c851adc5da04a52669daf5522ba75c7c26eae9ba9eb313bbab12b0d545592ac564cf6831b))))
(br 139
(br 91
(k 8 12 0x4f4a2a3499d4c6ca9498af45f849cccbb66a969093b132d9262bd9ed044f45067a937589ea831b27a5293da0ab297718a9cc521558af595595058757131c488fd16e2ac8a112ac9a086299b41257594c9414c45590ea15ece4625418da664aca5dc5591334f59240d04b2a9446e7abd5d94b28b7156499295416184aaed4b28224e7b1b55d0c9e96f4e4cd9986ccf556485474f4a5a42ac8bd9eccdd658c9ed4c90d0c52d59469215293d33682584b0d2d7b335d89556452932a0cf439a8246c844bafdc615e8d2da53aae9d26657b444e916b9266a0a65874d)
(k 8 14 0x6ca944088da6848afd4acf05fa6d9e5c5212ab415d85dcf556c913626e8248891294a724cd63c8a1aac9b5f891a589b43af44cd4a2fd9e5aca5136529266b1e469afc5dd2c4d94a875e9ec2ed922454d504a56789eaec5da6d7a8f04d956c90a74daf67a34c9552ccda08a096acf2f69a27a38d84a38e7438cf669593252b411266489b5ea86729911f23f3d61921678ab272cf16144b0d1a1c53226439e7a908e7a1a96b238cb90a72e67b4d4e461b9c5559a5f84ccf5212fe9a9cb3e8223681244439139ca84a190e5fd057aad))
(k 8 13 0xd94f423d66c92b2b8af492d342857a285333927a17b1f61d0c4c8bd5189322693af67b14a8b29a93d2d8613a93af67b2268b2274b59977332664cd4a5849ea948da697a4d8bd5589e9559997abb1b2ab13a4ce9a46d7b254285e9871f29b3327ab2a9a5e93d4d8bd55c6d6e28489942bd0895169a2eeb2a5569252369b2724494ec313d89a36ab4ccec9d8bb568a39c84f4ad9daec51a96c3a1861ab64e2fd15242a727a932429e8a112a50ccc50d0c933d93d4cc64da450c850a56aec5095a2856e267631cd2643847df43e9d437a844da8ab75e93d19b334e454cdd3233c4ccf44295266ccd4aa3296678a3b2ab62f4998a88f2645eae4a99eaae3741)))))))
(br 117
(br 94
(br 76
(br 137
(k 7 13 0x216d72cc6cd0c326467389f4561639c50ca1b9cfe49ca48f98a49c8c7398f0b30d4450e1626f518aa442252e42c9315a4d9fd8e812a24492699951859396290b8aa84216c7a891f4e52544897d765311)
(br 155
(k 6 10 0xe754cd32ccc30b785c8ca8a523cd648fa468e88ac2c57c8ece4a50faca8c448d91430bb085cca495a92d916ec5a08c32530ba8cbca1a564bc95e05024886bc2ea2315434b)
(k 8 17 0xb71fc87a9c890d644d0c87d244f8a3a78b70816bda65e4fca38d94332c205b262926d79187f364a72a2c509b889032987c941fd8e8d93b14f29115a8943250a163a53110c52c97215329a8a2217c8921c932cca750ce5b61cca1204102c2dace729512102895689f3169ec70a524d8f1b0af7a893a795a54512b90c221661a887f2a50250e2329978a5204c8854986a240a232921662ae69628481216b919642d4f1b1b21fd0229e232951c7c628c78fa2a28741444a9a065235c5b94edba588fca5150976b8d357859ca43fc54c55b9ac17293226521f5b245d8a8a9765e35c20925b0a9311082812445391b62a2aa13c850c7c1f4fe44c543089718e7350922c523e5495ea74386b2bd1f43d472b)))
(br 86
(k 8 15 0x11b2624e6a31f1316c976205132f14e87ceca188350c53aa63f412363c91b24c8dc552218f155091f13e8d902559fc20539aea2a92a351311087cf63627c9e9424f5034709f9ea669bd4d3b929215465e12f63aa751526224bd5d24b5124b491134091f90d16e2445214bc549225d2423665f7b081878a78f8c797a7e7306b50a7c92a5e9ed3e9a4548dcdc308592a4b9a89b21aeb99ec7e830b0c28d8ab24d2231d4231c4f9567f18e8d4488d143173518f9418a9fc40ab2890c2bb7392f54463c4430a2aa4aba35d21a2dc4c6af26c8c74dea34d0a39b8c78fd061624ca69438aa1649a444fa161e51a8961c8c4be8a5848fa867a9ca2242d4b48454989484c38d23f79262d911f0d6815c91f5085cd7d0f988814eec33da692b4dcb0cf6b223e909849bc549bb64499ce2e54a5dcf68317)
(br 66
(br 72
(k 5 8 0xd915e73cbc8a9ae2fc9b7390b47d2f1b32c2ac9727ce78590b8ec9455a3711)
(br 68
(k 5 8 0x5c4514a447c34c75299e99636e4b210d326d155765311)
(k 8 15 0x9b14e571234d94a490e745d4e42d362dc45c94ee39d06ab14e39e4a652522cca728e6229c91a22a3a09648d8b7988645371b496426924a4a4b21644f6c234c84423145f964491885b95c5794a491945fa2eab3085fc6d3728b2428c8e91aa78d8a6c45314865225e92c85319b85ba4298ca45bc6d37649e4518412342dcb27f538a33b92326f61216919946b905360bebf1dc35a8698a6d92810e757d378d90b39e4a246391e461988d72fc979179eadc4d885cdd2b47d4641a08d90724da52a094d5b88fca541a1cf41fc87d357185a5f2590835a47374c495d5c85d0c8590b47d4a4992e39d371b4bc47e362fd1f43e8639e5ea308fa9e1629e8642d372540ae48b9ce46ca220846c8dca54e32d766290446e7a51a09311435386b35d43b091ba0a633d10f2371f50d4f2913646d2553c5502a9)))
(br 81
(k 8 12 0x14327a9f2be7f28e5fabf1b2cea7c8ca18813fc4c39e4a9c911204b9262a9948772fc6d93194a9e362733150492c84738a5aa64a811394754ea1a2c7c4f6369192b29d7e50ca92e45392954c6c92953458fcfc48a522343b996899fdce18a2063a3b8a159cad6e29a8d11a7f246c55f891d2d394555f2f22a4554e234a98fa264851f39e52142bb11a62afc4588b73adcaf9191515f4956e57cac8ac8d1f8e82869e2865e21e7eb7142a785cdc4b8a116f0b3f975262509532562877498814a4468978ea84a6aa54f0f)
(br 101
(k 7 14 0x27c9b2944da049183c89343b1449adc9b8b91f4562221d111264dc5ce629f2f44c24e2f3d8d92b44d5b0ff1f14f3322e21d4f3d40a848d89339e52918a59ae3a24ca68e73150425eb725d261ad4e818baa431d2631d8a1fe2a912362065226d4330e46174408d7316536108750ce62e54561143254e63a47d2950c8ba6c4f9fe2289)
(k 8 14 0xd34ba8485a945047f2257ea90de1dd7e89aac31d173fa1e9b26e378db42e3e14c8fcccc31ccfe35cbf87a9c538a7408f227c9b488bf4bd0f6488a94f1b14e81226ab50853aba8da531f147294a13f8d74dcac27e3e87c948fc4d131102bca51b25e2c9ccfa4452b4692b24b2121c30afc46e4a4868617e9b9b89726e567d6491112485a22731264f93731c7327c933eb24f25045d2834d5844dc9420cac738878bcf41ac37a2d36c9408972942949f4589f499174c5214b9e4495164ba05720815d96a5990f4d94f251768a94f3123a4be3634e2e29e1f3d0d797a4225f0b4383fa1c973ccdc39a7e9b8c7628a9aeca7a385dc75179e9119984b9772f1e41cd233fa1e2b2b5087711b2b0ef0b1425f8a19588d22cee7f1024f51d3ba569325253e6e10c938da561761e4cc9ea72738ba9d52b7))))))
(br 100
(br 91
(br 149
(k 8 14 0x4289d6191aa098f3f2433715d8da4a57eaf0f2ca1cc933e8614e35148541628499535148541598b2a14aed8662484b0d2d5f506872f1369084a9430ee934cca4bb1469d978a592faeca61e28ca1a7451b64bb2bf339fc443b9252caa2a8c9b31e7e222abca61e57c9fa665e25f599bc8c4a5579b8ab9535157c1cd773b15194a665e57cbf4dcc79fc743987559d2a4e6b22be9643d572c3399e86b1cc628aaaca4e5f17)
(br 139
(k 7 12 0x4c44fc9fab9739c957a6cf4255214be6225632145b0a9a9d13e9511e43a42a2a5e4aa8425873c1a36a99eb2c456628c8b9a4c49b2c4aa6c4ab8e7b4f15342d2f2c239cc89e8a18ed35394beda2862a4e4b0cf447cbe8337)
(k 8 14 0x2fd572423675e2e9313bd3c5f850d0d8f470bf928abafe324969e464c75b471d5e873f1314e8c528b4f4789d21cab5fcbc8e94613ba329b7b4fc51dd57e4551d0ff411c74db39292843dadb51506b2556424545da82aca9b5151e5f372ce4f44f51f57a187526c8fa793da393d9f84a64a8ca7b4f2974313d2ae8612659aad29a7a3e5e33361285510a8a551e38e9e5667f5750c285461e54f598f547cbe6f0b27a4f6aeaf89eb1e8e27a2cb314457f830c551d7eb3a7a4f6ba54d5c60e63419f85fa42a0a9b231470b12a5bd3f9ea431d9b8bf27acb26265d3cb39673797c6c9492998862ca67a1cc9dcf4cb5989189d31653314f57e23d6146d5324a47c2c4ecf491b1686314994ec584739927a5993d5fe0d6d24a4c53d94d5e9e494a6a171d3320e69d3d90babca66f0f)))
(br 76
(k 8 13 0x11f10b50e5242e6eb3196a921620cfeb90e224c9b5497223e931d56625ea92e46cace1e8f07323d662755228d72196a9256364e647acc39ae61e2e424d1354b2c97aae2e97252549724a4a92e61e094a334b71acc3fae4a98f9138ba7c195433888f4687d4d8a3146479c40cb513891a45d3648e33153a8a194623e5f1f17247c54fe1ac3fae4359f43590e8f4e86511ea91fc8fc6435a1e9b49abc8ca2647c59c4e22047b6e3e7f23e750af3f93645e32939c91f2ac4e966579571321d599291f20cc2897859d4a78fe8c91385a4c46a765ec7)
(br 81
(br 87
(k 6 12 0x4a4930874687526d194e929629263149327d2c919139e80e32b44e5ec526d4394877090cbd8aa1ca43fa47378fa1448d439b87527438a8494a365f150439431f3f850c7c91cbd8a2152739)
(k 8 15 0x8ea529bd0c488835d973250bba1a9e23d4f4fd2f9bc8caf97254c6c4bd671307b4465e4ec9d1cf371cf3f22b2f8d9454a492a8f3f28b2f1718a925948e74ecd9a88d94ee8f37918774dc61a8655ebe9dcbe56bf12e35951235434651e3b877197454dc9d5d89c9dc3884f1b83faecde8309e8f5c90b51537598831025290e7f54881236d910a9d11a529fca1a8288a3a1fcc594b0c4e94a1dd8655d2b37cbc319114a5864a6763143fcae5e7b07b9489d55d47a294359d134be6f235f8afc748ca749d93b97ae44bd57a892f858bb51d5710290a5e8621d53290bb25e862768ea5d4b2a65e5464a4a673454fc7c6193a30d7e4f4671ce24c6da5273a16ba38d5239e97574dc97a5277186874789321473252498fea94f92908794a3ac50e6629525c9870b1965ca4d2f0f))
(br 136
(k 8 12 0x7517e851ec535418f8bf9893989a3c4f97e20d335795622d1323ea518e4f9424c53abb0e24c51eaf46d7c94a26428c74794a44d7655c2c2263db1e8e4ac95d7d0b9f9314ac8f252af2ae2e4c4bf2a6af87a6c36d1e3d8af1c69f4b8bfab8a52bcbb7384fc4c4f90a38cab3dafe8e2bc9159c85b1d579f8b2ca498dc463d7c63cecab97897accbf2be1f4313e878af29652a98af2843fa5ea517e4556695638a54a55317e4da759629463aec4d87f4eabcab3d93328227ca19ca671f1415f93363cfc5994a47cfe4a459a1d1a85cbc94c3d1f51)
(br 71
(br 151
(k 8 12 0x52c5494b2313a8a9b2e71770b12a8793a36d5e47d4a7509d73a6e2758e47d3715ee713a85b1ca22ec278936dabc578f563a94eb5f1513f83bb1d0f858b32bd1a274af628b32bc49a269bc3d53291134f97230d4a46448b1499a268d5790f2ec9f226af54c5c27c52a4cd9a891f1238fa949d12299a1e4ce475115e87d0cfe2bcbf1294f9134e95ebb2cd1a21e57a4cbb0caab8f698a829d54d34488b31c6320c3150835794a9d11757aed1a274bb548b322613d5351646af1670f62a1c628fe4dd135793744e2eab)
(k 8 13 0x8521cbb2858a27d3627c5d974a99ac4f90279255531713d3162e1cea91fcc58f8e713dafd5ca8d361f291378f843b149b2a62f1d2669f8a59b87f4fd6713f1352e3e2a489abe2e55cc54a61f2313aa188d8f951186c58793726f712ae162a43d98c4e8bf548af46ca44e9427509d5794254a1cab28655ea34d9196123e91d3462a1cab8ec94549721cf41475235f8a123ea52cd8e1671d48e1e21ea92ae2f1b))
(k 8 14 0x14a4eaec4989d3b8953faa44893a4d85da1d4abf1521270f94a3a0de8caec5285d275023789d49aa62e9713d54852c7d1743e4617f1f43d178e87f244ca0fabb09a47e7aa940859a5ca523e8b976498fea994917535254ea7c24425e9132c8e6e5854d10f234e87f2944da7652af0e79b8a52be5e2a452c87a2a6f231529bc743f94a25d53298f849aa4af878c70e35494abf2ae367b1264e89b2757e26d2e17e47d528107d4c552a1ca4988fe9d4f84899462ca41ac879488791a755e05f54b2c9b043b14439fd524d94a21cb94e91d55afc36cb9599294757e55a5e3642ca1129469163153636cb94e956bf1764a61e5fa5c919ce2a49d8fa1e9f1ce2749b0e2c525f43949312e4aca629d2ae468eabe4a85))))))
(br 91
(br 84
(k 7 12 0x1414549897f2913194c3c2fd3da09314f6531b08f5d8d743c1c47ab5e52a0c6c20652a0cad3a53b6c53a1e4adb71d02f43d4f9ba5e5942851b4d2864be6e9eca49ba7b1d25e9ba7b416b9294bca0cdd770b27a4a51d2654e2849494f39282285419ed344f41de532b49cbdae204db23b392672f5d893297412c297a828112b9494199a2a991025d93d1e53aa527a2552b49c759717)
(br 76
(k 8 13 0x39ca3252db26f2f09d4de668a89d9484965ecb18b43282aca5f376186b23c9b6d86ba5f2588c8c9b8cba092f8e8934fc6cb5c508816c89d35e532f888c514962a2b2f6dcac6194e6292f32d4f26c9dc34659866dcad3794c3ca0859d3e5e1112e4b335e5ef5a18d7143479af2f8c8c710aa595952cf243b5ca5a870f2525995747cbe4a5345351e9fd9c4eea22068249543591ae9487327497102a8ad51ea7a7f4b14223e9a2928f2968255c62d76532f9bc2c6b8cbaa89ca3b6129a8123aa112943d061a272c509db0a83338c8a692b6723a9cd6421699db4d329e9a9cd2c8aa1658e532f9b89c91d508c543d644e94edb14a8ea544651daba7288d2ca0a2a35e520ff4162cbe5717)
(br 92
(k 7 10 0x454a8a63250c34d12fa0a6290a147915192a727d1ea38851c954d3a89b1ae9f25cba25cfa39d174bd0a364db4ac518ad61c8c97a6e4bc90b5e870b11b23e7a90a5f17a0a049da569190b9792f4e62e27f0b2772121f2f243231614867b17a68db4ad2314d3a9564be770b27a979b717a092b48c95c5c9bc2e52a5)
(br 80
(k 8 15 0x12f11e8714d9ec8490b9c97a870b21653b6c4adc64c52599a161ac7921c958a9430a78d98e71caca39c699cc44798e55c94ea50c99a2b3113aa3a66274c78acac32e2b2528831ea251d33a0cac998d78acc485976639972540c446d8f5496164cd378b899a5e4a90e51b5c46c9a38eaa47b4c98a4a38e56c788862b6c59d0e6da4224e5f1712f9bc2e828d10b9e838a73891092b888639c655c2c9c9399ba5717ac8a6a5717a0838e2e85cdc5dc94878cb3daae6062aa0cf48bcacd221645cea8acdc9b93355ccb4bc63a5e7f8ba1e07353a2ad731ccb8dcf48594f2518e6d9418bcad0227e739398bcdc85c948bcad1b1d0950cbaf9a73d8b93326f232be8bcad7612f9b88f18465a04799e86b95c5db210f958cb1e67b17538f528297cdc4758e4752f69cf616a5)
(k 8 12 0x2b2a0c74919418592f8ba34217514c5413a9654f5711cf5109f25ce24bce7b0ca429c972c91725f898cac341408812363acc44dcae22b50b245e6222e71908713a891a36e70ef0b14e3ec5ce0a9a42ec3414087117e8522f4d5051a50c2154b87a2e50e5f310f22be859f851ca55f494b0d765e8bcae229d25e4be864be6238e5642d1710e95c4488d051aad216a89554a51d536421ae221ac35c449ea33213493712f47657113c94d21f4b21c1dd0a4b90e22e8ec653747cbc5862f3d309174448c9dc0ff173591d3c90ea726c32e5e45cd643a3c959f502a5)))))
(br 97
(br 76
(k 8 16 0x9313745e1e8f2228b8c587a9ce712287a2e9f13b8f941a1a5608d53c7c8bcac41ad62217262a7e388e71cea50ff4d16b29a8a231f0a74463e95c5e7247c85a8659ac247ea2a69c459c44a194e8192b6c3f8a598a8cc7c85cdd2b5a8888db85a748fa1ec5538c51270b5981e9fc8d464544e70b11b5911585d2d5a8715a13ab329ca56d92521e4ba445691e81ac911223171965395b0f39e967929a948a58e89c986a2247514a46294b1d3891b40847cfe294e35114b8fc2c309b28d88a543b877143a090b4092288a9c3ba6e5051194abc8c92e3ba7e3e1accb29e1ea322e465660894bc3caf31e861dd5f50c51c648d0ee8c9198ba5c4e912112a54763220c9d56b1c3ba32519662754d4a5722755a9f12e21d3a34e52af8f91143c25d3a94abc41966c795847a049125285d8473d44455ce5358e57d066f2f)
(br 72
(k 8 12 0xa3274b517e73ab4a092322f4d5693d42d4652469a174d1ce45d2f418d90b13b1f0d942e835d1179089da49499bd3423d1f8588f8bcf65ea50a7a5a2a4dd1b25e92a368f3a9021258923f256288f5a88fd0c0ff1f47cbc85a8c29ede4bc6d4b1d08ea42a54950a3448fa9d462f242ea230d3463d055a8d2a229c7939a2a34cd218cd342d0223e39d448f98485c551a2167198e8dc7c38e768bcad4a23446a166114e46a167328646c553a27447c2d6b11)
(br 68
(k 7 12 0xa30c25d584851473922e23e5e9cd645850a1d48b89f2963f2f46d1e23e85a348fa04a5518e765ca45184865e8f49438a8cab6291f11f97a72a323ecb46d4a1c45f838afd4647a056b1d018e3e95a9439ad5a638c43a761fcb5296531f1465696a51d4b2ba884f92f1f23ea78592f294952d44b897b898c539574548fd55254e96a29d4b2913e97a1f3b2ae8711)
(br 92
(k 7 10 0x2968d88597a3ca317e47e82464f62533d2fd1e46c8fce546038c7ceea30d3a68752144ea7a71a091794a3e5e48485d055aa511e39d4342d462b48b88fa16ca94c6ca6a532f52827e3e13f1fa1a8c529471b17e73ab68281)
(k 8 13 0x14632ceb1d1c685c444f8733f91f8590b3aa74a68d2ad1468d851d0d0b8894346c8bcbe9a1c4a34a97912130d355a8d11e4ba969e842a354e44488a2f1f3f8d325f51465264a4389aca34e895116ad23f2f28e16a5252237414a50a07134c452a1d431aa2858631fd0b34c453a15f2f46c30a229525e8d853c7d2b88a751a1cc7509e8511aa091b5364223622592364ae226927a8888b91d4de1e8f979854ad91115a91113e53a353a32d4a23c85a743189f85a544953a4a90b1469523e9da6a351d689e44f919b889fa887158652a08958894323492a57115053a27c42a9c979468f5288d2ac8e92988a8c97a8685a9a0fe38d0d0b88a74a6ab44bcd60aa889fd2a5f89d51a95a281)))))
(br 85
(k 7 11 0x4c88d51ca42d65299c444a4b35f9295c98f2f0b997a731708d2a5163b8ad9f9156396a364afca5731b17e888a19291146d3f17e316468dcbc285771747929274b32d4b9246c54c862c8d46db11e598a1ca5725d92f25e44ad44cb145065ebb1324be52b96b847cf4ad1ea4f92f2f8b850c36cfd2f8894aa0ab444488cfe261429b9dcb397a658f0b)
(br 109
(br 76
(k 7 12 0x4fad48f92f45e5219d1e4650b45d4e54453a17410fe8594ba1ca5aeb90e61364bca51224ca0a84234c28aa755e4bcb2a2b3910b53e3f4d0e68d8631fc3fa4c759c91350e5f295c847d1e574ef2f07f2328f8fce54a235112172523f3953b1c8fa8647c1dd8e53cec8fc8e7223c97979395849794338d448695731e8697d065249497c5eb2c5)
(k 8 13 0x27d129d13a5995e2349d5da84252a92957e4b8c52fd4e1024d94e8908d5da74274b0a0576a1889ec54972504a710e9d0fe53912a55f8bf5989d8882fcbb40aa4a192a14176a92848da0921204892a65222ea92863a47c911224e912bf1024f69a47d0b4f6822a2c794ae4b352951224a91768110246d3447c81549431d9288d294c50c74089329d4ab913a2249d52afcb38d8af83bc7d3fa69338baec4497e5da76228f14e35c50dae4be8281295721c4752358a4a49fc8c8ecac73cbc1bd064a4ee204a6a35ae4391e285254e511538774fc7d76a3))
(br 76
(k 6 12 0x12f49aa51912671252b5282466668aab427686225159ca6e2be662765245459c7d29438f22b2ad4a83f93aad2cd3313b154a65ec725e2747f42e9a494a1a8d2f948276af2928294cbd8eb9)
(br 70
(k 7 13 0x4ea8c4953a8523cad14656851aa4a52b4d9454fe4e5431295494a56c6d4e2523d91ea92b5122767345451a4a852468f08fcbce68a8733887f3650a3451f114eafc598f647845a168a9fc47e228956b1c35ca19ca4a858a1918a548e5e428a18894d4455abb)
(k 8 14 0xcb2b45a9531d50b1b2349023a9c47f4e895176892458f11071a1875858fe4a8d923ca35a8bf494750ea8f5c8bf54ca45f86ca8d6a31d4228d531d2662bcfe32ea24d85696a32d7663a06823455f172858ff5110a65a369b2628d902a9948b3176a10ba8daa63a9318e4fc7fa89314d88f284a98e89b2a6522ec9fc445d9532917e32d4254d0502870ad4452f5988913a56cf53365886c7c4ec8c8cb65760ff4d23697d057224d1926c2765e8f23f1b1431fe3f11035c7cfe44ab58e2a52323e47e7643a248f848c7ebe0a31fa690e7f23e23e5e889338da748da9d7ea5)))))))))
(br 135
(br 94
(k 7 14 0x284216a32b5224c9434531a4bea29ecdc518b397949a6d4c24b2f0bb3d1228712250a8e16752664be8aa9847b2cc334c2ecf48713250a8e1630e3e7f19613e1751f2f4f44793687858d38fa242dd17a2aa647da66b847a7a51b2c23d0ed785a4c2861628a51c2d961530b1871715185a7a99cbdae4bc50c6dcea7)
(br 100
(k 7 11 0x2dc929d47f0c32663e31cb399a4c92a7646e66a70b392925518c38b8a5abf3128693abf4d266a5d46224c49f91b8c205175494e4f51148dc64944ad44afa762455f4ef12b2897d8551accf4b0ae2a8d1616cb0735190b515664cd455789f28c8d2957e28c9ba656ecf)
(br 166
(k 7 10 0x2d4c71673311b1f29c08d5296b11449725c49ed84a4b424ceca44c4532c317e5a8a32d51214675508ad32c9ea8d4a45d494bc97943254690b54c92a5f372c3454cb3c2a4cf528e72a273aa51a4bc93d946b9433d1a66b9d449c7c85a2ed914288a2e73a9ca9b3d32b7)
(k 8 15 0x65ab4af2cca72969084ea4471a86624ad31aa89d0a34e96a9118e8916671a6e99a48b32b469ad42e8c75aa24b2a86a2cf2162a2ad15e9d2d5122169d13b6516a8949532c30d3146cf5094713a67a8f494cadc33e5e4be6258485c5c8bb9c2649329dce67cbe7a21d7125e992664bd9e2dc9985d869234c9d1c6a117e91484688cf1c69d1d53218ecf4cd4724434e5e4392a4e8cf3aa6471a274a46d241475b4bc7f6789bb3d4215e63b3c67b0d135188a9439ca4936cf4e8cf16f51508568a35ab3c2355a28d3a5ab0d1219f1919e6caab212ca42db233d1254d24aba8616e81544a197cf54a1c6aea7467d945aa242dd3a44c949794652925232cf216e75a9195689ec944ec656e8116e146b792a853359))))
(br 139
(br 107
(k 8 12 0x2ac408a1a06c29d2b490a245b87f40aa432c4795a9125e56a8503411435a9221b6bb22aab26d431123650e222ec8d9ec43a5e8f2b54211f61102658695bd34a6ab55226ca927c7b136ad1562a6168f48af498a861434d5b8c3536365048daacc3979652249188a345a922232c397a2226cab568893649d16ea78d8ad19eb52f427acf2756a6cade4e2d44dc6ca19372733853c6cfe4445bb2c5b92288aad5e16f4d50caf197331b7272164e8b716e8f94c6d1699)
(br 113
(k 8 14 0x4c4a6a5493a443e8ab2d5034124e448b0a04c924c9f2ad532905baba666c90244885a5d5225c4ba874148a9416b294fc67c9d2e990bf19681549322e4992369a18f0b1a42851e4ca35924a54d618a7d85711224799261cc45f87b9499261cf54b1b09f0754b93ea1225762bebf33cc3529275387f22cbb25d5711111449114c9565549b32c44d359ead12b50c98d5c9bd3542205722854d2c68f90b1b7439493b908a195d5d2e4f425cf62a511b291abf2528f2521a6ca46d3c6d8a95f92b5f8d84a48aa7b414ab2444662a2a829ea4253475234a54aa84a95d9571332953541564549434bafd2116154e524a6caac9612869b3d9f89927a94c6c6d933111312c755a0921a3a762853b216c92e7290ff659ed5c254da285b6ba88f4cd0ca08dbb393150d7e16a63c2d3b18f439ed364eb7)
(br 109
(k 8 13 0x133485312525050b4889b4c93354d8425d3385899abe4e275535713f49d4b4b8b56394f4588957d0c19f33b0ae24cd43a0a634d266558892653a4cc559febe266a0db45593b5f469314a4274a198a57334d84ba244e96a9917657942c713b6110aaba1c445489353851553554f57e25ccb10abf12e2757e8fa1854d94b9c2c85cf547a78cb29e571b0a1a44890a54b94e57aa5962745ac451b3d8a6c6d0a2e73344c63c2c4555f4328319234538a74b95ea9478cb0cd3fa9c38a2250e822748f48942af113b39133e8a74794ba1942974ccbc8d873253236791f3f89ea94ea5387d29c6194397a468f4e8428e36118e8113b210fea1d057213a538fe8113a276527105aca4e2a6cc55213b2b51d0b13f516871f256a1cf542b7)
(k 8 15 0x9987b55a3494a6c2bd2647d86558a15dd0c47abe274c9262912264e283338c9270e7332ee864ccbd29449ca552cb0a94592e12eb52ae229912725254a5d962869998e4bb2d5623c8d1334f53b4361cbc19aa6a8b43556525554399885267554dc5fd0d7614e93ada9b0bd539565daa45dd0e7b1b2aa47d454c69a286b21969da08cb5c4b928693a6465aa652ad1064fd4e5355a0d0d1541a6ab44594f41add9e25453b2493a945d91b24f3d52d3449e7a2169a24e63cf7028129e1bc4aa3c4ade499d9c99d0e7a566aaa29674f545a6d84b2895649454cdc446d564f54a2fb615157a18f615169a9105ac9c97a4e974c8aba5cbb648c718f3d48d05970b))))
(br 137
(br 115
(br 73
(k 7 12 0x10bc38ccd0d394f450d572fb1a8c6d88623ef626ce64598eaf28a4a6a2a6a3e4a69e15a7f28cafaf943222a2aa35f15a859534fc289cd9559286a895329b3a433315526ca9155a1a8b5f9495f9789b31cab2fe8f1b1865f94511e99a86afb38cca2b2956523a793d19657ccebe23d6b46e8f4b)
(k 8 13 0x51c7c28eae9396f99a7c4d946659568f136244c712273938911ce664bc50dec94a5f6328a495374b2528cccd46245271564a6cf4b4b86b142ab25288a6d5ecf12250932312912857a13392a3c9912ecb0aba18ce3ea8e1628c8d13651a8451a422aea2a6a4499679d422c30ab58e2659649c4cccd5632d462fcc328e3e26450af450d662a26651a8457a669922291679fc484a1a73715e8ad42c146b5a8b3e222230b266c28cb1228fb78cecfa68ab4648d26c99c2c4093315ac8479866798e2874d3075556c4451952d1222ac899b2881aadc52126e4bd65b3a3e2b6862e54d59515478a3aad46528903da8c85224a940861ae4ea2cc892a51a59499a4a811d455a345999ea10ad409552891a8926692a462230c3e96a61a0461aaa929339cc4461d65324bcb89a24cea33919f112a29ed654a9d))
(br 103
(br 151
(k 7 9 0xab23cc3a8c5358f632cf3311f272222967a5368b3f0b35c5114c8af4491123d3d5154d488712648f50b6c1466b097a8c7c2f6a251e228f44847967612ce59dc5321137126f1128b6524b4d488bd27aa2d949baf64dd45ae88fb3d649ed3542d3)
(k 8 14 0x4ed2327ab8a7691af485d64a8899a396111351a7ca493aca49eba1a725ac94f596521272d66ea5a8e8913b69a56991a6529475092321aa85d11ebd27461abaaaacaa50a323e163d88fb2ad457c99d66164dcf64ad3fb293f4dd3ea108f5088f52b245c6163daca4dc7f4fa46a311094c4494d866e4944de164fd4519a78226a31154d2326e9eca64ecb0d3b0834eaab2a26a2688a3cdc4dda74b13a4dca1265a755889372f771344a191850b4e773926e16f99a4f376991f6d96717a8fcfd3d5149b959c2a7f33858a5a670b36e76272684d1a2cdca2d1e460d3294bd889675ed53a8a24a38d3bdb0249ec299346534d))
(k 8 12 0x9baf4699968f28cad4ec518ab2245ea959617a8f6dcbc5597a32db664ca49b9564bc4e9c48f6d8a12b461a95c623c479b655a4461847b0d4a55a25a7111762edb613988af444932c3698bd28cad4ec65cbc6dca497ad2186d338e6e36c91aac458e9f28e93a46122e3888a5052cbd1eb909d94a7697aa424c9d97a22916dafc186892ee2223f11718a8c7d2714293c8c38e72a1943143398f9279fc444889111e4cc7cfe2652911e4ca231f44847b1d4725d2628699234b8922a54ecbdb6af)))
(br 133
(br 107
(br 76
(k 8 13 0x9ba0491a3ca5a8255d032914244a7a1ce52ab04f5a95ac31452265e226965067abd0a4cbeca2f6224f49ed3ca2cbe9a335454f52f94c6c24b6f13e5e32e6e2f69e2929bb0c4daf51b338852a4c32f5a6254cd214a93fccc4886d5b97a34cbd1a6b733867ad44faf4a088323d6ab7398b727a5a9064f91e53b2c9b3fc9c55e52929298d93d2e224cada0ca6962f44a99aad9991128294ade4e8b1222b3254651f4ac97937b3a5729ab92f28b298d93718659cbe962b4b52ce4e97)
(k 8 13 0x58431ceb59156479022eceb515546dd34aca9236c97a06a25255a50a2414f97c9c679cc975a95a9111e23ca23a8b2ad4ad4889d16a9115aa140d048d9254793d3c88f9788f438ab27c55a367b08724e5ea5ab44f99e25ca13a8fe8f48897c454d2228d9ecb892f88a3c5465ea5ab512122b8c9448891478815bd84ad1514088f48d3552bd12a2053a287112234d1ec8893a7117a8f095a8ab512594bd0fe2f51e568a5d14b51fd6e8154ca42f494a22ad4482ce5e43ab52210eacaab110eb4d25e56d05424a54d16ead1021b8fe8f215528d))
(br 103
(br 151
(k 7 14 0x1dc48a9ca89969b8a32649153855ae34f52463cad3726651a9f167d2c294a8a9b89728e564fcd330cafccc63899519ac699467d53d9c5b98e19c399f54628d2f1f1a253532638c714652a4494946994e8991a29155899a2acc4b94624e8cd9d4e2469ea32791328728d660f32716ed325c33a8e9e27c9710ec752c68a8e6e52cc728c978fa3c4791f6d9662744799c59d647d518b34ad56a1)
(br 166
(k 7 12 0x12ecb23cb72f73d27edb0c34c96ecd0e35bd2c24a5064e87b38996d929a599a28450932db33494d2c77850a1719ce2b4abd163e4a67e14543d9d3d3369e6727e55549939239294f6d89ba648966894cde976f222516462649fa9e813465359)
(k 8 14 0x1675654f27f651469d8a35653b16b4b94d543d847a75b62d50e27475518ab295924dcab4c863a1ca348d0455451cac9fc7d424ac87488a329694a568744d444e94a2f53216b23448db28d23491a214f276d895cfca2a46446674f25248eb22ecfb375192910a584fe4bcfcbb1765856b399b727438d88aba0c9ca0ca67acb296b0937a893ba48a8a7a890e2999484cacc35aac46a9d921a69da92a29b6870b89f52250a8c99a8a94d2cbea533d5e9674cd4b2222d4d1b3899478a32654337102688a350d3eb3250a36889f9474126e8fd45424dd5529f2924f494c92316793a1d3d658db2cf3d27b491464ee5636d4928255cf64f4f1a666a7a2855951cdca5a7a28e8b1f2469e99a6392333485518a34bcfeae1433b5153d0a3abade566973749ca2c7e4ab7)))
(br 83
(k 8 12 0x8c95f8dccc8da33371765153d8d8bb55622444d1a6ca49d866a8c97ab89f1774f1775f9988fa5c94478a323e6e23c47b6ccb9792f9fb1cab93b928a11a74f1a68f27c949c73f9b86b1524cacc7d0fe8f132a11329fb2c5195250b6e5eb712a5596e2b44a65e8f19d10b2fab894a056ab7698a146c851725ea642f53250addb62d4489124c84f52902ab0e654af45a8731567f4cadc9e87397b25972712a40972549421cd3212a3b11a4c94468932936193d5c442a849114d9fa8311129506ae284a9a6adca8953a3c945190a548b8d3cc3a5cbdb64a53d27ea0c44326972517a4ed45a5851adcad9fd35cf1f)
(br 91
(br 151
(k 7 12 0x1413447d2845c8b38eca0cac50b1cd71f1726c8a1264ea234feb306d1fd6695a0c1863bb398e20cba4a8c327e6e1cd6613cb327e9e8f10212f415454a6884ba55925048ca5c94c6ca0cfca4a47274c8710e63fa8b6116ad127f5154b2c107292948f3f8ea2cc4ba3d3a58551275520fea527c50cfe9927572222bd2648fd3542db)
(k 8 13 0x3f895b7d0c4f96fa1d5c51d3c4ad8f4729a4d9669d89312ea6a8b434f6524a58f3f296438a113d64a5cc74a84bb24c75194d129a099b4b0a0a64fea2cf466897498a154a8c52a365069a956989313f29a3250cfe5054da2a8c9fa228da9a9573881274535021fe82254b52f622992a45daee2f8bba78a2d34e631d0ea16dc7c1b536a5a7a4a87726d461dca6d3c9f19a5192b1f06d43a7a4a52a8f69848d593f91b8fa9e871023e93650a8c951433d7183fa36992a48d9529513f23d3287252aacf597370cb4c94d9fa8e13a992e6924a436d325cd059a132cb132e30fe2ce7edb23ecd438d338cdba58b5264698cb38ca39b142670db3f96aa99e9371a74128254cf5490fe548d350d352b27))
(k 8 14 0x2868f0cda1a6c4a93d498910d6a35e89fa4a7310249aa52713293a5d6a244a325c43a4d5acb236445373b83faa48965892c7c2f67f4341851cfc888752f6867f4daec19ca313a5f146939be9e15b4b49e3e4a4ad9f89992e519d49347acc10ecb17e9e0e73750c9b3f94f2ccbd32d1eab07726d6a26d2f19239d13113d89312edb12f94aac1663e963a1aae5ea514a4fca548af5960ce4ec5ec95263ea871f071a1a2236e9b3f0ee444bd659672f518c3146a52be3f88197aacbd568a324e8723451b6c569b671b0c94b246d8a525e5e4f52f9b85454a89659294bd3da1af51ec709d2ee4620451d5d4d948ab2ce4e48c2cd4729a1868acc51aae22132cd2f55a2f53349cbb928ad494225560a624cfa915eb2c6595a9b22a7199630ccb9ba3d8e36c699b7111866497b2511e4c8a3619b72f19a5eab63e9f)))))
(br 141
(br 113
(k 7 12 0x2ae98992a518646d34a196e9fa8e2aa7b9382af658fadcc718e1864f6123e5492752cc4518951ec51a356e8164ca49f92764850c9d375bc8c12752946bf29d9229d8652c8fa546395f8fa8e5d66ea119252ca39ba656f11)
(br 109
(k 8 14 0x979229d165988a1a84999c861a749913aa1aac7c286be69a8733142165a2c7d33292b2cf65e4c4455471f2ec53ccc5bcf6769194958491ac3652c248dc68ebd0bf31d1f3f8a31473b48d475d8e718f2f49851a4f3b2669dd1c574a7c7e62a2a7b2f53b2498a669e93d29d3ba39654e5474cc5ecf65e91a9431e8693842c843da4e5b94631c97cf54a7108549d4e815c890b1ce734c66a7ea3911738956bd0cb2c9d1250c4eb5c47cfe0d7b09c4814453ab714a93a9d325949dd54a2871aab02811433fa6635ca538851a9ca1a669d24d036114613b65177554f4e292cc5532914b5095f9ca7ea191114b714c6761235f342a1152b6dc65e054d853153cbe7a142bb17d97a9e8e57ca918ed350e6629c449331125e39c97af6a754cc4638c95d899102a953d86534d)
(k 8 14 0xa114e3353349147550aaadd4351c7c8faec286722bf21aa8bf2ee9347132afa873323eae898c7d47262a1ccc50cf6caa51462fca3c7cfe4fca5a67395549eae250ced2351d7647d231972f51d2627228e3e99a7b3b27e8fa669ecbd4753b24509613a91227aa32ad4e1312862a998b52a67aa72249ea7ebb9da4630cbba3af4688b7518b749d4348c8fc4488d1d7614697c7cafccd264bd5b4cc5fa5f3d2674753d349eaaa22a8fa54518a3bdb24276ce8fae4b0aaa8fa656e1569312655a7459c9351b2499ae45196149a645a54d9fa3e28cfe2ad1e89a1889112ab9396123ca693951c7c5f94e4d94d68cc46168a59eca52e9b430775f877519394cece90d56be13238d844d8d246b442feaa5549d24ec228f02810c95d885538afd9d3f49cc55329)))
(br 113
(k 8 14 0x1333950c51d34518b328c9da7d2a52d4a484950a5c38d2cf16e51b24468691fc955b9662148d1d55edb508d336cc94889f15aa1b0d1219aaf27c4b946b74cc4416ea916e996d8a3146c71674687f28d325494b4f5454aadc458a9a9a7628d834f6869f64892a24a0a4e9967ca488848b2e4e286996191112ac33253e294c317649e2292b257e2bc4cc9d5f24e9b1422cc66d049ba8533392be2bcb593b2d25067a3aae9b8fe21d364694d5064ead6784aabc50aec272a157b3c2557659d212555f3717e9599633d5e5dcfc5f8a1a68db2662228252c9d98a6ea16789564c9d6f23)
(br 145
(k 8 13 0x33c5f9669d13236e4e731328aa522653611329658aa99ecb1969b9382764e54b2e667f2321126793acb2ce4e49c92a6ca9132b7a5a2c9485ca7494972935994361abc5b6b65341729d5b89da19534b2873f8f8888992f6ae5067f3727226e7eaba97538a85968290a63192a66633c226ae55e7f4313a1ed26b7102a994a8ca1943a9895252a39ba8a15a94cc5521274ec4521448a3147372754250d252b572bb)
(k 8 11 0x4bd3f28263a7f5b16e549295d8b745d2c2dd462dd8628b391534d5dcec47a962dca0ced762dca3146bb2233f11e4b9774b61d0c97a2254543a088fa689cc648cd7ca0a235150d8615f50912c72753b193415d91150ca959ccc252282b7a9c7cfe449292653a11e31cea264ad4eccd66244559fc52a7a2cc97a58a9e2d5b4de76cf0ab26666245115293327a99a6682444a90fe8895540a66529d222a68812b652896588523e54adccb09d1ed424489d9299656ccc2f5963256e56ced7727)))))))))))))),
    (br 72
(br 76
(br 164
(k 7 13 0x4cd1522b510da164791b51a4ec779ce8d26ccab121e97895c54e377a3e9d23ea51ce7192b6b9511ce51c7d8641c559ae7f4649b56b348389fc7d862c566d31d6a388ca76662b49d8f8651de9d8ab1c8da8e41c9d99877b0d4f8f883936658ab243adc62b4c223e2a35d62bd)
(br 140
(k 6 11 0x31c579271f057ccd03a8b8c818e76695a6490353c73129331b425266ad326ca23e64d4535308c1324eaa715638ce76388f2bc9f2062bc8f73d4473d0535282e32771f61857d45929d)
(br 56
(k 6 9 0xe38fd447518e66a7463c544791f2a34d23f3531cd35982ecd4639278fd457ad90939aa9a1c68fdf483ed449996a2c9)
(k 8 15 0x1279991f9d8d747d133be5e1b32722b2f24f1fc2aaa4cc276c331db32786d44b6a1a49f32336b34111fa88723a84d9a6655888d1d5b34d22ace91faacd4999338f8a747d2f22733c28d94ce1a2a315aa93343458a1b9956682275510eac1334c9166d3a68b4db5559a88fd34a3cd49ba6620f33c29474ce1a41c3ed558523e63c35b35119a58a1a5b5556cd044df0a86871b0c86b1cbda0a9a8ad67824118e6489db0cc931cbd18e83cbc6198e839999bd0440e6e30e565b6374d2de40cf39b8d789cd5b22972b46c40e832f719131132272fa89c6c304a1a8f235cea36ad2cd2f56218666cbd3518663b6431e4f598ad844dd4e498a3c9d33588c314f33c28c3868a8c9cd74368224e631867f1868da6a6a1858fd4430e2b5553499cd4aa9074cc86c7ea2a6f66d2544e314e234d359a7450d27aac56b259))))
(br 172
(br 108
(k 5 8 0x305415545b6a24ac9d0a69ba905eaeb2b4de82a6d8421b27a8a9a89)
(br 138
(k 7 11 0xef38c93d442cd0463942668fa2872aa8db44ad136118e3eb6253dde28327838a7caca9c9ca9c8e87550b6cad3638d0746883b8e861865ecaca7c8ddf4918e2acc6d4c77b1c50abee3274b2142bd17b9508f5e9f4f223ca112761ab42cc9b61a74d331)
(k 8 14 0x34c8d294f339c79464891862bcea3bd274653a18737448291d461a2493a829dad917103a0a7489a389fc8d4107d9389d56c642de9d9394387cc6ca31d2148c32ac353e6e8924e4fe6f19a8b3c2872b0dbb28c352d3b31879172f44297b2b4de061865ea25512a3951127d50642e31864591957dc61e54e49867c64c1294a12321a44995e44d67195298250ed4ea50cb326ecf24ce31a78c87b2ad9e7192659a884d2846195156b8c938f22d9511e461c666e16566a719a59a4eca0e3da94b56b0c7195abf26ec111e49919485c6bd449436c52131671967b788920f9db494fb88c34af1a1a4cd2a27d11ee0d76fa1867d2cca7a3eea2fcb323c939867d506cb190839c6bed763243da74923269a4e3351934cd2c9ecaa6cc53b33)))
(br 164
(br 152
(k 7 12 0x99db4c4e94ca8f233cd2668ab1e57a26d9230ccd08f4db24ca08db6b3493150c24d96f28669ccf4a1a6d21c68d1e59a50a1a0eacd24d94a19333bccf2576f559034cea6695552668a89365277759b861c3c696cb0311a69ccdc638e1ab10c6699362c4c37784db0c639a7333d85f9a55a1c67f34c9b3bd1e9d)
(br 157
(k 6 10 0x30a9c8911253d4456a747786bc7d23a8ac452c9da089746d8646d4ee3162ae88fac49f53d1c6b8c318e559a8b1194492751a36ce34dc54718d326e1a1e7511c69d8c8f338e0f33)
(k 8 14 0x256cf077a1f751de8b5066f15286e31e73312b7788d719377988f1669d73c7ca192395903a092f2475158941256a7a3861cad41187358a88ccfc6497b0713aa1a0f2f18ee799bac3bd195f907639075e8b109d34a32c70db99a3e8ab2481a32cf1c647af55e1e6166a28d2a295a6c81a3e67c644bd6686aceef2328fcd5874f21a2fe321c733456ee434791926125e8f84fcce0eb121a4aede26e9646f336520e8f9038c9372cd44518b23c8d2b08bf30c9315b692b41c47e5643d1f9ba7ec320e2b58e2adcf3310739e6695d749bd06c61d62cd449ba5641c923ca6c7390a83a3483a3f35206838eba8c669ecd186a8921435262a686b0d122ac8f2cb1b678a8aeea7c7d4753837d048fb0c33d4647a9d6223ccd0fe539626687d5e964479e443d865e8f36117a669262ad7)))
(br 68
(br 140
(k 7 11 0xab5f5b52ba6194fd12ce49d1e8fdb48f8a7654ba2aceac127428ab4718e3ca91f1f6daaeaf449e661846792561436da2fcc921ac32f6ba4dc718ab4ecceeaa52ea576c2325b5b886bed6d214461a953b35)
(k 8 14 0x50c61cd4aac849d99e49e8e6e69a19f479ad8499943654ca4bf6a30ca5b097d654a5aa90744d1f24f7d227b513758a5f615577223e652cfb520e8fe54a7937b6b6a4eec48f9f7535112b7196b8a93b41c6b986b6d0eaa1f460c1c83adb432564ad75adb3c5563646d55a99554ec7e6a484d72ba90a7630e5e71d0c61c4d07286226ab38e9e25e679c74344c47c7ebb851615593a71d56a38915a5e94f4572a2f4fa30cd326c2a8e2b693715aa83be9e53cbd1f083b8d53b6a1b33a89172a72b41d1311f8d91347933455576d25667a3f559a8730c665254ad3046790d5fa94ce933546dbb12c35da6da429caf1e6ab1923ab048fa7418d3747d86a524e8fa6ebda88c32faceaaac113ebd113b0a94939565797e9d9a92719f612769ad9))
(br 140
(br 168
(k 8 14 0x39caf618fad91d68fa8ea70c36ca3e9d282636863ce8ecf08f5399e35ca738e6e91c0c67a0675d2c34c819cec36c92339e3e44d4f67cfc39d564f9868f8e7539263acc747c89b8c63a4c93b3ca7648a7dd454e4e81d94518ab3a8c730d1a64f453a275535f467db55a28ee324ccf5e853cb36723c81acca5c7c53c3431ca733e4f851ce61971a78e731dd689d745f8eb4796775528e738c7395a9d33c498ea23c568b50d52861468a4619b6738a3678e45187b6795629c9d5291a5923e4994e1ed9e4eb259b33)
(k 8 13 0x16919b7511e51d5a610e3ba8d8b24c114e5c667b5b69d422f2767a3e29e6612733608cf64d940d3b8cceea51d1f15767c0c30cceca9d14e569825e867ab4c230267966a5304ea1c6c331cb32b649d8db6927ae8ebbab0440eba49d8db6af5b230d8124c61a9c8dc7c61a3e3036709a3497d9eadb281cf334bdd65ec7320e9f93d7427cc72ce4e2add6584e36192f18f2758f322ce6ca8e8fc9f03651ce71a3e4c4a522e73b3667754ed0424caf2cd4a46d9260861c0cf30c3819331ce53c6ce64ba96c13245994646d031864d186291651ea56c96f07b81a36adb3d4747c89aeaa09473ad631574fb88ebb4ccd3b35))
(br 108
(k 8 14 0x26d2725e4de4e8f855c9f0a0b6aa2c61b51136af9a630e4e6150d24f1fa8d348f865ceaab35039db5559a93747c4dfb3552464de6785162ccc36a224f6d10b55a093347c9ba67851036093b0d0f68ad5493927b68d3b4937a8d3535d490469a8647d69576da24eaea2b41aa92747c93e04a52ca4de5e8fdb47593752d544fd335893b0da89272349391aa521a9da695d2bb6d24e747b22fd0747edb5126e39b3b350e30fbd9a89033ae824d71355e088d2676d07f5893b0d0523ea2b5509514d341494aceaab35d496452d0d61a9e44e5e44c83c56aa23c8a9472b23653cc2519e7379a8a363d631c6b3274b29c7431d7072db37a089d41d171659bc6c71965a38b3adcae9b6119e41c75acd3e44cc3518f3578eb0f34f9473518e1cd4f4ce6f515e90d53459cd53a71)
(br 100
(k 8 15 0xf359cef2cf0744c93c7c8f9378522a0b5b5a8d546791fa8d3423f15b6aab353029ab322caafd3535d49048b82ad3e8e27ecf24293d1e9a4ad1353c8bd6c40e9f479a94f0f3588a767c9c77cbea36114f908cf1c67d22c79a9ca18cdc2ccea25b4b0c9c7194f51a69332275145477a766aa10b0e3565a6827edb159a8719f48b1264fb52b4913c2ccc8fb0ea2710a72664db291f28c7b4e91f4cd624cc99933da9d4606da5eeea57eab151c660589b6961baaaab122a4dabe779a56d50de493fc4d945245c1176587b8c29e4f1f29e1fe8653e6a40d1730d371511fc6943b69436a6ca5eed333d89271e657ee26c6da50d8b5bed3152668fa2a4cca726d943d89b5192747a74148aa269654a96d32ac72a4fd7521e24a1b690e238d1e3d9d457a74fb31)
(k 7 11 0x11f19f6d535554d41d54a5695d4e9c4a0935267d958aca8a95d4e9641c7151c64d5690d528b7aaca3a6753136e35889a93c679cc4d5862ad9f154ecc4aa915388c325f554d54db0871a66b11d44797b1559456a6638c8f588c338e2a38eca2dec331d3b950b7ab6ca2b53bb11f66279))))))))
(br 80
(br 172
(br 153
(k 7 13 0x679495b8bb3ac5da7490b8e8653ea21d64ed9d4f56e4f070cf5d93a0eabb528a714fa55d467e3493d943f91a9c9335124293a759a27483c9d4f57cdc638bb2254a287654549ca759a2ac9d2721a53acd13b4f5795f38cafa75d72b0d219f7563467d95151365ba74921145bbaca519e33d8e9b3c8eb18e9329d825d495af7659ccc45e6eab28cf1cf792249da69650fa9d5ec5defab2d0e7233ca7db6a313)
(k 8 13 0x29b274fc758eb8bc8477a83391a21572ba08eb54c95d05658b96526e2de4e79156c119654cf244c848bce54f470539074367244c9d235dd4498913778d75b94d4fd411e73993903257772bae724e9cd068e4c443c8b3ce344ee6445e4e66c842567da7a8339ad94750444cf33f16f0f2ba274c7348eb39b289c94f44c9d23a8b3c45e0609b3ccc61ea884eaa2cd0d2af9084da829d1d68954495a63659cb8c6ba1e8b8ef918c71d6a1a7e9dc1e4e38d5318ea9b9c9d8c7276731713f66939579616bdac24d76561de5908a31cd22c92434b04a991e4e9c6792eab2ce66315))
(br 156
(br 152
(k 7 13 0x49c939f495a2cb79c69f8e331e8f171d693a9c8b94f45ce75ba4f3315f2c4939991767927539173bdc666d1722eb7e75ad4e917246b722eefb88bb26671de46799ab115f998c78b94e9dbad345d62a2ad9e1df1722b4f29dc7551de18ecf162e38b8eb38c71a6c518eb6399e2d1c679a74a1ed6661e6959c62d2754f65)
(br 82
(k 7 12 0xbb0cd44d9e53cdc33ce3838bb9b8bb8989b10d5d93353c9c99a6e38e56b70b23c93335d09846786132479a9c9998ecf938e344d379795d2653391d441273365857c9d136792b15e4da6ae3639d4678e324a1a890e766881c9d13679aeb1)
(k 8 14 0x77c54e324e41d823ad8f331338988ba67275792753d412364aa2daecf1d689a4e56c5bccd9220f271565194f99c4d9e19e611d7150f6895e8cf176ab22a67cddae2dc5bced272668b97b4ce4ecf10775a4ebd20e8d9039bb5f527d0bb8994319f279b9134dc9a2c75f11bb18e3bba2743256ada8e31c26cdd9e53c9eca1c69da573526f5f08be16f241efab2d0e2a1ae710fe790ff5f0e2237891c4da524aa6157d56d0cada8e39e67271c6bca93350eb838e74ce2657cd79ba35621f4711e48ba6e45e9e9dd7c8da264cd3bae917bed0c739431cf13bca933520eada8e36c3eb9e67274e84eccca193389a6f272674914f31e4e91933a184cc9e6f85436a2cd)))
(br 68
(k 8 14 0x4693675d24344bcd5457cd4da2ec9aa2eaf4e9b5435822bd3515e9d2b42ee925691b6d309a42fa752053e3451a588752159236ceb35e92c489f2c4812172a19eaf30461349546da26205ae28c75b24cb559c926a610ef648c96587b49d9f510db5d89d2ad9721579130927b0c63f9368b0ae975e9f449e2e3266632c3dc9d4e35c7f3bca88bd308bb33c5de2549249343d9567d17655955160eb2ac847791a2a9846b9255e33d0aa5)
(br 76
(k 8 16 0x44d4d4d48a8bd75d24c90c730893a88af5e471d2493964791a915504938409631fbc8e347d93510b22ace74fcc2248f218535318d74dd24da47ca7429914d483d4453917a08b19a8c2c7d27456a3790b1248b12aca730933a8d251acd2829a858d340c31fc6866c7eea8ad048f8ea8acd6f232c73b1c454fe2c66a46b36926907b525411a92a2dd0a31d2652535538f38f887b8c83ccc31e66a49931fa88c724c57b8c59c7ceaa51ae9a8e3248bd3c8719464bb2cbd32453b36a27d)
(br 164
(br 60
(k 6 9 0x21e458cf99cc4638c75ebac3bd4e45b5c4f93711e56963433f867ac5361ec5d9a4b19ab3471a3646f4246d331afa13a8cf35d62a5)
(k 8 15 0x25e529339d88b75845a6c99d0c3dcd59a610da528eb3362a4ec84779d64dca59d92347d9b510eb659153ade6568e345446a74679aeb120e3351e334d73daac31e3640d62b2afa2353abb20626ceb99857ccf4a2ae2aad309332da7f29eef26c3345abede4b6b33150db75a7666a76426908d669ae5b498adad70fe2c51acd1d69988b16a1aa5308bb1333f91acd35c6ba964214ed719b999631c663a1a6a50d1acd1d686a96a25918e43d966784eb2cc718ebd7596d1f43794a9b11f1373457657c1ec633ce7b6d0c95933b692ba7cd45b6661636d53cde47cfa8d6691f5451511b486f28aaa2e31c65eac46da76760c341236679f44557646d9e8b6b93520633e676d14a434da4690f16333bc90fb290f3bd3b751036896550c73db667a515643d366bc566249))
(br 60
(k 7 14 0x1332b42de6681a1ee3063a6e678d1c638cad26e67a5143636c2b6c544d825688add7d3bb0dd4a193654e4e5eeea38d538ad9438ccfb6d5493937aac84b78fa3447d898b15b467a4f314d8c727c5d9a48113367ac59a18e611d54b35296b7aae99933c6999276ea65cad19ed113775b68391548509b2ce6653a759a1634733d1f19e63ccd4b4d)
(k 8 15 0x5b48ab1a4cc3ecfeca636aa47d0f23f3f45457e2b6d20755d88691d5833104584d3d89d479a4710ae45c9a057d8cc53a8524842962551c4939d6d2b62ba83dde54a42db4bc8aa23c3d8eb47c9d3a1ed0acd3083a94f3319b1f60d342bd3a3e979454da13a83a6e8fc9c27e6713cc87b18f3b0e23cd9a89a76471c64cd15bcd3c58a2a733086d1d5833529e2eccdada8e53eaa53cb12c29d9a83aac499a769b2108529d3e5886d26e539d454e4e2c62655b6827ef21c70b33242b691f20737c2af34f66865a76a70f64aa2c63913b68ab4df0b33528cd23e539c73710f719cc53f5229d9a9d12783a6e89aacfb51)))))))
(br 76
(br 82
(br 148
(k 8 13 0x3bc71a2638e768707798d5e5995b2319638c65bcd47438d718e6f1c6879191f3bd263bd5634c71cec5995b231d67795987a4c31ddeab2bd4c5795a798cb16655b1ea6691de91877ced232b90f21eeba38d722677ceebe3ac7195f3b23e57c8c77bceee35c89bbc5866aaac3ea67b1379fa722264e44c2770fa492b9fbbc93c7eba0eb93bbcd7868938efae9379c8747791231d3a711d687d46aa35c93bbc9b90f4fdde6b95c3adde6bdde6a43d271376c9c623cef4e92753ddc879de71d647785b2754f3b1c6938efbb8a79dcd56ec31395849cd44b7d270a43c615a73929351aa8b335c59a32eb18644d5e46d6ee327e93bbebb2f)
(br 143
(k 6 10 0x1c6b1b3452dc673d3c2ddc679cec71c4c719e6739af1b1865a66a186892769226ac335ea30f0d9546a6a088db5cf3619cf3f1574494e2253a1e7518c8e750535113516c99327)
(br 153
(k 8 16 0x26c45d8e8f2268785e96cb397abc2cd5197adc31e4e31da64d9375bb643351e41d8e86a4c3f937619ce2f261364890283aadc87a6cd3c58af08e7b1c72f39ca64bd074dd992050daba9c638c73c8b72a7191c6719c92718f37a88e7a0903a488bda4639e4d291234ef241d132079d144618c92f2dcc738ce48cd0441ce7bcd44639a64bd6ea8d26ba21b41c68c31cf2720eb716644b4d5126e3cad22de7271a68b323c93a9c83adc89b1e6a9d)
(k 8 12 0x10715e2f56f2f15e8bc0c44d23838972de2e48e6e30c8c9122ccea4eabc75a76b797ce41858e4bd6f1b25630e6e30e5f0f12b1d657a98c7a08639d4591de613d8b37394f9793721e9ccac63c6c9dcbdc6a728e35c71e2e825bcb7a767218e87d549d9acb335e6a21f6f22e97b8e864bc4ec9c9b127578c36bcd4818d739cc793d462649ca9c8c32ea29ccbe0e18639cff431e635cff351ce40cc62b6c32acff271ae2572773adc6b8c75455b93a5691a6e6ed9))))
(br 62
(br 94
(k 7 15 0x186e30a7718c47120449eda4697926ee89c672d9146a78ef95955a18e68d9024dd3623d864e495d544e5c7372a69b9cc8f578479fe4f1511f4790229c819aed99b8ef2272f43c9dc7dc7511b226d0a4544da3d37139978311440a33b8d5e10a7f0ff3723d3e89089aa8eb38e7247ed2666923bca8904a89c481d492b1df8510f95d747783157cd70243c49d5e4bbbeb329)
(br 85
(k 7 11 0x4fc65234bd171373f9c638c6240c5473a4c23d2f2d9039ba9c2be6630c77d2457cd62a44cef94b4473883b9d2f5b9072dcb3698b70727f20e93abc99c4d961cf372932b38c539cf330637392729c4177ca5869d1de9393312e57a9986164959789d1fd3e13b3338c3addf29209a2c9)
(br 91
(k 8 16 0x12b4dc869378a9fc9ba1a34cae20e5b4dce647a9c39d198d91f4be529315e1868dc5477ca52647ce31c7151e671ca4fe24c9b2bcead1236bcac2b4ab225ce320e8f1ae8fc6c8da4e6bcde823ad1b43410ba9208e4bca1a8da3483a1a719c8e735c56461ea482b08af688e43ad57619ae7109e8d949071c72f26f231c71fa8b649592b9792b659151b71f20ea8af647d194dd511d641204ee4de8f3308f8e51973a5f296692b2569db4c8b92b8791f48d1703937acb2d5e47d373bc8fdcc9a8e733a6f2b25ee30e7a7a327183c43c674de5671dec7190f94d858654473a5603ae6acb2c15d3383a568fb4c53a3e8c91595b0e4e9d1d63bca8b3527b28ef23e878ec87dcc8f8af77cfd860caeb4f8e33be5ec9)
(k 8 18 0x7f4aca0c7c1fe4f371c64ae2aa892794b3436b24879a64351f4ae4e4a40f7792747c7581eef9a87390d618ca747391b1df29688e76c8a701e4ae528fbbd3aa310f525518f8e323e2a43e5244dce4ac8fb8de638d5145529286072ef49d35464959c65223c35cae661a6894652b8f92b47d2f71a7434e7238e82948d3a8b64718e34a6563db458612b29e1ee33ac1fd274eb6c949158f8aca760e41e1ef3658d91b641dd733186275b677c7c8790f799d64ec95bcc9326ceb77ca592af0e61c6afa1939544e239d363cd96698e31ce630d675a26ef0e727a823da567115e25ce2cb34d3a454f322a49b9da236471a5c4ba1592b3))))
(br 52
(br 85
(k 7 13 0x26ad130475b3469859a7327738e731d2631c73b2cb34eccc9395934f4a35c7398f2734d1a39d2b24f37a68d71366bcde8235cc0cad379ab648d91a2750d4de4e8c9363cc8c936e74bd5e2758e3653f46dae2cc2f35960a249307f2b58663a75df291ce31c35a74eb26ca7abdde256ef36e6e11e7595e4dcd48d83c540b6af97847b34cb838cd3bc8f25e2ee3)
(br 86
(k 7 11 0x26c571ac50c63cd48d619fc47a4c4d8ae358c33f81c586af25c9aa32cd49ca420c8f619e62db1539cf33f8c3499848f8af3191f9389738894b2dce334b3798ef332a0c9c526e69fcd48a87f99857bbe537b12643272718d399a3f1361a748f9ce4a51f34c8ab5225339466b29d61a24454e723d86698e335d9ab1)
(k 8 14 0x38c8f93a499c68f0b62751e0da8abbd0323a1a3be3e89071449436ca5449e528aa3e47c8fa3d9a1dc8f0d665a253adb061a2487a3c9526e528a88ca268f99b9c9491e47d3a49d1f23e9d61929435821c68f66bcc195ce7984db9cf32b8e7359131b64dc54ea365c643cef136e73ccdb498eb44c8cb0249eb21c4ef252a0c9c20cd72a14c8646626c34eacc7196644c6b8ef36acda61c68f13a5793534d2e6512e22cd74d9694e5126d0e2956189b0d4591ae891ae7515e9aa86239de35d3665608d71b59ab1)))
(br 172
(br 102
(k 6 11 0x1390f2b29373a89fa4f0341ea249879107a8a72592a2ad4eccc87847964ad4e861c9d0f53ca448e0e50d29878c32b62ee328616e3cd252b49e0f15)
(br 12
(k 8 16 0x16f272260b7b7ab7395365631d072cb372ca1075256f2230ccb44ce48393f39d1341f0ab68c331ccb86d442570343ceb619cf4d938c726e86d444f9874d91b6430d0f9590f1873991b8ca789b2cc71d0d86286ef9186cd564f152262bd13bc937127131866bb3861aac6c9873738e8649c93c4d673309f43c7989d50e56ef61869a6f0f39c35a56ef578e74344ebbdd60d94dbcce70894e94353bbc619df0d9388931c5791a4db9c2267293bbe264ad0f29c77a269317a60a25af29)
(k 8 15 0xab166128ea49ea3330ef9393310f27798ef87ca43a8ef94aa2e303d61969253515e8471271cd5e5594f2960a24c2b024aeba39c93a143f974750e8011d4b09e48508a251c927d2899a0f8543439d07c292786ea46ba1a89a886526f85435550a7939a62dd0a2dcea5d493e14cba92ba21c3ad2e4457a267238cab12a4acd32eb0c959564ce6ee7a68559672b10339e4f37a0b648790f0ca44c9db2232e70fe75bbd0f9488cd9c55a27432068789f2be4eb399893ca53321eb72cda61fc5685f59bad130ab3286b3a912af6585696453d54899d6b316e30d670d63a744aece2dc7793ac330aafa1873a732b3bd664a49d13a39186779c683a346cdb6ab15)))
(br 102
(br 83
(k 7 12 0x10d4d51f1a70726b152ae47d336d9c71b1a70f2a2b6b5c83a564652b9c9172df074fe6635d0f94bac45c9aa33672c90341d1e2078f506864ddae4a5415461a36e3f4f1474bcd78d8d781943505398ba1e16f0d50e0e45d0f41e3f3b1ae544a1aba1fea29cc352b758db18f352674d4e60e34e1e1b654e3264ccc86d1e0727)
(br 88
(k 7 12 0xab0c473d447396f3925247d16114e6611ae7116e948d738c6a7911e1ac7721c831d68f2c83d24f5111f694e4e230c61874f29d0d74d8e74784511f6936b393881d34cb735cf2151739ae5ba0c8f2ca348390d5b9ae15ef3156eb35ce34788f38855b4ce335cee49ceb34ce321a94b5d367511f1ccd62f8b239c9b9ac7196e46dcf4315e83c348da52d74d9290d686a6c55ab455b5cee54457ce4e26d)
(k 8 14 0x45d6353d3f49d0f1a234d1eaf106a3266879995464ead18643ca0a7287b0c9cbcd5e2bd2f45d56e31365186d23c4da355e25c45c5d5620ea7a4eaf20eab0cb1ce9b1b67157875a3d6e20f37559b4718b24782daacb730e865463ead1068d3f893a3cc74ac4cdb7372371f28c838d641d1e25cb2ab1363598d4fd1eaf3ac54999462267f5595e16f0d16e593b93328c3babce207f455ceab419371c4998f2309ac718e75266694d0c4bcb73f87f4592e4396473a5249d29bca321be931f568731a65920e8a9c40c4b249c8fa6eb730ab41ccad308738f4e2af47a7487838db638d13a5a3c9990f94a6d5e39c8bcad1521f29236878cb739af1f5b8d708f99b9c479072f558739af2b1cf192668b9af132e637a7e6bc7d5a93)))
(br 182
(k 8 12 0x6308571a1b551e46c96231d4e5f1c62adb2589cc214d36c8a72cd0d75a1c2f5c655a1a31c718c6b59a3339d88fc3c71c54599cf33a790d3455539e4eaf22a919431b2afa79514d479a0ed93251993863a1a6720f431c7179da6c8d8e3a889521e6516e856c8f32a30f0764d6de28a871b8f91f214c587263282d11d76b1e48fb9e66214b995a46cd5511c6298fe4ad262ac32664cd6958aaa266b4ac69a1436cc9c839ce63ccea313)
(k 8 13 0x83d3d3b44c94b1ac311975a2630b29619643664e9d919505d644d2938d861ce83a32eb25683c9c32d5f3b44f166b2522bce731c94c3e5649e3213e63a1ec30ce63a6c71abe6e03b94a74b189acc39d6e55a26838c36766e0aba398f94cad1924f375381a73f4e6532b2531341d3758b5c539b68994129b9d3368bc649393ba8e158643cad12eb16b9355349ae441fe53854655f1f0c207551429514a8834e89d4544ecd6d23831526e4a93ad938e720f22ca759355)))))))
(br 88
(br 152
(br 156
(k 7 12 0x3ae2e53d1ccf1a6e319e939cf330e38b92739e66538e32349de683438ef639e6661075c5ca7a38a7bace734e665bd9e45cb7718b5adf4726ecf2ae51b8f0222f4733cafccc99b8c1e7334e94a4dd1a0d1c639e664ccfe61bad343bef230895c5ca74cea61dec345d3329caba7e6e274c389d99986de26c4d96f331dea1b0ca771d9471875c54cf13675b8cc355)
(br 164
(k 8 14 0x52d4d5b49fe945591e4ec544693a52dd48a9635545329133a6933b684ec3c8fccd3fd289dba88f8a9a487a6a51c73cceda43d035346bd6f8798334e661de1ce0cd39fd9467a3e81a976dd284589b4799c77dbceb2fc5fa94194c35196e47a74718bb33933b788f5fa36ea2ac45a54b2aeaaaa74b689b23cc2e4a362a4920655e9a4ceda6556d29e9baa6626df655562a22a99db481d974a3bc26e1e81a66e326a4ccceb7cdd0dba9e48f8cd5bcb2a5d4b21e67c0c87ccdc629699b8d3a1c703559034cea769)
(br 100
(k 7 12 0x307655349388f87a969f88f99dd4b2933a6aab8d454368e330ce221e8b22ac3348339d433811de4a5814552ac10c39f8c329f65878e3818eb8a95f50cb799da433d163bd868b8cf99933538cf19f331dec329c8a3aca722e99a7461994a5ca825d3675195a279)
(k 8 14 0x455330bb3bd1e34d3b6f0cf818cf296c387a66e30af81a968aa67530e64f89dca89da3ea79a83aaf6cac546971653ebf350f38a8e74571a49b08b5c9c519638785bea6eb93d3c79a2a87cdc56cbb3ac8fa1e75a0c959d6af618f36894f3f0e7695793098239ed333b28c35bc5bd2ca586193e3430c52688921d7890d3913098315aaca4369d645ce333eaea59470cf52eeb351874d2f6abd961e45ca711e6888f27eb6bb28622edecf47e4e30d8d5d45b96f679cf6d1c6a99274dce3bad966645d7b22a7327d4f1d63993ea78a1c0d134cede8f0cd52d4353e1e29d6d20d7519f658191728f6d28ea7d9666e30b7c5d3559606a5a7e39e675321e43ccac558633e669db4861e553512b49c93a9f1561839865cac553553d842f72721f3f6191699879c9d3353d9443d86a796f3ad2753d565279))))
(br 82
(br 68
(k 7 11 0x21c75a9c539e4899fc3d8ad9ee2e14cad99aec6984e6525509e7198649389e6344f647abc89867c4d3b9983d8ae5918c7761a8c30ccfa8a7223cd39088f58467c349399f291287791f29204aa06f47b0c47b3cd3248c333cf28b)
(br 60
(k 7 12 0x1e8aab714e839eca316e9a87b4ce5229136538f63391b4a56e351c69ca521bc9bd346bd5539308d2ad1334194f538f33b9071c7354a53956886d34a3d543d95b3521b39ec9370e7350d78fa26aaca782590d993a6e5e4a78d4ad9086720c71a9c33946b32b66a22c5395a572f35f06a8394d844589b3ae663ad4e33cef0eea7c7c53cdc67b8d874919e12683618838b89b147354844f8c244ebb394a66671)
(br 156
(k 8 14 0x32435c928d26e23c6a2dd2a41ca7189d44e86a4a95a61113478f615f13435370f7071a88f2692a569a4568674e8579a5a52361a4dca69a4c28d341d4904838aa23ca73a98735d1a2dd2a0de951d49d308e34354341d37a0879c4c71d0c75aae29e6651c36ba5919a308cd8b87b2bc7f28cde5ed136182da5c37a8c9998634e2ea0a74b20ff3345caba6ec313b4110d61a2f5d34979185927117e3091a1166129e95d74b2649334d4d349)
(br 148
(k 8 12 0x30c93a67510e653ca79fa664dd2f43c3ae869bc9c3ae5653cfec227e951c48fa9c2794f4f4cea253c47edf2112b6194f3f4cc77d4693852464cc4594eabbbe9e3bc9de150d5e63e4ee2629f3f4cc9fe150d1d677d86562548d1a435caa43f12469848fabe7792453e3e77d46935d0eb879432be4e2fc8787f2beaec3a793b49da230d1b3ac619a7274588b0b28d2054f551ae30dde718c350c87cadd64ce2735)
(k 8 13 0x8324ef315e7b28c35e36a99c71f1d64793a71aa70705dc1ec22cea68d94f4edc74311626c8f9ac4c6b8c3545e635c9f47947371a6274ce2bcf644d1e2df3329e71cac8fcec77a568fd044e8e625ce2568bf47cd4a9c86d26913b3bc3d94f4319f273a89319c7b22693a3cd246c459ec672268f4a8c3186579848fda4e2586421ec479843ad1e38d467514646c73b4897309c66a2269b9d477a54719c6a2c911e9d8d36888f3791622d2a22c47a7445a54c20c66b9343191e4a9851a29c9711e8b08f30a742fe7623d4f669ae8d116952c8669d69d9d49564833bcc3993a7b0e3619d66ba3c61ab4d349)))))
(br 52
(br 182
(k 7 12 0x1374a95a195a1de56990d544ed333c861c9c2a9ae756c845a66909d445a6690a54656491f0cda193669cced34d11e12e8f12e7132838a5c71a3c89a669f2669b3a844b047b36913344c34cccc9e461a255b3508f26d2a4dd3b35cea19ae320eab54d0319b3346ed34111ea789b9d883a3cad12e839e59a23daf49)
(br 102
(k 7 11 0x20c4bab44b9c445d2e4f9263448b3fd7c4f89720e91a74814788120da6252ad35ceb44d4f3f94d32447ce4e34323e23d923ad5d948c3107479668b9cc9c8994135e3e9b94f1cf33838832cc899c644d3a40a3cb4ab4b495e71c886bab483a3e9335)
(br 192
(k 8 12 0x45b0c95a52eb35c959929ca52af31646e2633e1a1b58b2be6e35d4f83895ce44ad172977a6c616822769a1549daa8d13c8bcd348ad559253d5d948c32cab7b3d2917e45d6ca7d1e73271ae67913689274e53b4593f485554e62e35d8911e5519f395a6835f27e26c8baeaaa4ed69a6a821668b13ac39cb4c6c89d32539ba929ae94d59d072831f2a73711f30cca30f06a0d3ef22d32b47d4fc8889a3c6d2b6ab35)
(k 8 14 0xd72f24cd75a7ab7390bab272247ef24cc99b3d5b9cd3479a563da2b55257410eb1ec8f4e8948f647abda25a4619c7398b893a2e9d25cbb3792744caf0f68abad16ef266aaa823adde35d133fd7c99933a5ab638d15aa8e79487b2b692a091724675c54a5ca5de4ccd74eebe30c8b4cd41186a0a66bf3ad1793a6c1a275274f630de61943ba74e244d5ad30459d49d3d8971d46ca74e220e19626750bb89a751e26e699395fa7497186899179daed5b3529e87a7e99889de453cab9dbea2a224a7ab4938eb998efa7a74d2927cca56ca52c8babf432675b2279113b4def2c8dd66a2d3910ef34c688f24e92b89ce96924e95c2ca6ba52c95a6e2751668e34c592b5d08f14b619a2adb4cd49a857a7493a56f225f4f35ed321aa8e3254a792b38f0b69a0887d0c9321a43666a0916eb53c4a93657a0e3bde656cec61b5e9395))))
(br 42
(br 192
(k 7 13 0x4ec53d2bb095324f4fb6cd4a3a4238e6b551361651a30d2b4d1ae35e3e83903615551036d9bd0461a3f511210d74d544ea4dd3b1872744d2ac909ade4453888f11e8d24e6ba26952c87164ce45795124d2a38c47b0e9e27693a26aea551647d3753ca46ba9e3363e898499dc3da9c61a3cae253614d44dce4719366bd54da334d7af89b35e0e79)
(br 202
(k 8 14 0x1a922779585212566bd05551c6379175108f6891647c595391399ca4b08e3a088f38ea249d9247c4592459a493f30abcdf47789790d84a1d2493a6644d49bed4425ceb49e4249ea3551a2648b35d94a5438d619aaaa0de8f0dee3a884bb443b93e23db223c926508f364495792e1ed16959484d92b2955494d45927113ece8e35a6f214e7327d4f23ec25b4958e3a7d86425a489de42b94f36d8652484238e3a793e6daa8d71dc6b8eb3993ea726e8fa49e4409261de9ba36c34cc239d6a722d4630c4088ef341cce4a4499e44bc844bd44e20a7514a58238d150a66894e47d87691c634ec321186bc8d7ceb2245495a9ec23445395caf4cebb290ef61d2428c5198d8649d0747d4f513284b983290e24b8571ed172124e38a665387b45d452a89)
(br 102
(k 7 11 0x29c22d36c91173d8ee0a44d479243b92914e71ce51e5906f1951e23cb257459266499485390453966728d0b28111e7112b5b98233cd13d86f24ce23b873a2f3741d1325c759169f24d1e2dc83a3c759ed4e79)
(k 8 15 0x1374ec83a874f1a24def21367353d1a2268f29e9b3a96938cd4b4a6a5e64355107bc89b6891bb492b26e8d26e75c6d04666864de4e20e29186594689ba6ceb4d23ebd8c322ce64f93340e9f5124eaa961908e3a889ba6cea41ce2c926622dd63be766b838d0d1f6188fcd64246c9ac86aa304c32de38e0629267b1a692fa88a9a368191f306ba54f6233d2790cd489d34999075391751bc87122a909074dce3a8df4a8d8451982656490710747ed247f6260cd555c4a24619ae47849c4ceb1c647b0c30e861ccd630d1e9b9a838e437962444e3769aa9612d2751868da69e4a1a3e12483a5483a2479758eb26ec326e7647e9e30daf49))))
(br 102
(br 156
(k 7 11 0x38c590b739e6611ee761a2e9d10745ca72c90706a23cb3795266a2f259a89d435d4936854e0e9bde479d2441248a713347c4c6bcdcb28d0d78b8cf6187f3784ec5c4eb0c3f91e519bc920b7999868bde44508b4bd74b233c75a2d17649c449d0719e6bc4c99d0c9387246cdef245cd72366f1c6cea1a4522e6bd74e241d3b20f4f35e9279)
(k 8 14 0x41c75ac2268b28f07f1dc39a6aa2650bb38e6a11e308df3319e8b45ca7a6881b3ceba89d46786f24c8d92e75a68cfa89c493a764dd5d998b7cced227c16f33bcac29d1d5921c76926e54c71cdef63ad33398e34dd3e33ce3a7de440ed264d866a793826c589ce92723f3f29ea9ccf2246d33bc8d29d430a3479913235864569e491d6c910f4dd13618eb5391679b092b44cb2c7ed26a561a882c9a39d0cf89a3f7925761aeca41fcb21bc28e669b1361ccc235cde8f13653d7d5753524ca422ca723cc218b24478a35388f45964ea26c8fe2439324209d44788f248726111e594e8614d439e6639d864dcde4911e23f0a0ec8fb78ce23e865946861dbc739163cd874324cd7256eb26e839af3b22a8d89b2b6676d11e3cceb5b92b3f91a9ad3cf349))
(br 182
(k 8 16 0x49d374ecadd3c6888b90d54368b215e311b4b09844926e59468eb35d0249cd73ad040e8eb2c92735ce224e591c52a49cd73ad344a93b3890747d4e4584da9f79137a91c6675118644d815d461b6499da69a35cd95a6aa792b649c7124e759d465a6915aa8b7266751c6a2c90d34692a28ca76b8957586b9d44a9ae8d249921cec33ac81b5cf349061a6927a0927a889b2f4951950212e6529aa8a54e23ac93cec27c9b99d4449d2e4f9274dcd44d95f413a849cea32d349bcd5922669da2638d87352268fa6751226255874d325122dc8fd3c81cec83bae9241)
(k 7 13 0x1c445e4e4367626e9e185274a93b4d21a9ba9e5393f91a3f515049b93a38d13b0aab350ea4e99d4344d8d74a984453895514e751869d2548690d3d95a8d2cce4369364a87b4e9160e24eb0c59a2e9e4ad4e14e7509b4595e3fa341c586951490d22d4f322a7574b32903da74950e8b0ca539d288b23e32d3539554e21d67520e3da766ac9)))))))
(br 96
(br 68
(k 8 14 0x29cbcb22176e33511f908a794d555d1de1766e232ab23c6bcdd4e5e52930b3799d44648d99b873b648ca9d568d89f2361a2ac6ca3e124658aa34478ab399d64d88fabce743d862eca8abcc33322ad10da4359239d02266eb35ceaa72adb4939278a9172ec4f937334567244cef5f477d9493d56525f69a11355a362b68fde66f3508b2fd56116ab11ec321c93579572ba654f95b29ca857d54187210cb5d0cb75bc915c491fb4cd46cd36da6922a898db1155d344551a5020af238c336533456fa16d21a9d0c5d8eb99a2a59119619a26b558db22a24a3481226694788f51c73ccc7394fa8b6450d0f39d865790339daea79b8f344c87d546197e49c9591dce30ddf431ce27d862bcef1046945913689ac898ef34a3c28d0f6190f4592b53b5e5359)
(br 74
(k 8 12 0x648c3325b34d1136491f364758cd443ad043a88daa8d9a695d14eb2c65a9948a7164d9a8853c66da410a7267791a990d545a6335d94a824cc592266c937366aba918629c8fbeabb195e6a25746c8c34d50447c8f9863229d9351b682cd3541232611929ca83150e78c9b264d4428c57945866a54f29c095493929469e64cd156d9294dd6e3642cd451522649e33292a9192a25454e6ccdc2eda21273aaa879a9e332920d648fa9a267694e6ca23565308af1a23254f6d2734d3a8c343c8fa676924e9fe0555948f30a4491e5594e4c931264d54a9db62b31)
(br 64
(k 8 15 0x25ca322a9f1335346926acaa8da4558a32c899aa64d595153cd644d84dcc49a23c9726cc23aeca26c8ba8c6413ee79989b45ca45193e2ad36c08e734832a6c5ba8c2fdd6ab1369fb693744d91346b2d915923699de49a11e4b937193084dccd1bb284dc66a24ce5226db228c66a7e3e1e6cd26e2a7f08b51931344654f88caed154a556752527593626c5b6334130889aac55ab49f1569b8b9291334a5564fc4c9b6891345a4c8185bd644f954a384fc64795366643e5331759031354a63295a62eb1d6818cb79c9d0e24c6c86535e33592f23c90d94a325516e1e6b73c92794cc536a7)
(br 86
(k 7 10 0x5b4208e42ed0e479265913618529499a4185594c632105594c6720e4acc54d24c4499a6528504798d98986320618e4c331566522ac739fc1851e8da529334a342b8ef478bd2525ea1c94a7d4e1a48723463a7c6baf4fe79)
(br 70
(k 8 15 0x30c3451bbc9e48b84d46cd3691569bd6441ca3419663acc3478c34dc645b95647d1c0d6831868f558bf2cc8f4f9464dccc136898db66ab33330c26a2e335110626d16998ef68ca44a4794f8515192e23c3b91f194a5771f0f215e8f2fc30a6c18541328ab1a29f0c29b14956da3ccbc979d4847b9d03b6aacd241ca0a9b91acb6423e6933461db4a7d66f2272690a441d496d1b269c89290ef948f27f11e94aee63150aa154b38c88f25c4191eab1a22ae3294a6cc21468f1dc61acc41d6e9b3c8b6aacb2a2ab326c4588f578eb559361d134d293)
(k 8 14 0x21a59a7c4fa6234a3c4fa523c8c93086130cd29b1e6348290bb398f32b9044d9e4694f8e70d28f5589b1a52ed911e20c2ecd28f5588f4f9d4348ab4b86520c774f89498436e2a5d9a5367f069639562cd7e2bc349d6ab418db2cc34abcab478298e48dc552917a434d2989843cd075b9e5369316751e72a8b22546aa1fc7926719b68d9233291ae232f39395535e77810872894d3c827e07518cdb4aa54475ce475ca4759e59a49d0335ce716e639572b1363cc1c30e864cd666b83928847cccb24cd293cc66b21fc2e8bb4ceca2acea2acc31908198f65a388cd96668ace43cecaaa843d955530ca45b8ba21cf33a9195e9e662a7))))))
(br 100
(br 68
(br 62
(k 8 14 0x4cc795249aa664d5d63c9b35d1331ec8f9a93f94da447d86579d63664f210bd1d73329d3e60ca7b28a73bd8623c7b1b4579868513e26cf6ab8f44215653b0c779d67b308a73129d28d4425275a275f4d8eb62479954bec85299392b3ad490f72907ba4c85de5c4a9a9f911b99c963b4d54a7d266a41c7f1c623d3a86d5c5dbac23c7b5595e4ed4e6111e5395ed98cef49a8f26c949ba8eb526d24d5a13664211e558f45513655a1427d0a26c7a2109333d564d8af5398457946a36d1de14b47e6acb1167b3644dda482274d924e4f87f3bd3b5128ea430ea230cbb22e6a3ae322ecab30e4e30c3d9e675c6475c9c8e0f694bac94c3c9ac85de19c67a147922d361dec31e727119429e647bacfea5)
(k 8 12 0xa31465d17e7798c579468724c2fca329d862af12571275788b55857c9d4e7b24615f431ad5649e521ac9b0caaf9ba1a9f17d4d9354f935558358c347a6f355548ad255e1de4daec3ac6220aac9386b23d1f9aabf526915e4a8ea26c1cea3370da048eaabbe85189f57cdc688872c8d6ab32890aa343b094d4861a29c369cd0d08b3daac8224e8f22a5da6c899769f2768994d93aacd36d2063cd0f3bc83a1e77abe9e2bc8b364a320f338990f41c8bb8c47e4287bbe762751722c99aceaa91c99d0c319de591c694a3dd63bccf554949e743151da8634ea52591df1f10a3bd168f1de81c364ea5))
(br 74
(br 152
(k 7 11 0x2a76953468a3e53d944cca1b3c923cad229c75cff02aaca40c70247ed22ed3329eca0c449a69d44cc9229cf22dc61cced229d03c08ef4ce7224f814e6aa4ce9a9d24e8b91643cb5a6f2761824c9cb74386926f0f22e93d549bdb53715)
(k 8 14 0x46c5bc5d0f36c8fa1ef340c4ebbc8a936a1aa26d91f4dd0f79951819df4f25e4a5de4fc6ca5f4f3792b3bc5e672a892f94d744e92f275c66cd3cfa3bd162ec4ecbd2b8b95150d2b16ea1c1e66eb26e79aa243e86546322aa9d0ab2923f517790713a5d95594bbd43758ef177531ec8aa7c718ef41d76694d9393648cca4088a238d454b3b1435d87f6d8d0a66a7798d9818b328699a2ebb1213ea75d61035da7c1fcfa45acc6caacb71761f4552ca9d0e0ab6d13e679f44f96e7119e59976691075d96e539e5364dd55272a69d4878f33aeab290a238d454b270e2c094a1541c7027d2965260529aa96d59452849349d420a769a2ac6f22c93b0c458bb3e8459547db687152ccea313))
(br 78
(br 152
(k 8 12 0x21ee324e87ca481c5487a3293c7c3cd9e71a3e594e316e4dc551f6192733c7991e4dc551f37d3c8a8efaa8c3a690f658eb5b9394551f170da27cca2ecd249d155a4b22dc821865bc9d150ca491df3928a2c26ed2b894326cb71e42ad363cd6f6920739b2969c6861abe9b1e6b749d19ba95f2dc791e6af96f39a6ccc49c65c087d9c8ef21c9b10e3bcf63cd6e411f44d58663994f240d55534668bb4394a791c652da4b2a7)
(br 52
(k 7 9 0x2bc618ef3acd62928532afc4cc8b659dca48bb9a9350f647939352147b778ab214fe27267176a4a1433d56618de7b8c9f41c689b0d4a3bd761f4619955e8f1863e8cf17f335284e5353eb5333578c311633d0a7d22a89a3d769b)
(br 82
(k 6 11 0x268be31106378441ec9e459f4458fa7518e428530333191627a1477a3cfa5109e29e5e3d89b1d67718c2791f3f3e88b1ec82610c75387d619e423c473bd8624e6320f1911eef2b9073be5e59)
(br 62
(k 8 16 0x545bd19b6108a1bc9e2dcef4f844578e35b894adcf31ee32410b7619692ab21de887668a71d63bd86b720877cd5811c1aaa6b212f2a4d44425913e27dde1c761165492929793e110571c85727e6a415b847b0d3b1e727539e45b887136ab1089319eab186a7067a6cef3d8c331926af0e375a1eb71d813c6d438b7318ef49b0c5d8eb5b94e7b4bee60633bccf5582bd251957a147794e8f177759bd978ef61ade7e610c613e633bd764654f4ec83a32232a4d748cd3d174cc666658122fa926923a8bac75c9c79a0ecd5b881c9c8c8ef3dced4e13c9f129b0b22a48f33ae322df4e645193ad3b44f823b2324ad6e3cd1f3f09f11c67adec23adbda48846d96e3d9bd5e51)
(k 7 15 0x1432a735544a7d34a6823910f65bd2447d8441eba2268f9ac643d94e93a324bcf35b9942394e30c7b5b9343d906268ea5e539106b0d344d42802439a6a737958519329241854e2147f4194441c775b8b753ac22de92790d64392e3f916538b729d1e10a471fd06590fe29ca1a0cf6116b716e4f99cb3a1a8fb2c1ad86459ef0241)))))
(br 82
(br 168
(k 6 10 0xa79bc71b0c8b266619165111659136479844cd532ba5e184f67524e61927b08c3a48c33ac619fe3226cef10a309fc922144791c7f28867c9c4b916ef18cb27d1c64a4fa4dd8643d1f33c83a4e6671)
(k 8 15 0x21214591c447cfe6907fa6943988b2289333894d34e3471a3e4e45da3ec32b91947cf61c5499791b116bb0d2cf29d1f08b8ca8649eea3af0a26e9a30e9223e6b33bc8998e324ac34dc698453a662ec3ca9ef24cf1a43d1349c71a66ada3f1751c71c8c42946146e347ca7bc8e3c6d4cae5b5614c48cce4a7a3277a4fa16365e38cb8ce45d477312d25b6638d12eb6871d4d89278bf1c777626af793487d17f3327693c7c4ecc23ca9cf6752aa4ec83c9e9a1f4510fe4d93750f0aaaed447aba23c41c88c708431bc9267223c47ef243ec27918e759ab647992f43d3f0fa4cce3690a23e8eb3cd2539c28c0ad22bd4c77a667b1de38b0c4cce29f9a88f8f6f343c63bac87a7e2ee4eefae829e4eef1de93baeab29))
(k 7 10 0xe47129249c559eef26114f908e360672d91d646d4e9992b0e381aeca47591f9d903464ef47e4e89d449388b292611c5360a73345c8b4184f84f9c536d912e54d566124e2ae27513021d6d4d3eaa3aebb293e8b4823154a66285)))))
(br 104
(br 74
(k 8 14 0xfa9b1e63cadcef097349494a4fa45537b688952d0c48e53192862bc723be5210a1e6c2c846329288f21de87d0d13591c6464ef918cf8184566e9b1c63cadc94ace3ebbcacc6425dc6879e62addf4361d3c4f93f79a06778e33bd364a4ab292b7579193648952cec3ce821e741486aa3cd07a68d9302b2e646cd76321d442902d9ac86955479937aaabb95294365e6739df599485da6cf21a461956a6a535929513270a48f39998467a66750f315b69270728a9a518ad3290c318b023bed26904dbce52a4a2a1a6d2490d24d9e6ca5a493ca6aa1334d9e69b311433a8566caaec9c5a6b252cce5219f6598847ed2aca269b13)
(br 86
(k 7 11 0x61a7630c87a6e631536ab2873590c230e2a23f99b2d2409565ac9643cd35524c20b4b4d66cb19079cc4cdb2931aa84992e698a866d9493d67320da691e6a51c646d6642294c4a324650a2154a469a44ce6a46a046194a71b4ca4a488b236621768f27cd223471d96b20fe8f25c71a7d9a8985d0fe5d94e719344694e3916f154391b2ca9aa04399c669236718e49ba623bce733e9233e32611ce34c553679)
(k 8 14 0x1c7211d439cea4c471a929aaac9b30c6471966176754f9a45b93e1c6612dce7539e4878a730b32b4861267699a8e75a6bb291592ca9216999a4c24b3cd221438ccfb49a71a0a267899cc6924913fb4893504571eeb2591966395e2bdc644ce315ecf2d23148526226932bcb38f9a4ea09399db42db7999a7f3519e6648f93167926f3493093347c8dd0ca0cdc9bd64a095b4ce6e39e8638d5f4f16f95a3e16ee743d039b8c783c9c28e6b1307d308a24d5595576a26d5d5354124ac2504c72ad033b6c89dc7d3726b3f07f53c9ca7b8c71c4c9d963958cf988cf9bc3c29d3b9094f9f8c329e4eef949354a44a50a51ced272ac125212ab2913749428e3364d33f937518ef136e71cf0f49d16c3256ac9073be9e38e261868fbbe7647d2993abd12a5)))
(br 78
(br 172
(k 7 11 0x1663969494c3461d5493a1aaaea4b2a822148b0eb4a1f5555f43ed054d08e44a1943a6de428d7e639614ec83c9d6e8118686894b0eaa30ef230c22ca4a79874db09e423937529465588f32ccf578ab214a323d7e89)
(br 82
(k 7 12 0x61874298c40e955c884461847946ba23e6b190c74d8ee464fa411070fa22c7d65cec978fb275b98e8102f9ce97c9c10ced6e2dd661ac71a3ca72f2baaaa7d20d8630ca76396499a766382989f20a9c9b19683618851ec6f1f5330fea7599e4478c647d3e458cb5589f1dd5e89)
(k 8 14 0x194759147513ecaaba3a9c41158639ceb1454e7914e811862aa9aded811cf9524f130bf93a26cf1ce75a269327d6640cf311922c8226cae99a147398e7b559351e72726a93e0469a6b9508f11f9561ccc47c5c234e23d9bd5e690821bc8f1eca2518379cea729e93a7d7e09b739a453944544758987b0df1326e4ecf1869327d66504a8941bd9415468e511d49492f3992e8114332b4f58cb19c47928b0c97aaa619373b0823c90f232eb21ca23a92b21c9b40c9d6e33c6191f1919e38c9327c9ca52cf3493724cb727c94b3ca2710f628a255e7d)))
(br 82
(br 68
(k 7 13 0x9f2271b1cc4f87b8b92f19c7b53916812de479c6555514d66e2a33738c5466fb5088899ce67c6c11cdce32ae3da3c924acd091bbacdec2c30de164f32867b28c45a3d8665aac2e93e339550e6111514f92561428a727c873d8c322c7347af46587b0f71922f2b558cb718112f51e32e6eaf)
(br 60
(k 6 9 0x574aeadab4d349ba435515594a6a4d494d54b3c1053e4f37a6893cde6b7918e5e60e49e6e56d132eb379a8d750d134de524ac83a7f37a6d845991f31e76758eb5765319)
(br 64
(k 7 12 0x40c95bac8386fa8c9c8ba671323e8392f539074fcecab20e4fc9fc1c97d0c8da5f2b759170cb839ce5f26fb128299a2f634be4e1ae8d22e7b1c69f1d7410e33e94f2f9dadc4d8ee5b95641d4ec72768b85b484f622e7b15ea645c83ceceba087d23e5ebd)
(br 52
(k 8 16 0x40cbeb39c74126f5924e214b2c8d344651f35137aba9e55d4fb8ad222f131874f1673bba855e7290b1b795a41373b53e33751799391ba7db6824cd21ac8a7de5212f22cd06aa1dc8326cf31164d9ec4596663a3e6bb51074de9a38cbc893aacc7aeaeb1941d37a092b50c61c4d379ae6423e82aa8c7a68e744cc738c8224f131c71f1c635d373719f07bc81d27241d48cf11e38cfb750eb58c65d3eeab6d046798e196ab31e835d13e4193631d1f358c92453ed2aca6a44d3722d4faa9c1466bb29)
(k 8 13 0x22c258ba3385339a3c45b32949dc458930895338d2928a0c6988e11c759cc22cc8e394a9c2ecc724d162cc41116512982b9ce8b1cca325cde75232479c64648e4a44292ee31af375b8a316e1cce308a148b319f43988b31863c64aa952364cc8361847b0ccb5588528c8b25d6e1ec71a9c6b9dd8e8d266838e30fe2918e439654e32c3f8a4594788b4d88723e8b23230caf3716ee32a647e4219f398c9cc25d6e32d5e8f16127f19ae989aaca4fa2347f0d63f91c5d233391399b9c6949f438cc7279161f4c69b33238ec23ae52771c613ca76386b5ba3d0a1d6b70a459047659dc3195e25c875b9f445a6cea10e358de8d0de9b4648399c5d87761bcc2358663a3d2a61)))))
(br 172
(k 5 6 0xa32f28d1af5324e40e6f410eb4a6c2486f2790477981142883c8479d44fa26f215448289)
(br 182
(k 7 11 0x26cb0cbc49d4e998a3a7d4c28ef626ce623c8fdd581a7999164aa8d224a791fa1a6e4dc83907a7d6c83dbec3212f22088dc0ad24dc9bde48fd3e435524e999374be9e44c9bd3cb228c4fb2a20a148d2668f8e34ce6e7d388ab1b48511e23e6e7d44d4443853946554691b3e8bc95455a148d9367d308eb1d655c9d0341)
(k 8 17 0x5195c409367b12b4dd04b0a8238d55a8a14909e458551be859586aa3cc6b91953946591e51a35d024a5510e2b0d5453a828120e04958e36670a11738ea630e6f7909bd4c3cea671a6e49bce1454d1e44d1771a535d1a6afdd672236714a6d25e48385a1c49f24ce471a9f21113759c729aa8d725c7198475a068253c5869f550c23ad03411c623ec351ca9412733b2737d57449e7294c4c9cc1c4fe529ca824e4e3aacacbea8249c53ac37d5d6a21e74f2a6c3506ab37c0822c9b2bca39bb0c9ba524ae72b4937b0985a8d3c9bc5c5192e94985a8aaa591d6812aa9c88513f1fa8a27527d))))))))))))⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem bundle1 :
    ClosedState 0 238 (0x1000000400044000000000000000000000000000, 0x111d1108000000000000000000000000000) ∧
    ClosedState 0 238 (0x400044000000000000000000000000000, 0x10000111d1108000000000000000000000000000) ∧
    ClosedState 0 238 (0x1000020044010000000000000000000000000, 0x15d1108000000000000000000000000000) :=
  ⟨(br 88
(br 152
(br 188
(k 8 15 0x934dc9dc8513137999f72324727057bdccf99a6e4ce421d647533ab9454ceca931f699a86af266a128ea692a6bcee2e1a667cccb9a76abc5c7795ec3919232848babc5fb9e4eb70f799a763ecf79b933286d74de264ce4235c61dcc99a6d3d91a8c51e2e4ee4251d37918f722eb8d1ca9cce8a11f4713b4dae65fc8eca2667d987232e661a671327644e663acd7a3c5e9a24c51ea6a29571715e55a8b239eb0435c2fda638e86930bbaf9574f6862fd032f53b69d1ca3a9aa2a7aa52e6ab9429dade2e40c50d1cb729521939371439b85faf55734ea671d94c18fb38eae40da74d1c6619038bd146bcf646ad)
(br 48
(k 8 14 0x30cbf116671c45fa4e89d1c2fe667dc8c9997e931a648d7e61a945d8976199e45d7e4ccbf79a3c97a76256e3a6a8a4ceaa15ec39181cdaea10e654972af1ae5fa4c5ccee2e34c698eab94de2a30ce34dcb98eadc8b84f5369393da196f1722e61bec67ccd7622e9726c7dd4c4bb8cab698c31cebf458719f72313b6bc5c67c4d3aad226918fb5bd6116c499fc49893b7ac2eb47861c8c91ade6e2b4752a5565d4a892b4d8685bacabacdcbaaa62bede8f11aab4366624c8b97c8ba27671de8b0658bade8ac1)
(br 34
(k 8 15 0x6b9e64dd6e60bec46a9c5c91e6092b5bb0c77ccc35df60daa361a67131aec1a5638eaeb58bd34e6633d87230cf1734756947608b9173471a7435bc5c4869e19ead30471ade2e4ad271c65bc5d4e2dd86342d4d94d4da66745226918c33cd1e30d3348426d8699c4c99c8d461174ccf29d1b56e26654a358245c7bc8d5b5529e4ccd330de648499c4c2bd8723518cf194a123467972715687bc8499987231432728e4de67175b81cc9a328e23915e690ae999e453aa5834d22e51d1348de64bd331ae99c4c99c8d4612657943170ea50c8d6e1865bc5c51c8d5b3d)
(k 7 13 0x324cf53c59536498e745ccc4eb0c4b9ce4cd2757bec2ad1a50a9c718cd7d89d6194e22c99beca779a3c2a893329421ee6ba4ca10eeaf4ec3b9953a27450d1479cdd1a26cbf35cc936adc4d8973297a1ccab4694d54b0429e4248ee21c4e31ae36a741693a5911a490cf4cd3a2498269b28d32268d1c6898e68aad))))
(br 92
(br 154
(k 8 12 0x4cc75c5c51a668ba2a48c93baeb64ed17aabec8ad243662ea7a7612e4c96f177188a96f1748ddf430a3a2a5ecbd1e28ed751851927579940f6d3579d434cd757a75322749d9844edae9956c4c4c9173ed43568e35b946267a160541aaa9245d2956c7da2f15b0cac8b875d869ea0ab65255722ecd14ec922ebd718eb0ebb3a863aec3170d77595b69d3caba76fb0bf34d1746ef2b0d068e53c2f6f35b55d692b6abad3a119b2129e23e27715066707)
(br 42
(k 8 12 0x1270723c6991661a8c28d3e34ca3498774b9944d91e1ee8b1dd26cd0fe35ce25ea844b8c35187f1f6a32ec9b27c4996e9732849adc7b1267383b45cee8f669e435cd31aea3388973cc69c1cd241c73a8cb73ca941de3ed5eb72862cc1c839eea34583ba8c9b27cfe1a45bb9c7730ca6a4e89b6445afd1e750a3648bfa38bf9189345c83a3651a2ca722ea4a77792468dd759a28c4f1f653a7cca28cd349d4a89)
(br 210
(br 86
(k 6 9 0x10769a865253b5bc6c9d8d8d0e27330a37793d44d076996e24e87231d651d4da79179dc849e8739bd23a38d35296f27)
(br 94
(k 7 10 0x1fc699c6691166b9842662646ce3a1891a8e6e5e5174ce0e7114635e0e790d789a468d8ef7993383a243bd1b485263bc38d0cd349e8e11f07379070eb57946991e477a0e89919144588b518ef3c94224f0746d124d)
(k 8 15 0x41c7da1c83a0c3cca3649862253b40da623db23d1f63642fda7a11a683ec483c86462bcd31a72320e5f92e8e264de146d934d5b1fd6e41ca364924619a679286558d91f6af4794e2ecd950932610bf60d151ec83b4e3614683aeed717e69c4c839473b9194f1df131de34f633b99879a374f44c89b5c77cee525ec8bb6483ccd5793a746b907a797e277214a52324327be844e4469e8441c7b718e8e31a699c1c53cdeea34d171ae8be4469a4693a53815867a2368be84a7a2e89dc48bd86ba1ce491a483b8cf72269bca45f8c35ba4e69ccc39d8639e6653a2f3dd88d73cc5d89369c1c459ce9dadcc2a5)))
(br 196
(br 160
(k 5 7 0x1a71b45495a2b6b25246dee8a9bc938d98da2e8aadc41d558da4ea5)
(br 184
(k 5 8 0x97c4c838c3a194f01faf20e9fdec775bc6c2ddf63bd87231ee2763644c56d0e4717)
(k 8 14 0x4a43660f270de52927a9851b4e5ea6c4c938d73353249d2b55df649d5761c8c6c9276bc839af7b1dd3a35c9929cca38d9a5ad7b1b0997b9072ddc6134bd2b67b1708a524c3151ee3bd2f8993d27a648d95bcae2e57d552ab2f8a895d7c45d2652b4c6c94245e7ab78d8ef44c83cec7da2e653346c8ef9d88bcf68a9d1468985b9d8f73ba06ad9184ebdc2756e52b64579425ecf64fa12369192b49c86a3643d78ee2f55615e4ae8b232471316f1b718651238d8d232a74838c35b9d489a95b21df4346cc2a8a5ac935e99a55ce75694b130ea4e94b0d94873a465b94b2713230d5a52c4c4be2635e374f0d2a49275e861c5d3a20f235684d52d167a4f577187132aaa4cee2bb12be898998b8f78687d8ff5f22ed3276bd8ee50a7ab78d8fb0b79fb0cb2aab179194f4f6522dcb3aaea7cf4b2d564f81)))
(br 56
(br 161
(k 8 17 0x5e491927aeeb42f6aaa2ca41af2989a1a8a8fb91df48b97a4c8af30c746c94a2dc51b5cc61b2519d49d2b516364652b48a3cce75991b48d7a146cd364bd22ebf13dbe933c2965ce90f5e55441d7a7f2ab872768da3b9d2670335ef624c45af533454d90c3be91650cf627b10af2fcd71872789a2a2f5295963624e99146abbecc38e88a9ee7f514d98bd8489a464cc7b34c61af6363bc45987b11863a34c57adcad8bdc4718e33d8d945cca4ccc3ab8ef1df3b2bda65e96b0e3616e2b0e747ddf421d14b5b0abed576241c651427529469ab456af4c249d3330d455548b2120e45c9db4cd72694245c81b7b475e8a3de48de442697b61ba927b2917ae98f5acb7296ab41)
(k 8 15 0x1d7072fc6197e2bc75afc75b5cff5f15e264a33a844dae61a8cca11ed711e91b0cbf4e88f45c4c986a35e881afc22cb27db0c4bb5d5aef1b2738e74f4579cf371ee8bc349dab7072191715f3722b074f6c239ce33b8f3324bf35e8e3accd25ec31d6c91e683afc28e8ed7bd88b45ca39cecd1ee3ab2473b0c73afc7da56d7af93315e519d48a9865f9ae9d126599ae651234592ead77adc49932126593ed5a3ec4ccbd5e3ed6e12eaacbc5ba833f5f923434fb44cd94547dd1dae1de24d7e4ad2ead266a3a46991c686ade2e22cab9579ea262f6b624ece5922e4cb5c4dbed0d83b4c4ca0e30d5a1333744d071a657cf6463eca7899d0899c08afb0c4c5fcf68e1a66ba7473b34652b56e2bd9235c9d34d4b27))
(br 86
(k 7 11 0xa7a929dc8445d5d3322a898965ec7744cde2fe8e16e46529a434e3653e2e34e463dc94d94a1df54dd88b712e6f309e44b8b725c8b2c88b1ae97274c2990de34c92349136849dca437d957d537624c8ef5348a89)
(k 8 15 0x17e9b3bc64c9ca3b4c4d8af0de9d3345fa94bd938931268aa74752f5de2ec44d36939def318630cfe30d371ba1a3c898c33ae4e51d232949397e699c7333eca75060e48c91d0c9b15ed324652a8f2779897126d326e367b0fb1887b2886f2c87d8c35f43bdd54d90a669d30827d5b6ca2c45887699cc699fc3ad3f649a6af3a8d704d2d8e6cd19a3ee9234eae6519a35d273b1a6772844eb9cf2b71a6998ef39d8635d4a34d7a29e9da26fb5043fcccc31f6998d7619e4ca30cd31ce792843f9a6593a877986651d4a544a8c448af3088f08b918b337a8e691642c986ca46eea1a54958434df53d228e71a67740c49d8669ad234eae999a4614e851dd6970929d1aeaf1aea3328ea99)))))))
(br 82
(k 8 14 0xd78d946bb0678390747946cf1614791b79946c311e8ba5648d179b85912ea13091b4ac61cdceab725e22e462fc7b8d92717f1b4785dccca7838af20fb157546c91762668f22e9994f1b2669d838cf20f33868509b245ef6b72ee39f422bd5b35eea5bcbfbed7c57ec6bba8b4315b5b95b279b8f30cf4594ef72f248d7d5566ed9143c29798690730c9bc9c21bad4faaa9333d88bf1a69f8bf8d83b94c7b1c4e64ebcc26d865fa3c50adc7dab4c23648dc1c5b95e73cdc4eca31c8d271147838d739e6e86964678d75da8683211463dce324eae6448d90495a27616c83ed5197a7e93bcc7b8d72a5f6b708b44a8d5e2fd2746c97a5634df6b7112a31ae89ab67729)
(br 162
(br 100
(k 7 12 0x1e615e9ecccc345ce24ed61524f230451915126514630cca29c1ac8ac128d1230c9727ca3388b7509b4b887222c7bb04e249c3badc7bb06f223c61a66f30eeb7d893b207272368bb0eba9509b5b8c34d51e799469d)
(br 148
(k 7 13 0xa7b623bc73d3c35d32618c334e9f815c6f230d3326a59d3f2259c9348c39e4e69ec6ab130937382b64ec329d337792371d0c89a425975244869c4d230e321506aa4bc99c4d23c8cac264de49a8e4bd471ceb78d8939c4a98ea473d)
(br 96
(k 8 12 0xb730d045dc5c2dd2a39cf224cf344a9c5ba0ea1a6e9913b7bd6c5197a0729a9953209e6164437d8437934459c51a57cb5a472750d2ad913244ce24497b44ef25e61a2772757eaa1deb9abcaf9e6d9226bd226e7c89134347391789de6e23bc8bd56833311753d6183933225795866e2acef1cf2789865dd679a26af15f46b64adac33b86d1c7786ba369324f472f9270e7998cefa45d47b3893e24a94588f1b46c9956f3d)
(k 8 14 0x17e8f0872cda69916625ca36189b5f9c4479795851d1a53223b795549bb3a9eaab8111b4989b91a8f9120f7126b6138af4106c31162d104e22dd170e4a9104ca33c47b0cd29d1ae176b78ba4622e7badc759bc8da4c6bd1e1a26447c5c699bc5da4ca7d1d23838939bc30e3693a2eb751c5fc8e6e30cbf5c5811464d2f2a3e448388fc8b025911e5f9c4938999ad84a189a342fe368991749847afcc333cde34e8e264f341e469524645d073cc8b846add239bde5b22871725f83091abd6ea1dbdc633caf17a45d3c35eab4145c9596e2dd7ea77b8f72374f50475b0c938d95ba6aa7ad869de55b584af9df4f24677abe3656f3729e53c368f21))))
(br 142
(br 100
(k 7 10 0x20fb10d246ce379071d88931a4891c6f24d16e2dc61a5ca338907508c20e3072dc5ba8ef26d0fe3ed5e5185b97e71548f745cc329ca18e228ec22ee93b1126613c9126528624ca15b8498ee50adef295)
(br 96
(k 6 13 0x5848d175a88352548d2f7222528da6e1d8c3399565b9b475b0a6412ab71f6d7388c32dc5da36868e479b09849b8fba1871baa9b41)
(k 8 12 0x23644d1e9b9c4991164b91b5087f2dd326d11e23d171e651b0ce235cd330c69add32650d3a3a4628cde3624cc3457d0c61683375b9d42663647899ec483de49986891ae343546261bc4cc8d4714e839ae79ade6e8d28649a4634c933d8e3388ef48c5fa4de62927db4c7dd7c918bd48c933dd0e3641cc320f5f2467997324e374349d1e1f715287331337791b69947af91ba1de4a1d05464bce346c2c91b17f374689b38b643eeae3be760ec672fe9277266718d79b94747abc5d9c61e68d6c8b235cf29319e6ba856f2113244d572bcd9be961b28af9e84bd7a66a647795ea337844d7a991f6a0a8e8e3cc6695f2f3dc17b134c92f51b5cbf4994f03bb5e7653d5efb15f430fb57cdc7992657cf56f29)))
(br 102
(br 144
(k 7 12 0xaf0e475a85612774929eb0a93b1069ccd1749e8e45d339dde493937388ad50d042a839388436667106894d87624cd8b267774eca1a8f27bcdf4a794f22ecfb79c62be75a4f7d9997d948931cf534a6f249c73b1e5bde581a0d5450f6abe883de541aa8a7c1ec33520ea4838f0a3bd274aefb33d8a834d)
(k 8 16 0xa9ccc5b8d7a1c6d1749d13226434ef57246224a355e2a48ea248e8e48d0d1572753d1399abca7a5628f178689945e26931332a327869138d8e755cec45c8be0dc62dd6955dee49eca45c5eeaaa4d3e2a11b3693b7d16ea1e150d2262aeaeb9e445ba76a7d2666107b1a77231df1316f27a894913a692662dcca5f4b099762710692b19f1b49c38875a4d94b0a933522850c6c99a77170a9998f3ab94250e7727bc85bc6c9ba4e9dc8c57a7717aeb24938c389913256b751d35738eb43495a374f179739af1349886a2434e27610b335e27799d854c35270de458934cc4caac8d5f29))
(br 192
(br 42
(k 7 11 0xfb14148e6e8b92146d17a7b0c8b917bb91ba78952848d2c91b3491b4a4f2d7083d3d1623cf328d867d8d98bc4c719f628d29579296b851bed8641ca389cec4786f3252a3ed55468bd324899e65ba0ed93f87912aa9a6e55b64adb2529bd9074a491a3eae51e4327)
(k 8 12 0x4c9bc4cc8c5dd1c458d73694f187273a8972a55132adc4c96f351360e2614a8ea27a752a2952c85922e650c28d5481d0fe750e68d0eb55a6e8d99532c116e3ec97328b7504ea184f34a93a27ab726aad2c87154855e46c31f6c14cca42850d3a93a1c4ca184508e2434c37312a6fe68578fb9da4eb71d7071f6778c3afa4ef3d884d9d44e9948ac9067ded521e71b1272b69879cdc79caebe2644ca0e6f133231f7479391b9a93d09fc8d35619854f57a990e2abab6523ad4f49c759871b24ef31ae3ee823bd86ad908990da3a964a695a55547a0857e75554348a711264a517b588f46e8e17b375d53d2774d5564645cef41e6b79608af20e2ee4efb2261d583170ef798ef60d3c47b0d9269))
(k 7 14 0x41c451a69911e79d748b9234786f24d5657e3686b0427477a66ab2909923ed623efa23c47dac962664623d269a8369bd234d48248c9bc6cf313b07bc88aa6a698a9c4d2b4f57a99236bc9128f3cc3eef699ab653b122a22ab59bc9360d043bd863ed3b4d95e34c56e14bc94926e6646d877d27656dacde57cd317b2711ed74ec95b0e4613bafa6cd3186ef4985ec1e6b21))))))))
(br 80
(br 144
(br 78
(k 8 14 0x48ce32574129ca1c5c6d99e41cb76586964d3c4bd9628d8e64cec6d9175b9895168677cc420ecb3269e4acbb3267631c5bb2c3ce668bb3c77a2ec998a6c8b8fa33d1a649472ab33af857c1c55c5c57b9e861bc9325ec977899becef0c9a7c1e6acd141112db22eab6598e45d336482eeb298ccca7678ef2dccf4b8db51c79b64cf4388b20f3322e59b3cc7266bb266c94d8f351c6d869559933366c9c50cef5590e498fb5056e1eca39418aadca22ecab34b5cbe873d05713a8d20c37754c5bcbd920595b9b675388b736c7db266ab9)
(br 68
(k 7 13 0x1cc7394a4fbec23e0eaaa6f1711b23cd221acdb8907acccc49dae41ca36499e21596ab077bcca3648bb38d9a57c8b9c683cd495a6f2765893aad0d38d9eaf0cd349454686d0eb21c9b5585547d64695148a53ccd0f755d16f2c111a2ed5645d9e32ccf52ab453933559c64cc75d7ca7a2e99a6cbec9e6e57e56bd)
(br 188
(k 8 16 0x266f31771b2869394746ebecb0cfa7933aa907172718e3a38bb55dd46b9c667e168629f4317667a6c8dbd8c177eb43dd367195f38df6143babdccf38e9fc52667d8ad3eebe7790793df41d4bb7d9de335c7350ef2ac6598e5e985ee2f5c66793126a8dd3c5dd6ccf14e5eb8c73890d24a8ea0e6c265d7250cb9933abc76fa51c65a36cf2e6e320e5bb668a51d892ae67a9f430d78e97266bbf0a3ec7da674f9adc458eeaaaabe56ca7dd5555156e5166a3cd3393883d0dc62de6c9c74f16fc2a6b4320f5b7d9074edde1576b294db072b732e77d14af999cb860d7d53b99455695346e9e71dd4a18d77791bbd95793e166f41)
(k 8 14 0x8e93ba0adc9f39cab16e5db6c4bdee71a2e4ed4e4be9e54e66c92e2bea6a2e682c111d4cd36438f338d5ecf1e6739ae678cf27c6baadde3cc564b9baaaabeaf435cd241d55ac90755575a0aac45d5e45cb93f9074db26865f498dc5412c263d649d9f6a08d7ac924479e4ac936c9045ac8752f682b95b87dd8473b02bed546b6aa50722b0dd6be50d71175a7e44a7d866b1522e99a823ae1a22ea75066e5065646c9bc5ca7ccd41bd96729d4f434a0caf1265c95ccc8d9f699ded362ecacd847753d2b29e41e6e50656b70bb838ee4ee568d107a7a827da669baf89badc38eea48ee31d22e4cd5e3ddd69d9af5916f45085b8a822dc5bd04eab91d641c9b9b8bb32df695a96865f5891f68b96fa782de0f7d99d64b0a9a29eaaa2b24998a56d4b9c2d064e1974f50e6ad9))))
(br 92
(br 158
(k 7 12 0x994752345446d33838e336e2e739174744cc56be9b20e475154c91d1d6a7a7e97c6d4e4bc79c76664c47b2e71d1d72f27e2eb70e339cdb428db29c8b9557aa9266958ab5e87994b335d9b22dd3a1e789145591ae991e6c953c9c6c8f764907295ae25ca928d7a1ee75608a318359227659895920ec9b08bd48c39d4e99c6c64c5ee343)
(br 138
(k 7 11 0x3bc77907a18699aaac718fa4e8d7a095535c851e6b23046c84163d046084563d64ea0fb639b27513e38db26b9f4a208a005827521532b713e2dca22ccd2184249f53228c12a646920e79ac877abe9ac1c71d0c7596f37a0af4979178387da0f5f4d8712743fa5e850ae979d56e5dd174c6865e4bce066ac9)
(br 108
(k 7 14 0x29c870aac6d1da08839be660a39ba0f1b4ac9bc9d4e8badc38d6e9d1434f9231c7595056e7d09f14f4cd418da46938eb8badcfa510fea19175b8e79a8b7288554d68248d1b26c8ba56b714f4322ea0ab3274287f0f61c7a59ba56b73ea941bca5939575ba6a21517c488dadc30c9d3516f892888ba6a4f2267b22757b88b716e4f1ec5bd5d2bac90750d4f4ec38d6f172362de0f2716e9bc768275)
(br 78
(k 6 9 0xaf3db6c639e69325e25f1b45dee15c8bd06666badc4d497c8d17719174d68e28c95add277b8b720e6924ea9a5e750f68524e8de9489a5eb8cd666c9)
(br 58
(k 7 10 0x4cd2711e1fd5e1554646cbb25693a2e8dbdd0ac91ee4751b719763dc5bccc42b8eae3bc8b91bb2b8cbb4ce561771729f1b49c41d4a5b9848ba16824753549d4ec70eb8d86da0f475d8a0a5648e62b73bc919062ccff27237437b9434ac5591d5ba4c77a56bb13b8da9e66c1)
(k 8 12 0x35c9b49cb725f350f7a08e35286f35ca738d3216f2f2ae99c75928514a2dc7b475927d11b475c62574116f1d7b8b731e66bd04c96ec7718c72ddee0e2c79993147491a2ef71e6a718f335e8b7504278f655e3ac923a7194e99428bd2a68eb247994b411ee693e891a830726c8391b53d1c8d8a64d91d48d2783bdc8d91b4d8b744d1ba7893177715060f3326de4504d2324e2184839347794f470a326b8c308a726ccd7a3bc691c62ddef891c6a916e710f7838a323a8baddc646c51b8cbb4ce564d0a25da66613e8bb3dce316e611ae305ee990e37da6623af730b250b65))))))
(br 108
(br 82
(k 7 10 0x41c8bb8c4f9cc4de869a9175064f1b1d635d9649d76ab13746839c8e869a9072ad3723e4eaf19621636b323aa88775451a20f234ad363ee6a20e8520e9923e4ec722e93983918858d88bb8e861ae39e831b19629e372748c71a5e4fc5e6e236a72e24fa5f17264999867a24ea2c6c99a5f1748e56b7)
(br 162
(k 7 11 0xaf304bb31c4ad56304a35d98ee71075d98e57b3c4d93324f4129e0e3ad179b88bbacaf95adc5d889c6cc7678f749d1b2659246d4129c8dc34b8d0c8ea2e918eb93cdcbd936434a3579af2b5b9f40f689abcb36785931cb8a25564cc8ba4e6b8a27d5b8af64a74a19076782a9d72744d9295)
(br 172
(k 7 13 0x2dc9aa76282b7759356bc5ca1a569ac542ddd633cb76bc8c35ccf9197b95a6639e6b1316f958ab9e8f32564798e32ceb9badc5db3e0e0fb35f06abcdc9d54c7db1e463cc6baaca7a66cf132e7898ab156991d6b786c9c22ee3a193345d4f133a194193e166e67626325333224915e28992156af35ca9a6d326d9e8e353e1b1d)
(k 8 14 0x674750da42944368eac90b79392a41d133aa64aaa6b41161145ae4d6261467645c513264ea095448d13ba913648b74c8eb35c46e8eb708689e24abaca41d13aac9f424cee21af1b45c46d6f27a08759ae7399e451ce86a345baa3b91652291aa8e24bd9ae20eb7938d749d51c49443acaf49c8bb5d6e99d48d7227171f72314135d6e54cac539552896131d3246e8327c09f46399216f0744c5bcf45bcdc60d0e2e196899bc6b9f4d088badee31519664e0c89d5e9e079d5e4ebdcdd13067a3473b916ec1943abdc4758fac9998cf156871450d1d6579b4499121dce331d0d1c8a238d927d176266b79ba354e45d751495e54dc18f61f48d53e445b91749efb8111e638d7559c686d453259cada4f851c74315b5b89250ccbe154dbccde831d))))
(br 100
(br 138
(k 7 13 0x1fcaf9a49d9541c5819eaf208722644874a9430e2b7368af1d6b72576a2f37b143bcaeb912f35124c74348e21a4712a883cd47995153f6a249fc71368694eb3419b331371dbe899c294344eaa47429ea229226999ed646798e45c9b5b87996e6d25e852576a45d133348ba6d3b31)
(br 142
(k 8 15 0x2dd4511e2dcfea29467b18ea8e0c579de5bd5c7b86d1f583278af2deaebb11e4dd6ee3146b5a2c5b8cf18eb720e6119e7b936f238ccf3dd121c78355cbca8abd9ec5c779513bd2727ab77ba6457f063bd7a2deae40c9baf557679831329d91651af5c74f24e778cb31c65bdccfc1889b3cef1d6b73d9a12a69b98f79ab8612f33d143c88cf9e924c8d157b330512bcda2dc8daa4fa1967d133938fea53087f0fb273bd12a7)
(br 147
(k 7 13 0x31d5115e1caae95bec8b27b171e67793e6396e564a53360f33166668278b3c197a3daac55a3dd65e44c9968959491cf68a20eab23d0d99bdc5460e1371b4591ba79472de2e435794f444a7b9112f5299b511e73199b3c6598e4cc67c1d5e16c549fd0e09a6d2259aa722e89957799a153cfb29cac9772ef5166cce0e26c7bd14c78d85db3531979174bc8726d6e9d)
(k 8 16 0x12f1ee669369d22441d6b23d5e528cd5d92f31dc63ae7a16ebb38c9d9d61d6b7a2d74fa3dcef458c7276af1de98a6c41cf641f06abb34a5998eb334a524c63a76e34cc8ca198e31c7ba5f4553d9a53cb750c97b8d3375853c1d439dc6c838ab23ccb7b99e26e7a2bccd4c44cd31bc93a3ad319e9a6ee4cd3b2247199e55e67792742a68a2be633da9933276891d73d4f8549c78316f6f4cd3d97c5caba2e25e9917654c5d4f718fb4e917678cf5454320ea99e828d9f772f677d9452cbc33ea2b289b3bd129ea7e6713))))
(br 83
(k 6 10 0x75a3ca8cdd1b1d6f303d9324c4eb273bdd624e3f9d50eab24e2663a8d8996b87543adc8b95663a3623c93c751b6b8309550ebd)
(br 138
(k 6 12 0x35cab1e61deaf2ec89cfd568d9131cf1bbd9fc9b8989313f8b6af26ccd55d5c55857aadf66d682458734ca8c4dd7d669372ad5e4dccc4d4d257cb726e3a15e99506b22dc6956662c7)
(k 8 15 0x2863dc8d2739ca29ce9f2464dd5e4c52b46d36ab23a4dadc40e3a8d9272ddf74f145938bcd14cd8d9858ed0439a1a595378e8612f2a1d947528a898d99d137a2de646992ca3a9122dc55bacfe596ae26498de45bd9486a268a4ad3563c5c3988f5b8eb2263923a4f22644d5f574ad564344dacabcd1436d1e8da1a3ad57478b8ef17a55d1d514591743493c6ca38eb1da0aec919565b8d755e9e49d3250e2e2ac55d1e8da6e55c5c3d8a20ff175ea2d773d11e5985ea6e59c9d5649c8bd14a2cc4a8a629bc755e23cb327c83aa29aaad9a11e5598f232871714193abf1d1435bc6d3646c479cedb11ebd06dc9c8bd0d3557aac9187b3991e45d1355a1a9f11e0e53d4ad5e43536b75d847d7d5126b1322e27deecd1565b98e83a6d2733)))))))
(br 96
(br 83
(br 76
(br 162
(k 7 11 0x7b8b73b25e930c61ba52d92bc9ba368b93351ca1cf632e71333086310f1b6c819449819ea52650b24487331c192e93d4a48b864cabd08bbed86364af7996e950c33f8af4d8499853d4a56e2c239d6f3d1ae894a63a5e59a6d)
(k 8 16 0x1171674f22b3b35c9e87f31e3683c9c2089faac7db1c93a6e198b8c72be2b5926e2de3686883adc7595e7f26d193998e1fc9b559074f48908a83984795e8619e69b05b1ce5d1bce6638eb559fc75aa43ad1b39956b7428448c331c9c238c7190cb30ece11487a89592f9fc399e6618eb55a6c479363ace65843a2cadcda1f6819d6c311eb7166f34a92746423d6e41cfeeb232af3ac743b87f51c3fcccc22ad334491b0fe31237819e91d46e5239c9b156ef1ce7f2661fe7a94a2ab7429150e79ee04778b78ca14ca05b476329391c47a2eef0e6065264cd0ab716e7395e7f3aae44cdf63ae363ad560df79544894a50a5a54734244aa3334a4da22e9bbac83b2d2b26693bec75c6ceacd))
(br 58
(k 7 12 0x11d4ed031f683a869a95d8ca4cc4a8228821238720e49f938ab30c9f778c3256619e68727cfe0e48d88f9b964479e42cc8b3c8932c85b4ccc2b95ba145b87996e618e8c498662951de49d7230c49d5661ae6ba3ad270c68cc748c8e7a1ae48a89)
(br 74
(k 6 10 0xfe4988215d123ac6321c9330b0c14a7cb2a76104ee49adc4a414a331d0ef4561841565455b91d1e5194f944939e677a061ec89194794d9795750ec9)
(br 68
(k 8 12 0x1290ca46f12436e2c30fe24e8aab0ab5c89f266c3a2de41ec4294810b0c86aae3a5c4c3a2984759e623d0e49c3dbac75a4f591b26593b75d1475c7556365152e33321b292fa99a2e2162b592868ca1a1bd0a36c748bab699a5345618791f6838c39bd649d9e7451863ccc3428c336c753e450fb9d865576b23ee3a15ef30af93bec9dbbe8ac9252ae8c31d6591ded720e8c9de19a294741c478a439a6e839863abd)
(k 8 15 0x106391265904d916ab0de9f0721ccde870390df596caa28aadc821cc7b21c0e50eb7232932c84db0c8724c4991eb7308392dd521143fd6571066a7c53291864b845438e43f91611cef0e5595050e0e5265909b09eb75c89b21c93126b78e887434b998984378594993ea92e9310731d2624dd318e98447aa57a5c429114938fe5513e2dc322ad64156323f85954c748ca52cd28a14b288732824d6e4d126bccf44bd2673ca44990e46c875b984ba13e24c8708e9f7397465052bd548e70dec32f224cc255e2ab71268a91d948c22dde627c8ca1dce4f5865d2ba309448eaf50a2f298af4c327d5a79)))))
(br 108
(br 74
(k 5 9 0x166c92642e95448d2750df6758af798f764d1493875aea8359)
(br 76
(k 7 10 0x32c9c57a6d9127a4f6f21368526a651d483810ca49c35e468bcdd121748ba2a651d6c22ac8909b5596e850c63f96e750d7319365b99483591664344d9075210a3516e41c89b543455e442ed45131d087598632dd06448599757a184478a4578ba894686bcd54311e1ed67271ee9b117bc90db089b20adccb45)
(k 8 15 0x2dc8c86f458b91a51eab186558c35ba5c618b730e7e3f9925e8c32acd29b11711c7f8e8aa3ec8bc74e218663945292bb592089b1572734a7c618bdaf941039e6a93c4d37436f21e6af389a702434b28439568f26cc319061cdd0d5b946718e817d1eaf11eab1e611f075ba6c1d719479460a53e5121a2cf274d543bc9a44993e3cd1d5189b21a9486486c756e71a2961aca344793eaf8c34d8b8abc61a7c9b2e28691423d0d579863a1944515e518e74f97461a4e2bc8a466ba755c8c324eab0fb35d8679a347b9866499475af68a45cb2c9d5f4d444cb9bea8b9124ea2a6b6124e5cd5493947898ab91d76b289)))
(br 138
(br 99
(k 7 12 0xb723430d3c4692b4145c2e4ae990b91f68ba6c8f27d0a2ac291666946898b0c9f2dcc94a8579a4b9475327f2be5b9311a51a4a8694ca4c4f96e778a31a51a564593252a187591a420c75320fb5b9de9aa657275)
(br 153
(k 6 14 0x644a09266156546971448db569325e626465079d899644bcdc69ecd2865bc7483913aa8894ca83590efa99659b9573120e558756196e2caa0c6532b9)
(br 144
(k 6 10 0xd4937989724a6c2b88cd4c54faa8a40898ed8442d66fa08fbed653116eb9aa9143ed3b6694f4ed7298de42370a216ea566ab41)
(br 81
(k 6 10 0x931722bcb944931bc8ab2e452fb0ef1cf1d2e5122548d14864cdef2c311239cfe2e6de2e477d2c5fc6ef61cf6b23b4f172fbaba2c5691d4ad04555122259a8e83515e45164449957299)
(k 8 15 0xa1aa655c5c9bbed4113e559728917e55972751ce5fa4c9ba2e4c8fb35cb92ca9ba523ed1e504c322efb55972af1de5b9862e62e4de82bbb186b9173ec77a670236c6daaee6af22e4794155af4919f7651f69bb9e7e5cd1353d3111e61d8c41ce77d99673b78d72e636126fb30c6d9cf1750458493b29175e9cf3f1ae5cc6ef67f0ca22487334499129b1dec355849abc972464322e7daec83a2c55c0d1e186cd4c66e16e5da14792245113e559866915e4f9d436d6e995c97926232cdc45d125f95a45d36ab1f6475123ec9949a3c5d912288d23a897add32b92d8918cb37113246fb579365696e8f256aca9e26626988898e8fb45d86ab1b6618a23a8af4cae4ff57)))))
(br 148
(br 68
(k 8 18 0x49d1b04dd564235cafabc3cca32b91e5455783714b8e6436d5e559467b8e8a1a4c578be9daac9394349c9e3d95a246af4ecca9f0ef4f946755c8b8927b0df5653426bd5473d76b224eaf59493b2d3ba2bec475ee4d48f7388f2edde39cef4ac5f9df0d378758a95cb9cef1455592713ee711891ae5453288d49cef3dabd2b7d8a8c74498a94d556b930ccc565133ce4e23cab28c51ab5ce5648f1cf212765ec8d0d7791326cad27daec31e61947b7d8eb5f8bd24c93a269f30dae334a8c7493abb59738c92ae95b0cac91e86aadde8b1f69793532dee36dae2cf432b327738bd4f55d27a5ec8d0d7788513d91d6495d1436a5686b37421748546d590da86a36cd1ce3ee4f1db0965476a299)
(k 8 13 0x12b46c579922a4e74f84b90ab926d6e3aca92b44da3556fb23a3898511b5dd4927336f223d73332f236d5d5950a5152a2e5534127a9b91d2e61a8d9434ad3d91a64738712e642918f74bcaf9454bd6f211ce5bc6caac8df63ac2656f1b48e7a11617f33264c3a1aa2e74bca1b5e26287334acc735d3f4be1a9328a26cad618e76051d515f64dc89d550d998919a434a14952269eab4619e44f93656491d751a16e295752a39d5a41d4877913c392bb5b0d5d1134295afb506c22428d2b489e0489b34a18ef89a7b45bc8932b4459e47788b30cd22ea14429d572bb))
(br 153
(br 93
(k 8 15 0x23e4eaf26cc34ed1313e0e5514684795d86a7c9b28d1223cab56b345e92a22e8d9a457aa43491bb8ab495bc8758dbb9abccb15ebd21a55ced1248c83e8493de42bf4264861a0c66ca44ccb17a54d9489dcce79ed1423d5e4ddce2255110a0d5057e3ed6f1d1073bd12227b511e755472241c8f596aa26ea1c5c59e7b231b713aea835926e16917a2a7aa8829156b8d941a29b1744c4f552c922e45cf254dc6f20e65591e690db2de2e89dc4c33111e112e73cd260de39cba34a24479d5560e73d85d0aa75ab873d0cfb32a24839e53e11eef27d86b9)
(k 8 15 0x2dc5eaccad07547932ab2762f4de8b9329f1b62ad4f2d693abf378e84111d9ba26b223c1975523d122667b2711e4a91d45d434c9868a1a4acaa662af0852b51e1cea92ad1a224449bd174f8892a2ab4cb3444919224ad2cca3469454c8a94f8af7996b4c4cd19666a77272b298a3b512aa95cd5562348ba14aca633b5b8a1d151d5ea6c4d889465561e455a253e1945ba7a1d1ceaba83194cae4599562630d2a2ab5788f16efb1bc44a659a232ab23b0d46d3655d1950d72156f7098a6c8f579655fb6d038b8f32bcbf2de5e2ae8cc4d1723a9aa322267b227574aefa1ed2146517b7ae48c8ad8bd14a7a435333246521aba8248656ab15fa2a3a89c6dce4bc4dbdc4da8edb1194291946932e76388ca264d91350d5f45247592329a945a1ae60e93))
(br 93
(br 160
(k 6 11 0xb91433490a5492b791d48da3365107bc8953a919b2d6c8ca3a5c91b49d3561575bc8b73a927466cb4721b51)
(k 8 15 0x3bc9dcc44d945b2cac669365cd0c4a9572e481a76ab448ab1855d3a88d27cb8d4ef21deab2dcbdb2d1c3f9de0cbaba8a8f554d71b650d524f876fa2a52350c6d89b199848d9b64f99255c0e6fb3849aac9f3a96f3d1355953b7791b5b92b738950d25595a4d96e610efc38efb59233262e1e56e2929689a36919573264f7917248eb2a2d767a2268f2ac8ccdd0da8b0c26e8d7393e2bca9558ab23c9b5b855b3473907b2d9c839d447adc23d6f57ad8328afaba144f89f55a244dab46496ea99e8c913e3bd7266aac47936b7a3857956a9c8c13d571d17991a3b57a8bec899ce4dca1bbed61ce779feba7d94332c57b5cef28681dac192893fd7426eaefba38890af096ef4495a0d23754d14349729b81b9958339e8a45c9b2dcdb5708997a655485d2f512569fe7a2467f137619237dd5ea28b))
(br 76
(k 7 12 0xb321caf29e9b35c778afc09a4839b516eaf3a9c1645619e91248c6bbed4153ea31d1362e6ab11eeb3f88fb485ba3c3aaaeaecd1378e99d4f6464ad3d8bd640c99a45d790822becf1923295a2f61b297d1b6499e7674ec47adcab308af23d125f449d5f672de7b451de8c93b26cb73092b9e8e74485bbacc72f3572253d4285ba32610c6893288f12647adcef1de39d1ea19fceab9)
(k 8 14 0xa344952af15293286519528d11a49b9c4995251b248ea4e9099273a7c48d3b758331d5799088da288949d5248490cedde4c444c76a2ab11e668972157225e8f2555e24c30872aca1536b723a4851bbc85f97d3b3351228cea17cb79e91da88a8a3493b9cc924eab23695aaeb77dd3c2568a8e8ab5c88f342b9234953a9554acef4345c984959de86d7457973c923a5c4c9148a99df595148bb544989434a7bbd1950c50e8a54e9b31bc96955c91b06abcc465c6426d565ccac8dd0eca18edb196c927c938ef326ce24ceaab136bd0ab49a46a1ade7b170e215e8e985178c830de4d22aeb9172a69d430de551075c6573654288eaae61544ab8a38dd955216eb2d152b41))))))))
(br 84
(br 152
(k 8 12 0x30d149ba8b7510e2289d514c2687a36517e6595a8a92f4e86b6f2cb2b67a33ccb1176b17a26de63dcbd56cceca69196456ea1ce4d8b45bed49ba745bc5c36e6e7193aa7b291714753274e322eab9edc42ed1db88f72dc49ab6f21c7591a4539447b9c45397a61b286d9a434d648b95a1a4aa329462a12f28adc499e65bb6c97a953a14e73ab438da65eadc538f799a8e7ab91d6294b728c579465b9be6614a3cb2cb78b9272bc9f286b77d94e0e4b2c5432a744e8ca0d08f11f152a73d4293a290e315e35428f232914a20ce9da751522e4a8f222e93a74facb0fab72087d84db2ca32de6f150f79b93371d447baa645dc6a2cf4e2c9)
(br 160
(k 8 14 0x56d3528b7528ebae142957616ea5679450d333ba8a9c9ceb4ef0a6066b79302605d69d93319e25ba87daed442887d08d5dd14c3652ea5d59b15175a7852ccc81dec83d5e4e41c65dd5659d90738c40d4a4355ecf1e65b8c228aee8a9d24e1a4bab0aa58c8eb0cb4528a59c8883e4414b1b49e0e7d92729483a4e8bade6f7908d295765f843c747d2956f193095b4d416e6fc0d942e89d52dd452d5493947196a58ce148391b758e35369e2dc5bc1cfba2e4482d9055a14821c420b66ca1a46d87f32944699c53a11d465375e9c4349462a1b2ab36c93594bd126ad1155e9c438a9441d7a34c871d638d2e439756e1c67badd4a7d17e9d30ae47d92f5c95529e66cac95d0e3624e3ee6f858e8cb4eca799a1a573555761b29)
(br 168
(k 8 14 0x13b6b53c5526686c744297a5c54f5751623c9d37932a511a4eb02cd23221b27ac89d44c8b1126f2654a133534363ad910ac887dc7692c9302528cdaaa1a60489a97232929e53cfa1f592646522f289a9f711447ba64479493eb242fe263de1b2952855b2cbb176b708f3294a41cfac94a63a6119e1ee679a65ea94cd998cf335165c4fa14a8eb2cbd16ecd4c8cf24e551074c9f43cea686c75b26151d0e33e8f744e664ca965229e7d099a9a531d2a6265c62bd139ba7a94a9449b359271)
(k 7 12 0x89a945f59f1d19e4eb348b8eb2f5ee24cbd1ee6998489d9434ca252a76661ee99af67ab915e89913a2aca55d658a8af19667d167ac922e45e262a85d11659a368bd3d135c95d2e58109799f5d5ec4c73a26c08b75cd3cfa53d1b29e34e279116e39e273da287ba273319e59a865acfa197073dd6f4f0bb178eb645e94fc0828d7a67c4cfa19f135292f46d23a287b9163ed3c36e27333ee3b29))))
(br 76
(br 168
(k 8 14 0xb31862fa715e9f4288c3b2c7499aea17a63bdcbea9c638924ed0ae313342b029d288b72669d389333ac4bcf7aba66ab2b4939c6c314eb720e35dee4e94ec730a9445465adcad1c7b9227813889d21b7d57489e048ea14a2cd1813e8a32a68aa52af2f4999464cd8ea78e86394e4ec647f528af11942b027d669334a43dd1232aacb718ea70a71aa94c215e94c7457a945bb34e2c9032e4489a1ac090435ceb9190793893e4581899f475a4e1fcc339e26a508283a921fe7a30e1b1d288b320e1f7230c2abe2683c9f027d252bca7a86c74e2d9)
(br 160
(br 108
(k 6 10 0x15926ea547452d54bab0a4dcb2c6c9b8fb8bdd68a215751cf851c69bc5d0724eaa8392570a50eea9a9854b6128ab08a2cac5bc1ca246c1ad435b874839128a1af3728ea6c1e3a6254b79)
(k 8 13 0x165454948869653a2dcc334cea1d4d48d91b49f024351d948bd4a44ea52b0876ca1a6669f465625358a944a187f868e34a6ca4342530c8eb4ccd3a93717a9db1ca18ea56b4ccd8a91762c5322b57237812365162e93d953a710d33a87f1a55a23a99a9cf74550a38d29595155e8fb46c42a9c9d2366b97af72368eb8d15c48e34548aaab8120e7ba2b651c67b9558aaf4e21ae2f6871b1267b8bda3c5c38d7a42c746bc343a55ca720f3317b159a9842aec72dcc2ae4c23a8599aeb9b28af33495b1d3a1849d17b650d7208b931cc2a7a38610c20e230ae6ca930c7b2a9c6199a528f734ee6378c34ed469d998478c730ef25c9845299a750c35cd949b99a619179da75c62744ef0a31eea62d3bb2ae4586eac2b362b19))
(br 48
(k 8 14 0x3f98e69535558cb578e75bb6441df644cd6aab247b8af1eeb715ea72f59231c63cd49aa9c978cb93abcbd0c38baddb34515e32c8211e9b1a8e21dc9b04a8913d619925e8d4950ee26d9d5d46a21cc74a8e449e2e4a48bb4d438985d4f447e146bdd637a512b8b83526e27356c94518e97b8c5159623d8e5bbde32a51ee15e55c835bbdc49d5e5bca44d90357a9d931d1ae639d641c63aa697c5c5ec6c638eb1d71857d5c9a926c72fa499c6eb15e50d26719fc5398f1b286388e73faae63c76523ac55b5c83af48bb1dee47429cc3939a67796ed724e3aa3c6ba8b431deaa8bda18d6479c41fe4e1269d38e27a59e8c734a8c8c79ab0c0f74a0f4e29aaf62ab9)
(k 8 15 0xaf294cd15e9d0cb52a3a66bdc2bd9b151862bd3a17a75bbc9b50d2639e3624e3a34c63ca4619d469a368ba75c62f56549c5ec6d171af1d7b85ea871323745187274767a25eaf34c83b6c69adc3e88a53d1d1eaf62ab90722dcea46e7a4741b55e8924e669d48ed94c0cf5ee126b91f4a51de3dc6d57c7652c90c3578d75b9171555bc6d271075b9a6192af2f4b793e04fa23693adc5b9044bd5e5e9271371b5b9f68ad9))))
(br 100
(br 168
(k 8 13 0x11d2fa23e3a1f59a89186c0ab241d593ea54293813e8a320f61113914659a9d09d61632474c3b0a92112a4ccc8b1e693b0c8ea9c521d63a92a42c66ba29261bcc42c1cfaa51295ecc74e89b20eab29cbd8e92330c9993393b2c9199647cbc4ed4e4769e4ed5399c1d4a611f63e87d146891465996e958e99a474659f49b9135e9665199a4a55e63cccc3529c4998a31f53731d2a49d4a3bcfb0ef40ecb19454779f699c4d3a23c5b8c4819f63ed0a5d4799f6af18a7447462a5248cf2663eaf454e6661a94e331)
(br 152
(k 8 11 0xa3126b70e22dc71b29f428d3d188f71ef3d25f1538a14658a7b2867c8c6794f19534ea13324d94518eb5bd562a30d8960461863799ea548b9721c8e329e311467a3e8a71473d3caf465a9a15ecb1c6a30c6f224f896045188bd0d2718de67aa5136348f26f43a585751c88f24e8cb2c30de6b91965b9e4557222dd65bc8cb25472187658c886abcb92974a49188a714e2be3230e4e2bcfef317e2bd038ca8c578a58c8af29e4ecb1f6618e342871a4c859d9963ec7da3d5eb7288a519e9b22e7b9f7270771915e4cca71c8af69d738cbcc4d8779f49b57adc829d)
(br 56
(k 7 11 0x2bc8caf45197b812368b9864bce3898af2f48cd5e9eb918e8b9862f69e1871950d3589a94b2883abd1224d4acd14391a3655e2e1df1322f43c88a319651a24bd2e4a59ea1b4522e13f4f5144fc74fa184755948eca4215c73d14627cfaf75c89f1471d0cf5794745335122cca32dc599465bd14618f75bc752a0c34bc5d0725ec7079d3cfa8b9f6f71073ea2ecf21a434deae9f661ca48bcf54b61)
(br 144
(br 74
(k 6 11 0xc31a449d55448eb556c3590f744a534533a8ac7493a6694a94274d20d22a4484ed848ba2434e044ed151d6189d0d2414d8a424961289b20e48cc9d3a144ea7d)
(br 78
(k 7 10 0x8cccd1722e4cddec30e361a6ac4d6449a922dd9a4ad5e4bcef61d3c2376b5398638e9e3dcef7da2f451e64d92f3dcf33ed6e4cd2f27c99bcddf3b0bb838abccc57b0de62529dbed6e12f53a66f745d072c244bed9727)
(k 8 14 0x5bca5150b675093126a73425266694abc94a5cc27d292ba8f7aa9a13a82ad56525d5558aa145c826cc2d926f293e828d7315287293caf4ba986a291733e869a9de41e4e24c970f33f8c377a3d5e15e30e4ef315f0708e77a3c438fb8eb2d4e41c3d97a7d28e65d1483c74938ef3da0e659047799e8d8a7838af658853649c7595999a9e525f7072327db2d3e3ec838cf3fd0c66a8b1920e7dcd49b51a2453c7d94e897b96117d44dbdb22b2c2b9206355daa248ca92d999985434beb0b379488510ba114e2088f68572750f3b0973290cb3b97a3ed672667d9877d198bd2f8cf4587bbcccb9da24c23dc61bcccb29f0703f8e512a49c98c9445d8bb448846c863658af79904faa5)))
(k 8 11 0x15731c3d8b7ab98e7d1793eaf45b8af1e44bd6e85758850fb071c6b76394f24f0729eb7ab84badc4d92e853fae449d4e23ccb5591932d5e49d7a46c8d8ca5e9e48d96e7d5c846cf77727ac34bc8cd953b4508f558cb538ef5789b2868b8e3a79f47903a895e88f1f45ba15731d286898af0cf83a146cb2c8d86f6591e57a98839175d28e9386f9da9cfb3d8c74eccb3cd8611e3f8eb1fcee23d8f191133b98e5ec9c4e91f3597943055d3d0b0713633d0acb23e3aa5)))))
(br 92
(br 152
(br 86
(k 7 9 0x1150f7d88a1a4ce252893b0c71add3a51246a292f0e3790c29da6871c8d1308b17b284e8e31744c2962e99c8e7b7114d308bbb291730cb2cce7a1c62a35c4322b13136db4e9a434a2a2289d0e879274a359)
(k 8 14 0xc3186a7099a4d5e5592e2fd3e2bcd349d4e7d17e126bf34d564389b6197a850f7308853a8a79ea94b29864fa7e27dee9ba4e9d29e538c329c5ad871547cbc5c4ea5d62a4e93d0c33a8bd126c38a9f4a5113619f699a768195e9d288288d32f4f242d949993352cf4145861fd4a9d188e73dc52b8cc4c54618ea3dd4a9d38a8c186669e8611d62a31c309d4a57b8a327c9b25ca5719650c2752953a53c8bb8c8b93b3d22f1522e475ee274bd8a987121d471a7a8aa7c8b8c23a92f25f551464bd3f658a9f48aa4622e2e9992318e939d8f345d5e9d17aa528848cfb97838d962ee30858bbdc34c5ea6ca5308e33a9174e95748d17b2ccc97a46594af8bcf6e213a5e8f745c8bc56ca5109a1e62a22fa54e8c6b2b7))
(br 160
(br 86
(k 6 10 0x1d1b618cca5116e24cb72889334984aa91b4655553449986559a449af4c28517694a944647da766641cbcc6c30c5dc624c4f8eb49af62a71)
(br 82
(k 8 12 0x364c2919248d27503a9d1a127529428639d47593a94a156e067348fb42b6473a329aa760e411062068da3aa3232b73e869a8c69a3c465b27388b9dadcea1ef1923c73adc49db2751a53a46cb7949446c8fa3a93a4748b4ecbc954bce2519428e72332f4787d4cc4d9ec4398e7b94e99a3c2a8d3aea149da760e38c6c9ee8b1c67ba5c838d3539ee851d6a1aae73a76752756e6110a2dc61bc8c74e83acea46cc2932769d998fb948b741dc671)
(br 78
(k 7 11 0x5b8ca4112649db64cd6e611e636d3520857bccdb27cc3388d330cc26916e1865f8c38cadd35208a78d39d8d393adc9f30ce21c69ab0c3ee7693adcc27523211b8ca4dce4cd57594e70e34cd2673cec8babca298b8da4e8bb656e24c2b93e3d9c493984839a5b62dcf31463ce32435858651)
(k 8 15 0x252691644587b23243adc3ad6e8f5781eadc8ca3d4e3648688320e43c6db29498f20e874de2ab7032596328e8554de2abd22a8ea66c3518e726af341c7d919b19663ee6eb74f9443d82f55e9317a9779849aad1e0a27f11e8b0feab09e458eb47abc838d3154bd31cba975b984518af2768ea8cb3998a317a5faddee2f44b95eb730dc6032a3146f31469d95eb78a9c43a9a18ca9a156aa116b730c36516ab0878c91b2dc69a1c8a2ca8ca1cbaa70455ba5c821b241da6ab20edb13641d2624cd353adc9d8f74ce32c49071b24ed4f19b28b75e69a2deaa5d15e41c494ec8b559a44d9863ccbad1c6994e6f20e935589b0eb5f9a6ab2bd6e75286bc8b7b0883d86ca41eba46eaabd3085f9d43353b475273317aaeacb2912f5eaaab2c54e285))))
(br 176
(br 56
(k 8 13 0x27c22a148d9b65e92f52b8c93a2ef722f3d0b73a97b1509f44917b283da4caf40d3a595ee22cc39e85195abd45cfb17a8b8f3b59f7a18a94446cf31a8c75991e6b92b4dd133e8db1276b458a33cc4ed46db2dca57d8ef4d46cd558509356c4c73913b29279ec6c46d271d618c346ebb292866995e5e57a81917abaca14635d5b1325f1d2871b9493722cfb45dee2367d13e5b8a344974899d44645bd75453e89b1365bd750a456c897b0ca2c5e7b71)
(br 48
(k 8 14 0x16e8516e9d08f26d765785b1a69b3c8c33e85ba9c9b429744b8f238d0abd10a6988556d473de3251f4a2ee6a214aaa52ae44d1e31df62dcfa7511e4997a4488f3e85b3a88f5794a30ca556869d5c499cec71c639e6b454e91523a8ab1c4794aeb11e7fe89448d91b45c61aba8bbaeee1171946c2ddb27bc5ec64bc97a8f191b2a3c5c97abb1ba78b2a6a57d5d2ac6c9aacb17a28f325e852364beb6bb25ee34f62629c891d45ba15198edc47d92726d0a39c77cbd1e36c9d295e61f77d4d55516395a8630e7b1b4547d83b1d5b8bd2cabe87489cd55b29)
(k 7 10 0xc3beaaa850853aa74a534a5e9352946230cad20a245b97a528db2148eb9cbd10875209e42ea895e8449f54a22f351546ca6ba5228bea148a9d49a8a341f4a89186429ce79108f31b279885d89d43a8d95b88956914835929e0e91b9ab4a30c5f5352aa9453986bd188f72f4176ae7397a313c8772748371)))
(br 144
(br 172
(k 7 12 0x6cbcc5d0c34493a6c914bd0aa9ad541a4ab0d0fa8395a30cba41ce08054b851b2364aa1a47524e28dde69a24d9d29439a81d1561a146892741a74a2a9f70a15535aa8844e8ba13ef31b2b73a86c9548395ba55543ac37622dc6c96f430ab554348a41)
(br 184
(k 8 13 0x7929e9d1a652a245165e4cd86a9883e963a612664cda6710451d50a4747b20e8c9f485528f320ea515679a14d222eab27c8bb0c35cc23dc62a54482eadc79b0ce2d9306328d951d333d89adbd293dd4729f332289addc3dd8ca6c743294f4f3a9793dd472328ea9f3352b9c2dc799c4fa36c6d955122dd0a41c43ab4d241c99d0c5bcdc8a28d072dceaaf1c69a9ae3ed86bb899cdc5bd6c8b9b3438e8f71c74d25f35a791753d37287914368b5729e53e6653d333647bb8e8614f5ba879d9ba32bd)
(br 148
(k 6 12 0x11b2873512752e6e26aab1f6b728cada1df43be765791b73e1477a6abe8711df3b2bca7b9f0b6906c97a34a1479146891b2aba94aa39cd7236779575bd3c4ec9ce253e6b5525e49e865dd815f65745)
(k 8 14 0x1245f4e330a2a26db2850b78a9e428cfa32a24366fa41e6a9d097308f21b6612fabab650a14eab2666c9c6c31b29f44974bc91924eabbe853986ea34c42a9ce36c46d9151209b61a14e73c92f39cadb0cbc93e619c483cd53a29cab13a619dc5babc4eb9cfa7518b31cd32924daec93a766655d3b7b945555851e67da0f7923aaaec5b2a514e5285598515428a73c8e31eef346d12bd1764e9556ca2a294ab1b28aa8f171a67b9b227dc74f12631d4a5ecce0e1a68a976fb2eea4aea41e6a50e3aa6ccc4cdde5fb0de65e4f70fe8caecb32329aaac1854a30cbaa3a61428bd30d129b0bb529b62fd869d8d871a6a610c351d76718ab27dee8913e4cd869d0c39ac555a69))))
(k 8 14 0x1466555c639ec9995a9f21c475a65f8fb438b34fbcc22d174e95a0f77b29e515b3473e8d72b441d3345db2579f4ba0e763bdc30b8c28c8b25cfad9228d938c27e9e9d266853aadc8d8f7459f68b8932fcd399b6c5b86bcbd3745c9a93c519970622699b9c4eb65033d92f4a44ecf533699132329bb64e3286a796b2b62733abb0c63933819337392f2268bb8cf717e6994f44d8f33aba946c9292268dd3cfa46c7ba328dd746ba3b6b4591b4a4e318f3d6194507da7c64979271314659c6c778ee89c7666bd)))))
(br 78
(k 8 13 0x61b527d2261490744cfaa51232bd4a3ea24266a5baaaa41f0ac885bb0c34b5c8c96e83a94b230c23e32a5043515863027d515ae1c6c32cc83add4a5928d0435cf3558c341cf323d5e136f3599b16451915f79528798e36042910cfa39e8ac30a234b5c83aaa49d3bc28390c469904fa086f2a52c83494a67abcbf0719a68aac8fa39d4ac344c845f88f57879accaf1e65b907023ec3ccd2c35848d95e2bcb7468c3434a371a28f31e72117e32ccf579a95b9d45b9ae2dd5e2331313e6796ed7516e230da9a8944fa71)
(br 82
(br 168
(k 5 9 0x1072fa4a4ea468a3322daa5285226310f4fa5118630cbd9b91941dc689)
(br 160
(k 8 13 0x2120e18de457459b0a9aed5458c9444287bdd58564596464af839041868f1f6a6a163615ec7236638f64ed0abb2f60e20ea1de49b8bb8dd846ba3623d1b53eeaae8afa2c659620e8526e23e0e174ea4650a290f70731bb0989235434def235f755749d963aed84759c7458c9f44592e21cea4650a415b98423535bcaaa2ddb5c29795d424e146224e31c951d632cb1868f0ee8ca141ed765ec1c1f63249e6e23e8651e0eb7309b5107baabaa6e4493d54b7a53852882176b75574838c7aee4424e1483d548259)
(k 8 14 0x1acaea145e9176991a890d49791a95097d3d458b9192332f4d6264d56344c6197b4f2bf458ddc42bd965ba0e20f474f6fa45c8bd1d35ce87d516ea45ce322e71a1c638bc46a2f3710a4111b428d479a574216f1729ea2c6c8392b13b88e49e841b190e32e272918e5d50a232851a8a3dc479ca4516e3792fa3ef13490d7ba92730efa30d7da2c64fa36a85085aaca48211a61a5ecb10739956f31968f4a8c2df46b8fb7529e3ed14aa945308c73e904478cb1a91b3e8354a8b323db55141d2aea28d47b9e695108cb18de4d221452507c4a528f0de31d1e951a64692a24e83887120c4d3791851ca525d4691888b2141bc8f5ba4e8c9a67328894cbd3f1bc827d2c8a311d249560f6a739aec4dede9991b14f37bc9275bc73c6537d88e745cfac30ee9b818de42a9847d3988b47abc9b91e585b18daf51321)))
(k 8 15 0x28e82a89441695d2334fbea5253f0248c2d4a63a44e8a22e28e8a3930329b0857a3c95a4c9b0f7a7a6661a8e425c51350d37a89c421d4e2bc57961a0add3626eb74b984146a8964a2136b71619ba26f318e2dcc74b8f353c1cc208b15f454756e9b27c90832188311268a4de3aa338a34bc9511a4a22dc9196e9b20e9f09b25eeb30cfa22d514863aa3388b09613e8d38126e38a831d30a141c6beaaad49f449c74798e347d1479d66421c6a289)))))))))),
    (br 152
(br 96
(br 88
(br 84
(k 8 12 0x599e44d85fa6d024cc4dc5c7917675a073a2469b3ac7dabc75a834dc08eb1f68f25c45cfb1bd5e43e063ee769b349947788f739e623e5e3bce7a1af47b966418eb2ccca10f733b86523cb3a785798541266b39588b2af1759499e757e8d15e126eb2c8fb1372925379308c6c749ba8355227450eb2c894d14c3650a8e722eeb252868e6f3332a989386a6e3ce8b4dc09331e6439365cd2b53dd7570b8d1d5f4311ea299930937bcd373a95)
(br 148
(k 7 13 0x5399ceb2fc1c4c91e56ea8a4c44d2a51d1a43c9264887cad134990f44dce25661c3c75d2c87cfe765ed847792b5ec75d9523618931de75b0e9e30c57bcc3ccad4e4368257d2721b5199d5ca08936191d7d8f353cbc4546d2467524648cbf14a34c7a8e91a555e3dd26738e748d7b43)
(k 8 13 0x13511ea1dbc4da875321f451f627e2e3ec50d765bc5dee39c7da9e53e2c53a4640e2f7524e86a6f5fa394522f578f91f594abc3461a876f54c77a87459994355ca5d4cd2d84a1d167a2dd2f50c6ba7a475ee3dd1f6113645d1e24ce75322e89d16d27909323ce22ed0249cf21ccaa1c453a044094fa1891106c395126450e3793687328c8ba3c4ed1fca88a7909b9da3e811d657a3e40c73166398a41a22aaf40d3b47f2a91328bb24d1f14f031179da3e49e061cd279512645e069da3f794a8778ef3ba3c758ef55ac247ea614e9ad45759bde4eac9)))
(br 83
(br 100
(k 6 9 0x3bc65a1c6590e2f4f2a92061cc824a4f23cc8b926fb40d364ec9bc0d0e9519a3aa8495a0623ec37d87795cc34bde691)
(br 94
(k 6 11 0x2148111510e594290320677a1d03190ef0a461428eb40ca45b9034eef2206818c93daca5261881758810fead2850e7909bbc90e3ae6ea9)
(br 58
(k 8 13 0xcd11eb724c55b0c2de821dd271feb20bc79a4e871c849adcc21f6ab11649bcc39a6a3fb9d0239c8b956ef1fd3513d61957274891758479a674f1d73d0eb585475b9572b1ce4f9dd42b90439644998556478eb1142da1c43872615c8f335c5ca6eeb1372c8a35c8a332a1d020deab30c5d682268aa111d68105b21dce4f5860df33558e421dce61956194895927c931228123c7996f374ac648c80e503193bc7f439261729f1d693799331d647ed632eb26f4d49361868824ab90f9dd64a1dc449ac28123c7dab28ccdd6e7905bae472126b93091f22a8ca6a9310f5e4615ba14f2115794dc32a1eeb35c475e687408185865b92639127619e52b29)
(br 64
(k 8 12 0x87afc40eb29a9154f499a3f295f894a6c8765a7c35c87bac8a17cd7bca421d64522e5c9af79485374f88b93d8191595c64519fcef0baa943b9c90a6640d33476ce2f9169d8ef22d3b2ea8aa3b592c8f71cf150726d1d61850e832824549b22af23de4226d1552e6f3306143a6f1d8c93324eeb21e52ab08521e3b9269da6c43e3a87798ab10ef39588ba3b3316999d953b26ee71ce4ae667721e4ad3345cf255a4dd62563bbacd727649a6df6b7)
(k 8 15 0x164328871c86d308290529f21c4990e619483396e1bd264393c4d9dc26cee615c88b16e8aa1c55a4cb2850c216e390e65b9863227b192ca543985f21d6e07243adc8796e79a4c32a7d0aa919555a6e22e8fa4f65063619561cd1f4fcf572266c3161acb124cd3da0aac758f7558b379a4ca3a2a9e9729f8ca442e6522ed350fe328e6e74f894b9d2623a136b33d4cd3707265266319cd8620c4cee2136b294a4c871363ae6e4cd0f94a1415c73499164290ea95b9e412799aacc31334dadc61a1c476b251c87949042ad6e2ae5226cc321c932de32611564ce3224eb259428eb21c9f172b7548b31264b84a30cc294974439944d9153bdce5c4c4c55374348f5ba1494820b9d0e4f8614dd6ea93c83dd6e438f3166b23c952851b54245)))))
(br 73
(br 148
(k 7 10 0x61c3c39df689846b0c759868b87d8432e1e50465ccdee4ad3330dd64ac99c4dcf5722a9192b998abcad33739339f854ccc8b8790f0de689f73f8fbcc3ecafccc4f9f7237b9714aca2c4dce44d236bd0c798759be9e3dda252d457d91f43d872f)
(br 153
(k 7 15 0x2a2e73ac349524d863bdc44ceb2450253cc754d6faca82e78c87dbdce75b88fae473d4c73b1d0daf881aad0d31ea35715e51cb7cc831a7ebf43e1a4fce75591f52e8af32268b9ee878a7c0cf33df1616e8bd955186889b9d0fb78c5a4289adee712173c5d5617717a2d0c8989ea2e87a6c8bd0c10a7928475b890245e82b75c88f91739cb730de4cccf5515498d5bc73aac73b1eb254d0d515934d)
(k 8 15 0x1ce64cac8e92f8cd048caa66da063ad3613babc8d7e0e7559b75751656a189b65c5c8c8b37993e48d6ed10a9b282a6569dd5d4b8e8ab136b74fc66d162e5bc5ba149790857ade46fb12b137438b92ba084daddf627c61cfd2f0a98ba32e7ad8b74648c9845162e91a43791a223e065a68a9fd944091e75a384d9ef5752c192a12de2f3f0b93262e8c92f91d167a3248b30ea2bb1f67389b54d022dc5513ead09dbed6e61a147d89f618fb5b9d57222f5946451a1f6f2265b986b922f534787da56e713f585f6f71cf2f16ea18b654cfe90923175591743d1363c54518cd2a68a15345399451e6618fb5bd5c3ed6e3ed872f1ee485455ba6b4d5c85fb6c57a072f32c549934d478a2cbd575358f1f)))
(br 58
(br 93
(k 7 12 0xc312e0b230aad1e2dd3e85246459335192e23c11999a2e772a8feb94fa042bd1e1868f328820e4c223cc35a4d225cf210515594309a33594a346d9022dd1e5e42bcd130d41b6acb193266e2663473b1d26668a836524f3d94a540ef45cd2abac9924d4db27d72a1)
(k 8 13 0xa3284ab24249d5791bec93a067d8cd49d0337ccc4794255893aad731714611f212e7237d88ca06a5d5d4d9988127c972862e4516e22e8f25d562dd42611665bb440df195595712b195bd046d851ae5295b8af45d920cdbc9e465c64b78fb638fb9bb2459947291b6518fb50ae4ff1f11e519420b2ab0c32ac73b9186a991e1855741122818c961083652c33511e851ae811860e55e959492916e85204a1092c68f78c8ab34ec45790a1652a40943791e62bcd341ac86d9029f1f63ed6e61a8c6d8ef50522ab041bed6e3bd56a15c8429024a943b118e50de59315))
(br 93
(br 153
(k 7 12 0x17e26d6e26e8e27d29137519b8e73bcaf11abfb584dcdc45ae50d23345ba85caa4bfbfbcc5f93e24e8f2aea624e8f2aede13d408f250a7d726355186861992ef39e521566dafcaf1e66da7c5f996e72e6618f34dade6f571e6778c92acdb5f9191e7273bd6e2fc81c65217394517ee78bd0c8b9ce26d3d103a911757a264dde5522ad7231ab920737ac89bacbb123ea2de5934d)
(br 160
(k 7 12 0x4748e90a50ae423f7926a2a16e4db28db308a327cab136b74097b192aeba9574ee2a5848ad5e2e1a53d8ed648f85b8e6ca4351924e8fde565308b915f5315f378a84fae436eaea5d4c8caae7aa926e4ee2aa592f9f9572af655564e3cc6dc7e8b29)
(k 8 13 0x13523493a04ab25679adc3cd9248d7a2e450bdce717a46abd56152af2e493a6d3e2848f3344355250c8394abcd712794a6d6efb1de57c8abbc90b9c2aeaeb4c0ed62ac8f9ce9f12a1e5366baddf68b09f2b4f20d28f26c9f429150ef479e4137b91c88facc6447a6aaca472946877a3ec910d5663239d5948e528d4ab0c5c9360a4aba8b95346b68f8b927f953468e152a3d153f30953534ab8a12f68b5b2af1f1452f51a3253ea9d1ef22dd4328f03163a3c9c39ca1af6b68fa8f452ae5ecfeca54cb0973211727f1862aea6b0d5e2a2068ad5c4789f22cb728557272c2d49425bcfc5a4d240943b88a964d167b17)))
(br 63
(k 8 15 0x142db0db2e49b548a12dc9f66a4e32c4f936a949ccd3789b252a6aacc3330db10b1929b1d378ab2dd0d474c3412529584d54642485512a7578e8a12bd5791becd10b77d93626db64ad232a76126673d352f55c5c53cb9958af146792e5f639c95ccc99c4c8ba6689b6c2ad525c8c764822a4264dbd6126753acbeeae3ec999277dd5c879f76b658c312b5598645db6af1debd21ecba18ef97881266648834cd5640d4c4ccbf659ce30d0a234ad2149557ca5e71514648cf72531345db636df63dcfb1ce7ddad96324811cc39d4c338651cc8716eaf5497f290ce5497f37799631f6f7978c31b6b9099aa3456daa4268299e8c730ea2bcb269b1f)
(k 8 14 0x206db286b725e9daaca9a7623e87411363cd6ed11024693e2459228d2350d6e16e85172912848d55becb29922fefe2fc9fdd4de6889f146a91061bcef2d95ecd40c779f74bab8a9956a92e490d6448b269a32c8cb6cb7a1ccc758af6d93e6488cd4cabc8d3355c5c4d91a26d3e13e54abd923bca9558853342eabc42a6d6e2469f11f7991f28cb3919f6b7688a92ac8fadc508af4f91910aa9558855b9bc79b46822dc9f1466f17ed113b8189b40d523bcb716caf668efa5d5c2dd722bc9eaad5254537ac89164d345789b2bd6e6dd0e666b1524387723c9715a4b9427b1438c9528d172876d8db142eb266579339d9429b102284973ca5254bed6e2844d85d54bec9388d8c9579488d3ad53412aea29658c88d3ad53170bf4d9425b6aea6ccd5661)))))))
(br 86
(br 80
(k 7 11 0xf31a43493e5b8e62ec692351e13647b3c9f2de6ea923e38e1e14b4554647490d20f31748ef224561206ca0b73c953a5267999e8a9a8d646786bc5e4e35cf38f8b750e4619b1f133a1c5417745545a2a7a6723a4ac46790e759176b82b9854a2dc51162691e67922c97d3d33a48491e467a6b791c751102d8c5433d3334a76b321)
(br 84
(br 148
(k 8 13 0x1b65babccd19e91a269b1ce7b99a5790f1c6af5bd5c7390a4ccd2a48852d269c6869205715273a55c8caf7330af8fa1f3f29e9fc9c898af388d346d46ca13f0f19a4cd5eb721ea5e2429e1ed32cea4d445b93eb3aa727aa91f43d3f1638fa7f7b19a91b4c5cc649194fc0a935119e47ece9fc9e8a2349f22cfb3444995e4da9e6af327e959374cdee7d83fabcf73ece793a4633e27430af68a8219eaf539f72f)
(k 8 14 0x7dc7ca28bf3da824fc5d271ef2323e489651c8a724c7bc3d2344cc21ee811a62a08ab727d3af31b6126db39c8fadcc21a6b7282db4e90f39e7b4d07b24db644dce38d7a29d3e45d0f48d6f4317a7393e3ad6f2f0b97384895ee31c7530c2a8a7b4508ba6caf3d8f73790f37678cb4f82eabc7190ab921e79a1d6ed11b63ae6e274458c25acb9b293a4cd59a8d4c5c8cf30830a06a22dc814ed14b88b7308a9a0559a893b37798cf06159535a98cfa289f9bbcc75a6eb7ab93f48d1319e9d171cc8dbb7ae4ac951b29519ed4c2af65308f78a93a59559a8cdc274d22ecb2cf5512750345a1873ae5534de5f19))
(br 88
(br 164
(k 7 11 0xec8fadd2321eeb14abf12294a4c498bf918f31d70f1d69bc8d6f570bf819ee3ccf7909511374a586a7206d187887b0c46b46472f27e7b9333de42484b922c5c9c6a8acac3276d125733878d191d0c8186bd5c3bcce3e266e34de1e23e7ba9d3321f4f09245346434d)
(br 148
(k 5 8 0x256d339cf738c528b734d5149bcc87945296be9396e44c5d926a32f0fb7b8e789a4743)
(br 60
(k 7 11 0x4b0eeb711e6f48ca50e75ec8e23d03399ef990972b907b926a38d6e9191f39f321ce5720f72d108b5b94a34cf350f3215c83dce5430cb723f5f978d33cc69adeae0e30f44e860e35bd5c6991b2f1cf4368da43b9ce79820677b7c7c8186f93953aba67171a69dc8e9a35d3b39cbd2a67397b270d75ec8467c8e8779)
(k 8 13 0x51ca5698bf504d19acbc719799089d879538a8e789d0c47da6938d31a6970e238e3e9d10224d3af35b834cc2666420f51f1dc32810d325cc2909c4308d73b8d351d138f8b79da7469a7638e3e73a8291a69950d729da638d6e9395c4e89729da62f64e5ba0c309211771f55ce72f7326556b4d43baded35f9784d97645d0f4598487da45d97a9dc841171743d13b487f25cc24ee42711ce81a76a51ae91917b291544d21aba064547bda4bac86769d2ca5e84dcc89d9ce5720f7245d0fca8d7a0a4686b9))))
(br 92
(br 151
(k 7 13 0x40c545bd9448a745391729d7a215564f87bcf529528f738cfb5b95c8f8f7b286f30cab2de2a2ac30b0c5db4471daca2d3c8ad067a23ec327d3a21e611e6528323e8a8b74f68a3de3245461a743aeaf3dcc834a74a2cf47bd96d243cb5da6535f07da2e930c291a14915e9ce4f8e31c69d5babc5291f4ea5349)
(br 161
(k 8 14 0xf751d3b5049dd354514d4cd7627f1743dc66126640d472aebb3dc30a8aa6cce2e43cbb3de4e3dc7baee47790db499418194127e764ec911c4a226aa0aa6811ae910fe790a2a09c57a30cd3151ae7b8bd939279b89fb8cbb3dc71cce2e16f4994f332ec5bbde3230cbb898f791d948b8d740caf27e938a881a1e852321916d4d5389f88b99c5d2343dc639cd77b89330ca55dcf445db61ae935253b6193e48d4148431126515ba741fcf78a8e7a28fbb48bd39cf329)
(k 8 15 0x378a3a4d5e53c7d0f24629c9387a6c998bd27c4eafc5fa4e3e14e5dccdce17ea72766f191262eca74dd3f5f89f879cf350bb6c4a275842a9c9dacc9c69887b4d0a30cfe14743dd6739f691a147da667149842c5d2312f1f71848d0a48caf6539c9f7b85724c7b484311a657a7643c71499453a3444dd0aa738c4b8e742a4c504c2188870c29328a75e6b70a796f1f2f733d892768933126822dc2468a93e2549b2836e8a93a9699c7c5dc8c49c3ef247d8921e99b0c8fb9d41127dc90fc4e342ddee16ef7c4a93650f7b797e52d2638c38cce2e878f7516477930842b9d412661c5b1a28a5ccde42de8a9991f93d9499899b4c7bc9e3e89a1f8d1c8998f643d264cd8661093308c430da60e34cd0f21a92a3c7d6e27caf939444cd86694e8ab9ce57a3f2752c69873d7d870f24e39d6dac95747ce7cccce7b4d)))
(br 164
(k 6 8 0x1bca5186b2a2a512a250cba9128a234a516e4294a4930ca4998c791a3e8a90f11f488b545b2945949a4469366685d98723bc91f48eca2de2a79)
(br 148
(k 7 12 0x4f5595549785be26864f6c2aa88150d3d554a1c5545d88f34f479aaf55cc924a1a1e9fa7a0cf0faa8b758ca1ec434dc555196a1de68a47d714f45be1f55cc849d9571127558a984898cb55c69cbd433490f12646c4c42a94b3690725bc67197432491531f651564294a4909bca919c6864c233442a3448eaac6a94b351)
(k 8 12 0x49d0315640d025bd5c5da9e2edb12891349bcc49d3f739ee79cbc67893d96a640e6e24473a068b430c23cd43bc87bcbd438a8cfb294364d3b9e9470db7914348d949aa87151e629519978aba1cf6d2690c3634c223e2a1025bd5d2f50eca54cc79e871c54136e22e8d250cb740d94408cf34cf6d25c48d1a433881a1873d0d575362e9b16e872e227d02cdbc9e47993ba18798c8d238d572c8e7a6833eeaa69271c9e6f210249ec24cd3fd29470cf40ccd3fba9e4911ee8ca2687da6ca0e49f8cf54ce327f61c69e4912267b94387da4898c787e667a32c5b99f2327f130f740c66a359)))))))
(br 101
(br 84
(br 140
(k 7 11 0x7bccd275141e54594d94344d31516e2deca0d68a610c22be2a408f21a55152824d1e53984b8b3315282594c2494682cc5c4da2c614edd46787f514679264ea2e9e334a52f49d99a2e47c37d3ca2ada55ed3331539e93b17206b6d07620d315184a514a9dba9c4998bb27cc90be8baddd65d5291169d1263df633d5287bd5c4e8be44ec68accc4f9fc4fbad5e2fcf71c71729d3685)
(br 148
(k 8 13 0x17b49c87a6a93dfc4de6643cd34d5276890f34d27a7d5c4761e69abe9a90d93dac9b9ce2cdee93d0ca790f68cbc4589b1e46a29e25c6a1696cfa3ad2a23487984879a487965a22bc599e4952884f956228d2529f4950a53ed1a4e92a5105b3e91d2ad2a114fb4693a6124e249194f506fe3ac8b2a27d2a33323f41ab8939fc8ea5545a194f49c87cdc71c7ed6454fb978cf09d87a2a8e89b458eb43d4537d3cfb2863dd27ab90fb5ccf3a2bcfb1ee2961e27e4624e3b4f23b41c49c47b94e266f73ace7a78f744ce768a8253c8790f99ec4d30af3f957512a72706f3ed41389a389798679154773a698b7c4abe1fea30f0af26de67d9d727b59331c73739cf715e9ec9e8643ca52ae87abceb49e5e85)
(k 8 13 0x1c9f4a50a79f5423dc395441a4413e91740a748ba96ea4912a0bb34c553d208a240974718f73e8e326e71974958a89b9c62529f1526f751c789a891754c71d167a712a64be6e8995e22d362ca491c9373ec8eb6a394547ba6f75626a25e4ab0e250e267a45c2c92a51284814ea148fa7a26d1d54c9f04a4ea2c4d9be664cc6fa7881179aba569d8b94f4d0f70e551648615454a24f532ac87b8cb1a76a0aa30d11771a6e1c715cc8af0e4615461b75133a995643cf371871c5732137651861b9d2e81cd941c89ba0c54c4d441c984648c91d8cf378cf4f54a1ee2acfe9b09f86a2c39aea3ea3cba690a5c4a54922bc64a6c7b8e354d9246a2b510b716ea57190338ea73d429992541ca8b6503f9c669c6b12a4835254498f24a976f2611573d0ba42d469ad1)))
(br 80
(k 8 12 0xb72143a8d216e853cd648f869ba84942a9b4914a1a8e2428491568513b4d1764e8f7c49754546aa69a40d6f28a93a79ac94f14a4e86b750a21c94fbca2a3c93a85536932110a1c4e6529177591515e189c49393a9e8e3610ea4ed348a8f72764e85c09a509f8d0945d92a428e4bdcf45ba744dc54d28d13ef1a38d8d23f651c83deca7d128b74e89b8aec4923444dc54c4936a68fb42a76422bc68a9e4d9c6850ab3e8e22ad0b892d64de9e2ddc61f489a15a22153775176428b78ea262761f611a25392199d36a2c9)
(br 100
(k 8 12 0x38ca440cfe53926c3147131664f946eb2a233d0a4592e3dca727cfe871e633d1529e4e2dca329e1e2ee2e9b08b8f5364a4713e89f13e7d21c28ce240a6d0abd11d30e9e1ce662433745c7b9465792e71a197514f28b174b9c66a2af7551495a06a2e043dedaa2ac2bad45218c88522c4392e4a516f71f6bb12a3ca9e4e43c4b9467127a794da94a296555438ecb5128845c6457cd447906311163e94481ba87d1d47db3a5116e7da04208872427d288c33c8b740886c255418e4e256321f4955b8af3f9445576245cfbba8c481428c09a4810af319362116e26cb7ab933c18f695a169a9d)
(k 7 12 0xbb21eb086142ca41850a790e3ba8e742c64b4975536a2136754f49e97590d64d21c6691c6ce97422cea1245dbcaa3752a25447b986da204699ea163243c7b834bdc938921f6121e34d5147d23aaa7a8594849206949a692a50a216c870bb8921e3dc9361214428a524944596c242a06523dc49102858c82ee244fa154d348bb30cf295))))
(br 91
(br 166
(br 100
(k 8 14 0x81214c491fa89524850a40a7499b1aba826cea4aac41ecc3b5aaa1d48547a764213b2112b0f1f74b23e57c9f02274cd2bd52242fb4cc2153a4ab0ea22917209b24ac4a13a89b4a8f7142754f490d450ad1186255271c6645a9526eb33516ca24e509348794275c691f1f63eeaef743c8f903452464f987334e875a5490a3e9d2a6a3b112343eae48e4ea59230a9526468bccd4b1eeabc9eea21f572473352d27c6858c8c58c5c6695f1fa289dc8d2747ea379)
(br 84
(k 6 9 0x11f29c39274428e339cc238e7a4eafc1854e47d334e9c6d30e310ab92be66a2a4ed11ee8791739cafa2a4e17e490ee9d256ca31b332563ae2f45ce89b8cd2be3e95cce92b1)
(k 8 16 0x3ad5719b331432723f450ea469424ab4438c2e8f25053a930c2c693a9ea14a1ab8cd21499a755e4cdce14275092b110250e3487b166da973d302b892ba0a763e25e4eb8c4fc7cb79a21a28522f6f246cdabbdc34d4e61c3c589ee30e3f270c32ac40965b8e950a5ec8fdc48fd54a0a7b6d596de47c9d9391f31c6897f6f22f3766ccc668529871a176ca5053a47c8fccd6345dc8719a2852776f23ecd21a45edf0f2467ba3f2721e8fd2c5c4b13c94a508b8d3d2b2fd3a275ee12f1f45dc745c492323e47d37abc3c8f89d91d1491d2cb799a5ee465be3e30ccd8bccc7394e4ea3e7bc9ef2b91511e5a210a53ccc206f2474eaf731ae31a33d06250a7573592562df1f3de1e9088f9847929430a429d9991f1f7215091f2df0f186869475c84bb0dc7210e32fe3e9596f90ccd62176b1162f72de918cd8fccda349)))
(br 151
(br 84
(k 7 12 0xa521e3b88fe75651ee87d255e738e333d421f45fa328d29464a76ea4904995f65525a23ec71b44b9308fb5155521e938513444a3dd271cd94b28eb2beaab4c54718e35ca3261ce8f724e6126f15546ea5d0e73e90d515277d8fb5a45ee2469dd6821f671b4e2e711c6738bf7588eb24cf7b8f79fa1e48e4e85)
(br 80
(k 6 8 0x13f21c9ea2e5969eeb1467597328d437dabc45f622164250517639155e8fb6bae4688a7a8249ba9513250b49)
(k 8 15 0x1191296190e43d1957a54ba8f74291f94a92a512e538f747cea0618fd1527b28490c3611c62a0c5459488aa8c38cfb43a9c51a7c499ee973c93529f751264f9c4759f627dc761408eb17ab322aab1d63bdc6345eea323c759ee971f6879ee93a9d0a47c4298ef75291f2bc2885757e3e9d95e710fb57d848a8e3908621d661186713a8e35254a854eae4b287747d021f47747cf243cab1ee7da8c8f25d0a38c93bed7a3ac49a1c429297db0d2a1d6af21e2433b2bc43611233bd865ccaf8b8f749df6854eb245189a3ecee38cb93255e739450923df123dce3516d2b9092c9186a088f21e792946b49ba8c328adc8d330c451c741b4ae42bd0d619f634c8fb0f3b291f6c9388f74ece711d454c239ea2b48c339cf3291d657b243ed264f6763ed5e73ae6c2b1)))
(br 161
(br 88
(k 7 12 0xc9594a8a1f4922b3b1aea124ee72764349a30c94abd3b39eca509c44864687a2e9d94273871acab90f7456caa2ca466b24bcaa48ada4e39d1c673ad2274a139c1aabcb4ced72274b2ad2a8abc7bced92475524dc87cad23a4dd4509ce39ed21eea8abd3b6492b49e5245ca10e23aabce74ed7361)
(br 80
(k 6 9 0x678d712485ac9e471a674905d8e342a6cf2a4952d10af4f5aeb91f626f1549d23b292326ceb3d8852bc99bad3e48cef33cb0bae3ac9)
(br 100
(k 7 12 0x3ec9b30c8aa7487a3aa924eb91f65c8570e3baccc7dd7d3a54d5c618c3b98f748d0fb2a4c2469d1333ec6268ae4a942d247b8f7499173dd0b3b10a11e492153a1f67d20c38a3d52af15e548f222d173ed0abd)
(k 8 15 0x3dc87dbd4b2c2454e22ed5c77a663dd338ba47651332ed247b92ee724e584718a9c6bd22e3de1f3b1a67b9c61ecd74eabca4a3a30d15ac8bdb88e31863923271dc54109b2ad7e7517e7b9c65d1ce7b9c6a521e3f9c6bd308bf1c6619ae75282a5126bd388f71ef1938c8cec47bd844654e7b897719748aaf4a518822a6ea714f152caf722ee340a143c8f34544bbdce30ba25dce9d9e42ea04b890f6c5619e8614a4186669fa4f654f4ba3dc79a9caf3a8e31f69728d02855c9191eee75253b2bd4a2567bc552328b491ef191e52ad123a1e67ba4f29b28931c90f233653084dc7994903655a62a2bce70e76885b2e4c25dc48bd1ce20d5e9dc6457b46ea16566a4c8c99eaf1c68c92794af4e22fc6797a7d23a9ea94af0455f8e240ae42469dbacb92957f1913d528fb57b450aa9))))
(br 171
(br 88
(k 8 14 0x11743c5fb2a1e67de547e28cd73b8b926c7ca28f7436563de4687a4e8babc9490f3b95f3b1aea1256e723e6495247ca9cc8a11948baca79302a8b24a9bc865b491521e75953235069223cc92a45bceb45cf26488d54de44cd3a328ea2e4f254e6569115a38bf91a834924dd4ca83222f4f3dd2330ad245ca2de5693c849a3e91b0e5223d0d648a517e15595522466122f2122e71da4718cd596f21cf6f38ed2790f2b4b245bc9761a67291d67da2e99aa73a454a93248fa4245cf2648e754de48ada6ea7126e4ee2e3ded245469c5d275c8759c55dc5c87a42b4cad27648eb30c9db4d3718686a2b2b49e5361)
(br 80
(k 7 12 0x26ca910b5909242d243dcfa23f65475f647e8248d1d8b851a1666184715857a24d1f6bae44394a6b8d7166b25d4c4a16924749f2f4d75cc8455936625611275c93657b287bbeca74ccf638d3e3ec7dccd233ae3ac9)
(br 84
(k 8 17 0x7d0e730aa2a51a2999274ceee10453a04d18e8bb4ddce1b71d39c68de4725a477a667b85187a4ea2ca44397239b28d311e71b4449ae4b8c64c236d3323c49aad3738e2a344bc8e493d4438e32611c715ba90d126919c6d112638da238d7261c49748f929999a623dc647440bac3acef3b11a64abca09031f39eea2347194194984b2a923292ad1c4924418d321d4e17eeb2bd1638cbd14a313e8a52f4d30ca22d7e69a05723cc7193749dd6bf34e3210e51205925549fd9464a4f5145471cf5a28513a8a8e39e97122b41bc8935c499d06d21fc7d1a68b50467cce524ccf328ceb24ed38c8eb38d9271)
(br 100
(k 7 10 0x3a9c45d5844991f4b9f4388ee8f9e4758f3498fb7b9657187b3ecfe850e226d1d408f23ad173ed0abd12629d862ec42bed36454f710a9375a54af9512bca22047b27c4fcec61abeea43c49b08719ecc327c2fce361a2e7d8c4799c64a85f5f8eb3ed1e512050a9d)
(br 104
(k 7 11 0xb3292ad370b2855848a89fba849abc7f2e8f7b085d40871d84491365d3c88ad6c7bdc47bc647b8c29487f9e97439de67da463ddc6811297ba2a7190f5395e7542ae48f9ee215c6ac8611c67bb124917471861b6a7a858c989584aaa165238cb9a4a94184523cce73dc923dc594a240a163217485a48b0a6cf295)
(k 8 17 0x49984510e330862a512e810a2739e4a4aca0b64591e524a23aa745163ea53088fa747911f1e4a2274c2751c693a96ea4906224d5e3f8e34b89752849936cd1c6d325271a5cf228c970c375409740fb4bc7d33498752567da4e2a24ccd2fdee1471513f498bf30e3e57a5dc63344922a7909f8aa4e7523ea54e9c48f9f638e2e879ce1e694c553d22e7dc7d3338e9e126c70e33a94abf7b93317e8e9d4bd1eea59187f2669338c4dbdcba554b4aabb91c7711ee8a9c759909333dcb2b8c3ed4615d3a7514671a46bd13aa5388878e461dc559233b123e719ee115264b897479749994e71af4959c6a51887997e6b97969a9c8bc7c959e7152466689363bdc34eca3db8d028523a1870f49e5224c3bb0cf38a8c345e7a0c741abe6dc5c8bcadc6256cd0a795afdef61))))))
(br 176
(k 5 10 0xf74fe5639e1e9ba4eb910f24e52455275cac4958fb5797ac91a25c992a1)
(br 56
(k 6 10 0x3dc51986e32567d87d27e6634d169313e499413a94a9d126335723c8cd30c5fca4759e73ab11164a6664a5f65076233c9d428b93ec58d0712a90b913657b296261b244cd92a1)
(k 8 15 0x61294811e42054ad10ea39c933acf2b132440aa44d972558792a66ea10fba491f24e55a55a2454289e48fa757219446d242bd2b65548b92bd3b64927505422bc71ae4c91a2649344e9a25c8c4669a21449f9d5722a53b64d94868755c9a254d2464a86ea491275494b47c69a9c4bbdc5792ee35c9921649514b8e97b51527b29ce4f93f49cab38d0d688af8caa44a4ccc75654991f7b89771ae44ab273a5d1494654a4dd2a3dce314e3ac27b892143cebad8bd5588aa42bf8c984504a72e94a43c90c64ead113a38f6218451bdce3146a72e97a528c43ddce2fcd38e933a0a05722bc2e4af650e3484314e89d4dd2ac3648a7204c9454324cf346fe59541476d6c4ca49395f51172528a2209029d548d10b92bb254285)))))))
(br 81
(br 161
(k 8 18 0x5f97689a4c1c51d4660695a4627cbb7b9cedb1c6a091636e66a512625f377183153af48a9c63be82a78d745a66ab25e89848a4cea45a7624d3387b0c5fa1e2edf633d162fd0f3de66618cf3dd4d53b244990224d0a468739ee67d94626928c9935119f3d2331548851232c31eec94a94922d0f24ce3166f752b443c93b949291c903525698a9291ee24b4414e5d64a4712234390737919f1510268d46ea43c571c73729c67bdc94a1ee7428bf1267d94724e66c91c6bd3890f16568d469aa91ae30dce1e43ca1f0315f3b39c48af467a763255e4cdce49ba89b1aefb1ee8b1cf3330c918d77da8245987892d25490f64dd4e239cbd0d189a3b791ee2f62a8e8d7898d130e1eb915ec922b29b0866abd3b39c459e467b247b9cea90e790a1e99d269ab1033492a6ac69233cbd3c8b12f57254867c3c6dabc57bdd92a1)
(br 151
(k 8 14 0xd34650d17b1522a6f1ee8a945454df4f17a69bec738ef5ea9c8aa7a455211fc8ac65353aa7687b0c2e8f24093d4291a524a8c65224a53d52840ca5194ab4430cfb1f6539a3513f87f1c66a22679b44c329e32c91355c8bda4992948f72763dd23759be9ea085291b610f3750f246d35a20eab924640cce7590f49a3cb792677618ef21e64a53611934d53ac42f5de2f66a0937515f90a1f4d216922be7f14f3564a843e8ab5259d2e87d2c551ba8bf3dd45a69374a467a533d428bf1c68a9eed1a78bb39cf77d90314315434bac66820e74897421d7a67a148199a86a3a87d354ea9)
(k 8 17 0xe327c4992b3794ebf14ec32f41273353c99a9e6f29d7e22d7a29d59295871918629d222fceb40a6c33553a789da094e29d87352668794e4eb4c95887a987f1ef53999f63dd0f4591f2bc9126d4e43c2757f1f61b245da7a32893127654a4fa09a5d5350224d0a2151a24cc9233511a68c91a64d9442cf52220494986cf23ee32525c966f724d4a4f48cca52ad11365e9753e91a2e5223883120468993651c9895647b8918fb2438885bac66a2283190dbceb623dd93532ac38ae62a53cfb1447bb4445a05890a89f4fb29c62295a22fd02851a65f9c652a90e7b599239d4a918c91df23288495854d30ccda2a8b102a73390f758791df4d116714984908d4594f4d1c552b11a2334d12c6923bd721fc87a6d9232552a1)))
(br 151
(br 71
(br 80
(k 5 8 0xa71dd4f4f47d8bb29cfb3f8e377b24a09a228249ba90fa68b942d243ad92a9)
(br 84
(k 7 12 0xb11bd2319b35252a50cac9115aba1e294bd288bf308c9488911f668ca45f98468ad315ce974689923e94a5e8b9185511a3152e8559a664bec47e3341193170c258a2aa8b44937515e698e33eceba785fe2430dd6828b9c48b94e688d13ad0f94852b44a7a8875c5cfb176d129e7a3253a852ae48e8aa79038b91fa094f4d)
(k 8 14 0x206631fcd32ca668c73aa1f610bb619dc24d1f61a2e3cd4f191277b8f38ad3c3ae2abf0de8b96b3acab2ed865ad4f3d1022bc4f8d23cd25221ef1910338ea34927b2952887ca5191e52a2ec819d4b4d953d4a5155cb443f8c338935ba9751d67ba9f611c4f2344bf1ef6115f4d13a23e9d2949229cbd3c8bd48e243ba4e1d687b928eaf9617793d27e6b695c8c32d7214350f1de48d0f24dd4476ae87d36921bca518630d5e7115e249723cd8652b12ae3dceb8c875abd1f1225e9747da2e539a34d1c6798c3759f6853f8852c71f13d7d8bb8991775d5c719a3492f5de3dcfb23e3ad62c345ce2c9)))
(k 8 15 0x2ac548fe9f244951495a6ca5d0b9d08b968c4958893b24b4d1eca466a37524e2527ba5c915cd84a299249d72a4d3438d29599525ca1424d7621556599ce47cb32ed2e47d3e34cc957bec5d839ac45dae54a13ab99a90325caf64b0ca29c69bb467d88aae5194a493b2421eb932529c39f635b0848b244b91952d2748ae4689f6a92e91f49d491a6a5a4eb91a668aa69a34cd1284689f6a942a9c58a76a59561cea72adee233574ec7baacfb22b4b5788fd1515698e71f4c31871948dd693d3c5c8a94545dc648aa324351954e85261995a62ab93466a22b610d38fdd68f41))
(br 80
(k 7 13 0xbb17627ca629cf62c51ee3192ab19e5c96248593371622e5766794968857ddc3dd0f3e8db652c59223c435934f3ed4117655a1ad1c49245d97a2f5623dcbb2f5723dc3dc3d0d64d8426749589499084eb357226c972bca70af999ec1d5c6b0a1a9b99c6794e8f64d342bd725490f152cf21aaf649c4678752cda25c8572ac55b8c5dcdc5d9de67d4d9285)
(br 88
(br 166
(k 7 12 0x1571557324f8d26673a1e66c932fdde2ecafa191f939470e31f69ae43894a22d3a33c57a2c5fb0cfb12657a9c5249c93a3f51bc89b14e8b25da2c917643d9e6991f33cd3a7871f3471de4699845f91467a2e665ae822945fa3a89e34a5dcda253aa447d2b9991f40c8fbdd0fab893172559c7c1266555ce4349)
(k 8 15 0xcf1166723ea7a1a8f19a23d167dc8c4795e2eda27d8cf2bd16c91526186720caf28b49459f6a505f524693297a1169b27c913a91f528931845c9929ba9c8b30c4d90dafa3ad123e9bd04ce1a47948c3ab243ca4c81294f617249e8e40a46649d434994919c6a52f51e1945487964d946494a690f24d26ea394b4911a4d8c251e82619a2325150eb494599c5f9f69189d6489b408b9529ec8f94145479818c95792148ca5a4a3c93751694a4795299215f2332493458c924df621a93a08af252908f254847ae529309f73312643d662bd9e69a2c25d4ac3ce9c440e4e45513476d24543ece2931a2454bd1a8e2811f693957b29eea7d1c3ba957251c4995f134ac81c9d92294879ef3b092a394aaf0bfa3b9c7da4e5361))
(br 84
(br 166
(k 6 8 0x50469de48ee34308e41cd944994a4fa745d91f23f8d1765f986f23533351527b2989566a2d111f68886ccca70e224896ca23f3329d3a1eea2c9)
(br 56
(k 7 13 0x4a44e9c67d19e9493a4a4e32769e8b0c24ebec2fd7233cbf94ccc349ce4a494b3c5fbdc6493ba89f4679665c97a8ba783b99266abcb293b94afca89c6bd1a64eae6667d84997f29a0ec4948cd325f619e5fca4c9a78bfa0e2464859b3cd31c6bf9485fca469e26a22fd3a85)
(br 66
(k 7 12 0x81122c913e2bd922fd56719731521ea084db3c27d4ebf2a6c98a90f34ccf8e8b93242ed9e4114487a4ed117e33ed664e742e5a389b28cf34c879de939a7b1626ab291c69b8bd144d105771a6e44d15a9b247da3a63c9f39d1dc68d3104d11f6ca104d11f6ab29d890dc4d44529a6678a9cccfb6492920857b24a22fd029d)
(k 8 16 0x33c87cccfb29c1f69e1fd4e999f6410b9d89445fa0487a6aaab445deb2476e243ed23ecd1bc8e4a78bf466f243e9243ee263513aa984289696893b3089dae4723dc4accc9988b1670f4ae349d8836921f4594d946493e21c82308a24093b116c92d319a995655dc715113689221ee91344c911f68de4724cc99a837952434a92d11334ed7f1930959a88e38add4878bf9aaaa605553097921b291c9298a8d10827d25479246ca3240dd33bcb1a688bf5063261172465c7151a2324f2488cf324fa5ed943e9a351ba8d421cba1a53a2fd4a19e289022feb3331ef4f19e4ed06322fc512f23919f65545a2344fb2069dddc4ecfb656488f13a8b2cafb17e5d85fa1cab29572610e70d264d94fa4ab4464a471249))))
(br 104
(k 8 14 0x4a126bb22cea9ea7ca70494f9f44f875176ea5150fb089fa6a043dd214996621c1ba4d4e85126a48f28d1ee2142e90a9359834a4649acc1a5ee49a7abf4f90317235534598cf819265d1ce8f10e598b25ca154e4cd56911ee998a6ccd1f399023dd1e233535167a25e524f49325c90a9cd35c9334a4e309f3fc7c2e50aa7619335590f1fc479297b94e8b0e3a891f3aa7a9159a947799e7b89152848e525867abb4f9192ed4e24d5695)
(br 100
(k 8 13 0x10f15e48cd37724e87d948fd4c26d7628b1f57bec4292225345554fb0d28bbb85cabcab17223c91579567d15e55a2cfbb293f067a455f27a9d3cbbaa6244a507bd4edaaa8afb2a176255d5f4ec57aa27d8cf45ddc4655e4d95765ba88fddc55d9493d4e9b3314514a7b28b5305748d95752e92b4dcb2c9d0fb0893a3e7b24f53a6a9c5d8fe47d3a22b3f4dd1f5f91f2961e0fe4191e9d5788f975611458fd354ec3)
(br 166
(k 6 12 0x2820a6ad95675c691fbc933b289327d3acd14e2429b50e66bf28e93a1e274a58fb4c34c512fe3e9e84edac429275d93aa556666c3)
(k 8 15 0xea911e45da0469a945d93e34d02454bd488f25294c8a89b5390f719ec4d8bb8ca3c30861d08cd94861b289f29c30a6cf22ec793a87325d4a136bb34c97408612d2751ef65488ace343094a29d593c90379136579a130d22750c28c8f24cd2748d96ea5d08b4f9223c89f4e8d35289d186510c33aa4712491a60c2bf2bcd399969334d3a79162769d6189325c9f19a79244a50d26193e52a77121a625d7e9319a4bb8c25d264f98652a7762710b32ed265584d89ba0933a790f2671953a4c7b9de26ca750423e668ad3e32ab1363daa67389b4ae9e4cd0f53a957e13b332453f47d0f2ac87a95a612c4e94e274ab29f1e6f10f189235914e2ecd349c6238a95862bc8aa321864ea75ea144749b97a69e1c87dad4e454bb6191349df63dc5fc551da092951d1d1ce8ea4f0f1a64f9865ec569f61)))))))))))))
(br 148
(br 96
(br 161
(br 172
(br 188
(k 7 11 0xf714f29e4e5d927a5bec49dce60ca757aaeef24230b7b2f75758e4e2465ebbd5fa5e94ab885a9cbd55e6613773a9cbd55e978d22639c89af4a7939133dcd72e6efabd142bdf66d93b7b9576b9732f5df15)
(br 104
(k 6 10 0x465855566644e8a334f30ff2b3ee7ee71665789dae4cd7982a616853353b2bd6ef710a30cb77d9ee2a28973c9c30d2344d5e3de76ef)
(br 76
(k 7 12 0x6bcac7b91d95e15554f43acd77b9271ceeb53927a28659cea724e3a3dc1d66c643ed13579ae7b93349d3f738e77784babca72ad451a4cdd892735c85e16a28915e48d556693f4ba969392732853a2a93abc7ba4cea39d2727af742ae49593f85a2652f1a2aeef3de2b61)
(k 8 16 0x26c8d2b459f32b49735a6fa2969fa8afb1de57ccc8e9af6b1dec3e0933b8a24a28b9df642696e2b909fa2b3330efa4fea31917b44ce655895e4c8b5f493921bef0571448e75c573551ceabaaa9a861d5eaf9b6fb30efa3be2a24e4dc8557cdb7d913a7df48cd974a52d151f73fc6d849991d7d88649d56898f79e933456aa3ec95df473c2cabc8c939ee4dd1373d54aba4f3d4492123b372caef44c95a4689a2b550f747527539873d5c835cbfb9e7ebd8f7b3e34bd93f24f67998e72ef7b59e9f7d8c9871ee93d3c93b0c908e79f927b1beec3b1115c2aaa49c515697d8d777e7439cd72c7372d69dbbe42b893ba8e15123ed2344d5514b90e15724fda530b5124e6596773ec63249c93becaba6ab2e94abc54abe36c395))))
(br 162
(k 8 15 0x47cd10f7448f768df49fad67458f6892b2af21bee248f8d746d1f44f6268da4ab9a25acd1b287bb44afb637dc484d6d4bee74b28f759f0473b46d233567594b5da47bdf6a3191f649c91b5c7b9871f44893a2c5c52b57bed3322635c3234b0ce211f95ec56911f4855b715c91b3ecef68d547d9862977d688fb5acc798fbe8892e6cbb116e2b4e2c7966d1c493f59c38afbc1226d1b4839d86711aeb58d753986890f353986b9346e33d16b4c91b539f65aca73ec8653e265598f7785ebbcab24f1b24e73c64b4c4ece53e6a2b6b2a76b5dec73a3689d9d35e08f723e9ab9c73bbda23dcd722691bbc6196f1fb892753cbb9a261c7c5ad2357bbe4379)
(br 92
(k 8 15 0x12722ad12c6c2ec4a796f55cc35acd1b2cf455e2b5523ec79b66761a1d70a42d1b9e88fd3d359088dd3d0d4d74b7123e3be2a49c8db9d1f9091f9a9273bcbd923b8e96ca55da59ede46b8f7ab9651875742889d5ca3579b244ca7d5cab9d74b31e6ba8f1b1d73fc690b1e4891577392657a648d895d3d1349a76579b27513773a7657b344652746eca46e7a85d28a7b9c5babd3b127739d6799ef3715eef029c28b1becd15acc3becae43610d71ee5db6e3658d1d99875adc99e3d6b36e963dcef8a91d5e44d99b551d6b894fbca14ad90d049ea3e9587bcec9dcbc6dae673aaf2b15f1f909773ac859d66cbde963ac436568fd3c27ab795aaf639f95726b7758c42cef53a5642eaf4f3066caaf13998ab296db2c6a79ae9dade3769)
(br 102
(k 7 10 0x169132b4c3439d54799995c490a2769ce88fbccef39eaad12d6b48e72273718653c7d2baa875da47b9b75186a24be98db4c647b895a76f7499273dd5e3cd96256d123693b0c9f9ee93d3d4173885a4ee724eeb25693bbc8694fd2aa2f742d84778690c66a3bd69be8e722b1324e3ce431faa9690dbbdc7ecb79)
(k 8 15 0x26ae73bc3eeaa11efb29ec2a093332cdba796f504779857bd4557283274567649c73cce26af2c239d2324d1a46cd1454939937d428af32477a35125cc77d3c8958b0c4369e4eef23eca7316531f74fb0933504a78c89999657becc3156a744bac9d96e227551f7615064e9b0d92bd625b9b62c5863ee9e162952054e124d945555a0b5cce96b31ebea25793448de343ed1268ae22fab1e658355ef321aa87110dcca24d124f79b295723fb1484c2b3a86a257915ed1b48931276d915c791fa3de4d1a09a45ba5e73a3e39ebeabb6239da23edb127ed1c48a7bed1f344999b785436e224e68e64d8b337d237719e93da09655f45797f0da892f28f1b1e6738e775879c9d3630b273ac49b9c29c9b93bcd5e26ca730d4f6bc846b8e75f64f510f35797e24efb46d136bc56c31d)))))
(br 151
(br 162
(k 6 10 0x2dc5bcac2de3e2bcb790bec3eea23ee4e39ebf131b18fbbc44d321d70b3bc4a97d2dd3241d48fb24e56b0ce22bca726485b0d122acb5a644c994ad5c9272b5a33d)
(br 92
(k 7 11 0x2ec46e322cd52434b342ca979a4c5f8893791949a7c5195e167333bc7f49dce990ea35cebb591f42d26c32267b9d655d3b77837d752193a16126449746521552ab0934288d8657d974f24aceb12642bed0228c7d91e8516647d3e519e4ea55c8da32c4d942bc97188eb4cd1bb2da47da3e3dd1f3ed26579610e7694542a751943dcce3dd0b3ed2675a1532b7)
(k 8 14 0x3bd99625a10932049b512ba68d047da27690939991f4195e1cf5d6157da8947a0ad3190d75bad2a0c34b398642e1a42ceb77a2630e6e11a5bb5ceb20caf7dd8475a1e8fa26242fb44e4e4351f4dd6e44d5244ddf5534255f62ccae226f4b56d5729fb11f6d110d5bdc6ca21eb7061bed6f21456c24fc7da3246d7c879617d87dd8532b7232267194caa6d259d61a8c7437857a3c9715e2e8de99b58eb1af0b4986524f5524f3dbe832d748fda458c34939df55ca8d15949eda63a692ba688a9208d74498d1ce7595249c312151a449335d10b698c859c54a0aaf0d2263be1b9514e435863bda20a431215337d24e59ace28daf5d29e53d8d86d96c21d74f4acad14e26752410ef6194e455336124e39ca754a2477b46aacd)))
(br 171
(br 134
(k 8 14 0x665710f39fa8f512d64fe664ce9f6910fa79a36150445ac23dda214eb13c8ab20479548f336d1266495a8e2de7f6123eb4ac2b2aab412c35131a2bcd1b28b7188d26d4c8db1337ba4eab132145069185149add0acd29ecc8d8e6521aa9895c6ba4ced21e74f3455d51d3fb091f16e6dc2e839513b1b693a2e9e2c33b4dd3f538eb26ea5de683811123c8b72a9a55c581296688b7999336931290d545b933412e8799ee77aac4fcef99a463acba2d25d4cadc4d9414cb6d0ab9)
(br 170
(k 7 13 0x2473729f1f226ef26a9b94f779a41cf211e70f48e6e57461cdc77cce2626a891ded11df6195879a24d1283798fb345e59a6195e6b9ee49cc36d8e71b74f312991aec389889d75679e86daa4b795889a3f79345df4523e3c849a04792689b1c5352d2a914e99a24792d2992e93749cef1ceaf9b68113630d566926e8f9741c9dec4a650a28273aa55f4d5273bd5ab9)
(br 143
(k 7 12 0x65b0c61d3c2ff125176257ca3b34a3ae7421ae619c46dae7035d085d3ebb7114f9fda4a2ae36515d6b8a2ae4c315da2a4eaf799df191b689a46d88d746479add262bcbb3bccb29edb549735c4f354d235dede464db5f9714dcbdd06ca172659b6a916e935bc91afc89cdd47aede4b497727f1915e36d867124e49cd379c086dabcd7126c3a289323635e16b71274598642d32a0b6d733d)
(br 107
(k 7 10 0x28cc344cac918ef6bd9561cdc389331315d276c395893a1ec39ba276115f30c99899133bcaed7e6f791464c84c9274547489d657a20d6e66c7799c9322693d6587191462c6d62e6f21276b2175d4590b28c87a4c42ef2835391b24f5d5ac8daa7796195d296aee848d88dd9d5dbce069e3de833d)
(br 71
(k 7 12 0x14f21693bac5163693b9c53dee7388cd4ca316e51c2d272323def3237590b87cdc999339bbbca3a9e36d8651d374c91926f5d1ceef99c4c4d61e939273ac75b0c49ae61630ca7bac7bae6365ad5d3be273d)
(k 8 14 0x133186891c479b4442cbeae6b2b2cdd1314655ade9f8ef5793f5f93317dacb035d5066e2bb6f4fee644cbfadc641e6aca3ad1576562be2761127ae90b61853b9d0b3dda24fed6a0cf4ae8fe57ab64ec99c9dde49d7e39cadcec93d1c4eebb3389963121acdf48a8d254eb25cd9477ae65f99a457025cd766e236692f65fd142de1e63e4f5924e9b8c377ae67b790bfacaba42ec2596f251485a6b5927761958ef1ce99ae668de487d8626226e70f34d95ef713661a26ef8c8f70ef5c936f323687a4c87b0e7a266f739ca290bac8cd23ae78cac32b0b779a463cd87373bc39cefa2a6e2a2e73be671312721e93ae4af79941b1aa63bc939730f61cf48f67))))))
(br 176
(br 172
(k 8 13 0x4ecaf36c6dcd4b757ca5abe9fa76fb1ceef10b112d1becac77927a3849df77d6547dd967e6566b152569ea262433744c87cf6f239c8ca7a8527abcb2a9522a8d21e95a2a29d1543c8224e855ca656639cef4653d44d1e1176b27a44e969fb0c5f696b7d3dae1ce9dcfd4b30b210f713256a3c55f7a50b2a8f0f456deb1985464fb44c366168c91977cdc7dd1c39cd7a794f7d9a32ba590b1b3372ca5f4619b765366172b4f5199fe344dd3b4f547878b5c3ec615e8ed4cbb90ba7cd4879f73b51cbc9a54ccf64e42c9ba56c98efa99e74f256c30e730e16fb9f873c2cb926f7922687e544fe164ae1f652571d10f95df69781)
(br 92
(k 8 15 0x12b15487cd51908ed10e34113e6c90b49bec2ae7628dce6529ecd093538db2269dbed3e39cdb47556750d744d2629ee74ed02ad09f7d98653d4e10ea70a353b9c779d84f974756c88ca9cfb3348c9f689a7a75499e47d893bec49df68115a32914939d5ce1947d974939d55e35c93bee7646cebb2a2439c37bad563ad861869b6d87dadc9da3aab126db408e72dc49d3cd15044996efb2e8e721661a9c7b9f677aacaf3aa14448ee1ac9fa9ca09fc897395e0ff1b43d2614e5b216aeb9c87abcca3351513f43dce44d5e49e747388224c338127e8dd94ea1b68999c3fdbc87a4c89965599f6aabad0a99)
(br 142
(k 7 12 0xe721e43ed6545272a35f7d9a243c4dbdc87b5e9f3b0a321fc98a88f908ebc0915ad92736ea626c90a3c6daccd7a7cdc9391b39e9e539277d9a3472f639c4edee73a8f4bc692bb4d042cf0b2beb7a5a1e5acb749f022cf4b43ed33d)
(br 102
(k 7 11 0x113236117478994b35ca0d565629e6ee71474de263cd6344e56af21e2ae8ea08db156999bb2c43e96a8a7e44d67132d72ce6a29642e7e93c34538f2568eb58acc4ad1ba7b5efa26e95baca3ae84dac6b4c3d13aacec53ca9c9c43c77c2d4f3f5061a1670b1970f9b8a5e948da365765)
(k 8 14 0x42c53bbd1944c909ee93bec8d9de42ca7869278ccfc44df7472268ccd47393b39f423ec619dcda0de5bbed5f3726e9da2a4df1ab4d045ba7a9a91b49d3b5389bbad3b44ed6133374ad3d44eba1d67bcdcb7cac43cf39b90b95ebc9a919299194d74a3650f9da78eb1ee55cad134f444ebab59866bc58f34f53b53c8790fc2adec31ce4c98713b382c5336b29646d6e9ab0c44d324a8f2264ea46d744d65643ca59cec39b8eb77d3dae2b41e91b2e8ca99226289d68527ea3a35f636449d630f3dc87d2c2bcca95cfe1a39c8db5c8691b196816b90b3ce4ea706d235ae4555e19d36fb0e6bd90f276791d69e5acb727e933250a26e6f24cb124ec94a8b70533546b0cab81)))))
(br 141
(br 158
(k 7 11 0x971270b26c6b9860a229d48c3388b12a6f226c7124e4da6a3ad53793495b5745392a54c649f971a797baeea45b9c483811ae35d3653d65938429047d9c4d15b94f224d154c7453a4e35c5bec4a242cb74994f4fdd6574d129d7e39d534510b5b9861d4ab208e730c4095242adc5baad0630c51a2db635c858e93b14f1f11fc091fb28d2751eeb7a148f99532b9)
(k 8 15 0x75afc3357f6714e6397eb327e39caa39d7239d9a8f13fb9ace5769ed727e3346d9aece53cbf31d0f59873add356b8bdd14afb347394bb2ae6ab2b0d26c98e66ca92fe8a2c4ae8db20e04690a239d2745618a70838115a693365fd15ae2a653ec6ad8a9c0d144997951d74a28a7bcd94938995b95355668af8b7a7986b4ae3450e7ce945d4d7456d7ba08c3ced946d88b30d0651ebf79186418c336ebf5533e9aaba24eca576f2aaa65731f27e1af4fae8d7b48b716e64d7e8a1376916f411865cd770a1274f28f5bbc91f24e6924eafd1449d0a56ae6aafb17b2f77d4647397f79a28a3b9d1f2fcc735ed2224a32fcc735eba5ec5f973351cf270b95fd7eab13))
(br 181
(k 8 12 0x43c3bf1eaa927598bdc9df6af24e7b9de5457e879334f5552ccfb5792b4cd3f43d276518658a2a2fe5643c87a14932bd4e2bcbfa0cec7b83fadca72be4e87b6453ac6a885bc74b3d3d639f95d60cae9b3413028e972a793a431f21e1fca723eaf4c95122c57d0457ccc47d5e59946996d84c8ab810af29e4f5921687d14438874a89b42c75923ec1fdf685a9c85b5c90c7c9b8695692b53c3d861d6899fc53a3d1f11e95a3f0f5e9332969acdc7b9f7471f6282fb5791e5fc9d56cb)
(br 196
(k 7 12 0x4f495a9f4523e9ecfca89559e94f9fdf4a88a7c9e82a585cc3d279e92b2b70d4f67e254aaa328d116b10ca3692a99a2adc52ca5d169e177454863e27b4f878fb16f0d4f67e9324ea5a7a9f91f4593b7d88fa7f8321faf4ae9e49c87d14cd1eeb94cc8ca28651ef834ae9e3dd3d4fc32d153249d3fa0b6c236bab88a7d163256c29d9f8fd3ef29e94f2e6ab35)
(br 191
(k 8 16 0x4dc93cf45766e52e7b79087a662612ec3242a71815754193aa3852bb799b8bf29f85958a710b5cb0d4134485a4f799eacc7ba4e1ee99a7cbf4fd0f9b8af898f74fe565155d50452e1ec39e887cdd2b21e43e4f3d59d9ca2a6e9392b4dd27c292728b4fbcbeca0acaa8b3626b4524f192b7794f6de604694770a4ed3f1028cd15522049f9cca0a8eb949c7ca793729f3fb295d2baa3cfcefa093b10a5493244b347d94f81a8c34899d649cd223e5fa9f791868923ed166913544efa28c32248ade4d1ac89b0f75be5c87976ef28b274d57355)
(k 8 14 0x47c9fdcc9aabb372565edf6575698fd3c44d667d9458fd6cb8945ac88fd16d2516ba4ad71b2d9c26e93d3d662c74549e3e3dcef53c7b9668fabecf191de2baa0cdd2b2574f598b8cdc89d3df621f5958d2744ca0d3ece2a2a39419fabc9fb0e3f8512751e263bca5df473cd55d5066e266efad889accbdbee9e153b7ac7452a6326cb272b6b1c863f7929eb18b9b790fa58bd9f6ccd64a58a7ace064e23eef2b327a291f3448fb0cfb9fcf47b933ae895cfeca3dd1f4fe8226ecd606a30d13b4f61e8f94f0eb668fbacadf2e53c8fa9ca2aedde3bcca99a4f6b3991f72123e53a83459394f2ba95b35590bab99a913352cd24e77d16a355)))))))))
(br 86
(br 84
(k 8 14 0xcf44cb90cca92b4bcc53aca5913e694cb343349bc9d137985bccd3f49e8643c79e457d4f479da599abd645b9ce10f1349d9f4517222d33898af1cf13a28b305d5bae449859c4d2767d15a2712d2ac83fc7e8a4ce2644d9a1a6f317f1b21e9b29f13173273221331f4def2cdc0a0489820d55491e71957873d0d3655c465e745c0865c4c89c644de16b21c62c93323f4930a6428a2499a059b51059d1465a6e4e1e7811e623ef38cd155e46d3f27e51a673b06dc7d197985e63ebf8da5f4513a3fa663ce8b275c91f144b28a22085163e77de581524c29913e6d893679a417b8d89f6bd7793c7d37bca059b41)
(br 88
(br 151
(k 7 11 0x1690d7908f3a9071a4cb76196b53d416bd143fa1e2ee8a8a9432dc5189469ae2b0a829db4830874519c6421bcfb4ccf2b913b1a293aaa9218549008554e7a19bc8fa26932df1247d61526a2cd0e627b455463e29e932a31fab96117651d46760c246aa34553c90cee92a5)
(br 161
(k 7 12 0x8ab0c8ab5c9dc4c1cc77aec8fd2d27618ef53c73a9c996b8bb35e274517a4ee2a62477cd471a2871c6d1313f128c34ec7ed230abe9121d161516765e8838f9c477cd6421871f39cbd3cae4ab9ae515ee3be9235c85bbe764ad13738b59a290aa2a0d54516f6a3de4a2d263ecd1ae35d13ab96912e7ba26572435f14e838f842e3f4558e922ec77d14f746c8dc9e76a5)
(k 8 14 0xcd0b751caaa94a2134b9204a548ede34d7f1f1a634c7628ab7294a2515232946922ae7b797f3b29e514cd2e56ea3a4614f451474f14e5fced4b490d3a28d32fcbb9d84cc7d9a4d8bb52a269310228ade5f93d44d26106a55bcbf19a938f90f4cd491ce4ec679cf45aa8a76bcac1a7451a6b92961f3d1e673cdc668d338cce4ac69934a7a4677b788b49c975f8c3334d749c7d6f570e74d6ceaa9666b8f7b18b7a78c35c4bdda56521634d265fafab294551e6b79216b291a5c66b49242106712368ab4d563e23ec3264d14cd4f8985bae4a57d8691ae44d14a50c3a28d22dd72529c4349721a54952cd67b1b)))
(br 76
(k 8 13 0x6046694b511958a94a31ccd11f66aca34d14a5a08c7334a5a89842244f44a61529c4658d7a08c718e8b52a0436802174690e91a22c348aee30d33995e459aca1915368b24094a47e8a32cd27f24935226a50e64ba2a5559a6910f296768996b4bc8fd0e8a0f6b39d186ac90f31f1366d96d223e6449bd859a50eb36527e47e8a52d26a2d126e49d7ab28c32bc93af62a1a48da3e8cd947793a32c54abd168230c710d634ce33fa04a2d046990218682f31f68ca6a3ece231d0247c39cc240c646998e6b9c6831bc086b97b1b45455d79ce8d22ad9a2ae2c8bb9d5944ad125e810498949ea76368ad06d2b9)
(br 92
(br 151
(k 7 11 0x30d4f3ec99dc4aba4e9fa674113a6884ed56834510a29ec2a0c545b8855282d73ba485ea26c37d6143a34461d047dd147dd84e321102b084553e422bc4869e85688ef4f683691867da2ab4871b88bd0a64279)
(br 161
(k 7 11 0x1612829fd5caf9fc89aaaa0ccca78c33f885688d7a0c545e9a34511b3891b23681b091310a57c7da246e83690c3388e72f440c5569b09e4585859d8db93869a284ee9260ec2b4df49de148f91f109a23bf2247c68df693450e94f49cd723f691ae9dd8442eaac2d0447cafbcae345389594ecbd1deaf1a2b8c7e6b21)
(k 8 14 0xc31876114a3ded2d110f9d9ce43c938fa0449cc2b4d047d86923f450e8a2c7ce22be6b2124e9ea6e3dd27359412c90f455691e521aa8bf504c358d1353c61c9e3e2054121e93877ccd270ff0fc6893a2847a062a610c3b096fb89e49594b8fda453e56294b5cd63e9bc856f571f624ca78ca6a004c33ece23ec81126619f671a08294e33d13b350db63871ab8ff65069106714667a10a3912671aa895d0571586cb8d2e239da26457955683450f6288d25ec54c222c850fb35ee23eec2713446b8815babf41b48e7294bd186710bd9a88b8ca04f234c61cd46bcac5bbee431b)))
(k 8 15 0x23c931143911e591265118928a14332931ca6a44c23cdd1f16f43a8a04a1861c682876b51eab2744f3253c8dc4ed24dc8d96bcc9248f95f21d48e71264fa1481669a43eede24e96544a19a4816690f5f53d1cc63d2ca4dbca887f34b344668697abe9e184a4a6b2123650def691eea1d467646cb4aa333899570a73083fd5cafcc94155e4355243611968f8f747eaa9ad464ea50bb288a544ede1b49b2951349887d2489a1ecbb58479cea49445299c679ce938d893a2628ec48f9e68de6c8f8af25cc247ea290a4c8f8e23dc92a8a436fab893e6c5da26930b78fa276f978a3126bb0d240b3493a6c4bd9615e3e9d91fa4a9428851388c3348f752abc7799f13a1d1479a86b890f0e91a3dc79c3ed20cfa197dab9a4939664232c528a5a1966a359)))))
(br 76
(br 88
(br 141
(k 8 14 0x28b5c6b89da16d7b58bdbe9bc539ee26dce931ae35e3aa28650fe755c8d766adca484bb5cd2a291366cd46b9277dc8c49a46699a23dd7a24d2321ed31aebd344618d725432b7a28c09462dd2e651a6751a65a5ae9d5c849e7c675ad4344d9b89186688d3d489d13a615c834d554125749669692fb498ef64c4b02135c9b0345476d2a0834b0c9aa8ad7474a283fc7ebab9a48e71aeb5c7ef21a46bc7434cbd30ad2b99ef146b97a4ec752f57250d13668959dc97a4c93af63b61)
(br 151
(k 8 12 0x43cd334423eaf61c754515e8fb348f8ea4eae48f91d5e9a21849d5c85b42cab66871b442ce3a38e8abd15e4eae434a3ecdb58d747c6468abd1c6d10cab90dacdbe9bc6997266889b473a2a2bd2e4cdb0d1c698d3618d7184328c2bd28643da69d5c869c7ca195313a287da3ed30ef619a66d10f51569d894fa8ac2bd2563a1dc8911e9d66a4c38d863eda66b8698ee57da47510e69a757243cef34ceb42d9a3228ecac7bc7c87cf68ab7)
(k 8 12 0x55cf71a70f14653c7c93a3eaf1a62acaf66d1c698af2759a93093abd9a1ad1f69c8c8f8ef578f7a38d3498ef919152f4311d699b348fc74899ef4551d0c699272bc93936d134e3a34d721d6751de8d1b59a24d3b22c61c2c8ea172b1864a93b3da289d09b1071f468931ae77368411dd6f3aceacd1860ff6f3acea25ccab90b98f8c3779ee6b9a675c7442de66b9ee7190b9e955246d795d16ae49ca723c9b0c23a8cab912b49d5e8fc7473895aa3951737b8fd1686b7)))
(br 160
(br 92
(k 8 12 0x14321438e36bd24e18f3d1ae698dde4bd90b9390d2f6675523ec2a1a49d1bb0d9431c9baf56e50e5f1512738e5e35cbdc7e3679d748f97a4ad6e275e64ae5f4510b4770a46e7a869851a4c2d94c2af4a28d2b28949e8d24f6ca9d389154fc8ac6c8aa373b58d4568985294c2d9450f0abcaf4cd0c71ca15036923e9e8c71444a25d3a6693d153a2c7cfb30ad26d5155754917ba7a4f3dc48d728e8f9cfbf15d8fa4e515ce8723e939cf8be29654dd1f49c6b8aeaa6d738d899e8b9b6ce330e3f1bab89d2156b15e77b4cbcb35e781)
(br 84
(k 7 11 0x10d15f912668ed24c0a8a3dd4b1914552a3a2956649ca5579c423f454756e2dd66d314ac8a326051da484795ea5474e2bd11f464aed256e434a72327d57b345b91d33459197793089399a8eadca2accaf6885bb2c5bb4c9ea3abd38e241a677ceca49a71d236eb49d6e49c938f38fb2d5e24e57b2cd35981891bc08fab72bd9bc5)
(k 8 13 0x18154430af2c0aa38d16e2deaf4511fb5885adeae49e5e35e375d0d75b985e28f32acd231c5bb0cfa1d6c4b035d6688dadccb3ce8a9d0eb2890249cc2a28c5a7a31cbcb0cc31b23632ebb57c0aa2a506b7b9c6538c08c5513895140af49f9958a93b49ebaa291b2371d3aaaaaba47ecb2703345cc865586579f446e76a533545b489799aa2d948530a3350b89a8b4452a369e915516aa5ad3750c8dd553d6891d294516dec08af9390a5120447ea211f55f03b123fc50e904aab1aa2b472242c8ab027d14bc291fcac748da96920e324f3d8da96c2d9)))
(br 168
(br 151
(k 7 12 0x186d1226d92a4b288fb0caf688ef43d1f6488fe148f97bd98cea453d4924f616491f6c849946c322a8722aaf688a7d25531d133c293f524bdbe885ae8852bc610625e9c59244c8fa05b243c87a15276894f24f19266e32aa428e2d11963dd7bd923f8954a9444e9e7191f6494349da22274f34487b8d53452ba5758d3094346555525a2227616491952552cd)
(br 161
(k 7 12 0x2154529465afaa4b3452af4a4a3aa291d5e8b76990d66aa4c89a5aca8a2dd9a0a86595ecd2950aa4b4489a3a47d4ad91565b8851c54a6153a5e8fb49c5ba92cd34c8eaf55232c61a24a2d247b94a8e9848f9128115e3dd4a71648f75651d295b2186a328a73b2c8aa4e436b24563a3dd4a3dd9aa2adda3b122a8e90b528f71eed166d84668cb2f4c2388d728a716c8ef22b1d1eecd2948fd15a389)
(k 8 14 0x43c9aa1b2726a93c7ca49498c9278ff64869b2525a38924e6c8b7294cd475a243d1d64d8446533778d18690d49d0f9b8d148ce336e3e4345ba1e739eed11ae42e3f4f1159ba3e8cb0c859ee4366e73ccd975719a698c38c94534b49689456c8cd23f19306429a161692d123e61b66fe47ca2c648f91fa4b44a2b66d613786a9229632b71336599aaf232c3ab92723e2dda26c9fc6c9a2ab266a4c64b3a7e73d147d94f6693f55549649498c8c2a9383664a76891f226a5475b37f21e4cd4977a3f6b23244eaa8686690ba2adca4a7ec38fd5f620a25299ac926e40b649399a8eb46c21f43eb343e8d338b644ef2a4ed4a8e91f668b73ed13a2b4712f3)))
(br 176
(br 104
(k 7 12 0x1e73f27b0f21aabc9d1b24e55e7e8de3439f2a215725ed27669438ec54598af3e9724bd9b5d10a57a4e24fa5ca9435253516e1d668af25e85528e38e8852bd270ef3dd6e5595ecd2167ba9493a2b1de492430f1a30c5bc5449f2b5d3e9132275d2178d52b648d90fa5913328ea4fc8acbd0a4fc7bced1352887b0c8dced131eea516eb93e9151ee9da279d2159b69)
(br 64
(k 7 13 0xc70fa9387d668cb8eadc3eaf435c7d4e91d5e87b956cb31c7baf54b190d32e90a24f1bd28858aaba1d59d23652d555765ebd07a3e97f2334b2e8c4cd23659d433ee5e85b494f43d2708a73885af4a51890a66c6c3abcf02137a7c2ce747485d0c499ce31d0a53d7b1b10b1ca3234e2a0e519aecbc4bbccc2b91565b97a31c2090b6badcbdac86badcbd3e88791b97adc97af54ad9)
(br 56
(k 8 14 0x46caf2f46badc32d3b19166c918629685b5cabc354322b375b97a1669d8c897186758d993adcbd2bd927d0611968de048dda5931d25e35c93e046997a79186ce8f218641c0a74638f75b98632a525e8ca2a216b722a24ebb2fce92f18f1b5e9270d78de9497c56ca5ed9327f6f49c4ee37a52af151865ed74478411e87f5e8af694ba24d4a611889fcecaf55c61b9c3ec7a128775291b3dcba24cc33e8c47990f55caf39e5f9d11597a3646d2f1eaf6d24ad3d4dcab95e619a6f313b4994735d7a73c6f02b9)
(k 8 11 0x236ab2bc8e88f1a94320adc25eab11e20add9a9d236c28cbc08c33cc4ab2c6badebaa516e276a72bc47add9a11e3515e8952863c6c938f749e37818eb2442dae359f635ca71867716e3ad4e478d423d8e43d869552b64959ce26e168e9271df15a185b14e7b8fb73bac35e9e4d51e23e7ec71ae39cba3a8e7429fc6bc3e3649c57d5c61913c3ab70f226eb7991914f8ca17271f71b43c8daaa3ad0f6b94947d746390a5794351cb75ec565eb9))))
(br 104
(br 141
(k 7 11 0x23f79163c2d245594b3d16e31d4b550b74b8a551d747395d5b96647caeb1ce716ef7e4924524855b9565991f23fc50ce64a4a8a30ca51f727aab647391d3356ea9053d6ec33e90f58c5b8f72de3e8ca873b44d4a1871f22b5758d1316e639ee31dcf3b5c92f44cc31277332c719ef3b152e73668b69)
(br 151
(k 7 13 0x6c49f9278ee4493e2444f131512733686ab933646a79923253d9a5c8ef3624eca7e873b958a83be279d1de7ba7f19be91353c7bcef0b6924e43d4a5ccf477a1e93937172ef8ad548ed244cd4a3bd695c90f6695e217334569e6c48ce26c62af672cd0f0a5a7a8f338993d217133be4f5d1f650cae92e66adc5baa63e8789338c69953914f62745)
(br 161
(k 7 11 0xd313ec31eeb301fdf6af29cf79387f25dcecb10b4eeae42d372b2ef99885124a929e9e8aface348599a336c7699f93b165a7bbe2a454fb4f473d6555938e749c6c8577b9c673c7e8ab71c6266b79b85c99a8f9f73f27f33738a7ab33f1ce89ccdde2d2b9295eea3)
(br 171
(k 7 14 0x2bd1f156d31470b3dc42d5661b9c939921ee69da572364bba953561bcc9391dc49a5516b26c95923f45cc90fb48429d4699ce2931f799fc52bdce31376687d8e91f9391d52aa49da6ea29374ad0dac91f65692311493e9658e94ad925642eb24f6c643d3d9dda762216a55149d871cdebaa28c49594a57a4ea928b9926687a3f6921ed9d08c327f4f27a99d8c87d149ec9f22b7)
(k 8 16 0x28a9dbdd1f07f7d87f859ef2721661c3c9eb324d6c6276c3334b944eba2df3bb48efa591f39e8a12b5bc74cd14eb4ae473b0e660ab5ccacd33624916ed92a67e27b595144f706cc9a653d94c694f559393d1875d5a454d2c8fa6b45169329353bf0626eb73be573f21e7b9df331964f547cc91fc18ca25ca953c9efe23f2723e93a66ef0ef5b92e329a70f12742c8d5b966f723aa2a662a64ea7b59694d5494f54b1a673a1e2e5ef4516e47d3d6c94554c9c4356e599456c963514a529ecdb48b754cff12f3)))))
(k 7 14 0x12b0d7456b2b2a7a35d1fa291f5e53d466bb0b10a9ea6e38e3e9f152e727a69c748cb22bc9535e6ba1ae85c645cde68a28a9eae4d923ea9d8c6ca290b47e4e1d6b72ac75b248f8e2c8b64758d7a28eb52c66ae39ca29926cec636cb16e6984116ea96688eb651914a2968aa92ad960f68528a9ab3449b4d72f3))))))
(br 176
(br 88
(br 141
(k 6 10 0x14759d5529e1c5354997ab31ced71ae71d0c52d3b50d86459a3131861044ea0c75d257224c93e05698e849dec8952cf4519437b94e23dce5256efb)
(k 8 13 0xaf0379c53ab906a3ed5ea5226cd0fb57c742991e2bcb93368e155923350234caf0cf2ae044f93ab917e49c7461a94e23ecc93345f95e40c7461a94920ce5f9dc66b9c3dd4ad919a52a3a931abcc8798639cf7455167d8b9538c3126d31a685ae47398653b34a79f61dd86a51ee1c5de44ea31d978fb42d1544c9da5e95a162be2a89ae495b346ba7e7ba9475a968ac7686a321e9f8a74f4fb9d93f52e5643e6e93879c349d9af3d0f74fe1a9ec2c75c9c555e671cdc8e90bb3963aa8936b8d186caeae4343bd2673c2c12ea5a2aaf7dcdcb799a5d8f7ab8e7a590d9f84d972af8acac242fb3dd5e73c9e861b2711246c8ee3ad5ea511e108619e46acd08f3c90257c7dc84e221e9339c6ab91ee519763b8791c5260e2fb57c765eb7))
(br 104
(k 8 14 0x2bd591971d1ce17686242a323e5e8d82dbcc4badc8f16e28da52eb649da264fd132b87da265d41abf694091515e61286aeb6416e5d498c2448a31d4e3210af3ed6e44e87693e8ef0ef49d6f431ce5bcbc4d8c341abea4c6d0ab91a6779ee44d712775b3dd212b7276590f0e2832431d27749798ef49e861a73b11d336fa2bf0aaac842e490ade76f70fb9dcfc44d9642d6e79c9e5e0ab9d93b93cf4abac68ecad138da9411e9e4dd439da4e8990f2aaa1ced1327a89c9d4a49c89e75650a250c8f30c5428dde3ce563be6f21287518e8858f393cdc42d863ce76217218ecac52c4cfa29439224d9216b79769390a44c86b29516e39c73aacc246d02448772246597e6112e7111bafa92575b285529211773b49d13102113215463aac88415d4a8e9c52a8d)
(br 92
(br 151
(k 7 14 0x16950c69c9c878ef93dac8ca4e53d740be418d6aa58d27a188ac85666b957479b155c5ba4f5d1ee2dd0369287213e91b0ab8aaba93a0446d6e3bd4647c854f4f17a0ea8f42883ae8858a8719b34b30b6f237690e341d74e23cce3296ef4de42c32f61278555696616de5ec4870b4b4ff1a34cbb286a3a7f6f0d38ed2ed246ebafb2f6a5a7eae8c32bcbd8a927575b229f1b456d341)
(k 8 13 0xd75253d4dc39cfa53eceaa9af2b0d795a7a9bc3c43e6f2719a274fa26c3da946a0f34f3ecba274fb22c4dd7e618756c9f4e21f74923aa4cdc61cae4243d2722c95d743e91f4f26efb4092736569a0bcc5b85d4795d4293b574e24ed0229e59e355da08739f4a3d9c87d5490acc5bb5e562f75d30d4f89893d3d3f27e5b91373d7ca790a4756e90a83497d849a3c93a146c9a52e8eb42a0442d0a38a2c5b889ab68f2cce2c30c2b4d067b1b2169590b8a8fb3be964de7e4ed2b55d3f1b7157b893b9c938c97d8c94e8faaf1ee2964ed9798778ef7ba7f0b1633be2a23b4f5acc3908f73be9629cc39fcac2bdf7371d69ba7a2f4af7dc9d6e16e5eb5c7d96f4fd8655e82e7282f72767397a2f7621fcf26cc9e3743))
(br 100
(br 56
(k 6 10 0xb722430c554ae0447a366593e126eb26ec349d6e6a57a7d15e53c9396e51b0d2a24efb53d7b1d11e4ae3617b1b1274295ecb3cc65d74fa28cf324e9fcbd1b618a346df6a5)
(k 8 15 0x124859ed854d55d06a65e044587b42d1e29c8f1a8af249d47917e2fe361de5e8521a44f026687b1e63bb3457a949230ca50f62de567d8cb11f19ae90b2df027d42a743da3a1dc9e99647abc479978d2e893a951d1572f17f1b42a24116858d87dc08cb8eaf49b9962dc50e3b6b538a32143085b3c8af4d49242a7415442124852892b3bcf29515e46d0a8961885add2f2871b12f2ce563ae6ecba786109330a14658f330a94939271092742a2446c938e5353e94a9d7dc844aa3a4bd1212497a14128a342a245192744d969516e7994a66a74a2474579555293af32dc44a3a4654acb30d445b9275386725cfa564cd0cb3e9a5ac99a212153a1962144875e055912f50caa8c943a8c757a81))
(k 7 13 0xfb2161544da0453ce2409f63781564388a74085b883811e43cceb1256e813e865a06b29d06f2486a3ec35214824851b286b725e2de9e7ddf5354f426d6e7995f2dd1e350ea43cf310fc2afba516f213e9413cd2a226c322690abd1e491f650c525ed81484fa32cb7ae8cb57521aa90f9ea14c22dc7d904951213ed765e9f449d6e6388b3ed763516e1a8fb20a1502a5)))))
(br 66
(br 84
(br 160
(k 7 11 0x5e438c74476f38d077bae935d15d199aec9d4a49d5d5ccf469869a965e474a5a188fb6de61f4a565879c7420a94a20655b91f4365e79ae50224e49e86b717f2f17ef323a4cd4acb38ec4c8a9227caa8cb9eaf451196679148d95d3ea94e22dd4f49da389)
(k 8 12 0x10f46c4f9574dd4a44c64dd68ea26a537ccc57893758878991b50d3d8ea2c978db5791b4ce2626ebc92f8cd7555758a796f658e9f4478f35c8a19deb944c47d3cde17eeb0831d236b94588fa36ac9d6b923e5e51b1e7b15cc754e23ea71728b14ea789bb5b2c8690b24f1943453de6baf311329cfbae8a9d778b1bc0a0465a5e0c48f2669321c5ba9442c73d5c9ba956f595c8ef26c5656eaf21e1b2b7aba8643d6997a36a59d96b3cd2f454abccc67c6e261e697ec5890873e8f334d4a2dd735d1993e973651a65ccf47396e3ede75993b448aa4e8995721cd124e89e4457c36b232489e5433ca3229c4fa26f1325e2adef3b1e697c9d4a3ec28c65498e8a523a2ba7d529c44ed2752b471351))
(br 92
(br 160
(k 7 11 0xd31d11b3ccc2c0ad2b8e3455d6354e3652ee223f1bb4cf493927799278dd748dae246eaa29e47d6e79cf7028a89e91ca4bdd0dae91b5551527a86d743dcf39ee048dda4e268e2490a3e93915127909b2b4ade8636493c856914f3ecc2388ab40a3c75a8e5e1deab0bf559212eadc5f8cd228c6458e29317edb2aaaea05e7b1)
(br 104
(k 8 14 0x4ed335249093b99a4fc50d2b8a33b11dea48ef90a969f87d4ee665664f7f2ca3290f699219592149d4f6b24e2dd3f2b906a4e24778a54d9194ed27538518fb0b30c85b9cb4a435919b631211ea32adced275bd5c3dce74d9664cd275389f8ff6522b554f42cd6485d8d3b1f7275b89fda49fb6461c85474314f99a1e4651349eba102b78a92729f69526432f0a53ed1323f195e497a774912f5e69e9dda6ba3ed2731a6cad389aa8d9624410c26ca0c30d267b1b)
(k 8 13 0x324d326e42caebad635bd5c528eb5b93f4cd474329e52d8653c99baebb2f28e8fa86759478993f29f3d5549ea5f5dc4c6c8d94b9785ea369336c4be663aadeca46e7b1d23e454abc34bed0f3a3dc3de8693bcc2fc10de50da190dabadeb2237791de5ba3b951de2fe862de5e3cd2fe2df6923ec778e38b23e8da5e42c97b256f4f25f27564958f23888fd3d6349d6e21693adeae24f4324f372b3497993349e5fb1aac8442d4e5951636ca9f16362fb594f43d91fa99cf5d798db25ea52ac5f8a61e68d9853625ef7236e75595d26ed952ccca1a5e8d899a7af350d1b75937ac9696c63aa71335b90f4cde650dc58da2ee23ed9121a4592f7de7442d6ed88556689b93d5429de64dcaf9cf435bd664281)))
(br 104
(br 70
(k 6 9 0x5c42c8d36966443ed2ccd945b8535510234ec42c8d389342686d2cc9b218e616661a53d3b49eaa1b24ec535d10f2c82214d57124349dd54a1b64479a762a5)
(br 82
(k 8 14 0x6a493a377929e9dd24bcc3444ed21b290d5c7bd0eb253c0ecee937d0b74be1e2bb3b44e3653caf9f86ce65595e64f3d1e689af216489d0849cc3a124b326c9332677d334af2371311bd0ceed24fcd9ac9991e75da486136499da5594ed272760114f5c58d30ad271aae749ba76a4a7a42d9929383332d31ec9da4ea77990b3dc61bcc8c959148e34edb2b7ab89093ba893fb4df49da6693d5485cf6864cd3f27f511278694f8ca935d143b1a7693d5493cf65fb11f62ce1e46ca8d267e9092f5259a2432f5791b2bca0a86cdb187bbcc4856f5721eb4a42a8cbd4314ea18f79ec6e7618f1b8994f4ec799b2bccf54154415caf309b2a8d564f89)
(k 6 14 0x2bc7d0c344d922eca70fe619ce55d3e67abd1309287289021e69f24eaf3486195e6910e4f8d28c9445bb244d92f5789f2be4fa93e8c349c61a2693bcc619e75718657a2693d0eb295)))
(k 8 14 0x4ec9990290a831b1335463a146713ecbca0ab34324209b90accab3485bc86b2282a894461a42a88d2713ea74aa95da0889d449e949e28cf34d04a22ba9ed04c2574aee744f483b140a94b49552aec3529692d2bd236aaa94fa10b3acb5ced867d93b1867dc74a5e2df450cfbbe8b71f77dced643e95944b23691126a5273e92766831ac8bd1d7490aa49de697a2763559091912a4d9551d3350227edadf55d1c4da98459d1f3bcf7a1a7e50e5f9124e49da93e897a24715288966d54594a24ec9da951d30d26a2c9))))
(br 56
(br 196
(br 84
(k 8 14 0x33cfb0f73bd6e58ece34ccb8788db4ca2a36bd28acb7d98116eb94748997a33f229eaab45458b933c32d6e5d2d64523e65a948d99653e5e2de86bd3edc453d275b8572bf2a2dd3d8e89f1267316eaf3285bd151d4a89f1155b93e5d17e453e843e775d11b9dda4ab8c22cd14658af1281a491454ecae55c9332ebe3519e659a446cd8a0caf9da3bb911b17ea39d87bceed23bd791a64995e65e7469a28554ad12267d832cba7dca9133454a44cdca96aa23b4386943c2d441c6bf8d8af6591d0bb4523e8da94a29a7aa36ceb23f274748daab45dc85f9973dc088ad0c8f8fb5767aaac6caaa8a52cbc4db2d7b41)
(br 104
(k 8 13 0xb70bb691848916e1a4616d2574c2b9328da1ec5ba4f4311bb4e7451de424cb2449b68ab11b28d2ae55e966986955d3b32d2e578af5bc63d2c57996732266595e9da5caa32c6595f4b1a7271e628d96732489dda4bcd1642614a1abaaa855b90e69d8d36587357924aba26a1956a21cc479fc658cbaf8cf8ea5c148f765abcc2a5051e54aa28caf3e828abc46adc5bac68a24e97abc3491224a42a89544b8cb579854a14532d5e615463a95)
(k 8 15 0xa312690aa27d2365797e90971a29454843ad44fa9d2ba2767a4fe6a23e834755fa2845a745f9f4a57995d16eaad148fcd6ae46c799f73f23e5974a5971b4b16e30e9653edf45a19455bc61d2cb58fb5bd765e0c75ba943aa745144ecf63624de78111b50f0a9eda682b9041d156e23eaf529277d8b724d1619ea2adc93a08a512b23f3d6192b23f4545893c7e82b7ab8c31691957249caf52852d2142f2a93af6c322e8ab71f61de89b0e8a35cfb52a8e862767da9430d26378fb52a3c1cd26529f62e4c337a8c5794a5568a4846fa784d2e545a09f6b797849a5c9d1868b0e625e9e35df6a092744c9ad0c6f3ed41db95c6dc3d97a8b5068a6d0ea4e8d20f6c35048ba28973ed4a83256b8b22bc8b923ea5aad7e36b1)))
(br 206
(br 88
(k 8 15 0xaf692e2b291f4eed2b9474a51162a6f244ed34527e998eb266b921ea5606fa8a9338e861d3c698c3abcecebae94f1877b1930b186d3186b4d0e8a2e4c948c5fa4eca3447dccc2691a831f6afaabcc9591f2bceb1a73bae915b2aaa2672b0cb1fa288fa776922a6ba76b9474a51ceadabeaaacabc9b1b4d168642c34e8a9db44799d657a2ca2b22bd90f1e71fa7aca43e46c310b5c8d375a3a9dcceaeb71a27d897618ef1f75f1870b478fb17252ccc579695291ad112635d4ac3518d7152952e23eed31d0fb47d5d328c34eae48fa949591f346d2d4d156f2f29e2dcb36194a6b8d10e63ce9e9db0c6987761a9451b5e3e1ce26594ca97252da46bdc579a18979ceb735df71b)
(br 104
(k 8 12 0x17447cca898a39da8b6908b4f8f34b8515f6b757879b648ada521519f45185fda5928923426ed210e93add722de3a28a2162eadcbf4fae4a28e31756eaf3285b97421caf6791449d1d65a7632d5ec93eaa412ec35189f1869b49c24c756e44d5255ca2a272f28b4357a5447d86578af898cb938308732492f55d1b54e84abde676237a15c66a12fb123655e9e32ca995ab7a12aed488faa444987437d28655c219248d95e61d891f54de68a2bc43f433b49c248fb4af4250f23451473bcfb2772bd0927c8e36aa12ec321eaf1e633e371325e20abe1ed2622487658b757d142792e55d52578af34d57d890f1ef2f55d1bd0ceed2a5)
(br 144
(k 6 10 0xabd54beb034532a49ca1a4e51204fa5c66a4ae8a9d29e3cc41d0ca7e048fdf68a43463bec8fa2c8da242e9e49d2867db48db0b7a791b28d124dbecef4deaab9)
(k 8 13 0x8d9f48da2cfb0cb2f5b222d9229eb732d534511f5b9e61f4952f5920ebabadcf36c95717ef31ee7dc6d535d193d2aaa4dd3fae847a744e91bb2e94798932de5f5d3094f27f650a35ee348fa266bd74f24fc79a3735c089fbcc99913aecbca394f8f8e77da271b29647edec5955bba2743b48751e4abaaab2aba7d0fb51936266b7ab889a3aa327e5e1476f23b4ba1af4951d65797e574619a4755c8f32ba510e45b9d4813ea75b250d572bc8d8f39fb0c5e87dae943b494baabac50ed31364843d6f571ef434bc87c6c8fa5eaf1f616f37ae93750e6a4deaaeb1964be1e4d543a593550e3633cb925ea599c4c3ed4b54e6647e7e50c5e96e6dcccfbb2c755371))))
(br 141
(k 8 13 0xc0a8c2dce69d059a548ca96e2c927a2749ee04a1a7b6f13d8faae73a5c9faaa47e7b5db88b78fb4bd56423ec9726cc096639d2e7d2d223cc2a50755b9b61854a9da0ae440912468c34a85b8e6a323e326d22e4c290a5d4ad128a2cd1f50eca53d35516d2282950974a8fb4e9a489d142dd234eae457e3ea5aa9350d3a28692966b1f23f43bc869afc529721dcf26cadc8e94acf28ae79eac444d167d90f4bc39e869ebaca1a7b131ce42e7b45476e2227951d74547467a956244d1d1138f996498bf0fa4bade76a56894f5745be44a1e148fd5413ab75c8b7184fb52cf682a9)
(br 161
(k 8 14 0xf742ceb15efb1862bcb1294c239ce6345214fc3468bb76952e294b3162b99395717ed128ab12ae69d4541548cf324b117eb98abcc4d92a5491f324d12a5bd3e8b15c4779272a61a8cd45414f63a5e57111999aae8ada4436662f64293a2b5524f3d152b4d05720c2689922669d5cdbc8f9929749c2fd723ed2357aa68a42c7bcec38da2af152bd52adc7ba8a28b4f23a2fcfb333eea21d6a5a08b718657a547b8f7578f74852ea5688d12429d6c87bd1499dc499991a2a3a49caf25d4b5164b2c2ab215c8fb6c8d93ec75b0c7ba56d11a2346a23ecbd9f8b93464242e676f3987dcfc8999258d1461c852e3ad5123a89ccd3f1de5b9cf4554995474b4ae62aa3)
(br 151
(k 8 12 0x2edf42a57e810af6999e5fa4cc923eab92657a9499913358d929e932f616192d955ce77590d0af5ed553d7da3c1a6a56888cabd922aea2a94aaa7b7128a4ed1f4dcbd52d454154b2c464b13799242d4a4cc6baf6c31736f39855294c91723d0fa589ceba186b91a2a5186b13252e162b98a8871c6b908fb44fb1897aa51ce7d54a8c2bc5192ea56894f2d75d0ba52b443ed37aac843b9552f642b4d05721dcbd2559212430d3ab92af1d0d38fa7b4509aa55887d89d23ebda0ae42e9d6939f48fd14a8c7447caf188835ea9552b7)
(br 171
(k 8 12 0x4acd923eb123ea09a258afc4d8af52b244657e6d89dbbda6b90d62952b8f8c9aa84eae4fac315d9b85cc2d378f90b2ca6bcac4ba6a22d2ba290ba0c7f223ad0f1a2a2caca2c7c5294f5ccdeaa48c9fd74699d6a929e9749e1a4cd3523aa2b449994aa2d448fd063204761ac49d91fa2b45419eadc4cee2554a2a3f4fa890d47e82514a909e4b8f754a95a22e2a92a29d6c9811527d474b4a6aa52e215ed130f22aad1592cb)
(k 8 11 0x5c4a0962cf0fb5b97150572d311f2956229572c3133515624fee2646a2c9256c593f8e8b96c945738b12ce7651526d11863bcc35c8a325d925bd5d1f695a5da23eca7b3cbf27632a56d15495d555b37f1de5f8f73b8d23ec8caa4c92e55e4ec85dcc68d952654d834ac5cd063e27b4f54d55545b36b12e6c97151499a2b5150552274a51a234ea2a0aa72612e518af52b44a28a34497ac9155515a24f51db8933a898147545a0aa6d6cb)))))))
(br 196
(br 36
(br 84
(k 8 14 0x19e5d17e939eea5079afc33abd4a8913e46d560decf27c4fadc97a4e8daacba23a57b3cab228af27693d5487a774919e43a4f45529f44751e459121a53e6519644f2a32e8a5163a9514a328b74a969294cd0de2dda345c88952763ee36a5236cd1a22548945d1762b115d53cc2588a1b0aa4ceda20fb133ef2a23e58d3cfb23ed1a294f3ec52b450d8ed443ad1515e8e944b1a4852e3465d14b1bc87d254348b73ea95a341)
(br 88
(k 8 11 0x4d91f1b1ee91bcc4ea6b950f223ca31bc26cf24aadc46949a1cd72a552861dcaf798f39189b13a8f37839d47439a8bb5e4939644d9167923e5791f2bda2a08f326ceb2bd16952f2a48de26c9545a828d5bd143ae92514a1d276246f2228ca1ad3210df91a788f13e896889da0b347197e57a766c9273647dabc8f9eea3a18953644aabc7da3c688d144a8e5e08b9d9b2831127dabc6191f2356e43d25e649c8988b9e88b3ee93b12f3212ba9ed0636a5)
(k 7 13 0x3c96bcaafaa50c21453abed155128a554a48ae9f49b5b95d479854b410cb4787ba2cb25248f2888b3cc7b0afca8ba55a3cd213c5b8f385a2c459a4ce887a4a826768a1a45bd16aa5111e3dcef45964fa47cbf24e27e5eaf44865aac9f19eaf0f757a94116ab242af8ea8a1ee3fadc65a3cf3529841213e943a2adce733d5e49d234f857d2471e746952944518a352a252ad1)))
(k 8 14 0x292a8985a097127aa4d04c2a51121567da92cb1f6b73088f32c8aadca2de451a0aa4718ea479811d56e1f4a2b915e4849dc3d275295649d9e1eea924e8f226484cd52a8c2891a58d2754972b79791323c938f752b2c14a614a90f468e354972b7ab86c9151f4a51452a4693f49d521f572b71f633d3b7b8fb39e4ecb1368999a2a54a5ca8e860b730a42b4a942ded2b916e4753689a549ea2a49d13cc913b4aa636d1))
(br 104
(k 8 16 0x2a5131a5549b2cc921bfad65f429fa5549b290b32f3057aa656b7ab8738e7ab8e74fd2752f1aa93644491a4ac8473a4f99a1d649fabe486fa43ee2bc887c748edf585306abde4abc544ac869e172a9364c2818ae489bec8599ac9431737d45677490c243d3f2bccd44c49d6f1523a93e644f91e33c93799a4ac93f8ea2649f32564b226666adc828d548a32f2a916f8d14b54e65950d279ea44759954d652a24e978bb79aa5122252755c3656f431264092744e3573652863638d48422642b922a97abe9e55d159d8d0c7cfb93d542ac5bd951a529571f72f5791f1e7570e75bd0c7bcbd1b5c8659e648686cd1e62de86b9ac8e743c97a86a33cc73c6e262945f91f5dbcc3de5e465e6a1a8c8c9365794a5cadc8cc6e7769)
(k 8 13 0x644579845188726caf61d4ea7830abca37da242493695292d90aa1de5b9064b8e42dd2659188973083cd6f592376911e26cc2551ce8d96f353c8d346c8f07aa344ae45657a6c8b73cc8fda43cef223fa923f91aa8f3ac84bbec7db4954a1869adeab355c92f146538b73bd5c3ed1926e775bd951f071a8e8697a36bd23e5eb2416f69595355cb64596328fa36ac84bd73654d49bd65d622d338985fccd9a172b75a465d663aa9b887d97ac91194d63647c7d3ede6b90825c8bf3e87dc9d4565893bcc93916a7d5d6e0b953a9e7dd148f9f7698daa70281)))))))))
(br 160
(br 96
(br 84
(br 88
(k 6 8 0x24c5fa348112a5915e86a8a2dc5799495d496d46ed27113b66883ccd374d62e41d5326a8599b371e745938eb3363779)
(br 158
(k 7 10 0x1333ac1fc8dbacd381053c6dd646e4f6d24e4aea624f579bd644ed0236c6da7cd247c6da3f6523eb29c49993e6d9a4ba2ed3b23e85b6d5a24c45aac5596e810eb499750ab911f5c8b92c8e246f02188872dd2a1c4a6a339905939cd24ccbab9428a12157b1d)
(k 8 15 0x11b1965688f28a344991b4697a690872367f5c95a7111e328db578990ca718c91f19b0b29e4e2ac991c63b510b79ba6a58d69516361754f4ec41e8aaf11b9d91ba2b363e41c34d554d133350999bdd473d164e3dd27256266ab86c5c5099ab4abaa2c6c5b88d668935cc7eca1de6dd146db347395647ea616f1f42e8b2707bade1b1da88e42cb453345dd55854345550dd0b1b895082a92a872c8e2303550f738e2424cbbb905d8fa2e8e881ccb138d0ba24cadccd95720b78597653c1c4ec79d155e24d723cccb29cbf1b6b766c7c2173383927a6a871706529dd649cebcc8a72ee8b1bbc85d88149b9c57976db035a4c655ca3ab71265da16ab8c9849b89babc9b53d3b3487f0ff270fe8cd3d3b66893aac77a6a99d4eb25c63a1031dd0236cd2652b42d8ef998693fa157315)))
(br 172
(br 161
(k 7 12 0x11941cef2aa83a6a95a3a22a77de4b393d4c2a86cc8450a570b2cf0a16c8bc2c8eace7a486aa46485cac9d8ea1d6f28a9b3212671dc5895bad57454f740d27a9ae425703b1aae475152327bdd64ea5d84839b2538db7b90b26681a9c6d972f78c97520f511b6f720ea715e83b664e1b33340e2e4cc93b663b37)
(br 171
(k 7 12 0x163614c2de48bd8485883dcf16185595772715663ccef2302a8e155d2f365b390b6bc6457cf740e2e9a8b92ce50c5d1d9986badeb9216c75864f3d24245d724d48f242b9b78fb638bac9ec34f1ae35e7a5fd53bc8f3b09798390359cd7266a7103c58b7bc8f3b39aebb2ce6bbde320bb366eb7919a545b27be16422667b9d4b3cf475b663b37)
(br 176
(k 7 12 0x35c1ca7a83c9c4dd4e7bc5d1d23a9ac541c9473deca4af1a4ac26bdeea8ac64baa328b9458e8a145ef2142b6cfca5c649bc5ca38855b61727b2885c9c59a328baeb3f2774b3a9659e841ecb274d62ab916e8a89141d155164e28b2b4d4b1cde2ed9)
(k 8 14 0x54e4f194f47ba1681cac9d9b6739d67da17371765c875d4c8f10ab94989ebacbb439194752b4c91d14235ede4d527759214cdf6b913b276bb8c93526767bcaab4516526caf2e667375b899a6b1710b192bc859193de667d8a195ae49eae71d14b2dcb3c2ee65accb99aa727232959552675393ced564fc939fc90a4c8ec5459485379354cbdc9daedb615e93de493d9465c5493cf449ef2d95ec1c5e60e779474ce7a42e5649e3241cefc590b297073bc2464e4ae424ae3a256b359e336f256ad90b9eaab995c9211b32747449ef23ad47b3967192432ba98758eb5d96f2777f267755ae17272764ed4e2845bae5b32109b30ef23dd6b5996bb3c644f64e57e665b5679fc766e095b2d9c95e445be4e4c92b795568af3))))
(br 92
(br 86
(k 7 11 0x938e78fcf41fd26390bb49883a4db62ede61ac81a3c93a774355c6420e999853d4555735161858c38f89325640c978cc2c24cc38cc7eca30c55c2c93c7e7a36e2a910579e6739871f4552647cfe7129e7392729e3927719558711b65589323a9e3908e3ad566122866d946dc542f89b9dcf449984d285)
(br 66
(br 97
(k 6 9 0x9b07627a4c3f8b349964198a79da446113d1861624c939fe3e1fd0b24e6624e2a991ce164911854e17441adc2d8d78ca4d323bd56750d7499b669)
(br 109
(k 6 10 0x992ec9324e24e6624e3e2dc9b85977651363d8af165261fcab4086f1269b2e9349385b8f999276939988326e165d98426cc22b89b3f91f4cd265d89385cf44993b4089b3493315)
(k 8 15 0x2edac8151c1d6a72ce162bc57c768640cb38ca4c59976872568384c89995a66f73bd664ad1749d3b4f493d1c266814db649991e5086b4cbdc999338ca4dd622c9b2cc4d9d653dce4ba4c1fd27331328313b7b9d74385832bb2393bc35a855729f1f24f0b25f4725649ccc6bc55f6b70f725c408d943a9ca15b842e6675adca3accaf4c8e726690921364e742e564cd3d8eadc4adee83a6c8f91f41e3b431762cdd68ec6526f30ce27b273bc7bc6477d0cba2653329f070fe85db41fc8f99a0e551d64cd1e5761aa1c650224e85bacef1f677903a11ee77a876b3788e9e641bdc93cf49f9b246d177bccc1fede75a2e46e870b2667dc556e2673d41c99cac79a2e83a6c4ee0e4ce7a39d3395c2ca79f679d0c8e9e623dd71949899bac8aa434f1d6578f799c9c49dce7dc768eab)))
(br 58
(br 80
(k 6 11 0x83a9f0b50d350fea3a6a9f146872169913e43932f30ce399063bd1743879c55271282b1cc7f23c9da4e832a8fb20c731ecc2b70eb3792b1d70750d2623695d3d3b4744f5ef275b92b49e8e3be6aab)
(k 8 16 0x48526f32663fb9c5390e7986b23a85c7d433ed6ea31267d8bb0ff071468197743738238eb49e868f9f6b714ea1cd5e69f0eeba847bac3b917274ee6653d274ee0e23ca322d065b63aab1d6438a32bc4ad0385a6aa72cd2627c5997e93798a70e7539bc35e3245e16a1a4c40d1f4f91f53cd58639da11d66f20623db28adac3edb2474eb81d1c73a4c739b33555a442c7699e88f9cc613348fc0d19c689ac6d27bc8f35862a5751d0759123ba923f6d11faec647ba4e8ca3fa11d68d969c9a07b513b8da4f792c247ef315dc8d749c85a2ba92579931f6916e58d0bb4cf493d84939278ade4d4a3f6d11fb796381933a593b8a991586ea3ac57c9ebb19b28b74fc46e3f3b1ee3fa172b23e838ebab83a42edb370ba1fd6ea3c9c8da168acd7022ac55cd4d299))
(br 50
(k 6 11 0xa590e39d4e4b936b70fedb0fe388d78c87f8a8bb17653c7e7a9f08b2c8d639df636686ab1b61fcc3102ab6c89f14ec32ae7a0fe518aa44dc85ba4ec0a9e7a16ea78a85b88ea710e23ee741bdcc299)
(k 8 13 0x14c4d9847113e9113625d6e4cd5612e7b8feb736ce28109f454d2388db15624ef24d1843fc55025514e4d87f28db249cd71a31f9e83992eb75e468cf4e217e28d6e55b64739564b8774d98435f033d8c84dadcab12ebc91b4aec2d91d635f02b4cf66a1fc7b13e710f747eeab08c3c0c6449e2424d566d8936190b38837bdc37c7c99a770b276a3a9e3365127b284dc681c9864d596d247c93a173bc0cf44f98621c57bcc599f6ab2f824f1eb5a8f194d6ce5ad0b167199db65224351723693ccd470c79592b738b681c2c498feaac7c2fac22493b1268a586ea09e831dc7f12c6447c47e4f651cde4868d7b2af22de8e0fea720c1fe326b8587707449c65359983fa0c771023b9ae3e6107bc9d6325769466ca47d030ff27c09331fc93e253534cf5325d)))))
(br 76
(br 142
(k 8 12 0x29d43464509fc3fa2ebd12ab12048f91e35e863f8c745d3639d3d8c93d23ec3142bd2c71e932769ea2a62479b44a16c91f26f855850dcc93d586d226751181585ce61956753033d8cdac436a246e7a8a91b236a287479a0ed10eb368eaa16c841d1aa8e448f97a5911b334af73a0ed110b4550a5ed87324cc85d4499a6e754f6322149e9647bd86d2b7322076c26898154465874d126e9ea85b2b49815463347)
(br 52
(k 7 13 0x2c51505eb651546ada2ce6a1671f45c59c6c3a49c93db4499661d2aab699aa2cd46a2bd3d454b5a6ab12da9a9d4cb791ce39d5e4d49355b4449a2a3a93535d625596408fde5ee4d526614f4da36c5e5ee23e166115715468eaa1)
(br 162
(k 8 15 0x12725c2d7192e85d0bb27bc8e4979ae47e3230d2e41c3ae32a793d445ac85d85912e883de485d8439e44cad9061c7cfe499ee11e656c8db1d66d508eb30c1fdd64d9866d254bca325d53812bacc35590d13717197195798493a1a3cc73b0e3e49e6e2ab896a493aab6195ac449d512c4da35cb31b2352e8b0b6461ac4ca91127c8893aeacad877221b65547320ca4ac8ba4f07b0b6551c48a7c9d1716e49dae55d871fbc830a556219142157bc8e48fd44b0917bcb128c984b13688c9dc8ca6c830e68d82955a9cbacd)
(k 8 12 0x1b4c4994ccb12624d932e4429cda1b49391e751a93745c85a6ab14f4b69d51532d8447cafa7a762da6526b892d6a3e664ed11a91b4729a9855b535b486f1565d1b485c4964558599ae75bdcd63f8e70dea3a14328eb2c974739b54e1d65d15e6d49851d66478d42cf72c0994eb190729a8494363215727ccad21963dd362bcd61cd4e5d156b69a95e472a89b45584dde472851483dd56464ccde54e61157510dab10e98d6043109258b02189b447b32b088f0937918b02750aade472584ea14eab30a146a1842acc28511b624c2a89b542cd))))
(br 140
(br 72
(k 8 16 0x29d3536c0d666daca30d6ad2bcde6db0c6da6a9f1664295a9318655837aadee2bcfe63d3525e0e459b5a6ac313db5a8e9aaac9f538e73cc57aac50cb3558648d956594991b2d6c32369327c3aecea192759aadb25d1d64f92639de66d86f266b5a6aa724d3b14f27035b64da42c7556812161271f1870b3dea22770b22ef7b289330e2a30db28d0d936d3524d8635c9337a2e17449e2a7f24d16bd14e22d3e498eb798579746f24c8dcd58629c8aa066ca3c22c6a32acd5675)
(br 102
(k 6 8 0x751ee611c423cc22acea55e2a31604d48c22aef204486986a21842ede47521b510c8ab19472850611c8933890aad)
(br 142
(k 7 12 0x9f35c3cdb28727a9b11e4ec50d56d94d90e6d1ae22d0ebd1615393e5b887559d4a184947855dd56d14475a05b218e4badc8691eab308a1e558d20f6d24f75a88b73aa34ab95352e7a31ea22078db08cb0c307586da644a9e6561baa1431ea21eeaf2dc31d865ba9cc230cea95)
(k 8 13 0xc3364479fc291b64d144499842cac236d51aea1436d36615517589b6ba04bca5415f0dc6893ca91bae89b408f32051a30d2b8112723d56578af388a22ac92184391c55a0935593e39d4eeb1b69b1b6d74089b30d2a18653944289942c8a30d584618f330a542a2c3248ab30a34b08a77588f4da04ab6d0fe0aa4d16f515957623db21ae9f2ccaf288c3388359264badc49aac558aaaf3083bd4e4dc9c0c9764f89323d56365460daabd9d0d23d4eeb14e6d89f5b97ad7408611b6490e4499c439dd624dae810499851a35d02055689f0d69b073984a28b926c30f3154c26cabd2b45))))
(br 108
(br 162
(k 7 13 0x63adc47d1c46d2783a3e41c61c9d179bde4d120e4ae4e3ee2f611a2604aa47cfba8845e6eeb20ed7266a7a6f27bc88f823910ca54e4f79346da26eaa41d2b20f27b0a0420493c1cfb1362064f2bc8aaa2de83c9ec29108ba67075ba841758679893cac79cdd6295)
(br 142
(k 6 10 0x204408eb6d2a26b50b3d0ab4093d4286d48853db5512562ac9a8d2da31ea291302606dabaaa28508e447998520e6d1d5223cd1ad124e8f9759584dd6e8d23e9b9d70a31d1f0f31d56f37b6a7aa1)
(k 8 14 0xf3237550de49a8efb24235e2a48527aac1c9a88dcde9a24e234819bde44db443aa870a12a1750b79344a19e8c2a7a53e9b274af2230c4d9ae81aae0435d0213f27428d126f794689b2f268a3485ca9a4605079388130d3b5a63630e3e25435ef281256a1908b7cdcb7cec9be0499a0f691d72b2765361683aa32713e215863ed5f1f2564d9866b8a15e45093bbc9cede254d15e49ba864e16475a050a41cd1a5c84aa0c3bca3437a1432a04d36d1152be9e9d96b3133d2376d5564e46d434f485db55524ed12c89b1e727186858c329cab93964858c72da8d98f472f92bb3aa211c891528e8d2eb351277de544ee3693db6c2143559d54291)))
(k 6 9 0x81635651573d236588c311e75b6866d961a46e7a7111e1d73d1d55661461cf5626a55a590ea9eb44a1a6a4ee3e0bd26963953356d9089b35c8fb0e3779)))))))
(br 108
(br 166
(br 91
(br 162
(k 6 10 0x15b29e5990bb39af2b0a940859284a946951235324ec7c59e3e5ed671c7179bde44dc93e449bee50238c71cdcc2059b39af2b1431f1433746db49da4e594a79770b9592745e6f61)
(br 92
(k 8 12 0x2743ac8e7669e7b91f3dd0768890a66eb29d17509073dcc21bd170ae2fd168b89735cde41107239ee2e3814869e6125e93b448a1648fe249eaa475b22a4ac23cd0e4b90447d2e53984ba852429389d59cb2b5c8ba86564cd27a189da3b495e427f5e3bdb63e60450dbd3f4cc3f98f279b9d483aaa1c86bee5795a6da548d753cf706969184393a99914393d848fd54559074dd2b759e67b95493aea9091fb4db4115d67b9e6a94288f24e6048f9eaa4ba81)
(k 8 12 0x12f8da428bbac8db5c35e369091f9fd3c8f92f25f8d5a63625683284a78ba433b13d28707b093d4bcbde66366394331e6f2713a48732235022145be4e525af990b23aa749d99193aa551208a10a193e6452a04ab810b220e85235422be46985322f2610c2b1292a9152428ea4cc9bde54930a6732039a351e6109b46ac4558c23a91a42a6446aa431d0a6e579237915251aa1248d133263e4450cf46b8d7469527b93799943114c793de5031d0a130883984512650a2851a4dc8fcfcb795697ccc8fd2c8dc849ea6f51248a527e4dceca1af2eb15690c9c2863655a6ed72f36940ac36d)))
(br 181
(k 7 12 0x1ee4ae0e514c365c74678bb3cca2b3e0e41c59c2d9727176a18734ed4f798f330ccf65c7ca787bcad1f7985d39ccf53e0e47c67956a165c84398e75488519e732ed4b1865fa345caa6da0f7b7a9f3747e1635da629ec33aebe6654518e5f8cc9b979c089947f327519e63a849fcee4f1b)
(br 208
(k 8 12 0x2c4bb0855db1c428bab929e49df69b8c738cd38392b1a321519494ccbc9389db1e0e27d0745d1d9b85935d55216a1958b3d163ecb19e32d4f8392b4bdf61af6f4bcb69528bb3cc2af35f9b8d7514b98fc6c8f93b39d178391f257219794511eb93738523e7dde49bd847399f498d9211a70711a8393741d1f478c32ad0a4cc6c9d917b6a3a4ae8acb37e3c998b12e64241d1d1af1720f2129e59c6e5628b2145c8bc6df69308bcdca2ac30728c97c6d762169dc6c93cbd7249c65cac8bbed5628c5fcec908e3479472f0f647c6d625e4839972726ed7678912ec5dae5e681)
(br 199
(k 8 14 0x5d9ce10ad38b99f070d341e2e5163e2e6432f1ce678e73dd1e839b914258f32b4cf4639a3795245ef32b4d850a1fc9b35cb3136c74cc6c634d72c26b98e4e08451284359851a31cab6993654b2c698d347e5e2fcd32a5070ab93abe69952850a164e4e698e741d1f54a3c998d8c718f172accf30d966f20e8e85dc1cfb50e362a265bec83cac5bd734390a4c7191f46cb0c1ca35d869cbd721ae8f28d6228acb1af1b4855635c5dc9d9e81)
(k 8 15 0x8ba564f64e53d2b908b342c71b0e3ecb12ba7a7e8f8a1a9ed747d275390b7b95f47d8f1b1c63eebe24e6bae4bb858cb2ee2e32cb931cbb9dc1cae96dd89215553d5875a25761c68c70bbcda2e75b125cf9345c899162d0355d49cccbc8f8e72f2a4a1467a8c992f25d2be57d275399e731a62cebe9f99f7b18e67bde3628cd12bc4fb1c6396fb08752eae47396385a4e1ef5e2e53b2e91bb0aee0e217612373d2374927a5260e51e465e30a591869914459a848f94530e164864e4ddb440ada9e91bb0a923915e2edc64be7638d492925092c6222e97aecab30e36b4a3457a92a965f1441cbf8d91b277078e87da3d1b13a2e54b0725661b2e2e2ec83cac55a9efb17255d0e4250d3320e5162f2b4749ea771b20ea18f795a93211454ce2e4ae3632cafc1d438e90750c35e0f4990ecf8a93)))))
(br 76
(br 142
(k 8 15 0x4dcc2ab33d2365ad8f6d1579b87195337c0ab2286c4d65519e91b24ec4e349ba4f81546dad11e639cf39b8f38f8b783854adcc715ec331aa2e243ce6ea1dd46b97a266b724d861d01d17402b6863e3545c48a1cdeea35308a89a2699aeb715653b1cbd408519945ba346d1d563790b79592b9e92b6586bacd3d8d8acc9e8628b2b4f459d6f2783e4446cf30a38db5d6e1d67f25c95aa69ba8aaf2cc42aad9647ca2c1c55c6d8ea1181626366f4abec423c8d2a4cb8104132da49be670a46d1f4af2a19432da6db49)
(br 147
(k 8 13 0x79a0f5d5455910752ab33d18e41e8b6d23641e8a2dc81d8d54c0ab20e434a3551ec8c7c491b41d4326ea18b783f6589b688fa0ec754d45aa91b715899eb44ae953a88a50e91b516da46c9783ac7d880e8cb95a0f815678a30c8fb2c8da7a3de3e35e0eb7089072ad1b54d452daa2f14ae8b7a2e25a3910c7a296d5287d515a20cab731cbd409622dc8dcf48a915abcdcb1a2b4328a58c1f8a20f4514ac6917a2b44b1c4de42de5611ecb9b863b136d27abca941cd4b99327458d92b2f34317752cf62e31c614c2a97325b465a96ba20c68bccd3a2adcb18390720f598ad8411b42b5d6e1fc5babcb32ad9641d1b4bd8ea1)
(k 8 13 0x3e9432fa2a941672fa2b5c63b0c7ba0e2f66e13750d6ebd03fcdd2f5bb2dd64fc69baca1a0e2de6ea59d8b325e45a76bd0fa3092b4293d39a96b76b885b5c4db9c10e730fa859ba7ab761c6c5e8a9599071432f5b8a2ade76294b72ae9a8f35bd14a2a7f4f5789a9795bd148d96e9ad3d86236a2a7f9116f7920e81a7f49285af1f135196aacbdd64bc2de3f4f5780727d5ba6b3747d2f61c546b97a4d58615ebd31e0e1d6579aebd12634d4ac31aec797869abcc314a6b95eab658eb1d66bd649595e25f3761d1431a6e345865793f6b9f4428c23a9334ad4385871a8761257914f65e50d3d61a956f17)))
(br 176
(br 147
(k 8 15 0x46c4eadd4720e7991b41e5650e8f6511b5ba8f3d14285d549ecd465a0e42f5650eae32cd1244ba2c6bcc1eaa46d079e8b732e6aa522e3ede64ad8517b6583d64839072e8b1c1cb3beeaa9a89d24559b2e5441cb10b783a872a20ea1ac83a885354f55520e3ae33655cc544888da0e23cbb6b162979e68120e688ea465024e97950adc95a32bcd1d7211eb12f4a106a83a445bc648bad65be26da45479adccb14307ac93d23c7b2dd2f1f6cb2aea196f95a7ea9c1d4b8d1e62756e294a16594f7d8911e6b732e322cef32dc59b2e6e1976705d5da0c2f6cef32ced383d144551979841a0495a2ea1658f31ef434f5375b81cd765ca9463b3cbd18e3acbd2750232d45508f35cade0f5d)
(br 140
(k 7 12 0x5dc4bd3b8da7f7527e75d7483d142dd3a29495add074289723634d1e3dceaa50a529e5e50d072de6e40e768530ae42ad7a2dc7514e1eaf44589badcfa136b72acca5e8d430907a2974538b79ba569da15720eb4ed4f8d90b9fdd456dd75d13723d974552a04204c345d7a23d45528b34ec811869daf47ba0ea51a8a341ca3bccc6a8abd28aa52e8ab186bd2950a91)
(k 8 15 0x9dcfc62cf35b8b757439aee0e184a165d149fa5e9bb1241ed25bd2f1ef37ba9375ed572069bdd569bb96f2f7374bc5be6ec3b193f26f771eeb4b1b6d58c5de6f93758c5da4b2adf752ca7dcbcc9cde9e4d445c0c32e6e2e656bb25f4ba29072da5eeeaa2cdd3d9dc6c658d724483a9eb997883ac62de9eb99bc54b795f167b1a77450bb719a73f52cfb4f46bd0e5e29f6f2ec8390b35c83d9c49a856f4528663d6f4b958fb1d68f27aa1adc52b2e6a1d6852368f28acb1635b63658c57b0e8a9fade6f17)))
(br 66
(br 216
(k 8 13 0x56454d541459631ca1aacc2488b5a0e915e93a3ccab0b75290e51245531911d55907a98fb464c719645e5eab28683d4d4a10483d4d524653b9119918e839254a41d223dd3b47553491ee8fa6e2ac93a423ad0b309029bade8622eab29c24cc32124455a0439d2240a8c7b91739cf7b798ec5a6eb7978ab2055924c99a4ea71d659bdc2290b4dcc290902b7798b71ce26d7a6554f3dd4a411361a7951dd4a6111f54933596da3ce7a8117a73a460eb924e2ec6bb1e0e41d4f8f86badcab9585cc1d1f0ab5bcaf222e4b5a56cb14695d0d2fb6897aac5c8b995a3e8eadc83a96922dc79ae45b944658ab5ca0431e4e8f9078ba967aa1)
(br 196
(k 8 14 0x19e5edac6b972b7053a787bc6cee4fd2768a948d95246d72688c72e54210353edf751975dc887bdb497a3e54e17755769232c97c6eab2b12fba943ae9213cc8fcbc97b2c55d0eda50ca7db6f235e9249d1b4beaafb171c6847c7bd3e3639caba193b6594f31cab97a948d91597897d3da22ad22b91869dba89fa9ea524c75cec73a2c3097a5cadc5cbcc3dd275ad4acb0f75297ac68a7a94a7ae6eb2fb68eb49ebb190c75291b3cd7214b1b54c52a74a20be9dc6ca8cbcf348981136798eb1d67baf45d5bae42d96e65a94c21d6b9564511278da95433d)
(br 186
(br 140
(k 8 14 0x5b98e58d8640c4db1c37aae760b251245d6236b7276c71d646ceb53936bb408758c253d07cade441d1bb18be63ee46198f910abb795741e6e52e37a12488bb0c83a5e9bb5c31e671dcca945ad8639d2635d431ef2f558afcec85d3c35d4f8dd0c5dc1c8da9f2f528a7924611a2294822acc25d082688f7309d4a78f38f9ae1ae7ba2cd129e86815bae461861a94b234839a946197e69288d740a742092259e5e0fab79b8b795897a6eb9a787d1e673ae49b9d9375e63aa9)
(k 8 13 0x13741ca9a0ebd0c7208eb26ef720e415e953c1236d112b8d9378e9439095329f698fae446d179b8f33731b4851795a3ea11214ec90bee861ae46df721a79873cd1524299c74a78a1bda071b14f8da87179b91d2d73b0b790d3e3f790eb3ee8654e3e2367dc852fa78afaa71d236a9bac40eda46b5cc9aa646f934f95e4429f7b4fd0729efb8d8c3236eb179285af071aeacbee424fc6bc84295d6285af1b95830b0d3b2565e69e9db5e3f550fbc58c34eca7b5cc9bae364cd2ba9890bac5caeed70b735e4359cc88d21797276d32a4a7a568fdb7021a6eb12f69d3f2349))
(k 8 16 0x83ae55924f9146431d42236b72ac695c97954e54294a9a866e41e868f93fc8a32172a1cac744ad53b792b25703b18a3d8d5954e4e284f341e7e50d19a5873a571b50ca5a932f32b0713b52b442de0e798a50d2d12f2b8ab2813992fbd953c892f292751a5eeb925668a86421f76329353644a391daddec8ca56ada3e731d69d96ef7153da9024a89b50952b5b2c4ed765b9a249d524ece75cc1c4a93b5495f5cbcf024cc8592fbd9972b47ed36d2f69388de3d53646c6a596d1e67395654ae42dca95c974309a26924e6595758d538da0e0d4d12366128732a5bc88fb5c57e66ebb88aba2f9924e5cc56b22a410ce62eaf6b936a294b9c6b5a412c6d11a252a46d33d0f32cf0793899c1e2e8f9b95a5712b28f94341e4f999e879c9c558b75cb5c1e673266f75caa6eb8c8eb655a1606935d))))
(br 196
(br 46
(k 8 13 0x492548d2f21270a5e9a4124249f457a3697a0e695291a1a446449bab0a7d5c88f234ab39c95a4e4f63aa554b44c289223d8d4d572064b2514ba924bd10e4f91ea28aa5d4872eab70cae4fa46952511755b849add7a468931968f23432cb9479d485b2246ef242e9227f3b1c74fca93f48599c2991a29f54a53d454f52a28a9ade48ed2552611158ca7aa48a915630d4a8f8d8e723e8acbc236ea51632c88b3c2a7b1b5188fa5693af60e91)
(br 36
(br 172
(k 4 7 0x12b4f5915252122e4a92714b2145d1d3e8daa1)
(k 8 14 0x759728ea8af70434791f79a0e730af79a0e11a431dcab47d3ccb23e1cc9ecbd1e33e0e6591f3dc3ea8c399ec1f54647cbc5ebcc284863bc1ccbb59bc508a1b6850d1aa12a63a2969d11e6153a755c821c8f5c92b49d3a5108d5498495979228e346d1aa13e8a32f4a920e28a8432a7479921838a195a328da2adc38e3e0e67d254bd9d490a7a8f0e638e3e26ca195a7ab71422f5ee5bef6399ee3635c5edce67c6c38c079c7af5ecfa58cea46ade8654ce327e31d2b30a95cec5cd4c39b9f67958385dc1c27cfa4aa8c38c873e8592851ab723647d19ca91b31c86465568f9788b242a288b8d8af2592163545a79841a87da494423cd2366e2e557b10cfa3ab44578ab468733ea8596a51a2284aa24ea1b6849cf71b0eaa31195e5493aadc348eacb528a52849d22a4fd5d5293a755c9791965091f46db68b35))
(k 7 13 0x30ae43293f0df192568dd25911e6655c8799d5a24d57a910d12c88f2883232c193488f32c5c89b5b996753088f11f1b48a94186a4af2615288f8c3495e57a0e4859444796e615c9f447d4a294faa90b73092b47c30d248fe45793a8128c275144fa31d992c4daa1)))
(br 46
(k 8 14 0x30d151022374948af44ec9e8190346ce61441911e312324912f41ea21c8c7144418c9f42ec97188928d2c84115f190832f0831b08307348979ec4592e43adc25c8b5b86f659aca7a0e5ba9c8c96e7714f6199611635ceb19187495ba3cc24bc47c6d22a524230a9228c2d95e398641cd264793ed104f4b94e618c87f524478b72889d925a31906728843c649216e510c8c275061839a54a13c499cc5b94e974d47194e55a6a61408286f34986352ed7192933548ae4a1ace66567a29c9605b1a794362c9bc745ccec47d725f96665d178214ab72fcb3256a1ae76a4551b1643ce6e47e76a7b448e92b8dae49b933758b72fcabae67719c288dced4f23699c745d91f5ca045154a5c8b78e986f259d2b0a58f90b95d1483d3f222367d2455915e75d3c5b9191f57252cee92a9)
(br 36
(br 172
(k 5 10 0x2864866e8111d45e6e4869e50d17b69212428bcaf0a31eaaa123a1f5795b60eb92662864349)
(br 142
(k 7 10 0x40db1137509a3c920eb3aa3b92965b76246c85d5f72347338520ea19075c87d23553192365ae3e5bce347d33a193b2aea58c899a8a8daecb3a9f6f08d50c54204fa51d6b4694346d4aa99bde48f92b5897241d4a2351f2c646cad4391)
(br 162
(k 7 11 0x11f344689425e91bd95448dee44f9522053a468a7b7257f331b29eabb2cccc1d4b19196a797b53e3641d378b8812748da0ea58c8f326f578fde4b7a2e1af512675f54c90d5e3e2048fa96324852fa790753d532ca83e2ca111abb95e44b790b5d97b3ed078d90763c6ba0452d1cb78a55dade3e11b9123ecba1669e845fe665755)
(k 8 12 0x102bd13775aa4c39d66ba848d9471689b4088f468591f4815e840bac3e9373b548af1968d12126e76759ae7d50db4a78a153f22a4921bc85ede4d216454cfaa7a76a91d63ea86db9524232e3640d19bb883aed4b40ec65ad2f5dc858738dd8d8616e23cb397c645bc5ca9cac54c6dd621634e3646cc239dbc51c0ca92574ba78d096653e36a1aaeb725e48686345434de36a31a25e439c6549cac1cb79ee466662a4afaee3653e96cb9da947997e5b82091b4d56246d15289d44f9427d7587350c51cbc1ce16b71d6b6c1dae11b518c783a9447e3679a0f6b25621919ca956b79d81dede818a18ad24276d652c6481aaa1033ea94758ce8429633911378da3e9ade69eb9))))
(br 164
(k 7 13 0x29ebca8eb7c6c9dc7c50874196368faa48dcd452c648d91b308915e962509520738da94bd2a7a20c27d107128b7309d572244cbb10914bdd614461245aeace6497b024aeeeb188fc65ae25f192a69f91)
(br 170
(k 6 10 0x32c50c8485a9e6b92f9dc7cb7891398cb818cf54c6c4788f489592373b40af4644d12e4a1908a11730b958a53934f4ecd78f850db43916ea98d9f440922509626d)
(br 188
(k 7 12 0x32d071672112e349645b862810b729b1646c02276b78ca6a6114340af43e88fdb535408799947513383a942deda7d30ae41339bc7481ae4ea2dd1b52ac447d023449d9854a2f4613eaa41854a20f1d56430ae4ea50ca9544faa1)
(k 8 12 0x32d1b41c8da0eb1236bd2b28daa441d4a5e9522365169ea52f7b2592cec091bd894529ea5c6f4254d1b4777264d1d072c5c7ed2246b2b90cb3094316f1f2b32145c3fc6cea32cda2dc5bcbc5bbcc5bc6cfaa118646c1bc3230a0450d6e55922651461456e3cd3e7d5c82dd725119625f3259236659a4da8b232c83ae502191ee8388d9ccf71874f5b94553d96610af4790659a454a24481107348b740a947d54c6490848ae483a9432aa632464c34bc8cc8686216a5474d78f95d59465b27532bab28b7b1aa78b16e6d2860e952a195875326a9db55108125e7513e7d5c8b747d2b4bd4a46d2f54c648d9e68f96346cc797f269f91)))))))))))
(br 104
(br 166
(br 164
(k 5 7 0x54a9f1f1a1a793d5e4b19dc6c9d8690eacd0bb334eab958c842c6424df331d)
(k 8 13 0x2d7812a2a514a912caa8b34859ee6058666d8c46e7a58aa31d24e58aa34503966a3aa289dc6c71a8b1d28a859ef27c091d23e83c9ea37927ac08cd5149fc76a25453d48e2450ef231e52ac6da30d4f9e88190d99c5c9dc7c9ea8a4f5871b4cda41ee859096db49273dd2247ca50644099a0ce04b694a124eb2123685a66b0da562645612d2b10e224285247225a6c275c684951453d459b91f93e045154399da6f21d449d0b811e6915a6ca2160cc9d63312910a7eb71249d0a23e850c9238126653e37699eae45b8ab1a4912e88d1728ee6499a9614b372acb993e34348b3450d22e545cc869bcd94722bc52cec5ba8727266b6c76a22dc57a544dd9a8d2f28d91bdc91a236dc9c4b21dd0734a956249c93e0446f03890bf8da9f692368ee647b891c08f7b4ae67aa9))
(br 176
(k 7 12 0x854542154a66937ba98d8a917a2de4938fa669278e8b1a29274754527a0124e1d2ca8d0ce64c6907666ca6667a8aa444f515978c395a6b690cd4ee368e89d9631b4551d4cd242bc8aa164e2947d8ea8a27b1d1e727514326a4812eaae9a92171a7510793a2f652363cf1aaecf4a7c55221eea7c6ca7c5495a9ea2c5ed2b9)
(br 86
(k 8 18 0x4ec8dde466a76b14548dcf41b51566a8a29702157a2c7d15a88696049399aa2d44c0a471246c85b342453d0c7669231f287153f96240c9153c9caad17326153d45d151871bb4a644991b20eafa78c09a461a44a8a964e2a2a524c52a9cbb9d9995c579236aba878d5459a24434873791e6abd94659e751a2c6483a5612290bcc6166ea7d5d432165d99f07938b4a97432d3578b885d5c48bcd438cd648da86ac8f32436d5659a454cd2be9e1df215a6774916e336a233e2a2dc722de7aa92eaa1891c8921c28c2c848fda4490e6f2266a1c5c59e66a1c6455e8aa7c7c85a3e5dc9eca236711944922f6914728b1f38c85622bc604852056f3b16f27186559634f8a81e90b810c78dda4979e6912a67ab9)
(br 196
(br 66
(k 6 10 0x6d57909233ed36d11f4861a48543b6e348cb435d1192497915f8d575724d1274c953511862e64f1513b2774f8daa646d8e27649e9f1b1ce49d6f4322b2f29e48bcd733d)
(br 56
(k 7 12 0xc090b334baa8a49bca7aa52348da2a46e7a912368693b4570a9eda49ea8a328c29d5154f6d2434a502b45476a230d229926a49f1a8a8f32967a1e6754553d4898523e8da9f3db4ae420f4528b3b49d4a3031f6694549d1da8a2a2ba8eee42963665e067aa9)
(k 8 14 0x8da2a910d24d5537964458d545cd2451996838b4ac439aac65b0ccf142489bed62c4a9254a15b94919a83af2c6871b2e7a69242a89f434972b4921a49d48c88f8da0e915285a4d2a52842e4ea919a924a28ca5498d206719eecc924b6b0b691669a981d087bc671a913a9692bccc9d4b49a45a4eacd0698fd156231c6196f1b2d32f25f6319a54923272f31d8a8f34749dda45ca3a491e6912548191f29f0b2ce3697a94b68498e999489b67a2453f1434f1e74525e4899b152ae29d8ea2c9c9d9279ec76a29930a24ea9486eac68f72d248e349a1725a53246d23754d413632bce34ea5245556e55966c0ad299276a91869aa462a13b0cb27dcb029924e0ab02a9a889391dabb2c939c65cd0d2f2ae2fd699d893e0569a7c6e7a5d)))
(br 186
(br 164
(k 6 9 0x11b236c319641d734f172b491fcab033b1634ed4f8d82499ea5286426cd870d29da6b4f8fde446d9a294b9a7865294b99dac447c925caf2c8b3365)
(br 172
(k 6 10 0x10b36b8b12779acd431074850a28440a16a36d29e0d28c9371a28727486a385121aba0e799512436b23290bcca2a4e8ea43579b893d5d073ce9e4dce324f53a1de555)
(br 180
(k 5 8 0x8dced4511590d3c53e2e90a3646c9dd0c8dd3ceaa8db4546764bc4bc8497c6e9f85)
(br 204
(k 7 11 0x7b997bca949111a59722336f2aaa6416f79554721d43ade43a47e32b912fb29622de2aa90ea38d866691b1cf4317327256cdc891b32661d0c99c66f249cb9aad8c2e869bc881de63245552605331d0d2548692a4925e432ac53345)
(k 8 16 0xa1a4455f0246e422fd1f2cd8d489d493a9e8e8cb4bf6a32e8a53db5514b2515023351a42cf32772f48933266f350c93cbd3249d3b515535111bc0927489271273b54c54cab0232e8a4882554d9440881a1859c8479a4442a438d29ec0e84ea4ecab8a96b24f812a6ca54c91276c0923a12da9099158c9b8d242b120e46686aac549dd9772b9236a19de81a2e46d17b68b10e94f9a8a2c7d5528a58cb18d91babcdf0228b274749ac56a22aca2e0499d448d24232eae49c939260e38c81a18dae05218da963249d1b04a8d89734a94529f42bd6e79a36751863aa14939352a7278395355471d3d378de05722951d1272e91b650d223e990d2353e83f9367d1a4ba2951a11a5d0d499328e493a868d8d21c4ca46ac46e59a8e8ab4c90734c555379)))))
(br 66
(k 7 14 0x52902b95749d8918cab246c8ca4f810a7b9caf5cab2126932117369b6919686ba751525c849ae71a49d49aec548d8b8a4632a4943466b246d5225ec339c7badcb4bcd733d093e0569b6919686ba2bcc32372703ab99e8da923192a62a5b55d2d24feda466ba7518e54d722454f8dcf457632a8c57b299)
(br 226
(k 7 13 0x46c55a8aa91439923e2e5a193b326d6d246569303594371a236912de95a7e51e4f8123769b696924e9112493e86ba5e5699a9d4939222bc2eadd52246ba56450ab248c9c93aa73247ca7c6ed33d33249ce7302b4952b71ceab8d8c732c8c952b7ab93b39c8eaae0e6655d5256929e939deab16ec3a1c54a7a8a4fca3c9de65a43aae4cd8d854de5495a686515271c63aabe0eb1)
(k 8 15 0x83d9447ecb452335d05d645b59e9628a83a8713eae46523281a2bb55144a4547d369156697936b3d2c5150ce040faa2d955d32a49c86d16ca5951dc2aba491c863f02dacf431c6d2564f655743a24e588651b9923e2376d4d57923f653a91f46d6245c9dc6e7a13d5c99a714d62b69352a293b2c681a7ec3514cd8c865cdcc720f535164e464cd8a96d8ed44498da2e91a1c8c324f2fa891f25e83d94b4b036d23f5d3a893bcc93cbc29cea52c6e7a172ab30e2a91))))))))
(br 144
(br 88
(k 8 15 0x46c1c52e5da2b7520e52d342873bc28d74eedaad16e79a0ec29333cd1baa88f9ee99d57722dc394d450e156d5541d4bdbcaaa351a63eeae35cb7a18d717e738d92727693d0d8513b55dc897456d271ba8a5334911a4a11ee56f1641dc7851334ec343894b552ae6061aaae64ad967a18718689d296abb931ec0da69a41c7da874f20e3bd5c35eea41d1b17ef3a28cd20f795a469b68d75ec719ae7327c8dd3eab1f0a338922bd1de3bed250da95a70a47d1b50ef33b56ae42de839bc8dadc83a96da1bd6fc28619728f0bd5cdad472dc35d7633edea50d35c865488c31854a35ba8bf33411a8f8da0e335466f176798b2185721aa4c85a0e2ecb951a946ba3a668492c8cd1866999a6119572b7a6843b3437a44a50ef3acd7488ef52964618bf30d2641cdea3907529a4379073093be094a342c29846548ae55b49)
(br 80
(k 8 11 0x9b073cd8d274a1a5649c93de60e2f5e62f46b75137bc93a31c8d8aab411a49ba96d2f375428d719f8d5449d4555a5916e66aea1a69a5d459428cf6255a073750d2ad8a88da96476df8529f6d32a8514a5be761a8a542dd4528ebaa88dc2adaadbcd245b9793a9ae5e85da949aaf492275152aa4eee48f93a1b70750d1bbcdd4e247571565950c23adb46b8c23ab6a21d3a8aec4bc8c73a8a740dd50a29585554c8a3f99177a91ae5ba769ab9)
(br 166
(k 7 10 0x18510258eabb9083e04ba488bb52d2486985ad8b753d278f96d23ebf35dee719d4b1a868fab6157320e2489d7524ed5b0e738e9eadea599c28ad29fa966449f3261aae34208c2b89b9c6b825c4721a69327cbdb0cd221c8db0c3092738adcea26cb741c26cd3a488410f04998c23920e10f52b49c54a9d)
(br 86
(k 7 12 0x28a40c644ed26719c40750a40846e3e99a4c7f38de4557723cd3529e99dd44097b42db63241d855569211faa9c5991265d4ba50c9340c671a1e68fa4cbd16e50d7b6d0ee4991f40a9441d331e65ec7d26712dac881bbd90ba7a16f2610852c8b8adc79a4cc23cc9f2f6c334a7402e4753cc24889350da946569388f30618ca14713488f98591157baab31916e429c50315)
(br 66
(k 8 15 0x11f29e53d5b8cb73812968f95f71564a195eb4ab31d2f3152f241cd241c69205698ee545f91f3cce250d1f408b7153999eee720e24d4e2fd471f156af186bcd24ea2671f2bc939339d95f1920e999333a8a5bcd24c36d1f669c93d3c77e4475c648f93330db447ef24ed260e30cbd077b0cab3aa445e9c48124e7b8e6a7c1c3090255ede9bade86464c894fd09845f9024ec9a47d3b1f74f30de4a497e61b023dcbf30ede5d9d44eef2a48d78c8e736cc33494f30cea9d8d830af495a8677a32bf23e39b0de649d556e435cb730ebe4569e4deaf195a54997dd4526daba94faa999287191a99795579a0e4dc696d41cf3133b6e8461b22c68f3b6ed4ea42c619d469187491ef912b38d16e79d553a54d590d250cf3a4dd4bae34abd562bb1)
(k 8 12 0x5b4b6a949db1aa2a74aa955c6945267554eee423ea5c6985267554ea2ba907529cc2164690434791f5b9854a4644593624d2e614088c9d5223cc9f30c558c27d2dabd09d30830c1cd2a51164793a2ec93c7d4a1e69d2084591ea516e9d3083bb0cab489d4920c78c9224093bc6984246320e519d0891c69d4124393e8ea12e58e6a7d0727530903792e8e72cf1f3432b0d749d3ac6d0d8504922c61c691f4ed54236a50c275d0b1a49c639ee999078fa953a8ac645e8b7d3e3e47c77adeae39ca3372b7a19372744e9cc2963e9723f6f8dde4838bd8ada4e375))))))
(br 84
(br 86
(k 7 11 0xeb13a7589d40d642cd3623d5e759a42fdd63cc711b6679855f4511f5f826caf37a2e53c9d9e911e69783fa2a81244614792f3584ec9c69d3c5dcee3e34cbba1ae41a522388c099e714e945a88a2adc48b3cc2cd)
(br 186
(k 8 13 0x55d4f28aa5a9f1f0bf7992783a5f670659a4312e8af46e346785591a52b2d5e4cc93d5d6e1367d19465a357611e55d338da9455f2e4cec65d0d28d5fde4488bf1a4fa468679f48d30d945d94517c935b8af266a565a5e33c5b956cb19e3e8e346afc4b5119e5d8bb19f271d74f1773b3e86dafd224cc32ea727ac85d0fa46924488a23499428e659a20573150675291a0f6a5234c21bcb90a465288bf17e7d408af15e40a9457b3455b4d3232c5fb9c0f47d668b92882910c7752902b716e55d07a2b3ce20d62890238a945b86f2891b2dce23ad02bf216758b999b4d0a9d)
(k 8 12 0x1ee53abc1c55e55d4a9d4f51511f5b966d328a46d6e2ac73c6d3a8ab34559722bab93331b9e82add7995c58d4f53a850c28a95e05134a749dcf434c5423d4a38d372755e50d5661658b7275a62373d4557a5156d6142ee3433d455f9455b8eaafc2eadc4b5124e50ea6718f733e6e5c93b576373d30ab88db2dcebaec5433702334d21cecd4c8cb615511d6a2d757152a74e25658d2a65cd7497a3aa984db2e6e1a691558d35ccf4658a238972c68419ea750bb1)))
(br 92
(br 72
(k 8 13 0x11f24c851273b39c699aeab22a7b92671af4358fa8691e4ee3e2cc4cdde939cf592668fcd586275a627a35bdc39b8c8aa4d7af312630d4e23ea70e78fa4ce330871b0c59aac619ce55ed4ea1871f1d68f14ed72ce2a47c7518e2adae59dd46b8d759d848fab6ca17e61c7c6d98655b5c5594e8f1aeb39e849b0c61b9d3b1b166619335f9a64d53349e0e36dad14e6339c61a3e3635c5adc6bd1aeab1d6c35189d26e49e668fd953d1271556d0c16c9f5597a454bd39d0253ce713f39d328395b8f498ef39c428f7454e340966ab2ca8aaf6d61d7152766a5b54f49e8f2f)
(br 48
(br 86
(k 7 9 0x4ccf32eb2f25ea391b9ea2ad706f8da5e799ac4994e6854a2ed021b76553d0a17e28932b730d3a8f10241f1e24ce25153f859574bcf39b839add3b1f2664cd3a55e2a9e8d749c93a764cf2251ec38d5d4bd97e61c56cb43)
(k 8 14 0x4ba7aa527436c73b0e3e47ca76b8d3a1a1a991375389924dce5ad86684a7a74aecf54a24f4355a145589d1afbf2f8d73a86baad1666a3c498932153226a49a3e49d339de84aea3e9dcf46397e9d528db7393349cbb216d71264dd3b42afd5707049dd5b54f4aea754a13a53a3c9fa6693a2a996188505d75a668f1a623d1566a65572f2665393a2157622d86186850e29d5fbcc9f9e69792f42c42a74779ee7991597d9cd629cf762d654542490a9d3e9572164ce9285186e72169a98b99a3a932bd1e53d071e7332167f0e38d9e7451e6a7d5e3e4547f51469d5dae4ecaf29eb3a2f571ce3de4e8eccc93915b18e2858739b9fe86b7))
(k 8 15 0x19428c7997a9f3ec54529d45296b328f3294d21ee81a2b7561475d76929d0ca5288b1fca53a8f757455e344d20f3d2d64dc550a26422d6e9e8b7aeb1a854e9043dc81a94ea9e8858a85d4eab72953a7113a45473a76c2594b5a7481a943e8ba19ba95a2741ceba39ec21d6b7174a5ba8a5274928520875ac22fd15baa15039913a596ea5687f1947516f750febaa14821263d3345ba746da2c5baca7d3169e9c6c338899116ad1544dd4e4ca1502575890e2317154f4751e8d34ea646d9161add44593aad23e208e285839375d48518623d1f4c94f596ea49d0b1b0e240ab43b95a34c8238c1e90c6ba1a7751ce221502b7ab89d1864113a49da6619c49e90a817982dc499d4a54e9c44e85b9d4e255d02852ae3dd070ea854e91b55e2a20e7117485b2dd43381)))
(br 102
(k 8 12 0x2bc8f15e9d1af454347ba4e8ad84738af276ab3088fc0903436a223e7ba751526ea2e048f91d499066998486d456f5712613a47a9d8642d1513a4904721d3b8152c419ae3dc93479856e4cc8f55847af28aa9c8fa755b1b2b24ce4e4cc3e8824909e61246ea133c9b0a61bc84e8eb30adc8fb0caf2b71a49e2a49c7ba16a34309238f1a16e57e34ea16fb114e4191e0f747adcaf3895a6114e56a453a2dca1acf618a871a76a32f)
(br 86
(k 5 6 0x9313a8115e619849e8c34e87f309a424d7a29d434bd86910e64b8bd1a71f3f91b498659854ea5)
(k 8 13 0x24446d89c087192431d891b1465d215233d181578b329e4e6c49161c544756b7992732eae38e8649e5e2a671bcd5750d2fd8d442096623e4e2dc6916f4557885addae3ace71ae9395eab638d71d67d11f2bd27c0892a8d14f31d6ab699271e759127ac8d7ac2511c4faa2adc4bc599c4fa48a4cba91fc0879e04e2308af48cd5869d1ee9e8418fa4f40c854e87d288b731cbd40865883b521481103da9026d50b3d09bd5d9638cab2cc71b0e3631e0e9dc0863a7461a4e17a35d871bc0cf52211e86a9ca7c6caecbc2fa7640d5d1c7455792731d3351556cb23e998d74cd3d38e3649d5d97b0c52eae3f92799839a0447a770211e38a76ba38cabde447a768ab7309272669391f49d9757185658caee48524e42f658f070b7659865bd375ed0c24f754292738d375ecbea2a5)))))))))
(br 164
(br 104
(br 142
(br 166
(k 6 11 0x4bc33ef6685895c6ae187b6ae337b796717b9ba7b6f58c4f579d0d5f322fd3b142b7cdf031b1c66c94750d3b58c84488997470a5bf12c89075bcb5cdeca55d622deb19096d0b416cf432ac7033f)
(br 76
(k 8 13 0x894f4b140c9ea5f0f1b24bf131b27e8793d8d8b716ee32c49ea06d9249372c53d5cec483a1e8de442cbb15866e52e7a9792f55e062df792c4b6a5ed91a6639cf3d8de64638839b47232483a4ca78f839bc8c34491f296a70d32a54e952967a47d61234a9588c4adca52cab7879add527d0655ba344491b916cd149f8c7958a3b0f6d5f5459b817586f31e6b71a67398e5bc6e7a46d372373dbc8ef55d0746d638126e4ed3718f2b83a3657c95dbc8d91f83cfc48d6e3297357d88b7adb07332c4adb1b55f0241ce718658d435b8cb2deb71ccdd3db0c5421f0716271bce7631e7e34af39e8a2a3cab21ee331e5f51)
(k 8 14 0x1570f3b2a2a3cf0241cd990cfc6c8d2beab232ecb2b171b291b6c9a190b332f3623be42c0cec16ea8cbc5bd0dc62a32f63851a0e891a48aa7ea95593f5c9433ec5bb2abecac5ae165b8cf54cf63630c5193e559f473a240af5b984ba2ec9f1c6af3a91534a54558fa4a99aa113e1a55633e362dc91b3e8a20eab516a2a90f33a92f46cba910e395a76287a56645bcfb456caf255d1b66467d167a0ef5598f7da8a9493891654f7328a995a891b2459213d59a44f2655215c8b124252d15151df5116ec92da8aa8ab91096503a21c72b12faceacac928ab91a848c554522a544ea2294b890a3489425454a391725094a510de85ab65be8e1de2a2367740f324f4508e68a50d3da8ac49361)))
(br 162
(br 176
(k 5 7 0x13d2569ecbc4bd596caa23dc7bced63211eeada7b1b)
(br 86
(k 7 13 0x4991a52e9c718c32963e6f0691842eccf9ad4ca1cee3e47e4230ca51523919e4d91de4678b94ad378c8c31e6930c2b78f86932d074bc5bd0e476519e4de360de9fe248dcd42ecf2b92ca39a9ec32963e1a4a52e6422dc28ec48f99f9b24c7b8b7a59774391ac46189f8ca992a63e162992a646908398cd4452a462963e48d96ab89348d0f97923152b94ee373d)
(k 8 15 0x50c7199e546d6378652466b070cacb1424aadc0fab757cec4a922c31123c9221ced93dcfab90d247c3c9946d58b3421d1225562a891b9e88fb9c65c1db243c57997070614aaddc64bc8dd5c87157072dd9ea50c23127d288b943eca284a514a64c6d21bc846cf265236a519a6d588a5326a22945089dd454b891122dd1b6688f27626a254a1bcb736ac450861a254a5124dd46592b5453d9792f093328dab707f26e979b56ecd16e29cb7ab8f3a1b0c594fab9039544fa34912a58f86d54457a0e9322452b643356ef715e0e707698cd5b986b1919234d5a116e39d86d9186890999b59a5c91f61ac436cf6364f4bad463299)))
(br 157
(k 8 16 0x1a1173790c724e24a18f79bd8446ab4bc885e857934285ce8a1ab6b136464d46c231c69aa36b61c29559b7a9779c4834ac55156df4a18859eeb132b51b089be8499de4d95450a4cd5156db45c8a5c48752b4690e6a5589873bd372ed8130eaddbef2624c9a8dd45c8ea47d121a44b8ea56ae428d728da947796ecd588a118ea523eb96cd34718af2e60e163071ce5bcde3616eaf30c5f8d35b8d356ae68715169544d8aa3338f90f918e330c63973073124df63438a91f39c799622c499e49a48f97d52eeb9d1e673a0e9be1cab8dcd48f9ce658af83a862e456e043ce42b49d471ad63360f15d08515d4528912e90a092a5246eb896c80fb9dd0da6ca0724c9931f2d6b320743a8c646192b5c8f758596a69855445bc3e5e0bfb3a3e47d66b917d2e63e32cbf59b0cb79895b91f7397e39d61ae91f25eb3b4a96373d)
(br 172
(k 7 13 0x61cf49993f34a99ab4cb27ef39ec8c5c89bb0c28cfa5d42567352d6e5d3c90720e7942ae5b232cd9079d2cbb5c99a5d0bb4d18630d7285448c3069be90a2deb9ba95b3316ebe85bae6ea56cdef321242c2864cc399bcd579e8a195ab930c5cd8ccea874b1735d5d6cb19)
(br 167
(k 8 13 0x5dd651f7535847d99691d5c81a3e90d3455a6e9f8fb4651f48e6b0720e8c8b790cbc33e3646ccb1c63bd0a4bcbc8fa666c9634d9092f25f1b54c3cd8b4790359cde321634d0d2ad2a66969a18f1b97f449790f247424bed24bea253487c8f037d9e8cb1970f25f339ab0c6bc75b6897e2497dd5b22fe24eea52d678394b97cceca0b79bd7d4754c24e670755e2a46d2f24697a3c40e5eb325e6254d8d90b56c7e7a1c7070a979a0f0f2e2bc91fbaa2b339a94727f1b3432f1ce6c875294ad58d3642b914765a0e8d8a8e2415b3358d36426549591bbee8499d46323dc91915baaa3330c765c3e6acd)
(k 8 12 0x9bc6c77a6f431de655892b6be4aea69191f2fd434cc5bcfe9b2111b55e6e9fa87190b9465e6659538d9814ad2346e9b3d2162dc3991fa1b9c366de5fa87378d8f322a7d26f6f2fc4ba2b4387847dcf6f2ee673524650cb79586468f751dead23699998c4e15550734d908b7685518c85c943caaaaad286249738922a8db62089575cdd438e376111f8dd366a1ce39e8e2656f2b16f231d12e5325c55b33246b7af28a83bce758d3666a8c8441d326245a53256ccf425f6a31931256957726c22f2e89d445762112e495a3658d86ea4cd0fb488aa64adc0cd6dacd))))))
(br 144
(br 88
(br 86
(k 7 10 0xcd4dc77cec9190fa18774fe3e55cc3b5cb79586f48c1ce3ea52de6ec313b66937528bcb35123c8535792688a890c2915ca9c4ed378da0e2cea71d6c39791f1c677ced2f0f73992e66cae9b4f1863be765bc83aa675a777d2867794e5bd359b33)
(br 166
(k 7 10 0x14323f3b25e9d9ae47d5b668cd5bbec66a7e26cb79d851cfc8fceed6324cd2ddf6a71f623e3619e0e2947da7f6f092459cc64a5c97b356f4f1d6a7885cfd4323e7b8d88fa948fb25e642c44c7d4629f1f1f70b38c95d6d6ec3216324eb1c6c3b793b5d852c1c9b20eef236d313ea388f7394f4313a276de8dadd9b33)
(k 8 13 0x2ec97a76cd2768b25e19a3794b2f4794523e361dd461cca53344e86a47d2b455bb0c9792b5bd3c75a6641e9e23ca32dd8650d162e48b1365c8d2c35d92f276b708648a946ba9f47b7907246f3276b78a8c312e50d14692444b89b348bb5e4a79857218661489d40c2795c92265122bd0bb1a762bc97b48c83d3cc2a51add475a8a8e88dceceb16e23d2ea5d14cdb58afa569ddad1642c779472f2b71b143bd8e686add863bd0725e1e63ab7a786c9bc77b24ada943c972b77d9374ecb79174f12f1ec8f3794a2eccd5bbec738de42d4a19a1d1ceb90ee955bb0c925151d276a2b4e7ba1b6b11b4eed68b3324dcc9d490be2b120eb1dce8eb4eeea42d5bbebec718e3238e326fa71892f56e1ac32a6baa8a41e3a4bd45c4d3c6b61)))
(br 92
(br 86
(k 6 9 0x99986851b661a2430d125d14ebd0853091f34d12a525e1846693bbca2515276661345da240ea329d4558669186294bd17512104618a71888289228a1b0c52933d28e3b6886f359)
(br 166
(k 7 10 0x3dc9988442914618f242cbb5292f136c34759226c73a4442a9472611924bc8a10739e676d617621a76d2da390c2619a41896fd8d6792890fb30cd230eb257d432dd923ec10b245bb0c8d987c10083356efb2365ba9c1856f331ca74979365f5a64cc72256b741c95bcca1943be916b2d9)
(br 176
(k 5 8 0x427d91b61a74959373ed4f8392b2af1530ea792b61a756e4acfb30de7591f60c27ddf50ac9)
(br 66
(br 216
(k 7 12 0x13720ea9d6450ef31d25638c91aa7334fc6ca3e6bcae0e276a726efb2b3330efb5aaec37993f4ccbc9a499b26862de5deafa13665f6d26e5dc95c2d53838d73246d9af072de864ccc318779365e625e5f751ae6483deb264d0d6e4cceb335e642ccd3ae5f55)
(k 8 15 0x4bc99aacdb216c31368c974979864ed812476d3096dbc9d48ea76bd1862965dbcd1d35efa46d074bc979d461af6da5deaa392764ec9d277692777955473b9276184c39790730e2a4ed3ac91364ea5e2f4bca2aab8397927715475e6691ee09bbc9b36d8396d297432866cd5d6e13685a24618c3a1a177920ed979d6483907565924ccd23bcceee4a19a4bcda5598e95912f64ab29d364b78d250eb379be92f1aebd25630e3e4be66a52665be5e751e630861e4a248fa664cd07348e3acde4529331cab2d9b6f142177945676246c3b188b53cc313330d4f1ca329d6491b41c9dde44d9e715349c127483b644e9b27d20e5b8e3a1de6b375))
(k 7 11 0x16e7d1e4489d430eb220f0b0c2ef18719d0a24838f26846144de497841acb640bb3bbc8eb8a89993383de42ae0f153493b648c31cebb266b79335d8d897ad95e46a26f792ec1c1a4fa5e8c3286f230c83a1f0b34db2f31b2075839e6d9274e61752e8aadeb375)))))
(br 80
(k 8 15 0x18f6f09d97a7e95aec95d2c59b3495a2c4be96b799b4f26e1969d0cb4e915dc8e4a8a2a5119b597d92f276b799b8919759a7d846c94f28e52984a8af273b78eb35c8b16e9dccd7631cd74ee2b7529e295b2664488a2491f653d6e4db6464b135126e998ef9dde6ea20e4bdf6c94542eeb25b712d9b08d4998bebec92474f233c7d3356d1d431db2bca944899a8d2da2dccd5391da78e7122eca7adc5b9d42dd336c907bca949d93a2c9b28dac8979974f3ed3314a53ea24ee246b9128a93b59288bea775123a9dc549d1de8b25f4f159aaada53eeb3364a149d8cb3248b29e9e31df63ae6617665f2512176695649110a7da9e1a666cd4ed349b84e9a45120f5922e9e1a466d6666ad)
(br 108
(br 78
(k 6 8 0xfa30c51a2afb4b0619e4c910d843cd34d0ab2072eb1d6c3104fa1d6c32ccb71362112bac9054a85)
(k 8 17 0x5fb0caf0af10d8461a1457d34189765f95616479618eb4da540d424a342dd364b956853089f3ac6123a492347588d8ea14f214457ab25d0936114e8544af42ed8e4757d3991e6143caf3455f44211eb74758523f7d3088310e639f422ce647a244491f4ad161cc95aedf62116e21caf22e9622d764eede61248a9b03955f47dade1e422cfa449243e8d4e62f2bb5bc5b91e2dcab23c121c9744591e31c9b1c8d4c21f6bb5bc2c974308d4438920e8c8611ab241ce6e6487344d66ea176891f6a793bb792fad98451e6e4dd135913b0843530b26c226653c893263fb111f20f4fc48c34ef4247d9261a69951ae63a6f991893edf43e9064492426c353c87591e495f5792c8ab44884cab42ac9047d8c32b8c3248fb63863aaabee84c99b91b33cb755827b0cab10eb7479850aa5))
(k 8 15 0xaf2168ca24489d43e8a2488ab2bcbd11ea5244c2184eb89137332c3b6aaa26cfb626fa156838a597db45bdf444d54c2224ea850a5244c24cf634d29e30cadd15961845da6cef0cab7136778869a4ad331967da673b56453cbb085d6578bb618c3528af34dd49999b4d2863623975ab35542a748cad24892a22491c4879a46ea3ec4f93657ccc75d3ccc93ac3065839e69142c5430c44b351db6aaa32b6d6146191d7ddf6c22779525e3eec3851f69f91f9ddf71224448ddd6d2d652cec5794a48ac21ad1483d3eeb51)))))
(br 100
(br 88
(k 7 12 0x266a78f3459872309b9a8912968b1b20e43cb7a2cac5b8b7148da3ed4f30ccb15061c2e562853d11e7dcd6364bcb78e8869f6a7c6c8d94f85cac5b8ef22ed6245f661a9f1d1ad846189fbcca32de7641c9d8694ee369d0caa9186919a8c31948d986959e91b1963a3033b1df4f2664be1e3de373533230f02b4cf443d3fa191b5bc746a2a4c33031d1df3d0eb8dcd4434d)
(br 168
(k 8 13 0x27f2a913293b192ab3508953e3e336462d76d8cd143bd23a1a7e38da55b65f1d1863cd22664c2ae9378a8e350d3f14f1c6fbb6cbe3a8523aa1844c7461d165e41cb712e5494b2f3091f41d2213d6194a66c7c79aaea1c8ca2a4687cbc638ab20eb732c8f98e71cbcc20fb7d5092f41d231d4c83eefb2f454978f79dcf50b890f7296576da9da9f2f8c8f732c8396e778b743d4b40efa52d03b6cbc97cf63b6113726453e5e2ed963ee874591848cd62a5f497d3ccaced4512fa794f2dccba2984515e64ee0e6a53b2974f97a463375)
(br 176
(k 7 12 0x83c2c33de683c6442e1e366332f25e9da1a4de8a4ee7a30d3d9ac6c43d45b2a7b1d27a2ae30d974585831e1632d6f0f97891294a796ba2e84978eb42a7417e6596f37a2d96324d5632174f2333b081a74d985ab630d3bb2d1447a764be8b3d8d94d4bc9bd148d937a2d945b92f2de8a5b7033d8e984858a2c3e5e26c2dd3d1a8cd4cd16362dc99244b5e063aa1)
(k 8 15 0x8dc543668b891d6a2869b28c38a8a55944ce0e58e37151add497ad34d27a4cd3d4569e4bd3d1371561a149591d53cba136fb42a9a23e9eae48e88f8a99442e329d4c8a2b6447f12a6cf447d73157986126ed9454958619ee246193a4649d9762b7513bc493d8593b3aea647d0f618c74563a9927a9ad348e989464a99e8b31f6b98aa16378128646507959a5978a2c6c47cbc9ec1f125148cd9461c543ad456c8ebb28d6ea2cb1f1ef432be879eeb19d6a7a3b1b1d6a7a3b0728a4d69e8ecbd323dcd929e8dc74a18ca30d73154f50a57cd2c748dcd69b911b251636879818a86d09b0d54a368ea613643a945114a29b475309456ce445146d30a2a4d4ea42e7b814c8b91ded2b033b3228dcd453f033d4769a5352f645812da3ad228eb324e883984910c22ae445be0573150c0df63a6652252875c2c37a66b75ccf50aa1))))
(br 140
(br 168
(k 7 12 0x685752448e897dc6ea1d69128a669855aa90c33aeda2f4a918e41a292f35c97a74fa2d697db5852063ae5f7d10338c925489dccd0342e554a294bd8e85696e6198f4525e5595a3cd2f6184eccd6e41c99cbd8ea54749991f5b93ba197d97b34c226697b34558ab97b1c568559c73397b0ca2a5e3dcd7a1af52299)
(br 72
(k 8 12 0x754f48a8baba95a5120e41d0a56d64348695d4adb2a7aa92fac49751a90ad91ee91a5e34cc3998c730cc239cea39c9a9571b41d2f4e8c723ef34bca2c6e7a991865690a3488f2142eae7121ae7b98f3d0d739d869d4c8b927b4f57435d728a93a99839c52578911f5cc54c4945236c34ccf5e78102d5f54a3ceea1aea542935595891d648eca35d651add459a7a4ceca364ea1557a8516d8dad252c61b293aad5c8bd4556519a1add44f66653a145eab553712b235d378a91b2b345b293a2972f4d4af9e69792f9d99553e6b896c8c71ee8d883cde8b651ce838e797a753361)
(k 7 11 0x9dc6d4525f3f29ea5937a2e857125e8a945b286c974a529ea59efa5457420c72e9f4a7a1428b4f6ca949d1c873a744eed6a792f45587a1289654d49fdd6e2b90b9859c67b94f3dd4b26a71d17422e49dd16ca16ea3b3485986b92174503d85a8ea54e89bb362a99)))
(br 168
(k 7 12 0xeb17162459a668a26b4f1223ef12266eb4557853e8a9928aa1a4497ac58651497a6a996bc7c2a503a296b9e92f9a89d16e99107a2a7aa528aa110a9128ab1c48c4cd430d4b3dd886ba6f352d6c089954a065dd16eb2317a215424f522245950494354248a176210797a7b9920e9ee943ceda50963a91c68698e2dd42195238921a0933dd290f4feda3271fcaec5331d)
(br 88
(k 8 13 0x13b2948391f61d14868aa1173d52ec45c92b25ec31174fa2e441d4822367545572528b19d4a514b45c88a7ae491312651b420eb9244eb0d236979715bcd4644c2184cb451add44f54f27b351d65ed47b18bba2a9f3721a9b9162dd862de9f3b8d82dcb2d3e37378a8d716ec353ca7c545bc2c29f354f56f0f95d848f8952087530d22312606da755c8fb13b8da8c30e368f23626f0f3deae99ade6a33c48a74950b78da570f1864e92b1f2669fc8e7a3dd0f236b4d3c2dd1aa719e819372de1e9fb0e3b4d0656197a18665186752085ba3e91b0c8da46bda28468ca35ceac31c6bd0d75e8d75b86561e0435d6e43d865ee463a99)
(br 80
(k 8 14 0x23665d14868cb575a5a79f72f16b3ee8b3b4d422cfb16f4fa291dd2e4446b120b79a9443aa8b710eb911add46791b1af0f4ce6a08a28e067a16f8da074f06aa714f818ed3414f5bd150f958a53eca2d3e362bc1c91ba111b374d62b611ae35c79a1d4e2e50d3ea661d6b74f9334bc8d996f7286d75599e0f66badca2474ea2dcd74697d29e97dc5912fb81087a9d335bcf54a851e6558eb514bea8ac8c74878a2dad7953e36d75b8e72acd71ce97abc85a7a4bc759aa9453c758e99)
(k 8 15 0x28a0bb3526cab5c885d149dcf54a4f453d142de6aa2a95331b27a8582dd4a8dd174227aa5237454ccacc09731529ea690a1868ed3485d08bd1ec8f257751868ed3485c486991a4f66ac3166bd4c8bf26e91af4cf8382cd322e90abd11a4ae6aac97a43d32c30ba42ae5e641ca94351534b351861870b50d7a5291554dd41f68f9793d8da0f8914541f1226c53e6abd294a9ba8d48f8c3868a59e9a58ed344f57a30d3d528ab5ca16e243418e83d16172b04dd3bc9a0745d093d25e9dd17121ae879cec32f5331b2369b8bd2666b15b09073cc7d97a3fd0c7997a52c2c8d14a296e2acaa4c4a3b4d0bd1d4a5b894528b75534a2ac8d42b33d4757a549b14754a8512b28b2f46d8642d1b6388d3133d0c31d5ea672291))))))))
(br 168
(br 140
(br 86
(k 8 13 0x4a944468e49994e810932887f29d02911271df3340893a05a11c933126c329ca3451b91c8a2cd2161d7271cf375392350d8641c35bcc4299b5724e4fd569bd0e675913bb7863a44cd18ea528a1354ba11c8a526e669c46191a91b892709b93d1465a950236aa5234739435291a9122693a06b2d1157288eb44ee2409331d640a743acaf9993b2bd4e68cdeb217f5317b3748838cdc28a759a59c9993350fa25119a6092268d640e693a6ea7759334d90e48a068aa90b33998e39cb72f4c7408b731cc3309a224cc723e99af48589397b0d2214534ce663944639c42bca2408f431d0268924288e212651126591a9432ea44658d730cc78f8cb18649c7f02615291f157072a64e9574313347d8620d572f0acd5e6f8126e1851f65927838f797ee59a99)
(br 76
(br 176
(k 6 9 0x14719628681d15ee5962b2714f30eca1af5d14b7930ea653cc75168e2dca553c60b0ebf371c61ce5ea4473b362a35c6bd94e755def2f)
(br 186
(k 8 13 0x8fccc8f88fc9e8a32cef49c65c7ce7998d1324cb2668fb0e6ef30cd49e6648e6e2067ba3f3713766a4f33608869ce8fccc39cb7668f747d4b3765871a4f3319661cdde7571591e7159394549d237b8db23a66adca2b0e3e28af713a59e8a9bccc61c7dce42cf76bd0c16f3b39d66b3a3e4dd1f24e57953955b4fa59cadced1f39c1de6bced1f39f736d1a239d8395488a7bdd1f38e3a217ad684856e49b9ae8fdf48fb4259f7242a759a49c274e331e6653dee93a154b2f)
(br 216
(br 94
(k 6 8 0x153133718e754d67a2bcc4793b71d5c49c8fa988fc2cacbde8a4edc7430f723ea615f3b7191f32d8f2f)
(br 220
(k 7 14 0x24ec79264cd6b5e460c34d79d852de4a2c34d765865ccdce4f4caced6b8fc1cacb4a20e71c76fa1872a42d1dc6d0c8e9275ed8f23f7f22693a3e91edc53c76fa31c9fb24b3adc99a8ac124e89af686b2eda4eca2c8c86c771b572a691a7623f534349d38e663ac7d186911eea59b8d19e96b266cad4d67a2bcc59a3e345953e859eae8f9cf6d6552247cb7b8e3a6693b2f)
(k 8 12 0x2749795242c9d5bb344993a7d1931d0eaa291f8e8479747ba34559d59a47497aac71b0cf33eb441b48d668af8e87996e9d3e944618d715f5747c59b9e5e8384793ac979a445495e4bd560d56e2756d654822a77d6568a25eab2de3a6128a345698e9456552223f9524e31deed092fd685f52a611c72aa51823272a910af54798911527db693b44c3ba44648f36193332e5e511966386a449854a50d03286f71ef2723f2f6693f38cc71aea18cb839e73727e7bc8c2adee8ac9eb225f7d2668696bb3db486e37421af7f7059110b9faa66586b225ce4cd3f8fdb4659ce8192738e3f5d18231d2748c572a29c53b8cc71c66399a3dd0764a44be8f386b04559c632e1a329863a85)))
(br 96
(k 8 12 0x55acc9bd9d1f10a44c347994353943a98eb5598f591d647eaf811ae6190230c85dbd1e4cd8e29d5649d431e661a15b986c748fadec08a1bdc75a9e4e548af1e673a9cc249d2e3dca1ee48fe04abaf63a5ad1f42c89127329432e92aa720d146591fd390dbf899b2ed64cc54e66a2a3d0dab8ab9787bcdd6b55f0214f374349992639d4eab42b34758d715eab2666b7b8853f89bacc6d8ca8f3a86d1365d1d5261ce1cc22391d659302dc9943acb231c82c093328641dc974799ce850eb208ab329d54e91)
(k 8 13 0x63d4f29f272a71f1965141c77242b3499b4cd75b88fb349d2a68ea958f07123638a9a6e8f24ed7434939871f6589dcdc8ebdd1f49c7bc8d6f57166618af23ea52a74547461b35961536528a52ee461a3a3dd9a855b8e314ee728acb1eeb75ed0c578af4e88f47d4a24eb711eb36888fadda64dd2747c3ea748f9339b89d93a958647c3decf4524e39e6753267375ebcc618a9b68e730d228e967474a5ea8ae9f461a451d13fbeb377238c9da4ed49f493c747ba4ea51c685a457b2f)))))
(br 176
(k 7 12 0x10326f0b28a40d0a4a922a721a8e8c3ca927a2e8427f0b10b156189fc2cf74569eae861a17425106bdb475a45452771d5395d49d168114e29d224bc49e5e3ccbda79f43ae6e3064e97a9c3066e8b409374bf42d928e9d879a07270f3a1a7e97a776b0f33064f7953879c9c81cfc9fcbd8659c48567374fd3b2432fa79272ea5797a65cbebac9)
(br 186
(br 100
(k 8 13 0x1b23aecb331c6a7933bcceca99033666e4ccb3c9e8a49cb39dbcc939662ce6e9d9375ae8acb2d699885b0cd120693b063059b3353f1654c77cec8eaa733bc965b3d5ca7aca44db2659572ae60c47d4d7bdcdb463a6ec32769bb44b8d3f1644c57e3d651e69ba9f3b598c5a9f571d6d913a8ed96cf2f30649d222671349d4f4ed4a5f465a065955f372f35338eb236d6f54ce38e9031ee8566891afcb724679b3c48ccb52bde8b43)
(br 96
(k 7 11 0x3344994e2ccea9113b474ba85126638b324ec799859ed50d68a346c875ccf7231ca7654613463a1eeab1d635dcea7489271375da4f3324e2ac39224da4cd272ea9cd1a2a049985147468a67b926ed9b6b025bd9a4ccd92ce68a0459f6289266a9a2e8424d1e4cef26b927b589ba8ab3032a2de5e626f8b18ed73449b98599de6ae42c83a7e93df490a475332a539a261cdc99b2a5eef268d168759)
(k 8 13 0x4cccd12438ed4429b918e852c8a2c7d671ce843dd0b5929e4bce37128a28d7e5592763a0438d5e514c32cde618652a8c4297e59bce863cd7197a4466922408b719ba15c48138893902a52450a8d2e21372147d65742590bb28a24cba5e1cc99aecabb1c921aebb31d0a8118e2cc6a30d0a9152981514a592452a153ad91235655399a6e2ec53afe7647c52c74eb0a2af2fb271b2689335fcec5d96e5157f37799231d6bf2ec6889b4ed375fbcc7199a9fa769b91593adeae4757156440d145149b3ade65c54fabcdc4cd033b6584ce8a32d3b528bf8ea04658e72157e275652668528873afd22235a3591c68f8cd9ba4771a1871e848ea26a7dc471aa64eaba2fe9e53a065ea9)))
(br 96
(br 151
(k 6 12 0x1850934292a44b42391ce511d68108f44c55abe6653d4e49da22ac28f441cee444b25876d133a991f29d8e29d571d16d205a23ac51325861e6c342d4e911529b956cd)
(br 171
(k 8 13 0xc7539862ed0399db42349155b342bd874513323d67559276393b6066e47d67a2e84938739372744cd70ab99baeda49c7ba6c6394eeb35e3a24e6ba9c8ed3cd1a288b13773b44539ce2948a044ec66de54e3ad1d244cd998ef1de916193b5969ec929e618cd1877d226b2afb3754cc799937176c324254f168f2664df1b6716953efac6d0cd7d888f2a69fa6ea2d9c61a6ea2d0da20c35dc9c41d4ea7987371ef231863366e6bea663ccef359)
(k 8 12 0x344ac9233311d8691e8fa9c688931d6b7126ab9992739d4f931599988f53953277a123a23dcf59266c9c9ec44ed4e216ab51d6515f5399dfc2be662770d15e3be769ed4c8f8af2a6662ae4f4524e61cdf264cc9d8c3a9921ac953a2de430e8a9bc7c99a6f6715e9b8bb9dc36fef322649d67a2927a98ef868a9cf4a295393a8e8fccd3b65899c34998a75bd145794f531775955399aae0f6b28e30ea630d1e86965a297d186914748fd17724ecd71d71d0e7558e753a44758b735d4e68d150230c999869147461b348f9ef45648e71ce4ce0e3ae4f7d14e61d4c60e666898639e167b861ccd072bd4f371274fe6642c5bc1d4e4fd8668d16b343)))
(k 8 17 0xa3121336fa32edaca8f70a6e24ef42a516ecaa3a47742b8a545b8cd14a34468f311f2f2dd7a4eb64a288a5297a267b9114979956596e5d266bdb884eccc8b0bad911ea2af4a2a912f50d3f16e61cedc620f2720f33196a1cbc75cfd3ba98a912b6d14697a0e911e65b9f4cd09a54d3bdca966e2dd8e133a9bcccba2b244be9eac8920fabd27451944388a711ebd274a2890ab3de5e839e63cc7228a45b225e41e7630d2f9393ba7a9450d4f28d64a194397b349f90379a447196e659e641e6e3cd079d9532de7e54cc72bd271b31333479b0d4f3465f6d11648c54a192a38ce2488c31d16e3ce9e4bd9a41c83b2d2f93d75922b33b1932729e108e32267d47592710555790e32c9d9bc57a2d4a0e7534363a510a35f9a65657a36ce33651564a455285))))))
(br 144
(br 100
(br 170
(k 6 9 0x1951f4639a2a553c1e6893e94ac32ae6a65ecd127839de9b90b2af2f7dd84759472c64e30eda4dc7dd5d1f6688f8a5221b2fba2b046cae66a545dcad375)
(k 8 14 0x9d93b61bbc36e4e68c1c97891474cd27f45ad92f24f3ba1bec7993b515f632da24ecd961cdc41d964771e50e763ed455a6af4f0cb93a5e9f8a73ec66d6c99d9e0e1f7733649fa4e75ac79529483aaecd19668d168627465d4cc7267631863669a60d163e20eb09833525e49d9660d158d15750f12b4dd69f9109b3ed4f509c9c88e35ac77b0d4f448a9c9d4f26f3b6884792e5923e8925ea9e4465429d4907c8912d929e8f8fb9ba84bd60943276a7bec659b3071f737b0899dcc9bcec38e862bd7754cc39bd64a7a7769ba93b2e69d9b3432866cc1c392cd999f6224e361c7e9b6d2863ce764bcba6a5592b248976ea5b5474eec2266c33353ba6836a44cd29eac861957439de5462676b691f4eca166ec58385))
(br 108
(k 8 13 0x11ab12744d93b571d6c118628666cb1e6a794b31e73d3e5e34caf1d6a753e7e3054f99c1c8790b588b1666da42d23a2ab21a6d117669a9c45d3d3383845a66eb26c9792e5da96af30dc74328610361aa9552aabd3e9555f49fa776b29eaba7e99a76932a63067681b692324c89204739a29524ea10e25998e9d0e23e91240af68a1e6a114554e86ada9ec1179a1af6b2fb2aa6a4fa3ecbe96ec3a28b5962c335cb5abeda29e7325cbb28a53f22c2e244ef6268d346b93a8552c7c16e6ba849d0f3b6aaaa5429794ec7dafab6af34528683aae9a8c3a28ab41c7998757b68890c3a1aaf79c2d65824ecdc8fb86af34525f6d1d66b9862ed5e4eefe71d66ea28aa79f68135aa2ac6c337)
(br 172
(k 7 12 0x21459f0ab688b4d19623485bc94fcadd45e5f620eeb9988da7ab42bd965e8bcaec2bd4acb42877ccc55bed5a8929eca942c28eb26ed71024cd0acd30ef24cca1176bd20ea9883aec4da9e6e3ecc32a99a4dca12f68b790e71cf579b85d94337cae1512c10856090dba943a6846db55a30a50b0418d34488bf52a1512d1)
(k 8 13 0xbb14aad0eb1cecd2697ac10bd5155a53c23666cd51583710cd2697a3349ba76f3b08bb474caa0f4328a8ebceea1349db3426d15825f4a5142ab8e39db355ab110d8e9221768a08a8f122ab0ba66c34014192291f46d149a4748ec350a5151f5e8a55148698d4d59a3352229fb513ba1d8491a3f79a2934bd58848aac58d14e343460860c7491297aa1504285688d10a2cb116bd11d47d1a3a9795eb046799660a142f5f62969ead50e244893b1cecd2449a6850a5e8550cd149895d44edf761ca88a4d20ea695a312f56208426ac5a369))))
(br 108
(br 154
(k 7 12 0x47c44ca55a4c4d6e3e44e4e47e46f30c1c8e6e182c32bcd760471a963f4d31266c4cd34c120868a04b8a2424e242dd024bc512ea654a1c499156c4bcc79b02c14895744eb33d2de574d39fa06187134de1e264fb0bbe0465a966f0f0d74c8c33ade630cd16089965c4e4f6126660a3e7d96106b8d502995287dd848fd5f02227610da993052355)
(br 158
(br 145
(k 7 10 0x3036b1e65ad074894bb920e38ecf1d0c33cc4ed0c5dc1d0a3cc97a948392f55c7533b10f732e863ecb732c81871488892854a99978fb14a99839452ade7890f779863a44b7d165e51553839532ae86c1132264c342875933a918642c752224e75ccc3da64d1132c3528f73449b996c3c087d9a29f27e68e24b5c7487b0eb34d)
(br 142
(k 8 12 0x10320ee3206ab31c9f93fa1a0f53186b59a2264c90ba42a3c81a98a5215c63cd27558992458f4d0815598e28485148a99122ad426d18e5b9753240d531e66d68b0432586114c3b58c91169e14455a44891032f68a2ddc671045428ab31cdaa14c94510aa1bc9270c74c9b443d2232d12a568e243ced65d9d639c99e65715ec3cefa50edf3f558f72677b1365dcfdc65ac87e1c8fa1f5735c38bdd07a993f54d8fb1)
(k 8 11 0x2fa266d664838a4d6b3252240c9fa077d5acc9b693331299528c32bbd11865bdb49987f619a2a587cbc9f8afae957af873b06b2534cb2bb6129b371922454a9d31e1e5bc5366eb798f8518e31eb35d4fe0f2716e488d75c4beae2a52450a31ca2a0ea1d4cb68d74884bdf54b2f0892765d5292f48ec53222493b44b1285812764ede691173a998fafa7745c4861a8ac95acb76089d31cb5b0c7b9866bc91c2cec5bb5e9b1f)))
(br 162
(br 147
(k 7 14 0xb6d9c8fa0f3f1a22dd970d21b5311f1f75bc884cd9c41ecf8d5f6f242cb3c1edb4d1a253f523cda363d53c88689c49fa66aa43486a0f53bce2450c2dd32cb8686ba7e99165b3bcc326cecb89852cfc53d6f6783d84618b751f3229e398feebc78fb39cd716655bcc25eacb0df66b9ce5b5e79320ea794f29f0e5370230ca73fbac26c95619a2bb9f88120f6b23ec92668fa0eb722759b39431e71341ea6c1)
(k 8 16 0x5956d59d5340c5ad5efb0b35ef2681d3c5f98ec987713ede2ae065db0cbda065d8529636750d4fc89615d4c1b6b448392f39a0617f2f41d7639d034c9833320e9994353e5f1d1029fa6641e1a4bc29346aa686da476f24ccc9aa681cbd5750c99aa630d3b4dd3f277934b8d1276cb5493fc08d781f65321f640e6791266619f76d2e69d95330e6779a694f5547da9b3f30e5f57bbccef124bc7da7e3ee769ba5c9d9cc4096ebb60c7c79ab64fe9e3ecbba1861cdd5b3134f20eb78fb5dd0e1a23ea940cc696f40d53bed34a79765c6de41e778923e4def6c7aa775286c08d75d9432f6dec1bc83516e710a579162ba87338e24bda06992f6c0873b78fb2f4955db06ab23))
(k 8 14 0x2accb19f070c33a89935cc342adcb0ada2de6e9fe0461a443459650cc35bd6430eda48c7c9b8c34893f24f43acc8c48d079f855f135b1ef4f9d9675345bd5e664fc49f638d5c4d8982c6ae3b913399127d1b0e225863069e2dce7b5e24938c3b5927a796b99ed44ceea39ccb4c983c1a19470b79d92799d3432e675719626668dd4c12665f130f39f871d36763cc7198f4d9996f31ce397c7c52e5e3ce4e3455321a5db8cc79dc1c3064e34676346de41ea640d0d55881cbc79ccd3b71d0eda14f7990da68d329d4f83cfc59d1f53e5e93d1c5baa6638ab8984cd361b33060c9d231624ccce1a5acab1a30db79071a6d130ea61773f4cdc743c88939522dd6281af656ea73b23e7991fa6ccc49ea671d0ef31d))))
(br 172
(k 7 10 0x1375ac83d1483cd46447b99e5dd0e8a40cf350e7a51489a9f914f66b232ae11a64aeca1bdccfa290b1e78321ea734c5da26a7ab7919a93b22699d34858a14f9cf575bc85b1d459ec9ca68bb33e4e50d1399829de69953439d125093fc0b067b1d)
(br 100
(k 8 14 0x9bb2ac495471a0e9120e4bd3250d3fc4883ab6a7cbeea16f3fa6885a6477a2683903e4b537520ed4b334db68cbbc92fb0c743ce269da4ec08cb4be3a2bf271971db09134ed2727f1da6cf4c4b022bcc09d52243d3b44c65c9d4a1e665c9d132c33b1349387999727b093bba932a11e6ba933813ecd422471a949518aca2071f16ef74c879c9c898fbb2cbec25e463d543eac24ca841e6c79f495a192fb0d949e87165e071243c9797699c4eea1223160477879de63ea506238a569b45)
(br 68
(k 8 13 0x49d4a584fa66cd449d563e99b1524e4cd96156db3d0cb939751e6991974d3063e32c799974d306474520e50ac222b3b4ceea1cf3310327a6c748e9824769a296e23734d5889aa94b2ae25d1c48530486d3752a928aa690a372b89634d2155224e66c553d08f978e39996119699d37731d0d31f6cb454ce6448c39b36869fa762869faac30e7ee38e96f12739d4c9392252aac89b8e6a04d285571d9e82ede683cfcabd361a29491ac45284967a8458a9a2fc51ac49243493ac4e2609344fc83d0f222c6c365a2e24a2865acb4543e5e227354f45894a2c49a5f4991893fb2d163e244cd2a71f4d62b69)
(br 84
(k 8 12 0x4cc918fa473b31248c9c5893789857cbe9e2c6761fcabaae4f15189c093b49d4b3d0fac090749d9a48d4a5f69a60432ea655c9d4fc888fd3d3b49eaa24ea59ecd4839622eb3513258abc39c7d4c962cd0710a957c0a963e16557adc9333cbb10750f123cd0750e9ab1918e3312b6a7b132daccb132343e5e17667e249920eb193d1448c79ed67e4cf3234d1329a998cbb593f4cee77f27f6753f5243441e9b99b686e686a3c9ca29573b1534c9b954eea2de9a50ccef239cfb515530212652a52aae7b1d)
(k 8 14 0x8fc549da263de461e73349e6a4ce1aa50aba190f47cf316e2ad5f079a9f44ed3514a59d9a81d363e41d954d64e2c50391d1483a1e81a2a5164650d4551e4e32ca1ee493a866650cbdb2c55bce7b1d18649d4a44c9192252c9e7a1876d286939f44dca35ee5e47ca35ee86cd8a8939159792744e676514393a5e40e6663d4d9eee63a4bcb124e8199c97a4c1b54249cc896481b2d0c999658f9ee7da2e6449e6a4fd3b2c7438a9434f48f9e7354891318563c9c93b03352870d5283ee76b724eab1574551f3de4e89b021c64950cd4fa207434bc8f91f86cfc9f927b389fa4cabe6d6fc09433d8e93520e73a06930da32a9c9da6a97b8cc0a463ce4ef7073164da604979b59ab1153c0cf68b8928a5149dc3e5e2f3351864fd8f3d2de818618c3c9a5cbedbd0318acb458f8a1abc9eb0ccd2a71f4d62b69))))))))
(br 144
(br 172
(br 96
(br 188
(k 8 15 0xd791d0c8a8db39ccb859ef351ce1cea5ae6fa53ede6396756d4fa9ccc63cbfdf54528b23a18f757cabd3ca7d6e763354b3cd571cf4399becb997e45d5f15e7d9976b41c53a6a2dedaafbcc6190f53ada5ed0c3ed8641ea673d5db250d53344a753dee45e8e3cc79adc798e7838e7abdb4abd7c39d3e2af8f5797eafd0e67371562aca1a8e99dcd5e4cdce3dcf328f439d8618f79dd0c99d3c73cdeaeef06bcee164eeb64dc57a9f437b90750c9b26ec30bd44abca1aaecd998d722f456168f19)
(br 104
(k 6 9 0xb905d5cd845ce1479c64958ca5091a21c9b30d0a4ab643bcf7ab8619573bc69333dd47d085c9e6c36c9d45d8b97393342d863647dccc73c2d5689)
(br 202
(k 7 18 0x50c7bd5473a8e85d84a1927aa953538b98b937a7846b349b284a32bcf729c5da3c3ecaf49dce2ed3bcd986ab20e41d4b1b6cd4f986b9137dad4e66287332a6a753e8e266ef28ab0adb071cf192c2c2d3da127627ea7b9d3b5cf2616892ce4ce322144ecefc2a32ab54c9f8c393d868661561a7c5455a167ba664ceaa4cd61a78b694ea7cfc7dc9c5ccce0ed9)
(br 216
(k 8 13 0x3ed4f464da953276fba7a2e7526e8b8a99ce6f45e9e2eb273bc73d84b7d55f68926e4edf64de9e8b8aacdcb6c1c9ba9f2bb7b644fdce53e76186a7d5ca7cecea3ec9fcadb27252b53c9d97d4d76a4adb3612876d1435c95647c65130b2c24ad19c78817392b466ae27f751f66cdf44feaf6d0ef55d5519a194f4666a5acabbed199dc54216ae9d9432e62a25440ae49ba85b22e4ef287072aeb3a8650cdd12334ef14f5c9b5509d45c9434ad375d93720ee4df64e4dd2bb78935f59a8912a17f4353d725f56d4d5123cca7aad42d9ce8a10af9b8bb7d8bb3360e892d7151864a89babc9bbad124aceb50972d9aa9732aebed9c3beae65a3cb30c697666a2515bed0e3333)
(br 108
(k 7 11 0x1436a4be9ae5357d51686859439aa249985bd0e0e49df6b91722e50a46a84a58fb9fa6a11aaf41c40ed47de368a51cfba6893bec7d98737bed8465a8695a0e2adf63cd612257a21481284da102892851b55)
(k 8 14 0x10b102ef0a11c91b551ce6493b3cd844091b1907dd8461c64998b9a1a776d428b0adb5739d3b4091a0b955a148d50c54839f624efb45d4f7ba8e4dd273bd359997d4ac99a6aa2ed4b8e861622a85dac85d3c938f39b9de23cb983cceda1437dbdd471ce32d362ed5e618af5cccca997315aa8fb153b595349d3b7da9e50e2ef751c4ae8649d579fa6b152568a93f53f6b0bb09331ceb93acc31866b31a61d9c45caa8f35e32891f69994f2251550841176a120e23dde8914e4d62a99dcd5e6641563999df535684509ee1b6b9334c399db4a79ee4ae2b611e719ab9431f663e35a11429bdb479c64858bbc6d867675))))))
(br 86
(k 8 14 0x30ba546455e0e137bae9535a1de49a8b2126c334a745e4931deae50e7626a812c2bc9e57a1269dd0d0720f5734c54348db4092234cf314e6953338d47c7979b9d0d7a27d5e4dd4d22a61a17439d883ccd1753c40bec9d4544fe1650d6d998bd71a2bb114f38d47698777791449e86a7a6f79aba248c95e30cf350e761a479bcb44615a22be666c4f22c9375541919e6d1764909e294f6ab9645d97a79bc8349174f20f170cf3494f9accd3a41c83ccca1bec6b9e42048d559662a33448af48d22e2be9e2f5f629667b117a3bd078b907998cd2ecbd7dde46b91512a1)
(br 166
(k 8 12 0x2bceab9324499ce24f1a2bd9250a240354ea7a2e32e66142755c81d30c71e25929d04210ba92253a16e4294341d125d082755c88d16e8550b64408f2634ea27cc333a4120e314e8c310f55d86f32ae73c1d1241c2aa241056e79a14839d45cb523cd129d6c8639d485a2ea78cb99a74429074af3a3ee1a20f4f4ceaad9225424504d2779d5571a4ec99bccab9cf074493b286e34cd3a1774e98944bdc9db8ca1aab336490b38d332767512b45e16718cb2479d99a746690a8950895adcf31f7434d45bec25bcf3b6cec71a5641d2bce907aaccdb3b112241d720f779ae4c9b0871d0d4fc293b3a88f156e70bacb2151220e4ade6750ba799964350a89d092b4d48916e7520e851618386955656a510aa120e449423ca55b2d1)
(br 66
(br 121
(k 7 15 0x4dc93aae9dcccfb26e87b0c479ce39d1d3785fa25152745f884913e8af45893af49996ebf538bb7d8e72973b1c75761ae429c1fd4f27172b72f35f9b93341ce3a1855ccc5bb0e5626e53c9df6d92561539ba86a3c9d3b538b738ca989f5573a326eb07362cecae6632ce72ddf6a121a1cc30eaeb918691284ea30cbf186b94489b0a6ba92bb6845aaae5b2d1)
(br 91
(k 7 13 0x364649b36b1471d671b666e13f4b1d74713e365cf4f998b91d6d99fc1c718ea28e52b9caf4ed3a8a857a75921d49d45542688ad97a64903615e44acd753a2ea12563e9168b90d61ae438d72d16cd0c9b8e35087da667b90b71ae47da8450b24ea1f6a12568cae62a4dce31c6c92853a1566bcad0d4ddb357)
(k 8 14 0xc32f24493a311aebc8ea8aa046ba44619f6c91ee67956a12164ecd77db642bd12bc9b2d113f49eae1af5755863d5d4a4cc9fa671515620922895e93f2f24eccdce0ab44af47db423a9334662a4ed5c99abd923ac4d94abb2fc42d4a29dceb96c844aac4fe1655d0b57cfe4fe4e325363651abb19eaf049ef24ed5db626e99de50d528d75593f4cdceb950852ae52768c1c8c8e311e7d8c42961638d362144859294c49f53a26ca19799ba56a520e3e90d20a75b23ec3ee863664e33cb3afcdc2be9f2b13e8591a4dcec9bad629e0e2af3a1feeb33508d919e71a25a2cb)))
(br 196
(k 7 10 0x274350fa449740c6cb2762bc9b6144841d9657d853a2115e2f4fb79a4465907ab8e3a1979ba8658ba2345dcea2479b0b441f4ba41c274f3610ba2ad3a2ecb7e554a89109070ba9568b64798bb8381a6f24d19a8920e79b65f641ca1b2c6c93ab7a785dc1cb78b81a49b791c67528a71b646aa1)
(br 176
(k 8 14 0x61c3c50a770b1b2b598642da32b2163de6e9dbec5d8f21a86da846da4cb5abc27e2a28d4b71a8ebd14ee75c87da245ee34aba75922f48f11aa349c85cacafcddb2334499ceb9192739b2210d5a30713f2757264845e1673cfd2b4ddb20cd2bcea8a8f72bd3b4eae49db24d10bcddce75390722e9e8b9a24dd86d9a1893ae4a126e5cde485a7493c5495a6ed9abadca3a6a9b8bd4dc39e6ed9286f23645fc74c3a975342c50e4e33ce79b94595a768bb5852cdc4ecac878d995ae487b258624ce315e49c555b324648bb24a84a294330c85cedce41caf93b65f61763e89328d12b9294952440e71a276b9bc879254a16c8d43ddce1c63b9ce899d8a56c885a2f329e8b9157d94f45c52becf22dc234429d13b7d9530e6c39b90b95a95b2256952944ddb38d12e30d0b10a248b8618753510a759211e8909544885a2cb)
(br 186
(br 36
(k 7 12 0x3ecaf39cbd15e73c1c5f8f722a73ade765796d5ed0c838c379a4e4ee2a4ccb7b7d5c244af3a88f2bc9dec47d33b354eb24519e607d2057b790fb5ea245fa0eb95d9078a889112a529e7994383ae4e6d908abec3dccf938fb5da2b6b21a8ad5d9611e99c9c732ab1522e24f79d294322d1a9aaee0e50c55d076cde4bba743ec556e4d473907a19de95ccc6cbede6a1)
(k 8 14 0x83de4bd1965794a5e844e774a244a58cb242f2731132752922d124eaa8fb4355595a3238d270723652e39d76a3a183e9d49ab2a68a1a8ca2499927a1de429497a1b660e294399d4435073992ed95bae42c873688a2de5b212661cece72bc9bb64738af21ed9798392bc9ba2ad95bd0c3656e5b579365e75710250c2eadca56c899b65cf075c88a8fb190751f5e683ae43ab45220a240b6438d03795e891004395b41d6db15634289434d4eaaa8b7b6b6440879528693e9071b2cf344ea20e695ede54235))
(k 7 11 0x518f3268423c8f340de45e927618e75189339cbd83a240f491498f33b95e750af28c47a322a8f2cb448773ab2439cf34885b9e491254ea41c7923495bc94312657c1ccb44b4412493a259220420a257a49d5717a4dc99a056f431272bc97a19279bbcd72d9))))))))
(br 166
(br 180
(k 8 12 0x34902b09d4558e4b8aaa0ba81e4a2434a7453d7e679861af1f23f6f23e9aa778139844b4ccf23ec3a588f9d447cca811434793b569a4479e6568d28966ac4aaac20d233503c9448b79cc85d2c40b3562c11861a49da042150234cf3a13a9a107241072314e838afc55b4c8fa5e4cd1d53ee20c4d2c344885204791a447c95d3d72b692b8ea241a6564eccd8f9d5823341873ba1869b369eb928e95e0453cc35cd8456d54448f742c148ef1f23e61ccd7230f1f3dc79c089dae4c130c622b43887140b34d36d589142259a9da9ec49922767519a2969e9da274247c5ce864cedacd1de6756da1cec8f91f4cede2246966d3d62d1)
(br 100
(br 104
(k 5 8 0xa31945c9d424a544d8cb47e4e32e9e2268a2de77a128a4ce4e47f3207772247138d)
(br 216
(k 7 13 0x43453c1c83b3c65a3a93a8a9d8a1bed168b92b47479c9d4e2dc93b1ba925665a77c96269ef7172c68ef4d465d0ede4ac4d92f22dd666d3ca1b0f06e3286286b9a78cfb0caf2968a294ef2de764bd434d53b668a2beca1a9c44b0c7bd3e4f1f1272e4ebaab0a142d9b68eb53ccdb8842d54c28d9b6a274238c31e4ed9196b9e3466a772333)
(k 8 16 0x17693a5450ac2850695c581c886943752b08724cc34b0f82247129d1454a93a275722554225481b0ac450df64754e46ceba79279990d24ea723e75a77333ec8fb0c979f649e666199cc88d944975e636d331f647e6647d3361bcc318fe4dc6cf61f6ef1b626df62be9e538eb336670723e9994e17f1f2bd86f311f3f9434dc6d1e23b0711e15f3383c9c3ede6ef156508ef579fc4ce0e3ee369b428af11e448634e9432715e7f1c69b6584ba3a851e449e3426ceab110aa109d924855c93347d9a0f791a2a756e6111f2c29aa04ca20457a2c8f8489367722d5e493a8c34a8cb3dc5156d8f997995c44d8c338d9b89042b1448f716f1f6143de9e83d846591f93ac2c0d571a136751d64da5475a15b20e4a7e057123f891c1c0ae2c4c34239036115e1a7025c99b552c221091c49245c91f66a153a29)))
(br 108
(br 149
(k 7 12 0x13b0e74d99155493e8c93dad4a38d5ed11e628d6eb58b7859c64beb6c327671a3ead8aab9ce3a38b9688a5619471c71d1ef4521f3bb5a9c9f8c17b89da963efb097518b12ad8228a73102850a155d629727e63a8b275b8b72acc365d3c5c9d6ba8c7c9cc33aeda2e4d49425bc9c5fa9e75e4c39e4e619d6bbc89275557523671af655db74333)
(br 143
(k 7 11 0x4ef0229c4ab06da2de8ac314f434f239d122dd0a4ec9da7c5ba84ea1a4c0ac53ab9112538b78b90b32d3ba7b5c1bd622756b618a3678719d48d2756eaf24e5cb2230ca790ca79dd8529e5c8b7a2e44a7d54c24ec8d8b92275e1e6b93bdb4219273bd5493a6791d889fa8b91555a2a5)
(k 8 14 0x25e5853f24f875aede516b6c31c6d12369d8f793a9ca28b5ade7e126458b9428e64bade7625e5f4f2b6162f738c93baedb33186186c132eceb08939d72f2df3b4ceb61eeeb216d72666598327aa91b24e63d6bb6aaec110b55986cba7becb7ab62edf6475a2538b7a78fb29c69d164e2e4c745cd11ae5798e3456f5bd3c71a9e7e294b68cfadc9cb7d3e670721618657adedaa28d110b915c57216e5c95ed11aea3c5c93a9c5394ab68b993a9f338396f46c5d8f765d85915546bac65be4ea7a76b9199ceb225bec34530653edead94f99db5f62843acc358db45b8c358d14448b73a899add0a5bd4b4eae5c743)))
(br 92
(br 220
(k 8 13 0x10aaab22452e250f3ac8aabb1072d126673a3e349021671ce6571ce907c2927aa984a1b3230d710cd8fa072256d071af1fce9d43cb6247da2214a52044becf85093ad8ad5c63f9d24f55308f741c39c81c8cac2073b1f1a30d3ae844ceb61eea730d33958c3a195b1cf432671fce871869332b4cdaa89deac9dbdc5ce876f51c49d6ec2b1266a18c3c895bb086998669868a19c68fa67b123e5c4ea34d4a613893b3dd5b38d1f16f1716e52a9c75ccc7268469107c8ac2a52e230cd21c914b88a66a9d)
(k 8 18 0x2aca5081998a78f9c6450d222e52c7c60cad022668f8c1d885281322693ae346bc79a36772463e7b856d3dc63347dd2e5653d274ae8a34d752bcf346c7dab67608d916daaac7ce39a810ce247cf239cead10d74ed1f408d33c8e73a9174234d0b14f8fcfc66ab73519a73ccee23ed074ac50a775b0eae3276f7b0ac49d9ce4ad0253caf29e5b47158c7c85a6ae7b891f23e4523e40e372253c58c7c40cecaf23ee709a39cab29472d1d0a242aa9ae04a7d8562236931e66f294a7cd44994a9ae44d245cfb3bc8fcbca7ccca785335b8a741ee68b8d4728695ccd815792b51c6198d684b195ccdce30c40ae38d075b6e8473885b8a746b963aa88919499943af1dc938c3cea46dab18f933555851eec09424d73a4af0a1261a49eaab10c334ae2257855550d58a76af99))
(k 7 10 0x6746921b45126cd21a53cd3b10bb2bc4da28d2450fb7ba3e3420649b451571d1a48a1a762c109a24e913373a46ccd42879a3634a94cd5888f8cb3de479dc6b442edf647e2e2be9e33f1a3ecad58842b353aa1)))))
(br 170
(br 180
(k 8 13 0x1df4f25f3f2da3bd5351e9f3317938ada11f34a7434a266aad266a39934569f7513a25f4f40d842d76f46d53ca8c322883c7c5caf4b69af5723e51e67790699c572349155a5b579ba8a9cfc28f7753f2b2f1f735b0ac450d621a438adab1669a125eb1a7b444483ecbd3f4284e962eb2af4fb0839346eac90a3e568653ca3e557128f7b2876d1768fcd5120698f87335bc9353256d23e91186a79a4b092ba9b3562c1)
(br 100
(k 8 15 0x102489845ca24c6b320109122742b88e46864e245450fa491742e64e3468aa7e84a2dc4723646ce86db7529e149a13089a7251253db249f820a4d126ee498445d37ccb528911661b66da244cd29fa15c47250c8395319ef32de6e9f92f17391a1c9c8392f9b9339f8a12e4afe4499dc686eb286cd26697b522d6eb30ca56cd3f6249c619b21126ccdf436d28645d8654c9796f4351e4e2254753f42b88e6ea8529e25f45295966e43eb2c420c21d29e5c8e50a5cd7d2a795c684d03abd08426dd6a799993a151228448a8eaf26adcd5d621f661c9c7dd142aae24ff2a9ad3db36123e799de3644d933ca9a47ba44449636d7591f2c4a989f47cd92c72ac89a44bdb23ad1258b42367236d1ee58a464e6a4691951ca6a91112c8db69e3ac93a2479ac68a225571f677c7d9ac1)
(br 108
(br 96
(k 7 11 0x14f1f72726a41e4e7323e851f74b0f39394f5f6be2acbd23e55a1430d5e55a372a6913552ee2664591c49bde5623ed023ecd753c37a6b273486920db41cae234902b90e2408814487dabd27126759cec3468e714e45ac52b45)
(br 176
(k 7 9 0x1439516eb926aa525f4513535eee4be9e57e8b7112b93a8a45883973ad65535a7855976a5146b97da04b794352c92204e24d7023cc38a757249c8d25453cc23c902351861e5f6495292f28fb95c68ab1)
(k 8 14 0x4092ab1284b89428d2f41026d589421bc932052a5510432d2e2752a4697a690734e971508a35e9f4a197112e69204fa12e694eae49789d9587d9b92f7d93555f024adb928ed09445fa072235c8da6e4bf534fb8e74b7a8e35cebcc81dbe8690e4bca37720e54726ea3e4c9ba8f6f4574253c6b9d79928bb91ae2068a2969e0e68fa11720edc46a5e57b246274eea3dbcb8973150fa3691a972a69ba8f8138dd4b68b9ccb522e4d740991dc94732a9d24eb9d090735c9bd3ee257d334fd4325eb892f5c5874f342b88d21a452bcbac97a86d7ba879ccc83b72b8cfc509723cd234bd4b37196408b9ca8812977253cd7b8d0f6285)))
(br 92
(k 8 13 0x604103b142915609375c6c25526623f3752c75ccec6343755842eb068a684c1938e4687624bc44a044575a6928b7156943686ea085349031560db42e28927423e353088ab156ac260cd47d97a738fb8f899dc4811ce3ed6138ac5460773890a9d4556e2f4b6814ac48a68c7d5a0d34d63e26dce890e22669ac7d5ab11f6509718f91f73a763611f38ac47b9ce4d63e890e29d455e624e73a3e8945583a919926fa13087da04698a87de2caf5883089d248bb7526e686ea3cf62853043ee2a124854ed8472342c0ec48fa6ec69844991752a74a19ee5c63ea395e99ac4e249cad1d69d9aee4a9a669a893af499b9e6e53d37ab9335ecdc97449d6e54de68528f6116e48f737513738957b69779aab6861cf371d6a7ccd358d8ab9cf37153a1a8f2724e48d86a9ccc8fcd58379)
(k 8 14 0xc324ca2947939af570c3a19e6bd0cb758ad6549994fb94d64e49daea123e2b64ed11d6588a1b68c316327a286b934b1454d2c10abb349a3ccd25e90718646cbdd0d9b1f2866b91766d5d5a6a4a2e86ea126a5514cdb0840934855b42ed4f51c99bdd1fca93353cc3b69a48f879c7e6a1cf3745d3520f53998eba3b34a387ddf64f45608bd5d44de2e15f35a7857b3666ad0aa8f873cdc8bc7cd2c119a855097d156c12eab12ea42e85a289)))))
(br 162
(br 100
(k 8 13 0x46c2aea51944e8444b6425d72489b381162285b223268e744ad3a6ce46fa2546c946d492fc891fb8a24bb8923246742625622168ca95b22327d9a22bd86bb1b9d08a3a16cb28eb74e963270cbd08a7e4519c4dbc9212252c648cb646471228e32892edd44994a5e942674ceb2caf12779af47999d3b95e18d1905596216cb3cd7a21448a30c330902cb2bc3ddf6a7a2ea12963b88f57897ee49d9f789658853a274612848111e23d4a2dc82409745b8d42bc85995121e53a30d2a196611f79552885b23bca329e53eae284afa1adc75a7633db31b15e1dd4e68bcd636114226d2a3dd1f51c858fb7ba8fb523e2bc8ba10aa17571148652f48ad9448290ca8928e6cd8562c1)
(br 92
(br 88
(k 7 12 0x2f36d13b350394d6f2364d1328d420e864dde68d8f35b57dd0957c08611a68b0e3bc94ad10e34e97ac3ba8431dc83ea5b9d89c458e2e6887997ea73451730e6e49d373be9e3655b3dc9d99ae3a19774753b2876b51e5761286958cca6e77ab8d750d374ad7a373439d85d8efbccd48b9867119f6192f55e2ea7db63ead)
(br 184
(k 6 10 0x1791f6a1a9e16e3913a7186dd48b90b9fa9e5e48b8b72297ae33de862f2d93dc97d1e6f612ae186896c8798f88b1344589a79244893299ac1199ab9794dd435e8bd51d5e5e63ead)
(br 64
(k 7 11 0x1c48cd8485a3e28628e3e311e66a50cc12ade429e7b9c44d99ac128f61bc8e44da9e5e5195d4ba3dcbb2f38db090b47c5e94fd0cd48bc655a610f3c08a7be92f3883e8baa7342c0adf4fba9173ec559958222e7d9857922e7dee495e548b9f735b0b645e8ab146552e8e2195821c428c559866a4d1749a9155a89)
(k 8 14 0x9793b9d5d453883a94bdba98379175184a1146713e89b9f4a5bc8739f4492953b611121dc89568911ce25cfa48984306f28912e4f912d92e91f6e4bcb645d9b3196c45be3ead529070fa8d9c5b10fa6c91fbcdd441ef2ad5e9072247123ec10c248912344e25e76260df41f76260db46c8c2488c3448d15e56d5289720f6f5edd473a10c26c8bb448f218627702f32f2294c34eec4e25e49d17a8917a7da2c93a8e9a93549f22c0d3cd129e6651f2f0bc93a61c088f4b8c35dc6c6993e578af459a243d86f3ba86536cc32841749a7960852de4639840871f61a7447e6aa79357d89d61a255a69))))
(br 108
(br 96
(k 7 12 0x9b216eb28c8eb1ca78fb1f68b5790e255ae31d865ac8f4748bb5c7398ec30634692a50912af39dbc35cfb408fb4494230cfb4689f30cb14aaec4ed363ec7da576f5787da349561a5c4d5124a861a24d213ea74096211b892868120eb1b0829344a9de6da26ea730ca1ab6fbbec9cb58526885be247d9a475a049bac6f228f37be92f2768126eb1b089acdee34b)
(br 176
(k 8 13 0x2dc1c4fabd0c2a51f6a114a6888d0d54206aa53444694a1146aa108a4e96f5e9c47241c8925416a744ed2a15cf264d3b44a94438906b9c56e638eb5f8bb508b707b53baca7a6d7a29eb724ebd20ebb1378b8b73cd4e45d16225f6210735d8d54a812de5da6a41e7e45d075d55f9bdc42de6e2de56869178385babd5f16f0720426cca7927447a94458f679a544219e8119424cc240a546a30c61b44618647991783954e2b1)
(br 196
(k 8 14 0xa26108f309a4a79e4b10a21e4faa12f28ba7e39d17a98e326b1fababe35d3f20fc9ad907277571965bb5e3b8f355db48f91fabdf64e3073f54c6bd5d5f56cb596bab8b7b6afb2725ec3aa6af979a7907ad9cf2626a7b2f5572a69a868e472a345195592b3bdd49adb47ddf6de41c7dc9d3b26a45d6eb5db4addf696490fa41cc253d4320e61bc88396e61c8847a257a5d1865bc979cd272574b0fb519174fa34895e9910cb34de46b97e578d27d4e9272f31f2f2ced0cb6cac5b9a245c356231ccb33d4271)
(k 7 13 0x81225810fa40de43496226ba1b6881196289039117a58e86fa4dc35d6f57186f3c09c45e93a2a64f3c95fc39072c5a657dd656d635192f638611965796e58881508d43e9c4184b12846a344a138e4d2e216b5c6447f436d1a11096b40de411b9120f7924af446a2e68ac4bc86aa15d8612f4349793c8814d56d30962508d49da0e6592e309c70250d3512f85abeb6ea4344b5e854b192d69a923a1de6df75))))
(br 68
(k 8 13 0x1f69332da136a53a9ef721a2ec8b5b3431f14a334af38982d119e5e8bd288bd21bb56085791f8b90b45d3c5e8a5b0bed5aa115e30d5a6088bd0d2b47d7a28d422bd6f33461914d1045619a37dce87123ec18696f2569ddac9d8d72860f3515a93276a5b0ac48394f5e88b30eea19a8b30ce249c8dceec2176bd22f1f2868fced5a1b4cd2548fa945bd4b7514b611865f8cb579c5a24dc8b937579af6f49c48d3b5dd6c9dc2c9d96354d4f9ac7c335373bd1f9a91f9da4f47608bb2f45da045d94634636b11968f8bd32c5edad1655e9e2f5f6ad0fb34923b8b05437923e30c8a47d1a23f795e8db2aec31ae20af7422f50319)
(k 7 11 0x26f1723e5ed3c33ec256a9c8fb0c1ed4ab08bd388cb1c6839167daec9214afb24f4f1ae52c5d5aa114249e2e2554e618bd35cc32689b24ea71371730d62c10722b4d226d1d30d62d114a2355a1863ccc2ad24430cd295c6830cd2ad071c48cf34a943487295bc96f2ed611a2136a7409b94a8391ae8126de58319)))))
(br 154
(br 180
(k 7 12 0x1a16456d23f7914345c5ebed036128e2f4bcc5426a250223e14c54bca747d93a8934ae2ad143336c62b5a162676d113a4ec7da76c2c90579a4e21a6ea24c7da771f186453455a23e9dd0c276b92968775bc93b38c9d93badbec5e9af07b0ac4189de5ae0e8f961148311a48a5b5a2464ea2f483a342a91f34a2434ada75bc8669af072a6bcc7d62c1)
(br 176
(k 8 13 0xc31f4a52763460e28656a85f65bc5ebdccf0d166b8e9e20f6f29e7d13b58b34839a22ecad50a96f2892f3190c18c9f653c79907024bc9baf4c111aa1182508b441b69711e66120479bec1af5f4096d53ee22dd633752b6441d27d398b49d3bbd90728e5bd3f51dd77727e55e2e7dd8caddb4b799b4fb88739ae9da4ea72bea1c5c464ef859474bda64bdc74f29e4ecbbad9c62de2afb408abcdd4f25e5b8e356ef221687a8d1b2dcadccd0c85947bc8cdccc1d62b90c23dd224ed722a7274ed4255caf28562295b236430d7653e4e66a7477a0eb124857e2465f2452b64a7981295966ca746cac4420aa892c582c9)
(br 184
(k 8 12 0x1437591f55c61d0ec613e97a3c6ca8cb7a7ae4529a9232a7b657218653db2d0ae458d4f68573196446b7511a0f613d5ec34e8d750861b648dde56212f4326eadbacabb5c5b8c5d2e5f4f29e53ede1852f755c9c417b7944857b12895091f23f4f1335e95e8fde4bc8bb408933494f2e91f528d722a24838bf5eaae53e3eb114f30cc244821b0cd255d629d5cab448b2215b9bb2250b24d9b688fd8d4f23ea7db473b36f20cad92c6a3a96a7de572c1)
(br 182
(k 8 13 0x22458b44c914f5289b4694f44b64a78d11b493a35b2a106134379529925e5623654253da966450f32b1332d92aea7e84ada9e29f7ba1de57214ab7b65912deab89b3acd7a1e64ab957ade8449d0732d1ba9907a794f34483ade34ae6877924dd4529125e562508b725fa923f7911fbca33755c851a348125e34ac49bb025e6eab916246a85b2712321a45ea37790daa144853d435e94bd0a04692ae558d3150d740861984d28923e27743bc8bd19a4493f57ccac572ad19a47d862454e688b9d4cc7a78892979d2f5890eab923e9bb6742454a9c6453c7540ae4c9c89274cc99a9c2e49b2b686c3cc8999b7adac74323ec48a7409635323256e6ea1d2c39cbd8391fa1d3ef2c1)
(k 8 13 0x1734f3649b91f56f726ce842667dae68662d73a9943ab8b1a4eb9ade64488cbc0b322e4a9ab6a795353f02cca95b2324ad4e9332df4fd0c6493881182c9a7875b2493a9e53d92b94e94fd0e449b9d6c9abe304d1a9a8e196c1a78a156c83d3f52c08bd3e96f2761cc79a1ac420512a111fa9a8ea796353e86d95286d86ccdd5b205e660a3753277471262f50224d3e859ce24d6f58d3c56e7622b9551d6b57ec638ca9a044badeb1a7d0d7379)))))
(br 100
(k 8 14 0x53ca7cfca7cdc869de93cec6ca9e5b686a58ef18ea1bec77d3e7629f2f2968ca862dccba7cef2f0b0bd978ef25f4f9d9531d64bd3b93d0c25e5e49e6e3be774f7be349790ba586ccbe9e2f55753c93bde6e3bccb24ea7bdc57b64a1a9ee39de0c3edb2678c2a3b6b196859c66cbec9d9b2c310b9db46861a238cd97dcec9dcdeae217851b36d476960f75ba36609973ba7dbc2dd2e9399a3ec5e9f6eb2a74f1b25ec9e7e1f6b7464ef24f3f4ae9612f65c9e862c57355c8ea4e30f1a30d3acb14f44af48b98693b666e29e7d94fab8fba1adc3de3a3eeda66b047dbcc9393e5fa1ea7b2e775b21e778ef9392b49c3ce4e9da9ed650ceb49c3be873b8b865e342bf72b4ced276896f302d917b694669f47)
(br 92
(br 88
(k 8 14 0x41d7d0fb518ce478e75e49dbeefa8117a4e8f23651b378d92f5036b1a28b93ba7d1c839277393728e76a51279b8b3958e32bed99d8ee29c9723dce57adc9fa5e9d832a8c7b20e8f378791949db4a22caa755b89f22c6cd3d17a392b53c8ba9e751843aa8ee71b33b2854a4924e718b77d8b79b927838f314671ab7431f647126194554092231bd9274fd3b12779cddee2da9fa76fb1c7374f9434bc6c94a3a99ab70d95b92f33c1c39e0e9ba3e9e3511d49e864ad374ec7b9b3437d8d3286b746ca1a5e8d96efb28650cd997b469e41c4f95e751a69d458d34dd3f23d1b27e9b91da1ade2e42ce3619c453eae3ed7a4bc5babf371765a71641871da5b92ed265ed0e76ad)
(k 8 14 0x61a5c61a8cc5a8683a147da8483a944fdd65be77752b61467d52e1461b0a30efa61cadbef6a750a3c9e8654cf751e6f7910a509175e8eb150b7be8c33a93b5f54a9d27e4fd376ba3a3ce4e0f79d95f93a3b37bc93725f272873b23a9da2ed64ec23cd79fc1c2b677431c65dcde2e2db2f23b270b797d2c85ade8a8e3adcfcab97a57db3372be50dee34dc66ccedf62768cb1a751a7791265ea24979193a8d72f5124eef2f71195ec54b49439d9cf471439d8895e977abb8cafb06b793b51eea41f0a4bf2ad9a7a047da9e2fb0b2eca7b8e96a398b1b2fb20e6bc5cc32a74f9f88eaf5572ecafbdca995fb6a9ed951e6f71))
(br 108
(k 8 12 0x189102609712054249d63150afcfc46ced825095f4ed638510d3ecbd28502b89637d09b40883e147ddf5622ac9d136bd20e043137d1a3951c93729f95b88c70a7a2e715ba749f9ae9da4ebd409f4508c11d6a146842984389f57a186c127e9baf6e22dc5dced271564dd4375a7693af4759f616b05024bd172b69d93b5bdac6194b958d79f8fb306769313645a047d8fb7586f619439392f26ea1dae9e4de765558db48d912688c75092b4ef0a284d1be8955f5850c74a9e495861b6979bea24420ba53d0a4a93b1a98463a844de76a3907be947baee4725bc61a9f3f1d6b6a9f37b894f4dd2b12f5b92f4ad7a45d76eb28e4deda2f2fbbec9c5d66e959f73b408bb186fb1864bd475b8d750d47370f74deda3ad4fbacad62a5)
(k 8 13 0x54d8642e9f155e4229d4759572f63a50d47939890aa819d8ab97b371376b8c3adced626242b73b8eac5a253d1560861a4c95b9c95af45b8c3a1cecbc8ea5b51d58b049db46d2154918c9e47b9222969dc751b23c85c34124fd79b889b1ce55335022bd3b196a5a7e9ddac1ca4c48a3a668e39ddf4859eea50cf5292a51688bd17a3917a636b6c10c16d94a852b4a195a2ecad40881938ef20677795088a99d37926911ce42cde38d26cd1eea505ec74cd2ae57a966e474a51c6cd9dde4aba96a38b9d0d472ae73d3e5e28e91294b9b367e1c7431eefb9dda56289)))))))))
(br 172
(br 108
(br 154
(k 8 13 0x17991d34abaaa0baf33069e9f74dbc85d5ce04879773ccb7939272e4998ad841ee9ee0459a26958e72e62b6179a4495a469390f45c55c9d324dd5221e89c9d2b48de643c87cf493cdd6e0b95bc5d1348e86d122e8a94645d6e44d15798689d46d0ea45d6f611a85ba04791f6959d42ed2b48ccf32596798869a22c5796f170da4cd6e4cde7a12482515e5b8b7528970c9d465a348b9b532a10aba194539de643c39d8668c9d17b09451eed1226a12165cdb45bed657e2e5bd57a78e768d8487d56561425ba65131968594d696f30f1865154f85cac7b86560cbdbcaab2329a5bd0f4fec22c74552ef3179b96134479204cca246b96e99099d2de430d5d448f32253245581bc99445ec210512bcaf48b932bc9b67ac1)
(br 166
(k 8 12 0x2962856e65cac20473986d15b8c315ea165c9c2dcb95092240da32310d27e50b1c2cda2b91ee79b8e564fd0d26686ae428666e3a197913fd8b04998f34893f286baccd424ccceec5837122ebce04b68b8e157999a7ed19bc74b38e34acb9c092714295e058250ca1b428d255a259cc133ad15c75248d81266a1a84349021351a4ab4449e6ea1b06f21ef430d1ada872722f331335093f609072349568caf2230c61caca19a25b9e64ad8283c9ec3452c6ab9439f943819032e369999033450f958c8b045bb4463e045e702605830f18eb08fbc0c1e4e34431e4e54a8507142688d1624f64cd3e61adc30d33939614fd33a193330d6ec18b85b927608b96893324ed1cda7ca7a6668c74c0a7f890ab60b0e473d)
(br 158
(br 176
(k 6 10 0x30d0f1455bc5c95cdc2dd3e132b7b29ce488f341c5296f173ec65a654245c8995e5eb0c9b95644c3230c8519522a2a645ec0cc5f4b79608fb1e70f21e79c4da327)
(k 8 16 0x49c91dc4659e65bb449396e275967988bae6e216fd2c748e9547996e4522e3ce6691a94512468edc445d6e3ce4f81508c317252c1c61bcd2248cf32dda3b123a476fe38e865e54323af3e089396f430ab40dad5712379a0e9128a31e4ea1c88c8e9430cb7ab90f2dde638e86d11a283a444d966638d71b4a55ba876299099c8889a475d15d95879dbe4fa51e64ce05423cc91a4f4321e2e64f5768e24b591d838bdab97b48cabd7cfe17961ae489d145ca8b892ceaea9ebcdfc2bde76b1e70711d9b95630d8e6268a2ac50a1d63d88c9142b920e6bb1d45c896322661a6c7d9fc7d8a168af255c0d5e4e05d61ae43337d93aac63e2e8ea4630cc92ccdeb237993d16864748e9564753343e6ea2bcc9390a55917a2d0c50a2a4de1e8bd5d6ec1))
(br 162
(k 8 13 0x12b6449bde4b9107c0a4465907c89074def20c379a0f914899920ea1e449b8cb41e4ea1de4a1917958c31e6b793e75a2196197a11c9f4950515ba35429917b83aaeb88b5af25ca04a1c091716ea19332b68dd4839071cf3f958b79392bba85ec1cc8bcd2225645c7dc1c5765757c89242de4e1ae5291ab795a654389143659653456e30d131375bc5c659079f99f0b958a5264b2aee81344f3196a1a6eb714e7d9424889f68c1e4f611862be8630e3a28717197139995720e41d76a5d0e4645c61a7f0b11757a7e5fd0e5632d5513385aba9fcdc3ce172b0ab092c3b08bb2bcbfab9e71313e173335bc1cb3966aa907bc907324b3c88e7255a2b0d0e4ec1)
(k 8 14 0xb5a843ce9ec148cb096126542488739e73f4ed4720f4360c9c64575509914890760ccc99a7e55cf752d8d0bb990f35cec453c7d5cdd66e4fd85435915e70241cb9256a913fa1e242dc71d0e662de564dc6b75087cdca9cade632cf3ab9271ce93ade8649e0e996889bc1c1757249c9968b22f34893757c99d0d6d5e4a5a66c4b22490cb8b95f49d2b5394727eab93791dc591a78ab5aca32dc5d96ea1a56f399a1479a0e31f822bc791b76250ca1e372216f372d72bc0a654242c738a13cd565caa72b21e99933ab93f20f0b5b9676064e55ebe55c8be0479b470a14f50973b11e6b3b46db3727e4ac95ada855caa666487dc5b124e49ce768e14d89a36d9bd0d831d)))))
(br 96
(br 161
(k 8 14 0x61cfc9ea06576664ae7f7d34a858ea2ceca8a93324f152ff65beae49f9475f45da167bd949997a4ceaf79ae893d6d332aef7bacdcca8baccc9bbdeca14e5797f332fef7bc95d5e67b4513fc68bf49d2b48eba42c75aed15c5965257a508b95e3439e668a9ef5d163c683dceb65aedf5722f35d5a6a64cc44e347b92726de441e667bd9493ababccf68b911eea2b2232cea267375147ba8a54c4a3af44128eb91b2899cdd53516f239d531ef459eb4473a7e39cd781832d7663d9b453065dd4f371b63cccba286b5586d992bb1e6a79ba247993f558db32e6e75089be8cd9b8a7a2de6664cc6da8aa9a6e892ae36e6e7522ea9a6f797b93331b7d34ac5aac4746249cf75ed149fd4e7a49d8b2ac79a0f538aec4afa7ea594b22ebbada8e26ea745c9fd3dee3dcb5cac7bc9e2b61)
(br 176
(k 6 12 0x14b2cc73a6ab1937a288fa588f9fc2c217454fd4bb593749ef22a6a5dad794c92755d4ba7a2ef70a9c9ef228ad78ba9f4709f9af4f5ae5611361cfe6b15)
(br 171
(k 8 15 0x15d256d11dec30e75598f58d7268c5ddd4bed766e63ccc9ba164dcc726eb2d74d0da6664cc9bcf42be6f657b8f731e2a30c5c98d53927332065b98663c2c4c89b5393368bdc9fc54d64cd6f54c9ed14859ef371d6c72cd9c1273375855515864cd376694515f3348c61a163adef373593354c99b1d452167bcdecf790ea6890753c7ba7e2de9f7d29e30d0bc5ae42fe0e77acf532f28ab1c39e1664dbe6641e46247331970b29c4c99273bde6e2a73351c61a06a74564e2e49b9d448cf491c566a8f14ea79375e96e31c9fa273d26ea2c2d86d7)
(k 8 14 0x15315e6f22c4da649bd74d126693937515d65159a2762655f33099d797a53d1499d2c5396e5ec9cd77924e2ed6569c44af2b2e7667671b65e933499235790b455ce8f132d713db78eb9b93726f33a98f722f0ba28af15e4997a73a3c9baa6276a72f68b791723de8aa9d9c8ab5e0f6b20e30dde266a2bac9ba8ac31332fdd64ed36619aef21d65d94f3709193aac51d3d2e8ef4dd273a82fa450ab959899ae44ce7aa393d4cd736f26a99d4c93a673712649efe24e0e2bcbfb5d16cef3))))
(br 104
(k 8 13 0x23479a4589091a1dd44dde6838c9a191a48a14ab99da1ab40f43e9b5324343ee748d16e9510ead3c8ba90a56e0449cc3569e49b7936a244da3dd1a3e8915a48d1224cd726d52bb49773a1745cd0f121a4792446d0ba3cc695c9f48dba849bcc99d5c5ca6f435689d87349e0e916243c89d8d2f348dd4648c348a14bc933b3a86ad2685d41cad186791cd9449c9341d22c49795a43cae48d27691ba90724c5bc2c5ba9c59bdd3249c3ce676916e31013998b67918691429d4c58f749d455985ba4e991ee8526693ab5e623a93a3c61bcc93adc93e249b8f74dd275ba1432cbb99a4eadab93539d2762448c7ba4eb75c9c685172a98f7a2ab6873d)
(br 72
(k 8 14 0x4fce735d891ae7ba1473a643de569ba6b611ee549937105dba8a2a4f3d1ce9d19275455324dd154285d1263a93a991b1998834c94e85c88919cf750c999a7a8aa16e24dd2724ec926e4ea2a99b0c1c4cf2a4c89929f022e6e217a5172ab917a4ea648a8f74cd845e95371a1ab46482ea2c8a97a69a66d60ea99216ba3dd4b27b27a792739c8aae4c961899b2b6514564e24649279e9273a8af4ea647b943998f79e8f7a3a14ca932adc8975172852ae54ab6e253cc324e5969e61b24a79a655d155e93761a66c2f3)
(k 7 11 0x134939969e8755c95d675928517e6494f14e755cdd493a7a8a92745464a760e2e4bd798bca747565a6441e7a16f6b2cf4f5c8cb2e4a54cab43c85fa269d1e655ceab93250a2869d454c6ae4c9ba95344cc6912b956dc49a8a728ead658d7638a74557a2744e9259262d8d2571520e7518e1fcea8a9e57361)))))
(br 158
(br 96
(br 76
(k 8 13 0x16926e2d98e3fe0493aca5b712206b6afb57c08abb4c749395ed4927347225aca90ce54b02b4d9c6bc5f4247c93e07121ae1ff025d3026520991217811e7698ed141fc81a9ed22df4523668da6ca60c79a9c8fd5f025a440d4e7be04ca644646bab4d9416ca31e86b9fcc3813a95d11fab98e46cff8913353a1640e3f692364eeaf8142ae4369c1b28beec4d14288dd14d10ab974625e91d42ec6d21fc2fa9c4d926539b4651668523e75c883f8f3498c3539748394e8520e650b31566ba9c8219357329d70291)
(br 100
(k 6 8 0xb3127409522548920db4b69524097d604521026d1d6579368530c74abb12b2857d9d1fc0861b64cc917c09fc79a9c1a6a475e448de06ba9124e49d79a1aae2aeb5de74229c75a04a9052aea470345)
(br 196
(k 7 14 0x8d893a16fab2ae4b78ab269b34508955879143abad2b2a157210b7d5952224565c08890a5b15e68a211125ca8a09181594ad3c8a1abac336d22479652463657491b0cdba98c0a5461ab422db691a2944a9aca027028e957135652d2b2a2424d4e55a15721e6abe04539568523622db655d74d1489d429d1fa296d4750a0651d4491b23e6f45c28a2d22bd)
(br 208
(k 7 11 0x408a285102bd17b666ca205b15e8b43a97a41030a055624f5763c741850a2ce55d0b99be80c639428ea68e66ca214429d440b46d2b929647c8f196ae8d875194ad5c8952142e54e5d2f43092a75108b945c55a9c5c81bcd0ab7924e8eb45038108f984d11ce1c8a95ede6f65955b57c47dad578b8af1277f24f6b0e799c1c4ccc3b2c6c64d26345e647cbd61d5ecf45)
(k 8 13 0x614b7d74216baa2ec43ca3ab6a8ad11226886da4485aee445c8c3bf849d3d5d8d88b83e048e9ae35eda516ca6658d267652671d1b65bdb4e68abb28abb6d14c23ac6cb5cb924458ceaa2923654d6ba4cd652f4939541df27b2d16f249d4523689a8b695e489a4ea28e75163b91688ab1e75d6f4b4abba92fac8ad31d28650cd1b2aba5ad7d1aeabafa4cf5365bc8615e565577224cd1f476d345e08a2a7f1729ca7979539a31b1d642d6e558916d85da2ca7838bd65dac8e9d65c9ae4dd352fa29ed71d558cb35d7a35d6f57055bc94f8f97923f6b5754fb3bcf0281)))))
(br 104
(br 86
(k 7 11 0x18b216b347c3dd6f572a6599452aea2ec4a22cd13176b9b791f44d26f3069618cf4887f1268f47d720c25190a51246675bc9352c6c3495e33d2223f695c89fda59952cbc5597d2776916f715c889da54a5f5990b7b2e268b43)
(br 76
(k 7 10 0x23c93b2c81a8a3dd22f3145b394559c6c5f70254893bcd2f46d23912c622b2f63981be94f8da8b69122a291d1e6f23cd1b276a2c7d35b4f14ae93b2fb538d97d515e61576d294aba4f1d0d252d16f258d79236abdb424d7436d172253d1311b1ce6baba873b516d3b11728ea8a23bb92176246d1d16e4a8db45c091b25f3b516d2514f224ef324f2f25e53c6d2389)
(k 8 12 0x51dc45196e9512fb889f34a44604baa92e255f020e571dc88f186f31231b34a9446cba1a438e051d15f454a88d984690ea1668b2bcc73492493a8a2e455c0945b485b93581309c54a20697a8c59892f30da28cb9276b3c59071b48e243495269499a4f9913b63a3769528696442073b44d0234da4aea27715c92f46c5fbcd221a48d8a79391b50e76b923e93a76a518649de691c48c305d24de65c56eb92a479a4439d0ba7a269d9ee30ccb81a7e2e4c793a976285)))
(br 72
(k 8 12 0xa9166d90ba57451175725944588b38d7593890d22e4c21a762454f346f12850db40952ad1c61c6bd14ac7838ab3b33355d279792715ebd34c93b0de62f4d710ac71aec38d8af2ccc730d5a9928a49f728e88f1b71f23e53987b91937d8d92753d5d2f4d323ec379852c1cf317229d8611ebd8384ea4ec379a6493a17626c4b91c46494e85186639277ba645c85cb1c63b24bd4cc1c349862ccc34c893d3d0af3c4824d1653a045e9865117a31cf3a794e46d86992a55b8129e4e861af4755c91b5491b25fb120e6111b5c91b4559271c48b90ca4bd72d498b3acd7ccd74758de8b91b3cd8647d4e290c36491b5c98431d07528ab3cd075c85ecbd0754ec47992f29e37894284d194499865112640d865598448e3658e87b11b667aa55b71)
(k 8 12 0x2157231d4b1f0938d927474a58398579d9c3de0e29f9b616364fd4f576aed71ee8f88ba796729f1f5394f1d6a7548cb44c69b5c63ae463a9532ad15d52855a5eeb5499258d1329d172c6a5e3499da4a792fd4d757229c3d0c4529e4b49142ed1399b024cf1a610bf75a26a95685e9526929483ae4c08c0bac5e966a1c4d1d5494f2a71b2364cd1bc6d0c97a868dd7573b113a50c36e9f1b22f4b5c9811366164e24358c38f98da18b92866954ab4e371))))
(br 154
(br 96
(br 188
(k 7 13 0x34503696046e4bd1c99246c99bacd7408392a4759ae812adb44682edd66bb9c9da4d02648af4c83cd8668b123bf728d0ca2bd7a991d66ba04723dc591b71f23ed71864099255065e0ac2194487396f235d6811eec96cd14dc91a0e4a96491f2868f287372667baac61c6d32cd)
(br 58
(k 7 11 0x3428906258f72993726c866e25a12cec94482d409154cdb43c8a2409616851508f559a211164414ce0451ad255cd9073b9ae828a7c99abaa329ea73c8a796ea70bb739153ad6e9f1ce3ad1eab408a74cc5bc54bac7d32b929e35f2235f02704c9448d7605b2224391445796653b2762365a25b48fda477c553291)
(k 8 14 0x6842369f916645c9320a55a6249946e04c4853a44ca2055a644abe051b75102ccb1219c51c097a6251b5d1431274f458396194e104cd4cd84c8841c08c3ae84091b81b683920499b090b624a78f3b794fafe0461b123ccc3c0b336d0b9ab86bd5c99bce8aa5dd453dae45cf751ece1e51f61d0984144972e84dadc75aac0e6a7a28e725c9f1d6ab5c974bd06ab69b50240c7b835aad023628728994654d16c4baa8a21c48a2584d14097458606a5913399b5222fd3330cd106badd365593e57861194293440a26d61187890cd14329543895e9146b6430ec2584ceaac6cada19572a29148aa34bdc486c91a5e8841aec20bb45d88abd148a39d09695b43ad57450bb32845e8635aacbab94086d3838964447d8592186cd06323f434523e2eae53289)))
(br 104
(k 8 12 0x1add43c9c434aa42ae0e47865175469132264581b6ad22acc3b8ab44ef6253c5b8b7ab9976d1875dc0981b4a6440ad2248e248861e0455da5322447ba64a78e37113bc49632cd1f4cda76a750f31449da0440976ea244e20ba40dd6d22977528f130e22e6eb4fb88751ee3aa948d1138d9e691c4b642373bab969a385cdd5712fab8cccf7a787bdd4599b36915abadc6962bd8119d52e2452b668ba1236a28249c73a0c26cd17124ed4b46c1ec493498138d142de8a9da06ea1945d14a64dd5525d51a58d4f22b3b09334849408f3308691cd155a51483c5479a2a8d9d53379)
(br 72
(k 8 11 0x5128ac96d4649d4348bd5c83888fabdd59315057dd59247c30abd034ca74b495a4caba1d54e47d86173150692e8cf30ce2d91329d7996d0c94cc54325329d83e04186a346c67986f36c94f62475946a511b3cdb2b92262e512a92e864c54519e68db64619729d3885d274a7aa55b7111b3a9b55393a186391b6512062a19e38a249d6491b3dc40e167ba745e987154c8516ce59bcc5391b79a3c7b98653a8db361)
(k 8 14 0x1a4d4a74659d62f49d898892759aa9113335521854ac91c63a9a522475d08e71e68916e5e9e5b24bd1b3cc5b9138d9e67d18e3a9853ab90ba5c76a1c630d774540f423a8511253a2de2a0844d9e4752365156e3dd1ea56c87d236892069d6491723cd727f3b27e3362aaf25e8d92f7b8c78aa4d034c86ba74274f75b986cd1e68a8ea3cd3a7d17a5153f859eea5061126994e95d275c6624998aae428c8bae2795c93ad9089bc9b2c938d845c865b649d5b4549735d389792746593aa93246c8e261cbab9ba85bc54a9568c7193151ae638c732d1335c8252a742094a5c9d5323ac6cae44ce2a4e8556c89dc09c42fd526488fd3da15cdd455c6bd3c30a2572adb89130cb287172874f18ea7a292f9fa945ba74a28ad1de8bb58d7ae9072de2e4544bd1ed9a7ae43e972c90d7a28d73e85b8ea615c8cb52a66c281))))
(br 162
(br 176
(br 157
(k 6 8 0x1172ae9fb0c1b6c91cec153d1c3095b5c86bd1c95d6d82bb18646d7216e61648a345d22e30cb8b86498491236bca2ec15393718e9fb2586d9)
(k 8 13 0xa1c5c5ba7e778f78e8b7b062f6b2ee738d9798f33256e15ed72cd961cf8d14e8936583470a32057a12257af432dae8998657a753245c1ad6f6735cb31ce8bd0d7223b6b53c32e9f473bd92604c0d9c3bd4f4742c4492a5eb6450e2e61aed83650af16f6bb29170f3458bd2bd6e35ebdb3d94799675f7b8c9196c15d8599965bb2459ae4c1a38f31e65ced662ebe34d77a3e4c8babf67165408b92f49d38982b76cc9c20547539ee42d475d9172d62de8eaf917b2a042053a59c51a054a5ad83a16c9472ae59de65b94f45cc338983a10be5dd032f5165ad17b39655ba057259430f42ba8c153d17afb646c982bd1eeaf2ba47a8659b2d9217ab396f6511e65dac61d7c818f353d1c1849d4599a50ecef713a308f748b8d3337))
(br 96
(br 68
(k 8 13 0x16d2ca22a048d8af154653088ac91d661a3e27cef3593730dae3cc8bb2447d86392a99b792d645ef222932958bb5ad1b9dda46b91f9d879b64f747e4f891e65e9432aeab3ccbd4091f0271247d2746c57bcc5f9ef43648f722f2b49d33910c3bc88a468b5de57a1b63651f619148d2d6bdc488dd94869146191bb38aa66de48f91f61abb8911f577122bef3b91c91f1b23de6624d4e45aac4fbcc4daf50257485e24b599b7917a95a7f694cf04b59b5c495f23f8923e3bef3b91c86597af742d1f4c8ef24666bdd0b47d93b1)
(br 108
(k 7 16 0x6122c7590ea70a1a6d6e648eb559944daf45b981043a12e843a9c21c9726d6e652f502791ce648a1e54ba1357a912ba50d5e0eb2fcbd4d92e26d3e3ad564d1434d994399233cd3e7140933194710e7721372b16f271ef3f23e8b9a33bc48c31ced12ce93d3cb7a96938e75dccf428d13e468b3799892d22123586186f33ad9295)
(br 188
(k 8 15 0xa90af3289749cba46865408ad186bd3c92755d2a25461a345a23e952a899a648d668650629512e3de4e66a6493ade8f93377a0782194999332eb34dc87185a34dcab4b5a57623919647ce75d91f18664aeca79b91f23f23a184a8e44aee45393689a04c916e54d9a9999826d1a5492a2fd0264aec5fa4c5691f4c8e74aa9e766107b9251a1e447f428d1c913126eb26ed70931df3b759436b8148f9265e955024d)
(br 178
(k 8 13 0x8d347320671bc088dd0944469a38923e9391b2e52e548939757a1a2f74691f1572736a6448b243c96b6885d2e44c9148fb47121e6994cd3bb489528677a048b9dfb90bb5be565f51f93a778916e17e669dda7823905138989489a1032510338946846b83891991ce84f227c9324e3b9969d94349aac20e938b91663d4e26d1a1367936adca1b6c53936bd4093429c49aacb74088130ca21e653c7ca9bdc8fc2d3230d9247ce72ac579333bd03b926e28e0446d2bc5ab649c9bf66ce2bedba13273223e85cad3b1ae79a369391f42e77a108763e3e47e17c1c48ab324c315ef31af1b15e47d4e255772715e7bd0c39cb9408a239d3264ccf2261)
(k 7 12 0xd12059112b489b10e6912891b890eb34502c8b135d021c48479e49da448d2885bd5c77bcd038111f29f0b408abc7c9d9970b4c899648af97d8ea04919474994e993272223e81327324ad5b2771fc490d2be53eef1f1e74723e53e570b16779bdc4692a59d0264967be967ba947b6e64b3aeab6e448f95b9de274261)))))
(br 104
(k 8 13 0x34df58d59452de5691e7811e61e68d9854a46e84153a13084d14639bcec479afa33ed62e471499334744924e9dde54a2dc7d1729126e5aef2a5408a327c499e4812a48d2f2185023646ca049238a97421f4122f33ed944ed4b7964dd41a4f2276d9529073252216ed924f651e471a766c869296d93ea94295b21a4c295244922e49da4c83a8655d1795a7ee30b793a469fbdc26922cf0e73e9224692ad938e2448ad23ccf73e8b73dd1a0fa248c33cde47299286c8883c7d67c085d943e2b126928652a043495728753d88e6f217299186a194449e0e2cf6f24de65e51fab86919e81a19343c8e6ca11b655e4619764998f5f5891578115791b28afbc9a45da043ce6630ca59b91f9de84c2ad)
(k 8 14 0x5baa489af49bae445d724d0cf548975c9845c9967989a1f53a712d64e8410d47122e2e9849d5496b2574f5c87d2e49d64dd441ca798572ad14a31e1631c977b90b156c73253a9923a264f79990b95a461eeb95695d24e91a3c95a6691a8cad1ae12765308934ea66362df4f574c3287230c3478b97394b3308f2959236587277995d4fc5caca4cccc4cc9e0e0c34c99261093326ea47f12126995689a1869930d94518e24ef124eeead90c34c95a9d0ba5689a324993085d13461c69271c5891729ddd5b22653af305cdd5892e8e2568669849d4cc1f0291))))
(k 0 0 0x0))))))))))),
    (br 66
(br 146
(k 7 11 0x10b27279a1753292b0cec85cbc9d90b34961217a93e90b14b85d85555252227761525395cdf48fa6243c73c4c71cc5e645e5e4f5139dd34a189f7189f6c8d94deb618b179d8d943e5e41cb77988b912c72969db9cb72769f85d6483a5e1dec3336c645d0713e66c2e4e13f171470b9d8e711550c5c85c1eb341)
(br 170
(k 8 12 0x41d755856b16344de75311338e6e9ea7e3dd6b54e731711793cbc77a5e79840cbc8fac693bce0e39e262ecc52aee32365bbdc9392797a635b2be4f56f1f8bd348989b42cf628651204d1cca5644c7b4ac524c38dea4fa44c7b29f2b4548daf57232d1b52ca438d126c98a1a3290fe89156c58b8c329289314d985929252c13ce2631428ce4289724c49b609142c8d298973b18ad64d49225c8872bceb838f33345bae493dd6164a44e94a593442ad6eb98b80162c7793d66d8c94d3e3741)
(br 158
(k 8 15 0x3cc3ce624899b5f0b79892266dac8bc2c65922228693a94b230b73362e859e753262585822ad9679cec619ce44d0f41cd2488f31126920e911de8da0e5bb34c215f173cce70e75b89b558f3579a4911e6274d273b345245da34d10f61943a9857a4493a9455b2244942cd8b8a549cc316e304e644b3616216cb22e659e69133485a96777d1264d84d4f85b96481628af1a57a15f61237494c52224c65a0e8daaca344898a36511646596e815094318eab15635a3640c1c55b2c22eaf26c8750adcc223c7b96f4f3bc8d8bd5ba6c3dd5626d6ea122e5ba0e65abc6596e83a7c5223c65852bd09b8399651a245591726d6ea122c744d95e2bcc228c8a1e6613454b29087559465788d8a75218449167221869245c5da6caf20e875089b1659123749344d20a483d24d1156a14891b0d7075291746d9b41)
(br 138
(k 7 11 0x14930b414c47ba1e2bd9618eab136a111a36cfe2ed36af6091d142b930c4fa6c3462e3de46af5bd0c30c46abd962444491a2acfeaf26d822775123b4929ec8a934128698a93595bd5c286562571da884dc2cdb39d17ac8b923b912166dd26830711e49c9b27698a1d6e2748bd654124f2957bcc62450d670a26f6b4ecc8d7c9de2559b6959142a08c31dba85b5431d5643f8c35bae6fb39)
(br 142
(k 8 14 0x3bd2720ebb4cca1b8cb0c2c20f5b4cd762adc64bd3314dc8d047ba174913739d0984558bb2dd424a93e46d4628cb7adc9f718a38591b5cc2dccb610a332d3c8bb8c771464f8b957c1eb612f5b8e73fc6e66c531a13e939df5b5d8bb998ab7193b5654985857c1c4fa8d8a892925188f5b99632e2624ec5878ab0c7a4a972b15f432db4183d4432c9b28d125a57250cd4b2c578fb5932b690b25357341c2857b0420e2e87adca314ab998640b2ca19971bb08b72824f946e72bc87a5ebd095a78ee44b2f2225e32cf65ec3c7794f1472f3bd6e63c6e9329)
(k 7 13 0x4fa344a55e7f3bc8fbccc88d24895bac99a98b046c8f74698acb13a275ee15eb994868abe3eb71ce4a5e614c69254ab658f74a5831316e73a468b8e7618a0d8d9a1eeb9294adb22b0c5d23157335df2fa789b22e689d4d922e9d98a271b1ee47de63ddb61878116e57d642de9297ae4a594c3c4bcebac92f3acafa7897a064e47d33176b9a5e91d459b07))))))
(br 156
(br 131
(k 7 12 0x57cb7c0ab2b694b1708a8e757e7c7395f73acae445d23b188fcd414d36da28533acb348fade54e7a4d5ce4bdb74f29a32d4d4f6466dc9ca79a12c4c515f977b94d3dcc5b795314257d0e2a15e8725ea9aac62d34509975fad943314b125436a8457a967b1d)
(br 141
(k 6 9 0x872ac4797628abb51996e716623cc54d556f71ce39cf66091f51b1c8f88fae4afa968a45e6228c71a8471a4c94a7acb8ea9c4d93aa48ef53ce71ef494996353e3e274eb50996b7)
(br 137
(k 7 13 0x22eabaec23d124ed4d4e9429a92945d1f46929938b1ca53d4dabc4d55e45d1f250b37b85b5ee8fa34c531261c9d5e15f1747c4ec9d3ecb1124f92a508b15b51a1ee8d3be8645d295364e49d171429da7d36c129a8e873cee862534f4fd1f9a929276c74d98aa3)
(br 139
(k 8 13 0x9b30c58956ef136a5a4ea72aa4c62a2267a8f889294ba4a4509873d47cceaf1ce538509fc98a3498a2a9b5787b94e7f3bc8f8f74a55e8d9795f364e328b1f1892868b3d92a3c718b90658a98194a349d578eb27b5713aaf4989d2e446abe3e3dc5cc551f9d93d26c55abc71a7ac71369d50adc28527295762953a2ecb7458a12dc5093ac50826d8737ba355ecb0aa3bd275387f5593e24d3b4d96236c8aa4cb127c44a6d1a224cd474b127c9b4a8d93dd1f263154f542c1)
(k 7 12 0x2bc235473b276db2de9ba4e32e771d044ced46d924ee30c228d622bd8a28db62dde75b066add624498a4edb63bde73312fb0ad24ed631b25b9834f2763e9a359c28b0cec65c9c448413448946d66fa2256960444d64a524eb9a6959294d2ae6ab2911d5794166a56526465255f13b5753e765bcb94ac5085babcb95199660cedee54cf725660b1e7e196284a3306be315571d505299b8db4d63f15)))))
(br 146
(br 109
(k 6 9 0x4c53b22f5920e41d3645d3b8a9cc8b9174da1641ea245e8641ca39ab3455a0e29d9660c9c29cb366885a8d72216a361917305361418aa3e99a349aa6d5f4b)
(br 133
(k 7 12 0x4facc6593e47aac5d8a13e851b1d231316e2ccab4788f4f8ef27e2616eef27e769b142599562ed82839462349d5bb345988b5b91f23e6b27649a054639c5d8bb1fdcc6b2051eb90ee8f96e224c11e49d1fc734f9495161e6385ba4d490ef1f5d8b7c7d46c3)
(k 8 14 0x5cc1c8389bc1ea29ecd48d89193a8aacd04564a318e509024eade2a47e273b23e6854923f5f2be1e47d3d898c4c9d59838a1c3e5e54498a349b50c41eb2b7a98e323f1346c5dc1e6a2e453c1cb9d8d455668224f151df139dbcc5c986558bb47c67538d91233d579733149b58c57d660e07d3f91b5f1c69ec9c508bb38eb69ed0c5ea7a9b60831c9ca28afaeca2abe3e55ccd2ae91313459ebbc31e8aac8af3366a22aafa196f77855abca1939fcaba8a718e7283578aa6c718a731c49abe3e2be2a8d478af4d54323e8d0ab9e8af8e6a72bd435ceb727658c72ae1de771515e38ef66593f5b29a9da8b1f17da2cf56f17)))
(br 96
(br 165
(k 8 16 0x9baa31d22b3b23a9d8f39fa8b0b23f171275261a44eaa4ce9a50d4dac893d8493d263a42e8b29085a242df1b3d2c6c2256da57d3ba888baa73d27a6cd148597a6cd849d9b351236a9a169dd26fa4ec9dc548ea2e79a761757b3d13f6d13d44d17121b73b4bc9da8b17b88aaa1a892544697a9e8af25692a8c7497927665122be92b8d165238d2923a49c4c61c345bc6c40a3e6cc5e9a2910ba492950ea24a61a16d8aa52a8a3453a0450d5b38d3342ec22be924bea2898e8f328717aa8ada1689136a4ca68a4509b5265223caf449614bd07a8857a2446ad25f693298691b4bc4dc5eaa23f1742c42d4e57a244d89b44ca68a7d27a8a8d25e8b6a54b2134d91672247486c544dcf54216f3d2864ef0b154369341)
(br 138
(k 7 11 0x55abc4d95eb724e48a9c262aca9f272a694d46d6cb23a283494d91d45d5f0717d23493a63950a793d052248c566bea8a345088b5591e86c9cb75792322e91d7d0b1224ac9c51a344a902b7618c747493c8c9bcec47c5d3757332666924f45eaa69dd4485a7749c489dd4555be93b2dc449c6ab22f5322e919539db1eb25655524f49948af24f4929266a868343)
(br 147
(k 7 14 0x4ec505570743ca89434eec268692890eeb1117b0ca45f529b092f095beca6930d22eac853a44c33349b1ef1343ea245c85e548d22ebd2af1d21759226a89b37d4494994d14b08b5c5d3bbea5250c4f8958eb5a44d7b892be5ad618b9619ddf5291491714948c1e833d2525ae1a2bd41838a2ca55b4f62f551ee224b1ad8c3948c3312295067a2c4c723d298792315e6da246cca61a2ac94aec3bac6274d)
(k 8 16 0x951f43bb0caf11294ada25279c4d07a88b15ba3487a2e98a3a2375f544b7619fc9d8c761c2c8b90daba3611eaf30e9aef1de8b90fa69e645eae8d90b83a6c4ae3a2dc698b917898479131d44cfa1d42262eef1127f08947a0e24e2686a355e093af9fc4aadc8d15f4315f0d13f1314f1b23f0b618ef032cf6af174daec519664f89f18f1330e1645c499cf1d3f913778ef4d844b1d0721a9491741f0e27cf2b6913186afa1850a6eaf31d07a8a348ea2e7f20e9b0f78e8e7a2c2c94a168ba36efb788991757a348bbbc53c2c8ba3a579fc8ba6d76731338eaaa42c5ba0432a356221fb1504ea42d492c31d2bf552674d14f454494544d07a884d1cea485bd84da4a949be869a68a48bd067acd))))
(br 166
(br 101
(k 7 11 0x7f50cb715ec515e5b8fe2cc53b0d1322eaf30dbc8bab64fe7a45e5239f262ccc51fede7313e11b4552a622350d578818e91f89aec89ab6a8a3e29e7a13aa1c5db22dca711f0f435136191722761988c329c4cd22ab40c9c27f294cebea88c32be864a4293466a22ea1a9c40aee4e14d4515e61146578a48ba3741628eb2bd6f4b)
(br 91
(k 7 12 0x1d69d09e4bd4f4c53b6f13639d86bb13a8fb343bf234b1364cd5e25699abd762532fa59234a64f0d26697a825cde649c4eb364615f5b54450cf63b0718a2867a798a7dbc57d2d2794c3c5d8c0abcbd55c9db8c49d3a57b16b63acb7a4caf7b8c0abc5daf6521314eabc4e95f5713a58cecbd09d31cafa789d9193ea19e8b7b0c4eabd4b0c3a7b363f17)
(k 8 16 0xf71cf1343c1869f29cb7a52b9a86a9abd1a365de2bcbb3f82ed5e8d1ce7f3be1a38e1e3dc7b9fcc52530f51cbc4edde126bb22ce71279e8e7949578fabe264a45c93661956ef1614f662a2a962f64ea7131366b6584890c393a627f1169b9e9458f927514c394abe2e10e61a3c2867f47d864f566a70e64f5299399a4a696af87bcc4c5ce4c54e23ea731c4febea191f9ab9d4639d0f1cf6f1ee539cc3bdce63d2ccd3d8e71ce5d9fc59956ef1ce468a73f9df431865da9647d3366cd45da1e9b47c6c5d85da3e2e2de314a12f502b9ac8732a228e7b6f2869786b5191ebb176a8d2e3a1ce5192347aec73dbe9e48cf318ed91b681938a126b5b29f1f3128d9022bc533d1e73315e40935b9d459b07)))
(br 176
(br 26
(k 7 12 0xef08f7385eb1e264ee1a87a5ea315e4a50bb8893dec899ce6a2ecdc9c66cdc559a2857c5eaa42c99bbe1af32aa4d9866691d2c485a74a18783b9d48121694a761a2bd274bcf323a9ed5e2eb730239d17a192f779531872945d366289d11d5c9294ea4cbd2856f1b15e22eb1176c55463a55caba9e9d19a99ac45ba4ec55466a2bc8ea2f871227599b5b5c67a49eab07)
(br 16
(br 162
(k 6 11 0x12f197812f442d8aa8a7b492b69eaa3b9043de75f859573ccb78b862a4ea5b2cb721e5796ef39d8b752c71aeccd97e2471a1632ca1ab789448bb56d8a44ea242db3351966292f3cdb359)
(k 8 13 0xcd97a3c5791f0720e97a8c5788f3c89494d2f146335275b4695739c5191ebd40adc317024ce9642e4e23576cb2665293b5890728d1252ca9ee448d258a4acb7cbd5316f3bc489db1224692b12764ee9289366fa1464bdee2eeb6b10af839e68920ed9316b2274a311ab716e4eb2cb1ab2f394c34778cb2990bad8a1a0e5313a3d20e3ce1632e5273c08adb2cf341c83ade4e53c94aa2545594c47b9d2a285cbc41e2e948b979d6d764ed9b351e63aefa5beb239cd92f479b025e9536ce1c7990b9ae74a654c9ba4f2955885d2c83c9ccd97d54b78db42c58c5d29c3865c5d3b0912962f7d0cbaf9df1d4a55642d0f3bc5ba7679e2427d7666cd43bf025299b7d34a8eca6b73d))
(br 46
(k 7 12 0xa32365b92f83b9c4de0e7721e5b8b783abc5193310ebb448f742d4a42d22cb0b728e521858a2bd0746cf3448af1362d13b57c7531312cd58861176891e72915eb1528cb48c34a9a5e42e2e42c85a24b1316b245cc5b8889abc40b2c97af653551c6b88cbc48a332d5b38c5187f65bdd122dca362841146816c832cb785e26a3450ab1471d277454496210744984d15291719661345233d)
(k 8 15 0xe73cd0708d51916cb1665785598a9114e9d22c94abd9627b1742ca2c3de64a53d1970b1970f4356e1b30b36cf383c9c3ce7632c79c5c85cbe8a9e8a34bd1b147078e89bd551d4f65256cf32533f53d1d27f551b345acdbc4f5ce8592920ee722f57136bd5b8949436caae86a172f46c5ea17074790725297b9d4644c5c91a4720e14dce73435e62849d22643a3446a9596bb19632ce32163dce8b732f0e4a65e2f45db2d57ad8cb176629631d13b859b27190badd645d9b37d869531b37d1e645e5f59aa8af1978756e7a4ec85c7465d668b4b15727ee74ee161e7574eeb64d4afb9d3b9983b91c799ce7acd))))
(br 186
(br 26
(k 8 13 0x1cea33cd0732cef26c51b148ea2e1231d8391d1b6a322eb7a18b7658618a54179c54a0a3a2e45cc544e9856e2f4a530e1621ea1adc9bbcc8ec1d1b4d8af21a99bcd1b7798928b5962dbcb88a1526faac84e9433d27679d249ea2b31c48a5506da564ce9b39729eb6e0cb1a9f3d9a91b45d8b81142a2b4a62aa21e697cc54954479d171225e29712a8d16fa43555516b244c85ae42c9425cdb489e453d1e68dcc66a21c839975f12b172f63abb0e72ec97a9c9ea8aaf798e74744a93b1713af322f431772f5b8a117652453892177383850d150d4dc5f58698a759727)
(br 46
(k 8 14 0x1cea32bea8bcc55b2c5191343de628e5e316368390b4bd1b27af317307216cb39885d15511133d0b7a2df448e254116f1d30dbc798b13157d262abdc541aaa7a43465c5c61c2e8a39ccb8eaec5553dd2885a82611e6d92c51a364184cba196f3dc491762e0445d557991d2ab73838a72ec62abc8b6590d234b110e4da2cc711aaf5bc9c8e94624e9114e9521a47a3596136950a39d90e8ba356e27b71131d2aa359505e715)
(k 8 14 0x39d1b41cf315662b2c578c3ab8eb5e90779879abc46a84bd479072f485b9d465151b4359647483a8c3662e85a3c2c63a98adc85a26f321644e6a4f63acbdb847a0ed92a2e71518ea26bd1d6cbc98e34c55523b5114a8eafb3dd2aec1a4a52f67a2268d1e6a525ebda2883cf483d463a2574523b3d28ac4d46fa4f44767b89a0851cbd073cc869e6659cc839e6bbacdbc5797a2833d44d0b43de626ca2c3471c5d0f3cc4ee2e87d0d2f5b8bb3135721a9aaab73838a289d55a1b7313aa889d9ee24c322f3165c9c508a139c5caf4d98398922e5ed0c55972438c761d5d6e22eeb30c938c346a1c55a459649c5da3c93cfc5bc3de715)))
(br 196
(br 46
(k 7 12 0x13babadc55b2c5b99743065c8d3b4beb213b4492a52e357da48cda0c34858b78a844c357dc698a4bd4f52c57d0eb2b4883c5430e34c5a095f20eab38ea31d1c642d121ee73d0d464353153ca4a6264e9f6b1575722f43659172f56e48e374521612b575b8b722f4554c8b95757117a2aa74365850d571d2872723aa9d3e0e39ca7c8e373d)
(k 8 13 0x1a283b1c66a96e32af532968e86986d04529a26c9173cccb508a15ecf47b91528e8654de697997310b11e69d18b9115771aa76d9aa820d2509143345920543410ead19eda4b1aaea5aa6b48a1364bda088ed0c8dd2c65a775b236c8af67b8a565d5c89a77539edf48b885dad9647c4eadc8bb2eae45ca322ecba19d5364bd7989db14d91431d276d08f74e9b28d27aa5c288590bada758d3643091b5091b149a33dbed145897a2c8e363497b6483b15421971598d64839a956465cc62a38cb7ea4d1286bee45318e8f312fc8b0b0b1e70fa28a117b1d197315167b51))
(k 8 13 0x11211a448a4d1c288909b00f0493a36fb5911249efb49253691ee9491b276b9c291b287292c6fa50c83abd5728644b2eb222529b489dadccb15707a8c742dd2928785a4865ca6d223acb41c94bcea3151d644f2a28d7227f1754ca4cbc44f2a5cca6fa24646e5f4f4c6e2196bd42c85c1d13acd548d8cbc0aa229ecb2766596f433cc1b36ba7943b3983ade1450e2e8da275522643de7519489b196c88658e7428916ba59a9aa91badca4a48a35c92fc8d4485b2244b66fa28c8d11a89146d92165b946c5546b345)))))))))⟩

set_option maxHeartbeats 4000000 in
theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.H3 := by
  intro c hr hb p hp h111 h126 earlier h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  have edge : c 110 = true ∧ c 127 = false := earlier 0 (by decide)
  obtain ⟨F, hF, hc⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · have closed : ClosedState 0 238 (0x500044001000000000000000000000000, 0xd1188002000000000000000000000000) := bundle0.1
    refine use ([(110, true), (127, false), (111, false), (126, false)] ++ [(120, false), (116, false), (114, true), (124, false), (128, true), (130, true), (96, true), (97, false), (115, false)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [edge.1, edge.2, h111, h126]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x18500044000000000000000000000000000, 0x800000d1108001000000000000000000000000) := bundle0.2.1
    refine use ([(110, true), (127, false), (111, false), (126, false)] ++ [(120, false), (116, false), (114, true), (124, false), (128, true), (130, true), (96, false), (151, false), (136, true), (135, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [edge.1, edge.2, h111, h126]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x1000044000000000000000000000000000, 0x1d1108000000000000000000000000000) := bundle0.2.2.1
    refine use ([(110, true), (127, false), (111, false), (126, false)] ++ [(120, false), (116, false), (114, true), (124, false), (128, false), (132, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [edge.1, edge.2, h111, h126]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x400044000000000000000000000000000, 0x11d1108000000000000000000000000000) := (br 136 bundle0.2.2.2 (br 156 bundle1.1 bundle1.2.1))
    refine use ([(110, true), (127, false), (111, false), (126, false)] ++ [(120, false), (116, false), (114, true), (124, false), (128, false), (132, false), (130, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [edge.1, edge.2, h111, h126]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x1000020044010000000000000000000000000, 0x15d1108000000000000000000000000000) := bundle1.2.2
    refine use ([(110, true), (127, false), (111, false), (126, false)] ++ [(120, false), (116, false), (114, true), (124, false), (128, false), (132, false), (130, false), (125, true), (144, true), (100, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [edge.1, edge.2, h111, h126]
    · exact hc q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.H3 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3.result
