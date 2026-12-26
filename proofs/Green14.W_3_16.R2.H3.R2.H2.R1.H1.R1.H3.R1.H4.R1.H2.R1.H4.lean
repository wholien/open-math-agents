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
namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4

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
    ClosedState 0 238 (0x144000000000000000000000000000, 0xc1008000000000000000000000000000) ∧
    ClosedState 0 238 (0x1600105000000000000000000000000000, 0xc1048000000000000000000000000000) ∧
    ClosedState 0 238 (0x408400105000000000000000000000000000, 0x10c1048000000000000000000000000000) ∧
    ClosedState 0 238 (0x8400305000000000000000000000000000, 0x4010c1048000000000000000000000000000) :=
  ⟨(br 124
(br 162
(br 168
(br 140
(k 8 12 0x9fa4779153938f795a476b1274ae8e40ebe35e474f20685b0c40ebe3dccb918bd40c6d6d6f71325ac3d07a9862c3c5a94b079de543e94e2bd524a852a6ea716664ccc85b0c52ad5235907b9354a5e8cd6d5950c5cae05d51e681af5326490b3cc5d95f0754d04b59864acb5b0ea0e076a4dc39a6291daca3a474f20651d525dccf3a1c438a946b98a678997b9f438a572a193810a2ace744c923c1c68a912a5114a5aa4448e66619c733650f7528a54e8cd1c51255c5124e4b9c44e9853329)
(br 144
(k 7 11 0x93beccaa9a3ec4894a9332c79af6de49cfb4bc3c6d9865d8d7498a53259654d29ab8c32ee762d4bb2957b132569e8a5325961af571eecb498c335ccf9d841252a51ae7d5ec2c6d9351ae5dd5d263ccfb57a5b07)
(br 145
(k 6 8 0xf724f0f0a9caacb0717e65499d961e30e2731127638a1b5cf78589949d6f87ca498937526168996f2ecb99e7791734983cd4449264f53a5d8994cc818a55fb0d6305)
(k 8 15 0x2766d8f32ed5f350bb57c14679e633c9dac72a40e9b2d0d714b4f186cf9a9374f4828b73bd5c5cd039ad249aa0b3b27abd938992c44ae9e7de747b94950e9f8514f6b9ee67d56530b09eabcbd2672f829035acdb324b5cbca1d4c959f6809433ef0a4ed5b1af43bcd345aa9e7b8b15396b67e24325225ad332d563595965a51cfb14e999f65ad366229eb14ad31189a7a627d8b53eccb95dbca4967a7c9c959b67da5e530f17642d7a53e5e40507998bb3dcd718e6b89f81927732e695cec5ce66cb12bced966a3ec499573316267b0c6dad6622745aac443e561ee93dad874ccfbb99274d94717a4f2cab9e1c38a769f9d1f66597d28e9332ca3af6e63ee76c0e1453d2e35cf75dade66d565313))))
(br 160
(k 8 14 0x1314849b94e2f5f614af780c6c4a5762959653c5097b2717a6694b2f143375b89a8c52764b27538a7a6ccd30d9e09d5e4ee27581a78bd4dc944ea5297cac92cddaf0b0bb6b86bcdd2b17b4f93a5233e370513a6487ba95022dc2beca24cafbea0a9d15e42d0366a544cad4c20fa3114a4e9c45f4994e8f75a8314d37d4145d4a987623dc2bcc29d0b77ba54a504a5798a25681b34c29917d30b2449d3a2dd4a81c087ba94be94a9d908db3cc4dd47275af0b54c648da322dccf26681a5a9b938bb15762cd491cb44997a2fdee534bdad8d3a3c857217b2748c2eef24ec845d97b196b9013dc99977191a72157890ae45793b6d9aebb2f43eafd4b07)
(br 152
(k 8 16 0x266f70ded724f011af052ae4bd5e7b98e678c73dc9297acf126d71ae6516230e4e33da64cd5277b98b535ccf958cf51c49abaf74d867d94a3a7461a66b1b0c4c80a5649e5248cd349d431525ed7e66405297d8932c46b9292c5a636d8b9725327116589ee22d8b8950cc09965e965a4d7e9e5ad2740c97d0cafccc5bbed4e2bec510eb897b4714e58d344e8d33c97258ca56a36c9fb4c6dc9c5ed7c539ef2f1b697957afd36bb0f2467b90f18a9332cbd948c53de5e40e6b1b0a9a38bd2d47b96a5ed765243c5a922f71237b94fa38f794e047b96b890bba3d86ca2baa52a67a40c79af4309029521e9aaa58a1ee6ba4c54cd2af15f050e294a953b19)
(br 176
(br 144
(k 7 11 0x41d3717a89c9c9dc3c809278593779849c1c9dc3c49c2ed65ac9bd1c8ccec83cd6f2a720e5ba0215f3b9e937127354ed4dadbec4beae63d5e334a3a959651d0b5e57b4f19235c815290b1f57a44d72c32024e94d187012035b26a5ed1d123dd4251d72b5)
(br 140
(k 7 10 0x29c8f1eeab314658499e4ba3eaa45b8ca30c6d6693b1958a992ca24e76b519a1c9471e67bc75054c86796ea92ea5435d3bb2a0a9d26a618c530e0629c62dac5fb0c4e98f339d8a908b7ba95962753b15262ccd2681)
(k 8 14 0xcf10f4590b619f6216d751e9f2b2deaea8f2f2b29d9422c57a2859e40cbbad93b80901a3c9c998c3958d8c2d07276acc064f3d2764065e2bfb95c482d963646ca3c1483d664f3916bb78cda787b99f690cfa3dcd5f1ee67cac5796a35d632f898f74cc4ee6e5bca1b9c2c57c5ddcd5f1393903132679dc9327641d8a2e6ca811ee67a848399e7bac637350933c887b2489a0ebd3151216ecd19ea9194669b489af44ee1ec54c8c52f4b919ea93e899aa4c54a8f74cc9994a790f73e8f74ccc3791ee2a479268a74ccc38d10f6797643e6657dee890fb83a1f3d508a51e69926f4f4144ca664cebea1c3c50e66264c39ac4d624f45d98b3b25e9990f9d9793eeae9314a5da845d93762b2d031d)))
(br 144
(br 90
(k 7 12 0x36d0f17293a9c62adc5e8a544c5b986de26b792fd2e18b135da4ef70d393889275ee41d275d87962d6cc4b6a42d0f20ebb21ea7bc8bf4e8b94ed8b470a52e61e49c5ebdc57956c789ca46194a31d42294c34497d2952301)
(k 8 16 0x11342c508cf5e95f07142898b342d7b271ee80cdc8098a186de2f64e33d2e406970f17a4bd6e4dc95ade024bd2794893dcc8915f07ad9272dc5dc1e7afb25657c9aabeab28ed313adb8991336e0e32cdb878b30bb52b2c5da4c5d99ea1858c70d35bc2c5ba4f012173d18e5bd6df644c7b9ae9317655a8450cb4cb1b695abc898f23dd4235d4abd458a1474bf1f67babc85a52b917265a947b89785af4fb4f0af5288f12952b5c5eb1ccf898cf798fb8d89d9265eb5ccf85b0c9ba362025fd0c80a8f370fb9dcf54f8794f1ae4d9812f69f43126135422ee762257b3d858a319ea11732d18e93216bd2be0e21693d4d3520e8dd1c87a373b8ca9c3de8e534d70d36795f34d7662d1e2612ebd14327142a7b3d2f0b7508bb4eb5e1725))
(br 184
(k 8 16 0x10b33c9ea749796d91a3739105b790b4b94f4f6bacc8a514652af4f29cca494a669b9332e50541e7a265992de9e8cf99aa6f22247bc4d07c2c747ba8eaba0613ad7858f78dc94afa468d8d79780fa9d6bc2c3253b1346e4a48d139c93319f790bb8387987cf43c952898ea848d869c4e6635e4606d1c5ae1ae9bda44ee05721c5870b46c51d9e2edee1c5af13929132f36516ef727687cf4a18d789cce3a0e39929253d8589a87819493741c4598692c4e72b126667861ac533918d70c32e5ae67c2d1b13b13929072c42c67acf3dcbd953338ea4499a36226c502b992768da267927e51e2643e9ea1e065301)
(br 128
(k 8 11 0x334af276a1e04a6a8769524579aeaccbc968b785cac6698a335a61a6af296be05dd2eaed710e6bcbe172918e35e7228f39ac9399594f5a5599790f28f3b1ee97a4c6b98f5728e62a6a33d2fafabe531312d6993b4cd7627694ab2d33ec94ace1e18e23d8631e8e97abc67a8494d5e2653cabde482e05591ae678d794a7b4985c9c9da92b49272865fcec61b2c859474da4e52153b90bbc513693e556596863c4ccd30c93a96731b)
(br 192
(k 8 14 0x21f2711b2ecb51d4946ba0a92c2c5991d4b59a46d5d53d924653acf16a2d4af95a4e3248cd965a264cf92a3af70cb9b8c355e4e12665d3cc3959271336b196a730e7629c2a93467a760a29c95926132a921ea79db163a2ed472e48ca3ab4ab2c527644d269d928bb1764d0c38d17926d947ba265a1270b1ee55172cd0f29da94aba269d17e658bf49e76c594a0441e4e29eb2a482ac59b3d3a44c2c4ec4d1b928a74ac5da9261176898e9471024d594bca265a3ec679ee9d59672a120e9b90bb490f46d23a491316e62a6469a86a730e3a0a7acc9c3b95f308773d87753e96d724ea7a3691c0c49ef251c5795327acc4e4a19e91c1c5960f1b1ae67a8f0f968772f50f414369125ac4c55e5643e9e35f3a3de4a17261a4e24ab94a43d2a30ccf4495489b165253c9298641e9f1341672b1)
(k 8 13 0x12354ca9ccc9bb2e4ee4e4ecbda1c74a9a17252472d15e89aca4de764ce5b3525e4ce5641d3b1a7971775f8e93b20f2b4766a27b0f96889cee4b6924613b0b9296f27b078e85dc1c91c2e6a35d2333c91cf467cce0b490f735e163de262f499c4e3a44d3319f079a92723b0796d6487ade42cbd5d93d44e4e4eeba33c49a765ec2c6795e5ec4c859e667c14c229487b147bcd4632924a3dcd72e661b3e262954f8393d5960b39)))))))))
(br 148
(br 142
(k 8 13 0x52869a96f33d11a7d9174a9734d22e34d855297a2fcd29e499e6539b29994e67a2878521e5ccf6437122e43cbd448629f5723cc2de1e992364850a3eae4639ae7baf4c3610f22ccc54698d4a90f3ed7a24cbb14e3dc7f189e44998d2eeca715298d0fa615ccc4be8b7314c290aa50bb658b9abe343ed8a52e06c23ec9faaf8d584529f781b2890ac289b34b0ae69a8125a26d3d2ca9ee348bcb4a497a4174a9692762595794f44690fa6943b2a7a19cc8f7315491173a98b6515f4d0f7b0aca43e9a1929218845c3e9a01c09171ae992045b8bb25c3a951a6752f4c690fc0d34136a7b4e1f4924e98cf48790f1548dc6d84c22248997db0913b28fb9eec44d99d5f6c261157b8c9672b1)
(br 152
(br 168
(k 6 8 0x14f2267daf449a947da664cd132668d1a6a5aea74ae9ee0e25ed743a95b4d87ae42be664cca5995b7d546b92f6517ec58fb43d761e43e0ab1)
(br 174
(k 8 15 0xc31ee63c6c335e67d8cb36ef65aca7a9636e777b4d86da6c26f62cce9436d377b6289327c49adc49a946554d5c8f34d89352ecc5c96a59762cce944995e4d861337623c89bc0deda633cd323eabb6e4e2dc69dac65a94a6b6ebf0f21e53d574fd27798d357e3614acb2bed799c5cababe34d27266939dee6234b14d55a196d3b094b49d37131e60a2c54694a2d65b9853a4d449a74b51268d092a52f4f22bcbb176792f45b91a34d4a9d38842b023dcbb3ca946d90a49ab489a750319)
(k 8 15 0x53549058adc33e1e9baa834e9ea4c3c87cfeca2df0f3134b1f689c9e9a612928c97b4d9496993345ca496a9b11ad3aa8a59e8612b499a2e9d2f4b5a6a4a7913f4cc4cef69b2ae9fb4ecbb1105b2917aa89993a5a9171f73fc48b7c3e93652ae9fa6a9ed8493887ea6ca1f70fc490fb0d348da1e5ad54c245cc5117b2a748ba6aaaa7aa513e52ad4f21f655e1e43cfb8d879c3e676518f8ba6a3ee7b61d8e9443e7a31f0f0798794b65dcc43d1799abc6b94b87d5c87af6aa49d4b32a49c9b34f1a22f572f7130fa6e64a194f8d862aae6b6c74f8795f16f0f9f93f9288bad6b78d3aba970f15e8f8fb8bc9e9b81)))
(br 157
(k 8 13 0x3cd5ebb0148490abb7110fae8b5a089d1e6e2909512b4188cfa8ac4ab951464e64a43c8110f4d906ca43e5a2348119e409546297a63927ab906bb81181b2939606ba06f80a8f5d2d6a0d952d5e838abc8dafd3a2427924280a256a7d1654a91a4e88b29c79a4cc32169f44880b3cf22bc85d45414c8952baad226ab40b349eaca21e61b0ae215b87a276150424e1e4da4fb1aea5a42c82abab121e89a07020d785cf64235cf705ab597a96871aac3d0ba8ae4878f72c487e044cce3512af39b285cd37a8a827121e811865fac6ba1ef61544579eeb19a8879e4389ef514e6aa163a52e26bc867aa5)
(br 147
(k 8 16 0x1fc6baf4b0abc5caae9caa37d07dc3e922d70fa8cb44e95a16ac33e9332af49ca90b27d9a30c69a7f6b2aeb71a74730a96aae81c084c9dc27532af172bd0cf449330128e81b087d334b92f4b53520c37fcaf24294cd248992d463b14e4bd937bf8f3abe068225c26cab8123ea4985c0ac2b90eea4a3ea558820e0438a3ea5334799a689ae6a35d101ae85ce46a29685ce1751586ae28e33b51586e7135785cc2e9335157be8bdbc90b3cc9966885ac48b95f61217215c887abca58c3a09631f524619216dd5d4b3d13a36cfe5a961606925254f0ef6fab8b96057a30d438b8a8e5440a6e56e938130290aa2b93361e50d512c45c99a1bd37c0abcb7d5c6baf6274d)
(br 137
(k 8 15 0xa589b55e73650f74e54a66d54c6939c0d344e8a6ccf2a43f02604fa4cd9b5d2ba4cc790f3551a64dc622ecf35d2cb3938dc42d4cd1eea529ea3dcc9a94b63d73b58a59cabc6baf469a8650d4a53d7357aa93523e4ee54a39a62f6878111a44b344eae69b2114a35ccd16b3516b4d90855334c232cc31b7572f4f26942bd336698532132af2aa852f45ea6b215cd84ccaba55ccb196abd364253d37574a1d370257c55b2c2edee8515a5ca4ec28126aab869d3487d74aba1e41c090f4cc4b8bd579857234c9ca6aaf52ac48f8af3e87d21eb1c088d2ae2be66996686997634d8671186b1528c735c63bdc639aeabccd7351)
(br 167
(k 8 12 0x2b4a697b211372ae545045bcfe1631df6205e78117a558795a9f45f9213ce3e4862ea5065a96aaa68b2a74aaabaa59992b1215dc2dee31c9d8b92129258e54a8963812ba539f44592ea587b5c7babe82961256f78c8f334c90e544e9323ed63811e67d1a653a962e185210d39518a58e0444962a52baa8a0a969f61eaf1512871746dee50c817993335cb30f7aba149fa3635e424dcd729e66cb16e8b9517ba4c5da371f8590b294aea036129b210d35b94a8187b348793d57562b091b414968d3aeac49fa0a46cfb45ebb613091b42c8b8aa629045761e8dd847d8d35761e42eaeb125a59557c483162a07020d785a1f550d385cf455e1651e1f4d23f35908d74d456e5a3ccd3aec3ea2b9)
(k 7 13 0x25a8d92d2be2efb23655ca58bbcca192133e7e33e2f0b07d11baec65177b8b748453a6761132818789fd9499a87571ee87b2c79aa31f85b342a3338c8a6aa24debb332668fc861652c9fa976b2175d1367d1028b151526ba5469b33878cb26696b4c5ea67438b899c645c94abcaba574fa52d16539552935d99c3cae916538b955dee30e422ecb2dbd5d99c2ca593357a5a619338593355c5ec6d7)))))))
(br 92
(br 150
(k 8 16 0x58b5c519b158afc28ca70ea936b8875d9434bd7e1fd27163a8cd5871f17666843aee9e5353b938a3e463a1a6b117e69a4e4636e42544bb29c933022f31f3ab1a506ca2eea236e7b8b638b4a84b4ac4a7a4f4124e91e04958b191d446dc86de29b81322b148458da4b6947a798393d4458d67322c66f070bf8f9f61d4db1578d0dba0d9469ac60f1b15630e3e3dc4f5a7334987dd1c61ccd3d53957575910d73f8db811476987fc0da469a6e34e8e7ba675920669cc563171ae7b869aa33328e54c7d2651cb71a7514f54e22cbf0fe51b5c9da629987fa396b54d55a8b4d630f)
(br 146
(k 8 12 0x54b5c7ba7abf1415ccee4d4a0c9d7e9e94b26a3b17e61dcc9ad6d43a7c7c24dee539f71b25e53e3e126c725eaf9991f1b6af162d7a39432eca1b1def132c65644bd3eae4dcafd2541938a12ae422849129f7199847aac3faccab98abb7b98109da7b5c9ebdc4f5af211867b89d6bc9d3e2067b9038f949153414864f4f23e7b86193a6649c9390cf436cc3939038f9dc61a6d4e4cd4b0bdc08bd1dd1f275bc2c27c932dcc77b8d349c9db5c93ade1630cbf8f8c346c98cfd9927f8d1e721122b8d768e143a15047bdc46bc867b17)
(br 154
(k 8 16 0xff4f20e42daf23163131862eb995a6ae5a541ae9a72c6a7decca8f3b1da4a78d7b1d5ea31f282339572d6de5fb9242d222855240c3ea84416da3eeeb3156485d873242ca1123914c485d874a50462c1d13ae93b226b50f347d3b8594f5060f57a8c9c8f913b491f9889dc9ec218b75a092748c89a771fa8cfc8f90b41eca2f3695954241c47e276924749226aed65621d44898ea494747ed2a120ea495dacac7425cc9f91e49d5e63c4d1db092342e82277271af230d783c7c8f8bb34d5e3258f13a8ccc6da1649d1f538b15057e47d0763c6c99a9e52d334995b4cc63c7d423cd5e53d5113ec5ab88f4bc35d27571b66bc7c1d5aea11af3b85a3635d3b2bc6b95ea7c7e2721)
(br 142
(k 8 12 0x51d3307dadb1479a1e21ea1d0899ec469a86d253d0f1a7179093f29e5ce670f4149098717b892724293c5c7994399c3ec33d2de5387d22e9eaa458a46e24dd1b1ef3fb290f46eda267991ee99e34999ef75b0cc448933b49993dc2f73333988d30e22eaa4bca46e22f430e349da6769b08c5246434d1425d9ee24b324cc7bcc4a1548d8ac499a86d249d3327a99de47d48d6430830c3d629893f4894f4fc248f330c3d1bc693f2945d9d469a36a1246d349)
(br 144
(k 8 13 0x1e71f29f572770f161ab8afd5d3bc2861adad72af4f1ef3ba191f2974f4ed270b0938595642d862bd5769c5c6ba1e4ce2e8990f44c5590e9321689a2e85ab8855786383fd0dae855e9331ee99d3d8d29f3d50d54174c223ea13a90b21ea7a2f574ec18ab430a4435e16a19e89347c698978f897aba7681628899d42e99291a8830a2621c7243ceadb1b6c911f8389385899b4e2eb70fb1c8e21c4d236c713aa7d3b4d)
(k 8 16 0x30c0c6d952a4ab2a11ae34c61da491d2563b125e162aed3e3f7115d979175748be6485ec64f6120e8ba3629f3f8f88fac2b6a9a1fd33ba93dae9849b96d8f92ba3e0430a7aa993d043de0617ea93155d28261cf48196e176db54c163e5656d1235666657d715669f3d2565bd61257991b7ad26b023ed1e3cc8fc9d2bb5d349d85fa9f1fa68db3de5f5d1a624cb59193395d561e103ab8f79f8d799d94abae2186c249d57cc8abdb4afd94799a761d2cf4b193b3167e2c4c53deae34cd799d543eeae938cd34e674d0f334e7a8f8b77b88b30c6bb4e675d8b823ec39f8a3b5c49b1e67651ee638ee4cd5a45d3645cf7958bbb0d5447e4e7b86db1c5893ad799d34a898e7b94d3295f3dc69dccee1fc815691754d362ecf7b0d76264ccf71ee58a94bd23e3ce2f651ee6291799d563731))))))
(br 78
(br 146
(k 8 17 0x16e5f8cf89a1c67a769b111b7903bea6eaf16e90902d71364ed176b95e6051115e6bc869a35d11a4e549e89b2bcd7a084d95f2118879d36226646ba27214e4e235d1340ea410ed4a42c0d05395264e898bf6b85791363a8489a048a23ec0c9cd75272a2acea7d216678cf1a6c789867c9ca12262236c6b9b4750b22fd39368cf35cea195889b31c7ba06d71ae63c4d03591ee26cb331cbf93859b3e264650312767c4d5e2fdae9111bb88f7ac9333dc5a33c489dd4f2fc33e2e898f78da6d1a57ca4c9c88a2e9b3a9371e7172e64dc4e9b31)
(br 158
(k 8 14 0x47d2127242e42d724257cec90942485364855e4050f272fa3885ba0602204206ae42e3f7d1121c4621cf734d102649d64232672cd2725ce425050193a764648bc855e4052110157c9c485373b0b79085dc8502d7d48715c485c0447efa3a90b6669b21669a42be423cec623f21204b16b91924258b5c8ca42afa792150440a436f121abd8491cde4e464b14046997f219da942770140939405420eb3958d64a491f49ea22fd2713ec7809034ec4c8eb518c94d2fa2fcea52de435d566190a446d94d999ee35c8f98adb819f633e2e40d2348481dbd5636cf706957bed8e4bc40d0231cc22bd5d58c5c4ee2f21b09571f7394cc34e071922f211ef230a581c7ea731)
(br 166
(br 152
(k 7 13 0x1334451322f21296999a610f1f819ee1af33899138b8b72edf76f1b61de2647df636c8b96b1315efbb78fb3df1645d1344732c712266a423ccfb8b8c72d62688d4c799b64cda644d172266521e8b9dee633489b3d5a36cd35fa9f371622be569089335c30abe2e40d33266930c2af89830b3cc921e43a268119e539e62361)
(k 8 13 0x4fcaf19b1f20e4dd229d834c4d5e41cc71a71747d9b3315953d9a44d5e9dcac53a2e33cc7348b32679108b79dec9f26f4f66881574b7ab781546b22fa59b3cd322ebf1b6c748c9ca7a7695899a6c34abc99a06cd88a0b4128215657cfe2616b139d93b6b8591e66114f3788d5b839499c45d93e0c477ab92b22c63cce2235e764cd268111a896691334c4ce2233e769b1f633e263ee76af0de8ba66d72828b90b7d92b45a66cd3492715e53e5444d565988d579845fad5232123e41e4e3ed172d6266b91f40489a2f2123e8091707467a3643812ae308d78091f508af4ecd790ea4d23ed1703114c848391f5b9267166850ccd2725658c5eb339))
(br 174
(br 152
(k 8 14 0x1172268bceca0c7c8b8d399a028fc44999174458e43d1f444899f717b78a744c31e2244e7633e2e9b27e8ba46362d7170c589d666e46c79937134447bc66a7651b618f1119e69c5d3633c81c5d1f4455e33e2645dae44c9b12633f1eb596e4deb31714387c46ca43c4461e34cb78ba6c3d88f22ea903ab13093315661429372c4e2af2268bb5c26cc90eaa22bce2910a94940c69c4c699179da06a4a6c8bb5c678610e8e2a8a445b950f25b8b724d1f548d3888b72fe0244c8badc67a2eaf388bf35c14a6d0233cd719eaf1f6875891715611d5f332370114f1f48a342dd17998b713b8dafdee2ec79afe3ea5)
(k 7 12 0x9fec4858c73266691266206cd3893347d2244c6798f434eca9c7ca198f2f2c263cce235123e42cdb216cf31e4e36ca1b4cc79dd244ee3e42c34a7c999382fe3eb0c9e0a40c99b5c85b3493a067126693a06325b47986ddecc2c0aa327236b0cee2341133389424bc7d0a1a859e1a5565296333898abc046ba0337202a19139bcce2e5b4ab29463b3636504b69ae692267d3346da963f39))
(br 130
(k 6 11 0x2ca91207591174ec53a2f59526de44cfb45d8e45ec235ca7c3c8bcfcb7aa733b2cc493b0235d4a4ceb29892729559c288bcc6cb410af1c4a1148c730a82604a522f59c290149d51be93145ecb39)
(k 8 18 0xa7cfc9bac33313366d24aca9f411034cdae9d899a96a21aeb4a045a8fa91acc647b95745c6299f0f0fbafa87332be8bcfede31491afc4db3c67c5e360cfb7c3c8ba33334fc89c6d8e11324a04a391340a227907244cb74093335d6261b09414fc26cc5408b738838dec8bb4c44d0226c7d34992c527e62db463b10b78ba324ce2218ce245c29409e44ccf233cea4cd0f349192dd0233cb75898481a32910b73e91330871528a544c5dccd022672358aa71a4ecafa865ceb29195f46676a9ccc998d7a99574ce8626cf39fc5c5d8f236cc248962b5246fbd29370fe6287b54ec7032a68b89b2469f1b23645e6e7dcff0243cb50d799c4c44e6719a8cc428498d1e6644e4644e3e2833b8d8c53dc5b9e43eaa42fccf2de6261276898b7989c4a11ae67ac62f39))))))
(br 64
(br 176
(k 8 17 0x13321e99cac1248230ca12a99b2714b191ae9f92b7b867cac2ecc36b8cd679ee5658f130d752c66663dc7b98652cec63ac641e76cd8d8c3186889429dded3331c838b7629635793cd4b68a7d971a414a5ba8c549ebb411422359a30c6ba77791af01528550896ba02a526649b36aa10465a76cda6c840b4a193a42ac93349c87c859a43c4f9059dc9c5b6ae43d964050f9dc854b3d19a2955d5341755261c69053a887b3c8bbdcbd9172974a33eeb33b29172a42162ea59e8799569b206851ee87917a6a549993b8799a24d0ea9628a6c445dc0c4d9ae24ca74b9135d881a6d166117649aa5633124e18f0f2c68e49d1b20f210d387d1d65628c54848b943279e8bb1ae87a9c7db1c8c94d87a2eb79991945c99d5c5fcec65a845ba32930a565a15ef1d)
(br 99
(k 7 11 0x53b6cc0a248d1861263faaca34891acd16e26ccd55889a3aab4489b0ca0bc5b4d89b43aad0ac51564f59a991762647baadae2dcab4d90e3dcb729cfaa11221fca7b29194b71a1f7310fb98a4f6d263890a17dcd602136b48c413f659884dbee82490a326e62791c90130d411177dcc67a30c4133512ad)
(br 85
(k 8 15 0x30c98a9c62a5d0720262afc88a0634c42926ae31467aa467a1492aec85a5cb614f0133d2245d0723b6919a8edf48399f8b18a5b99f373f8c32fcb751cfc62a0e4d5254c59e36d7f1b0cd4667a80cb43ed1320ec5ad86bcd433d9a6bd5466d3616142cb22f3b4b60222485ab48ba76a52867b2103bc2c3b9429bc4c88c1d9e2443fc5d0753897aec97a336f2af534dc5898b9f94d97a6f130d365c5c29963076b8acc44a09168ba0ed71af314756f33122548a725c4b8fe7e25c9128cde4c65e26b130a98bcc51e244cd3f8b1236cd262912262a6769b6790b14154c64ad2c5ae124cd16ca34857615257d221f54a245373114a4dcecd71231d5f866cc450c756ef7)
(br 155
(k 8 13 0x874f842a1d4ec51121fc98a144ba4ec95384488f80b5c85a029f1118b87f8f93d93a9d4ac31e647d016d867aa4c9116c54f8f331465a4ea9538d7518893dc6da9d4abf27a35cc38586baa59e0d798aa451a8445a954e146cd2860225d8ab713e35d6e3cd7e42ccf262394f490a2449e070161ab430eda33cd729a9ea5a5764ac34894d2ae50cf52d8e91d2dd4a13561a449adb4a526a5493dd8a231db4861c9c93c749391761cb493aaaaec97024ccc30ab3d22250c742fe073509161c946994761cb6b21865319e699dc53986bf1b652891605874f1ae51ab662b1)
(br 169
(k 8 12 0x4ce6233d1d53b144cd5253d33528c9266a5538a716dee22ca9136a167aec4b498a82db5489b49d1d538cd5187bc5c7d176a752afc09181b254e24f0112247e42a752b0ca08cd6591996901498974749b22ed7468971e52a3353214f1727b1f4454a2ed42b71ae6784db3d9a2ec5db347ba2d6e36ca722d7e49cd72f29ec64b761ab49396d11361a445f91361a9493d666a4cc7bcd49f89388d363a207359e91d1ae91267599295944467ced2723f1d96889d747dcb46bc442fd2235cadaba6651c0c8b9175f99e7b96c8f9ae7ba4e62b1)
(k 8 12 0x1413ec8bd6491a2290d3c42d03a793facb0c99a4ad724a2234d99a5e30c83ccd219ac4c22d9e444cd5d8b7698b121453c7d2d61c9c6ba4e8b858b5e262dcbf35e1e40dee20ab743df731176619ae43da64cd2d6d8bb30df71d24e8e821e9b98b3cdb54850b3c49d4ea55d8a709b9d89b98b3d62176cf1175049967b355a594a515a44d62cf125a7a7642d9e25e2e5052d93a9d86122a728c4d91f6daa4698934d8d34391761ac448986ad1171d6623ce6a30cf7a0a957f1b))))))
(br 99
(br 123
(k 7 11 0x8badc5ba2f4321e5dcec5b8992dc48aae324c62e0c71916f0f59ccca08d72631945d5647546475672326aa7855a6e7641e3a2acc998c6c5795a0fa930e2a30d250a6d7a4d4a32cd9226b3319e6f11250abc9aaa34f24a284df3f135b59fd5608f4dc5c98d744dad450c953e202b0aa3354953313)
(br 135
(k 7 10 0xb52644d9ac93932750a14592d4f5328b89b2b45095ab399b3c4c53e27c7d388b73c91d4cb145e9132b59e4f4fb32ca38f92162a2433d7a4843499f314f58a44caf8f831626af262b51366bace669311a244996991727df6245662649125a98a6e36a7)
(br 137
(k 8 11 0x26ea6c845e95a26cae9f543390ea5a89f56cc47da0e2ad4256cd4928fa0faaf2caad6d8a10a1559f49983b3c42a36468b3234e23c890aac71243514495146d32c509b445564c8771a65193526aa155c1c2655adb678af13134a6ca32658a12257cbd4713250b5c6294224546485355796b0749ccc3ed7a27cfb448db1e56a17a795686bcd49b50aec4d5864c93549d3e11a4d542af087508894c93eb511246ab5b62249928461ab5af1f)
(k 7 11 0x1431d1224dc9c93cec6292750b4c49d3613e9b9daec6b8bb315334dc8c9a85bcd64e264cd16b31186a0a8f2719a26a8961d3e3e0fe286669fc7c93c8e0a23ac524ea713ebb83bec2b58625d3149d224d48084cc050f471872318aab7d8cd19a33e4e2ee769b26a8ea460f1b23a9191d8d898af4852845babc5691b1f1122ae7a1fc9ba3a9c8e95ec57d94328669a9ca1c7c4d89b55ccdaf17))))
(br 141
(br 95
(k 8 12 0x26c93294ab30c65a8240d1736d876322e6d848cb59b4f15628cb12b586184b29d46dc04699ee4d63eb1488f729c8f9d454c045dac54a1a71715649bdc7bc3d37311e65591922e2c6027b95d8fcc52214ef3618a72ec48a6af72729ad1d4a10f67d9483c054714624d6222f3152956f74dcec8790f316ca127177b893314bb3deb641cdb3de8f1d202504a4d6c96a831f618549494894b1f51db633cd38389b33def27)
(br 83
(k 7 12 0xab33c879776319e5dd3c858a1a33632174f8f885d3c7dd8e2ec310f6788cb2cdb242bb34d4a2168cc7d176190b26b073dc96c3d373b1b68b8cf2b749878b12ee0e7bc744299a8e8f74054a2953631565648c358867a6d5245c65bdc465871f19287b3d233129236c85b0ef63ccbb14adb3f8d336c9aa948fa9e2251ec3ab8db2956a51d5d4c46199f351b68599e4b49b61d252327)
(br 75
(k 6 10 0x48b6c49626958ad8fbcc66a4f0b17a44d5624b13679133cd6626c8ec84a35dbdc989a64c59e40cb512da3a16b161c5c93c1c989670f)
(k 8 17 0xb11f6bb17a13c6f55851922ab439133f864a1c7f598bd16a17d1f4584db2cde49e4a875dbdc459463e8a928ccd4388cacd221328b913e391c939969597c37976177273f90f4f27707162569dd36146f31770b6181dd22b310542d668b18648a8cbe93f3dcee4450e47451cee0e2c62e1fc58a464e9b2b86299ab31325da8ca0a6248aa48baf2ad13626d22b132858a4461922a314643aa448946ad0c9599762f4775888eaf55230d1756a6c922549b09b5e88559aa44885b4dac4489262c536ad226438b183a8ce63dc37932cd20e4c626669f41de16c320e32ee22ceae32d42910854d5ee2160e9b55b3c2a577439114d66e30d4fa391f2464e315a621c916d92750616262ab19a2f626cf24e8991365acc9399abb7b8a31631d49cd336c43aee0e4c4d30c598ace1e8f))))
(br 85
(br 155
(k 7 15 0x53d746dc1c62abc2c6a2809199eafc45eca9e91dad907538bf45d622dd238091785917186a7c4d9f3f0b63ccfe5a92f33e263163a40e4692ce467a7a80cb441d8a45d9e44e032118a244d3538c583879b351d5b90b53c8895f13678cf19658c4c399252dd170b6bccc8984cd5e1bd9a246631923a4c56a99933136584cc648caf448a16cd6b848a571926b0b091a794d99c4d9e12257c657ef7)
(br 169
(k 7 12 0x1bcaf8cba7ccd1329ecf2029e90b34e422bcd39c8d3968d757c8f2566babccf99c5c45d1d9c8cd2be4253ccf99c1c9eaa245e5a41e4245ca6b5e672f1a630cd35393d4cd5e5b8af2de0e32cb7978a744dae41d7e24251c4d0b67cfc4ec5b953318b89153c29ecb99a56d727e59667318c94f203314ee4235d319192b1314f5231941e3a4848ea6b3f4ecaece48bcc626f7)
(br 176
(k 7 12 0x6bccca793397a63111ae979334be720cf8395f7bccc35caf99cbe6a33cf798c4c82a7a4f4f79595934a64ce6664cccf152b132663171314d5ee4d5319f92f504aca63650c33599c649da964ed13193179c94f232f716298c5e671d14a4a8a6e049aa5e45e7aa51ee62a7a551f48b94b1d449131d49ade485e3442cf54321)
(br 190
(k 7 11 0x4aca8cbc8991944d23a89194f492d06ae4951322f1da5bdc8990b44d1995a4653e6a1eeadc4c7bd3e4a44d078ecfca79699793d1ef2b8b91730e464f64a284f78ece4a0a2e4f4c922e916691761885cfd434e53589842cf63b21)
(br 204
(k 8 11 0x1031315790b67ccc405af4b19a5d90316567cce268ec1c9ea164e51d8391342daf571e6858466670b6b9214760e2333367d3ca5a6a4cd4b6b951669572c63a45d2ba787d18a659a467a44b198bdcb18bf819214f6aea58d73351d4c5ee216d747467c4e672f22626b0b6b869ccccd226d724289a474f4760e44c42e9f2b2d7237b8afd354b1ee44e673909a808c948d1eaa8a152cf62e49517286a6c4c9094e4cb34a5a7b1d1f68bcc65f6f)
(br 183
(br 50
(k 6 9 0x9f92f132dcbf2a236e7e49616d71ae90935536263163b07113ab8b15196a2d642132cb2fcc948bdc89933699136788d4756e10b39ccdae4458717)
(br 36
(k 7 12 0x1843fc046296b310c54a91a41d6a52c444694a56c84458cf3dd0a20f114ab2446913a88959f60221c7d0de52a147ba3662a91ae4d8c94452a2bd1146ac48ba0e53c5ac5e0215b17678cf35e160decb22ec97ba448b8af314cf272f7898bf45c89bde7644d1761899c4c61c5c48c2dae5e5214463a89)
(k 8 13 0x8ba0f3f4b5391417ba8c44deeb526aa89258193d4767e1d51d96a442553d349015098111a691ae552951d4490b3dd23210aac2dae35e5e3ccaaa5ad78b95953d1383ccc909254cdae5f8d325a9120285ad45e5ae79a0685ccc85c862e4b454d648bb5c4ce6a4ce731325b1d839254ac92a2e91196b522e9dc85ee44d392029e9197ba44b50c2b48d74898f9cccc6ba7698a3b2197ed41f55233c89bdd4644c98987175a91720e5a899b4cfc898cf8bce480cb4fe45ccf42c8ba170319e80cb45f8aa2d54a64bdd22226cf20285b5c888cf89c1c4691e5a8989f55229ccf48c5e662548d17651a848b8a180a46422d)))
(br 50
(k 6 9 0x9719a89a2ecf216b72fc809012ee261525dcce16d70bd6b93d6693f4ce268ec1c244b18e92342dae4851d9d95157535898b72fe62f7)
(br 36
(k 7 14 0xaf35e6635c799af394852d699574cd3d8190133e97171e68585dc2dae42d9f4f06babd3b22291d3e6634d394b442c86ae4cd052679724258914ada58d381c1c3ed76176d71f6af19e7f998bf81cbc65865c5e06176d72a2cf898d7226a7b4e0e44df619acf85cfc448c235d1d5884d224b15452245e0255464add5f48d1d0cf48abb1919713989392ee42f7)
(k 8 12 0x113444d0c84839ae67d44979179fc2c8c94127f4d1a74b8b8bb34c88b3e0f3312d4ce2e4ce5e42e7e2f53b83cf490a324ad0b6b88d669394d62625a918e8d7226cb2646ba8c5fab6761a662f710b69a0656e9635cf323c85b3e66246d340c96d2c50d398989ab3e7733838acd448ba573924698a573d1966797e44d21afcec488cf9996b4b7b898c0c98a76f722635d1dac9134eeab3323a6bd2e5e4048bc0c80aba5666645eb7132270722efb15fb588b92eb2574a7528cb9aa465bbdc9a99a45e770b9fed44060685880abe6642cfb2fe7e19b0b26713678d31019fc4c5dc2dae2b267b3485962d719f3b2721229cb3e67134760e4ccd72468cd4499a3a91ce52d19e80c865e45ca315230d4489a3ab14048988d6699225d9e4657e9112291a3a33e26246333112252c85ee2d)))))))))
(br 155
(br 71
(k 8 13 0xcb45c9199e42d4b8b8cf2c43160717acb0c2d6067da2e30ca9152b1488db3ec7dc5cf7579511a6a72c4f752cc430a4240e2213f033de620fe91ac8f313ecb3ee9ecd0c3538c3589ee296cb30e2e2de1e4649197b4f24b593dc5ec3c92ab33385b5c459ae7d84f94f5b296f320640c975389167858a45af0b14e81bed86216c33dc44616cf59880cd4c516e1f616a7142cf69c9cada668c8a1828cb7b862bcc58cce1e2dcdb28e0e14ef38b93343cb17dc747ba166b8d76d8bd2bd6636d172169f162d76190f698599cc56a5c659fcd314b99a8d9f13)
(br 50
(k 7 11 0x35c44b0c66922244c544afc898cf30d7a2f57ea30fa1e52a4cadc8789f8589f254997b88762acc6290142d864c6262fcb348ad48e88b132b3146bf6b9313e89f4059a1ee5aa7c9948aa43c9324cc9728d9e7b8790d761a44fead1b625ca36b8a30aa42d3fb787f69a5d861cc61a16971aea316eb54384cb3c33d0e4bb0c5aa2e21c7f61afd22b1)
(br 57
(br 176
(k 7 14 0x334c32167baf4b516ac511a4ab24888c5b68fa4d59a529338ea649c91345ca73dcc5989312f44a94e7ba16532629ae945ea1d3d309174d602a9067abc5ea9cb5308db4d60233d33889353153d90a24b2a7a1fc85cad3345d655562249e6a40d17988cf3dd338eac4859ae999eea1)
(br 190
(k 7 12 0x13d1866bd4492d74959598ca7a8ec3c8ea4b4b1ae8ea164954e474c36292b49483c756243d1367cfc6ba262863a92bdc47d0120e819fef640507b4913495465ace49e8cf324a8abbb117f9f488c33ecfe5353d8795d5347dd06f61a74d575255ac9c9a8bd67a0222def21)
(br 204
(k 7 10 0xfb1866da2488a6634cb793c2c45d865f8af69c0487a0e32d6e57b144759640d276191742dae2dd0b69a9c116bf6d91f36d864452d21e48c9c89ce5a634cc36bac498a2e3cd5396a7243cd3909073cca6c2d139388589bad1af6b1ae7922f551331399b3c42d9e33d7e2f490a32cf4bc6bc2d96f7)
(br 36
(k 8 13 0x2a34d10758cb48091335cb7aefa1a8d54a4967416a22232d3633d36288c7505ac9592cf515069b8d14d88a026c48fc4501d28d8d651124f019693509558d645f9ae4658691296a24755590de43a98d4b562295535654da8a825352d8891f25483bdc83b16436d131ac9315e467d662253c85d25595071a6c5795665a44c52ac5419c8c3534a7c4c83a96a3651624a9ee1f4fe2c4a512b9f2a8914ac8eafc3cc64466266bed48ea279f3590753d1d19ecd19a58b5c58c4ee6324b117e67a45861869156da4679ee2358a2148d22445b2467a46a230cb736e0214a89245622a4c949e835d)
(br 22
(k 8 14 0x1f47114e1c546528d332d4287127858a15399e285ee628c31d5629729a8ea4a0c3628eb1128492ac6d23dcb14065a18781222cd062a5a88bd1f4a5aea64679ae32ccf578bf32d523cd9a404cf698f741cbf2b5468d23e6b8bf8088d166ad679ee34c56b0cc90c3a8a954e29ccf0f6468febf0fead58a442c63a2236916d88d443b95b39b28cf1a6b19686194d2b1a6679dd072b6aa1871123a93e0469cb5392f280d469a95)
(br 218
(k 8 14 0x197294b4cd499b2461adc9e9314f6da26739b2965bc9654cc9fcd6d353342a0a725ad3950702475392669ccf6e22d7814e6ca50d6d2233531b41bc887ceed35b2d65aee244eca5b6f259535b4d2c61a063dd03989214c59a4ccbf4f5ae4d627551622c47b8c7022ccad2c4b527b2d2238d23292e05224c54116292e049ecb55224a80a4496ac4c9286d222eb12d3019cd648f9532da89d955524f35888b733e0e267191932d24755a1905504b59793344e735120e528af2951998852c65016690b40d8636c65c5c8cc2dae43d0b1b667c1e4e46467ce6275d)
(k 7 11 0x15553448d6422351aae549e92d2df21d08f74f464c1482d36a24e491acdb4a0939a68b9e348feb67a47cf78e8914e64b7116f50539a691f8e91f544f796890c04f7aa90b92e044469a5564a2234d4f4c0c971a5353d16b35a889928430952872546b9868ea465b7927a8c8f727acd162d744d2e2a36d25b7949458cf6e647c5fbdc50cf73e4650b618cf2c55b69)))))))
(br 176
(k 7 12 0x43c83a2f3d1e68bccc8c95d29e1e30c57cce268390f8bb3c529334be224ce3255e6b0b2068b8a72a59a26490c74fa43c87c9d0e45d0f57b14668bd29512505524cc0481a26254a76194a49d0f19e61cad0e28daeb11462bc876588b26566f7)
(br 190
(k 7 10 0x505394848190b40edad722e9c9514459a42cf743daf591179f9079ca427bc7488a6a485353ba568389fd76323355b13053b2c8bb0cabace062a2cbc98aebdc88c3d162ccc3a5d3c42d9e324c56d8cf3dd6625caf1135d6991d1ae53a44899ae35d22cf9fc4f95e67d5d212d58727)
(br 204
(k 7 12 0x45ca54448190322f4b4cd874f21e888cf4893330c87295631d21e579036196630db62c5a64cd0f67c4c6199e2d55d8c89116b0f3dd7e314cf3de9e30d5b3115e5b887116b367881abc48a9ccf618b3315a727112858cb2fe3e49d0f67848c0d4e5955d808b37bb3490962224a52a2a98c95122eb1958a52c485a9c5ea867a30d7e42c85accdb10ac3a78b3116c328d5ad7)
(br 22
(k 8 14 0xfb30c28dae27d2b2fd192b55e3dd4a2a55d66a341a6a15799a2bca55a8db2cd52494a751a1c618bf598b330d5e1f4b34f85886b5fb4c33606c3216b35392529d46910c38590f2b59e1c58a21691538af2943db0d622fdee9716a30ccf29861da4afaa3652aaa8e065628c7f16f4f1872b3ba0e59632404b156a5430e9a929194f4b119ac5b486bc65555353d2f335a886bd1c699ac80b0c50a5e5a1f4b51ae3e89c599bc66adca8a96ba99)
(br 218
(k 7 13 0x31485adc62a3e9f21e93a9c87b3c57a4e878a7679131a73342c9cc04f7d4a2443e16196a9679212bd8a35caf7b8699e71728e8fc0d0b53c64494c0ac6b250521aa959a8925b490f23b7f21f6b4e6cb2b16a5e96f0719a47ca327701819038ba0e45c4eda6a7196b58789f7bafc20685b5eda5a4aedc676297718e8cd17aa140461ac6b25055193cf46b97e28c57c9d3914e85618c328d9aad)
(k 8 14 0x51a249513e8b0892b51651b5c32cde254fe2547f4582e904552b31d44abc35eaa4465a1e461b68af30c61c9caa4850f2d4d25a4a9ac96d98861146a98ea1c28d2a569514c90154912cd121aa9338e9699a9514867aa50ad678a72c5862cd9a30d9230cb35fa442f4fa1f4cd449625a866a3462a149096a66a254628cb12355a206c9166569e45a95a66a254e224599a62cdae2fd0e66a3465a1435e8218662809f552565495545488b178cd30ca74f18667858abe5630e9e77162892ca54c6507162ad4a8891ae5bc2c45bdc3ca9c5f986b1528b116656b3c5396a49d5a45d4ac3186cd0c353b242c60627e1e2c55e3f9467bafd2249)))))))))
(br 71
(br 176
(k 8 13 0xcf19a7bcd48582be673516a67ce6272f11399c5c2235d9987929e619ac6442d4d1ef358992f4cc50d369f212668c87d9c899a090b3cc5fc0c5f9ae772264cabc67a866a45d355060a43d812a36d26b5915ecda686d14244954cd1435910a50a967b270fa2bca245cc21ee5115261267652ca751ee8bb148bcf4f221592187171ae67c4c6b97f0f58cc483a2e2274b7b8fb44e423dc8bcf61e4645d962fb938b9cf4a69ef31152af9a635e6b133ee671d)
(br 169
(k 8 14 0x1333dcc52227b8db909ccb698a52922711267b911629b45058a7d20640d17a7b0c81a6a4d65e245119690f90ab221f01245114869ecd0918592d879338b88bc8d2f2828bc86da44488a4b7963c97a2e872670bac92f48c91a233308b96c3e9ed723248cbf18657c7d2f818b77d848a67197b8bf18a58bcc1ce66d715e2c5e6f78bcc48f9337b9f64fe0e4c45b98af330cfb8b8bf2ccdb3ecd387c7422c9b5b9863dd6646576232b730cb329ebb99a462bc578bf459764db0e064050320262c3da64d511162a6d2443c96172705aa9f214651d29b259f92733c58b5c59996f79a8d733c7bc6467962ad0db67a6e6233c7bcd45ac9c6bd4672314bb33e5f13)
(br 142
(k 6 10 0x13d4bd3f27e8bdac9f90f6dd6c87d2c3156d4d6722ecd39fc4c929a6315b7231aea39e68b8d387ccc30d6245d4e2dd76fb)
(k 8 14 0x12528e3ee6632e2e2067da171f33c7da171761d3c8ba0645df630c67c5e963ee4650511ac88fbcc90c8d3322efba7b348c90343e96486162330f23292d644961687d3e66d70c32d48bd36425564a5cd192bf21496664965e35d072aaa6db4d323f519c8b147c5893350b3c67996f7147b9a32d79ac4c2d51630d7643d364654fb58d31ec3ced645eb68b1864faec79a6e065454d4bca6a0b3923e5eee735898f756c5b976d391889b0c61b4c8bb5c83b3e662835d28290d346b99e8f891a4cd4a68b526e832585866aec4fb4c9685d579055b91753b0df7271418f8bf9194d6d927a3a5e48dee16b231a73387887ccc4f9af038b8f734ccf176589dc62994b2c646d94aad1ee87a6e2629cb714e5bc9c69cbc669a70f0b761c5df731))))
(k 8 13 0x45cbb11765bdc405a683893245ee36d073de4ebf0cb8f9033cd7e36e0e32dee8717e32d321426d48497ccd7a2fc8bb4d622c51761b5c8990343e7a45cc3808bf628d78590332c62606c38f84655ecb14abf2cdee971317993317b1f4bc52cfd96598f342d763cd0b2164c4bab123a93a65a645d0b21659a64b16b88cc0c8fc9c7dc5d86a714e19b197b92736cd3838d729f278594b35c5894ef330cd342e2e13d85b5c8ea4ef318adb27a8eb4e1eb708fc9e3235dee47c90c9e164ed271227d0b134e5a8ea644ee5a8b1af3387899b5cc38b94917f1f2148ecec99c2cdb24ed3838bd45c938fb4f23e8ea6493c9626cf)))))))))))
(br 130
(br 160
(br 148
(br 168
(k 5 9 0x11f1274e70a2f6ba2ae046c97a32b274c9f475a4ea52165ccc7ea45fd6e3f45)
(br 174
(k 6 10 0x2ee8d93fc0bac8ca37631d67993385a3e35e373b13a46cc989264f0260c7f5280aab451e65293b8d83fcf4cacde165ec6cdacb9d5c5bdfe3f27)
(k 8 15 0x58c9d316545eaaeb915e1fd7aca91b47d335cde493a375513f52d736517a55eaa47eca49da924e2f51baaacb9314ab723e7518ec42a96246eaa2f6f2b29243ae165967ec12ca5d8fb93a7e2e696d90c2b5e9e524cfab8d3a394f216a4bae9647d0d2b642d1f1f73bb596f5ad67bfe1485a3e6dd967e55c53ece55d1b42c61973abac78d2c6b9eb6f73d2a65cebe466ce5ae7a2176ba7e164f81276868db8d9272e6aab2ce4b595f56f6a57d7756c8faaf67c88f32be24de677c7e6247d2b2df8f23f3f24ecbdec85d9cb5acfb52d6afe3752302a78b760c7ee21aeadc2c85a37192164bd575bb1f1fb28996045eb055b1e685a374f1f6859de2f7575ff02254b160c7ef225677c2eab45)))
(br 142
(br 88
(k 8 14 0x58c57a8f274fc679834b0cf4cd3f52d7a3ed3f57e3cb19535364e9fa96d9131a694354d1b4cef22f6a7c9ec35717a8f99ea391f32f3754e6653cab4dd539f933a593333e377517ba987358c67dee3647d5b15b9badc85986a551e7e3ad1b436978111e23eb954e7e5ec73998cf35e37691b23ae8e998b71a7474ceea4de9b3915235d024c88fa4c9bdac75d1d7a25c9323e8128499368932bc85cecbcc7d2a33cc32166907385a545fa054b45)
(br 108
(k 7 10 0x13f34c69a7eab14e9b9178d937959434664eeb127528ab4b93e2e545293375b83491b20942a52dc9bd659f0b13e638eb4e469d156e2ec40b4d4a14b1b67c1c559724fe6e5e68a28b2747ca2c1ed62e7424ed2649cb6cdeb2f3)
(br 158
(k 7 12 0x6b46a71e5491f29fa1d8db4a9e14a5e248fac64dc29d036117aabae4c79397b1f6a9c7ccb2b7730ba65d5e6633ccb19f730c3bcd5e3649d1ba5e345494ab19595bcb1b1e4e31caba588f5bca3b3e3781117529325c854bae960bd77dbe662f49914eb930483aa63769)
(k 8 12 0x6a46917665a043896942c528c44940af499a7ec109242ae49ba4e47d07c893386893d8449e0752a116e578ab13653a0457a657a20449a15723025d1968d102bd54885adc5ba9c42d7abb26e5ba8ecf2da2ed37335085da3e8119e175764dd7aa914e99976c11335e855db50ab90cf418cfb19e646d264de66a1d09842ee7206271284c1c08479c48123eb92848fb06ea32d1f2e70914249d8381b6937434849a465a645da043cd698f931abae48da66c118e678cf35cc260a871a23e812668fae475a721aeb72acc2a12668fb07427519e859332e4723a849176b49725e934b49d5024cca918e5dce44dd1bc08cf9c93431e7275508c71333aaec8f91f18f33c6a7229e8ab90db5d99ea90fe67a8e5ce664dd33a29759caf4c379))))
(br 141
(br 157
(k 7 11 0x26e34eae2765e9f8b4a970b1861bd5651dbe9e36cb18fb5c3adae32ebe36d071d6274ded7a78d79fa5e17a34d72db3ce3ea7107bc917b2883d7458d160249cd342469da441dd650ed25eeae51d767a4be6649d3741cf38fafc6da0ec7)
(br 80
(k 6 10 0x23ea28cb36e4ecf14567c1c5c8cf939272eccf8492775a9c469369aa4ec720647d570bb818a559cde162ec53af45da9485ac4cf93867c9d3647cc123f2b4dc67ce686574b14e66ad7)
(br 58
(k 7 13 0xbb1d6ab09d6ba641c485a6586104bf17e8155ae4126eb55b0440c8fdd569b68c328e9ec9f022734711f39cd4815cac43f8c31b25a45b2ca870b3ac61c5dae24cbb8386bae435d72812c54e29eb1a123664f0b41d9e3ac8bc9d7ea5)
(br 69
(k 7 10 0xc331c6dafc6bd5c758cf23daf1717ea29356bc1c9eaee36d0b848db30ca5a2c7c639ae6186cc655f14e67c2c67aa66e35ccf9590733e734f0bf4e9e6618db6785f94edb3ccc333e7a808c323e2b69ebd19e61d5e1727)
(k 8 12 0xa72a42654eb912f758935caac5fbcc6b952cf1d649f02a289347d72b122e33c7f19f57938bf849072fe9e1731fa2a941e73749d7e36e0e41cc314a58c9d9e2e4405f6c36385b27485d1458bac858ad29586679fcc76b8c7126b915ac31117589d6baacf31aecf1476b92658e9235e3e88ac4b499e2ecc36c96353d273f90342e8a99a94be51d371b72745c9b8876db3c4d957070d9428ad4691e4fd363052a42ccf2acdb4eb5c67976c724e4c8b927678c36394f3ad278387f47ceb6b867a4c8bc0c8bb2c6ba0e9389d848c324e9f1f23f112f93749c42616cf1965e8db8fb5c2fe3f071724eb1c93a9)))))
(br 147
(br 162
(k 8 12 0x30ec22f4a156cdc3dcac4c93faa9732b66e1854ba78d953e56b71427d89f294619974f9ba9c284ad9b8d92f656cf216679063656f545e62dc9953d572d6af698cf2f6a616267abc59f22d92f667071ae2ed9e265862eccf11ec3c78b92844d17ea7de45f97254a74a9d45b6196f31f69993383abc8589969ae4d716256b0d6e55d735fe8e41c5cd3c8599634e0e77e5c83a0234cbb58ec495a9efb362c0aa2ad52c7c3054e5d8a9678bd2a71a132a7a882faa4a56c9470d975adc69a953b19)
(br 169
(k 7 15 0x36c8fc0d87162952a24dcbd85917a3bac33e3e42cef369d77b302b796b51f1a466a240cd71af0b41f2e47d0b23e8f4dc58a048fae44d63e85a6e598ac85a0e9b97397d894d33c8a42d07b1b645d861ab49b41d4e30cdb578cb30d7e3651f67ccc5f99e27d4346576464c3585314797b5754d9b88caec81afd3a41d435cd5c6199ec7)
(br 176
(k 8 14 0x2845cc2cbd903b6cf431e9a31cd9b6aabc91479890b286da2070b51d7214298db4a5e489d142bb33c6597b0b207478488ba0ea72c4cf13d8199632cebb997babc2cb694b01d897b4fd5714a619022176d588815ce4c858c74c96219572b71322deda42e9a750cf85a0ea16ce34a18bd40c83d5cc18586142d093068e5b603751b250e8f392328b96b8389d678ef177c793b1741e7a4fc5dc1cfb2133d20e8f1769d16e52ada3072b378594327a65ade8e0815edb6035d)
(k 8 15 0xc32945794afb0d957bcc9ebac838d97999e32d87330cf83a9e30e3f0b22e3ec55cfa556b298b4c365a6d75b8cb598d729475b6d7615ef367899b6c95a32eb25f075fa747789ec2dd63ad0b1d66ba944eac479a7c6baf5b23031f2069f4e4a1d3eae2dcbf998bd1763ee3ea391f859fc53c9f8fa8e85d5c608ba5555d3991fbda733316e61985534ba45d1fbd90b3aceea3b66deb927647c7dc1d6e1f71f61907678fb0bb7daf4db20e99b3f161a630b1f61bec6793a59cac7599e61ccc8fceedec72ae33eea5eeda3649dae879b0cef8886cbecef84863d7cb3a6b57206b3d348193d7993b77d763e1e6eb15d5b99e4faecdb839570c3166cb3f8bd32f0e285822ed2ab709f8182b10aad6185b9fcd959b5c4cd7a2cdae215863acb9608a527596a71b230cc23cd33239733d95d4ab3e1737))))
(br 143
(br 162
(k 8 14 0x1de85af4cf1a66d8bb77adc28df64ec3eaec65a3de6778d313a53bcc5fc0db62fc69adc43b6d26176f31b703a387da56872067dde5379aabc9d9a665d4b12669aa6bb858b1285de26ab132e5daf606d70fa4d4a9bc90b4e88127c69a4c9979840b4cad0bb8d127790d34ca743eb656e13485d94cbde479b657a35c4eb4d62b909f5c85d4a895568fb36c932f3354c8ef32a2b5deb72173558b0c6597e545861c712a6931ab8cb978d31ae77296abc6434e7f4f29b2b19ead8585ba8ed3256cf27edb838618eed940461a77790975b9769d7d8812d37954469ac5dea5)
(k 8 13 0x15127b6d172868d3a5d3c2a5726354da9a6e29b53a5cc42b6625ad4b9e8bb2fd3a34d5d1df4b26297d5c1055d3f8dbab9b36f5c92b1a6fb6395d1b635ea22f4a5aecf477ceea62ecc728642d035d87fb798f5d186a1d5e6f0922e4e8ef638ef3ecc75c8bb9b8efa984e962af21ac3294b48c1aeaeab99d8ad18e40e6e40d3aaf1b681b0c779f6a516dc68f3ba965b4ae663331864e8cf9b8b75c8bb638bb36ea629658db4b3a97752aeb7d96622b65dc0cd34adae0fedb2a65ca8c6b8c5add72d30b18698e62d72a9b0e9e35c83d4c5bae477b1e773f))
(br 140
(k 8 15 0x6b9f42091a429a4679c45161226db242cd79ea049b8852090745c411076c9d5794f4d2214a8a4c85b3ce219e752073d196515335bb6502a5137a8a7a4249bd454a991266c9456b8a74d8d90ab0b4684dccc40833592665dcc50a3bc7516eaf22e9b4ab04c0893a285d95e610c33d348eb42453a12391ae4d90b33e12613033d40830c2c63a9d32ad176468a733ea22fccb33c3eaecc214a8153c83d1455cedb22ad0326737303539eaa41764b213471e73117e6398475a0f111ae83a0556364f3302aca8b0720e6bc5c6ba6f0b5b94542d9e41d0319e349649920711216711075b8cf5d9035fa054a9d)
(br 136
(k 6 10 0x4353726f350bb77937818eb2c481986bb186cf9f8b730e662f4c7424c353e972b102103175694a1e7334e8f340d4b1d73358cc43654b45dd62df332c74b8395d4fd4b7795151e072f)
(k 8 16 0x137aeac6bb1aeaeb4c58daf0319e61ccc4bd6e1767f12669cbd4f6b861aec5ed9461ac5de14abb4ccd367d14699de3bcf330d6e4253730d9f3f1ae678cf34e0e759e64067241ca19f8d39992fa58a3b5e070d13d4e99e3649d13b5d19f63958eb2bb6131c85dbe5e2dcaf31d639b90b1d6afa14a694d20f6521757c689890a8f65c9ea56a5b492b4dc98d56eb6f196ac8eb4c6d25bd53276124c465cdd53baaa49aada2beee4dc7796ec3b18ebac90141e775d999431356cd8c30cfe50e5e4f66b5d1439e8a5978c39ad5c57a6e5fcce062cb2b50c84a9c61ac49d1ae9d8db55d4b01095ae5815b9756154a4ceb29ab649a9d7471b6cf9c9972b2a521a8f1d635f2e4f4cfc08eb52cac63961cb9614796152cbcb7a7263cd696294fb20f3320335266a999f311d68196d4d4b761cde7f17))))))))
(br 132
(br 80
(br 94
(k 7 12 0x2ed3311f30af2ac91d2272f2b2448cfb2caec3452569991fbc8692343c8c3a1586cb4934246d9e6854e112b2e86673923e558ef9b8ab4be924cc63b131fa29a19cd448ea6e35e5629e2e40d0b938759542aa3b79564538fe46f126d17619f6140932790a249984679ae55a274243ccf23a9bc5c87cac6b90f67c9f0242c36c7ea33d)
(k 8 13 0x9d2cc85ae44e94ec72864f49327e3e1fe4ebb12a3fa3e15c8d4e92b499b24dd452bcc491a4f4ea40a7451e56a36b989444889f447944398fa990739b91e11e211d685d65114e9d4274759ea05962b27d18e5123a9ea04859de1ce6e755dadc6c895bbc349b32f5d9491157dadc7da6c7da27510a39591597bbd8e217372172f65aac6c95e49c4092eb72bcab65a94938cb8b92724e9cb6e262cc59c6c548d2468b73aa74a2a061e13d8d8694e956b307f4e9464badca59679fa3e2065e5de6ebb85897a731326e28d8e28d6f2b272a4ccddecf))
(br 168
(k 8 14 0xa512633d4a5109b4456e31c85b3d1a17e8f19e47d153719eb8a229d529c44982bcdc3ea3d3e10a7321687a3d4e1df3715eab888c222ca313d9b92fa29cca297a5f8db57a3c77a6e33d57113aab8937889c54a33cbb4e86199e3bd571156a24818bf678cf3a8211df11564ab222cf18e5599e8d569272162168f4de3ec31498595ecf23ebf52a449b82ec7e7a47e8a32d5648d6e24edb11965a22126d730add3a12249889c7e22c31a688add5a2dc9ea22cb23e7790b9bb0d4a3bcc723e87cf487d24b7a334523e99c448f8c7a29857a990fe5e91f878615f53a6849919eb7cc49155828af485b3ccba98ef1debd11f85b3c67b421c6e22dd32acb2e6e13167c4c5dc8c19e71246e24c8bf2f7131f1135b6e253f124ccbe8aa9)
(br 152
(br 78
(k 7 12 0x93b1c6bae4b789f40afcbb2560bb77d9c7797c7589a2e2ccaf87b3c4d87d21c823ec479e4c21d6712a51a1964111e49984b9126659c4ea28c87b2c8faec1cededb1b6fb40adc5f91a5963233c82888cb104a1b6c8bccc4999683408bb33d5218eef48aac33c6dafce24ccbb2066dafd0233d22a5)
(k 8 14 0x137651467b54c47d4e136913a90ac313622a7561a7c499022fcfab714e24d022dceaab10211b6d12e4d8f246e34c22ac3e9e4b91766784d2d8bbb18a743a06ca1365190e812a65ca167abd1d6b592667891558eb3ed6e2dcab161ba89329eda47ccfa69874224449a04690825e93e204bb5b99e4d28e67a86a991554ec21a68a126ab33eaa47ccfa69871a6243916e7da045d9a67aad11a9baea2de9a6855517e3bd9f4dc69533ec3f99eab8a8ab0cf558cf24c5fc551f6f05d5b8c2254734519f53b28a9eb45dd348fd945ee841ce267aa919e4692b3889334893488c318667d34ea4cc6063e932ec43d0248a9e7aa5))
(br 72
(k 7 13 0x67a3b5919eacd543484cb649dc4ad21b32bacd142a8bf294ad4696545553d2953490bf33c5c94961c7e7e23eb6d154d13b499794353477d546797f4915a54d16662ccc31724eaaca4a966f7105d24d8649c11b53cf4ba127539a58acf4eac310a29cba3bceaab5c8a2c2c4ccf442aac40b3d5a31c49b3d3a3648c95ecf1458589dc2d279eb0c3ae7abf52d8456b1233ca511a9da493747e9b11)
(br 136
(k 6 8 0xa3a863be6ead1de9ba74678cf4e97952867ab465a74a53c8ef2949d4cd249b8a99349bac289528c68d24d1766798450d8689568cf16f1f1b6a4ccd3b4d)
(br 64
(br 176
(k 7 15 0x19e93a6e8ed644ed554d11749c93a6c85adc42e3aab28d7a49c6b90b5e9b65bdec9b8aa5d1b242d7a7323a97d949f5c9272ac8aadccf5690b22a93adc4bd275b8e4b29562fdb62259e014e83d26e9397334c87cee5fa52ae5e8cf659b2391065f8832fc9a42d72449554b3d276a390b4dd3b8e85b99f0b2177728f1d17a67d96562dcbb21646db29ef044797242d4a555b65f45)
(k 8 14 0x9da8e9b8bd8ed64a9a76276ab33c67a97264756515353d39534ef6217b4728f3b1d7532baa9d949ba4f59bf8b90a35ec7493a7c5593b51ddc4e91f5cd9435ccf5e8cf65d4eae23aab116cf19ebd1724ea6eb71de33e168eaa6a5b5cf44e8552e45faa67b550cf2de3e2176340cd3938a54de3b4d175998cb9b8a52f63aae89f2aca91b2a5a68b7aa8a1a273323e3663b370cf4cd3f8f93f3be9e42d5f2169d9bea45e899a3ebd2b5126cdb49bd568b71))
(k 7 13 0x1e444af45ba7a4d8ab3e93d4293d5e92a2e449972394e83cd245e8e55ba12fa6d96e174fa29d0a1373d5157a2e4754e8469e55b8927ab59152b52629db62bcc714eb955849c2c23e1ed928649a756e29c5cc2d4927b1d2568ed157a9922a4485d127454e57227caaa34754e8c8d14a2b3caa8cfa2ccd4a71)))))))
(br 76
(br 168
(br 72
(k 6 10 0x295230e6478d9578fb97885a3303163136b8651d49bab4a577853a3c52cdc36d1e29ce632d1432c363ec314e3ed5a30db6226ad36556c715649d4e4e9278592349e2a30e3ec9)
(br 62
(k 7 12 0x12f1b2c315e44b2cb091ebd1864dca516e55a75963657a4128a4453a5288f5e945594421455b956cb30cbd22ac720c0435d3a435456c89728ca56184f98e9d18694b64c9578a7b2d520c439b657a7107318919428398c43bd86855288f8f4c709357a159254d0d0c35b98f290c739a07456c9442dcbd39a1a55855d1475c5489cd58ea1)
(br 82
(k 6 10 0x1de7308b2b88b32ce63d0a79b8c394a1a851a66589345873428a727622274c380964538fe32c57916c347a1a32c4bb0c69cbe22809745b94235e02750e63f8499cc7f188cb5483cd5ecb2dd3a71)
(k 8 14 0xc30c32bcdcab43480a3e6c8eac726e9e8a3b2e2a405151873d91856b0e3e16663a74bd8c877a937d22a9fd94a38ce2f5d75d24e7597f9fe16538124e4cd278093f21a6393b2717b2918f33888d931c6cca50d28886c9d4730b294546cccc949ae63a1a5122aa121a2764e999959ac04835917a6c8932f4d9b78312f4d99386bb0e062dcbd54849b0cc70af538af2e8cac919663a74a930897adcc38091f20635e3ec30596baf5623ac9b1968916e615089b98e6bc8c12ebd6b8b12dd871f0a989cbc2dcd7398ca868b74e8c363c9c5688b274c235ce258ca4321fc588872bd6ed316e388ba2bccacb13a55b1c3992e2c4ca63af48345))))
(br 88
(k 8 13 0x14f4fcef28a77cbc8894f270e70f0fe4b8ef94843d248fa1f294e8972442d92287328779dcea1c44889730d24379272928a9e89394ab447535b48579865265122756bae42761853a1dcca3aae432c7419573456981de530f1a73f49c3f93a4114693c74938af8789385d15aeb7156399221de614589728ca2abc4b95e3d12e611239da44ca0e66104a32a445ba471d4691115f450fe39c752a1cd23252a49a42de7a2dd23a4c7424dae3cd6f45368a4bbc778ccad2910acd4a491f231b23badceac30ca9e8af9489ad8430ca48216657ca430d24d235c61d24759df298e857b5c87e04365af490976bca48da5e8386593d868abd)
(br 80
(k 7 13 0x13507d28e8a1863a1866b0b28ad910a22ccb859b33d23b1516e17b3dc0c0485a2a4f545cc9010da3acf7022bc6badcc76cd64579563ac3995ed75b8a2e059236ceb16f1d638612157212e610c2795ed2449869308f311)
(br 128
(k 7 12 0x38a948baac185355687d2933555b1c43d9663acc2aca79aa9aa4855c5e7a49d1fa292f15f2723634e8b1f568a31fc8fa9c6ba2e9724eaf52b0c2ae7a94ada0ead913a3a866b235c75b0d4a274a94a4fa43d2f12f87ca46990b6c84bf3230c2d9657c9c6194a594c3c08af35e9294c7e8ab71591a5334fe6a1947d0feae9270ce045796e6194893e042bf026903254a9493d667abd)
(br 136
(k 7 13 0x4eccc2772a1d73fc08d93e97d455853027d1b2a5b08a7156692f22f53fc08d9ca9f42bcf63bea644d8643e5ea5ae89d12732d3b8109d0ce64539e65761ed9acca434ada236b224f591a13ca96535515a5b4ad349693e8ad15659b6475488176d2b0b645b9d4ccca54b3515a2963e3a8912952645529538b73245babca54ed2443c5b987271d661c8db236464a74a7998ad2463f4d)
(br 72
(k 8 13 0x8f9533d0c38fd1461c74698bea9d86ae8c331e8b1913743c42d4e2cd3a6cc9e7a18ed9a28c38e93d172aac9d1d8ad6487a3e276c38d84db2477b0e2a47c9da28c98ed243649da2a3a9a8195b3450ea6cc7535ac899d9464a763230c308656cd153523f1da4e442e4c24e8c32e4ea31cb9a392724e8dcd41747d61d15b249d1b4746b881c9cef618acc9d670b17263a7446d86d99e8aa97245cadc98ef3a90345b0e2b61)
(k 8 14 0x27652cf42e63e47cd995d146598e4f68a4f69b1d1922dd3a2f4a59e89eadebb1913a26f1d6c8b707b93a3aa72745bb667a4f62b5922a52e6e53e7e29c9d1ae499965e8c4d2b66b23651d21638ae45ba967a2e4bd16e5ec645c9265e9c68a2e4a516f1913a71aeca43ccc316e568745596fa517a8d948d749e7a8c89ea9eda4fc9fa4f8523687e3477afac2e9424e1f5d11b5d617350fe87885a9e4f3d29e5398e24d0361c557252ca712634cc73a8c342ae43ad4ebd8e8b92dc61a2c64a7435e17470af539274ecf46397a49d6ed9a28cb09d55b1cad15a4d9816b84126e8a1969d1d6d93e8571972f52a3ab71261fc7a1fc652165d1a6753090b4546dca50ab9061858a749e7a515b21b32746d3f94af50361)))))))
(br 62
(br 84
(k 8 15 0x14fa2d443896530cc44555119e5e96f392291a1d7351765bd16022fccb202bd11e679146c99e3ad45a8a025d38889b3c8d4891f2ec99a8b0126e65aa71516e6793352a7663712a219e45235424d43ed4b458088d48852a922f66b010cf9ca84911569b93a4e61b51d094513a80d2417a612468b51c48845e8bdd08ab2f67244c4ea1ba1624a2986a237adcce467cd45796f458089d53c2dd3a4549d2093780dc44689bccc8280e86623914e27cbd228cf468cf2352229c3da74678a7a89654e8c49198d6423b1f23f912448de045b94a30869add3a48c6436d7647d6f01a29716446ca162472327303190b76c8bb50b031dac959454910cfbcc0433eb2a19a8678b733eca6126e5dc545e9770117e5d8ab65a766281)
(br 92
(k 8 15 0x8b21707116771154989347abc8596e972162fe52ab10b64a7442d33a2a6a42d35093a794c8fafe5216f3328645d6ed927672710bb3668a185159a94314f0b4cc91b6463c34b89715e68b1d0516cc54a7cd692474d912bc0d1535ac94729cb8ab2d916f151de5b89363cce72a1171188716046cd645d839186ca6cd868a22b69126619a8bd2ec79b646c883188c228cab81031c08c242db36194a042ad61a283ad866a3646cc7449cd6b227c8f0c2c910bb297430dde30e6a868c38e9d692912662dcab27c618d27f0515fa9c28902bb8a8979458f91f2ae669322e8fa9c77a86bbb28b71229313e1fd471f12251a9c3f8c2bb3a96159429e2a6114e7916f8121e3f94e5dd16522668fdd4439921d56f652d238d153b31)
(br 80
(k 8 14 0x933322b8117663b6467a4435eea2ac9dae8c7868bb31c4adaeb78a8cf6446ce0424c563b49065c345dcdc93a7489aae2225e9badc63b3c679131af4f97aae2b510735e93a4cdb225789367021a4144c3891572236c679b6bb2ac40ae2b78092f4dc42ccf1cb129d127678495da2450e4f7910249d6ed9b092313660501ae9f72b28e6c83980c9cc8cceb227e99c7c5b9772313abe90b3eeb24ff132719799903a7cbea3451269994a4f8d7538d727c6794599b248b8e6a5578cf22f43267512568ebbd5649c2b98ecf29c41d8f3334283917dcab3015e8fb3cc7dc8c999e7271567dc5d6f392362052e1fc89a4f016394632cc7538c746d3311ba291b2064e9da9431c81ae94ed71e68593e9b5d85d92f27cbd32d8f1318f3b18e25f5d5db5d5651452c9d6e514649cc67a2aab1566db1d5f35)
(br 78
(k 8 13 0x14e3a9131d6a23bcbeab24cea3278891329602604b48cf1c95d58633450c67793729408ef29c67cce62bb1b679a66539461b74f29d174f8893028115194a727126e1c68b3152afc888a8c4c3bea2eb308d70ef8994a2fd37313492b0923928b1921677ca467915779136987b4dcc502294c92fc88b2d12102bf48aac65a022fccf388491049494553ea24a622611199987b8fa45922a280a248a19e5fca477d2433ee271137011173eeea33c38924679266160539b291f4ce8b3134abcb2933262416493334b011d64d94b313c9291d65268b512a2a4c44859d4c219699d45011f731444b8a22596529ca62753888598121f61758a324dae3ed591e76193ca4b0ad224f611c8f32770b5863242d712530138d1427eea2ed3311587a6eca4bd1fa2cc502b7)
(br 82
(k 8 14 0x22c679cc3f9b223c734e4beca50a0e49487285364922bcac9cc4295f2943462890732692942b2410b292885104194b64b2049aea6b29348234829aca4f26d4619764956447a3e1cca79b8cf5855633c34ccf99db493d761b511334d489d76a32944c44a4867d1457a0f3934843e23511ae7dce5290e635d87454487308914cae33ce6c31454a4ae32ce6b73cc04216a2514820c4493481ce8b293ccc418a224e4ea33c7f302850a31febb11181a2cc65224c858ff8144467924a28c32fe523112667a16a22dcd7126af809c4538cf2fed22b35d4a4ae9974be8ab76c867b2c67af451576d92529ac45312489f12a5b16ea30635d9a6730ea539456ca5c6281)
(br 100
(k 7 11 0x15d061b0d94474c23886140de43ae22988933882ae050329085288a7a4f815b4499134dd14c22bc852169f38d444d810a774f94471206523aa5494945558a3d154e5a51d408ab5a52988821d4e4f944269332ac4214f11b683fabc4daf68a61a8a2410b0b558c71264dd131f33d5e5446f18e7523e8895e5d23e57a3d4e91)
(k 8 12 0x8f25c88a8c07345b091388984b2a3627eba6c4619a8ab26e721852915f01989a48e9294754e2c3298883991f6528b29989e45395623c18a7c62457ca68a61a891f4cce4d7455da55911f478bb2bc81a9e6e4bd5751061566bb298884f9573534a30965ccca455a0f3980a2475a8a3ae5245ce641d1e31cbf18e80add3624c544e6d90a64dc04859d67dca53e1cc7f18e3922687a1631d261bcff292a239a22d911e39c0546710eb93887a2c970c2249f6bb4d91d3ac8ede48ecdc1b97645c2c8753830aec85a3a24caa474c2971ae8b5590b092eb2166c84994c754681)))))))
(br 139
(br 152
(br 169
(k 6 12 0xb11de34cefb78ebb18ebabc54b58b9ac992156eb3035731e7a8085897b65a399f391366b93b699d73f28f2717e6588f2bdd634ddf33)
(br 176
(k 7 12 0x8124493186538db49b044990a40ceab916ea19569d1d653d438188f2755e50ceb49ac4698ad6d9435585ec0c52b4c9ca4f43538d31f681a7c9fd94759a74f1d73958d1c21556568c34ed030b622e945ca1d4d3254e2b5cd1564795a9120675295622fc4fd02b72acc9122d8a945f96eb14ecf46998655626ad9274553f4e686cf)
(k 8 13 0xa399f73126918eb99a073d15e6b99ead19667c647d9d74f14e1dc936b85f21c99a9493abd963ad9234d9e9d1f675853c56062bcd33ae7232e6630cd33ae7e3acd31d73940c699d73f15e61ccedeab16e5783a9f69119e95648cf29d7a16e611f68f9fc2acbe5ba1ecf186a6a9d5a36c49db6af266a72668aaac4cdd6b74eb1c40c77ccd261d4972bc32a4562186c91a6875354e0935896e52b4d3a24ca7274428db4ee2d8e206b12074718f53963332d257c551f14d58a7732206214ad498eb1514d99a7f1f14a4b9331d522b11033ae7a21d8f569033b903a7a9c2dca5698b7295ae24d8e9db7ae45d4c7186325d7638a903878b9b2c77a07431de758cb54d345e8af5fd56662bc29d5e819df3313353bacc79c8bd2bc6db0ceb37e5baae7f37)))
(br 156
(k 8 13 0x4744996e558bd2ad3ed932257f02556b3152caa6b025c933576b2a70afc0861ccd4a30d722f2d910b3d187331871560dc44f63a1449d5c83ae3b47302accf42de3b1560d844e95615669c0846b04ad0d29d17a618a4619534ed76b215e6915f59144548e25f4d3b10e249d3534de54b011566797a1549edc48095f5e9a70233d370d780a7a99ddc77d4cbd9df65ac94333cb9a86a716ed91b677cce3a1b66c893639d4851336da757216ecf4043fcf467ccc3996ed952a84d8a024ce6a1b4b7142752ae8d2569e957aa9544e9de6994d938c3af9a7022f5711ae6153da6aca51ec2611698aa7a55ecbb11a64de662de7a34ca9a3de63a13e9713e45af4a10d940d167516e5f9ae4cf4a49cbf35ce29d5c8cf3ac4ab6469ccc939aeb0cf4c299e808d3998eb9eec467a6650d61a38d79ed754ab1)
(br 154
(br 172
(k 6 10 0x2e4a91b361065aae162254e1a5b98a90b235b2c113360c044ee2a49e026c91555d0114847d5c8ac0cd9d8889324a92e48d27aa5aea44938cb2e6162bcd724ec7bb8c740f12a1)
(k 8 14 0xab2668a94b791025c4d214269d49b11795ed742345b751629b8691e55b99b68b155461dc52227eab4dd1b52c448196f3ad1e14b1118660a45563058f190ebae927b7915b1955ab94f2377529f151438a9434ee36456079527a22a9fb0ccf5894264ea5224fc5083c9557b5d18657d479393d8de64508b1284822c52375b687dadcbf1d68f1ae9dc6c1493d16ed9aecfd4a49c93a06abcf481a4ed927a4f547938c3abe6419562195b35d0915895a30ceb155cd843658235c46aac8f27761588c1548bd113b78d78dac45e9b361b68445865f9036095d64aac6ba771b1ae89a3cc7488813ac6bac28f1ae9dc6d4a1d49127c9fe443ad3f4093b22a812947558d846c87589ac7712f23ab057369))
(br 166
(k 7 9 0x6046064f6111399da49d9479396f9fd649ba0651cd33664e50d274dd1f9f8c33ac91179cc8c340ed36d5666711382b68b93048abc90f49ec226e99b6579acc744bc75d2c6ca0640f032714393cfec208ba5267990d393aae40e7f81ac91d2574b2df3f2e33340cb08d9585722e562455e6d33d)
(br 158
(k 8 13 0xc324e9b12734e245494a211276bac448e9f712ca40e3e958bd8e8b9325225dc9fd3c5ca371db882f6373b808eb192b7aac6ba3a5b51dcc9334aedeb91d630d2fa78d39dc6d6246c819878110246f631d3624cee24cd023aae5836924e818eb40d223ac81a046199291b8899c742ad029160c64819b224e9bdfc81dac93d5f024dc9d24ec917252ec45cd74366677148893e3c95a4e874dc9fa670b0c393a67791524ccc94297b5d6092730e023045ba024cf43a524eabe645fd6b93903ab85bc8e7f8118e9b95399d75435928642e6e46eee60461db4abcbcc5abf2b75937ac96f0d32de5f5d17eb7c6d4b1a7039d8cf5a56f0d3c08b12de2a36ccb34e1f5721ea190f5b9a74b8e97d57c35dd642d9616f0b41dcc588cf4fb4c659a74325e2f572324b74798ec313e6189f58c0e4f61)
(k 7 10 0x20667903a39535c44993a9121654d4ec19989128451e2b2b4fc42e9642e7f37122665b1609435d543338ed649da6ed493b4df02624b14889fa6f811429180880cbc95a7699a442bd62b9b493717e60a441cae6c250c27687271a654e76a5caca1cceb355))))))
(br 83
(br 152
(k 8 12 0x5fcfc81cec61cdc9b99e3cddf3320677cbc7d887658913bd5f2727aa393b77861cfd7e2bccf1233713f2cb375fc0e6654ceb2a2a3c0c8195eef938c33be5f191dea3903998812744fac499bcc9991f032ce45bbe4e2465f112a667a6e2ddf64ee5f1d187a289d4dc4eae6660ed332a7b119c48aa64e2742c6a22ed162367652d6ead28a9fcf5f64cc7d97b99cf5de2445894a7318621d0345267370a6244bb56a3c5f9a651ceeb917248a76071f28e51e06166eb3ceb651d4524e97a7469ae6864a5032529bd253f9d87309b5b91f5fbccb9a8a5c6c2cb13a58b4c8fc0ed62fc8d166931a6872c23ad43b8965a4a7eb716e4d8f3af91d25263d253f9da7e9e26ef31e6b72533b1224db3e670f)
(br 142
(br 72
(k 6 11 0xc72e4c0d34399534513b93927302ab95f8724e63becbdacb6b9ed84a2a3646d0b9f9811a6b19d9459788d50c6daa66f49266144c9a2c649e90bb8ac22872721687cdc93ccf6359)
(k 8 14 0x2bc4a50a2ac3d9cd12bd1265e8c342ae4619614a45e9560bec3368ea4517a649851254849ec249e723cd0bacb0c9c90b94af4799867da7c83aad0a3ac9327cb7324584c2754ab044dc9d9171b0322c8c30d2aca7a3d1a152932bc698c2774a9690aa36de51222c1fc7c5c9dceab117a43cfb609624670243d1b2d69be0515b088da7f712c45e9838123646d4bc08a9b8da493ae31930eb88c95b4a5008bd2dca52a9275a473619e8c0af25517a3909eac4aa5c47254da483a163cd0b60b231913785855294608e67b61a29792a449d869a2f5692869f8b722b048393779b645bb02a9aca042eccf4ee8a46c79237811d61e4613694b45303159e885d2c9eafa978d7c0c6c54cfc5cc54c08bd3c8db45a490750c59702549b337039c9f02609533d32260cceb241c2be0f432a475adc4f5d6565e64f5f7271d699bbe72a1))
(br 147
(br 72
(k 8 12 0x36485d1442e6e83cd4679862ce5e2fcc3448fb14b5d4fcf4a2a2a868a54349aa1a21d08c327715143351b652d171223c4d63e7317ea2c356223caecf483a3f3518e4ec5593510c3288399dd6240c0446879d4ce64dd3e12ac3868db30eaa47d4f19e8917e63a7e6a30c618b34fd4483e069b1127a42d074f93dbd8c339a1a1b661d1485cd72a186a53248dae8a1c5485d15350c76185d2953f3dd8d649d8d92762230d03648db2a2c32069fa28f31873351eb22bec34bc60a7e7b19)
(br 92
(k 6 10 0x42e765765e2053f3d216839474e92f42d034511540907454f255ceb3516e5e885d8502214b76089758ca45ae7a004aa54885366c221542205835927a608755096339)
(br 172
(k 7 12 0x1ccad2f4d91d6a93246c8a52066497a0136440e7aa9c0a04c09b2274ad25247af494ec4d944c44295130113e5e886aec85528cf36d5e1ed1516f0b6b8cb2f50ea110221d7a254876489521444c550b6186d2556ec1)
(br 162
(k 7 14 0x14717a6cd4c798ab29112578b74e92a3ac9f21f0b17b2f40d849d9b2a390b366c29c94330cb710b30c9f4495a4aec58194b048586d59a064f6869ca84368bd4492a21aa517a6112ac116e5e94aa1c488f284a52543da75921848930653511425877213aa5948a52750301116508c34a48197a7323d1215e4595c61992730a68f4a8d94048fca502b1)
(k 8 13 0x9521a2c4a19ad84666535522a254e62f4b1478c163d445089d36461b0652142735889d6489fca494c6502324b1252a3d44a3d549bd3485962549433d29b392ae042b66a2c69a4d6021433d27b4db08509b48d16275a893d8c85ecf49ba2b351539ac04664a19a961a6c44a998e86d4460a7b192a8b590263875e5d6b4fe6aa6d848898f512a71920db44350a4cce6225b26489529a2c2eb948b33a94d4e9e499937ca89dae851214948c76223c9d6c9793ca262219630e7a9c9079a9e483a16898088b2bc5fa24699d5622a3111b23ccd49b8b747cf48d99f39509292169b87f9e94d1ff02310d322d6e5857a7925e4f9294656e58b6502a5)))))
(br 148
(k 8 14 0x254c92364ddd654676b1085b04b1275d65251f1d70b3ee763cc6bc2c85c7e9e35d0f0b1c290fae90f9ececab8110b1030f75897216d721eeb21eafa78c332475c445dc04c0a1e8117eb19da94778814de1e3adae4fd0f2c48f8a5e067a4dec21150b2a92f1ca6a8116e55b069e3ac46d0fc0a045b8b73ab043aac676b91823bccf8593d0a54dd03816645cb655116ec187d645f99e2055115fab849d2e9ed717acf2773f16260cbe16236c15463218258c2c4a8c12c512c309d408d358a948596260ae4779f6af8f93d47d8140440912b10c242e964bb04c0d461f45)
(br 140
(k 7 12 0x478fe565452f4e6892a4a2b245448226a892a4952a98915e6ba2444a568a1b485cdc54e0f33acb0464981254a92a989193615468a61266206a544875a966a40eb31126677a7e2de6e3acef4d8c127aa2af45ba75ae3ac6bcf49da6eb0d154a81206999334bee240e224dd923ad37186d73033b9e885d4c99cdeb23248fcec61cdc61cce8a222c336a9eafc61ab43aa76c9186c12a66a91)
(br 151
(k 7 12 0x1671b16f0f217771ae4896230d8230e02246922dec3176a535ea223e5f1866bd9ca18d8d3216b92bcd787d148195e215722070b8f933888a2b0c81ae4a2b5e374f0b1a2835ebb3d15f45878a91ae699533d207454e6364f5518a8a8c0e233b)
(k 8 15 0xd711a2d33b2a8c720db49fd6481a7630e1691161304eab917e9b8b930eb230d0b186508d358ae69e43cc79dccc7594f3ae922d6d79e96b57d432a68a18f490c3a4d3c4daba5497745998b935c61d3ca394b459c90731ca3d14ab99e2b4cf9ba7ed79a88886993e7a9cd3c4dcfc9c88d9bafc235d7070d335e7a3cccba2c3c75936c79dc6c40e6a216b15a4b5d467a46d3dbb852dc49994a4d5929113d61b049995e9fac457e7a295424d5634915e9f93561c046d97a275925893d5e5335281ec7f478b139a1a8925485ab67da4586225af51a28b928ac31b6619435cccc859ae2a52230d8252d62604a916ea11168dac692a8cf485a0735a79452949ea4434e8ab10b9a2a6ac1312649a15091b1ae9fec4a29af8158d24619f7011a6529374fe6a2769b110c3a2a6e30d458693a63d46771f)))))))
(br 153
(br 97
(k 8 14 0x24cbb136529fc49a3c5156226d7a5463e26cb19dc9c8e89d9dc98e656f5caa65c49db0531546535726223d1f2cd2a23c915455a1228f90b515283f294a78ceaca866f23f5f51cdc48a7e47c79d9cee40c94a2b3f0ef2fab951294a48b1819e677a4481a8e6e515311dea520677ab452a6e4ebf0869dc47cdc88c9d4a49d622873749d5a49d572925455a47d4b377783bb4e26116b4945a4ac49ba4489a5232e4f5185b3c979038f8ef2ed2f19e8f9dece12b77ca4abab87323d1311e86898ac68a226a6ef40e4e3ac9395f8fc0cb594aef9babc93945304499473123e3a9269112751779018d8af2b456b4cdb89b1c2965623e4e2fc9528b2714656cdde6276b1106af1631f0bb5895a937783bbbc52cde16b7)
(br 69
(k 8 13 0x67558d92f56e6389d2c64e2dcbf838b724ddeeb0bb2fc46a16b7938cb31c4364eb7878bb23acf0eeb7778cf2de0e9b0db63869ac4ab5f8b32c51d67a44599074dd514745d953a891158c9c4f61f316785dc2c98b3dde11a3aac4791292ad06568cb478cb4da056ea51b62c4c97789b24cbd6390336c932ad7e47cc10ee38902364eab11264e8d358cc56eb91070bd5dc9de647c55e3e7f40489aedb647d262a44da34a51523cd62955b88ac1d564a51f2522ce4f0f1565dc1d9eaf)
(br 125
(k 7 11 0x9b2e48e97a93126d30c9a3a4e9bacd070b91dd574de3e252db93a0e4d452c9ca8c7cabc765eaf0f60f67f15e9d6d97a28e9b54489cd556c722a5164623c938e88f146931269d5c9372b32735a5d8db47c7c509531d578d32ed4a23aef41c57c9d36b7)
(br 48
(br 72
(k 6 8 0xea31e8a88c64274c97591f579910ea57ac5734913a36c9b926b11e6ab5f8f343d9f3113a31d9e40ca933d622749eac463aad9351)
(k 8 12 0xc9142ef0bd5088341d56c70aa5493abf0b14792a31d4226f6d24f3110258d151d2f8cb3bc96b708d2757e2daa11969d5b8a2a858e24c85a3c50aae2673222a49494a4aa46cc72232718e86ceca6c4eda24d29284a4a26b14049396244e5351a29152ac5597ac715263d147799f53988ef24ea14c63a9b2f2cc935a49291434921b5522294d44aa2ac56d350123e87d2431d3788a7b510c960c66da44ca14042ca9d64a535123e89a5247d2933ea2b1a288d09367ab455af424cd233c4991e6946a749baa4778b7698f367ac6624e4b28ef9cac493a844a953318eabc558852743ae44511764e9a5422ec49a75621ec7518e4297aa1a48bb17e5ba7455b06522c4c716e8f0ef499769b1b65ba7662b9))
(br 55
(br 87
(k 7 10 0xc72ac67a3e2a63a2f4cb46b6c8998eeb09ba791d4367e514b78f8915465e54ca593bcca2915465d644d8e0d2ab678cf3529797c4da4f6724f512dda7071622632b2269b6798e7988ad948d24f1d257536d8a965c3c97a3e2764e2766f03)
(k 8 13 0x1312c485a0e8f3bc83b1c39943558ab4e84eafe0e274bd77864a849d232ab6388d1dc3b91a1b51ea111e9d0fe4ea556eeb16665926559531764453aeb1d693c0c75c1d7e32c758eb81afc67c1d0f478cf0f69dafc9b8a358a6250aedde364832548d1a68f07147a756ea52262a4933ba0e4464e28c498ee93aec9393ab37790b14269bbc59c3d07478673bd471d707207275f8bb27475c34ab13a42d77455ba6c608eb3cc819deb132441dd6ab136db5f879afc4d956b167869a6aab63a443cd2624d762f56624cb11b658a4493a3f315f864bbd0f17f074789b23c58a756e24c93b6cb72f58eb9))
(br 99
(k 6 11 0x2845089398a6c77ae44e93144d36488ef5c95c6797a245566915e48dd62e45bbaeca7b0cb50a262855e24d225ccbc5e92250c743bd266d8eb5599f53)
(k 8 15 0x932f49797ab334c29576771372751a10688ac46593aa513a8d2f5e643cb9cbc6d96236cae196db3bc9c8fcdc64c1cf620679c3d2f55c86c1d263acd32ae83cbd56af0db8787b4edde20c9b276932acdbab8ab3cc55a746da466e455592a677cec79927458387b3be4ebf1b62acf334e0e3cd9320679d446d9e62ae0e939d57e324b32fcd3878a3abc64accd377a3c4dd764dc2860f45474a89573f91f271de58cc54a47ca39519bc4c93a630f1123892a2ad43075794f22250c9c61e2693c1d36cf142498a12b4931de8f2f92f3bc4ea3c96234cb23ce6274479428d25e4692934d62955785f9968d07767996952166ca84658b33ad1a3fa745893a8f528a31823aa3c49a7572262858c18eca42ed4b0d1de93ae443eca2952785927588c18ed1536b7)))))))
(br 69
(br 125
(k 7 10 0x2ec8d1fc43972b720657a962dd29609a64558eef18e9d89da6cbd5b92931c306531d57c9c34c44aed3e36d8e4c52721ca2a956e4dcb916e64d14a8907272a70357c7c4f8935b87f2758e49da649c6ca94b92bd7707)
(br 174
(br 148
(k 7 13 0x4e493b046093b0112760927588953acab9524e5890f5e8712c4812145b8eb58a3487af4822044aac4ab8124e648695e9372172760d644495e2fc8fac57121f014e8c1136812c57a0c92aac52b4510f888ef28acf0929524e8d1de895896160442b647940a944e8f33acbd295622ed712c56140982b9)
(k 8 14 0x244812a434a34b0ab25667a274b94de921a7139c907292839a70b26e77c4e8a2ad37818ef44e962c5531b25867ab728acf1af0b87cac9d8d79e8b930e2a28751526061033d102c112ab1123494068b1f2e244d0352e6a47cc0d2d151825fc0e6e23ea9d1485d66569cc64a196519f5f9b8d79d86bd95531af3b9e86bcdc6bc7cb0c1e6a33e731b2266788917b4585a2a21f3b20f359e867cd43cb034d888b118eb0cd5452773d809458c99531cb69624111a509929121e6188f3fa96a22849d236cf1d7012c6721decf1e64ecf49ea6b1519ea89830b1115ec06b327))
(br 167
(br 103
(k 6 9 0x52cb7a2b2b1154d8914789d515672729648e4e35d4549e56ef1434069652e2a2844daf64f0b28a49d625e95f072925266ea18c33267a4752712ac379840a95b6272b12f60f1b)
(br 143
(k 6 12 0x69aa33b4ad432922e4c7b4aa33d18e6b9a7311ae296d7858c7838c7898af32de745151899452c49d79981546172716e89c546b8d749e7b1b0c34f847b0c4fae57e2fcc3294a8af5ae0ff4524d5f03)
(br 133
(k 6 10 0x2cc9734c559a7070ad49cab618c1598a5122ab5c8b313c8ea4e9f1fc8f5eb5c64957455452474b61bbc4dc58d25232931d4ae1e2c4d91ae931d6bda2883b6460cec6ba4e2a34e4eb7)
(k 8 13 0xf31e681c9cd716e4fc3c938c32762a30ea248e7aef12243db24a4ef448d91b46396f154e91316f3716f0f16f27247075886dc3d1b41e022a4609d46197a8918e9d0eb5f8bf61ac4876f16e798bd1b2a1adcc78791b40dae1662af1561ac46496289275de41c77a2477a745796eb11865b91231d3b151d66ba0f01b79273ac799b70f2526189bb0e2a49e7aefc195c6396e5f895add036b86198e91c549ca8a3ce1f290b791cf5de34d1b16f234d60e931a66192349c87a36b19e8eb35d072570f6c8d31137798e6b8ef93b0c61a6e63a0eab24679a0eb78a8db15e8d9842c61e30ddf151df3909f4493a58c9e521576b18e69c8c87b6e027f2362c6064551b6b8afadd030735bb5c528b758b4c57d5194b6e1e4f50145461ac64e51489a472915a5895648d6f1521f3d778c7222b72f60f5b))))
(br 97
(k 8 14 0x27d5f1294ae8b0b40cb7c6c819494e491d16564a5399da8645523a593b50c81d2ece40d1522b432074baf93150c94cec8a8ab81a961570ba2caeaeef0ef4ad139c8eb2c46bc4c6bc2e2a465232c285cac6bc4e8a48d2b216b113ebb263150918ab5caf17258afe0626b6f162cf13b819b6bf8dcdc639724f49e9579bd8d130fe27d7331818d729451b3c5d54d55ede13d2652e86ef09baaebb288a5a192b296def316227d122bd4b56c4ca892a535574888f58c0e8a2fc6bab4a58dc7c4f88923d035787f09f57a259242c8f99e57a257a4a545654c92523cc4494cc5011354c63e80a454a1fc9894a7923e80a44146528d8e62bcef47a255a27c4d9fd721dc88ca4a2c349dae488a3c47e06bf1e68fb3cb71de81abd6327)
(k 8 16 0x3fc4d0328a95c2cb7c6c81939af8af29281d146bce48aa72474a5a2d5c67a735f958d72de864a4bb9d90348e96ef103778ef5f8ef7985dbbc77afcaf9d89d2bdb632d6e4a59723ca1bbd1b678bd27a95b3c6bade17272a222723a2867c9e862c280d16562949d0bf94ac45eb6494c0494c56762744e838a756f152765fac463a8b0128aa5a86cf98c3c5f87f9392333dde3bccf79927898cf156bf8d8db3cc6ca02b7196cf8792717ad7176ef43c3b97ab785cdc678d942d3b8e9378c8cf31e464ed2b878cf50c516c30b21660a32b0cf45ba77011429dd464e4745459f2743e9650c2c67aa4cad3b2933718250973358a8bb31cbf0e693b3e37071299d8a33ce621974d2333d1b665a17519393156c98d2463d462a4d5498d89eb6ca9cc6071f)))))
(br 125
(br 91
(k 7 11 0x12b2774713b95a6b071964387761972162c357cdc61a62439315cc7c8392614657cdc5cc7e2b4b172948eb20e9ba5ebb9185293d50aec40a4e3a15249abc34d264eae45d95ac32024ea963f4527615f319b8c131c9baee46284c108f50aeca3a6eb18ece431caf142618092931c50a3c4fa3e815d8af5ed6212ea1173573a850b2d5709761c7c389e62348f41a86af3f929515312e465a953b27)
(br 99
(k 7 11 0x36445522af28c488854dae48fa6a214af10e46c7cfead23e3a8a13f846abd3adb0a1142bb3a88fabc43a84fe26c50ae4af4eb244e89d2e4fe28cad618579fd929f0d610e9b27d764d5b2bd1424e8919fd07277474d9154689dcfc50ce5454c529a888da866aab)
(k 8 15 0xb11375892691252852ee23c899ba8c4e98222b030ee43a8d86ab0da5192e28cea284fe4993ab30b0d468a9c96126e622e713948c395895b0e2a145a3a7c5eb0d1593850ce43b94345187278eaec948938a8938eb4c498513f945518c3295762c44ba95a636c1dc8781a964d47f9f8919392ec334c2e4ca5ccee515129eaed3f1f1464b89747da62f493a3a9717a528b1b0aa28712f939724e8a19b8c1a2a7d7621c8f55c1ca28c14a62a455458e8a2c046c9039ad44a8ca45167b1d979454d4a2d4416d2fbd8c3634fe6c8c15468b291b24dc9d4889dabc5423e7a224b194c764e2ed1d09f5dc9e0e276b92a33713a9bc0c9aa624f6532718649db62f66a4c5012f54a055a8a249d13a529fd922f433d5c8725d0749d14a289addca8dad86595b610ec34a6a630cb99dcfe3eaf)))
(br 97
(br 92
(k 7 10 0x971361dea321697328974a449ce531529c42949b0ef43a8d62751361fc4997447926756088fa53713891320649c7c3ac5662790ef4d87f26d8227263dc4e23bd1f98a148f8b14dd2f49c2b69298c7c6615ab10ef0b1631f2490b584329deb19d89f8ef47e2b492b21bd633d4c42c53db08d7ac863c56622915621cab26e9298984ea91)
(br 86
(k 8 12 0x14531093a2a543f9268d0fe49a1485a3e498a2b3c5da3e7f24e6222a190c41b59e3f92661888eb0db132ae4fc2e02690614a88321cda1aed3398ef47d821de6d0da30a543491ad3126c13f84da626d0928d51ac44d8b7988a32de223583494b114c59e304690d3113f8b744c8f96f0b809e447e6e948a3588574a622808ab46c8223c30c445fc04d21df2726e94d4449ea31117f01ac87795ec111e0f4e61cd8230d44518fe5fac442e3f01a2a24a2a7a85a0223e3e206d731c85a0737149859199ea0240d4b31e3f7d14985a022fe3f67198cf5249a91ba4c2c85c049aa631f248ef1452ae4640e26b124e5598e2b7039bc55011276b891c0ddf0b127a995ba28ef52e6e63c7ea246c46d1abf2168fbbcaf31e7691)
(br 88
(br 129
(k 7 12 0x21a8721a93d1497891448874acdc3394655d2748a3c9fa929c9492174f8d9234351ba28a32566e12b4f4fce646c9b893a2c8c4f6bf272473147b5c24d12144934a91e2252f1f0d93f87f1dc3f9cc9192fa8a7a4de2a6707791a2a8f9243f8d64da3d2246d1f4bafc44e5e5164e147378a89523d4b8fa7aaf)
(k 8 13 0x1fc972bc94adc5796f3f2573711123d224452e222975bc9c1fd222f54b51847aee5e1468751451aac4892b3795886cfc2eedea1927458f88faae9521a9b0ca2775186a448f93bbc9398550e3e47d922fc4ee7f1f4dc67c9e221dd1b237370e647c9d4a1454ac7c4193647c9d6ef3115488774fd4647d2b21b3f3f84994abb2445d9fc47d12a37789b28c51a459e28c7f146d7479572f51124c889a6cf0776bc7d2e1b477a0c37926951768f57c4ca2935b0ad249ea225d7a36477ab92b1294bd3c47cde9225c8f4dca4a769b89bd253ba7c6c6984b9dd2baba9e9bd149baae5ea77276b848b5c8f11b6b8e647a5e3e4dc4991e254ee9baec3ba8dde26c954dc24cda0febb4ad144ba3d6f0b))
(br 82
(k 8 14 0x23ca29272b91f42d1e1b737398a38692747eba3ac5dd172a8912a5163ec919e9c91b5163e3bc93b3c93a6e1fc73a2c7caba723ad579f8730ae97a2ca6a27126e8d91b12f44d45764fd376789a8eb2b8eb4d5061fd5f271df3f46e5223c6ba273f46e3f1104bc6c46f03454e4d246c478e6972bce246ceb4484b95c733cc049b91356c93d459e3667a1dc8f2574910d9393d8db5caba6eef859512244ba1b371de7328a6d8af8187b93a3c9ec6e3e23c9ec6e029111e399452edde23c9b2ae2623e0731)
(k 8 13 0x23c83184519ac518ee7f1ae559d4931ae5b881c7d5e2bc7116e791265b9851a565450c249854819df650fe498c4a24e481cc48f8c31d3aa545151b5191b1769f8f88f2ac3ba3ea3779454ac81c7c8ecbc7992a81c9d5e8928a8d98e40dde1d5461131f5788abbd569112e638ef4f88f4d96f31d561df292071f57a14778ef13e49ca463c5477c2c1df294fc7d2a40c9342c57c7d2228c85aac5d90b8fa7c1fd278a8559488f4dca8c0e3eaf44b246c8c224c98a7c9ba3ea33889f26cd227cf22bd0315ecf4a451c044fc7c4f9570b4686928a25caf371df29252a292647abc60a02ab1de11eef5da6d12bd)))))
(br 103
(k 7 11 0xaf26c2ac85ac5318e8c72ac63b6e273f26e1470b9f91d16e7357497698f342eae63d1469a5644e0f391422a6f342d362a6f36dc9c699364890b41d4a2fc88acc50a6e4e21d61152b118e918e90b2cdaf1b)
(br 143
(k 5 7 0x1cc9335c8d898a4d7214b0b4ed6ed31722757e2fd274f88924c3ba755e1fc9d5bb6c5e95ecb)
(br 73
(k 6 9 0x22481afc5988f6d9a665c3c3ae162fe0634ca5246bd87b5c5e992455a64557eef0d3589825e8eb64c1c8392b46d925e8ef41d56c7)
(k 8 15 0x28c9b13689aac4eb6cd7256ef0ab448914ebcc4a8a329448aadb22bd15365122dcd731c5b9931518ed9146245573d4e8b72fc59b5d6226ccb28e023ac2356e55b64559b23ac049d9e634d4a20556205b69d1961d6ab5fa246994640d56b121e0c839b62758e2ccdb6b8799b6a332c46acc46cb79b98e6ba0eab2b8509d45b8eb5fa745fa24819aeb121dbc5c9e61e6b7172a51d64daf5b226ccb34e021a65cadc5f972a518e48aac75b253a17eab25ecb34d122cc5ebbc75966d71665f96ed358d1c44d5e4bc9f142b714256aae2a16e7117f1520650cf53a28c2ce56b717aa517eab6c8d72945faac83b6e022dc93afc4d966d7156ef0bf6ca0657b4d627f10e87859a86b124e6bb6c83aad822849b22a55e4ed70eed35b8b316ec10a15989755b5c478b15bb4c60b6d7246c50acc79adcdb64852b5d970b))))))))))))))
(br 136
(br 132
(br 94
(br 174
(k 7 12 0x30a50f4a23f1353256a1a3f412a6468f3311034d18e216a69cea6215415594151ca5a6353256abd0984216a3cac85d0cc8adb1fa08732ac992c279236194f24da48559848fa04879e6638d2964ec9fd4e3ea48c728e56ee75392de463885d4c85aaca38e43ae3e85a364a892569792b1b32f559272fb2f4788d44c30a6489a3e87a258f51)
(br 166
(k 8 16 0x539e463a845a93751d427516e538a318892235424cc50d253112785d84f214c65161164aa3c88f24a049bb0a2b72721733b0855d4a84ea25c9b0e5a52345691a7918e46a6491956a130e34161a99ccc723cf21873731c8f4c861332249451a42d272a6b0d0c47f3a50ec247f5255125a98e499a6f6d1d68d40b6415461a164cd1fa9ab456a9463a34f225c2a884124398749a7926e5598439a354249c77c74c31ed0b14f531461ab6414d427508b539074d9566126e8e91f5d6a63926e918c720f5399db41c8c26ca3503791132fab0cdc89b1c088ca8f4c96118e559848d50d4481a2619d032f681dbe1647c4fc2e762be7f1b68d26c5be6f0b998d957c36e275123eb7c2e7e35cab31c83a1761a386bcdc5dd4c5d986c71b285aae8689)
(k 8 12 0x3ad0b20eb6975308ef3ac6cadb8d1aeb0b123beda75408551612a8da75137c6aea4deda61508c6984c54cd044698d3a885e344b95779309851845d8a13a87330e346394b793c96f21687b1533490ef21f47408eb4c8a3a66679d5422ec9bbbd1359073558fa3bc8f20677cdc4fb1c759534dddeab4494b1ae65cdc81985a9a3c89b1d3231cef1deab21737508779d6146d93a8ab29ef2812de6393731ea262a64899d6545372574777a1e890eebc91229ccfa8a86b2694c723ca3aaca891e992f279a4a6325)))
(br 91
(br 155
(k 7 13 0x47dcc4fa5f614ac5549fb7ab2ad2e64ed1d4bec24fe5649d6fa7b2c628fa495554e89d5094f4ad4a4ccb356b3c29a562d69e4cd5556b5ca690b99a8653516116cf35d6651959494859974d2df5569c3c62946476762958658c5da16a330e56ef13fa68d3aac5c9999e34f152974d256a9d55a65192b48c53b4d5707)
(br 85
(k 7 13 0x11529e2c7652c715546be9d91555d51a989311aa3a391512e49cad3b97bbc9da86ab94b266cf24a5ce66d7a7830b5e8e0fea4b3e7e4fcb7d246bd0c5dc965f0b18a4ae2a59666275154083fcad3348d322bb511a74725669c5469ccd430726636e5636d33a184eb6e6317)
(br 78
(k 7 12 0x47ca4dbd612cab328c98a5e8aa6648c95ccd8e4bd7651d7eeb1232de4cb1491aa71f18eb7cce1e4ed2347c99cad438bb6ca6a463ad2325691b3d7625ecf19e4cd4434c7caaa93156dc1c264bb6d899dbc9986b25e9327276b0cbc4bc7d9647d2b24675256812576f2576167c2c97a764952f858bb31e56ef)
(k 8 13 0x4c936d92ec8fa4ca78eb4d8eb5690c528d75092b4cd33610db4cb144f8691266d0d20d30749839c1cfe755088398a499a4668f245542754a875d351556830b148ba3ea12b51a47c93256cf257170e620da651c1c3fbacef4cb1c83875455425684acea8aa8467a161347d6c8d33aa9499a56992f28aab6c20a72ecea8aa841ccea5099a991de83a9485a2aada9a04524b9cbd3f859074c696505319191f29b491af31143259990714f83ccd8e4854f0d38591599d2475cc6c242c878a74f14769c1c83ae242dae9b131a6ab6a68f))))
(br 97
(br 82
(k 6 9 0x5355526c85d944dc8f3490b46c85a3d222fc8f388c6d5477a174d14f1d2a6b0d95024d29297aa619e995590b3be6f5119e19f55576a249d1f24e42d1777cde9a2c2acc2e3a89)
(br 90
(k 6 8 0x2e893a8a649b913a38bf6c9373be16225775512a47d0ba492b4cc63c7ea223e9911e71a0d942449a24c8f92699a888f4ddb22bcab1de859a452dde85a65134d)
(k 8 13 0x9b9c4478ca6910332851cdce640e361951e4dcd29108f288d29508bc0c47bbd561dea32264aaac3291e9f28855c94d2891b64ec6311eaf49d17818244e7370fe44aac8f77a3412653c0d1a4ab344798e25d1323689b5cc745d5624f0353913578652554633c2da264dd2b77a2eab226495dea32369ba9d8a12e47d4f0b11f0366a64244ba3bd3224f6d469032366242d032248d26e8fa66a2216992368d17dc6d0475a3f3111347d3351ae8a0c2c26d1c17c8ba2cba1327f24d1b1521622f159bde4a1a168922624e5d488c748d3351aa8731a48121691a6477a168d246a3a6fa10ef9bde44391a4cc83408d223e792069118ea99a6f2234a9a47424d16f4de3e44d1f48d44779274fe2642d332172745e6e47d0ba1a269aad)))
(br 85
(k 8 12 0x15b4c53b2929dcbc315a631d26519072b18b172a2a6931545de6bc4ca58d3a09372836f55c5195f4b95a76594a0d36670728e9b89bacd8a34c97a66b30852055a1547d12a449a4810ee2d9d542bb0895dad5ae28533122a711397a5c53c8b5992f62d5c52541288cb316de2ec39c745dd3555ac834c74a5c94fb3767c2c8391741d1a45d2a50555495322573f4bc4fe5697c1d1744863a0e690d34322e9b24a33c694c8ea409fc62a0e31e668d4e86956c97d446bccd6a26c3faec8bccd42db)
(br 109
(k 7 12 0x9729cb29652654f1b20f5317644d664c54e8f0d240848a648b936c712250d02bf5389724eb0a36cf29cbf5991f2269918e8d57899c9d0b24285a04939d5769d133488bb3c8c746d32122750e699a883ab1c8dd0d539889d26682132c792834cc448d44a9d6cbb42eaa1ccbb2769ab523699839c7d335a88d2748f578cf5988f13a6911e399438ea4a23e9a7513a535253aa0576a1)
(k 8 12 0x4ac8994150aec89ab45f94a3bc28dde89a857624e911493aa8477aaaa50c5a4a65662835d2eea0d555b1b11244ca74c88394e7550941544a3a62a0d54bba834d56b1c42d0714f85ab5764bd3317713b08bb63859bbca4c2d138da3c42d6fa490ba08c52ed0f293073beb2177495462a21f5992885a825188f5d966ad1665f8cb44927a8a9463902a1a6873166699a48116656a6453932c515a42a845f8b36c91227ea2a5aacdc97a62167318d94d9d8a324e562bc93a4ab328c52a6e1e2bca31de4ce4e4cd36bb8382443ad851b3392724b37acacc0fe6959ab4205339396f49d0e4852e29b339baee169d))))))
(br 129
(br 94
(br 141
(k 6 8 0x4ec6ba176f1ae5fd6c6bd1c4058612ed7a3cb411741c0901b694742d4a24f011b35b98d5427ed745cb6afe0242eb649e8f5d)
(br 71
(k 7 12 0x146811c47929e2c49bd8c8cd3dae1c55e20479282a6e046195f6d938d72be265509b15e112c5122bc8b4c8bb50881284aa2aad716d642bcd7a8959177274952fae88929c57aec57c065a29c44abc9793f132c2a8c9e6a7d202859564050ba986bc2e6ea518627cc0976629b36f18a6cd4ce21d4c54084d9ae712056249cf331)
(k 8 14 0x142d710e4c5356b92f61b646d9b250ea2b1186c524f0b15e2bdaf330a19a927a6855c094f2bb4127699cb54db6841ac89aa5cfa51d33988a72fc99abaa09548ca5a2d1b22eeda7d28e91e049da66aa933aea5b591aea38d799cc44c69a22cd99aa96a68108b27dae25c77a7d8613ec34387d2255e32c891df3552858d342b6633518a44cb4ca28c3ea7c4fa9c5fa1cbf9dea1996d744c80a66af1b285a94e625c4592e56942d71ae8744c3669a3666aa540cdc21d3b8594f30ea22d4a3a3861a14a322d7e214d928e978b896bae0e2ec39ac4a3a5e4bd3799a255eab)))
(br 88
(br 98
(k 7 13 0xfeab20498a3cbf29c45c5c9b93b77a2e23cada8f2d49447a5b35939355345f997338f651cdc5f8e677d4c8aacb1b1175fa3e629112e30c8b2c2c0c9d024ee3621f3149d1e9b13e77c4c778a734cef9b9173cc93bbd1eaf)
(br 95
(k 8 14 0x26e57cec246624beda8d14d98a5a95a6c9da5a506bb2722e45d7c4fc97d4cab23d233524a9ba824de6a4ac55aa731b29314bc9b8c393d344e8eaafc94459794dd22b6cd6ded926e27d3b5a9358b9274dd1648c4e91f4d22e9dcd49bc95b22bc47ad48b137255dd6ca19734d91652d8650c7553943a784dc5e5a4ec458eb312466a22ca7a4848d4e4b1522e45c98a5e9ba36da2474d45e4e4dd4f4eebe1af539a89d2ad0d15737a1ccc3f8e244937468eb4e89d49c93a36da4ec195869293b1be0493a9e2772786dac759ae21e4e4d1d6938ab4ee9f3f0fe8f48861cdc75aac48a4e8f2a9370fe459747598632a2495a764ddae4964e7524a45a74558eb4e8ab43525488aa8dac861cdc9dc354b51)
(k 8 15 0x27c9329c93a829aa63012370b26e98d1c9b91b4ddde878ab53acc4dcfe4ec4b8c66f1fe9e0fc6326487478d3544a8d367e534abc9492cbc9ba774726e98c54439561bd1e2acfe23d461dc8f45d45de46c85d3c8f4fc92bbc48cbc3b86fa79123f85b1bce64dd2f275388f12f488ab3fa9c45a5e2e11f3726b1721a2248f9bc9c55a5651c55d466f2f57b0c52897564a5a7a7e25698d85534088753e3653c859fe6e5343ba467521d1e35c8f2769b26e4d91ec37793e2d49b4cc8b8392f35d5ebb136899665d8af2668baadd626d4715f51779274bc4364ea745d86c9)))
(br 100
(k 8 14 0x2fc4fb148592f998ef24ea7a3c34ab9574ee1625757a892b4c68e26253cfd7e282bb29d3383889295651775151c75c1c3fafc3fabe5e4c54351c49cce2eab0ca27d662649744d5629ec351917156bf3bd5e3bcab8583fabc214915fb0e2a15caf07f77aad7630cdb2670d15e730feab53cdc5d8c52ed7e1869dafd1749d4f1b0ef558a727c75a7649d3798ccd7e464a894f2712faea67070eb3e8934dbbd7645cbb197471d64de63150d645d3b1b727aea8e54d3798ccd5e9d)
(br 97
(br 82
(k 7 10 0x10145c5397e4ad2f45edeab0bf918b6d3d3f9993b9392797c34544939991749e0248cab5d8d76cd4c31a7649d4e8b93b5fc6c978af24e899a94d224a896544bbe164649dd3c9ac5db218c2cbbcaf5d9194c498afc1fe6b174bcada9a9dc9d4f37)
(br 86
(k 7 11 0x8d42c489fc1fd221a501448a353893c0533a99cca4a029887942c4052289b08bb4cea617f011130b2ec6ba4ea79ba3c449765b57e49d3f2fc7322e8f53c6c26512539374cd7e405338baac9b9de21ca726f012ed0b2090142db6202914c89128ed729cda2fc9ba9e6681)
(k 8 15 0x2fc9329c8ba6e45d3706d93944339178da354e912a29509a348911c4811166942867122a30ce9f29c97468a32bcada7d1218cab25759137b893755cc455cee7e18d3b13746aac448d29dabe5e26e4b54e57cec2929f5f93753d364e51d532ae3cd2f4f88929e8d5192b370ca4951344a3c468ab4f88553a05de22c17a9aa9a3613e919b85347a9c368911fd1eaf0d25792e4585fa4a8117e694292a4dc9744aae2ec526e26d355194e24a4ee6ea7939372ae2e1cc8f07d3f9665386551bbc1f54f1762886c9c8aabd9a9911712e27d1e7d3889b42c9348847a7cf22ca790fa8928e57a663be16912889b0af9bb146b92b0b136bb4ccd218b371ae8593762a666906231489208c534d646292649d1780a4532b5)))
(k 8 12 0x2d4b3196af1254dd9a316762ecb3167519389154c8ba6f5b17f659889d57a7c579762748dcc57e9319634cbf5389b93b53926bf9993724e9d24f1b5da9444d3a53d335a88088199ab48a9362768d24e669d5f89d15b4fa9c27d6a22f3749d4e51cc48b89f938a7276769b44d8a20440c9c49942d720f130894e88f56a1caf5db6c34933839258b8bf275d653d17578af13a2753799afe62176eb25a8bc4c2457f3117eaf6da16ab)))))
(br 131
(br 85
(br 153
(k 8 14 0xb9cd551242a8d9c5d93b1914b9aa32a8d6c9fd0c85a5e17caf698bf2bde66396754ca691c97b22731925dd945fc345d97a8975867de497c2c9ac854d6bdb49bad234d2225ecfa88bf25acc8bfb4aa2b72c4bd7585865f0b535af5915e5d98e534a19a4314be5455a7b2a30b4bca5ac59f130a78588f54d925e8af799235943bcbc1dede9bc4caf6791313b2f54d8e19b0b2325baecadc8daf4f16e2dd0b6b8bb44d9e2ed8f3b)
(k 8 15 0x11d1415d94385cbca88a133c43b1469976eb1761cd42d7a090b5a90b2829ba8f1d5389aa830b22691d6c325d74725e42d139ad469f2117697b025e517576264652bac8c90c2c51a6b116e990d35da9e3a4750b19a62975ada02a8cd69e4752b1771326b5328e773f12a35cafa08bd538955a8db4591343489d8469cdc5dd6c89a6e6b9434de9f6f679131164c8c72ee2653d5e24679a659b65099398f343936899135799a9dd6d8a53c7b27c69cbd410c93347550912bb12f4cb149b8d3c08d348adaacac6a20c2a796abb1d6b11e6a719a53c3495dbd37a39132d6a7d84b08a124433791b6638bdb096c3499b4d1a6872273780cb45d8c951e5a5ae5e5ac4594f6d6693fac866af2b5a9cbca6e998e95d6b8c5b1c56e6aaadf53754e7611ab725ec91d70b1d6bb0bb9abce9f15))
(br 155
(k 8 13 0x4ac8a92edb16e2fd6ad319e69aec1e6a72d5b633da6910bf2ed3e53c3197a99518b733cbd50831b6ccf132d353847a64699e6b5a9c799762f5b74f24e36e7f41438a314642da6a748c7452d9e639a64d48b13eb52e3335dc4c3b89d5d8a129d162ed4613ebb798cf28d924cd0b0f399aec91a8c1a6665691a1cc8f4cb4d6ecd19e2670b45921095458399fc8b99b3cef5d8bb519174746bd6e2d5632744da6a519a93962297275b91351899b3d76af)
(br 78
(br 137
(k 5 6 0x25f510cfa8d744fea35524e2e6bb2d2b1326674d)
(br 157
(k 6 8 0x181454a88bba4d74b68d266d34939d63cca8b3e670d21a42eba5753f958db978f33ae67611335f8b72fd92335e6778b56dd4c6da464cd76c7)
(k 8 15 0xbf31c5d85dade832116e31d6a8b8bf1e73fa0caca0a9e50517aa8b510e4cadebb2f061454bb2b2c721aa6afd6e1fd622bab70febf64ccc9994d57c5dd572a1049929b41c085fd04589322db688f434c72fcbbac8bb2fcc93e8348fa576b33f302b68d32fe9a2dcb5aed04a0cbd0e2d54128233cb799db42fcde504b14596a2de66692862c66653d64409927d4d8db2d46dafc4d97eb1488d30fa67adc99936bf19e5b916bb52c9c45cb595a42192f30c28a976b7998872665e294b111eb719e33d36f319e99aee4e266f3a7abc33e422dca513f49cc75b90b67a642eebac9a88579735db3c75a5e9593334d762ee46b7a49232428bcfcad881b0aa663890dbd616795333d325854a5cd2364cce9acd)))
(br 169
(k 8 14 0x2fc999e6234a16990b406f634d0bb093f62adc5f95ec909f3cd7e6b85fa5f2724e97cfda6b10b16296e504b55fb6c6999a5f95e16ebf5a85fc9d630d0eb4cca0c7439c9da64cc4b916b11b6ad5f8454ea80add9a36cd36292735c791d66da2c56a148ea8d7a8124e22d9a335d6778ef3ad5e4ccf35f90b2c4bd6b861e7e51eba35e66a0adda6297354bdb68f132a091f538a35e83ac54db142d348d6e3ac35ccd92c7)
(br 134
(k 7 11 0x20469244518bb3a91a42d2249d12c921628db2216b75395e9919a504cd1d68e9f49b5d87d4ed275b86957a84a09333e94e49d161e667ccd7e3cd5e24e999349384999949909d46999e50933515ba94439811f4695b933498bb4f9324cc35ceab752ad4a19762ee9217eeba58b51a434cd73a92b6d27693d643fa465a2d4c91e6bf1aebb9f86ba4f6d2766ba9475a4666b1)
(br 99
(k 7 13 0x4da9c22d122449b53976ad1322454ea10930ea91a88eb8fad44cd4228c54626a091399a2e9b5692753849c4d5ecf0acc04a1ccdd619f6f13f01227334d88ec4d5ebd0af8f94f8a8a7a892d5cc979ac9dd7666c9142117438091524e6622d9a34d5e4ec8aa66eb19edb0b55dc8d36b7)
(k 8 13 0x4cd9ea11419993379a9479afc27db65db144aa661f48ab353224e411f493aca4d266909d501528755948ec5542b70fa53c8b2656e16eeb24f1d538895092d44d1d5194f4cc239d5011168952af42464e9a86fa79358b91da089dc74ada17274584550493d3666b114f49d4722f4b968eb48cb18d31ce1659e47272cf2da091922675c852d2171517379a27279a8cf16eeb36e5e17e1f576f334d131276989b5dc2c8e97689b6e7e132cd49c22d6ed317352cbf5b96252cbf64bac22e165e8bf58b5c5d9ae2ee4e1de26cf998a6cfc938b19f8f345e972d1b65dcbc1855d938eb96d046d927798a0c9e162ecb589cd45e88baddd6265a634ccd7990b3351367ccec28f)))))))
(br 128
(br 133
(k 8 13 0xa5d6430d4a49efa14ad752eda4cd3fbad244ced341186a58cf9fa67512869fa9635e9219b3fa893f58e836509b8796793887d3e6647e9643e7e277274cea25f49121e6b97d2b55f93e5493db446d669227f1f23667aa6184d9b0c9e835d2b226e795292724ed71af8521e35e4e28e65c9cef731296ba6e9257433d4abaabb274fe8221aa393b2730b2fa8d5495a5219acf29e7e47e9643c9ba52d799d3447a6e265624dc9114a459668f679374a53e23d2954c5acdd6e2af611af534dd4e5052f99a965567f35)
(br 135
(k 8 12 0x56b4c8b1669914369a9c95a5226e375d08d5794245c9b56b6c9491e67966518a11334e93346b342864e872669babda649ca488d459294ad335d252b524e96a9c2fd3a2748d9494947853b36a74f7583488b22b334da74ad26ea16dadca9937a8943b68eb236526527b0eb94a349f12975d4eba1371b252eb15edbaa846ca49f12d75d4e9abd27653927458bf5e862a6db625c47a6eb76b86ba635d2765389b29e62579cc526ba246ab27698a1a6ca72644d89b9da2d9eb1)
(br 109
(k 7 10 0x142d72ab2f0c79fcac9a8bb26ac79994159c69d5ca7a58919fc7c5ae6e33cada78a131c9ba3eaf9994d3035d09963a3f4f9fc4c98a7644c5be9ad70c3a6d645cec33b0c7a6941aecc6662c4d74ec6992f3126289a76af9fc5c9f88fb0e76898759febe4ed4f44d8a2babf15f98d54489af492db414693126ec317a5b48950b5e871b)
(br 137
(k 6 10 0x93a5a99166d70cd264c79684cabe66224ad939511335aa64a8a95aec313f196e646d733b899b09590fe7d2951231d2f1128fa7caf75af45751709d93abc8ba7da64b49bc9c5acfc61ccdaeb1)
(k 8 14 0x13546ca69333311a94a874b0af95d1c9d831ab4b3638bf2b4c74f93b0667f2554f272865293e2457e57cbcafa5a505339fa5e4cd5325b4725b2f0c7c08378fb4f668d75dcfe4613250d443c9434929ea8c54569332d2624ed5fca92d32b41d685dceefa505314a51b5d11a4c99952cd4574992353a2754254d2952d564eb72da35e369595325751113619384da7f1b1ae30cfe30eb72726294c7eba16e576522dd8f272a72b9a8b725ec74a493a5f1b0a163a5255c8eaa31e9abd1159188dafe7e1a49d0d3b10bd4595d4d4339911e4589d23c038113a5a8c422d0e6b94e9193843a8ebf2bca71a69f8f8494b5691869197ac4262a0a6c5ed0e3650ca1a76c334ca18b5a0a6a9b93866942b7282a6af45a94d48ac66634c69a6c69aae7f17)))))
(br 133
(br 119
(br 159
(k 7 10 0xb3ab96ec929ebd232b58c52c69726ebba0851adcb31593eaee9e3148ccd54f1d16654cbba78cfaec4c2f56653cb5136a75dcec5590a2ad2253d1d2fa296ce4dea29110e9bad4fe2fab0d5c86adc55d1c4491ea712aaccdd7623c91881a3881ab8bb47e6e7705ab2a1c58a9c62add46c3)
(k 8 15 0x64aac4eadc51d5651ef629eafaac9d18761b182d54f55b5c9d91d55adca098747b79292741a5865054a495353eaaeaebb0d74ac89d3d7653d1daba5c2ad86a313b1166126e7309d9dd74975b93b2f5670f1922cc3eaf4a195d4deda50ec6bb6b92f1415db5e9e167372d7350d7c09374b94f50d77418e8abb3ca4d3ca4aaab52aa33ede55ca75dd046499e504b55dd76771b24a274a0aecb325292aad921f55318192aad7a11f35898bb3251317a67a9467a6e764952314b291614a57653d164d5472161d2c29e58aec56addae19e58d3c9929e3a2148b26ea32969bab49ba5250d3745ac58715))
(br 117
(k 8 12 0x13316a4594f454d1aa7335daac11ea9ccd76b12a653e365264e1fe66bd0c316a528a55e9632915a5da3c589769d8fa7c9496a5ec3c4ce1a27ea65249f2944c9f445a565222d2f55894b5c9487f86c9c4b93b2f5982ee668ad3c92a529fc3cadaa64e94f86a4b274d88b0bb99d3c53c5ab5e924d64b271af0f2c225cbba7cbd1eb72be4d5154ec5dccd1ba788146e8e4a4bd87899d3c46c8f6b8bd3f92a30eb74913b259384cb0cb113561c6c5d9865e963292763ea7)
(k 8 17 0x48495a93271462456223d5ab488faaa962447dae90d4a5329992ba0cfca4ab233636224a32b48ea4e995067e23e673723a52e2a28d4b147379f89b4de660e68f06f3facca4a6c999b159a2e4f4f1662cd1e4752f0f22a9092911f379384cace1e55cbea6ea993b27089618c3a795b3f8fa7c4cd2b9b892d8c4de7e54e1f4f27e1659fcdd0f4cd659a23e9bb344661e9b26ea7a96764fca9c7ca795923e67378e89b27447d4ca9a525cd3b1f2aa53ea62e6872953b2b2e6b08671f4a7a94b9d6652296a7492e658533398a55a89adcd3e27e7723cb3a7cde4eb719e8f93747c87a6c87a3ea59d9332965bcdd1f8e848d3c94c7d3729230e6e7f129a49499ba564ea7)))
(br 134
(br 119
(k 8 13 0x11f2362cd3a22c8dafc29cf24cacd4a27689aecaeacd42cf28e8fa5e51e964ec67ca494a244de424dce24893351938a30d71f23e93aec9da3ea79f927099449271f5ab0c8e889aeeb64fc4e912bb8f84e93b2ae047d15590a9652226bb17727a3b2448e9648e5a48d2f9fadc7597624686a4a5e51d43123511519dd26e6545471d65fd24adaa343aa88b2464612a47b0e6e147619765457f27a5869dbd4b2a313060d23511d747618a8b0d0e50d9f270ca5d8bb3b951295131f28f2f9f93b19eadd0636b1)
(k 7 12 0x55cb296261ccc9694f30e6630e374727630ea2a48bb30e8217e2bece7714b5719a48e9eb70a55f9125469ea799866d06371f12d94a3632cc3141b6b356399c5c6697e5b9418d8a7b0c5bb366644d3b3365b3718634ccd5793b2ec95cdd6e47ca3ac62e23e5de669d25289136bb302aca9e51d339da3ab15f89727652b4c4ae762ee9eb716e4cd5f5f09989a9e30d23acd448eab2a7d0d9f3f))
(br 135
(br 119
(k 7 11 0x24e4ed5ec526226d3e4a53b49afc8ea764a454d3abf75a561254ebaca3a6cb313aa391adcadade59a8e8f8a705749abc57a6c49a8c98ace5262af42bc5bbace6276f33d8f34582248f57bad26262132af79a37294d92529d66c9136458d32bca3248af328d32ce6e2fd022cca7a4a21d16bf3253a315234795557636b1)
(br 155
(k 6 8 0x292bd17e4ee4e8717e5996210ac52b66232cb393a442f4bf8e93349d3ba6927aaa943f95953c5bd345fc953a0e6b72cd8acd)
(br 169
(k 6 8 0x2672d51ca792729e6656e8f2519a574bf9d97755e7ea3c7c2965251e674917e61d195b88e99ab714abf409274ed3b43)
(k 8 15 0x9524c996245a97e7b19a8d18a9f262b117e47cbf29d5e2fd9a4ed672665fd3c98ab24c6335b4d95c6694a27caf2957e14acb2675b1315bd3d3612ab127d4e3349da7f5d2d74d8f9cc2555e1a55909558cc5361a59a53ca5d343f9628cd7555529248f9324c58a29d625691f4654a19a659174cd7f3118a8e8cf589335fd0ec28116a19262d3d5e31349938c9254b12b469a966213246a4c4ca2a7f0d2c56692d2cf3351ede4b4539624cd47ba9473125299d26c28f24292a7e5767653c8bd554d13329f7b5b9a632e4f5d19d49ebb1f1d6ae89b11a58d3d5e1a75d18b4d5659b2517352d3351ebb1994866d0c2debb3bb784fe2e5954d99846d2d4e2e29dd75552c74d5969f3114d9395d596625754d99d0ec29d13f14f4f52e62267651a75d556931b))))
(br 155
(br 102
(k 6 9 0xbb294b2a5aad24eb324e972669f895102ad5d81ae7e47a658a52d2b2b34d267254eadc235564cd17528d31fd5a2eea7ccc98d3453667254eafc8f99e2ee422ecb793a5a9f)
(k 8 14 0xb72ac2dd4e1c5464f956bd25428d6e55a6499a3ea111b62859b3c3fa9e4ad6ab70e68c8b33fa9e4e8729652d579593545d3b476422b71d4c4adc5c28e9eaccae7e26495132cf25c4c91eb723e33d1f5e96a56a7c4292e3fa9e4e23c459462ed5ab70a5a2546bf0bb3bace1cea68ba9e6623c51afc2fcee8b966a78db0c2654628e9e49d2e24ec34fc4c6796f9d9332169e4fd33ac89f29c59a649994e8fac4a18e8b189867c6c33e973316256cfe62166cf25c9f1b28c8d94a8cb3fa9e4e9126a5954917e5dcd498d56365bca4a9e2256b4d252a8d54ceb0e5a92933cff35939274c53519e5ba9f1d57c545874919e8ea667e2fcb70bf5dcc49895393d341cd9e34d275388123cab5bc7666a5))
(br 139
(br 141
(k 4 5 0xaa986266bf9fcc426cc33357f4f)
(br 169
(k 6 9 0x50c57d1c49e8626355a3c544a69aa086cabe8f2d2872112e4c51f5b97e23ecb136a1d6d5f3f1475064a566323ae574b256ada3e137315b95f47d4e0af4e8b769cc4b3d657f33)
(k 8 15 0x53d3f4c4a195ba5896d2d3fa7d94c68a59a75252c81c0a6252d4a2fd9b4d13f5295a2556a47cfe4cd263254e1df4b58d74a194351d3fc08a52d461ac7322dca5a9ec36cd649685fac45a96255ca94f98ab21fd2152d549694729e4a2be3e8c94ba796351c8c8d92d66a44e8f4b4cc98cfe528f18a53d438aa424554fa58a6cc466d0e664b48aa7f254652b14762a2aa5a7f4fb78d94fefa50d4b14f8ccb475c84a5ccc566873f94aaca191f3167e4c44c57f335f55652c365d74124f3f23333b797d27e99d94a5a7f5d27e99d3493a435594a749fa9662862cc62a29b31998750ae4c94b574ab810f22bd327d1633118d4c8b5c0d642c64eae89fd2ce655a96521fd2b13ed917a365629725262a668b17e5894d62a45024b4a5c4c9fd3ca3a662c67f31478a3c9c65c54556633f2872129a2d35d98ccd3b61)))
(br 143
(k 8 12 0x15b24f4f15f93d04a094ea7ccc5d8d39392e32d6f3f135b2935506ba4edde33d2e53c58987492bb415396d504a0cc498d3ca4abb3b5fc6c9d915a884fcfe9a49d5d24ecda096515d9d9739fd447596daed0457a4e53cbf9f88b99d36de11957e9f3117f418da745f4cd9a94f0cd58efa696e73fb292129eb9cfe9a4d51b2f2266e73faeca45467e5458a4fc95e5d47298aec9c4bcfd1bb994d524bca4fb71768de5efa23c5b97f3346ebe47461abb1b0af5754e5bcce3215f99a36a71a63366653e7eb72668dd9cb6d1eb653d85266bf50c2ee67192bb7d27f7309798d7ee232cbb0bb93a7c4ba9c5d92e1f502948974eadd2b53)
(br 147
(br 83
(k 7 11 0x3bd3115e584e627d022bd3b4312275d3c51d31779292768611e9fb3262245de364b54ce9f9d2a66c9532764a54e3a52c5bd1ca1ccebb191b232462a044f9ce525cd1e53e364e9fc4a63225d5329aac94b292768614b29a4864d4cb3abb2951cb0cce6295)
(br 91
(k 7 9 0x53c51e564fe86a7899d3ea68115e5cd2e2ed3e4cc5ad0d0633caad0c46646526e74f4d88b59ca43169298a322675326694d24a3ae73128f19a788b59a3cb09554969e4ce325bca7e74a6a55194d93128e99d3d1e335665557d282ae89baadbc57d4e569d)
(k 8 12 0x30ca112ea510689ac452913599155be9f1b13f8988ba78b14c519526c24c6368f17630d662e69a943aab0d4a25c8b58ca48ca265994a1a55a2869b58a7426d622d68f54c4588952ca586117291163fa3c45a756630c7d0c33788f5249db99a62c52e9b2ba399024ea9576ef16f4788b1f43fa665244d3a54c8aa3c52a744d976225872977a7c908833bdb29996154535113a59338cd74a1943a5d348c94d52e9e12f4da1cb4286249a72a32d4a53eb222e63559491353c6c8ce51eeb61112ba91353f0e4a96f8cd4c98a662ee9f29479612df414c5292674d454afafa466a7250de29f6f9296a33cc94cd553aaf)))
(k 8 12 0x52d5f18b572af212b655d4b989319dc6c2bd0eaf915abcac98c8c5d8a5cae2a4ec59ec28f2629d136669652feee294a76196329998c517e8718a26e3357292a78d8872df2b48caba47150bf9d9150a5379476556e631b77d3c999214c6c24b4c3131999ecb19489ac4c89d3e36156af1865ac4d2377d1c4ba662832b226a7dbd3a574aea9f2b29ea1ccec22baa7cad339493122698d6c59d3e3612f6f2a2a3d4d6128e29f6f5f5564c53a2fb4f94caca7a631b2772377866ab2b9a972917da78b5b08ebb7a7498a8e2c55e51aaca7a76336fb230add04b2b0e622635759e9f1b15f48ece4c553ab959a389d13b61263535bccd7f3f))))))))))))
(br 142
(br 132
(br 94
(br 80
(br 68
(k 6 10 0x13f4f6b3b51595d90b1b67a81092b4a4a08569093799ea724e4ef22f6dace841a6f225e00adabbace449b8a99e83d1350235c528e61d5b48d2890b4c8db07ab6aeeb36127a4f4a2514d321)
(br 158
(k 7 12 0x4daec5191b5d91b4bc2ca5a6f2705a5e4fb408eb3caa42a9895d49b9a453a6559da8991a45a28c93952a7236bb40e045ba4e45e664dd272be4fc1d766787f2eccf27e176107da0ebb348d70e6930e693a9c938eabb4092728ca32111625cc242c639777b24e732d34f2a94f237372172745c93c7eda5ec732374f23e6d17661c48cb0fed7154269855341)
(k 8 14 0x48d61292b090b2988b20d3c759df2b177071475399f7f1b642e560d2bb8391c408923c9ec9ca9a4e49ca8a9baee0e1b707b09334e521286ace447dd869f79292aca72c0897a57495672231281236c36518e25cc716e4b92345936bb348b5d84746c3652929b9279ce84a225c4d23e4b98d6b09363956bb19e858ab2e55212655136499f5778da08c707b654c98495a3e679415643ba0fb531256c47c2e82acd84399a1b285ba5a057611e4de176111e814b8ab1fcbfa72a5954859b4d09e54675)))
(br 64
(br 160
(k 7 13 0x12746429e165dea46b9de49f8249f126063242cebb6b646b8a921447aeef612753976ef1fcbf18f1f3993745d1f6591b11b6da9c47aee9f3d1363bc7f49832a6d761fc9b32ca1d3c378fe5b9cd4e610ab176a7308eb368b0cf50a2ec5192e4114647964c69de7d2a830aec759af7322ecb1ded926e77e044792e51c7eda42e3275)
(k 8 15 0x1569b8efa989dc6c39aacc72326b957530b7a9cdd4e46db22a6ef2d2a5cfd773d26e35ea6184a91470b18f475390742cc348db23bc91cfd774d1f645d379e8eb6c9373bcfb5dd647da9a54e8e2a48d9d6472f36522e7324ecb0da899e92f45cbca9b3349854bbc77d7c53a3c479df4d26e7788f5bd16165bd472975f2b72f26e4bdf68393393d3495a6e3ee4ea5d647794fbc84d42eca24c9b3090b51d123bca51967b455dd843bd4321e9d9379fc2c24ede3ad52a5ccc4de16bb1dea1b669a3bcfb0bbb28971fc77aeef22ecef44c7c36ade936f250eca35cab44c2c99965d4907bcb668a2ecfb246d9acdc44ce8e42d762250b08f5baec8593b18647bd90ba790b3989bced536586d18512a79e95f43ceb41c5cac34325efba697942cb7a9c8594bc4aee8b21))
(k 8 12 0x16b23444a4c26e79a48579467a2269ba10b93ea7aa6e2429ccfa38de4cd264dd6e9910a5a4a50fba110b715c86114646853a5cfa6254a210e6585464f94a51216a6dc4f2177792365588f2ad4b3d534269893ed14d26749bdc4858726856d2897942cd33d13dd0ae242cd34d21650d0b34d15132110a23485092a2a94d25c8650fec524ea5cf53223432b14314d89950b3d5484b89f42885469a4b5ae417d2e4590a195b22167a990fa21c91a2c992158a2365ca167aa92090b19ea527a85234b6ae6422469b16e692e42adb28d1b225ca75ca1459a462e5261d6735ba641066321cfa1fca746aa4c341)))
(br 97
(k 8 11 0x1e45d071578a33aa24409f64de1648485d049c91ba09c58a8d1de1cd4e1cc67c6d1a910e24690b3ed020e64f9c48d922752358a951b2a28ef12685b36c229ad72177116ecd408fb42c53cf45b9f62ddd62addec5137859d6d9a0853b15229913649826d041c9850a3651f1de4da4d2224c51839308e2851f61dc9377a44ea55d3b3334d5141dc65a6865a2dc44ad7349917428bb9dd841b49a6c8d947d0b41408a2dc49d96b498d742d843b9265ad0b414cae419f3d4c849927d0ae28926e36572799090b23e6791f9c83bc7e8b710924ac4bed4ea2ed0b9ed04e23bcbb15922e9dcf50aa73645f9379e8efb88539d4d92a73da0c7d025bd4517f4923f7114e7d92785d847791785c8522a5)
(br 91
(br 139
(k 8 13 0xeb21a365734d0f22e533610cb9b86d2a453aa6a59e8a927ad9ac8cb42cb6ccc99d66e232c34d7293b0a04365322547591e9911ea92e4c2184754f4c53891f19a9329cb6972d940d048591a1b33d528a74ac840a52687f42c973aa048f9a483a669a1d533266b6b6682126699c87d31c40a9439a34639348598e51d2e752866465715ac96924c399fc69216990fe27d0f47ce636d8e42d2e7511f0423ca9da667a967aa1)
(k 8 15 0x18c7521d1528e5490747d4abb20e41d1f50a9c38b1423d4a5155234d3236d4b11a529572b1773b0ea5591a4cc8d4228422d572b7794518e9ba861ecf09ba3c4cae69a0eea92e68a54d3705c99b4f1567726e9a266b21a6992e68b71409891f44799649a644f52634e762659681b08c5334a92e4335454c88f5485d5c9849d8e6295722951e711b247d0e1dc9f952cb3669ab88d39da06821ae812346ca9233e7665a9495908d721c994ec4c8d22ed3b40cdc9583ab5ea6a28a7899a4aa695b4c43b2e6e731413a932b90d90773f92e75a6839b4c974c90e1fd9e8f176778a59b8a99faad430b))
(br 103
(k 8 12 0x289e44f9566922459a825c4288e34162a344f95e23d1b0e6b33a887d251a910f23e9531de83d14e232caf488b3504cba7e9146aa4598aa1ecaf3691b2acfa23631cdb8387f85aec379269ba1a63acc698a377a16ab3a89325626e1e36e16b3166af46a845494724ec22ac91a16b32bd422cc5990b9f8f247dc4548f247d85221170b41c85a0e5652310e04629df3f156539668fa0a642cc85cf4d2135524c877a161df3d28849514426913b42d7657a242fe361de73599e6421de9b9078daec8da6e77a1eb3156af5090f1078d91b484e6bb236214e647acc83abce246c918d38d91e3bd56bf21e9b9de42e36b32bd22a5)
(k 8 12 0x1d45f8bf48a7c23522a71533887329a8ba3e824891a47ca69269daed02a9083538853d89118442a9c48a6d262bc914f849c8442d84498c54fa44ea14f57085b2917aba776109fde69a47e8a4cecb711179ed0502b924e579662153d0d353926755c8951a68da4e47e16755da842449309740a9d7e10a40a9c8fafd7214290a8e4ee7b07102a0c7d0b20f1b5da945093d51cabb1451d72a74560e2ecc5142d731c54afe367d8b929ca0b162e3acb91416caec6594229e75254a95d8632debb1328f5cb5c5093e4b941628d75cc5e16ab)))))
(br 125
(br 97
(br 141
(k 5 7 0x5f4bc529fc8aa3c97a8e22e7f23ca3a7b2f93a9c969491dcbdaf88929d1e22493aee9ec7)
(br 137
(k 5 7 0x51ca3aec779a69f1178fa5c94a2e55e3e3154597a6eaf10a608993f91f4a51226d76c7)
(k 8 13 0x3ad572b6c511a5e92729073698eb11f574b81fd1e52cf44497b3ad6257d4b295788563ce41613055e899483fd1c94a762f51f3d53857a3ca1ca5632715e8f92711eadcf54e287294985ca5caf628b725c8f11f2708f57ce5634b097ad8b923e3e36c4d89758adc2de9e9314b58d6652314a729e47ac68f2d18e918d3276c70b7a791e4fa5c1fd56326522353547abe2e1fc8bbbc2165691a76c7a396d4d4d350c4f8c957c5c51a5a2c55eef1611365a525573b9962555eb79b89130429ede8f1125267b37162a4d4ca7ae63e2bd354a4648bb6095758d24c09621158359143a78851de921dc85ab88f5788f65d864f1526e8b8ef2ae423045ba5c9da3e9f15b479724f6525ed499ba9e4e4a45b91f274dd1fa58bb17737093a59a6604c15d852a7d2f1f11f1dd6e1a75f53c9e8b0b)))
(br 94
(br 141
(k 6 9 0xa925c9b9bc4bcbc57d5691b1c47a5e499474bd4ecb1237b89b146ab24dde41c28556efa78ab26c4da1d1e21ca797aec97843a4dde26e1e43d4eb3)
(br 137
(k 6 8 0xb129657d834d2e260d1456e6a4b69a26ec5a2c8454937313022a54243d4b58a624cc9b60d644d4a3aedee266bb779574cd5e2ed8f61)
(br 139
(k 7 10 0x9b58c9eda41848549a1f570c7ad8af8f94d24deea38c708149906b726e532d106798c5a1c9c6d9815647bd8447a53415b8a54dd53658a763d2c9a9537b89724d8a42cf713655b167a53c9ba8652e7b61112399062dd26a1d365321)
(k 8 13 0x40a426118e75041a5cc0a6d020fa9727c40a6e42c50e6638732be7a205314da9c16f6f5c83e90eb726e521968118b21a2840952b736ea6931b6206d24a6b229e42891b657ac4265163dd2e24d5225d666d9273bc4b946f71523990f49d2ecb146db2569b9414a5de5063e47e4ebb3e8a7aec4a666102bba2bbc515b659c3c94c9d363bcb4a8425c8f40d847b92f212ae93a3f415290f10f4bd147bc8465c9ca7a4227e4ebb43c2c4391e47d4e3dc30a5c49862d04cb451163dec225ea643cb0d94b2cf68a8118b371168f5b850d2eeb5584baac55add5e51c5bcbc97a5aab13651ec28f24623d4657e87370893284f9f55610eb3d3ca3cbd1f4087d2469b47d157618c5194fb289fadb145392f3d47c4d93e5589b91aed8f07))))
(br 109
(k 8 14 0x42c3fabc7d21c5090e24d5e23f0726d1e23e9cc1c9b53ae485a5eb30fe2dc58c9d3e1370f4cc46a8d1e1f48ba6c83a452e4a48f22e9322a939fc93a255ec108b4d90f28d0e09a5ba3f2716e5949a52537516d651e262e6530f4f8771cc83a4c854b88b26c872454ec512e2bd82234732055242d42224a752b2c26e1e9390743843a2e9b4d51e4a52747ca1a4f155791753b2426d72519175588128cab137153a88524ea3c551f3f88baaca1abd1226c8fc1c64c5d4ec7)
(br 133
(k 8 14 0x49a9c53ae487b2c3e90e27d2652aec53acc6087f122cb5987794e47d7c7b94f295db24a789b498cd3b9219d8a5658549f450a6ca524287a989d927d6934a4a3f6b29a596c24869279295723144c98224d364ed4a49d0f43a04584f2596d652ae68a1dc659a67d142870bb40a9434a3e50ae66e47c29d267926420d2e519327d126a4a6c87196a5948a12648732cc91264db051eb723e51992608733056629c9da931552c87923274cda60c6c95dac42af4f658c15b8cb4b89f5194f2de6653c9f2aeef2af370fe47c1d76ab)
(br 100
(br 101
(k 5 8 0x2ecaf14e29d3e4996f0f26e9da5255c5443a4e8792f53c6c4694e608af428af2dd163152317)
(k 8 13 0xc508944d0a55d22ef142428ef9dc5c4391f0720e9f09b8b93b9ba8a3148926d439484dc5d1e55c8349c9ea52a1ce4515264eea70f22e4c545a9890bdcb0d153355e771377abc559264793e4dd5e2bc4294212943a15271b2a6a38c59dc3ddeb315646a6a1dd0745cab27d4e26c4da2e4fabc40a2e4fa9c9d8694da6aab4484294348e2a94aaca1a7c48d338ad1cab95f173fb1c459264ed431276f308a72659a93860916f731e9615631d4cad93da9a0d4321e308f74f6962bc8b9ca4e2e2bcab08f49baca5b1e0e146b92bc40942eb132284fec78aadc47d3e5352f28f29499475590e1ee8507f55a847ba4e364d44fd1c5bcdc43c9c54ebf1f8a88f8634f88f49d7c5ce428d895214932bcadd2672abaaca4aae49d3447d0a578ab49a1e0ebb))
(k 8 14 0x2944f926a70a74a48f25d26b914a438975cac4514ab266b12358a4a447932b969abc2054e609293155e55b2c49a2699a6e46e5e515158fa4e2e440aac60a4ca583aec9e91b628b123e1e43e5e2c64eb317653e3e4a48f938cd15eb119a7f29c4da8a4a5722a53347a4c26d8252d622e6c226c9340b161e23cc1172a9c7c8f99b5b4f428d722ed02c5838499418f893a3ae443a761fe8e9ea3e81139578934392d5c94b2925a23e3e204ab1417ba3d2653b343dceb458952ad5e54d43132934bb149588f2e52b11e9b49896d4c539564f51e937589326c57aade6c111f409219486524d1e55b2c23ea13f8a13149cc7ec6284c127657b16a61ac7fa1b1e2eb7))))))
(br 131
(br 160
(br 100
(k 7 12 0xa9e145dae45ea048d07d7791aa118e3bd568507119e75a84fa46d0b378bb538859d6bb12dadb3c77d1c91c7cc38d17617769177395083ece4858a18dda49a2ec5daeac730296bac2ee378d302a1aeb5730de4758615d849a76ab4295e2e546c515e14257bac5dd5cc236cc12bc67a8cde53ac455d81296423de962ed439398153d494ee373d)
(br 103
(k 7 13 0x18447af45191aa930238a64558ab5b8559a43f906755da842f54258952364a90a74c877588df021428b21450aa4c60eaa12c4549628b0ea50d7a7d5d8bb26445ac51e9b2362ed522f4b750932106bb28d62d716e163ad26858c6c39c9cc646cb143473c0858aa51e28c4aac5768729656d4b698a9958bd5dabc2ee8a3dd0d9b89b09245aecbf11651ac6361c4b1136773989b2dcbf116b1478b72bd56a5)
(br 109
(k 8 12 0x52c5da8463d23a7af45e92327d0ea6d5c2e25e9371a2f6f229d63491524fd5315261c68bd28aa9aa4a9a944ee8a30a86f23aca5146b9588abae4c72d2abd14b9d4d8b1f24242d3f0fa30aef1a287b31ec9f9845c8a1a2a7f1f1a70bbc845c7c9aaed621857d23e4794396a2c40a3eb723e50e5b6727f3b62d6c25d7a314b15591f0bdbc8bd30aecc197ac53e8c52c62e18b7d17ab753d1c5e94fab8b929e4e1cc63943aba774f8d91f53e973d)
(br 94
(k 8 14 0x3dcef1ef9114f3927c28cfa4fd36136f32172b48c37aadee4fd397793f05f40d15370de3faadd6b71ee8d8814dc40aadd61f51f4f5e6bf11e558b72668a4d449962ab758ab95abc9b84a3dd82102eb2469bbceee3be8646c9b91ef3458f309ba2a051b126ab117373088f1e74f27c79ce54ebb08f117458594325e3654d0b2c55648d4322d76d718a53a3e9595b4f63626ca12ae4648c8527691a8491a0576c7)
(k 8 12 0x1694b98ad312e3d9262550e45aeca594b525a63bd8a24ca7a7ed35d9374ec7baed82ab14e588932657225ac52b6c1558b11d6c5578b93148b1b2a714228ca13e916932ce9f8d945ac49fa5a9eaad7627c49b04b923ea925ab15fbccc69624ed7e5158a26e9f93fa9de49593f479724fe6f6f6c8d3136c51b22e58a7d26e9929eb612b4518262a1c47abca2a7eb98f847d2e7a48d2b1331f4ecb994a5096fa4c8467d3ea7a3f4b29e958bb9b937184d9508a53ce3e26ed33069228e773f242a2932304d78f847b4d4234cd7a48d79dc9e1618a69ce434db32118a8fcfc8fcb62eb7)))))
(br 167
(br 176
(k 7 12 0x56ca3a164854b8993952de654e3628f4549d1bc7af489a968d843bce2a18967c4d4b3cdee19f1316ef318a60d2edbadcb4a1877d166e978b114b62dac89a368f31a2c68a63aee5b650d3859e667c859a71bd19474b5354d90b49c85b6eb7492168b9274dde626f6526a4bd6db7570f35955b9695b51e7251eeb3b)
(br 144
(k 6 10 0x48d491a691adc5d98ec91175585bc8d1634d4ecf21648d8e42dae1171b67af49aa8655d0b67828d7a49b14cf11e11d1653aeeb616ba5d5cc4d267a26abb45c5da9e8edb)
(br 184
(k 7 14 0xdb2def311bb2a3ed31728dd8c69a369f96f9ba5f450c75be7e4f53b87937a2d3443e7b190de6d8a936c8daf5162ec799a6b728abd3e8bb3cc9eb6c6dadca2af5422c6afa6e69543c28b78695bb6a7bb12362f5168b94f795886cbccdb60ce4c489fade16678b96d89fe345dd947527254cf57a1bcbd172a717252a2d6236c47b3d221e70b27adb60d24878b79f9395e95bb99434ff1e4dd39ab93f4569359)
(br 200
(k 7 11 0x51d2f1e68d8af2954e514d94c896cd5174917a25d8e36ca22f4f3348a764ce496ad24567233db35911b3f88b46d4644db23ccdba29796c4a3cb4a9cfd2fb48ab3250b5e4b4a66b236d0b17a67a2c85a6692b10f3516724e6d23ccdb12d9fec6b23ccdba4b045599251d2fb48a3dbc97ec48598e99ac8db42e9291)
(k 8 13 0x27a79879cf71264da4b98db1b669c491b64d242056e7b98e6b8bb49db7592366d8b736d4e2dd324ecbd26acf36d164fc5dcb46d9e73d21745b48bead33f2e72743c6dcb6b246cd31e6699b68b1b6a79cac4cc9b123f2db48f336e721b2f336e9236cf30bb799b67dac95b5cd1b29aa3a5e9ee34679931518e8dcb48da1ea68bd1d65a2a5179eda48d96e2dd4777a4e5f5539a8ab36c8badda73933ab2885da48a6756525b49273853e9274b496b66f359508db34c679b6a723693a5a8b226a4afaba8a32f669b646dd5ef3392366d9a642cdb23d4e4dc5ece48dcf52d4591b4b62f692da9a90f9e93d22f2dbcd6563a1)))))
(br 76
(k 8 14 0xc2c512d40b3423d3d5b97258b4c75aac69abc6997158462ac44fda6a15bc2c4991626ceb5b95e1858ebd18e4d4b7314a4c5556c91e65e879cf63242cbdac8ab2bd22514e8d249383a4df4b595088ad6485915aca8491b892d15e9117a3a875acad2a1c88b72f49aec4b7e446b8b6e048f6797b491a618b454b44dc9d9e5ed65622dcf32f46793b5b8b75e9842f61623d9e4f62aa119e57a442bd9e5eac6c3791a6798d316ef3508b734d0233d0b48869c2d6246cd30d385a36a116e42da68119e911a63aac6f234ceb08f69c2ed6a70c0add021d5351a73d508f3488b933cbd589698c93f4b4abdc485a2a96a8464a445b8cf96ac6b252d3714d67cb49ec56c317)
(br 83
(br 139
(k 6 13 0x1532a639adc9ca9657bcc9fa970b23e4e58e20e7e50c934bb6c484912a4a16d94a558db588ab54d9e4853f85846b64930fe9c881294e6a15bb4c50e6a9694b3242e5a7699e8b126ebd326731b)
(br 181
(k 7 11 0x1534f43ad02c1182b90a14f95652aec9e87724ec22ae3222eb2c512642a3ebf156498812acbf2bde6276815d8938daf43092224e9faeeb6564b18a92f174b0d945ea2463a7e7a16ed313e9354c75d0e8e54d498fb6c5f53b6d8db8db242f67e49d3f5b839a7d3f47d7629258cfda70b)
(br 188
(k 8 14 0xb7234752f45db245c90e1cc249f479a148952839ac2795a4611b7393a88f31d1a46cab64a842f4db3c8bd44839156bd308af1cc04e246d97b7150c849d8bd9e8db3243eaf6d24b6b2276771b6932141d73ba293d938f396af6c24fd374f4a6a5a2f66b61302549b359509452a6e22e4a127e31c6144af642811b636cc53a91a0badb2ad0236d4a36d92912b642cdb4b88f46d52514e6277454d45ec9c7b99f2db0887cdd354b4699b727ac8db1ee93a346d19e75a48268723acc250a346d077249d475a2672b1)
(k 7 14 0xa4b049d8a2a04a122e3c9ca5e51677634848fab74d10a6c8a1adcdc5da6e4dcab7589b8d8eb9daf49b94a284b16989b294938db3c9d99ec912258450b3eca27743243498a9578f9632a7374fc47f07274eeb6284b927e9b14240a942ea467adb17d9ea6e55e424f5371a73fb494516f3f8c89ba7ea127e8524eb30b))))
(br 139
(k 8 14 0x18b3d0db9ecfc63cb44999e56c316b6afaaf6d27f759a8c72bcbd3646d9a7579e92d216b927ac70eb9ed4e9b2128eab91f51c5ce2a9dd2ca5d5e6a3cc558cf8da4c36696abb4e7a3648fcb52126e42d6234db33fa6da45e58a3cdb21a65cadc6cc86e21e6d90b755b158234c3aca55bb64638ab69b3d425953d2daa92d289284a9a34758ebd08b2bacd9c0aae6128ea1947afaae51d3bd094344f224dee3790b7a9abe2aeafb158ce42f5d6172db302b78a8af48426d8e4355ea118e57a459e214a925aaf09355c844990a5c8975b8db5493e810f355b044fa458a55caf26f4b11ba3a86a594babce469aaf2d58d84c0aa631e864f68e5cd3719e6ca8457b06726050b216450cf9c9f6964e48a99e6cd2d4d1d747969575c4b4a2a3adb2a122a910f3629b2c126e969714dc521cd2dbcac67f59)
(k 7 12 0x47cd9136c5172af18aab0b96cb4cafa6e579373f8ab47a3ebb1375d96226ed95bc2c969199d93bad9590ff498a97f859574ee7a4b63edb28a536d24f4bbac91b5149e9c6e224ef726a626b6c51d73d42c4d95ebb908f71bc7ba3cb8a1627d772110228986c21370b47d8231d0b47d4236d62bd))))))
(br 133
(br 119
(br 97
(k 7 12 0x13b12a28e7727aa0a16ae255260eeb9a4aeca4a8cb7a6e23cb929f65428bb2b329176b911ea7d5c3092365498a7136bb10aa35e96f434b99dccc99a6ea48a3428b928d2715226a484f9da3e0a29dac526136812c57a27c90a94b13348b7596f594a0af45bcee662331f14a93524588e6bd51d14b88bb2e45da8c5ae52a0a16ae244bb5c4a6d063e29e9111ebba488516e53aee7621447aed7b3f)
(br 93
(k 8 14 0x4ad4317ab88895096f0c29b5893b232b8d16ae54d498dc94a4a424ed43ab8b19f93d48636287452531b1431516e64c851646d459294528b71156afc84fb4f2a6a3973146b0cdc5d6a6b1cac5895355d1c5855358d6e7990d4deaf3ba28b9d3cb9cdc9bd7c6698b53f565265253e87578d90d4f48dd3c2de9e256af434ac1855747908b12acc914f525365c9845e91fc88bd39953949f67f410cfb989baf867a9eafaf4afa76b16b9412f4c92832950eae0e6a19b89dac4b0af68e2f4506c39b29ab3aae9fa0c5bec2284a5a291e4ee5373143375bccc6489da87615c4419dd1f27e854093b192891dd4228f4510b1b1433329f3fa08c928642a7)
(br 89
(k 7 12 0x284914645ecf48d9436b1618d8c9b5a2c50d268c91bb5a9c28d623263628521ab8d9122b1645614c8a92154e276949699ea8b1b0935b9930f16250ac25ce435745d3c4a5698d8b1246ae184912868b2526e4b9814def61274fba9372a6d227d4726eba93ddb89bc099b1bab93d53d4728757908a1294a9a28991929b19b4f4667f411325894a428c9106b7498d92167629ecf508a32157b33)
(k 8 12 0x40a5c5152e930811071b54941429534ba6c4f92e5cac45184ba369b26647a2c32a8d6214a8ca8c6491b91a6d7acf1579e94353a4a302851629727ea9a0925244a091e85282976489bd044bd5ca0d153f5e94114b1b0858daf5ae09142c6d3f122b13159eab1324d9421324dced1f0e2398a73ca4d9a484b7d1430899294e70f09b4ec93b789366ccca1a6f15458a54fc24d02cd17214ebd408932049fd04e2908d9509cc9b94315518930b19b8d79ec3ca09412f5d64961f454542e94523d0235ec2589734ee823ad43332e25096219aa3a0cfd521619b8bd9ea870f142a093750e9f4529250c54a1a9245c8d4994321163a7919a0cfd2eb7))))
(br 123
(br 91
(k 8 13 0x13d1364fc941853da0860d2ca2d1e4a4953d99dcc4989347a7e59a9c8ca7e4fca99ea4a4fe92cb099a48b12864a4d53d5244f8d947c95361fd3f6588f27d3f53d6c26db22ad294cd9e2848332ccf3f8b3afe9da93414ce7f2b116296879cee60e6bdb1946454bb276cd2525f43d2699852b644b94abd2664da4c92a8566484a0ae34512f61659894341ce977315249a054e22c931827d09722ce60ed17498bd59a669b16649a1c9ea951f4f)
(br 93
(k 7 11 0x324a511eab292b11495e8cf508bd909f450b662ac8e20d923d89ed5c4ddd45092b2126e50d14c233ccb11e65cdc4dd7a67d3c4399f2b3ed0435c3bcdd2ba0847a845091f4513759d5cabc869e8b14f26e1f69e8f5e83aa859e2f53e23c47a043aa855657c9b282612ae6f22d63251925dd4a5dc6f5585f1e66faf8bd478b3143374f8a354e7ea7)
(br 101
(k 8 14 0x23cafa4c4ca6a56552cf0934292b29b333f88ad644ccd59e4ed592db47af94910a488de3fb3447a429728256666a92c315a7917524668fa53cdf412668b9334092ba0d6499a8335283479faac48a42506be2a51e50497a7981253419f87329d66a50b325c4d62eab12639a9d221224baac44a9cfa242852cd4ac912639937938935189eca4c0a6e93d0549327614285345c518d6429f48da4d2e2aca4c6c89cdc99d4d52bd)
(k 8 14 0x1354cc4fd375b27ea713f3b8b1304c94794f3713b09147d3cc555891548a32369b5e91314a43a3c9d92528349ad9352969e5ce569b58b3c43c5088f4cd4e4fa2c516669b08b4793eab21e4788b4fa4d7a2044ba4ca0a9e4f94f47aad7226c4d89f29d26c113655af495ae562d70fe67867a1642486eaa281a59e9115249ac4a111f6b17148ac34f19e4b94654d053253ccf0fe679846c91e99998c12c450aac38b3c235424514260a3223c7fa098433d2233d6224e8250a664a12248c5ea9682142a5998912864acf0ae439ae1433710aab67d3c92a9e99c3c5e942295565c9fc26db2136cf3b90a5ea3d162acbd1825c8935ebcc5cb5d4eb3))))
(br 117
(k 8 12 0x282bb14243d36bd1365dac45e976ab1b6304db6ba3c1bd5647c8fa82bd6b84cb5c5eace1e9713d8b8a29415154a5eb0cdb282284ee47aee3e0aba2af5ae9f11eaf88517a7f27c6067b3fad97f1433f9b88f1629f17b5f6b8a9a8659af449ac61e26e506928526e772844493ebd9389f8c3a5cdca09824f57b58ca42f6e24a5825096236d19a0d163ea72922cca19b89b524a39dca16ba8627ad71025268b5b0735097b284ee2854f3724a4cd0e1e28493a32d71499b9dc9b8d993dfc6b96653c3cfe297570e70f27a4dc5c86a4a5167b274f860cdca09949994b1926c4cd246b9021fd66771323062e87a4ca0a7a585171a73d132779ba851e186b8a3216699a867b3726f5b50e7eb7)
(br 83
(k 7 10 0x11b4a4526522dd4f9e8cb61ca5d3e7632e670f1a6a591b6190f5bc5c4092e2a6aea59358d94b0faa99984fb2c48b3c40ade8b370fe5c8bda295992860d9ccb23694d3e92515590a7532aeaccd42e6af499bc9cb48a925ca0aee8a514298d33bd064f1f)
(k 8 12 0x26ca908dbe9bc588adc6c7630ce6a513f2968a5166f35162619421ce83592fa4882eac6b249d379a8c349d33528c587a3c479275893f5284dd573f49d964fda6294994945ed059e87a5c176b25166a5287713f4bb2c90b4e2e17acb2ce1e186a794fa0cfc438c332ece5ce6e4a6af452a6a297da48b994c9e3e9f2965067e52ca1ccd3f8b8b34cca49964f56647d3c4099a58573438794f29253c94cae833f102608c35896755e83458f8772deaba97712d3531434917130d41a798130e7a504c395cfcb88cbb098234e8253d4958d1430ca13b86b658d92851f339b96129292accb9c7ca2aa72b08fdcd57a09533069223eb2b0d3c53e825ce9232d49196a1ac93b14acb29ebd302a1b0cde4eb7)))))
(br 134
(br 121
(k 8 12 0xb714159b34a08a9bc8b73a92fb2b2c9b937bcaca3a8a5448b758afca4aae4652b095c08c358d068a5943f8ea30d63415267e304a112e608a361ac6731f26e2c4a527357081a094358d14588b72c6833f8f9412dc9bb0c7bc949ba9eb6bb1324e521529522dca70c2d0d04d082d2ee369fd3d4228b253634f18739272abd6453d84a2d0562cf0c24c92145c53976815296f52cbd9de33eaf390a32bd864ccfd6215758ce5215c91725e9fd0ca7a97190fa58957408f747d1ab760ca45c67257d4da099f464c328261c7d5e504611d45059a2454b794a5965c54d15f3be9b6116250d8329b28a58ef6717ef70eab28bf58adc4e6bea0a9e7624258ce4bcd356130a5859758f1aa6d06af33)
(k 8 13 0x25c566571912965a3421d9727242266c24945993989a569dd3c9c95293ccd422673949d5f5895f2a450cac8dcecb690a668a554cce82cf1362a44c95341285963055632c5d9973b1973364941167331773b67adc90a9a2a6c22641a566a52a6820ce46d365054abb087a78614dacd4228cbe942ac8a3a3a469b0a38da1c50a95621739dabc89a36244a12be66b313333e26918938da6c286364bd1f999252677346537237419daec90a7244e762ed5b8da46ab6488fa5ebb1d652ccc90c8d6e23e811468fa445793b15f6144844ced2a48b24586669914d27741999412467e29c8cc7e8a4849193a948f93b5d9214e526b92522467e6068a4ecbb0d38fa4d491338babe7247ca1a76af93ac586ef))
(br 135
(br 119
(k 7 11 0x10ea71365293d4cae4538a35cac4b088b6289d936935cabc5399a29d2562acc2c62e2e4fa1dc8522a4ba4d4ebf06945894a4d9a1475b0e657cec40a2d8a4cd7e31421a2c49a6ca3aa6eb8badc4a55e5b9452dc4953b57c4d262374f4948d9612c67733598578af99a4c45ac4a74db249ead248eb253d194a45ba523ceb281b889b2de51ccc79d3c59a9e622a4af28d622a542bd)
(br 121
(br 167
(k 8 12 0x515655a4c4a374926e53d64a2aca5bcd9a48b336eb2b12525c937b48d946e92206b25ec6cd245ed17595897b1729bd2434ea75950e84335724dd53a694ba298923f45949658c93745429d72a11b2c1132b1a499d5cd49acdc494a924fd452e529b98a6c7d022e5296c9138de4460a9666989a48cdb28cda694bac8a78d8ada3ca72769b11ed316ebf36c45acd72232d92b6b2b1453b4e6f3113b9b9434dd3b4093bc49338d8c6a2b7119a65963aba777b59e6361)
(br 153
(k 6 10 0x2a77111b52e7a4de9a4668b690a1a966e4fc9b5ccc4b2ca42dca9a9eb6516ce2fc9eade6e2e687592329e8cb9b9654b68761)
(k 8 13 0x11f23caf0b947e863166eb72525eb2c65b4c27ebf988579975b18a58afe7a2dcd3314b19b8bf4dc57ae687172d25e8c518b71408ada5373252bf2869b988b32e522091a49849ea928b5893754d43251439e8949694f6e2b740865236b32e4af4893d05a5cd245b973595095923cb9a6e7727e9da869b2241d7022cef28bcf5625153d45ca1a6f6bb0a64a2894d6ccb236bfa487354c8c9a6852cea92936f49e6e585372e68616e46d4b5fcf43996f4314d52d6f378b8bd1637d142b72b68fa86930a9cdd6e2f596314bd5fa044093d588b148d66f2286d3161a194b465619badc2de6e94943a2b2c2158a316524dd538fafed64dc5cdc44093d4ca445b8af5f9124dac454eb2a12524dcc64aa7)))
(k 7 9 0x15f31cc51971918a549628b94546c8dc8e4a142cd16662a14599974b14aa999b3c6794f24b5f468a362a3232ca5548cf25325242609174cd433d24749183194daf45396629ea2ac34b1173b65898d845eace6649646b7)))
(br 137
(br 121
(k 8 14 0x2bc5eacca1bbca1c7c4fd4b558f7272c51de39d4c62a87291b68f2e55f172c65f67e56e36253710d29115eb1a28a957d3f45e972511b9f94b9b85dd5dde4bc8f57894d2c57cfe2e4fd452d7578fb0ca2afaa58af2e4a5949378c8a5236d25a559408cd29aacdc5223dd1f27d820cf3bf425f6e33919e7bd65421de8b15ec35892926a2a58965966f717a3eb3ec34f18694865aad023234546462b0233d15b8d652219759508a2974a595359588a5b2d15236cf4a6c299)
(br 94
(k 7 12 0x53d6d1de99a2e45ac499b0477935448c74da844098319139206e257d82156ef0bba2d7d632900254ae25154f4cc57c5c6ba648b5894745c92a9e7d609174cda927299dcc99cad4f50d644da2e9996f5349acdcbddcd5fa7c84af890ce48cd5c75d2e2e57cb1aa54b9983f95261136a10cab14c96d3bc99aa4a2c643f9533712e549455dd7c54d2e9f61)
(k 8 13 0x27c4eddeaf2cc55b1ccb1571de935789cd5c3bed64eeae47abcc75588caad971718e185225094b3bd35b0a646393b4993557d57331769da2e2852d4ed572ae60c6465b1462a7735558ab2d6af2cca5cd48d15660c65274f28a18522515621625099ca59ec8f14254b2c65a6c55a4e2e3354718a58ce4a6ac2509634b1428d94db094d9baa6662e2a928a9d94b57ac4cbae6a1928bb16649559b8a442ae722ad37aca849688d9bd179ca522848facac42acc537a2f211925d962578a12a596244c92c6ca46ca99dd869ecf)))
(br 138
(k 7 10 0x27acb27e9eafc59a2c9aa929ea9c65a645f9494bd2b559334f12bb588fa069e314bf11eeb16395aac286a6cb8badc6399657cb745d162568d9bc59a2e9e24f3b26b1b538914cb2454d564f49ea6f794c97d2934724c8dd2c5d89951937a9cac8dbcc499e651cee9ecf)
(k 8 16 0x4ae5224d1e5eabca9ac21cc93958a9cf54eb708b0e6a70cd45d3c35cad6e56d1b52c42a9683252932967b5fbcc15e8f266a6296c20ba1ad3b4098e4f481267312852147d4c54d84668614cca56e1cd1b15f2915e608975bd4d9246c47d4d296793d2567d2a68726649a957acb2b65e8b731d29658b10c749af63612e5789747adc42a524f52b5cafde69b1de272bf7994115f4b6593b46c8314b658c98da4c2dd9617aef8dd4c489214d8bd46d7e53ccc4fcaf6593f2deb6214915fbce7a1574fd5b5fbcc9a9931b2e6a999e2056e64b2e6220d6325e9fbcc75996939294b12624d9f1b2ae48a960fe8f26d6e4b55727a915fbce9e2fc4f5e65a477dcd194997d466a75710e5054da994d3cd5349cb44dac6106b75796397a9e2a53553d7f4b17e2fd2957cce56ab)))))))))
(br 148
(br 128
(br 133
(br 162
(k 8 13 0xc31366d22447d9a34d5a950cd3ad6e9d23e2ec7962893b0c611a73556893b153a8119e5b830d6eb5308c315d6ba4e176aab73c8cf2746bad475a4ec5c0a641a59e33d024498523eaba5f7d0cf34e4467d24206af79908679c73222c2edaec31865d8bb3987740b3c9392e33ce61a4cb408994eadcf230c55a246b9961d13b67912551ae53d9e71c0a948fa6a16a55315351ae4d67630ca78f927620649333a1359d0cc7f32224c31865516a619c438b170224d82b1)
(br 174
(k 8 13 0x176bd17a4e88b2149d24ec44d95a35d3a611aec114d4e927569e4588d73ad6e55e363ac4e9574de9ed79989db5c4daccad2c61e2dc24d2a29d12b12368d2ae5449d336193b49d362d5ae14f5eec46b984c1758a71c45593e89186690c2d893a8112e519828d2677a27451a3499ca9f42dd363147d758933ae9635ceb4ee361869edac5eae69da7a1dcbd9bade4e43e7f8109524cad5b8c31364e95ab7266ab40834a664de7eb72ad1acd08dab90f162bfc9c93cff021a58359)
(br 170
(k 7 12 0x12753d6e55a7424ac4695995895435ce26551249d4909793e946232d572674910b7919e2d57a7117630ca71af795ea046457a899092724e2924bc9d969dadc6b99649a76a4b0cf2a513b3b8b7a7a7a0ee27666b7276ab30d0214f4ee66b7276c33c8a744b342166759)
(k 8 13 0x2ae49efb613020c4b09e54a2d54bbed245f64f592a6b194fab8c2d04a7d0c61d253b8d9572ae302bd6bbac9dc3e962dcc0ceca7b367f6526613ab7ca8d72fa451865de554a6257d668d7266abe5435ceb3ca94679ae53eae4853f65b3465d671a35d951ae449334fcf2a50b79993fabb3559d28d750ca4aaf0f1d74b11f75cff034d2aeb2957c68b117a710895e933a51f622dae33d1b619a4939ae55c094f12ea5b5ceb1aea5cec30c7de069233cd70f3494ec4bb2efa35c4bb2ec3275289d2049d996a56693f157c098327accf44bb2a654b9d84fa55cbed854a292bd24ea59625aea45864f95161908db33cf2a55674a292a526693d673335))))
(br 103
(k 8 13 0xbb4843e8a52f6a2c9c6694b5f2be4cd0def1b15e9c8cb7b9276bc5caf92d9b8772be8e25dae564c715eaac854b1a7278b92d2bca691a4ed626f2431722e58b6c9aa862eebe50e2ef7a78969aebd0fea53e9591a74524e34cc5968ada2e042b55e611e5331312b35d366585b9464faf5173e8b32bc598b79da4ebd095ced274d95eb10e6a545927294ae8a32b4a51e8da5750a0aea2adc36b4c5bb14aec9c33812267911356a8a614c89b18acb19a52c6d4f0f)
(br 139
(k 8 14 0x35ca193989ab243d3f26a9fac69eaf1628d873999359fcc44c92626aa1ce49ea6b27579392af1369981564a50a7abc6c1ccaba5d4b2114357ccdb62428b47c936bb0c286d74e90f52932606b235cc3a792b4fca6cce6236eae35d318f933266d7499434cc6da543bab4568fb38a3436cca3ed274a8fb4693ab11f65887338a940c8c29957adc4ba42294b543d9644caf24e89a6d8e50d6e19713267277b9652955912e2dd4357d3c4e55f1331a26f0246ebb316d8a5a6ca5a67352dc619972707fb2a7aa691baad0daebd)
(k 8 14 0x4dc51afcc723e9f28669c4c8f96efb28e958c77d937868b118ad30a73f9a75f1124c94b352e629545a7d0ca292d5155e52bee3e594af4bc4e96557decb58731869e186bb891d62f4ff5f15a5bb4c45962c515e9d87325cde17b4f17b5d3e95326323061b790a2c6bb3b52d1618a191aea2e64629e463985322de669b878bd15618c9b56b1c87a5c3161e514ad63a7c30a6aa1b5c3089f265a62731f9a8c72b686163474dabe262fc8f8bf3fd7c29e3ed313b8f86314a7f6bd0e36db))))
(br 125
(br 133
(br 82
(k 8 13 0x30c8fc9d130aa2dd2f4528a939494bd545864f3d296aa8efb0cd493a2630e7a53eaa34c5b9debb17665a5e8a9a9046d8d393a964f50a3bd1f5d944a78972f68a47e6a30eaa30cb79e9c449c8a49eaa2dcbd176cb4ee8a32d1f9a979176cb4ee7a1874d21f5d0cb93cf449da62dd962f57745c08d92ec90b2c69ceec2811634fe9e30c5e9b3553663fcf48fd764e34e763bd272b6a7e256b23e95cbe8b411865d8b930e9234e76b1)
(k 8 13 0x8f1669f196971ee3dd767d0cb7b8bb0a75daf4b11a665a3e9d97ab793a1c499495154614643a6e5147d93c7c69c5d3e1f458957174b93723f2116a2d6929dc9c25cad8f8c9978c92664f455b93f3023fc9d3b22b590a35ed154ec3276a68f7a289f1ee87e5c5bbbc5ba4e8f1272ed3e30cb34b996e649c40d647bceec23bcb3a4e8ba7c2ed6230d7a55a5c4cc7bd252612ef728d7a43e7652e3eb7a784cede8aadc58d6e23eb7a28c3aca5e56264a2a4f1f214a2cec4baf55ab9176998bd9f8bb14f60addee2f49e98a6497a59cee1e2e62e14e5baf4878695bd2479cee4e9b))
(br 139
(br 172
(k 7 12 0xbd24e310a56197ad9297711535e8bdb28c92f46214ec32f5b38117a4689cabc57d2ca1ab73f61849abc9cb0c46addd63252d8989b2d420d86a72dc4f9926051aaf938c336c755cb04595d614ec36c8ef36c49b0c5958623cd2a51924788f5ba3461a641956e1a4a5619b6955784d52e2255ec318a578972bd8626d82b796875abc57a7ec324edb5eac4d8aba57c60af46cb2c6cabd5d939638a8af2f67f31)
(br 152
(k 7 13 0x9334c698b734e9f5d15f630c331d7a65c6c588a1a9d7a13ab76598f32eadac24de04b0a9f5d15bc0cf5351965bd555f2715e36eca5fd53ae965aac549ea4a2f535b0858b0cbd15edbb28c334c61d7ebb3f)
(br 82
(k 7 14 0xb718665abcbd2862aac32294fca96b4d24e3651f61aef3515e5b844b0e4e1b2c3a7cf46983f96b395784d54d57a3e3f89749b0c32d3ab716abd909c42149f97c756189d5b8975ea046196e2dcc31a739a78d9b18d993d0430db22dc38b24585130ef4f9ca4e14c5f9fb0d5eb1)
(br 62
(k 7 10 0x4fc9f95fa7b046393a4dd3f2fa6497ba116e2bca677e05835d165618af32e6a2dc5b992c116e81aedc43151f968ebb28adbaebb411022f4c3099a7ade5a2dc4d96ebd0935ba36ba26cb70815bd3d13b294325b4f14f5e9849fa066b61)
(br 92
(k 7 12 0x5cc5eab76115f2b17a9b049d6ee64dec24d8b72be57811864dddc578972ff2d0f2bd47d876325a30e722be97131de3651f162936184298eaf47d92126af6d8c512eb109996a4287a4c45abc9c8db1f5b96124c6cd04b15ed3c4f8a71a6b79690a31cc35e8ad2145ba7463a655f27)
(k 8 13 0x26c608cba7ac6b717a32c932e2f32f458926dba7abc5596e25eee4fd2d3649ac7ec62dc5ac8449d049f92eb1a7b0ca6aba32d5d9e860abc91af6aa484b1adc9c6194ba6ae230d8258c4c304af242b5618a0abdb658c4855f4f2e7275b86dabc3052ec3588b1325770b5abe86adc9c61a5a75d8c6d993132822df21a68b1abc64b2eaab092f586bb4f2ae54af849b044cb2d6e4f431cd35b97a24d5d6dd3d5e4b6262c463af457a82b793891ad4a3ac463aac3f95eb7619472dcb089534e9a36e7a326ba36c3f98eb761d3c4b94e30d5d1b73d50d5b57c9c24a46abe9aaec4caa136bd196b71565b8a76a440e1561b1b0c2f56e1ccd3307435784fb149b61d3cb0a9a27c60abe9e2faa6abe864f54315f4d3065bd76b7270c957c4c8381))))))
(br 138
(k 8 11 0x14b2275910e57d3c4ce9f310cb3144e98ab7578b729ec54d8932bc4facc9dadd730f1761a55e538bb5893226c99abd6f27040a9cacabc3f95eb7939271824695a4cb1c51ade46c32262bc31d36b79d8b9276c7a389d902c79f8af43d319b84d95e7b0eac3121348ad40a7c4d95eb193b6c22591a8844d46ba2bc4ed2449e92616a25aeba55c090f1ee4cabca8a4c57aca855c89911a93ac42158e2be4ec124e81ac8af2d67721e63cac5ba1e618932755f4f10aa38c724e1e93a6e62c9)
(br 141
(k 6 10 0x21cb323c97262a716f939494fd8ec31765588f25e47acc4850a3fa6aab7b8b38796547cbd639272f54ec9)
(br 135
(k 8 14 0x4991eb913e5c98a14ab52e5a6af14a4facc579265284f13727628b924e30a6d82b704badc99579272dd4acb18a3e845adc53d8a49a7c29a3d722e4c511327438991fc909329d24c4a97ab15785ca044eede49eb216e6996ac41a69242a745e8d357a24934d8cb2dcbd52b6c3aea2306b24ec2c34b578a74d9f45bd64a50e62750b31b28733aca794f308e76f1d6ac89398d2c6595f27a6824ea62beca3bce7812cacb8b926ea256ebf6f1315b98a274c5afd2c4fa9327a29272c298abc58a629b262a59e8598afd88ef26cf229f03310c7389037116e5198149d5eb118a60531778b7bd8af93d849da62938a37593b4c5361c49f274855cd46bac9)
(k 7 11 0x14abb0bb8fa7c778c52c4a52664eaf04854b275788f8c144b1e46c316a1331f24e8fa249d638c327c9ca5ab113e9d08993cbc9a93b370a52c64f1f57b6c5daca2c4b32adee51c5da4f1f0715dbdd3e514771de50d3e558cb9dbdc8fa1d372aa998c3a2c9d5e1769f30227e8a2649f3ea2455a758ec9))))))
(br 133
(br 119
(br 157
(k 8 13 0xb2adcaae54aaa969eae4a7986466668109d3c9b37114e43e9627ca7ab89b9fb0452d16495335dac45f6c22af4b9a853d2ca795fbcd5e7b2127e4870a205579292152c87a97579e91b52c61cfc5bc3ecb810bbb88f7588b1608c11132553855e968b0b760957b884758aed862c66622d572a626e4aaaa56bb256cda0d145b8b75d8cd19b81b084913652aec4d97664a75622c4ab14ec911ab715a4692b596091b4cca2e25612b757a0d7475aae52caba1e9fd947bcd45dd569e1ef652b745556822caa7296b72fed755e662e6eb29f3343ebb51)
(br 172
(k 7 10 0x1253727ea2e0451586cc8c3c0ac452972514d758d446b9335c8a7ccc8b5d8b724a99ac6a22e49523582304cf1335c87d6ba8ab70b199aed02d91816b88ab0cee32ab92edb2234d960d2499aae4ceca6c8c530c99aed6258545062a2e045db650293)
(br 162
(k 8 15 0x2755d1466bd0464a9c758b7a5b0c2ed92504d75b8bb28d8622ca0a0c958ab3eade27dd63f92b45b0c2ed871328cef5711613ab727c5caad021368324b5f1733358897282afa2c20d767d2a33352b642e49094a4db249994ab15d86cac44ab25662829998440a2c5182d4e92a7d29d6e2044eabec9102c555840972528eb58aec62a8ca8ccd86931820aba89f49d6489d5885130c364fb512c54b4924a518bb5396b6187d0d75389b3e98681b894b1fc40a5c24d86bb588bb0a74b98444ac6a22a641966971364998652aec38986a3a08998fa9b10e4f94626c8953bac2ce4b13102478ab9ab0d82bd)
(br 167
(br 164
(k 6 12 0x69654609567d294b98d9324bd598b1274a5314c92f4c15b849b2576b93065b951484909cee649a46126b929666a9b5c52e2a52d579094b5ce66604bb2967ec3)
(k 8 14 0xff3f0e2a343c64ccc609624ccbb182eb44c439572a102c544c91a86d7c089d2ecfa4cc99aed4a22c90a943e9e69f1164bac46294142aad72d92661e45293733177436ba26116b116ea52869f1363faad7210290a7e75916c316eb988b6197352d37330f3669214cd86a3187133b8f314a40aac40966cf0ea4fcebb59336494b4f54ac342d5cbda1e2eede4d6baa88bb13a66ade663ac186c33326751b28a0a66b91d699aeca0956c56c94330c55a878b192619b4879d6990818a87d90a1ec50de102cd4670e6554db9cceae930c3a08c92044d9a420696d744c91b0f025f4b894344f02266a3651275d2a3353e871266c0a82815284cedea316e9fa5c6194e852961feca9ad4572bd))
(k 8 12 0x143524aeaa373282a8c6420a336126e586ae5767e77266a4a7e9b27e9ba2492925abaa6ad95743cd08b74c8c362d2e6e296aedccaba6d61a489bd94b0d3461b46c1aa75d9f94d2aea8dcc5978b61a188ba934b17b5d0a361cfc55986216823258224d625f6c3579ee044c8d910ac924ac127a92af5562f4c124d6e4dc5ea9d7650c5463eaba933f1573bd2d8650d5d243511436c8c1a4d2c5b92f50d0648543598bb61d5daf772867b8d92f48bcd69619ed92c3652a2294b364963572f66713)))))
(br 123
(br 91
(k 7 13 0x5193326d265d992524a75ed3c22d7b4329e538a7caeca4ac99a5653d3c40d0eae5044c93a8165b34232a0d15960414ca67455ea9499a5620e8659c929374f1074321ea7cad2613ab113ac92663eb0692146b793da5d3c5396650697455eae42f4a713acba4899524516e6cb9ec9c66866a0e865750f4fc92d0c5f70eaaae6a595687d3d362b449a4b4f2cf435390f49c37a1e9b0f24ea95973b)
(br 101
(k 7 10 0x1130814eb3c67a8a5396a26566a509752b244085b27e5469f331354c9027f669512baa899b33243358995913313294a0b368a1dc4d94acf0ee67d3c6b99b2f2833f9daac898b534855c4c4ba769b49cfa13c99c4c278d22ee769b13727a293712f210e3412054abd)
(k 8 13 0x7f0734cd4e25d3e8b12f2952e4fa4c4b96a1cc973f9274788b4fa6c1454bae4a2af5264954924ca7cec92a56bd4dac45e830526a70ee3fa6c4290224d82215928fa785459222d725e9dc6c9028f29e6e55c5252e45af416d6a2651624d2eb96baac19ac9558d721ca1a669b2946bd5c34d2450d3626d1651ced6221492a5c4cd4a8b14aa35eb3c49a4a21ca7609924959a2c4a509323556c1282cd11699885294eec907fb588529e89a4d7222e8a52af5d660445ae448d33452940e3455e89727572b12adae1a45294642a64529ae93a2d9eb310653d5d6494108364d5d0a23d4f283651ae53d9357498899dc4999ed725ea1a0c16c692959e1dd629b0eea79d89d182750de9d8d73b926b11415cb269235c551365a9166911e494ebc591335ebea4d14899365764a15d499a91326c93d268a7d12e27ce240a957abb)))
(br 117
(br 83
(k 8 14 0x18258c3c9f861d3eae55c814ee4e87a14187572a3272a30fa79412047f1030f2d6a4cfe6e772ae4f5650ce5aa3d5f27a9f8b860902b72c61e932965164e9f8b73061e35d0f07f28d02429273cae43c88340a94938a587a7f459e89f43e4a2ec970bf57a190f102449f44bae440a966ebd18a2645caeca1b15b6214a5c5c4ccfc52a7c24d324694a7761845d14294a74f1725dcf42e502770bba2a257a22c4994a20d3ca294b3d225631f)
(br 79
(k 7 14 0x1490ee4cacd5b0ee5251f2f07d2f696296bda1a760c14d95d9e8ef49116bd4ee4e50c3c92e3ed2c506929ec9c5bc56ae4847d162b51b29997b5c49849add361dca4ad525265670f1760b53b91ec32e6bb9393f575271123bb6c33871204eebb34eae30cb90813baed2e22c60a42bd2c5af1f29e529a630c9b5b8a5af5ae55d5717)
(br 75
(k 6 11 0x93a096a4cac45c94f49aac4c83cd147d2965e2e63e53cfebd0a561842a3c9b55c5ca597a22e4e55c93978bd4d90d1033726e6cd251eb709b6d8bd5b8bd325670f)
(k 8 13 0xb128c5894ab30814e9415289d599362549d10eb329e59a4c49a6d622ec931433fa6d7a1bcbb09e5dd3c1dd765acbc458775da3d56d70a5459322749913a933e92a45ca8a7b0f21ea488148cdf4f1272f22e529fc408a55044ea04fa205735c9714fc66d452b373b8991e44ca1c4c92a22c996cd24a096222c876ccec4e9491e4874c890a2d4a2751a770e2bd0b92661e2749997a4d660a7375844c94a2064a86d3ca2c64609212969e2c4ca35e7a0a6a56cd24a090258692264999a7570a5a890f90d269e264a513290d25ae27566770ee1dc9d13b17a7966934794b1b26f23c3791f5729e4841f5828aabb4fa48939e8bd9fc3c5ccbd21e47b5c59d6e925067b2709ed3d265ec5d36b7))))
(br 83
(k 6 10 0x215172c63268b1f14f34e1e43cee2cd0a4ec5dd163eb921e9b11f909614850224d62a529e598b99b90f4dd9626460cf50a32cc324258a9460ae43b9f63f27)
(k 8 15 0xa7c4cb3176b10ee59ab489a8c6693f4391b4fcee5264e9b0bb26d0230d33908731c493c86a222d3358a949b8accdd96499379d94f13a4cd163e27f1f1599fcdd862673b18266c3d3627a265670f27f3724234e8b1f5c84f61e4dec28123e5c8e35121ea2ac521528a9d5d352e75d534528a5598b14dd244e94a4dcf42b4953b93f6589959cde4eb71628993622c994cd4a2e4b38791f4dc515322750e4dc9c399494593ab92323651649cfe4ea956e8f1596185cd14478b59b9738fc9d6e4dc61d151323e5be6f2767893adcb387a5c9fa969b97d1729ad5c25d872129e9dcfe3e25ca7cfe2e25c9f9735f68b1f0d932e9f375b88fa0465a9466a6c4d966b9878b9941ae94153e9b1f18258d246598259cf49aa1e2959e196c3294b91027d5bcde4e9f)))))
(br 134
(br 121
(br 172
(k 6 10 0x6c49d6643a8312949fa7489c0981cc97d576721d2ca5c8c32d5322bc5a9873b4b5635115db899b30d1914e529570281)
(br 167
(k 8 13 0x5f4d313952b035d0f3552865cd941a75d3c89de2d4dc0a04b2a929c8734e54a294abe64bece6e22ba61b12b70dbaea92d3272ef25aa6d0f02b115e5f8bf8789ca4ca711b7b21f895b8b115e8929dde23632554b89876553686c11496489d234a596a55c08af1dc5da054a30c8d186c1186813e8a3a64c125a87a059b6123e34d43b98f74beae31277e04579df8d9f91763696136b123ec3182cd96d04578750c360a370234cc31a6b12657216e61a659a13e8911a51d867126653ac54b51)
(k 8 12 0x95c5c8bd5c8bd1c65a970f2aead95155e871f16e528a5a8cdc5f8cb87a2e56ca8aaf438f95134e7e32d2d5266f771418ba1e2a3438f91747eae1b4a8a0caf5267e13a44b4d1950c65d466f810bf699378c93747ea247e8620499a6ca0ac24cd37435459a4cca3cbca1aa31f61d8cab92da59394d8a6a249b22f61a189930c67986a5a8c4c26d92184c11214e93958ea4d223481132c90ea9d32ab53e869136c92822bcc334ac4579d62bcfa9d1ee58ad70226c890a340a5440a741456e1855e99668ef10f5b90f699dc7789d5bafc4dd6f2b0b7878b3ccdde9b5c89b4e44dc8430efb611865c8c34cd124cd4430ec2aaa0487a66538695aac54b3b)))
(k 8 11 0x364a9d3c95ab293b2cab0b8ccc899668d176814e9515053244ca196669136959139dd656232c8b15e93ccc5d9164cced4acf0a7c6656296662bcacb2cab9d8a7d0e26c915e6c99a60956156468bb40a749924e9dac49394e1773b99a959e29cb125e99a944c889609511fc42a4d724848924d4a24f4958c8cbd8b1295d648cfe1277399c5d861272f49ca9c7c2258e8f92193b0ca7857c9d87430a549c93b0cb39d92f2cca5b0e9f3312655c8c8f9662ecab96861aecab3b88111721499616049dc84ac94ab157c4d92ef))
(br 135
(br 119
(k 8 12 0x6112658ae44f96210aa752afc53853975161628b4f88b1f5263353252abc5c94e4cacc9994e26457a6c2058a60a2e9e2048b172c1ac8cd52e8a2de336caaaa5b4f2cb3319b5d9dadc53d595f8abcc4a3d3d5e54c732ae27e7a2768e93131a7bcc49a5a9b5b8972bc58a6d7b1712d5b95e2744cc994955e7b7982255ef34587d22c3ea5ca98894b90aaf2ca58bcc4cd2557c4d2616e9331c46aa6274c63b9167593b51e26af4d89f2c2a887b98a429313b99a9c45ac566c9)
(br 121
(br 168
(k 7 13 0x8a4d88f4589b9996a7119e9d0aa49e8aaca24458b73e8c54294f2c4a74487b594b14eb244993a2764e898d9225361f4429272524b4d5c9d49096217e4594eaf116eb2ba93a6e624c4a7497021c44d94ec9126c13ea34314e63e93744d272c6b20c36f49c5aa5e8a2dcc529e9bb4d7299149b588d2c69e52e6654c8d2769ba267117e235925ccc4b1ae9374ce9a1976f1972716297a294f524abcdeaaa5)
(br 147
(k 7 11 0x52adcb92b44f54e5ac8445cb5d3e9a9ea8a59c52a9eaa16f7714a5ba348b94e2cd1a9faecc44c8d946a4226eb72b50213ebbb2caf98d8432ca74f88d27d1f5bb046795d2d63e11eb70ee2255e9ba788f29e6e5749929d66b1)
(br 140
(k 6 11 0x44ca7cf45b9455295db8a0453eca9e93d2caac8c94693f4f14f4bae89d2caa516767a2cc44c83cd76623ad3140d8426d31b2a7a19289206b22be8ac1)
(br 91
(k 8 15 0x9bbac5c99a57d3cc0a7b3b2bab8873b2cc44d85a3a8afa68a7528eb2bf7e13ab92bf5a2652514a8b1364ef469f95c53d165a932b1bb8c127a19681a794f2bd1f98efc48531d293162eb43e8cb4c94f45ddd3e1dc8b26260a7c52ac45c6baa6a4bad46857ac44db04a789b9f8c5336bb31b2e5c92931a7a3e14f732635b116576925754d9ea4b4f2771f58899cc44dac6ca56cb9d25252771fa994b1821cccd98d3c9dc7d3e28e99d549da975d1164fd3565266ae8c1a7d2466c7c2059b2546dec4ca661071f0eea7588a5b284cb344794ea54f8b1334af2951a4f4a4deea6d324a2c6922bacdb1858d24adc7e762c458cf549a28731b269ac42a73dc0962815844d8c266a96c1a78cb97e515372518266a974f2ae65c5ca5a9e6389)
(k 8 12 0x67cec2fd6224d83490bfbc947ae88117eb1a7cf4649632514d499164f54da78c92c64a53d4e2fe663374f0fb3b1495fccebb310313655e5c89f2358211e5955e9317e9f10ac914e7513e598c15194e8d98845a6cb90a78aabd62136bf17ea740b145797214e9b28a538738fabc2bce6a515e43ae562172a71731f17f374095d29e3ad634914b37b093d908b9314ad17e8113699a4a4594eb113e539628d0af8ba662e44fa154e45a9662d3)))))
(k 7 10 0xd9262cb2f4a9a8e2bca32cc57b2d6e44cb316e57b2ebe4ad4f44ca326652acc49b2ea2c91339d8a6cce62227715848dcc63232d335b8518a3262af2c537132262c34b99acc578af99b2ebe2f44ca6c9da46a314599acc5788b52b2ea2cf)))
(br 123
(br 138
(k 7 12 0x14f2645bb04609514cb2c9187d46e9e53afc5687f494579c5211168d13b3e95d92916814e93b15e3bc944ed368b589130a256d447116e81136b14cb3c50cb95f9314b4af242cb5b8cb67c5c448ee2dd1e659434c62e2bd27242b926221d622551b4f45c545d75d458cb53855a045395d5cd4532c9)
(br 139
(k 8 14 0x60cd44c4995796a26c98cd556cb2822ab3329ab2abb574fe624d6b2297434d4c595757a6e9ebf05ce3e4665623c8ba7bacafa6aaaa5b13578932fca9abcaba5b192327f4d5562ac98a824c53546abd96c92ae53e96324cd4587d0b9a7a9347d3caba672b29ea7758cd24295bad2d11a668c775abd364953d4ad8b1325059a2754357d3d59282a1c9c4ea86938839f95d2fe673165854d03591e6968af658cb95d3c579062fe669fcc556b709729d6e4d533578b729c90c4d264cd2b0b17793563c4d1b4d8a9baca9a362fe574f0fe9a8c13acb14855e63c4d5654c55c4ca1c9d96bd15e4d4af0af9ac4d564ac66921579631315b1b4d898a949b29e98abd96cf)
(k 8 13 0x2bc57accbb15e5a925558af2d532cb2c21c6a21a43491ba10d250ca358abc28d3626d765595165d7c389027da78a2902bd1769d0bd4d94b50d5e51676b19293b1562f53bcda34b598fafd94598a35eddc2bd361bd46b1998af0fe46857b34c35113a52851af4a5a89c43355a55a045189b3489b2aeb226e8ab14cb3c6393e599962a7a11d665d7caf2ca469f42bd265dd35558b19da2e9e18f61232308af38d4440de42baeea991b4f4c865b3cafaac51cee66c9)))
(k 8 15 0x15752caba8c33836d5cee2942b9dc939fe9eaea4abb0a33793b43acc618c977a5c93a5a47e3651d37a59271f6ba2ec1b576c31467da78bb928ad25a97186a34cb3c4ed7615961aecab2ceae30e2e18a9286fa7aecabb2c9a8cb2ee4ec38f92567a7ca593954c41d9d0e2652e30c99089619334ba39471f48b266ae3141274d55582b095d5354358ce4556964d4932769b210c1449632d8b8a8d9cc3ac626697476794f2af554b44cc64a8962c550e5e51551484abac630cb13067230e437330eabcb63e30c44b0445cc4a7b241f5964d9168d05db0c8b2d642534b5c84619c6a22ec9d98a946ca8ab0a64a596a29573458db4cac64eaf)))))))
(br 133
(br 140
(br 94
(br 162
(k 7 11 0x2773d0c340b0492ad647ce65aede4f5074bc8551312c91de95a764cd3b30d823bd374ec77cacc1b096b20638a64c9a8d94448ef4d9862f307908cf1ee77a94cc9b2d730c6bc846b986c1b0cd4849ae14aa930ef2144a9186529f45488b5294b84986816c834a1241304348a96b9868493446cfa2767d40b66ca19e99dac91a6f57496a22a54b30d8b41)
(k 8 13 0x1333033d1ee81a43352828d933ae8d49f4a59a9819ed8c8d9612aea2928a54866a586ba10290e04c0a967b4f1332aea24deba204a52435310337266ab9e8c15c453ede25e97219adb42a6899e9a1156aedc454d1e55d96a249454e433d408d71328f0d254aac998ef6c91b2acea812aea396da9933559579bcf48fa6e4dc824f4a340d7683091036b92f67947133a0c5cc5bbd56117a0c24bfa136d2828b9df4f9b85da5709213511035d20735b0b0c4fedab28b6cd6c24cd25ae937266265ee4cce365a8c4c33e364dea2928812cac14866a302a7302cf212529af532aea8cdc6baae7b3b))
(br 154
(br 176
(k 7 11 0x8bb0ccd156619375b89164bac5db5c28a4feb2c3778a7b0e2e1d5af03133778d781855aa73346c839df45b28ab46c60a3cb2d16ae93099898c3818c379b2c5595248ada3a91a0eb5b976812454ad90c930c40aedde4cd45679034f8b7ccd21a790341e7f3b)
(k 8 14 0x11b51461c0ca29af570ab515eecb14561c7c28d8622e934ecc332d561f455a77455b95347cac91e206eb55f04b693723eb3b13a8ab2268116653a45925d56d2dab2e44206db795a42ae0649d651ac119a9d86bdbd1e3dea611a488bb32d4b7514f54db229f73499179d9976d13b40da5562b4c119e9d99632c69448c36ca9461b268b2119261848ab36f478b5186569929118a35d5a819b86baa4838ebcb93b8991e32d3b3667e912765691a48c8557711865e69e56eda32a35d4a66d3c3bd4a66d8c40ea63ae976d1036095359ba9651d76d1ae66d8cb798b59ae8c140c6194b1f32c185022dd536518254b142e8659868152b668b41))
(br 160
(br 82
(k 8 13 0xcfa28939e9a4c936abeabaa28ab33cba88f84d946d6ca7509f8488f90cf4d204b650cbb28c342d453219f651964d3645bcf55251156618252749bcf49d8cb9ec84b28c351556d90abbaabaa2924d21a49d4f4909d5924ec9d4f440eca42d45322ac67aa24d36467a7465cf5524116e6044da291fae96d16e67d16f246d3718654d1481cec5bc26ca2dd51277653a89db3c4796f379e8b74ed3a71077d15b28f9079d8d73655647db62ba256cfa2b64aba8b1f1b2a7ced6e2c30909b791d4aea433d206d96192f57455cf48fd15033dd9681)
(k 8 13 0x16db4baabb5914641d567d2fa658eb4eecb45182538c14ed3661b14266d719709679093ad5610eeb6286ca6eeb1d690b5c6b94e4fd97095ba7424d8a1dd6e1f43b996ab2ddae176d74ed3647ccb0fa4cd3ab784aa416855b5d764259e35d095b93746d5d2762ed1586ad07327aaeb2d6e4eccb13aa92b59e23cb308f5593b5bb15d616acb0931b873b588b24d1eb76b892b146bb2d363dc9db3c19e61c0917319459faad9a28b1f26e388ef30ad49b94655b346996a45ab58699182408b72cd3227cf726eb74e8b71de67ced3621490a544ba658626481a759ac90c3c086cbac54b5c304a93e89bb06b3752364da97810c3325d75108f5b96662c26ca16ec11663ad6ed713775b0ca8a06cd0935b98b09ae8c530467b34d730c81cee4a8d))
(br 100
(k 7 11 0x53cb8c94758595d6ab13777b0c679deb348861c0c47a4c77ced83591864dd3bb88b7cbeb22464a30c9bdc6ba24c4ce6ec32963de67131573bb2d4477933b2aae8f9372ad9a3bd8627ca714e9baec8da96773d13bca9812e93d47d4a27653987211869de049db049da3f51be89d8ef48e04c11269dd849ba6630e569dd46ca1669118b61304ce8cb30d2260d46b345)
(k 8 11 0x33c67a7619e5bcdd2b1d73b40e049d9de3665648d846791f6199632c81b0d233d186a28eb514818e20de68b75172a30c713e8cf8494b23f03266bb32c61b6465a12a926e9d9c74216d032063d09365aa435d868512f5b986710ab6589bbbd86914cd445b99666873568a909d5bb2cc30eb54b15020cd7bb2c89bcc598b331596cf16adb1039bac286a8ac3488a2b0c5996ea918624d9624ccbce8c34350a991b655c556190f658cb40e5632e4632d0d26665d16c281266a990d276565147ba8b9d1964dd876516685a889db2c819dec327f231ef2bc08cb30d0d19b45b0a454b59)))))
(br 146
(br 160
(br 162
(k 8 12 0x612a43ad6e9d172d912e6c86dadd525d1826b85baa4c16c8cf35d3a2e49da6d2b62df45c8c1bc8b96c8cf32d3a1d6c12a466a758b4d15630c2a2ac6c8613678ab70dab3228711ee611eec516ed92e8cf2dcdb1ef6ba6a6481903206779dd2b0bb81d3dae365031af3b4d91f27c5d96ef73cd7224c28dde8111e79a6586b107f35ccf308b713789312811ae35d02a90eb6b9555ba65b2136c12e4209722e4c2990d730aa453dd6938d75ca86a22e44b9568112e75a64a96287b98553d2b81b5c4dc9c4bae46bb0d62bd13a0c53249cc3588ef275421deeb1de5cd457ac9)
(br 147
(k 7 13 0x1731dc50d3c6c98a9b1366b99e551034d9f458aa23aeeb5912e36cc9539815b95758c6c9938d0c56197a58e045897a8fdd6fa30cd71d67b8f7aaadedeb929a6046299e81302b11d6c9be84c9e640adccf19eb1326de9d14e24949d89b25ac5ae074f2d6b332f022af811524d9f47bae4cdbac6cb394f57ef64ad03c69734f559206bdd3eea59d73a8cdc65a9e35c64e35518193753dd753)
(br 172
(k 6 9 0x59d751dea194f8b96f5f4cba6f7530b697bd5c53dae5cd0d2eb377bd44a8b2a3465ced2a8e5477a9f75b79034eca7ae7812fea7dd6fa23ea74b)
(br 157
(k 7 12 0x9d0c623702eb1d6a334c4e9425e992bb40c7786fbe97d31f6954d6357d55408f7499931b0efcb903163b31efa12dc819033bc437dc08ef37b75aa85ebdc8d972b1325775709a31861a044eadcb3ac77dc08f32dc6baf4b1325774b)
(k 8 15 0x615731df5118664d5cabc6c2adde2f481329211df4b3b8ef11a5e9948d8bda59df0a27cd713f1716ea3bbd364dc8da96819ee044369646da94d8f79ea5640c51d4b77dcc97cf5d63bceb22f0346d8646d031ee992068da3477b259b631424698d314d231a69d48bd16ec515641c08d30c555bbc90adc4dbdc5e976a73e95720640eea40cab950bd36cab8d903ab88d3de9658d031a75754481d2c823dcab810aba594b819ee7d6b9372ac60557574845a897538a76b99f1b0ab81a374b618b735c45ca953c6c265ae1868f8bd2c30d3e264c2a86b115f4baf5ae163810c625d1f698bc0c81bcc4c8beacc81a6ed75e8b3589510a95ed2d6ef75c867c6c9ad2c33cc23dd3a8d20632cc38d8b7a5a6481b259b4f)))))
(br 172
(br 100
(k 7 10 0x2744cddea2a1f691d62ae2e67a1e196ab24eb3c8a443a8b7cc8b73bed2488779174249ccf3af22a10627794545cb333d225144bc0ed2b1117558eba98eb9ba8ac11d63bcbb818eb176ef33eae49d9751)
(br 154
(k 6 10 0xa8bdca7c0c91913a5a6649ceb0eba5d3d1f6f182588c335cf7ab8cda88b733cb1938a1186c11d751a5cdc938b760957b892740ea2b91d63be9640e4f53)
(br 70
(k 5 9 0x604679969d1529109d5ba84b7a6ec110d50983511222dd42990777b89b35d421a19bb0e06b1)
(k 8 14 0x32d030d7c5ae45c8d95b95262cdc32e6e0de776f13a9e98b4519a679723358b7128a514ef55881a6f1735cef61945678cb22ec329a3ab3ee22acc331467a746798675c8a445c96a5cd0332f3a33cb71f5b22cd0a11eab30c89986cf48d446b8ab36d7233d6625c229f4399d56e1d56aa119ea295333d76276bb26f3329e4d8de4c98255c4dced76f71822753723d77036b84ebdc3dd9e3bdaf4528b338993322c67accbb276488cf4dbccfb1ae5dc0e4e4ed7d2076f1df0d24e77903d9903a5d1499a966ba2e49d4e6c8fb52eae2ee77376185d0babaa448793bb790f9baa7692564ee9e35e1e4ee4e30e2e49cd37987529ed77b90f4ddf78122e7b98a1a70316e5da04ba18cd72ecea2ed3bb136221f03b486ba9f0348dc4879ee27ad781d4572b1))))
(br 154
(k 7 12 0x13b554ba95547dbd530c1284a796ba9349795c4fa4ed2266aacd09a13eeea5d6f226d3db8ae4449424ed13589921ee9db5c60992eb44d221af571574b1af533e9035bc9dcdd536689ec7cb735d73691566b9bd3e8cf1d71b1af531ae75aad2235c53daf715cd24a5ae649ea620675a44d48eba79f464b366e35c6b9d691137759f426b35565ccab8aad3e06d7127a7936a709975add7351)
(br 166
(k 8 14 0x18769112ab08955a926925e5ec9ea85519b899c857114351a986ba0557090f7112d931642102c5b4889a8d149e90fb49a150869284bead281908c524250cf6e21c6a2b905bcdcc2dbc2e4eaa1c08b92244ea0491b88cd514a2b0ccf2f481a6e43ede2de8a2f54516ecd2e6e28127a67a44389093aa86d2244b9a494736c9ba8e30cb736e8b8116f1968a4ea1a4ad736b26e5597330e8a26d221dca15ca3c289124da56b9c4ea2991812a8c3488a79eed744c24ddec3a294f296f75c8b7e0461a441464eb9a49372de9be546ba446ba4e61d145eae6a2b109d2dcd226cbd28702488c52ad536689d13b3b16e50f025527655a6e40ea6cd18658a46d249c93e046ba469226f812449bb36a236c4e8a1a78cf4dadc40912bd30e128d)
(br 100
(k 7 13 0x5d4eb145c8da42ad3a515955084fbad2224e9158d2447d0f5c88fb792ba98cb47c50a0657e93951d65caf68b5118666933aaa7a1127d16218974275439518abda293b2e42e8afaed3a9e98a5ed1475d564226e91153759f4cd2e42ea065ed16a26553b2a261d1458ae693711865c875a74449221d24e9e93b89a28efaa8c32e461d744e93b30ee345b49451232728a9d922eb16e93ae6937d)
(k 8 14 0x5ac77d1d5d31251c6be067aa10a333e76b5aba5ae8a1033d237a150840d1583691817067a1a5834930247ea65587ba2c6ba5ca35c9534ecab15b3c94334ae6922045af12a1136b9b64349561e4a1c48678e47140de4479897ba1e67a268a1737903ad90d289aac844d9125eeba3acc32aa75b14750d73ac75b068a1c55f285733db492f0f7e491f28ebb5bef2102972ed8b450eba28851d6975ccf6424bc91cdc9bd4c43ed6a98d730e4635d21304ca33cd74251e35e6e22557450b7b991f4bd3712f471d69e5ae7ab9a896f151a29515ca843ab0693711ae30cd73068a1a5452e6926046bae49d9435f5235d13ba7d547b8bd819859d90323e476cd863de263ccf75cd14c093761a26206d7206c3a286bc0d735126626491a2879d158646c7bd16761ef691af511ae915cd26e2b1))))))
(br 132
(br 160
(br 70
(k 7 12 0x47d6e9d2864fcd395aac3ba3e36cb3a79371b1ae8b8cf95d844bee62dd5a4bcbaac3378b8c319f3714b3b8d85b92f55b4d034fe5630c6d9867f1ae2389dded5c56b664f5d26e54c45ee6204a156cdc5ed6c6995a5997b4fd48c334c69c845b96727a491f26c699665ed3c30892adb69434dc6b9f727b0d3429f3725622e4ed75b99a29440ab58649d2b24e9ba56b32b49bb0d9e3bccf29c77aad8b55)
(br 94
(br 162
(k 6 11 0x2051b196e629cb759c5c9036d3b9a91435156c7c7d8cf3ee4628cfb90d3cb68d733e3691cdc4085092e99946ef36ccb5b82baed336b8614dd9f2b)
(k 8 17 0x29425d4e568cb3bd4a52d468114e990db6b89767a8493ad6adaa4479338b8d752e3e95d4c779ae214a32a6f60ff1f4bce647c93b5e9e2a53eb924297890e048f2962eab0a5cce2e58e5614e7f46c6b9428f2e64f611338b8b5b5c40b3e365a5578f8cf5ac5dadc4cdaea993cdc35c7798b2b2fb175591f48c53e3e95df48fdbd723646926491a842865e99db44bb14216fa126999854245a76a98d89ecbca78a599c5d2bb0d949fade52d3fa98d75c93732c7da7c5db5c51b3e4636c40b5ccf90890a6e8b142b52de90a6e9727e9b93799aa62e5bd5318665cdca4a7b6193d3428c52dccabcf66e4f6a629c50cbc40cdc67cee3625c75a369fcde2e4dd6340d3f9592f081c6840cdef67f16ed92369bd5e4f5d))
(br 82
(k 8 11 0x13d36c959b61fd3724d864f53f172564dd2128b1f26f1761bbc1f54210a514c8d322e778ad8fb0ccb40a9c7783abbcdb5d93d4ac50c5c95a2f3728a56a7b1f6991f14b8fd1493a2f376191f668732a497a6f3308f4bce72713a1cd0ebb2569fa429765adc9bb0e3f92ba29271a44ea6f2f1fc47c8e4aecaa5d15764ac4ce2e4bb2c41aed5629e53c6c9ec9ca4c852b5989b93695a0445e6e4ad36690a240a649ea6e716186948428e7a80a055acf)
(br 64
(k 8 15 0x29aa127c2763ea714235cbb5393eb907f26ca307536a7c49c939e93647ceea75c89edf4c4974c6a034d56b0c3ad3a285453693b32c991619389d8f8d995d744ed144ed548a1533d1269dd54ba4ac9d28a5cc7eca197371a6ab93da5a7f1f27ea7a864fe6f2317247d3b2127a8f9374e9b327a688fae4a99966ba8495a3f651462e5324dd2a0e6d3508cb4ed34eab72ca1fc3e99a3aaed4247d2712f959239b9538faed3a21c7f28c958ee2ed3ab75485b9777d1235d9464517651d355acf1aea189d5753f9b8cb9989ba66d729c32e7a2b66ecf3be3653c659433d50c2ed56420eeb733e4657c971a6b7146ef1a699b3e56ab)
(k 7 12 0x5cb5c93972a70ee569598b9372cc4991642ae4ad6b91b28f1f49d4e47ddec324eda93fa29274fc69a7e739b8cb3ac65c04659c4759853a1fcaa9dc95a4693285724dc9bc5c659a7271728fa6f2347adc6b89ecbcae8d35bcde2e25cd795897b4e46ab1565995a2cc6fb59372c327ac8b0c9c51cac9fc7d6e49d1f6d949514cad544ed3646cf)))))
(br 166
(br 70
(k 5 9 0xbd19f532c25ea3c9d1deab0939ccab24693b5d6e18491a4eb3679376192f48d7b49)
(k 8 14 0x1679fa6653e77a908fb78cf559a15ce1477ad355080ceccb408a36113b678cb30c80ccc65cde2e2c31797867d4c61cdc5dae63e33cb91876193cf45b867a06d2ac989566a230b899089ba1f2f486c34523e24eb747c67c8d421e4a99a642166cf48d244eec25845ba866e26f0f978c32de4e54ca15463e23c9d2e49bc8c9bc7cd0887adec327a4867cbc27eb736ee22b6a31f286819434dee323a2a64b49862e7619990f9796926f518f8b920761938cf49c53e66b717356e7a286dab08d736493aec75a8c8fa7e9740d4c9f86bcf6a633ab9a0571b0a3c3c8a30e64bb5d021e543b8ae497a863ae2eab9093708f8fa26992e78927e9da1e89826ade46a8dc435e5f6125ea7b3a546dab0c868a48c8f8a99193793a856119e5bd1e1e57255c8692bd))
(br 172
(k 7 9 0x2dca1544aa8db30cab4888aadd434925ea990f22f332c72f13a47c9ec228466b0c40942b79bcf465513978b5adc4e902cf958cf206474525e49eaa246ba3bc5cd9e5261f2f10f698812459f2b16f23a295126e4b9de2045da856f2b1429b8c355ec317050ade6e2dd3723c9db0c9e7aa5)
(br 94
(br 162
(k 7 11 0x5ad2f1479ee4d2e4ecafcbd3f2f3475d95f4ed2fa592fb7c84a486d25e61c4d4453e7e91a6631273958d725f1b25e25df72bb09614ac8fa565ca64309425854f9793f8fe26a3651325b5121af3343c9bc6c5965e2de7e2de771f26ea1c8d0212ea1cbc8fcfca1cee4371)
(k 8 16 0x16952e5e9fa769593bb09234aea214b1b27f1f237234ad422a3376e565aed2467a6e5ad47938cf9592723695e049bda5498095751c67b0e1ccbda048f6b8d7add4cafaac55daeb99083fa2422c974de2e51d3b8da5e55d3f958bb25c41b3cb793a049da5655d8d93e844b92b49d0a35d2f3085394681144613c92f49d5249d7389b086d0f230e2435cb736875208cf24a04b08da22e739086da49444b8cfa9a6e559a54249c890a230a4e90e844285150e26a246d0f19e5a54797a57011022c6a99731f4cd2bd0b02a115f9995b55e5e19f5795d86cb3d))
(k 6 8 0x2578919e91277012d6a197333f1219f2b4cd44678ef33d0f95d842e6562ec2ae5ecf808b72ac8d5091f4ad23492365c8ab4cd8150897b3e024cc9fcbc55e5e77caec33d)))))
(br 138
(br 154
(br 164
(k 6 10 0x18a64bac9b94b4dd1f271564cd62d71dea3a3623cd7558ef1deb19bb0c4dec2645825aea22a22df06752b2872ad3b588b48eb9bd84a111f514c992b9)
(k 8 15 0x4996e276509a4bca04ea64ae4a7840db4a7dd57227f5bbe907b7aac83d4c53eae8188bae5b219b57508c3284619b2b93a893364a146881a446cae56222ed918693973577d9171626bd3c758b75cb6483a843b8c33ae9e93d5c7bb2e6e284c48d79bd5c99907abadf472c675d0d53b9d845b903323575cae235c61a6489e449bdc5223246bd5ccb4ee4244ccf16ed71773b5093b5844ecab6d062679b2910d7b0b22b958da47793d53ee630df64fe462ae8fb79572accc8cfa1dcec229f6f169c8a84b11ae3ab04a19f7615c858943a1586a75919e779571f4619969119ecd9b8912c559478a11f683a34b1112c9063668f748a655629e51183592ae499429dac45bb244de0623d269d8f350a657351))
(k 8 12 0x81b345ccf45ca4e30eaa5867a9116e5ca845b97233527488cd49d43510fb5c4244bac48cf246cb69aa93b30ca9e245599b7127646d2bc0b12b8da67a5a49ddc4b8a4497a6693a844ed0254d4260cf6b216653907559215ca4479a4e46d3375a84c1a49490c29d2469591397aac91a4f5324e4ad27be93b4ad2fac92b4becab925697881cbee241ecb37a8b24576924ac9118789a89812764cec33d048ccdae4dd8646e77491ae40e5f51b89434ccbea8446afad91f697a673b1f69d90d918a7ae5539598b2aabadbc49e9687d84aad4e67490d7559994cca7df572a993f49cb98a181ccec33d27661a064ed5748d27c093b325232772750d46b2b1))
(br 144
(br 154
(br 100
(k 6 9 0xb6c1c9b2a76123e2ed965b67644ca55e93329cc328afbdaa245593e5187d2e52e30d22c50cd30ec23ad56a98aba76ef36d733d091478c34ed563ed4fa2877a849da457351)
(br 70
(k 6 9 0x16f271236f17a973345e8eb30eda5296db0a3d1b23e9da267599b53202308c9c4ce64ee963647db0cb9c4d2e41d9aab)
(br 82
(k 8 14 0x12747c2f4d9108d92881cde77230d01348cfa0d14269b255ca7becc8afb55d88c33648a30cb729ebd32ef22ec8b2f2973e89724e6badea60e4a719e61a2437986d91869dc068a811de36e0e41e3f1b2365cede47d6116a48d1445d4e4e33cd929f57a587118665a04619a52e8f0ea5a85d9c47dd08b51e68bde453d75bc9d4619773d349173645e96e75a08bb3645b9ae552f27940ae45d9ae53c6baeca7d2c5d92f8f0e7b96c8972dca7af4979dea117677a4ee635d452869ed3eae3dd961b2ef33e76ab)
(k 8 13 0x47a845593623d4212eabd49a4899ae1a553479078d9576d1863ecb52ac83a9d121f6895691350d144494647ce647e3630cd74784f88f4ba2444d2e69285567d28229d073c8a72acfa36d42b91363e922668bd30e362f46191250db4509a46086930d7a7d2451e2844ed862856e5edc45b8c336d3e4d9a45098635d7b415c89b30c34ae41a5727d0bd3e88f34a2466a446b9075da85567509f5d8eb1415d91f53b5c7db2d7a24e53cfa66d843acfa3aeda66d4c6ca0262d147787f25cc247d3b9e8ef628a128ceab95b84d92e3ccefcc91f2773dbe8efb7ae4939ae24ddf6113b315de5b8bd2b54e6bd151b619535845dab461d149db3491678eb30c60a8a41d7248dbc6b8c3348a730e8a44cfa41d72bb20ecd1765e8ef6c8bbaba774b16e6b8d7ab8fb505b23ecef498f765a5d5681))))
(br 160
(br 162
(k 7 11 0x611f6b8a74d91b62acc26c8ab62974509073ed3a305b37d067aec839b6b74e84eea71a2dcc1182db62d34509961a4c31075ba047d6c840a1c83aacabceccfbc8712e6a236ccf4ea94c88b9308d72945597261bc87d6c867a058a41d4f7d85b984d92e75114f54e0e54eea296af7914ec58f8cf544d931656bd2568f87bcac5cc7ea23bd8ac9)
(br 170
(k 7 11 0x1353d19e9d16ed919e7102145cd230d0a38ae4268e21d6ab4292aa11ae61907b68d73dcc33369e3ed5393a047796f938c37589d66a349391e3ac839b2d78d9071b250bacc3558f72874f1d7275caf4668bb334c3a78ab3028ba845baf45293b4975883dbe4ec9)
(k 8 13 0x4d0c28faae2acb79dae4c6a5475a846ba7450a9221c61a0440936f21af4909b33e77b516e67de4ea19e71a88b73dd3aa503aae4c3a787527676c918261a342e93b55d5661850d3d923034f22f6d29e83ae57a51c7597666d3c7bd8c779ef3b5294f41cf31ae2f60e79ae48399eabc593b58c679922dd4a9d16e618a14ed9249d3b5289f5eae48b9491933b7793b67aaefa2874f17ad71174f91735c35f02972ee9eafbac75b36a73d18235d3a26c5ba84adc08cb176a131455b049d8c2adb689db173d0eb8d05d5bb645bd56c55c8b75bcab16eb91f753668ef1de66aac349ee2757235c77ced577d31a1b24ed3f0a47ca7a3ed9546da274b9a4dbc7da0e4f50775d4c3aea24ec354a2744e94b2721aeb12e55b0c4eb351a41c759af53107759aeab0e693afa36ede3f9461d661a04a14bae57b4d)))
(br 100
(k 7 13 0x53d4913b619565e85dbef6ac69952953a26cbd6291f2bf95294a7af6a34519a758cd4eec23ad3ba985d042a52f68b3d05b8eb9dc5cfb16e47d9a3ae4f6b1de93b0e7a27e9ec5c9ebec77b0eaa4fd3b54c4ecbc9ea576b1f63ba9c8f8a5bbe7a3bea2c3a2df4b994353c62cbcab97b3faa93f4ecbea769d17ac532b51a2842df4bd26653d175ca7647d86291364ec9daed722e586669167b71)
(br 94
(k 8 12 0x16d2aebca9461a3c9d9871b22e30ea59dd4c8baac2d6eb1b743538eb8b986b923658f421c502c091727e8f22eab3492fb688b8e5515cd548399e3dccb09b9394abb7d8d718993de4399af3d1ef515a8cf6189e912511128d91e55e24028ba3ea054f451ae41ccf99a5e4ec9d8aad3ea651d57812d66ba7661db483ad624c9713ea7d0d4e61a66b99e8fb1d6971d69f8cf53ce7811ae75aec5aa776f1d66bd2e8b7107ddc7023acd7b694a35ccf25cd21556d1a4a50aab687352d850235d13102a5266a99a51e5b4811b2409542ea465b845835026907344847a2c973487f40a955630c185021cee22dcc334a2c185167f186a310261b2a1d681284c2975c8409845ab64558f341f92891a9c4ae35110261b168b4d)
(k 8 13 0x53cc327ea7ad6275f648ca799aec4ea02449ccb99179d8bb6cd2c449b3272e66ca9219f3345ca7292b09477230c4eaac67a2e2adf6538e455947422dc32d562756f4f21a55b0f1216efb2869da2c6689d5b99f331729dc5c80912c334e54274cb1dec34488b8e4513c8dcb0ce227440576a122e618a33b9433b17661c7c4056ecb29e558fb5d8b75c8b761b650233c9d13abb2b4b90775d9f627b6d99aac6ca02c3349146b8c32ac448e7421868911e7128465a471230c731868f176ab288f330c6b92eab34ad445d96998b77585091765adcb3314c19387593652adca7b3c77aae764ac658ef6f0fb40d847999f5320e67aad9a2950d14a8f1f677aad868d)))))
(br 134
(br 160
(k 8 14 0xd73bcafd14b299a33e8a19761b18cf35e9f2f145838d71aeebb98be962d72de851af491ae69d5c6999aa1a7cdc2e92630ca952992324b7b5c51aaecfc089b25eb7b5c60c1ebb3b1961d75d9d8cb35cb9da4b6907b18cf3be775d9994f4cc50cfe6f1711b6693f758618b7978cb73176cb8bb35e5e9f9dc69a7f07a29074fcad8ee33cb7b9a0f4527e83d467630d4b1e661d153b16e6796b535873fa7c7c439036b8cf668d72ddd658c33e37571d74b18667cff022a41c8c36527443af233ca9b291f4ea94993245c4ba528d330cc1a6ac68a41cef186b92846b93f53586991aeab8eb8f91f49942b1236a3232c61aef7a88b71966b8995bcbd1f1334f27641c815d9a6cfa2852b2cbb41ca78f72d676b714a66b3e7e516672b)
(br 164
(k 7 13 0x29f372fb3b4bc81a972325f1f122508b4a7f4f8f9514fe47651d6153332c73f9194f137a55759129e83e0461a4483a8446b056193d34978c39f848a948d17635d616196725f73ae97f5d53f2032f2df47a7ac64f5912f5c98633e76206c3918c38f9593de4ec9)
(k 8 13 0x313912be4acc34c92bc4d44b4c049fa57612763065e364d9ceec2a8dc495b02c492fb893b5c499d96c2c91865448b2e683d747bad4c3958b730c61a02a8a642eccf30f2a264ba33d3b52ac4c9938992d4c391d644ff0252d33bc9034bc9fcac9d92b4ef0327ac8c34fc81c8cafccc8196b4ce0f272672ba89174bc81c9c9f9232bb0895e04a1103d093f1ef2b20727c0d64a294b9d8c391a5641e4e44d27143a199d4433d2fa29179f91799c049d996187179793b4fe563ae4f61529331ae9193393adc6bacc99b2ca8ad24cd16c12a240eb240c4924e915290349d82c346895ccc938f749d6e59b3c5b899aacb77bb2c58ae449dd62c60677b0d334d)))
(br 158
(k 8 12 0x2b5272a49392740cd44cd2f183176b8a7a831b4ae765b4abafab0a8b592eb41938cf23cab0cf93cdc9dc6d4561ac49387124ea6ac46bdc4b89549ba4e69c0897b5c42987231af171755768205a81b0c9edabd05ec6c8dcbc24667236b85ba8b599396129e1a64f370d31b51586990b19993343e4635cc330248c5ed269e116cfb593761d946b94b33ed254d06364cc6595367cec4ee36c38b88f5844dd8633e8b59196479499bcd4beac258552a8d064e45c93b3e56a5)
(br 154
(k 8 14 0x7f44c32cd9528cb3673255c911f76dae867af49fb2eeb2719f2b23e2ec529629f17a27d86a70fa6b8d752adc6c96e2ceaecf938a4c9e9633cacbac93a967f370cfa4a0656d0791891d3d5d23f51a092740d07aa8a7c5e962b3174fc568abdd69241ea229ccfacc9e6e2dccb12ea52c441a6ebd0bd93c4c40d8699c5ec28f1ae2950308f295aebd102cb938eb0d952ab2992aea740d4b4cf3247cbaada19e7db0961a0ab3272af2bae89f33d1f4fc9fcdc6ba268fa8d4c23d8614f91b5c5b91f179994fa59139faac1035a87356b0e3e0bab31b2c32c23286c9ced69f8d73ed1eb7938cf30e561972709f29d5ac32ac4c83ca664e95add020e64784c9cc6ca048f67c9c27ecf398cf505022dd1f1f16b67cad4a2e63d8c3b88c3a4a831f1a66b88b67c9c61cad6345)
(k 8 13 0x5857b58cb1a07574fc8da474b091c6e9e35ec6acdd46194f9d89bcee3e46e2e95da55123e35ec627f4fba858667174aed24cea34d1ae9ba3e3ac584a7409273b8d8cf95822a0434a64408fecf2c24cb0c9b9bd5b50258439cdd6ea3af461831d8952b193d746b89bb5ccf8d9038b99545c35d4a5bedabd092b1092c30c25f5b2cf9393714b1b2c71714a678a9db57b27ba91b58c67a8e5fd07b699b27ae93f13a67c9ea3552761332f1634f6b8a14ed9e15acf19e6badc6c55ac316a991962a6bb678c2cbd86a50bb6b8b74ed86b18f85ddf467996b730c3099e5ad86990e62559e16ed961a946197d0c76233d52b19386599ab7186938bb52b3e5745)))))))))
(br 139
(br 100
(br 134
(k 6 9 0x1875913957a7f1f0c34b93929f2d57d1c66ccc55e3e2be8e30c9dd0422d874d99bbc2fde65651314357ced964ad1955bdc66a9e46e7707)
(br 140
(k 7 13 0x3ad1e6388932d562a64eabcf3262ab09d7589d98b2eba22c9309d57b2c75aae7a584b0cd42c2ab29d235996bdc9888d54de677c3c31e666289f4ce5a15f3353ccdae847d3aabbad3b9ec1c9a93e13153a06a647c61a9e6e14ea0ccc62d1d56282cb4953b03)
(br 146
(k 7 12 0x1272637128663a975905bcc6e62bcee4d5131f0ca44d6c1a75266915accf431e8255eb231e634715e23cb179c4cac858d65e677c3c2fd22272a7262c54dabe566862e2a6971acb16b64dca1ae45fa763f03)
(br 138
(k 8 12 0xeb08a9f156c31869d8eb1d6ea1a4cdb6e244d89b22dc4758a14f4abdc463dd5f67bcd47da7a6054fb8d545f5435c67a5c48daa89b969915b5634ee6b69103a18fb5babeba90328f6f2067dd4eda2acfb40eaa314a9bcc4697e54d6d4dc0ca7973af8c72bd36fbb8863a369bbec5ca3617e9155c0e6b312da9d881abd3b334b950963335821eeb7314c0a635f15683a6f6db88c72e66b3930216eeb16e95aac4692750ea6cb7b89fae56f136abd4c36e6265d0e062bc5b95e56e6a95aac4f8891869157942c709198ae4918a72de63537d92d142cd09175abc75aa73b27296ae60f59)
(k 8 13 0x9f8f8bd2bd8a2e7534e89b6694719f338991316e91a3689a4c5399e9b1d6dba7c1c2bd3a5ba6a2bc2be9b5b628c724e77abc49d42b71271f24e63a9c93986c59ebec50d4f4498a53d3f226a1df5350eba7d06aa0e693a74c526a93857a74e629f314d52f9515e2bc734e8a457857196694bd3a6123ea1943a7d069a2dcaf1d679ddc5b95f532869f10a1fca15797252d067a2ad6f1de7321475a269796bdc779ee33eee3bd3e3aea69695b314cf51cb7aee4f8cda9cf69b0f)))))
(br 94
(br 144
(br 160
(k 6 9 0x9f94aaabac629b68da474f1b226cb74089b5094a2dda92676da6c2492a4ea78cb46e76f714f16f3d7b8c36c8b914e57d6d8afb)
(br 166
(k 7 12 0xa10f240db47b889365f6839a53115fb78e629e4e3ad2f090f2408c32bcd235d2752a6232e12196694c46dc258e8f2027b8eb849093dce626cc547879a9c4db1c93b6475a5cc140d4c4053d315f61a60e26d332668d50e1244c8115ea57baac8098a40772285094c7124058120f6d116410976d9d7091f7311b245a950361079d095330c83b1c55b646198e97408fb41cd2b9)
(k 8 12 0x65a96558bba844ba968f2eeab4ddb70109f33e264f5477594b5be9f0718e27ec72e64e27cd927eaac04abc7c93a9f3d4b89eb1d555a696fb2de5d48dd54d25bc89aaeda44d273e8ab52bdc939270b77bcef0209b759049398669b683ddcc4dd4c8c936c3849276e48d957a111e8d9a43aea6bb9868152883bacf75c995101899137b9f452ceb838d949df63adef6d1ee4f8fbbb98697a9489ae66a0d33d227395a64a41c4fd438995393bdcb78a1237025293941cb9d0edb0120e7bb3eab7d)))
(br 140
(k 7 10 0x1ef6519e7b8f76292730e7b590f74d4fa40d33156f7acb0499853c0e6a44e5a2cb5960d846d913779e6287371b249d4c61a6eab18b61818c54fe6a26662c0eb3311b655943ae93f8386ba3d1f2c2a99814e66e55a9cb0aa6938192b49def41)
(br 146
(k 7 10 0x30c9a9f450962b91817b8a19ace4168d24deee618d951c4e55627d8ef7608d7206ab2deb91ae79d4c9ca1f3758889b1c899634711ecf1ef3d50d64638ef558932369b9da4e3cd5e2aca75c95729c62cfcc0a7f2d1d6acdd47bda5f608f548bf3fb642af02605733d81d04818c326ec53ecf3ad94f5054d8f93f43e8f31)
(br 132
(br 166
(k 7 12 0x20699c0422cb73666652e4e36463cccc236e03613426d875a9ec280a844d91a54927152511a55950ce4ab98e4fe469b94b9e88f3bc5bcfe3e2c2db1b67f1029fa9c5491a52a4e6640d236c863b6d9f410d231c24ca2b93c8515851a266a733d011333fa0267a2c53a5c4693667b1d0331)
(br 158
(k 8 12 0x36495937c08899cad301127538c36c8819394be7ea7364c224f0380d844da4e54a844ed434ae022da87ad2afe3c87a1e624fd4b09930861204b7a5286afa978f5e48da7e87b086dadc9b09aa950d94408db4792f558c31424d60481a3c81a944d94a23ec24cd566396c36d2635e0645c7907237812364d23ca5438732db339bd0426d1e4ad569b92b4dd812060b733b9abe9bd850226695e3c874de824accf1365bccd4359)
(k 8 12 0x46caf9575868e4ce878f0aba78976394fb78eba9d8ca3a9e53e3653ec251ea687256a195268559b095350c6d9df5f988512868f9a480d6543391814fd56405022ad1e46c98db4ef57d43103c597b3be364bd39b098e5b2f65c95b40d33b6abea19171e2c37b2075f2c36d3bd0e0c5afcacb69df5b147afadb4f20663d0ec74124e47f1e4ad0e18b2bb19015b66e4056526f5923e5ee02b298b419c86dc051f11e6dd6c5ed5f50f1e47d0e5054323f5fb1d96635d)))
(br 152
(k 7 11 0x1535d53915231cfa2ad1a2d26e26e1e2a73d81889a6ca9afca9cf67fb50b7309535755226f7b2dd4357ed2812069f98d24f759e8db40c99a3775aa8a1b5c9fa36dbaed043ef1e40d331b73f5589eb048163903a99399bd64618d9ae8819398b4dc63d767f350c29c90f1533332855aa5034d)
(br 158
(k 7 10 0x26c9da4e0aad7272b0c9d1e586d653e7f6d0c74c8af26493a84d249eda53d6d2373bb2a9b81266408c32beee4e4afa793910f415864e1531b2daa1da676a509b6b9699d9334dd8663c8758499b1e4f59)
(k 8 13 0x16b137d49a45091a11e509a6da55d4b552be4dcc3c091330cfa136c344d3b529432ae50d8e31e36692aa2aec789987b92c6db65136a196e1f58a31c509ac53d8f7330c428a481ad6aa2ac6dcdebb592be1a7024ccc7b69335bc89b1c6dcdeb226d4b4d1b630c2b4d36d2267d638f71436d1ee7d136a55586bccc27e9e4e53349edacab1c61881236da4fd333e94aab27f37bc90355c5591e30ec69b9034ff524cf2a7d2fa0bd39c7939439133eec6a6db440a72a5b095553c6b9861fcd9b7aac60a736124e6c889bdd8236cd79cb1c61cdeb3351b626f0352ca5a473f2a6bb8dbb1ab33328625f6d116a5aac6dae2064d26e53e728da668f272a5237556191b58499da46b95e5eeab5d9d90318e11703c68d73ed59bad5481a367dd764f41)))))))
(br 88
(br 146
(k 7 14 0x61d755565489a4443e7ab91f618ac381953799ef3116fa7947afaae36cf33de624f5575cce440ede3ee6e56ea64f53730395226912e6d34d20613d61c0cf7b48b99ccd4968c32e64e9d92d988b912e8f9819eb0e064edee51e1b4114f819ee40c1b2fb40d866b99e8f276de1a6fb1b7033dc25d8634de76f5c8c315e61bce1a30c69c0c93a1e56d3d81bcea64f49cab66cc0e6f59)
(br 134
(k 7 13 0x303011866dd64c0a1e22648ccd2760489a4f991e75db09371ef9924f752035dacd345b8d933c61bccf7accb4679864dc7b9070233cc3406da35c99b0d4a294c3275722e74d16e618b720db4759eea52da79ae6e230cf322bb1202b51ef5dacce430a72184c3136c1ca8c34b4619ae75ce6da3bcf733f0228f39ac86bb6cc3529333dd7341)
(br 128
(k 7 12 0x2bd1b4dcb0a6f4f12634e6f3113657cec4c51e4e53550e6e8db045f9314db14579a64585a6729fabd5608b8dcecaf12ea14db3c21ed74e927b0aa6262af9badc8a9599e82ddf6af40c8ac7c3ed5e4d4a781d851e1fc9aafc81abc6bced56555394f49ddc4b4aae9dd063646c45a3d2f11e9317f3b2631fa9847b144bd7c47cd53b2829cc7cae9318a8b72967299abe6ec3)
(k 8 13 0x1235505fb6cc38184bb0c5c982b77d8cf7bcc4618a1a6f0311a5b93afb3de621f731aad843aeda30c2dc095716efb3de622dcad275733913b1d5863bc8f878af28e5bb0df6236bf7b89bbec43e6361aa8c31f661cc561142759e8cf30db19cdc45fa7652ca3a9e6329f3f262248bf25cea45a3d8653e0e27ea18ef29cb0abd1ec31a69baddf67bcd4619823ed03c78c3b190e15e61c0c9faaefb3dc4c71eb190f6f558eb2067b96c9ad8c5b986451a661a1c40e627baac83a1e7b891305f68fb09951d4368eb9926b610a118675459149888a4e6de5573265535b0d8c365e640d86875c8fb073619ee30caf22e9461a636318a41d6e25d0361a1ea635c79ae47993d23e06bf33d3b59))))
(br 82
(br 134
(k 7 13 0x3dc33e124ec4b93aac8894ced3710ee43cf765d8502266bf488b733d42266b71b6bf212c380d341fe024cc9d16e61c04a1a6ce44ee6632dd6698f70f79dafcaf6791909399bbd016187f46d332138d5e465a7450e120e36d9cc05b741)
(br 140
(k 7 12 0x6190230c71b8cf4879864cde62a6bf1b2c3818cb2c25fadc89adecf7bcc465b0233cf7212a39ef616052219ef79886d8af67a443cd3b31ae8f3206811e7319ed64585023ae0e4de067b8cf4dc5ba06d91d667a76ba54cab1d70713761c0c75bde7b4104488153c0d079b8f344c245870355889bcd0709161c0d1f35)
(br 144
(k 7 14 0x44cc31eeb71013656e3ed863653b202cbb0a0444cfb405862bdb667880adccfa98a1b0a3ca99013648a3ecf7ca8c3848db5aaac66a265f88d0eeb7a7c69d843dd97531a675cbd6e32cbf2e28fcbdb641c89bdd9e9d09ea3f534bd6e6d89336586b915612ec31b255cf51f7d8cf83847b0c6dcdc6daae022dcbf7bcd4a18cf15eeb13abeb6e7a29ca1a76aa364cf838d953c6c891a756f3d7d85bb2def41)
(k 8 13 0xb0b6ca11868d861cde9a4deb22bc6dadd4236c277336d87f5b986811d632db661d34658abcbdb6618cb30d221b2b750d66c33d11b5f8db3bd8615edb3bd9e2ad6119f0f3bd6e26ec333c55972206c2dba6cc46c8d37591f13dafbac23d26ef618b724c40a9c4988553cf42dd7e5f4cb38a75b62fc93116c30ff0713d26ef693b6d9f410ab23d5e5044c6f64cd39a693b1fe82a92ae584ff5f2c29b157355f887ab49c873548bdc6d3693a6abf15689abd9e1b7331b67dd5436c919f741aa9574ce9b3926e4cd53a687baaeab311334091e275376d8cb7d8af55cf42bd57355b8392ac559b2ab9a49baa75913655d345b6364e6b24e69b312be4de724dd39a68abce6ab4115623e4e4cc4ba6d27818b76d87f49daf3d12e4e5274788f52e6e14f0355cd58701))))
(br 154
(br 76
(k 7 10 0xc31875916ea10c341eda53cab488c3ac8c35cd843e9915c6b25d6832510740d2240e82276c5b0c6430d564fe6e186c715e61aac6d98761b68a933c793e8c724eb99aec318663de52216eb514e6796ed916a53a46b301)
(k 8 13 0x2e43da2a3ae5e2e682ab24a8ca7c29f610a7b9cc456c646293d3154f25819612ac5ca9c69a7645642ad7d89180b0c90a321d6c17b937584a117321495f61f602b711b44e0e244cd7bb3c14ec314e5ba05821e68f206ab11f7d9ef210f73e84bb0e62acc944f98e3ed6f015a84052e4fad4808cf66aac22b03405866d99ea7488b71b2fb20e2b298c0d4e244b74f8814dc547d86cb0e07255c84064eb72661971380b6c48b3d427516e67ac223c75aac51e624c457d866ec381840922c318eb77d898adccf7b91f18a33d5f070d922aad618c75bbec6299ef7908af2dcf33ed039293914e678eb2bd6f0718e32ccf29eb755bdc315b658466aad87038c8b7226618dbb0a3c5f99e315865bcdc2447f608af5f84898aaf67850abd6e0d2c561aae028d))
(br 160
(br 76
(k 8 15 0x26647b2c22db24ae66ab0c58cbac95bbc628d929da634d564ce3296c1c49eba32c66a46ab92bdc5399632cab4ec346baba35d562775d49da7011d696a02fb2ca2dc42a9c5ca4dde256d947c936b8b9156d97d93749519818ef29e1a0615ab5c5a95b0380b0c47e0636457956cb7b8cb23cc38c95916e4eb34c386bcc3191e23cc7628c73152632d330cb5b9844b9335b9c45ba053a4cc3690b3d18f1f5391f24c81a0ea78c903928b929c6b9969d868b731c3fa843494218d3fb69848496ea980b6c698ab30dae257814fc5ba3d556d8db2be1a23c9b35e0231c8ca6cd72be0e2dc99abdeecf)
(br 70
(k 8 14 0x4946c98e62c244666690c1c6bc3499a1a404f7918af3de56ab153aea421269d92a1a4acaf0e693b5e02cb1b213a4d5549dcfe02365014352183b4c9ca4ea594d90a02fb0eb26293d76322dc66d1d1f16ec592865bae1af31f640e0226f094058a2dd822131f1170156b0c568a110d5fa763e16e2fc9cb1d3b0940e662bca715ecb0af99adcad0c22aeaf65a84478af5f8af65aa602424a7212ab62b6c6b98616e9d2a4a16d86da761a15e84b6e021cc62aacd726c95abe0e11b9da6c51d5365abdeecf)
(k 8 13 0x31cf725b2b136539198385cb66124ce1aeb2664fe02275d63ac4fe769b2c2a9c9deecb1524f5d64eca9cfe0247c4eb5ceb142b983b4c53493cf555908b93ad2792bec4f9332e492bad5649c66afa7dc9475c356ef310d5393f4058a2df034342073d539268fc257210aa711e53c7c7dc055ac3084ccd2621285242a10fea95385594ebf136c726663adc2de13214950d4e94d3ed8a1364fd6e9d16e39a84ad17e4cd36262bf6baa602db12b6d8c7508d3568db17e9fccc7f5491b8689b236d78085bc260e1218d92765a6deecf)))
(br 76
(k 8 14 0x1334f45cc94187099e8c3173558a8db172c392867b365b8113a8a8d99698126e32cad5bc267b6118a33571173618aa1a4f515818c58484ec650d13a628c5c889db8c95e62bd073dd9e314b0a5b15435b69111a6798119f0d968b90db5bc267a3bcdb1b277adccf92a84998cb33c48db235f024ae12b71335a95ac39ec045b8cf5089d2062d5262d5b2c326661adc6d942cfb082be66b725ecf30e0229c4ce027bb2c40aac65a3e28602db0d21b37158612acb3c35db2c3868c32067dd664a2465b4d)
(k 8 13 0x7b9536b99e40d86691375b9446ca66556de5bd3a36e6f59206998db2ac99a76de36d394ce6e2bb33a9cc45b8699a6024049cadd421a47be049160880954c0bcc65b3d530d15e2056e1a6b750899add521b7012867213aeb226cf0af4eb6c47d0156b0e63091826357e29e57bdc8f95efb1ef0115f071d7095b90715f1332d9e23cc13142471220229426e232d029d6d86cbecb79b7014258721186538c35658a13657addee3dd9f25))))))))
(br 145
(br 100
(k 8 15 0x3dd3d0897b8c7b5a9e61c4c2ee4e52527998bba08fb2e47da7c1ca7c3ca79323accd44d2715659af2997b91f2a29d8ab4eee226d4328751b28a12ae6a57d3b276c5adea9cfeb2c71364acfe51d65a793753d1e8fadca4a3e2857231ede3dd1fa98b79ba7df61519b8c3a793799afc47d869f81c54aca928d8bb28ac73ce2628ca8cfc58cbc4e8c351cdc59bbc5c8bb43861c7eae47cef9ba7e06284b7a8b512a3715345cd642c53f03166ef87c94122997b91f0f755824587375189bd953abf18a7b848a763e9f8193b53c55a660f1919a588b9478a55057e267410e666a6ca4ae56e4cc9b23e9f8187349c48ac481849d26caa6893a0ccca0c7dde276a6ccd412660f0d)
(br 97
(br 125
(k 6 11 0x147370a3588b99ac544fe42b8aca0fe99ac87f44d01a692746c4cc566a4251fa0b1c8a9214249ac558e11b0918f014563e9f26e264a584851cd62ab7)
(br 132
(k 7 10 0x4fdb22e63e99131a6a82404a2c7d4abf22a2f5ae26e4cd34a6d04a2af63e9f0d7a09b71b14d4688d559375285ca8b1f4f89f0934cd342349f8fd058e504a529b2f1333f5bbac47d4a34eb2132d333e9b13)
(br 134
(k 7 11 0x4053b11a40c8db68819d572a2d2426f03a88515af033aca3a2aa5bbe9371206546922a29d951b8d2562a51228084d91a455515fc0ca4bbd625450152d642159e4993b588992669323ebb2a25453b7797eb1818a580d0433c99d24a8c7c93779595154113358a34a0893a8a9452a6428ea228e3e49bbc60a7c9fa6e9396a4dd2752afe074d)
(k 8 14 0x15754c51cdcab242b717e8fa7c4cb1c5897b1b18e6d8c72ada7132e2a09571a693d3ea64f54f9b8a3c6cb292753127458c87f102bb146545364d55147ac4bfa9e8fa4e4a5c458cd62a4cd450776292623f452573758c945466a1475129f492eea3d656315779414bc5ec6c5293593d4c48aaca695a2454a1228d558abcd5473717a4091a4d95626d2657d7126f4d4ec6ba4c48a6c4dd22ab58c94559265163f190819b8374ec489373f26e8f58c557e5dcb7c9c358abc0515b786b456b737048cd62aef10251d37808c18ab5cab8d751ea628319a2957273254542b663019b881265155cc7d3f03))))
(br 103
(br 132
(k 8 12 0xa2a924e5455bc1ca2967132a22a2b7a2c3c4855124298dc68a236a10a5c6d434954487cc498aa345b2af48ca8a2057a525194c8db0d3a2a6469a9626434a149440d161f592ca9795a5952f5b97e4849cadcc7468bb5157a525322fca926263acc4ea92a9a8aa5102bd21a92973a2a661e41ccb0db59a344d93154946bd1665ea66274d0a15d8a5a6427576a5232bda294527462a8b9717a62db45154a146b74cd46ca13a5454a5eaec5ba8ca4932d32a2aba689d1a6a8a4ea518e51a3434d6e62a66aa2b7452db5510d8cd9429654db57bb294fa285fa3499aab6e3741)
(k 8 13 0x2f642296330724f15083d152752c348a94a98a4f0f1ee54e5a9e889cd450e27598a8ef3ce1a44e323dcb2cb4167132a727acc54406b30d0bd83c66f29904dda71380863cd46bcf5191172183951226b113293d64a4d361b4f0a5b292790a2a878a2d44a8ac4a8d361b331ae4fc50893468912749cd1562f7898b8cc466d661e3be1b2517a17a9b939336b85d91b9da6ca997e5957a938a5d1676a523661553a2b5e3218f2747cb6a4e98a7635d6d838996dc6e0246c5dc1cef0b183b5c2dcb1aee8a546665163677a94598bf79b361b41))
(br 109
(br 154
(k 6 10 0x92898ac519455ae2c4c54553f0313f999371536bc0cb9c4e9e4de83011ae5045dd3e428cc1c8aa3efb)
(br 160
(k 7 12 0x31cd70854cae45ba1aa520e49507434136ca30c2502514a2a370931a237654f6330320e81838c1ea30d52aec2057e205762fe6641e422064a16f1f1e73386a7463a36264b2af5194b496c860e2dd077db146b90317eb926ca586ac4236bf468b7408c74c89baa4a1b1c9f2ddd60bf8d909be957a9a6ea923743207516b881b5c63a77074d90732cbd9d699afd4b01)
(k 8 14 0x232bb2a31f40440d8a5d9019e8eb4f45d98b31496aa0f6c520ebba2dc444e9e40450cd2a110a4c8a92ed42a8d24a8d14479464dcc6124c6336513a989074c576236bf808815261a22498aee324e53110983aec80a331f5ea9457e9e7d9455261a8a8d75e89dcf499a9e53e8b0d1af150d72629b819f725b8ac4819518693743e4a40c2db39b28a1a2c2483c657a22ac720eb122a5bc05324cc9cc250d4654b59098c3ca9cb69e1af03998bf2a6bd52463ce4988b7a8abf529012257a1dd331f16e8088d4eccc5160e54d7abb84883d4d2f0bb84a66a529e62a668d909434bc97ad45ba2ca9ccc4263e2fcb799a3441ea2292bf99ac48098e99868bb13a62a3484a06991456bac64b4d)))
(k 7 12 0xb30b37ba7cbea8a506ce504b19bafc4dd7f1b2622f69a2c6b30f17a2f5664d5771316e2fc43cbf5cd65622e47baae6b15236838a2c1d13a689f2d5335e85ec1e832104de66a55f91f49d3e8a89916e5f9719da960e11eb32ee2719232b8a925945fd25622ecb72669d23499a642357e4d8a2afd72b1a085cac6b22fcb92831f13652aec9d9d617f5152cce9b0d)))))
(br 151
(br 103
(br 131
(k 7 11 0x46676a2abca5a77270bd848a7638b729e4edb12b1273b848811935d0c99dd3c8fd04fa28490a94612327d13a4857a4654b0999aec908a4a9490a97411b74d848db2965dabe9e52c4ad4b0d4868a2134d4d54193b4c40849a77455295d2f44d5774f3e8d322a934c93b2ee671314a4652199915515a6455219584ccd48cb4caea136f25a8ccce26ab)
(br 123
(k 6 9 0x8d24e4acf386a325ae2a9914a578af7992b46d194557646d1913315559f45999687ccc26566565412c61a4ae2b25)
(br 128
(k 5 7 0xaf952a52c45495f52d0452a9a618d74c899a7c4c4f545528a5a68bd5645bd356b4c94546d4f0f)
(k 8 11 0x2c54f15e93c6449ea65653a4c559a2c946693989ab221e9a2ecc3a0899b5d62242c30e2a09f49914947d76506773352850576cd162c314146883589414cabc589455393253666a579c344b5325152724f5d5394556d4b9292799c3ca4a9a5969656cb0d2c5ea4ebb998c724eb32ac2f6b252b0c5063ebb9d85dd9448d6541958bb24cbd26249cab2cab3a0a945e942142812ae2ceca8d2d647a6425eca4e9279ea9682db8d9454648115ea12a225e8a9c89bd16b2a52c2638db9896149542bd28ea8855bbca3b4ee629551b49454c6be2ee6f4d89951236bf07365adc48a62b3131b289332ee2bd226598c72857a27a49d3a911b665a04a152d642f62654c539673b698af35c4e8e6b3276adafdb6294b72f55765d361f09))))
(br 121
(br 134
(k 7 11 0x52561272a4df49c9395151244d3b7118650e8aa4d944891fa48c329cb89433364a94a293b47e9216a53dc672b1266a285dac69e515475c864aed9a172a72c587412667b93347e8a2e31fa7a262bd5b51d3361d34648c3588a950d19a38cd7b8c35045dd3eb759)
(k 8 14 0x2449f2844ccf729d5629d3e2b2a761a04658af6188fa7a662bd4e8d17e17f5944d862bc5c95e635548f53ac45c850abcc3a7935566662e53549c7f2354ec9089a0f35b08c329e5ccd4a7b26a224461ac496a6aa10c5ae9862ad13a7d46b29917a2ed62516a2326922fb45a09535ce621937107f589ef598a9452e2bd28a4c6a2c917a2a4a74c8b958d661e3244d6e7312e247e9a9ad445d8bd274b157d6627250a7a288f1729bd04cd17a57c9c5a97b45838d91925ea9e1e8ac84579324d55913b41141648b54e89da7abc5ec9ca0cee0e4ed312f44e97a4cd4b59879070ab3ebbc9f163558c54c51e4eabe2719))
(br 125
(k 6 8 0x4e53518b0f14e5155f1f23e49d7aac94527527a0852a745b95f1fa6c248789d849038fc942369a9a98a2f63e5066721)
(br 131
(k 7 12 0x2caa2af453576514b9d363e5467aa51715297a465353ed74564c98aa1a8c959534bd849512331faea648fa322c61a23ea52f642b514a4c8c72ee9a2053a52c4cb1e02294bb51e1a938bb2cac58c85d9845da74c590d044ca3e2f54d44d27848bb8689147c6494abb8c8b8d2d012834725b5126a93d6e434f121a084cc3464c549397b215c8c922b27488a5977094052728aa48d38fc8490c654aa7)
(k 8 13 0x2448fc6d0f13db0913a8889d448791f31b291328e3aa048fd46e2bd1452962617b3387d64bea7aa28994f65651cd7156c718a4e89d9ea9e374113aa196923f731af5f8996118e2653b3387d349a847cdca0ccc57d0e3e1355dccc9f0a15e932c718e2c4bd998a52358626735a794531cc34cabe2629c6baa45f952a50c35f89753ac4469ae266d71aea754d063616ebd0b75fa94a697a456d69928a54d6108d6b94b6f52e9a4f6b33387c0486a122954d22a2763f773b98b53c92a3e672128aa4a77ab8eb494ab9b9154b89d4ce4e1931513a4c9130fa4c99c469deae4268e30d319bc7d3e46c61a6b15494848be54469cc5864250da7c7c8da1b275393328ac328a4ec7c2f69a25e262364f091a64c87fa191346a4f0d0ee9ba6628b1fa8a7b251864c8996485ca666b15578c922acb16a99afca8cde1f03)))))
(br 154
(br 109
(br 128
(k 7 10 0x2457f373ec75cac589ae9dc1cae89f4c961a7896a6496d3d9e5acc311f336b83ecb4509d496a669963c4c75a2617b1329a89a658e18ead13bbc891a6ac48390e30d1ea5a2828dae7331ca2a3ea6194509dc469324894aad28a9fa2451606bf9bc7c44c713e8ab44889d3d42224910fb89a84ea29f074691f3ec7daad4b21)
(k 8 13 0x2652524aaf24a9f0bd53844d1d7646c30d8b375f9474dc53d4d4528a8f8f8bf1572fd3d282afd3d7217eb9a992714f319bc7e4a27c9929c53891262a79bafca894e28cb912e53ac4ea30d3746b5e2b0316e0e2b12355d45889a4f515c4388c548de42e6a35d4c899564a99633b49d4e46d6107d46b046290347d3bb88a7b09829111a52d063249c50a269393f47d7a55d1f52ad42963e968a5a28bd93a9c528a56b8a1a2a4f4117aad94733e5a5bc8f9775b1774729646d46e61275babd3e43070c789857c7c8fc1e423251f0c38f8b9325319fa8ec70b76188989a63371623258e264a75cc9e2afb))
(br 146
(k 6 8 0x49c2a66337263531865fae42fe6249df71b26f1917661919544b9c6d1e47d510e68db3ea62ed721424fbdd5713)
(br 140
(k 7 10 0x48cc4988c35068a30cafa9c7ca793d47eae4ee8eef03ec7c53afd862fdd61b33152cdc8f95e2bdef15286a9a6e54d37b69414deb24cd37282afa791f242af0a5de6422f6c2a5a29712a6a3d86770711eae8b32bd32304915a9615c69e2c2bb838c3778a3b0c5dd3c5789348a659f13)
(k 8 11 0xbf30460861304fa2aca748ae4479075ca4ea10c323cab488af2ad125955350b24b09427d8bf8d961144712851e44ca7a2707256f71ee99cfd568d236559723bccf41d2246cc3b896956466973615c54230caf2de6a522aca3c89a7eab1263bcea49d4eb9a8a6450ae23bd1319e7b2268d24ea7a7c819ee3354353b08f747c67c4c77bee62186ab14260ae47dae7612c260d4eb28119a2ec77953b5a2c9391f578a550cad67b0c5e93eb5898af2a6a750499a8266db45caa62eeae57c9d131f62e4506b6a9af453a96f2a8d160e205071225bd92569428f13eb92ae2b21))))
(br 121
(br 160
(br 134
(k 8 13 0x6113661a54ac89ba7866d9676a109cd3c5bced5e1a47f668b71049b5ca745c91f2e4ba1f43eaa48fae44d8cd5c92d548e6f22ac951deb915649aa4c2176cd23e30ae4a13a8b72ec999ee9b095adc8a47ceacd4ea045fa661a6bf8fa36958a7266959338dced36273450cb3b53c4a91f2a68a33e772d0bf8f8ef9dc946797f2b578cf28f1b12aa2c7d8628a30d43a7c7c5f98647e9f2b12e77c6d72b116e5f92b47d8229c935485f905622c460841154609a4961a4ca59abc95a669b9d8cf15b8fa4a95abc8d9a6eba7826c82b161a34668cd4e8c34ec67b34174ff45308bcb3447d9a7519a9db48a2b3c5bb35525b4cf19ec30538f8f753ccf95b36a299)
(k 8 12 0x324b92a2eb13acd4c4be8a75caa74f1022f4bfbe92664d144dd7e26d4e7dc6ca2850b24bd4b44e91a4e7164fea74d11b551825e96f2e553a688127553aac9c6c97220467c9d7b4583c845d98230499afdd61debb3dd3611ebb27a5f93d8fa9d8651447af449d3a8d13a1372747a655e4845d98b4524f5d15d4eb2455a349da648fa7633cb723f5d93a1c998d92f64e2ee769b07147956275925951a4cd274cabe0f19))
(br 166
(k 8 13 0x2754513b3d364a2a768b11a3ecbd2353e4eea6a7196a297ab517a52e6633cb92345db245c91ebd938fb08db7ac2a9ccd9a3ec9cad453af68b071925d88d1676b458f72f56a2ec63502cf61c4c57aa6314b89e4bba04a15c97129e93dbc4c5733754c4d97121d5e2bd7345588acd14b7a8b7713a7b2924b68ab128aa7d4d9224f6f19666cdc99d4d1a262b12628d28a326a2a493798c7e061fca3d45594c4a2a4e6286293aaf8f89d54d9ec91862e4b58bda3d16a213b45ac8f754e62b12fa49ea6545568d89c94538c3a28eb29c50abf4f11228f7358b0e722fc34ee7391222d4c3528c146d467614758ad45889dac6a2c39f94f29e61da457d4b5199853cec52a26c31d69dcce422754f13ad0ae227722c921e4fe9236d132e4c3a8ac64a53c5f8c32fea2b117f331625468a30e766869f1f28a99a9e61b3e570d)
(br 172
(br 157
(k 7 10 0x4cc98a66b120e93b24285324cca758a04938f749d6249d32b92664c93358a742c5ee33e27250c5275222dd0214f5322737514b2a75924cc81a7461a054a4dc606a661a057b190cfa88cf5289d25aa1245924dc5fa0e43d6e698cf54cb42659e5fcad630d)
(k 8 12 0x44ca49872708a8390fb193b330b733e6641e5650d331629593a6498a5643e6661cf793b2487a2633d4f95c345492b4cd2240d02246624dca721e3ed74c326e9ed3c778af838af87ccd922bc8526e999153164e95a4462996814c9451eec128a61a0493cc57b1924e9b89d878679745464e912e28121e89a853243c81285315e82f64e5ad730f434778cf5164f1358c94939863ec9d9994f14f2717333648c33ecaad3ca8cb4aaccc32d1f274c8992a2a7cae1a2e43daa24dd45bb89d2f6a6297274c4b958c3c87c3493a8a50945285315e94564847b64a89b25ed1563139286f29cc314f8126ea2b04a9a2661d44316a244c1ed3b2730d22991024962620586bd2664cd27489334091398a963347))
(br 157
(k 8 16 0x12149495a428ca4b9b1f6aea4a4355d497367b23e29e3290a4b5320686b0c8ca4a43521469253ec90a327b24292a368dbb93946d0d48486c949ec66a623f0d61dc486a32276425153124a4950d0a9ec485ee5263e576b657521a8d4c8fa4ec3ca8a7a4b5330c619ecea4652524e8ca424521ac322a929eefa4c551465252930d46e24988914ea36545723dd45237498698119f1b186539cc99a629d8cd9483a264cca8a453a8d94b0a3332674526f498688fd2499a7b212624e61a44e8a9ec6592a52363eca72a749c48b72a29d20eb946eca23f531ef1bb88c357461cb499d14af85d96d842fe3e29ccf8dd2445a664cc5bc7e92c922ab98b59c89b3be3647e6771869690f78a8c312349868cf89dc64ab11ee898814dca2c9c5794552c3d0728b138c9792d4fb312b8c4e42bd)
(br 163
(k 8 14 0xa73ec3e9325d2425cd4992e5492a1a49531bba3499a4243e4a8cd4c8990d8fb0c9ca429292748493c6489c96ee4552110393c64a2a9325a99194548fc35877d1f64fd27a88a115387a275121f319293d51493a9cc39092d8696d10fbed15318ce2499a6253d3a8d91f5c9458694521ac32073129f138cd944e6a2515134888f44e624ad335261a47c61c8489aba4cd515f589a2a7b1964a94be883ccee230d131f7311333aae6ca53c9691f2768ab0937a4d948f98771868a8c3c87937989734c6277192ac423d5e5f64e29d512bd864e6265445ca627d931153a8d1627719295311a47a9cb528b07153a2ae2618c35ac4e42bd)
(k 8 15 0x4c4a7ccd0d139a790fa2a2640e632529295a6244d0f25b032869fda4a8a074923f319292d51549868aecb53d8c90d29cc321e86c94fb9090d4fc8a94e7d987212a247d2ba2a7b19342c890f90c96fa0f798c545551a43d6f2121e6791353d318fa6f252728993da790398c66e2c90c3a2a363ac53ae345838a78795124f0f40ca285bd16437d26229ceb8793989dc64a5753d087c8495d468b7d13da7a63718caf4a7a6243d6e5452b1ef3164913514619c4839459ea443dd7e77a273121e52e265869e6468a1ee8fc0d1398b24516a26091f98af6323ad45524a7ac253eaa2468aa4b245865aa4ac61b65))))))
(br 131
(k 7 15 0x272a2d04516831f4ac4e57a19f654f6822f4ada7246eca9ea8b41152a2a874d8f8bd5055995959504a0d364f0914e54eb249d63150b13264e2d4c92a2a5d34a5a863051a5bd063e26475d06570d14d878c98a891325411635986cb49b92227a813057a2eca76486928aa9c9ca9cdeb247cadaa34528a9cd949bcf68319)
(br 125
(k 6 9 0x455372429f21e84adc92a2627e9b21f598ab1c5049d84a4215ec98ac9c5a95a4044ea35272a55e264a5324a9ac5414f9012f5155b93d4254f1f)
(k 8 13 0x51446af46389d868a7276faa2d0469952a1d3452cac29298c7d3f5f91f26250d94b2dc57a2fcc527a4ea9c638a95959f4f2ba316cb3f17f27a0c6c8d9458f91b999454c53a5c48114298d957a2dc8d13aa934c8fc844ec9e9a49c9dacc3c4e5316791f43d7a11acf43eb243ca8a3ecfa6c4c2c69a2ee825045498b4d4e94d9b8c5a28af2fe564253128a990bf32d33a6a944c92d45ac49088b9baf498a8b59878a950c28d4e30c61a9ecab12ca35ca54b5524c58a47ccfa1af433ceb538bdaa49cd0dae30cd755c69cdd7f418d8bd56453516d71329f162678a95297aaf89c04868bd50e36928c38a8a54cc9ed063246c8c9018dcfc98835dfd438ca4a315418dcdd7e455311af2d878a6d442668153c64a0c945295b53c264f03)))))))))))))),
    (br 82
(k 6 8 0x112912e4bd0622e87f44aec972468fa8e39d0647cbb48a9c619a62edce34c5be6ec38f8c32e62e9f)
(br 94
(k 7 11 0x1826baca1023d136c1acc949398e17d4291a44c646bc94a35109b9396735cc7958c735d764dd2f24f6db185f137671af51a391f0fa5c9446ba06e341126599634188122576234c1505114f89f2ae5620499237614442fd068f3d28635cc71ae61b09674668227c20d06a345)
(k 8 11 0x1170c165932bf09b4f85ca7d1a524a3acd32c708d5186d2554e2fc3991e9f6283aa444ba144f53e8d5c83893693acc255aea712227e924aa8d3246d171c43b6832726c6391e31d3e53a3542c3089235464654e147270db254f849b0c4dd3ebf4c93d29c4db1c28d224f49ba77254fafd3a0eac331c4daed4255440937498814fd0458732c2abb3d25f451a18d98192d2572e725e8c9414957250d7616f9991927e57472a2489194fcdca898b2f6385266e9f267478b85092ac70c6659519f919479769f1225da9e3e194852344091ab91715251ac52aa75a56205229d1022152295a657eab))),
    (k 8 14 0x2c4a753cc0ace6356b9f981a9d95551024cc99cfeaa31cd30a98dcfe7a5c4c754e9b691335c8d35489b22e891368d6094f28ea7dd499a9f711a74d17a67967531a68d8d359c5ca7a4a496bea1cfd621533f19f174344db1d226848b98f7113e5b962a68cfb8c34b898ea950ce44cd522cd7a2dcbdaf4a51335494a54cc75edc50239d172a6bd60859a673f1971718e7399f0d5088bb3c83b1d0d48d6445d6e3cce75498a1ae759b461e77a51ae855e85545c69a154a25f69456e23cc62a9469572628a745d4b711e652e452227eb718e552146798e59c54b8ce5422b67d1d486a34488654c89953f4a3d19634e2e23d6635d7a5524a4fd4e4c93d8b83fa9d17cc92fb490d9c9b45493e59c556349),
    (br 82
(k 7 9 0xa1d4453e922057a575379f89fa2c54ebb4f95ca49193f15395a2eba4fc939bc8ba78b12c242e548da4e9bec44e96197a6f5d8bcf44a69e4bd29ae8912862f3924e2ed3e27ab916f2928753888b327d11a8869acd220c54325)
(k 8 13 0x103264549669f0b929ca8a66525dd479293b9189f173234bc4ecfa22d724eeb35d2729b9299dd3e564a44eacc4eaa440923a7cae921332b17692a7caeacc5caa67e59495d345b6c24aeb33d302b093d50d245091f398badc9c89f94929958c11a44eae49113e5f939549f69e48c2e6575d21a8d93b95a474f45865a9a6929a2fe527d245322cc86c8c86ca486c9d4e21a9bce4699395cd246596f3d8bac44098226e54eb325a884de048dae27d21a8bd6457ae672494c0a4ab8ae492c6c8bcde7a4e53d2c4b6a6f51a493f132a9dac5b982a8c949ea9251d3fc6a72a8d3c599634fe222e6e257cb958937a8d7652bd))⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem bundle1 :
    ClosedState 0 238 (0x104040000000000000000000000000, 0x10c1049000000000000000000000000000) ∧
    ClosedState 0 238 (0x304000000000000000000000000000, 0x10410c1049040000000000000000000000000) :=
  ⟨(br 124
(br 150
(br 162
(br 90
(k 6 8 0x4854105bcc61f650a72460e2ee33512a25ba8289015978519d84524e8797772a094143ecb010f2255018389f87a3329)
(br 66
(k 7 11 0x2a290c0d0f0c3a8c1c379265050264c04146a270c648090219f014a90f715924c9144f966648af4c8c4d45295c974649479089144889948af32499a46031d1817ba0e3ed078e94f2078f2636b283473263640531262b3879315464765)
(br 74
(k 7 14 0x232691f643ef248d3a4491d94a044ce1e8d8fb4bc93bde3a29eafc3d271e69992f7dc76d2074a903ad29a4c9c08f72372f0fb0e8fb1cc76925e50f60483d96530118651c95cd61a41ca3cd47bd96366550329f65919790bb30e56335129a13f07a8a8e28f07679510d2a7e04b5de60226b0712361a0483a468994c84818a7ea51b21f23b2cc497a023dd238698f1ce77d94b6cd63741)
(k 8 12 0x51ca4893a3691326f3514a41dd0e2dc6a23c9a655411f5922dce15042de0f21349015343db847dcc4f22ac69936bb21a5f90d3eadc5961ab3408a309a1e85d2cd44b293b3109d86d05324c48da1ecf20e87ccc90cf42dce21f6b73c88b4cd022dd073ec05524512639d86196bb20ec34f93333d663dc339445f9a4bca055624c815190116e1c4892ac42e10e21c4895d95639232606024a5799090da09a53a41d410c7499314ecccb2cf45f98e3ed2741d6f015491b05dbcc84b2d45315057265))))
(br 170
(br 74
(k 7 11 0x2b22aef275224308bb2ac5d9d48940e04103170c31bb290345ceb3126aa99692a7a13a9954dd1246cb5b3ef21765bc1d0f19583a246560e8194c84579076196e41c5bccc83b0cfb1f6879a19090f626521a7034fca91d21a9b1f68da1f4fbc96543d6b0120e94883b0ccf2669920ec94a63646d374a6421c430cc2750c25a94495a661b51)
(br 66
(k 7 14 0x33c2c966ab14e8ea8c70875d08e1b2a7a2acfb80903a8e5440d74348c230c923bd3d268d29d46a404c938de427d864055164a24caa525e5298e8810a448de6caad20246c89a886970901384709248be6529b295138453e64494a4bab509a5e70233d29908d357e6246ea2b9136449473855136aa39179ecc54e30caf2ac69ae59e48e5299)
(k 8 17 0x126126610c2cf19f01408612a2cf15199a4cf2a911740ae4408c28b8cf7d85d45921568a3137014855164a2448a3a5e45d95b0740e422368911b435223c90d4c8d6a3353024ccf7d0a7a3860246ea24056d247512095909353b84a4e248dd449a2acb33883facc7717e598ee41186713089f14eef21e869338da6c83987a8934619c6f213ec313ebb14653b244f99e64de51220468642a88a420643795690f45c43d21bce4487a425e5038119f311f656d457234cab31264522708fb98aa2cf19e99979c09697090da88fb28f0346e62a74a5327521a448bb0baf74cf024cd0f709072374729f33908c48bb3df42750ab7b8938794791a37659885dc1c624a24cd473ac36a241c2249983d465221e4fa1a790e12e8d33aa4426a2602b5)))
(br 154
(br 148
(k 4 5 0x15753edb211325a94f4ee0f51)
(br 168
(k 7 14 0x15b2ac2ae3f6324e8f83dce2b7aac8fc6ca7a76c719e95a8eb9c88f32668ddfd47bc82d53e930726616e795a8512547b884dace55206af31865a9d53213e739d57227ca7a67b1166559849920e3ce3f792f226533dab4a352f227ca24cad461a55230d1278f907a79474ac95d6cb798f4fc891b17f9399baca9e2aec71fbc88f8b45da3eb9a4c0c3ec4892b4f5d9854359e41d4f11)
(k 8 14 0x1894e4c4d3493907c893341e42464ad70da48f9c3591568888190883da486d64479567d6c52232290a44795a8e12055a5a5114c886da48dadb4911f3eedaaec84869225756a4cc445b61a2556a5b5325b5534130e84aca1a51c8db3c2459f892c7698895948c99c444aa670d2da86c6e836527240dc22071f33cccd355d9085ac0c18742256caacc36828913e564a246d0d4c8c7434d249d595a85dd75651298b2976f4649dc3441e8f1b3a87999f1b448fb46c799f747107a3a9c93a3646c917db3cb190341e9f338895b58c8cb3c58e8641e8f69069488912255b5d908ad28f2118f1125ea5a670d2b69395bb1c6e8379)))
(br 90
(br 178
(k 7 11 0xe12dccca1e5063640cb946e8e31d1ba8aeca9a565e61e28f418d90391bdc8d9318797246dee222b7539115dcccb4881da559709035b6823bd0346e62a8c7c55a223de361874748d8e1ef1f43ea643d1b9bc048f923a88f32260329)
(br 186
(k 6 11 0xa3013521e60250512566f3951c2aca6288969244a3ab33144541d09122cc4d93e790abc49c291226025b541bc9d498912246f34d)
(br 194
(k 7 11 0x3852114f90849a4a8228e90db45dd254130e843a93b38b5d28e86da461aa7493c8c754ca48b4b49532ae92754896927d4154c0488a0e41f12a08889e4488b72a3dc80a0e5c9775a41d1921a9309f83c8c3dcfe97a334712773c44ea41e9b5128ea08f343c5ca374728f01a7951b19472a2bb3dd019dde4a888fb0c993aa9a89)
(k 8 13 0x405312db29342bc907a8951ac979296a9c05512a329b6974c4a62bc95126f896e6d2244e1ac96b26347121a58f3a89315468fa1131a3ab6a9ee490a3329566da75112bc9114eed25e5910e4993848da228c97495a3651e0e386028c9d6a24649bb8511aceb4b4907a884cd46f25451294d345ad11b48e1ac9a92448ca82386d22a6e1c0ab275d08f7282accccacc7ef248458cbb86d051224cb1a47071ee83c6483c46a22876d075a4b84d4a2f410b7b1a33519489316ea88b727c5a27cea7920e6244fdb483d44ea9108aa920ea08f3b6a260395))))
(br 74
(br 178
(k 8 15 0x41d2320673c7c245ef172224cd03989174063e263170c248c3c67a67114e895c5d231ee54c745bc7d576f0c3605224cca922e9196da39848ba04549468220e79aee222a60248d3b3bc95bdea30d147679863888f9c6a2244a3a9f0f28ea8ccd3651d0f698cf325de2bcab265531b29e435434893346d0398887aee2240ea23dc8fbec48d3e03531026994307967ade221a7733134f102ad988c32a47dade0247ea33722e99a82146a228c7f43e0329)
(br 186
(k 7 12 0x6144576599d498a834d11fa0e54bc94d308d3464ea3ed3343e028f22ead9ee8f91f41e0220ea32835728280ccedeab05a60501444eb0d1b52070247e82888c329287e54a7d351d80d4ca0893d248099341ca9474c498a4f494e41c977413aa3b1b)
(br 194
(k 7 11 0x2f26124e8c9d483a2351292ad89f3269f0108aa0899aecb33a94f2038154541a6a74a8a022c751d6933464ea53d1fa69115263a40c4ea3253cccf71f67bc0716ab22224d2311fc4a227519e6493258cebada8a72605516b4939d6826054124f012be97d46931b28229e93d260246d19a89412036920680d2430e3288d44ea4645ba2301a69695263b53)
(k 8 14 0x47cc90618891d80de48faa6624a9ce92129f53c896f45ef38110747ca7ca6424ec799775b88db43a94f2775b0c23a96f4ecce22204435029d1d7022ec5d94e4ecccb7aa71f9092f50ca6aaead8d3a7cdc9ba865353ba7dbd0d23e879337bd4e03692a64ce528e97b6269e1026123aa79938124e8690fa9da589809a164440c0523492ae4347530a4214552184a32a481c86da23eab29eadac70d21a81d4ed2204c90421d2a7034112219f11998bb8f881bc8912ec5dc45413a90d505135912b839ee44495c1c8ca0e8f12f83a76de2671147e6e40c77a067bc66a6282931ef6b19f11203232f2c98d83c9465351))))
(br 66
(br 186
(k 7 13 0x591c4a72ac38acca099256461d0502ad22431c6a38911566f230a44a0a22b90a7639729913aa0941246f2448e15046799353808611c448ad249101569224ca0599282b93ae54b1a8251d1b98880d3c8bcc4cc9febe1668122e912e457a65a64ec56c053120741a198123731505de4c539102ad0ea91265c3651224ca026262228691406f238501b4a72246b31d)
(br 178
(k 8 12 0x7f0c6e1282891014d9e433c7dd0d3622f5f0df433f8495a5c246dde8113677912c906988911544c21bc890727917669708832cc9caace22ac3ed769b10f67acd029d1074d849b0d4641d0345d56204e11a55a43d175991746c81a47990efd292461c354e912067d87f252a361931444a89651d5788332c7ba529b55a6486a2e2472219ed317646d9f4319e9b8890d45c410c2b4a048d9c6820ff170c2fb28703989073dc61e9f8509a38e4481cc6a2b9)
(k 7 15 0x264b92328d9014665e931225c933231734723261a9ec914e105724cc4453d275cb03411019d8a72e65e22511a3871224b99e86148683790e218e81569224c94f43d275cda4708c0ab5023249120573490ab64855875c214cab2cd0213a69242404e1b4969a09016069281568ab2bd324509f186a72a2b3488c72bd325049113264d45725d17280a7212456c06931d)))
(br 178
(br 58
(k 8 14 0x30c714daec459de38666b320e3f9a633cb34d8e72234f4cea2ab1036185324e66a32da48ea2308ef385512681f3bc81e643b92461c34faa713e22c710e34111e4dccc67bed76324595387d1fc6397671558911c2811c279a4c38aac53a7d669d0622c8732887b9de708378e4fe4922e77917708c5020654109d4991ba3b84d227c4f99e9b082409fcf2ad13e518e161cd740d4e236e1569415445da6d92891a65ad295189b40ce11a681afd4e5451d27c79a0e81a8d860e351222a89fcd318e9b559111e531544b4b855a9928646cb6a0702104a19a69119e4e9262260486a2e6123f69a095f1178da6e6228f071f71b177111224cc36a2b9)
(k 8 12 0x47c4cd234daec1fc9b288f726d02384d2ab1de39cef40a8c779862ae66b30fe30cef2887f34917709c1136708c4c49013847b691867791770a450220288adc4f9fc1ca6cf2ad16e8891f12256c5c99c3c8b915c21dc8916e5d9e43c984724a50d1c4c8af29113e67c44d29d2a66b8fe31eb612731505563de3619f8113767cc42de66e1878913844cd1bd487b410a35186863a4cab27e06206ab1e68b2374119e63bee02a920e22e94a0702624fb19f1b40e6257d1ba0907a889127622b9))
(k 8 17 0x7110e67becaca2298ccc88d0445a82bf0d2408f333d264facc888c22ca9c8c8fe26ce2ab31270a223898131349808a1da74231e7a4f5195a48bd245f96652d69da911d0a7a30ce1808d44fb124d2d2aca6271d88ab24c51821598d48d90455a3671309116251913b868cb639478d8d48c9345d9c6f2911923249b3ca624e5c246d173268219e5062e40d8649186558c487b02989e502ad13e3ed46564a3de54e122a7649591474156a24ca94dbc90d2070212469a46222753d98a82b92da436d2a4a3243c81c0863da5c21865ce247d91bd0db5492068cd366240d1ba08c72e62299))))))))
(br 129
(br 154
(br 168
(k 8 14 0x1b526a90e2a50ea20ab43f97247ed235cc3aba8a998832b4389d58e99145528ea8913231d3e26526648339447ba64c95587323cab528479723f1cca735b313135520e8d8bf8fde4ea9115e5f99628caf34e9da9c4894a578d90b47c8fc6c799af5321745399211224f15b531328313e52c7d1e2bca51cea92b43e94a18cea915584fa8eaaa6464a241354e186a72acea910f66193e55ab58e1b46998e991267d5c8c4998e731e9e4dc5598e99d3ef21e45195a991333aae6c253e7b1126e3dcbb89a222fd073dc62b1e364dd4f1cefb54e4653d7f31cb9973aca9f912c6a7e163f6525e41e4e14f4f918bcb1448aee3629c639222d186a7df46bae63f49)
(br 162
(k 7 10 0x29261919a79a9aecc4308611090bd4d84ccc8451e3214f479085d9844c98a3d0c290ea4c9b08dc8f49ba67a932683791f65f682524bf17664d863642cf7958f789d944a89f408a57089551e423de8289)
(br 174
(k 7 12 0x7d156b916a990d2911025dac2265c228ebb1271f26e6bc2d2220499a16912c29930838a94e11cde457d63978a79088f26ec78c90b938ab2ff311ef418fcf48caf213e812e6425dce727cf30e2bb1ef559889948519b0b142be43a94b514a4fb1642565c22ecc52d6c232424a94b5a0a249b9793de362fe79cc479d063f65)
(br 180
(k 7 11 0x29c5a922bb24ef747d0b2263ed339095331dc242e222ed2720ef7157a0c7f427520e2ecc7a39197b8bb4fcf799927858938a9b86c64d1c254cebb92c7498fde4ada8e4645dc7dc249d19b088155485d8e42c512224642a085fc2c9994f212c69bc7f7242c30e3e85d8c90cec48d649a506933d26626e5d8bb63b849fd063f65)
(k 8 13 0x70db499a175523e998b1c7c5dd5742750bb1c2a7a397b50d4f28f418f89399de45791ba394f0c3b6de54d8f89399a168928e47d87187994591f156a7b1927699632eca757cf452afe4f4bb4f91f4f57953561b1961a38adc1caf28ec72feaac5095bc93349cc72fd8a85947498ab46d4e134a39d447ed6618c7a7b1439d5647d8e5ccf48fa7e446af659899904cb146255ecb3112a0c8ad2946231d537909930d2559708f715ac72161ae754c9121551a2ccab4a8995a9842acc79e861207425bd1bb2ec444889108892047a56aa6823dd330615da66750c28913251d335a93346d2b652328d91393de4998bb93cf49387920e95225763de5646e8e3dd47b1b16c375)))))
(br 158
(br 140
(k 7 9 0x274e754c4f855df53227d1a2649dc2a149889341889384a94f9216168ec51c2be8e12451e5d4732a28fa99510ada8e54c59b87ba44ad2ed56a52fa2ac8b14aa730e422a77d29f47988b1c8cb5e56a345)
(br 152
(k 8 14 0x584709569d23463aa29909ab913a2657231cb94689d2b4b913a992d751bea14b08992aefa1251146a9a5c6423728dae917485515774a1337d1334d3124c92345efa8527e8bc46eac526614f7d4e95948d562ed63a987b8a947dbc40952abba96f176ab2bb5362a9453d2f9193f317573335d8b9752e55d87869ee55d90d543533fbe90f55ede5c96363ac21a1b99f71743cd0c7ebb651320d791a1f4f3ecc3be8b5c2c35e9e61a67235286bd3ecb45)
(k 8 15 0x13f10b3329643ec658d3fc68a535d55a8c8caba1e546472f186428c3a29995f461a3c85d1461cdd4b2724687cac619ce28ee7a786917e9991f29d1f6f1ceab282504af1868fb79175594114f3b9b8c32166958c5f95f3b1765fd3ea79533234a4e4de77a55285da245ca044f87327e76274a9c3ca6a7c57b0b47a78a5206c7b90caa750218657a7d1223d371c481528c44f91a856295f50553147b795f51f3248e6e22c55b4cafa9d3eaa2acc797f30e4666ce7b5e547d9877d147699f642d164dd861a45fa254ea5a2c84b1ab21cf51a789d264b1a15331af2bba95db29992576329e9fa6695dd45593f2111a4cd458a4ad2f1363151e48d2f55dbc90ab22ecc597d4cb1aae3164212395a8cdd4b11)))
(br 162
(k 8 14 0x12725f130bb7b94e30d7e4bd8f1b151be87bd747bacb4fa98c71a6bba094f26e97afca796b5f8996bcac6994d5f9af27858a714f7d21669d94a79f75129e99b14b5a9e35eca3dd4a9d91880cbc6290b18ec5a7a672316a97d34978b0c9e9f47878c339c7ba64a9aae273119617461e54a59d92fa992fa6852afca735e16276a0aec93c2c93a6ec5ad93b07e228934a889268834bca1d4d0abb29e61b146bc2ea216a61dc462e254108bc525698df45d96a53a943155fa7d368f21256acaa60c29da092b27c4fbdc98a569da82bbad92b43c4ea6ebf14ad7859895e4c498649d37bcad2acb849d8a570e04276d6132c5a7cc4bc88a2769b611c2538d74cabf41a38a526455899a6927ca92bacdac27adaa9b0ca3b2b4f1ee4aa8f41a88649af951325d1ae73975a0a966719)
(br 166
(k 8 15 0x296c52866b93b57e2f3310b9b8acb9d564cd4f4ecac2658a30d2a5ac9c39cc24c8c91845fa64ea1924ed7454e049bd4487a6639ea2952865cea275b28ab156811ce790f2950c727d023ca749596b558409f53ea90bf418411753e2fe5699628c542d75157812568b8c5cc895c08a445d8a99aa8e10834cb14c0aea266bb65143488ab31d32755acc4959135452a4beaa4ad2788957574bdb035521653d8ebe9c1b7dd663412a2989274ad374449bd8429d3251d53312ae63937cea23516297523d695452a2ac4c8c2c50c3792d2752256b1913e2ed33559335f51e30d33b0861c7d335472a2a49f18e81286998c340dac6392f44a4d110aea7d8f47628895a90b51d01266a3b16ab21)
(br 170
(k 8 14 0xc4b14629174089554973990bf619c239d562ad1a610c25485d2947548ad44dd992a58a9990f52cd785a64268f2567321614adf44a9d42ad0a8d308e12956a51ca7a6685b1533751862448d5588d1d43a92b65266b995746e9e95b14521d4c32956a17e5ac2c99ac653e6e85b15338118e55853b1c52315334ca164be364ce27512fab591b296765c56b8590144ea63de5f5d055c069ea8917a394f54c5dd4463d1e5e51e565442ae9f5f1c2a7186a8ab66b68ec59b8a3cbe8654cb0d44b0a5eaf99c8430a664bc46a6fc912aa9c6aba2fd13a88a72fcb6a17c9246a939254dd446d7442e3781989331cea3aeca3a9e4341)
(k 8 14 0x13b4bd3332ab292752d4422a6631d1a204709144ed3ea3a358a4cc99e545f65e99e14a393e39d02c5528ab14a692444dd4a895ac8453a6ea18c5276664cd37a893347ca896b37acc648b861468859ee99887c2d3347eea9d25ebf96bbad454a21e27cde1e5262ac9f40ab28d292b8ad685881a990b97881acdf48b916998c33895743cf23cd32a5628c518a70df4a55a87742c8ba6c8fd3c8ba16ad117a189f2b6161731fa89947ba6654d1b287378591f44ea2a50fe638c78da265fe1e45c63d4e3ec51a66968645dc22658ab5b2cc4beaa211a615f70a47d014444e996ca545112677511b90e1451a2365529014656b41))))))
(br 141
(br 170
(br 164
(k 7 11 0x95b14d325e57def0122e95bec2650e205669bc3c98a031d2668089ac1ea24a6baba9019ccecb2a02406825bf02406baba947a8a736d276314ef3ecb2c3e624d4f711a9ca6acf488cf1e68d50e021df8d21b81a0877cd6a36311d4a602404a598929b8aa345)
(br 157
(k 7 13 0x16140446b92585713cca480a1b410b3998c911a912667ba06f26855d0f2ae9174ca9499c8cc9988f726731a0e0499981586f242d7198a83752d6d08c3576626ec83aae6a0c30794d4499ae25e6c2a891d3de0229682506534522e5ae0253ea24fd17a08933247ba9535ae9072cd6b39)
(br 101
(k 6 10 0x25e25e9cb15478bbec699330f256a88c5a392f43e6622543948fb5db9c4d8e7438814689aad526244d0a053555bdc4b9324c42ae9e978b8a721aab7b92930c20662992ad7f0b)
(br 171
(k 8 15 0x77acc97b1c52b4c40a822359251533b5a8ecf20e63b0cc0a1a5456f90917989519a90723652e710153d13909133eea220d1da28fb5147bc07363bc98a036119f4f224bf152ad242a8cad2e5050b23b3122f2bc09514dd4b253454d6ce60497c4d312474f99a4c90a629993f8b901514a8cc65e4c4839df452034b948bb44d311df292a301436824a52ba39515766aaf262a08f3177b35290b5454b217410bb7791769ecd265c4aeca497a7f2124341be929256a8d1497cc480a1b41b59294ae8e5b486d4485d766a77)
(br 178
(k 6 10 0x4fc679270b29f2314f77d4c5d92b3086186a03412668bca44a9793dd0251d228085fcdd3f12657d3e6228d33a0e049198e808e71ef639a8cf98899c1e535122634317989015a87dd8c9bc4e8339)
(k 8 13 0x4344cdde5f98f2f1de3ed9f0f0a8ca5de6798f4f0f35f8fb6790b4cda663c5c7791e505336797e2358ef726a988fb4b921cd93f507024c5357b887a2f315c498a7244f0341ad981153b1c8477abf31152a1ce48999f359995f137c0c756d5168e515132273135626913b9cd497a833926aa2c36a22d4c32ac40c3ca0c5c44aa30794b9c4a489ccd479093522721b093351d2926bab676a24cd514a6625bca3c4ca2c349cc5e82544679bc8b951988f7388f780a94798bb41d564c93967dac53e625165e2a77d294a9a828d9c96745e5634d5199a4c52912a8b2483a6644ea335b993726353202998c598c5c86a73411178ed1f02af))))))
(br 162
(br 164
(k 6 10 0x33d332caf72e3510ab5ac93325ef0125e9c90149e3a19f519abec1153a29eca528c598953294c99ca3a2650113280a04e194c3c9996b12ae118681948914063a296725466b07)
(br 101
(k 6 8 0x9310f629335d89153b9c6298e5794787bec4c89b2650e1c45aa652624d3546556f70932652e264ab7b85aaec5ac3c9bd1d7f0b)
(br 157
(k 7 12 0x3dd0720ea88bb779665045d5953528e7ba96276d19ea897f5457e545662fe0243c5dabf9f2f37552e0e57d7328ea934e27612c253a023dce7898c783d9c99933878e7b190f5459241d67a3c64a09ee3dcd3808c93ce163ccc9a88f334cb3b0cb3a3cdcbca6a39cef5a8d3618f7406bb43)
(br 87
(k 8 14 0x839f6ab20e9926e83b0c2ed8630c8ea66fa5d095678bf2ed5661867933295052f1374ac771e2a44ea1419d9e952d6fa6f176999571ef4f1ef37a09011ee5dc644c9e667c3e5226480b1490a024066e958e9013dd5197a4c90931999718e8f394838b9e823dd3397a941853a4749d2250a3bd4ac920e79907679075d8fb1394ab3c98aeeca18ab2d05ee20ee119297d06664c65244c86cacbb326a3352428790179849a6cbb7b8cf2660e21ecf14669c1cf3282f7c090f29707136f7b29074aeae4652b1365d9bc61cfc53a8dcf47)
(br 73
(k 7 12 0x94a0285a470f20285cdc80a672f043acdde3bd7e639294759f4f1e6948a7afe162cd31a9a5e91a3af72527b9352fe6e464bfa386395713978b54aca787b9c7387db3cef216bf9b8ef2fdee3eca9a528ebbc988f385bde9e172b8976cf2fe8e2e69bc7470ce479cc44cc9998a032987d942cca3bed9e3dd7e33c8cbdd1e3ed13979314a52b2ce1e33d0b2829ab848cca5df57)
(k 8 12 0x30c679ee539446799233cc7cd99c8698e41d867d2164def2326c3431023794a64c0426d72122c35195626ca3ad4b9186a50959a90256d4aab6289b465ee186951bc48c6f43ad48c9e643a9440922a326a5293340aad765045597719177214e45dca53a32547232914849aa1b5117e87cc464d054ee71e62e4ab6793a7b8a0a94b55d8ab30d4e2ec484df7d06f5590b615876b1565c8ab59a04639ef2320e95d1c85a32c91ce61966a54287997ea52646994e1bd66cf17e8390695a3aab1f6678d353b0cef57))))))
(br 154
(br 156
(k 6 9 0x3856112161df4a8dcc67d2c575125f58aa89474fecb412eab095b51d8a57561449412d6ca3252728f63a8bec2558a57d5d908b6c86c24ed223ed5da8c1c4496b506a30d)
(br 174
(k 7 13 0x17933c93a5f51242a8ca4489572b7b13397e49d41b78fb44d26a1848cc507cdaec7d8cf3de26177732a2ad2fe3e55c57c4cbcdb6b65e5659bbcc9b9f648529e4863c4c67d0d37c38cf5b455dc3778c8e1979414448f98f1324270ddd27add1c4bd5e51e3e65979b2941b98ab1c2a0b9cef8c9793ce224eca9c7c5fd0e1647cb9b3df7630a344951229655e54ac9)
(k 8 14 0x10b2a6a5aaebb1e6ad21656c6244d0b34a23632e6889333ed1250d0b27747bc8ef41d8a28f1394d84b795352cb9d8ef244d79bed044ae82244999544cad4b094a8936298b322d499308934c5113c92275d0933232ada677f15e778f74cd77630bf88a66f326288cac4aec2a4d1d8a263111239993fc39137dd849dd2444cc24c513d896154d06ca5cd3f1e6b513bbf913798fba395b8e9d46196a4aa24a49635263e49e7e47cbfa3c440b4c216a61cc8679d4894886d54b8493a8e526c66496d29363e491354d04648959d95f51e3a93947b18fbcc9874676249d1d51d5361bcdd4738bdc4de65cd37b191f958932ecc94ac89d1d630cf73c44839f7494a8e11ce49a22ad19ec90c389bcc73cac73b1e5849aa4a2363ad93119f1342d115265e4c4911267bc4cbfcec5cdce5cdf685d8d5751)))
(br 142
(k 8 13 0x17d31b752764acbfa19175acb5cdcc99f8cf19f431ee4ccc7dd97dd090fc3d3eea17f3f54c699df4fc68becfc8bd0d4b27ea5e365365266267854a933529332a4896292163483b14a5d9652276c6d9433e8643e9f7598d84838d8dc70a386ea21434a54a92865499331143989c456f6291b2ce4308f25291110130a572a384ef26f6f26f4b12961dec30a9f3fb28a524f471f6b797b53881bccbf0a26e43e53951024a501be89924f2ac528ebd9473165785c087dd967349)
(br 174
(br 82
(k 7 12 0x32ce71cf110fb88d245d96a544718c95188d043dd332a4859337bdd53a3bcbb1e62eddf0b2171f216f7b29750a765a89572ec9da5e53c3d8b3114e2692f266a7e153a4cca723e85e548fa8eb5277a544971343850e3a525eb0e56a220cfb43d4762c845d94134c48d470a38471546ea45d215058a45d47506cb3921eb290f3cc62214794c8bba08ef13b779a6422fcef17689708bf41d0329)
(br 90
(k 6 11 0x2be8ee127298a5211f949e4911a5e64a4a0a637d13b9ca6294d95c29306f348fa5491f42d22ab0d239d761bc69448e749b0ccaa3221f65988a39847ba173194a2299)
(k 8 16 0xe66245d419cdf43891930af24e519a8a344ea024cd414e78a3cca7a5f214648cd042be03394694113aa8ce6fb850455f5566193239d1a40454b2a4c91443ca99894f546524a52f9cdf41c66245e721667980a35262649ca5290a328d2824be7294df68e1849daa46390f5eefa7151b31176878315cca45d9011569d2290b46c8502c5111a490da08c92043b9562b526a92228bae662949134c4c99c8a1a9e3eea632491ce9532670e13279b894342c48a6d564fd432234fadcc48891726663492625c86124931c0901a8d047090f2b5014994950501b590f2b503290d21a53a4899339428809494050244ed72921e55b0e5cd4fad90143d024050fb5cc4879f64ed41b5951a3ce58b65)))
(k 7 12 0x89264958929510b24a943254b851ce5c9774c8b9584ea55d614a8a54ac7052a61e493326695d8d942ed2b12ae11776d2a6ca55d33c2e04b68a528f79c2891aeeea49c9fa6ef324ee78893b1ceb5266a526e4dd475193bab973998f763d9683511015289995b4cd4a4cd2b8dca8a7cccb5a663de9f51b295133c4d9c333277432db3f28f27bad24a3941156b52e2a8a82a5c2880ad6eb39))))))
(br 144
(br 162
(br 157
(k 6 9 0x2d6fb27a67a9ca3ad439d8a187475d95167c4c89a1e112cf7dc04a090243d26504c313aa752887e545d14ea0a95929a8a7a3c2c3be8234d0b538ef6185dbbd6b19)
(k 8 14 0xfaf30c383cac8ea1efb21e2ad0f698a32edde1bd7d2dcc94d59e53daf0b186a38ef858952e653130c34b8ab31ec62aca32967e19e8cdf45599395296a22e4c9112a5458c93848119e64e547da953a8508b16a45d8d7622eaea58bb51e7e33ca3898a7878c38cb9c4bcd78589d20c29d068eb4e1e43e322ecd7898cf35cc716b6320285a2c8594735e27511f65aa16d310bc587dae58a41a76ae19f132471973a4c16b07a993f28f0143de643ccf2be97c05f651cd31870128261b3c7d98633e82bb19e4e94a5a88b53c529877360461d5d1224d7329898fb33c15cab4a94ac322687d3ca3a3341252b595abc3162627aa3b4c7dd8c53cfc79abe1e3150f8c8d316e94c3c1967ebf35e16cb))
(br 170
(br 101
(k 6 10 0x1473ec4a5ce22d8e24daf1316a2d46b9a729448af34d8a538d749c5c4798e2d6530f1864bd17558d74be5235ea70b)
(br 87
(k 7 12 0xcf2565be672926669cdc3cd768f133678955daac67b1c568c59e9e64a5a630cf399c5c3195645c63d1d8a1536f26eada8f8f11254e059e184cf1e6235ce31cd734ee6314d3aba2449ae65253d4760483dccafd5d771322654d37ada8e3ee7b0f2669798e4cd2f479139b8d3949334bc34ca4c7b988d23b37c0869ca4c719e97cdeaf01)
(k 8 12 0xef133a7a2c879de79d8c77d448588f878732ae2ed32c694933a893329e7e09399d8cb7a2ca096199d46264a53d187334fe2e87b9c89a563ed0b20243e1655b190b2f2ab9f867c1c7dc04679730b45899c1d0125313a88a3216b919f6120f3714e1c4a9839078baada642cc70ef898ef35e168b22e45cd785a1f6321677d444de1e8bb4d264cd512a33f08b94c4c4a5171743dce39cd731c9498e295172ad8c998c548e0e39ccf8b8c3156cf35e1680a2ca3a169ea033f25235e1625e0e80d450b57)))
(br 154
(br 136
(k 7 12 0x55a5429e811a52a0d5222e48fa344da54722c2a51630d4d3aea449b7923eb0834d870a29f63ca88b29cd3b689f9a7331f6a7da8711a74114fb19a76dd09d42a90729d1a2167d9d5220da691363aa04915696d11fb6d4c79dbd372176152cf44a8fb528951f669916a5408d339d72c530a4a94a24d1a6142ca94e26144fa347d5c85118e6114a2536aa79d4a797241d8f851853acf52351)
(k 8 14 0x5516a751f48d2445795dc39ae35cafada249b98e1aea5948ab32caf5d8752459e27cb52e477a958a3bc7994cd713377d6c73aad2631176a7b4247c8fa4cea11681126b99494d26ca6d3d8bb927227d733b953a7852d4449d75124a55a33cbbb093431c32d5f2944879abd1f12957ccd263cd3b32c94abd766926630d4f9f93f544a9a6677ab87f2ec63a7efb27f434ce3e2ec9994e5dda53722699b9c62a66538955ddcc49df62ee67571865dc7d5f072764fe669194735e262c333778af83c6434873a98fb28d7225ebb4fd56266d72f71f4986bd4c6bae45da7eab2c64f4c55591f9494153d7277129778bb6ba4eae29f532a3291464fae4a7aae7635cbf4a5970b))
(br 166
(br 90
(k 6 8 0x2ac5c95639d8a750e75c95241c3118e73c45235126632c9330d8e47a244989342c49a167d1d4d239c7d5c81c8c4579a48720ec322685a4d1329)
(br 98
(k 8 13 0x95d5c77a171f266e7226cb1f68790b39cb95ba4c8985cbec89cccde226712e52644ccb40e3c89a8247c7de967e5be776b2169996f5878a46573c2d1c498e73e89312623c72711565da053a2dc551467d1365113e67a0475448c4518b7558ab39d3a13b6f0cf5bd4d2a0e269a34739f5722669d199c2d5cb99a6931a73b32d021ce452268154ee43ec87ceccb408af575121844fa0552156839075ce2c51e776f66485d870a20444adca19179ddac8bb3239e7e6990fc3e3f4a204a188149ecca1a569ddacc2ac38fcae0446873a344b91a9d12b1d556a9a54e22c2fb31cd318e8d25430b2adaa750311)
(k 7 11 0x5ee669d40488d4480aa25451e4ec93282af2bf334edbca091f29c7dabcd2dc912a892f80df461d5f99d844ea16a898f808a0a5e9dbe901544a7a5e47d4f99a76de25f1f4cd0b2770120f51a994f22257a9e65ccec2202612876b1bc57a6693352ce89d34b844056e125868918699a065395)))
(br 174
(k 8 15 0x16f9d8c9caa7477a866a72ab913b610af2e6de2c6ab282b9c5951b0a34a38e754682506737d09f4490f4044fb4d0219e55aa469880e553a81152caae48a0ab2493943d3a7121eb915e7da244f9563ee028146b1454e7644e66645338f8a0ea488d871a45c9dc2d1245d3b2236f283372ae8790f4eee2a08d3c4d4c43e77619e90b4ec54e16312168512311a890f29fa94f49bdb469ada411de8ba0e45c8270a249da06522ec8ba233d5442269d2ad5e2be9db190bc3911a8dbc97a837d112a8d870a4ec5d94f3d26e8926e99d449ba7a42d0f4490329d2858702164491266518a2455a1e9b9c47da058aa51122148a4a4489125b48994ac2150d2488b72a4e5470d35b88f61c9c49aa25472ac2d8ce14c6fa08f48d452926694a254ab5)
(br 158
(br 98
(k 7 10 0xcb5048eda4a9ae379217610624ed6bbcad243ec3bd141188a9a06236d14a116818893b27761dc91d4ed695855142e94879333f91d558898c88130e558c452c46da42c8890a712e4a9b887dc1c89102b92a6c2446a3951f63ed071f7996390f21ebcee48515711b78d36645ddbd7385)
(k 8 14 0x2b4a896658efa9d2d65dadebeaac6b8ad246f24753bb4907b8941a8b1c39a2e5053bbda4642e9eb91695850224ce25496d664d24c56d27761547622523123a93ee44ee168c9a4b6a7711bc8692bea8ec48ba777921741372276e2a8855dc551d889dbc89da0dbc408d222e9d47762bca837dc29534a541246a9e6439d57cc8c49baaf110b6d5e2e61ea655e5222f57cca837d13a58e86a090743e9e43ce7a9dc4afac655efa446de35e6e42e523ed1742ea77921642c6242d0a246235121e8893bab8496495742d1241d0254d872aa5))
(k 6 9 0x2af0b3926ec2da444902224b9c6883c0430902952666791280a1480a1ec5c290729e678ef99a572b61)))))))
(br 147
(br 162
(k 8 16 0x99aec62b0c98a52b08cf4a6a3131870d13b0f25e254a594ab23ecf3435c251c67cd497c044ea1ae1b095f4a494c66824049d46479c3e624d47bc64b5c1d0da8845a1ef30a5948b5989473de831318679913a0aa298ccc3de26798ef69d2c679414e90d5ccaf1e129a08c5276a3134350f73abc1ea3a267624d52254853c6529c49351cf19b4919ac8fb9c8c342cc923286b848e8b386a06c241c43f2a3ee3b614e49ed66024d4295df193129ac3486c2ea24a495c66833b262809014588b3ec859f7994e91342eea44cf33eea210f0b1018590189adc4fb0da6384407328b274808bb70a82d323b7521a94d450a3cd0b2829d21a8cb4c9add48ca17519d89d5048cd45ce56494a030f27719434799870720256e521bcc35dc4d5f572522ee6a9c8cf0af6194f7dc063a4a53d1e691cc61e2ec80b846bd461b49)
(br 154
(k 8 12 0xaf54c61cec69aeb492a6b79c2912525a5759d8bba49334f6af610bb2be7630e3e2beae47cb91873b18f572691f2ee93510ad67a5226d8a3cc2b516c315144a8ca9a525caee3e4a431c635111e63cc45d98b4157c4c5466e35d7254427d029497277ab89bd444fd86770b0e7526f2524e7708994a499de6c22e79158579277b51cf7d18669dd43bce7c38996b8af30eb63124673d26a30d11e6385d94e75da8f341d0b29ef223c5ba058a33c5d9d4102f35d8b9858b92559e53de495aa633d72266f34798ec5ba84ce0e54e3f79ae879de44893273c342ede68f1a6518f35a90d1f66653eaeb931ea311)
(br 166
(k 7 13 0x11119988ae439e22c7272a8d4c9ca622a298c4d0f7393921731273418f9395053127351aba764c517a497b124dab2b990614e8d34cdd427d0234d336920f5188b1494a822df31ba98d28244d8b391c329ce961504a0ce4d24c529a496f42c79b14a08f3b796fa9dd461d4622951a61328f4dcc78888f13e751ce85d466241d379c9611ce791335d20f514e652b5)
(br 158
(k 7 10 0x11f4ec80d848eb1cb908cd06deb09234ed8e5c9015070a8513a63a524cd0bb0929a08f342e62a8b143ce02989494c539be9171af011a679df51e43d0b21e8ea06c21e7a53166e694e131aa09c35d4e652a5)
(k 8 13 0x2d57532b291ce9497d31aa5d283aa145a94b11c28b5226739598c9d49fdf6eb5118d528b52029525f69ca84052b9517633da624586755f6eb492762a27512b7dba901584a3d470b392321e5a12228cd46fa2bd1a235192a2276737dc291f2a45b8e144d1a44ca4b86fb3922687a173113a1e5514694b0f24cbcd0bbe8a4c056150551caca4546271962847ce49da3294ed43c932452228c84c85ab75ae539513738551948c3c06724050ba08e79884cd46237d5a80949d88d444ee1b4950417e9d5452220e9d70ce44cd0b4eaa244d0b62cc420aae276797093b4c54140ca54b5d0c5614c28f34058b6913388ac375ac92b252b098b9528e639738509dc0463b172a584a7d4cc72e70b69a4883a2ee1246731d)))))
(br 153
(br 105
(br 136
(k 6 12 0x11752435e1751137b290facc7420e85b29315454a5ad74c2a2e2bc8f528a565847a9487dd5519191743ecb3d04c9846793a1d533815d5695458a2e489b14679d6ca5ad3467a0e41eea2e6ba44ea335)
(br 164
(k 6 12 0x93a6995ae8a5a2ca52f161c6aa297c3441e1a4361f2331a093b1a770d4a4c0cc539aa8912cb2926f314e6ba2eb3126f39a6a7b17)
(br 157
(k 6 11 0x2ac4d68ecf2bcd72732f093478cf2ee265849186a031d2ca66d6f89aaa98a0221f5d5469f290a787c8c6ba8e5161f190a58693d2bd3a35c9cabd564c57317)
(k 8 14 0xb5a474121e54d3d8bcc461a2f3914e67c744c4e145ed62ad8f4094a91ca423d4a4bd324bc4d6268593f4be1a1be32f729d5623d5f2174f51c8ca1b3f23a8685194c3c94cdc53a532f5b8d74a480912b715697a5c24556a78bb2c465ee1fe6e9788f28ab787a2e19f0d145bb99e4768e97c3c4a61e97c2c5b9de97c5ee648c40a3a918b794c3c95a1e91c34a68b98e8ab2e6624e67b17b2a4c42d6e1fc8f7b8f7978a78b94f2ab2914f94c3435d6e61c4c89c74868ab9ac644c9865ac815596f173b901464679c25454b0d2631d252809018ea6244e735518b8bcf50a4044bdee77c347bc646593177c5d2757055c0652505474be7235e622ae6a13b0120224dc33928f314f61e33d2b283292272f8689491f0f12b0d4063a4bd0713149c3e322750d21e4eb84aa895a6a7b0122624daf4114a24d565953a5ccc62eaf))))
(br 135
(br 78
(k 7 12 0x5bd17b296f5298b3122e8f913bace48090b4c6ca52ca4ba9758c94980899294b0a2f6531662566733d12b8889526e63b16620f29594889d94898f398b16734d0b7a4a730d1de59491b88c9296022b3192cb2970859a4635ee69328eaf5266345)
(br 87
(k 6 10 0x254c51272919319434a69454de3a8c945869c4869f665976e10d79c8d794a7b010b52358e3851711b5d266524a4b55c8cf9b879ca44ad368b3127a638f3a9a6f11)
(br 159
(k 6 10 0x11f3ec42a229b1ce85897528892536b2626be0c94bccb1c8ca2a530b5bb2c33ca229602604cf28b69ac945474b943686bb11f678f333e2265923465cea3)
(br 177
(k 7 11 0x53b2c4755acf29228ccbd88b5254c24a489d349bd570244d19b4adc4995f67acc5ae264ed134d899256b7658b2a4d4959bdc2967a2ccc5ae95d4c4629134d23b55c089b2ccc2554a52762e69b8127b5d5493b5353db495426d6e1ae93858b7798a77d8266562549b3badc63a9c98aa4528c75bad59624c65926b712644686afb3d6679)
(k 8 13 0x2b59e5b9e685a4cb99e685a6c262995a94e63c4cb1c98c5ca2cad6ecb19e217654989365959a4acc8987142d36204992a4a526ea2ad45ba9d962dca528b49599490e1b298a5ad34a7a93550c5a694db2931aace44a565a6937436ab812ca4769a9eda470949262995b8cb539012dd4a35c7db1d5263d315356a24d6745c39e45b9134d945658cf2956657488a335311ac711a52a3c30ae44ac34aa3bc658e259875648c52e2a4dbe9ac723a6389947d849e91f8ea335316595a462263a8cd143ac34f375)))))
(br 89
(k 6 12 0x297172b2ab324a509e2ad0b97919478949165ac4c95c3477c5eca931de4d59e4669e47a5e232cf3b8c72accf42d5c468cf49a5e8babcaf8912328bcbc8ba3d5623d5f23b2f53d6ecb2b294a1b49)
(k 8 16 0x4348ba1ab70d78684dd5acf1ae6495aaf2564191f359173d916b789a4c5ba3a15a63cec47a865ba4c2350656abe269b10d8fa2e4ecaf22e931022b66ae70c6279168b88f739418f8b52a526b713b419014d4fa2dd3656b1c64abe516322be6ad7898a2c648b91dbf8fe4050d8fa9e9fadc464ee44d064da0ecf21a9aa32d79590745c8cade46ab0935c931569292535726b3b678834bd6f0b05aa6aa923aaf29d3231ca7498832036123b0d23a5388f8cd4c4592b291323cd29d191935aab455b88f44d3720286a8a94adc80a1aaf262b5528a52a51f28a9493f95c3462929a88919a84fafc4c4c58a5cd3d4a531bdabf170de9792b3fc2c294a96b935474d74193f5165631d3548c6556cb))))
(br 135
(br 90
(k 8 12 0x1494e413395217011a654cf2e1948b726462a537d26e89d9448a52a5989314044c6cb379cd7452d4f2fb5d9492931c992e47de043add485d7662434c74dc34dc3299cd5431c39cf223cb94cb142fd327511f9bd966218f1f13337888952ca7934a708f353c89b871a44ebb61172a590bc094baecc6524ac69ca531246734d1015292f48e7232ca50a2890c24ad553cb86521a729246322164d246a390ba6b143ee565fe47652cb0110b32ce73c8f734c7bc2d325cca66345)
(br 76
(k 8 14 0x53432e6e2a677811c265845135036915d2e703294641867a34e9b11276858cb42e2e52d815d6d648d815d69e50c9b88194a5ef3172d316e24e6f0b11a8cc4ebb3119669893268d394a3221694957a6dac89a175d21695d3e621c50d23ae122648e7a29e5231caf4ecc48b451a69196b4a54648cfb1a6bf0e6c553861111a6dd43396169d55723ccfb569d4474e24885b8c43bcdc9ba527313d549228f09dafc6212671549229d988c6adf3d576221dc2766294a22b725220cee8f89d88afc44ab502a5073989233ed8e529312bb752e25be63551a685d157224ca3b84b2b021f4f224cc3311371157a140c273538735493f09b3ca0430a3d0d5b8cf51c989e729578754a55a95)
(br 62
(k 7 11 0x94a5445e6220531c0ad24c4e19c8b7cc5394a6ca12e9cd3d17252a72223493138abca94ad3422665ca44e952229a5102a90eeb9a68795251b3126270ce58a4e4548f344d8b3109d62ca6cb5d2c22531342e624c54e16f317d891cc442e6240ca69f45)
(br 83
(k 7 12 0xa51c235d6cbb1c29b25e2e5265762265d0c4454a2a58a33ca55797212234a948cb24779194c5a64452fa1a7d76444a5262bb5984aa7c44966a565cec2e59e1a648c766e44488cf49b93a48ce65e2de3e33c8515a9513aa51674598bec4ea8a4c511979318f8e1444aea8b319b93d13a24d4b5d1c280d16530b1965c9750eb399ea1a19652cc68a2731d5542766345b58cb8b93d1976355d3f0cb98d169f23)
(k 8 14 0x32c9ca7abb27a9cb149bc642ed132275b4ed0b708d380955315811a74540ca4a295d27b45ad945b59555d6762c35d4fc1cd97458591da1cc442d135d8f735d2665c7c4ea7e4f449cc68b2309d4989d25298a6d6e4a498a529b578bf0afb59ec9492927e9a9ecac57a229b15e52ceda62629e95d94d6c97a534b13ed32a69bcec8694b9ec8c4c67a2e52919ec5a68cfaacad662ccae94d949314a6ca9355caea7b3b858c72dc7ba028f13f62cdc6290b18a81528b72bd2b2965c5c12b2ba68a5126cf47c6798b2f09b5159e8fcee3a51462d842963b3723a586bab4a8b2f2229da8b2b18aaec7e7a4ad2f2944992f4e94512f4eadcf254b846393a2dcbb0e6cf276e22bc9d709c44bd76919c8b0cf45753a639737523a5d89d2944ece67a2a4c92148fa96bb6512a5c8c0b3cc22e4a5aed5449a9a32e5e5350b95d1662fb)))))
(br 162
(k 8 14 0xb9a4c4cb2cb0cd4b2ae280973a89514c9511b4bfa0ca8abc30a66821f499a797729535203435ac34a79515845b94b01a094f9c857d066a2ac6757d30957d894d31703412fe316e64dac35d98c4c5b8b7126895a95d9885ce0502074ef34c5b9336d2fea6d7e822d5411774fa898950c42a835725e958a5a1943506ca546ae9314a9acec4ca8250d4140b2e1729137808bb83929586264bd1322680a2e9e2bcd343440935b0c4d324ed4f1d20e4288542d322154e24c98c4d6a24cb2aae9fc4e83232525ad314de262ecef9588f9190b1572b17f918ba2cd4a8514f95a46504990feab89a4eae17627d4f55cad237384aa6a9bd045dd444ccc42757612a52d054f2d55659cad5e44ca1cdc4c96a2ac89a0cad9719)
(br 156
(k 7 12 0xb4c7c8ec4c8990d8fd045d95755422d36264d61a4d51f23e9ac4e9e29a94c4d0da0880ca498a031faea2c48a02869134d68221b35a7898c4eba7d20e86a9c388c7da8a68a541576ea4f4b6c049eb84abd049ea470a5cd4933e63aaeb4cf4abd74a09deafd36ca4a45998ee118f3119663d0489d76ab17)
(br 168
(k 7 12 0x48c16a316a75d8995d85cc49d96b9193b18e55c7c91a3ea9a6e4c58f6589895cdc2d656ab85cd4458795a8b531e6a594aaad6ba59541a693b48c9ac7e0e2fe5cad4cd9975716b5d126a0d345a899abcd617290915a98a2d73a63465b144cad6ba294c5246859ec642d45aa6431d32aad04539134c92a51949351e73b26e2ee6b132528cb2e3e2776b2caaad049a87d4b935a3d3e570d)
(br 159
(k 7 12 0x5353d27aa52d44a63a5069b6522eaba9ea0d5457eca524b5d963a59541a6863cc57918b4f2af41aae048e93d52535b593d18e9ecc62e4c55523f3521b2ba790123f35a0dd49aa565567645e9243480a82b735d2b44c70a82bb8f93b4adce2576b277172574f505976910b4dd96594b5948d332e2e262f38f8775f4cb4dc4ee62a0c7c65cd6275d)
(k 8 14 0x13d474949015863a9e8955069b9521b852b26c6836527a4ad132d66242e8355276aca92a096b30a62d253b51e3a4ad3b16aa3ca5315069a0bf4ae2e4ae9f31506ab8127a919619d895dbcaa98e5396aa7e2ca7e6561989615066b750a793253cdc69cbc45eab3b8ea32a09019e8b55066b6913d798a0c2e322955326f0b2cb3b949318f94147ca0a028fcdc9d95fb2941baaab3189d749a91347e9e5253d4ee2e4654da094922e86dec8ea1b5721ac74c88ccd56a159979019496d4067b170e18ba6495a164a5558b949435323ed3c4c6aaa6ad4b2a7a2d55341c6965257412ca55d3b8bc74a4d54b59655e6524a6834dc09134651f27abca648ca5e9d92b47e7b1726ab5232a491f9ed3c4ae1a9ad06d23158d45c506ae505971926a528b73855f5a8a5868a58c8e14062e594a0d5c5fcee17292025d8bb65c7ebb4b))))))))))))
(br 128
(br 100
(br 162
(k 8 12 0x30cb8927be8b34aeca49eb35323f4d206968aed9499d4c8fb0de73b0f725b518d8b344c5bc7c709130d79d041762a30eca29682666b2a68bf4cd41799314854f29c79d059f2f17659a662568fb0cc2ccc8fd05d61d67b95ab750e2623e22ab7c28b733f332b19e63d4c49d6663d24a7a5e3064f217dc749892747e1a5053181893d048dd951d9f95740d0f959990e44edb47dd449d8cf2e8cfbeb2b711af1d90c2c2fc5f8ab6b99f4f216a717d85d74c3908eb44c8da269523689a1e85639492b4811369512aa5216855994143c9b13a3dd0f4aadd4342e5729)
(br 170
(br 66
(k 6 9 0x31c75c8481a4246eba4869e8b102599218192f4758f3309581a92ba88daeaa34113e46d5e14abf24e81a6c7b9dc7bcf56642cc71af4355c5c67a422558efb)
(br 58
(k 7 14 0x2db17267214344ab849d92f909174ee637d2a29892396a1b8912f8ad942252696ca448d7355d4990a52695519e92131294a548125270a765b950ab2dd3a40c71469844bd2a4561a96a5379086add3a40d1a29206248c2226a341)
(k 8 14 0x4a52d2422d24215f21caa831d2065d2074d282909210a949484ba484eb8e84dc869aa1103519363dccf50a045794e5045a524148c321a6a748da7e125318195d09341237318b867abb7153457ca6428d0611160a86a5d1218e954a1aa26d5081522e551746d1032eafab2ec5121553a46d5313e8b964b4a047d9375662f4919ebec851b152524bcd6cc529be9214a51a53c50c844dc5d0d137498e8c7b287bc7435e669391d9bc84a4957526432920e7b9074ce467994f30e532dca8f73eca723b6122e9b21a8b9dc4b61a4562f4fbc92d42ca7a4317061a162dcaafa2852146ca6ba3dd270778b903ae92485d468295206165278ba7e46d418691d4369227427c9a8911abe9378e9a49b933a688d94e5642a5)))
(br 82
(k 6 10 0x49d411e749293210d7a493b50549c2acabac745052a1e69211f172872990d3461887e15695449991ba488590e5541598d719f211af17459274853f3d)
(br 66
(k 7 12 0x1292374122f7515633e5246d51a09c522e8dd070a452828d25636b1142e622171ba0863b8653650c788a5248e820c74a8df4f2ba4aa2c94d06ca2468b4cc4d9c2a8d070a28275222a0d96eb2d2923792d1f7492d3415670a3acfbb29413deeb1d282c4a3a53c8798efb506ca43d211f68ba3b7b117b6a3490a2f0b3168b94145ede62541a9d7c8dd470b3d)
(br 74
(br 138
(k 6 9 0x14f5d4a7d942237db493f29eca4511641d8640d4e115652671db4cb441d798ed64229113a9310f323b298d5951a3ed171f7798ed2440c9bbee2230e5e09b7d9164751)
(br 178
(k 6 9 0xa8cac43e23315048d9ef2926e8192b98a823dd0f94d347b871a0c3453def1d18e878a39f88b9592b40cfe30c61a56b71867f23a71a18d741c63c0d3641ca0cbc8389b81c8ea32d)
(k 8 15 0x1a692a0e3411b9da6711a48afe5cbb5aca1a8ef326f179093349c7bd1c90a1f3b24e85a3f37948f723e7b927e49247bda551a0d7445e1e2570f2c7035462240e824ad892537b31e79d0ca1d7d5190d34bcac21e69246d33c09494ced2585071f74990c7453e5253e224855d5e491e269a2ce81c447bc76d23aca7bcc53f132320f1da484918769a0907292a7953c0c8ea32d1279199552445efb3122245d1124aa341ae8546064c52387c4541a697950493c463a46c79a0e3f8752dd3629e4f1130298ac2a0c8c7ba0f1d96dd48d8f71f721a49332c2c4c8541ae9331335472b2120687aa3115069a474a75048ea837b18f89116538c73fd7cc48c329ef633d11afa6ca3a0e4ce5e2679591d465b85)))
(k 8 16 0xa4c74329e422a3abe97d564d223cbecf4d6953bed44da1b4458db5138a843682a2ec61cb4aa26cacb126556a04a4a4222f495643ed11a483cdc67aa8869ace54b8ad3c52284f9e4479a42de2e7da045a5c5211033156551bea746b51db486105b984cb7d02b959e995ac8f332a2ec8ea2890eb90981b692127e27d3f3ca4245b8917b48812a73d17bbedc440ea76d9889dac861c8c79a5ea12a711a88f3073679e75311759a071b32a61923c6cde928d1034089f28d1a435034481348aa129250a0461ab2166a289045a8923a4a362b650311a692184da1864218559408639562dcaf5311eac9a4349167b4bd3a28ca713653a2d1a2a39544971312812061a62f4911553409a48692c9024b61a9d216c127aa0a5a89ba88191496a068122b493042c8a329e1a8905959a36ca75))))))
(br 82
(br 97
(k 8 11 0x10d13f2b137a485fc2e1a26d079595550cf313707252a0c2e2f1b1e63aea6515412833d9588f46d3d8b9452a2a2c2e1b2718a2068a12b712845fa2e81d887f116812284a9c4aaa4422e9281bc885cf42bde7552174512a39a846551633eaa24e8ba2a24218cf338cf8d89db3d1f45a065211e6912a7117681083a0517b191f45d163ed5ea8e569b212ce8f90b44462a066e8b93d939218389117e6708f8ba2c9b9e53e26f110ff175783fc8c48a4f1728a55c2d4f03)
(br 103
(k 7 12 0x49d0b2472127f41149979459f91b21e959585b25f0f548a2a9295126a915ecad3642fb1f6868c0acc85c3479cae362934f20e85d349f955a7ca6424f50d21b4f5064e8b0feab89b0b64f5f683a17571499ea46361cd754349325286a6e1e4ed492172915f4d9090b2269b93c5c94a1a42cfb9089b938ab2c242e7ab343636a7)
(br 91
(k 8 12 0x2529bc35494ac42e3a42cd24cca788cfc47cfb2d6562a67e2bd33868732cc59ce48f8b38693ba9a533319645a773f8bbdc5646b903414a62e3cd291f73722e8f8e8f308b8ecae8a5252b123a08f34794994c5e7a267112231345c8ec2cf786c9c7da1a27e224acb385894b2d0b3ee2f0f23e49cd24ed377d96a47d292f31d998fb29c9de543ee771d276aaca6163cc91afaa98fb2a7332bf2b4d11657c762f21)
(k 8 15 0x13e28303205ee283037daeca0a1a4fc49c5deebf14e7d88bcc53d13f4181b2c54a062fcaf86847acc8db5c8fabc48577071774f458a917f4b4fc86aa757292abc0c9ea3a48c6c8e8ff272aa5f8bf2be3a2be9b218b92117f0735c54abc0eebf908e1868bf549bc52502548811dd966bc5c6b9968b998b37d91b1039ed9481d64435273c913295abcc81a7a27c45d7f0322f1b49de7110bf868a72fd962d45ab5c86a2e32e66bf798bf0a786899b2e2f1b1ae14795a68cb20465a86532110253c0d570b))))
(br 70
(br 170
(k 8 14 0x1334fca99079bc5c5989d5662f39117363733b8a9c5d7e54d3643c61c5e9f3108baccaa3acf47dad22f77156497a677923655e04a9a97698b8ab204a92d26126eb4de67e276f71868bc5479da69214257b0c83a16ab13f4bd9645d264fd07a495eb71f651cab57a92cf90c74998b8cced2604759e830d2581988a4c5c97de6722dcc5116750d29519e8b8ab3a8a415f07999a19e855e856197e56434d2929c8cfae8931c34909f67a144cd2643d07a4a5487957369b14ace4799535b89f33d0a34ccb6297320f494ad762e2fceb13e57bccab89d3159632e9257adc8baac42eae41e92cf90ca48ba0645d034a88522e81a549245c955493f40c5589d628534ac5c429244de2e45d2aa9ae84aa361b553179c895216a341)
(br 138
(k 7 13 0x30c9b93b174fcb4ab2408795a6e2285533d0da22f694097d3c91754ecb312564ed2fb28af50d4445f024855b53c3c9424510790ec6e230ed21e721b08ccda57122e385523ac81b8d966245c45d66cf11783b0c5591e23cd21a71730d02b7a48d733eb31d20625c93798f32bd3e22ef35592f23c9bcac93acc5591b23e9255e7b176189ec5c9b8d3491f69522e4789f254553ca056f11)
(br 74
(k 8 12 0x18b1710fb2cc43c8ebda899cac8da1f1721e8594979c872a1670f1c2f7b2ca499a163863681851c6c6bc0eca1858a49ce123f0b23717c2d04759335070b1122e43eca45d8a16ef740e824e50f11ec5988af43e222668798445dee7922ec12568793f22f0fb2e3443f2a45ecb810e1b2ce65245c83bcc55a52cf0f345d5633ec38519ec590d344cd27958f746d278b9859f95746c59b0b27a488bbdc54a2f1b16eacccf022cc45f2b3311747c9ed254d290ee57d847d9874913bb08fba4e1449b16431d)
(k 8 11 0x11f174c49f917a48c11e4d243c8dc5f6a4dd0fcaca43088142e5620434ce62f410e21c70a45c3cca6ba445292c903504a0d7499da5023dd03a4834d570b252c30b340b3e434d256b8871b49592c89113e59da5024dc7dc6d27a48a9a534d20f61526431d21e2372b458b746c4fc3e2e17ec32bc85a8e064e48bb848bc7481a37415490f2628152445dee8dc7445dc243e52186835d628479e43cdc43088f3c9648ed24eb6510b13ef394a8238445d5646d9e70d070a223170f746c9240d048b90b59ca6ca27c8ba16ab22ecf9e8cf126205571722e67acc7b9c29f19667c863a85))))
(br 148
(br 162
(k 7 11 0x2ac8909d45845add2a59865aac49d2ab78589f24e85a84c514e4ad161f47222f4a2cd8a956785bc84b324289b3c46d2a95c2d86691865f461b1cb33690f09d8db1eba2b49d0c742a869230ccf282b71ee8f861c6e0e87b1c6998f3f1eeb34ab849093e5590b59861093b0edb21568d7116f33853a3290b1f43eb3c838a36798e34e5659b0c59b852a166f3266e116645b3d0a1668b0fa952758a81)
(br 170
(k 7 12 0x18ec3242cf2248ba163cd269d216c513a852424cc3b94f175b90f4859e45d218590d45ca485abe8d3a6c8586950d244974cca5a1842d5f6ba24e61059d88c7526fa5f45b5d10f8bce52ae121a4a8f316e950494ab046196a899089d254e19c9d48b9862ecb342890c5ccabcce1214859d53a1e69d628c323655c5c55e2e45efa45c5b5d19f2d16e41d2d61c852a81)
(br 178
(k 7 12 0x953dc46cc34ac743dca7c3d2b4d0f7868f71c31d25645e1f4d4a8f74f6e38111f9f88bb4c4ae2ecf07d45d2a5a98ab78789515a5ba048789fc5d2ae17b879a4c85c448b98e4ac2cdee934452ae11174a8ccb850a62a06375d1114a88527e9516e62d758e254b5598691e479a84c186cb42568bd352a45c8b96b45d0a44c794ab86bb39)
(k 8 13 0x525c20c21540e3449e6e49c67c6c79c86923dd27a0c744ce2e5261e53ca4ccc8bc3f0233d0b11661b4c5b9127522e8190d347992143d6e3dd173ce4e4cd0f8590f242f324e4cd6f1740899bad1b1d70f8897350487a3749624ab8afa0ec495a939926687e045ba8e7970d74626421d479b0cc4b3e921e7210c32cde681446ba21b89a0cb46b4f222f37508792d645d287d214a125679caa5a9e9494f430a843cc8db86ba96a7a798892d384eab5266908a49a44ea065a25445ce142d3a3cc93a1f952177d4a9a43cd3a33d17ca89d3aefa81ae8eb10b90a04759e434a169d3069ac5))))
(br 142
(br 91
(k 8 15 0x18e59a2e2cd33434e23ed3731c8f434f2256869c4889c2629e4ea31cb345c7b8777d9338b87714e8b25c038112b7da2e539249991e3ed8e4ce1a792563b947639847d9e68588f8bc84d21e618f913bb0c54d8e514ab95a42fb24e7bd047d9574fd1f958f786a43331ee4bc5d02950ee49877329332c86f20c7730893a2a5519447a1a953c877093b8c546528a24c99c54aa5c4ca792e849c5c20c9a22c23de64da29143b92f4988b24e2a5510645eca05a1bbcc49c2e8a6540aa41fd2a15c65548639761ec6f4ba54d22a419ec745d2a6912a753c8f72ca499d4619211ef17328731e445984eb1513e1855222dc24858624e161172b484ca3ee2b450fe6391742c85a2e1d3ca5502ad24224cca6092d568930af909a44ba052a205151941a0b4ad1742aa2a5691f4aa0469309451021a5ee96a568289)
(br 97
(k 7 10 0x6d2b432a448920e47cde2b68e9191b49a54489c24b52b1112d1c238d1430ab315508acd245699522485125d2423c849b04639e4519c52a292e112a8694486d6522254ad50512750ad7591221a9f8f865a7e2e47d2b2863fbed8e27c969432145c4d99193b1e0e81)
(br 85
(k 7 11 0x4cc4fc5c50a2e7f1668bb149fa0e6b95f431158b9f625e669b2e22fc9fa92c540aa47b966166f79f8957d88b31e9e31d1f2be6621495a08852550753b841a6922cea651d1b959439090722c3fa42fba794e2a454cb68217559143471a6938bb3c868cb908aa923175044aa9e3635e670b)
(k 8 15 0x7b98f3318f4f22c4a95256c5c4a9073ed16a7895a08b3539153dca9a93278ba1ca4a1634e2e31d112884d8cb4f11717122a72e8bb216a712ab33493b292284a72e8b329cd2284599a6fa6f18e86c445094e888d347564f62372b14759d4c34d2456c8431df62bd174f0d341242a743823cd244ab4a3122a73ab3c7b8bf2be1a3de9290859c6e2e15e23ea63eca7a4bdc57c7c256368a8f399c5dc254c651cc8f12b7dd3c639458da5b4129c478af3de361a6431767a4c9f9c23acf7a09072bc9398ee117642dc34f505162cd3f1e71548454de7278b84abad4e9f))))
(br 160
(br 64
(k 8 13 0x4f46792b5516e1170ab289d6282daad7440d2a30e7a1d6ab7518a2556e2559f2d19e4ad149699e2b44b58695216ea2555daa95d2fa952168a33c551564cd6e9d2ea42ab45ba1a979338595d888ad2de2e95d8924678550d785aac88a163162eb74e90b19442eea7514567a155a0855990b56946cf2acc324e959177b91f96add2a61095818b7516562ce2647d45868954bd9e0f34ae144edd4a6b147dd96224cd03095aec9e163dc5252b8529b755962f6923e6793f858b74ecaa33c4fd6e678b785d14ca3dc69a7d0b23e49b3d8aa9)
(k 8 16 0x1f431d175aa148bab4aaa8a46d17ae8c786a7445e362de4e4e91334e9a40d27aa8c7869030df1b4368a950c23a9b1aa861a2a72574228c29d428855255a5f48d98e4ad3a86d7481e34819ef450b78b86f47e8a45eabb12268bce52a6904d9150a5753a5f485d150d55440e9a40eca46caedf54d1c8c7228ea610af819ee93da493a37394a9c44e62e96a7aaa9851b48fad68a575ad32345246a282b9511b63d94615565d429234dca747c639dc63d3c4f95f2b4aa844e9031555796e612ca8fd452a891036386d1a72d4f56a46d1342c44def4d0c781c352a24cb50c781a56aa4346399f1b197958d39fc7e8aa910346c5bcb52a2d4c7103a88d22dcea953895d19e8525a93a554311))
(br 136
(br 166
(k 6 10 0x4b50f1036195d5255a912925690b489d418463da5021f54948b144fd8ea58e118e95a2ec381858d0763961759aeb71f69bb3e1e1d69f887d3ca7c1d8eb72563167ecf29e29ec7839539bb0e5a95)
(br 158
(k 6 12 0x9d29222eb74088156985489426150a1e4515ae544894226f710e2369456b7d0695b85921681ba85bc555a45549615221264f9e4911c56a750ca8190a6258126242d755a303711c35d5256a5d54365)
(br 150
(k 8 12 0x11e639e4959c4ad13e8518e42a84799374e8f3508771e6515ac34214c54893a5913e5b8c76b5957089f2360ae550a0cf50a1463ad6cb5d21a61575168639e4a11e671b28cf19e5bd472a18f272dc31d0d5b8c762d946785a2decb613486b8d2585513cadc63922cf3aa54638f34993e3cd563149522ac7618fb1867dcac7dcfd0d67953434a998765267611f75d13f8a883cccfb4a863bed8a9d12a4ad3fb2ab56e81)
(k 8 12 0x2442b49d3cdc4705863ccb74e9b156a04a7a56666b21e553b8971ba8c33cc40adcb8d7eca95103be88bb848d9156a46c6798e40edea9cfc81a1f4fb2d74599534f92641ca113e63a04699a586174751a4ad24e26eca950ba9ba859e54c61933568c73ed3a810fb4e9755952a695b83852a4cceb755961a49c5a8cf2365ba0495b852b9504ea373b2372b4c52b7d10f2d51b9590f98d96bb4930ad69033c9ad489655084f98e36a4441e9231c9f36a84ba40c33d22c718e9f1f681a54a212a7113e7919e913a88ded43c927be84e92a792ee7117e55a44eb7509f3c92250e144a9d76586933143bec9c8da4e4aeca4290332b271f7334a946bb51))))
(br 158
(k 7 12 0x4e9590afb9dc72a3acbc95a6f3b10383c9c7b8c72076b17e8129347979499dc6c5c415ca88bbe8b35d4ea1e454e0650df4639d56a1d45aaa6ab2312b93c2cac8a12a6fa0f371ca8b70ada4dd4ea237715243ce5481893a49d56a206a91d45760652636b5b28552e2b51d6ab17)
(br 152
(k 8 13 0x752148b8eaad2ba9d0c351d0b22b53be91716e6522f552a75d16b97d16ca40d0fa6a54ae97516e55d9463d548b8f746ecb5d257455352a5744a8b4754e9c42c9152bee212717ae89f429ad13b5b91749a8f652ca75206a283ed96bb7d20659d352a0b4451d53a79081acc42aac63a8d2a454ba9d4aea2f7d28a63d353a22e96d948fd155a81115d6854edb1510355514ba54d472a73b5754506a4ad56fa23c269141c855914c22bcb231cf29518e7d22a81b291f5169aa9)
(br 156
(k 7 10 0x54d855d4b0a932d256d6d740aaa92e8a9a92953ad541bca751e5e4acb39d9534dd552775d8bd948ba4630e5626f17a990f1494ec9eaa11f95cee8a1499396a46c9d62c5c898f78bceebb7d06d489424e8599c52a45eaa614b3a2887cdebb5912a4ad3f8f93f4be26256474d)
(br 150
(k 7 13 0x1665fa0495a3e86adc8da3f4729f4d30a0baa9aa94f12389b08618ea5875b855542e98e31555d6e245990a2cc818f6c75a90daae56924355329254e56a25869b2320630d3340850c0e1a267155148fad552595ad16a40e150d266a7aa6c22a7851f6a9a88750ba54e144298aaae24236c72cd6a63e8a516ab9521f4da4cbc818f7c0903b49612a50d54cc0ad33fc491b43c81da489d84a9d46ca44e9b3b)
(k 8 13 0x122c321643d6197e5446e5f7124e97d64be9893a8f326681a5e95caa8a2fd2faa91b47d2fb2d244fe9e22f3b938a95c55912a5aeb445ca74ad94819d65e2cf2f18723167179b8815645a6e2aceb45b9d66659499d4c5b899aa6d211415b08a131e50997c5266a397b63ed795b89032d6a396eb529eca30ca7accbc95aca4fd2bb88b3436b33ba29272563dea72313741d864dd3f5a94e4fe9f3b2065656a15f03a78255870353cbea315))))))))))))
(br 129
(br 97
(br 146
(k 8 13 0xc953464a9b2f2329994f3529aada7b4126e2fc47a44ada4e9f628992e29118a9ea7d4e0915fcdc43cbd26284a6b1c93a9caf5dc444ce6e93a2a8d8778f91517e57c7cfe3bc9f2bd764351526e9a8af9390f1f44bcc46d222f7374f88f11e9fad89114a9f93731d3ea79e88d15f4cd64c98a84de6a9f1379aa44c98fc5c4cea25458a29ca5b194daa9152cc53c7d924565611753cf4779a71f14eab9519bb153e47d77230a52ae6e0eea52259246c9ea94a32ad2214655cdd27958519420eea5a89833715752d15de2ac1a8d20d4695f8bb3263f371519bc9c5d66f174f8c127697c348fd142351f4f873649773746d4f0b)
(br 134
(br 133
(k 7 9 0xcf470ce9b9fc28d19a392f9b9dc3a9328712f52844cfece167515066e2450e4d64ebf0ea0db2f47e8e34cef28b1f9b94593a7ca0a6a4fe664ce5e19c91cfc4ccbc48cdd7e51535294998f9214d49ad164ea7)
(br 153
(k 6 11 0xaf32479cd4b2c7c9a9424b65e2858e4791157aec9b891918bb88a4cb297f2ab9b2aaa3e1cab52e6aa093f137872ad4b978892427526ab8a44bb918992ec52a4622a7)
(k 8 13 0xe13cc73d045089b7393b79cd44f95f1111247c8c51535509224fc95889073a9413cd1148d4b51127a7a6e958e14ec93cd490a932f77850b844dc458e324a7cd60e3855f471123a851b9c8db1d07488af22495a4d4224cbb176a8a8444a543bcb8b9c51c8d2275122508952adce5fa066a20e91176a11ce83a5428e32386d241eb289648732d451ed2056a28925e919fc91a4d33152223a94a49c96b9c4ac444fc8eb625437cbc91a5ec90674893e5c4ea244a164cd44de76246462465e998a9070ef96a4293ced411772f25e30f4f9392d83c443f9761ac9b48891544eae724e244aaa64a54d975264a54492d83c8e8ea70a14f956225075396ba08811de750a13066a4d487a08efa3a24a092ba39fde61fc608895790753b865e4d4e128f5152464d06471f)))
(br 140
(br 133
(k 6 10 0xa564c9ea6b5712b39a8c4f54b4517f32ca346e7e28c9a99651a7d1b1664faae6ebf1925353e8d89ed5c9ba9cbf55864a7cbf14aa7a2c7c32d3e2449aa7d5717)
(k 8 14 0x9baae8f11e51d4f071265391b4ce8ec71374f9534dd4e29d5624d5b1f11e29d718392b2ec8a97747638a793cec5168e5e54d8f97599a7b4115164a9a326b218ec92aea79d43fa344797662d6c95ccc56cf66a2553d18acad148aa5ac92c2a2d649bd34538a34cd1e63cd68e26a4daec56a9e82e71ce31eb2122bf2ea5dd6c506eb1f2a7339a8a73bc4fa6a992b2a523e8aaa2c9a2945282a2c7cb1977511566389f62d1e9a29cad2ec53d1c6094a535329f9ec8c56d47a695b9a89f51e7a11e9125a5e66b474cc3153f3d5388f20f4726b3312a52d444798f3d5d93729d27112ba2429f1374f93556a9e7a614b498f3526ec5a38a73266628e8f10a3f98aab156a5b1e3f17))
(br 136
(br 73
(k 6 10 0x4a95e1ce9f371468123c57cbc569223148f4fc5c5682bcdc85c6c8148899cde560a28bcdd3ebf1375d92b181bacde2a53d2f2ee66c7)
(k 8 13 0x2fc811565fcdc7397e8f156c70fe264855f937102bf16b074786925a7157873a948d937b8afd220773faaca520e9babc5bd0228d2729b4f9ba36bf958a51468f0e295abe8e17e144ae294e73723c5590a4bce6479a483a6e3991e992b6125564dd4a65c9bd6d7e244a583a053ec525e4fd360feab958bb8b2779b93f2044aa1c458ab409352b4d28f839232ac2ccdd3e23c9b26a898fb4dd1c4accc509373d1225953d4289f1452b51638a506983a3d5ebb1679fa4e4d4aca9a4fe6ac529a9a9fe6f0b15a6493e2444d692988919ec5c48b9c4a8e62153f07558950de910f242a7c4892a4f9cc56837cd53e2152aab9b89125a5da549e92311b2fa8c549baa253e8e41e662449f9ecd58e31d0708e3cab44aaec8a8673493252a4414e2e1bc8d83a4e9f478c94dc93aec85a4ead1f69ba5a2fcc79ea4636a7))
(br 138
(br 172
(k 7 13 0x13d4c483aac205de83d84488bb9792f9d92ba3b1c83a3e5f67a98d4c9798e2463f450c74486d1752209241ec291304ea092bb09faecc524e6450da44fd1f51b045d95639d463bd66914091718e9146cd45392a5d4af1c32d1ce91d458e23ee11469b236a64ad1fa2b24384fe26d2227c53aac73d14e61c2f316a914789799d2d1ce91d458e1163faacb4a8d0299)
(br 100
(k 7 13 0x53d532b77126f555149bab647ea64dd2faa881244a196a8b6914f838c78f9377389598ee79d8a7cd49bb9e8e47de626c738be5e25ec72fc3fc7e4646e175122e39c70a2e5718f751b5334a89b31d2227caf29d1a2369b25f0b337354ccc4af8c745d3629d1a1fd2318e634ce6b49)
(br 154
(k 8 13 0x23c4f946890ab798a34fa544492626ebb13e93b4847aec5d93e93a8a849b98e46e0e58c8b26f2db49639084d0da28cfa2114e5da8a444d88f3c879568c7448794852a23c47a2447a3695608ef1de46c138913731ec2908c12cea2e10e74786f6383ea6e3655dc40a92669489d42ef614c48bc84ea58490a7c9b2c2a3448e131426eee399d52239c23dce1f5de8fa8c91a2e9f60863ab49f216ab126b32c28da5aa34a86f18e7399c79cb50b0ce2aa2443a4d428108f519421fd561d451956f32d298c5d0ba38812850b4f90b958a30c6ab31c8148a346396129c53d44b9cc53e29cc7a3883a9d222048955d4711a877997138218cc7b9a7f318b8ef257512c2b8d26462629f22ea73be1699)
(k 7 11 0x25e9525e91cf440cb4174c7b892f48f2a42ecb4511e9b8bb408d6a065a267719e92fa2da463a6e11e63a348920e91156819e891a2c8412d2db5865ad72f26f3b3792618e912ee464ad1f12f2c92b99113978c795dc4a998f21a3d444794724c51a052a27c57d1c4ad951a27c479034724d3331))))
(br 166
(k 6 12 0xa747ca8aec4f9228bb148ba668591fa891747e7a29c3ab148fd4483cf6de20ea71c31fbeaac738a72351e41d03611c2ad8bf2be662ec73a890745e7b5307344873a888162d1453a3e4d6a258e7ac7)
(k 8 12 0x31c9511ba3b14bcad4169224091b5acf46284f9d56b2d25e63aa64bc99b1ca3cdd53ca92f31d53b890bbed5448a8e7148a5ad0b14e2bd8a5ad1f2ab890b47efb4510b4a91b52853d1c57ccd0baa8c755495968c4a16286e3511e689a2b24919ce4dd23ad889b849bb9e8e26ef339d239e95120e8bd1cda9ce319973d5395526f7126e8bd6cb8ac65dcf48395e2bdce8bd1d8a2b4c913e53d8cc8afb4708f4f9531d7515151227caf3fbccb1a8f178f92f1768faaca8b1d5329e79d86662fd4527aab85cd45da5a2967a5453dc28a3cdc8fe849bd447997699a17790bb1690b4098b2befb3d9a863a36bb27a8ba9d0baa8e729d0b0ad2d5c279c7e8b41)))))))
(br 100
(br 146
(k 8 14 0x11148cbda86f310e31a5e14a9d2ae223bd1b7989f26ec791d449d9ae8b8c797888aecb2a24a4ab29d1e6979fc4fe92aca36be35cf318e88c5e864fca7a7f230c7c4cbea25663315151274c14f89b12645a74318933ba944d9164493739d269f5f9452df5f53d0f1024ecef370ff275192750c97867a18ef9bbcc50dce4dde75f0671214e9ddde28c9b2957e5d53f3b5d85ca4c9ba8abf122ef2be8ba7d664dc9d27d5653d374c5451173b166d70c651676ef53c2c5792f1def348d7648473c445598f231e72f4e86ba1e4c66f11276f329f2f1ce5653163c8d2639c54ece53d279bafc5294559b5e162a293c452f1df0b2e631dde98c8d4f3317e5188722d5e4d5565245f9ae11abfa4d46462745fa7c31a8ca72ec3baae1615e932ae2f1f)
(br 140
(k 8 14 0x1854cc98c54535774512a54d47a28c2d754d13a53d15cf410a7ad94599a8e2b3152d6539415dd4453d1c96a8b3373cec4a8c7448ea13ec714f3b51ef2224daaf2f711b5388b2b69f1514f470ad63ccdcf3528217f5926e9dd462a56495a678513abc8aba8a945d95695ae898e24af94f7d17d2aca54e912a8d0444aa359a28a797f1517e6d5768911bb88ab246c2186821d55d60de66b0b04a9d6bbadaa24d68e2744ad753599c44ac899d662a08d539331517690a266a2255113aa8dac9accc656429ad3e8a18ebb51ca8c7e9b2314a4692a2565aa6849b1c7baae6b17)
(br 138
(br 153
(k 7 10 0x17529f795c45f94354d5f6914f30b4754ed32d15e4bd53b8965256d355514b68e7b28992fee3311e648d175ed362ae8639d171cec19ad24739234bc79aaca4ae71631ca4a74b9b78c7292bf2bea650e8b59)
(k 8 14 0xbb2cca9a1688e044d6b22766290a224915373a1635e22632762fd1f988b397d9c9b95e1464eabe764de8e276c72be22151a7a3ec791bec24d8e15a931729b5f85fa4c3ba6d5e25ec72e31b1273759855686c713a7bafd571726a2ccab9792f135bacee22244930fe9b8b9374ee4627d2312a91bdcfb5d9212753746ca7b04af1364eab5ce5e50b24673d3c63c5d7e2b4468f649d3c8913e9b6ba9cab8d77ba3e4444c61642ce19da4688e045f9ce631e673d9e9e53d314dc4ea46f71ced75391b445237d8af15a8d8a79b93ad70a68d891a1aaebf3ae2e8b1264d84f94991a2ec75387f4d4c0a631148c4dc5c5693eeb5589345c46b9d5e222c0de44c616a1923a888b468e7444c64bc98d4543b3d3ca4a2250d3598c5d7e99))
(br 134
(k 8 13 0x1ce91a9c73a2c4b676a2a6b4f2467789f63d049d95fa08b339e6a97bdc9788b2246553ab2d844cda44ed668a264a72c34f9a94553c44cdc88cbc77a8a50d2faac846357e6bc8c559455f9af2ba0c2c0c69b42c96a42a2a167b9f69e4c92b42c409124b4de1d4953eaee8226cb329e4da7641d725155ee71c2558ada6e46c724644b5d4f47077b8682282f39a85db865e282ef35e164d6471f1116383ab86c24b429e5b61112bbacb699a90b0c791d868a274951aea590923444d0cbc63a3f65a493b0d74e9d463a5470cd4a51c3551e691d168333)
(k 8 14 0x1413cc93c8c51676554a59794f4d53b2aa31a9b417388b4dde63eca2d3e475128a3bcaf1126f1c27da0943524ef35caa9729ba36e753d1ca3aa615f41798bb9a9453ce5e31cbf8bc7c5f5768d956544e72252a29d1b2ad4a4ad4325eab8e735d53a1d06aa12bbe92bca94a9d2825fa24a0b2b51a285fa24a7a3f519ac2c639954a937529232565a31d5318ea9e5422d12246752a6a528ea9e548ba175d4e92fa8dc497a864bede9baa741aa8e71ce31d56b088d49ea7552a6a5a68e7304da94e8929e3cd7255d466b3309b53d2a53d439a9ce2b49b6b9272e47dcdd1b11bb289d968954d6ba29e9b472822e4c79a8fb4d473a54a5ae8954de9b515d837b1cab4dc3c9761955ea99514b444ea3355c94f558959ba4ca894a25ac74a8b922ea7b1cab9aa9c9892a2fd4a59455a54a5a689596a76662ac8dcc4b2a6ea8cd61711)))))
(br 85
(br 133
(k 8 15 0x38465cd432e8253e6b0d166538a71bc4c9fd9653d771913e294815983bcbc4c9234f65977251254f9194948aa4a9f2fe628c557d3e454679fcacee50452a833f27c9293e3fd0d0650c9aa229f1fca789fa1cfd4e15a5f29e9286795a7ca19fd36e7286a6943a093328741af9255fc9aa766728c1d53e13b254095343a78f3262a5534b1a9f412a64969f357b875c944f64aa892398a94ae9528cd3491a57410998c8a52664a8acd4236f3a790e9dc466e245412f29ecd45e67a21eba9ac449192ba0c34a7a2232e6b159f9214953724a9bbac3bb2e5ebf143988a7cc66a28e8d14e1c57f3513e9ed06422d2bf14a2fd329111a5fa7e4a51c65a3465a6633171253b8779ba2e24a814389926b2128e9ac344c91b254f9214352527e5d93da1bacbf0bf4fb2d4f1f)
(br 121
(k 8 15 0x8b41cacad43bccc2be8e918c51d6659dd2b13e579ce9b29e99a86bfaca642ee0e59495b9c7bd4c409bc8ba785f9ce8114f98a362e53d1729ecb4c8951d4995a93f1529fafcaf99cd425f594c8bb5254a23f6b0c2b50753ed3c5fcce6a132f72ec8fcce830d2669b895cce9ea18969a6c51a69d22a99a46bb8388b12a45c1d5e2629941c629773f18a99cdd7e2fcc59fc9a93513e813fa66c50fe48a2a236669d09d5f95e938bc443a97e2bc9f8f9334988b47c5295f334e95d2d45fccc5fd0577211264e8c523f410ab3540838915170d23d8bb97bdc62b9c38abd4a4bc91a2e508a940a635909b73c443fa3e9ed048fa6f354c85fc447bade9baa74d1ee9ecd48fd051b25)
(br 115
(br 146
(k 6 9 0x11526c99a6a9107f22d4a3153540aec8aaa24ce9e5665e9d93da094f9acac4f56544d3188951a6a8254490a066a9f)
(br 134
(k 5 7 0x1594aca54d44087f3e96a24516bb1164ad33151222d68ea7)
(k 8 14 0x1434fc95cd498d34a796353d764b54f471324b5355d92d53d44d692b4a893276ba2638b44d4fa6a6b3311a9991641899a39514f8b19844f95a9913e8b4e88b20d261c4612d45aa2d7618c8b27d4f3d1414d5765754d504b513ea79369da9e8e2d51722e9d13e5aaec52a9e7a14f9a92241d54a6a822fe6abb29a9ad1ca7cae672116a29e5e22d3329e76585314ed2f14f9585fcae768b88397d65324c44094f27d32c518a16549af9fcb0ab2988c5a4a34988b595a6c7dac653d462253c83936910d2ad20e9b8911168112275b8aec2b66e7da2655d3fa7d8c7da26154b5dcca3a7d1c7d959a79735aa672b9ac549b8fa27d4e53e761d42ccf6224cc4ccec2658a53d1d17ac8256ba2bac54c93753d1c52cf69a1ef4f1ee8b45c4f922a714f5da57339a9454cc29e8b472bb514f68319)))
(k 8 13 0x95d949ea7d5306fa795e26d3f3b29e3d8a7c56ca4faa73529f2313d90a33410d246a824cd221f4a75d923506561ac9ea9d3f372424f9153f87d264aaccd3a282835d9514d4a3c849ec544dc354e4cc992669d2ed5f2f13e53a9e698815d85da6f3527b418cbdc8a947455a64bc8ca5e9f12f8ad548aa672b63c1c5da7a516b253e62a88bb34e422661a2d76509163a1b2f14e56d4c83a56868918ca429f9a853c650d9192128a869458cd1ca3ab46596b2ed8e4fcae831f))))
(br 82
(br 121
(k 8 18 0x99a749396998d4c2fe665a859c5d2b9e92b9acdc4e976276ba9ac6c9b88fd6495d468a2ec8fa67519a9514ce930d059cf53a8f857a0ebb4588fcd56a17e9d16f4eabe67212a6a48eb4cca1a6f0b29f2f54ea246d3b13b53988814345f8bf62d4c21f71628bf5dcde224bca8a229d0bba1a5e52e770d17e5d90b62837a2ec557d33489424cee252d698896928ceb4cea22fcc598cdcb1933ba9332e2c5ae90d2eea3530774ed235c50242cf719985e05714890b48ea345ac9592be99c8490d44939ee8fa668f13a998af39d8a27577532b2c0ae247e422e69d98831606a345166574aecc5115458a5c4a999881afcde9a3dc2eea30d2164458a4450d5dcdc5f8e75dd4cb197b98c6e6b25)
(br 115
(k 8 15 0xa9aec4e8c529e6f4d1764cca7a98778d87727e6f3d081a98a75466e47cd45391613abf106af137a089d1ddf65a88928516bb11250a9e7a5345da2c62a9ea2314b5176a7a389d13b534de6721242478959b9595351145d472a341ae98566499d744f917212a67a177371171b23e6a15ee10a748aa3591c3350d341a2c641de825a935505164ec8b1415dad43a95150532bf858bb2bdee1e51923289242b5176bf2bd4f0d044a0d021ee833b851c2d3e1dc9f5a8a2a0c9b10687a9d8a27493921a2a6f4d0e24589b1219e9bcfb22d02872d2a0a625053133937516b223681a1ced764f4c527d5f25)
(k 7 11 0x41a749f29c53a16d305322cb34f94ecb09d8586f4de5e1bd3e28a894dd4ebb1164f9522ece2af13a2ecafa9a3629c9eb2e6f110914e99da69173038515e2d4e25e5232122ea3d767a3733723f1b13e8f9a8af27c9da8f7927465b149dcf68b1921ea092f9993b458ef2a27923e99a254e42d3329ea75986f4cd5f0d)))
(br 115
(br 70
(k 7 12 0x27d33889339a8fb54b1c4798ea313a24a91a434d1178aa43352b6246169e8914862b114f9155491526b0b116a68f39accd46bf22e4ad479089f4464a26c8b8c95d484ac98b254653a1ae41a4c95a329d999197b88b4cc63d644791b1f6691e5264cc9f4ec448b8f399cd62aaf1228d91e46ca3a36835791b4457e215351064dc944d8919ac8572a7)
(br 76
(k 8 13 0x1268325ab529c37abd0d0c553c6424d152758e13642d474f49c496168acc57e4546b578c526e96d8d4f18b3153c44a3a162a35d4b462cf6221069b2672b2d4a715196a6295abc4e9224b53e41a56bf8a881062508339922a4e94e911224e89d29e238110b35d725c54e57d464a274a718aa9116af8cd64958a95f85ccae1646d4e4f4a78889f3cc4f89d5c96b0b2cb3d928af2549995b45496334113a23c9d628244bf5494ec50e67518a958c85788b711645fd747bd264b4d)
(br 64
(k 7 12 0x13b3325b0d1154e93f210fa54b1c22d762eca343933266a11335fa8d260bb3ed3d174f8bf2a49b116a10bba7a7e421474f868bb28c3058a9f92cd47d92a1f54620c8b0fa92a1c934e8e15092b1bd2522d3e28c9f5c8215c2bb31d5a26cb914656a4c49a4e4fd364948b85a7d7f1113a2ee7a1574853abb28e16275ee1364eaec26d76a2c848593b111822ed3b2549892c2c379163eaed3f41)
(br 58
(k 7 10 0x9b31ca329c5d95a0bebb4e8bf518732e54f111724895a26c73434908eeb923d4e12cd717247d3d1351cd46393a31cbf25ab914e459a42b54e459e62229d371770d14e90ae42fd228f242a7a828bb1e6a9f1364854e639512545aa433d0b59ea9b0b13656c562210d5a9729b16a63a7c44a8c2a8e644495246362461a4790b5ca9e6a87)
(k 8 14 0x4542762a46e4286aec3bd76a318a51e2a5048b45e3286abc48906a71162d58e314a11172b13a959dc63a6d76484499cc41a428f4354e9f13d4e89d42d3d8c885a761a22cb512241a9e2a8710d0b5761c49d5794e4544a9e44895a4a8b49288a196ba8692b650bf8d8e62fd8e2457286cd4638e74d2891b18a951b48b1424eaec41976c713a56afc56922a7348b92148aa84912b4ba2e491274489c3512562b4ba46d372887f34c544ea3229ca1288a170cf42b5764fd375389d22d7f0b438792ec2eca7455222ed42092a73c9442757622e1629e8e28422a7462a167a31c8f8a9a462a8e858c78a9753f11)))))
(br 121
(br 76
(k 8 13 0x4eabc4793e20f61545315f917658a34cc9357cd4479964cca3126b914654a742ca3d7e1428f1529d57d644f9415a8f723d96544999ef352ba7b90b2a63e4ae67415f87bcd48f97f4157c345956a24e9f5c89d23c4e94642a04519c448acb5126f315f917579716445495f511728dcc66a2d4af102275725ac2ca295e24c9d5c9455ac7c54d7f3da0c9427d725689d1065690b43d37519dc9b8c54ea7c85a2a62a057e43465a755f11)
(k 8 12 0x43451e2b4f22cb33dc5da3c454f75989d2ed5e87166274b3908b388a345992f16a8bc84de1671540847e422764a81a088f434459762561a2ec959085cb164a812a61f572244b5869172d4a9d0642759a8a99173509d8bc844ea6e217379a89da0c951a166b922e8f2047f1ae22d273a9273fc2cab8b927b378795e1f53783aec22e919b8751a51e1d5721bcb9122bf40b1440a824dd273793749e4a458bf1665fcf62e9d88a7c5c5765995e4cd1f8689f4cc8babe42484caaaa555459084eacc7baee4a81a090d08b4fa662853322e1a35d1515495908553164a812364f8bf2e4b5868b517eb926e8f909d66a14f4cd7247cd470a6647e6b21087ace6e485519a8bf2be8325469514cc8ad5d472662052518a9f5fcdc2fd3a47892afe6f0f17e47859c553a27caf628bf99c5e2293))
(br 134
(k 7 11 0x454934cc978f6137474f834d1ca0c8d26a709f53b04508f64789d28491a82c72ba8f4988fd050f1a6a743897bbc274a1a79f4ba8852ba92a75048b4faec2ee9e1bd374990e4cd8e42d3e20c8724d4eb309922d3e19747439332ed26af)
(br 136
(k 7 9 0x1073ec8a8cb5da7c314ad4e92710f4faed1e27c4faee6ea721e274a769976af22e4e89f2369328f155a84fb1495a4d5e11e9f1429e9654bcdf4f27649ccd761ec8ba1e3da349aaa24c49b4668e4bd379ea7ca3a869ba4d4ec7)
(br 140
(k 8 12 0x45c8b945a08bb31e766f04b4889544d648aa8a32e6e5051e2d54163d1c398a7226f741ca3c7d17478892d58f3511f9a8a7566163bc47cd42568a9ad068e2ccad2eaa79189d31e2e870611fd8e2444fa8e91b1d4e2755a27d1757a6450506488794f93b2449f538ad146a0b1d0f23e23d8e9f15a3ebdd7619c4aa0c9f2829dbbcbb5794112a4e89f48bbc48a46c745d6623c5aa7ca191ea723eaf69a4c2ba9eb1d4e314a3c5566197174ed5e8d)
(br 144
(k 8 12 0x2ed0b1235d952c723c63a2a31e2e47c53c565e29d774bc215762763e53d044e95b6999753a3a16872ae9da8e51c875991e47d4e4dc8fb4d5e53d1714e692768b9ec9ad4c418852d5774163a4c4558e23c46cdec75983795543cf649b1c4eacd4e4bc43e2f4718e9357a346596645c9ec54779976f4e89ac7c8fb2ea629c53cbc45cec2d63f4112335a287d14ed30de57b2e6e29c1be8f2f2a2339479695f3529e5a89b53cec54d058e9f)
(br 168
(k 6 8 0x2bca91379db1c4f9234acaf4c88f276c753dac978c72bd33792629aa1691a76177655dc4f9a72f42e8f4f)
(k 8 15 0x2ec99d546394faa93d4de8b232e24c88395c53e3f2a2d6ca4cca7aa8b529e7a2065b2f18e91848a1cb99de9f978a798e9f25ea7a1c93a38b551d63a9cd4a395e47947b089f2ee6e2bcbba992f286a9cd49aa76a929e59a065a4bca3cdc9ba545997681aa89f4bc9a91f6f2c76125ec4cde7a32a998afb5cbc2ed3397a8ea9cd53ba2da45d96a4f90f53863c3c5395363d1ca3a6e409269f8b89518ea745c5d8afa3d3c6388f53dae5e2bcbb3ac4d8a9a7a56c79d9534bc63dac4dc5c498814fd3e6b312aa5d9350bb97da55752deeba89f4ad5e4bd3b9689913ebb2cc85a5f61409472629f1ee9695f2f22e9d8cb41e5f6f0a797d851e4bc992e24cd02195533d1170fabb4092a31d533125e31d3b54cb53a4b49d2d4d3182cb11653aec4fabea6244a726b7926a91dac63cce8b59))))))))))))
(br 125
(br 136
(br 74
(br 150
(k 8 12 0x8715138aac7399f1b2a2488f250cdc5d99e2ce2a48c63ccc95c553a13b2b19ec7a186326e8aadca72668aa4e6a18f4f26b072cb2b29e489dd8a690ab3089accd65678e733d2618ecf17618f335bd953a15395a2eb72a62eeca8ea6c3fad3358a84daec5d8bb4ad8eab15995acd8a81087aed8e43d2fa9869242bb9b89d4ac877388f09b3c92220d02c71773715b1b678cf236e7498e724c248cf90890adcc26925e0dca373a0495a4556750f29f94733e2e39c4d96ecf958c729c9bb3e6a99)
(br 138
(k 8 16 0xbad3cb1cfc4fe9f7d14e2ccce4595e47e7ec728ea1c6ca792653d3bbc85dd3ccdab6db371ce9ba4258f12154afb4d4c31cab4cca9ced3f3b8c726aafcdd3f4ec6511a0dd3b9a9de9e33cc7b993517661cde0e46c60ec6ab247531539ada49adc43f91a5bd943f96e62dd65646cc71ce5da0453a4537490e733cee4dd53a799b5693626d4f4fc4da8753638af16e7712ead2a68d95e9b8b8ab4d487ad37d1464e8c955dd45d90b24d562053aa9d965633c93136c49d41f9268123567311664ac63a6440a466231c91a4d6453e469d9664ed3f9088fd8d3b26e6791f63d3e6a18ec954d1b35675ac69de7461ac675ab3a91924cd265751)
(k 8 13 0x2c7793164eede9d12bcad443498e5a8b7ccc95c2d3a39ca5267953a8a1902bb15e63aa72b2458a3149f98f8528795a8d346793f44d765793fbe9075466e3cc73aa2bb2bea653c50d458f3529abc9854d4ea2049162c7416ec75d9265753a47d4eeb19e4d8bb26ef25cc9b6295b3164219f1314e67d8ceba888fcd4898cf988a7a493550e8365266a1a745d8713859f51ae933605758ec6c50eca5bcc7a48bb9096f04dd959e4cd92c70bb95cdc5dd4e9a31e3b0f)))
(br 69
(br 150
(k 6 10 0x27a31c8f8392b2ee6eb7156314bb638919089d1fc595573f2be56e72569f92b2670a0d2ce8fe39d572b40aba4764226e70a8439d56912666acf)
(k 8 17 0x33cb72cc67a7a584234e220cb32ed0248cf44e97233d0248d358a504b691dbcb6258537ca8bbc28e72ec9162cf423d0239f2a39e834d0abb7ac2a9d754a1a4912167393ba8d3473d756a2162959e33cc3790bb9b8e733cb55598f3d16e538a741cc75d8b9679d48e97648b149ba2670a762e69f519a85ddcc9d90bb1cf52b26e4b2113a29d2623ebb5599241d4f27aa7c7d6e2ac911029d6780febb55b9c5c93a55b3c679532ae3eb70b76794f55a5c9b956af958c93cc56adccb34e2e2643f976cf1224d48d73aac2663a1fd5a50d76b723e8e93f9d87fa78ad24662c96392b4dc53d5967cfc67c5d67151928f915838c99fbac4fe7a18aaf959351355595f2b8f8bb0c573aad8e29cc78b87d0c7319c33529e52d0c4d6562663ac508fb88e729a6d9f1b))
(br 99
(br 91
(k 7 11 0x83234ce57864d2456a053a264714d6a31513a22b4775ccc2053a5455a4751a1a56b2109b25d5a5a856a4a814e9850ea814d5332d1322642b8f62eea7b3298ad2648dc38a32ec92aba90a76e223cb3264d30f)
(k 8 16 0x4ddc499a26530755c536628e2454fe4ac4dcb51b43caf651663f831a0e866912d4d8a726e862cc9b9ac74205213fd044e90f238852e93743c4ec54a3c6eca45d3743ce626c9a90ead136b32be9e7b0f25d93a20d421372d5695e4851f454569372d4391526d3246b9ca189d3d8a12464220cb2a8e8ea83435443acd65a15d1d1367b8d93328c98d4c419768ec842b59e58e3e9f95f1b13a408854ccb5ceab19da4915496e22435f5592148c9fa6cfe29c9d468a72ac5d9c4b8a34919fea2574bb10f42d945793f63e9251ea3151d725a184deea579659f94fa8c55331565d94f1b2a253c866ac927aa889b1c6862b491204999a9511423ac9b48cd496a2a18e7f435d94327e2acaa1751b3526d4e27e408594888f46c544fd232115148cb4fec3))
(k 8 13 0x34cae33ce7370e1578eb34d2d4856e56a7449849ade2a67a3c9692e75aac568912aea7ab59e30e8f1b186478ab3152e07f62aac5089b4e91b1c33f52aec47d76b973935274315154dae45d89d95aac46e6a1d62aad1424d92b6293f46d8646d371d55aa56789726ea991a33d7226d5b63126d34b49e8a6aec99cb58a4cd3d5262a44e4a9d5b824536cf19ea50fe698854989361ab4738994b8cf8daac759154b95322a9d87ade2e811a64f67e26a53e43614de6653d334dcc28cf3f8a862a6aa7a5f612429acde5a5453d53c95a5b372564dd1c44f0a384cf3f8d93721c67a4299a5b2f578cf27499a5b375b89ad6cc50b8a56cf29e36314a79fa5b3d0c6b3e374715e539656789d25d6f158b8a52562049bb093128f614e95b51cc528e9b8d93f4ae6ecf0934d91ac92fa8a92f13b2bb093b4ae6e3ad4fa9ade1eb3))))
(br 146
(br 149
(k 6 11 0xe751c6794573d04a8cd45056e304e12365c98f41628f74e8b931c70c6d2d67c5c31ee250aa24ed471575964c541fd562ae8b2ce8a4d499a88cf34e6633e2a938ef90c2c2056e648b32de165665f0f)
(br 158
(k 7 14 0xb312264a9ccf2744e5d696cdc4e5eeab27e968b8b26435319e49d92c72a68b971649179095319e60c74a9a3b715953528a93b269254ce7a896330c67bccbb242c9a0c6c5489ddc4a8d659315070c868a558abc86a70b159528f326ea998f4d5b850c754d6790b19e85dc5930f)
(br 77
(k 7 11 0x26690dbc52a4345127738e74b646c725b530b77b863bdd9e33c79cb68f1718e595171c351678e7122cf7b8cf1ce4759ec72a455d4567ace8e474f399c6c7b96567933799532a467acc67b1e3a19eacace5f0f13b7393f919312f771113598b877873cc62f594cc547b88b2964222d7265490a3451642a54e956486a70b)
(br 68
(k 7 12 0x1512b2a88c4a09b48dd748dcd4b4a2a46e82811159b915a993a8d8733ac67a3c9d46cee474c9458c52950317099abd925bd4a5054d4691b42c3263f173b8aa88f2ea6a5169ac923e2de16a54584badc858a9c2d76a540c848e99e3cccf2dd1a1e69aadccf408cf4854aa9226469393262e4551b9188bd063ac7)
(br 59
(k 7 12 0x9d5148794b37236506e29a8a9da5037923755126698c3b79418d8eb558af46ea71723646d4a47e2e32516294b740c8429c9d5b8c567aa48e986c711f8ba2a534c94e93f454a915164c868a1d7174848ad148aa436f5592d4547099e85c3ea6384a9c748ed04a8cd63663dcc70a426095323b1b508e1504c122e39e36638e6ca475212cb6913341308f346d0ba89178a852a934d21679a2ec91e685d053b85)
(k 8 13 0xb92ac7b91533e2e90a0467a2c8595367aa4c7116679179090b22ecf5488bb258f972365298e46c9d2ca8ad4d6646c9d3ebbc43d025498e2ac9d31cfa2a4c750c7c54dde638bb33e363dccf8b8f787a2a8f1e6878d09856516751708618e85caac4598e9d28d921669d529451724ec5c6794b1b2a30ba0848a4ca6a1e3ce828d1661869a33cbba0a043bd3a3bd1e24d66c91968784d24c9d47a944791b54d662cccb54c76e665))))))
(br 138
(br 100
(br 89
(k 6 13 0x45cc11224ad2448d350cf3f0cf474dc9ac5d9e2ac958ff2345dee0ff3d53a8439877458693a8c753cec8e91b27b237b899c8e6e3dc7f8b8f345c79a3e1e93135678a119e49a362eaf)
(br 69
(k 7 11 0xa12628ecec9e93f9c91f54ea24f54fa4c8c176a173850d4646544ad245314acd413653b9e7639ca7dc64639e1651456cdd4f15f278e8e729c3bb3c44abe6b2109333c7baae3a33e76136e73ce6a5cc9b13650a04ad918cf39e172b24626c9367831b1d4e42d561cc23686cf57921274c115e49cc56f17)
(k 8 13 0x5c521083508752ed462ed3623ca356cd44d95b470c336a922848d276679091b4889198c74488a1448af3f857b0ce626ea60e6a12ae871726a1eeba9819fa86b21a44e8fea1a489d2e33f908a34ec55a849a91b1fa8c8c9a9464846d4c63a29caf0e7371eeab8b9dc339599a8a18e8a14fc4d95749918ad1264dadc7598eab8b88f19e73d8c5bb04519573f292a2873adee22defa9d90a0493a662063a27f51526462b53b146f312650c2c514a3526ca142c7acc8c988a349e931d9591b19e5397548d0b55a84b4a9248dc438956489435109b248e7476ca5a5b1dca93319a931126b7186a72847baae2e1d48d17385a7629e2f7d2da5f68aa889ba4e245d8cf338b760c7433ec647ce79f8e7a8cd64295)))
(br 154
(br 64
(k 8 12 0xb328c56850a42935db9c8598e142f35c898a54b8a8a4aa42a15d97142c4d9d45da555a2b44ee1646a849359b3c49a5a2a5ce0f3612c2a91ce9bda6e245c4bb9d1f9090b45c4db9e62b712a2656e4c4499d449a42955686318ead50850d8496b1c8da548fa7f215192d24ca159b0c4591757d1e1ce8b4b4f7a7890b9cc38f8b1aec4b9228d8e745cacb9d1d9e1cebb1cef31769ddc5590c773d842b48373cc67eab)
(k 8 13 0x308b8cc4e2a9224478af438395c5865152655a843d9ce2cd8646d262ccc755a4456856bcd2623d6e25491559a45b9261ce715586923f214c55a0e351146188f33111223eab34c852a09b6394659b0c930fe59b3c31dce4ad66ab488a70feb72ad72750835196120ca9ce463cad5e46cb091e9379849ae450a9c50926b30ce79abd9e4e52b4dc38ae4798e28f5b8af0d28f26e599cc3489c99d4229d22c7618592e46915e6118e31d21349c463a166192b258cf30d0b419e6a11ce5496639d169155a34679e631d225a4b498f715085baa495c8c399570ba888dbbc6258ec31225092b79a46cf42ec215717126f30c78e8c78bb3c67c2e6299))
(br 172
(k 8 12 0x256609c4ad186a1224619562ad52bca4423d2a2ad4221cab24d2269172608932ad2275034a445ca859e52517738a161a344b92d47ca9927175b9173dd562ecb72568baadce25693d8cd3304556932d61a04999e68e8cb918cf31c5c58e31e5651a891718e452468b9b463d2463a554215acf12363b9c8bb0d22114cf1531d126e73cd0b08354aa25116e4ad565c98e7115663a46622ac2b4ea4a8b7c089569732312e2988ab1e8b736da467a4473845b08c798aa50299)
(br 85
(k 7 10 0x1842a59f532ae256aa9e87fb889118e81b4971246731711e8b8e7678c716f63a7849a34c49a55f21166678e7548afb9e422ae8fa04aaac299b497114473a3e811364aa66632b0e740873a04739e66918e99af93751cf330c1eb3ef62bee73ccc333f1233e8749)
(k 8 13 0x29ebb2cc4b91f0f24287abd1f27247c5c4b8ef579969915e538c728c41abd1a31caf4c921142bb29ca4a4252532af49b9c24d724ac24e934523eb925b534092124d1e13340a62ef10349161408819bcac3a875478752a50321739575149d9732128a5953ba78ff2b2af538592115a52531a9a044989398ae440b1c4c4c1a992d5993d7987f3dd268f8badc194f21948f3895a2931b23d42167451fd224842bca790a54478da4a86f9088fa4a844a94e913492123695126913a87315e2e54248ce4578b92bd43612e33111eb0a62488af50d251a51549292479436118e5ccc532cf0ef50921448a14888912a913a8af166731128f0ce48b1d1a5245b98f314c889264bb2c298a42ad25a6388f9091f95a8c90926a10ee96acd02c3)))))
(br 142
(br 133
(k 7 12 0x1354f48bd0495a469ad649da6b6912a2ddde26eef598cf9ad149ad2c9aa5639ca1a0f575194328a671cec11927399e83a2d761cf45a594f69c844996e28ab7958b755ea62ad459a8b7161a7d8cc190895cdda7331454dd315b9755985bda4b98b93b2e6424ed37276b3486a70f2569a8e71cf2b4d68a4d66e39d7327)
(br 135
(k 7 12 0x4baed1f12e26e7a2bd8a998ef8fa4c62996990ad4984dd2a9357a422be2e266af54b844ed31408899b9451d51ea4a423154525abb48449d244b57753798a4d4cc72e44d926c529e2eb71422844894ab3a984acb45498a2dc934ad6cabcf642254196364c572244e6b3262a9961a1b1e924853912659cdc24ce69bd4cb90a14db1e2ecf0612bf3d5d5654296159cacd4d4919f21a294a5952ac9)
(br 131
(k 7 11 0x2aceb14a53c6c324c590a042ad1b678c51765bcf4286af67d6e4212157b3c39a9e2e8b1ee93ab23de923162e47d492b291285719a8bb3143a9122ad8b5b90a542955e2c29eabe362865a2adee49e3e2bd8a24296b3c96add4ea92861bd2d508f748837d0c96cd6424e52710a9ad844d67b2164834c856e4e5214b490cf440aec93c7d86c7)
(br 139
(k 8 12 0x4d43fa4c23c47d4d6624d5ee12a65798e55b242cd8e24d2d558935c97526252d5d4b12b2da9adc2dea62cab70d35b9fc5b95e9310289968b931e722e4c73ac4acb6971f0eba58f7c089126ee13065a55c8de045598f2da08f716e60cb6b2385419c8c316eab23631d6f5b90b146397224d1e4f6a62ca8f2acb931e7231cb927297d4e962bd8d165ab98e24d23312f26171b4913d5d6a6b1acb398d85ba54a7b14a5283552aea98ab6295350eab3d15760636b18a54588da2444cf54f57d6e4228485152e12424852a69121349125c89b489d42d9229996b3c7b9c223cc131e4218e57b3cc332636938e10a990b3c63c7c49d1c9acf55a4841cd9f1b1d6ab3b8679cc779168f27a4d4c9a0c6c1d58664b1d1207367c6c67ae4c72ad36a7)
(br 137
(k 8 12 0xa792f9cc6c9d9574cec28da3c7ba3696ae467861634a7ded67a0933b8d149b857b9cb71374ab3e6625cb7adc84a2a8e58539193457b8e725a558a5a2b3c909212cec239e8a93999458f91b1928122c67992952ca57acd7622457a6d8b3526a2658a8f93b15f350999acb4a3c6cb7a67216789abdcbb2259256d4747d86c7276708b35b870bdd763bd8a5953b484b7a5f1b123b78c7316b65a6cb2d679575cd353ad1ba387bbbe3f53)
(br 103
(k 8 14 0x5c54518aa906d5170a3152a29552636e3411524acc4b2b0b3929e9895faa94153d6128662d56de2bd4528aaad5d2f53eb62a54f0ef386fb579ec84aba7a4f454a874527a9bdd4adcb6c255d454b68259662505439ccd4ab836a42932bf35112c929547b095f4d4d0b24a2a9547a09354f4a1a9f6598cac29edeab896d049ad5c9cd7dee4e5314b65e4e52d59477dce9e60541a3d4cc6963bc981072a531496d56de4bce0939c6d8459dccc3d3eb64dccd9c345b28b314e62a4446a867a60495256a0e368f49)
(k 7 13 0xa12bc20d5ee72945989573aac57956c90e177895579963bcab941254afcac4ac84ab92b3573a5eaf99a4c515357b8c90ee4f5e697a944b9652967a25dc21cdce64a4dde2ac255df5b1df3d0f377a5f335794726ac32ad8ebb1de524ef2432f12a5289549abdce146871269aabde661b142b499296665067a235164a88d549492cd864f4a525592a7)))))))
(br 154
(k 8 15 0x58d532c6e73844fde75b0c547cea46993511a773ccc9c9125548f957639988da88b1aee7a224998a32ae3e57a4de61debb31455c7c8fabdc239c4498f1f61844aec285773d649b94f473abc44a721869356c7c448e1a8a7a225514ba675711f3acb59f1b13f559721d58e31c2255acf316b6324c719eab9ec5c678cf969422ecc533e66116bb22eaf1e7579e8e1326a2112f3116bb11abcce463b263f0727a2293b2854a244ea39cbb628f3324778e72def233d8a81a28cf23e81a98cf22c97a7e9728ca892fb0aa73323e41d514a8a9c7d16bb558499d44989124cea46de449b1450d45730b)
(br 160
(k 8 11 0x39ce13144092a62cb42ed855298b3d153be94a3bd9247cc9a88cf1de67bceb74519e798cf266a573d54a9aaa5148faeccf79844ccd5173a47130812148fb3c64cf70a47c3b95b3d5298a32ea7ab6cf1273acf6ab17127c28cfb798b58d5647ea633cab654caa94c5a694f54e7a4fc67dbc9fa2e2ed6f73aac40ae4b7d4eaa5ad2324c2fb57678937389d58d6e810cf4e8bba8b244594bb18e747ca79f89769a968b0b)
(br 166
(k 8 12 0x16f19e3bd274514567aad5316e67c4c5bd3a42c22a068a33ea70f1e673a465f51640c1c48a1e45d6bdc88b45f02a495131c44e5441b152a33d3d19e739d485b144098a24cea24d2a6112f859239990b9ee56aa8d2b6879178fa66a896f5472a41c9fc5eaa13b0fa2b2440996614858cfc2a067a176816289589d9794f9dc2c859179da5f1f1ce45ede45ea6b09573d0b72ae1689ccf2a42d1725e2cc81b7b1641ec385167452164ed2f45d02c508154e168ba26ba1c48fa2447cf56aa5)
(k 8 13 0x13b6544ef0a852b64be6685a948b943858a543e76c5216b525e8593148efa4bd1e9b90739d5633d2327e65c2ea7551762453bc2917ca9174ed8a09db7a6e4fea717143a9c2eaa45d1b5acf43165e5591f4bede69555a99512d71245d0fcacb4838c4c7e5e33e46624c4b3e762575732c9fc8c4eb02a8d7c55d9e87d4d3b1ce2baa52bf7dc68bb8793fb1e242e95119449ad6fb71116598932cd3a55e5617452768589ddf499e549da249dd452a27497a254a2ef174ec85e248baba30d5dc290b22eb3caa967a4bd532179527a7995f5ae1642e5f7d2669189d8592fa88cf54d0bca93d42ebb71aa8cf54c8fcbc9ea770f19f1315f5d96ec69575ae7a4492f49ea26055113ae1ca95754c3beae73d7c5d96e205ce831de73e2f122aebb1429dcf432a2551b8c2e8ac9))))))))
(br 131
(br 136
(br 99
(k 8 12 0x7b2269b14ea309f53aec2869f53a2651b84a1a2e2744ecbe6648d4e4a427657152572170aac26c525029d2ba611028b9996b26696aae5627c96aaca3918531bc50a652129a4cc9e26cf0fe45c56a57334e8accad561a42d430a76ee13b2db289718a9d97ccc5de668b5d94f4bc8d0cf96d949094f96ca40df2f96d462612b211472d91adc318954564226e5a1514ad8d2b938691219483d946a2951d6388a198e5a33d2993a144b96f13f3cca464d465a4ed519393f90cd44b6664ad499d9514fc48a2e87155d89b2344d89fced1b151519095193a5a5449b8aa5432455aee66a19753ad272a32d9dcd54ec3)
(br 74
(br 107
(k 5 8 0x2bcab1167f0b528e52478cf55c545b88b99c2c42e9e2ac479866611f34aad6a266ab23d16bb)
(br 117
(k 7 11 0x7d25286a7ca50fa486164ce2a4a53345d3a14d4e454798673314e5d94c4e98cb611e9d13ebb0aa14d3a7b2668b3488f43453947292425392b9989f8ba74eeb727e27c2d90e4d52f2913e8f5d88696c8e9bc9753b0c96aa24fa1a9095127e7e2dd0b11ebb3a90d4bc97a2e97116872429f4e97f4cc4fd1c61c754eab)
(k 8 13 0x95d745d8bb4e87162d3485977354744dd8626b4f85859652bb99c550f1762da2ac9d90aee662ae56898c329e472d1164d51742c45b14435167f1461a5169d5b845a5ac561895aad2923c479fc55a755e4b4b52c28e9735b65211f6f103610693094d3cca4b0cde5a12f291868f4de4f3516e3a89f4dc349f96a4a516274af99c8576f3186969514b6ba4dc62cb666142bb5d41fd77652ba4ceea52c9e1a22ca31173314657894e3d4d998f3a5cb43391622c7e5095f279a8c34562e1461a55ec30bb4eaa22ec7f968a157ccca745c2ecc3348693894248a2e42cf)))
(br 69
(k 8 15 0x535355a53752c4e99e53c5c2eeda33ec70d27a58c94d748594f4d5a83aa0c5da9c8f13656a045da442ad7653a854a33cd34743899f4d628bb13385986245776d1766bc4c6bd3c2ede653c766b211866ba3a294c333e9a2dca5ae85da6acf2a6d78695d30c909519aaec908f39ab3c8599ed74f9372e44dd9ebb19ec518a9d95c9c9f8ad9089fa7d213a8ad47cfe16f652953a0e69f53bac34ceb5594b2d4a753d6e284bb678bb33d861ceb72e6cf2ac21d76565576b132b51ce2859ec3958a5c2c79aecc30ea3fbac1a48fdade6758cf61c844e96a5b953739866bcfc799872b4f8b72bc5ba56ab16e56b4c559495bbac67b0e2f1522a3cc798febb29e6a27c628b74ebcc79d8cd78b85a922bb133b2a74a786873aec9b89b5cb3c55b144556e2ed9e58dce9d9589aa844fad440b16432d)
(br 64
(k 7 13 0x314bb27b3f4b462a748aa6a6298462a5a4e9bc4e89d37d3c5d8759a98a7d137678b1b3e2a4293f26ecf528a562b0c5ca6a2ed224a52d4c9272bb21528bb214a54ec346289aaed5d3e8851fcc516e9aa57154c93f1771519e62c9d2d61a7c5b856c54fe0ad4d922d3678ab25d8a2dc9f0e6bf0d38aab53b17)
(k 8 14 0x5d986851a675cd453932b52c62dc30d562ed6f3f52dd626e53a94b5908bb938a10ea9d1a650b3c67a9e5a33ca72ba9d16e53bac4ed564de523ccc39e8f33acc3a4c5434e6a34ceb9e89dae8cfa6c8433da61d53a5398b2d8b9dc618fe30d7653c994e842b0c8ed0c835391f474a7a58a529c4fe9a35e7ab5176c50c353e7e29d4fa895f359086b29c9d1e67f17e55a5c67abc2469ea31e62c294bcd6abb0a77591e9bb0e2a226b730c519864fcc315d9a9f576f326a23d864c94ecf146d7938a7276295d6575773f4ae1e6155d0b3174ac5d94e2dd6b0d16e62c843f927678f330c3f9ceb55d8c32658a53cd65a9f)))))
(br 140
(br 157
(k 7 13 0x2d28e93f3be8aa6a542758e5167e8be1429559a2c3461939758958dcd49f9395a66aa69159e91b27263c54e37130251e8a4b464a8f35534c36110d3a9458eab245e9a1cf15648c743463a37357088ad670214abb4cc8dc2c9cd1ec24d48dcf431d0d9aab29ec56e2911ce46d2d27ca928a9cbacd79a92925b35779398bb049192d3065264a9b51)
(k 8 15 0x51475a7c75b1c9c8956993346d573522e2ad1b5166a42cd3a6c84708d3558a734d86c10951af0b5588ec3453b4cc76193545d9e2ecc364a4494a1b51146619235d8a32ed138a9292a4ae88b9ac8666878954a4aeaa64ce8e4f6ee898e1a2cd636e72d627e6baae1648d516789f649173ac60a7c90b1d86485332e2b093346dc3351339a98e4d6c2326a227d83291924f5871d1d694a43173b91747477a2ec327ac9428c32eca7a6e899212a6671515d30c45ddd459ac6d0f73d5c9089ac85a64d45691564b0cbb998cf4a517476262da4e5c232653358dabc4cdce13ec1948e74cc4a90b2945d921cf514c889a4461b063b2d))
(br 142
(br 83
(br 144
(k 7 11 0x163147432869bc6c609172318250e3661a4634cc33b8a328f1b18f2342d5c7599e5d923738eb3b92942d2467a16558556490b33cd225247b0cab4684ab0d4aa10c7ad88d698cf12ac38dabc8d979316b69491b3ae8f2d)
(k 8 13 0x186952a464d4c6495349186638c34a953351330d0c74f84cced6e4d5562765267e9cbac5a5399da87276187312b0d25317698ab436164ee46e118630c47cd53e186eb2261a548d309f61bae2ec110ab8875b0e92454da1cd2a46d712a66d11ba9a544b51b61d258e294e128637956c70c761a7e7e3dcb49549384570932850c330a54c0a961a5493b31cf7247272f2a4a731b13f2d9a8859c2eb0d39cc6d2d8ba84648cf3163622cc95c885478e10779a8ea42b0d8e30c61a1631dd7354f8c314a39d1eef2166483b9d587354a90b5494918461956850c2951cea523e758684e586eb26e9cc6c69cb62e91))
(br 76
(k 8 16 0x63c54c51ee49e3e2255e50cd447dd66993bb58cf61a9f452c6699ee5164f3d18b4d12a6393b43eaa2a495a68b1e14a99e862a065b810c793a96aa8c31154fa28f7a68cf96e44a2aae53d454d4639433d8aa1f7131a8791b4b542214a5488ab33e3e4f49ade54f7b8619d4b5a44a11cf718ad2463485315222e6a7bdd0f1ceabc56e221e31cc38f9ce31d0a96a042562aa11ee96a4703591e63cef2454c7618852962e0ef1529381b88619e4579878150ca45b992948f3628a4bcce78aa162ab1b49d2d192c72d2a2863b3e5b3528b0dbc85195f152ae57c9c86a6b1b11262cb5865151b5a467cb49aa5aa4c569f61)
(br 167
(k 8 12 0xf71ce48d9e57a6c578e163a8c5b8ef12b2167b4c799ae2429567842b3d8eab1e6679132731b5587f12a4db3cc569c5c2ed3e2ed56242ab859613050b5b85d29523142578e231d226324e91d9c77a434d678892ed1314691c849da472d7387bbcc5bc4d23182d370a2c4dcaf779395be6aa49459f939177436389fb9cc7abca2a862864757526424d48fd4c50c2cacc8c4dd0e4e149c8a84c10a3408a333e6a4d58ea4d8467a465168721968a4a2ecf27aad9435db1e36c3)
(br 139
(k 7 12 0x27a9d93baada43067aa18d3a3d643f9d667d24698f334eb23ce924bd4975d2c55ca1aca922acacb15d73f142698ab75ce4a48773a957858eb0ebaaca50b448af292d36795734d8b211573167a286cfaa93d0afa1a8f55948b1b3e720915597d4db3e931b122252f33f92931d1227cc3628d34859f2d)
(br 97
(br 98
(k 6 8 0x23ca50ab90a0477922226428b1de528b4b8440d848adc66a2ac40cb446abe429505b409274b5229f)
(k 8 14 0x7118436ab40e5428515a55a44368a14a8634889f252ef42b24228da454aa4a47b429822caef18f15136651de855688f489712b6610ee3bd3e27ce7150ef968ef8a99590a364864f294aa049f8772be428d95b1432993a94479274852a254f2484e223e9527d8227c9b4889f5c52130477a3e73851a04ee952344a936918a9d44791a21547039308511843942974a50ab63a35420ba52a84f20ef2126b2d11e42c9c4a9371b488a12bc5292b2712b1b38b3c4d95a4846b4a8ef4fc9090e6b2528db3d421d42eeaf2146d274290d26b699d86b49e3f0b161528a18a855e42a511b15c3945456d6454c11292850baaa7aa2895a6c849099e8d8a18ad8485955939618a9a196da72a22a8113f3f1225a502c724e2853e2858f351230d2e651dce57955516ae96c86f24848126a4095465214288a34087346a54c289))
(k 6 9 0x2bd2123e4888990a949d95e4552d10b215da7c3a89f628fe48576ab16e578b78a8899487f628f35263ee114242c2ca5a7e8d89eaec9fc56424565ae7))))))
(br 148
(br 64
(br 162
(k 8 12 0x26aad146ef1369f31c2ed1b67885798a185890bcc90b8485a36cf39eba38448d76799aecf39e9e8b18a42d7126ae7ae8ef4849ab045ddc69e7d12b42c5bb1f020c50b1ce79b8a64b88c0b3c5692ab72e2a57794928445b9e562ace163ccc9390a27cee242a31468515a51a84991a69508b90a959e0a33ba546508b90a951239c7791595e044da2a1dce74a8ef26d0a22d1b52c8473a5625642c12364ad8239e43715d9813ac73c858ac3)
(br 150
(k 8 12 0xc73ad632936d186a3a7759192328c93a94330d0b652da8b875ac899aecb3b1d17b290d12517caa544f98ec516e4e955519652661a26ab70bb73a8c91a1aab4a8c0a643fa2c4a9d6c34f849292cf12ac363d842b4ea2ec79ab66a13ea31764dadcab1865d8e73a917a6d54156c35d8fe27d9f354a8bb30d8b2113e5589f6487d1de90ccc8b738d38b8ef5955509f4acd4999922549f45ceb1509551a2586c10ad176559a81f576559162a0bb6798765428298fabb2ad2aa1)
(br 174
(k 7 12 0x10f3dc99cac5b9572124e70b1d171ceb885bb84c131e60dc52a30cad21a0e8ab70e044fb057142d94c094990a2e2dcc322f71d293f21f71b2a9499a421169b5d8fe585ee484aa484f72768fdb49ba76509cf614a9215c4afc7d4b351e66397d5950a4ad0f738c18f9359db149aa664ad471865da846199e8b9deae1870d4ac93b1e762fcbb17f1b43dce484552de8ba548ba969355)
(k 8 14 0x4cd6129461a6ea39373b8bb17e55ccdce17685266b9a94955084592acf24e21586bba4d54618a12fcd2c7d4a39d8b3d2168ba6628c51917332674f7395f14628ca5188d734db63e0ff4f15467a948fa55433526634d8612a3bd56921d4a7ab45da545d986a53163e3133519ea51869550d345d8ab6789f5c4c11a67633cbb27e60b0cb89833b2e66489d8b97167d24ee16ea3242ab13f22d46485365595ac3157170c127eb75195a559634fc8b5dd3c5ba65ce155618c718e645e6aa9aa932108a5c9e54315133739424dce71ce4fdb6924cd0f39d7dac8a7b9d3b21e8bac243f224aa86ca5cd6d1876128759292caa5461a94aba1e53c9bb0e7e55e6765868c31868ba14909d69ba1ea523687b167a4843b957caa9450a1f650c38fb169b81))))
(br 80
(br 82
(k 6 9 0x2ecd310d618cf8b9dc67927618e6177215586745d1e8b0eb2358630c7315d769f0fe30cbb177552ba248c3aac3461cd4aa42ccf348bb24e8bb0cf295)
(br 70
(k 6 9 0x22f210da2aca7908aba484954571526ca852a231c63a9cb9368a3d84649cf55187519089f45e9315127618899de2e1aeab30d1626c8a93b53b0cab639272164fd87154fcd43f87babd5630d4e95)
(k 8 13 0x1df5d5242ae1a30d651571742d5463831b0cda30d3f15083638779551249c6f27c999ecda11455b1c9f3ecd40e64faecfa1ee668b88f42d8630d0b28d4e4d42ac2d56950bb6788f1bc5262a2ed2b590a777d1c5dc8c738772a9215da1653cd5860731507d5d88961cd479ad47988f33e4e1eebb85a553e1dc90a17152174522e2eca74593e63cd42eda639e6a48e1695559a433833a4e99b0d4e266c310f1b5789f5a9175684aeba46e6ac726a9f434538aa1f51b23685a895d4d6729555b8469a6a2d52dc88ef117451a6b50ba524db152570231d171de6d19e31d17d08efb0cd49ac3461a54c21fc9a9ae9f26a57bbc57a544489b67b1c859cf0da88c339cf299)))
(br 96
(k 8 11 0x8929c29d1239d3ab715e53a1c4eaac36865448f22ca391150a9f22a8b8ef9a89f428851fc51a9c3e90e4914632a245d8ef539e52ac9176618ad368f314f173b8a718a86a74c31ae870e74eaad1622ca708b32a2461956854f9a41b4a35b8a3618b7187173b8bb0eb44b0d174f89d39c53a2e9f15a87216ab12e4fb0d1630c9f1873b14e5d87322e9e8b8a348586e713f1f0ca21c7d2491b4485f21cc2774a9d44cd462acee2ad174f873a8c61abd2a27c791ac5b9d4739fcaea75168d)
(br 168
(k 8 16 0xb721ac305d9691546cee2ad5e8f8ab42b3c47caf9aa7e27c858693527d1677bcc8db9c3cd567390d255122dce730cf2750f33b89f8f90a47caf4c87727c61a14f2a52364ccae93f3531eca42a344d91b528854ac73957354a8eb1d63ecd53f4f861a54519349acec55abc9693b939dd1f2ba3fa158ec91de5758e2b47d294a25146d362d6a546393e47d1bb2cd46c52b0d19d51e775d4492b28a6d25663a548dd744a87d2689fb2cd469c34f2e128a22586ae89913264d255d11256caf4ccd5de1dc5a95e5592361a661a1572b2b435d2b679ce2b52b85a6428dc2739d473a352a30d1f11baa8c38a91f2ae6ac910a326362662acf639842dc754a8af469554e8754d55a15e9512a8f8b54cdce7509f428c3578f38fa948d448b5abb2d294448e730e6639caf53d54a7a3e5784ae565b35187156497321)
(br 176
(k 8 15 0x13e7d16e9d18a850da8d26a43702246ab9ca5429492c90b75349cd552a4566a2be1a314a518755ae9e48692a1e4a5aea248a99e29d1a39c73a474d2170d13373c549694f550af5dcd52a19eaf5254a0fef35a8b991af30a7678af215875716e26c953a91ae71e63acb51246ca52664a8af4b54f552361f65b35648cf4d446905732115e454999a915a4844cd6ba4848d2432b458c921442b3d8e112c91ce3be5aaea661a15ec31e685aac5da462ad9e858bb43dceb71563c9d428d9e0aeb72bcab799ce85a6451d5e4853573a352a61)
(br 112
(k 8 14 0x1165594e7d2b429d6a27d8a851a631cae858b72b499916ab678eb18e8daad8a3a8c31eeab242d342d4e9511729dd622e95698f34593331c33a2d569d0c753921558ab57a345589b22d5a14657b3c3b9d48715e859357b94eab11f7b94e3f8eab74a855ab44aabc45e92ae87d22ce71ce754aadd3a1462bd162bcaa3ad551507f57a551a6115d18e3ad553a528af27d1a2ac85156539452ac922a61885a288539eba2dc618d33bd5c458f34ad86435a68dabc42e9a5f4a7a2c7e424851522a0d243951f4619375d2488d15a5519485021618695b90e46a54c20958ad94b298b5d4f457d3431642654614a90faed17028911f5b84abacd353861a547b8fe9f5a8bf5288322c4fa36c311a9b12b4ab4d5e79)
(br 92
(k 5 8 0x514f34e8f33e88b429a43262a2b66a629d4738beee4699aa2a8d)
(br 100
(k 7 10 0x2af5d2eea494f526bb2d25a10d34ae9494f461d372aa5176154ef2955e46caf2de77ab96d2eca7a4844e54850b23aa565b552fa5555e18693150bb7389546e3e224a557853a555d0bb4a8c3ccdb65b35)
(k 8 16 0x27d0b10b4f9f48509f61ab44591e42cea3cd0a33d0b1e685a28b72be2a9d1e61ed9e186d3378c3a3885b0cab918a7d745d99f491cf4518673d54858b457df4a4b1ad496a29e8a45c45b9eaa39ca2654af11673d54b530d3429e9245eaa8a9d56e47c2bcab79a164cdcebb13373a9e6a9516eae8ab16e7516e95aa8ab116af8a8e72be6a8d11f5d8ef538bf4e88547d9e27c8594e8b106772088fa2c22d9eaf28a945b93e05485568f35a8a2aaab725aaa8b4619cf7d1e62dca76793e1cd874d15e7393f354a92d39ccaa54872c69f8e7968c72563eb70674aa7cea28c459de22de6851862aec379a2eaf0f3458c34f8f34352b1f528a733a6392b34abc4f92b4ac7d1a89)))))))))
(br 144
(br 166
(k 8 14 0xc333cb692aa7b9cb8a4ea7d5cb6a9e47aa65c98f1f25a798b4c2ca3b3e3e50a04b08cf5594e39d8aa8881062694e8f342d4f1ce85ccc6788b5587740b0c85a46a72de618eb1cf33a9c5f2a2048b9cec52668ba7551ae88fd1485aad6aa5116a28c54e8c530c859deae18eb532ac3b0c9adac97d3c4ecce3e34c97b0d5e5bd534f692e123e3cce7998813aaa24cd175472a30ca7528c720499a2f951d66794e29aa92d2bc89d466ac9061aa8c52573a2748b3489fccf721a473b14a9956a518663a563e2745398b9d19e73ee4559a55e0c3552aaa3e7485ee45393a69ab93531c63a54a5508cf1569514767d56928d)
(br 154
(k 8 18 0x54455cccc38e18d94b54e7e2ad5308faaac2a9ccca5c54448bb52cf46227f0b11661a9c99a2a50e7abb34db49ea8e28e9630d762fe67772a25be962ae7e4cd4b5dd3c5d99e42d4b4518a9e8b8ccc6245453cf4d255533384d7bb90ba28c348d33a78d729ecf3851726693a8af33bd5c53cb5d4c7094b452cf792f244d74648f370d46e63ad51117431e75346ebe13577192ccae49fdbcc724f53b494754450e1622ea76d2a727286a9a37771ce0d379529c345bec7c4492a3cc4fee4799a51a31d923bc8f1c48d254539a54aaf12a638c319f131e727468cf0e473cf43cd762ec2b15172552550242d1f176391768f8c3daa24a7a8b5129e57cf54aa114f7391f5b848a9cbb51d865e451a44b9679470c25b4ea9187573aec5db142558679a8ecf409550a7daa2473d45932d)
(k 8 13 0x13f14655ccca3ce44feab5122e978a73168f5d16a53d14558a7a8e464cd1718723a98c3a3cf451e2a54d479e95f4be8b1f186698e7a993d8b899d5461d164633cc334e8f570f334e2e30d1f9792b26661cbc4ec5e8eaf153aa9334bd1751d9e34d47133aac8d4f49216217719e97d15e73ae33d28f495462a6150b2255113b0d147cacb4beaa3154a8a755caf217952162daab8bdf499a36a88a742f2a42ebb71aa98d4e4a3d249997dcad548ba175d186538c34fcf54ac9)))
(br 134
(br 82
(k 6 11 0x79a564ce476523670d44539ee3864f59246bcab249caca471f2bc8d8e12463e4d26765266a1a8cd433d02324bb488cf325434925e649512866b39)
(br 76
(k 7 11 0x12b284abd8493a56a3d4442933a388ae5497d96c246ea34514f4907596915a4b24579563dd22b89455097129ca1a48578b77bbcc96b3c99c8d0bb093b3ac7bd3c7999e538f38fb8495a3e50c2d23a8cd48a90bb094570885b8414315708e219cc93549c9adc48a8c39aa5aa1b4835255524550b21522245274ac79cb4b2a2b4508fcb5e649e1691cd6a359)
(k 8 13 0x12f51c61a4f5918699d8449d1f9dd445c65e4aeca5acb726747b49654cea219ec30baa7acd14a38a149d9e58d478fd241c54230d27ac98113bc0d644bd23b2ab36196873c542772a9523e9791b4ce47652668dd569228426e2b710e2aad6672c92d22b2b2a84aca9291c894f4ccf72931bb8826d9579b08c910e648545525461aa31f29e8f9fc8da4e4ae66cf2769396999a9dc25845da84608f75483caec5da25425517230c49176b2da479509141774f143331615a57667b0e2a30ca33089f28d12954096912d618c330d843cb8461d4428d9529d2a890e71e671a8ad427ca7bcce7a8ae428d920b673a8cb523e73a9d863cc85a4ec34f84d42c69176e755a44eb35)))
(br 100
(k 7 10 0x4ad7115ea48c3aca722bea3351862659f2f0a124586559362852d0a155d6475d2502524c312e3ad42ab3bc5c3850b4c90b6190b538eb2be2e9f2a60c19a9d49b81a896188daa7359988dcd54e4d45598f51525323ad2d16f6925b3912250d262e95)
(br 76
(k 8 12 0x31d2b1428117d556574513bb89533d15751e564cd2faa8e79ed842ea169792b9d91ba3d4454d478f8f361e761cd5e156e15093d516e20a1b88c395847e168ee10a94797255bcc3ae7650c2ea213e7babc95a1679a842ad4f79cb6c229f615c4a145e933513b408ef146a22fd222bd421032b2a3351de63cbd9e47c95cbd4712b8f9423cd5f352a29aa7e95cedc226b3b186a18595325f3f52485cadce554c727aa4e04a495e63dc45c98e56a862f59)
(br 154
(k 8 16 0x30cab15353ee655d4fbeabf8f19e7121c6395230d437909f4aea6272c3638f34e51e2dc9f9b879a5461a849155da4be8c31564fabee60f2afb2933738b553c79e94874deaf611525391f488a92446231c63aad4229cb0dacb8d3ecb51089618c36388b255564ec61bcd1f592168b9c230c8598791509455bd854f6e242ce716e515ce45d86c115a42cc339f22a11e661b8461ae63de76abdc6b2051a55ce1e6bb50b0cb490b5e5cf3317627ccf96aae2ed3373d3ec253c24576c3237172363f88b53d76e7a4a04147614a8408ef614f84fcee1642d712b2c18b8912e27747d9e28c4fc7c31d4653cedc22048f4ac61c5c40a6e9f0c3a88a34cc99d3ec22de9295739d42069e205862e461cbd9e13f3b13ea18586924461ab2a13062e28c39a9f532962462e548a14a93eab1e68da3ca4cddce8d)
(k 7 13 0x7918e8bd9430a345b9d437aa461a568ba04999332e2c39598f4512bbe92f4eee33d21631e5e31d2ba2899dc67b6127e45d1bbe84ec5c95ced6e23717a3ce49d8af95a4e3bcc715ea9998af18ec353c8bcce724aca9e1495a77719e92b256c315263cce8b590acb0ca2dae564ad8e2e3790deace1c95ae36b53e7f51))))))))))
(br 133
(br 119
(br 143
(k 7 14 0xe129c569464d6aec314e4352961d2c28e6e51d455386f5dcfc116a8a96822ed9251d5f102a8d344ad4a4fd0341312be951a0b244590335a285695d52d995da2ca6a6ac114aa5d44569773f94892d145ddf4e10b752d3462ca53a1034d2825acd573210a993b2529d764c55d5bc3c6494624cc95383794553b244a543458afb254e20ca3a0a9494a82810de1b4a3339254ba4d771b)
(br 80
(k 8 16 0xc94a475a7c4993a970971fd362151654894a2a9b56b3ca31359998da0894a3a7f1e69306f45946cf21a798e18a88b908f72963a41a78c93cc9fc7470c348ac4c475c27991b64c95361850f12652c8490c7440c555ab311223b4508a6907794a3a1de429a8a2c6e4ac9379252371d085256521dd2b90a3a9a92146e4ac93d91b1e71d08a388cec924a86b8526384269454d525228aa3850a6f2524556992a427d0aa116423fa2d024a47b8814962a909bc115023de527d102206428b4f8672d4978819290d9091b51521949bc8d873206428b52aec94a2a0e6458735db245db9ccf2528ea4a4a5ce7099e41a788daecb5448731930d193253ba9c4dd45928778e89f29e519de524ed1d14b0d17644a044cee653d4328eae514a1cd677299093326445ca449a1aa29cc51d7651a044a576a8cde2ac3)
(br 157
(k 8 16 0xb085bd86ae9f941a2c74ab8b7a2c94529534cebaa89afa2ca44dd458c9531929baa74b14aa6d164a4cc29ec2a0d153f8e9334fcaba969fd749ed1457736516ab5194bacb09e65c43e59d173397f496de44cf32745bb06ae2752914db0a528b9994f0d273d5c949734b12a568b94a53ec109f296629cc81a29454761a5cd8ca2a1b5112a5c68a5f5c2624e15354a576529d5d9454a4a29728b21a5cd8c5859294a74a2d45d64cca898b412c37921b4f9fc84758cf458ad4984755acf152bf4d8cf2945f93649b254e0bf4d8911ec909a54ec915a4ea04a096a2254e13a8b2050a204890a2912d4ee14f2134a947089d2b479a94de935d8a725450642a51920e6cf3cd4a8508bab91d9ba2e5f90e53a4d671b2ea53e622c34fb497553499d16321935d5364253c4ea629fd76530f)
(br 171
(br 66
(k 7 12 0x4752925240b848e8a794b0c9499213f294959ef72666054527b618e8a2aecaad0d3d9494112751928e18cc6c574b394c3c5d99530e8a28a92a744ea94ad2ccb964862cf4187434593a8d977a8d54ca94e22d4b45949852365cd5452d168217653c6c33cb99e8c92968653e8a8b30a618c9a1cfe3b21)
(br 73
(k 8 14 0x1373326d25292d7445a049bc345de364ec84a789d90a1e17e36e712a4f936388a533b244569e8792f50e42f323a4a5358a94143464d444093b159989298799929a196c1996b730ce837b89913792a05618784a52e8b54445e529d90adc7b8b7474f7998ad8a925878ad43e42d71722e4738d8b9504a8c856e2dcb96ba9c3f8f21bcea244ce45ce222d5a50490cf48d903250de538534bccc8a96b377088b2d5e6495211519b92f3313b0f5bacc4966e4d5451c2a8cde2a4a445a0642c3)
(k 8 13 0x1334dc99a962dcbb51ca4a2c744cd6e53d3e4a4a746cd4678c14a45acfc53a7576256bb13a94adca2a9d1625d4b2be41cfd364a427652b7102c12d4b951c84399064952b4d929495470f1160e68b1c2835d8730e68b538cf29d464d49a94b3d495371b11b99a4a4dc83106899bc8dbcd4a1ccf34f86f10692bad0f13a33c85922b43f82dcbc9739915485e69b0a679a2c275764f55a8367892a5281267412836113394d448e85dccca340899a8c5453d2540ac30f2a254494a75762df3328b4b30f3f458892828151c856e0e6b713352aec264e641a6c2e515107215ba2c4f6428dbcdae14681103452533714154652a289915a8b28e6eeb08b948a340c858677)))
(br 73
(br 178
(k 7 10 0xb0a1a8b193512529d1922063b4511d649294356e326a2324e143470c768af7262206525a66a2c24eccdce4cde620498a66b37089ad44999768b61c542ddee4de2a54cb493b37929311c29d94c3c4b94625cee45971a891d3254e2449723ae116af3598a313799c7515434244a634c95771b)
(k 8 15 0x5ad0c5b976a3177151462dd3a2045d9e45194e8b2b29d8accc2a88133873204b928b293c9214953b0f0b69b94649439d0d375d93354ccfc5d5f0ae39a5c9ec3d4f1b2561953d5850d274b9b19475044bcaede385638a9292745466f151254768e5be46384c99bd15d6176a193d4a5923256f45253517b89d2cc59b2492a9a53e52b70775bb0c5389ba1ab36490d29f295bbdccf8aaca70e2e6c6326a2385294ec849b9ce61c56662e25366f1d2665c66f19081a28a6da5599bc94339174ec842768b298789929ead2944392e4dde619c9764acca1890d3d92a729e53cde53cee4b86d33aee3773))
(br 66
(k 7 12 0x50c4eccc64a822ee534b14e4ecfc4e96a5ca8c5f899a82a55d8bb2b4b54d8a54a5471b09f29576518bb53c3c0c6e243c45a66a09874540849103455452a1bd0f1d687b2470aa2a5ae88d9c3414a61a52cf70bb64c3c948b5a0aa31b92840e0499881b892b3128b691818d91ba2d863b65)
(k 8 14 0x13524ab1aec2057653d3751516305632529d51ccc5dab212b33516525ad759ad2c26ab7999454cc8eaaa5da8e9e5a8b74a54f3f03ed8e862743ed8e8e274a0a6b63518b9135409714ed84a7ca6661334a56e5154e5fa2c9b073b986d3168699aec94a6a99a8e961cc4e94abb13aa289d53a2c57de69194141a6c53d024a51a2ed4aa39fc84628fa4494341892b0427e52794fc9ea4a566529d5d84093ab729ca99e6bb4d89d4749fca44e93ebb132a751c3c4184a93ac907d4e9ec811064a95f53a95762740ef335295a4eaec99a5c9987b39a9d162d4b914a5ca9ca9a7abb4d8a51329b13656b3c7086f2d54abb26a8ea9d471b)))))))
(br 123
(br 134
(br 100
(k 7 11 0x20ca717e53a2c27ca726ebb2ccef572664d55db0945ac8ab5744ed16833b28a25f451665fccee630345267292ab611235928a8dd06ca1dd2f1067f22e9fab8a2afc5faec5fade7693156998959dc83286a75d8bb18430ca566a1)
(k 8 12 0x3089dc0d045bb044f99e55a84309524496928a855088b0ca42aac92a7d223043cd66910aa4aa84d31d0e216e714a89f4889f2a244d04a8986525a4b92463a752aa2dec24deb239ca10e7a7d8450d666a2ccbf13a9f39c5da8a5cb3cafa8a4bd061d5554d666ab0ea4aade825c4c13625b9838d2c2ac9414cccf39cb7b2e04aa933b2d7652810f2449812245baa6821bc73952b507737d44e22143ba822fe2e4524a216c22ee826f0b68b4088ebcc2fed2a9aad2212abb2d4378feab50a944ccfe0fe77979519f830ca44f94a91085245575131a39ed2116aba8d057e1422d196e70ee94875a0aad6a4951d159a8ca4559252d6d251c93a8d0572205291ce4988338d448e893b495239d3ba8d056e99))
(br 154
(k 8 13 0x45cb0d3ca7a6e45d4f49917265436511a4cb2c2ae2e4dd4ea7cec5aa2eb5937a7d5ca7ab24fd4f153abd04a7a66506af61566ea4ec9f9969d93dabaac95d4c4c94f37b484fcac89d3c27ce72cec337a2c749ba362549f5587307559915548754aaad964fd451cf3713d489825d682ab46eaf191661435714a4fd44244e7a8969546af6f46d560eea92a2b32a29f9bc94a79d65a881306ae46c4aa63711ce26e81abd848b92a4fb044aeae6093355ee22cd33b0a86ba4c4c1182a1a28558c9266ca50a54aba769f14264acea329)
(br 159
(k 7 11 0x1452568b28e5baac9990a5054d4f470d14ef57152a0b2c5096a45ce14c91764c547393326f574eca2a6ea9b2ca1b49454dd6526e53ee35712260b2c65a6ea1ac93b136cb2ff331e62a4b365d3e622de9bdd5552ae59d16831d196a189ed9c5fcdd434f95d28aab8d350a768b1765596a95958cf474a28814f6caa116a5295d4f5422d52b22b4f3bd5c79b2d6729)
(br 149
(br 148
(k 8 12 0x1332668aaba812ae499962ad5d5090f8ba82515ad28b7119e5fd7666384ab5aacc2a24ce64da14325106b5b8959514598ca4294c9ec5c929f45fa65021425345c649f450ad4a2a66ba9f2a22e75128a546af99369452e6a0d44a8a86e2276a1d5cb58cfcc9a5b8d14aaa8b33408d093357137a7ccc99a7751aea2ca7a1eab94f8a9995acb5dc68a5344cd14b9ccc2cdc24ed4260d5eba22c499ce42942571cc67aaea295)
(k 8 15 0x5aa7c98d3c5b95645ca1a634f45b245ad9239cb527b6b53eb2990cf9b937515c228a81116912854a2e45c9372853f811564fa44a94c8b8cdc3031531502489422e481a6a64ab92250a96d2142a28a155b8424d729928a5766ea5a892714a1851659d1683251564993b4594f4c941197372e64e4f45b8935fdac45d3c33d8b41a28cb116bf142cf1ce2c2a965d3e665fd6f29b372e2b954ca2d844f99eb5a66a7d66af1d13e4cd562ec9b90f4fa5f734981fd52ab659592ac62d743866f4d14d45d16af19))
(k 8 11 0xa2d04c0996abccc8da9c6496b152ae4fc64458bf1c3654993750d4227d43ab9972911b17f53185abd64c5973699e8ab141c0867d3eeb1b988e732c5f9973b17e65d1cb8952ac8b932ed33d2a7438a8b316e8da74b8a8244cbf29d32b909f4f6ae47636ab929534c44f6aeab8c955294aab9ca1a9b6527a5968357182cb2865fc544f4aba87994093db8e045396e2147996e9316a89a4aa159925283655f90f65d765317)))))
(br 117
(br 139
(k 8 12 0xa107fa58b96494a931429b27622e3e23f21498649bd1f4eaac53d668989a9fc2ce6e4a67b0f2524752f999314f61f6529f57499534648acdc274ee49ace76b70de2ad574285bc4c4a61e4beae1bd2f43ecab349864accc3509214a63e9714b498b79d9652849fd5e262acb2a149e8d6a10c1949214ea4c359263853b3b59892a8459a143390d5ba4d36242ab1733f8fa7ca7a6e4ed661dd3f132935b8751fc90a7e7729e9f8fe8b1429526a59a7d5627ca5a7f0d2aabfca49fcdca7c6d86a7)
(br 159
(k 8 13 0x52c748ec3459a8e59d478696721d17111861dd4a2827755851b0d0d22e422ad531f119598ab548a52654f86cec2754749e2251d679d85d90d4c96a771a630d772706b5f97622cb555a1c30d46b5d1c558836186f5dd5e3e2fc3aa64b587a7c86a3287a5e53d2f0814f94345afc87a4e9b18645a66b3888bfc3427662b39dadc5f93e4753b9393b27c4890d4f9192b52b1f222bfc9d8643c772ab3b5b8774ecb718605757107434f89f4589f1dcad4ac7d56a7)
(br 154
(k 7 10 0x2974f2973724a52d4f9b93197d94a888ba784adbc89a7c94a1b4f9385facc8da549f97c445b9274f87744486c9e9e2cc9f97d5c2adae47493d1c5661a47553375f8b9c552127b5152ca8cde9e53d5721b274fcec5284ac855653c8b1870d156a95f94514aab5391d4c479c9c619921d4a755c853f1f)
(k 8 13 0x12314f0f14d43caecbe8608ba7b5e7a2e64b1113e4995652a1e27d4ea112553d562ac97acc93a2c70aa57e4952729ed74f92524ebf29e97acd6e2530f49d4f3b08112641a2d563244eaac61a94a91461dd568b5f8ab2a49522d2e384ab147a29bc3268a7d14ac30c9a2a2d3e116ab53c7c92abea39294ce9e53e6e2dd574ee4e3cc92a52b787943494112c92ddaf4f0936bd1ca0a772790d4c9da96af957093559515bc45452974113e5cd6e46d3355cee9e2a7332233ba38bf0bba0941a3c84539412fd435587751d874b2468e92351ca7a095750d3bacd163e2aca707f505269dadc3b94152e3e505599dafe6e1333b23e4ca7c5fa9c8f9462ff3b53b0ca8aae2fd599dade4f0d))))
(br 135
(k 7 10 0x1452a6a2c944fad46584093e931294eb2d7e26ca7aae77077a79334da4d6f170b78b91d2529b129a79f49e94f8e94594a6465c5c94ad53e2e31d485533f13a3f9294b93154c94c5e9e25c9d4843cd4e4a4456ab3)
(br 141
(k 7 15 0x86a431f10d8faac49851d04a093b928ce47e8e43c844dae7174084ca8c51a74a8a9447d032145cee50467102a3598e74dca0c7d52bf14a25494a748692a75559662fd4f4bd36d7157599ae2ac90952d78f82ce2e931031f5fa5c2fcb9a0ac227499296a20ef354a845a82afc7c4dd6e4226d37548abd04a7a8ca790d9ba2d66cf)
(br 147
(k 8 13 0x12b57473a7f1509f95c7461c84bcaaa2562253e2a27e3a1668b35e4b53242528b7648e7179a0c84738c113f418fc7465c9503452e673996978b3a0a8a16e8b0c19aa545a97d9f8d4df5739aa7e3e47ccb2f6a2a7e9f45c67ace6245c8f9ae9f27eb39eca45ba4a4451d16f2b4a8b74a48ea4a8123e5be3b3f151888b792cad3e33c92a76b75989f2dc5bc9553370bdcad1622cb75991f1323ea5c9085b3a92b1ed9e5d890c7d6e8b07d5ba8d3e33cc5549578bae453e22548c2d74c291f2de8aaaa7b414cc4f95325908b74cd15141a687daec444fc96564a51127725598b32dc50c962e9d)
(br 153
(k 7 9 0x1370ab6b8d753d6f0d1375b99e9526a2fe3aa917e9ba1a2fe531719e8b8b7435174594f2dccf19e86b5d2a22e9fc74275ce994d5531513fb391d959172fe861cf3f45c50e7eb76595751cab9fc73a5e9717faba2daf21)
(k 8 16 0x1a6d71256494f52e524bd330d13b39c69b3e9e296d7aba8e2d65f352aea7d4c949424f6ae35cb3a5c5cc393132e9e979112d4739974f5f94330e5faaaa5d3d9e4c4a18bcfc505ae50d3d8b88b16ab70eac38f9179799e1d49359c5593e77125bdac6b712a9705ad145acd45bd063f5724a4a45bcf6af1714d8f9424a67635eaf2f22e4ad1da651c2fe7630c8b27b5fb18a2adccfabc7d465055717f3b177bdaae2ae9f1165ae84824ec9292b5328357368a2ded635bd57afc7ca094155dce5bd1c3b8b3d057e67cbd762fca0d7c4a4a2d05af57177470a14f97f1712eaba772fa591f2762fa9f8f9295b86d4ed7ec30cb8e8b6ca4da55ebf1713a2af1f51c8fadc8fab6c9a2a6a55eab4107536906afad67f21))))))))
(br 123
(br 134
(br 100
(k 7 10 0x29d1d14254d164d6832b2ca24d165851d538ef50e9e4bcb7a0cec67929a0935295431359489f8e8958badd2713044abca59a8bb26a45abe862644a92e811124ad056ef328645475959358d895a094e282f31231714329459651425bca42868317126284f72f99acc978b2a56824ac3accd022dcfe58541474a0cbc5fc5d299a92946e32ab)
(br 103
(k 7 10 0x595592cb3523a3a91d4cd8422d66559292b285166698e89b4c8b32ec5d9672952a849d94a39e6a2569b26eab116a594d444aaca224a18e8b74d4ea4cc5c9512dd572b15f1b2a2ae96f134c84293241166712854b4112f528999333cdc44c91699d844e95f929334292a22d4b81948b328450dc66a0b63fcb4368ff3f15f8dd5c2cec73316e738bb97d168281)
(br 91
(k 7 11 0x1d4c093252a6a811024d5553a95953e563acb34fd041d50254d3223e815284ac89a8d4e6a25425545b4895a997281071206d22755211475a8a6682f312a609813050218381297690e339a080f895a997281132609c44a9524c89544d05e71d31e63c9d13254946824755112a3a94a22e3b4138953132a9dc44ca4f6112bb4aa65cd0502e7)
(k 8 13 0x555450b9698b33a8bb40ca4305021a4eb351429295e244811d5362cd531d12a28454a44489a63a0e3353a9451d430955698973ac609febf4112b291824acd502ab0d34d4698e8913a84aa8b414a53540a7c1691e6b972504b50813f93f23d36cb5584ad567f16a4fa6c50e6aa95f84e8cb30d04a128e225ae7157a649a92a2bf592cb35489592c3352bb29409354a489508911c44595353a8a944995618454d0448d844a556698e8559851d0e24a923353a8a8b2c54ea32b24e57455946a22aca750ca448861b0c7441837d74afa334530892a6d43b4844cff650e3250852ed16a220d53414c84189fa1a4e9aaec8d93ebf12f4d9529aaad0216a91137a3a761c66b510eea11764a953411065589b5fa054ae7))))
(br 139
(br 140
(k 7 12 0x5c424d6698935608cba0d752d166658cb89a463054194a3c75a7aa692b44d2d496de94a74a78a0add962bc27d6e9389847a4cb7256cf11ac959b1c5796e254c77593308fb9a4c8ea26a68a59ed5d2d5993d2dc4ab3da61d49cd04e765d4c6588d2649eaa66224caf1d682609394ac94ccdce31d571329acc49995f4112691679755749ea953525248a5592ab)
(br 148
(br 96
(k 6 12 0x7750c46cd44d89a9dc4797e935994e2555ee123e29dd62be568993550c4d8dabf79a7c27d7e65b9c4d95d9a8814cdceab1e614bc6d55154d56655b245993e1923aa044ea7c4d91e95498f357a3eb7)
(br 80
(k 7 15 0x33c9fdc42ce92acacb1d29240cf469a6a0933393eb331c4fabcad7091332dce43c3cab59e256b364d743cc46b2692595492e335959499289f32687151662cde6559356494944d9f2d24a294c9ae885494da256b34a857d5cc74ce6b39)
(br 160
(k 6 10 0x72455e9b8116e57cb45792ba4a3f5d09530ad457a944acf31e6811e771c0a7325302968becacf3ae95d9cd9473881d8834a567221557236952d4a54e6bb55)
(k 8 12 0xb334c59ab29e9b4928619689ead703491155a9494e55a52cd42d4a59e8f32964a34cb5a48bf34c5a93ab3958b5296275d12b15f15b28afa483b95e79287152ca57ce6aa18e57ce66a16f1316e57caca7b0349aea5449492dc44caaa953c84129295d8852d5467a673219f5739c4a831185322cc9b3ca4c3cd66af132cb8a849a54a79e427cb73c9728d1662159ea514a2356e4ad9e9914a99b26ba1e68d16e5a9d457a94b9172579437396527d6e34d9e9932703311495b875126955994a2152d1664aeba615688ed94cc92a49f63552cb250611e527150ca5293f92a6a4cd57aad76622749f2e45baac5ba8634d43acc54c387f5b9562773243ebb6522ab294f26d155992b55a543cd7e32d6655a970250c59c545bd7452e6473a4a254ad8a869d3d1329ecbae9e4528b755c75cfe4a2dcab8a93db2e06e281))))
(br 146
(k 7 12 0x29c9699657bcce719638446d05e691adccf14a798b74c8b7a0a749aa721c475a056e44dce1432b678b3167411e6e712b40adcabb3edeab10260ae29885ba06820ba40da5398e8509235947475d0532b91268988124d661731373956264b891a8113f3113e9fd056e1272b15e14d562356649c4d9ec70bf2bd362849ca4d6632dce529562a4ab0914d52652acde62bca3a3a52a6aa0acc9aaad9f1b)
(br 138
(k 8 14 0x13b50cbecf42cd3a3ad8e2849d53d3d50ea654d438dce45f53a4bd8e1d691accb8b4ea7590b34e98e4b49315ef329eeb25ad3a99718dcc463aa6236b30b38dbcd262e4e14f8af7396b1425fa043fa4c54abe1fec649b9d560ad988eb24d03531e6b931c3889b2fd02ab5b8932931b67c749e91b34e622e45599e38553498cb2ad6ea3cc4c08f398943498e89b12f5c8714eb4c4c56eeb1e64c56ecb073408cb122a9bce6250aaeb2992926785bbacabc6d1e4acb3638bf13465dac48a628f4fc60a6253ec64c49149b9c4ae62b715995a9ecf55cd44a9537592f12650953a4bad43126a18e62849363850d0d732b14214359a9c8c9ea86236631b599311fca498298cd556c9)
(br 85
(k 7 13 0xa92fa8f18a9b11f3b83fa6e9ed32bca791e2054bbe95957ea6cb11e0dd3e57d3926b7d3facc40936548911febe4c57d46e6abf0fe89a665ed360fec52677b5487f4cd13af89ed5d3f282acdd52d4e66ae712a44d595246592771408cb24c4acb4399c449aa4b927e99a5a9998847a05822737d16695dbc9e98b53a0adc2891b4cd325c535388d3167354897b34d35a093d50b3c4c66ac9)
(k 8 12 0x17349acc5b94b1273d59bcc67967130cb9e89b9d965a78ef9c8af4c4aacf465d3e825cd7918b8118a9ace4595678da4c6c2dd962bccb4994f126a92bcad898a124c9eb244ae96cf126a0add66c70d3b5949262d3408c7a388dacd262cc2fd0247a7c62a6447912a579854cb44bb2c25cea4aa4c59a624f5961b6268f0ad3a88d1d6aa44d4a7326259b1d6e31a5267ab364849e3689acc45b4d9f5316626c409236532879d95553a867d2449ce50ab9))))))
(br 137
(br 100
(k 7 11 0x12b1699a8919cc7477aa65166a95ca49ac6463a3a545619a91d23b35bca64515de59a5655ce78c8612528125447ef3358ed044999e3bd8e33e569f9659a84aa4cb3b1c77a8b2b18e5988f55cd652475358cccc59956165ccae32909949c75de2accca3aef15eb3a987d22c949542bd168995a7e116234aa22d1237ca473c642cef2b2c766b4f)
(br 115
(k 8 14 0x24a91a6494a7c8d13e57a9eb728294a04cb13e41a4c51e4a20e8220e52ab0b728eab28e40a6c5ba2e52136a8ca69a2dc4fc66835d09f94d4c129bf9fcaf53d56264b72053643ccf09f4f2bd26454579331d282a795d3e87f5aca52a19f1d548b72ac25c9f4f23a4994aaf45839adc9495192a4c8e94a2de529b282a38e140aad3f2b16a5794f2d45092325558ab07f55b1d162bca7a662dca5a0c744d8af2455719156a796a99ca52a2c2586831d11b195488b2bc63a4a9b0a192aad3f35)
(br 103
(k 8 12 0x127254b42ee9e4c64b3b11b92d044c93592bcc594a592967466832327657942584c728f2b4fc57ec3359989a8af4a95261152639be822bcb0ccc8d89154893639bc8dc969e26c4b55649b1c6395e9526a9f15e2dd26a94cc7424ee648e5a5154fb293316f459d8a0aec4194353d7664cb75589b50e77670a1bb883468534f8b7b293b27765514a3d56835d6394524c5d8ad55b1cb3a9933494a8a64998fa4c8bbccc40c950b6524aae92a31ee649495b2a84a0af6266a224d6eaf282a2cee560fa4ccb41fd322664aa794b57e676513e57cee6b29)
(k 8 11 0x12326c2d5255d8b5639669f2a651d3e0df1d49552505470a136b1ca993f3528e4fcad7623c478fe6122d66932469d87fae8772cea618e7f282b5a7e562846f18e4fcb4a7cec5dc7e6a4ed2328e52d5c92a3e7eab13e2bc4cc745d9572912d45a4ab3132928b32be3aa90b394a4a9f9a8a0acc5c9669f166116b33fd3c94a3a22d4aaf95855a9f1d2d3259fbcc4091248d324e8ad204d21a6762ee3e23c8e88b94bbc3be535d27622d3e4cd3b87965a7cac55a5a9da3f352d62d652576328ed4d26125a0cfc4ca9e5e54f8ea4a27d1f94cd45fd3e4752957a7e1274ba7cade6b7))))
(br 138
(br 100
(k 6 11 0x18f232474923ea8cd491cfc5b85f5d956252cf4fd672b18e12794acc2854994a3a9dcac559d73545d3c49e6a2e6b318eab918c78da9c4a9d629d3f4ad5699)
(br 103
(k 7 10 0xb324e5c4914091b3512b5084ecad0329135698d326a9795194caed6991ce5165e4ae7608195d65321f42cd028d04540a74559021a72bb98af3b8e122d36a11a69994c949d93b54eb254c4a8f354d172b08d95a4ab32e2a4a7654e56c79484dc6c8d9de4ba2c55a663a204ab3ccd34ee6b4f)
(br 115
(k 7 11 0x24d2327691a9e53e3a4ecb0c74b592f55d65322ac9f1174f13e4aad6532b16b9594f14f95a66b24ae53531329594e29ec79493b1314ccaeb3491e64ed1d246a9d66d648e4a2a69f3f136a985da554e26c691d56a2a4811e69316b630b595d4e9f35)
(k 8 15 0x5bcac24d174f16e4f9524c4928b732d162ad532baca644fc40a7c40a56561268b1032559ca49592b55949585794c92927d6a4ac94a4cbea5eaba7cd45ba362864650c49c8c2848d91a525cd2350e776763850c8c94d1c2ed4257cbc556b33b2a2948ab4ed1631d336b28e2865e496761b49594ad48e96655e5e2ce8e34e774f9592b18e77a9c598b3508b32ae5e23de635a6d12695948939dad44ad162ce5e2be529dd3ea64acb323f4316e55869c7ef29913e47ed647d43ca91fbc92d55c8f95f6b237791d8ef27a8f23f6b2af9515e8f8ec23f0fc1109433ccde256ab4a6b2b506b9189f9da9c499e62ac8b959a64de774f9a8d34ac95a853b25e9da53251e654677792569dd3e7ee1))))
(k 7 11 0xb7324778f39fccc5b93f9994f4f0eb4f8f333ca52929554a644d9a628a5b89346acca29673f798c74bdce2ecf31224fe9ab367c94679ce31c70cae5f19093648eb5b8bb0fa648695acad2a3844ca4a34e3eb3a6f3f24a4c8d35acad3e142e12dc738bf8da6c4c96acb638a72544996af32be1ed2b99b3d6729)))))
(br 134
(br 119
(br 148
(br 82
(k 6 7 0x1e675ccc4495d3c8e1408bb50c3c47f1a408c69e54227cc3a8c9c206926c6a23ccc9ae864d2464d84459435dca869206ab21)
(br 154
(k 5 10 0x1334a933610b74ab045da84709721853230d821e4c150c5428d439913350ce4455423cd3351)
(br 170
(k 7 12 0x609334eacc60a3c4ea0c24d665d94657a54999d669873992bb2663aa74a89a69333ee677226a08af55e669c8e730e964ccb5a4b2330cebcb875324a8a4c96b3c3aa76e69b10a545324eafcbe8ba1d45da849395e95709a125ae160933b88812e439cafcaa3a9523aa190a825f47522699a8d3c6795d3c992409821751d0ee950c315215424cc4ad9470aa2754e8951d53361)
(k 8 12 0x4b4a4a044fab22ccb7348cf2c2ac915023cc999e44996e73a04ea9d1028bae427d9e29d8627cc3545c2116bb2ccc0b0d02a10af30aa230d42990eaa88b32bcd250d61565024c8c124243dc24cd74aeaae5b55d6065a5755b99d049395e30c49d0e436130359caa544488adcc3261e771a69fa6675d3c75a6d424e95d4cc942744e9d434902285929531e85968a1bcd131772f8a93b4fc951936113a4ca0440966a11e63cd92c1878c912470ec440c54b089234f638d1435d1c2799864b59381081709864b592c15466765))))
(br 142
(k 8 15 0x6355729f6526ea48a19cd6c458958d94153eb721246286b7270958daca13727237412369d9874f186a72428da2eb6bb10a3b861225422144a94b3b0c344a84af5d8f318ecf1665cb248b9e64859e25d9261d8c87a7275dd479923909d68b13661b4c7991b708a590abd262cab324250b3c90b8448676c32dd4f332422ea9399890b0c6196eeb53887ccc9cd0cbaa8b3b5dd1c5da6627ea0b0dd629c44a864f1f)
(br 82
(k 7 11 0x1274bc2eca30bba2d94649775b8d93593b3c49e763866a4ede62829ac6d2767d4444c9dc9d7648d4f472429392a5454123c953291b2375128e97c85123cd273ac5dc6cee385518cc7c53923a98bb979534bd9246d511e691a2f49b2853c5c67cbc4199323a09171e7451e691d466b33)
(br 76
(k 7 13 0x4bca3a5f2d25e48d3396d85191e60eb2d91a7751091a9caf428a7554eb4925ac91265794e488a750ae225ba159479c569230e3248ca71e658e473325acfb08c344c96a36f322a8fc8ea3352968791f33e5a25b1714f27619274fc938c35465aa3918a3c8c70c5dd759057a2454b3ca3a9e5a3cc79c7e36126f348ca3b0c9694e2d6ba54aa31b3ae6741)
(br 154
(k 8 11 0x2765514ebc8a730933a886914e9327c4a912662bec2ac969b296910eb1854439551244d2d49c49c6c49ccea2a113e7991f75a3693a5448a5a1c2538a18da4e55255123051bb2b24308e2144c9448e1282519c4599852a282a316b515c8f313e51b0c48d273313e4cc93799cebb1924ed17619cea70c3a8c7d22751763043f8f2a12289b28c6193344a84aa5c48f8b3b08a347eb2913a8a11775924e24ca199d8433e668dd052a81)
(k 8 15 0x11f1862756f332aa9ba862d7551234999c5c29e5a50d265099e556b62849333ea22854912353998c38fc8c899214951f0c3b289da9ccde630c51a6c8fd2d5b91859cb5191d7595262f4724e13f27ad91b5559e2ed2108993a9e8e494a4aa365999655663f3b07f2858610aa71229f2365388199a7461ac2494f64fa857624499a75492cb3b115a7a85664551b176a4d1c4090a204ee50ccd372f23627e46586ca25a93ced2f0a791a2ecfad8af2ca79a5ebb24c91b0e3e4951348cb2965d0cb41768a4aaab212765d94991c9e8e54d4912a4b6aba12a6aadc492a5e2ec79d16c225f1ba4d9666c913e4cd1f10aa744896a158d22449637515091f5491f4a892a241d6caa28714acb42ed25448b329d2b1b6493f19226d725fc6c4acb42932d97850d6e36bb2aa4b5261469522e4ad554567ccc4a8c12551227ca93bc7d0341))))))
(br 153
(br 103
(k 6 10 0x136a12369915e4d8754c91d25b4f4dd4226d4a7724a554a59494555682224a12966a8112e23699578bb26d6e9516e4b48ec7eae2dd2b50e7e2dd51a78d39ba2c9a94255682a9)
(k 8 15 0x4a451b843acee3acab5f9774765630e9e1af292d36523ec31332f8a9fc5b97e2bd5115ee13248aa4b292b8af3d8a116e451eca91525b95e8b1115b95e95b28eb55c4d97f170eea2c7c6b97f37a091743c4cadc90abe3a2fc771ae97152af97a4c2b8da244a53b8a5136a1a5e1e324a55788150c40c7c51cdd6ebb13747d465484cafd2e28d1e265ae2525dcb46bcec70a82908e1a8c7ca08ee935b8a1324991464c94a772a48f92e8ba2c70a555e8905ba565247dc212ab750d9288932282b713770ca48bc445bb2499b285bb24e12641a56e950694456e8b0fe385415ba048a2fcab222b29652284cd9555a08771c4d2b73a8b71024508b949a47b4bd4a9d))
(br 103
(k 7 14 0x29355137452aaa29bc44e2264c94556524fd2ac313f95a468b24a2849792a819488130e6a2a4714cc548e9414bca0d1c39d3c40a236d0eed328e4bd7d3626471506a224a8154941132a8a8d57133459ac6c2dcd21144d9d50226c9d448a0b245187f61a052a16735548771a442a6a8110a9bc45422bc7f146b72a5332d0c228592948a1528fa285330f)
(br 148
(k 8 13 0xbf1329d2a250a2413e9d4dd6e5f941545af4b14339095d4d57a089326eba47d4a1a43aa256a48d474dc579a72faac84a3a4655e561034f6b8d753e7e2549d302810953fb0459a862e53c4092e9b07f57d0cd397c544c8a14bc4c96b1f3f84a95f1f1032f5d8649024195e952845b94657a65262dc97917151c21fceb28f165055e41d943862f5515e994e8b735c5b946571764116a831c2af15e9944cb427e9e5f8cb5789d12b2114a92a04c15b917495a62fd5b15e7d2d470c944a8931fcee2051d5197b62496d1ea6205734f265370f)
(br 93
(k 8 13 0x39d3f2469f8af97b2453e5f3528aa4969a78c1a089f11d4453e771154fa5da65cc4fafc8e9868913e73d3e864552d25abf22a75a7caf9a8a0cb496a72a0a42895bc7c4f9254b844a7e3e46c3fa1e43d2a4fa6dce1b4b35792544d2325a90c7d375bd6c43d424957e224a15792513ba7b9c50502bf2bd3646c92afcaf9a82565ae725a59afcafa1892c3c368c33bc7ca9cdd6f4717e2a69f2763e2431f888e747c44cd4ea23f2146d4b51)
(k 8 14 0x53d3264de47089932682286b36527e559467514a58d33510a55fbac70922529932123a4cc3c5c8d3132a3132af968a8c44c990899878d38da4c092b74a8811924c9c345282a2a548a25ab716e9916ec9b28b2a1eb72e4ea4854a9d24a3865a8793f55c5abac5fc6e821c24c9432d43eb2324a39c8af29438a66a2514cad04c990a242a6b21fc489d58650c97a8e9fd662e47d174593f12f8bda45b95e30d2faaa4b595469e5c44d957170a3448a33fb0cb48af4feb25c6934f23e918b750e2e8b648c33248113e5b89b28c2aa85923249540a247399227d02930ab38522b085fa445bae6a2759a9354bca7cb44a895175520c419cc9354bed21752359112a10624892f4d6d2a4dc497a6a43eb36112b738c315f3517e9f95f598fd453315))))))
(br 135
(br 121
(br 89
(k 8 14 0x2ed1507f24e2a49d764a4814458b4916e52cfc9385bb16524a5278ad4c4b9294f89f3f92d26294a9419cafad8d6297293fa7d8a4dd3926f1111f1502ff0281444aecc58a778952c64da356f29498629262b73d4fc44a5165529316293157ca53b1710246eb6b293d4c69a24d53888938a8912849ba7c8da4c93a95762e49b27f3746d9e22ea52a7114e88d18b1114a3021fd1b49498c58889d65a0449a86532526e24e524a54ab5)
(br 84
(k 6 11 0xa9bbc4e94950eb29922a314cba7945126659495fb14cf47d3224d1f26f171c298cfe671d22f2123ea991f8e8a4d351a26e8daa71f33ca4ccd4a23f1d5653325)
(br 139
(k 8 12 0x524ef09b5bd4c4da3c4dae44d97e479fc2bd37658951dc5fa5a814db1452caacf496cdc57c965226d8a890c9475723bc8d0f29b1de4db4c60b2c26e3a2e53e137494751ab713e4aabe520f28108194a3c5ac6cb90ee5293f37628ef46c5a96f3799a4c4a4595788d5b8cb1973128f250b7658fe32d274f26665cdcee136bf111a9892c451ab7409372bd2a26311196c508f88cf49295e15ecb988d39bca53e9d)
(br 79
(k 7 11 0x14b2924ed3176b72d42ed5d949f48e8812de5299098ca5764a4f6276964a5372512a24f1117e9ed364a11f1112650ca56b212521147fbc929a693a32e6e12b2909d4de224c54594d3cfa4bcb5a9f1d1724ea6f1128a317323cca53256c62a8ab91235d87d5b95b4dca48f9ce4456f5317e6594f294b75dcde4a26f1114b290b98a9d426e22c51fd6b3f)
(k 8 13 0xb0a8b4f15e2e54729353aca64499426984ea6d6e2bd6516e5f8af49d242edce1cc931129b5bd3c96cde665946497e578952756f4f1c2255435d3e89514b8a895316bb311464b56e8129ea14cca4a1937498971bd4a4ec9b1856e14252aecb7126528932ed6f33a788f22aad172bf06bad8939d8674dadc44926af4cc7408aa114248a049b8a194a4c08a9d49a957613a934b449d257e4a4a5177710454ea844e936a2cc55e27444a8a9b1134b5bc94a2b0a1774d08a5297e515375b972819285ba556b21)))))
(k 8 14 0x9f46c24e4644d36c7099d4d36af0fa8ea8e44d2b4753e4cc94a429314e3ea7e76bb0992d58e4cc9951d295792924a9ec6d364a4b08af94c6c99a4a3054f235191d0a346e3a46c5793a205473394a4c3ea769f23a9da9576e711399829e42e19d92b15ea492db2ccc4b6a625526eb0935da8c49a4a99c4c9294f57676534b09d496a06664cc576b6a31024ca6e26e7948494b8d6e5252a8c3ae5239d252529351b86461ec9b48c20666bb1d69d893998eb91b863a27631d4c8a9cc94c8c8aa3a2749994a4c4e88d499299193b99ace2eb70b72565224b294cc57a2491a9d3625415f294dc6cb28b749667134985c6333b2ba16e37d3ca7093a9cce8a2a68dd3c4aa765256f3312aa7b294a13ab71029f1429392ca48d94e2244da56671d5d89f0a1496522528145d2399a4c929334ee52254a591a9d66c9))
(br 136
(br 74
(k 8 14 0x24d332d28f9332a68f4dc47aa7699a9535d63a19f790a5c4cb35d94b67ca45f6ea9daec9c4d91f628cf8e9792ec8fa4c9daec6c187533b8ab3169e569532ae564fe86275172369fa2eab24e99d845d848d962f53989534fc9faa71dac9172cc4fefa4fecb2b161be933b2d0e5215b332a71f153a7c9c54e3e91a7c2d48a2acaf2d90e64cac45acc4f96f204fe2bd8a52d1b49c5e931524e49d664549d13acf2a68d8b59bb165633cbb1af430ab73cac39d8a67cde6a4c44fa669d2669326e55b162f2d17633c40b42bb308a526e8faec9ab3cae96a968779aa4e522f2cf2824daec99a36933a94323a3ad262a4ad1f2534d2272d4553b21)
(br 79
(k 8 15 0xbf13d8fa2e9d09d29f3d8bd2ca794f2adae25dce5bca316e8f1221fcb99a87f95aac9d27eabd4e3e23c2e4f22ad3f459a62fd2e751564d9fc408af5c91e932629e8992c8ad2cd029d8b94b2cc92957a7cfc758ab9ec5e47150d38b848c7c9ecdd235d86bc545a877558ad9bc7cfe22f2915e2ed731f1a737498c36782be2f1508d8f91540c953b210d73592bb7a3e23d514a49da571f628a1a9e53e3e62ca5373f834c7c8118b37122a796e8f29eaeca576264911728129eb0a3c90a6b2926a62cdd9e53529263152a2b7c953b2722a5bd1e4ad2724f614e91531556204c515b8ba76a64d51750d3d9491725295a049399f354866f2d)
(br 89
(k 7 9 0x14f06fa391b4b69ecf236929ae53d2d2831b67cfc678c58d8cf2de5b3723625c509567f12e2bd1b46a4e2a454916286f22d3f2fc70a5c90abd3b17143b093a276a6314cf46d53a38a534ecfa8846d3c2959ec32d65327)
(k 8 13 0xb725617f1555a6e7f24a528eb16e55c56e21a47f49c65a34b2456429d1565b8592955ec50fe1fd37998b92fd2e34e36930a126d9e1852624caa23f413a91f2e33f27467b0e2a4ccc34289d1766f13767b0d4a4fd6307d2fd6e9d9285fa2a7f1155594ac515a4b4e7998e78d8b94ba4c08b5350462a356e2348a9fc971371b5fa762e81133558b92b5ae4b9152749ba7f4f24f1f22a49d3a7f5b8931fd5e1264dae499a4e2765ab729e26e36af678a30a18faec5cb5c3f8815d8b94988fc953ab723e49abc23c622e8e691b3e4226c73aac2de2a7f0eb4cdae4b91f5b95e9311e23d6e46d5ec50995c899d9490a6753504909368d5ba762e8b))))
(br 142
(k 7 12 0x4ad531769fb0c9f9de61d3c9aa7e9927e5bbac5596f4dd4554e3e51537628b72b7415d9416784aded1715540d4e532d2ae11626d5e89137459558ba4e52678ef5dc846b857a4e52628955054f6789755d771b)
(br 146
(k 7 10 0x28aaf28a7f15e9316e57a745c5931516e529279a927a68af46e82c516559859c6ccad14add4e8223c59c6e6a5bd2d49e9acf2a65bc4e923452cc4863e8b648c94d50228a8928b2746d4abb1aea58ef8a8a12ce3729)
(br 148
(k 8 16 0x5dd5440d145d94b5d2baa08c9a2c6c57916254af28f71a79331528a518bb12aa3408932debb2d24e6a52d0d220495449362dd5b452ae49d47b9d5682204e1173a0d5426d034528aa5ae94328f151de5799f5509b4a95b4508957a95862bc9527d6b2124e4b682619154b5162ab4130cb5908a2d04b50af37d3ea6b324eb3a6e2ec93077bcac24d9f6ba16e22d5e89236cf2e6bb15e7f19f7b147778894a92d4fa8ca3a4f45618af14675a7d32254b70a69f5a8e71ce9bcb4518c14f9612852a59c9ceba7cd425e7227ceb16e9716a9a8fe1668d499434eabe422dc116afaa83fabe9a8907faa8b7aea764e2dc3f96f4b16f2715a5aa5c32642af96c5c2af4f579573bc3beaeaf9086babca7b3e3653dd72b)
(k 7 12 0x1372d461917532a65acb54d16e52d146593555941a29fc25682a2a744ba3635d462355e932829a941a393526a9f8f93529464d448fd6ca0abb475b89b2955ebb1022066aaa857a8f1b15e96cfcde23c8fa049bd054d61b3ca9a5e738c34792e54d3e5844c96b535b8e747d531de146afbca6470a3632cb74cad4244a12648d478674ed2d146a140956c316e5c8b92aea249ce7b0d3e6a47c44b0c9953d9315)))))))))))))),
    (br 150
(br 134
(br 123
(k 7 11 0x932853519694942811596589b5fa643e92aaa895b29470c25ad16822bab5acac45dab2143653c87f42af45e96a28e76a98cba38952644d9514493215542b5282851725a8b7509e6521776d16b59176919ab5431cab2e5aa34cb95884bac458a749392eb5142795b8a1504c092bb09e4a0a157b17)
(br 128
(k 7 11 0x1355049fd1c5bd3c6987f5ec7ca0a3e2f4b79fafca1a6b3728e9d8a1a555526f6594937182b19a8bda0b6c61e524a53ba7a6647e821d4558c75da154217e9158893a8aaa9145b9d53ae12824ccb1a795d2f4c716abf9f8bd2fc5eb1e8e1c28512253ac44a8f24eade4f111825a85ac7e8e24453c8e4e163354a66ec3)
(br 131
(k 8 15 0x27f1126a6a8b12aab529e233b26aa1d046a9491599cac66a4d46db4c43d0e831f03aad622276916a84ccd63e5945ad049ccd49a9434893b5a8b54ec4563512963566a1a69a93f5bbcc5bb568214ed59d8ab2dc5b9869317aa71ae5456a48ac45fa7623330bd4ac58cfe82ac85d95158cd559163416d8f32a3356a8d5564d6d062e0795e8a124586bb2a2308bf48ac41e57a245865fa9e234722258d355a8f3504b0ccc8cd8cb2ac67dd4999264b117a7917ab53041e5aa4457a4e9541e57a6093a410e29a8bdb28b15a9f6da0d2b10d258861a095550ad4508d29d0fa2d52734b072a505b51e65aa1450b549513b6513a283951d4bd5a9114285ba23652bb954a9f45e8b1b289516db45e89db29aa41c084f9323cb54a8cd4177416aaca8517661ad572355352ca852caaaa76b329)
(br 129
(k 7 12 0xe118236d63351e6a196b70d04799531e74121e77ced775b2ca888c19a9aa2bd7a5045ccd63e23f3523e5fa4493b04506ca9d58d44a08d79a89d9e6d7a7935778a79fa6f3317238523449234993a1f5115744fad477b0c919de639af415d89b1aeb5a4c9d99888e14599b6a185e924974cca614cb33bd3ca084faf6222f6462f5e689132708c179a6d4e384a72a2274fe18d3f4db5c4f94f2743d6347)
(br 119
(k 7 12 0x3cb6c3caa71713f2343c2558250a24619553c90f42a4c6d8db386aa9d129ac8979a85ece68252d6391c7c4293a14c932748ba263e45d2917a638a361c9c9da1e8fd7494997449234d8db5fd2c8bce54f471b65b88550497576c62449d26a70a4eaa5068f332a2385139a91fa095521e9394ea0b6caab0e521b74f13e9d95161c9e22bb)
(k 8 15 0x11b2cb0f2a7370d727e96ad94b2bea62c453a6ac130c60a46d7a78af53ca7b5eae1cd5d29f395261e2c4b71ae9d9f89aa1ea721e58986b72fe6f292a2ad8bfab8bf2d45a97e73c08a130460b2741428bd2c67232b292a341ae85fca44ed05354bc7ca79434eea22f53bada7e2d4a72a689adcbf9b94348c4ed0460cd63ebb09d9588f2beb654caad7c4297f57236356bb4f6b9350814ed063e2bab72ee7e29e5fca4699295956f539bccc2bdc24d91747c8fa53b74b8a9a9ca7cdc1dd4f1f09b58afd7612aaae544db54acd96ba4acacb5c99afe964d48fd046ad667347))))))
(br 146
(k 8 13 0x13d4448fc8c91aa74706aa9e2e274bdae945a4a7e564912845ed46a613d4e9475dd4e2215ec515ba9aee26f32461726ac8c3f9df2fa88d54be8650c88972575496a9231e57b5110fa991f79a775b5d9234bc2f66260d94aca775b17a91d458a5445453a53c4488942bd2a65dd067a53ca6ab288cbc31cef35ea3234ee670315956d8a136a74e45cd668e274bd9e85eb148fb86823167643d1715187b565e30ca3c5c6ac4d1b918ae92e999479ea9c87a7e2dcb99798ebb88bec4ae46979238d8a0bcc95a7f2389a3215d50b1c8113a368b527479a478b46e92d518a257496a89d5ba644091ba086d50af62ef7)
(br 140
(br 129
(k 7 10 0x145354c55446a8bf9bd6c192bf9ba4e6bd4c878c335d3f99895a88d531c87d4e7b11186639566a8c735453d4e664cca7aa7651e664d6d8a444d52ca35559a9ac67b1718a9e8ef998b510f31d8a81d6861d6c9cd448bccd2a5449d222c72caa1d4d45c2cec4898236d624dc41e76bbad93f47ca7aa69329cb19996145d3328b1f12260946a9d6d8b35)
(k 8 14 0x15b29a9ec5c8bac35d1363153d8b9175744ca9d675316e52d4f36cd59b645d675329aa5d7535949294beb654cb5a8c4c27465ccc4ecf62e29dae2ee4f11132ae8b74ea3e3567a0fac95dbbc88a3e628ab13ec35d9294754e2c32f4eece18329ae84eb2430d92bb4f46accdde16abb29c94a3aef2228ed9c306535d639375754d2971f27664cccb2b5653539bf8813bb146a992565633d8b927514616c2bb57435622628b5d8652187c1acd6c36ed65ae2f1f1865d6233d1aaaccce7e3242c6731f2ba244c1619115a94e8f8c12c2aead652bb23a29d02103614898247562c51e66b8b130593339ac1c4ca6a95855b150f70870d3c30a64a9a149a93297a4477a5e9d648f313a94adcb09595bb2c9388eadea655b142cec23143aaccafa996127442a4556c90c55b89d64b1e2ef7))
(br 136
(br 78
(k 8 15 0x639a45ad547d903b0907ac8e116307a8b54808691e71b4a72a18f95228e1a68b72c5290d207522b5b289eb84624d3950d2450d24a48ab5aa85bcf49e8b78b8b7598ef4f90f958488f4bb63bec22d12348c9488569a464a47021931731edaacc1c2456a6596249d0f5d93b99c0daa384993246d992451e683d94649665db550b5d1955a8c73bc5dc1daa2ed3d2147996243cef3a90b650b77d9178393381b54b25d5950c9bc859c8d949e94745d2b7d8bb5b559838bb2c4c915a450c4ad96606d5aee64506a654d01cc9292ec5be66ca31cb7206bb13e638c7819de83d1ca3a0f336a86ab1c79afd0a8112934a622bb2920eb529d3310f7db55763ec99b6c2edf6b7639292ea65529a79f44fc5c8b1175bccd923cd9695)
(br 66
(k 8 13 0x36c27d7a285b62d49f70b1c17ab5638a310eb52b57f531922b49f5ed849f8756b8c7978c931e0e26d7eab136698d715e63a6ce134e66931de5e8812ae06798ab838d711270b1c6dafe0240cd72fd07998639726a9566d8b961bbc5c9427f17a569729b9ea9c4098635cf31de8f17a81a99a927c409f67509170a853b6389b2bcfb14e21d37076a8389d483ceca1558754f50f187073ed72bb17a17a932ee9e45c3857a890bd87a4ca394e63aedf614f532cb3f28e9fa4f5d8086197b63e9eef28f1709ba78ef9d844bbe8f5d1aa284fa5c927accfe0e30de729)
(br 72
(k 8 12 0x1324f9573525458444b1e6a4aab44aa846391741c6a90744e6aaf99a4c5989f5548bb544593eb5ae8b9368bf41d0232d1730d2a2546b92ba3c0cfb127a9c066ab1186b08ad2e46387d5c8d66a4cd35204ea1621d2a663973355a9533bcc70e2319deab4a86bad4c3038d45864d56b0713e4a8ad6394787bedaabb0da5c96a204b93a8ef2ba43903076a8c318e5520eb920eb1162b515583b566a30cd51fd2aa7)
(br 60
(k 8 11 0x2dc638993089f2dceab50ea4aa8431d2a16f6d9aab423c815084dcccc3568fb30d7226c8f10e3bd1e6d2f423d3f355a93111e40d4ca3aa2c71de30edb2920e34b552abb18e40c8b1aa5cabc41d72979985ae045ca5e5215e649aa9526a77ad463902a113b1d66ab95da4caa91d1f4759a9425a95a09f6aaec7dca57a15463c752a89186568b95e8ad31c63902a117ab93a8db18e8daf56a46d2920eb918e5cab66a51c2aca4b6a84b517680ab52aa7)
(br 90
(k 8 12 0x104b1206c09a450932e12521c5aa156aa406ea1858150470d84589c351c283bf2b5132abacf4cad67326d18e0c434a244f94381ac44218ebb29d5a2244fac4c4ca6aa384baeb463e556580d748daaa29cab3e94b1567d136bb388831ec8b23655ab27515683a367d588d50c73ab848d9f43ad6542127314c8751c4ab0c6398ef8da527d1f6779e75944af4389621859925222577a9348539d463a65c254c5d8d780ac2a9aad1b24e8bca4fa2ed73350bb38849448b155a3641cdb45e5218729252c086160556bb348bb2c4aaca6b2284caac44da4c38ea42f4e3013e863933012c66295)
(k 8 12 0x4913d58d4c58c6cb90d21c48b116d6c1d6241c45d6347408bb1075d8b729d2e45af453ab494b2512d5252bc9292e48eac4921c480a04b9264ad16d4a60eb1cc8a72248094ead252990eab130863b847d162b9a8cd42c492142c75b461ae6a22c4b909294972bd3a887a0eb12067da25aa18483ac66b55064b03291aa894044a52eb118857ac4a722492404588c323d76691ab311f4c2163071ab5905150962551629a9f6a295))))))
(br 142
(br 72
(k 7 12 0xcb0e1599535788f53b14c7162478d54d55e55b2462a66116b37993323ea76d89f12e9395abf31d87010f38b8f7998c94cc4c22eb36298245d1b6a89ac5d1b61bec3149f53917798bb6a8996489f26eef2cac514255c7c9b98f0112a6a89f55d1d87070ad966c58b8b34c9173554f0f)
(br 60
(k 8 12 0xd54badc5b8c52f52e63acca4942af05ea5c50abca9daca5ccc5e6c2997bc4c0f759b162e2f47315e5fa15271ee974c8f32fc51add4f0f16643ca9a5e4facc225c29aabd7a25cbb6a894af44fa930f102224959494f175b849ca4c515f1b61bec5b8a35e929a4965b48c318a4cadca329c5d88b62a06c245c4a576c30955ba9d822f4f70c716e8161aec6dc7c6d9477788128d6ea750c1c598a32dd2a2dd1231c5f89728d669916e6da558a2dc852258230c619b46da044090749d869510761d25421b6c726a408fec324e5dadd5b01)
(br 96
(k 7 11 0x9ba9c5bc4c8f8b7938629cc851aebb52e661432723eaf18e9f256b76189faf4b709593b0d4f012528f8a4aab2951c57b162e5ac63d6c8bca44298b47a089f4d479c5d4e554bb17735103450e6205769c90193a5453a1587071655551f13f473162e2dcada8f1731ea626cc311bc2a5458d54c5516922be56fb)
(br 66
(k 8 13 0xb09845995656a04a118f1f1933115e63caca09aa7088ba47412a7615e8c52ede7130b31ee57b162e3bca4bcd4e524bd4cc3c658a731cbb6a95628f6915634d2457d848bd05312269795387a057a25caf46d86fb0c55593e7994724c978493499322d322cc459256940d2451d8e94a6f3f18f2b24e9f9ae25d7f535e92354c63aa695ccc22eeaa298b410fe998526043230a65924fd5322c639af4118a56a9db701132539174fc5d9ab490bb53da4af94762d646dc05024a4813557551430912c917680ab45ea645b57a1deab40b16820d244af430b245ea644c92a3bd02c5b086db1c8fa4e77912c319228eef0eb2761aed4307)
(k 8 14 0xb12b458977131424a5630717a2dd625dbec3a8815e88b30d5a5054230d2b01202989173ec4fc064e584b128e9622e355f6b1163014b858becc35d949385311922bcad80d84538c34a9313a9294c5616aac433990b12849509f58942194592912b01518a72258e2fc838bd80889c9a2c4ab1c53a8ce64a4839f6b129c5e92b0112958a622c6039911f838f389a1e5549580f252e30cbd2542c5f7171f63ec4ca3c1e96491025890f224649b70122aaa45d0f23ea3c1daa41c286ab013a87dac4839c483a8449d87014ae0483a1e56907588c91c4992848aaa816e654096144af4bcac2ad2c22f6f299292b0ac66a17aa0ab453a0494962990975ba25aa17a8110653936b126a58a645ea84ea20f612b47da0eb10e647a852a611422c5539a8b1225aa4c445ac494a852b39)))))
(br 148
(br 135
(k 8 16 0x2dc4e92eb513623cbfa78b72feba7d1368b16a990bf162975a9322de9e163819f85dd3c9917e5dad692266bb0718954c8b2ca7da7885ae933010815d9320a349d3ca7575c2285aa13ac5176aeb6c4a87325d3ad55b891aa6b29f44ba2c5bd7462a6592ef2269e8b15745bd260e2dc998086daec4ab25de214bf29e5ace47d94ebb1c23cd6b5d9fa7ca78fb26e59545a7adcbf29e9babea61475b9f8852bcc12b6a7a8aaaad69225c5794e850fa3990ab5ae8fb3bc77cfc7dd4daa3143c90a54532ef10b016d88513e7d574b2a2c9964af44089d4c95118a53bbdaa36cc513253d4d3f7989310a9964acca7982306b6304c5182a7a48b73066e34cd515ebd139a98c1275a6574974989531566b77d8d31aa4ad3dee2dca4abc62a04649c240d845ba84b2b05df17)
(br 137
(k 8 12 0x4e45557ab727c709061d6aa3845aadd3f170959c9761766d18e9d4fb549794f13f35648974dd352af5d25f536dc04133775b941266be2dc3856e792d66a27c4fb86ba22d411434f1666498ee11de70a6ad5a98bd2dc9ca7c429aa4ab262ef717625eb55ac4f8975dab74fbd8c12d66a2854116abd20499ae89f4d44fd75aa4bd5f12a62e157b0f260cd5925355f2835b4dc5895f4f98356d934f273578bc1c5a8c527d6e55953578b716f7b18a2dd775d29f536d94f2bc5796f53598951664fad44fb066af3)
(br 139
(k 8 13 0x5bad42dcd2951e635f0273142325612853a2f4995a8b7112b54d4813243eaf5835d1478d985554c2972b5b1ce434cea20561102d3c98c54585cb4c64a6d42852722149d2d68251cc94097f4f4b92d49d588b7274ef16e9b50a5c53daa565861274f4dd6e4dd4f27e83b189d116b1296c1172565633929683aa8c3141a7adc4ea846394149d2ea59d460943391863f9de83a383b9c22d67a4da9c1b56eb10b734ec643a246090a931aaa38d324d6e9d4fbec798b36498519773a395752e3e32d39153779aa4aa6ac907f599df47a78c914fa3b556528eb59e8b31936114f9ea92a117aa4ac6aaf7)
(k 8 14 0x2acc930c64a545ae7e48c36b266a9f27e2169227d8621592bd13a187563037b5772a52535574ee29d3551b6ca1b36284b150c5fcee726b8a12d6b1aa9431829aa7de62ecf316e61a7daa1f44f94227eb6c317a99648a38b2cfe86574d72ba9aaec3fd1ed62744e562752f2a4abb9320258a2cafa4ea1546b6db2ba25d622d6a227d42d5127ae943a48a19f9513066ac98fc1c53e3e35c4bb1c70acc70b02bda48bf36c28d7ebd1815facea636ce110a6d8c564af6ba53cd729f392bea2d5462d8caea9e1fd7f471aeb1951a3b5436d494d4fa36d72c9838ef18e2ce72d530df71b))))
(k 8 13 0x5ba8b355045ea6a4d4c95368a207352f66f1f28258656514ab2f3379a89f2ac93adc5eb5ea7130af10b415e89916a95aa6a4d05671b29a54cb7a089f2ac49b1e6a2649f0f2b797850b0c5ad1c5a97f2f0b55e8a0a158eab26b37192539166392f4d53f458f8b598e59d045057a2654159d1c6392e49ea72f17f3b8d9031929f15ebd17b2f87b841574f4fc5bcde6a2dcaf16e7d18f331334ba665e51462a16824dd450f3558c5a2d043c9222668a5766f3526a4c94155a6e4cc62d0499da68b2f8f8d717f3b18ab2cbc4b85fb850b418d88b13770aa74f17a994be1edb0997097a6493552d8614ee116ac334ec9818e12de2636cafc0d130857092f51e0638626c75589aafca8b1cd71ae5e8e163a566dc4c4fc3ec249cd71924fdb71317b0fa98c738451acaa0af63723)))))))
(br 156
(br 90
(br 148
(k 8 15 0x15f1727c4b97e4de2e27e7e59c3c4d89b26a893495b3a88952933136a1d4c4da8d630d18a9e8d349eaa53e6a617022c6da27d722f48917a50ac68a434449c4b114e86a854a1265094adb14a58a2c58a545d96e9f7984bb6c54d7a49e6ab12568d8c7ae91347e6a932764fe3e54e1ea77084ab8470cd470a6c60942b72fa9ab023eada52a2411e9570982c51a658d53708935ba9c3e9422defe536a69eac62f0713e958c74fc1863f352268d89f87d75c20772ae6aaec7d1b48d87010959592b4f9662ddaa4fd1b618d32cc50962d512650962c31262c55e50ade2efb)
(k 8 14 0x43d1f17b1b2cab1a7b2f17aaa92f8984fb1c93a8e7dd1430aae3f3527e4bd5d898c75163e27e5fd76374111e9b8bd12b70d163e2f626282bd8dbcc9f98618f1f9a8c39ec8ca6ad235682998a6ac6565c5418d8a346c195de3be365664e95b6e762eca71d48fa94a29333a844c7d4a47d2758b6c8fa8256491a8851c7d62d59a852a9c5c5deb111258c7c499415397f49d63478bc34578a72ecaca2eef8686a871529515ebce1e23ebd1125da6662cd49994ea5818c54ec50a3e919659db5450a948da2f357dc941c26a94fa2aba1dcd528e6b1f22e55da39a9352be824d6773326a79d6c384d58b97191cf6062074d4ec126b19ec5d2f878bb2db3b45c8fd3479a2f4116299ab7358695d28aa72ca9ea4c339224ed332f31f4991f538c52eceb352829d8db9aa5e4353d8bac44f91f4edb6979c28ba960f19))
(br 84
(br 134
(k 8 12 0xbf1a19aab26155551525a0af4659825e85129e9a5b525a0a3429d2a5754ab116e0e54180933295762b2bd2a2b727d4e1b493a0f4524465a945f9964cd7a7d58c1492a9a4acd71971fa08918288fbce76244b12db419ab545b8f751d7953a4a2dabd2ec608cb6a8f34ed7b1f1796357a415ab47a0861584a13423df1a3cef3411de829e6b199c741c6f2684c22f512355626846357a9326a8916ea715e5eac6662e49aaf4b18f8c11969ad04508bda0ccc6ac7c50a82a720a6aac68f17)
(br 146
(k 8 14 0xef2dcb8891ac86da0b1416f3791a5627cb793aec4eca14f64e31c63cde4650636a727e244c19e9414f58a16653d8ee118a5cb5463996b718e55af5ef172ba24caf6295718eef49d7611a49b1cc12ec5598a2850ed50bb70a2ebd1aa509175caddee2e4cb1415ec7c57b147baede71337220adb1428ba62d52945ca6291af6e247ca9937a394591aec7ba3ea3a9dc23dc5ea47514f6b30f08d6087b18e8724daa45d054f8b9529051ded545d561431726abb22ea75bbecbeb7229517176d52a6bd1515ccd6e259460b143160a47e475121e8bcf6b22fcd514a8faee8303)
(br 140
(k 7 10 0x8d5849a86aa9e0a26b3318ea7469915294418b1752853cf60a0a305a885da94e241462cf6637120aae88b3549dc169e3cd05538ef44c82a6b0341e662a6a5ccc43d96f747c82cf62eb111d22ea71aab125e52aecc094ac5828b77b8a2c148d22eb122ea5839454d60741)
(br 142
(k 8 13 0x3dc62c4c3bd8b051e613f91cf4c551e0a4f4f317b0711ba3c16f2a7153b993fa58cba48c79893126e83ac482a0ea7a38b716e5ea9c65ac67a3563e2acb12f47bc3d13165589312467b0528f0762c5c499965d8c116255b160a11748b14b30a17bb1cbb6a850b549eac4a72ed6efb1aa5ce6219717162ef1b624cb8b162e2c5df3726e658ef919e73150e0a3bcc722e5cd6ef7898d52ddf7330c74d4e12ea5866abd17ab727eadbce261343be8f452f27b8bd58cd47ba948f8937988dd157ac583831e26d52b6b77d8b72d6a72f236d3f44aec998b34fe8eb105fc6b160b41)
(br 128
(k 7 10 0x3cca7a6652c142f5053e94a0ab829f49aa0aa510e8431d2f899475f45ecd64e2acc78f9533cd2f29f3b8d95320b3391b8470a8a59453d35e63eca79192b49c5fc8c4bd5e53c6e0ab10e1979379592f3cc478bd83b864e36c8d1562fe8ae18f9452940fe85aea8ae12aa31e8a52b6c5e9c2f38d9532ad555364741)
(k 8 13 0x18f471832f1129e8ef9590656923171a61bcbd63c6c9e8ef5256f232463bd2f49c7d97f23998e13ed333e9371729bcbc9fc9e82bb0fa489311c92b4c50f48c38c5ee249c77c8c48c5eb24dd2715f1b26717a0b144fa7631cc5077988c19bccc999821aab398cf62e22e62cc4a3d24a8d0c5c9ab3d1262fc96354ff37918a10b324d22db3cc9bd0636a714f2f52b4c4a296f33898bd938b70e6a717a7794e5bcce462444196f331224c49f55d1c4799627d573d8b9474d497afcc114ecb29e83cec48a0e930bf29cfaa2af636b1))))))
(br 72
(br 146
(k 7 12 0x24c9f22e29df645e0686b0c82aac7795d27c77a1f4928f355d90345e3ec9151565aa2ed92544fb9aae461a3a635aa22ee1a4aba29c8947463b84da49cd51871d86a842bc82a1c59a4dc206f51e2e9d93b49abc4988d1d62ea76a91724c53bec469aa9ac0d8626caf20a8bd748bcd445e1e81d2592c520a868af14e629376a9de060f78ba06c530d161773d23640d1ec5598d54353ea5)
(br 134
(k 8 11 0x27cc3126a6a351d075405336190546841cea44b0e3aa1133538f74151a5448f8c347eea369d66ab91de818651d461a56767989510761cd63a5d483cd62e49c3495e5ae066f12799cd48bd1c61a4e0ab114e4cc9a17e24d8655186853a8db1598fb0e024141d6e2552e285d8847f4b351a59ab6d171a66d9871dbc9331866dcec9994ef345ebaa514e65881c7d865e4509448f9ef71565722e57645d352eca3b2d62d5)
(br 142
(k 8 12 0x43c77c149189387935bca9c9397649d8a4d463aec9bb14a48da47e6b7983b0c6a953778f3538c959d660de52b549ab259618ad53ce26314f709362bbe1e2c4c10b26f692c5828c314f4718f1f14a8db160f1723e6aa6245c53926592e26d15e50a560a32463c162733156a38a58f877628851a6c518ac32eabb77862a0a87192931929f18ac32ad6623482aac9e976c3638d50b3268bb4498a44d0758b248fb0e6afb)
(br 140
(k 7 12 0x1330aac50c12c4c5b28e1c296499a2e6d2660c23d216ca9520aba849c155a4158a1a4e120670a94b12c98514e8bc14db3d2ca9793d13d52d962e38461aeca70deb118a2c93736a4c8ba960b5d137628ad2945298ec52c95114e8fa947990345d1e63b16ba1571f11e8198ec522ef74ad34639622c54e13eab31c63c0e3e44d075d8a9a3663c1d8a53c64c5def35)
(k 8 16 0x3bc83942c713b63c6c64c4d230950db3d1873351c95c3c369e7131174592b1b5790724d4643c9e917173ec8bb0d6611757c6c45cdc619718ba3d4ac51924ed236189f48df631d2399aec959338b93d8d823d872345e0627d1b28e999a45fc0e762671327a2e68e4dc52a2c9599c5c9ac6d5e4ad2f18723116398c39b88b55c5d1b49ac4568c1a38d5207374d58a16c6d8eeb311f379989ec5c9d943079393718a21e7ac3135a88ef9edac63956fb0d52da9a2fd279bcce46186db09363cdc4aa1ca396251e7a3bace36a72aa5095a2375d14ec518655ab431cda1a52aa182860c1459468aececaacbc61c8c4fc1562157856c45e69a46e0b492554a49c6189f8fa3cc708d8f91f91aae6b01)))))
(br 66
(br 128
(k 7 10 0x48c4fa5f272468dd7c94a6343246a1aac2bd7aa51266047d2d76521b590d23ed057a2f54af320a998c52853323ea7948bd48cc5a08a752b6c504ad156a12968a44d0faa91b21e558db2ac45abe36bd2b48da86bae1)
(br 148
(br 80
(k 7 12 0x31cb310e55984325567522e799c222ec76a8839e6af0e13baae3e7f13e28cef618f761422d750d55a248b9173be0e2ce1e08b0743ee21a70743d051c2828c483a1e1dae8c7369074152a41c61bbd271868d86a9c3dcaf898db15e9f878db31c53a7e0e36e1abb)
(br 96
(k 7 10 0x8718a9312661a545e986b3126648936d9175ea6c7ba0e45d13b889b24a5d916ba127075e8892ee1aab1e62ccef559074150d61849c1c8dc148ec350f5ea9c5784120e7d9a479c7512384fb287257b86f23efb5d8fb23d2620ebd30ca3a1ee13cd4e9f)
(k 8 12 0x1451666da94558c730d263f8ef5dae477857bbe1e495058691d83af44697ac520a1b705448e222ea703ab6a247b9858388b829c57a47436bed07649131e64488d2f4e307629136b489a2f5d1865dc3424c8a4957a4355508a5ed74aa25c930e8f745d07b69847b9f65b60e3be1a34e0a715cd0436aba43c7d4a886e0482c744d9f57a2aabd1052297b5d5c886c14bd31441e3ac92aa82ae683610b9578a3aacbb3ce2645c5e93ef714e29d1718a53d4d5eef8791b0932555f1727c57cadf61fc5954ebd0a75e92ac517a529852aca5499172954e1a50f0d264a344adf48dd958b5d0f724d7a29caf62d546395d54ca323ea75e887af57252d160ee1)))
(br 134
(k 7 11 0xc32e48f9eebd1865d8895e8615c63ac10a78e8f707b9a63abd30d84829e64751a26c7b976711ee691d43081d1c5de556bea1a257a22505528bb23e7baf47ba56d50e24d22e755cd046a8391ee5d8f3c6d04c21a663a9c6194abb3a8bb2ac5d8d58fb0d12a1)
(br 140
(k 6 9 0x1d4c52b4a510560a0e6d2824f4e1569254f58b711c2385416083de3a6d0c17b915921c54b8526250447c5d2f708e18281d52d7441e76918a9b86ba3dc8bc1e3a30449a9c60aee0a95)
(k 8 13 0xe11c2599df1744d231414ce2630d4193a46bb0939b9319e863abcd327aef27a98d7e664cd171433d939373ec5e979609433d1a63c88f608c750cce46284c128a26d8250cf48bcce36a71aa324e1286921ab619e84ab56623bc9ba364c543998bd304a19ea9c93a82bb8287787babd8b170e15e8d58ba9e1e266ef1de2f25158abda08af1c2bd8bbdc7ba82f3898c70e129d8b1718e31d474f54e285764dc38dc45ed858ac31de6163e47d4e28eef5d9710e2a2af58b41838e10c9778ef638b3851823255a615426d1de47cc58ba545594a31cbb5091760d25f71d0c12f49fae470ccc919433d538a127f275d863aec62bce2611ebb057af49f7094798942f31c28fa7aa3bbe1e24f331e691aec8b93b64b160623eab23e9398ac311655b85f622e44d8e4fb845ce3a91923878ab8baf5ef25)))))
(br 60
(br 128
(k 6 9 0x618ea952ca9aa34829b630e6a24ec32de5211e6d46b14d08c3348950db0512a75948829b42dd8e9570a84599b64166e22cb3186973989f12a4fb0c5b9868b328af2ce360debf86a9448d8636e6aad)
(br 134
(k 7 10 0x8d176a511dbc93344a52bd1175eb1a23a82dc51236c4995eb724abd94b043ce6a3ce9a829aa41c52bcd05356e22e4a52a6db0fa28b56535111a6a8691f43eb0430aa2515e94b610a9d4482a24829d6e218475349053546aa4a355252541b8d0bd36ea63063a2e4b76a9543a92a2e5aa3d0bb6d9b652a1)
(br 140
(k 6 11 0x7526a26b7513d709b58a8d0e145eca126c093345ecae120a98dc45395e4756e69628af24d1f07a61545aa9512551492e043ae75c238a94988c2ad)
(br 146
(k 8 13 0x2bca526e6b9de932249b9de2864ebb0c72f646286362e4a193a9cb894a173471433d5388d2f446a522bd7ab92942a8c736a85ef1714a449292cb3349850b1d7614a50b8450adc8b8e1474da285231ea8abd7b8a8abc9723ea31b6bb79c4c2e6e25ea92315519489f2cd762f517539171729f2cc5294ebd1665ea85e613ee115f177b88954436a345d96ea177c3c648c11b4c94691730a6522f2b1269b5c9711d46a986451c26d50845c5c71186a152bec3154a316622e4b898f232e353a888d608bb47d4303)
(br 142
(k 7 12 0x514829aa9526aad1168b8c383a26bd13e5394628c53926c522ebd17ac94a8a329d1ae10b34a8955e8c322e24ce647b14bdb89c429e0a23e94c1d864a51f31489bde2e17b0516f13998c3325f6c10f7226c54a83ec157a56cc43a8d551463a8b712292916ea7514639d4da4169228a82a9cc345c89ccd7a36d61176539dc94a2e7dc1d2aa1)
(br 148
(k 8 14 0x1455548b90789cd48b93389955878d54d4fabd0aa6aa341642beaa555170a45e6a22e53c1d7aa50da8f8f717b0f0935b8aa2f71b07a687741c45f0a55045af5ee53e36aa29c5e98707a2a5462afa25449ae4a59a8c941482af68a414a59edc4192559a9074157a3552a22f0744c83cf4779f68388b89a1f5570d842cab92960e53cfb898fb43e9a43d07aa8c29f4a582d4462a8ab88b9514da13e53c1d1314f179a89aa2645cafaab84aadb4519f482a1f454a84ac5d0520b0f13e5189545d4f075eb04295052a8a51ea8a1148288b45b88a7c3cafa670517263a2f075e88f31c838cce057182d14828eb55369170bb52c1c8b8c383d546aa0f4512639c152aa1)
(k 7 14 0x95b1c988c15994a50c5c5b9ab131df2316e22d262dc8d4b89512a673248311f0f1831309570c6d5e2bc5cadcb34d893b8491ae489cc47d518af52b14a3a4654463c8d8611e3865f1317b2399aeca89428793726e70d1c708e19bcf44f6626086750cce2e1a67317645ae49ea3c2b6662867ac791947544c128636a7)))))))
(br 134
(k 7 12 0x10112634e04266b14a9474ed1263543452e4998892c5459a91f28ab19db6c5d9350fb1b5e86122c4668b530caa3588bccd5810aa7d2e51af3186558931a7025c8bd2c4aeaaa92a84956d8894d45b97355255e7290ca509054686510702163353e87d5cc5c4cd1a29d4251d33448a0a264a634f72c68a1177b97a890fab19a8614a494dacbac5c44ccd2b1d)
(br 146
(k 7 13 0x87a6681a4c49a1e7da06c522e4f8935b89b5ebdc4aca3c5d274deb245e3a5644f95eef8789f7b877adc8b8b2ab22ec37d855a6f5981a2426e2e2de1e384c3325f6819f42f62e08d36c5df6225331de9baec7797aa78286da3e1e2ee06a1)
(br 140
(k 7 10 0x18528acecd465a067520e316067d2da32505a28f74163a890da116ba40d6d4766a8d0a736aba3dd1d5166aad20e4cc73a290345c57994739b85bc5ca7c3c8ba670523e8bc1c82a6f03478e10b749c1c8fc0d8e41e3695)
(br 142
(k 7 9 0x1294f4bacc44a98b491ef0f2825d62e4a5e7131b62f54e2ed861b446b162e29c6394d9bc5c9bd4e6645e830518e9e8db9489f5d92947c8fa6aa72e29a92ac58b95f50c8b9d54511ac523e62cd6830723608a7531447d1e958b85bc5d8e45e92fb)
(br 148
(k 8 16 0x45c34c144157b4531483cd49d97a555354f9d42e4aa31493369050b78bb16ba1a57a41c79db489ae66a8d185368c5ae855c157a194c28a7c1d1345e6a0aa6daa91482a275dacb021d455b697d4d44fc147796b9a974c2aba653147792783a1ebda2a24156bd27a1266d34e048797a49c8aaed64c2ae60a2f4ef0db595b436ae6aa6144f986649b489a1e83af68aa121eae883d758a49c5cc5cb9a46a5c4d019a87bb268a7d1072a86520a5508a5883479a268bd76b229f070fb87d343bcfb8ba1f550f73ee2e8d8f389d75c22c48b8f35971b4d22f5d3e8c32dcc0a1ec921e82ac430e0ebd10f83b868a95)
(k 7 11 0x10711e9babc9b89557c6c9aa5f1348c91a3645c8bcdc8baae8e40c59262bd5767a1a4e14c489d1666b126236e66878c34ce4e91aec26cda1a6ba2ae6a1c4755888baad1246c8f0db81564a7a2f314ab142853b8394711e9bcce2e0daad11e952244aa8646225458da9c55a6e516262f63631c6191ea111663c4d0f17a1a702a2c6e0a16257e6b1f14582c6db626abca9cfb1059accc63a3e5bb0e4701)))))))))))
(br 162
(br 66
(br 128
(br 82
(k 6 9 0xd723ecc8b340f0a2be92c91325a8b321693a9cb5b38a987895c352728282aa676bf10f8292779845c7dc2cb)
(k 8 15 0x8110253a7c658a951c54a057e991966388e95abf32cc531d0231c63a7c22d0d5f98e81b5886a046998e65a1c63a7e8e18f29ac8a9b1d26e11475f89922de62a68eb1c4c95abf708509c2c72ec97b049dafe0aab2669592b708891ae50e3f331c24cd1f5491f5693b62a9e3a2fcbb23e63ab4b487b5da842e9c22fcc740aa447d1d40b1682156691668117e6388798e693848a17e4521f0540a7455a66c11024fa86524a42faa4b318ec525250552bf4cb6c4c8b3a08db1f6b31c32b136c7828c74ac87ca55924e9594342e5254e6249e7a4a50ba0e5431e5249d71a0f148a4ad2f217311576da565992f63ca485cf4b495faed06ca132b32842ba7c5063640e3eab2e8af5ac4c9b418532811669523e5ae7e35ea638657852d67dd263ac9))
(br 148
(br 131
(k 8 13 0x872fcc323a61bbc87a8e2ac57a9e3abd16a24d865fa7ca98935a8a361cacaaa5630d3ec70a55f97614edb6298e61887a9c61aed7a2ac51af4a5275c28117a528d52944fa3abdcc8d531c89a16bdc08952945794abd3c8bd6644f88b00e045e9e5037114a6296a49ce15e895ae45da745d98eb515541a568e85f5daf4c24acef23e95d748ea26a7a56bd256a7913b6dc70230c95a74c2ad48e8af4fa56bd24d04438c73bd564ad861446d9e6619a45d1864ac1453a053e216a723aab1866391d55a7d7ac11865d8a3b0c55aedde1dec34f8db958810c18eaac4da7d8ea1)
(br 125
(k 6 9 0x51ce10ef8eaf4c30872cdde286ab6387baad5ec91de3064705282bd8c7ae864bbcc7a9c4c4f9531831d5e89f4c5aa27ccb126b312643abd930f)
(k 8 13 0xa4a86b304eaecaeaf63e2f55b2beb393a9c648a76d93f5e9437ba5e2f4db93a7c4fa4e3dd66116c923f1d27d7abf13a1dc9dab845acc45a86ab4b95713a306fa53d438d09dc09822f4f3715d87d141abb2455d825edc53e384bd10371504a18e92f2fcabd3c5edc4afcc4aed06aaef17e4b8bb4fd3e27cbf5e91b2bb5b1924bd3d6613ee111f53dc23855f40982bd7b89f2bc14f814089f6094f98acde6176499a6304fb4f1c23059228d71205313057b2515e59a2c5f85dc2d7a21daaa777c3c6a94f648c15e8ef23abd1564f94153ea695b25ee0ab648b8d5d76ef13a5ea7e1636d2b79c4c4b9762af311768130261a85411164eb05de4f45da86938c191bbc409830f5388b4acc0a6260c3c95cbd5e14e5d9274e8538c6e28113b315045753ec15f92b3bca3a9ca39924fa748caed8f05)))
(br 134
(br 68
(k 7 12 0xbf0398eb04a3aaa116bcaf63a38582186e1508f323b0b51ee3692ca708c128ebb829791df33216c38ed8458cd75d828e16a5156a92d57e27c55c151d6098e47c77a0aa12d450a95863bc4f88b5fc2c8da46a711377aec538122ecaf259233bcef1f1de85bdd7b4121620aa928892dc4e248c5ec7dc231c8fb0d4359)
(k 8 13 0x5ea0b612d3411525291d5eb848f9418297ac118270932584e11825097341217592e885d6461d045fb854a42c50a82bb828c1504a0932450c732dc31d2162885dc746d98741585714095570a96f24d28e61485a67618e90b2170523e9baf6821023bd2363491d557b41266aac1426dc22cc9b136e1a0927b0c76f2610d242d41565c248c93d1c709b62bd5733828b891faca04829b741176e152a745dad2ac969b88f74cc48d7a61b08a3cec8fcdc8ca3b331e72b7092b276a3b84708f39990761c7491a5648d3ba49334aed2bd6090b48c99d8430e176920f5950879c64a3a6e36e771b2767993f2edc31f063a75c32b1e661c8e8365))
(br 146
(k 8 15 0x47c30e3e2ed3e2edae504e15fb6c316923163a2fd4a30481296820c2a0982ab1769f29440a8592ef0c37794964accc0a3a27d8225ebcdc47bb84b8b06923bc309866daa6891eec5a095398af479ae218261183791dec5465317089ea16812e2c127b6924697cc57a2fcb32e291bbc98bcd925c470bccf7acc3c51dee192ef13e98af6162f47bd053179c4c3057a70a46fb04eb2485a7abd4090b508a993b0b48c85a46bd988b3d8c64a746d9e71f56e8303)
(br 140
(k 8 17 0xb48c730c9a30cc24767aad10b559c29d1aaa08a72ce3ac505d85a0a30e3ac1302a08e1bc9054e8db30e7aa50a22a70b64a625b58d13785d94c5708998afe0561649aa52c2c5f96553c148298a52c8c3be6624d863bd052a677c1d4f1d408d514f052671d36e6440e761dee18590b919072ee0a18483b0483b1461982898e899a3f0b48c999274e9130510753c773213f70c2c6a8c542dc33b0a3708b0b150231d831d18e77c1782952561dee11374c6ca2a731beb249fd66165f4a527e77b2432606f320ee1a090b17660ccd3d82d742963aac9071df0b24f5b3ddc242d59b0861c758248c9dc2c6dc1c42cc303a0e142886aaec9e8db60ac31d266a54090b4c53223b072670309d99c14a995652c2e82a9)
(br 142
(br 160
(k 6 9 0x11377a16bd20a83aa4859072a483b051242d1f30e34b4830c7f0a42c77a4e47e16615eae242d332171f54de43be264dd1f858592049da3ebd23e44aa60ec5)
(k 8 14 0x30c3bd2730de46155a29d52267655ecf4839de4fcdb2d6ef859534adf6c516b4ccc39e93d628c338dc47da5647d91b282bd864dd4f073ed8a314fb2cf370bd83c7ef2e10bb8386d9dec385a846da564fe7a3ed8ac11867b843deebd3088b42c5ebec77a0ec39e8f7c6864c3c7bc2d8a20e8593d62a9c7ba6477b0ee229c1c8c31f0c2f72165e90b5dd9453e342fcc3859f6c57090b2167bd9454e345d9345da166114e85cf5422176b0a785b0c5ebed8349093c150f41e7a48c9ea56fb20ac35da662aca49debd385ee29c5d97e615719993761bbc5e8ef61d261632470c3c5f8c34cddf0b152205de95c1d8b610c32b47baf445aa67a15307628db4aec25e485cf485b16e24cc85dc4e242c5590742f633d21e838c385d94c5608fb0bb26de485d942ccdb53cf44ca254359))
(k 7 13 0x2fc5fd845fd04a4cec44c9a5057930903449074ec9c61cc48da1f2f0d32fe9e0c2bf4c8d72fd4e224a7262bf61c8c29cbd30e4e30e464ed2badaeca7a820c197a5693d0491a0efb5d854e632353d1c61a6228493a468b3ed3a4bcc35d93b18256547b0c9c81a7e36ca1ac90f53e93231873153cf48392fa4937a0a5641e4e1b6ef126c71b697abe2651cef26e22d7f4926e9fd664733)))))))
(br 96
(br 146
(k 7 10 0x4faeea72977c3c9dc344a5920cabd0fa97b261e30e36fb1b62ecb31866da065224ea6c7c4fa4cbecedc247ca14355325262d263a276a4a74349426d9f59213f4f0c29b25247682890ab508a73e89f4489451929225364f9945392644ad57b0b)
(br 142
(k 8 14 0x42c8592a6290b54905316de610a1839cc3b97b2712751e1a43479af692216e1216b72ac83af67e4158e3cd0b9a8a94d42769583b849fa1b0513e50c2c4f529839494a6162872982af6d6a725225727167638a79ac7e0223f0151e1a2529523e4f9cc94a7a385353091f39dbc80c9c5ba1a1de4e204b19aaee0e4d48f27a9393d83a7c5263e4f64ea7142b785b0c50db62e735648c76191f15ef3162f78688ccdca9c9cacd1d2f828b70615bc14f7898d72be9faf53b286173316e4f87f2bc63a7e5621ea3ca5691a6a1d66a62ccc321e47d2abda4bec83a1a28e16284fb2a8bb42e0a4fd131265ec1c35266a3c156223e5f256b720e44a84a395242d7b05c690742c95dc4ada56bd94883b6c85cd47989385aa58b41)
(br 140
(k 7 13 0x99bcc798f34f91f56c1c9fc2c9da1653c3c36dae4ce0eb290dab96335c7991f0d26b0743e3e6590f5791f43c8fc1c4ccb62ed270b9dac42670743c6dd944361757498b1aac9aa56f3216e120e85b6c4d60ec38f8bb1e670c1c3bcb647d270b2530f9d8f765a045396b30d3329c4ad764cd3a2554e779d9334d4d716e9a9af37499962c53d13f5dccd5f0529e93893998d713f1f8588b4ce2642e1ec9)
(br 134
(k 8 11 0x51ca08d739953331c23ceba3990554cec54cd42ec5bc2e671313530cdba093b26a24e830b276db589352a4db2d220ebba0c2d7a30c99a9ea3d454928e24c9d5dd05c31f17a5458613e5baf6164eca8cd5b642d552774770c9c50666405861265468eb128e810e654af5e62c51f6d9331628fd05c32b312b890b24c82b2d6253cc37093320ab1384b7dc57a634bb42c53987471af33b088fac426e16bda494714f1f186ef13e6bc2e8323)
(br 148
(br 165
(k 6 11 0x11f14e16f71324d7778a12ddb624e6a3bc99adc4da7aa9b5c9f5ec2c63893af61654d33649e7131276d8692f56a54d2b7d8bd4154f0f)
(br 93
(k 7 10 0x9ac7c9dae63bc958f8d7498ef508b9d2453d0c97c7d3d5ec2c9da6653d3d5e8a0b6e3e1a4a11aeaaaf64f072167998a126db3e89f24df6216bd53c3c858ef2f69e2175d12650af42857a7da090551df64bcb9c2e6713)
(k 8 14 0x4045a8a4cf69e7dc3c51a0a41e830b16b1320a2cd0117ac9858a71af5329e778c95ed246dcae1e54d2b29f358998479a0283a0a1ef4f30e163ee266154912624d026d23e89a7444af4c29921dd0244d0f2ad7a651b685ad43bd022057b052466d9e644d2b82a54c38120e648e17d8c98f99528c7797b732c75f25f0550616204bd8993526cfb47c2f5ae808ef64c2ca090132e0a798f385c4cc35d20e17a6bc164648c77cec4a9b6a125e4faf6162169f4063e1f483a4c6da847baf4cb47e26732aaa195543e922a6aea6b5721f493b8f336cc33263e4d59636c54e0ac30fbae90fa4b254244c83a2627d5352616d751c85b24828b735e0f551b6a4c3d7b27)))
(k 8 13 0x2dc87a4ea724f412269324f3b14e93ab2a0a8430d775b22691861a4ea14eca9a82bd85891af4b8cd563512468585ea5693aec5eac46fa092f7d93f46d4f47085af64e1dea717b539190f9593f25f698dcf485a5653d3126f59918c72fc63d4463d06365cc97a7ebd12697962af32e273321654e4e24ec32e2ab8d8c395893c6c56a17310c78dcf59225f3f24f2b2168fcc459a573d5890b16b132162badb58c7e6b01))))))
(br 90
(br 148
(k 8 15 0x5faec8f91f52542d70bb8f9439fa7c5d9af3524e6b942b3112588b15fa5e1ce3e47d27419434fd1f5d8bf26c29d42774f53ebd09f136bd70949292bf4fc5f8a12ec5fac6924f6a69faf46d8935eace165249b13f3f2cde70f13e95a6a35d534d61632de7131068f926275c24d5491aa77a895d3868216ed309d5bb5c4baed42284a4adcbf25c61a2e562c45ba8451dc3351b72b4a8b124c6aa4e1dd773f2272b24e5dcd53e4d4b713650b6cc313e95b858e2ec53a1e49b843090b4b97644e4eb121670889addaa49d8ea110b4acc249d133876244f03415ec1c16f0f5091398aa251c4ad2a9fc3ca3c6dc291bec959274f96618f1b2562fd3e51d8f1f43dc227cbf2ce1701)
(br 140
(k 7 10 0x6923e4d60f414c485ac247cf717f0ba08db98a648690716f0b1766a9c682a52568f90d27e86b6e7636e6a4dcb3c0d5711628eb2a0c7c6a861cd762a888daa6833b8590b3ce46b11de1b71fc9ace315169d9354ee0e5949da7f8557495858bf4ee1ee1)
(k 8 13 0x81a77352af4143c25c61a5e6126e9d92fa39dc4fc9e6a31ca9a0c7c31e829dc6c8fa2630c4c93f2744e6a9ebcc709279e903294b3a08b744c93ac4a59ac2c203351634d2a3590999ad063e4d4a51eebd137ac9952f6825669ab1958a924e364cc5da3e47d63352a2545418f91f95cedb61aea686b97eb1acc9caca822ecbf5889aafcc34c8bf5c483d057b1f17a588bda0c6e1623eb14cc5bd1cb7a8e99b6cab89b2fe9a26f71a48d72feb235d1fa0c2c41b0e470d2163cd0d1330bac88fcbcaca930b17b23508a497b0b21648ca98e25cda550c2d7b7114a9197b590bd7986da6443ee65faf6174da88db2f6622f4a90bd79c4d03186549634c8610ef30aa7511de4bd76895ec2e821e45eafca70f29f17f1b29229c85dc46dd3559a88ef62c3dc325)))
(br 84
(br 140
(k 8 13 0xf308baca946d96f1d16e5d9e640d0b9d93d42e4642cc58eb54196bb4e8932ee7b0514d42daa0560a21ed553449e67054c8c5295052163ce6671acd449d90b8e8cb42c5dcf60a42d1f9a899216a71e733ac8aec7c43e3f4f1e733c88b59b73b1b72323f0b062b2c16a2b124e4acdb9d883b566a26703919338e89bd5c9b9770323a99cee176110b216d54d50240c6ba1f0b4c879c0c81c2c81c1563310bb23e5dbcc99a3edb8189ab54a893b8fb6e0e2ee1a1e68eccc9fa0e58d3fadaa2bb829372cc34e76b71b655d07b18d7a8a7e4eaec8fb161741)
(br 146
(k 8 14 0x27cb910ebb2849323a36d765f845d058aef1deb32e2ae91ba0a622fc6b976ef1df53a8af45d8bf708e1286b2204b72863a1853d5457b492a254531b8aba55cbda985fb849eaa2bda48e11428d94da8af4acc746b9515bc8dde47d5d54c54ea2a3cfc5da3f4979c3c47c8faede647ca10dba8af617131415e88fb8454e9aacd445dd05e6504a8a92bf23e5346bd06a2bd85c34315b63ceb231435ea30b2b2db5292f23ef3081b8855dc6a217ec598c2d7a5648fa1771276a121635cc791d45aa1b62f6bf2f5e71f0a56d88b5ec2e83031715063a3564646dc2fb)
(br 134
(k 8 13 0x49d1f17ea3a3e8da573518e405478fa3741080adc58a1c58a7e4e2f4ab283478d98128e9dd06570514f132409ec53a7ca6ac42aa8e3866b418f88fd054f2a2a0cce5628258afc9b94ebd8dbcc8296e5e9765454129ee18f90553c79d068e3cc82d2479d0667230bcc051f4c8b0a02552554e4fd0120a53d1c9d8a72a94b1fa092716f691de5bd045bd86671d14f5593b24d6e5c849adda64dd2724f0326e2de4f3b0caaea9e196831f5f979594a793246e67510fa4c94f458a72a893ccd4b611322ee6649e9f4927e898d7918bb14f3f8f8bf8dd057b0b)
(br 142
(k 8 16 0xb726ebd0ef85cf4878af4f60ec516e41d7f0117a41d8a4d53f25f49808bf2f4932c46989f5f98e49d970117ec507f5f97a63c7ef2990c527e8fdc477d850249dc23bd1f588b72ed42524a117a5bbbc40bce1e2c49ad1d1f4f4bca7b49162629435927a9da6b6183832e7a8127aa12c60a36cc531c4096f3f24f350774ee0e54e4e8ddac8fa4e2066b7980a9c6396e3be8e585492bd761031b629598f8b780bec9592b24c31e56af1af3b256a118f1f809375c4934ec9f9dea1858b71df0b898a72dd597dccc499352bd763ccbd57c9fcee3e2c6bd3168e26b473ce2659d3b44c6293f5ea7650cdc1867e4fd8b1f858cb24ca118e7d18e6d16e63ab47096e36d022fd625517e7093f2bd7624d8e650a7799b6c5296022166117e4ecaf5d94e890bf9b98f0124e9bac60a1debb47c8fb15f741)
(br 128
(k 7 11 0x18e5463e8dd0469840aee3e9ecec638c78fcd4a097e8793b4bc9a92f4fd8e40d335dd063e13f5f8a163d0636e116527d2f103311326593f628815dd063e23ecb8984fd3b5fd0636f31962664fa5eb72ad8e1965fa9f2b4be1e4d5574eca1938a094e4bd4157996524eebf1336d92f55b1e370510723ed75d8a0c9d6e46ca0a373b26a36d35a0c7d7e17f351358fd058b0b)
(k 8 13 0xa8c9d235b956bd103939518d8bd91afc83a624dcbf918bd8d93749d1ba3a9c4d52748df643c3eea323538a3cbc1b713a8c9cadcae82bb18e2f55a41c509e477a7436e82af5d89d36e5642d0793897b1c79afc63a9e3653c5fab3370bf569774918e77cc64733091afe1641c5790f3cd7e83a6487a9d4113f87d3ea24c55d17a95a4e8dd046595f4f29e8e44d234ae66b110b54531938a4beca49634f16e5dccca49622fcbbb593f2fefea1a9e464ac87d2465d46373d))))))
(br 146
(k 7 10 0x1df132e297a470f177031319488181b6cb8a262668298886dc5414c502f31b62dd5114298acdaa2dcb31ae2edb7291035f89362d05021e75923f4d4a5511b7415293120479973030c30d2929d92681acd330b2063570aa4847e176902d5d9e50242d71a090f40c2edde2ee070b508315a494a1749252a6d7662c9)
(br 140
(k 8 12 0x103206bca6463a1681a9c30a0b410c74ae0a3bd2b6accc8190f3cc326070b1e685c8e9e1a491a16815395320b6520f2999e645660643dc244cc9948a0927294f479cce0a2c2ef2cc414b1332a55f9374cd924dd8b0385d7485ab241e821038119281d054a25341256c9be96129c3cea341a6e14639923cd052535d3e8b716e34b845b9c45bac516384ab5390718e83c1666952a2998cb2fca0ccde647d337085fc7d339189baec9b9418f9379dafe170d)
(br 134
(k 7 11 0x31d0b17e4edb64ec5594a50562bf8589daecc732dc31f10b9990b51e6e42c63984739dc6c5d8b15b8b72c53e2dd59859052a3596d89f2ed0b19663cedc3272024ed6256d4a35c58afc4994ad3799473cd3b6d8b72eca0a76c770cac54465dad3251d1f53882acb515269e51c5b976f31ae5fc2e8259482d2479d848fd066723)
(br 148
(k 8 18 0x2fc87aa634d2f8fc048792735cee4bcd7ab88f1575da9e3e2ec5dadd4227a5cb5d270b16e14ab787a4e43d7f0512a9d941628a75c893c7d7e23f4129d770721643d3b399079390f42d762ecbf10f858695b9f41956e9917e8b216a76da7ca4a2698887d2430a4c5da84545265c4b16d893315aa43e2628c5ba8462976938590b83830adcb92fe0a7da790b16270d748790f499434f458b70a1a9b24509ab1346c5bc15f62dd070815dc2c409430553849c4c5da470516e50d770b41e66ef077ab8ef9d8ef498d72ed42524f321679a2ca4a64a73ee1e1b69721e73203278d87726e26b320243dde6285bb84c4cecf34590f4c9832e3533dc5097191c14879ef1321e45c069e44c69c1e822ec5097659b545db25f6416672b070c7e0225d271565b97723828d71b71f2024fc9e0e2dd0725e55c142de0edb0fba9b2626c7)
(k 8 12 0x5752b2162eca9c2c85e6502267072070bae8bb2770b4ac9caea82a8897bed415da161929319263a8431ee2af256cb99c4c81932544950bf85d269e2dc95aedf62eca12634729e9d9965097f2eccba4cf54e17673262a4b1ca4996bf99c8c5257e958a7cf44aeba4bccd8e31cbf1cd2759c6c4ee3631e4e5265e49c9da2cc08c2994ccfb25f4f9586dcbc8198f2727e6dc6c17f0b8189fafc115c2bb14ec56d98f1f24e70a372ba0885c9ca9a5f1b9e8b13846da17412a6a3a5e23f5da0df4aba1f0525e2555d8f94195d366301)))))))))
(br 168
(br 84
(br 140
(k 7 11 0x4cd4116a4354a46d348689395d745dc949d9264ee0e48d2581b6c868bf34d322dc954682ae06bf21ad31b65faed4b0b276a08b7918b58589929c8387785ad49fd069a43d031630b9e90f42e4ad50ef528bb3ea62489734fc2757e36d8f032822eeb3571415d92779ac73b32c621e69918242c8d48d64998455d95b410e248dc7021595f92231d7631d5b374becb05)
(br 146
(br 133
(k 8 13 0x43cef0efb98b929e9e3bd3644d94779ae4be1f571ab4909b6b8d516ed7ab89f21ea52cad734c6b96ed5a49dc6b90d24f495f89f6090f295771f2b24f899cdd4a5fd536d883558f35c8713557660c0c5994f5b8d370a0a53c4fa073d46a849b93751f121853246e8227cbb112ab7090d1b71b1ae5dcdc7baacfa504931123d23e8da6f7505970d754a4ccb2b4a3d1c29ba8238a7b752929a9b57246cab17e53dcc9ba374f236aaa6e62bd)
(k 8 13 0x51c63c0c5797658d0387cbcaca1e55cac922c735e0723099a09f68d9478686acbe1ee1052aec5dcbc6ba6e53c8e06db26aaca3632e6e538c0a9f3f8f8f75d93553666156bd32c57c7c7baecc58989d4c4629b74d0bdae9b6a48d59fd1c9bcbc2bd7662d4e1e4dc4e94e992e4bdaf44e912cb0bf9bb149b97abb2473381bcc87a1a5ce6e3ce3626ebf2063565e93a0c498a54cc3c6a8af52a458a48d2f1375fbcc5594e9199852c3c9118e9f9e848824a11499795e49942e11c25088948dc450e1e244a19b8a193d64a9a96604a59f8db2f4a193d057705))
(br 134
(k 8 12 0x27e4de6611628d6af39d93b4fe171f0d5858bb82c9c2953327eb579cac4154e354e14c8d742d6a2fcb9cdc6ad8667231e6828a3d966617f0516af31aed59d8799ab3b27f478f8d593965384c3af22cabf998c7a7c1493933b9ac22ee9ed591d24809e649d1f17ad291fba8e136dad3213ee13542266f231e66ac7cbcc6d4e3dd1b1622fe3e5ec2cbcad6f35a8e892b79a448fa0ee11ee8f8512a91f5aa94d09c2b999881b5cc48f34cee64ba8f1f44c8597642d054fa8f2728e7bcae9f350a5859c23ccb510b5e9332ad4770cd4b5afa498bb708b99ab563e51d5520b0117ad723e9a9355fbce361549abcc70976d5959550bd85a942a8db3527e79ad435e0677b564741)
(k 8 12 0x15516a62af470d3452aa62bb1f9b83bc7d564bc639971326f2315f6393355c7dc214f230c7819471f6d89faf42f66e55a648fdc6173523e5b50b276e15a91f628c5a68bd49cb5316aa2f5a92179525e93a4629ec78fb866a47d2b2375517e6d8b785cd54b412e22f56a9a8bf36c8dc2d4b3d14f2df0f52c5e94f639df33918bb4ce261630332c4faa6bd9385ea072713f24e8ba78ab7d92f999035ad4d50d4f2317e639274ed068793b4bd224bd5b1b9e86dcdc5bb1c81cbc508c72de2636e172713f5f9376392f4fd06798c756c6e820c4bd262658c781c4c32d4e4bd3f5f85ecbd8f2312232c624f4ad5e937a4c6e6b05))))
(br 78
(br 134
(k 8 15 0x14b4d0a581d049394a4c96583ca45c56259493c1e5247d27a691ba0cec49cea133273bc99c1d6e2aa8dafc22d7f0724f0358c445c8bf9284fd3448995622dcb50fb254c88f93e3bafc94a3ed316e87b2c94aecea27c4f9625c88b65c0c3b996731969717ebb52bcc2287b4c8bf32d62444a124eb1d485091499a4eb1246999233043ea8479229414cca13a9334051a41c0871264889768915d3ea6645ac54a4cca3a34b8a949924693a66b14892724e91aec87a4f29acc14498531dd075c927294b120a52b5d764fcaac9ca09252ae6e93c0c81a4f492528da4f3b1436d889559631f5f855a527516e5ca3445a9449e2249e3eb16988291492a35830b1076991f4ac83ccd8e14f276589ba9c5d899a3c9d2b14a63cce9a0eb2714ea7c8c9dc7e9236c3a94a3be67652978526683d56520658fd950529e83d5682e1)
(br 146
(br 164
(k 6 10 0x2a72910f64bec316463265f030f21654a059649f5813090f4bc2cb266235427c12c91dea548822e5491605430521ea5a4e2acb7304bf778ef4f860ca511598b95bc98d4e070b)
(k 8 12 0x264819f6c90a581bcc5cdb677a070b1de6d9598193d5cd2665c143b84fae47d649276984cc158e3cd97110a1236523bc54d4305ac8db88830c1418d6485c4532264916a9b463a0643c52c0db624d038590b3059211adb14246ca4aca643085b884e22ed22d5369032e442f0240d726125e85b041d60a42e522bcc76a8fb42c77c0d92a122e14779f64150bc08fb42c82c6d2e36cf3252ef1112860a79cfc779f62fe17335d84cb6c62bccc90d588863b254241582451116d871445aa6d09f799116d92342c9fc44a1648879aebb15597abc63acdaa3181dc43265223edb14ab31b71118b13799531aa99c446d99243dab2f8182cc45a9192911aa509334c922206993ee049b8bb878cb4464f592064bd222ecb388a960a222d520ac97d91147ca12cc50a222ee3edb26ea98d55d8bf6496f60c0e175d))
(br 140
(k 7 12 0xc9177a92638d6643e923851415670a450efcc93320741c29649f9664bdde2458f7129e24498d966653a5430a82504b52c96b44481d06e240d2b4d093a94b34ade640cf38891f13349bbcb30c99b92b03858bb0f35fa6693c0c93acc4995eef2225bb1e0b5d13b324d51ab117789bac45faac1bd7ea5314d581879e051159864c158f3d)
(br 148
(k 8 16 0x2cac93844dc935b966d516a4f9668890f89bcc4edaa47d119f93b54e4e356363553f1e68b12664a56562cac90af64b55de32488cfd274f91b25d272ed8f07256888c7256a9c3c9fc1c63c6daa4fd5316f2b31d92fb17e2ecc96a8b14a893528db4f8c111164a54a5b5449a95de5245aa4ca159c2c43d3b49e9e7da6624f4fbe8509767d4c559b29a943c88d8499d26ba1ab4f4cd41061504fa98ab365149b2df450907c28a1b090ba4d75b63bd492628895f3f4f91329255196b2cc487d6493a956644d4929655236939f5312235963c145ce164ed0529255e6f0b1c293a37076d893c1d8e4ec9da2c88a0e9914285a9ca5a1efb06b9dcbf8590b83ccdde4ecf314b071c2fb95d5489a1e41d1121e85e14b223eb992b7dc3c89a4f0728f111b659c2eba116385f70f4445b67e93a670712688c2d2b4d)
(br 136
(k 8 16 0x2c4938e19ec14489925cd54828a527b052ce640d583cf425ddeb11aa41d4abb959431c2a3d8422cab5520659a944c962b50a7a7d7658a16d5939034147da9f3d28277857cfad52960e27df65060abb11b77c2e5e354b336c41daa5e60ac799879962b513e858ab63b548da963f5d0ef1df3d9592b27aef132b59034169ebf20ac7918d527f4d2173d8f9032167dd547d9df3d27b05978c72072f47e677110b2c56a2670b2df035290b3ec819b477a067d6a8e11b7952568f8db2c56b7516695a945d863a44ea244f2d59e94f264a39772346c63cce0a5bcfb46ca5c8c5dcac80a1727aad24439561c4cb3e8c77090b32d622dcb14bd1b0b73ec9c5dc7d33648bb1636526629e4f5d8287dcbc45a172718f23aa882b1c5da4e8fa66c932e9a95)
(k 7 13 0x3849789964d554d1c248d1b52cf4629752969a9e9273848da96ab41087c0c6dd764e2fd3318ea724c6da5ea12f73b32c2fcc9489c252d26464ed3325eb32924bb1e362fd0f0a72c6072320699c4cab9962c4cb2ce6493a0687855c0e469521ea7d266231c81cbc81aa64debb27276609664dd2763c6e8305))))))
(br 72
(br 140
(k 8 13 0xb56d431d6a62d3464c945d9622cd8b05061d3477c1562154b1888b113242d6a3cd8b4d4945d96262c16e214adb10352c446296305c29648183290fa9c0c88acd2b798c9444648cb652d4819df2585862ac488b244dd6262c146240cc51e7110ef52c2c8898a31d27052cd74649761df3758849c14ea40d8a929b444488a3e658db446ca7526e2ec6f9d95e49c156236c991e634ccb58932755a8c332c1457e658a428de42885de96228295488ab242e9ab512654de6828bb4ce175d52c34858c720e65ac62230cdb48c88c2d4a40d4d649071565398f03193111dc63abe0a95)
(br 146
(k 8 12 0x1ef0d1738f956a9c0c3061ae11568989f3861f2f24e8786a986bb29e0630c1d592bb29df711266879ee2ad1b7d8bb13e265de2858e2657ec30832a9a5b88c7a4b26072305f9865c9dc5ca2e1a2bc9195ec524c57aec61a9e062245aaeca74f8f731566f312f638c377847c0c77abc1dc8f81a94819e649acd8a54cf314a629ab3d1de9fccc6393f47538579039a8b327e92c90eac10ef61a84379032ce6ea55dc148f8bf3b8c930455aec3b947a5b0cbf778a9973354353e49c4ce9ea10c35290f649dc8794a93598770d552aec9bb0c6b897afd8655ae45593e2fee217f37ae8bf54e92c90ea64b06070b)
(br 134
(br 164
(k 7 9 0x4ec9ba5c51e6a5cd4f9ddbc414d59de049b90bbe865a96cb5d186305c24ee0e42ca3cd69e27f0b21681cd57f1f1ae417023bcc716285afe062fd0f35cc7a58d74fcc743d77230a59d93b5f5aa5f4d5555c23bcafd54afd1e6b27)
(br 166
(k 7 12 0x12724e91a9c6d996509626accc99a4e9593791b0c4a8ca29daa3d123538a3c9d861b73329c8fa4ec3d29546d8b9c7d23b590749d863046dae4d5256b126666234b11e647d6275254d5bcdd48792b7b86dcd60e2fe16b513b4fd1127f0b8f8a59582c577051aea3c2e4f5d)
(k 8 12 0xd530cf351c5f9de404d7538c75d8efa1c8c354b14f9056192320abb406863550530e8f2728e6b90115b61aec5a84b266aa3be8eb1939011ae77ac63641c589e63bdaab520e952963f3b16230f07618f3ae8f3a7cac42d6236d6a4a8d72fc9396bb520f855291f46daa41e0a35d07b2ccc49d7e5c5866584cca6bf32cb892788b0caa2168fb0ccb12761aedaa585ab28d1124e58e3e554c332c4ba51035f976658ef20e65619b46b996b8a577558832a4ee15958214e8d09909eb13edd442d626d0b129cdad52de93826ac4f333ac3369d453881c2cea6a88d2891f356b223475889557224c49b6c7991f6da946da6449db685ac47ba364ee4e47d2718b548fa3630d0b93c456b35)))
(br 130
(k 7 12 0xb130d1b09f588c718ec35dc9c40cbf2cd6218ec35dcbc6d91353d8f3326640c879435d9385517e2c4a79b8bb639b42fe6e3bea65598e591de4cd7e63d26464ed2718653acc49b1e373d16f479335598e54d0b0ef5729f0320263c464e4ccc78986d34a2c4da4d37a31207570bb81cec29e6f4926e9391883dbc4ac9c9d98f5d8dcd414e628bf58c0c649aa7724e46878fb4ce2731)
(br 128
(k 7 14 0x6381d4cad4285c2950c34ad342d58f551115f861c7d1342d1113e6dd8470a4689d4d1e2cc8590bacb0c61b84818998fb6e6e27c8736c26622c36390b1825ac7c81c8d5735312468b55353331063b856aaa9119a9a561491cd46d92b9ad254b3d)
(k 8 14 0x11f2c47d94e47cad1b4c2324c720e63ab51240d0f42d62d52be2bf2f779339592f46d66a5127d291bba8a73ef0a41ec227d0b20edb0e2b3188b341c6abec979670ba4ad4528a7308fb13f1f1870b4489dc0c439870b21efb58a548d91b4ae9240cc90ef8f8ad18d744cd4bc694bae923bad25aa1e6bb25d4b03142daa709635d20e3bd6248e17495a8bb25e8fd7491a1f491865952cf4938c74ce564ec97ccee2a39474cd2b12b3e8db99986bb17653e669329e06224a72ede649d7124e8fdcc5fa3e89da45265e93d2e162c54724ca718651d338f8c795aedf735103918a4b0d0f18611e43b0e4f0710797a46fb5d8b925efb11f075888397ec317eb52649ea87232272715d7795d5992b1b85d544ad235a92b49eba4aca52c92740c99a4f1f9a907186ab31d2b4d))))))
(br 96
(br 146
(k 7 11 0x5ec0c29e06c304faf48fa4c4fbee2627e1a2a6ef48d2f87b842ae0636c5d912a19489f7089f2844fc0d1a26f7114f29112e11465390f4d9f494cc57b0b0ea51cd743d2636d0d24f951deb29334dd7b5944810ae3810c736d6543050fb235c240c4daf438a8481a36b29891f10f94bec5bc2cfac9)
(br 140
(k 6 8 0x199614b2ab295302cc8c9c2cf45ab0a4152b4d0247654a9f56246c34869296490b4686d254aca360b5d)
(k 8 14 0xbd2ba5ed348dcf48fa4642cab116c99892342cab2273124e8fe54fa20ec324e8d1e6bd23f65accd450903202c71649baf6464ccc71aebd8d85db849baf66a35d331625388f2f6172729f0f26713988a9a6f270dbb69c31ba0c1450a8631efa5b50f0a120e0441d4246d670a6056db88b6a849fcc4859552a6149faa64fd533091ba0db44aacb3130b595e84999564c1c70c4c6543ed952a5ac2c1062644d4fb6ab305ae9051de95c4cb69c3071b70faa91b49c8fc4d052c64fa3e3dd334997b0b9a8fb0c97dc3c3296a47d2a9ac2e9b29162234a15360a28479ccc93d742ad5430caa952d54908242d6b4d0bd5a905234ab41b684a4ca5d43293f9d594bd9aa248d13329e6a596525550ba4a55c22c4e1171bea82a68f342d7ab52167090b3869a36e52951038590348cb8c2c7bbcd7a4ad4770cd4fa1299aa35730d)))
(br 140
(k 7 11 0x991c483a165925e2c61687a23711b6952e248c7795559888ef42c9f5893f1654b3d129264da2830bb8c943cc821b671529111570b58d748589da25aa4ec5585b290f34cd042c8ea1c482b1b6879a168913e7130a6149bea56d6a8d55b69ab12225056d448e2753e855222890829924e7b9273dc82b1ac90b1124cc442ed1241cf7b88b2444db3a9c4ceab210d7ba68f3aeac54b0d)
(br 146
(k 8 14 0x1271265ad5951c79cd4799425bca5ee36d4748ddf0d1417b8af35c9f4bde71325e36c9baa6bd27e9f14ab3798d5385df0f1562adde6d8ef36cea11e45926751164f9f57249d0f1aa88d5c0e687528613e89f98af45193f1f388bf2f49b1ae46e3e7517af708377a4d321ae7317a599845ea3e526b66bd2c4f94647936bb26a8f89f4bd7b273c8bd0756b96311e5326f875c6e6771aa355ae5da6c498bd24e9249e1a4dd1b77d3c5ecf54217ebd29687bbc14daa5594152e04898ef5d8bd2ae8e3bd2f879f46dd65130b25e28ebd44d1b948b731c97a4c7798e8929e2231e46fb)
(br 134
(br 172
(k 6 9 0x42cbcc8c9595f93c448590b266bb29257410db9d94b959474ec89d364e42ca3c9d4b918c9e1c9fd747bd3e53852269f91f9da5649d0b4ae9b752469588fc2e4f35)
(br 92
(k 6 10 0x4f92642cee959f47b9e41aabb3e8f31112e24ca73e89b24cf2a50775589f1dd0649d163dd362b6d52ad26750755f9ee3bd2699)
(br 62
(k 8 14 0x12323f71246d521649e474d2be47d274aeea49daa12d1bdac443092642d27c290bdaca4daa564a523c2d04939ee52d27d48ef52cd449d4f5e895af6829497d136d5256bd1ae511de4f9d622694589d491a56bd136d5c089b53c6595e5eca6da27c4dbbcdb529c46ab06b4a9e808d54447a3dd0b21680e1ca64cd2946c79c3ee247d3b1272913f0bad9112c52aa11e68d92b48f0a4adaa47c9311385af428b5493ac43997693a02a59a93335d274acbca164adad9a927c6927c2ea4be8db3a8ab5e9ab810e693a962249c9b116f31e6f71e61ddaf0b94a246d849c2c85a7d7a2ec808a194c2d4a74449c442eca642daeadca499dc5aa79)
(k 8 13 0x1af3f132445135d0db958d79193727688c7c79cac85c8c9f4b0873888720cf248d0b20f2944aec5891f4cc3c89ee22dcef43ca647d0fad8ef559cc30d42285321dce2972165f9b62fcef404a62f427d7b0b246d5216db6b90b4451320361adc9c61eaa48d55b887344c85c7cb5c8e821b71f0bf85c9c49e1723a683b92650a24790ee658388c5123c942752f44c8f7508a23dd07588b4188f25091f3dc18a24e258a96536d24618425ed6522c523a093347c9995628c97389d49d91f2ae7e42c9399a2485a66791ab4930a2c5233890b509713cd34445b58f8f39187bac65741208d73bc659d4a115e4d93f49d0e478774b9c493a8242cf394a24b88449c65249d2b889e54b81))))
(br 148
(k 8 12 0x11346c9fa1e89bcc2ce1e53d1b708a3c3e22fb1aa4ed491433f46db646c9522c9f958d53858f071428f83da489f9f87714b1f44c50acb49163315e893285670b26e4cd07b891117e5ec2d07a48a4b6cc709f44cb5cc616bdae90f4ec70bee575523e3de2624edb2aac724e9f839274fc6ba549ba62bd17a5facc2964e5ca7e173517a2a69fbecf38791f3ee2236c639b6591b75d2226da5493cd60e17b5323e59d745dcfc98cd6174d)
(k 8 14 0x2772b10f270a79da8f1f2375553458a3f3d11b97853c6e7651d49939499991b2369fcbc5cc9eaa46c9f97b1f2bb2f1b7339e855c7d3349e9a46c5e93ea523e899f46d93eb99ac2c2bca78d95646db635d1649cab4f966f317614f5dcfc6dd2e3e62c6ad745dd545ccfd0f978f34ac6ad546ad748fd364e1aa49b1c63a5667071564985ccbd0f07d4f8ef55cfd76654439f487d65624fd23538bd31e66fb2369d98546c5bb1e4e52d5f9990b47c9fb2a31eb31123693b86829889fc9c3867f2f17a8dd0491cc6aa25479c4c0c2c72adc31f2de89c8c708a592f52cf24fd32e163863a5ee113ea5a993347d571126224ebd9baa655c2e6a44442d12bd2575917a6391b508c73cb853126e8da561c5664fa967b01)))))))))
(br 174
(br 96
(br 140
(k 8 14 0x44c7babc5790752eca852568d895c5e9641d0b99a4ccb18a99c0c5962e594caa54c54965226285126c5a090b38481aae0c67af39aa049989321576316564cc4fc0c4ea4c949262ca148a09318a545392f49a1432a44a22ac1645b5913ee113e49a45030513e2dcb296a9abdd2627b051ef0d578ef5f485a2f671de8b8188b434aca6b0b8fac48ba1641d86126b76b88fdac829351324e436664cc7da5ea44aa0b8d0935796e217994b3dc61c7d3e24cf30b38bbdc70c35039590542c85cd52242c58a54595e73556a349aaae4a895ca493cf4b2927338295727c4156e932971f8593756c4ac7c5593b33819654a48d926819ae79cd44993627cbe566cebea145ba560ec9)
(br 146
(k 8 14 0x452048589182d3446cd45f6e22a6b8c2cfabd10bd48dec2cfac917a4fd7224d1b29713c08e18692b3250544d3f4cd1b7d8b722e4fb85ee46c2f66f332c69d9177087baec46b5f034b85ca49b8c51df4730c77bee9627463a6f3d179a9d1e4e2bc95a8efb49ca597af78b9474cca3bdc8bbee264d46ba6ea9ccca9c9c6d97f948ef9b8efa9d2e1630c62a7adb2c7171569a91a2ac6ba75930b81d648ba0652d031ef7327681a3ebf17a9b85cc45f61645d0227d1b4350b7081574bbec2d9224d1b2528dc2d7b49)
(br 134
(k 8 13 0x45c65aca51c5bcde0a55ee64ed57aa965afcccab8b7556764168f272aa5a93b1e6409572a49cb52ca41c090b3cc8d3e9052d5723bdc34b2fa2dd7db29611565be0493db4b98296b3f2362de563cd4716f3f1af4b948f335294a357d236958f352e5305429372e495a528d0fa36cf330d724adc28523e958a93e996ca45d374ac4ed5f99ca6aa4cc114d23eac56b4128e4cd0b70a826952734a70a549fd94839635594d2446a561a6522568bccca3c9e0a3cc49d62656527d23e91252e14a91747c34ca56b4d)
(br 148
(br 137
(k 6 10 0x26eb51c3550bb16a9f5e9968f8bd36d43271b679c6c8b85dade0a35e1733147829573edc235c9f8589ad3de74b)
(k 8 12 0xa327c9d93e27d0b571b7491863cd3e6da8430d3ea9a66bd2c6959ae0fa852559257cc336e0231cbd1b69ae5463a5657d2720e0431e022ae0f6d2e60a31c31d56c97dc6c3bd9227e4e0ff2b15e8328e4aa7c49b26962bca79f8c92844ad0b650ee4f97ab51c2256e1a489f98a54988e1be942234955bd54a7cd5ee384c935c5391262cfccba6b3383c5c49cf327edb8085eb6c8db260e50477d2e2f1f2ca9a88bb2501166d78d834d244fc7c6da848296e5ce6abd939653845e8c94289f29e0a2f56a9aaac4ecef82a6b6110ac59f850a7635cbba4949a6dcc2d693411428b8b55ecdc6bd7e6617a9d97f373035b26a5e93b215df4f165ca9653170270cf53132622f954a8935a995b298b491174fc7e970b))
(k 7 13 0x8dcec9397f0b19285cf422e2631cab8f89faf49fc4d1f85cd455d3b27f0b938c72ac4eae4858c793a675913ba596b3254793d862e4ed4728f71266a3a5e31ce19dda48b8af9dd863644c9e869244e15b4b9938f342c62972a78dd844cca7dc91345c625eda493a2f599a89592b99c4c99a6e62d53a59359fc5c4f97f8b9379985bcde1644d0ba3c9c49e8e45ec62c656798b16bc6e8305)))))
(br 84
(br 140
(k 7 11 0x24caf4cd3d5bc5ca08bf4093546917589352bc58d958a3dd1bad90d8f91743666f316e5946297741428d34d4bb3152636c9a9639fafcbb8fc2cb29595953dc08b290749a06e2315624cc5bcac276669faee8305)
(br 134
(k 7 11 0xd541442f025090f70d6482885a07025092b708f7216b1ac895c16022e73349ec34d0cb3ccd799869c2c85a8eb2ccc80962405c26acee365963e5649fb864a385011c31793d2434cd722f139991735cf31e73722e79cee363dc80cfcd9abea1cce561e6d51655fc2e3f41)
(br 146
(k 8 12 0x42c4dd7a8b9179d93f8290ba6a0445d4a55e0a4f57a4cc46c150b4893f4cc8bbdc85c6d0242d437114a42d3540b1229505b8e44959de3ee9651e4e24f0589870d2c7bc9e2e30327143c094270d2c6daa733858f742c859429d3033d87d64ac90b0f6bd21f4d20a62b550220a912165292281c890f45cbec2c95a2e8791b85d9485e348bcf5c34927e4f8f7899174be1e52435e3635e67650f34c97ac516e355329d8591726df731)
(k 8 12 0x11f5f57a7085ea06caa6c2c6d90b8fa573b13f8f8d727ebf8d93116f2718e4988f2fd6b1b7089ba771b16d9dc7db613f98c6c98c9c46e631f85d0410a95b6e7617ebd49e173d26695889adc3b97b0b9389bbcc9bb6e3f3527e18ebb9ba5e4de5641c5febf2b52c99cfe2e41cf34054727f0b938a1ccd6320e5f93f9da4f010c78098b2b25ef38d9012922af2b99a7f1712287a5641cc78096b4bc53a033ba49014ae831b2367088327e8231e025beb3279e92712745d6245ee22edc36922e8d927c7963b9aae4991b5794b65d048bd666b05))))
(br 90
(br 140
(k 8 14 0x4cc8693b0b1e69ac7c9a98f3d10f2de164fe0e6551138911606c236e821870b98ca46391740cfa314c34a887ca44542849a067d1269d062818f343cc2c0a54499565acb231d2a02b29ca88a853487d274e216481d3449cd424884858b522e11312285a9a929113a0e54cadb4daa564eb84498c385cc4c21114ed0434ca41076a5052916eb4a99c240cf3a0a63651c24465395c094d38531b490d0d70b47cacb152299302435124c89d388db30c6da2381a09c222e70cf481a175909f799650d2173548a944a8a0e545a2248f22a6a4fd0d3534d217312233514b3d21a3869a27e6a9e8c73221edb1b70d12687c0c22961a68f72ee629aa54c244503b483cd17031e70f434818bf458bb87c2d22b1)
(br 128
(k 8 12 0x41d1f09230adc2a7314a893ca4fa565424f512bd181ac8610c2b79893148a649a9694a5353e91f49eb226b9927655927a9e0495da66225522b1081d049fca53d5889bb035921a914c91f2db1b5ebcc948bd2466a41ca9cfc4fe5231c919ac9e2231cb717a9fd06260c22dc9f95ca5318793f1865994f51d8f2915617ec7a3927411233d8db84709495044c57f034fd622cc914c91f4448dcc45f871988bfb592658d6f295e8b127c9393f94af66b0b)
(br 134
(k 8 11 0x47c85b549f912a510b88da4888914451359058cef2a5c879a44b15289994793ac5aa24493ac6b3491e63ce2242d32444c227f11bc8a7cfd371eea3c9cb9ac3332672b58d3442cafbccd71df139990b51e364ed4317ed317f0b8f9434ccb795d0427da64ad6e1954b4fc5fccca4a669b14a0673265469116a5c0adde643d3313fc0adc9fa669b13e50c9e0e24f3b111a49579d949a0d2c479765fccc5f93e5dcfe1729)
(br 148
(br 192
(k 7 13 0x1271369f9670f44c9596653cb31c25bcae2e45c53ebee13ce26f70b75e8b70bd5093d709634b4fc61c9e2e54cbd1478bd2c70cfd338889f17b4789bec24c70936bd4ae1e22e95b4c44add5f3167e45e665253b4fcc72f64f071ae2dcee34c93a7ebb266a5b5db61af1717f3f4f94f2ec7bafc93a7c5b9573f5e87144498a647b93e9fa85670b)
(br 204
(k 8 12 0x6105585adb556346d9ee7d8932f616b11f61a6161a44529465b5444af462155421f71717a8fc2d637114aca90742cc4e5485d671a49418cf6e31109e428b3254c20c5423ecb9c4c3ec3c24edb0717b0b2c8f74fc8bd2c41d5e4fd0b5ee3c8b9179593787d9451dee4dd4783a1757d48bd284b10ae4e9a44a933838bd7da166110a4a8671a42c9bc3c85ccc8ba174baab8423f0f4fd3a35c9faf52a429332925ec3d3243c9d22eb17d91742def31)
(br 216
(k 8 13 0x106b124e9fc44a5c4c87895b5479b2cbd8bbdc9d97a36ca4a66222757d1c4caa666245cbd708bd36e8227cbd58c2c8d8fa43e224fd27a08852747b9c44fae5c3071865e89d2e4717091744562fb22e5b8bf16270a55e624e87d854117a4eb860e654b117b411b6e11b63e8d74a90f4ccc6161a487b84b17d9845393a2dc428e30b988f3b090710a528bb5ec2e823dca72741e90f42f522c9f5c2282a5449174446d97b0b1858bbdc5ebed6249)
(k 8 12 0xbb1f4a52167b93a29c353150ae1217311ee85d044e842a164eea5c242e6245d0742e827117a8590b3dd7642cb75385b9a53aa11ee4a8bd7d93185ac44d8a3b86264ad4f1a70f8b97d43d1321eb321e32e26889c295798db32b1113f6da2e49d2a49d7b610d56d97b4121e31d264eb860e2dc708e187d1c889c28313f87966bb0b77093bb0cadf643c418b76b9634fd76db17661555a09c246e62bd1c22ee62951ae878bba0ace1661))))
(br 146
(k 7 14 0x43c53d1c87917538779e6a54ecf452d357d9e71f4cc938a74cec669916a99032cd1e558ef4ec2cc488954e22216916a8276169128499c453242cc0a857b6913a8591742e1e2249d10bb8e6444ec569888551b4bd508fb4d481bcc6a9868b8d39ac2d22594913153d70d64be9722f4a55090b29485a7ad548863c5ca3c6dc34910b4c861c693314e29e3699c2c4cbdeca42d8a2168bb5485a653b31)
(k 8 13 0x13b13b2b2062e60f2713f4e8bd5063617e9d1631b237419791b9a91b43c478c38d1aa9fd945f96e9d0d74d89d5f8d743e9eb198c2c69a963ecacc2e7e41e4e1de85cfc61d2c79c9e9a25efb1de9f97b0b988bb57c9fc2c9fbce8250cbccfd279ac7c9fa1e2ee563be4e31c81c9e9a42cfb1f6b19a90332a83984acda581a0d1c98a869aabe5353b3036917f4b177418392757d4b302b1d05e6525318591f7dccc5545fd64aaabc5dd8e5e384bb2c6562c66216e9d2c481a172f1b65ec7c6a9725ecc61e10bb1cbc4397658cac7da173121f1f9f8499e65d9632b21657e1f3121669c7e963cd0722e95a175f256fb998b147c4e94e58bec8797a246aaa0c2c5ebce373d))))))
(br 146
(br 152
(k 6 9 0x87b1485b247dadc81aa62de162caf321f0b3b8b7324cb73117878a4adcc91ae6daee1654d0b81d3c798ef8884fb6c77adcab26e27ddec985afc79a221aeb79490b6a8f342d929b)
(br 80
(k 6 7 0x5a424c4464a4420b89a48813546aa36538120a4450364ae45d9e62048d5b8b7558ef31cb36a8f342d9359)
(br 72
(k 7 11 0x14728eab0c582b545d97f0b2328b8bf52c85ccd27acbcc5668e4165e4cde63245f98a868bb59d6477c645f9562ed934985e4485a0a415761930b20a85c3c85cceb226ef34bc9ec5d0b8cdc4599336a8c72ed5643de63bc8b1dfbd2e59311)
(k 8 14 0x5ba94d51aa3e94b990bf8d97399e0481a662fcd521e19cc933c0d64cc8c7c0c648ba164ceb22360a1f53b6ada4388c22ddaa4c90b1de616489f252991aa42d7e49d766917e939f702082b727a59b2cbb062bf1765f90355b245bb0242ed224a242edaa5f9c45f96e64a654a3545df1499dc4b88f32ec63b124f812666a971ccad27110b18b02b4a242fc6231d0bc0ad299ac8b717e649474f433990d39f8bf93e0449d92495cc4462a1640d43ac94342f3245d0520a7d22e99d66d21564ad275bc1421abf5596f0b24e2fcbb858bf52606db0a54ceb24ee524ed1f2075927f29a6bcc3ceb241517a4b57022dcb310d5bb2c8192f859e6bf31e2281))))
(br 140
(k 8 14 0x197110c7c0d046999263cc47b88185a3e3251a1848117e8d1c37dc2865bcc85b244a55643d7665b86ca8511132e525c67a1e6bf32c22e22c92491738488cf45b9c240d94a096e70e17024bd3311765d34b2cf6d217f0b23f4d192658bf2c9033d48a945052f8592b3cc6492b54f0254ed22fd235999941333a927e9999252cd21a45a324c73ee045f45fa070232c92a527e4fd0288d665241c9f16f1722eb31925bb1c9bc0e7b050ee3845bc158e266b765885cc4c0a04b12459295166828a50c34b49c5b95ec91ee8320a9114d98c3e2e3842bd6f05266f39589ea9af327e3867a3ce631717e5291e4bc2e06c5)
(br 134
(k 8 14 0xa3a6e2b6bb9392b45c4fcaf95da6670517614f473de4e44517998bf8fa9434a2258559588b770a54859c2468610cb3ed2cc0c9cc08af58cfc6598f33828b8cdd8527f0506232d6270e64a5899d2f2a4ad2782e04658e1d48532c9254a3dc79a574b1ef3b20a4ae2270cfc959e733b291132c0cac493996e1332d88cbc0869acc141c9c3654a870984529c3b126653e1799aaca451e563662debec72fe6642e521a4e117e5ca34858a3b866694c150a0c72fe665dcad29216818b92ede62fcbb5592b2edc2850d265b29032ec6b929e49248d9764165781217695291b22e79ccc38667292669fcaeab4116e2c3053861e35c52afe1642caacce2e3bc5fc2e3e28e2fe670513782e5458d9485a96361c39532b550b785a964f49)
(br 148
(br 204
(k 8 15 0x65adcb114288996b3162bf17e38a02988b7589c2191aa6597e54cf3196b32491118b3138432971aa6d8b7659925f8d559566611556d901292ef3e8ef7d94ebb14a4a870a949eb5485d94a7a2f55abbdc7090f6aa0a16e59b54950bf88a946db1477943053987bc5c6ac4464c2d05428e14c470c451f1df0b5dcfc7b8e1778f33be228f89f31e2618b0f1e71316e6dc2d3227a89bcc589c2f70a15bc2e2e3bc4f98a5fc2c509ef1747d4e21eb744c5b94227dc2588b764c5df74b0fb44e2e5cc3498a42c2e92203311e685b86ae41c851de83a5463c148ba9355508db8f8d5416232725e3bc2ddc3078b9053de2641d052e765888a11ae5facc6492f6b97edb142384a15dbbe1733)
(br 192
(k 8 14 0x8fc1d1324f010bba4c2c508c77ba3651cf389947888fb28493d060e52cb38589fbed1b13e79c4c99c4470a663263631e4f0716e4cdde59c2f8ad522e88a161638d112c9b090b2de7a0930ba49013ec89d2c3be17331e680c9d8a56d3747c41e6f4f1f683cf49b911a5d8470943490bb85cc5aa52c95992fb26f011378391b80d84998b18dd247d8f3939013898b314ae54649ae3152b83889bbe9657cfb1b71b17f0b9f865c4d0b9989e942db2ccef2264fb1e4f0520a143739ea9251d1f57e8241cef9d9010e17dc5d1f282afc2e7e66c8ba93732928fd04a4d7e4e41489d0477dcd5f9996b2e6a7c4d1f173598b76d94977c2e978526644d179b93fad9378f8fb267139593f2672bc28859f73f22e20e174b9e93d4def23ccbfc2e6365)
(br 48
(k 8 14 0x2e42fd333110f5b83bc3d4716257956c977887addb651c5797707176fb638c91de6b83bc3e56b745887976fb3cc3bc2d66d521642c7d2e592293951b77d235c242d3118e3bd765cb86ca20caf2ec85acdaa8505a458b3798c755880b1dc222d6249c85bbd9231d1a1dec9196e13cd0a2dccb20e85e5463966a1362b144477a236d25659b8487a17316ad5477a662eca73492731cef15e639df953e8ef2dca12c5415cc1442cef5b90b49c878db85e85420c54911755588ef32e2236e021ef1722f071b70b072938ef8583badec2a117665ac485c075242c2dcd236d0232d63952a877a16809a46da04b12c285963a93e8b1b691320ed52cc80a0ec732dc22dce1196b11e63ce9e2ecee2de56d51964ad0b6a8b77092b58d5434869c3d1342f52a4d966295)
(br 216
(k 8 13 0xe140453c2c879ee3547bc2e7e16f0ba4acc85897459493e90b4c84cc2e9641cc5355059f8c53863627f0b99b6c9ba26888c5324a4ade163160e2dcc97b8c92ddf71720a7d84aa0aaaadcb8b172e3cc4ee1e3ce96b731487a6ef62dd07404fbaf90727c64bddc32b2162ddaa828ab16ed5264c998864c3d1b16f3f8884591e1d11e3e955624fcc970bbc3ee2e1f6163163e3254921ecb0b264c451f4b93f216a727e639de7d3ec3ba23335d9051027d22e88a953120a58d6422b847a4049f1dec9224859c48598a811926589f188c73248a40b850a49)
(k 7 12 0x216691f4a6aca45f2b3107a6592b6a90b3bd0a32d4ae122e25566444e140865b85423ed634908d21669ca905214fa326da36e023566249c0eb54a510685708d524e8be5623a122e45d071770bb28fb4ad076a927526aa46e0b411b61f73b32c951c285c290132479a058a36ca58280ea96ab61)))))
(br 128
(k 7 11 0x3257516f9da364fe67055548792a4ae668fd341e6709145fa370a18f3316f2782899b6d272372b62870ccc30c9eab4126631d2b8d90f93cf44449d8bb85e552a36c95ced0b628e14446da1e8d1274adf6ab31)
(br 152
(k 6 9 0x3ed030875f96f0b17e42d92798d8b26ea850b387a3e99859c3dde43e16d510f40e7a324db17e93a145bb5617550ab85a663be3e95)
(k 8 16 0x2c28b30243e92ac90f979612c2a4d2e562ef692a75999c5c5bd962e681c5ec2604e1acc9c4093b70ae2589274bc6d98f3b32ec242cb127697b86931b0c515f9bccd2f8994b38257e57338b88b1aedb1aeb32665592b70b1e3636cbfc5d1b2af0b19681d1c85cce4f411de16f3b959031772b49e8e46c5f96f278590750c64c2e3e51c6dcac4bd8e95c1d0342c69bee6645c6393eaf9de34e1e2ce3631c8793ec97d8b72945fcfd1b40d172b1778286fa78b321e9fb2df72f095c162e32481d7e5f332365caea27d176a91752c7e7a46d0727a57e665dcac1867a5b6664ccb75d90385cbc50e0a8592b41e67272be858c7ba94a324bb3edab1fa094752c5890f528cb4a93b51eb685c9c5cc63a4f915e54982917528559c2c74accc6394a324c74ac7e9b11))))))))))
(br 90
(br 180
(br 146
(k 7 13 0x47cf327a8fc5c60b6c8198913385dc49ad652242d0d2b29dccd423de8245d0b98b547b89f355170d5acb130b4890b5088bbdc5c91f40ce250c2e82a52167ba3e45c5c62ed51865fb0230ee30b489031e64fc2e8242d4226ab28936ac2e62991e64de1611b858bb38d0485a854a45c418ea5d93f0b3eab2133b2c2e62bd1632c74b1a64ec9e164d54b8f85ba5f0b1aef33ee6711)
(br 134
(k 7 11 0x12b23e49d1f8593327e752762e27f1f2174728685cce234d1173551199a6e2642f68f1145e4f4910bda90b45e6e45d13216b6a9b95222d521785998f350e574118224d323cd413a9552ef4729648dc5613043a90352d045e94144666a58bd9391f81e8512224990e249d4744a9424d3236cc3264d588a4452d84c11938dd06f335)
(k 8 11 0xbd054a765968ee18d91b85cf485a564050b1e7479388da4f012925ec2e624ad272064c57640d4f4725624e0e49de67dccc4fe0e93c7c8d91f44cfa49d1f5294947c8dd552235cbf17f6598c2e6a54d4713a42d355d89d93a971f1074ed8e2f51355917b092ba9cce9b111ae8f91f798a73146aaee0e45dee24d11296abb5ca9aec6aa376314b9b9ab71858cb3149f95724d119aa5f0b27e2233f5590b9b93f63c7e9a2e29a91b58c1c5c66e8dc2c559375c5c26a91715ed52b337588d535cab52c0e7b19)))
(br 96
(k 8 13 0x2165ecf45e893d24bda686bccc99af6830d30b19171a09995c6b249d0fa48f742d7b2534ab09a527f415890b5e8fb42c34e140c4d3710d2708369a4e12c74a1a4e1c2d2449d3f8590b70ab245e62bd9e8255630f44c70a56f712b70bec27e93a7cb3a4a1a27c835ec2e9a2f4879ae99c2c8bbee4b290bd9e9370ab5897b0b9a94b2f499a4e5ed3480893d2563358693543c58cab9a9d454d2b9a9634fc8f935a9d2d27a69994d67ab18c83ae6485e148bdc48ba1f4920670cd443eb24f50ba090f98af64b75)
(br 146
(k 8 13 0x1c26d216bd1c9245129e9473eef33527f6524e2fe1642e8f551655c66a50885a4eb90b93a93aa521691888fb45c7ba6693c2d0f70d2445c87a23712a6ca444919ac646d8f348863af54242d338897943c9d91199d9485b15c35922eb28b8c2e2242cc5445322076523681b166a4dc8d8f2755ecc452a6242dc22f43a93a44c2c70cf47b9e631d8917217272934b4fc5ec0f0244c5da947ba7abd12662a655341)
(br 140
(k 8 14 0x4de16b12169123f1119399a364cd1bca8489c3652249892275176c53b9031c54b23e7bcfd4644d4120eb1206e1a98bb58c819e73329f1f88cd418ae10ea3ea1a1f66a4a92b4dc62b1103858d58f9c73247cf71b70f11185cfd274889bcc470a22bb1c298c7c9a932c53c84d2168fac4c554d346a8da4c7321c448d639921e911c27918e275c2445b123f991e5aa24599588c44e9b6e20ebb12061c62242c315890b98e648893785a44888ef44576799a8d50db8193b85ac5533d)
(br 134
(k 8 10 0x93de493ae28933248ac40f32727ea5c8ef252ee30117680848c452358d8430e0247cf758d6499a3e5c48ba4eb16a97d5e93f4dc42e772723f17ac88daa62464eb129693c066a47c58976554bb9d891a3c9c52d2748927ac8c35ccfc53e4ea583cc9ee73388d2448b425552327f1f23f33bc9274ad3a1f5992169fe0485a456226b1748ccac9c48d6265623792464c93388a769249c93a3e6a97b8123e95dc49fc46b34d)
(k 8 14 0x1c32746c46f6242d532328285cc499a7e4ce262070747e4e47d1379863c0cf323ec39190324f5324e8fcde173505fc6dc249de64dd272931b85cf49f848d1e4e958496068243cb897b0b12301988d5296ef29699b84356628da670b17147efa5c45ba17993a9b43c885c8f0247d1b528bb708c746e62bd14f43c81cfc879df4b918ef2de5635e6642c9fbbca5b863f499e9032ed0b176809c48f8eab91aa3a88b52a2434a9652ac45d8514491b5890b2ec85ac49918ec4b1a8e0fabb9f97344e6642d2b45e97992668090b18f01938a7a591f4ccbca03275d9e485898aee7e3cd7d57e4e41d171e727a5a466a4cce11b70b20670a4e4fc4ea4413492b640d5663af44ceca2ad6295176bc93f45e7a54cab58cd69b11))))))
(br 84
(br 96
(br 186
(k 8 12 0x15507ab0cd445d355897b4910b44c58c9c9998b179893345e6a4dd2b2169598b17a0c141f6460ab354f43ecc57b0114e407624ce824c4acccc93d060a29cb12173324e9ec5e6a1179eaf4a0b849ea3445e7a8142886a16b12168d4ac7432b5920b4147444cd50213b053146ba2e8ea57351e695588ab3cc4e96236cb729c5c5896e6f09399a2c3292a7d46c6413f032168eaac9aadd0213f0b36d1a4d4a5d9485a248fcf5c245c7ba17412164c67e5669656667652b3794f57b25)
(br 192
(k 8 13 0x34b4d4f449c821c32713b2bb485dc8d2b11a5ec9eb22f477a568bdc48594e628ab4ea048ba4e55a6eb19884fc5c9fcac6597a42c9c428ad70c6e830507a1871a405332165385958d05593693d17a80a7b5541440a62416b36542883a16ab157050ba694fab11b681628b111f8d14e6d2152b1d08eccc4491a5957a851968269495a6a930d23a23a819e91d36eb214e5da7b051b682b16831916e558b94744fa3aab2dd0242c9321699adc8593eab468850f78ea2420937accf57a6347d9b443512850efbc90bb2a7b5914dbcd25c325)
(k 8 15 0x11b22655d0b4ce2e1564cdc2ac973171c31b9e91742c79c6e821135d955a59ac145e93d8b9f645c894a8db6291b49e0a41d0b9a840d244aaaa82c5c82bec38d044a8954162e415f6a08f77a54c8b13d2ac5cfbd28db0ba22f3346c144798e95c68db45c55c148fa16e12b2b0af480a348598a8142c749991d55424e6705a6965556921c36523695c16825e4e123e8922fbd1a18be966b0d09ec15354091d59499cd5624d54f26b1710b33656b31916e55a664748bc2c42926db2dd0243d331eeab12699add1a6948fa169ea157b25)))
(br 146
(k 8 15 0x42c7b90f4ca74aca6a89105998bd87b1481a3a829055290b5ecf40c30bb2912414db9e959d290b4144762f3d2fb4918a47d3d1ed371a42cbb414316163ce0a4121a829f53a2745e9567dcf487b150a1351d10b26e3499933ac8a52a90f3ea749792f3de6642cf7ab9199f9655261ec52ea4eaca9aa245289d2e61e415179f85cc2e662f4a52e6373db8a0455a0a315597990517ec4ab2f32cad5c898d2ca44bcc62a7b0517e6ac2ee29122e1561645e7a5666615499d351a2049edc63a6057aa116e9ba365ae2618eb72f62e40cf75d8db21af38f8cb2f45dc14a5bed039e905628b1b5cc69494e8f734e1a35cd3b7aa74b2eaa98d74ec9c5e98a2e5e71b85d048f91b85824e16bd14e5dbcd0a42cf721733ba9332caa9c748f9ef41c697343c879560f57abf24e87a6c5ea0b4f629052dc85a0a992168d17699b553b31)
(br 140
(k 7 10 0x9fc2c4eaca595326756558c1485a2e42e6610298a74c582a1b591ee8f92fc890b23ab591fa7b16e232ec34d0f747d6262b7a2c5bd0aa15ea9333dc5ba3e5dc2c9a24531b2cd46d8cb8b92745e0a59517d098d21485a46b256485ccc5bc5c8e9c48ea0a91b89172dc82a2f7120b599883135482d95633d)
(br 134
(k 8 12 0x50a03374ac407420ab47708934cccc44d6499933bc9378098123ee110559667a10b74166701d288fb848fc06ea45c8126695c153b4d23a42c80c6c4cc7c38617179b8e15946ac6d1f998aac2e4f4913a52879a16ca28ed527f659b8d54147b9618b8d589a3f8d12645ecac2a1470a0a9d99845eca85294c6b54639770595d042ac9a1e7332671f708a710b99a245ea0779b08bd2c779176892962ec3d44ef68335)
(br 130
(k 8 12 0x4eca392bde95495a02852e280dd451e3661e7f492765552b99d355910f257338e877cce264fc69c2c29eca4ad3a2dd63338b88bd5cbd32e4f310ef9993f9792f9592b4ee3a2df2b2574742e2e475172070b9394727f2b49c95adb2f2033b8dd046392f99a1e9590332d3f2169d27ea0a164e34c959724cd8e43d969d42c8e97a34e4e24666a709d65ac62e314cb276958cba48e150448d27aa5517a7085558e9431dc232d4a5ca7429c5394b0140933b88a5a0a16373d0c58d90b2ec8ba4e2ee7bd52a91b1498dac6ea46f4b35)
(br 128
(k 7 12 0x3144dd8a2dd2aa7236fb14e5d52b99d344fd272d68dcdd4e236bad4ca3cfe667dd5446d4e7d8c59992f384999f71d10a46af6ab312d6a391a46cca36d024cec227eb5af463a06ea31adb1b65ea158a2f49fdd54a23ea5216c5a6d0426652af63a43c4294b1b6d88ea14a0a96173d)
(k 8 15 0xd513d6ab2c95a3ec72aa8f8cb9e935a4af44ca7631d35a089947ca993e54d6ea745c2edaa9a98b419f91f2648fa7aa723f41939494d49ec5c9da6a62d06963dc5397f4728ea0b163707296998c77089332ca15b96b505e63de0f131ee314f72ab794c93b1e68dd243166f5326f3f5393d8bc3c9d9964eeb645e7a46d0fa3a6615ecb708d527b0f2b6a3a7b4b28f274cd6e54c20697072a70f1335792f4f5571b5ebec5e96e27650926b71375b91b55af62e2cabf2cabd2dc4c56f171c2b0de53221e9fcf49fcc49da6b6154ca492aab9359394945e962ecb39fcdc43d7a5fc6d4e17775137baa944ff1a6150ac51265e91fbacd68259462aaabd112a116f131de8babe2dca19fcf4a99619d9655ecc6670b)))))))
(br 186
(br 146
(k 8 16 0x42c42e971d1378ecf55509185a3a49d733523a38470a1e8e90b2171dccb5a81b28b7c2d033de6b192ca9996e558429d45ba166d26e5ba073255ee242d33c289bd2ca9c9c77ccdc243d4727681c2c5594342ee333649176849ba244cd03658e91734253a2487d948bde57a45c85a248bd94a99ae47ec779156c59ad648ba1635d638198554c8fcd485af64e47cf79f94754c859df6f217350a785aa6bda5d045590b14fb8a8275c6887f045f93643e9f71216bd21735b2885a054121735628814cd4110b40b253b310b7316162448596e819a91f24e53c2ca9c3dc227a3a9a54ec2d9242d0f4f57b49)
(br 140
(k 8 12 0x13361485c7440b3252d3f8ecc447e9e23e62c0eae2df1f11f61aee7e24ccb2a7032d2caaa6bb998f7266adac454e77793148b9867b9532c66662e7442cfa45ef365a5cd42ee6649e3a217572df3323f3f21663acb4b9a9272671d23e99cd70b410959ba629a93740e7612b0f4989345ccb7b8bb43cf7ad842d5675276b7a6e63a55358f90f2169ad3c95c5d4162d34caa3a324ca5958a32b1d4281d6171d23b4d11d42b27321871d3254d1024298b41c2870c0c2ee0e504e12c606312f2a0d966b3d)
(br 142
(k 8 15 0x852aa42dc48591a31d7aa6895aa8ad2c66b690818b97a4cd01aa9279ad845e8da4a8ab3250142cc4999434fe025c48ba4e5daaa42cbd42da436d0b619e852e7b6924f619a93f4cc8be8499a6ab121642e678d23e42e7ea1a669ad96b22673f302b7c5c7bcad3598ec4a9935436d245d0b0bd93cd6c23dc8b9773352e639510bb4927b089b20285da69a405350ee75216627d15326f3324f478296f22f3325663c9c5be2e45d8f4b2266391f41d573f3a85e9d4636c2bea24938abd4e173d42893a970726e8fc2e6b41)
(k 8 13 0x10b214859b485aca628c4898c52162e31458c5c8bccee2811714e98a1945958e64b0acabd18a595025eec48b917ab8b13164ea593749c93c5e679527ea592744eb649e8e44d2b99cd46390b4d64e959312aa56cccc526681a4e4d697478bd049392b2f69a2f6aa18693c2e7a40d2b44c23e16638bd40e6f27246558c39bc7e6b0107d5eae24cc80973a3c9ec230d1724fa124e8fde4b1d96d26046bccc5ec7d2b095b2a0253d1722f27bcda69a22f654d48f94b49d2a40ca3c9e6ab110b9194f8f90193af6930d))))
(br 180
(br 146
(k 7 11 0x2ec8191d86a344f8938289f819d424d6642d3e42d468113d40c97cce0a282811038fcd45fc7616ab0f21dc93475353a8829dc8ba4d02504814d50d46adc8ba6640e3e13e7513e42a0477a3616c320a8f89d9e897c16662ca2ce642a885ace149ba677123f3513a2ae628ed2616c92e244ab21a544c747bd65311e89b08153c2d0abd)
(br 134
(k 7 10 0x1274749d1c36509399c144e91d99a56475178293713342c7c4ecaecb4123a23a70cdc8bccecb490f79b927596664cd2729f2ba68e1a4d545c90318c8faed555e82a9f495a48bd0e4a4e96f224fb92ae81f542577a3d23ba54491729c708f6cb35)
(br 140
(k 7 9 0x6356532ab2c74959374ce3b5913a8d87546eca42c49c150a40d8a5b46108555c7481ac4b33d2068586541482e66ca634ccd3d8a65481d952b4d162a585dccc7a5bc99c0cb7b7a31ea90b2967be96cb35)
(br 142
(k 8 17 0x12f2a7331af1b22e45c8b9ce364d5559f90142e6645e1f6f0a79f90b99a1ebb14ea48c365a3e254a398f554d57a50c9c23e2e45c4a947b3a76509848b9ce364d666879355d91722eab22f3718a7da02c712b61a588f2f45ecdc80b1e4e296ab12a93b1c3a92b1b2925ecdca58954dc93d118a254b62555e5e9422d1961de6a3dd0bb2a04588b1aa98b611eef49a8e69393f42ca9cd54e177074149fc2d863dc408f55523e46dee23e17350a79ec162e27b5517705315f7a502aa4c8bb2d0231c85d857ab28b331d496293727f532674b2ca62b2b49256b0d35594ae34a088a4a8c54c464a17492667dcf44cd275948a3176359cc845254b29f749be94928242e0aaaaf6c20c38d14e2370b3ef0b3d27a29d5314ec34ce167dd9455b150285)
(k 7 14 0x4ec5c8bccc8b933b2c2c87a5649d2b4cc99e1449e662e1dc938d898a048db0a45cb1cc8a4b24cd1b2668dec6e242d7b3d236619958b8915390b2c4588f4d0ee48daf77ad2cd442e4e2c3478994b49d332deb0d1e2e6052b1af6f10b278dd0497897a771b42e7b01)))))
(br 146
(k 8 14 0x10b4f54d1df1911a2371a27d0d42d0443cda52f4a27d0b5921a0db8d2163d408ef27d0b492669398a49d7646d2627d05879418691b29e9ba3757293274cc9889f499422fc9fa4d2e1630b5911b4d2174181b6c999852ca1a31cef409036d9133edc245d47085408ef8dd5d0322e5061a13a81a4d2d3385aac4093b859c21734912b4994245e936f21abb8786d284277328110b3ee824aeb3850d7a0c344e91743cea45d021b5c349a592943d0d22ef79f959465134349da930b9994911a770daa4a864eb71265ba36464932ee0a5261a1de8f9418b92947d17a4d2d278588d41606c31c25090b21f594490f42c226527112685a34da4150f2162522eabde48587b4d2527bd648ba7a2370f4f61749d28fb41446df6e11124fbbd4328f2713e5390f26cab1269fa4c2d0abd)
(br 170
(k 7 11 0x10f49c93b33611621a4b1cc95745d0f656e22c57b312268d88bccee25ed043898aa49072c33d0b182cccda3dca0907a4df47bab39926662d850a30f59d2c7493949618c71b73f998a6a3b3324ec324f4f9891b49ca1a167b0112a42ac24ce9a13b33093999ee85a0870a16930d)
(br 98
(k 7 10 0x13a4a919b2927acca4636c25c481b2913b6cc47993b9594bb293bb6d042beb2a49172e34101b5922f49c68815274a524db2fa2c90740a92ab42c748d9419587740e4e47c53a1449964a0dc48b9f7498e9056648da978506d8b9274ea043ce97712962e4852c61e385f749948469b45596e818ccf49492a45d1f4e91743c2ad02526c31d4071b4d)
(br 74
(k 7 11 0x13320a4cf1a4050542c7436cf33e90f52dc28293752c9fa96251b65091241d02858ed944ce520e2b2a15b18ed6453ec24cca7b690f45eca43c99a7f658ecc483840ca50a30d17192fb21e46df6e121e7ddb70a2538d86d2430c778f5593865245d01989653eca4b85591f68083d82cc43e8521844b1dc69171e649e0b3116e70c353b4d)
(br 178
(k 8 12 0x5044061a23a8d5e94bb88b116e5d216bd1ee94a08cb409335055a103294c5415e887ca48146e349185dca67e4f63640c7091b199991950499ca6969d11d4057a536e2c68d293182a321147d32e3a8123a85af47a08a40ca42ca63194e9d4c49298c88ca048baf4809ee4ee1ea5c3421e811ee259490d80a634dd2840ca54106ba1ebd94d345791f40907448bba0c371a1644ee522de830d4e9949993f2044d9debd94971a0898964ac86f8c93194a0448e162247511785905594c65242e02bd9e88ba0442d7b61216b897b31266a5ae21bc4da4c7db24db5e89f14e619363514e4d40ca452f0a29cc33ed33665854093f5ed663a0de1776bbe8bec750291cfc70c3c8e9e650ccc779023bd874b0bbb693346dc23ccabea4149037146d061a85)
(br 66
(k 8 13 0x14750c9d90b41ca5dacc3126fb948fb80d2442c75409134fc85a675b20f5f2ff4b94d04938c39f8fb99943d095f80933e6a835921e3be9635c7bccc4a6d73f17a5fd2641db74b26757a0c348590ba0ab25047dc3d3f2e7272d687d2e521f729566025ac8bd04a0d66333d15624f7d24f6d4757a30c8ed8499a1f6d989172f234eb4591339d8a7586ae65a048795e65dc449c9b94893a9c93a5241476c24cd2798af67a5c45c6021156194c749fb324fee25ecf6b24dce1216d090794c748e8ea41e536d24eb89175ecf68305)
(br 78
(k 7 13 0x43424f1724799b0985ac8c2e54b26b4c2b3359206ac82b614093fb8cf47d850cfd4bc294b49e7a53d33acca49396b22f615c67b3126649c4997329c28e12368ce15719ed0440af24fe1a4cc85a9771176a592745e66819893349e834d)
(br 30
(k 6 8 0x504a0af4369d4791623cab44f89b3ed760db414a4a6adb31589032c49e8ea7732ca0af54e812e25c6b25c45291)
(k 8 13 0x24ebd236a997163db449c647d9de24e2e6249153d849f9f6284a73ee3a2848242d79348b121653a84499868db0ca4c497d656e23133db093f27ea730cfb18e9bccedb312664090bca90bd8af22363a6163265481236535923212729266adac70a204bd24ea1236b19e91b49c9fa4f1d38494ae331b6d045891a2c4d213f8edb5191b70125379082489c254d1702d867a12353cf51923b29ac8d6d8571988a12349ba53592fb310c34d2b2c28b2564a15ecf44ba5216b68a1236528c9233ed1708d9fa9729b085bdc4d6d842f5036d989714a6b223a70ccc83c6c869633f18f4ba085c69e3be97294649190d94d848b97d5e86d2b4a581415b8cc42f67b5911a4cd26205762fcb758d04614b14084db8d341a11abd46446847a345c836e33117b6130b595349ede45091a284b1a5d044b8d))))))))))))))))))⟩

set_option maxHeartbeats 4000000 in
theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H4 := by
  intro c hr hb p hp h111 h126 earlier h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  have edge : c 110 = true ∧ c 127 = false := earlier 0 (by decide)
  obtain ⟨F, hF, hc⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  · have closed : ClosedState 0 238 (0x144000000000000000000000000000, 0xc1008000000000000000000000000000) := bundle0.1
    refine use ([(110, true), (127, false), (111, false), (126, false)] ++ [(120, false), (116, true), (114, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [edge.1, edge.2, h111, h126]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x1600105000000000000000000000000000, 0xc1048000000000000000000000000000) := bundle0.2.1
    refine use ([(110, true), (127, false), (111, false), (126, false)] ++ [(120, false), (116, true), (114, false), (108, true), (130, true), (132, true), (129, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [edge.1, edge.2, h111, h126]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x408400105000000000000000000000000000, 0x10c1048000000000000000000000000000) := bundle0.2.2.1
    refine use ([(110, true), (127, false), (111, false), (126, false)] ++ [(120, false), (116, true), (114, false), (108, true), (130, true), (132, false), (135, true), (142, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [edge.1, edge.2, h111, h126]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x8400305000000000000000000000000000, 0x4010c1048000000000000000000000000000) := bundle0.2.2.2
    refine use ([(110, true), (127, false), (111, false), (126, false)] ++ [(120, false), (116, true), (114, false), (108, true), (130, true), (132, false), (135, true), (142, false), (117, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [edge.1, edge.2, h111, h126]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x104040000000000000000000000000, 0x10c1049000000000000000000000000000) := bundle1.1
    refine use ([(110, true), (127, false), (111, false), (126, false)] ++ [(120, false), (116, true), (114, false), (108, false), (132, false), (102, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [edge.1, edge.2, h111, h126]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x304000000000000000000000000000, 0x10410c1049040000000000000000000000000) := bundle1.2
    refine use ([(110, true), (127, false), (111, false), (126, false)] ++ [(120, false), (116, true), (114, false), (108, false), (132, false), (102, false), (138, false), (117, true), (144, false)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [edge.1, edge.2, h111, h126]
    · exact hc q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H4 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4.result
