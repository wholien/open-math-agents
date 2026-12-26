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
namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2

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
    ClosedState 0 238 (0x1400105000000000000000000000000000, 0x2c1048000000000000000000000000000) ∧
    ClosedState 0 238 (0x1000000304000000000000000000000000000, 0x430c1049040000000000000000000000000) ∧
    ClosedState 0 238 (0x104001000000000000000000000000, 0x410c9249040000000000000000000000000) ∧
    ClosedState 0 238 (0x200104000000000000000000000000000, 0x410c9249041000000000000000000000000) :=
  ⟨(br 94
(k 8 14 0x5044ba4f2b2835312f5c502a8a834912b9e90ba490b50e83172b29e8b346e92446a30f0ab9293f2dea24be824bd2ba2c4c4f959448ab4692a237494f492a7ac12a61cd2fa4dc5022873d0bb8dd26c249c61966a4c748e9668314342e3e93aec9f0be5bd1e821648793e99136891374495d20d06a2e71ae408b78982369ba4a055187828c9ba485ddc68a8113f510a34088921445a054a22ca35bd0616cf2929e92b0855ca373d889594f453d15824acb2c944d96dc0ac33d2461673785aa648ec24dd2b12f2fb8d245fa562dd2bb8d150235c95a7b17256a39176b977370ce25dae5d93f2fa09230e6a294541a8bac8f98e85a864bd36575419389b49c7391e67d8d0633cc713d6798ebb09b6399e83a38c747c52b3e562e431e4e5125e46c4446b053efb)
(br 149
(k 8 13 0x34d5634d6f41063a0d644f9564e8c350cf4c996e2be874929e2acc7a08cfa293f564b2a8f41515af1324e5f8b74f8a0aac2ae2eb70b7409569f698ab27c5bae455d5ca0c9c55aedae244971029b27c464bfd0459d850248a942ce6e22d562ecb340a8419d6655d3e2e5169d67c2ca98b35b94a27493abecf14a59b4e7a2846b84c93a81b0942b714a4f8d34889b2dd42cfa4c3c3157e2829d2c25ca042347d5c873a289325e734ea7c1d5020ff4b1027325d3ab31174fd72a28999b90f4ea2d6e45c9713aaf2224bd3740add4aeb24e49d370e64daad8e31c9529462aad5e26cab15f4593ea521631ebea12759efb)
(br 139
(k 8 13 0x65a066f591d64cc6991d52a07023ad423ace71d781608eb12769a049da6f5db0cf42fd119b91da189148ca530ab0b06320eb40e05619ed347396e2e6e21324f70a8125e939439bd7440dc450a55ae50d37b1869b5c93b9c9ebad3e2baeb33e8f410774c8ab27c69a64951969d1665ba9446ceb216cb9b8b334c6993ad71a69f9794391d842a943428cf0e6b74e94352dc50234ce72c6eb10a4690b4eb5e8233ccb30c7f1868d23a48e1e1cc7f25c9d85adc619cf4350839e6e34e5e91d8452f4a4294a4e98b7113252e452349)
(k 8 15 0x53ce7217371ce89cbc8993750dcf2713e34d4a305ce4959f0f04db9cd789a1e30d377d92723e9ba8efb28ea29af131264959f0fa9897a829bc4c73cec9293d93beebac723a39e4a4bdf62a650c740f6ba50ede5be96276e2a8853a9522205432f87887a844de169d1a64759ea526e5faac6bb0e3633cb716e35e970f3ee4617f1b2668fa46fb23634d6f0f63d244d9769991f9da2626c50ac6c311aa8aadf68785d9722e59f0b43c51a7a30e4e49e4a33e4697bec5fa1eeb4f893cdc3b4b789b5c28e26122b9102a4a84aea961644d3342e1ecf17e879864bd6eeb22a5459e33e5e27cc393bed673f)))),
    (br 128
(br 97
(k 8 12 0xbd254558ab5163e1cc8f9385294e5ba266f3507755a8a514bd2460f4d047c0e6e23d458f89bcd676db14a2be9a14a5ecd448a8b4d6dcbc516562f49f2be8657caf2de57adc5babec72fe6e2f455abcc72fc96982b79798117a63a5d4ba396129c52d24cb14ebd14a9eaaaa193c7449d425e91d1a52a314952aaa1368a10fb35143450aaa2a5582234c11929531411502254eaa124e22ce68d87f22d02a53cca49a8a153d6e2f4a55f853b1e8e4d4bd2ab29142b715a50b1c5eafe4e11ec72fe5f23)
(br 100
(k 8 13 0x11d28b6f17e879cc8e93646a15032aaa98bf8ec9c4d67697a4e23c5babe6e4ecab0d640a7c87a5e93ade5227caaa6ab72929fb1e46fb24697a7a083d4edb559495f175afa4ea1d8452db45595f4595f508955bd563a2745b93a950c2cad5430a464eb169a2de8f2ee57ca45696ec7182ab2aabad4e6b3316e2fc8f516a651676234c123edb9a96d54cb6ccc49e8a8b32a62949a29f6535d08d22d2d20f7311f1f9aa7626d354ec4a895558c712ab74ecf77718a24eb7a28cbaa9619ad4c5b56e8d0a1aaa9a54e8b2f13a429277d9454d4fa225169f9489d184a4bec9a8c735e9a7d26e93a2e474f)
(br 94
(k 8 14 0xa5266605295369f2323ea7cbc53cec389463495a4694a0fac1449892ac3e94f3754cd4aaaa64f897d5454aab4d16da9cd666133a9cd4a9aea2ae6a9526b55ae84ed0b712a74d2a64fcd54ef32aa41d0a399071ef37549355564e2a6a1a4e85061508a1548a13a89b2a50b552be93885ba8b749eaa950fa55552a512e2fd52c528e4fea625d8e55cd66654d5f10a9f16e9acdc4b8bb2aa972a56e2ad5f2f16f277d85516e44d54b091335136918979388b254a52a77540845a6d128510a1feaa49d2a49e6ac12c2236aa27e819a9b42e285aa82aa058a27e819aaa54f1d)
(k 7 11 0x41ccb34c5492632d4a554a59489517f551965457ea5a68b72fe6b3309d306520faa92b66b5d20e2fe6e2949f9388fa969a254a116e9d196a5948ad24c48a966aa727e2bd2f51e662673718b4714299cfd4e4cc5091654d2f4ed14458a7509954ed5451502c518a998bb3154ea59495529c5094962ca48f84baed333e91647d4ea523e4beaa8da68a79d449a34c515ea923e47e66ad17e5da966adb))))
(br 125
(br 97
(k 8 15 0x41d4118e40cea42a8a40e6aad11abd22ea113547522a520e88aec25e2e91b1410b1d2bf558ba2224f1d4457620f1d12e57c5d8b5b11141d763852f62d444494e25f6b25a81142b724c9790aa58e8a1648af25c4193ea710a4aa244f95e2e52e938b8551769517653a94958efaaa162252457c5d3f4bc9fb1e372913581a36324bb9489f1833908f57b24ba94aad0f62249747a0f638b8ad2ec48c944ba94246ba1869a9527a92a16231f)
(br 91
(k 8 13 0x297770c1bb9ec4aa7c28abda794995d4c9494a2758b3b28aa9cbc5565243e5a4dd964a50f1773749c4c27e5222d125384aca49d5789f505354995327c4ecbd41a4c1c8788141d825495a2532f2be97d0c9ea8c94a4c5566e52d3727a65a293d2b69ed15030f28a87a6f135ec74b392952ebe4a69e4a64e2be6e314a697724cafaa2aed4e8b292a72f1165d8894a8a362c761e0934aca46292b1d83b24a6aaa4ed61a4849dbe9e5d44e8eb55139a7b14a5a994f14b5316643c97a9926c5ad91d5744e927ca95d62a546497a24cea2758a293534752b5513aa537f35949552ac52ca4aaa7446897276a69191d49b145489d5988169a9e7b1712f25eaa4d5122753549863a4a9d9e89d9989d53863c1d0f2c24ecbd7711)
(br 94
(k 8 13 0x41c9f14a8fa0eab157350c55791f43d772f2a73b1266954a54d072d71ba2a6a27d07aa8f720e55a5e9dabcc721e9f64ca4a995625d264a494a151241d1f53c44b7abe8391b87894d7d3e2ff534ccafc1c53cdd561ef0f9d8bb1569727c94a66af97c74554adbc8973a8c724d1243ca7ac2474a955d6d8a2cd5323a4dcabaaa9c55a1e6491b2aeaac59e86d25c579e4a50af31ede27eba3852e3169693d5457ac735948ab27d632b63f171463dd8e4f86f0a98ba7d4f23)
(k 8 14 0x1172048bacc1bd3e25317498a724d661129f2a647a4d5e2528523f4549556c122649aec4ed4a4748b92b534988b439235d929505534bd3b59897aec4a90b3908b42c7556c5094c5d5e54caf4b89ec5d4e4a4a9cf53ecb13e22c8fa52314b945a4c9e91622ea7a2d275311f4ccef2f1de88a0624e2f3b1172153a20d1394a7d5e26a89ca4a1c748189b4992943cbc97d4d235d8af47c8fa3a2ee529f13b3b15a5dc8d8e2bca113d57b153b0af43cbc939ee9f0c58b88745e1e54ca9c5d2f7ba4d66284aaab44d92615f1b1de7b23d1651a2446e8ac10ae5d91d45d1223aaf498572ec9311b57a0e897089348c6393f5f206e13f907a19334d8e14a43bd5e9dc758a852929d9075da6645ce14d63e91103979078893d47e2e5564622f850e74d22f3d1ef452235594a7556c9))))
(br 129
(br 98
(k 8 14 0x51c83d749caa73d28e5567a2675d127a3961aacf5ab95070cf49bd768e4dd93890a9d1e7a4dd3daa848a8f3d266a3d749ed55aa21e4889170cf54a29f5d555937115652848cf4b8ce5aa2a6af648af2a57a25c9161d345ad562e4952458623ea654c52afc4dcf2548b948a9db61764dd22c326e77a4c4192a54aadaa1225596b32cbe5551656e4aaf20e9b8794b69e8f85f22d2557a5c245868f11a20586a78bcd4b89c24aca6b6e4a4dc7d2ba5595d49b545fb6e9e09aa45aaaf618d54946ad3ca6c5c4993752956c38f870d54aa9933529653eab71122a8951c6a5a546ba3853b4d9989b09bb54df4f293331372ad5ec3a3cbc57933638c34794f4f54e28eaf0fac76a88f2fdb62cc8f26ea78bcec70a6a29e9a156ef1559bafc95b1c9ba9ea223553354bd26e53b0e7a28cab136c70cb70a9e8f23)
(br 83
(br 163
(k 7 15 0x13b112e127b41444506ba88e14186a9b85414467a655414465a2f69a27ae1c29d4918b948d7a31e9a4f45ec9e221dee118e551e631dc275a0d5430555708e148d7a31c93af6229515e9b9111e52e30d222ed3aa51969d92748d3b5e8cb24e91af68248d4b452c21c2bd22ec336d8e2237917b511873d106969d4a55c9631778fb847094b1723edb9b8c33055735)
(k 8 13 0x36c3aa6ae124e9baf44ea949aa764ee235b26a9388da09352e4bb222bf6d8a0a74a92ecaa9419ab04cb7093545c8b9529ad4ca9a6e8d0e163a7c8baaa45e4e5566f415e92314f9ac5c3869e4d55e5fcdc9aa46a6c9d873d11a56d430c3a2b868256d3714f61b8453d729bb6e6a30cbd0919aaad371729bd6d4b8bc7c709965f9555e9714ed1129e5698f5c91f5594fb7ac33520e8bd358645d4d23e6bcd6ee2eb1129e83d34a7cd6a610b751b6499075ed5447b4e47d56a9cd48b95e4ea968333))
(br 78
(k 8 12 0xe12869db5497a774f26e3a8d71bc444e27d6a8af52d0425c9b6a9e63bd2788c9479a2248c6a9be9e3846a9f41f58e6b9be8347222798dba792792937a0d6c658a3d3c9f48c4f94f578af54b2cbb6a8ad1474693752d051117e60d35b6276a09bc658b32beaa2cd4b1722dc33d08d5fa8e28b4728aab2ea3268a27daa2fe4af3a087095654b1c54b2cc12e62e28a5adaa52d04a28cb6ad3c46c5c53dab2597c7c5558e5d4e12549787bb88afa68af4be835549592235850bf4bd9231d1b55495b63851111f64a5c21592af25ebf558bf0ab3b916c925e5db6d4a2a53b136ab15e41d56c929eb325e6da46bb1663db2dab33)
(br 73
(k 8 12 0x30b546a97b4f28a60d04a9a6f250a695b0c6489b1e670d74fa35cef1ae6f1de609f68261d1c70847cde6a7992b43e235b1aa6192b92cf4afa569b847b5537276a8a6b476b9411e6a3b84a7c4461a9f3583850b1cbfa5c54d56af23e2e18f6d2ab513164dd3ca8ace5e26ad51232f1c32377cccafa8e234a51874512e152d551525578bd4fbce8227a854949526ea58b8c327c6388f618a955b84479ae2e53edb15e5593ef314fbc8ad1af4fa89759eb566a30caf1564dd5e4fb6c4b6be1874258d4fbc89f3a9632b52b0a74fa8b565f1f)
(br 143
(k 8 15 0x2f4bf30d4708b548c92f5e74111e4b4619737912a5297254923514f5aa22cab15ac3708b929455a445eaa5b73518e1bd5e27c63aac3b95aaf6a8af798776dcbc578ad2a58e27cab5e8c727a9aabc64a2d7223d8717186a394512e5093ef3a092d14a2544fae5aa27dc37913e709d42957211e9f708e113e7913ea90c2916ad44a094f61cf66a3546a9c22a495d09846d94f57daa70de4515c252895294a96ad449a92a929d65ebb10218745708ab23c9b93e544c355b8427d8e5766e57d562968adb9a9452ac31e6adb28af3a392d187452a2a2bcc63abaa2b6e5e25eaf23c9aa4ac728e64aae2e89)
(k 8 12 0x3549526a77830d75aa324db1aed537d3c5c942284da60945354a554d042965e2e4918892f9ac9457895778a52552b83b0c0e6f2354c2186a24492335c26ef24ed35a8b5455a466fa78c73bc4dabc579826f0c24b50a549827da0935276ef1df2b61d1c9a9e63549ab6d3ba79354ee4a354a1a6edb3ce8251c9dbbd875b0a96a8bd356823cd119288f222ef61cf479a7636c5eabe5e294bf9186ac1cbf5590723d8733))))))
(br 131
(br 83
(br 139
(k 7 12 0x2f454a84af8c7a5c44428bd52d24a5cb434e9e5566e30e7e29488a9355a9ca479870abc9126a34d5e9761879274a95b88520ca52b7355c8850ae951873560d1c5c9426088b4d57a2bc75112a1618609d4ad5bcccb1885254a12958634ca55c9352957a575831f10a12ec3a38e115e671d6722f63a47c8fb0d22c5)
(br 136
(k 7 12 0x1472b4949b4308b99ea445da7448a3a2849d9e89d9689d25a4edfc399eeea75186508914749d6a93d27a44af4a11769dbaa146a8751c250b550f30f3f9e850d0e5230c9faf68f5509f489334f470912915686147431cea795ecd46195e2dcc33c8732ed223553aa516e184755e9512b58695)
(br 142
(k 7 12 0xbf27ca9a7eab12d9fadc30d2d34257dacafa6f41adaec204c32bc61cb493adb1421489aa89b49d43a289315661af52a1c2499e58a08279528a30f26db1cbd2ec51add4249ce12f496b0d83292a6a098654d4bb595e36ca92dd422d6afd144fb544f922a5a4cf4b192e5d93727a9be049fdccaaa7b4917b2db597f665634fc93126af156a12ab491124fcb6f21825baf46aa84aad252d17aaf52e8347)
(k 8 13 0x57c4fc9d4b31f3326e6067a356675326e17b3dbd87f6d90f2bcee4cea74709f51e3e28a612a4bfb057a21442d569220d5e27a3070a85172579865db548fd142ad7a4ce935579d04516a624c83aa8c32de723bcbd0ce95a38bd4f9471725e8b96294ac3145418c529577410eb5313a9f6d8bf13f551264ed145da945089f60a55e61d44294a2dc6d2152a4e9a45d95eb91067990a4ea85ab291862be916a8bdd6c6a93f5f798c3199adb6cf39c8912ec6aaa497a387793f474cc799aa25e8f1f4989f13ea9ce44b953472aab9a3edb27a9b95627d72f31e6a3b557a1ab470bd6aa8af3578bd4dd551e66ad1e5b35))))
(br 139
(k 8 14 0x17a52abc4d58e9f15a9717a698c999aac2f4a59a8a11925e9436f17a52d7460ce6aa2f4ab272c717b952b7758fa2423e6a386aa529412f51a2acafbb857b24b72f65e446a623d8617aa11368516e6094f5ecd45557a30542951a6a59484a6b65ded7352145ea545ca963e932aa94ab65568e28ed532448a97022ac4badd671228bb98c32dc4a55e2deb62e68f73498af12e3d126c92664999c55936755e85eabc8ea8eab1929b968c94e461a463ec50b76a852b24c788869b565a35485296925045b8c757b8511197d3d36662dc9f1426aa144f8c22dd5657a541d592a513e638a4dbc4a93e975b9835594855b24b93063e2dc96d1c46a458a9d)
(br 97
(k 8 15 0x1428513ebd0ab3509f5ed146491d5ea54578af42a9428cb7ab66a3252a2454a28ee125edba2c7c428ab2952e224954f90e25295578ab11e1de8e2b67b1d4bc47aaa27e8a3252a52ca5de2544a9229f25255abc2ae22ef9a84f8a55094dba9e48fcfc4fb044f942a4d464e204a512e438ab57d0c20e7e2f4f260c9c3a946528a557cd44aa2252d44e209734a54ad0694a95a6d0772bd2a102755095a28481529e450b056e1ab354be32bb11e122d5302b9c752a4749145833976af1122ecf29715e51a1d7a4d451ca52f8f8a34bc948af5068f1d96b144593551895578c9254da28f6f1cc52ce44f8ee973c973525822e50a4dd2f14b5112f3526e95add195d94134d112d62943ace44bd1eb735256b5945b1cbe3e1e4af11e8515e9162870ab52f12a5094b2914a4ac466693)
(br 153
(k 8 12 0x54ca49aab728e5baac6394155a8e2f6a61af772d6ab2e69694f5ed1c5ed4dab3518e4b4bd5b9551d45a69f4d2f52631d2d2a462af55618e8fabcaeaaabd2ab4970cbc2bcf62542f6db554d56e50496cbc5dd1d534995513a7b2a29fcbcaad4d5625a5d94f4eadc2de8e3be5ea9a4c5e90a4eaadaa2aa57adc2bea69319232483aaaadc3291492850253535548755e8bb2dd2a28ea92f43557b551022e5533517a5da54c22acb72bc7f17a8fa2457a4c40a74de254bd2825ecd54d2532d3e849ae437956bd17ab745bcc2f5564bd122a2ab27e2b4da4bcf2b75d8f3192baa54a51c296a7ad54e85da04a9a5ec71aa31e6abd15e529734ea54a9a2d2711)
(br 69
(k 8 12 0x1534fc27f795ecd496a924ecf47993e27d3a444aa8975b93ebd449531e73749ca496a7a5c66a4b47543e52c529a9ac7c5e951a69530b795b84f313e54d1b499494eb56523cd2d1aaaf26e932ef1f9a92b4f51f88d743689f6a8bd57c5fa93537085eadc3aae5e660488a767a284852aa7094a8910a50a743ce568da4e524d49ab845290a1a7454d6b6db4463e4e4a5156409261264b57a5b1d62d04aa93e35c3157a49d4c9f0bd5b8af499539c8dbaa91f4fb849695eaa9ae4fb565227d390a38f926db122d59a85ec7c9ea76234f)
(br 167
(k 8 13 0x4a4bd17ae10a194aaac90c9509c22f55597a6ad513b1113e498b735c9f6a87354c6aadc9f15693648c91ec49d4c9f6d8d727c62926c91b64fb86822dc5b93ee113ed50938fb6e6a5aca39934312753978bd18e931929ea746bc7e226f04e983453145d90a2ecf2a5948752f66a2db955740852a6558b4d093c2cbcbbaa64f9b7356494328f5d1264f893a397357d475dd144989312f453c94357d0f4ed34a1963a694ba2cbc2452625cbb578935ecd5aa5250d1aa62d344f8675ecd5c2615351925ec7cc2aea49d2fae995a684a9b4919aaee227d)
(br 160
(k 8 13 0x192f714254a4cca9c29d23abb15625ca949976b923a6d9c22f4bb6aa14275b6205567096e2a49d6a8891132947c9fada4febebb5ed14448892a4b98f85ea245eaa4b95dcd42357a325122ac50bdd2618f294e8649d479a14d55dd542bdc23565a2ac812a4a35eb145f8814d885a4a5a234a5578c93545ebcd423cc8515ee117b29448e11aebd18e60ca52627ca91065f89f509fca294a8913e6497a21582938f8e11c26d8c96aca46aa5a27e233d1823257f1f4e91f4b428cc254af58a6f28a134612a6f35e9924d549708a12149d6a8a921464b6d1109f9ab8463b563e324a515e8f8af428b72bd3ad524e5b8db5e8a12e5ab4594975065475b636d275ed146da941b5122258254cd449d0a3cd294eb5576126db2bc4b8da5490abd08564cb58a7d)
(k 7 11 0x2f4a497a8fb54e117a2f6a6a684ecbe3e1ab2f273475dbcca29426288152945295e6149caa5457a9442b159230b49708971565155e612be852e66297b9ba75ab291792ed295e8d53cd5e4a65a3cc9f2e6d58fcd4a391213ab98f864a54a1b54b0cd57711))))))))
(br 134
(br 123
(k 7 11 0x2ed4754cb89259daf42de8a16f4514342d557a2755546895ae5ab411aaaa8613a8a93543caf6a2196a517e8d4ed342dd2a4ceaa4cd4a24c8d266792143caf45595d29e793ea545c8933c90aa110aa56aca42ed262fd4a276c72f2bb6a8a12a56e4dd2715faaa8b412aa25ca9afa4f332c25f88d449334da9d7b1d)
(k 8 13 0x1255749dca4495415f9264e87f2fd762dd5513abf94cdc5353a4cd773f17aae89b2cd4e267375b8a7125514a55393a54d77371773f5f94129daf470d75e848a943daa57e17aaf0ee9f14abf5d8d72f445a7d2630cc113e5468e51682bd448e12045ca345fa953a232bb152428853aa8a11c7b52afc52a222fe8294a254f1f0e130e7627e825c4a8ab73b22289d051d5d888c9c30e22306831f1418f9119386ade5872774f50646a7a3870cec2ddaa1c2a949c8cb9a771d998a7234b59e449a846098647daa850b730daa951765f8bb428bb2fd3aa5246969234997613edb266e14ed5652ef))
(br 136
(k 7 13 0xb72246a8d54967a9d1165cc7c9e9665f8d55ba9c648a3b25265856ebb17e5588124aab15e50ca5124a461abe57cf42f67b0f15594c9c6ba4e45d0f9ed1c5297a2057e13f3d10abf5cc7d4e52cafccd471670f17a4d57265c7d2624b0f266a8c9c539571f5d8bf1179e89f5d6baa52569528e2dd7613f1f5fc9465a7e93d553af3)
(br 135
(br 121
(k 8 13 0xadaa6b31972916e59a6e9d1264e89d29b1f0a53553aa8aec9ba93293ed742e45b94654af68e978bd5169a112bf17e49d363e2048fd353a5dc9d0fad5149adcbc549314e97215ede2768b4d0a3abee656e5aa4d4d772516ea996645c9d9e857d363e26f6b26f5d94a2c356869b89f4de762fcb7a993754d3b2a654e775b1ab515d859b54a98d59daf4a9a4b4d9e95d13e5fd363e5143b8af5c97a2bc9d5d966d51522bd66355c22e69a172af4dca8c6d7a8d1022bdaa4b5c353a38a556c5c94252d245293f1f2aa6acde52a7)
(k 8 14 0x8b53c31676a72466299627d4f13ea75db549688f1a6765792629f132d6cb29e8f246a76aadc4587b53895d14a3d54a79534594ed5949439785fa2e4613ba2a6e4ed539ea9e3abd23a918e135470a2eba08f5bca69ec90935b9362935317b5b538d520c93659314f5190c5a9adca4aaa92af567170aeaecf651d3e56e3a45d294748da6862972af0c14faec9dafdc22a449a9cb5926af2468b845a4c49a8c9727c69a9e52b91269dacdaa2bc24d662cc94a4d5f1725248e8a24d3b277299e8db2c71748d3ba6d3c7b8db167179da8e03edcd5e5da4c42ace535d4959229a50c93aeb846a849b552d0c949d34518c529ed549d74fa24d2d09749dac59846b55275d458e153ca4a4893116c5a784f676d553c8ca194f1d29213a695994f5264649c5d6eef))
(br 137
(br 121
(k 7 11 0x13f2735351c32e7e2ccaf26ecbb5a2c4d68e2f69b250d557b1a28ebdbc93a4d6a35d1565b8d54f8ab2dc5bb2e7e13f73af8a1d1ca9d7d5f4116e494d5ae8bd4b449c9fa2a6eb717aafa0aec2dcfe2ecb7478f74f849c5d5f291465d83eb5c9513a558bd57a0c8f0af5e97653b985eaacaf13fa0aecee157411b65ec94a0cb413e57af683454488bcd44b94557d055b1f)
(k 8 13 0x1350a963a3e931a72d23e5095e5cd5256917157295c855abd8a2bd960cb54d054f5db544d5562a74d1573f15f478b85da4c429169f0e18e91f9a8ef94aac63c8c5799717a08a6abc57a4c9aaae660a177ca43bd4794a6a930c25355632c8f57c5e9ec91924a95a13b1747464ca59651c7f53c6b26c8f112568974ecb4cb498d5137412952312d99ca46ac75421924fc5c27e82326671d1568b88d554a0d153564ca55eb718e558c74f8ad54c9f0fad59a85156f4f4cc216aae11465593ed5948b727e5cc9baf893578894fd049fabf338e828e7e3553f419187f4fc4b1562dd2e57b244d956599d4684c22bd12ad16e44a7e2ebd))
(br 94
(k 6 11 0xafccd4f093a78733ceb6a71e6cb0c125c8dd3cfe5ce7e4f95eb313e2aeb624f5b4d8c123694d5440a5ec5598a93155565d2459d562ace64984fae4ab59c949a8e62ae6631d271f)
(k 8 11 0x2e4c5139498753169296acca98a7ad854a4e9ec70b3d251f6089365bcc20d33579472a55658c1bd4f5b1374f6394f13e48aac4193eaf5c837a9c5392ea91477995f4d666296a6af65b5427b3b276506c74927a62a6b1f0e647d3d565cc8dccc47a5f1f12645d3d5e0dc8b08b4295d0c285c0abc1d67aa11557788ea158b490614a52eae91d116c54650b2d59842a344b92a49acca118aa565b249ea924f49ea7592628756093b12650d9d4e274951829315b2d28294a85664bd3f27b532a6274a79f933578c947dcc26d1f676585b29c34cec6a9829d95396d244dabc60a4aa109d648afcf63aa3b2eb64ec93143550ce3ad1c498956588d28566c929296ab69eb7)))))))))),
    (br 135
(br 92
(br 70
(k 7 11 0x1db691da56485b4aa44f42154ce422e93409533118a70c843ce7aa6899a060a3cced29351aaca46358a3cd054290bbac749ca524142accc79ca6aa2750b0d2a22a6164e58523f0d12e81126579a6a9828b4c5d130459ca630527a31c9d76d66061947696e9b4adf725)
(br 142
(k 8 15 0xe2614f453a53392b44ccba2e27915281152409b423f4940ab45b9f4a49491b55a3eca48b4506da422687d9768a96a4c2c88ab73c8e716e83907136fb2ed1469cb50248853243071b6773eb14799ce4a44db6ce7408bb3d8a927a839f6db0b3a4a422fe2ef314ee749a1442dda136db7dc9479842bce4210a93599754152d4e473b1c85acc85c85463b470a42935685b9b5421b4ba9f692d9c5692422d353e75)
(br 148
(k 8 14 0x20abb1dea11f682a3c70a8c3c9422853a85a6c62883d268a3bea621aed414f68586d484779e749435c228d071466d1e683d24a7c85ce870551dcc542d3654d0b51921314c492d29f1a526aa26d5b45708f30ed43a8c9773a044089b7d856d4e0e2eca4903077090d18f073edda167057387b053c2c9ba4acc40c8442e7b171514dc35e69313925e5a292f39e8f3242799d49cb16aa828fb929810ed3edc42ec84328ef3cddb4912e53a0505a2adc73a0a3ec799cf455d945a593d1e6a9a43459384524aa2dc521436724f52d4349c94f050eac508aa495a1b4b55087dd2c116932740d14829f725c08515da4594e929f6bb28a628754170a90a1b392aa82a623ed0ba2d2c969393eeaa8298521749a2c9ece2841968a811de79c8462d246dc369a0ca9d0ef32a052e9f)
(br 130
(k 8 13 0x7549d102d294fc68a742ac21ad1e9ad2a90a810ba2053bc094f42aa4ac93346e9f71b4cf429e819e91353e9a2147513350ee240dd43aa865c67b69acc9453571c69551e673dc58a29aa9267719e9256b44cd2540e64315024cd599eaa48b90b92dc6d24944f9255371a29d2562a044e89dca8db92dc6eb310ea29a694e93d4cc92893999170a0d281a748528462b9a2dcc5929037696492a663b69a45b88e15c4565267133a22a7430a849ea155229c9f2149d86ce49d8af4ee4e8da5e4ad71ac8695c672126b8a06c224c9d1949da176b4585bbbc97cfd4e27470a046d90b95a4c4993ab79992b4c53943498a729edc69f45)
(k 8 13 0x14725e3ce8f550f3a391f23ea891485976e229d47bed1451d33aa85d2168b0d1272513b5a8b5a4840d24a89e636e938928e52e7771a29754ecc50eb5518a1b4e1a893bb0e14a90e14ed8a314b33a89deb6c28116a6283ee8ee12475f45f121d4a396b4fcad265a4e497c0c23cb7a4875a8c2c4fb1c3298e5253695bec27aa8d3cafd1616e792bb43296a1d69245c930eafb17e7393339e9f0b216e192d6408b69a289f5a9490ea8110231559a4bee5a09f49c2ce71b6fb92881216a3879a88e762c845468b0d495c34d)))))
(br 87
(br 71
(k 8 14 0x8283eaec7f0ee895e9a4184ca514fa3bd2ab125e4ec92c15da8d1926d88b36d622cd0146b9c5e84ab6c76c0d623b46da6c76acc8346c5c3e8efa3a3a2c4ad948bb4948da52ed1de8b828bd16305384162bb77a06ed9d8ed3ec6dc0e5e36c77a346dac62e234db739ec3be06214e11df251f481c5db6871064a4d79992510d76a0223b3782ccdb6284929258688d80a0adb1de9b899292ec76a5e2563b1315376a3b330f6837dadc5d8ed45c4ab5c6db9e023b48d1c32545cd7236e7828c7838a7bb482b84d71da3e93192b6c70a0ae781842a4b3745c5baedf693)
(br 141
(k 8 17 0xf34145998e6f10508b2bd4c3fcbde63b62e738952662cd4ef331877a5c76a6cd24bcdb0895dbccdebd1ce798fb3cddaa38971373b4bce7649011de70bb4769fc82a02896d9ec778ef20e2e7389b29c73a2c9728a82a442e9b6a3a55e6b11e673855256724949518a4aa1a328c53b4ae496b68fe9492954629424a9b4c23b4f3548c5254034afa51da554b894a0a92bb464c04c542a348b9ce166ed167016d877bb42cddb4f2d49e98b1721aa779a1c76a2e244ad2cc89a2445a2e95828e147476cee0e22eb308716c345f95de6414c7738572cdf693)
(br 134
(k 8 16 0x13e82bbc77acc828bba3a76496526bc4c428ef3867627d4782a5f03085999298b8a2a26b19d84493946943251394483b45d4249d22b52a2224aa4a56b551362ed39a391f495374e69a44e5e24e77452529d945979334a4ae58d8e5153932a15da2773312a42d3d178091f4a49cd3c9cc9433885244f65b91a26c9749ccc99c5e0a4e49ba730517658cec99cbe06db20acb12f267294292a4a442a0b338e929484aa92aa3ccc4996eb512a82a9e762731f23b3312a429059c8a35fea329192a3cb69e1db2914794ad6262ed1f2771d226a1cbd4f25ea6ad48ca4296a5ea72328e84bc7f024be72a5cce8af3)
(br 148
(br 50
(k 7 13 0x5696246889116e21b6b1234da2dc8da4889b6c2c5b68bbbc77bed7a514b7316429b0db1764dc4c77906fb2cd7a1b6bda48c51de2256f4590a5c2ee26598bb2cdf6224452cdb66583c914a2a5a6d10b490ed2ee8b2179a7c589121b477af4c23b44497b451b70593876d6444d147d9ca8c5d89f7d9e6808892f437ac68a969332260a95)
(k 8 16 0x41427c8d8298a27e4a6d20abd0fb490ba4f9178ea0a9524a49d55368db4aa92494b6c157b511623089f5d8b3184142ef938efa588730e148a224fb10e7d5e877ac46daf52a2845d9f495a4d14838cb36e4e1b6954bcb42f4509168a2dd8a3cd2b2124a1129ba9a0224b5317f338285e9b682ccd762fc449269b11a8f88d3684d916e2314c9a4bbc4387d29dde9512a96c5c8f9274da7c5a94e3be7a5163f21799494859649d7112a27c95458312ec46ac446a247f4dbbc22de62ec9b77d4ca28fa3cd1721898892549b2724bd4489a6622547272e2a495390adc25516234f627cb18987b26ea62de66ef13ecb0a12553e26d26bb7d95c4a94e54d2b5268a36c49c4c6d9979316636c8d7d99624e278142889a6c73acccb16efb9c87693e8bbec6dc4e4e414d719228d6e54db68bbee96c7))
(k 8 14 0x13f050d244e0b01202890f69d89d9eca7a7d3641546105a7a6c82c7db64b51d10a96cedf620a8d59bb440e2e1ee5ea729e33eed9da5e29c769929b8b917263258284dc0499c15b64cced59899c1626932a66da8e25aed9da5e325078e92b29e0a3243ed77211198fd345ea422c5cf471763ce4280cec79a4b2f0a34e479c9c79a145b93e0d29f48aeca3a3e979094d624216a2acaf4245764bc842165f49968db1134d25efb92bb495851308f33791f49dda3b69e17b333b5170532d147691f3b476a027724abf829016b8db65844c7490ced1732cbb7d899b6ca6bed037791729c4cd2653c1424e064ed66ed638db51c76a9a4cea6a38ef5bc14809db3b1b72f206598b165c5ccb37)))))
(br 72
(br 142
(k 7 12 0x23c8b18b171b658b4c4794ee722e45c53a5ac522e14f623e9d50218b178d96586bcc14e854094528a92da46dd8559858d327e1aed12a24c5d8bb47cee4da7c4954559a5d0224e360eadb45d1e3b4c963bec2b4bb31dda34d4e23c9f116bb39cd323ec7a789f31df707)
(br 130
(k 8 13 0x53da45393a99d4453ea28088d9989b3bcd6a1b27769853b55530a310d22896464c349514ce44089d1646da064e5a481ac4a71b74f6bcf449cda34cb38692bb89271cf614089b143270e793dad163b493a728ba78e713ae14ec6dc4e663bc70c354f450c9519623249b17eb12e34f458934dc9b9bc479ce8b9988f2748fbbd3f31d4e27c9332439ec2b18bcc418f032b2e793881ac4e76b8acbb473a2e262c4d739e6325)
(k 8 13 0x5ddf4a3e54caa3f2d22ea3d54629e627df74d185b28b2bbe8a102f3a6c644f9461268553c3485936205f72509bb28b2d2489a569a594f341c4ce7685d142d6cb3d2068bd363240ce12d240d1f7788f7dc2e4a48d654bc77b8499bcc77c5e1ab11474a94d968859e88b176fba2965214b2a5453d1453cf453d36323cc651e7458688539d1748c98c0c70bee4ac90efa2a9a1961a6145a9472114e51a065a3be4a4ac959df2d1f7250c729e5a24cc99088f126c729e1b3b4d8bb143a68db9e8e136cc939e8b2111e4e8b2215032d14242d767398e2ed03250b56989f2c5b65dc364e12f4521a2d6c2a68931669f39e8b2113a13e8fd68b32c94d908c51d48540cb4779f72589bb442a7a31e9aaa9658094940c59c84819da819294d8c9514944fa161a8d)))
(br 62
(br 142
(k 8 12 0x5153928adb142738a769c2c26e5226c4aaed024a51b11281538572dc225b62dd215da052e14c770935da2449a4a42a6d1e234c51b626ca35ba258efb117539215b8a14b8a72dd2109b4a9265229ce78d8452524ba5485868613b4b1232894a445136c5117ba9d45886728d4e4ba5502f316254851b6c739e6a9102c77689525c6da3cc77d9212c47685bca4b12a9294ad1449a1459546589d45ba4263b169e484bd39c76b1d4f07)
(br 77
(k 8 14 0x42d311e6176f38cb249da1680ac44cd7a2f45ea66ef226fb405b636d131b7011b6fb64949162db485e7291e64cd517091713379d15922cb49133799b74558879d4479ad4839e6951b68594c34588db778b54cde62c531808bb404c5908db42c5d902f38c94544ca4a62f31b7010bd5d98efb94d345d98a2ed4d4057a2ec53a55923cc6dc0562276db2ca2dc976da2e90bcc2c5b70128a428b74abbc3156e5d98efb94cb42065a50c8d92f5dc35014a45e976550ee2f576650d25b8c75e8db2dcee204bd2a85eb6ccb2721a3bcf35b8656d9a713a2889af4699b685a1c5094e7b17a93428205632d11b214a58aed1134b9a624edb16276c8d172366d8bd898db98ca4218bd70a630b7790b1b72744d31818b72045ba3c94a5f1308594cc4a2c9df725)
(br 137
(k 7 13 0x1891853ed2a3cd6a2c58b292762165a94bb48c95916f217683ccbb4badcb528c5ea845b996b194d143cf1248ee2428f34a52a4a56b0d1da80876af4b11e63b4b16d8bbaf8ef999143487daf52e2f546549968a3cc94a024a5e74f253331b67986dca4eefb4a89d28d8a3cd295ad34918c72ee5236ce70b7285debb34dda8195314649ca45ecbdf725)
(k 8 14 0x48cc5215290ef408bd9489d2a4ca3b49d146a3c8465ba88f10ea709d43aa50a2c51914f29628fb40d6b2d13a28c53ad440a56423cc908f396b14b50c777a56520d353a54b58cd3423d764b95210ea72a50a2eb33544b2ca52b0d12f42da636c6da5a73a8dde1a78b1977758df72510262a3294a1a28c77a3295252b5a68fb929394a431dda808db94cb41e69d90a323be534d1b70d0b7698ed28db6858b779d1436dda40e172543c9c5d8bb8592522c31906bb28a53d2573a8e524dca729b1948486963231033b103178189da532d1292352b4d21745808c94a453db72d0db94d160ed7))))
(br 77
(br 142
(k 8 12 0x21a45d539ea52d728a32d8a28b3349b6c5d92958b4c1169fa79292545fa36c58b8a7cf442a43292b70d46d4e22e812fc8badc5da5e66f30aa4689f428a124c4fa15b613e8513e86ca51b0972a8b36289f2cc9742a05e62044f92621d1edb85bb4588bb1b6629be9e2ec508a3408851c51edb08a8db1dda4a52117ac734d4f070ee5b84faf57627da62f489248c52d290aec628b342a7645e5a9f1495d91769a9c2a92a2ee5a3cd0a9740a361b436eaa5517b251428589f5d9a68547877102c5252891434fa9d8efb)
(br 152
(k 7 13 0x5150b14d8ba36bd2caa2b244ea348598a468a6d159246d455ec844e91e4f5de514b2a751b79c64958b78b94e14758c5c8bd3c93a5ea722e5894e9d23ec24acdba289322c6d98a2f52733206a763c14a794e4167a3ccefa690511680d3c829df332d477a9c6d97a49bee8a10a7da5477d24bda8ca46293a948b145ca4ca4c088f087295ec2dde274c7818c0ca449c2df725)
(br 137
(k 8 14 0x484a29294fbbc96a8ab312977adc5465214329242a9a5f574ee8a1534596b6c1ed1e1dc854fb4c36d0516ef394894b6e0216279ca4c513f01b58a2adc968b79db6c91b4dda8b242498b7968db5e92f17a49c1c4b93ef39489732d625352d70ad4768a2d353b1db2f96890a8497893a2af4a2cec59db636ea72d94beca28c0d4559a39535660a918fb9798134c5d8db50bbc36d7afb94c945e93b5889746850996971b68f3d863b6d2625246bbc9db6d6f33)
(br 147
(k 8 14 0x8d3b4c913392da492a43750ed63a535120a648c4bb432a4a5860ab13261a2c30594905434c924b4d21a32e9b292ae045e842c845090b0d16a2a98b297692d5d5922d33d133a8ca60b6d20a3b505536525261a92955496ea09d829b476c3486a02bd1058698e534a794e0427e1b6d9c83ce525ead44f8cb948ed5e9928525f25908810db428a4bed6a2058b29324a4d365a692a692923868db908f3496fa57cf3c488548479e2479a337d5e8f33b5923b48720410323768692cde69f1e6b71deb112a3ce92c90db779497daf65228436ea691bbc94becf3a68699b70d2b6a7a87531e685d9c9dcae0b4517ab08db4ae8a54ca73b67217b3d516024153d20a5ace477aa63ecf3a4d1551948b50c75e952ed968db102f38c94d2b6a3c5c7dcbc3b58f052dea9c2e4b59)
(br 157
(k 8 15 0x16146c8dda42765647a373927a95d149793a324d38d9611da9d46e7236e8b013023b6ea4157516b51a68b11525de5476a0e7710758a8e8a1e67796a2c54f4520a79ce636133c0d2455667398b945978a8e04a8d3476d16570d08570895808bb2154509dd69b48daf4ac98aa90a7516c28176cb49fafaac97d868a9bb6da08236d0b0db29571057694e8517b651e6b51b6c59e877bb44cdc25aedb0d0ab55a88639b7491f73d1f72b1f680832d252b30dbc639963ef4ab78fb4045acf52bc0a147789f53aeca49f6416ab4ba297d0da958efaaa8b851dea2a5571256bd29641702b6c36721b66bd4c384bd4292aef1933f16b0d96ca4769c23ccfbcd9962ecc91dabd176e1ba8634a444af4a6b856a4a96d2dce162869bb479a9aa71b63b58efba2c84858db3b91b5e8b516f3317a64a9de6564b5102a74ce062ecc936e0f19)
(br 107
(k 7 10 0x81a0333206a70e177c944054e2ed3d92c1491933495b616adb83845b260213b2529e0b2928a83a0b2f1622569594a660aa82e04829a447d66031720a2674554652516323be422065ee54829768190e4b0b)
(k 8 14 0x5dcac2eced95a873927e16f4946d17998a71e632d4f45978bb95c343ce1a1e695a69494345da9755a887dd5672614b38a35ec1c5ebec839f64bd3f4f97a2049d266857798f491de639f72ba2ca462a1a2045da1494976771da3250a4a4ef572529314e6d98ebd32e8a32c9513ab53169a1e7290fb97aecc5aac842054513a40bee9e23c8190a9d0ca62a06922765640d4fa188510a18e85a4bbc4298a45eaa34e92fb948195f74517651d4e851de4bad47db16420caf309d539de81a161b2d2ca32d534e50b1df29a29332f521176ef40e5a40cb5a6c6451949699292dcbb1025dd246d976772372d2362049f5da15de31d395660a2a485926bb2a647902b734df725)))))))
(br 67
(br 142
(k 7 11 0x972d29cc9485a2d172522ed164354e8bb5c5890a2c526d31b623e2ee70ba27d0a2ddb62cc515268f13f4788f5266ed314929361408a347b9e16ed10243442a053e5b8854b89f458b31b686a7cb722c6fa78215020ed674912642c84828aa42c354e36d290b353c6c4b8936290b236a74292a814362ef312623ea915a54dad1634d4f5385daa493893629493a8a942b6c54b9ddb07)
(br 137
(k 7 10 0x1de2de5634e1b45276628db39e8b21185c093b316a227cada2ca4aa8b334e8a2850a2a58b2d1e64163e36e023cd8a2c45dab4a12cc32b169e4a4a11deb376a2c13edb948b34a459c850d76962b51462dd0d768a39dc69943732532b1a6892734f829534be0725)
(br 147
(k 7 14 0x7e9f1051fac44153e384b72169f4e9a445e0a2ed2b769dc27cbb76a145ba8427cb16987b59bbc28e524a51f82846a8c831472b4ec27d7f237689f53c51aa68b06994ad60e2ed1f819252d69d4a616db09f4adda27ce169966277035188fbb5b6c712920b0b598db4a50b5190549576e70b336857a492a556421124913e459968a4a5219b821642a722d17252ed4084fb6c90adc76aed3af3)
(k 8 14 0x699472912959c2c2630b5e99215392c2d1758c0c5d96a2530b5390b459755550d1534d8bc045985bc2c4ecf62e16250e045fcc450d664a2844ed3d1714325458612b45ea1458c0d4f051294596b071765193924c4bec248e930d0efa298b211527786581cb44f907a290daaca5da3cc98c14839e682d3c5f95aed458ed27cc542e2e13ef30452f68aaac1c978852768aaa871a6c842fde681cb483c656a097a164254e1abb1768b13a7b12986b4c485764bda639d472328e4592d15a8ca15770323e90a3294c2d4e524db12951bbc5194576c2c9fa5e31e629c937acc164ae1))))
(br 107
(br 131
(k 5 6 0xb725c5164638653332064a6664a51b1473b45d3c20c975889d28d6eb5)
(k 8 14 0x4bccc4ec944e64a28e9e53b9c9588f495b7531b629c9d99adc949664a4b151c8c5a8bb272a2ca66628ae153cec599161434594a4211e50aec2f52e50acc53a2e4b0b13a2756e22d4f17242274a6ab33708f58d4e4a4cc4696325918e7484a8a670d9d94d4cc1557a58cf62f031264c63e28c932de524c61616f5917a58a5c2dd021a5314ea4c3b8819ea8c8596f4e67aa19283facc65a5c40d6293126698b3516164a67a284978fa2c5096223f714353a2c553272a149c969e163315342853a275633d8b90b4a442ca761262a2aa24fd539493f8fd3ca8a3e94ab48ea8a94a242cd9246c8f27f455e8895896f3d53c1482a164f55912aa2d34a2ca666535291764b90b499bc5e8a382a2e9e4150b166c924c82adc4aac54e4a4b15a90d10a11e94cf4ab8132ac09a49e9264e69b311379c8a79e89d98d662f01))
(br 52
(k 8 14 0x1fc6d17e5b8652fd8a20cda8106da294549432aee528907da068f5d82edda92d4c83c9d7e8508b76a3442879ca506b520a20a815d96e5a962930815d90511af342d2522d175f81e729328ea895b8652527558842afd6a9718e2d4ea4c4551214b92149974bd4092734c738836109f1a98a414f30e8834f0f340afc81c1d0a103290aa428eb2144a9c948ed24c6f2d42264e15d0a9cb4d3e224852348f2528ba42935f890b4ce753857085769f68f242935dab41b45da0477d268a2ed452e339829750cebe8ad1ddda2eccbcad142a88a5ad34949f755909473b46d07da1652811f640ddb492065687553c865a23c69a9e1a9d)
(br 42
(k 8 14 0xfb292ed25ea9e547d96a54d0b53dc4799df1912a2ecc7538a71de15ca8c9228c73bdda3ec49c1d7b2914fa38f3176639df511de638c7229da2ed075ed145b91f3994d546290ba98ed3be8a4acbd16ef31ce5ebbc5ec2e521de39d2aa72d6334d10245c94a42815395520410b45a4c2dda0a322502a70a365a5c5196e5da3df628c930a95bbec639a74f1a6a783c7445c40dd551988a71a673a76722f281126531066f10a49bb45189354d3c34e7ea7a2c144992e1268f4e94910745518a989346a8c79ac2a8893a4aa66628c49a3c5b8975fccc2a51e6fa789d8b9071024abcc205e649d4c5dcbc4b92977a067b53c341dd0d39d461dcc74b8b11de81538891dc6521649a3447a155325)
(br 47
(k 8 15 0xcaed1128b116b124aa2aa432ad44dcae869034b4a3a4d1ea3146204ee3f84188145a7493738458ee8110228a147790592929102777da253e0ca810ca5893a8920c32ab52e08992916ef26f030654f86f24d12fb47aec76a0a415122d52a49ca945d0626e7da7ca320e9347b4c8d90512194bec82a528b495174f92741485c0d1e5850d274a2aa4a34bb2c5489f5189d5ab1c1dabb34d0ba98d3a18ed4185da14b545de615d0b2355a1e69f2d52e2ed3309f42c2d523cc7b519291e645c6c4fa0e8120b0d49afc484a3c35e68289d819050ae930f21ddda3ee5224e6615a8585a05a612f7990385a04768897d87979a7c1d5e67b5d90d1da4351779a057e25281a048f10340a75ce40d8ea7)
(br 37
(br 137
(k 6 9 0x12d4a454d3e27d2e4a51efb0ef948f3b58db7689334df68b21a13ebb7789f7dc945498e39d473318e4a91eb5)
(br 157
(k 6 9 0x3ec9307b23d6e9d10a4a90d4c495ce60aa9116415da99a8c838b77da2e9f12644873a053a184814a9054b4ea1165da0469a7c9342a9c9098e3cc3bbee52b5)
(k 8 14 0x85c9476a8f2d2ca92ca421aa779a0e13f2923df71d20a96894dad16215da16f297d89d4a6664a56b6d2c294cc423caaca65a8298131e4b590a342dde21a42a9c8b4ccb5799333be0a28cd38388b14e99aeccb12ad37dd146396a31d4e36cfb1e67de4c79a4a3ed5794e052e10d65a9c69ad50a5850d16176e9482e4c82a5b81548f33ee9631e076313e5f8cb2fce227cbf126cb3b851b2c5b9a70716e47d52774a92917e5daa44bac494adc65a0ea30cb54a75122530b1294288b86bcc85c1507539051b65dc0c5bc1c5dbed1f4f1065492e4a89f28c4f996522358e20cd317a4a8cb42a9c41912a917653a8d02224852a49728c951a6a78690b3ed1e32d450f3a2aab2120e7dca5191770d2067dcb53b27)))
(k 8 17 0x63aa47da523b61a63a7c9bab43ed3e5ba744cde62ddf6970f29489329cc2414fb4b89f2750a4348519552126db32cc7a58d331e061949d1f6971b67d9976f21a82aa453c0c6f6308d3889727ccb3b8a5a7c86aa486a8c7da5c7da75122fc655688b1929d539555348e89d82ce48ea4aaac84799de36df72d08994a1b51242224491966e8d885868894e88963864328894ea36868cb63d8c3b96231d4e1ed5a3b4fb3150544d14462c4588eec512654afc589524ea2424d7ead13a65a9c6f4f10a42d531966e214c50a742d165241d0563929115192434d253550da4a69254cb461672a2c153a10a44a069f25ca311242a761b2713e5b8c5214ed45869a1494d55f639cb73166627ca3928835ac4c235522a4b74988b41c8ea52fb2d5174f8639d436a42c52d54632c77ca481b1c4f9053aa754f3b))))))))))))
(br 141
(br 128
(br 95
(k 6 9 0x57b6ca8a4e59662a2b2457a0a93879d96623ccdba2ac46bca44298a908851e755b48d74846ba8a6fa790742d1642cd335e663cd4f1d)
(br 87
(k 7 12 0x12712b1d2ac5e9872f0956186f65c5ca8a2e45e4e2f51f5d88d21ca751c95a8f2726293c5d66f318e799922acc33ce8e9d93127765123552873d8bc0c45d8f071e625445c5cde12ef3a39514bc50c5d92266f320b1758b5c1de5e4c62e4ed2fa88c91af6d2429cd7d1a0aaed11b1d23b052aaa2ac55244c94a66d72771f1664ac5e86db)
(br 83
(k 7 9 0x40c589e645cfb1d0694990332d629115632e6232cb13264e9b1424890740c8bd94ea42d078292f3cc48a3b272631f243074a863c7d07a2b0c50a528e8549bc85dac79a2f2311e799278bd1d7a12b0b13a4aa8b2728b5127f43648a2c2d0328e9cc5d62d7)
(k 8 13 0x4e52913d3fabe47a7e556d2556431d095618c34d8aaac5233119223d872718a4b8a310aab439220be47aae26474ab2c5a61b613cbf4f2066f2171f27a254936995545e068f0730fa47a8ca1ac5b681a5d870720e3fa8634d0520683a6c6dd0e9e34e8a4a6262af050ea57d1f83ca47da0ebd252c99392f136bd3247dca662142c30feab26e62a861f552db44c30e9e30c934d923078eb1c36cb3618699c859b0e8a41428ceadb948a11ec4a92e51a3446945a7a5e4d87f5988f51b0e3a42c5aa5c4f4d20df05b68fa4148b9d4a7a563aa107fb593f22e7f918b5a3844ad4654149537a6c156aaa95e8414d24ce3a36e8aa10a19e936b307f61a8d924753b4b43793d8bc1483895a7a2f6521ab50fe3796d50e6649e2e5ad548595259d1562d7))))
(br 125
(br 142
(k 7 12 0x103212541f48555aa44852bafa5e771bc90a2e8f12f908ed24a525a6b13162e34cc31868f83a5c187173f87f0fe69c5d27af8a949d1e13662c5c9ec9e5ea708d6297a4ad2154894a66934a8932e5665549541d2f54c62a7a39d572b0de49d25761261fd67292873d61876c5d96af14664939468a7a155628ec30fec92ad4e2358a514850fe46a4e2f5372919255a9c9b9ce46b1512c7)
(br 146
(k 6 12 0x49d5309b34e629e98b171c22bcb1112a7618ef47c9cb9d0512e8fa6e73b855644d268bd0473a8a31c77cfc64c7d564992b58e2f2912e30e2e44cafd158e47d2753d1c989c323)
(k 8 14 0x14f54c30e4e45cb370d845d92f579876913f738aecbcadabb5f51e4e898af45ec631e9f390932ed5e0d2ed185c099bb6dac93618bb2ac8f25c9595a49abdc224c815cd04638c729c5eec4a215ee75491f49893af6874528a2d517515da4bce7649550ed47e5f455e91325476b1489d5439dda186ed3263e47eb639d8b45a0c8498aca25d5747c57c5ea62f64628abb1e7611e7514e65e594e117695d16822a2c3a388bb8476af424dc26288faf68b4190cb41fd562aca37791e28aef41d174b8951fc8ba0e8f1ce8ba5c3f94593a9c4791a47d4e29cfe1a47d44b1d861deab31e2641c59bbc5eb1c45d86a74d88fb1c8d1169317645966ab5c861af462aaa8d2c65daac4695639c5da0aab2edf43b5864c4b18b91731d576b11a4a956589bc1f50a31eaa31caba2b2451516385174a89559a4d5f29)))
(br 133
(br 162
(k 8 11 0x90b9c29e8f9446dd0dae36d3f738a7a824eb6c2e5b6a92cd7f051ce5e92f47dae29258a42812a4b35fbcc5063a21d2710e49a8c508ad28d1e50d2ec32828ea4ebf6d83495658aec569237151c499431d698b121c4392e61c7c25d7a58d3daf071665f8bf50f1a39c9bc96e228ec6494852cb31489254ed31276b312e9dafd3629cbb1424957a4389d2b45140e144957a46562a9030a6d295e8bd408db2ed627d25259d0dae157211766bca572ef)
(br 168
(k 7 13 0x4353b465291366b89b30ca0882d7c092741c4a542d71ae9bb68db2cca91b741708c32cc36b6c58c650d48c147099520f05ae8d786a545e9da41eba2f61ab51072e49bb5c83d261a35e3220f5d9492998d948fa521af0d4a4fa1af051870d488c34a5726752998cd435f0249dc24893d2d74f14f6ba9c93afce7819da4f450d3cc0a9eb1b846bcc5df25)
(br 174
(k 8 13 0x4cc73cf54917e4a98b211566292a5aca4525df25090cf483d1c92a5f4bbb8db41492a04a0a5f47121cacd6c64652925f0525335b693d16b290c977c969ed720e2f453a83052d277c945dca5ae2fc6490558b5ccb4dcec16303076a1c15ae29f1f29f175396334cd783b0c6b9ce324e17789ecd477ad4c5908d7948bf25c58a6c648bb2ad36ef92cc4274a92fc3262f619e8d741d37a085fc1e52869054c64b27)
(br 180
(k 8 13 0x756b8ed98cd435cc32e66a296e15a98b3d0e11c3652d682596922c6bd20f279ac342d67a26c5393b1d56ad730e6b191275397e35d478b8a36d94f9f92718650daf6d1ae39d1f9da44dcae66a1373d30cb1b84619ae70db45f9ce6bae6830514f157079e85494239cd34997b071ae5fbce6a654b14a883cf54934b3517a7526a95b293f2fd8a35cbf36d3f14736e7b4182c746b8c3a08d75e8478634db5cbb0de9e86d9aa456235c9b17e53a459239c57d9669a9dda1778117e6bc746bae44d5ae918288d2c453e62911ae43a6ddf25)
(k 8 13 0x11d524439726b9873d1da126973b4a7d05291aebd9ead439e3a9523a2449dde5615267ac528614ec92f5ae41d862fcef9d8ef22f3d31663351de9a8ef3b67a35e825f4d7a4c945f8bf204bdb08939485fc7459a2e2fee25e91754cf436d7e35edf6da08db21a9e8d7a7ab653d1fabd056121aa4876c767a85c291d1031923a9dae25eca46ba329493f45cabb5e0b4127b31b292913b77d948bac635e062149b2aed777d04bd8b7d3c8bd6ee23becb311ae35d6228ca7b5c99a6c9177d264a49d191df2923b311de8b91d54d048ed258b81)))))
(br 131
(br 142
(k 8 13 0xd30bd9a86154b9ca7a7e24c854b8b4cd51e5bc8d50c55c5d2b2aaa290aa97393b4b49ad8496a8b41276a2ce58eed2d29c8a3738bd324739f447b0ced53d7621c4ab6c8bb4d6218d3f242d353d1c10a51b6c49b1ed29c86995ec33b469d3ca4d057636cbd0ead3588c3186c711761b4d4f3d0db9c863a4c4da9d05428c09d463a9e85b2869a4ca72eca190b2daa8a19a6db12629d56c728e49af68a36c6195e51a243258e69a4c6bac48ba9d2b2912e429214d51e588bf2ed523b493518ed45c8b2424aabcad926a9286a77391769876a4cd2a429baad8ec5)
(br 148
(k 8 16 0x514c31132bc46b0e568b45c9f8bba29c2898b129c4baed5ebd126a29455d94e26aad26abb57a545048f5692e21c8f25d5654d4151870889518b54a94287119519628f28a5a9355156297618c30fa5d9fc6187f55a3e260eea325c43afe4e5147f0832b54628c7f55a1c4eafc3aa6a4d55a8f5cb6c4d52b28b1315ab9106af559455552b518af4d8af95e23d3b5caad76ef1174d91f619452f44d956b54146191a959c8afaa8c312ae10ab812ba49e6a4a9f59225aaa8691f672c344c24e72b93a8ed47c31a9c61a6caf2e55a5f455ddd6344c61aef4595b1c559265881434f49962db075a7c8d1761965254afcac255273928aa4d1dc2d3056b0cc0a8436d0243a8c5ea6d12146db1b68128699a46bd5d8a32d44baf4618bb6d94595a551758840962db48c8745d3ad7)
(br 140
(k 7 9 0x5153d0c38191f49cd44cd273b15e4e55661c148f91f17705a096520b5128b4718b3d9d95d31457d87472773d9ab6caf95d16262d166a2bc25562c329e8e23e28d76c315333206a79d95d4d490b846b9f45e9c26bd1682e7133709ae2ed5f176428bb49a3d8723)
(br 144
(k 6 10 0xe718b4714549875628d730d0246d044e4a3a731f315c236dae2d68b352469ab24a2a6a384ea4d67abd)
(br 150
(k 6 9 0x5446d99323277171720a39db9d5e39d7649cab28db62e4af6389ad449aa832715f9aa8e6312263a6d86ed)
(br 134
(k 7 11 0x49d531af6d1c2244b99dd4482a6647d33b293b35eaa36cc335ed23853bae93b2ed2b1b6d7a8d042acbb10563b0dda51cb96da2f390c77693550d861aec3708931af1f1575151db655547504619c35191d146191f51db62ed3391a2f49)
(k 8 12 0xa7d94a796363cec939c24eeba31ed361276548a9ced8f511da62893244b9192588c9618c45c947b6ee4b6af6d22b4a9286a33518e5e89339c51a673b709711433d267850d258d54b8d97024cc998a49a95eed0c7348c570d752227adb0c549b1ca95cce444db636d866b8dbca9274e4c0a4f5d348ad30231d533d1b64ad94bbcd44998b5d70893d4ca3da470d449d9af5db68db13aa918e54a6b691639593b5d9af5d266b2ce573410d3478c757abe31e9e4cd7e4d4db0bb73aa45d9b6638c761a4c8fa76afd0c63afed266cc726a63a4c5c8bb6d98e69aa454a8ebfa085ed955b2d69dcf547b08932a448b1c6dcd6a345)))))))
(br 130
(br 162
(k 8 13 0x5111e4e848c7d2623e510bb61d0dae1871f0958f843c7cfe47dda5118e93aa449cd78fd0c9ba4d5e1c254a2c2b53f8fa53411239b89d9fccd7edb11f5392712a2b495d89449324ea95794115f3329d7ef31519a98e959b647ced2c4a709528d764adda5956253ec4a2464db2332b1b644d2b354991315a47d7632d6276d046d9c257ccc9f95e8b29d52274499628b0a97089357ccca75f855ae4af23e2857ac326a54a9c9a97a32cbf6dcce86e7)
(br 168
(k 8 12 0x36a249d1e6a92323ce7a2ee82bd11a4d24e738b3799ae85157939276d9272fde62ab132bb2727b3b738a0e14aab3f6f2fdae31c799ceaf26c6394ec307629ede2c57ed720e048f83b93556c7db634cc9639272831f26f335f842a1c9aac4a0a751f6b89bd0454b1d3f0db3573b849d9ae276414286d2477150893b9c58b5d7a2ec53a67a12266bacab18c89536c2ed5e6d0d75ed745e92a1fd0a30ca7509546daca26ebb42b868218ee724e9f9aedb94db430e7a29cc98c8d792853bcd6635cbf465b64f4ed4958e14e59ac4819ae4f5b65114e5d2c93935d19868b14a892e54e114ec736c73b7a324aaaea866a91)
(br 180
(br 142
(k 5 6 0x39cad92b9eaec3267aa709b6b9e6b10a9739b6c5)
(k 8 14 0x89a3e4cd1f9dcd4cdaab2530a9aa7636e4b410b9ab75d24f85a09339c9419287994f6bd0435d63471ae81cee7a614b8c948b8d79dcf483812ca999333b42bced8fa6662ee44a926319a88f98f030ad8f8bb5fb6cd709395a86e7a088b98663c0c1893a51ca9c086ba76cadb11e4ad1663a2e20d52e79eb844cca1bb67230ca7a4e35e7703206f315e8bb6e7a3b48fe54708c53b4da3b4aa4eeba3136258dda47cea62ee66a31d132768fb5c93b9e4a9114e99b7a47c8bae8e1154619b44ad74624ed7a4eeaa30c81cbc5894f577026250a35d7b3b17aa7d1e7a3b4939af931d479ac73b2066a53b368d7ae8b45d9aee1a0db4c6a6647c4ecad43b292756d43586ba21543b6899b84c2acb41227719c8ed6f48fe94708635d9a8db30c28db72713a53b5c6d9ae79d3c2a881ae9529acee7a47ced2acc31ae93b9e4ab9))
(br 174
(k 8 12 0xc5244d8947c0cf46b8c570cd4938edc88e727ac7226289da45d63a9488b11da99e6476df463a75c259451226c89a44eb8470a9f715cce49998e35cc71ae69ca893b6c932ff02186e73ccb7b5eda15e4eb6d73290e176a3250d4718b5b9a8e736e525bd631356197b8bc9c97a2e73b8463d175797bb78e7978a75fcee7b6106fd4894b5f2626cd79d89b17e63c9cc5276898db6be54d20b19397c8b92493a849bcec93a2e4997e69c08a3b9c6197ef3186bb2de5f8a3a1b5eda15f130a96dc9c63a673b5c8c736cbf2569a85f498bba3b9c9eb5dc341)
(k 8 16 0x1c26d8c4c0ece386a69fcf47699629d8623e3b23ea924c5da6eaf45c4dd7662afdb636ca7126bf45da60c393abc9bafde64ac4395e5cc9c76cec95c74958afcad262ae8ee17394f30d5756c408a75ecf45e9b7476bd04959276d97a29ebdb6c73cac315b73fa08d31aee7b2ca4aa9471926dc5d9914e13ad78ba0493af67b6117a6390daf9366998a1ce36cd736dec6b9ce7f1ae5fa8d3322651d55634da49cd73f9713258e999041fcc7938e7af87f6998a69c08bb14ea1b5cd33cc8b98e9fb9e3a24d171b6af28ebf22e4eb5c9996245d52e77089d34a628db3b53a53b1c275b66b9fc5fa264d4a9739e7330ea4ea8d72117b8cf45d94e384a74e965628a4819af2522e5395e73bb52339)))))
(br 134
(br 118
(k 7 11 0x26ca31352e5b6ab1c25c93b2e50eb315725e823ce6a2f65e1bc5e956779daec9aa5e53e764aca36d94112220d373b77b1c92ac29cc5c97a725d9551399a99434ad42ea152249cdb2429ccbc4d5222ad06c78185daac3da724e557350bb4dd5649d373d88343cec9ac5dde4d45166a97276872264dcbc4b8a955d47a0a731f2731779abc26e765a64e0bd4dcedde1deaf47de6a7)
(k 8 13 0x48d448f963470935950a5952a1415dda48fd466ae106bac6a25468f2328217733979412d69ad45339d8bb10f3b2832f2833512e35e7635e6b332a65891f20cb1a08e1122a2ac66b516d870cce462c62eef097978c92bcbf0d7a29552bd2a5aac45fa4c26dae5fa74a293b2bcc35e8c358a3a45c57b266aa79994112ebd1c33324635c9d9968a5aac6a212a5aa8ab129ea7097106a76babc588bb979359b9419fafcafa9f17a38a2aaca30c951b5c708b56ba5c6492e4693551d7636d6236cc93f926af1263868a9a96abf2325ad7a58a9e3ef3))
(br 137
(k 7 11 0x31451dda4997639d8b355548f8b32aae71ceaaabddb2d0c356e6b191512c5ce31db636ce7a0a772512e2ad291fca289a9f682975d85ea5c9da1d662c45163e94aadce2d49ac7dae4d4a9d5c4687f2363e5dc844d57662c6476a6a49db62c4db1af214ad1625c93598b14aca494c755ef3)
(br 146
(k 7 11 0xd31925cd3d271db3d3142d39532a911dab993861bb6c63b47394f732fc9b98cd493a3e35db68b9514f5cf410ee9b854abd12a787b21d1749d365958a14ed758cbb9ecec9da6239d3dc09315065a4c46bd3ea323)
(k 8 14 0x2a33728f4315e8f95b47d8d811c29bb0c6293d4dd43b4935a88b9a0c9cb38aad866e26c639ceafa1cec9c92264a562bf4745d2e30d4e385de194ef3155f4f15e45d55408b2ced41ae84dd957b31141a796164941b68e1286edae9479e8af50c63a2e498ab24d3ae111e6d5db41136bd5a897276af1c33d1df430a37791757cc4b1857b0d122fd271f26e8f91f619379d93d1d662bb1ae9e8af9d96f23f3d54662a79a91f2ed2a1864ecf498aeeaa22d171c24d9392355eed0ab708db9dcd58b21276594c9a385792773d1c4a963b296b41ae9652c44296abd2cb419e9310ab709b71f1ae538afb18c39dd1c6196330ed2aecf457b166b19)))))))))
(br 144
(br 134
(br 74
(k 7 11 0x20244bcc2a9753ea8b0b10b6b84525f4d4e861bcd123bc79aab6d1de7d94b244e933575123ce525454dba90b29e8a40c4493a49ccc389df29aab8477870996451c34d4e8d73bd070b770d56524a4ceb8453955128110b9485544a02ba889406aa8d24e799071af559486bbcd131d)
(br 146
(k 6 9 0x27629aed97c0ca5855a6937297451778fb86825154922644b84db9d91f4cca4a8aed97bbc6994e197275f8d749e062ec9132abf946e12feb4a04a2a82c913e48a35df0b)
(br 170
(k 6 11 0x37a7479907a3a9c448a12249d29e0e77ca479c0441e8e80d14539761168e2ec97ccee2be8f312f77a0ee1948c3252f38e8f330c36e0e81881aeddee1a09071ae29d4181a25015ea144057ab5)
(br 90
(k 7 12 0x20cb8a24a49e45c4aa428e25c4f36d14154eba30e9ab092744eda27cf352561ca9a447d86579232e74d1df4189d1447ee23bca230cef24cd2912da16ef342c4f89361c1cd329079b6844c2c4da26f33e9073cc85a24d216ef341e8abd)
(br 162
(k 8 13 0x3cd4ee1216c91c241e1653d045fa7e49d1f8593b29c61d357115f41778d324eaf89bb48594ebd1de648af7686947434b24ba2bc69474c93e91f3bd1d12777b25425c92744c79b24838ed4b512e14e85d2829d13a83a2426d7e525deed408f320e53a257a45276938915787789f40912ed1e68b708ef1e69d40489648f35e889bcc8fa0ebb20f0b2267788957bb6826524e47ee23b50b1de2ecbb717091f1148118e44efe226ef3baa6eda08f38e851d5ef30db44c1d7a85)
(k 7 13 0x1135d0c329e77512daa7943708bfa7f3b2e347a889ddb6c2ed2ba3e8db3ceda1e75d1db51708f35cca45fcd21a5132048db68c741c27dde8396d53c977f0ab2e96d2295238da49da562ee261db1f81a0e770d28d7083db0c815cd04a0a0f1d12734923b685149c69205225453735b4929224e51a8df4ae95e8d70971524bc8d229cfba95b57a4063b75))))))
(br 131
(br 142
(br 98
(k 5 8 0x2ec4392251ca2a2e962ae7ee713e0eedb558a3aac7daedcf571f6af055a8edb2dd032d)
(br 83
(k 7 10 0x1231e65f2dc54a84205763ed12809a92f4a10fab72ad145097a42d1230ce79ecd47390bbf96f4e62e5fd1752eaa34cc70fa63d2e6a751ce6187f42d2e851865e88f42d473a90b4494349d39142428f396e542edf669d547d9e69cd165295)
(k 8 12 0x36c752545d485559a7170e6142479567524d2e31e4ec316e45c7d0ea8b6d8a5b6e461d543618932dda74f27e52c519a6930eaa111ebd9a8975845cac375428a9a3d2a29f010c342cf45ea268b0b21645c2a98e26c7dc9d0a891c2398552bd2e42a4eaa30c499cd274e43e9f655186498e144a168a30c2f56f0b15e9ca4c428b7ca8bda2a252b2910227e6a2049f1e6894a8f326d0a2046d93e470e794a54ea254750eb6b1294a95b3ad3c5152a4a4eb413e8ab2bc2f95f950699a88136ce74284791d4b3a8934adac73a6a50d0a4a8ad3ad3c9594525616ad8d79ed0516224239d426e7a27e5223eb6852b623c96a7c509467d26caf94a55f6bb)))
(br 162
(br 94
(k 6 10 0x10b3ec2ecd785a3e35e8e1971a4d1e653832bcc97b6e3e103273ec52daf7985a246d92e4fe1644cfe31d2648d4e49cd724f2316edb39d772918642cca0e761ca439d87714292342d6b3d)
(k 8 14 0x9b2dc3e9ce27d6b1312624c8e2eefeb91de4f9ceaf28e626927387d2d453a172a1cea12b4b52ae73a16fa2e2a117657ab44fad66ac316e47dce626922ac971a6931265be24254a98f893859295398b411974fe3e47eaf712e8952164aa9c108d29d0ab4292a893142be528fa8e451264a8ab29d12489525dca8e72bf492173d12b471f6336795a8af31d0a2bce74aca6fa15344c7c2d4954994f2928ec59ab8485a3e5f67a449474e98a24c49ab6bb1571f18696a3e8924e9d0e72eb16823ec70b9c66f13494b45194e30d7649c9f126d71b673aec8a39c5b951f64d8bb3e8f3539743f849b0c7998685ab893556922eca773df6522168fa2463b1473a16e2957b889356ca66a81))
(br 170
(br 72
(k 5 9 0xab2664e8935a9d48d16d53dc42ad5399a7a34e8f9509d70b245d90331493708a754dce1b59335)
(br 182
(k 7 11 0x55b846bd4c55aa69395e38586a72a6386829d13791aeca9a6a1d682c5246193530d2ab9ac04a497a6b8c7579131122250ac3209270bb238ab29c93ccb0c4eb5c2aabcd231c45b9c49a66bd14eaf26e5de8757286998fb4ed25c329)
(k 8 15 0x55d331df1335c27eaf2724eaf08d2394f35e2e57d04a0b24938855daf46397d216ae3ec9557885738d351c6394955e53631f69ec9c55a974f538e751c6988f17477b18c38996355e9f291cf334987393fa0ccca78a773cf499875ab8d3a4ca53a40d474e4a0cac28d267562b84156752be9e26cdb939294cc3ab0cb5898abca44ea6d4b6b840cf454d27332ba2ad0a156854488d25455a1527292ae539534be660ea319ea7442a8e24ceac570875186a7a9cbb1ae9d2ba2852e1565514275186b5215123ed275391349cd74e842b0d77291332ee2640c3aaee9f4714148ec62eca7a795793cf4234aa274ea42c04d395)))
(br 150
(k 7 11 0xa3a546194e1d59229d7b411ce998f35d98a1b7012da48a8ec3176af2e69e2f4752e5af350c344d6a214952bca8c4c3aa6ad73e8bb32405b954a96b632ba2d72a1f4eebf8f351c4caf1b61d52a4fe6ad7b68c326a429d49aa057329)
(br 154
(br 167
(k 8 14 0x13731d294658515181923ab93373d8436d4240e8e252756b9295859236cc30eb47186bb17628cead72c2a8b24fa25d47324bb126999771349c63a52d7206af34e548196f73a4e1ceaeaec94abb712aeb9abe36d7b0125339619295790b0b7b9ca5af6d0fa6b8c7255176191a39d02217514f592911ce36e3e4a4db4997111f47539714e54762b8427d8a35e7a386a231cd72b4aeaee522ed611ce40cbb52d279d28ea097fb8947b0ee42ed562ad4e6923e858bba88db2ee529ea84eab9)
(k 8 12 0x1a7331571f4a44fa72c51e64e463a4e665ad5b1e7538f9714e58a1b434ad55d94db447dce42d1e2e5765be522bb293245da1627e527516e5696a3a9a44a6a6a59539fe744051e42e52bdb6b5c27db65d9014cc42d574b7389718e99dcc45d1f034995f11a649013e9334a4d395266b926646a454239d29252c957881e5455db50b15f332a7291b6bb5ec4c7999256c4f9c2649b677ab84f976b92166d993538f8754a4ca9f49ba445dae5424a55e2a66de54648a0c8d866ddb461b857b27))
(k 8 13 0x103411c289ca470afa51d7b750939988924cbee1449d3e6ba8f9514151d49be83eea72ae19493342c6da8e4af4b295ead430d9216f332168928f51708c75e89b2042372a7d1864091a5edb42d52624f2ae194a54978e7a3880a36522aee1a0b1491917bc8e7ca95764853b84d75e88f31d2717d70b0cd7186b9a0885995b8af4618af35eda3cd73411ae648c31e72794e150a1a44994e5d14b5bd729b85ba7445a9ea6639d4498751a53a6d47953df41af85126c2df493e54d225c4fc9c34b0c4bb5c61a8eb93aca4709ae29cab34af56a42d232af292ae57d058b3d))))))
(br 128
(br 70
(k 8 14 0x1f5614c43aa4452cd2b9c73d85534797145c79d85799b873ace525513e5f8af2fe6e2be520aac34c473c751e6d0ab3295324e61cdcaa5cd9d0ab73a6f610ca4dc6bbd3e9532a71f2c327b6832cdd221acc90cb7198d744e92744e5232c57a3c5faae3a85129ae99d9a84ecc4afa69291cf8d2163ac516e5795d989352bc248af73d74fa0e62dd1e551b63a9529e3ee4e45cc3898552bc853487dcdc57ca4899f68f1f6154d394957a526e94861b9d1e6d1b67da163a44ca7cbc39e524ec9cbfb6917092bea3ca7cdcab276621ccca9571d5352355)
(br 58
(br 142
(k 7 12 0x1cec30ee2ad4242d0a872da288d291155508934894f332b0a5c4a92e645436f1999eac327ba96f2265a31cab42e5431ca7dc54249d2a2e2a12e2956b81de2ea12b485a550fb11422864e29ce642914535614b8b739a4e29e39a4f75112b9dc4478e74bd866a0a3754a98a7d)
(k 8 13 0x11222d8f6d2da2849dca9a44ecc41a5318b8c75a916116e71cef334e4e870a7cd453e6a94cf54228c47a3e7308f6da5d122173d53453e6a24f61142554b513953495f08f8988f91d3c639ce4d6532716a93cbca69291b6c72ae6b1fb697520653e6ab532ad8a5662c316a36d424d6aa285292f67a6949da684fa9c39a849d214d25344498e25cb52064ba851f3508a5aaab29b694d14e6256b3598b5c4b9b6698e74dd6e14f738d2a9cd4b0a634d638bd29cb529a9514644cee1a42adcf6d20731a78a32d6c3356185192e69cd64e23cb095453ad429ec3bd18e47db48199294cb44d6ea4ad35ae7d14d62927288b33488b9b6c71868f22698aac9390b6b9440b5426553e4c54e559a66a91))
(br 94
(k 8 14 0x498639052e24d462dd367d14e29c93638691b51e29c7d94a6ea107d47a6ea90da3e9131a4509c58e30c9728c8e98ea12b445aa66e1ae284fb6d948d457952518bb15ea31ae9b15e2beba35e5a15e9b3ea24148aaa9ca8a926cad98994479714a4289ce1cd4238cd428cb4fa0c44104285a535d4b485831104fb6d44ad4aea4e45d922173db8828e64939ce23e8f618e8ed4a56a8529e4d9353cebaa688f284478e64929e4d9c4fa0e55d9889b2d32d2c28526eb0dd43ce6eb0cd63a950e242835214d20d2550aaa9224a1b263ce4e8526e3cc8a23f62958e8552147d9dc890c72adcc8ed3eda192850f3b8a566355)
(br 100
(k 8 11 0x5744f9b494954349566514fae8631a8512a8351551d36a8493a3a36e62ad093509274493a1549d1a87d35c3e9ae891369d1e6ad2281d13e63a24cb450aa4d542206554ed5489885a6e3a5752d04de667a9896db0c76ea42c8995f2924f1da289b13643c7457ca6aa8508a938c79a935aa89ba69951374d55435e6e63cd66249d0b23ef324efba291345d0b11e63bee3a1ce818a74f127539dc4ecac24a6cfa95)
(br 142
(k 7 11 0x8923cb0a6e7d2b421d22c52e294873dc4fa1455a62d1431d5622d2622cc7438b8d148a284728517d1c895c4973b888735c508774a9265229ec326e9312973a1c6ba2e42a7c53adce6127172af1309550b9d8e22e8555974154da3e9172ad5a0da44956aa6444996e55112569168a2acdb55424d3643927aaca4799ce55d150a69)
(k 8 13 0x1dd3d1136d0f33115d5b4a2910ca2a81cd43953e832926510ca69488ab0aa8f0d2c7b68c70d2ad98cd4b68fa48b1436cab2889f1c9272ce89dd4d2852269390b44cc8ec45095b795845793a2a86a2bd0b9518e32d34329cf7d3493542c32d357d24e5095a4ed0a69142428e7724dce726c9aa3eaf15ac3b8d1426c9789f79abc5095ac31a6285ce39e4f13a287922436d5e89a16da15e63d14fa1b457956651b6329f42a83536863db4faa12b450a164e8db31d5a31caa1b4ad1a9272b4cb4522e368554486d9553b5524e4d89b1e6afa289baaa14d329))))))
(br 133
(br 129
(k 8 13 0x29e9d9273be7b351dac50d7a78d749d3e35e3e27ae1263351363b523251cec540d4c739471873b23f4fb48d7939275189b46873b847096a55cdb9ab5c4ba6ea6276ed27abd2da3b66249d479e9df35b0a3c98893d750a4a8e139d6a1932792898a775d24f4d1af25b78739d4caa546dad4c51cf25a98d7b0a745a98a314768e79aa46624d8a747c53c5d86ab32a27c4fe2c73d4d6a54d8a234850eab52c66bc96824ec24c877394f6197555dc4a1a3e16b9929f795867a6924e55d047797e8d18a53c553aa066ab9)
(br 119
(k 8 14 0x5bce14ac70d1c2e6c24d653331470e64897343b18b999a8c648ab205c2515616b898d15354893d177355cd2c4f4a3a29354894f515733f28e4f4b9b1941b78bb5186199345167a2ca696514a32e67f1f252514ab7092223d296b8814d5721c34528a94b0c5dae4a2b5e3e2324bd1425e8a23d86ed2ba2ee8ac90e13268b410c3a2ca50b5715623ede324eda2ac25165230cb79f892a744d6d2ab187611934527a9aae49aaba5167b295d88b2e49aa9b6129f2999cec316deb09295f4c5ae9752d67a2d4c5a683857651aae4a2bf7d2c795146ca98652d36ed32a7da7ac9186205e6959af29a2d24898a3a2a760974564861d14959493b186998c94d947291368f116ab0eab99a827cd51aa1)
(br 121
(k 8 12 0xa98e7be8b9a0cf49d9571d156be93a235734d13f8e8ab17eb99e92949eba4f5272a71dbaa14519662e493bb51649c34a7c229c35d24e498b724d1659d365247cab5ead4244e14e9952d65220470a3f29a688913e9fca63a95286989275f67a49c48a268ea06a62271d558a5aae691f425ee76d94979545290622ecd250cf573351da34c4aaec5e9864f53f271372f53840a3a649e4a5a4f1314f296b87f5248f976a5dcd194ad6114f3d7386ba7c64a5244cbba0c7c49e833f5b9411469f2cc5caa57f45)
(k 8 14 0x127145a4a3ebf23e4eadc5852f1712fa2a7629d17508914982d53e8998648d1470d4e3ed31225589f13e5ec9d4e1368124e2df27439369f5f89889da38b38ea5e2ecb24e27d2e2cd4620c4d48b55a8b1d3e8a313d28d5647885a2c744e97f274389752c4fd33a793527f45b0a57311472708f9aa8b1d48b9c4e956398a33e93f48893176a337848a8cab478bb244fe17628e4e5367ee11763f946b90b393a964ed469fa4419dc2515292e64f1f0e66189d69c5d3e27c3a9564f96b2e5769592748d3c9ecfc102bb252c34fc7c988dbb18c52ac958e95b174b8408a2c9d8649d233d1a6a2976ad24aa28954894561a3a8927e9b5392914573c742068ab925228b298f88f97a2ec325e4fa6d6efb))))
(br 129
(br 98
(k 8 11 0x9bd1c6da8e4522e2ae8e8d1496b48a167a13acb4a8ade3bd5b91a2e4dd172dea7943a9e5473a2f71a3d54685ce39d2791846d5465a7e2e1d553a3cf426d3e576725753126361488c72da4dcc527918a724e9b13eaf978a311a48d8c49aed3925f2b9d8a9e24578c7205c35d262a989f4d88d57cf68eed13e73a4e27d362ec9f5789f8989f1ce3d8b54fb1c31d3e7389f97dbc4fa4e97d4dc21c2c72469ea8ee746d3457849abd22244b598828d227517251a35b61f43a91a40a44a8a7ab97382bca74891232d2a9f09f6395173a4c739474b54e8108b4491f40aadc335)
(br 78
(k 8 16 0x29c930d2134268e44f9a6fa1c469a6cf4498de31c6323ce75a88713b29f6dd093b51f12a48c751e8375969d4ca97596a1495112ad8ab2ee8e1be665f553126a3893a087dd3ea6759ed546391e24e7627e4e27e6247e265b4708e789ad4ea10f5d1c36d13627cd3754289f26c988d29192bb46d92f70873a5ae114f45d2f70d54ea26ced0e254d47aab850a0c6e139d2a244e792a043be5a3b49b23f2d429331ce8fd34899232d4a8a0a5f3325e37a2f47aa873cec53c5d2f92b241a5419ea9a3b53d428fb5054d22e37cceaa24eed39e4a8d)
(br 83
(br 64
(k 7 15 0x17b3d036cc44d9f5da0ef349b461ab48faf67a1f46d0f33ea248a1da493264d97c7386d9e88f44cecab351c230c35916e12f67a17cc32e65a2ae9a15370cf477ccc7097347aa88c97f5b1c34b2a6464d73b10e3ea625c8871227d1e8da96aec709728b1224baae6a750ea5e89ba08ad9d49dbb45cd0470936bdbaa144f8bb1c33347cea28c6744a547790e4d9274889b8b9434f5cf25)
(k 8 13 0x2242ad121155a176893ecd43cc9f2467ab528e1bc91ccc6557da891347aa8a3d448996a1423d1fa888528f3744a546393631d3e39d0e26d5630c4fb1c70936ab11293a3d0a186c713f3723c488faab9a8912164aed27647da6489472a69f938d710e5cb9c48aac92a625d917a39235bc55c5e7a3b63e53d3d99b0e6a1bced11eaacb49b973352de39847cd66e22d721ac7b63a7c63a3e45d723ed1e93091cf57247a1dc27526a4d5334ec3aa772f1371728f236393528445a249524e732768fb1e6e1f5251de7555b24979179e8d78f8a3b849eced2f16b7093daac5c27e7b236391f1cf4f2a33126b3b187270d72be7a8fa6673126618934f62e91b1e6e4f4ad28e891c2a9112154d23e87d98cd41d66b1927a30c8976836b0e4630e2f2747844b848ba6d56bd))
(br 73
(k 7 11 0x57966c723c4797f3715e123358993598b9c61a4a5bd2598cbca79ae35c599aec73794f1cf47173174dd5e28f3526ac7227170c39ab5d1e53e5e102d74c57f331c23a87529e812adce2e65e1d52f5faec2b5c23b42e683754299322c76a84798c370d446b91e28d8e284a35c956759a8c314f6dcd52f928751e62e5c33511ed3123195a8e11d52b1f)
(br 93
(k 7 12 0x3bc4797a386833d1ce6bcb440d347783ad065a384a8d04a8d1eba39e7a28e76a7aab25e8fc2a14479ae2253d9b8ed1f5564f57258445987372e46a1f423dc28911276993512287d1465693e8109f778db6b97e8f1deab14255ae4eb3528e73951648e75e847b84b9a08e1325413a8708d461916759ad545789755941276af9b89ab5db62bd3354455cf5cf251ce27d0295)
(br 68
(k 7 13 0xce97cce88f34cec2b4aa6f4fa27dc24513e2455650d46652261dea32a913968da069639ce23e4ec31cf13386ea75062348554e4fa1547548c944f91e57556b08e11cf6d745992db61ba86992a144dcd22b539b686f1ec751a522b524a36c70a7e6a1467da389f8ba5e36c7d3848b9c36f478e11e6a39e4b1a3c96c4e6e53d3538427dda4d62f13558e11868989f2bdc3351932517ab5256a71f)
(k 8 12 0xa31225f07d48cec48d4427d2228d0222c4dcec64c4d1a6526e27d425489f408d47993e408f3549424523e9ea7647d43a993b39d564f5732fc57ab66e4dc9bcc44fc4ec26b25a9e89fb687d2696d1f469384d62ad4723c61956b09af0a850c74192e27d1e23c77aac9f4889f23ca111e3d8a14f88343a44ae1364fb1d371224fa3c3bd2242aacd6b511a2bca1348a120c9bcac50753393e851b24a6a7e621346b08d57935558942355e39c8d558e7519549da1523250a36388fd8c77d1c9ace51e1f52e19c63cc4694f83da3c972a6a32de2152b6388b47a7dc22347923e98a3c4b9462b66e1ed1f27146e1438a128e8f1ce9723e9f8988f18647acc55a848516630cab47ad4478c3598c350c952275)))))))
(br 125
(br 139
(k 8 13 0x971618e93bc2a14534b9ce55e2ad4d488db2acc74dc943f953b7a5a4c69a386b6b5126a087fa4a5a4e6ba2046596e891269d0936192734dc25c9d49392e1368929d5e63a16aa14ee10b7578734992726d4f1d15e7d4a94f29ea4d7444f525cd342bcd25c9c3555aca4b9a92a094f5065a25476ad6ba57cd32bf751deb529e98a569b1f2dea9893618ed4894f4c49393653c7450c9b8ee150a24ec99288924e70a9c70a749392d55dc224d227524e30d4e4ea16aa4e49b0c393ca49495a478b74eb84bd5acf4538754e52e4e55e4d8fa47c9f5c88d4f52226f611725b89f2dd5f291b75b15e55cf63ac5)
(k 8 14 0x55ca94ec23c7f5192ee71dea0a7e9b94d93abca5a4e9badc9394b1ce64c9e8a4dd6a2ab4f57c5796b370afaaa8b2728a6392aef4494f3bcc715573c9c1ceab374e95f4dca5abd27291564b8855796e504aa96b294482deab291cf3b4e8af23c3f96f3749ccc61a5255c76c9d5e28b27253375baec948e749c93996e62bc739023113f2d0ba8544849d2ee71cec70e776abc4995eb7a7936c526e16eed3245baf68a2aeab2bf4509fa2d045c8db2dcc9a2bce9a15ef31762deaea5d06a650463d3473d167615e6292a5ad7458d8a3cd6b4d13e49db6498f32ed6e15eb764d16531f))
(k 8 12 0x36cb313f4bc5c4d66e4dd6a2744dc9e8ab71273993f51c9fc5d56af1862e545a08c3a38ed9b84dabc3996f511034793aec28d122553a1dc975d82d66eb7116d75bc44976ef3f8932ae44a5cbb186a31425dc9d3e15d2712a8b8772568e60ca2dbc4ad1e4e890e652dda7f11a9324ebb57ca4948bba28ab2748328449a54519764e8af419724a996e64a4ba92e7515e852a6aea5440957769293b70b453b8558bb2a6a73512a5ad344aa7e5d95e30d472d2a64f82dee67d24eb9a2e8227c81618695ad151224e9f28c97102bb0e62ee525cabd5b1f)))))))
(br 129
(br 146
(br 92
(k 8 14 0x2f755098a6d8e9f2e2910da5c58f392a2565314f9579589ba7db661c2c6397f3b2a28f95198c8c205a1b4923a8cbc2885b3488bab699d3ee20ea390ed1d69eb1dc495971aa8e7ae9279ea06d22769ee944ddb64cdce9d14fb895240dd47698a2067b6930a116e223553390c59992750e3e215819ed76b208a4edc43a91a1558a42f0227eea8113ea998c14bc87535c73caf42314edb8899dc69239e62227710cb590e5051b647c7247d3fb88c336eb275122b1aaa2fe163b53d4994962a344f86d155ce4f58681b48ed2ecc529f1f1da628c5acf04565da62dc67231499a3e8dae9710e4738632ad2662a347684fc7db649dce5646bdc61675a8cd431ec6546aa9c8ab2fe56415515d89d2aca7bb453b0e3e47ca72ee7a35d4b16b6349c6ba96b18e793dd4205ae39d7635ec695da446d461741)
(br 152
(k 8 15 0xc336cc520a43a264dd5eed20a64d4473ccc8589d29c6da3c58aec63c7d3326b516b859bb485d9477ac485d45862735324c9aa3476a6ae726ac31da9aaac42f16a4a66c92164e98b5590b4d66e5c462d752d4e6a6b14895145c47c7d5f4f21663869c7d0b618c339e261969f22e858538fa9c29e164cd56e713576b1d2249c47ac4a725ebb1cec557dccada3e85881234c910b4cea6276de27c939bac5ae42c42d3ea8b9c9190b2748fa9847c2efa42d339bac485aad221b5171931f57afc4f98a998a7858ed4ccc55752d4086bc15171af0b1ae8bdbd1e48c5788553c5c4fb1491ccd8e25e85ac4db216aeb253a16f8bbb441b153342d569b)
(br 72
(k 8 15 0x47d0b14e2b26e4d5398fa2f5f10247e6a6d5244de0a91850cde162adce24ca7639358b8ab31e3f4f13748c23e6f0b779239788d7388f10e3b5359ba7c47a9cc78f89f42e2f5926a45eb247c32a1a5466b051da55c5e9eaf0a78285d9d66a42c9d6489a91e4e943a9c2dce2d28fc14a8a5a9bc8c2bb7d9b86f4f53a47933a9c2c85aa71758b5c9e937859ce3b58e2ce2e159ae95323ed30b2173d2a7336b9054cc9cbb45a5af0b4d8e757ceca895164969545625a49ad446194db4aa30d2d24d53f1f7689d564ae9635116319738b4bb62e535532fb810814d66e86935a9da44eaa64adce64d241d53e5256264d4617270c38f8c35592f26a9f12e55abdda5c497ccc23ea2b1315ce5a463c7e2f13)
(br 172
(k 8 15 0xef42d2f27a39c8fb791f9b90542ea63b51f6383b53ec722f6f2164fd4d3727216273578fa5e42e2e738efbe8a71925393f1f6391f2ece71574fa3c3b63ec7b78c726a34a7ca71625d8c92ee3e770a11a53eaa89f5de548f845bbeae6389f47d465aa66ab4b66e24f1f1dea7ce44494e76a7c778ef8faeea6c3127abab649e7a48c4151749c7d336393b21699b9cc72163ea3ede1b4c72769ed5c85ccc8fa664f6ba48e7256d33b491fa8dec53d33ba91f39ea3952a245e3e7722f2da98bb29c4796a99ac44cd7e6067a5c551a7e552d9bb5c47d3e0896dc7cc563afa4ed1f4bd171dae7b79051ceed26a769ce97d44a8d6ea7131da5389330d2f8f88335d331ce76b1ea64e51f20abb22ed7478ed47c2263ec720aa32d482ccd563b4619773345c9ea671920a76c7e6eaf)
(br 62
(k 8 13 0x2f33b35b49544326321ae81296c9b48d8dd569a48a1144b1326a335117b1885d469e383199dd949d90b2c4c9b48ed9c90b8cdf4b4ab64e63e157698592342ea34122e3b4bb4e48fa468ba17636189b5a4af9d90b544a5a82546468bd3c85cedae42ce0b228caa34d2174193ea45798630ce74093b53485d051a2ec918d7859b70d0d785dbc8692785df442dae35d8693cdd622bb0b217412171912776ce449a47515ee0485a2647c97a83272473b1db135d863d252d29e9d9358990d93da489d459206db489d2934fabc2c9ac7c91a6b3321664d45af95)
(k 8 12 0x16332248ee3492165dd046b90daa8a4b24d758ca4d57224d53bb890b2ee83692869b89bb0ec63b4db3255593893b249a9059bb5e9e31c6bd4e275113a435da2d48d5e8d7226ed15d46d3485af6e24ed1329a9dc346ba4e9d1ae53e7337588b888aed13a769d4499da3b49db891f24e41bb6828d2262269db7822b5c49aa55d9bac42c5ae39d0e20d3635d86812ae0476aca7057a26eb1276ed2f70252d13272968c344f1a6d2e26b92735eea47e7357216b5a09534cc36cb435d621d48b9548da08d739cc3a6e069269))))))
(br 140
(br 98
(k 8 14 0x45d852664af5a8113e798a9d6517858e74ac73cb539a3d74c2873a9dad40881aecf422d3e266814e8b34a912899174d893578db1d46d9e68148c144893b14ee70a74fc9c5dc7dc34d20e738af558cb2ba912bd139b95d26f2726d134089f08b48b9d1eb113e539374fd1fb19654b6b227c73a0f5d18f2d4e69e39c8f13ec71629b9d99513f7512258d766227cab127052c55e31d3389cd49ea9a22eb3ae8bf4d94789859a6e6d1ce47a5535578aea0a6d17e8126335488c71ce79d74fa8d)
(br 158
(k 8 15 0x1342a8dabd0ab5d8bd0da2aa054e2a4bd498e139c8d4ee0455a3e47d8f690b1369525ece449b125b68258ed64de8e49d334deb35d34a266814e8bdae8a0a249697abb25abaac49d32d946149d369795056940937267536154d506ea131baa5a4cc914ea044cd7996af6ca750a2ae8554c453a66c2899cb6cb595e95d6168285296999a5558d2b0e6e639574c45e569708e1b68a7988c498d96ea31ca71637091798e4cbfa2ebb3506d3a8709d66a4d48f2ca9d2baab1639acdd6221645d3939d4c5790aab31ca08937089faccdd7ab5)
(br 153
(k 8 12 0x4e5512634156498a8270829488bdacd94a893a30eb38513754ea2a0957acdb4a3aca9c8d73033ba0c345454f82870e5463551caa1493adb051c2b5a0842daf7753c5066e45ea731b29954dcc2a1450ef25aea23253b0518e5dd079b94fa98d729edf651e65ead6b35d1e68b875255923cd1711f3b5888ba768522e750eb7513ab5708f3276b594fb0d942c4eb7517ab5accb4bbab25d69e8995915661d3d1312685efcbe1af0d1ae9cd4c89a3c61aad1611775073708816bd4c6baa68f226ab3a96d58559192a98e75d8d7324639af79bf8c354de7751ae5e5625d848b1d4f392b62c4e1b08bba995663da67735)
(br 133
(k 7 11 0x13145c9bad34d2b22d66295d74caafe4695d4d482e34da544aecd6d24dca0d343ecd6ae534b12af355ab5c8b959534a5cd5ae9d93508b9ad754d98a445d93554c9d23dae4d53b5f8d78ba6c5766e55d1e28eab26b6113e5595951cddde1ae28ca7accdc4faaeab8f8b4cdc9aaae2ec3)
(br 143
(k 8 13 0x15482a6b6d14e3a9f44d6a69bd649c8da45d5353ed22eb35ab9356398514f355356ae113e53893638bb31c5ad4daf3113e4154d79905a386bc16832716a8ba7214f052d5356b935256621170593a4453a465a8a32d4b4aae8116255d4e499ccaba8e8fa988b176a323c9715a22d2623ca326a955da7c51939ad976a58a352eeaa79b87d41caba6e415179fa242153e83aec42a9d5629cab24d8ec325a51d56146c30da8b28ea7828a3434b5a08bb0cc4794e5f26e5a9568b9a99322cb10be9329e2eaf)
(k 8 13 0x49d575749195d9ad3c839ce27caf26b079bb0c9f8c32c7379a8bd324b4aaf359d93591a9c9ca0f41186576b230e824dc8f5e8b2cdcab648a6c8c73a46952ca969d40b6da1b54f98886934ae9bc36a9d230558d44a88e748b0a5752d1473b13b48a54619d6ca5746bc5e0a37b172da55ce4a7cb4bed766a25b6726a7511e9c93796ced6a2ca738e79ad3c368d7519314d6af4126ec292d57523b29bd5749bcb66ac35d886edc6d1c3071e6af0a316295969d4ae9654357aa0a14709362448726f6e0f248b1c822f49b368c0ceca8c9d0623d5f051c279ad49f8c3de8e7368d75a863b867231d1739e5a5f577aecd54f47))))))
(br 134
(br 150
(k 7 9 0x5aaf44d5aeaf26aa0899cd453d069ec31475466a326ca656833b1364ee82266bd2a218d22b19ab6c998b512a5ab0d62405515057a4ec9564c8ca88fa07d5da248a2a28917ba8ac4b094fb491f51ea365329550ef99947c2aeba128e4ed04b4922b08c7a0d950ae1)
(br 164
(k 7 12 0x2669f96a4ad546b8e17797e3bc5fcdec6ab907a58e12fe7f752ca2e66a4d5c24d563511ae5a5c226ad758e0e5f93325f651c3352d69f1f03576a021f4e158a72386d23b448b86a21a50a122b11b6c926a99b852a1a491a6ab15a85cbb49da46c92d2db20eb9b86ab27)
(br 156
(k 6 12 0x1052032f1225c92f276a3a1c28a9a29ca333a02214fac32dac09225ca7dda2bcbf15ebb2669d2c5b72713b49ddb2b16a9786da9e50db458ad2912e66b1f)
(k 8 15 0x22d6d246cadc477a7e55d332bf474064e8993395d849faee27e6be15732fec62aa51d55c98c945942ed21664cbd76de4999475572636c9145942899392728450a2450aec938991f95da49992bb88a25d5622bd422246506a329574cd124cd2abd127449334ae74b4d95c26f513112e12e24687b7095470a5470d9476a8522154b891f49a3573512664dd3fc092bae8b2ccd2b49c49e0b5db08e12eeb193f6bdccbf18699d3c2d65e416671326626cb52fdda35cbf85c9c708fb2bb48abc9c9bc8ca3ccc99a5691d946957570cd493a6a29c9dcce4695a56a34d09fd5476ad6462553f2d63e554aaccd4b9593f5b4bbb5cb5d3c9a9579790599c4c499772bb4899cbc6ba264bd072bdc23b5732b20a51e271fae8a3933b693fc29815b6ca53e6b1f0e19a8d72e6ab2329e58d3bb2933aa94f9acaea341))))
(br 150
(br 128
(k 6 9 0x2452f0c3768915b66a97c7c3b67658463922db32a28dbd488c70c761b6b9e6a2d4b0aa3353249ad365f1309ab0cd3b258e4d53126aa890755b0ede35c9a9a6c3b08d726c5ec9ea723)
(br 137
(k 7 11 0x2b30747caac5c4faaa95ae423d8653eba4d4c9556d24ee6241d7b26b69a8dbc39cef23c4f8eab99a873a7d2b5a8ef276e745eea3bc39ceb3515648ad6ab611691cf619a8a6aaa9f2ed2bae9615e89f54cdc779862adce27cbb16a9128d5f53)
(k 8 13 0x31c9f2926d8bb9dcdc2a5411de5fd2572257411079ad453125f4918a1c349ba94f9ae9d8e384b918abdd4531b78e153c4d6c63be764ccc7a7b0c39e765569eb91de5ecc6c23bc77a92c3123312beb929327a9c8c4f95e29f35618ef98848ad4939867518698d9ca7a9a5052fd49271dec33a941b3e2d8e4d4c326a505472f3353ab1d724ac63973591c36913a61973494c6de15e6192ef314fb4a9363159389692eb59c794fb18854ed1cacb26a6385274e5491722cb474794d9fd64a3cc66f1f0b34b8bdb2cc75388f2745aa6ed30833ab1c48acd3e31d370c72face50d3d5e3848120e9b9d8a727aa4b1d539385ab84aeb4c166814895ec52ce2fe76315169b9882a53ee709b2f89f3a8939db1c9aafd7317)))
(br 128
(br 158
(k 7 10 0x35cc326a55d87590756393526d564ecc4c093126f35aecec4d4ea4cd7a26cbd988d79d8d326b75217331cf4b1373914f5666aaad45872315991cac91a6e1a47690ac74dd7a10b588c748d7ab51db55ac923217612ba91cdc73b1e6b27)
(br 154
(k 8 15 0x53d632466ba4f491ae8988f93d84ad8c7a995ba48e7b08a9c9c6ba4f4f44e661764dec32704db1e9231ec34fab8a9ad457d862bec391a262ae3ec729e53ec357b1e54a7a3e5bd5f31e4e1af2349e9219322d872344ec36d0c76b845d5ca5c5c63c7d2b6192354cc7217379392b1cf3389d6491a2e24eb55ec6bd5e6e45c8ba3ebd6396355cc430e465662e5562648ea617c8fa26751421d6b2bd638acc5cb6ab31355ce44694f16b61ca88d48863d3eb26c57b23c5aaacc7988c75644798f3326f31898f32faa9a3c859af372fac793913958a131ca996d63d7cc9959458d750cde3f5d047b0cd726e4649d4f8f933898a7a277123ec924653d13b8e54fa30ced24e514897b55c48ede8f54cab31c8f95663b26625ed57246ab23f5323e47eaf371734ce3e284c924ebd91b1eb351)
(k 7 12 0x21d6d4ec8babcaab0c47d13aeac42a759ae89391a91d66aabd1558ba3e45e274d2caa493710f272ca5a8b51a737589275e89d64c5c62995123653162e42e4e89d4ca1a5689ceeba2ae638eb6530247d13ae981576ca45cc9baa5454d622451ac5a68910917697b170c98bc9c63c4eab31)))
(br 160
(k 8 15 0x4f4b91af3717e6b8e7b4cac4bdce578c74de66584d72bd762b76154ca8cdd63131c249d764c5274e8e129c5dabc4f8bb57dbd5655d652ae9add449ae29ada44ed74ab97155eea206d2126bb6f5c96d24f572af4b1733314638535ab8a39fa9699dd427d0e27ce649d47478e15598d5cda49398149dc249eda13abb35eb35124e4fdae49d735da9843d1c95a8e931aea710e4f8abb5a269d639274fc99aaf9718e5edccac9aebf15749d53811ae708ca9ad4479a8e6a5af5d9bc7cb1a864dd43998d74c63e55d271c35d9e8b123f534dcbadbc8fb1e8f17)
(br 156
(k 7 11 0x1312aa9be0ca1a4c26e62a70b99b931b2b147698e314b1c19592e25497b314993113a6d0ba911c293b1d4f3d1226386d55c4689562b1e629a8a9b1e6f4718e2be62a18af9bccc8b92f49ea2ad849b1c5755f3799c4c619466993e4f4999472745d4e23d1729dae66ca9262932e29e92799a744793ec511e4fa5ea76393329c55ae57f23)
(br 154
(k 8 13 0x55c18b14559423697a468ed23f9dd099d2358a47d634cef3591466392b45eaf612aa32a89328ea23f53584c73691f2e6ea267131a5988b9b695358ef31f1934ecb1d85da4491fbcc5f7223c6197258cb9c98ab2e5171f1da99c4c769614788b559731718847c5cc9c7d7b6932a4f4e118ab98b8ed898e147c22f725846313b48c8994cea348faa69b937d0a2495a2e1728b8fb148ba3f791712863e958c9dfe2f3dacd744495a2a453e3e891d5c24dc3aa3c76b1c8f9548fd752244c53e3f310a98fd657a44c61c7c85a6631cab8fa441deab29ec78f8c391d654351)
(br 158
(k 8 12 0x1df2313a85c9c498b7d3502534a7acf4bb89531f24ebfaaf1714e939278b92722fad369275ed84b89553330b93933958a73633f4ce464fd572af670a9abad65e69a8b2863f5917eb08a72c6c75c461927cc964a918623daebd918a9a9c4e9566392cc08c32f6d630eb26518eb7d3e3f51172958c315e5c4bb47dbc51ddac72e253ae63e3852713661aac939272a54ec7126b894eb926249d7b618bda49597e0d736d4793d84bf8e19bd662e27ec32bca9b5cd8b425c67eb918e2057369186a7d463f5d)
(k 8 12 0x45ca7a8e6367ea5d8453e4653d472a63e51d714ce2f651da998ed898ed51e2f5529689953938a92df732d6bf8fdb476a663bc63d8c77d5c8f9534bc6840c9c62d5d4bd285498b571994092a54c9d4b18f334ed3499869bb62e29f272969fc4ca196385a8f17be85da6713296a3c7eda2c669e7ea3c7c48aae99c5ecb6926642d47137339189d316265ecb1aaf4718e57b145797f338b8c3316a3ae44eb1ca589fa7a9b6f296abcde3f752d25197d54c932e7991ae63a5477aa4bd918af09b5ebb4c315e8b4ce2618653a677312a54ab4bf316b7d3e3f51))))))))))
(br 147
(br 105
(br 131
(k 7 12 0x1292564a5de47b0c8748c94b6c94a144e96214f23618db5bcb4a2a021d65a474799b7293b8db42d24589e6254c76188d6d885a549d1729723a94934691523847d4a9dd6f1f21a438db8e84ab0c85a1cea4a51aa1)
(br 128
(k 6 10 0x8f8a12fd0f0b44c4152245d0e4dbcc146f34fa34449336b8cb5f8693ed4e13acb4ee2eb113585a268b90b14313398a14393521cfab7023d3f0b12b139a9298689f31e5631e2ec3)
(k 8 13 0x48cc3163250956189f2164b5709523ca361894b0c38a453f1f13e34919ab89f4299622c5db0c6b94e912e63ef30859e84fa768e9999636eaf170b79292b28ac313a912e63e1229d18e4ecf45389b4e97347061a7d6b298bbec3b52932c76a16ae36c6dade3e28b1f22f2d13e63c948f98e8bca5f7130a3274b928e9f8692de5745123538f84ec5c876586d4cc59a450a274a9c7c95b2c8511ea1929535849a8edacac37526aa98ed429534dd9650da45b8cb2867a6290558d163a45c79d755126b4594c2c5b9454ec48a14cb85a2e2ed6310b51176b1d249489f5bc4c50a9317768bb2342449b76a7c27d762ed12276ed53b0c9c9392c3334a4ee3b6ae1a6928fac5df0d)))
(br 128
(k 7 14 0x750b54b92b50a1c89ab656e66a19433d8ad2851611e6ba5843a54971458fa8656c322e9588b919338eacc22d3389889b0e3e8ea8c6199257c51587298f93f91857ce476d7457a7355142488bd5787561cf62e2ccc0d0c5d6b22167aa2cac25545618a34f96f670c94aa8b498ebec5089b32450d7ac38bb5c25f5b44d4326e89a861426f27e468b13e9b142a296b9a9378ecad8707)
(br 134
(k 6 9 0x3b4bf35d130ed24476a52896187b26cb328e46ef1da8f8911ac9b2525789f8fa24254af0de6b9d936a76193b36c4fc8d4707)
(br 131
(k 7 12 0x42b0c569473b08f61abc4db144d89f9d8b750a7427b3b2773361a9c5192b29d871f09f6d842d04c1ced86526472d1554489f20d4e0d6a799945a189b0eaa72244dadc2158630e0a64a7df63ed3513e9b1165ea8e4626c96a7c7f31450946575456b8fa4da246b93e9d6d889326272904fc7db629d871931eb1953b58eda0943a78c51069f7d8ed9189dcd54521457a523263e8909e8ee764da9d871d)
(k 8 12 0x47c870c38f9fc4f99625566c514648a7447c5bd4f33618a395853b0e46ef09f1b68b62894b9d334ec4c275663b4cb6d8bd6bc5c4f83fab476a7d5e205475c84fcf44acc522152af2e461a4476a6e4a314b72764fa9e3a59cbd4fe462745bb145ec946288327d124eca626414af17257cb442c7492a7a9d13e6189b11e92b0e7aa715e2de5a27e3ac518a4a8c31368315e4da7cad9689b16e4aa7c5aab4c9ae822e1462d74959cca62efb)))))
(br 150
(k 8 13 0x4f98e4a56e554b516a910814faab1310a9b23e58c944292a31d8a30cb9a3c74aa89f5a955898e1475365943fa545b92b552d5862dd73298bbec4a58635d37095b0d8e2556efb8e89bb0cd726e948958eade27011170ca42c7c9d9c235e82b126a8116e9d8b16b91f61ca5e62c6030d1134356253d19204b19a9233ed8112b6d18eb6d8c4a9339ad6440d1430d265596eb90d28bb5c458b148d862de2f139487515228ca96da4ca19e631c87152f3a7947a08f38baac3a8934aac44986d11e94a4ca726b013a9624a4a740b0c40a2ea291751e6a31c974aade3b07)
(k 8 15 0x12ab10be45a4c4091a35e76bf0814d63e2065e24e6ea729e5c89561845c7dae514c3126a4d3e6e23a9daa4bb25e7eb712a386ee0aa938e91db18b776c5c949021af1f11748d373b58830b0d1aef14e9fa5e1199da6cb918e4288fa9e764a6aec3778bf2a698986ef8bc14a29869fa6e1531d6b89126c4dcc53b23ec316ed78bc0430dde2758e5b8b711d5bbb425db6ef8691f14761b1cd711a619aeab935475422ee76b780c4cb2a925253b9fa5e2852f5b91d4a5352529ac05ae116d7126b70375f99650a5c3f8c3808cb82a9e2f0b2761ed8e5385cc7c8ecdd2f5bbec558b92ae3e30d0a31c58e2eb926cc34993548e02282f326ae113570c5c2a5ae5dc8c4d5c238535a2cae1a30c70956851566b95b2ed871f12a9a9ae4d91761a4e3230c63a6a4ad0db9a4c8995d708c34290d4d52757155aea8b4912361a865307))))))),
    (br 84
(br 150
(br 92
(k 8 13 0xd5544429171cebb6a97b411aa409414cea262cd4a08934cdc2408d75ec3447daa263175ec946b97e23c309f68711e439ec57aac3296a9f5d8e751d514f46b9b68bccc639af1f4997910e3dad42e8e1268bd9ea154e47c2d4ebe487a2643cab4f8834e57a27d8a46d2f2772720f0f21efb5d89dda462a7231559c0a4462841ced023e93b610d5c4d4493a27417389cacc23e76c52f5de20c2b9c2810818786b4891f5e93a930812f70227681b0893566a2c518a53dc21c6a210681b088fcd6823513e24c874882ea7691b089fa0ad58e2928124a8fd057eed)
(br 152
(k 8 13 0xaf0bf4da045d96a73a1c4792539d8e9309d42a4a31d015aa7c8f8bf57936ab18e18e81aa822917b2b1c4f956cb428275f3235368a2ec9f5ab84122c5738f39292324645e32e7a68852d5c249c3fc7c4f51f63a4c2768ba158e20d665fa9cb29665fa75f299123b2923a68a7afc659ae9524745196b57c9450e7a39379d9478bd942ed2a276e76296b591b68fa2e515cf4d8c8a9bcca2d34a6a66f992ac491953aa923b2923a68c72475528ebaaca47e7a8518eb528ea9d15f25945796a54d4da2ac47c9cf3d1474d89bac89ba6b16325b54516ae118b4d9091f136c55448ba46b192af4939452d4f38f8e19197535ca6c5cb2c7cb2c6df25947caee4b41)
(br 112
(br 144
(k 7 13 0x9b22d3329e7f11615abb99a4c186828b91699a743e52f22e9e7d9474f54e2a24eb1cbd09d63915da2ec6598e5ec7e8345040b557619655539471545db553b5517a31c4098532aed1218e6bc7c9ba9ea2286c776cd44cdae2826f1028fa9c40ccca789fba92f5068aed6394723eaaa24ed5e947112a728e9d65a146a97a34c4d9e42ca144fa9a91768d71ae4f9e49da467ab5)
(br 134
(k 7 10 0x39c58a6435cde3bcd75e93b4bc99639674f0ba515352a85d2650aa70a72da6e31d3a31d673323e589330c2bb448d70c2bda28b4af4cb202c7356ca1a95458f8f2db6318e872ce6a2ec5db5428e02bd16b3b9a9616d251d950b41)
(k 8 13 0x39ca79352665e4be82c70a7639375e8c7a38bb34e770f28e197492d6b2d466a2f45269ec7978cb2eca9ad24ea9a43b1e831f16a4c9474bca1a08a7d05ae504c757c6c5bd8e10ed71264db1d6a31c63af473dd46394eb5428812f463cd46558e5ea1463ad6ab232d65e86b5a8a3bec4ea2d760c7a3a14b55396253463da4aad4559998fb10a7dd3d2b2826394f3d91937132c718e5d8fb31e82d50d55d94163cd46a9965e94f2658e850651dd8eb58f847d3cbb16b1f39c3569eaf8d94f47c63aab3d8bbe4478ee5984f88747c3c23e1edb5d89388f87aec3be8a9a93742abd7a24c9d2a2a4c8c59c5c9192397923a9a822b30f48cb3c7c8b45236134352565fd4aa29dcd44993e21d2220d324e53b3cad44fa5e24e764bc9b257418d85f23e3e5843dd26468ba158eed)))
(br 137
(k 7 12 0x4bc8f8c54c9625346297a9917725978a7aed3320eb19db6c4487f5e962595594bd3562880af666e71b62a647a6c73aaca6a7677abc4dacd8a54c27dceab1066d9deaf5e89f2cda636c20d0e77c1c21e5e9dabc439569f5dbb42cb196293958e3e4866717)
(br 107
(k 8 12 0x4f53527c484acc949dd0576932769993b6396647c9093a1bd1ebb29e6ab1cb34391f53ca718e53b2cbf4fbe4a09124d5b618ca7a4a6f9188b4388cd1c30a43332833d538d549490a9c509817ca82acccd264d4a129b2112144a7b418f8cabe4504ab6d1e642865b29a12a7419a9f602bd26a4f6824891947d261e69a9f3515054e1c5414e88f9cf4509f9aa447c97a7d80a6491a3621e91d148fd4d377c85ed04a7a82f31e6b52542d6b248b561a22e7c8bd2ee774728b330d58be849dd8424ce736e8a265336ad46322471f22f3d4cc7ca2e25e67910bd91d443ce3e8bd064ab1)
(br 147
(k 8 13 0x13ed32cc4f9f67390727da646cd5106816daec40a022d5358f84fc048fd0438d45dac724a48dda8b8ed2c5ce282816dafc739015f8a0bb51f4058e505b6bd08b31c5d9edaa6d9414053e494ed21a61585011da80a8b415e89d50476c0532314cb24a6adec5f996491966d9fc92c3c739b632d0d97a934558abc6a9ce5394717e86a4b5158917629254667a2f4991cf4118e83cd60254c6a963510e22fd622ecc5408db494c513ed520e04a69f250949588bd2a78928695d3535a88c780a83452024f840b1d7a246bd27d7628a816290f45d7e7d162508c783a2f5976a6c638bb2fc514f94d1066da1c6382e8b56a9f768c73151f1dabb1463b5768fa1c7c86d215da3163e9f6a9351ce10f6963a02ed4081358e5abb44fc7c5aa6b010c776a9d324dcbf16a92d649b9454dda65dbb4b1d346d9f7351da738bb92b556291)
(br 157
(k 8 14 0x1214351b132c52024858aab08f28c83a7d8a23d072a70f29d7adb18ad30d573acc46c92cbd2251d06486562648924248a4c24481499ae1e43c4fa1e8128e95c858a51cc5998ed43d3a19c992f49f36d4ec727e9793e838a38790f24c76a5e8727d8e25ebd77aec405024053d7c8b1202a74cde6404a76d94517b211b70f768ed4f62ebf0bb5f92118a0ba915058e930bf908838baadda0a2a0bb469acc90b1483a8299a4abb6a851dda86d44539da56c8490a37011da99a03415e8a3b1c80af49eafd3243d332328d9a6c51cebb23292a2e8dafd62af)
(k 8 12 0x933b476b5480af48ba1eb10c72f5aa3298a3b436ac4509aa92be463d04ab81282355357c8f92ff355e9194cd636d1255d9356284f9748fb55f24c889214952cc6ab1487aedda32cdb2fc6ab15629118a47e822423924292d057a3b52522f731974746d623b4bd4d53213a854d5257c9f4489f22446abe61e35463bb63e5449aa8eb18c91728487ac5515064a5461b5925e4ae829293525ef34c9255846ac8449913415e8a751cd536c51e32e7588bb26cad9b74d06b4729b5314258c946f65ea38308e772534a2a0c84638fb97aa69a92f31e831b1a67994d24541638f35fc7dda3b4a6c04c4a8ea994d8c8bf54d358dd4480a8ea9981a696d9ac845dd05f345))))))))
(br 144
(br 154
(br 80
(k 6 9 0x1aa638d5488c74dc9c6d9da31e665449717a9f8f977131960ab6d24aa89f5455eb5c6393e598ab5dabc2eaa7a389399a162f4778f8a7a891f17aa72ee7ab9)
(br 94
(br 168
(k 7 11 0x46d252e27d1ce6bb8453ae46d4795391f499da1e66ba9cda551727094f8f8ed47caa35c7bbd13744dce38480d1d8e5f9313cd4f1c3138f8a71f48fccd256bdd49d8e72b69e35e27a5226294a72e34f3ee3f45)
(k 8 16 0x35c53a0255262528f45f98e790b95394529dce2d430da44fd2d456b88f47c2aef46b9c3a51dab5c3a2c7097242cbb404ca629aa35cbf52901226e713773aecbc87d808819eb5c53b2c6b972bf4590b18eed24c4795aa72a8bb0bb32b8453ae45fa94f37523e808a736a8a25f932177d198bf22e7ddd43d1aab523f452f9134c4b9928c727e762e4d537a3d1723298a6a89f52dd47dd14ce22e1f54e7697c3854e492173b2a8a711e80b5c6bafc6bc7d1647c62ae465a94f36323e8590b51d8a2dad71af3b9e9db1b16d384922e4e12fa4a46cb938676104e11da6dd287d3845d953d497c9edf43e94e9894a8b14e999db3b496ea061568c78097c41a028b0fa234e753cecaa2f31f51cc514762bb68aaf))
(br 220
(k 8 13 0xc724ca3a9c9994f708fabb42c1a8db3846ba9e8e20470a4e66384baae5458f8bf858ab39c53cbebe9479db8499b543e8d58f8bb8593349a94737928a27d456a8e75150245d3b1cf2722e9d8f451e9f4552b1449849d14ba35ce72ad024689db6ccb26ebb266bf52c0435caf488739336ad3c4091b2708d6dced7239ca7b5c58d8a685773b1765cc9d4a58ca798e27e4e4ce76bb0baa770cf44184a98aaf2d3271671348846c9ca797eaf44cfa29e9bc9d1318e9ca3eafa28a0b1dc2ed)
(br 206
(k 7 13 0x5346397e31d6a73a1c328ba2bd8a9f18a699729322657aac2fde62fc93738b955a045f879c7d0ba891380a342057639d8a54d1f23f513168a47d3331522d51964492613f3718e65c7d4e53c8faa7792827dd441b63e47cca895d91f23e9399b845d937488b6cde7647c6d9e7379387d2ee2647dc2ed)
(k 8 14 0x5d2d45ab9c2e96a5ca7ca29225ca4c22aac329e649893738c555a0427d8e4887d18e55d155e89bb46b95e1564f9c499a0572d526249cbf18e9144cb92a8f34c4b9baa342fd122e493afc7f236898588128c8b1569113e48d448d9ae891725797f2be7698cf576355261aebb16abf808510de929c47d13e810ca3d0e745d158aa518e13e65116999dc51ef2a8d3cad16a36cf57613e3688fde68abb44863aec63ccd2634c9f24d4e27cc776b8476889438d5409262347d4c449ae6ea2444fb856a244ab11f57bb473956810c538b5453e3e539dae1a28e129c51d5e70bb50118eb31c2cb11a76afc46ae45b51a9885da25c223f7954573751aa769c2b529a9d9562fce74088b6a8bcc7dc2244af76d17aa15)))))
(br 166
(br 162
(k 8 14 0x4ed5b3150142c6a9b62872723e97abd8e4bd1f26c6dc9caf5f8e718e5795495a957a39d1f2569b44c4da472725eaf62bb450d0176a9c44d1fba92b44ec660da61b6ed4498ab50db092a523eaf97947988db58c6db4ca3abe1e51e323e4769ce85c9c80cbebe634babb45d9da9d13a5eb16474f1e621ea535d3a294d73b55b1af1fb19271af1f699895bc93d6c9797b1f5783cee63cebf8921771a8c94b3adaad92744cc6cbc89a56e77692732c93afe1644c605c3752a670b4c36d7635d7b510bb70abe3f41)
(br 90
(k 6 12 0x354bd1223c89b528551c45ec9c9111ea59d84ab1c4fa45c239e26ed2162957a31dda891da21647a94bd6b8d527c73956a59d8a59887f0a76b9474ed8e792169170cf44f926c5)
(br 186
(k 7 12 0xe745c39d415f88b658af4ed577d1ce55837d3c73ccd7e39d7a35d976f0d75f8e735d7635d975318e15e61082205af3dc089ca9ebb32d4a22d1f13b3370b54388c72f4c2606822ed4a2ed0b6ad5423ee115670bb58e5d9969522e9e94954c6aa6c6aabe4e2f4e79894f27c739dea51daaf9d9334ec6a97b173b626c5)
(br 78
(k 7 12 0x3b53313b76a66bf2cccb22e5bdda35e663cd663b469d3d33117415d91765e548786bd3c4ae66e163837a9499b85762271765b54126c7708c76aa5446899b1dc231d2a2ec5dccc22997171cf41528458bb99b845da95ab5517e35ced0d763e04aa4ecb31b679aec97b2d4a15ea513ef90d75fa04fa1e6a53e66325113559026a83cb543eb9d4ac5)
(k 8 14 0x18e9318eed0ed5fa943b58e65a548591224c63a9e7a34e03551da598ed5f9972518a658879ae2fd4b3b4c4aab870e38463bb5a614ac518b3d24a3569e899c2ed578c53b525a88d74c4e120262a7a39ce17693b4f49d9da9edbd4be7abc4f5da354a59d93d988ed70e1c7c9aa45d4a989c2d314a315da92d444a49476e1c76b4d511ee949298a315aa558c5b08d723ce120262cc4628cb98a2f0e605531da911da7d2949e94ad728ea0c4c2958a92cc46ab86c6314bd584929dac70ed5bd61a7855988ed89aac5d9da3b58b530cb8f84a985761ce91628a576b555e1c2ed1dabeaad6117e6392762d4c629da0ed48abc76a969e899c2d56989128276a943558e951f2c521676c96a38d)))))
(br 146
(k 8 11 0x42cd7267312a73925f552a65593b4f95345ca7a2fb91968552cf4275aeb591f21f0b3cea627ac527a9d8b877b1463a76762bd5197b544bd7e2fcc7578bf45ca4aa32f22f53938a9a2f272a697abe9e2347797e9b13d4e57ea5272b8abe7689bb46b8ed7984f6a6d72fb27859398b8c510b6bcf5319d96329eb8d465ebd14f9c9e645dae36cab22e55a946baf61635c5c97a52c7d5b1e7515d8db2f463a6d130f32ecfa49d2f2fc8faf68aaf1de36d7ea57690b1ae55176275aea523e14e816bae67b41)
(br 158
(br 160
(k 7 12 0x2046bb0b6d17ab91ae35ced13a5dcef0231c638ab5d91a9d7093347d72d51165989d65873b5c9f4ad7e2566bdd57a274d33b4fb08d9bcfbba8d73ed3a2d1ce7b0e7ba8d74293aaf5da945d8552964e39d8110ab909da7a95ae234639769d70d545e9ae7085dced4a2ed72b5)
(br 118
(k 7 10 0x10f14587b1ca72fc5fbbc31d0a5a9aa1549da8f45355362d4c548c9c4de4643ea62bee73be8e53d0f166ef2c669afe7617f454de4ea52e293aa65c4c0b549b9f34529ea59d8852946290b3b49c7389f638db5ed168eaf18e42c9f5a94ae1)
(br 94
(k 7 12 0x35cab1ae1ce9b1aad71cea55d8fb628b935c2ab854f232da9395514b7d989aa70c5c879318b94f998aaa14b5d14c55386bd4cab23f455ac2c638d71ab17a782ad5446dcf453154e1aaa2b5ca5176e15ad1c4cee226cb96296b48e8a45d333ed4a4c473dc45db856a2edab3b)
(k 8 14 0x8b29c5cd546b8d38b8cb459f632e66a522eaa8af2a74f08739c8aa7a282fe76579534ed174f3ec69c5d3352ee45158e6598a2ac8b5ca142aaaa1550aa110e5ad3313a6058b17938b539e8a35d8b5156b17685d4c859ce5ad1c6b8d72e6be55c8c6b8552953a27248abd8b17a78e718e6bc5c4fad424daf339db544e916998a3aa74f102a7a288bb5455aa84eb2c3bd167da66bb116b95289f13b5d9e45d93e915a93354ca9a9c5394fa9c2c27d3a528c72ceaa24d6b170b332e2e34d4e34d635ad1c5d8bb5aa8a42dab3bc08a9ab7170de8bd3cafaa69dccc35d721e59629e6f277335da946592342e9e48d4f4513aa989d31e2e45e8e53d1785d544988321c9323e9f3c8bb368a742d22b5dc89d13b172a7332169dd146993b5da94174a548ad692e1))))
(br 170
(k 8 13 0x97abc52b5c5fa9f3156c979f75114e4f96a8bd1c45e626bc2c5586bae69e39caf98ccc5a895d3e1642c8b227176295113ab89574f99b54a7a5e4aeb625ec72a6cb13a2054e29d6abba38a1a9c50dae65d3c5cc5cbcad61635cb50af4eb2c3d9514988345d2f4eb1c73aa23555ebb99b8498a6e45eb648ea24c66635e1626ed74c545a39456a995176a8d1c4496a355262257733081308a7a890d44c2dc24cca8c8c4dd4e48ca79996b472630b17270a632fb894716b539f75131b01beaf4778e11aea509d6a92a612d68e31cf910abd1ae41b549513a45a96a217b511ae21c9f708555ed1d4e36cbd11236eda31e4ee124e70b5c7397713998e732a2f5175c91ba9b5ca4c9e1741)
(br 134
(k 7 11 0x52ad4b328a4ab1c4295e4bcb6aa33b52afc156c253c2abb692246a2d50a5429aa617126375a4eefa654d512b75a48cb3b485e568ae127676afa529336aac29c8a3e2476b868abd2a235d767691f3b6fa176d52572a2956d5a8ed2342ecc2d52d4709daa5c28c709b6397eed2045fa1665a9451ec635cc7a88e757af68b41)
(br 162
(br 160
(k 7 13 0x65b84579aea9b54738fa27516a52daa9af44adf235d0246d7a15f2b44d37378fa2256b471f23bdc2799076dd6cada6e4dd07a3a9c9384ea4ec72fe562eca517a6397eaf9b8ef89bb4498ef5594f177516d8d751c7d96b855b6be27cad18e53aeea632c2e6a2db978bb32c8128ebd79870b1cbf76c7c739de35ce7958bb35c69ae46ba963f0b)
(k 8 15 0x2775156d0b276316a2316b6fb2a2af93131646656a65c68e36e174f20227e8e85ad49d9374393b739263153ea721e27ca505793ad4b36989b25e9d96387a3e77a9497a7655abd8a5244d89d4fc9c9ba5e4dcab9dabd8e27c9da6c9192f4eca9a5e65492518b76654d2f26ebeceefe58d3734e96a526e55abd7eed13b5789b5d89b23eaf638af31d662ed0b47c6d98e59bb69e4ed0b136ed4590b47c4ed3689bb56ad50e7a39233eeb61af4f2d61625f4f8f891d6c6b9970b47c6b902499954fd1d4e16a9bb4c4e89d2292f4ed6a4ed2f42b1ddae11ce51c1f68ec547d0ba790b47c895a897aed1f7d92318aa7d451f2630b23e5aad64de9f475391b23ee12f2b6c9c5fa95130e74dd1f979379d937a3abddabd))
(k 6 11 0x14f4ec639765f94f4a8bf5288fed56a49d4fc2d046393b5f8c7ba8bf5294f4a94f62d4450c80a14952e24a8bd62abe7689d84939c22fe8248f122d54f14f52cece1ca8afc9c55cef0a09b40ced8b49))))))))
(br 156
(br 134
(k 7 11 0x1254ec35cfa5155e50572bd1356b9728d16299a944953b25eef5f8af15f3b63897a76af23693a6c5fa95a6ed24e5f951142a0aec42a9d7a469515054a2fca3a8abd58b9c27e4e09f93e8476a4b59a88bd5092b2bc9daed3329e823b4a8a7699afc57af497b2d6305135a8959a39270c793d456123741768a1227418f8a15066632d6d0415dd646b9a665a44c68d75aa9562d5)
(br 146
(k 8 14 0xc504fb1d72ed18f3523ef91a627d454ed7e6ba943b572bd20a76965635f23e559c893523ef918ad5063abe9e9dbb6e29120a32e2e54cdb45e4e2471f22e7ccf4a9ccdae45e2617a5fbb55b4ce762ed3356cf911f6bc8d3ba2ac4af893a36f3a98d79186ac7cd79ad44564f92f63e3cc932ac6baf6662e67aa124635c639aabba88af31c9dc6d23768c71f31328a2357ed724ea793731eb22fe8aaf15e5d9175fa943b69e3b57eb98fd046d95647c9f2adf24151a23e35e669d0bfb2975acb154a28a4db15515e97528b5b0bf91a2f1f16591d44a9ccd6331)
(br 140
(k 7 11 0x13a5e89da95223149d14a1758b4d11a5ecf6637126a295055d85eccd2617b0553944a7a8e5393b47e2e2fcaf2a69bcc49ba445fa960a4eca3df4a394798d3499c168a39ca2c1498c5e7a4cc8fa268b29e514e7a3a673b9aac4998fa5286b94a3cd6253d1c6b8d52f55f3317b1fa284deb6bb47e9a514b128a6ba966b41)
(br 130
(k 8 14 0x4f4246869bbb4a1a2cafaa74f13ea709d6393e56e772b1c24c53753cbc6592b4f49bd15274ec468ef4989b4eccc4dbed8e49c55ccd7e26a870c59ba444fa6c70922b953c8c9d89b2b7415d8ed1f6939fc659b462a455e4f450bec76d049e98b4f6393d24f4f4ed4e5453d5fc6c4dd8e50c244b998d958a29cdb0eda7b1c98a9e53b2e8e32d431974909b65cc66632c6396327122588d331dc34f1729bd646298e32cdb4e8cb58cc67b171511bd8e5e88d2e463b2d3a4cc998c3512568bcc4b894a91628ab08f6d8a197ccca39df415d91b1aad32f48bb2c99aed6313)
(br 128
(br 160
(k 7 11 0x49d8e55cd431e2e4fe475523f4d0bb54cab1755eb1e6aa69f470aca5a855aa91345c93b1cab9adb463a4e8d823d8e36d7665c6c5a8ab27d771f70855c6c70c7dda2fcdb58d142bcd75e8af6589dc5d7ea5)
(k 8 13 0x9f12aaf1266b93521f451af374f974739b628ac7438a6c4d56452342a8bed34fa5f662bd17d46d37aa91349e8a54e7a44e6aa51275aa622671349d1ba2863cd4a2d34fa5f5454d54a2db2711fa2abc8d2ca4d4fabd2fa5169a36e6aa5dc8e49593114a452776524eed24e8da62bdaa8ed262a59e889884bdaf69a23cc717bbd2448ba966ba114e9b96636d1f246d75d91f2ab1722e919234a90a932aa23f2f7693d8b92f54e9e87236a7a46ab24e8f89b4d62e9f6383ed941650b5511b52cf54d22e89cd57a45d3d5154d18e8bcd596e12da5292f24e8fdf489a3f65a29655148ba967a22eab54c62cdc4be268fd169a48c91d4c6dd144baae6ab1))
(k 8 12 0x16a6ac9cada9f3b59448d41316b618afb21f4fa392b4bc5e9571318f0726f23999374bca3c9c247022be83a910757d85db4522645ca7d458a4bcaf283457686d98b132a32312662c5e675525e5ac63aa3338992b4dca8c1cb4c4e4e16ac722657aaca0a9ed58f97347c62d94639ab478bd34769274ee3618e97aeca8b16263b52b918bb1415450ea689f70b1c5789789aae3f35131978d73b499cc646515072be7097b2393899b5463a14c5196a58f863b854f18a4e8c755cc44ec9e2f3d))))))
(br 168
(br 146
(br 152
(k 7 12 0x54cbb176b11224f976ab156a989bc8d53b28bf2ee6a26d53a68bf2acb923f53acbcc534a52cab114b595f86bc8e9e48d2f4db6c1454a1af895e8bb9af652474d4d532635622acf3ac85c8d75ed946bcd46bd669e3cc4dd4b0f1b71f49ee62c55925e87af5370b)
(k 8 15 0x42cb8ab2bf8f6ef17e3bca22fd2212f7f1ed630f1e6bfc7c5390e47ca9a7f671b6eda68eda086da5c5ec7e5e57d6b08d79d053526f2fa7abc529da414d5a98af2f49a8d5aca8234d62bb14aa6a6acb2cde632c65a7ca7162bf858bb2fcc71e676a6aaf1415fa946393a9b6d8cb31ca696b828bb36f1231d2f0f42e5f27153b88f35e9aa4be822f46397a6ac8cc4cbcb9cd45fa3e63d069e144c71b7419390f14af321e69b544fa1edbacae49a9562ee5e2edda31d0518e9f6dc4c528930c2bb6a9452e4a2a4c42a957a4dc2f682612677f17b4b5896b594b1d648594f8fd045f8bf58d4c5e97f4d798db354a2ac4551416d9455889d122bb6ae2454d7aef29e515631b9192753c2ee162f64642ea6d52c6a7bcc588a59ea9e4db6e6ad7))
(br 140
(br 158
(k 6 10 0x39d2332c9d94a42c9db5a645acd79190bac995416be5fcd79dd3cac945a996b91945858af244d79dccc5697d5668a41531132914287362a9c63936274856b8d7579574cd4b41)
(br 166
(k 6 11 0xbf27698a5691aeca2a62c542d1f17e5e8bf62a3e42cc5bca649889b628af1b727b58552572a1f282c9c5e98a82ceef2a712ba2a168f92b146d717a6a94b2744d7741)
(k 8 13 0x634a72be4acbda3d3c2ed2248c996a8f95edac8d8bb54d22c694f5e86128ea9ac5ab952863e6569da464ace70bd4c9bb7cc2c51b2b23a79531375f95347d7a35daa9917a739474ed8ef92469dac6676524e918bd4dd4e3e4b9cad23b5879a645da94d52d6bd28e5f9965eac667591762fd3224e6baedaa34cdb1b6bf32d4a47c7994f2710ba39e7535e86a9b6bb23693af46b94abf32d634118e2ed4e8987397f3b13fa7cc45f98f274d96b1e658d3c56976a717651e6e9dd04799de2f55a2f57733579315145e9765117e71196b15285894abf1b6bb26e8db1453a9ec748c145d933d08bd53efa1634515f4f14558ceeca51485a64a72174fac90728aa52bc738bb6ab5e830d)))
(br 134
(k 8 12 0x14748c93a9f0512342e4e42e56ed256918f347d23a792399d9493923b58bf31ca3caddb592768294535ca79af3f1df331a653d8e5fcee4653cbf8f92355463bb4d593d246ba3e49cac93793b1cacafdda17ad72fc80a3ec74c9734145f9af2b17e42dae27d8f271a65f98f1fa78c735c63c9c57c7d4e17ad72fc91b1e6735161938d7959374ac21d8e5fc9dda2b37519663d1432a75324dcd717b1f12a76c9d4e1e6bb1e6cb145919139db1c6bafe674d147638ef4d8e75285da8c8d27f536b8d72ecabd1d723cd4735c739722f4996bc8c5f9ae5198f3b26f358d94f316a7aeca5196af1e64fa164d5aad71ae6aae63e27f1f4ce2615e5cb9c57e1632e3e48d0b5da66d7176999aa41dda73b1c7995e5c9459dafe5741)
(br 130
(br 160
(k 7 11 0xbb938e731e5f132860dba2aeccb578db538ad2ed8e50d7f1b0cb34d7651d8e1762758e879386daecef17697b1e2617aad10e5592649d3e97aec5d959a2bcc49c9bd15764dd964dd8f47579471965faed4b1f)
(k 8 13 0xed29c9b8bf52c8c36dda3bdf632cbfa192342e9f2724e2f5ce3b58e5ad7f1b0ad4c93f7d8ad2ee6651cbf31e9f1f0e736d7a4bda6157336394f2c597130c7b990f47d7e568bf2b51648d1f11f2713b6b5391f1b77317a9b24655afc6dab6661571f197237d8a39de42ca55fc8c628bf85c9cb792fa294755848d1d8f1fa7cc463a623bc4dcc4a5918ed34653cec99d7c65cbc429da508c7b584db1e5e58e9b2317e65c2e4e31c53b8457db64c6a631e5eaf29ea58f93b5acaa98e911f653aec39d5e70ab6373d26e31c5fa6f0b9382bef3374f5498d8c713ee1294a28c74c937538f39996fa7abe3e13ecb18ae729e5db1e2735))
(br 152
(k 7 12 0x6350b21656cd48fd35554f4aba7e878cb8fa2c5f96743d2f91a3e58e364f55518f1fc3a9c5d99651eaa5167afb23e2570f1772332abeb1a351271c323c6a768a18e62c8d1baa8b92aa6bc8d0f47e7b4f2a62e745a690f9e92b18f23aaccc9796b52885aedc246d7d2d79518e52b8489d94a78995faf6aa294e12f67a17e384d763c8c638e12ae9e539f71f18f139a91f23e9926aa72ae8fcce9b01)
(k 8 15 0x5d4a55948f9276b9664ad1f25edb39c8da4ef93b58e15eab15ea5658b5a646da957f4518e958a5177458f93b91d345bdc24ecd78d8c74ce262f5455b4a593d54938edb692249e8a11a5e95485aa8bf36c91af46bb2d4b3d13e568a779a5607a754d70ae242aaabb52aa35d2b5549a35ca518dcc6bd944894ead9185cc9c35d7f2b859071db3724f2b8d8cb24c4fa56c520e6b94f63aee2618ee111e63d64a52b2708f4a78c7d284d2a8bb2e4da912b63e384a7b5d2b1ae3858e35cbd858afb1e0f270e71325eb1c6a4bd33c38c7418c7a9c4c638af28293a9ec7708a731c63a668a18ee1235222ecbf52c7e0335))))))
(br 162
(br 146
(br 152
(k 7 10 0xbb85d044c9f34d10b5e87997ea52f69ac50d7858f310235d4b0ba086ddc42fd4a8121699216f9a6a74698812ac6a58d063bd27a988729aa517e9b4e8a9c2d23ad8d75046594d5fbccbd2aedb8fa66b1)
(k 8 15 0x5f58913a6b9f35917e5e85db54bd6b9795cc8c5f8f9baa369fcec7cb329fd34535e642daa565da35df222469c2cd513231eb2edc8a447c8d76a93f5e8bdc8a8435df243c5dc7d0bac9534ec52a3ec52253d2c647d3abad642fdda6ad25022b276bcd0b216d5216f94890b47cacaf543712466b90b1aa49ddb5317f3bb48f98c8d344cd71e6af24e6b96335f1e2fcaf216d7d18af95ea46ba2657f146b9a657a46b248ced21e91d669229449d89768ed1af1fa6da4276bf76d243d957a59272970b15f2f48e3e34c5dabdda3ce6759c889fd353b1aef91de8f8ed1af1f6993b3e55e47eeb59296918ed9dd27022fe8fb5c918ed47efe32cf6a544c9ea6636cbb534659b72f8fabee2b12beb7a962e54e09d6b9854b5f9de2ec93a5eaf12f5c95ebf31dda176d7ad8af17e2f4bf57bcc5c94a2f4db57aec8590b5fb5e3f41))
(br 140
(br 160
(k 7 11 0x13f1ceaf16a35c35d5e610af6d9f483ad5764fc9d20e93abd4f4717a9d877a56bf5285f9dc9dd4daf0b0bf296ea41d3a276d79f8611c479a75372cd5f3313f1469fb6dae2ed475294717af310ea6b6d5f1f)
(br 152
(k 7 14 0x314598db528c55ea6a8117a53553628c55d953a39535967af923e5391fc690b51e7a42d3a43c9f2458a990d328f7f46efa54d1f316ca35d23ba94d674bd63575cc91f2ce87d346da1f65c8ad20d49db0ac43153258ad4829b639cef153a793ad7858d332e8e43c22e1ea544ca3abd8a1af0b27ed8be67b6b1757c9752fca3abecb33)
(k 8 10 0x6a94f4cd37271b64cdf22edaa1957ad718aa3c4c959324ad3d47c8fb169e5945fdd53f99a9436ce74c90b2ec6da244cb154a8293f1e6738f339ecaa515b5d8d785be4b5c17029126a9193549d4e277355a9472bc85a2d6743e9e27559416663e54f2bec526e9dc2c93c7c4eefaca923aca0b3d13bcaa0a2bd75aca6b33d8ac45aa9e15f5b628c51624ea9c4d59558ad495a6b6b0c593a569ad3e8e0352769ed7859992d648d47dcbe4afa8e9da262755f65116579274ed644fdae57cd66761)))
(br 134
(k 8 16 0x24ee14d4b9d9469d34939638113225f954d48fd3463a4eed14e63a2451e3e95d95c2508bd256e112776e27025952f53603691e64bdda508895ac85a2c9924e97bb5c22d495bb70251ca7112ed1a691ad563590e1808d7858e17690b5966617e9929cb512f70ccc5a8d342bb5061c2d3216bf1c276b1c6a26499d9422dc24cd342fd0aed4e8e12c6db6118e999358d8ed4ec5fcce4648c70cd4385a663bb64e4cc5d98f4f1dabf8fd2497a8e35d472866e1deed406763b62639ca3a66d720a7389f76b1c73852ae5da80a66bf9595b0bb63b84c9a76d70835f9a665a9476a8eb293ab9918ed197931769597c5e97e65a2c639a61972f57d9c63a863f41)
(br 128
(k 8 12 0x6397510f5b16349586172725e738c736ec239ee31313e36d766598e5f95f17e85a2c5da86e23cd3757e931f1aeb891bb294f16aa52d6e11b6b19790b1f32744ea643c87ac487d968e10e4cc9c709b71f1f7139a854ca38fd3d33a6cc45f8d732c4394abf1a7079386baec55a6e4ddb6c71aecb13235db652afe362ac57956c73b49ab9c2665e35d7651d96db898e10a77089f6990b4c5aebb15e52b2c53cbb7085f76b1c5794abf8fd0465a56302ed216f92177d93863b8485ac6373d)
(br 152
(k 8 14 0x5f9970b24c4097abb11687a46a71761b657d045fd3d338fa1e1b6bb8985fae6476518e5fa8224ebf132cb858c7a388fd057631c93afe669d095a3f4f505335f8bf1278fd3d336589b2bd7ab11f69190f1632318eabc7e9e99cf48da26589274e91b2a68dd3c4c92343e9f5b6289725e49d6a49d0fa7967a0afc8d8d393a9c59e4e5955317e9da78a749e82d78590f13b413eca98a754e46314bb87d3e8e1b7271623c8c74ec8e6609d39c1a93ad7a7c8c31f4f9196b85c9e7af9)
(k 8 13 0x13d2478126e9e91399dc4b29da5948fbb493a3f3dc09271336594f63c7dc24cced17e8912f51e3f3db88bb14f93af447d5e53b2c8f94f93afd63691da85877cce26645133864e38451d8eed24e9ebecbacce3e4f56b2eb3391d649189fafd3d2569ee057248c95a3e46e7b81528c71766592f63c7d1b12b63c8dc24cc6126653cf5220aec713ecb5088789d9f54abf14acb58d2417273afe564bc63ccc93aec93ac6264ad371daaf29cbf8d89babc6597f9315a5e9962b4874ad765f127798bd2fd5a958551c29d34d3f28ea6abd776715e65853b6d768b13e65976a18fd0491a364ac95a4e4ae463b626831725d9ae46d13408bb508c5588d489a476db09237094744d0b256eda088fd0447e826117e63a92226bd2fe82ed0af29d76504a76597e8912f698af65ac60b35))))))
(br 90
(br 180
(k 7 13 0xc7236959172964f3d1c22ee269590742e4e2e463c9c5dc4e3f3522e18f1717b0b9ecc4638b16ba2645e6235d27a693b2630b263179ec6413b4cbcc8fbe4d54890b46d172b29aa5e8bc9c6b9274f6368bced13588bd5088d8bd9d8b1939730b2365ccf493a2636daf1fa090b0d72fe162fe2eb11ae9991b58af663251415d850c9dda42cb0c9d7a22501529330d)
(k 8 17 0x11f2c42aa8483a2761143591278f91f89a574118e8b953246c74dd49247619389bc8dae27ce7898c71074d869c7d177094a45dae31cd389cd5650b235ce1b68d752d5682246c726f1b1ce858bd8bb5c39eda31cbd7094b279ec045e98e45d560d75ec6cab9e88ba36bdaa91751ca518e31e3f35535f3310fa49ec2ac8a1a6901266939479dac6930d28227f3b4c5275884dcc53242c98cd49d84fced633d52c6435d811f3275894254d272e44d5731f1b73da084fa6485af423c9b6bac66325))
(br 140
(k 7 11 0xc6d947393b52cf4b2a9a4ce7a294929ae4cd4b3b26b1340dc4b2a4a4167a5944ccd54dc89654d43e6773db8a4451d2747e9a42d6515f33929251cf1322ea3a673b9a852a4ad749c4893752cee7ab110b45cbacce768992742e9b6128e29d8a47d57b297d54d6247c62acaa79a8bd26673b1d1b29e99aae7b31)
(br 134
(k 7 12 0x1274ac99a1695d5485b5499c1489a165ad338fe942563e39e4e95dd423eed112a724f337094229d33b0cd4a6965c09432523e6b91f4969e51c69c2cd539e4f4926e18ebb8f90731cb1aee564dc92a568fabe9e42c70c7c73a172b495ae4bc9ac7c76c945dcad7231ccb1c26aaee2741)
(br 146
(br 152
(k 7 10 0x43c6ba14a7dd4ac8bf0950a4fd4fbac7c42aeabb216baccc5d90b416ca2c70ba0e346393e5589b4c83d31a55217755297526e6a26cf35eb14828bf11b5fbccdb45e3e46cd321c1de36d731aa52a68da6e1654e66b1)
(k 8 14 0x2eced276accf5a51364f5723e9b45ca278d1f2a4a7a29513a68a5ac9543cd17a78c79d8ed89885cf5af710b9c693b44c87ae58a315122e67a564d70aa9ee05027107a42d174ec52d3712176d5156ed3cd02354f322e9dbb6b209b8d3b5f213e97a2e5cd3c9eb5c8f98b132268bceee23ccc518b3317693c2c6994f4ed8e5dbb722911538fa5e8b9174dcac8fa46eebb129aaca3791938ef42c9ec6d179d91f45c5d6173726a9dc6dae34ccb1ae55aee26b11aa276b99e91f1a6ed22485a773dc08ed63722a123e27c6d95e52aed2b9395b42c4d95ebb9d9271b70b1e71f1768dcf57218ebb8988d8bfbc98d5d5630b1728dc7c6061642d1f5c90baccf5af41))
(k 8 12 0x47d852948fd946393752d3444e4e44e6644e5e32c43bcc578615cab4998892c64e54cc789ab2bb8f98b31cadc6e570526643c8bb1ca39c2a0ae64e386562c6c70d358d8ee149ca38edb88a7708bb34e82b98f9555045dac4978ed63b845795b4f29e5fcee3645cbaa1470d548ba4e32cbf8da96033d176589272c33b8d8c71ae83aecdeb16264ae1618ea115663b846389f31d766597f418f99128e5da7a95d0432c9f2c6c78fa2ee127b592373b1762ecc5dc8cb2ec631382cd4b792651d4e5d8bf32e1617f0b4ccbb17e6390b5dc7eca5cca72273325e878a58fd3d8a53c22e3e8baac5fa2e89d4d6236d1722ec718e8baaca088b8f8db34e2eb99e88ba9ee122e87af442a16596aa22f1b52cf60331))))))))))
(br 90
(br 144
(br 68
(br 82
(k 7 14 0x32cd308f738af3ba2e8384db9d073bc48a56110ee739de2d1df0da7b0c578db5f9762bcef618ef69cec6197e29caf1868f1969da9861d361a1ec80abe6f2717a53a0242d5d3285d9966e504a78688b2c68dc2c79a9d1e22d3ad71763bdda2eaaacd6023e461c5e3f1311e6591f618695f8f35e90f2fdf20d35b25f1f1874717e34c2e9a1e71f1f34723f0b4066a2fc7b14f4b2be8345)
(br 94
(k 7 11 0x9b32c3a9c4405865790147e2632c6ba5a5794479093479b45b6d18626ca744e3625ca7458bb23ed744e5a29c9b579a44d89323c6ba9e8e3ce3e5c4d0ae33580886b5e167d1b643dda49cdb29e8e35cf38f891b5d2785857dc67b45)
(br 58
(k 7 12 0xc736c73aac47cab23ec717f619a89b2fdda39c85aac80a3ec720299d842b4ee31c97a99f6f912f4d87777bb69e1deed1de63cd676c30c7438698e69b89b63cd423bb587271362edb625c25d1e2b58e55cd4479deed61c4c23c7b31d861b50ed7)
(k 8 13 0xa712e31c8f31880abcc73d8af12e8f31cdec30d3808c344e3e85aac7388b91586534ab89a4c08f619573524e02176c3a389aac6c31b71315e535b7278fa168707f0a28bb4d5e8989726cbf0d64db1c20851488efa29bc8d9164d92e691ce4793b26d8e7b618af1def30ee4aab47c8ef348ef28a444884db1cc631cf289b6c879225fb9d0e11696bbce71df3b03e4f691a7a8a0f6919dabc69c4d563bc69d3c779a7450c79da6c4b89b8088f568ef48a56c344d26ed15e42c7798a3be165d98c34aa66f18a7b618912ed0b39c879769ea16db438ef42c9a95f4f1df3b44d562146998aaf07b48b0c76c4d2711))))
(br 80
(br 158
(k 8 14 0x176a52461566abd1b6918db2ee223554a11f0b5e90b47e6a47ce742d87632222751f1364e87f59c2daa26dce23d1b32ad55e9012033542c6394ad3618a540452bb4a1a229d5786335452d0431a3e8bcd5734f2162d691a7469c2f1248c1a53b472bb0bca891b557a2bd377691f23c6ba74c7a697d31c76b55612e66a1549d294b9a0c9c6d8af24c4fc050b6a8c3768bb31c6bb5449ae66a1ae55216695e8c34dd1b13ed513eb952cec85a3e51d1f4edda39c47c2d7b45)
(br 78
(k 6 9 0xd31ae4452226c97348773e9334ec4daaa92c9d133ab54808f28fa1643c3e64f1f42db673a1c31e2693)
(br 128
(k 7 14 0xbed74b8d145768e8718e9312763a7c0961ad0e4fd1ca39bc93ae8afaa94742d2f4ee8ad518632d3ba2bb41c5713e6aa4bd3ba2a942e255ae91baaa5abd155638c3a9a6e39c6bd4c24ef9619ce5eb1eda31d710a27cae2d53e8ed13e73b1d373129caaad548843b1cc1abeb8a76d52e2eda28d523c61cdd4b35)
(k 8 13 0xf94ecbd2767c97a46d4a11ea52f54f471075393b49ccc3f9355288727c69a4daa3cd7b1f11f6b9433be9e39d363b95b0b23623d1b29ea7a3a1630e6642cad0f285d3e3e58c6bd1c6bc2c6acceaa35c52a66779296d51c49ccc9a9f31f969113e48da5a53d1ca194f3328286a870b21656c7f6a750796a989868af34c619e430e6e41b68d54ec61c9c73c4c20c9fd488756abcd23bc3569eaf25a57cec2b5aa39e6b131866a8c3312d54deba47d379ac9d2249c6ad3c771df2b18665973a99716a8d347d3493d247795f41528d5256c32c64b53f1f1b627da70f0f261a36e728693a9c47db649cb9a1da623e77a458665abe8aed))))
(br 92
(br 158
(br 82
(k 6 11 0x1c43908b13e22cb275116519e5ae1edb61fda6e11de35cc3a78d7b190b29e771112621d765387f27c93c7f3627cbf29cc635d2e22cc399cd48d9a635cdb3d8d747e962762f41)
(k 8 14 0x5393679246a3917a989f5bca3ed4a9a17751ce8bd56e2752dedaaaa2744f9a5a99d743ad0d22296b14e5d3c891d4c49c5c6193e98d1ceb951b631d3e1a55a47c6da746ba2cd33a865186269d469174f37d0e74ed761de5fdf453ceb950ef499b63bd0fa3dc6161df0b45e3ed509f3a8c327cf213ec72165db5ca3b0ec6354db1e66da7cab176c39d84f95a451765d1225db5435dc22edaa27c9351dce3bd5675a7c44698c747d2636c47a4c6ba7d3a0d23aed4526fb7513b555693b15b4f8889347dab4118a34d4e2acd31cec524f0b47f3629c9f1ceab31893998e724e5998a85a3f9b1264f98d333c830c5fc2f36384c6999d42e9e55a36c4fa16751768fb552335))
(br 98
(k 6 9 0x1266d85d126969d68f550795c4bb4514727eaa5c68af915b0ba89d1eab110f651d1f3e9f21762230c4794e932ac41d1696a7ceb35)
(k 8 13 0x4f9c46a9e4910f270a5a1e54f4714a1c4919ac7c25cd3330e1a2871246aa4ee6b0b1464361641e8e27cf98fa6647c6ba3f1b2bd2d4286b9a70b17f1f1ae69d1d33528e48faaa4bf2a42d7d6a83ca6629e3ee10fa369a66a0be7d0fad5a0896a14499aa917c9470a73e95b3512755097245768588fd3d26d50c32bad5488af42be7426126ea08f392a5a869373bc77a4e631867d9a84d9e45fa2c9a955968c73c916931aea799955286698c646cfb352624d6f32d0f23bd27331ae6987934c69de66a86a5aa7a392528299d54a1cd4708d7a0a63b585870cb4a7a8e92a622b541be893496d22acdbb89530c6389a6da1af4317653d4c89d1ca39ae85d3ef3358f9d46ba6628ed7aa91f42c47d8e93a29234cc8fd065a4cd4728f2d2fa85d15257c84fd1c6dc2d33889411ae35e830b09f6bd1c6997f1f0e16bccd4a9d)))
(br 72
(br 82
(k 7 12 0x1a74717e69c2d330cb2fe6b1f1ae29ccba38bf1667123c55b2e162fcd532e662e2d5384f98fa7446c9d6b9476990b6186dc2d3347d7e751a66588f32cca30ccba7893b0ccb3ba56ed1b666c59a7d5342da60c6bb28a9da0c69a3daa1ecd514f0b6589db549da2e42e6adb5f88f11e55c2c93bb5873d0c3a2b123548f2896314461a2c28abe6b01)
(br 106
(br 78
(k 7 11 0x1ec612766bdc44393ef929289a4a96aab111264fb844782223c522088f18c3192677308933e9271c2ab2226ba7ce21515e20d56216771e50e1ae714f8844d9c2226550c789568b207a9b389a46389eb1dc21a447cf52528e70d564e26e2651c9eb6c34c8dae75)
(k 8 13 0x46cab0de10f35bc8975dc7c20d5e385138fa4c4b935bcc2c778ef1361851eafa791f3bc8fa6eafa28ef136a19539babe7628e73a1eaf27e2658c9d9367b27cb4ce4b4cd450d5a4fd342b48557d164eed0aa5e66a1545da2aaa1dc9f3e49ba762d4d71227c4df12de93bcad7427cafb099daecd451f2abe9b92be6b4513657d54a3012469d93b35e6a30c9b11e34d3557cec6193f27768c349c4794f9a9fc35e6abb8f89aaecbf0de5f8f69b0aa8da5cab858579364f9460230c57cec63b85273d0f6809b631cc62666dc2c9ec05161deed2ab0142cee42c9e9546bcb470c6d2e26d563844dbb50124e70c7d3e75))
(br 136
(k 7 12 0x9dd84a1a9f5d534619b645d27768c362d6c9a8ab5e4c227cea4e89f30c4fd35da27d4e1d4c362d1c578e1558c744d27330d749eba35e9a4aeaa9ac2ca98ca27d3a45efa27c83b0ec62ac57a7c3b6c2c39d8d72bc49a16652769f3d)
(br 118
(k 8 12 0x7f39c1dd8eaf18a970f61ed5e54dc25d953698f965aac20c98936532768515e7b639312bc7b6991b214639ed8a930db156af2c72712a55b858e20ca7699968712751c47e9ca190f9689b8bdcc5792a479bd0b698710f37329c699c29523d8e1c42d2627562a7c51d1e0fe47d7ec623c6f8d88f26cf226e5a23c14d1f1f4f88f27647d8c479e455a2c9dcb5de25c3fa6c45a369525ab1a3dce1df474bc9ea4ea9a5f7d08f9aa4ef911e8b0d63d9374bcee37ced5ec3)
(k 8 13 0x858bb4512755236ca8c3968bba68bbaa97d2174517755bc984a28c324e9ac50bb24efa2ecc528ec7a68c7348c72ac29a7c5a9d28e8f95b4cc9da492325f4742eaa7511729d0b2e857b4c5db0c27d3ac7be8d729c91b1e9a42c9311e8706537a7ceb3d0ba2ed0baa94514f551255d8bbaa986f213ed68b4aadf4639760223ec717e639a53a31cc32776d23f2518e14d3b4d2025da17553abe44991f2eef227cab1864f9760213699aecb6afb1f0c324e8e998a724c24d8e618fde43d92d4f86549b14be98e24ea64fcf5c21fc37a1663a3647c7323e85c6d2d4bb0c70a1c5994e930e6388d329d8e3850129d0b47a7c3e50b61aaceb35)))))
(br 56
(br 98
(k 5 7 0x13aab12e7b13b4ea7c4f92aed13e27d3a27f022a74d3ec443e94627d4d137b8cd58675)
(br 78
(k 8 13 0xaf25c418fa391766b9a4355aedb23e47e9a88834b4dda15e831767d6aa7c709060e5da1f48326c3ec4daaab0e75997596885a3c83aa9b634d3e31cef4b473cecaac9cab24e98b6d3626cdb899470df4d216db27dae751b627e3e23e161dcdb5d93d27a8fb6d4112e3bbb5115f8a1c2d1f1b73311e0ee8f9da4f3d1ae1a4a7e267620c8f108d71dee220c8f2cd34349c207431a77a9c48e74bee34513e6bd0435cfe4b892b5d134181d34d1f556a8572167736d96a5)
(br 128
(k 7 12 0x989d4952ac3ca7cb8a1c30e7a2373d4b485d5662428ed4a8fabd0554d86f3e84ddc68ad511baa8af9e93b4e4b1cc545768bb4ecb8d142894fb8d55aaa52e24a88b13e4db54fa1544dcc4639867d3a82a8ff631e49dabd4b35)
(br 133
(k 7 11 0x23cd328a3ca36699fc5594a6b18625d4a27ca2aaaa53f870c64d64d0bf5e8e12f6f2611367092a4c44f92e2111e5952bb44f8c34291f43c9f2ec4b93e211a65d96455a8b5552cf44d95665ce11aa55d8caa1a50d1368f2ad1635c6ba6ca3262978d9a675)
(k 8 14 0xd51ec951c2529461f52e4d1364a9843849b969a6459078d9d4708fa574692ba26e6a7d1c26ad1469a36a5bc93510d4da632d26a52c6c4fb4ceb472f226cea3c9173307570891a1470a62754d8439e4d317f1b52cf43cc9f9aa5e23cbd3089f9e89727cea18e4f8a36d9ab350fa52bcc7094b2f5dc7c7388323d314f8c3518971de4f8e14bb0c4b9468712dc08c73550d21f6d2a93b25e8db0d133483fb1dc24b4ab46e629b3a8e131c938d270db49388b4d947898c770d142f53622f4a38547a2cc50a31cd3256551766929a4fcc52a51d0f10e4b8bf1ce8725cab6310627d1ed310e419e44dc6d4aed)))))
(br 52
(br 78
(k 7 12 0x1367522c209073ba1c999f41b6859f48b4f88b25d4a3bc4d8eac7498bf136d54394c76859cf4f94444dbb58e26c6ba167d6a853b8459c4c85b5d767b0936989b246379fc4ba4c37a1daa1ab5d7c893355130db20a1dda36cb0a7ad555622ad1ae25c7d528d743956cb)
(br 158
(k 7 11 0x384c35d88746e1635d4e354709dac730d261dac74f9e43f83bc2d2e20ca70fe8793332a6cf621c9f07963a366aa6ca621c9727c619769b569d44395e26d861769b15e39bb44da17715e84da9c93bb68226c930ea9712e4dea5456a885b5c4da17a988a1465820af68a2cca79b8bb1fc85a629d95c5e97e659945f9ce3625c1dcd63ccff0b47c45aec936a956a5)
(br 58
(k 7 12 0x12710ebb17f0b1c293a5c25d7651d4e22ca78f8d54361627c4f8c639a366a88332a6dda7b0834f8c7082872ec2bc2d361dc4db1d2626c730f226d26c75394c42d2624d3e4bc9f3bc31a9cbb1573342d363552ead1766a88b99a3e1273328ea72830b47f6a26cb694b0d2932d76845a17551376d25b31148a52fcb23855a85)
(k 8 13 0x35506930bb4b9361ecd5499f4ad0d54b91b42d3630cd549a145e97685a549b9aa1e49a46cc246d3b1a68dd143c98e35e3735237551366bcb465a3627d8e55a9e8e1572d0d75ea9c638e15d95a939989f1164f94a4aaec559f2a728a18f35709868994a938f91b30c3f94e5fd8cd31364990a5692a610d73e8211454a4d85de430c5d95a8710f4d88ba6d069318e39a9c4da7cf217ac71ec4d95a37a1693136a713670a5c968c37c9169f4289f0e630caf3707b6193e29f0f498832ed0ec71864397b1b1064393e49c352a4ed2709b39d4c4b8bf25daa2f4e74510fd489b108972c9279cc343bd264bcdc4dc6d4aed))))
(br 60
(br 82
(k 7 13 0x10b3bc9ad1c1f66b1f4cc738770a6870d6855f9961cc8546d4e28abf41bb4a48b8b5465be68a685711663917ef9aa8cb30e6b011ae2c8bb708ed2ee4e404939d8cb0875db56a6384659cc91981a3a76d5a28932cccb29e6e3853b1c2312154908232af5118dcf421ca79b8d70c6a710abf8d8a32161a751b60e5115f8836b873afd4635cdb3d83905f18cdb4193659873b84ee412727d312596a8d53b5969d)
(br 94
(k 7 10 0x1cca7a4c41a8c49a548998627c83a9e8e22c9da4e6613f354be3e38617790731ce8723ed7538bb42d3e39cc3519d427cca2ee9e5f89f95bb48f8a9b5d0b15ee7538c33854618ee1217451ae63cc53f3d)
(br 112
(k 7 14 0x6288f4d9bc2169b6a9ec2169b6a88f28d86750599758a48e7a7684b958259dac7354d3879e6136c743c1dd36e75d91f43c8b9deaf1e6b32ecdb18ed34183d84f59b1c62a3c47a9cea9314e1f4a7a38bb28e9d8f8d385847b1dda2cc6998e8f18e5d9ec6ba8e7a9f1ae938830d347c3cd729e8e29c36d8e9d8f9314be1626d1f1270b106a1aeca79e88f13e4bc9f41b1dda87)
(br 136
(k 5 8 0x694c4b549e9d44d8f34cd2635e16538c34f479a669329c6bc2f02552f244d3a7d)
(br 118
(k 7 12 0x6044c58e6a9ec5391739e629328a31e629f0aa43db64f53720231d3787d3c7c94f4522e41cc52620d3eaf13e73c4c4a9363543aa3c80882c7c09011364109f478ad9ba362db68a99ce8f4dd1b1a69ab1e620d6534f6ad26c3bd1ea324c4da7e8ac30ba155450089b26aafb88c31c8d51d46a946354eaf9196392089b20c4d8e4c223c9398626c9e8fd1430e936d13656cc4a287)
(k 8 11 0x9d12a4d856c04f623ceac31ce39e263148f1d586931e611ec3808bf31cea47d3a8717da293a31cc33aa7c6b9479d9f25c44226ca31373d10f1f0754dc2c61a26932a8dcde4a489faec0444c729d3e90b47cca995dc93b51df226ee3010729d0a28584d94712b8cf68ad508f136871869f1e6938082eb0d8a24c4593e27f53010af7c96168d4fdc94fb893b5c6f3456a89b29c899332e3010c45da032d61db43153617e8f46cc761cc4eb35))))))
(k 8 17 0xc31bc61a4c31c976a88fa0d5639c4db4c14d0620c96c74988f28ed710624d1ec713d41888aed0b47b550e9d136478d512e779366d4ab6307723e8f4b926106bb4d8ef51c6c6b93653b4c6383f1cdaa9d9e8d729c4eb9c439ce53da447dae25d3a53d045d98b6d0c35d98b499688724c46d36c71765692626d0e8f9a96311e53cb4d3087479269daa9d4619da0a6c734d2643d0e1fc835ea5414ca7a389d85a666284a8c749c7ca70ea56e3669aeca3b166a3cc55b14639aa9da6839d76539d49d1cec5969f4629566a91f1da5e9ab5d27262d163617aed11f4517b55578d72f4d523e6a859479d4ed3165a85))))))))
(br 156
(br 140
(k 8 14 0x51c5ecf453e7a5768e354b14943854b5d8b8dab84bd496462c677710d558caed168e4b4a52c4709155d2544f5c2bd8b8d751531918a3cb6776517aa9aba4a93db891f24f472c73d5899143495488a528e9eac62e18e6ad1c799b75b9d95330a592a77125438562bd91d346d8d5b852728e3e1b657d1470d7666614bd434b2ace8b9e75da3d04839de2f2e112a3aa8248962612daa2da4385866d9aa7728a58a8e3e41d1720e8ba2c709e483a2eaf998d505f3f8ea17c9149c7c3891f3bc2f9439db1dc2bb0c770a9c70a2e3a94532277b55179dac68e11e8b89f63b844f8ea912468bac58b35)
(br 146
(k 7 12 0x14331c34d625a68662c5c618897798b2316230df25a62e91d044f8c34894fa08b9508c356457a9563350a4b0ec650e2650cb1aca6230c98a2646e76b162d9479a762c5139a943162a0cd5238f8a9a36b162d6c7c8b92c66a9d89b3bc9d91cccb89422f4c32bf450d758d664615d30d637149c54d625ed662f3d)
(br 134
(k 8 13 0x2f261941a28c7a7c6c5670631b7b3069a9dcc1a45632728a26d274d7072b1b92db7d978ed39e764ac49ebf2fac92f5b48dd7cd350e822be65d836a9db2707d5e9632d2bec1cae6b010c30c293a45da09da2bb68230ca51427993e55b541c4916195e5cbb4b5973afa86abb6e6a0ef595144fc4c9aabc9aa949aae65f1f11fa088954cc9bcc2f64e49d76e714244cb8c7d76db18657e4e95bb66a1db271cf2ba6836d369158458a032d26aafcae775b17a4bd2b49dda4ed276a8d71db274bd136dccc9d88da5ac3588c352889284a7236a2ac57a14f4eedaaca8abd236b117aa5799611ae61ac45da94b6a4eac935a2af5b649c2bd870115b93d6493d0dda35ca08d7284ff3514258a66ef16280a6c80857a6d2d5895fb0c9dab47)
(br 150
(k 8 14 0x13b49c49ca9ced6231e83812ba534b19391f4d58630c8bcd55d9da44619628b94f2c61f591de9e94929a9ab1e3e26e464dc5994ec78b8d3584a997aa4b1e1ee106d7088fdd5619a9634eeca1d517ac979a0ae4aaa469d99947eb2555b5a691747c9bd748baf6cb312a68791ba390f9d955979534bdad7689521e8fb8470a2644af4a9a5e43e76b1b28e71cf5311f70b1cab9a88dac226c9d2858ee10f35e95648ec25a58f6da0c045ae3649e464ed378798120260522aca6383302aca638d7689b406ca2b276c3d1b15393c8eb613e5cd8ee10dba08d536eb3270c3558a0b0ce163cd5438f8b12f483b0c3f98630dc23ee1e8ba4630d4f23ea1b863653d31ccb1c30df6244a1a7a8638692d510fa4a6253e87532ca6acde8ef9)
(br 124
(br 154
(k 7 9 0x1332c2ada3cc724e23cab57901176a3cbc57ccd8f1313fb29074feb656c43c1c65d2543a3c6c8398e49dda41eca41c4fc9eb657e672315e5f8a32c649abc9f6a8c329aaf558629c27914261c6c2850ea6abd8f1f)
(br 170
(k 6 10 0x52cc541136911c23151397855c5e621e5452844da86918d96331c4dcec48cc64701123989372db1b123318082fcd33162d9487a264c6375b15e5ed363858aafa8733)
(br 166
(k 6 8 0x14525634e8e51537ad8c783c9c628c717727a393349eb71329e4deca4c6663168f1718630c83b1dc22fc9d1864fb1e4e2ad8b1f)
(k 8 15 0x11f5644d9874f13e6194a39d126d59128f81488895895f6d683272028dab73b296ac98a48f6b3123e0bf32d371746d1f9891746e776528eb187095f47a79479da6253c48cc4698d34da9e9dbb44c6cac51865794f9bd1c9dcce2e202a1d1d5b2d64c5da5854fa3a67171da99c1e4e53c6d97e1629d28e872ceea36f0e51cd569c9d2f878bb5ac93d649313662d944d96d9392f49d76275625658b471478da635b18e57cce2653c4e8dba08c32b2a0b1e8f2718f43162c58fd74b5a8257eca26c57cbdda41eb611ec32c2e71c24066ec7a38c356c80d1c76c1e4e3b4ba967475f4add644cd5e3b53a69cbc65cae1e26d272bf6524e34dda30d8b5b1f698d1c83cce4651ca398a4050f832f4a1aaca1cee2745))))
(br 154
(k 8 13 0xa9b0cc704f9e58e1e42ae5eaf35daa31d334ac6395f2f73c4c658e7bf9f61e43c90e2b5436d0af4d93e7d0a24f869d2562911225888b44a95aa10e5fdc2619e44993ed31967dabd8e2bcd34eca555c5c4f891c9891564ace2c24e9f521e4d3be8d7508af15eed09f61b8493bce8a142c318679126d31aa70abd8e2fa48abc57b4d3f22d571f24e4ed3f6b9594f848962c32b49f9aed5b09072c6d7a98d724e7924ed36395723)
(br 160
(k 6 10 0x11b13b4ad9483853e361863ee10f38fac4a5c2d1448dc224ee124697d6438a957a136a5246e1c2d548f88fa85aa45cb698f57a7e5d543afc6dc2236e156422636b0db57a1e71b47cb6ab249c5d635d)
(br 172
(k 6 10 0x25f1f5b45094a26d275e9314cd2f8991731e1e31ca530ad5136bd91d549da264be3f4506d614b0af62e35c35f0a5935a6d24e9faf6473d0c7122ed0d39bac42bd56bd8b91747e8e4c6775d)
(k 8 14 0x211378ba7652585978912c297e1461a5483af646e123646daa45d3b5e848c5ddb5d2ba2ba5ec5c53e2e97c6ca497b2370cf4b5aa62671712b2f2eeb1c8eaa6067a11baea7a45eaae1244a576eb49d891aa7852a7499e92331c91d26aa54c95cec8bd1eba30c5b4a22555d709e4d6aba710b2917689dd1476cf49da575d58949528489b95270b3d12797d14c288b94693552935d6a87095e98cf4294e1388a550d5429e41e8f1b4adc298d757b7d2ba4a8ed57498d4ca2cecb5cbc8fa3631d17aed1dc250d850d748d24a3d75aa6144f52349528af27a46ebe1db1b4d91b4ae867114aa1a257a262951ae98cf497d148b91fa3d756365)))))))))
(br 162
(br 146
(k 8 14 0x42c4f5e673a9aa527ab4885a7692d524ef904ec2c79d354a15d4e8bfa4c2dab912faa691f48d4a13785cf4896a9f2314a527ad52f49eda4e3712b27ca462767642f2242cf91865ecf6e2a117a527120b30b43442d23492f6b249df25257d5342c893d250d48ad359079a4569acc7cb4ccf222ea615a70b2173b30b230acb4e169dda4f92761aa55247a5316b22953bc4d270230cd723e7c8d5a4e048fa462bcb28691f42e927ca446ba3635e3f69b8ac485a661230b25ef9588715e8db39cf92f69b3117e4c85fc342edc56235c8b5e8e74deb642d71216bb0d758bce3f41)
(br 140
(br 160
(k 6 8 0x10b1aa7118d8f84eb5e17b11760ec99a4dc217f1f4c9354cc9aaedaa35d674ed62610e229cc217a411c5123553a6aecb81)
(k 8 14 0x3d0bb109e424d324d18e4d576610c730e341c6d2136bb08aa73c85d92679268c71353caecc36511f6986d5d8f963a74564b24eca55eabb3d20e5653b48d356389f61b145394742c859f3814c8bf2167cd942a6f3ae9f286d645d88fcd5b61de1791528931844fb1491e1435e175d2165d8c399be463a545d98e31cd3b285f62cd5c29124e4b68e43d3385a6a1b73528f9530d339d87130c619766116b5e94a4a80a30cbb1eda46b89b26a8f6197662a45c24d5231de6ba1f0b17ec521691c7cae953accf762b126a918e12c6764ed351774d2769ad958a4dc7c965245c2bb24e9ab146b9f21af69246764dece3ce1eb1a39474d49107243d8a4eb84a3a465a676b199d84a989d176c7a38d71864ddf25ed9436df230d2a36eba5ed361635c6117eb123ec59a96523f352f64731))
(br 134
(k 8 14 0x1866588724eb2a114249ccb5c493a7781aca44b8a6a2bcc3acc04898c3508498ee6918689945236123e95a2647d5e28573412026589b5f82e5da915a6b226c46daf0ba08db17f0b18eed1ae891e7019a96948d41a6a641b69d1a6ed23f7121695a3f81302b8da48fd25225c438d654963489508e73b4af9cf35808258bbd892491e0476da682a5095d65426c58131a4c9da611ae9695e2fc963cd0ba991f42cedb4a26824ac959774717733b0af49b83139d81b892f9a98928f7128e34e4e34d2791d34918afc054773cd6c20731f18d7692b8592435e5696901188c89c476cd4939924647d233895bc4e04a68ed42c96cee6a91ac92f25e91dc447c72c4d64af8c3458c3509339dcd69235cf317e1a8713b94634d0b17735d89240a2952492db38e750a766126685e0682b1)
(br 128
(br 160
(k 7 10 0x1c276d741c5633512a528c335c6ba951242c61b8489ced422771b1af1f2372744d6211425daa8918576a8447f0a5aeba30d0b9aac493b118630c9b57c8395363b86363e473d7c7ca6c5093335898d7858c32ac57bb4c2a6ae18f984b59da49cada0caddb5538d8ed39cd3898aec9e162bc61bb4838c70fc769cca7c2861a86e2e12963f69)
(k 8 15 0x302e121e639474eca3a5f1bdcbe49d9377cd94ada6e56d5357e9257ec22ea5d4d3a4ab327858f3294618c230d2252a6497ac461a6e54efae11f60649f35f3230cfb294f3711e642d86969f69b8c317f63afd24709ae385425cd5f48d663e31c8f8cb97b54ed39c57d2f2787cdceda41d847391f39d235989cd4739ae1af1bb28b8c2ea631d6b216cb226c39790b21643be48fdc68e2c48597335cc770c7c639cf139acc4a48ed87865cacb5969acc9e1654c6198f2f2e34725ea4cee373d))
(k 8 13 0x3856111fc99612ed165084218569d48b3410e1535312ce64508a18fab2b087951e620c238a148928682bd162a38c728f917092bac9634ac83c6ec218689176a1a0cd455553878c7186a12c53191d248d9274ace15885c987232c64de8f1b17713b085dc4d2ba09071da69c3c5261e41e46a1292e1127878c391a36b117695d065a2ed651cf5b17662927539274dd7e4bc48d1d8f2324e62a663ec70d3e8f0f18a3b4c55789b63c4c5999613b0f5390f12253cbcaacdc21d77275fc2e62f9)))))
(br 150
(br 128
(br 152
(k 6 8 0x39ca1a9f652aa7cd4c1c58639d33412ca5557a5063e21e1f4721e8dcec7397e49e3639cb2b5ea62fcd74e8bd5249113693922996395723)
(br 62
(k 7 11 0xc332d7b690722ad7b5d1235e92f48d6365091db4a15e9652776958d042acba24ca0b0cea68448e826c461b0a24a15e9792da311869158cd436888d77022f595576d224e58cd6c22d649a8e91af447cd55da0891e55410c335a4b8427da66589b2bc91c9d8e41d272bc9f20e8db1d86f9)
(br 72
(k 8 12 0x2c4155635d179ca8ba58a5461a4e188b20b161da461d55614abb41ae63c8c63cbc63a1f47a48d68b6bae11279184fc9cc316363b870a223272771b47ed222395ae8bc8b461a76da9744d9c251d07619d6da236c326ee1aabe426d3b385f231c6bd4c8dd1d3bae851187113e462ac52b650d7b28889cec7186ab22661cdd0dbc8c34ec839c231dcf1318658a2683c9c39d630d0ab70c8ec230d0718670c7c73c369335)
(k 8 14 0x9b1497cb0c61a4c7c9261d4615ea84445865a52689222a0b3212b1b54cafcded2b110e6189da3d37275621e461b1c93a27537695f28f274edf22f49fe153d0ea54d7b691635d0995ed5451d8e49ea6ed15393a76f914363d94838121e628ab444a9c8c9aa36af2924fc7d8651ca708fa993b9bc3c5a53e53c7da627e8785ec8d0f44ea6266c28f2a623e9e8f91150549a3c6c9da6a53e8f372465da75ae09bb4a149d1113e70246d1fb49854d6c27901948f025855d3ca64a083fd1d0e53d355052644d1f4f9819189b5265ea163b841e58649d13738a310485126435ce26e46890aaa15e91b362e73632308215647351ce44d956218e0f6c743c9c83a3eb194151e4ec32473b7c87131c53dae2834763c6c6191b585ae6058f2311b5a69e10ec73b95b1f18e21e92b0c3dc36d))))
(br 134
(k 7 10 0x1dea1a77112222c677592f26853bb094258cd483a7e77d042852fac8a12c66a30c69b5e831f15f50e222eca7276a12c66a35d5fa0ccc0eb695d94e354c3489332ed4244461d241d523595896d125691aeaf17641d5f4d562c32e68347)
(br 140
(k 8 15 0xf936cacbcd3520e538e163cec638c7a9863a46b2384488bd70d35e627cd71e6b10de4990e918b94f5946bac4a9a466b1f20e53479aff8b2b2398b847ac461b84798f38bcd6b629ae18fb14559e635eb23ce2e1af4f9a8af222d709d6bdbc5d9ae85a99611debb14ead11e4eb5e773307531565577022ed5d348fa354c317769ac84f91e31d271f31a1c46393e79b28d727ceabb0c73ca3e99a74214ab348d731cf2a713563b15c224cc3236e109f2adc23aaec6063e3854e873bd22575950eb6d1ae35d6d8d8c335ea60eabd6ada435e9e1d6db991f29d97630ce143a45620c747ecaf91b6950f23e6ca5a562bd98d1c79ad6afab22b311a9861d7470962f3a391124431f0a18f65ae97ae10b1ae9695ed662e0ef70e141e5764454e2636958af6773d)
(br 146
(k 7 10 0x590f94ee4e39cc7af911a198b5b169b287ce0531a68aea4462ac4a7a86b249c91b5c7caee831f181a797ab4a922228be04b9a088892f6ad759935b492be45e4e77af6b33d1116294f314a9a6ebe48dde35cb94c68733)
(br 124
(k 8 13 0x4884dc45734f0d231d53c0875285722234d2876948c9c554a1855aaa46f22eed2a0cec9ba564de1e8bd64659172bda648e4ea1cc483abe43d372629ba7d2b93a6aa184d9730f1870720f3f149488bd509c25892398c9d775b1865c8c350927256a1e0487e4522a08c750e622a698c3c5fe923853ba194398b1c61a77075d84993ed31174fb1ccb136bd538c329e70c6d531c261cdd63471592c58636d7208f4fb0c4eaec24cea1deca53c499dd3ac77088393ec31b64faec2258623c83439474fb1c4893ebf938915b4b13222fd63490b1c88c770da46198e70d04589634ad23599a89f2d2e128eb9a1c7c98a9e31d1f18f1748dc231d37af8c747d239a8db4c68733)
(br 118
(br 152
(k 7 12 0x9faab4cb4999acac25a5599e879a6969ca91f48eca3327115e7924e99aaaf445d36536c270495e242c68f6928f59ca8ef20cbb0669f4acbd2e64df06ca3bc9123677a6c8bb4ca697b27aaa5453d3d8b91349d76504c522e8fd96c639d3b959532373baad7493a3e5758a34c4fc8eab49)
(br 160
(k 6 11 0x30e36610c3a7975355530e2c7938c34ae7689e048fa365387163b84899758fd644f8b251e6a1851fa48bb5084fb1d3ab9)
(br 164
(k 5 7 0x6270245eb230d72a10a9e555993986b1153699476392b106c78f89f10687b1e2e302b5b1e46e1)
(br 172
(k 7 11 0x1b11de57a764de4e951229ed745a752226aabd10e9392e4dc9f20d5e27d6173c4c246aa34e26384d32e66e2a7479ec5c5e94253eba54d5dd88e12e7326440e859da94fb2d746da55230f28e53535c88912c695cd4bd708c343d6251c8953d2b4f5431f)
(k 8 13 0x60463b8424855186b90d26257385aa9b47086391f8102d3cb86aa104713869abd302606aa60461b02d4d34aa26ec3353132a649ef34d13e55b12c0d5522950556246a93e53d43a9e0431cf2e10f2b91085527b8915ba9e04c4862b9183626a651edee1aa89955416e246ade46aaf2311866588763a55235d1e644962574a1904b1287024448ba3e445874f099ae89bc448dac52a47e6b272c644591606aa5dc4c446ba2acb14a9079aced2244d1b2ac44f1ea6ac753163676e6a7a7b3712647d3e489354cb1dc231c750b2912857369111a78839d8611262630cef29a8bc4c1a4aa62cef0245c88cec9dea477986311964dd8630e2630c57d8655316769513f2c695f4473ea62644d2b45e7735489374bc77b1c58da663c5c23cda0c6bb0f708a327499284a1a22c4e148b90f978919dd7426cc24c851488c350cd57361)))))
(k 8 15 0x9db0c6baf4878b19a9079db5479a4648d3bb793b6a931a989330e6e8f1de9bc6c594e79aae470927386ba4aa749fa8626ec31631322f314a9a94ac95b8470d8c4798e665734f9a85889d228ea6d26e8da54d491b5a5224ddc239d7335adb144ecf30c385368e1257932846ac3c61ceeba2ad2a4dcd51d44dd866ade4891c3659a8839846bb32751ae895e89da7cab1c2508d744af54e1b42acd24ca54a79c24de7735628a1a6ed730c6ac9c245ab3b2cb3158d1c98a0e30d7618f5d2f5c22d23a9b4b2922956292baf85d8bb35e9f073eca7cae6a162d72bae10c7579475cd3cae95731a1ccca7ab2116aa604c718162b84c09c236d726dc28d55953109f63b8449ccc558a235daa354c770aec289c2a71ae1af43276d31af5f48ac6ba0aa4ee87812be77d6458a87311761ae639e4a153b857b3d)))))))
(br 180
(br 134
(k 7 13 0x11b42d011db1f26e42e8e4d6664d63e8091b4ad1fb189ac6edad725e1db2f1ab4732b5fa4852a2443a44539daa11ab619a8a526d3351c26e22912223bd3683a56a15869a28426a45332711214b112646adc6923b485943a3a67112678125e76dc561a691b47d2b31b25a0d3c6d682285da264a09c463a8492a32913a84fe163ce3ec328e85c9c9ab5d1280d642844fac2ed9a897c051f4ce8251d3347e9b13)
(br 146
(br 143
(k 6 10 0x9eb5c4ca7c69cbc4f848b5d621b655cd54a58c58b5c4897e5ca7d3235d7b0b1762ed3e5c6c6f90a6a464e4dcb9b196349cd7282b9ac8a735e9ef31a65fd3e4dd4b6b85cd0c9bcd6c717)
(k 8 17 0x50d372caa1a834f286a4d8cb1d6430258cdd2f5069eb18895d563acb0c47ab234d41176b15296355c2fd231b4d88f2fd1761cec2fdaa29f418d94158d59a98baafc58a9e6f271654d522508bf2f3351ae8da6682b917ac68bd4d44cd76ca53d3b14f3be37534dc32ea68f2ad63312e246d6239e621dec32e52785b148d95d2fe6e2631b4ec46d7ea7d8e2e61dce4d52b555639392739c93cdd1b465135d91b1599bafcc71632762d6c58e1642d4916385dc5221ae53d3b8ba44b7a3245c41b433b8d9635c46bd766ea52c635e2f5958879c5c35e6e4d5730b50836e368ba95591325d94eb9a0cf45da762fde630e5636ca76b835f0e79099295ae3557e77a2e161af1127eb11f2918c8e735e2733))
(br 140
(k 8 15 0x13f11b3a93f58e767c8e136d072c6ef112c75d877cec4798ed74c54f4726e8b94755daf0b2ae4ecf235d165e4a7578ab9fccc8d94755eda31c9faa6c326ed7b1953ac957596631f17ea99472458e58e3ec528eb68c731626216b3ac4a7d94c59888fac445a24a39a765316b35d2de58daa9b89fcd57623d3753891628e135c48cd49fcae165c55929e93a4495935a98f99b98ee18fd346d6b29d8639aa62a644c8ea6126e6a93b8d89f639e5c222e85a6445ee2a5236ae8bb0cac318a9f9ab852249c61a36939d43cd8693a2cbad9c58e6e2fd438d8af22ea56aced622169dc6cb7aac8bb1e633d)
(br 152
(k 7 12 0x244795247093226c3cbb49fd944cb16e207548924768b6921d57b55176558a99570b2eb475890b4dc6470f6551d8b350bb2b4f231d222eeb639cbf1ae8f29f532ae1623e675d13f3c8e17052a5ea92b682d05a229653893b45c2d3cb8438a765589b2fd1e25565a990b9bac426ce2bdae9371577315663a369b17abf1c28dd3eaa2ad0b2ca45e825065e9dc6e7b01)
(br 128
(k 7 11 0x1479386ac9e775d276978e193d54509132f5124bc89b28a1116892160e46aac4aa444e27d26e95889dac63bb489d1e4ee12368b90b8fdb48ba3e34d3f95d66bb4129662676aca5e35e6657465a1c3caccbaa7e8f1a6c71595f95f9bc2c70c1e4e30e5651d4f1af631073b141a38e1978d79ddb4a494958a446188f6b9275fa96373d)
(k 8 16 0xbb41d6320f3b11b619a634d5e2c4c573862c6d8f1318a76869abcb7b1e2656d3383c9c9bc2c2b5865d8bcd1d8e09363b852258cbb236bf5884fb0c24ef2c7508f317363d1d2ba0c7c959134ad3b49c44d3b49cfa49d3b489134dd4ab12c6a7a38992567d24e2fd324ed62916294324f3b8592b2565dc4e6624eadaed3324e61c2cb1a7628f2725699ced221d53b52ac45784cc9d22c5147b19db65085cae9e51ced939474ae775d26e4be7642d3b32b4793d569224e89a661a6bb4cd0b95d7493a26217632572728f133e96349ca99771352cd68231c51e6b1717a30f6f478bb5646bc2c5dcce6e58d8f2717ea3957b290b4cd5663cae9b11))))))
(br 174
(br 140
(k 8 14 0xf336c5066e1a7594adc22e2708d3accdd864dc59c8b9b917a9d9435cc223c9948ac46b97e9d98c2c5c53f8b93785965a9879a75c92ca4ee068254e4a2745dcdd5313aa98c39fa46b235cc79accc1e69aa9449a6522184348c34c94d528db5ed949d9893126a5eb5d27a083135c619847c9e68b8f99aa45631f13e1873122f3570870a444fa6b314c89122f992a76158b144364e42e6e59cf9163b29249be068244c5e72649063b86f22ed63b29136297c8f8e163be66a4fcf94accacdc4e8e12be6f81acd1c8d9566184eb6b59217314c885947b8a6a912171150448cc54a35c93d04888f3315e8612229885942d4a9aa44b8ac645e639958937294638a72f917b518e62925c33d)
(br 146
(k 8 13 0x1bd30c938b16bcec9d9634ed775b091173711ab81a78d79dcf4c88d749d4a57d27c083927573332169991f1764fc9ef24cd1fb8be48fa1650861ac4a7c7c356e33d1890b4f4c509d9ec444ea87322653d2768b9c49ba5699a7a1af0b4cc85cf4b24f533b8ac49da7aa1c08e726c54d3ad7296c32769ac9c4cb144ea263cd5f33286998f34bcde2e526314b19ac7c43de63ccc38b88bcdeca42d3b165aa217719acf5235926685a7a2770b2173d2e7330d585e04356162169d52e45221af0b47c4eccd3d509811aa248c25906fc089d3550dac89d20c65a3c9dc351b52a4563491594c96236d3b1f258b16b627d2f1226bc5e3e36cd71a6658b7ac5ae25d874f1a652987731ae588998d8c32c51e3e53abf162246365593a9b859112ea4ec2e6731)
(br 134
(k 7 11 0x88cec40622af8d53b68f274cd1f0a1769aa44676a7cbc9f885e565e4be3f59276938d7322c0c9c42d232f26ea1a5f1fac85924479c7c87cbe9256cbdccec34d2769593b47dae47d2b899721ae899a4889aa7d2376d0d2b692f52927924050b4bd1f2168fcaf6221673caf0341)
(br 152
(br 128
(k 8 13 0x31cc326a21cabbebe48b926ed1865f62231dda791c4738c339dda39c4fbe48b93eed488b426d2626d3e3e5861e4e24515645d260849510a45438452ace245c4f946c318e930420e88322a1cf2e110a35cc715e6ba54e2bd13a628c52f4e21150a074a99c70242c3b936f915eed26e43d8e46d86e110b378ab8889b769c44da76c515e6bcd4c232c9b09b63bb46bb848ba6a49b0ca9b9cf25f4e70de88865d2be445d8e73bb432dda73d648ba3f3548a644d4e234cfa4a97d26fc92746b98a952488ba4f534df0205473bb488df48ba23651569bcd522b1)
(k 8 16 0x3bcc72fc97cac93ab47792b93a44584b8ac21d4897d52f6225f4352f2a2f4e1da93f52541aae3497a7659c93d3efa4fee67389f276bb17f2bda92b53d4dca92f15b49506ab6f0b1b1c63afe865f53f698af7092b2fddf6513e7394d939b55951b17a8f275775b0c2768d7b293b588d739c739071b47858afc5fb2d3a5586bd3d27a9c2c4e96229cbb122b10a8a5e5422ed4c0ae3557685f9ae911c2791863132ac09154a22eb3dccb9bed4143eca1169daec48a9c8ba76b19a8a998e792c57b3d21e6b8c7a18e78589d93ccc48a2653c5dadb2f4d8bf18fa55be864be6a6353522f63938a1c5c8bc9c5364ebbad84fc5c27e2f5b62848c6c529871726e47c3c21d7e29c8f699872785887c5c5dc9e6653cc31b661c9c57b14a7cd63ef9))
(br 128
(br 158
(k 6 11 0x53c931a73b1e7590c3b6999aca77331423869e26f619d849accd4b193741cbf9dc6c3ecc78ba76a38eda49734ed3551ec221683db44cb8682606b3271c285ab243e772b)
(k 8 13 0x5655f127ca8ab28ec77084ea46b32b13a6a9958da573b1c3330d53e863c5c47c9dc22ab95c48e721630d7d70adb271222875fb6c7ef21f458b623129e26cc7709e4a7a172b0abd3d861ddaf1fb8831dc2184892c4fa35443b849926eb1488abb6c5c7094739e265557d1c2c78b9554ee0f2728e89caec218e6a66f172a66bc7d2b27e4de2e55e3e91accd435512154713e8afdac89d1ced28e76ccd3b11658cd6da31c95ab66d60e71708c31aaa124e23e2641e3641e56e11aa354bd508d53888723d3f709f499870c5e6a45c50b0c42d12bd938b5b0d1335e3f6d3093b4d4c795ab58c376a6b2720f2b0f92c47249e6a24f353893f709f49f91b4d64e187278fdb76341))
(k 8 14 0x56457d3c5c98e38443d1d5b5d8e1859632b0d597ab221d63afab617ec1cbe1643d5557e8f2725e31e563551ba396f4aeb62fcd785cec939cea59f7331dea58b9b846389d5cd64b88fb4f8e15d95f2855b4f2c25e9f6556be50e1f3b978afa5e42daf630af879f631ebf3b06be66be30ce1b9d665653c39e575921f3b99cf47d97d0edbea7561266a1d4ca4961a3b1e4e2fd611deab28e99b1e574d16255b120d55da24c6a84952a86be54551c4fa42d3d13a5593b8da94612492727b2f2172bd894351d331724ed8f2bc0d049da5646c97de47394a895968e4be7a24d13998a7d1cb1cf497ccd4e4ad278586108424842a527a52a45622c6912c4e144489d0476d84a0ccc2bdda8da232f2e6a7947ada6f270b1a852230d62646b2a0c7df335))))))
(br 146
(k 8 14 0x93cec9da975952462a9735172aca17652569d93f4dd35629272273f4ed775b1ae13b4fa494f666b3331ae5797b57cb8cd57231ec658e773d0b93166a42d7a30cd74ed631871926685d66e2712ca065309f447a966a4d49d93b24a9491e069242c9d26ba91ae52964858c462a56a18d72966e35d3799e06b2b11f29a911566664d4bd8f9359ea845264e35d592e435d4aac8c7622f4b9308d713b2724f6352f025c4bb26a492c6abe042acc2c0ae67a49c46d4a5cab2c0b5c6ba2636e4e35e7ebb8fd046baaa5661e3bd0fb193743cbda58acd25352f64e30caba9eb890fa4d958a52d1b13a58d3cb1dcc45c867ca6c9a9235ea76bb1864f8e74c962c5ad97145c6ba2e4d5774f1865edcc5d96246d865eafe3e4444cd65652e2a52ca58af66731)
(br 140
(k 8 12 0x4ed3f26e9fa2e4c4b16bc2ca995953c9bcc6ae31c6a98f4f1ae58d4ec6176b19fc7c4f89f9b8c39f9315663ec50d5584af4fcc235d6dcc8bb3cccc2ee220ead75886bc2d5b606b30d17138531cc8ef308e13c9310e193ac6bbad8b126a9fb85411579b94b5598f318f90b2c44dd8ee112a7ca6b3162d341ae52927c0d04b235732384b122395002528da0e2e1222d518e046b923b1a63990d29894d13e591b5c279b887165458a949fb84385ae666e2a0d8c6bdb4889633b1de63cc66b3d)
(br 134
(k 7 11 0x48c93db450927227913e8894ccd2266755cc4435ec688dc43c8b1bb5333481864f010db93d1cb9cccfa57d330a161c8edb6125647d0b2493f4af33590fa93834c9c95e472a27f272172b1af33c0861dc49fc4493a7f81acd349a9339d90b5c93328f3f618690eab95644cc0476a6635602a12664cd842489d309234ef02b19393b27661ac50156cb6a76a7d1e3635ca7a46b126aa7a863f49)
(br 152
(k 8 12 0x1710c2bd2935b17b4729e858e126e09a48bb1c24cb1465ac52a42c7924e55ac57b4d10b13e791c26db887110655c2c85b857b3d0bda3a1642eca4fd0b0f2a79e88b1d4b79248d91e615893726e859179ea8f992566113fb162cd47397f58e3e47e8e51c5fc2c70ccc8ba661e68e4fefac5aa87515eab18a5fa7493a2e1329b998938fb1e9af90e747e9e35d36569275f96355c619a74f2b4ab962bf9b87513e49986790ea4a9c4578f93ca658e39cc752d3f55830d173cdc41e58e55cd4d88618d8852658e31d56bd9e83cb84664c23ca644d956618a4b1dc2752944db62c089b384c224e614caf6ab01)
(br 154
(br 124
(k 7 10 0xe10eb1116d44d0423d621a559202a5202e118ec470962889074ad23b091f286b3991015096112744ec3a93490152493d8430e4e4062741b6891a4e89d848997e4cd057247d1b20f4923f417098439eda5291f50a2244c7392655226a3db491b86c279)
(br 136
(k 8 12 0x2bcb08d27d0bd3e91b349011a5639538495a4eb917685a946baee385571c3770ea4fd8b638b93329f63958712ec95b16279907dd493d5291345d2bcc9912c4ada166938480a16a518ec4479426451b16250d84284b1b092744f22a4ef420c8f58e54fa176a10f67518a99176950af8d9aa559f420d5e284f62fd33953491b203911638ba4f497098453d33187271c3951867d186a58093b44c2feb680c9d763852753880c9e1679)
(k 8 14 0x163525611575920d6d20e54dae35d3770c8d2b17e578d3709af1f267132c66b937a4ac223d37ac863d644798ee11423ab5e464cc5db84d70e2af8f8c3958a5a7f598988b11e751aab688b52a2458cfa25d4a27b7da0937bc9c4479aaa1d88c448eda2c692386c24dcab9af1f42c99aaf172969fc4eb210428475a09f41167118ea1a0b876223c950d5b685edb6c2892dabc9c7924917a58d3f26691a4f7922e2be4f497088f326b0a246a8d52aa86da12741055a0af4699d46993f49ef215692e13e98457923708a5386c641c51ec71f44ca7899a98e19bc9ef20a5266c6c32da6ac9e9230ca794fb1c5cb68876a93231d0770c9c8b92773c4ec279)))
(k 8 15 0x4fe461853b51e4e49d5995d545666e53cd744e6631cade05591819b93b83a54f926e186e1308f349938d4957a4cdc5266eab1dac795d3449f6241c44c9cc2b292722e53e4646c50c8eda6105ec9dc22f4e1b6ec6aa256d8a94b9256a3e05650c249d33c0d3623410d791a661de5ecfca4d2c91c5c2f4e16b8d79bc6c6bae733a78709866b8c336dc4859c34921670af453d476ba6f1b4aec654c36a47710d25c9c97088d9e54b491de85af67634ca72dec729e51d5f3034f5ad41b18e1b6b5c2db4f2de5fc1cd5d1d5fb18e75b54fa5b0ca3a4652d1ba78e157d1bb1cdc5c5235b5c2a7ccc83cac0c259a096b2df470aab694b41303615e870df44c94b4111b7094b47a4c9e033d))))))))))))
(br 78
(br 99
(br 156
(br 100
(k 7 12 0xb0aa26121a539569109ba295b93c8490a56e112aa291792cc49898d4c64e7089b48c91a77272831907b9dbbeb621f0549519a8aec4d90656972485564b4a88838cc1482d154e0a787a5e9b242ef20b195dd1ca08953569a4bd4daa9457c8a4a629bc8c49a5f1345e0a123058c92f8693148c50a633b92ccc93aca28321a28ab45e4b1f)
(br 70
(k 7 14 0x105a3c5cfb123251490f25091430be4a69c3211ab198b8af7d8af92cf46b87b57849b84e71aadb1cebf1aab31369887b70aacc236d052cc70aacb9228e77dccca0a4a284458b9f71f122709550eae1599212363cc1420923255790f43438c9572ed0ea6b92248c91be49790b212bb19709564853e0cee1245daa7)
(br 124
(k 7 10 0x9b14e489255789b48c41967174edaa7b14f47dc24ed234d9074bc48c7e263b46f2271f57aac2cdc21fdae43cbf25eab4d8754886f49482a4a6121f5328c8bcf55e930e1899ae384791a489578fb4152548a7c4da8a26cf24490190857c9cc253caf7088f3ec65415251d5222bcab47d4287)
(k 8 13 0xaec5caee84349af4d56455d04ae89ec5c93cce9ab8a832112d8bc64a0c945365e57437ace2e5552d576822ad4e2835d5349dd6c3794f3d27aa6c7c49aaa5053ba6cce4213eaed1ca3a828ba4c99c8e32e112a47d1b57870a7ca2aaa8793893d566227ce10e1b6a144fa549db549d89f1c887a6ae249e8219c9370d164228e6914d34d14a0d561a554d56641a522950d548a625c9c35d2ab49969452631712643cee4aed1c248c9121e479765694e4dd1b4955edb3d89122e54d1799a82e124a8bb6c5c8e157b9c70871385725195eed4988bb84911ce2bf4170aec509c33d4391b44c70a8269136711368c9c2912669ea85562eca71e48bae5410f25ccc4709c45da4a768ab53a453f05))))
(br 150
(br 118
(k 8 15 0x32455a6c54d22d30d2c091148d0c55bbc8094721c80a874d90a834526e17c9b53966b295d526aa30b6715e97c3c3cd468a22424aac40a9ca4aba48502bb42b8448c77a5e87a4c875d8915592b5994e43c44c846a91177a455e21f432433728b2b70cec48e8a324c4a4288d1d174d94745d5e26c77d544d8cb651f34522f2548cc44184a9ec11d2a9f4893632c63102e126d0e13e875f8d51aa41a1cc924a990be41a0e9f578aa94970a0491a2ec912242a64255229f53c9c499c20e4afbe44c9c345328911c4ea3e5415264ab9)
(br 124
(k 7 12 0x2e44054e9b14e4cb84870e15da8235ce147e2e7d893c7d32246e11aeaf4ee66d5062709211e4ea384a09170a2ece16aa1456666122b90e236d373122e8fb84ea23eb90d34ccc45c976e1329311c45d8db8fb848142d9423cd75d8faa08bb7d91b4c89b2154e4c4a8c8ca3c6667450d79e9278f95f4666725)
(k 8 14 0x42cf533176751314da8281246a093d88a648ba661bd179092744c9ea2eaf92a32d511e6d8bb2ae462a2bb979653153d9d8a8ced5d3e891c05321bc99243232423acbc869333b999472869f0c58895926e1a5449b90cbc1d5b65551128f214085dd3d5723081629ad5950a204eb3b538455142eecaa2c343a8d53794f21a093d4cc6a8c5538d559c8440967198bb844f62e445f61022facc3aa448708970abcde2e4ab204fa31489ccc70c0532e7246a084da9c88c96a2222979d46da554514e5caee8e4bd178f8e11f470a5ea2a9c22a66022aa53a8ae12b26ba9e7f25eef1c319222918fa4be4a4ece12ad4e8ba6e66c9)))
(br 162
(br 130
(k 7 11 0x2ac4d9f7234bc8c919a09f61b6a7504fbad8c9a8aec43e565464e4dd518d9995449dd8470d2646ed262a094f2fc4ac9ea627d312a3372832ba385753f27af94f4ae465065f1f1c2466bab585995e6fa79f61c32329eab1c29f53cf4709494c4c23e519387024c4f25c6a244c8ca4c5468eab21f3bbf92744ed6257595049197f51a694944e5f33)
(br 140
(k 6 9 0x5d9855f54c53a8299cec4f93353e8e49541283339dbe4265ae2654129d33708a7956bb7c94764c8c4da4a2658a9e8b0d9666e7)
(br 146
(k 6 9 0x48d5123e991b673a0426e42988914ed41579515cbb45be4298ab64bd23a8a3e4ee66c924e49eb69ea66f9)
(k 8 13 0x21c97a3ee112b18ec49ba4e266262ee3f5125f3d14d7c897aec5dcf5c2648e725ec9202f93e93b7d93d4ecc929a55be54e3849bd1d5b29c18c43926bb29dc31fa08fb22464865aec4fab50e21c8148c9ca38ab9ba8224c87978e711c899dabca7a6e26c8a26c77429414ed5e47d5650d3753966e176c8480843aecb3c7c6fa089f538939985cb843488a932469d95eab1565c90757a7c5c4f2449721dcb9348a09847287769014cca389b1fe829991491a4e1a49ba08e7242a09eca39dbb497a46ac84d98683650a72ecf648d13338a751857bb470d0533328a34ad359209370abcab2cc1574770941649ce4523e5adda854cc3450433c85c264857c7ca6977a39515f65e3849ba9c85da36c53e5f2125f1b266a0c4cb8a6651dda3b4c5be947b2c8df331))))
(br 144
(br 146
(k 6 11 0x4ec892769b15e8735cb19ae2bcd720e0464864abe4e56d339da264cdae7d0ef889f2445da54d4d13f2f45e4e4f5339d9ae4ee269122239d3ba78f94fae47c8a8b24a8a45db31)
(br 170
(k 7 10 0x1af5112257b15011c2a3cf427b2314fa1cbdc224f2364a9cfb29e3788d26c77b2453dc2d591927122939933569ee197ccc9ba6265d3149c93a6227d4e53d66e19e84dd5ed51539eb84c9a382f8eae199c5c70a4e0c2a7b84384c35156d7622f272c69392753ca73ab867a2ceaf35c70a5f2744e6741)
(br 98
(k 6 9 0xb928e1ec9f38a812284668f174cd1ae12668b8e19787d9db546a93e244578df17247331024fa9dc33d28e9389b9da62262ab898a39233ed3c91a5ea724673ccdc34d)
(br 74
(k 6 9 0x49d311aa5589b6485dc9dce2bd27888ab0abca92b6accdc35d24e4989b49d13648a72831f15733708ed4cdce2ec8995e6924e9da44e16ad3427dda324a75072b0d)
(k 8 12 0x1772726ee109b6d8a3acc37a66bb1024fa9dc33d133709474ed11a4ac30d1ce29e4e9889f899af4d1922edc251d1fbe8c947d1a2bcb911b414467a24645ebb272da938692255f3b2764debae1769332469dbb44fc461a29f3b286a0c9c6a5f2648af105da28297aec95bb5c35d2ba51dc2386830d04f9a4b97ccf70a85276c8927659114bd1709176cee9e35d274f94f2c75156c4d9573370847b8423d4f7085db84df4128e464e1136d7a78e19d83d93eaf2b64f172469dcce7a0dea120457a7781133579334ed5644d767d2664bd3ba7996266af35ca3a673b44f2a48c91cef026927a2bd33266ad939176b92b9da269113d47e9e4f6824ac5399b869ad5)))))
(br 168
(br 146
(k 6 12 0x39c48ab3115044fcbc978b9b9c2ab6e2236e8247d9221c88bb4c9acae4a6a82445416d8915053e5754997c9c4f5b64f646d7266414e797c4c6d9db31)
(k 8 16 0xe14ac979c2254d593db42caca53ce110e9dc9daa4ed3310f274ad744c8c95c8552544ac8cb8cadc22662613ea723697bb67657caea76a728e9dbb49993d5429e5e29d2f9d94f9391399c14578e19584fa564f4d2765557229f710af49575c24bc53b8499a373b0995ae9e53e362863ed73025ac9f48923708a7acc9e0a246e1246d71aa70c9e033d14744eba48e9a3867a17191b8493db6aa2769b2aa4aabcb98893d4bca7c9c5dc4c9e8af4c87d389431f82d04938996291fb292331470d5602244d728f491369526697c3c6d94e1f5f62d6db51d2fa7a671f1562b4ab99c4e0b3124651e5627d43939274ae761dabb3789dc9d4e2e4a7405325966628e5dc8c70ccd1f28e386ab27a496526676a5493a6f05a68ed4ec4c8b5cadc273d942ed479194f95a6755416830d1264393e558d76a899c1429e0a9164891265cf19))
(k 8 13 0x47cb1a774923f5911b9da4f6116b70aa63568eacc0439e4e70917d89370998bc9d1330893d1ced28e9bc5d1324f1f82d04a393b51d411c2aa94f9dcf65e172ed1c34d1c25ccf6565550151c22f0130947c0d04a3d364e4bd3b2da43dc29d93b93d24b3a76899734112a95d36671113b9384dd1d3397a3e25e8fa670524e70a569a4ad2f2671325689a3e492b781a0c34a189b4290f2269f6289b2148ba548b92b551c33d4ce2209b6297daa97727d2b171c35380cc4385852824f9570515627df2c5a38e11c299c16a621498a7a59b8489aacc98b9270fa5366ec528f3d1569ea833373c64acab65c58112245ce7c0d667a28549464f924e87c44de9732f2233b99971604a1c5d2f8f8c53266325))))))
(br 87
(br 144
(br 98
(k 7 12 0x631933329c1bc9f6487da7d4a3bc4f9cefb70cec234739bca74cdc226ca69f48fc95336acbc65a4a1e4a3b4ce744c4dc9d3b6a827d22d507965b269a20d33063468f61c53ecb70c5ca3a8a3269a9294d51e7a184fb5d97e22ea52ac8ba7da6f92a227ca722f4756eaa29f519291729c8b9574f21f3b9e8a528ec91cee13e69b11)
(br 92
(k 5 7 0x384c9193850fa384dba08c97cd146488da38e19e8e123667550c98889327df24cd1b25)
(br 89
(k 5 8 0x93083739e6d51254fa5e4044aa7c3567aa58bb4c0d2769ec9f8b88d27de6cb11a798e745d26bf)
(br 101
(k 8 13 0x69d3c4f97343c9c5453e27e3f4d12a36ced4ce4e29d33a39191da53c9ea6f328e6b89f36e4e51c57c894fc9c5dcddda2db1f23eaf93f2779d04294a7a7e4e87c441ab3d15350e7a99d544f54b6d709392bb471224f89b6d8d570cf446a730124a96c7e9e49547155a3c04a393e1a69aa09c33d1ab339392d47d33898e10e14693da993d4fa949529e8fc966317095b68a751c529c234e8fbd2cf4da28ed5552528aaa8ed92ef44f9923b5c2575ab8522ea3d369e4958529f4d5e44fdbc53ddb5110f47343011b652cce4e5145f8c9a7a56a51368fc96632f)
(k 8 16 0x12f29c6aa2e4965f3329e515c23ce4f1f14a53d3b13727808a2a76a7a6ca720c591b49f76895a0ca799b9c26e023cd258f84d9bc9329666d728a5149b496761cf3b27698c969a4ed4e28eed8f8d524b3b99bbc3b956115c27ca223bd4a20d1926c535ce3b67688bbc97a4e4dbec1f4897787d8fa0e10a634dbcd9249d3b1072f08f8fbcc418934db9daa4bc93c4c384ef1f10a25e4ea71268f6d8db1dea51b6936baec4ddb655876d0d337395139cd3978db47e2e47cf90a8b9e86958ed8fd34a794e295db2f1da52d068a36d176b94108776b9c6dcbca1c5e4e29ea510f5b042236de23477b26a221d174deb6ed2d6a290a52c0436e4a35e2e39d4f3d1de6bcce7636d5326f3b1da92c5c3cdda8fcbe62bf)))))
(br 150
(k 8 13 0x88a92c525470911aa9895668a302b19298a2635520249b175a450e15d901282b14457e223552827cd14a0a6725648f345d116590f061868a9c3df34509188d54950a8c90557cd142aa9247df3252229516e543cc20b24b1283852c9511c258c6442a1e5653192c46ba58541162888e15d9944cdc2852b6a0c961a32d2a324b92548fc95f3651c243c957c849b16220b2c52563261464a235d524f992d3469a828b932998bb1971750473cce224ccf92663225ec0913acd7488be54992b54525365255d779255ec6ad148da4e36e269110e2859223db623dab0f1df335d83d90f4cb4d663257240480869ced0e53d3b49c3ca4a63171e71f5f8952fc12e9f97c4c5165f1b282284a72569e264954497f1f1aa4a95d2552299c5d96ed)
(br 156
(br 146
(k 6 12 0x5cc3d275943b4da38a6250d6427d2253d629887693e911da4fac4a14c5e75323e82be432465a45da1aa9149c48963599e871196918fc5c28ddaad8ef39e673b176435da3b46d45e3f41)
(k 8 15 0x1d4dd3d137ae914a79da539b4951972f4ac5d98a3bccb24edb99c4c2eca7a88bb29e8e32dda29e7b1b1312c491768c521e58b2e8e4c4b118aa4a446597e6d9e893aee98b2e671722e9e933aa8cb4ec43ce10df554f62ed5be8d524ebf51c526ab2f1a73b76834a5f1f44c314d317a68e744c76a5f1f18b17ac8d330a8bb2c93afe8301136415456d9170e280b9d8a20283c9d2b0da768fb48c6c6ba67131ae9ec7d7634c245a7171ab1b599272b71b18a2ae7b171e66dc7d7ef9069768cb24e99c156221505469271274be0a47eb2a09274169b4526755648f31968fbb54125e59ccc6da9d4b0d1769d8aeac4a8c14e73e8354dabb1c31fa0870d4c82d1c82d053b998f34ec8723448a954e2cc6598a32d3e585675d1565896432e0a6a9b482a562f19))
(br 162
(br 140
(k 7 12 0x4ac9d2b4c477ccc93a4b4d15d8fa4a5be66596635311f2ed3379d0492a673b0c514e99b268e4ce760c2bb2fe82e714712733868bb322a0c7d3d12733ae9334ac1435d3349452a9d761858a4ccbb649412c57ef9)
(k 8 13 0x32d0717e2fc97ec49235cc21972f17ef9256a31b1a61972fa88e1308cbb8aba4ac7c51e1e4be373d2ba32d3797a562ed5119265cce263ec5d94f4724eed1494ccf63632ca39b49514e998913692b592ba4ad044f5b697d263f05276769411b62ee83378f9511af139991f50c8f936c92864dafc7094aa1936cb23ed3978acbb4a89cf4717639cbf76a673b2b2a38ed80cbe4e51c709a7414ce570d17197927256823bd0f23e6d23f4923e958292f177131e71b7ccc48f96257cdba8a627c90d3b42e71f79d64b8cc4f9a691f26771284878918fac452962a48c9898d58fd4531978acbb6764bd5b21b5115f49de697c7e8325))
(br 168
(br 153
(k 6 11 0x11f2c2385aa2fccb76a9a53e7b1128288c1454e3f312a6354cb828cb2ae7b1926e53d2788a9a1e7274c6a632d1397c945f9ae49d970d)
(k 8 15 0x1254c492ae477b148da3e7391f558d749afc889da3b50e51db6cb0a7c7e7a32a82cbd2b88853e0b1f98a1a20b3d8c89bd4c8fd05112632f928ed0aa4f52f47dc2266b2324b198c148fa3288b54a0a0a5c5da524d76ac971a39c35623274ad1f0fb190cb82cc465c95466d24a5f911658f336f620db8f8f358afcc51c2495115884fc15254cb2c88ae429e228c91192b271a47c4ccaca7a272f12fa791f6ba27252caa390597cc6f67f0ed1378d938d53b4c6d54a7c165e57656265271aa4be0b1b17f1f9e9274ad1f868f90bf82c7e6232482a6473a9e3247c79ae236a9286c147397f111deed20a326272f92a445fa9e53932564999793b9585f94f4d17f1f4ae1a29f059e95d29e53c16623cc991e673a9e324f5371aa5cc454d20a79d4c5ca2698cbe4b0f))
(k 8 13 0x70cbca397daac9c51d772b1b73326695d34ac91f4454a2c52a14b3b1cf1b47caaa8e99a3f2fa4c3476aaa5b7623845f9b48fa8cc24052f24f33889173b427e4f1f19679cce0a1b4a347c70cce1b4112f1ae87c9d338b94f303418f93b2c651d05498d8bf1aa32e9e2ee772f1ab2b88893a568db545ae4f5580cf46597e2557643e662950f9e888d5479b160232469a948bb15f33123e57cc5b8933266a12be9dac6921918f905999179ea4497a7a99ac4326669ea86b20d5a79719dcf45f95f93cce2210fb2b1449de68b8d397c7c9dcce632512b32e8e53493c14f945e3e494e71e6bb22282afc70956cb998f345cab2cc2454a82aec55a8e45e22cb9e85350539d4a6491a91266e12668bcc58b19))))))
(br 81
(br 101
(k 6 11 0xb14fc14c49054fc8c48c8cc1492c2cc52ac82aed3f1f0b114b0b47885a94939f491a169144d3f0f10218e163243f43a9c3193e0ea8113233936630c7231da9f9387692752c2c49dda9f2ae62bf)
(br 95
(k 8 14 0x42d3f19c378fa4ccdd07256494999ba0f3b26c1ce3e5153f3387d4cc999b86f24a6295c4c94a6711aa7489373124a29e7785936b90e24669e1229cc952346c4ccde405da3b4fb219d89287524285a02816490b24b2146880a054b3b4d84b1cc496874f4ed721026f102ed1f49924a4952185911416669121652932b913b17685b25022054a53d1a9b93b9c40ab2908993b5722b49f267239389329e4ccce82a9490bb44caae62ef132234a52667a4652199830c947d0e2999338ca65e624b3d071359171f4f882c7c91a3448e662467a265058fc6526d7)
(k 8 13 0x4849b13626d4b4527f3b0ad14f40a6cde4fc9c4792d7dc3c7dc7c27dc29887d10b9fa3ea793b6c4091e8f893b6c9da4e6639c73cec70c8c93a3217e83053e87b1028753882b9d3b48e4ad70db3853e1bca78e107b87c9c48c7de67daed4e494ad1060de9b9d8204de9b3ee4ebb246204ea5683795a87a6e76a77391947c90ccc516660ef512469dcce4ab16bb2487a4e838a58f90b47d0727c87a0ebb09f5d90f4954ee7649130fe42cb48f8ef49e8a48e7305099588b14b4a7a3a3e506670d1339d9337c89f1c47f49e832123e9995147ce25053b93c95aeb9091c7d076d91f245e653cf31731f41d1e0649bc9993b6c6dbcd4e38490c45051254facddec5)))
(br 93
(br 150
(br 153
(k 6 12 0x8148440926c53246da5c4be9e9da9c86bbc628c948cc44bc4c65a0e41d7e2a6c977a6c779b6b912148ca0b5443dc29da9af9498db39d62d7)
(br 144
(k 6 11 0x3eced29ea71aa9b8d59eb9ca0c7ca287d62bbc4990e1bd259da6c9d8a3d168254d457c8919bc498e3416ab5c9da4676cc4a6a83131c2168f939c6bd04eab9)
(br 72
(k 7 11 0x4449511e4a8953245b951ce36cf93292a3e64b65119458fa46511539f63e4c992d346b8e1204953e888ec5551aeaadad16594cb23d4e7d8e73264a7521e49d167d8fb22e2243ce735e4ad513e6d8db8390f539277384ab25deed)
(k 8 15 0xa747cef0ed56e4e8720e8c8e72c64e9b24a8690743ae443c4c739b691b5c0c2f925555223253a8872e5da47ce735daa44488e547d8f3929148894e7d911929d489bb4385ce6bb56f66d1ce3eeee22c964448f1f69739c65a9e9e5d4db14e4fd54d593876a3c42a9e762c2691f480db55906da3cea23d0a23eaa23daae14c50e2b2ed898db1ab3b1c3236b92f39c5fbb4589936f126588f364d4c97c35360b448d167511eed5cc3caca62384ed3e4b29da01c08e13e4f229cfb3b4589da7cd446b9927c9aa769847c9da792d870be4708e17c91441ca791a26ed1f2d53692351c6b9725369f6b1f264a9d251aafb2c2a4bb61f45))))
(br 156
(br 134
(k 6 7 0x1b675136ed1b6929272e4a8b5e0ab123e898e74be4e3b5334db246d92fcc9051c6fe39cf33d8e726d92a5)
(k 8 17 0x39c871c29f1b7374f5311972f2d676a672b13e4c5335f9af2316239e8a35ca748c6c978c94cddf131ae9894f50c6accc6abec52a9ca2bb49ec1e4e4c4999f74514f3d9194529e363ed3335e2635c185ab4d1573d8fbe4a69365155d28b4d7092f46d1f277136a92346dda35d3d25487a268fd156213322e1443e8a48e7af9246a6d254b0110e6b819c8b45214c5555c23cd4130b472831f29b336492f5c4b8b248fa6651e7af927679d348fa6741528e727a8b1f29dd3d411cf336a852d744d8e7228bf42898afd4b450e793b55db2120a9d9ae51c6bc16ba27af34ee9e5749dc166627d0528a82a4ec909f7085948a954e1ae611ae709dca2c9c99d4e831915193962508db988a14c45464e565275ca6353799271af597c8e71b6d71373191890bb4aba8b5b1cf339d94517ea8c9cd747e8325))
(br 144
(br 107
(k 8 11 0x13b2767d276a727a4f68e24e465d6774f1955296f54eab330ee4587b1c5b64aca2a62aad3caaccdc34d2a6a29534ed1621c26e7aa2a954e296661cf5f92be4168f60e2a50ea45a4dc2294a39034f57dce1943dd14515c21ed4b0b49c716dd0495a7626f3b3e8a54ec9b9474ee9a7d286a986dcf69a42ce7a388f26e466fa7847a4c8128e8f9c68257d3b24e9dcf438617550e242d23ccaa34d9995529e529b75f28643d4cf9504adcee4ad5)
(br 137
(k 4 6 0xf91db4713f3b2831f28e4c53eef1b707)
(br 152
(k 6 10 0x16f28e91a029f23ca1a032f0ed5290b5be4a32c439926dd364e25eed9bafc458bf528fb575c242c7dd352564c3ca98f93ce9aa38a597c7cb5a5e26e9a4ed2f315c213745494fb4dddaef)
(br 92
(k 7 10 0xa710f276ef649ec25d9270a4c7c8db2fd0a1cef992a1cbe87d328c992a7ca8a8236e7a1f6c91cee1aa8e729ec9929d477a1e25f5d1ce99d546dcf443c969e36d41a2897b847dbe479c454193911504a722d3342c9bc9676a5)
(br 157
(k 7 11 0x18a92b2485b54418ed36d7e53a1ca29378787d4cdce34cc553b844946f20485b543791287738afa32c977a6c9b9a642ced29e6d9f48b09b5f9bdce2fc7d4f8bf32480c9d4e27cbf1cea78794d514d326ec51ce93877b5a4a4de9e99b25dea5)
(k 8 14 0x14f22c48c874dd7e2fe1e77bb48f8f39792fa3a46c907173be4878fb1b64d1e6559a65e3b4fb9594f91d3442dce8f8d383d044a943495da1cf4d3cc75648816d8bf1ce3a9e69f23e3aa3daa36c4f9ce2fcc75f13e73885a7c7db9cef168ed36cc74d1073e966062d336c99b254ef30d33bd7e534f96d947649d54a57cf31ce811e66f29e929d41bc31a041f69e7573b5439e9a42cc63a9e6a54d85f9f26aa7c6a93ea508a57d2314b2f76a3e53b2cfb13ef32a28096b0c6671da855f8bf26daae727a3b6869ba0e2fd4e50d0642e3edb43c9c19723a78d34dd3e4796f978c525699d7c3e89e50d373793364840acc50cde9b6ad3c4dd8a9f1f6a3a672f738cb50ca8cbd2b25ea3cde1e0de459377da7ca0941a29419ea9e3e51d4d1d4a3a145365f4514e99d5488a8e5153797b15dee1))))))
(br 162
(br 140
(k 7 12 0x54c9bc2c529e62c5ce7d077708cb43907529ae49c79d74fb6b0e735e1639e4617e811c273d74799476bbe50d3790b48c79d34fb4f2ca308e74890f708a3cdeba1e72727e6bc8c91a0b31b58f32bae126291b2491be69ea7136938c9d88e126cc239cd749f0224eb1a8d04a9a8e918959d8e715f6bd95f2192ef828f9616b2276d7a0ccc27df2604ab48aa248c14d4a91545625468325)
(br 152
(k 7 11 0x5c4b11da53a8236e668109635ee26d2669521f492d69790f35e9a49cd7a0c047da3653cfb878f343ca791b6dc9d7e29f0b29f236bbe47790bb88a51f29121e91a6de63e4f324eed438ef55885d74d5a4642ec6813e69b25)
(k 8 15 0x11f42cf91c3b10e16b98435e4e35ca58fa27510b5c2c97d664e958d78dcf4709512ba5467b0b939490e145dad331cf41070a2ed676a670f9589f26ebf35e4635d2728253afe36575273ed3309f93d063e27c99ac2ef89c145260a528bf17f2b17f230cba8891ac93ba4c9dda23f0b4ac14b5993a562fe46ed2169d90f958bf91dad1614b1b1c25460a87a6f2720b1f1124d907b5c8d4e2c3554dca89c2b0c8e9e1966bd4493d2470993619990b3843ba27c91ae4d8db7098447e1641da7811ae3863e35e5699d46830d16242d7112f6a9f291276a115f48f0249cc2354e748ac69235cef28599127859f249d3747cef1366bb4d75588e735ce250e04799ce7c9da3b6e242c6bb54c93b72249cd758a46b21e6913b448b5485b2485b02508d7b88f386923a4ac6a212785afc52a9c9394f1f2be7cb5e8325)))
(br 168
(br 153
(k 6 11 0x3546aa6c7394ea515d4f5ce5054e77b849e93d8ccec4eea62966eb0cc46dc4c988db2fe4a36e1ab91b67c90b4956224ad5384a6be526d7)
(br 135
(k 7 13 0x4fc1caacdc5f9cf432aaa7d1d232ba93a76accbc93a772b2028fcf43867691a563851fa4c346a992244a1d750d5254a444b1439361b74f12f6dd6572354db2a7236ba27251e6889ae49e7689c64ae9194f69e0f2a51c29f3254e7d897cde4b31)
(k 8 13 0x105494ac92544e222c70a5924e98a549e9aef90e188d24448d770911528894f94f5046bc95630d24a86911709199d892c7e6253c82c7d23217256b9078992324e8cde497a636b23286d3c5f92786a62ed246415138fa5e2338593d04a1bec29d4a5ca26414d56ba6325ab96c61519829494c6aa1d4b19e8955561a415311ae753564a1f5251aa9b1373113192ae51324ad71ae6ab871a4949b38477c4c92a62d7bd9b477aba9d9724162657555414aad5e4e4448d94e7dc167a13d52be4539f705988b29d452d3470a0b49868a553c7d2626ba9e32292a517eb1324a6d5c5fae48fa933144c829ce525236ab5e4a91)))
(br 153
(k 7 12 0x2e48cb84709ae612928ca62792c23866e4961b812768ca629119241519709315c93b44ce1276989c2492267098762464d757c8f1ae5cafc8cbbd1fc08e1354c926288a94f375256a48d786a7a1ab2792a325654d98e646b9b64ed9239cd758919222f336d4a4ed573f)
(br 135
(k 6 9 0x11f5844ac445d64e4be1b4922280cf44ad3dacc94a394770a271916570a9a34d0e42d4f2175912562d35e629b256d90b978c93e67731)
(br 72
(k 7 11 0x10ee1958b997873c064f491ce978bf95a3e49e930d1de8fa2235d5580cf4ad90b4ec9d90ed72e6922a66b93735e4f0b1ab3d1af1fac93b88c9462882c95ae39d3d93a271912a1aef95298a3beaa3bc9ba3e29ab16b8d793c2e4b31)
(k 8 14 0x20b49445194c49894e929f6445db6326288a4a4063f7529e97a3e20f2b20b1fbaec4a08b988a4a8c9619891f44c9dc97623129a98a3e4de4a2332b26f254c4a4a82a38ef9dc9f7a41c9ba3f9f69e04838fa0df274d93b6b8c570972898d798984446924967a14b0b988a78c9e4a0a327d9da47d0b9288fd048ccac88cc485c946ba6270e644967670ec462435114647cc95313094d1432524a8fcc498c64f242c8f91b9ec1449e930d0d54f65697c4450a7688c94939274adc31917e779198fcc493570a7a0a7a98a32444bebe4c0c14d59292747c88d2446e0b3d1af194c49d9ab25ab995354589c30532a828b9387623124a649116a94182924929aa21ce1829871a6d)))))))))
(br 92
(k 7 12 0x10d4b498d1479a23251b682b1482a8a628f92bb212630553d1c939598888bbe6624c6a229c7ccc68a294a79c821532f99690f244acd446dcb5454e64a08b29d4af929ee117e53d06433d17e49d0f928bf1ae95d3d4124e959274ae9ea0c150d16293c968a21c45a4c708dba0a96430b14a14f41868f31e64bac64a244fb504a3d760b1f)
(br 98
(k 7 12 0x13b36c88a9cb313282cc45394d41e423228ca45514448bc864e0a68c90fa7a9c82a5c4cc9c928fe8c8f99ca43179885f95c4fc5c88a629ca42a79da944864e2fd0f9d91124c45d02a52ae629b11f3bd1741c8ba5d4a27d5713)
(br 89
(k 8 12 0x12d1fc9dafca3a5c2fa9c888a53844c62e9176896bb493a9e8e244d78084862ee122282a441fe2e0ff177da967a9f05b9d8ef9787cb5c2654ea59183fcf5472af390ff2d14a4fc862e6f07f9e8f92664615d479d91e1fd472de3fc5d3e13eb124f3d779ec48848a7e2eab10f58905709312330f5293125493c1449d4b25488b1294506af270febf10552c3ea25054f0eebf43c4c94a878912957e53c9e8a27cd722e9109f8ba96430b)
(br 95
(k 8 13 0x4344b8879bc84496a2b109725aa71f097caaa70b0e24c90b53cf4aca9a516821e64fcf5f214b3d8b892cf495c7e0a1f337283514844f54a2651b58d1616d724243d5721c834fd62575211db51122a2a430b2ba8da8a45ca790cf54a544a74dcec4c9112226dc2ca29ab014f92543c85a0b45589051b6ad1f285a3e9f22248d398288b2668a5464ab14883e92e41ac5ae27eb14d8b12053d20a4be430b2223b6429c8b453a437f24285a7b1752c9ca28454153e27db63e50520a496d69fac5ae5444fd622c69b45554588b1a789fac6a2526730516b58c9522405361f23124a7924a7f10b3cc3c4c8de9ea3e9124aa49194153d7cd444dc97a6f9554d278595d49e3e2667b4513d8ba3e514832e292a7c91caddb210b2909623e67a8fce54b31)
(k 5 8 0x14e3aa4a1f4838f847216778790f1ae48cb448ce62e9f12e226262454e27e2eab)))))))))
(br 150
(br 81
(br 66
(br 118
(k 6 13 0x9b3e9659892726e8a4e5c2711369890fa288f29dc28124e3bdc279126384ae156f31d58629cf60e4894fb1443a6449d22d512a58405a289b988c77084db1ce748b2470996649663bd76a1)
(k 8 17 0x1651cf433ccf929e7dc8c5e86f61cec9289f73a0e77d04619f254de630cd79d883b0cfb9194f41cefa0d6c379de23d2b0fed739c4bc1c5cbbd86384fa41c6ac45f747186708c32ad7230d42222bf648d76a9133bc9b5eccc3890e30d41568c33557250cf46397e15e89255922055a3e47509e7f1af431aee13bd7244c7d254c91c2ad1f2648bf6a8eab95da4c112c9b28993a89b22693db4919e7311367d0e7388c793b857b0128e5064e989272f519ac899112c92ec4cafde63e435ea27f3be471f21a1f31929e31e8e58666e13c89b49c7385330a02e140898bcc834c8815943cbe439d02e15692110f5ec443fbe43e4ea21d7644666e15c8c3077445c27550a9c778e14f8fb558c76d907618b918ee1918e130c57987117989f31d895648cd949398e7535676c5))
(br 72
(br 86
(k 6 8 0x2ecb2926f913388b546a986e1136136650c69580895538ef49a0461936a2855b0cb9087619ae659a9aab1)
(br 80
(k 6 12 0x3786b354942a9f4d51da144c9378f655a54808e15390f999da2025dc1c53a0221d1ec714e90c7c61b5c61bbe6a30d2a3e64a3bdaa75)
(br 88
(k 7 13 0xcb06f4d8c3709d431a324d8c91f2ed534ab451ae739766591f204da24e23d4931b0c6b9b6bb1aecb1b69b328e73ec9ba36d711ecb2ec7391e551b69f91e9b08f73b84eb350f94ee4e35e32324d74dc94579ae4d49b328cb35c9b3690d3ab54799b63ce1e36e3e30e0ec5)
(k 8 14 0x9f13549e248fd645394430ca311186499d415d26465214fb845f94e9924e224b0bb4359a8c3186709273324e9983146eca49ca7b0c61cce6a1c52792aec39e6aed22693c7cea3ccdb1cd1b628bb27c26cea4087331cdea707563927408c78d956ed4ab2447d1223e893685fc9cea2bd2526b1115e61c858a186ed1dabb1f2645da90c7d2a4cb546a8c37c87588911266759a861c458a4ecd549492e1449daa316775d28a4d93ba1be431e4e77a04b4a3e9c95f44ea253ec3357691f223430e79992376a3f351daef1da918c388b15261f2738a7cd72a75186319273b18a9921d4eb9))))
(br 60
(k 8 14 0xae43893229aa6d1862fc8b4d8bf30eda709d490b14909316289d8c74d8c36b8d7899541cf2161d148fa2654d1b4dcc5929512676a261553b5145963331618830ae739d51308f5d875a3a5679b0c4782b9d54e874086f30c769f29306576a7c32a1cfabd09b4a895186e13a8936a843a3f4523e89cc4769f57a3cc7d3858a9920e3a9457787d8f996404af47c70a22a763966102384eac30fadb1f2935d91f3bc8390f2714e77b8461c4d7aa12aa328c36a8f90c380cd4d5b6843c446566b0120291c7c648514d622a72a8f335490af46db268a49d4d0c74a88cb0ceaa71865eaec255f31f98ab4869c224e50d25394c5dab29211aa5094fa89c249e62eda3965151d6a62ed9d889d4453c34384ea40c866a4945443f9d6669327a51ce73aa9caaa4e2f4873abb622b9)
(br 144
(k 7 11 0x9b3845f9c27d1c247df226cef4d502b917e8926a23ed711f3b44ceaa126a15447a1ee12e4ea2f5421924544ab430d7aa28af3ea629513647a26708479c473a04fa2cd1f29c629f572354899c2810eab956857881228ea62b24619c2ad448839aec94a8ed1af2515e6bcd430dae75255426d)
(br 156
(k 6 10 0x610a270ae45e8c34366a47cc51f25ccd4fa505353aac4951f2ad1864a98a4d55a5b50d64a248691b555f24ee4aa1)
(br 48
(k 7 15 0x50914619625ccd419572ed18abd08224dc2d51622da628b47d126414c5864ece7898813150d4d8ad2f499708d54d5723108753d1f3bd4e29c9b2de6f23dce39c478fac3838e1355ae30d7f1b19221c822f66221cfa325c230d728b142768ca114ad9a9419298a4a9aaaf)
(br 168
(k 7 12 0x65162ed12ba0a268c9f2bd0c9caa542e592284ad15ab9888b97cd545e9622c512c50b92c622566462c4f3a0c9423e0e8d8ef898c8b86022c4acc7df22247d202e117662ae62230cbb2e4385aeb186cd4288c34489b112d72bd62d5)
(br 36
(k 6 9 0x1dab90d68f847cd602812624d43fa0602ad09f64a5430c9576a844a942891123e48a222550aa459aa4a35cc3384b497335494ea32daa30d8ab1)
(k 8 16 0x27644bb4a09425553d5ec949514176962d5112c51555e89b3a8c551ced6a8953575a28b312ab11354e1ca9111af5f1aaef14e9b464e1ac96d494d51867f2234346458a0230cb69b385f21258fc9c86bbc9e9629b44ce1a091f4048fd7c8091f404c6404fe38cd450bbcc51f288a02d71da73c4c99a7a142ef7698a1d6029b2226a98ab9142a29aa62b8762311c2514d528a70c6c4ac7dda23eed17a7091f76bcea6254c2c7d132eb0143479c968238464d549514325112d509f44b16226549f35480b5c3a9635923680d14a2b85f256d3d40476a034338450a1e35d6239d762b54e80a6c2fd12c517a62c66761422b512bb28244a9c49e8e99ac488b1450e3628626ed1626dc7e6b69)))))))))
(br 105
(br 66
(k 7 12 0x2cc3b522bb47c57a6430d222bca7349613a8a726d02565196a8af29c5913655a062214e914cb1430d365588162840b0c4caac36cc3a3951444839ebe43b936e1538a78fae470907888f95067a16c7b1f29f2ac815d92f505258f863b845d1d60227c7787553b0c4f90255aecb376a848c85db0e22ad)
(br 72
(br 86
(k 5 7 0x187352c4a8a9cb291f31d239ac046a9c3210ca2ee6b19)
(k 8 15 0x14f23e18d5ec315e1dcaf349172cd029f15e930f34f9262bd212ca8161c4479890abc88a9d862edb62bd2735222204769f47553966990bf4f91713e650de9da2e6d57830dda8fabc8faad2a4cb545793b1126523e759a86f1fc8dabd2a15e651f295a2853cf64a26c8343c4fc7d070f6d75d897a1c9ac5c8db5c47daa47d56869029f12a2ae4aa7658c31bc43e9b3122e0be3628f179babc9895e29aed4464e3562e9f25e2062e9762911434619d48ba9ac509932d1436a1a4593f25101b59764467f35222d55f8d743cbf26e709571759ac48ba4a30cd5222c512f889b6919aab1a8862c453b18b23ad862c449295331622b1162d59e8b11626ac4521a3858c5e3eb90daa290711ebb47d010c2808d66a4f457956ed929aa47cc72ac6b94ebb2e4b30db538c38b8c376d54d51868fc94ea3e4db0c3298ee95bb52aa1))
(k 8 18 0x354538ab5d99659a84708811d5865997ead10251df235481a094747cc59aae45792741c8babc8da6ad70ca39a1a494c5388654490d3a88740a7c314e2619ae930c3448874088735ceaa71256198a174d53891744d0230cc544cea975891f2bc57b14a9a6e654ca1db954d6366a8db86ac52a1cc7526a4acdca39af1b15ed54c8a3a02af1e6809ae4055e46d2ea70f629e362c475868750f9619c27b20e9327d1e29c53cd48f9d502bb13227cd729d62cb081186f953b1c45d3eb35083863f3518640a8224dc21271f6ac845d962aa9ab11177195684d9b75b0d761d1d3d2a23aa8eb11023e53d6193258a9c61c7c4bb15726d)))
(br 99
(br 72
(br 86
(k 5 8 0x9ac327a6f10efb0875dc047d935808d58f9fc4d50147d8644d568926a4a8954c556a7)
(br 80
(k 7 10 0x750de3e51147b0ca390a2167a9f0deab2227c8e117255cd5253566693222386b62234f10d88a246d9de8e24cc32ae669ea9c5466a2e64690a4a2bf250eb357cc7c978ab7ca9a0d4750aa93be66a0c32acd4852562301)
(br 92
(k 7 11 0xb2b246197645cdb628db53c448789f3ed7650e3e26c8553be4444ea30d76154889d54e2a2f98f98b351264f90227cda264fa2bc8889f7c9036513243df3452c227ea3353289b12f53a04176768ba4caa2caacc4443d449dcc64a22355136929b4989ad3e6aa8113627723b0cd4eaed)
(k 8 13 0x711f69b136af1de579768faac5f956990894f9514d8de224ab3ea4a5944293488a2445ceab322eab22630d36bb9990750c9f1214d94341abc5ad2f259213bacc4c496a9aadda3b52f1769f186225da4caae3e225450ab350f9769434be8e9990db28e13b486a3e4922267266999a9d4a895149ceb251277687791a228ba554ec91c2498aeb8444e9e6f10748e4e98bb473bed252fd3e534929c22226d23f5d4853576a4c8b8878b46976a7d5e1ce70a4c7687b70a65662149922e9f29a9d94d93b6c91a5e49e2e4c89b498534653d4fb854ec5))))
(br 66
(br 80
(k 6 9 0x22eaf0ea2286f6487536ce140886b853e23ee155aec2a8af515c2132e12e8eb011862ac9f2028697452d864f9d5c2a7)
(br 86
(k 5 8 0x13711186f91b74124637a67011f68bc7c137317c89b36c5eb0c9f2ae222e682a7)
(br 92
(k 6 11 0x1c27ca4a3ea2e59a4c9719270a2e61864974754cd253ed7617b1162a6c26e223863e5452562a6451d268b84197711205b64458636c5da6df20f65dd3c51eaa5da6c4b9ddc2a7)
(br 98
(k 6 10 0x23ebb1123b532ab132298ed45c90c469e3b93b8ca9c444ed49869558694fabc29dc2254f248476b85124c498cec4f87953b85020b69f2cd329b1c29d89b2be2313)
(k 8 14 0x39d230829321c889ce49a246190e919a4768ed496d290a044643e9c477a028949890bb46dc0536af2022bce14987d4baac38a263e6b660c874be8e30e7a41c98c9c8bb85da49c7f4c48b85f76b863e3eced06f70a24379a6029f0bb4d8f93e9414868a4848b813690ea57d4c9daea51eab1118641c9dc24659912426dc3392ab213493149c49bbc9da9e3b523a98ed4ce2246465a264ee13c83db84aaa6d02a7119419075592e0c6ed0c689ccc91a4abb4d8ed47c44cfb014f91944476921495769b1c24daac3ea0276a3e9f44b24768392caed404e2515123c901408696a93b0be871da9f1dab31daab64a54a0a0247d3e2bcef06f6b2635523279538f93b5aa4c42ad31a88f30147d9299)))))
(br 60
(br 98
(k 5 8 0x24caf1da57a545393638712b2a6ab9070a4d5e891197096699)
(k 8 14 0x1250daaf0f635cc307ee13aa9c9f0389f52630d1f1692d27570bb43287111ee1768e15d9f53e0cba29142eccb20dc2752a27d08f70a054ebd0d219c7527c9889b49e9a446768ba9c61acd92222a722276abd7a951011c2186e14c4ea4452aa70ea53acd923b49f2624aa9d7a991ae4647f26288a6c44a558612b2312b65222a1d349994d655873524e3fa660230c992a290cd52f48d178f89512a550d2752224aabc889b6d72461d58651d3e51db69b53ab470a22186b30693aab6024846dabc61ab63e17b1126adb1364d586f90c308a1ad466a444eae15d927444ef1de93b5caf21a0ab519a9111f37521b353ab854ea1049a4b110a264cd6a2b2861911a3a9c4d565499654d54f3321b1f3a861c446195590b867a0ef3aa4ca7a0e8f0ba1b4aa204ca445353aa6c44526af2a24464a444813aa7ddab9))
(k 8 15 0x494c532426d8a6911f2ed3e4b94eb93025fed223e620bc33b0d4e2ec3398a9f29c4f92531536310754d93e27df22f64b695ca043aa4a09b88aec70c7c4466b014f901579112054e0624526aaf176a76489b976e12229b11149abd8a891124d5255793513f251367547d724d501598351d54e990e25995e404809aea76489b2258a95262226228c8814663e205554d451cea4aa6b114654e2658913698d04952266c539b6cd54580ab45d9925e9f2202e13e68a2722aa243794e2ee1b5114529eaeb0ae1a8a73019a95950480a1a88da470ce47cd5444461c36d227c70c36a2385019ccd4ea45d414448fa7af99292aa1))))
(br 93
(br 66
(br 80
(k 6 11 0x28ae11867caac810e1888637c87b6d8576493e40864bbd565d222a099229d11709d44fa363bd022451e44d56ed)
(br 86
(k 6 9 0x6d8b2d1d3b8c92f1ae7590b841c2c347861d950236d723bcbf55c44b48c31af5346d1e46d022055635c755cbe46d8bd888897c8709d64341)
(br 92
(k 6 10 0x12314e4dab229d2390b84c92ca30daa3a90226c81136c91064db547590a4b410d54990e39d6630d4e3543ca76c34d8a722c73c849155c443852621d4e2bd561ce53b0d36f9)
(br 100
(k 6 9 0x1111262b8ed488e715e574d9671b1065989da453e30d36d513e12ec50c2bd262914da0497a0e222a0d451f51ddeab)
(k 8 14 0x93156a71ce26747868ca9b07ccc73226c572acc23e46d1577b43e7223d1911e6aa6e426926e3ec87478d7598e724c329046b10732a1d363bd563bc4d994d52ac899c28f4f9c44452648493478e71cf4711f111872311e934d888b548fa3d3e05f37c340adc28f53877b8490a66af44d56891121c2934782da428f46c43a230d5392f21d661948f11f214f9e424287b84875395639c8787f73da4148ca6121e83c8536811263285b4d96630d3e55945484d2222af3c8694482fa6d020e54106190d144da42691862253e55936916aa548c8c31a440a6c9d8ea4ed3140a45da545216a8811de53cec8791f90cbc3a8e79090f76d1d23708e13b6b227c2bd8648536d50ae6ac6c2bd7a90aac61a428f13e3bd86385221c2fb4da0622c5)))))
(br 72
(br 86
(k 6 11 0xf90e130eca6508f2adf210e8f204ab88a541c2c32c51e3ed723bd56204e11a88f20489aad2a3e48da32c332cd45e493a6a21a8927449239e8c32ac61e0c61cbd131373d888d70d730d449dcf642d5)
(br 80
(k 6 10 0x55c44a6d141bc2e9a586499564ecf32ac6b3521a7684fa4307186ef0a665a9cd79a9d4889f255c944f8713e51136c7ca7d1e3b63686838a27074ad5695)
(br 92
(k 7 11 0x9fb9c4fc9c6acbcef0bf4d8f922d3e30d4e50cef243351ce61a6f2a751ce24c9f76877a7d860caf9444a2484445ceb12429f1de88a6cc63b48b2cc9b24ab13ad7c194fe174c622ce287126928c54953e49488cd5621dec34d8c327c2a9748f53cec7dabe30d5f388eda1923434a3c45219a9deab)
(br 88
(k 8 14 0x276531b68f32c4d9c226d02750fe5588f1fd1920ec936ccb35f2a2be9b9fc83c6461a6eca9515e2bd3d9394f4ce1a35c9dc9c9b88b54408fa1f46b94c619ae8f1f2cb3286da2c23e32c3137334a9ab451f66186b994b7a36957c969254d54587d23635d1e55a5430e1a6521ad5a88e735c6bb0e7636c23daec33ec6bccceb3515d23689d7d433f8e74ec8fa1a470fa4198c88a5e7f9388db9c86c9c88b5d364463325)
(k 8 13 0x70a7c619ec4f890a7dc24d66e6509357c6c34a22539366d92120e87bb490c453e8f0a99963cd1ee1276a6b0d4e24c6f4d9114c4888e19a8ef76917531db4532c9d9ec29dc23bdda8f4fa041bcda499212bc90994939d53e1d5251cf111cf214d83b4ee630c33087f76a1c4464e2263e20e9bc9d137683ac9d137da7c6190249cfb4fa6ca88c357a2625cc6ab4ab54629662554e4f8c34bc3e92a384ea2d0ea92875a395e1a3cc61a5ea70c69b2cd0d1de1bd4e1c4634d95e360e2bf0da7720ca39da2e91f3b52a9f20e2e89f4a8ea9b6a9194846d11b989c2750ea951de70974cb2ca29ee73a9aa39cf32e9969b24e25ddeb304d9d9da9f408ef2549ab54255de7b095779c556c9)))))
(br 60
(k 8 15 0x24d110a28f11ea711e32a7c2a90e29d66810e73292144470a3d0d4f9454354e114751c2a2c6c88b559224c9b62a2432a1a15cd719d2634840b0cd7539661953e3b476a3c4da058a21e4d9a448587456a8810c340a6d92951c24793b2229098d264cc8f25d664448b0ed61a3c30cea8753831b2464a1c73a4c88a26c34d9111c2654946d986754fae430e2224dc235c7f485458d861cec93bcc93af457901a2b84709d51e0aae186888cd4755c8751c277b0c92ae49b40a846b89b39d0e2428dbe44792b110ca40921a29733561893c4461903196d847b5c88a3290b0c20a1d7aad)
(br 144
(k 8 11 0x32a6c435364949b539f41754e11f353eae43e8799957a2ad8a891ce9893534931628af6aa54618b92f64a1ae359a88f35cea30c694aa84329413cd553a8814a94548c47b8440ae66a1ae618d25c9d4956aab425dce53873a6c47a7ca73e892a7ca71aa9b1c27d5c88f1c2651d457b244791b23d5e4db1512354c94a865116d51aa8f09b6a87f26d1e6911e8910e81186b9568db0c6204d71acd488c94619d461a55426d)
(br 80
(k 7 11 0x222c321ef920270a1a7c9012ad1429e363861a30cd747902102892d286d45392a876c6c812e46b3511e5a5da889338686114e6bda5339a8c335eaa75088a9cef6190f4d97223daf251862bcd78d9118689f24d1e95)
(k 8 13 0x28a9f13653c6c38a3c3b53eb922623c4780487a0f690ba614d88fb0c2aa6d4e1da188f9b4a7c43966a710e3146230ed230a6d72810776b97e5150d3e90219535172d510e81106754b88b3ec24cca7d08a811d53e18665266d51ab252a33521a516367d0a618853b4996988c28124a4443a5c9d536b1075618810ec37b553624ad54f89ab5d260de3be364451e9b2bc6a9c29f24aa75e88713e451d42294f1b0ea8135592355132bc185029b62a2432e6e187695163665475868b10720656244d644dd14309a5aa4351b648c326d8a9512a479355c87540832cd6021ae4a8af4b936d50c244a3c47ae46aa06224d440a2c709373329e32ad))))))
(br 72
(br 98
(k 7 12 0x5649f242e12c48b9194adce5f9de222c313b70a7c65ac4cb37117889c20ee3db0c4aac4619e6937682cd7461a56ca22c3b8d2c322232a4cb19ac6c8d8f647cd2465c20fc6929e2239c29a554920265cd5628f1da1b5621f53e1ed1177ae4618ca6b4cb368b245d1f9a89f4a9591b64a1c2979b4bc870b0cdb35186958888b27c45bbcbf0aac5d3ecb0c61dc8f36851429474ab0e42d5)
(k 8 14 0x83c9ca5bbc8f9fc9309f939c241dde3851249d3580877a3d1b53a84889264451b5388f29a653563ead11f23688c9c23ec7194a895a285746c18cfa651f2435113190d5164e8c8db29cfe959a88fc9e4ab111f44c4da65da12a42bb50129d4227c7743493a328da1a950ca4ad14479564dd17544ca3e51145d2b350ca55a3686c948ba1a21d2788b5562cb21a768a72c4eda28769631b43449a1a5586a7d9a93b2ad0d236559f64a24c771b6b11365d1da8f9b5aa0773fc7c369deed42b249ba1a5463e3553240499569251942e8cb350fed558afc908b34f6227c87f45e3e24d4e2c2d506d4d5aaef2264db6dda39c4d9b46551473c9435caa32cd562b9))
(br 66
(k 8 15 0x444e145c47a1af311e56b6cef08350dae77ae488a2e2e499355ce798d76d9dec90e63c992445175c9194c95abf15ac31327094123df2264c3979258b9411aeb9324c322ebf498f332c5095ac32fc92b25131f2423089b70841184e1448933c95113655984e113670a25921e52a185313853251ce113ec3186779c2c950bb4869e64dc8da43476b8e1265b639c35de71b2ad9214576a8450a659649c9b2657f0121e9090f4868a35cdb9b87f26c7cd163640444986e1868114042cb851e385115694226cdb1367b1c29328e8726572a70799de7d4c4b9888e73bdc2444f3ac9173248cb847092b11b2849936c9126790418889f70a244fa36479a5da4849096d61c45aac5)
(br 60
(k 7 12 0x17a9924295284329928926e478d532532195123ccef30d2a385355c9252245ea64952e63e932221c245a28ad2e456973331431f9a951444a1928db32cc34aa9c4353228ac35088f2fd5b010aa989451143eb2512195321debd4a89f1c231b0d4224ce7126db222bf5cbb4348694c52a4857224270a4d12c5)
(k 8 16 0x17cf92846492486973391da2846491465308ed9c9014450d47ea37b15a4dd422f4a18f8992854e14232c6c3868f372e56369151868a1478db5cccc64871588c3449423b470a846a434891325088958b0c3893256afc4f8f950b2c3991ebd22856b845f89965986b12e4cb450aa569513b5334066b551514c8a74451235d39282bf1324db2c4bb0d622c47d5c8db3cc58b0d43250d224a49c7ced4c89b494932a265a6562d51623b501509aa46488cdd4522f1b43476b544fa859695097888ef26e8dac4b93e91b30c6191e691c52a24c22ecb4f927371e745222349271b23d12c50711566a628933e5722ac77974a2af4c54490122471354c54a8a73542aa6a7d255423255a1a47118ab91264454e80ab451592155455688f1bc65a7d8a892544f9861133564a84db21))))))))
(br 144
(br 81
(br 72
(br 87
(k 6 9 0x276284bf2966b0113b1dee19a861b5622c518680935314ad1aab99986acd63e931c26486db1d1aa71aa49ca124e9529586658c324e9f628448854db9c32c9c65c7ca2c3d92ed)
(br 141
(k 5 9 0x57c91a6e838d56bd3c6ba0e8f1aaef1866b8e79dafc858c331d1335e6b1f)
(br 69
(k 5 9 0x3b49511e8fa16a51cec913e11eef41d86c518a29ceab932c62a9a288d739e76216c93a956bf)
(br 60
(k 8 12 0x80a045c9da752946a9726b8ed89a6270ef49e98a204a72ccea769c244ce118a76b1c53c3f5618a51102599d4e1186899c3d5b7954289924053d528c92b5db452024ed8a768c91ab011aac53b47a32447b1462b54da4050b3b45398a7691f42cedd295453935628c776d743a992629b6de51d1f1cf0b186c518e56bb756354ed1aa76ef43a8c34998a76935385253b77a55172649aa6d99e1c6a992528ed3577a0b4510c74ab248d21a619daa5ae8c53b49a93453c4549284aa2fc6518a8f434b918a76b54da144ed0ca76b2461a968b51)
(k 8 13 0x31462b5493bb448d4a30dda315ab7115a42ced529276ac443b54af92166290b378c59291f7d8635394576b24498c329d8a5295a1d5aae117e779113bd3b6283ed27358f8bf39cef858a6e2461be602222c317247d8ec9192e11928d538a743ce715aef769544998a3250b538c57685c94b351aa52cf453a175527725de8754f51f26b0131464bb455c2f4a3b51142c8594e3269a0dc68a732501186ed186c5ae90d2b4d52e4da30c6491aa718aed1862e4ab6491a495aba50f9aa8e19e9da928933b51f9aef4629aa42c63d34ab8d1122e52630d8a3254e31ce776d744797e5c9aa6d1f2768a7708c564d16a267)))))
(br 66
(br 87
(k 6 10 0x4c5273cc618c9738a7798e115b93a634528a93cf5db472263263e18e897694f411ae708bf768e1539554f58b1108d3847dc9dda35e022fcb95392b27cbf30d8b3b)
(br 69
(k 5 9 0xe73cc2fce77694f41202628bf53cec769de808db53c8c5f89f62c444adde113275f89b2fdcf0b)
(br 60
(k 7 13 0xd739c70a4c2ee4e3b662f313d618c379837aedce29489a5698d1452cf5db4727a998e1628c5538e730dda38473adaed18b254353dc38c51aae14f5454346d9ceeda88ed35cbf8dcec8f9275f945385de29c6aafdcf0b1c2234db3e54e385271c34f46d867d90b2f461b168a2942ed86bd9e93917b3d18677d15da3b61b2314a3ea4a9e8e7859122e533498bd768b93854f11)
(k 8 13 0x711427d1da7c885b0d93451933112611592575f21f5aab90a626d923ccf91af11388c33e512a515629ebd2545eb14ad308d751592e134292a1a5b67a106bd18675628c31aaef17ae7858bd2045ed045ec454e354a0be63e32602225450e287102a2864b9e769b1ce77a9462c4c77b85da26c93bb5554945e94b4518a56992e10fe31d8a8f8709d54e2fc30b9e16b908a3a8c352a243b54a43d015e9c46aa86a2551c25c8c39ba3e53d4e2267f738c77793b39d7e514e18387d3552547d0129daf1b))))
(br 60
(br 162
(k 7 11 0x30c64a9c779870b1927995f85c7c6a8a73868e51e3e2f4a5386177914d618d550861b555a1e69db0cfb52c041951f42d92708798c54a8914242c5d8bb61a95aa2e5c242cbb47d7b3d1aa649721bcb95e85eafcef52b142a84fabcfa30cef2bc7788127eeaa895ebf528a5448c3508ef18916b541458636cf65519444a955aed)
(br 54
(k 6 8 0xc32243a8c544b249a8d7648bb6aa543a9aa21d021ab3515f253eaf488ada554aa1873598ab41d5861f57aa126a6a9073ec64a9c73c2d1f3a98ab9)
(br 42
(k 7 13 0x50b0c3fae4bd1aebf1514a927aa8c92b477ae66a2bc49ae44a906bd28461ab666384e72867aa7061afd1a4a8392da7514e815095a19661e557952c0431e9e6a893b0df24c5e71f1662e57e202bf738d577c2c4094e449135e863b252a1cebf528c32949da9a52b5489a633556bb46d9062fd4a30d7231cef4a8bf67512c5)
(br 30
(k 7 11 0xad284bd3143a8a120db4534c52f52a23f3556cc4448a74ab846a9f4618bf47d0227abb2a29ec7c4da26ed1af01315aa47cef8d93549431cf4c51f31f1cf019ba943a9aa64853a175521652cf5c21d473c2e22b9)
(br 174
(k 7 11 0x4c4b91143ec943266a6511a9e8bb284fa5451f5c95170b54768ed708c32b662176bd285013ea540e57647c11498bf4361617a8fa1639bc8168c3a8a36bb1870b186939e8f91af1b4351230ccb24ebf76a943bdaa7c88f768ef31d261c3353b5b6354c336e7629616c5)
(k 8 17 0x13127653e67530e14ab1c314bd3e9131dec5529c2d52666194f4c54e859478f91f12a6ad44890fb5d85dae6668f9d74247d271b6afa6f47172c928e77a3f39629a909339cea8894740ae4bfdb493a76a51275d933a3b86f218630e6ea51436d15b3180cd44093b52861b548f31cfa7091f50ca1ceca9d2539b68ad104629427d3866aed0415e94209361b85115c84c586759a8ca204b9385aa35493a76c33ec54e6647d1b2e5867de5437a3f793b54a384b962cf45e8bd2e2b93a92b0d14e48d723cd2a2358a2e5aa246b918685af485a54d52464a90b5cb14524f462dc57d3cc93c2c53c476227b23446f35518a26a889d57243c73c6c3aae479cdd4b25))))))
(br 54
(k 8 14 0x31ae461ab43ea84891aa70a545f853a057a21c89568c364841508c529d1f5c847db447b8440cc45e9f43d98ab9c3870a24c92841f576b9a899c3a92a29c75325022b475448813881d54e815c844a7aa71870147d4222501254ad18664a843dae4508bf3166e2261a6a8815c99f0e1d4952e45698a891c43a97a1cd92a1a89549a8c3739de226a7b0e0e4c49b102b95f8c31f461a22a76bc6c40536438813e8e1324c54684058681568d54a8e117ec94486bb0d4229c9ac7c4fa3f0b5ca2c4393b1556d4c4e11c51a1b701568e14a8438cac92b51230d42af)
(br 87
(k 6 12 0x14f24b3b1ab815b4e1202bd156c523ead0aa9d95aa10e224cbd5c9f44690e36d422355a20c7b62a24629da11b01389121f54295)
(br 69
(k 5 7 0x30c6b97ead11a53912c920e26d7e3854ebd08f61b145f98a8fa16b9)
(k 8 14 0xc53543e936a11aaad2245e95a950813ea4a0feb9328bd1727d6a846af43ea84538fab908f70972ad3a88328e8d2258a2f47d4a8715b4628c356b84509c27d12a56cc44995ab91862f4c5708e198972314d506e345092a5c8f432a4a1f5aa4a9472258b5dc384698e3152ae14c45e94e7d12629cfab91124ad16a26708d6497229d0b508a12e5aa2864a1d50b406aa628bd4a870a1676a34708f6c51c24181d4d8e14684dc3c3ab84713eaf431c715ea544d88f708bf38512ad1863547d91f358089ab0d4e30e3ea12821d542343350eae13e89336c3aa9c7cc7d02b9ba879cd487af41ed8a8917e5ea345c91a31d12ad0f31466aa08d54cc5ea9c5cc7d0b64a22a11865ea56a25526e8391f2fe8a9da6253d07708c53bce741e262b5ae23473af46ba846bab53642ca0a164ed4e8111f6a90753a167d2169aa85731b)))))))
(br 87
(br 72
(br 98
(k 8 16 0x5c46d30c73a6ea526e9d937a3a662fe2ec928e4d8c4d1d252675505152a4e9dcf451e9e4ce269dd362e5aca52a3a1186a3a76a2dc4a3933a7a76a2d365e1cec1abea6a2f4f2bf271171334f3b1073193328a2e9d9b45ce9e45987459ab549ba7a18c6a8a35d2a3459a9a11445769ea2a4f5f9793529487cf53149c9bc4e2e30d1302d4f8c3295ab4505a28b1c3da3e9a6e53705ba11866394f9b91f7124ec99dbb43b64e5562653412a34652574a1dc6f051619927b2a232d1e8da9477a26932a86304335186ed0f64f9446ab246a9065ca368d3688d93e5132437a4a8d42c444f62e4ed534986f3b53e45d4d267550a530e2e9dcf441cdb356a92f24cc73568a4bc53e5e53e8e1b66b5143c9ea6b3b9b8ed45c45aa33522f3d8d8a5186769ed1ee1)
(br 92
(k 5 8 0x1253ec6a93b4446ba77351aaf949ccc354fe29ef949c7c9e8c94990ea7)
(br 86
(k 7 12 0xdb35c9b8db45a66d511eb31da2394a21d014a90a0f67726a6b0f647cd70120e3b9079baec3b91e7f20e936a9354049ac7d1741e36c31da8f88fb54c629cde53476b6c8fa76d53d9350f622e559abb51a13444c046dc7d0ec711a52a224051f12652d746d5166abf)
(br 80
(k 7 11 0x1b6c914a9e92b113e4a8a7b35049e2ecb24e35b0daa0aad52946aa369a30c1ad86d511ea52366b011f29a8b9cd4d611acb25ec93f97622ea544c7c9e8c930d1a49cfa30c8d0bad5928ab19686b553d49431a774542863234a7b2cbb2cd4a30ccb24e774abb4378ed348636486315d0d23d4a31ca7c6d0d46869c6c88c3434a3d0ea7)
(br 82
(k 7 11 0xf351c135163ce4a61d44779f6618f392cf46aa6e4dcd749ccc97a4a2fd2f3f92630c18987351c32f45d131f25e44911186898681dd4424a249acf431a7a578d88947a9c938c322daa32a0da69791865511653987459ac046991a4f48d8f8a7978b9a7a6b224a79387721aa70fe955d88f11e4ad3d3d12a539dc778fe896188d29e9eb4d66ed)
(k 8 13 0x51c7ca764dd7653cccc6a5f1f1178fa6a4d0ba6a8831f753328c7354bb998d50d59a9fc7997e938f85546d4f512aa23e7d9295124b3328b1f3285d42a244d8b0cee1a49d43a68ca8efb8cc4635374d29b5192939384b4ac21f483a8ef4338fa1944a53d3b6a957a514f4dcca46c6546d741963647daa6d9a84d9048926e6d0a1cef0231f727d1ce9396b51d3e32c9f978e732ea6651361a52f4ecca3ec944199649c773eb568a4ed6d156b8aa3250873865e3cea65f6774542bb421cc226ac38089ab0e3e29e8727c97b0d0d10e61d3436869aecd5da95))))))
(br 66
(br 98
(k 8 14 0x26c73a4c5daac9b8c998972112edb6971406aa4c64a43d319ec5c24e9e938e1988c919244bb6da385b95c47d9db89a2863cde64b847dbe57140533aa8ed92cbc3e9273e5b529ed57088d5c876b2457df3b91ce5392f61dc49b94f89a28bd3546594e2572f619278bb86aa2f4ed9ed1c3e9f22f5b5355c2384c9988bd5c844dc4c9112e1b68bd3e461ee46ae2476dc68a30c31e8a5cbe4d59e8bd3264b3b292154af986e129eb9187472575baa8552e67a2e64b11)
(br 128
(k 6 9 0xb0db46ad545e92752cf4a78d5aa8ed5c68b2f0f96581a72b5d1db3d263555e93749d5514b4564d1c6a8bd5d95d6497f3b)
(br 83
(k 7 12 0x15528a51d0d308f94ed479e886a6dda69067a7a0e21e4e4f5258c91a790fe26cd221b55709273868a8917611b1b9e8e11cd1b434f22ec7cc64379fcef44a941bd862fcc38d8348f2c32ed1e1bc7963ab426d7a4cc5fa6d264ed3d4690eb911aa1)
(br 143
(k 7 10 0x5d8cb6dd146488f31d5aed24ea7a4af92ba9395fa2bcc3185d99345708934f5f215652aeca2a25e753093a28a2d044a912c3798d57c90d3542859677d15db4708d50eba2b4d74c67a1734392c5cc28356374f4c6ba869671b65c4e35150e8a30d5150e4b2f)
(k 8 16 0xc9342d513488de4a095f6a895b55c35108a52a2463a264be9e5ae635522298cf45e9c24a94b0d14a5ec9457e6e496a62954524a5cc44f329ef924e9bb8682294709f638587551f661d146dc965e2f4e122444c34b5d16764dc6bd046b91292ceeb62f4aa9e6b91b66497b451ce979bc88a765c8f3868e7a29f4839de49eaa49cefa2b0e8e4dce12f2506a2d528279a5f551c24454b0d19325998e714a6acec348ab5293b5cd046ba77119eaec34ada7096d2ad252d6898f345448434d289a6c7f35327272e127298c944ed0f4d89b9389ba189b70832b9c30b1cf32fd9223cf226d13455e84d9a4892bad54a8879779db526906147b845bc63ea4d24bdc3852766188fa3937a0d155a234ef1fc43576359e42897e4dd9689528c30ce65976a5192928cb869f45d95a26c77a4e7d64d1542ed)))))
(br 60
(br 162
(k 8 12 0x1923ed7b2f4ec9b943351b6385519dd6c39cfa355861c3791c24657b5153d1cbc8a39e7791f65c58641e9f519a8ad2f46a9c3511b68997c7c12797b0d2a27c3e90ed55086122cc95692f49c36ce630daa32cd54b011f23568e3e4e19dcf4ad84ab9e8e116a528e931aa70b0e6a51c2897a952e4890c6a4a965e24c892e2b925e73a9676c517e47ca7c9c93d4c3852e43cbc9e90f3b26e4f90f475286524c6597ea5126c54484f987474ecc4cbc4794a31cca44d1f6ad341a4aa27daa27ccb355684fb2c43b0d42ed)
(br 54
(k 6 11 0x2da4d66226dc2c50a61c2931bd8a892225e4c59a8657691b195121c48946af488a3e3254e26d8ab917a6aab44483576a846999641c6961849b558a568f327d4295)
(br 42
(k 7 12 0x8f28495192890f6276d55c8b920d7a4dd4a4a8f32563e93135bc8b926f35a88e14489ade42962270d4489999512f24c4e1a8cd63e26abd17aa59ea9c4d94e4492a60446cd55a1aa6919687508d532d374354b01136539125353d3526927631eda98cd55a23c7d5e9011cebd4a8f321a6aafc80b0c61af54aed05d418d33bc8b94e970d58b8e79da2d4a294934a8935c8a50e270a4d12c5)
(br 174
(k 8 13 0x932e443a843091a3b7025cab44f94347d26bd2035509f349425c8449f48a25c8d2f4509267d2e4e16a8892e476ab4cb350de9f5814c57a177355c9432526a99a3e354650fa390fe86c7c5995399a4c8da3e86a9ea215c7328e8fc6c88c35124cd1f26b1b177370e74dd77539e8932ec46d4ca3a762ee5f37186235971b1964457f0d76a942eced618c34986b0c6bb1ae61a4cfa708d35448913e61976ed5287689ba26ed404d298b0d5a0a6ed508c7236a8aec6ac7c5dbb57a950828b8fa46c8f7084126ca3b85aa324739f531b08499f57a2f4e11f51224d3118649b852a49c9ecec6192639d163127692e0497a77491ce61d4c70a724ece645ce7525aa22ccb3728e769c253d3b6a9134ef6a624cb1b5289ab9c49b8572c5)
(k 8 14 0x4cd1f2aa9a8f33e63f5114255576195258fa2464a56c51816a93b868a5aa86aa966b0126a1ccf329e70c6d4b3d1aa49d4a7096da89710e6a5989712866a9ebb43b53d349725e91a4ec50d34fa11a27eda98ab4a12e44791a5e843a84bd3e9c224d72d59a876a343191abd928c90b949af45dab4ca21c938ff0147c3ea4c65bb4499a63b4936ad4ca3a0e3863e808ef76c6c2bf114ec70d1e7a356aa1964a4f461c7c73a9c61c066b37528bb4d48f94f7926a53a3f5114a8914a53ca59ac045e861b543bb1e9a8686a9a46a9367d3866aed4a85dd3d430c69eb0c6a87d61d344d5ce4dcc961d4ca79261f5874711b648cb87832a2ca7c6d4a5e8c7449355852b1709330ca7ce4830e19baec61b266a21ed5a688d9e9b592ced8b75)))))
(br 54
(k 8 14 0x9da4d5513176cd4b6a7623dc260451e7ae138b141c2933890134af426cd36284153ae425e6aa2841a4c5d89b4197f351774538847c944db54d20e2bb315727d09b11a259289bcd48f9db453291b1940c4ab55202228cb45648384654f8e149cdc5b51a4ece149c6c2f5c34517649a3d8a89093309178089346c8f126d512623d76e10554791f8ddb447993311365dae66a08abb11253af480b2449a02d5a286951c6aaed33aaab40a27d3886112761c049308e11d86bb3484f926469c446a258a1a48956a54808c913e9dbb68a47cbb928458dec922e1ed1ec306a9f1da80a366a3cc8d27d2aa1)
(br 74
(k 7 14 0xc30a63b9274d4b331e02498470c67720d766926a49aba0ff5d389f4388c31c6023ce3f450c65555d1f4cccc51a106e11c2889c556c50fe20c63a4e665ae3e7690f18a9acc4809567d0ca550fb4538975575454484b1bca78a64dcd443a9c89136448839abb431aecd2bd039c7d8630cf31868d24cd20e6c344ab4768965d8ed39d0e30c95c051a30ced2ed56a1)
(k 8 13 0x26c4d9273504d955da2eea239d8b450bb20d264d9c44d9a42fd2b1de4ed4f9accd263cc31993355d8bf5398ab91aa4949d93735769138f90d4d54e0cb3526f558089b29cb6a9aaa88329eea20c8faeb8441a221652e3851e716293547c6ac04a39c24b936c51c286a9d7a8d0c746aaa2ac5da28691744984a7d5164a5548a24cab10f49d14ca4f4228d32513624ceda29957a20c2ea2c46a5c3d8de9b25e8f62a24116c31866591687808ab0aaa722408ac9a2bb4ba277013b4438ed6ad145590f252a20d545768aea8ad51865580cd4fa50441ac2691f4a79fc22eba36cfa23cb32ac0555186325da154b380cd444c951aa123e8094d4ecd2106694c66a156aa46c46926450ab551da24c8b454484b91e69554405aaba8edb6cd461d1542ad))))))
(br 105
(br 72
(k 8 15 0x87aec4dc80a3d2f47cef6187536c3aa7c935d91f5153b22e8fc4d562ad66a129223e86e147c9077989f6d8ef76d0cd520e935d8c289f8ba9c86a6e89112951da85a3e8f6191713b77bb487c2d6614c46d4f3d0ea8bc2c6da6b1f5fa9429d4a4a9aa2470123ea729ed711e539268fbbd861ac9da633551461a9c6a88f2066b010c39ac7d8e598c327b271176ad35111b65293d20f0147d87355fab40eaed47c9192742e6a88afd3e5c4752bb1712646ceca98c346d344f9b62058735187115389f599474ec4091f4d4d445dda9acdc9dc6c8b97e88d4c8ba0e1468a27d179389f8988b9db554ac521629e2242c53a348f8db2aee275177111e68590b55a066a24aa742df2b9)
(br 54
(k 6 11 0x9f22459a5425cdb1b640a354e20536b91173a8ed3c8754b88f3bd1f102d71af132769b5d88142cdb2357259a842e68a07334b0cb911742d86813866a3cce121681a082ab0e221a5355543fd15aaad)
(br 60
(k 8 16 0x812cc3b54e9514e25ea3bbdda4351ba89122051b3a8a73551b4de7a4bd3749c515db5b0bad25db5110d97a3665443c9e8b0b0d54de76988a742c7ccee8b3d1da449ae939534f6631f5f87f46c8fd4c27d4e8fcdc5faf244971a89234ee7b456188dc5c76a9aa712e4dafcef1f28b8eda68819de043549da2f37206ba43c7a0c7711453ba28c44093b6aa9b49628bb22c9ba9d66a502a94a4a8ed154eaa76187c986633cc6bcec46d86755d966a12e2408a729454d0b53cf5c21d50b4f6223bc3ad444bc8bd3d4f4714f3d14e8bc7c5fc2e6ab922e4bd7630e1613ec30bf61c7c61aec6d8db45d1961a9c235730b9a95336c3fb5436eda29083b0e0244aa35da689ba6b6d11e4f8a73a91f4a9a531127478ab4512e61976a50f64f83ab1d2f619769b13f137690b09f61a9622ad)
(k 7 13 0x112ab202898ef5987d2629b62a541cd8630d5624c479ae4d9d57659a84508a77093da0a9a1de6938463c4daa30c639ab4d4a88f9cd13176d726c61847b0d9d286ea26cbf35d13aedb453b846392b319a87529ca4c2eaaad07f3a88723e85aacfa23cd512342eeb35569410933ad54c53549eaba29cabbacd502b9))))
(br 99
(br 72
(br 168
(k 7 13 0x49acc9d95d70926a70ea136e15397e9f07d2fd3e55b544f9da3b4e1558bb12a9abb5660aa7513347caaaecd455a55255154ec914e154d59a93347d1a186a764a8473afa1d4c58882ab6ce7246c90ab119a89f29df2b92229a836e6aa7468eaabb35515da0fec349d3b515aaad)
(k 8 13 0x12519262cd462bb45552a3b58a3b64b8d0ed6aa4a3252a384ed62d743166a768f93b52e354ed87d1464a7a157358f8d510461a62ad7683e586ad8089b6295426aa726a53bb51f6494f508a73b55a4ec99a3e935c84da9d8a2e4495924d55aed4051f117539665cb16c6671924692523eb93a9c21d53d31456bb46197270ef47a1da62a9ca1186b91daad2a8c54f4eda2850cd5253b4768c924d4e5518a9e8d5808ad29ddb5d112628d576d16c63149e8ea809da254c51ee94648ed568f95095462a022b5db5dc39e455a8e5995b47d4e51cd54a8e129d8a29d724051f50876cd49db555b1b))
(br 66
(br 60
(k 6 14 0xe103ab857662ae44993629f5d4346dd54a3d14708cec322291b5d7a23497a1a30e8ae128f115ca9c51d4e385da8f9922ed2a9f12664acc0d385768f96167aaa831bb68aad176a1)
(k 8 15 0x136ab11ab32841a54576ab476955a0947888bd70a9c1a55a629853b49d9db3d538a18f8ed80d8c568b9498b928f5553a0226c45d36b96286914e7d246b90aba39dae11ae509868991f5ca627095429e76a08ed919cc5d8bd9d8c5a38eda0d16ea28aae8e153d1c5e8ef53cf45689b325861d5c2ed09f708a75ca26c547c89c06c6670c2254c95588d5985e89370ae54e29d0156942262ed35d130e250b0caa8bd24d4e30c3ea7d1247d92e11de24d766296636cbd5395a50ae4ce49cc94c4a0c4c9db5ca2992c30f649ae45d89b14e955599224d72e118d44314bb7098657cc52be9da54ab1767dae536325662f450d7ab9538b6dd4b6d5545568c329d431b))
(br 60
(br 80
(k 6 9 0x1255441c5873d1f230cd74ec739ab1349ccc6a93649c1d586ad9ac045e9ae1d437c9cef61a9c5e9aa30e2e30df31f)
(k 8 16 0xc31aa738d549a54618fa4d4e13a975575253b5510ce4db151a3148311275093234eac311249b5d7a47c76d2444cccc51aebd4aa9c469453849ab0c6a9458f9da7d23e8d5e8c318680aec5ea9d2a9f0a726d8a1a49993580b244e52b70936c54aacc2aa3266b3349861a3c54dc21d4839aa4ca398a51ea23867a8d53861cd5250c34bceabb28a4cc99b84eaa726ac54d87d1c2a71c28bc7c384c353cf53eb91013a92aaa89f2e26acf5552093b53426dda404aa750eda6a55551da3a91a2ed2a4f88d4394f03b9e94f0eb3d80c9c53ced365351f6b91f27e27a9349514ecc4cf4408d34d55454eeaae9751d69e9d88d21c80a6c7cd764e27e27350a7b0dda8fa56da2555508d6189f36d37359882ad546da3e5dcd572112db177230db525864ecd50f6554dbb68aad))
(k 8 14 0x26cb92b43e8eaa122276a5462ab63e6022eca7a39da284892e47a14e3518695ae8652568a9709b809da7314e768c53b6ae284ad13661a9cfe29d1f1ce9ac04ed12b628e74d60276f3c5395a629daa2d5d2e4049b0eaad192a70a72997256a5c14d4226d721ed4e2ad5a7fba95424d562e501509015693b36c5cb854e112a737a53a8470a547a554aa9734f28f1324b31c693d47c6ac04ed14ec5ae88d136c518a2354ebd2e435d7a951864d972ad27a80a3ea1b188d136c51361fc4da354ebd15662a54b90bd6b901899351f58624d72a111a4487b0d28d4d8db89972adba99c7695a2e54e17a9b2b49aa845ea55763145ea6c5da844a936ad13661a9cfe18653af476a5453a84ad2e52f1b13653d4e2ac2aa9d120fac52cc87992a746862aac55af52a2f4a70eb6d2466a9f453d154224ca15c8c92e55b51))))
(br 72
(br 141
(k 6 9 0x3e53528a386de3eebe3147dd465ee71424d4fe4952e4c54e3858aef1c248d3b26daa3849bb0d259ab5c558fa35535928c953afc5166b07)
(br 69
(k 8 14 0x4d4a53842b5ae83b5436e6a26edb30e22187277c90791d6c879de315ce35cbf93c2c659de5adceed1aa35cc552c04558c3798d785c7c9ba1a1d5aa4d4d51932514aed1e8e144ca4c44988d59a8f77a1db4d20f231aaaac2ca6a7b11c6879d348f94b352b66ac8c6b9276d98b0ba2e64868836b8c55f8d53b5ce42dde4f60e3e63e204d52e4649726a9b462a0276d7462a7a76d14f24ec8fcd44ae1688e349aa1627ca7ab935554d5939b6d3630e7648a727c659b89f47971868ef1d495558c95c89f06156b5c91c1c4fb9dab51)
(k 8 12 0x4fc7c64c1ce710247bbc4f8b9a78a12ad867d0815292a62a9c778d53e63eadc944b93777bb443bec6493e30d4a1db37328e12851e30c77a861a324a5559255c89f0ad8fb0c379874f3b436937256a8ed13b768c335dab7111e434ab528d76ac4461be4226579b8c36a88555b2453a1a479566ab84635111e9a9721d4ed6a8bccd45cc947d1ceed1ae70ef47a32b0126ac524b3d14e52bb68a555353b461902929da6d18a205863e9f6435db5d202928d52e5863e9f676d16c6324a52e461a76d50ea5289f295aba518a47972869aa6d1926ad142b5aa355920de76b550d52d76a279)))
(br 66
(br 141
(k 6 10 0xc30fe4aebe5453197b9c3fa8225d23123529be9e5063e10ead47b5ca089b225923858aef28a23e47070a75c9413254abf)
(br 60
(k 8 14 0x2f4a527239cbf3be8aed062a9dc27c9ab5517a618e73bdda88cf4a2aab0d0bd85a23251f2768a52e49e97230e8b5f28a2e67b53858a5354a2abae124e779ceeda39793153d136ed9d97d51439e8aed14a6197b3d436462e4a514b3d88dd4709ce4053d3b4d0a7a76dd6765146ba3f5317a3e4e1248a727e1f751ce35ede55525878a72964fab85955224ed17a5ccf62210e4fb9cbf17b0791a2c538fa508ca17ae1478ed44452a22bd868711f4e16a8d524ac90eee15c8e1294479ab892ab7d1da7093b6adc68b5108f888e1b59231df11a78e1538d51c30d3e94535477d54889ab3d619f6136e73bc4dafdda3b4f94464b63)
(br 69
(k 7 13 0xab1c24dbcc5c8bd35c8e384e73d8ab2fd924ad0473986354a7d15491ae5fd0c6bccebe3844cdc26ab5ea635cb917327a0c2c6189b738e16b93d27a30eb7454e477d764e22579435331135b0deed29e9893f3dba8d727c44afec617255db455a1ba11af5320ea33b137618d223cfa3bc9b5299114e52d3c77c35724ed3370c4426dce26ca78797e11ec32960f23)
(k 8 13 0x57c73b85134c47797f3b2faa09da2e67a4de4a3861a1927a23cd527ab9a09413b4509733d4364629d0da386f23c9f2fe772715f56e4630cefa395f3bd0b47c77bb6823bcbf9dd144f850a3dae2be9b27dce26d2f23c9f838d53863e2e4d7172c9216c5778ed5f93d2ac262a55fbb4296ba769f46d93e55a9ca788f56dae23d473160e5148f77b0c38646fb07f6b9de3b57e8fc94cf630fa4da6227644c3450aac6bb554a324c30fad527a53be572294ad14ab913ec970832956c914a3e8ad4784fb8556890fa21f0d0eed52ad4a710ed8691e55a8441d8625cfa3854e21df63264ab9218ef07d6a95639d7a4a98a710cac90ca47a24619aea1192888efa38aab26823254748ee63cc631868721a751d8a76b8c992ae4cf51))))
(br 60
(br 86
(k 6 10 0xa710b1be9e36ca5538bd48e66d703aa3c956b895539dec30a76b92e11d1e8708f6186f41daa9b1aa29431b6e6ab9)
(br 80
(k 6 10 0xbd3e4408fa204b91acd4779ae4d9723ec943b433b0cdb318813b51b5e9e635cef9da9465907205866ba542048f618b96d8bd535ae75)
(br 92
(k 7 11 0x5c55508b4f9514db5462897a9cd7aa8a3b1551a28d7186a79eb8430d4a137552a3253a8c31d473c967b1109a9e84f9d43ade473b14168eb511ce5cd873dba88b49497186a71869b368e118473b1452d44709873dae8c3216c55468b35)
(br 74
(k 6 10 0x40a36a724e77bb41fdce8b1cefb1028d99629d8a3b5aa9b1ce8d936899f44b9aa5153746c8ca3d4e1dd372048f4fb0c48ca72027d5291b29d7ad7)
(br 68
(k 5 8 0x8f0fa61a7c26ccac928a39c708d788924658d9514061aa50ca5f936c5)
(k 8 15 0x4f44da1a751ce2d136531aecb21e7b059458d7126c3168ed4d4fad52463b4a79e8d5aa93b9284929e6b371c29a93592aab1b09799986458e77689325c61b566e277351c29dcf5558da1a251079a861d467a35eaa49c2ccf555ba93535f4a35da50a64f4928793dd2a06a669470a773d495558d8a725e971029f0fa3ba1e6e3d0f6708d526c49cdc9dc6d8a044c543461c4464a2349a88a70b44da277f1ed317695130c73b8441cec6bac64edab5329e70c6c9dcde7b5d24eb591b619f648d0b4ed8a4047bbc94f43c93afca3bbdda54d4f51c7d94e61c8d3b9e93b1f30113b73a1e77bb476a7635dc33dc082ba37010fe25d7e77bb45f8e76acf4d246caf9e62fe469dbb497a469db56934512f73897082755388b3ec32cdc3a90e811071b14f0d5295118a83a9c328d543ea276a7cfabd))))))
(br 54
(k 8 12 0x813844daf45e91e89254648ea4aa846d88f61ab44089f5c8c3448d55693523d2511e75508d54a88113b3eae432a2461ab46b8eaa11aa9533d8c224fa708d55c8452f449d9289254ad28aa13389f0c547a245c91ea1112ad1929521d44438d74d89b3e87d23d7214ebd448d54a853b5c1d5ae83b0d5a29c83ae44094f4957ad750c6c1bca9c3d3626d4e26d0f3e87518a9f26c709f57239c9f29c47b14c94488f1c24da043dae489568c32f46197235cb91acd43e5ae9d9e725508693252a8b)
(k 7 12 0x22c2f90ea70e1459078da6c35d0f4d84126d4e7d0675588b5385d4d88124c8b10270a9cfab908a32832a6d7a385131029b62a246186b972359a86b9f64a0fb511264799c539af1b3aa846ba623e91b349aa1f58a236c350a545383a92aef12aa761853c6ad06ea75254709ab4510b3a94191d543a9c21a6ba98a8b356b88f46d362fc409aa0cee1aa88f9a9d572ad)))))))))
(br 156
(br 66
(br 81
(k 8 14 0x2f51b2469326e958bf4fe463be26384d78daec5c8912e4a191a9c6192731c7dc4c7dc6d7648d1b49dda44c8da4ee14c58a48cc553927071628d544d64ed15698cf63ef90eda291b50d4a48d722b30517b23a88ed2e4a5488a5324a9d645ec8d3b988ed32447ce2a52e68256461a9d1f50c946397e515924c4e125470ab4a8b241be36a55d8c94ed8a48e3e244bd3154f19093936ed1e57a23f415c9513b437a3e32dda911cf41528db50c3473927a98cb1dabda3870d564639cbf9d85298e7117e892868301)
(br 105
(k 7 12 0x40487aec63aac34acc6a95e3b51a4052716655987317cb148d8d52aea2a3a7a4351743cbf768510b33ccc4e10c37c87359a454e50491c949ec663ea511b48d4e4be1a92ae45f91b5d93d53891386324ed4180ab449e7a5d8c72ee024be1a2ec61c7e4aa1)
(br 99
(k 8 15 0x9ea6c61a8482bb492a244aa4a5ca4c5e972a74048ba4ac513653913629174a901568ed648e1509055cdd48ca7a4c525768e14954e4963e6291380d8c828c9618ed989c25c9554f45cc94509da53c1463511269192a4959262972384952628cb24c5558ed47d01568c9598bb41542136bd314b92854f1b1f2325452a3313857a4152a4ad255c8f94c448c95da49464942f98f917136611f6499c4894647cc958a126e115ac35386ab1470956a12b470947bf90db489b939279eaf602af27a7c9053e6a21f4e23143e5262bd37538a74faf482976c99888780862abc4991f4657a5ca9c9f708e129d4279)
(br 93
(k 8 14 0x2e5371ab2b147938bd739476b9435397f1b0db538e16b97f231de35caba8ab7131134d89148cb8a7b1f6a927256a1b9d072a262a9e360e270af4c5136ad2851e5451318629e7b1f55be44ec70c8d1347daa4bd239b8ed3e45ed06363cc9f4791f44d57010db514414fa892a2795e8a8c9c739c495a6d4a137415c8999370550c347ca7626e46a8855a36c9236a548852c145cc8c99cee621848915138a94b9a09235f45453d82d64a8d04f950c94b29c22bae121aa529ec9354b2bce8e17b3138452a460a414c32e30d49676595454964644d2754cc917a951c2ad2ba86a968319)
(k 8 12 0x4151717e82945355871925f0d26f250f38ca4a30df25050d495264bd253e5131f17a50ccb8d893b0df22461a244f92a2a52f64aed23621e79988c27093111a65a44e1528610738cb0cbf56846b0d4241572a723623c55b24791048d956619888dd75c230ca8df41de63651568d38849e8ee10c3a3a77452a73d8c8f917b174ee4ac507f6a9454354a49d0d26e86b5c8dbcc44936db5e9373cc55b2d8a24ea514b3b14a56d057f01)))))
(br 60
(br 81
(k 8 13 0xd55d8c52ee0f272667d88f2b54e31c48d15db2317e5390729d7629447a45db1b18a31d771314d489429893d6b8c389c7c76a76958c32a6bb8987daec639ceed142a78d93d43cafa1e4fb1c49b5c4994e1c3274c58aef91c1449d860af1c8ea951c236a358a2fc61c7c89a3f45227532473717f1b5294748c69d86871874d2373b568391234ab8423d867550c0426cc55c9375154a0fb4f35d13a887531448ea2c918aa2a952218b5318a4dc8d3b988bb47d43252621c436cc7421c4739358d9aaa5122adb88c331c932ec4d47d5ea9dc319076d45725e8ed52b72256ed0e2bd176a5176a1b884dbb4768e371585930d)
(br 105
(k 7 14 0x27c47d86af2cc122c310f80a355e3e4931228d53966c51f23b4bf2cef646531b48bf385aa1db711f2712cb3123ee1a28c54f491a4b4527a62c6cd5a98ed31479c648bc966e5c61aa514e989719e9714d64a86ae445e7a14ef918ed518f35808d5928f386a84ae8957691a1da9f23e8b872c39a8914c60a4f632ad)
(br 99
(k 8 14 0x12554432a0aed07a369d44fa1a2464a8924a8d1aa2bc7b348ea1368cb8446d1970acc4d8932460a5c64a1b632af46912c520a464ed578e15991724c24d5f0511a38527196295164a5428b197087122482a3449a555e47c713843292b314faf44d9490765ea4e6626d8a26a9b5d9174f51b538511dac91369a8a2bb4e2a8a6371929351d49d889dc66b5186ae447c654d522988a8a62bb24e48a9e0a123058c8c31da3b5ab2750c3f8873292a2469ec9d134c4ea9b13e438c321d2221d5d10e352ea75b6a8b3580ab459853a55c221c49b84619d66a21c3fb541a8c244cd46aa9a386aa2eca79a9d5f24f444d86bb27a5ea9e0a4ce1a5444d527334f46ac7e4aa1)
(br 93
(k 8 14 0x899358fa469114a489ab451c25b55d488eda2c6c449355685550a3c5ca6e32e5e27e5623d0f14ed79193d1f72f13d93a9c48ad2e7286d78d8d71dec325f3389c1430c8fb552a35d752465523e4d53b32d1489d4ca6cdc97c6d4a4dd4236c9ab0d5b0127691923a8876dc43db14a8b24546baa54897148d3b9891b23f3550c94618715e8e128e1c4cb371c298c6cd5528bd4a9311855b191da2946aee4a23b5812f361648a51d492bb4529da711125ed4465a86e30d)
(k 8 13 0x86b24829f270af4b922e929058ca1a26f054650da38a297b05465259ea9c3faa245d0f708e145ce24dd1b988cb2626188d65c5c1a5231b2e2a8c4e0a45cb2a448297b9ad4482cc64a5c4a511a4599625586e18cb1450891285aa3166e46d174d6322e462c5e4a4d52f86c7c82893b24cb868b992905a88c54145e94b25988c370bb44d5454354a28b1f45c9a87fa288d9ba94709179aa848b91a47d459aab5864d4a2a4e9aa1aa55f86ab0c46cd561a54385aa166d536a343fa662cd4da294d9ba958b01)))))
(br 81
(br 141
(k 6 10 0x384c72cab10b13b4a79a8ed4d6770d15db2883a3ec329e6b191da44e6a91a77251232edae4dcc5638ed2edce1af3f53d4e5fc14545625d84da3c4dabdda4fd4e4d63ef9)
(br 87
(k 6 10 0xc5196538cb415630d41c87cac738c3829f31329a1db0d9a9357cc7c314ed18a9329e0a7c8c53b45594b1f9a863bb677251123594e628c532d6319)
(br 69
(k 5 11 0x11ec511e6b85894a8f27e0e18b057789f48e3ec3131618d786ae459b2c808c5829f2bf)
(k 8 14 0x52c3448e6b25163051566abe4869134360a47df38d20a7c90d3254e9290d768f4929da5551314e291f5253b60a435051aaf911f58c966a6d1358f91392a32414e13e64e494f93b493c161f5d2ca2e56230e02629238fa7a254f97682c8eb053e71a20b274949ec66ba3250d2e45fb54da2c525464f914e76c142c4ed8291f7ce3489a0a8f9359294d8cd748291e5c8c3869aa6da899c828b16a8c35c8c386956495135848ca4a30cbf82cdc2fdf23160ad523eb91f2ab20a6a8e73b54a355730da8954829f223eb192925435da18b053b492be71a31482a1ac320afb4943a98aa724a86bb47a32462a7c8ca4a39cfa56ac486a32ab11f7ca96ba1bc64a7c629d461a1a35daab13685cac4c520e77bb46da9c61925629da53d74869aa5c9b4ce30cbf5849297991cdc8fa4682b5448e4ab91ceab1da73c34ab3f))))
(br 99
(k 8 14 0x46525414466a2b30ceab0fa418b4c15255992555bb4ad8368c6a21263aa6cb38daec1aa1a2364a0da672a31b3aa9c57a4a3e531495564d54f1f0fe44d561fc36bb51f578ab1670d465929513e6a8ea2cc469c2af0cea78289a96598a777126a73d664a14ee115e8d8cb14979aa2bc61b54759a87519df215ed586823ea2bb0a68da7aa782882aec82cf51f92a845d85d2ca9246d459a8e712346d51b8a6aed928ed11b0526a7586ae4938a253495768c32bc51186ed9a89abb461a9e0a236322a3271867f363051946a6ba36cd5f2ad)
(br 93
(br 140
(k 6 12 0x11f20b3728e9da6b1b20b0d0ae559ec79895919b68f32c32a4a15f354161a5951f8d93525556c928a23e0a9a93546dc2c529a224b19a8599b9054d63656d474ce1a55a94918c38293330e6aad)
(k 8 15 0x1571f12a0dae11688f46cd2c51ce768d59aab4a12ba9eaca4bd4da28db48d2a35d131b71f9aac4918558a70a516923152a47d232ae6aa5162b18d7458d744c99c8c6b93e57c7daa2c4d5478ed47ca2afc61a77071865fb9c9aa9e3641c83c7d56f91aa56e6e356564c65e49c9e94ed7918fb30c77cce263cc61a7b27087ad8c59bb9cbf26ed71929ba9e37051593b55b4ce0a39cdb9a94da38c930c5fb6ced286d59d8b1a0327979054be264d583277514055b0d79aa0a6aa8b478d8ed2955b4ce562fa6acd469ac72f8fc34b19ae899372ac50b9eb2546ca49cd7af893d64939275161e5661a49e375379873d4df21aae71aeafb0c8fa7c93a9ef3186ab9a8bf43c58b5e462f2ed21b5b4ce7725))
(br 87
(br 140
(k 6 11 0x4d4a747c82a4a2ae6a11e650fb3522ea8a55864d48f5f88f45d96b11629a8cb998c345c44cd63e1667aa5186ad29a9a8e79b836b9e36096b117e8ba951ec5)
(br 146
(k 7 11 0x49d87054d482a6f3d26e4353758ccc9b99643cb8e34868f5456497249d4aed26a18655196a57693b998cb30e7aa718632cc32ae6a1a6ab2e62f1f2caac8e7524f3a988f2636524eaccf46ac7e2e5967623e8bd748d9b66ac5)
(k 8 14 0x12728e7988f4ce6b1f11f4ddaa55c5cb2a768bc6c4f5aaa29179a9355083d524d8cd54acb076bcac65769a44cd5a28b11eca5479174ee3622ec39bb143b636b306f6a94d4ed622ccbed254a2952724f1f9aafc2fd4a5146597ea5162954788f86b3528a49ddaa514a958d8952955632c2553d3fc7c93bb461a4daaf918a9793d9589eb154726f338b899b0ca391e9bb1626254648c3a888b9eac49b9494d6a2b2a8e3867ac510e649279ba9e370520a46e8e162c3808c941c65cbc7797265c9dda325054bc76a0b275390536c76cbc82c4d2b998a8d3465a9aed1696d88f76cd457d8669cbe3f0d)))
(k 7 15 0x46c86c7d4e46d3f47dae4fd45838a8c353777ac480a8451c8bcf54e435da41d198fa948391782a32ad22e51d3e47d56cb11b82a4a416ba35535808c3495319ea3e4c42ccf51f529234d5054655abf0ee779174b839c9d3720a80a32bf4f8bf0d319529230e73723282c6c8c93e8f53b148b8ab53917404a2956a77c8a770855c5ddab30c52c67a2ce8e48cc51871f92a1ab9)))))))
(br 162
(br 66
(br 105
(k 8 14 0xbb264448bf206e27092723f71176f9526a247d2ba0a948f891c6870c7c6bc2eca47c85d867ab90692952230dc20f652a44e1a8969a0ab440b32a488fd953d5c8ed2ecb314e5fc2d5a29d230c39390b2ee1ea5246c57ccc46193222cb2cc485b327cd444090b618bf4ca454a3e47ca658a41453b854156c6431d2b5095a42e6249cad9ec045993b48c93a56ed24f5b5d8a9aeca8b0c48afe3e504e185845c7c5fc2d7217491a16a517657bb5430d122a49512654a5090b4c5f214a9123ea11424bd0b48d4b51ac96954485a3e5da8450ae68325)
(br 99
(k 8 14 0x1866344c8f1422aea2339510c3418d9512b4f2bb0bf8f90f47d2399a4c5e95e49d5aed09b9c37515b5191a361e63ea7091648790e3515e8ccaa2bd2a230b24ad5d8e13245ec8e3e3847ca8351102ad538a8d1d234ed8b1910f338ed578712648fb2476ab6a22f54148e32136bb0e191a9cc92468dae426e4648e8ec57ccc476a8e43e7a38470b2493a268fa84ada0c045a5c2389473b52324e99ceea215e8d984a35a68226693246a0a9d72174bb28253c15430d123b88a12f491cbea22a323988ed5468325)
(br 87
(k 8 15 0xc3a8951878ef26ca8cce26bb2367395d2f64eed07f4f49b8da9c4486d21f7148838d654229f492e295d65c24bcc33ec4cee28918693aec97a4c5ea9ea224e438e2bd5745ea56831f1da77a1e177535052f51e3e31497c6d0f7ccc46484db2cd72fe3632cbf93844b2c6d9e6bb132bf8f9712fd411934798876c6e7b011ae5057e39cef24592618e117b050bd99a62f323647be441d86356673b15a52d057614f5eaba4ac143e9874720a70d063e1e75324e8f931545cf4715161ced8a2f49da831b10ea08bd709cc529c24990e8f53c646d85d9c5863b5963b57e4ed2f28e979e4691125a5c3411c2b09374ae826123e18576715e89b11f6daec9394e49d7649cef44b0d4229d335cc34325223b4bda88ed989f247ced28447d4a76d447ccc65e5c6765442f6a2bb07179c7e8325)
(br 81
(k 8 18 0x30c8797e89c9c9ba764ecbb5fc6c5ea1e29dae30d717794924448dc4a4d857f231492edde584915fcac29491b8942324ad12b272f2a7b5c99c4c38a92a5a897546c8b546831f0f929c8fb242f499324f9289239514a30d7a35df36518a4492238d66a22ecbd315c217abb0c961c2c5ea9cc5b0881225b11848f97e53d46831911f29e7e594f22174906264af6a22fca74582fe3645d943cd3264d442657b3d31632176e7176a735df3311232930b3b476a1759a894247d0b1de739af232173bb8876d4c76c8e623bcbb1ceed1925ec7e83250ed03f3f22c3ec6d862ec81244b2d057e65838d44564e24cbb470a4e615e9651845db842967e29e3645d05721dac332d430d1926597e2fe1a49d2b9e8a52fe6301)
(br 146
(k 6 10 0x71b48c948dc45e87392389648f3246e21546b9c6b3511927c956a11da58d1f978f92f6a63b647311364489f648a89c4815295147d7218d4341)
(k 8 13 0xd7267691725392740d84569122acc3511da538c9a88b92a8d78da44a4a3635ec235c8f2aea2a125687a365264630ca78fb8429e362fe56898a52b4a18fd046b8e15c99219430a057a26d1b216a713e47c3c43d4ad77ccc452a365692f32435d0255a94ad989274ad1b2b4a19ec0452862d945ebe4b2986c917a64d66a22568b18a56b0c56ccc40833a055a4cd1f62a9dc2575051c282dac62aa3472caa898b531f25ec8e6212277b2429dc240af440ab6c23243ba24569845e8bd3899351a0c6436d121cf71389023b44320b1b4888932dc242e021127725769a092b14a29dc2792822ccc2812a6ac9c25fd69b8861a09c436eb24bc87d95597088f1c6e2b08ef41d53a0a257a384cb2da3be0a3863ec3508286a2a512b61b844082e9871a204e1b2871a8d05730d))))))
(br 99
(k 7 14 0xa4a27511c258d511868f1aabb8f855a84c55842ad4359546269ec0456864995f33115a508c3a88a1113a8ccd2658c6495a286662849f7dd45765450f2a31f26f1b5391f46cb1a36b92a258d1f9aab5db05176538f944905256a2568812658b1926629cc24bcb1c8d120fb1b25e8fda46055f597685d1869517705508c911fac8c3a8bb4995cc349791f17644b26464f5f215e0ab2440b1491ae5db25)
(br 87
(br 146
(k 6 9 0x1c4aea3e86b245391287236f91aa2accb8f844a961a53c6296465c35da7cd347399654533899598685dbcc5db563f2f23246c73c35db3b)
(br 140
(k 7 12 0x35cd34cc448ba0cae7414fa1bca3a3c8f9e65d4ab0c82afca3b2c26e9eb0d622ec9ab0e3e1c5372ce661867726f274f54ea50db9b84c4fab110d3eaee8e59436bccb294f7096298cd63e5953726a4ed5349994ab9988dbe6a2c90ca4a9339aab45996217f1b648c37087d22d371171b23dcec5)
(k 8 14 0xbba8c4c7695158c6c43a6e0ef2f49c58d85511861ab273490759898d725e79b0ccb2fc4bdc24cd4497d2462977af88b9b9f7598f8a3c6d0f9ec0444e6a23f35589131daa9c6df33125e5da5630d331519aaec619da99ac6264bcfb26eb151c9bbb458a933d8d83b94ec31b6bf14a3b543acd74649b45459230e6e43d24ae8c97688b5889bb0c55afea3350b15da563f0529e5991f29c690f38fd6499618ed6583bc7d7e4d52f44c83c6d274ac8f90e4ae0a878db23e6ebb0ca52a0abf0494de5e4dcdb9ab2d624bc529355d94f6514e99b024bd35b8a24c0a0a32d2732bb4ad92f49e8e49e676123e5892732ddb5923e99d2592112a8c14a89da80a9434a55420ba552b22ec15730d)))
(br 81
(br 141
(k 6 10 0x5db0c58a3c9ac7c8291e4169e415ae2c4ad8fa9c495767694e26ebe1f4b947b9c58a3e5c88f3e57662c1cef0b3648e7405aa5ad199a9017c89347e0abf)
(k 8 15 0xe118a5694480a045f8de405867da4a76a942fd4a990b142c4cc7d8629d92628c36587d2b57e42c61c7c73c4c589666598b191865f9ae73c97568b0998fa629e895a273514e89cc5f22550b171779925d8ad4cd7f2314a56844b0d9235d762957f1f1ae64c4e0a23e77b0ccb2fca10778ce652958665ac4b986862895ac9f2a514d3e477c358662996b12647cb26323bcd51aa64c2c648c3529aaf32e2ed92d4449c6bbbcbf91891b0e561da1b5de53b0c77aecbf8f8c38992744ca1cd5f247e024149aa171f44e623b4a71c2a1132b91923e8d732ac46599752586a5868778a73eb0ccb176a5083e6d865fab44a86529562c911ec58c8bb1f34d1de62a33234ee4b3f))
(br 105
(br 146
(k 6 10 0x14e87bb46b89ed65e65661656571769f2a51861f58a2a3595ca645f93e47f22a8b548fa9a29dda27daa35c6baa7712b2b5d250d8588fa9cb8cdc8fb5e464dc0d55385a7ad71ae98c9df2b1)
(k 8 14 0xe117e41c6a4ad06a9d44619ae29ea2a4a565ad1f44c58c1e4e49cd59ec040953d5f893afcd729eaec3d6220cd70bb5fcd4555c8a726453a6a87ac49aab603311ae2b54e2b5da7d81f4de23c935688952b5c2664e2b63ea712791a26ef618c30a6459b4858a67d10f47cd546d62990db6194e20532a524e47d1b6195114f494d69ead5f8fb3b4ad1328791619d4eb1599311ae7790b2931f51c9b6523e4c8ad53cf44594e13277328aa42d1f3eac5730514e769965457e599595c429ee249eb351618bf41c47efe4052bca8d43d8493291f4a9dc85a0214f4da8923386b2a4c9c49d863d99753588a532c93b0cb3508b15cc3435d861f47c9966a194619f60a1f4a72a9074a93d49c5f9bc659b68b1b683b0c3f9962057e59a654a29c8f8ef49b0c82a6abf2cd5a2fc9d931a68a79abcc5393561c8c588c35f88f87c2d8b19))
(br 141
(k 7 10 0xa735ca897e4bca798be40de8fb0dae5f88fb0c5fab48f53c1473a924d5055c93541562509232e369404a7d254b0d162314d7b585f9be9e2c4fa35d07618b2a9429a4ec953c643bc73bcea639e4642e7725)
(br 60
(k 6 10 0x13f1f44c47d4b3121f3d21e9a879a9662f90ca30eca24ec39e90f7688f44c1444aa236e02a4889295925c8cb50c34709125967a56861a041354ee162c64409aa205da649f325)
(k 8 16 0x48d1f3ecf926b010db3154e2c4a5276c561c64618a7649425c94b0d29a8fc949a8ed2c455a260a4c5f21f453102a711256b0e32324ed284b9869231db4d929548f9de7391f8088f41df2414a5868a53e6323e50d21ac31f69e414a553901435da415f62b2a521a2cac4d5928e112b9aa62f916232693252e2538cb7694f70c3442eb253cc37cc645388fb0d626a88f50c14ab510ef8c89f41e3e7690d2c5013b4fa4c51f539f64dcbf246d79290d0d786c8c3261a30e0b1f1ae838a5538813ec65131e642dde6bc94ab6323e89a7a988a8a5689cd44a94b317c96b26f0b18687cad230d761a667dc7c77c4e0a324b30a673a94ad0b19b95c6b8fa628bf18ae1298f636d5a65a0458a3c6495aab8c8e1136613b48920a49d2ab120aa109f3eae4539861dc7b6b996a5868ed14a73c2c73c8c7794ef33e64a8b))))))))
(br 99
(br 86
(k 6 11 0x31f4f31f3b286a7c9c534f643956bb087aea9b012764c91a4ed56a71da429aa30cbb26ea73b60a80cf453891bb5f253e0221c82a9d0136901236bb351567691a4153331061a9e0b19)
(br 92
(k 6 10 0x1553b41b451956465ccbb8da2657e3f351764f58a27cbb1263abb476b16aa2375db285529e6b1124617723618752edce50d3726f230db2f29f3576c942ee220eac339e6a24d352472506d9a9d5db0d)
(k 8 15 0x49cbb233310a79393598849c4676ed12f5395d9a8368ab119eb84232995993e53c9f2228ca355ee711193a76445255789b23eaf21aab4c84395d55c443686d88cd52ad529a27d335d86d41495538c32565dccc93a9c30d7649dda538368ab591772753d138fbe45d94e8da2629cbf53e3f059a9353b47694e27d7689a1e24cbf8fc166247cd71cf4f44c76a3e53cdeccc77a26bb20aa715691c7cab35111112a794f82c7e6b5d14e4bd275d8778fd264a5950512a92aec3692aa72464cca782c7e32c908d2149528f35538850932aabb355d9330eb555353d2462ee268f851176221b461954ea444ab6acd6021b4939375d8bb8fcd44bd27539234bd7630ca78fcf60a276c31573320b4920b4d1261bca7184619aa469f4aa2ec9327c8d36cd61a4cc4dcab39cea64aec828ab91c7e4aa1)))
(br 105
(br 66
(k 7 11 0x2e36d2268d8d593d746195a295327dd545dc1430d4a5c8a5a4c344b8a755e76316b230dae14ac382a033d11e769723b5421ae6317e47a7cb352c945c8a7c948d966f952cc442cbf21abb32cb35295b19)
(br 174
(k 7 14 0x1114948890d4dd624f5da21aa549462c154f272624465e42d3b4164e4666ebf1254d56253d374354ad7111799aa2c60a76bbc9aa33072b235e6a57c998593d4bd3582c7c97a8635656237059e94986a62596324bc89c44b594b0524e98c2e4b8d2224448ccdd7e4ddae4bd47415de83925465058fdec928c547897c95aa46525a9895cee1a355730f)
(br 54
(k 7 15 0x61d546ac1435e3642d5aaa861c458b3d1322bd8649d4e1af1b1328f8292748cacc7e022fc8592fbdaaeb97ccd42c5f223e0b311aa1c282937ce8cb26a22bd96babac447a843aae66a29eb1556930d17e62c64a9a164d6365ad1353c9bd661a1cc8f46d8a15979ac48fb0d7223c3bceac324c8d5086292f58c9c859865cd6485d3dab25)
(k 8 14 0x4d52343482cbd2b27a80c7d3112b1918a9b8ab50972525ab250b129f059a9554d52b889353e67a989718c888a846ba26b192ec459972435255f9014963e444f341462b55de47d19838b12e5af571aa65971628ed599555cc3c8297721a92cdd7e3b5254646ac15de2c48ca95ae3551926aa4c163e435198393749453e6ebf172d720ab8a1aef2ab0720a92c7ef630d2f20a86c7c52972d720a6abbc9ac1eae555254361e4d50130a9ebe49ea23050c347d630d4c5191432520a869254357e414e18f9234660e24aed24ad521af3778a52e5af5724a9eaa66a97286c3f4a3d29a4bd55414b27c8e1a49712a65c4ab2cc14f94067a2ad012a6f99893720b4f44ca99722c6e2592a66ad264a0c582964f925632247271da92a333724b4314f9bd261b8d))))
(br 87
(br 134
(k 7 13 0x1052c450962db0fa4ab54779112664e2560e36cf38f876a3e956a8a7c9d2524ebb176a740444c7d424cc44a9493a3f0524e36c943eab29558b0c4f9da798769b72747e6acb07747d4a22c771e75d20a9d9b562bf16276aaaa4a4a6947697b589b66ab9)
(br 140
(k 6 11 0x10514a4ab0cbf12abb17ec50c38290573994888bb47c62cdd3b2560a39e4a9ec6c44861a952541482a556230ca562a3c5fa662957630e3eab)
(br 146
(k 7 13 0x62adee727cac9a161cdc8f29e3692721d3e61b549baac479aa59636177371cf1b126acb56ba46c62b54da46e93051376b88793a262c693d74479aa6d5260a50d5958d3179d4c416ba2acb34d137a78b193873c9cd78d847b0c61c6c77aae0a30c8d972e735e2630c9f2ac47972f327aa7ae69bb563f3518654cbf478c52fd7230c61d3e6e18d572f)
(br 152
(k 5 7 0x14d1e6b914a8f17eab2aabda771b1569ac0461a3e2fd1e2fd5705)
(k 8 15 0xe726f3b12a254a1b56ba50c9582857a6847cecb9aac9c9d90e31495b28bb354b1ae8b8c6c619328f0ded52ac4a98a44ec4316278d43eaa3ec4dd8ac32fe0b2f0d55d8a5355623544edaa8d972c5aa8aba6cac49daaaf9f64ddda44c8f2ae9a49e0b3315a41daa294ab4494e53c43a3cb92ba7dc6c5a57b2a8d52e4daaecac61a4e2c6aedee9f2f588d50f3a7837b85862e5f6539b58a2e4ab998b1173272922fe771b23676a6649d77131371e8c332d332a85c954d5369593636351ebb1f7c83569f2f3624ee6e83c9c65c4cb9a669b8c3478a32fd571f8092f18a55c4c89889314d72fc5fdeca39ba931b1865fa9230cbf8d9372fd1e30d571f82cd4628d78d8cb2c45c5359b8c5beaaac3978fb2fd0f25e599635f9af1b0b11b54926f356189bb0d8a36d7f1f82897c446188f2e66b1f7c92f49d0f46e033d)))))
(br 93
(br 140
(k 6 9 0x15d4146b996b12bac920a6486d5895d4a95c6495d26ec382a7a44e4b1b13382857429654cc3dc15630d1278295a18705495628f0b1ac8bf9d8bf98a26ab)
(br 146
(k 7 12 0x414d509f6aa943566a4be92c931a9790d2fcda4152f3cebab114e5ccbf25d5d738afc44f3938bf0da53b9cfbacae4b89922948bac8b93264e3569e2e54f21a9b95d436b327539537393727cb1a6e8f29eacc35dec326a6254a46cab1575d648c92e6b26346d1e75d58cc477c4c5c93529f3746d4a216a56a89ba6ae7126a491f0b0ab2332291c6d62d7)
(br 134
(k 7 11 0xbf26ea1a8e284a59dc9c5c8c39d8d79fc8c938a56b97f2b29e8397f3314f47d33187bd5889f5088b32c49b0cd50c33aae41d586a12a81d586a10c33aae447d8648e9e99ac4db35142154a13b4589f74a3552b47d33aed34a7a6a26b4f918a7b549da9f35938d741c9ad3e3f49)
(k 8 16 0x355271569512a8507a42d948d883c9c73cbc21d5a35d632b6a95f21c97c6cab4a88b30d1b2ad4b5d1c25c8bf558d74ee36354c318ab91f6ab958c34ee464bc44cece129f5f93d544bcee5f8e78d8d76a8d7479570511e589574d186998b1d292f39c9594f69113553eca7a7641e27bd17258af24af2ba52a85946c43af699ae461a3c7da0ed536895ec473a5f7b4ceba3b473aac559abbd1aa48dce5f8c3355ae550aa3a91e41e3613f0735daa6d24e1af7f8fd75f214c8f9944dd4e6b97f1b18a29d4258a3c8faae0a3845faa7271864fc7c529ab3714e8f186ab80cd49d8c32fcaab5e461aac397861b5e3630c6b95630d5d5ccd5f235c939ae6511f61927508c358a3caeb54ab09bb0dae49d4f1b829271866ba96033d0bfaa97b9a8b14793b29cbf8d95626aa580927266650d761a3c5faae0b31))))
(br 95
(k 7 11 0x48d3520b272228cceca4cc49da6222cef99a4c24e6e4deb253d0d5c861d873739e764652524a55a4e62264cb1d48993c2c399725686d64a9c42d4f26533528f36292756c042a9163269e495721c5196b8c942e4e32480cd49bc16631f)
(br 101
(k 5 7 0x40491a4a4fac447861a3d4f272170f1623149ea9e6a51e471f)
(k 8 17 0x7d21a3589f3f26a92a3c4fd63331423ac04495624149e91e4dd1ba7a7ea113347ab64ea70570aa6b51d3326aed29c9ac051e4049b9636f13b86d3cde26ced9fb9c99a4e2c4a793f019a93527e7a46ca70dab1868938cc1c95a4e9288ca4b372ac478651b4ce45c356224ab120b334982dc354e26e8c93792d3c50d653185bbc3b8ad4351944a0229526224d54f892a2493c3456c65de4d5018394720a9aa8482ab54f1f2768d84fc45198387308f91c15310e7257793748e3e27a8cc1d0f13f1f6d88f59b14618f226b1f3146dac4b318a7326a24dae49566659b85363f3513f256a84d925a7a9d0726b1f8d8c355b246b8d79e8d74ad27aa93b163274cc4f94e738d78fbe66a35e621ab110db368ab358684f94e6a876a3d86e726a919115391f49b5e4ab9))))))))))))))⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem bundle1 :
    ClosedState 0 238 (0x104000000000000000000000000000, 0x412c9249041000000000000000000000000) :=
  (br 135
(br 90
(br 128
(br 107
(k 8 17 0x65adc65c449faca38423dc25b9624caa4b9a366591b4daf4b396949868a4a9e9fcb4a1a63510bda9a7f39486aa176bd1aab314aa99ec8c2dcf658891aedce6a89528450ce450cb48da469b252cb5e95339c5b916a5116d5176bd9088f2e28739ce15489d2f41dce2d559cec295524e470cb646153539d8bd8992da18bd998bd658e121b3b4cc90a2221d4570c6ca1b2d363549caf5672f2625545bca44d96f314f6ba5153d5488da5353598a112ab7123aa88f9eaf43567aa28d5aaa52a590c2c46e625c485af4b6d267a54c2c6164ce23490bd2a93748999accf44d9432ce2234c9b37ab22c56f31ae8d30a16a90b5ecf442d6f5d14a65a5355908b11435e9a69b1aa5e962cb2ce7317)
(br 101
(k 7 11 0xa8cec86cbcac929aea8a7d17a4c92f4a6262f4a2ac4a2a6676222c7514aeca6629b13b9c838ce521aa85ecee7a2733ba2a9449d4552945275624c5114b53291091226f94c96211eaf5bb4c5295e2bcf6498b78bbeca8a424867a0ef292a4b3a28f92a2aea2290d553d1f25f963454891b27e9e88faecc52713254d15370b)
(br 115
(k 7 9 0x49c9328c95931859464ce268b2624ed13a18a52768793acc949538591629c94c4d0b5189b1399dc349fa5b295d89b26426cea7159af4385361c66213243c9c95a6731598b7a52359292668e9b0d6949164bc4cca5369389b1c56d6e578994a439adc97abd2613ee14ed764a61621c3ca4c94a6566c5)
(br 99
(k 7 12 0x5096f8b9535168e445aa872524f4275c32d91929137318ba649c8a194a468b89ba38f95791798a4ca9a26444e14d8e124e569f113b5899abcf6458771ae56b72520ed5793729263115b9550a1ae9292f6932728b31a38b7137318bbec949392bd265d92349d362dc9f2a691a4e2707)
(br 105
(br 137
(k 5 7 0x4acef292be9f27f230f63e53e4856f3b276a293b13f459ca6227cb790a7f47)
(k 8 15 0x4e44790b29039a4e53455544e9332d0fa4a8995fcac24e6ea909dae8995f89d2554f170508f32909d95ce44292688cc6ba4deaa4ad312569cca68a4a47196a7c4ad1b9c8508794f8bf95d7449a564fd165253d45247559889922cadaa49f968993b47da563ec90c2d2ba48fb968d52c52b9d9dc22cb3aec443c9524ca14959522752a518fb22d4e598534ad3ea193a1c9da2e45d3e8889327e5a21d1728ab11f299242c4911148f942eba3ecb3a3a7e4e2ba9914e499174fb542553e53ac662910774ae528895f4453e28b1ba384ccdc9ba568724c951aa49c3430932b31aa7ca7e7628e4a6923e4b113ed52de622c49f9ed7476a6650e4e2766246e9e556773929f218babc4795e0b347be5324a48f12721252a295eed4f8f908f7ca1c4fc7194a7dc221c9f09f9cc5c94c45629b))
(k 5 8 0x47c934ac9fa7cb313f948874be5a899114be624a64ebd16ec5))))))
(br 131
(br 140
(k 7 11 0x13921b3b2534517abb18a4457ab71265b9455e839a733b46d7e24d76ef28aa68934456e44453e5293252b7a98af38513a38e197b4ca3893a6879cb64e2ecbd13e93899473e4a896329a286aa1c6aadc6aa8a9f1c2b189ba9926bf9db6c4f9324e526252936994d4895e4ecd30e149c6d362a32989b1ca9a224a5115b9532dc9b28c36d4abb9d89b25e5ed7)
(br 134
(k 7 11 0x3bc5bb4c94939a6a4697b6c99b2a4bf1248d2fb88799cea51dab92be9b4509cb6c0ee9394b4cc75c85eb6c7cb4e4e57d3c3cd7639ca15e8b12dc91bbd7e244bb0e21ab515ba949b6d891136db63cec29b454ce46292db9481c50699aec9b129a8962a39d8b734e5ed7)
(br 144
(k 8 17 0x3e52729f114bc49e221f345a6d4454e7254d4f55e6e49c6394ee11aea52f69231c9b29e9cb4c579a6b70d3348d339daa5254a9d126698b7509ce5eaec63a9c5e92689a29371a64dae4af2929fb5e5a22c932ec3868bb51ce38672a4d9c5d98e24d1297aa9111aa5fdbc95a935d25c5fce4515c2384d3a7a4ca7a4e36ce72f68abb29e17adb3ce8a8914f69a9e9b2929a24dc2888db2dd11ad873a4c73a7c89ade52c52523ccd509d6d9e753a2a5a34ca9a227cb6c9397af3a6c7c34ebaaa89b34c439c294ae4af129b58d3aea968a1b6bb1cec5898d32a227d7224d4a70b6e9f4712754cf339c34adc4da7e522fcd34454a24694d1469d3d276a8af222d749d7b3d)
(br 148
(br 162
(k 8 15 0x1173949b4c73adc3cafc8f98a34cbf49b6c4d8936d8d74592b2b13a2157e9f1b6bd13a36c854d85e50a9369b1c63dc46b8a5939323e5275c91213693b6c9524ec7308e231cb79f2791f263ae5c351024dc29cb4df22bad712689b4cbb6d8932ed2a544bb4f86ab6d7a27cb714f49b858ea11265391b578e76297e3144d94b6718a35f0a4ad4d711af496d8bb36e7e44c5797e9cb4ca492ad71b6e7958e749d7ab1)
(br 156
(k 7 14 0x1b65b4739f49d7c8abb4c69abd2a5ed349d97d5df4a24eca4ecbdbc8d3126b2b14a7c28c7294bdb6d7424db69597a24d8f55079708d70c2e12e4a56d93b9593e14d70a4cb727d8f510499735d18e69d55c236cc3610e26bdc49389336d2b6989d6b870a4d8e36d7aa125689a4e36e9e2f5ae35e5a35c6d9aee1aaa7a1654ab1)
(k 8 14 0xb94fc255b7611366b8db2a8db3e9495ca846b9f24fc6dd2702535493eac4af9a6a78db9d94931e4e17adb276c71aa63a74a70ee738695b90ec50db4293a4a8d31b6c7348851857231c698ff373ca4dc21f4b92945e85b9572a35d721b67952e846b89d248db49c853cb8435d135b8fb27713af8db938db29e9369e0542276b71639dc446ba845f98ae118a5f927308db50be4709424fcfc9d98a3153e38450c4d6ec71a6899ae626772bb0850a6c529734f1429db5ee35d1ce5f8aeb84a56993b24c2a8fa4ed495ccb4b693235c935c897b5dc22849347c7752d74b68d77093b5254b5517e93a266bd35b6604b1b5d130bf39ebb3b9585cb145c923938a189aec9dafd3e1b66a926551334989326cf236d42e11323e5263853eb90e1ae9f58f51)))
(k 8 13 0x13b2de4bd33a992f9b8e14bd8f4d25e8991b9da9f552665ea3e978bd54e4f5d1c23b6b63ccc7dc4c0d36662bd13a3d149b8e148d2b2769bc9e9a36cd79e94f0e16d8c793d546d971a78db6bcf49d98e35ee236ca9cedf226edb4ad36a24fd3b0e16d89b2ee772b1af2f1b6958b9a493b27e9b27aec445c91b4dd450124cae5b6515234ee563033b1774d638db091d69ad54cec9dcbc5c92b4db0863a44b99c945132b9a48b924f494e42e67657a4e5149da4a72910913564e2ed4718f3b1b67dd357234d5f511a657ac5f250d5b1b657d3c6d899b1d36578c5575733b17263b5e232d)))))
(br 125
(br 146
(k 7 13 0x17d3553727e95a722dea32923626d1e2f53e6d95e23d6f771b69496f632a2286526a97a2a2bd5d8db31d735922e5445ec5e9a2c5511ab59a38d52765f272a6a394754e524a65f1317a2f68e112bda68bd5245c57a2669b5114b598586ad446dd665e17aa11b61e4db5eb8653451aa4a5a66d98e2162f47c8f1b66390b47966652164a57645da66d98e77b98db28a94af53731)
(br 144
(k 8 17 0x13b4328aa9d3c24e76a9de49d95293d44276c28da6e4ed4fa993b54e8b5b16e479394f8add74a4c9caace53a11eb715ea5448a527d4e12a612b6a79cca2a9e9dce5272924e538a4a749d94b2954d3e24d1f0b07d5b88f42d4a152b73d8b7296a629ae11c32911ea54453f1f0db9d89f93a621e67329f3913f272a54b3d126295114c53e1f5132956ebb1b638451b6d2607170aec89b4cbba4e4b92f9bb6d3e1e53717688a756ec505344893bb44da24f629d113b53e276af15e96be47c8d320d5e54d3729107115bb1c948af5b83da1644c775bca494cf54acb089479664a49b1e71b12e9889b4f9944bd3e7325e3893789a6293a3d7615ca3136af0ca3a92644a5db64f59627653a6c4794eaf44d8ebd)
(br 148
(br 162
(k 7 13 0x1b64aa925e89f2947f112a4c9c4fa6ca98872bebaa4a56b71766dc2f0215e791365ce0452ce6e2a10854f89315edb24f4914f3f2cf2b69869aaaf913b491a72b2f56e314509479fa7d2b292aa8a1a7a56bd5db84a48f9898c7293274d8611f32757899355722de93b4c3caec5daddc35117a6593e24ccb97a8e2ecc75b8cb2f5b731)
(br 156
(k 7 12 0x44d2716e448b928d44458ce4b87ca4c8f29c3c9269f6984aa56d313ac55b89327e9f4ad76e113a5daa2b89c4659f22c3136aaca24ccb2ed4a36c898d32edc2f922695a68cb5746d1a69dbe4959688bc9e7aa11a6254bbac8d32e662996afa7857b6e265ecf91a717938db4ae76b1)
(br 150
(k 7 12 0x611c45b98ea122eb10a614256a7ca7699173544eb14bd5b8d32f45ea7e9f5db84a692e5e98e31ea71313b6994f3f89d7098a5747ce04cb2f4c21b6e142859d6ca716ecb314c72f64e4babc6988fa78bdaa853b4d5e54e2652469a845eac64e3e4c79da6c315b61c58e27d76b9)
(k 8 16 0x4c458af4338e25892ec51122264e438897c8873b92a24d4e2e51e1c43895e2c66289e6470869215422c4e381077709e53ed30db295a679acc4a94a4388f7c93149e2e15ca5958a128ef945d2b6a8895e94962adc4994258a621aa9f9f96610ee1958e16648b46ca7cfd7abb14e5b8db25e2612ab11f28badd5ecb15e314d5438a15e9114f927284b0c4c988b0cce9e9b5bb1c4c5657c8db2ecc5708936a8db2556226cb5d6456d76e1177315e8adb84c7ea549173612929dac36d76895b4c4daf499a8e63c4c606bb272568fae46397a24cbdae8bb95cc69a2276d137311766d962e11a663ae6ab51))))
(br 136
(k 7 10 0x2bb2b2e6586574d13f368dbae94d5557b2d29a1b55d9692b18f2d5cd646d9515d9373145bb1c9bb2d5e57463cb5734f0af45d2ba692b9e88fd352fa88b74cc4f98f2b09f69cbeba0e649873ae8bd42abcb78b72558e9b2e65b3b14a4dab65be8e32cb931e9a2bcc79e8c70d5858db99a7499d9457ac45d96e295625ecf6ba26cbb1773d1f25ed1e5b31)
(k 8 15 0x2bca3852d1d5f93947a7913386b2274c72ce775d1335ba5ea79492c551939539d895b4ca9b15c34d226a7a775515b2cac5708ed488a72ed43452a6685659d8e12e68e6147726c70cae9a24f37122d516ebd2e43857abb12a536a2c7ac847a8ae113a9b28aaf18ab9a48b5c9c5355f4f1c257973592a65ccee72524b90e179d4c44da72f08b4d2a2c28c7246ba355533bb095b13b4956457a761da44e05991765caa6b2a491f9ca84639454d95e355724ecc229c51d0ea692f4eaedc35111e999aa36c9927d8e3557665a442756e34d5e938d39dac5f32d22e2ec65cbea29c85da74c71a624d766598f392268f8d395d469a36c9d136a713627c87a3aec69ac65a42c85e345da175123e5dd9499a169d1765eac6ba51d2f1475dd445b92fa3a768b31)))))
(br 121
(br 137
(k 7 14 0x49d3727694acc939278f8b3a3abc49d194f87d254a15b86515b2d24d2e1b49f6aaec5b9472ce4212547d4d451374712da8a8f2706d47cdc32a5d765441d642a8dcc5bd3c9395e898f88f25c93abd62bd25a53e4a163538c89cadc6d9675112627db6b194b148fa521cc9d24c94a6d6e2324d9844c92d27478b747c30d1d5e224bb47d2ecb)
(br 92
(k 7 11 0x2948691ebb2bc90a4a4eccab0929a79274a5259eacc1debb4f95edb08510aa51de935388b24cef43894a4d5e3e449aa48b47b4c4fe4213f5d94a7229c49a7e4a4357514992d7486ce6b24f427dc251d0da8ca4499532528e24c9f94ce69e47c36c9faeca49ba1a47e9a27e7b21253399d87c91fa893a9ec8452c948fa9329a2afc48c8da3f5188859d45454e6522eb112664ac5)
(br 147
(k 8 13 0x60ca4c7c588b142ce74513627e3f2925aa788ba18a58fa749da173709f908f977a3cb38a57789f3be9247e420654fc7cb36daec57844aec6dabe3e13f1f47890a2c43cec48a42bb122af538a724285a1c9eabd66d50af58919445294f8db26ca1c5d6e2dc914cb145b96623daa1df192234f12d5d8b7579668f356a65e44dac492a935123e59c868a2eca59baf45e921a2895948a2adc90a9c549668f13a9752890a3c97489291327f2249d14794c5c3dc8453acd5ecb)
(br 157
(br 87
(k 7 13 0x47c86ca49091f8690d2ce524b48fc8486ca4949c3111aa5ecf6ba6114e738b739c3fcf93dc49114cd1f7795a2b6ef14e73dd48cd17264b5294848fd4ca317b111de5ecf6ba7328e51c874985eb548b232b3539211c51262a148d91950cc214aa74cea62f4c551ce4465de5fa9e29d974b)
(k 8 13 0x50d372428c895569845b9b622d3f96a537f2324a66e3bd2914f215bd4c4dd7ea330a275372428fa6aaaaec449c9110dbaea8b291db21a48b117a5492c76a52611dfab16f531cea3868bbb4c4357e47d1c9093f5712658a9ca2a1a90ade32233451daa9c349da185657b2d17aa3c646dca46d8735ec867a9b15d8f8aca445fa5eb1a28a39c8ef36c86a44a6ac46ddd499a6f454e6325356b1da5bdfc3d8d2686a23a865d0d1f4dd3b951da4ea3f531665fa8cb88d26ce9a5e8b729dda08ea5b5438af6bb3d908bf16e43b6c65a2c3894eb32929ba7a9f949214dc5f96654d7b3d13a8fa3694d7622a5))
(br 162
(k 8 13 0x2a6126bfa18c4cbe922f66f212864be9253d497c95b32b51276432d0ca52453af57e2f4c54d951a7c9477a664dd1f6d8bb5ec6453a4a17e85a489f8fca41c436e3e2ed7b514e45494f49929331c45f91f65ac45f94e918690d4dd4947c7690a53a3f511968fa745e91e8912642d536a844d4d475ecf6423e45ed1d252b258ccd392a73d8c92147cf9126a4a7cb394a944d89b398e14289b9c92136c53acdaa3b49c9b6b123f215e87321c49a734725c59a5e56e8f1b06358894d1d264a5329b14d6da42869f2599ec94a8f4b5f8a4be58a2424b2437f1195898458cf596af)
(br 167
(k 8 13 0x29b1114d9b9379294913ebf94d744de4a524db94d444d8bd604c23e44397b5310f492a73f5d8bf29c8d97a6113a4389f9baeeba13f291b737429494dd532d1de9488f46529a9ce48f911948c093f299e961292a8ca50d1265e9296d8bf2ccbd3d9291b6bf314bd8d9975d308710fca8a53893bcad1964d92d1cf334f6eb930dba49539fa8632ce7998a9c5e7b5d3991f4348dccc86c944b5c232c7da8ca50a2a3294ce9646d2914e1ee8e4966753159928b194cf672af)
(k 8 13 0x1471aabf22f5b11e4a57f1912da986194d2454e4a2a74996849b55292a353a6c7c5e89f6996e36c5d97c4f8936d97619cf67313e54861ad8bba9a1d7f37076d0d1f969252a32d465aa54c5faa7394fd1e17f4d4645f93f251a64b49f5fd26525452124288cb496ca4a8a9a2eca77328e24ebb1929296d842ee5aad9be04d59492a3379094923f21968bf17f1f0935fcde524a4a39b72d536336d1219b95d4de52486324652948454d295f9294dd464a136d31f2195b648cf61948f4d9298dafc46d7ebd116c596d8c8f9535842fc9976a23379695d26e5fa463228ca8a726ad4c36d7f379289b45caecfe5359)))))))
(br 133
(br 119
(k 8 12 0x2ee574d1ae296773d091b5d3b9e8a548c5ccaeaa1af2ba6d442f51f9d93b95d745e93ba8a9a2fd4917ebda28bf24c9bae85ed3c5e94b6b2de9bd34b8cf42cd7e295aa10ebf4e91f5d88cc42fe9a4c67a26cb2cc4b28d59e92ba6b5ea2266d717eb7a6f31ae858b5cbf2a258af68b1926eac8bb286bfa89592924f537acd74b1a7aa1a6f516b847aec49afc5f97aa52a2a6ab2d7a287335c9ba36a2d3c49a8a5254a48afc246bd8d91e4ea6e632513b27a93538755193b27a21e76a559845906d75b8e14c420d4ad75d8916291b1c3492873b5f85fcfd2b14a43a77452763a8d7a892b62d3428c936a8d552cf57321)
(br 118
(k 8 12 0xd74dc6b8e1aaacb4917236a773d25e939ce12f2b12b9ed4d496b89f69d444da7646ca56bd74a6a765c49ed749588f2c57b516bc64a984fc9c5e976a5a289f23c23e4e871c29127647d49a2a95a64ec22dab4352c5b6875113b490a54e8a16a91f4d0d22851636cbd276a58d91b45c45b56a62f51f3d13b438852854a22d6e2249727b1b1715092e7323d7b456b8529533d2a74349c3d90e2f4515295393d1422dae2f5362f46952cedcf21)
(k 8 12 0x4dc4a4bba488725d273126e274d598849afd734d15d44663551422ccbb16e2cd7e7725e1852e4fa4e6229531908938cd141c252ca66e49e9214e9349c23d2642a22a52224f8935391e9198848973a8cc4386a329486aa2533748488a63272423553798a449592ba8ae69a3845f885b289114e5b9dc4fa1493a4cc52114a98c668ad312e478991e6ba4c4a8d56761132128447ac68a20ca70734ca5c999328f117ae95123e7623e8aa5489210735384cade5224ca347cc48d91947ced36cb)))
(br 134
(br 119
(k 8 14 0x54c8dce53715d2de4224e8a2c527486f24dca5486df3b242584a1a2c8c46521126d344e761ab2127727a69495154391852a4239d7b3b1b67cd35763e49c8d393cec93a8b2358d4493a6e4644db4d139d8a8cee464ed3924e8dd45623e493ced775b1f222c9334c2c5b6bb9d89fa8e471f1a644c9396ef9a68bf1da931b6b79d8c7354a8d4ca6ac6462932709b58cee2f33093a8c91a66bf162a2af5b624cdb899374cca7598f913b528ed5cb6d7747)
(br 118
(br 105
(k 8 13 0x2948fac4589332535357d3ca8891589215445b92c49e545b94f5328d4a129ae9841e6421dd42732144892a58ce55e2b6a790a47a4cb9ac4a54dcec5289b5793b3b84ad242bcef39588412bea2276af26d4215e4fce48fd651915f511234fc8523272762b73b9089dd85212b29ddd44f95f51a6c4c95893a8549918a12be5e162246c39516e47d62a9dc4ada568fa5f599d9275cc3bcec5bd5c48c7c54a4c1ce7611327adabe9b45)
(k 8 14 0x12b2bc8727295a6c9113631cbf57d3ca397a25d771315b4d95e2949b5f8a9c8426ea7515bcec308af4887f24cafa8ae45f8fe31d3617f27a88832fca15456f452261c566294a892f8992191a369b13689acd7a2b649a369b136b36394526c95842a36bd4dcec4dc9d76e72322455e4cca9a74992556e267274b895162bd0e60e2955e848a9443aa431a56762c6aea49dc54a5e91a15764ec7b1fc48932a927648c65662bd4927289a6695d343893205144953211ce715b90e2ecf636d1b58cec5d8fe5264e5155323519294bccbab62c5773b0e6599535dcac97ccc5d9512a8d7231459dc6d36d7))
(k 7 11 0x9113e4ed4d58d4424d39508a158ca4578a1528a7abd6f3313626c7d126b951449893999776130869a249d16ebb09d5bccc9389d5bc7d424649724f1f1264bccd2234c65a267d26665a6c699769117ea558b6c438a14ee5231ccb8f92958465ac465a468e2f45da8a61196b118e65a46a2e7)))
(br 119
(br 146
(k 5 8 0xdb52c2c6a32b06db55cf471c234ca7275ae898db53cbf1ce9b98c8c599b717)
(br 140
(k 7 12 0xdb1b636e8b531b6176e125b13a98db54df34d25a9e9374993e36d6f111b62ee263b667470a9246a2aca720715288748d444ace6ca3544da4cb717a5956e4faec8da9c6396f3396849bb476962db44cb311e63a6ebba68bd1764cd62f92cae1a2858a4cba977110a56a8af8da8adb9ecec6a899dac67277576996717)
(br 144
(k 8 14 0x13b0cad3e76a5d7450e7745276b08a331e564b53ba7869b56874d24e2dca29aa939dde466e7653d4996913a294f50e9b6f2aa49c69e6c7693ebb1b64fb167631c73b164651491d0c89b149da62a1aee9b5109369888cdd455f913514a7a574d6a9174f8db2dc4b6229f62888a7c1a5265b9374fced775b06aa275d0936ad16764ecd313ea294b2d73b6ab6e9b1f0939d8af2e622246d71a7171b6499673b6a89394f1717e8888324ca76aced4a13edb1b636e76d5a6cf41ab3b6989dc8d6624cb718f435d88f99c5da8b6b55cb71db2318a5d91f6ad6c8fa6f4b6d86da9f4d17662a735d5562747)
(br 136
(k 8 12 0x13b51e93552a636e6247d539d9990628fae4c79586da7e6f4d1aa4f8b153c9de14da2e692294af5ecf49193b1c3232762758a58cac27e7727aa86dd8c49a463b6568fcec6565691d649dd3e7a4ece12c6ac9539dcac9b92a36d7b27a6d44a48a53567a35d491aeb1276a4ab6bb0876bcf65636c57cee3e36c589773b28747938e714634cb195c7c6d8d32cdaa34eca36d7b3d98d749da7e17edba79272ce6e4ee8634cb91673b09baea767a4f51b53836b6d8a3854d1366badc26e76bd13a5ca7d772d)
(k 8 12 0x277272264eeda44d277091347eb35d18e6d9134aea22ecc7508d358d344ce264ce775524649eb624d3b2de66a3d14998afccd47a89179c88f91347f2a315733b566ba39cb124f47a28a8cad472c28b937332564daec9da571fa6cc424ea6b293e64522265130a99da44a6a8e35676a1ac94d1764fa869228d1b4e5431ce606a6605aa54eb238559b2cecb3ab62af539589f9b985a1d3499a8747a891335c5fb84a7c5c509c2254b7c28a13855238449952b92a69ee86bb3b2924a9c34db08af2e4a4a846994363a445ca8ea71a6639314ec9d4c96e5eccc95c7ca78db5c93636e765e8a126d6e5353b4faedf32d)))))
(br 115
(k 8 13 0x93cac5cc7c4f92354d1b0e6516621cd6e0bd5f134d8a7b6c9c88f5b92157c4d261452e536930ea3c8692e50a875d92717321444a3a5247887a6899ae86913695a668b3159b14ada7218a5dd6e62478bb8f8874ed1f0935dc6e862249d13e48e6221c9d2428994a6c949b68b29a4e55151652516423151f28e46e529b98a4e2649d1324699262998c589a4d66c72524c52d0bba1c6d134d84ed769b5195150d66bd2523b894d74fa48d5b29b5130f4714baeca46298f94c4ca3a533b4d8a891f3144d224c54acb)
(br 101
(k 6 8 0x4c4992364a4b1cc5329b16f1326e9085bca6ba4a4a7a2a941cd6225c58abc5b9f62646522133312333312658d142de2651e7624e63294d850ca53347d4adb)
(br 109
(br 150
(k 6 10 0x1532572724f3b2e456e62a48bf598bf17e5cd4656bb0bf28692274e19bca44b8b74d9673328a9b9762644c6a29113aaf5fac40e7535f8c798870d4e4e24d5e1fcbf2a5731f)
(br 170
(k 6 11 0x9dac450d74b7d145889f2fd265784bcceea127572d7492be8a5255718b2f1633baecc43853152537bf92931c69cdcee385494dea651ce45cc4455e5255d8b21)
(br 166
(k 7 13 0x4dca4d8489b8449a3f5117258aa295d149595e31e768fc6454529aba7627cc525c94a66b2a76a4b1d2631cb92e7512265cd763e4a4d547cb157cc42447e18f13524a2cecee2fc97a6d2624cd52fc49b1d5e4dc8fb54499278fb1d43392764ad4f49844ca55e3b45dca494cad425cc5d98b132265f95e930eea354e3f212a649d8e4fd7249eba26f27a8a4311)
(k 8 15 0x1294ec89c85392769cd949da8e53e92604b923e51a893b0fb4917f3770857d1d3b18f4929e59cdca7c7d422bd1f58899d262224c57d449bd663247d2f2b6b0d1c56c9394a8e8f98b37909732cb574eca7c7c56e4e595c337526722e45f8fe58abc4da9e932bf492b689d5c8fc44a5aa224eb72f17e43aae2c66f3b2a2356675998d745098e6a4b1958bf26c62ac6924a55b2525b8935d98b131dab9aaf4f2773790852ca5472e22fd76167293bd245fa8e97a4c30a6658abe620bb13729b2a4c28d2658abc6297658cee322bcb712656e42b0963132db4f4c499cdcadd267345))))
(br 150
(k 7 10 0x5449128693a6c9dabc938931264fced1b53d1c8da8a4bc93cdccad4c4ef024c4af93d16a2514afa3ac447943a8a8e9d88713b5151e62256912a695a1c9b938d55caec2c53638458cee6e51470d4e932909b498d55391e1853b5789d2bd6f33)
(k 8 14 0x129545494e457a27651859d85fcee9225f598c9130ed9dd6c9bd449da269bd1e4253c28d57a394727e77132a69391651cb19dcdce29958d8b199d26522772f277512365396b4de772922e53cce6225ea3a7713276a9d0ca9ab2abcdc98a77499cd74a4ab257421e4697a8f519884ccc49b9e5990c25bdc258d46524ed4f2269b9dc8d9aa9bdfc98a8c70d4e7251d2990d54a993b51c9dcce6244499cc489a5ea9ca6ba14793c444995f312a729a8876cec3567747126a3d4450a5729908a7ca444d275bccc93a9f531aab7cee734d0c54ce9231549aba9a97a8e2bd79276afd6c5dd4489a6f479082c6a299cec49d4c99aae4de77478c8af24e4289927ca33112626d2b3c8a55cb844fc844f96e2cf81a489395a844d88957942b194965275291269dc844ce8f3113ea39da9126694a845b913524ee4a4735787350ac67345))))))))))))
(br 99
(br 84
(br 125
(k 8 13 0x4e54f44c49e5a4b663591329e8879c9655166247c1b64ccb52280939a8c9ddb4719e2dc9f1b65bd1476ac32d4081ed5e21d6196b3c57a5adb19696a7d2221c27c8742a4a6a92acf50a6215eed25a5f4b7a297daa92acf90c7427e4e98898b3c4d9021ed22246c2ed9685ad9f4508d578814dbb467af6425c5494c4a9a92526c3450cfa289f6292b211a698ce477a42a9cb63b3b27a9891d92901ae8c52f4959093b1431d234d59c92127acf24a892744863ac51224da9e5b17)
(br 131
(k 8 14 0x273052573d46428c939dc74a68919dcb497840b5c97a6ca8a7e919daec404f224ea22e49196c8c4991d518935d870a4d371b20a8e91d5191b4d8815d8cf273054bd3bae9f48ea4e476765348eced761368ea4e362772d9187318aa31b680a4cde2550123ec513ebb3ed3c41469d6469d359e4ad132ed6e24c9b126bb9783b5269b08f4d87b48893308fabb273139d870a8cbb1268da6e473325e1ad2614f9da8e4624c9b8d85ec8d76a723a3d92d6d8d744c8ecb5460f6d3122db23b134993b2371d237192930d1da62cb53699)
(br 128
(k 8 14 0x34c29e3e54c76d365697d14a394e1b747196ca4cc91a5e85aa95336c4bdb74da2cb473a9e4cc8bddd6d53d0a3288724d2a4ad2fa2ce45965a26ccb9c9435c4a6b8497be495c146da668a51c4ce8e8bb6ccba7abca29f24168e1f523a794736e662db4529b2d4cc4c998994d89948d4659882adc82a7ca2a65a644d2b25b2367c9c53e8a2dc8a266458291751473a54a293e2d12a5393645708aac5cb2a8b052baa2d350245d3322edb33d7a3854d246a6a5e4bd2b5128e3e65e39d2fa6d14a6cb533311322a72da6842aee156a755273651b6959189336d3329c24e5a99978bd26232d9449a562ed7)
(br 130
(br 168
(k 7 12 0x266678939ba5f2526697d149b9dea7ce46d8db1271fa2899b6e9eaf11f698e18da5f3b1c24ce469798756e4b311a66d93b438cf36d2236ccf4dc9c19f331b73f4be4a24c9118b2553c5d9f672267679884999f3353e8b13)
(k 8 13 0x14d49c8ec945ca4a89dc42670da692fa4b84628b9b89c449a4a276ed23b719ea449f893b28a5c946dd3cc6a658a4ce7a4ac99a4adb3bca494ecf4ecc46792ba688129f490724ed664a27691173712b2a19ed747091b4f44ca7a9129e86a56e1b49134f44cd1f4e9da3b67b69b89330afb8837cadc29d4f410b2b7091f48bb6b233c4cbb4cad948d93395a9e9d1729791f3b465a75c2810c29ea4467a86922d695965a6ccc99d3ca798d1426d9e2eca6a6f33499495389fa153b2bc9ba9e93768932762349399cac95a4749197371a74f4e94553ca7c4ce233d450cf9994f6508d24e665d84dccd9e9d266a7b14c3a2ea7cf66224c4d92653d944692657bb4c50d3498ed57cf5224949b266930c2b2aeca71334991a9d14567cf54339))
(br 119
(k 8 13 0x17644c754d0bb44e3aa6870cb499a72f9142699254f52d8da271da9a4c89839cce3ab71da474b79989b2ee274704b768912249d3d8a983dc855e1dca78ebb42bdda4cbe44766713498a2b848d896ae51d76a4d76126d5266438af27b3349bb499b9cb75989913246c48a1490a55da708aa954bd8ea4d373b13210e612248da9c7cb154621ca7598bd264a74d92514e3b61a98a4b452c228d4e58543525da3864b2d1da538e192ce426dda53c852723)
(br 134
(k 7 9 0x126d70cf35e369b1aa275261269b6784392a9b73aec48aa213721678bb73acca6949a2897d1461b093b29e959093b28a26d0a93488a2ceea2d31ae4891755424e67452a959514a2944711ae469329111aa14284cb54a8d9499d14caf9)
(br 162
(k 7 12 0x1aeed27667cdc4ccc59b8cf0cf9dbb54f1ce5bcce871d1224eca7b089dbb6433d189a893b4ce6e048bb6f3811db2119e4cce7488edaad46872d143b08fa49d3d1c33750e6646d3753913a7ce462a3646c8948a421aea74cd4fa889928f33b0c645e91314d4dabac52753248e9e5cd2d51c34d264ec8e6646c6bc8d4f31)
(k 8 14 0x5449391f44e724ce635d0ed909332ee624c6734d04c666936b90e2755e24c8948cb490881988db4392126731578552846bcb5233d25a4e857a766227696b3c26e66bb04dcc6ba1373345e5a931363ea74cb6511233e624c477464999b74f2265a15e43cc490a62919e8ed2428fd743b489a19698ccb49092d9994f3dc28a1cc56914f224a1e45224754247dc234cd798cb49884ca465b511da24d1d2f66634d4e2ce2f39b2a14a1a7a35d139ca425453d988cf27a546633313da8a3aed2a84e6665959e4d02599d449c976678a8a64cf53cf44de5a8942d5424f812e47d26f6d14ea7d3555909618e8dc97b215467a534979134be7659499e3571a6d744beab519896d10b1d13667cc44d9f672c5))))))))
(br 72
(br 144
(k 7 15 0xc936c4e9da446a25469a34e5a2ecd39e8cf1545db568aaa85fa7453ae4a117ed5173553a8ed2846dab50af90235a67b17662a4e7635513a38934f4c527a49a9e46ef19eae911a792f46c459772353c1c8b95a284ad7c8a6abddb0115e4e94545d1115a4697250c759e3e4ed4f881222b913aaf6d8853b49da3b4525592fb)
(br 162
(k 8 14 0xd29d2e4868b3918eda396139ce11764da26c91a6d58ebbc4c8932fc76acd9226d1d4c57233ced54467a8424cbab926276a74aa54457ae2a8a62c9176a1429274e433d3b316abe45d86f6794e39c699cf331a670b3c5664f1f4e927193392575925761768b0c9cef13ad39e8d31924ca5f3317667daced13a76d3ea3051b636d022e481384db3552624ca73153215e5cc152d0c54cc751967876aed134fc1c59873a74ad136a18292b47e9a31442a4ed333ce7a3933264a797c0496a762e5394c5f228f6727353524649b791196a4d846adc63afb)
(br 168
(k 8 14 0x7723e98d3493cf46785da74eb651321bc7d6495a85069cc46bcb53a2fd322ed5ad50a733d7256d54aa90a3566e5567a2eca6ae61aed1363b5553547c9ab534993b738c91a6a72b476992b3918ed2ecd344e8eef0ea1da56b6c1ee4e6baecaeb4e22354cf1aa5395eed9685cc8e1a3b495316330712d24f1162888a7ad513e754e8b3508d5568d54f4ad4cc04b889a889115c4622c8e7a492a5c469a64956a9393b44da2727246a71f2bf132b323e88aed3a41cbf1b689abc4da9c93acd9224ecf29cb35089d21c4ea648d56c1429b5b7c892ae5dafb)
(br 150
(k 8 16 0x9955433cb945a2e5393239ca1b28cfaa9d49ea8647d3d93b545089a33cea33e7a44a14aa8bb4ebb45c91b8e8b3738599ec87266899395989d5da4e7639c64accbf2b48da9e46126d3266b32ee8eef0a3648ed6d9323b47694f234bcdb498db29f2344d3e2ecb90a35da47274751367c1c2fcaf888814c69a554c52553a1d5422555b011763149d23b4313a9b6793b33d323b48b936b92bc4a936a74f92726db6fb)
(k 8 15 0x1c30525493d3457cd38292a45c95a4c345860a80cf4a6c64598db6a9f67786dc5e03311ce779f7250875788919e73a6cbf0ed4da267dabc414af76905679654152549acc919f6a76484f94ee10af2ce0a3ee3a8c9a457a0e2ccaf828bb8c91d4c64b71629050eaf909b82a327cb844a88dbe5aa34c70c6c3ec4e0a9289f44ccb36cfb93abc6d93ebf1056793ea720ab34e849917054948ea0a4153a8fa02af24634d9e498d34fa9c3ed9eb3509a511a59524468ba42859bb4eb0d1ce435db251da42a4a62c75724141759e3e5aa7b20a769de871f253a355b39)))))
(br 78
(br 156
(br 112
(k 7 15 0x113276ed2568b09b95cccaea9f010dba78d799be44a48d8f73b51d26ef0cb24ce7308e73c8cf38849ccd421151725473aa749809131cf337c93b4cc4996b99c4d23778933b489d3c9d9a691cce0eb71559493339c95cec7692b53e6749828c583ae420b1b76895c14699f219e934dc6c26e0adb32e6626ccb8babc9da866588d3be46a7)
(k 8 14 0x354b298af94347d15e8c93b8693b596536d276b28cf82d141159224cd3314d24ece755652b91da224fa5cd441db3b4d88bb9ced5c837c148bbe55e415ae1d46b95f591dab916e7da89c4a28fa1cf131ce69ced237789f2526dced177d94f839855b46a9f446d5e9d9cf457cc847393647d0e1f68726e4e5b434c4c2dcd3271052674d7c8db39cb794d147c9ab595784da4daf010b74392a5948992393c144dea4fa3e4af252fb08794c06da2dd254ec6a88d4d90f2735c4690e8ba4aafac880b54499335b90a21daaf912753d6f0524e779f6c9a292924a8ba4e4cdde5b8e249d1346c1572a11de18acf29b45061ba93b5358a26c9e986ca25eafa29a44d9c5f2136b70facf1262bdb64f89b679a42bd9e71276a4ae60a33cdb3ed9331))
(br 144
(k 8 15 0xbb1b648eea850afcaa5439e7649e5e1a4afa6d152522e35c8734a627086dd74fa14f5ddd4ea44cdb29f3d2766dcb50a574db11669d358a5749f2e673d3c93bb4a7a2be4958b31663b576939d92b08b94c4d6e2de8b3b446a9e46ef2524388bb4d5e3b5294d859c5c91a4daf011f2385134591f0b96d93f2925aa4c8d11a792353c1c5145b91b4b11a8509f7c94f8bc9d5e585910c55bd3c88a529f5c9272e451c7cbb27c1f64e894393b3b49d91cb7a774f13ba2a2536fb)
(br 150
(k 8 13 0x1114c4e11723be6270924809c298da44a9aa792765c9ae315c241e264f24a989013b5c23847dcc53636dae3ee2635ce11f636dc28993ebb6f262888f9708a7384ed1f26a9dbc924985202f9a89131c355494889c2444f922e54709de7dd94545f2d51c2edae8e12e4569727914e5cda45c9c351b7a1423e9e53dce7694f7c9330fa436673b779330e77794f3b19ea2cc5361cea2be473992ef41cfb5c8769ec7693b7c8f948dc29321dae2ba779f72989aec50995428cf36daa4c68a384c9779117689b0b74dc44a183911384539d469a56ed808db1f24dd1d3b45df7270fb19e6dcc53624b115c8e736dc23e5ae2027dca62697)
(br 162
(br 152
(k 6 9 0x5ad9912b99a5438667711c25bd244fa5f011c2ef13657bec6b89bb292f27c89d955e26d051b7234be92f9)
(br 140
(k 3 3 0x71267611f24eddee1)
(k 8 17 0x978aa96f332ee564ddf2206b248c9999c91a4d6f23e19e5697da469a4697e6692385271a64aca77092f7c9936912747ed3592bf49808d32924cd553cb844d94e6b8b789a0470913b48b93c9c6e21c32b4bc76c8caea9f27b085ca2cac9f2a4ccc9ed3c40a9d42284992269711f70a26bb25f6f2cec7c9ea30524e65853d6e6152c6498a851f727578db6b8875246be647907d24eaf5bc05423bcfb2050116e26ce2408b7509e43896d4be266be66e241c83a028b1a67c94977849abe0f33292cc8ef2290aed20ea770905126ef1f677c9c93adc6a9327116ea112e779077cb86a3291dea1a4e3b499a568552d271265191b4d9a6b924e8fadc24c76d24c23bcf244aec4fa9dc233ced2648fa565364ee1a89331c24cdc5513884cd643b6574d51d2f8086f16e70c142e2a4ccd6e1f52643be47794ec950c344a5de285f725)))
(br 168
(k 8 15 0x129444929ae2348735e52a11aa3a9c46292a4a50d428f9435019387dca51919273d3d1311a64c9d3644c991f680c9d0e1076aca5af6d057b248916e658f9579c45ba86521331349e4a3b6327d2225092b4ed5e4eccb36c88a1c678ef50a6e4e4a525285016b94d46482c9627591713aaaa21499d5652534ed31355868713ee4ab92769392791893ccc82d949394e95a695d5549ba3f0517269c1c8dbbe2244cb91268dabca7276ed2369d95389bbc6a8eaf994b849d8213893b44e9a3567a2f6db59d3f27e951b664d260a2bb3b176b7778a7b6c6db5e0236d4d4edf731)
(br 152
(k 6 9 0x1245fa9e610c26aa146991f6db144288536c9236c4db1489a146530d947c8e144676ef15e12b654d84dd95f219e951a64dd96525ce4afb2221aaaf8b89532cc55556e44d3f01)
(br 146
(k 4 6 0x1335cc44aca8493bbcfb)
(br 140
(k 3 4 0x14ee120e9520ec5)
(br 158
(k 4 6 0x1615c45eec226d4305097ced5e3bd731124f01)
(k 8 18 0x2365c8fb3b26eb98d529f952e46adb47d9dabc86972e732c41f2a21d7221c9511705b0a849394fca94fb6c0453d5e556db1119653907b28bb6a9013beaa196b729d2ae115e738d550830e54939f446db6c22ecd55545db15c22da61889246a9113ee4e6b8b6a8571898cb44cb9d5430a54c570e6450927809112848710a9b35f2a3ec50a02af12a62a6c4055f1335eda36c83ccced16532d2a62adcbb29dc21767116d30d8457c048394ee13e888c14c55c9e432ec21a602ac8932edc23ecb9d8457c042be0e53b852a176e16282ed3370969389615654280c146486dabca770a561a2669dc1493a56234d12a35d278097d14f69c14c520e95b0877a0e611df997099520aac8ef5669eaf12b2729e42ae42ee5642aaa1b6614ab86224cd2f342c6892b4a1483d5430a55611338292aa12668dc061b49))))))))))
(br 144
(br 66
(k 7 12 0x9b1262ed7a5c9422629b166bb44d9e2b4c51f5b6142bb29d1f6bbe49591312653ace7626e8e26cc524c70a9e46ef1ae899291163eb9c50b6c6db5d37010dba9849c4ed627c5dd74fa2b4bb2466f15e7da789b53c1c89a621929b2363a54d1118b1d6d867a27294443e9371d4f8ad36c4fb1451a24a711a5cad626d13a1b3e7623493a1cb90ae3593b6793153a6e2efb)
(br 60
(k 8 13 0x13657b145b95e64a346baf46dab42a8eaa111a36d5a5148d9769586bb462913146c5468bb29d720fad5136c94a8d5568b750bbc56a263e4db446ba254bb0d594d74fa314bb0a3629bc5c8a3629767da78e11372353c1c166d5226c94a91710ed525475508951daaf56c04254a714e732769888d39d746291a314e74b18a50ce476a3a6d8958bc9d5e27c8d11232931554eaad16e3aa4aa1438db3245191ac52a72523a953e834a54c50ed9d93b4aab467a85364ec4dd14c513ea72ed72fb)
(k 8 14 0x7d0ed57995250fb4d8ed5188757b145b89b5794e3552564a344d9da5194e4044056e9b202a329d021945bb152524c1f5255ba5c7da9d1215f07136fb46af449a0e45df62bca73eae48b913ca947c090786913a68d79ea3a16efb1017c9f47caf45b94e26d7a4520ed5a28552dc8d202d5aa87da2f75554ea92a84069768cf8edd4ea3ecef08aa1a28b7aaab4578b7314a12b5de3b4e724f298095d17b4f29e0e276ed2522b63acf1424dc5df695)))
(br 150
(br 66
(k 8 15 0x1c2102e1b28ea33c7395e7122467a057a0655124ec54c9271365fa8c91a269f2cc6dabd9222d5a222cf1769f4bd43011369199633c89648d715e93b553221c67a6d5a34cb31114da9ca78e254536930de53aed7213226c9f188cf264338110659a02539776909b679e469ce542f910e26dce4ce8e28c890f6a791851c6d130a78e95ec517a9917a9508daed3657b2448dc2648997c95d73ae526ef13644e021929b1b6b9888a327ce21929b1923cae502132cf27d430723a474c54391d45cdb579110f6811c48911240b1433cd233d02ad23a6da85362528ea6c67af4db2a253a6572fb)
(k 8 14 0xc529e4625293899a624ca7598ed29d363844ed7a931c24dadd76ef139508d76a98110226d4275356aa08950e05514c68af90e2628bb8885398ab9253130e262a6d022f43e48b451d49550c1c56942111b6a86aa264c9a287d628c94ac04262bd4391d89867d1488c9440b157249cc54e55e204bb28a8911d4cab433d2540932b908a92a845ca22c54dbec0ab51137312055a3553213675509da22459a549391349d32c516e15edba28db3a92aa107522d36ad8089c8e72326c5b8f6738c98d911958a129e76bb0992bc974993647577131264cacdde36c51572a314628e468d8996da6c378a13e8814589b4cc4e0e0b78e9f45d929898a18ea1c9398aaf19e1f28eb3cbb29d5a62a6ca28ea25d8a92ae5f679))
(br 156
(br 66
(k 8 14 0x49bbc76c1c898a35784da4dc2711121f2713e8f970d4451893a6cd244d1227ca338c0451a0a33e0277cc4a28cf8ea32a8824d46ef24707708af1f470c94e233d1317aef98893e848ba636517a574bd57ca602c510e10e691e55e41ced4c46bc057a3b4708e3073ec76981516530162a54988db44d5e4f907518599266126271468fb23ab34a89328c4dabc7124b5144b2467aa25152744e022f4699f66932662ad16634c9b499761854e23a7397a9329dde14f292c2539844d9c60e33df6b91365688b7ca0e1371d7d8b38090520a751c29f5d89b448e127d4ea1)
(k 8 13 0x49d1d54483b84579c27116e538b7829df312c28913146b243e883a8c83a35c238513a88519f662bd11a1a6528e89b708b70b727e02af6a848dc30741489976ef5e8e14c59295075a89374ece71364f9c4aed84b897b31828e15547694f4512646b14709d5de1c27509b70b1428dc2b0d160e7dae4a889512b2711713808d894f053ec82c0662ad16e438f9948e78e9c23bd7a0fabb09b999168bb3c708baadcfa384da3bd7a9329e0a33c870fa891c277a4daa1a50116e6f20a778d38ea4c57a7d2a24c8723a9b22e34d4ee12e4ea36c5e94eef3ee4aa1))
(br 168
(k 7 11 0x15e648cf5095a1c5275ec14414ef176769c57a265730d113828a4c8d2f7ccc47dc94325f3191363249dbb4d529ee7778678e2bd2feb5a5467d25f6264d583871264779f670af45c536838e7a7ae5f329)
(br 48
(k 6 12 0x11d2f519173290ed5186daf55e47449976f919f4920f295c93f53b84b3a8624dde3169282a1a8cd8494a8e33d5b0119e4050ea10fb678fba3a5e2f64731)
(k 8 16 0x34d054352520e8158492912a104d4998a7690756652e118a7095b0119e91a5f310ed8e8c529cad1de69ae652928c50f994a066241457af4599f6c93b4e22049494e69264897092909f57a62c5324ad808c940440932cf13ea72254231467a4ab935c6286297329b89c46349a41e52629dae115e5995a3bd4e1bd12a113e6799256c041f6cf948e7a38ef91cc4621a49924e56c04949c44f992a1049a6e5291a8f310ce04b29da26cd38ea32928ef496e2314b9b08992ec698932698ab9225c2414e233c89435255094798856c16036923a628a78ca4a41c672fe52414efb88f9466c22bc839f2bd324778a394ae5c225457b1494b2476ab6022f4b917a92b850138882b3cef19eb297a64be4fb9883793256b3c7099ebb29c6aa254279)))))))))
(br 87
(br 144
(br 128
(k 8 16 0x1ab4529e4db6c898d3af9b69f1b636cfb4acf228adb4ad3ab7256e71ae33e8a2ec89a6ecf3ec5752a2ce8a62b4dda0876a96ed30ee5ddf64594ecf12ad7948f9043adc2856e7d22eba1c67ad51da458ad6ad14468b7a2a95b62ec4d9f45d9668b1b74f286a773ceca792b2567dd3e8a354d71b6968d39cd15da5850d176458aeb4dda36e9e53b54699b622ed6326ba7d94f459d94536c899b626c6dadcc51aad3a29e4515b673a76534d28a599362f5ce515b617b6aa733b13f4549da634cfa17adb2b66297ed332e9e19ed353d1c73a864de3635db62f48328a930cba2acd437d8cf19efb53cbc9498a1b651d4369b54355a6c50b769a56ba1b669b5450d96a59e8a1b54659aea7d869a34d27296d71f669d3eab17)
(br 131
(k 7 13 0x51c799478dca47999e1e729446ba8b12f554aa93718aaad4eb646e7b1d2864a52fa9953be981b591f52d159e19ee125297d156e2524fc749497b455dbec699ce34ea62ecd3a3d3c52e3a4bd3d9395b52cbba28a3a5f5316ba99acbb1269b6989354c73ca63611b2e63a4be8acf2edf6a7)
(br 125
(br 158
(k 7 14 0x14d10a62aab2915233eea54d855d479244a9528bbc6cab96f5362856b3c8da52bd252c5aac74af9e62eecf36c6dade3a26cabbe49fca51da9d14949a634db619729af869ca56e34ca19432956ebba9d3c46e3a2769b3119ec28b0ca442cdc65a74a952854b3cc296ec92f453b2e8a1da790e6a54a58b3b)
(br 148
(k 8 14 0x276cf13bae94b8eb24cb1123e94d12667d7476cb4f21dae12f4236bb6d0cfa48bbb0c752d428cf3845da274d4b53ac5055a68558e93b524679779516ea9a5ec5ae8658cf398932b8cb47d7446c750a29e9d9494ef0a27cb362d749c97636d2f4d4ea94a49391a7770d39dcbc62d4eba285498e8ae942ca98a7929265b2a62a769a32cc596a54a9ada57ece36cafddca5ac69f0dbb9d4e3e32c6d9a7530935d89534eee324d3a9ade9e384c90bab91a65ba4e36c4fb144fb270a44cd3cba245ba4e4b8bb25d27328c532c4faf513731926788b54d6ead0cb6d8ef36d535bd3eb634d6319224ca9aecca5dcef732fea9d3c5d8d393a6e920c543ddc97d9c972a669ade57451b610ae133c44add8a33c4f92ae119e8d4e8b726ecf2ed5a33cb9a935d176a4d1467a1497aa69d5294b36c4b88596aed7b55)
(k 8 14 0x12d29a4bd3bc2937b0d149ba4b1b15250d9e6494d53d769d26ea7a3c5b6a6585498ea269393754e9e524626932f28692a5b4d2e6a7a9353a2e34938954944eaa745678a12b5764dd2d122a9d158a293455ede493a8a21d663bcaf9e7454959228adb5e9452364a93b2f3559b953a29554ed3aad1434ee6e4eea64eda90e74da2a249d91d4291d5368b616791b313452777323a4ee8a516a68926e4491716f379da4e3b4b7a2d849d96f4f628b0cdcb726f112ce93cbc50d4fa2ac34d16e9bac251537a7d4d775b2eea7892cc4b58ed2f6fab8d165e4dd614b45497b459d96117697d169a315771e67cc4cba8d362cec678cfd292f534f92eec91e697add7745a9d444fcb91925e89f2f5db45a694d4dc384bdc48b9bceee33cc92f53f459d9454945b9777325a54ab52b53ea71f)))
(br 121
(br 83
(k 8 13 0x4952912b6d25e8fd8c7697652e5222ea59ec745c8d5a394d8f8bb536a214abb15292d1c3be9b1f4e89d5767b3131a8f9da51ea22467a47c92a3ed5a989eb551e0ee5da963db546aa7b6119f534e8694bd725246aaab3d94c9c11abdba91928f311665c6a34315aa6c7c4893b3d6a8adb3c8faf52a1de691da94a1a792a2911f29d52cec9292f54e862f6924ed53a89674eeb63bcbd17eb392dadc6464aa3312cf0da3967534bcceca3d4e3e3b450e73532f33b4767a1674913669cf65345)
(br 146
(k 7 11 0x15317e6a95ba6947a9a5f451313ba32515534494d2b6c93b5114db3ca994da2889d4c39e8b4d446a22e5272e66598977d14226a7131aa4ecc68e54d3144c76947a6d16b6bb0bb3b8bd2eee6515123857e888b59dc27d7773173a2a246dafe9a1a525d5da28a950e4f7317bbbafea71f13a5c8c9354a1d4e8b3d)
(k 8 15 0x13f4742a50e234a92468eabcec5dc9c94976648695f89dc6d0d17a8f0d29dba8a16aa14978bf55c4ed1c5fa1cb79d8bb898bd938912a63aa50779d89b5b96613e1a5ab135d90d5ea544d86d4485fc351f177434e8d517e8fb6c7710eb313a9f568b317e790ee892454a0eecf21abf54943286a3a5e852945697ea916e8f97e895ed143bdb62a56e5150d6488509b89d157a4ed434757e324989fc9da4cafaa688ab649e8e324d5a8aec6593b44d763252729ae9f4a291f9497147ca2cf4a28b75292b2927a4f686cf095949fc94a7693ae91928ac908f5e94564c7c6a9924fd7b131455e9ab4328a4bacdda8b09caba52d4393a767a15765c9c42d265317)))
(br 119
(k 8 15 0x55d1111729126e71da6282cee22ceef4f167579ec5c35d6e24d764a57e4a4aba6e8fa4ca345826eb949947293e894a4e2e14a24e7ab38dd6c598a7ca5632cc4ea8db74b15b8b9171db4769d0c76ac62527d2fd264d8db27c5298ab71ce830ed2990660c769af372dee6931da6ba9e53d0d7624c8712249b14315da7d1da51d8b171724994aa7698db1ec69a1c76c5c62a2c649a65da9d673b15f52e522dd2d50d3fa68c52ed3fa3849b24255264dadc49aec94b16762dc9db148eaec356535d06ad1652628a396f295dd3cfa2ecc51265dcec2edb62e56e356721cf4f9686ba4cbb3167729458bb2745d9b74792c4c9d9134ee524451f16ba28db28ebb293ea4b2b)
(k 8 16 0x15d49c4e8894d89b36e4f452ae34ee651ec2adcec44ac2a88dba6cfca6a77191ae698d79dcf467c7c89945315a63152631567370a15d8a55f9456b961739274dd3f27a89d6d1b1673b27b53698d5252b354c95a26e7256a9b5ca3a7649b4cdf4f13727b3b699971729e4aa2e498cb2331b4ad9e0bb451765ca145ba95b619f5346c50ca476a3dce8b09b899466b84ed748551494a95b6659452fc4993ec5699f4a7a7a4dca2a62cf39e362ec21c936a93fa292a4f54ad319ecb9da9c3d96e325ce54d9e4ec9d936cf8d947276d72763b8934493b4db3e264ec91176a51764a9459c89f93a74a9a3a52676624e1a6aa4a6a5e25676a16985f9e4910d2514f251512bd0e62259e23d764ed7e9d0fa5da85b70d))))))
(br 150
(br 84
(br 128
(k 6 9 0x24d372c49baf49b9b69fbb49baaaa2b844cdf221532514ed588db2ddc25ecbc65933515b659d1cb39439fa5650c69be4255b636e573b4be6e1f4739b73b4bec34d)
(br 131
(k 5 9 0x30b3ca2bb467a6433de6d51db6113e24daa4ca449f8f91a645194d5a28cf4352a62ac4679aaa1)
(br 125
(k 6 10 0xb710a939534fe8b2f17b172a64793a5ccec9ba365c95312467a74b9428cf4a93b54c47d6531a2be4a29538b94597c948b979aa8b0977652f3554294929361a28cf4a98b1d)
(br 124
(k 8 14 0x21c45b3c246669326e890d79bac4ed2664e85110e6129e769e499a745ea64a79c6a21165d2754247d2b29f513b49dcf52228e53d224cd45654f45da7662d517a76a9e244b1c09c24ce622758126e95d444ecc48a2653d53d2b29e91256e16044ccc5ab450b35568a1143922422a75c2114e22e4709b67b1da8727d4221c9f354994884cb549ba8a391ab3d276628510e654aa32cfa46d45288e21e6cf0d39bb2c76aed6233d221de95add42185a127467cdd1b133a6d166295)
(k 7 12 0x132289c2508e139e8e284e18b9330ac946a21ed224ddc250bb67636c5ba846d93b5d8932de6662d845da3e62cc63aef236a289154561898e18f9534fe8625545a491f1df612934523eaca9250ec3532931b8e9471aaef5745992f58d4ca3c5e322f53f2731727f4546c1f56229b45566a23bcdb1db494e4449775970d4e4a35545169a3b845397a125659949558d661af3)))))
(br 78
(br 74
(k 6 12 0x98b3cbb176b71b6509657cca433cd3110d236e028883c86149cee3e8bbacadc8750922ed133698b7779e63be0ed51396983eb6cfb5d95d3ed9e3ed96b1)
(br 134
(k 5 6 0x405551c240559aaa4a4504fac4ca176e142a4b65)
(k 8 15 0x32c6a98a5f976264c93bbbc32a4a21525799557da0246c4d97eef404c61952526692bbcaabed013bb6c4999e49532b318a6aa4a9f111629554972a3bc58b33451e6c2c95da2dc9d9cc89c9c974e4649b64f9663862ef31e7076a9b492a02495f6252fb8b8bf284acbb51122325778892c5014f8679a4ed26566494ed1669286458912732ba62966612aa779662253ebb1c33936850bb477b247d8fb4fb84a2ac70a4508a388d5326229892222222353799f680e6448a03856d899598ef3b5073ed014f8f33ec93ac62e5913b889332cd422fc93aed2233dc229c5d96f3317e99988a6d3cfb122ed16e988b733e4e2dce12c5764514e7094f98b568a09f708e150b3c3edc24c4d2bb20250b24b942be4708a2b6cc594ab21c258d15f228b2916a9a1b67dd152520270a15db49)))
(br 72
(k 8 16 0x3cddad50c9779b659c6c779668f1deb91da64a223263a3ec62916175b63162f1b2b870bb4b1328fb4757210ac9478a329c7793ef341daa6d1c2444a2444d24e5aa36d17589254c8ed35477c1d723555a5915a1b57254ca12e68a1431b23c67932b9428931725d1725d9b45d99e85176ad6abe4648b9494baa69852c4a3b163b491b636c8ba22c5438f33e52b45d623553e9512a324ba0cab1b2849cccacac5ab0d)
(br 66
(br 128
(k 6 10 0x37b84c917aed2763e66e47c442f50d679651fcabb4c5ea6db64ecdb4f93373ca4598994cdb7471b6525f6539332f)
(br 80
(k 6 11 0x573547cb2424a1a5c8f9166bb23e7f19eed6d8f33e592172f96a9ec698b34ac7dbe4954359e87166a492a33c67ae5f286a6415df63ce3e15cf95d85d99329355da435129f)
(k 8 14 0x2ec30a52b92649da524d9464cc7f6dbbc5d893308934488956889649193bc8dc5c9f629474cbcc5da6e1bc935686dca5722529362932fb276515e65a5497d889648bf1294990eef45c9f62932ed0bd6a9da1e486a9eb97c899ca4f33e50764877b547cd1441e5249df2b94c876af4a295a5158ac91457ca24ac8fa99288fb3cc5d9125cbe4779f2c917ad53892917a51e1af31e64cd724cbe4569724a58a4cbec799f63bd8a4cbb5c351036c7592839f63bdda112c9314fb41d51288c91dafb70d84a3917515e64edf62f45e93b4cb554528e9eae5f331126648adc292936c49aed7a46ca73b43eaeeba2ed2a3bd1715b2927a92871326b6a1d4de62ed3729f1b2772919e5dab48da6ec519eb97d8f34ae0e2f4249775335467ae5f311)))
(br 60
(k 7 13 0x3790ea11e65b9b667ab43bd7ab92527c91d568f94494d4a57233ce15083e4e15ea24990575da848b450f31f6e14c68a569494a572651263e55a33c934c879b3d42d51da1dee1444a2b25125c888af5321b543252a244c22dc2fb41d72126e144b147c90d308e2474f946e623bc47d4d1b1deaaca62258436d77111b7015698a05b510d3116a85d857769aab719e9927d4295)
(k 8 16 0x2036916250e045891250c9c5096228489b48eda8aec448db50a5c568891c70211ea121a891f286ac64e29cb11f2892528ea84c213e8da8480a245093eb15d91458972545292c5315e99426d62404b1508b7448a10f9508f9589168b551e649a0e58849eb4bd1c2f914e708c4a53610db5cd4531384c35d1da58a62708f9a8917545311c4b138702731da65c9c6d996974cb545f8bd3e898a4e4bbcc5ebbc88bed3211179af51233c79a72e144543251f60e31122e94ac4b93e8a9bcc28e5224c8f88bbc4ddf71744b141a4ba5863a32c79a22692a2716a86535446df2435e6475f6cf16e6a8f93ecbabb28a7db2d62604349ab114a58a5459519e5d08f5bbb45b99e83c754295))))))
(br 162
(br 72
(br 134
(k 6 10 0x1e6498b1978a556497a4dae126a514ab16daec6d932b91264cc5894b47798a52648b6dafc7c9532673b267477795b51dce3b5ae4bc9cc7ca392f3379b244f89d2c464a9de6cb)
(br 146
(k 6 9 0x26c76897d36a2988a5a4aa4a99da3267eb3266539519ea3e314bb8e8bb3268eef1925263aa693d5465efb)
(k 8 15 0x1654acc295f9edc4e113a5f89d4aac47789d545b64cc99aa2f926e5c97ea91daa7ace36324bf27af919e9eb6cb3938e154450da6a4aa49f1dab39784e8d349d9e3bd2650dcf331a73d958b8b6c6daa4951de6d92b5492b590956dd4436e66ae92ba7d263f0525e46d2f6d91fa48d59588b29c6da561c2db99aecb310e4adb6bf8293b4ac53cbe7b01095d9666a792b4be02267472a253cbc4793a6a92b4ad35f33123e416b25653e0bbb8b14bf3245888724d8a4ed7e3ed93391923b6e21e6c5548d34ad845f9f75977862bb4649db531e73f598d527676ccc6497e8b1f5051da99bcc77aa6fb6d8cf11270979b893758c6c539628f2e5f253c4799e2e58b5b29e798cf7dcf441552325de6dc7e931d0cb3287d479660fb471533b1a65fc75de839332a69dc6c8f1c24aa75f319)))
(br 84
(br 128
(k 7 10 0x132a7cad311b71f26693d7c46df25961a256d31b6cb2fe0a3e67b3b226599b63b4a57d8db2fe6633d4e294b719ecb2fd332f1a65961a4c67e4cc996dd1c659b627f058f84ca864cc9969c14aecee563b4a797889be497cae634d)
(br 152
(k 6 9 0x13d29d251b67786294f5b2575126e4d8db938cf2c657337cd3426e7e53cb2ccdf24cd2577d1c2864ad6f652e3471f236e574d9994e3ce9f05)
(br 140
(k 6 9 0xa6925ac90d4cbcc4c8bb9994f4cc9926ea728899d4d4d30be4958a6be462c7467a64c3612b28e93719f33b09274cea22f5de33e0e5348fcecbec9c32cb7b19273307da3953a8c95e6b1)
(br 146
(k 7 12 0x46ca8b4c6d96e1c29327cb78e9334768eef292508ed2865efb18aa39534bc2693223f5344d64a9ce5c2384a735470ab3b732b27312a99ab4717b2f312288a72fca5225c34da896952486d64b897a5f67256d33ac91fa48b76246797fb749ea35326636d3fa88dbacd345daa32f32ab88dba68db0eea9e1ca74ceb257d279cd1d62f3)
(br 134
(k 7 13 0x97ccc3cdda498f35293332d6e2fe8f690ed978ed9dd24799a75929e3b54f4aeca265274ae9a29eb351147998bb4ce5e34e4e9588eb3cc3611332f6a22de9251e722ba7d20a6f2b299328b72ec829e6cb4a91f4cced1da659bc8b52ac47c9365988727cb769996a1)
(br 142
(k 7 12 0xa7aaa53d8b3347c7dcf47696e3b5276d89377965a4d84678e4b6e3ea38fb50ca9c7e6629ebb51ca7ccf1a5e5491f761b29333ec77d85123bc4d9b49fa92449545f99e8576b8482947196db354f629d0e33d3e41c77cccfb5ba8469a7a5e8f334d1b77844bb493a2c3ed3db634cc526e9edc499a7a10ed357f624cd1fb890770da479a0f599f88dbcc8fc1692b1)
(k 8 14 0x1475948d93a712ca4ad3ae11763546f13ab7999334ae7aa109d9989d95899c4d374f64e41d478dac426e8919e9d99a7a32e3e4dc32c699969d1768999cac29da665cbc6d9972727ea98cbac8bba4c7dc23e4a9aca5267636e6f1b27a2fd3d9f8d3386932f1f26d943a9c9c2cadb99a9f1fa8899a3ebb12b67acc8fa5622733679aadb29249db6cb50867ccd3d113978d38fa4e4cccf95da497a7aa99de4ed1f9fd44979de50d7a34e57391969e8bf32e5e3ce3e4cd3d95d256305)))))))
(br 78
(br 152
(k 7 11 0x3bca7ae226e7e59899b6e021ab5d1e73329e4dc94a777895b3cc97dca436df72f03eccca7b88cf29d2a53d33a4c1433e522cc949f69e2ec2edb63ccbb5bca4b88cfc7d3547998b72fc3eb3d321ed1b5385bb3c95d3467cbdf6f9)
(br 128
(k 7 13 0xd725663d291132b5bb4c64bec6aa365de3e384d3958e11629b0e66b976b7162d3949491845bbb4b69bcfb9c92f3ee7adb25e4bccb1fc25e5eb72669b6d895d349994f3b699cf0d0d32526acccfb5b8d362a540e6b76d8bb699962edf69f0d33d8e752932b3)
(br 88
(k 7 13 0x13334c576569f29e9520a3cca8c6c5f9a72f17727768615245da4f512a6d88f3b8913a6ce6665369e32d330d0fa3092a52867cce0a9e830ccced9cbe427ddeb893936d51a794f378db3e4a4a9e7c905959846d8ee6f999054cca43e69e18666379331903eca5de185271daef27ca8c35e725)
(k 8 15 0x16524f052be77899a195b93c344eecaa6c647c9928287cb250a4a5192927c9b6c95d8f91f3051de7d9672993d449ba765353b8f86d976ed51c33cce5e36cd3938b7958cb36c5d9971f2772f29e9992b1b0cb2ed711274904944d66672b82899cac6794e314a7348b74acc2f99c8aebccfb2544cdde0779b2926724df6db0cb2e4ef1a65dcfdf69f2b6b38b72e69ef903b19c937d8db3e6672b9487c94b3310ea726632e106f265f214a7d779f63ecef3c8f32567d1664b9be0a3e61a3be4a0d2f94147da96721f292a94991f2d512b05a8863254499844cdf26f2762569394bec99709c43eeca4ce9a4cd3d6a84e6ba4cd39b887da4b6c5dbe45ba54938f6b3829330eeed30a3eb6c50d766d9bc415da50e66b71b6870da2a8cf39c8ac98695108afb1924396eef1c25bbe43e56e43a5436cf6b3948450b794bbc5bbee4aa1))))
(br 66
(br 128
(k 6 9 0x354a512645b14c91a6939299f8cfa4acc94862ca5f23ecb3a4a7c8fa7253cbf948a1192e1544fe4cca1698c94bd36db105ac8e731ec59483ed74fb9da5f2b08a699321cca723d4b0d)
(br 152
(k 6 10 0x12b1725f8c57c893599053bdce3ccc54f93f12bb5be45ea56fb67ca427f297da4b2f093ccd4f7c93352ddf47)
(br 80
(k 7 12 0x4faec6aa9c679b629d7233ca50e67b27d764ad970519e4f9435987db4db6324a577c74708ae6a8fb5c8db5d86790efb19e59bb4a719e9969859bec99912ef64853bed972926e136ed09b76ccd9e0b323a773d90eed698a765c345d86793f292a32f7d9292cddf25)
(br 56
(k 7 10 0xbd294611966f196192f349a2c314952f6523e63afb12977c943cce74994a474c525626cbba7ca4fa147331774f3791d47d0d1f2355df29459291395dbce4b710d5126bd21aa5998f9a786294af39289f495f751)
(k 8 16 0x314f9266769f6bd12612652bbc34c34539164cbe5e66793373e3c248c25c9323b529c98c53b69646529ae877bcccf39c7cd2c8ca535d17d8c1857a23eca27ccf949291f692af437ab512252bd76914678db8f8950d23be72b91f6611e65233dda116f3252fb4ad8a8717aac90567a7628cd3a3a5f371f6a4939928bd8c8db27d273cc498fb1b4449170a54cfbae933a4bbe5236c8b82b24476b6476664ce8e51d8a76895c146d98521dde316931d1f319434c361147998a53260a69473d1c7dcbe4a3bcf931e7908a891f6c2893a4b26524cc990454493364aec5ec9c3bd923148913ec95d8db3e64f29185798c57cc64448bd93c94a2312bd17a64c95190bd3e59256c144c877d2467be5723b55a2cc6d99243bbc6da4efb5eca4c351)))))
(k 7 11 0x378cf3eaf477a547c9f692a9477a0ab910d64a0b612563e4e736ca6c354a4ad5b0130aae97a4a5b63ee5640445cacbd36d4a33c49b148f9b6bd4ab848fa8e4f60a97cc42e87d228cf4a822be63a0fa452565236d0d2de0a174db255c24cd1f6a8cf1ab294f54aa1)))))
(br 156
(br 78
(br 146
(k 6 10 0x1665451a36ca9d454a71086d4de63bcb38294f5662e9109f22ef316eefa7886d1c7793f29899056864e3bc86a2ef3acac4948c94a57208adb1aaf3192efaca849b93f3be8e3ce2f31)
(br 140
(k 4 6 0x12a8bbbc8ba9a8691759bcd07)
(br 134
(k 7 11 0x53d62276b1d49f427d6236d42b905564a448094e8bd64509594690134a1434ab2488b1baa54349a9245da2469a5b4b994917202edacd54449961dc5fd3ced0cf3eccc79c5d621e6808d337ccc7d1af17388cb2ec37c9d22a5)
(br 148
(k 7 13 0x254d51f482ae44dd3d6adb46ad441f54a276fb594898fb054f6e2711aa4f8a7828d5a6a7a36eb239cfa1e4db1b68522ec533355b68d752c045392a27cef1f77d6291b4adaa45d4ab29da3e4ef1a66799695a692b13e54db75d19e404c23ed2b3c8e295aab84999f6325de33df2192858b8d559870a2eb721d2aa112a1cf2b13f4f3e89536cf99989524df63ed0149e2eb1)
(k 8 16 0x1376d9371b669aa495959de49d6636c954c4c21a6a926edb1b6b337ccc4cdde17eb15493e7d0d39886f628d349d59287319e89b12a93b4cdb46e8e49d534ec659733199c5c8d8f393bb42562e33d5233d66a70e224d766497e385312cc8daecc9429a91c531176e16291b53cb2c4ca3a67372771f6a91753c8dd948994f512566a9659bcce0a45c7dc7c4ce625ce2e2ed33a7b5453dc3532664cdaa62cde9a4cc99c9c50d3c62973be9336acc67a3549176be4979056d8fb13ed35988b9f2d31b6d71336d93395a2ed55b83493ed339d8a564699b6a68dbacc5d9636c6dc5d7f01)))))
(br 84
(br 134
(k 6 9 0x544d50aaa514a392aa6a95529602388d732cbf4890122542f90bb768e247d43590951e905354da2767d1e67ca9479d66bab1)
(k 8 15 0x1554f45d93362c7499c0476c6493899caca8c9df20e2a520a5298a552146d8e8ef8c8f3292b1544a117e29de6e19284a83db294a62c74939a7050a579c6436dde314a714ee1799f72547d4c6d9c212ae153dda18a98d748ba9e45d079dd55f25953d8c8769f6852ca951f6a50ef4f562c58e9074f4a4b8465cecaa917131e659d3e0a23a76dc4828ef36917aeac48ba8ee192c6c47e3a36d3f2cb179293d0916296f1d18a53c95de15198a3f5d2628991795d54989234d2a699cf5f2314cf072629633314f92d44599973d82b5470913528cb44daa45d4f44eaa53d8a2c22fdde850ed41d62a51f677b14d58e8aab3c89b4cfb16eef988ed8c93153c8bd35474be0236d471c2fb9292b46cef0ae4c5135d97a49d7edb22e9592b6db2e0b3731a42871628a1314ed0a129731b885dcceb33d829711da1c58af33ee4ab9))
(br 72
(k 8 14 0x49459c14779794aac4aa8d782a8435e0aad22e828b38eb14599de404b2414dba48a57c8b133d2a491921de2e2a3056d8c9295f24a95c628c96d8c932e2e3ccdb59994415b636dae6991d2edf6414d3778c93b5054bc7dc5cca36d1d1f67c9971720b2f8dcdc3b50a3691739d4a294f62fcbb1cec5438c93e44ab6c65c5d628f276276d38b8d39589f45c8ba666d09f62a560a45d050b256d7eef8e95d1b52b15d79c5c9f9295d12a610c3513b4649433d7cb549e8b14f6ba316921aaef1b6858e8cf20a76acc79a7e4ab906d2556222ca7529421dad35985dccc1dd62d52946b8b379c95921846d9e6ed0dab15c9333cc779e74747d015f9013cd970d)
(br 66
(br 80
(k 7 13 0x2bafb0877d95c8b8f92bc6c3e4fb2bcdc8b8a52bc347da0e50e0ab9116799f2d521a7c927648574354a4dd0d50c7c9447d3d8a7a4a3eca43ea0e7dcdd3ebb1f2928db2e4fe324a55dc7c6d8de3254a4a50d4fa244ddc233e1a34ccf948cf34dab0107b65837acc77468ef33c7cb4d0ea7)
(br 128
(k 6 11 0x49b4c599761fdb636ce1308bb39c94b6ce2136691f512bd15d596523ee369b8ed4a4c2414f244ab476a525850d398696a87147a949d8e12af6b227479496d595da386aac5)
(k 8 14 0x938e86d3e512c91858e9297d8db82ab49e8e78eb14648ef94ae45e959232a5648c9495122f4829f45ea4eb930d4436d5a21d8a4dd295e845ce624d764157ead11b76af43ed263bcfbbc90e9bb14d23bd7911e874dc82a5479976bd0bf94a94f24cc79c6456aca3eebb291364a5e67dc9505648f335479d54c298b1d14e7dc95055cb84828931bc5da2c949f494a6f255e94323d4a49445d271d62882ca44952636e3b3d23ac55c8828aa4a4fabd31494ae47c8de4a64a2ecfaa5a884952623d76bd25283ae45da947daaa53df241cfb8e91b3ee4ac5709c48e9aa52572172cf828b29c264b54aea2f1b18a69cddf229cd5324525378ea4ac520ab9779f731)))
(k 8 13 0x324d515d6aa54ad252b9095b69072a705528bd2547c9f49488ab930d44474555e822ca449c957224a8911aae8ab292533d52929494739f23ce4b4f2db3b17a1e8952ac758a5b482af4c0b245eae47c8de126f95d4fa92a96a2711aaaa8ef8ea0a2f49f414fb928798f3778ef8bb14aeb2449af51a414839f7295289345c1ce52a510567b546daf52ae111762a322963a928c511b1b47899c14fb17aef9b8636662f67b0528f255ccc4698d349cd2708fb45c9b96d4c6ba36a358a36d492bf0d226635b6598f497a6e36e525361a535aa5526f75528d515d6daec4c52ad32fd5b010e149d1319edb1b6d713ecb8286911e1f51794adc67a7d2a9288b45d1f1335bc05aa33c39c046acf4b8b1a434aa33d17aeca54aa1)))))
(br 84
(br 168
(k 8 12 0xd31aaf3ae8f399c7c44ccb829076ac9d2b0e79d8bf8fa4f491aa9796b4ac5854f2f51eaa266d5a6a0247cb995ad52673782cc4429e64a9223086da673b4bc489df37b293726f472ca83cbeba51c5287db2cee1a1daa52ca951e676b547cb169b191b647d874be76a792f4166226677b545889977a0ea517ac58c8a5416033d1c249e863b67e49c5bc34a99e686bb69a3bd1b4355321a70ae4a19de3cccf86bb68e5955929e67c6c6d847b6e9ed528651e4f530e14c5b633d97378286dae470a4f5341498bee5f25)
(br 174
(k 7 12 0xa1256e13e497a3f591a63852b011e625f954a9476ad84a389dc5e6634c3b6673b1e75997955938bf8fd244cd224ed622ed4246d650ab3780cf44f6aa11799a749dd94accf5aa4cd4a25e6f266a523697a4d8a22e70c6ca68db2fce19dcde033118a768b1596b246cb19e8f998c649ea66a489edc6b25c517778adda4a9c4d2712758d64acb844ea5f3179953565f725)
(k 8 15 0x14726701256386668fe944157665947b094280a74979a69b92f6b933a7a4e4cd249d9f61b455bc93b4fc83cdeb64bc7dcdeca44c769df37a396128f0d21ab0c4cb09df37172fb998a13b4b149c79ac28d8c55ccec8dcfc77cde923bc47ac4435379995353e3fa523e9be369a23e9112a9ba84979a59bac6b31d21a4756251d1f3169b191373891b35561488bb3ec47d84d546d624cd42474476e2912c60a27445e771b0aa4ed2752cde023be333d0b90bb5893362bbcb0a7afb8e9558091729ca394399b544ce7ab982cc4595e6595f62753d829332b2476a68dbcc34ea632e370525e8ba4efb588d5434b2a7b0548822bb4d51de8d5091b56d1f23ab2cce6325)))
(br 78
(br 168
(br 147
(k 7 13 0x99aa6d313d53a3ea7bccaec4cfb1aa5894a575329d93b43892aed3e315ceef0958f8fb1ded52baa527705556529e8d5254a7c16623555392b6c7ca772b0f641501468712454a564bf40532b32924a8994cd29828ed61505528e1aa8cf39e4b0d)
(br 93
(k 7 13 0x4a48f89f94b84a491b888ef3ce5219250ca44a92319768875390d12683ca476c66673b1119d9da2954e4dd3d9990592d642cb199d8f347d25888f33e43ec1cfb12a6abb55526679c94ac94b0d9492947c79c968f4f14a3b54f0fb333ee5225632257532b6b127d2f92c4c948db3cca6be505998f9538b17d90536e4b31)
(br 75
(k 6 9 0x1296d9967dd3c4a5b665b5c6d8cb3ee52e11da0e2cf2c4a194a322c4a592c4c36cb37c8db8295d3bc6dacc8cbe5e6255f731)
(k 8 15 0xdb5b4a4a7a3551b8885cac6533b2224a5113e94ab69734f1f29594f4f5256d92559886cede7592327ca4b1309515652e10ef94838b55f3312527d8ed80929828d3314d5415f22dd112fc38b15de44cdb3ed3e33d2a414f939d662e470b3cbf20acb869cc898d53e8f93bc4ac4482cf72a20e6bca555254c5b69720cb4aca5c21df2911b6abe6626113120de624acb4f92a3cd057ca1a33c7b59898a0a99262889f4fb3b46ba63256d8f32546abe494a6218d2a828ef92b6c4051a33d26b3434c233cfb0f65b9ceef2547da7c6a8d541652416629e90592b6c7ca0ab31970d39d2c70a4a556e224adba492a415f23b4e1868556da1f542196a5388c91f6cf314cb70ca53d17e678c9708ef2fe9e4aeb31114288c9438c6479929565f331ae8fb0f6ef434649314f59ef9254899969f1da4de529e94f92b6e9685))))
(br 152
(k 8 14 0x950fa5ba67292532524a3e9673f17e658d5a6a7e56d8a14adb4667a99c5c2366ac5ca79e8c98f99527c9517e69b543eb14ada664c94f5522e215326c4bb248932dcc365949178c88da672992bbc4c8de3e8e12491334c9927aa79c7322dc7710e8fafc699774f4f4c227cbb488bf2ed3d16f9912469976792454a34c9b13ee1166711850a2ccef2268db3c37b4d8af923e9e9175f6ca45df20931722e3ce54679769515f67893528d3428db19ee12c52b6522f5594894dcc6da6e4afb1664f89f5b9f63e5ae34c770c24badc30a341856e9522e9dd55b701)
(br 146
(k 6 10 0x14f88b6c89a7c88a52b31b6ac92218562253595092b88bbc488b12865254e3232e224f5331b6b9ac943899594464ef324efb)
(br 140
(k 5 10 0x245591763bcd32c8f332cee32d3e49d66a51c265a1465a544cdc2c5)
(br 158
(k 6 9 0x49d71166a129e4fac446e9e276d5b08d550865c5c82a64fb58ca432e521b755167051ded51de7ca967654cb9acc44938711b64f9a72a46cdbb68db48ab301)
(br 148
(br 48
(k 7 13 0x3bc77adc77a1b550d55ba846d92a42c044aac4b0a0e36e02888d33be0a21cb14052a2cd114289532cc911a43a846d92b011f2b11b7112ae5479ac23e602226ef1f3611b7110db5bc072a7d12a53c851de83a56c21b73b2cd171b685556023be236d0ef82aaa4154258ae47c8cb1dd0a3ccfb32d2ae1)
(k 8 13 0x3bcfb0d2f917ea52649ba764ed4fceaaad50f33e9f27d8990e8952aac45b89d9a72a2dcfb0115f3be9e2dd579dc444a91e24c41c5c809bcbca02fb38b84779f61c6023ed130f9a7ec50158a221a555196379c5c23ed4f1ae2a9133bee2b120aa10fa58adb010d5a7c444a96229449bece2e118e646aa0a1f56d808f336dc253e22226b6c05612c44b9aa196f342b8511e482dcd30122eb114aacc445289f1a4890de7142b8762491aa658bb294d59d9079388d3144ae5499a7636d0a62db4659f6022dcb31f76d1aa7d2e50107d6ac44e233c8507d6a8974aadc87508db27c67d547dd947db1479b5408a671b7173ba945b9aa32d3e49a55c279))
(k 6 9 0x58491256e1203592b2651c2ac8edb0a94348c270a5477a3e54e571111f82aaa21480acb2b4befa4ac95b093b8d899cec4a94b27276ad8d319669cee672f25e3e4cf406771b1b676c7e1b49)))))))
(k 7 12 0x574d71df3b2568d8cb3716252a3c5d8ad6db54ae8efaaae48fa364adae25ed5aca9e53c6dc6e0a13f2f80cf43551b4ddde4ad3e1e6b946d67251558da6e47d4d2b33d6a92b46d378091f4de0a92cc4769f2928579b8e73ccdb47c64414ed939053ce3e958e717ef39293b29f1f49d25a48bf32c65ac6330d)))))))
(br 105
(br 144
(br 84
(br 142
(k 7 12 0x14531467e0c5b9aa6292b2d1666286d4b52a7716ea11ae5294911f4f628d55ba4c6a865354a52557628aa7172fb678cf27c32a0e9362d6c768d529dde1854f83d1c18b3b4fe9298c2c529aa514d53b876e05492e47daec83add266587dd15433d)
(k 8 14 0x1954f49d93b53c5ca9cba42c5bd472a24efb451726bd545ba5493a2626cb72fc5b9543bb168a284d744e4a1aeb74abb48b9762bac51773d9d89ebec8b45d2627aa7afcb32ec2badd1f1de9376a94a38b39d9424ee265148b53c9ec5c9e903951277d29e9da3f715c91747c7691693528f90eebb276c532d22d51da4ed0b51d964ec98a4b0b28aed293473b9451f7513b4a2d1e5a28b3b1da92d4c76d1e3e14eb9276a3adc92aed26e111f52a4a495721f29513e76b1480d56c21db3b12256a9d171da77a0fa723e9ddf498a2632e9f616a92718a52cec92b8492b5ea6494ada025512a97d74caa4a9d8695d16eed494a71c25296e5c966405975f22692947a7b6c5d94f0709f7c94f6a8a544d2d76b168b4d))
(br 72
(k 8 18 0xf903b93ea753e4e9893b89b54679f2889aaaa9d476c9467842d1f93a3aa76aa545394753f2a3e6ba29c937689f3be4aa513e49aaa27d2a928734354aa111d4f90149c88a3aed23acf5389313efb126ef41d4ac50a720453a3f276a8d5888d513f1d628ef0f94f87340a9d4abf11d7689f4e8ed21a9f5088bbe4478732ee2250bb54ab31de0dea76a89dbbd4a33d2a4c48b203175f89559ab45c54e6848da68d58e89333e2233c4f54ed50e65da4df2b9)
(br 78
(br 156
(k 6 9 0x11f1b63a91a45d4b2913bba89b2968aed0d252b54438ed5345dd16762952635d42f927649a3e3ecf95d88b5c89541d5ae1)
(br 147
(k 7 12 0x21c89b544397eed28e76b84a3a5e22eb7948fb33e9a2ddc242c5db84ef4917e6b9362fca7529295c843d1459a547ca9447b54d23b4e10e6d53bcec7d9ae8989f5287da95762957e628f35cc7cae9473169aaa8f392c443e4812551335d6e5557259a8445df60fa9f2dde6cb)
(k 8 15 0x9da943ea2e92ae48994a3854e8b8f9a7adcc50b752a264d9aeb332c4a912529016b86acee2645d312769b35d7e0d2955698a295664a511276f9385723549b1123e4b34089da26b71f6b334a945556ee10d24454ab91e83be764d9aebf28a7087d89adc9d9364ee26b307152b14839457c9c2b9398d713b3e56f13079a556ee12e4c35d07d498cb5249ba8e53a9f3b528cf4ed721a4349f2b7069858937ca95ae3b50d19649a94aea9ed51e67c8f3538b70d4a57dd1445875295f755708d710b6ab8429de67da96623e41eca5355da4069f3b0cfa2a6f292774748e26bb)))
(br 60
(k 8 16 0x6932c6593c4f88334997272222263e659cc53a3f3928a9d8ed1e849bb43e5273d23a9dca51f3990b33ca7938db4a672bf1f222c9b348f96593d3ed2525229e775d88888a2e3e26eed13efb22d26bb14e65acc329961963e1a4ed1e71f24d76598bb6aa5429d3642ca72729d8ca2edaa10e7139a4ccb47d4ac50fb88a3e1f48b49867c451f11a770ba93538a70a59ca4d463cd111f6934dae4408ed13e40c9d3b528fb1f63a405ae3b4769f525898ed1da27e8627cfa49a946b8e695136539d446d4b255d8d547445ca572294fb14e80c5c8b49566a10a7348ed354bf116bb8f8ed49d1d888bb50845adc8fa962623c8b5c9ae2ed36ad)
(k 7 12 0x1551d4c5538c54d8d55183ba9cfab91464991a116b91c28e89b34dd4ea2343850275aaab48e9465998a35cb356a545b8b78987d5c889acc40513598935ddd4ea2cc8baa9132e64a28c6baecb34aa841a52a116d5234a319e46a6d7227c930fa954946badca2a4ab913692acd425149528ae13551114ea7c755a6d)))))
(br 156
(br 84
(br 80
(k 5 9 0x1ae93a26b70e6b312a514b37c91b011730d4945d8d526885b28c233e7b1d)
(br 101
(k 6 10 0xbb2375d45c9ed3c9ba9c4988f1f56f3326e8ba1a596924967ef316e29e3afb13e5bc044ad3a1f61a4ce8a3851e2757e21a9b5387d26d3f05)
(br 143
(k 5 9 0x434abb6c6dadc7db3d5f13f8e9db4d24a8ed1c8ea1b3b24b23)
(br 73
(k 6 10 0x9894a23dc221c47d1d3741e3a4344bddaf9385aebb0a57c8a7988871df3114a918eb1498a5e3bd498ea1a4164ab909520e9d7088bd5545495ae45d72b7)
(k 8 14 0x262709016d9196aa1c5d9665fa945f9f262a7c4897e8d1374892b7089f288e280852b3d66415015f98b652624890520aa3aeca8ae5c3490fa2956e6b905354b919e6aa1bbd1e96d5346aa370543480a1b552a8b118a6abe45899f0dae8a52c45f962f920b0146482c353a33ce121a5266653ac493a3701a288710e1f53ebb20a80afcb923ac542cec708f94f9aa469372dd172024f9454c59e2e62f2b22efb44c8ebcc95a4b23ab86aa1c76a346b98a33ca7a2ac44ae0a799f6b717662a7e764145d9055b9054fb8476a3a8d246b889d768cf4a9ae41523a2ac692771da8e8d57c9013e51d58925708d50911c562c54949a1aeed1aef918b1d13ae13b88e9f24c5aa8717e7b1c27ca7d0b2d)))))
(br 78
(br 92
(k 6 9 0x45c9ea2f571633b2664c62e779336d9674918a3eeaaa28b3828a11df3b4b70a3eca1b8ca48b9f679c9482a2e4bd17a692541492a86530d)
(k 8 16 0x872949313689b3c47b6c136f91f28b678fb43cac52c343dbbc23ca71c5c2294ed40453b864e53d2589905496629f0956b8777793e22e9f658f921a928f638a6ca327d9eb112227d4e464a4cc48b9c54ac508b0e2a59d8db404458fab19382cc1496be482c9c9b1f2a5988876bafc989623e6925267645cf95092928496a3c32a0e5269ef92929f29249a768f83bc14fa117016593350cac5252a524999f4a195a6e40533658a15254f177089992586876c162e771f28b29e99a1a20aed959018ba55ae13ecb47d4a4a44ed0e82d75714fc4ce032b2670d1f65943eacb3350be626b720a45d9e5f86da0e690e68b984a135c82c4d6ead262828fb898b156482addae29229d174c677050d24fbe498bed4a2947c8f93bb3c8bb6c679423b9ed36b3))
(br 72
(k 8 14 0xf90ba16d37779374f91751439cdc53c6d9e0fa5920a86a2c8b94e3e9dc8b8fa9f5f8f935c9f6593723a9dc6c76c3566b123a23aa72cc3ee3a82a7cd251498d744fa548da6f49589373b48bb548f22e8cced131ab31b8b144bdae4bd4e29d3e33ccb589175f9073ed17628ed10a7d9cd0d20a8f59a944f89f4f63a33d66a1117679053bd7e52566ad22e4ce76166b1a48c518a5934aa2d263a2c64a4cc79ac61ab9)
(k 8 13 0x4048ea26c51962ed1f708ed3146b8ed27d7e9317e4fc7c4f97ecb3888ecde62a519e36ca8bbd0d1375749a92545319da3eb913e92841b54405aa47a54405f6db1f2385136a9dc1ccfa9f5b8839de3561b295c8f93542ec04ef59a84a8a6250ab45984064e8744c29df29b628db27c4f9c48bafc3b4e2b35287ca7c4fa946a8e6b350877a02bf14ab3568934ac3bc5c57652525c261136711df311e645ca714b5d5c50d94a857285))))
(br 150
(br 84
(br 142
(k 7 12 0x8710e59bb483a3251692c514941d8ab287776a44269daa10ca4dd07b4945ac88dbce92b10ed438ed29d22123373551b5885ba5543a12caaa8ad9f74555692e109f2f6c54cdde3bc77beea6555658b94508176b16936131a2ed3fb295b255622558b31)
(k 8 14 0x10116e4abe44bd76628cf59b5462a02991f22fcb6354eeb10cf255f23e5aa3e69a27ccf76a442edf245c21d76599455fbe5233108f7689f588f923d322ec679f6b119e991665f91eed9d85fa36f998a6ca29de16edb9d8ef918ed97c4c5b8436be30353a6adc768655ba4c32a464292a997c8b74f62ed70bc8916349b810cf6a90b5113d6acc5f2b926e3e50dada5e202f9292ed0ed5d97f654284ee74a79735b4bc7cc35aa18486a2476a74ad25ed51f222a16aa57cf329c32a6456d7680bec5baaa98a1a35e03332024068f4f14979bb68a54423e9254d0dac93798bce4ae1))
(br 66
(k 8 14 0x5393e27c81226d20777c9b6e14c4c236c89a8a74434f636d024356d0e295d4d1f4fa844753e4d83b50eef23a94c5d4ec50818e936575494c89b35d3abf048c751326d8a202c54c8cf4e91749c6ac7476c4cd750acc458f35f91d59ab4445664091d4592f5391e5851147421d4ed57786dca4d5838a7b8448cde4a50e99262509074f54e22ea3d553f4a536cf10e45aec384993aa749e9b64449e26d02274a745a4df2b9)
(br 78
(k 8 13 0x1a4875b996e10ed5bb5c88a4ab944c589ae1f2b7709295c858be66243626611f24d8b7898b77089945dae1d5722033119ee11c2d71c2b919f13b79cc5998a6b8f9354d71f29b988db2c45ba9ed5708b74bc5bca626495735d23e23d01868a4a3ca77c8f9958892ca653547d94e754f88f4d81956e24d2af96b8ef23629daa2452aa2be66225480ced2f48c80ca6260f6a2be572bb2523e511263ad2290119658b8486a8b5519e54652954972a41cf3132988b74abe69a3e54728e8bb84a3c4470a035519e5b65295494ea16c83c452544c53d6e95a2ee114e4ad175b8f941d7e876a8db23d2b2c489a568badc43afddb27)
(k 8 14 0x3e46ba4a9312570a3a89a7c598f98e9aea71174a40e9d6aa22ced19e6d95465a2a4a9b0499968a54e4a1fcea28cb36aa6421cb32529b1f71335d6295101709172ccbb4dab40c9ae2dcc248d1316ed7aa8b323a94aec7c9568a2ed0d2ce4a35d2aa1076ac53689b1467a564a62e45dde284184eb5513251b5453d15f25654514ed53160eb911d6284abe46bc356256867be57229cad162bf10eb30d57cae6de444f919ed524b4d3b43e4c5588813b56633d7261ae9173e4cb09b4f8ef53b143aa3a62afc8092a9289f62942b32b47c89ebe50767a3eb93989b9ae5d0ae869ec4fb544f8ef8eb147cae44791d4fa8453db6ad5d87cd4c4f92b451f3374346da9a2ce3ac518a36d625fb547699e59a846a9075891167ae48eab64e91))))
(br 162
(br 66
(br 92
(k 7 15 0x94905b8a0429df25260a3e63a929335461ae120e77a847090223f492684dc69719e98a2a467ac22694f9ea04712460a24cef136f95c47120e7cb8467a865236cfb928a493452a75518691c9999e5c67a33d333163a2f3335461a92dfc4399e22c994093d48894be5427b12948d47ab8ef8f897be49fa56599df2903194c169331)
(br 98
(k 6 9 0x1297cc9c4f8f91670119e79cc65276a6c2af29599295dc4c2cca944c59a6c85937714095352477e446da9371488f936c77a46c31d)
(br 86
(k 5 9 0x53d24db1b6ef1272b14940440c7529768e15389f45afc678ed4154ab3)
(k 8 16 0xabcc427e4a3e662e11c224e9f53c14525598689b44e0a55e4aed2ca1c481b8ac223c4391c7b26ea7d95c31d23a98a324ab543b4998d305464a4ca5c227cd51a6621aa9f8087ca1aa724e8744cd70ee9b40a744486ba244f9e5c23bc86a9d2227cd73888c9de86a9cbfaca9b40853be52b3be62a508f8e9f29489f13f295286319f0d13f010ee4aca5023b4ef3da846b8ed4759e475b64a448c347d92f3e51d4667a2c31d0a7b0c35da4c58194a047694f2633d4654e7310e8f52848e62a51524ca1daa414711f33144c3d932d726d3a08752c34678a71ccd576c744fc9453936404ed43ca542b30fa5c438c740a56140c34a4ca5da1030d0d6ef53a4a2949991653c149999e2054f1d10e524e15863a2d2e15461a9292b80bb55227c7988776a02a94c9711de9490d27ec28140482cc53abf))))
(br 72
(k 8 16 0x6dafc67ac4c527682accb90e12573b27699d2453c7c95a4e0a5249199649be495c06624fcacbbcb313e779b4953e4a7d263a24c76a0a4aac4a12e450a3ea58693b2c499b8453c76323b4ef92aec5898a8089f12a59a9c7ca1a8c9a67642c95b6c8ebb498a4b2321a8d90b3b63a91cec98a463163a92d24ee4c4a52c48eb148eafc86ae63e2e46b93f2b17edb0c552bbc92c35262ecb9508b33cd96730957c9dea4aa629e0a80a1a2663233d3149498c8c8ea26868f98ccec859c2545e64159f493b90126e53881354eebb0818eb1492a1a4c60a83a02bf2e63e1366baec27d498eb142eae5264753314b313ed012324de9229e1af36590d50aa4439254f962629475c97e598a72a71d1f3011f31913f0d256869a47c8c58c89f869de7647462972ef1472b17f0d8f8f9434e11de62c7692494b95099727)
(br 84
(br 80
(k 5 9 0x44d2b0d1da7094fb2a7a2dcaa2e5aa4ac74a48b97d9df25)
(br 101
(k 6 11 0x12f4f46ba265765e8dcc499a63190ca398bb3898129d0270c749e9f6475e680cfc29e66544bf8292529de646e030d262266b78289980cac1c2b713e9b4745b9de0a23e265631d4345bc95e749)
(k 8 14 0xa5302b0b14bb1c47db84a1a7aa4ac4708b72cd630512b82c041e54a3e92b45a6653c34604f34c89b9994f191019592b48e1a4de3a49e32535239890b92891a570519e386670d2269b8f9b0c743ced7199d8e121676c94959365cc14768c540855102c5255631da49dc32a2623a811e682ac55120b315288f17faf1122dd1e5d51dc26b91d5c8a4afc5daa22fd6251e62a50b7d788f2ea8ee135ca7ae47e5254f1de6bcc5a4c7477c644faa30d4049a2dc9994f0d4c4a4c944c84fa04fb1d13f5bc4cd711eb93bc7c24ae114799a6c4f91f1d1017691692b5d764c51910277c744666241c818ea6d8a265234c5252628cb5c99887a4a1b1d5b92f26305266708c5b0c75254357293)))
(br 147
(k 6 12 0x2021903276ac4e12029894f709249894f4956270d442de0229dc2792624061a416571f1024ac94d456236d2b7092b436033b1019490b4be625661a92d243861a38656cb1da808f92ce522c64aa1)
(br 57
(k 8 14 0x32d312529dc4c53a6c94ae45bb5c67b843b56e4c54a2c5364c5726b8b770e4c4dd4a2c5721de264a482a65ae4adc36f0a1898cb529053b5ae4957233dc22dc6ba4c86d2489c7ca132f264c4e10e2b11ae708b91bee6b2a4d490b7899731f32c86a84339925697905a490146676384ed8f92b658ed50da4294e2495622c572508b113270a4c6ba26709dc6dc7ccb286df5120a24e6226e02509c22cc94cc489c04a1386ba1f6811f271404a113ee15d8995c4b0a0477cc50128495b86de79)
(k 8 14 0xa529eb916ee1252d744cb0a624ed49d892452a3eaaa27690e2589495ca275114a6b9727920a4d9724ecb9708e140482b2c92a84404ee3b54219cc90126c3bb84f229531216d7162b9276e123e6592fa4897a84cb173490ce642932b4bd1f828b986a3292a63692c250a023ce622ddc27927d7498a021c436a25c25092535ca79f6e120a4a5c241491a56e13bd24585da3b5c244e033b129808d798c7c86b2c70a849238498d9470d2470a333b1e695b2c8993b70c7c76a86d21949b2546ba267d1f2891da711f2b9162a1a887c9c452a6281137012847c94e29d3e6db84f2bb))))))
(br 168
(br 84
(k 7 12 0x91634628ee2ecc54292b49d5448d345f53a4bdab0512a2760aa6c0493a364be6280cf495a9246d4954e0a24f1f2633f0bb24d7349799532e498cbdf649ddf252ca44d3391882c7c9da67231db2b494939da959138fd74588a52492baba029da6891b849189b9dc16930d28e534428ed86a9a9ea9442a1a9b9d8f998842bb449c2dae1db3b32e2719)
(br 72
(k 7 14 0x10557495a6c4fb843be0a166a51f2d5aea9a246efaac9c3eeaab91f277b5c4d9726b92f1f327236d78292b80cf47d85dc9dde3b567251262767a35493aa92fa684eebad58096f25ed529e8f8290592cc45f94e57562628ef568d73e6a65b498d753d4963612af9176ed4e8b336d1f1913a574855289f5089f20f4932d624ed23274a55f89f3b4db59925535730d)
(k 8 12 0xb114b3110d5bb84aaae4958ed85a5ed717313136989c243572610e29895549572435c23e52f6b89b32e267314a5f90d5c95a628bf4344daccc5b7a147c8e2284a54d9292dcacac477a95ae4a5255c8a9a9b0d16586ca5c214ea6be495526621755bccc7dca53146482c9626bb2523be224ad362dced3e5ae4a4ef132f925ed719e9b988a10db98ceccb47e260f942ca5312b49589594a62b712ab1708615f2aa98b291f311435255cd74a4a6210b5d53622524a4c453d4c488c95b62c4b9132c50b143afdde2951126d662035d495199594d4cc02b05a6a333b2ea92d261b27)))
(br 84
(br 174
(k 7 12 0x14248da44ddda8fd6452d847092b0125e2c52a3b5055291b4ceaa4cc5fced4fb2d24a99595c91b80cf44f50a17ea5314b2976852d6ac9de764bcc517f1b659554bc5dc6d2636c42a76e1236b2be445e6f4d80cc49394f2e6924cc5cbecef266f3ac9173be632527a215ae898a52376522ef33be6319)
(k 8 17 0x2c2a9becadc4c5e676b29973715b2f13b9ba4e54e5f470d7a7a6e4de27331659bcfcb0aa68d9795c9619395551cd2b1479b1b659b96118af3415079791f9fd2450aca24ccb58d648fa664cd1f137588974a4dd0726f49c6d345966e2849325e256022851f12e9465a3e80a769a29470c14a9a5f5523a6bd96930d0b18e9656442967665d846a94b71a6c646a8ef4888515477a0e712cac2a46e235ca50aad51971b588b9508d51f355b0899ae4999da91293711aab182a023bcb11df718ccf44cd3d1478b94e49e9f7d4e8e12edaa2929d3148bcf57229f710cf9e8cb58c5c1774f7996b77cfc58b1a2e58b498e8ef8c8e12e270d553d80cc4aba3e21d2735d13589173cc39a36b11de8b9ae5ca277129391488ed2e31d508db127172ca8fcfc4ed266325))
(br 152
(k 7 12 0xa594b6c888cb4f8a5314b9538cb5bc5c8b8bb4f9662dc792542de2f551b6d516e4dd965236d1792bec5d97213edb354b19492992a32ef0b14889b2c5764f5294459927688926791764f57e9152888a95272dcb317e44676bb6a89f44cd726ccaae429cf224cc2bb4284da4c5ccec3c8c34962be44792b277175b88f27d224ee264ed0e3850a2168badd2a36cf9628bea23172224db6eab01)
(k 8 16 0x8f96f46d4b3b0cb0fab795b84be8b0be54b2725647d72b29174ad4b4d2669d8e1b28915a54a384b14a85bccc9dc9cada4e35e672f2771b2031fa4c3438a222c5362dc39cde262dd012c5ae1c5115c8810d240aecb12e5c249cb71aa5b963130cb49d36162556b9011976189e5424d366b88589db43557635495a556e25562e12aa24cb182ae4c240485b5c5292b6a92732cb14ab84abc4f3265476a6cd72025696e50c4c4da9e6bdb45b9ae2150288a948386149d2a52933354a55db848894270ae4f3291023e4f3889172c60a2c5362444ee0b6120b019389dd845bac52916f016b8b14449d9637b2e34f5ccf47c8f9255c2222a5938ef89c64798b1a78a56b8f3284a3c464e4a62725))))))))
(br 150
(br 125
(br 103
(k 6 11 0x243530ef332a69097d311c31d2e44993e989458e97273126548fa4489d419723e5479891b243778ea1c42a569093e548971f3455c953485498e9434754798a6ca68bd2cea64be7f13)
(k 8 14 0x8aa911224e8e97a745ba5e2253a5654793a1c4f94e50d479394798a44a395ab91122dca3a1d5a4e69e5c95159d4ca3a5ea194754cfc43cac978f351d2650c94cfd49222799435ca264de3b5327f471211689db292b2f4f96522444d3a7d253214ad6ec5112214a9478a12429726e8f498a914254d3c94c9d6e0be9724e8f978891267928e54d1285242a94f8b7159708a15bd4ca8cbe2613e5bd4ca9a37472e72f29a94a5f1316e214a9a9a424a6931d3e88ed144768ab711e8ea4c06a7c89cbc5b91d36c84a994e2051e499314fa1423e8e4765ea94d8a927c4a6ee484aac76a6b728a4793e3c89f429522f6a1d4d498ea625164f47136538b15963a4fe2693cbd0ebd0e2a69293e6ba27e929f92f9092f3992f4a511474fa3e522cb))
(br 119
(br 146
(k 6 8 0x14929f592a313142566a32705ed46a69b9732df1326de74d0a979893b2522515534cd37472e65645e9372735ea711)
(br 83
(k 6 10 0x7313a98d3c408fa54d232719293a6c5c84eb85e6274d726d6f3346c136e71748f1ed9223a8926d7a1f4d70694ea6d6e53cc55753f3b)
(br 153
(k 7 9 0x25c6bd348ebccb2ab2a6b9c4a5cf5f3164b849cde3a4dce75c894877518a147a4daf5311d54d311b6b9a788ea4d37470d3b6cbd6b9ce434b9a3ceca298a1b4a98e965898a9d4439a8449a76586529d6b9451e4a9a7536b7)
(br 174
(k 6 10 0xd72f436e52a3d5498d94c509daa8a962894ac24eb8491428692441a5261a56ed726d2aed0f33852626c95648e15b8c54fa2c4a48a4a57a27688a16ca0794eaa290ca58a26d2a7d)
(k 8 15 0x13726e565e75b17eb085fc9e929e981474286932779d4c384a8d169a536b2af91124ea2d36a72b28b1b23a93d0c2ff51a9945095a89514e88154ac353a69532c2b79f953a1c4c2fc3b95312a7b50c8f6b97e9312ac9242b74e844dae932f4b7548812f43b9ae932dd3635cac9d46b92295215433b28a146e15692989893126855c91d48844b842aa6d7a2456508b4514285648a9b6cb76b93723a9dae493c4c90a458a2544f88550b84a98956497e9b07350895a4c49ced3ad71ae4758a51d3b64a4448ace10275aa8709968a2569f62ae5da1933b1b68d88589ca43996689d6c88cf494acac54589d3b44e93b948f3a3aea85151868913292942d94a68a194a8f451218989144db65e8b76ba54389224dd0a535654e9524444ea7d46274815bb14fb4f)))))
(br 128
(k 8 14 0x11b2ca55702e125e3169a2159e0d295215af1304ea5494d55ae15285137556796173cec6b99f2706dcef2a54eca0aaa9274c5a68e194d145493e2f4a96b8a949d9e4adce18adb18b29446ba7d0db35ce139e7626c70c4e522f6221373b49c2749f89b6ce728a5093ad7768b715739d373b27665c9d31152a1b5ed68b11e23d3724ea621546316463152308570ca43851e3156f3b898919889895328e769b738a29535346d432c2434de4a4fb23152216aa2baed4acedae48cd765d3c958b148897516260d29d1c2b110abd11e2a745549295553ab76b8856589d38470a45cf33051a6e769889d658a92f470a1daea7)
(br 131
(k 8 16 0x27d13122a11629d2a244e36516b767276276265cd745c94557e462e5459da36a1be44e98a4a90a48d47b38912e6ba48ca31ab3b46df2a9142bd1818994da28d5153619d94d60cb9ceeb32b1028894235cb958836d53131ceb9b0cfc479454adae275365cd24a6a6e536ce28b4d2cb3b95945153619f96125745a492113eb949ca8a7f1323aa4bcce72468da76a1b5e9e324bd27711ae9f435d3f9d90d7985cb3e4624ea2b3cd7a193b4dd672e6f919e73cac91d249d9e73f7686bcec7cd0c25676f313b6dc4eba23ca8c4cb9c8c48a264dbcc49b5ce7a7a2c918712a2a950d26284a6aa43aa756e444932dc2a4bd67ced364ae262a2f95cccc8ea9221b3b2e5cea7)
(br 134
(k 7 11 0x4ec9db5c3b84eb849dd45af3309b679ae4ecd7a78d7356ba384db99a2c9d9aea70a3a3c479f69e5254514359928cb2fe6623d16224c5a1c495934f14254ced4e2a7252a294d3e2628f732435b12564d3ca3d0c4a916998c953cec94c4d36f3)
(br 124
(br 83
(k 6 11 0x954c4224a79129d6a97e1c2d5488e14c4c92fd0e254bd2fd36f31c273b2c254b916f454a6462f4879d8bd35666d7)
(k 8 12 0xcb5146a99243bcc3852347966db2ca59aa695a8627ad54a490a935327a94d16464f5299db5c5089354943565454e88f275274750e3554f27454d142765727475224ac54d459db3c4e92250e461229d95b5d36354246a33d5244d89d6bd0d72ed1ce679b647d2b489533cd294d88336d724ac5465753127436b89b27c4792edb09ba2b9ca9a52a1b5e9e2fc4dcecdb136e709d9589ddce86d776835e6233e86d51af550d246d294d97285aea2cc0a622636f47951a984bd4531a2a52514a1153314e8a1a4c8cac4a2aa2a18d754cc447c7522126252934eb5c569424ad3acf1425193ab713a9709d6b8d75b92e8b708970e15bb3c2dce6479532dc9da4d3a94b5c51cb7a2a3694b2d3639d43126a895224d2fa1b5d7333))
(k 8 15 0x44ca7d8489ca4554c57094d5851910a3eca5258989f2328f233131138da6d7b5d14d5ba8a466ba5164a3844a53e2756f13a78b749c5ba3a8f2c2a7c4e6e4a4a7c763e4951d5f84292ea747cad8a72dd279ba3e8f085538853ec745b962aca7256c47c955da8c4c44b1e1948f2d8b7388e156d514295b54a6d7a3251d14e92a1c1be9e49e4a9b59d4c4ed4e534a9a9aa992975496ba5d4955140fab7a9c9492d762657525988b0bb4bc9daa78e8972dc7d226aea2c64a7a98a9c8da8b254dc8490876ddcaaa4b4f9ba86314e147d438e91d596625a43f9536116176d3c6ac94b0d7626475294dcfc23d7a4f853951a9a37255484daf492aa6422c44da6eed4a64e13754bb47690a2a58b4f28a62a9e3a5166349)))))))
(br 84
(br 159
(br 144
(k 7 15 0x13b43470d351d2466a92a27745898c52563a48c3b9ae5ea93452931d44c40a927cced4a17f451aea570bb48e9c239cefb594576a9c36cd77c9de83852b5cef14a8eb9ddb4f1c25ebec47e9a17af3a3a5f25)
(br 156
(k 6 12 0x4147ca0a4351db5a2c918d525e8da96765c905708e7214e18ebb443676a9a9a47cd53163b4f2768d996a709128479cc6e247d6226ea3bccef70c94385f2fb)
(k 8 18 0x41c99d24999332c4e1aa8e153d8da6937a4c74237712c63b3d2d65ac5cd3e3b3129a9ec641e7712c63a3ce2623ef3a791f59663252d6539f25aeb23ce9214b3353cb2a049ea92911dea1b88ef53c65a2d624dd551e749708b12cb7156467d24a4dac38692ed29e0a44cb2cf6022464bd2b6797a2153b5fbb438543678a1585495bccc91a3e5fd3c6ba9e1a4cd472d70525f0198852a3a586b33353c98a9e3223ef325f494653192d149b8cf958a58fa5e2955922697d348f8e197d261a4ad2f9e9458c8a7bce4a17b0b4bc53cee635d1136792f48dda4bed653841c8c2c66641d9559266898d795d34a38b991d261a4be7a554fb5153d40453c1662276a53146ba9ad5266a6d16325150553d3114579dc454de65165e46cdb8291f32d45a6b848fa26a7852bce8a525ae98ac64b51)))
(br 141
(br 156
(k 7 11 0x10547480b4239048c352176961685318ea0a5124a524ef8e95f82dc433ced4d91d488ed3ed0e262e752be422a0a51e4233d3a36d474be6e20b4924d1f2f4e743b848e8e721d167d88f328d721d0635cef20ae73797eb1)
(k 8 16 0x1df332a73b4dca3a5e86d24b5acaa4c943163b312e21371d4edde414b1a4a573d2663bc77ac6d226e36e7b69b893336c9ba7aefb093da48b4cac8394f498292b2a73d808f94bd010d7978ed9dd8499d261a1df1d1de79d264a5ac53be5259889eaf4b1276f98cd149da5e4eca1be467c060a434e1a493b9e9458c865be47095721df33b4be624c64b5d14a6d94f26ea3a476519e5ed261a1dea79654dcec3bcb19da5ed71e7138c90b4bc52c0519989552a7051db199e8db54d0548ca1a9f4792d447c93b4ded6574fa44c2967670d7439e869ba57450cfa292a35d4a62d8421e1677cf5da3b442e76d732cafbbe9e27b1d7d88eb5442af54e2f479d1e4b21))
(br 78
(k 8 16 0x2949597eed24e65a3e91a2c5099632e92384cbc394944ea333196a720293cf40fce19d90e14291bb452a2d33678e1658b15f8b0ab34523f690cf7087d5287d58d469a1ae33e672f47c70c8e930d12f14b1fae89348cb2a168a48ca89973329e0a35cdb80cc4a686bac6ba0ed4cc7d529aa7124e6aac6a2296622053b29b311f2b1a2c64126aba94e21df1340877b5c82c9c67c4d6244d05509493be63251724cca2915f23e5017689ddc46bc04a4cc54a44c7ccc5aa0ded71166b92776a4b451e6739f482a4b315893328b493bcdb25e8294f4ae8a1869af928a6dc05c33902da28935ca625754f494f9528a1041a28fa8525424dae215b92e2a8d16764ec67d1692a519ea4c95da35cf91da37a95316a8ed2ba5272aa51ae2977a36cfba8d144bdf7552ba45b55c321)
(br 69
(br 168
(k 7 12 0x10d4cc86c4c98a8a24ed528699d169a24c39b9c99b3c93b6cfba9be45150d48498a6725a6852c649b8bd8fa9325a9bcc80a623553d2d7458c873be45cbbc6aa6ef390895b84f9202555f2cf106a9966e723e99bcc93b561b3b1ce80879dad4f908f3292cf86a4b2314d51501988733b46ba3cb92626db56423ccef928d721477a96330b28a7094321a9bce53d9393b5163e1b6e1928b5d16624962705)
(br 213
(k 7 13 0x14d2c33d30258a3e8ccdd2b23a89c9479a0b3127680a622e495c34938bf436769bc75da32cef5391d42e9e3bc4da3ef3928a4c75f7452d644cf32cd1e4adaa3b66e415255c89123eb14061b391b68f8db80a0e7793b2dc73c8d4e41d1f28b01b58a5246851030d4dc6ba3c738eed5768cf7d8779f70b11fa9bce4b21)
(br 195
(k 8 15 0x11d4ec8ea4a4067a98e343be6e869378c8f94167a2c4a192a62551378e8b92864a98a148fa329290b98d749ea469d90b6d913a99434f537778f33ee9247d2b1b75923a95be48fd260a4ae025649dc751347d2b48e1a23ef31da77d6491d264a126f924499d8447762b18c9331f30b257051e72398d142dcef8e8f3a69438292b36e76918e73ccfba9931404e11ae799f753328b736c799ec91a7d1e2a6f312289c166e3e52b6a8d55c89140482ac61b39)
(k 8 14 0x3550d294b123a2864a98e944de3a9291d988f4b890586a324767a988ef4c64a5524e5363242e62564f392d745ae3a8c9199e90b53519958f9988ed9291d9b8cf262e7918f924e33e5698c14a99f239ec25ad6270c74739b63ce6323d888eb2c709631f12b82a324ce3a86b9c86af444e0aa1249434f53740495a7b052570d257194c525abd141c3452574d257537c91f54de636c5c9df2b44c50c960a3e4b1385311f2589c3a52a6869aa550dbb88cf3b5622f5c3458e9073ce4739))))
(br 60
(br 168
(k 7 12 0x26cc5a2c850d49446525435daa51e63ee4228b719298986af435dda35e4ad5127289454d93389c1489855479196a8989373329c6bbb4fba28a6d161af92ba47d654168a3e6723e53341662434769f7451f7553564216f5328f212a6db21aed2a695beca6a8eef4164ae1)
(k 8 16 0x3b4b5cccaab1b4d1718ed248ecf447cc45954d23a89dc50250a6325262b29363bd317088eb5c9b23ae1309054c46bbbd01379013e8d727cbd196e153907385312c31943501a78f93bc50a930d41486c05da17b1d4c5f63bc79d25194c64b450a786a323e662414e192d7454df23ce4a1f6f9b085d20abd508d71f6a58090523cb94de623ec5ec7495c046ac14799df2570ce48ea62585f21f49ec7531b8905435c223a3b64a8ca028111d3eec28093398be43e6623b4818e8ef92dc4979338288fda63a92a62e1a288cd1480c346ac947ca5f31ae8989424d8fb4394af91f63ce4a1353d989437120a928f926aca1960276b867399))
(k 8 13 0x1311c489254709f44151e5c8916a8952f61a3d1aa8c8a54f60a355534164a0fab10fb5986d748c9251b705ac87d9474be6f254150d708d526682cc45ec646acf5f2852aa35daa55545189a2d3c97a8efb98847cc47cae33d808ed19e478ef7694f4526653cdcd5829052944addb450e7514d5958d733e663e94f4d24f498696106facd147ccf50d2e34f21a4a98a1c5aaed1f4a78c847b6d0d11f491c2ef3ec3beae1de92ed0db70a2698c164a55))))))
(br 144
(br 78
(br 146
(k 6 9 0x4c5e7471e624e630b2632f131659de7d8db4bd934d11f9387198a26d544424ca6b5e8a35e9e36d2b9394555e26ed)
(br 125
(k 6 8 0x27c75262952baa52ae859298f929a4d144a53e50c9385957978a2a4d6ec514aa1a2698b3c2bf294453e29543858a550e5ecb)
(br 118
(k 8 12 0x1194dd6152539136708db48c349d96d1a72a33d234d10d9d870ced49b68871ae692ba86b86ea85077a4c8719267a6c77c4cd244c3bd26d73e8cf26d229521689871488afb5c859f41c5ae91a6b549d8e2488ef1ae6921691b099594a726553b5d69236c9d9b70b137011b69d97eefa692f4a485e5479b547793b3bce244523511af1b1de85a929390b95a729bdd6ba55ccd94d73a5f3b29ab09aba4e561aa51de859421e689ee4799de6910b6d99e851ae6d953899c293286ae244529133b8ef49ee4799a46b93635dc2852867642c9b2764399ea52872773822b5c86b84108e13bd0234a969345)
(k 8 13 0xdb13e6da94858e2d5254708d2888adced470d28dca51152bbc79a27071ab011925453d7993d1aa1dce752ced4d7c91335477c6c64d46521c2f90d264bbc98a3ef3858ef3862229b434dc7c9e74523ee1143779458091f79cec79cc6d68b2264edae4adce294d78089f0d7296e6932cc9dc4c9dd0dde44d23838e12cd01136e72263249149a86ef27aa6a8a535de534d580b5cde35c35ebad51ae9dd34708e14a54a86844d4b29a2911a6bbc49a8e888db91c1cfb4f27612b431cf4515d9395d988a538676d5216bf798d52ea8c93149ed6a52449d90a52a6c5bc05966154527673276a7d0c9db14bf778166a7a967691be5aea7))))
(br 69
(br 72
(k 7 12 0xcb2cc3b9d4d51e688c94739f6838e7539664db1476a541d53e32536b92a280880d172a40442e8b95a79957d90b3ceba1ced71ae5394c599edda534499ab0b92a946a9b635526ad1de868f333d2a3ce4aa1)
(br 66
(k 8 14 0x12e474d7778d78593b8ca94a2a4a628e76497242cf31f7431f50152a6c43a16a71b66bab442db64759e26d92a11ae8090b50dde838f320e80d1483a03551e70db58f93cd235396123c89c742054b3d43426d7a2054a508ef56d15da11f0b33df654ca111f1192eac95913385e6574f314a23d7aed9d8ed50c9ed7ca1dc4a19df6b09b385db3b8594f3ec52942ed8e8ed39d4f9194f1e73b277494de2375192295da809457c86ad74ed798d51c2f3276f9a992b50c3e68b5314fa2d7ca294b3b8589b294a7ae4a1a56e1889494dc52bb479d5477c34739da24df7459490739ca791d4483a023be3a4ee1a42d0141e9e41d4e29c779c2a5768a2d4df639e4b3f)
(br 54
(k 6 11 0x1f680a6c929134f94e515367d09b3289b3a8f39299227c9b62a243489f408fab90ca6d86d9d6aa6aab46b9da3e4bd4d8fb5c91392a84439ae95)
(k 8 14 0x32a3a9b202a723a41d254d9f4b9136136654957a28a9b62a245e9aa2529b34912950ca384ea4aab44da4a4aa84a792a4f58a295aa316aa928a7b2a4a6aaa51cec514ad5192988d2951db250694f3b49520e76b549eb146baf250d31b58e132df7552a688c947a554b947479a9c9e94d4f5de8092383d3c8ebec2051b4dd4a6a98a2951d4abb485a2325ba865bcc49bbca8c1c4edcf010f339ed6a70e77c86ddcc85d24e77791348e0f4f10b678bd4989f648e142c49c756efb29a3ce172529234967739261f4971f6a727d7a2f5422955aeda28799cf291da79cec769364c5c30b29e4ac447c8f33b67618b3b23cd58589dcf623750f93cc779e73b26f13528f3354fa4ed7298889314d570d46ba79))))
(br 159
(k 8 15 0xc5142d709f5e95a535431308156b84c69134deea2f4709ce8725c9f19ea1a28e721ad73bc859de1dd3d38873349424727670929a2dfc869ab4b42a9435d5a355111de80ced4a4dd42911b6658e777907226ef3e91d44cef1f25bb5c2cd4ae776d3c91a765153ba79434059647448e034f21aed6b8a1c2ddea719e799da57d5342922524a1a5ea9d14a1d355570867d15723ce2698bec293772a2a6c4c738b7a3a5ea6d153179947779534bdf725)
(br 168
(k 8 18 0x44464839a154a4edaaf3085528b750d92ef0793554a50d374890b48c52db49bdddae26c4deea3cd0dae83bc3473354779aa792850aa519e5c4cf3bd4a919d97315a6288552cee2627648a94c521aa18ad9bdd5c217a6a99236d42851aa3be76b994373a44529ae4a5425c4f948c6c36c9f1de94d254a48895a957a5686ddc529509e68aed1b62b5ae809130ec9da8e9327743778a126e86957a2bbc88a52294955d486b5676afb5c52a8ae77690124f071dad732c6161a4eeba4a68aef3ed3c9395d9d8bda2885989451368fa9f3b4c5ce14a8528a4dbe501658bd2550d2869dbe5016b90b14ac92dca1a7ddea71372e64e10aa55368a5162642d4d9891322662a142f4f2a528a89a8491769113cc79d1d4d77c94488f254cc914e4faf467ab5c228b53898952f4ad988b327d72fb)
(br 141
(k 7 13 0x252a51e6a123a50c6b98b6db08d71ce6bceeba48c529431d0ef6bcee7a39c6b8ef428ef48a94a1af48990a33d4aa11ae77ab68aed1da17b3d43452c05076b9294f494c2c6bcedde65d3c2bf1d4a59e25ccfa989797bec739e632cef17a9b8e8ef5c93d14b013bdae32c73d4c2f5aeb30c552bbe761df5d1af4f3ee62a72be79949a98abbb68f25)
(k 8 15 0x7d18aa70bdaabec94bb4aac94528fa48cc55394d1c3557d8b6d246ad35da1f6b9224a192e347d9da3ee4a6d1ae738c577a0220f2923aef3e8f321691d3d79538b712f52b2c4a54acf1c24a54abd292aba3e0fd7ac97d93d3bcadbee4a6e4a72e6dca4cdcb9c80d2449a4428af45e89352a846d97aad76d146b9961d4c5778d5808ef2174f3e8f34ec6ba9a35e7aa4a049caba2967ad51ae8f1930d216778ef27ce14087b2f4ad2850a625aa42cef62d149da8f3776876a9452af4628f99db9ca790d9dbbc5e8ef9d8a540646d71f280b2d4e29a8e92754c80d351d32d148ecdc649454f57a8f2e5f63b43168a2f6a65cc2c2f5e676d1c9ec464b75))))))
(br 156
(br 78
(br 134
(k 6 11 0x12b4bc58b3c51562d70fa3b4754890e1933b19f2b4dc9c82897c156264945a6925244eb132522c4ed938e239d36b90b73e9434647695350e66928fb512c4e21b6711972729b19488e736e02a5)
(k 8 16 0xa4aaecf19ecb27a99b9c6ba544995d4592b2fe66db070bb48b4ce569887b93bbc2b67d95a5e7693f53a7c3be6653acc95a6250e8a4ae9a50d132b71b1e71fae9471c34d5144c69a8ba789123ef316e4db3c70a9ad72c2488cf35e6226dc26112244d45678a6a4dae531c267936528e16ba2e6649c98cf45968f4523e186634d7d9314ec529aa910f248b84a15389148c4adae9b1aea50d5c89632776be4556da556c220ea518b71388228e7594b2d1485aebbc4dcfb1f72bae869514da9f08b8992ba2899a4d1fa6be5c23bc829f477a0e8b13b77997333ed6222c3268a4cdaeef1c25ccac67acca2be543292669d87159897d24aad3c4fa2d332aa71116c51da4a51f4593b99addb6514c5116db034b15172b1129f2cdce4ad9654c62cbdf7011da2269db24bf77c64939275993e4fcdb799da7d8b1162d74c5df25))
(br 72
(k 8 13 0x829bccf20ae741cfb1aa739da9da464153e4acac4adda386660dae13160241d278e88b41e32db0b94fe4a46c73a2ca7828a7809497dacc1e6564ee4e2c442a0a5e57e6d2369dd246da563a51cb123aa3a4ca3a7e4a3253b276ad8cbbc39ce1458d7296a29f8324ca7912a528c932a2e8a3255528445d1449d9353478a2abac9192ae9c48712e53ace361fcf315d8fa77276abe41cf3b4d8e747e4e27e26255aa3bca72cc77a7c64a6d721de8b1ae18c9b36959aed4465c65621ae7150c36ea235d172723b19528f3116db32d430d)
(br 66
(k 8 14 0x31482ae45e9721127d24e8291944992a528d4412f53475195e87726652c15b64a48d916930615ea8ca89269b29dde2a2bd2953e27c45af4a52b5f2e11455d477c74d75e887628734354a3bd722f48717b13136d72e45c8f376a0e35df2a5a88ef0debd26c9497a9f1f2a5709c42f67e8293323d4f0f28da9df227c9baf4b9779f731039d3669136599c46ba257a4a4691966d9cc93b554a0d2db568fb39d8b010772b8e1648e13a8db13322db6e11c2c93d93714eb320292b6cf911665c354a125a891626e7f2912b70cdc45c344da3d3ea1)
(k 8 16 0x4c43b5c2a31c2a71c29f0faa897a21d8a892525760a29eaebe49bc1449bedc21cc6f1f48ca1aed17b2528a59bec37929768fa92d447cb84e219459c6ca4cde6235cfb1f28b1969f2764dd1639e66db1f6b326f4937ac68dba2c3602a51075287d3144354b513889ba966233c6514552b54c580a54ae97130aaaca525a8894a4a9f708a2ca427de67dc94e23bc9f98ae45b6a249d13808db3ee62ad17235df224e0e798d7808f9115551c3051367512ea5378f92e4c232cd7294708f9a2aab33a78e11544997270c149520299a9a5986dc9e6ea5459534a4516532b2e294c3482a7c6b92aef3e8a532c5e94ad7538f97d9371c2f3126aa93eef3ee4aa1))))
(br 78
(br 162
(br 134
(k 7 13 0xa6cac89cbc70c8c5452b49dda2951626d4e48cb799cec4093b99a4a4ad4f22c49ccdc225ee10fa44a9450c4d6e244b129ee129f6193b6c9d88fb85e64ccaea673b7784bc4d276db246b962245debf2c246d43071a8cac70a932349dda414f324e50e5691dac38942ed45840a4c97acaa11f2a8ced1f24e83d26665464acf093dad1653a66116e78089b495e6cb)
(br 140
(k 6 9 0x99a529d86d6155d26295648b15fbbc6b95724d5d1af4f4586ba4c48b9d3b9986ba14a1b9c6bced4ef919e739df07)
(br 146
(k 5 7 0x43b6c4c53e59bccfb25235ee2286a22a3292934f27d6252662ef)
(k 8 14 0x1715849f23eef0e156cabc2e56257918f83859eadcac5bc8ed68b25e958ef5a50225f61ae92bb88e12c52f48e92ed27e77966a70ef4892b52562294efb883b96f2b23edb70889b6ea333095addb649dce4cd961972f1f3279ec04a48a5588f9709131b6a10de77ac44af0a09501cc91fac8a31b677e6692e1249052548385cbbe9e3e4a7bbf62b116e59c046b9857786bd251f6d8f93ee56e130873be489b6cb31ae40dc46d96ea11336d852a4dde3e656e13c86b9148932476ae43b54a71113998a49ceef3e69eb119d36899d3df25bc42a4e92e11928994f41db6524953ee5659a86a3292ca538ef32c91d26662fd4f2467d88da473322cfbb2aae930cf35ecaaba146ba467d99f497c824df28b13e3cc8b7c89377d3c499f25ae9265ccc799dea727e95bee524bccb166d71169994da7b6e0331))))
(br 168
(br 134
(k 7 14 0x35c58d74a719e22db6899972714a39d277694f231ceab92a256ea35eca596d6aecac2cb134985bc4e76384a58f997330ea0fb3b47ccb0768de9338963a5528b18291329499b86ca27699a4cbfaaca4679ae26eb9aca9e51e4f2525248dc22951f17252c8c58c6e763bc9dd9525a78c4dd480d552593d243b4b11629b1161f53338922a59d8cb39e4f19)
(k 8 19 0x12b1dea5155575b65753ee11de5d473b5505256a5ae8ef18af9a692baac9c1df5d5298a2feaab9185779851c54a35daa1dec90e258a5470a662c4799c511d28db32c7cac4e14472aa51079db549b86ac1dae4ad37709074be27650f2448d538b16ba44ca522759829274dcc29732e657592ba9b8f999c4e9a22699b6c6b98a5fbbc9dcaeab2926617eb9a7ab249ca782891b5c7cc9e033d2168da5e22e7625f3b9e95d126fb4cc5fa9e9a32aa53546bb0e61cd7b5a5f651577cd3436ddf559491f1f2a726f3382852b5caeb6c85bee03310715283e676d725713b28f90d795a4eed1dea7a68d73e449cc6ba3e67b1915f24f053ccfb5993f4ad3e4ad271af0523e9892f89a4ef36d849ca49ea87592a659653131e727136a4cc5df25))
(br 152
(k 7 11 0xccca4949673f252598b750d2995bec4fa16314956dc046a9b624ecf1aa94b5e664ec5fb6c4db3ca7a3ef3458d535d4e244a514a851ab657dbe48f98a428492af952543cb32c52af5514a6489b248c365948a5556222963214a88d3c79afc79a6e4aef)
(k 8 17 0xb09732b13b70891acaca2676927761529594ac343bd0d708a5447424149da96c244c779c33b1df4f1c3371de214c5355c33f2763bdc31b1625553770852ab2e19f8e18d9276220277b5c8095fb8c4c4992b6a8db4aeaa51c9ba4c80b9d8ae1cc8d720266513ca9a4939f46bdb47c8ef4350ae120a9fae4c23bd27133348fad71426f4fb1313b77a22a51da50a22b91b6b28ef3e44fa4d4a3cc9dbbd8a4fdaae13cca47784ee0aaacad2f7089532d55938a53847ca563e4d7c9a8c7793bc38ef5b67e3853b8ddcc285de2965635df3331aeb3948e113352c9d1f13376cbc70c6e1b491de3bd364048094f296b96129301938b158482c45733d1f23e485315c232e4e24ccb89c6448929565de315723ecef28495c464e25e4a4fb4092371252b12862725))))
(br 162
(br 72
(k 8 16 0x36c52cbc4ace71431f09339e5691dad1636c8b5a50112b6b96446d426d7688fb6c70cac8fbbc73ace66324b353c146d8bf565de2c5663149d926ef2a6b30c526e9dc6c8b77d846dd650236cb7937b0ab2ef4a8ed1da65ac476dc4e17c90b1e665a9c77a6f4f0e162bee931d1b65393322c97cf4ae94b6514f37916b17c8f94146bcbcaed3603312927d8fb958474a5a4bcc49bed6620464d7d591c279d4c316931d51ddf2507d6d8b2ab30b51d3b27e45c75de116651ae378e7458cb53a9437916b17c93f3be0f190ed4ce762a75149e469795149d3322db65457e3e59614aed1c2a8c6c6bcfc6da2d621df652c41ddde893b59211293aa2db32d422b2ed545730d)
(br 168
(k 7 13 0x1264c5c2c510e6b91313e43a6cd73891326d122243c913251f7290f33170af43bd1920b0d28a0227692bb529355c2434bd0d71ce1a94bb479c94e24a47794e7335512a514a76893708a544ab40c2bd2667dcc53627c7c9de9b8994f4cc1cdde714054a1f7291de26d59c289fb8a9325415c2c924692852d246dbe6523e55986ae436e0a27c46d2376a66cf32e1a3b4c9929851ec7793f4925652a1)
(br 159
(k 7 13 0x315852474314ebf20ad5216afd6494a4a1de7923a5cda503711f63ed3e39cfb5391d3e519628fb648db19e9b29d72525190d5c08bf354f329528bd4655ae11de3859e3859247477ca54a26ce14fa84459da33e1a8cd844d93e899ae5c470ca494a1b8123e86da54b010a77ca324ce0a2b49f1de2cd9ea52e652252fb4965e3ee8f31)
(br 69
(k 8 15 0x13b3cc79cdca4cc5231ce4f93b4ded6a72164a5de83d3c4ee3a918a1958c538652ed21679bec918b9b88fb70a6236d432518a528c51066226ce236cc9508811943ba25c218a69808690d2e11c464a843213681252a11f26292976b853113f01142286c21f3297090b988c980ec4925c4a55847112952c0479a0a91cc4678f95393e4db84408f967a84f22cc70ab45ea9ca1308ef3cd3b1e677c2cb09c3052569ebe6d3870c51ae98af4b94d88ca52e11df3119f01528bd4054e36cbd568cf36c679bca192b80a04779ed431b0d258482a8462b850114b31248a1384ad0817ca945114a4a9a4bd3c8c51f2bd192b32b45ea9ca1308e12847cb24809c2a52f6d375)
(br 186
(k 7 15 0x101284928e17ca3a829246a8a182a3a61089528a56a9316497b691367087ca94262e4c2384bd378fa4744d9848ca1a6f2327da78e12f54e4ad0d475da7d9494c64a790d250931384c92c2988e1a4f2492595cd5e43d91e131726b9bc989f486a3b4f4947ca9cfb3b4f2525011f276d8492cc4c2475614c452942e123a7ca0bc91da92d2ed31b)
(k 8 16 0x39cef35c8f142709366114a679ae6f14a509f4a18e13089f40494a1aef378ef3ed3c2961a32cd77c8e177a9c5e92bb88e236e02435c227d42ed25633cc994a62fb17a2e6e23bdc29894325252284fa18af353850a63297d85eca5da1c2bd92d741a5c22f4e25089b29d253ec7cbb44a503311368ca6271404529dae10f640a84021aa7c97e8114aa1b8470a8531193011de405f25861a14e81a48ef4ad49202f94376e28477b850129331586bbc9248ad2e45c9f636d5ae14045c9936114e5ecc43ea84c24945fca4f94647c9937115b6114b0118a3bcf952936e11665ecc4709dea13c90d594c5126ed1de38dc45c8fb40d846495aa79f676b853120b0123a92a86d31b))))))
(k 8 15 0x3bc9b1b677b8436ea63b5ab2712f4cd3f12aaecadaa404ef8d92b3be6e47b5caea9a3e4ef3eeaab914a7787c9deb9a7ab214e99be46ac1ca7bbdae142d726f2782893a96033d17daa87ddbd1e29f3d23f5d6a94f5763636ca58093782cc4a7a26988fb958f33b4a9bed6642c8f46c4fa16a3cdddf250a79da264c53b4f5258d8ef41e6e262c924ab147c644a84ad2776a94aa24eed29c49cceea1b72724f1f0e776caeba17ef33be4a384d70fa92ac692575272c6330d)))))))))))
(br 99
(br 141
(br 125
(br 97
(br 90
(k 7 9 0x15b1219aa467f29f47136a785f4467e28ef9444fe1f27547aec9184bcb68f012223b547af9459f947224a4aed1e5795f51d655248095f2d28f113fca4938ad24490a52bb1227f262ed9a8a124476a530125351a385dcd6231f)
(br 72
(k 7 11 0xa12734720a91a235114550cf44a9054749fc455a4b5115cbb46795e891364287f4a86f0c69b5c9511572d5688f0df5b20b5123b3d50aeca888d49d424f55e56d3da4a222848f2be5aa70776a8f94151150c043e68e644a8a247ca43399a8aed46231f)
(k 8 12 0x5dd44679db1d15a51c4d9138150861a08c926c44944519c444a86a32917653cc447543252625451f569254a51f5c84498c80a6c7150871234950f947e8298ab48e8635d8634494ea12528eae50b39102a88a71f5721d4a2a0440a255a2243ad2d322652a19e8fcd49ad1525255420e2bd129938cf4dab4948cf47cc648c8f4d8e2a10ea47a9e8fae4f226d271515da54990755d91153a3eb90d298a2233d1f40ab44b91d4d94e0c69b5d89b44a850b2d11f0ab634c66a0e2a14d68a34b3523f753a89b0fead2852a47cb92f45468a9a8ea48d174452aad28a91a4aa13c8cf3b48eaaa8d2b6578cfa7d0c515499488dada3f5f28a5569e33cbb91d450b21)))
(br 137
(k 8 11 0x2d6ce2d4918fa24949929d15e45936c52a6575352229addc82a6b539f9352eeb32eebb9b9052bab592dbbaa69b2528e905b5aa6b323a96aee9ecf1525a939a78f94c9012d57a275921fcb57389723c3f93554aec9aa4a2b6729b125476ca88acd9f4713a62a3e47d3515dc7d3c9acfd9e56c408919ac7c55592828919a95188cfc94a3f4fa995b2831f55c5159f4f4ded6544445369d2a29109b82a3aa92d68eab)
(br 152
(k 8 12 0x9b3bc2e63e4a67f9109da2a5a2bd1d54d9448a5a27491458d2cfd377b1498ece488a3a13b29af943446ee4a6d6514a95045dabb29476a74f172568915a87b0a9afa6d9e49c48ccc94d0c833f856a442d5da9ca6d76e724a4e7064b6ca4b6b61ab5d2f6022ca9d2a42b6cb39678ad9485ea5a9b2725aabc6aa467b1722e779373bc9cc9ebe244bb242aba6d9e2e58149cbb23aa9a7c8c5695226e8ba3f6323a9addc4a95a8728654d3d22524e725a9cabe3fc5c77d5c3e53a48a425489d5aa733f03344477679293fa674f4d876d0c88ccc6493a8328d5eab)
(br 147
(k 7 11 0x11f504aad7cb593d25b414a6c6832be9e9418f8bb27652a3155586524e4afa0d0c2eca7d0cb5acdaa07f96be53258cf950d7a275396488f11ea358d4373d1c738832ce5a4b4bd54859b5473a34c99c8992856b170e720cc914f9692d5496abd438e723496a645db25224e4ef20b3f25a5d92da3d3c769768f4d92951473d44a4d1d7323)
(br 167
(k 8 13 0x64c59a5cbb25b39121678cf8087762976a907ca15562f4a4b3c90976ab549f4b291155e4233c62a5c6aaed4b969ab28f7750d52526729b12e5254519f2d5da9633d52526729113a2850e2d9365051d3d87d11d3db4ea622d5d1367ba187b22cbbaa69b998a2aba4a6720766f0de6ccfa976b25247511cda667b0a254a5b535983e8c51f4f61eca95993da9939a1b3c489921da8d265a64e6867f1975b8b8ef2a43251167d0caf91da9ccca355abc96a524b50510a96ca5664a5a64451d23b77998c92cabbc4496d0686514a1a5a9cca448c1496c76a627329139326527f56e2e414bd0b2be54196929a2a724b539a8b3c96c5e8e1365553a62a14a925a64aee46b9)
(br 162
(k 8 11 0x15f48456d56ef1562850154b3c3fa462ef371a7476792357d6777a1c9a9534d68e51d253f8e751ebe24b474795f77a6c7393741ce7af91e2b473a7aab77937242e7524a3cb45d9675767a449ba7e15ad3a9a864d6664dd355989b50c4cccc4ea0ca3738914e494a6b4326a8eccca99deb59ce8326aa355abc8f89b50d9247490ddc8fd4e6a4fed64e51d10f4123a2869b94b24489654d89b4195151cd4addadce324c8af626eca9cb3c769f26497a87a389b13aef1de83d7c94a0aa3cfe46b9)
(k 8 13 0x146892035517a9519ebb1cf4b19e970e7a592e7907f55943438bb5c862aacfa50d494cd230d2285565ea2536850a1678854f59291142a08d3838b2b3e8e20ca3738d32ce2e4ac50a445da1c95a669b2bd5615ea4b3c9ea66e719e438cf4d93357aac57af642a90fa4589b9677713363488b34dd0e524f945ca4d5d074d9355244d957574ddde28426d9e9719ebb1564893650d0ea952cfe26c4daf444976872651e28455a2ea952d5f2d0855095233d3d27a28dce65a5b6314967e2d2217c8d142c95c8a931464aeca3acacf43848686e72ca94976a10cf0eaa1a3a7b4914283cb5360fe8722ec918f8b8d39bb3c6492d54aad5f39)))))))
(br 131
(br 139
(k 8 13 0xa1474d709329e3a91252a193d49ae424d39578af29250ce52d8e9ae2647f132a725c93a7b4c9493d4b539489ae1ac4a6429693d9cc74378a949d3c62ced5eab1264a56a4f5529089327abd5267252c49a7a852929727aa91272d2524fe7b398e89d1fc8ea533f23dae54d432d6d348c5c8fa2e4c693a794b272c52829ca5b334f6769b2aa53eba26c93428a124d2e2bc50a4c57a9e9da9e7224d6a14f2924e5ac3)
(br 157
(br 150
(k 7 13 0x997c95577aba9b29ec32c664ae4b4aba577062eeca6de662baed0d70aac976a3b6929f194e7029111d769720ab3d986ed1525dacb1d48d848e98f7ca1a4e49ed8cc9aed04324fa35e8ab68c95c8ed30cc9388eda08ae9f2ed1ae61cd4275dad51f255a32c948d44a895d12630d767910253a147c94e9d2d6523bca999a7aa1)
(br 90
(k 6 10 0x285552da2d8c3b193b391ae54ca7db6721c6a25968a1265ece66a28b519ec649c8eda88c324e3e26ca8b0e670d2e2a083ea14a2aeea2584e11c2791da70d46ba266c3136931c2a9aae7329)
(k 8 14 0x2e555141286529ec742053650972bb35c46682a8942ad1c25a5da416668f9199e98a1929e8eda2c1450c3464c66a29123e3261a384a09aa4ab2449abf6332b55948aaaac76c34648ab6baab292c648c66a23849b1362adae26d77291af191766bc368a9d2c2a09352c27c94186a0b45576f25055d19e5c5574599a3e1369328c5d94f4528248c145dc667a1ae48c6448a6a48daf0d12655c16a2a9192998b9388a32bdc2316a21a4bd0decf0e24da4d4215f410eae11c4d3ab470a0a8eb24558e2c518594a0a86ae48e9763e51253a850a28c618deab06576abc4aa9c47df2a1232ad23ab9315223b470ccc8298aa2be4244c94ac646d992546830d2aa48e822e6a2389852cf45708a1aac9350ca53a434af4fc8ede49aa0b5147c4d9c2414ed55ccd5339)))
(br 145
(k 8 14 0x1769e88ccf50a30cf235d52bd2c2a791daad5c9e8a1e058658d726ba848e877a167aaad2470a6a8c8e130e42b5242a093da4aca2aa9ad5ca799f493b96330cb949927384b950d446ba3a2ac48b3c94891679deae4a4f917721066a92d57a4848ea9c5ca7461a4e2e4d25eaee9218b1d23a91186bb49891485291af3320a94cf4618c3afaed434517250470a8ca728299c84709e470aa461ad57a26cb947467945afb0d265151d18630d9e8f252ef30e8ed7d421371d2d456d2767901afb0e93391423c9523b4c919e6494f559331d4883b9eccf1016789176961b2c753653cbb6b8cdb24af99f6335c62acb1d4e5722be6793557d1e9b11e710bb4799f2713650ebe2849b4792167a14afce5872d)
(br 97
(k 8 15 0x2ec82d4c8f9db4119f1d1422d8a1bc8ed24ce22935fb1ca4508a126cada291d356aa25cbb3a8bb4a8bb9a8beaab292be4bc75353c95511b1d1764989b44ca50b212c228d725255a4759224f051b626d2729253352b694a7b1d508bd255352529a9e642544a154c2f5da3855e3e63f412b6769219ec742fb45c0893b2a3f2942ce428438943514e652252a18e9271247cabb6912aa2e0476d4450ce68226c8ca5490d1450cd4938a123d371d3c87113721284afa04b5c74a7965356528e9db4142cb48caa22853f9c91f4e6be1c467ce4a4a72f9a9896c9c50d1482993391c3219a9792bf3758c9aa7b211db2d0a1679719ece63a910ed9c8bd47c9faec70a4e6a4051f11ee124f352028ca5aeda096b2668fbb4769b63ea248c91e8f9359faec8f9194e55e47a4e52b5)
(br 73
(k 8 12 0x27451abca91012455e4d4915cd1457a722e6534f0faa098fa787d15291518b95d853e04631f5371d135c3a6e1435b1229bd1437a6f432534fc792d4a4a0cd6ee4a6d71301bd8d72047638e82ee52b93262e6871da78b915194d3c8f89b6c2159e4e442a7329a78634d44ea73294d9392ee94dac9590106180ca495c16d74513994929b5d3d5e272f92a2276830519e308cf2bd3a5aca448cd6262bca29369c89b96a1453d429125a4caa63aab2725493957835a8c82a329bb1895d753d27335bb85aa6c4d922b91414167220e564d522afa29295043260ab9282afa7941244a0c849eaa4595da2168226d49a7ce63a5748f2bcb52730129e7791ec509d2be824e69e4cb3e2753)
(br 85
(k 8 15 0x4ac40542202a12fddca087f5e9012769220cee5049950a6c47e524895d64953506734f1064a6864d469ca6d609db6876ca68b1f082e3eda3b535a2cfc4163f4fa9b5c9ca6a9493350535a29395069e13dbba5664d05352032926669b5c949062aaa0a1494d74a999d1480d3ed64e48f95d94b5c5ad3a555db452b667d3ea6af1519f870a034128a9093350d3b29123356784166f411455450a38551ae92f2912335b59293142454257b3ea7130bba0a9e5389b2bc316d653db676d1453ce4324fa20d372d428a14e4b5cb52228c9ed0467d3c76a65531d)
(k 8 13 0xa34745a939a1a32286a3291768fcd42656a47d52e11296b92d8992d2163a7d2a624f1f9a89ea9e3a911da24f3554e3e436a213b059e83f1478f14e6f28a9c8a3a7d7e52b90a92544adf4de4aed6244999a91d2445ca4e235358eb4d4e1f45cd4c96c4c0df395c8634892d3eb4d1e29d53458a12022f4a78e9f494a3a4144aeef292ef1d54cde5166aaf20a76846abe6a2be3a91518a924499916b95d97758d33227831ed6b26753116387064d6d64e535a996c2e9022466ad31418e94329d7228cd393d7ca9a3a476864d5a6415411db1d5192d89d2d36cf)))))))
(br 128
(br 137
(k 8 12 0x97cb453d433910a4eb1413a5323aafa7ac25155b4325e4bd2120a9d2a691558bd5795b51096c769e2f6664b447895285567d10a4ad423e4a13089ba84de8731224c877c97aafa0870a5f414b5314caa44fcde4a53227414287a0aa44cab5b64a5416192906b6dcfc88a531f085276833755939122990de28557265523856a870fa2655edb2429c9295556ac320a95a222be528eaae8ed315228c50a3d8615347439052bc88a3b3f559454e65ed7)
(br 139
(k 7 10 0x29f310a18e87f61c84a79634cc62c863a2be62a92ca23ca757a6261ce4579562ad424c5411aaa5da4a0ada30c7d948992fd4f98d756a53caf1423b6da9b34e4221c992fa50af55215e9d2a43e90a1f552bd14fae8699ea8672d7)
(k 8 14 0x31451942e1126265a64ccc93f8c9a1abc50b5c508c0a868a286aa628a14a89928c9ba8470c745eb5ca895a47542af42820576a12b4f32d1022a2d55095a6288915ea13c8a12b50b21146508956b8569e586254ad10aa157ce48fa5e53c8323d7651496a5eab23e388ff511c3436b84cc7c9495d4a539a3d3d3111e18539a28452650a4cd2ae10690c6994287da58939c9fc3f9263d9314c9c494a234357a749893235c82a7288a5eaf25f314e855b5c99abc3aa0ac3286a7c7542515435692f14f1d62a44a0a72594a7d04a7ce50a3b53329e2651e9fd068a20c8f4a8b6d0482a5e1ec9350e834f2664cceda38f9978991129315733a0d155e2ab231332f1854292aaa8993b68b416b8a72675526f410d3a7893538ab99a834510ea28bdaac8453a5e54d75594a1d1443d54c52569f2d8e89112b1d165a2d0662a9)))
(br 130
(br 84
(k 8 12 0x1945da733d083b494fa29379ccac70a7211f45568939591f24d22af23e4ad4fae92b2674f9c9531ecf914341a2ae4a3895d063e2ed399e891a8c9c62949a28c59cc744ee7a3852b4ee8224c49cf4a0c9c8fa833bae8bb24c49ccc5d9277923e49a669d1433d05fa0bb68a19ee126691126a10a39bd06724cd395149bc9ca0ceea2e709b2acc547e824c8a31c257a4e6650430de4509194987d5dd94a0932c529e4aeba92a8a9ca749ba7224632a795b516d8910deaf47cc510e55a75a713)
(br 156
(k 7 11 0x2bca112653ae48c9c238aa249d427926e19d5e28493caca7cdd729d14e385273166e2844eafc8fa793395a444292248d3a324769a69d24ea78bb5c578cf489475453a1fc9d6b89115e94a74c569c4c26a9b28d72568c30ba93508ab2b426d26b9176a142893a27411727124ea11762ed26e14e8bb10e76ab44dae4899c29d31522e7)
(k 8 12 0x1c269cf44895e2773d13f958f99bd05c24953d93b6c2ed33a092b9e8cb28e4e4dd1f9db9c33d337092b62a4e47da635e3232d7b948e792c4c234716b841aac8faedc2106e17385535ca0b842edb67d89846cdc999774926f3523e6b8d74ee9f3d14e679336498b191116dc4c9b97e2b6269db9d235124e3f899708d7324ada88bb5092734e260fabb2563eb3c4aa4ced738bb23e9599ca7a4c6b9fcd32566a97f2723e939364ad5e49d72e71b6738dba893369c4d3a4cc6792669d94ed1c28ccf4509a693a743f8934296b5d92e53e4f5113a4d89ba89dae72ca69933a8c4d2345)))
(br 134
(br 119
(k 8 15 0x872728ea4c59470d4676b32461ad832a2c1aae4e69e93126a79d849d1449ce65e9b14591a8ca0a6a515398e89b32e6b60cb1a72276aa93132a79daac505522b6a9a289d6495156eaa504a0a9f5b0fb519cb3c24e5e28c26e7693bc9212c2a0d17064ec2e5524bd3acfb2870d05351361db4f498a144d563857b3ba8873d0490c74509272fadaec9a855c4e8235d4597939152a294b1f2af9c8a8a228946522ab2e649aee771f23ab28799a89b2ec709ec5ea3a3254f5ca4e5e2ec2e5365d8b9106a92192f2ef2623a70d7cbf59a4c8e9c259d5f23b4f4d9ec5d94f4daaecf9d94119e850b949aa64733)
(k 8 12 0x28f134dc5cd0c245124e8b530d271f2862e6a24fccbad8c38faec4eb4c504b529f398f8b5514a296a9cd3e6653d4509150ce42863eb52ca9da384ee3eb5122a2ae43aa4ea2a76a2db1750ab42d15395e9320ea915c8aea42691356bdb48fa4e9124e53d144cae56a53cbb35c4891aaf11a52d39a792f95ae4b4a73274e8b515e26d531d139489234d6a3270b99c939ae89ba8cec328a93b8c395ac212557d6d2b26b434dd15ce4d4b98d5c08afb88dbb0ce62eed))
(br 139
(k 4 6 0x2fcad898bb529a1a6c49a76cb)
(br 137
(k 8 13 0x2747f10eb3165a7a6c54a8c438b73b17a4dcbca794f47ea62ab9b2ab739d9392d448d4494d165e9318a9c94f116bbad95da8897ce52110656a76524954115148cd63eab0a92b546264c34d956244ab15b1f3f8c32ac5aca455a4a15291aec7d1226a88aaca38ea9b628c5284a3a434515e50ce450a441d6724a68e47d22b50e1a3a3a185064d522a94992951c9112739253454953ae72ae66e6a2a49d2db39ae89ca4acf2728ca9ec5b291d504aecd4a1d54a0a9e97d16662ed21514b3a4f39948a123c33a4c568672b51f8723ee7132568fe9fa5e2ed1e830935aa5c9998b37a3939176b53149c89155cd45a95a4d553551066497745a8b6ca295baa85cc8448a428eaa68e56d47122a8aa67215347157396291d18739099a3ad6521b637ce53ad3)
(k 7 11 0x9313ac910a276934daecad262264e15a8934e945215276495a91106106879392d618a926aad578a929cad1da4d63eb548b6c5d97a26cad9689b10aad488af4ed3a26caec9d522ec9d3268ae724249c98a3e99d75555a9199691f11f48c9ca1a76b923ec3a891d2635d2431f12253eba5ad9426e7624c97ae4afa7d45de2871d13a47d435ac9c1775d5acc5cf11))))))))
(br 144
(br 131
(br 137
(br 168
(k 6 10 0x2e4911865ad41b68cf48d5499a834d2835d26a4ccbbd3d6f49929508f957dcc91ad64a68a4fe9b5718667929505932d)
(br 153
(k 7 9 0x8f2b74f2de2453f1aa46abd565fd3f126af23d371716a5dd4f809114fd775d97745d26c32aa2bd11a08912a66a66d2b25abb22296aad4ba6b3c2bacf1deb74d8c7adca5b3d26274cf2529adbcb6a6a326e6af558ef5bcaab3d876b)
(k 8 14 0x2b45794d96c5c5095e50e5ac3137a9896d3cc38e8c318645d554d918aecdd3915f3f8b96f24c2a8fe54e7ebd1532d22e61abe6b0127e5ad539a8bd53e460bd9acfe2e504c796352e82af1393c91d57af48ba832d6788b52c5cd5c506ae851ab2d13e27c753e8614d89f5caf47ca2eaf6289ab0d5d0cf9aa4625e3b4f246ab92d9fd05775b14269955516c62ac89142bb14293458b79733551467912955789ab0e2f68a25e5a1ad5ec31369ac5c5c8bb2e68a5152a28d8a7d12a628af25d2648d768b3c8c515a27ca12b516b193957d54c3ac75d16ba18d5a0cb4578de2f4fa2bcbb61d150a50470d54abd748bcb4354fa2dd17454e90124c6dade7f1c28f1369c98f5d8bb56d3c3493949abc6d97650ce1ab88b93a7d6b29)))
(br 125
(k 8 12 0x9ea14aea5a9516e44ad45457650cbd67d5430e9a30ca8b6e6a4d45eb6c9ab265223ca4d7c4ea7e47270a0dd50a2f52a4dcc0d0eaa2bd8a30c4da145e86942a9c48aec2455ec59e9432e4c326a9112253cf45797ac510a96aeeb62f430a5a951126792a62a16531d176ae8bba68b8b3cbb9a8c92764e26c5eb1467ca467ab6bb8e92d26b1f2c69f96b8f9359e927ad9554d6a2bb12a9a8bd42b3d8619227e3e891fcc4891ae8d35693561b3c7ca2e9d57d3c5d96336c8fb3c61be65217467abca6a532d0a955d5c5cd263a252b910a5cb0d0253c5da6ac324648e7a9b2528f98ab914367abd7b45)
(br 149
(k 8 13 0x1c3290c5709a649d761566bca6ba8b28a44a3e6791d2ad762bd8a33c708afa2aac8eaed0a23e6055e25692e149c70d153a3846f1f553411ae27e4e2ad1f156c51361ec3d55a75c2b50cf2eeab708aeaacd794ccc60ccf12b81708c1abd3325f1f18394aecaa834c456a8917a5c8f25455f428b948b3ca6a5f01b1955142953024b8955d9e49114367a163a2b680c7488d064e3bd1f1c28fa242df3abb19db7981b5b3c5ba3a97c068ac3)
(br 145
(br 97
(k 8 13 0x2b45d89333c67aeeea750755088d22d7a224bb56d54508ab0fa8ea86ae24e8b5ecd45c95a22d3d5ed142ed7a23a8b50a5428d4227c30a6d26325334489f22c56a6d9e33cdb2de939eca49729b5386927c4d542b70a13a9724452a9b4644a9c5767911e254e223c954d8758095b11ebb2af014487b4e44f8614da32bb49ad44b43acf54e284ad678b52b60227c3b91e9b142715da44aaa5a26d2d9989b4667a15b294489b2d5262521a51e56d3e97a6c27d7a1a52a715d8ab136bd136ad45c4da559e85)
(k 8 13 0xa4a9c4eab456b4c218a1c49024455abb17a50a8c0eed5a494d888bb50a44c4ae640936314b72d53a54899a45396989b266b8a443090ac92e7395593d27b4f2e7412e6215033351b845e8e126c56d767da78912f2a798a205775b0f2429893e8a148c042f50250891a4cf54e58c629775b1373da0c745596a15a9b0e6ab949010de96a767a2acb51aa7d5d8b9cbc55d3e66d728221440cf4b1ca54e2153a4758a475396994510aa2cf49d24c9cb154618a811f29f2e6c933d76b9))
(br 153
(k 7 13 0x4bcf9222b72d6535714889aa4e7227441ae69355c57d26aae135c5ba9633c9a9aeab97935a9d3c4989495170a4d0122ea71f22d5c24d64e4d69e7b12628d9e8bad955192aa92980c9c7c96e4b65e3e52f3d89345d8ed653c88942d3163b58cfada0c9494e974d8a72225dca733e6a4b55b97d3d56c30412459e4fd292db2f29a9a91145c9c55a6e4465f4f6185ecbdae0eac333d72bb)
(br 97
(br 169
(k 7 10 0x354752029526a8eab4b90ea6a93545d5a5c9e433d424d55a5ca443e602b5097dbc93948a78f9454be02db28a5a9260e76b5398127e4fa9e7a4d54529c938f9552e6a4aae7923ea7b4c1bd42a7a3e8b5460261c5f63b8147ca2d24c5d5d9f43)
(k 8 15 0x12f49c5396e18513290914d54e5dcf44d69e4d64e2268b1f28a22ea13c9230112e24d7a4695a23aa10e2d5aa84bb5494a5ebd2e4ada288ea84554aa57a7ebd2e4baa8aad9a841926a10fabd1428d2b4ea1c2af1565da844595ebd2b52a2b48091ad515f5ae3a97d149696b2ee9e4a68b35171b08c0a8446af6aa285aa2e4e19a9d4475761d551406c24a51196a54f25f56b146a2a245ca4c8ea5e255553554513f4f94945a8aec232bd5391d53c9f3bd773d2eaa2c7c509722ed27c19634bed22046fa7b3d0a45d3511123b355094f4d55a26d72cf23a979356792d9e885a8aec8ba5e4f66b1f0ea5392a3e53556c052227c45c7c656223e63e8914f9489e9a4b98889fd3e6abb1aa8bc056b43))
(br 105
(k 7 11 0x1353849fa5f1d2d72728a8e91da78db15ee18b92997854b8453c74b5d148fad74f678e110150c74d7558e123a55ab6af23ab95bd0ca098a4463e47ea247c1d5b628556a72d49caaa6bc5e7a35ca7a2f1d80d2c94949aa89ed54aaa4539709ae4a55b0c3418e95d25e55a9c6aad541a282b6b6af1af1f2b6a2d269f53)
(k 8 14 0x11f28aabca4a797a326af3d2e2aad4429c8b4d8613e9554f5231d2aa8e92f4892f2fd372726aa291728e022d461948ad1bd4145c4ead67a2838ba8b5c4186bd3d458f91d534a7d1535948a0a049ad74a2ab67a5c545a8ae44a56a4a51f4f682a79354f62e4f49b97b5729f1f23e97d25c227f6350c932c6c1a9ca1daca198a2ee7f411355192fb1d3e3a475752728eb14b51ae5ce9f352c6a1a6f455c8a6d0ca6d8c9aa9ea393d6cab9458f89d2d67a47ea2314ae9439ad3c8fd157220d412864d4fa22d23012c650e7f3d13f8b93fa0963a7d6e3a1530129f1f5445262f3d6b8a8d8cb5a834323ea393d2cc593dc0873a29394deee526c6287874fe9e554556529b26a919391f13ab527f412525be3f4f6b9292c64f55bbc929b5a9c9e99f4115656d2e56d3e3a272c52e6b518a56cd49493a2458a67d157353))))))))
(br 125
(br 139
(br 143
(k 7 10 0x9c9224e53532dcccba6a8926a5aab4698ababe8915d9aab6c6c318a27264abc5eb0d1230e7a5b4b926a9156cec398c929a7a4d4b556cc49c9923990e2bb1313ed3578c5153314889512e57cb7b1aaf356189ccd5734f)
(br 148
(k 7 12 0xbd0af5094f5e855576da53cfa5ccd4aa94256a545095e5e8ad5c857ab4bdaa89b628a12b52a7923a4b55a475925c8bd2b4b9aa92a1569b2bc8e9f419d36b962a144a8ea2db5513ec5192958984fa5457d564e9d0e620c62a6e26106896185e9543a95a699394f3e972b5)
(k 8 14 0xa994947aae9b2a498a7657adca794f4d922c5292a19435253652ca193e9c9926155aafa798316a92a6e6227cad13e56abc98a4a9b262a7a464e15e912eac910aad27696a6a5850a53d2aa98ebb49c9614c63a50c98a4eed262bd326ba26c62c749baf442b26aa254bd3169a2f4c317a5babc5ea84cb152b68b548e8461d4b5794f508bd65e0cb68f2548a148de66b0116e9a935c29352a5124d6c2534a5cd69e4c45cd57508b757997358093f47498a4e9116e26aad46859cd552af768915cc9da4f6113e2a63a48d3c5e95e48a258b5b0af57ca1b25da286af284fe524c314eafad95b26c91286769a6a9abc5e99ec3a789109dcdae2c99d8bd15a2a7012b6cf29eea852964b8cf29d533517a54d5444922c58e89ca1442d545e953352725ead6633d)))
(br 136
(k 8 14 0x3bd3f24a4a8914f9755acdc6792a5ac8ccd957c2975b7c7c3167e4dd232ef3f122c527ebba88a9cfe3e2976747c6dcde5247c9fb3e67132be2b4c92e46194e91b793d546ae1929593e2dd5a48abc66ec6224b7b7b0cb98f892a96af12253b0cb99b8a6e0439a969126ab99fcec21686738ef3166e1368908db0a44ad769373146495aef9e8c518b3799c74629764a51f438cf2ed2250d2915b3309167ced3618a9e8ad99a6c99a7a62a463a2b4aa96a56dbc48a3a33d5556a142a955569df4b2562559e8fd755e24494cd4b199233eaabaa143251d3c90a1852295176948918fad586287553146793b330754e9375750a5aca43a93f52c97679769a8e73e4bd96935aed4462c7d734f)
(br 137
(br 148
(k 7 15 0x694bd0ab6d2da7d2e440d542a889649725e92756d145e86956a543e92d5697a64972154452e4c911f2aab4bda28bdaa889554ea19ead2f444b252a234a326d8a7915a578a1af6aa2ec3bd12c923ebd2fa5eab68a204bd4a8db33d8a851b626caf4a8892358a26caf11ab9aa86d9a473a0473b268a9d16e5589d4f8892ec9d3491f3a97ab5)
(k 8 14 0x63d6b32cb1a9669e3e66ea22878f18b7129f7799b9c548b8d6cc1d3e3e47e664b59e47c8d62b6c92a3e286cfa2aaa275515a8e7272db23f6b628b5c7c99b9c4fe3edb9ad349b93fb7a3ead8c5a88cf15d8fd8d4b9ad4c99aa2a991f27dce4d4e74cdb7412724f9923e53a5c4f926aa2b244fefe9f29a9ace59e52d712db3962cec585459baae2a6cf19e5dcde9e0dea7b3cbb316de3bc549de4ec9767d3c6dcde6633c4b53b67d3eb71d1ce39d37a78f99f94f2f4a788da699250d7b6f6796f0feb7b145e992bb17acfa88cf49eb723))
(k 8 14 0x2c6e717a4fa6c549662a5224d89b5b8e74fcd43266a1fe7aaa8ed4894f10b3d2af35555372326a0ee548ab56cd52217a93c8c4fcd5373127aaa8b7314955569e49d434ae8a25545a6864d74aec7d370ed4a4e75b93f270e7939779bd1493a3f319aabc0353ecd48f9d5420af8fa4f355557a224a15684daf434ab52a23e9508f9566a3a92aad12934902154693aa84f22be1563f350559d66aa14885ce8a306a9be4b1b9e3e3b4f99bcd4b689f3e68a4dcfb290fe93c8d6ac32deb1854d5c42d7e56244226beaf998a12a45495acf12f3315255d9f2ba785eaa4a2a84508891ac96914c52555257d0a87142296a13cb0c549552a512a793eaf18aba89550a466e0fe872f42b57b2317a4d89b284f254adc5092a2bca2a84f24d522c30f257a7e4f1d))))
(br 128
(br 139
(k 8 12 0x29f3550d561273929f352d6a1d2d3713226a19438ea62cb0a7cd54d898a1a6e6323286287355ab0c4f848b54559a55e3563e1529b186ad22542d3196a58cb152a5a6e862ab332ab631374324eb61274b1364d696adabe9e2b65ce9f35246604916a935bbd349a94353daabbd745493a48d562626caf26aad27a32d5e9d1aa56a46622842bd433511223f35569e457a4586db0615093949d3a2ad222873d29250dd4ea23b752eb5d1962f52329edbba95fc2cf50a2665ed746597b3d5a889d751d4a94f58ca59531d26654d7cd318665c9c32f762bd124a4c9b992f5f94ba7db6aa12fb9a3ea125461942b51429111d5eaa66ad7)
(br 137
(k 8 13 0x17b291564dcd455a3e3144acd6ba8b13622d7a3c922c314617acb1269b1358faacfa2dc2babd1632479245874f10e559aa5ea522ac4db544daf427d36759aad48e955a395552c17e9e59d5eab9a88fcd4b0d3e9b332ae2268e33c731cf6f26f5717623ce64895f3f2ea6a929a28e71e4a697aa92466a7da793526f5d1539fa3e23e6f4f459615ac62d3529136a8d1c8f9839f8afa3cd6662bcad1351d5424cd5a7924586db2faaa933a68a1536462bca112a488a3dcd4265a3ed548c4dd428fa5adb9a845a8467a546192a53d45569e499a7457ad6522af472af4f8eb4c28491618d528f35ae96ad7)
(k 7 11 0xa3135549f43e90a45a6c54a4427cb5489431774f176b54dcc45191d29e48cd4955092b53d6ac326ea19312fe9e95a663b5335196608b5ea6c910b591a1d9623c47d3c4dd0d2b61c9c28c4a9539aa849a953a1ad5871f)))
(br 134
(k 8 12 0xb530c48b2c4d9973b176419872b1874b1871f1468e92215453e4f474d89b23d87231112c6a5a7f2f112a7c9c76a3ed3a1861de49fca469d6c26ccf29d8633c5ab0d772715e538b544a3230cab698c94a5771f9d89b1739db0c2de771f23a38576172932dd6621476ad5872f99888d1c4459e5dd04a3976738bb70ceca0a66285771d126554f24750a5553b29898c92c66ba8eb527447526a91864d947558d5284b945b3c3252a29e9daaca45a93a96a922de2e50ab328c8eaa52630cc950ccc4ea9630c8f1ed439d83bb0d4251ca3a8b4f12251a6cbfa494796a9e46ef)
(br 139
(k 6 10 0x4dcab1271f13655ca4555434dd673313e44d26cb25aaac8c49b0c4d89b628a12766613eaf94b4c489234e839a4f753a89d1724ee144e8cb9ea5a8edd50a34d132764a4f491927334a6aad7)
(br 137
(br 105
(k 5 7 0x244b90c3a396153e66a114727e762ad5ec50b550ca427d6a1d69a2464a27e8a9d)
(br 107
(k 5 8 0x1472b454d44508a8d1caf49cccb98fe5cc774993544c7c5097a3cca49da9aa2a4a9d)
(k 8 13 0x13b28224d3b62847d5d774727e939416794724d8b5b13eaa99e4453b5dd44282cf0d2bb2767e23c97a3a4e9bccc2849d2be8e28b57939355566f292aea98895cd531934f2ff519a883224b7aaca8ade9fdce9a2b65f6ae832fb87113371769cdcebb1f2764d89b27461cec24cce3c9454e89b57b168e20ca90decfa8897146cf0abb799e4d45aaae9e930aba6a766626aa1142790abaaa8a85089338c53a93eb52baa2a76525355d0c529dcc3f9dcb19711fe9a1f45aa46ba8926ab1abb4f8fb9c9d94b3143373f6196e16d5749aee8e4753b2ee9daec4eee6c5ad8ab95d9daec5db16a22bc5da9aa10cf5d8e7458cf4da4c5059e5cd273b998c92744995677276a39639aabb73125156b5a6a6a5f6ba8916aad8f8a7a144d91657a84a8ae442ab462a7652ef)))
(k 6 9 0x61a5e2d63f3b12f9dccc29e77230c351533938c58f9754d54591b9c939a635d37143569771f23b2f9d93d2764629ec328647e672717243c8dcf11)))))))
(br 147
(br 125
(br 131
(k 8 11 0x2a29113e4ed0456a5627d77451867c8ada28b73e5525acd49e8dba694955ebe30cc99d8912bc5da860b3926a9e8a6b0d761874d4ec3d9329de049da049c93f412b24c97f2be9a9dd45db2d1da5d88fa44a1ad91f4b5522ecc564457d8541a286493e9123ea19cc74c0ac22e6a248d421c4b928aa13c8a10bb509e67254471176a118a50ce42858627ea3454290529250a6c4fabd3a26cb9186611c5611864fa856b29)
(br 139
(k 8 13 0x85106911428910aa0922c509b409412850a584a13c93d48a9c2dcaf80a7a216629289b2935531459a56523b45b9432996a74809f2245da4153d203351f3312b325ae8a489548bb4c54f65aa915d1220ea9b96bb448a745ea9e622b2a4949b0abb019a969574579fc61d6d2d9ea4a2b44497f98ac2405435d94ad4bc959b78f9c08b53566226c73a1c578fe53a7c57942b730e022d45b9870120aa0b144b53656a9e8e274c5152ed09d988e7809427f9e85aabc4d603611435553b410ad6aa6a29d6a4aa865339)
(br 137
(k 8 13 0x9f28e9d1474e9235dd14a296d605410fb51a685bb145baee0b391222d4fe5058a24577351f28f88fbe53b3116a13b5d0e74eadcc3a09391f2a0d7482cfe8e4fe4660c8715e2f5ce4e5aa91ad460d86911ce4f97aa99ac049aa472d192534fe2249b628aed1d414e85ea6b475dc945d91247d510ea829aa4aa84aea1672314c336cd518a6d9e4919b6859682be72a28e7a8cd461a8b671062bc83438c54fd756a1cf452a2ef23e91d9c4056e39d3f5d25a3e9364b57227cc957b6d3b29)
(k 8 11 0x27c539771f1169fc8c9891d508ed2ed0b3918a56e3a2864615aed4f68a1fc852845093f2514e64c7ea2912561ed221ed5e58d0e283691db391db519293d515398e9314e646a92ba4a541a289fa8969143391235192850ce54591a7455e721cc94a8c830879aa449692228d6f6b2823b53e4892920d0f5f25215b393c9292faa2cd56a2be5a8b5b55424ccd522c316b58d0615a9d5189f48828e727924494a72b561d1e3e1d45eab44aa84569e45ea1461a442dcf2428a12cc8748d147ca921ce4fa1c76a665a10ee720ab7a2aa63b01))))
(br 131
(br 137
(k 8 14 0x48ca889695e6bad92d4e5162d656c309161a8c4b6465b9234fa6c1aeb61876b459234d95b1427921461869459b64dad5132912b578b92eabd2a6af15e859c9112564dabd220dea12bd5226caaa0295b0c4da563c90a549229996b3c5b99e13f296d9535184badd369d12227db625a48b6d164b49f4d8cf51b14949511023a9f59e25a23d424fd2e6925245a8a8120a756189b0fa61cb4618cf3ea856e25c6b29a1a652b526a2744ba86527d12991a2d3ebb)
(br 93
(br 149
(k 6 8 0x28c41a66cf0cf9693ec30ae4dd3e30d9e5bdac3d8836d96e4f88361ddc33d364050547586505475f15f619114750647e863b5473b)
(br 153
(k 6 9 0x1112dca91861ed5223ec333e8b750a19c923222b52a6c633c82b0eea7911f9d8a1918a16796e8b0a12767b1427561891648911d59e4456f511aa204756796e9d)
(br 157
(k 7 12 0x2d4a1a6e912ba9ca5b4120a30e224b545a08cf51523792c2284f2567023032dae8b193b4125ea19c93f2768b2923227cb99688316aa2945c09a49bac69fa1522187392a461ad496a0491b092925b4525b3913e7d19e4fa2c4fa9c91ad5435b1724b52230ec2274b5a092950cf4a2a7227cc3b9975a1c7c77a5e25a86b0c86b3cea26ead2bed52aacf324f65ac9b2e41aee6416be9bb0d3e27c91a6d6f51)
(k 8 14 0x27ebe27d2e9bb0c1fd076328ca08911cc4899e83b189151d2c50a8a1434d33c18d4e754892f6b888b3c8ea8b4d13f295c8188f29f3bc4459e77897cb75e830814f92941dcc8f8db4f8bd2a23f27e5e971114fcdd87430f94d92227c63539895cc9aa04fa27c4f96e9b13eb945850e643ae044d5494799e1cd3e790ea910e285618751225b93e27d872d5a861ca45abe50d186aacd42e61b1112d4fd5c4fa6aa10a1c495ab995f2458749a885093af917b0d4d42865349a28a4bb457ece9a901a499e08e8b0e2734f94997b0cb3d067323))))
(br 97
(br 90
(k 7 12 0x2549f2d2aa82ba569b11222708e25cd441a52a1c50a4b4eb4114348e9aaf8af11e6f2469b9ee763aa444d91f4bc8b5eca9d6c9b9989b56e462bb6b25b5b26e861c511506570125a1a6223e519a08c0cb42ad4426cd3392a3451f6524cd110df234ae0250cdb2675b09988cac56cee3e89)
(k 8 12 0x10553476d553d2222be03351db0d12b192022029aabca75091f5e54d4dd5a4d5722531d2b49f25256a244895b4ee3a95b3c8ebb50b4512a5255a4ed720eaa75857a33c8e84580cd49494e9514e809d5422b41bd4256972cf1457086f5c846ced42a7428ed29c538ea22e02a11dab920a349f2ad48ce45094195945444aac7453cbc4ad06862b45ea244d972cf0f64da9e464e5833b450aa2cf142889da444a1a8a7aa79d8ed145948a7a6d0c76a222853553cec88cac2f5122b49b6789b53c8cf22764f5425cb3c76a9c9ac0495c7d225ad3b4ac4a55a893b43e6862547b9d99991a9d0b2d))
(br 81
(k 7 13 0x18b0de9ad6c88d2d2b13ab709d70877488851dea24b4fa13f5d45876ae5321ec9b2447d19e5f142476869d9bc9cc7caf8ed37cfd4e4d494a3b5b23a94d0c9ca8b53a791f1524ca14a2cb44e57250e524ae5a9da0b6caa8c94d9726b94f3b5225255256d1917aed27650ccd419c8a73143da3a4fbb48eadf4f1366bd065a23aa7102a8bb48ed3c569af3317a9ad068b23)
(br 105
(k 7 12 0x62ca2a735b5ac20536446d743116aa939555373323a80d2c359164dcac2e4810de41a447d538914e5162452e29d3d23a9cca536db1395389925a46a9ca12b51624539102db1ed37232922bed625acf4d899205112ab496d9494ce972f16a4ea924051d3e89d5c84eccc80d0c80d6c4ed2ca9cad5eb7)
(k 8 12 0x9d29c8f8edc994d4fef63b4e75b16a4ea5aa8d2c76922678974ecac5f8aaa9e9633d4fad93b52d29276abb1423b3ce6273a525b3d2b69d276a714f292a24ea72cf41d8c9ea524f5292b69e4a682444b0a832d5a9414f4ad2524eb5c86d568a3b4ad5067213e64a721da3faae7c4f9924a6ab8941429d3648ab6a32323e8c9694656a47c82d051916aa0ca6ba4a4e11aeaab328b2529d11dc0dd46baab3fa28a4bb49dd6ccca7f299c84eb5cc9276a4d8d2b282a4ce6a35317227d4e22d4f3786fd78912757e14f294b89d244b99b89ca9c1ed4e1ef5e6f23e489394a69222eaebf16e4d8bf29cf645d2c67cdca614ed515a4ba14709375523a9cd14c613627d179f16f96aa38920433e5a4a6a2ad9195d5253b2f4b7a8b2d15a53a8acf2728ccf453955a8a725568b291724891da2c7d0743))))))
(br 137
(br 128
(k 8 13 0x21c8f2bc44a2c1ad6a7928a254995acb45086356a444590e3ba56b3097274995a89908f98cfa9d5b89959896d045ecd552cb12a1ac7dad8c3a59962bcad45a8ca0a8eb495b1feba26a7916a8b17aaf9c9354e491a89555753a5744393f35549295055d4ac568bd5a95248cd65a4bc4fc14cf16a41ca45a9528715e3f98a99a2a6c47d9653e5627e96458cf2df2b22c67a6d4b2c21c2b5ae8cf9c8e1968f73a13a8b95b3919f2d348cf45c82a6b2b52c91a2c9b4a896cd461ca4949799cd1d23ad8f9132a786fa0b3c7ca0a94b0c52df23566a5ae5347a2b4c2ee5e8b8a1265392441d5432d618751ac61a253ed7)
(k 8 13 0x4db9c98b14bb09b579768513109f73a159e5dd145798aa28cf316a2912566989f2bcbb6d9ae33c1fdb6235cf330fa50ca6722bc4f95adb166e735ea22825db6c94aa2e7a2a7430aa28f976136e76291f23e65b6c65b9d3aa91460d644a8c4eaceb630e962cc91459392755113b291163a906c54d91f23f5d5a44195a51d295aa748296a4d6d2a9252738ad4de3e276ae47d3757ce44e87f8f891276222455e6150dabd444f93a274bb508cf57aaf456d8a893f6312299a522bd8b470c526d5e2b6cf27543396988915e9d13937aedaef904da846190abb9c8851fc9caee8a1bc8748d3a26cad2ed5230c61d2c61947a5d6c9ca2c5493230e6694a6c37a22272a161aedf20eacf0af61a244da749989125a7561aee1aef))
(br 139
(k 7 11 0x2bd524ea73011f32316a4ea0b332eaaea724fd522870186841a760acb28650d2b80b0c5a89cad5224f44ced2a9266a79973982b6c659a627c9949496b0c53a76b37c834e7a9ca760a54cb330cb1da4699875d1964f96a9d196a914365ce602d7)
(br 119
(k 8 12 0x13d1a745176a914221d3a4ecbb5492fa8c949d8ad2a33b4ad7628e7b69c7ca8a722534f50c8c2b6721daad4893b19ebb4e93b23abb548c316a679456184dd14b55dcec30ea22ee8a5accc51c8df31912214e5ab0e8624496b0c5e93abb9da464eca7a760b11139488a7968895a891172cf6983db3c97af43b94e1d5365ab0d761222265aa2b0c76b4e965ccbd16952d1219489b985aaeec21ee9ec309161b4e862ec54576cf151a28a14e5223b52f5ab0e66091276aa2768f5109b4a54e53d9f2d1da67d16470d)
(k 8 13 0xdb2ec5470a5452dbaa152512227d8a4ed14a1aa247d2323f335ac44514b5a18a125eadaee765455b9194309bad969a18a99589dce49dd7464d1702286b588a441c5592e56a28c871729b2bd3a26d5262559a283aae44d91eb5274a948d45db0d10a5695d4d461cb5226149524755187351766194365d756a293551772d13695a675d4e8b330c61cb488a6a61d4426d974b0c35a92f65d0c9a9872b86856d3d4b50c619672b19699d149994332e5aa2aa63a5cd4326a48ccca98fa488b543b2c4c9421ed6a2d6b59995120e86c38fc04284ad5d8fe4759e7689b21aa119e50a16723b4c3176599b7392666dd452220d1f1fc47e76506562fe66bb256b3202cb548a31255dcec439b62ed96495672b15d5d92b579722ccdb48ccd3b05))))))
(br 150
(br 131
(k 7 12 0x4ac8324688ab447ce69cad46a8cf47ce64ba72911295096a1a55a8512242917a7a8aaf15951506569119590d9cae41b55a8c84db3d3a4ad8a36c6798723808c0ab456d545bd8d3994c4c4e9424a586d714240473c08a1a592e314b90ea8f8a794a02a14285c9d433d4301102c50ea2ad431f488a11f253c05531d)
(k 8 13 0x11d48caaa3f0d125508993b533548a14949ea153a86c5c282ae95d505b73f23a678cf91c7c6d87d204991326d1328515a9167d3c8899e5866a2d6533780c4c948852b462a443da563193243aa63a33c9594b57677471595ca6233d293b6773f1865c91dcc8c54091d9acde220ad50d9e61cfc56cdd3b1533514f678a94066b1d15d2149d3be9e8f9675749d9bca6262144dd1d1f2ab290b7678b92a4c52245ca773a53112508cf1d4c52250a48947143294e9a4a78a98e847e9e915789198bb44c95a508b919ea1429315a8a11da40cc53a0fc61a3b571666729e7b489fc2463a94a562efb))
(br 125
(k 6 10 0x2bcabc75074445789b132a147833a1c4c53e3e2b4912a4b526eaf899395163adb0a98fa0e13b1329f1d3e89d4a572b716e33cb789a233b)
(br 131
(k 8 13 0x1264a6024352243656e12828c94194c4d4f232d72025666a45e1a8c90d46489cd6baa91c252e6a465f24d62240511b489924cab0de45d26c31c2a7a26b7aead44167a4466a86a3223e95b854f1571335d3a4349ea147ca235d1c34b5a91944d53510a18b8f9468a920b592334f44d9e4a4acab442ae494ad58645c9320a80a535908d54cd523559291c289a74a922e7ca52b55bce42b42aea71f2b32b44e0a4651fa09139a9059792f4665230d3935e4745)
(k 8 13 0x14523b2f1269d9515169230e3e2e65e51e570527612351918c3474a0d165f0d13b574a4ce60a2bc5baa6022343a91d559870125e2876513daed555227672f96bc5c9c89b54522245522d4914489b13657ce58a51c97b5c579063ace450a22914e82baa44dabd1128b1f15648b144194716483246ba2bc48a334753c70cbe72244ada88832468a9d82842a6c82b0c37cbdde2642653adb27ea1ad62bd118b8a14453f1ab4fa3aac94a72548a15a85ad7434ce4a95786aa8a47e729d28aa9142b53eadc8f8a12b522445575ab0e0313)))))))
(br 105
(br 150
(br 131
(br 137
(k 8 15 0x852a4b523ab9094a2e9e47442a0682bb15e2a4af62843a2caf5db544aa6a57d4f9084451e4511ea7ab52fada66a889928c972bd8a4851215b2115adb4ae02c3095618af4ce2e54ac4488a34293a20248cd52a0998ecd55226b4f28b41265b6444adc7656173414cc91abac39089130c246ce3a9429b26a429524a52aaf8bb3c579425c8cf12a2be422562f292533328b513689536d6a2ed011ab214ac959af174e91d35552b7)
(br 107
(k 7 10 0x1165caac4a5f29925227499ae5f288ac4488b92bea13690a4a51f2e61a47e2e2ed0124d1626436a52b1176a10eaad4ab0c4a84cc5c8b5a851ac44aaec58a528922e50a4cda13345246952524cbcc7c899aae5250533174e8bb4ccb1264589331d45d52b7)
(br 142
(br 84
(k 7 12 0x264d0b02b116ea112b41141c68a1486f225562126fb50430e347d87230de4b15d8a0e4c429328b62d6c50a822e430add4e29ca7d057664d416283bb3c6aadd6347302508cf2e4afa0c7ca19452153222ed60fabb102c528a5150e57ade9e2dca2cd4a2cfe8301)
(k 8 14 0x2ecc51865bab4518ab0e6955d8cf578d55ba84205762854ba3a52b914e28cfa26ce2134ea23caf26d5a354b71863e849ca6c62bc93438fb2dac31f66e4a49338ac52a0734a916b115ead4c88119e8f963351626515a8893651932755c8588cf9a8cf4a6aa55236808c3949141cca6204efada5e5a5415c88f4d9d44a4e626a7547a55426d12a2562e2c4c5248a745c8bd95011b71f2f8bf15e950cab97c9372acb6c6c4d87323d1b5388f51b1499095ad8a7a3a3ed5102444679dc93b68b19ca3eb93a8c33ed1714f5c8b1222ad5d8c362d6c6792a12aa762d944195b0114e29d731f458ad07561a9c23caa4a8c33eceabb08f4ac046dc7d42912c21aa9513655a058a4c8811b640d8448c4477902a4d05722e51125281568f922e8f98194a9c67abc1b586bb22e7c8f994ae54285))
(br 147
(k 8 14 0x525514f45d9635b2560eacf2cf514f5f34116b3035b1b65899f517cd344aaaa33cef36e8a172dbab9555187cd5c6ad14a3429452bc9b2e53a21ca71396dbe436d6e954356b2914b808c33ceae286d23e5462ed0d405224acdb3cc94a02b75a9394345bc0553351b608329d6adbad89492edb1776b21ab7a190da5cbc13661aeea24e67a2ec3696ac31f2778bb4aa6cb1ae652254a98095119e94aee1b2328695851d0e528092b1aa5ae75190b96dcbea236ca1a9ac31296dad4555b64de576b286a6d76b711)
(br 92
(k 7 14 0xea264c53696a5850a691f288e744fe224865251d4d91d6c868ef9992191cbc214b553442d04909b72f1b6bfcd4ad937235d88131ab1ca55a0ea6ad251748ca08db3e702526a32925213cb76a8ad9ac868e216734f0bb918576da22d06910ea9d0756d95119e55d95757c9658ba1622247634e43fab72b86885276535912ba08b15468e2ee463549aa064210a8186800a42a8aec56d8c42d1e5345)
(br 87
(k 7 10 0x3cd2b242f945cef16b0d25286850be50b5922e2859e2b30d1f68dc5d6215b174c91722e97c845dc35aa5ad3f16afb186558918ca1b3321b4b2d64e4935268f1b7cd3c5b93246d2156486a8f41535f2236f93566a3e65e4851923669642953be5345)
(k 8 13 0x1aa91a544aab4c5058ca52a16329aa8524d295265aa4a58a6d1172fe524a52f9b93f8691eb503992f21445aa36d1e445179b92f86a444362214ed57c90d16a6994a141ccea3552a6296d6055a25c991295da84c521a5b5f2a09479aac44066aa0ab4da1d4bb404ef21a45a7eb712a45a3d6a284b112390b542ee428c95586cd425e428cd3522284d514253be45ad050b4f18a28486c8d7628495398c52552e1ab112730d4888117688a52a12b50b591015bc94e04e60d2ad19594a84c521ab15d8f93552e35458932731f2974887c9debb10e256524c9cd6a35450d04a8ca50b45)))))))
(br 134
(k 8 17 0x5953324f510b199c5c142bb2c63e2a2912a57e08aa12a4a0a2e45e6e9d5b89d16eb10aea756e2541f96f9f46c4ad749758ccc5b91f4dd63510895a8b54eca5ae26694b5c539ae4ae7e55e5e9b9d84aad43aaaa4a96a56522b119e8b91f2d56ea161933256cf16e28a9d588b1566a69a861ad6531f2665b894ade3f3f10e4a48710eb1538db54eaf2f16e284b129e9d948b799c5d5ef31c26192347eae48c9a9871f15ecfa78e116e91b5e7e162c39b91b1431f6d870a7caf2224eadc15485508b154b3e2701146275664e5724456512788d44aca5e2d622a091349e6b5b5d92316a5ccd63e30ca1277512ca79951aab546bd045454224d6b359981d50ab917621cb942a847c97240a7652ef)
(br 128
(br 137
(k 7 13 0x4dc6db0c948db48487162971b6908ab95d9e9e23d615167e2cd2b938a2962629b44ca9e2555a50a44851615466a4d69a3b44f9daa66ecf0dbb3a7e4ed2944458cd66e4d494aaedb8f8ed93abc4a836d9f4524299cdd5251488cdd6a4a4a6a23374eadc4f9522dcc3908a916e54d7c76a8b3b48e7ed7)
(k 8 17 0x65a8691a7c9bcac4ce7e29ea948dae2dc3597f2b9b8c32144fa4432d1e53ca7a294f27e6ea993c742d67e2dd2b9bc84a39359b9471621ccad4890a13d52194ad5bcdc5156e27d4f278e91d142549374ee9e9fb3e42fb10a2fd2213b45579352452a244af196ad9275acfc5acd53e514af3261ae57d14952d56e35d1650cfc55a6e53e8b4927e478a6d26a62dd5649e6f35548a0cfd811ad40d4c5baac70a765625440cd4a2ca642282a2aa49b93a4a56a9f0a711ea29f5531d19e4753e9119e908b54fb0c2dc4ccd54da2a6e48652af7dc7c4d8779b93725656908bf48457cac58d25522bc25454d052954e9e8f91d2ce8ecf7d88725c58a9c3ed1c244fa538914c8c36cd7f372826194510b2957c7db71b))
(br 125
(br 137
(k 8 13 0x35476a046aa1c59a6456976c310e2c4c58ba5c5da7e19d2f4fd0e1625ca529b19fb7a52b38b93f1df77163174b8971dd6322e25e5f554e433aeece254a9075b0921a792956ace6ecf1665a9764fc4899c77129a7a7f77152971b69acdd9e2c49d2d47692558b3c76b141b5622c56b298b8b5252c32532f8fa7c4f96a2529d6d89792f94d9cb788594c5c4889d4a53e4ccdd9e26ea122f29252996189d4a44a922db26f3f22e9bcd562af27254939b3aba36c94a7c4a93eb51454de3aa99a8af47c4f92956cde423b51f1553689f5a89f4eca62eb7)
(br 141
(k 8 14 0xad1372f1335316626c5ca9f473145995b294bc5c3e51f4bc70c5d2645c32e2e772a449a55623cd2f4c93561abca089b4968e4d485b69174ac94d1eee1df572caaacdc2e5f22cd43478e8b33844eabcc32ae8b9da6f10e3e52eaba6e8ba4c4a5c2811763e55e619215cdacc796227656548938b8912e56747a7917505112af6b9894f282a989797a3f7715b3726a8ed5c95a6a21d6747a2b3c3565e618a915e770ea9b2b63a475355ac61d1e8a47c76c5e62a7)
(br 136
(k 8 13 0xb916a4fd8a55e7a2e68e94cecac976578b38e8c55ca63370add5e765956f2ef332b694cee7e276d52764eae529a38a12b4b908956c84449da314ad3489ad86b62b4b33fa4450b327c8b940a149d9bb3c36cb34d5211c29d15eb59badc4c8b7245422cd5a5553d4e8cf27a9b1daaf9d9c96745894c4a6c61b6b27f6189d595292b29dd1d72136b513e48b3c4e9734713b3d98c5c9b9172bd3e1d49d216da56cb4a7eab929a5d56762b4bb1f34727f55ac8aa9aa6d26a57a447ca163b2f)
(k 8 16 0xa3ac4ad24a4d90ea918659a145393eb51863b525588a727d6a56a44245da09159962ed48503610b32c24bac4ad488c52a547438b72b48f94eb512e6794eb3708b7b867633c48d3d612b6622c4a7618b131456a3a572728f9cd5f3709f5a85729d662d63e5567a254ad6791d29e59d1daa60c76d9444c7c97cf4b4af7479b8ed18a8518a9127b2140d4c5556629d6a166cf7ca425549c9223b5f290d3d5e51c9e89176abc4859e9b9d93d2929ea8f6f5864e2bcb52dc4a96af915e48c952198a744894d8e92b9284e9fcc5b28d6c763e25ca92ae4896253be42a53725a3ae4585aa2beaa5652a554709736b2aa2da1470a76f6254579c36b15a62aab6115a598af29d72850e15b9729d3f8b912a36ab43aa764236d3912a83126ad1c293a9c5790eb729e524fe5665e3855e2c64e61a7d6b29))))
(br 137
(k 0 0 0x0)
(br 136
(k 8 13 0x99176a12746a889508a14dca72ed6a244bb28e9f4ec9c5ccbc7693b2326e554bb77c6caa963678b529e8e9e9534dc39a8453a66b96bc5c9a88924f251d48b8b73a9594de4a2ee6aa125245eaaad162c53689f22c27f02e126691d8c30ce6657327c93daed6495cec76a6e94c9d6a45d2726e45d8a474ea45e4ab11374fad45597649d6aa10cf9a96aad488539b48b956812363bcda7c92baead46794ead0bb4a4da7c845ae902a14293f2aae12a6559658da6f3113e1b73233df22d525ae97540c9d3af3)
(k 8 13 0x4dc53d3ad709da393333e6f2b09f2bd6229d522dcbb4e94f5ac9c5d8bb25562a8cbc6452256662536a233cb599855ad49d156bb9584dd465eef0af4d8af538cf5f867cdc5dc9c70cbdb62fcbb77c6ca78c39b89bade66236bf4a45f9554d92965a9e8e284b19e8cf51ca3a8233d3331eb44c56a26cb96789ba39319e8b999e5c5796a2e59e2d4a7276cfa38b32e49bb0e67810ab12b315a8d5a38b599a7a2ccc7ae59f5515f297794b297372d24886db7d4c958b7a9892ac66e244a75cd1c27556494859b89d1b521a983aa74a75ccf4548939b93d5c832adcb94eccc50ca5af17)))))))
(br 144
(br 128
(br 90
(k 8 13 0xbf2bcb0aa64a53dc088b54eda42d13a2a62b710b6b90b8baac85a4c25279b68b89e479ca68a5c66248a7c4593e27cfa13f135089f284e26248b0a29f48b548b94f2fb3115b5794750c9c9cc1c5095f37ae89d9e6af14257c1d3f20f379a9570e6a5abc7da762beb727d4213f473ed073cd5f2720f3f20ea3cde8a5cc99abc89a63174fcabcdeaaf91423983bcf450d57026846195516ca4f912627d4335b688b3e851127353e52275)
(br 86
(br 162
(k 7 11 0x4513657dc4a9a8e3ce7651c61a273bb8b542be3e9f89dc2dab4d1864895224c8395e7928461a45aa4ec27c6a41d2a3690748b0c9b40cd422c6a1a52a35481368b727e2630d274d84a9b46a92a792848957ca414e776193636c9f57834abcda33cbf489531d)
(k 8 13 0x4cd371873b1861a54229f293ce0417e778b91617e67ced029115e1a5221231f40cc449ec21a49d9b6931d1861449da05233d13a1cd022348fe051d3c9172fc8b11e30d9e53d1d5fa05234d069ba91d8993675113ba8c328f13227311176193140a45aa1b4a3e1430e06520bae05863549d579a445d86911a58faeb31a69290d26d15f758ea54a784aaec7f11e4dd2a4f9e48b9b5862548d11e4dd2a5993e7922e6d579074d83c942c324e9b20e5d46d9babe3a5745ceba4a4f227d6154cdac322e9b0d247abeda234bf0a246e2445c95619175f966691765f8bfab9268fa052247c9f8bb8fa446195f371f7532ae6335))
(br 78
(k 8 14 0xb708b9a50d5b966950b722927348bf40d142845bd1c5fcee8af922ea78b727c50d6f3741d1f8991f15f179890b51d3b227179393b2bc57cc67a10f0b2273ba28692042172717e8d2267134e542be2f71aab5453c83d155e15e6596662c5c4a94f6ac7e262bcc51136ac7e6227c755145bbe5af4d0b78990726e4e9e869a68ed32a44e9a868ed2aadcb34a98a12ab71b6551b662db6aa47c22b5c3b53e12aaf5bc9e8b29)
(br 80
(k 8 17 0x2bcd49811ce522cf2a8691328e9a45e7a552d245e9b1d0c63b9f421d6e1dd5e598ba13eb73e9e43b82ab0d5e910d25b8fa102b75482060ec332c4fabcda1ae5bc7436ca4aa216b7245ab4512961840adcb3166949b461a34aa2bdab5507aae8b71f68a2ae2054ec313eaf369731862dd07a29cc1b4d32909f2ccda811a88d1f45b8ba79196916a8810daa325245c813c952b728a3566eaf27ab32acd49f8bb30e3e47c30952b71f65b99eaf23e49e26bb3b92745c478f254adc46d9e8babc4edae8f9374a5f647e26bba788146c48aaca30d65399eaf26a8e99e48d561f52651502bb11e24857b545da04f254ade0e41c5da5c61a4eb71229f23a7cabe569513e478614b85339853224f212acf53c4ac7d4627d5625c6d902398732050e6b9e56e45c9b35c5bc9d6675)
(k 8 13 0x89c7cb72cc9587353e0e22f8d22e98d748ba6b7589abc519768115e7121629d7641cbb136cf5796641ce26d09b6191f0773493e468df1329e3e9278e95da2c1d5e599e48ba3e2ae7710753c7d764ad1718637a6b131870757a448f8b315e7136981475311f4f20deaf0de770eb1f0e647a4c558d5579c44d9313ca052a6e44aa2e255da469353a9444ed071871f24ccb5396645d1f4fa0522c508a9e89331495aa95351c93cee8a44c2e927628bf22d1457a55da1546792662d5449a762bc8a314723b46797457916e21dd0345086a92b7234ee234ed578cf49a563a156c51568e91a9523e83d169a2bcfb0b79d99649a0453e764992365a3f532766588d579738faac5b9265584d6e5da5e5718e92724d1f40d147d8ee3eeae499131135ba355e2dcbf8fcde6aa9)))))
(br 125
(br 131
(k 8 12 0x54c5ad7457cf49cd342d653551294a847ad67a2948fa569a33eab8116a2be7a123719a92b52e9a4f537aaddc5a9539e8b72d69a11eb7aa92b47c316534d4f440d5587632525a9721deae16b29a48b52541e652a5508e12525dadc61cbd5f2715717154abe7a25ea10a14aabe522971119e97a8494d248d8c5256f6256a6afadc743b861a3c5de054222e5919ea919ea8a54a6e045d96e45d8773578a533c6dae51b54e3e5351b4dc85d86ae4a494c76934f25e4a55f2164be52a8dcd4256d534f42edf2adaa373578a72bc2249d5b8b92d526e11e66d97b314914a8e150552a50915d9354a4c55c89324586818f91f1515c91f61b6c4eaf2a8a7b7d27ea8ab76bab90b27b1d2f64e881508bb5c8f35aca69345)
(br 141
(k 7 11 0x98a94989723cced97a4c8e8938f8891b47990e952cc7090ea997abc8898fa78938f8c0ddd0e2bc57966a923e3e55e932c3439b98153ca7a85110bb4a88d54c7c8ed252e1dead8b397c7456cc4a0ad647553be91d9ad1466e3b4fabb3c8f8ad67933127374be3a47d2f98a9ca1a626369e1431d2baaad3e5233c2cd5f1d30d310cf57d3e7b17)
(br 139
(k 8 13 0x1495e456c2c5b9315ac7c7096e9da633d26a4edda4753b9e94f4c50b4f53b61292498bccd63eb932e476c25753b5698327349a78898f9772ab1d1434f14a8e95b3b9ecdc53d254e90253d49c68a4ced4fbc93b4fd41858f34e4aa975c0a77712e28ea629de1e7a2bc9ea9e9f58ca696aad8fd4c469425caaa4a8c34444492aaf2cc5295d57b148f926b914f49c4bc754a2dcea4aa84a791f4d54a4a911aaab4f229ca1aaaad15ec515e953692716f8529a58f2a9524ec529633cb757926a4997554e8db1e693136a724e4eadc93a262dc717086552a7d6b29)
(k 8 11 0x4e9772712f5d95a97292b08e1225964f55b508772245a976ad8fa9ca49612753e585492e69e12b2929a58e52a515ab98f9294ecaab0c872e65eb714a6197214b1fab8c32e51d5093f47c47d4b4fa48734bca7d2c5baa676cf13a5a97213acf9f8ad2cc5aa7e6e5556d9791f2d4102cf2de6e27e3f63618ef27c9b95acf125534e78123e57d7427cadd89373e93749d2e766049e8b950d9e4f56f372b667cbe3b1125255e7652d8632c5da52a113e315863b5296dabe4e21d279f93b2229dcfc5152957939586774f678bb2b4b6aba4e69b292e44e8c3568b79489f42cc333c93b6d4a2ecb740d163e14aad222bb22254552cf2225163e9f0dbc7ad6574a9af94b9dabe6f13))))
(br 131
(br 164
(br 162
(k 6 9 0x13d2f29edf4a58c391aa78916ab593d6564642ea647e5ee117dbc96b30ca79ec744eaba24ca12543988146d76796191d2e68b17b5db0e9e2846d3329d176952bd4e21c8b2556b29)
(k 8 14 0x51d5d604408f2509222dd531d0da22dc25746d61d8c3a9294f55a509522bd3d4ec9c2863a4f55d5691d5768e2b49d5dd3c4eac648e4e4f547a786bb84619957094f386833d13a6bd34eb7514e999de574d2c7485a3b4f35ef64a5b14f6c22068e53c5851695c9cd74e91d2bc40b0c5e63abb489412bc47a4d52a517d94941384a79c21e51729ae83c8e1489428b13fc0ac69395ba7b6cef2a67a24e750e134a74a79271e516284ef2924e709533da6ad4a8a8235e520b770a74c4d4467b2a2952b5b8d72957642ce15aca6ba186614f25aca4489d48b8b7708b76aa769a1b4308c336ca63a952f22ee5257e6ea994742c85a6763179a08d599e0499a536d7093317e6ac2c29491619955b95ecf26ea08af5b43ca9652bb93836a8f7915e15543298e8c32fc45d6e9d21a9316e61aedaf55))
(br 143
(k 8 13 0x1675c6a73d1aa5a89d4ad34a9830cf430d37024353d4d55256d4d9cddc4e9525c44ad3436cd55a4f5354895f536736d16a2acc09d48ba945ba54ae95335bb85bad44890254a942ee9a952724a6ba54cd6dad7133a6a7a575ae15bc088b5da734d15f6aaa75d2333d61d8c254d54cc4a9aac32fea721a6d9524aad69a42d4135529ae8b9117299e899ab6b9266d51b7539ac9c35e824a547ae8d54a456977419e947316d70d54a5b75b4cc57d734354e6a55d832d3635cc6dd0d3328e505576dd6c5055a6bd4e9b4f06d5096a5c95e254c29528b30c4ed3c54a9c4e95149ad5c224444ad4c313a7d16e4d6fea58973da2c9aa1642e82a91866295248a554a18a5dd3c6b8c55cd049389d529c2a7142294c53c922c3408a12749113a9e8a762a046796a2e54ea90c3948c3a88a762a55ab45)
(br 80
(br 171
(k 7 10 0x9fc2c51a4c9f91e51ddea724e5188b9cb3c4994ab528a8e89ea9e1642d29499274e59e4eae4618a92559eaf0ae798dbbbabe30cafa394529475449236b8ab29e55a3c4192252b3e164a4db0eaab1b648a967ebb)
(k 8 15 0x4fcb4d0491a3a30e82cf0b92d4a5a0a5629ad5514a59fc2c30eaa42e8aa6861e345dde63b472aa55527a08b931b276a94b330d5a68a52071229ed50b753c76e230c61d3e833d34a22cb718679275aa2ec5289336b0ca7a28a524c52adc9f926bb4a90d15a6bd3c9bcfd6b290a56d855a3df2798a5a89452a6a5c7430df2286c38eaee8e4d45aa567f14f9a94593a3ca29ae3564f2f858399b4791865392f8badc6aa6ab912a28735254da23c933c895a08f324d162e54ebb2be294c3a78d7979279fad652554a3a9ec3294ab29ed511e4a69e18d6797c2c9fc5e677317645d3a12a9bccc94d044ac5d9e2ed4e14e8bb54a2c746aad72912aa5c094b2ed331174e8f353ca6e6af176506ba3552e33cbad345dd544e9225c94b5d89840aedae3554d14394d548597667cd440916a59394b27f0b51c5dcf63b11))
(br 87
(br 171
(k 7 12 0x1cd4a7924494ad493a8a9d1e661a2eef13a629de869b42957633cf345e662768e3546a94e629b46797633d5a4758a791aa9d12661ad65230ea29523627556256cf378cf4684ab5517439dc3868e7991b4cc3bd059e33e2ea9)
(k 8 15 0x2d425455aa5c2a78c3ad42d6668dd749794a4c5a96e3567a22699d74a2aab3949e529d0677ca528ba3ac529e1531da08f928f2f3cc48c7586435353cd1d3eaec50d76355360b75326cbbada9c5452a50cc3a78aed3454cd4aaca6660c221d3a9514770a6a8eaa6821ac93a669b53889a9eb1d744d957398bb3c79a2e3e6a62a4f92aad5296823e54d28a7995570d045bafb1dad94f26653b854d19e709e7451f2a793370d546794e62c768e35448c7438553419e8b51874506aa54da14af922e499aa954e94528a955ad042edab3794e0461a9e54c8eb0d8a3e6a230c8ea9ebb0d6a5a9e8e29f4d0b770d0470cd4559c32f13b179982ca943c88f44ad42ca2629e8a9d16a6d1868bbbd0d12b3553a25693618d55d9a551461aa7392a35d49d6a23ac362a542ed862acbb5b9de537314a4ea1a30cab77929314ef11))
(br 73
(k 8 12 0x14f46c3e63ac52964766a2e4d712ac3978bf516570b14b8598b510a7a294553eaa17745b192fa5d1caea724e69e4bd4fc9895afc8bcbc85d3ec653e372912f6194738485b0e9e2e4bb2fdaf3319e19e7326aa38bf99d74408bf45d2c9770862a463a4bca56bc449491e2749e99f5f28e8f5c93322d7e33c7325d3927a23eab63618c5254538aa0962fa52b6a3dd4569226d8e870ad46795d505728b16a7d0ef5c93d51d7ea71de2b5762d6724bb0e8a272e11765fd6356a72b9216ad9771d0a7398ad5da724bb0e9e266b92fc47b0daf57)
(k 8 12 0xa719e49d4e7919e9126622d9e2d68b1f5762054e42c45b0c61aed22a511223aa728c53a6d22c5061ae8919e9a557479172618b95d9b45d94e919a88b11691528811c28b14a53a2e791866d18645a46aaad15613729448ab1f4a55d98a22c6a88f52c9d4eb51aa294c5a68d52949b14e91aa9332e44590eb5708bb3145d94b5d2828bd56269d14e116795d86794e7927a915c893a9d6a44d274758a16adb27a36a045d9568b56955177133853a13d53b545599f3510267d143854e3a8a743ad456885ab51217c6f12295539392ba39ab59ec315a30cb9558d519467a55020d2ad2d49d3a8d51aa6197ccf1b68f43aec236c3a78b9a286f938c3a73bd11ba52a7458eb14ef57))))))
(br 134
(br 119
(k 8 14 0x2449f276c31273b926bb1418dabc89a5eb328a24d224a8499a49ca249da5e915a8772bc935488dced234bd3b79111529415089d2a4a1a4e345296d49c9da5e915156a46d2359939149a7ae450b0d9e4eca12831b2af13277275dd6c55d499da464edaa4eee24ec3bd5450d863a35c5a9d45aa249da686a984a91aa52ad683330af44488a92a50eea4b56763565e1773b186d71db45a08a91e48c8ca750c35aa245aa769b1f2c691850b0c61c4457622a5312b8b56764ed2324e9fc44d5a68951dab514aa9a0d444e479509332c38d1541ed775d13e2ef0a9d5287529493a9ea11e69daa8c32cd2b29)
(br 121
(k 8 14 0x2949d25650549a9b5c5d97e4f84aabcee30cafded335b8b56b98523657afd1953cec535519da9253672a1d8c7697317387a68db15e5abb481a0d14504e1a28952bc27d5247d334eadcbf1164a93eb52beb96bd5c2fdae16ad7b684997e5cb5c4ab0ec63b4c314aa78e8a527c5ab5c5fa1ccf9ae1894b2d73a52e36a72ceadd5e76294b3de5832e6a0c7c76b3c12ddb0ba2cbc538cb2d5ae14b792766bc7d5114b3313e5a93b295f93b48cbb987335b8bf2928ed159f372d25f895bbada2fc50b3e3a152ed29aa9c7dae47ccf23ed7b191f55c5fa1c5063eb72964eb5e7647c9714d8faa48eaee8b3f)
(k 7 11 0x5dabc5a92a24ca54e8b32d55253d4e35d2f0d75ac7d3e276a5d3ca2a771f4fc529872f25e4ae9a5455d9d90f275b8bda0497a7c52ad43a9262054a28b2743a748faa57f0b12e112ab5a88faad3a4751f5481dd6b1f4f93b1414e89f54d5c4fd3a1cca94fc7cb59a94ad4fa6c9ca0abaa2cdd6e4445bced9e2838f30c4fb6c4f9af5f23a6bced5f13)))
(br 133
(br 121
(k 8 14 0x5253d2bf1727acf14249cbc5255a4f5421cc7f14993a7d6e57d3d4bd721a4a15ab5c4f5576bd6c22e7312b27568692454a4a49750855a9c29eba549532764e9f5a8478ee9f102354a94887952a9d76117b99dc24e6aa2ab48bcf5720dd454a4a2b0c4e8f22b692a512654ae56f1f262495474fe762ea276ba3852e29d76811ae5d92e9f10245c9752aa63e28a1a54a81252a2a7ca2aa692bf04fa0453a454a08bafd4a8128a2952792a7c954e9252ecab508b727498a3aab548a55ab2c5a9252d6be2d65e0a952a8b1f14593cfd6e27444aa57e2aed74fd2f1864ec9d3e2e51f4bd9f2b)
(br 118
(k 8 15 0x9f11ea130f3b2beb0aa74905b9b51d5244a9177f479234ac55d2d3e4cca5cf4ae93b2b1532516aa2d26bf57236549732eb575268a464bad26c223c5da4ea74f2764ecfc5a69e5f8915385fd246babb2b16b3119621d3b5fc944c54e12b40a1d7ed54e8a6cad4f4c467d7e2fd3e2febe2969f49a988755c5f96e31502cb17f3b0bb5f96e57daf49a2c9c526c22868a52453e8b275384996a4453b929276aa749dd84caa4e9dd157e30c6b94a9d58443d156f2f1862556a354a11229532c93ad458d22c55382058a29aa15ad1454d4cab4f94d2544a94a6aa74ab13a27ca952d4c294a9a68c39d957455b8a314a5a9534508152d4c18e9a9d8ea27dae9d5fc7c8e8bf528cb4894f25e362949118a5fa051bb092547ca3a7749122d546c52d853a16aa72fc8e95a9729e52adc5a9274ea7ea62d450adca5a9c52a5c50a7d5717)
(k 7 11 0xcf30c24567171254eb5c28ea9c952b939af110e15f825512a96b84ab5c9f14a44a462ecb26a9593e58d175393122e9fd8ca2cac9fa8b475f854a945d97e9d6bcec5489d16ea9a7892b5e5e2dd2f1af4f27e2e930cf29ae6a787527ecf3b8b733d125cc9f3022dd3b4f16e89928b9c9d171862de9e4fb5e7a11661b3cafb5e56a1)))
(br 137
(br 80
(k 7 11 0x48bbc93abccb15e54922b328e4792b93a2eb5117b0a9e474ee95adc6196a2bcb72d65289102558915996e5c8872249f0ee95912910c283578752262228ca3abcb99db3c23eae4b945a3847b0cab6b86d0ce752559e5143aae4cdca64ebb17619e952d69a2dd29a28bb56c5ccce4a9d)
(k 8 13 0x62b3ca5176b52c24ceba2dd17a6a74a39ae4cd475d89d948bb16e9d88d5c246ce27c77ab8b327d57a383bd3c5dcfc5d8929dd52385734725737679478b852aedaf3b0a96b8c58bb2ca6a8a2ee8251535bc9374fc6bac3572e74fc18d722ec5236cf156bb22e3569a9d998a5ad4a922e5ca4ec512a62972cf12a47972bb2fa9c9174e4a7ced37ae8634eccfa289f2446a96ebb35e9a9da395727c4e95228e7e51e9ecf157a289f9a97da691153ebf2713ad7ad8ab28aabc9d3735ccfa886f2342edaa952c251a94b913eb50b5ae9572d68a27cd7a68838ba7652af))
(k 8 14 0x28f3b0bb97abc93a5f571762453a53545348bb3b92b4cd2628b3bab8a72ed5eef14e51de6294af77c6c9e94d137614dcb9a38c32673b498a3d3d4246c8cccc98a6e9eced5e4cd292973d29747ab9572ab291c263663472633d798cb15e9115649aa4b914e99a8452a4a2bcb99da75af170815388fcd44d54e75494f24952211245e7a45e8630d279bcd493a6a3ad542e57725509272773d50c938db37127369273cd555a2772911729e5230e6e9f19e6566e2e48394a2c2ece19e8cf47cbb9489f3aa041345faec75408c34593e915289349c4ddc293b6c1cdae4793723d6e1cd4e8b22e478bb9b9561a4bb24ea594a7d6a2bab527b7526f5509f5a91f4dd4a47e4b3b2ba654a1d754a54cb992951aac9d3a51d372769bcbc9ea9b2b27b230cf9993af323b1b0aed1e766bc5df311)))))))
(br 141
(br 156
(br 78
(k 8 16 0x49c4893b2acee4ac5c679498ba4edb19f1324e598918b917928ef1c29594bec5f92a28298afdb636c58b5cbf599053b5530104ac5ca4aa60a8c8db38482a5653071669890119f1330b4f0de6d91752dcd6520e20e91a7c147dbb4a3a9e98c94709076795641d6345579072fc1c55f4538531498b349542574aed3d3149c83d16923bca3c4e76f9202a890758852e845a9a4579a17792eb176927415131df3b7c9053b46d9ae89ac6e22e457d148fcecd744e830d)
(br 90
(k 7 12 0x2dab2a66ef12f588af498ed558d723ea912695798af49d3b4ce2e49c9dabd1f0b39dcccbba4f516dc3476956619172a5e70124e809df1312f4dc4f64e24e9e98c5d5e3b4b0cc54efb0a1b294557945a48a2be470d04b18091786a325cc55a2e772cadb28a51d5e8fa565307)
(br 84
(br 81
(k 4 7 0x22693b14cb19eb32e4bf)
(br 162
(k 6 8 0x49cf926e9591f6dc049b89377c342bd477ca0251e0b1326a25d3751d9e4bdde4c54efb0f967949529c22bd6307)
(br 153
(k 5 8 0xdb44c53de70d29e979de3ce2ef91b70125ea3bec53d9f07)
(k 8 15 0x43ac531404e1162389c241676a49dc86c7ccb23aa1162809137ce9480a7a386e64c6caa4a764363e6588d50dd4406827c8cf70a1476a1a33e0a1c60e7c93d80858c1438c1caac04aabe77a44cf95b4b919ee14c6ba45ced2269dd749ea024c4e1aeabc9d92f4d480ceeba6720a709f33fd2871284e1428a5414f9202e10fa7cac6ea5b16270a023b5473ba3e6591d509a123ab1384f9d293d227655253b47c80a84cbba9013e4e142862c7465be451d9e5397f051630d15e6bc0467c4c7c9c3072ddec82ae2405f2708c532d623ed4a20a76dc476a0e8097182ac492a0ae13e4aa1f64ee0ab15c4e119e76be6ba4742eb1d7d8fb82a0eb120a83dc4ba8bf82b846788580aca76be6d25c51d20282ac482b849abe441742415075891db8905708d52fccb7cdd4b89da7ca14b88fb44d622bd317c8b370d76f691))))
(br 72
(k 8 14 0xfb0b17da0e6319641ced52865a84c6f922e524aec06f24145fc5ca7c1c8ba0f8f21b792d9173891d45e6e45c80a0e8b867c796c8e9f33719e62a1c629c4b230d07266b920ac531b6c7d8cf41d0544db62b4b11629abec67c1c56a6b058b87796d3721c53a85f25eca4e348bd754526ab92861a770d520eb1578a3ac501a492f9d9424363e22ec32f29bac59e41c86de4809c480cdc5394a875d8fb6593522e82ac58a95276277176da2633df23b61a45cd7808af26a33ca752c5df6b3)
(k 8 13 0x2bc892c28391380a6228d122bc619a48d1d4e2c51760a289176716d8fb1c566a517e2cd01348ef44ab429d13283076d9077793159849a3f4186ae41aab37d88bc760e33c83a9c3daedf236ca547e1a36d2380a84679664ed1d544469b65152b0111a7111779cc58a44c67b8445d2a47db6598db70913a89c47dcc54a3ed07435723eccb20e86ae4529f2bb0b64cd173b9456d847c1c8bc752ac30877d8fb80acd42166fb41482c055a79)))))
(br 162
(br 90
(k 7 12 0x2fcf31df2b20f471de5fcc441d5e5397e10e53c1d136d8af08595a4f074a9672924e545de36cabd1e0e506262fd1f85c6449df27dc943791e28f275794e5057e41d2a17f41549670132a2ed0b52895a94cadc479d046bcd56224f3b23e26e76d71ae8fa9c429ae93abddb0d)
(br 78
(k 8 16 0x385512b65cd054924e5fbe458a662bce12fd522c4bb32d2b2b19e899722057edb15e5facc5f9663ccf90995fb6d2b2ce829ec0433e8249e16898f9506033129e5d94e7d9da2ec899e6cf2fc8094783a26db1f6ef1f65f9aeb320e47d26a197f2bc08a725677d7476d2c839e66ba5c77a0e44d076d9073eced95e046b94e7d9daa586f3ed2e49d883857624d5e5fbe45f972db3bc52932b33c92b384b125491bbc83b6c89acea32929249e2654d477dc94629135d90b06f5dbe55259867be513958a741ddf191626d897528692047c8bfa7937998bf41e82b120a79a94fa2ec67a0e6bccc8297e978f391d3c8f99e83d04de1de97889a859ebb32c6bacdda3e4b1177419287997148a954f0d)
(br 84
(k 8 13 0x15ecf19edb266ef24a276bf7c8f976c2c8f94e12b67abca713258afde653c2e54f1f0b957c9c8f94e2667abf6dc146b99e4ec998fabf26aaf29de65951d14b411dab177c348f94e266e12ca875f8b3525ae26c37aec8fb1450532bf79895d053113757c7c9d95ebf6dc0451e76508a1778b6d1cef26b2728f2f578bb282cf8681768fbb68261e7651e3acf35e02135a394736e4e51e3e2ed5197abe0b130ad2e4bfa08a1294679be6631482a3a40b3cdb1058fa94a7a66b13e9412c4bf23ac54c8c52ec9aabc82ae54f0727e4cd2b8e91d9a9354c51da09314951d4d4a7a0e93a988eb3ca719e93abde61736547c9ad5ca741e8e17227a875794f054765efb)
(br 72
(k 8 13 0x1312c4409625264ea717244e4e4165eaf20232c93262b985afc5ca6a24cbb58c1c9aa263cd3b2a731808c326485a94b98290764c80a0ebb14f4b49e3a3e52723f078cb6c53a0233cad0a585aec42e6ab182895c048394eb120283b163a33c52c1e3295226838bb315f6ef0af47c935d9712056154586658d723f073269f865aea9647e4ebf15e838491eceebb32d6229457b0ccb5093554482ac5730d17e41486bbdda929054c90b232ef53850b3df6b3)
(k 8 15 0x10b1f63ce5eaf22651cc54a9323cd722e4bb50b3c5395e2ad8a5c8a5285333ec2ae7ea75dc1c1494dae4a16784c94b0749d2f57894c1c949465455624d766294256b3cd74acac82a02414cf20b2753843ca456942c318651b145063a1be52b9838b91428fc055e14e8142c949328ec1d015fb6c2ae2619f291031d495f629d1d4660eef1c27c889778bf17ec3409415a4778f940981a0d9424dc3515c8a519e77bb449caf76c748319f2b13b57c05430d0de8c8cf829278581c5daa52861a44c9b35e021425da0256b3df6b3)))))
(br 168
(br 84
(k 7 10 0x10b226989479dcd4b58cf1c35d556829ec0493aa647d279f94936d3b9e9072269d8c5499ac149d9de898ed6b8ed44e6a4ec70a0b4fa4c3497a8e2aef3938ef4150d42e76988ed6b95d2770589c64859f642e4e27f05a7a6251e2725)
(k 8 14 0x135223012229dc149da27192165550710f055889dc2d27187075293144d72f91114d5f24d5317da0eef1ae8f8ef41d762766d276939dd7e658bf276db5292732d423cc88ae248ecaaad252526689cd5730d1f23e4ed85882b3c86b5e2614af977870c45f6b324e838f944c2dc166a1def998858c1632952761c2cf49ca7afe0a4c6022e60e36d0b40494bed6612794bed077789dcc449ca4a7c6444e3256e830515e5999eed7c9311db194a93b49c89ccca71e6959ae4ce0a246e12970a294b9aad04919373ce7693c64538bba7d246ba4f2586a7489a4e4d54e24e98c2d7e4a5355560e24ef924f076d8d755513157354c47cc65257791342c93c04fb598aabe477cc483ca5194a8f31b685c9c9191fa0d3c779ae30c6baaab1354aaa3f354891935eda24e632ccdb528ef5ccec6bc4e1ab5))
(br 90
(k 8 14 0x10d44c42dae70a271922693c44839014ec9dd3e1b491da89d0493d54a48a4b5e02386333d0f38590da7a27250f9859f7311658089da4e44e8e95be43ce1644e0f199a888be6aa1ae42d5259c067a49c93d245cd061a3ccef3ee4b690b1257014362621b4f7994f1358b9dcb3162957d90b3cc2461a262992769b30c4aaae2e1c2992ad67016b89495553c98ced2785be43e50d2ce162e30b0774cb5e2f015f849e16f91ae93bcc939af0122e3564efb5397715576a66f9276a48bba0c347ca4afb7794945d354351928e708f98b9b64d5174aca60f5d)
(br 84
(br 174
(k 8 15 0x13124e9da6a44e8305226f943465c644ef0298c9486a764167a9a90b928f38c90198d5c9293d495c2414b99da263b5ae406637b2aa9ea8249c93d04b3cd60a44df286a323ce4a1673b226f941479c34a3c9485a2719ab93735ca0a0a35e033b24a86d3c67c4c858c580cc6f65b20a49d492ab019e8e1113b4be66a3ed0b989358c8f321667be485d25192173192a44898cf3bd6649c67ced8a65972294cf5fa8c89a7644cd78696d8093b406924ad019e9672269dbe66a36c1dddef9988d74c63228f4f4ece14c64b33)
(br 146
(k 6 10 0x1f7271177dc75132ca44cd7b89c4899f6414fb44d6249cd744f2242cfb27713b8a44b2913b8a84859873b64e45d0ba79059da266bd0485a3f31)
(k 8 17 0xb2a143ed2251ca558a02af26e2ee5693226cb1de5ec67cfd5380cec809daa125e4acda45d2720f37c98bb508a741482c2e774911fb692b5dc3ce5697d3c61657272564ad3357c4c5fcee0a202af524932273b2844a94bbd21626824b3c8180913355da2658a8519e769014a92b8290729daa6d2023ed019ba57758ed0433c9babca17d8a4de467976b13160e2f3078596d23f2723e65c4d3b8289dc4c89a569babca715e93c1cbf7ccd431485162af19f492860e3bcb34ad491431715e42cbca4d1df636d6d5dc49907579962050b1d1b727196a38bedc5225c55b4f2926dcee0a27f1d1974f49d3b2767691d2ae0a852ea4750b6517e9f8af6dd56033d1334f5f645e16554cf2d73d80cc4b2a02b08d744e6a3553525e95985998bf51a1476a266d20e89a76824d4a74cc97d3c9ad06930d12f899ae98a7b19)))
(k 8 17 0x17cf94ec899ae2cc7cafcc22fc95316d30124e7c9139dc44838b697dae47cd79d8bb35e270d0db80885c9e223855520ad786d2432dae49db635d274ed663ee2224ebf1f6b380cf48090b6b9019d8ef36e2635c95708b320e6ba26222d53684ae54b62bcd7999a46aaaa4adb483b8483a0ab9308d52fc6ba267f1f24aa8c838f9655aa3e60a41ecb570db9d9c289dec9da2633dc26bccf023b49da4e2ee266b9a441d5e6bdb440a9438ae483b84f32905dbbd1779a165ed0b22efb94858afc54cbeabc875fb6c8b98ab314e95808b933c8bafd0122e799aa52a448092299aedf33120e3e65218af998a7b190af799056b90d42e763e4a120ab19387cd1d3b1df29898f342c94bee6325))))))
(br 147
(br 156
(br 131
(k 7 11 0x4cc67a6c99beca0a6aa98a967cac3e5864fd2b5b90d2832b67e04799864ce563cdf619e77d4eb7732567785d505b61bcef7992b48c94b6cee3cd2b13acf57d5c475767d94d404a2ca494c7494c370219f011457cca494c34246b694c76e63e4f3152cf48c53b6eaea12528e8afd6d436dc7c5da7a67867be61a26b53808a5514a2aee3b49)
(br 137
(k 8 13 0x5643568213b0558ccc275f34713ab09632916e2459e45d86a3c04a8a0a26705a3858be69aa085cd1caacce2e514b594e0482ad630c80b3e824153fa39598b94533cb59a933266adbe4fb978f913b4528c26df2b594dcc619ae29eb7252ef3b8f951cb5c5c5dadc8ba56c31055da52db57d5c9495b16294d17022c4b72eee64a6ae4ccbb4a458a52ef868a2ca5f64a547252a3e044a55e4f8d567dcc57d5e02a109f829015449ad1d6ecb1aa28adb3be531f)
(k 8 15 0x4ac1e52a4f953352e695a7665a4632e3b051b71928e8e9699d8a9c96ae274a918658d5e321724e8edc0cecada1c5743dccca2c7e7619f3b5488fa665ceb73b5a9b72cc94e049de853ab128613eafa9824563331da3a9aab519f579dd445a8b5245636119e9996b5567694a861aef2562766635e76658b92bc4ed3adbab8ef4ec99d4c589427993b4cdae9d4a5f235cc1ac4cf122414a917377ad482a756250cccb0ca61a14ed5197530b7ae8b7aaa74a9a524ec914cc4fad53ad780c5c4897232d3a4aca90bcd166a9f8f8f98e8ed21465a4480a5f5714eb514a5256e495962cd224153d15e65bb547ab84fc056a9d2e4aaa7a508a565ca62efb)))
(br 162
(br 90
(k 7 12 0x12b17f3125651cbf142b77cc942fdf3291ae4d4cbba93513eb7ab83cd0b9aa7c70a5470aa63f011620a17cd04768f957cd602216a192851d6ef913f3594c4c5d8f923e588b75095f358085bc04bb176aab6c5b91f6d9019aa56530728e275de4a6262be0f1917655e0247d4a40480d6483d3440617355893b244a797e2fd4e872bea695557c4c9dbbddb0d)
(br 78
(k 8 16 0x12b0f995b3c3892227d2b58c4c5bcec5b991589c2322bfa44e1ac8bfd7458a548995ea9a08a536cefa8c7c44cee6045fbe48fd9d536d8b7385619591f77d5c27cf344e56cb256b39de918b732ccda57498592b15ef989cc4918cdbe5553cca4b5e1655cd7292db3be0e2bca13bc57b6e27290e29892b2cd22508d73cc9dbe5620eeb1256a0a84fb42e27251f2628d5598cb5f8f95b9572af496b9412a45b94157cae3e08957942b74fc2d6af5bcae262ec54879d0656b783c045d8cf958a526657c15de2dcb110f572d665c162616eaf83c642fdda4ecd4a9f056b8bf2c305aa8bf1db99256562dcb5ac6022c55525ed72ba99cae0e25e4fdfc76b5ca8d55de4156b16e67d64bf9ae5a6574d48c48cbe270d)
(br 66
(k 8 14 0x5055121b3b32c95d5c28e5655c386af4f51d4e26498a9c896bbe46b8b9952bb314ad53949494a4c357eed14e4f8e15096b5f9663b58a2fd5b012762bd76286db4fd2b8284a54f494fd2b8584fb145395ea92b602f3176204af233571865cc7e0a5e5512248ebb61aef13d29329538779771f8287ca9c9dabe02fb09f1f286b0c82a52db21b2f57882aec89315de2ec896b9015cc245f23b60286abc82a1b1f67c4c538c561a5e2eca0cad0d67844c35010db5dca5422ec771776754d2b18a54d7edb23aef436ae30c619762657edb4363e19f794f50d4046d97277ca69307)
(br 72
(k 8 16 0x1013ec629770718679b5cbf3bc4144cd630d779f64ac9fa9c97b5e164050d3ecef3489f2fc5db5c2c61aef3bcec7c882c35de7d8f92c486bb48089fb9cd47c9f72f8989543462bcc9ab3d2f83abc5d8c33278f1c5de30c76da5595449ec75258585dc15f636c9f8995146453d631d838a72c4a918a9f19e9dcfc618fb4fcae02176a51de85ac4b986c7c53e3a3e64a33c8f99f1d8387cc7485df483d64314a7479075dcd60220eb12961b490a58e9139285dc7483a2735808e120ea586a841624cc048ebce1629df62be26cb)
(k 8 17 0x8288786bbc4f8b1539013d92b0b3ec4ae023e632435de7d95113380adc4490e4cb3d2f839053b433e8251d0d588cf80e3c67ad62e68e3b65f7328e6dd5e26af080a1cb95b8b76b9e642e0e27e2621df67788cbcc4491eb727d5e0875f8f6a592b0b13eef216fb9d8b723b0123b071630da49dc579722bdde2fcb914f58a831d1e725859054d5f64acaf2f26283ba2d631d4660e2dd4f0a7799625f976e135c95abe02384a52e48ec1cef8694736c80a1b3589c7c85af221c83c2e3a21c67c4e4a44e1a2ec83a16b72ce02a11324ae0a5250526a4d5498ec05e61479aa570589905475f6cb)))))
(br 90
(br 168
(k 8 14 0x13f5045f95980cd44066a65cc5252932913e2166acd6031f13e6d9955754d7c8aea5623e919aa7cdb286f97988f123352a64ed74a38b9a6be5df1113aa094d989119aa4a3e6531301e9b6f316f2b35c9595b2edf34d1f24e9df5d11677d56225049b88f3ecd6021775d5553594c1c3b6daae9113bde6444af83c64509aa4fd6d2eb59294b9a45da1234929ea714ab77c8ed26aa689f7cadc4f9b6af8991148ca49d4870ed47d33b188327efe13ec36b8d5aacec4f88f5d8ed6bd35de2aa8714230d73292b6b19356b95d2be574d26e9fd7e0f0d)
(br 174
(k 8 14 0x4196e6053f290eea993d4c53a3ccfb94c0494a02f9159988b729e825666a283010774e9019bcc5f23cc4eaa7591f34913b319288f1e68735ca4ec4989e479aaea6e06530b2ae4cd5e4de623e66a3be4a27c3e71e56f02af1017cd5ccb94c4c948a0cd6031f13ea9889a7cb326a6bc5e0227d4717680c4c80c5c53848afd3aa9c2df223c7793e9d2e44fca5e71113a23c3cd3aaf28f577cc645a4f9a690194963080afe762febf491ab29302a49f34d858a4ac44fa84913e5018b8c0d349dd249dd6c6aa9b332771f77c344ad6b4f4abcd60221c80be49aa568b3be222234d8694d8c8af2eca4aaedb2230d2565307)
(k 8 13 0x8bd54a09176a91f41ea655ca11864fc7e6f3522f3d08f0bb5095f071ab139abe44de6a0d34d7ccc4a4a0e2de5c981a9be69a724d51de9b984a9a0e41daa42e6e5ca449b91e3bef2799ac4489c6489a162b2f92237d4e8a75c91108f7cc2ea63ee6f251ae56e4a22280de5612c3599a880afc6bdccb9d3c4f91f3a95b9d90eef10f071daa18ef99c5e92186bcc451920f4930632e16556b68fe7c9da6f57155a4cce9b0d11741e7a42ca3a6e41e934d889073b441d1e6a8f99bc466a988f98c9173bc8fbec9ba5e4aeb644e66f99298122ea52aa891c4a4ab227ced88a449593545dda535de83a8477d84a9c061b69)))
(br 168
(br 84
(k 7 11 0x15e5c8b99dcd44d6ae11fa0dbd3a5051f6a91fa9c147c90bb093d4e90ba9889cd66f010efa98f33b49ad261632e27251aa2760a3bc82be5e689897abe0f191da928eda6a922bca15260e4d4abd36264eddf0d)
(k 8 15 0x26a294ad82bbc8fc1c67c2c2566a7c966314f941dde3bec223292bbd0b41ea68f057c1c4abe66a9886dc1cae9f2ef8891192b54368c39a89f47cb380911295f22c47dc2e4a3b633371de9188397e69e23357ca4ab929e414b12e5ae4ed7e186d72be6dabe2626b112227517630d630521cae8c3575628f8a12c5da5af3eab8adac6673b77885a948fa84438ee57a3eb129ab983c347c9de5be822954d0f34cd4a3e5ab5d2fa44ebb0520e79d56224145b96695d042ce173d8089fc1485a3f01988d520e5660aa320aa6d5c82a23339489d95f052eb111de67a56f31574fe0b1316e67c1e325650b15388905ac9646060b8522289a167dd7549928ed1f34d1db49494769053b69a9494d5664b130cf295766b91195aab070f667ac66b9294eeaa445494dd3b4fbbe1a9d))
(br 84
(k 8 15 0x11f22ed50a697ae48fd4c70a3e23ede2bdaa2bd1f5ccf4959e67d8a78b93b26e5ccad3f102768b77dd26164f5492bc67a84a9c7e0f1d0f32861647ca18392b28457aaf0713757c4df22e55382cd45797d6589d54e3f3112a62953526aa20eba8b74a98b1d416825f6625867b012668f853282ed4bdde505317d887274a992fc8a44c0a844badea98f99b94f5cd0531858cf21676a7467d4ca0ae62e142d52e627251229894d4f5f289a0f192b2aba32928cb28441dc29d23f75a6961342a147e6a1c30b3bc67c1e930d1e651e26988a9cd49989d47ede1cd7247ea7418291f5f44ad8483d4d370912768fb097332d1f41ea628d579bcd4b0a0f3d2faa9cc602564644a1b48b1246b2a4a630b1731713ab4973139288fd6442cedac8a135d2bb4ac34d1ae85d261a2c298da49120a86ccc8b9e6314ee27d0b5732ca3c7e335d)
(br 72
(k 6 10 0x107217492164a917a4c348589f47e0b3d1aa8886ac2df33110d378f952af245e923e50d17e58a0b0b216f3ac90b45e6242cf388c9445ca5829173cdf286a0f19)
(br 153
(k 8 16 0x6a9a480a1b6d323311aa7d16ed7113679b6495629b1665b92b6ab84b93228690d32e2244483d54d5415c2444c8cc47d35c889629b2e4aaa0a6ab84c240591323111665ca32e10ce644191f44465bcc65cad4a45dae33ca14d90d5c95f708829aaada32355daaf256569e69b35cb920ae13693b1e69ec14fb1ab4121b5521a85cdca9c64b642cf33bc79a172b36d47811c29e91f4ad3d82a621c2d5889134464a3e63224b4d86da48891134ada3e6623e8956b8f336d362528144485cc54a4c5724a4954c5194f5c279)
(br 81
(k 5 8 0x21d0d24a88a32f324afb1662fcb35290f0b09f4359e858f94ad6f130a55b97f07)
(br 171
(k 8 17 0x41c439b6772571f2aa92a1a70c448bb2c4aa848090546525888b93b91765942191e64352929907ad9da256b78990b6b9364157245cd5708c48594a768b365942494a58892b8fda43bcbf3b91765a3e4a54220ea549623990ee3e5aa628fb928872dd2a611de27cf35b95a5f8db5c9e427e165f9058f9073cd9e26dde21c4d9ae692936d203311aa7d2e48b9f2e129b0d3090545d314447cc9483c64a6c36d227cd73cc5bc041bd02bb0fa408f34c8ac41602888d5415c39921ac2901629016aaaa3e64a445414f60b8110b5b8834c984624a519284a6a331122f01203311b65b9665cb84f25b2524bcc0d05298288b9663cca5aa4650521a874a89f2058a414d528f114c64a6d)
(k 8 14 0x255050f394a4ad512a829aa5552524b0524ad518e644a60a506aa6294792941445256ae048892a3860a6a9e4aa9172dea9947b0c16824ec7db03612df019e913989058c90b47e4a4ed1f20e82917a0c05311ab1110b58a232543489a57192768f8cb47e8245cb322f3d80a6241507296224147cc464a3cd078c94d868ac65a3e5867a38602988f392925296224ae1a3b51f8c834709aa629054057e29566569055ca14b769))))))))))
(br 162
(br 131
(k 8 12 0x1655cc146789d4a8a4ae458a6aaf162a0a955226a951e6a9aa6031f09d828cf2833513a2ae8e274a9b58b197c155e11f3940543130c39c8779534982c8c629762d5261629d12359153411e66bd4d5e3e67e24457aa66a2144e92661abddf190bb2e45ca850a42cb9465234e88f29d6a33c33d0a8b19f13958851769d272b52172b1235acd52a22650a149d77ca4708851c29db28b91622ed4b0520ac315354b844e90acf8f8f354c5f9538fa4c58986274cfa0a6a33cc3a9abc5893aa115e508b9488d9d05515853b659595b5445d92365296548812c57749286470d)
(br 137
(k 8 14 0xc3284d3886b0ccfbfcec67d3c6193b678f957cbc2a60b1f26a3b63e7710b53c6069f876787da84cb1f27d996af9792f8fa5c6d85d96261abc5a88f619f6a116661cedde13a97abc8ea6aa1146b0aa33b1355455f0514247676fb67d1c284fb1f30d67cdca39423e4ed9b8bb0ed57c063e2b4bb2865e202a1202a99c94f3e4989479c9da6593950cdc828bfaed399dc7c7ca732f4e94147d2f5aadc57e1a7c89d27f0d1f28ec056e1bc9d996f9978912158651c86cbe16d7)
(k 8 15 0xcf2dc2568215f415488fa7e9baa63b010a742a6a2de561355babcb92955259cb723e4756ecfa7891a38549dc67c75239f94797c14708a9588e114ba944861ac4a5c289729b7735d675f87914da0e045ba965630c81102a8b3cb2a46d7a788fa5c5495e5aadc8ea5691b5e7e2a49dacea723e9723ed7978c30bf49d94cb5266f0d276a499624d499ba5e293374bd6e4aca7a8482d253b6791957cbf119b4abe5fcdcb98b7b2923a49194ac37acd3565d3c7ccbdaf0b1e62755e2d5239d85cc7c95a5c57a3a30cd3cee3e3e53b91a9c3cd5f4782849a77192772520a6d8b15a97229cb56199f1f11d428a59b8b352daf231655391d4b9af2f86bbc2bc97172a72ea4eadc548db57c063e92897aa49126b0142e3afb)))
(br 156
(br 131
(k 7 12 0x5bc9d13567a5eab4dc9e95935d571748c58d72122b9ac85dade50572af55e263855991c145b861c5d5645e6e2bd1f0119e9a9de284a514a8512ab5282a68cf35eaa9d8ba472914a2ae6a77c6452a923e5296b93514a50ca69f0d)
(br 125
(k 5 7 0x13147c4899e97c749d95e26a971429dd1c47cdd9e2774f47c8ecdc7ccbd6f13)
(br 137
(k 7 12 0x1663144ed1e7651c61aecb150b3ca386f274a58b98f2c31751d57196aba5e5eaf14213aaf8b8cf2766e2849d97adcbf91730ede176a597b5c2ed1e33d3a29aabb6c8f96b3516b6b86bbc5caae618b19d84d68eaf67855abc6ab1433d52b12ae244ad57a762e32c5bd2a2455259abe5f0508d2c44e96aab28ec347d5e13a3dabd1f0d5aea9aaacdd6e2ddaf01)
(k 8 12 0x125a7a5f051626194153d3b30e3e53cc39b94f25c8fa7661a9e5e22d2f23fb523ec3252255635d13a976bc34434db4ac91cd63f010a4b84b3cc459dbd0d13ad582857b0d3115f3b808bf30c5f9870d1865b93157be5e62a5292825891a9d0549bd569487f4bcb74ebe465a925b51dda8cb2dcf9b98b95b53bae9870d6bc5c6a96a4e89d95e9112298a3c91a764c55e9d4a422e62aca764c63a52646b9829171362e4a1488932bd531d1e661b5c5c85fa6c4eae461abe2e25eb16b8b524db71e76f186af5392f5b45897317abcec6b89d94a3a8c91d97d3e1aef))))
(br 168
(br 84
(k 6 10 0xb2aaa2e66b131af231318fa47051136b8e14de3f012626a8d785a272523e35df229ed7858d783867cde271926e26b1f6ba763e69e35d258591f53e0e35dde2e7571db372031f3bc77b3e270d)
(k 8 13 0x40498d4c88a3ed50a5355f223f354a9b659aac44e222a6f98ccdcaea4a44442c4df2b90abb5c5dc7c61a26ef17f075891f6345dd74319766d9668552891c1c91bbd4229ef33bd730d216495f61c2829f71f42c94a3f136d867a631329b2920a2beba53e7b1948df235d114646ba031347c88c1e560eed72333b0d794d3c2e74f6bc2ca78a6cfdae202b79b99b4ecdb8fc4c2ddc22e523a7c1e1a47d3b1e7192531341c83a2644e770d77a745fa3e6b8773e60e44d257791149476a530d10b6b92983886c65df814290121af31016bc4cfb3bc4a69e6ba27075d8f935d2f47c89bbc89c1e961af0d17e6bc2c869f31315efb3bc94a224a54f86c1ebab5))
(br 90
(k 8 14 0x47d564d4a9a0870c5e7b014c4a692b9e8bb9ac4441cf99a9179ec6479c946ba265d913a5952929631df4f1df3ba48b8d26aa1af112e654d269b0d1de3e5074f63298959117b8d3535889172173d808f344e4a3bc52b5ca69de35e83130eda6d3e1b69095b5c94d3c94cee1a8c90d88827459aadaf011492ddae2de770d3e62e274b71ae2de82949417cc344ca3e30dae4dd171f3294d56f0189889c04a508b61afca72ae8888b7985fc5e02d78584ebe4928d7a6849c5e830d7790b445f6435192027c89322c9594b8454a1a45d0d94b5c8c8e194d3c8894a51d3594c4e0f5d)
(br 84
(br 174
(k 7 13 0x1131733d276578915c93b2ecacabdf3351de9b8af1665cb5c67a462f3120e9b93d10262d8440d4ca0cdc5ba7698aae2e4c656283358fc0422f05808e13e6d2196a5b0857a3ed74ec5b8b7295ae33c4a94ab75da5713a08d72fcaaceca0c7e930d2765c9c22ec8fc14ef3ee264bc5591e9bb5e162c61b2521a2dd0d09ad3d9623eaf0b16f076b8cf19657dbd614de2610a45caf52be66319)
(k 8 14 0x10717270aa71f227171998f92b8bcf415f134ed5644d72a98b735c5dc1d2b7ccd4898a9d963e15ed52ca9eae4ab8bcc42e4aad853726e24e7b177c89d926ef0b9679271727645bce0a2aecf47d2f1de97a6b137d8afc5c42942cf276bf35e171d11e6293f45eaa4ed131031da09051978bd56622c3179ec04828ed8e8ef44c9fc2e6254c85ac483dc479d866a42e7b1913a6ba6e53c77c4d0b226b138879c144ddaf0b1726ac4d2235ca7c2d4227ef342e63252265865e5e51d3b4cac048f9da2560229479a02e112e9470a03751428f8f935e569da694d92879b8489aaf610b789a866a42c2de2ed753e9223ed70cb8094b50d7695c4c254d5c6905368ed42c76830d))
(k 8 14 0x10123f111ae95c648fac6255c21735716f4d464b8c969e1af299dc348096e2aab72227ccc498ae5e65052912aaaa030d10a9dbe5af172d2a099b948af4ac5062e4fccf5dade0a47ca095e1f63e355559badc5bb5e021dc5cc5c51a6e2462e97abcb710a92b5df31326e25ccf708bf488b75285bc3531203134ac7cc64ab92b291f24587759c95af0b22298a4a4066e277114965e2b52b8fbec2be322be5225480adc56c4c5fb5c82a52b98b889c443851635d2b2995897ae452adc2556ed72c34f86c1c8f8a3ca53189a2e838d717658943292766bd261a4c632ef))))))))))
(br 131
(br 125
(k 8 13 0x12d2449ec844d9433167a50c95d7e5263d67ad82b66a2f536cf23c5e956af9696718a8b1497ca56724d4a70aab3e7a3e6b72115b67cb462a6b3954c74909479aabe4fd1f24248656cf529214fc91b547ca4254656cf5c92b57c82c7c8f25290cfd862f49097aab2863bb3c6297ac357d14438f92f55e3e51e30e472711dc78cf458a3a1cafb392d5757a4e496af49caa69218b2918f67c7463d9e47c8e423e67f4f)
(br 119
(k 8 14 0x14525a5959e15242e42a521a96ae45eabe8a1f276ae5132be9e136cf93d0467a725c54a57867bb62693cd4bbabe07d3b50a2053aa514236ca54293a504b19cae4a1abe8a21667a146da74a299e1f543afc4cb98b5a155618b45afae4afa7852b3e4f290cf489695498128ab2d865a244a99c973b588533c2aeb74519f390a142cb4a2a169eaa6822f49726f0b25a58e6ecf19e36d0a489775ad52ab19e9cd7e9e0fadb2430b10a48aad4f1d1261530d4a53976939ae8b92a52d2f31315363a08a550d4e272a9142a8967a2cb519b48a094f6328a5155f4315713ab8af1068f226cf1da49a2ca195f4f23a67a9e7d25a5593552a9d2217219ea30d4b485c656a0bc53192e711e4e52d64a0c49afe673b)
(br 107
(br 84
(k 7 13 0x969332daa8c352d27f19738a1c861741145a0a7a2d53328e1a968a536ca0cfe333b2663b50b868ab968b528b418cd1ca78bd90831a9f4186a932316a999469189d9565ebb65a112810fabd1ce28e3e22d7aa5908e75046ad14abced138ccd421ed21c6725a4b4a5a2f68a6112a52947a29f6821cc85d0d134592328cb3d0e9f1d)
(k 8 14 0x5149195d404e2143291632d3fd449494f4fcc64fce2244aecb4ff432769c94923e9d94a3a4a65b2728a5aa5a1636548c6438902296729690b2e33b0a51fcee4590b4ad056a2549d8c34dac485a72a54895110305293651da1c6322bd37414ec34589512852d46451a3e4d91f52c3447e52955a8a2c6458a541f8ee30e3e57c352335135b488fca519ae8a1cfc47c35190c2408e285a292948c438e28511d509e672464a0d245acd65abd26630c4f6e2bd918aacf4aad149ea5aaad0c5554b511aa61a6e525449b2daa8ca4b6aa32312a5294bb695522e9e53d47a2c2e8253c1868222cafa7d0c45897a7a6e3a15e55af4b9102ad0694aa845e91f26d866d23e47a262951fb68bda2ad44587752902919ac84c7aee58e822d51da385fad4919a96b51ea263e4f2b))
(br 103
(br 69
(k 7 13 0x90a6c6a8632429b509624a494c8c429630d26b395c8bd1dc4a642792465050d85a1455a7450a454a2429ccd44d55290d044dca55f450a1a2a5a9c89ad14549272126b3915e54cb68250c42a6d871d0b99aa162149d388ae9249121b335488128b230f2c350d334dcec19d4a578afd0c7ca874b046a1c8cbe1cc54c8cee30d1d47896c3494c84cfd7c91d2d374f2925a4912ba73b1a86619494d64727)
(k 8 15 0x26c9aa922a6ba7d12657a2648e7733136ae8a313745868a9147454e454a466aed1024e4f21cd22c30fa30cf639d0e2bcc311d549f4be2149d1ce7f186a32991d1474b21b234d8af1758e82fea59328482d468b0d2664758721122435724dd5e282958ea4f3511da094f999214d58749c798c4389d24d7224c42a1ca51f29aa45da5c42255341129b892da4d3c5c89189d74fadb1521fca15c93b243234d95e284bd0a1909b44649b909e4a29234da1491619514b5390e2db2f4a2c341255244d23357684da743fa149121aa4aa4fa62d7312191a6cc5ae689890c8d37b717a9ae8e667713a4d54357945475365c8b0c745693a9cd15da2c3454e4b4927a2d056b24e9ad74fa58d5112796d7c8ea6b372ad8644c54aa2a1d16672b))
(br 115
(k 8 12 0x256b528f212422568eaf10d2f68f1f2e64d539af8b55f8a32d4a74ce3e5cca39f9230a56dafca0a531f2c64a68650f1eb3d7c39965a1a673f5c8f920a13e8e4394e4ad2951d2f1f2529a92251e433f6192b2a276cd45ed1c9aa42486564867f4113a4a9415eca55f45106a08a73bace4587c9163e6ce959525faf854a2d7e27aa728ec3286485234528651a82a91da56d86a0ce67e31490d147cce49acb4a1926a957c7420db6b38a921a8b5f87728c9aa525761ab918a4393953b0e3e544545077328a5ab0c61ccc2797ea39f9354cc5497b6717a61a668b1734193599cfd5f3b)
(k 8 14 0x4b54925b130a33389f3b14652c9ca48ab48ede4a5499387728c529264727d3c9dae62d53b49d062d49dae5571f16a08f13429738f8ab5ecfc28c49a26ab48c8e359fc28549a28a39d9239388730c31a2c4292328e5a58e92466765fa786324628d4fa2ae451c7441923273f93b15761a4e18ca99da0c48aae3e57c43abe83286a33269bb0e7ea71165254e24c7d24650d26b92831da2885474b99d89dd8c42c8c94d0e4ebf1425fd062fc79499462852d25a286864a49f4f0bf3f6193f2e74f12150e9e5fd14a197f2d187398e843cb441cfcbf2927f938b524227d3c50cfc3e96a7f89a5c8c95a316724d519968ad2864242d351c522244a1146c525a5fa7f351265eaa63a29cc32be3a95f62d3c4891d54cec4289d94a6a21c93548fe48d8b455c8ad2a4a11ab4893a4b12650da4428fe771529aae6268f))))))
(br 119
(br 133
(br 84
(k 7 11 0x26f5126761276a28cf5c8834cdaf4127635eca5457aa0d24515c2768e12068235cf927aed1ce20d1f6bd054b21156133a0b5e8a35ca8a8a5067aa59dc6455cce5dcee2ee775287729d361b6831c26f4dc41a86ab6bc94bb8d78c8e1908d72445ea6e4b3117a9b86f738a5314bf3b851a94ce54c58ccdae5393d4dcb12669bd84aba9f4124aa7d268a2944a9264f1ae62e844aa0e431d)
(br 78
(k 7 12 0x7551425d37a789339b6c94883a2b2449b14466524867a19f0d1db212ae49ca68a20c34a9c33b3c73afc51642c59da94a28cf2fd4a1bc92b3cbf9da6c2fe8a29f5188a7a386424f4a794f4594ae436cee314a296aa5292b926d2e294c926d4e5766f31242142ab76897c8446676ed2a292d954a4ec76c9562554a514252d1652d7)
(br 90
(k 7 13 0x224a10752852ee12da70a8a44676256629b2bea2a62112a7283454c57a5451127a9089192b84485c21c4895e98c92a3239e42752c620cce20c67b7877abcedae25d7ea52869b87326e7a494a5a28772fd729d897294b92449b98a4c4484a9cc8ca4b53282496de194fa832229d87192d0dae3858aab282143b1c44a9c649ec95ae54ce1a78d7a2833b5cbf9d84d923112764dc9662b1)
(br 72
(k 7 12 0x1d44eeba2bf5dbaa949526606f52b5ebb351ae64c94a79ae9ed54295da47d4ec52328e9254849dd853d2b54fa1899b9c92d2453a7f3b5f8e722c389ce4bb245c9c2afb6c76b1526204931aeb13ed14908c9929214d4e1a29115c89ea9ccf14abf9d8f9496624443a95aab2664d4a2b7a86a521a88ac5af51)
(k 8 16 0x9328ca4a32ad06792a844b94653d5a508a33ec74339421f38d70919496a2b08a7aab815a4b1d46820e27d2fe62a514e7699e29592324ce324a53e9265fa6c17e9729e52868a7d85418eae49793b17b254670a4f686284fad72ea3e91235c7d509452e555568d74a8a2a8470ab4508fab9368e70b24f47314e3ed3cd239ca70de55b5d120ae55b5ce22ccbf40a944b897a086333cbb9dc55b5e9e53ae4950ed708e64744bae44a9a69e0ded744ab46b87b294abb68c941a3ea10933e8ab5cb150a2763f929a2a5e25db64ed7e4cd9e1c33b2671d4a5aea523a225929513b11677528e13eb149d9296ba846d99ead0e735e6625ccfa794f53ae4f321)))))
(br 134
(br 173
(k 6 9 0x4dc9b92d67945739a12bd5741282488d75acd4a2a663ce425c56b9cc744e59e475564d5264d49ac9dcf5329248549ae8d72e4a0a4ea1968cf556732f)
(br 143
(k 7 13 0x8b24c5ea5caf0ce73a0c70a3c89a54b2aa25052f1b664a0c30a5433a3ee66516a4597749f76c5963156a5d4cd625e26274a0b5c5aaf455b3f0a5044d54b452baa8cec589416d9c288b5ca096abd28299b3ee6770db4bcfa284a0aa49d708db4885196a771fca7085a09045a94e6497a832af335294128b3516a99cecaeaaf2f6b89aa82ab1ae7b24d5e8913a7093548921283455295f19)
(k 8 14 0x5c4aaa8b2f11d9cd4ca296b412aa4be42283732aea99dc97a829b0cf97d868a1af2faee0cb895d9d93b54d4f559372a6ae9dc48d85192429cd3db62ae909419daa49da759e2449d64de44ed6190941ae93b9c89da83212769ace42e6832d67dbc4ee8a5a4a2cb4a0a5a4be8aa925a97a759f6529e35ce11732db2ad65dc9fb4aa51266b9375fa4488a5b572e34517a2954558ad6764ec9da8ab514aa72735d496a61da92a44528a5589374992551556b59a95714a708a55cc84a79732d1456b94f0e79ddfc6dd2d4a5cad4ab851aadae5ad7e4ed375eaa6835129e63e8a516cab59673cccf9a96f15754b3ca2bce8225a5c9af6725aa0d5ca79d8d74fc4bd3c4bd9ca0a5b57a986f2fc36cde2e57f5708541b5cb2a5a385423cd265ea5c8ea9e5f33)))
(br 125
(br 103
(k 8 11 0x4f52d58c9c95331143b7c74a5a3e24c8baf8a59fd149e8a998893a2a3a25a6d093a8a449fac721126a9d16ee7726a929654d65a4bd53989410e64a913212eeb1cb63a15c4b63a77a78f927b1d23a96ed4b2e047da2d5ca189125893c585347ca1d5ec624c9faa7972437789899a736f2672d2264e9f53628b43286a5e3d6b1272f25f53a7a5c5a52d8ea624b68a1c2ad28a894af16242a4c753514b41b18afaef1d5069f37)
(k 8 13 0x2754513af32432f28a810e1738fe10ae10fb1d3b8852744ed4d2f4b94eab0baa2945246ae4766e1ceaf338a519c9aa5f571e6a7cdcfe2ad1d23a89941a7d4d2f4b95329448c74ee931c29893aa891d9c848c7437ca68a2429ccd4a2ca54179939246a60fee729c5092226d3a6f9789128aa74dd560ca911c42ca1454d5e4788eabdcf572824851d7389b9799c8ea624be8aa7cdd26c90e7948e1928e18e9111e7255a91d4d4768dee72ae739563b47725d275312e3e8852d5372f9689b12797cb4516832513799a7a5ae8a96c7552bd))
(k 8 14 0x214b50ea9d0c2d150a484b15a93a4ed52a510a5493322ca7a2abc9fa8a0df652d662978e19a8e749c98a9e76910c97392739e763265e5059e49a6c3d86d13657553428953cd5c98a8cae942919695d17f1d26ea4cee4214f98a769ed74aecb5214e8bd53c5fced6a5755523e2155da7c8493a622f676b50a5aea74a7a6233d4f10b515c95e53cbd4dcb5f31124a76813378ed47c49adf516d8b55e86f14564cec5acbece15c7712a478fe614bd3baacbb86f1de76246a6932aaa2cbeae294af13a48b3c4893aab1296d99e9314a48cbd2e4a492b3c5aa8b2f9386f53c2835f23a96772a62bc7fb995117b3f2534f59cde54e97271b652c77578ab3f8931f488b1e59af4a2b24df571519692da28cf2f6ba32450cb521a08bd24436a764a0fabd5aa5de713))))
(br 125
(br 83
(k 7 10 0x6357c6192130e7e26d3d57d14558de24367af8a957c744dabe484a99fcc4949394863a4d662242bd30c549671d0ff3157cbc9c8a914b35a28a998c7c7ca824f6920ee9f96687a387f2a3491f33f918a9202bd1533f17a64ace5e2f45e98c26df24a9dca4cfd8727)
(br 87
(br 147
(k 5 7 0x7cb244768abd1439fa56e71222c8a110e913b92d5e8914ad2ac31f24b4a95e8872f5672f)
(br 143
(k 7 12 0x1e76726a9992f4d57a62842af5862a56b44490a946f152a2cd6ae2ac4ab0ece7728a54854b84a2b164224d221867722c9098a33d53531f249caeae30c7c9e75328b2fb3a1c4957a388e124e6a2ac874bd8a9726a88a5f37)
(k 8 13 0x9b54c54d52871264da5c8e9515268357122908a94d68a1e6a94850e3845ea6d354b95326b3124a9ad154fabcfc7c8be4f423c7490cc545459211f33124a9ad16a663c9ad453323b3d95893292ada2ca489b98879a6cada2d4c61aa217d3199caebe1219addd6d0a930e6b6327a9ca5b1d2fa61929649294d57b45b38f92a490cc4909054857a4d553459fb9c28aa98288b3432b5263a1fc959133b91343aa682242a93072d9a91d2f4629268b26656a55cf371926294f2b52b2c8c53b8911c4294ee95b14529fc9b4a842a9464a4c42a5a384c548a1d6626ce111224c94d158a59c8f3889529e854dc8470a8a62a6a1626d215372d5e8c52f4b399c25962378c548556774dc1ccee2958a1b5215ea1d532f)))
(br 103
(br 84
(k 8 12 0x499cc4e8e14c526112e1458e14c5365f11d4fd366f23a9b9fc498fe24c8f53e6e26c59a567f12655d143f91f33a391c458fe22c49ae4459f445a96ae1f4a7a567fa399c99a463e4a4b9d2626cde0f52d495214086f5892548482a0345528932ae9b29458a46622c73707d2f9372f12babd3cc7a56a9a93478e94f4fc9aa4b4726a90cde267722698a3a2f4de47c4f2395f256e7282bd5268a50c73ab8772143cd5c7390b452d3132e49ea8aa18e71d368930db354944da3a85092a523a959087709e9f91c428ee459444990a6f48891b9c56a4c4c67e95a14fe87)
(br 78
(k 6 11 0x41451e672d127451f29facc24d6645cac5d65a2054a204b3a2c84408da296421d513a89c49fa9228b2d28f4949450c4d317c8abd154f4c65625c47a5f2d90a6c4e67e4ce8e48d299084bd3e5743)
(k 8 13 0x51cb90a2a110238a86bd2a270cac1febea8acc329120d29b4a89b508752555a284444fead0ea5c9255094f5692a9b368b95444495ae11425295b4316f4fdce50d2e4feae9b428952244392ab310ead29e294e2a11114b8a573a6cf3211429589b545662148b25495a8eb33c8e74de43390854855a5898f4ad421727fa8843aa74f4dca9d1e862c49ba8450acc5e9e456c866a2661fd0e5ad534b95dabd3c55ea655d672f1c2a186d5e9559aa562e567474dcb44793626c38a5c38d1c32a1cc6112ad0cab12c9512c4a13b8ab10a52c85021dc70c84319272b459512a2508a196cd43b9372113618d47a1a672b4a935162439dc439c3570e1908b9a8a6b370eea295196d1d6691)))
(k 8 15 0x9b18651e5630ede7f10a4e4ff5f1355a8ad969639cc7c4c56a287274c672a2cfca8a8a2729b4293ac510a22522cb1319c89ba293ac918626cda30c9b3189b314ee26c9eb2c4e8fec92bab195f8e929a2b1503210871be7e4765e8f9294c494c7d6a23aa123ea323e31a5c708de5165e9b908589471f1372f96af41dc9d2429715a878f9210ab90ddd6d9f921378c93f93f2f55f13590a968a242e126e6257e3a3248faf52b93a2c909514852d8f8b53f85f2b4829dc971fca5a287f4d4afa6e621427f2432f8e91f4fd491315acd496cae4e951635b60a9693d908cb25ab920a2f53d90a968a21cbd4ac9abe52d93865c8662484439432fd7c2f8ee2f6ce95cbe3aa9))))
(br 133
(br 107
(k 8 13 0x4ea6b5110d496aea3c843b90ea90b5868e748e424d4a0c8470aa6de7f14e515424352a2ccdb4893b4e8bd21d5254d5128b0d2764ed5a4e94321142a9379190a9a2c355d13d516464c63aa38bda0c84ff4f1338686f9e9354645a9533da38bd9b8bd939330ab3bc8491a66db24353a7a3c504b2d868a13ba0c36ba9a95d514b6a77192c2aed3ca2a773190cbc86a825057a598db524b32929b9252866a59d452249ca0d449ba3f4529247d2fa2c3493acd3b052665992a4bd424451f54c50d24a8a92a2c34a4acd6a4f54513ba8965a2c349996ab34893114345544a493b15751a0c349390d97acd3a53c8fd045097adb1b75d24ea7a3f530b5a94bd988bd9ea8249e3b495498128450ddca4ca44594353143b9ceca4949a2cbc6ac7c61929438692057a4753b13b2952d5e4301)
(br 83
(k 7 12 0x912d49d2a4a4a6edb13320e924ede6bf0de4d5211865290d48edcee14a0b26fa330e5f8ec5edcece0ec98a7773a98914585094a30e034528a416a7272a680cc5b71f0a5939438fb2c549058f8ed2fd4a28b3f8e8afc8452cfe7647ca907f90bb662e7)
(k 8 13 0xb99dccb24eb32d66d9670110da7bcc4d96665be44069e53eae2029b2bf4314b1f32d2f212629a9b65993329ef907745ace8a2af4f90a443866e939217984d9734f2bb1f2af437ca74a18cb338bbd3cee2474f50cafc7d0e32caea6a7720a1ccee879b9972034f4dccb15347c7e4ea927e828afbb53657c1473b52a4e8ecfc9ac15964849298a7707f54922a2c163e26a33e0a4cdda7732e6ee710e9f84393548d264e4ce02574a98284ea5d2720b37679512d44fc40a168a2953a5ac344ea8224d6ab311fb3a8f21091a489b9dc6727687428a519cb3a7e878faa5e626ca28ef0d1368eaa42761a276a2d048b2933354c15ce49d2111258898ad522f909bd260a7caa596bf)))
(br 137
(br 107
(k 7 12 0xa594152edab39692a2b4db56724f55c29dca8cac33ea20ef3b4bd524ee6a93dcc5053510f2f54d845064e284a0a16724d4295b7514895711f6dc9d194ec144feba58686434bd2cc4e97a50511529c47fa892f5064e5941ddda4fd576dd0499c74a88eda0cbd5301)
(k 8 12 0x4dc4d5da51c9b3793b92acc2a4b3a3921a58afd1cde1533526a599fe6e4852e772323e457e8abd9392f4b98752e8f5328a1bc4ea5d3728bb736927514509fc76a8e52aa6ea2a63a28a9711f472d2aecdebf3f0ab8f86f5be9e2a4c39bc4297b3f0ad37c7d0e27490cfc7ca034f4b854bcc4854154c04282a9a29195ce67059b843d7c9713a488918fc143ea9ef326b0da38378ce7b25a870deaf9fc48a5e4edb051553059b843aa4f94368e2a47f4365e1fca3be426f4154c163e545392d2a92d2a2a7461a4463e8a244de2cd2ef92a70d938599454853faf92ea5d1c619731deae4668e26d2f2f2e61debe3143fd7e8e5ceae4bc7c96876a3ea913a439626db494fab9412f5394b437a7476a8ea9a293f1bcc7dcd4b3f8a2be4b324b3548c9de6af))
(br 121
(br 134
(k 7 11 0xb11664d68aa509da7840d3d529aae453d531d0b3b9852a775727747a7a6c54492b84a8ced458f8e14db9cb38894663ea706f599677394f29cb992eb397853e6ca3aac5e95647dcca29c2978fabca0a4258ca9998e154499aa49b9d91f1c2a8aa48fc6499a825acd470a667f1269ba2853aa63a5152f1227f28b191622cc87708e1a09338eaa49fa6e9ebf)
(k 8 12 0x15d26c9394f4db3c4a9474bd6651d1e53d36af28aa094f5aafc4eece4d52d8fa5e4c54593a9ca8a4e17a30d454117e59ce50a47c8fb6c8fa544594eb34891f36cb34e8a0c7ca4ae48ca945397f3b4745988f17aa78fc9d530528276ab62ce6e1527712754a6e9e49e3e25e4bacc1be4e9b0db1526f3b92747c7d5e2a4b0a9e5e95232567272822458a2f64e54c7d4e36c52a6ea913621cdf412ce54ccc9fad43f9528f8819ba9d7f0123e7c966202cf24f5d54d359693f3e53a36c9dafd6a33cb1a76aec7e4311))
(br 115
(br 130
(k 8 13 0x9b102a50f2ad2e4cd961a1a8462aa229c6dccc5ea8d421a4a0ab4999c2a52e495a6ea142ce46b88b436c65bd5b43a6e49c9aa67631b67c8d74aa1c6b93b6dcdea2255333b499a3e76d8ca89db3714e435da87a2a4470869384a9d5ca0da4a0a8c91939575a676244db24ef9a88d71230d286f99c99b1f49350cbf1164acacdb17ef9a2a74ae963293392d33d9986f4ccc99f48b2669bd749ba67514e68217f3309d95a6f41136539415fabc2fe663e9daa50bf9994e4352ba0ae68a29c45a822466651afccb14ea0d0d379d89b28a7d15ba98bd41a2c2bb43b4aae50d3751a8b419393d2669ed0499d14a0ce63aa9)
(k 8 13 0x4d45ea635d2ea5956da8a4498a764c53b5884da157a594a3a6a9156cb4aea4a9d2ca96852cd67693aa49f967b2933a19255f823b0cb2ab7412b7254d8a551d9630cbf2b73f10aaf53d148f943165afcb6622fc9ad74a8a872d939331872d8ec44b2a8249ce12bb3b8f9255744eac62f68b41286a71869dad68e214b52565a94f6b18632d1f5a94f7927eaba8b4124f5da8824586a1a0c67953cb8b5d7ace9b28acb28aa7ad89fa6f5115348cd49b8a92763251d2f3b9394ddb4b3935579194d65e4d4b561d8c9c9371d15351d35a8aba4be73272ae5bec24855524ea39c93519ea313757a884dc8557ae9395056b3b0a9a384dd5cdba57474dd9e54cc4aa527979411356bdcd2b2e7619f8a91269b57d15db0d))
(br 128
(k 8 14 0x2748ea6651676a0aa45bcfe57d0c54d444790e485392834514699a4628d539da82a927a4ce76a0d449d921546e248d3bb3aba1bd45a9d0daf4f28a9c94f23d5223ca09c4a9a898fa18a14e4ae885a08ed50712afaa491a83512bb43679453148288b42aa57f371455088ea1498a8b3b272a2d055250511a891d4452929f53a1891aa490d0c3ed452b1dab323d9e2bd4f13b41123330fea75fcfcb295320c5997f3330e8a2fc5997f5f3f98a53d2b28ad714abf1dacfa89330dea08e199b5c5fa9d532f10e488a0d1470d44aed0c2968297aa5ae2a43bb0ca287728b37a89533324ca2a77435786f22c45a4ca0d4c979af335f89148448b143e53ba795b432a54f1f)
(k 8 14 0x91294cf09196a9c1dece5391fa39695164eaf23e4391f538a8a457e4651f57c448caa2a3947544a094f4f2a33b8f89d29caf33e4e47e5e4644787f57d1ca2a6b5712151d414eea2246334f0a1a75454e69e2829d9b89d2168ecf12208f57d15c29acbc9d99e4bd4e57c9ddb0d2a2a3943678d72ccaba9e4e30d4133c50b5c56a9e3e504504c2ad5f8e128a70b3c9bafc5e94e50c9ca8947545ae4cd9e799c876a3e631864593799b84439667f28e35e6e29e4f3923229e4e19eed26e57b0c50d74b2a3f33709372ba61b5c6a90f1f318f9354fe62d45222bb1f1416ba7e4cc8f282d79b8af5163ee131447eae50ed292a525067a35ceda88cf9c93f2bca1c7e8b274e8b324c43c7c21e6e9393721e3eaf08924491cf64ea710e9b9414cc274e6af8f891113411228142afd5305))))))))))))

set_option maxHeartbeats 4000000 in
theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2 := by
  intro c hr hb p hp h111 h126 earlier h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  have edge : c 110 = true ∧ c 127 = false := earlier 0 (by decide)
  obtain ⟨F, hF, hc⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · have closed : ClosedState 0 238 (0x1400105000000000000000000000000000, 0x2c1048000000000000000000000000000) := bundle0.1
    refine use ([(110, true), (127, false), (111, false), (126, false)] ++ [(120, false), (116, true), (114, false), (108, true), (130, true), (132, true), (129, false)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [edge.1, edge.2, h111, h126]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x1000000304000000000000000000000000000, 0x430c1049040000000000000000000000000) := bundle0.2.1
    refine use ([(110, true), (127, false), (111, false), (126, false)] ++ [(120, false), (116, true), (114, false), (108, false), (132, false), (102, false), (138, false), (117, true), (144, true), (133, false)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [edge.1, edge.2, h111, h126]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x104000000000000000000000000000, 0x410c9249040000000000000000000000000) := (br 96 bundle0.2.2.1 (br 129 bundle0.2.2.2 bundle1))
    refine use ([(110, true), (127, false), (111, false), (126, false)] ++ [(120, false), (116, true), (114, false), (108, false), (132, false), (102, false), (138, false), (117, false), (123, false)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [edge.1, edge.2, h111, h126]
    · exact hc q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2.result
