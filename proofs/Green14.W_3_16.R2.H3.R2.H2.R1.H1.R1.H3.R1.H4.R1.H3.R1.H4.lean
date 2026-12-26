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
namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4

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
    ClosedState 0 238 (0x500044003000000000000000000000000, 0xd1108000000000000000000000000000) ∧
    ClosedState 0 238 (0x5000c4001000000000000000000000000, 0xd1108002000000000000000000000000) ∧
    ClosedState 0 238 (0x80000500044000000000000000000000000000, 0xd1108001000000000000000000000000) ∧
    ClosedState 0 238 (0x100044000000000000000000000000000, 0x4d1188000000000000000000000000000) ∧
    ClosedState 0 238 (0x1000020044000000000000000000000000000, 0x15d1108010000000000000000000000000) :=
  ⟨(br 117
(k 7 12 0xafcac7399a2b4c24a50d2528fa5c3c599116394357c6c9fc44a7c189968f055c7899bca4285d3d4e2556e14e8f87c9c44a5693851a3e1e48d5e25466a3d6e63cbc9396e6389ca67232432b57a1e49c93a166f08f4cadc4ca1695cd54f37)
(br 133
(k 6 9 0x129276a6c6c5ec9c46d23211b23667655cbb49d1452d3b9091f24e8afb02eeaea6a87458f926db03a94593a9d1243d1a29c692363291a36d1532cb)
(br 125
(k 8 13 0x12358d57272c711ebb46c909372736355c97d2d1b15ebbafa3491a5e4e4e24e51b5116346c4ad1abb8b91b6b8e79b886d2e5f430bd9ba2e9b0ca3a82cce529126794a88fa372946841237454cadc53a5e4f94f236a2d7d2911e6b94f2f25e8f976d64e53b1b29ca536b28a94df4de122ab8d6272772ccfe25576af272c712297a7e46514d094518f234cabb3929e1167245e7a11b2144e8b6113e4854557a9f4311ea2a6f57ac8af15e8d11fa2a656f27)
(k 8 14 0xc7137ae93711a8fa5ccc9aa63392deae9359c92e53e97452325155523e6a2bd37a1c5c5b959a28a1d2d1e4d4b794c3ca5ad64ed4b16f45978c74dcb4d169a21f45a1c7cb599355af6175114591f4c6564dccb11f391972f15b579991f585574be96252b35551f9d898c44959bc4cdac4dd5ebfa1ea7d644a91eb7a1c9ca18598895666ea292986ced2346ca9a365666f43878774f4889399aac42baea224da4ca8caba4e9f8989124e990fe5ba6c9f2968d96f49e76a78bb5caba9e4e4d731e6e918a6ccd4b15f138f894cdc2b6236b09b9496795d844c89b52d1f570913c88f565124cd361e55c7f4653511e9bd0c9b0774cadc2251ead8b9432ccad11f4cade36db)))),
    (br 72
(k 7 11 0x4440e6c249ea3350d2a8d144c54d15f453488d3cda429ce60d275cd475c451e4d50b2c288c9d568915e5bd119ba6a98890bed0b9394522735689510d246cd495a4f45aed645391757447e24a24d62250d271d6512f48d3443297a24d1b5dacc6424f51889271b48da293329c8f08f99a5693d6493d163299)
(br 67
(k 7 12 0x9fc85294ac8b256990a3a2a2e2af154e50f0c249d15164e459d15331327e13273a28bb28e6e2665247b5c87a9e1fd4f311d636c7f26a93899132ae76464c72ae56af14b4ed0b4ad5656488912ab68913a78eb32d322cc4b1bc75c451727)
(br 87
(k 8 12 0x3ecc74dc4991b290e66395644e52284a94a4ab810892087d9551e2158f6d0d61ad421431124d064d454a4eab4784fc9d8e6a66e2879526b81949a49388d11a3fa2434a8556112552669aa4e69478f74ac99c5ca19ee9fc64459760e51155c9e6e2349916e93c4490ce489d5c4e62693d0e535917e638b7ce48baa55644e6e4cca794cc4284952895922693a1f331b28ca528b2721f6a9b8ab317468ad22e7d9168d348655883986b32a54399668d1266d1a53345)
(br 107
(k 7 10 0xbb26b4b49c8c96249d2f4c851a34952c48fa64e745116518a33288b264a727ca339cdc5185192b5d458a3a78955390f55c6921634d64aed15332909f37a2e53850db5591688d2668a28a794a66225cb127cd28f)
(k 8 15 0x1476b28759142b724cac858a8c44a7c9337d3c24c3f9f8ab5f8fe49d574795924df61cc852c4892549321647a84a9379194c4c3330b71570b112479fe4250d378ca5643d81113594c54594a9c94861a296d24f5923293d15312f8ab284a9348a9c1d0b4ac4fc9ce68b0e62ad6d56494ada2aeb273209190359063273a29272872934a6424cc21474711f5924df636c3f9751124c55a621868a4b1125088f549a516565452faa6a522ce8a694c86914f5598f6d17f594c4acc544d702aca633913e639574b1662aed64e66a0feab2849facc9c2fcb3284a346897a34a15593e1fc3fb6d321428d2552658d14e713))))),
    (br 76
(br 97
(k 8 13 0x2f4a0b65190c775a9f4912725c49a767253d3d535b24d4f255549ca919b69a45785bce55125741217496c87dabc73a8d7a4e43ee7335504a7d24a493593a2b95232526fa8a8eb1e66ba94e9f424e6a4d6826662249d3521f8926ad9a883f9af0f4cd1ba4893b9cd78ca4485a3631cc242c51c6ce635d19a5845e165bc6c35c634e98e47c3d2e1ce759af1918e91d44719af351d63ee76b79c86ccf4b0cd4cc98e55a36365194ed0435cc23cca41fd334edce7d9d7391cea9d464ea51b92bce793a9618f6f52c8590b5bc9db252d2711fb7a9693b6682226d9a88e321ec9a5c7599695a3f6f1ce8fa6a46a174ba49170a38dadc5b8976b9ce75c9e72216a523ea4ade5345)
(br 94
(k 8 15 0x3ad13226af0e3519152831b27337216aaca56e39c85599232849f6393931cb3898b3215ae2dcb39392344d3b53c759c73723c3db1c93ca55e7d2924e68e38e6a07f71abcc72ccde2ccba691274296127693d049dd25b24d4c4d0475a77490cb4b8cb4295f293090f1d74b1d72727a71a16a21969dadca32bd52146d90cb1a8ba6127693aa48d9358991b2ce4f990e328cba388514287130d845bca672a511e4f83e91ee3579463ec8f38d6691)
(k 8 15 0x2b443dce7b90e53945478a2cd4710e3270c7190b67d8de91a2ea95795aa513a518d746e264ccf728a971eea3528fb26ab6b2a691427d0fb46666a526644e4e86a2f4557aac2a5563ec99aad5e5141bdcf2759962d11455295e434eb0598ec6c9bdd65cc9cced27579f446d3311f39759574cd511d7399d8d90f753a82aba74bda1a8ba14972be4ea510f54a723654321e4e46dd64ad0f4a539372a1c9d5f456585194246d394e9f44295e46d46a509d938a39cd15aeb71d6a28a0c2ceb9394b266a9967275383d8e3351fca7c65275788f2cd5a2b7272b4af73825c732cd4a294faeb123528fa759063ad67272564ba727595e3ae4f455b891b5c9993335e6a85c4c3e87f4e95a50baca89295bd1415f134cdce285d614e5b15e9d8394185c9d56c7)))
(br 84
(br 102
(k 7 13 0x129252a8d15072364690259bdc4986124e66eb13a2e91a40bec348772ccba0bfb4d1551505313893123741a6824cf737cccfb15f1715f419ca9423d0728dc675ac452541349622749229694927121fc83d253b24cba45e9a0cb7bccd1715efb9caac5990f42d4ecf)
(br 87
(k 7 11 0x1c6cf2f43ad7a24eab6797f071764edc67588baf5f6b71c641ce75f8e35ea3c2153a478774ad174690d6784e99e8d4f86908a7d20e85272a6a355611e309134d171507521f7451f70db4a321ec9f949c4999d687a1486a2e2ad577d91394917a0ce54acb)
(k 8 16 0xc2e71971753cfb1764cd7a599f45d9f68716e07d5156e4fb2c8daf4b6a8abf9992b32cd4a1628636bd08f8dafe821558da3291adc8d840a527d5b5315baf48dafe9eeb19641cb33e8b320ebb2f438a9ebf758eb33d0f270823085fd14d21a46cc5c61408f2515494c4516d3a10b72fe6668ca489dc47d869a0a9f891a24f90e33d2e46cd2448f3752e94511e3089d237a912f29189294c73a59b2c59b3c658739ed575052999a2ebf28250531b4a324ce52bd3885b8695257f33065d1429b4a631706cc5d961857f41236d1a690f36268cf52908f378fa7dbac9fa1f31099a36b727d965e9a24cd7ea8ceca0ada46d31466eaa8c9d0a17a7d3ec5b8d2948b75d90739c29185575f97b33039d897d2f4bf349631723646e8a41e4f419ca942cd9e1d673aad7a26253b8c3788f99bad7e91)))
(br 148
(k 8 15 0x3dc30d271c48da2ab4b494b526fa3ed69aa93b49e7a50c38ad2ada2a944b95e89a4ed48fb1a54a2d271a2a541eeb716eab6684b9c471c4465887a43b158511aa8d11d687b2e7a855296117e29cbf46a32850fa639ae5f9c53a297310e249d3d42a957a10aa51eecd56a0407323d5e7115f3921f110bb2feaa9ea154a1f6a51965faac37a22c34e81bd874510a5f986a5216cd56893aaad49f47d95e5550aa55ea245d95a444ad4685ea3e8f0e2a32b6861ec7397a57a3c73ab64e23ca3176ad85875b35454c45d8eb66a62290e243e229c96439d867da66539e56eb1)
(br 156
(br 88
(k 7 9 0xeb61d144696f3115b5864e1c56ecd0c39887dd954d669074d46bade8a4501c93b3cadc47c9d9a4ad5f2d72722735a28a30e64cc9a388e461a4e7911e6952ec41d6b749d9a0d78badd3549e8a2368d1c46916e519654b41)
(k 8 14 0x8ca4e45c69d49f46588f618b73e8c349d352368a9d1758897513b5bdf5453e871a9b895a575a088f5f4619fcbec9caaa34bacd4d205bed6aaa6e256110a9a88f5bdd425cd21f7137d30a94678bf4e9355e93549c3f96193ea41fc5161a74fa1f6552744ea9223ed2691ae7d94f892a2aaa1b1109d524d22bc93a9f121750d276226107226a8d19639d091b26bb51769d3488bd553588ec45199e6597d5e89d23ca3619f54a0d2c30699a86993a94618fb93ab68a1a5896c4659d6c333d9a8914f5794153dae31d7d758bd2273534832eeb4f29e622367d3ec8da9c938d9aaa9224f7d23644e1763a126a149123cc4411f7d93847b1db59a9a43aeaa9a951c291135c99c9eeb415285797623d8e67c9c5299e342a5bacd435e2e938d78d8a7dc88bdd565a0ade8a4448d33c6399e41cad55c9c8899e52d459aa1))
(br 164
(br 162
(k 6 10 0x8933430ccb8790721e659fe86a8833cd2a52c6160cab15bdd4334a599b1bd0b7246ee221e5bb0d4f58d845890b1ceb121e75a258652e9e32d1f46e662dd1f46da2ad)
(k 8 16 0x484c3187b792e66a422de36a59f646cb742d43998c30c250add332333f52e822de42cb715ea319aad90a96c31862dd5630d8e2ed4b336fab7cceeeeb091a46225e95a509627d891146bd2b457ac58652c8dda682242fb23643d7a25d62c3237416b8eb5448fa1aa090f544ff43133448751a5231910a38e9a8890fb0a3443562b766db430d4342d465ad8752d965688db4466ac4a15b887dacdcafac2ccc8da96c327afbd291b13b430d752c2c68aded26c452e2511a8cec39d4a4e9995e8319854129d5a19afb0bb3ca9d4211efb0e387b0c71a9d63310bd999333dea246cf71d7331f675e4d0a2dd5731cf714a245871b4b88cc6c5bd5d511d6a896f336687bdb5194d46bc2e974f))
(br 140
(k 8 14 0xe3276a70cbbad3c335123343948b0c296a7dd54a4e9990cbbaa95026888ae144cc99b0d4a49da23ad5a53c56d5d9b750eb56d946199a53cc3296cd344adbadb523411863acbb143b79773355c75cfc61d2d4a5b489d857a1a430cc23ca94599d661a455a6a430a9456a453b352ea4cce229cba8eb15393dd442ab66653a95020e75da9e4ed4e61a94a7b35123ad4f1663ad7e5eccca7153479464855ac348893dd452adaad68d441a54a2942951e51a4712312910d1b4941d8b12a54282bcd36d186912e2b4885a8a955b3d)
(br 180
(k 8 13 0xc33ec37a0473b44739f6b122e45d625cda21869115ed113ab1388912c4bd222632a8c317a81186b119ad13fd0c5697aaf8d7b691b0de61ab522515a28d13a5e9a230d2217a8f58c2c57a2630d2a54448b7a3aedb414f57a2c6b0a9a236911a481b6d04478692ed4bba91ba691bb0d14236815bcf54a4f446d141c6de7316e9721452d2d3ad914a23d115895a15ac329467ac42068aa6a36be2cc67ab4679a2b122244562c3a1851a9447ac616514cd0354476214a94d107d4f54ad929a9ea6239e8ab15b9e490a9a334712b68a294b12435519b4d4f4102cb2b54a43ed632c66ab6fb45a19432c4a1d34b7cf447cfe23ea55ad1b45af99519a81103154f452a3e87d1487c46a22ec65b0c40af50d1962957658d14a2cf61689)
(br 68
(k 7 13 0x71534ba97a38945a690b7126b110cb4e888b0c1090a88aed4a4457b610a5baa9a3ac5da949d88d445b4cdb590b49856db485e154a2b74b15f43be94f27e4ec4453ce25697588db444d4f7196f4edc4a7a2a14f4355d4fd290fccd866a30cd15b4cd4d6aa2ecd7176c31ae6199ecd4346194f6bcd69a30c5edb4c6b32a55c67a1865ea4443d8635d4e68a94654ab5e9424e8214454a7d336a389)
(k 8 17 0xa324f415445195e50d56950c25d6aa38ea225e8228d0244c4f9f50a2422adb4389f43890a694689ed84719464456741111479475148af4cc971a2aa24ad1ba0834dc439ae3454f445d1f46eeb41141bad44ba53c6596f454d53d06a9ee242de2e93a374110b46e829112e5d84de48c72dcbb1aa0432d95227712068a9a8b79e9e6c22ea49f33352ea4cd024cd23518899112b8914f9aa7a4d68b711d63c9029aa7a18463a068b6127b511338f90b8dd069a5c493d545ba774d24f5116e4af12ccd04a0a4ea8cf50aa51aeaa8e39aa8a29f4d4d53d0a1a36a5a6d16e238d4f514a2cd4a6cf6a216f7518e4893b52a1447e8b4da0a8449d45558b3216ab638d729ca7a827d14a93d156e514a2871446de7316138c9c5c68b4b0d297618b0d1438a457e9d))))))))),
    (br 136
(br 88
(br 76
(br 72
(k 8 13 0x21e81c8c87a4653d139bc6cbaccc9f8cf34ebb1f1aea593749eeb41069cdc4fd9eab19e8f2764e2763e604ab2762f3510755a36868b217535164da33cea4ddd1186a0e544ddb4ca19e5d1955b2d1ae40d0d3d6d635cd32f4c53191e40cd318640e4f3718633e4eab1d62c8db30ccf3281ab0ccf2ea3c9d9a89a9945943a33e6a5d0ee568ca2c9b49398a7596e645590323d1b6b8d76d89b41dc623d1f2bc6951f0f0732e91a36b5d8608323dae5d1b57a46c59c9da642c93cdc3c927aab8c939371b12711e1641cfe4da3d9e49c819946b9d58b490a75e54f6564e13ad289bbac9eaa0d793b0e1a1c7274aeba49d0d06b9c727aa903b2e3435e4eb2dd45ea2f5da0857b0ccf8a8878d781c8c9b8c399c5c67cae9b59)
(br 172
(k 8 13 0x48d1730b552aa4ae9ad298b750d245c4eb0e9a7a92786e3493a9a1d6521943a1d51b5d4545b61a35cbdaea2a35d411a7291692943d157a8d74351521e8a9b46b98a949d4339914b938eb9faba206011374ac87ca4023d2769a8ae0432b27b2927aa8e3ae92715738e4f5d24f5594a2a35d0f13b4ddb671c5e9ac1136758c16b9a513b554355d34883cbd2b7a8eb21e759c7271a593d550d0d2525af5d9489bc8c61cac6b8c32371a44ebad2ca69a23c9d8a9e4399161156a0f4f218c839ae9b368d74346ba1a1d226c52e828d36cf314ea2bc8d27435d1a5696a8915e758cf4d9d49387a33c8b2496a5d22e35eba3ae1a8a9948244c699c6af3ac28ee641cd644e8e436bad7168c11c6b733c618d36b99e5be9438e2683db460b14d339)
(br 122
(k 7 12 0x45425cba3a864c890733cd7938d799927a5cd447e769f8d79989da090f182679af279ade422ccf35e4e35c9e33c8d1d4af2d46da2ce68a91b0e6d724ee3608e336cc324ecf11e3a91ad73cd24d2a4e0c965064b52770233cf329)
(br 52
(k 8 12 0x4dc89c6c8dc7cbae54a5aeac6ea56d5044b9d6da93a1c68fdd72ab692760753350d39b9658d8c31e432b072a36edb2d24e076ea074c5c2a2a33cb73169a075a5226c5b2a6a2bc6d1866b8d7cf9fc47d825b986eb24e49dc649e6e4ed5f0219e609b46b9fc8bd5c719af33b6ce48d8fe34ceb30d1667cc35793a3ac62dd56561672194b2e94a6b158249d1557446d165793bb118a2dcca194eac10cf939d62dd866b9e72a38c93c2cd71a66bc1edb490eba68d3316ca3ae6a14f60a73652fa60d3535d2b1a0cf3689b2dcc51e8f21d58365226579ae34cc375d346198267d77025f52d6344ed744593b8110f328eb3ab042b586698651d5ae679e72b29)
(k 7 11 0x9d1c655d944e9575d24e8f9273acc64ded7750032d26ebe85a0f4ebdab0a35c9bb043d2769a28cebba9131b675c6cab38c9daace43ad2e35d46578eb615651af5d6085b0b2af1e93b291c65593a968650b76dc6d0d1361dccae32767247d071d683ce493b0692314bd20e5ed85810d741e5b791d638ceb1d8c324eb7b9907518e35e889c34419a71b2adaf390d73a915368e341e7235cf249d0760d245b6d)))))
(br 68
(br 156
(k 8 14 0x1b50ba1ed1a5574a5366bb10da56914bead430c45a68e322e71ed6aa551ae86861d9469d37625954d4348a36222c5c75a2ca189b2b48fd886522b0f0269146aaa8628c0d575562fe3627e1a1afb514649194979a6938d6aa8cfa1942e322e3ac657188d8da3caa1d425d866534db46b9c62f51e5690768899c5cd733c868877194335dd727ae89b1d68f104555ad6446abea18d7aa8a39a88b15eeb35e5238c8f28e1aa5)
(br 148
(k 7 13 0x1a4a53527a94a8f14aa32aa595ea4908f93a5a86917146c32d6caac91b43ca3a68adae8af2d45e96a8f21e5a90b53a8c63811ae968d3ae88b30cd26752d19f5d2a81750b1e9a49f8d7999572a15b5d53555ac93f7a8cf52da45974a46a6a1d6c30da8b09bb2a9ba9117328eb95348aee04aeaab952a8d72bf5524f5dacb04758d74b4679b75d22e61dae75e5493d64aa2eccf7a839b3d4a79)
(br 164
(k 8 15 0x5544d4da5acea46db44d9161567b41c31a3d6a1d66326c67c2cd33a91b17e459ec674a88f24e8b206c32ea4439aa66556d8d95d718b51ae6321d1e551c629d3754dae67855c2d073acdb38ccf47bd44bc71cdc97a3e1e36ceb286d78d86bd3535576661eb3559448acb8d1ea47983751ae71d764f7d17e2bb2724e6bb391b2adae186911556d2968633c5d1865519ea547d845192f71893a9cb228c51d9cd63acbd34cc333e8646c85cde3e2bcdb20e6897ae32fc71a06c324ecf47994ac8e334c819aec31c6bf48857b04d22454b0d)
(k 8 14 0x43ca511fb55f4492ea52deac11ae35d7d52d565bd7d1af0f47a44559c65874aae8491d6aea462b551864586d2d4b6924aa22d4a0a45d16a4d0b291e5b42cba11e55174ebb516a35eba50d55ca875b6924caada6548cb43892a3a90232867cdd1b38caa1c4690ba4ef6a32957021d67f26cd333b0b488d111485af44d9d6da1cc81529071af0b17ad330315aa8d736c35c85b6d5f8dcdc9fc7c41e069f8a187cac508bf6d913226bb6b857aeda7332aa30f0252cb69b690bb1490f2072321f2b11e6988f6bcce9b59))))
(br 60
(br 148
(k 8 13 0x4b97edb09eabb5ccf08f28ca524dae49c935f89badc8dafc5d88f306ae69b5cdf331d697a3e2cc6da3cab8da97879353ac3fa5c44e62acb4d7e28c6d234a56b869a6c8f29236a5ca367b0c4d92e27c9bc3da63348796e9b0da26cfe976d8e323c9f0da97678669a69b24c9f6bc5c5f84b93c87d5c7b6d85f9872747dd625d0f698cd1b4a567a2c26d6e27c9b2dd355f89f24e5761654e1e8ba6dae15421c935f937316999eb509b25e1630e97c2d9e1ae56c2da614c85b04669472f7186bc6d1f1163fc5db653cbf1830f16e3f95560c9c60c7dd6a7)
(br 156
(k 8 14 0x26c75a2c4ea6ac30cf4d8db38d869395f535ae5511b969170cfbdb4d5fa68c1aaf1719e46b0c71a9eca2be57f034d1d671d5446d948a09b6bc5ca1c0c69c4cd6b8eba35caa9744d9d7655acc4898c3285d649cdb44c4db5c6bbae3625c45eca284699aab48b99493936757189b35c678d722abb31266329a61a21c9b23e8bb0d3b6d23e1fd578b91f2751ba697d8690796835d1786db483adb2d1ae8daa644e6e4ed3423e2e5398765228a7cb446d4e61a2f6522e30c8dd3e6e4ed376245ce36888d90d6bc5c8b9af1324ee3aeb346b8d7478db41c97bace35b92719b65555a22a71721b1313693b8eba206d73ad6b591038da6e16d3328dc63ae1a4e8d716e51b8d0d277621aeb71ae999c48a35d6aa5)
(br 164
(k 8 12 0x83aec5392760adca98fe21d369a899ad447d3ca75bafc2fd0ea68bf9d93511ebf81b0c4793502360c9d4e2ee0e3ac61c6d6e22cc324eafa34b714e87cd57ee311f41c46afcf643c53bac87b0d6e29c4ed344594f3b5690751b4c8f88797e6fa7895a3f4d4ed862370f41c75c7d1621b1f53b6c3191b9d90723cde1362dc87479be9e49cf526d4e40c7323d8640c8f30643abe7326252c356ad70ae6da16838a740c29d5a3d96f277190b2167180493db485cd51e1376d08b4dcc44794e4596a91334a58d847a2c51ad61acf)
(br 172
(k 6 11 0x38c45cb5bac349f92393893b8d3787d948794330ea7c3d27719274fe1a2e717a9d748795393d5461aa623eab1527e43e6243c50e1f7d4e8d343c8b9af3f2bf039b9334aec235e1b4d)
(br 180
(k 8 13 0x18d4688be348a2bf372cea7dbf2b15046daf17106cfa195754da645c8dcfd6e46ca72d6bf651173995fa796a4ed6523ede4e93f1af03a9861c3dc75d21eb693f43da653d3f1370f5b9311b49d26e8d8ad546d8a7e2c9fa0cb6b6c8dc7e7634d5f20634db6afc5d1f9b953287915b443e8659d865617e5bb6c30e263362ed719ad399d346ba0e43c6ba0f7b5b86bcec29daf4d20ecfa18c31c6cd244a5858d726ea99c6cd0cd2a8e3812373119ea5af88391441d4e41e9e75296db2d)
(br 150
(k 7 12 0x10f10ed7226cf1d628e53d346dcec876b86d67c6c40d9e53d3593893d1d4b2b743b295743eba24e5d296aae314f30db642dae36cafb5eca30cc194f8116a91296ab371ae4ec5fc9ccfb695fb2abb0d1ae22c2aa6abf1ae4d53b93b0d221d452ecaa68746b9c4479559a33c712b54b61)
(k 8 13 0x14e53e473f14b296832dadb8da473b1a653db687a7eaba973724647cb7d3e677524653c69c7d239d8619a69121ecd99d749d9134ee4613b8bb5ceb99e34adabeb795f21ed3aba9645d43266a9b4f1a4dcb72375f2f6d3ba94752c40eeb4db69a728d3f237b5434a393793a7fa515f53e3621b474de4e57e7f75b28d7287a32073b0e69196ad30b734d43a6a7644ebf6f1ae69d4c45da66d99f0d29e4cd5f9397787b8ebb3115d989438b830ec6aec5e0643d17a5869c5e7e1815d6a6b08c34ebac56b4c53dd645e1ee311e71a6ecf938eb2a6aeaeb6d17e912966735)))))))
(br 148
(br 52
(k 8 16 0x32abed3487d544ee352d19511675276924c47b07455acd744b8ea0de972bd2a2553a292a6aaba54b55d3d89521e8ba5caf2751e22cae95e45a5459a744588b4a93a7b071abc8b4a8ea574eb4ea3c93b1296287179f89729e8b8d88be946b95a553149996e56967294e2714aa62de48f90f958d769e769a22c57a5cbb33467a965a2dc38e2f1b29e4bc3d4baa89d1a675a368badcbda6c98d7c8993f66ab30baeda45d99a4e88f26c6d21ea521e952758626ea1a969fd9471d35351ae87d762e0949d10fb49ec6d9d6b730636eae3da3d17812367186bda44e9fc66d5e2e11b2dda46d1fc36e2f573ad864d55d999131ecd30e2e317eeb45ce415671c5c75a2ceac1)
(br 44
(k 8 15 0x1355645b91a7a895acd946b895ca8a7668eb2dc87d7ca4c2eb35d21e438a7478a34693a5246292a55ca93f535557aec423c711b4479d6ca28c519d443dd69dae8646b8c3a6aba154ea3693b8122e87a963ac75a9e7e302ca95475b346ba948b8a7d3af64fecb9d10b11e55234c50774650cd791a692f45d4b16e52c3eaa1c49da66b71af0b1aeac97b53e635fae981116cd2965b6914e22e2dac8af2a9ea59457b035d668af14ea314653a3cea12e8d528c32bd2a3ac32a3d3a3103d594752349d5b94622861d34aa36cb72349d66889d76b216ca323eeb35d4b39)
(br 20
(k 8 15 0x968f5094b5b2875ad6ba0ba75a2c931ae2a94a8f0c819032064a7ad6635dcc8d729447d744d98b550c33172a33dea52d3445cfe4591e2512e4c51e3d22675ad6d25a4553d4927105d2d43db2aba1740d262529555974a388f4ac94ab5b48a54d4c51896907a62d64f5146cd24a04578db14634ce69f3f839a7d0234451e946d8f7574b927136db0e2d317ee3459170fe5babc8b95651b5c55d9a22ca55f9a2eb12e57b8d1e7515e2be1e25ccd2bda60df3324ec30f6a7176878ff176b8bf22c51a9c4d94e5bccc87abdd68d)
(k 8 13 0x71d555d0fe4390226ce262c5321d2a7305b4aaec28c9b418eb26cfe36ce3478d345d0e43c1bce6b716ea31063da7c8f4086d9d74d2ba699d6752053a10b6b9d671d348b8a7759c75d46b343aca7da6ca52d659aa9a654a5a1f69636aa49ce3234950eb21f5fa792738ea79924e4e92a46d246daa6bd93f6659dafda6bb311d69fa6a2dc2573a7123446e369a234759c6aaf516f4ff2ac6845676d29c9956361a07493e958d5a539b285aad30f4e6aa26249dae35db671e94550aa9522e9d01d718cd42dae8d29e254aa46a06bb59))))
(br 156
(br 52
(k 8 16 0xdb2acabb3c719d74109b5789b4e8af09d2c92a4f94c450cd479bc71937692d8d75a4da0ea4eb4ccf236db1ae40d9e6d9148d99e6f3f8d312e60976e3abc5c38d06498eb478d72944d91e531c69a8d7b6aba458b89b0d7af8fc69c5cab37ccc3ac4d91e5ba5d2a2548f26c16d9e4a8d7328aa97389031d7554d50d5287b36c3db4c47c0d3ac313625e3689838afccf818bf0e2cf1863d98247c5dc61b471d5d338387117eb71831f41dd68b)
(br 36
(k 8 16 0xeb0eb6994f19f916b59dbd8afafd3445cb434e2e2558653d945793a594e23ac8d5b8344dd5e1d5164e9141c6caaaad42a6d75d92761871c9d5f2dd7e26d9f5d1653d8a31b6650d46993453b144d954ea06f434fe43a6c4d9c6688de61a3ce216e714e853a0e75d942a7176b9d75d2262f7176b9d683d351acd1ae518b37188727e1a15465478379c6551b54219eab1d70d08f5791745946e33a88bb5d031ae83946ab22e83a068f14620a630d4691738d0740d3b6d08db28a3aa8650ba328ea8f11a3aadc8a49c5f9336ba34679d46199a40d3a51996ba5942ed556b59)
(br 28
(k 8 13 0xa3aae2fd8653d9449d8653cb446e9e194b5ccd578b94f4d113b2a5a44e9a174251b48d06f341c69a306ca1c6aa450711552a254ca30c5189489917a99551b5d22e8a94228c7f0da3b86d3fa6c71a1c6ba4ce21538b9cd1b22eab1571522655d748b9136da0e75d351acd13555a360de9728c1b52e51c6cbe98a16e6ba5ccb0d3894245ceb40c45cda35ccaab18220a630d46db4154bb2d4a1b04b72b52a21c368bfaeaac22aab374351b59)
(k 8 15 0x5d43fec4d8b14229d475946554da8d11a51a7449cea18662d352a5551a5505196c61d34539b51a28cea1d54234d3a46c51a349d208c30e273194898eb8da3cab6d2be96875afce3b29171aeb7a690d4b54d1424e8379a25c8d1d49d2291709793a7eeb24655aa7030af93b8ebb3116e4b8e34cc83a268b5187f4790d38c7315e8f23668abaa3389171164d14e8aa1a6d508d71aeab1b618a3d1a41ce34eb34758cf2dcea2db6522f55a0937274759d48a2dceb13a6511e23dae8d1c6468aa95aed644794616d2a25ca304acd11eaaa6a5538851a1a31468b740d3aa5))))
(br 164
(br 52
(k 8 14 0x23c478b44788f61a74998954589d4560e17e9d284955b93313c4e9ec688fe6545445954c54d51e08322cea22d2a4e9ec4588b4eadc22cea30c85a2d2a30d3a8fd89246baba2753313a62d3cde25fa51556d688b72bc6d29497ada9d618bf41c26e628f21ea793eb745da41ed075f871afcaf136cf1a638d9ead1c66b8c6558c54386567a3d8633d0717ead09726d9e8f378772fd0709b41d7e38d1546d0367a3d16911ae36d3f4ccde12f0f2bd86458c32b4da23c47a2ceac1)
(br 44
(k 8 14 0x11a4e92483a068ada43d94633d1e910cf42c8d4789d12a311af695b8af2fc751d69560d3c28d5e5f8e3478955b893abc5188d47b5c6b9a6bf1d6b729ccc1eed633cbf2687b318bfaa86550d3515da79c70b4791b43ca32dc558628f468e31ae93b0433e4e8f26e93add2a21ca6a3d3a21667a4446da54ac31d68396e34d0b24c8d25485a0e37b5851a34950a61954683a44c6123651cc5d436aa53cb7217372ad0d9f88190b29d3c0c64e87b8c759b667c1d1e2454aa71d623559208c3988eb23caa33dea23c8398a9521e8d1b45db48eb33caf19ea341c5584d42c7f67a3d221d69504d479d5828b)
(br 70
(k 6 9 0xe3206d71c62de1636e1e21e8f81b0c41c6db28db23e9e28cba86a9c8790f8191b43450a3dae46c83c0dc61eda66f11fb58b738eaa2bd768b)
(k 8 15 0xc338d1f2740c75c546d9c638eaa23d55be8e314e73a6a542fdd627cb76d9c6698671476b1461eca32998c6d9568f10b9b88f8d95686cfd4e28c7f14626a1c9f91b5ba0c244ce29ce626d464ea3cde21ea31ecc10d387a3e83ad663136579ea49dd68f4584d236d733c75d9475a633526248c356a1c6cd0af478f667bd471955a2750674790626d0e3f8a30d686a1c8214657a3c75a6c8798851a3c9b7a8b70f6832fc379867a90f186bf98a3d3a2fce314f0710ea306f4f8c315ea721d07318ee8f4895d434539a2750b723d1faea1b7d1874d4a99428cb5478a73f88f4189b458c32caaaad41dd86759ea8b4a90b41c8f0f6aa9351951ec3206419462083f329bc23dae6199e81ad45f91e8b489744386289a75275465643acc450b34f635d826d))))
(br 172
(k 8 14 0x2eb0d2965be9e1d4335d13f43cb734ecaaa91743ebb691275b6ca2acd7ae9374ab0445c5249f2aaa8a323e1a49c5ea3eba9111e1d66ba2f5d5950d2495db4875a06999eca3155938fe85a3d23411d6aa95f282ab47941a988f4ec549ba5643c95adb33b49331ec99a168f4891722e9521e9b9d5834d31a436ba4bed249d0d36a54eea9fd548bd752211f0d5543aa1b5d103b2adaaa93f54ebb6926e86aaa49eba1fc9b33c318fe4db0c81b151e33d5a9105a38ceac1989692446b90355aa73108b558a93332ba513b8d574b6887cde2e4de576921e9b90f95e04998bf8386bccc87cc51e43d5a911863ab069a69)
(br 170
(k 6 9 0x21ec314f9ba2c8394ad10d345c8a2371722c9dd3f2a53ebb3118a54e3e5d51f9b8bdb0cd196d34228d32eacb15)
(k 8 14 0x13322e4cf0b1526e698e35ba8662d949fb0a40d1bb6d74a7ade6d52e5d86dc5e7e5bc97878cf34cc5818a7c6c9fcdc8dbd6ea30d810e256dac4598c8da6ea9aec8b8b76b8db67a3e2ab68d727eaf9cc8bd3c9fa9e4fd4f4790f34d3b6f2069faac6bd4ebb3119e8389b31471d7cab21c81b3e9e41c48afc9babc719566f9989bcec47b3c85a1c67aad8642d5f21c228ba529544a8746794b6d6888d96f370e64796f249030f15636e6f0745cb4878af98ac094b378d91753e6640c6bc4c89d9c89e0453e6ecd16ea59688da76d38f91f26e4aebeb727e999538fa56d32370b27ec5d488b9d43ae543dbd4cd34a91226b393f4af5235d4a4b59a812f77d2664cf4a9dce86baa73316e2acac2a98b2dc888f91f6bccedb4d)))))))))
(br 94
(br 68
(br 72
(k 8 16 0x23c43d8645a2e99cd51529235cbf26b1755893e5462473b14f9742866644e2e44d16063a4cd56a751364f9822ad9615f13479f4286528fac32d496d3ea24b4610b3b12367d216aa554ca8fb516c86193797cb497d56d224f5d1953a8bb2d4d6324ac8746515556b3b522e41c875350b6395d558e68d88b45cb512f619168b96a47b391342d372163d94d42aad1b0f6736b845b2a5d6b4aeda4d9566aa45c9698d5763230db2acc4c96a2e455865acbe8625e16d5e7b32c8995e853e89a9b43a933428fa5117443951899351f610c71ae5f9cc7f5591321d421dc8b4f86f33c8f1b6af11e9f3e847a16ab1d64388b89a7c3da5eaf3a86b9ec8f04f379133ea7cba1bc7d45c478fa8ba7c97abd0a49)
(br 82
(k 7 12 0x21f5124e21db2b4d54c4aaab88d9a8cd425eafa6f274fe6a20e55a3642ea38911e2ec7f97b65699693513552e4e544d997a37895a559aad8447845984fe4d88e4d49a23c3daec8b3e8671cc8b3aa04216c8e94c221ed21c6722fe9a094814641892fc8e9471968610c3132fe6b29)
(br 62
(k 7 10 0x9f10b7a9d6578c335c9f10aab2e8ab35cbc4d90711ed7558d75087f1d671a34c35788f0bcf511f0b273374fc4c23c7f2148b5391738ca4cdd2957816d1e8d4bd564d542db0ab3690f2acc24b89b2ac4ba7d7632c671368f1ed6a164492842e892613f8ab19c7b04269a3d5e87)
(k 8 13 0x50ebaaad443589b89a973528e9585ad865a5766b1907196da450d67b0a9a49c9fdc66a2fc6baaf67aeca451d2da8b5241c9ad9d1f8c861d3555b49351876b2ec1eafb55a4db49491b9ca2a23e50b1c8ba9caf9991b54e7e5551926e24ce48f8a7ce6ab29898a715e619272bd4e8b89cd549ca935d5ad9ca8a7e2bcb59cc4d0e29c61a2c9727eaf0d34799e57c4c30d074799e41d5e6b10f6190753a2e41c9cd556a87a584571351175a8d552915e2bc2655e49b6951bace45ac41b689908b7d4a6aa5b499a9f27bad265ef51ae1171321d3e11e8744cdb618c7c4c87252dba9889a7cc3a68958eb93d45498a8db50cd317e43c9eaa6549fa8650ca1b5ea21d649a4a535d136a189746d3497a4e9491518694a6c4598c94b4c3a1cada46d548245c4ce2e83b6c839393f91b2f0a187a0e8712f9c9399995d9fc4deb59))))
(br 76
(br 151
(k 8 16 0x21ea9a362451f491c73911eac8b723727a48eb9cdd4ba852d45b25bd3f1eb1b063dd68241d6a0d66395ee361c9cb8b0eb5d2e9218ea4a2f6d0e3b7ab75911af50c2a59c85a95e52984c11d652ce6535529622647abca30734dee2bab04fa24f615d52264d4bb68e3184915454a5bc719d74b1d671c9e928c86ba445c4ba2ccc240a95b244ce31ae719f4f51c62858ea59ccd4a89ea235556c9759c85796e5064ee320450b1c93a3eb3151bdb089cc6c61a3c638b4b78eb584fb9123641b6863db4d6adb610d7b0b64c2c65223ad712a76d23683d84839ae75b64a8c65394a54b2d)
(br 81
(k 6 11 0x85b3c5ba0e8fbac26e94a9c67a529b878eb8fb0c8190f94abc6193730ceb32ce39da9416f1b87a0e8f8e39bbd485939a3a7e42cd99b9391228109f679c7378390742c9f639333ae3f13)
(br 137
(k 7 12 0x26c4bd7447dad474ec6395b17166244d7478db5792e34cb510f0735c97bb9ec23d1b488a56b88fab4a5a958e4b86b36ce340d5ec31276785ab3d2e295ae104910fe99a7ea563c2c5986545d2e284a1ab471a958e2b60f530e330d5e8d1592458e35ccf31e6e122cf1ad1e032aed64f51d67d9488bce5c69f)
(k 8 15 0x1539ab65194a4b591749e6a43e5a38eaa21e93dac9ad54836d18e46c37b5aaa31e7e1b4d747a444b8fe428eb4a55e7d0ae40ceba98d740e8240ceb25b2725b3b85a948c89bd2529939374a6364a67e5062a9cbd449dc638d3b4ae1e4ac63c9dd64548f8392b5551553607590c78c94d9491b6044eeba3991b9cdac6195e8f03d9cd548ca9241b68972149b30c8fa52eb1c694abcfa21e47accaf489334e52b4a446d344e64694d5515ac8af244972931b15f334548392f397ab6c38d4a31c53c0c53c2d865790728e94a2a9a92342d53aab8e4e38cd37a8af31d1f7584bc2cc324e57b4ccb19e83b8ceb3589721e46a82af20e53badb74b))))
(br 80
(k 8 12 0xb724e4bc8da792f999bc46a2a3d682a6c5c28dd652a9c3684d1548d488255d4fa0fb0743cebac93125ea51359882d52dd4ae94f592cd24438617a8fad68f5ba88d2ba7dac8129f4aad66fa1547d0c2572b212a345a57446d64baa6e99a82f50e2a50f536863a26930f563a1cc26b4a3468b57d2c88b1469788a712266d2268d2265511622c21c8bad388a71b68f368db46bd427e261d68b439467d26e8a9ea23cf5468ab146e33ed649339)
(br 72
(br 164
(k 7 11 0x1bc7d2676d16623d5651d7447cd423c30afd5641d5e0c72742d35528b45195e49d577d1468389b21e8a8ded628d07304398c28adac9a2ac9b314c64bc57845b8d7f2724f1546eaa31d1b216ab9f851c2ce324e57c1d1e4929e1c66da9625566ba5be6b19)
(br 140
(k 8 13 0x1335045f8d75598e7193350d3f29f7d1294f20671c9f5a30cd73d4719867a9ae2507152c46a1e4e7aeb6821ae38e273313f54ce3899535f90f2724ea9caeb35d1865ab02c293330d4f303c5b48a78fb672ceda1ae27d16291f465ad6c254cc3226d7ae8c3584b0ad38d2964be9f6d29e6b9875d1299529e655876913ec29b26d493612e90f53cb39516b8dba7da45aaf24be6636e9f611133ed775b2d19645ce62d52e30e06a08a5e6581b688baac89b1eba2aca99568f31d4126696d842bd1e638d721d575d1286647224d84bb35)
(k 8 17 0x27ca7a0f811c638c6f6b0f64d0e242d553f2068f2625988f579578315d989665795630d3f6715698dd4839d638c4dd3f032ad7f4b29e2ae62aa863ab48f9a8c396c4c44cc79ba7e6790b8fa0ea314f2ac47a7ca3618c33789f2ccad45941535358ba1c6297d5d6825d46bd0481d446b9d7619a931207412069aaa74faa8cf1c7411c74f2deb0cce5b2f20e91a4e21fb59892b504438a252d4fcc8ab16cc6ba1d7412ea3af6b31aa96114681a69072a69fdd4a5ad238eeb310eb2355610f4f57c5499a8238e635d0fe46d34b359)))
(br 64
(k 8 12 0x4126c234a716e9b1d6a31692725c35a6c836d1ae4d9134b94114f83cb5467d27e59e8221ca3968a3a684111f759aa946ba469394f28741aeaaaa685514e528b71e90b5129a29d0a1eda43ad4653924b3590e3082f511f99a8f6d136b68db49d3f7ad046b9864694f40d0fa8ad359ae9335b4d90a3b0ada4905530d465a8a3249b35d051925ea52e966a25c9b1876d19e61a4e7d2da30d03a8ad2a596c64a69ea3e94a214722a6618faacd773226d55146968d7aa9f46baaaa6d642c841969a5a6a96d269446eb45d262392ba52964c224f555342349b5d916519f4aa91354c8daed649329)
(k 8 15 0x45c49d0ea7146a52aa898a723d0e23ce3519f4556da3e955988de9f471cc75a8d08726d4a2dc439c67b3e871a5eb70aa29c97aae623e9ed1a1b489a355a3ad3917e43a829cd74baa2aa0ac226c93551d74d429844d89b1042fe668b91731568458eb4f917bacc435d3e519050a2baaacc51a24c4de5e4bd0e9f10e9b107478e6a33e9c430835eb298d752d3a829087968a3aab6428c9714ca4498a718651a3e325110e36e52610a3498eb4dc75c6cab28c57a4d0e44c878af368ce8728d1e35c57b6d2e591032b3291d6ab15e83a8d0e38c9bb6451d246bca5361d4a344c71a165b9368747924fa25f55534512baa698443aaaa69319c8e485927759ae29d264b8d747964164413e8e3aec64718c3294284d98410662ac8e42df5a2891346482292ba2be92d489ac6549b688f1ae8aaaa7dac9251ac1))))))
(br 91
(br 80
(br 60
(k 7 12 0xe341c53e17591972f2b207316d64691f532272a6d64a7db49794e5acc4ea25f3140bac2ed021f48f29881838853bb5c32ccf938c12d533759ae4c53b6d9469b1ae35c6bd24659ae75ce65e31d5543531534639d739ac92aa5)
(k 8 14 0x9da1f174cc57cb48d8af99d0456d378ba1e43d4d99d64758fa46eea35eb3491ae3acbad24d23aeb22bcfa7aa648d94f57839c6dae18f174d92b75ce48ba6650459ac8eba48af35ca096a99bae7232c9312e308fe49bad3242d3b20ef521eaf2725aa66eb35933214f52bca1a66eb6dcbc758a0bac52c1e723ac93e64ab92775ce5322b434dd6924c4428fa992eb491ae45e63396d8839ae75ce441eeb491d645e725d692999790b45d0726f0f256a49331511e2485a94a47a66a260c9c49cd78b927758d383ce6b2870fa9891a3a8e335c758fb492045da928d248a55244ce2e538af25cdf592c8eb2bc5abd4609f463a953233c552743d576578c54e92463855578db4b93b390eb2ec97a4852abcbb25c9d9c984d2950de1f4752369221e8ad646b8c67d23660a2aa0a6af54c833c9d3e923acc1ce33ae72a3))
(br 76
(br 151
(k 8 15 0x3446589d71b0c68abceb1d626ac335cf249cd7478a368949aa8b4518e3938d736c8db8d8648c6bc3d5e53c51b0c65a74c1759f441917658e35791b36d0f0e39392f0b618af6b9354a494a2a96a6ba92827d759a45a893a74b52490f2b49f8b7d9692aaad4c23ad35608eb38e72f51494fc41d4f85ab65052975c9c75ce6ca34abac9c91ce6aa48e1a5550745d0f282eb8ad646b9d63ace32acc33090f3ac87e4ce638cc735ceb4290b3ad2e25c8521c8c9579483f90e4aaeb6555535a498459aae539e40ea5a3ad419ab6465a0e38c4eb0cd631d0e4ad464e18f1b48c959c70735c46e8299bae72a5)
(br 81
(k 6 10 0x1073ac83a1e8db5c758c32349d16db4758eb838d187d6410785ced3657986365d67d13a5a982f512343cae25a71ceceb85986a5)
(br 74
(k 6 11 0xd30b18ee341c608af52bac858b543dae30dc649ca575dd42bd864f8c3348fa7ab6c3ad0f13eba38d073ae724291743d0b41ceb0eb6095a5ad7475d545ac364e3062b59)
(k 8 14 0x1fd1746c9b8cf16a638973fb2c47b4e4f0b35c9f8d93f8815ac1c5fc8f9392b8392731e7eeb0c5a790f9d9ae35dd63ac6321e79554578ebc08eb35d1e1aec123e9d3caaa2db69374ec25e174f11eaf0ad9d90f61a6c24865428c51fc7560b5c329073a93a23d5aeb349512147598a35cfe21eaf3ab04879d657a74fa1c4eb55c9ba75eadb20e8a86195a60ca4a7cad378789d11b4d4566613b1741e7219f2707f8b8cb858cb36e1ec30b54e50d05b552ab159392b4a494a3e1e4ae0eeb10f94a6e6c9331cc8ba17274e56ad714ea4aaa55e1a4dd4d878eb9f8d7998eb9ca94f235d1741c30c61d365230e570f0b5506164fdd65060e42c47bad07ae85a983494a6aa19f0b186eb86c9c719d649e0f391c643ceb9390f95c550f59))))
(br 64
(br 60
(k 8 14 0x23c918db988d794a6c4c46f30d174d92e30da2951861d693b0c7597d7e20ecd3acee1b6c327eeb5381eb0ceb4652a45cc318645cdb3499a38e624d1d68ca55369d0836d93a4f94d47916335590a7276362361edb2330b09d98b8d8636c22db66b23c0a70f6d9c7314d883a3d0e4d49d90ec324ea72b28b75ab435c8bc66b212ad72ca9abae62b514d4ec8733e1649d0f08b94c2dae31d354b60e2574d20eb49b22fe332d0d650e9a4ae1b2917f357593b53ca72eac34b42fe6228e531b25e9accdc6a5)
(br 148
(k 8 12 0x29434d1acd12e628952fccd5293a6919e1f51a6296a392869ba5a9a94faee6405b3ea2ecd3452a07faea9acd4690f42cacbad6a7358d1d65853f6dd744c6bbb129e9ae653a4913a2a89d3e8db988d752885d74859d7651d74d9f895a2f5d10b66d366618668a5498a74ad07d344a79f9539bd944ed3a52d546bd361e42c3e94a62a16cd96da43ad3625c872fc758eba6b354a2cb2f2fd6a3341cb6d5a42c49d7e97bac3ea62a6b6d3a35cdb14b991b74d55426cd76689d98d7434cb52a61)
(k 8 13 0x11721b1b2cb3f45430d5a2ba2d1148d4e94b3121e438eb43d7e30ca54ad341c662c6c4ec3e628ad5426d5a43d4b2d0a69a53a3ac9d0fa5385b21497479651af354b4d6a5978a724e3ea7438e4e38d3b3ae5ea543871a9546d910fb2897d9515a0aaaa6883ccc4ec3c8baab150fa5351523475da53a4558a4918a52b64d209bd36665761f691694e98a4926649d3343d4a4ad3343c3ea1b274e98b512cd649393fa8ada58d8d5d51b26e59cbf2564f5128f59b283aeb2ad14628eb2b5093d4569aca76ba3d4872565be669fafc99a8e6a11e2772f438c32157e51a9434a565b19)))
(br 96
(k 8 14 0xa31d6790a309a4b4f28f24dd6750e31d759336ca3acaf27c53e650d22929a69394c468a930d1d626dc729252309a2151174d89326e1a451af4d34859464791d62acdb3ae722baeb38e62a884fb6ceb1a43ccc65bb51c66d92775e640ee8b29dd7293aa14669ea566528c871bd47d1d65355d2a9653eca43ec649265455334719f48399b651262d1d74d3c8f5465491d628e0f5d1d6868af719f4b20c329464689c627e323ac75d3457cb6524914f4cca72b8f63d616590a76b9e4ea95061a369b8ba0e26e16137172364922e9ac648da2e999a447a1a796d89b12f270a336d3657ccdc64e48b30c4a95e518ab3e98643d174f20e9393fa6a1a9accdd68d)
(k 8 14 0x4bd0f42d0710e87a1683a1427cf228c4d9843ad36793aad4214873c887348eb4bd1aad0773791645ceb43d864d8aec9c45afc41e4f594390d4d65e49d3343c93bac29e4e9891b42ceb41ece872729acbca32c88b30c9b1d72f28ce24cca726a872baa69273491ac326cf29d047aaa9aed49d12e4291a6113a4b91a590c3da93a214c223c8d2c9acaaa6a30e5a799790b45c53a2f2f1c62165e611c679439071d67951a944788f3c8872144793679348519f479136755a821ca367c2d0718e49c6b4283fce52d4388dced46e35285645595e7a9a4752958f070fa248f25552d4551b4ccd2e34a89bb4c65c3c22ecd49da70712a93b8d1ad1)))))
(br 85
(br 109
(k 8 14 0xd24ccba3aa143ae0e267394662e8d25a45eb246e923488f1f53322c34a3317609411748d2668b9a55a1965915a694ea4428e364d88324c7f4ce2618f2f25f07123176091731d3a26d5a990af4795a41cada0a5a4cc75a073120699966b240c235af1ba497d4d4594da3151e45d964cd5a45caf35cf59a9a422dae839691fd338ba342162e539d67225f5907f899d66b9a4f51827d4ca8499a82a989d2451a31c4d9d7415552d2624c4922b5235934896ab6320eb63cbc63a7d3225499136ad27652811394fd1b4ce2626e767584da64812141a4c61bd36751827d22e8d5091b1424ce8647c4c97bad5a0fe69204992353a89)
(br 133
(br 107
(k 7 12 0x2cf5554d3751ca48a5618593646c96a9928682a7cbccd2b2a08912869294a543352a2d453ecb414a55597c6c9b863a549ba0e87b399a30cb6d065f2d23250c93d7c62a7ca3a3e2619a8523d2a5b50d28f2d2925f6de5dcd65f33)
(k 8 13 0x15d5044889fa458250865a8443b04b34913338c81a3671b0e5e4aa646593260ca423d96618b511e914392a8904fc4d43a38a1ace5e1325994f671361fd6653d0e7e13f4713f3709989a4f3f699334bc309193992e1a494d8d9b3f26a66929142acd050e293414ce5f2765b1c184895a859204a122576284a723c44a1d822964d64ec17188710e9f306c5ac2a9cfd33658a727e870eb2456a5da3da65347f27d2f52c9793e7599b2d0d24d922529354bc957591966cfc4a95dac8d1285125652f255332763c1c5a8b5a599a9d8c7978b552c5acee6e33451d3e0618f5529f372ce3666a16a671ec8f35d2c4894e4ed4b618bb6889955468ac2aa93e8229513a7cbccd0996396a2d489489516ca564e29c9dcdd2f12a66d3e362d44c96ac71a2a7cdc48a9e970d92852244d4a4dc9c46d22504a70ad4a4dcec51b367ecf))
(br 103
(k 8 14 0x25f1b1221ecc327d321124cb0c4ca7e6e143398b8b511250ce51ba3834d942848f4ca7e7e13231c9c8d942c514351e4e8da7f196bc4c346265197e5259a464a3e3c5e244c3504689132f1273165e4be2666864628bec62d44c8fa39c4ccd06b23d5a4c92f5a9429111e334fea52d852489c644fa26d31863e96a459fd2250c9c66a1a366c3475993b4fd4f0d36193f47a6c0ca783497e97a464e51d370c348c9e2608948c9e2e4e4578cb19ac34bd23270991337b93d2e46e3256a7a7631c5a9231926e4fa9e9d9ae992266ba265a4ec998a8638c534d469918e45ca56692a22d46a129e71b1e4adea9b8b5248a1bea26721a4cd2fc4c94b44bd4398b58985ac4c489765e1f59a5f96c2b4d24acf6a093b4fcde4f07)
(k 8 14 0x47a8f272fc21c8b9384e91a4cc9d3757c8c4f85b25cbf9387f2fc56a7e67172a28ca6a56889d4d23478c5123514d42251a4de6aaf9782ca449513a2e91a40a1caa955b3973a7cbc27d3a4395a4cd1ebf08d4891244d32af938bf2b48f262aac9caec646c932c50b54f92e5fa6c2fee623d13358bc0c08d43a9c47afe4e31c93a8ebf97bac4da6e1bc8f11e81abe4e133138bb4c4790e5f91b978a3102b5127318bb46a9422d1e97a6626d7))))
(br 109
(br 80
(br 76
(k 6 10 0x14b2a296de412d247194e56ce431e5a1d4b32b44692aafa48c54d52d434899af6d9c9a4428b33690d535393a95a30435abcb32b45a3043a96656ce4d3593d4598af25d827d)
(k 8 13 0x177172bab6a1b3313a5d9f446a2c9995e46d665955b4119e2be663e8c72769baed172d15a1f65a27cb39a88b10a5da9c16ab50213ec12ccea2ec56a047508a3acb43f9174eeda3ad36d27918e3d976599656091756875da491a090329a57c5c8b29aa70c7a6cccb22b475216568eb4d3cd646089d5786f56a6a2147b0fa870f66913a59289331f4a73a8d71af5925483907a6b34609a45d9651b4909dae8cf1fcd326f5a1375519b5dbe88b0e6608d35695f17b287b3d66a1257d0493fd44389264f95de2893bed0c439264fb4c2bc9db69eb35288af12f53e369bb5d072366ba6e97a0ea726e5388f4dc4da755f17468cf0c757c5ca73ace44d4ea4cd1a3d446d1ad73ad76204bb538813ad5a2743d9447508f5d89d65a355e89))
(br 68
(k 8 13 0x1362ca9b0b67f4c871c64ea1a4e322f371330d46abc1370d4dd5e5da7c879163e8874687d3a8c75b46bd6440dae4ba0e7d4ca8c8b9ea75903579172648b25299a2f673593929b1b54c9dcdc899132b8e7292063e4e4a8ed56115e9938c61a3f3718e67c6c6798657ca431d8675a068658c7321c45f6a94aec8fa2e87b0c349351035f2888b3190e4cbac99846cd4d2ac88b2ac4c1a4998c913699173d46946abc2a8d2064ba9147ab42bcf630d3e34ca7438a885443cd5ea31cd3187895652234cfa4ecbb11ead176579ec872521fe6a9f3491f15f17082105d621caf89b1c538c74a4e2cb4c845555290c3acd35022fc0db179ce055908f578715d9a48bbd51a9d)
(br 64
(k 7 12 0xa32668ca52215764d8d74a54ec520661a76990b49a47918f295d9460c3a687f28c7b989e4991eb2953a744d89fd7463c56829694126291ac8391a6595362ed1b310bb2d146535a65353646da4878eb43d3fa6d64f246d595b49f847bd6835d0d32d8c93f2675d13638d3461cb65212f7592d89b1c4db2d32ad)
(br 76
(k 7 12 0x46d1f2530f11e2463646c47c5d1f6191b9da9cb323635e1e8f87b11a1f4fe49b0c6ba3e4a62f5d0e38c9366b11e975790338c0fdae579d46b9fc6ba4d46c1087a2e8f31c50e2e4bb2d5e23e53d398bb0c95a3eaf5384fc7c4bc3d669d0af8b88f8790f29c9f8f90f34d662bd0f47d9643d9e45c1dd5961d3c23c8b8f883539434ebac4fcc24e89133e86534cf29a9d8fc4d8ead)
(br 72
(k 8 13 0x9b61acc3f93aaf266618cf136652766296ab41ed8a1fc7b21d3a3144f96657b04ea2e89b31483a74cd4689d17466a34b230487acc6689b37986ad10a5693aaf34d244d55a598b308753ab4ba3049d3a8cd27498ab51a26c5d1d456a3459d5456cb428cea29d1b4db48b3136cd13e5fa746189746ab6927905d30d4e3d56644c3acb459cd58a21c99a7cb312646abd822835d4b449cd48788f9a839969748b98643926692368d56c6460aaa43d0d55515be8ad166931685921643eba79a68af13a45eca8aab4d215ee318b3743441cb2348f29d468578fac121a34b145f88b34a74eb59)
(k 7 12 0x24cb327c24d5e4646f4f9444f9d413e513c88725c9f10e9b08f949b4d2ad069578f62cd0e25243cdf3322d3e2ccea8526e86853d17b2aba298c95d434afa36a9a1a9bce498d64ae85a86d24d227c9b27eb2a6b1912a4cd3e4d93357d249226c75ab49f13683a8cf28d))))))
(br 103
(br 76
(br 86
(k 8 15 0x10f40c54535574a8cb64e9d9eb0b15e1a64e7aa54879a68590b136a59da9e292c32cd071664ac2c34ab64ab8e4e2450b7ad2c639391c641b68af7a8699361ac8f3fce52d348c75283f9b3512171948c4c5988f81a32293275b493cb449d2335859994e448d456d26f35454e21ac94d0ca123cff2f14b61aa21a53c8b348d254121f1926f5193a7e38c63c1e7221650f1a31ea32724e7ace6da286479c72722671ce493a7329ae9174e69a1fe2b59)
(k 8 15 0x9392e244d326db22daacc3d03236d95189728c790a5c3e3225c9791e919391c46d2a9794642e267f14623d22710f251a6d4ac31c622643e647126c3225b1921e7a9fc9b2489b24e9bc1c93c0e724ac26e2737435b249c719fc63903a88c2489c54a49d2f31c8992f3743542af09b9d9ea1ac57d2cc08f29cd652f93a2618e8dc3c6b9374be4f0b12d3ba561a47b42d37136c90f3651b11b85821d22e31c70f9391c87935489c493a1e89a6d4a10f27136c7434b9cdc97a271b50acc878c320642e5e9153843a1f2718e95c4d66c5051cb5559b889a5649c8f0b11e899fc94957aaa1a4a66a715288baab291a69ca3ca0a72aacddea0ff0d23c9cc4c81c5c528abcdcaeca64f0b129b2abaaac3eb232cc7227371a69fa5a5652f81a3c89c6d22b5))
(br 80
(k 8 13 0xad26c8992a6f19a8b15e5d9f44594e5696a1f4ad348a74d54a2d4ea1a555045d7cfe859372d22e53d36d2790fa9b89223d222949394a8b10e5290d3aa9cb214a3acc54d3cd643692a45895378fa236479ec6f11e3e84542a1c48964309a4a215e5918e793a8851e54b491134391345cf640ce34f8309ec1c4a33edf5351c8852c90720663abca0acc38cde3362ead348e32cca705a3cad4ea1c4819a471a36869e54b390d328c7b5a87952d2f28d7622d4f31c97cdc3dc355e2d57d2055a89)
(br 68
(k 8 12 0x28c5507921e39a8c3f94e175228f103519227161893a145476a915f8c322d175d893a6a551fc949868b9c55ea5087539135190328d2a4993921663d45612af290e30d528a35648592e539f44dea294bd428c7a3e9554d447cb4aaa54085195c479472f1470b1eceab510b639179b8a340839c3d0326b17126b525e8592b52e1e8196a49e2f67359031c69528c71cbc93a721070f42d865a9ac518c3a58a341ce342eb2106c39791e8624f3746c89ca4b4a063e069698f648c4c83bd4618c371c9d1ead)
(br 72
(k 8 17 0x23653c811d65a4ee6b1918681a1640ceb490c3599a42547123d410a27d22d662bb195191b41c8da148f53b348d8874dd1b23e3232c18e928cb0d171862b9bcf24d56924e9ad25592cb1953c8ca9c4c4f28cc5cba12d938959370f44d0b63969465498d92d5366e42d0347b0c838c72268f6188f31e9e6f20e26e6246e9b1734898d642ea9a9a857535358b87f3790b539e45390f61c6502ad11e23e5a44e6a0936505b5d4b5354088f3a84fa3c479747511f19a490f32b0b4d463d645990b4790b6393129c938d9744aa5a4666a8114e753cad4618c39b8c38d8c708f283559388f85d6429c4793a6a07747946c331e17492c847c9c95a07510d793aa2bad0438e4f49292f518630f4a43aaf2d207358c9592073155423d8645a04d21c68db2c2b887d25315352d4d5868bab4a318657ed28c9c4f2a5)
(br 64
(k 8 13 0x9a9133eab212d89a4e7d56452ecaaebd63242d0f29c85a1e9f21ea3948872263da7c39a8cf2b513e1867ab454630d4e43c319f559113969eb19147291467a9e56a9510632e1e3f9461470f40c458e243d465721e8c8f3750f28361927136a7639274d4939ea9aa5b194a4795a89f90b0b1470323263a6f075da944d91ba6a5aac94d2cb3126252cd4b2a9b592061c89bb6da4f24d498d741ca6a6125b692faa6a6a799490725a5f1597aa4f0f4ecacd4632ad)
(k 7 10 0x12924e79226750873c89695489d64ba44c94a7c9325c8f34ab443ce2272718c8879d47d14628e32712c96918430ad32f253132fcd2a52723a82a8b53e94475249591f4f51d4f22269f10e4da26ad20e428e2af0c2a534a5427ce227ca24dc49a6a513c88691e711e4ea10e711a4754a84dca223cd28726d5a24f0b41c42d0a51cdc429471b12a30cb21adb534a3d4ad9))))))
(br 107
(k 8 12 0xa7a8c51a548110e1250f23689a3546910a32b297a9cba42d2724e514a9594bc43936b328cac946511a52226c9b91b89a1ea346b04518873052a3c93b1e52222444a8c9f2895111243a529727c3ca8d02b50e60e6a1cbdea43d5543487a2697864f5ac90306b3cd6447a3f130ef2f48840cd93cd64609ea9522e4ec9387cbd4e44d1f2b30f24e89a1f2f5992327c8fa5f1318b0f51a64518954791324e5395c8994645a3d121b29528c4dc9747a3f130c74bcbd3222c3dcdc254c25398e44caf1b1464cc34939328ba3d22232972ec89977331b23f931308994bc3c94a763653327131ba99717c792b8a3998a34cc0d02a5)
(br 105
(k 8 14 0x534922c8714354d6c8d29d0da34ab42c8d244c5190f34a75b28d1465a8695689f2b51a790e2519291ec5fa8d3a2fd590c68bc6428cc68b93bb4ab2576327922e5355987ca55a11e9f28d6a810d22eca20f546077132eca33d995234f513e693888f28c932056a1464a57e6b09f89c7c4f8af89d0cac89f43e5224f1331a3d5a8921e578a3146af9d8af4391320666c3c87c7e9a17e81a26ad8ba445795b206af24e8ba9d0e13b5921eb5093c3eb2a5a9cf229c95c3d4623c9723e9f0f63b89d24f2935844a3e6b47abe2699)
(br 129
(k 8 14 0x2649b2cc4ccdc5c54d21e9e0d66321ca5ab2995366e8f26e47a5c5355a62aa62654f479354bd3129b2b4e94b2574f565319b843e922e90255c7b2b48fc1a1c29e87ac92a59d7343c9797a64b3cee4ea710e4c498a76a725c874e967a995721d1e2ea23c89a4a1c62cee4e262a725c44dc456a6a8709d5195b3b9789d2d4a518a9f2e25469a26a53d2d319da8c14535a69833190e8f26aad9bafc59cb3a45614e846a3c4c9129d97897a644495544d329d13256d0e8f938a52750f2fc3db151925e44933352b62553252677279babcb69692a73126f392c341b2931262b3d0539ae89cc9cc52736daa8b49594ddb42bd37aca72c5a688f0bfb99129d163a5cde6b17)
(br 133
(k 7 10 0x16749c4e94a4a48b56b8ccb0997193b6596a528813ad4697286264ad295c629f2725d9625f4b49ccb8fa7c23d3223c4788f97a654a4ad1b4b45251f275688f88fa1cbc8f89759c9ca5d1dd6c70892648f87a5a21cad23e4e28c9dc3d4718243c9dd6252a34bc8dc7c38e5e6550e9490f9dc9d96a7)
(br 117
(k 8 13 0x87a0d756528252c8aa1c9746db53511a5dd1e27c3fa9c974e9395ad8f51129669192db835ac9155c9729e97432964c89dc645f899479c49a95e2651e67ab93b4d4536a67f2524ca354e464b394659e9735257514393529e96ddc18d3a94a373b2a296a6b534bc3c5fa9626335468a7a1aa2282a1c35298f9594d44ca3f5163d1c4093250539b688fa834b4e6ca9693110fb2c651a2aa4eabcaaafc9dc3c466e24387f4cb1ea228e8f95e97296c7a189718ecaae28709744946999acbc528cd11f4b6388f5f8c74b89d2cc8b1069721a17e59b2cad4ea7c2992a60a9e7612eb50fe5251ead18e9d28e4e6b64d72a20e769f0912a8fe304ba46902a7438cd2749530453a2447a662750681948b325c4392a1fe5ec711e8fa7c2e8fa21c953f89d46a9d3327)
(k 8 15 0x47ccc94a9f1b23221d4f4dc8c439334c93518f33898c78dcbc8d95150e464e523579335fcdc11e44ab50e2474f9489b2b48f2972f4c85da549d2448d12b2914b4392a9909d54696556b33b147438c19492f4cc4d5e2656f53c3794941a972f5381a48956a1d2915a276373b5fc9c12e8f4e95953d2f23c48afca097e8da72975293744d5953c8f4bc44afd5a50ca792b3f91e5fc9c255593f91e9797f392e64797f33538bb116465364de869accd3f171b28c92f4492b4c6b22744e9c45794e8d11e224712b27b529824a98ee22864dd1a33537314d498d562e46c7b12ab327c60916af24e45d12ad4384595da5c9caea6ca594b3594898db44892b4aa97434d551a688b23c9f29224f4914f194a6b27926a4d51949e965252baca1ca1a32a88af93a549a9354a6c6ac95393cbd330f))))))))))))
(br 133
(br 88
(br 131
(br 160
(k 6 12 0x35c1d6731d648d9e5bc9c9aadb4b116bb2489124e6bdd54d2cd24a29272c8cfa4d643ac5a93b27248699cc971572748a64938eb4d455e4f953492d3ac5ec9d3b489274b53ba28bb33d4aa9)
(k 8 13 0x12f35cab8d7348a144da422d42abd65491335c6d24ceb2a4d55450e268969524f2625494493b3055235c75a3cab23e89d153219e3455246d454cde49994e3ada3695269b2d24e53a664b5612663c93b3051369276a91ea3d552991af49b8890e249da67691af49a6850c9c6b91467a66b33d2463ad567185ac9d4b4fea629ec216193b3cd31a6e3bc92d2aa912a6aa96ba2945b8927b0e649fa6634d1747e8a33c9dd164f794c8aaac3274b53f17593a5aa292db0933b8e64a297d23f454ff02516e3a914b968d799a7e60467d157593de55211e5b8bd71891679a62649d6bc9c509a695a3f45a48cf1951de4e95d245dd5d3b1a691a969317662a86b335))
(br 91
(br 161
(k 6 10 0x48496bd4618c38fa6f450c596a464b66e48e5eeb3ec90a5e9bb8c4a5499f91753c34a968a26e9b236a59d845a831f66b3c36cabcb57647c8bca4a7d063645c90d4cb3878b322ea124e66d7)
(br 151
(k 7 12 0xcd49c9329aa121ef527a3ed33909833b25a25d2da691ba09451d69ed34f2acda47d96635c6bced1f2089512f2d47db628d2725c6b9f6bb418776293b1f75553e67290a35a8eb1876f398eb4b8c312aa2b5ceb5d89d1c6871ea56ca46bceccf93d2435c75b046b9836f398e32764e3ad2e9924e6d99e2ec8b97683132b307387a4dae265d6a9)
(br 141
(k 7 12 0x4f44de5ab49e49d88796aa49d96d5165a991ae33e7b4927635e9235d3319f49908d333ca2c7e5a0d75492e5dda46bd267b4d1536bab62ded7ab84c8bba4a76d733e9e554938b94f4ec30ece53e7b4993a7e53ca4966d733c5169edb8fca493a5a49a768f84e9a5454c86909d34ada49a491f53c9b9b69eac2bad249eca6d228ad73accd0ee96a955341)
(br 96
(k 6 8 0x1215645d89b7592d47db671ca43ae529b8eb479c7351ae49dea4992996d8427e6643d37759b64a5337d9c74d)
(k 8 15 0x13254cb5210999a4a5a4856d2499d865a35cdb0d7ca9a4b3a7f8113b4fec256b36ba2953729f3329f3baa849312712bb6124ead0ea999e8833159d1a66d9c6ad186759ae26cba35d1a99a2ca4beaaab88dbc0921ce89757555c4981b08db5686909f6f13ab08e394c9c699d6974c8a53ac93a66968b3bfb5d521296bc9cb3cb53317338e9f45a4cd4938a29240ca67999485d8b5d8c9d334fe9228aa51a699b5c94a76cd3ad52b4d04ae92b9a9699f887cae8a4d517999b313271d146b943990d22868b819393b277355164359159ae89d3992e5494994894da67a21b3b2c295da48fca4a7a5633e7749909292babb3ac94b3471cee7e334a129e9ba2f5715d0bbacca5216b987494ee664aca0c7d211267a84ab0c1cd86db33c4c976d78fca68a28cbb23ec333499976d73ac9bcec8f91f9492bb4d165b4d)))))
(br 96
(k 8 14 0x952368712abb12205f299ea734f532b30a617ce6931178785dc34a7c6cbe99a733786528a4ee374f4386522e731179ea431b3fa6c8ba36939578186f23493255761fc34a067aa5a494d83d4ce45d2c53e6a96c0c8fa5b2724e4c9f699acc33a8c21ceb35e964b5521af354b60693a6e1e8f1594a46f3ecacad4993294b49ce612a3317c349ea754787d9374a586651294b58693b8c7d881cf52d2073561a3e1e11e499f64de06c327a4db6cbb8ba5c40c329324ccfe4bca48189794903a6c3493a2e4ce9a5165e4a686731364d47581a3dae26496a073343c4a5ae9bc7db65da7c59896bd4acb354521b172c25ec9dc610d9692f9ea437123624e7a86d3493d645e927290e69490347cd5ae27a4c8f2a4dc445e424de7a86d3445e7b5924e55a8a47d279bcd4225269aca586a7)
(br 86
(k 7 12 0x1572526892953cfc30e42265499692d94c3c58499506f219e7924499c853dac85dd5e5317112515324de9244cf50a367d1453b36531f13645d272530f478994b8a4a8294c7c5ea3d4f1b1221cd668fa2e688c34c94928c93a2e4ca44a496651c3d1e4f8db4b9493ece31223591e8fb3c8f92edb53cbc8b8399f6c38793f55c46d225dc5ca09329722ea0cdd9e33c94c7d4f43)
(br 151
(k 8 13 0x11733c971c6a70a75d4921e4ba35ce22acc533d523d4d14e86329cacc3c49d868b94ecf0eec50c3a48cf44af5221a4a745c2e9ea2265a81c3c3bb14618c36d966bd069224ea50b3d2e35c6b924968a64493e6797c389d693a26a15da3c44c25d1ec33459e3d4524fb619b71f538cf4ccd111267a9c40d43479033ed4ec387a8c679352f4cf4b94625d3a3d50f0f5a087ab3eb294ad49d2484bd247aa7b590d3293c86b99e691d7455488ba9cbd31491b3cd4941a4d34516921aec328a47b3ec33524e879276286967d652299)
(k 8 15 0x1035147acfc94a47371c648d3b679870f26e30d2e3354f1f0bb3796a2cc9b6791719eb522d2e38c599af0f25243936cf538870de970bad3cd13d63e38e1ea7518c30d25be9a29b49a087194933628b52924d9569125d7a2ae9ba2f7153420d33aba4f290d3415db5c4b53d1c7296189725a9b6bc3c3d586628e35ea9c5251fa7861d5caaa7b4f4ddae4a44f652a5a28a4d049eca64ecf4786793b6bcf4c08973c8cf54cb46b99e4ec6bd267a29ccf96d342464e4b8938ea9da4451d236d11e50d15ae23e49a44629874553d049e8d7a68d31ae8f0874db3c3392697348c329dea3076b36dc51eb4da2ca5331b))))))
(br 94
(br 148
(br 96
(k 7 11 0xb5a9b0f1aea1d3c31d5793a7d3f24e5502ea7d125691a2dd324b56744c35d2c2ad120cad73ed175495a2dd333dc09a445e3661a7635dd66964e585692c2d2d249fe04abac2a4ea65a4cd6124e9fa36b5b5a091b641ae8aed5d435849f8ebabe066a7d)
(br 68
(k 7 11 0x49d332c284a7e89a1c47881849278992743867c9d3f35cf426cd213f4d849553e86b52c843093325d5253b6c478d71aea50fe6b9e8991ec4251f3d1565398f6743867cf455d3555908d71f42151ea50fe8fa7ea76dc6c5a8a512427907611c454d359632d0a1743e8977a91b5293c6947d1e29c9f126b54ccbc604d27a81c9533d10f5d848612428b2154aad)
(br 76
(br 151
(k 7 13 0x27f5b2be93a97612b77324f4f21f2b2c6ab96b93ac33d0fe35d0f4990f31cdb21ceb35d6f4d2969f8b79395749e7a5bd4b49d33aaa9af50972cdb62ae3acb3a6c256e690d2a161225c6badc75b6d52aaa5a7d12e519023890a1668518e5395a9712659ad4c20f46109453d2eb7a979116b3d19e25db62156f4d8481fcfab70facf35c1cd6e67a3d52a5)
(k 8 13 0xfe99b6d1315b93cf4a30a39f93d93a676112e31db68990f31d4653c6bc9d3f9e8d31a72728c4cdd647e12db30234cd7938d784cf56f5729e9f94f4fd2d1af5d555b635c6b36c698d66dd752d556962ccc316e23d36619a42d5ae43ece59d1e59c24f51ae26cfe25cb52a51e9fa967a2dccf16f1f31d471b11b6b8b7604d24cd4b605ea1ae2cd47812a54a35d4b28d672ce9fa66cb0c79e8c789ab455d3f4cdb643d3f9e946b784d348d9d635d33a789fadd4d848cfa58d74fe7a8993731d4743))
(br 84
(k 8 13 0x53d3b49c53bad1321e5a49ed5e3689a76758cb46e4f81196478db5e4fa28d024ed43ce96b2dc3f9d651a048db08ab0b3ad14641428879471b55eba50c57c4db2a04518ab5bd8434ab443d1ea1a167a32cb39976b48c97adc8791b4794620c4111e4d5b8d356a046793e5396e8519e8da6c244784bd6e7d16e28c6a35c9281b0845adc9f38845a7eb727c46a9e9a29d5af50d232cc228d1b4d555ce88f32c23d2f2f1af1b1ae81b08cb1af2f11e22c9a20a069a35c4796c21cba11e9fec67ab53886793e411f655cf50aa5)
(k 8 18 0x15a9b25c47aacab95a286972bebb11f4b0fb5ba16d246c93976cbb084b94f4f146772af2b26cdb91b50f3224cf451e744da14a5b1a1c93fd2d848db293f2ce56c6c28e7b57ae8412ce4787321d962ed6ea706b5ba6c97aac679864bd0e4da8c6396e1c91aada6c2447965c48612d26d12e519963915651926c21769b38893b2cb3a5b1b2cb2fd4851a564de245b947611475d849f497a662d67e28d3fb792f2b69622cad93847cbd432131b05361146a5855236369fd352ef50522dca3106cb0cf4ba3c478369a28c47a42b5388b70b784a3ca1a9cb490453c850a1855aa5)))))
(br 160
(br 81
(k 6 11 0x12f29e365366ecf26eb70cb574e64bd2b4b867a04a15db1c9b94e91a3eeb11f848cf4894254c99cdd32f511b53d37678ad46e3ec313f4ad1926ea56784dc6d6e25f1b4de3f3b)
(br 158
(k 8 13 0x1aea1c6c478c729596568734cd6f274ac9b93732cb78ba562aca534da41a55b190d78d95d33cc7659275693714a69b4852c6c55b2c47a5e56b1d07186cfa493b624ad8ca4451e369992fb1a9e4cdea46e763272f4cc52cdd2b848a738cb70e34788f3f8b7a7c6c63c1c2de36718c363cbe4e9924e4be9a31c875691b11b8ba574db48ccaa2a50978d98e9bc25320d252a654d0d6ada4a848d9614be4e7592734846d97271332f1964fc5c93a9c659b6cf32e5d937b593347ade122474f424eb1973b0b239c9d4aa9)
(br 165
(k 6 9 0x93dd493d854d1a9b09c62858e9915d93927b0933baa9b0711f6794e639278391fa6909a1ab46ba4e4fd27ba95a2c2d724ec34ee5a49d3b2769fa1cdbae9634ee9b1b)
(br 109
(k 7 10 0x1ea25d4a6110a491af5109b6392f8d92f4cd1f0914a7aad28c88b25c9b26695a9ca584a04678c9a5b1b4b8d75989756a443ad3207346eca4aeba990d791a5e99d36125b453e9b09a4a844b636a792f7593f5742865e99d3612a9)
(k 8 14 0x11f24e9fd5c7190319f234ad17a6ab4479c663ad2256c784927a4b2c34d5623e5a9fc1c4b91e4288529c35e126ca32974086bb1c6ba6e8da5c6ba6e63a149b8d752ad53255d4d1c6a504dd6e8f5d91b55926d720e4fbad5227c5591ed712f0715ac74884794b094644b8d742871c9d1ed90ab40d9683881a7c972ad1e912362de92a10cf848d79d8a51c684d864e46dd6a90a723ec2126b78d8eb14f2763a6e992788512e610e64b9a44250a811c68da0e33c971c69f2ad1e1b2cf41cc756a4425d6147865ade369b92771a64759094ca84aa91b848cb9d881c6c83aac39b8e4e38dd6a93585ba14b51ae93b1c598c2348c724ca54cb64429b2b49652fb4d84a328127e35cebb790a46d2e45cc741e4e38e069112e49d8ea117611e5594ee39392775aa50f2f)))))
(br 154
(br 164
(k 6 10 0xa32aedb4f44b9ae75cbc65a0e41e7a5cc993ec55b0c5cd5671d3e5f272d65858651871c9c5dbae5e1ccbb3acc36dcb432cb7558cb2ed8e519b630c83952ab9eccc9394f839272d76d1574f97a874b)
(br 84
(k 7 12 0x1a9196911a6f519ea519633d46a5a7a226cb50ce75304cc9d6e49d9e44d3e43ceb0ff2753b8c43ede4f6a645c97cb5338992f52d0f4cc97ac3c921e4c8953d7a8aac1c8752c5ba0eb0cf45397db0cbe4e8f19e4fcdb4f46bd356e33d3d52d2d1d73f8393b44e863ad8244e5f371a675a9e458cb1256a9989f2672f6b8cb3062e3ac99cbc99cf56eab)
(br 76
(k 8 13 0x1832754d6f10793b1c30d1f6394bb7dc4b58e397897b1d2238cb5b1d4b5112d9fa0631cabcf463cbe4f6118e55e4e24f8158499ac2c0906da31c83a2e23e4f6118f514894b21f7111f617a9274b497d8449e5f5152e64a6a0e49c25e4e9fa670718e99b062622f3f11f63a6f2d2c3336d8a998f0726e71d0e964b51f51de493a26a593f51838d4b5124f6197b644787a3696a574aeec4924fc47db471bd45b9f58225c97cdcaea0467a3c24e2661b1d2319)
(k 8 13 0xc713e52923611ea48d3439976485227a9247118e2ac92a68abb08e3071a6aa9277da1e49e5a484ab5865e5554b4b60e8f14230d3e5590f7a875488bb29c2eaacfac10da7a8b0b1cab23d222ec911854aad25a62497927326a4b09ae61db4b6a96421362c8e2d08a27d2b48d6085d1af0705d2960e27e5e8f3123eb04a1ab51216ac720eab16bb90ab8b8a33e9165120e99986459a42e8cbb08cf56a0523191461aec1ab8eb2b51352c75a8e862dc5ba1ca352e9a1a456ae2226c36d11e911f699a965ed9))))
(br 166
(br 150
(k 6 9 0xa70ca24ac36316136451da4b0d26c6c308b30e9243d32eb0932948394b794c89954c4cd08695ba8f3b)
(br 144
(k 8 16 0x1331773b11ec318ea79579f87d996add4cab9d9734fccf1af5331cab9e853ab49bce97318eb9a9f2f4ccb9d0ccea3eabcfeda25ea3a7f9d1af734eec2144be892b49a46d8731a4aa1cc9232d6da897312f4fb4a054231c27ede4293b2ad2ecb19ea319632d1f4ba3d23091ae40a8e5f4c34893b176c3529174cd3b0d2c3b48d711f2f156528ab29cca45ec2284d32ec9740b2c23d024f4d2b8ab612890d7112c353e5e9fa5635d6d1aea599871df48bd8452db676d91330bac3348cf5bc34a5e121ae2b6137d0d249508559a5a14ec51c9253ec2d70c2c344861a25b235d8349)
(k 7 12 0x4dc99b6c2de4650e3ea32ce539ae1eca1a3f6f5851e33e6e5596f63cbc8da564bd2b44887a9d4f45d89548745618dcdcabae65593f63aa24fd63b0cbc20717b0cce1235ccf27684987374cc59c9fa9d3330e372f21e678b73066e46ca19430930e5e213775b53b99c5c999872bb48b330d4f4ed3319e2669e9998646cfb30d332a61f2f4aca798687a7e35cc399c8e933d)))
(br 184
(k 8 14 0x26e43e5f65123a1d747592e31c85ca871c093fb6979349132126690ace97a962971b2ac99a9753586da4bd331574325f4bb18ae9f4ae9a4c091b3e8d2992c28975923182b0db4eb28ea592f5ae87636196b23e9795d83d0c31ebb3f4dcb5cce2646cb751e772d0972a65eb694314b8dade63ac32fb284c85ab0d963205adb4bd4b5843984108ac2eb0c74c912c396d248d9f6225864c89bd745bceceb19ec311ba78d7aec1c7598689dac4b53254947b4d0f0223c992d33b16ea190f5498da4c8c53ca754cbdea1a49791bcca646bc646b9424486ba648960d26db3d)
(br 178
(br 158
(k 8 15 0x14f4b4a7a0f270c17194b29f3b8d8b5c9d8e5f53b4b52b44e248d835c6d3248f3214a5f637274b52bc4aa42eaa7a96b9c6cb7938cb9595b5cc6baacadaaec7978bac9d2bc0c2493927d292dc0852c9f3212752e25122ab2729d6b3ed522b65ad9655e5e5bc9d2b84d844b497a6e912a53231d8289881a64ad29ec1619819d98984c6460a0e878a56793b9691b9b834b12a51465092246eea204ab42c265e31e57691274feba49d864ec8736d8b59e9e4ded649d3f83859986b5c6c8497393dd53f5a65e28f274aec349)
(k 7 11 0x1b92c256a049792b5de1e50e06992369fa8e46e7646c48d32eb236a1b0db64dc4fd4ab3ced464fd3b0cf47d5a5be0f43899434ec8ca769bd449b9f76120769979132276b1375ae0ea1e04d4d4422727b59f7612c2a198379a5cb459e36b091fa18b7584696e49196bb9abea5a644485d348db4ca3c6b96eab089366eab096f4cb1e5e26edb59c64d6f5a6361336f5a61f2f25e9dd2e3349))
(k 8 17 0x2875d175585b32115a236479448d9a48911ea9ba96b58460c66ba49c52dd6ab4929ebd897d6d4f93a9616f2752d5311ec7ab88f5ac1752ea5d5e424bcada892f3ec65a3ec222f6119e5198947c6c1575b6594653d515851f2f0c797ab52246ccb24f2f16e97ab5421744f9574bd1f610d697ab45692241d4a2363895b214ed2bc0927a8830a96c3894495727664e5f892af612364ae5e91242a1039d0b1232ca540a244871211b4ba969129689ba8a130289609a6d2237615a5b9052c6e5e28ee3584ab93a57891ea49d5124e51e5f618488f11e7152a049791b24e7dea493c27023ed33b49a5520da388924bd2212513891034891254ab448b063218497a249daa4a79245ae3623c63c9e5e1a50712ecb312494486954dd46392f4494254ab4978b599f1b4bd07449536129eb5b4230d3334b06933d)))))))
(br 82
(br 85
(br 131
(k 7 10 0x296b522445d32a4cf4a288596c64345615164245d339ed6499859225499093396d341533f658cb19e995a8a12de7f132cf31249e928ccbc96cfd8e21d773512234865a46920d797a7a5d254a34c951516322dccb2ed5341)
(br 141
(k 7 15 0x42432d4f97a6f190958ca1345296334ad61cb467a121224cb5e9e665698bcf49084249797b2d6e4fd8e22e61cbc908a92667a47d3dae5152d277210d797a7e5a66f3d67d340e72f4f4eb5b84cc9ceb30d4e32d8e24e9b9ad4b13735cf447a54cd28d9e149292ad9dd3d464b24694f2f132cf196214de67d3c298b74b67a8f6bd044cd3f5b84f8b8892654e7584f11f41132a76785baa48127a97a65af29)
(br 161
(k 7 11 0x4cc3354525266ccd972f4dc979461cc99a0451875669bca8cbd973f14e25e9e53c4ca9e53d14cd9f94b9bb3c30d1e18f3312e3354f3f658cb27ec756c5c849465d9d69989699745334eb9fadc2669923e5e4cd6ed7)
(br 151
(k 8 17 0x1032ec8bac651442c9c8caa4cd9992e7d8a3719d6b7132918cd33a2e45d2ea58a4a449ea8b59025ece6b6591e2447f2d5674109e2d683290ba32ca14c95b359389e90995d6484d3493d0529283359f9760fa9712ab74dd46cf16610a9928c3f90ab31429fcad37678870b259861266aa869dc939ac42a2439a84516aa869422f081399225192d4292e669bd96c713f0b32533327c9c2449e4794f8bc0c93a5d9640c5691f27619760994899a40d0b2712240a5d9e0b393b2d8ea70a8a16664b8d9102235b250ccd6e16ab730c18467214ee3d8851784f49cdec73ac6183bb0d1393a5d3225d1ed7)
(k 7 13 0x3981ad1348a42a2cf59ea791f2724e47a9f3316589935425453787313c8f938c74f62e4853d28d9f3f12e6b851cfd9e4cc4b96f89a8a214df3f638fb19a75cfc4ad299fa6ecf13f359f65091f1756823e66a2b5d1725b371d7471469590963a2e9bcfd6f4d)))))
(br 91
(br 154
(k 8 14 0x28d194a425c9d234b225c8d309213489da2f595d54d1d6ad3cb643c8d76c93311e352766caf27924223c6b194a6c225cbb1216ca520da684eca4e222c1e9e55a8130228c876c8f21b76f308cb4fc979964aceb28db3451d632edf33398c721c6b99683cf438d6a32d174e87d63cbe4e1c6cf30c27945008f221ea2cb196309a465b652e991451c69a0c299a4e9d9e55a0c293b1c43ad4359c66da5d32a11764cc96b5ccf2edb61c668a9a9924e8ca831721c47a8acf978d12ed4635c55d97274fc8bcce7aa9)
(br 148
(k 8 15 0x22c611cc519ea64e768518ecd09eb3ce3ab8e397830cf637271334b4ee7a89d1cc758d265aec8fa5c36e3e2749765a5a0da693311f5db6ca3196968fe678eb210d22c9544790699ad4979b69d38867a42668f2571a24119a53b6c65aaa9da5b3342838c246da6661484309764291a8c9e55a811ae7a82bd5c99cbc5da67431c71b16621cdb3e92b8927696d84ba35c658e341a672f196db08ba5d9632c83c48cbb0cf4e233ca793397a7acb38ceb23699b5e9a17645d9f2f24e5d88f67cf50aa93021fcf28492d197811970919679398db4bc638c7b79cc5693f9ee04c227423d966b1ae23d9668c6c4cd96815488b0c7658cb35eaf3d077516af591965258e32d6a32d3b2f9388b30c47bd4459a49f88150e5eac84f2067a1cd0e50656cb4b92f25c97ccd0f0974be1255e7655e4ecf34497b1d0a99)
(br 172
(k 8 14 0xe346433d0aa696466893ed50a45a1a6919e5689714584a33612b490d359645c93a664f61ecb27aa6d5d0a43d3f7a87ac25210e699a1420e434d10aad9da04a689d0d7a6d56425ce8a1c7174eccf28c87a0b6449e8290a1a18fc59e848e6f3d5150da69172133d4855aa114d84a1a31c97c3c63d1495945b7ccce642484ccd0a18e31e2f2f25e32e1e38e7f2b4b831e5e4aaab410c7196599ae85b08c341e6f3d12fa08cf41c4eb2d519ed164e99)
(br 160
(k 8 15 0x12d46d3f19acf0958f835b2ce38b8cb3367631c41b2cea4bca3678cb36c8343c24abaca9e8cba2c645954d3a8d78b99e4fc569c659cbd0e1068151b644bdb2a4a32d11b231c42b3d176d9494392a58c67c9c95977690b3499ea8448db2a8a121334593adb21c75cbcc21d72f24687196db19ea326e32cb1b1e5e30d476f398eb424758b397dbd0a4ad1f147451b73f36f1b23f2d4b871d142744e86551cc896d849fd55b284955a4cbc33d0746d16950cb19e99867321ae61a48cb33e1232ea33d93a6423e121cd6153471a28e39391f4cd2d24e6b9a238d9ea6cbca32541ce4f3d4c93d146cf1462cca320e5e9ea66761af3b1766bc7c67a146bb646ba4e9dcb50e09993b8c23d96719b67311e4a90e6da0e2ea9)
(k 8 16 0xc74ec95c3c9f8cf31e5e31ca7ac6b4c6e321d73f86d248b89595a762d32f4fc5cd6197cee121c5612661b450d93a91920d0743871e2c40a0d079d91b2545bca9a2b6c4fe7675a8c8fac28ccbd332d22e4bd1924f6184851a16d218e732128525a47a5c8b885b0b1246cc784a93274c842a5f0946569525a246cc4c243c90b691274c95b49508959a26ba644b6ae95b3c689f6a7cec418e647c5d533d137918db8f85094469246999792f26f1fa28f51d74907228ca94c8b4bc8ebb4a042661e95d8453932b49b254d165a53ca7d14eb29e42976d72c2678b99f74f50d615550236d33509a3092763c84534881509a3690a231d424eda3499095126e5865e908db8bc246b9096591b4ce764dd335088168da4c99234af024b8bb509a34914f345338da4655d338ba56a99e8b49e54926497aa61b4d)))))
(br 97
(br 86
(k 7 11 0x1dca19332d1c74907351c7c3b8268ee91598cb0fe51cbcd61cc838f851b1d5745c4dcde86cf11f49d034492924e7940a7c224e62642a9cd27252cd3c8c73f9760e649d0c409acfb0e71f48a9c3b8fe504e61cd46144810ee894587721e93cb437a4f1f40d228f)
(br 81
(k 6 9 0x1372ae48c979791b9bb3c4ba6e28b3725c4bd0ccb4f884b6c959b74346d8f1f18e204fb4f87353529478751fc912652f0f)
(br 76
(k 8 15 0x4ea9c8f16c99a4e7311e86c0c4d61e09f593c92b4b50349e7a89a5c38e8a29e1e75a6626e87a3c83b788f3ad33145478d747d2643d4ec7a5843522a7818679ae13e1e8f11e830e62da061e4eea79387d3ad4b49c538fb454dc19e7936e8a9b9cc32d0653a742794e3eb1c3b9b640c6327a268f18e29e4f0d0c2848933cca52f2f12f4269252cb3ced2fa294b18edb9688baea43e3284e049da5e6d92b8922f6124e59d267a33d0d3132d19f3da68a71ae5393c93cf49512e45b6e8216f978978bb6ca594e32d2e7910f45a56531b)
(k 8 12 0x26d0313a4dc9c49d064db3c6d99a1c64e276069f0355353a30281d3493a1a1ace65d48a9c8785b1064dc3e9a2432925e8fc2519388836c8e31c62ea9aa71c67120d229708343e4e8188949ce60ea914b8af9fc3fad43d61236e528ca5c4eb44a2a6a57cba33ec224297a6b64536da276ae53a2467ac21966309a449d49eb3d172e8eb1cc8fd2ca7a5c67c0e9a1a51938a465e4648c93c38b6c8bcf44b5194887140a5440e5e9e909278c76d8489a44bc24d94ad342e9b625d1925ed94ad0422db64aca6368f))))
(br 103
(br 86
(k 7 12 0x2ec5ad3253cb4c0b128ca933d2764be929685992253c25499088ba6e97c25499ed34a2a4232e3250ca73449925f099ed642051734499ab8d19594f291a20e6c72069125d3225c40aee2e53cd4948a32849184831166913489121c26cc2956c840d669125d3341)
(k 8 13 0x214319371b27e23c2464e7365884a8c48946514c7b98939cc521cdb2990aa465b28f97849ed699292a2c2442a9ca48739e99a6b884a6676a2d3452d3d26e1223e4e264a39d851cbd4ba2d044eda252c87a4f3d4bd33298dacc8c8819e84b90e9eb2c42502a3a08814beb246d0714e3a9228f11e3ca8cba5144091bc4cf465947350a38488f21c8fa76a354d044788f8d86595c4ba868351ca4e2257452371924e8c91ba4cf432e32bccb45192722f4597d644382cc6e7a40c81ace5e28a832cd474114628e86838e34dcacd165f35047cf559ab945a188f24eb328e5e1672f8dca532b505b104419e438a1d022861a26c44a1ce64f445e9a1fe8294a16365041c5024d4cb504e7454dc91c6e0e51440ad49f9454f65f091094086f54d0546bb))
(k 7 11 0x4cc9f23d1f232a2cfc90897a2c1c4a51e3f97324e3e24e7f1b07518d2ea5cbc53943998a5d0533758970c28fd2ca69ce8a4ce2659c0e6994b9474522f136583cd648bca59aad10f65acc38952284854087f0818f9ed078d88151853c7d5abb)))))
(br 154
(br 85
(br 151
(k 8 15 0x4e9424796e51b64568cb2851217481a74c5284b2274b56cd647aa5b191ae35d9635d8a49d9ea918e40c47949489256a62824a9acb2dca34e94221c1a58e619d69112e8b94e63a24a1609d42dccf163539036798e91938aa8c633c9c97142c76b94b4cc3a9554b6cea88d7b79c665e8b2731d8635c8c93dd616a59ca199dbcaaaa2554a1acc9c67aa45564e97898cf3acc351a6419659aa6c232c8bb64a95269a0e64bc9c4eb0cc52ccb74c853a44a325cbb569828d)
(k 8 15 0x5155531f5321c9999f3d1b321226ada569da6717090c9d3e47921b7d1c90d3c9e84da644baab1733e273f22e9e899224ea46b04274b232c56cb49fcee3228443ab5121f4c50d65190e49196489755216a449245d1d6659c6c13a89bcb4a89ea65943270412858f3f18f3311e678d74b19699a7f3d12e1bccf399227a9d6a34c85d09789946992b493b051b0718e3ae8a4b66619632ece50b1ccf9f86798256c4e961973f9e8b730432d0246ab64225b3741c4c899489ea61b1cb751d0c63a6620e60c4e969e8c3518b73149d2844fe2ec13a8912249992b40d2213acb90d64d91174ae8a7a91348aa502182a5c5d2b1966cc851a4fe534d))
(br 103
(k 8 16 0x44ca727c2271936529a28cb50eb25d11e5b9455193e7114e9108723d075396ec51366ba2619651c4cd726e8a48aa43e8e2a6a8444ca6b0e8a32d297a8f51773b286b228d591ea81c64a948ab451902a991e718b5948c30e69ec9ed624f6730c54a5247acc43946c5b0851bd445a6cd710e4bb2d6e4fd0318e61a8c4b986ad27a6bade861b2b719465a2643d86ad1136596ec5a688f31c89d148f99622ca750c9e0e1669fc4cb7a962974523e06c316ad718a4782dee6cb1b2c32ce8a718d92858f2797a6412f59408a3248e248847accb725ed119648ad5321464da6421d4e59946916289b509d41276cadcb34c88b28c83a4448a058a1774d26542284d7226bb2cd520f2731422f8cb39c4c2ee4e89a1c93a445da6c535765189948b0d5a8d)
(br 91
(br 64
(k 7 13 0x45d1f1524ee0f270ff2d24e75cfc55d962761e998fba29274ed3649dd620f451eb3f1ae4ba9b0f43d64a289d31dea2a4399c636586999390f2ab272edae21d4d24e9975cbc586ba4b9522a2a94a45aa7650d664e10fb0aa75999a7f3d0c35a927568d72dad90d7b7a4e45d764bd64dea8aacca53a50c84549c66398675936a3)
(k 8 14 0xf521d3d2b475a7a9d136608439e4591c53a1c542751a6968d30fe60d84a7a3ecb1c70793891bae7e47c65a3f45116274a999b5c879573bbac96a7ef56d96f514b5aaf270cb93a6ccc92eeb20e35c97878979f83fb2c47a9f5741e4e871aedbac8cb0d2d73d46b87fb08cbb58d383c9c93cfcb0cce7a3d487bac63a6d4628b6f2de96a5c4ba8af509d2a61ed73ac30ec22dac33336f4e8cb7187330d8e2d6acd8438cf34953e8b2797a646994f3acc132d0793a7e47c4c9d70f4fd336d94543c6ca6c6cbac87982db2323054f938eb9f8d987a1eb225c4cb0c1b2a987976d712e30cd7a2843986994e8c371c9c93bae5e34ceb30d463acc1286428d))
(br 97
(k 8 13 0x3c92246acca7102b509d4f92e8f8976b8d7638938d77aa3e9d3454e1c649a0759244718e36c92bac92ba4d156a990e69489735c27d329da532747d3a21c2530f4ca3c46529409134ca5d6a43c39d1440a529709636e8a71a5226481a44ea49d1a2b30325e94c9c9740a754ecb09d5392e264a78f8cb12e53c7cc7a189d43c81a3ea731e5ea30a39490f4c92f25a9909340d3252d0246848a648d97a870f47863a86979cc2663e8bc0d274f979464894a43992d47e9a32e8647c81c9e5e991228d53ab423c3ecdd4e25cc74dd6a0cbac8d28f127ac8d3374884fab4499d65211e639d4879b44b9f411f5952d3dab8eba188f5165eb524e40d0e40e9640e7a52c47c9e5ea7206a34c881a3e8ba3cd71c651a5d1ac1)
(k 6 12 0x13ec112f4cd2d286eb29d8e43c9728d074bca76290f5990f514b318ea11169fa671316651bad82991334dc96c4d42539667516611e59b5d136091f44ca6b5d768d)))))
(br 148
(br 85
(k 8 15 0x1533d40c9d4f27b3f18e5bb047a8751ae99378a333284a6453b06b21fcc71968f28c54ab29912db39f647ab502212c735d262ca8d2d46bb149d2b45db44b990a1d7612151a35c8340aa439965848736b9d6993056f2f173659454fcb326d8e4bcb356c9791e4dd3d6e13d65a04932dd4e4f4c3334a5a6d9e32c891335b94947aa44a85a93ab797a65af1b0996b99e3ad335b8d732e2e45ccf2c24cb5e9e27acb18e67b34eb9f86bcb53352d3f9bd0c204d34fd33658f50973d509659c675cbc99cdd6e32d371d73f21275cbd8e2a4992267aa059e1268d09f65a7499224979455baa5af4d)
(br 103
(k 8 14 0x8da5447a5e6588b23c47a5d6e25c8712ecd44c9b56aa41ac8f56a245b9a224ef512e3e9274b5ea5d07d2dc874b8398facb3d5464f9c56a07342adcb56291312f5a83bcf52f5bc24cd0b7674e232e9b45548cb0cb9d8a316e61d36ce53537bc9ac52e5e8d883196a3186a7a7e9b1f23e7aa3254a3c9688fb0e8b4356a048484d88b2ecc351b344bb14398c228cf242ab5021464b91f50c8f5dab5122dc9792765d844be3ea49974d29aad25e8554a344d88b848975392f22d6632d1326cc35185b9a445bd599688a34bc29c8f196979f48d0e6858488793adc4be1e5188d9bc8da2acd522dd1b25a44e3ec722632e12a90d28990e97568974fc55d2fb2957aac24b5896acb6b97893cf46bcbd6f4509eb2eae5965ea1d656a99)
(br 91
(br 76
(k 8 15 0x34c24969c6f508f3b9ea49b5c46d57938e37a88fb2d4d848a4c6dae870694ccabd8dae29f5750c3ba5b8113a428ee7d7592d4fdea50463d544792a3e90aa9195aa941a6a761211fa7a7f1b1aeb2d5d4321e274d78fd368adb18630e1e3acf54266ea315a49cc0b5cd245cabc9dea35c851f69d127b28eab52aea6ab6124255724f6b50c87aaeb5a8765a2cf4b990a4fe4e2749fb06c235c759ae848cb939d43c92e8d0eb9bd9493cf46ba4f4517393c36ae4fc97a18abbac6b9833313b0f51509a6d64718b5304a316a84982731ae60986de3ec9bbad0a266a6c24598738d90f99b5ceb548612ae549b6f52ae6198e274856dc24eb4b963424870b565b0cc70e6d73ac61b8e4f2f)
(br 64
(k 8 14 0x8326c26c936123e23e9f25c1b4d13685082419c67db4435c359d66b9974d061148f224d848566a343c92e27c731e48b25d1a1a50ac503bd955584857125ea6c49f18a9738ad41353d3d6c23895528a4f4e64b95dc48f5ce9c4aea7a7ad86fa2145736cced750d3a8519c465aba86d851a1af331af571ae2c27129c999dc9b848d7aca8acb1ae66a8b1fa6a742748521ca328632e9b2f073659a66bcf6121af9d5368a47c20c9797b2c6db5dea0d61ac93610fa5d5359aa9152ae8cba2a7a38ce62ecabc24b2d648f8e65da4f4561945425274393624c9b4ad371964713e4993fc4849b4cdb54c7c2ed596dd0d9a4fd4d2866dd1430cb5eaad)
(k 8 13 0x19c9b12a4250aad136750e6a68e34a95a8d09516895336fab286695c66a5adb5246da5e4a90f9d2e84121c50dea75b6c848876bcbc65cf4e250d3d12e24da66db34873d55a0d3849d7651750a25462e3e25d17659336b9d6cd212719d66bcbc425966bcf69a34c24d09b0a9ad724e870922767592433a6f55596c2266d726653cbacb3ae9acd23ea30e67597321f4d6bcbd1aa924e758e311693a6d0a3acb5047a9dd6853a8bb0d28f926d73ac93b8d1ac1)))
(k 8 13 0x13ecb2b435d5256b0456a247514e335452ed5231c4fc4c47a6d5a8108fc258a43d1b21f2f548d734d6647d5a43c9727c1cdae4bacca360a6408f9fc936089d49d129f0c7608c744a3d5a2242254e12e895189f5ab04ea2545753a0fa975ab2c5a8c729d3aa31364790f52c7323f274f94524cf54654ead4089d12ea312651b047191e53ab51a1b64ec6c4ecbc2587d49b0443db632eb243e4649acc3b8f54090f25d26918cb50d2facad493897a9b494b430a26b590291c7d8e24cc72754ead2d63054e24e1e63a8d32c3))))
(br 160
(br 70
(k 8 15 0x11e14693a856f094642de1228ccd315224bc912969d6c9a225e6693f24f6512755434ba35ccd24adc97a4e849d6bb15667acd536114266946284a94391723691284a96d8b33142ce12a9678691368119aa1244a955a142e94636cab628cb24e1ce5ecf5992724ecb0e3939d70710793d6454a548d95799b6c84a8ca284bb3e12555d623d555b454d164f2f5b92f25eb310325e5e8da9c8d87f9392eb713a67a8d86991175d9662da4be8ad73d4eb11b45d52cd1ae97a3634cd78f8d78bc256e1434514254c2423d5266aec97a3e28e4695accc5678bb084cbd6e49c6d2b14f6ba0f23559095242756ed923e4be469961d343d468a1d6e1b3455449b25e152b70ff2343c9c59947096786b25448a1ca355828e12811169924e47d2753a4586ad)
(br 76
(br 97
(k 8 16 0x48d5d25c4587f43a7b270b716f59939b624f619e946cb26651533b796f11f454b52e4dc95b3c4794f17819456b48f98f651ea75a58569659eaab595ad472dc6b96e969472de92aadbcc716ee311eaaa9f4593cbca296f2932740c5aa5e5e1ae56a1c3994e63a569616ad7554b39e84eadcb32b5b62dd471b2664cca3ae91bb78a346d2d4b8869c72fa5d0caeaa22dc75255b223ea711eb728d3a16ed9146916291f4bc8fdbca49b75d25e8b99f0352d5b4d)
(br 109
(k 6 9 0x13f7592f84b148d9d6a907323e122128508a7d508d72124523f4d4e93327e8f91b42c24eb54adc39943274a72ddd6ad23e7a9d62ddaeb3)
(k 8 15 0x99a0635c83d654748e4e4b5a20e71b42491c9c96a0eeb6284bb5c176ab2763cbc6b8489ac5d20f5951d23939665a8d163cf434cb56b92f63a54a31367a9276b8e33d4d7b38d7ac8d327e4fdea6b93f758c72c2b5b2ca2c1e4f67127ab8a2c9e0f594391b2a4c712ef521a0ee738db5c2adae4258aeb2aa1cd0e09e736b9d6275c6514b363c9e5e1cc978c743c9c9b12784adaacb5cabbd67a3d49b3ad46b70a19396e5693759893a3d555a91b276c5a58b525c8d91f092069194e839c655567270e6d7156122ab2ce4632cb35b93f20d03122b3ac93e5e50cb3166d718e9b4a8cb26e32e4e7a9ae2d4c74092737dac197275a95231c65c9d5b2313f2af27b393f978b59eadc12f276591935c71c9e5e83d650e32cb3137b592f5367e536ab0925a84a6d46cf)))
(br 97
(k 7 10 0x31284a32b50955ac6c6b94e25d3d5ab2c34847e126cd34b59d53a12f7525b895aadc3ed2a29d3a50c0d6cfbac7d6aa319e1a4c591ef5be8b72e93709f38891a9649a891bb6c7e9a2deb246c75d0e32ad)
(br 85
(k 7 11 0x24f752144892b4b51bb49a435c8f97893cbd6e5192724636d91ae32cb72ed3a10e851074d5098946c65d0d6a32c95a36a13ed4356c24848f524897ad4c52e92fc4945b08c5428eb56c645185d9e97623d8a335095b8519226692462977121977d1ae25ecb40eaa9e97435e5ea18c58dd96ea1049142846daf45244cd09d5bc269aa9)
(k 8 16 0x20ea90a7274a98da0e51aec3d54532cbb8cab46b8d75947508a32d333a93b48d1fa6a748b92f4f443a5475a68874f49542a8497a7632d0eb522e9d90ead848ba9d44be131724eb095b3bac8852742154248d3a8728db228a3aa743aad4c510e9dab6324f4cd25e9389366c5c6bcec34e4e46dae36d9a8754adc669464a81d48584a856e538916292d424196a38497d49c43c24d724dd4594735190935e32715a8a30a38499ab70b2c26ea21ce2b527693b1552196668a747d0e0e72f46c48d35470928a9dc64518a347d4366aa55acf)))))
(br 76
(br 172
(k 8 12 0xad27e27f37aeadc55d6f2b2c32732ab685bc3e9a5becb2f0db4de2e30c50dbd4b44c6ba6f17978db50ccb0e64bade574525e2dc5bb04ad2e8b72b4c1ca8b716a491e4c1b68879032deaf372132b0cf2de1f2fb28759ea35eae83cdcb5aae83ccd2bae839adc25deac141c50d865bccc65a872ba2c6435e324fc84a1487a7ea2a5c45d8703978c311726d6e852875d187039990718e5ab3ca2b6c879377a936b71814ba06c3959812d661ccd03918d118ec122e719ae63cbd0715a71a8a11f616086ba076138d4597b0c2aec2142e3207615165e83b3c21eae8389f5ad079b92f5ae8a2144e9f6aab2ec2b793cf42d4aaade4e3ee562e72718e48b0c6c98ed797858597270cab0d4f93cbe9248e9b0d)
(k 8 12 0x5bcdca39b72f26f3326e33cc722eb797d8436e3f512ce51a762de6618f67266db28e4630e3e36c3c91e46d9628d3f23d9eb7246c331e5f4912a2a4b3d244ade75235c46e9375546da4aca5aa436e3f79a286bb0cab48c342cd227a889de68a1d6519b697bd4bcd156e26c9196ed744d9e35c49c4d56515615442adea4acad48e2443dea31cd9226c13168a26cad48de42b4f5b3a5f4961cb4a79ea4bca8adc5baa2a1302ad84845dafa91374bd6f095483056e59bd497c24978a991b5c53e3699b0e933d))
(k 7 10 0x44a2e53b0c23daeab133515ae7593361adc6bb3c618d336c56b0c9d9d61a51761adc509a2cfac85722d0d1075598669081619e42758689b4850e1e8f99ec3a4c846785d94ec35686793a56a0469b4469a856e23697b3c4dd2f67aecc31a235d4233d2f54ade9223e59b3c4852f4cd5ac311f5093a54ade8b09))))))))
(br 139
(br 94
(br 166
(br 148
(k 8 13 0x121294ab21252c6c988d7849eab70f553897528bb55cbc42492234c242ab44f845b5d36469a632e5e35c6ba94a78d88f4d457b4c46d0d5a891ae8991b1b7331a70f848cb11b3da5edb2d22fd818d9819fb8cd77a8f743cb70cb47cbc7b9af1b528c0c6c6d8d39e8cb5fa5f0f16e2dd7f3398aa47a8f50d77aa628f8d8c34c55ab123635e723085898ed713ec310702266a9605ea1fc6baa5811af395281fd2f4f9626195e2bcc76b8c352ce6b2266a1b5c32d524d96ea1b6c8fa86d384a64a796e18f130b75de7a89b5f022be9aa871330c4c91ad7ac8d74ce62c1)
(br 176
(k 7 11 0x10926f6f17e4bdae7aa13692122bd6e5566f3f23695d2c7aa7640c8f50e1269469c26b235db3332ba12299365a51335d9f8d957667350ba3a90a05d58a44a5b48c334c4da44a5ac8816c82b6b28909b6d9a66ba0483a4613210c36c9331336b91b52da55d5485b903245532f0db2edae47a87334de1341)
(br 64
(k 8 14 0x2865f5532f0295289ddb4a56b93b6185bccc4dcde13692d22dd3231c97ccd3784d647a92244eea30c56a44d9accd44cdae23d336188da942d88ddb6663f88f4891b4cd4ad7549322ac9929cc310ea56c865c0cd31334792f5da7ed714f50e3650d5626d8edb84d04576866985fb2cad4d91a11adb35d6e32cc49231b4cc99897b8d3787e348daf35d19e21e8f29636558cf35ea69bc25522b6b331136308b7294891373b13b32cd2c3b48b7226618a49785289ac8ad34c478d7a98f661a6c978a53daa6b71b68d848d7295b321)
(br 50
(k 8 13 0x34ab298ce4096424cd21b48d76a44d91e8ddb67246dea136cb1ae9a8699089b34e7b07ac8cb113b6a3d431367f15665b4c8d84a2442b421ea09c48d72bc6b9c69bcd4c08d79ccf46ba5f3127235e7b093488f1af1b588af35220a62d711e5da7f09a0aa411e8d166b21eb691a9909379ad6512605591af319c838ef3352d33d1b64ddaf3154b0455eb238cf52a471de423583599a84d98ac71ae2bcc563d667235cf5a08a911e63ce447d061299)
(br 190
(k 8 15 0x2ed532f23621fa954a1246db38104ddbd032ee67591c64faee4ce5e3054361933dc895e6c609a6c3d08a94bc87caf124dc61cceb36905d4c8ab54b526caf33526a9d95e619375a4c76b832c99a844da66264bcab31dae2658669b689bc4cf71ae4dd3229ed754974509d48d09b35d42469570258c44c7163957350cb4ecd7508c74ca6cb71ae9daa54a22cc74f5750cb6993646a24175a644ca5175364bd6e46a64b38feab93d4de66a98488d26c23b4cc4933bba5ea11c635d8e1a4929926ed905d4d96ec1acce49d9824889b35c4da94b69ae9da84c19c8d76c88fb5ca1ceed21a646d368927aa1236918493327630e86ab286c72269db8eb32114b4c9b25490936484a6c9da126baa4c6d0d4a21c84a644ca44d9046b6c5fb2e12a9478d7364659a9295ae84aa5764e6ab41)
(k 8 14 0x4d42455671a6e0d33398a837911a4c9220d33152986d91b2364aa1b263b5cc3b686930434aa6633910a2ca722b5b224539365c627a912658e15a91164994e46bb66de4c463ce66f590d221c7516e569854230261164854c88509ad326d222fcad214a58fe5e6673954c2455e5e312a196ef50a15bdb499c26d226499e9497da509ac913246d730c38c4db1e2648c4cc6cc76b9865bc999871b2adb45098a5b889a845b9c634d8e993488d2ad6426f42676b221c6da354246d53226c74cc2672304993644896e40d835d186d4adb751ae4feb21a4f5aede4618d7136e3142c7b68c30d250b1eb3399a82848dd49a423650956726c8d7b4db45b6d2911f641c6bdbd562e71330dc61a6d744cc363d642b5122b5222dd5950c264235d0916369909b6a872306ba455284b6c46da911f6d6b9ea34c9984ade8249))))))
(br 148
(br 170
(k 8 13 0xe34e46b99db0a04b0a728929e53dae3de264e5611ef7993b041f72f9392789a646d8b52aea931238a259622c2fdc66d9ae7b0e249d5fb39c649d4345a3e360faa1c6c4be3650e4e4ba056e1b71b4cbd487a721c7275b88f978f535e3611e711ee71a26854088f2a47121f2f0bda7b3993c6d1232d3310f0f097505613092754c6c8d88771ce532a5090cbca5b2ec211a69b2d1258863a672f1a644dc630db612edb38d63394c899d84349621a5333912e29f7da58f738e4f431aeaf96f2f60d64ab99d8d8ab97893d5d2f33a674e242c6d5233b1b58893d5c4dc6d8331)
(br 174
(k 6 11 0x5ac4d314244ccfa848899f5836113d4ce266191384ab64256e3dd83572264f58e36eae44cfa26612226c113e27c2236d829911a56ac6b339161605ae163a3e058643c890b76da661226cb1306631b)
(br 154
(k 6 9 0x1652df61092606c2892cab0aa4abb029914b081acc8686ad0abd948d1ee9f549574cadc24ea1d9561c0a6227f61297431ef57acb0450c89d94d23dcfa2a46da654a30cb1226c794fd2923b2a66b339)
(br 158
(k 8 15 0x26da92d3313d426e1250dea491c484a141eaab56cd7659279786bc9d6f6106152a62ad1896ba32389a63ee5e0e7271af4334e3649d5a8927235ec243d3921e85b291346c6badf021c72744c93a12a0ad2850e393d846bce54a50c9786dc6d4bc49c446ce223d4335d03617a884d945bda662a90a5b5c8f1af67849577a835d41939850928253e5ea92ef395285be4e44d27d2a72a51eef52b68790f6b9a709b28a95ac5bd5c5bd0c6b94b391578d8d72df1235e7365c08a5a6ed7316db0c29b8838125e32e86f516e898adb8cc3939aea5b0884a5f274fd571c6979ae35c2339aca64548d7093c59b641a3e3635cacce53256ac4a7aca30c5890f27287132720dd6fc790e9bb5f022bd271aeb5ac96956662c1)
(k 8 15 0x14355d612d26bce45aa1e1ea6b4c46da5d1f2f21e938db3dd2f9fa72b7049c4a721af8911f614e4fa468f54c4e24252742c6c3485b389575a662ad087b5d133e89b13769989897a88516eab26c5b8fa32c9aa984836ed3312949fbd7225a4712136126284a140cab4822f285584adaca04879f643ca1abf3f1a7396593f4e55a49d394fd438da2449e86a090f9f99956943287575b8659872743d3f07f6dc265e0fe6bb6cf72b6a7cbe363dd0935c95a4e34e266b974898fbad18e34db67b9c61866bb1d5708d6672992b20af2d6b3394c87bd0d39568a19a4a1bd4c495b318dac46b8f7272d710f273e8d7272c349f0224ed7ac91b49c6dcfe62c1)))))
(br 160
(br 156
(k 7 13 0xd7b2abb6d1af590d2a508749cd71376dabd1e2b2d72be7e15f6d1af59aa8d718edb3dc5b5b75511e71cd54a9929e9aaba55d3b26ab2abba93e961169348faab53c6b90f272373bb684cdd48d957655761246d0917f274ec3de4e6b8bf9dd547bcd54aa912b6d91b2aaa7936c74dca5a1c8dcbdae3de4e46e76a115fb2a6aae90715e9ba66b24ccab16ae31866bc6edab1)
(br 141
(k 8 17 0x58416e7aaee2436d1e9fdb48d13641d5a52a445b52f20e871b649ba95aa11aeb1a6e439434fca5489892b5422ecab186ad2942686b5594a912ea56a846ba8eb134da45f95a16f7514b612b6ca10f2734cb79eb6449d655773221ed211eb6cf4c7a775d1b65ef32aed571224471a946254398a669ba5ed72aa35ca5ccc9c24c3596e4996d6321d374794a23c8b2dcba23d0b09ba94f267091c623cde366fa40e8e3dd6e52c9caeceec21224dcc498cec43c9d5aa91ae14ec319e30e067dc9c9b8332decad747989aa95d35e7e3dd090c7939b28490954cf493d554a99)
(k 8 15 0x66424a4499c248190999a56991039398f84a76a91b643a6e47ca9a468f296c72adae2dcc4d64997a8c75793738e770724657a7654c7b9598c919b08fba9a3c938bf4ed528cb8c84b1d962c2db3ec4664ee35bd5c18f2755d33c78e232dea0e330d1e2959e57e3c47a32713d4d62b48fc0c58ca555c245b997336d86b2ae9649c38e4e9db2dee4dd332b563431279f849b5cc321d76aa8d73ed4a23f0352cfb2666598615283a877d1d46dd9e0640cd97dd851e0fe8ca4493ad449d4aa911e52986bb718c52a4619246da9707152cb24e9fadc6d9658c8912ddb2294cb2c6b754d8430cfe6296321d528399636438ec6a92856f751ae6c9222dd528516e6ca32ad5590929471ab47bb64839c6911b661a64ba95a4ca858e0e3b1c0e6f2f)))
(br 172
(br 156
(k 8 16 0xdb1af3311a608818b6b1ccd3258d846588d8395a2ddb2226db6088d574b55884fb4c7b9a76f0d399a437d50aac36d960d69b34e0e569b236c17cd29b49cb76084fc4d2f0fa87089315354aeca3d8a561a5edb3dd3252caa9ae939257d20e10e4922693df4d37724632c8f2b6267b93f43d94699ee41e4243a7c62cbd42c711e838d749cd3439130b76ba265fa0f55576c6182839ee69d5643532ba698993e89918f274399d28499d543dd124c8cf509632729e2650a5d96b3b0d3314d96334ab190ea13641ee4e9da654a29d5516393d7d43246266ab350874ca6d86e318e5696e132c7628d7186db2c68628495a7e992065f9635f2fa58d0cb713258b16ba40c9995ad32de7a265431875f2deab37)
(br 152
(k 6 11 0xe32dc48974295228526ab48cf0ff2f11e2d48ab45a537a1903ab96997897d95354f4568fb755745a32b354f55d32b041fcb72e891429434d46bc9cb7609642b5224f582d9)
(br 158
(k 8 14 0x38c4891249cd350b2c9ac1c93adc93935839095b97493903b5919ab94318f575b8a9c0d1525e0e55c6198f270e34df4a50f1b191c6b797a643da6e25e43c1d22449b249c22cbf1220ec724ee34dd328515763956718811b2e324e84aac38db25096245d289792fa1b1c6da86ab132176a56cb8f1e49d2f41d0e4cd2f9bab416d8e49dc6a9a6e41c99d5c719eb43ae89fa4f2f1c74355d6ac11364bd3f4571e43a6e4dd1549dc908f4cd3f2d90e9ba2a9126e3fa4e5bb04ab8c193e05323ec979878f0fe44914874ddb215b7331f5f4de1361)
(br 154
(k 8 13 0x18eb7889b1e86abe2431e87750d313e4944d84b091363a647d9c656d8e0ab99454ba17519366c253cc5ba88924493a859631c57e6447a44d94ccbc6b8d331ce318e5dc488aa26c24ccb7b5cafba8abcfd33455330733235e5e509b21a49f4bd32b720e11e9b30c40943799081908249c3299cc835b1c93aac7da3d3748889d0d2f6cab48392f41c65aac9faab614793b186a741cb771889d3c83d2c89a5f3f0fe1fcd249d3355638d71aebb40d4b43c63cfe6ec1)
(k 8 12 0x4fcb0c9c58ccc618e393abe629695b8af4ccbc5d8c4aec974d9435b85ba5ea12c446a26da2ac7aa3c56d3c83d9c97ea46b975938f59fa7699de46bb6420f4f59f6a1fc56b8d6756f821f491b0a262a0816593383a5f75127488bb468f738d074bf6a38d074befac119607483e74ba11acbb0871c1d2f428c32867f1c72718f89a4e8d60a26ab212864bd024bc8f4c94324e9596e83a67024ed2b21e38d1e38d332f41cad4892724f81635821b638e1e7bcbed22b48926493d96da2263dd5a4cd834326e27e67072569389199d5ebb19)))))
(br 154
(br 155
(k 5 9 0xdb1329f9ea4fcf52be9e9dc1c454a9464d9c0854b6d4b2c6f230c9fc4cb1b0d0cb2ac32f)
(br 85
(k 7 10 0x1968f0a14d91ac111aad1825865ed92865aa662c4999245d839275b85b58cf54c65e3dd82a925e488ba4fc2eb2d2f2dec21f4ae91a51608839ac8f1b74356c642fb4f1ef4b1ae658c76096f8111e658a15696f6d348cb0a231cd2c116a99aa46ba84fa23cd90d2a92854b39)
(br 99
(k 7 12 0x53d3d5b43891352d838119627d236114a6b9862946bc1cad449890e64bab5221864b9f49160c64389825bb641a52f52d33899864bdae4f4c12dd2f93a6461a967b8e3979b24bcd750865a7cad05d4bcf74f96e36c9b57a6439847db536939134bdaea13492f3047ba644ca5e939aea13e947137072b4d90ae0dd8649e5e9913e979ae93a854b39)
(k 8 14 0x1c5190f646a5e1f5124fca58cb2c898cb97a64699f697a86ad11ab713e0e26096e1053156aa48916e60916997a85397e4856f2716ef54389f41cc4a249d96e994649096233e2693ce5364e499976a727d8620ea946579364568bf93a7661ce54ae32f28a8f5304b7ab91997861b6c8cb5e72176d729e5db3e0e133574bc5dd0c97c9c2fe7283a5f1315a2ee72c32aaa19b331718c4aa4d927252922890b640d13379061b52e9916d1827d24471a96261b7436b92f206997a89761c649faeea7a4e4cc58cfe2620448a65eb5f16a93a0699a726249129512182f525e91295335515a55e5e5bbeec28f))))
(br 178
(br 152
(k 8 14 0x44d2f0e35b95a7f43cb51559cac4389555e672c116ed902ecf6ea389559c8a10ba27d1b38aa436d433965869284913122aaa92e85faa4d938869284b19cc6c71969c794a5d4b16dcbd1e1c5390e4349753883f94a4db6e72a111ad95b850ce45f91e2474238f12a911a52922d9568a1a72db16f2f15ac4cf44fac5822d2ea26ce242448974554b7ea569549b271478b4afd0a2843ed693485d5d569c4aa59627a38cfe69152a127ad95b969978e346c9e8d758aa4d960ed42de2a5ceea23c8d96e5d2365d56e7107f8da5eadd4943bc91b2b44db2cb719e32dae46d3646d4aa9b488f2dc26d1e5b88f549748da161281)
(br 156
(br 82
(k 8 13 0x20f191ae9b07f89d0c97c9c11e7f1c4a244d27d0e6483913dc86da771957d27d0d845f5572d439d09095a47f55cd2a92967b913e8913dc8add085ab0b6450e266ba7657e4e1691324e51cca8449cfeab851638c749d2e44d5346d3730957548a96c8d7137034bd6a18438cf4250e27b0c7899ee570e26db0c3f8b7d8cbc5a1fca1a6f13287090fe63c9c38a4ec31c65bcbf3246c89a76e3137070fedb24e9dbdec299)
(k 8 15 0xbdd743de275352d5727654d5752e276b296abe3c8cb6c9eadca9a9654e7638e4e6192438cd74ec50c4ea6256c7256e3ab913a5df47b8a118e9932e269d9862dc5bb6426cfea92c46391e658cb2de4e9d9862d089132a7a924e6bcf454a7b55bee04ab9866b91b30d3ba58e3979ee13250b1c839c75736470512509236589f2bca14ce06267d11e44d8e128619e8d7548a384a8d265b22644d89455e266bcf5422377b55cb5588e32367f226d9226a191350e8ec70c789850c4d3631dae6189493854d1daf3d06bc6ef6abac4d20fe6c9a4a19efb918e6ca6431d962251e5b89b44cd730d32253edb44291e1a455e871eb184db2d0723d0e46c7f55cb55489fc6c2daae5aa3c9fa7a2be2697b1d3244d2f23625ec74cb6c83b424ceb4a9dd497cf54309))
(k 8 15 0x24f61323791ea97da4baa6e46cc1938be9c663c9c71cac4289b659829da5689c481fd331b2dcc1048c6c48aacbeb8e4e46e578909993a6f99548a941cc4adcc16c8d752d732faa1ad6cb2dcaba872b1773b1575b90f54cbc5ad965ba7695e06123d493e0451cb72964f9911bc4a2447957b39f66b893e0712244abcbd37ccaa4216da50d220c3272054ad929635d965ba769593f2de5f09b09895bd4b1c697d5c93a6f5d8c8c4aa54334c6badc87a129dcac9d88784cbcbda0e97cded33d)))
(br 170
(k 7 12 0x287611ea4cde48d95262d7356c32e87772e73bc48a9606c33d48463913a18e331d219383498aa1c4c34b0c4dd210c2c7349213eb5c8dabe38c99918e35bc9d3bc087114389a763de4ea11035aa643de4e5ee76a952893a6d7353c93b8c3491e6463648cafb5d4f4ee0e89372c4933c8aa44bd8e8d92f71a66db39)
(br 156
(k 7 14 0x35c1a69fa92a6ab9424496b4cc24c8ac230ca1b4e04aba4e6b84d8a9d3dae939a70251caba871324f4f15e4f8c74c9525dd42d7b69072a6d71536b8db4dece40d1e9923640d3355cd244aa4c794fd290e44e6ea1849270972d5326c95249f5e8f23293d9c93a8455e274309b4495223d374c942d752cf42662649dee2069d8d7a9889b1eae69d48a9deca997ec711363d5e135d)
(k 8 15 0x2446249144c5449dae2a6a949d1e5ad53b39275093b5b48d91b30686f50ba91156489422deea56c244494ad990832c4d9a70744907548cb38e2446e86848b76c8abc9d537529e30d6f4554b918ab98ecb2de4e46d5395a6e990dacc869448716c92b49d52c1c09074bc44c81e2d1eb3d5cc099952d0e32294f553ca7891204a19094330e5697e24c5957bba9f75296a78af136a59dab429e697a94f4ad37c0b06d226c4d89b47a044d85dc4a2423d22245ea5ac97b5c5ba3c5bd9e12991ea4bd339d871e04606aea5ea64e36c4fb5e12a90d718e61c9d3226491c4855244a540b66c33d)))))))))
(br 97
(br 76
(br 166
(k 8 16 0x1372df755748794b6c957364c11570c923c55d4a1a575dacd14539565688f6096197c0c6c87357503acccca5aae4ee361a71b52d574cdb248c34ede81ccd57accf44bdb228b33bc8b718b45acc349da064cd75bc92f1a73340db341182658b7579573d63619759294f59991f2bc9a86b4d54a4e9848faca7a996792878115ec1a2ca450d4e558ea4a91a2bc97a3447836d3b9eccd1b53add3a50c9b28271add4a50cd340d5b0924638d6e55ce39a8af4ac9ed5cb19b258ce3ab907021af3355cc718f8118f6510ed92262adae719a4ab91b435b671906da31d2b4dc95a6e274af10f0424df68196d6de9cb692b9a93647c6b3eda6891365bb5e8a2562ddec8195f3322671d5cc727a5395e5bb645795f9bd16b222671ab61240cd726c9dab246df6719aeb707f19c9b6da066bcd54b39)
(br 148
(k 7 13 0x43c849eb33126c112e9993332d65498a08cb31eb253ccba2bec5b8679ab6d5e52cc728ad38fce4578fa2beb231d4a34e120feaf272d3a285babe4e99d0c13b0f24e976594b49a3e49c5bd14a2b6c7dc3d5f2f10e4b90fb2b02514fb33cd336ccb4989d7ac6c63a4e2c52e2f2cf879136991f0ee69abc97a5c50d5e6716e8126db757)
(br 154
(k 8 13 0x4ecaf27a43a272729f031ae4793e57ccc879b68188f515aec1296588f544c65d2c57b6cb1a286dd754b9993d1b7598ad0c2969d8189b52847cf4875a95e13ecb568a28ed7308f719457d9b7595b89dd653d2c50336d8357103899b6588cf15edb1b638d4a21e09132276d2267195663e046d90389a96e631c69a754b0fe639c659c9f69a06871f6b107f4e89d52b6d12156a2bec1feae63a66e3113b0a8b0311e5555e31e9edbac8b51168f10e5394a58a74ab31daf390cb49dc65146588f27db22269d2ad4557c9d4b7d96f15e9ca742beb34523ec74ddb62c6e08ec44d6f4e94b53d569bdccb7a8a9cac28914f55adea296f9bd6606274a5c3c2adb32731daf2f)
(br 160
(k 8 15 0x1c73d21c6dccd2b0d7a2a122bcd75288fb38fb16d37ac8fb11f6724e81d650e23cfb35e9611f0335d6215a8f13b5515e5b936a56dce49c9ae2bdf6a58cb9e8fb5893922b336dd0c4b9b67d8fb4e5a248c4ece6aa40cdb52d5c478e29b87740d3d52d2a40d0e35c9358893266819268f1fdb71b16e4ee4e46d8e274c711a50e969babc5b95e58a5db652d1b05b3f8b74e92e57c9df62752731dae47c565f6a78cbb38fbaac9e072f)
(br 88
(k 7 10 0x24eab91ba191bb0cf493a1a4df02bcd14ab9573491bb68db1b65bcde8b3909dc6c87a9699d0d2f9ea8b7110326eaf1035aa66ab86457aae699c89bce5570ba38d6f2f9e84ecf51c9749bd94c52368b59)
(br 82
(k 7 11 0x1ae8186b95f619384bec3272ddb240e3246cb74be133d0d793a6e6c89ea56cb2de3286a134511b9ea26978c72864aabdf62868fb1db629c9b49e062968b31daf3912f84897d956d3c82dcbd222873313633cafa189131eb2d84ad97c9c3ee4e81d5e7a26cad2dc938d75bcbe8a2bd0315f430fe8193b6bc9c9b25623df62bdb66bade7359)
(k 8 14 0x16f2f296998adb68cb19697c9d6318e81d5eca266cb2bc60d5ebb191266583ca56cbb08d3ab9432dc62cbe1250c6289d46cbe1b451f626cb799a564ad822766595f2715e6c9eb33a18b751432d6f3311ea299e4edc663dae1fe0727978b716efb16f2b0fe8c8fb5bcbc71cceaf3d07f7192f4eccb24df649e061fdb63ece332c7dcec4ba8a99c0d56314d329e97e1481ddd2312e97aae9da0665904819039ea1a40ce3b2c2430a6c8e4c5be927424bab2d156a2773312efb0cb99b5c4ba76db5b83948c89c0ca286b3f91a5bbec266a72868f4eb6d5e15efb28646b6d5b39)))))))
(br 82
(br 86
(k 6 12 0x32c934ec458bf50c1ed8e39c7c8ca3d1231d022bd22db0e615e86989c66dc3ca1891ac9694491f3c8c708f44abe5211a93a6a892c672fb29a97a3623e7303)
(br 91
(k 7 13 0x8f56425ce3291e53923e23221b0877a68a6a830923f29464e281127b2ab2366829a8833d4774ec206b23d6829a886c2364792c4ba2128da4e812c4e21026cc6d335169a4ecd99cb8c4a890a72af4ed1f5887123eacd3502fb14d2ec38c9d0206a8123db2d7)
(k 8 13 0x5146b9438c881318912ac732edd44668238e5225d194d65e3eccf2bcd7a19c43ca7aa09191e4899a897434732e9410b5409132938d849089740ebe25c7dd2d33a187925c8b4d90323471ac252e8b595e4abca66b4d12e8189d1cc57c0c8b4489d6cce443c9bba90f388489c6ae1128d12e9b1126ccd69a4d487ccc2e8e327b0881916893667249d351af1923249c31cd6ea5d1b63347fa1889334e343d1a234d99ad3444a5284a33612862d51238e5240d4349e1235e327111938d124cc7538db2235633997a3c6cabe35e8617e814d9394a64e106b6a3449d0c7aa069b14e4ed7f273d9032243f8e338d0c8792e8d16244a6c84a8294c9d1f1b)))
(br 88
(br 86
(k 7 11 0xb74f54511f6516f4116f4d25eab90fa6d648d90f6369a90852e8b4d50e6a4c450e629ed949ed36d223c6797e33cd23bcec45bd6b27921e5b6d243c8faca244e9265163f29173498bf33e7628aa3adca733e3e23e0739)
(k 8 14 0x2d291a8f3b3d44dc0c1fd2e53a4c4a5b671846b6c77ab9398189d29d2657c57e068126633a06625392736d4698aa1b6c8798a93206348f212257d651240ce39ccd65e8f0e24f5452e931516ca46e8255c87a673d1af21a69750babacbc516eb5728b4d0922ea5eab90fa69a6b246c6ba66a28db24e3647d459788db6c4b96ae3ab9c43faae87a6636ce3a291f90d34c09eb6194823df66b9c69321f3b1b71f3c893252614b54793a5366eaf47d3b12a4dca1a3d5e46e76db26647e76d7276e39cadc4790f9a9591deae9d8a74989523eb72769725e9a945a189bab9262de3e8f6d847926af29c87a34ac86924d1f479395650653adc9b11e5392957a77431234a55e9dc9df626c47a66934ec5dc7dae57d2714eb08a6d666e55cd606c1))
(br 154
(k 8 13 0x23d12ad13956a74449224e8bf26225d12b513a55a459611eb55b8c711ea72ac4787d81ad44b94e55a4582750895a85f83c893615d481d354e9d232948714e956b5658fb0e69e90f90a9689d0c818bb44a534d1c644a332f568bb133719f64bd296ba741b2e33eeae97a86b55ba0448956688e3206ab079b0a9a9ca9c8fabd3a4bc44a751e1ae1e5029d5b9291c61255e1cda6891a6d1232915694523e8f38cd715a55c0d828d)
(k 8 15 0xb715f2be0671ab44e8c53456e659830d10f56922608ad15a9184891206c1ac92f565b3311822b6123edb227457b2c40adc57976ad0973d922abb06b244cdb09d6dcbc6dcced321099a8e91b2d3a23eaf5685ba75b26892b26cb760ce42bd6e8d91f4f54d5686da4e3eda6ad44847ab5823ec3ed5e25d6ac111e60a24ea2dcad039abcd356a2424ec0acb5948ccb2969347df66bb051a2d43dc6c0e6a74e9270e3615ab2c4e89711b65a3e7aa74e213acb1dcf5b0846d3365a3e9da6adc43c69dcc66d952636d967a94b36e3ead40ca46c8ab2d440d6b1b478256126c869366fa3a8d73669a9d15771ad56e2fca70e218efa3a8b7a6a744bad59636cb4d6447a07094655a0db65a7455dc6b51a67dab45b95ad1948cd1b64a5968da7423db66794e69916ad11e4e53ad92ae38a9a8d8af4251956a442b5f623cad81b451b41)))))
(br 91
(br 88
(br 113
(k 7 12 0x46c2d2909a6ae46e9a970939a52ecf0debb13534ab24cb042ae972ee7e0de36938ee0834bb3d422db691e446d45ce8ba1dec2a6aa412a5b2852f399da946094a4ecc15152193a1c2733b688794e529678931329fced829b)
(br 125
(k 6 12 0x48c5652a53e9aab93926357918652730d27293ca537a1941152868a9604cb290d28f41abc4d9ae4c4aca632957a4c9c95e1e4d39891b93a8420d315793766c7c9896a584a940a6e4e49cb5d3b3b)
(k 8 13 0x282a1939a7cec2791e932841ce7650b3c20c999d942d715e5091b9d8a156c5fcec8d95e5089b286776339894a370f2528d9fc9cc846695b4dd5e461161a52ef512ea512e9b4192929e50c6c50d5c4d9428fcfc2753622d2347abe8635c9b2846b939a2c7c8fd5c4dcee66db2724a43ba86369988fa0caf11ba0cce764ed2326e8db3e0e19f2b23ca189cd052395a6dee1bc479cc4aec68327246eaf2312a4a69e46d428fa7657d0c9ea3eaba77336daec3489f87a0e13a4cc998da84a98f693041c5a662ec79419333b6b8516733b0e63da774309d13a953bb6c55e570f28a3366f075781b24c909333b2570f06b57c1d0ed3)))
(br 76
(br 151
(k 7 12 0x50c9da941ce8699c9c5168699abc7a93b67c3c4789d53543063a6c6ce613f35ccd4357b5c1ccaf99c1c1ae669584f50c42abc364e71b6b849e668da56a52bdeeab18e424d73d50635c479826b9cc63a0ec65168632c1dca147ce6d718e6ba943b8733595aaf99b6ca2a3618f450e73b529414d4398736798ea51968793b8c20cd1529ae24d5efb)
(br 79
(k 4 7 0x38c579c6699f73d3dc95)
(br 70
(k 6 12 0x1aed326686a124cc47a8aaf196f59a8d323629cf54e95355236ab89b99cfc6ba3e82db212a08afb3a5456b0235e7260a121aed33ed0e4a8fb424f3590a9345ea43c854d8c14cd5ef7)
(br 160
(k 7 13 0x6bb4c659457dd644594a7a95e23f09638c5246a135ca1abcf53f92b4fc9dc6cd3a28731aeaf2846bc7c6995f3b998c52667d26c9ca8aa52bc99cec65bd6aedb0cf35d3b8d91b8a8d315ed74ee661cc9b18e5d21cfb1b2d793cf4439ae514fb579ea515593d4a5109271aeaf1aea9214d2951427a8a52669b9d828596a521c9b9388f26cab3ed5ef7)
(k 8 15 0x2bc5155e6b9eadb0429fbdcb6cf438e8a31d459c8afb39434e5ee49cd7302559c6d96a519257090a73ee4e4ae126bce67aa5145b39ee365394267b4d15e2061e93843e87274fd5d55e7a43e321f7354dc87c9e8a8a8db35caf4fc9ba3e735912a7b93b4ae7a1969fb6cf74ec9b35d273d66a3dd2735ca1a7b091eef5949394648795e4dcac36672abc9c639c735ac88f49c9b3d4d712a7b91b9ed341aed99ea8a86a1215671d163255cabc24d71c7459ca9471943278af424f595850e127ab6cf738eae69ca49fa2a38d3f424959a7454568627ae3246c743529ab94583895aaf091f72735d454de7359b29a44ee7a4f68a9c84ad339d9094e5ae7acf49caaf671967abde9a1a66b9eb3d28a93bde5221d27196d73d4698d343843b4cfb3c8cb7b91426dc625cf76590935da67d9a6b353)))))
(br 154
(k 8 14 0x2bcad1b64fa743ed5e6b9361c4d74e8c116443b64790d29393739509d4978ad27449d3ae32adea2672f1565393eb516aa10f64f8aa977333ee5e9d6b8ba8f6a0a74a14da047d9c62ec6daa49d176a17a93b272a13049da1c69afc43c35aee672f6b856d334790e7b8874ce5ea91961c46dce53a36d1e1b683ce5569ba84465b6c15789d344348ee57926c10ab27672a14da3446a32948599c86bc64abca4658cb569e50220d332870f35cab2ec235594be8a4f67e998699cb8db20f2a683f9e55b591c6d90cb7191e12b349b34549d8e1a5573950879302a2884978a1d153bb097436d653d93e6665ea094527d2fce87b27ca2cbd41b09c46b89f5067e93dd49991a4f93397d3432c9dafcd235c71d168294ce552a5)
(br 82
(br 80
(k 8 13 0x979e436e120f2bbb49b37521416ab41c879424e21855b4526e3c9696c871216133d28a6b8f72883b49cd72be2108a4f947422ed571fc98a4ec712fb1a6f4534ce4b29212d284cf50a4853117614a133d568c71ec63a8a69109b2a3463a7c6bd4c6d95f718e399cbe73590cf84899cf521b486bc845a5033d6c87da7c71a672fac8af1afa1212515646d9af7d1b6288d2acd150d9cd3446d2e398712b5762b6b2255071433890a1148da6b6e1238cf76c8e32544dbdc4ce8a9db6c55b5e7341)
(br 108
(k 7 12 0x50d332e6a1a66732c21a51e40a0c50eb24ce9b0f0854091ed70e699c1caba5ea2893a1449d0ab0a067a21d2f9c8871032f10256cf6824c49da62a1cf439a732fa693d2625367a49e5e6912731e7aa29e493a06b2e314d5650e12e4fd9ca6cc5439e8469bd379794513397a7b4128a3c90359838b0a05aebb1434cd3f9ea5e54cad29c8324e8f7b88350c8dccc43c8daeab)
(br 84
(k 8 14 0x19e8f348db4085b1ecabcbc9fba8692e96942cc47da324ecba38ce2b0d145793e2e93f1cc9fa3c41aea813884ece281b09692127f43d0b3d10a10a39d08e31c7690afb6a567f1ef57514d339083674e2429459c9574e4f64687121539234659eea60dbaba563ecbb2fcf6712ae7ad849f94f86943aa8d19ea147da6671ce65e3ece34fca44cce317edb3d969133b4cf435ce334ce6da2c6516daafb8eae1ee43e5f291c73995d3429ecb4ee362fe4e38e7e2771b4fed236c6bc7cfe25ee354caf47c71cee8a19633e76e319afb236dbab97347c465970713b55bdc9db8c5f8cba688fa2a7adb998399c53955d3b47d6b41)
(br 64
(k 8 14 0x2666798f0713e4a8399ec9f9eb8c988998868258d43979633d8772151adb10a20e1225d331488510a71c241ce9a49d0a568e2293d8710e2294251a196e34fca431c451ee9a5a52111e839c687c243991a3dca50a1ec4ed043dca4e25921ea2a7a55d454f4855d4ada08f7434b6cf521a68458d5212d24e94d909c417f31b48db30a42852b652262ad5d45155797d34a6c86b217e4ab8c07dbad04e25d50adb28a90a7b07849a44b98e25c9fba89f348451a49f3b8cb36cfb5d63e24361108afa9a31d33accc4ab87338c8a38ed284cf4acc844f98b36eca8fca50a234359299ea147710f98a4233e7b3b2531f569e4a1ada1c72743eca4cd3b55e8a1c4719aebaa149dab67b19)
(k 6 12 0x11e31d0caf9cd3312e8311f0f2668dc1c7ba369b12e63aac3993921d2e3b89cc9d0a10e9ea5c97a1676e32d229b592ca5231d291564196672fb)))))
(br 148
(k 8 14 0x1f78915f9d15e852367dd348f9273895942ab47d9d466a344b89747c47a15b61ce1e53d9a9388b24d1f6b86bd0c32db7570fb388fb5690b2f27a36e824fa5ed6945b2ce54d5791b38c2548dab6ca97b6cd77a8f5246d71ae535ea411aeaba8a87d7c6babc7d9ee38d7e831aeab95f3346aa4479264cc7dabccd49d0a1f6b5214ea2bcab1ee51536fb38c7da3ed746b045499a6b86d93a691f4274ad7b8736db3493a1c22d524696114e1c64287d353ad70f75694354d3a9b658ad1ae87aa4b50cd516be4198a9321e4da1285b28e32747d1a6cd1c6870cd7b9c6215b69bab87bb3469b5e3e50d2b26ca2a56ab12e56846afd52e31554e87b54b6c8db5dea81)
(br 160
(k 8 18 0x9d1b6cd11b4eb5c18e22afa1ce9adb41c9789b5f54d6d9c46ddb53a5d4bacbc439b73d1b62edae95508cb196d75a8bf31c9eb8d5b09332626d236c952564feda9d2d483ab613591ea21d424bd276293f4eb6435d6a628454e95b191962ed575142fccc7f6d8d3277332762848f9e97e23e5f1b13346e5f3f6b88db5c87938771746d9c4ad2766d9ef4d66aa45d99aac82edb671a74ad84a3221c49a0e7bb14719392c9029d6c8a2b6c65a764392a4ed7e50c8fccd1b97b5c2672f6b90f271764388f6d8db979eeaf03b97f5523d3f9c865d548f4fe9acd5493311b3891b428d72bcd34ce9b091aea926653dae28b915655e4dce434db6aca1c6b8a96d841d5f39aca548d91b4cdb6719f72f0e24297326e72f75089b3d5a28d)
(k 7 12 0x9d12a97aa49b1b2af1ee6b982267711ea8121e35e67a9625524ccaf6c871cceb331142548cd152e3142db989674bcdb5668b09266285364cccf36e12284d957c8455a62286da3ec9b35e8a8483ba0e7baa46ba84959aec134886a62af1a2cd2d2609b2d742712142d706950c246c982af2892351c9bcceb339)))))))
(br 109
(br 76
(br 96
(k 7 13 0x2669e8939aa84a90c56392e24556589531303ea8b354ccaccdd428990f9da6c63863a6f352ae89ca4d225cb124c34d0c32a6c8d10a8a9fc3dc66b209998cea3f927352af293e87511f3511f4d4884d51a4a8fb5d226b29634725e8aaf)
(k 8 15 0x14550c568aba2ce45591a8c87354cbc3f9ae4a5458981cd5f394d90746c579532f48ac42a6062a6662448d8d87d27e5b23447c652e3629143d4514ea2d0c43e6a71091ce69a1cd43a087325e6a8d0b68ca941f6664cc87cd453d353a4cc879aca74783593b3553541a2889d5ca1d153394aa41cd1a4cd36a15793f59d4353c35a865291f4cd4357d144b9365295f3b09d578914bc4d5acb038a3c899ca5e5583aa5eaf53816e8f394bc49879137093d885a087597a9c2fa5eab5287529c9aa72ab0a5257359c9435143fcf413e7335559a43f94e29f3957d041ccaf25e6b2f508a10d297861a2abc8f91f2249d3491950e5f1356b1c49a068d8fe13a47a7f414a6124d9654bc19653094eca2a5313548932729788f12e7da087d94c24638fb130853fa6d5626d62c5))
(br 82
(br 86
(k 7 12 0x15f1e42868a286bf3928a31d213c912224b1949592c67233ccb4689738d0c6389118e79ac93b2bc8b31c5d87163a84b19c9652c653350693c8699c88594a6c97a865963e43d1e1973520f412ca47d652250d0319)
(k 8 14 0x631031909cc649ca351248abc25d02215121a442a3522ab10a46439a35024651f44afca285b25c9d9489d398d716c409069108557ccd560b6831365149b8783591298aac9b999cc9c8e64e90294a5d7ea92322be6a1c4810bf3890a9c9a42da1e57b28a12a435afcf62845597ea9a0818512af2fd1a2bc9989755b2c54b3c408ea4c61ebf2868ca6ac797a3c48827512509ac5525ca0a42815d8978d68920450926a72ad8e464a2aa4a28fe892062048f4ba457e122a9113590970de8a3fa433958c1c558855f9315d850ce4658854e57f5f468216ca4e69a32e5217d3ba0afc6b93b9ca6251442afcbba0db45157f5f548c70a13faec4bac6871b))
(br 88
(k 8 15 0x29c5fbd49135c25c81a9cab548792a51a0e2afa18f711a23542af5d8911ea8d22671a1ea94d57e1c68faa5351eb4367903629572f6a2942d7079539291fd761cc8d5fbd45f8ee5854d81a46368f12a1ccab24c9b6b94e2ed2e22c9325c67a6ce235c9b24cbf25ca73d8b1afc39aec81942d729a8a9379e9439cb344d5763d67eabc4d1f0708f28a86a4dae1fc932ac39a3c978993125cab4895914daca529c9fcab9374f69a1942ba5652a9112a29570c6752351f3515214d4f29a3acf51e4a52b4357827d34448be45ce494a67574d46686d45d0c26a794e489ca6ae771ee23cbe7188f87a4c1a6621a5599e9319aa730326262945a19379aced36c11454b84b98c71a182252e25d9f4312e6797f357a88d23c90a8646a5e261653ccc5432b3352352229d154e529115143353ca5228672cf1434b93147b0536ad)
(br 148
(k 7 11 0x5954355c49a8b390af47cbc659261fd0b1b10f3d4f633cbb4990ead15e50ccd272a1abd5a8910a4d95a2fc9b5489b2b466a5ea94989b438cd1944dcad56c108f214952ad82751962ad3a1ec5fd954112f2f0ba5599a6b9ea4988f3d50b1b54834d52cd3d47b98e0f6cda18a765a6d5a81)
(k 8 14 0x23c625830d15a848c1424aba3643edf8917e8154cc4669078489141cad28a3cb06b215e6099a891e6d32128a196a9286da2bcad284c12893123660952cd42712196a130498d1d33acce432ca74e850e12bb29d4235c9d88b42afc2fd1f2f2765fc1c6b847a445b4cd5647d334ed315fb2d5226c8d9964d88f66aa4a1c655a1769d2b45785d4655a91212578858d8d73160e12b9cabd9656a842fd0a2fd1e2766bafe0e0e6af5689735c4ce8a4782d9cd3aaf65aa51b410349ea5597e894e82eaad5240c735085d97ea92860e15e83aa4398af97a0ea1478a12ac4895ecf2b21128f5794589aec9b9124c4ab48afd5a1765c55235cad4c497399c745034d14a2d855e2bd368f13651552516b33712e23d5e98aad8213929d96a10d22448d47a6e2bc892455624448ed4591e42aa253950b04eb35)))))
(br 76
(k 8 15 0x1031ee46a145291a971354be0638d2e8d8a97ba445489a9cca54b88c9139a9ac4b9357ba5e89d0d1f48ab44d89b53820f133dd36a147d5ac710aa2889a5f35505295492753b1481a4e564b6a52acc4c87a4ef53983ca2c89aadae0e23ccf481c4cf70e3530389ac793deca1c6a657232ac84f4ae52152ab9acbc1c67a40e5e50def4152832d1e52a96232a524e5e7bd0497d645165f3548ad455941699039e8ab2ca9b9eca2a34516729f206a50b626cd23d9454f90746d64359af291224a537a2d3626464a1ca4ad11a4665628537397b86f27cd73dd032b451557074a8714a4818a6c0e6aab24e5eaf25e2065591e738990328b074bd5e6b8af2b4819c72f46d222af390d79d9431b2268dc1d36b1)
(br 86
(k 8 15 0x24cf526c23cf697a44848733d454a44cd8184dc24cb91e9faa5c74124e55d1f23c71d0d1238caf5484be7e93a36e3136f718b4dc3d03290af83af240d2fb3a3e4793107f284d3392634d1c75919671ca466a7341a19454c423cd3391c7591c72917e4e5c741938336869891e810579ca85361844d9c62aeca5727c658e39ccbd419aa944c69a9c90326d761aca0cc51f658910d6d32ac7a8e6cb206bb2093b34cab2ec71a264db2cae236bf28a899ea4ed4a4daee0e2947326c48a3e47afc39922cb419354a450cdd5e8d26229547a189149eb250d4d1035c686a6a4238e6b7920e71d64f21a74d0a5accd481cf512948d3334a51c6ab8979da6e72b1)
(br 141
(k 7 13 0xa12ea35ec2314b5389033dd0aa919a3357662a34136bf314cd5486595653afc54aecc546d34a199650d1ea28a1dd485287619e8d923450885959a5a19c8bf1764d98b46db45e57743a68cb26c718d73351e8391a4ddb47b90a2fd1f2719743a0a94538d738848a044d9bc9c9226bd1cf629493d5c9c89752a851eb109b0e35494e52d5d0a1b5262aca50e2b53159729)
(br 71
(k 7 10 0x48bdcbf18a4d9223acd48d1c7290d60aeea40cab12e3aafcae2d506a50e6898b52a466a35352a655906a519aa5ac6062948d50d351064d5573f15955ab72731dc72f156588b148ce34598e4d491ac57707)
(k 8 13 0xbda87312322c327bcd142d8ba38953429094aec33d12e7b897718e73912f4c545ba85b4f5214295551487c86c238e7359206226b571891227431ea90cbc48d8490ce5562452f1528d2e238eee97a968b352622ad39b690f4d8bba190d34448f1657aa4a13151a4bc81aace39ad3440e5e5f9ee2466a0d72f28a49d56f70ab81afd4a142f71a254afd1b4121e25d022bd1215c732949b2ecab21eaf5488b4e425cae41a056a62ca42a49192644923549a2ab9c85dafc9515e4aa36822d45aa84a90935a922509d45794554a366a16c579cc5d8469ac8151d566399c4989d9cc8ca05762ed8e710c74d8c7a1a154a2429caac55d14e31764586b285367112b578af699164d4815d9ed6307)))))))))
(br 103
(br 148
(br 123
(k 8 15 0x2879509ea53d432e27590cb2bf2a7aab252cecccc9c5192a44d6255c89d0d5a9c91346e9b4515e548a34a8cb2345ba0451a364485740af6ba7d14649e3649d964ed4549da243c669af1baea2ca199a26d7a32d1217b1b588ad28d57548cb2332b68851d5c9daf486cad164ac528d75ec6c65c4cfb4f0fa1f5022049232c65cbc93c6c32e3632e86554b397e24e220489d0c49e7695cbc57adc6bc6ec256ad4958ab136a52d4d11ae524fe5a8d751aa44d89b4796e51ac6368cd0450ca9cbd96918f5516564ee1e2be1a2cd2b54c3daa76128a54ce426c8f569974d1264d89b5195365d0e260d2d714559c9c35cd2a292b3ea6ca08d7969279ea9a55e8a95a963699)
(br 135
(br 166
(k 7 12 0x2ae28e3ead1a6bd2f655cae26db6262ad2debe1a65e91aad2dd5ea913769a244d88fab4cb408d332d12c316235d458d8af1ae52a048965a2c5694a2966ba0457a355214b1b5891b32d12a7179c094a34ca51a763618a919781295ae2bc71ab47f2349b34c65a5eb7848cbac869c4d2b56e8a99)
(br 151
(k 7 14 0x84ad4d12252e1c48927c93126b5344b5a9d52cb27a628b329d1931552a312665adc2a6ca49e7a28da253a1465945b396698ab4abab2a48611aea924eace34a5e64b08cb9f8c5a5c26ca30c2d55293accd79e8a924e5ba9559aa8db24e54a965a166a92346badcc549e8a99)
(k 8 16 0x1245197ba9b6c84b4cb2899acc8c68909ce989248a9388772c6c22f59d3125e9242963e5e9267114b6151909344589a39d312492429e9c49dd856e1a628f1330eba96acb1f2ee24e7b31568a322ca717e26e7a3e91653aa489276d14293d18b4b147599464992f130b351cc789a6c8fa7ac30ee22c9734b5c2dcd79ea9689a95331b11f35cb729eca4f54bbb8a3618c3468349092d502449a224e24a295da59354fece5549f30c61967899e9c4408a34d95e852b62d66259a3ead2ce57509a58a3ac9552ccd79ea66ae22ca73448908b24cd24684fd526296a5d4094968913891264f85d408b5688a5449c457ab4ae94e689091a29b409128528e1cc851e4dba59355143fd1e2629d4699b582baa48914a8d0a92b612ac8fa1c54a8113d4fe1228cfa55d4aaca66c2cb)))
(br 141
(k 8 14 0x9ea8b4b19a63c4dcee7b7b0819ed742caa5a589dace7b49127c79554c54316e63bd8a4a634b33521639270b593aa54317b5f458c395d3c4ec9d907162c4da2249dac6be1a4abd2cb14c9270d253d62cda4d1c9e93b4c5366694117b3d52cfc29e695399dadd5f464c2a7f275292766cbc4b98f93a8e2d4852771f1434eefa2653b40ad74f1465ea7747698c516ba9c9c4bd1daf13113b489e9ae5bab8cda288f44cd73f84b9fc499470944d7a23c38d04a794faaa5aa29f447a2d4a28c514b623d4623cfea92541bd5289ab42dca923e123e94e45a950219a810d7554fa5694ebd0bb3e91653a951235d411aea714e23d4a8b588731fc4792b3e966a9256a791faea8a47eaac512e116cb51b5c51e8a63c4c0fea28ce8216e33a9884a8aa99784bd5c59d147f34a9532db)
(k 8 13 0x34cc7484a69a25ad0c8c8af84a42a692748686b72969fb2c5b94b4ca433904dac5a66b88d23cd12c4a95693549ca3b6c57b5c3148f638aabd4a3d656a38d1f519732771fa2b4d3228d27159a99ae8f94ba3a9f390996ba8ea7d859615d25b4f51d1f69a64698992bc69953394b66e18ef512ebd132afa38c31474b36e3ead28ecba692751d4f2d461a8c969469ca6451532db24e4e532d7a1863a6454e4ee315e93b5e5f13))))
(br 151
(br 154
(br 76
(k 8 14 0x2450f0bd87a06a321e9cb1cb690352922b514a518ada5655ce51563d3c87b4440d4b4b489ce54643d2d489134bbd431d39344b589840e268ca2aab1c6c74de9eaf167a9a6e6396f455c623d530feab81b0c3455e52ca95289752559618710a3ccaa4d916a4698b592d739898cb41cdb8fd1454d2341e3252e1e8f93f30d6b89b5c15eab839956b84faae463dccb30e965854523c23d976b1067b122a7a0e32e46ab8190f56cab52dc727)
(k 8 17 0x28cc5226b891340aa438aea9ca8435db244d525888f48975544879135473b592eaa4aa243eb3892480859649d1e43d4713b0843f12a9102d9464e244c91568b790781a731322681cc4589934e627451036c90faca7327b59032ecab4c4b0883b2cb32eea640d57275170e24f031571324640e26e3a7ad48c91f47907569190a39ca844392752aa4fa41d1947d6b411452d6a32b2a4ab61e20443a8a55a8ca2a72ad2b28fa3e0623dc6c303a962af49e0e32e1e1971322b4f2274549dc6d11c628b4352d9632cb5a8cb795a3e32c40a8c47c551f818c7294af19671c9e0ea7))
(br 88
(k 8 13 0x23f6931223d719896553e7aa910f20f3db297b490911c553411034796f5916bb2903aca833929221f2750d5a2ae62a4f034789cb154351b0c4794628dea49d0e286a325c81aa54a20c711ecb728d5ed122a3349129493b8c6695293c0e36152a1c0e3e0c3a1952a30e6b7286ad878e31eaa32ae0ea71ae5b9275796a6643228c691ae5ad646b91357d167210e61a5c71ad4f235c3f9a443d1552157272a515152a6cb436e2a8f92791d052299)
(br 166
(k 8 14 0x47845408ff511b6b721e278cb36d0fab8292acb32bd22a911e3faa2a191b7b9398391371b4448d391fea22970f38e86c30735ba9c8d91228b512dd4a2ec8fc1d0f56883aec5ddb5512dd422fcb335c5bb6c9cc1c525670f548a5544c535c56c3ce3619030812b58684c3c48939819ae879c71b5390d51452ab33923f073dce368a3490a3640ea24c55f5451a20e87a04a15b850a72a4c6c81a0e87d4d614dd5223cd914334ab291146816190f1531b53af42a2ab81863c1e124256d57cf714a152a506554af45fa361235d4edb152e38d9071522355f5468b038f88da842361253aa481b461b4108dced45273136888fa948fbd48fa1b45236d7a0891a1e7f23489b15861af1b55c89cb481d142de368fa2739a78c32b455aa27f089a3d7a5791b59aa446e46a3ab2245b68d0e6838b9a6e51c6c91b2cdb87ade1299)
(br 160
(k 8 16 0xa55a51910a5e83eb5ccd468b30e66110a959f54aa908f54a92296123e94e9117a4e54a624852b51aa11464ad3f5996326f3b5154a1cdae9921a918d98f9152c71b2ae59a36be2fcaa96148f16cb11f6708f515965d8cd55d3e4e2bc8710aa3acc3e8db336c628ce243a0428ce22bd3b4288f9ca9439a4e9d91e21caf49ec2bd2d6578b34ed4a2ae4e9954891aad45a88cb16666a3d1f4368703152167195297a32d0232c86a346ba4ebd2468ca94fa46d1913b5491b8ca9493af56a32c81235a235c8dc8c50dae939ea55e7b19454a19af0d4cbdc938a32ec81d851e2b58b0b593bd5566394b31c54a76a5c9e8a9bc1c4ca1a123272724ed6d1535fa2871988b35264ea53349ca924cb0e3646438ac643c9e0e49c93a7f8d0f593ad493d5c939669bb1e46e3)
(br 172
(k 8 14 0x9e9239cd44899211a339b6965516a28d10d41cba4295a484c33f91b430a132e1e48d21838d12d5eeb7272989134e521aa8e3284b723e1a4249cad67a4868b272964bada44909167273deca9ec645d8a189a1e818c744d032329c9f69e13d569470f1470361903364892854e119c4a04912324908198dd561207395aaf447a2a32d0e9ba864552343c87a2a874dea238c8497b9ca2b6321e44e067b9c6b31965998671a1c818e3d2903b1903439fe4e43cf70e3598e343c9c9d8e393cf45abd49d96656c54aba4e1cdea8a8e48a92e7a90e9b9fe321c656aab15127426ca8ac64839ef395151a24f07212598b36dc3c8c95e93bdd6e514871467ba26b34dd8a99)
(br 94
(k 8 15 0x4e49ca331335c3dd672710fa89515865a5248cdae7a2331349d3b1c76b9ca62b5127c390f4c527b5a9c1cc9ec6d378788f236997196111b1b2629eade8dac28f81b0c40c98a3c81a98db21f491b62cd6f3d8d8c4c6c81b090f41d8f0930ab492ba8927456aa9e90338e6252c93bde934f10fb296112bb590347a662a5864228447a648198e20f614dc83aaf67c38a1127a9a8ea5a66d7659c8c353c8da0f094e44c912f5a491949cb7236a90b35291b4791b40d392a527b58e324f1ba7a64818a8c9ed63d53bc38cba7ad449dc659e1e81b0c819ea21f2752a9e7a2a33d52449c8da4f6b24f4f528e3b6ce521aadf496a7a538f52369ecec87cc56a15354cc55111bb2d261243c8912d4f61e81a65861eb3152498d548dcf69f71)
(k 8 14 0x13128b2b0919687fa8a922a67243d2d49e322c32d43519a7a64878cb5c471a66a25845ba3299969195b49155c93dad4f9e8baa04d95a5499891b30631edb0740c8da076b9cad424f1b718812d244902ad0e6938fe998788d2732781b0c18c31c6d079391a46d6e1970f41e32a727638d234667a465610fe8ca665a20e63e2493a328fa667286b449f8b7123198d8871035121b311318d98f3d5161e55c9ea455f2a7511224c4a747933278193b18f4918f3916f3d5160f09)))))))
(br 154
(br 109
(k 7 13 0x57224751528d20e8aa1e8f8a92328d2c6ba8b15389a5640c96c1d398c883c4e2a4ee3e31d5919683a4455cec87b5c56bd45965635e3f45ae858c4c5490f65903a1913296731922658aa7232a71510fa2a6e63c7ef29911e4ee0e9ba562a70338e461eb0748e42286ad32c27d22638c54ae8a991f62620e89d149cb1e3f4f0af4560641e3ea720e489035155241e2a4e54355e4641e3f41)
(k 8 16 0xb51d422deaac922b111e8d112464892a6a9c4974c49534651238cb1549c449cd7a98a922d3e24562246837516aa0ab4698ab639c69b8b7314ae4692731427b1ce34dd3e2456240c55c9e822b240f032717a81d7481d2c5ad46a69908fc0ea6718af24eab12281a975383b2cac98e505c6a995316a5495ee3658e35bd5c132f58385bc3c689ea6ba625b95af741ea62bd5628cad2acbb5654f4c58e4548a95af741e6e2bdc743051936992b62681a0e3dd0744c26e0f6f4793f132a9a824f9630713228ebaa0bdc83c0d561055927e839d4bd2945ed4c9fa7cc30a183c9d8e34d3b2f2aea83271274c9633f71ce48395338c8ba795d18e31f129f15a9b9c6b13229c939898916bd4d3254c47aa70738da247d0f38d874d))
(br 145
(br 88
(k 8 14 0xaca72ab0cd5d9571b29e34672a09c449d164e56a2d6826885d13662dd448d34a49e49385b244de2456a68aa496952891035ace6368f25a43c7952496a92892a68630c91164619e4459079daa481942898d9131871b9ca8c4d887d0c98d5c7bd36b238c125177516a5d17643d1668d369246c87d9483d0468d355224f419cadcac91ba48d34e5861a4c356451ce68268ab45aa2a969579c90f4548dcb4abce48d8a9a090f9e92755e73a9349571ee8d9c739272bd1ef410feabd3436915ab8af3f9a42bcabc9e9238e7241b689ba8cb51e5ea53471ce6b224f0712d50686ad1aeaa89b9e9655365a8ac6d2299)
(br 160
(br 113
(k 7 10 0x66ab51956416cb556aa49396e2dc65aa4e216ea9a68a19c95aa50c356927565395090210f272733b54af45b8e24269a46d092a55a8d23620f27a58af53db655d4b4553946c8d9593fc9d0e4e4f515e7ac9d2a99)
(k 8 15 0x4cb5ccd139b1cdcb1d5caaada9dcfc2dd42488cb1ae7f196a1d5d5232d334f2ce23c52afe4e2a7730b514a56afe4e11a8f264a36bd3c659276bcfc2b4cb35e9eadd1e3617f7356c69955479af4f29e5495393955a8b2eae53c65b5cb7af669aa357a69192ab532ae73032ba6256daa96d2aebb26c5a94aa36b8a59555f92a8b9395724ebf52ca5abb3d9d94f29a5f8a151c245fc9c4c90326cbb938bd16a872cebf84dbd1e58d4d55423d6aabbd45f8b551b5c122bf256ab27a986d9fc429022bd32234a952a8c8191b49d7e57a44205464aad5561470912a55c9c93ce66e2f44ca8caf49d8f0726e0feab939895ed6d3342f51e42868acd332704daa51e51cc49b9333b8d8c713298ada9dc6c5da629da8e8610a63c6c9da8c9da4e999c9394544da629dc6d6ef7))
(br 166
(k 8 16 0x54c54883e0c71d5c91b28ad2a53e4e6a70920635ea655e1241d174f21a436ca4faa6d121e4db0c8691b908b723ead292436373f0b77195641e373b15b3714246cd33f946abce61243440d754f20e5bc251611b4890f40ab58643471c8483ab33968a344de767aaba0931b31c8da6e8d27c46e729bd4e123646bd4c8da2d09a790f32ca346d86bd27e9b90327d4f34487b0e7a44c89d6471bd5091b25698a38cd7424ae3d55d424bce24d22ad1b468c74f909a99862d0bcc4cd730eda44dea44eb2236a12b6124918e46d1a5b463c253e44ea631ce361df6722264f9876f1ef5329e61c6e5a43c28e7e95b2d4346e1a99)
(br 172
(k 7 12 0x43d2713ba4a329ec1cb2a1b57121ba9213450a56d0c8196ab58abab7651475584ce4a99374653d838a4dd4852b6ae13e8aa63751b285242ada19072d489b1ce313e6595a8936672bd27e21e7badeae4dd190d2a993f3d8390715b3d0c744cf7bc8e359c550da193734431d55838c71d4aba94ad2d5c681c24cba4e719377ba076b18e50cc39b9435edb66b89f7b863c4dc631c7934493a3e0e81d767299)
(br 94
(k 8 14 0x732329128427e729ea245aa13b915a4e53d4488daa49ca24d910e8441c54dbd1e2de6e71884c1cb76395d1b28ca934f152a5c24c38d9a43dc9cc1c81dbd1e41ca3913839ef3927293a9f436389384abace49fcf5c61ee71ce41cdee71d0c9cc1e6e2a73d16b30e7b492d7391b628e7253cc39ec66369911b9893d6191a81286133438a943aaa422864fdac8dd3c8db0e7a0dbaec6c7bc65212d73da48639a4d911b84ad69eaaaaea2484aa47ba121c76b5744a9e9135e55d3491b4690338d861ef131ef2723709a9869b1ce34fa66737d08f4de0e41eae424a7cc48d13d6ba6353262c38d896d7498ad54f30e8771)
(k 7 12 0x15338d0f2765be5a244b59ec1c43cb798a335729630c892a489e64d95e65a98931664d94667b4313f29719a4828d3256de65a29e6dd5d6d246622441ae9948dacb530e7b1b1124f8d76192768913b58a32ad03236e3344a184844ad454c24c315671b4712306abc24c33491330c49cc3c3b448391bc1913ccada49eaf791ee95dac27aae95c253339))))))
(k 8 19 0x1ccabde446ed68b10fc1aae4890795c24286368fa9c4354648aaf4f236624e33491b5551a46d43a99575847313f51e9298a7a538a713349b59312633dae92d52531a7c6c8db8c8da8737b284f555c493dbb93d526cb1b146e3133372369094f9cd4efabd23e8382454656c6d1f41d4e28d2d4ad1f4c90747c83dc4bd45ac451672959792f31b96a3e0d78ddac4c6368fd75161ae4c56f9ba7f1b27283c7d4e1e53d4e448cc48dc4c8dc349fc7c7191696c869e28a2baa646adc5eb4d311a6a2c7d2184d344e486d750953e5643e4253e63592568c85e853dcd8b18b7f9f8a1314a9a7c245b962cd2aea1966284812c546d716eb4aae4b5224e4a94668a2cc4b5527d51a963629c51b5c51b3435c9a9f893b5aaa911162652251a94b49ae52945a5c1e3f41)))))
(br 97
(br 145
(br 107
(k 8 14 0xbd47a5e5fd1c6297fa1d5d370a35b8a362a32a1d3c8f93513551d4cacb06ae434a7d4c9ab069a27a991a7a3d4cac962528996095951cde722c4bd2fc9b9675fe8eaba3c5897a26682a6d3e370326e136a8d1d3727b2711b4d9137f479394f90355ebe132506da628a35bc6c8dd3459e37431318d98e9bd5e9e46c93aaebb97bec49d8213f2734d3234d3713246653571332f51c4c4555316729ab9290e6b7296c1a68a5ccc939791531c4dd4e8614fae8e67f4ce370f)
(br 99
(k 8 14 0x60a6b4d0a54dd0c4c95b5b9291b34f8d84cdbd5f9c857a65292f6872728257eae295292f68657e7215a9b2de9b47226568995b89960a373717a1278da3cad529591ed2b46d4b4ccbca78b7ab8b7226bda195f08f4ca9672564949c65dd249c8a571899adabc4daf66e236a52af414a451af68e2a34d226a0a6a9494b398fbec46e9ea18b729e772f456abe6e1269914a9695e8f07f4ca0c55e6ea7a5677978b73ec56a4e77a384aab49ab044d54a4ad1915e7f3b89941cbe3eeb14626a75176bd21e2f5194a55a51a36a5448a54888da3e6123e751c69d087ab4c23a9124e9c4898c18f91f26b13979fc89a868dc64a4a6d3226d1f4b502db0a0ab69a23e728d9431334d879292b2ad096ab6874d0fe9395da38998fce626d3)
(br 91
(k 8 13 0x1155344548f4cce44cd0ca6aae4555efb22a485762b51557a66e32ae524aba96ca2fd5734e9aa0c6c264fe4ed5e9c8bf8d87f2bd4fa195709ad7cef7b15e526bea7d9cb31029f7d894a04c12c44392a58a65d727242ab9215d95553e6622a99938b1081b89d458d7c4ea1c40d3423ca38a93984a65d668ccb282273672ce9ae31624cb6e3642458d7c5beb284d3446d6240a1c8da65f72f13a4e5471f11655d4d32e5629a8112ab15f94f13343478948734be92acac426e12ac94d94a04a4886b2d2ba68b9b2d2b9794f8da65b62574d256536866b14da7a3ea1a3da70f)
(br 79
(k 7 12 0x23481a8c75b04ad1c668a26991292b489a65f64be07270bd55e069ca6e3ac43b2cad28e5ebf13221d3a86865d2d39948c12a7471dc4e547a689d9a97a8713297cde060999cb4e26534a3a5b2f2df397dc7c4e9c694903b589d38d2959d4725252d32ada68e31c6ad28e8611a4ca3d2960871d1d2721e5f0f)
(br 95
(k 8 12 0x14b5751c0a555c0ed6275039cc9c2350ea3c7c359560ec777589babc9d6d86b1dc870d7270cea7d5c579b655cde061d6a52ac43a75972f1c68792f6d90351d571a70f2ca7592971c9c17a7f5bd5b8188b6dcdd1e295971b127a4a128c94d46d4a53471cbd1b469274a494a6f4d24f2f207395892f1d6879ac1d71b9ba1e1548d97a3c9c93a94c7d1249d1f2831b206464e72f08dab909a39414a66f4d40ab4ab91ba390321b471de3e29a33d1c772663bc0e5e53466cbd3944c2575197a369cc0e6ea3)
(br 87
(k 8 15 0x3ec89a1c50e964e6267dca440e8e53462ce50e9d18aa1c344a4c1a687dd7c4cd44c534e72a1cdc5d9514cdb675a062649d09e44db659a3eae22675d5c89d9c819d6ab11922a8d4788d4cb8c38d1a62c34ee4e4a898b033ac8cb8e8e11b4b0ee95977573ec4a95a4c91e4e956eb08f46c0d0e4844ca56eb0734c95ae3272db0a52828da89519a98b039bcbca3895d0c50ccf570c1a6a5e8713146d1dc62c53510e7194786d353a1835713260d36530f115a58955da761c48d458996592156947425191824cdbd5f9c85dd9c479154c9dcadace5e13c94996569328b11e4cace862b45e899b393c44eae4a6722ad0d979dc97a72b37d8a5a868b879672b5a64e48693a5993550596a7cbe0727)
(k 6 10 0x2309e699669340c4d8db46d4a4d54626d5a40c4db8c69c6c719a72933d5c89a9e22c949c48d719678195346da7470969d681b06ae5649e9a6bda18eb97c9c44d361b6c1a696797a3687)))))))
(br 154
(k 8 18 0x4be42fb159979338cc0c81933207474ed2b1aea389d5bdad961d471a648911e35c4ca7695a5c26e9e23ed74b94b049ba5626f2d2bd6223caf60adeae29611ead448bd60ca4a48a54ccb44488932eba4ba972ba69632dea8963b88d7c4a6435d33b7a065152e4de974928f192e2af9034ce9a38cc75e8b70d7a912e5bdd43cabea54cd665f0f16160897a684bb054d35c5688f9cb1e8e28f4d31e9e18ec19b8e30bf4b9764dd5e8f097aca729d15ec797c4c1ce9228e722744e81cd5a95a3345294f510f0429cc79c8a293a5ad8f39a6a8640e5f7318ebd18ed7206515f6a34c81cd4a4e89d97a644ca525153a275494a69a2649d97857bae86ad0a59c93797a86a310f4eb2d1235c4c9974d2068ccbc63a27434892931c94a7c30c3c2658e99c4c9bc0d831f)
(br 151
(br 76
(k 7 11 0x1132064f94f1f14e8fb1c81a2a878838f8af43c63c7ce35118e388ff43047ce6262c53727c81a9e3e1631b6b90987a3429c8352d378d89d27e3e5361ec50978998b59c99b5e364a63e35ca3a5e1f1923e18f5f20d370fe978d84ba5a692de1fd2ecb2be1eb7)
(k 8 15 0x57d094ec389d48cd640cb3d94e43cb7aba961243eb34d13a46e12aca334114312ea1d344b8aa715287d23e7111b5b9fd433153a43d1956ca43f88f5395a4a4c743d46bd07f3e88f46957564792f69a232952b652c111957cc69d8ea21eadac9191f7439484ec6d0344d0f236318ea18ea53fd7c43cfe4e51b511f743a687308aa35192267147abc47ab4478fe8fa067da9d7a8908f46cadafa76ac95123f4329284a369a46cad1ae56cec23e134da081fd1ea52bc46a32ad28d7a9121e8d982484a69e42fe9a5ece443d39242891e51e43cd76095b5f46823c9794a721e44bd943992f29506931b3ec4ea72949f71f12e4de5a57c3d6e1dcb714e40c5e9a40fe9a7948a3c8d96e87a8d8a4851f44e86b1))
(br 148
(k 8 15 0x14344c2fc25d32c54644bd0e374f1435fc47a934f8d89cd0d198983f862a5e9e5fc6daf4716e52e8e12e528b75891271146c12b45b93b388ad4588f52a66362dc9313a4481ca56b751d32cb1194cb06c215a5165a57adc2b5962b57a9b34cc5a68af15a304adbda6c51b1453d5ad325a5785b13b4e95acb4b5026089b25d32b7abc3c1832bd6f575361e4b5f61a6a1ab6273714e4c9964e58223c47ab49909956d34589854cce5a651451ce42652ba6aaf0f1164ace69c84ed344e9c4ad40982184519cd394cc6d6e22c1dca72de36aba9a29e729962853ab452a24c128aa5aba995ae3213ec119f2054e5c55f638a7d7d6f1b29e56c4e871f)
(k 7 11 0x3ed570991bcbf8dd3c89829ebea7c6d6e236ad5fcdc4ad961a6b12f6362dcbd26359ab862c6c408d7529625ec844ccb45bcae9b0f0bf0a7516cab114ebd146568a34cd0636524992d299adc5396e4cb4c56d44c5a691b2dc4eb4c51b15510e7652f44ed06723049f236a7116b72be871f)))))
(br 154
(br 76
(br 143
(k 7 12 0x20e97b5c2bd8232c8995ec120eb739d14758893068a44ea68f15a5b8b7398f547cdc5b8eb44d8a51ca7b5ca544d969d0f7a1aae3ad45a68eb3d475d14a59cca47d81a55b65093b5a667b13b4127d2f75843db4cfd3dae3ec56bacd72529ca968a4e5431479ca87651829f287534be26c7)
(br 138
(k 6 10 0x49a1e97b14bd20e97b1c6596d2acbd5ac5ed760e28ecb28f2f5782d926ab2b45693397abd8f130cb7b84fa6e0e3ad6f3b)
(br 140
(k 7 13 0x6b8eb22d4c899ec81a3487a7c6b8d789a0635d0344ca291f0fb5b2c3d57a6098a17b0344d236b96e4ad2344d8f430bcd4c9f6967e3ada5a58bd2caebae8c50d3651ec54a7e5a065aa6266b8c59d94b791828718f37a2c1c57a8a23d1318a9b2960e27ea29cc349eaa289752a3c5baadae314bce0489db54526689a958f392d69b843ede54ccc63d2f4a3ad6d17af518e5f57aa59c91329c9bd3e5b2f)
(k 8 12 0xf64ed36cb1964dd6f5715f4d2aea520e5b8abadcad7583d1d68b4d8cb55d5e32cc752cb45b8cb578cb52cac4b982638fb529d62b254ccca597354dadaf2f1ae38eae978c14e52f8188f16e55b5ca7cee0f231826592b4b8cb4f92f25a5ea3c9690f4fd8a9f8384bb2c81b044b94f608e35ecbd5e1614793394b0497a8a4bc9f23666cb2729794583b15ae4b496a864b6737720e16f96cfd479c84bcb687652729490f96d4c5595e9f1739ca9e18b6f15f3999cbd8f13))))
(br 82
(k 7 15 0xc4a5ebd1234eb2c839965da2c43d9628d7afb20e28d458c8bf8fd045791e2530f5b947330ba21ebd2ec6399611d5b4f458af22c8f97a65a3c63976a308cb1cbd5797647ca632d16ad998552b4ab07356b1cbd7d8cb20e7dc8463c7d4e891aeb114d9994e13afb22c8193a47a9d9622c41d167da3d7a11639a24791439994f1963a443491fa48972ec43a92c73c845a66ad44899c4c99c7c45a6653c8672a1)
(br 88
(k 7 13 0xa32b46095f2d1832b26e3061e83c8c3061e3d60f211ae2b68a3d51e23d3b1f20f1323e3dd074e5495662b41272919458fa2a28ad78992951421ed760a3ca32b457adcdf331ae2b32f4795a4556efb17e518ab957b5a670f25239c7d824851547c478bb8988f7ad3d418384d3d4839ea9b2bd6e8b08f8a8bf4a63ea7)
(br 70
(k 8 15 0x89c648ca9a3ad7a3a8e25f9131e5490a2acc64712335b3ed3c6b959248f238cab34a2c585458c9459c90fa490335d0facccc156248f34d116c12b6b24cd0f1831f18315a48a351460cdcab8ca445788386bd6e9e7d11e5195733608f50e7333ed5a1a4ab2ecbf4ea245e9c644d564e8fb23ce32743ee24421f54508f8fa3291a26ad28a2fe265d2f247e9e47d134597999b04a293387a274db889b8bfa68b4bd21c7daac72107609f46bbec47d828b2725698333349034651f48c8fabc479465b87321d5aeb11556cc682a91ae53d3b838251f68f15e9d4de3e23cd741e262a4891835987899b04ad1645d95a8920e89ce642a1)
(br 58
(k 6 10 0x3f9a54914729464628b3304c511669a4851cbc1cb0447b16323ca449795e538af0c627ce28b15e7d60a243e8c129cb24ce923c8c144890abc60c4e72a1)
(k 8 14 0x5591325c5927697c66b243e927d0c5379f61fcfb4d9414b847c1ccb21ec145844e86abb0487a267ab2cbb88fa98f6a0c1c35cf54792f2f3e8a30f6ba8ba35d1635cde7da3c5191e4dcdce2a91961fc839a497a3f41479419b8a915a99a826f1467d0f6a0a2e324dc8fd048fd3d333ee9243c569a4124fa45c66b29120e0d28f38d37878d78f8304ada79f699c8487966b24b692116539ae9dc8447d1699c4e72a1122304cb3e9f65391929cfbb2889ab4c1136cb0ab608f56595a57a98ad4e41f6b28ced44d95e653487aad68b29d333ecf632c89ab490aae23e662bccb3ed3cfb29e5e8921e15b0f5153326f4309b458932de9e8fd5d395488b27499ab51229ea99f4c0a7244cfb3d43dcc4e232c8795c87d4c7b3eaa43e9136591f56a257b29))))))
(br 148
(br 76
(br 96
(k 7 11 0x236d74ec8fbac9cc4c558f74d81fe36d75b9656291b47c8dcf52d18f5dc08c4d748dd9487aaf55ca9a412f5746c4d91bc0916ca2f49b23686bad13a98eb434a7cb55597849952eb44cf67d13d8c93989d64115438c91b46457c4caec7f1e46cabc3c57c7d1647eb745)
(br 98
(k 7 13 0xb714f1f25f0f25e1a52f87822d56690d2196a91e6ca28e5aaa9f4a0a87458db5c35c31e5e6bc6c8da5f0fb2829e3e95947a7c6eba4cd4716ea7c7d0faa97d10f5b93e696748f943a7d968b092127d84fb2e1e9b12f4b98e4bd3f13)
(k 8 16 0xaba5f0f0731fcd28f8a7518694584747d434ec6c43cd2424979788dade8651487e04798c93621e3dabcab21e1a4ab84a264d97420d6e4792e0e68b1ed5ea52127b94e850abd84f538cd61ef6b26cfe539f5523dcab2aea0aa64f91b4e65eb712b27e1e16655cbe368fa26a92668da27434e8549370f2271f56b2c8f88f23e8d9a52f5b9361f70946d1f44e86236611e6322bc57d0c3b9093ad1e3eadd3a26d192bca1c4d5ac7034c4d5a2731f59857a130f28a57c7d6ed32ae978f74be3225eb73ac3fa76a50c78c87d0d28b5b841d3d414ce86d78d8eb15e3ddeb4f2369ccee3e12f2f47c47cd2a9a5ec735e260b78da26d716e9cc7d0f21e1fd1f5ba872f07f8da262de1f3d17b3da8235d1fa991350c479ae8f9f687ade5f4d2369c8412147d5bd7612bd)))
(br 68
(k 7 12 0x29422d625eb044eb2c2147d23d4a58c6c2f51e4b94e17a8f32cc16b8bb14a65abc52aca46e9ad738863c6ca332c5eb04ff430fb5890f5e9132f6f62be8615f0f659469b0cb7a865d4c7b4bcfa43d2f8485746c43d7a1857e8f28d4a47c60cbc6b94f1b28d621fcab2fc7b23e47e5e2f4bb8da3ca32b502a910a538cd2bd5a51b4c1af1b43e9e1eb1b538d74bd6b25ea79e88dab68a1af1b586bb19)
(br 64
(br 86
(k 5 8 0x43c8d9a6a19363913622dea529c47b9ea4da26a91ee89936184999e54b19)
(br 101
(k 7 15 0x832ac3fa9ca313387a4689a6c22c9750c9ba69094649b4287d38a94c509b4ad8a5e45f934c51c67d1362fe13554f52d136426f22de74ba1ee5f87d6bc6c4fc3d13b087d13eb71163fafc89b14e20e709294f54283f97e1fdaf1b16e3d93f0f48c45c4ca7c7e9aa92ba9e90f1378909aa9316c24bc5b937893145f9064d94ea9a687350c7f26cc52a50a1f64292e39adc35d6ea90a645afce29d)
(k 8 18 0x3dd7b43464c52128faa42630f4857a0eecd5165a7a93f3de3e232f743cfb47e5e3ac41953848fa48d170f183a79ef1fab92f3ed2b2332317a9dc7e86b712a1068faa4a52c51625e7725ef50e71f4e92b2fce34b84592ebd0998faf544d314257a969262fe3ea90713791653ac45e9522a69a38a951e2fc7b8bf4baa44ba943ba745e9d62dd4a6ba9cf623e2dd1ea512a62a743c93a4598a424a53d51ea913b52a9d0b1b21e9690929e3e1366bc3c43c7eae3ad1f212a94665e1768338ca7464d30fa6b9a666976a98d8f71eec718e53c7e86a3)))
(br 88
(k 7 14 0x2543ca6c4a906b71064da8c3d51f32889aa4c550c51a6eae43d7a8f136ad1ee35e37411ee55d3991a3635e261fc6ba4c951ee2a61e8f37ccc6296e8990f0d2b74d887a6c9528c4d97a8f21e8fadd5e52bec2ddee16f4d29e34d6e56d5c39c6e1e0eec12b4a319ab78fa2c7b8f7146d78d83a8eb1e506a311b314bda79ea8f2b63ea7)
(br 84
(br 82
(k 7 12 0x17b0f46487c7c174b0a9e7dd94959f6999ec57a7e1e20c89afd194ae3ecb21e43d336585fc3c5fc4d1947d1f2f23ea30851ed2f5f85eafd1e4b8978d75e9774f3e8d71ed1625eb735c21cc2bfa088cd4c5bcbca2d06671b)
(k 8 15 0x4bc18cab21e365065e8f1ec1f56e3d8ab4fb2c8d8bf3d91f2372d1c7554f56e23c9322c9b17f5517f3d65909116b71562570926e8a2fc9baab2f3a5d11fab8b72835518b654f54309f18b4f87947898d78fd5d962fcb7979331fc6b9f42ea2c8724c5f9ee367117e29f1b2127dc7d6e4fd1f65ce45f84e9563dafcb73de3627e5e2ad968529e13e49d3eae978479f53310e8b8d8d74dd2f8989f3ec24e9e8b8fb048da1ea091f7d91327e66ad0999ad96418af2373122699bd509478a3b2cad4d909184f72267f4b91b08dd4d174f3ec8d88ba7a66f511635e37313890f11e97abaa690f9ec250a28d611c75721f2f0aba794ea0c6c89ac2ab94f425138dd748da2654d2f44d1f7a8cb4be635510fa795e9da2646d13c0cb4fabd))
(k 6 10 0x2fc9727cb7314a7d0c54e662dcfa45a6c89ab49787d3d9334f88f13f3315e8b429d44d89b0d3594289b2275d226499464b9134dcb454e8643eb298d54fabd))))))
(br 151
(br 160
(br 76
(k 7 10 0x13f39adcf51455ba948aa3291a3eaf21a0e6a98d832d3b1b5bb5c5851e455c60e6b7294eb1664bb5e36232af2cc6129cb19baf486a324e45188353a46360855bc6d07848f709123dee9741c84addd6c525a48ca7c6e121267723656a3c83758bec6d431c452c65ae46e8ac7)
(br 88
(k 6 9 0x2374922b591d657ce4839078fa46334d78daa44ee9246d529cab235c8daa4df332468fbec3367247c6bc6d52a7)
(k 8 14 0xa76b9bc7d3ec2ecbf29c8d9564567635e9ab74e8ab29c8da8d7a46c8dcecab10abd57d5150d4b0920e869512f647592ca6288fdd53d5295b1915a27459a9ac52b51a0d34942446d3d55a771952862c2483d65492ca56c657a910bb0fec7236b78487d10aa1d24638858dc2441ea246ebe5588dade77395294d2be32e773929b494acb890755c8c669093ad6e1ddaf1b4691f21225e731b5ea845f9ae46d37af8eb1af1b48c83c269a28c8395b1517f1f4667610a6297f1508f6b88f4ad6e5fc6cb2a7719558bf214839975f0c69b8e391a374d20e32cbf8da333b20e41e468c8d71ae3eadcbf8daad1a41c8dd94b0a373d534479338db5c35e362de6eeb17e6bcc44551e56abd7a17f0341c4e907a2a6f1f16e23e1235c5bafe6623cd73ec6c5191b9ec654aa9)))
(br 172
(k 8 14 0x3055e6b8af89bed332474f14266c242b5f63e8fbafaa210983d7ca6a73513f8fb27b0921286a1ea15b8b9c1cfb4352321313a18a74f632a5286628cd5b8c555c91bee9e44c89a1e6f16efb998f74351553ac420eab249074290fa687f23caf2951223cb729447a8d02485395091540d4e4ed0311e6b98f132a70f99875d5513243231ef19a79314f5f6bd18e1828d256c59c881a667dce53d9184cd6f3d878919aeb7314c78687a9d76b17b0911a6396f338a96f43c75a9f4b18e4255e75c54f508a54f125295a60cf63299)
(br 166
(br 132
(k 7 11 0xbf2ec4888141ca33fd445beae53942b723e4894f430bf3d816afd2213abf336aea90895782754254b5d6e11e52a248394ea1236a95d88f2742695e42aa57e8d14623d6ea191a17617cfe8123542113528e6579fc8d4491b54457d0c8d48832e248da1e2f71b2ad5398a048d94f98dc552bd1ae25d5e29c0e69db694eabb2d6e2a447e3646d1f494e57a2f5432dd8e99)
(k 8 13 0x23458b34a2a5b1f4850d2e25867a1227927a890b75897a6f236a7b481630d4f6dad73ac2656e62cecf5a491b2e689d14f5684e8a94dcaf48da261c6cd3791f53ac46b913759ea44cb752913a2a6673331ae277214351216ed72433b2df31a48b1112bdb48d713357c4c8994b3b183312da4cd1672fb08fa491f4b55247e725250d48466ce51a5a5494e57a07940a07691132266f58ce45b8eb62d26660fea511acd24498a72d70897ba0f212929cc7d0d5384698b492db397d90d34a96d24899ae5289baf5eaa2ce5334f))
(br 94
(k 8 15 0x1510b7add51486eb4913238c48a1299a8c548d863a1f512a64cc6440adc8193b8da1ea9848a4ddc84d8c9c902589336d4ee664654e2fc849aeb72d67ba0f1944d23a79f73d27a29f6d9cd54a892398975a487ad4484cc62a1aea929cfb1d689a7699968a7cc4a8a64a8a6389276a7a6369526aa524a52274f112a7226fb1ae53d4a455ea999edc489a7a1a4f50fea59c9138c88f4644790a4495316ec74c8b750ce4c4951baa73311425d485dc961b881fd6f1b23cc74cd2446d0f54a8628d692c70f5b891266333d8485f4648cb5c8cced310b36b94a83a0709538990d36925b192333d2d2a8a974915264e1229e0731a794f52487cf48fcc5f765)
(k 7 13 0x98aecc732c2a475b88c728abb0bb5b98e6318e75af8bb21abf9d9994ac9155c2425e12a78d75b89692ea5d3c5792e9cc258e9918e5b903869438f87ba4632a715643d6efb2da19b4927aa93793d52454cce9e286a49532d19b3d7d82eaa54e28ac125ac54c8d716e5f98a16f3bb5a9c9da264e4b798bec23e53da65a5c67a55cfb206a798d3ecab1)))))
(br 157
(br 160
(k 8 13 0x30e538832c56e53eaf1b139959318aa4617b5f53e36f70b78aa4632cbf0ca5a49ceb54bb097f3f1529f8cb3797f4f8d840d154f8cb5cab8cd1af4f57c6b94abf8dcdc9c969a18a7aa4c5146b79f8bb3aca5af839a72a92dcc55f91b96a564b45ba7cbf918a32449c8bf5495b458cc1c162a7c49692d3895b88114a55712a94285558a5ea9c4ea9e6b94ab74c85fa9cb7568a92fc5a5458d9eeb7152ada685996e5fc6ca89534d6591b16f452745f9325e8bf5293a5568aa91ae8d9325297aa10d7296364e8f7a2ac6722948c96ea312251951bea74266e635d47450c52fe7e5a69753838a327cb49393dd46b713941eaab58815d94aa72be871f)
(br 172
(k 7 10 0x1212431321b2b1f698a578920e4553eb2a6616ec12b63227487d9465a0e87a355395a6483a6e455c641d6117e83b8f124dd394c6ca44d0fa9af44295a9c91927286a37123ed13213234653e48d31b290f44d19a9a949c93956891a6cc550d828390f1ae7aa8b214556eb1)
(br 166
(k 8 14 0xa2b0489267490922b42b503793c8bf26e87d3c5fa9c71ccd533104921f7754e921e6d3212667d8d2b4d7bd08a16b553288a11f6cd3d71339050c7d6e46e0f0920e7d94e47d71242812629ceb441e122054e7de251a43d2347c5b9768b23ea73eeca28491102794e45fa2498a66a94f8bb1ee8fb2cbfa9a948d9f69994e47e1226f310a94c6373920f094693925a4926244a1281586ca25b4f4fcbf485132370f47ea6bd20ea792d12f0987a3e10469bd545272a2c35094693944d2b4b4a2c7ea627b231339cc7d2d4fa644d91b2c8d3524f24491b5489b236cd9c91b2731f23e9091b96a734f0c198a5a9cd75160d747eda35d8ac12b48f8a94092a45ade6626ea1b04ad23eb77d834e72a1c7c459398fadc4e63ead19a8fc1d4e47c1ae2db691fa2ce48d90fc4a732d4f532b1)
(br 94
(k 8 16 0x1212ba236609a67aaaddc069a7a1e5fcf5495555d8dac271e242fe7a90a72b114f2fe7aae91baad4c98aaa53d194249ec1c9ed0cb4d5caa91b61bb832f3d5569e84aba53d5dbb91b1b25ae35871229f0750d625745bb5cf725b0f22761237071ee8fd0c35e5b57a9dc44ae0e7b8e60df4f4fcae8b7aa848a1cb3a4a631f2129ea630f09224612a794ebf8d9072d22a6631b5850258447e629eda48394ea8a7b192337921e53a9eb0a8683d266e50d232569badd072fdc765)
(k 7 12 0xf74894647e8a87b2c8f90d2ce1e264fb29dae46d9ab714646d57a794ebb14547d6e5160e47d4ebf2262a46bccc8fa2ca726636484a79331b02d2a6622656996a42a2b06ae4b54f29e0e1f6d723691bdd0747e8650ca9237315246bcf487a3e2dd574e6ba43ca923f314f549a7a2c6b9a646d8a990b7aba724de86fb20e5fa1a2de2a50d0719b398fa9ecab1)))))
(br 160
(k 8 16 0xaf5645b8b783c242dd0e5b69a40d573928656a448385bc6c9cc1d0e46c45a1451ce55646c5dc1ccba6aa4839075690716eeb236a6c248395aa6d3d3154835e37752b431e134d20e41daf3950af441e122bc87534ab2f6724248dc65224b44796e4257f1b2af07146425565ece48491b4ed3552a517ab889546d074397e5d95610b07d88a120ea5ba91b18e2ed7a4ec1c5bcfe9a41c43a1417f1b438d755e24718cb2fe36236d783dd4838d7c4af2286d7122abc1e134d20ead54846d4a62dd4ad8c957287752b6b2811394fd8e0fe8fadc9f0fe8f839077a8c720eb73d4afa78a513657af4c50c54cd479baddd62bcb715e659ac2dd0a5192254b149f907638b78da1a7f1561cd0746d395ba75ae992368385bc6d0754ab235cbd9c88db5d32b1)
(br 172
(k 7 12 0x424aecf49fa1aa89339085eb04ad98d5c8387ba9719435154f5323ddf635e9f430a184a6628d3f3ed33528fb588d3173a3b1cd73066b8af84a0e35e075d226fb1af334cce48490d4c886a653e27f6f4dce34351a27c99a128dd690929486a671227e45d3c87cccfb27a86a65634d)
(br 166
(k 8 13 0x1fca921e1430f5ba7e2849d9c883b1e87091395b9364fe86fb18e4e6a62b465a72a94fccc5491b84849b29314e54927e9cc26a6bd10235d0d4848ba788daa4d2a42a9d2539998b77d85fb5ca30a2275522fd02b71762dd42a1c1e128d21e46e92868f79691f9c88daa44dd825691b5ba0f4926379262bc90fa4a2e9e46cada9eb1ada5b7a258ea7492bea495265e9eb6de48dce66647cb7182792248fce5f6b10d7b68af2dccb7a8d754d4a31246e934f9e8a98ab89a44f51aea59688da44a58685bccc86d0c6987b54c9f63ce61299)
(k 8 14 0x4e4aed24aba72574fb4ceee7b2a2426728d2a246e925e6735316faba3653e8635d571af1b1c74318ea1a37773d91550d1a3d4a4931a7c6c7aa6f07226a7a1343a9dc454d1320ef55b6729687a9d627b3989a648d9077a883ce6268b4c6ba46c8397b57f42a108f4fd8e992aea1d449c8899fd248dcc61227a98c6c98d5c83a7a98a3343a79f7652265245f91faf95620ec74cce5318489eadb1b55c65a7a98d0e9e18f39273437d93d2127b2aa4c637532a77d0c246d19a7828ec74cce531849f7655ea942a48b266362db4f8391f53e86485492bb3913d4b5524f53241e93715e91b0699ca5a4f539aea6446e7a50e622f6934f1aea1beecab1))))))))))))),
    (br 88
(br 94
(br 148
(k 6 9 0x4f62e93c74525698e917ac9811b68bae55956d3473a9a48e2a49e3a29d4612f1756d0c6095a2e6165661f2f286919812bef52e62e43e3b1b)
(br 68
(k 8 11 0x71c5d2322a97a3c43ab4898c34dbcca9a469788d48d2fb888ba6c56a36b246cad9abd4698af14cad0c68f4b8db45ae425d2742d820ba972bc9f7989b3d85da2c7313693a169747831a1697569a423ce62788bd6535938db0d28f4b8c113685a3cf33a847c9c92c543cd5618d1e8da5cba42c4bab457bccda9108b3cd1b3d90720e2ed2f46eea4920e50e3697d351e2ed5157c95c2d5922a93a1646d258226c8f27cb95e4e31d)
(br 164
(k 6 10 0x13d6bc2c93cbd3b20f2324687d646b97249cb98388f3ce1e3ce374d1ce91848d1ed730c41e9a92ae6160928f4dcb98aa37411461bd1e28cf228d7221ea321693a3e9a0ea91234939e4b69a5831d)
(br 52
(k 7 11 0x26e479c447a467512e8108bcd51dbc9e4a09078e840c5eda456be45da611e26d5b173ad2d9a92d2df1d30e1645d0b1877d216db22e85dae87691254795a45c3dc1c93ab699bcc26e2eadbc8e322e8f22aad9889723d435905d2b47b1868f4b95e23d16b9)
(k 8 13 0x38d549da2e9a907aaa2b615e44791a40e04798938588b8b90b2045b6d117bc91326b17b0d6423c4988f46d362e46e473106dc3e5e22eaf1469f11f489029779897081a5a2a4ba8c4893e919ec26d5e459c60e8d8d71246b984712044190e915686f0de5515641d16579421cd22751464592e8122a5998628d1626d5e7147ae44f61642e7642e5e918d711f315a46b98a698dba190793a46b9a688f24b791ce989eb6912e73ae66a17638c1cf30a32488723ce2a69836909228e9a28ce2b98e8f7182798e356c5c6b8e3a597693c1c49dc70f052479255cc56b279)))))
(br 109
(br 96
(k 8 12 0x859c53119b412af1d08f488773a88f2164d4b5021d4ad1c696de454e2b3134d6424d3b4b95539a96276a5c74ceaa74db49151ee9339c99a972d22b3bac9e445eaa1767a22e676d2913369a4bcaf55d3b8e8f722eaf216e722ea6d5c87a2b3baca248584d90f44dac9d9e49b9568f8e91d1ae93c369a194cd3148da0d24c2a4a98ada45eb20f2b58e92f23f17a696d474ad2368339053a690f44eaa5f4f34bc53e9260d41aae54d243c4d8774b97bb9abc62a4ea1cecc19173da832d12f49d1224cf3498e8d29e445d27579ce9da2489de493d26b329)
(k 8 16 0x1cf514cca892f49ec31d11e45e4a56cd48ba4a56d045b951bd8e62be462de9f4d11e2ded2690da42e9a2a68d2064a2176149483d357234d6491a3aa0859a6d244ed174dd3f8aab6436664742de2f4d9e9178fce4a191f216e725d461468f06f3891747946971fd3642d1f1ec37a3cad53a241fc69ac8a9c1cad4bd12a488f9c90b495072b4a19293fa6aa35c88f43c41a8c93a6643529519fd6ed7040a857222d1f5287f20ea323ead539172dc87a8d5e5452745cb72cd2e2dd3ed30a124d1f3d89b25d6e1c4498d7868938a92f4a61f731af8920e1e5296b93648a5d46c51360de9b25e834b89cc5c9743c57a1f2f1174b91757c951e4ed1f1ce97c350b1270f518a71270f28d5ac3))
(br 133
(br 96
(k 7 12 0x30c61c951527696a821bcc3a68d73c8499af4da4db49392d89849ca55312e39ce6196b85524d2d61d6439912478834b92627e262049323d864ed2d276291b2969c48929a35d13494d9a4348d738c96d6435ea671d3512cd08f1c64b6f359349611c759534f238c71d64939874d449531af411af4da4a447b933b488fab887da67645d295665a1ae934b42dc9722536489a6931d)
(br 86
(k 8 14 0x34aec336ae35db28f8d34ce766e65a1ef3b277334946ba3f551af2db8843a4c8fae2b0c5c83cb4559b29dd0e6a55c8bb651f4b4d393ea7cee82b91a634db22c25d1874d236e214f4ee2e96a86b99a9e44cc83a45721b5074ccd241ce334d1317671c9c36b5db2204245722ec9734a4c5d9aed9ab8a9b5d421aeb954cab38e765346d12e7ba0c669af071af3396d64618bb1a6832835f4ce9a3dd3ba1899a3f551072d97ca425da60d2d75d8d338d9a1dcaca7693a9c97b5d8689)
(br 81
(k 6 13 0x10ebb2cce3344c534c25d265ba5e1ced9a1d3c73855d0ec62de9e39c719ce59ac95910e41d2ebb38d12cd1ee34d422ed0f96c743dd1f5b9cf3b1cf130ef97a3e12e47cb497a4e1ec3)
(k 8 16 0xc31532adce7f176871754962e4fcb925b172ccab22ebb34cba22e8124ca5388f69717645da69f11f61a9c275765586cae42e52ecd13f272e92710d4bb351d0934bb4c4bcbb4992f2874f4b8734f936d7388d314b4bb5cf70717625b0f29d8614eb913a4393663d176baee0e0499a5596baec4ba1e93b0e4a21ec31c7271060c697618329a56d49d595db5c2edae61d3e5e8f0d72676f4e8cda99c62871d4d46b8d74794d4e9c7693c8499fc93a763bd9a43d1f6191747da6972ea83a669d1ee96a3e49a2d7230c6b9e43c92a52942690d32952e45ae44b93b1a74d868cda98d730c699ceb9b0a042edae24d868f38eb249d3312e73a3a9991f62d34a7a77432772f948a6a2cbb17b53d7225c9d52b4c71b1449da61a576d71276989543447a757653d1f4bb0e92b7))))
(br 97
(br 145
(k 6 10 0x949ae4a6268a94355e2ec1127a1a9a8a857d354355e2eb713b8aab42268697a261cf3955e2aa30a7cf52956dae4e53d4a56f1b)
(br 142
(k 7 12 0x4ec172f54b61e9729cb591749eb252abc4b9af1b12e9688ba5cb57a93722e4b94b29578e34a4a72949b3b91b1022cca4b91c6879e526b710f57a5a2524bc5c94c3d275b8894b47724e3638c3dca55197a3c4d8e3506b243d2d25e5bcee524bc8aaa30f12ed707757c9e922bd419cb045792b7789bd7d3b6b86311f3d4a61e1268dca65ea3)
(br 139
(k 8 13 0xb953453e842df1556ce32e89b154531ed03592c29c8d9a6ab22be52a50973dc6cad8bb4087b29c91529592528fa945d9de930ef5da3e71cd65e27315364e3097aca048f957b089771cd457a4e4a0665a8542267a5d2be25e6a810e694a941ce1e53a4e368f0b0d5c94a4d3b7793b6b91f23e913354ead2aaa1915afa82a695fd0937454e3156718e46ca5250d618aa06b22548d26c8aa3694d0d26c12be2ee625ec5d53e82a6a6a47d35276a6a6b693c91511ee3ac93d47d1b176e32767247d7257c4b98b2d47c53cb5478714eabe52b7)
(k 7 11 0x12eacca48f276a311e49d824a53b51c544a5471311e26b1f978774f6824d4afade531b12d879518f844c3d159d90f9791f2f65a9130f434b49729cc4e9a23e4b6d68122a93adc87a96522bd5112d536525bd4ba8c3c49e529dc5449e1e57c4eb24a45f529524b993a771546e82f3))))
(br 121
(br 96
(k 6 10 0x24e73a9c49d1244d27419c6ab22a0d3599490d0d2536b3297790f49dc6af129938b9abe3a54d277a95a564a9bd52a15f2725b174daec3bd224dacc46dea38d5e4cc9e9a471ce493ca536b7)
(k 8 14 0x71abc93acc9ea525ad17a08f545eb2204b0d645cc5517939231378bd666245e26bb0f521c9705d8ba3e9f3bd7627ce3146acb9d564a445ae44ba948da1e9b21e86a1d6e43d66d113321b515c8919c6af2ed1254d2f4ee72545491315cad2711de24e89a48af5cd845da2e14b0745d2f49d5e4556f398e95148c4cef7690e3bda47490b95792545d1b4751349d768907f5c4ab9e9072ccb78fa6647d07adce69a115aa95a49e4aa6ae4a6d245d95e46d6f39a09432df271de54d275d8755b9671511777a8645d155bd6c579278accca6a1a5350d5c91524eaf44d46b2cd17253541b191510f5ca929cd366225c99abcb70e70f4567641d4122e8aca64e286b49e4a8ae45cd24388afb090fa6ca4ab91757915af93e97ce63a13b5c91db0aa71525e54e2b5b4cc2570d225729b907a9d448ba7693ca6b2d3))
(br 115
(k 8 13 0x91b34a893e4d92f4bb5c9ca1a9b93a21d72af11b5596645d07106d720ed15c883a5eaf0af99a7aab1339aa8297a9d9a8f25e4eda256549a889c9a35918ab9948a6ccd1f4f60e2929cd05351a33b4a62a4e5234bc99d05298dadc50d51aca462bcaba08accec1d6929cd04b0ca62a23c94aec31a9c20eb22450249aae2e20c9729a94abc94a76ab2ce2648c55a2729273418db046ba669e94d564d929aa7ccd1f9794d918a6a3e99ae5372ae8216ef719aa0a775112f5cca61a4e45dcf5331af2310e99cbc608d96bd045cca6362a28fa66b9334914a46bc8ca1cee2641d392733b48cb4a73354a62aa3)
(k 8 13 0xadd4c60a87371769ec6c60b8c9d9ae52a6a53d4355e3a34d351831db49e47b915b08f7a99433166e1369771d647b9264f4f7a9ac26051f9b87ba4e363044ba769b718d73353b39106688d327335273418a8298ef49b16b606f24cd13169e4fa5c9d7193929f411c74d8fae44193d5646992f1d3d52625cb792e833165a23a294b9aaa7b391de34eaa9e953add34689822c8d212b8f3d49235d1e26d3a3dc9d5cd0cb98d39694f506aaa6cbd5e1ea5cd3e3f29)))))))
(br 104
(br 70
(k 7 12 0x4da6a2749b49aec41cef5d996ab126ad2cc27e2e45d767183653e4bc5cef15b0f9484e95b178fb0c47d2951929608c32b29a92729253335590d59b9c779667394d18eef1468693a9f18e8ba3d86245612e66c98677d3494844d36b291926c120ead55c2ca894d1d69221b419c91d3c851b0ca4a6c8e8f58ba1e9523ead1463fa9652b7)
(br 82
(k 7 11 0x1415bcf74f455a0f331971f13e658975c95a32d5647d66f3136a6941bc8f3ad94d9e83592a4bd46891969d24e5239c9ac5e3ec329a2e62e0f691907177badc599ce43c42a4e9f21e4aa3d8641c8b0e751a0e7333447a0f27558614f493ca4f70b945959429d43aa525c9fd6f0b)
(br 58
(k 7 11 0x26c7a9a6599ce9f22e738c785aac2249f6091e8db0c718af2362bc93391a4794a88710edcab22ed15a0ce54238c9b21d6ab723e699663bd26126af2cdce24c8913eb92744555e956190b46d5622a22cfab9216608d28a9172171d5669a43cf59ea548b90eb55bca43d5765984baecb3499ce46c83bcc48c2d560b32ad3a48bcc59c6d8622c79252b529a9ca856f35)
(k 8 11 0x24c49936b70e755a24739e626c9312e25d26b74284fd0d1b10af33eae4624fab50af12f57e74e213eb72bd0a0b72492fbed153dc489b0af30d6f1746c79c4e9a950af2e45ca6d6e4ed562169b25436a4d86ad0b228c8f16e935c8f239c9f07228e5230eb2b94485cb0c3bd5985aac449c69f15e61a4d2242c5790e2bd2642c38bcd3e3cd5729126799873918642d56894a85da4c6596673a7c498bb7992718f332ee16ab10b5c8f25084b652acc5c4dc2ce322e934aadcd31d))))
(br 80
(br 94
(br 68
(k 7 14 0x2b2cb06b838d397a3c73a26f31af1b1a642d1d659e638c31ee6c48d6cb11783a5e8f3ceb20c6a51967d23446afaa6d24469e7592888ede4839e75908f5d87993517891774d4092483a3636c799a64e24c7d1ae2ae277124669858bb217230be42c734792edb4d84fa6ceb46b04469a64d8c52349b7393511f2726e1626d137988f12f132169b6dc944b8489a4a510e52de61621d1aad)
(k 8 13 0x1ee4d0739a907bc9d4398737193b8591d0f34d8835bc5d0b5dcf4474f3ba8b79295b1520e359174cd76718e35e4ea16e491ce98b042ee2ead4962b591e64567642e46294488a540924ad0d3259a873176519e6498e81d5eb35312134c54f49260c744767a62d36d210e60a4a26de4719d49a91e49dc7150e64564ac5ac9e43148adf428ef33540979146c5b8915ac8972a37120f5922a8dd0469ba8c51a5411ad1b055acd849211ec0ade5448ed8697710735188f45a0469146bad04e21d53338d1f0f231c8125e0e51a36c516f51a68970c4859cc9da2ea0bdc79a7e4ab9372476b236efaa0851534a6d0559b9887a347dc48610c30b0fb153584dcf43db16365f48d91b7192d4954d858f35dcf448e82acc54d217789312c122b592b262d34f25348ad641869a92d057349))
(br 82
(k 7 12 0x2ed0b1b112282719eb2c669363366b07107a69139a88baeeb63645ccd63e11ed311b5dc7441d77359e8cb46d0d99bcc8b8cb7b9793ce6645e3e0a79cc5e7ab7065c5ef21c4ea32d124d67a99941113bca7b358fb6c154815c96a738c7558bb11ed3798b52ecb30e642aad962e465aae5e58463972216f26129a388c7429d43ccf56e31cd908a6ca8a96d6448a7a31cbb449b3355055b0b)
(br 70
(k 8 12 0x44d232049311327e72f31824491ba485dc7d339c90742d33acb9c8badc21d8a2bc39d65122bd3b4c69222f1f4ce72db0cb2dd0a42cb7a68bb454d21ce390876d9448ad6424964799a6923dd3318e799375bc548a95b6db167232c8ab0457bcc5d9830b07360a72db44c742eeb26c89b23a8aa3e2ec75454c5acc5d6e2dc4f96f39798695248bce5b74116e2de2a624a9c94ad2c989176315cf590af2aef22beb325216ad448cb4551f13adb176f322e2b62ab79c8cb15e5db9db335)
(br 64
(k 8 14 0x3ad6e8530b4d0e2692b69ea16739e6315b6314923ccdba684dadcbb429e45d8aba6a243156e31dce798b716f791b62dec369388f363485b1475a68e71367b94edb10746d8aab42ae42756e568658d75ba15252b4569a6b21d48e91d6da14315ce545b679c9442883b6d8a2171b4d5c89b3cc2ecc7928bb42b9db3411a66593e32c38a4a9327dce23c51c946bab42771232cbb92b9c3497265bcd5618a315367921693a2a38a9a92ae56f35)
(k 8 13 0x22f3912b7521638d2a39134558c722ec11b463a556f15126304952d56e35cf2216c1334951764a924859b77db489b216b736e933d1566d86daac9f60a9a891a62e52620e41e469f17662a4dce4f51515e69bcc63885738b93c97634c8747c2c9398a698e38d97927a9dce58e4e51e4e49cd649cd0573175b8b72169ea2a6922485949564b2315128518a315ce79ce55631d751734d2163987b4b90ba589f93b0418e792271242c5c852bcb16b228a1493ae2349c48b8a325eabd658b396d8acadc62b9cdb18a2ed726cd845bad2ac9b34d18e31d415c9b2711e6296b96d9561a4b95bc9428dce45d5634cc55b88bb1cc56dce66a75)))))
(br 96
(br 70
(br 148
(k 8 14 0x2d6c33ad131e70d22e4b8e73d92745f32a0d542dd862255e45d371521e44c89ec541c2913be8f35262a30cf38684997a4e56f1724e89bcc61a26e7aa8411c48922b4118650d374924e1c917c18f330e8355ca9a4618c344ec2454a7a3689b9c1bc935787f5b94155c5eaa2c2c31def3869f453d131de8b9cec3b08899c86188989b9c254ab27dce5b8afd0d2f5ec5eaa49c4e5ce61c4d0f143b091330d1317a6d64639368d85bb0c9b19618f434bd7a5babe2e42cf38795928cb30f6ab127d78f6f3306c3286acaaabcaf627450b739e9a564cb208acb9c939ce9db0d1230d3917a9c8a420f0439cade269a9c8f7a89c4a197a879362f53e5191755a273a25e65b0e1a22ec310f57bcc8badcc7943ac90bd7a2a95b9c738a7a6f17ce9174be9abdb08c7216ab0d2b70937397aaf21e1256ec311b5e9e661a6e931d)
(k 8 14 0x1513dc79987451a4cd1613c90f39d135915e39c47e2eaf61b6479a361b2c385d243ce268da2f3919120f79a2861d16e245d31a690b3654d3c805033892faa6891b6430efb79a29a47d4490b4ed4da48a1c55131eee722a83c8d2f1135d8aaa25797b9c630d311873f2a65bcee2b17acaf4628bec555bb092f20ef339cbda88e3a69310a3228a3314fa7921e2f4e7b088998673abc859cea33ea26b21c647dcd1b1ce628e3314bb10e244795e4f9448598b591371ce5ddb62a6921638e2a629e4858e71eebd21a5593621c491522a7dac8af34a269268473b14638e74789b1f479a2557159cc746d8932ece33de2e30e162bc8b8c761de5b226f1547c2dd59475238a9b2c31598a98adb23e8a9b2f39c8f72ec2bc958e9d44da3a4d24636f12ac93b3cf0aaa8db30eea2bd755549398779268f3474ea690c761b669341))
(br 148
(br 94
(k 8 15 0x32c2250b2269b2defb4d0b75f6c242e5a45d2722e93ea6aa7d2d66269ab480fab7a7937a9aa22f6b736d6ba1e344f86bd2d37a788957e744d86f36c8ba4d125a94f4bd2740d36c22dc89093d6d673889336d1389137695c41c479429277351249d6b619e8a1e753d1134d23644e3450cb7c6937ced86931d091a3b4322f4d4d873a5f5528689a1f4d9384b6c2bcc5d6f5918635d3f29f132fa5ace7aa99d39ef317a186918685a2432a069a97a3745)
(br 64
(k 8 13 0x2ec19572449e62277d18b59b08a329d26e708f3c91d2252a25a751debb29d3e18f0b49c3f92e93a54938ee9f5a8739fcef23f0b5192d1266905b455655a45d3b4db0c7391f448ca47cc520c775a8d739d3b4b52e215364550b50c7f26d464ed5924f4556b6c5d93649cef44c6b28d8645d27798eb1f489bcc89a2f4329f2f2bf1b738e76daac8794f4be9643d0a5d92e14f30ec31523b1b7384f90a4bb0c4992eb911d8ba6e87a6e5a0879cf1d4b53d85d852f21ef39d94d2e63eb7)
(br 58
(k 8 15 0x24c89292449a4226c3798892d6c3592166196e978c3a1a36b9272aca82565695473a4ac379261bc93738c59689f6bc479eca7ca8fa8915e2dc4494eafca8afd8a1444824d12316e72a1c6fab5b0836cc344d84f32c253c3c628e75bc6e931d16e27cf216eb916e4f926c30e234abd0a246739276da7c73b0ca1a4c7384cd5e73bce4eab4483ed652b1515e4a94f12679126b55c8af30c5c8d3b12d51222444ae4a18f24a97753d13950e24a91250d1f5cec73a2dc931ce61a14899b629d868922e5b986b5b08b749cd710a4496a4ab0d1b10a2dcef61c3e934d2165a90f50444ad63b3d)
(k 8 13 0xb52fa214952d6b22bc9b7986ba8cf31364d52479215b69f10f45db622444ae5ce9316a3cc739049e9c52a082b91727942adc26cb52e4fa18ae70fe3e9370b09edb44aac2dd364b8534987f16e9b24d6a1e6930f71fd6e9712eab0ab4b87b49ad4fa0b755a3c3ad6e45d5e2dd56930c6618b7599171b67d30d5624d5e9715e30f2a196b28ea7c5b8bb24de64ec936d89311438e9296d35869b4294312d4ed36c30ae57cc342d8e3bc8ab9c71c2c89b6d2e3cd0b458e747aac8b956858af4da4c1c8db2787f3d9498a822e9ae709713d5e4dbcc45b6cca136db39cc3116ab2ed0a36c2b8e46d93cda9f44847b0c8ba4c63aad5a69))))
(br 94
(k 8 14 0x24ce34326ca0a462148f25e2f2729a28cfa12e7d2068b0b0f3176d642e4626cde26d0245d0b13685aec2bf3dbede475b489b1d5151172de2b311ee4ed555164e45c71c56861d56f79ac9a4388d73656953440c761629d1547440d364e11ed73ad6e7913f4d89b4787bc544dc2d221367d215b20855baf2750f74896b36cf348d1d42cf4479364287548c54d241cc68299ec7449e7b4d3cd24739158e88aabc7ba7ca2a3b51389892875909fbca92556b3234bc8bd344f8e3aca931d246a689f29c978e98c8e93e719389f11e25d5649d3e911f46c90fbca923669a35ee3452d2a4c76163cc9e91517727bcad22ecf7aca9b1722e61c8c9e89f1cc9727ebba28d7b888148c911b745a6c2c7b897409b6124db11e81b49331c699d849ba66f5ac8211a559a4c753689)
(br 142
(br 64
(k 8 12 0x1fd4e4db0c85b6c9f2c2968c3a28f59ea9aab25e5b986217615054525683d45ce2dc8598a9326685ab89ba6761505ea39c674f5a8a244989327dcec51b623d4e2dd5642d3e75d4ae47394b4bd3ba88ab2d67a30e9a42e5a4bd33266e7133a898b5721e89cec44ea262cb57213b5b96b3d3485b96a7509da156e5acf4c53cda453c693e9a9b69ea67487db430d5649d5c41d8aa8b9c83cb461bd5721d4c56c4b525a8a88562ae6c2545159891739c969ce62d84f512e5194e4d9f4ce8f7b0ad51359)
(br 52
(k 6 9 0x9996ab715648ed4b68bbb4a920a485da549be90b488915acf425cfa3cc55d25590e37d12641d56b94282d565231512649c7ba6c5d8de47c2d5624ee7216f336d3e89)
(k 8 13 0x45471bd4c696f3118630d221e6951153fa16912cd244d8a216e9325cb25a8594ace4858e35c559506a21cec52b3513e8c30f5d08f3aca83510e749b150ab92b226c7b24d8a2d67a8a9e48592f5193618d153d86326cde6d853bccdb498c72e2acae457c353e26c50dce39db639c9b42c438909b6da177111573a162ed0b22ae73ed6556890a722a8238d2a5a88ab0c9f1b69114e216c324d2a1456a59a485787f504e29320e38a3c24cb223ce27d07242d69b88fa45cc3a0a444cce642e9693ad5721648ba54b510a38ae6725847ba2b4924eb89594a8c342ec47a8a7429144fad4f22a37112fb5a466de24b89564550b618ab6d9146292342d8630d266d9f449ad51275)))
(k 7 14 0x26c85cf445cf32285a194f5be93b29f0d25b07a89b91951768aaaa5b7927696a9b8d26831adc49b6c41dceab62849a9c9692d8ba7c85a36ab3a88badc9db6c569573ab0c8fa76f38aae485a2a2ac56a16c312e2ecab2b62a1549a69bc92d2fa3a95562c5c39e8a96c1c8b8a7a4eae53e767ac5573590b9499e6514f31ce719370b5594349c41937152bf1b29e4dc2d86d9)))))
(br 92
(br 82
(br 86
(k 7 11 0x8521759504858699ade4214ab8583179b64d0a8ab88d90bd8b9e66de869a23e499a46ddc4819a8538b755a770ba09845c4619e6692069a4ccaba5b0bac91f0d2acc2e6a8901d155122f4f247d2d4291f16e8fd352d082af9b61e4aa013090236c28d7a8fd35451b72d38897364791b6a6991aa90fbe9866b29)
(br 156
(k 5 8 0x1074cd1f0d947e3651b0c7bb6c6ca5299a3ef32368ba6694a3eb7)
(br 66
(k 7 12 0xdb1e642cf336c73a11b28396e256c3799a46188db0db281133d090b34879b6461409a12c28122e97d56fabd1a11a481858b77b91b1ae5da06671d079af24d082409d463a261641dee41c4120e816c8d744d0799d6453d6e2f517978bd2ae0e475178dd045e8c350d6e978c38d895b0de729)
(k 8 12 0x9697a4be8b292e22f68b1d16e36e0e8dd0473a1e22e1cd128f97917136e78d8e721694a669b11e1cd4e7391f5264e894ade6256998a7c6984a7a5a1a6928fca473a756e2f4999d4858bb79b64c2a938d2e286a92891ae6c8714ba369d83d348e8c7a691ba094d237352168dd07024bd1b1def341c85a3683dbc87e04e639c8fa0ef35d883bcc1a69a1a6b2a09079a8e30b093859ef1d4b89d9ee99a3eb74be4f751279a927a68bb8e9173dc5e9775b23733b888bbcd071e628db27d1e64b4923ccf241c827521643de61cd2783a26b21cef32ec83bdc8ea0f3313e3d91e1d45e9cc972ed465b93b38c2d0222f2f46c879269dbcc5eade5361))))
(br 94
(br 141
(k 6 10 0x53c26d17459236f09b5389b479cc979e6102f738cb791f338e8e7286b4a931d9491d23ab729e9b50e82850e77ba3e5845bc5e529722e7191794a3f4b)
(br 131
(k 7 12 0x10b2ac9fa9c93244a2a3a7b91242e9e26c73a44c36f0a340a923cd1dac891a0885dcc710eb4093f55eb3612b2ad9ac54409a15048a9cf59928a9a3a97d64a9dc6c25a55920440b669a0e3acbcd1713ea7c2d5b4b0af27de62ae1627e4616f732063b270ad2069a45d234bce7ac862d352da084794e51dcc6391e5594e51a063a8523e27c69c9d4f8587bd854d2163a7390b364a70535ba4e2e97)
(br 151
(k 6 9 0xf723cdb24ef30551c4d3569e64783ad26975bc5c6990ab789f9388514f5ba8e961469311e69a04a7cd4a7add2f0b)
(k 8 13 0x3dc9594f739ef0b27e7bc4c4ee170f1369aa7689a4612f0f13f91dbd2d13e938598d2249ab64698619a91fa2a7f295062e5051348c4d8e334902136530e26d48e52a0c5c35d1e30d3e4d61f0ba1ab47b8978f8f742e2a3de1e4d5595062e28c8f04fd866e27e4f1d43c2b4a0bde9e87c2c4b8e256479206c238d0a24d5b17a18999ce6ba4f4f47c2061625cc8a063b0f1ee1364ba04a7a14799484d92e811e58a26d313ac5e9ab721e739432fb4557d1f11f24d5a9f069505355694549d368f858a6ab2a0a6c388d240869a68699aab236682ad155a991fa093eb708e3896e42d154da3e2f250d25596e53a3e25c4bc7e1623f5749c61a7c8f2dc44926971864d96ea7878af42d1f898d352d354fd4124ed938c93a8a23e7ea0c2c57c7e2ef3))))
(br 64
(br 160
(k 7 11 0xe33151516e79a7cdc8f3948ea8aa8c51a0e8da6c3f9364bd4e3ccdb51873c35152172d5588b94fabadc86cbc518e755c1c5dbcf628513647cf727d6e3651b13e6cc1dce18eb710ac310a47946ab8584d956d922e8db0de621485a8db7251ae4b53b47c9d8c23a89394c5d6e34de63cc49adc79c5d0d23f1b6189f2dc49e8493d458d4a5b74d1861352d41ea242d8d5e46ba0f5112655cd4c25551b94a2aad)
(br 142
(k 7 13 0x14314b3d6e2bcab3350935bb148596e24ce783d44479865596e9d8a7cd4a1d448da0e35146999ee217388aadcf31865bada2ece79a8976288485a0e42e6a62975264548ab0deb611265b88f35db642d8628cc34f88a98ab716ee714649b0d2e24c5ba36c34d9c47992f6d98636c49adc5bb0e5a17693ab89328cf35a6774d11623d8630c1e8d2b74d91b53887b6c8593b8ab0d4639cc31ce8db155685)
(k 8 13 0x42c5dbcc79c6c859155b9b19799d55545798e7073d156e9726e36711ce28cb71cef346eaa50e2b611b64356e79a5e8da1451a36559b643c61c7de61872d47d6f4d25a25b4d6196e25ac33cea2ad14e2ed155689f24c96a3c97a8e169192523cef11247deaa723e11f4b946c32edb29f12e71976937991714692c2c77926f355929555511e67110b79a5e2ae3683d848fa162ee662aea3257384552ec34bc9f48c4b8ef9d8a31a69749869a5d273363f0b3cc4ba3683b9d6f35)))
(br 142
(k 8 18 0x18751314798b32912639d8a2117639cc34b96a711ce4b926611e62e293628f3126b7948931e77116f29309e44d8cd31473a2e79e85262aeb24acc5948c35e430ef2394a49495646dce6d986c510861a52a3186971569b2090b137394c44dd344b8f3498e52911b4b8d749d04c28518624cf74cc6d8e6f241ea241cc291186559071c8f3146c3b88c5948c51c6c32ac41246b289129739ea03d61a8ca0aac77a6d0a1ceb721644b0c619b60b6b736ce74391644a9c5ba3c42d1b618855ba6c4d8e75a8852d4b22dce711ec33c8cd30d129311e208ef30cb23e96a36d12ab108e722cab10a9b0a74a50a8f1a65a8f235d0a9330873b0c8f1e622c891b68551966930fe5aa6c6b9125aa7ce234c619c47390bb888f2bc93acd857518655a14799ce559874d489d42dd360feb74b88abccdb1a666add2631d3e216d73355669)
(k 8 12 0x10b5048aa2e9f146a8a162bcd7498a341d3ee724a26e3622e93a7ca77990b51b0c4b53e7990b4551e47d15154c34c546db14624cc248aac348a3108933089c91742c8e39cca692677122f414e88dce5151cf273cadc61a1e3646993b3918636cfa7118685256699874d798978fa7122b3921661a144290f45d3b4d5b891b0c3d53a4b936b72ae3650cf322624e3e9da5ac323e8589d24da647d2d619aeb712e42aad5a224db39c9c90b6193542d0d4e52f73a8c6d90a9c8e236cc386869957619a9170af6c9875944e9af322a4354d3c834e2a9a9c54d21b394e90b21e8ba1a8aa5ac342adc272b7a69399ac6ceb29)))))
(br 94
(k 8 11 0x23cacc549789b47c6c57a5f0713623e4e49c9da6e2a1e48f1375312e4d94b378791f8d8a2abd534ee26f30e21c69a23c89a2843c9d13b589f13e4dab4618f2a39a88f28d0223c9b30d13499613cc47c1c30d1e87d0c6b95647cbd4b0b11351913568d78d857d144fc9e0f2305594a9f112971861ad1aa7798a73cc49c6d0a0e2af2960e102978ab2714b0b089579c44f86957a351e13e1cd2e49b4c239a7271795054b0b10e1a4f757a268d15e31d1a2ed29499c55b17)
(br 82
(k 8 14 0x515272264ec8b96727a68b7c9eb266d2f27d0f44e6acb1454084faa67326aab28a818ba2626a97a9e36bb27a9aab249e528989aa9e3650ca5cd453d3ba6a7327252baa7256d3da6bcca6a14429e69792f358594aa3c4bc449fd4e6393547c6e2e45d1b91b0ca09358b89b4d5315163611246936a095f9ac6c93c4d864d58ee704f9ccb0a057659883aedce1fca30be214de47b2c79883a1a5ebb5585d24e9f10f4bb2c27e5e8f28d870b)
(k 7 13 0x30cd346ccb0bb55ab4658af23d1b61a74618c35a820c9b46c1c6daac95998a3ca361ad426c57a3ca361a766a7507719542b9d4e39d0b1cf1b186cb5584f5864f9c425d874d127799cf611ce10f6591e9727ca361cd56a30c42a9c34aac538c8c2d1b55d0425c9f619ce51832e2ec339d4e0e679c9c9755cd53a8120e558af46ca361830de673abc8b9cea718685aad3a15e9315e55b2c63c2d5a8d))))))))⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem bundle1 :
    ClosedState 0 238 (0x8044000000000000000000000000000, 0x15f1108000000000000000000000000000) ∧
    ClosedState 0 238 (0x4044000000000000000000000000000, 0x15f9108000000000000000000000000000) :=
  ⟨(br 144
(br 100
(br 153
(k 8 14 0x226d939cbd23acb21b3b20e86a3a35226436aa8e9748996e7991365a0f611d62ae26c1262a1a1a28e274d0ab98a763ad3b858cb306260b779bad1353e0e4b48dc745593e5092f57c5c468ab23597131d679a4707d2a149e89eb2d5e47d4a27ab75c8284b38eabc9d9e6b9262a586a0e4d53b45c9b96d9a98b1d1619aca62739153988c12de7aa1854eaaa6bcc79cd4b9c8e0e123554acb0cf6161ce85b2c4fb062647460ca4bed361b27)
(br 160
(br 134
(k 6 9 0xa31e63ce76af4746da763163a4ad4547479ced5e46d4352ce44a55ec112b8e88d11ab13168a32cc150cb73bc8eb16774d)
(k 8 15 0x29a9d2ad37286aad4c308fadb2de55aa6a7abca6ae44fcaf799b62ee46172379a253bccdb48e9a2bd239e91f9ac9c919494f4baa73c15085cce4850de53d358a4ac91a56ab2566f292af9f6cf1d1d63ce3229b5b54d3b8f919a18a19e78923679dd4a1927658b95bd3493b067b1711db79075da4e4f4ba5553d27aa2ae45e9724668a9da94abc74a4a7b27ba9b12e475c9c55d27233755c8b349d224ed4b3d2b29dcb44f636659753160f1d4293d0fa9ec753b49d830b2328e89dc48659a5594750a4667216e695649bc74c49074298327439190938911e5f95685055b2f1226e83aad0a60c9ca4c752246446897c6589489748388f274d21e68ba3c65aad228523f39276c15792f1229d92449e329b8db8388cbcd2fba9071ac5525e972078a852fac291faace57315))
(br 167
(br 96
(k 7 9 0x42c519624d5569110d8ea4e871b6af24e2be9ac75274395ea71424750e29c65a76ab4888fbad434ec8f91eaba871357c5c8b96e9393b858db42d298690b54489c7529a2913aa9377249b9d5514a66a7d)
(k 8 14 0x23517464eb122e342c4ed15949b622cd185937116a1a6b134667236ca73448e94e68c5475c2e5ea3226296868ca164ed1d42d462bf1d43c558bfaf98aa1c5cb9c2d0b1b18aa3a764d457a36525148b1f4b6a349ccd63a5cd3515f431564ed5ec512957913a195f98a3e8d226a1c662e2bc59b9c62c761e22e8e8e397dd49ea52aba863465e8523a7591d57ce62a135899f4912aa8ca7aa585b2c9488b858aa942ef0facb2328f8b9291c655c5cb8a530b5c91721e4e14e86c6d3b4ad0b18a8aa1e38e1a8727285a1a7d8e93b11747bac39a2a87b2d5eb718a8d9b62dc51b6d4e1c6ab24cb736cfa3ac3eb6e5e1971d36e6a25e9add49aa7b892ab6127e68a161707))
(br 139
(k 8 13 0x4646dc7d4310e57e3e4783bc4c968fe8f5593525247a35432631f57847d5f4516246cc52753846aed5b2ac57a3c52a157ef314e5350a3bc55a167aa1c6c398fa23d1349d0e2751b11ebd2a62752946afd4a11ebb27abd5091f4ed3147527538c527497244a2a6a939cc93a6a62cf493cc448c655618d1d1319394d316864f5458cd4c1dc834e8e61951f4651e94a355ecb25e7791e4bd961429f9ea324f49ea1e4e5cc7d0b171a1c778a143cf63a5349ccf51950d1f5c93d27aef11e65d0c9ec7d5eb71564f8ab4c51f4f54232c4fc4ce61968f2c49f23ea11564f94c9e9bca74382aa3e890cb4651e25e3e8d262850ea9ea855e38d1947c44855cf50a224b1398344788f15eb12988f37865538a52211294cd45091950d1f44a53450af44d54fac1)
(br 104
(k 8 11 0x247510af9c8a5b0c3444e8e2de4642e773d14aba913b0a734527a42d47899474be8a28cf34bc9ec2e777d0ea1a90b24f47b08f39c8732245ba149dd865a42eaa2c539a2d6458ad2a88a34bc4ebcd0b14a3cea258926ea1e71341c89c2ec21ce4e96313456733521a3e8eb23713436c22b3452770d456724f45cc550b2912e59a4e2951a50c79a354639e3612a8d49d96274b949d2f24f23838b124f471e69396f3b30f2f4a61b4d)
(k 8 14 0x44d0b454959234d6268ca1b3908f57846c4d59167274ee2a2e61e86a16f321642e3a1571d26b29898bf9dc6c8595e3cd7242e3a93adc47a522be3a8688525d6f879134a49bc762acb28aa68f349e5e4ad378ea521e68d31527172b79d96f252658af799ce1e2be9ba571d197278392725665abc79ae4c48ba60a462a2eb454ec9ec743d8e64ba95278590b05d85865c2d4a57d1495a6e878db2ee0e11b2b8a93d85c749b97252a1e2dc79abe2b3b0f38385d5d4c18a95f85c9ed6a7))))))
(br 88
(br 139
(br 86
(k 7 11 0x38cbb172bf2aa96b3c7a8f38991317a9cd16861145d0db4e536bd1c68d92d6426c46a8793398bf33cdb4b8eb263592e5763653b938e347d139cd3460a4a33db25e51250d5f12550d7b554b6b25bc67a5c5b93652aed15b4855c4ceb26ca59ccd42f6263d49397289af6862de3f29)
(k 8 13 0x36cbb04db3c9aa9abd89a162e4af6dc94988dba194f4c52514e6d9235dd0d1f1b15736d7623c89d0d1f5e9311455351d5653998a6c899368d1254d8f638d77435fbcc18a26d06efa78bf2e53917e5ca731d1769cd65351b24ecaf9cd36621ccdb1769d9ea9b1eaa51b2b9246afa1847aec8718a1c769564d29ca6caf1e62fe82a6ae64a2e4db8fadc4d89b98a4a8f8a72dc578935bdbce65848917a27caf2fdce9dd64a1ca64e474f324c9d97a57a6cab36d2e24694abc4992a731c68726223a8f448f294a6d762c2a9d65298a84791a38c8abccc473c4c89c7d430db4dc9672c1))
(br 133
(br 146
(k 8 13 0xad39c62adc4e8a32f4c1a2aec225464d956598acd1577130d2a28f246c79b49472fb41a488f176ad292c1acb5c59841d254513a50a77596b8276de69514479e6506fe33c5bb653b284f7594d84e956695149d96e59d650e3cce74ecbd48c9c6d8ad2dc5d8d93156e36d5bb312fa3a877fac94515fa1a76c99cc4ed6e6bdbc5ba5d271ae23db6bba68d712ec511ebbb88bb1b6a2a4e8f1b6a311e939a262ade82b9)
(k 8 14 0x2ec91a8e1be7f1d26a56460d268299b5c67982688ee48d7a117612b54226db32719e3c8d7ac912a51461bd336b9564ccd13156e34576b92665593f5d8a779835d73418d88f0db47ae45da965e0de539cd1525d46266629a2b918a872944ed9e6285dced2768a6d6e16a932666960c3424d163445cadc5988b5bdbcc22e62a19f412d4a722d2e15a68a846bd253b5dbbc7994fa1942628c52cc62a1c918e8a0a666898ab72b5722e533304ad6b96f1667325c45aed4a3cc5669ab729ead1cec193cac35cf328cc15a94d286bb15ab3688ab49e6713))
(br 138
(k 7 12 0x9cb6ce72ccbb31428676cf0bb6791d45d3c47a564e4938bf228bd45d65e625759978899b7599dc941364ed8b6b495b64744daf5e6a70db1a6b2474349c48ea86723d555949234949ddd491b06921c45fbcd73410952aa6994a464a5ced1)
(br 135
(k 7 13 0xdb3cd4f49473a9c79b448e879c76f22f51da4826de74d5c8f3948d11b6b51e6679b68b17e911e69db79844d9595352f9293b5a91609d4e3ce3a22caf146a77388918224d1b37d3d2522db620c79a5e9ac948b67a5c2bd2f4d64a2dccf53d25458f34d5a24ed1d1ce364bf5bbcd4e73)
(br 137
(k 7 12 0x5fd149ca8a96d644fabe26ce35191f5f9574b5674d1768b0615f91d5dad44dab247c4da86bfa6c942a257d364a5a8b54ce3a4e54d2d64646c9ca365a8a3999ed2b94b3c28e5250c44d353b09792a2cb57984ba9e8b2d5338eaf425e9a4ec5cd364a4596a46c5668e26c919ac951e46d254cc5a96655a5c3466aa1ce5460a69cccc93a8e9dc9582e7)
(k 8 15 0xe30c34111e8b29ca08bf29e9a22c99ae6b217e5dabc4d92b5ba86b917ea5a285bd045dd647197b4d9384dad48b8ebcc5ea3a4e449eb29ca925c9be8235e4a1af4912e895a89f1364792ebd0a38e84fd0646c5458eb26cc553b6c505b6519415d9275055623c2be9aa0c9de65153916a3cab29cb6e6a2ecab978a323cab2ea6156d9ca9b4153e3acf2b22dd7213f3b4c5365654a19c9d92612d2d338973d91e9b12eb72727f14e92a357e126a72d5820b75aa4a458b750e82bb1422465e4bc73136a0ce4b79db1499941496722674d5069212e5556a6994b05b628c9ba6226f3b528a0cad5ef32369991ba0c745794b2f15e2cd6f29678710cf958cf9ba6c7f24a8d14e4c51b177274d95e116d12fd4ab71d626e368f1725da8dcf0d))))))
(br 80
(br 94
(br 156
(k 6 9 0x3cc93c748ec8cc4b928911b29e3a91b14a9a473d29e4b93b48ebe5658aa1a6b1526a314f3928bacd53b4769e47667130eb9293513534945e4a244bb1626625418f8eb49c6587228c767b17)
(br 92
(k 6 10 0xf3504456b2a0c748a9245f50245517acae3611155d6827112e3493d40943146739e7474bd3bb8917ac828ce2516a30b45e8325)
(br 164
(k 6 8 0x9dde52b4f4c0a4f071e63ce2b591b941ec2312acd3ca760c748eb1a4767a494c18592349493b062b41)
(k 8 13 0x1cde48b8b34b8a0c5d0b399175dcf43893b929d4504a1c5eea9295b1529e53d0f45c8ea6b071767986a44d82928e6f23d5253a8f50d48eb04ad4962b591225da0e7988b117355f4a21f47f19c8f11d8baec3e90b838ab79a2d02287174550f23c93a470707f4591748bceb244d3d5f53514f7103687b799a9179e979a29a4839155396a998b9c4e2f59609454ec87cd4adac37d27658545be9373d66b791179dda423dce28699b9cdb3cf0e44cab3493b75d664a48d1719e7f24abcc2c75a355a8926e51e6a8e90f4b41cdf4479e71dc488bb04ad494d22ec73454c12b525b888b28b8928a7ac94ad40885a7a2495a0e64b894493d23b070e692c2c3ae7b172c315b494f45d1509a4498b8909783a2e8ab048aab479913738c58bc96b279))))
(br 154
(k 8 12 0xbb22ec12d4449f4ba91360889aee4a226c1227253c8f32ac399776921ebe8cfb4c951233c691ea6db049d9b679c96b22de4ba4ec114185c9430a4e716c94f1e673c4c2ed9e6dc1c89c5672750c11c93a8a90749465a75150bb9295a59ac87994f89156c10d27a8abacc9457ab5121831341c83a269d226c5227159c91343d0b6ca341e57621ca72edce33de632cc72ec3983fb2e4e5dc955638cf52b231533494f26ca6d6e197171af0b3cd5a8116e44eea2ccb718444d6116f93659cc5996f2716ebb2488ba7a79388db19ed14cc5bc5d5a1e71317679c1e72a5)
(br 160
(k 8 13 0x41d752161ce342ae1646cb98bcf5150b9428e21b30b45517608f320ecf9c9d45d9174288bb6e4a217274ec8ac748595e59a49253042dce61eb1742d768ada445eea608cf36e4b593492547c919258bb3c26d8a4760e8bb6ca993a8abce7233d0b6ca34659d68e9ae3146298e65bac83bd46d99ed70f50d6ea2ee4a69ac81ae93aae4a5550b0b19642c5db20daba9c4859ce1b68f8b9e72515679925435b62adce2ecab8ba15728122e197174293db49075d48b9b285ac8639c48389ef16168ba15725e50d45e72a5)
(k 8 13 0x29cb95d48590b5396a9993d8bb046796e99873add4e8ba145c572711b69995f5662e36d4f3919e5b82db49722dc5b8f33e92b75248859f485ad533048da4b99ec5d822274f2be4f56e77c5c4d9de5bcce720b53d4b48bce48a9aeb9389a423657b6c85adc32dce6d9f48ba785d8b736d5924cc62e56539999891b28522f3953a345d9b231cb9b0863adc8b8f21971734aec9232c519e6b93885bb64263175b9e4799ce45db6b942a0433db25c8b7b08659cd2716ebb248cb4c463976891e6790b7b8902b94285a9ae792e4e257c9b49c8bade723cd1741c5cd846588bb2ce62bcb72e64e2dd76490d945d6e4ac8965913435e6116db266f383a1479913998f53662ead20e8b8ea6cce6b2a5))))
(br 104
(br 82
(k 8 14 0x69465450d24ba73352334130f4d2b24292e9ca8c9c89cafcb5216a2ae69a57d3ba0c6c59cbc28cada1a0e42e5e44e722bccb4bc5192f1b41c97ab451a0f399a8cb5a497d648bce69a46d07624aca154d15f39a09b32554528d2f46c89ab652cf0bf4490db4834afcb35c9279c89d23c3887134a72bf2b447ace6a4bccf32c9dafc435665c97e49f424110a9da4e834ce52535272e4ad29a1fd0a4d672bf11e2e50a93a72b3acbcc79a520e6acbce0e534754a61a10a1cd074327b3b11f33196f32369b8b84f6ae73d3c7788786cec9ec9e16b7)
(k 8 11 0x950bf79a4c4d5e69f027b0b4dae50a42d5a514af49d2ab70b72bd2a5155acf0934d91227c8395ecf39d3a24c499128cb9ccf488898bf79a4c89a6a9e8b573a7c43485a6caf1f5725a92ab7949d44b96627529898b3489134d8e3262bf2cd411673515789ca53e44c989313990e44d2abb2cc6caa21466a21e52ad6790d1228692942c92ce49760a8c4b9292750f42e6a2b31342e9ab329dce25486a4e9b3d56e8d))
(br 92
(br 82
(k 8 14 0x51cbd3b1765396a13f4191c1d0f18e28c5bc3d135ec7446d2f428619c86f29e9a8794389b9c276bf43c8ea5f075384d8e2bf5aa66f328a216660f35396a4f56910e843796a23d16692265a94e4b6663669e81a689ec6cf32de3a28cf32869998eb729e53ab6b212b5bd3447d84798f32ad162f54e8529e9994ead9485eadca31ae710db838d75d63641e8697a1435e0e41d2b27abd31d6f4da0c2c2fcdb2f473a3e3636c42afde650d5342d1d4bc429c47ad8455e7aa18ab98a3f4d27b395b8691766c86dcf489367625c469204c34d17a6cd646dca55b17)
(br 94
(br 139
(k 7 12 0x5dd5514740d85391b2d0ac34d27297d654127aa1c6c50ca1a053628649a149ea868b538855fa3eb722651c4fce74226d0244d43a6a3a47c91a088cd0c9cc4eb2f309b349021a49d8e281a68e347c45a164dd0e5249471d0eb2ad0af6d91648c92bcd1b12f134d91b4cd2324b135590b11d42a05268f)
(br 133
(k 8 14 0x83a3c9f0fa33f474ef4226c4dadc8f2b4d224d5f1af6155545409272bfa11364b8b73088f45ad2810b350efaaaad269a684fa5aa2d1d2f1366ba8b434eee32512f7593b49999a1ade5cc9350e9a57c56cf53b47450d0a604e62dd2eb7a4f4d12689a56a1ca5163ed3caf95614ca7a2c7d1d79311e2291799136559850a26c7d93ccc9f8fa4ec1088549d351dd08a30c38110f9ea0e968d7465074994fa1a1497b89435153b34a35ce623d2f711434ecd742887adcd73992e93d351d4091b50c5ba872b94a9c979e64f60e389150e3454ac46dd649885a1cf6ea0c34f57d2b14f070a1a4f4f57e7a50d2baaa0491a68389818dadf4f49d3b1165594650d4e810c2389f46b8b34b88f55a464b41)
(k 7 13 0x28c92853cbd3bac8b79493b1f497a0491a0c550f29e538af4ed1b24a8f2869da9e99a8e26e728aacae22bd0f73a7644d5128687b9ca1a7e9a9790f16f5327c5793f25459155353b24f2f53a66564b4cf54d5149192fac84de0cb393a7715a0bcc2de4e18ae32731ba78c51376d57d27a08a30c27d23d4e1b74f136a7879072574f102a75062a41d4f4ce271d)))
(br 148
(k 8 12 0xdb1b679a4c9f216ab14f8b9173c9393eadc60885b04ad6d85aa6d0b7990b438db17e85bcd3e3048f13679a16852167d2b5561bc4dc5c8597e8b10a25d167927a454e29c90ba6a7485a66ad09760a727d5b9a48d9822ecc1738a09b29b42de649c85a4ee74386097e6cbcd3e26cf31e60df3d60c2d561368a984a72168b157170619994f27d1642d4e8b9e45f8c71090b309174351538a7495a1a7d5b9d43fa164f94e4d9155684da4c5fa7de629c5fa6c9f7390d39c5d9af0b558f517ea993f3d1b697d0d1f1b2556570b1de95a3f0f0a76097f0d4556e81)
(br 142
(k 8 14 0x852bc9b14ee71b63068246e2e39d174492242cfaab122739e69f21626c83c2db626de69310b27ec1538c211f3d4c62e42d4145cfa22f71217593cadc6b92720e3913685aa37120f596d84f8e45aa1693d654179849e8489a7371505ce42c8597ea7136799b68b263170614e6e24cd174b48524eb27922e309f56e751ce26c99a16f34993e26cf342d561bc6d9362fd2f1720e6397e8b0db4589b8b9e46c93e7d5b9a427ca742c3898297d449b49db62bf1b4bdce2fc59d515f9b29b49de618428e829994e458fa7321628d1643d0b53a14629169721727454364c59e89398c5d6e81)
(k 7 12 0x24ad911ed711ebb15faba5a1475f53493aae5e91850d83159d89b24aa78bb6c9d823d55a6b646ca4c63ab32d4ee16364971364bb04639c455d368514e215364ba4f4d8badcaba3e9d8c121b3b5d8ac89b23e168badcab6c9574ed7ef328655d43a79433cc4d92e8f126858b8c514642afe1ae7)))))
(br 96
(br 94
(k 8 15 0x3ac26e4e26e8af348c224fa59e825a87196e7d1568f53c74a38a373855d1d3b9289f1571d99855c9c40a3a975ac4c59a4a538f34286da536b5e46dd3d2529d2f0f25e9d8949f495b9e9e39c8ece4348f34690a1252548d24a1ca6825053b112e7112f353c549d8ab089b797693d164a26c23d1297113275a89492747a1e3fa6c89a8c214fe47aac9aa526ccab4a42644c8e3da5cfa4f45d90aeb2329b12e5065683c7444a532753c2c4d94e28249c945dc4cfa5651924aa7bd44d95e939eaa2cf4a79599f8bb0566a1224292eab26cbb40a462ed2713478adc9c7324c44bd49ccf423d565d95ebd8afaf873de5294f66b13aa89f923273d425d77132264794eafa18ad25c49abe3f17)
(br 148
(k 7 11 0x53c74eb26c86abc86a6653a7c539133e893ad48aa9d0e4ad174555ee716a45c8ba1c5796a56a4c9f3489ead4ea4545aa5c9f2b49b40b6c4cea293a6a49c4bad49aa7b17257157384dc35b623cef0de409270d2832b11ea2cf616ab22e2924394186a2b2b4f63a2571d14f4f543859b73b4d90b9390f45d5eb7)
(br 70
(k 7 11 0x89ccc2ad4985c948f8a2ce58a36d126cc5c2331373927858db42e9e36c9f27679a16ab1b2b78b9134e455c9e6735136226e721edb3e91349e6636442d57138bc749c93b8a83ae1a8a9bc49aaea4a72349b27d798d93ad3b293278584db6c4dadc8caae2f41)
(k 8 13 0x2dc73aed2735cf50f510f278b8d785b6455da485a2a45e321d70b2ae79a8717bcd6489a4e0eb4993e27c8f29d3755b9cdb126f3448a33ccdb0e744a32ab489133653b146989d64d93e32d56f31962169353885a9cbb4f84f8899389f4bc4c9ec2d1555b9c8ba4e2adea4ed36b740cd45990245c7f1c63a8b534902f34991717e9bb9d3e454a7c5c86949a89074c4899fe6a938449a4814dbcc8ba9e5bcbb11269b49414aeb26c86cd054fa4c2d5615699a2e89156a096b4922f3909b2d512692665aa2e7516a226d2aca05b60b245cf285254579495392a5a9d48b90d5a9a48b9172c8e2b492baca056f1d))))
(br 94
(k 8 13 0x38c73ce5431564ba4e8da86b52524ee36a1d3c8e91d9cccc565ce1a5599a8a39dc94516a6a68afa0a5e506464dc93ad4bc8c22dd03411374f0b7204fa47a9e3b0714f5b9265394a5689dad47923a92a9e8b15a21d1d5396b52986de3cd4f3988ea9d2553d0a3cd294bc3c4d94a5584fc954f20e56986de4ac4da8a3ec94e622733504a09f44d8fb254287d2ac5591e691ae79224308cf23d163ea052e0c32516eb51f64f0b0f3898eb44caf9291311b53d9c8da3cc59e8afa1a3f17)
(k 8 12 0x2734d29a8516e710b78ba66ad06156a9a33ce2b51ce448f339c499e432d6e448f2695ac747385d16e7119f354a56a4a85797e63cd53a750c24a47d21c67b5d2e32cab29c9f93885adc9f10a21616ab628cf5052a16f171af0b1171f6c238ca46b865aacb7398f30e2b74b85596f0b93cd53a8115e23dce5349f10a9b2ae1622f2722eaf19e79cc45799e739e685cd45f90d4e66653ca42bccf8ba17414e8eb0af8b8cf79a17350f38ba172956a340bab54cc4d68654e4e44d1b1714f4ad570b659135042be66a09bcc98c223d2e93ad485a2c5a9435790a4795b17678a314ef343c39941c092e8ea76938a1d05336394165c2c5067a46c79d4d339894526b3da194f8f94347c8f638a9a168367c5d6ea5))))))))
(br 148
(br 134
(br 100
(br 96
(k 7 12 0x2ae42c5ba33571336526749498ef24c53a4e779d8998fb341e665c5d334698124ecd475124cabc4a912478ab22647abccb8b84e702a4c76825051332ccd4c840c74af49d3153a1c558ab4990b2a67616f2f276b4b03611565d953574e63a2763fa1e4e2ec8f2deaaa768d2766c8cb47692991b68957885d84439576911a6cd56267d)
(k 8 14 0x33571286aca92b11165a62e294812c54f312265cab2b8889b4b44858a52aeaf7992f0de57d0d462bd272831d5b84babc68a32a5658d1287711724eda36515e5cd773a7124e8e95e44c49a94ababd0b0a557c6499a2653d5f4379849d3ca19e695ced2712b4eeaf1d2ae79abd6e1164fe86a52bd460caaf22643a5424a4e49e269d097548f225492083abaa4bb2bce2a565d8457572565022ac9d912a5474548a98ea04196a9529658e9c6c21674f44c8585d54cec99c9da2102579695cd3c9592f50d4b3b476829912b5ca3a226af33489a76a5171388fe5656eb9a18e336c99b2ebe44dde36465cce4f3928632d13133274397b133799464ca4d1f25ecb5293316eb7aab4f2c3132df2719635927b793f31578f350d734d))
(br 109
(br 96
(k 8 13 0x1f4439364b93e85093a787d99a2e951368ba668906f1b5361844da4d6a5249325c2991eb93e8af24a24cab308b73ea6c9727d0a12643a6cab27d12690bb1cd155192e10f574ecb728d3647c9dad53e1d67f11e3f93e9b49d568108f1dd3b24e628e84b994b5348eb1573b86f1b4b549a6cf207f4da4c4da4e7747d0226c4114fa1a16939a49396b1d448506a31d0ef314aac495a165b8fe57d431f4a8b5c8ca865895f46556cd093b9acaab933a4ae6c626cb7136ab13685a86692828590b499123fae42bd263f9127da783eadc9b9435c8fa9b9d8691f48fae64e99)
(k 8 16 0xaf29f410afb1a9eaca4ea52d4c193b53eae4dc5199b432866b977714087d18e99099929e661272a79ae49576710cda189b2ecd792a06a220426d9a6bd8c5b8b4b34d751d324bd43334d74089952d3c959373b2a29cc76824bcb716e5197450e9e4dcc74dc945bd3662b911226ca75b843e9e8fadd511335b9364ccff4347885d8c3185b5b93685aa34f4eca1c9c71823d1d36545126d143c4939a89d4a19069d4c897a648f6b92f11f4349c47add761434dabcac95f490b74dceca7cb59eb1))
(br 103
(br 88
(k 7 11 0x14f0699ddac2be86a8d64c4a86a8d1c898accec774b536811332beae2be56a510b92a5e8f26626dce44c2da6e769692b57a8c26f522a29c9bc95d1e3a1746f13655d1d9a273132a2a1cac4d8cd25cbaa3bceb29921617e6c8d29b9da5a12b2b26d5eb7)
(k 8 15 0x712ae2de6731071226663ce9f51312a68c4abde60decb4950a32d1e4cd6e1e7572167f2d533a09a4998379c6ae186566bc38d5c2ba3b2ba8943196390b32dca33ce6757266799335b9472b98933276b74bc858859da8e82a52768ba6659492a693322d0a4ee4a2944ae66a7a4b31a88a5276afa0a345f99a32c8213651afcb72d4ae136cb44ebe26c98aacb72d6668110e4ccd2468bf40847a2643a056a10b312345ba053ad9133579339da4e8996a2269d40859c4d2746834c4c50eaea0916215362a2852be573109f27157348b797ced4ad12c2408a6c7492d66a21dccd4745aa04598b58e9c4266611c63a665572732b5299b51266a78b59d9173cd2b2c277cce3b4154933071b0a823cea31d5645bd3d278c81a4a324c32eb29b578271a567130998e24db2d5e1a56f3b1434cc9b5791359c9da299))
(br 133
(br 88
(k 7 11 0x36acca795659b345d8cd4cc9466cbc2cda2a33064daae95852ced276881e6c21b51d4ce4a4ca4c778ef4d89353ced2d66adc26d6e2cdb22cc9b2243c912cd498a6a6c93276ab0ba4ad26b305d4dadcd2c1)
(k 8 12 0x4ec60a4c4cb2c6088f1d5724f81cd64934cacc4c893598b3364216ae2044ba66a2b9928b56584ca86b951b9c0a24120ca92e49959a94a08a52774125e3fa049f9613f966cd2ed5224b5131db22644cd49a8a83254bd722246ca34999a4349326f1763352765a0432e7e31cde978cb3f97344ccb2ed1e9360aac3e99a6c8cd27666aa49d98ed94c971099a6d2b40d44265034124e1c6e2205572df2ba8b6446682566a2c75c943081a1a6495957a1ae4d2ad25487f36493286e7a889b1376539c4c9529366d3c65952265722043793e99234b54d89f4bd4b3b49da209fa5a677310b430b9a4cfa23c9b34849936690ae25d26a4a657220434ae69366d3c52ca72672b4992b2974f42853d2e931d2e72709fd3d365065624d4e584a799b51a1ced82b7))
(br 115
(k 8 14 0x16e752049d2342053ad91962de822dc5bcc45bd04d232c5bd449b89359a4e89b451a2dc7989fa1afc4d996bb33502a9226a8a8215643a148f256b734850c7f929561fd0e851368f28c21656b73a85d1c492a148f28c26e56b740ae41a49b49d6644cb34ad5e26d275b9592dc51b1db23ac65a7632475415445b8392bcb7acb446595ecd5486352c59a6d3b2a24dcac53a56898f355b34a189b898b71365bd4656c75ca648989b29cb72ceb22066214e6d1d49d365722bd51116b715e8f5f9762bc4994e44d56990fe8f1e65dadd9ab1)
(br 91
(k 8 14 0xd908f49aa74f1b2539372b0993e9274ad0e5296b4db8c4cd3a4c5276895914d5295f3126727071b0a621c6831d54840c7497c9d32cb19611d60b8ccba98a99994b5654f2e73195aac688af60962bb1334093f294af98a76104499c49fa063a1a48114d98a94209031d5f81790e816695123b19335320a64190f4db356226659d3c8fcac53d029b0d22d8812c6f24e9575251fa6afd722a44c88b969174cd26cd2565cd642bb5714b654292731069c789b3891f4e6f243ceda212657cad430b16684d932695c89526d1f57d3c4e63e55e7e2d33f29f4b958a72be671d22e87a6621eae89ba6d5c99d950aa4855a0c3ea6d5f311265f94e16c7121caf959515563e504a799ced82f3)
(br 161
(k 7 13 0x9b1361a55ec10d21a5365d966b92b24ed365c9765249b2e5665388b99b475655eb107f89a762ec8fb35134eed6aca7c658cb277475655e3ad592e566990fe4e54d41a665a92f20d662154f2ecb32d44ea0d332bd522d49db44cd2ed6210a59a0d335c932a5)
(br 168
(k 7 13 0x13b9996aa529a98a7c564a9225364c4feb110a2063210285256934dae40fe47c9959c4d3b528bb29eb35c92d5953bac98914b5724d3b98b44528af226ab5487d295594cb2c27c995c9622cc65ccd52264b13fb34549124f9415593312e449f53127c98aad1a26ccb2ec47c8d26d7e9f266ab40933588b325c8126642a927d0eb5595ecd09b59ae532c1)
(k 8 14 0x106b32bcab27c4eac43ad262c68e8d07d66a3a9925e4c92fb096298a941f57e668ab265968119a5787f304872e425c8f59b341bd82af498691fc99a5459cbd4a2fc9fcac474b565cbc52ccd562bcd10573ea3ac14cdeca090f45e8e45e9e265179fa7632e564b4a485fafb415362f570b3162bf87d1c6591d87cfc65857d5e273b17dab8bf9fcac4957e2ad9733bda6c578b3cc4a0ac2ab23a9f5f8eb29655caeace62a56891d3453253d49112ab27c4d91d55a044cd5e4d94f3ad564fa34439365794f3ea65821324fd5cbb0bac10972e8a523a9342afd7319)))))))))
(br 138
(br 88
(br 152
(k 7 12 0x67d0c45d6e51b446d9e6a71b63cf1aaad048b879a2c64a9c47b44798f55bc5cba1768d9e68b5745fc5ce39d236518cf2bca7b9d6e24d5d45d4129de7611ce538f58bab421e932be2e538739fc8b9b75728e82c113b6791333c89afde635ca74dcb4a929d92657d0db725)
(br 161
(k 8 17 0x28c8597e97cec6ba5e1668f8d841a93891a2b2aa236e822eeaa7115767a2f610a9ab8ff255b89b2cc274fecf4c96919e8bd5c7f56867d3c6bab2a48b74dea32519ed119e6ba5f4151bd467889acaaa45d65555a2a08d1968b70e2cf9d8d724adb3cca0b3e92691923cc9936ed235d593686d29eb944cd7ab8cd3f88f51a4cc09721af2525f416d88b6784daecbf49cb98baf4136992dc6d96ed223d133ccfe16edb44cf3ab9d6136db33d46af)
(k 8 14 0x44c3bd1360d5c56646419264acaf51a272512bb489344eae2e5473925626e26f32263be721eaad28e4a44de65925e29f1b19eefa485dd3c9fa9cbf929633ad239b89ca6464a2c73c96268f11b7a85ec6cefa4899346261e76f2e56b5747a972991ead126aa7959394be6e1325493b571fc91a8c568a93cec6a78a8a9395acb34a3a731316eb992acc4999e28c9788fa4c2cacabe28ea2db9288f304a3a08bd146db53b5c3ce1644caf77a4e2bd6e1a2691267911e8911e6b8b2811022c8f34498916eb468a269bd9422e569bdf43ccb792917609259ca359a45c7796620cb3abadc598d151cbdea274ad1145b8c94e95b651024edf4bd5c9b1304bdae2b4c96b355)))
(br 92
(br 100
(k 7 10 0x22c551166d25c9f146891e440881c095511ba0e44c233a5bd0c51a832f16b45a82f3a88f28533a4b565a1897da5a206159c6537232b4985c0d0e824bc44cd1ced0ea29909f506862828514fc2a66a339)
(br 94
(k 7 11 0x8e9f47923a852b457882990eb50e2e2de1628c998e9c453c8bd9559a193f25edb09735c8250f223cc2d1db0a044949da665e50c2665e22e874f16e50ce235ca1905032585a3b51125428a4e25514c8b0a1499209431b453e4a8508ea96445b904e22dc7aa4adb474a7ac3911464c9050341)
(k 8 12 0x13150492a1ca09829f0e2429514783fc9517609d427ca726d1e4950a22c49c94855191954c24f2a2d22f6556a04978e240836b36824bc97a82cda88a1d653b49d82991821fcea1fc3fc95024653211e59b0616ab1c60d29995941282c7146c1a1941136c1344be863a16ca8ea04559412be62a19d460a662e2144db0424d3bbe8f52869dcaeca8ea04525256389368859a3aa4a4d3b609d43bcb3a793b08bb4aa2d131c51a76c1a189d9f5432ce569985adc3368206f5743d820a29cb341c526215564fafc27ca7aba1e16e7d29d46c13a8bf28644d3f3b13e669765f8b79d8db3b8db2fd0b57408af50442d1323343ab94687b0532f3)))
(br 104
(k 8 14 0x23d663a902931829f11e578935692f136979a4919f56699049c4ca1ced274c55a2b52a0fa8dafc8da74ad40851a9e93abc44d5e690a359bd532cf024bd4afaba1e3d4fe49d822bc9da629b568919968da6ce719b0b28698c5d2a09b858f58ba54ea1432472b51a6266a542c72b66a62ad40892ac6cd2173b2562144ae46a31fca1a97698588b48c51cad9e2aecb26e2ef5287274cadc5791212f546fa850d617e40a8c9f2a68629d1e9514653a2428d6e5397159865d0d5e997a84fa54b2a868d92a4ea1662c9)
(br 96
(br 81
(k 5 9 0x1390fe57e16799f4438fa9935c9da6c6488d2a8f3ac89abccfa23662af17d42d5fa7a831d)
(br 99
(k 5 7 0x4bc6db5c6b87d1270b4dcec8b993311063e8b34cc4c89a6e546631d)
(br 171
(k 8 16 0x494738ee3c9248596cbb23242e4a7f081a0cc48594e4ad33591e624cc939d064ca934f14f29e633b0b7408b74683494746bcc8bb6e6262d434ac4fc2c4fb6e769b2822dd51a794f29f7d52e569bc748584daf4aeaacfa1e6b34cc4c659b63ccb32b923559c6494a70fa48e2e53954a094e8ba15764ecdb276aaa62ab38c89a3ec60fa77a2473abaa0a4a37a2e8d2b48c92b4d9de990ca6da54b63cc739b66538c919b68f8794f44cbc92b98a3aa7a279326250e9e8ea265b0d2718db478e344d57633fabc49a3a27c9dd05b6d7)
(k 8 15 0x1374bc8bd645bcc4a4d3d3b29e59a629bc75130ab27de69b0b749541a89139c91d1574f50479a275d23a6b8e789ce498cfcb626ca7d448ece498a275d19653d41a89319f94f35d1d44e7235eba13c99432174f495411ae89d7479a87271962fd368e9af3f29e8e9ae89ce4e64652553c9592b579373147485b5c4cc4ec626d1335e3629f192dd0b57c45d5e36d9a6ba274329e6bd74505315654f66a3a6bcff1a1256db2c79d2440aa223e7e931ce49a264de3a7d196326624de3a89a1c53c9f265e66da6ef67f13b5fe9e53889b2ed629c79a3a89a66c227ce729ebd2de4a494af35e5f0f))))
(br 76
(k 7 11 0xd6b72bcab0c250d6f512fa5e54e5595f4116e7a8b331ce2408f5336829d32a55dea38858cc2cda8902ad146938f5a0902bd1435c50249ccd1658cd3d494dc12ab7146b37a8cb5799b43a085bb3438c76a2c90af658bd7aa3a33d0244c758b738b2c2b4d60d51e2568639d02cd11340873a05eaaca3abdb08b356411e929fceb30902cd139898cb95c76a2276659f42e88232cfa4652acd47682a9)
(br 100
(k 7 12 0x44a0429d174acc4548552bc61a09311315193e8d25489458f527c5babe2e2f4af0f55492a448a9b5aba8b0cb98c5f3a710e208f54bac54a1caf9894305fcc553c536261a0943184a89658e9c481127798818da87314592b50c23dd64394357cc62e8504691244d174f29ea23d4c2cde8339)
(k 8 13 0x1f41edea8eaf445a4a7a97a4de3a44c6d875c5dea53e3abdb09c444e3679a5e55cf516ecd9285b8eeca9f46d9af590a7d5c7f28d7af529f1d16ecdb0a0444ab239c6b9ea8b494678b7669ea6146844f3aa492b2f6c34f8e85e9ae2f6d6a757479a5ea1d3c15adb7ac95035124a2bc9324aab6588babccf5b8d719e35c6f573ad763cc3e8d2b71969fc5c5f8cb30a9e3a45c3cd176599e8519e8bab444d9e2dde725468b71e673afc67aed0331196468bf40a3a3bd1d5e88db5c4195f4f24b3b26e6b90246cc48da6f1d1b64091a8e8e34757aebab8d74dc6b8af6596e32e3a468bf2dd0331b492716eca9f48c8f346902cd13646903311de9bc74fe2045ec754741)))))))
(br 142
(br 133
(br 88
(k 7 9 0xcf256b70cd5b8cfbc9642f51b4c84fccd3744d2b60b5c292b7a79de3066e8984f157678935d9a467a0c60ade4a8f1ea3d69e898d99ba565aca4d645192edb172b713e2ed4bab866d1541a7a6695a4e4ab3)
(br 96
(k 8 15 0x4ac6683b44d7224ca78deb736d364fc5b94eb926cd76724a2fab4d3c4b9fe5628c73992a79ba2613365c945169e9f94f3fcad1313fb4933accdf162aea729eb5cac5b8ab53c9479cdd13b39f49991b5a421cdb5710e5bd144d92ed912eb50fa8d8972657212eb73997e9e1264cae4c78784bcdca7cad3d9f849b6c4badc4696e49aacc916e39af4fe27ab516e9929d254facc4983fa04935eb5c2d6b332cd72974fab9332834bb089b10f8da82a2d3c4649bb994e5ccb0a8ab3a79af4b0bda595333928cb1b6ab9af4385bd8ca34dd3c4d94149ee64baccd79e86f14699b6c2acfac99b8a313649af48b93e4cd26ab326268f)
(k 8 13 0x10abd19632d1e32cfa2f5aea917ad923665b2428e4a4950a35d5235db21ac21d7a8f126d74c8b7196928f3b294b9eaa452d6eb938dc4528ef26e7f43c5d9335bcb45b8cb5e9c45d86b46d255e87d5ba05521e4a90795e9ae714b46b9253cca7add03695c93d038cf5494ad4fabadc4ed4f3886b1f502cb64d842494bc0957a2865adcb3181659aeb516e49502bd322a56c8cd19f671649b8cb4b6ce7d127658cb5e8bd1f4eb26d768f24a4b53365b5c53d9636d766696eb3549254b42064a4298d35e9ad92a44949ea3cd74092538da57253c2ccb9d3eaeb71373e95752b2d934117a35cb8af41fcbb35d26acaad7252d41525522672b2674f5254d1025254b5c93354c956e2dc28acc5bb3ccd7986b29e53e26674b335e56266922ad495064aa914a29f2b49532d912b526d654d6b3934fb0b259751)))
(br 137
(k 8 13 0x2645a8b34cb046087d4eef69b125a5a9e2634bbd94f8caa49591f5a945a7d442ad4f608f35c8a2b05324d8b90a3468fec1af8bd96ac114760a6495ae6a211a55a045a99a45d8293183592cf4754b9c4c91a2ed52265519c82cebe2668f2ce336129a99cc495a66a7d45962aca908da79f45ed53332d6ab8a3468b354a6582c90324613da56a9b085aa4aa92f68bb2662192991675664a5aa9ea9a88f3151929ed2b58b3cb5867aa52652845d968d94d92aa432d5261b086cc944c952cb0715490a2a53261a895115f4b6c2b8aa2a910f5857154553252bf1b4089b23ca3167a8ce51b5896331b572d6abd14abd8447947514b5d86329b22e35e32a91252cf8126771a2967a6892aae7d35eb21f581b0d7c20947928998c96b6354db0d4582bd)
(br 135
(br 88
(k 5 10 0xcab30cf98a4a9b11727653dee9e92a3eb72628fd7cef1e653e6252e4b51)
(br 96
(k 7 14 0xb90b398a329b26653a328faa44ce628fd44579669f15257966991664f857a1c9f1ecea408b30a6690fa815488524c9f1123d893549a492946814d8abd3c8f9d451a06a2db08fd3d524cea2e72664cc75ded5232ebe4cd4fa8b2438e96998cbaf87d13f5f465361969324b3328d524954f526a2bd085136a723c79ace9e45c539674f5fa3eb7)
(k 8 14 0xb516ed926e4de9e53e4a4dd4fb2a7aa92ae9ba4a9ea8ab91963cdb2648cb4dc6dc95521ced91e64ce4ab929e4ca4aa9b8a0433d4a23ccf1e667abc52ad4bf23e14b4f4f5966794945d7eb7548a74bc8bd3592232f3232db324d7917ab94eb71333885fade4b695ccc47999e33cb7104799445a96e969845f8cb5b9c4679317987b5ba9479a5a1aecf38a646b8cd2fd6e81548b32f6cb1d64c596b7648cd0b7988e2791b6a94b438d0245e63695cd84718bd5a94a296bd0f392a3ed94c96b2dd923cd1f14d3ce665acc465d246593179d3c5b8d7679b725549251025fbcd7351)))
(br 88
(k 5 10 0xdb3bc38cef47c952b176af9df1f256334cf4d853541aba7e99ded6e7785dadebf31)
(br 96
(k 7 14 0x2e4b197a9b181ababe3cd6e4aceb1fd531f1e652c5ed5c428ab538955fadc102bf2bd6e9b26652ec2a9958afaf4db10a4d94e5fadc5bd9e4a46479adc92aa63e7d06db2ee6a7ace52cb792826e3675dccb5b8d539ea3e8f0ab4997b4d94f548a7adcc9af816f49c6ceb36ee6b72c679c64a085394f4dadcc936ee77b57eae157b1bcd539f8a6b34b3aa66731)
(k 8 13 0x7d2acbf33ca0af4658b3d3539a0865a7e99ade62a513d5a98e5e85aa06e22ae8f33cc71c6bdb09573ce822d4c70f333ce371197416ca6447d6e658bcd3452d6f574e68259c8c9df4f0fb2b0d61c51f3db095732c998ab4aade62c925677af2133692af39b39693e93d3bd1e35eb758471b891b2ced902ea056f691c68fce68211b0c2f336eae9f94d99ade62b90cb9f88fae69354e7a21d1f624852652513f53d1f4f5965f99e71b88834ccf3192658bf3889b324cb2fd026b25e9ea9e928cb3093d53d2540a3c2de569292b30919495027db0849adceb36c6c973a6bccb98cb57cc4dce9e29b7354e7b1b0bfb2ea62ae8f3317f999e73f988cb53c739813acdb3ceae5ce669fcc45b9254f5964cd7e3ce9f792a699a564957d535e7672e6a9c7e82a9))))))
(br 146
(br 133
(br 88
(k 8 14 0x106a5adca5acc30851d155139847a74b5a58a34bb3c5194f47a8659af45a883a58a1ef4a4dbc9fab9432aea223c47af4dba2aeca1827eaea2d0d373b0735184723d3626d5623c47d5d7650d571533319e5dd15671312b569325b82cd5453d0dce264b30b2e71deae15aabd5453d0c3f9e656a364e956b3499331645bd548da8b439db345d89f5144393e1bd2ed952427d334dcec936087727c4b95f7a87f25db227cbbaba77870734f92e69136669769d5686d93c25e92999a4aba7483478a70d260acc308612a4ca2f4e647a6c4b99aab17a934cb5c28d5625ca30d949bcd663cca4946d15d81c51ebb2f5b650ca1dbc1e566a1d2c41a5ca8a96d11ea20d269db356e24c5da3c4ba65aeb9)
(br 92
(br 94
(k 7 11 0x4aeaf3d143a7a77690a323c7a568ca3ed1450ed24cd69aa897a28b7953691af4538dc48d8fe5b9321ff0253d8129f6940854da4e36113242a965484ba646dab425d664dadcc229c4dadcab0b7a1eb46ba5e4140d4453e965f54dab94bb4849a874f53555a8851a668b41)
(k 8 13 0x35db6438bfb6d3e1f54d5b8b711f4d55b0411ea927cad14f42a6d6ed12d221459adcabab8d7167b59365ae0468da6962768b4108f21dce18ea728c6391e9b6d8ad11ee73cd3e5042e85d47d0c4986f419372b126a75b88f4cc479154d0d6cd041a3dce4bd6ed935d56811669185051eb310aa728d2614159a4de611e51a4c4da1db644c6bb6c59bcd3e29e7314e50d81aba662cea28528628ea36f0f29993a4f94f4d8c153d2d6e23c5ba0412673d3d3744d1e23d66c135d56752ae50d36518a312e93539595987318f4b13649b3463959a8a15b611e53d3743093b3a86a710a6898eb30faa19672b5b8cd7989f3acb30d6b70facd10249b5d5699))
(br 96
(k 8 13 0xa713e43d26b309327d6651c4ccd226918d72046bea4d258c9329e9190249bad131df3b3e8eb0eb9ea04899d69317723a2af4a186927c995989911e4fd2440a4dae1a49313e5e92642bad36136812659adb266099516e74b4bd33598499f423e1e24ca726e96b3a78d911e5393749a18b9a4ce7668a1a6e76b71265cd373490e5cca73e8994d41a47da7a4d6624cb30d67308947a1c3f9f62623c42acc3e93e24d1f134ed361ac7d12f46acd9aab)
(k 8 15 0x2f46595a5eae28113a5e8c238d84569d66b8a1adc30aad9b51063e069635eae35ccda2aa34113632d3a35c89b2d6a26d7a1ae812b4ac9665ba643acfabdb0865a04ad0fabd0cb35eb23e87325e8a99a88cb19eb516a5996e99082bda0b64668ad0d2f3498a79e6b34c8b5226f34f89d2d44ca97134ed9e12342885a5a64428a727d1a53c39d0d32cd2ba2659b3b5bb442657a2ecbd2dca1b6c3fc6c6bc3c35cb74cabe6dd2c44913ac8b76685ed5deb71196226bd3e8bd7a8b766d8502136bd0fabb2dc6bd8444eaeca9eb7138810e4dd65669933c28691a3c43a342ba66ae2d499a58931968d2659ab768981564eb0ad20b2a204faacb5c32cb7408b746bd42cc99ab87f26596cda88d12f42f47d4c96365b5ca5cec65b3682a9))))
(br 139
(br 88
(k 7 13 0x38c11e69b18b7a788f3990ebb17aab1762f4ab398bb43c4c33c4eb6c5ba651e47c7f2dd5a23ccf4489353b3439eaa2de8633c7ab6d1e38c6dbd4349e66da4ce798a6c57d3636e863d51f5bae42645fbcc59a1a622ee3e2fca1a6a49c4c5b977232e68f94e16d45a1b6d1eaf)
(br 76
(k 7 14 0xb91e66784d94e55ae4d9738f64f873ae4a9b8a042a5677aab244c5b9c4fa25ebd5cd8453cb1d5f02a28eb6c9676353d6b54d2865149b739435b90ac71c638ed29c967a2af57232d53411e6678a1b2c9b5bb441f5238c91aa197a2e4b3a87416d94523471a3f2f27d6ec1)
(k 8 14 0x32c5a91ae727c4d95ecf09f568ad46adc52ceb44d023a9411e675196814e95a1f57ad915aafa86157133350244c47abcea2ac95abd1a26c811d5b60ef3ea6c4688f5593f132268fa86af5e87d25c36aacaf03e90a9b9899a4ad5f4127c4fcbd6ec11367989b6d90e4f89b5584d93a3ed052f27d6e1ce47c65431436d88da62a1a14ad29e8f73a6c2149b23e97a0a5e4fadd0215eaf90ee727cab11edb15e9793eb73a9772bee71cf611163e91e50d0b415eae43455f2567aa0ca0abd6e4c498d05b6262af6782ee5e304cba0b6c7a8f64fa823accd97adccf4087595eb733d1a5dc8d14b4bd0244ce3610db3e95e3ae26c108f5cd057aa9)))
(br 137
(br 103
(k 7 11 0x4ba04a8af44d93e5a90221d1ad107b5c5024cd4fb08bd1f4cda88710413dd45b22bc4dacda2991321ca565e8b89a4990d2bdbb8accc4d10fa8115e992b2bd3d93b1ed2b2f51a4ccbd4ed3ea92967a95e2acbbd789b4cd434ec99bd4af3d8a317651b5c51d54b39588f28647a8c51acd7ab1)
(k 8 14 0x21c9f2345793eafa861e451a2457a14ea28c9f11e4f8bf8c8bf3faad0228d7a28cab14627d567307723d56cd2b291a1c919194ad26af15e559f51ac12c22752628ab32bd0e11e8155b644d8a32fc3e8fe4daad0226c4291eaf28c8729647a7c8caacea26cc0a04afd8451d457ab92ae32ebaa78d12aea7b068a9e9611a3194d8b9166d1166c1a189b11a45936b32aebe0b368983591364ad5e4656655ae4b792f45136cda8a6426ca35795726c4dcad66183350fe41a735155ac4136d1286b9196a9498a946857aa55615c9dae4a94f81cf4f27d1f59b4440b2ccd4c8af0f7513063dd0d62f3))
(k 8 11 0x2e44c8c1549eca58815c919305321d7632f6a8d653154cbc25d1f4dd829f08f2dc99668d719a9b09947abd821a5595157ab10a36093253c95c655f29695d45722dd9a1974b48c31d672b4d8a5acc5ca8b2b30675d3d5ee708d2a2996597e16e5f997314d8b71512c566d91b2a7075a4afd72544cb2fd5e264b911a4c902a92925793660d6eb166bcc32c5886954a6e6210246d5a51aa454a644c946b16b859ac59acf))))
(br 140
(br 137
(br 96
(k 7 11 0x4f87d469474cbcc0fb579ba662ad1b55e8ee722e1338b9cf573e8a9d5eb2bd11a4f9322bc81166aba65ce1f4f342c79a043cdce85a6556286af27c55cfb4f4cc3cd4357a65924cc3eade625775722f435ed146593e514757394b55850f03455659250d7b351662042beae99738e7265562a420a8a99649432d493957a2a657b3d)
(k 8 17 0xb92ac4ca8e132814c556c9133549a234532cf04984146c9d092835291ab310abb0e220cd8a749542afda212e5194a53ca5579c49ea14a7d859255caf25657d94ce8bfa5cb4ceac256cd5524dc2b90657d745f8caabcf44095b455c843a9e4facc46d665595ec915ecf4cbcc5a99e51551858bf15a59b9c52a36b5b3da214a87aa2cf17ee710bb090aab22e22d02bd5485173a7127a8516645e6b616496529f2d157349ea52879a16a53d6c27108b358a9478ab6ba04bc96b59b4455eb25754a66953a2d4532cb15a2bd1a4f8b34c85f8bf4fb445faa449ae42bd969979917102b514a2957d5455ad1126564f69aa5a9eaa4658d1328b50b368abcf69967881262a28a32a4b915e8ba973a7129ee2a7a3465a8525ab2d845197225d6657a659215b6154422d46568ad197514ca057b43))
(br 133
(br 162
(k 7 12 0x364b91c46ce24ad04bade8635e362dd9679a641b357a7a862cea1aaebd6b87994e9316ed929e6056f25c7d2d526995c82ba4ccb66b048d8b732cb9acec1ab84cae5e7412e617a5acfccf2c65adbc5c9699f96f604cd2eecf4fa185c9ce65b044ae9f6f2ecb5b36af51)
(br 107
(k 6 9 0x2b4389962055aa925e2ad5ab90bd27a815063612f514b4b1d753d978b89c455a054125b5165a644c8bb963ae9579a9f57ac1)
(br 92
(k 7 13 0xa5d0cc1aaf8b2c37713797aae52d4154686f558c4191725e5eaaf9d478bb28264b6d174ad53a196f604abd46ce5ad1b2c351297332e2b3d5d674f13729f2fa892f584a8d0e9628751133429cec1abd64a192f0c75bd0dd62655166868a5eb7accb458c55e9ef3b39572e679b1658cf3b3d3d1e50460a5e336af4f13359599412ae2dd3636cbd4791b59d3ccd0b7abd66873d)
(k 8 16 0x57426566a1e04549a450d4160ac255d61d2ad2a894f4df0214ec5af34f0c1a7aceba3465a26e4cd84d111ec19a9f4358bb126c147937544ae89942b05664f687591925855222c71152aca05321974f054a66e2810c92f5521575bb24bd32d33619a8a7881b0b242dcbdb0aa42f4a1e05020c3a516f81b0a8299b2bd440952648b74c864d866a32481193519694f13d585515056653d4155b244cb1cbb75a94a0859d83591674fab86b658a1a645656ed1196c19a82b95699544b9b465a2943ab067acd))))
(br 135
(k 8 15 0x26460d946bd4c4c59a5c936e729e6694a5cb245ce62cf23645ec69b94fa994f1977f18389a584e953314d94f544aed14429b22fd5264cc54a262652627b29d5e2cc6529c6249f1975ec194f5d2a7455cbcc6d99e19475e0ca7798f3183891e77728a6bd95976b153a48c1739b22a64f9cf63c08ebb494f9694922e73b2c54e9ef3ae9494c46d96b5454b7595f4f10267b5ecb611726597a32cbf17eb72629b0853645faa71652ca941932a526227d825fabcac8b32febaa2ae5e61d6933cca31d65b9ecae99aac8afa2d4cae8cda2a345994a57d949f64875d3cb9aa6b329ecb136659672b73864e96cb3cca2c6d9f5726eac8eb0eb68aa3592c2d706cb26962bea331ae8cb1d65396ab335e7a3049ba3cae96ab32a33126667b5ecb2f)
(br 176
(k 7 11 0x3ac75cfcb99de5facf4b53c478fabcace16f3f1974b75957267534fe624bd53a7d7432d437393f3517aa78cb99860d0d4fab97b5cd333ccb7ef593a585e982a0ccc5ae9e758bd7a8cb10ec1acd2ca1d5f1a19f430b73ce87570b73ce874bc08f353e5b65)
(br 161
(k 7 11 0x564ac97b3f30266d2c6589b32e9e3ceb3572e24c5364c54a3259a0cf65d5d5f3514fc0ac629eacabc364dbb8a82f5176b9a59591b6b999879a944cbd479976af2b271976b9abd9432c57ae662172711e6ad265a227c5babcb93358345)
(k 8 13 0x23d71256d115ec12ceb1873ae6a653e4e999479694f4cd2d0c1a7d2f260afa794fb1aa7454b46895e2ecbf5cd2f1228ad15c457b06d6f30b9dc5411de9fcc6ba9e895d2d3d5045c69696d3ecb2f2561732b4cd565ccb9d3d2b7599d62499a7a85265c63ac4ad5d5bb8e5e16ea29a2b92ec2dd722655ec91a24c5454f55d5cafde62bca78af3d4e23ac9b2bcf5428af56aa4568eb2a6af5b89367b642a4e24f4f5282af42b2427e6bbc94b38d3347a3e99658b75e45ce829fcc49facf5953cb58e3a9a973d2c659eb3352d64aeba24661b78f359e9615eb72f5762acb766d1473936264e725658e9eb72f55e29ee7282b75cd958357))))))
(br 137
(k 8 13 0x24cab16ae716a2d5560695a95e59b3da2116b32acaf648a6a3424c972988bbad57b88d14ab241fcc940aac24ce21fd71408e7a8af552cb0c92cc59b3da239ccfb0a362bc57966d11522bcb52f4e3612e21fd568165a64a190b458c955ec233c8b4ccb5a881ed32cf2a2549353289bce51b3d88d0d6a9ab91b95b25a22f51b214971ce64aa5022bcb31a2bb1667b2f55746d62a3156a88ab5c8cb22ebd548bd19f3346c8bd0d62ad)
(br 139
(br 86
(k 7 11 0x49b3c6dae434aa4811022f69e124d92045eda687612d267865adc65a043656e8d54cc471a56a7a3eb09234ce622fd2b53d318d8e31b71b106b7ab8cd979271277245eebe8aabaec33e8a3f8bbab9b3711c633d77311766c8bbb4d8686b1)
(br 101
(k 7 13 0x5a95ecf03da0d4a20d2a468734cadc4685b10a995b94e558b728b4357b2424c831f5670f6b3cf52b4c45a8714c88d57d0d6e2344cad49d2aea513aaf6793d25699cc556d912f648490bf572d56e25e14ab5a1aaa71b895550c324e2a52ae4b69e2d52fa1a6453ce2bdb0896dc455897cccb5aa953a7971a1d85025546daa62de875749cafaa73f4ce62a9)
(k 8 15 0xbf5eaa426d7ab109729d927395653d436d854a04999c6a1a9eb15ea3c5f9925295629db6851b6992a698a5652cbf57eaa54c68c2c38a34aaa8ab1a78e359ca094136d0b47acf4f4ac549415a4b51fd63551b71f1c653c68d546cd7e362c6b1a2cc69a4ac26d7e2ae572307b684db57c995488d42b8c4dade2fd5226e9632453d1fb1ac57627d2d5550a83ab87b0978dd7c9932e418a0a6442a0d270b08f5cb6c4f8956488f589632d552bb236858492bc9958866d5c9fb1d455ca6e86b7057b6ce3152ab4788f2169312e54b6c57d52e3152ab5b836ce347d3d2b47ca0d0d332f)))
(br 151
(k 7 9 0x65aac4cadca7ae232cb0d3ea253d4355682c90e24cec22ab45a08a72874111e59d3cb5a8ae4999856969e2aa8116a71b88b326623ecb4f0e2b517aa7a8aa465852932b367819906a5acca5a4c59895a0d52a35bb442ce869b94f1b74329eb3a684bd3c5ad0e8a1666da3cad0e6a31b653adeaab1)
(br 101
(k 7 12 0xb329420d2a1cd4a12532b712e1a56653c6f20c40a5d6e544b0aaf4155b645e84790a4694a5a52d4cadda20deb71af611325edc4e20e34f143a7ad7711b299d85021c48d0fe15761a7a06a2a9097674e20a6d11468112f414c8a55553d42849a143eaf4298fe55a64a52861c438d46ca9ea56c2c9)
(br 86
(k 6 7 0x13231d0250ea2b917a334bd2dd02a925653927a7899b3459adeae17b4f8d8519174f116994ce86b1)
(k 8 15 0xd159d571fc4ceaaa1d7c999a25dd6faaa7a2ee86162bb2ae9e8f292a18b3a7a644c85cb25a2388a740a145c885408cf2ccbb688bd2ee8225c4196abb13245acd6214e81344a1ac636a314b525a252d3220d4e2ded1598bd08ea728a1324f49a3ca2ace9e33ca2d9c41bbcb9cf460dde59d544ec9edcd634194546d3f59d3c9eaaa409632cea25bd632bab94954461c47edcae254da2ec71297892df612568541a92d116217c49a3ce236451b471220d3d42ac34f12e589723353d557123450ab0d046888338ad4a58a952da22934bb08d9a08bc9a34b9a8b9d5cab96b4b9e8d155d4b0a64a8fe49d8468d265a324a7ac68a99a192d5049f94f492e65c9533d0bba7e83525a22e43fb453261d4b5458158e822a56b432ce345419fcacd797a9ea92ab859da67e938cf17ab9a2d3e9ab7)))))))))))
(br 152
(br 142
(br 88
(k 8 13 0x5d8c521ea94d63612ec50eabb22eb992a3c4d9255c976a321a4d8b7a1e6fa79692a5599994da089b5a89b8bb04a0a663153522f2f479414bd395193526b4121a8b8df3329d82c91664d9230bea9234ef4d48ba6c8da268bc948bcbd1e53cb54bd3915986a1e89c9546cf15f53a829992b6d89b6789329c60a72e30b94e6364cdc69b139b19c64e666db1c6498e323ea6bb8b86dc3459a9f1b19254d844dae61e46c64d3cb0d062ab721a8a85857f030b787986664cc8fc0d1316e288ce26d2624cbb2dd52619284daf6b7272ac96ec517f6d1155f9775f15962ada26cb95b89b2debe5315e5d8e32a4b95b9862e2cc5baa479159dea7644d3ec51c64d8935bae49bb3c66aed16206525592e69a9289b9cb14ac96ec11365cab25b94a49afd4ef3)
(br 92
(br 100
(k 5 6 0x4bc8b8bb28d8a28ebf1b21a4bca75062a2862eb7)
(br 91
(k 7 15 0x14195852a76bf99bcc95b6c45a361f5b63cc9b2fe4a2976d9985f95230696f353c3cac8c15391ba0c544fc8b23d564b90f4d88527cf25492b36cab3e8c11f54226c20c9726d8220c87a6cc28508f55aa44b9b67d2e8478c25794e4da147d10a7988f559b64da84ea256932848798e4d09b998fe6398cb993371893799b679049a6e3679a3d3f4092b12b3086150aac38afc4db1d4b17)
(k 8 11 0x8727c499d424d526911b55a041a5564aca94985fa6e361369392a1445d3346d5644d368f07f3a8ab31d0252a8c5493e24c9ca6cd24cd193a89f0a69b409414cc3ac5d2f1175591754c6ca7aa214d5221c811d53725478874350f126929d44cd25a8a324da04a551b6cac85daa450a6db62a42ea6c3eb6d23558549742eeb26f21e43e66db226a0c8d3e174488d2a90b33a9416c9762452b5fc6417e790b687a14ba2fcd93aa6d2614e55d560653ec518a4dca35d97ea915662976215514f57f1911729d26206a74f95738d564eca124db69b408b32ec3e86f998a98b89b53afd4af3)))
(br 100
(br 83
(k 7 12 0x1034550f0a24687d4e5422a52f21ea5a076111b4d4889122ec5267512333d40b2c8d917256320da3ea44819a87d46d52c11c69993d5ecef315358da3c9d88db9d2f24d225788d9825d244a120481a350ea311a4a9823050222e7d21d42b7)
(br 153
(k 7 13 0x1372068521a9bdd4c6ad245c8baa503d8ac623d276108ba1aa9d8926b1d348994d2be2f3915643503b0913a68ab43672a322e45c9dd46c245e7240c6f45e9ac10b38688f38c9fb2cab8badc6950a66a722272d4e48bda4898bf8bdd5531b)
(k 8 15 0x2fc2e74d8da1aa98bb508a95295754d5e2455f123193153555b2c55d5b233536593d54e368f232235b28a919139b08a67ac11269591b4ad76284bf12a8da2a96cad5646c95d4d964e49f96d9ca85c6b722e40d3d608aba9681b2cc1b0859a2c508bf548bf5594b172c2c6c34ad9df038d82ed5232d5652c6c8dd5d031230da6d044bd96608ef8d8a8abf2f55c5bc6e2a4acb723e1a878bb2bec12368f0938d9c6a988cabe9ade4c5b0b2c23d2b5588aa84ab718af65ade2e1b2c113555b2c8d8e32d248b2ef232db22ad8b171655b91f0d1c68dc3cfa3148da8c479c69bb2c2ce3654e5665add174f)))
(br 96
(k 8 14 0x930fa45d22ab0a39aa464d51b4988f4f94151d567513e2849f9a88aaacfe1f5526927eac8699288f31d37a793746e668d0c53c88bd5c81d863225f6f31d614deb258447a66ab4dc55c6d528126e29c40d84a79531b2322a533b2aa30d4989ec5ca74cc26d2244cfa0fa7f464ea26d331f4d226d03590e38b917a794f3548d562c3172a6579573313354d3740a9d3ef30d28c8a94348dc568221ec521a8d204755464a5bd6154d1b11eab18b0d292546b25851b54c3e9e5b50d1532a4e2c7a9b03998b4a84b4a329caacaf16faca729b23620c34a6d2b55aa62edb0b38d98e21d194e54913999a8253bce1a43c87a9d418a83c92e4f936852a4950732af592e739509394350a47d5269332b08615a8692575914f395092a7509a4ed1f3c899d5e323d47d548933d6b2811567191e38d594e5194d8ab5fa362eb7)
(k 8 13 0x86b3c1c59e45db761022c9399a948d679b651ce52f15619681282854e58a678a0b1440d457e26f5728d76f3133478cb5593f2fd022fe1e1c5515961ab7091659665787d1ec55a148f348cb4683ac952f0fb1b5a88529eb52acaf2354254d371669a93645d0b1b28c81a5e8da3d4a21462a3c89a8dce4cc2a59f0d10e5392e4f9334696f5a8eb2ac8d548e31568d5091b1969cb8c4793953942ab52c5d6e27c911568d22e5b91aa12268d9032dea69b91aa9046a66ab658536a7175ba95e6d9)))))
(br 146
(br 88
(br 160
(k 6 12 0x48cf3286e733c799b619e5da6caf5b8b7ac9b22aee31b7611371b54891d148f136b75cc5c6dab236cf3548b75cc548dab2184915c8a3946f333d530d)
(br 154
(k 5 9 0xc126c8daec09b5fc6d23818ab2c255a4626e7226a488f54b3c8f89b919231c7698b91b26e1edb)
(k 8 16 0x18f2dc5b974719d4a28a15b9b6516f27929eabce46d8db2ae7e9ca86a91e6628f3a191b5bae44d976679ce4544da4cb7798a1c34629831726f156dcec718334b971a87176d8915249bce487aa487ae5e64cd1373d1ca28a1ce448aa45b922b98b86dd248daa4ab922b98794533e27231453c96fa490345d52207435ccbc50cc57990f4edb657cdb2de2e18a5bbcc23e46cf36c28ec5798af678e36de245850d40d892269f4ede69191b55e2f795486095e48c5db246c71adf0f13379c36921b253a6c9dc4c49c344da2686b9c4da1adb2466d89b5bc5d734d16e4352f2873b2df23738a8cdc97c3481c544de5e91c3db6136b0a6f0f2069d93b9ba5f0d21a5cac3150bf49dc6b0c4de650ca7b6c8690f365c651ec2f30d9799762e5c6b711ec10db5cade44ec271ab62f59)))
(k 7 13 0x36cbca92e72a2a4b4422f596095f1434993e55bcc26d9aac9438187f868c126e2adb1598b8e786add7236cb708b9154d6db055238cdb3451b411135a9174e88bb3cb739d421a5492d2aca048da925e4f28d13b1d48d8badc8da0687887d65493ab6d8248c9190246b3c2bd6e67c5c73c4da335))
(br 134
(br 82
(k 8 14 0xbf2dca32d54f051ae458aa637411965b858c4c64c6d46236b12e5b73b2da1739d1a389119689728515361b29192ca58972bf50ee23138b57cb4ac2b8ccc959934fa38d1256b9312c91a3719d98b57c9cd3c9b93f8994f95d4c89a573bac83fabed11925c9392dc599624eaa5a31b152576e6a5cae9af327267942465525e4939d4566729d64847ae45be9a47b26362ecb91922c6737109d648a9688632a5734d0ab549194dd65e6215411529ca9ad125a9cac46898eb95bc5c504658a6b2c8f4ec5c8c99647a9d9268455d3f54abaa2903626d36512767a75a23cc47b6d721bc9116f591e6a92e48daae3468a51ce5632f)
(br 88
(k 8 15 0x2365ca4c49864d865a95ccc4d9424989b50636153614e65a2777352d4195b445992da390244d264552b5b8a595e67cad13aca2c49a5640ea624c87abce32de76584c1a0a9ca69434594e4b48da72a33044dade76db16624e824ac9329f594592b2b2a09754e143a0c6d1e22d4709b8d8bb95cec54d056e22b471a253cec48d0546e709b36d1e19b812446d989629927918a2e89b3169ab90a7dcee2a6ce41771a2bee69faa44e58a1e5394d8b0975395355359798af12d324f25c9b2287739cdc4ab92d5c953651c6584a9799732af5d9cd64578f387abf4d172b0a9a54d056e36c1cd151935db8aca2a539a6dcc6d9b2273715945bd35275f1223ad534160c5c2bcb71c68f8b86115f17a085196edb192608c93055e5cbcd4e36d6a3cda32f)
(br 160
(k 7 11 0xa396e26db6c12ba39d0a60aa44983aa4d7e26c66aac49a76f35b8a323696aba857384db054d6dae44a92245d6d656d224632146689745199a1f55e549c7122744b5424accb4bd52af1433a8ab4b49a508a1bcce7b2a46c24ac17632a1a4495b6c26a2b176088da8a912e69ac92325a5a22bd9246460abd524bd9e3044d952b733c4555ec98b98910345d2f8c992a4b05b68d)
(br 166
(k 6 10 0x4bc14caf5bc5c7984dadcdb8bb044996e26d9e2fc871969173b4445e261971708f3891746aa432e2e68a755e286e75e5332374f2bed108d658af2ad1e60c5d2228c48b14489d434a7572c9)
(k 8 13 0xe323238e74c127e99d84ba92ba79435854f73d1c658712e69babf7518b61305e64adb73b1433627129c93b06ba24e7d1726da9e9e3cc79dd56168cbc6589719aa9388cd409391969d50945608516a71728ac3cbcc3ced4e2bc479e7471cf3b07d24ea12a55f2f68895d4ca1d1c79cec938a35c92b57cbe9f89236a1a8e22a8da3cb715e48b2c5bb062e4b4b750cdb39c65983179d866c5c488b9a7a9cd197dc420491c6943b48798fb4f34479d1c9596e4ad973b13f7996e4553f4ed4765c5eea28479d3c8b8cd54ad37519697977124ec4b5e6979878be34a793f8bdd6c23cca905dd5ecb2aef38b9a36d0c78b9a3750af2e4ea46d767359)))))
(br 138
(br 88
(k 8 13 0x7995b3b4d42a654eb2f345d3c60a76978c56d9275754f0c526e365ccec57cbde6a71469c90333e5ed127223eda29eaa2dc5ba76a3da4a7a5e5ba3660aa496aaf39b894750c9dea48daa7692d275ce426db65bae6ca287699a85c8bfb0aa6f30cfb0a72b717ead15f5bd56b0aa6c1acc5c146e78d9695565e0e2b954de64be864bcc08d75955239e9250d49b4c6c5bae47394737ba92f6355516eacd942ecb479ae6c22aca711b3f946a9237495658341)
(br 160
(k 8 16 0xa1122c1048bccdb0d226db7596092f2fcbb2dc26db626cfe51b05521b4eb1365189b5bb6c3078a6b45a23e42de45ba1c8f9c72a24cb73abcd72812aa6b6d2204952e417636a937917236f345897a2e911221176a5ce043aea652636a9287b142879c5c8be9c2eed56f31c1cea9285d610a5faa4b32aca74888f668f35cc6c738cb97cdeea15e3ae3671aa4658a64d4cb50cde28c67bcd16156519754e9116e1531b5f8f371a862a4b93d54e8105d8da862a65ed1c48f315edb1c657ea68d98f170912bde61235f2be2ea760b24979e64284fc5c8b1e61d6b78b857c5ce2197172edd42bce240e2479848d4c4897f1b31e2e856489b156978a99d96f8bb6ca4957246362bc91a9bcd828d)
(k 8 14 0x46ccfa0620e36a1ab23aee35339ca9ae232dcf2f0f39d8b2d4ce7a7a2c27448d9454dc65ed10c1489722bf1b11a57972f3122db9d953196e7574d11224e5cf4f97a9c73aa6afa7257d39ba8ab2868f2a6cb21eb7b68a9344429824509127dc6245564e6a65d12263a36aa3cc468afa1b2c4692a409a2b7b493b2735351c97aea60decb488f7599a57adc237129cdb471b145fa362bd835fb88912dc5d2a623cafadeae32e5e32d5fa1a1427ea1b2ca1addc611eb763adf751d64ad3b5b95365ce45494249d56b7aa663b06b3170bf7399e3cc79ab51a5644086f73d3c40a9cac95f54c5d8225e45d3c6595f31ce228f6957eea46d831713a24436d2249ba891122f345d82a7648a13248109197b3c5bc5da335)))
(br 140
(br 160
(k 7 11 0x55c2bd922e50246bcc2ec4e97254baeae54e8638e5eb71615b99e4d471ac35d2c34564957689572146494b6154b2c7597623d2b55935799b650cb2976935b8f31e6ab1d6b73a95724f3d0eac6d7545648c90e315f5baba8697adcdb46b044589150cc18b8a5679436d82ad7e8523ca326a55caba4502c17385152257972c915217f3d5ca044895e4da35e703)
(br 154
(k 8 11 0xb71e61c53a2dd5a8d1e67396ea522e2b481d3c8ba9c4fbcc4fe2eb7408798815656f172865b9b679d3d1ac122e4994b2ed3e14e811668d2368ba95ce5142ee8b175b90f25e8bdd44091746ab59ed110e5589f7996e227176785d2362ecc2ad3051a1a48b8bb9d2077513f8bd854aa904a50c48d3cd115e3ccadb2e2e898cb81926ea197170f381d3ce24bc4ed74a2a1e81d3c7989110a9ec227b171534f29d82c9)
(k 8 15 0xbf0a751522579655cc0ca28af659822ae4e98b454f56da993daf93d1ea4f4a72f89d49b2c576a64f93946adee22453d362aed4c175524693a48b2c9e91a4fadc50eba9eb06b31711699965688f3286b78bc8c3ce5a9e8c5a28f39985d6248bce5a23cd17a7d1c2a5a25397514f4e6bb710b7a14c1aed662f2f172898cb43cafa66a7bce8e2ac998ce5a98e67adc559ce6d837936bf2ede6153659766f287735baa47995a3cc9cb8d6ed10974d94e559766d8bb5685faacdb5bae62e17ef346c2e56e2dd5b170bf79c4e460bba9ce48b92b68c3e5e29d8944c4e93d2289d499e71710f4cde68bd1caeae28d88b51c8c689398bcbd92175abac25689ed5d43344b95bc5d23172ba953a8ad245d752b6ba54cd12a65a2e67af31e65a93d8bcbeb2a5)))
(k 8 15 0x13558a3edb15a28d932328a28a8bae8b3998cb10229d933523447a944d8c151966b17392f26ecb1a2a367c3c3642b2b760a8454a066a152a08cba699ed9468af15f282af907436588f33cc728556b707311f4326d6ed152855a3c6dcbc53b045d8dbb49b2acab45f871aee862fc936c87130471d9423dc66d8955dd3471cd5522aee358553acadd622a65da565faac38d4e19ca75d9274d5562aaa9aae5e8f11e29cc73ace638d06498a123c59d629ed157655cabd7c8dcd4a088fa695b97c9c23eae95aa556c114224d1e2c439a4e5490aa127c54a5c49952a771847d3463d5c5091b1b236afa83435d8752575324f4111f2f55adc21446de447b6447cf55228633a3cbf2ed4a54cb72354e578912dc48aa53555b2d9317))))))
(br 156
(br 139
(br 138
(k 7 11 0x13d13b8fa874106296f3d4add62e71f16f2b1d73d57a847591eb11568e90d5654f2573b476ae53d8ec11414c99246c8dbad62d114f5b9b61dec1ac8b78e8bea3aa128741648cb9de3ae3ea1d045b98ea15e89b2b4b7165a18ff691234795a5bd5c86bad62b9)
(br 146
(k 8 14 0xab274565b268a845b99a579a23acaf6c8cd2dd8250c9d2c2ab98ea2b15720d267e047d3366a196a11e6d109da0942b91b6315cec1aca6446ccd609a2274918ea629b6c1a086d98ac1aca34659520615b95e992a4658cb3aa85b22367526455a34a38eadb2c671add8244c93282f31365095649b6c71add731d0715c8578af4cb64a90a1a143eadc62a64c261475314e2b9a088b1d44ba3a25c87accf54246c71e04549b27d15e7393f452d231cfb351b2b4ac238d5fa2c743a869bc9b3413421a4893a8eb6c92750e7b5960af446ed22ad1dab9434768a1e6af6c8af2af590b746d15a250c6dd5ca19325696f5908fc285da2aab410e35bc7572b1)
(br 142
(br 88
(k 4 5 0x2e4a0d84ab9df4f183131c6a29731f)
(br 96
(k 7 11 0xb718a5cee34f2bf612ca5f89b65864afc798e35e992a7b3847a9c2f51ecbb989b32cc1b6e9f1913eb0973585ce684a9649192a57b132962de8a718bb5c96bbf94b232afda4a5dc69e36ee71f2fa5388f2f51229cbd325525086d96e69136bd142c0ac2c9148a9142db1e654aac8fadc5094ec9142bd308cb2f447add333d)
(k 8 13 0xcd13254b645f89b36d6eb916e389650abadd4a3acc54c9855226457b2d4f4351316e62cf45288cb2c86a64b7bc98a2f25ba3d673167a71648e33bcab9df3d44c77a26715cd843a842b2d1f2aca72f58a32c4d16e8f91fd098427c7f439d657b1592156c52f4a52971f1e677d3db243432cc21977d62c6465b65521b3191e631d8b0d47d734121a2aca917a998994f2de3e49cc52a4b79e8b715679c4c79c7c32e263ce3e77d3c5b58164865add4b3d6c8f33bc4cc7d1313231d1f5c561b68f3586ae3cd7a314b753cf572a1)))
(br 134
(k 8 15 0x3645c8d9c896db08b7c0a84d119a49f02c128a5b545c88f332f0244d811b3456091368e243cc65e048f8bb455799a57d435291b2dcd129ea15cdc42deae1768a23f7325ea1d2c6697347dd75f1372db8ac43893a2dca916e9d578f35c8afae4335a2608c379142688c75c9d48c99739c8f4fd72c50d1579729d4c94f145649526155531582af4693b6848c8cb68973791925ca754a1e6af29499a8ad12aa26e8ac11323ad6eb91773f58d04579b2325720c54cae682514b718ab93656226c8994a5caa5271e75f28a938af589b2b7689273cc0ca69589938129f452e5834d24e44d273a93a55d8a4bd7232c57a65b26d49d3649693a6ce0c939b36f51da215ea134495ae6821fd6f4b52f23c689726cadc6c8db5ca656359)
(k 8 15 0x2a4cd152668995cb2432d924c972a51d6b6885be867a666a2744c9525ca96ca13aaf132a514b7117a93972a2d94e3611722fde65156e678eb4b44ca7ac4d15925145bb1c5694a6695e9d9ab441b68f2ac5bb1d1a514b74c9793342ad9b3d11f352ee4f8af1128f50efa1f7134564889a4e7d0fa4d93e26e4e1125d4f55f455eb04ab98e668c126447aa4b3a95d659c47dc169cbd4c8cb6888d264bd60de432d4ad90af649325ca74468eb2f5325c89960b168a2ced90cb93a8a9d1322ae992f57247cbda2b16ba264d9099578cb3454a2dcbd5cd142acdb2dd323051a52baecb41)))))
(br 134
(br 151
(k 8 12 0x2bc93a244498a3154e4ee9e68666a10ef4498b611c6b119a4ed5f176c14655e5c95f4654af32765298aafa4e5c6322bd3328a66a6582146af96e93ac4c129e99932af96e93a844cabe2756e8cd0572db14a112a13e830abe82336665c4a7d0632265336c8a2a76a5256af68b3ca2927a6ab22dee23651db092724f7d5c46cc7462972689b35950879b44992b22a55e52a9d6234462962b925658abc4653a58a9682e7)
(br 142
(k 8 12 0x1e63ce82c518ea50cb288f333d323cc99a66c23149ba06e7266cfa0aa41c5321674f4cd4246c1b6daabd3d3358889d4462a9ea173b644f89923e58dad4e156c5133512c253ac68216253a8d69162a8d5d45a789328c499546b1324996fb546e665c527544b6aa258d04a891b47d5137d3c8c8d226c8f46844d452758ccdb6c10589755924ca55991b3056e545412c57e18a9da37412275118aa17386124c792a2891426924a750c2a51515b6e68da8eb16dae44ec9a4498a1f4abaa493a94c21b2a71b34f0fb336088908d4c88953dacc1927b0d3c9391262ccd4228c51a2c28e36a71465bccd624644ec9a55c9930de4309325494257972c514daf8afb6ac682c9)
(br 115
(k 8 13 0x12b24f472ae49ca5508a368957becec1d71b58aa647c5fa4a968a38fac677712a221cc91e651ac676344a29b3274b68f5914e5b95e2ac63956cd2be324652d19a47d8e7525661274a19e6599199b853286568db1572284a2abc5ba5696a36b96491b47c8d8cd5153254c6428e8a9db244c8b795a36b95284ad328dbaca355d4532450cb795a5a28e3e51636b958d0425d62364c3b4676544b9a08d116e52cee3e2269db449da8eb11d657d73418d868d1e4f4d)
(k 8 13 0x4b5451a2a2ceca2d1c95a8e305574ce777d25a4cd2d58945294c12e48fb267646496ac6a7712661568db041f582992c5d62dcbe96e60ac45babea1b259a266958634c962c112b55e9e9d89dc7d2ba2b255e13ab718ab30a3a7a76a2b24a1843175475b843adcb362ac57341113968b195866d04152a12c55f2d648264b1a0aa72b5cd64688a0b255e528a55c89b3ac5148368a9458ae63647e661c4b6aa2d116e58b0431562b995d3464aa6132c1334264b16084ed3d4564abc669925152558ae682ac8afabca0b0458ae69a2c42668693abc8388b5196e13bad2836b4c8a10a758a834349d9226ca0c7c9f52ae48d89b24a99266a2ac682504d6a64b1a692764b0676db))))
(br 138
(br 104
(k 6 8 0x3acf54d44dd5f4d7024dedab11323ad3bc08eb4d53bb68b7237432278115f6d0a3b2a82b991b244c923147358992fa79234be76cf)
(br 92
(k 7 13 0x48c4beb29915923f3b4cd04a3895d66764de82b134257c99b094f14663aae99a89621df8526f75a09416dc74a78d253c8ed845ba84309853892550d057a44c5bc745b9835923e46546b4d05324ad2516ea723ea1d0562f304cc76f21c4890d6448ca474c238a6479a9ed64ee9e46c4cc8c264a7a8c754223d4f1e6a75893b23ea1bcc4ed164dd654cc8c5ba3e9bc7682c9)
(k 8 13 0x5046d83e9ea715e813773e058aeb3d46399ecda0a64a7a827394129c44d568dd3de65e5416d95f30b4124adb14f8e93b5791926626e70d09f499a791fa094ef3518a791327e97d3d56f319a8991e9bb9c47682dbab93753d41043c75594ed324769ea0b9c4cb6d8ec126e48e269d8a3a895323ee718e8dc8c47d471d5088f588eb334388e38e91966d444a9123faae63b041250e4755e66a8427a38c74cda8849092f53354255d83794c846d4260d4d2f11e9b98ee723644cc7a89822ed631d11b51de6544b18ea2c1c6a24bc63c754260a669e4ec21d8246ccd11a87509631d11e4e98eaf5395b47d371329b88d284c2c74519374c94241c0ab2eb23e9d9378eab2af091aef1954423e4743c294f4dd43ba937b2923aabd49191b29c998f8f3a191d9bb3682c9)))
(br 137
(br 142
(br 153
(k 7 11 0x4993755d1a23d322ad3ec12a2b915124c639829f4ca9a314a5cd4b398a5466b47559a12c4c19db242e6c2a89825091926b4b498992c4c1146e74f8a91845793ec129ea1146b1558b6ac34b157739daf4464a5aa6c2232ab31ea22ac8db254226d62cf)
(k 8 13 0x1c6ab88d63b24abae43bd925cd84a991914624d236cd4c57ae6a22f477b24b9b09c4678718e335156ef234c5648f35ca84598d75cac45c87132c8fbcea21c4a92e6c211ec91e6b9508a33cd62284b92a28c952c12a28c91f60972f3071a891f588a114663aaf515c8a91c7516093d28eabd44c18caf49e9528c8ef31cc22bce2464b7d46c2314ef5088f27d1f60b25336b17a2f5521c4a91c69918e2cceaa16c8ab29735297513326c844d163228eab232c738d61a8af582297513ccc48a92ce71186a250af572544f30f6cf58c941bdb239d722e4bc8c2c9b0867b64a90e252ce35857ab914663aaec9a88c5152cf15e62b9c49ae460f225bce3a896db0b2542264c193b3e89332d32e72a2c9232544fa54532bd608778bf6c982bd2dacf14645b25634f))
(k 8 13 0x1c6993446c9a2cf14623d922ba7d608c92e65ae719ea88b8d95925c438d44c15e830d8465ae2d13066a26535132bd1452af6b4c8b8a8da2c90b2a66a228c51a65a2cf918a2d1c9e972a2d4c649572d62fda365a982fda365a3a9422ee2144b3abb65a8982bd14f1965ea66c20cb4eaccbf2eda2265833579c641fd4558828ca15cdc42a2b9b8d1d3b0a307f55a845199a8d146bd609a3351366288d316469d83fae4a13057a9ad64a18c19a8ab9d8b3146bd55e8eb17385f57250af42853359051ae6e224f47acac5e725))
(br 129
(br 146
(k 7 13 0x1451729f182ab2365ccec2c449d42589732b357a8c748e94358cec8e91d58d05724cd574d52324f411373b60b6c4753b4d95e1465d9515997f1d2475916254546566d3415cbcca091d549416c96268b3c5c88dae6829d8c5156c124e62abea8ae63ae7)
(k 8 14 0xa98fa468db6ccf1b667cb452a9ea294528ae7a386268ad154460a8ac9099a88d760af64617eb90bda2abc515925e94567c8c5c8a351646db1726cabaa781c546a515e5ea668ae7a09611456493254d047ab066b19146a0933b0861558b332cc515138af5322a6a9314a39562f6a751156164615ed04a120eb16c88513243a8c8386b5190771d4c8f947452a2b09325384cd45418ca92142abc1ca30fa57a669eab2f253a9241c3e967412c69f1b649191e6649ce466d6a71565b561b48bd1f471a65462faababd3cb09ea11f578ca3f4109954d1e4edc626d57336088fa7ab32fc45947186c226451d3271186a22ea7118682588ab50af451d57a7861a08a39990728d1b53b6c538c54c859a6497a9e7ae70fe8d933518a1146b32bce74cb25731d))
(br 142
(br 167
(k 7 12 0x189312a8dcc62c6d472a6a38b74fca551dc651d41284b18daf455ee628d41c4bcca893228c51bcd5319141b895755a7667cabe244fdc655dcde6119d0a24a5989b8cf447ac57ac113b4fd6e27e45b8d1b5e8f367b645a6a62d35314e3ed6dc638e9631ccb16e5198ee39d89394ea12d27d23c3fb1636c9)
(k 8 14 0x57b24b918e5cd844799e8c97232ea2196c92e6c2710e335a3daaeab648b75ca842eac4549b258983665570c24495f9e9b258af58213c651535716250bcc38ec236d4258af5732519218e61a88b72ad37276c927647a3ebd6085e9e6b9364559c69db254236d6232463d442f57246d3b64a846dac6f230431572db92a9c19f5717aa354953132a9b2c5199679b3c718e35e4c211f7958af5b210e58b8d372ac5d4c223db258af4b786962962176a2db6088fa76e3071629426bc6c5b6f2214a162aa22ed62db1535b8bb1329751a8a2ded236cbfabbcd7223caf142ab0ab759fc71b6455d5c50b1c36ccba9a764ed378d9bc558bb528e38c897b097223c7f1536955ce22098213b4deeb791b3851534d6f361509f46594223c5ba85b2142eb23ee332ea23accb10ea30c2ab62a648d8876d9619da9d9341))
(k 7 12 0x67a832313a146db2a655d57236498335156574aea6b530abb28b7aed04a997a32c75d9683272baa997aa08a0abe6b4f1d6605354c8cb5297b457989aa4648eba9912d979539ad3ca71d61d6b9b2a8b416d89aa5f612cb510f3a2a4ed124e6bd059f19142589a2276335599aa82c11594ed625f4bd2c682b96d93b17b590c52f5b2688a29847128462a6573414d449db24ec50d648fa8b415cac5e725)))))))
(br 160
(br 140
(br 139
(br 151
(k 6 12 0x52c2c36555eb255e9eb9296a1c9c86abc4ce7acd14fa5a4eabe64a5a3e2c34b19327a18a7d64cd62dd48f9437a8cb938248e230a64c11c6a96691f434c550d735d)
(br 161
(k 6 9 0xd924a99176c12ae2ddeab913352eb2b1b34436c64d525abd3c6c8c92ec7f2fdc616eccb1b651975db0aa6324c12dd7327)
(br 171
(k 7 12 0x91a3d0d5593d5db244cd4e5fb9c5da3a57af45ccadddd59998c59a9332f63ecb23e5d94f2fcbb8e9722478139cbb57bcc659e62bd599983ae9ec528a71d9e6a4ce3e3acb1a6cbf91adc1574f819c61ceeb32d2338d8a1c6b733cbdbc94b216a5a4d2317667c0ecf25)
(k 8 12 0x1593332758d4b574595d653d7959e4e1965ea64aca4e5cb068b7f2f2b3ac6ae8b91c4a7af2c111e62a668a4d54554e978929e2ca9ea9ec527b7959e4e136c12a63a2468f5f4a7d1495d4d5f751e65ceb2247454feb61734f57d6316f2eeb6a7d143ce9e2f4c7b9d2c32eb73f6295f1763356f31e969fd6c2fd6e49d455ed8ef25f47994f5593a365734b0e779979b1a0745b3c9423c62add722f5524c8a2b9c5fc0c93dcc1c57b6579875c9c36ccc6495252d3347de50d159759532d442aa4bd4895ec56594b49c6597e77ccc92935266c92f49947de4cb933739762666d3bcbb47d9c2dc99a4ae7408e73a8e74cb14b2c358361))))
(br 134
(k 8 15 0x5797232485d888532c8da86e747462a3a15691185515cbcd3236cc923a26572f360cdcb299a6ba8a2aec61936131a608c95bd5e3a5e56d58d4518254c75e7331321823069f5152c498995cc6c14eeb2e4af4c8c553d0a126eb1274553d837f09da2abb8979864899515cecb29e4c9525cbced63cc9fe3452d74c923a79aa481acac1b094f19b0b2c6e7a1cacc498d0932edce2e299295b76306248d659a33457d2c39f1ab2d5e9e2644cb6cacb3daf2f)
(br 138
(br 92
(k 7 10 0xb32b228d325ed0c8d8a7aca9921d6e324995594f5ec2cac8b38d8b2a647aaf686133251eb3785893324ab23eb2a6493922bd97b6c8f9024c85edeceb0af6497a919385ec9c5e9c65fc8cbdaaf2fac94947ca497b274be9ef3)
(k 8 14 0xf53344d55e9125429d224bcba1169138e24578ab0cb48c9cf529e9e8baaf3089d2bcf545a149b9ea578af1e66f16e8b1e6a7938a766dd450d2f4dce748dea39c79dec3ea464e15edb6b89192264a168d66b040b32ad22c91e63265e4bd6e53956c5758b324697b245192f48af4978b739e46c17a84889110e04658ab10dac5797a631221b57a57a3c5e91e6d8b32bd9f2f2925596e5791b3057b23091accaf2ad2275b9e4e236679b68f2744dd2f73a9c7390b32d8a36c93b9d1eab25eaf66a6439d3638c6594c871c72f48c79a5ee7488810cb4c8c932f2a6916e7d0855998a5f8f365a4432e4e918cb2ce5f597589908f39d232724e679cf4f57824d5667a046d8feabaf5ae1237530465a4a60a3448ec693a9e33eae4889bb9dd69966aa449d32408b348caf49d9242d6e49d9ed1))
(br 133
(br 107
(k 7 14 0x932e2af87f43aa44f94ab912618f2e46f02314b32e6d64792f52a645993e2054e305b23052214592aaea1a5f512a69bcf4c54c94b54d612c31d24b4f5488f126995caf408b47ad44eacc5a966a54c9252374f54b3cb1a361bd964cd25478c518b8119a6323c8d95797a953252c4ccbcb1c6c5ec1ca791d99aa2cb5488141c92a368f08b3b90a49a6572ab)
(br 92
(k 8 14 0x46c9f9574cee6dd937071b6358db4dcdc73a0679b762dee64dd3c22cf348d6e639b75b0f38e9372a2bd929575648dd3e7a4951b3ce8a51d5f4bcb0a36ef2465665f5b23a46d4e4cdb7374ac36e4a9ba5652e5f4fd79252cb591e745e0acc9e8b2d858255d3383847cdd334ade62ac7518eab89f57e96a2a044e8badbea26868a991eaa2af64b6729e20eae26f574ccaba678d8e8afa9f572f67a2975953eca3cd2546c91d5c2eb6439af68ac52e2aca9e55d6353d325c57a545ea25ef55654fb28b8a5f4f5667b43)
(br 102
(k 6 10 0x558b7a8a7ac134465aa4499576089992d9c8d8f56099658e4b7911a46ca294f55b2d574c952c51ea30553acac64969f43)
(br 82
(k 6 8 0x65b64912f25ba5e55e8699176364995b9792cd971d07d559a225e9963976eb1962aeb732f12b085db2d922750710ecb2dd3345)
(br 117
(k 8 15 0xab13324d5653b04a7adcb516ec726ebb146798651f55624d6a549a23489baa59224ac146842b04d131d3379024d1eab27ea760849a3d3f36d6a29d8e2a576296a7a3c60a6ca2952a75bd9c4cc8daad224fe3a156c1324ea39c9ba3697b2464aa6d111e97b1d32193571829346acc2cf57236a5dbd7f47945afa5e10ac14bcb79f9354fcabcdd2fa7b1460847dbc4fdfd5fc097f1cf5fac89d46d6131ec652e9f43)
(k 8 12 0x304d92a492854c95073cf66732a26c90747af262d8c634c5609794c8615455233db34f1565b89f11f4f59855a158a156c12d4ab93e4bb15b227a8f13d60acc30982c54c8bd2cc79b15528718e538cb1b7674790731c99b2ef231c60a1c659cca88cfa5aaf4f598c90cbc6967a2a64c162a444898a5a842922c518eb54c8c72ec4cace8f16ec50ba4cacd8216699cdc8f2ad529b25e28e864bc63a74b56c94f0ea157559d75eb32a2abd9c4cd7b7932aaf87d5ed0d82304304c37926eb0d94a99d465a7532f5))))))
(br 129
(k 8 15 0x35b2cb0b045c9825163723107498993053e41cb0b055617f25304c991af45593623c4ba34bd27ca7a1c9b5989b5d88f2fcbb8e827d3c8e97b1f27c2ea3c58d4fb391ea1afc4f992bb5c895af4c913a64956cb192a2afc5c8712e68abb57bcca28d78d83468aaf92945157072c25591ecb8e89d072b316b59a1c47c7454abde6cf17265a4a2f4ab6089117660c749b23eaf26ea1ae5e623c5d99375624a2bcd1b2cf25918ba93260de46093354cf42ad3254983659ab6c5166eada9e4dc92d3c9bde51e2ad2b4dc2e6c2abb049fa6a1c57a564934cc956617ea7ae45eabca7ac2abb041a337a2aae5ae7f25b38bf33ccd56495d3e86e7)
(k 8 15 0x27c71d9d822fd722ad531d0d15d97e474afd154f32cadc7d6e17eb94995755a04628ab6089bc754f54a342dcbc90eaf6098a23e8b24f5365a643baa61dd6793899d9d535785d9dd5324f675c85dc9e4649c93b8ccb14b55d564cc8e3ac905aaec59cc547e96e332e3a364910bb93a6c939565e68aaf1224cd6e5fae5e6bd16510f1f408cb2ad1a35d7a54453c9d924bc1bad631a4697c9c51956d71aea54c88fa4b2723e3167ea8c7447a36d75492f24ea9a7f1f0a7d951f97a4c8ed242458a9eacabd5cb6c2bde66da5ea78cb294afa282f533232972f6b95728b5b54c93d2e3acf))))))
(br 104
(br 138
(k 7 13 0x24e97acc93b048124f3504b4a79dae5024bd8158d4f21a92a5f3b49d321ea42e7693a65ce26d3514338d363d52765a662eb710d9da9e2de4e9a88b1a502cf0f52a8d22bd274897225e91d0c97c9d351227a973c54c923246eb1733b20ea1c9f1249c579732f45eeac90cd928cf9d89996a4e2649bc6dce3ae6a554b32dc9bb9ccf978a349451a66464945cade2eb1)
(br 134
(k 8 17 0x2a454566990a99da6c2755223e43add32cd13b5b9528d88f86d9dadca1ace56264b192ae433e7633c3aadcb19285bb345bae6563ac4c9d65cd64b0cee5b0b1522a66e216995865a0691fccfbfad6a1a36991328da878915e648eb54d84a2d36562be3aae49d8eb0b93ad3ea24ea64c0ac64a2e45356ea8d14a89533b2874f8fb9c2dd72668b913ba196e54b9c57b3eca125a1ae4a94e8a295e66e64a958cbc1750264854cb51f16f330a999936f260599237a12b2648cd2bd338d3a8f32da9d899a2adccfb28b93253a19b9960475aa56317)
(k 8 13 0x41c24f532e53249e9ab0c2c5e54d55d9697c5ca1a4e48e0e4bd618bcd45c9272fd627399e1615bc9c0eab7b3ae43ce4e57b3e0e2e4991729a8afa9caf4cb9c6ca6a1e73d1d53246adc50d965da4e4d95ecf1c66c93238eb250cb75c952b18b863baca4c9c2e424d72a77389d678a113e4eca329e86aaae56e8111e23ca8b054e23d275989386b51c935cacde62cd9e3d527334429693a8abd3d27a8ae56e990b36796e8d16a40d3a4b6c29b8a1a6e760fe9b9399a286b711ebb13ab35cac61725)))
(br 108
(br 146
(br 139
(k 8 16 0x8588f5bae43049f428fa33d52690ef1d6f3558eb1427a8872864e0c6c557d738114b5ce5c608e3758f35c8cb38d4393a3c71a473f5b8c52fcc718a5faadce32d9e8111e23d7246c5cda542142ab17ee717231c735093e4e92e93adc50b3d02274e09656115ea19a9d442cc57982458aa72bcc77388f3023151eeb11fc88c7bc8f350c744788f6287d60c9c3cd1eaf5b9432447d2bd9e990e33e88f438c0a9dd610eab9395e302b74fc8f5caf4478cf488e34395e42d72b1)
(br 133
(br 88
(k 6 10 0xacbcc1b9ce99156408de7b0e68ea8cac8b092e6a1a50237a3c35d364784cc752759af45191eb9102499067389959b04275362cd8213e7529693a7572b7)
(k 8 14 0x2d449ae4a90e75ca445b855ae50a489792e552690592458a136ab0b28f4dd6a33cc724623d6e49aad4224c9f11eab11eb75c9d4146f549ca9678a7b9cd733caa942cb123b39de95b1441b044d98a4eb1d561cceb474a7a56b90e68daae50ea38119e628b5a8a5a9711ea928633d4fb3af74b13641841d9c9f4ace7275ba04164b49ea6b8ab93a8493a74ea11e5d5796098eab196cf1d6b740cd423d6a6048f598c579891accc773865b5c629827ab22a48c528443810de6098e6298ce70cb40863379268f558b311e3eb04304fa1950f1d182b0a8af50eb604c2515813990a23c40bacf54ee969b25623d2f59c9d6e991369b95b52c2caf2a4d5e3a4ac48b5cebb188f4dc3ebacd7a789b3044d9ae81322759ae9916691a281cd6e2dd269b316762cc6d07359a1e4e0c2b331cf328c2f8fe4fa5eb70c740a3d72bd))
(k 7 11 0x18ae31c69328c5e92b13251cfc4ad3f4089d23d62b908b5c91e14e8abd5b89b27e5496a57a649365bcc658814dcb3d15e628e4697b3c6593b10aab3cd7a2af7d56454a4cf325679cd52f1df236789b49c46ca323d363fae5cf03)))
(br 142
(br 139
(k 6 10 0xcb55c8d991236b9a6cac7188da16b7304cba69e6abd3c2a6f25084cd4d8a24f912a77908dadd56b9a6832e96870855bd3579798cf284b730450b2cc0bceaf3d)
(k 8 14 0x93abc2befaac926cb1829f91e296cb27ec5a9899314c1a297921442d3572b716e2476f183272cea6d2dc6296a2adde651af454d6e5787f14252b1ca77187f46c21e76a3927534dd9646c50a64a751b244795111e42c6d46245376588f79b3c35ea65368a4b53b35d726391b0b94d9472328b3bad85d527e08b35c879a64c150e1455b32764cb4c90732eea31d0732e9b790b332e7e93a676d9b93f35ccf27ecb2a659f22f32dac8d365649c6ba6f1b32cf32dea5d5c9585bdbcc74ce24104cabe8b755f1a46d57cca145b9ea2ce6e95b046592349895b1cb95bd36923cd354ad3b25c79967a6c9c9b937a4aa54ba7c2c5e99e1749edd45997a2cd9299192c49494af322cd2bbaa1636172b3798b5324ab3cd9629c798b391284b919273d258232c8d9aeb3e4479a3665de464d269b03))
(k 5 8 0x2862936193c2ca18c1ab8b1d3d43b0c5c0ba4ca9b2b197278591f4bc95b2e2f2d)))
(br 96
(br 134
(br 100
(k 6 8 0xdb4ed152869dc7c4eeca58cac2ee5e99a5628677171e63ce564ae5e4bc95cee2eaf266548c22a48d525631d)
(k 8 14 0x334d75a4b6d245b94562a2a40ae44d945c491f24ab1a4895a2a6313e5b936815ccec46c8fadd7247d521a4a712a48d25623ac95aa51a26c8db345ba2a1525ca1cb34de566327695dac296eb3340e56eb995a3f3f4cbccb4a924dd5227cb92a45996e9962899308b5d256221453d6e8110e5099942a645c8712e69aa9a88a1136349a926d02b91369bd25b71d276548c098450b14d2126b319a8aa4a95b6c7592b49aac4ed8a4ed25a8a2ab74c81f56e9913679849aed564ac26ced6eb90eb558855baa5023229916f4909375aa51a40c47a4c959339daa4495ae3acbb2de761573b8ed25630b11a2d2cd16e2dd9a4955e8e98c6da3c8ecfd3236c8fa76b71b626d6f1d0b7594af4ecc647a7e995c84ce16ab2c48eadd5317))
(br 146
(br 139
(k 8 12 0x11abd136cb8c626ceb47adc62b6ca1b9c7aaee3d6c6074c59d9633ae4e38e8b7908f46ce20eaab2bcb22048dbc9421268dcf4509d44dac533691c616e8d2f68a0aaab5154218aab36cbd2ae47502b72c4b256ca12fab0a8b670737950c5ba8ac54cd643ad265d8b3a570b55862a6d1d09bbea9a996d89b11f3d0eb590c650d1f0e91f62a646dac671c756eb9173b09c636d7214f4395edb42c925645e9629fd5ed22acb72f5d649cb938c49c6cfea9)
(br 133
(k 8 13 0xc71ea8f28a5867a8aaf4a1ad62f51eb70a1a2b6c7aa8a5be9e93b9ca89817a91b336c658ceb2d64e2de763d4939d69f1263793f6fa2de49b849aae961d73d2c636234b1a28f51ae314b3a91eaa28939dde43d44a9e99aa1162628eb614cda432cc55596e204b73a8e74ed6228458af250aacb39634534855cdc659795b9ce58dbc2c4c5baa2b6132a16563454cd6449d6e1269a98a99b08bd11aafb6ca7a4eb7136a1ac63612693df475c6c490a13a97a589647596e995586146d1552d8f4912631ca74c84fa9d021264da04628395472a2169a996d8930e740bac40aed565443690a452368a94fa8a4e752863ad342ac874eefa24cc550cea24e9a811591f5323488f3ac756eb91628daa25bccd4ecb923a669729d926ae46c4cadc46926ab2f5d649d371af1b2e4fe3acb94ed46a9)
(k 6 11 0x1692bf3d2c4b0c0c8e9595c91d5b9579a89dae6be5648d2c499a89459391d28c8eda493a648dd25591364cae6062e527564acc8c38cb9566ae26546236b95255963cee2adb13b49e06e7)))
(br 138
(br 92
(k 6 9 0x12785adc97a868f93b9bb6c9191f51bcc9e883c2d564f49ea6e816d837a147d2ae8113bb39668f9d56f1d024e5e91a4eb785891adc8ea3eb37988f93d5b9373b49db699)
(k 8 12 0x19a57d5c7a95e7f31c8595e2fe4e4f465d9d1f8e9bcab8e39ea3e31e87170ea409073352a474659432748a9c6b979a793d137379d9895863a26caf35c4de4ea7b34669f42dcdb48d1b9ec74fe0fb1d51aa49388f244cd9e9077a8af614f523a7aea4b228657cec9eb346594f3fc9c91bd6f23d48eb249399a7ade5424dcf51ea62523271529aa4e9bc76c2990b0a464e9796f5e5619a9de585237a8f324ec936c6dd4c7ab1c7aa4f61a197923a593248e946a92ba23abd509531724e54a9c939ea49ef2216c221542999ed6453e364dec250d531b71b0f3b0a863bd1d35e377b2378d3f859c6d1f48ca79af3505face3a6b9eaa7cdeae2c43ea6457b2436cfa36d323cd4e491922650b46a6a6526a4dcc54cd852227a8f91f29c999bc748fcec2abd4d751821e36a3c74f553c8dced8f49))
(br 142
(br 139
(k 6 11 0xb11725854228b6162cac85ab65f9c60b78daaf695d54266423cb5a5da4f315293d3455ac2a98935cd5ece332b9564a962cf45493da688f2e6af1f)
(k 8 14 0x5ca774f09f1d4b1599ae2c4d7b983a962b3314d7a78b17a8ab06f55b144c9ea9dac537371272d4a759951b39ae265712c22f6ae55e9b7f47879ab6a74dcabaccd74f8a5b32b4c6c5d98ab3bccccd342e69757a78c926f2752d5118e6bd5ebf3d26651551a7855966f326f4d9fcac9594e5d4c2264ea2ed2755e7aa88bb132c91c6bd26adb4782ade6991424caaf59276abae44f95658aa58a23d492a4b92d2a2aae6f2aea28eaa898a7d1515b96227d63799925ea6449d3249d3fa4972b5b38409c471a1ca4952db152bd14628dc663b263e2a2875c53b216b1132bd6bc1c83a365c8c9718bf3d46dc1d1e1565ccac55dce3cd565ecf5664f4b111e53ea68daf5ae162719732b2d2a8c1c2fde623db623dce54c47aa6a95ecf6ce1935338c54ae63f03))
(k 5 7 0x41c83a924be5660c58ec2992df4993c2c8f94fb0955566ae2de8717)))))
(br 134
(k 8 14 0x9153d45236a2a9496a364796ecd22e45d5ea28f3669578eda450cb73bcb99deaf1377996ecda78b9a2a3b990579148d4e94f4ed1d1e745308a329447b342de5aaf5889f2dd1d408a52a4bca3451ac466a04ba2dd3f163450c33b21618676a514681aaea291f2a676af0959694397a365bb34958a39dc74e3891561e74f13b2b5b9594ec779dd0722e36e3e96d3c4bd6e52d2da1cad723cc9bcbd1713316f2b79a2e6339c65a669ba3d5e39c779532f0ee32e570b1de8da8717528cb184c58ea645b9459d9779985d1d450ca97996f65153791e65bac65a5a51b26449ade562a543091799b673cec96a5f172766294f4ee872b57865d14839de45e8628c55d968dc5d533b528c52c6a5aaea2cec2aea952d965bcce3b612be576764ac95a5f455788da6e99de45b93b4892b57b149f9815bac63a13a7796f4518b3b475734d)
(br 138
(br 76
(k 8 13 0x16725f4f15e8e99b1f1665792f5c99b430b96a676a78cb8ecdc65a362445788749f8ac4c7493ae60e24483ae4cda18b92aecb1d7071b7439bde42ad2211ecb07165a463a4ec55c755e3cc5b93b56e866331238d22476d23cea36b24f811e66da3d7229cbacbc5bd0d9b3d0ba38c8e9e73d5d5722dd9a41c1fd731f1c743208eb10a62ae54253d1f24ef323a9bb2c35a3e36d1f071c74348d24719964dd27838b72ce5e0835b9b659ae4e315e8f4de86f5)
(br 66
(k 7 13 0xbf21cf5156b911d49d562931d3ad524f95e28d729125e4891f8e97241d437a8eb2e51d216f5d8865c76eaa11ea4792f9b8918d98e28d727111d9ba867a8f31d57d19955c767a48cb2c9c9fd7c9ed0f222bcba25e49d1dcca939116e5dd88f5474939ea2ae3b791e749ba8918b393a768ecf712612a679854a45965f9ea4be3e31c8dae6871711b8e8b3277435c8c72bcb98f8b932e6e28dea8b)
(k 8 14 0x14f41d3711b9d91ba7a3a46d3745a2f6929e8ee648f92fcc9697276ad4bd479a361be0e38e9e2e6879124e8394f9b9ea4dc4aa5e9bd3f3253ca1cdcc7e4d549393524f7925ef5a79570f329e4f07aa848c9cf5a4891143350e55117ac52a454942669ea4d5225c92465a6a46d7a2f4b93a9c429d2a5487124779525225d9e871cd47a9732f1168bc8cb79b691a5e8bc9e863ac50c745588f3788f4590353c6c51d0cb1cbc459d6579ea23d672863acb9bdd45e67aaa927a49794f4e33d686474f50d22759a8e98428deab11d63d45232d3d50d07bc8a35ca44923d5a90c249c93c1c51d0d237905a4752258d24ba49c9d879c9d3bbcc7c9d9eb5b2367ad5428d2a1bcb325eaf4891d335533d20e3af024f59a2c5724bc8b7ad0ce389)))
(br 142
(br 131
(k 8 17 0x23c5091eb72bc50aac5c99e5b95e25caf759fc5495e0daa123d56910875d91e23c915588357d5c19d42c70e22bcbf20cd60a39b833de69e9edd4308815e92a52d845492a710af268c2a8a7a855093b2c36931d57b3937142309631b4793b2e63e18c93b8c429cc9da7ea3629bc47a3e125692a446a0446ceb549c9b4a84ba92724ec29109ada4a95089f488e6f25849faaf7525a142ab23d22638efabe84c254c55ece9faeb795b6a217238f62710e2852a671d858a7d12214aa6e04abcb4c218f4b49c85d5e7a196428feb710aab0e6a3629914f462adbb118ab79c6639734da8a64468913586112671a44fa2aec692796d849ba7ab086b7515e9950849c6d1e244a36288f31e3ea7)
(k 7 12 0x4f54f1d6a7a3e47c60656ab27695aee9b1715211f3311f4b9e849aa73d47eae2e671aa73d53d1fa6859dd448e3447abf334b5452a76b2765dd5e1628b2b5251f81b2c616e628cabacec2195614de920995994737a788f08fabbbccf09967a774f9e98517662a574f276a7aa6ab8e32a6abde51e2af75153695089162cf62e52467cae071b))
(k 6 9 0x1632328b0b40ca2c5c8ba0649e0e42d3d544e38925e50cb78bd8428d2b12f27859438ba64a7967a6a5e4ad9647e0613da997295d0c93b2e165bd1f10b50ec3270c2b7c8e0f2d))))))))
(br 164
(br 104
(k 8 15 0x584caac44bd234c96359033c3a24eb72ed530b589934d2c267a0e46c492376111b58d34c116654c58c6d6e9985cd47999e83a0616f273ac9d5bcc713ab98593d24e81b9c85b3e9a13a93b3ce72174d468f333c449729dc2c599e681a0e2869d4ed2704f49d6e3cd665dae617591278388f49c49d6e49d665dae6174d588f5132f333d0719e2ed622656e2449975a7693c2e6b25081d953d7399e59485a4f3d7984cc2c9e9772f48ca295985a8e5654f97a46b91ceaf2472764893324af3366b191327597293971a39279d85fc6e4642d3b2e2b2c8d6216e58b9c75c8e6b15)
(br 100
(br 134
(k 7 11 0x152cd25eaf47496a3a564cd25eaf2d31d4ca848d88b2bc3ca9e99ae4ba4ccaf476c22bcb9a6ac48eae23ce9e475163cc93976ea23b2f5ac519e74f4cec20ba4e8eab93344ee4e32cc58ed8499a4e2d72f8ee453227673c9c8dae497c769a910a7cbd5e4cd0b938911539794b2a4b79da6e52d374eed6a70a99da9a4bd3bd893bb0d3e3ac1)
(br 138
(k 8 14 0x276cea44b11224dee2ac9372c4bb7505550a14acd743298a5c8f3b8865c7447b34b914465a46a25c4b9508cd254579eb99195822e42eab29a8f5b88b9196a2912847ab06f21eac1546ba9912219a611278ea1679a44b12e865c745115ea10658e8f39a93b336e2476a2914c9352162dc81e1e3a2d19582a71714891b588f31e7712af592e25dba9812e479a4485a3b514c95942cb2d44329e6286164ca450a4747988f168ca6f23a46f3232a65834f)
(br 142
(k 8 14 0xcb21642c8798b6120f91488cd5146116ed9156892173d6090742d03508958b77599707197031970ba8881b2c32c6c65e444a983c8a842bc75aac75a841f556918399751bca641c68f06a5b9321fcb760a851f8390727761196991568db054d8189ea649baf55f85951156256ab38d8238d32a123d1f43c8d8e35365e9dc0f0e4ec2df5183a36912168dac47199649ca18da64af90f58d36f2a71c63be362856107d4fd57516591f1eaab46d8227767236546d69fa851f23c5acc150a3e4bd1ea714b2adc62ad968da645b9a15098db08cb2ae63b6ea27d838e3236db15ecb879450b95bea30713d4ec91609631b25658aa35709928d539b9039dd86174f)
(k 8 13 0x5891bb8ab30b2172f1332321625f0ba792b48e6649c85c6ec246ca794e67a470fa689ead699a576952d371c646ef323237610cb2973353c96de616914ccd43d6163345cd965e42e8e13a7aa666a31465a168b216595455d5323accdb890b4bcf319b35b0ccc87a5e2d6f585a9c87a6a39e8e236eb23683ae6162c30b97d3d224bcba9d70b27b711d6a2883d3d224cca292fa7c2ec225f0b28b23bad96a2594cd51485a9c9192f3ae175d28a216f551527b287ad953daca6b331e69792f2668f59c55a66eb85d3d8319))))
(br 108
(br 142
(k 8 13 0x8db3c8d314a2b42ac88f45af4638b32bc5595f796788d5ea645151b18b6b4c8e75384cbccbd166cf39e9f710c4c957a42ce721657b3c47af5339129e1672526a95d3d6e103b5a64b5a9c2dcf240ed69fd3de64ac5cc3c5cc0dce494c746c8f4dc7191f07047a664a23e9f0b5eb046784539cc2448869158a33c5be443992b1ce16c1368b7156cf4290b095c2d8e8da1ab73e85bd3c8510b40c5a86a644ee168198923cc72b281aac5a86973253a85b94f915651aa10ba2e4bd2a64a428c73cce72f532146549a13a97b2524a6797a8521a2cd9e5ea65220fa990f34ce453d508b720e5a8e3a7bcce724abd60d4416f255357228cd72fc38d3292c3d7a1e646ef2a7a64a7d34a291f256791b2dcbd5ac5096eb519e8b1324de9a60d3c5e966515971068f679455bc9616b1)
(k 8 15 0x599570b15ee7156a10455b94573b0419f0b43d227acb4496167392d48c3424ec15b99e7389139e1a19e9196d3485a328d17235cb69734d2faacc9e16122c11275bae493b9c42d22cf10f5cbcc60cc15b933266f52973b11f2728b2311e59cbd9e42dce2970b40d0f33de75992842cb992d3411e5cc2e4a86d665ab10b179a5e33e0e6249de8591277610fac11ae9da4eb10eb49d2249cb15cd36166858915148d9496dc632bd1d635cb1154558ad305d652e765f64e91297598590b35e0624ab31336098eab08332d32a7adcb094f2972558aa24ad4b48e064961ecf7a8e726660af46ba363335))
(br 94
(k 7 13 0x1652b48aaa4579ae8ea648e89783873214f5476168a84de9f0b2bc59616f549cb0a4b1d5489792e42a2a9912b49de697d3c2ae17331ce8ec9572910752441f6ca44e84aee2499266e7343237a92f3124dd33b28a72666b0b217236ba4e1458929f5926471c3c478a24f7124ac36cf4894cc2e3ac1)
(k 8 13 0x10321a91b6c658b96d84f2caa925d0367c2c97b9c9399e217736248ad1d8af325e10ab93acab22a7aade16494eb2674748d2f7392b4bce73ac8aabcaec9de6c11e65b8ea2d65bb15654c9815c4995488712a61234206c5798c5738f328b25678f328a64428f3b89321f49928ae6a23cca713d24cc5799371968f67ad4cd0cbb090a42c85b14cd33d3292aa46d9ce39cbf79ae522206e72dc7996e1bd5642f12acd3cb510b1734f2d71242c6d9574f494a22aca5b6cb7ac9d4c4ab242e4a8d24aa79255b96b2578921b732d6977989bc2cb091f0373a65831d1b636d565b9e6334f5475522476b1e44ee045aa3c32e16ab18e9e8b362b6c62bcc8398a859e64f4af3359e19e998e91aa94888914f5b915126668f46692f7556db62071d2bde6990ab2bde62d52553d336d8995b9ce7519a859599290b3ce9e99a358335)))))
(br 168
(br 104
(br 154
(k 6 7 0xc125ecf1379593793c2c2362641d1379913678eb5846cb1c679633785c949d96232dce2659e4bd9315)
(br 100
(k 6 9 0x1131970b4bcac893d66baa2885d64a1a5f65123b2ae35d28745ce9131435ca6e95c2c85cbeeb1925a50cb995a4ea38a1cad2739e7642c7adb459a7657a4e910a3beacab99789dd0e4715)
(k 8 16 0x1e72d2262b68a32cce95af3a3a5e44cad919132669ba5f4f85c640bb2d8690d5a450e16b9216a2a64a99292f2a62a312f34b473c56cab116e18e5cd942ea5f7510b2051349de6850cf2c9723cd02ad8c87994b46616856261a25e96ae442eae42e8697b9c5ba2693913aea5a42d1349e7a40e8af315ea28b393b3c2dde63345bcb6170d03fa4d2d5ca4e266a1b2ab914e56cdc8989b514b9599439bd1d2f739474bd9e2cc5b966b91665ccbc2e5665bd1de66e487e548d21eb73cca595ecf91c95321e64c9eb2d1435c9272b66e2e459b9e8e42e5e336472558d6485a5e42d6224c5c9d693a06286c751626e724ea2b3c81945678b319ac785a348999e73847cdd611cea1ae616b19289b9125cc7d252b32b2562b2a2cac4cc9e8e2fd271971f9db9c286b99293f958b793c2e1b4d)))
(br 140
(br 172
(br 96
(k 7 13 0x45523126819133ad562d6935bc2c44d4592a569b889c9557a394391a5ee728e2574f3ad27b28af44eba54d136067a42e8af325e9191379af4a98f3a29275392b5164a31c55b2d2f2a7572cef39994b49d6a4ac99a0eab12f55df49fdbcc7a7c74a1a4e24f3f50d3d516d64bd4e336ba25eab31d37a790b50c85d5d2f3ce66c9)
(br 72
(k 8 14 0xcb48c2b5074952f65897a2acb40d9f0b15e25d275a92b56847ad59e2cd8af30ad8590b97a46db08e638c7568ab6692362b9c24f5379a4697889bcca2c952f8eaf44dde639e5e9184de26cb336160d62ad9e66a6449a5eb552862d965f99aab1e7534363a50d2f1e71d5eaa44bdb679925738b6bcd2f5e895bcd2f1c6515cf258eae4a1a3a3ce8a4765a25e83c750a4b4a1dac85a3a2ea9d4fce92f53cabc74a9d9479d16eac9)
(k 8 17 0xf311a33fb142a4b1d24abd1e62eb1d9295ab929e53eba2167504a892868510a67d5d799f6eac925e8e8cb85903267574b473a5b9f6d4d65151d2db0bb991526e97bcd232270bae90b7792f10baba8679a5f3319e50ca952ccdda90b2166bcf945b99df6b216978b979d749b943a3a5f4fec92322b2f26691d0c958a5aebceea2acb925b2f216799cf4719a40f2a4697b2328ab8aeb1d9292d22ca951c87a1673cbc49aaf2315e45bcd5a9925e1977552899a5e8511399a5f7525f258e8529d65168ef31ae32d8f0b18a6bcbc5e903939d66bc8c6b85ab2de64bcc7739135ec753239c85b1cd71b61e68556a94267537990f97af4798f316e994296992c75724bc3e913a28cb8ea648e8cb45a1483a567994391899979078edd59281)))
(br 178
(br 100
(k 7 11 0x65a865164e91a5f6b0b975a4f5d10b959579b90b97d3c899672bb371afa7cae164ae3a59d5d4ce462bb432e34f97dd4979133ace721f1d3cd2f99865c2cf34bed610379d1cbba6f0b4be9f6128a5390f3ad2728673bd5459990bae91d4be9ec1)
(k 8 15 0x9955c44d451bd7333d326c97232ca9364b9a3bcc32d322a6cb2dd525c94529761132ad9684cb2c639ae5cd0cf395879aa463a64b99bc2c6b99e3d61e1eaa90cb6ba6455932b985cbc5c9079996a35d332312b42d321ce39d976119e6096f574bc878cbda967cf9b2f39992752c1ade66d9cf3353883bcccf2570b5a8c13cc659e72b4b481c9d2fa7c740e5e6a1a5e19697a04a1a5f71548f34bd7226e4ced6c9bcc4dd9679d5c9394f85a474326f2f26e49e864750b65a5e42d1d6d4b92df45226a28e5153890b4bd039d4c94f0ab2e68ef31e6ab8a7a64a7a1c2c49e872317242d274ccbd5a4aca7aa6f3474132cb999574cd37a7c2c53e172fb095d2169ba5f4f0faae91da58af1e71d48e0687ccc40ad453d2f48dae5be8a153334be3a93a6582bd))
(br 184
(k 8 13 0xb7314b527a5d485196b7c95563cc97a6775a9aa44f5b65b85fccde6979031af332473f4be4ab910d658cd859254fd2f7390754cc74359e9923a7191d4bd0a4cd2fce9434bd5a42cf527f1d9294f55d434bdb229f3d5755729f434bc6da7e44e46a3a5e2268f2d74335c4291491ade9ba2c40a9e17255c9254bc47a8e97d3ca39478585cabb4391c4c99aae44d3f92a5f1d4caf45ad378594f97a4614796a64a719b5d53f3a1eb2f48eeac9)
(br 190
(k 8 13 0x4cc99aa4d92c24bdb62173353de64bd4f679447994f2dd823910b1b65bd3d8225e5d25699b04798f353916851cf615c8c54bc851eb751b693a5697d8436e66c154a044acb732eae97897b2c4cd02b9b15e64bcf31e648de483913ced3d9e9923e9ea8a44d3f2a7072a761267578e8cb2a7755b545574a79833d4dc33ed6a9cae162569953c8ed84ae92ba790b3ce66c1a384cdad331ea93d7433e2a23e174f97b248995750c93927aebce8e16b9ea8aaeccca295da9cae16514b5d0e464cd2715d85d3e5ebd)
(br 76
(k 7 16 0xcb2ac5159661e4ae7087a06669ea96f327e86adc4373eb9864a14bd40a961577b9e93349e8a1965bd5e7f770738b75eaae812c3733be6641e4e41c83d2e5a52cef40d679e9339fd7c38d7a5b99e73867c0de644eae83c8c9fa1a8795760923839611336496f0b2f4cf658cb1973352d3d79d4c52e1f2f1c631eae257575b895a4c95d8481a5696d5d96838ef12e31e7eb3a1687af4b718ecf256e792a5f47)
(br 100
(k 6 9 0x40ca297bb0b2d2f175585965b983572ae8b20e41ec257d2fba885dad3360a9c9996b6590bab92d83a5f4f)
(br 64
(k 7 13 0x29d7a5ac94558de4594e26ce73cd8a52a157529e40db653d6e4f453ccde61574f29dce2ac6f12e49536559f4b5216a75eb0492896e5492e0cab6d8c523d6112b6096f574bdce5e873851923032154b5fccc99a4f45182afaa73d4bde6b91965b9b636cf34bce21bc8b29d0a1e65bccd274ad2fb09612165baac85ae64a4cc9992f5eeb455a9e539758217979ccd2fba8db54c85aae7aa9)
(k 8 11 0x3cc6d9d492a3451569929e64ceaebd16a5e8cf3098239899985564ce1aa9112468cf38b643890d2d52560879ccc60ad439cb73a97b255c8750e6bd1263cce73a97a52ae45c885234e2d9d08e423c919290a2158a5d54a1b691156851b67d09f478d9559d4798ab146db929253ea3457922468f31672528f4f29cfabd6093319e19f3351d2fb0a3c42cc19992fa784f2168d2f64aab266a3c355229e97a4adb0ea4bd1ee72f44f52fa78e3999b992bcd7251))))))))
(br 134
(k 6 9 0x65c7493d3499a76a5ab2a6adc8e9665c8b95bac4a2a9a1329f92ba3c949da67575363acf1274fc95d1c8ed644c9634d928eb156a6cad6ee7)
(br 146
(k 8 15 0x25eb328a4fd565cca5cfe8f132d69794591c0c9f95611e87a26b32dd7249d0344e8af316659e2612fccae56f1665fd1606e713f55903a28ab63b3ca78e75c98ea58b931e8e28e9749e8b0b12252c89b9c4acb75cbcd023cccf3a8a2b2cc721e8e98af314585adc52e2693a8e91a5e296c78eb3ca38c785a1e33e06e74c8c74bc53d458e8e7a3c4c2e666a5a8a97a47035e90f4bc44e8b1d0a12dcc1a28d79b8b35cc2d635911d799ce678cf838e33cc93b3c93b9e064ac6586ba45565ba6420903a29451148b5caf4678cfa2a6e33d5661572b185d34584af799ce67871d1cab29628e46cf16f2f556584f6f32de2bcbc9236f585561cd8ee78984cb3cf313689b9e061ae35e96aad3c5551f612aa0bda7d2d6948d55b78e7556c2ab0cb166ebc0ab27acdc44d1d398d73d4ada5b1e1735)
(k 8 15 0xab2c4c94bc25f4f22e173527e302a2a7eb5a64a59e6a713b7999eb5ad8f32766593bb5a649a8f39dad459eaf3389865c0d1341d6d207911e68b276c3a0ea70c12e4cf8388185ad533958cb16e38ca764c1c79997131e7038f865de4a595333065a648f95f4cdade6abc4c5a8a752ed638d9267c1c738ab17b334c91632cbd39d4f039e85eabc62aaca2acccf132c128a6499ecb12b4f5e6658a72e465b8d4597c0c2973d79aaf0f166959965156fabc2c7196d5ba164ec8f31d9267c1e9f1d)))))
(br 172
(br 108
(br 134
(k 7 12 0xb733c9395eb09915092748b9ca5aba978994bdce8bac4b09275b90b978b78b9ce5c449e7761648519ce8bc952f58cb408b255589b5b8452dd43738cf978b78b85cc2c6bcbd17589434bd9345155958b1938a5ac52b19e5896f277390b39e5e3ac43b2e2f4d28ab88a7cbc20556679455bc9542322a6b244cb9d224dcb719f254bd631d)
(br 142
(br 88
(k 6 11 0x10717e5cc9483897e7762928f328b25bc979c89255ca3c8589ba8b792f39128ab992acc8199e6450730616d719ea1)
(br 96
(k 7 13 0x4f5172273325697d3c8597b2522e1ce6e45c4dd2d8e3ccbd718839749117a7da290b1e6e324f5320ea5b1c3ed17222268bb625d1d4b50e65a97a7d226858abbea175241089bad1e1f59238d7a44d37738e33147d79a248b9574bdce44d3779855bcc95adcea1fd2720e85216939f5924bd4f45d1aa10c51fd277392727c937992745d6eb9)
(k 8 13 0x2dc81af4cb41c63a8b571c6f31e66169a196f32f451b9e4a8914b28b479293d4288da6e449f9471e7b15367a32e6f7911334bb14c93d6449ba5eb942aea2f4f3a6dc44ad45d0907256f321ea7a572f16e32ccf79e0483903d8dc5322345b8d48bdc49ae06ea53c4dd2fcedc4998b73cd025c883cdd2fb8881d0e949bae3750f340afb81428f318a63b9c31e2eb718e428c75172299137558af679175b9d64aa10f317a62c942fc42af4c5928f33ea245e9e621f374f596a694755c5ed164b79287025e4b926e55d9683a657525e83a7a852f25cd36e20c59ea56f315f0718a95cbc135134ade683a1441e5643e7b4d2be16685b2cc74c9173cc63b9d8a50c972291)))
(br 146
(br 88
(k 7 14 0x83b0a6c932e46b972b32c29d89b93897274939d4a2a1d3b5cadca78a12ce962868626cab6b839a6e76585451334b8984fa6c3dace4e2ad0f41d1340e4623d0f41c47c0e5ecf136515722dcaf838b9878a5ace062cecf296b389bcc11e8793847accab5c847ae523818731fc6168f27167432c3358985bae61ee7071c9d132bcb9478f324ee3a194317)
(k 8 15 0x18111ec110a1fd36a108f6598e9125aa2945759452df3b4d92b93875c2c9f1d657cbe2eb728693889aacc72dd022ccc74887d16e7550889c2c85a7e462dca298e57a462e40c57a865ecf0eb5996e2dc53b150249c51d4593a26b322667abcc54888f4dcab50bcc59895accb79394b53d4315e6398b4748d3b898cf818af8b91387b9c2ae2e9191373873c5ec222687bcc2cd43a3a7681a1ee71562af221f4c52a4efb0c5d2249d0f45d82bd1334dd966391331d8238de62fcb531d9e13355bac9b14327739271ea93c5d0f5b8cb246c1284b09a2f318e9389f8ba1eb70c7688815dc9fc090fb0b3d3232c75b04a15846898af310244da22ccab50b3c7a92f8b8c787adcea226e7156915848bb057b35))
(k 6 9 0x65a9b2b21f2f0b728ac185a0723143284cb4bd926788f50d6f171131a32b858b7153a7cbd4d8b94d41e472d))))
(br 104
(k 8 14 0x51453e86979374bc4b65145a197d9290f97a74ab8a7a1a5f3d10a71893b2d5a29d8210a819d53d26eeb13f1349d66f319a216252bd27b2866c2cea45c66c2e7ab710b599174bd5e2ce4ecf15e408fa3a90bba8ba3cd3d428f35d4ad0c8f34f42e5e62bccd97a649ba8b752caadb485baea3cc4b651e62e50a9d2173d5492f21a89a4ea2bcca28f34beca4bc814eb9d22a517257913548af0fa48d944a57479a1a913a865a44a99e897885e34a96044b65097a46ca7524f3d2e9332cb0b45d2fba98d59485a74189227510b5492f48cf50ac926ea99ce22e996495321f654b4e789917578b7668391e656983651e656a768b35)
(br 96
(br 100
(k 7 13 0x13329e9b9f48edd49bd7454d274debb7914e4ad2fa78f35766623d792d6a72073311f4f12d942bd324ccaf3e93755d437a832a64a753cbc94ea7e95759a89f59c5db34af3ad27ae885d8495d5c57bcc57d0e8a8926e91897a3d4325e892178dae9372df4f08f4ce9447d745588ba3f6a899a8abbd4eb49eca7522666a4ea794f151af4791d59ace44e86247133ac8bc9ccd516f23ad27336bb3d)
(br 94
(k 8 12 0x1256bcd52322a4d52389a4ee70b32a67d2d62644c9126e4ef30ab3e92f48d3347acea193526a4f9d499cf62626c89a3cab91ea1d155e59471cf55d05d96e9b244afbc90f4593c5c45f0e4cd6e12499d849be048389369267451ae391374cd4f3e936ca4bce35853706b2447d0890f40e94a3a7e9be049baca0927d40da4ea51d4f07d00e84a7e1c99b4ab4db4a7ad35324a59c01d091759d8dc3aa745449131b6718b52447322e9bc5a3c83d9cb3246a9b5e7b1d)
(k 8 14 0x1acb331c47926eb2062e5262bc99a4f6597a462e4af8bb6c95933498b321466a4cdb978a29270b91871a14af216938badca1ac250e4a4fe561d6c5594894f66e515254ad278b8a2a2b2527a95d5e8e50c57d5e464ad0f2571797b9c55d335c94793a2a29f2b4cd2f1723aceb37ae93348caf44c9bc9e7a1cd4b25ca9c9e8af328a9ea2e9993f2ee9e24cab45c65a2e8124a8ba35b621c4b9267d29e4dd4762a7a2ad12991465391722855b148f4c8c53ea04929474deae97a35ce55d372de5da4f450fb4b217331322ecfa59acf4f799333cd0743cab8e323d674995f175bc741d59a55d2f7a8872ccbb818eb2ed265950311d81aca752064556540eeaada35b616a489d42ad45ae92e9923a81a05e61d62ae2657dea812be50e2e8d7384dc5c29eabab8758b9e69339c52c813abd56f35)))
(br 72
(br 184
(k 7 14 0x6bb2c56a2697a2e918c58eb3c858c52be5e40d0da1b6c4e99e2158af313a8a91d62b9c4bdae8998d8eaf492a5a17b1dc68a52f5124bca7cd62a26f3519e349031d24abd6291d25edb26a55c2e7aa912d898c57599a4b6c24348ba2a868d6ea5e50d29f3d2e896ccd4f45d0ac927a4bdb6799ce18d97cb53d6497a4f50718b2f4963ab9)
(br 176
(k 8 15 0xad0cb8eaa6bd15e5a98e3cd175e859b3cc71e68ba5ebd22ead22e3cad44b65196434cf798cf40e162ccc7335ce9d13a6da161deb56799a751ce166a1b2cc7568e76694f5ec54858f37392525f275997a45cf35ab14288fa39e2a4b4851f58a3145fa066a1968959462a6436d8a818e85f96a8904d6597f655293f28f791ce8ed8c89cdc875eaa42172f6d9ce799474bd175e92f4949b97ef38eae49989da394754e2e54d179a94f515138593525b0b8394528a7599b35a1965257454b4295d689a8b357994b5ad332871722e66d3e5ec9)
(br 192
(k 8 13 0x10f45c9bd5c859ce518db39d5b4313d659132071d15f1748d9e45d7a2fa9d73c94528cb858bd91c1c38d6a568af4e88f26d9e13734aa73d4557a13a71acca31cea70eab562bcc8e97ac68a523a56af51232c852af752a6adb287d4b51d24abd1024de4b356290b50cab97d5ec944ca14ad9eaa4a7895d5c51d974323a91c1c3e8ba314eaf34c94326a91a4ef341eea0cb6b1e71713779d3d0ac924a79885a6e93bcd9248d1739d7ab9)
(k 8 17 0x514b925e7197232507a29172d71a32e5a29d0d4b53513549de697ad49392753a34859f58a6e52d16649d923cca75c99a6d1027198e5e8d232cc738ed248e8a42cf396a9485a5ea189749de6b59e8e70cb27a062064ef34e865dbc7316a9733483aae2175326b6f38d97a521aabe34859b62d5e72d3aa643a89d314bdb798e7189d1e73d316d242c5ab168a3165a2ace354c94b7917a592e9396f25ccd49e7a3cce74e82692f9ed4d5236d72ad13d899ae5290d1b679cf4754c8e734a97a0f1d5c8994f58d4559285))))
(br 176
(k 7 14 0x8e9eab70eab53145b97a62d143e9ae7ae34658ea62cb45ec54568852d6ca2dd3a3aa2a2dcd751473c758a790e74e90a31cbd188b74545ba8a8eb14f38119624aeb629174bd7a22f654352d5292d45473bac65bd4d79a93717b6517a979335be344b57e1ad965ea249bb1a96b163aa914a799652946d8b562c755236cc525ebd294f2b90320650a28aeb4e89d2497523b8d594c527552c9)
(k 8 13 0x2dc79b1479a24628f33d66a51e3b2514b8e98a4e957cea4a8524e8e8d79add467ab46b8799b6b52dc4eab59628a8e9af3d4557a23b3d27515638732d45ac9c9a8cb168b5a2bacd70e7549073cd5742c758a991523ab1213a35ba8eb275321cc8ea1cf542b246294a64925738e72de2e10a8badcad41d2516f5791855d0ac928a73aa6bd79ae43acd73d66a45d4a26e5e58a855d5258e83ca5ac515273b2c2ad8a5ec4c2090f97a46d713a54bd46293d5b855b14c77393d3157b1d4c8d727aa51e6928f23152554c749190f97a3abd5c975172992ea850ba4d6267aaa59371))))))
(br 154
(br 104
(k 7 11 0x4f44ed0c4ea6f4b1b353102a1a7e3cea6e7286ce93d127124bcf345eea4cb2485a462f2cb0fa934b5e618e31d234318f4754dce6247395f751969964c4c578ea4690b1cf635bb3443c93738b3265924fc659cf6f31d531cf378992f5799b4f2262ed3e4c8c4aeabf146b3528b333479a94817382ca46b2e2ea52bd6e2349915a91a2e4ca94af67879d9424a759345)
(br 96
(br 100
(k 7 12 0x7d5957516ddaa2bb12ba40eeada8dad75753aa2a5b55d9e91d2aef523b45b2e44a5aeadaa2a9e95d1eb4fb2975e095dd8e24b6913a29ea45d9a3344bb22ba99b45d899533783792ca32d450eb654f479a8a66d7432de53250d3d8b90b4754553889bcd072de3668a63d0c5595e66d5e9f812664093243d4323a33687b5448916c8f526642dea4fe9fad15f75336f246d792af4f4cecb61)
(br 76
(k 7 12 0xcd29659bd477c0c931aea29d635ceb53d45ba8d75b4cd1f47a2beb6db08f2253d6ba8a32e260f5b644e2e38c894f63abd03993661156757a967334a7bd526515b62f63a3d485a4caf8badc599961c66b19681166978e8cb898e307da2a5d5ef3)
(k 8 12 0x156890e6912a4246c2096f228a892d4495128a9f4474f5448e7421f49ea2a912884488f48c5c5151d44a9c36922b514f5d94553e9635e2a0845d449f712bd2d235c932894fc48739562f4db27c43a10ab8b8ab3e847b9c9f2ad4f894486d8848eee48e89323cab579ae46c213ee256a23cab6e42acde8ba4a538fa51489d4a2a4a516f240d7519a391e61cd3d25d09032a4aee4461494498bd5190359515559f455aea2becb17288f30f33ed3c50cbd2dd1e638f323d5717c4a345196a53a2e6446397769514e4d863a44cab873659771d1526598ef522631e3abd5588751491092aacfa48c4c55d33558ab5493e11f0353c74658a7a8a935393e55bd5ce2ac7d09f2ae8a3e8cb48bac2aed24dd4f54eea2eb4f54ec239cbba2c75e645c49d1424cfa2f51f438d94dc744d8a33abd56e81)))
(br 72
(br 176
(k 8 14 0x92a74a5196ad14b1d2168dcbc89c5c81a2e33616ab03998ea52d6ca3aa2a62b6c5949d4559662bcc399535144a4b425bc98a32caf8aaf457a0e4bd1b29e4fb79534fc8790fa2a7f6f29ea2a7f813991d44c79abe0651475315791974f45ca74b8ab66b24929d618e62dbcc245d53514e62f52e3d606d908eccd252d46baca629457a4cd172668b82946eca5152867d9467c545e8cac54c8615945fb6473c5467b15023cc8b94e4d2365eb649797a3ed948eb1592a9)
(br 184
(k 7 14 0xcb45c33de74f29c23d960cbb7a748392fb7afaab31c65cdd1b678cd31cab18f1b6d91533cc57994f454c51e65a4e64551e40cdc85a2ac746d7a9926650cc53be9e23d3345ce21e7133d48d95e55baccd4cb241c73a455324feea568cf929432f2991e74f132a719e6b9d6b51e667c966e56d5719b472d74b8d8ba97466a649ec9556a9)
(k 8 14 0x19acb1176591d3d6d232c4edbcc725f53d292346e8a15f653165acf16a6289d04292d2c7340c9765bcc478b396ad22a650d8fa59e84b9f58abd0d7628ea35e7adb09da2945594e2156cb2667798a3514671ba862b2c599968dd1452ecba54cb249ea4a55eea5d4ad1694ca3cbaa06a611e5eb5ccd3d5138d8c91961967a992d32555aa46288192a2e32e9e538ef3142be9e8b9c59222e4693d5e9a4bab2446eea19f694f64a56a055224acb2063d54553d964963a4951b918cb8bb3c559458d859c2d1765b24658cb45f1245ca7a46d79e98a8aaf4a995622e8f31e8631d45838cb2cca52aca71aea2a976b8db6c578ad17a4eaccab2bca98bda5b2e2615b132be9e2f4cb17aa52be8a31447b2ccf8ebcd3381)))
(br 64
(k 8 14 0x1e6476d244e7b251966b8f332e3b752b427c5bad73a1d77d10ba5abeabda4899eb5d928a92d4e232c44cf354b1489a745bad45ba96ead92268b9522a4e2c91963e865b5e8a2ddea2f4cb528eb295e62f4c9918b716ea58b892af49eadc5497af38ea647193a3af2235cba32d132951dba8cf2af1d3d64a568a92d4bd6245aa7a711d68e94b756c8ab9565b97b1d23a67a944ebd532264f564dc46b9565b8d74bd9e226a5798b73d45b98e5ea962e2dcbcaf63a2f485a944f996eb0bd85b5c559ce58d575e90f1856f1d1435e8bd5bbd55235c6b8ab815145b952f516e32a3ceba411964d2486aa56c8f318a264933e85ba768aeb17a4cbd4abc759361)
(k 8 13 0xcd27a8aaf42b66e35e362bd8fb513d5e95a6515e51d6e79a746793243cb54957a3348aaf6362944595a92af467a666e7190b33ca54eaa479917469135eb6445917528257a8994ce2629483b1d37a7933264a966b2446cb75287d16a6e4a246c9db8a95522bc1092f47a9423cc52df653eaa4379168b8cd40e6623caf24a759233cc93cc67a3a476ca9316e5a8db668f33b885b35272d19e8ba5e4bcb78eabca9a3b0319a1b71b6483aacac95bbd5321448b8b7288f311f172d6e2a5112bd1962a63a8b857b34c76d94513acb798276166da3acd0cd4e8eacb5b8731ae8ea25155ea6457b642bd120c224a948d9832f49aa9bc8a529ea9b288b97aa96cb24e361)))))
(br 94
(br 72
(k 8 14 0x2e4a7c4cd70cb315331d14f45ca3f653253f125e4a3bcd5a42d1d626da50ed38111bb6a5e54e268edc4a9850daf0b4bd17b289925ed7b894f20f4b8ed8453d171ae93cbca3dc51db0c9425f4fbe89953c85b5eca2146399697a6449af3258e8a9adb0b2171315379a5f4f27ecc8b9b4c76e249c9b96a92c2cb2c8cbeacb1708192865a94854cc770249ca7e2493d94a7991606cab4c75833d12322e52cf4c54c9921328b58c4caca64c0c929cede45cc5364b932492c76961e6994952e10b2e64a3cca3b15337d0f342d1722f2322f3d3153216785a4648e7a9956d94388c54f5331dc08c4d8c4cd2c92917b7a967323a970cb8bc9d82095d9e163ccc18bd94398993049e1cc97c3c76c345)
(br 96
(k 7 13 0x204fa2070242c85d1ec22263b2522693b12b292762565b69332d471a64c48a7c0d940e51254853a6cd7408719b533698ecf435c9ed7d5305dabde673d1c2ee2657a569996b3cd4393c5c4c8e65da4f23be86bc2d2319650d5e23d4393c5eca134325273eb64c4a24495b22b6abacf8754d121ae4d9ee0445de683aaf652d64949edae964f577691254cd274492bb2d863b45)
(k 8 13 0x2268ecb4a3a5e5788b133238988b2a697a663b3d2268e8894f55228e474b3a7cf5732524aa290bb89334bd170b785a2f45b28b91934b11325113458ed842e49fb6485917899ae45e4f3d0659e98a2163cc95b26485d1e53345be94731256cf41e53345b285bd52c4cf45b94638993450859ea663a3027a973251338595379a5e4dc4cc8c4ccbdae48c91ae4a589969624a5a663b3d2168ecb6e245d2729e8ba5e4bee32509955cb398b4f54e5b1d0b4ae4c98e84cc2d17b2d16c281)))
(br 142
(br 176
(k 7 11 0x3cc192cb2dcf399d4c998b525d4a4bcb74097211e59b2cb764917166f326638902b74cd2c33ea51446596e81548cb2dd324bd072dd934f06d96e813bd2f4de9e314b726f6b57e964cce755c409175c953992ae93e068f2516a1bc57a959e07d62c9466b2dce12bb28cb39d8a612056e21a49a448143ce32dd920c50717ef32aeb75c895a4e391ce512164cd2773a047992b7396e9915744933b2b258345)
(br 184
(k 6 9 0x20ea91e6b92643cd7254879ae7123cd32810b9798ab19e9965a5e911af26691ad93326499aa69f250f3ab937266a62a467a66972d)
(k 8 14 0xa3953b4cb43cd6a5299216a610f35596a5bb1533451e65299232d52494c92dc5abcd333d079a4c9f22eb714e5482144aaccc8a72ac421e4a238c2ad0a30a9c5cad712751ce42d6e18b4f2d5e6494c4917e08e7c0d5c7b216b390b47a9d56810c0d5dce47c71e24b5da5817990b5ba64227578b94e25f9160532c99e8ab36ce734214773aacb74093d2dd332541c448a24ac6ca4f4f4691f39c95a4ccb40889a6e9752d27257814cbcc29dce6490b5b84ae2f81b7892a46b7326962659a1565ba04c95dd5e8ac113229699b282d59667a6467c1e8a132cf32c16acb33d32f32666d8ab6499f2f9e832e8a9992907132f322e24ecb18f074cd14b588bb24cf6585a98a67a65e73d14b67867a668b25c08498e34c8a7c2d5645c8ba05b630257c5ca723e9964cf4205264c956624816d89749dce64d158291)))
(br 100
(k 8 12 0xd12269fa9650ea68b9272d73f50d4f97d84a1a9645dea54e265e6ee216ba51c4ccbc85a7ea5bad132c2cdb6dc452ec23034352c998d1a1c4e163ce8e3452753e5f650a32e85dba88bd0c65e052245d47b086ccad3f1ce91a8f276091751da249c2e8f34ce042748b9745ba670281179858cb4ad338b8f349e8ec128ed1be893b44c10a7e0522207374cc79caec23d5830b24e31789c08f368885a9f2b49d33b0983471226898323b2d148b93389897a959a42d4745d2fa7893917899a475d14ba937beaca45c97d3c6529ee2b94092751497df43aea6c2d9479a2e45e266690ba7dc4a794f217652a77d4c90b21e85d3cbe99717c4e0522216991e775226a78f350d4f4c917badc4b69724c90bbadf42ce5e89a9ea2a4f896885d19a7524e49d0a4bdb2c0df475d95833d)
(k 8 12 0x24e67a456116ed151c638cf245ae50e270b0db3ce96a7a8f172c236ccf6b90793cbc1c57240d23275321c4c720ecf364658b32a68bb2cc74ce05224ad2715a9389973d1c4cc99798cbaba87170bf7996ea1c8da24cc65cacd929eb9257472861ad3333c99b1d323cd7317b0d1485a468b897a06e245cdb42c85a5e93b3cc736455aa491a2e51617811337994f67dc5225151351c6593349d6f17167231d70b4bda33d))))))))))))),
    (br 136
(br 72
(br 76
(br 138
(k 6 9 0x5ed741c8cd2f51b414744e94633e9755071126aa0a471a0b24ae8cd1968d146569c6828e961aada4668d29d45d6097a2accb236a1b3483af6c242c55b242e8b8d2ceac132858b3c46b353b49)
(br 88
(k 8 14 0x1c61a8822c8a746c0eb8e925d0b3a48ab0e892de485d246a750631666b9c70b2f29ba69335b68226e6a3ac57d1c31b8e926519910459584ba5b4ea236d71dc83236a7469619288f11b23cba3a91b46b5e6a332291af79586823acdb21e8d95a26cea46b5ce3236539af47a4b342e8ca4eede274e3a18e38b8bcd0c22ceb4147535cc87191e6711e79dbc3c9ce47aab43a488f2cc9a9fc4795a53c2c85a2638e2e9b9983fa3c79cde7e1669d4de1ecf11b3089b0f2e30d70e8db9a927b0a922ca3ca6a931b2e8e346d1abd)
(br 78
(k 6 11 0x15e1fca35048991b253ccdb998ab85b2c5995e184898fe4f10b599ce6609f2f21ca3878cb073cbd1336e861e4fab310eaf93b3c34d264788f53873ccc39d972746d56cd)
(k 8 14 0x2cc24aac65a3e7f035acc831f441ccd562d455c9d3f47b3c19b3355a369303a1446db6a9a25eab4de828e8559f46d2966a2946d2b47d8ca9c598af2e8c936825d9666d2493d055a504fae31268f866a273319a1ae1727558ad40867ccc4394e57c9dc652cab1b6ad1e6c12d6362acd719aa3a9c6b8fe2b4bcb354e304ab49c2c6dc7c5698266b8eca3905b478cf4d94e25c8146d9633d5e25e6db8c21d4e71a3c1cd4e699971b59846d35491b7a11c7795e89723c7f11f0b03540a36935a98485a4e8d847c9d1b648cf578e323cab1df1b0d6519a134d1d50449cd65e89a95662974d504859e7351042cd2f858f371d24505ce2cd137990b55c658275))))
(br 68
(br 78
(k 5 9 0xd30fa4fb2cb2a6a90a1ecf10e4f8ab6d85923d9f490a763c6420ec732d566919623d9e32c9aa5)
(br 50
(k 7 12 0xcf3cca3238d63ac8b4786b3eaac759569b91547abc5195e1bc692165d0c689a5e2ea427555885aad0e22d3ec11268e893a6842d963391f4928ad45a64a2ac8f47d4e35cde2ae2e0ce8fa9d1711e6f648a4d454d5a837a3d9eb1)
(br 36
(k 7 10 0x2a2a4ad429d565d05391f0b559d46388738c4790f0b558719d48f9755ebd11608b85aace763830ccd1719e90a268b5e8af659131e485a1c55cbc1970b33d0e4d5aa945592a38d152e8a32bc18d1e35aacea23c751de5d5e89b0e33daac39a3d9eb1)
(br 218
(k 8 15 0x43e5629666174859d64a2c62a4ac858e23e8aa26ad4a591e639434ed2f71d3c54e8e2b74b97857a26bd2d4b1a1c9712286a7c9d1d10b38e8e52e87252ce428a539953a5ccef2454958fb4f18e3ae3a2bd7a49ca72c4eb250aa24d0a1ad53a5ccd924ccb51c7791c62172f44e4a3aecb430ba2f54a590c233cba2acb5baa3c33e5e6db5e335128697a664cf7221671d0c52b5cbaa3e3250c89ccef2163694643ede45888b478fabd133b48c1bca32589d64b5d0bd63a365588b146c118ead23644d2f9392f99aae1615ec722e8f0fa90aad9e31c7d35c5794aa11928f538a89d45d324a8af46db3d6335)
(k 8 16 0x22c64c64692c43d89302525e16ab3488f33d62b50559559215667d2467d34d22d4c928a542ae665264a8b8cf0ae3bcd7558ad162ad1f23d4e0e3a8de5250c9512668bde4a8e5490c945782545a2e3054e117495364b2726a92e049e4cc2b8af9389e8b19f1711ea7a58e308e47a3ea71c653c9460c5d2e039bcd54a794f518a88f0422b692bd3097433d5644cab23d5e11ec93cc8591eab6092f484639c647abc85aad7a2bc6f21637c946795f1718ea7508af38cd711ec91aebd08f458decf589d43a99e4949995647abd922ac20a427515e5d60a146b95e38d0b5594219eab64871975821456a7d)))))
(br 164
(br 78
(k 7 15 0x296c711a569565a8a3157334558e2ad7e66b9c4384a97e43924599e6ca07b3ca669fc2c09e491e4f70f3befa21e6a14643b2c3e9ec5997e8f1463d84947c64519e4ea1668b1bc0f695be87bb2ad4d224ecb28c8f52b3c5390bbea6a2d42ae677d19e5fa0f654d4d233c871ec691e4ea46b6c1fd5a1fd1e23c3f8ab349bcb504aa3cd22ca2d9e43d9ab1)
(br 36
(k 8 14 0x33473a9455d1c7389b157275f855a3ca7668eb5e88f2663ad6679b0475af6a20f355a372711f5d1e63ae4ebf2f4cda3ac44bd8e10ea76586988f35aac65a956a1ac53a1d8228c638ab479ac7f5e8b3157270a76b9cc47af5630b0e61cc7b5a8b5294e724673ccd21558b52f58e48cb796af332c2552f5ac2c55eba48dce2c5e648e0f3321677cfc35a8e77c851ecf2aa4787b5ac7906393a668f6782b06f3a92a2e93c859cc554f342e4e22e96ab608cf21eb166899a1ecf3ccb1529331bc49c56278e68b1165295e4d9857ae308b26d1e42c85dbc85aad37678a70e73a8e72eaad8219e6319e1bd629b156539fc8d6691b2cc47a8c1fcfa2c4de45aad7b15)
(br 176
(k 8 14 0xeaa512a5a8e44699a6554a1919b8d0ba14e295296b6529a49f4aae871c9d1b3a887ccc25e8f266c75997a3ad570b21e99b8ea225f25276a9a8ea6cccbeb424bc8238d9b5dc689bdac9ba7f4f297410d611f27b98cda38c78dcceca0f7671e68dacc3789394d2f1fcc28f079c9d1b998f345d0d62c924e928a3196a533433d7a28d926696a4dc68d722c8d90ba791b999179524f5d1e72511eb55887999eb126e49e6650d17951f434ca567962b5b2867ac45991b5891acd2d692af62a79)
(br 50
(k 8 15 0x4cc49d4f79125938e6ae87349c8dd2c85d76f249ca76251911a4114679c69d4a593352efa4cf1a23eba52d5d216ca97459a54ea4cc71a9c9b510cb5995e61085aacaf28cea2fc8de255108f28f12b88a7cae9442f12a8dd4ba5e4795b58d8e8c746c541a4c754d1b598c71a55626c79a347f164691e57ecd0214d59239c77b8c4a90e5593f0b3a85d1e42e94c8b268a70a2348e73c9d4858d23c8c9ba9762ac10ce3ccba518674790739c3fa3ca641ca30e68f3787723cc21bc398debf0decf334b22fc6f34824c8e28c8f2e93e39a9cf2b109f19eb13ca32b5)
(br 190
(k 8 11 0x1cf4b1924971a751b65e96a610c764969146756096b6513f64d44908c968493e34ea256a724e8bb288fa88b315ebd30b8c30acaa88c93a8fe216c72ad1b498791ce79b254e43d374bdc73315642d8e02b5a9446912a3eb26ca072c9a88569cc85b1c64b8c349928f3090f0d2cd2f4eacf23649c71904458d467a54ba38d3723c99c6cea38c37d044a8e3378cd29ccd2517e6799a8b2c8db08b778615fb8c599ae0feab4ec479d57f3308b3d84dc8d0b3bd1ecf348d716f478bf8d8db9bccc2eb3c1754e4dd169990f92b8cf2b1)
(k 8 13 0x4dc83a361e479a36c9539832f46daa68f0f334992ab1b73728626edeaec6d633306f36cab5f94e2f55e50d5f13f2354e1e59455d0c93abb314adde59d319b9650615e957334948d96647a62a797b8c4d9235594116297bbca08df2371873d94a753e6e50d8e41c9bbcc91b9e665d4ba9a4ad9e64222cb5ccc5acdc3d9a6c787b3c9793526f0fa592f52d532473725eb7a3cb794697a96ab99867b8c71aacb38951de6c4bd8ea9bac6dace33d2f47dbe4e1a6639cf3326e8b1824bd92a726697ad6370b))))))
(br 140
(br 78
(k 7 12 0x29d1a34839ccd3e46d3349afc1eea2a087b217330fb0fb290f19aa0cce6a19765197354081c8c228d4e45acc93abcea10ba0d94929d4d21c75d10f4125e1c4921bcb3514d54acf067c2cf3998f393a36ab1964fce614ebf3088b29d9a4fc53ebabcad2206c333928bf33459c9c32ebb3fa08b31bc2ce668b29ea2e7)
(br 168
(k 7 11 0x52d3f43c6b933599d4638b32d67e7f18e3a92f334db3fc7c638db8f88d216ab29487b26663ce8ea710239ca747d8e2173355a4c3d9e673925898b54dc85a3e7e10666947a5b4cae99b0b116e73ce661655acdc59b1e1ecf0ab14a7332c64d964e52ca3ababd8793b2accd30439a96bd19ed28a6aba9666e3)
(br 178
(k 7 10 0x1b64cdc616f5f9473349869667534dd475390f12fa1a8e3ce9f2767cc422ca72689333cc243d1b19e64ef25bec2b4ccd4a33c67d2c59c6cb7a9662d79aeccd9245c252667560cd4586de5beea38cb52ce639c799ae83cd5a5ab3c52b8c6da9e4e22f6131c93b8e9741)
(k 8 14 0x1c75d0a25e91a8ed8439a7e4fe96988558e36091f6696b75a0889dbd4b3349999b690e666a97a59a8cd2a6bdae8b522c66a3e7f0e75f9ae35cb58591b8fa4c45d614791d5598ecf10e9a8c7409924694aa726de48d95e23d4e23d9a4d4409746da355a1756a4cd315745fcd54a12698d855dc698471a2e38cde52c73458a5b8c55927b6d048f88f504308e7615a6673514e98a831d5285384b352672514e398734bca336ca0d2c4a4ad759223d31668a599598d7452e6a92da42ed058223cc90bf99a968da94a9b0439d56cd2c331296c0d04939a5649832523e3c8ab668e31e64a2971f33ce398d76f23244fe4b6113f2ef4baecc71a75))))
(br 100
(br 62
(k 7 11 0x2bae30fe93aad1b09210857cc5412e8f32bc99aac73650e323d3e2368d5387194e85c9c1c8aa9accd1b5593423d6657833a354e6129eb491f24ac233eba2ac55d7682605992676911e55d945581266de66a0e3599572f2fc71c4e4a7512743d337184ad13678cf71c9c85ccd5633d0f4fd339b8a71842114f611c51f51)
(br 69
(k 8 13 0x1de38974cc9b42cca7939de85a5479941718efa58e31ce1e49c730d74b3347199d4485a3e23e1e8d91b2168dd2c9e156cf42c5991ea7938cf29d9a2ac85a9ce67511e87a3623c9ac6c8d90b9993e9619ee31823a92aab46c08e353a8298f3614c4ba4aa3e4e29d9a23ce6b11662bce22cd9631ccb3d8351c458a942c43a389746d1951e612e250d2742e821748daa937a8871234a1aa21c6825d18e559576a26c288713aa545f97a550cf988634c52a209748d248af5c498d7459879e555da1a17412f238d44cb15)
(br 83
(k 7 10 0x236ef236aa86d50855c9e62e31de8399c3fa6e5593349d4d1b7358d93326693cc4e6f316642d1b35927aa91b2372798b2c718e74d91b9a91f46c9385a8c99a6a8390b46e3eaa90b9284bccf0b3bc858cb99a367fb08510a275508e31c67f3be628f)
(k 8 13 0xa08b3859d438b8c4d91e4f95eb115e718bf589fc89a0e8d9569314223c9f28dc626c4d9466542ce33a84fcbccd3f8b329651b8cab498e758c94558ab268ab1364cd4ae324cea0934d8feab2be2a3044da3d6227c4d9c6751fc2ae2a99a4c38cab2bde63393315f315851eb129c5c5e90b55a3617e679274d6662be8225b28a32bc24e66ab0953fa7e878e33366625a8851af48dafc8b9262fcfeab0feaf8a8478935fa8c3fa9426cae23e16ab2bcea09e27c773dafc3da0c3da5426cca0744f996c246cef98a3d626f1134992e4d871de4a1584859c647d044990f4dccd66236f30e67b07f2e89a328b31d465b0a3d6216223ea23ce6b3318f170f6658c759d054a36c59c7cbcc5537063195628aa3d5e61))))
(br 60
(br 180
(k 8 14 0x47c5fc3c23e6a44e9a98ccc4e9d73f29f1b196718e736d8e458a59f8bf879658dd744ea362c51e2fccf719792745e9347197a67ac42354e235167527d2c35d36469264e94e2c4a70e269a763e16653cd49dadab0d35551cf25858a1cc525555c64844dccc9b86f4e90f0f679cc1c6a745d2558858a9c60c5cea38c49a9c7d26a5c33c47c7ef2b088d266b1988b1928bcac2b111e75a6b349b81747fca849b2d0ca1a3458a6cef9895326761928afaf4d0c96ba586ab15)
(k 8 14 0x13b2d7152671d32a4cd3b21f47baa3a19f172464562f4312733dc663d1c79a3663cfc91b028ad4eca136b114e458e3b294f4ef42750cf0ea945884227c72bdaecc4275ce0bacd589470a6add2d7a3cc60962750b1268eabdaec944da16156c235d5f5b46bc2ca1c7ea657ccd28ec18d88f16365129532368599f4329667cc4408aa0751b8d1022c4958ddd44092a2ad74722fc930fe609bc58c5c5ec9423c3a2c46a3292a8b18e60a9cea22ccf13b6d9ce67ab41fca643d16bd1ce27d4ec10722aad49b4d14e11e6dac4a70d3799626da766639cdb1465897a6ddb454f32c0d3456d1b227535f98263d963e31c58b4a36f337d19a87a668ddcc8dd2e1622c9d0a31f53b5b11e3e9fd9f3517e678e333c67d1c67cfe422f458c7ccfa68858feadb3e6b55))
(k 7 11 0x6b24ce313e9d1aeb1073739632512e31d56529821e73338ccf5f8cf588bf39cdb2c4a71719e2aeca8a84fafd3a36c55b3ccd4c5626f1622ac5fd2c599975d2789d0c6b13989d4d52548453e674b668b311eb18aa2c39a96ae839b2890b3c99c2c9a46d620e71f485254c53ab5)))))))
(br 76
(br 156
(br 78
(k 8 15 0xef0f399c657923ea091316ee38cd7441d9647c6d8eca36188f5bdb46196e3474a16579344722bcb738d543bc69c4d4644ccb1a6c3568ef47c71b3c50ce2cd1c6cb579071cf4334c5195eef0e76595f271c71955867c9cef5987111f3747c89a0f334a56a2f28c9a44788f4bdc630e3e5e6525908261282ae9c4bc92f38a327d5bd948f8e79985595e59ccc698e744d871fb6857967331871f0c377ca6ca2ccef1df6516e39d876d8a92f0a334d6f2916d44d871faaa34598b3578cd5b91349d0733c7999667abc73acc33682b7b28e71c6739b6af1a667adeba7514647dce30e26146af29cb7718cf83a941c6cf578669c694b3d5a49d664ac4ba8f1f4bc69a3e95a5eef61867a968723ecd1c6db4bc61a8d6f35)
(br 148
(k 8 14 0x137564529123bcd329f0e3bd27071529938519ea19dfb5b592f39cd72aea9c9e6649c8fbaca1bcc69c4c51895b0d5e5bbbda228d3346d271de93c4c36eae3bcb7a5c7ef21a6cf1366996e9312a32c72895ad9447ebe5e4d714789b3da61c71f5b8e71c737939272471328cab94675d2ca7d65df4d2e647d5f52ef2b28b3abf1fb896747c19268eb5658fde4a39ae1c49db463fb5b4cd4499461debde15692b2979778f9ae93e46d646d7b55ca324eb4aae51dac69aae51a9f0e2dcd0a247796e5594a3bd7a56e469e52c739dea31df2f6886794a2bd7b1323f4b24e5e95adbbc8e71e673b3cd69ad36a256b55)
(br 138
(k 7 11 0xb73bce70abcadde3bcd3296b78f87134c51ade5ee317b8f9ce34e0e16b71a8cb4b4cc377cdc5e8ad1e6ef538712b56f1b0eb8fa6691a5e48e6e4cea63bd2f718c129eb78da3c79a46186ef39e563be3646cd3146b7978b729ca12b51aab)
(br 58
(k 6 8 0x60966e71b6af0fe57869cbd6ee30c9718e78da6f1f25e39e6625f277185bc6d378fa9c51942598a12956e1a6b74791327e68a9eb79b857c1cef2671339d56cf)
(br 68
(k 7 11 0x34c9989f4793755b3c99a9c7394e5b66e52d1b17c8b47c7c3e97a33cbd56b8c4788cdbc428c3399573716a8f67879ccccf5392315e4ad82ef15f2f71ed4739c69b8ab11e539c64de3ea5618a765847d2f7188747a6eaf22d7a34c8f47d6a491ce6b85ec6ca6cde3e28c8dc7d4e25e21d2f60abc9f29dc665)
(k 8 14 0x73dbd9eab0932da9ab0ab58cea78fc6c15f2346dde28ca5abc66a7cb78f8631de7944d5593b8c5b838996b508f2856a3bd5a3ccd15bcdc699ce898efb6a323be6aab678b7146cf1cf3349851c7c75d1c79a3733538ad2cc55ca360bbc56a7c97a9c47cdb4b98229546b771873a368fa4c39e661fca316f378fa9c8f94e28cc37793e18d555bb8c736510749889aab376786dc6d375391b23f332834d4d4898b732b3a44f6ac2a935d02d75aaf557184bb3d531de3ac9536d13938d31a65eabcb78fb8c5b94f1bbc854d1b99a4c698698f3a0ad5574ce6ecf2a69b9338da9eca61))))))
(br 138
(br 56
(k 7 11 0x11f69296b4d851d1464e8cb19ab719ead2f4c20daa313aaf2c4bd0c8cf19aaf1a6b723ead14647af6d254c9b9c6b72f5934114652c678db4ecdc69ceed3550615b851b3d622c44e9965e9845e9e6c236caf1a2188da4eadcad216bdb48b717aa32c44e9626117a569e6ab29)
(br 70
(k 7 12 0x6b5095ab70d6124ca2c8872ac35a8d1222c47a743be9225e52611e5620e6611e55ac30b1ac8af16f595a473d865220eaf1ceb11cea191eb7a4847ade82cd045ca48f5b8c35789516431145561dd432cc9790e519944b95e5915e894e92f15e611e55acb0eb59836d5447d0430d256e1b68f4a55ec90a225c62236a322c9221cb11434152458d84c20ff795a471d6451a0f611de83d24f2bd)
(br 182
(k 7 13 0x4bc67ac449d82368594e8b156828a87371831b5848a51c248e3ace6493a37b1186589842a33467accb48c2af19a125a2b70b33bda249d232673767ac460dce4adde71b04ea306b3a86a3c9c166cf60cf241cc243ce346f622cc9560ccca590f59caeca16ba1d2c68d9d591a233cca4aac63b492f24ec61c5b37b4969ac84ed2579566ca52efb55)
(br 210
(br 170
(k 7 10 0x2b22c4c2408f29d2e251ed24a409e48d8c8d2fac8f26d12921c248a2db28c7936af464ad228c47d65795a4921464faf4d11a2b19493709329b09794a5025d0f22acba22d9222d620da531fcb0cbc30dc57a2c4ac96461904b48b7bceb53a185815a4bc9e55a2d)
(k 8 15 0xa5e64a9da44cd37c5aee4ce9eb88abcdf5252d4fbc91711ba5937c1b448ba9f79226d24dc9bb6c9ba9e45e874b0614796642e872fb0ca43af16bc8e3a197b24f430efb9adf8b1d657d664cf165ae8761256a1da494dc41e4ea5c4ba46d33b297b79a597b4cc9bda4a19d7795c499b16a193bb48ef41ecab109ba3f16bc8f3a1b34bc9664ee86a3c195f4dc65b9d076d9533bdaf704b58ef2e8c3cdeca1b57a43cef59e2c49c95b284595f273bcba5ea3c93de6ea2b59b2c4e72f2b0961c6969929d4938e73beea5bc66aae4a5d17b9394311f2734e67650f2b8982bd26f1db3d246996642d7353e5e1874f999613068e34e7622e55f16ab2aee30efabd4e866a4af11e1e6c2bca74216cfa18b7a7ac44bcdabd948b1334bd1625becac696f38c63b121673a0e4adde7913a34cbd2092358e6455b06924be3b59))
(br 28
(k 8 14 0xa30fa6d1263ab34368413aa744ea145e468d2468ca5461634966929428b75649bd25294e8cd5744a97b4958439d561f4755b966d10fa5ea0432ac43ea87324918b4765650e4a9b8af34c59c2c95bbed627d6120f492669bd051d3193346d377382d4ec47ed6c3a2ea7cdeaa3bd61224739126695a111b63194da46893a4a477a756627c6793e83a8d7a26c3ba755a46c9d589e43f9425259a2dd0a1a6b34e89d5e4c94744ed2555292aaca55e61179ae99f28d330b2c914655de6825e6aa5548138c73aaeb2c1)
(k 7 12 0x5e55d253551622545a4ed242ca9238eab592f250c9fd56b2654b132a5971acd2f692490a1ca6c2aeaaa4acb092b4351eb38113ab0aba2ace334c9d2144095e428414e8668252c8b942b0d0eb21d4b12f44286693990bd948c32f6b261c8baf329566aa30cb104f8713a5e95a7f256927908bb8d1dac873aac51c6c9391ee3a4979566aac1))))))
(br 141
(br 148
(k 8 17 0x5252f2d65ad2c5bb34b1149c88efb0861d2543e4924a4ec4a49e43bcd750d6e39cd75a913588d75994950ca7966a1927921636baf34953d43d894319ad73ce94a5a66297bd68cd32df852bea5ed68649c93abee725ed73be939915f34cc353c6bc5e8652d4f1cf2b9fe049f94fb793f32cd3a5877d2c69cfd2f691162cd2e2c51747d4e47d2745d6e25cb128daf3529e57cc3af7434d533bc949b28afd0d33c296f3bc7393f225ae77d0cafcac52e7ea1a8f1fc692b44d7b1fc9fa26a7d5ca58d79fa6aa3c09812971f53d1329e4ae979129689d86d34d05ed2ca9a92a3cbc6b97ab13094936d2fd8869a9cef162d73c8519ce5d2345ea04850bd2cc6bad65e8989d2f562611623cdb689ec4779ae79d28a9a86a3dbc2f4d3779cf4b0bd77a2e3bd47739ae970a55ba16d355)
(br 170
(k 7 11 0x14b0c3812977529647e7647ce39596d2c427a265c697659bda45bb2430c49b285d588a734cd132d3a18689a8d4b36c71ac6f2595933505bcbd4b3094b5a6ca16a4944897116bd5885bb2d3a1966b90f53cbc6bac68e55c6192f4792f0f17aef06113b5d97addc749)
(br 154
(k 7 11 0xc32279926749166558a738d1f5bb42751ae77917718b73bd26524e321eb4d1c8bccd4e30d5d66453b25698fd94518a3a1a9236cb771a6630cef35ca3a4f49538b330c6dade3f791ae30d2f36ca353a2421c43a2e8fa9d86598cb1a74738d1f5ba748f8e339a9638d2e2dc53aa71f4cf322b633ad71f22e51daf43bc89729cef1c668adcb4a66a3b5e92b1)
(k 8 17 0x123a194f38d1f9b991998859c693d0c54cef2ccb736cc3286d734e3f3f2ba718b78fcec7394e50daf33bc8d734da91639128f2b1a95b63f3b32e7194723ea7a2eb1b68b1b0cdc5b4dbb78dbaecced22dd474cc5bc7d934d1ae39e7e196b729e4e21c58add2735e7659447b0cd153c77dae6e0c35291a9d1deb124e2dcb15990f2c5af5d16e3a91230d3a58db4618d71464aa953f5bd965e32c6190b58b5c4e8a329cd785858b351a60d4da1b9e6626ebaa546992632d3a43d4f2f10f53b344dca7738976bac68e4bc9726e4bd6647a9c60bbc4bcc65292f47addc749))))
(br 147
(br 148
(br 170
(k 6 10 0x690c243d2cb5cbcdb1aeb10cba5a5e2cdb6589e4578eb2d65e2d4bd898cf5896b5dda9645491a68996261e494929e9bc4c89ac45ab6f6244c97af45aac4f3a5)
(k 8 15 0x1492a633ca765587a4885cdd190f36796343b098499a864ce93b10fe5996a33d62791dec886794f733be9227f9116a598cf58d84cf8b5b992e77d243d83a33cd669de4c25e4978a7669b749d8865ad46d99eb13ce949b8b72c73e1ac9d22e6794f6f34ee6325de2dd022c458a7458e357b16eeb3522fb43bcd5c320cd0eef45259a6b266a4dbc5396ed330845accb13ce64b5a9e1173db3ccb324d3a198329cd39fe0414db62dcaf29d9a1c56250c49e481d2376215acf29c4bac4f20db3f9d74312e53d25331850e8722146bcf9de40924668ef588646796279cc9431fd570cb50ce2b5c0d343ae9e9b8ebb099b334b136e922fb792fb4917b668976d91758d9732584abd970335))
(br 78
(k 7 11 0x14b605612aec8943b0961ba991ae8b392d04998b3678b76999b3520e38d55bab024ecbed7541928611e4588cf308f35d1c66994f67e6471e066b7919e0e730d7581a0c6442e5e439626d99a21cdb116439b6cf10e6db2c319cecd308db12f5b9b6d3334588ab7394acf15e8599ed1cc850e5ecf36cb79ce6dab473ad467ac4f349)
(br 88
(k 8 12 0x33ceb217611e6758c12b4e75312a5797a2dcaf6099ae316a2bc97688496689a933929d47399582ab0cf156c1998e39b8e360561a18cf2f4cd072c119e71d944ba3e95a6e1c737b0dd471d76824dc1bc756797a5792e60d063a23d372ac859b76f156eb45e6b99087b04cd718d79b8af334c155824aad3738c55a6e718970a19f0b36c959a266982ab19a99a1ee3b786ba3c47aac5bb8dd636c479573351c4b95e5bb8e8749)
(br 68
(k 6 9 0x54c8d474a6c9457a966dcd438efa32b2460c644a8af08f57916bd11e26e16b5248b515ee32968f3098349)
(k 8 13 0x2c2507325063229555a4b8c538b54aa273712f859c64bd9e53a3c2174db0925649618c8a5a3c52d1ecf1b699856cbebae3196a7a4e348f94e19f4b36ccd15a52a55137194b12b0b1a65ab3c5ba9d1e1fcb50cb5d5545b8e3a0a3b6d19f1916f354094b17a1b67f29ea6810cdcc94e6661660aac2bcc63ca2651d49556ea2dd355574a54ebae31cde416e8f25eab11e559fe1615a73113248b5c0aac66966648b5a4a328f678b712eab15737538a515e5bb4c45b2cc915ecd1e65bb05c60d33047f858b545d6f678b753a3c5b8a4ad4b767a3e53cdc5b9996794e81308b52ad1f0d355902a70b755582e31cd9447857abb6563432762311a619605563348f304b314d8999a4a89797aae16214cb3044292eb30d66dadcc6a4aaf718a5adcaf8f8b71e45ba54cd14a3bd925bcbc5bb6d4e75)))))
(br 153
(br 66
(k 6 9 0xe30d69d1ae89a944ea8c738cf29d3a64aac4e9ce799130f6d328e9b679296487f34c8d61abc5395642e522bd0b33c73b44d34eacc539029b9c639d56c1)
(br 102
(k 8 14 0x1cc8b9ac43d3a7d23c69c7c738e794a8c29d291ce9dd887f35d1741ed239c4793b176190764aac4788fa4873acb292fa4ed271a1cf2513b191cf49ae88ca744ea9261d895d465492f23926aac8dba4a741aca4f2073650822c8e29d2268bca6d2ad0ea9494907254e6b650d624ce3ae9d4104fa39cb24d4e29d06dcd54d8bca6d211f47a6e3cdc67514f290fa39c6b3a91a9dd891f4dce32929d22e92a6ac6ca4c2af117b6abe85917a195f50e4a35c55b3e6a6151fa091f2872523e22717d2abb3528741bc92b48d4111abdabea1c96b2107b6a6d3550e921d50b15e8d29245eca9ae94739af6994ac4539c65e455896ca26ea73088f1e685aacea5a4479d562c1)
(br 165
(k 7 12 0x30c94cd44191651c64519569bc2c9b20e9bb4c19e164d8e6698cb87a0e8f22e9b9134e86da4cb119ee319e9d4dca7a5f293090f4dd0739abc30d1e5788f388a333e162751ae71361ce3238c9b608f342d461c7191868d1ce61c2d3a4bda6a7)
(br 174
(k 7 12 0x54c39d165195e5aaac3f8ea43caf58969125128f0e78594942c9246444e32a49276239cc32c465b6c83c4ed233c8ca5e58c3cd33ca745a91f29d1358ac239c3fb3c67a4ca719eb15589528d2f36c759ce8bac6a643dc62166dda48c9e423f197394ec32260c8e7b48f2cb0fe89b453a731b624b793251952497a2658d8458d4d1e54d61408c112a97abdc66457919e89c64699b658d253a61)
(k 8 13 0x1255348cdd453e4a94929a48a39ae94678b157858a8c35abc63b1146368cf5a9651d4a6ca461ac493990cf558d745e5230cb547da4479a618667ca4b1459e433d6a579621e74342d869d2166d96238c57e0ca1d9c5eece952932f282a68c39ab6ca1a9b13cc9130c3b0cd497d274a23264d048fd3469d26ea6121e8ba0e4bdb511b9f5cc810eec3738e334628b9d3715f1713b07678cf1c71741c59b9cc14f88ba54b14bcaf0d671a8c51a754e216659875322e51917292ac65947376b8bd2ac47ac46d8c935943618cf56abc6b90b6597a50d86a304fa5ed71868f85abe8c8cf59d2f44e86b511e578b4aacaf658ab6894361a74738cb38cd62c4e3b98e74092f61b06de73)))))
(br 135
(br 78
(k 7 13 0xe319667cdc67833b8e4634c56d67aeade9bc2c9badf4716652d4361962e3978c32869b8c3b7b3ce395d2450cb1719438f961332b4d672a2dcb13a90b28e58d651b2512b23229e5ee329666a5f4714e51c7d861970b47d6e0adb58f29fb3461a8c59cbd9e42ce333d6335)
(k 8 15 0x2ccd335c6b8bd2c4ba4d6f71f2baab94b25e4a22ecd0af29e328ed2c60a8c25d1760ac66a28cb10c34bd0c67d2cb294baad265628c42885a595ba3a9c8c97a58abc9f97b8c1ccfe09e699cd9e5363e3344b9cd4e1cccd15e97718a726b1f38c72534b7d249792ba119e42d1f39d94c227cd335c4292e3297b1dce6cf0a385a8ea70c951c7ca58af25d0e29d2a51b8d1212b67abc2954e8fadcea09767b0c67bcca6a6ab0aaaaca92e358cdca99c629ab7b289ad2ccd2542c9619ae645ac64c247c33eb33738d123351f1e6c13aa0450d6248ca5963352964a963371496ba86b08739bcbe162f4b114b918b192d0c6691258cbdc652d351e669cde3e8f))
(br 159
(br 148
(k 8 15 0x65c5c4adde799233cf1b491d67794bbd8db1d6abb362e39cc1bbe576916242d2e293953099503b4b0c2cd24861d24f24acd7ad52f1795a992db2f257b3491ac4a1869a3c77acc93c9286524d7b790b4bec45a937589e74a50c659866499a50d0b27e0c6b92e47d9b57216a714b8fb4c615a353d866554f5aad635f0f2bc09431d457ede3acd3a58db45d2eb72de4ae977d26e55d7b8fa561acc385b36d3651d63ac7f6d96242ceb6699511a49e491742cef3c9952141d2168dd8957162eb0e22cef6afb9c51bbc389a615cff0bc08e71d71f1d7170ae3894b0bb4d347999a36f021a629d473752da5051cdd6e30dde50d9f698594b14b56d8658b6e2f35)
(k 8 13 0x5ec2c8987f4bd1345d9e2932f8588b94eeb42cdb8f91342ec28f20e44cb51a7694643fa6a8ca048f8f85bc7d2329a9aab239e328123e161cd63532922dc525235b9fca7b28a73a912226891d43ac2d5b1492065691a2f65679230e70b5887f33ca721634e96891b6751b6b14644bb263f37256506ca12f1345eb630d5d2ba59d5d8cad34116e576c22de6f490d3146cf8ccd61654ccba17410c3ae92e1cc9f6459b352822b7695bd539ade43aca39ac663e4ac77b3ca72c497d848cd4e8e9d))
(k 7 12 0x91a3c618ab9aa46ef39c47cbc2ae4a5064632656214479466090ab7256af97b8c5589d6194f5ea26918a72de5662c668932c55e2bd3b358b92b57dce1df595843bcc23c8b7186efcc8efc6d9442cc23c8b71e71b5597ca4554b739e524aebe1572548c565c64ecac44eab29779594a65f47061dbd3a21c61abdc61cf651a74d2c651d3bb4d56531f))))))))
(br 80
(br 156
(br 78
(k 7 13 0x1f45baaa186da491643bc872ac5aadc9224cd12c8bb44d94388875b87b1c8b244cd45a9412deba2decf38eaa39cb7b683bd7624d6a59b3c8998e83b6c79adc83aaeca39cab2de6a6919e31e5e738b7b2a2a4bca7346da33e6a3cc5ba66611f4d23cc6f184d12c83daecb33c9d429db647d3329dce1bd6e8d)
(br 218
(br 138
(k 4 6 0xc91f44beda4516ea8ab2176b7326ea326da8d)
(k 8 13 0x454753512a9ab248fa661154e8d26ea391b8f873956bb24e665387d718719f467ad4348b23c8f338a943488b262b53894426f274c5133e87d38b244b652ea46c958e8b79a8e323689cd54a1e73329d1a21d1336d9236d3724ca59b689aec898a5a3ca5b1e6ecf23e988db9ba9eca38c325c72f0d252a54348c74cd1a64b6c67a6f13d098451860992e333c719f69e41c49c7c89b3da2296bb1a6cf176a5a8647e9e9bb8e8241c9bb6c46d4b5db9c44d8e718af9b869c1ce755b3e6616f1b31c8db8c63a0e98a6eab23647d466db24639e54e75236a38db1aee720e93999331cf37538bb226b7aac6d96583b1c93a5e8e933b2aeb37678db1e693d3ca7cddc6891e68992744c89a5f6f5593353c9dc1c83d0c67a971363aa65948fa6ac90cf8fa95c647c73ccc8fdb48994f52dd66f51))
(br 36
(k 8 13 0x8dad43e93342b243e8c753a34bd2664794723c5bc7cfe44d9e23c64c6d4e31c6792aa52f5c66108d5d9c61f47953833d166894e9516eb50bb649f44a16e235b6bb0de2ed1ecf12a6da9cc3651561ceab2dca22cc42adc67d0c9b648e71ce7f16ea74692f0de47d3c67ccc3e90ea708f69a2d7b1506f0de21e3e7f22673b3d1529d8e33c37aed151ce53a2ac754d1e22c3912aa704a779ce89b3d1555851b3cbb0f35d99f331165dad54f1b6739e6a79b87d1b65108bbaab2bd08212a95c7511761ed6a10acf3cd4a23cc74685d9ec33d165388744d2f5aa3d7a89)
(br 204
(k 8 15 0xbb54c73b1c36e3e99c6ca7975a0b8c89913638afc7d338d94f718bdae88da34bdba933b694b504a70f6519f66a392668996738e3eb68dbae8a6c7e6a751b636eea0c96dd346d94a54d7b75c293311a612be91d743497a54d1330dd4a0cd6f2505791b7310e337a6638cc91e54f4d227353ae8422d2a2dcfa33d6a31c3896479528bc9b41fe6a7d1c5921b6b51f438d333eb248d1c89315f2d5b64aa26bb29c5286947b3cc256428dce67ccc306cea5a5eacd045db44559279ba9ceb6511355885639372ad1a47d7a6144a88d294a7331c6899566f22cb238d8507d1c8e2950da3e8e2cd64d44a9aa253eb253c46e9e9994e8db68f33242c83d3caf6ea2b4a0ab23c9d4348e24a8e73ab2473a36cb15)
(k 8 13 0x2d428d2a2ad1a550de590de791f423d9e14a8b19e52cccd12c8c13c8b523473650bb33d53478db44c83ccd8e47ca78d8b7295c614a3eb8ca733c71cbc6469a2f6ba46c8dbaa6adb19e33eaad487bbcc4f423cd332b6a5a26bb11ecf29eca6114e3cb62d48791a253e2431e6653ec5a9b693329d6dd28c71e48fd370a28d130f2dbae8bb0cf3066668964608e479b28bb0c25052f36ebac907b128e412964609e742750e24a8fa334554683daacc73a8615e8bb2826104a254a624cc33322cb20c3a526697e14a0aeb6d5559351)))))
(br 68
(br 100
(k 7 9 0x1543aaaa9ab044d6f261156ba87512d442a83a8966a23485a6885c95350ab4d6088d3087522c3f9f4a9adac2ccea37d0a1946c110799da6ba1847394687a37699a8ab25f3724e468ab3edd444e4e31ca399a2a252c6a3b5)
(br 172
(k 8 15 0x2ab4d26f1d15d99a2b2516f6798d998bd8a8550f48571c84484b13a94a5e9e48ab0431d9e5291a33c7d5ed441cf5d2b6664ce9a495338e88a9d4bd6093f0eb33454f245455d6c4df3eb995b3338e424ac95d3c31caa20e7542cccb5a8df49b9c653eb634c9b9983d13799a96ea8a854d6b2f0bea96c74dce389ccea22342c64239e66ab0bd99a3c22883cccea46b1c39e6687cde4a4cc551e6b517623d8e719e43ab0444e67518eed4678aa494c75a8bd14669ad64281146478c138ce631c46d3463c75250da528fa31d1b2111f3f5d8bd18e69a9c6dc2c9f8f62d51ecf38e960f72b4bd4d496ba10e4bd1ebd8a8c70c7679450a49097a8a426397d348bb177512891a9d)
(br 180
(k 8 13 0xad2a9a4609e61566a33d154d8c119ebb2c61633da67510a1e88522a9436d76688da8d0afccd3fae88d42c5e9c652e171b2de2ee265bf06baa9733a68755e5852676da8873684ae95a9f855908c78dde445e3646e676d16212ea66b7d018f3343e16752f64a2a69bc941d626a5ccea231c43e4a2ee273308f6794e44e6650dc7211b6899479bc6e6bb506b9ec5721ca89146d9b4439f57a1ae7b2ba8f21685528a31e6db31c47af51a4919e1a51a9d)
(k 8 13 0x3c8791d74b5d127a38bd56d4733e7e2362b550bd3c9822a8bb1851a5f4491b633d6255ae8998723d2149998e30a36eb4d2266d96239e4a29658c9e8e34ca729ec71b65f63e31e27532767e38d9d60d4f9d8c127487913c5afac754c63a1ee399d44a590fa794bad88d9c7b52977d276e25bd1b1b75b51c6d98ee333eaa18e79184c124b710bd2493b55d28db08b1e8b2bd2742ed4a1ed7a6114a491c6c1ae887af4c131c53d7a2517ab1a8cd46c479aeaaa0da79304be93a274921a5835d23e34573ad85ded49db8c866a0c750e2633e5e6d895752a6b117f54cc738ee654ebe29cb5bec846395331c89cd45ac764231ca717b2575d2c698a363c3ea389))))
(br 60
(br 172
(k 7 11 0xcf23abd0728ed941373342d1ea98bb3bc5ac2e6e335c6b110724d76598bb678998febb2cdb651c4fccce35e8a32169b8e671aed62750b52ecd212ecf2ed623a8c721e77ac45d9d6622c64a9d19e1d5621ae8f1dea1b8d7b15)
(br 180
(k 7 11 0x38ca6d951518e2d59e9d14d1c7354793311e38e2ecf568378e38bb3d3a08ad135ccf5aac45194b718e642c7338c4b9af1b0555da964b8e737589554dc53c6c4f88798a4a8f1a6738aaf458a943993e5289d08e8f67847b3ca529d8e33d6623c47b3c47b456218e79a4c90a7d8227ce3146c71173fa1669a3c859cd7a75)
(k 8 16 0x113267152671d0a5baa3a4ecef114599626d9d458a947193e54c72bdae9154fc638cf8bacea3aa69fc9caf8cfaea2b4311746f4a46eba8aa6cd3b2cc42c5131628f206a64e899a8ebd638812c447af6c32523e45d53227611b6c746e661af3335b1f33e6227cbd1a68121eb08a3639cc58c6c4f9b65eac28d8c746c03c11463084faecc13a96154d1b58954679666088f348d75894a1dae9434c4899d4699841551f610a31d59e739b6c727e4ee3e36e67530ea6dc6f1a29440a7e9dd4eeb4d2966daea5ac67c8c3ce4f472eea3ab648d9f3f908a9af62b551264f8a7738cd2944f9d59e11799b3d622c48d9d5b613f3309f63cfc71c3d7a1b6c75eca31c6bdc9c8bd2d1b2a64f94fd994fce913b090734ca7b2ccf4a38c4f962518c76dccca5c3c6dc6f322f67f2679d2fb8717b5b266a78e3addb468af639a9e4fd564335)))
(br 172
(br 44
(k 8 13 0xbda9e39a4a37d45650da1452a2508f6688b5282ab35020aabb0db38d1ecd46899a2cbb35d2ab1242398af298f61fc5d9cc974793351887c2ce33ccab2f5821824f08f99a7ebb0e3a7a5c5d8de689ccaa2dc6dacabb11ecf1139293337b1ab2e64da2ac9286ded62ebb38d0a7516e6698e2bc67c5c33e4231e6687c94a65a521688cf57446b34bb08fa7a5c689ccde1a72118e85ccd0f1468d45a74558fe69a164690b18e7f1ce8d1164a1c62c6be7f19e22bbc6b97a8d8b8bb0754e91e7186355d3c5892b55d946b9832310b559ccde33463b9c57b3c55ac51715)
(k 8 13 0x56ca3a568ecfc67c3c31cb33a8e30fe2d5f56221f3116b254ecccaa925beb6a12b31495334ec548593138e1e23c69a825769a92da66652d334946399a198ae643d8b7b293312847a2cb53356211f3316e5d91b311a7254e81ed2abb19e378fab72cc4752a66ac62a4918e56c479574719b3338d62334e320ec78a814c7b5587b399c64951ebb0e671a5cc73a8b7b3ce34cc151414ceda073551c76d4572bad0fa33ef6918e65adf4679d48d4ec84b287d266ab266f33a8799d62ac1))
(br 100
(br 168
(k 8 15 0x14129c37c9d1543c35ccc27a8253916506668f21667a2a41e66ab24e99b8c92a673712bae92f18f3fa090f1628aa3d372ae4a36cab38c35a8eae91e677b24e9f871a9ed61f6ba3521b48d02c9c97c553fa094b5cc6395647d4b9bf2435ae6aee64b9da6676510b2c64e2550b2c477a9e7e38e1e1cf2512aa71c68b8a9272770b2c4e31e6a799858c9c95a165894f3f24b0f32a1d54e23d17150de8791e4ddce5788f38d4f33d385d8a7251f48b15e23dcf33bd871a6ea70eb93d044bcd644ee6aecceca7317a1b54e1b5163bd0f3e9131f48d92889dd4719823d91ecd0e638822950e2252c6669f2564aceb9391f9fa1e21f5d5cd479990f2af27226c727e5754799d851e1d621eaf2743c6393f3371895c544d6ae7598f2721683ccd564ccc2e2c4cf0a49f3a49716aaf2499da66f4f)
(br 48
(k 7 14 0x2f639875479331b64291a8fb0c94429472156d266a3a351e19e53ccdc64ed338d8b2cfca9a373323747c894b4dee24cc9d95f99e3471a675db0d34666c253f2238d3346c66e946dd76f211ba6933b0e6438ef35d5893f23699e6454e6649d33d2abb79b2cd49d94e27779ba858de66a645798ad54caafa23eca38e9636cb14be661633318e47f26ba38d474fc9bcceea4bd3723c29d0e97b8e2b41)
(br 96
(k 6 8 0x2268514ea0a629506d10e7d12d9418f414c52a39c43b8d0b1522e5392a455330e691d9d464951729c7da597114fb2cd4dacc4aed065e4ce2675)
(br 36
(k 8 13 0x19e8b1c44d9544cd1e14d2f388732aa34478ef47438d053145a542bc3b9551a0fe951c646d25cc8d28d19a5787b399f446c8e4c69e42ce33994d5d5a55779219f4d4973285bc8470a7999cf1a1bc5d8cd2acfe7db28e445871117414c52a2547212a690a6711762ee627db28946464a1668d26c4aadd431e629d1b655766250d0b54c85cdc2dce246a3c9b9d633ceb839e6ab0de53b8e82235b95e428d1a21d0bc910e9bda6ab15)
(k 8 14 0x43c38c7b4f8672aef6a790739ccc4a8e73f2665369f1b0e60e6715285744a710e6129643f9552a133399551ab103f9f47a22c711567d128db652669fa9628caa28c4a3690a2c499b6c9fc4c8e534470af1f6663d1b6ca2dd6518f255045b6674da790b11e3cd4f3338ce67532aae8f310e2f6975d9288fdecccb6b5f22f4329e28e4b0ba0979216ab1507346aca6d423e4aa0a9b4f041378a63e94e733a95d147b58a88d22e4ce4aa08b1a69d41c834a2c3accc7d9aa9b650550d6850d28da0c573219)))))
(k 8 13 0x2dc5d8950ed041c5b73126652cd46387d3f921338b7254e62dcbab1ca6c6d6a334951f46dad6ca3919e08f99aecaa528cf0ce33d164912e459552a35c5dcdc6bc6d6a1fc5b6822db43a688f9a9559ab116e678b7638db4948a25cfa25d1318f216884a99c9708f5d92e7f0a673128730fe4bc5c5db44aa4853150525368731c72118f13609d433c872c4959888b9d485a54ad12a568e433d765b95a7114b336fa5516e8da0875ae88daac5425cb76788f638db21ecf11f331a667c94a623c5db3c2ee9ec70fe2ae6acd378ab2ccbb19f6510b3891f4f1cd1636cb31b6a7adcfa1a73f4cc67c95314856a9d))))))
(br 88
(br 68
(br 148
(k 8 14 0xbb12f270bb49e9a2eeaa552921a44d1d6caaae9479ab2aac5449c8daeecaaa94d0e65dcfc5d8dbaac9f1a2ee2a4912b9aaaa50c85b3ca1976e735e6642c8ba5c798e647aec75a174b9f8972ec50d76a5943b7d346bd948b9af558d8e725652c8f6197aef186d78ada4a59439fa4a60d37287478a8db28c2aad45394361c6ca196b27a6847916bb33c46a7e8ab0c50d5f9fa4eb5b28551865ec56b3811865eab234595a491f655ad0cf8ba6e89ed66a36d9322cabdf4e325639e869b1a5bca93271a22ecbdbc9adb4cd46899f5faac8439d861cd9e1de41b0c23daf330e671c5d255d91729c41b0d2e28cbb30cbd0bacf458d749d6a790eb4d64223f659f8ef8a8c910b9fa2ac3a783ba8c79abd4e3bc1fe4ec92f490b3d1652c6791e4adaebb998cf4fe4a267852665dd94799d62f64f554956b51)
(br 141
(k 7 11 0x7352c619ae971de45daebb22e6b85723e8336f1230ef36d0ab619925dd94958a599c9bb698b2868336f1250d9222f4356d13bcd74718d76d90b4d7524d72239d1722ed7b68c344d4f1ce719b743bc8a714f7d64d349ab166daea20ca3a2ad7248e336c6bc57125ec5d9a335176a1c86f25f593550d6a1943176ef43c99a4ea74797f5949519c60bac518bd5ad0daf49)
(br 113
(k 7 11 0x538a71cd1630c7357821d8234cd443cdd2b4bc3c33c9aaed3e45d0f4794e47d5f3319e14eaf18267a2e9623c4dabce623e53a2ecf30d2e1df175dc843ac7323d4e5d91733c75a9d1622e87b3cbb4b88f155526436f19ca7d0d5f27)
(br 155
(k 7 13 0x26d1f35c6dd0ca1a173f43d651aed88bb5f70a47d25b79212d6875115b6d94342e7e87cd4a1a1e8a861b9cdb176d724d54b2aaa43d35557024954f0cf33a8b246b8bba3963ad8f3a88cf42d519f86b5bc6b89b35d1ebb1374b999330e70b87d6442d0f4790f187155187328e8f2ade649c90a4f3325e5bdaea1d46fa1acd71de571de519e6ab0ef5d8cf938d78aa3c9259c61ab28f21661d0ccb49)
(k 8 13 0x92a3eef5450b1e7272be30e2633e166dcd4ae88fcd525b4853cd59253eb242c79c9e933315547d7a4d6daab89accc79c96d2487124cd576492149e93430c375a166dcbc4d53b4ad76092bb22e91d76665e5492671729ea4bac6db124be9264d0e4e50d4749ceb19f33a588f28c2376a32abca1a2e2a26a30ea3210d7a1a77150cdb3ceb8396723dce39e5e6bccc9d88b7588b29e536677917a60d2475b268727be91713b4bea244c8f2b59e256bba3c846ba5e9dc5451ea29a93528f43bc8f31e668a4b43a48eb64c9c41ece358a3a1875c1c73d3d1320f43479af33b7aac2edae22ed7bda2630cdb0d7519165ae24779b66bd65021fc99a4e1bcb36715e8b9ac4be43551763be4f4335d5626649dceab1d679abc399438ab0cdb18693b5ca19338b9176baed1f53)))))
(br 148
(br 170
(br 138
(k 6 12 0xa1c5cd13532154461116bd116ad06145946810a32fd165397a26c61ab45217a8b309e461c832bd86363855f591a7877a2c24ade2e8d11e579175f917679491212c9a7623bc7b20471165a29d)
(br 144
(k 8 11 0x344311ae811a236d5f8d90235ce67109a5e97e17a8b40823a46a7984814e8bf344ca9a24748c733065e995a8ad34f38924a49062bd7e25da249d3517b61a9f5119f6938891e0c68cacbc82b9c72ab4d5d3a33c4eafd025916a344b51a25696b6938875a5cb51de67a2d4a29e52875b0efa1d29f35073b496a714e9a4c18b5ab97a1c78b57e8e30ccf36e6a2fabf33c6d917c12c91b4bcbe88bc595ca1b6c8ba5e8357ec245cb51166d9076938839b0cb529e9279)
(k 8 15 0x71234c591f4bd5e45d06a4984791a2539ce8b8ef978f38d22f692de59cabedc8328f4916b5f3096f4ed2fd88ef3c97b5249a96f16abde2f6e55c7f2d5062d6be2349da498422dde3bd4e6b9e4b1a6a55ef7b1d2917256e735c5b8ef8fa2e739ae8312e45ce245d3adbb4c6c2fd6a092b53d8a1c5c6dad430b46ae287175e8795396f0bea48fe979ae237623cd5c7591636e2e7b116bd0923acf2a7d2c9c978b3d3ca72ce14ad64f51)))
(br 154
(k 8 16 0x4ac619a78b8ab8e252c5f6b210e654d17418d76d8a7afc6c738c38d8adabedb8b94385cfc1ae73a8f43bca4b33117af91b25733be88b8e6bdc6ca5a3685cfc5f69e53c9f0245d1f44d2523e9fe46d34d2865cd7d2376924e41c592722e756d913af838aeca39991322644ca7871ce3d35c899fcc8f2473a6f210e61ae752748d5d99b6924850cc2c0917b49d493a668d266a564839c6c89ccc53f4b2711729c93a2d7e45d8638d9f213cd84a985bbae962a6eb26f579388be0c8bd5c8da9e7e29f9914bbcda6676517d29e4e2bea78d8eb39e660f6eb143739af1b24e5aefa9bc2f4b4936a6192745a4a998b349492acba921761146715245227e6724eeb33aa4a4b6f2493324e7129499a359351)
(br 166
(k 8 14 0xa1a16afaec39e1656ebf6f2464ceca526fb1b15b2be465bd33af94939d3733f5fc293769cd7b28a4d3c11aad5d95f3329efb272664ce863aeca4aefaacd2c9594f57c6dded4b50d478d81d2be8d1ae26c775a9c42b8714194342db6af9e41fca361a2e57e4a5912b6194ec99f8a1c5cab9d68b29c35ce23cad64f8104fc5e8635e1650cacaeccdaf9432868bbae963bcf307fa1c5c7395fd1cac2d6564ce86a4c2e7e0bfa1abee7062ef2dea1b5e3650ca1ad68b1ae4d93e35d9a2fd1635d5f330ebc18efabb449ba9c26ce2b593e34a18e73bc79a86afc5c8f9de50f472b0e2afc2e7e45c799377b57d0b99933317432f251d333896768e74a5e448b947a7a27618dda433ca1b9cd7998359df2b1d71f2665ac2e7e26f3329cbeac214ad64f51)
(br 178
(k 8 16 0x525370678c373bcc5fc27cdd7623d9a2be9717998ab95e6bc5c2aebf30e2ef38a8eb22e91e0d151e72b133799d68bd5e7e25d172ce8ba665ab9c618bb5ab5e37431d6ab96928ca4946eba59433263628c91b454f29e7eef2568b8d71d7234bc5796750e969bc5e2a2f32347d4f1e6d1256b51b71729e7e25f4f22e4adb73f27e36e9e52e2e35d6b4325e5396b498dadc919438b949a58cd29cb58d92f1376d9d7179f8e73aca78d798ef444d9a46d76a58dca1dbc8ba7e675f2ae0ff4352d3f8b98d29e7f22ea4bad1609e7f0cd47bac9bd5da216eeb539572864089d704712355a39e63bd0e35f9aca4aa76f0d71ce8b29cf29f99973306ab8f653984ab8c252903b10f66b9e41b634a74c21150226cbb3ce343d8f3815ac9c93875c5479a3f3f6193f17f27538a4c9c759e73f5a889c9c26d7e2ff464fbce6751)
(k 8 16 0x999a4bd9dec89e4a1b3ac89d435e86b5a9e5ed0b99943689c450ce6c893f8d0efa794fdadf499a76a392ba992ba7e1499b2a15b172664091c2eef46b9cc79dee864ce6e2cc6bdf595a78518ba55d8dbd8e7431b73728650ece3cf0a1c72b4f248751477d26f85133a1a6e4cc38d3efa450ea3cefac298422cc31af17a190b9b8eb42e9f953cd843bda2234999e6c252c791274dcf361ca8693245911630831075893aa545e9436272a791ce77a370b492925e8ea42ca32293bd89874ccc8ac34fbe94312eb359f0a1a47519e7903a0122e9793f85e972b5914e1df7b1cd861c497d8477a4e79e1485e569f5122e45c8ba5769286a8ac67f217575d917287574b9575794939ca18d795bbd233cd461de35c4bb6e2e50e576924679d24a1a3f519f859d3acf35caba6cd296744ed239eb3432c2acd7c3361679d466725)))))
(br 172
(br 60
(k 7 12 0x10799a6c75a34ef11399a5f0b19a679314962a26d5f9993b85879cc5254bc3ccd74d91b3326697c2d1f612428aa668589b42ce65b4ef42d1f5328ead867a5691c2e7e8784daec67b345d9376d19e6bc2c4dd7e67370bbb6947aa9338a848d9e43a76c325699b44b5a490f21e9b2343dbbe6243c61c5473cce4a9d19a398bad5d2e61d2fae9432568b3ae964bcbb22f4326c77a36422be9b23666e3)
(br 52
(k 8 12 0xb27f1cc2ad82908e345cba9706da3cfecd2d411e9b2e99a8b0e6688b74862e5a48bc3c688aa12c852e243375a81d23a552d499a1e8a9244d96f2145a54478977185b8e68b216970febb9ba94418ef2dc4514e2e26c4de2e979283ce669fa42bb335a220e41d37332b6999078e87392c8467c3c55c55167511e52e2a9f845c2c9b998e3878ad4553f4cc4793385b6d76117214fd0f11e4dccd7e5549fa66075538ad943d90b21d1f7d0f347a9586484b323d9a9d)
(br 44
(k 8 14 0x87060c2d46154fe8f24c9088f9b9c6972420c8478f4492e883a3c8366a2c2ac975f9a241d135ed23117c7a834f4784793c45d1ebb0f647c549223ca31c69711e36cee41abc620db8382dccce38ba3d9a8d0cf38c9711e8b40a943bcb345866a2c778eb4ce2e688db45abd1e36d132ac47cdc8ba1ee34b88f48c9994c779bc47a2d4638c31529d44dcfe1cd5e4dd2e1cc8395e539989ba5caf378cf11a4baad5315f99cdce38b877a16ab2de8f1de42e6687cdc9091a85b8d169517e5b9151b717478b32fc83b4485a3c47a34ca1acb283290ab47715651a0d0223ca8d95331de5bc5c4391e6797e6f19e7796e85a2d2a1fcb70fe3791668a3c67a8cea9d)
(k 6 11 0x7f21654e4a37a3c5593683136578fe23cde92a1c398bd47a2c47a94718fe23e1626eb53287308f6797e6da2cea1cd151c6bb2aa5413efa1bc75a2cea9d0db455866b97a3bd7641d9a8d))))
(br 164
(br 60
(k 8 15 0x4cc99bcc6ba6a93a5f0b24e1e9272984dbcd4336ceb24f0b3f90b9790b3adaf611de6b8c3ad90f146d7998d727ee73be2a11e53b9cd7a3c6c24f4d2f4f39986bc9e164ce2a2dae73bc85b5e3626c4795b2756c5f9cf151af0b39d4c79a1eb28b7b5d2743d4b17653cfe1636d4f344859dec31b6a78a873c6c79c3e8e28c8b27c23d9e6d9ae9b19a8d99cdc4b8c122dde4f90b1864bbbc60c9d4e49c9710e8b5f89b1368b67b8c5d86d9d485a1c5a90baba2acf4783be8633b3cf61a237b3cc35184dccd2510b6790e9db0d5a9d)
(br 52
(k 8 11 0x13319c598e71de83c8d1e8b11e1574f1cd1638e4a970cf11e6114d761c723092879cd169b26e11ebb298c1485169f24e4d907689864dc8f308312d25519e61c84cc9852e41d1b0d73dcdd6a23c83d0c4795433d1f0b26ca791eb745a54b2aea4ceda38e6a2da252d6d2908972d42226cb511e23d9e8b24a9438c8d95a47d1c60d1f335f84a9c6b72b411e867b26619d6f4de164cdc68f67877ab47799e8f123779ed860c2ad19e3fa3d9a9d)
(br 44
(k 8 12 0x830551bd463ccb7927a1c946d9c66157a3c23cde92a5c799c620c83a3c36d1e55558554b8cd51a2c30c479562a12447954615d843d8631186719852e24649e662ece330a3c83578d70e3928af99a3c99a0d9a2fc2fcaaab45a343788f45847916610c51aa519e60907578732bc8d90b9b9fd864dce311b1e68f5d8db38d5f330634188f3fb0cc22671b38c33e9e43d86972bcde33c8d1fcb711e30422be9bc5b88f67c2c18d1e5545a545d861916bf0de955b867a0d462fc1bd7e7510b61a1c7789585b3d1e22c4588b93a163fa555a9d)
(br 100
(k 7 10 0xa30fe45b043b94341925156a7182399bd1e23d25a88c4a18a72bc758d4654798429c6223cc2a511b38c4ba3cc223c519948d9c62d2663285a61133c38a53fab76918879a3d3738ea28d11e608e332931286c12d2538de313a9434c4aa95)
(k 8 16 0x1e68d9fc6795e184af1a8c10eb99aa271abc5799a67a8cca28c7326a3c5587f518734da0c7595e1551e4d88f49546870e31cd4e29c83559462ac732bc578d44d47a2c478cf45a941ed362d4831dc8b3188f30447a2e161cc679768f3f8f30e7370e760c6c544c65b8f318cfe11c63176168f11ee330847b441cd1e6116e23c7623e168b1e6af11e9ba3671b04ea23c3d8b747ad4479c6c1328e742d5123647d745d8c322f0a35edb1d2fa5d1695d8c338ce6117271cebb4d2aa5443b4e21f22a793313ccdbe8cf9a86b17eb70c630ccf978c34aa3c678db9196a7b308a519ed12ec7188f1fcdecd09b4796ebf3aa744e85599d43a59438a8b35d8e311e92aec61a7471a2d7e23ca3176af6b8a315e5da3d7a1e68f20e7990fb7b0a3b11e671563cc654796641d0d9a8d)))))
(br 60
(br 100
(k 8 14 0x556ae2794e5d24a3ae62751768d136608775199487a1626e67610ef29cea438a329de63ae2f5319e2794e1373342ec20e3151b7331cf0ba99ccaf857a195d9a86091653c3e9629447a9e4e13f314d666e309b48c71a96ba53d1556d33ba94fb2a3a1df1f14f47a68bf28c315944b94e739a89b29c8d296ab1b155494e24d5a2674389a335557021df4359c87cd497c9555b097568451e04596867791bafda46da3ab0a9aaaee66337)
(br 180
(k 8 14 0x21ca741cdb266e7136d729a576669294342c6dcce6a9893130e41d0b298cf334fe45daf33b09474c4af9369aa1733a9a3c8f91f9d913b091f2873bae9432968aceeaa2fc97216ef2ca5fb9c45b6e6a53c73d6c9d953afc7ca1cce631b24aaa94357c4d93e8ddb5254d45a8a32d5b7553893511a5ae7567266d72669ad0d55b0925535351df55689431e75f22edb98cdc9da2a4ac8d456aa19ec3236b0c5c7397d67cce6a4ec998eb5d4d64a4dc99d0c8fbac26e2edb266cf22a67bbe629d135a3857a1a6e2ecc156cada9e9ba76a1cc51d8d877cc51d22c77a9c5eab725a5937182adcd49ba57559094719f4322e53a3666e3)
(k 8 14 0x3328bccc92cfc67c9c67cc475b3257edb3521636d314d6664d67e4ce1f5d19e47e6b5526290a6a30c6bbae8e85839d5a8b33467a8e6618689d1c45d3639cd79391a3ae6b331273f9af0b47d844d9d624d6a2fd165189b668f324e6dc7c9fc2c758eb938eb4d91a85a6b3347873c7c469369accc739af0b39d4c93a6649d23a188fd75759d95f47ca1cce62908bb4c63a30c53b9cef36e6a4fc8fdd52128e6dcd6ab1b08bdd455d5393a87652a677d766249ca1a675d9290f14c69127b2b055b9a94f0d245d5f60ab735aab8c9f94749eaa0ca36c9e8f18613e2e1fe66ad18643d9e7b19ea39a84ccea30d4b5d0e3c18f654eaf652973598893df53517e3fd864a9d)))
(br 100
(br 74
(k 7 14 0x20e4793746da20aa4994cd15862e619370042aafa314b96d094959541e8aa012661d8732a925164cca1c6c99f05a924ea9e45834d0c0a2cc1ab96f4dcfe23d378a8739f8e323cd12bb1730ca1a2cc199d049b88f0ec554593745cd130c4dd6e77a868b23e9ba5ed25948dd74478aa01c09331cf531d68f4dd83310e323cc3998e329d2e4dc93de5822f25d1549da4e99964939c51751)
(br 70
(k 7 12 0x266a8a8e1fd34518a3af8a7a69d44592f171468724e8d88b2487346cb639d462bca39984b9471b11f150e65794733c391712e51c6f3a531e687851c3dc65a4a34cd0f9b8492864cedf4d4d48fd56375b0bb0b2329848b8c22bcb2329251e23e6e1b68bcd4a3d34198ce9bd56367f146266a0aa35f3a8eb4391b9da2f2f)
(k 8 15 0x7310625c694bd1e4d09b47818c7a26cfe97a3d5e0de8f5199426e6e50c8ba9a3d478978d8349151ea3c4bc6c3f94147e040222c6b0e69707a978fe8f3087338c49c7a30cfe97a3ea25d09329ab623cfe23c02a888f08a7f248eb2ecaf1fcc211e970ef2cccf478f68b34a943d82add687a5c2c94a5594e7f1cc539514c71a4ce4a36e7eaf2663f86f858e2a3478184a6092bb349568f0e6519ec68861928b3398f39b9568d9fd361d66da367f1cc479c69720e5b8532ad1b3fa8c51a6d0615e53ccd0f1b71510b45e6687d84879d66dd4c519b626ca72bcdc2da66a5a1ee32ca9a89ba6c6c4c55e2a8821d6af154b233c8334aac23e667588f879cd1638c75d94479c6471c68dd3c8a88b9893f92c8c38d6e3f9cd0e75)))
(k 8 14 0x9b07f398734b8459cd3f370d75a8e617e731ae654b873195271b1063299ae31261fc5fa2ccd21644e6e9746cba08a77a5cca8f1438b9a2ae93330c9ba36d1a68b7989410eba6a3a90a622529a554b8731ae98c6d6a5d485ccc47c5439e675d0cf99a1f4d11e4cd15a1cc5169512a4d84797e9711e9f25439914538b91b26c8f3344dd367f11e9ba5da211e71a6c68a6e973064a2ecbf5948d89738caba1a174f136732864d9339088f8aa1e9f459d44190f1871b187374b8bb4dcfe13347a6e39b0c5bb3d1646d375aa942cb3f454afa165923fa92865cc6f42e676d23f79a09435f4299d438af245ceb5d92823db6bb2663beca39b0c495c6a393f43e3e24e66bf9a885b0c5e4679c72a5ac8515aa87188f77b0c45d1f8da1e50e66bf23e87b3e629d)))))))
(br 96
(br 68
(br 64
(k 7 12 0x2169aa1c85a266345c5193e53b9c61aa6f310ebd0a738e6a1aca399aacbc97315b4bb88c3606ca29f4bae84be4ea5c2d1f1871517a55b8ea238c51c56ab891d6998f32ae1628c8f1475325e73aae2a2acf32f5c7592cad2a4a42d3338eb239c519573514f25ae8e321ce72f4f32aea319)
(br 36
(k 6 9 0xff214bc39a1c4395e8f0af41d1eab0de2ec5dc2d1543a6c538bb28c53b9d0e0ff2121d2f15321d4e57a6d7a28c3bd16bb14628d1715559741cd4e1cd2f2bd7a2bc85a3d5675)
(br 50
(k 7 10 0x1ec518faa7031a9caf2e8d2c30ba28c696188fa9ca364a1c4d95e1e7211868fa168719656d872f53af430e3e1e71f454a79b91328d1e9f09f99a3625c8f52c874be4e25c8b17aaf45dc64bc319f48f5397d08ba88870d775a49747788f859d62aab)
(br 218
(k 8 16 0xb2950871ad5621d4e7d115638938d87b17664a1c937193338d15083d9c619f543958a79ba5e2ed1d99d445e6ea8e90b50e2b5925653a667194b85cd5565d043cd44d8979a9744ba15562ed3e38cbcc2cf35696a692664ccaf25ea7649e63cce74cca712e79b8c8da6621d2f93c2d567507a5e6e21cc4da174bb49271363946452cea3ecd6ba38d131e72110b63a1e23ddf4b2168ccbea21df1526ee322a4dcceb2bd)
(k 8 13 0xa72149508e3089f3c885a7221ef351564da5b45dd446112e592289aa735d5542c88b51137593eaf45190b5e84f95e6e21c85a4cbd8d8bb32453af493718a70ff43164579a26b0638a9f5565d11e24c9f7982aa8d926545d1e6af27d7a0faa3aec49ccc9794b93c2c4bb8caea72acc55567512755a3617ac723c21ece97c6c3eaf2b2cfc8992a97c9cc4a8657569bc949b2d2e16226ab23c31e7e93a970ba88bb25c9b1a41f54e51b24879e69313524e979f48f5395e4daf44d6424bd2193aadc652c690ea9327c4f8359470b3a92152cbaab2f2a68a3ae8a752ea2c924e90a5ea5af66625ebcb13552ab5d12ac493bbcd443bd4355885aacea39cd218f4329f515ed662b7d)))))
(br 64
(k 7 11 0xe328cb526aa726a4993ef324e9290b9ab9c23d215392ebd10b38d463ad330d63fc55561dee31271511e55c2d5a29cf339c53af4f238c719343f8e3136c756c54d359195ba93f2f535ae8c32bab7308ab565252b35d268a5d7429c9b59c684389549a9c4390f21dce5ba8c5ba7c93a361cf5d99aacea42ca72368bb0c85a3693adc99aaeca52c752667f1ce930f352e6643e8ea71864ac7c9396e55b8ea319)
(br 74
(k 8 13 0x490631c8ef8a964208c630c64186321c7192483fa165d8e5152c83f9651973a1c46cf38c8c72ca4c9f0de5349231cf26242cc6429cba368f239b28b2cc53910e2a8b34106f2c8f3498a877b8cb727631a8c438c649a8b249c8f20c316ce5592ba4ccc7a0c64724e40a75b926cb49309391865b89232d242cd662a2bce72dc3bcb25bce45b8c3216b724d243ac4943a76738e35bc6422d33718e35388f4fb26a25111b8c8539c64918e53d17719645394171c656e1ccf30b2b74981bdce794f873216999bc8d9f44dd6e9726626245a66411e4dea332a3e88f17c7d289514c54d2485f3ca9d9275)
(br 66
(k 8 13 0xf25d14424c7195a1bd564f85330d36691c6aa89b29e9a5dbc8e44d93e1cf59be9998e8a241c871e5921869b1ce79a4c9f0b227c9b34aacbb1510e4789357887b8d3342d154d8872ccaf4b88ca4c8f288c715a8f16647a5c79887618e35ba6cd229c972728ca4cba6108a8aa3aa699a1c77d4754d308595346490f8c859a4df4a238c9310e559045391649944718ae612ed44718e316e71a4d5e1c6b32bd2e232e7082b7538a74dc8f31d3e26627c72410ef23d165911e298e3459a55675)
(k 7 11 0x46c411444b8ab4791b11f590e3a8a2b39519645453647ab24dc8b21c51a3e92491aebc8f32baef35cea1cd252735da8c641df151854e1fd2e23715519e48584917632624d20f349ccc539271f29249453d36f226cc221ecb0b3cad44e4b218447871a4cba590c269cc834a6c85a3c0e6ca8a8a773a1c9f33248439bc8c21df494e5598aaf4f2ad)))))
(br 100
(br 68
(br 148
(k 7 14 0x9f18ea51de63aac73a9aaaa4e99abc47d3e19493133388fe8f22e9b0da97579561f4558fe8f53b6c579335589b25c8ba4c9f29cab6d8f349c9731d0e31d2b6729230c731e68f0e246a4c77a266da6d5e266c72bd4a3bd8111e6399f391df5155877a3d4f4b2365d94e4cd5e4fd8e50d3f4e59e1ce4fb0caf29e3ea32a2226af1deabb28a724fb11e53924e61d46ab2f)
(br 50
(k 6 11 0x10e8588f8fa8c06b49ccd15071499471f63861c7ca8a9241e731547a6eaf11b4de3e36c8b28d1e3ea9c31ccf23d0a578f31c7134589ac1d46ab)
(br 218
(k 8 12 0xc23c8a9d2ed35d0e351f92dc91bb886129679bc86b62429cc23cde571d2853c3c71a8f1b30eaec9f0215689947331df1b2670fb4cd48a94e31c99aac8aabcd64cc77aac63abe8625ecf29c4bb8cfa20f331465594ecf1dee320f1547ce4518a55e91a428ab17a8f268bb47485184fa14b430ea5e9ac7d15e5397a8f0d610a4d47937184fb75e485da3c83aace319e2ee4a28e2a850fa1ad8e288e2550a7639c630ca747984ba15eab38c388b22acd6a1b1c4cd4e5e90bab8af8aa3c4a1766b06b55d0c619652b51)
(k 8 12 0x14b44c44dc647a7c689499288f61a8ca591761a940eb1f4558e13c3ac551e47e6eaf14615e5d478faa713e26739544e20ff514e47947af44a889ccd1b2ab15b48f328c859c88f1465d0c43d15427a2a85a8aac4ce2623e962671314d99b8c89a3cbd4f8cf0e7250a6399373311b8f8f387b0d4628c6394697d54858ce51a6e8dc7c4ba5e7d0fa4cc612ea3d4e1d63ae3e30e66c726663cdc3cd278f93f8a86b30e668f57851cd441e668aa376922b8108522e4e41d2f99d45577d))))
(br 74
(br 168
(k 8 11 0x23e1fd86a308e3bc89c7d864582aa7cfabb1463eadc23c62a50d65d8a321cfe28c55ccca623c85a8c47b1d4e49c42cccae90b99d8471459290e26584438a2c4cd5659a14fa4904a4287d1086f1886338c71acd6e176c3186899bc99a2d46253151c72724e5f98e83ccd5628c3e8f4518e2250c54a5916e538a5338369f57631cfe29c676688ab0d331f408a52b3266ab4290b10b93a1eb321623e1ea709e65a951651)
(br 148
(k 7 12 0x8b9a369524a1a6f7d29261a2a334a24549fb0ca7c094f27fb116f939731ac67dbe6799156618cf4592753c54924cc459b4998743e8e4d1ade8d262998b71c9314cd1a5914b9f8bf999c6d20c777b443bd86999c4c28e2519c92f18e6f1767d2168b13e4da16c313f858f393a9cf36514b6194e29d4b22f273c893ccc5524e539e73245c47e8662e7ea3c6c8babf33b48679c675add5f49c5a6cea5bbe734d)
(br 58
(k 8 13 0x5e4778ab689195393733d0731ca799d944be9e2dda2596663cd073bd4f6d18ebb84b8eca33d8cf1f4d251ce3a98a31c6a797d7447e9e688bf2ad619993918e511e54e15654cb7539a2498a8a333c8daa663c7c6395653ccc1cc56bb3117642c4a5a4da1b4312c8a222c5fa8c45aec29a948d93193a9cf34929659d81939379f92714ef33bd079c8da9df39b69990c5692326388cdbd07b29c918b03274fc518bb839de1c5c739ae871164bc924b488b29c936506222c937d2d2188935d8ad0454e1e939535067229cb6924234de1254e3111324b46f20e3395a48f9e4388a22ed16688395392493d86cb4d)
(k 8 13 0x5350a46ce636da438cde3ece4939699883e9748d1c71d5b672ae89994cd1146a7a69244294655b325913e46c679eccb598c7518719ed4e790b2288f2049459a471abe858bb939e43a09261aecc728c3e9869f1c65193eb738868af339237310a349c49310c4389243ad6e294e22888b1f493398c898a9ad2aba29d4dcc92417649368bb3f8e33987151ce48f86330e6638cde1fcfa0db3153da418c51af89b24ea7798c7a69e473650bcadcbcada346cb4320e9b1e683a36722beb8dd42ac739e6a724d9493849b2d766223439d663356f694e4af956189645107230e3a469e6920e4a7a6e83a34b4e1435a3ea1df4838ab36d94346fab2d7439ce35b8a7c2d173cd07558c7599a44f88f5b9c461907559668315))))
(br 82
(br 148
(k 7 12 0x13310ea72320f661166a27d0f3308bb24a3438d862be667113e6794e7912e3c91fc1b223cece22d33898bb2bc7798f131c6bf1c68719679a58cf51cd4579a2a7a2e0ba97985b122e7914330b6245cf38d296d0da63645c97a9c53a5fa52af51938f30fee39cd544cdc6a88f3c1939c8871a1ece186ce94d5b2ae2647d4638c77a36974d)
(br 168
(k 7 11 0x2ec398c726a341894d19f75024aa9f422850ba128627512e148c7ba853845a3c4a353a9132fc5fb8c71934bd94153c923542897cdc8f0bf42b8cfa61266458fa116aaa9a110c4ba04493a26979f443dc68dba9644788745847916472270b1fcea07d27adaabd84494294423c7da78e342d8638cc31c65d29775a088531c63b8c5dcde6671)
(br 58
(k 7 12 0x732bcc23ca4c184f6970e23cada6469a850e32b9ce2ecf638ca71671fb3a1c24c4a249914288519e713bc9b5f8e30c29b4388b22e9b3cd2c4af32b48c7585710c799e6438da66a33c49cce73131cea08632ac7f0823894e6611e1145a8c30a62a0a72184791c74121f311c739ae94908f39b68b321c970e2af28e6b2f)
(k 8 12 0x22c4b96423dde22cc63f9a468986188a321c9238c9bcced230d073cc67e64499c9c44acc63ce1628cc73f85330ce2791693496918f393887a188870f6c728c469fc9217667a16851468d216469641fc9269bc94d2623493142da4190c4644ae9c4691c68da6943989271a4d2c2a489dc9e8247d199c92746c93a376743a261ec8725c58566852be5e4ec46b8c8f24ea4a329ac6c71a1c9aaaa31ce39cc4c42c83ccd8e4cdc68dd2ef21c47314e2fa1e45a3c5dcdc55d7642d4f1bb28998bcccd9923e8990e4946d344388db0d271a61))))
(br 70
(br 83
(k 7 13 0x3cd552cc36cf71f1166b0fe998af879f44b8af6d90e46d9a8f25e9b83b2fc678d8f31473b1b63dc7c38d7e14db697d548e28c9799b85598754954129aaa8c4110f33289b691763ce523ce2bb122a63a6f39988bf2bc7f22cfa36c30a325d134518ce651b67d479241c8479155194c66d6c5f99a7f2532f0e8bf076a306b5f9ec8212e530af5b1b62f90e7f0ab2f268f323cfa79)
(br 79
(k 6 10 0x4d45439a266d90736d0b359c61d651a266daec5db8d0a22d29369c423ce3268779c75b4bc7f9488f45c8b4962a79)
(k 8 14 0x110d62f8fa11cb743d9a61063639a47788f639e438d7e1cce33e8e34bcbf3351e21442b8d1b10b2910e15c73948858d9c64bcdb479845b91e455c647c4d1d5158d9a4718e3429967959a5c46c927595b3ad079991741d3f1bc8f668bf3bc5ea3e9620e7d1ac99a3e261c6611c6692fc42ce256d0b24b34875b90f14c948ca3ec644292485a668a9a46391bad8a67959a6c739961942f9bc8b5f86f22cd14187f478a8a163a9c6311b45f8ea8538873c648f91e530bf378a645b8c17f2f464de2fc41299167511f328735990639d1e7f2488f1255fd6c49a0e5322a71cbc2f91e7f3ca8c24abf44d3639a6e3bd075c4308b2531df194790736c6d9471f3f88f0c223c61214e2750eb479fe2a0ca5fca47328e77a3c5f8614793394aea590db4798e949c526af)))
(k 6 9 0x8da3c23d3f130cf4dd2c389134d93e47abc14edb21d133a90b4946dd565223c6114471a8a2c399358d8b72acb223cf297)))))
(br 74
(br 68
(k 7 11 0x146ab2bc49902b50a385b0cb4ae628caf2ee5619f07ad8f31de9233c67d6d49bc894b0c85a4eabb39ac43d9e2ac5aa6ece2ae9e42ce79b8a32d4af2ec519e6ab358732d44faec42abc75939388e73d9e6c323d0c13ac333e72ae9392369b1f)
(k 8 14 0x5d2d37d1a51ccc21847338903650e20eb9db48cf9cd3416ecca2a61b28b533e9a3cc579d7152cb29274275e65b9844e89d6196e679c672391de4e8f32acb7b28ab184ba26c79adcea3cd4a5a4e4ad37d0ea5290b1e73f15623d4f151df3928887294e24cc7517475e6461c5503650a3294e29cad34d948af216b70a739d0e6197463a945b8cf1ce87adc7f1565ac2eca21639e2b655365221c61c2c7f4e946924906119e490cf99e647796f15b28b51269a5349f8bb235910639da6ca45b8cf188cf248da750bb558ef575414c56f15b48b71d5150ab858b53193642d0f5bb3c5ba429311e859d62974383aee9269442c25b28cf3ada4ba8cf3ac86b26908f4f8b2a7cd21ec1ec47b3d769f3a91d0734d0ea8ed650218f79186611d51a79))
(br 82
(k 8 15 0x1d42ea344294467926712046790b4290b4e92fb68879a86787f8588b626ba33f1a7510a9d288cf594679d4798e738a76720f3b78afa5cfc0e8e33325e42f1accc9c53ce438969276162154e16f2149d393fd549f99e90a2642d0e51cd428ce34d94924b29651d52633c79ccd3a31cef26f0b14d8591b33ac84f0eb3ceaa2aa9cb0e6a9d1865a56f0b1de85a4e525907321652308b74bcea22c99a3c47aac486b2a4cdc89ca59e3cd131862ae5f0b0ea486531f3f8b526713165cc864679a5949845599e8fa5321499a48f87319e9dccd2951885a3c87a3e99b1d534a4d64cd0b04467a16492e94e29c53b0c51b1d5628c6b1464d19e94e24679c56a4dca747c55ccc61ca55e89)
(br 90
(k 6 9 0x3bd0e4913a948ab4a4927d10e3d8734987f4f9e44587b3cc8f55926890939c89213667a4c47a7cf25d0931c8e23c8e724c3e8f6ab449a4a689dac9120e49d25c42eca5971a492caa6e665281)
(br 78
(k 8 16 0xab24a8726a8a8e57114f77a165590e694d09ce79c84725f5b12cd5407471249151bc8a9ec5799e870e4c365242948ef0b4cac95313cd649084f1bcab09e7b29e6795673a1c921669ab3c4fb9cf3490e23caba2ad27aa8a1b9c99bcc658e2591863e8da38924699e6ca1e69f226cf2ae6b391864853e30d4e1ed5e1fc439ecf355a249087b3cc6117e679c6720facf10e94a72ab24821caf9cb3c79a4c22b3965aacb226c2fdce9f10b5d9271cc9b5994ecf3c9d4538f32889f388598f6e73cc28d867118672146c312f59b9c61a52858a620d4639cceab2c8972cc43a7c47c7f7990b438534be768bb0c6195b59b9cf20ac73186a71de1c53ebb07f518f6ab44a3419ea79aaaa4c6b21654cc926657ea30858f76555492ab085d955524a9e52092ab29d1281)
(k 6 11 0x2dcab23e7f24ca7565492b23cde44c54ea498415499d255934847aacb23c9d4b085b9a6d29c8611773f92885c9c616642cda43cca339b2873ec430e642dcd3694e69b29)))))))))))
(br 131
(br 144
(br 94
(k 8 13 0x4e48e8d3491762b66a791761fc53a6e2e29e3a890929d43696b3d5d99e31e2a266679d463c56b226a33eb28f31231eb249304998bb9aab5122f38911e4f6d26926a56a048ad64f20e49aa2444d1e6394755c5451ee33d9ca84af937a18979a9431b7354742ee6b693c8971d455a6aa1176a1a6a469e6b23cc67cd479a6b3d19e4755324e4baae7a23cabaa9255c535a2de4be8ab4ce6b690bbad89bd7d43a3a2a33e6759449474bc99c8c4ce8e97a47594742e88f34d0692b11ce46d4e2bc5fd0ca7a387112fb0df497a2f591e627e87418a869a3ca1999452de4ba73351e697dc424ca779a2e73d063eb9)
(br 154
(k 8 14 0x27c79b3e723c8bb0893990ecf46a7444a4431f12ac857a8ecf9ca9447cea27d2228d0247440a9c44a4de65bb045cd765394127d265589b2729f2adce5b83d9464faec47a9db68e84fc7ca7409594cc6dab48fa8e99ce54ab91b63c8cf4ceb21b6bb5c94739cacb6ccf9c8c751d33448f316e4694a34d4f4715631eb623e8ecf1716dc7c498d77396167ccef217660bcce736c3cd7699d645d90252ae6a20d25cc947119f390b7ac91233caf2de728d2053a17660a245dae44dcd75d98e60a3a69204a59ea84c49796097626cbb3c899d85724f4a3c6d1318333b48c119989d46b2565235b8e74cc4588f2b6f323312ada2648e6759056c8d335d9e59e47ccf28e23d7652ca1de59e8915192ac24957e49576b922e33ca756917b09135455b92da42b52533eb6a8d65b6b1)
(br 160
(k 8 16 0xd91e6c11b29c88aaecd2a11b2284d2214e73aae427ea5d4d452d4a127465c5d6e2dd9e364a1ac8a72ac45a3e538c78badc6394edb39d72812462ed2f678cf688d94e54223edb11f5f8db5da72e75ca9423de6918cb8b94745d4a29c65c5d3a17655b3cb7688d3146bb1a6b70d35b976f3272db50a34419a25793712b455d85bbac79aee2e2bc9baec91a8d9e1a2f317f1733d1d17edbb48f3174e996e7319f2353c3ce8e22d9e8aa666916e2eca179b66b25d4db2745f9ce679b6ab1d66d93a39d577d2ea60923aa8f3a1cdc51dce49d43799476dd4e920e6bf1e7752566dc9448a468bab572b1)
(br 172
(k 8 12 0x1e4799175bb048a8d1679175d88953a84689175b9ce6dae4458cd5794322d3309da3c957651ca749450ef64fa47335f85dc9451dd64dd435d8a2aee47175b897d4477a47331a299a9f47738d122c37c4d2b22ea7c8c3ce8e2ae2e9796d2b647336793f25a8b29c51aaf2528f4f6dac44cca745d9e1bc815b8429648916e696887325cbb6246cd84ad588d128f174bd230cf2490a9cc745d8c744963552c256cb5423655122f471a673ccd72a5)
(k 8 13 0x32ab519f531e63ce7b174bc53e8aaac8c7999e19e71284a7d1d53b49a43051b19f539e89e9748da289ec5c6d9cf4719f23bc860aab47b4a2450e7a8faa624af336ce7a3a5e53e46b91125c94234caf2a22056a8baddb222e50ae48f1a2ab39c6c94260adc45d5150b6d763646996e6da3c6d8db2de7a36e72a15386929e47a944aece2ae8647b4436d8e2d51e55a859e156bb22e53afc6094e8badca4b6cb496128d1e55b3d631d)))))
(br 156
(br 96
(k 7 9 0xa754cab142e7196a0a6a4cd4173a6429c8fadd7227ab79b844aeca7558a8a9ea0aec8da9dcf1d2669b9132671b4ddce1513ec954f197418e8d926b3391b2497a4a9a9e64d6461e6a71768fc948fba247f3231ec34f5063abd)
(br 92
(k 7 13 0x4fa74a10a18f94edb39c28e82ac959455b673a648f863c7c50a9c8fb9c53a66f39aa945084ca4b410c728d2f9aa863e2862abd1512a2a19294e48c73c96662862a264d1146a10a16dd44a8d349ad05471cf3b18f2f48e3ec91e67386c94f5be3e71b88db456c21d42d6e6a3b6ce714e42b26a21b6308e285264185766ca96821b6bb18e34cbbb7c7c5ec543ccb75297a368d33a8c7428db3ca9d431d)
(br 100
(k 8 13 0x11bb38fa47a3f250656645d91fb544854e47351568fc76f22ed4747c1d556a9cd6ca2865e5531d4be2ad111b9a9474f63a49565388a3de4a3a2693d95a3611b651d231b22ae76a3e2448cea6c95348e7b59928494ec67cbe2a494a7344c88dba7acaac8a7605ad2bf91bced4bc9b29e8b430aca9ed863a51d332b6a3a668916f67925a3a3e99de453a3e99d966aa11d6899b6b08cf3653319e6da3ea64bc36e971d638f39b9254cc14647c74f344952d11b69da5e4f4a78ea8557511e649d235d9b6b09152bc8a9b68fa98a8c95159b850ced2f17adb6389523a4757653a668aa855741)
(k 7 10 0x26a8d1d49ad454716a4ea8b1f24b330998a84ea34991135fa96662fd458fb9c3092a11ea12469d3a86396ea10cb9aa751a1fd3731c47cb444d3a1472344d57355288ea4eaf22ab74cb3c50875a9843a3a21eb2b74c8b3add1a2dc8f2754a4b48d295231332f1165048fa9943226d1504a19b89da26a163c759ed9))))
(br 160
(br 96
(k 8 14 0x589cea64cd565cbcc9f9462c4c79393d25464996a32c6664bccb9bc2c42e668fa6ee70a35b8eb39d7245c59e2e91adeb224eb739c8f146b92f22f25d5bd1435946ab4c88a94245edeab12a53a2ec711e93d85924cc85903612ac5e532b4961acd15632d0a31d699132ab2f45dac6162ecef28a5da56b757d51738639470b176e764a4725156b2aa29ea9624eb74394652d3f0b98b8bd91ccd261ceb91e6993263e23ca12b5762dd1f52493a2e9924a93a3ec95382a68f39d5652d6e5d8816bc2c388eb64979ac9331748d63350b97392724eb94dc51a7ee735c9f94b4f55147bac254ea9d9d6c75b8a34f44c98e51c55515589eaa2eb32c4a9d695b1d92454870998aa8d7a15647bac4cb5d631d)
(br 100
(br 154
(k 6 9 0x4cd371b6c71229e96254cc7a886dc9d031565c98f2d24e244fed240c52f2258ab395a8c941252799ad24f6ba123792c65b6119e42d1f4b91f4f54699)
(br 146
(k 7 12 0x31caba3caba84b798f2d14663d2c758a3a596f2e4ab31e5a1fcc732e7eb718e3ae969fbbc5188fb798e1b6a331cbb8a8cf47e0623d479fd7c85953bc9538aa5a33d3dbac9c958d9a99723ae3a28e162adb652d3754dce6a4b3ae4a19e93f196645e66d9cf95a69372e49bb9c61e970b2debba9eaccbf0a204911675e522651b28ea147d2a663a36eb51)
(k 8 14 0x2df512a281d2ca692b9e9b1be8b14f6ea184b3cf4b1c08c72ad53a8c9c4ddb24dd6218f4da8cfc979565b937af91d4bc5d25e7322e9f53e8636d81939532cf3b1438bcdc6388d31f326cab32f2aab3a87332bae4967bca9327ba9331b68f216c70dad4ae44cce245c509251a4bea3751465595e5c9438b8a3998db30a176250c5f58f3b47ca18915597263cbc6d9a253c9f1223ca1cdcb90911cb12ab4cc54578a7c49324ce9a0a324e249ea654d0a32490a4553d4c8cf54533a6dbd562446d9b4aca14a52b2217621d46d9bca7c48eb36d3236e9b8b1b64ca9b6f5c899ae442ef29e962ab0ba5b4e64fa9e8f0c236d631d2de9e95d85c9ec242c97a2e58451e277a5d14e5463a4fe5e23cb78b915545b673126759b6a19179da669f53d8f2d)))
(br 104
(k 7 13 0x54c79ae559133810b193a9799127a998eac88fa9b3f49d73511025b53210e5fd3561bc8f310e559ceb9a88815245ba648ba4f6158cb4216cf27eb7409452bd322fd693a8994e85a90b39d72aca048da88d94b43a93a4cab2a4973811ce8fa176914579a16ac9735158c9442d0213f518a369996b74c85dc2c9793247692cf216e758c5493917b093f928b72c53335)
(k 8 15 0x2aadc47d6eb91e631c43add428d09ec9d1f11e9bcbd6e9919e8ba5e28cb726ebb85ac442d9e28cc7146a1216b51469d5b82e99eb51a6918d348c67d9ca2d650e9ea5e49d0a51add3249d4b0eab914b3aaed2f1e71728b23116938b95dc2d632516f679170bab90a33aa9aa15b869adc24f0b45d6e67a3c4bd9e1756f454c84bca385a462ee2eb75283aaecb924e28d025cd842e8cfa6d15632d0d35c88124e9ba6451ae48594643a856e1328f31d37678b719e5fd4c79ae45dcdd631d))))
(br 164
(br 100
(k 8 19 0x51d2f39c99a9693c2d231d636cd951e371d12785a6e36d7224f0b6390bb792351e372d0c129e91544d185a8e79c5433d22608cf1d73358885c9eca49ea33512d6c64aa892513291c6cc760923266ab1254cd6242d824d5a31b19e8eb1cd649c54e4a46d5996c2c54ce742e4b4748c9f9a2a8c744cc67a464a4c8e760cd51e4b51d0e760cd4fb7910b488739bd626890b2dec1aae1e48db0b22b114673b04d1be90f4fee2236379a2b4ac69a4ceb22c4c127f512f299276d10c7d1ae665d3e3a53d272e33b216accce2a534c4877c2d47b8a9b1b23ac723b6f12785a3b619692534491b04a7cf4b0d948d9a2a7a66b126624f53caacb519ad9c8593bb0a9a2dd3258533266999688eb462a265339ad0c306366242d6662a3066b55)
(k 8 12 0x216aca9449d23a6ab2b128e28eb1ac947a68cf18158d649fd36cf25454a59ce7992d678bb156acc2cc4932a6b3e862dcbb0ab968aba1a7e9dc2c54d564b51e63b3ece25a9dd345b96299bcc7499927798e731c99a4e96925a5d9c8da9779127a6b135526743858bf28a48cfa1e72747d9c919337955491d0d9f35162099aed1eb3ab2b1928bb50c68973534dc489768f8e91d0c1aca9a52d598eadc969d626f1d28b255d91d6bac6165644bc42ceb5958c9414bacc2d631528642d2f54d1e639439bc759ed9))
(br 168
(br 108
(k 7 9 0x11f0c767cbc79d64a290ba6ab2b125ec919167976978bb85875ac8b12b3531e6a6cbc5d937acc2d932516e4fd7652d3f859924bd2d49d9e28cbb2dc69c2d7227eb732d0b1a247b3c7594ec9a98c917693b3d8f1d)
(k 8 14 0x12f56489d348fae21730baca9447d0ba68cfacac4156cf9792f0bb712576528789858e719f0b58c5442d524cc79847956cfa6ae2accbc999cf4712f52eb30b648a3a1771306979ce85d3499895b3e5e3173385d6563250bb638bb47885a877b28697d9c3d9972b558cf32c49d4b55a44a391eaf1d6c7a98bb146ab157751c447c9463d34a191e25ea6b24cf63e249db1218f3bba92d31e9b79448a5216ab1e68f5494b2972d23c85b1c87d4eb22ec6998f0b324e75cc7417673bae9687a8a62493d3493b06f239ed22672553450b044ce4a4cce760a9a89ac91f17652bcd1d14b10e59b3a3e28d1f0b5c8bb29447dceb1548253127126635a3e42d1e42cea54d3746c94bda9e43eca21ecf4cc4a42d0f22733c88eb58d848f9ce97d359335))
(k 7 11 0x1172662665f5512f45460947455b90b1536116e638fa2ed0aa1648f306ba29454dddebb2fc358815088ac2d174bd1ecf176d758c945a56f879b14acb7cbe2a4f537ab834dd73750e962ecb10a7cdd2b7994f85adc50b267f1d08593d47d8497cdc5190b2ed156e1e6b733e3a15ecf10e4092321d42b75284db1c50cdc42d4242d836164892a3c50a8ab70a15bbacbf21626c85a3ec29b85da2b3c5bb5d632d))))))
(br 135
(br 144
(br 94
(k 7 12 0xaf24e39d4b1e69749e8e9ea9c4f512a488cb8c91a3c8ca06b31526b1f1464749295b598a89739e3e1475327d2f1c717146e74754eb92be9aa3a476d250eb223b691369ad64d24951747450d46e75c8f325f5512e6795f4314e73c7c4d86322c9b739c68f35d1249d2f12e679cf474ed2314ba1d651da4ac471838e6b6919f593c8f31a7251e6c12b51239d72a1)
(br 154
(k 8 13 0x9d27639a4ea70b9929164bd4e931612b54ea50938f865d1c608f25ccf54ee72f21ccaf45d2307328f17b0a95b21c6752b432cd90ea9727a6cd2d4e816086152c519cd1d136a592e26ce30e64ba9ec225d4b1ce4a48d5a811e6a55cb0c345466088f2aea314315c837191b0aec157cafa386ba4a8f3067b1712e5465e519831d2df2361ac450de645ca19a1aabcede24af32c6a230cb114f5ca32a7a384094ad922e17582b99e9251828b4ec5cb9e3eb70a740865d854a56838a7444a95a248d254bcad2dd622b542cf)
(br 172
(k 8 16 0x816cad4718e33f9365bb0479a843cd867391729d6eb929614ee35bef630d1230d6a979439d856e2a66d0d51a98a1b0e463445b93753eea60ac2c38e84bafcaf1e64d8e32c26bc5471d1e8626ebec30b951de675ade2e1169b1167f23aa313653a2ead246b76785bc54a194397d44a198250d6f4773ac44ede632d3767869bcc3cda2b591d8bb3eb626ea5bccb12de4ba96cfa885bb649b99697aaf6f52c979ce2b62ea7a5e8ea5)
(k 8 14 0x5d2369ba9c8b27ab52c33b2a260d4c5bc5c61c8c618cfaacbc2deea45e7a276aa51c79ceca1abe50c5ed26911630ce7a3a76979556745bd8479c962e91ae422b474ecafa87174bc71c8d861759e8905d5396f29d4a2a2b9498c1738812de1fd0aa51b24ab442d4e23f936c114ed08e3b88f34b471d8471d4502b96196f2d479c5c2054ac30d35cc545ca4c40a923cd72a75b8b5166c116a53a2eb70f312e4d9c67a25ea21e7795a4f24493d38d7238c8a97361a4b0d6214a9bb445b946b12859f1d))))
(br 152
(br 100
(br 145
(k 6 10 0x65245474cd1f186142b76c8b399c6c61846922a92957e32c60b0c61916b3478b167854a7acb4bd3ee3097986e333eca19f1716e38d1a8b34471b0d624ae7b45)
(br 151
(k 6 10 0x1cc719454f95ecb1e665a4c5b8bd658e33ed74798a3718eb598e319f37515972526e8a8a5718a19c68f25562c31028a8a358b442971d718811c6a32dd9e4ed1b738bf23c54a96e346d37515e6a7)
(k 8 15 0x17b59d4927b7159453a3292d64b8d8496acb37312b2d144798ea2b9cbd996a59659b8a92dcaba677b16f5f8d8a8a9ccf11a544afa12bd332f75fb096518953986b12d751a28aeacf4511f4773d344f54e536c25966e27b1b73cec30d25c58daafa92b091f9b91f594d94f636073655468a256b12c2a733dcf3518618628ebf2550c60d35c638d8e182c332e6e29c51b8c7596eb11c6cfb08e730cb78dc748a833a6ca56185d39c33a34c35395e3cd0a29c75a2c8a84f4749f53a6c71a4c7195e13d1b4ed2b53b0d821828b11579a669b3ac4b94a6397e4cd4f1b4785351ad91d5151b229cf35922a9529a548e3b0ade2a636a2cf59646cbf136619b253d1d151e73d33d6f17)))
(br 88
(br 172
(k 7 11 0x3bc4dc8c91bac2eb2392a74478974744dc952f136ad6185768691a5ead679171174ba6c4594ea979b8c38d82568c18e88f22aef1875f18261d0de64bd9e3048f7384ebcdb20a7334b740bcce754d84718a3d0cb729b517992f678cf30e3b37)
(k 8 14 0x45c8b9dea1d151b28f61236af8e348e8638e4e46d1b6528647e4646dce67cd48d9465864b1d0e6608c1798a1cdd9e38c9fd447993638ebe5bd611aec1a1dc49b98150e3645ec250d3760d9446d6eaf871cf52323686476a34d23a5c48dc5d1f3561b642b54a3656e33cb7366e2081cde86abae31739e8e46e76494a3ab4818ea5eb04b728ae79a96f1872516e691de798eda4538ca916710d2ca91b250cac10e222ebf336c260d94b0c745464a4de6651d4e38d8238caf45d3366d35e60cea72bc7b23d1d14e4cca3c957e51d5ef35e860903611e659d1451a7a99c6dcea925e14e61b8d37a68235c6c391915515ce1e651b8cb2d1537678bd23633dc74d26e71b063b49))
(k 8 13 0x27c691e44ab4414ef34993e2b2750e32d6b2816196ec119e33d6ea11ce39d6ea91823053d4f85395ac123ed16193d47ca75b89ea8ea773838a74a113ad167cd433cc3468a72dc40b0c53cd5834d24622e8e9e6d210e3cb8d37ac915a48a29658da9c1ed4e79a46e31c693549652df5922e56582a98caf457966215376789548c8b9599bbcc658cb47cbc4292b1b61879d2c34cf447cbd6e5087997a73c65525246ccdc79d8430eea54a931d0a5cdd9e538a34ed6454cd5a2a5)))
(br 164
(br 104
(br 154
(k 7 13 0xb74c95252cf4c0d64968c9a8cbc4c8b760d2c46e96978752dcc90ba99092a59e82e94b3d334bf1e72fa38c92653b99a9c2656652d6e11e992948d61b6442d2361a7426616325d64cd1b4bca32a2b773ac431d45249272dd43b08c31669d4c84ca764acf)
(k 8 14 0x58497ac423d552eb2a585921b3615299558563590e7478995990b48ece3ce8625f3d12f53d1ccf14385a5e3cccfa3df4a394e67dc59248c4f616b7166a2972f339ccf3244781ed1e5cbcccf39d662670b48ca2bcece51d33a1ac6b32512555c91d0d93152362e497b1c923254716e4decf0b45465b3c9d96e978a3a19478dac6c218f5b32c3cd7232d8eb32161d53f4bd475393d30cef58a3c8d99633d463253f4bd4747d9c858f358d0e4a27a8a92d4bede2dea68f16e2dd4e58c6caca5ea18b74bd1e30ecf3709212616a3a2a48ae5322169f26479adc2e8b74cb0d831d))
(br 100
(br 88
(k 7 15 0xb9266a1d4c48ab623dcf4706728d2224cf24494314e91224ba5843fe2571564ea5c55946c2c79859bcce747cbcc495daca9b2328a1d64a42ec22e2a3cf4a1d9c59d4f2fc49474be9a26ca91830b26eb7accb451c4b5e753478b7565729bc5495a66a891ba38c11253a91b714ee1630e4667cd453c77a86c3a68c12064ab0d4fb08a730c779748d33e4b1d)
(br 168
(k 7 10 0x2353511e5491d4951b612c2850af97afab2dd432c95b08892a64a226ea294a92550a512968aa5a23b615d596a195d19e9acce5e27b0b51c67cbc6965f712d2cacd447972cac764a9112d97a964be7a4bd37798c773843b8c92b1e3ac1)
(br 72
(k 8 17 0xc119a3cf0ea70f39accc5395f255744f4328ea6ca2a7923a8acfce79293d216a727a9927a8ba789ec9515ae91b1976130666b325a515713064a42e36474a5cd496dc58124a9ab04d77909b2e53226485a8c71b2d4e26c8db2cde48ca539d16455254cc4952f85a36a71233c94a73a2d6638cb915ecb25e42e4a999846f1ce6598b79a9c658e779a2cd76715e46d665c8c1928bf19f4b45a674327a3f9966394748d2f4b5190c31d7184a95ef31972f1331d6c9252468e994b98a8a34bccb3bc4fc748ab9c4aa9697bcd4e8f0f311f8992a5a8e94bbc8bf21735476ca7d)
(k 7 12 0x4bc4cc9997d94a28bf4f4a3e355d27b75be92fa6c9485cb4859a59e999516cb351259ec7499a6aa28e39b83ecd63629c65ccd4f26f150c39793358545accb451889af97dac8a3b8c94928b3a58999ea5e1d5473585885a9c54ccd157384c8cb2fd52e30879ac6c85d164638c3692b3d26e638b371e6471abe9ddf4859879ed863ac1))))
(k 8 14 0x1cf2f2677519b35474a91e6b90c25cd4412fc8ae2cf4c8999aa3a5c4b95ea44b296e4dde6738b5d65472b2e38e8991c6753428914e999c7659a88756479d2c66591b2aa32f5eb04294b94891da88751c6996088f46c4db5cb908b5cbcd6221d2f0eab1182f35b852cd4478b910a7512f47a6e998e82bcda2dcca990f2759ab040eac18ea6b511715665a1fe4a4bd152e212a8f2e537accb44bef659ce6a7cd61635e464943a91b4d045a3c832e8ca18cb326c833a91a998eac5862449296eb109916eb19aa745655ac70cb48aa258cdd9ed9)))
(br 168
(br 104
(k 8 13 0x58427b5327b2f51c85a8e32e5f7108d57c758599f5992892a870b19f2f8ab249ea8e9790b51cb5cbee22a69bc2c999cf47137679e673cbeb239e2a17423e4b5996ac432452e7aa1dbd1e33c679968963869adc589928119260b1c495e664a3ea634d2f1de34d0f5f04db0c9f2dd021c4895287158bcc5f9669796e608b1a1cec34d6e34ce7479d5731d0e22a449c492db098327b575b93719361658c967433e565be7aaae24799925490b5cd865e1925b9970b2e25cab2e70b9d094bb4a7ef30cbb797e52c39d4d37acb3e4a1724f989564ca3ea044f9d58335)
(k 8 13 0x42c38d02c32dc40aa44cdce3cd0325d4b6190b5bae4be9ce5bc8744e3a42e5e1272f42ce74755214473d657147572bd1c6d890ab0879d645e96f1d5ca94b5aca50c61dd435b06b226ecb2dd2a58533a59252554b0cf9ba66f3a992d52d0b39e8e137acbcc99b9e762f499b044399f2532cb78e8a1dc485983590fb5d1c638d1ea708f85b0c7194bb2cce5ec904ce9a23eb2b192871ac65a52cc906794e48d343ad65632527a53571565632d7989111ec90afa694d58c94859623cd4d64cb65e1864aeb2b126e32d872f16f4b192ac91349e9627ca53267a2cca797bcc858cb15aa797b3e6a09b5894a60b0c61b24495925892f29a9729b4761b8c192b73050218650ed652adce611677b245bb0cf347d4c698b334d2658852bcd6e25c60c0c979a681dbc5bd2d86b91664952f6196e67b1e3ad9))
(br 172
(br 140
(k 7 12 0x5d44e89d5b95a5a8892d485c082eab4b52f4f299125b38894551e42e8626a5e9d4f2b92f271a2a448b74eaa43a912197378e8409928910264d946593e44972759a861d949b91e5c9d49b9966b9ce894c8b2a651d26e97a9e8e52c479ce993244c9036497aa71ce6497a59de693998a345d2f22e52e5e3366a25d4b8eb0c25ca36488526e974c926f32de9796f8eaf5c650d532c25b9e623dce992f62ac1)
(br 154
(k 7 13 0x679e7332868bd8d5727a5bd5797e94aacb4194b74ca9b710b74c952528c32dd73811254784ea9c69ae44cacde62759e294a9a5e992a48d5bb446792f069a47253a91a875ba8429e064b8a7a58b340d4b1029779850d2c479d465648f31434b25d6ec113a45c6bc2d1e9791d3bc48e16d733d6e2477920653e17616095ab1)
(k 8 13 0x979429916e47972b12665b98667963550b72a6f31c74d55e7a5e497d4cc71863cd6eb9a18b4cf533a79756043988f4cb44698d35ba843ccc35bac42856ec19bc74618b5409823cccf5086894340b0ccf1231767a183374390b97add3242cd2983612c23aa8592050cdd3d5b8b957bcc60b8c23e064dd032867f2872f79b0c4ad6e48d3750d86d72869bb3d632516e42d1e1cc3bd6e81a985b9427325ca99b860cdd4f8e8ceac2d114d61a5e6592f5ba054a5e471a5ca127b7125e2dede54d859211eafa468ea6c5999e6bc2c8e9377999e6badc6baa5632d)))
(br 184
(k 7 15 0xaba7ec914642d7b5d152b089517f5d31a4fdb36164cb457828d6e579d5a15943356e57a75320c3a12169d5c8e3548b96c90b2a4d91524bc85d752d4c986c25844ce446c9325d40866a8d2f52cd925e53d1c325465fc7c6cb3d2335)
(br 176
(k 8 13 0x13351c3ce8f2f15da1a9e52e4aa2e244786bcbccd4c97242d824bccf16fb3a048d17ea51695c9d74251cbf2ae2e6ba4b881235532f12f2de877999f676c8d926648a948d12f6192f5b92f67a6453889b0cb74c8e754a053a11ac9264518c95fa044c88714ebf33592910e7408816483945d32c1bccd49a897d1d2d25a5c9524dc6838d865bb0473a16b93a8c919691bcc742a6664bedeab851dbc54ecf57c094f29f57cc8b3a642fe8e4d6169db268b65)
(k 8 14 0x11d0754c95a1328936579ae830a66cb350615c9325e98964d14978f36268a5157ab2a3a324891937911b64953651329d9a94524f651922663e6c856a659f352cb1dc0a444be3ab4aca42c28d138926e9dd9452ecabda29915e452de63ced630cd9abe0466aaea5e6430cb7113a13a8bcd9d4b5e8799d428de6894cda42fd023cc51e85122cea5bcc4495371dac71d0ef34512e8e9e668d4f51cd938ca19e7c123791a58a916671d5cb7a8c47943c0d2ece5f94b3239997d966ac1))))))))
(br 137
(br 144
(br 94
(k 7 11 0x45c79c5445d123fc7c79a2e9309cd1d1f73a468e9350e39ade5598bb047997119e6095b8944867a2479ac8e75c85ab3e72a127691a6a8e94748d3b15f71147354757249493a6ab8cf479d4449d824f5455464b7912eb94485aa8d1b948f3286c11477395f8bc96b2b1)
(br 88
(k 8 14 0x45cf4bed1551564555de4a559a18c3346a25d33a689275a947618cd2fc8b28e2eb0ee24f63a710db32927554f645c8bd56ae8a8bf1b2c3b89372e63a45d433bc7facd848e91d5856a458af618998c39aa469db9e86a30bb8b93f6193319f1722e5fb0e86ad1295f8175868f28dcf1b0b928dce23db628e73ae4779b673a26e21134736ca395b172964cd46e7acc943bd128e967ac927458ef5a88bbbd8624a8924a3cad33526aa3d65cec1)
(k 8 15 0x9993a5ab3cc31e62fc9546cea1a785564619c51ad10e23ccab8d94556861cf4739571b28cea30c6dc6d02b90b9568d94e89f2ac7b19ed911644a3613b2546d1e39d46b91ce25c63b0c4fb9d12c1146799a20e69360a448b99e22e8f6d8a333dcea13a89f2ac949663d9964e5469d2448b8cf4eb649c8c7928a34eaa26ca851a0f32acad61b044a5ce39c9761ae456a85033509f2ade618e8923546488e73656a27c8b17e972bc73c6c619cea35c8db28d422868ab9ca1b0d831d19654d9e4fcd3618cf18667ca49491fc48cf5a56d9ccd4679e759688db1771d56456cd49ea3a9a9463cd5b431cf1b23a5f93e73ce5723cc6dab542a5)))
(br 156
(br 80
(k 7 10 0x28c67bcc978ab8e8cf79b6424eaf27e6a47dce31d7ac113e5793579863a4c9d738ef5eae4718cf4751526a2ad618ede53233c67cd4519331da78cf688991df6718e9bdec73c54639cf35998cf11573d1d3b0cf4ad5e6d9cf3523f2323e67c764ac9)
(br 96
(k 6 9 0x13ba7e2444d654d156738f32a593351de49d1f9a88f986af27e464cd4d73a645f8e331d8638cc76495118f1f455cf1d2b256535798e3232c78e9152eca2c7e46bd)
(br 104
(k 8 14 0x196750a34d53a8d09d99a3ea522a5c893534759264ea66b95789d59a64598ab778b34b8751768d252a55f877aed3d47d3ef31de3bd1f798579727528e3ea3e4d851ca559a1a644ea3e8d295ce0a58874ea648d51bbc1dd32d391b0c255e62ecea39c4f8265df29456ce2bce7bc9ac1d69932ca357d0c579767d09f5194a57c7d123bca1d3d474bcbb4544a499535cf330c740d4679c7d26c908d99a4e818bb275e62764a09b579564ab244a93a8d2da3f9e681a56a5519354dca5136af146b31de81aad32cf)
(br 168
(k 7 13 0x2f447d4a5eca4929121c53a2766a23ce7112f35e919186ad3cce75286d0e747984112c3519e6718eae424e468e2af798891c59ed914f45986214f34788b26b336589311eab1729f2a64a32c3cd1d51996458f33ed3c7992951b0c29ae75192965ccc4a722b085db888d5c73a54d47c289fc76eb2538849d3c2350b250a6cce5e1368d2e4a992a3c5fb2cc2c9)
(k 8 12 0x33c455322cb1f4f4a1ca58628b3550e9e2ae39ccfa291563abc67a869aa8e4ac922a5ad9226a9ed3c5ec9652a91e6678d361b647991f4c93523b1f1cf43a786b26a5d9b28f099779a71f1dea39766c8e79ed0d862f6ba1434fc7cc71268f8c74eb9e4ab913a2f6ca1cf2954877a4c9ba4abb33c5d9d53d073a97671275599d95924b5551cf4327b710f34ecd44c8e79996b65126a1c757226acf1e697b25b24d45ac740b369a64a594894a95e6d90bf7997a73aa433d5e5989799eaf4c97a11a931debb38d523646ca3b4f1cf3352b24929e67392db89553cce79a83a97b29456ca31ce78eae4c361)))))
(br 168
(br 148
(k 8 15 0xbf1f46d8abb3af73315ec319eb524e192af162bb52d862e42c4e39d24e850938930b61a78b152c23576c4967a6d1459c9da20bf40e2493aaf6124e449034d5abcc52c7b55e5a59d57a2a2a344a6d5cd3192589a261c541a76f1a65aa5ca9388d1c4a9b4534a6695333979572f4d92a4c918664952811de4cdce5f4a53249b9de7b454d3c2957b0b442f5ce77ac686a3157a38cf5a68653e962ec64962112c92069a324a9468c9204b15ea3c33ca9648e7688c7408e758a8e8a27c9d1ceb92a430d125e84f93ae74bd726c95233d628f1de59dcea399c945785195f3317e578cf2bf3ab0d3ce22bca233d0233ca599e63a4f671ceb319ea58e74ccafc298359d7b54ec292d0da225e79b3db236d271b6af0bd99b9d52cb18623d1f2fdb628dce79933528db5e8bf266bd549b2296c353c8ac9433dde5f95773ccd62ad)
(k 8 11 0x39ca91c6b91e67392f5ca947392faca3a34256d9492d65715491550d72bd182658ef8e93f32cc1a38e79d8c353de656467cccb3d3c51b0e5ec9196a68c91e75952844ab2f3588cf8a8678cf97896dc55985b24a592f51ac64a2accb1ce32d8ea9a24b393f3058ea9d64a913ba19039798279ae63a27e54cbc9689d48a56c1bcc2ad122ec93c2d9254b2c2acea2e473d6502c19ab449792f649710c997d665a286a385d978ef51d2facb264a32d25266778d1206c367cbc49cc35792567bce6a3ccb132497abc478cb61afc4b58664b1c4298e25f6f54cc747b3e3ad9))
(br 172
(br 108
(k 8 14 0x85a06c325e28e862d64acf28af322e6798e19f2d2aaa2cd51517e264a56197371216d1978c7146cfa193f3bccf798a2d9c81d0c2a51e3e945b3d8481e064a8125a5866a15f2d4744ccd65e26f1d26735a1831e3acf15e42b264aa1097a66ef26e5a285474be4a4b4af4c89b8e8f318e4fd333ab24c39ab045583ac9576495e6495924944957661a5e2e3cd2f5797e4fc4d67e99a072f1467995b431de2e96a569424e8999428f3a89740c959eb1)
(k 8 15 0x11516a28cbd2d4adc0a64798f2b919644a2a4eaa4268c7325123a85598e578ab2bcfa31ece3251e8917e579d496a8e9fde5c613454a247538c73a4e6613e892162266a752f57639c54c7f73af4a395e51dce998ab0439d715193e514979465eb253245492a2b815c8bf4b51522aa2dc48ba9696e05522652d1524cd1452e86a327627467946551ce8d192a9a287333e67250a928e6624a4c91a972a68a30e5b2f17630d1a9a92f8a94b9688b1debb99ab5624bc39e4a53597692d25de6473aa49aa76978bb5a4a965cb450ed23ccef54d2c276fa39d1a39d32234a916b69a6d15a329))
(br 148
(br 88
(br 86
(k 7 11 0x25c36d2f572ae3bd86a789733cbf92aec2f64a39d86a3157495ce5fc6ca59ce6797f1522e30eaf2d11659cd8d55435862e33cbd4cc9c5daae1cc77aee9a1deabd3525d48cf39ed21034d4bc6b2ae5c8cf44a3c73acf2239cbd55d6945473cb6c333)
(br 81
(k 6 10 0xbba2a66495e65e9434cd86ef2ce438f396a2a4de66cf1868da6612732495335e95f8a95f48cc7aac4baceaee70e755e8a50e5a0e6e799a2aaf)
(k 8 15 0x585871529639e862fcaf549372d0a38ae6d994779ed7662c83a585f9c5891de6dd36ae17ea92ae8fbbc328f6abd0d5f4519e55c57d1555c48b3994779b657d5c7ba6867b44b5b0c9c599ce5f849accab25e8fa4ebf3dc6c8b8cd324bf19eb530cca364b530cf68a8c312ee78d85f5debb1172f57639eae971927391f44849aaeef38ce74693aaf0972adcf1b454678b4d14c3d85cf339283c96a5d28a999865ad352515e619c4b90a957a245bd85a299d626aa516ca42c77a5d27a6e4457dc45796a59da5999273be364ce2a2a5332d65b6197a3c3bccf8a897a2a5a2bcd128acf938970717399eaf45473cce4a186e78d861aacb32d6cf19e9f0dba19522f4e393abe5e99)))
(br 104
(k 8 15 0xef1762ee9b2d2c24decaa6c9c5fd2c2a481234e213e54a364a2acb3e8427d7667e2c83a6d14b4a86a284ad95690d3b2ad22ee8a71ce9155a493cf545c49690d346d164a39ca59acc1a2a3aeae7d0e7c19a642eae8ad0c73952b3b090b15e49ef26b1a649cd3a2d9cd78eb2a7322bf0669d0cb3a6b2c54a961debba28d352c73869d0c6b2ce9b3319f45658ef39e367b11519333928c99685496725b08f349d1b9e95f1e74b1e72d1cf331ce54c6e9a85143534852a495649452d4514ab22abf4e81ac7fa6a8ac319e35aad2a5a92467b65021de55e5f2d46c699df335291b1cf3309d38d151aa307f7393e7794a0fee727c971dec33255632d5224a8ba3f695c861a74cf19e9f598ef0e799a8b251ce69cbd5e99)
(br 176
(k 8 14 0xb32bcbd2665e8ef25ee342eaea52363250a25e752951e56ae42b51a3cc7b1e75752b6492a36698ef2beae5e8cb46f0229459b24b90f357b665a33cad19e57b64b98aa643e84ceaec9126e74688aabce74c8ef36c57bcd4a2fcad5eaa43ccea2b4f3529152957a32d1b49d333066519661a4a7b146bd1e6928a32ee1645d6771d5d9233cc96c835ab4bd2d477ae44bb2449ccf5795a5ab653219457a4a7b24b571276596a9924e3d917ab9a6a51768da4ea58e78aaf5527124a939c646d2627c95146bd648e32754b192779cf335492746db2364f32b4495cf1b0f3938f375d2f0212f7194349ae4c917e28d26a918667b665a08f3cd7e63ae4d91b65eaa62a81)
(k 7 12 0x17923646d9245cbf54d346789f18e891fc63a4d7228d9222e891fc93275522d44ba65b34528a36e3662499658b9569272a69b6517a4f497dac28d926c972c396856d5d6b4962a12f5f98f4f2d32508f1fd723257e294c963b0e3626451aaa4bcbd4c89b2bc8d264bd92b244c8996497ab9135495925eaa68a2af6555475d2caac546c917366aa2a4ad22e999acb46186986702308b9495922fd526cd150371))))
(br 96
(k 7 11 0x21692d844a8c31df0b4495322f474eef22fa89c4d1485ac20bbd0863a26f37da2af43246112675b0c749f8c7718e799976267a130873b035d287615a442ebab4a2499e84ea24aab30db25844cbcd2313f172fcc708999b9ef335)
(k 8 14 0x4ccb44e9b3351325954a5ed744ca3a648a5778a52ca993e9653644ea64a2b251e27f35514ef26a7d09d9aa3f3a5c45caf446f065ecd51db384c9b33513b45a18ab9724cdf52d51467a9446d923cd72325522ccaf4ccd452972549331d30d8485a5a5ea3a31ccf3666a0cb528e75c869b3cef4c953351731d14618526679b2c9b0846d3fc0cd55d26b2db8a0424ed9a9957a38cf166d9c497a3ceca8e89912f4cb3c4bd9e5ca766a217654b45968abd47413a99678516ccd70253c51d3b3a91b25514939534ff4abadf413379beaf48b9936531abc8a399f3392c74478a318e54c2c79b3ef234b33b2866b3cb94e88bb25b335b089fc94859b2b6a3b2d04ea659e6ccd6e291)))))))
(br 129
(br 156
(k 8 14 0x15eb911f2fd729f13d93a5eab17e2fd3e55cd468a348f94e23ec157a644f51f5397e57a948f91a529655654d1333523468a964627e3451f532ad1b1325f8a76663eb98eb0c50d1b47d274be3a918f31e6a923a998c84fa4c8928250a9d230c3132af388c250c7572bd2363bca68b351a5f1f5391b4cc8dc548dc7d7e28d5e3bd530bf97aac779275fc6c77ae63a2ac595b22ac93999418a8a38fafc5c892c7d159babc5fa7e46c92c22ad1548ea6a289d0e248e82998c8a34bca9a8a7314297a46ab6489ea2b2f48c2663b6116a29d5629e2a91d4d4568b3c47e3ab2a6a38d610c2b2d053251d3f4dc5495f2f19f271519ba8b1f6489d11fa884cc7e821a71f50a9c13341193512863e9f09f26a4ed05512863e2f4ad2664e29d1d97abd72db)
(br 152
(br 100
(k 8 15 0x45c53d568cd84244ab6c92726717312938bf40c7d62a8d148ba3222b173988aa9c3faa50255d4c8c91947d4f3712e53a3a978bf22ee314f8bdbd5614e9792f5592f51d3340c5d1db0893c651f13649d4e4f95f174bd1d48ea62ec61a871709f58c8e6ec123aa3a7e9ba4e0e6d90be469d446c5454a2adb102ac9e48ca4e4da1c39a2a958b8cf45c9bc565ecb26e24c54c9471b046c89f8a8f24392acb8b8cf54d37918811c6cb8e9154dc8bb8e5e85232476869fa6e33caf978f338c5895192a5f451e7378fa8c6c93f8aa3e2ed5b48c71c75de22ee34551f4b8ef4dd2724e5e66a9db6c54cbc38cc36092765c5c9fc754f1b)
(k 8 14 0x1b28d4d46cc742fe3a408d94651a930ab6091d2a6329f1763663268a945991f27d762a55e50c47d0252a46a95244bea69bd657eb123a48c8f2751a32d4a5084ac7451aa6a529a2acd23ca35a248caca4649d457994b157595265e8f047d0e3a5665e91a8c157438b93591ab562cf10224b434d493a8633e6a26c67cd6d2792a229f1b22b2f22b254792f1474d4d59a2468f28d76a92468dd244da6e22f2f22b254792f51d6562db0714e9172a32f46d4a0d28d0d2a568854cab8c9371d4d5825651d11e97c8c51d1e5f9de9b25e47db3511256c92546ed248cc1aca933558b0c389655688bd0c92cd43cd3591a9650c8dcd6d2790a7338e23d91748c71a471b22e53bcc5f9c72f47946a922e2d65e585377992f48d47595892715297a3f1d26a35d2f21d528c823d6243aa49b466b31715223d7649c8d82bd))
(br 164
(k 8 15 0x13a3ccdb30d04274cd679b6912b25fa4eb92a2a90b909153c9de6494b924af3588b148cb7aa71d2fd860a2995444ca442664a97a86b12169a9438ea5e42d2f5588ccd6c28f12358a322fb2549d1948e6a9d15992a328a9278e925918b197d4c93d159ed91322649ea7f1da09278c84ca4eab11e2551b6b9251d6a712a9bb5e82b18591d48c8c9199aa46ef4bd86c113214f0b17f2358923294b196a2a29cab1de85a949397e85ac42c65ec38e9712aea1d6485aaf232472d24e4bd3225d4649c73a993d5f497dbc97d4c93d851f1d1631567b4442e4a3363651e461671b8e9232473f1e691cdd7e38c91cd51d0c18eafcaf978b323660afc8c8f359aaa4b51d3ea9caf938bf2c491a8653e4a48c529a31d97aac4bd5625f2739d4c51a6a3ce3291d159ec9)
(br 168
(k 8 13 0x12523e27e3ab912f32f1260a5a33cbb28a97c7e4a4be2a1472530471b2e3ac90c38f8b929647e82751de5659e33e3eb11468fb264a29cb10d724e97a86cfb7a3c779435f897a3ca332d9eab0cf9fa5e30cc14be3e1ae52b0ccf9ea875312f49d4e8588fafd86b98eb644be3e4f54154d2f137589923254e5a541157593259f0b92a2a3cc97b3c67dbc778f397df44bd9e33efa3cc92b3ede8f24e54d84798cf2a5599ea8633ca93255992d4c25ea714ebf798b7c7cbf61992b98eb445ea4a8f8db6b99e4dd4b21c9b8b3ccc5f99337b2ab35324e6dd1c929b217e815c92760d05e62f45fa96f336e762ce8fa4eb929f4313f648bf549732524e35cab54b2c3cd7e6bb063b19)
(br 172
(br 140
(k 6 11 0xcb13a410f3b2a2ac913ab91462747989db09246596a5e9e5326052550d722fd1527552812c2648a35593759caf2ccbb79a461c67d2165ea3ca7d9d438b9372f5ae45c8abcd7ec1)
(k 8 13 0xef97ac5550c333e7a4cccf32cc12cf2fa78cf18299df4e32e553a1c74618a145cf310b6bb0c558fe508cb40b3d323bca16494332447cdd2f11f1713747a468ea2ed72669788f77847bbc7faf8d7a1b3d632513245ef25c89948d1db8925b085991747c952f588f31924ec95425a52b48d1d053a6ec3479431760cd48b996918b1978c31176190b67a046b8d7af89948dde4d8cfa1ac64a1af2311e658c379c5e6a55cf319f438e92d22e96cbc97a3b4315eb395ba18ef408bb4554228d63256491729eb1a96cf15757d9f6f22f3d56c4ccb449702067331d68838ebf170d991bbc97a5a0e64a0fa23d7264a9c65a5e2e6bc2c6ba5e3be4a35e3b4324a494d755e468e8bf29c53a647d2846ba86b18bcd58341))
(br 160
(br 140
(k 8 13 0x33d029528d4b0b5d155db0937256ea42b2413abf8f8bb25caf2fece2443aa051e59ae452c308ea21c091533c4eaa71f12b27b582f54edb3188736d1e99186568b3244a7a8c85648ba88da2b3ce312367c553259d275cc942757e4fd462fc3ab3e960af35de4b364857a4f7919a938db67a3cb319ed74cb2c52d9e17adb16a952aea322ecd4c8559175fa96cb1b6a364879afd73431c6132b90e64f9335314f377990b49d371e7175593f23eb3a54b39ae8fa8ccd22e5591fa9d2d8655c91a3ea31c68ad2d7ac1)
(br 100
(k 8 11 0x5549b0bf97d7c71a3e2be6e2e65f431276591f60c7428712b0847eca6ccbd322fc91cbd4616597a64bce25616588b9d48fde56522eb160cd497a56304cb4be9e33d27a1cb4a28e36a70abe8bb726ea47d2d0a38fda5a13a8a726c8fd7c5f8bfc292f2fefa4deeb438a9574d45fd0c71a6aa1c7cef22b3f1c727bc85b1fc85d1485a4471a6e33e5ea31dec158927147571df4b45451a9769133751623ed15b325)
(k 8 15 0x47ccb28e8fa6f4313230d632f091ad59e559861465fb3c8599eab0a3479324e9725aebe4db0d023ccb088f3790b2168f4089d91b3c47917af936c358c9424d7216b3d438cf58a962ecc31864cac64a2659630d2532d4351c745c89928d4b7989925ead2f24e89955aa7251438bd859e5854b32d2f13a4c95758c9587350ef33d32a199614375196a9d346194699132a1ae63a18658a64b9968858a3559868113a33d1eb11365191730d5633d622756657a644690b58da442d5658840a9cbf61ae64ad11022fd264b4af4c9351771d097a654e49492cd5df0b5589764579584f30d736617691d67789aa3d376b9e6995888f132a709f29d729bc7cd717292bbc929376ba2e9b0a32c5b25e497d853247d4b23e96cbd7335619350934743a29c6112545ccab19aa657ac1)))
(k 8 15 0xb197e2fd4623d9a50e97351c65c9b292d752d14564aca8e855b3c8fa96a31b2bf9a82e85da5856d5d3f52d47355752db8a042657a099b2d159204ea64c967d2cbf33467b6e6a8e9172f5654744c91233d4732d5746eca52cb94ecd72257479a365f8cf2fcdb518d9196cfa599b35b8a4493a7e5e4b39d9172a7899685d27765a29334ec4eecb455e8c91438b9b6bf1b6a33366a146a5c94cb50e3b6125a5e94b8e8f3186cd186799ae8bd2c3a89379afe6ac1)))))))
(br 133
(br 164
(br 104
(br 154
(k 7 11 0x1252fb615a5511ce5bc5bcdd464dd6297c6c2de5dbbcb7cdd464deb258a5f2d19e34d4f33d6e585792c23274ab6e05519e8e72dd6219f7355467cb55197c9c93877aad5bb3a8646d324bd2724f8124e97d4712236ef24f4f4bd834b)
(br 148
(k 8 13 0x4fd6eef16e46b9cc7112648e72ac779fd3247479d957d1ce0d6b793d352a4552d1895356f2743d9c9391b1af16bc9275991baa82cca3739deb7c1893b3c8dbbc8db9eceb119e588779b38d9f95b19ecb26eb796d6479a3655e862cc79d9ccad0ec229e679def350f1253ce792d2cc5893e34d8cb6ce4dc6798f3f18e594a95bc9d1e12d2a56e8dc9d673d152c5893d953d59a8649eaa4ccafaca626ab271a9b2aab4bcc877e4c63ea5670aaa950a58532a6ade5a49c1765a85496a32f)
(k 8 13 0x4dca32c477ac65f6af3d2de548ac959b8e069a60cfc46c8dd3d1e48d663cc79a1c95b396327166586ce3ae874b06196e8f2ce7a624cad86ce55d43a58cb2475750e822649bc6d43648b71df4358c545b96259d825aec2306992c2c92c6e27148522b613068264d6b55d2f214c1586b20e444952a516e44a64938e75bac69b2d28e7799e978a331ccf2972719e63cbd6631cb7a5f732dea39ac99a5e8332c5b933679cf4f162a3a5e49d96196b722ae72a6cfa7acc64ab25194f3bd6231e5f8b4792725a93a9a33e3a4ceb2991336794b73ac451a5e28c7922a9124e992e8cf4294b2c52f3ab2499a36ce56458add4726650696e74be8725)))
(br 96
(k 8 14 0x16e73c545996e6b9d455a24a3a969fc7452d32594eb3531262492a1ece1ae99a598997af431e3a15a8f12b1b28aef12eb75888dac458bbc8aa4e978423bed649c874bd1e9fadd32d9119a293f50e3626767146cb0975996f4311999d3d1e51499ac45164a48c792c66a96d2ca2ae2aca5a9acf5de11ea7b2caea9cef0f31476bb3a86b79b9334b53525aa5a7eb79784aadc4aace1e51e7993d65a9e4e14e23e9697a4455946891de97a14af9273aa558ec92469789ba8c9baecc78a93548cb79932d25a476cea1b9cb7aa663b5c9a98e96cbe96535855f42c6aea6e0438cc72e6aeb0c544f53229c71add622c430d85932d1322dd63250919ea5e4be9638ce758cd64e254bd0ef4dd4658c552d24f359991547463c667f41)
(br 88
(br 100
(k 6 11 0x2dcb8dd40866a5053594a3b610a73c877a3ca34891229c77a2449d9e514a373a44ba53c8f0ab1ecb78dbbccf4bc54ce74796f273a85191ee733d2f49d1b25)
(k 8 16 0x1251ee36113334955a1324e96b1b12a4e96b270de6a64abb5bb5c2eaa24dd3f28c974c95ab094129625ed622d6e9962499d85e616f271b73312b5688d5bcfe9a4fcabad54113f28d5b33a1846989a5d14e4b625cec2a8cce4a2649d25ca0a66a397b3c998f39f9159b94328a8b27492a6ebb7791b13aad265ae22c8db5c4bcbc9f8db8acdd6ec324e0b3d2dce779af454ce4a09973a8c45ab68629d2711e2669ed78d86bb6c9397af40ee3f877a29e4929d48da668d5d82d51f1b13a0e71b47b0dae1d447aed270ff3711e1d5255ccbc49d1a274ead75b85d25b591321948f276aeb70999392d99a7f4d2664766e9fd0c779414cd45a788f2764f2513796927928979acbd9ed9))
(br 72
(k 7 11 0x13513acb2d4b0a8a28cdb8aaf45c4ef39d7aa91415eae40decb2e48eb1d561459aa64a52ac4bd3246ab59ed924e28d9e2ac4fce647b9c9ec9d9606f73a8e8612eef26a93a9cae90ac78d88f33cc72bb2d2833597899bbccf166c7145778ef9e8e73cd2c47a8c167275399e63cbe4ac9)
(br 168
(k 6 8 0x11d1a64cc85528ad5eca49a889439292351d4d696d91b697a32174b2a3b19364a2b90fa5d50a18f2fa586b9e8c76d85d4a8db24e6390a54cbcc2c9)
(k 8 12 0x4d4a5a74b2a3aa5125234a55b9764cc7d50d7a26a8eadc8d16ea58caa42cc52d3597add3253d4d4652d4d54ad91374792559925b3a865952d9793518ea5476326cae463996a192524a4769eb32e2a2d9d43a5830f4b292fb254b5359798b266a2d9c9694a31d0a54ace7ac913a574821b14edd55d1889dc094b1cf33454c210a56a94528ad439445b88552c4b56e8752856a952a6125e3e9de4b54b6b92924f4b5b93f1af4b1274b56f2f254c22532d24f4b24e4d52d5ba1ca2996c93f36c4ccf4ba94a53cbc518a3798a3a18974b65e666c2256ea49c8d929059249cef22a718994bdde4a54f6724e79acca5d0d550ef21e969e9276d93527b2d97984c084b56ea56c9457341))))))
(br 168
(br 104
(k 8 16 0x196c71e654ae55315331d7654ccc54ca94a9632729aa1d2c55ccb2cf43ceb12b09674cd270bb9594ba794ba19674cd2738e758925f61b28a599ea1a5e65ccc97933b3c9eaa28733073d9cb3958c5ade3e2de873f49e9b29106648811d467a34a3c74778cd2c439a35ce2852f26eb167d64468cf58d36662c4a58b15cd04c993c94674c1475299f8b90fe34ce7ab98eb710e58a5e8f27a97b2c73b064e49ca5c952f1ce97b2c95b06673528650cb55048f8b750e534d0a352e871d183354089eb0cb311f5190e4aa7ab72534326e9eb2c5b95f8fa4f2f528a352d2f23e59d2a47e5fb11468ea6b6130aacb2b25648a1a4ae7137a6a4ab0b3d632d050d2a5ca06522de3a32c65d0c35c9414e952459f2f6493739c4a4ba3ac946199f2f23a67d0d6315)
(br 108
(k 8 13 0x495294d48fb24a0a348f9299bcb44a4ef9bccc2dccf8e8b716e8194a6b3f2de9b93793850adcad3063e9f894a66ef4fc67c7d3751d2c0bb4523f3f0f3a78cf9296a3ec9ece53d4d3049ac969653eb28727e4693327f41528eb64863ccc99d54a795b452574d94894a82a53265a2e5290cf3ab264a49d254ccc39acbc648cf5041bd2240a96321895356a8194a5467a9695840ad64e2b4c31042ed275b94656a0d5f1af33948abd3c8b30d339a8a6adc9fd0c5b9aec18e8d71de176ae2e4a15dd145d9c623cb5679636bc9c6bcce4ab1)
(br 148
(br 88
(k 8 15 0x133106ef47ce72b22085059e8b29cb512ec341a3a33d4d19f6199bcc41b1212760d066db3a713226de26ae0e39d6268627f4fb08a5b0cb54dc67cac6dd0e9ab712e99837a5c67ad49d47861bbc2254ecf5184111e4bb6c51a0d6f2f15f5daae4dd43518a319295a86bba28733cc73a8e672514f5d8a1aed154b6ae93a7e13b570de96aed2714f3f20892924a1a250649492d145da7e93d5db64ac3f93f51cbd25af823cd744aec5dd2c77912cd49e66ad)
(k 8 14 0x1de36e3e2b2a1b6ce715a92add8e4bc6194da0adda618ead214a2c959a8114628c71274a0a9e855b8c323c6dade5e11f154ce4a750c7568aba6f2d49c6da833f5b93fa19331874b25c9fdbd2797a94294ada6a8652d1f9288f1b6ad146a52265ebd18351836946b74a8a528e5e2976b16e40d3c32d4b4bd8628d2fa79c73a16ec30e34f25e456b2668714aec50a2832f4dc9792f5ed1442cccaf9d699d2e4a2542f4a597984518b74a9c4539e69291a28d7a2dd2a81b0b2475a66929161ad4a6494f3cc5eb2d4d16f252b4c22dcdb52c4fcbc4b89f25d6aa526692b24e22667d29ab50a7979e656a9a2dcdb28d964ce4b910ad6994f2b48fc957a35d964124b590d7568b792b3502a9))
(k 8 14 0x125474928c38a893ae2beaca819a93f1cef338e3ab925e3ce5a8aa3a4294349d1524f354758262d2727b2b25e36e4f350c397c54abc7712172accbd1dba875e25915c5352ce589b74507d2c65a53e9655e4f950ef31d1e738b15d8eba5e149b92f638c7a292fa588f93dd64ac91de9d9e6738874ed6e455564dcab937b2d9c9fcbc97d2d7a51d3f8e94f16e47cdc5bcfd1f26628e4adb12228e86cd0a33049ddd68628c38dd49db06ae4dd1d596c295133929e629ecfa1d2c33d4b4cd1e297335295d2dabad0447d65719fcbd9229d3312b951ce8d14e468953ed94739b6978a336d4b4becab8af497ab2a51de96a969fc75524fc97d9c79c7c6d9e692a3c8ad0c39e8639e4a31e5ec92671d28652ca0cfd2d97a9492a9697af57319))))
(br 172
(br 160
(k 8 15 0x1334549fd754528a3a89d8aec4a2a7e8ae0451702b90c72662a3aa7a2dc8aec44549399286455e665e05024b497a673d1e64be4b155091519e96a8b2558b2497a46a784ca7f2faa8992aeb111735d323ad022648a2c6fb451452e4c740992265634b9289bcfd3352e3a45d4b5166a26440963ad313954ae5ad92ea9aa7e4be965846c9632596b4455d4bb28ea52e4a3cc7394b51c95231df338a85ce256d9696f297651d4b0cb4a292d366972523227eef38d6e2ac8f73c553228b6518f1503b250a18ba4692a56b6cb59252d3f4cc9fde495a7ea5d94495025c94256b653d9a93f3653d29f158e97925b613b25916a4b525454ca9908f8b88f6b9d48ea5562c1)
(br 108
(k 8 13 0x2c260894d5d63434ec92d1c97aaaa685ba6440b264a45cd79a8b78e96122e599ae9dd3cb0d0d558ad2c45c659a3650cf589615a5a34d94850adccb3045193758d0c61cac47a2e678d177d3e3a22f372974f5556926f5d9acfc19eaa8cfa6b4467a5e4555ab19489f2cc4c94f4dd62cf1321cd62d731e4a33ca324a51a84c12864f937679aeb18e92f584a1169679aeb11aec19accc4bd5635ea654c979af4b536c228ca1649175885bb44a12c65629ab08cb35d9c4c96260a3cb09a2609f4a58bb475254f96a49512a116ed79b8b0b44b0a04b1aacb42e982508a16484faed172dc2e881a6b3cc497699b5d62284959aeb13265a52cb95c49285220972b19494b25f2b1624c8a1958d791cde6b45)
(br 140
(k 7 12 0x34c51b0ccb10a569e45193f5295a0c4569af295ae04428a7a8f02c92ae4794ba18f350cf2b925e36c9a8a8a323d9669897adcb56baa4408e78a895b289996e8ba54853a8a34bd12654519744be9629ca999d945592e25f3f5b9334fe2e6b9d430dde28dce6ba245995655d6e4cdcf154c8a5aacf31566ba6451b244c8737928a4be67650eb2dcd7a5877ade7e999d66a55c5d9473352c73cfe3ac1)
(k 8 15 0xc09124aaac45a4aa727e9a92a46adc9692db08c739cf24554b5142ad34a5bcca5c945b8c78a93fa5a8b43c0ae473873e367e1af8da58d78a8cb96866adc73d14515af4b4b70249492b245ab2cd335ee2a91e65494d152cb4a96950c5db3cc73bd469796f2c2bb16f8d1ce3bf1aa919632eaece8d2cf5324f69b699f8cd6355510b3d6644cda473a6ea9969335344caa492a9b69a5b449f9377789973933266739454cd9f4d22a39c4de86cf99d841cd9e6693f25926997995715225e3a419b6a5a5aa2d3441a5a8ad8479a964de5a3ce8a4ed438aa656e50c205ce6c44598769679af3316777a2e28eaf459283bd32eb0cf1ae83478cf5b9574ca5c6bccc53a2a4cf92cc8993c94b51533778a71de835ba8e5e29d3f11b454b51522bc914d55d764b4339911b810b93f85dcccdb2a9339a8cf469e55ab1))))
(br 160
(br 96
(br 140
(k 7 11 0x73ac6a32ec519925eb1c4c97a47cababa5dd95460e4812652a66d146b8b3167674bd2a2aee731d465e59b332661b2a3336ae3bd5d5d65f3f1464392e4cd174bd1f539174bd1524a8ba3f454fd6e22a8f4fd8e31c4caddaf4b)
(k 8 17 0xa323e95cb451c94408b72b4a19787551881a5cd421e9651c744b915c895f49535bc94f496c2b111f1d535495622c63a24ab16cda451829d06b193a969fa6630d2f1534a927604ba08f93d855324eab2c2c73acf473d0c9ecae5a1d73d2c63a25e750cb4549c5194541abebad2e4a4bc9fadcbc942a714ef326ee732e2ac9179a28d9a992754e7aa18b12ae5649ca31d4b095699cf42dcb249ec2b18e847d2c649b3450b338d6e64c9ca58cd52d461c779938e64a13f5b93773a8c978b393a87898a88fd1435e7a29e5e3ace358c9c1d6ef35d1e97d2c6ba57331c69bcfe6a991464f451906b71deab0ba584eae7968c33ce2a23e754f4a298671c943f8efc4c553249c9111e9994b4ff0228d4b3368a96a0428cef3ad6e3bd564fd4b61a666a3645dcf48ad2c9fa8e3ab9))
(br 104
(k 8 13 0x13314f16ed9a686598e6ce26aa5ac97d36cb2713b5366629f4d9fda49393f52db21cc58aec2ecd95b997271e74bcc89913264cfd4bc0c74bc9b2b48648ef4c877a6433990cfa7aaad9192919785b9fca32744ca9e95192916586798ea3146638c72474b67adc9994663b2e871527a55d2f3333d297434acc0f153233299324b924ea530b43b0863972b49b2b74bd2b1cf43a6cb4a5aba96ad24b543e289952f124b6c335077a8d32172a340873a8d9214277aed623bca711e265665a68715a58d929681324b1969812c45b9624bd669922aba8d3c0ae429cb1bab264f25)
(br 100
(br 101
(k 6 9 0xb349c8a9154b6ce6da5423d552ce4e5da673d1669687399a7e2442555659a5c5b94e7f93cbc9b94e265cea3)
(br 151
(k 7 10 0x4cc71a4b272969f8b392dd4a5a335d23e6c9622d6d912eb5ac64a2ceb8b0b2514fb8871aab0a9994d14a18b112eab67894acc35a3c50b8ccf5b892acc8f638a35c575123891469953c542c6c2b8a3e167612c663dc44cdb67a5b6872d)
(k 8 14 0x94a2a8d23e99137a2a7e96a8c8fa9f4b11924929ccad29523e8eb124d6c2baac4254b3939995a49f96cf42573751a66a59278a88fb348fa56a39a89712a45a8c25cab6693733d46a5a7a9921561948cd1274c8e3c4927b0cf65af31ce4dcb152ca589973a3ea3cb56e55d4b09f73cb473ccd474308b99e73d5d2e33d46166b119ea15d8a3638afb9d4753c3bd1e8fa9eeba589916f794a44598e2e6526c99b4b142db08d949b2a307128e9623ca15d88f2ed1ab1a29151769dac73d18e71a8a57ec34b36c3ae3ea31465da9639ceab19689924442b34db0a15b8910a7969d48d47ac64f25)))
(br 108
(br 165
(k 7 11 0x1672f0b72c5aeaf93567a5e2d4991ae5dac5df251455b98638d6233c35e8a93adeae33c9fa4e2049996ade9a5765f1f132518cf588b112e3ad6251adeae49ca2b3de6585455d65f4f22e4b59e1df154b56e4bdae4b58f43)
(br 88
(k 7 14 0x2b4bac74a7c544ccb4969454569eaa9619b896add6b2ea8151de75726e93a6623e9fa66a2e44b9555619485c932b72b433d3f5bcae5b4d0b728e2a0e6ad28e6743067a5eae0838a9d57623c814d4b72e447aee4f25091598995196e454a34fd33618eb4fd274cd732f)
(k 8 16 0x15724aa126492a6a266534524647de65692965cfc4d4a6d552511f4f47d6e63899197871fd4567c9c4ccb44e8ab28502204ea4fd1525b9115a598aac9d6f61285322b51a4cd3f4b54a0b75c9251265b9dd3a50a044e9427523499a5aa526a51525c88c32cc93a2ab7b08852d5429927897214ad0c340ad4b284ba4eb72cec29924ea52e8d31a6991a7454b438eaa34ccfa7c9d3f43cbc2dd3377a7e16f3f8f84c9f5439b9615354363899bbc79a9a7798f3f1199f8b78a96199cdc3ce7e96c7ece4dc31ccb8ecfd3326f15ba88518659a64658b5478b75ca04911254093246a865ea312f52a7ea28caad33330b272cf459491f9688d2662a95)))
(br 140
(k 7 11 0x3bd7557459eae97cfc32ccdbc993b28e74e89bd9473a76bb3314b38a66ca7023089552de625ca36584ee04911864b4514655846acab74e8db1748d36233cc248e5469d94a1d755a604492457b1523e9f8db5d66647c518a379add25a28519de34d3f9badc34b1e2ab9)
(k 8 15 0x36c47a6e4be86aaadc50d6e56cb46687f12ec34c8975ed14214cd9fa4ea5899568309d68badeb7ab85199a4c97b459291534c30b35e652d2da1e043a8b74293a528a291e8fadc8ad0ce36926653d2b12e61a2a5a17661c08b3963bd9d6c0c9ca7ad33f4b4a9ab664563a7a5745166a698b5e5b5a286bcb4be91b458fa7a9b945456ab575b862d336799a8127e25e3e9b84cd9d3d52d9e1168366adc7792726533678994cd9b6b26693798ab8a373cb4ab8cf704b9297615556e36d471525b33a18aba5c47aec77a6ea316e39cef4b861a5eae19f4b55d4623d5f27441a3577459285ec9d330619852e35d554e8492dd47154b4c2a5619e712e69e1245ba64adaad165eb1))))))
(br 140
(br 96
(k 7 11 0x50d4b2975d5b428cbb4508928e8b7d0e751a976514611fb2d9c99b134ba2af42976196c74aba5a3acbd1ae99a2a7e28a9fadcc723e968812668a998e79fd9d4616e990b74c92244af275669572bb334fe5e6d49f9e7792d6a7a5f651ae8e8abbbd171d6d74ce04aba8a59ed24dc7921ca347a5e9ff069735)
(br 72
(k 7 11 0xc4b2464d944491b496f218f4bb28cb4ecd51d28a26ec9b2863acea3132cd132a1b6c678f3419b74b9aa3b8112fb6a4a5ea3a575434b46ccfc8d95b4b9adc4334b94c897ccc659b33f18ea5c94738ba50f124be6b2d13bb2d15922cc9acb54a25e54ccd3f2f3250db4cd3bb2d157a2872d52e3b61)
(br 176
(k 8 15 0x19e8d0935e899cd52d52ae45194ac08a36cb2473aca25f294557a52aa41299a4e851cd51d13a8ee04622f45e99b35476d2252bd2b4f24d4cb0d399a8b654549d54a64a58cd28aa726aa564820d6e64a6a8ea345ba95521667547496a95720feb72a4ad2e49794bcea94678755bc545b97259c942de5e6692f92855e5ea5cb6e2c91e66d91b50d9a27e9d97cd44bd6e53e365ee6634e2a9aa8b650cfa5c7532612ce4b45bcd54a4bc9a997291468e9291856e65a943089d94ab46965225e3cca62abd4c9291845ba34ccaf45ba559225ed70d6519b6c90fe51b2c4bd3f94a2abd54821c7631d3661dc64bd3f35d9c8b9352293228b3792a9e8f22e63d0d7281)
(k 8 12 0x36d3f52cb6cb49da2b652d6a3a5a55d2d0cd4cda67e274a92d299132ada5cd4274ad4c91b2a52d495925ed74948ad9a97a30c9fadeae928d37982a65264d15b64dd152bb3f4b49f8b9266ce6d8d9173679a8995e85d224d964d154617a928bd4c95ac4d155d1aeb6847a66bb3514f4d537a29358d8992b68765a5847a864ee363662b653024b65e50ca7cfd2d5186119e309529913254ab6973513f52e6a5ed76e281))))
(br 88
(br 176
(k 8 13 0x54d152a654daf332663cd154d473ccc99cbd1e4d53b4cc548cf8acbd6615b334ed2f6bd3c999274ccd63ccc1ccd5f16e992aedb4bd1e4ccb74bdaf372b63bef24b447b393f236ef1d651b8d37478e74fd271d651cbd6630c991d6b74bdaf3d2664eddeb7abea7896a64738cf9bccde627ac89757b53c455061747f35d326dadc9e8cf4ca66f3ab85da3679ccd6929693cb69a2ae968cf2cd378ad9c75947851466de3cb7aaf7197d5433e5aa58d18a93735e6652c5dcfc6bc5456ccc4589968a664562fbd2e823e6e8bb3c67adcd71465eb9ce64fc7395b334f86dcfca5c6d3322e30d174bd6e2dd9e6bc569f43)
(br 184
(k 8 13 0x46cb49574091b5516e3468697e246da3a3ad45a184da0c4ab6c71986515ae8f1ae7b8d86d9a26196b43518c32971d31261a0de62a441d565e712aa33d55a28db1df3d1af1f19a19d6b4e96b558d91739c7591bc18ca3ad2d55467d16aeb71c667a6e73a8e864b53d514a1a7aa2dac937995736c2ed153d97a64b38ef9d95756e6a22e6bd3d5356e7a8a8d757c97a8c20d2e51d5c09447a249d236d21c4c23bcd754aee8b2512f8fa8624b43112c2d3f022f43d972bb19a7f3096b53db228c1c6af4528a25eae61132d9aa84cd5ca309dabe041325bab8fe613666aad)
(br 192
(k 8 13 0x1b74305bb6e871b1439ad2cabcfc1c6872d2f2a191fa595350c51d6ca5cde5a55cb5aae7995b3722f431b21e9693f8db55f0f4f0b78fa8659cae7e4dd5b53e4f4d18746d27aba9e33eb635d4b15758cfe6bf0f3f49e9a46d2d2378b0e2dbc48add5c35eaea7ab67f28e4a30ca319f3f49d2d4ccf4beaa65ad6fc1a7a56ece3ccabc948253c5abcc53a8c4596a2d50246adc3be962dd7616f7b4aeaf252dea5ab50653cb753445e962249d2a6af25116408a74494f4eab5b60a68fa5c73a8c79baca99c5a7c6c79a2e6b92373d5ca6a4696cfc5e69e9ec9d320b9a5aae53d772522e45f82495125cd0ebf45)
(br 104
(k 7 10 0xced0d2d4d4a19438d8ef99c94c691b266d26c42ea66f33d29650e664cd4b1afbccfd27c6935256b1a9f330651fcbb5ba373fb48e796d3479a5e2dc8d049c8b32b49773a49c4e8ba8357f1214f1b49c77a4e8357c97cce9a1e62de36a323624a2c55a3467a753355)
(br 200
(k 8 15 0x4ac929274be9f8d16e59ef32d2b64feae0bb9fadd2b17699d3e9a4d4779af3392da4c48b3a2eb7a68bda2eb7ab953265e69791f2fad708baf4a7569735a48fd8d6f4d133a697dc4bcc10656df5895b9e62ccb3e2c9924edba6d5c52efa58f0b2fa794f2dcf318bbed5d2f9592362473a562ecdb57ecf7d12e58d4635e6647cdb2cf5f5de141c44797451a35926d864a356f692ce5bea663eaf7992d147991b3cd325164a23d8928b25be8678a7d5d666be369a3bcf31324fe9ab729e1b74f57e8b25b4cf49989d14ea79773a53cdb57f120ce4f26aa71eca7af5324d55f53d5a3bc9ae74a2abf891ae91a64a7ab47185d2b5064d5b652d3d51532b7ab94f57c49e6638e5aad236938d796ade9a0bb454f48ba7b8b2ae33e9f3327a99798cf2dc8ad3d3d2cf9d29ea5e24b3a5b4d12ead0976d85d5ba665f55)
(k 8 13 0x1332375b2668aa5a49676147339bd5cb392536e674f26b3f35253e4e35cdb4be66353332cf272aebccff1a4d4176dbcecfed259d8926f9d2cf7996d344d6f22ded24d7122dca7c6c93bcece0d79996f4d22b43286bda6ab3c6db67046d9c48924e99ea4c694fabe265f5518f2eeae3bcc3336f62c79329e8eaeed253c67cbc67952b73ce4e5345dda67e1c4abad2aaa665b3d2b6494cdc59b6afa660e292df54dc68b5bcd2524f2fc28675b6af92b99df45497693e173259cb193299e0ca196fa6a4ae095253e6adb4f6f25bccd19a6daec4f506616be23ca36d9854c9e46d99aa9c489915fc995f5dc6c66bccb391bced3459d2b5d8ef99c96d345))))))
(br 104
(br 151
(k 7 10 0xcb2cd372c7434952d26ea1963a79915874a23f4bccd943137d586369f95f93cf45491549d0a4545b924a919ed94c893d3d4330a664d9b8d2f3a127a7a775758c679074bc48d496fa516f15b0d54abade99863d564e4ce9638aa524c4cade5b4d)
(br 158
(k 7 11 0x14f2ff633323bd9a29d5225577571dec98a7549776918e8fa9e495d74b1b12950a174a9296c252ca5a8cd32a5332d0955d95255dd1153b1363711a6b18a5d8de50a16666a97692a53257cd7de433d7666a9769a69431678b58ec33f0b3156a77998d19d172f32d16a6119e96a2f992a56e55caba3c3f9a7552cd9727)
(k 8 13 0x29de61fd97270d35b9e73f0d8ade864de2a4b496d0ec216b331e727456ca0bb5ba6ea1cb45b98bb4cfc9bc9e9a950ef8a9432ae5be9b37968a7b9e6626ea1d95352d34d9f8ef26e26f6f2a5ce2a5df332ae6469a536d33f27e2dcc9549552c743b79772d1ce9ba7e2668715b3a8c2dd522ad2a2c295274ea2c2953329d4095526f330b70af69a6cfc42c9d1a1ceab27e53b0c1df438d8a324ca71fe5a1a7692a67e5564eb74cb3455c5bae2bcb1343b284fe87654d4438b7558cf58f82c8c96d24d451c6c77bcccad0ca1e26aa4dcef33ca7add1b4945b9573ccb767d0ec2555611434a9b24dcef54e344ce6e4dc67d0fa2c8e649b9334deeeb1da69b4b)))
(br 176
(br 64
(k 8 13 0xa30d63fb5c12edbaba6653cfe51b2c1ad6e1ad5acd27aa5a664de7e0ff2714f334ff1a4f52729f3fc0828e9f2f25f374fd438aaf427f164fcabcdd4f4949794d9ba4a6bb38d312d4399a34cc797984998d6a9236799e6aa27d1710666adc9997ae712f61a2e99b1e863bcbd24a58e86c734d1eb90975c94e31cf228cab2493d52d334fd5211a4a8a35e92451897538415e9e40fea793a7ea9c68a728638a6a9928695266a99691b3cccb1e7372b6b5a2e61d0d4fc0b2429f7b63d714fe5e50d1527e8aa8c1f69e87256ce1aec311ec929e8357ca7cce96d9)
(k 8 15 0x23c53cbc5991abd08b5985d3344bcbd6e990999ea5ea507a3f8adcfcef3591b53d255993d3ccad29eb7aa8c729eb7a18459ac8736c9fcf59d33a3d0eb7127e7f478b714f271865ec54a1cb65eb929e1555ba64b924ea524ead978cf4a87995a30d254bc875ba6696d91b611e9d194a1a556e12a1fd9a19b4f45d2597adce7468650a72ce5e8d24a3d9f5921ae5693f32a6432e5e8d10e7d5e83e86a1dd32b752aa43a84394625ca397add3228d3a29e52cd76725ea7d5424d322dd4a5ed0c3f8c749d2d4565e8f5c8971465c97a7918e51924d91de196db99a7e55697691465c89f31d4b2d08f27ec39ea9f8164832996b716e2dd2ac91ae2365d9af175ba9450e2e52d2fa78d7998d792af55271))
(br 184
(k 8 14 0x732b4b52544ca8c458c74e96a56d2c5bacaaacbc8d9a636d17495762ecd35a9172d5960aacbd6e6bb4ca7ad68bb2d3228d2f1aeaba8697ad4c8a7b6b14628e8b255eaa461842a4b696da3a28cef296d34c8a3264a58db2ee369d25e853a9255eae44a8975c8bb548db2648da2ed61464aadc519b6a92f4b9a789728a952ecb918ea3618a34545a5474592b2421dae2b59a36c7f28d9625c5ba96d734d6a2d4208ca99116ad0d7a2c957a1c4855bccd6942f5354cb3a42a4a27ea336c5e9e692cf433810b76949ecd532928a75550a1fd5a611a6a95c88bd54c0952710e61d52e28cda669a53087d54a6428c519b6a9a2c945ca159227f6511a5a97495052f1345a7aab9136242ae5b281)
(k 8 13 0x12d063ac6b79fb6c9fa874b25a9fb348fa864fefabccf4a5a367069a36d5b2ae876529629e3653cb7ab93d7991f928b71debd30c51b1e87450b74b5b6a58ad6688f32c854948fa96939439fd34a5de67a24ab72ac36d6ed714e6bb4ca78b792af449db69e946cba283e996415e45ba36659c465a868dab47193f9ea9666d36caa908d8b7a199699b289aa668ac927ea286467f4d515464dc47946af94f4cd1696d9))))))))))
(br 88
(br 141
(k 8 12 0x1692775527622eb757d926c83091692982731834f54dc417f43b4aa657e5e5a473aa4349b2b750e77651de0e7715945bd8552266712bf75586d31d296a1a9e57e625ccafd96e253ce729eef1dea1b5ed20e74b2ae3bea6a3c944c5de6b9d74f1b743b08d72be5b97438ec48b852d89a3891d6798b7739b7611ae50f623ccc2ad1ce6da66ab290c14edce1cf3b18723b2868c8c739af3bb8853b9c73adc26cb72b5ce36e7ebf17e2ddceef1466d94361b5e523be3b49)
(br 161
(k 8 13 0x12928cad2824c9929592930e46b712923c831d6619072f47d5e49c93d84a4aaf53274a093297a5651c839988b91ca59e1415754f458c14c86cd064b2709da0c7d6e4a52559d4748c61c7c4fd1faba8f335fbccac8c14bd33a088b07f6197f33948f324e9989728cab95ca59e1fc45946cf1d6c3919572644a586a3176b78ebbc49447add3314b94a8298a2c4cabd86284972bcbf0ada0ae45a6b211ebba0d4c53caf2fca5aded261565a085bec541aaca4b2ab228ebf15ec3948b9252b7a0d85e615b591b1b48afacaaa176f3264ad1365d986b7b0ca4ab8afb9965afa6f31097bd85bca6ca91d05b615f291335693b9bac2bb27e99b0c93aadaf17)
(br 96
(k 5 8 0x11f2345c5b9368f91f5f898adcbf585024ad5126ca914f2755bcc565029588f99892d0646ef)
(br 146
(k 7 11 0x1472349c49d532ae82505715664216f41565b22e2acd4d61988b71475194bcc51d21b88bf1b2b7a0ab22ee524ad27739611575496f296d93116f296bc5c93953989276c851cbe523ccd72865612fb0ad32918754ca7ca5e63665f599986cd245f6666cd6452d4657d0646ef)
(br 151
(k 7 14 0x4c494a2f414cc4e91ac309215f29b08baa70ef759310ef75926ea52ca5cccdb17e5cbaec22b2eb36d513bcc4c9c649b28d2e8f336ce28f02ea4e2ea096625caf61861ca5b6b7061a9de62a6449531f48dce3cc908f394b0c556533377a8c25d41aca623cdb249c77a8e52ad1de3cc799df554dcb3cae5299)
(k 8 13 0x71c4927bad049397249e7a5869eaa85cc9e92176ef45eb2d92d25863ab88ba95ab917349a08a0a7f552a72bacc84578a793a6657c8b8a938e24a8ab6a617aa9153ac8ef6c91d54ccd27b0cc457861d5461d242bcbbaad3e6630e562ccbf918bf48d334ac30cbf99bbd36264bb2fd5230ea25cca095e559765389959d55310cfb093256d3e4f2927e5843aea7310eba78afaaca62e146b91df2991877a2f4b4fe5622c2b4a794d3e4e22ceb0f394bbc505ce53de7271e71f2920a953eab295643ad25ce4a5d7230bf9494b4adde24729759316dc5eaeb7))))))
(br 76
(br 148
(k 8 13 0x79a74798c3b291aad16e6989539d9a5eaa46992f45d9e61b648b9a566ae4918af938531d72f04a2cd0a396c8f31e6c2b2a491b7818c9176057225c3925e8d1674385bd865e4ab646d8fe1b6b73bc72b912f7392725457cbde677c64c2334ad296d9302b928d049292f4796baa8b72f457b248b9a65eae6824bcdb33c6cadc39d176599ead2f4b9b09c49fa2e50eca2a48bd94549b355b881d67d5eaa4d9031ac99ab9b08c910ab9366828114b4bcb7146cf77824d2b5bb3491a374b0a4ade37671de5b8ab24ca754cbdced1)
(br 172
(k 7 10 0x11711771b24b91cf191ce77866ec462277025c9b2510ef17a4915a792a63211eb0addb2811414e5925ca848c8c32ddc64cc99a0523738e71cf5351c55cac5196673cbca597228d39619cf23778a189b1cd062ec1)
(k 8 14 0x12d13b739825e4ccb04d1b28eb0a773c6ca3c7c7394268cbee339093b9d8239da3490eb1de8db9da239d925c8f31615bb9d821471b3acef297612442ddcec1a4c743e8f3b08c1a48a358491a8499a8e2de7628e468e8e34cd715865ec19caf45b88eb0dde758ef2de2e16e50e5ecb1e6cf0875bc5c718b78b8f338e5ec36c88f9c63ad1f4bef61c67120712b70e38f92f4962f5f1e68bd0c45aa69b9c625448b8cdb55c9d9216e23eb729de6c90ef1fe3e3ce5f395c8b324ee31565996e28d86ef1263fb9c8fa5e48d1f14f17719274bd170a35b98723778b71672773e2582192872544a95751c7c779473312a305462dd923bd86334ef67c8c28ceb38d8647c5798cb3a3de63ccef67cbc0c647cbde62f497b8e3e75b6c55ece4dea64793a3be6623cef97865cbccd36e4e4cd538fb9e3341)))
(br 94
(br 92
(k 6 10 0x1895d448c954928224aa0bce5e9d879d0647190ea25e8ba06c245e3a544799c49792375117aaab6823cd17acc848b838e2f431d72f06140c6ec2079b0aa2819289328c8f38ca4226a2b0a823cd4339)
(br 80
(k 6 9 0x38e2f5912fb8ab240b240e37518e79b0479c9593411e646ec24bc48e824964ce4a18b7305250e38bab6b23051222f593c92b48e7321)
(k 8 14 0x1251e6a8984479365793e711e63ce3246479d44a18f38cdf4225c5191e628ce792d076a1e74154492910f3a8a2412545bcd4e23c4bbcd565d479974459c4a08f32551a048da6649e8252d1ba39199d8a31dea72dc26c89246a67324224c912265eab2731b13349d4e49d6e817991b24ef38e84896e93b9c4dbcc51bbe46324978fa3cd64448d726cb7acc843e8b238d93418bb042368ec5d33389b52064a38c8db9c51bcc8dc75825643ca4ac9a48e70f2f311a3c93753d3338b26724bc0b48198aa2146c3652763cd259793f4e647712a62fcef978e791d66324943122e17f17b2ae2a891b0fe49c5ec2710b738c5b9fc3ca4ec21c43fab52598aa2610479472f50ca7c6ec245ce213f719264dc5d5a4c55192a0652a9)))
(br 100
(br 109
(k 6 11 0x8dce52914e674ba9c8e20e26512695548f31e6929047146cc44965246c8d0ca46aa662811171e6a722e79a2e6247692910a7978a74964e3cd258fd443cd021c6f31e7174692a3cc8bd0c3fcbd2341)
(br 121
(k 8 17 0xb8d745ed53bc88d28e91b49b1aa85bcfd4f4ed2f29e97b8ca7aac2fd8957e2e2f6bf4f5678f8d997d4ee22ab1b23cab14f5314ea9956627a211b2cc4508694bc4ce2e9fa5ee31554bef6c4a8753989338cd64458a9a3499a5ea99891b2ad824948d14f6556543392a639d822e2652e5234922e5252511aa9256624c503291ce8f93d9388d15e92d3c51b0c3f95246a4ea797d4425ea74691729d2a22d2245ca7508b715e389024a94228c9790eaf48dbd1e4bca322e97a15254e438a56522355f50ca3ccc9f91f1f19a2cd2b27a989b17f434bcb796e57854d66912854f275584997671284938a35f94e8107b24d5e53a457341)
(k 8 13 0x4fd3952498ca4afa532f12f8ec7cb496955712234a92375fb88a110257cb74694331ac8a95549bdc65249c608954db124ce4e58ebf5724eafcbc2556e6099743a0c5c45891549275056e6793f2324e46d8645a66a092f2aca924a9b27c9c89f28682b708f9789150e6eaf9189ccdc688a92a298abe572f14142c9e524bc46abf712632914226ccb98d6438d575b99611eb797d062eeb24e4c66e49d334ac8b92339903532468f0eba0cdd29928658c159c9d1724a504a0d26a64966f23ab847a6f31564256c38fa4f5126f412a293ca65e49454a52344a19bc8c5191e9bc7e724ec9dadd2713bb892fb2d7c4cecaaec64b8aab2909dcc51a2355250ce4195821526548d2636e7)))
(br 160
(k 7 12 0x5943ab442fd0a28723618c38b9391c45ba148ba74d2b91171e695245822726950885142b730c8b9b6509a5731d2464cc93a66ab798e307f978ef99bcc71c8eb225cc313f49d6ef36c891ca5a21e6d95084bb8c90bac51927137172b71f5b8a31367592ebf4f85bc9c77cbc4592f1755bcc4b9d6778ad3bce391a3a3bd2f146a7c7de6c314e9491f8cb6d7281071ade2e29cb7798cf1e7390cf5bb65428d)
(k 8 13 0x55ce48fa2428dcf491ce9129246d8646ce71b3175b8b72a67346c44aac539d44f9a44c6b28179b0445eb208ac22dc5bd64d216ed94695940a845d98245d1a40aa4b08a488742c48a26c55130477a86b2484db348a31c679adc7130477af361117586435954502b922e9094316ef31215b9e7174682931b739d433ce75b9a439ccf519235ba0423dce1cea340a75a235c8bb2c6989fc5d6f313441c7175b8b7738e324e5593e49bcc4cec26c50a56b9e6212ba7b9ea28d1ce13b2753e38d56f3236494854e89b3fb6d7e3cc79a9d2503db8cdb3cd7e6bc5d6e81548f31b630d6e851c44e9171434ebccc245ce3613444bd2779d445b8e2569a26911b31dc6758a316e759df1748d8618f1724aa1c6c8dd9497d6555545b614fb391e2de87615545fa4f5179a057329))))))))))))⟩

set_option maxHeartbeats 4000000 in
theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.H4 := by
  intro c hr hb p hp h111 h126 earlier h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  have edge : c 110 = true ∧ c 127 = false := earlier 0 (by decide)
  obtain ⟨F, hF, hc⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have closed : ClosedState 0 238 (0x500044003000000000000000000000000, 0xd1108000000000000000000000000000) := bundle0.1
    refine use ([(110, true), (127, false), (111, false), (126, false)] ++ [(120, false), (116, false), (114, true), (124, false), (128, true), (130, true), (96, true), (97, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [edge.1, edge.2, h111, h126]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x5000c4001000000000000000000000000, 0xd1108002000000000000000000000000) := bundle0.2.1
    refine use ([(110, true), (127, false), (111, false), (126, false)] ++ [(120, false), (116, false), (114, true), (124, false), (128, true), (130, true), (96, true), (97, false), (115, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [edge.1, edge.2, h111, h126]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x80000500044000000000000000000000000000, 0xd1108001000000000000000000000000) := bundle0.2.2.1
    refine use ([(110, true), (127, false), (111, false), (126, false)] ++ [(120, false), (116, false), (114, true), (124, false), (128, true), (130, true), (96, false), (151, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [edge.1, edge.2, h111, h126]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x100044000000000000000000000000000, 0x4d1188000000000000000000000000000) := bundle0.2.2.2.1
    refine use ([(110, true), (127, false), (111, false), (126, false)] ++ [(120, false), (116, false), (114, true), (124, false), (128, true), (130, false), (115, false)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [edge.1, edge.2, h111, h126]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x1000020044000000000000000000000000000, 0x15d1108010000000000000000000000000) := bundle0.2.2.2.2
    refine use ([(110, true), (127, false), (111, false), (126, false)] ++ [(120, false), (116, false), (114, true), (124, false), (128, false), (132, false), (130, false), (125, true), (144, true), (100, false)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [edge.1, edge.2, h111, h126]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x8044000000000000000000000000000, 0x15f1108000000000000000000000000000) := bundle1.1
    refine use ([(110, true), (127, false), (111, false), (126, false)] ++ [(120, false), (116, false), (114, true), (124, false), (128, false), (132, false), (130, false), (125, false), (123, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [edge.1, edge.2, h111, h126]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x4044000000000000000000000000000, 0x15f9108000000000000000000000000000) := bundle1.2
    refine use ([(110, true), (127, false), (111, false), (126, false)] ++ [(120, false), (116, false), (114, true), (124, false), (128, false), (132, false), (130, false), (125, false), (123, false), (122, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [edge.1, edge.2, h111, h126]
    · exact hc q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.H4 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4.result
