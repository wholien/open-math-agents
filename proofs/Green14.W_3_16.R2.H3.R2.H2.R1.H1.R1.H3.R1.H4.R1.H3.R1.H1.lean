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
namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1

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
    ClosedState 0 238 (0x10010044000000000000000000000000000, 0xc1108000000000000000000000000000) ∧
    ClosedState 0 238 (0x4000010044000000000000000000000000000, 0x100c1108000000000000000000000000000) ∧
    ClosedState 0 238 (0x1000000010044000000000000000000000000000, 0x40100c1108000000000000000000000000000) ∧
    ClosedState 0 238 (0x10044000004000000000000000000000, 0x10040100c1108000000000000000000000000000) ∧
    ClosedState 0 238 (0x10044000000010000000000000000000, 0x10040100c1108000004000000000000000000000) :=
  ⟨(br 78
(br 146
(br 132
(k 8 13 0x4dc73225a5332b88e7d2d64b7ad2ce879c6d24128bb3c93bacd7485a625a471d869230ce7ac88590b4fd5b39d84b8ac34919e2dd0248d645b9524e4ce7e4cd81a79039b8afcfeba20e33e9f33146839ce8192371cdeb224edb21662cbc99cfc999b671cae937d0b32d64e28e164d90b26d8e574af29d9208f2742c7126d767516e41d8e21ce731d7631c91648e31b71f5fa340e97da4942389132fc40cfe36d1b5f186719b7431b70b1ceb71292739d0742e4229681b0c5b936db3c867987331c681cdeb34d)
(br 152
(k 6 9 0x11f1571322ed336c364e630ef651d1fa793ef313719f7971869b64cfb78c518727adc0c33e066d95b4dde73f1e65648a2072750c9b3a8f324eafc4e9a2dd1b33)
(br 72
(k 8 12 0x2071309940e2651acc08e4f8990e51abc939363f8b32b34f08b938fe732c90b13347c9e92b111e27c4cad55e5892759b4c898d39f8e3908cf19ead1c64ebf26639d2127933484c239c9f16643a664ec707b9397553626c91279f853e4f3310b93a0737ac8bcc9c85c86824ce921647124f49040bcce793a0759ca80ec9cd308e53e8647cc78596495a1681d24a1a163499240c651a4c9d2a24349c69a23ef339c2795393c4c89c0e6ac3)
(br 172
(k 8 13 0x2771322653e769b216bea9ac3226af12f56e2633d8657c0cab8c7cc94231cf22d56230cb16c8f31e4d92c4a12ce6ca26730b72b5023c9429b08f58abc5a17e34cbb4794287143bea9ac30f2448b7409429b08f44942af348c35f41172a3a943bee04c8e64bed74fb2718a5d8c53e8b529e73aecc77a8e71e6b731c33e4e3cd2340e6f7d11e484d34d6186da9cb714644d62cf20ec74d88d5a434a2439b6450ac55f33)
(br 62
(k 8 14 0x13f233330679c519999339fef581133a5a7e49e6ea7d84a78719b3990e3211328ce064f4106193d246264e4ce9e898c6d843c8bf8cb135de295d38b61c083132281d4914c88591c8e238c85b039116e79b0a939523ebc927c0933654c38e7c992eb7b2a42efb2128e4fd3381b0a9247c99a7f13b4933266af30d3b17eccac2c4c9c5996e6197ef51c651e4f81aecd4c8966578311ccb519eb3699215f879abd9275)
(k 8 14 0x5047f15f571c6c72eccdb4c7191f3c902bf071be947508f3143699a89bd6c73aeb47b0c8495a2e2869ad763e3ccaec7c9a94258562bbad8f3a3cfc39a9630c67e6c4798e699876f20e93b092752d43132618e758cd4399a65d98e75ae90706167986b1a4ccc17f211fe9a2ec23d7f27438a7ad335322226434d20671d258626721267911c638d047396e5fcd4c5d2536224a4a8375092b4e4438e9b21578c52644da0449d8627f132bc9b24ec3baad335067a64812c8bfbc9913234b484bf44d3442efb5dc089f11e870e2af1029b2fac327769186649034124e23f91096261c4b8a26426457f4d2d25d4c349d48a10a1b4cd5490cf99a6a3ad75ea69))))))
(br 166
(br 152
(k 8 14 0x11749c50e82a5b3c46d4b5650e2dc9b9c4c9204afa457e26d4b4dd5f89857cdc48c7d4647c8bd7c57cdd62e30af46c5fd054b938b724f410a2b7a2621dc75f52e3e18633caf99c4c6694f61c6c99c0e6edb23e47c66c9d33a082156428c6c8fccc28d5e4dce6bea5899d954f18a9f26631587399bbccaf8cda09135055f8b93326679d2d5fa391352c79c9cbda2e79ccc6189b509332d563399bb4ca589bb7935b08214a34db0c1e6c218b339bacc6194319a518c48b9cd371b6789b1373714bcc9a55ef1aaed85e630cbf18b610a65fb1c5697f6f2665a891d286198b33cccddb650cad933aed845390a4cebb1b08f5fdbc58866a4ebf26f1a2bd33cccdda70f)
(br 132
(k 8 15 0x1592269bd448d2f6204e69cf04b4a73a924e38c9dd9d738fab62e31fa795f1b6afb8e864ccb3aa3715a5399b9c4a8abe858c3a18db8391f2b3679ba2431eb242ed29c8cf9ba848994750e4e5bd1b49e7612a93abf1f1375b53c739b671d0e662ccc708a81b0c51b3c89abee39bde44fd3b1cecc973c1cce262832719f33838e72666791371c9c71c5c73913afc6e6f6129620ee345c67c7c30d03c593255ebf1b9b86d93f1f41cd4a0f2724f37a0828dc66dc7c819c72722651c6e736d0e79b867c1c4ecbf67cde4e2176715e61b6c50d3b3cafc4cb363f49)
(br 172
(k 8 11 0x28e9bb3ca798657b1c62b9c4068644ec2ad9333353b1a6af2865798ac39bc5c3360e5b6272110f5b94e45a2e9d93345ce72fe262273345d5e07b9b9e48110f409673c864be9499b9c6692daa4a45872b292a8a6631499e5499ad6c245dc621ea8df479b8e86136afa1ea7162a5a1e2c4de53ccc4090e48a2e0e50caeac2bccccbcac34b0af99d7e262c33318aa4b0c53a66292892da7327d86a7e54998a70d2c3c696b18e81b0f03790bf606f2b09a5a4ad66f27)
(br 72
(k 8 15 0x17b2f78d594ae99bd90e60c86211c4a2691b815a4b9afac6b2a66a421cccdb495db89c4aeac69d8af24f5169702b8a24d4ad2a1132a7a2e47c996193742c61c7e824d46198f2740d2110b45ce36924e49d8751187412c8cf31d421848f87264d457144db46d8c6ccc5fb64e317eb48e3c0c6d179b8addbc6dd0cbf45e0e43cc31c6639925bd861c57f2717e30e9ecd8f8bf16a8bb3ce30bf938bf9fc7c4dda62ccd330fa230d9b3389de48986153d8e2671358d4f6189f31d9b0111f4ad862371f2c6a7cad9a23d0715a9990b4ace361e945d736d4ace5892b6691f5fe34679c683d764f49)
(br 52
(k 8 16 0x38c4484f26722b6b3cd32ce9086f23d7e8b85dc5c8b0f6b526626870bf8b96a45907998b72265b6434319c67c5cbf93837916cf9da6c2871fb1975a797d48569898254e369cea0247c89a6b6917b89e348fe66f2254bfa49432649391f44d92409325919e5fa2444c992ce74a1a3f7940702202a5a1c93afc40a54a794f95c84bca021acb32b5321c50264c4f5252c7924e23ec5a5aea9520693a76bf25655cc793c4c2b91fbac86dac324e1dc8f52d0e10ea116a9fa06d88b6df5379c9334056d30a2467986c9898c95f92b0c2894a8ad1871329f8165495ad2c0b2b9d10f8fdb642af11e2ad5a186328b28f12193a55922648fd25013c82cafc839218b90799ab45e42a16a5502cd)
(br 102
(br 64
(k 7 12 0x242b718e5d96e4cec230e026122e4aec231e02490a6418441aec2bca02404f236ca2ad08e6292e36d8e0b43bab49b5b88b30d7e7106dd3cde16d03618ad20eb7998f333e2e9508e33e9e20cbf81835ab4bf20cb6254ad4289945cee59)
(k 8 14 0x6701d19463792676108f99a3e4ad4715da1ccec241e926115db094433885938955b8513f8a74696487a4e18d6511d391cce2484c247c8db3ce71e624ce2c3a7849e86cf26ef334c23f43679ce699bc4789355ce2c32de498cfa19866623c351ce3a91a5920e614593340480ab473a3e2eb127e859a68b90339ca7c6d179b8b10e2ad89829dcc73a174f0e636ce2ad27685c1e3e2ac61a0c3a873964a233927a1a2ea718638ab6569927221f69ce8b75a46dce45b6d29ce74b24cc8fa9c4794e56a642892b41d4e1fcde5911fca93271c8853c9c7398e9ba0f332672bb0885b0cd32dac78082bf4f6dc7ca194361cac8fa865fc9e9279))
(k 7 10 0x36d034849b88f29d7e8b9411428b29d174d8c929c9945d5f2711b45d36485172655f3b0c7408f26485fd3d161cd3224e9b1cc67932af8bc4c5b8db648e74c87311ec92e6b1308478a33dac434d6251a64e234c8bc844ac9d0f21e93b64628c493a2703409370e2992b639db66999e81caca4a6c95a762dd4993afcf2c3)))))))
(br 154
(br 152
(k 7 12 0x2be5ac7c48b3c5894110ec329e36e305094a6193e8f07d9fa8da66dc4c61953399579b91316f9b226ae9f64e56d6123f5323f379fbcc6ca4e9794153cb59b8db5394934c713143892261d0448a7f1928f4b678a319e9157c0c6188d9b3655854e50f3213b33edeb0b0c95a9e8b16e51ad4519e6a7ba96f2771f2ded9406bb0f)
(br 157
(k 7 11 0xcd87a5c28c61b6e3e3361ea71c6878db93a7c38e3e4de1e83abc3151923e9b9c6677988b1c64ae06c33888fb6cf338d5a1f4d338d46bf2f69ca9e44d372331b48943256a1d84bdc6c39cdd9a2276f29ee3143614ddea19c4399a7b12b6991362a6421f698ca1662936a32ba4dd5e713eb3c6194a36d07186528f70e0e2e341cd241d5646ca5cce32c7)
(br 102
(br 76
(k 6 11 0x2ad0320e49d0f5b889ccd5e58b4c4ad4e5888da9c8f5b88f29d5e2365b2450f4cd5adb0ada567d23d6e5592b23d5e47caf56bcc899434ae1e2bccf21edb8f841cae4ec321e85a0ec7)
(k 8 16 0x8f1888e3ce9e4cce626f7911f195243a50c8fde447c65492698430944479a45191e5911e3ccd21eca71e6b730895d8459524422dca27d24e998a38f8bf19ead38856a3ea3db4568d25291b792c85587d4cc377b2f631113679cc67d3c52a7e3240d1b2374720f332371fa4a444dd9e184716184798440d9e71458679376f24c4796f4399ac46d91f072cf6184facca7adcfa21eb71ce81a3cad19e2ce928c9ed4e20e57e262275db292bba913b4e4489abebaad31919eaf87d3cebaba913b4d8449d9f49999e44ccf65b8c359c4ce87610c38fde55a1bc8b1e6c3388a314614e6645ab438986832c90727c99adc3d8222caad8a1333daac8fa8c8f99e99adcfa81))
(br 137
(k 8 17 0x3cc8b2642ccab9397b8da0626672c311e1ccbb1766394c3995e5996261998ad2cc8926655ac4a5a668161887458ad30d32f51e627cab9989b2cd163cc44a33810f6224cfa95a8568f68724e4f92757bcc5faad8610ec31b6c74c9a4a7932126518a3448f250b3d6a28e20f5d51c9726d1228d3950b3cc5578932644e59ea159833a6ea339c8fa7c264e733d1f44abd862bd920fe6723c7115640a8d7e7d17958840e666f26449eba40e8e7d578ab4656a2cc9f132af6988f13e7d22d7e53d92184b522c93a658e19e55c9c8ca9e4f93c79a326140d86911ce4ace35f861abcbf6987521cab10e83a658ea5)
(br 97
(k 7 12 0xcf8dcdd191b69bcac7994633cad90c7c4fa32a494a21cd247ca51a51233cab58847de65723e909b490a0c79a97334090f1626dc7d32f517e3ccb6dbd011f4bf8f98752cb1132db306bf9596d2db4b2fc8f8e34cb6c47ac479c866f2720671890c2c95a07834392b36d3240d0b6795652c95afde74f)
(k 8 14 0x4acbf40453932af20653a6c8391631d6a4ca022dd7e5ac99256b5579212fd366917b2d5395b9565f89936d212fd5e2dc64b6d212fd367d1076799247d016388f5fa445bd2b4dda64058e39cab5fa9431cbf348f333cbf3e9672fc959a4679f5362fcc7488bf528e34845763e9bb6c56afcb157d3c71851a9d02185425984f146a110e892644e48f4fd3221e8728d02b714643cf249d32b32de42e86b16790b15e378c33322c6d946a7638a723e57a9647e4251a8499a9622e4251a2483ac57627d4f146a723e8da4467ac447de68da057ef5))))))
(br 174
(br 152
(k 8 12 0x2cb43266b31464ed66594bf4dc6c4ce4e5cd0f50c1476f3aacb1967c0c429653889f478cf4e4b9c5c27ce22bd1e51cfd2f8993357ca1ab73f524adcee1ed329e8088d2e6b78f94f998cf4be065cc9fd7e264ed0129f3318eb7c7e1edb0b72ad7e5059e214b7578b746d13af93b33ca0a72832829cdd4cf9633322658ab35f8b92357c93b3cba975918bfafc5e9e29f171f493a9ca49418da736f22f5b978afa348da72998c3a5adcaf8ff27237198fb8cb98abd3d418f919ada665594f19e5395f27719331c71727f1fa994f27f5b14387a32a5ccec2f3)
(br 156
(k 8 14 0x1e45cd69898e336e3e71093a76a54260e2a3092963e89133ac94384a84264e247c69a951244c57976539d54214a33d32712268f8b48b471d68bb564eaa115152a276af500ec5d695d599ac9ea668639d48dcec04b3913a791f8494f0dea1264a1d644dc24ea38c89529432028dd3c83d6cb1a4e5bc7f123656920e47d9b7d13666a127522681a0ea5389594248feb499a3ea5d292744c79a9445d64112db8fab70946e441144c8e280942751a62ed12a57195f227232272f186719b71fb7889c7c89c9c838e38fc8d8e5cc7f23ec70c38fa0289a8c9d94789da6376d23e31d1b7391f5bc99df60e8188fc249797e58a95c749)
(br 164
(k 8 13 0x10720e718cfacd0c5650181a1671d1c4390742c83b8d22509934117e41d0b2ed8e404add0efa50c63d05c72320e91a373b15b51d0bb0967b792753e32093b3cc759a870b51cb17a9273d5c72f12787927818b31772753dce46ce78096729ea724ec712f69c3d1b097ace4ee77a8e716ed30d3978f24bd9a51b1e0e41cf518ea512281d65c7331276d90949dce53d3b14f6d9cf1b13373e2d8e50d4f21633e5f09be8bf31c99b9ede17e9117e50cbf9dc2493a95c71f)
(br 160
(k 7 11 0x1430998fab6710bb8f897ccd27a1ab6a123ea1c048fa026c9436488fc254250d0147d1a1248489f93c7ce39106da032746e86ad8c70bf3fc9c9dc6e3f6d24e23d03668bf1e6f517ec340881afc42d8ef510e51b0c29e0673b352217f2764c648096fa18b52fe0e3366649c528c72fdea66d0e5e4be7761)
(k 8 14 0x50c6999e718e3a3a7f27136698e749d8641d8e719172f72731ce352ee642d3fb384db0cb2b3cc7a789b14f61da50229e794489fabcc734c4daca71a965f6265194ac317d56b352333113699ce2877d679c72f17e62e9e8f8f31fd0f364899b6c71078997e6d962b50cd638e384a1f23a188c901c69fcd921673ad489a16c71a68cc8c3ccdb4894f1f9f94318f2324e6389149dc71f9d90f3d457f3a31d0fb69c48f96fb697d7aa24a5ace719ea89d8438e4e87c665e44c7122479902ce8e250d9d44bd449e5e1e6f551857df4e3173ac94ac789893df55331c56aa663a6483ac6c966c6431e26235466d8c766c04a7a261c7132c54a20e71c4cb1ac8e31d57d7a97d54d9b7912f5290725f4b22664c6573668b17ad866751)))))
(br 178
(br 156
(br 152
(k 6 11 0x2fc5bdc71747c899e65be8e9f871d64b7d1c69d4e2e8fdcc34c6db24d1ac58633cb731489b4e662d6e33ccd924ec92854e36d035a871d1cd2d6471d4e2f3723e4cdb64cde75f)
(k 8 14 0x11324fa91334c88ba64e2cd11338a94133619f4a5449332672750d6425699389672a31f1b72b448e34acaca871350c24698fe424e224e5696e714c863ccc25d9e44d8e69ea4289276391369ed54247cacccc61c2431ece4ce86508fa26ed449da6afea512f518641f5a20f1f3159a44ca252cc5d49270db6b19f17589430a3c13c9136c8e3166db28c30ca38f90762b34b88cf61a2e529714c9e46a58651e2eb107d61b64e249d1f68c93a9c559322371349cfa44d4a33deb6b103618bf30cfa52c5c2eef6316ae47d4636d0763c251223f09159bdaae63c9c8bc4d436d23e29d3393893b9c99c1d9a49dea1ec7f20e9b11f719ceb71c653a56308e731ca299146938db26cf24aa2471a0e73a861349))
(br 152
(br 132
(k 5 12 0x1498f95f67a26524afd3e1edb2ae49db689851d435256e47c9d6f55d7e51b8c9f967a0a4703)
(br 192
(k 6 13 0xafd3c6294ea0a86a7cdc8ca8e8ba6f030bdafd132c5c6799a633db651f8225681afcb144cdbd38795ad5351d41c6c9c3ccc59babf3f)
(k 8 14 0x51c1b3575266f1b40c4dd63bc97bc3c9c8da6f3f14a52586136cf31c8a40c8fb24a1136699e76238cc715e5313e8b1c679b0d222f74754db243cf328687b6cc3331614cc8cd5d63a193343d03a393340ea626ccf40c87b4e7f1723e50d498d91b879478195928ccd36e6640e7ea7048947136991f6d8cf23ca381ad4998c34cdc649de630e1e81937267592e644ec249e6f5b9f96143c9bc0d3f19eb89e733a3836e7f7324f37a98cf266db0cf58c0cc3a66e3a48ac946cf08f5f946e31225fbcc3ce4e8fa7edba0e346c98e4aec245ee644ca72d517af86299f0319e2ed7ec5919b0bcc93b6c93b8e9e46d610918db6c93b8c38c0e822276f22681d842fd2299a06e3a391b0b78db6c69c0ca0b8e9375)))
(br 164
(k 8 15 0x2deaca9ec321ef5286a398acd10f51d9e5fc2462a7e2d72a2468241d8720f79d28692823392bb797e612567919e4ca46ea40cb543d43216f541e1261ca3c26a3270b7878f5839ce15ae738ccf90bb995b070bbcf90bb9a8e36d5156bd64e2b2791229528e3253e37331cea986d98f8357efa51d0771c8c09682c3959998872c452d223c9635924f636188dd9d8b7a81d33d47206c56686794b3361c71de45b98e6797ef5067a452a36cf25bec65bdea49eb24cd2358b0c34cc2d88f234c83b3d4748962cdd28b14cca18e7b694ab1b0c6d94b4f266f5336a246ed33712b38c9fa674f6196d186db59c56afc38cd217ec34cd2252e9423d6f2fd2252dd45fada52d464e1ac95c6cc328c679874b28367071adcf2bf8487f21ca32ec3161ecf24ea7b6ca19465dc1d9b1f)
(br 168
(br 140
(k 6 9 0x113296871c683afc9529e49c2db68cf4894a49eb30324e5654b95c3c41e26255ea53c3ea443ea26b333)
(k 8 14 0x2de912664cd32135224cd62cd10233495e85330926649e6ea524e4aca1c9c83a876366927528a32c44df2a3ea46b3c129e8494b8794b6043e90258d664e4dcf391a3e4ac95c3ca3a4703e0db42b48724ca2529335893323e93f6502f5162162cf57d0248c9bccc4cc9c99d8c8198f4f266f524e99899ac693b0cc1d3e6f951224ca944899e50d3309ce94116ba1a8f991b233e0684a1f2b32a87927e0ae31f1e723b69c447a868f88f47e9eb193358cfa49c9392b579f6b249d4a2fb2b17f1f8495350d4748d1f1b253e0687a132bb690943c719772727f1f0cf2ef6b337aa249f86c96b8753e6e3cd4743e8610fa78c3899f4588bf89a94c3ad6a7b3450db67194752d9f0995833d8389c2463a9439e9e2567d938bfa64c92c626cd0cf58bd66761))
(k 8 18 0x14b19f3719f4793e056926e29ec399899b0ccf2fcfa30c815a9e41a503c085a9f4a53ca24938c344d7599847ccd6a33c71c9d8d5a4fa9116671871a54bf8c855eceaca1cb3b6c316ae5a9b2952fe0e3645fb8c5dbd483c2438d2a41d7e6de0686204912b22b3814a99a5fdecb517ed922e83c248b9e66d8bf335cf1b24e53d7e50cd951dce83c0cc0ac2629433f959591cf9114771d0c73917a1bd44a9470720e4a947199994f5b449cbf71d0d2b24ef524e4c8bf489931991999207672c2c0b6c71afc40e4eaf2065b4bf93b0c51a7e31cbf93bd4bc957666c2cd9b99129eb73151b2aeafccc5b91b25667c2d432675fc8adb0916f438719877559d2a50c63d3d5f6d9915e59a2f6e336d075fc9e3f41)))))
(k 8 15 0x4ecbc899c8881b0d04799633115644933490e35886b47d03512760f39fa9f61566620e461a0499a08739e45ba66922ce81a89612c2b8cc43d8e25194234d334116e4cce75a2d13fac83cd535c63f3f4bc4096333a8838943b51339109199a7f1910361a0887a4eb324e8de2c85a6767a4df426dce24ee322707638e3272f341d7e26447a830b17f47113b792623eb33369a945b8a1335762cda61bc71a9c8b45d8e4ecf329c98a728b1c7170e3415fa34a7ab656d19ac91f2f238e3e8119ea11021c63fc7e422fc9918e81c0c9cb48c7509214090b48c26821cd4f19f2143c38c2444d6747cb0b8e425e61230e1e8111f6187353e4eb117d295860958e52d7689a890b48d091c6a3c6c53a9e42e12a8c9e9233c5ba644d94f424a750932751324491f50a3461a96736d))))))
(br 64
(br 80
(br 60
(k 7 11 0x31cb525485029a6c89a1d9e22ea51b5ae11498a946d69ac45296208fa7a46d71cc298de9b5d83f98e69a1ca55a9d42b475ae9a5b2aaa596da18f5914e5bcc69a33e5a44c69cc66b0117616e9b2cad7368c72dd0a0cf4d9af314255a4d)
(k 8 15 0x3690a1b48598a6c31c8726c999f66a1d48b9ce9a2ee4b13226a514a398a55d965429012c64e2160687b5c1d58e5abd49f89b998628fb330d2b59a9591f64a504928fb3f0ab1a559a694d22759928c52c4a39acccacc3dae46c968bb2acaa42a6c3ea1e1f53599b5ca59d93711f2a8b72ed0b4d17653cd52d2068fc944f8c74394a3ead63b6918e2949a1fd1235d62112c72dc51ac44596ec52a8db18e28e85d64499a51d43c4c7d0db58912f52163aa956a1f45896e5b527475769b0afc956d1a51d5d92ed7368cf2ec4d0e35588d24b4dac8a78eb146b84daad8e1cc9b1371d295767542c8442d8e35c551ae855d8c6d351d197255a86daeca716e2ae34529d43686daed0b65268ad24ab51b442c8f5a88f5d9551309))
(br 82
(br 113
(k 7 11 0x48d2745da6b72aaa1a5e9392f27e2e8faec938958ba3ec30b62122d9cc796987124e5b4b94125cd33f847a067f22ed30e63d91f2748946bf24644ca5a1c50676bf1332f938bf263178d8752769acbca3998a32167521c8cc5e5ac7)
(br 99
(k 7 11 0x36493a67011128b90e4cc7c21e262ac877a9354b6770b0d623c5aa26164bd4ed312f99a4225ea7878ab1329d9573389889c9c8cccd218bb5c22cfe3a8a3449b2266ab809330e2568bf44d0c22c6b550e2449644f9ad764cc85cbd4e276bb266cb28e3f07)
(br 85
(k 6 9 0x34c4b96e538cd6bc2c73a5e4d4d7898d745ccb2d4b79bb642fcd639cbfa1aaa1866241c51a3a41e6b336baec12f07658bf739af01)
(br 176
(k 7 10 0x6ca2ec30d68baec5d8b783a16cb0d987a2e6586cb0e2632e1644d174849790b9aaca8eccc8bcfd76d70d92c61e51c58cbc6c97687839215962e29cc32c4afaee16d3127a893549d5153a66242b7859376c9274c576f3)
(k 8 15 0x20644d328b9e6c32fcd30996197e42d6acb0bb5f9336691912ba8a5a992024ca770361828d6256b34b70a62462e4c90153e76c30a7af8ea43a764c62ebb6b8bb23f33176d720299c1d0b14645d7f036588cc5ca094e58c1c2dd4f0f24f0b69898a3cd91fc89242a716ed316ecd1ce8fb2c58a3ebf1338fa2647e62bb79d4c122cb56847c3ca721e49d1f8ebcc28dae4f94e8ecec8cc5c28db225e3e53a0299618a793366bcc4bb2c65b5ca5899859624850b53b4d6e2244f9072dc8f53b4c4787953b2d6a1e687d1ca3a9c51c051f5fcdc518bf5d893b0e06262bb15aa740c4854f0b6588f29c3fa24cd1358fafc5faede62fc87a9da71b)))))
(br 86
(br 68
(k 7 11 0xa331e6a34b0cd70e65abd4618a37aec4319273f927b6943ac8bf31d13398471b50e08e6d565ae1cc518c41cd8e6d08230d2ab57ad445b586439ae24a3d0ba6d2d5ea234b534c845191a26847aec6b8e68b1e94d5a839a4355494db09)
(br 88
(k 8 13 0x5b91a4946bc5c5b591254d91a4130235cf3310fe4991e24c8f27c47b0e661cc6d27c8f378794843ca3c9f24e2ecd1133ccae6d89b368e7136cf19e6f1cec39984f5384fb3ca1b0e4aa320611ce617393a9e2e082352f66524e6d378a68da6f157176690f1564dc9c2785b43c739390f1ce8623c8db9cd79a98c93a3e879af0b031208872b96f1ad21999fd8641c93a3439a4e1be067f5fa44478db73899a6aa8b9cb7618e75d8791b63fa457e8b)
(br 128
(k 8 13 0xb5aecc466cb498cd4519ea574b5d68ba6956d668c445acea19272e92a49c41e4f65536b210e6d21fad566da1b66f20e8b66d449d96d89883d3483cb59b692ca4ceba1b7a514e26f4a46d7451aca46db6625653114e395b48da68694c45d5365a28d611c79524f6d207319a9e432b2716b3fa8840ce3a8b1b27a0881e966214b939eb5118d939eb41127d2cc6da43c81a669fa775124e8fd04538c39395f3f8cf05ba55b53646cc6ba26c67b341ca54d48f2668cd4ad9466b125d968cf21e9b19e63c2c67932619fc8da68cf25e4c626c720689afc51a9689b0e6a91)
(br 38
(k 8 13 0x263615a49890914e9146d745b921afa1755091ca8bb2d0711890b0e4f2005234d0b4a43355347a334669cc7f188cc8f590cd52d554da2134d2350a30c61d6c30d9f474cc6d99a90c7c485864858e66c2d23790fe31cda42866cd49aec4621a559336d22dc7f19e9f09e38d0ea690b298e38b8de9b1c685a2c21e62565eaa73c94310f1947c9338c4391f0b1c6464e361c5c6d9c6530feac9b65fa9c55a168b48d941cd096388f4587322cc75385b97ea711f1f3f8a6d4d612ad26335095d92718e1e96471585c751)
(k 8 13 0xa316b4d6c45ae6484da45f82d0d4b236a44428a3848e3296591b5235929a1a5229510342c85a3e7f24c8faee9a1774d969694ce6acd35a2ec4dde462266a724f1f0ab639870b18ee34882eeb3191335389b5d9a5575c73132accb1b613c8d744ccdb4d946b97e658410e6f5518d75d8d72fc1ccae999b6c313623d86bb0ab1fd866b8992134129ce6c71883998f090b659509b0904458875658ef5368bcc24a690b5e7823cec28cbd56a47c4d8ce595353691340ce6cf12abb26642ea69310b9b89955aa6b081ed9535068b0d9535369fd9a07a36c2413c852ca446196a594f5424da2d485b1c63b8c679c6ec96522411ea30c5948a549398e7192dbc863aa75d5952d8c865986910f4b35926e4cd1f6187f33cbb3794d84b347351)))))
(br 76
(k 8 15 0x2573f0ba7f27c73c7ccd2365192a6389512a25e4f6d1f443c758aa70cb2aa49ea2c7898d7518c79792a0ff132544aa376d0d789a5e4ac747d62861107a6a6aa092a44ca1ac2a6a3b515050a504fac524c839ae44d8f0b66aac4bce2137094750a10461c74ca1aea325cfa42c5e52a616690f35c6bc9c951876d1f441ea20ff3f23c952169a20e7d9ab3421e9697c758ab72a28f90336e9e40e7620e8fa1e4e3146998334ca6919cc6c8c793a0687898c51a6730f362a3e878e925155b0d447524ab08cf216c307a87a8a261223b19404897a91307f47c64859945446a34ccb011d522b5)
(br 90
(br 72
(k 7 12 0x33c55196390f353841c1d566118683873b0d1e1962d196313a8658843f8b447907558d4c26514e2a8ab308ab3a9f467a1633e267a87f32e3e9520e79aca588cb3a875d49043d90b1f4a899461a54c2156651f4eb1914e1fca74a8413a89f1868f58cc420eab25d960b439d56310cf558d4951f51e11eab1f481a54f701)
(br 122
(k 7 13 0x9f0fa9327ea7212a6a541cd4e49d9490887d1d0b4650e194a742d2e53498d952a6112a23d5636c935f87396f4342d86b10e798aaa0e55da0c046391d19f275591fa98cb23f9d1976555484aacc724f79e09434bd4719e49ccc93986b1b08d35f5955755509593d96020bb7547487a4f658cd44232a30fe28cf6ab1468fa3d9e1fc9b91f0b465866389ba0ea329da689)
(br 132
(k 7 11 0xe7bcac3252cebcac34d0aabc8d3b0d54d4895b081f6b3252fb5510f4dbc8e42674d504736511f26e87a6923aa84ce6e20d349bd578229cd31f46da1c95c3d1339ec351146398fa7512e698ce42c679fcd3518a329cf634d1e89)
(br 62
(k 7 11 0x33c8347c4852a4f9574f103466ca2ed644b8bf9acec6d85ba54c33121625ea2989615653192951ae95131331b288188f839ce5fa8c62a5c67a7e6b131b61d53e39c1854e4a92eb723d0e2dc55a7c9561c9c4a8671e68b1cd3e4b8974cd266ca3e40ccb20e81b4d4f1d)
(br 67
(k 7 13 0x23e3ce6f8111e32c41c0d3cc09473b04993ec5a78979d9a45f91f5914642e428189528c69a3c85a9a23e6b2140c7990355c4f34d1f952a869c8503ac8973ccd31311f23e9529de629c6da5a955b89512a5594f5947c9c7391e23e4e32ca389cc441ca8bcc8dadd8a4946732c43d4e4aadcd6988ab20ebb2c45da9d1e12ef339c79c3c47c9e3f1d)
(k 8 15 0x24c1dd2e39d2acb17e95bcc40d315545fa634d4752a7b2563da8c0888f20d2d57449ef34d32881d3480cb52a11c8f2261b1471f20d1229a8f20c4f8d4629066521e40e9a96a54519b62fcc70d951a9a3e41a27021069727ca3146951437996e2fd465593e32d554b52b81208892ac9f12e224f65ba54d21752d2f22ec948cd7462af261d134d0bf798971ad436589f5b904799062ac36b14559951e1912e559a6b223c4b93ef321e4f98f4d23f3b11e63aae3a25c5ba546d873a3cb74a9842556e51855b9d1eb10a318479b2861aaaba9ac0662c3))))))
(br 88
(br 146
(k 7 12 0x389064d84f55c7b47b5c6b927718e32eeb654e3e38cf3a3afc25dae398974d8a74889b1e67f0aaa315651a44ca12e51d8448b8c47946ab0e651cdcea2aa552266bd644da44dacf153a191f85848b3c8198e6a25c29a464e40c4b52e7f09ea317e13d1e51a44ca25ca31ec8920c4b946a736b0c478d73d89b21d16c509b4b9466291a21d31474dab7)
(br 69
(k 7 14 0x12e38a3c48491478531c5064d13626c910a6ad8fef56797626c48a3c399ed7e12e7aa0e8f20d9a5d15611e39bd49b09a9121d9e26da61e4715f873a6c7321d76750ba06847a6c4d9cc922ac9b21cadaa29890743ef2d8c749ba63552a85bb343f95453c743f89b228f31eec62fcc4c2c52261c4b74d89f13ef328cb74194e14689d4455475126d14e2457e8d)
(br 83
(k 6 11 0x26e98bccb71ae26da67910e21da67f12d4c51d3d5e60da8fb0c679cc87b5cf53d9313d4d747a5c3d531262cf0bac3798299c642ccac347a447aa6225d0332244994738ca449b58613d6ea3)
(br 139
(k 7 14 0x21ec0d0d534dcf630c73a5cbb4796f6523687d541a795328cf3a8d746d7438c4897471a36ab211c638d8630c4d90f989fda630db24cd2b1332adaf5f5554b5d8484e235cf65ba6c4b9ae8f6685f92a7b3cc7990361a3d234d1362de5626e6e38c27f32710cf4d9ec67a3c36ade632d)
(br 153
(k 7 11 0x51b5c9b10636ce747b34c508323d464a8470d47993c834db3c518f328d36b71ae6283fa6c8f28d9e5d96e6f2061462445b4d4ecab6b89b254a3187b7a428f678a3122ab738953cd6ec30f633c679fcbb4796e226ab254931c63370b512c9992dd35597521ec8f2dcab24c95b087b19e489768f1364aade6261)
(k 8 15 0x4d8fe7102db3d225da3c4dadc878b741897478b723caa0e24d05b43e9a40e3a551cc1ec8f24caa7f62871afc89922d7103478e213d361368f48946cf0e24d9221dc8f5198c4d91d2ec73389473b21e2fd365189b48bccba23c5d224a88be4fd1fb48cf47eae5b0f70f10f8eb646d91b3d88f35d36559267f136479267910f4d8d748d1e1ae5547512a31364d51f2165940531478d751a44ca25c67a8c7b2dc17d2e49b1443d1f35d2e48926832a23cc87cd52d2aa3a893694349d0b2dc1bd1f2da1e90954799847385b2a8c24ddb27f11e7396ebb20640d1e79a452ac3))))))
(br 98
(br 83
(k 6 11 0x40c6d92e7d0f69b1ce6d965438e74852f24e49e429b22ec31a687ac873a1e6226d211ce8da1e3a850ce1364bcc51d3095520f4d21e93e0421cc224aaa30c61a6cc4798f343c750a95)
(k 8 17 0x5b42b9c93049458551ed2e5847318e38e2e9b21cc35da7c31d41308bb928d78b847a5cfa1ed1630c4d907439236dd0426c825859b5122643cc48998e678cf1a48730869a6cd724e878b8d71a66b90e8f378d70ca6ba3d1644cd761d3450d8698d5431ccf1fd36234873b86b24e8747c946b8c74598626c8f92c750a3cc838d78baec1ce82106a239e6236c61b3cd7a6aaa39e3a8524e38cb645db241d1d90a5d2a0e6c722e970de7f3cc3081fe268b2a9ec368fe36d164ba3d12ab22e9a9ae46d258e887ccc6d31c8baec6da2d363cd174f9174b88f11ed711d46d1e45a1c5d98631e2e36ccf45a6c79a2e9f136974289f24261156aa90fa6a3a851fc2434d1c71d2a9174291d30a5d2ab7))
(k 7 11 0x7f0e22caec5d8a0a66bb42d56611962ac391857625cfe0c3611c527510a0c5c6dd356e24ea0d754d55c041367b2148f20641ea22169a96c0499a4c3ec2d560fabf19ec351a44103a8a02c3518cf559315946798485d4467c056e26d01236a88ab3ac2455c5c8fa02c32421dc8f998854d9857695))))))))
(br 85
(br 76
(br 88
(k 7 11 0x11325c0ea3691d230b2268d95e9b09b3a95a369fc1ccda3296a35d66d312e4d899a8daec50732c863254c220c8953c8f4fcca26d1d244dac306a85889d74970b685a668b9ac4bc6cea1ac4910685964739851a2c22cd453947483cd4dacd)
(br 81
(k 6 11 0x8990319f6f55cd6334b5ae92f0718a5b90b639ae2131367cdc3f9b2e71078e880c1e7641d0b848d315f6286361b5c4bb3c32b1e273f1ea2dd9e4cd8a44e020ee2da6f1340db2718b731e172f)
(br 151
(k 7 11 0x25c6badc2c96a59b4c6996e3fb3c8e9aec50c54ad1b738cf8192710a4bb5e164f20e8d9c6db1014cc4ba2ed96596642caab3c8bb4d6a50ccf545012bb3324a93c2d8e5548e9cc429f58b132aa57a54a88a8a4e6623351858c5cd58acd)
(br 74
(k 6 13 0x33c678a894f3316c82309cc30d276b8c34cd0b678f342c9333d6e8b149348fa84913aa969a68e744e3a5445108b678de61669421a5096ca1433cd6619b2af0c230caf1131334a1242dea39e3ab5)
(br 102
(k 7 12 0x1b4899f43591e1ac83429841fcb2184da35d0a4ad033ed44639d4568e715b032570799a9c45c63c4e66932969985993a4639e924de824cc2dea43e965499c89396d63525398e93f4cc8d9d42d9f66a40c359168dccc3fd6c8d87f95979898a725e0e8520e4ccd64ba3675a6b1493aba4fc99b149398e7518e619a889c9c67cae9a184639d65a0dea7a94630cf99a4f1324693cfea30b)
(k 8 14 0x81a0eaa9ce9fb3c6792e8f27c658cb81abc1fe4e48c5a51b95d55258488b236851f5422455a3156adb16a6b9ce8b93345cb3112b5698972666cabc489272850ab30e64ac47b4e4e246322246d3f92785ad59e07b1fc8525d9e29f7322525739cc42a6c13d0a4ccd9459254bb5c475554950a1647f4b9f58a4dc46e6e1fe66e70fe1b59e4f88f57c9ca5abaaaa4aa6c5c4f916d7618d920e7f24c9392769a0ecf0a1295a6ab9233315149e7e3fc2c698fe15c7f4cd8a5bd331fe021949ab4d0767899d45258590453666476721ce6e26a91c9da66b8d78593c3f856c9d9e4fc9199b6d8f13))))))
(br 88
(br 81
(k 5 7 0xc3187374bc4392d4fe4a44d3b99c1c9fa0e92986d72262258633d16e7)
(br 71
(k 8 18 0x3348b18a57452af1ce539fc4b96a3794e310c622caa8588b3f9643f93613d5e439ae611031174331822cbd7199e739d43284d194ea630c237a6c679ae1bcb2a4859989564e33c6326c45986559a907226e73ccdb1ce1f1b75748cfe1d4a741cd785a446b8579858a22c1acaa910aa590bf18e621bcaa8e9864e2450735e16950952a8d730a84328922bcb58e90312e6548831b0c44e671719e3ba2caa890d929c3d9866618a61928bb25e2e8d)
(k 8 14 0x1fc8b2869b9c69118a38e4e4da169512a3f8cf45a8441a664ce2e539168d14e315514cdce4cc93a7e0e4cc62a7e2e5f899abc5dc1c2d58ae70c51fcea3150e38d2646c5cbf33bcc4190342e267194e285033cd5e5f871a16cf2fe6e44ce397939224a118af30bf4592ee314b89a869bc0e2e22d030a1246e7333cc45d3650912d324ee38384b94f0b24f0724e9cc5dae7b22e30c239045fd2467cc5222ec8b1ae5546867a4445955121fc8b0d40acaa1aed4319073fa162d22e2687a8912239d0718cf51229ca434d4b64e2ee16950ce2fe2e45a34b226ccca6e631fc33f332d2f35522699899b354e4592735d873524e53c8b618c308897b0c94da29c7f19e33e2e06d39b3c3fafcde0c67f2067361a44caad)))
(br 80
(br 133
(k 6 12 0x33c6b88f848d7488f549cd72f20e49e4a534c595c8429f3349e4a07b33185091bc62a2e9a48463cce6b1320e32d2249d0a4598e871ae35d0a33d2235d169510733e26a3)
(br 128
(k 6 13 0x7d21422d7b3f842a5e43c5c8b29d8e4d6661f547392669791395a3696da45565e0fa459fcc70af4c69b338988bb1d0e4a984939172273320f2d46d9639d6638cd75e91346c43c9d8e91)
(br 113
(k 6 9 0x2668e933898a39dc1c4f95e44d9e34d6f370b73e93ba094e44e672f1162ed1e5b91334c89b155e65c8f44d9e2454f2724221cd342927488c521d1717)
(k 8 16 0x11744c89b4c55e26db3cce706192832e4a5f6ab07848735386dc1ce7458f38b836e625067e8d985691138ba8339139838878ba2709b2b1428e0e8b8cb81a3649c611bc4ed393ac2431c9169a4f1710a519f442d3e2634d434eca19cf2709d9d54d8493f3ec4c93c5d1bad851a570721273c6d1724e8bc4ecacf22e1a721254a38391740e5635c83b4e2608f5192b0713f6994d52e4e3249b1846f1f686286531bcad122519f66b132269792b171669ac0c6dc6d9e13c899ac39dcc89cc4666262e7133493b1af73ac8614e6634d13189c744a91d4c62765067656268ecd58a1ae838a33a91228ecb430d71ce264db1465b4c838518e465a452b89cd451add262cc83907359358dc8448a5492cbd4f33))))
(br 68
(br 86
(k 8 15 0x85b0c61a2c45a541558e18d86850fec6aba2d4c31886b0db272273fa88359ae551b6129c8e4bd12e1fd222892a23cd7424c3369090d6c3429a48b8bf84a344b96a288971c8c3146392f4da5452a468950c6552aa6d15136af48d0732aa9425caa3696a69e88441cc8b2a85542897a335d55463a13254e47224aaaaba9c95461a7285348459441d0d28503da44f51c8d24db28915e8438fe4d15480c65210aa1564f395285db0c8b1224d9a9172a292c251bb52866b8c322ed72a86b9554a35ca51b61361)
(br 82
(k 8 14 0x4dd211b31d0b231ce38e8bf147334fc61a6737b2d442ee3a30cf5b68798c72726c519fc89b4ecb391ae978c746d2f9c90b90d5483a6641e5e4cd2f8c8d94cce39cd743f8aa32ca31890b18690ccd2244d2f484f323cc335216578a7798551f413e6685ed54638db547844739ae45e5635e6e35ca79991740d073cca30fe855d8bd41cbf71889b1c438fe47c1c4291ed78592469509a493715f89ccea242eaa39e3a15597d4485d26ba2fcafccd3f46c9fa0e9bc866b61)
(br 100
(k 6 10 0x2268ba5c7f266af15ef3206859e62460e33e6e1f4a7979ec6395e4f859278474948b19e7d6d8cf216c73592a8515e3cd8645a8c2ae7d2462638e4e41e3a4cdea8f)
(br 94
(k 7 12 0x44cc538c63ccc9fa0f0b3cc234f30fe93a7cd78983e9223fa7c35abe4227d0e44cf35f8c727ca721691979ec7198e61d5320c82212d727848abc83d2cd641cf338e422bc85b5e5e852724e4f383a2e245ae35c6bcbc9e212af1770745cd622d7e186af2450e8f)
(br 90
(k 7 11 0x1aca724c9509e4a9ecf31ce2be0ea320e0ccc6458551949e8f18a254d607e6d18cfa7984f254f625ce70da84c1d463910ea1853358fa25de6244f66918a29835a449229de613cf615f0739d4644c67c7473a8653c251e75)
(k 8 15 0x5f50945d1d147250c34d13357946950956197d4754d6b8e68518754e4a24e99d4549b289320e81a8e3a9a9f49090ea6a6a652faa69354e48263421eca9ace4fa5f444efb2506d9cd96123918e3d884ce49bd54acc7435c943092aa5d350a1165509e439b41989e85478e342c84c9430d34be8fb35e88b2ce4aac943d92a3ec7535da845ce439a9638e734d4d4ca692a22bc399f4921ccbb25ce340d1b10a84d3c41e12a7a2c8c88b9ba57338e8af1bc42c5c155ae57a2e9a1a48b9a8578fb210f642ba2a4ac309242848e64d8fa49929d4298859864a1a62e2bc2bc921ccc27b0c28f848a31fc2b94647a5cfa8d))))))
(br 72
(br 128
(k 8 13 0x1495b450c5fd064e45ca9c1e66236635d24e40e8241ea240e63652064ecbf31e0f2d2368b907a7889b1cbf9fd3426e2e2fe0e1af2f2371321cbf3d8c720c7d42907518459d4851647d17e4d47af4664da40c5388f1918e5991e6319e63c2ca25e863c5c2559e5f90b639bc81a2ec3348b346ab4131a0904ea1fc61d953530830ea2a0a636555499cd76a0d646964639d4479845aa51ce26e99a7f514c55504f288ea52cd62655489cd65e42d071ecad23d0e14456b0d2ab5)
(br 133
(k 7 12 0x47b0c8992528c828ca9244ca3669132327b23d6a29c53a32a49446956b3ca7a66719332f4b5699272d59f0717a2f64e25e7322e66d726e4667e2d65e0c32f5988d36489b3c459fd5a41d2115b2f5389fb351348536c7)
(k 8 16 0xa30b33a90734d9461d6c8187589d4451a2628d6554606227270fa4124f195260ec92de1fd9644cf647ad41feb630c8dd6c9a1a425b294f0de591b483a0651a8ab44790341d9239d0732c8f5a8951b64d59473a0751568c30732362e8186b83b2c8f1a6b511ec91652891aad1ce90a5e4aa954e14363966cd2f4a541c838d789b2cf31ae67ab4a349ccc4d8fe0fa8517e3f92e8f9393711e23d7f2711f171464f90e47c1d7a28c5fc9d6520f510c641ea2b28948b9164d568bf17f2f17a4cd97071164bc5d4ae30bf28d4b9b8c98981aaf4ad9289b24f815642cd5a35d7a52f048217f4d4d48d17e6baf4aea3a9aa949a9175e8a753d4a4aed45e8479a44d296554cd5a35d4a33d2a2d0a263a6a469926598863c9c6335a899fc8d206a78e6156fa3cc5abd08e46a6a34c8d16a94b2d9)))
(br 100
(k 7 13 0x42c8b0a8c4d9e5060e0faa4a837d1d64a125652264e69f7daa9032c3078e887485916046920f1d4c69a21cc75ea14669464291622c221467520883d944390a45b14d9116089d4d21463912e43b14d911e458b74b88b51844b29b2364ea412c85d84b652064ccb2094c38c87da4d44459d4a2950e33a8fa428e317e83a54851f4b238c8f1f459a14c231ce342cd2a5)
(k 8 13 0x39c6b88f35d0ead25e26c65438d72ecc756a145f91610f172bb0956a34988e7aa885a69095692739d6a951865755518eae8933947463cd626332ad2cc7723e5e0c426844aa906424aa945f48b1950e21d2f1fc6baf42087f438e6ad428970ab134844785a249d4106baaa88f24a154a21c6b90ebd11342dae22d0ead14e4182280a951a5446bd344391aad11a49d86a54a9647389723c4d9d54a1af134852f11e1a47e2c94e87226978d743af43fb1226caaa5429415554d47444c5fa1e62a6aaa8eaf42791ea5468f317f3950473d5457d343ccd2b52952a61)))))))
(br 71
(br 176
(br 80
(k 8 13 0x2ecb51aec52b24d0aab120e2664a0a32523a44e4b7524a108a359254ea4bca6c4cdb21c9a41c89d351d19e85c95130924a4cf1aba92a22cb517a55588d74758a4951326f1d26da4368e33891d6d58d1c45ab1a513a855144379c49a1461e9c5621366d21492c24a519e148a25544c845e8e335caa594451b427d76588d43d57a58954ea13c5e9cc5aa1c9a1fd1d15512792624765e89857cbd13278991367aa34856d8af2d50e1ea6b36c71a1c5dc4eea26ce7294930e6529ac6b9eadb16a87908c73c8af1d45da34a54a8c533cd71c66baed6261)
(br 68
(k 7 12 0xa728c4957a36d92af186b514624d6a6048d1861136aa89455a33c32aa6b6b0c79abcd758954998c24dd2528eabcd702226bd19e89a0ec91c6b12d64244eea49d33a8c745d95e22683a7ca7226af5e8939c6af29d3225f0744c998d389c956a4dd5d5552556c2442d5916349939519988394e58a17214beaa226859632f226a4cceba38e3a44d811865fc9c89d766aa5)
(br 88
(br 76
(k 5 7 0x49d2f11633e9233e4a38e6af50c31874393a3644d0324e5ecd19e799c71d)
(br 48
(k 7 13 0x43b143d89e45eae5d19415427a6c9329c4bc5cba24c973289b5a9e45a8f63289b35d2e226bf19d175788b539d42be4a3cc27abcbb998bb8ba346691a38a944be92a6843eae2794f655b45a81dc0933d2d35559894a0ca30c9f4d1af552a8d733c67aee3a95)
(k 8 15 0x3346b959474362ed1da991d29d17b68a436d5e19c633f8d47a94e4d0fe39d255196a6529445a2e1dc525a9173a8ca2ecb50e68b2aa546d9ce538de92879aee2e8d0bf2d5170fe8b96ba514657e2c6b9c7570de8baecea19a7997a37ccc6ba9c6bab28ec945dc5d1a311465d8de1164a8b8734586693c8bd5c3255cbb21c1248a2fa2c519bc9ba63171e8bb1bc61c945dc5c3daae5da2caa7111d3ccbd618c319b4f458cd538a6b34ccacb311e71d99826e63655562e6447359461d3c6b8df330fea710f2f47a3a89a2aa2c48533a6aab17ca851a4245e6643ca793a634d04fa693398d94618a7678cf3a90f3526a4d4aa98d548a45d2725f492273521e52eb699cc6ba4cc6b8c3ca95438e0699cc4988c399d651d92907136f339d6a79)))
(k 8 17 0x25479a34a08fa3aad41aeba236aa9aa944f913234136b7c864a7d5e9c41850146828d94d91272891b015698d24ed918443a6b0115998a6a5347fc689530a02511364520224d0e755a8b52b497226214939f64a35d31a6b64134b346829429d57a7906a2689f1f48ea147a364da1167d0d939a4e5d99a8d0fe328fa334ea9509f3e8af3351a1d52a42d4a710c54294a4a884921b4a70bf44d2eb3121798f399a26af16e57a146c92f71a16a53086c8ea2cca730a34a6a54f21ce5797a8518a3aa54a2c90d9938a5c9d2f29689aab370da0d47f42cba328e230927628b53ac96122972724d011d5ea1e47f1665ba5c97abcfa18e872544dea24ce6b130d6d46baaa8c749e6b2f5291b20ea8ccc99a4c5bb3c9394ec566899ad4a519e44dc630d44669d441d9a4cd37a590397b163a99))))
(br 141
(br 137
(k 7 13 0x53c60e7e97a9e34d4f4beee8716a3ceee9726a719a74727e2d4b3699b7372ba30cb5a6c9c1dc91112c3112cb5a84db0cdb58848b0c3d936cf56b9c49ca52b5223cd2e51851a247dae8a3848f3a78e736d1621c45922e726af35aafc568655a9274bdc62d4c369844ab5b6c7)
(br 147
(k 7 13 0xabadca708ba454a3648956afc4399f4b29e2454f2f139b98aa37a54ab9b212e679549b48ac430d7e2e696cc51950d9e4bc9bb0d4f0318e34d4e4dcb167c2c4dd4b6786d3647f26eb55b83fac54ef309526eb16187aac536e7)
(k 8 15 0x57e829cd544fd6f4d5745f9c74317e42d6da5869d9c67afc73d2eab37137aa86d9c72f20253963374ce9214edb3ccb694ee79c8a18b185a8e80cdc8fce533a68a32b443912a514ea116e4cdceb19abd46d9c6a1a6e45c2c56e5358b1f117719b7434642ddb7376185ba9adb272e327ef37ad3c26d5a30d6a33c51b0c56a9439e965197e9b6c84da3495295921fc71af471a946790380ab481ad5221cc870c2f5266a516a9126c4d8ea808bb2dcf5baada2ec4d634c5a6a5a26e6b9914b4d8bb7aed54238c6796e1fca3388b74ab0ca519e298fe30e069b10fa1a6a38d034da45633111a2ec952b4f228c2ccc669a9d221eaa71d4c54c9332b473a6c988918f89b9bdb41e8a697bd479a074f58b345be9e4cdea1213354b6794b5b97ef31866294ee719e2de66db9b84d9c6c32b74f29e71a9c699ceb519e73cce631d)))
(br 113
(br 139
(k 6 12 0x1214b4909132276f9ca5abb17630d2f570f34b89115f5fab4a529d1648c4bd0f5350d765647f4d92d536b7270b129e4e2f4a12c663030b1ae95b2c495a68ad254b1b2a5b33)
(k 8 15 0x44c4dccc484bf919574d5310de61cce264cd0367d1c1f66609b9cd0c5dcd52d8e92318f4350533848bd2dd5f071424ca8652e6250caf2f6a1aec27e27570c31f4692db7129e956294f30e8653d6f4b9c87ad0539176abcd64228d131b78517690a26536979b186838b15b95f2dca36f19e628cf9aa326721231d8652d0c519f6671f19e6392e2fc57bcccf0bf9199e44d877b458870f3564b1a98eeb712e53b0d7648457c4d03464799fd3653452d945fd7c5bd645b833d22732bc9617ec333d162fd778712221d4a1ad33190c35f99e95a592125443a9735296ac96e53d1d2d858bd2fc18d5e53d1c45b0c58a0689b3c21c9583adc6794f0badc9c4c90e4cd2241d4a4cdea464f523e83a074f579571330315da8cce2612303988b310eb718ea72ec53887aed6c5e9322bd53838c585d2e4f2f))
(br 169
(br 133
(k 5 6 0x4fc4958f0904ccfd8f1316e565a72714e2856e36cb75694a24562d7)
(br 121
(k 7 12 0x2647515a509345f9b6649335115e93a244d9464a89528f2e44d5916f1dbe8f256b644a893abc9528d9223eaf28d120feb72cd3250b1462ab63d91645d966da9c4cf0e2fe062452a4fc89dec59d2c4cb6c96efc3e49d3317f4b18703c5845c9d4b2a3031365b9b73f2b333298c52f54212b4b26d0eb10a7938a74ce3e52c4dadcbf2869729e2ebb)
(k 8 16 0x58a6c62cb328d164053611727ad895a5c4cb889b8b91f334c54cc8c9393253d16a5ab65195b59ccc8fa964251799b2c4cc9fb0c2f6464c666bb8b8b148e1e126d94044b946b118630d62bb89b5c55cd731e270718a1873352e3e55c5dcfe264845b9633f52e0e47c9794259b144cac4a7ab33387b6c578cd808aacbdb251cdb22d4e2969314eb7998a31273331461a9c22e6ed987b4c6588ca6ac332cd35a84c912c3568978c3ad99747538cd15ea114689628a7b0cdb18acb99849b4c4a94a51b0ccb6c8ab97e97b6cc35d959334998af5e91762b5c739064992745afc1ee2ebb26a8993331535988939ae6e4ce4ac30989ad6f41e9a496be4cb6d6303)))
(br 99
(k 8 14 0xdb49c28cbe6b8a12b69e4d8cf69c1c739012dda661c3c6bc5c61879938cd28c62b6e1e4bc4daee0e25ecb2ee2f3319a2dd86938cd24adb34e0e30cdb878c38bd2c61926628db16a5e8eabb838a51164c9d4891328fa4ca8b161e8bc8c285963144ca453613301364c545935273b31365318a99dc433e7299e1e9626c4da46a32964da4e0e1bc4ca1c4cb0c44a7c4cb3da632cbb1868b6b84384f55d42bb192af12221c8d44ab5b7130a79f94b4be66224a127e52b0eb24fca3c946dd0c92cde124b46dd645295a5dcbc96a1d216b8b294d42976ae8bd33e97332aa577762eca534a3f3f898f51a641f3a5316e226ad2dcb3679a45b97659cbc30d9e7f14789a5e90b5e4f0b)
(br 155
(br 133
(k 6 10 0xd316b3f4cc8f933a792d2deb2c308599c4c929332674b67c242447b26c4aa2c3c9163facd9e14cb727ca72cf031224592e564fecf618891135944c83d2da72713e5394a0e6c3568a15b93325d62d7)
(br 88
(k 7 12 0x45c3ca7073ada96b721ebf2b6b3136a59279f89b2de8b1fca39991383b3c22c30d169556e4e2962b516c32ce6657889ccd46e709761946d71224592e519335793387b6c4d966194b324e8b3cd7e4cd2528dae11acd6d8adc9d5124f4d22f6d2db2d49498cd58703)
(k 8 14 0x4fce71965f94b739b68910a4a855d7e8b186af13ea30a2b5448425164badc73a12b54c8d32dcaf50b14284b52323fab49895aa39996b166a8d2e4e167277387f1225a942d3266a3898f3122d31a6a383a2ecf1035a861ab469ad52252c89d4532448b7508d325f032070f1af3faa848cc51f20717a68c31874f968bf2ccd30995a9035694ac39ac047994628da61cf031e65bad87987335b0c81acc67a8c51b4e96266f321ed31ce79c4c61931a5c0d1639cacbcc5fc0c33e3a9ac4d3645d0f40d96d91172cc4662ecb9984890f5924f2128de619a30d12cb2b25199b5b8190740db6a7)))
(br 133
(k 6 9 0x4bc67ccc81a7e878db8fb0c12f3f2cf3367c4c9791367c245d96744d0361973159b9d3d5b678a144da7272265d8b122cabaecde27ca5698cb17abb2c6be4661e30d1350d2ed7)
(br 109
(k 6 10 0x1cd4b163231a62eeb622c99426962ee470711d9f933a7bcc55e6635e7e47531a1a5f03093579332bd424e53f0df335888b4cd5b1323e2c6624c4b72b6670f)
(br 129
(k 8 14 0x17a679b253a44a124a9930e1849eb6ac457c52b64a74888bc4d12508c32ed622f146898a5509134c95f5455957498cd4acc956214624c9eb690934a2444a84618bf4d913459435dac74a451464c8bbcb92352efa568c322c73a6c61aeccb17851ada34a2453a6467a8435d3650d165dac48b8f050c4d2f28d7a49ca32957e2f55e2f5762032d13335133512cb3149562711173ceb641d5b3d8bf146d9146b14d92f29ccf658a32b4d911a891e6b15da1c93a26808ad284a1ac662604a5cc51dea8d745c5fa6c93abe79d6c73d2cafaecafb2c9e112ad2bcd250cbad6d4b1ec98aeccbc39134d6db4d)
(k 8 14 0xc561ccd2729e65947230f647449d0c24e5e4bd6f336984c98a5db4e47071464d55eab97b0fe48a6e4e286c328c5ab2e6626c51b3e0e4cc99b3c26d9e5fcfc57932439866793f270af27cf6659772f6993956c579eccb186bb13e8b6bc4c4e533619964ce0e4fc315961bd7661ccdaf1713126333116d76191f0c5a7ccc62b5d96365231473369c3c2965dd0c629333f8e8bba785ba2cbb93858c9c87a4f4724f51286a7ccdea4cccb2428e8bd93aec998b7589468b24e7b8f8a5963332675917f4f23f1d2d6acc9e4a5651d49e3222e45d773917e13c8baf57633d973f136618a1af47b5dc9e26f3))))))))))
(br 99
(br 76
(br 102
(k 6 10 0x659fc931b6a712636c83c2d4e610255696e41e3e42d9e2328fc2d4e49d44147371b71f539d41dd073889b4690a36d172330b0a68cc6d4ec5)
(br 137
(k 8 14 0x9f654d421d6a5797a56cfc53d6b4e6caae87f9ac9d1b08d59535568c326c4da84a31b2af16820d454d4d64e30c9b8ddb4286caaa92728f5d5564aa682aead2f63f4d02556d7456d56a30916aae8b5aa8a118ab52b69a22451d8a49a3eb52cc27abe6a6912f599355789b5e849c7f388b28cd4501568831fc30a4c755aa447196a38d47a798639cc399a7e8dc7438c69a6c45c9e721af274cd1f26639e3f5d2168fa5f55a89518e96d13cd32466aa5)
(k 8 14 0x35c9b2bc6b95e6918657db43163e284b5a1a4b0915a9110949e4657e3648d2546d2d4fc348ff27859ce47d1b87893c7c62a4eb719e44ab4af6da1c5686924d8648871cec71d3c71a2f274750e53c52cecd9a332723e71c74f34b04124471a96760a66ba4a919cc9ba4a9718a8dce61230d1b41e3aa310b6b91749c71a7669578839cf4908d5463e0eb0b39e4b5d848ad09eaf1c7274895121651c1c6ba771f10b9d9af5520ea7a7693cb46bcd54a39ce346e3b2f)))
(br 80
(br 176
(k 7 13 0x43c93c4c89a2e5e63644cacde56f93b8c4bce78da4e8ba1f4724a9a91352ca4a3a929139a9d74224d2757cb70db69abe39e4e7520e529371a24cd9d2c8db6ca324a9ac86f24948e9e492c25122bd8b332d22274d49446de49a1c57b24acb17a5b9ccc22374d494acde48392192ed4ea35d8a4850944c2c44f1a4c6ea18535cc889947318488ba949890a519d4f365)
(br 190
(k 7 13 0x28d6924b2116a535358990e1af554d64253d27a591d23acb19c7110e85d08bcd3484a3b49c698446e1244c57c7e724264a44e9a44e6a4ce3ac5083984c567865ad4ad2150e5254359ca352ebe27d418bd942dd35998699c85eab4b793c0439cbd438c52a8693691a1b48d3389f21c8d569462bd0a89)
(br 204
(k 8 15 0x11f25ae315e438bb359b6712166ba26a326238e72ba95992a5a8506ddbe62506eac2a4a9aada38d2515d1296d4d525ba9c49aa8c8da14eba12ba49d3715b31a694130a506f65ad34c2535311415669b3722673c94eb8d16a234e22448d2a891236909550a2975d50446c946da274d4d4c22bc9f48c47db6cb0e739a46a31b6c8a42246ea853a9334944c5b642e274d4b489cd49b7929650672b690f52cc3d046dab2b6ce6ba53d279683ad74a594f6d227759ac0451eb226f1335e9a4c66ac524e36d4ba191fb38f522f599b91f45ca7b694328f274e4899eb37a68db21ca3a0883c9e5a12652e0c89b3ca7d7e6b65)
(br 22
(k 7 12 0x8b1175e9ce871366d9ce8d1364890e46a944258a26c84a1e85a1cc220cda294f21b6bb42da1136c546adc37966234af6d84694b0711af526cd622675234a521645ce6bd438bb1b4bd3c9c4679691c8439c56924479b2822e727116a459e452a4602ad0b762aca29ccf39cea44e02a3)
(k 8 15 0x4743599c439c49790eb714d56541c686162c84524c2628db1c4a33a85519cad28d13090aa2349a36c4699c710e6a33a96f212bb25d8b690ea53475c68a58085519cad28d127914e166e7438754f898984892268fa16910a6795e8e31c69b42c53cd54a44c898fd1a1fc90a9413dc687a169f10ee7246859097190b4e66f07338612442f4af979ac49d7a870c257b6c6797a52c845e9e4e20ee83a16b51c4419262954b43cdb43984439e443a356e26b79123652730126a2967289568538bd489d41be6692873849165511248a354616e6f21c2bd41ae8915064a969d444eb221e63651c613cd30d6a79ca4242e82a52f2ae931aa89192a350bb5)))))
(br 68
(br 98
(k 5 8 0xe7212af08b29645c4d5e4250e9f176578af33861428b53da6c6da6692916a3)
(br 90
(k 5 6 0x2166b1271f0d68f885a960e671b62949b3590b239ec6790ead)
(br 82
(k 8 13 0x1755241643898455a88afa4d749b8d797d5483c743acd471aeab6aca4893f227274ccb6cbea221755908d720f518e8a1b8cd327635c1c8bb5e7241c3490b6b9773b1d4879aed49daaa46d1739d0b34c8bc1cd618d1726b3b20e4717e27ada6ba19172671325e90c2daf611468383d91c45d0e51916590fe6b7188745d2f39c8bb5c91c1d764650f13f075385fc24c322d1717e87b5c5f90ee727671947078f897af45d92f5398c4bd4e7521e1649)
(k 8 14 0x20a16d730c9390a13c85da84f24a4485a1c3890a21689d0cd71ad769b1c611cd747e425f8bb97a9c30cf60e349936f522636a44e2186914750aaf11321d765f8bf4d839e3ec3518cf127332271f57846a8c7a9ed4ec915e6b84bc2d7a0d26f678db52c7321449e42a710a3da8d861cc6dc9c6da5ca34392709e939546b8db349b48588b8f9ae854f8db39d1a1bcb697a9f10ea32343686d7aa12a70884fbd4c342461a1236ece246aa4724e21e1642cfe8c91a5904fa6a391a4aa08b9392e912e8c342917469ac30e16d7da8c335c619ae55226a1c26c2ad))))
(br 72
(br 90
(k 6 8 0xe711952c2c5e84d9848593c539cccf0707230a021b69333d0b0e90733c65c2c61c049a7b0cf3d87f19f0b4390b237011fd86ad)
(k 8 14 0x186a314673a26878a333e16b32661ae0eaf07351a9c598db093429470b13e28e170753b340decb358cb3890b44d3652d17242e330c4593642c4d5e42c9b20c4da321d17e41964379c546bd2661cd16538469fdce1ec53db6719bd9e2165311b49dc66f22d7a1bc8314dcc8cf29c43c2ef24d08752dc638d0b1294b4d5815a49ae64679598ca6bb526d94858fe36d4e47ca194c439fdc75119a39c71d752d4d64e39c0586ad266898d9699ce52d3334d1383897cc49dd05092768bc9c56ccdc62b46ba2d0925ea78593720f791968494f671c638e32a7a26b31c65f90b5994f432868590b99b5c46d2d7191b5394b99cc73235c22c87358c23a8ff0b0a3a891fa0a9249e62546aa49d17b28bf96b8c379355f88b3cc04618cb8b8cd85a9c5a0e249c939857e21d66e306b1d5670b22e38e0e42a9c92a5))
(br 60
(k 8 16 0x2ba09b98e6467d869a13ed712e4f9cc5b93e8710e34a6db214e52539bed752d13e61d349391653cd60233559187311444f9a48ba5aa6a6a537222c8c3a489b98ec48089f1c6c31c861a2e9b34e56caad306af8e34387124ca78b873a3e99917b2aab312b31d14383a6e39e632d277356c93346416d244b90e42d0a410ce4676a4648b16964aeaaa9a9c483893b8d3398a938d08598a6ad917eaf8e74389b8bd94c21a63facc9b20e35cf642a9cea30d332ca2b672aac5c42cc65562e42d353aa9e02a51ce538ad5e99212eb32aaa51c69b0baa705396471528a56697ba13084db2442d4ecd3a89b262a52baa6a6aad6ca344d90b53841e6685a6cc214acb1367b3a841d273351c56c7ca6927a4c2eca1ce98a6c83a9602b5)
(k 7 12 0xa311692a6c7189b85a7c898b2349b45b8899846ba62715e89b1646956a144d9174f9ce13e715e8e71644d9a55a8d0a71250a4692111d598d73b94e8520e4da34c232c568ef2f20e8fc851334a9430a62419134cc4db6c518875994ee342c2ed7e4cd194d8af1ac5953c1d1a3651f4cc43a5e46d0945c3990eb326ce242946e30e24cd3653c1d4ac9))))))
(br 141
(br 91
(br 88
(k 7 11 0x24c992669bb348799e873d44391a38a9449d6649d065f94f2949bc74f5ce8f44b8834c9171c4997a91d4394a7f0c38f8cd9b83da6cf342d9e43da67189b265cf5b15d669ea52cbc6189b33cdb39d1630ce35d871b0cb545d2e95)
(k 8 14 0xf310f4d92e519275ea1493893213557199626dce8d29ab484da4f4d14f1d6289b18a26c92f314f0f42c4252e5db8eca9512f28c73a6d0a10a9b5690926293a6d1a34c7d2341f50e611a54ad917a5545edc6a52d45389b39899a95c78d308a31368d136b52b4719319aa5aa56c887184d92628493615d9a32c6152a54528e625dc6ad19e5d893424a52b89b39ad6ca36c56a54b52960279053c7d0b405ea36cf3438cf42d013e94a4d9092121846f45d2e51a1c3f9ea25e4e25e3a7d2949b7194d17653bd4214e38e8617a9f4a504f909469b2b91f087aab1434cd2529373111f30a02f51c71d2972739a845a9276999e1f4cf25693668418e6a723e93284699c6a510b97af4292f549ca585ad4c22171f53c47edaa7b348f92ba4a7238d39aac24b38f39f9cf2727e71c758a14f9ba3f4b28d2f6c8e349e0299))
(br 75
(br 113
(k 6 11 0x8f91249d2a30d16a7932b1136ad16230c2dac4ad10ea59b8a3242b111a3fa963e16cad93afc4d83fcdd7e2b467d5e4ea70cf588c34a85b29e7f14a915fa4317)
(k 8 16 0x33452c7e16cb02cecac54061e5fb6c6193616a91196871f5b6146c328ea797e8724eb2a4606132c385b3c2449b67a2ed31622276567861cae8e2d444932c38fb9c738cb5d91739d4e39c5fa2e87d958a32c79cac5fd0d4f12b4ca9f130c3539195f996a18c349ccd52e6ea78b12b62765678bf44ca1c3c87b6e0216a53946e70b55fbce3e17acb33ca7a3e36e4ea78595c5a9323151253d3158899112a717e334d63d68659ac444d32c5a383361ecf14edb17ed380861bcc18cc55a94ee78f83c932cb112a718622536cf85994b98b589a9ea1853cdd4f16b1322743b291317e7389933e1f65628bd2cc4db3c2ce4ea7858db34c5f9362d626cf808c329c2656a21ca528d8653b9cf30a32c4ad29e7e319163bb3e3e73))
(br 83
(br 113
(k 6 8 0x34c9b0d31fe6e4ee5ebf13617a7f26ebe698c3a1c5c588db634d93f85da1c7d30c97a96ae19c1fd86ad2652327)
(br 57
(k 7 10 0x4aacd3f19a52c7c42d1761c0c458996293f8c9174d93146606335031dca7cfc8b85b3c25e58c3c59c2d3233d0ad310b8fa2e938a32c5216790f485a65d83f98b1f5fbcc2ee8657c8fd0cfe4d8bf2ee32132c34758ae7)
(br 50
(k 6 10 0x49c32d1a4ab243a9b2809e44d4f328d924055a1d56a911223d88d322cd40d395189156ac439d0351901429229917e2ca3e0c2b5264fa89)
(br 36
(k 7 12 0x4a9e4d919a81a445aa244d90e2fd4a448c340d223d53147445a9445a44ba29458a2461aba81a44cef31222359a47c895d8f3136e79c8cf39e06a30bf468a34a89519a75404f2334db588cf6c8b52ed127b1b24488748a1447db2528858678fb356240c7f0fa84a3a856296628d7a99)
(k 8 14 0xc50c29b18642b4c6197e2866334cc517f1967c0c8c8271fd19d48c3336ea214a12468234c8ca459e5f8c593b6c59976618c38789b6789b23ea3a457e8b8cf93bcc669a610adb122cb8f83db359e47c6dcde4f0b19a2eebe2b443a366a336862158a1e4892663215a792c48919e994db9c3153242861146cd2159e26517286cf22ebf81842b0c4de3a871329b1f4465865997e91798bb30d430be8d31424662b6c64214b65d8cf519169b73828e6e1473753d3fb2b3c938f642891338cd519171f23f0123f336d8669971f1439d85ba7b3c34ca796eae5a8c348c9e1657)))))
(br 95
(k 8 15 0x47c40d22469c4679b60c5679870343cdb389e64641fdce7b18af35aa543fa2e798a1a268e9ea711ed2624e5aa2e7b0733d516714aac438aca3a91249c576832f13798c5d2212a7f4848b9e48ba25761a6e351d6226af30c348b8e3e0c332d22e380a945d8599770339ccf3885dd1de643cf339cf69b0f3489175289122c8b99e7fa1861a44a59a85eabe30e9241b8ce736c36eca364b1a68db96a548b9cea5938268f38fa02912263240d4142479923171c66d9ce8b46ab4424754a91a26c7d6c87316b651d5013c8c359439916751ced9405221e634d039db0c7d22c67c2512a3)
(br 115
(k 7 11 0x22693a64ad2c46c962830b13b906315968b18a2663e2b4c56587367a4c899624fd8a44d9650c48ab59e9b1324fd36244893655a1133550c9b5a8db136cf58a8c50adaa08b5248a1398afa94a119aad958588d71f16251a0e86234892859622e28d973150d191b2a3cad36bb)
(k 8 17 0x9a93258a44950ae3990ba5a269087f29697c9d6a848ad588939cc9a96a44da67924e1dda638a446c91362a15320fe871f4850fe998e3848fa91508c312242a1c5a8fa7f23242e6e2464e734aacc24e61a1d2abb18a1c47721d621c4b1488cb112b1071a587124562b34c927245428b23e4cc4c96a6197c6f1fc8999a571864899a479b913334448c53e9226691ca598666cde8e33484acc42616cb27e1fcd3a38c39bc4d0ea3112568ad22719438952b4ee8b88cacca32b5c6186a3232b31229aab4ca2267745ce6930fa43d0e1fd211395e966a329659a8453d33ad8fe4aac4b7a0296a86ad9b8b3194898cd9bbcc4ce6e8cc3c69b8e8e44c4ab8d0b93898c3e2e9b))))))
(br 155
(br 113
(k 8 14 0x4d94e791866794e850736794e5fa44619135f8cf2fd4e8b122186cf23e9f13e56a26bf45d2c4596630c5e94a58a2c679fd3e0a139a147f5b9072631753ccc45d3e32d4e09f3892f56a448b5fc0c2269b6788ba957e206bf17e58c5d3e53884a84991093fa956ed30c95b94e50c91163216792b5f8c524eb113ea56984fafe06226bf24ecf19e4f9095bc7e960db27e2679afccf47c79a3eb7aba5c8e939424f342c58c4d9e424b194d99a7e3e41c84d54a55b8a5213135fa8ca894f9c8a39986db0e4e24e712b48736d7e978518d7b52c642697472b4a594fa3aa69da1c90cbc679096293b5ea7cb1909a5863556b6b78392727ca7a4b2f8182dede42c845bce53330230ecb2791862d2d5718622d8a5bce452eaa9ac8433c9c65a4aa6cce3eaf)
(br 50
(br 150
(k 7 12 0x9892a7515b0119e28d8633d01568ad42d015aa443e88756b6467843a3aa71868ea7d7a890f35996e52ca34bd7a5456a56a6448b0e5b9279885193c85e1cb754f029c8d7474cd1ae7110f61c06d224e61a4442c8961e0453cc3488e2cda887327c8953c81b0cbca6469c5eda28c53a4a5915a42f0e5b90345edb792da5bcc448a26b2b1)
(br 154
(k 7 11 0xa319e9114689146c516e30d03518b729db2991613c86929d12186f332d223149b1a51d24532b510b928a353830a6c4fce25ba5ca5a06a32458630d312456a28cb55b51d3d4914cac49393633dae1fc4cc05512a251ac586ad)
(k 8 14 0x544b1133ce933c2851912c52d6d92c6da41da9b48b519eb1b08146cf29d6a8919e91097539863156ab1ac9795c5616556d988e71966d9cf1f51e931d069568a32cc468cfa8a02ad23eb548849d9e53d45011aea5a26b68d228e3ac54c898b3ca75442dca342b15921333fa6ca70f29f0c3878fe30eae970cf25c9f8b94e4cb4c2354e40d8644d32a318610ec345d5a29d460c6c34ca4428cea30d2a4c8d326522b5588d759d5952cbf186a329c698554754619ca348ac42fc47a18bf22ecf3587f42e3e4758ab544d3427c9919ec9bc842cf24cad4c93a8d290bbed845f95b596c85ad845ed65126047a903c0d849990b40e9b692163ce4e81d656325)))
(br 57
(br 103
(k 8 16 0x49c2152f698a728d864649b65cec27e76459212da8fa5d9325f6f659a743122147095e56b6585fd0c4bb2d874b14d658a19e566245b73319a28ede4b54d566d230d55a88b136c5ad664e69851c7c93acc93a6e9625aa334c8fb0e7e535250adaccb6670b27e458b14c9675ad3b2635b5389129d6a43d3f8593b1629b9383655a9b262a7998afa872724251d8d330ee6597f3f8fbcc13e3e93b9c5a8d332c5a947b5358a732ca3b98af1e6b16c8539ad5519b4356c1c35e8632d865354b69c5ca6aaa49d094c851c846dc9c799473f5a844b4c9b8b897a79514c51d13636c9156d366713)
(br 143
(k 6 10 0x116c342c2648b52d8659b9c18a90a7c9da42a76195b4fd7e4fd0b22d6ef314e5fa324645a9325edf44944b2c30e16628a32bd1228c7b24562db)
(k 8 16 0x36c5eb5c4c8992dd4227d6ad310f4c8e7488d744b0c5451a39d0a4a8b516f7316e4f9ac43c9f6b96e73b0c83a5d3226440d0f61a8d1225caf2f4519e6b750b141e681a8ccd4bd323cd4227673b0cd3808cb2ccf309f79a2ec399a9c6b93f2648b2d4a76990345d8630d3518636e3a19d395b51d5664e9194f98d94578bf81a1e4e4c3335e75b62879a9c9f92b878f339e4e91b0c6d97369986b51e6599af4fa8859b9c87b6c51b5c5b9aec399ac45f89925e852dd665185663a26e62b77984fc0cf361821656c320689a8c4fa2c9b6b8872dc4d5870315a21d6ef321ed7658c329c5bc3c4cc1c96acb1716229d3ef315f1369b642ccdb19b074b8d34f889af48793e3f9b244ab4a793e61ac5ae19b0f2cc66b5c659ae93b0c5a986d3538a33343cb2c61b6c9f93e1e54ed31424b5273cb5d6f0b)))
(br 75
(k 7 11 0xa750c359370b09950c44a8e1ecb1395895e5f8714249967858c5c43cbcb78390785b4c9da164f82dafc9b2cc51a9d86314a742d97030b76c8b516abf26d9e42d3b8f94b13659cac2996b3b58858a6c85b0d4ef311208f2743d1367861ac4cfa88c38092744e16db)
(br 86
(k 7 14 0x22c79a26a3042d664d9fd9e42d7a2de7f0feb52bc73a2d87271095195e858cf8088f97ea32bc8b448e722db2364af22c7a28c8b278db93d2c9994e2ccfe29d013c853d45322629a9b44f9e4710fe9958b349384589b51b9c44b6e268b8cb83ce46696508b8f99e53a241c9e58630d7a85)
(br 152
(k 7 10 0xa30e2bd2d434a941f57a2556a10ad916ea7529e41e6a7468a32dc40d46a74a8e74294ac90aaaf4b58094b53c5fa6db22bcb328cb5679033cd4e9119e6d8f37a8c5a78b72668ba26cf333014d9270c2c5206a7b0a844d99a0de2fa6cfe34c26da66dc3ccbc0cf6166cf2fc81a9c9f7988b1ce9b3d54634c4dbcd6eb1)
(br 108
(k 7 12 0xaf28c4cd0baca268b13387a269b26a1329b9f90b22eae4accb21e99a6c90a2ede612a24beaa53cd745e9a35d574ce4a2c52f9ac0c3b8996990b1dd6614c912bc389327f4dc9c518a3b58a3658799fcaf186a34d86bd6457c4d17390af438d34f8d34d8cf15ecb15eb7458d339cf340d474b146146c3528c35392f28d6e85)
(br 163
(k 6 11 0x90907969179cb4c19a97a9c6ba5eb19685e962d739ea29cc0c6690320ecd538f333563330c226d0a2c59a277036194f2dde640ccd65c3c5fa0627d96799cf4b)
(br 97
(k 7 12 0x314a5146538394052a1fd4a7921e215034e5466488190a9f29d7a2bc81a8d6a2070129d0b52a248996a668af1fe3e26cd78585f95e529ec52a8e0228ca553a4443d6a4a83d4e54633c879cf011ce51b16962dc2c98485d4451b159a554af19e62a8cb3296269921e26c8bb784a986961fc6bc4c3fc3c3fbce4e26d9a26c93b9c4594653bcc69c5e7249c51932c517e9aa5a91d443fcce06b1)
(k 8 15 0xdb1465093fd88af28f2e97d6c49eb76524e3cd1799a9c39caf35d2fad899a88e735e66b113e6b9ce6dc04799971f1ae1e56f0b057a5ea1ad9255446bccd621cea38f8bf1b65ba6ca3808cb2de165516a2bc4f86f974beb628517b28d78f881ad44cccd2545d622c55115e4fccc59c7d4e206d736c8bb4e0234cd7859ac6d88914ed88db28f2e97d6c93d958a49c4cd456236e3e4ecdb808b7858af1aea334c6998a85a0226d3b44c9f4b0b16ba1289c0c3d97a22d9e5bc9c5885fbd56a3cd3351ce423562488f2cd0cf578a35e8a15ba14d62148d254a51e45196a8fa1680a445196e8fa1656d414e5252b71d62a02a11035794a21c8eb6ca55aa24a78cf4590347e4a8bac4abb5))))))))))
(br 113
(br 151
(k 8 12 0x28c4cd46f52262848facca74289f1e4f520f13519f43c927698a734d0a29d7651a1c2dda62dce645d574cd7649cbf24ed922ed33f86ca9c6cadd0a5049951a9428c99678d340cb32c53e45cad53850e630349d7e9118a5692758843d8d271b2509f493c969e40c2d94a4e5427dae8cb33c4b51258af489b4caed5c6999667a46662ba5692d52a44658ea62a8682284b141d4e475131a70307fa8a6a53d6e44da73916652c9d32af)
(br 139
(k 7 13 0x5bce4a0c845bcb42875d5566292a5b0312b848accec4dd064212ec526261d0c4aadc90a629b9c8b196aec21e568995d213571232d14aabce6621394b54abf1365894a9f9db4ca78fe2dc629fc62d3d2e2545dd3cbaa427f5384aac448ab4a712ab7678aba94538790fe91529ecb7122459064c6bead5fc9c0c55d95b4d4e4508f35928721254b14f8bb4b521254afac54e424952c56f33)
(br 143
(k 8 13 0x5a53129b3b2822fedebb1b22b443aeca3c39555353150ee231543504afcad2b4b16e50d476308d2de62a0a87572be4eed229e9544cb1b18bf162d91b67f22661da57644d2b36c8996795a5c89aeeae29aaf162972ec38d45432be53d5e5dade9651c5ea642658aa196e3fc245d96e3fd7484a774151ce4a68c32ab4b4b9465351330d762d2aab141c68351282b715a50cd55f21016d669122c9767850aec4c92a852421e52aa5a5d6e242a594b2c5865e98ca595750aec67c4ca5a955e19258a54a5116529ec52adc6c8531a5223f9094aab57f270ce459462c436ca5798cf2717a2bb6b44ccf6741c2b99f575786b2ec5da8c5195133d9c84c1c20d166da965dd5d3e15a7323a519f4c3142254c6af16251a956f33)
(k 8 13 0x12a51ccc57a6284c0c9c8c39084dabca399c4c1fc48d0e0618d0399909859352964d52ea3abd3389d3c4e66a0fa9b18a9f99892ad74713228d4f438e83faaf23247412bf4319eb2a9b33848a1c245e9435dc7479a6a5a68e9192d99abe9e2122f4a7af9132953ea325c84887a79434faec529332c59e5d9195e9255058aaf9dc1c5d89112261d032552eb11163cd66a11664d8c34292ead6793324b211814bb3c91d7c4297628f0b4bd3c2ed424a932528bb42d2e7f5b89b244588f350aec41d22245624c8e1b3cd35098c52ca7a96a16798a28e9128e995e8912543ea65871310e2644c6bb135e91361a955e4851917a7f0de50c7f4ba5467c0c5ea8650c1c2169eaf8c93fc2d4e1b6ad12a1fd4a22d5b231625292556c4d7f27))))
(br 105
(k 6 8 0x49d3f43c79a1e5dd6c95903989395060ed91ae40d7e45ebe2c67e264a72de1f0114e2ddb22656229d3f798b18184ca56b187d4487a7f0b)
(br 107
(k 7 14 0x36c669633316e659773f2bea69332708fb6d2b26d3243c8c2c56e315464ac4597b3359858b6c4c96e5954d4cd472b17a7b22d870f1425895a48d4665c1c366464bcb2ade662ec5bccd96286b161c5c619b24c55b26c98b6c8b9ed630313957a4e4bd762c67f13121a1a5a50cb79aa06939415d8bd5bc5356f4f57e670b)
(k 8 12 0x5bc8fd2c25cb762cfca5ccc998a78fc2c5f9338bc0c6587b53b0c99a3e8b8c3a1ea72a24863e9761893a9d764842f94f2719a4bc7c8f93358c5c8fc3d6e21e2c67f1f22ebb21ec55fbcc95a4e988cb314b7b0e0244c8b2ec5fc04a19279ade4a79439692b9ca6b656c92143d4b1773f0956197e5dc9e3e47ca70a72dd865ad772b18ab30a52656e2dca33fb2e6623ef532ea19218fc9d5911fb1adaacb3499c244cc4ea2e714628cfe28c5db9d0e2ed1f578b53143dac42364ead5f8a343c4cd450121f0b4b8c52ec7910fa69e6b11ce858fe808cd58a656edb))))))))))),
    (br 140
(br 72
(br 160
(k 7 14 0xb923771185c0d647b97264dd41751e6b8cf35cb33087b9aeb9316b53ae346bab6909711b57e4394e35e162f5ee38cb519ead1c87baa493ad4c233c67ad490af4eb792c652dee53e422eacf172a793cf45c8c23d4e635c7b9cc61c08a34f559819474f4e33de4e2b2cc91b41c388c2af90e1414631bc8a319f21c088f35e938d0f7c09b1acdd4ea237812377d237759a8a33247ab1d1a9d)
(br 184
(k 8 14 0x1472d4b932444e8647a2444cc92e4b5998bd909372167ba074315e8f44d64ad8c91c7475f6924bebb8d2664ee4230e5a44cbf26759aede46b933b4b32909031c6af35eba24d3f1ae90a7e8525a9fa5c90a676f143b18a79fc0d5d5c8f735a9fade732de850cf90a7e9709399a7f5d1565cc0d5a4b483ccd3f6492d4ecbed6471ae467c75533d2b2ae94939847abb59819494f4c240d1b0f53986bd6606a304a6999e61a64ea2fd5d5651a9d)
(br 144
(k 7 14 0x5a9d5790cf5f53a1ee9dbacd45f9922cc47b8d7a03ab323d6a42c39e86b38bd47e1c5e96a5693c831ee5696a28cbd2d4ada18739c75317a6947ed51233cf724ee32ea42d12ad24e7bad6f211e752357d1c74b11e46c9c30dce734ed6430cc92d4afb2a13efa33eb2bd4489f33cf71470b19e5ead6f25bc67c9c51a353b4515e3a97ad68b91964bdd5799a947226af2c6cb17a6a50a93d5ca2dcefb3d)
(br 192
(k 8 11 0x2b4ca96aa4aba61087678a3d65355a959569590aba2bdd0b5e8aead4c3790e3acaba26f59576f226f592938d24f795a8c5d653508dd1e92aee3572752fa23e8a23eba50c47d1485d776a26fb515e55d155dbc94317af718f0b5c88f09a42af42fe8a9a9755223c7d26a690f6479d56a18ef742c61a929ab3d5a891867a8f7578a32b5263dc30d1d3233cd228cc331d0251d5d147593a8af31d1a51c6794b57bde6a9d)
(k 8 12 0x1674743d5759a8a3eb535aeab3792b238ef2167596349fa3aacde56a62d894d457d6549649d45f692214752263aeb42f5c685df535ae9136952d0bdae9473dd27d2ed6b28913327f1d30dc6566a652c99a7ca363913246f742c26a4d561eec71336b95e61d4c679332f5ae61a4eab569534d471abca997d55b5d275493f49d933d10b2890233c6242cd249e7a49c919938da4927ac8c7206af30c7ba06d7216f59a8f51ea53cf5a58e7351867b88f93d64ea524d49eb355651a9d)))))
(br 160
(br 84
(k 6 11 0x40c67a76ab97a4dc9c177274fcfe3dc4ddef812067d20759ab94617b0b1972914747a2b5c6b871d5d3b2f58a35e521453a52c718ff279eae43dcfeab879a1cbf36e8aaf)
(k 8 13 0x4118430c750c9b12489388a9aadcc2372754d4e29d0da2e8929089aaac3da4c128932eadcc21a4bd389f47b9759e8a18eb8127a3ac846b9248249c629a4bae54a1a429e91426d6e4997491926753093d2fb215d4e285092908e2ad18a3897a6844fe769b1c72720641e8eaf4688593b6298471428af172a29853ac90cb0ab939ae46d8685628c518a5d4eb210c72dd3625c85558971036ba154e611aec6893628850c2519748deb65241ca31ee853ae057221439d0393a6c42946d7242217029a8eac31865f98ef54e85f5594ee049e93b4ec855a3d430d8a309753527648586755aa042f4750b51d49fa1402c514b6297d5d53a5118a4ea070249c9fa4edb18ac2d2cc09797a8c738d0b4f57375082314b335d738d1ee5985d6b88731d3a5a93b62d14c299))
(br 64
(br 144
(k 7 12 0x5d1d47d1a14da34619760c744d9649a6d1a6544d8c353d650ac51769a97dc69431ac8f116519f5125d49ada46b90adad64ea0e7aca144ba4d8a13bd0dd435eaf7d277699eae45f5ce3b92630c2dac89b16ed7348639277d1d4fa35cbf2ddea9d07724c3e984ba32cc39a9593aad4349eac68b99e82eae51235cabd653aad)
(br 176
(k 8 12 0x8e8c23ae347bca49d332baa8a2fcc98e89d2a6b37919e3d58e185924cd8613a9b2168716ac31763aa52b913f94a1667bd4d76713a7a96e649862e58e18eb92a4639eab51ce28eb29db385faa45b8eab50a3c0b32146bf54993ad0ea1d56a54d66f27d1ea3d59221473e342ea247bca45d9d57232d031965c986933d56a1eb292255a8f17e958db39c71a1e4e3dc46d14548627d0e7a2a1e3a214b5514a5e6473da44e96a79618db4ece71b69320654eea2a4c925cbaaca1572c50b7468551ef59428b71f58d2b2514ba2a8fa3dd0ac54a5524cd8d216c51ef290ab429d572568a33d5452062dcf254d653ad7)
(k 8 17 0xf711655c6527c9b29c94a5c7b912a35c88f264a70874c87d53984799ee42d8f295a8d719e6b996c5548cb17644ae4b50b70c8cb54b14822d48e91ac50a3468b730efa9d3c88b917af95b9db1460e77792763dd23bea76eb452520c47f31d8a5a93f28e51d7251d874f3d473c9c94a4ed7d695728fad1c67acd4a78abd1d3b7dc887a8e7618f74a5ae9d09d61b14f23073f4d6eb5d28a6845daa4b52b5124ed4b107939437bd5cbe8da5a88f0c8f21759554d158a1aeb90bf4794665ad4ea24c9bc0cbe91a3ac9c679b7256adf045bf16fb454ed6431cd72e8d74ed52475355a95a32d032baa182da284f1b697831ee42e8a7b1ee3de7ea70a953d5952e8b2b1437bd5d8a16e38cb63faa4ad26889a3ab510a2e9374b6b2b93a8c326b915653b69)))
(br 56
(k 8 14 0x14f1527bd5d1b1b73f4b430d2d2273f5c8bb2f4a98ecf44e89fa871313aa1d3ca7b5d721849d7ad7444c9b22651d7f6735c235924cd524ca3dea0b32e90a5eaa447b263a15329132611d49d2167b93a4cd0b3dc9d35d9c3dcba4d50bbaa3c4c8f7948ea0953ad712624d0a176521ee853a93ab35c87916ec9133498ea3dc1884b691666194ae42e8c246e52a9206289329a8ea9d3e85ba34e2a6454e343e84d54de45e85d3591e892768b610692bd1250c49a3c36a75b08bd9ea14578ea7d5c86dae55a176f51f4891ea348f39a8bf3aae53b21)
(br 144
(br 100
(k 7 12 0x16111eb0a6ab91463cece29ccb28e866d51e62d64578ca42d7b45049df5721ce10ae6c22bce315ebb1d457842c5aca1442ae214ed0a24c5ac8af2268a7d2c212431ac830a6cafa2a34578dccf5352fa9a9a47d0b7be8b746d14c25f5352af4519d22a6aa29572bcd216d64629d)
(br 92
(k 7 11 0x30c9a9a426d26451ee71ac229e8abd09f4490ac50c3be95f3ce6a9d0c5b895a24d3a39cb8af50b3d073d0de610e45175463d8af28cb53a838cbb5917a62ac2890d7518d753936752de50efb3d42904628ba328db17aacb14b8cf50a2145d2174558535092acae2c53e87322caf1f483ad46bb72ca8f735eb235ed25c67a853a8847393b2766f4d55635c7d2756e35c892745fd15352fa4ecf52661)
(k 8 14 0xc31d48d24e28e8a234ea9eaf46291330ceab5073b0efa9a8c33a91a1867d3d4a23ccb730a74ad0478c4fa13e579ac4f90abcd0c7190a7d15e49caf349ea8fac8939769f11ea711e49aac0c51eafa297d9e8af18124ec25509f65946156af09f5ea6d0a15e852ad64559869a88f092afac9f46593e51871974bd2355f456286d56106379a28e315e8f106b2bd2f26d6b2755a8578511a5877d4d48d4e828d64f5010ed49bdf49dac9a55a89)))
(k 8 15 0x8724c49849a3cb7d68478d75ba4cba7d10e228873a8b71b5499d6ea24c4b93649adcba850729d097a4851c41c692fbabd51d0835396e3cd5f454693b3d446c745b9750a4cd454eb242e8fa478671ac3390a7d23d9223c55a6d8a4e96a8910e4d8bb2dd3a29cb75a9e42249d2291d275922bc931e48196e7d2e85515e6bd1489c7444d5e819f411f8d649265bbd51aa918a5a9272ccab9ce5bd1793a76c51ee44d66c712f9993355deed75c94b1e6a5e34bcdd63a27438cba40e3ab57a82e4627a8c545f72c49748d654315ee89c768a99))))))
(br 133
(br 160
(br 97
(k 7 13 0x31d2722ea387138e4e8f47ccf117aba960645e97dc686bbaa464e16b48ad2b996cf4c0976638d78196396840df5352de4e53d274b67a2644c94471145c09b224ad28123e47a4696206b928a81a5a810ea5a95a40d3a91aca1c3e849a748ba144116e715c855b14b52b45ba75022e4b52b49d4889764c84a5a8e46e3e9b89d2b49993b6c67971a38814ee3ea3)
(br 147
(k 8 15 0x2dd1f0e65ab3c8f9669f0d75e8b92cd324f8b95b98e13255afe8f47c48b3c6299e63a7cd73d22eb7a8ac28a1beaea284a2a648358cb36b863a64bd2acb718ec68c72ee7a2ecea4ee65b113ea95c855d1eb5df467d6455f2e31d1eb5dd5232f142284a7aac63a7c50af57228456aac38af5222fa5caf46389e35a853721159132a7699662f4389029f5d838d8a5e96769e045a8732d5a68f2ed6e3145aa04c0cd4c091e23c8b2cce623d6ab71425d8b323d6b596783fab38128a8f2ed8e871065e8836782eaf4cf598a12e5762f46c8993990659a6cb95bbdc28454b5c50a6d9e27c9746c5ca145cab6be292c516ed331c53aed0e28a43936a1302a910228a5a28552b9a6869843811ea315723e9376b18d32db)
(br 107
(k 7 12 0x6154f286ace4d6f286bb14336e9e9d8bbac86dae6c7031b23669e09d409b2a3d5eb29d8b1af6074b09dc09b2ab95752cc0aaca1aaf6f54e9e24e764d58f2a656ceca795b57acc842ed6f27ac72ad53b1a76244a9accb45c97611aa12a5962844eae462af440aad1e17a43d2c59a8e91bdc4989d6998f2f18edb4c8732a44794f69d2c40aed6f45)
(k 8 13 0x43a9ecf29d1713d97a2f6352c6c8bb0eac75095b2d1a66388f18f2fa58cf2d4bd2850e2f2a1325b61b32f4dd47451922b65a2f3974a4bba2864d7c2adee3dd96cf087639767ba7c64d3d373b030de463cf65a11f2ddb71b16e6d843a3cb769c844a56e17ab72cd8a21d76f7a785bd8e931c6c99d850a76c72f46de342858ec78c9b7de42dcc9bea9a9d29e5bd2f31d5749841508939d8a32847d2a57ac518e31def29a28c72f2752ae32aa1909692868ac51263cca9508a248a7463cf6b2b9))))
(br 176
(br 80
(br 92
(k 7 12 0x69a3c89cbc6b9fc3793712e63d7c5b98f6f3f93349d37478c752c81862bb97dec638de12e639fc6b98e6faf94524f5f5bd1e1ae47c9c5b98f4b2e6bb979cc36ebe3f95916f8f5bd1e35cb4aee5ef716226430adda611ed741cb76d8ab2ccb72edee34de74f159368fa23cea9f)
(br 122
(k 7 12 0x49d5f1332f1fc8390e8f13aa5ad24cebe16263ccc63a9b2f4d45ecf463911b644cfe1927f978c931c5bb5c5521d1f7b0c7af8b731e5e324b7479cc55a769b87584a061b48da28c71773d2c6669f0a5ac576798bb6d8b76988f176db44c59a1d9f4f)
(k 8 14 0xd32f4c716e5e98e7965c69a3c21556638934d51e52e6e40c478857b95702132f736d4b4843ca439518e90e04fa58c5892f5ad6f95133a3af44ed346d89d2ed628da296f26f272be47d5c2595259d2c5ee4e51e9640eaf81266aa94fa5e6423c96438e655d3b168bb102c51d4823ec842291b45acb5cb1b0252cfa4ceb213b955348d16ebda29214ac9be0459ae74513740c59dcf322dcf6514bb2de57591926397a7d9387ba9f8328a90cacbd9da6c21c935592f6391e27655c08a92cca3af4fa49d5752c698cf9094bcccceb213b955345897659a3425af68b132569b8fa438cb2cc40956bb10ebd6b84b976d719e4c91f275395751c34ce643cbc5254ba78e64fc9c35e5e43947375b84fd1c4cc9c258fa2f44ca9ce62f50f2f146ac99b9e8b397cdd8f09)))
(br 144
(k 8 12 0x5bd13424c315644885648beadc3aacd3a54d8128e6b987591ae4ed15621e416ac55ad90d7848a3c5c4fa5ea7a4c97dbd721af4b53c2270235e125cd1cfa57cb12bf8f2d65b9b5a3e04a6abe97dce8abd11e4297a89a12275133e9b918e81266a7a7a851568ba4c6073ebd5c855a7ab910abd16e428872ad266ca74498bb4796eb10815893a9eab5ae53ca3b1ca389dafa9ed745cacb3d875710244992224c95e95acb063a7ee653c958d72ccf6bfd646bd1cc9af8cf35e9631c89e3d35326d33b)
(br 88
(br 162
(k 7 12 0x12ecf16e61b14979eeb319e2d8f727492535b28f2368ba762274fa68bd176b997da441ed6a6ab226c6da0e5bb5d3e49d4d1ef4722eabd651e35c6baf69e2e4698b3a7b5e5f4b27643867d9dea2dd7233d86364b723daf370c31868b94f8b20767478f54dca73dd662f469ae4c3628548d32e8df6b36c5ed1c5ec1c2ed068f6bd7c186cf57e762e4c3ab9b2226619b2b9dac5cd1d7b55)
(k 8 12 0x30c47b5c9daae35e938d1866bda42de4e35e063647f2771b1aef71af0320e045d8cf2edb233cbbab8cf3ec4ed7d373f92f29c47b5e064de361074dd1e2754f59b3c1fd5a0c2a5aed1ed71666ba7ca799bd449897274627a903a48f724e8f1ff4a49c3fbdeea1d47ba742ed024493a311b649d886d28c8d9fc51d17939ef57c08d740c9dbded2b92ae49e76818d77a8979f6afec6922a6a3c9c97a067bd2cd79a7333227bd5db214f51db32752c9ba766ca0618ad72e5ef57c087a98623daf3314b6bbdca4a7681c9eeb59))
(br 64
(k 8 13 0x35c16cdb2adae7daec848734cdaeb71363642e984fa29d1a1f512c910a07342a1e4e23c7d04fe0d4faca1453a35ae2dc8961b143dcc7558d72147d5b8411f484add522972710e7d199a6d158a990d9a68d7468b7848d740cfa22ec32ddea186324fb6718e5bb5c42986c5aca742aed731cb7848c75e46bca49d7a839276abcf4890f56ba76b2ad20e1332f53c63a7e761ae4b976772668d8bb7ba4cbe87f23cba265ee36e9e85ab8c91324fb5e0613e47b1deab9)
(br 56
(k 8 13 0xc5324b58de6492f4ec936389d6b8a5a649d25e931af575bc2431df631ece36dae13a64adcbd47bd42dc93d9c93a3dea35cc33249f9d8189dc9789999a367ba4c5ba1493bd6ae18430ade54dd47bda57a296d781ae40bab311e1e4cab7126b9082309692de7abd0a3b7a2e498438f57ac54c8648b76c9749eaf41cdaec55481850963ae4a92ec61a8d122074d4e8bd3251b4510a33d0324d32518c510925f276ca6493a756e28da93d43c8795b96651d142ddae7a987695e8852ccc92dc6b96ebd548b7a4d03214b4af5727d)
(k 8 13 0x2dc16e9b3e8970f73ea9cf244af45b8972dca746912c916e94887448b721c8990f794a51a19e7b21c8d2ac21dea4be12b73eaa452d366ba262d66d926b32ac3faa43f85ecbce623d0e4dade1216f091525b95642566d71529b44e8a2a48d9294be96b77aa645b8d7998992dcb66389316e4cbd6ea2667a9d09910a7a9bebe2f48518e31d2e992d694aaab7978c91ae992aeb7a7853a144b8db3dcfab71f6aaa64fe34c4dd2485176638fe931274c92664bd449c0d1eb9))))))
(br 144
(br 172
(k 8 13 0x5592696ac449a744e9626489d488ab31483c10c34e89d2883ea750226c47b5d62102c51261f5029d0d749a76b1244b21556cad4ad055a050ac520ea4839ee3dcc7438b53e8f731d2225d5721c91938bb19f3b49d362ae4f94f17296cf31d8629ecf84a2454cea4ceae49a5a9d89dbdd475a8b52c42153e4799eafa058a35d7d28e9daaf6f38c9dd4d5b7917623cbb7b99e638f731c63ced3629ecf8489d19f6f1a65bd155313a5691e5bb1e4e059a15565156ed916e56de453d2b5594e514735bb14a991eb11627b8bb39a75aea11a68b9ee1b68f2b4b71355d92e4be96931b67ba9e85ab9454ad350f76d8b56998f7313e41d4f6293a58d5d421868528ca598ead9d90713e51ceb7920e891a6c7ab645ac65ab9)
(br 162
(k 8 15 0x41caf9ae5c94653ccf8d92f638a7c5ccf41cd7ab9171438ba0e6bd7c8b9ae9f1af2f33f269729e8daae638cf2bf4f398cf53c65a366998e32cd7abd7d2f81047a5ebd2d6a12b6d9be98d18e5097a8f30af3af90731ca9adee7271b27dae650d574b55567858b5cabaaab9979972af851af55276b9e2496a7635eaf712fa616d66d8d759d73a3e06be604cb24f73342606e355a7aec6793b4d9ae5c8a79ae67a0e97ab82deb6bcdf55f5ce4e12624d7259a3c4fadc6b92f51d7acb638c2af2a1df465d7c35eaf551af2d2be41d53c4907bcdcd7633c9b16eb930d476f2e65af0a55d7328f8fbe9576344493b22562ca91b852de59d7a56d6719fab6cdf7424ed955346cdf71241d8f2ceb7b1e9f20eb3d7d4f13b4493b2dd42cfc08d718e6bdbc41d17a3a769f2d6a9b3ef34b)
(br 170
(k 6 10 0x52cf71234720f334ac7bd0c50d17b1b0c63c2454e0e9589ade447b64b15688f58d094db5c978d75d8a3d0d35c08ab9af43187331766b9865ccd6de1af354be974f)
(k 8 15 0x7bcec315864d9ae46cab2086b912b116ea11072a30d8d2746c95a21cc34eea435d3a50e54d21c467a84cc95b8d0c72b7928919e4cd864cd6e9d848930935a94256a2433d12b119e9d4895712d3a93b2847528e91588db1a6b1449434ec9d8753a5cd8b810d796897b6c97d1ee6bedc4b59b635d4f588d725edb1aeb74e93b1ef4362da5734d17d348cb23f734896f29e935c97329f8111f8997261834a75af7da68cf30d3b35ed33512e2cc2cd87574e97a1275314b55d73bea745e8d750b1cabaae1219ead2c46bd4c61a7496b5a284938988547aac8f8c92850aa589f2b4a14b91793b1d222971f4ecccd5c23ca7a153bab943852fa52ef2b89574eed31709dd7d4bbc8d7b48d7b8d0c64d0a4b89dda5735d8b9a9e9da7e96932c69dcb5733d))))
(br 184
(br 72
(k 8 15 0x13b26ec335c1af1f9ea5f632775713d6393d6b947326762c4c31469eae6c615ac318ed71869eae6b32d11e4bcc3678b9565ae25e9917a8f1af1712f07226cf698a7b5c97b3d07ab8d35188926eb99867319e6127a2b889ba89338a5c51a7a97d758f451476390e33c56b1e5e31eb247c9bb3d470914e30cc1b3d6231d0751c6c156bd156b929ec36b9071af5d184979cc89a158e2773d2c4a32e6a7c4d9f3319e33c91956bd15ac76b84c91ed7132c75c93b3034555e26f7)
(br 80
(k 8 13 0x1170c73a8c71693dcccb450cb1ae8b731e9b1b1a628c9d678bda8c8f63d1463a3660cbd9da6c2f66e26f577b88f0b599968639992b917599986d2ac9d0bd3c9b6439ee5713a274399e5a62f58f8f22c27562439ee71a2b5c1ec63b2c679a67b98e8f061919265896655a6467a8e8a2de26cd355d8f5918e31ee74599c4c29ef7ab89d08b950b1368fa5cce37d0fa7b98ebd5368a1858d0eab11993a97b3d968b76d46b18f7310a54d1e6634ca6b6e36b9)
(k 8 13 0x4f46bd5cbcab35d08f176b9abbdc329766b8ab61a761d6b22aa0ce04615a5732d09733d865545bda5731b2aa35cc3ac8d75cccc40cbb22ec92f5ea2069913220ea44ed25796b89b104abf0433d337922626292d745d863148908a9d5cd14275ae36d8626f5d18f1b0d730d6256cb5ea1ef572872d2d355ca87acb533236276b14f65b691aeaba3658d3b53e674d3329693b2674fb4d5572575553e88d2742eae42ee5e4ed475d1525c92f4ed346790e51d561231cf713a34d520f6d728d1b58bd44bd26a39933b1864bd9e7b8f71767ba3daf030c25485d9a6d730d6264cb4638d7b38d741e2627ccf51859b5ccf16e792a5627bd5c519ae27769186de81879ae8795d8d333cd754af68a71)))
(br 88
(br 208
(br 172
(k 7 16 0x1271ae5b186d924c35d1f03103124b5c484138d532e74a628b92aa047995a6d1eac894554ce3a49e433d2233f0223cf2892964f503719a56066e4ecb925b8b25aaeb0ac0cdc48a06e316eb428c8f55893adc8f2b62e0da56c5c51d7d3b2e91493933285033d59e4ce773526a23d2233cb7369451e58a4b45b977335686d08f48cd53b951337a85dd15036ba4e8d)
(k 8 13 0x2be267477a93747d1735d235d11b2e677550c249d2d48cf46ba5a38e2e1ea5d72ebedac59d0264ced53678bd1239f1679db3d3e4cc8193e41d9f4b1af7519ead9aef728f67b7d1441cd714793a766b907020cfb7a5b272df3b2dea9b5d2224f810d7b7b0b8d5c9072dc4bede4beaeaea6696b3c9995649ea6d77a8674b45bebea9a5ea7b3cb724e9d973072be5cbdcc489d838cf17a6291b4b4796ed7a2d24a2a062dd4b7b8f71eb7d38d1b338e32dc6b838d7d357a99f6226a9dbdc8396e5acb76bccca58d77b92b97d16de27cd74bd1f1aef7498931ae5eaec7aa771b11eae8c32f67b033de2e0baf519261cec1c4ba5eb5e5b69))
(br 216
(k 8 14 0x50ca1a669ba44999136d9275bd344dd5348cd449d7249d2d48cf45ce9aa988345d2354d1e5cd674ed234f8b3aa77db7d142e6661ae7ad5d3b2f68b2929e35f2a46c6bccc9bcb5ea1ef4d4f47acb5723d4bede447a2661964b94887adf418b0723cde4090749e3c6bb6c8bb24c0ade8b691ae35f2a19e839d48924e8d275ea23c934d52320e23c5a4eb252235c83c8cc92dd7225e5d2f44bd1a5eee52925e96ad235ebf95a2d2435d1e35dee11f6f2e45b9b2e32ae4ef4aaecdd53938d92e47aa74838d74e9738b127679ae5bdbc35cb7aecdc47d4e661aeab20658e5eabb8c679ae2d776c396f371af53968f71ae3d5064e917a9a3c2ce4e8b9eef31ea35d7649d8b0724e619727aade8b59)
(br 192
(k 8 14 0x49c71a375b57c9bd5d3511f718cf8da6f5d1865cd544695d5be9a24c36adf2b451ae30cf54ee3649dc624e6b9eb3524d23558cf30c6ba4ef54e8b7b0a96c9c40eded75c8a1a5ad71af2324e49f2b5f4ee8b491ee33c47899abb5c5c9aef7a2ca4ab94f19f3b8d8d71af35818d722ecf22e9ba7c35dee9ba0f6f14bb594bc79b75f2921af89315734fa289bd34b7ddc58db6c7d7d3b96da45a8d7ab85ca3e062929ddbc67b8c276af37939692e469e2ce31865bcde5a34cf70cf418c34ea3c9397257d7662c1c619795259ef30c563d1e35d3e67ade8b59)
(k 7 11 0x2055251db37924e6b8d73c929274756cd24a5a3653e6629b5396da454d2db4975a492d11e6b987692ae544d64e2ad8633d536b8679932709d67bd45f53aa9b5e92166d744c89b0ed2911c64cede4cea61b24bcd74edf4e328f6f54eba2af6f54ed216a61b8c539276bd4e5b59))))
(br 80
(br 200
(k 7 11 0x28eb48cfacccc99a7a26b6f27ac754ed25bc3ed2c9ed8d4fa496f18ea489f5beaf3340c63cb6b2d725a4ce9a4ce7a25a752753db4851b3c97a8ec7156a9cb503acbd46d989979432a74f51eb22ba2d18f7d19e9da4943aa8d72fa9d2acac976399572f6bac79ec2454ca9d353dbc9814248dadea98b45db037d0fa5356e9da48b7133ae88f324cfcca74c7192a3933a7dbca3a9696d4eb327)
(br 208
(k 8 13 0x9b9472bf454ef135d296a294baecf426a2626489dbe8a9a88daa913424d9a7755d68c2ae4f528a3116bcdb0a49c241357abea6a919ede42f345be97a35cf59a9132751a6557d1aec515fa2a77922141be8a9a9454d736c510e89934822dc4d28ac5274f22e49d23e8bdf5350da26af67b6905a31d971a6639e48f1929126aa5a7a6da6e4e0d37d30a49e5493af4168a3128b720a36122649ea3c215ee43aac5693d5eb1c67a75ae2d62510a4110ec29273d5cd244bd4f55a7624eb73262e33233db262a04c9d69a53142dd3a568e4c91b28495f6d8a31b2871ef175b91764914448572a35d0319e7a92f6b97333156204ab5bc9e6a10e4d176890b73690ac519e559665ba751b59)
(k 8 12 0x1471469ba775d2ce50e975514d22475469b5515551434ddb74d29735128f5137a5a2631d1b6dd375b791094eebaaa812a748995f53c823cb168a5365a40c89bde6b692fa48d3b16f272e5ee519452dca2c8d35a592704a20ae4afd15b749212235368395a5bc65cdc18e8728cdb9bde4ea23ccb28abb0a727b0ec74492731c5996f37515b231c28cb75cd5c28e6f09157030b75ca6e63c9c6debe6787933e9aca91b45628a2c4c8728c930f763aac5c88726af793adc1ee8a53d279bb6d3b59)))
(br 72
(k 8 14 0x25e9ed7555113a3933aa9279a8bd24ee32c6ab267539e92d35d1328e96bd595a6de4899eec6955535b263cc93a8e32c6c79e94d4eda45596b6793d6197d8497d4d5473264e2f455aa6ad15a9d6bd2449d5653913598d9324b3548c730d5a1d56a0a35995ad924c6bc0d3b590c747c63a7ccf0bda392691a6a87a5846a9b45898b5d349ad545ad15ee30c75519274b493a3e49cf24d50f4b09d6ba4e13ed731d72f728aa3a48658cb3aad461ab430c933aae429ca36188d49d8e5ca76b2226ab29ab32a4bd16a5e9348d97a63572751728da76d381)
(k 8 17 0x52c9dd553518a28f5b55d5f4393b7b8a989946515b74d2361545a4687b95236d8a5529649eb6afaaeb9a6eb496e449aa8b75296ae8f735c791ae629068b2928e4dc99274adae94d366ab0917656893ad463ae4ad4486788f44ad5b249cbcae4ea0b76ca77270db47c0c548b9be881b3e9a46d158a31ccf1fdd924f910c57995a51a253b5914e4256a51513548c728ac518a9a9d572226a92d4a2b145491362ea43dd8a4b4eab9208b513a3dd8ba93c8c527481ae6b240f2369))))))))
(br 132
(br 72
(br 152
(k 6 10 0x1272a45f8d349903678e75391326de423552508cf5e984aeb2a2b42da6b647194d9392728d36142cf29ce3366be7510326e9a23ca33a91a9d)
(k 8 13 0x2ac51a6c67926d30c94790b2719e8d23ad88e3ba89bb484e98e58dc7472de6995353bc98527abc8a12f70b1d2679528e51dbd13b8daf90369df6924f52f2f48d13fbcdf450d3da991f978c75f4bda3e2450e8e27ad9c4eb6ba312d916a89aa8e733c9399e53927a9a3c25f6f24f336c8a941e7aab12733e2649df683b1c41e8ee313649f2a3a91a9dace448f8d35f6a633e8a13b6b1c6bd9a77d63433e7a4ee24bd9a6c693b69a68afd1d4daa8cf1ce71a249dacc84a28a3afcafd9c71c4d592b32119e4994e4dbc8cf1c6bf48446abaa4e34a2abba13094325f4925f5d20e41d925ad64ea38c9b19ea926641e8ed31c640ce38fd0d1225f0323467a6c536de44eba81d0d3b71))
(br 64
(br 152
(k 6 11 0xa6ab42e8b750d5a1ce7f1c6b728a795a871afc6db3cd754ca46355a2dd422dd791af29549345b85fa3c3fb2c6dadd526114633ca1a9d4250d275a9d4718b7514819af4d16e5da5271d74f29d)
(br 192
(k 8 19 0x4fd370b55491b3b47430e4e30c7f153d51469d61ebe35d6f47236899f6714ad1b6a9bc89dc4c5cb6c9be0f1a6c91f1275a9421fca1286b52b7824dcbdd2d5238d1b792769ba8f8d3675a35c5be345bb648263461a74d93c95f1c6a191a9d90d3457d364a4a5cdd2b5b8851349d468db2f34da1da42c9425687d214ad50f5aba89b136410eaa12a94d0d794a8c3288a7f5484d2a49d46d747d8b72744eb8ef233d3bb793b50eb641c5a95a893647520e9da3d64116ad26ea9c68a9264c223e2ea424ed4d236f35f32adad0d122dc99143a6ad5b355)
(k 8 14 0x4fcad10a9d12e44ede1aecf38c9d818fb5d84ee0c3ea9d2b4d8bb46d7c6793f3f955a296a38cd7bd8e3196cf172d7afaa42d59e4f467a7af51dc85538d74ece75d8854e88526447932b56cc9c4ccb5659ce1f4b393b0736c5fb9e3624ccb1267193b577dadcbd82154e4e8b5679767f19e9b236be2ed2b3ed1b5b84db3c6d9aea71aebb938b95bc5d99d5927a46d3ab70823c8679e9475e463e26ba2ecb7acc9c2dc9e2dcf695a6c518b72682d4ea3742a1186274b94292e364b7c7d761f76116a56d646c90a478ab56d364e31cbf35c2eb9c47c9cac959af94d3a8c7559fcaa93a3ed5a71a18bb1429d4689dae49d20ead4d94711f719ce266cb2ece750b6438ca75c98451d423ed5b3d28a22b2aa689b5347233c7dd34e233c9b46a756f21)))
(br 80
(br 152
(k 6 11 0x50c57becd319f0323edb1034796e314d35189d2d47348ee677067a3cc2574bcd34ea4ebd421e0649dcf4f0a6dbdb229f4d998c924cdbad847bee8f610e76c8b79999e9b24ebc8b76c93aad)
(br 144
(k 8 12 0x24f3356c2eeb67d9cf2f1a73b25e6b8c76371234efb472f223e752f71234efa31c69c1ce7a39279dcf4a3ac236483cf489dbf1246c46d1ef3450d3468cf34efa5bc3660e8fe56a7552f62695a2675f26cd33a88511e559d5b22158563442b1accd848f8d36393b55e246397255da67a137616646d9565518e23d768d4497b1f68de24711b667a353b4d14bada8e11ed39986db3d2728e4eb5e2631ccda573317662d6df644dcf59)
(br 208
(br 70
(k 6 10 0x4bc6492324cdb628a31472f5dd6c2b8bb47851b14a72ed8e2dc611a4894ed1c2be56c4ca35d92649d4e57d3b330c75bc93ae91b31e931f)
(br 42
(k 5 9 0x41c428faab1b66f24c870c5658ab478b9518b9429d42ed965b95a2ed1e691460850ac9)
(k 8 14 0xd3156afa4e57d695e4779b2964ed9291dbc3aa729ee1429cea1d67a6c97b4ed649ba5e8f93b0bb3796e64cbc63d1cce2474b2932f10f13b793d53c83d1d2f2731f20ed9b4c8dded261149d1d4890428517a790cfad9459ec0c56d5635ce663bec2f51e51c4eb2c50de5b92764b6240c8da6f5f47cb0cbc6991b9da5e8e99f362151d4ed2f0de9799f0a1072dda7472275d17d97d26de4bd4b1a73b18e5b9a74724e698ab4d96f4919e8f89d6cd7434e8e8fce4fa27d1f4bc9b272a3a5eb72de97b4d264dc3c94b62abe2f5a70713673a5e9bc0c6b8c73660e73c9c698c793c4eb3a508a0cf49b4c36a6c5ab14ea1d4fa1d50a5146d13233d273f8da5a93a750b93aa14b227652e5f5d10ebdabb3917b4503bcd9261d70b3d30851d8abd0a7b085a4e9d4638875b914f389)))
(br 176
(k 8 14 0x8744c9793b49893cbd1364b6410ac927e9b9d5b3790d339c5dc1d03196699ae5e1cf2f564f24dd0319e5bc1ce75196b2d74d24e4ed66261ce6b2077346db73318e10ed328adb1a6d7838bb1b6c735df633c47976d31b66bd7e2646c67c9d5f73d1c3ed1339eb233c63bece7a38979f681b4ca5a067db152633d3324ebb0a2aca064fdf6c56d8c728ccb25e519974d1463d9977d1b2519964114f216fb7513a3eccb3a8cf39d0b5964d6c4996e558d35d83a9ccc72ad962aea924d596d89b9cc5bb1c4997a8f3129f9b24994e5daac9ca9a9d7d867d646b9bc5db6c938189b13ab713aacc9dce19f2719f5f2a425b4e273d)
(k 8 13 0x1547522652db36f2869ba468e849a9e771f0c7ac9594ed26236bb918bb2e57d665b75b16e34cbb2cdb64e49cdbd1e9b9591ae364a369c4c5db6d8e5f5494e46b9b74d1cf594e8c50eb4d555495cd1c29f558f8c939db25f4752f67a32ca3b9c6db3c6d8db8ea4657266738d832c9f2f19e91c4c228e22edea7921c498cf6d8cf8191f365f636ccf899cf531ce4cd9f1b478a1c7d6f2be41eb33311262913ae8fba4aaa2f4e7acd1c678a72b532137135ecf58e14fb9a3652483d655544883dcc6b46ceb330e7b78e799b6435e66a1a56176599937d31e4e4ccabc4c9f9cf03a990740c57976fb176e7978853ece78ecf5560fa3c91235c38b3cd235c8da26cf31ca2624479a5937d06b99f33ace5451d2fa486bd1d2f6e589aead215733aca34af8cf5d87f26c8d649d53b91)))))
(br 152
(k 8 14 0x29e2c8b729cc2288693eaf428ceab50554d241428b738ab4484ea3ee9a9d1c64289328c629f45ba157a1864f8c453944bd31a146534d136539d56a29abd2dd8d13e5b8c338ca55a2fc2fca238b0c38a7c71add3a790e32f50a1a44d136539d4c51465b90428c4dbc8ea28d8a714685ba9a514eb242883fa8c48dc6b73e8e717a4996e611ce3098a948c45b9c50a10e499c529568b8c853ab904f8b71fd471f71865c7d2f2aed7898bb7d8b70a238a3c89ca46d96e2fd1a3e9871a194851b67d1ae23d7e4690a3eca467934a28fb5b97a2fd1a23cfa6111f2dcba36c9a174c271bc837b3cc921c9311e28d0a38a7d952e228caaa4cbaca91467af58a17e30a343cd353aa9)
(br 144
(br 68
(k 7 13 0x6350c55b4c27dce7f11b738a77da6c498af47a34a9a367d953aa9539e8a35c68a28c5e8cf57c1c41d5efbacb1425f4b2eda64da4e51c7dd65455e9593a849f4a28c73c9a6ad4978e7a3a8a286e79e8a1dc57d1430ee04938eb8d4f69a5f5532bf4daaae4939365649b3143922861944690e44f9c69a176611c51a9d0fb9391a3ee86ad)
(k 8 13 0x46d7a7d0b73098a850411650a50ce2ad29a5649b2dc513484ddf47517e5bd34e29d0ba26d1a28cc51848d27a35ec2855e9ad51493d6555534c52c2755a8c3315910fa590c5b094d564b2511765b984a694d2891a714e8712dd8d09b29d3e5bcf49d569e473ab2a289f0e6151d4b0af50a1c6c51d45eec22c86220e351a20f2752c3e98a851c662872730651f462a16c2c8884348afbd94da793b399853ac909717471aaa47e7b7b11f9e8ea733434f4289b1d43d89b439265356e610c649c9f3a9c53a5bcafeb453df4a3d5441e8e71d14fab9))
(br 56
(br 176
(k 8 13 0x24c34d26c2a6471873154399158a94aa45c98a890fa09e9f23457a245c8c72dd2699628cf16e9318a314fa9912645548679273d568c42bd924489f24c43a3cb7548792353a2255a4d0c23a9725495a16e1cdf4752353af50fb30d5e51c679f56638d2b39d1b5b8bb2dd5a31cc54495f6554d29a991d53ad90932dd5a30d3a2dd8a2a467b15922e464aa48a2245b82a8eb145ba9a9d2884dae49d3a85bb251a85)
(k 8 14 0xb72bea2de4752f638c4da285bd14fa28a5d2aaae947a2936f234c32aec5ba26bf9485d44aa4a68499f485bc8932165226457936853a9432534511f3a90b5d0bb5544ae457ea69b98e40ca317f13ce94753ca7d5efa53eea266d22e44c8aa2a4fa28d0b7d20e28d124c9d44a5375198e4dd29aba36ba31c63bed0341eaa38d03146af28e69cec838fba3d5e8ac50992fb395555d94839bc8aed7d4344ab47a8c54c95218b7b0f6abd7d4d16e8d2867512844a34755a49f91a3ad77222149916e510b461d346ba34f29d))
(k 8 13 0xd91e48d8db1e58a8512e428a7478875b89b0bf7aa9c81b14bd3ca3442893d291a0faab62a2455ede1fcce4989321442a3d12113ad11e4b974fab91365b8bd314a22e447a06899bcb70d73149b5996f9b3389da5e4f6d66f167470c59e863b2cab39cfb97adede365271fc378ba9b1b2b7c2883b4c4f4b9839f6b749a644cab6948e31c6fb44c4f4c54a6f651e4e5bab8e325ea6dec2e98a9ee24c6a7b5fa28cf12667a646da3c7dade6621c47a24314732ea6471af244a528d16e7d3faa46296e5f40dd36f69c8bf2dce6448c51af3317e5b96c5bb1cf29d)))))))
(br 137
(br 152
(br 86
(k 7 12 0x33c67aa428eaca1c8d9bd9e2a6a926d435e9261fc9b55b644daae3dcc0d7d438da67291ae4b8fe28f4d2d75d34b59938e74d9816bcc0e0c369ec7ba466a303715647bd7686b113652eb249cabd7e9a52c67d0c7bd1d4d27ec88f258d74a3b33615666a9d)
(br 77
(k 7 14 0x276f739ca295e2bd768d8a2e0ca2a44bd9f953191afd1e4ef324e36d8e6795b8b9ee39d171b2f7d48e713c649ec31d4254af4d3b094746d29247b11147931c799ee935f8cf2bdc68f1862bcd94cd9e314a6a8732156cf30cf62a57a15f4748da633c4d1847b9d459b6522850cf31e7e51ccf4a62e2449d922ab7b9cecb18e33dee33c7ba44d39f8a2d7dcea3)
(br 176
(k 7 10 0xe72b22168e4e6a7730fa5d6b34b1f651d9960ee64feab352665793f27f7b4d46797f27b98f762535aa8a9c9e96a91625353f19e4299747b996f4a49fd1eaa162618a167d1e96d31b632dee5d52146ca3997454cf0649ca3dd458d157a17a8f214a332da613e73cccc7b648b95ee33deaf5f)
(br 95
(k 7 15 0x49c48aac498b528b271568d31293af6a924ea3a7f3527ed3b98b527ebdaa49f9233513ed3aa8e313a4513e739e4c70f6bda6aa1a4e961534513b39919535153f46c57b5cd336c8d93e57b9ebe8f13fbd88d50e422c4fe2bcbda291b1fd3550c5eaa522f31266497a324a96288d2e43cad4ea1c4916c85c953459487f2e4619c4cca047ba44d34ea8c25d6a235295e830de4d94a552cb)
(k 8 19 0x156f318e276be5494748da68524635ebe549a6a30bb33de6314a9153acc9c94b4d0a2bca934c638e63e97d963dc8dcd4a918e67b4d4636d1b6646de0c73a066dd5c7b0db46c9e3d97b895ed5f1862a89d31cc7270aa2d49e48cd479aa46d99e8d14767b4d1e1cca3156388aa31e6a468db549a68f24e698d9549f4b932881cd4678f765aa463c9c8b99ed33bdcc518a31bc978f8b96647b60c4bd5f4a3dd1bc4af61efa528b895ed522bca3d664e19651b3caf31e6a56467d1da6516463dc4fb1d27145a3a7e93b3e9627cb122f7b0c227d03891ee24e9a3def645ccf2bf12a91eea3cd44f94767b4eaa2ac8ba7cf708b23e4eaf2ee938a3a3b3ebee3)))))
(br 72
(br 184
(k 7 11 0x3dc71cfd331ee46cab6787d718cf4e9535147dcfd3328b473f87bd14658e3679ef3f4cd375f1ae44863c7e662071f15a61ccd3a3cc4bb5d6240c65cfd3328f1b6785eb1c2256345099639ae28d7eb97bd0c1725d2ba611ee4dbc8930bacf13f679ee8fafd1228e9fed4ac9945ea674558867d1465cfd339eaa43986b5c9521ae9928d6251cb12d6aca8ea92859e2653ad3)
(br 144
(k 8 15 0x51c6b93d274abe4589606fa47df74d0e3a38fba6947a9d143de8a38d5ba394b99d6454d81a6a8a51eb251caba8e9fa674d554a3d147bd64fe2c49d46d7cac9c65367a999471ce7dd347ba66579ce50d664e2fc65bdc9d2aa61b3ebe9b191be953c494b5a463e047bae69a3de8a5f5815e4b1aa8f72c49dacd0c499ee678c733cd74e86ba74b133e9632458afcc735c6b96acf398678e3071ae7b1628f3097d1cec0d3456edecd97f755664e30cd72c4f72a655b3d2f3519e1c7553034d308cf938e628d2ed3)
(br 172
(k 8 13 0x27ad92f2e31ce34ccf6384f952d357dc7331a52b5b22bdc7272ae639c6ccad2f7136a58e67b8e7938c981a749398e678a1e445157b796c8ab08f5f99663bdca6a4ee31c6a2b3d1250cb52e4ea40c6920481d347b9d5352353b8118e684939bcc72068f678ab16727515b21bcc72e5ee16acf19ec91468d4ea845f85c94c4693a6f22cf61ce45987450d7818e654cccf75186195f277994355c7d99e297796cab671c0cf71f6be8ab71943576a621d57a2c9c718cfc38e34193b334786cc9c5eccd5ab1)
(br 180
(k 7 10 0x8f9ef793644d56a649d45695264cf44fc67d2c5f9ce6a52e9a9d2d6234559d49d9a99219f5f19e5ccd4d3d0a844691b3d69a8e899dbc8fc6d539a9452de52d7f35236d3d08ad23c4da86699cc5e4d3be9929aa5c5e69a33e3a33d919aaa762b129a69a563128ee3d7d9f8a6b4ca957e8a5f68631c30f3fb7b3d1f1562ad9e5f57e63bde6b81)
(k 8 14 0x23e5593a71d7d5754ca995f54eeb3509d38c939531ba3989918a1df6a63cc5fad4a93d66b5d127274a9c69473d6bb4d20e2f51250f7b552fa1d49d9e8cfa3b7519f5d9a8a9b3d1f2769aaa94b54c678cf99d7469d149ad547b9273dd0a84aba660de9aa3ca33ceba49d23a28e335d0728c4ba4ef39e96b4cd552fa52da74514793a8a99a375dd08f554c8ee3499d355524eb99c69e93d4cf7a4d4bd7ad7722b12be57e9652d47b18939548d684a3cd6ba2351da2829dad572875b3ed7328e3de7ea1d7e9a2de2a4bdac63735286d4b32c6d36ab81)))))
(br 80
(br 105
(k 7 13 0x67ccc4fcf46399633d0a18e4fccc6793f3d25d6447a5e5d825b1c599469d23d9e2d4d911ecf4c8b95888f4fd1c272852648f679625d863a149919e8fa388519e4cb1e6619e851ec83a3c999eb6c6388758897abc9cb5c9fa5ec75587b18e8da6454a8c5da3d9e2653f350d92c6b2b8855abc8f27e724f67f23)
(br 94
(k 7 12 0x9318f3d4ac63ae4a79468723e32e9e0826d9ea567319e1ee731f512314b1a78bb31cab2e67a56d0c4794628cc51c6862ad1a1726f11f5911e5cd1d233fd7c2ecf79ea6631c4b9841bd1e31d466d628c733caca46f7a18bb176f712ecfafa6c2ad4d28b534bcde2ecc72e68e6481b5363ba3cadacc9c8ea8a1ec79aca723dc4db3d123dcd733ef211ed733e7aa9)
(br 149
(k 7 14 0x9927aadd4c6486db5c9b5d8b52ee8a52ea6811451f43ea6d9f1b1324e66a28d62599815a4c0a8b3910b21629174d4b1a4254abe9adbd3d15f3365899abd9249cf710a93a6ad75daac9ca96b99211465ad66be2bc579f66a35caf1b651e05216284db3c51b5cacb6d7619e7b19e851e6a364a74738819ccf748daeb9)
(br 171
(k 6 13 0x14d56433ade4eeb3975ec5c8c721e0f731b6891ce36ef74f1215c9912c6b33d0f735d8aa917247e9e4867a56d0c27ab92edae35caccf51f6d87f46c8f65d7c738acdf55f6d8b927daf27)
(br 61
(k 7 13 0x4849d9a902ab156d736c518b57a8fa348b38d8a912eb14087a8fb3520435e4e6f5589b47b3c4789d23d5e2748f2adae36cd739aec13e57b6d7651c93a433d6bae46d89b21ca29f59e1454eabcb373b241f50226d1e33cf715283ccd56cb)
(br 204
(k 8 13 0x28b732674f4f4a2a9aa91b64f579beae72720e3d59e2edee605596bcd47ad0ca2b024cd072668528eb25671251d3dd296153c99e547b96a7d25ef50d740e5e2ee0e7bd6447cea62a7a39d3ab99a93926735548ab0db29d3c8917667bd4a3a6c67ab6861aeab2649d47c289324795e54b146dae44e91ec90af559664db3e4e4f1e63894d13a59d650a50d3526d9633d463cccb28cad2a47a9524cd377b1465ceb2a2b16e228ec532a9c8cf3deb33549f424cca929e55573ac9727acd431ee6a5c9ec239)
(k 8 14 0x47d2f147972738925e7ba67071ee3dca63df134f1765188520a0f3d0994395e8927a9c8b9b496f3deb251c67bdf02605595a72228c3eb2cad90cd4678e73dce63e8c75cd0c578f7658e76d88146d9f5f1ae5151bb88cfc8aa4598f541ef29c8b34f48941c8f2b6b3271b6598d72acaf6285593acf45caf1cca293bb0b5d763dcb08e79eb5d722bc851b68f6489a953612b47b9574f11f3d658b91b67baec2755a42932cf1565c976d70f79aa862ac613f9523dd36cb278bb16a5d8bb33bcc5c9c4629765989db88b919ebbb0a147aab45587d8db2c7383)))))))
(br 64
(br 88
(k 7 14 0x1b32712638c1c1fd866b90e8f2b43146c99de6274e2568e419e972a45d10667798932a4e224ccf17c36d2e5da6c5db5c4d96a870fe1c52ec3478d730c9b2a467987431869aa8654ebd4628d5a651ae49945484e257de65696735d472b0c335ebe252d7a18c31cebf27cd7938c5838c350d465655b57061678975f8f72b4e60e6cf2fd3638d7249d8624c6c92e8f28dae7b)
(br 144
(k 7 12 0x1545da3425c8f1ec8d21556c518624d5609338cd5271fcc54f8e74dae42147b558855d89b1f5469d1ee958f79fa6615779364679564e98c39ab25c9fe6a1721cd466329e7a972399fe86186f31ec61a3e4e27c73a3d8ab506d1c47f235129e93b1c53aad)
(k 8 17 0x14b55cbda375d1722e58a548f22a4834514baface57ec63653f18f4750c2a9d45c9322d23427eb99a91b75286a3e46ba28ec52a4cbdd68a18b4b5cc5ad7c28d57af97b09faf6647b55e96b9eb4a3ad64a6beabe469a26cdca6aa90c2b51b26293252d4d5ae4575aade4365524a56a2f3454d7522c9295c9452aac518b3514d62a6ba9252534eab9208c50822cf04f257cb5d0c60e7e1969695cd7236909d5a98e33db2316ae52d434ee0652d432af479386795289112d90cb449475c8cf54b14448892a5e651a768b590b9328f69594b27b3f1b213d9e33e7b451965f9af7b5494f29f630d9aaad2ae94fbaccc719ce7b8b9a3c6cc09933f9a8bb4ccf70d799e0caa9af2b22e839ee6b88f35cfe4ccd746d5ebe2ec6c98e7d172264b947947564fb791b2fb2de4d6667bd9c5d93a6c9ceabb5e4f61)))
(br 88
(br 172
(k 8 14 0x2668d1d41951a3c9134515ee32e4679ae9d2f26289f6baaa34c698de2e1cc79274de459ec67a72908c55794550dee2be9633ce70baaf93bcc448a913655a3489a28bb5c8e735ea62bc57bdccf4bdc630d3550cd34ea8c3f8af40cd93a8c52073916b8754d122ed1a40cd928e99bd51d1ebaf24e7ba0699e0cca515214cc7aad40c96a751ae79049a28e35189790a668d5e85f3ec548c336d5e49a067aa247b9ae7915e8b8de7da347a9729d3d84bd1a4bcff5f112c508d6bd0c819ce7d9af27aba3c9993639cf79a8aba197339cd955e4ead)
(br 162
(k 8 14 0xcf0bf548932a57b628c5176b3af8a9de56731467ace4e39d7160c7b0ba91af686f3152235a634eae2fcbd79849b14652f5570ded3388579ac37d9c4b926c515f5518ad73dc1c819034cebe51cc993a8636c4dd7c2e8dea3993270d938913431b66baa4ca17467bd49325e6d927030d762abe93abcf622c548e2624a922897328ba890fe629527906f4b94748d528d5e8a91ceb8ac35f1c630daf271af43aba3c698d3317525c9121efa92e6d20d32eaa493a342eb16f21067234c8917a62b02194d36cde44bda64bc9362da742194679867b186bd55c6d9075e9399daae57b4ee2187270baa3b4c51d73938b369e244d96a59aa4479668db0a64818cf468bd4d881b3c5ebdc5cb5d8a10ecf35d5233c97698abb9c67bde86a3)
(br 92
(k 8 12 0x27e99d56e24fd57b088f1b4752771a4cc8da67711aeabd86ba6113330832a5231449434e86d696c236d274fcb9cce7a18451a2469a76bbb124e3fa6a1aea318b57ae87f28ed34d6c2266ab8103d984ea155122fb43b88478ff5f28f2734ec2307619a8a3ac625ea7791ce6b967612de1fd77719e828ce64b9c4519761b4e689aac844da86699071285d37255628d71af435695d1ee4913e553299d12ead3684b974651336b9866d4c93d2ed4b1164d656699ccea2d652d2664d0c8fa5e4fcd53b69)
(br 142
(k 6 11 0xa1a524fd33bccf44fef34d17d629a6a197bc8912a69339edc408c979ed2b253576297d5acc9af897dacdb698e319f4b20ed8d4e6b690b3698d71af57afa6b61)
(k 8 14 0x1912364fd8dc3aa7612c3712c21b48daac849a88f3dc329a67352c9fa5ce223ca6ac3b9364f226c9f28c2fcf68f3a8268cf2fc63352f2b0d7c6bd0cd346835d1b8727f5354da49a939c88d72c86995d0711f5fb08679642c9e4da49cdb11ebf0a3328af3da56cf34d1a574bcc6c47b8c7bca423d35c3a73613a855d555d2aa9cae37d20e36cc3479944d672c3d848b9ef294493548c2b66af756c8f90e51d3651cbf12ecf61c6c9ca3e61cabdc539aab8c8f9437b98558469dc6732920e0449d7111bbcae381a695b4a54d362c6875226437917b90dc67a49d8122f2128e8da66c0a438305fd1e4e8d94790927998cfa59ec3c95251f020df5f90af436e4e2a4b3afd5ec239c999333fd7c8faa4999079fcd48bb063daaf43b48cf5c4bc92f81a365c5699fa67831276797e7b11e5eec2b8af45f947a1d5ebaf5)))))
(br 144
(br 92
(k 8 13 0xf328c8f176838e73d8649b6af136970c2ab24e9f47981186311267151a247994612e391af353d8891a6448ea8f1a6448d33a9ec421ec933090711e499a4a588f4f9d4e29d18a3151e1fc9d1b64997a89146c51883aa3cc228c51d156117f35389f44fd711c76926755156b8ad33d09d10d658a04fbb8e66db153645ca7a2f3d1864d9561fd2f4d26639e8f599398553ca7d655515bbe953bcae2b4cf6868511e9a8bfa189b4d46dd0e7a49c61cd53aad)
(k 8 14 0x23d5911e1264d9391cd46715e9f45653662a142890a38ab430cd226a51b0c9338a747384993ebb07d4790ab313e39c9f61a8d3a0faa35e8e718647a7461a8c4ea7d6a4f49d569e4428313d51e7d88f1bc93558ab1a6c31767da6c871c67d4f834d1f471bc93579474d54d1b653702550857188563897398391464f944ab590cb5595e4f9474513621556214e32ac8f4f9467d6282aa4c184fe314a633a5c24cc5658f69b0933e8f7288ea8f0cf21c73289593aa8d6a0a31ca6a1bd1af52b221db65796a1ed865f9a46198a2be6a7d4e87da34838411a5593d49e3dcf53dcd4b094d349ea23eb3271eeacd0d5a8902cb150a3ec4baac4790731c34a3d36af08547a7ca1a8aa3448d0b52691f41051262d644498b4546830e9a469369aea4479474508f34d64579f53ac9))
(br 176
(k 8 13 0x49a24791362ad122cd1ac911e3dc8f24d0a3dcb33eae424cb93a89b145123cad44d97a1bd5634d6626cafc7469bd56a34cf75ca644c89b34c73cd5721a6b99e8bb3ca74678649f4679ef1b3d867d14d92d47f7986b9e459a34678bf469f5964f443974c90b640cf6698dbaba351e083453d494c7532a913e2e4ca4fcf55147d5e8f73d9459588d264ad067966993ea749da068da7eb99a85ebd47d89932696b9d144c8994e9f42eee63dcc253553d8ae64e274d91722e666a2e0c33cfb2b2667aaea3668abd1f66d93d51d45938e346d5ebe0d7498bf3db6c9f1358e8afa28bf3eb3c4e966990cfb5929a3926bd0cfbc8cf6ca7ac95487d28ea3063b655e0a2bd518cf59a64166cfb58679f4f54768e6daa44cae45168e25e9927cc33787d6da75a671)
(k 8 13 0xb31947b20ebd2d2ca9571e459a663a4f44c9849e93d9fda572116990f2a30f73db06ab8615edec3ce268ac526646caacfc62d175e184a29e57a515555a6af5f0abd153a264a35e95a1f59212f451ae7bd749e8644d93a611ee62a7b695cd0c51932272991e57a264c35c86b986679bcdb2734748d3ad320e4fd1bb492913b394fc9ca365bab8329733f4e467c6cfe315294f546277951f4b91af1d9986ba7c8193baa8c5b9b3c38d5e5f947679aebd3268aa9))))))))
(br 139
(br 147
(br 173
(k 7 12 0x5357525b5d25e4767a3ecc09eae327b03af93d27f75c393d4ec5f98747b98c3a5d845ccbb27ab77d95f2dcd761847ac37d2a69edcdc7211c61c721bea96484a3afca2bdd4bb08a5d1ebaa6de430cbb2c5f64c44b10e81818d940cafcb5c6284911c721186a99c6d9286c742943106fb1b29da5ae35689ebec9897a96b8d6f59)
(br 163
(k 7 11 0xa5b4c9ea9658b0cac95f11e69d99391f759ce8acadc4ad6ebf33f0e2368f2a6b72668ae30c5439865c8b14d8bb34cc34b99d2b3450fb619767f5395ef3136718e35dbdc172992dda64ad762ecbd2972d4ed86d7)
(br 158
(k 7 12 0x2bf751a6b3aaf7d3525895f50ce4b589dd5d5f9095f684c5dacc92dd62485431a6a735d4379322a5aae2075f31f4ba28bb40cf31769db8dea59d2b276d75cd8440eae18ea17a97d2fa63a04c9488bb1bc40d57bea04c92dd7341172cca8a2bca9489792065cedec3aaf99a0869aac9d2e4c719e7da3cf32b4b7508e3514b09e6a19c630ce37da3c71ab4b9add6359)
(k 8 13 0x282aea0447b24afaa697adca790a50d5a2ed6e50cfb47d6430e4230eb223d624845d98669d9d4e206a7a792154d3b6ba5630eb72c32f283212be9891e57d3b4b98e2756f59718719af2f4859f6f28230cbba5961588fb484b153847ac469d2dae2e6b1a19035f9036789116eb093b33eb3211922be8f2b6b25bac42e6ab479432ad6e5055abf71de47199e18b4f2fd2b50c5d921b0976fa286bb2fed638cb92eccf0914795abf408e31c6851e65d9c68f176adac8509765ea56871429b2e495abd6ef7))))
(br 161
(br 107
(k 6 10 0x4f4c3276bb34c6995b32d77451215d92163ce42dccb31cadaecd390a734b17e8f94b2c6b6644b99ec0c2c6528f8c3ad85fdc48195a5bac67b3f)
(br 97
(k 7 14 0x2b4971c6679a673ac4719a61f673b1d0a0feaa9f673d5cc734d2e27d4f47ccf5dc8423f8156642a0a6246d3158ce453e424e4d35fa7a2dce755cd32ed63452aab9a3ebcab62e47adc67a56c5bc6c9734d7e24cc948c6cadd633f24258a824a5f625de74b)
(k 8 17 0xe30cb4bd5d4b1cebb175719cf1b15b5fa965c6ae284589545b99e735d93d63d145f862d6e6798e8f27c5fa5dc63ccfb49931658bf58c508e3589cd773f0b1bcab69ec0ca69455c4fb1d14b67879de44e9c57e63991564a2dc63a46ca2a425893f2b2b16cde440dc667d6d4728af798a449e8c92f4cf5885dac541484e22c5422c4acc85124845de0d2951c9f9ce81d6c49a065cd96f79893d2fd4b206b18e91b3dcbf2429f27b4f9da6c4d9c64f4e355903136971ec276068f27e8da0655ab57e2c48924c7b126ad23c4fb149eb257613faba36e33dd6e46c8509771a6cfb2ed8e2fcb8a8290cf5a6b9)))
(br 105
(k 8 15 0x4744c89d5bae44ca6c6ba6220e632ec79ac84cd153f1ae871e69635d614c65e4aca129d622dc4d96359262555732f718839634b1232f67dbc5090735cc3a597e35e424ed371af4558907679214ec5fcc44cc75c7790275e665a6e6214eb11f458a6c918e8264b153e0e9d5784ebcd861f76752cbf48430a961fc5d2254f4b9455dac572132b14dc4cb1c4cae452d2b6c89957a769d6bd1c4ad31a297e35e5e4fc7d899605af41a586bcfc6bce4364996bd1563291719f939a5aae40c548b75ed84910f2388f624de61e4a9dc4a5aaf614c8af5bac455e972109dbea3a5ea868a48448696d71715cd9c48a3a48572a1a78969612868a9932e761737115355cf62e5e65bac45caae2c6722be5a1b4b7a2a845c976abd06b33d)
(br 175
(br 70
(k 6 10 0xb12844b9427d0bba28da63a6c911c647d7e4fcb3943455057652d8ef528a2fd1f08fa2d1de6819ce3cdeeaf18e659452c347798c71231b515c67391b7bcc4a9852d77454fe4647e06d7)
(br 77
(k 7 14 0x12ec352c5bcfcaf15e56606c517ea68ea9d2c250a4254cb15ea8295aec5da7ea713f4e94e28a8d8a19fbccc1c0d765154b28b0362d6c3d4af28b3f1962fe82538c35eaede64fdf6177236bd1c638a2a05ce1634b6bca42ed7a96a062828f3167a31d03acb8c5e98a5094540d4b48d5e29c7d17365a863a3cce348e62f7)
(k 8 13 0xe32fc4b91e50aec5f9ce718c748cc44f58e5f8c95dae4559765fc747da0623d76af0af4fcbb798814f5597195928b3d28aacc8457ac5f647c7dcf606c3186285762e4bb7da4695b5c718ab3e8f71ee90aeca2b1d7248c9c89da2bcd035794b10afb162f32b2e309958c0d8654d4b177234ac3cc0daec50b113a53e96c3474b92bde648457d148ece44e9634b7d93931c4ec6c5dcfca7a562757e2ed624c6b2977192317645d2dae1427d2e4af7badc4fd7e25d9613e7117ab1285761967d0f75fa463a2ed3f25d1d11b5f99691988bf1075da7cab1c6b75c8a2cbcb112fa2bed03196f75794b4ac5dc8c5d8d94f93258c0daea9)))
(br 91
(br 98
(k 6 11 0x3cc79ce53f1ef4b1027d2b6ac962799ee2f4a18ea6c40847aee969fb5c4e8cb3cd2b48d4258abc2be8a1c74f8d8e346e7e53e42b907b46d2e26d7652de62ff457d9aec3)
(k 8 14 0x187210f54e9164e4f33fafc6c98667ac432cfb10695986d745d2c988c3a28c39c8b18d8a2ac521b18a7a46d7474c3a5aeca98cb2567dd4cc3282f3a5ac6af186a5ab29eb1cad97e58a5e60cad9567f296bb2bde631e0e6bcfc32c58a6c509f63a31d724ad5ef713d5e996638b111f474f58636458d1ca0ac6af16223e8a2be72bb1629ecfc4fd96958bba797f4b798d92fc8e976cb31e0e2deb11ea5cafc23d865c8bf53e375728a90a3a4c5364f586bb31c6c8c32ed6246d755f98b9ecfdc628463ae465a971d196af7b95348c91abc54d774b2973f6bdec4fd45b8895c6c6c93d38d146bcfec2156d928b7925e9d1723de8b3d508d73d4b9187591ae5c88d5797935d8745588a12bc7db5c5a95a1b53ac3908f729f1b1623dde68dcb42bde68dd54adbec7ba369c8bfa2c8e6389))
(br 84
(k 8 13 0x15932464972ab1924751e41c9b29de62e5c67baec53d1e0af5dd6d2947ca5aea57d1de623caf7bafc2fd024a52f9889f48a3a40cbf3dd5e2bc794db2c17b4b2fef24bcb1ad9452834b4fe7a8fa8ed723a5c9221e54228bb1588cf1ae33d5535e8ab119ea11ee47596679ae91b885ad2c32e771b1ae5ccfc2773db48bf33c6bcf696aad16c24b448abcb0922d7c891f38c94891afcd7bd8cfc69fc67af258a4467ad448d6297d1663890fa32d291ee81a3c9d578fb1962fe63450bf579fcb54d88f11e28672d915e8188f32c99c4903bdd1491a567d9fdae40ce335d72c5)
(br 77
(k 8 14 0x11f454b52152d3f0c312ebb90891aecc7acb8c9f88f35c57bcd763ccd75392171d1c579c65d931639311ec2be628f5f93b2bd3165bdc5d8f638ccb4790738c4868aaca3a8fbc8bd47545565f61ef611e7211f741b38cb31d420735d95eb111e9d6bcf4658972fe7e5045eac68a9c9233ee97291ee1628f27471aec47abe8a15e8f2644f47b81e3481e7cfe1c6f72fd3d1e4a9d2d8e2e5312856a1c68523c6bb2e424fcbf52d3d4c47d8f32114547932b109ed84b11ef31a29313f98e3ee428128a6396a2f4323dd3d9c8f246cfb90a871227b6b3246f11e4592eb10722154e4ecf6959594af0258a047b93246d03411ae7b8afad9459ea845f9ae7bcc47193b65c86f613fb0a044bac4aca844ff063d8cb53cc49d8cbacc874ac5)
(k 8 13 0x2ac71132811e7311e6a12c42fd4e559f446889235964850a9b8b194923638892153a52d3f1774532c65c8c39d630347abc4993ab8945296ace05022fd599891b1cf4b2569e97f7ba089fb8cfb908a712e48e068f12e9958b0c4e956102a1658a11e48142853c0d234790331d32d709ea86e23dd4b28b3db093f1c745a0a62589614c447a63990c88f27bb1188991c4b14c4922646bd9d5912eb109f409424ae8258d2f025ec7193d559868523e42b9))))))))
(br 131
(br 147
(br 160
(k 7 11 0x5145ba96aca1c679a721236bf0875b86b1a6874bc69afd9f6f25e485594792f5658a36d591b321bc9594bedee317e2c8d92fcfa2fd1e3646cabd8a2bcdb1b655adcbb508db6b85db2f4528b6128ab95becef713bb58db2febe3cece206dbab8b5b6ea71f31a90903ab86397a5da84997a99f18e90a5c90a04ad2a5725ac63e1471b1b791a77548881e66b33d)
(br 176
(k 8 15 0x5346ccbcc0b1f5929a20557ace445ad5ba795bab95b8e8add2471d3e5e27af5604c0ae69a364c1b8c97d6ea62677b4acbad6eb37d16e9dab24d48195e6cd3481d65531e73b628db17e710bf9d9b2aba045e9f6694ade058ab12b321bc8d354d1e33cdb484add649a95240eb33d3dd43371ee6b97e56c50a1d9e3dcd717655b3cada5683c196b206a49b35b6996f27a7b85bd3559b7a6c7d1eeb979aa62f45658a47a1cbf9767dae4c1ab27d71d7c7992f302b75f499daf0a1c72f1c73b25f533e8adbd49fa3b811af3b55d524f4f75f9812673b55eb34b17e719570faa2cbc64cecadd4c6ca8aab95b3dd4254cf390d655e56d337a97928b6f25e4d53bbc8cf62d6c67bdd0e4bc5bbdc34cb762d6c5dad69dccd7373)
(br 144
(k 7 10 0x2fcb95e479dd52f2e69c879dbc71d6e8b5308f30b952aeb9516fa2ac366fb95247222471253d5bc0d349b8e3c7945c08e3b9867a6c71a1db256c7baf469dcc69b65424dca5e058f25eb59e6a9dcd5e36eaf59)
(k 8 16 0x13512d55db6a597f4d2e7451ee2adc6b79454eeb75926a19296e5cbb23c6da7a3136479a493d9c89ece47916ed9ac8255d4a6a769ad25392de6c8b726edbadd67024fd3d1b3491ef391b6558cf2aede63aa759c8a8468535c08cf54f2234cc8aeac0cd4c9a48c717e63e44638877188714ebf67e06b2911221c72d11f2d4d9afab6abe069a4ee7a55cadd3553a28e34d4b7b2446adcbeb0a57ca9e3545b796f34d8d5157e96e84476de696a7911b65cce39aa7781a48ab615751c6bae04adaa7459c8fb2be968bb4de8b792666caaea2df4189536ca5a59e8b951793ed0e24593752a65eaea968fe4dd2da29379993718ae3ab841654a5a8a4ede4a16ce84718e355e7296e441e779a2848b3ede4dc69d15b224545718cf34d6f4dc6ddf4e3ade06b2b1))))
(br 92
(br 154
(k 6 10 0x46d331699ea3e8d8d399a846b9c6a3e049d93b8d95b0bfada8f3b53e7e4fc9dcf4a7cbc9dac667610bbaba7e8dd046d95bb495bb09ae5d69e4bca5cceb321)
(br 84
(k 7 11 0xacb14a28c24ea84910db628c23e90a4ce7a126890dba6a8ac51c66dcf4e235c69cf5237117a36d3a174fa21c35d265b86f4f97462af4e236c712147d508d71d55d9c66bb14819c73d40d84a2a365b8c551d3d69861236c52745dcf6bf41)
(br 91
(k 7 12 0x47c71d0469d1c71a3e7334ea79ee34ca7a74c717e7b9211091e8b308a346ce334ce76f1ae53cc228f5962890dbe7a53d3a850c22bdee28a90dcca7a8f8147d8a5647b9e6a110eafc8490d353a39c9d2bcd322d634b13a7b8f734e8e215494b5c68fa5c99b021f4a29c6e2516c35d)
(k 8 16 0x4fd232473d2371f1aef725635e474723a3eb8c97af214fd8da5625748faf34dc08a3d8c81c74cd86727e931f6d2c0cec684ba1763a4bd475e8552769b4529ab793bc4abf4fb093b19b9da9f5d12f3d27f4d1323e96345145d8b023113d514e258da6e253ca38e3a6d164227f3b0997194b59d21ada8f452363dd6f51e8b5fa09035144928a999814086d58a8369266a394b51f4a4cef6afc86b2c512148e8a48d2fa792bac89d2ac97ac5762df2f27f5348dc6154b4a9696a7f89256514bb9789155a5c2f6e2b0d767a24cab176b1998c514671af4309225e9455654f79a4c5150eb194524e9edb29e53d532752e28576b1a3b4c7b93369891af94514733193477d8db1775f162d3508911b65dd7c4eb4d1e40c508c79da3a5ac6f51e9e6710e738e78e8e7a7dbc22481a28e7a5a6639e43591b690a4d8a9b))))
(br 107
(br 78
(k 7 14 0x4993646952bb0e23087137916bf2569fadcc71022dd422acd3909a4be8bba68ab48d6e534b1adca9c485bd34992ada62c56128e9de04a3c86f648ca3a354dafd145086d58903408f22fcc705aafade8a2dc4797e5bac481a05410c8a1484d21566396ea119e5f95f5bac428e8a2ee0699a05212985baad0334cde2568145d642dce22dca9a08b740899add4234cab909f45f98e91)
(k 8 14 0x1231a72119f3323e99cfc5d871505521375f17ea912697b4c51add624cd23146b72464f5538927ad316e36d625ddeca58bb91d7ce74520619ea12a57640d7e4cd6e152958c57bd5d212773f4cd622fc6796f3317f3fa99812c440d525db12c529a28f12b71522ed6f7b0a35f96e58d775fa2a04489f6818b734e6652d2f4fc5dccec22eca5b4c5d98b2317733a286ca4cb120651b14cfa9a3c578a12b5b61b6c54d5264f849abcad4cb1c1473b26b2b272c5a8b237b923146cf14640aec90aba28d524c902c5276a9a4669ac6b63149fe0cc1a8c90d4ca2c8ca2b4e7a2445dc842058af70ea40a8c9aac666ab))
(br 87
(br 162
(k 8 13 0x21c30a4289156a11c621e82a906f55dc6b109e658e3999f627656b7296919c667af24ad23ad9712c6662a6aced4b8e7e7a24cbb12346a9a9d136e3a387193f99a7b2f2669fd4cce8cf4e890d4dc747cbb4c698bd156d311ac5589471ee699529117e5498ab1c093317a711c67ba44358e755d8a5f9a6b1b88e709d9da5f6b1a6b714359b08a5b8d594bca3a974d54e437b0dea3a464bc97cfc50c8c4c8cf4ed1da60cf44c84449c451d1aa12b64f5561c5c647ac58a0a228d1aa113a9906d20da6b15b89edc43898ab10e351e5e51e96ac8d39ed855389)
(k 8 13 0xde9d2f448a4c99aac4ea64588992ada69b13d509624de5a2649d9c8bb9fadc3ccbf479564eaa49ea6e2ecbf479332ecb155899b3cbb2fd3a4cd8f350e326e58947b0bde964d6ae51c6995663a8491a8e2de6eb19c847a8471a4469ac67f1d33e2edb2b9a8e3dd3d56ca9c7d232b7472a73fc493f16f2f1635916290d4c21dc64ed1ef627e87266a0922f71c655697211c669ac66b4f13a4cc9d31d4224d62a092331cab27458b153616291b8d37126ab275521ee9b87d38d8428d5663a84719765fac66b3b))
(br 142
(k 8 15 0xa3c6d4b27a684b8ed56150ce45096247ee33f16a448b74c8c52aca296a8f54847aa428d5371388cf34c35a3ea71c6892bebf1c68f91b49b145496e8f588d333c5a95337196698cb5b9cc678856d96e28cb569a3c9fa7a7baad4227ea2b149917ea90f762d84799965ba845fac502870f223cf754899276a95c4e22f3695642d5eea39c761408d323e7316e81146ab1eec7509f49e9ee23e962dca95649328b7916e35d9c8197a49b14fb1ea33d7a8f588d333ca59ee9fcdc699ccc70cf5e893698f68f10a54aad423245b9f62f51eb11637119e33cd3478e6a1388b0b145d947b0aa45b98e99176a117eb140a6c6069a9e8d3a28a72d416a8aa119e2fda6b12f269a8a9ae06d22c4508e7bda6c8dcd45093f58b4e920c77bd2d5715258d16b22d467af69b34ca2aa6e291)
(br 77
(k 8 13 0x1a73f16f6f13e4ad775b27e31d3e2fd3f27cd64fece2ed1e2ed433d1a62bebb95b3c8d92e4d4bda468f275762ec67af5a7470a1698cb31e6b3313d516e2514a1c089eda54bb08f354c489eea38911b2bd1ad54519c624463d05617b8a3a39f4569764897a95a84fbaf8bd1933f1434f1c66f17a2c5ee5867aa3afc5d98ec5b3a2c6aab38913e8bb50a7ef6514a98bfc0a043d8c75ea56a10a317ea7a28a728eb2b127238e7e14671cfd1bafd058a5a430aacb0a8467ac4488abc19c6a3e066b3b)
(k 8 16 0x17914e91cf448d775b1ce63c7d4710316250aeeb68f8f3a3a342456a31c91aec99aad420c2b52ad3223cc72fc34aed3ad32c25697d4e99246c31e429794643b645d8d9478e661159288d2ca8c746a7463b5a1857a4293b3d5094119e8f9849d27e50cf53227ed91853d27e9d408cf52c4793abb58adc2fd22236c72dc498d211eab156c73a8a31cd1abb50855a8455b1c48afc6793240add3a33c488737918e9d56881b3c6d99ebb19e90afd63351336992228bb114dd8da559588bb2b347c0858d1c5dcf6e25345b93b5dd6c54e7f3d0d3438fb474cec2a9)))))))
(br 129
(br 143
(k 8 14 0x9ea86f515e7d29eb92a71d16a4dcc94e8611e69d5c935938619ae793244f93fb9a9e71ae58a4dc91b149d5d5791735518b4d54cc4aa8d7a6ad22eb5d24e62d355598a044b8974dd3e2fccf39935177274389d2b4cf12ea761856d4d376b8f338c939c625ea68f4dc5fa755e35c2fed29895f53f03351ae98b149aaa7272e3435cac421caf102d7a98d79b8c935d3a1ae771334f1b62eee33d5ca84a79ae46973554c8aaa9ede45f51bc0d246bda66a2fcaecf467cc433e6a64d264e54d272e4d7a18b11e7810b99edc4605274d69aaacc552912ea605ea5d5396b84ed5d39a78b90db5cd3cd713a6bcd55225a7f2345cd3c9bb5ebe157a7ae467aa6d7a183fabeb389927eaedb18630d733d13e13adb27cc356afe4f41)
(br 145
(k 7 12 0x61cd461936c51b6315665dbdc47873cf65e23cbb7babc5649bde546568b9145afa6a91136a30e657a3cad7b97b08f2b5625157a2e53ef72f623caf62cdeb623ca315ab1166915067abf07b946be2ed0e4c847d5cb8d3ca789d3dd33b8d7e8a31457d765c58b5b30aa795b330d3b8a833d5c95928cf72669d145566be9a9a6b126258b166e4fcbdcccbcab2488bd5093f28491b8a833d15fa7d6ea6d7)
(br 141
(k 7 11 0xbf10ecf28a9a89b9d8bfaf927a08abafc9aa3d5fc18bf3145fa6c599365cd7f1af7146539436795f187271973f263375f843926bf27ecf7197f24e49afc8ed7def791c608f6c98b375f8bf26b312873b7394f14f5fcedee2fc2fe4e8729268493d26625a63a9127e65a9ec367dbc24ec324d7e2eca197f1d0bfafa87450915fc9dce3dc9a8bf93a1c3263a93a4493b0d9f5b)
(br 64
(k 6 8 0x26d56cb2ec618c52edeea72c26489b5d93d29d86e71769e99621c7bc9d1e2a546bf2624f9423155225ca35895f2157231532d7)
(k 8 15 0x32c2ac935ca14b597d37a6a49a64678c597a3c4496b54ce63ddc63dc7ba6464a15724f47bccc62cbd1e22437a64678d747aa43de7a3de8ab9b89c43c85f9e56a64821ea68f19eab548f75ccc44d9562fd72172f728b3f4bd4635ca29725d1ae6f3033525e7ba4d320cf9aabed718630ed64cc7918a7da248dac8ab37857b0e6b27126ab94e54ca79a8abaf95393cfc67cbc9394b6bd0d1eb11960af7bb2c6c8f7b0a14991eea35593d1765319e770bb6b94ef5156af1ce9b196874789ea8a6118a6b9ef691aea95ca84588f719f712c4e61969971832d9e5f9cce3a9857dee5fb2c7b192851ee49a6450a8d562fc97dc5315c867986b11ee3dc976b1625c9523032725d645e69255eb2b4cd46589b7b9ce5f9bd1e91)))))
(k 7 11 0x23f4b4849ca3e4c652a328e988479fd5b93ac44293549d5a4c54351aec61b2c909624fd46ab14698a3a2e4c38f861ac64ea723a8f8a9d7d3f47ca3b39412ae420993250f4711e23eb6a2b0e96c707f9ba4e14b63d1c51cdc2fc9ebe49d212c51e1fcb91462b662276c6c349e3eb7)))))))),
    (br 88
(br 76
(br 102
(k 7 14 0x47a4efb1a74f4cc2eada30d334beae959270ab6b9ef573b85d0d3948e6890f69b2da3d923aba3d5e5143b93656d84899d93311f6d55e3e35c8fabcf749c4c4992f6b8e7938fb8e8b724e470523e368fb47d4641e8a226e74ec9347e671b23e1bf421261d314ad2362e907221bc479568de44b21cc61a668f46c799ae56a74e21bcb5a36479743ed5f2324d1317)
(br 142
(k 7 11 0x38cb30ded30cf34e9e7d8e32de2e870a7699665b889d3d3345d9e9b29e8f8a16988f47d7aaf0a13ed33899038b8d344d7a678d3598fb5bb5c33e064de0a40c47b5caf89943605611747da3eb72868fa4e2ec3)
(k 8 15 0x8d89dac89a374f45c236cf89a4ed32268b9a65bb5c28c959cc87898879391f45daec525635caf9391338e3e22cd92c6a38d84aabe4651c6cade2ec322626caf35c9b88f89a36c30d78992e8e18a61c4d1b6d91b2ca6b92d93c5d6e34cbd35c28e262de2e8db0e4646c6795f270e76292f2376b2374f26f1767c4c39e3638e262de2ec320db47396a618cfa78892aee73de5241c69b5caf30e664d473b14bd17a51dae57b4e5e33cb9d9495a02c3a6e5ad2f51ee78526a537625952f80db494a5ea3cf497d845be9e26e670793847966cf2268719e33e4e9b28e939cec38d8439665bb4c89b146b87157af4af95ec3918870a16996e67a6c4996e34e6648e4e31606d717a2859e3cd6eaf137a3a465bb0e2f45)))
(br 90
(k 8 14 0x4b8a94fbcc338f7070bd679768f12e73a8c2fde639cfb518c54785dbcc79a3c7dade4e44d4f28f1710769bee3a870fb1cf137991d24e5d22e93933a2a3a671c67b838ab262bf478db4cce7518bb22f275ba6c818c526d27898bf4786783db3cd344c4d465b9174d4339048993593db4338e69b91e55c743991e508a323d124ed160eaf19e26e67a2f03226e7478b5974175338ba275911345edaaca8b477991308f89b3d1f51927475311f70111e718f247d3b175bb0c20db613f1714307699132dc8f22e5b91f1b1e69da2f075f82c9d41fd0379a2586a5)
(br 174
(k 8 15 0x1ee9da954514526337518c34dd5b0315e35e6e16ecd4c6031f15e2eccd99855b14bb1ae6694a38c71b3cde51df73311e678af73a3ec322d460e7629475ea2ca394ac3798fb17e66a2c6b87f93b0c4da761cec3ac94a4ed5766ccd5b1320635d767d87ba66c924c61a4e49a4649e8f6d05fb25233a89b3c93b590c35e8f24e91b450e29998a24d1ecd17626ca761871aec73a6d7ea57995f0b65ecfe99a6c94a8e3ec6bdecfe6c8e7aba672715717f23a9a6f4356869c8d434ccf70bb52936e30e35d91628536f324e274fe5b559b48e31429dabbed6f1729e8f947b694f56d1f9891f5290144c61cc493a94fe26d13101b6a7689b345bcc47b96ea55188bb0cc4c4ca7a96d239c44dce44deecd16ea59989398713103d0ac2b8cdc61a2731186479465bc068b1b)
(br 48
(br 91
(k 7 15 0x62a1ca526c7d94a30e462963634c1de4e9bbcce33de3b052da3f8971fc4d9bc62a2e9e26ca553a67071b22a869926c32bcd726e3a24cafa287752852c7caf2084a926c335ca511eaf2c847abc8ea4ec23651f0e63f9b2abcb4515ae61936931f63ed3aaf988870da731ae8f133988d7a2a754317)
(k 8 12 0x28a2fd4a91a3b05062abd1625ca3abd87130bf2755e2fd0e15e4ed1d864fc4e8bb4748cc917e934d8bb4a4e32754b171174cd361364b9744bb2547618972fd4a12ec33ec89ccc3dd37171034d94aa73dc6c2ad8a5d84d93b339bc398ce24de68ba7841082579af6d28e649271d19e55e7ab28e3a3d14649455fa962e22e9b2bca553867abc9ab5c35d76a599c1c9188fb0c8b89a06176c914ea3b0cc5126bf8b8fb2ae35ca599c4c5d9ae52c5e5e33c64bec5f9ae51ccfb08c95088d2cc5ca719f338393314e870952aa7e37b0cb6907a29078e89398a6c61a96368f))
(br 34
(br 139
(k 7 13 0x57b4ce333c49b5c33e8a6694a711a67189b5d8a72958612e57a6cc5284a73389b2bc4db0ce20e34bb0caf14aa72ebcca7956539c625d8624e8fabd5f4cd762ac5799abb97881926c314ecd296362ace32eccf24299b5e0e8f0d71af592957626d9e26c9d619652949d1c59aad1b2295c626c791368fa34e655cc528ab689eab9c48d9e68d4789319b2d328678936b9dc9b2b46ba853ab7)
(br 153
(k 7 12 0x2268ddc53d2275518634cad89a37650e244e6a44d4924f9133b6923771a688fc6c56c4c93c1eca23c56c1d019eb34818af2cb278386ba5ea323c6bab627591473dd4633d4334d2783883b34c38d85ec1e474520281913b88cd46d03af907799075167635e52a5)
(k 8 12 0x13b2368f16d678a51b47166ab483adc4791f28d5e80a061eecd2be0a1368288fabe26f323e3ce4f070b35e99aad0db34e0e82ade9e8b1765691e48d274ee0e275051c638c1ca319a8f5784fcbb89a42a325244d9aad24e48d215da3dae48c90c9c47a3f01414bd90e4d94b1b5bbec23e9e2b5f619e9b334a58d9010e76694b0727698c1642146cd2948f4a5378fa9c3144eb3e262244db3e368f93723e679af1328e40d9e28d4f1b478fb29d2109d6792757c4ca3c7de647c4ad4f8fa6e9387780c6d055b8bb24ca30a28b2626529a36a7426ca58d96e6b99e7101ca571340d4645a255ac3)))
(br 216
(br 162
(k 7 11 0x44d27202e70f382cdc8d92b28652c1f0ea716e46d3d83873c1cb712b89a36f345847c1d4f4f24644d07b9901828cf8d91327691c1c7394b1b378f32468dc1d1653ccc718e71a6932bf591c72327aa58390729636315431239ea6e3711e8b29de61aea11ae69a4679abd575bc5c4dd1e45d6e2571715ea1c4de639c73cdd46c3)
(br 82
(k 7 13 0x2dcd320e6b9a612783cf51f668e764847c1d0546d6efb226698bb34df6334c934e9e8b0d390a3e33636a719a4dd4fbe91338e3a20f615a5499a91316f07b28d320ecd9eccc9192147e0228cf3898a38192747cadb9e36c326eb49572849bda5592867ba67612d3851b36d8e899abf4327689d4c99d645bd5eca22654d3723ce32758666bccad2ae50ade7a41ca9cf65b17)
(br 102
(k 8 14 0x24696cf473d6c73a4e8ed445dc7ca715e8fa434f24e8f89aa2ca7cf97db995b3304ebee3e83c0415e8f11ea32b5f639c49d2b79a0f4f458cf94db9a8c4da6aad998cf28c2ebcd87131e6898fb44c7dd4c89d349bd4479d3d5ea49264cc47c9dce2b6770511f3691f908e722cc323e73a9d464ec9da936599c6c23f69565858e9294cc99a529bc7e9a4dc89a775315757566ca5965a564abc74b6862b2d367b17)
(br 142
(k 7 11 0xf72764796e36d1b226f32dd174f1b247cafa78e35ad4f8188f5ac6bd3e0aa723649caf629761c68726caf64847aecb76bbec44d03578a32ddaf331568d87da4de625d1b1ae5d1ae933251e3ed1f1a6d71f69b91eaf25a99a6d6f17059586b250d378d93f4dd1f5193723e3ed1f38c5d6ec3)
(k 8 13 0x1272af7d10720e6fa798535d3b44df62de2e236590934ee02a49e47530a8961d3441e9e405f65258735093c6d077da2f2d10789a3615f130af89a6a9dd3d163250146c6bc4df611ba6a6b13147016191f2dc6197a3acf52d8b87d9872322629cc36d92118701187175b88b9c4a1525934d09fc5d6e44db644d172268db0e476522e5e91f46ecb2d16db457a765a4999b22e97b3d0fbc8873a867b4d898bd1d52d0a19ed362e63d571427dc4d232266b89d57c5c135812c96d4f5434d226919372856d26f618bd948b923c8cb45b59)))))
(br 86
(k 6 8 0x2fce21cc836518620cd430c89b292796e0439c8ba4ce21c53544b34918bf5846c8fe6797e71b2a5b31)
(k 8 15 0xa666ccc8999266bec3792664c5c6ba9c254a7618cf438cf4d99a0ca388555152a4eb0c8719e73a6c7db351f1b0e234e3aa28db6689b3351638cc919ac788eb4ce3a3993974bc35e8a35e3a938b838db43899255d771d0bb478e2cd7d8af3354e13abb176cd99c1c2be2641ca6aae9597b13a78cd27c91a2682abdf64c4838cf45a6e6632e4988f1b9f645abc5f9928711e69b345f947cb8d37d9234ccfb14d269b8b8731129b5385fa5c8b921a2a54be8cd5168e45d928928e64a7586f31363ec7bc74a294598c8466c6e0a4752729c3f8d3378954594f4f28b338390746c6ba8a9505a9d266a11ae8d808d330c47bcc275aed947d2d1aea111f4a93a364f3468ac8f8da3f91d90ad223eaefb0cda28e32848d8e88f2344d9ae9d98a4ca99c669cbe2eb7))))))))
(br 80
(br 78
(br 100
(k 6 9 0x41d2347c6d91b41c83add0f271179d8f320e8736e4e1e71798a6c47c7da788f97a360fb338389b51c4c0ff5d24f3d2834d83847b3cbb2ac3da9e3621d1f1c7072365d98efb39d6e1b54709)
(br 91
(k 8 14 0x29afb3dc7dc7c4d5ea4dc6c698fba29231a7350de8d7a93348d1f6b89b35c7da9b811f66794d579366bd149994f5919ef5181a2aca21cd79a9f64f071f66ba363ecd79188399e5da6c8735e4f051e633cbb3dcfba2a622566998e8793891a66bb266ab2429ea66d36b86399f3111a7b98e67c9c91a5699b5d371708547dae48d36146679ae639e4639850e41cd73e93d2ecc51b631cc75f236cf20eab2468da1c4a9af17534d245c47daebb236cf1073e8a343b1ca222f474cc43c7d1b09)
(k 8 16 0x35c732bc89b14d31462b5366b8fa4c4d71069b18e7d3d47220cf535c7d288bb41c4dbccd25147d15e1e5ea40cf328cb32d4fa392624d5ea28dae28cfa5122683a36b5ab241c722bd1b37913425b6693d8a32270713583bd43fc2451899c4e6a7d0a35d9669b3ab3c9a8fa849137a93642456b5c7326db6414a344cf5425ce23ef51ce9b79a4c36e2690a3e84889831c4e6a41c8f93b3d6a39c6dc2416a623919e579a58a0e3938699aab4a363a1c8189b4d60e41ca7628d746c45c6926d9f0728c89bcd760d2bb29d8e44d668d19e21d0a10ec533c4db1c438955d9ec63a127aa160e10f2744d3134cbb79819f3369a862366ac731484aec15f3389c851b1134258e5dc8d464253513727136cf2ed5aab)))
(br 162
(br 81
(k 7 11 0x41c83a2473bd44799e9b1096793528ed3286bd998f795947988a915ec51338098b35096a3a6ad397c4c898b72d47d6c846c1d1b15f0319313629073dd122f5039ec8c38cfa1e58a44db241cfb44c67cdd122544d9b4bd9ec743ed1a3e9136286bbee022d480bed1244e7b21)
(br 76
(k 8 14 0x67abcb32d4c52f467b4c55cac404cf31e6a2f5a662cbc4694a3ed6e59cb3c4c69cf543998af15e6f22657d1c5a97aa51a6b79b8b71a65bcdce31b2ab95c5c2f4b5448bd628cf4d87b984893645a89b50d8f01528b0ad4b0af49a98aab2ce267ac6c2bcdea394a5b8fb3d49b25ea58d8af18f3513655adcdb1b2a583855b1c6cacc67ad459af426d6ac589c9c2f46118e894f5c644dee31cb72d5b21ccbd2cab55c483d058b2311362a92c291315e891a9bacf45eb16c230b61306539a65ecf6e31d)
(br 91
(k 8 12 0x13336c9ebd4699f68719f375344adf6404d94f60e5050182c849e90e5eabe21d565961238cd94f60b231f634d6a34d4e3eca74ce0a4cc9bc1c9bd86131d0e3a3ab6999ee2135f33eca2cb09629076c8d3087638ab5da9452a6cf580c6cb28c593843cde3a4c5274d8d918e95a1c8da6737528a3a7b1d165698971fc8f2358ea51964798eaf838e310ec518a57c0457cf5f625446abca9202731f699a3dae1c655976a51764ad2e9b20295abdef17)
(br 71
(k 7 11 0x50c9eccc99cdca19f69bc7457a6f2118a51dc615f214748bccd1221ce7176f74dc4c35ce38b9cf2324210f034cce33ee2e91867cf45799e89342c51a6d919662c06272f09b2bc8d628ab27c679b68d5d8db6391327ca55a893a46e481db2a2437a1243b148ea46b8917b0a433d5ec1c1ce1222682a42bd324ab4d869aa4c719eb54390739dea22cbd2d54b1b)
(br 131
(k 7 13 0x33c6789b5eb8c27d76730cf4f57621c378e436a358a21d7aab04da027d235563148d4f89348d7a1a65b22f214dd4ac71a62bcd31b6bb3989f176bd71873b146baec698debd559ec5797a4688736d5951ef61cf1227c4491b891563da577b4d8730dea39b77b1c7895491d4849ec8ebe1cc91af4398feab69887605212570123a90d85499ab2c26ae35787338d7627ae35e88d136bd12657a958e71)
(k 8 14 0x147534534e7a796b2b2762adce53def330e61a6af7193d4ccd3559334d58f2f1362bc97af446b24e650d554bcc7a9b33638c931c69a5699abd5634c52b64cf15ea717ae314e7311aab1c626e66a1b1e6f1725e18ed726caf8b9371cf013dd4718b3d89c84a194f1b29b26b6189899c5cf79b82ab14d3143c194e5e9a7711a6b8b5250cd3bad843162f219ec74578af718d71af175593725f09414b7abe57c5d8f231ee315ce1f471a1c4ba6d9e25f1726a89936f739c849174db3d971b))))))
(br 176
(br 158
(k 8 14 0x3eca9267431332ed4a4bcfbaca8ed32264bcc3c0d4e31ce320e9ba9c57a06c57d93726ea1c1c97c0e124be671d09b976d35289b176d3ac9030af39f4a9b993331c6c784933294871cce32f7372ae9baac839a6629375bb1e3a36443b8c71a666ca3c5b8b73f9ceab1a69796e38d5ac798822899af4a52d90e8f04b5a4b643aac6296f3714ac7a6e43b1daf171767d8b7799a645c62bec5ea3a83d7c4d95e2f54352df5c630f071f683cbc6c8b72d90e64c5c83a2f1d12bbd91733eae6cc15562b7074151d9b9471f65696f5950c558fb5696f1763c9ca188ebee0e18acb3ccb71ce6bdb4d691d5b95b311968396e15ac716e4491342aac8a32cbb1b2b7d8a962f21)
(br 98
(k 7 12 0x99133506b2aea6b0710e56ebaaaa4e21e7698c6c839593dd3641d5e6b887ae9592bc63b5eab170af46e6b2117b2cf65614a3df6124ed6f51e9e38e2e595475248dd3c46d0e6b95f5b7d845df64860e9b35e8629e4d95f0720e71c24a395e6bc5e6e5b6631d)
(br 178
(k 8 12 0x56d472873b19f31276f52864d5095a937b59f63ecb59896b95867cd451d9ed399c4c2cf1b848679e7592e747213538987dc6d1382844d9e5dc24fb2ae6cd04899ef3383c9c83883c4d6a28ee31cea3aedf6414f7b58a1c4e6649ca38e30784c744fe26959f6262c7388f718e3914ad91054d9d4719277b8f2ac943829144a8afbdd4a849c74a31c89b65473df1e18ee30b798b64afa56f7438bdc4caccc469a626bb64829aea714b4d95e6bb3e6f17)
(br 68
(k 8 12 0x9b14f89b4c5ae12226e33dd4b2715993c1414b1369d543e8c752a4e276a58dcd4ada6654863c1d379397d3ee6b1d2664ee364be2e41d7d93899cbc2ecc783c9c2ee0f211f69dc6e6a56433cd389ccc97a2e44e42e32768bbdeaa08359295098289b8f755b2cc789b90aec50d9eb52263de0e32d1e2d53251b1c468aa36b263bb520e6b8fb1f66b9cea526a99d5457c1445da6b68fb5d898a513789a0f5d4164ed9)
(br 108
(k 6 11 0x63c1d1b18e33eea4ceaa8282354ad328e46db41f65ea9cc469cceba1332f19e7b29f6d08797b4ca7cae6b13099c4e6a31c63c1eba237855760b2724e21d432dd2712763a6e7d2276d2de7bcc6bb17)
(k 8 14 0x719eea58394784c9c4c65e7bc5c51e4e33da7130bb838db8da26f522e33ce384a63050c7a39ee9989bd6cb9dbca796f33bd9075f64e33ca5b8c63d1c89ccda71d071c5ebe38d1369d548d871a94f5899071f7878ecd493a365ec83c9d85828cb1ce63d0d270e35a8cf3cb4c89ab2adade45e8e7bdb46797626d961847963e142bcb56789928d8e50c99a6d9653c8d94663d1d3369e763a41ca194769c4c979ef17226a0c9eba1c65a6671322639e9f210af31e0f271f663c766a14745da644c82a9c97b8cf793d7493889c9ebb752de45d7b2279722f8520e89dd5a641e4f1d2363eca79f45a9767ba94229f65ad662639cfb8ecd74275))))))
(br 190
(br 132
(k 8 12 0x6d16a555b48faaa8d1a7b52daa492347eaa24ee318f1f23f47aeb146998f9988ea3ea655c999931720f1d07f5d98a53c9d5645d2b47c56c9dc62ac3114e649b4979a699af4388b73ca94ad63cf446eaa51d2b20e8fd56ca4dd495944aedeb2a3f5562e046791262aea4dc898288fd2463a244be9ec2a92c5ae87d2af2b67449f4a62d26ca45c1acc98ba2633d4993aac51d578ba4ee3206ab917458d3d494a93cdc5e8da1845b9e54a56b1e7ba108714755b298523e9bd748b8db8fd558b41)
(br 142
(k 8 15 0x89b1489b6450e2e8926e4494762e7462d247182ae9eb5db62638e3e0d989d3c3cb625ad6549629332647d2d441eb3832927b20ea70c7d3d6b89db5122dcc91036c96d34ca7bd94645e66e316e2dce62bdc753065a150e44ec659992ab045428da214691e54ac79ee44a19137b8afcdd43b79439996d8f8f711357b3cb79c6bb2d4d29361ad1ac744883bdca794f646276f18f1f4cd8a0d3b190e59b8c5b9a6478b371d4cb68d3399b65ed4f372f6b18c54397329e6e59aac0d6da29c8562b1e7b7122e8989b6156d9b871d0d1318e93b0ab6cdd122bc65adc65dac69cccfb1a6a79ec8441ece5d4bac4c99bee9e5a4bdd4d579b8d3c89971179ba3f65c293728e46e6e8fd3d6b14e8f98afba48e312a369a469a94c912bcd0af31e2e5392716f172a50a36869add4a450d731eae69481ae77ba9ec67ba1)
(br 147
(k 8 15 0x2af133dd054d4aee84b3a9e8fa9247e9a44e6ac52463166aa6a0a890da2675355f42a0d949b89b718bb4855655cad63cf455e269a8f238cb5c4ca3c8e7a2033522621d1348d5644cb71c6ad63cf72229b1790921a0db418f13a78e3a3aae676eaa0a922376f47c71d1cd9a6a0a22f6db2e048f9ee6762682880e454925fa9ae889b3cd734c82b1e6a7d08bc4cf725602c0a8247c7bd0431e5f490ab44db391ae8c73235d828a7a579d18f912576d203499a9071478ba0ec7117719233255622f5729cd363e4447d8fa113f8ba8f219ea9428689b1428b672218ead80834ab45da245db660a12b076041a47956a0f01b2a9a22648e6621e2eab206e308ac726633d5a5bc067b59)
(k 8 13 0x1039eaacc7207374ac71c7c4cd56479471b47f5a455b65339b9336391722eab20e8bb1c8bcde4650c9ecde3e3ecaaccc83a6ed90ab34e2e7da668922e41c5bc5d4b3d90b5cc89b280a9a4049ee0c91a66bd15e7b4ac9ba36959472ee476d4d8bd11fc8a039769495aca47eab8123ea391b8091746c31e9f2f48f22536e36d1914065e4dcb591a562ad915c667596284f9eecba6cb2aba5ac1c26ca580880a9512575b2ad15999a3f4f09991f91b1cab52ab33da1836b1cbb2d45aa02c529e95e04a391f7d8e34ae9f6d19e2658e31cc9559665a9f44bd8e32d5626641d6b551f6a3a9e95e774215664a27223ee42a59a9230a597a3691e444bf0645ede5652f99d54c895936e024056b51cdb44d349fa66a3cd4b6ab2564fa48d55c0955d0d948ba4645cfbac8c72ec95a66e352cf5a713))))
(br 204
(br 99
(br 147
(k 7 11 0xbd1764684119e6b558ab8da1437a3697a3c7aa6a10e7d2f49aa9602212db416ca4258a47d0545e7ab726a44959b28e717aa3b8c73aacdb9eab420ba15061259505c082ae269790f01606da414fa3ed0727ae329d4a99)
(k 8 16 0x13d242266468d9234cef629b8115591971a3a9b6d24299a0e51d658a1a4ae96a7d25f5912f4c956a530241d4aac94f5cc478329e7d94f11db441eb252ada399a8a3db491d649a9cc73965839f4b2a7aa5a184f9f44fa4648e8ec522ee328eac8993eb3cb9cbda71327a4cc69cbe2644cafc1e3e54d4d4be36f523e4bcfb8d8c55553d27b4d898d30f7aaa5a2b4b79ea944fa364856e3dd5a9b16eaf8b9174f60b3114183899c1d05919432e733898b5c4e3e3149b0de6993e5594b3d53c3795652c1c82a652f2b62ed725e4141cf59685319eccd2f8b95b224c519dafd963657c9eadcc528f438f96d23f65176891b651b164709))
(br 85
(k 8 12 0x84c5c679eb1b1e63dd9226d9e629772717a2a58a2bd771321221e4e8d93d3164621d272832346cb622e83c9d2346cdb7b0c5594c8cf60e424f7918f70c95295f3d8b8af10e579aec53de275729a594f78394b1c693c152f3de2e2643aa9ac52cb4325ed3107296de71cd626424f54c4d79192f1ef138dcccaaa9a1eea519f3541475da975177355b45d8af5b9a6dc86d1875a2de6b558090716f89a374d20e89a3735629130adb698f9894b179ec846b8cf8d90790867b1483cd483d0c67b4e26a3)
(br 155
(k 7 12 0x9ec4d171e66790344c7c598b769c048190793a9c899924857af714fa6913ac917b691398a12c51a67b8cb34d4e44d314258a73196649a644d276791362c6c6993328c9eaa4ad2dcb56790947c69c9d4e7b931117acd74a7a62acd348bcf58a8f2129891b44d27679656489927c84adda61471316f3149d7a5650949d312265babd8ae3)
(k 8 15 0xf747c7aa468f8bb34e4f0723f094147d8bbab96b3ee4219f3534e665192f41ccf5ac4c26e26798d73ce67171ea19e52c5d2347e625954d2ca5dd1ca690f1716583c8e121775728cb529f7b2cb6d22e679ee9b28e4ceaaa5a46c51738b99e33e5ed328e7bcd62648c81d7c506baacacaa6ccc5b95e678a6d7c5bc8d413f947504da566677b22e2de1283a27572032193b8c83a4e41cb7918bb404f716f338b8bb146f7898839ef2329e4cdaf171e669c9c6b8bd679177bc4d1e4c5212132319e4c58a9ac4c9aa5aaea9ab2c9dc75336a5eca31b7416c6ca283655758ad09474bd4f28ea99b70707d6798ae73de262f4a72dc8fb9dea2ecc93144db3cc897a44d9e59d8b7b93897c0414b01aae8493b16631b))))
(br 218
(br 155
(k 8 15 0x146ab38c4d952af91727da626d5f1b299b4d4322e91aa5565b51353d0956b2c4686f38c7baad9e46da6b313645cdb27da623ca92d72767ad441e3a98a1246c4752783b644f63a93a12a724293c05a64248ba1293c1cf367853c5daeb714b71981af9173d509a1985939070cf1c8f55bdec8bd7cacaaa96d0cb2c9f0648d070d71708d83b3c45d6e4c93ee31593a8a32dcfa5ac05a612fae959b5a9f13424aca3e6792f2b5c717b684ca36d323a84d0c82a2e8d49d4e42480a3ed720b27a0b1cb294f476be25ac2e0d4129e865c5692127b1eaa7bd851c4d0923f03b69655b58193b2484917ac94f616e247489db4b6d648b9c731b2883899dc56d406275922731426ba605593026bd96aac5)
(br 99
(br 160
(k 5 7 0x20e57cec90bd469e3e47e2ed711fb68c23a91f4bc8762c246d91ba7a8641e3f27)
(br 83
(k 5 7 0x57c4154b1b11d2be0f210db839f71f20e47c9c35e5e8293d909ef17)
(br 105
(k 6 8 0x23e5e51d2f4c8ab51c4c4d6267dc6c8486b5796a265092273355c1c55867839134c889aad0a4f56f17)
(k 8 16 0x29f1720e4762f8920e679138b957431179887bc5d078e9eb5f23e4c509ae931aa8fb8eb14676667d91fa7cd43ed175b9015691f2724645f122aca51569b1327f1c455a3aaaa34b7a19173d51daf880d9484d751d6294f226acacab4cce6a2ac45d1b719b673adc7da3e4e57c8ed0c90cd45b9b727276999b64cdee41df78b1f64be2693d4c84a4e296262d5337aa631b22e46ef645ebe45d3ba1a6a2b64e4258ae311e0c41cab7d907a791b41e6644d1d4c62e41d6a4f4a1dc49ec84a7c048dcc45b907aea9e7d20a89a3653d3d50e0f3314a38d6e5c55b1720e5b95ab5c18e4909c6478b5568fb4c94651d314bc55c9d2128e5ce471f8095d25f0115691bee364c52346c56a468db9c898b79ebec5ba4e2dd2f52b8c55b5e2e4c6136d))))
(br 85
(k 8 15 0x13d263332868390997a7e7bc8c9198383a7e4ce5f131a645db2518f799c74678f36c95b5b6f699c9c29eb6414a0d56669ec84a792f2662682a3a45d1d5ecda3cc898bb93e7c43decfeb489ea63170cb69c4c79c76663ed4640429e0f4326c9e99327127a7cd444e6ac590dbc34e0e41e4653c99bde26283079089b1a6a54262e2f699a43070af83a2e84adc62bccad93b8c9e8d3365339891720ed3918cf1b4829fca1a06d92073328e3a35d8322e7b898f35ec9895ad920f3393883cd49ac7489d5444ee2aacf64353084b16ca226e733eb67b9133d6024ed134c47bd3e671b)
(br 169
(k 8 13 0x4d5211b6bb0cb8ba12b722e83927799465bb2493a424c63ac527a41e3a91a4e90b4c989273de267a94f4ed273ed010cf4dcc467c4cf52b84c706a094ecb1cebb226c516ed339c6c6b8cb7385bb2c7db242de2e53e665a88f063dc7badccf176d73d89ea0f1d15f1715e7ac8527538d73d68214f2d60f1d48c83c845bc9da68f0b72d60e4bc4396b1d4262e26caf3d64241e4633c57a6b838995f26a96d6491a275d5064ee3)
(k 8 15 0x6b8f39385b9133fdecb51b652ccca32291741ce38f1135a946870cf83a1233e26f524e848fb8b84f8296d1ee26c92663d94e3ee023ce2e3147b898bb82c8444c89c9d0e39c44a1e1215acb26244b24d3529134d8b739dea21c8395a3e8cf28d0f091ce5ad356796e9b16e4cd76649a6a520e698a764bd4ae1365bb2c5b8e72de66c91765396ec520ed33982b4d3091f684a2693a1c83932739925ba6ca50a764bd51f1b0f64f96e41d276d89b16e2dcb62bd0938e94839138fd8c5ba1c45d6e4066b21659270fa1fe1245e4eb72668fa4293abc4da0a9aab481a4eb36788ea470716f1722e21e272f0d94cd6f27698849eb4326d351ef27206b31053eaa4426ca1f4c29eadd924259d4c4d0a6244ceab2d748bd544d96e57c7457cd58ae3)))))
(br 155
(k 8 14 0x95227ad2268bc8541113b691d23e64c4c5bcc75a45cb52dc96cc549d2dc56923a4154b5669b81089cc549ae889e06aa212e31a66da0aa73dc2bda6939d70ba111db3a9649e0e1ef3135c67c9e0a34d6d0e3aca0b31136d78b95518e7da2eb8db4639335e8cf5acc6276522656467c5eca23b7b14ed349f0a48c899ee9b2a4b72264a9177191d53b4ee216f1790cf444e2eac893b1c719a6bd2368badcacad7423d51335ed23d52724fa9147315552d53702236f535c82a82acc9f0b011659e8afb691748480d956922771d296922698d974244c84b8d552624aab3652963ee26acd37023ec57c5cb895f4f11b4d95f2735cacc270ac5)
(br 141
(k 7 13 0x5baa47aaec6999e36decc2ccc1da2e1c6b73eb1c529b689ad429ccf2957628d561ec9933d6a7521244d8e31dea5bd1fc288fc2517aa8a9e148fd2555d094944cf5b8854c2527a08e347ccf3de63650c77a91d3d50e2465bd0ca94b5362dcfa2ecb52dd4ad916a5acdb89851adcc77a96b2774748cb74d87baec989ea93b1d4b011652ca738485b98f2744c48ecaaac250e44cc8c748bcc536c5)
(br 99
(br 169
(k 6 11 0xb717a9b4ed092bc3cb5c829318b9ef1d2aa3d54d80a7b211b673c9c839c6ab8e35ea8269c8c7198a93a862ac991969388c39c1884b154349d7a50eaf13)
(br 183
(k 7 15 0x7b9f721143364458f3014f55a5ad3357491d54c1cd497cf54d658a52da529c469a5e8ed8c6d936a796a87535322475d3ed3351c4c538f55b8995591d4859e475139786f2c727476470712e0e5364691e83889a772324ea54c95f234b28fb9ec9d5a11b31475275bc5c8e8ab939919ac1483a82246b7988995974244d1f227319e8451965bd8c7121d8b09)
(k 8 13 0x9b36d2f0d34244ba960e711b631443c05f6b724e22db222e02176711e67aad1b629c877d8bd2ac55b3c7db64f70d3b6b02528fb0189a643650191a424cd0989a8c6da4e8e8db908d99193b14e69976d78b8a318a5d95651b5c5ab6c4f5964f53251b4e2622e55b648baeca72128bb145b8d32de7a56937017d9072771748c51c4def8b14a8089ea6c97a7693a962e3ed234ed1d8288714a8f2b456a64a389927505a14f44c90ec5848bd15e711365290ecb09b475098ba4621e4eb706f21c8b389014f4f2ad10ea31b649ce249f4a49d1db1a9a43a671627d2f1c483a0a48e124262eb708722ce244d2710f3d404f2ad13643a8c93a3a44c91a2e5b1c7764d527d2a9a43a674ee3)))
(br 85
(k 8 17 0x3cd13117629b267d9448f12b98d690a6245cb76c91716efb5d9136788b53cf4226d75d917425316289ac4d036794f330fb8b86bc1e464cd2b3d4ad8991790c049389b8ea464ce264ce42f71338396334cf320f338b907426460da51c1c6bc15098e8ad2644c8db691767bd5c83976679fc325964c95b331f64d666a38996d45c7d8fe41d76459470123a65946c52463cc8b2ee2f3d90dbc818d38383fc1d2f91899bdccf8991333d079083e9fc8b2a62e15e8f18af315e54adc992b64ee31764d95e20f33849ae4c543425079386159483a62c5364b59b645d6e64cf63a49c5e98b0735c8ebde4613295b64c8d5c62da4a38991729aaac04d2ae2c4cf64353)
(br 169
(k 7 15 0x8b8af2de7abb1091a71d9ea9c5a8ad5d8cb648d345d6ed909b35cd35e97635d6f0124e818bd898992de12c519e36d093ee0e1ae5793652c0c4daecf316efb8b907939072ecf710ec5919074f4aaa9b01908cb19632c9f831767b55c5d8bb80af6268f1a69d93659487848a3c1d2f0fa4dc5cf78e93d90907918a94d4c589875263653645bc04b2b164ee3)
(br 113
(k 8 16 0x474d333ca79eabd212c911789dc4529175e8b72f4cf56cc48bc8444cad529321ef174156ed9171aeaaa4d469aec69ad4ea2635d5552d24ea91a7599e971226a4d75556ce84849b241d9649da65fc93d7d1f5e87d24f8150482cc59f6524e4d52789a4627e43011174d917438bb1ccaf84b145393e4c96e2d45b893d3d1f5e89b3d56a6113e4c96ed9d091d2631341434d6e5dc26ca324a92429991d2962e53af465ab67a48d2117a7bc4c5dc9e020e70924e8ba6c8ba1d8bc31096d884adda61f44c95aaf24e8badd9e41ca912ab76491324e30e848ba276524e549473d5e889a2e9b13eaf21c5bc258ba70a6ab23254b271371d838991a6a52423fa6e2e1a45d8ccaea5cd310f2326a62993692464ce6a69d5451d9f4b899134760a5353123a99a633d29230e844c95e43b16136f)
(k 6 10 0xf70fb8e8c5908b5918c93ee4f0715a33d3232c64a2e9e34d6a39ccf999f7130cb89913798f3998bb4c6471722644dae4394b0517698acad098b09)))))))))))))
(br 76
(br 160
(br 145
(k 7 10 0x297453d56d11b629c7550c551555c2955ba9644e8b22aad91d471b14839111f3deca3ee523a91f32f072aa35cb26162ea44993a595ce4ddc632cc72f451b160e41e362aea2e14ae9ef6d5562e819c435ecaae9b5554aeea4fa41dea1af0745d1bb6883b5d274ed4b01)
(br 139
(k 8 13 0x69aea951a66bcbd053dccd0d95d52a1a6af35e5e7b99a59d4b4bcf718acd2edf44e8c2274e226c7d80a4c669b21f5614e92936435d96ab9b28fb14821043ee8ab6d84c238c611ae66b149595e8fa74e21af455b602b7181b3a9649e0a7b8fb66d1c34c7d645855b5b22aa1d2a652705373a8d35b4c2aaa54ada410cbb0a54b6964c221d455546b9365b874a2aa497db60238c719ee61187011ef291d466a74e2a5)
(k 8 14 0xc325eb731c314554b3439644e944548db4ed8a4119e569c61251d3f1ce6dcdd86184659c412f43add970142473b0c83ced4a25efb1cf3766c6c7198a51e064cccf738e353c6c8b559cac809b7371b666d0e3631c67a5f7d19f3510e7ba5eb718adb2665e98ea583c9c63a4e4ac3bb3cc729c2b482274b32b4e2e716d6a6ca2b69a236c5aabeca68c5294e2534dba58c755d0e4a8aedc4951fd46e38485194b1b27462a4e5295ee32aa519ae5789d52b1e0e5549d15ee324f378194f13bd49f4939af6d3d47aa4e9da96031f)))
(br 168
(br 128
(k 6 9 0x26a83c9c44d86b5c8c63c7c938d730e462763e7d16b9397d596465bca6b1e3e48c8f91391a5ec738c8244d1f48cfb6d1ae39cd725e99b1c99b2c4dcfe39d5ea7b0e2616589a4ec74de3ea5)
(br 56
(k 8 14 0x16b13adb0c2d955d8fa5f470af61abb231b6574c3719234bd8e4129e20c1c31d665b841d6e951465b9746554847d5ec30e671b2c39b3c44dc667b1d5a48c8fcf43ee9a93a5e91db40969b9d1c66b63e83a57654ec248f89d9195d83865adc5b99ea918a63a76127d0b78f93f9396f16ec74dc8fc9c31e3e498e74ec8e1226e24d8e24d334eabc4995ea908963a6e1271f15f334eab62644cf782b344f6ae3f8b35192f3dcd739e6624d1f23ee33dc9d638d3819292669d1c69b97b23828e32dc8fa66c78391f4a49e91347d8ee32ca9d84a9444db23dd07b09071f68fa99050b3beb22b0c4e5236489a0abd295c71d)
(k 8 15 0x16516a63cd55540d072270518e0449e965611124a8ca46906276d15db0812d2422a2494d5493d356a4dd035e8318e729c8f20cfe5bb0caeb3ca6a0ac74ec2430cca2bcda35cb3428c7468e30c33f9a7135a8e30ff135e883d85531d2faaa8af8e83796713b69552479117503415095e9295753524684c153a7d26e32ce629ef724d562247f6380f48d57a246b9f53a4dc3f912c70af8fa760e57489d843f89d618af63a26122527331c83a760acd22655493c1d6a35ca72ccb70ca9eac2a91122cdce81af4aba665258e9d848e3164891133d18b491075497a38d6b618e92b16a4114d5aa3a895844e89d7d9c7091365b9524e94f26d6b07b69132d47baf483d248e9032d78241e924116e81a0a1c65bd5c84b1cb5e096471907998fe950fe658e35e81c67f6191cd31bcab1a70941d8e31d075aa254a61)))
(br 128
(br 82
(k 7 14 0x11716a8fa8623c3d904792361dc6a0e9a4850827d5488f2b4e222f455b8b54db2c1fc4eb5c94abe4e49e468d8af06b4795f2726cb78b8a3287372763ec30fe36c711567f1f73526e2644e9e44c712267f26dae0a6c590f1b2864d8cb5bc5e8a187571ce8bcf47dc14874be4ec711e358939dc830c9121750a22729349272c9610b4421867f18c3588a9b1ae351665930816984e2bd)
(br 162
(k 7 10 0x61d1c73cec62d346b9476399e7bca467cac5796a6798e4cc8755d8b2f09d579574dd66186af25ec726ecf5a8d32de0f271861bc9355889b5ccb548659bc4ed1c935791324e8726c69abd6a49caf5bc5c2d59e18e5ba1e4e7a8c72d4b74d828db2a4b1cb733d871b)
(br 62
(k 8 17 0x15f52491a2e5498a2a52b1473215f1328d4b169132a489b176a49cb71aebd226a9316c365293354b491a2e47e9f5526a44cc755c5189392422694a238af489aaea91f65ae4630e36d9b2a5a1aef71aea324f050a25495e559662f451d1c4e6456b25a6a38e4649c4eba44c6283f925a638af489aaea90d791b66abbd29e9aa5a47c6bc5eca46c6bbdc8dc16bba9113246a9366aa2276bb291f28ebaf509d8fa2e26cc38d8932a446ed67d91b24d876523671d54b9d76276d)
(br 182
(k 8 13 0x2bb1345c9187dab63e838c32de2ec71b2838c78baac2cd8a49d1761857c7d0745d8e9d14f899138bb8c5753661c6c95a6a28e466d88dad50e34e4e2b48f23f4f4ec47c9d5e0bd91a3695c4c31cc589c9c8dced3631c7dc9c7396f1729f1b0fe519ce6dc7d8615f1313a63c5d1f6b8b430c93aad6189a3e41e36f529a97a0e918d98b826ab52b6468fa5f1314748e2656d0e97c9d8e4bc9393717718f526c7db0e3641)
(k 8 15 0x1a552447cb1b0c8fb5e9a44cabc9e7b7d29e47cd7a691349e0a4bd232271f9add48995746d1f7d8abc4c93c6c93c7ed649d7b1b4899fc89b1c71d5e2f6526a6291310ec508e54f14ca35ca6c4d3b3d832d5313698c72276b11e63c8cb75e93d44eaf5d24e31c63a6f172771b47e9a26caf28626dae9d97d93dac6598afb15e49d5a5e98ac3b292741c6591363c7e6a30e5a48cc32271723f4faa85d5d45392b7d18765535550ea1d6caa6aaba524f350fe5b8d765aa48b89b9391761a6a44e9a46eaac522626d8e47d86ad2265f64e49e6a48eaa96ad48381097b3ce726aaf89893abc97c0c2f6bb079188729c97a0e6dade3646c73af63ef5)))))
(br 176
(br 56
(k 8 13 0x13ad31a73b18e7bcd43355233cd99a8d9276c714ab32f5a72f0f79a9a72b1a635cf7528ad34c73aaafb84ca426d9e568a5618cf598b31f6af639452957a19eaf276fb40c5953a67b9e1233cb71f63ed8eaf2f60f27081b0c89acc89af4ad678a32f4c5738bd315ee33c7daccad2f47ba958e33493c1483c2453d8afb5bc6c37927a396e2b482126ad2bc4eade1218abd17aaf0d76caae276cab7a283793aaf15e94af435cc36c98a4eadcfa19650d8e5bb8c65927292745bbdd4b1719e35ccf948af668e31a72952871acea19673d227295e8fb20e9eb4ca32cc51af48badd8b1d)
(k 8 13 0x82bece72762dd7d2965e82c1c24ea5275f72920a41462c250e4153b425364158631c84af430e0a83904939ee892554a41deb1b18e32cf52755e32d523d54524ccf3dc9d59837abcb35e871db467bd497d156a18e8f18e739ee9b18e7bacc3b936719ee412866964e35ce30cfa569ada4bcb530e6a891ee61a554b130deb5a8e5b92782aaa29cb715ea925240e7abd16e9d8496f3dc31dae4d8cb57dac9326f470d96195eb7a295f2877d0deb2dac7da6e8dd1c9312b9e8f7b2adeda1fc8f26cd291e24d3626edac32d43dd3635d4ebd0ee276d30ff272dd6d5387f3dd36410d7699364a64eb6a24578d76196e9552c5c30cfe978f7b6a6a2dccf549131e671cf489a7b295e9134cc899d489a25295a8fb20f4b10f2f12eb5a8e45d6e50c83ea5b1becf58b1d))
(k 8 15 0x286d91462bd1f6cdf44e94f3e89d5299b5d5352d1b235eba47d455776af518a536664769e38cf5294cdae9131a6a5818b726ecd19a5ba962e4747191f94d94718b3b2b145cecaa6a76139d15271ab6534c7146a6afa9b98f0941e3e30c9d314b2c243ac1e46314e38e856a247522667a748e986d98d8e318eaf26e4eadc719b238d3aad2962f6d2ae8da5e515ea34e3aa68a2d0cc534d8619e97b4ca2b166613b6d152c514567b4c73d0e9e1aed32674323ac5818cf29b3716d5b98b1f8493747c4e8d39babc5bab46696ea58b85b91d39e9ed916e611d48fa664cd6e5157ac583e14186b32f68627ccd33cbd548db1eeb3146bd628b333da6294b39c6a9c76060d9ae8cd99c8c7ac7c5e9f71d838af2276d16d5bc743dd6e56b345b89b6389d69a962f3d)))))
(br 84
(br 160
(br 56
(k 7 13 0x15d1af653148ba74a8a7612a43dee4e275376bdb421cbd137bd5b64e2d251a6caf9d847c5dae7d1376b8b32ec6bded5720f339390728e76a52aa46eca46d3a6291f31467a7438ce75b95a65decfe61555ab91f55666237651f729236c551c2428d338da0a33cc519e52a762ecd0e75299a9493717eb298b61202b2db435e0262a53558b87dc6c80c1e4e49caddb494d564745)
(k 8 12 0x53481a0f45165c2965d6db4b6834a8ae3ba91bc2d544d9ae19eab38ea20db849ae66d554d9488dc1c8dbed8b9123e829052e92b47cfa4284d28857c1c2ad0b0923717629854e9373149d28a5770a5f56d6158a46d37b2904c3a907ba6640e6aa2c1e4e4ed6520e26f454ce1252984b2946364bc4aede99a8f451ee9498b5518f21c9d959f69bd962f612ba4d95e275ae26caf24ed716645dae9def4fa2373b35cb2af65ac9eda17a38cb55fc9c83ced4a38cb725e1bd962bd6f1719e2fd4b1ba291f14f1b1336b8cb7dc5d9b01))
(br 152
(br 141
(k 8 15 0x1555ec71d15331364796eb524eb8b5a8ea9ad90faa2aeaae92fd68bd9465ad571244cdba6c048b9f653845b3c719fef629db222c849c4951565b9f54609a51185015a9179991722e48e4f531ee1be2f552a73fda83dd4a6de744ae9429ea7a122e5ae249250c99a2e5ce4e7bd4ec2153afacee74dc67c5e8b6519a38c964257a39d565943121271648876d9179191729ce749b1454ecaa68cf3f9b233d01a28f72de669d)
(br 142
(k 6 8 0x4cd1725e4ce2655e2f6122e7996e5192f415131967d9e71747d4c26e667d96a34c79cce2e3de0b371ee5b917799464147d2de9ec5cfb188b540cfb45ca21f465a3c7da66f32dcc2ab)
(br 143
(k 6 9 0x42473c4d172745f9964f55a5954651e0632e2e28d230ad3c8494296b3ed5491d2e26e335a576e254451b145ba769a5350140c99c5ecb37)
(k 8 17 0x719ceb72b4628c56595a51ce3315464bcad28c73a6e8bb589bb2cad26ea32a6939019ba2c4bed632cf75289b906b27dae832d5ed927415b2f5793ebb7d84da8ecf39c4dea2a1bdc9384db3e6e71ab4739eea399869266e711ebf5ac4c57a0635df6718d92bf452662d49eccec22ae99cf4bf26ea657e8a8f1473ea1227d4a27d36e30f7ab88d6c96fa296a2f6afd34c999aac33eca2bdb25958b376589d3dc336d6366b227ee35292b49d945fd1c7bccde638d333dc719ae57c0452a5ad91ee29487718f755d94528e37b9336b8872adf73d1b235e663ed5e9d5b85da3c5e936e3103b2a03371765ba755b170a31967dae8d77d96a4bce384865d4ca3d142b4b5b2a8ab6cde0617eab4dc479569bb2c478d73dcbf55a6e35caf4eadc71ab62e1fca322ea8d548bd947bcf471d160b23))))
(br 168
(br 128
(k 5 7 0xab96b2f0cb5299b330bd569354ee0f271ae576da44d9b2329a4ea6f1f)
(br 56
(k 7 14 0xe3475232da246529f6ba1294ed4a66b2c529c69ba8cad998abbcc94a6ecb2b69e192af27cd77dc4c3e91d7d91da789d2e2a599c1c0fe7d227335289d66c1483a566488f2e9075291f2bc498512dcfc71aecb68ca39c838debb3da577b3f929196e316e9d19e4e8bf33dc67f16e2e94a5bab88fb2c91c1cad13a839c6b7998cf4a45353b8fb8c33e3e91cdd4709)
(k 8 13 0x2d422cfb55cf46b9f64756a551965a97af50ad3ee2682b347d8bb2fcb583857ccc359fcb5658bb1ce7321d470923e948cd226cf3987db2cf317707558f571933113999f6ab38c23b33899f682f3489914b5e090453702b6883c4dea3ec5597e5ac1ccb252a384929668b5424f53348499a4e994952262a99a3ed137aa342242489d4c83a26ab0874292ae320e449989ec9e12234aaeb5291136511335898b5157631f68720e8d1ea83a54899462ae0e858ed845d96a0bb849ec679fc67d5d3323ab5838d71ea3eaf48ea347194fab9299996aa56595529f6d3d5e61767b1ea4a54acb0ba52bcc4688d4cde65bf048240cb72af0713383838d4b2f6587d9fcb555de713073b2ca7bce262ae5aa3cab83c76c261)))
(br 128
(k 8 14 0x7d14b4f2d46796aad1f6a329f2b1575787d2ee9e29467d156b2f0ab314bd7392f39d5e4d48f28dae7bccc5e881cbc82d4c6999f354ee0f270b5679ee5f8db2fc3e9b6b77a9073d4678cb55a6e76574bdaf47baac41d0eb7938db1274528c83ccd9a28ab72fd4b1b196266cb3e90e17a5ba1e4e4ccad49c65ced360fb47cbccb26e99addae0d35583eaad96569bca2a4d470fab75787d92665adc69a7c3159646d6b9d926ab668ab46c6ba3c998ab23da52288f35d6d50cb611e5b4cce2cb24ea29aeb752c5c939ce34e6e2ddf62b46bb64a399a7f1c7578b9071175792d3fdecd93227a99ab6d5c2dcfaa3ae8addd466d7441dea9dd566641c5f93f131cf274ed6b23226529173ed6e44d5a3ed4636cfb1ee7dca51e2fd1349ccd296364a54d177351ae451768d2953a36c6ba8e6f1f)
(br 56
(br 176
(k 8 13 0xfb54d3b127ae865d143268a7d33497a76a59995522d332527da7856abcd77dc4cae94540d07a78cf998c97dc6c27f658d93d939573233d19f5557653090d322703999372252906f83b169e2bcc520ebb7d8b715b62c1c8399e94cf53784c745e957b285d2ca7f2cb3355e12555653e85b9fd3355c23e7b698e91d20e5b9745bd949b8cb2de7a46ecabda28bb1c67ba244ddc67bd9432dc73d1965e9135f8bb6bca46ba754b17)
(k 8 16 0x13a314fa2754a66d754d4b4998196d234ee7134de9e314b77d95f1652ddec7da6f571ce6793e5956f3317d94a6ea38488fc2489d757d4b48dafa5bc74fa22eccd948923e3dd653135d89ca45fa754a4744ec4c8dcdd9b9d0d9aea9a47d5d13abaa3b4f4273a595292cb1f4776af514534e262caa355d4584937226d323b43998c5226cbb4cb4929a2e248ea8b43a7e14b2a465962e38c83913ab946c514f8bb666e22f651ead98d8c55968a425172264de2e33e3669176a54edb43dcad89883a3f13ae88391345c751fa790747c62c75f619e57c7489a94cd99857d144d93e5bc745da0e5ba9469b362f3d))
(k 8 12 0x4f47b9eb351ef531ef3b20e2dd077a899a770752c6ca387dd1cfe9992f93865bec7dc6e530926e7b9555f9a151c99cd4aaa863e9ee0e39cf741c5d8499ecd367cbd1e266a5ced6d15ed318b94a67436585ed749aa974f3ec52d9eb579c4c9e9270df073d899d15272db137991b25ed2914378af4cd4aa396ca2a7ac919e848ab6b8a54cd5f37658ab2349327ac904f6596a3dd7ea5478cb0ef2728a5e926d707d4eabd6f170fb949072be7a45c7daac81a2e8f10345d1e5596c5393d8b926ae5f47dd7c7bcdc35dec8bd5cfe2269e9179bb2c6491365a368f3ccb7998fb4dc7da6a33d13b519f6514783b146296f3da28fb166cf19e33d13b519f65156c54a56b1d))))))
(br 100
(br 160
(k 7 10 0x3d46ce15552343d60e8da940929522ea520e4441d175291a11a4e94b0728a3dd4b1b17f1730d8434275146c515384d451a544bd236c542851c6c5189451b1428dc69ba4e91d44754a849eba9a95dd09d47193b3ed8555637650bf83d454a71)
(br 168
(k 8 11 0xa52a663a345ba7444cfa27c3e98c3ea06829fc51955122ec7f49c91add2a3cd350ab31a5e79c9c84a3e7f13184add3a510c7838c789883a34a58e9074144694b1da485293365c4c638c77d87d31e9e24ea599c1c8390752c1512611467da0a83a122663ee5f1320b27b08bd22444d7a7d20e599075ba54519ee83a95c641d1321283a3c5194ae3a9862cbd314cd27051d3586226a381a131f1366694b239b87b9f6a317652c25051094692352c1d8e71)
(br 144
(k 8 12 0x4f48d18ea51174692a528ea628952967a534691e446e9a828c48296e514ecc4b692a4c53a5b49d0d2a52284edb7625b4413ee44108a2a3493a8a9aa94c21f441cc27504295da857a4f071f63ef0ab6a8aaac5d8a11b3ecd441e6a829e40e94489905529853a2da06a6152c5e7b611f61573515ec52349b6589b1cf335189391a2ed334dbcc5794546936cb8b91d23ecd27afb1f666a9caca4e4f59b331c62ecaf2ad1e5550a2ad974f8393b5ed5f3147ddd47dcd4a3ab7450fb8ea8a57d9b4d26a66d563641c61d0d351f72719e99927ada6e0a89)
(br 152
(k 8 12 0x579c424e71b084916e519c58a8534aceaea3491f8483fbccb73e87b96f654f4a21eeb323e84a8c9badce295236a287f0ea852489b4f56d0fbb29093a874f232c3f9971b206a32089b8f7d0d74719eeda913b095fa2d948b88aaea133d38a9447913248695d56d534ea2babaada491e58a5754d1558d975a2b148242439abc27e2ed90fbaea9a7538a342be4e2bca33f94d20af32ca53bed6e0bb8bbcc99a3ea30f38badc8bc6c629d)
(k 8 13 0x5358b33212a9884c1d8e3de6e1ef3750e8b23051a9a958494a4251e44d099b90963c7c848a9a8b652f54a598a5af8bb3653333d36212a2a556f1b1765b88d579435b53d52c5c2761218e9d618b72f5ea20b4320b5f20b35529373ecad91e5bc244491a1f53a50c8f52c1e4e2a6a52744164eb6a6ca3a674308f5595e4cd4a4ecd45d92799a36260fea527495a26f7226aadbca2d1c89943a2ccc4ea8a49d4b3d8b897594c520e2bd1e893429e91223d8a850fe1fc722aada9aa94d098a8d8e89b4d4849474d4a34d9095b913335663dca3d954b1b1e6848a58d8bb2960f2716e0e37ded51228c83a547da94bdb29079e89f28caf62c747993d41d3e5b88f2355e1ee891d45da4f3d52c5ce361)))))
(br 68
(br 144
(br 86
(k 7 12 0x1052da3364f4d1619386ba943894acda1cf4ac8fbb088db6cd45b66a50e7a0d335e683466855938559a96d303551874d4144f98735348c719a9f24c71a7ac32e8c35e91a291864d54d18f5922e61db48213a6f45cfb0a24996d4eb0cd218653db48fa0f557a8c31542522e9e8c39a8c47bada9ea6a71529141048a104d2b5)
(br 90
(k 7 11 0x870c74daf463a942fe2634e0e34e2e46d0729bcc39ccf29b1f8991d1ce9b8b8ab314a3a6e0e26c4dcd42bd3669d546794b4580b2c4d8bf798cf3ed018d8c544cadc7499bd467c9e0e7b15623683c745795483bd48a24c514057a13628c74109f4ea4046997e6152a3c33c20936e7898fb4ce0e44c3919e7529602a3)
(br 94
(k 7 12 0x1073ccd28ec5d3322e439ae618f322e439860d8e9077a84b8d38ba3ecb41cf33ea7c23c7acce0e1278b98699a3de6af083dbd294f62e0de639a6cb2169e45d8606baa9f4acbd666ab286838a1c768a4155520f453e9eaa711e3dc799fc639c6863dd1b18e99c1c99bcd3630e4e4a447ccda6a5)
(k 8 15 0x27cbf22e3eabc73a9c538f330c2ba7f6233c79a7c52950cf41d5e2267da5c3e8e6930e48ba348b9ec851863e8ea46a3d562bc8f1c67da67074f89bb0c8eccc89bed46c511345de64ccbf18aaf18ea70f642aae0e47cf51eaa71ce42aae361dc6191a14b3453bd444d864f8c5559f5469d2fa46c8fa2889d857d5b4b6bd4c8c146d6e25c6c230c69b3527becf42bca3808af7b8cb9ed14621468296d9aa8a9b27ad310883a371727a37abc23e2ebf1e665a36c33888babc8b8cb559171f70746d4ec70fb2ae0e36e3631c8f9a67365aec8b95f738e779996c31a65151b1af073cc8f8b98647d4ebf3080c66a27b1769abc8b90a518cb5786dc1c80c6d4ec711f41e9e9992f3cca37d86b365472db1b8baec4fd468da0246e2ec32290728c809561cc6134d5ecb1369388f28cfe44da6c314e8fafcfaa5))))
(br 56
(br 168
(k 7 11 0x618c363c4d0722646a7479af438d5a274bd7a8c31d4ab6d11e33d4624c391755a839371869d8f861a74ad82b348f8cd2ec83b1c1be2682af66628cf34050324f0561a9423d07579056692952852c4d055ec741ceaf4686197ea3146af6284fd35051865d19e6391467a355a29acf0c3519443d5468d4e865b8c73a7438d7e61a3c47ca37192383b1d4b09)
(br 176
(k 7 11 0x10461943568a31448d4ec2420e5d2358a5ed1441d5e24c9f20e9b5ec7441d5e4251d51965414519755acd13b34e662fd867d8fb3cd07938bf4cc63b0c73bee362ec51b0e3a39c799a66b554659ce44d8e1ad7f4318efb1076393ad717e61a3e2e20ebb1f72917e41ecae327612a5)
(k 8 15 0x53518f757a347384791acb3355e21283d0d5f23f6d22e83abd8e23e4a4699bc52ae90755cc3171474ddc694a3f095f85da8cf318f1b61a947da3e30c8495c7338c4f8fb45d4ac7a190950c63db51aad0bb136db3d93e214f5424569a434a12bea0a39618a311eaf46818e12a30af8bbcc63c6d4a9d14326e3a27dea50c8fb0ca1ccd4abd0c78497e5e94538ccf30c8f19f071c645d1ef357891d14cd474b2a8a8ec25462bd094eb14518c730c638e761bd48ba376d3355a27d6d13ef55e8fb2bf1728649e7b7d15f61a2f6d236c2aca4bedb452866b85dcccde46d862ecc78b89f236c77d8a4838cb6390a6106f1e58e455280fead34b0c9f23451a953b01)))
(br 168
(k 8 13 0x1cc7db1c83a5436e4e1b33518e5198c63a362623ef581a0aad19e7a867a3c9a8ab3f9a6a30fe95898439fcd341c8f0ab3fa8e12b50f313e7d8984fb2e1282af4619e636c8d838fb8291f7a92933cbf18c3fc1c8f252a6a0a28d1e48e0e8d84889a8c1bd9e4fc1c55bccfa9d13a528a56696b959332d4fb978719f6ad1564fc1e4e2345520f812765aa9483db4659f4cd9194d0fe93b1c97cdc7aa763f0119e34d4a226849eabd1ee25e99c4da61cc8fccd1aa5658a1aacb519e9d0d36597e18cab17edaac24eced8e4ed6aa5839332d4498a73e9eabd1a681a0a1fcb589a9483a75e661)
(br 176
(k 8 15 0xa52b52b0d79aa8669ccc529552956ab6cbc3ed5a2f60f2726e6588d478871f630e86a55b55b1716a4d87d6188d6694357c71c9c9ddb54b1b14e2ac8d5b4fa1bd4727a938e84791aab22e1763aaf6287db4c9b2350914f2fda646c4d1d17e3e9f631cd36590524e7be945542c6c29d8e1ec97d8c875d899e948bdb57a29d7f0719661894b1cd35fa3c29d765f8af6191b5b57af35284ac74a2a3abd11e1289b209147d843c9e0e2bcf323e265b5351563aa55a88d1f45dc24216362160e79a953a61)
(k 8 14 0xa309f57a347197e287176391326c3ca359620ebb30c57cfe3dd3693b1c65afe3611aaf11b53b1ccd30cbf478c323e7d8a47d51a948388f11e6f5595e226cb4f91b15e4594e8f7a97b11f3310ea70c738e0eaf1ea65a5e9f3e88b1d44d6c46598447df43deab2952af46d97e638cd3d90a2ed1e30e36235469d06334c739fc9b6589b14a67136276ba999ee0e45d1f17f1b18e67a964397f070559a8e793cbd1e33cc323e3922669936751cea551ad46193d5654f7d8cf20e33cc335d9c618690c4fe318aa8f2531f18e55ca55658630d9afb9391333473b0c31d4a66987271865517667956618cd11e71b0cf5008c3189fe862cea189fb1df7131167d987230872958e948db4ec7e6a197173ed1aad)))))
(br 60
(br 144
(br 86
(k 5 9 0x1a44d98701274b6cf40699adb431d874d8084d9a53a29b311a46baf426c62a59eec44e8d2b5)
(br 82
(k 8 13 0xd30b78d95ca2b0a2deaac72ea154b22fce2730a196ecb30c83afe362262ee8acb146c310ebf3990747c5b8c75f1ce93c145ba1c4da0a50e8b1763c04b0905be8db30c89b5eaa227619a91322f55256beb0b01a2ca46d66ab69015b44116495309754d56a750e741c83add8e12a69b2cb739853b1c1c49e37a3e7322865d15372272913648e0e519075bb1f633d27a988b21a9054d4fa4d48a1469b20ab734c42214428d4429f4c22fc5bb0c5bc5c4d9845b9f4e29d)
(k 8 15 0x26d3d20e46c731d11b1cd34619d45ba547391e26ce639d0e3ea344ed366b845d6e696190716735235ea26c3ecd2d711b9885a2dd1b34b0c83bd76220a478f71b267073ccb329c39d86145aeb7308f329c44d86a322e47d861a51f6badc8a187455b461df444d87353ea7443913146c53e88bb14aaca498cf50abd09d26d6e33c4dbcc62b2c73a8e26136753149d8386123eaaca4c509ba6a762e41c7396e33cb7228cbbed1461cd45bd5602b5)))
(br 56
(br 184
(k 8 16 0x63842b3b17af8bb6985b8c78bb8d333dc8485b1f1865b9a645d8e2526646e3e7b986ca22e5fb8d37022b2cbf8ba3ec79e88bd948f91f8eafa44d17b2a5b9d117a19a78564450e2f3d94a94668e35283914881cc6ba334898a440d4b5d9e87b9c63fa9652ad09352889ccd5db28872b4a1a967a1a71394af4469035991320e850e68d51b1440d05618934d9ae22ec335e8a45c8b8b6da33cb73e8b75344f83bc7d6f6516e51a141ed6e4d848b716f1b669090fa2d4157d1fc47e1239e368badcd3288fb4245985acd468bf2268bbcc73a2eb717eb6c6d4a9d)
(br 176
(k 8 13 0xa3468a34ab14599174257627d7e45c77214e75b88d92645d6f650d75b9670520642df466cd4a246c8dbec94a8abec244dc5d1a9d2662dcbf7195f7b8fb2373316e2562e2fc5fc5c4ae33deca2669dc6c65c5e021767b9cc6598632d7ee322ec79e8c341cf349d0920a79a771b2362fde65bc5d3a35d091a65757f1b47435d971794a944e9f64156d4d7625f529ae96513bb2ec55d8d965574b2db43f8bbd8abaa58b8becf49d84ab444d3d4a53e30d46568c724c850e33de2f6526e6188399cf471ca54abd)
(k 8 14 0x2541ef1744ebaba88daec933dc2149225c5aa28cb2dc4ae3b294523e5998645d7ee309b8ba0ac79ea9444cbf2153d4f9461fc16d947198f3d52af426c9f1c87d8954a3dc5be25a123e391345a26c21c4aa511740cf6ab97a2dae889a1228ebae31360b54a5eb1e7aad12e30c43af48d51b14b689336c9d9e69f1578badeca4249f1e6b7a687f53575828f519e4f92647d6f6516f4d15aa6aeb05288cd5d484893126b73b97e4dd7489a2f6d4691746c5fa8cabadd4a9d0b72cd1a234a3628a31f45b99a8d4e89f5741bd3628d876d18ecd3d45119a7a89f1497467a355a1af3323efb236c309b6595a5bc5c516d247c8fb0c31ebe41a0f17b28a1c5c8fa6a32ebec3be95f30c32e7a31ecb17b6ec45f8c726c8d65853d0ec725c9d2156e61136998fe5998630c4dc5d6e4514535d6e619f54b01)))
(br 48
(k 8 17 0x29c5ba345ba5446d4ebd18e5f9364285fb4c3991763a669b235965ec999cc5fb8de60e663c5d651c73d5ba944996e1ce9b47ad4226c74cc379b68f1767b8d8a779891c247b8ee8f9271710a49c156e9d16e4a9070c74d91acb13685097215c632cb325e7d6387d39add4a14b1b41c498d7998a555cb647d8eb74e8e71867b1368f136b75ac042dcb32e8ea26cb34688d4a8c331c46e6663aecbf19eb328a24e2e55d454cc3bb1e12b74e8bf41c69a0e852dcafaca16e2e8991394b2c7193af30ae2dc27acb8ba0ea716f01116f763843b2c85719043f97e428c72fe0e34de635027b2cd335d6e5998632d7e7d08d4cd965ba554a10aa7226b327a948b7695654a4faa55e83dc0c73bec5e8bd2964f0712621d4b17087658f633de647c4c73893838935b8c52549b47c756b61)
(br 128
(br 90
(k 6 10 0xc549c519c626aa37389b63b0c41d1773a4c518c34992acf0fb568cf518f583a7c8b90e4dadc41d362a96e38c8231c43adc02a5)
(br 82
(k 8 15 0x5196e5722e3fa6a9389b5bb1c639966197ee315a2ccfe2fccb175361a43d5b8a79a8cb2b45d1651a31117948cb8d89b24eb6a6a8b22e1e8ea972158e1968b0ee7aa5c8571904428c728d3613b175b8848b94515e361a4851d45d0fe34ab4518743f8d459639172fcc37191f28a47c7f5f1d461cec8dca493c1416e7a57d072decaa2c5c6208541ca30e92a9b4d48da2eb710ec449d8e42837a6c8d658c7838c198c719f6871c7175b9145b86b49cb329d8e28d867d)
(k 8 15 0x2cc7511f5b90a391f44f8a2c6d292368ba3e8f136735ba3447d4e22e9b24c975b9461d446d4e5189b5bd944d91a262b70a6cb5523694d350a5948f9874d1f52ac517e4cca7838a723ec38d873a3ec31448d5194924e619271b1af1722e948d717ec3a6a6b1f5ba7437829adc9f7d89b1369d6185bd945ba7bad53447df68bb0abea9a1d29a55227352e85b8c761cc48ba376d1b67d89f08862cd1c8bf4681d3d44d9548b89b13a8f619a44d89b348b431d3633d2e428e48d1484f89b6196f655357d227350de5949f7d89b1369aa75866918ea18c35ba6a51236baad)))
(k 8 14 0x10914639214951465b89ab523627e4e11f1746d6ead0a35a9d423d5d56cf48b91b1b67998e4e23cf328cfe45ca3698f32fd1a424335f71b1ae0e50a31e3f175ba7410b654f57a28cb713679874519ee30c8dbec8bd7463c243a390fe31d36751c73d52853a7ca50725391f7d8b48bd841cd7445e8638e4e33ca54dcf55a0bb7dc6c5f89b61c4c91c146191e30d5a55c7ba669314b1f5bc5d3a24ca718e44d4685166539468d0f75b8b7a691746a758a3108fb6b5d5289b5a88b917b69170e88bd84638fa2d5147228c3fd74eaa51031c892ad16e38c569c781b683a3a89ab5b288b98626d8ea505b21d1338d4a54ce3b28e384ab67a2dca728c8da5443ad48ba358a41)))))
(br 56
(k 8 13 0x1e6af1e683a7c4f96ea31ae45d2645d3e9509f5996e51a1445907498b74f86f247072dd3644c4c6275d1ce95b0c9da624c68a8eccd460989f56e9b16e9f18634c9b474c33ea8d0a1e63ce669b1e69f20e2bd165153147666a346af40d789a0a47e06288c74c4eac35182ced367c1c89986f3262136cf3e8fb61a8d5e28c44d86f319f1b5994524e8fa370104fa7c1c5788f35d87175ba74a797d5564244c89c5c8bd76da40dea0a1c5eca3ecb7b6ec4a6aca451138bd7662ad)
(br 48
(br 82
(k 8 15 0x9aa0a53e0f554f489a2e83db42df0a46c3923655e9535ba9134d6fa41eda411eab688de26aa2deca31355594939376d1d48d1688f10447aaa7d23495be8c732c8bade8b0122644df68b82393c619667f24e292aa838d47246c978143f904af8d74a5f5552a863a1c31c8e8518e9728ec2913b2907aeaaba52caaedb4fa26cf70b34d9041ed362bc4f478d443b0ab6907ae9f4ea2dc8391e4d15e5b9f51a34c8db0c79aed2b6115ea19361ccab468659c63dd571744de62551f49cf739c4db1e362364db0cd331d1e08d538ee4792b3ec5d6f311457070a47eaa45c4ac1eda41c43db4baada3d545c2f0482123dadd5855f6022ba5156f1728a9dc6ec341)
(k 7 10 0x8badc79a46ab1361bd1d5585d4754e8508726d6e2bcf6798579ec4dbcc4d92eb73e9610cb31082add364b89b539f50abd08f2426f48d569511e39c83afd362f441d6e930fe5ba5c5e96e9b3e8cf19e5d1e6989a52ab5))
(br 52
(k 8 13 0x5758a8516e5ea34951356596e41ccb13d18ec44d9147dbe8939145b9f68aa50ab8d869c5d1f46d6e9d23650caf24ea58b88994ac732df62f49ea6aa599ab45b96d2357a236b74e91b2dc83b0b4526a61a748bdf54a45ca55688f0fa20eb75f9669d2d44686f43ab4a21073e8eab52068fa0e8d96ea51364292a52ab483412264285b6ab013e85b9f42101d1f6fa2dc7da2c048db22514fa094c8aac8a415291b0cb209f49a9d426c82a55a8b7059479663e8b32dc5918ea482e4435ca1db48d4d56f014e8899bc49d8e5293efb29e52a9b172d55b211362ad1a46d2a2367d1e68d5e8d8aba212aab2aba38c4a411365b8c42791b2084249302229713eabb4552867b2cb75a9130c38badc2fecaa6c6d3a14d11afbb6831b2ec44293a4511a91a3e49d4326e275d2d55b31)
(k 8 14 0x4acaae056d5e9f4850af5ea341756a950512368a3e9ea9d1962164e2149d5ba6a46a948f9ea2f6da49c8d5287d11320e933ead4ad11a4156d3ea74a35111b276da2768a2dd352354a146b511b4a8d33e92742a9452ab48215e7d28ab5051db4fa47dea9d2b4a34103146828d6e145267d0fa755a851147355149abd4be9f53a12a34cfa4116e21135d88d35556d3e8c54a3d4a556c8422651226313e8874685197449af439caf3fa4e752556a22e80ed4751464b92621457b4c827d2542dc628d5282bd1a510fb468c55a11b5d5156d11ba1117406bbad0d78ba268d8b71d463652365bd353b31))))))))))),
    (br 141
(br 154
(br 152
(k 7 11 0x10f31ce321e5886dc3e5231d3b5d2066c91741175b2867c4c9b6c8cf4e91394ad42fe3e226e73ce527184d9272923e9d1364e9e487a44b167b0c6d8911c839bc8cf146916c8cf39c71cdd621b7414dd3a244488e41cd94b2ca49d8c865b9cf31864db3e1ea70fe6c8a924e3e7190f52e52fb)
(br 157
(k 7 13 0xe71569929c71936c30b34c8cf2168cd94daa249d3654e42ccf61a4435a863356619f551874340d84998bfce873ec467e870e33e0633c5fd55432cd56b118e67a845da66166cf31d8633d6a2bea3a9b1f1c7434dd4f21)
(k 8 14 0x839b2bb14e4ce42cb1c651c79c7d4ebf16e36d169994ec717948929525622c6c29084ca246d899bd92250ec25869290ac4489628ca92b088114e91a088b90a76da134811f694899a4ac47d8fb588fb40d847dc849bd06c6cd12144881c7d6223fa35bd214e8948a3b0a047394e8797eb123f217a8cd2752926e2fcfb2cce36123e42d6e5397e67ac48f91f58a4429e3ea3a6e43d9f211f741b1b0c39cc3a19f62656619ebad9473a747d89930e523ed3b8140867a7467e0522364bf1cec319e7bd8461abb2958833b1c6794b61508ab2da5c922b54cc65b0e431317e0c33de3f81489371867f19e5fa44d9589429485fe0438d4e61ac4a1a48fb1ce811f6b1286c247cb52c2968e48fa9266473652c2ae8a4aff029d3668327)))
(br 150
(br 147
(k 7 13 0x9d881c0a63b90a5a8f0120391bca325ec679fca3a4421e966d97ec7c0833c812e62f4f50cb7972a1d4e63652a64be322aea1d94b19893730258d96f25e6535d10717f8119a56f2230f02b1286f23ec7badc7196adb98d343c932405229894f19e6da9c51e0685b0d6250d246c99e2ec81b3db640485a9d9a19f0345d075fa5f41)
(br 157
(k 6 8 0xa3cdc83907388f733e1743107af907a7a1e1c7311334367a6c4d901c0942a08cf13367de4d998aa45e6da406d254cbf52c73d9ecb19)
(k 8 15 0xb152448902588d9204b122e542dd964bd2921d176397ea5136abaa6a1891224b1aaa925d1b251d0120596604ab638715fd34143bc9325daaa921c438a86b1a68bca839514180962a522e30280d1ef21268365b687d99e3ed5244c0451ef280a44c0a52811132107da656e33d3639e86b1506c6cd0b1ca94a5c541b2840e54b4a925d0f2588fb90a9485901af887ac6874d7a96f26f5523229e1642d6f1f2defb1368cacc879f743b1b0c485763cca1d357e4658e26ca533c892a4a19368ca448148441f0e2eeb69793653686b117653d059a202b726e9b1b71921f436188c94d48e0521136b120f415cd3c1bd9a5c8fb30ef61ef7b4d8db548739b70faf93724cb736e86202b72a48cb3c548b76694a5cbdc8cb9ea63de463dc30e9a9b8d9a7adc4cd5fa6aa61c77b57e9e9b0cfbc9b2a98b861adc81aa4e753c5fc5e8331)))
(br 160
(br 170
(k 6 12 0xcd2e416ebf3361290d7c38d1f82a437b2130b2437910b6069e9da63651f62648f97e81848fb908cd54ca4104a1909465fa6224e76d9)
(br 174
(k 7 11 0x11f334c892fbd8bf28ce691a7433d1f4cd3a23f2750c71c5cfb2a6cb31122263ad24f7d4e851ccf5fc9c40d7e6dcc6cb190b726ca12bea1a4471aa66233c83afe4e36cbf9dc04c08492099a424cd4c9315c8939c7312131f3ed5329)
(br 166
(k 7 12 0x3358123f995a424b22b0e34669437907124e992a59a1c572705229d122b0a9219e7da0461926912853a12fa4a44a16cc24669022fd2649ed625e50bed6e244cd30db7312ea14f85a4485dd59a47d6961c0452e12425866690b5cca4285c11c42dcb98f9429ddb53a949b321)
(k 8 13 0xfb584a7c6490972508737911fa791f9d8a92464e9d1f661a4f01122205915ec734e91f9489d2a4b930c8fb345cd0e9e245010a148a744ee056115379939274048fcdd07253439de144bc67c9c49d3b48e356980db4668bf334c3a78b6a9c61c2cbb0decf23f479392750e7641471afc4892754b346da469b90393b0c8fcee0214a5c99b4f36229732c0c9cc0cee5258ca7ae41871f2cd2247eea36c1fe3e59cac6ddef0214e91ccc9c738a733eea5486ddc48fdef033b8c89b724d88c4b92844d8db8ca4448b64467926c4625c9424652221c9b2e467b35526cdd45ede66d97b53d5b50e067de066365))))
(br 152
(br 170
(k 7 11 0x1f6a519f6b48c679b2296528d2d69195345ebe9b0cf36c67d7e5233db2a91b661a124bd657d9738b8f719a5c95329303652c4d9bd8fb0fbaeca4d912eb1afadcc6b0222f5d117399ef95588b72d5b36d)
(br 178
(k 8 15 0x5253748caddb4ab8625c9425dd952d4f26c8730f2cdbdadab70b78ba9a4fea653e4727129a7c644ae1ebd90fa1a4e3ec812dcdbaf854ae37b49cb9d7c5b98fafd3cadcfc6794a3dd0f3ed6f438b95f287199d8b74eca7d247b9863dd6a7dd0e47752b6a68fb1f6392869dc04668a3808c48b8a7248b74eae4a1d88c32dcdb2266da749d94e7dc0467ac4619b6539134e92316efb80ec46dad4f248c9b196a56c8cf19a9319a5cadcdb54e9443c8cdac80a337953826e9b374ed3f24671a1f436185bd353f0b194a474354df64ad2750c93aa4a999f19a7e048b95754867c3d2954c7b95317292a9ded6e34a81295231225eaa463d0252a469b1eec187f538fbab97ab7af9490e21897250ec4ab901638b75a9e47de0489a445aaa64e33c8124cb736c678bf528f75bc5d531b73b1ef23a18db50c6dd4e335d)
(k 8 15 0x71d7d3b4bc8f8d99fa7656e877125e9dd2445c7ba6ef652d5393a3222ea522e8d1364695f14b3bd68711c65ca46e239bc9270f7a7a869fc5c468f7cad4c488f733cbd548a74da873b80893c8c55cbc5bc5c4eca98c76284b0226cdb2dcf25c927488db54e553a2a7990029de049d97b53f2a2dd4a468735e9e49d89b39a4657e9e915894b10fa7a922e55243d377b2972713a5497233ce253c4d94a7940c64289579da7e2fd1a38d7a1fc812c54b5f94d746789b2a6da93887c0529a19573dcfb38cf3af85fb0cb12ea38ebe43e66cf408cf23e679cf5f2b68091f40db47d9cf27b58f71eea9226849795484ec3d376d21e39f1f434989b17e97a3e45cb14bebe9ba96e30cb669174d972f7133afa6e334c387bcc4db9c658c34e8a7b34cb4089b508c35c962fb5b97b50c54d7d4b16f3718f130bf9ba970308b54c3db74d)))
(br 140
(k 6 11 0xa7a045a94b995a6869996b5a6776508fb368e9f9133893f40d75211863d4a5b2929ae9650d35d448639e5325d4c3224a7a74f517d4493a80d7493969808c3b8d952349)
(br 144
(k 7 13 0x9b99a2869e26e7653d5f1f74326e9ddb5eb612be8593724743bc8fb33c25ebe89a128d42cb1963bc8cd23fc924779b8d0d124257b26d0b57c528f744913235023dd7343948f544cc31765c89b668a430e9e47d9b795888594a5599f0928f136cd54998c74ce0e38cbd2ae862675f26c6dd0e2650d33286a7cfd861b71f55c3ee52bd5c96d2c48fa0f0b0938f88165d0c9b6689b2ea6dd0e774d)
(k 8 16 0x5555d147b6a1631c9da1dc46c889b08694ea84a4ad21a434b0cb70fb0e85231c224fd4300a947a8e3938fe8903a9919a9fa76a9b28cd0d244b0c619124ce3569a682ab0c619329b1b654912cdae87d9e4d922653e9b6910baa983a6c245ed742f6e733dc9195899eb990dba1da6aa2f76918799b2859c4cfbaedc4349ea13b3cd954b01388f519e73ef42df55536123d4f38d0fbaa943a6da49da4e7dd74664712a49dda6caa689baec044fd3bb292b3ee9a50c4fe3e959f70f1b6a31fd522a51b814088b96e1b5363d4fe0da3cadc36a6c4e9fc3a39c5bae4a538d945f8a36189b8991393881287695c949287816659b4d0bd3c9b2297321b743b4d542930b8fa267dd756329)))))))
(br 151
(br 132
(br 158
(k 8 13 0x85d9d432ccfb0a30e6a9188933ec9a35c358a5a1b2d0a8104d2c8d71970f1af2b49ec21146698fb9135125c8d911f9bb2c40a6ecf166c738d44368c74c97255cb9548c714663c2c94d0c5dc9c5dadc9bac25caa502252cb1024cb3c5db1ce34118e35e868595232c59c9e822e440b2cc70814c94ecfa8a4432dae24d434edce49ccb81857af4cb1ce55aecb77dcc46790b6393a2ec6bc9d5618f0b21eb72a742294a919e6bc5c32d6f0f21f2b0bb6bc9ec231c5dc5d2b18e5dc9e8254cc72ae62a1)
(k 8 13 0x1170c7a8d0467cc442d23490cf132d921751a0887a46936d0fb4493a30b6194a6204d40e15212264895229ca9b6cc6a21f61c6a3855b682226930519d838ab2ddf6126d931ea396f512be9d9882e527b6d44be96e9d366824cd2743e92615310fb23e7de7465e16a298a827123f2112647d9e2150f659f68194d348f87dc7d234e8a16c8c761463c8d27a8891a3eadb647da3e9d18e388e78f9235d91f67d466221f310cb85a44be89a4493aa1a484fcc4898cb859f671196a099d1aefba890f98a06535d))
(br 90
(k 7 14 0x12920685d0cb710f909fc79a5aaec648c9234668243d4b25e4243e6245c9794b2c6c87340d02bf0e650912c726290881a88e35f90b6389db3cbf31d0f2720221eb4db5594395140652127a8893aea6a818c8cf49d3f1ce8798c4c5b94224d27465124cabc8c95e899194853593881a7487d4662404af21f134c596196871ec81a04935f9131ea7325c439b64c9572763a440c69327d7e42c9f2658eb9)
(br 76
(k 8 17 0x35c81b2cb7a4ec724e53d5e49d49488c752c048f93a2bd3b19e63c9e03410fe998b5a679919a4094258d7499dd61e1af0f9596f404a9938c72c2aab348f9ae63ae432c626ca96a2266d747c6ca7e33606334b199c4ed25b466d3cf5202a8c9e9247c9ea9291a0f27a0cd4a88ccc4d17097a89630faa90f9e86cbd489ae4cda693717287a4f13aeca45c90566933a0866cf5615048999a52d44e236d5180852b1d0235c972a5271e7412de54a7f7121e9399a5492714f0faea0b5118f011669d48c645ba4e40ca8c647aa3c81a9852d45019b8cb282cd9487f282cd5588950444b5d4f4ecdb216ab202b36386d9f681d44a8dc463d05732d)
(br 83
(br 160
(k 6 8 0x1172d249d19a888508642b918e5c8bf20ec7529216b88793a044062e4ce160ff51276421e7338c8bf294cf93a44488aec5d0b9fa5a36e4ea9)
(k 8 15 0xbea9298bd45ccb4468a5404b144903350d78f8bf2e4cd35e1e4050743e4e3347f2dc6bc2c85c5c7da0231cd7a8c3c6350fa8c9e5a40463a0228d630b43e52224448f3012a281127809271b62fd4b2d416a2918c98707dd463f032333f137659e67dc3ca1a1e8cc9e639508f14a3196f21103a8a43315c883206871fca5235622bc9d0cb98a155226ab93d49384998d72465eb2115f012c5120e65198ef52163990f54a4ed70cb428851cc7f63a95024519a335526c8ab5c92d2945ebd4a911f529e602232b93d442a946b9197a8bb1cd4b5114b014088fca4206a280cb466a4f35588fb2bc42a4eb91722acb73990a35d2e93bd424d1258b3642291ea2159a5c87aa4e49e5a948d73d633514095129485885ccee242ea31924e43ea3354891f23f354a5621c6afc9c5b90657abf3f13781c7d191e64ed967dc3e635d))
(br 139
(k 8 15 0x286b0adb312d32d0aabdd0fab8913d5559f96d5364e8c893d85995a555948acac4a110b5894b7196e544c60a43d270cb6b8bf5c95e4cd9b210b9be9024cd0b49ca69a24f574cc589124e94a490b7989312deb22154ad90bb938e76967e99aa4879193367e99da67a153310d7449632124329aa8895c4938e35bac423daea1969146bae226623eb2cd24eb4ac2b8a94af8083ccf63253555948a5968c74b55517649b5c948bb58b345dabc7196224d3ab9908a4284b1ac844a84912c6e232c4f5237158632295712c6522ece343c238d738ce63ed3e57d973f196f72870398d7482a62244b94eccd27ad799959585052fb4d2b282adaa6e342fce3cc94248953751f671a3294d764e554aa9b3752b6296535d5a67e38c718b7a6a7465a9ad990893b642e9275e90b52cf65b41)
(br 125
(k 7 11 0x8fabcb3112e72164991355b5c5590f2be52cb16235d6147881ac66e35ea625d3a216b11ce8155b3427f132670b6b92125b2783849a3c9d4a55ebb19a5292e578d79691f35caf9985dc2c66c143fc1e4e13ad732e1eb71ce5b9312dd7a43d4742c9aa5b3312da8953296b90726696b5d76b9)
(br 153
(k 8 15 0x808d79ec2c32d059ec8c36cb733e1624459d3d6349dee79c6449d66a1865d44a16bc3c31d5e6b8cdb19ea9dc7c7386394b991575d5d42ad8e6bd44558cf2adaf690916bd666a36c8f122d78c82eea258d54ccd345c9635d94c4c7aa0a584ab9a893abc46521546b2d713e558712a4ca484b1abb34738a36397af5196364f620482c0571ab8795ea946b8a5409079088927562b9149a15854924e87a268fd4489da4a4a3f2d0b8a87552f74d89a1f291517aa6a2b25ed465b19ca8d71ae658b33dcc735f5e4f16e5c89d669073658e7b11e5c88d6b9949e9664f6268f91944daf57089529ea24d72bd229912c489da56117255923510c787a3f2d06bae4c754ea21c44ea46e23cec3190712c62729ae8af20ef52e4859668fb342063283b5e826f)
(k 6 9 0x415571519aa63031135d9311ee63d45563dd0b6dc9c838aaaee172124e4ee0236cf38c8cb81cb4798e385a0e2ec2dd7663c2e4218f071ae4a54363c2e5a42c93c1e7e26266c7c65c8e0741))))))))
(br 161
(br 132
(br 158
(k 8 12 0x11345d2b18e71c9d332b239e4e0e7dee265235cbf95a0493863d353b1af538f8e354e57510bd51c87addae16e44af53b7d91710a214f244c2cfb6588118e99b0c5ce9ab72adc7210c754532548bd5c8c718659196baadb61176dc90ab9408819091733442d6e45dcec324e819ce83afc7384c9fc4ce1e3ec738d045e66693818ee39da1661c7ea245c81c9c639731fa0865d34ab29485af642910e738cab65885b5c8fb2d6e23d7a42c85adc8bccc90c7c73a832763a84baa1e5d62630c93a9c93adc9d96ec77d8932eca773865c5e062ba9fa671727ec749dc731)
(k 8 15 0x8d58483d4449cbd6d6a3414c549161448a3cc549a88cb04d2f6a32910250a5238ea3415270b0517a10395544d9a0a92242a4d448982db45b89f63ac24884fc7d3b2f57249c8f9965ed451247ca14ed3a3edb249d512269d206d998871c852724250adb1f24238e4f513668230d4128450c9e92224a0a6241132c79215b93f47cbf49961a39c47d89338e3e24c51c2cfb65a06534d216619235657123e47d86528cb55f2482ed51251ea22ecfb2354d6c9072771f48d2b24291b66824fd2b48d412869208a8923e7d8b926682410c77d94b132abc4d176b8a331c91d4561505ce710936b91a33ad739ec239c73b5ea217795616828194d549d8e33664626e50c8c48c7e92226d95449ba4e91b8e635d))
(br 150
(br 140
(k 7 12 0x171b2a7a9132b514848590b545216b90b3cd87632ba57481c0a42b88c3296a2f506db03512a280d746dd96a62f3811b751a3c9c939e64f68e4046bd966a3135d20765a9d3c206ca1ef511ef65a9cc440c8ba793d4c85fa44a51aeb94c54e39d864c498d956b3b)
(k 8 14 0x12324e48dee6dc7c28cbb5c9c62d4b9116cd1b6d7908ab38c718e3a7b1e465bc6da924aea34d4ec1767a2edb64a97f4193c1c2663ea99565ca6e25c8fb3c146c38fb1dea18e94b3431e3ea3b0ec64853352cbcae2a8d5c638c7a5bd4639ee486aea5db46395694d8dae4849f33e770b04fcdc6bd4c4596a3dd32b98f8e319f4119f1f93c0c79851bed866b97e24630ca79d1a466a9e4f67698e1c7bb5c7d9664f5863d61691dbc42ebe5e93241e778b19a9a8c3a6a1799638cf2dcbf1aec30897aa4e8f2a281276365f6c7a98992fcb6a62f72f2a88cf98e0c26a6d55d876726b219b851d4490a247d9865fac4858c352cf5730f))
(br 148
(k 8 12 0x8cd3d17262a535c89ae447e9e2053217ea5334b98b96b4b22644d32539134169e5ad449ba328b8aadc4b14c6261eb172cab09028095758c4ed226e35e9f0b165bfa9e51d3167c4ea33317d9e83356313a68f519b41406ca17298c4d011eac59774dc08ce94a2d4a5c2acea99332d69b13416a3271659a87ac2e9a14f82a031f16e8085eac69a9ec5ed2306f54154da8cfc53e2644e6a19e5a86baee2f557a9615453523eb114f85a2e89668bb5f46b8bb8b838b5e1635ef2a0d5435e1620438ac3b1899b580cf4898d7be8cb42d79aacd54a23e7bd3d3b0e2a599a9e99d47e9b1723e35eae5a8db9e8f7a68d79ac4c1c6aa9ac157321)
(br 152
(br 137
(k 7 11 0x2ece743c9f93a5db1c2c6d636c79bdeba8b16193965b185c98f3dab95f595759f96126f0318ef726f3faec5c5667a172e71aebd32e9a57d6126eb7b16b0e94acb1663d46ca24cdb317592c29bc5ebb3311e3f8f34e92643c4da8d4b197336793b276c733d7639d62c313b4ff0257eeaa88c32d765274d99a81cd0301365511b660559c595fa99339bd96ba2747bd469ab5)
(br 139
(br 174
(k 7 11 0x40487d945c965618915e94a1c6a9d9438cb638a942d8e2bd3ccf4176831c775818e318ecb2ee7ebf20620aeaaf8e71873799b3462cd99397519e83818e31aed99f86bdcd5f4de66b11c6668cb266c75288b31d72f7)
(k 8 14 0xc754d8b23257dee878e381d5caf9c638d61bdaaf332beb094a416b2124ab9e4a95bcfc1c7792d7165666f63123ab85dade7eb18e340448ac60b6d1c65c9b2549532f6c4acb5920657e7f6d27e55edb61d88e31ee7397652d5c7394a5bcfc71973b0ccef33d18b939b12f795594acd857199d34938e73dcb1998bdae243d03b0ccc999a5b09a5bcd5e7a67d7b27b5758edb992aec495fd68d6de589b0ae22ae529ad5ecf6da57d3327bb12d69b2127e32e064cd3f27e93a077348d412669f8bf488bd4d93b52f0c57ccf99aae5064f99718c32f3992669fa4ee363854a743cb64a7ac46bc14c7ab25a9051c67928762549b3650cde3f6229682b8cf6c375))
(k 7 12 0x938cb7bc1433c815ac67ade9a172f32b6b310ac3ac8b3172c3a393726ef313e5bbec4d59e277612e4c79eb0e424ccb118630ec29d26ab995c3c9a85fc9e0a87c8ca0872584c70e6ea204408e6ba1e6a9a475da88879ef354e836de7331762459f0314e5aa66f72665659f0fb290f27499941cc95db7ae453aacc715d81d4e7b19)))
(br 140
(br 158
(k 7 12 0x153242ab1ae9db1c90a269d91f61ef42249923d5323e4cb1c81aaefa33d21207419ab345f8d744d3ba990b1af4f22f1349c85ced8e20ea720f2140435d0a8155a94a89a52278b21691cfd275584d6ba7924e6597a9120255ea2816393fa9d6499a064297a4fd332ba5666691b8873a4f5948d3ba88bb1654d69e9da4f0313a41ec6accce8221679c7c6bad2bd17a79d5cd2cee42b9)
(br 174
(k 7 12 0xcf19f4f1ea4e8892752381132146f540d84678997a91361c04b2afa9b927a991a1e4cd4492727493e045e49d99dc46793393c052249c8918e4e9139124e2d2e732d864cdeb0140d6443c9fb1eb2584c721eb9a38cf1765ed646d8dbd7d1e4e54d478f86d99b5326666d1c3dd965ed666e2f473cfe4751093a24998086dd1d232ca80d65234922eb18cd3ceb235d63818cf22ecd2fe4f41)
(k 8 14 0x2af214488180d64389024c99a54d4748d22224bdacd45490b91ee49e0353586b2a49034cd79406822765fa04991869115691a76cd122a9d66a224249d33be91f26491bc90380d041cf014854199d6487d243ccc3a98f3ac9039d8e7a0d45eb7527661923a795330ca9a46d7ca9234ecc311f4f12333528c318f337a92720ea3ccd7219f7521f81266a79865a93328d44ba899d4581ca96a910e793c06b223ee73cd0717e95a769bc0c35d22549992e461972912a6ea30cc72e6a333a08ca89db0cb5a8ae2a0a4493c06936518630cb7a76b1dd4619cf59505225487233c73ab3134ecc380848e0521123015247b981408c380d6444d4a6697361448a7d5c67af261a9f0f52c35cb9b0963a0cceca3d430dea811ceac8cfc0a45011e63cd269dc84858cf81d053b35)))
(br 154
(k 8 17 0x9d13ab10cf7a99a31d4a31ce75cd8463972b0d64b189d99a7e5b499de4a1b4903a490319a588cd244a12c6b18190b244a121eb19fde43661eabd270231ca526ec38094f4ce831f0d78789330d3353e2653e0e1ef3b27685b0cb929e6b98632d2243dea3dd4a35d736f2166c867c3d464067e33cd9638a77be04e62fc67c4cf518e53b5c7190b6bae52e44c8993644d876d20e61d64f51ae63956a51ae9dae57641d33226fb196b530e9620e8124485a762ad41489733d10b4cd3d1493723f3dd8885c7cf54eef289053a836d5e63e3ee769d21e8f90f9dac59b211ae53cf7ab9338f96d2944cb355332235ec29d1aeb987cacc0a025096222dee3ed791f7599f8f73ec63d3d4130c4d9865cad64323)
(br 160
(k 7 10 0x8ba3f3319e30c5d48c5dc1e7a39cc34a99b2726e99880c7c55c1c5f95283a3f9920683d464f050bb8f93b67963534b1d55ae2d467a7aa6c9c5b8912ad1637b5c5d9279e8d72f69ab983849d2235d4238d733d127be97d9ea9a9d1ea3ed4ad98b8fb5558519a705235110250aeaa6a760b21)
(br 158
(br 144
(k 8 14 0x18e9b10b2ee2e42c89a7b5c29a698f97ac312665869449620d31f4eccba6b348b8815a4c3d45718f8f3aba762257ab91964ed3642c34c5d4f6b8892c58624c38d34bee24b166822d4230d895c53b44b1c47d128f16d8b9e69da0435d274ed121fd4240aad4a1c638ee6bd2a2b4999b8c7ca38f78b8a7dcd5d3b5c9142d73b4d887bec85d3c9dc5dae21f6f08934aed2761844a3c35ea6b0a0489a4644d2753e2e5c54f2ce76c720e93a76ab5289f22ea69a445d8e47a948f8a8c7ccb4ee9a812c59a226bd30e5373245ee31f22f5729eb8ced73b116155e4e2e2cdb68e3a79699d98f2ae57d9b6d14bafa8f631ee71aa74f4ee1631f4f49c8bb360e2476d29e9dae4afb361f79)
(k 6 10 0x38d692849da6649ef2b118644e6691dc47ba1e1e440e664f610d78f9599392791d44878c7065b1e2ecd30e6645cc327e9da94cd54417a6c91732a8abb5993848d646399a61d464701))
(br 170
(k 7 12 0x38c6b99acb2843faf45d9862edea35d722247166ac444e8e91d447d9ead909361a26604cb6b9ea58c71a175909a67dc76a0c339a8c38e4695a66bb1ae9758923a891315653b5db24508fa2471ac62e3d483d666643ccd2c6c39b8d730c6bd3e477911319e31d8645535126caa2b5)
(k 8 14 0x14745d336758536bb1202b5266a9de44fc44cfb9faeccdad871c5d0f41ef36d13326693ac62e808fb879172ded921f01b6d8480a6e43ea69d90f51d3b27e87d66eb510b1528fb66871af471ced725e46ba763dd3b19e63938cb4ee1628455976bd32cfe46a240ea76b249d595d438e77851862457b6da8c147b91793865a6e261b3590fba7db5ae277592969d97b6d618932770118649a7665a2462e3e9dac59a4ec9d0fb9dd457249ccb4ecd924e5524e619a47d9ae43d87812daced649993340962cd2662c77129f6d8f90f544db9dae762224d7112c31ae22587810cb8984158465db5ae225875927647d62cd23e2685e9c5621a53a2f461c7d3b44ae48a30d3b23e5cd449d89361972893656b4d))))))))))
(br 166
(br 144
(br 160
(k 7 14 0x1852db510e38b927838ab85cf46388f9bc9334a74488499a53a47d2b9491fa891724f079eae49e99a49d7235c859f649cd741f0aaac2451ae48f83d4eb34e20f4310cd1225916e718fa769d0c738d46da46a04488691c484db53a2162ac2485a448598f8bdb67aa108d2c883a3542d9)
(br 90
(k 7 11 0x11d225114243c9b9880247cbf9a9a449e7e98a764af1230e6a810e3348f2d91132a8cf2e4c3858ab3f91f2ac9a95fc93664e89061a1245449272e433cb25ce15914c418ec393945226753b262cb0c52d0b29d18633e128940d4444889289272e50329)
(br 132
(k 7 13 0x13f4ec8f8a355d3b9ec2c58d7355e7a2aec79273d21644d1c55cfe2623e42eaf1399b5c8b8cf4ee1e18e9dc4ca9926b58812856f3d85b2c31c8fc9e7a55e7e9d88d564935e93f073639975f4ec8fb0d3e27a6bcfc449021bdae53c9d560bb50cf5335bbec246a25b90ba78b7a38a896f1f3ec6397f139f90b26c99ade2e1137d15e5bd2e4ee31f633dc638e7ea38ab32eb75466707)
(br 216
(br 92
(k 6 12 0x1a4210b734a74b58972ecc338d265b6b26d8fe1764e8914f8f88bb0c4997afb9f951989171f6bd47e6626d6b36e7654571969c4499518fa769682ecef5747c51ced2d18861d4449a773d4a50a81)
(k 8 15 0x95bec4b4de4d5f74f112c31861888149d426c91324efb102c39f8311869d404d99a887b0f3521edb9d85bdbc9718f271138b9873f1f661cd463cecab6d22644d3b49e2e226d7998af2769b13e5e96ed77d89349d352524e90b42a04796193b2569dbec9a902c3c090515e8096b24db24ebec8f8d79fa77170f24d512c3b69a444a6a4fc365f73bb688785afb4aec35916b31e7a808851a53a2bf1343c87aa38d18e49e2f3d1869a96e4da7445cbb61889b2d2d4dc05022770f1e66bc5db247d4f4cc4d95f9e93b1750cc42db1f9a8cf9da6666411d4fccb135718ecb5cd3b9e9272671f41ea216f1f43d1741e024f65227cc74a4969744a459238fe3892a404ba8109f85a4e5b66a69448933031f21f3b4b562cd))
(br 34
(k 8 16 0x39c7d3b4c45fa349899a710cf226c30fe38b5c405969b988c31363118649a7665cc441b688f19ec323e588934ea02fb136216be83c5c7da0e585af3303138a6a4fc9332d3bb6d3d9a13466ac49dc04aba76b247c8524c9da6c5ba74d28121ec08932149d34ab2d906b8c4cb7d831136cb8b84ed65319992718e871c6af0c699b5e9ea10e22f6b21fd0a1c46224ec31868bdb45f987592a85ec5c55cccfb1024996d4d53ac334a243b862348858c48589a949050a08f0b26c49add0236cc3134839f661a675133a2a2938f8ee2697ab11ae1e90b29389072deaca2e4994f47d0723c2c498d72498c189545f8832fd464b9c512b9)
(k 8 12 0x12b24efb1361e4de7dd3c93b0c2acc3449424090433c6f998d78b8af156cb2f5f60934ea0463a258635c55512c3c09a46798e2f467cec67c9d361a5556b871a855e13b131632b11f0161d644589aa7b4f24f176b86cb3c34b1cbd4d8d92255e2043495e9d9cc9da569ad2c34c9d876d0fe35c39d4ce227c99a4c3fd44498ca16ac4ecca41cd4f8f93349a769d1298f9f647c050214663d5d2b29c7d8c3859fc9691f858ff5127a89a0e7d8690753b3511e458976dc9d12cd0fe3344d1a4bd0fe5d4485b462694e86b98e3d126cd0d7a8a1502b9))))))
(br 148
(br 132
(k 7 12 0x4b99a992e432e7aa9026d9e5dc4cc6ccc5fb8d522666f51cb73ccc439d374cd47c1913217374f4fb3d8ca2bf6b19f4724c71ade6244ca3a63831326514789946a597e7b55ea20d299216a9a09c48994155cb7859134cdae49c61c7c8524dc619c937d93760428e167dd047dcc48f93787d459681)
(br 137
(k 8 13 0x5a4c72d44c6bf5726a5ad449b8b0a6258d742989343e05699a86ba2c992d55216f9aa8f810c3aecc4cd186b9af847d0258aaf8112632d5258cc46ba5651d7aabae6a30f0c32d45d96aa92e662144a90a238ae455d7266a66a21871f19af5263574085e9fd0f2635758c9ce4abacc858ec4b536298e644d99b5d3c8b92f624cdbaecc46dc05522c501b486d947549633118ef51866389355daeb926a4988154b36a333)
(k 8 15 0x3354e10ab74e9b232c66abcd7549722a4c31f6999878d0921289b3cd74e215cbdb0236f33951ee53d7483313020c39bc9d721c435eba538db35e665aaa424c5d38ae663511867d861cad0e30d2baba7ab11ae348fb53d2735d725859a52c4e952db1e7572146da4c6199a24d36cb98a047d8fba78c329ea90d3810cd99a975d989891867bd7c7dcd63f0119e9b94f31e662d51f2dcc79f8812c47194e5d97a63a1c63a6e4e52d3318ea5cfca5a7f6327b4f162207032761991504176b199a5aa5bd46926e969b67b937a5e05ae18e42a054116f939af5113d6baa572267374ac49d53410a9c0a824dea281266969518f926b11eaa7c059b0b13f7a972409674f479afc95b3682808d71769fa4ea5bd4b927a3d72280b35621535749cbdccc7ba67992ce32ce37bd766317)))
(br 150
(br 139
(k 7 11 0x85d64939c7792847ba6e49f223dd5f2ded26745ce46b2b12ce7b891204b9b28639c639096f22fcb76c95357c33d223ca4eafa6c99add63311b2b5a8e122b1286b26655b4dcacc2d3654cb95494b58d5909599cc56f7131e52d6f41)
(k 8 13 0x146b931ce3071a92b19a88f0e353a8c0c7d8b7638c3336a63ecf59bc04669c636ea630d8e5e5726b96738cb9b188fa77515254126f5995c2c8f8b5e066e59ca5d6c6dcdcc8caea24deb2186b1286925e52b526821b75338c7f17eb51b70b818c709b8118e81322a11c6a4ab2b11b679a0671d446397f4183c9c8f881ac4d99893380aa22dc7bd25692175933240942524a158e04a7c046da4e36d6f312624c72e664652b298a07021b6c347d466e36d3b42c98aa36f21699e6448a0236e6236ea337639312247dac49993bb78db9bd457219480da41cd62808b1ac4ca5cd249d8dbc2927c8d46a70f))
(br 160
(k 8 15 0x2766b6db513643889bdb50250a741ce4f9c4b9a886752e165b429133679ce71284b9548a917271266812856f3d2d2a59094de0638d514ee6653d519fc143ed0599933afadb3110b26ecd9f8b799c04a9a969d9019f95d988afc0d3f9b9031969baa50b57c6b9b2b197b98ade671727e19b3f858d78bcac1c4a19e99a2173d2fccd1c66c976fa1af7b27c5d52c9eb34952fed61733d13a712856e18630e0650a773d1039e8e3b6d446199a2ed7e9d4085faa6db0b7dae062ddf671c247193d3ed6f17988544a7264b96199f1f11f679870b41c998fb8fa2e83e3c5c98e399334f8c7a791f55e1683b6c79af630d8eab88fb34b999ade0b27)
(br 154
(br 143
(k 7 13 0x1889b7927436cf727e89bc84cd25794e9b291284b69035bcbfbc90f29f27a48cd17e911eb690a7b0d2211d534dd9b49d8ac4b78db9b8bf6390f1f713939ee53c4ecdce32aeaed4e07312e636d677a93748889b5d7217266dbca92fc998cdbbb5c42d225c99b3b3d6f22d49b98f0f3dc4f9f653987039897d2266397d18b3430daeb99ed44618a7b0d3a44cc3a99133dc89cfd336391333c39b0e6f01)
(k 8 11 0x1f74f2b2276c25e6a3372c29dcf46066f4910ba7a925857532e7dacf519e8db186cf4f46d95f519bc3c67a92508cf5270219cbf1765fd25595889d95f3d2675b59ea3070d7a88fb18640d4c292cdb0951a9a745cea33727a99ae61e30cf71b26697235d870f0d7c0aeb4f206a798699b3e172b1634c96a61a9e284b94f47aa1eb12062c5ce7ad44285ce57d664e21f5d3ecb7a0693b0c2853ab598999334b918eb0a0239d635913a64466d85636918e5cd1e49df619b3d17361675ae59d466713))
(br 152
(br 137
(k 8 13 0x1032af17206fb0814da4ec314231ecf36d5f1b727549992e72b26f7ba8ccc38e063de2e43d277d96b26cb7c3c5ed9e5d9c7276193726ea8acb2722e939ee332db9bdecc88f771ac35f99ec487a2e43df626c47d0258c9d863dc61a74b126f7b2c2bab335f2d66dd46679513799887cdcf74d95b38cf726f65186b5839cddb6aca74c58c36dab2b19384ce1f6b21e6193799b6c93d66a265c7ba04999c76b13a58d644dce32ae66dbafd749390f24d475486397671c9c67a6cb0aa65c9c6a99e843d9e71dad47a88811cc30d029f4ec241a428896ca18628a4481a891f19e7f26d3ab5)
(k 8 15 0x3cc38e676b51c81a02426be8d2c631cdb8781cdb665c3e961b70f4150117284a035f999532e5eeb721e38ca7c489ba9c39c24b5b690f38ebea9067b6e6e30d6f4dd722058e4ccb7beca3b8e1233491122a92c60a31c61cce0223c32db73731e5adb75319ee381d44998cf334c30c6b5a7461ae61f2b053b6e6e30cc72677926e5c933a998fb1828618db33cc399a74618db30c61afd3b611336d94b33cb161cdc3cd334e8db5894eb919e7d96661b1e1e2ec30e0a9bc0c61b362dc5bcf4cdb7bece384c9c1c757548b54d96d2dcb7d7e1e1535496eafd5c2ef625ad8d5d7b8cb15dabb8e12176cf2f4f319615284cf5652c6aa38d47b98cf82a6e9b1867190f38c65bdcf3bdadca995661961799ce415c67bd7e664ad03256ab30c5cbcc6c8bd47b8c9ea8e6c861cf4b171bee4f17))
(k 7 13 0x13f2b2a11724c8a950933b8913102ac97327b09995a4b4ae4915889d90418c9c99a4e49d329109193d66a222e45cfb66cac31d9a30eb243e562862f338094b27e206812862f331c6365f6598c34ed0238cc72f54327157408d74884fe3d6b2dc61a04858d93991291938cd0bb7d2df6b19e93196b710324cbf618bf32d9e2177d24d6b4f89998ecb5ba0414f6f2fd8632cd7678c332d26918fd46133d)))))))
(br 131
(br 154
(br 90
(k 6 11 0x48449953156cf2ecc735951aa8cf31d1e50c4c2658e4b4af679032ed7f270cf4897950a0223f870bb5cd6caaaaea33b)
(k 8 15 0x1132bc6da42cd13655b5c93a42abb3c9db1c65849a7493a435338c93946ab67893942ab63ccc9099e49d7e49d2363d04938cb799231b72744ebe48d2735d5655cc74de765e489274938a23d4e3510938fa169128493c06ba122cd32c81aa6d71229d956c7a78c74ec23daeab99863d3c8fa66d71af27a0a2c85a664cd6e11eb10ce90a759a42d961ae52ae49faad7647c9f23f0524f5f23f3b27e5daad8efb266409c625d569b89eb5d6e126b115e96d45415c89124e858fe448af4ed444d96eb1668af16f4b5624ad1fa8b3423ea64ad2755a6e91678a8b8c809fccf2a2891f638e3e9d63a6436dea2e4afa78c79d866d3d3b8c8910f39b97263c3c63c7e5a40d0f958798ab99bd54f266cd90973575336052150481903a4891adde4488f3359646d98f1f0e363976fb23e4ea7))
(br 160
(k 8 14 0x10b27ab693daf93b0c7389733da88d78293b80c7c2ce38eab5184c8c23f3d556132b1ea7190b5593335d1748d8e1af1f0c7a8c8c9dc2d732d0e3aa93a31e7a27aaca9ed785885cf4bc8b2d9b6847b649d424d7216b9af88d18e33dea6ba0446a44b9a8c844857248c47e7b2119eb1ccdae2a7334fe771910280867d44d942501b6871b3cc70c7b3a92ccc66ca2028736c91afeba33ca71c62accf479430118e3ed6e2fd57092966c8f3abc867a35cf321667d8c8317667ccc7995755d4e0a48c42e7a6d97ec72e45d99eab296ac8cfc9afeabb8e5b27)
(br 140
(k 8 14 0x6b973212428124433e664588f539274cd449d923491212ca3e479216b8658cbabd646bd4d3b9992140c81c9c639518f9af4f18e8f8ab6bccd162ae669ae48e9f2126663d1f90dc4abaf2918b92717293a3c93c7d4e0c7b8a4432d22669723354952d45333d2664cef24de025d6e24ce9220291ac849967acccea3651272468f59e0244d011ae91b887910b5c50199857cce2e24d1653a4499a02c0a06b221691a4842d4b3d4fcbc8cd47cdc63a16a3aa633eb333a8d746b90b49c67cec32866a96a2909648f9b8db4cc5dced8e3dcdb2ec6bc2d7224f5912240c5c6598e9bced572d)
(br 144
(k 8 12 0x9108dc29349391a891729d080cfedaf52b231e662349bd4eda123334fd3782d446ba4e49d5e54ca122684a9f8f65849a8f092a76d1176391e32e6ea56c94f29f0b10b6b83fdf485a959a2de9f5329f478f8fb0cf3fd445d97d2959a6ba9f0b49eaf3d22e2bf178997966953a795f8496b958828c7a9bec5b6a74f2be58c5c6695ea72d67e54c8999b0b27ab71c7519991733c6cdb49faaf5f1596c962b7133a3a47519bd5440885b5ce32a25bb1d370d7ac96ab92e88593348e2ec70fe4490250aac57cdc696b2b95295f2e57b2d)
(k 8 12 0xbd5a4245a1aca8499ac48bdc49d8c74ee4f5126645d9a2ae769393b49ece45c55eb327479332bc67ced2750c0489a4e0e32e4ba52cec32ca58fa5753a89270b78fa57a150c2442ece509238292349cbea7aa184d2436e1e53e4635cb71769b8ba164fe4e17b3b19f277184dced5942c58943170db9d8cfacc9e6e29271c9c36e4f5915193cec9d8de2f53b4596a19a7f225332319126d2235d43176386452235c9b58943171493f8c75b8f731d37231c631c63d2e46257519d8e3acc9d563345d19b650ba36eca38d7a910d747ee25945d296a27118e52c7d974b3d94a5a8a048f9170a4992e92349eca529275eac5732d)))))
(br 171
(br 121
(br 140
(k 7 10 0x892644a6ba27537548bf5ccc45cd040c5122753d5cc84459ea528579b8419124cb0d3a23ec3126bf5c9c4598ca1fc37b0cbf558b32fd3a29cc35ca44a99ea9da26244489bc9ec5d412d57e2ec9e944a0c5c4ea96bf24e99977592a2939772d61853b0c81bd461a459e81)
(k 8 15 0x4c47dcfc98ccc9ba525bea2a0c9c5b63e958bf2de6e5052b4de4f2123e93c8c93aa64846c916539873114b3d948531a47de1d5b5c87dcd529187314e84a586b7061cc6523ee4296cd46d93b61c9c96a5214f66c38feadd466f0f16193867c9e823351f19e99cae6a26b1f4ac5073656f0a49cf6422ac93cde5a13d5263f631665461f4f1673b25a0ee59b34b930e6e5067b2794c2c9b92323e91aa48fc9e624c49d17eb94accd8a72cede54c9d239ac0c618fb30e624850b263279e8a7acb5117ea90afb79532794c4c7b881276c257d3349dc649d720ff3d27f5da98a15045da4ee30f55ba4eab969314b48990b3f96e2ee4f3d21755908f527a4fe9f7b131bdaa4a7c2c9ec9e5317))
(br 91
(br 139
(k 6 10 0xa7c3c9895e5cbdc4867e12f315294f4fc27abac74ce1231c3ca6690a7ebb618974cd724ad3320298d0461ab699cf64ee310687a425654711f4b96857cc52716f96d6461d3e7a4f4a92d32d48682fb)
(k 8 17 0xcd3dc29f274ddf7211ea6bac65be46958b15464e21c93a932da0861c9d019e8c735c63cb5334fcf711f969ee9fa1cad99a6bb3c33e56ab9a91f1c67bd3c8fd8cbbb5c599799ba665466a5265a404b1ae8c39ec9e524b4bb9f695d5419ecd30ec65aeda93a9f3d90c2c6b898cce3e3342c48585b0e4e35ca893a58becf7908acc84a7ca449df6719ef3591c14938559673326259cad237b8cd3dccf07199b5e17192a69995f95a9610aaf31d279194b575211558f9855566f411434919653ce218e67614939089749d433d859ce48d212a3411c6174cb2563e90a573d7dc2422d6635d2610329242d76189313d6b9cec30ca4eace561acb3172831865ad4db62430b12699424b51ae58a16c3a5873a74b90db9895d808d72435595ca55391896b0c49b5c61a6447e6aa3aa75f2f5f70f))
(br 155
(k 7 12 0x94c4c8f9ef0540c7d8cf82a1e818e763c81a05591c7233fd449992182a1e81a344f9298fa46a911fa09092131f9e87bdc55129f411466695281948acd44a196c2c27cc32ce1e8295f48e073518e1adee2651f3f979252d747d1240c85de53147d4e3dd9f19)
(k 8 15 0x918e73fd447bc648ca353522e4ecdb264de22e4c9be7e226993f9134263e0ff334fc2c8ba823f917485414693f20b1f48ea212e95cf5214b6169ab8c45d359587aaa3312a2d78c842d449dcf6422268fc2c9d933191327f14a42a968d638a8a6a7142c45dea8d1ee7f718990f748d13426a29a9c44f67e35e3e67c2c7baf23de628f8996bc649aa266b9ea8d23e8293d4ad134c99e7fa9a0484889d544bcf6424f65a44d1a3dd1348cfe4866a21779595510de8ba2681cf44ed213590b6ba24991ee2c899a26f79884f6ba0632ab11a6c8aea6a41548553d49acc6a2a086ba94f521709227711526ccc485d042a933989ea556135138835a2489a625990b8f9e4c0a66024d425cbb85a6b3d2aad913d85a6a79908429775121f1914631cf7429770b1327a8936baa461a2647e1244c3b19c93132a96b9ea7f1ea6ba350329))))
(br 121
(br 140
(k 8 14 0x9d0da4e90ab913a792a62bc9d549722349d17a4e8cab92667a8aa89266a22fc9d146a919e99a094414b3d274f233a3d4969a91c631865114e5a947618c5132116e3c9124cd171e48926442cdcae328af33cbb2fcc3131b5ac33719e33d3244d4ce6224932ed721643cb0cbf4e9c45397e6193130c7b89a44a7b6b14f2cd7a5f94b6195c1fd86659b839b0cbf19e5f9346197f3d10b61a251e2fcc35c8bf42c7b9cf33558399455945c2cca223cd224d32cf0debf4ea44bca3e04dcf6665661ea71fc93989534ed1336d76274a344c93a1c5da6c98a459e40c47dea5c8912ee76a727b1750496ad57e2a30f49c5067aae9444867b1723e29f7515c8387afca5aba9aa7b5911e1cd4e44931a995694cb58681)
(br 139
(k 8 13 0x85d65795c42ed862dcab66a4eb1284a9956718bb336ff4127e998f5b090219ab749d6227b2d4fd27a0ca4ac8af0d289b3471a97279e8b7312c3968bb27ecd2db6b27ea0dd45dd86ab2115e43d3f6197e0dabb2bc5dc8494c3c9b9965d8a155cfc66885336f6665534debf335b887adcaf2ec1bd7643d4e49b2c87a064fd76c3162bd4d895b342bd7653af42ddc699a52a3b0e4e19ab719a5fa7c932f55251c588bfa7a835d25258d551b31)
(br 137
(k 7 11 0x4ec5fd64afa569bd546193b26e93b0e433d1964c8aad452387a962fe7e1036f19aa90cf30ede54d44509875993833d122ed3ab515e5fab2c390cd426a992d6a20fe812c42a97252d461e5449bb0cb5908c1a9ea9cd54b15f474f64f2921e4a55e1975d4589bc3d4b0ee9bcfc57c9d8731)
(br 133
(k 7 12 0x2a3271722cc5eadca793d047d8d99ba7a33e925bc67aa4938f8b530d514ce57351277190fa99592b258e05710c393d44a5a76605715459b7f24eb8dae6e3dd572d19a5c8f518751388cf19e5394471a08cd24d621365db342965ac319acb40ca44d53b8f93b95867b34a39425ec9ca3ae2adcee7b21)
(k 8 13 0x992a2499519ea829accca789154cc0d3e8261c7fa8c9c98951619294de833f0a9b34a3aa246cecb6aa3278f8c34ce625b461c9e5658ca8af4cb2853b24e53dfcacada5066b6b5866f211379993745933230b5c9d4fa0951969511332fea233d53539884b8c34790353187370c6499529d0b4a9d7eb99a8bf17e9d2e4ab17f3791c0c5464e4dcb920461d44a116e6696f61c9d239a85fa4f3717a93ae66227ac32fc5b527546b2545279d9512866b371f62c6b227ab1286925fea353968cb22cb08fe24f1f448b75893d4eb0c4d93b398b74288d4ba4ea728e26cb749e6eb5909694845cd44b1186fb1619a8c3a88c393cdc9395b58ac33d17b3ed55596664584eafd86144a924cbf53cc6530f)))))
(br 176
(br 144
(k 7 11 0xf5212555b21ae02415359490b4c42917b099e9e47ba2e45e162ad3d4d5ae42c87cd5f68922e3dd17217792169ed9cd63dc899aeaa4dc85ca48bcf5ae22f3d9893f26b0f45df6811f62dc6cd7c95c2eaa14a899a8fb43c9dc5e7aa1)
(k 8 14 0x42cac98e719573509b3c9524cc63cf5422be4cd533d2667b933cc8f6b6d45033113b3889fcdd33408d7099a8bdc26f832f6a260ebe60e6b3389853d5d9bccd3f8585513784889529c4c0ab70129e7d8d78489535d9a3dc9552a04aea6a24f060e6a90fe813d93b53cc61f290ab9a8afcce524ce624a61226b511af334fe164d428d54b31654d53d54cc44d5ae4f6aa30c22a9e624f542810e230e6ab3935aa9662dd433787cac9d90f99881bc81ccc7a895d949c5410724cd4aaca05ae1c494aa4879e566594596523de6ea912967873498c389a062d5754d4bbaa75d7ba06631920638d05509699583596e81216a1406668c81ae7a4accd2ba09132baa08bb5750309948932cabaaaa43ca72f67b3f13e5e95954d366756e8c9652e73dafccc4693b366da8cd766317))
(br 155
(k 7 10 0x10f2172d27e4665296a0421655cf632267292673d4b4e3712b2b8a929a90f53d3b96a849687bd7cbca6cb7aa8b6a2466ad3293666a44d199ec847394b47d132671767884c4d2345dc63ec999c717539176ccc491a4238d230ff0b99894c2e7f41)
(k 8 17 0x42c85935519065993b99c7c87a172121285c8c85a631726698c4c40c48cc485a625b45b9c50ba0c263e42e421478fcf4a3cc62647e462db214b45b94fafcc62ee31137b87bc4e9e48e7e25c8d207198baac0d7539094bc0cfb44c80a26c714e31d3281296e38f94b266cd257137b88190367a04c7a394123f2d1ef2126309a791f464ac9432d10b9ea67210e340e5aaea67318b9354050b424989ee35d0b2650255c652118f2325a9093398c5e7f532669fa122770f21f4b22f331ea9dcfe02112898ab813d489b34899ea849c6a233d0917a8bcfc71a268bccc3fa66849e487a2ed99888fc2c8fbee82554aa89b9e9e4aa91f9aaa289908a5c7cfb26aa5935b4abb811474d6aa42d359ec8444d4a848f7669eb5113f859f741117848db14f5d8794799cc50329)))))))))),
    (br 151
(br 88
(br 150
(k 6 10 0xaf17493b6d474d4245ae57af447a8a8e8af46d9eb7107a28fb8e922d31464b8fb39d7a6154f21e8bcf4a8c1c8baa33769ae47d937226e247d0ba89370e36929329237a12877123e85d44eacd)
(br 154
(k 7 12 0x2c64acafa29eb0f206698313d59a34d7313113a283166907334b77a8d35cc9c959eb1b1aeba907a2c7433dea8e92724ecdba86bec471a67614068b4921e4dd2b47dae0c4d90d75ca8626293b12df618eda444d9a44c66a4f49a29038e90f40d1f21eaad257351)
(k 8 13 0x34c80dac69a4ca7d1c6cadca7871d88cd2dd47b0da469a3635e47491a65e96f510a8d14915e8d75b86117b69525722d6cf2f6033d1ce24d0e27b0b1a71345dae44c5ec5d5e0bb6b24edb51c8badc51926bd7a9850bac517a2768aae9848590f628936989734d7b692aa4cd5d89d45726355d3d418cf54915d85a3649e276115789dc48f96189d459b2909f698a3166d71f695a362e4b3b5afad3378b335ca79f77d0af699af6b2e8a5da5490a1699c659d8471d468e35c66d2471d464638c4b8976291354b5c6b8b583b4d261a74b28a8bcac87bec67c6d6f1d)))
(br 80
(br 150
(k 6 13 0x10b2cccf0899ba462de3e8bb5c52ced1d0b748d1b45d4a8e97aa6d141867ab924e8e887b5c9ec9d1d168af3650114ba1a29734929ed093b6b49de267a35d1d6cda46394546cc26c8d0984d9eca9b41)
(br 154
(k 7 13 0x27b5d1b36f6b8cf7ac3c29666a286143c5cccede4b8af81c4c89c6d1d1a63edb231cb92967a62c9c35e4e43eea184c5404d9a2d243ab3251483c9d1b3091f46db34116d18f3d364c58989e98a6cc3c2ce671347dae40c81d863b69)
(k 8 17 0x2348586991b134ad1b6c98a3159553513610b70e7531a6b922eab22685a4ec7c490b694c55d4ad97daba8a31485296ba93e274233c6bc2c4b8c731485196a5ae9ad1b74db7c3c87cac4bade286d31af0baea071710bc4a9a146fb27b0cf48d96fb08d0cdc62c7eba43cbaee57d9e8a3c3d1ba6d24ae8cfc6883d74ea1d4a6db46b98e8d6c8c74ac69c5c31d4e6c99f279e91723f5d2173d62d04514f530893d15b231cb7add0b21693d0442d4b499ec0438c49d8ed9226c235c18f5d40e162870f5b90b93d867a217a1224d0a034515d859615bcf69235c6bcac2948d639455bc5c65c6c63c9e83052b638c426b76fb491f51e9a05ba5634d8da69202d5bd3545266429634cc69c3ede3ed0f4b8b934e073db88f70c733d33c698430a24c6a9235e8ac510f21f094cede34e063236f213b15146998f7593cf6c31d)))
(br 128
(k 8 16 0x91b5d13226d91ce28c89a463285a945490fa2a762a626b31564d455c654a11e7111e691564ae8a96a527d282948c234a3455a1552af21e4a48ba968a294879d9518995eb51198d8738791746d2e46c46d5246d2f455295e5142cc5999c735493a42c3c7da8c879f691abc365562ad67276badc8595e5991b5b8b316713123270732dcfa36d1a42abd522dc5f0b3a2c4c93a1c93abc9aa456acf21e48e825bc55d8e668b88babe9e1c76f22e8da5d4b35cafa285a9576f2868525e2655caf22e8d8d939e26ab10ba094738e665aace4ec71ae7a8f593893d44a8db6325c457db471bd46b8c742a4449dc60e2a92451e9b90b49d8ea59e8aaa9af51f435d0faa863984a99ea965231d3758d6d53d3b49e5abd26a43e8a464a2cd62635e4ec5)
(br 160
(br 166
(k 7 11 0x8198c63a3ce7196be93334d6f1718e31db63ed6f270b78f9f71b0f52e4cd5b8f56d94334ca19a78f28a9324ea2ade2e1eab71a6d739cdb17afb84927336372924e5590231caf2cd8f4993d4aca7c7c66c6d275bc148b91fc79075b9b72d)
(br 176
(k 7 13 0xb73ec67cac858d39e8d750ebb17063b4cdb2ac8598eb39e86bcf54341ebb271f68baaa42cf74f6bb2928a30b09948c78d8c7095b4d435c95e9318e4fda6a1a94b7abaa5ade2e18e52cf469c1e4f051b24f50793a3735093b358a4153a388f34d47bc158d2da46d0b669eb5d308d7236cd4d55319)
(br 186
(k 7 10 0x93b1c85aac69ae4f51f7452da2e67aa1a935d0d753e3e7191f684c8b64699d49d95c14b69639988f2964e38cb3e846b9d55117235d9a9d82862d8c5aec6cd1ae579cf27ae834e669d7ac64a1b2231d039e8d7a48d753e3335)
(k 8 17 0xd692b636a220e8199a7154549c295749efb0917d93c649390b3d6136d133b196d1cf63669ea3164e35c9ec9e535d2564acf55b6134524e6f6d2a28cb216c733493af4a8da549c29495148fa94a8adca2a325ca93a123e93daeda2bcb935ccd49d45aec142ddea5791f4fdae5b59a5264f3516d5ca92a19f68f8c718f2783a06644b72ba7128b6d8ba372d23e5468a5bcb6a93851f77d9e86dc2d0321662c8c81a0f271a71746eba3ed3d2668dd548d8719ed765230b271ee4cec6137659237395f63668c52f5572bc33d66e79389d7ad7632127a8e14b1aa36d5543089ddc9514a57aa49b35d8290746c8dd55450f55b95e5a89247cc2cc9b35d2faaad466a4f51f1b28f95193c1d0346c9ec5e5bd9))))
(br 72
(br 168
(k 8 14 0x1b2918cf8789b8e2cf95d14678d76ca562bc6db1e3e2e45ed74a9878b931e4f3d15e35d3726f455257a16655cf493d158e66c14718e3023d92c94f38ce234d7231c40c4a6cb8c17a59c0d2771d3f2233cc718e5ee44579646795e711a6b99e90721e93e445915e712e6da38c69e3c69a1c87ace931d19652455c74cd2e67a29c57ae465ad60e2076b3ecb5958c726e7119a63d2485ae69f350cb8e8d991a4e49c5298793cf61647606173070a5aea667dcf61f2d14e38c659a7332d4d63dccf4b8c738e8e408659ac81196a72269f8b9335ee93dad4f9e9131c73f1496bc3c5e9cf27ae8638e3ecaf4cd828c99aca7a5d5d2666995232d6a3dd9a32d4b9d1722e97a4eccdb893b53d27d68cb8ef665b19)
(k 8 12 0x14a5cb5d4f47463a166791db4c246b91d5e8d72f55232cc729ebd52c646b9195e8ab216c752d248e8c4cf6122172d29b1da4b645983191eab0af69acc89a12a4b1d4a2149eb1cb4a32a4b5d725256a753129a893cd69233d4f3d5051eb351a73d8ca74b694da485b5b349534638b92cda654cf63a42c5a8eba10e241e92d92665c90b91a3e2a62f3d9695d0d6b98b3ae97335e7e4ec5cb365a45e1f3d0c79ea763371))
(br 168
(br 64
(k 7 11 0xf728ad91eea5334a2a528c8d78e843c754e4751955b1494a8a5154a2570b6688ccb4e7938d921c69a946cb5ccd8e865d1465a3e93cf483c7612b71b22261247509439294b4d352ad4858875a8c553862b5c41b34ab9f556112b51123eaac858cb7b9b6a752b1c639c618e97335264250a1ae770e38ea32930d78ea32859d9133de3e47c89c752912e63c65ce34e0643d0314f6db1c83b365ab9)
(br 56
(k 8 18 0x5b42dd530915e4bae44ae528ca946d95e598d624cb92cc65adcaf4baba3168a829135166a2273318b098e8cd57633b9089529333dd9a2759e1f469c758a20aaf6386b98e69a5c499a66b15e556ae8fd1c94d7572474cb126d711ed313acf0e64bb1d6638c52a563df1ecb21e9bd5c8eb9d1f5b8c42d7455762657616574678cfb7a064accf54d1612227614ac7da274f38e3a23e71dad4f23f5d8c857d148fc749ba94b99ae74b6837a470924745226cf24693b1d5e26685a47452271d12ba38de49a47095994520f1d21e73a17095bb649b91e41d9a42d66364a53356e34c7bb357216e57c1c4bc658f2d03152961a291316f89d1489a965244c38e068790f89dacfb15f4f8ea5a4ed4b49c7b91354a9693dad4f15e2bd521ed7632bd)
(br 48
(br 140
(k 7 11 0x2bcab38cb31ae32d6a35e666b166c6ada52ec3471ee9726632ed6a7865a94b90d3529736b3592f3d29e31c65aac42adc99abd9a5c499b2ce747c93d246590f49d668552893a14932462ae9ee72ceaf47d735d15e34d6e35d8f0516a53cd7528cb6695715ecd34d732d)
(k 8 14 0x10b47c739962fab9c489d21f373591f43c36e1e8fb1d2e39d0faecf45e94a2164e98f6f2a61e32ccf95a474521e8f86ba94cd2e62647c7dabc7da26b93369a59d135249da1285e168a1c74516f0b43eab2917a31c65af54a294cda49852baaab34799c6a5948a9196bd196c7a2c1438c9383907878e329f3d31ebed846996a87a0749c4859ae4a5172d32d46796eaf0fbb0aa4d638c5ed260a38ca7a2683d8454db481b1b49a3869897471ae21d8a8f9ee6f1725d15293196b71aea54bc74878cf3369228a66a3b494992343d5728a87a0b49579552e4b3819038fcd441d4a6686997aa5336922951242c8fc1d732d))
(k 8 13 0x17b194b481a9a598b32d437926bd2a55e2cc7dad50e2f4b34ccfb53daf1d0b22d49b966cf2f4c7578af314cf31d0e41487dbca91b263c9daf450d7398fe312a3c750a0ff1d0de2be0aaec652d5e8e351482abaaaa8b294b5b22266ba8b354153a7d0dcc7eba1134d576522ad1f15663c1d2b8e91315e2466b3650539dbd030caa9a28c532cb5acc6cadc6c952d71665ba1c4e96eaf9ec24cea6a968fb4b4f71a76f52d2717a34ede93a0642e97891f8859133ed09b79cc84d2c57a27271a70335909233271a703a3889cd481b4c9d91993b1cbdaeae4739964255e42cd339d72639034d52d13a4a6c25552d5c8ff1210b3f90e2283d1fcfa4d4f736ae49d23ec7a389aa743dd1f8ca349488d8ca14969f6ba274c72160acd))))
(br 184
(k 8 13 0x11b11b44e1699a8f4527a35ca795285c4d3daeca4949c67b92652afa18b45b58a59ac971c71b5bc74d2913aec645996e918d333ede99913a395f50cc2bd48ba169fa1f3d1372d33b878b98d8b5c2c5b9b27ae268b551ee8494f21e6bd84c4d56268f8bd9ed76525f4b7e345cf3ac2da43dd292270b4516628e06316de3152e2bcd333d525156e2bc9766cf4628a9498e3196d93156f4d8e865da4ce94f6bd74aea1e5d67f3d8c94523f8d1ea7b94347cf5498ff291a67a8b766cf4669d45ea249b90757865addea8eb665a71)
(br 64
(k 8 13 0xc721635d0b8ba56b72e4216d94f71252b2aa6d1429d8e5b8d35c830ae4c71176ca7a4eade8b0516e668cb31d4a1c57245cd293b44ed30faa9093643ef1af5a6871226c72aab7828d73dc8499a5ccf455c4ebb292da5b849addae529723ecb97a96b1af0f958cf1b2b52e46cb1e2640c32d6ef58d8e336487972f593cd49a9c635c5cd146bda58a635293173a14b890d75baa45bad2c5429eb1d085ae8699538d8e8933d66b19)
(br 56
(k 8 13 0x334e322434d27579135996ed918e5796642d6e9d113b7a8e33cd9a689d4cccf2ded9cac246c859c4c5cc5d2bd68cf45c59c9efa274d9a68af424a518eb982cf45ba4ec28b32bc57bd4b7ae46397aa59e89eadcaf212b93d69a45c5b94a5cc3c9dc6eaa42cf71a6579725ec4d3daeca4548ea448b31ee93af67a1ae7b99ea92f6524f45497b6b1526f1967397b4720e5e9669312b4badd8b1d0d96ba8a7a86b8d76798eaf1b281accb98995743e5619eaf1f6d9938fb2cca52e636206c58ecd452ca5da63a2f46396e5ea94ceae6ba2e46ba766b19)
(br 154
(k 6 10 0x36ca52e4d7266d290fbad2433e266ba8a35d4ad90b76694a44d4955d728ea4c33c3dcce26575471a7333de1e8ca3aaf19e8e90f5cc0c2bd7210f0f2e4cf5986c9cc6da377b53d6ef5)
(k 8 15 0x16d21642e1f5d22e628c52e833a2fa52a54a0ba852f71245c47c3cfb13b5f206abcdf5a2a48be9493dd6fb3d11b1f70fc693a49d8921f991f68be367b4d16e4694a7548d29489af71243c87dbcafccf2a45e9b45109d28fbc684290b5e9277a99a43d1752e95bd1093ee1e8b957336178d9e87ac6d0f266669eba5aa86dc3d172130b1a65e94a669731310a35d892a54a5ecf6bb290932dcc718ed9256f718ee31c747a29272dc6397b6d24e5bd146396ea518e31f1234edab99e831cb752963426fa1ff0ba5216aab0b8d0b99ea275d94c141a66599f474cca6b8f1a5b5125250f26f099485998f271967f206d314eb717a7baa67a5ac47afab59bc848e3a2d1c838cba2a12b762c74ba8abccd758ea0a49c66b141a9132ccd75c893e748552ca6bb19)))))))))))
(br 141
(br 150
(br 166
(k 7 14 0x4d4a9051de4ea6c869a6a54de702911863356e335b69a94f19f35c08db2e4c4b34619a666e06925e6aa47ccf1a667d3f22b105ae46f236e92a120e7a84ee6ea1ab77952555878509b2f54ed63b791d4dd9e14361bd63f710f74d8b761c046199a334e24ad5341)
(br 216
(k 7 10 0x50a5d5d40c83a3a53e76166bd93972f730231d9150923294c38098140c97b8d9c12f01528915057231d42db2da45d1f7a86d1745919522293913de3a1f6c334d72b123e1ef79645223dc85a46e2a0873a6cd31c49bae2a497562cd)
(br 196
(k 7 12 0x17919a67b6a2e6ca75364aa947a7a5253ed224692b11b2a11ea51752b6aaa07b89633651d52247c7d99e6999b4958943810c3605225e4f55087aa3f792daa29ea66d2563a11ea41e8630e323d63e1751f23e7514583a3f6523f8d1ead9488cd3ed1f589453d4fb47d437116e879963de4e3d487d3d27618f733e7701)
(k 8 14 0x852945c9d489172a2abb2923e5c98b47cfb94da4174b1e4632b89492937130949186c8c65713a9b2910416691fd4894e4485db5355c8dba4d049388398e87b38cfa593b5185ba95b7010a52e5ee3d5466d91d18e3aae4f50e971d2a6aa1286476d2b89ea30d69b696914f6199e33da78128b71a49453d602b116e3661e3f8cd47a3e3dc36dc5792923d4f7336e26118647d7229f79467225e453ae70275296d9488cd575554d4b28cf9ae0466e85292da477034923a335eb715891d3d41636547535c0927309916cde49ad254246458d3c5b962f51ef3b1ef271866d9ef458092b1871f24e9d972f720edb33683d9))))
(br 154
(br 160
(k 5 6 0x232c714b63ae463b0c85937a2ac6cd19a5860e36e3e33cd995a9327)
(br 80
(k 7 12 0x11d3d467a4eb5172628f76399f6b22644e6e839eb5d0cb40d27a3ab6fb113aeadf330c7529ea112c732ccf317020ea19cc8c08b92794ec722687b4ccf3087749d45474f5295b37919e1ccb9628c76c9623168a7a8cf31d6514ed931467ac676136c536436ac63b6923a20f1d49d362dc82b1d4a34c62b1d7349)
(k 8 16 0x33c4cd9a829b67b8cf18b079d89399c99dbe9277033d6a59c4eda529132a68ad919e7b8cf83c0c678f76694a41d723363a9317b2ce1e838d936d6ef51b254893196c349c49c74f55b8b7528a536566126c75c9c455865c1ece33d03364b7b2e6e28ccd3de8631e3eaa92723f799491d1868ef154d1b36d1968ee4555b48a2b14cb31c43946c38c90f49cc741c5a8b963c4c57d8e32d9ea30c55b98e44c9367b345bc140feab6598e5bbdec2810f72269393acf59893126ab226b36389b19f19619072331f5c8cd2d41b6a75c96a7519e7aa4e9dc8a44524db38e0e24c127038fa4ec323e93b6ce3539ee34c699fc71d6c499b27ad156e1139da927708f89b642460e95c0c28d9a48c7d9eb1)))
(br 142
(k 8 13 0x5c46698a184c5508f733c83b652244c67e05622dc91284b1b8de43dd3333c5b99f8d26f793095f50c67c9d1225747196b712ba392649d6e7112a2556ea1256669ee816286f20f472dd6361137bc85bde54219b79488915e72222f9119e4dd6e27f3bc0b23795894721ea7cec51465da68e316d659ccf2c56f370f7a794767cac5492b66ccec253c678e33356f372d65bccee34d28684b1a59d5b50cc695bb4d84e250d452574d30289a567ad85024ac67af57928644d7b613d563291293371a3ed8a19e71d2c2ddc66c98b674143e96e49bdd4210f071e70f3dc83a8ecf066cdd2bb78cea1926b758979287911c6679ef711a667ac52349)
(br 140
(br 160
(k 7 12 0x5ec9cc5af2c6db48f89fc7cc7a78d393dd4276da58d4b2457229eb9b094f4ec93971a5f170247d4f302528c5604915cc9eeb651964a8f76690719a7d24ea59b666a3f1616f053dc93d2ccd24f75586f20638105d6694b5c984a962863d3c65d7c9db3d67450a52e68a39c5999ef727e67d2c6794962b6e4e11e9d1d52923eb1b159b5d)
(k 8 12 0x14f41493d74939cef524e41482d75870112713b5cdc6ca49d815c53a49e029107f28f7db0ad221f015c449d4fa185e78a8129f619de046069f8d2e369b29854fc44d870124e204fa529495c99b6129e89dc6bb291ee678c315779308b319ec34e8c730c65a94a927454aeac54089d98a52d249b8f593a7781093bb8cfb59494cd27a9abe33e77b113f658c74e8b32dd5249db9724954a4b6d256bc519e93a6775808cf57d6b4cc858c3afc14bcace6296632e662f4b739e562f5792ae5eb145eace4f470872eac33359e31cc59f98f87ceec345))
(br 148
(br 88
(k 6 10 0x50c36d8689d35055744058633e27450fe2de2e8f97af524e9da9a3d68aae89d1a65d1b462274d32f4c245d4d514b0d555db4ae433e2650d55958cf56e3ecd)
(k 8 18 0x2a6ae6997b13166aacac938b9a6aaa82bec8b89373bd48290919a1e74f1b77338c3a2aec29058a55d7954d9431752a4d74a7d54a7d363e2f4b1b1d27169b2a8aa6d2ca37d9172e482b0ccd516574123e24e2613ae745dea1ef4312f13a28b72a497333d9aaaba2ccb712b598fb49d6e5497a7d2ae739274eeca31d7ab918e5ea94f5b08615d9b2abaaaa9b1f23e51bec849872ba09c46d8cf43851af4b32acfa166aea8a87938b72f44e9a45193a3c9f40e90f62d1586277655754d10f549a44ed46628cf549f49dd153632dea2dc65af47db0c89a4ec752c04c88f59f9176146db8b79a1a7653ca7de505b48c56168a5e6ba29eb9334f5227851ea44d8a54de69a4245571231ce254c4c82a9a43eab2b296a6aaa82bec73bd6c22e43898a54c7c84cac63a9651bee8226c4eecb453d461a960281))
(br 160
(k 8 16 0x2bb1f26ecf16d577b2a6cfc38e3f750e35b9ce2a5469527630ca91849faba2ceaac50c240abaa6a763e59493b168647c61292aaa8ac50e2a2a7656db169959f624ecf765758fa8a2d31fae943a6d2c2667753e3e5366e28c6dd5656cd1860e25d1f57203aa766942549c114a4692b85142ba93747f636d21671d845091f286da47c8f0fefb2870a18f6d0ba46e169247d61aae8447cfe41d267b8bd2c2cd382015b54e54d94a292734d724cd9a4cd1f61de4c218e699ceb74ec9da9469c9c0754a498c0cdd275bb0db22e48f93b53956c70a752926c318eb33a9271a65590b53b1c66a1293adcb30e3126510e91f38b0d3b0519e18c7198e8f1669119e82a6e4e49d3b528a5a545296f0528c8fb6d8701)
(k 8 14 0x50b1ccb27693b0c9b93a4ed278081854a99a7693b1d4223ccd58de459986286da536f62e4cd30d6ea18bd336be34d3f57e763dc69c5d4d51e561cd7f1fc85a8f4f1b33f20e80d7e4f611334ed6369276b48b5c2d5b30682a9b470892d68eb2cec594c554cccb2caec251d3328e91a66712aa5ca46e3092564e9b24dd3bb08c7808c750899ae4c33356251cb398a59ceca6c9c6d92b3320ea3cac4defa3157d5555d2cb05c892b52d672774523f5d2fb05d0893a776518f0513bb3d36c2a1063aba9d3643a46869b6d4bb8a461349)))))))
(br 91
(br 166
(br 142
(k 7 13 0x38d4543cf71f67bccc2f67a3ee128293f4b60f511ae3ed452e537878cb38e0e848cf19a95bdcc5b090f41471c1ea2711f6718d31a66bbee1e3ece3838d382ac46999650d2d28a9383a1225442cf62e82a84c898a4f5423ed0f27a96a5707a8850a0ec51eab3a0aa714ee33dec281)
(br 150
(k 6 9 0x4dc9fcac7da56094b15460f2707335c6924ecd1b66bae6171f0d358850973456d9ee256abae2b12059b0f07d9848f9c4a9a094230cd33ed6317)
(br 139
(k 6 10 0xf723ecda08b095f2b4dd33a2c14a5a3e42c83e15555c4b2a9761998a5cf54393c24879ee35c93cf462945659456bb34b1bde821439ec249e9eeb93d6c230e0235ccd5156329)
(k 8 16 0x6066e63cfcf70696b99a4f57242cfba2c3c9e9852978113a6597b61297519b9618790f7dc241c70b52d372e6aaa933312a9fc1501a090b1967dabea1cccd9d2ce08e25cd442855184973059e89ec3c13f208e25cc2d5f50e82616a309406520ca22e86d72a2405b64f5973f4ccf79ac7c6b94f7b9299f8d729233545b0aa33519a52c66d8dae3369ea2ca61e21e80ca44e972999ef358fcac6667a4fe966655d6047ad846cac5519b8f547d6f7d8b14f61e1eb6154447bed4b1ae544af19a67d8b36b78b354c3c57a93079a86da7a11f0b7193d838c37d89d365cf412964dcfba08cda4899dbdb12a5439ed8459d4318f6da089f9ce731729f9ed4612584b92c3352c3451f6858619fc9535e3e83d060b27))))
(br 161
(br 88
(k 6 9 0x12713f858f51c7458bca45868a47d721eb1742e524a6033d0a2c3e5638cf74ce3e91cd4668f51ef451a6b9878d721ec33347bae6172d0e393a7e26d371b26ba3c7dae61e47c6bd460a24f3d5162f1d)
(br 128
(k 6 9 0x12d12b8bb2c36e6636e7e4653d96917a2b5c36d3d9f90ba28a34f65af51ae1ae63a94f59ec9c9e89ecae8a146a52d65a42e6639e4ec3)
(br 80
(k 6 9 0xa34143de47351732d2128292dbc9844d4f27b94632e0ad9146a4a8a8ea6ac5071cad275a612476e22670925a82c9e8243d2b0e384c7482c9ec33d)
(br 160
(k 6 11 0x38e9663c7c94a6f172972b11f6394669c8c45ec620f171cf1f84ccc4659af70953deca38ccdae8e79e8c513a6cb9ce38491f29709839198b91739cbd1af1f3660b272c635e0f2d)
(br 64
(k 7 11 0x19e62d147b8f793a121b31717252c2e8b2921e669ef352531d2532d27e27f095143361f35958d9938e74d6323dd172168bc265227aa7266e327aa2b163b6128a28ec335ca7a8a9eae63249c6bc2c85d546cd1466c165242c61c650f969070d66ccf4839c6a3254cd19666c163b51)
(k 8 13 0x7b8fb8483d68b3d3de2f2927b190d32e53319f451b3759ec74838f7878d7336172d10f82887d153d4d6564ad3d8b905197454d6323d5171277da2f09948a2b3462d2d0522e2161f3d8e8b2a4f052133d2cb1919a7a99635e573510b2573d84ca48499e43d8b1d38d84919ae54d456195d668f742e52216b923e4a632cd9691f5153d84894a8ad73360a1865cd9491d1491cf41ae5ed155585ca48fa1e838d7252cd19ab98ccb439c63a14bd9e91f66c748f92b57529515b63352a54e7b0928e51646424a551652334e38ec14c221291cf45c99a42e8b1911f84a8aaa91f514a582ca458cd785a0e87cb48398a23d076c99e41ca371c74e351))))))
(br 171
(br 139
(k 7 11 0x809814150995d1455656999274cd055096280cf484a664047da964e91d045150221293cf6c23dc71bd51f24e7bcf682514f78091f2672b58ca45147bd84e24a499d8502508f758c744f571508f53ee823ed632d)
(br 132
(k 7 14 0x2ab3707f7d95331e160d7d0e2485d054242c9535ea33d15d718a9986a22e5434927a35d5d4f66e2aaa9cde1e4f4a5b6c4f68240aa2e38fca4878a318ee3a0871d05497a9f62ab674166f231c625cf54169e9b9655765235c3fbece339c52c3fbed33b290b2e93f611c64fa847dd467a295470c2f557693270cb9e887cf54527b29b0887d84b0ca4b0d15022172921f454f6a32b12753951879cf1d)
(br 130
(k 7 12 0x2029bc3ca793f9b9ae2aaa2dac1633569d3c6ba02c387cac54499abc87b0c4ccfeadae69e30ec6545af1f2669ba3e3de57191ee53ea247c6db5ca4d8e528c89bd44a12c68b2314553e020fec39b8d79ea5620cc38f93d256c387a468cc9c3eea2b09424dcfb3dd631d)
(br 140
(k 7 11 0x87b349511d87d2c9abdca795d4d47bca6c27124e2359a38c99a8ef7266858cb3ce3b3d308af35ca2a9f6f49c97334e3511ae39cd75192a42e7a7bc0433cd7a29c679933739237b83095255b8c79b9e4f410c335d46475012c7419e8f54a865c3d2758541a5865c75ee81)
(k 8 14 0xa123c7dbd46d962a08db2c692a8cdc47aa254cf45857393a667bcacb9a7f1f1eaa491f4aea3230b193a7e53caecccc0aa29a949aec9e6e29765574b2cfe3e4dcf7958549ef412c67b2906692ef535d638fa464dd3d1ae7aa9231e7b4111ea1172b19388fd44b195cb49b8f54ce52958cf0b5b3a5430d1e67937a793f3d1aeb19393f3ecf78fc04619ae1629d1ee812e6561b761163495464e2de93d464630d1f2ba42e03279e858d3c6dc04668db9aaaa6ee8b2b0b16196679ac693cdc9396230e033d9493d3dd71102a11ae3d68a33572b11ae5490a4ba4f51969753dca9962a8cf4b0d2e3b0f)))))
(br 131
(br 150
(k 7 18 0x26645b4cdb24f0b1a6fb19a7d9b6365a649d1d48d3314317504335a63f19e505964ada7731a6d919a285a6973987147458c9cca4f4cd40d147b8db3090b9e90ba889fb4c699746558ae4858a233e821853d408615086bc8e02ab21642cd950aa28091d334b958cdc8e90b6787bc8d333f926c7)
(br 142
(k 7 10 0x53cdd2b1a671cf53519e429ce548c749d4434e7e4fd234de8a49c7198b3d4d6c21aed92567d19ea925693a89c427f3d69a563e869cf62e1a64bcf52b4d526a118a4f54224e7acf6c23647d1aea91e695a4ea28119a7d9c622da634e4651656b1)
(k 8 13 0x36d234ac7bc9c57a561a72393cf493933163171f69fa1e918d38bcac406c2a8c9e8a47c95a67171b23668a3678a367621fcd9b0c9e83051b613b17958a35555d9184ad955d9394b19f2ba29610cf8bcacb49b1a8c7c6cc9e7a4ccaeaa250c7c6da4727a4c2487885ac6d715e8094bb0941a8d14a8d3e661536ba9f33282a8d164636caf28ab9246cd9b8b18cf34e9625667412bb532924f55e5ec8e4f192921855ea799a283336b8d3314b128a5469f333dc3d6f2a4aa30f9196d21e99b5cf58f8b5a66d71ae3de1e91d165634ccf051404b13b9017ad246d9c71f0d331d1e34cfa38d724dabc9e8d32ac9bb788d808f73ea864f35)))
(br 101
(k 8 14 0x9eca46ccb51d27b1910f5765245d3748d2ba28f79aa5a812124cd059ea6a2be5a215058ea8458e523de5a2973d23e7dca5234ae1252d2b8290b39ca2bde33411f695a3e15f45829ee48d179ec0452c95bdc52e12e38f83de532b87919232e7918c730c63a7b091eecd859237dd445794542e5a0cb178ea3246496c5e8224657d14c333482c76a23dcd912ba2ca466a3b5122e7a987414088bc7542f3084ccc7acfcf78589ae0c6534ca78782061f3521f372829a94a35ca5e2c6da2cce3218ea5a0b372964de13338b89b93d51e667ba7f0b26a55482d9466cd68a27b359b96353c6294baaa7b0994c3c554a5ca5418490f2be8b179582869694c5d371177bcac4f55266917a5cce3b61)
(k 8 15 0x29e23d51586de22c813394f49cf454e7b37149515f647e6e30cd3292b15867b290f54091fa89433526a948cd4f6a6a293d9bcb47a94fa0aa23d68aaaaba2c4939e8297376ca9252d432719f2b0fe1fe7f1f9a894b3d4526e52da65ec9c47d629ea96c323e2c536cd96c2c878cd9592b2f4a11430f938a0b34a0b0e3e2f64623e9ea92b12845ea6f6127b518ec147a9ce498a7ae4af30ca296761986a22f52d17b6128a9e99e6991f61d44e21ea9b9cf450bda28fe47c9b30e6618a615ac9e8223e96b0c73b14cf40c6487ac61b33d938d9a28c38c9371a65093f58ac33d1b3458e8cd20466aff412845158666ac65b17))))))
(br 121
(br 150
(k 8 16 0x58a96c333c61d3c91b347baa31d1ee66c9c5e838abcb530ea2a08cf36d6227b5119eb1328d927a6d99b515049e99e6dac51e146c340d145e84aad50229615eca6ca7a91b88cf2cd424ec93a1e4b21f4736d622054718735a8cdc09b2bc972e8df6b2a2a54d4db398b52d6b13285899b0f42c5e987170db48927a8c651e1eeb540d4c5291f16719a8a825147a99a49c2d1758ca42a2a7a8af76590b2c59a39d86ab)
(br 154
(k 8 15 0x1b114483dbc67aa52b4a4678af94a571310f6998a61c6433cd66192f1d18630d7240cf75983eb3ccb13ac3579c48e881b0ce393854b2dee3148cad59e32c899365d1a67d29c4394ab507d7baacb919e28e3e93b0f02810a72967a2d4ab2e4ea33d235a5194e8b94ad1d1b52e4ea2353b19166334b20e8fa5cde4528af2adb349c0a44898b92be0628aaf66c7629c5c9dc67abcce2cc67d8552499274745759e47c7323d96af15e52b0c878cfa2acc5999a61ae4e22ac7d2274510e3ec745196a69ae42755e5c956cd288cb24ecf29c66aac67ad44bae4818ce1dcfac3408c319f1319f1d2de5c9574f166618b5e08b3389739d23a918cd41e3f7910b93a3a919538fd2429d865991f5ccf523510af1862be7f4f8f85c8b982c7c67c1e4e28aaf30e3247e474110f15f1d6598a49da62cd9ea1)
(br 148
(k 8 15 0x11f33cb3286c312eb91668e972c517244dea828f52e4cd9eaaa43d1721f3d297554143ee1e99c771a1872743d0521f1dc08c333493ae6ba1527d3d4a51ea6190f5ce34628c58eda45997252d74e36128a7ba4e8fa1e33cd32cc5c92789df4ba5bc93c4c6995f17a38cd2bca2c4db6334d39188bb4c55b3526b1082974699bc99a4e3a44cc3a290f34d722bd0b668d333489d1459c7562294706263de179d15e6999e61c64b28cdae8f78ed8487d54c218a619727d0c532e26c2861b9ccfaaa3345105be896379271d186a538d44303654f55d18a739ee0959f458c93f3dc61c9c93858669bc69c8ca2d1c5ca4e2f4102559e65ad46dae466b0c93b168a0c3a3a8b19ae9814146198b3d21f552768ca269ed76c24148cd145be1f552c28cd76a219f0b27b190cda2abaaac5e8281)
(br 140
(k 8 14 0x23a99ad461a94c511e10eb56793b6294761d1462d74549335a8b310a53a6c428ce876292726caf678af21f1d69829caf2e99c2e4baa3d0d861cd0517b6d1871d0e61758745146619a6b918a619a63f95e429134153a7d28d4430933b4aba1849d576c2152b30e33e94a44a7abd1c669ae44e94ac3a89c42f4b919e6198467a768a4cd7163692186b9186a527487a67719e92739c7b9c649acc9b93a4757a5796acf2669d835cf68a89b2c9e99ed30e35f4ba29d4a44e8ec3a8a445a97d49d8a33c9d32a8eb16c2aea7a24eb91562a63ac528ab514649eba47451614672a7439eb0ea28126e9d8cf7a93361857b3cb2a7abd1b6a38b99e8a3a1c30ae6bac50ba4f502a3b0e4e2a423d9e6198449ece30d6630d67d8aeb512ea61a744ee4e1857239ca361b168b41)
(br 142
(br 168
(k 7 17 0x11f1a67f23e8f14353cfb9e89b93a5643d05998d31a6b927a99a3c95b8ed65d17232cb328913308b9388611965b1c7631c4b3b58b52e4e323f1e6f14e28d1f9f8e393a5640e66334d31565ab2ce3b58c32d71e8117d16266b36b8903c1aeec7d3cfb20f6b9e9072e48138e7633d1395a669303fcf54e8fa66718b3488f738ce230d02a51662cd1e314d35c95623e65abdc723)
(k 8 12 0x62a8455a9e5f6a65f54f54d43791032ea464996b24ed2b1153d894bc494f58c62d2cb7b2733cc90f4fc9fe26d21fcd3badc4ab840d5f623c95724ea5cc8a11424094bc15b6ea52ed361143bc8f71a769408d32862790789152c4de48393dc4e142ce7a4f4d3bca46e241c6c6e2c09752324d622bd631c46996229caf258e337dac7ba046299e9da7a99a4c7ba96c34518a38f1a3156918b7d10f37a462d2e487d854247c8796641ed65d48c9358853cf493b65696347ba7b71186364c23ae0487a4633cba49ac52349))
(k 5 9 0x7bc8c41ec230ea32711f5a5495894248c61c9ea218727b0cf42bcc33363e47cb3204db51e4f41))))))
(br 131
(br 150
(k 8 12 0x42c4bb34cf23a93af4859ee49d9e49d4b698d333c8f578d311ecd5887150444a3d7b4511723d5e33d6234d7b372327b8615486f52942142cb33d5e4acdb4d4b9b356215e4db2c48d5e47b4d6aab12e999475388ba164f246a1db483588b123e931270b16225e176f2161466d175622ad0b49e643f8978586d27a6517563456b91f246b17390b2c4c5a6e47d512e8a73e90acd23e4f956d76dae4918a5558912e485a94f79e89b47c8f9fc9314ab52ac85a4ea76d8a73c8b9302a5d142be473b47546214712048590b8f9564654e57d459ac7)
(br 154
(br 99
(k 7 12 0x3153b33c30922ab2823359629c99d86762e42acc238a945ca452657c64a897950551a28a8d3e66314af87c8c5c92333e9e42d519dc7c859561b677a49519d8db8f89b1f49715713414795090513b1357c9c22661a892250844cc351244a1c48b51eeab17255a4d0224471a4d2f1d)
(k 8 14 0xab15691a3edb34c23ea22ada6af14e2c450c8c5091e57914fb16250a8249ea34928a8ea4da6464b4aa253e8eb112e93c2c6d8634750f4fd471f15648ebaa3ccdaeb90a14386b54d4711f2357ad44657246536898a725e4e20650a8c89a5c518934bac4a2a3e47526a912650aadae49d2311d55a47032464fe3a9326652e3aa169844d2eb91f48714693a6dc6c51338993627e3a5392b48c4b923190a2489431d5588ca46e31422463291aad5e14a9723a4068a9ba1c24556af5ab2c49ec252d1f4ad2780847c9d1f476a2a09275392b2269d943274745151d54b2d562457351c81cac4889b22c9d7a9432720653a9f1d11f1f58903474106322848f8ea4e87226915a8cb0d7454dc26d5d999378ea322d4a193aac93a3ee32568ca4e8fa755ecf))
(br 140
(k 8 15 0x13a8ea4693831e3aca893b2b1a6119a9d488c531c6398b3319f27808a715e3e8bd34d1ea195762cdc40e2e52e762d430ee68eb2ccc9dc9ec34519a4cd7a50c6dc7d7229c8f5795d80861404da9729117a4754748da48999a2952347d2280d76e33d18e5796a124b580854e7a4ceca54d3b9118e5ac049edc523490a5bc9ae247451031d28a919238eaac9da4e8ea9d8a4749d276a727e9993b53a958e246d310e3993748d56cb1c64eb3c49ccd276469db1d5e49c6ba4693dac9ba46a3d3c29ef744eca5cd47a2ccc938e34ce8e35d2791d757244c8fc9c9fc74a98c77bace6dd1499a4f5d5ad449ea069fa9e2af232c7336b821682e2c6db389f29697331ee6dc8e8a31c9eb4c69aac628cf5ab6e4f41)
(br 142
(br 168
(k 7 12 0xe71963ece30f6c7b58c563c6298f6b49945a38c752cec638c5296e39dc8c39c73df4de39cab408d332d3b226e733d260c5a9a4c4ed0aa4aac65a8654a7c81b9ed631d4a3dc879efb12bea49b38991cf47d93d699c66386f67c9c398b5408cf1ee6796c69d3556093b59f6d739d732b)
(k 8 14 0x4fc6cde4b7a8e49da42f6d258d3f49ef29119e87a7e43f2234ed2b110fd88e3c490f28763cc8b5e26d37112652a8e45d6355d27c68cf49d6f18e67d8e121c4c3a84b1b4d8434c9dde5625093fb885cc3d09b0848aac63a7c589eeb993f829b26f27e38d3e73976d631455e4462d850243d091533b2a671cfd2b499371c7911c684d868f4d14740967335223149da0491b48f73147ba0b3719f2b49c678e3309021b5433db09133358518a5aca55ecf42f67b612f22f4a70f2d39ea84b28b99ea46e226ca32ace336245ec2b8b4cbea8ecf58d14c6a7a2ad2b50c63c9c67a6c2e4cf9eb4c65a354223e93b8ca1d4c67a5693dbc7b8ea6ce04b58e39192652dc52226ccf26e91b4d6349))
(k 8 14 0x16a6395f1f2a27bc8d2b19e438b54ac9c579624cc9989f93a3d7a48d2763cf431ca91b6c54cca1cee3e9595111ec5554a5d7428d8b6d9186786b5758adb1c6872564e2076114318a69d862f330b96295231ca9488b9172c550d4225ca731cb92bea31f0bd508abb0a8236ea32b15e36cab33e8238e77279e862dc5471a73d52ca6a8e34e2f332de6da972328219f17b08cf36ea32ba28e313d3f91b1f4acbe95d2d5b69192352c9e93091962a32347c34c9d8e13366742a4a8493ac431e4f615c85ede45e997612a232d698bcccbc8d35885bd5ec732ea3230cd2f6c2a4ad32b0a15c97a2ad615458f27a2852d435cc7c5ccac42d563ec53b4d725ec9e8305)))))
(br 101
(br 166
(k 8 16 0x1091af45050d867a31e0a55450a26a5d85012830599c5c186e353e822f4364e22faa72bd135115f059ec7c8b9411b34582cac57ac22d5422d52247ea22ac71a7c3dd231722e47ea22d5225d09d946a22bce23dd222349b509bed64ec63c5c9f30c31d4e27d538f4090f22f33117639c6a2e3c9fa1e8fdad265a481644a5a8a99d849998f51a3c74848f78b8a98785ec74f538821e8a849eab529c85aac20af2a9099c5d0f3dc9e44ea641d85021ef0b2af1f0f7212d3be8b549c5e820d247e7f813d42a58b45808a299b131c70926687a176111384a8b8523f91a8ca43de1e3361653e3e8b9514090f47d17498b56d89bc3c66c2d1747e8f2d19e2a5372a32916b2d879815442a5ae639ef332027bcae264045aa849125666d463f35)
(br 161
(k 8 16 0x1a56d1f480d14a0b353b26a12f4594c4cb0a830929e4090fb090f39ea31d2324668a4f59a43e7628ca29433d8e90f36c9384a9c478e34650b4b9052de9bc3d3f1223fccd4e21e73d14859cf291ce8fa1f3751b0ca0a46476c24752d27e969cea62323de576112296dc4c7a5a95a4751a291d7191d0c371585412fa96a47519b87b984a591f519c49fc0652bd14625d3f8993f67851c4dce2c2334a799a6f031ae4fb4c48a6e95a5e2eab08fcce2629d33859474dd1f818710de9a9cc4b90bb0a3c8ccde1e19f295149a90194c4deeb3089a1f3711717679132270f45d2e4cc972127f7389a88194c4d3b7bad41363ccf43f94a50c4c89a7650bdc62a8d7a1ef294749b93f4ddee4ee1f191199ec7c4ccf2669ef175392345c45e664f51d4d5339fc4d5622e9dbdc4da521ce33135a94f227191ae7b91385cf566c7)
(br 176
(br 142
(k 7 13 0x41421def1343c7ba1e8b8c52a487dacba44ce745c9edf453d568b9cf6b3798545c94aa68e26ca9528f74ad331eb0f499846291721ecf3dc93548f7528a322652d2d035e9c429d4a0caf75488baa49ea9d8a39cf75aa0430903a484de4d4b40e7a5166aa1)
(br 149
(k 7 10 0xb1d1533233032ae3f95e9fc4c4fe164fc9ad1626cf26a629662ac9b27ecd2961659c99cd626f739c3166a18ab5c2c84cecab94335a29452d7359b862a0a41d946b99b354f44094a668713ed56530f1578494a4f652a093d506aa34ccf43c8cabe8b17)
(k 8 15 0x13d1ee329a631cf7dd8f727947153831ecd3c3cd49f8e79b81fd8f374cc9bcfca8bde161ce67cdc599ce5c55d4d74239c9f33216a8933b2a7a57e6af7898c559499a7a4f66f090b327a0a194c33ed067d334308a93889b80a961f2929687859a7f0b22616faec4d4f528ab66825a2bdc54c0ca3947a2acb0f9b8a09ea24c87c2d4b5d11352d94a398a3dd6653c89d1f1636d16660826294b8116a7908f3291a2ccbaa914a7116a52a05419ac6463a96d6afaa09a12968a235458294b8c8c5294811c485a8452c0449a034110252a034511318b4b3de8b199990944cf727e8354ca5d74549ea4254b3d29687d565317)))
(br 171
(br 168
(k 7 13 0x119615011ae7d8934246bcfe264f49ecfd2d8f913227294de1e972524a47bc64d352840b1d298e894e059384a147b8f789a124645ea27452132925a84cddae23ce743d4a43d1f226f73e8cf23289bdd5ea925691895c2d1347dee4665a277292524ad87452f337879371454166f232529ecae136f0a39032ba293d46513a99c63dd0f9b9570322642d8e73855c65137b853b1e3ecd)
(k 8 15 0x52889aa87d0fb655566e8f9eb290f752c64676d24a68b1d2172d26696899a3f3d8c887a3f3d9a887cb519292a2c76e20f7b2d147bc7535c0a449baba8ca3a18b19216959eb29a29294666a4ad350c38ce4522810c74ac879ef199a8a95267a464a4d165a0f745cfa42abc899eabd21e6190f89b147b8978585754a942968ab594c0438d2ba2840c7d2b45d054067a8e91f4766a47d0f45d1d96a843d616166629533d38d7718f4f8f828d8f0b34c8fcd64604fcf66621cf794a5b0b34d5f8b8f52c6f71af034fc8590b918619bd163341))
(br 168
(k 8 14 0x84c7c8cc3cfb2064ac8fb6dee7d98e4fd2931f4a514c73ef1e5b2324763e9191348c8eaad5331cb626a9ec751f1cf230cde495a8e4f52b7b919204c74a4e38f92b48c94c7e9e2570f232f725291d3c739029498e71c7f6238d2b19b3b4b447e2735ce91f53c7bcaf13630e6948651cccd2567d5485d0e67d0e691b64cd5787babcc7529295151d0e6a55e9c48c91f89a065149ec4deeb323e2d61e4fd9e2cdee4f58f0b)
(br 160
(k 6 10 0x41481a773d53c84b8c4fd9e8fcac8491f31cf785ca42eb6351666516568fa163dd2b81c64819cf23)
(k 8 15 0x117185b3913a7aba14685af451b4eaa45e7b2915e52a531927a4de8b1d11f5790b5997a63cb49aa5a4b5353a9b245c2f51f5323ae31ee8baacc79e9171339ec647ba3e8ba332d11f96a8a3dd179ec76e2257452cb1d0f7308b53acb48c90b3a91d6ccd7029114f52c87da55d949174ed374ac7da769be2c6d48e8a1133d52ba2ca5690b562c666a2d4ab31e5a4d51925a3de6b8148a0458d494152ba28a399e51c8f8793353def1948d1f28b2b9a8a4dbca4d8c2a61e8b9ee45cf7c58a945ee34528e45e8a295ef4b2167b8afd15558bccc52ebaa2cfe5245d3548d2b18f299e8a921e95c650b48d1f96c044cd2b8289bc26925a4bcc15019e895d248194b40ee33d8e89ec7d1d48d2b9a8bd27aa52bd3b47487a6e5aa1)))))))
(k 8 12 0x24ca2c8c62c0c4f53e24cc33f89eaae7f1327e30c61cde162533789b3c30e3a8c91d06f99ca62630d2d52d3f91b9c94853cfd1985842a7d3f899132273f91b1c4fd9e27e63b6c84a32c348dce4d4c7266cf8989333ca09ea84b6e064242ce12c771c7c13595a5afb6188e9cc8123a3363e5994589cdc9aa759e44d3b29642b0c9a8a8caea6678c59da4c61973236b9332772d48dce4d450c746bc8c448b99ecb4499ce69c658f0f17235ca5a290b9d885a471916b350ca5eca626f7)))))))⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem bundle1 :
    ClosedState 0 238 (0x10044000000000000000000000000000, 0x10040100c1108000004010000000000000000000) ∧
    ClosedState 0 238 (0x10500044000000000000000000000000000, 0x800080d1108001000000000000000000000000) ∧
    ClosedState 0 238 (0x500044000000000000000000000000000, 0x800108d1108001000000000000000000000000) ∧
    ClosedState 0 238 (0x1000c4000000000000000000000000000, 0x4d1108000000000000000000000000000) :=
  ⟨(br 66
(br 141
(br 166
(br 160
(k 7 12 0x62bdc39d52910d34dcec638f71f6c714383b6e9e42e76b909b5b9461373118f4f4ed562acb34887dd3d723ed92cd2c2216cd4850536e9e45ec69db0c4be0623f4f50c6399b795860a53e523257b1b75723ec796c9cb09613891f1c9522dcb0af473ac2c96c8e730cdb4e9313ee5309)
(br 150
(k 6 12 0x391764cd21559468121659a4461922bd146187790abbc90bb2e052230c61a264213691486e23dc7bde56598ae48789198a42b8b241c8db0e6f244a5280aa464a6226d020723ab6cc92ad72a1)
(br 148
(k 7 13 0x44ca7cfd2b113c88a35c8a3bcd0c4e9131f687e0495e955d5c9b24745eae4f5388e35947db2cd93d5036122e628f7548ab28645d5293c78cd57c71d54438f35c93661c3cfb09b739c7095b861c3cc721ecfb5cc46191216e20452c362826d86694e92b669131eebd55c9fa871f5cc843dd36166db33c4d94655a0489669eb01)
(br 144
(k 7 11 0xb926d0b2aab0d7c4cebe752be4d1720ab5cd7cfe858afa57c94da245090e29d86126bd28536d908d1669166c046493638d86166c3424d22549b2044da259a36c85984c88c4a1186e0804b8ac239286715c90f19f5f26c3debe99ade629d10744d0e4ec4cdee719cf314d8e73ec7da9c83c5d7210755a04896692b4cd3b4c586c5)
(k 8 14 0x29d72a126e316d2508c35a54948e0449d8e4acfe3ee66266cab14c92f4a13c85e9fd33136518fb999c45c99a5493362a07320a7408fb50cdd2b4ef0219ea131499de6d361266166a9176b93889b508b948dc45ed69596c2b893319e5cac2a1246930920233ebe5485db3cc3408f71ee9b172d31ee53aa453986c522e4d8cf39d5243d8b8f4989b1724da9c79b0c999ea33d370119a6992f71965798cd2e4b99969b7bc5c4094b5c895508d32e49b30d3afb0b9b29b24ec256e42499a13790c3c688744d4bbc934246ca126f2751361c6c2d908b2e62e25d86c50b74789b40863924792a46245d0950a75923ed4b0c3738c3679c6c50c3187b3878cfa7b4c8798e67dec66a9643d17ba8e384917cc917406bb5f1f631d9aa5c9ed731)))))
(br 176
(br 142
(k 7 12 0x1ce7bd7c9ba66b729e53c679ef5f9ba77792662dd7b1ef5f9ba564ee86c51c6668c71c54a38c711857a2947daf4c544844d2bc69847d8fba1c84bd8f538da57230ccd1f67ba94c54087aa05532919eccb024872a29ea9adcc525ea5b4f1a29e7928781b290f53d4bbacc45ec8920e66ae49bb271a227023ec79605095a54349)
(br 174
(k 7 11 0x29e1e473ae4529c481898413360226663af4cb39df72925e43c9da86122027929e7dae6534925e55c80a1254dee4e9dd04879a52a74325f196590f4bef63ee9e24e4518a649d4a19964cd9a64a95ef31)
(k 8 14 0x4bd3b13b335025c94341213492561f7474fd4394937a4df457d479fa5e9d8e32df2f98a92f5286938c39d943286959f7bd8494f24e49d0280d0c95a033f2333bc094b4cd3bc690136452e3282e648cdd48ca0a6c8ab98f19cc901bad3c509b2bacec4ce0f09a088cb4abacec53e3294c9c99a8221fa53154309a4873d9ccd27657d374ed537b943b399ba522653cf259db38d1b2819ee4fd0f9d82dd36f72562f7527e43e7639ea78198d9441cf5a3a2e33ea622ea72f67e53c73c5e6e958cd979431ceb59867dc4cf50f539d720a697a94bd3c9b38d226335eb2121e50dcf092267a873ae64280889ae48ba9503699491739ca51ee739f6d9adc9d917c6953ccaeba11ee62b243348b9e4d9c6b3290dae624a50536498e6480dd459732bac268355)))
(br 186
(k 8 15 0xd0d3cafc4c61bd4a79ea2928e4ce869fde462a9e39e8695c255d14ea795252f42cc972206d929701275ea117afa568c9c62475fb9d0c9391733d2a45dee43c81244c92e59b4f2062d6cd8ba773fb294f1ef4313f2cb4f6694f7bc5c3ecf7a7cbcb9913afaf629da633e873bae8fb2de9fc5c97a97230f72f58a6cceeab31266a79338f9571f75f18a2ad037bd3e620f7afcc4afcec8fc9c93aae63d3e321365292a51cc44792a42d22cd8097350c6cd3c8f8b9a7de448c0447d4f50d7223eb92952254c660a08fae69e47e77051422357d62c24c698b3114b01aa9095543dd33b98f74dcc498c043dc61c7e6319aed04404b2b0d5d48897d3c64985604915cc6493c06825945ea44a0a861248c91a5ea0d75553d66349)
(br 196
(k 8 15 0x2a4a7e352d1174fca1ceee2226022aea9913afcfc3dcc23c95228e12464e3c0d0cafb2248d0f60509b39ef4f9891f2f295d1c38d867dd0c46522c6901ab987879016058f4f96d94226b89c4c8a063a47d3b20501b29632ca9da5f4f165619f74396da426e267a89b294f5809712033b2034f9688bdcc9b3d4e32127dd2c81a96978fb33d9a325ef4f18a5296e64cfe6355179554af95313b8a02406322e2912850196d74c6a5a289925c89d808c8df4b95098d1314049232cb480d752349)
(br 206
(k 8 13 0x36443cf254ca48be645bb322df4a54ae4a19575ccb484b1acca0253d272b6d34642a4cdbc933276f7336e248d534ff23a51a566c26636529e136b89c4818e8d3406ca1e4a93240e6f250d71605913a92194ae4ccb6a5ca865b691b211280a6ef65c4d9a19078595344c45d6bcab434f0bb096294717b4f29eb4d0c2e6267a8cd2f6437127701949292033b2534f9687bd3d3f29e43cf733d3654dec3eccf66a264dd4f7bd7c43d9a89a5ed398d546042a52250e445cdc4cac065a4ec819c48d27783203912764ed9aa331f132f653e8655e464cea632676f715f24f8dd08ea29f5f20d3b2f989191475ca76848d389dc4176f752913176f74e8e744d7a3dc65a950244d815c93b3dd533127698c06535d25a9392d127ae8c3b2c6509488cf92264972cd4bca7bde621b709342b499184df4989a14c47262ae54349)
(k 8 14 0x29e2e53130291a4c7462a325c47dde6863ee7e47d199d93f29f3b8091f33cdb3346c98a54e44959f72904898f4f6d927a5c64cca7701a085cb4c3df43274649f8fba994f36489aa65231462c6462aa5023dd13335738123258cc8a04b9a1873a6d19a9e94a9a2655d9b0998929284a0a45314047de9480da449e96275b709a4d9454a76122cd28e622a49da45318c9439488bcc6e226291324b9172a124ea91f63eca10e9538126371a094132441e8298ae4a1a484ee86698818c9d56528729406d32d12250ae28089dde489a4f01949a124501a48db3345cd2447e4f191ad93c068260d4b59cf74bc33ce643eca7b903a79c62e44090f46a6ce3d2b14879c61cc9bd94a5d3f2e43ce3d2b4c48eae44d8f2719e87a664ccf7b9a9e71d0c2dd5248841e493366873d4d230fb2f3cc66635d))))))
(br 91
(br 80
(br 150
(k 6 10 0x7a9ae5ecc793c1ca09ae93c2cbc855f62a59e8d7b2c5cbca0234298cf4614078a564a1cc6cbb514a262393249ab28c217183d967ab90c790aca4bcb922e83a1c9b1e49a262a59ea0281)
(br 142
(k 7 12 0x38ca7933a1b64c51174276222f21c4831e43174254a45d211c9933d20f4926e1ee99a13655e49a38c90aec93a9c95bdcc22ec7194e7ba94718e48bb267a45c84b2487a358b61212425a635e3e45d8a27ed33154e45deeb92ae998bb0f687b15f638c629ec6ccac439c65d9f6d38b93713471a433d848791ae2b8be17e9ad90736b909699769388754cf4359ae438e64d3154e81)
(br 144
(k 7 12 0xe3143bad844e979406eb5918f410fbb0a6236682f5087c25b28091720ed90c37915701ba8d70e3bc9848591ac51c687a16d9b0d54c08cf989331c639c2487a124ce2f314e8d749d0f1f693c2c7da63176288726c95b5db21368180d342ed962ae9a0e74d64839b2c1b90e2ece3399374d40823b5c23aac8a41c8ba46457a86bc5cb0c2431e9a45988f54250f42c71c5d7231c7bb2c63aec5daae83b5d4b3d)
(k 8 14 0x584b913ba5154b0a949398a2a944a692f4153a8d10b47eba41d2345d1fb2aaa1b31f1a717a69173dc256caaec9e0225699c5ca1907baa9b2782d0443d3f6b927528999ae612a57233d0529439aae538db196fb42e8255c97aa7431f2b2978cf4bd07d08d3a086d9a681324a53988f4fc9c9986bccd2f4dd964dc2f9733349da71721e43ef61af692cc8e42cdb38cd3398e32ac878fe8165cae124cc4dc9c8b883b1cd793a94f580cf434d23848c734d2f48c4e9335ccae1e17252ccd3f49c65c245cc3c99a57018f94f2bcb9424628fb3ccfe3eeae21db263c9c4ada67d9e70f18355d2f718ab6987979cfc19f5b35cf22bc9b7b8f34acce2f31))))
(br 60
(br 128
(k 6 9 0x14d2167bd3c236bb190f74e95752cf52d2662c30f4fe7a2aaa59086596b5c919f63ed536b8f72549d4d8b2a5b432eb2f52cc44e94a19b655746bcf52da18d3839054b65f27)
(br 144
(k 6 11 0x71a1c53b5c8ea7b0922e42439b5eaa137172aeb4c7447c267a26ca991ed7a6b1426d8a46b244f592952c2584c211da99ccc74de7a5853d94a943ea129884dcc483c269a2af310d3091176ba967a9d)
(br 64
(k 7 11 0x1913234d2d31d4b4ac9279486196c6439c9d6b8e79792a8290f21ecd07a9792b09948f7324a926687b163a13a94a951d8cd8426c29596d79989d296ae2958e1eea50a74ddaea9136c51369d878a535c958289b1ae9d2a4275363cc96c3d4ea58c865aa4a52744ea561331)
(k 8 14 0x534274e384cf44e97a38d4b2918a6494a5ec7452a3b1918a2754a2752d669ae596122f52d5353d8e84ac243148d8492752ca433ce39e8fb296531d23b19b09c4538923994bc08c3294bd2a6ba3152f638871947726d1e2a4d931497a9e6e25662d34ad8f67d9375d1a663ac3754e929605752667bc749792a6bc7c87a4f238287313aadb8c39b5c6391e4cd3b0f0cb528c74dbdc25ea530cd7658d75d8e33cccb4dcfc7189d6c97a38cd71369491e95b2c9ccccb62e13a52936f30e64de86b0b2c49de6739ee1eea571d5c949659b9654ec3c296ae38c4dbde8697b1c4bd8a30d3aa38c849b4d170d74ebec29e529b91ee738e1331))))
(br 84
(br 128
(k 6 8 0x10f1339ea5b6321e968f743d5f4f0abc5d0f5290f57cc429d179fbd44aa7a82a865060e1673d4b65f27)
(k 8 13 0x3d44be133d4b47ac645946baeb3d8c929828bb0e6a31467f84919095cf49dd4883a2f3d27529b0c24a3411c63b90622d2a266954650f6b9ea0ee8793495438e32744790e350ba4d22e95848e31dc1d194679f4979ee4d1f65960a7b8fb51ca4879ee82a74623dc32dee38e4e38e7f17253050fa34ccf3666f0f252559c70920cc4949ae465ea2528b1f49ec5e3a38d1d8491d1eb4f1728b14f276328e9f48ebec6594a2172f19f274ae7a8ec26a245c7a97a4254b2946443e7b1db08b935c94a5a82c9c1a4a594857216732e67a36d3b09a08f71f4275163dcfa7dc3c08352b2dee49e5e22d0e4a49d4ac5c7d93b050d3948fb9e93b09989c47d9ae7aa1222ce2146d73b898b5c1a67a94c2435bd437a1238df6874788799e1cd2f8bb5c8ea121a86b20a1d4e22ca30de53ccc21d4f0f0fe1c9339eb5d7281))
(br 64
(br 92
(k 7 13 0x6ba5ea19e634cff0b20a3b90e3fb8cf70fe4cd1e458654bc7f49aac4998a7b88ca5a870ca2f8e32122f053ddc6970c77187dc3d2645dee9b126719ee1fc8b4267a1ace33de52a31f6798de28cca026931e69388753e1f5724ef510fa8a62a0cb5a63cc39a16f76290b2168bd0c85d3451cbdaea7)
(br 82
(k 8 14 0x5f22c73212ab25e34cde87073439c417ce6878c3274ab6b9dc2f93e87871d3c7bcfc9f20b0fa193f43e0e1b24f4ade69b266619161ae7186e32c8b1722d091b2c32786dccc45c8cc30878ba127d986e3ab8fb48cc3a086b212e369a3c2b8ce2f8d311cc241cb09845717c8bcc492107a8c752d4a49e8c38ed848bcc46d8d7abad220ed335e663de1f19268f70e61ba1e3ccd730c9e6b06b22cf7998fe35e1e6108e7b97c520d3279ac570fe699ee5f08e67208f70dc8eb64829ef332126b9872120a61c3cb2a7)
(k 8 13 0x9b1266113701137290c2c920e484b0c269ab28ab217371c847c5d0941c67a6cc21844bbee020de61c2d0f08226e66afc5c87917b2c265223d1f24cf78e855bec6f2428bb0c585c70964a5426d6113f4d4f64210f1de9e6f22e520ba9e8a7a6c849ec65ae19b0f2c29e90ba6c84b2c658655c50e3226e53651c694d353d9384dbdcd72aef32ca26d659ec64459e629d870f21f0198893a2ca718643c6424c9732aae53c3c1373343e6238cabcf47dd664226cd7b0c5e3ac525634a624a53135836e122f8a343b5cee41c879f647cfb93a1c83b5c17a32c307705e71d0c8bc1eca36ce3a6a0b093d52a30c6b91961cc49ebd461c254e45c7397ccf43c67a1e499b273c149ebd48790f499b34d12748cd939e127ac1c7abcd369d)))
(br 108
(k 7 13 0x47c85311054d88f43c9c41cc226ce31d0824c4a230c2422f4129b21404b226cd21ae43a9c80a429b1c697308d724c6ba8c9738b141ee0ea6c83308a23886ba3a611c58a64a346395625f31484828093127aa0a42412cb013490f1c67bca447a121ae47cf4f71a72f8bcc49492782d0423c6a23cb24c4fb2126238cf549e7b0130a942ccd21a60221c3ec24c910e69288c327b091ae8bcc4e29d)
(br 100
(k 8 12 0x28c923deb2a88f7aab1441d733d2fa9d1ee25e7bae4bd1c94b628c329a82c5d3a29ab90b9aa8fba6b148ba0a9d908c4828c59ea5a1f5b12668e9eb758c87d951c2d3442e9e84d542c884dd54d5ccf519908316aa3ee9b2122e4be127acf441d364992e5dd4355c748e9eb19b08618b93367a7ac652d1f709a09843e92118731243096292d42461a7b211ef314a86690784a5430e6284a3c38eca54531829f53a5110f9889b8e8f312e51b8c59bdc96c2d724f487cc487aa298c758a27a41509a8b8c3fa7a62cdd2a26d09109a8a631d10e8ec651a71)
(br 56
(k 7 13 0x31b14e33dc6d9463b8c32b8fb1dcc69d03d5198e424c659a4c53e1661c7f4bdf6970ca13a329b0fb4c54628c7bacd2618536bd14641c69cf53a45d5b2af1925b2f718d70fa571bc87858611bcc77ba94419365192e25e1612f1f38c99c2d2631c4bb35ee452528ea5a26c62332969268212f3d1872927a3369a9d9084e9249ec866269)
(br 32
(k 7 12 0x11d5348b95f849598e90b1365d22e39a6b14619ea3494a45d051485d84ca49384d974a7af46914883a2ea7228e384cf48786dca53d466164f58a4254f7191d7b8f316f85ca479a1e83c744bd2f09a885e95e9b0ce3f9eea51c63f9ee979098493a7e28d274fd4e2430745c7da0f09628d3232a320e97216a53f882d3ca69216299b2724282d65ef41)
(br 48
(k 8 14 0x594a697a6692f43d172e90f82ca48b9179492782cf471a1e999ef1d2ca41653191a64a75a24c7bc659a5351d9e899c651d6b4a7a467bcf54a46425f4f48cf78c97b84cf48a4bd095e93d4b453a5b0b12f0714f0923a5398655cf3a7c64bb512467d93d7191738dee43c338fa49c644fd0f9ec5de63cd3d3dd0525a7bc5c69c269a26c79a1f3d21e539c7053de8634ce33ee5f3118e6b893114a50fe829b6311e64b91ef616c9714e6ba4c5395e3f92f7b2e90b1c69690b5d67aaad0cb0aab2f133639863ed8b4da79511eb3d1c7559190b49d1d216c5119a7b1def21136c0aa29093d3d65a50c0c7439e927aebdc99a42f38c9331ee7dd5c7bd0d2f584799ef4d8b863c6493cb60e45c69d0c34e7b2f41c6997b4d8491f2665ed946b91c6394e0e4ff4f256f70fe4987f539760b41)
(k 8 13 0xc66b14e7708e14e37cf4d63b914629ee3b954bc99daa8e3315298ea5a7d0bd539f6274de651ae9493a2bd55629072ac8bb5e7a591ee2acf738e7a1573d628f54f53a49126948939e93a69137829ea3d6c2aaa5a5552d536a21176399a618e438e9a699483905d424735517a25c734d628391f63488b4d4e8f31e697c5d192caba933a6c1479d448ea5aa898a4ec846ba8697a9b091c6528c3415170ef091c93a5909b539ee2698a194454e92497a2e8c9a66231))))))))))
(br 121
(br 166
(k 8 13 0x15954447e4f411c65a6a650899e64998c348942b9b886598681c08910e344902c5266cd2a430e1eb9a8c74819ee99a3a89899bdd2722f995c93349dc621f1f47487c4d179b91f1ee2bd338bb2429e4f6ba9cc43899a50913324a17184f986892de57966694c53a22e2ee4ec936c89af48b94ec35c907262669fc739ee99a6c83a6245ce73667b275585cb0d6349c8389b8bb244c6a2859074c64f6b2a259edea1e3ca0b6ea72117a4c4a8a2479334a922ec924eb292744a8732242a3ab291334a91c6c9248912a4a140cb4146954089b44828e1f3122f415458a22490902690af87cc53a1a71714f0b1a6739b6525870f5c8c55442be1f315055329)
(br 196
(k 8 13 0x7bd94ced75552969fabb3d4b45ca7a2a487ae4e38ea5a1b254c752d2888291d9ea5a89053c0c61c3e3ab930d44476e24a6a21e44eaa481d46caaa9530b34e9e4278e67a8c543aa4a229c2d86f2f4da24e1eb930cc42fb1d9e95318ab919e9d22f999891722f9996a842bd7a618c917ae34789894ef739c9ea63175591f23e82cf46197b190a7b29179ecc6a63dcaec6453cc57291048aacb9114a59e98b38d53aa887d555d9485c9233d5763255ca10c59eda4b797271d64186b98189eb161f518e8a523a5d992ab14ec396a0449d75828e38e9510a7a1da65a3dc57bec5ea9c9389d87a1654e32c313a98a3a5389d285563255e5ec5e7b21)
(br 186
(k 8 14 0xbcc9c4cd278ba2644c938bb9fc5dc648d1338d995ccc41867193aa54494f3d499d9491d7572104f5288a992752a0a4beba47deb5140855b24b9216d330d224cd2739d2f26693b8c619c6ccae66249c3264e9d9eb6f27a5493b7d27b531a66186d4cc64d5cc234d223dd0523f5d3d502b9a0c6449d53bc90f6c6e25c5422faa1ac89fb8c61ae66226661a4447a2438d7661a0448b3430af4878db8c8d330e7a4cef234d2298887b4cc340ae45cadea9aa6a31d0fb4c51923379ac8a54c6a230e821b28cd6541186232c352d45ea4fc4c54a38d7b518e830efa9d11d5eb8c30cfe43d174da168cd4c658a56191749d7aab1416497a61ae67a14b173ecf514a64b0d312e6ab21)
(br 216
(br 150
(k 6 11 0x2169118622556c90cb2ccc348a4238c91cc9219484daec53b0d02a5083a45c612244a3c7bb8caba9af445d562af3226d02a1)
(br 174
(k 7 11 0x81284915049b8f747e063dcab933ccae4b9891a7937531b33724ee38b98b2bf5338e273122630d592a491ae6a249e823dd59062b913aa913a79989335650514e5e9733d48c64629523362e55e264ce323ddad3347ba07024f4b9b88b9a0aa329)
(br 178
(k 6 9 0x17124f4113d509695c54909359488a1e4549a8c7487871186a2a0ca4ada9250e6e57d57719132b31740ea645cb924f2938c8baf693d4f1a45d0f22727c090f4dd5338ea331)
(br 158
(k 8 14 0x664bed4c5cd6569525050cb30d4a5cc645594e30d4a2f5222f4c56c862a9c69d3d3330d7230c6d867c68d338ae46994e38d86918c95314f5592238902a52760b5115b878a52e666315699f8c33d4cd3641b63a22ce2b9a88b91a62bcd330d4b19415237117d1c430d7a918c893ae60b41106d08bb40843b15722bcb982a84c595338f1a45d27cc95757cacd4c8ca9eabaa78d2c799bc8e721eccae4e354ea3312be62ca0d8eb64a54357c52c2d19ab91758d1da988e8b985a33572165bd63a190b9fd7cafa8753bc843d86b915361a9442d72bda885dae45cc74f522ea5336e321)
(k 7 12 0xced0d3f90d6440899a947d564918c927646535110fb49a51d5a131431502ccb64509312e357a790fa9898a049bae67f8d14222ea15e5916cdf6b23dc3dd7291286921c45ea442ed4a41ca762a041b65d21fad334c224d216b4cd3892218aa744c53c1d0f40ae47b8e226681bca3262c9fca55398aa6a31d)))))
(br 206
(k 8 14 0x365692e4bcb028134a3ea449f98148d2427e99a3ea6365567197b43d33266911ee715c84592f5cc1d1340d4443d3fb4aba3535d4090b1730fa8ca4ae8a518638ae4a92262e4e21b6b930d945c9535da886192f5c8f754927aed45024ccc326661d9461a0a8ed64a88a75cd24618a742eb214eb9a4d7523190d35c953d2b022a733cc9a5a48e3666b23dccd17ab9226a9a88ac9a1bd9a68ca7430952b9193da8a7184d92a53a34ca95ce94a9a522a53a19b0344d7351b28c32470323e50dee53e5e36443aa6b31727e4eee64dd3671c4c57a5e4ccf738eb319ae90f57cd321e89d46ab3111972461a745cde4d9ac86c979a1d65518e90719a7aa526cd0d0b22751aac844888919a914a47b8cb5d91f61a054a244ace64816484c49b791921cd448919f2954848ad2751313ae6464a05432d)
(br 150
(k 6 10 0x2bcc32ba49488c3242bb40a9429662909125c531147b512522bd0af4891250519cc89124902c92b24c6ca94912a90c9479c69b8f742d5645d274c73232502a1)
(k 8 15 0x85a3359524bc9291e4d925369207991338ca46e250893c65050cc922b98ca538d5a68238c8baa7a5117abe6462dc471917ccd666250455d318b8b1b360e87d0c8b9474a541ab91759ef3272522e6d22aef2b8c2c55e4e2aea52f6f258d4bb8ad31990cf4323439094f0ababa7f3128455e8721bc8a148529b48c08fa910c54671b3104540972a128693c86b228531a4c749eb02508b4ae2aca92911375c8c6d3f322e703418c8c330260573419492738d2923293ae49f9579b9c63de5249d73a521e43c9faa6525ce06636511f44ee2a0856523710c53264e61d063255c3e9737123341949230c32a6525cc3c9993f5948dd28e3938ab21ec3a190f4cda71727e55e4ea1c4c664c914e919e9652446294a81208c32f4f24ccb2d4ce3acc66635d)))))))
(br 151
(br 81
(br 83
(k 5 10 0x2e446572629529323434d295ca045d91ae713a5498acf11d54972bd)
(k 8 14 0x43c73b3450d724f5af5910335e7aa1a3f1d20e41d5e6bbd48390f6bcec2a6022ad618e86b9cf3d1cf5d8c8e794c4c7190b41c2f67a8ea53136389123eb97b8bb17289d0dce1728fa44a1579bcac91f9d9ea23f3b33531172f537d045e9762a31d4ee0e4745ec4d3b17654a1dce36e1e40454aecb96b8c9314d357bec294bd96a0a44e3a4a50518b1d2032d7d91911338ca45ecc6ba4b6827d24258498dd60a5441475dc1ea294d84a8a6f595263a36cd318b8517a176fa275b631455b4d0bcd891c2944388714c58a69a16930afaf9a662a17590b9739af431768393e39d0724487678cf6baa67a61442ca9b0a3e2e5534de1f3d26f492a287cc45caa2a090298ca6ba2e5311d46497233ec2a0a633d36454572890cfbd87f42ce64f9129d17a5c8cf54ca69b09))
(br 71
(br 132
(k 8 15 0x1844f8db558d26254122f61648bb4089d2cc64aac6dae4ea172a92bcba2a46593c5c8d72cefb57252d3228b932d4a4c4915ecf42867a176a1ac91f1739117aa98d35ccf6a22869234c65c0c2054efb18a5399f074dec31d149be931526ea2fb515a450aa389176679a7619ec14c492254f42626a255c67c4d0f45ec249cb7dd4bda0e8bd868247cd9674a0dd487d86625059d5d45ed869233cd339cdb94d748fa4e33c49efb3343c50da6c234e6217d549c5614c469ae6a217624d7351448ab2cdb217698aa469ae652192db33d3b4d)
(br 83
(k 6 11 0x69a0617719acae448849ae4892469ecd1128c90b21f19ac8f7a7b5c2958e59972f52422e4c53086dae50231467aa54215ed31a7192a5231d1ee2a5f63160671cc4408b95599e5e90b35cc738d4b27)
(k 8 13 0x38d0b15e510d75594a8117b010d6858d72bd562f72a47eba910ab8e8ab96a8424cc9578af59863252b3528af242d71ee81c7483a03270af8ca5313559845585db5eae488ab41c9169831e266bb2cbb1aeab5e8ab1ee81d5c3dd569112e5d956bd34e9e6f1ae7a890ae491a9ed73d441cc955c9c81cc4c249c6bc2c6d9ce808f7858b983c8d0337d0443d662ed561ae9f25cb32ac2e8d643a957a35cbb5c8c923489a1ea91772734d5efb085a957a3dd52578d72e4af498c715ecb418cf718f733c9895ebd2269f5d8cd2445d98a66973591765ca045789171b245d9bc6b9ee57a4c7b8cb71a955717069309221c6a5988bd94871484cb9a73111743e5290a6361626aa121b0d5493d760a156bd25290a0230a965a38d1340c89a0a6cad2466b244ec33309555c5c49bee3a7d)))
(br 131
(br 150
(k 7 12 0x2bca724e57b8c246b2b48ca404a1da96940aac69cdc244a1b8a4249e82b9067aa4a12a2c9558a8a94c92d2cca858e157515ce7466aa2b488fa94a12e2b4aa38b17a50e658e2aca8a7b995c8a1102a514eb92bdc631cb92be6fb11715c9212851280864ae6a34d)
(k 8 13 0x99a94b91965d97a54527a78accfe2e42d4f011695094318a69c5c5cc3c5d95727b085cdf4a51577521f6123f4da8c245354229d4db88685025ca86b243c5a61250e4f3d18b59b08ab2123ed3c73956fb18e62952a7a8c747d8a9a8ec58e9ea14e3eec31d3d6a251cc561451d8b613d6b224e9d2e4bd1c6a8a4eaf216a718a5794f659275e94f73aae9a14f55b5c57b34f5aac84559615454e4767a4f45cd4491176a184d242871713b279e91f36569ae86cc9e9a0c793cf455d554d80975109c2aab4d9093f0bd5d9a634d572782d04334a7a8a9232cb9a0933526fa27ea78e8915041c54a27d225f527a7a2ea094fb10ab45d4129cd629d414092f759e95913348dc4a4a3e7394f29f71ce94f29eeb511961454fa4d84ac89193d06bb19))
(br 80
(k 6 10 0x1232a45f55e2a50b7b8f721cfe12d2369aac364f7216a739d562be6e731565755e53b8c858f72430b5590b44d3e468d35050ec709f2167baadae31c63aad4a3150e81)
(k 8 15 0x2045991942d013dd56910d24f8973c86b8e645d0eab26243a9d0221267abc426a290aad12c513e122f75587357b24123171f43eb8d2924284cdd3e242891ce7ba45562168953af47395e22f014c521364998de8b885c5d4e912263a9198ba258e3dc739b87b9c5014c5210ee20b645790b63a26523dc9f0debb2bc8ca16a7718972664f2bc859bc99acc8ca9c832167b966538eed9096b1ca73de1610b34e66d710b6394f438ca247bb255642c399a646c5d05097388d645d0b53aec399ee46a320539993c278618c9dc8710b639ee6f35835d038593c8c9bd4eab40a947a94a35ccf2bca7206a615ccf1264fb4d031fc8babc378778b8faf75587d12a4fc24a53d43dd4a468db4f956af948af14b171f4a7719512073123a819efb115e81d8453d366ea9)))))
(br 131
(br 150
(br 166
(k 6 10 0x5e480aa428e915657a54992490ab5499a4cd923d543990f55095281192508dbc8ae253d27a08a39d4699924d1871a4488fd057124f91b28b7a9ce723aab326a2b9)
(k 8 14 0x10108baf52217aab54871648bb10191a2e90aad43b517a6495d50491d3d4312750dbd56475c6484cd14148a94c924ea1639713ed4324ea19be649d8c75395232ca923a90a8556810ea5950250b224f499a44a1b89699093b276b2d0c43b4d27a0ae438d7633ce3578a50fe54942cb19eaf123a7a2ec95584898154502a532490902cca858e3248128485c84ae9922acea908539d4a5174c20d49de1c859ce4f47d03515ce745e94264855a44c9194488db50993b522e53a045399a49d7a2259245c93a05438b12250d4a6492750e658e42cb2b6c8593baead2a08739d51d276a5a886d9a6a52f67b8b0cd2f55fa18390c2a52f67b995c8d311d6394f64aac67abc6d9eeb99b93f50d514ec509596497b270d391abc559b6518bd43ae5c7b1))
(br 140
(br 174
(k 7 13 0x29551141bbb5c032bd488916b99a245735918e6b9736328ea9d3c668aba7951505ee122accf54181c8cb18b9a7c7c659595e99a2a3132a34f579512b28f2b3435ccdc5d97a2454105b245a66bdad530ff5f5593e2b27d22ca72a2c698e48d05b727)
(k 8 15 0xa7a8759286246664594f515249393a548db5cd044cc81ac8a5324a9a8a937d08bad2b92f247ee2a59098d5a6025e4b8d3cb8c5ca7489274868208b5c9d4325737d2762ed3b22c90c5d4129cd61aebb0bba0ae50249d2ea5ba8a7202388bb30a94638a75e9e45e94aa919f1c6a241471a08e367c9790ae432d4a56423cd64b9bd7a91d8cf4559024fd598b8458fb512469e093a89123c984a893d5ca0463a454f1d19280aa24ceb25f69231c9132436e4e99ae68229f7140487a0248d654926e1b6ab93d078a5c4294f799881a4edb21cf7a7d473a2b3370db53a832733228ea5a8ccec365))
(br 160
(k 7 13 0x34d371572b073a993a0d751aed731f2862ed55a8c8c55c916d8bd67c9c4aa6e3d53b2be468fa561533d17b651527b90f5d93c04698c78fa5614ab0aec2ad4a36c85aad42c70fe55ae467af64f051765c85d99e55d0d0b19f271ea36d2e2e6de31c6b956b95d9572f64f7513a50840b6d73b19e8d714231d7379828c554c5295ec72aeaa2e577287091b74f2166dc9e9b21)
(br 164
(k 6 8 0x12b3025a6c25ca845d8ab5c8a35117231d4e9117229d42b0aa248d51828a9c8c5094b2780cf44f63a1c6b9a88a234c5593abb2e5422f52309)
(br 142
(br 168
(k 7 12 0x15751d434ac5593b50d7249c71cec9dd0ef238ca1ae7222aca91734d1565cec67a19f2b19f3bb0c24a195e50d3b559474ed7210e81256bb47d52fb06f5c847d73b1686ea69cc7a869fdf49fe34d3ade4edc775bc8cd294b94fd4328669dd7222ac49d5667d0c71cef3a4eec34f063a054a2058a0fe612446d8d355a057233d52a7)
(k 8 13 0x173275a45c89baa74242455e46d2a1117a1a4e2a6c549c55d0ef21cec5b487dd7c5e8bbbcd0d27ba9531f75f0fbafa877d24ea18b9afdd763211562845229d0f0bb2e62e53cfc6cc8763710a1b486295654a0491c095f29ec529f3f4ac9ed0d2790921286b9b8d34a3a7e938bda19ea51f0a49cc53647bae6f26449edc46cc841b6c590ad254ae54245d691a59ea5693e845d8c73a98b811762ecb9615a926ec2de58b214092718ea722e53ec45ec24ce9f523591216294b7199e7b8cf38c2ad8a679c743938c55a6763dc9ba8759536560bb90c5c819c6fb1562978720d7623d9e4ecaf71c24284fe33da60e6a12058a54a9e7b61))
(br 144
(br 166
(k 7 11 0xbd2a2fb2174f2a30910b5c95e66a9c286ab2f6124888fc254f5c889d5ccb66cf42854f57855d0d51848af136ab6b8e72ad7239cab922ab66ccc65956565f62ad1653cac4cca7679436d8bb4f8a7d5c71af55727)
(k 8 14 0x95df457d279fa8e1ceb9a18b9274d91f7612be93de6fb590d7bad4418f43ac8c7a8bd4a1a8e1af4349f2252ca1d4d2321747bc8a1c5ca198b47b488bd0cc542ee22e444d27bca12a522684a4ebd24e5297257e137d1ea51e1254ef3a129e5c9eb71ba86397244ed6b8c2c6c927a1aa25c69f230bd8497231d4a66d4f621f650efab8d4c42d4a35d73172868b8e353d1ec33d156213371572b32f3f629474fe163d4bd17aaba1923a885e95e2f5af5915f813d49ea6645a9e2948f204ab6b9ea611636b9ea48cf5d6b422bf3f50eb37917655c26ea2ec31d42314a544992ab14264abc31e86afa9e4ccab6baf6c355))
(k 7 13 0x2a5690a9c894a18fb121f4d127d8e86b2a11335091748dc46492229d4b510a5106a793d8426d43314d319e62cde2e2ac699865633cd8b334d5664e24f590c58b8afc5e6e36ccf177594ee4e2aca595d8499a3e18b5993e85425a4a14885dc9caccac2bcb9a6c7ea30913b5593b5c452d84b4d65378b933564bad46464ce5658453d664f01)))))))
(br 81
(br 161
(k 8 15 0x33503267132468e8c52e46d93f198182e58655d5c99a33370fa4c51961cfe26d71194a6162674718667a43372a64c5873f8991391b1c9ba0a80a522ed3b8e89baaea5b0d09156378fe4f889c78cb51d9e276bf33898bd2be53c64479571d819094fe46e71b66399e186d78993d54d371872918713276448a19ec149ea5a47666544a79fc6501738db27ccf172a7819093d53b33cc771c7c739a642d866b8c5b090235c81a988eb3c4792e6b94ec39b8d7102a727ae731473acd3a1477db0c62a6652b5c6193ae75c8bd22cfb126679194eb0c5ea9d8f0f0db5c931378bd2e46bd0498d74fa294478de6bae51635d4ef7)
(br 166
(k 6 13 0x17b3121e4491354c7487c849bcac818fb1ea4c46a27a0b338986da6e63cf4e38f93795e644263e958a1366437d090b15123c851505521c49150521649946191f54a044758a39c9b3d55329)
(k 8 15 0x47d1348c819ee39cf71ef3f398cf40d4c23a6f1f5eeab0bd8793d89a16c70af7b9098fb8cbd8a09455914f2d8c9a641616525214c73a24531425214fd0f4b763370fb38e3e678909e4a8a24a9879ef292267a90b3d489a994148496a82579b83ebdd562458e33c7d22ca7425c639cf747c89a327ad4c739197baac8ca168fb1c98b8c859a68c89894498a44a1d891d4b73b37cc8475139ed4c448c52a4af371ee73aac244798ca0ac723ee3be8cd4b45e9932119a711569115341404ca0f733cde849f6ab2ec55b0d022ac5458a892167936452aa653570bb8987ac2c54c4d9e4ec9bc4d8e4dc2f55f99c4dce42cc3917130cf9994f1d7b8908f2c529428902c9192a92861f61)))
(br 166
(k 8 15 0x44902950c75393344c81c7463c85569111622f314a51d22e7bc855640481a1f314754e48453b0db212ab324243e62a73c867abc8b91d90aad12c5061c84d2ac89f13687c863a18453c861256509242598f755e65221a69f186a73caf45d90f1cd375988f57881c5d56c92668990f8e90b4f6422ae5615713414b5a8e39c2be6717accc52d1566d99309cc8d715709be8731b68490ea722e42d1363aad02a11ae193094062e15f179ba562463e4f4812ac81d4c36f32c0ac3378e8d722e9b9570322ef742489847cf5133dd5d8ba1f6122e4f9033dd923dd5681988c94c537131a9a6f1f4ae8245c28994819690f21e9b26287abcf522e87c2652a9)
(br 176
(br 142
(k 7 12 0x13e45d56c509f18c4fa6c7f908e2bd0ab908e2a5081aaca22acc233d3114a5dcf4e2c912140d4e45d564cc99bdd4a810523dcaaa3839a6f3d0a329388cf1270f40c49a2e53bde6239d0f3dd02a92263de5643c30dd5819893718487aa44d9537521f0921f699e92ba48bb1ee9b31642a1)
(br 144
(k 6 13 0x3ec958a198dd48b97a71a027da522ac80a9c89af67e39cfb43c57c5e6e35ce73dd0f9590f54663550d952bd45f54242cc95e9ea3dcbd9889b1ee7122e84a7635d3bc99770b52831a259b3d)
(k 8 16 0x4ed010bb408a92bce21cca55085593643e16a58085798471285059b86b2550120737a0c5c43eae15f4add43154e6997b3d3de7e0bd5498a1e6be26e8669cf449a5455bde662a47921ca1bdeba19f513642ed4a1cc452955222ea95ecf49edd499abea19a62f553a8d945ad438baa75d89cc454d41ae95350549566ca1eea4a835d2b3659b8184f7998c587aa3650f35d98c644cd3f8b8af878af233317b90b668814a90f1133d62861262795e91314b0f424879b64c5ee294f35d26239e136514a43e133d54ca4a9a1e4ec55cc632a4a820af5493c8354e5221f755f60a33caf95f1710294c3e7a2ad0f2fb1741484839cce2f31226738af4262e3361f29506ab2b)))
(br 161
(br 186
(k 7 11 0x21f2148c85c7c4b90ba78d79f8d739ede47473c86faab073aee428193d7b87ac851d9fd4c98a7a4aa42539314852e678bb8f9eee328245d1f48e322acc49033b1569121e2f627553d6422f51348c73e2c45e7a7ae64e3988ab334a12f63ac7)
(br 196
(k 6 12 0x1874150b48c335ce8b99e295ef290bb9089f99f3d98a5a3dcd340c54cfce629c81a5aa94092d3de53531768f99e7bb8c85864a5e2e40d9e45dceab18a2954e24d6648d214b55647d1d226911e57ac7)
(br 216
(k 7 13 0x1514a499a7e7b92322ee398a82a4d9424499b1490b64959c765ac8fb38cc7a8a931d282918b8cfcf7949034845d9ef511095e9873fa990b2671739ccf5595729cb32ac53a4455b14ac9223caf452956a16389f156a747ccf17ac73ddc73d24622ec738d1f48c38aa3378c8a9cf4cd3dd230f27bc64af8918cc4e635d1225e8793329121e815299231d432d)
(k 8 17 0x4a54926247dee54d2b47e0611748d2998de427f7998a0359d2889a94cd29eb1a839117bad14b852c77d11754d292ad4a66de642091908bd8fb1c9f90b90a56ab38c90ca6d225369566133d13398a42486fa664d2cc5812f321ac929a4c74ac90f40a5224431cab8ca0529c893180ae24a503cc929b4894bdd3fc093154d2938e1365071a45814063246682a48cc94b89a473d53c91b8c5d94e7b9c71998d7436e3230d3b85921879532ae072d1091c6c5366b22ac6cb1ea2a492923271a133126644e5244e624a61351b28a1253652437d828b32c661a26bd22e63aac7aa127bca549aa8c721f3748c999719ba47515248b99a45cc97bcc6ba216949b67ba94a921ea13265b9d))))
(br 171
(br 148
(k 6 11 0x21f0b34c7125490a12bd15e90b1429d8a27d7a3dcd3529e443c90aad8a36cc31eeab0717baed4a8121662b6433ca584841404713e91311e55bdc4f602db579eaa9)
(br 64
(k 6 9 0x6790ea717643a8485853a3f530e2e35d8e361a9448aa442c6ca5e2e42d17639337390b14f3f1318ba3c859528c9bc7f7b99eab)
(br 50
(k 5 7 0x11d1e4bb1226c8f2a725aa98799b98eb31ee6c88eaf51264aac489378e91d2463296a82a9)
(br 190
(k 7 12 0xa0a33334f48e9ea0ff219ed4c3dd1727a3dea23de831999a462847bd465642e42ab1865e9518299e3ec8ea42f733ce75593d28541484af371138c91932250cf5ee1223cc667e4f4a0c6642c72128ca42e3)
(k 8 14 0x131233330c58ba3f3d2172d21635c5e4851240d138c9eb53262969171ce6bc666642ccf39ca7a56f7b790b0918ca2695bdce7a9aac85a326991f33f6226319ce8f72b90b1318ca26f70fee733d573722e62885a44795e94255489a173d9085e8a553f26aea973321689cddee42c891e4a196b1c51eaa3deba90a3245c8b9b75f51c8bd667a4654f96b8c909053d51998921a09334851f9e90142e5a2a4859cf193d453a26a620689a33312335150485c846299e739ef6f1ae24541485ee73d4d562b31953cf54849daca4b565d8d4435e328fd066e1e429e428906f5289f5ea458e464c52a48ca62911ee67d4501485c649)))))
(br 186
(k 7 11 0x44c98c7d2315f211ee9f91748d21b788ca2f3322f2b48c7bc86faab098ccd214fe2e47457c85ee30c8baa63ee322e2bf1744e624c63a2acc52848eaf642c723a314bd9098f2331f9991fa088fccd215465623f1948481c767f53)
(br 196
(k 7 9 0x9ecb484cfc81cc43ee7e4b523b793fbeaac34e2e8f8a57bb8c36d47878a9678af2f62e44c54ceccd7bca45e9ee5a53122f3d9090b9691f1571742e7ec710929f219e91798a5646491c0d0b96898a133d2d32d5767f53)
(br 206
(k 7 12 0x1ee71aa663d44a9a623dcc754e7f59233492e2bec1494a624cd094c4a9c64879ef29a8d9499913a888ba1e9b21ed357d5198913212a3b150b54642a4d54998a8ced092a331949370f3318cd7455885a44791b68152887b6c48bdd52205923dd432d)
(k 8 16 0x2671744c4f65aa089ec054194aa48e93140d099e931aeb148e92d4fc96a529f262af8b8bd87b4ca090194a42334c396c2c6195e42d662254e292c5a6ef75589f22ef747dc61ee9f95f331ce7f2024b6f645cbd99a44acda49ec86a63de531913156d536948fda4989ee3dec703292646d24dec7091538f9ef5110b52943211315f445548af136a734d4a509314257b3f9e890ab64cd3fa9cf458d091cf3f9ed648fa7e31d539e91f2533fbe864e472b51123498e91742c8bc250343c9ea173f2564166280a9351b294127b291179e95f6693b40e273122e73a3e7ba068793d9f8791271398c66ba156911eecc8c7665223c902a51ee3caf48cb244da865bb1))))))))))))))
(br 166
(br 91
(br 56
(br 132
(k 8 14 0x623fbd4933340d35967b61196498bf11f1b71cc4938e3b2865c7d179e91b42e534113339e3e83a1e85d44baa92843c85738c5d1a55247c8fa4ee364843a6e1a5c73d1854295071cc5415459220a73176399348f8d798b65428d20eab9b238d070e44da06ca41cc30eed72bc73dec66872408bf34d948e0fb4f50bb68fb36f062bc9eabc84278afc1933abcc438d725489340d069e36d0b0d2e31b7074f8bf20e85b5ccf07f2fe3e83b6c28e3e8b8b99091f93b8ce69d)
(br 97
(k 8 14 0x23c4988f24c8a1ce9726b14b4a4213d3d11f5787a021c67da5c6ba4c9b8b92d516165d10143c406d2a8cb439c7ce74b812aec971cd2624d4665093126732e8974b4ca7922e2429726ca38584d0c6798938b974cea5a43ea26558a0435e2e85a3693917b284bc754515e23d1b8ea8a3d184ba23c972388b0fb8baec43a5d27a7824cb6bb25cc52a24d946cd408f245d0564a544f517b291f23857d3398c7caf3669e18c7b39857cc4b9262739267924213e62d92889889b2fe42d9348d909f4a8db5fc7d029d)
(br 69
(k 7 11 0x2bd0b1ae652021a4cacd11e4395e1b6736b9744d91e2bd8a26c499371b136732eac44d88f35d525e9e42e88f6689b315621944bb15728119a1371b0d64b926732056235c795e90f64a3467952628a91263635c79324ca1a4af47a542c63e738b11dc66c7d724d883ae48125698b65ae9d)
(br 125
(k 7 14 0xa310653d0ec511e11e9311c4d92f4f27cca2e5352371d21f512625ca3b21136612e89762ac4639462eca325d622bc5dc75928d0d35792e35d762ecd750992950ca439ae24ca1234954d9e42c493a7cfe3384f1eacd2ed4624c950936998e62ae4336a2f51628726d2e8107724cf20b5021ce7f23d7247d0f45d5e33463d3d3643d1715eabc85ae9d)
(br 139
(k 8 15 0x28450c9c4a88d7999e6598ef512e4e9e68585d275a6b909d799a665b344b52b698a12757619596d709d6988f275e6af18e285762852d4b95e242a12bd3a9b1316b9079587aa4c50a5a9b858c754c4dccd96142b8ac31d1365159b3112b2d485e64fc4b93ab921dc62744a93aaf21ccd2e5a65313a4b9e63359621c47b5d7627c9769850aecaf275366f11a548a193893668a9234957a847b2cd311ef3578b12a49d5c8a11ee3bac446a74954d9846688341c65c7526589013148d508bb2355e172b1334651c6c50936698a8d4b8792e466ac53645)
(k 8 13 0x3dc8dc7c8fa37050cd6592b6d9a70f1c6419a6658794d92d8dc1c9b92b9a8b994a7a49ccd90c2c87a3a24c8fa759a27493c2d721b636d3b0f26f0b41dae334f73cc66a4f0b25b074d88d106b90cb3daae69b344accb87a1683b5c3ca4e5d99a9b37880cc54547443d075491a2c48d4992a0e53acd0d342d264eae4335625c9424e92a9b30ccc9388dc1c4e94247d7254c2c23e9d5c9422755305379011730b05d5cc14c341))))))
(br 46
(br 60
(k 7 14 0xd314a7c478e69306539d2e5191749b0c8b8571cd262ed1ed70bb22e46e025b0b65d946459de5a41dce46cbb49a6c43e62439ae26c4d98445d09188c226d03290cb47e6207453a162918653016687726c7da3ad758861425928d2f4938fb27d8629e123ed3123a3998536b523a848cd204521270f11f1714e8719632e2ed70e7478ee43d4f09989454a465cc494a3e8bb5e02a9)
(br 64
(k 8 14 0x9b8ba1245ca4611174f8973d53651c044592e32d366bb1484b2426d2e28c9764a544b8a3319e625c938b89724d9a2025b1dc934d82a99b171368b051b0e5afb7a89b1767f126539cca36bac46998e3ed461652e2566686431186ca45cfb14677ab839b1c6ba8c17cfe45cd297a5e3e1a73d03fc25452aaa3294745194f357a8d331c7188334cc77da5c30d6294a8e5ab911f0cb2d858cb1b279d5e1e3ed2d1f7318b95127f1d4c52912e39a4e157161f1b23652985a1e532a28b93187d5dea47c90b52516c2d90d227ce729848c5177292c26111f418be24cca97098984738ea123664ea728d0eb50ee53e0223cca20893334698484d4388399a9347c71cb57211653a130b19653c3c539761ad0f65c5daea9)
(k 8 15 0xd7197171cf091173090b4c50920d044cd4166c043d46b9fc4dd3c4d8a36b95f330af39a2c699ae35ca279a52fb09b25dea6c8cd49a3e3ed5f175891f0d61cd1e61544267315861e85ca4a090f948cb98c0482a828b8eeaf11e36d1798a824ce02d726220a028711ea08e394aa309548b10f357a4f210af136b18b91b87cc433e622089b3ecc30964a3443d9e2f88b2ed364c5011164b4e74bc3c9ba8b0b0ca4988f3bc5d8622ebb6b88f41c7d91f1757812586b1176516490910f94a6e71abc1061e8b931a096280b5d5295)))
(br 36
(br 60
(k 7 12 0xb6887619ae552929488796b3545077a491fc8ac31d105426c281159514694253a4692a5ec844a9624e89d21c4dd2c6c8d36b90e4f16a731f6274bf8fa5a73b361e30d1f19a4acb62e1ae9d82894a541dd029d13a73ad613311174e84ecc5362744ea558623643d17ab9dc3ee631f09b4acb59b01)
(br 64
(k 7 12 0x42d17162fb4244e90f5aa1c425014ab0ca7a1ed725284909268b21651a21d6a2758ad909599a2e42e82255f6254738485ac251d4389d17616ca33b93134a558643cc312b0b6bc7c0828722c8f5a8db13629164539051a424a31fd2af50595a8d330ca31fd2b2d)
(br 70
(k 7 13 0x5444e91f538cd2bd1f8b86182cc47a91b47e629ac044063f411f61be1e3ce2e45c7308e34cd7a7d5c4c69e238e7493b8b4a42cd0f75259a579af311c71d8f8cd1dc839cdce35c7dcd443e2f312371d7aac4848a9288a9809012f4c530869a2c6bccc988d74794f1758b647d95e1eb0743e6a1f6b11c6618e8799f70f1367d8823dc63179882c8c44d98612c9)
(k 8 13 0x5ec054110e80a9221c28ae63e2c5ce30c579dc649ee4d9ec56ca98f8b111cb53ba1c15c9b3b9ce8b3087ba3649c6187a133108f9857221e311866321404d29d2627a88dd25762fd1723a98d2469cb64e0c67f0c68317657a1c7b2c816c775ac9d4b1f630e3e3ecee73aecca0af26e1e8ba0b3125b450af43c7461976f530845b5c47480cb50e10645c3d174755e16a8b8e5ea6110e4c4a220a02551ea3368235e6269548f51766199430cf5328d251162349059295))))
(br 26
(br 60
(k 8 15 0x262b5274a91a64c52d5aa8428451c3c7dc1d6b1d0a327d6a1f649cc53a274658d2814ab0c4e8c71b6ae93c731974b1cea59f71b19e4cd2d7bc5d05988328e6194c2b52665aa84958e863ad4a4a629d2564e9b0a13648b06f5d9168f0de7362831252a932836d455645b211278b8db2a61f314eb5c4f8698fb3de1e3fa4c73a7cca4a8690d28f133809cd5224c45d63290a30121e3ed2643d173ee3f314eb34348104e640b656507319e8198ca56a4c443a8497a4224ca26489b1c9849e933908db98a053b09)
(br 64
(k 8 12 0x15156531196398d31d11e8bca41c8be25e9322ce634c249490f41e3a0e5298483ba9c8f2864e871064fb0c4c529439861545188f87b5d52184459eb295c99216a61931aba4c51c7cf5589943f9161cd8e3ed2730d6ac52361de4e8498630c4399c988935898a615d8cb49c34d2665b0c2ab5cfe51a548f8a14d8936184aa4280d1443e6a90d642851f87a2f316b883a4c6d936a11b6618509cd4f6bc7c71b66129d)
(k 8 13 0x20c718fe8710e551624d085b1d0ebd08f4d90eb508eb14b5439a410e87a13311722e65296a0e4b61684d047a9176688b32c04d2a90ee988730a31f39d7222d52484510c5920bf319cc319dc669923ba4c5ca124c509498a14d9ec2d9094995e0cf210e451508fb4259223f1743d0b41d6241c508dd0f54a1c8392616d5230ce7588e764a2cc29d18620b72a48b149cd721d09509292c4395484164866882c911f619ae23d5eb12c945196849444c50e578871caa44e89d5788d93b311c74521f1d618af4dac4c22bc5798490b245e509a0a6245cd780aa4d295)))
(br 64
(br 150
(k 5 8 0x8f962b909a9490f2e55224c9b21c51b0d626524e61ad44b8b5439361858695)
(k 8 16 0x1ae4ad945588f698fb799874f18a9f186b509b8d8d79090b35e5645c84a562bc59214260e1870f46c63c858a3347ba6c83c249792b8bb5cc3998a3234619f6cd314b58e82fbcce30cd799ef3d1ef0129e619af2b06247533a7beeae30c9b334c52d430a56ca930bb24cee25d1e5f9314a8951b6539ce122541dde671c9c478e34ac245fc750e05f4f8a37ba9e653157213b65126b512a9f12b4f13a268eedb084ca52ae312a4fbcd864fc4ec3cbb12ac314e87a4f0b6bc7c4d89b80a5227c90a3a9b35d8a6489712ec53252a0ca84ccc32c3d5210725e3a8712ec35ab2c468e636c4d0e334e9e42cdb5a8e7270f362c750e5c8313141557651a5484933988fb4fe429d6b8379542d8be2688734a7536a10a11415ac249bc750e274c56b86f3149d4d8590eeb540586d9))
(br 74
(k 7 13 0x10e39164559ea2ed1a6112745ccf3b90e7aa122bdae6906f1c8e32093d544ca2bd3d4145fcb54b0de1921e85a0b51127618c357c84b221c478ee470c33f8af30cef4f26221e53653dcc2b10ee1c8af588a09ae413290943d330ae99a1e392c4c228499c04d2a902cc25424c45919562c9)
(br 70
(k 8 13 0x2f50110e8097a692022bd8a612663084594e336670f1ae2be1e99c5c948731493320c266245d1b263351ea4cdae57ca6024cd272bcd726309a0aa4399016b90e7a843a76120d6848ded9404aa1ec3fabcf50afaaa7e8720a43a3a7a9315e49d849ccc238cd7146f513a872c884af2610d698a750134a84479423dc379cce3208fb17e8b0a123e6290a53172886f0ee7a8c43b94453a667da2e4132877176d73d445a1c3babcb215e4dc5c3111c2ccde21cff4f0f6f709b99a2e7330ac4668fb143318791b267210c31d5060e3ec8fc84588cb318b843b8c20ccca8bee12c9)
(k 8 14 0x181505518f9ce5106e24d7224c7721cb210eb92888716662b10595889339ca2c914b16457e4484b24939921ed7231908d92e4878c66230c97809a4698d39e8a2348771e73d0a6511a51e0f3c6cf6521ce73a888fc1482b1c499ef33a087324caf2e24995f3f39c3920e57a529f9ce699091f45c66a6aa289b47caf98c3c6689398ccc4f4e75c90f2c861c7caf98c856211f43eda2e67b210b2a0c25926126224d720b198c3cc23dc69c3c71c245c8d798a134117e5783f9959b0134aa449a5e908e3216c74388710e8e9341fd0e556294f24280d143d87b4d91743cc44389b1ce43094e87f08f9e9ad211c687073908d61af4122f3120e39c850e9d10b43ad4d2a1))))))))
(br 141
(br 101
(k 8 18 0xb2a4450a6c54936cf09b7b8cf83aac8bb0c5089b73898aa5431424b0e6a1e6c83d4d3b678b52a5562558626c80cec7d9ef531364c498aecc554b9c4c5ce7da0eab15248936cf1464db0d262fc66bdd070e6439364c522cf206c340e3c8491f44cc3336424068244d61504bd314cd2a6537d14e4a5312134342d6a2058a44c3a91a915089ba3a94c4c59b34f526244839b2a029154b6c186711227fb28bf30db22fca72ccabbc86d97aa7284b32ac30cabb29176c955bcd0c90a628daf8972acd938d331cf43109679b271a675f4d8388d2951225d23e8ea5a0de5d236637908d516627a936d9548c31872113661cc58ac9179285912da9da5e99d863a3350112280eeca2979c890142f038747e5a122c3336426ee5347242509614393619e99de5227a98126e7ad86762d66226cdb2ad9a262b52666ca458735)
(br 81
(br 97
(k 7 11 0xa189b44ebe7f133a19479a9034a5368f4fca19139a90b1ea7f3154f1f04ac4ec229c81927134489dc4d374da56cf044a9c8fa3d9a3d47a93ccdae88fa58e71ce8f3989b26294b9c9abecdb4ad2f0f09334e1e0ff13415e61fd357389b2633581afc3b93a2e4c927512c7)
(br 132
(k 7 12 0x3645c93685a7473ca45c85eaa6526c97438d793a8bf2f5b22fd0b4e8e750e5238c64b6473a7473ca74e731ce4a6ba33d9a4be0654dec516e2516c22771fa084d9b75f47d0f98d9473a9633e064b952b51264390731db62ec4eafd9e4855689)
(k 8 15 0x2a495a6f1d0c55c9373b19e475228090790b3480a529abd46292633c4dc0e6b310d3262a940d2218f7719e732576323f3b668cf4ddac41c50cde3a23f3b23ef50f6cd9a867d151d19f3b96a524d5011cf0f98de466858cd52d9d9357a89126d011ce4dc0e635d0cd678ab3358e44dce0e6cf0cf278e75d09b67aa4bb08f678b963b34de4ec83bd454a449b0493aa02989794c52247d3190b354f3319a26c85a0eb9216cd37832607313354f4109bb291218a4fae85fd7541a593117a859ce9b3d462a1cb9549374751321cf526e061b65f98f1f17e99c1c2466a4d952e766a2c43d1f31e8e97866ae4bd2ee57ec643936bb31dce55bec475216797e5e8d35c854c744d59e69c4d0e4c5ea2c536b5)))
(br 71
(br 154
(k 7 13 0x17f372b6b9242488b513a14c8758a45ce47c63dcd26186b10cf58a460631d3350c4c458b129eda5868acd1074889139cd95894294883ac4a1a48a4cdc67c1cfbb0c9c1cf7b19a8921f9158855a9d224cc8d508c325391216949b37bb0bd4ab9f62446f6194e43ef67b881b9c87b0cb9aad6b31)
(br 109
(k 7 13 0x122a950d0b34c2e4ab9090b9794f38e6219ea9276530910b5c89d4a61341192207571cf4531d2166867274895c87f34d0b11240aa5222a4d33150ea71923886796c5fa450f5495f3f8cd2e58a85a2c7a93738eee42484b369e31e2639ccc738b939d034e9662171f39d4ec3)
(br 100
(k 7 11 0x2acb31c46197a38cb9162f51b2679cebe7f1f6598e32cebe8d1ce718e34c52dbd8e34b533afa6c718cf8e90f1c6b136487a7662a90f552473d863a968fb3de624c52da0c9c7ba2630e1e3de3a44e42c5)
(br 163
(k 7 11 0x1370bf4bd33b88bda4c2430e6ec88cf34d274bc73ccec31d1435894230ca1ac4a1a48f5b48e7516e230d4b2fccdc08cf80cb4878a721eb1c0873bec8bbd6c230ccd80ca4a1907a7873b153f4ce2641d9b21)
(br 73
(k 7 10 0x33c67bdc679137bca454e631f17a679632f1a667ccca19a685cb49889fa6ca9bd8c333da614ecd44c81b0d8a41e176b08bded3641d5231c99a0e8fb9e862831730d8a41da78f21244cf5226cd94913336437d)
(k 8 14 0x2fc3de2ebd20653b9c8789b49dcec31ee39d7eab26249d9a336124de26cf17e49dce42459a4ecd2629b44d9e39c73a272742d8633c9b34d566f22e738bf39d622fce74684cd5253b350926313678b51ceb119e73a6c85b4a62a9d865d055d5258b349894e9167866aec5ce0689b3c81afd5644c679c6bf31d0f29d868126240d1320e9b2a48daf8c3628ab30ef644cc730e4e136e7212489334db3c4db0cba33c619547118638d0c6791625cbb5e8ee59a6c98a0e7989b2edee22dcea91625998e8d20e55b4cde2fc69aac40d9a4c509488c543b3c364e35f98e44d9ec340e3ca0a4244cf53ee522d45ea9c84aa47aa42b12e9272c3095048fa2666c84449b2549133d4cd58ca4de40467ca467d0466c85037d))))))
(br 131
(k 8 14 0x2ecc72fc6da8b092763ed915c52224d0233c9dd0c53b15622ecc733d431d0abc893b47545b8981408930fe591ac53c7d62508f580cb437f796049d4891319a6999e71a9d33589815088d274819ea810935396a99ac458a86c3350ab4d933899474ce1226ca7ac499b1473a757239d2d66c842a44dad6122accf1b72d4164e2fcc936d7341176638db38d4e2ecc71ea63b6cfe29cde176699b67f1bede3344a9269121ca08c95594e9b6789b34cc7878db24eb98f83d5525894edb24c58b4c678b5aa8d662a6c378cf9aaad7e7b12e2fc96b4d261b684a82bf17284aed5233c648d45046b550e75d9acfb4d87336c4bb4c4db3cc7508c7176cf2c53a71)
(br 61
(k 8 15 0x33499a445493b0910ebb0774a8b34eb0c3368e8ba4c9baac44d41424c39b8c34268e938732f62e9b1131228b2d56644d762cd564cd36f70774a8c36293638ccf8b89b2ecab7b89b36e1e971094d895275866d87728682c7d7633d56e71ee4154745ce73f90545cf720ae720a8b9ee414db7397c6d9ee6faf9092e4cd978c3878c9212870f56d9ceb90974d5433f9319398ac38f849a6e36d2795b3462b0c458e68721e9b67a9c11ab323ebb24e61992b94e92e12f6dae4cd112c3538c317b0f166cf4d8f755b1c6d8e354966558db1b6b12aeba2c5610e348937311724dc849a9524dc3d6a49c9320247d0f5aa5c67a6cab6192743c71c054e406823d4ab30ccf1bca1936931568089b95a6f6b1eb7d12730dc679d1e2e2a4a7136cf34c54b8c4a94e1131f54b6e12bf)
(br 56
(k 6 9 0x21c9b2ec26c9d61b9c4d854b3498a449b458b161b3c6797645cb361a5c4a93a4d84dcc52b4de2e26d864c682bf)
(br 46
(k 7 10 0x2fc8b2447da5c930914a8bf2e52eb50b14a9262fd2eb30952d50e32586205723ed1d484698e48d4d522a717620b5f2634f43d4e53d9e41494cc5355fa6ca09054d66e45e564762626aa744c2fd4f0f1ce5fc5e62a9)
(k 8 13 0x771fc4ae2e87a5c899134d986cf13661956e71b633d4f38e622bf1740e563dd059b8c530e3ea71624e89344d3747d0245d471871f48afc2cd0e2ed0f4b91330c9b678c32adce49c61cdcf518a49cc54e226a912998a6cd310ec55f8842cd0e3f898a6f1743c61c7d4e2ec4da9cab7396f13689aa49367864a0687cc51318b1f1a64dcdd7e351661fdce26d9e45c8d15269a445ca743dd0f53e629ba6d7e4dc48a6a6dcc41c6c998a569bc5d0b43d4e491662cd0e3f89b7392f43d2e20b2b1231f44d9e19e911a6b926cc3539412d44eb0c30e06a75f859a1c5e9318ba5c55b9c8f93589b3c628cf488d34d986a716a6998a315314dafc42166871fc4fd5661b9c48a26cf12245d7238d3661a9c4893a1bd294dafc6a2cc2758655b9c43b3c8296a61afc33cbf488d34d9865ca9c9267))))))))
(br 101
(br 56
(k 8 16 0x1e444a3449a444491e35cca2457d12c578ca6f51d3511622c8a28b6cf626cdb4088141c94b9cf3252b3498e3136bb23eaf1c626d1f5d9953ea915e12161a8c9099e47586af44828a9f45840ccc8fd3d413789f8bb5c49b344fabd52c50af07b459cc8797671a6cba1376126751504ca1cc8ba127aaa451a7c424e6b306a366629b4a861a8c3a86947abd124c451afcc321e4a8ea8f0692ccba730e3a8a6a8e9952221f311461cd671d46b246b8623c84f11771c0d22469661c64760639a45461c69111e8d4d90f4a55d09bdc5618e89ec3d1f98ccc898f79991f4a4df4f0d7516c24f47398c5c4a5af4154af4514bb6ba3a21ccf578e323cc7136bb2ccea1a4b32ecaf4a880985031cc4daecb34689893643b8c98cdc51d3b9091798a5ac7126649cd7aa1)
(br 16
(k 8 16 0x42490a7cab858614d90926cab698ab26d925444fa044f95e474ca2ec4122c858a890229841b70930e164d9a61846562c851219f0923a84a1c67bd481a1651956c340935227210db4dcc4f2b51362530b34d0214485c851226cf226c792059a0c28908ba1ec35a97681102796291d1029b64a541748e995369a87ba6cd32130b2f3355a909263455e8559ee9b34d3542d9a9125e8ba5634e3a21cdb16842d8eab2ed024cc22df498d157a204d905a408c4796284dc75354b44da8a40cc56a21ec5262d342d2aa105d84a829a861224a18e87ac5d2b47d35506fa174489ecc90d29f14248aac5a0919994197c25054d48bcb43484ad84c31da2827a54628f244c045e89a44d2b510d341948ab09189929104898487314edb8e9ae5d22e514c0c75aec505d62b3502a9)
(br 26
(br 80
(k 7 10 0x1a4611b67915234869309313c9342a5021bc8734867a04f2550873f89a26c1bd8e873083d0de81a1cd2bd12623d22348e73c902b50e62c91d308f264857a3cab38ca231467aa4d342cd240a5482a268ea1253c1373389848a6e2f3109b98c27320de34a4455992611e45a31d0275)
(k 8 13 0x933652913663cc44d96b0e75908227e624c51d4b6f39928290df57a4c484a3a98de455b321868b650ab2c91dbc95dc8a63515a85f8a2349944789f6390b559d59a911462a90933c43986a3252c8929a8a8298aad6a8107226cc233ea226d9a30c62984916c8f220f1326255a446911d3fa1c3fb0c5a976c5408811229b64a54558554f82e9cce34988f2d45a954f613e648616290f74487ca57a5acc49492624e66175170122f4134834a4498944614a89316a30a3c7a8f64fc04f227ac8d4541404244db5f89b649743d5511b72998ad49889b899316bb1502a9))
(br 46
(br 84
(k 8 14 0x15f291131d15e26c952528d30d44136c54f462ca46226cc24a4aba8b174244d9266113e4134929144610e6949051a0f6734a437984514acc43253d2266e4748bcc44b6f298cdc6c88298d14e62133117a8947897a3e8bcc5c69115184a165f4c98bd048b91645d31515ae4c48917a499a53607f2fe529f6691338c8f48c0444c8bb5c35ec298aa3096784894ebf0694594ec54f853ca53121f1d2fcb56d93144c48c243cd0f8ba6d9281)
(k 8 14 0x612044f9e45389b29d8659a446c8f21852a1442a8c2af44b142c8ea36d134742aa171f13685e3467b324c68b6509725b852c8c344d1d23b1fbc953c8a63514888744c25626849eacf22662a8685b6c87a6a859210c31712e47c3d2a51b0d0224443a8c47a6cf2b50acc0430a9c9b44896a5c6152c598c3519cc859464da3c4fb8d22bd17659884c7d212c30f10f4891243d035121e84d0cfe2058a38c89122814d8b30bb2ccc2489031d1b240cc51ac9))
(br 64
(k 7 10 0x47451b5c8497e9113644b2454830c4d928d08b4f97e4cd56184bf5487b98e5f9866548b344f94e1cd562349b12eab448398c43995542474cd08b8e9fc8eb6497ade35e6e35e530f54b144f986103619fc8d648ab62942951316792933c698492133cdb1b71d15709438550e522424bf45c25d2a33d2951c3d86b5)
(br 80
(k 7 12 0x33a348ea444ac24578b58ba6c57a1c4752d4489171848af443b167a1bc694da3c808872258a1ed1a2347b4aaac4b84f1ad521c87a2a8872258a244695a8ab3252a20f791cec52428915301469cc3794642e264389b2258a0aa34a4c85a1d6a26d1d0c3054c51ac7)
(k 8 16 0x15f1d30b24314cd8e8f733455a52c52f461b245d95661a88519ccbb26b4b041398ab366965d8c2c509bb98d661a8ebd14657986c906f2bca746b364248494b3602892d2196529a9992d66207f3296a5e9bc933268254c8fcd40d733666459a55347e032908f30951288ab4a4820cd308d3330d687c5c3b3123f414691d0bd6b90f7a99a848c35111a196530144aa4449094853134857aa40de8d548e424d526930a541fcca4684cd2664aacb309b7191e551c68d5e93111e55131399c68d11e5f9664759265262955484f957011a42fd21a8a028d0d295669214d44dc7498e348fa3b79594194a225c4d1cd456a91)))))))
(br 81
(br 151
(k 8 14 0xbb1b73f2a7032870543cb7c845dc7c669eb0b21694d746992d1771d839074b63e21c64c4dce39c649fc6da353531487b4d5e484af21e94ae487a3a89b149aa3a89aedaefb20635e1e3d63e0af55cd49dc74a3ca62642cb318f1347cde39c89aaeaf22687a3ad77d8d756d214a4a1c74809eb1f53ccc80a1642d0590d043150f5c90f40d5e2c440ca5317a88116158aa3354a45f8ab3ee8b3189ad4a18db9ea92989030bba8d846cdc63a1b2a397399c1d319090317e8d1fc63d0c6daa467c2e3e33c892169d17aac9920c4f52f4a1b0cf4679034ecc62643c6b9a6fb2c298c4c67c2e5309)
(br 161
(k 8 15 0x9fcf4a38c72d4c373cd457e667b867b9d364ece73de7a424b55fcc46054228edb43c61c4c7bccdce6c8ba90630d8b0f9d85d90f39c4d09216b930ccaa82915ec8435e0e8590342c9db4cfb1eaafb0e1f2d13f126e334d4e36d6a1aec334e1e1ce9fa5aa727f332d60641c96d1c61c3c99cddf628e73ccc6b9cec318673ad6271d1ae4fe3a858b534cbf0a6a59ea5eb0e1f2b1aeae8d736e6640e821ce6bac69db346dc754e474f55a8db1b7534dc6db1c4bb8e124dca5a764d53d89b5cbe8c74fce29a8fee711edb61c7c18ec3266cd516164dc73c7e121ee2c732424c33db9d1f23e7baf62729)
(k 8 14 0xe7081a993a9bc7c2fe3a19e5fa44af4753b0fecd1929ab0e3f0526e9a933515532da69cde3a4ed3d9093754e5a4dd451f73194c3c26f2d4a61e7b8b1b0c4fb353b8fc2c4f8814a52125650cd56a5c4a5a8e2563f2128f4511f90a568ecfd8630cf745c4c8593b9e94739c9d9566f22cb59a93b0bb2a6133d0b99d9ae0b99fa9d337acd63e51ca3c24a996b3f2f6176a93154e7d8733149b5aceca2a127d8b15acde3a47c6dc24a709389a12b529634e1253cf48f94e5acd444e964257639d9b33266a29af41908c936c485ae5dbec50a8e476429aad4297354859e5d9af33506562ec7d89b5ac74a297233e6e63c3c7d8cdaac843ed0b5c9c663c7e5b07)))
(br 121
(br 56
(br 97
(k 7 13 0x39c8b21e20696a425da390f40c8ee4481a24734090f64a5c25d122427f1e48b2ea9e3257643d729b10f4b92243d2ab305d51d1e2fa9a9928f44898d1d2a48abc588ea2e4893785fcc498c868e2e66a40d029d122be9132fc87e3d7d3785dae49d408bb23eb93166a9f)
(k 8 15 0x19a4bacc27e0ebb12193929878bd4752d4d60e82abc4e8bd5087aa5e95cd51d4a6c243e622d6c793743db71db8866a0e8f39c5da7c4a61eaf7dd3cb4955516629494b26e5a334bd908b92a4b5afa9f2629d096aee62484d62ed1e9b5f862dad7d3249489d4d88d3251ebb0f64685da3d3662afd5e26c98d1cbd0fb579314ba4c26d26bea7da71709b5497a1929b27db641c5ca3c9f699072e4cd20e9b5d883a3f0f28a5c88f669930523f032568fc5d5f3309347d3e55d217b9ce2f5214d60e4851d162a9136bb2f59e13e64aa4b910e89aedb62c4bb2f4b96992744c9099e6d8cfa29c67318a6dae5291135e9926da3d5e2bd0342cfb2275d23e898bd87d3d668b17e8f8bf42e522a4c9968af828cf2f53b51482b364341))
(br 46
(br 64
(k 8 14 0x23e8791630cd38b9f6971864797e911769324e9d8779692645e0619f2d5da6c47d8a1371711e34d3641a2cfb588c55fa7c9883fa457e217516184d913512359240cc321d8aa713e4989f3984f8dc5b43d2e24cf548ae427693de702c8ac22ecd31eb0f18713a88556454124e23e1f51968d91b3519082abd4bc9ea872e65244d272e4a72265ca5e6ab509b44c93a269f1a6939a847b3464a2e9b968cd44e52352136f244e042fef351277618e91f14f0f44c5fc5e62a9)
(br 72
(k 8 14 0xc321633cf798a6c8facc46952a70894f6e29889f2d6a2a085a99351224bca4298ac68a651622fc5fcc53633cc3538c32a464986a7a98b1615a92863ee3a9ade4591926197f31a29cca795936e3a47e6a565354769223f2d1871d4d521448cd2c869c3d0b45d0516a69c7461cd47ba6626ea2a5cc66e4c482b3d7d2278f242c9152db19f35a9917267350bf1d1628917a591b331a2a3c45d6242d6a13f215e9274c552e30c38e844c538e4c39d64461cf64224c58c3c5e95269c5e622fe6ab9)
(k 8 14 0x4989330a8290ae40fe62abca74789f29d161947b22c47aa67f20d36164908b230a3c7aa3a98cdc5fca4e34bac4262c3334734b93e1cd2634c3166273131278c3328f68f22f294d89b11db0985215a9e4679171889f20917a096109b9b913a291fa989b94cc4f2a9252538b9549051732918b1d0bd548bd3254f51309511161dd86290c3a89537918630d53479c623ca1de68b2d0cd8b89b85ca5621c6bd14e26d5eb90aa3ed9a618fb44d3dd88afe685522ac6428915f34ed20c8a722c61a936b564922e69b5483949caf1c69b23e8ba16c396862a26af0929b948a911394889b6c938eac4c22a6826644788f8ba26613248f88f8bb64479174a53689aa6621c6c3186b50e64db26429515e29cf26c9132cc4b883316486111e66a2643cc541548999c76b24c3362e87a272911766c849485f91eaf1a65fa6e2e89cc5628d)))
(br 71
(br 36
(k 8 14 0xcd29c6698aab1ce53a1ec320696a42bd25289b3c5e9f653a34968b94152da891d26f2d48917989273dc73226435920a30d1744e62336424a5612535121e43d866790f31107bd9132113d1c5ca629088fb0ccf48cd4538bf4c541288cf234c22f6422fcbd489bc41d058ea424cc8b8788b89b6c5b545b097243f227b8a73993344c46a6ea2c3e622bc73c1c579530f9a90f96854abe0ac918630db230d054c4439871d818bf2d5ea244cd17e9528243ad65a81)
(br 16
(k 8 13 0x49d4550461a3e1772709557b142768a99a6e2e22c9189cc41034f3d5318f89ba3e85b0c8fb3c5aa62509029f938b523e7ba46273516a71854c0e3e30d532e34587959859271865f9ee9b8bcb493a665798a19ef5516163ec5899b275144ecc61e43cdb2be272917e1957a1cc79618c31236b378b5314509beb21429b142c5142a934d2626c5faac5fa4c4d94ec3408d33eca74cdb71d11f61a26254af122bd18621db25797a6312a409564e11253922631566a2b2c32e6161d4792059115e5eae42f4ca4e88a1e4ea891ee99cc5362bd3d4c5a721)
(br 26
(k 7 12 0x4b062c936c30a82a90b224c85ac457b249aa52a930a742bcb2288b130a544e91324cdb4151d5889b2549d2a66232642791624a853abcd31769d3a887348f534cf2a121e82a421d4ab15282a43472f25ad649630cde504650e69b2a592334a96d8649d4cd0fe9d9aa4430d6264861a44a12e4ea24cd96292a3d47aaa31d48461cb56a81)
(k 8 14 0x2064a53116d33484c230cd29d1ea94a5a1bcdb8e951308db1b7294b5622e4cd0c632b248e8d2bd1b6b190a243484e9a459908a93643351390b24c2184a719a2ca4c44b24db588a917e4b36ca28d16936439c84b22ac35d1c9336c8d1a4c29505e973271b7139085a9bc9336e3a43c64a9e8d2566296a840885126c589fcd34e89d0631dc966dac48ba92c9328169652a30c4baf4aa910c3589921f6b1224a91725491255668a11946c93450a52556286ca6d1a18491162c34a8c30d35663a872456a81))))
(br 61
(br 36
(k 7 13 0x11d1eadb2522071d4b5b664e4487a52235054a51d30d842f4a2308db3a861415294e9354751b511ea9687aca5122c8f54b72226ea226cf5b0a044aa0a2a7354752dc8861cd45acb4acc76a29123e3dc9f13b61187291874513eb987a262fc5cac271a6f5951e2f3117226d0742e6626d4e13b7d2046997b5951e2e43c5c99b912247361c84909b741)
(br 16
(k 8 13 0xc32674550493a3e898bf17f47123598bcc46793e1b327878b324e16275514c63e18a48ad4fb136c389cd434d022567dd14e3498b138c718e4509bca29c69317e81ac88fa6eb51eea74cdb71d0a1258bf38db62c531a2879224ca16a9719a9f2fd032d11f409b629c9f107649b64098c559385c98c559a8d98591717b272bc8bccd3628e8ba6cbf69c843dd02516fa28abf23eafa38af3dc315634524f218988920459a4c53cd61633ccd136c32fe1f29)
(k 8 13 0x66861a8855af4cd908650cb214a562890c93489b3dcc24d45c8a230c85129d14e549b21cd9213b2147457ca5128d2422c959505314848295051989c634ce61bd565ca842d4aa3487338c9d31931242b519e30a749a45cc38988d2e49aa75ce9112a27cbf6689f2fd72488c534cbf4d90f29d8681141548871d4629a5424cc8b8c387cc453c85290c258994508d35c9d53a27c90ad47305a66a629d3c828ac4a14a8b92d43ae048b9871313a4d26e4eb9c79488c31762ef225a8e6cf3dc4d9729f12287afd0235)))
(br 51
(br 36
(k 7 13 0xdb56481414bc9c72d0f54f5032920a9497d38d221eae34a503910c58e88d4a44ec141ddb637c74c23d5036118a316268f861d160a2fc5fb1e6f0ea46b6c48d64818e90f47c87e15919691d94d445397239d2da28a7948db1bc818e9374a63e898d9133afaaabb34cc38bcc485afa6d92d64d045591712a594c56230cf727d3a2459a5e86697a912757230c4fb34bd10e5eae51321)
(br 26
(k 7 12 0x6108b1357a136c914eb1328bf1a661c742cc856a911925c9c61848b1fc87589d4438e33492244c873aa842c53716329329e49ba5219b1742c64c4d5644c9b71a544ccc25e5225091f44d179888b22f274d46cc2c5f8e67ba6c7f909132e6529d116508b532454afd22284499431317f1d438cf2fdea2ec871b69f2fd722758681)
(br 16
(k 8 13 0x65226810db5c63a9a87da6d274d642b90890d69b9089e937219aa748e92182a16484c38991d8b9434152d24f3524f1db7b8c21f1744e6241d139a8b92d5338e90b24c99b9cd910e4aabcbd90d8447d1345e622fc5a9945fa065a2fc44873591bc69a0462b6e3a17e9f30e6b3712a2045c99448a766a2549113ab91871323ecd1726cd66437d2f289889d866a50cfb96832d45850c22f52240de4448f240d863a226b545cc329c71a5689d9c8595bceada27481b0bee423ed2d4842753662c5c45c4e634518a30ca9c18c3ab89b6989b2bcc3538d34cc69abc40b162e2244995f834ac4095357898a75261729)
(k 8 13 0x1725a86d90eb1324ca2f4bf2e4aa9108b1fca2348c322d33484c264453cc5229d1c6628cf4ea842088724cc221cca2c8ab24cd22ac651645f9a5929511f2c31744e6226c919a8a11bcdb8e8e32ac399ee4fa7642316528d0c9a889d488930a2509bc7db6e3a1f68ba16e309b30cd230d221ad9a9d1362a9a6b99085fd1483b8c6596889d444ec84b194a2427c952fd9a2ec7db348fc4c4497f1d438b519e952fd2212665093629a6b51ee555c8bf29d8681))))
(br 36
(k 8 13 0x9a811035927b2910b336f32d23b0522e49d5936c818e91796e446d90b96a0a19b1d13b3521671cb722911b682881d663a42d134a505474c24741363b3b364f540d8421eb9288f5409225160a2fc6f156db0a3591865fa063a4dc8fe14a9e465a42e53511558f893c7e0a4dc3cca494953452e61e15637dac5dad6811ee2ed4e2455ec9172b092d71a6f5917661d1e2e324c322e27310bda758630d925c8af1168915eb9b78bd22e9b2e44db0d762548717a61a7cbfa593313ec31364f9131766c846191a414de2fd0212321be905485b631b1748498cb59341)
(br 26
(br 171
(k 6 11 0x598ca5a92a2e4ab2717a5bc90d659f0b113516624c66a54652c522e89a1e8284ac5e5a2766a43e52a90ca245c633458b0d3a33c5db0d027f1565c931a2a524766ed3)
(k 8 15 0x49c3a94240cb4258f740c7489ca4515298793d5662e59627312628f883a6e3a5152d4762f7112299840e6572be91720653910a71855d2d5224c53a2eccf2fd035115e2e5ee2bcf7148f7229075556b210f724e169092d8bd041853a0d26518690ad43fa75221cc9107758984590a948942694a85aa3a872e45f8ca4aa6c1fd7e9118a5f99e2753ec340834208ea10e7510e69508a91427315ee34a87324c591626c9d48f9953a21c732629d3c864a9c71abc55b9c5c9869f13a71afd2226c81b0c69a1cf71a661a7c4d8a17a986cf0f5699767b89b3fafd022b10f44e8a5160a227312f249ea791263519a8a2aace32e469986818e8731173096abb2269eaab6f23e98c9e4375))
(br 16
(k 8 13 0x2fc65122244509c655184514a9dc324a91cd2a2d439994554887350861122508b5909a53a8709f358d319ec936ce6254913ba2c48485b8c731287a1a49a4d47dc85294e921144592285122e358d37da3f21244ca8918a224919a89151c48d647236469986913788724490a25b6245292ac4da74e3499d44aa52284e60895898b452633718b293289b17e8724443b0d3a7910f618bb698c530cdb439ee284bb176db38c8fb0d4e3148fb6ce334c4ea2ec34f887a169b44cf514e81a1e89b0d9e244238e626dee244d34fc5c2a52287d3c81b0d4120687ad57e81)
(k 8 13 0xfe3488730a74398cf34a843b91729d526c834a747350834cc44dc85928d0e630c732c8db3643f91394aa4c2162611a459208ab21c55bd51350a542345f9a50e234de11a9d3b86499461a74e33f846afcd317edb30ce6911261ce51a89221bcdb8e8bd2d473c5c699ac6ddcd473644eb0e42154399574518665968db19a61c8467a1f5194a2423e9f668d93dd362adc610f4a58a9f136a76d862a9c5ca5c9f698cd44c9896253a6d9e26c24c9126dee398c54fc5c26e2e87d3c8fd04b55f88f94e4fc5d132628ec0c539725ac3d8681)))))))))
(br 131
(br 71
(br 150
(k 6 11 0xa2ab2a7ae4ad8bba7abca8b344cd8e36cafa7c7c40d4f4587f2a467b4d4e2acd35a8c726df71d1b70f1ae4dc5c33e062f4ab69848b3dc727)
(k 8 14 0xbb89a2f3323f4115e8f93393834e273314327a293349e83050a8c4e66176207519ec4d0f978db27ca191a33d53415263e33c67d8497d24679934193c2455a1252d72544d35799a38d4f1aefb1b7091268499a57a9c89ad67e35c5797b09226859a6b915ecd9e869ad4a71c78f1a655dac7daaf593264e38c698d351daf4b1ae2f49b848c75caec5e93e55c9c5db366638cfb2122ad736b1026bdf471b24425726bb6e83210ab14373176f52bce79986dcbe1e1ae35d13b9a4c5c8e2a1266e726655abe421c621cb5699336b97eab292d4981af96f7a88b2a542cf2663ee069f938c71b631cbba7b35271b64ced240ea2f58fcd45be1e5ad09a5aae3ece736557909433eea20a169c246da9c5d9a6fb1a6b5978db29671c5c71c246d9c6a713eb59f832556fb0ded338e4e33cab3ec50b6c6db4e6f1d))
(br 56
(k 8 15 0x34e7f1d09bd863b4527a4f5a671c84c88d3b8a432d09f6d8af35d361373f5146999b214b62f4f11d6b9a612669a5c9f26cc75c8969c64eac4c923e8e8a69f5d8bb5e873dac73df4c91ce71a5b3517a4ea4d5efb15e4043d5422e5636919e6391347d7751183b99ce87a4e95d866a335711a7795465a0cf579379524424d625e93eb9136cd90ccc8b8bf17f45828bb4acbc903a8c7c33c9fa89033d6c3279a8bb49c71abccd23e2853e4cd7ab9908a91627317a27db6b92d69ba4ee30b12849b6d8bf4fa063a335372044f9b6b917ae3172c796a2c678cf998db33e4e4de8a4f63a4ed2f4cc6795f1f2a71d26745a886dc76e2234b9a74af2fc4e91f4fae64309266958db8f85089f5c9531f13a2ed9f27848db2fe0a31cb5af4c9968db2bcbf14b4f9b6b92f64341)
(br 61
(br 46
(k 7 11 0x136b11ae648bf6d8bb2544ab168a7317e136b1504ca34cc539cdc34d626296a334f5b089329ea62fe6e8112226d4e2455e136912056ac710e2a536e316a124614484b9a70b38d2236c4bac45aa0a35e2e9f4082db6d52b9)
(br 36
(k 8 19 0x13727b6928b591c74941481ad2ac9eaa4cd4a29798199b2d1c6829273d66a9692d2e485b1c93a3b5338d239127a2354e49d6a315f62bd672769ea6eb3dfd2b42c99c4c6b98f0f18f1f9a89182845ae4c919426927b59ceb519e64a565a4f6135117222ca3ad5050fb2d64e87cd5622250542444c74c2334d93d503610bb99933a2a6a43e5b0127a2e457a7df61cd17156fb458af2e4679cecd9989d2f4b9848730e657c9ccd53c84274a9378b5408912a4b96d9214b59341)
(br 26
(k 7 12 0x5d8bb1ccb5308c534a84a91362c4ca639e4559723a99a49c55c75094856a9117226d8a0b94f9571d227214256a811022c59a194615c8c74882d244cd2e6a3ae6423360218c55a429b2a6129d0bb24296c5cfbd88522456a49e82204bf2ae1295)
(br 16
(k 8 14 0x57d04998cf2e4c7194cd14295a2a8305113978d399a3e1854913a5ad064f0906b449453649ba8ab55889b2a45aa56a22d495508952e52217653b6c62a4cc9206ab40c742e5ce5e84997ab98586dc7cd92bcbd938930d6af698d72bc499124eae4cd629131c6d9122bd39d372112a142b5334bda28b51e4ca284cd408b11566516a6d9d5732d19a3b972508bbae8cd34cbb2bcc79989f2c4af7d8669c72712721538b09626793f2714273c4c67ced6b35)
(k 8 13 0x6514f5113e2e54e335372140445873188b5a886533642b123a2d6a24746558865808d2a90732258a5aa848f8ab2e4aa668bf24249e6a4d5aa446d962648549559a2a4589558a08ab92456a811622068aa0a0244c3096248c9c58c7e6a5042d1426b9366924434ae473b36421fc21d4e6326c5daa6129d09b999f61525dc9d4e1434582871a07173ec7ba9e3a45cfb4ce4211c4ea245494273848a1a0a3496a0232482488ca155020b6ab2c850aecc92fcd295)))))
(br 46
(k 7 12 0x33489202a922eb11b21a7712ed6234d6a50ca0b5d527311d5494e5a86daa4a71ae5dac462a7e8a811136d9a7370cf2f522848c92f536438c50decf57b8c3993e27cc94d8d357b1c588e6438b121c933a8931371729c4d926614251236d5224c4994e7da7d02b9)
(br 36
(k 8 14 0x4dc8fda4bcd65492f266cb45f6f2b4a9335266a4c14be92d718bd31c9eb32e34889140e4489a0a52c8b18ab58e89d2248bc150911a4a9131d308d719b03364f540d8439e2643c67bd4c4abe4e316568f92b2e6a71223789140a8eb518afb8ea0a27d1d516122d48fafcb931cc996d44998d7a29339a94596c0457a66278e63151f39c55abcbd2e57647caf2f64e2bc69c5c5ea2d09a58af3ed09286a766c84274b92a4de2d5b62d5025859341)
(br 26
(k 7 12 0xbf3342a972bd14e34e3a84a42b50ca2fd6a244d2a90d231c8730887628b15aa8464869ae5c631cb921d4222c22ec2b94dce3589d4328b5639e430922588795084398491848d78091338c84e2431dcc489ac5dd1cd990a740c28eac43aa8428aa48eb25562ed3a2ecc5325c69514229d22152911a61224c692850e2d5ea126b10cf9992263aadae2c463ad424e3a29e42c50be509d57281)
(br 16
(k 8 13 0x2d4649948ea665aa0484889406424866a99a74ada867d9a64862648666b913a28502c716213709242cd4e8bf18ad716a873345abd5021b70f2d47397b211a7335c8c1c4d21213171a71d63d849095e848af898c58e92f33e4e136169031d1925ac2490a5ea39b6b9b792f44d2724f1db0b8c8089d526121944fb1cb6a766a224792164da7466a5642486837d0d345e5a4b44fc9e6aa08e38486dac487ad361143718ecdc29d622c4cf31c53a82bf4e84d8cf5fd0c593ec69962a15a8d30d634902cf14ebf4a8a1a7495668b10db27895c38d31d10e10e9336502448f321628772134712290a4d7b45)
(k 8 13 0x1a4cd17eb505921c77588a7649949b8f75c9c62fcd2a916234ce312624e42b5268b5242c52a8b91b65ca6e71ac453b24ca891c66389b21c89628875aa8422eb1284e62fe6e0feb10d682a855615ebd15ec5325c626c27a84c963a3430861a2a8218493a4499ac66a31d418086128436e8291849131cc89e045090e27d12bb1ae4ce2684d2c7195e6cc9c73a26cd90a741a65fd160a514e3968af24e420af154cd90a0a84984559651a096bb334b52fcd2245929518a50844a2cfb668a716a9548913334449425fc750e334b531c6dafe1236c27542ab22eb16b89311466a5a349425513e47d214d58a44ad57281))))))))
(k 8 13 0xb3126679af13226d317334ce389871a1c69962cd2be06bb127598af33cd78993744da649dc75b1ce47e06699c74b0c95794e0c943abca723e9f5d8af15ecd2e49391abb6b9c61225aa7da6fb0cd7da028e8e31af8f286998e340d64719bc5da4c474f5719f6c98b8fb849334c5092fa4c509aca04699bc5796a930d79996b3532626ab0b92d53e588b92ecb12acde424a716a9f2c46798aab408d30e6d7142425134f963b3499273d47d9a6b99a935485092929bcb6b249cc72ecb124296af68f0b21643c39e6a51e3a2c6531321e58626612ae639136b9be6621ecd34cc97d88fc0d0b5394f4868247c5792955ea2b8a631323f0317259c2c9e854a7662a4c3e12db)))))))
(br 176
(br 56
(br 141
(br 160
(k 8 12 0xa319ab48a2adcbb84a747b8a32ed9628cc39d9333ddcea52d24d89316e973e8e718ec312673add3a2ae4c6ca93186e71473b2f54ab90a52697a204610e74a90b52c26cac92ae2067dcc6ea40ca350d2b3ee1219e39cfa59c64678cf5d98a99cc49898a4ec268a4c575516aa2fa931a13166266b2cbd2133bae87d8a5bacc433d9b451cf279aaa433ebaaa907287274eeca5948beb48b94b752566249e6a172614260aa1)
(br 154
(k 7 12 0x10749d5f12140d9a7ad1c5968f3b2c6b4d4c5ca57551075d96629596638e34a4336be87d94cb5bbec44a0649996508f37a8cf3145b98a679cc49bdd9130662a52cb3e90f4a5f75d17631dea3d53611ec912f5db1d4a0db5db9cb731d724ec65e0d2b2775766ccc6287396e971ce9312973a1e67a8d6226c73a06a324d720e6a311e39ac46c9d42fd465ba053a2ec4b8e6f54ec9332d4ac3)
(br 148
(k 8 13 0xa52f425d4b7d286629431cea326d725e94a3ee124c4699eab9126b116251af71a2134b1a7133d47a9cefbb4c749f92739e869d8931ce3eaa473a74a5de89da2e99d5c8bb4ca9cac93af74a54ca7d2c95cff1b6514739d525291328eb93d6422fc8920445e627aac43dd4abd0b73087f90ae71a2127ad1c9797e599973b1f66dd0f4a30c89a765ea9450e267dae4f5b4d5429484a4eae34e761f6a5315960f2a51f73116e7bae57b5d)
(br 152
(k 7 15 0x2de7ba135d3ed4f2661b299d7ef6659ee43cf5ba8f7b688124c7ba94ba94fb392a53d0f3cd7e295eeb75aeca53c7bdc56bae8d0d944dbdeab171c64cd3f50d4fb28abb3cd94ccf7aa96f4cca1bdebb3b13f1ce67c258db2aba4ceab5319e0cb50de487ac73a5acc5b69330f758933bce756dcc94f1ef4b54f1a50d4f52eeb1d)
(k 8 15 0x274b1116b319e93a76c312a196c719697528b723d622f48b508c7126b74e9844ed8624d9a5294342ca1bdd0114365308cd166a51c6b916ec3188f7274a519b95277b917266d9493b129e2de4e2dd86d91139dda451e7651d3b4bd33b893b276cb14a89ca91319f2bb2c245b9724dd869d8cf6690114297d6c45d76646de4bdd5ea57ca38a7d1d0bc9a5c9dd2c51ebeb9a96bb276a3b368a173a9ecc9bdac85b6c8597a9ba6697dc445ac6899177aee43d54fa3a168ba5fad2c658d9b7daac8428516284a3b78e333e9639d2f4ed7638ccf3dd2e33cb928eb16698317e53d9e2bf274ed3762d9449e9e5ee2ef71076296e4eebe595a693d1c6794b3366e28483aa64f5b0cf5497666cce8b1d1862f53317b6b29e61a675f0b361a673b24e42e9e33d272f73b6193b99d968b19)))))
(br 91
(br 139
(k 8 14 0x55461a673142454c7434e62908e38ea84419767da0e31462dcde6af06bee48152897a7b455486d2637931452cf5422673112a38d43092531db98685013ca94416f262a849891da2aa73acb1424f67e18498de4c508f529533da28a150e4e49c79cc49ec76e64853f12fc6af262d173abd24e94933988c39e9432132f2875f1ae61ee43debf9da2b6449c4aaee8665887d0d864bd2985850c84a7c9d457d85fd2c8ec3c366434527a98a533f1932779bd41432b4de8a3de7e2ed9d60e661f77552c64ebf332db3f24ea58b932cbd8c93f4cebe9bd168617695d153f297338393f5554126293e95991528ca3b4579d947a95d27b2727b7b097a1aa699b2c3fd6c93a672b0a152aedc6286d3878832bcb9475ee4a45db8cbf28b2b7993d27b0f26297d149ec85f757)
(br 140
(k 7 10 0xcb3cd0b0bd79a1634c7ba52bd3d6ba7d172649271e745378f70bd79d14fb4117a65aae196f78e8cb9a8bda2885a949d2f4c92ae7bae6cb330932e8fa1e6c94692a3dd7a166935c8814ea2c879e635e16c3)
(k 8 14 0xd3217094cc3190efb1a65d9ee99a7e4be1230c43d3c8484ec16ca978cf9ad14679f661cf482cc61f2b07aa0b57142f39a8a12f6822f67a2bcfb4f5411e63cd5e19e7d2a54335838f320b3125e61cf61e21610f65839cf412aeafa0a67cf613271ea5e893294b99994f9f9ee35c999f661957aecc52715e56d374aeaf4f8793750d2b26f3d0d3ab8a965c3c93a5e65bec49b9e132924e878f583a164ad0742c658e3838cd859f47aa0e8ba79290e397aa70718a94c3c5097a65c2c588e740c05f649c95a4f0520a4f6a694943a3c3c499b265c2d86335314f493cd6664ad4349c9ea5efb1334f6a638e8f07256a1a7b0b84c847d94228ca1629577b8a5bcc874a5266792b1c6fb1ee8b30e0a38c9312ec51c647aec589f68b24e3ce6a594cf3166f4f8389343ce71c667c1e131d)))
(br 121
(br 139
(k 8 14 0x43cfb4dd411eea3ab75f1ef6d36a177574cf325cd41c68d8cfcafccf4b3d10fb58c3a38bb528aba4e99a94c3d1f4a1a6a52cf4727f6bc6d949fa0655d335dd542fd26648699ee832bd335293db5d749897b63d7d5ac89ad63d54ba5b28f7aa85cabc93d5ebb29133506ba17b8d263a5b28f738d370bba5ccc7bc9c54cae8b19262184799e84095752cf7324f6d22a44da049ea4c1f72f4cd275da968b1d0beaee86a9929a595bb68b5ac4a112657a949d1622fd4b7117a275865f9fc2fd7657d6c1d4a5618975fa567a11a815aca5a4c6595e5ea945f94a5ed1e8a2c54b0afdd8a1a94b927947a9aeeab21)
(br 160
(k 5 7 0x2ee0f2711a1ee7d5c8c34e8c92357a4cd994d55d12a5fd155319)
(br 97
(k 7 12 0x1332273f233472561fd45899038cb9c5784ecc67e5be5681afc4e8c512e57ac63a0f5408f5a3ac457a9485ae46c9ce57a76422bcb9296521029d8cc3c94a3a4a6268c94b23c58a5e1e1748151cbd2ec3facd9e1b30f4f9311294793b134655f27)
(k 8 14 0x1194745dc8466972652769b8a12be4ebd34c1cd5f2b2261772117b27838d332c47ace1e2ae4a64f130cb4ae4293c1c2b8fe49ab70f57becab90b366a21535117f577b91d81a7e324af8792743c5dc645dc768a20e4755f270b994c3df64745fca48ee643de3a31557948cf8cd4442e0a44d0f9a8cf8e8bd8cd14fa5148c9454d626f718d3faf6ab8e7232afa2c9c659a70f45d3c1f745898b913f3dcfa45c4e6241d5722633e0b454f487cc64e0a92e4fa45cc52726f4f19e2feaf1342e523dd0315e7a9275e9f45d97a4ea2e335d1534d64211e4d9971d818cb17257c7465ca61e85852af4b92ec6487b47abe3333))))
(br 131
(br 140
(k 7 11 0x2fca2ae44e9335c8c445c45a047d5c8c91925d28a739f55227c8d4e933243171267d52934a294599899d162e1525cd168254545aeee44cd4a05abb2953a4cc6132b515cd94aea424cc3927699a2493d968abd)
(br 142
(k 7 12 0x4ec5cb4c4ed2e25d264f8e757b144bd5ee310e498a5cbd3e5168ebb1024f96249dc65d8b124c2e4f6328e35ea7ed68b1b628aa967852abdc627c9da94449875493b529349dd94478cb90a8aa15dc24a5a6e19e659ce7acbc629c73ba892fa29273075151467d5e6b4f2ae17257cf64250ccf38ca1abeb1296afb168b17)
(k 8 14 0x18987cbc6d99f2b1b66795f9dc9c679924bd3e4cd4b1705ea9667014144ccbab294a1718bccc8bb2a52cbc52cae1231c2be2f2f2967dcac69c9e0b4525e406da3eccd42c314cf84d1c285ea32d09528c739d73179e8d33ed273345e9734f8285ecbc85d7c498afb594b172be8ba9f47a288ba6ea99cc22ebfa58bfb792e669335da3c7d98a5f8a55da045d885d2cbb5eb1eab2128a50e6634d059b90b9584e93e67c245097b0593d042761779915e7b678bb2e4679847dc1cce265042ed9f33958a9152cf17e67a7c67d5c6795233d76f520699cec718bb9dabc1176f1f4c22bf6f1f7323c952a1938589275c9275dbec5790babd3cb98bb32f0667cce4335)))
(br 101
(br 80
(k 6 11 0x10551439a7a718cf4dcc49789b99cd44c65f0f29e999098593787cac628af4167a4f6823143988152aec4da7e34e66bd98c5c4f8735989b52d7a27b175dc84878cf45dc62945da6d1e408f7314e71d)
(br 94
(k 6 10 0x51a344f890a168ca66930e683529e41ae9f8e90b1f6bb0f2d352a24207318b92917649cc62625298d7494d9444d163212733226f71ae39c0e3aa9)
(k 8 13 0xc694a570f61a8c4f99eaf26a1863ac913e668bf43c89a2f3115ea8c648bc75928d1465d8f759894c3cbb2ccaf6299a952669b91e328971948f228a20fb3723d92314af0de259f41462643e3a8cb243dce799a1edb3d90f1ae8989b1f612cf0976297edb408399930f3dc94b9c1ce268ea12cf1b26299317498579748b9367a994478c51b257409371c63f93cba7d4faa442e762bd0f94887afc41aee2e12f17098c5dee85a3c1bdef371ee858f75d9cd9215e61894aec5faa62e42e126b0ae4ce6e4cd8ed70de8ba3c949525dbed1217617f177b9cc4c62e5f966c71331739e89b4decb318bb8c27f173dd7624d6627e7bc5d7e43d87293c9174044bbdc4bb1c4bb0c8586b35e2e21d177daed02a5)))
(k 8 15 0xe72764cdcf211cf1d2765f93f34d8e28ed3678c3424a397a67abf3373c4c39e625147d22e3239e3b0308ccfd3763c2c89903574fa44d16f70e7266939889d94b73b0cfb90867b0e3233c9bb163a33e570f1ce24cc6405194f51d3aa522c59e1ef19a090b1a65dccd413790b40ce326671a06bb8b8e35ec71d2c719a75b1a6719eb0b22681b6cfa067cf5b6699665dc4d0b19f03848d31b21ddae699b671abc6cacc8597a3255e24c9f8baedf644d294654121e35ca18985c98f133790f26a5ec4cfb3317213349942b9314bb6b9ce2f4d312680c8489c750f57bec35db639cb32bcbb7d8cf2ee26858bf81c25472f))))))
(br 26
(br 121
(br 64
(k 8 14 0xb539c828fe5aa42a108baa5ce13b1746e065089f26ad939c82a42a1938cf14ec92fc83946bb9da6c678a324d7e285771314590a524c439a74952d5ce3b93181b0c2ed55988bb9aa0a3dca32d44daedce45d134652917687c145fa1f35177214993550ae48b9294d58649d761468ba76bf22ec33b84c5357baa2a3a7abf2629aa32c373889aec90b4d42a524e44e364bd1b14b17989272c467adc38d6a8bafc45ede39a96c316271ae64242c5f96e9d8c9135553d94bd49e8b9588a55d9172e4b11ee94ad57e2ecb1618d32a230ae450a1d8b1d)
(br 80
(k 7 12 0x10e33e1e1fd331b75783c9c21e4f2b26f1b07b43cd993a57131766caf2117279ea83052ca19e5cc9e1e1ee5674a34eeb6517634eeacccf55517b5d8b8af45e27311a65e8f236ada2e45da2e0a3d5134c6aa13abca9c5dbed339a90b4cc5e9a7179ec84819339e90fa488f3c85ecc53519e79ba8a1a4e5baf4cf34e4234ccf0c2c5c08629d4951e6d31d)
(br 60
(k 8 13 0x93a9445b345fbd452c144987240d6b1d16e1c687628735290b46ca7c3c5dc4d3a24f1345c5faaa9ee3420e043e89352d76521263ea94958284992a10e454ed14f51864ea963239c931a6a50ca3d51eb12563a61116668b729c933089b33487228dbae85fb8c738822ec624912673528ba894cd6bb0f0bf2eeca2eebb1744c188a3194e894abb0f13719193171171354841186479852b311363089b2285d9cd4a0c33d0c31f46152d145f87361a67354e8734a8b1286d908f58c740c5b2625634511e6cd556b21)
(br 84
(k 7 11 0x5fc5d0f44c85a1e89cd4498932975b191eb2926a6507b1094a2fc7216cba21c7ba6a5d8c8870e65218529a08f70e447974bd10e579925b9135e9045f8cd228ba44d7a31989f40bb453091722649f2e185276522f5598861127815565295)
(k 8 14 0x30a945b8939a8a5988e7d6849cd52912675668e70af39cd6421cc499d4a5087908e44224c6224c99cd498a529aeb43db3449b32a8994699d4a29d14a34cea2e97a1748b2ccbd093908e44234ccd0c2492326997a66d44a22f4274c22bc9da894449189f4106b53dc651b445eca368cb311269e8ca36ca53a24e8d8618bcc4459510c6f223ca530c74529ea73ca4ba96b8e90b17a4f9fe7b213a84923a94da49ba362761e8993194a0a4ed0324e3a6108b7392657c852ab105d4a9214a4ea29423d4a415315e9f44168e3792634cbb52a54c2d927a9082be6a2be428c9854a0dab121e8992b24e3614b456b6324ec739ccf7909844cc8b9aa3224cca3a9453a14eaf22c6ca94bd1813366a90a745e9214e89d1c8844999a2f51642ca8d95454e944413e882882491452ac9)))))
(br 141
(br 91
(k 8 14 0xa510e628d34ea045299ab10e38499aa90a28087dc75634928a38e121766241d538e91d33c4ebdc4eb8ca3beeae2aa94c244ccfab92531d1627da1e26def31b289d1eeb12e6929313a34d4a2758641d36d9043d52589853a1174a662a93e89a98f072624d6be28e52e322ea3a52fb252db40bd4136459853a2744eaa4fa18c474c628d7c7dca5053c893883a74c628d7c7dca47da0e8caad054089d324a913a812c52ae7030ae4fa2aa3ee627d54af421ca32568229545576924dd4182873145839f7271f6f59a8a2a9469ae46cbd64219edb39c9089b7bc5cb2a6b0f25e99bee6234c391a6b131426d6a26d76699863aa1)
(br 81
(k 7 13 0xe741c58b3484a0e5f92973aa4809cf030d9678db8389accd2973867c1c539796ca52e7bd9cc84ac62e7358992925258cd5ea0e6a1204b18ee4441e66a09f641d0f2127de04e638ccf2fc7dd1c7dc1c7d9354da32e75d88719e9bafc9db9e0620541a581ccf23eb9c67c3d53651c66d8c320e73678815f867aa61e3eca093194aa4a3a529b2768ea534373ad43149b8189b5d94129ce64a452a6aa0ced52f7)
(br 71
(k 8 13 0x95619665aa9433cea24ce7288bf262cf0934d94ee75a92a7908b274c228b240e7529929d1b63d4e7529d469a0e73a067d30849a74a2b9216a08799a8ab506329486d9742e97a31988c9126439e4952892950602a903fa4ca917eb689e24c5d328f69b3c9354c4988fb548cf31a1661186654e873bdc6342cc513a3d5b25d9fcea39d032942aa1d2ab116254ae62eca9b28c3152933b8b52c4b98189526ca56c87f31c8b092e08aaa92864c4fb93ad5ce2d4a91865fa9490a1694ae5ea81087a0937a4a0a2e483c9c63bd66a2e45ec4c6397a5dbd64245ce733c4dbde62314bb24ec734e3aa1)
(k 8 15 0x25ee32bedb1c71743c22cfa61936438d92f4e630c898e69b14e87b29414650118713c88951427d14e6da1d6acf12a44da62a4931b295719b6bf13a499b22759221c53a743ee4eb53c8d924d02c71b29984eca4d915733bd8528ec4a9438d0c767a1f731bcbdb284ea04a1c891d1266c98b3134aaaabb292df215ab9c498aec4ce62f4bf52867c9d1d44d0e274b12a59a166cf16abf31d36f7266528bf2e4a182899d1d0b90a924ee320cf285175d1ea49a9c67cccfb9a8a7324b114e4aa046399ea18e8bf1ce5fa946d97eb9a086da9cc714e438734db3c1f49b679bc7398e31cbbafade3159e7f14f0f17a439164a93549afcf707))))
(br 131
(br 71
(k 8 17 0x53cd509414678bd5142c59e55cd667131f68591342c22e6a9be04c2192a1216b939889a8e85cf505212acd547dd16963ed09266f513eb95d8af0bb3aac59b210f2288b94088b4cd6209e438f2675bc3cd64a950a1e2673510341808859d44fd7c7da1c7ab3cbd908afab33d0f3491c741848bb34c69962fb82c9c40e8a4266e18541515019990b38cab90b9fa5e99aee43170a2216a53086108730cd55220a61648b513a613c899a4c6bc0c62b9d03191923c838c29248af309d4499e495588b51dc5c90f0339c58bd5022af215a436a0a1d154a5b1438e9681cbc53cd469cdc33dc681c9d431d)
(br 91
(k 8 14 0x36cfb3021ce8651d4fa588127ae7212a16d8af2e5c62854f8590521f354dd3d7d8d74f53599c84a29f65545dd164235c9aae6172b26e7a9599e8d9a2a921f5532bd49133ac8909ee9d3e952a19a86ca7f6557421d4254cd501416832701b333b2c24f59e9052cb0921721a29454ad33a0c5c57885952d70c2b94997a73c6412679308935892b39cf54094b17649bec43b6c7b29c51af49399ea38739eb4c398bb40cad431d)
(br 81
(k 6 10 0x1350d38496a4eccc99f3599c4c8493d4ce2685cac1cef252cbb84873cd46dd64628bd5dcbdf62f56a3353599c845c881ae9655aa83192e6284b5bc8a50f2a1176817d8a1206131d)
(br 61
(k 8 13 0x439848115e878cf93a842ee66aec0493c145293b4ac69c9e0a174a521f3714287ccd2b84d142b30993a57492129584adaca54050593d049987d206b914eb1079818ee579eaa91053089d188f254a864e22c738612c59f3389cd4718e33997b17e4f18e579cede2bcdb1b69f938fb4145ad1440d56960e3bca9cb545c9ec247accd763244fac59b210459d495589922c4f22d443b8c52aac36c523147e829cd4231c4faed031d0fa505922949339d022fcf20af2e94b45116a0cd55319)
(k 8 15 0x4d4a7943516125a93d332698c72e7073599c4c294c22768221cf51dd024cd62314bb156cf5084f94b35506021b25da0443a85491b64399f418493b1f645cf457943455060b2712719ea73ed339a86da9c50bee0a285495161235ccf42e832b12a21d915947350902828c72960233c6798f0125e6397305a28d338d01416831705da94951eab53c86522e9d5889d648d739c933d5022bc30b1c22ea55da0467a745d9cd4228f0528f3514a8bd1573210c24d5416487d548a52d4f2153031b6e724d03190fa254f23d487254a51e56227c7739c27d7243a4cf54085dae433da6ab15ee31215da96c70ea731a662a05431d)))))
(br 151
(br 91
(k 7 12 0x26e42656425664cd5f6dc3c8e9332bcbd8cbdca7a92575091ae84d5d49498874dd2b508d76c90f465297a8a15ec2c1ccc7119999ee63a4e163dcadc9c50ccdc62f5575d885a844eb64af2f4a7d5da7170fa548f224d021e4812e8a10fe7aa3c791767aa046234caf238509527d1e48eaae739ea81c892117645da6a1c9d33a792145d0f4f9172f56afb)
(k 8 14 0x5996aa51664a90339d6a7914a5e85d2882d114679746996a5fa94c239ca5174bd80aa4274a22128caa4c2c91033e89d3a92998a42294c91b48585e20a9339e325f9f42acbf3e94a7530ae42ec739767f3a91345c650c6859853a2bd2a33471a1687176d73cac45c8b944ee655cee2a47d295b23eca52e5ea73862ae60681099cd51d898bb34df636e6e53c5e5ec9f156af21ca5192730da31cc23c8749390e528be7a3ec5d9531340cee44dc618e31da675162611e5eaa1058d74a9699096d85dc24559ce378a13ea1333232575ceb589850c250f17250b1e162335d2a5ee43c84c4c62a6684c76061ead30a9285725d98ad71aeaf19a90b9df6a3))
(br 161
(k 8 14 0xe74f5552764ee0b212571d19e738e78ec0c7a8cf4652963c2c589569d84f618d36790334d7e4cd3726e7b5b461d5cbd739474dd3f63c4c4c5458ca161cf3357498a52b589bdc67a661ce509cccd52e4257439b0cb58c8cf19eb18e869a4d03286570f2128289997b197b927414a39374f6530914239e0b1d7d85ec846b9ef291ae67cae1630c9ea3b711cf05296699f695d7c85b3e1e4255d4747dd5c9f8bb95a3a4fe67650b12e6ca52a4234e12828c727ad38ea84848e33dd4a28ad342cab2edaed90a93e90550af4638a561a161c72113ab17dbd62eb7)
(k 8 17 0x4cd2b0d799a7e2c421d5d9aa1282cdc2e8a1b293f3d1ea6c97b019393f28f3d9087acdc99b5e3224f090d967ccc9a919b2ab34f95c2c2c74f9592b4051d99bdc3f9568297a27443a0a7f84882c2e564d4276035f908a124d058ebec187272c6a79266cca49bc66164dea64a4cf16698a6edba5931252c3b0ca9953af87794c246997794d3e562570b51c69a43835c4a2a56a5a8f5f7dc3c474cf95893cac95c3da64a494a4f6327f5317690a5293d6c5dccc9e955a2a532b7195b43c82a3b45485f717))))))
(br 46
(br 141
(br 88
(k 8 13 0x30c8b92f6292bc486b2cee3451267397a51deb550f5a1a764ef4a4ef1a4ec7dad2b93d6ab2929e97a7621e2f4f7afc5e8a43c24cb92951e5bc5d3b30e7dd4eca2dc5ba0467a34951f63d4933d91e45d6e611365b9165195245136899f6b5aacc4afa4e41e9220e779d92f4c45cd26063cc83b4c7dded43498c37ac748790342cea1868f28cb721e8190728dce631444c5ce75af84ad4e99b349b30d9e44e5243d0728a81a8e7735)
(br 64
(k 8 13 0x79a6c32c975b946cd09b53946c91464754e891b21d5465b8bb2dd8a951263cd27439297a8bb23aa1a3303518719d4614046296e7d18a730fa87202f54b830a133110949f0e4196f4555423cc294c7498bd52ab5176498f31ea73add2e39c318fe752254639cc324c49add36b912b84a8238d29988cf24cb79a91327639e132950493c64879274cd0fb986db2cb79f94731b2843cd45cc64b2a67313424493bb2c2442e125cade8a2ec7b8f726de47bd9449b14891f65bca63aa9)
(br 152
(k 8 14 0x9312e3b8b74d8fa909351f41d18a9426d0349c6226c73a3cc221c9328ad42dc79ca59a5551d62a343dc8d5288f4a8a32948d3cb64314823c85da54a2c914a4d88726c9a23c9b0e98a2dd451cf3514b55474fa4d51d46849bcc8f2dd2a61c3dc2497d14b296f551ce5296f354746530e32f65a996e952348212e7b2dcbd1b2a517a6287b2f51e498c54d9e45ba3a8d1889323446b3445d8a4692a8728aa428c5ea5c25c62288c2933e89352830c745fcd4eab9)
(br 160
(k 6 8 0x11aa517e8494528a95b28cd426aa1f7279aaa47daaa18632c90b2a8c2dcb34b984fa1ed5223c751054ab9)
(br 128
(k 6 11 0x1451867a9452aa11e86599f61d19694a327d5285bb34659665fa951a790bb13b94d955552a24a1aaa4ee8aa9)
(br 144
(k 7 10 0xe71eabd1ce9489b62ad4108cb3ea944147d528f32d52a28c514faa53cb64276c53651a2ecf742cd91d54a314514ab247987d3354e2ed4620e7daec63b0c82af54a890e79a91d0e7355284d12463ca53cd2e248c4538f34b984fa28c9719a410ce2f5365298512b9)
(k 8 15 0xcd16e4494ac90b74694a26d6a79127a3ab64ee66a912624cfab906c99aa7448a75e92a22cc69e4c92254a10b4b9f573051665b94a44885b14a52d4f225c39cfaa55c9332673b42d5319047a5cbb53936286bb5285eb2c24f0e279ec8f216b2add53091ea294a7ae6ca2766c8b9b2d160a112bd2541ec7d3c92744a943eae61231ab532431d4e52a2429d123a8fab98ed24528896497251e135516e5a912549722dc44af43eae60a0a6a5126b51ead91f6891f6d28bf84aa4738bf7996eb9b288499a14a2916e7d3c9134251223d73a52265ce36ab2914e39d8a2dc7d5288717e9b5a88d6c85d97ea544824d4a7514e24d2e7d12e52a25723ec5c8fa7b2267da3c819270724e49add5335)))))))
(br 91
(br 64
(k 8 14 0x9b136cd3249e8f78e88b84aa4184878ea12b50aa45d095aa544a9520fb2921c53c3c5cc5cfb0fa43bceae772164162e3dd0b18a43bee5e2e60e335e63348ead45aa546baa59627b2941471c5c69c3c5dbdc66bcc8bbeeae2c4f73ec7dc3c54c2c95c1eca9320e87a3241d2b3ec90a6e632428c946be4251994a0a1170f465e6e70c2809924a819c7353984b2ca5015a88b1870f4750b10b3ed2e45c5d622c497ca5175cbd443cf54256a58952d9)
(br 60
(k 7 12 0x3644d9928d0ee364faa51ce6c90f94ad443d6a252cd22ea513693ad449aa4bd18843aa48d18ab528cc438cfa136c511ecd3251a0734b9f57a23c3351e21cee1d11e4d22e3b97a739f5521269b5a9843988a49c5238d35464fa26d6a11e94b351a3352754c0466a9242c4fb5db235c4d87361c5d261370f41dceb1)
(k 8 12 0x10982a8a25d7a22f455a9f46b8d65391e5158a8d1093088c8978e9851a1452ac902497a390af2aa8ea4c721dc4ba4c49988c45950f4266249c87d5484d1535a89443ecb349879af4b34b984fab90f32af291e7071eb010f594c2c94a0f1d133aa861a28f58ec5d1a23d294047aa3b071170b06538dea57927174aac44bd0112657c65091318b898c3d0994d544a48787a0e24caf8ccd449873a3cc31d469094a47ba2e8e8f745d09474833121e84a3221f31aa9174668a9a8cb29cf78e98428dae66a4f013e87d20ed7212185967721ee724c8b9c64bd3d948e39babd2aa9)))
(br 121
(br 64
(k 8 12 0xbb19a8d26236461aed8a950aa30dea48461c5d1398a521870324cf58eac4162736988f27c9b24d762068f1f4fb4b8c3216fb1f546b90cd9490f21ebf2ecb99a873c9c89cc46297319a28932e436ca641d769b13e7d1b65f9135da1e3aa9107a88cb56551c68c3ba93348551ce913206c315149a4e899867d11949ae66a4dc9dd4489a1f3520649893a889530c642aaa233d0721a2aaa2c551475290c294c65eab5)
(br 88
(k 7 13 0x15343d170e7ac9eb5528e45d722254b3d10b5390b6184ac4d0f5a8552362f451ea9b87dabc47bd469a4e0e187452e499a3e0630d438984dc0cf518aaf24e2f1d1594be1e23c53c0e3a08fa1b0c8b8989bc74938bb479729bd9411475254a5479c65ccf426c8bafa6f4512a34d77558bcc43ee1e8b898c3c6994349c5eca17f179e8335a6a8c3d0b45eab29)
(br 160
(k 5 8 0x1248c984fab9172c9043d163294a6a4a5314a91aa9)
(k 8 12 0xcd24e3ed12126af15e732d4fab92329e8fac90299aa8a8e85fd1499c751aa91b64f52f87927858d989852c9e0a55c5f8d3529730f42c49c5e524dc679f41cd5223d6a7919e6198a890cd448c53a8fab98e8af061abd4a8914a2d63a55d339a84524e8aa909b5494a24d6a791264b8da25c4196a4ba1c933e8af3aae6326117634d1e5e9455a8c30616ca52b53c8cd11e1068abd4487d31a235b2676a34528b551133d648c31a6a5052228250f4cd108af30a246983918897309f573211461171749c7317729528a746861a1ea52f48b91a796c8516492729e2be662fe8a9ac64316524787d256ca19462cd52fa28d2ca6ab0f07dd461ea5a0699c742f45f9f45da56ca185655c68a23d654cd29aac5d52051185263151e4fabc2a99a908c318a8c188c2972a44ba957331))))
(br 131
(br 71
(k 7 15 0x36d0528a1eb3599c4c4be9e2f66636ce34bd59849357d867cd70e19e7395f551733da99555153d16335418b982c847aa0a3790e4f84594e7acd5056790185c9c498f218854d44a220649aa4c9308a71ce874150257c9edc4cf58c745e893de56b538af29c6f17a8ba791d5a94599927516831921638e7a40ce38e8bb40e5e39e6e42d4118b454666717)
(br 81
(k 6 10 0x10f474c51727d06b90de490a329a881bcad413e818ea5657cbd2b25e93c5cc145aa0e42fb0b93263a16a79224b9908b91515d9c71d40c2433e26958e72f4f54f535909518cccd41)
(br 61
(k 7 12 0xa926641ac4448a750552588b132cdc5a98713d52588c94166e1926c9f458b14fb35ea67314e3c88d648af10451126539366140512c708e359f62a5363ece6212a9438613eb8c5a83f98a6ba24499f4c210b3e98451a0857a2449862309f64229562b90971f75f318b129d096787dcd509504549624fc75199d89b04d5ca7c55e42b18ba0a81)
(k 8 15 0x2fd215291a4056a790af2f58e2be6e185c68915ec90e68ea7a476a24660246682a9192539134644fc75524243fb9d6a8118e718875ca021c71d5888b2c46dad45ca9d0231c30d050110e7aa040236c49a5e73a16751ce81d7c90a17710a93989f29d02639c6cf242bd12ba288b1cc979092b4de3a8c93da0c5f0e14e9b99458a6e730ee3990e3eb8c3190e21d26b913626d26c713e4b90e334b1458b949a049e1e4c738c53a042c512408fab9418c90f2bd14e38d1240ae60a67))))
(br 151
(k 8 15 0x3aa1646a945993e29c9721c831f54a2eccd3151a38c7321d6a7911ac90a2538c7202795284654a612532157a24538cf1ce6da5d6a8121e2d662a0839c2467a2f31a2844a95099e839d45310fa818e91d57e6aa919a8190b10f03c390f18e6bc4c87a9c589066f2027d9983da565dc4c40e1e25e276b20239e27335a897172d739c89abdf64f4c92a4514bb7da172121e9ecc450d6a1fd724f5528184a82a307918a7d5497210f5a9e4b91f68990894ad4c9069d44fab90bd0f455a8a249e887236a2a0aa4a2172932068708d4a552db11d21d52cf11746952c918e5488d1d59224d722bc21d0545d5e4d524d944a94c229c6d9034fae46d97e474fa66972314e743aa4818f54f90373ad5022045a9e4890bf5299aa9808f51f70f1ce378c24191d7d8bba78bb5ac4c94c2c718d75dc5d628f)
(br 161
(k 8 13 0x458faa5262184fa4aaa430952d91ae8e8d95f9761f56a13b61ad52a810bf1f5521857a669094850152a2498880d6490a5717a291742541aa88bc84ac92a52cc52b9e95f33e6a1845aa047399ec98ee1c2527952929262795e89b0f2a564c142f53e529662056a831a6639137ba0645e12a88c94dd0317b0b44e7f530e7849298293b8e8d739ca395f73c76064ec69b3cbf296cc8cf664f64a6ae2c57ae7176c7898c3067a538754e7e9bb1e161731942cc39161f4b95ac4dee41484b9c3f962f516a62a4d33159a29019a883b2c646290233c9358c74409525c91358cc4829034093b5ccae1ea3)
(br 64
(k 7 11 0xa309f6291d64a34519762ed8a950cd0934dcae1e4c6261ef314d462d1632176d709398a6e2e44d290b687c5e1213f5f1f7291933b1ee4984f4fc5e3aa910e11e35c65ea27e9bc0cfb45c6292b0f6184ccfe4f22695e1c89d4dce0e67f2a430e6235c65b6b5)
(k 8 14 0x46a16a52d4314a51f48d20859a328ea34c223ca2c90c212e314c47d88b010d342d1930933466022909b30a027d5284666a314d9a2c8426d03188d328cc423d3629632615a861404c50c2cd3251a7915e5e94a66862aeccd208bb33484d44a217aa7186af1a68c8ae34c35a164915e527191722d1ea53088591ea52f6028905fc5c2794fa99171f4cd426ab2914b3d0ae3987d47c742563a23e8b193087323c479449e89a1854513659cf43a3121e8ba8a9aa3a36cc245c827d19e29e1e8e8a78c8bf8ba343992695988f71263e91b17a090f2273516694a2f334ae02a9))))))))
(br 36
(br 121
(br 64
(br 122
(k 6 10 0x2948d0a539823bd9969b06b4e9522751a30cbf52934539b27191a0c54f4e8c32fd4a5a9f4458b5438a746904294b73f9464a56a95)
(k 8 15 0x2a4cd1967716a275862a5365153152b9c5f8ee464fb315cf3b11d4c53661c0c4a59a2ed3d334c3a28f74fe26296622a4a0a2693987573b8bf16acf1869f11354b2ca0936619de761148d1d41e8b13a9044db142aa0a9519a2aa2489b4a82aaa44d27ae895a2a427d7393520a45e629b30e07b90a93e9860a73eaa444976a52d59633c9f19a4d8fa619dc679ee26d3e5b9d84e8ea2918689112468ea4113a2249d54a427d7389d23a7d19a8ea6c98b0e06310c31047da2913aa8a5828a5314419a889a94aa9f652d906b5d91233513475524689b17e3e90e61d5cee33c3e9dc5f89f54b2c7b9d861a947d26a9ed64528a582d15b227c8d0cd398a75d8fe3c9165321e8eadc4e9ec6684f45a3dce13ea92345f8b1628bf358fa5313e7b09b58a3e064d))
(br 144
(k 8 15 0xe63fa54751f4bd03f9f54a3653a1b345554414692ac911e2bcea30caf4a90f3ecb317a3a8f68f0ca3a91c418c6f63ec5394a6d9d46488b358ce3d91e95398954cdee294954fac44e8b14580ea948730d7630c516f67b93eb12349516ea52f64e26c418faa5254bd399330a44514a7da59e43ed765f815134a28c5861cea51f53a2bd622bc358fa6f1368ed64538fb4715e2fc3f984e647a36a55e8b166a244f505116a53a88322c313dc9f4e8c339cbd448bd17a611a6668c4fab9)
(br 152
(k 7 13 0x2ca9d54417687a94c2d912a2264d232f54690f0948a22e95529651c6a519e4398d7aa34822548d2882511e3d914a519a268a73ea343351a2299462a91ad277726c6ca2741c9f4a53086291e7d18ae43347d2887d1d4669140faaeb0e067a9453a46d291364e8c54a14a310a3629051a791b2978a9576524ecfb8d893b0c7ba2e2636559177471ea26d5eb70ea2fd5ea58b887a66af40c67bd63ab1)
(k 8 16 0x11b11e8b1f73d0c35299a45deb290e3479131f77316a6b46db66c4a91e4314b53c92a3936eb2528c512a773d56f1d1b1a2a521074512a5a8735915e7ab6e3a6b4b2a748d2a4891630510f44d727acd52918a3147d5c88f36d6219487235531da89444e8875c97355d3b3d5522e4a91ee5bcae1642cdb4f46dcbe1e3d52b3ee3633cbb30c7b8b35799c619ec6ca3e2611e3de6aa2a94ae8bfa2a34939ea1ea9d8ac99d8c45a28af2748d9aaa4325ad4e8ab3a94a094fab90af5288a46a263222d2b1f6a18fb270fb2f1733511f3d0af5cc660a12aa50ab3e87d5299aa916e2bd4ab103ea2eaf52a265223c438a746aa44a8fa315052286f5e86f468cb2f54a891736d8955b94ab18e9840e730a744e839309f5721454e91a610fa3651b35648bed955d0c3354a55341))))
(br 91
(br 64
(k 8 15 0x1cc43a2c4f4bb3dd162911d22e523355d5067a411f47baa452ad436e626ba3a1859a8d0c235ccd3c96a3fa545d9525a84de16879f6cd0d393a128ea1c4aa2ec31767da1ed7ab9dca185a5a8da4a58a514c310e4693b092688741422cc92760b451164ec846bca4fad910646ce62747d2893d5946689b4ed7cc64251d13b190737b9b31b558a32549d2c60a23626e4e7d33461cc50947652e706b538ee458d74689d252669b5364d5194a51d23b5921e4d6528ee452110b4eb34fa2528b0da4a54a871628d2091722c698fe45a9434cfa46469a1e470c4d6989f69d2c4549628d268a2a631b43c8da1eb521666a8c669fd2af5)
(k 8 18 0x439053dd165a97a7d1364154a8d19e8ca523292a19b29147354685528831104951274a48228a342099a65a08bd0d78b9335961635e1f2911a3b9ce579eab288d45e8b190f594cf4328fa21d1b351075d99e7bc74c21967dc6c4690e6b9f67bc5c3651a328e73dd2a4ec3e62a907b2688f21c3a26c7f21cca252831fc839dc416927a9545a9952a42d0f0eea7253332368b0ee82a52fb0d76cc5d1a55c4a905a49dcd936ac4474459842acc2a93e8af39d3a0aae73d52a484838e38bac47a89d8489b23ce78e9851ac907743916144f5329173d4da21c57905988c457aa25111e22d7a613eae40b483a948d6c843a74ee28ca55e8f74a53d7390735d450aa5259a55e3a771f6e7588fb2ca1cd1a4f52a5ab2c57471d7d378b943574469cd2752e1ed910f426be43c8d2c65282b9e621274e92ac313ad709f234953bb360279))
(br 141
(br 61
(k 8 13 0x38c71cbd0f2d69898a59b3c7d9622e5b6678a733d8616acf17eb130e76186b10c2b9a49dc7b8db538891127d226539cc47a1cc367c0c84a6282893db4a521f319a9094ed31aa8438b15a992cf18664afe8ad91b6839912965cd94b563845d4ae309594b6d7ef50c226c8f33c7b91e2a59f472589b2a4de1ee7d8fa3a9847bc854a0fb2150592bd1365c99226db2314bb28b1d18b194a5522ecd90f55da967928e7bb245dae642364f70f25c92b652d662274a90c2c9a086daa4cd146c3324c70d6bb0bb93ad47d99a275864db1502e7)
(br 81
(k 7 15 0x2947313ac90cf668e73654a890e639d12b90fb738a71dcf5838f5879ee5160a20e73224f7908e79488743cf78eac467929379215168e335b7010fa54993411ce33e063983a8a29527592275721ce8d54839b9d0f3dd633111e39d034d8ee26d3111c6b14e63bec8230c61a128ea3c5f91c6b18e61bed121369d09e39a943657ea9186cd3e885c24a71cec32d52a81)
(k 8 14 0x8d2ac64a6c1d5921d5290c5213c873c85122345fa6c3588e3e9f68722d02a50bb50592187313c91214e35aecb540a5452a3a44d1913666ca51d40a02a08cf19e8d25662a914a4d89b2fc8e26c9fa944091379358bd4048148440d4e63d0c66a0290de4fa2fece22f214d541aa9354758a334a3a1df62345aa54448bb40a42a0a949aa82a965c1c658a54d5b2414cd449354a51d548a5335ad4157236446aa4b9146821b2c912a7917a558c72f54a8914b73ae64212aa513a6d9e4c9156528a218aa4b99886797aa919e6d9e44e8aa66a2602203274bc7a97666c847aca4618e793903a290f7acd436e063d4ee2ed7b1d1f62d5ce13b351bcdb81cc56222c62ad422d629b29c40d364385f9f5ea4d5413ed3366aa45a9b24cdce14e7d7aa94588f230cf55aa55028f)))
(br 131
(br 71
(k 7 15 0x1039accc36d0597c3c588615061254c69dad2f192af1dc58bd47a9630143e6a2f54182c9c3c8e740541288891dce73090340c64a2933364ee3eca52e5ea1c6ab21d5e20b272d6a399252d2cbb5e89b36c99bedcf212021af3f1f73d908e79b9215054599c5c5486da264233cdb10ee309f5d9b671bed622f243c0ce73d50234c9e8cf43c0c81a927739c81bd4c31d)
(br 81
(k 7 10 0x1014144be7a1a7339ac4c9a93d0d35acd62685cac9a999a087d21c9b294d740c64c7887549922d56216a892547d40c744e9c62799a38ce651d761ad4e3345c9cc71a174b2162f65ebb7d93d2265dcd66721)
(br 61
(k 8 14 0x2746d90eb90552366aa913ac913a514439eb3554c046291a5e8d72bc71a3abd39d4a26ce72f45ea95720d7190ee739eb351f6468fb1d5483ea7487235924f5b2610d728b1715eb522e3a45cfb8288b35c45abc53916773d66ab10bb528cd80a0a4248bc168a0cf999165ac4d2b1ae7ac9e6a33c5a9cca526cd78c8bb177031dc5db9cf58ea0440972549338c852a0485ae4a90fa40b264e1b66bc9e574108b5e9ea34d5e4ccf71b32715e4f113579cede2bce71625cbd4999f757a5917257091eb335d8f53ec73a9c3d66aaaccd9b21)
(k 8 16 0xdea911243ae44eb2420e66539165a9178286b22c7aad63ab122e4d552554cd17a7d448f301162848894167a26caf19e3b9ebb740460e664596b1343c87cae6a2a4af1dce78c8951165aac45ea263a610b16c8bb4cdce13e89266b13243eae55e2c4b97a8e318e52aec4dd2d7b2107d5c90b46446cd55229e6164d043593e439164183ececee35c7d112878184fcf482d1429577216c88327c629163faadce2745a9f4957aa042d471a94c21bcbd294cd90a0248452a25b228a6109f9ac0541548a96489f404f219a8d2546388b1acfb5da944ce6a8c8a78eaa4419164650e4aad502cb))))
(br 151
(br 71
(k 8 13 0x2bc9d23aa913a368fa207353aae44eb244ed044e992275722748b8cf294faa92e4633109d3c94f17afb448e70c573210cf468f75283ea95b21f48e9142a5966c9cea5448a55c843aa49d1c613ceaa51b643a35926109aa34bd548cd3c8bd154cd44c048591d19e738de30c4e661cf1342d1d43df639c5fc750f5a8d7156c92962eb11523dd4a2ad9a438fb38ccb3b8d71f5b22671336cfb7390918a7d15658a1e062d45f96a7d135ea81)
(k 8 12 0x1e4104bf89919405b666aa4a511a408cd226809f5529f061295523c99229c7f2d502950f21ac411f485a54b54088d64a1c898fa8486f51c4a91adb1ae3590b3e9f6a53086b1ee7daecb50faa93145fb35022a4bd336022f47da94cd90a2433501908cd4163a1ceb55747dcfc66c2435d0233d624d6033389862bed331ea99dbc408fb58d746da927ad2c538ee2cdce7aaa61e10244b1e162d48ca175d102a97b867880cd53173c4c80a0a2d6630f14e2c50e7ac7606a3))
(br 101
(br 60
(k 6 10 0x2f44a54abb17a364298c54a7352c30d6b01117119aeca482188a54681d4827323d294a89b2956b3117622c53ca452252411351a29c26d7f094a82a904292556a81)
(k 8 15 0x873e90b3a89546a94819135a97a136bd0c58e91466a349590f42c8d9485db5c8f1ae3243e3aa5308ab2ec5f87d9cede34c7dca6965da9453ade4249f216a55d917a5af48590b46b3642186bd336028911a2548d8e83d4bd949f49da5244e6a8d808a545c52c2c44c4f52c3c87cf435d4a14b455751b1917a4a8fa51ccd4693352c74c21f44ac5e8208a8b9f4878cf898bf8ba3662a904f519161bca71eebf30ce642c2fcc47ba7ed70c66b22efb5d8f72359a4a4e73dc6bc2d1947435c5c43e2e8eafc52aed521ce35aeccd4a8f74c4cd21f1d25289234956293514b2942453c748314e67a2c7b9173e9ea8f1a68718a21e32955aa0439917a0810a548d9087d22643913908bb8ea34c215295289171363fa5426a3502c9))
(k 6 11 0x57d0173c8473a0b1d17e2e5ce55c40b9e3b031869d97e679cf13599dbc81e3c99a96abd7dce4cd474dd3f63c4c4fd8f0b20690a1639c67972b589bdc6690b1cd652d5ea1aecf2fe064cc4db0dcf0f)))))))
(br 91
(br 74
(k 7 10 0x771b47a8ee65067438b53b89d24ce7459844c59a47472529e45787d4f6525163215e3aa90cd289523cb245a8da3e8f2828551e662a1061ad482274509045299a791e89319c79329514a449ee4a13d4aa2745da1ecb2ca2d4cd8ea4c3392ee721e4e89b4bbd4c281)
(br 64
(br 80
(k 7 10 0x11b4cc21d3b2b153411338b8cb95a4f3d1f621cac953071e70f93a373509d9594f9aa8243ca1c5e7b0506dcbc69cae1e18b81424628da2a9e62e6b4798dcc42287d1b49a2d46d588bb2d26d9e84d9e58b1d)
(k 8 16 0x38cbb22c45b1d331370f12e168f21e8a45d887359047b98e459f45288b998cd35e1ea911e849861ef1d4250eb511e38d0935d3a35d173cd3e23cb5659dc32aaa4c519267952283ed5490cf6fa33d1b3ce6a1a7173ccf78e8cd1aeaeb2a450d7aa8d76e67b7d18a9499e79cd4799ef1dab887424a96582d62e450f4c52e4668c58ea124d22e5a909185727db2a4c1e86b4d88b0b43d538ee5a8da628972d4ca4acc3203271164ec249ad9232beaca22c9d20e466367d8febe46d194748d8fc98a1280a322d948fb46d0746556364a32e4b12369d82907474afc6c98c3d1979b9c45cfa1851d0fa4f904564fa291291688a8e9956a146655884110e7d1b234d5225ce64d528a70398b4d66d19a4a52130935369f49ea623cd2946e6a4d4e88db8d0b3344b99572f5))
(br 60
(k 8 13 0x71b146d1361148bc752621cee30dce65131228d7b293330e6a0b50118684cc5b207343c9c524c30908745e5e83b5cee19b1b1372727b0973a7425cc298a020d73ba1c3a25d211c7312084e9dc22e0a79b9cfaa51964987d73aa4424c308a52cc59638cc34251d49883d15316c84da570f41d09475ceb5212528a922c3ea5cc247443a9662bd13a19f2fae9172f4a5a289ba5693d160a0454394b279a90f13652a0b170e7279e810e9d31c8f93c3c4d8bb6389b4789d39c5c93ab697c6e6238cb11c62a87ac511e39cf63aa1)
(k 8 14 0x1cc7ba1e29ce62e4f6e725e3d84743bd435916398f69303d1c873229dc3b8771688b1e8770f4521dd2915f3123683a173526847936599ec49a1c499dc3ab11eaa0a7a49e6a23c6e4d68a4a66619b351273d87aa487a4223d5e73899d3c733bb2423d925881c709499cc2889b499dc4751b49d3626ce61cdae7b509b42529abd5452368ba0b3158849984438e4309457218451649942bc4bc74c233473c84849ce514e91d4248e9ce578935ec84459ce3cd5e1dc931c94a2fc9312e875e9841889d116cd414c2185318494572237654a494a867da327a8bd22c4a66984948af33683015490924f354c438d9e7b8e34d8e31550e34c87499348e8e42a68aa4a0a5a43dd532746e6a98a75427d))))
(br 121
(br 81
(k 7 13 0x21f290c53cc7418a89324a9a894489a7a21f354f5338ea8454d0419a7d9eb1b1f7134ae6a43d133d6521ac5c9f489a3e3230cd38ea048783a89d40864508c70243ea230cd3315193c9b3312de66879b8ab6224732eccda292a2d4b91725520e41e8aada6e6a43c3ed2da62d6324ccd92f61721)
(br 71
(k 8 15 0x1b2589023667aa0c9ca295e4fe2615ec91d469a94739447aa0467a864e4dd1319af58dcd4648ea3dd3352895505512889a9055cc0c93266e73d503190fa5c99a4f4af9386c9ee26236b1205eb290a92e433d6a79308db24ca5588b526a6d0aa79508d326e99b2c83a7a43c0c16e66e7162f540c74648ca408f227457a84da3ed1913b17a289d324811e4618f653ac4a18784e91758985511765e9e6662c4a16ccc4409ce5797a2bcbd8c8b98585a88c408c3b693c6513a579ec5c95ea72f4c63d4b51ea4f22e3dc9e45ccb830d945d1240db43995e7b112bd4d8a512e4d56a45a045e9e4aa0cd52a247aa0430d3a5e9e5a721)
(br 61
(k 8 19 0x892a4af99e5792f878b3858fb8d87d30e2618a5491225173ad1e6321ac73bec619127d828a919a9d948a508a89136629e63a6111ba28790e6a517e938e8f536c7ba4e52b10471f4fb5a8af5e93a66822d4a2ec8b2bc8a32a24618ca9d1f6208bb1c8c2751121c9f572254a536c935889513620a25b23ec4eb0c83aaa9eccd9226cc312a6189b4ccc3b391c23d545d9866b3ec5a9f6b33cc841f48793e9d5c89d2556222c4d98ab127453a54f331126b49b2648a29f55341099c1e4e2761e8d91b8986d5060a604d922e79988312a4438e6795a63aa10fa37a2e878c341d171165f4bc275870f5389b2edee14f2f1962fd7d0f7389b3d44d9ea554f5ca8b45d915354159e2ec94ad4b93153e25c3187323893475293e98ab530c2a52e69977175057e81)
(br 101
(k 7 13 0x908bb484e35297a26d6a79119474c2294cd1ac2f536859a67d3ee42892521f63a334a2a0aa41ce628ea848c952628ab6985a94a7d4c4fb23aa1317622a4c3474cd0b66ca941a3246186b5da943eaa4a125225c878e91d7aad456284485335da94a91298984b9f4a521e3a7aad47e14eb50faa9284539521063285a94ce81)
(br 51
(k 8 17 0x5144168e6d9272912633e862258a59c744f52f8789d8590f3ee365b4b589883c9c85cad2f4d47da1f3d82893364b54ce521134512b332d63222458c3c448dc44ccc4a9122bd0eb58e9843c88722c43a54c208266a3a89a894421d622f4a53345e8cdb38cdaa91c6b1a65ebec739f512126750bd238d62edf6892869d1a65e9f57227466aaa2bdf6892547d648b526c899862d6ceaa9667d93c589a649db387414618a74da74f3210614e87d529b26489d0cf45a556229cc50cab1294bd14a953ccc45a5726487d54d0485a1e8da268288b8db8119e629e66233e3aa10c34b91641d3e2944fcecee13eb917ec34760625c9f22c62aadce18ac321ca56c87d16a9f21c9d16a957a853ae469bd4cd498cf18b314754281)
(k 8 17 0x8bca46d94a3dd271d0890e50e4bc394990b528ea2e4498e443a943e9d63230cfb1c67d829170fa391f675948db29466a4e3a610f222c952324ea4cc218a8932439aa6a2510f24987924c8b238938bd34e871730d3312a44de4d624c5f9e489a56aa1a68915e43a6df613a79598bd1a6b91eec91e4fb2104e944393e94a27436a6690a55621f592185b225c59a74952f4399c64ea94f331126b49b26488c9f5534110e296162761e8d8cf898bb4f541828312a49b9e5698e83ea1f813645d97a7998a846c8c38ba1e1423169e97c9c90c5d0f53890a1ea7438e32edee3144daec9f8de87b0dce3648c86d98b147ab0d3e20ab1226b513666a2694a32a92ed9e30c8da1ef512e9d9ea772368ba3b0313e5496ae711921c7d5aa4d7e81))))))
(br 141
(br 101
(k 8 13 0x6149936b528a5953398a421770b80a94a2a4298a544d4f2d90c35192e3155638c43b4d3514e988d647c644b9770b529191465da94cd12e5db152a810512052ac905dd160a2961294847a6cc58e9193ec51956c50fac9126a3af4cd11e69a16a5908d30bb4d9a685a94c90d69518648556c54094580a24848959487d8e8aeca46694b35464a299b1d408ab8088499a7d25682a92ca316824ee9242e0a225052544dd263a3ed452d31d14b3b9a91d34c7ba6e62a1)
(br 81
(k 8 15 0x11ee3162d328220aa79f91d47b6ca08b59a91399949224a0a6a99d94a2a3a61ad68e44e5e40c5b66a69c4c3eb8e7e10ea1364bd9bb3c9d85a92ea124d9e618972cdb70f1722048e2e4bb3354bb2897336f614a9318677364a144b1c295c633e1e4ee0e33cc381afc6c99e9fa1e224619d47d19e6ca52559a8408e6d919a39b3c7dca536484790ea52a06322f494a04b150552e72425754a26c4da96760b367977355748b4ce26226b529d338e91d464c526e62f7)
(br 71
(k 8 18 0xf5514a2c14528a5a2c6418acf3ca0a3d4a224cb964849ae4ea225051d54b3513a4a8a92289d364eb2924ea4a525d66b1d0455c9526489d28d042cc73ad4953c8bd474cd1ee85a9512314e76489d23a750f77397a895cc844a4f2548bd334a544c04288e7144ea4d5b26484d94eb51369d254f3312da3d8cf319528589b1546797a5a87466b14f230cc542c3b8c685a74ca0ca859bc194a73790b0acd4a536cea2ec7912673c84a94488598a614aac47198618aab2c4a919b7322698a6b65498cd19a58d146d0c5549725896c67986b58192726c4ab0ca56c858a666ca1ea91628b0b663a5c619e4498c5559f6b57389714f52934549f44bae45aa55ea8126ea49378e8c7828db1b75f33d059a8c0a126c9d4951e662a1)
(k 8 15 0x143314a120469a4f0552426e2ea3a17210932068a90c645e8c54ad27a289b2c6931d0b55d98e5f99f352122854a1bcbf5cd047189b256bb738bb7b8d926d8e3dc4db9c6d98f5f379331429734cc712e409126489b549f4238fa599cc20495819ce49b342ec39a387d648a96da1c26dce2562671b0d9e45cf71133e8a74399acf14e55976e71c6c79785896acf36cd321624d6ac719a399a66d98eb31ce69b0e1e1544aaa47ba6c548e3408891266ca0541a1881aa91c1e48123cc42a62ea09ac4a9922ad7222cd34489a98541549f44d92ab3166669864db157e7b))))
(br 151
(br 81
(k 7 14 0xb942459c3c87c7440ada3d97b1316a3ee2640e3a28ab53ed331630f475212acd44d642424fb40e3a36cc92c4a187b145a8b17d8891ea66dbc5899b5d8782d49f5d25ccd89b4c103294d62616b351032987844a84b11123ea063aa92129a8b9958a7908cd948c7266cf89c2c7aad6546ba20666a08f75756b19)
(br 71
(k 8 15 0x204a10e6b11b6b919e3edc62fc2e48a43aec58acce32a8b331c9c679c6204a119eb12e4c617eb129457a84b92acd4598af6d8892bdc6254aa31c649990743db6476062bdc6c50ab2cd2e2e53a29cb92cd8e154731f6870613aa06b95dc2c8b9172d93599a1e2bc5127430914294ee2ece64d448b508aa519a4d17255408bd1ea94a745a9ea5097a553c8f529452954794a87ab247b90f6d9c68117b013eaa44f956274a16d861156a13a885aac81b3cdb4089d1528109e40a428916aa1528a1142932957ad3)
(k 8 15 0x7d20673a04871f61729722495a1a0627e6635e26bb1422f52e2c4ab43b4c39c80ced2e40d3edb13a5789f43b8c63935408c2809354643638cc71924ae42b9278d7172c5b6847284c53ef0e4253a930fa5090339c6ca7c36a850215250aecaf15e308e6ab18e578f29f448c5284810e79aa0a90a128920282a427d4e850b4ce34385da07174cd4110eb54a85cb1457aa50b0e38eb4d19499ec2029321d4a5a92a16a796c8a70e66986b1f50e0aabb4fa94559765aa550218c4bc2c4854a5a97ad30c224d095a93e57b151222481364bb18aaf6487bc7529505010fa53a043d9e440a4c9f11da888e9f5024f6028906128a829554899a821cca59e8d398c5c69905a28fb4ce6a98c4c399021cd5d25d4b63c3c8187d5493db4c7542cb)))
(br 101
(br 80
(k 7 11 0x13534c5796a9b28a9887b9accc52a0aa085ec267a295455066610ec527ad30ea2ee123ca6e6317055c4c8736e8a45d0f9e94550e0a29f1326e40c3e6a1371798cac678d30c8c5188559f55238d3722e67a1f3d4ce1240c4dcf6d31d)
(br 84
(k 6 10 0x1e4559f459452d1632949099e86b156952524a9f63a6117a1eb514a94416b338b87d4d65621ea99f487b365235c6ba76a58c8c529455eb495d653d18acd8ea045299a4a884ca4fb41)
(k 8 15 0xd3528ea9511d6297a5a8af11484a3abd11e859a6a53089aa96024748f136699f4fb11d1c895d553d1563dcaf4b9771d22b14314cd28a5454ca99f51d498bba3af44d8736988f3ec9a31cd342cfaa590a240c2bd3e92a1368e9845d8c3368a51e89b12c8512c912b5296a09b9994595a32a5254b53084faf4618452f68ab5085d15054d44dcf58e21cd913643cf44da247d39a9452a564209b6389b1f4e60fb1771a9421d4644d26104754d86152ad4184d33991e95989e44746d2ed8a42c8b8f3191ee399a64861618632ab23229c758787922e2ec31a645deebf22e45da645c6b1218bd0d318ca16bb528cf2ac1de6247c64499868e94a474c68ccd443b4c30c878eb156a42c61154792ec9eb2461976cd0ea3c976c51867a913988c58ead52a81)))
(br 131
(br 71
(k 7 15 0x39d9f350af829ea34d0baa87b99e9b36cfb34e6e54d0b9e8933d4af9a8a9d5473cd667211032be6e0a2a90c2b9126a519eb59a94599c647189b9e90b9b91933d3f2be671712157caed4d56142d308b9a881a0c0c50b8d9e285211938d17b0185c9c33ce3849f634d4e40cc52a4c78b8cf9394f36ce7142cf9a8a7b6c6db4e6f1d)
(br 81
(k 6 9 0x679a7351f6426264d6172b2164cea62ab094ce8e424e72f6be1cefb2d473cce6b21282908b59a89dcd440d16671919e286f2514af7d840cec40a433509b90cdd6a1132127aa1206131d)
(br 61
(k 8 12 0x4045dcd433d014167a2946797f09416822fc5fb2457b3caf9eadb1b699a7e6b27105a28d7405059e90b2d5339a8d736d0ba0cac69a56828c74ad339ea8317145958af3d42f536629a7559b9471771719f539e955998933d49bb9e6b2120a39e86516f22e58a9095d1b6a72d45cd064e1725297b450c365998c5172a514ab518aa99ac645d98e45c7ad7cde44cdb34d7e878a945c7a942b5678ab1ee7331d5f1d)
(k 8 15 0x33c69a9238d014167a1770b36c9f11671b3e6a1b7094d505a0c9c34cfb8290f8490b3ed3319eb59a8db42e832b0d39e8bd9a662a033d998cf50657170b584a66a7a165162e2bcf5ac8932be6a12eaac5ca2933aad64afcd70e5155930735b69952953d3d4afcd53a15ed338e0b211265e94a1d47d295721f49564889255522d4e331cf24cc4f9dc6bc0ce724d03191124dd3550945588bf4087921ea1204021265e95f2143c6d19ec70cf239422bd8a7dad49e5453d1b649b14e333f0e2d455c84a192162ac490a1e5fa06da2bcbd2860b1d))))
(k 7 10 0x27639e0b214746b9ce11ee78ec0c4a58f0b13e9f850cdd9e2757e4dc5ecfd8e4cc7b233575b43eaf5cf13165516328586794a5cad55d4ce26f70f726cd39883198a9316ae71a6f5908e73d47393c73e1cb2a77538c8c9142cf3146b99eb18e869a4d03286570f)))))))))))
(br 56
(br 186
(br 141
(br 160
(k 8 14 0x12748490cac62b2a46917529035ecc467a6233ef259c6451986598615e9012dd02184750c38ca744ee87795c85b97a6117e9d548b731d430519aa1927da90753c28d6e5f99f2b25693c172249d1f416f24fc62d7f5724e658f734c67c9d6f4f22e33cc7a7d0c8f973809f68bd7e6230c9d0c948936a92663dcde61a948f93acc8e748952b98cd94b6863c7e4e47d2b50d9a47d862aef747cc5152cf98cd493b0a808519eee32067bdcc7ba6c81a022e5eebf9895724ecd4253b16eb997f318f8b2cc45bc9d638cd745b936598a5508a11f7b9143993087da42989874217ecd0db52cc4c38091f486f24258b55)
(k 8 16 0x4ce330136250ef2b1216d09232267aa3389685795d8c33eca3e4c9faed2f21101a790b406877129e2f55f91a5e1f72315f528b15ec5f4238c55e2ef7c48a7c5ee256d891c680a3e4bc54a869fc5eb7717a8f750c87d3c8795b91abe3ecbd1ce47997231c6b997ab7a18fb57d73a78abade7f1722e518e31c74f65ceeca3dc7ba3c3de1e8badc5b9176c8a4998d9ade5433e869f8fb2de9f6522e61db63b31133b8a024cc8b1436847a9737130943848a3a2e67ccd3fbcaec84a9e48e869fdbc53e8e3ee7e97a5e420d9a7c8cd096fa7a7f1723f3b98d54a19ee9795f25eb70cdb2ae3431c73f8b9433dc45a8c8b98acb9da335d147c8a4298889de487cc6ba6448fcc569485f60cf5091f58de489c866623f792c46591faf93fc1a762759f310b94b913b79195dc858735))
(br 91
(br 171
(k 7 11 0x14543d094642ee32848b33ee1e1f70124eaec3d1928d7c13ad7859ee87b3ca588f405f6173214fca09ea3bc9e16505ee1e48f87a1c52a32295314e8a0e2c7d9ef6f5c8f713afb638d343cf713afba288fcccfb14b0930dc7051f680a1687af42a596698d3879ee30c49d7661a3c4eb1df62ed2717c872622f64e4c527a2a9490a6693b0c69a4eaec25c717)
(br 151
(k 7 12 0xbb24ef7121a7a4e4663a3066997b51484c223b052f4df33049e0238e0aa123e5eaa4c930863256871ce50c14bd37d0434e4221c80af64e32e1efb1452335331d9649c4ea95c6515214c51d5d8cb365a6515f71718a9e8a114252a3ca8a068a27aa12958e42d724f6a709)
(br 161
(k 8 15 0x13326707187191167dc3c71aa70921e41e428fa328e93147c4ec8498c64a37123aa08e743d213649d266509418fae6de276fa4fdc648d6539ca132cd9a2c147da0247e1247e3225669b0cfb8788b4048fc6471c24659f695c3cc6243092430f464a243c84b8c73d160b5f23e43d16998f5a0b3c26293216f524235e62cb1aed9a293d3dcd326261cfc54ccd277192311d9fcf55d55541a9890a847aa344d8f750a958f17176518a11771d468f24c55223d4abd)
(k 8 13 0x1272570911782a134524e45d09528e74ad3f49e8a4acfb4cea22ec97aac8445d423eee24f47da2e9fdc68a2473d4fd2ba8c748b8e799c6499a56938aaa4ea190885ae60a47ce78c83692a46a8463a94a984d041c6a515e6fa0a66284937d8b939caf24d173526690a2e48485c8c859cc6522e3791661a068a47c39a9e4dc5dc647d23137176390927b17a983791681266730a5284e629503532668ea12e309b5290950b1e0ecb))))
(br 101
(br 99
(k 7 11 0x15ec51c638e2e1bd5d52d5e24d095993322f194d41bd772144825d766f1455057709408a1a8a9ac848488d8bcc4515218bafcb33ca9448a82122a5908a51e662bd25e50ca1d16420a74f14ae326e6209b98af45e9d42ce86a59e91748c5ec868227cb32966aa1)
(br 169
(k 7 11 0x26ca31aeb31ee739198b88bcf499c648ea131fab921474619f735a18f73ed174265e8f17647d2e4d946515095491d2ed421bcdb33cc357b8c7ba7e4cd3f8b8bf2be0e2433327b171530997852c5d093ec8b30e8673142405414255212ebb5298681)
(k 8 14 0x45d3d5048fc6521267351eaa8a8e99923486824667a35e6b57246266879be322ee42283098fd0c909217d9338b941486132f0579869751e3e7b93313d98d762e13e52aeca9242bd14aaf83899a433d09f14abf8b99e48d478f9ef311338c90b8fa4291d0535ab890d04a78c2244df3310398a824c6bb1797884a422ee66485319fc5c8bbde86e3232908c38ea4617b333065ecfe2e43c85c851d48d35ab93348c67c745da3a91a4317a19333ec87c2425cbb5495f17978a7b3c4f95f5fc5cf718a5ec1c6192b2ee2f570bd2ee2e7bd0c91a662ee2f2f7189f1a4cd314254a9a8a82c908990af4ca43cf717b3f1315f95e2fd215ec5c39d4b071054766617aa98b8c9296132f0c92f62e39e12325f64589761d0ce62241250952942bb19a2ecba0a6bb52aa444d52c530d0345)))
(br 81
(k 8 13 0x19f453d471cec26ca9336666f13b4ae6a909458ebec5c99a475f63d68228335466ba8b25648d71a28e35c63a2ee422948f98b23486830928a6b91d8f94546626474aec65212424c633413790348498a748e90590ae45e9ae5dd144855ee37d9512773d256988cf4c67b452269eb1c23b519ea435384cbcbe889b5d7235e8a71935515316391f0f54e8f7a28db5c8f57198f33378db23ae71135ca8ad743c8593f91b1df635c41e667baa48c8d787d754b0db5c9370320ecd458e735c2e93d3ae649dae24f531ccb1c85a0a98a4242d31b8d144ee3ee31a66b93d73d4e1248c90d1c3362642646e70d789cfc6b9ea1ce7626b4b4edce2c57b0f14b6b8c74fdce6dc7d8743)
(br 71
(k 8 11 0x934147533c2e85cb1d4a64d0433d3634e6624ea925e826f19e2c51d308df170bd2ee4231cbb9a8bb5145dcd63afb0a92ed9e5052115f1d5e9211b71d1373558881c4c899c71d3d45d9aeb94fa2c67aa2a292349e3a4ce422ed1714a5dc8527a0c244051da895d8c9279085994236d0b5ca94c9a08b92ccbb0f76dd3c81a166d97741378739b671abcb3242d317a6493ebb7d86140c58b8c6b8c237aec27d2147576fb8b85dafaa1153af99f5147433ea34514b211ea33e8a639733123e33e7a62d06132f)
(br 160
(k 7 10 0x2ec8bdf42f55e9d8bb84b8c28440aa57626aa9628cf1a6a95f97b4519e2957e5ed4c4b8af5e902425924243aa9469af4af50b1cb68db8f8bb1b65ecf452d16424851f1a7278293d11fb6b5c91a42ab98f4f2f3459a81a6a56b893a963e24e86611b66f22e32b9)
(k 8 12 0x5a4718b95089f13fb91d4a55f6a30912fb4aa249c45d63695c467d460a27ca52ab7184d14b48c8a848b9c6b1bc867b8cb9b888b917b4ac434e2e7d91750f0b71a286cd14e328a718df4f16271976fb19ea989f5c9c68ba8c742fd3a2c5c62f4af22ea563857d1c975c8579c76f1f7271f663a5c718bd45d16849797daee8a063aed4b091628b18afb4cea23148115e26ca15d92ec7aac844d9218b8912a4b9276a2aee66176a92e517191362bc6b99ebb19e9b1014f6a2909845c9366f998a92c569066a3aa9bca7b5107557d77217d8b91765ca3a56c91bc89f9ed445d95f01173211452693bb2ac4678f648ad290a851735)))))))
(br 206
(br 91
(br 151
(k 7 11 0x4a55111b8ccc48d9218587bc64a2a522ed0f0b37d3c475452635d718e354d43658e342cd75d898aab295bd0b69c5c514e3809352ceaed46324763f3329e55ee24ac62db68a514f54ac99d3eaa1c7310cb9896329ae9292da1af17a7cb545b494f43d01a8becb897d4c68a12b859ce7dd151da88fb546bb09)
(br 141
(k 8 13 0x334bd2129aa7438d2e514c54093ab908fa9f4329f3fb2921aa88f98384ca6ba4765b71157514f5949458ea6a50c8bda52928f719689bcb47d9eb554d49bd1642b10b196895d148ecb53590a84948cd49e5a295791ef6946521a2c044a4f733506284da9994f3233f54c43d7e669ef45117a1aa69fe94a79455fa4657cd333ccd8bc26ca54ca9e95090dba78e37d87936b2127fa52af998bc752db885962f432469ad141b35f8bcfc80d4eda1ef170dba7ca4a7d4d35aa87199a518e35fe0ca9963912529ab6ca792987a02594cb8bbdebb31)
(br 161
(k 8 14 0x1e66bc3cf71b66bc2c3ce323ce0a2c4d33ce1e4847aca50585b0c6d9ee828f735cd323ecb4ac9b879511af2185d3c7b8f78c866c3d1f80a0a4b6175d0cd7b91d49d1f82a024ac96d1d35878cf53e17332464de164845cac61efb2d238c7b97b9f8f7b1d949fb3290db66233f836247bde4bc9ee6cdb4b123a62c84bcad301a28515335897e26def31ae921aac5c14647db729a895761555476e2143552df459092745cb2d14b29b36d5766309)
(br 171
(k 8 13 0x3ec99c7c6b8cd4ad8626b833dd91ae84a63e9bb6c6dcae9e4d5f70f133798fb439459093749d45948aaac4515624cdb67bd445cc866b0b0aed3d2794a3a4acf74fd274849fe9662247214a5b124e90e247da6f79a296d5766b051ee858a32049d2e58621f31ae8f742e9e3dc66aa47bae6671920aaea1e475ee9095f969652cb5d5569e38d053dca11c67aac47ba53010837197e7dc868a32d0b14ae39f8f749e6717137476e251e4247495d16a263d7145d474fc7dd446d926679b355247451c76d5766309)
(k 8 13 0x3cb34c91ee6ba1254d3766887a5c87a2c9f3e8caa92d243ea290a62952663dea298902404f2a52f4989364c656a11622b65fd144eae66222dea2c5217d8cd25abfb6c4ec866e4d498abeaecfc93a6b4726b5526290d160a49d2d23f218589bc74b493f55537b89432d27e26d2ba2a662e722625ee32d6523e4ed4d372e59a4fd0f5157f3104dd6250cb6a6a3a8aaac862e4a4274f7a2965a38dba9cc5210bf3e90e4088b36d0b5c8f764d4632f3)))))
(br 81
(br 132
(k 6 10 0x1334dc94cfc62aa33b18a4a5315499a81abb5711f476e242e424ee631b0e3989474ee4238e3a1ae73aec47d4a971aea994d0c8e8678bf818cf5497745476a20cfa8d16621b6a8ca46dcc6bb2f)
(br 97
(k 7 13 0xc524439a94bd081a9852a5e6ea2a535725225e6a2ed361968f1f697878c539cd35f844d74bb1229763866b9c66c3c9ac0c9dc2d9f1b1359fa762548f26d9e1dd5e0fe8293b8cc7d7e26d512a335177197390b1ac7aa3c8da76bf26c66c4c7a95efb87bcc6b98e27ebf7384798b0f21f1b1631347c7dc2d2e19f0f42c9da17931ce97398e711b73b3c96b1d9a515352bf2d21f31ae8fb35c80b9d7743)
(k 8 15 0xbd2267ad5c9897e4c5c640dea43e332f0f58ca5a44e634326a2f50f988bf94a5a515518cbcc5e8f75c4bd4188233db662c6c5e93e2eccdab93b252adc4c89a771f978cf8d8f739c8999ac71b64da56d7a18912eccd12257d5cb8ae68c9133d6aa54e3f2f0cf548e766c6c2459e7b9ce2e58f4317695bccde19ea917b570a139cdb5998a31d7a1b71938d73431ea56d1f71896da5512a35d8ccbc13eba669531b0f75e97262bccfb33226579ce2bcb38786d9a70f39c7399a43ebaaf2026290f5c976d7978893d487dcc2f652a2a6f2f18e3666f57658a3aec79c3cc78d91b23ad712985a268db1c6bc3e86fb28a2f6667d889aa4cd40ed643ccd40c5c8bd33d5266ccc48e3235e5a3de635d3ee8619e2f6667daa4739727dc0c33d5281d748594567b363619e7da66a940c67b34578b97bd75e68b)))
(br 121
(br 168
(k 8 13 0x1ce4dabc39ed68b27e33cf7948b95ec7f364919ad3ca291f33e7e4a64ec327e3de6294d7453cdb9aa5a116b9515538e91f4cc8b91c0c658af23c977d8b1173a540c8fa5a94dbd276199159c8f8b994a5b6f25a2fcd394aa461c9e9e36d27998a9973354b45894a5cca6bb0f2267b9139a8c3968bd90c2c7ba266d8f79986523c812e49d4cc5e89f6da2c7b992698bd679f69e47c87c4c87485861925cc3c1bcc32054a4e9fc93a446dccebb19)
(br 144
(k 7 15 0xbb4b4a9a0a96855d5b5cb0e6b6d0b156f1245f4230c4654756d868be8489c744ba0c8ba32afbc85e95f1717afb1c64aede366a6b1ab64668ec3be8a1c5c8eac6adb0f0b450cd2865b690b92bede13669ae4a14b8b6c5d1342d762244bac59b55)
(br 184
(k 7 13 0x45eda59533549176984decaaac5c81a36c3286415c733d28a7ccd575b555cc92327ea1c4cbdabe698f74ce8717aecc446f1a5974a4bc87d0ebb192ae55f4a4fc8cd5c99d4c89c16d229f5746ca9ad33f2af33b289b9eb6f64cc9e6487a67a5aa8579575cd3c87af622f3f69cc434e1e8da173baeca452899af2a5aeaaa23a7da6617586b132857ac4a12a6a53d44dcdba9c7485b3732186b12329da96532d)
(br 80
(k 5 8 0x45eca33c57c4c7bc5eba2e599aacc438eba46da529e98e66f3351772d)
(br 88
(k 7 12 0x50c9bc7450eca3d68aae8a1d945c9eb55c8ca4d68f54772250d0bd88bf57652184cd645a1bccb445da657ca922ed3d291750d5f34cd92a445ca9bd9a6a1de68a45caf987450afc5cc3a2e644762ea928ed9b685d9b245eda9b0c2187326cd7c8ba66a922ed3aa8db34d5f1a7a9137a11336b68669abe0ce6436e86236be699e491b6434caf8b929878bf89aa6bb31)
(k 8 14 0x2ba276f3354b4ab8d3ad8f741871d8c71d5d5b57a66664ccde45e8f75c9849d22e7ba5ed9b68d9186bb0e6499c64ec147199e45d76bf14af719ecd17a52913549b22ed8929652144a519e61a445faa4d94e8d3184939a7b15ce348b899aa65244cfb45d334e861d5c6d245335ce96ca27d2913b4e91b719175d91943d9e13640a74b92a652bf2064ee1edb14a22ebf4e89d45d52136bf5cbdc7ba1e2ed1f4ce2ecd26eafab645cf74deae46cf7a9a7655cd9a187bafcfb45cc39fc4eba099e85522ed72615944b972575454cd5329366ab31))))))
(br 71
(br 141
(k 7 14 0x1b67aca51d4b491404404b92edb66497b311294c59e1f5096d865498c94a8c94bacc4c47b6d9266793136c39b3ca21ceb92ecea46a74679294c57a2a5763256634cc939d729b1191a65d25652968933dc48b8cae99a9d98913253454c602a517a7a8db33cee242bd2ed36a122e45ca1bec4e92ee726303618c33dd76598e721e73b0db64c481c7473b359eb1)
(k 8 15 0x1294b49140494a6b5117a5dcc45da6c44992af2269f232b3061d4496a7f014c71643d33b8a4684a9498936a119e1f57a2f4849a6a940cbb4f90331c910c771a5d4a244549dd195991732454b6d5e48543571094b49123b514046497b31548912a5032ed3e2f4e35091730cbd5289159d0c6da327a865a0731718db1af0b2265d9b6859be9e554a38d6aed445e9a63358e465766f07b8c9c67d99859c3c4f9625c976d739c545123b9c6af7d8a1aaf6d4b494a634525a4068b6920a50da11c681a0d5f2be635d286818cb7d9315dd562e4c439c98d7ccfa291f8ed4447e62a8d76132f))
(br 101
(br 161
(k 7 13 0x32481976244bb40d7a9f109555194752db8a021c7192771d22729a889f2a2c92ec5f9c6bd98aa41ee9991363ca6e21ee99aec45ecae31ee84ae2a2ca662252bb2f4c3808e331c7d57494cccc3426a2a52422f5362f4cf7193195a843998e5c464d44ca2032946c859ce561bc8b30e32b3)
(br 141
(k 6 12 0x23245c73b0c48af43dd09a290963a66bb9883cc5cc33ee02a514a8ca3a969228086f1b2c92ecbd98aa45499e63acc848cf31c2fa790971921958cf2a536a1)
(br 151
(k 7 13 0x39b24488c94aacc84937648915ea7c4a60210f94b4d19b89450d3206535d988815745dccc44c26a2a529e96aaa196ba26729a99294b66e719224a45ebed178087d2533329efb0cfa2c26a21ef372bb29204e398aa4408d7399310be9e48656485c6a1)
(k 8 14 0x12a64abc909925ea7c276aeca464cb6e24d529808cf2f4a2b8c2e99e5eca45ed4ea21cc64c14649f4cd126950e6bd98aa4a2a6e3de5263acc31c549229991763b8e624c43dd523dcf329b893b2534754d3f22e4ad77458088998e3ed3cc3176a99c663ccc8fc26a2a526638c67c14db98a3a9a8db968732ee42a11c62457a5d8cf334c95783dcf32923245d0944b1c13eba1193cc5d1f4ba064a5014cd76e31173ed76815292911952b1d6609398aa227c3ed449232ca44ccaea885798cdca8a047ba664a6123d45292d4153e49cc62ee3548972049ab1c4c521a2a5a9ab8d4357))))
(k 7 12 0x8b28a45d5224c7d43d13698912c484aa5b645deebf18650d764db9c10e4acc4915496250894a6ab32c4bb4e85d224f71fc598bd2e912d31cd36cf05f927314054a2e498aed3a2fd36c712947cbb2e4b1618bf30d5d45871d0c61cac5fcde2e4a48fcc521848b131df697))))))
(br 196
(br 132
(br 168
(k 7 12 0x51cd743c8e9766cb9c36ccf27c4e9367a6c8d37a98519e4f8cf7a9b33d51cbc16f5c9c7918e8b931cd39c71d18e2a5c73b257539e8a91c6a533e8b072527a93d739b250d3d5160e3d491b9cd99790b64c3ed2e30dbc4e9c6678e3c986dc3edea9216cd23a9ec9eaeb727aa9a8a6299a1531bd7671a054a28c71a16a54889fa5ea1881abca439e7b5328641e7ae315e679265b8cf4bd92528cf40d1552cb)
(k 8 15 0xdb32d4318e5b82d65d5c8bc9c719972b0a5b496fae9b1becbc41d43719731d2a6294a3978e365a3a910fb5b850d5d961f6b721e45e8633eaecb1ce67c6e8a4f53f23e38d8a2bee345ce728efb5bd5c45d766291722ebb3156e43d47430db8f91f4ed177194528d7643d8a43d5f67c6eca414a1a8c67c6c87a5e5149faba36b727ea595752e7a2068acbb690f23e2359e36d8b1b0c59498e47e3624ccf5bd5eab310a12944a686a3095a98a5a18a129495abadc5094acb9e88d4f4b31c6af11abb32a1c6b746a745091ac521642f0aa5a2c8453c71d0c7199f1bb2957aa89d89d2a463946b927ea5a18bcaa56f52eaf650a98d969a186ce66af5523f5d94a426156d0e38d8e3315973125e8d931314a565d3c94887ca53b46d96654d9abd54738a535d7285897b25b2485c638d8b432aa9dc1e8a5163b71))
(br 174
(k 8 12 0x13f253451274a56982cf4296f33522e4f65238ef32d093a867a2a4f31431b9a82535cb1968b11632db4a53a10c197d79a36919a91b2845297a919685962646deb350db4bd53a79537acb6d23d5651173d17b2d8ce4441e8665d55978cb18689c7c89cbe7a14a97d3ccd8c863aa6bbb5c4893d589121f5b2f520e41e873b23243d1ba1d8e5a51c7988fcbcf352cf45caae2f55379089af68a3e8fb2252d112bd5293d2f5735594dc49493518f2d8393d25b072329fadeae19aa5a772d8d85b9625ecb45c59b3da1c0487b7256c8f9b291798f349cd3acb4f24ef5c8aaa40cfb4bc7dbcccb1921e6c352c15019e93d53cc724e81b8c36cf738e0eb954e5a23e5cd565351)
(br 139
(br 170
(k 6 9 0x14528ac8991b497965565b8cb43155331d9655d6e234b911b537994f594d2c055b8dcc43cd623d4c52e5762e4c54b82edc4ab957a2cc55329)
(br 162
(k 8 13 0x1e69d20e7993a62a7c3653ab708f275b248abc9ea5a20e97c76d20739e98abd24e6b9eab720eaf90a84969b135d05b48f346c9e9eab79482ecf4ad99b4317a44d1b6d13d2dcba46e1642b132a4697a2d7575b8e3123571535b658cb6348d656363cccb4144e9428d1e630ecf31596bdb68bb3ec6b9ea5ed0c62847984499e56248c7d5c9222fd1354bcc2ed522bea95e98a2f542cb24616ebfcf8cf7bc6ecb310cd25a8ec1c62a3af312da9cbe7a20e97c84bc96e65ca4c2b1e5bc769e1424bd623d56f210cb9e8e7bcb0b2916ec2c76860bb34d4717f8fb2b2a1351af332ab2c6c3ceca969ea53eaeb715e5098a64b2e6371)
(k 8 12 0x2de31d5f214fc8e97147cbcc8a32274e354e42f324223b3f7198da98912bd8ecb2425c99a14293957a7c85ea142e32e63ab734a285963cc71c76e223aa136a5baf49e97b8d0f35ea3b99b683eeaeb71c6f32ae9fa771b2ae7994f8de36cb311311966c9eb719e91db4931263571995a6869fc6c4fee24fe62f3236cbb2ca4489726685495746d623cd4379097d4d6226d9a50c84ab8bb55d968dcc6da296a3c7d192a638ccba3cc4a9a96afcf6e227c52d3f1c68cd3ccdabadc988c371a52f3131a7a571b172b8c1eca2db470e34bd1b589a12de8da5f9150a434f0d35cb264f6de2c4af2e5765499b5716da3a7e9dd4ed32d)))
(br 97
(br 161
(k 8 15 0x39c6db1ccf27e36d8e136b1295ce67a3c3693a5c92a465012426ba7f0b9491b43cc62e2a8a431f3660a47cfb256a59ae699f70fafadc6b8fb5d9295cd1f12f3b0a90fb2a5a35c87c7dea34c9fb5cb64752327f1f13652dae26d1f0f162a5c4dce39d1d315b2244732ec73d2d7aa323e4b4a2aa65ca5cbe9532ce8acd52e1e42d0f44e7e1b448c7494a76a9a0e4ef3091216c93152e28ce647cc52f6963159acb)
(k 8 14 0x4fd278590b2e34b87ca449d724aa1c7da9680a335f1ce47d2e66a964c5355164f0529655d2d13a4fc0e3e23f21227456795523f5312eaaaaf3b0fb23aca47d134718a4c59526b795f9667dd2c47e0647d2db793166929a5d3e1e2533d4c494aa625edf1f2172b17e4fc4e7e5149113a9a89ea3c77a2c84719454a6cb3123a89a9e44d2bc89055952d9896f23b459e93dc2d464ef3066d161e33c96c7d23a591f8190f40e7e295e64d52925a9fa075318a98ae34527ee3abb2c4eeca203474ec8fa9e9dd945dda65a4b48790f9fd9496a7f6d988912c4f5365994b433d6248d9458923699a9791eab15c49498a7199f31a293b5148090147ee32d4d426d013161e9f99e48cc6ab1b))
(br 167
(br 62
(k 8 14 0x3dcdb42c2cdb667c6c7b9a67190f7d921859514051924f0b979312634526280cb480d563610614d66db23685a02e32368297afb20285b4eaeb70cd2f64250d3fb8863c045097b2196a6a5e6aa2dca525aa2aa4c2ae6a3070af5092d4c5921854a44d0714b1b1f689a3628686839cf2626aaf20eb71c6a53245bb1448af6964a483cb53522683d16de14a41602a8ca51d2a32d14555ea33521e8dcc5522a59acb0a299b6516587d56624a55525345b8894a5a13b0f3dd3f34f6e41726a9157bcb0a1fd2dc8dbc8ea5b4b1725ec9c82b36a2f3)
(br 125
(k 7 14 0x819ce6dabc85b5c96a8a48ee232a63cd53d5145dcb6a2b48b118aaf25ebd90c1c5d93e5149ac4d5e4a466ace1ef346ca2a6a9690751494a5b0f7997b52cd331d2725b0fa18bb34e5e416ae4c490d1498d5636b728e43cbd9488edc489a7b514c45bc868a44d8e28b2140d2d4fea641e36cb)
(br 69
(k 7 12 0xa10d366ac46798aa92067198eaf1621d53eb923a33ce32e4c79eaaa96af4898cf818af878bd83862ca4c7246e3ab867aa46baf4b3a1b2c1eb0ba189d39cf71730bab92d34ccb173232430b83adc36ccf47867aa4b325aa1658cd41d0b25adb5bc6c5159194a5a48942515234ec58ca6e221f4510fa2903c6d9446f1aa2dc5559882bcb1478b1399034518b2917698a5241e6ab91b682a7489b8ea2f3)
(k 8 12 0xe342c6d98e4c59f1b1b6698d72bcb919ebd4dc1c1e54a46d422bcb34b8572fcbd2ccafb7891324a13144faf60641553247451eeaba5f292044da631b54891204db39d9acb15250846e8a43f1b6521f55988b4ca440f1b3155494a3b45b8885a3c2fd4a62ca487a0e85ae448b8c5fa0a9da8bcc7b92b48e0a3dcf38c87f34c52b2c9b838f7196a9b6d2b8788ca0ea51c6f5262cd13ab912e9b8d8d738cb326d0719adb1768331616b7))))
(br 125
(br 141
(k 5 8 0x15517aa3176cb23e34e0e8714787a3c69a5c94971a390fa1935aaa8ab711f5b935a3a46c7)
(k 8 13 0x51466a44a3a8a5163b7123e4f63b6913528b5bbc995c8aaa4767b511539e9539a95356e8b2128a2ece74792e4848fc144a64f135791318b071b7274f95318ad308e4face1ef311f44c6dc3d5e4b93e27c909c6af28abb8392d38c9e86bc3eab292069d27a2ee62aad15464d4a2cc4324bda8aae21eafa9cf493d6c9ea535547cbc5c89d6d9a65149f5d923638e77989724e6389f5dc1c47576f3478bb39c2957662b5cc743d47431279a953475279e92da3951a294b49d45414a2c2c8fc3de6474aacb527217459790723b2d23aafd15271af0fa1887485014144f48e514bb0fabadc43e7a07d5497a2254b0f2633f9491f4fd072769fd5d436393d2172d2273f40ea6147aaa87294744767aa121641e7b2119a43d07bc8c59ed44b9cc68acb))
(k 8 14 0x10f3dc5f97157d054edb62bcbb7384ad3da8c9c5dc8519678c5274c738c9dabeb8ae53e2772d226579ea31d733d5557b070b37ba1e738cd3dc89136736788cb8c8f4a4959cd5e41ce344d3ef311d8790f859192cd2b798b89b71f56d2b1b6d7ab9231a651ee3451ea9d15e4d64f5331cb983adc949c633c8a2885d4089896ed72bd8a23a98d14e354d922a47d122731ee9b5e85eb1c479cd422dd9acb2aa47e96257214c571a29354a527a38cf2cc98c7c96c1e771b)))))))
(br 141
(br 174
(br 150
(k 5 10 0x54d3b505712242fd4a9127628d22596824eee2b9322bd0b73e8f75297aa1137b693bbcb22b1)
(k 8 15 0x137246809424dd63795a51929e45c4b93a792b6cd52864894269e51a5e8c91369d3148f934bd3d44ee472a1b65e984a99d49d97a54c9a3ae848b91ac899b79117468f7244cd1e54a4ed91caa7446b177259d13306f71efa12478d13a45d4a6297a79246a9a8a81ab6cd22f91b283de9e9fcbc55cd3a78f7a1a7f172ae81cef5b310e35f99a26c4db2dee7d88fe2c8336e061efad12254b36021225ce350117254a76320c793a771f0cb5296e61cdcb2d0e0b410b7408cb4687921ec33ed4a47cfb5496516791488fb16f7918b69508fb515271365fb3433d2252b0e8247c7ada563351269d8ea3eeca126a55955234c49e547dee4d29a7653142fd4a4da7452aa452af4f24fd3bd689d809ad47d5ba089fa271928a47d7379b893b4056329))
(br 160
(k 8 15 0x29f2f0ade2d31317064c65ebf262f72164652e5dc847ba029090b486fab887ba96dacd15353f0a2762e69f85b4852b42751665494301b6c14ad903a796d2bef7a291f18550d2baf93b16e62b3e9edb1b6a196657e3e62afc4ce3e7da56cd848a32944e8c2b4ae447f22c2aa6521430955cb4d3d6d2ae7d8a1c6e460a19aa2aa45e8cf59a46036514628d7247c8fc047ba2f3124232c95335225cdb54a2e47ba42a549d432d103a2a5abead2516cb35)
(br 154
(k 6 9 0x4dd5b263531eaa2acb33262366da44eca3d6d2fb21e47d4a28cbb31444a16a5516423d47aa3a9dda467d156227522c3)
(br 150
(k 7 14 0x343214a49491752a3b7932223ea52f7421ef4550d3b9893b8c89da949de84abc76f36d19a45c999ada34ecd35289128d7a177175c88ba5d4255d3b1ee8093358d14afa774fbca53651864dd3bb2880a073750e8b71166459a650d2e2034550c8cced7645c97d3d4354e0769)
(k 8 13 0x44d015f49fc74a1972529ea332bb2b79323fa5307850dba1a76f5b89274fd3b80d94d996e459f661855e2e7d91761d0d3b103619f73f1f75327ea9867b4cc522f27a7e3473aae8b95f45e86a995f9d8abade9f09b2cc44dda6859331c729a1883a17094a70a4deda4a5ea4ec66b0c4e8933d552b714365a7630ccb82a32a580833ef3055087a99e9d1428b1724a54a508b76290142f269713baf8e7b9a4642ca12f6fa8caec9dab685b364245c8bee452ca448e4e63cd32539724727bc8972a473a572a45cbfd7f436521257d4a5e8afa94bdd093748ecb6d989071c74322e9990361c049b965bcad290db429ebf94bd56345)))))
(br 91
(br 151
(k 8 12 0x93c1c54c2d052524ad0e5e8cb4ae0a6f23e516024b52783a325b60a7d1428292d19af71767bc2cde25ca925acd217273ed3c938cd969019a8a52e4b8b367a53c93cf68b330e64c6b695a16514a9335964ccafd152d5d94528aa150d3169c5c90945a0935514a7a5b4128b31b68a79eb454b4a2cf6e24b50b415011575492f0fa888ecb50f29f45b4bec679855b60a8e84fdbc972daa9216bba2833cfbab8a5b4adb410fbafa0a67d467b0923228b0523261a08d72534f233275166641c718f7ad8f76dc6491c148c9eb0b3e894c3d057d9451c6b8cb5194a4699457dcc62f5d)
(br 171
(br 132
(k 6 10 0x9190c8bccc4ea2cb291f9889d1e67acd28642e2e5acdb99f0b8f84a5c71f45e567da5c4fd5322f3d247455b6624f5234acbe9eb29476a219f1f48d17a0aa438c69b2a7a1c6a11c6a53f9ae2852b27)
(k 8 14 0x4d4f710f1f0b1b1a8a5154a47d9a6dccd5c95d17654abb3f515ea2ed336b89ed45411626da7b2914f9ec864f0b24e19adb1356d9ee7d24623e4e8ba78989f498a7a8bae895ca445bcc876193514b537dc3c7da667ba1ea29234749e2e499cc4739f71d25745548a7cfc95c8495c3d2e4dd3550485a574566945ae8e71e62e5f67f2174535cb29429593c147baba22c699f69e544cd4c6663dd45a08cd1e6a52f4f21f466a34956490b2a333141c6951949f482a747189dada16a55cc644e8a14392120dea12794ad67b12f2b5c93312e5da0d4a1c6bb1c6cb13b5b13a8b4ade6334b931461a4e834ce162bea52e4af335ee32c98cae1e2e457e7aa0c849ec3ca9cb4ad9c67aa5657d799ed15f717))
(br 161
(br 174
(k 6 10 0x22cc387a163de0b23135a79eb1f19a6b9ea3c99248d731928aa09453dccd2fe631717a1f7314662e2f6a62f68327)
(br 147
(k 6 9 0x364bd8e8c796d445ea5a9491798d94b2afa4a6c6a8917adcf480a5a509ea2a5215ed14beaa25952db1aa741)
(k 8 14 0x35e667ba7485a1261a8c859ee2867ac722c8ba0ed31ee26db2275a632cdb2473d3dd8e20efb518d92f51613a69d3d33216699ee99a2c34ccb878f385b0c3189d34e0b093990b43cf71f67a986c722cd921ed330dbc8b90b19709398f736cfba794f4d90b21f176190710763c847dc3cafc26de1f70727f1f11d82c3c9095fa2c5f6e22c90c5cfb2528ec274a9726222d177a885c7c7ac5d86283214fd2d22e45e43456b9071ae5ec2c57e7e99c5d4a1466dd9495d151d23e8bcf612bb1ea3163e3d51a45d1d4a84ec7d4a4c4f264880d94e747c4ce8a9bcb445e1ef55891f2ca7d2047aac572cd0d74c51d9987dcf5354c61e23a7d4cc7ac5e7e21683d3c94a3b33246fb1965e95f7ac5e8a11fa89179897ba0d956d4745fd14a0cf612a9)))
(br 131
(br 181
(k 7 12 0x2434f2667dd6c66a135322f2d11758a0224f9929e5ede6428c93d27ab1b496353ee34527b5d2f219b6d90cd449d2b53cfb4267a4f50b41666415099f9839ad440c73f49db64b4c92a52a515ee34d7e28493ae60b41)
(k 8 16 0x4148b95145d1d5955fa7923ae919426a73d25a596a2aecdc8ba5aa8abb3f1273e92d45a66ae885c85f65962e84d14999f60c6379164f1969f35242959234ace6514c257cc9212815d9174b945ae89ea84c993927425534113356c93d7e82425334dea2267515767e204999eeb926a8ba7499b167d91d62b8c99b1e9e45c9ed45414d55da98cb1f661256972cea9246bb266cd57491c9e8b7f121a7ab653d09a9a5a25afb42533a8aba42cb8aa33d25654e2e54e9e84c845962f67246af901b2c168a31d3357466a428c933a8d3e6a424c5176a528a4b5ae5164e84a842fca5968e384a325160ab924ec928a84aa68393))
(k 8 13 0x3dc98aa25467b091947baa6a2b347190f414bf3de528e9f425751253414c5529519a64a34879767b87baed022ed311ef213ca94bd0731f6afa29ae45d059888bcf612425058ea844d92345931999f626d865bca926acd49e9e23f5126f451f693d3c93d760a11da8a82a911ac9126b98c8cd3d494c9e164cc90d053f25a9fd3c9e971b2a5b5315f96aca7ad162e4cd5b28b4f30737169a791fa8931a293daec14a2929829279a8cd9692790c2ca2a823c88d648f72949d5cc644f69e595712c521a294f47d374c67e4b4a148456edab2abb31a9c5ed64dc7dd4c948fb588b950d3cb89312d34f3f92a4868b0512754cda62a670b1a6296e2a094528b71506524fd45284a2dc63a474a2d9499a8b5d9888f97f5390c5ca2a82a888d648f228a7d2949d5cc6726f3)))))
(br 81
(br 121
(k 7 12 0x23257cec85bd5313345799a5dccc4b466aee0e739075755e2be1efb0a13992e47e066695220ebd3166634cc57d8a2cc44bd7e62cd52d4a43cc66ba7d1ce1c733515524c545ae8b92ce0639d9a8b1ce878cf1cc9f9b90b2770f12f139f889b9c8fcfc8fc3c879056692e43ebb37b591f2273f0fb4b90f0fbf88199e4f90e4bc7ce723e7dc3eaec3)
(br 151
(k 8 12 0x23f3b4c45fbd4cd2266296655c9ec4ee6475132a77f5ce3e1cebb36e8623f3b1cf13ad86dd745ec0ca92ec63b34df330a11436f3992e66a065495b2836f2cf03334a9998f744d07252e321ebf262f52a22bd3b19ae9f436e0e2edce40ccd578bd8792d3d52b6b93523b3d4c6be1cc99b34a92eeb643cd7ab891cb5314a6bafb081adb414c60a5b4679b67da1633e2687d4440943699e9534f63a39c67a5c67c0c33ea294a8298aa45b77250aee8b09)
(br 161
(k 8 12 0x23acf39cdb19f0b11d679b62eccd738cf31e166f23e989032e5313d4cd37d04596de42e0666929548f72a48fc0e8244c9894a6dc8c7a97319ae9f419f33505526690b5ac6bd06063dd0f48ca2c645ec4eba8b176485ae42d136392344d1d73a1efb1415b60a4ad311b648dcf29b28e718e9f18e94a967a2fcc52cc85a5c94aa503246bba28e34a53d18b458ec249993f8ca029185db5cd3898f5246e727ec77d8a532ce70e7b79cc6bd74b398ecd1ce97878c726f0f0de9bb3e16c3)
(k 8 13 0x87a073f0973ddc62f531948a563d448590f17b3f5497666a075b18e9da56738c59b8cf2ed039f9ef452629d8e38f9ee5166e1ef191af1f9fd7422dee35d1348dce4650b40e7e574cd9bd4c618a55043176f093ed2e14b33166988e3dbc248fd04fb549292171944eba5d90f39d9a17f53262e32574517e43cde0757276908bb969234668a176cf18f3b4166a48c91a7c9d9bc2a66a8ca5a7d28a9aa3296a2eba42d3b2766f1722a521465ae466767a9f45ca0654a2e8214591cb48fa573526aa2c84a2c75f647454523b2d042e4a9a9a7654e833d13b5dd161307))))
(br 121
(br 160
(k 7 12 0x67abc2be06b333457966bd13626a8f57b2422e9d5da041857e4f9b6619273d55d514b2cc457527054885f6334509f8cd75053e95140ae48b9079a8af45e4249e0aa1062d75659893194843a0e8cb6c8117a93829074150b4666aa9)
(br 174
(k 8 14 0x1715a493d4491d1455d2fa28bf4bd7253d374bd3b54e0617e71ae434e467d96dafd143dee6afd4d378b8e32af372b753306b5aa6af95fb2d16273109fc4ca9c0e6217d48de569c895b2a7831b39913a9baa691a8cd4244a92f49eb1ab9372d6a7662266a5b889127493aa491aa6b9a8c648ca162fc99ac66e43c4dc5d0b2e25ec66a72d2326288c9665d98679529351355f97669a945d9e5ad548a54f48beb5722f69ea32b9b8899a9469ae5455887f26785466a329)
(br 97
(k 8 15 0x9d27a2e642244df7d13796a62c910b58d65a2ab624eb14c69e1768fa5ce7a98bf23ee7a8a9457e5a9493d2b74590aa22769d98a0439d4a2053a2753148cd49e8a2cb529588949bc244df8f3248123a94a9447ef2c889d9ecd6a223a99897c79bcc923e96a52a5b889d119a2de44ed456d98dfc8292126f635968a59ca2c9c9dc3c81a573fa88e74dc949452e529a8a6327a790bad9332ed032069fa5d3715f27a9dac94845d02b1166b94b9222ec8f95ee317681528579bca520457cd53a47c9da5c62aec8ca0b03167274fd5c8fa7e999a62756f6dc52adf5710b589733f34d2e20a96ac4b3668972e4a52cc8fa7e4e47c4bc5d7743)
(br 139
(k 7 11 0x284b12af692d299dc42eeb634ce3ab8bb226cda9c845fc64a1927bcae2b4ca438ebe57ea62d671921a9cf6db3127ea7a529b84dcc5215c569a9cb4b48d32af71948e39685da949f24d2d05da94bda9e36636538a94854c66a62469d3144e97ba1b689bd0c4e9536d57eca50d1d4b6e22944c5764b99abf2bc4f94a57af6424b4c92f42ed1da1abebf2bc4da56a1b4d6345)
(br 69
(k 8 14 0x10720f5f2865b531b297119f214c6bf4526a2f4cd2e4af9e8e3a2d5c20e8f2068a4e9c63165236c9ebdd0f5cd447ba1e4859e44d5f531292e6a21c6489729f2beae26c719ce83abea62a5712c531a2ccc96969508495a469ad3454b47aa8b295890f287451a729b891d4b5351647d107478fb8b1c65c93b1f1767bd0c9ea6ac513d42ee642f3e6c8bd82acea25144171b5121f6598d3c25e0e2ed3e4855e32e1efb)
(k 8 16 0x10524f3120ebb19e9310754a4e9f21e35a6250a6c498cf4d8cf2ed1e314a895505364b2cc55e6108f315525e97247cb9578e75d9bc9a8a92f4b9a8ae241571a29f4ab8c54c53e4dca14d94508fbe8cdc6acb5128b71308810f5949458ea6aa9252af1667f19a9d24e9aa5a2e452a3ea29121e636a243ecb3113d8e89d8c827dbcbb94dc481a6296a84de594912845c867a6e4e2e49d34ede294c9102cf28abd21d5266d444ce8a94dc4fb4f17617b0708759c3d1e2cc9aaa45ca26bb4f8cd2e449e0ebb4b93339d2724e296430728a2e64f1328a6688754a4e4bc3d5efb))))))
(br 131
(br 160
(k 7 12 0x14552921294afa8b095093564aec809222ec914e98a46592bf13e1c6a548992af1656d8c54389d5f8db9e87512ea56b448e446d89752cf65a51452cb46dcf64236d458c89f24ea582ae463a0a4f8bb324b94d83ee4e912355e184911c6af2ed4abd202406ba0d352c9c52afb099e9452fe0a51481c9e6aa9)
(br 154
(k 6 11 0xb12bc31d7633d265153e2c5361c6af2a4de5457d594c333067a855e31452d45527d13f58a422eed22ec62aa6a2fb0a95f89d2857638d5e33c5db35628b)
(br 150
(k 7 11 0x732a3730bba8991b4a047da5d5d2662677157cbda18a55967b9904752e5fb4d6232d5f3717634d722f55ee31ee6497a32536578b92bd421bca89f4fb2771752b1c5c9ce45c99ae54a266d32fc47b356249cb4aed7b45)
(k 8 16 0x1ad2afa1246a9885d6d5f55d53c8917d0df45f4a7d7c4b99b53908b92f49d17aa50db4157254d4a53d538ea8491a47222bca5334678bd7dc750558de45e52217aa52e49790c64425424ce0236d0558da4b191f3ee7e999634cf3253d331b67dcfed222f6f2a69733643712fa52a76a9a028290b2e4a53d505908b922c44d5ea7917058c884cf53f0c9849f7531167dae627ca92949b408fb4bae433d6222d7252b8e3b512e2a8933809273330129f71226a78b93e917518cd7499933b4aa250d330d35967b23117999432c64693de458d44ae8b199a5769828698cfa7a2eb10a7cf5a625ccfe16be1a73da1dc469da458d463a10e8ecf495152528f24adc6122ec5f90b48d769f1ce2ae8ba7a2eb110b8ba127da944d94a53ede1ad735daf6422bc52d443c97a5cc863345))))
(br 101
(br 161
(k 7 14 0x5d8912ed035ea7c4f9131ac899e57aa11ee44d9e1f53e51489a7c37b3d760d22e8fa9f36d7e474aea8b31505925055338d292a244e63455eaa4212afa3b1748c4ed218bbdd29212a8a8290c7d7e24449a7e976186121ea934c3cb1d7a39c4c521a2a04a7917c58f73eebe99b1c45e2625e167b9f72913e4ed2ee35da94849229e848a826122cc38c898d1656b3)
(br 151
(k 7 12 0x45c8f46b244b92ab3122578af2cd8a2457a9f20680a524263e4d4c923266a068957891598730e75d123035e931232c90e6890e64ba0576a52a2a0a629a87bc14a8c7499d765227b514c49ea6a7320499ca6a6545033de6e4c49dcfd337195f5b47ad3d3722f3d22eb4c044267a27b09c2adb51504426daaecc68aa918e1ccc717a2fa7901202c726f712bb315067a2bcbb2a5c642656a1)
(br 171
(k 8 14 0x40c4889181af47aaec27d8a64abc0c3174252220d0147d2e34cf21e447dc69161866bdc4bb8d5e2030338cc7232795e8574cc890af2909f8bb8c8fa2e7da0576a527aa98952948d9b8d994891a28a563acc45e829a93340c67cfd0919e81a987d45c89ccc5ebdc85cfc39e62bca0a8e9799ec265214184c7c29662a0c5cf771894d44b6abb31263419b91729e9bdc448e9e849f751252679191036d1c75f8bcc491d068aa910231c67cde9e2f452cdcb7b1e7a95843c4caf29454c25c6a1)
(k 8 13 0x19e1ee8d64abc819765798a4f57a9f25219f294768a51522516024d45f9cf451af531ef29a8844e8a9ede42be8b6d21e6b9cf511135e8fa66d766254d2b4a51948e82a919e498f74a8c94897a46acc808bf3de529b94571837bdc87c047331c25e2e1bdee25e3ee34888bb8c7bd1457d4d3764894dc461a3e84d44a2aa30115f214484667b710bf31dc631d773118f012de5d92f213c8c72627d8c78f91f90aed02a50e64c457cddc62047331c6d8bca0a5a90b8e9e2a53622f534de56254db33c40e26bd2169aa967aa1))))
(k 7 13 0x2033d25a2a8d682d445dd14416a294d746da0285a0a81d046397640d0ba786bc2d03a09bc81885b1dc640ce319e451846f5dc5c224db38d5e5990f2cc49abda638c58b5c9727d76fb1a634d0b23adb8c9135f8bf7a89129467aa4af719f44c60a54c33e837d1f68bb23691b6226a967d467a23f518e8d32ee8b09))))))))))
(br 186
(br 46
(br 141
(br 160
(k 7 13 0x2e52b0e33deaeb1abf31101439e69d865a037353ebf19122548a1a44b9a491f24f033ec5f8a52dd5240c5e62127528c35ea448128a9399aa98085a98649d8ea50e752b24811224d94aa90974095239d22b98cd944ed4a30ccd2f5224086911f8ca44815c9194045ba669dde553051312be9733522408c9308b92bf31d08a9bc87bcc58a30ca2a62a9206035512b5e448d264e20448973193ee6335)
(br 154
(k 7 11 0x2e489b0c618cda488ca9cc33eef25a45499e8ea4f79c8a4426d2262847d2244de54a1f6612869dde4c55cc84878d32be48b3c67dac5c923795a879ad6bcc646cad70f53861146810e340ae4911498f9b2a56191f2ddf7312624c4ea23ecd26cc367898ac779486be42e76b1)
(k 8 14 0x13b2771907ba9cc38ca0484dc4718bd29473c0895257a9256892e5795d88ce348925ec5233794bc8483ac46048952927548bcc9d338c897a96430117180a124bd3f22622513529792c5ea8488920572bb372958f553d799fe04738f5a3a9ea18b79fdbc62aa63d67e97a5e435522e45c5ce2e8f22ef319757e2eb7a78e72073b2e62fe4648c8f528812556f17a184094ab596f172bf3b9f9333dccdb0e63ebe66cbfacf8737a909a75fd095b66cbbe1c7bab75fc4c5d2fa2887d3c9b18654972291a13a9035890f6cad46469e9f8fb2474f4ff6a5cd941848d5899247d22f51652872319699d7e2f45b88fb296b8ad4afd3c879ef230b1af96a57f12b89015be9e5c67f171a6c696260d8b3baacc48090511fa1dc6124148914a5c9015aa463249cf73132f21ea1cee6349)))
(br 92
(br 91
(k 5 8 0x1fc21cd2a91523cd8618f0714f194168224e6647c51a5e83a1e1281)
(br 151
(k 7 12 0x5496cc93d48713e4bc8438e667d8892054e21d6a206827b13114903d890b43ed654490ec444a9c6f999354c5f624481a08911a6811b689848d35aa8c90a629a8c55a885c8444ea3354c5f64d5479988ea8f512c531a788ca443154e81232a9a0bcc529524d5091b65298424cc321448af18f1f488db1e6b51ce82c25024c49abed628f)
(br 161
(k 7 11 0x232f71ee53c9ca08bf539871f12e5997e69c3c9a91db8981409621539dc74b8a133d23e9996b19a88c52e679a0a933d49ac7c4baf64217b21267193073524305a0c1c99919d893d3de8224e12528bd54820ad48589ea599a912428eac4ea474b117618d2f21448f71d458a3e7ad7c5f9873b41502a3)
(k 8 13 0x898c2a0a422ec5f9a6615290b589d424e0a8991f858f738d0b47c7ba4e329126a25d1d3096247c53c652247c8fb0d3390a243091948919a08930c4a514e9198aa43dd2747c48c3d4e17e87a9c5fd04c21470f2331f6193518b195aa044ce6a0fe7a2f335c0933b8849cd51d05284a2449a12a907b29493448933a9847d8db9aa128ca46a23ec7dcd56214e3f51d0529e5aa129726a13f355a94f589d429f3517b457d88f53a6684a2447e6a0fd124ccd2a59089f18431e3e2ed1ea718a27c6dc8519a8ad4277519ea8b094088fa0a9a8d78ca44308613aa944d4d22f522a90c24654e4656a84a068307))))
(br 99
(k 8 16 0x504908e6a590b4b99a912027920290a2481192404f25a9170e634cce47a9c47d4ecd24ec924293af426c4fa3c7e1367311e613593b4bad52218447d9a911e4c9468bd15e629352ed27529932113552c045298a64d45122ecb540c1c6d87536485a24489e54a42c811e56a08985a44795e8a728c67abc22f3d4fd35909194d5278093ba888f364c9a0a944792e3c902b58388d324792056f57176266bd4d89b538610c29b276a72fc9097e4054e7b17a5fa3d4a26c97292809e4815a848966cd2d41d6764ce2e485126c844c84f2a509b908a5488f2bd6584651240b3448b2431abe9da949094a3caf54622ea5234815bd0c6695e2ed4a112a52bcb53d8c52d48f94e598916c9013c89144a945a922bd658bb29caf2cc6992e244976c9921fd12a509e27e4e4b8f240ad51e2246f122a70df410a54b99b095188d2056f2f)
(br 169
(br 64
(k 7 10 0x33ca72c4b509b5494e2fd6a7b16a42473a26c3a1a8c3154e518d73351d4255244cc3226e7232db5ab2c4b8b12d51e6590951cbc4b8f51871d5893519f195a8b523e8cb0d4619f354651d54bcc32e869791f3d509678c3424f5af91d1b27ad655516254cf5418b89fa12b52a48fd5d2f439274d48fc747ac65e6b7)
(br 113
(k 7 11 0x44c5ec7d171922d64224521a8909a0a022bd63071ee48e7e8f8a52be0e465095bd5c5c632186b52f64224f192de44d526117a44c86a24668258bcc1eb274fde647ccf3dd96505095b9474323a5891746602246424148e9eb333eea32f)
(br 71
(k 8 12 0x48473c8d1f4745fa0a47d9e48d7a4862e3dc8b9ef3fa193323e8ea4499c043092f21abb2c3dcd31ef3f49e86404c91e467ac6aeb717a46702b88b749e422a535808af2d50919f333eea21f72124f1d2bf35588b716ea932683071278e8c98c8a71f7819a91d4648c9449e97d4ce3261a88c9a089ea94c91792f9f6911e49397a899093d1179ec7562f3152526e22a453a129120a29e3261a895553cf517662a251990854a1cb316af58094f2a31d4d5632f)
(k 7 12 0x25c5a89790a8224602cb15212ab52f642a0962f31529089180a8248562a32423cadc6d94e4d8d7152f723b3f23e90c5c4695e2456a3255307232556422d6a32f1ce819ee42c792a4c99fd0d963dc53a132f16299a12a0c1c6b98684d0d4632c54a2e8d16226e42795b853cd5712b2a4a6b812c43d5798ea6a8cd442454e5e4b5418d93247aac52a176649ad372116a54d05e673))))
(br 113
(br 151
(k 7 10 0x2c4255027316a3dd5223e4e9108f549464c53f13232516025256234cb512333a8889ad4fb29c5d96f179885fa44c911998a4e9daa682a51764754e7d8bb2b2a98b8f549e82870bd488bd4496246552af)
(k 8 13 0x67cfc8cbdcbca16b1a431f2421533d4ed479995f1eaafd667f17099aa63e23ab524e8b1ef4f8993549e164cd1f27662987278c8a7aed2149c98a8f3309b16ea998a3b3f8bbcc8ea12515139991316b1d9f92393927204b123a8cd46762aaa4c24af4ed27a082bea280a82a915eb19ac1c30ccf9f84891aa5216b5122a98b9177b9314256318a9ad3e3e47c93c4c7ba4f192be25e331779890c4d274244f93549e7649d9eaf8389512b3f02d90f318ba9440bd4af0d38bc24549868494a57c9d6f5709dc9e328584852ec329cbf8b885b3c69a4240eae27ccf998a2cc67f1714a9dbdc61c7d960958ba0440502f51b23ca945aa6c90a3e93c256e4eca2a946496f098389b08184c7d4743))
(br 64
(k 8 14 0x36d331864d8f5505334f535abb2c7b853d7ccf4159614f5f33d0551d0c36ebe678b543a0a8bc1c7a8c39a861d463a2d632f31ea5396a2ee2e84cbc4d8cd5d8cf45d523d44bb6cc35a86299e31676b5122a9ab8c5192bb1ce84aa4498cf61ad68626ccd1275a60233ea2a0aa480ac47aa765e48f43ad60e504a72d45a9ec36d525aa3c4c55233d6acb978a7262bb18648e62b122644e6a49e32b50bb8e9278c93398aa5e630c89334a920e33d86b10632a4e64c50143ad5464c49093179de5b126a98984988cb4d9196b9ea84a3462a5479931465ea43c8ebcd074bd0e84ad4263176b90e84aa56f45)
(br 71
(br 162
(k 8 13 0x2a5411b2529231271754cc4988af8ca44226be4f68e9f8bbadc8498ac44f4f26c879504c23264233c99c5d222a602262611ee85a45e6cb1172ee428ea469a88bc8c54c2cfb5bd5c998612466214a91908a980899d448ba6b3114a5e56b212c5e6234c936493aa480ac56e44c85c3c98a46e73dd474308d6c90154884c850144867af5221e7214753558c1c295212c4b224421e268baa4d92c66242692244b1226a9808324c35117b2123ab1405132f)
(k 8 12 0x10f21f232629ecccbc96685cd44cce64b97721058cf63a4763216a85a466a56489cf5414d51990bcc5fa32a09494851999881c5e7a2466a242fb42c54c8c7da168bccd6f5724648d058c90f3d5354164242e3e26b1349c40d21a8c75e635d0b1e48eb24d921e85ac56e21f313d448e6313162bc8b15ac75474324e29f59546428ca922c54729e7dc8c5ba03179e8a517a91326824848742e6b072b2b59352c5219988fcc5212631d7d8914851930f351f71d5a85f97a91202a9326824c4abab3418b88912305474878cfa8cf6132f))
(k 8 14 0x404598cf5a9529105aa46a2226a9988a8ad4bd90931a093d4c562f30a75e867a456a40552123214d5630711d5892a2c5222d4b13c8c92c512a309b588b14a952404f2b717e6197a295924c4f215e9520cc56c91d22f315888bcc467c65520c659a943f87f8589767ad4bd0c209ea748b2467b6473922468a75a9e433cd789a3a8c8afaf264cc5414062ea965848c3cf72333f1223c9621cf1354cbcb39f695a26f322630e1e245012c5ce6b9ef43518589b28d162849015a9e465aa56e196b51227909f1e56a52b6443919a093549e02a923a5c51790ac60e73))))))))
(br 36
(br 160
(br 84
(k 8 14 0x4ad3342c9390b6bdccbe94a6b20447c6c26cc21ef1b528612056a1853b651ae4088fc9cd7a8acb5d0b732cc24892740aca1a449d1734a96fb3d16d938a9db4916b9275968a156cb16f1b0e45ba059b0103511f792e4c25e841cb75c9853a17e610a441468610fe30ae49132c1466aca40d4f122cd9e8bbb5d4fc88d720e8d98457a46f211e9d2d60219a510a54e9849119573351e632c9ecbc71bce322aebc89123592cb1aeb73ce2e55c52b8c5fae63e364a516a5288f1ee9d30919295221c6a52d5036534233e067dcd48ba035d5563731)
(br 64
(k 8 14 0x4d4671ed86f30bb798f71b09b5f97661a8c6c88cdf565235eab723e207635f63217ec7242bb0e38ba0ab723ea3a1851a964c576cb21238e0a3662eb7ab86cadc718a7b5e8abb12b90a0a84afc6594e47b1e0e29c7189ad1596bb196b714ec717671a3ebf979c12135520e8fde4938e79d91f61c64244a338d33b193a2ed0f318da949888c863269d5224f4d9127426ca754a84d46b245962e84a02262394d49a275011490923482cd0397aa12988a31ea47a963242cd92748ca123513a3d146849d4b2055c9d1fa8bd49392f0b5eb19233314252a0cb7ac04b29d482b5)
(br 100
(k 7 12 0x1070709a8f11646cc223c627527a938f31371b988f35f54557447a8b6516f2115f3530a74caa624f63290a543cd1b16f17426626d4824d43489a7ac64b9a6b7930a349e88591b912e6122bd5d28c4cedeaea96cb1e72f41d1b8c87bc651b41e6a3cd0945c73c6e6291)
(k 8 14 0x1794c54b40d5d2f4bc91b4d48298a9452ad4a4883a0a9ade44694b8dcc446d254a5a98421695529314d4ea2951a5920e618c346cc2232c34bd0746e4e33cbf30e963cd072631bae87b90b39a96aeb2c5f946465972f0f75597e11aa723d8f070a71c71f5f8e76388f618e33dc61dbd4b575971b5292f41c45e629a984839e64bcf341c5fc6ede73276849ea1ee8394b19a2a6b4b0bf23e3633de634d3583c9c49cf58ca6a98d756a2ba2ccc2351641d65e79d445a88dc049a1d1ea82a128d5e87b9338ba3ecb20247d17479472f3cc7391e39d46405971b66a4483a36328f330c83a16b70f6393085b916872467b16e41d1b479a42ee6a20c695260a65232989b4a21ce870de7b08b20e0e22e360fe859ee61479a54a3cd2120ee71ce39e36c30c21860e18636a517eb53a8c31074f9865a8ca51146559ce39d86752f522b9))))
(br 144
(br 147
(k 7 13 0x3ecbd3d48f8ab57891d157a266a2abcf528abd3d84cd5643abc1c6fb29e8abd3d51f072667a97a2e4f539cbd9784eb9cbd47e861f68ca872310ba2aa671dec3134531ce3b98c7c8d3c6da7eaeb709ea8e73ae6af55d3b648b16789d4eda647c3bd148fcd586112acdb489ab37928a55cf57af3)
(br 183
(br 57
(k 7 11 0xd74cc999f68f2dc39d331f685b0d462048d5bd0c4feaa54cc39ac6c5c94645863a95b28f8cf2e5ea224a51467d9c78727ba557c1c4d51a62831a2485a4426c8d448c45386b17719268b24a86f2351281528895eb2c53a2e6d97e5153b6592b619134ed9230c579649998779588412a291ab28911744923795e93330d72f3)
(k 8 13 0x2568b1f7332665eb2c73a667d8f73d4e72f56e1eea52f5974315e1aefb518a73ed1e65cbc4d813c9ac6518cba87554f535998db38d434ad334d5170717d28779aa93b30e6b1b2322b2bd324cb7d93f4d58620f59999598bbcc8fa168b8fb17a8fade864aca394f9fd54a1a7f453723ee3b3d1cf35838be9434fef355187358d8acaab333ed174265e29c9dccca2becc327e9ec5de632444af444837a2d02a565aec739727b85fa94a72bc9b4493517cc73ee9e26cf71564e9334d4e752a247baab1b3d87dd5d1b15e39d4a4ac8cf71565553583923aba374f5b90f4cc8fd0c48e7a296aa39e6b0726644cbca7c6d1e205192e48ca2ef71f68ba672317e0c6a5619722bd7a897982bd1ac92f451d3fbc9121128123e8a11681a88f7988810de9b373199ea959661))
(br 57
(k 8 14 0x4bd331ce539ef1b20e8f98e7ba8c1ea9b46adc5891f8d8af97a3c46417ef740a7f452aa9fc6d4acb11e45d1f3f9534ed5e45dee2de7ef320e53d1fa191f798c2bed1753e5e28c9ec1c8f9f6cb22ef3b194f2867996e47c5dee0cb52c5c47996fb102a730e7e2b6794c5554d637b71623dcdb5290f1aefb10b9994e4bdf647d87435188d0e752cbd6e4ed355544dadc2f6aa8f8d8648d352b645cb9c55972f58389531453af45386f10ea718e894088913647a9c622768ccf48fd453130a959626cca9534fef266d1730a947aa76b123eb90c25c93fbcaf5e7932b6aa879c7d2fa98f34bc80c1e668d8bd262610ca6f1ae47996fb1631717aa716ec39f92f4fd3b13fc5afa4bdc7511599fa7a9aa775b2fa8d8f53cd1b5cd7c3d6a2474cb9ea6b5314a5e93146d5727a5)
(br 210
(k 6 9 0x9527ac5083d65554f512bd146365562331719683b1cab409794c636a51eabe90771955a9a36b1069529352c4a51d512b9)
(br 201
(k 7 13 0x1134ccfb1b28fadc31cb9be913718e72f68a1b3455b8fb29d46246f547c1c9d8a79a88729eb72628f1eeab1b0b773a3e23ca55ea772f19211e895e88922e39e8aa9a04a2a629ac6d4acb107538b97da663d62e47d86f3)
(k 8 13 0x29ca1c247accc9a9434c6ab1b13a2551b5889d3c8a5246e747d02b720e6b8de2e54e41c289fe1235d8627d2f47df6a32169992355cf71eb334fe0e23ea31b2b7a18b94c63635c44abe5e8f28a628a2a257a204aaa24989177ba7f4525e9faaa98a6b1b52b2ca1a3e9d94742d4e4ec83d6543998a1c1d3f4bd1f7d898c7d8614acb2364e9ec5ea3e2ef320e51d0bb589f23c83a9e9e23f1b3cd8641d2f13d83d8c83a62aac6e124fc4667e97a7745189a2cc48397d798a55bcf4838c95ba3697d562e41ca9d0cbecbc83d8c47d6e6587f798a54d60e4065f5728b1b107799074790747d4665cfdf7b7))))))
(br 152
(br 141
(k 8 14 0x2fc65c3c5d9b2e709b5abdc4068a342fb53eaa3ed4923eadd3ebb2f2d6af98f43d5fb2979468bf5295f5dc67a463dd795296f65a1848f2232ee634ebf652cb5da78cf3ccb2b2c7aade7e23432f42a5aac5c7195fa1a927a9732a4c526eba22fa1626aa29f652275d2275514e7b799493d484936629535d5554645d491cef511b5d3435565cec349722054a4d9224fc9da7f1919f0f5391f40d1343d164649fe6d431376f6191f38df73510f9f87dc5d0fa197357e9e1b34b14f3f9a8afaaf3f2f2add0c439867dd2edb1d)
(br 121
(k 7 11 0x8b916f71ce8bccc8bc9c4cd278ca2613f332beaacfe2ee3061c65134e943528a54cd5248919719350a269ccae4998a3a87274be1e48c71cd63236626206c53d4739b257f62bca94af9af57eb7952be57f2a334a9c48a9bc8c5d8d962f45)
(k 8 13 0x206a723e87bec588912066a3663a33cea43d4ab50bb819f63d5c71711a5cc245150f7d88734d195a8d35161219e87c0c1d5725590163913a2b9c87bd47ba3ad9a1a8c3dce78c91f3ece78290539e1221ca3d147da0a52ae61e1ea49d0ee31a687bee2e53c8cad50928b17212fb979052ad490c7878e38bbd43dd458bb6686b727e3c9f6a492347d17ab923a19192fcf5978e73dd231ef191a71722e364fb9f93344d2f7be2d5644c751ee8110e790c214ec540a3440ad47b8f75a8a766a458e11e6485b1cc8b28d024ccf2a509b22d4a5a88b40aa44098a4cd9245d528d11915317528f7324ea46a45c644d2314a648913c9f71720a1ee69dbc4095246c0c0ad02bb11acd8bd5c57e6a919053257916b898bd0c878a58bcbe8acb)))
(br 128
(k 7 11 0x292d4e496a812246696a911ea4495227523511123352349153548a9168cb1972b49efa50c8dc9eca274bcaa457ac60b450f54e86527522334a28726554962335a13a8aea457a52519b2cf430d492083286590732e56f2a93484ea0444d24195520da4ec652740de410eb52750351a2840a7450d123c902b515e97ac6b241c61a5e31e0eb52a52335)
(br 168
(br 154
(k 8 13 0x52a044756244d0248840dbc5ad6483c124633e3a31d4aac9222be5e48c51245968915223e3fcfabaa389d5b94f97ae447cc9b79522bd1f5894f23ae747d022deaf39d1f48869a3ea54748fa0491a3e917996753d1f23a9165de48391fa791f2cf7723e47d231311fb7d3d4a56d2b20f135dcb79534f5c889e6c5123f6f8ee4423eb1528f321e8fdbd7249d2f186f332d23490a70676596e63a04b1528672c4ab94487dbc32aa5725bc8fcbcf30a952b2d233d)
(br 140
(k 8 15 0x34c5f91f0716a47cbc3990e3f87a12bcc6398a4ea3421c61916f31e69d5288723ceab909a2fde62dd3a4a8bf1b7734155d46aa44794f116a55b5454e945267735751ac92fa3a8653149d448e710f452559222432a54539168d549449d8d316a6b5cd055760e33c938e799b24a5b0de62665a9ac6390b3cd4ea796b5d4165e5754b21646aa485a3e7b86b1c8eab511ab7a96aeb25969109d6b936489ea31d4a32c31d9679aacb73085d98ea5274c9314de4bc4edf54531c13b8b558cba28f343ede639be9e32c671cc439fc9131c7aa74939eac92a4c55386baec959eab731c5b91aa917e9d3242368ac54589532cbe98af36188990ecb0be8f8a39d96c619dc3cd0fcaa3ab2bd56a81)
(br 142
(k 8 15 0x20471e3c6ce947da1c9385b21fb2590ea41d22b9081839433ec9d96f1e54c1e91a5bd290932d0e892a6639c620f53102c70c2e3d28959f75338d6f12b3eea6425c65b12219c78592128920e5bae50e64db44a8d940922167822457250d0f0cf308c714ed463a1f6d44bd4488b1163d92c8589d4915c8799f78f694f50b95297a611370944cf49ea864cc8fd0f2a5a87f1d495234a249c4265e2be0e79dbc87d2d22234c918664e54b540e449da7a49cb7ab8329f6891d48d799032de865bce30ea7b11a8f17633d52cb11ab711a186a523512f33093b50cb7a8a7190747ea7b1113a295fb78a571e5c5a9432a5965b8bb7997c829925ab1d024fd3d23e5bd474332c5fa1e89bcd2379)
(k 6 9 0x97a9423d4ab917d2f512595725120ecaafa4aeca911079594332cb7918812865bdbc28aee5f45091204ea4bc65a44bcb4281528bd204a5becf44fd334bd1224689b697b2a727bc87dd169305))))
(k 8 14 0x42e6693de450ef250c7996f2ba4ec44ef62a1840bcca32dc53de7a121e9f93f7995336687919e8c88b9d8cf6d224f792e5a1acc742bcb2b6ad210393a3e514818ec1c83a3f1bbc855d6f8792b8db34919078da969221f9d11b3ed6724f4f47e0f792d33dd092723f430fb66a3b1b06746e3b6914e93a9f49c8cd41b19ede483d663a1a7072f2256cd49e931b23e978e78de866a07333527bc8288ea2decb52ec4a98cb8eacb79372b2d76321d423ceab921626af4b490bc4a96133d2fb5513a9e927b28a5127b2e948d8495d4260b490ea53c61b354b4e95d1568b23aa79e91db2869abc6dc7c57a3ef32664fe3f4319e5b63f1b23e99a1ea59138db2ef22274b186cd2a6a9b492f23e8dc9cb78ab799974fa4cd72291))))))
(br 141
(br 160
(k 8 14 0x691428fb14a92fa52d73491c67395f0e6bf8b9f6206061224e9847d85a5c9a48154cc49589d244a99889d1ce93a4493b245faa54a31cbf6647b98f811ce912a57319091938912a4a7abfb5206630111740c8baa6622dcc38089d30c9124ec929eb91cea98c9794052b1225c8bf348b240cc457dee71a6680c654a29f19bed141a5722acbd0b28ca9469b35222fca5a4eb72e5022f527508612f4bca95530525641d72618b9af31f20f499391f32485ae430aa59a324a5122a90c3abac7033ee633521247f22808a1997730c7207b1b68f740ee6a1b8c38dee9b0e38ba0680afe6249c0ca94b514a66a4434aa447eca1ee512453a2758ab98c9012cab9a4d742636f40ccd3089d97250a421eea52f66261d089890254a94bd6c93b0e661c86f214b3130c5fb360355)
(br 154
(k 7 10 0x53987792ca30cfbbc8fba4866de43de2693a77229120e8f91347f424cd1dc8927a4883de499e46d2a120e7d8c38f88fde591b49273358164692b12268fa1eae8e32c49123e9d6189fad77311f39ade66943aec3d4e25ed947ce37dcc47b8fb27f5b1f6afe04e64c53327efb322c35d93b32265b0edf21)
(br 164
(k 5 8 0x181404b2a0abeb025957148c2487a5e50c87b14d39dcc44144edc482c052319)
(k 8 16 0x40943792be4ed81bcc74bcc2450ae2b4af301276276a512b5298a73c091d2f280a95772129e42d8648953153274ce021eea590c64aba5ec495fb88508695292f5edc5ea49d4f1cf4324656d67c3abe34c47dcc719a75fa78bf1865eb1e52a3ccb17eb7a18f32de7f17232af917a795f2f6cba1ceeca2f33f2beadd0cc39f74b10f9f96fa7831a3c6db2ca32de87651174d867e3c6c9c6a548cdba1943287175bdc63b3116214af2848a7e8499c04a7b657910236a0abe84998430a12790c2b6b4a8152880a952a5eaecb897abe9715e67e95e0473a16a3a9e6051353e7e4fe876f9086116ea794f918615c54f4fe2e26cd39da949d93b0c3895a8a114af6635519671a9e43e8648d5f2f7710f72feca75ebe1bee3431e62dd7e66cfe2e3ee5e34cc53cc3dd366998aa3136698bd62b2e764be335d))))
(br 151
(br 91
(k 7 12 0xd715ec92c45e96a610da5a9a4399568b8d343883364b934a942028ba9498af4b5348d932aa4284b13685145c9311f2c66a2fd4a8730a7449d1d43a1245c71a1d4a79282d68695286138cab8ea54a289d559418294549e2e2bf3313b4123a5493b176b85093b7d21e8ba951d7a8cb2971724f4f2635d5050e3d46d194c55c91d1ea5190ea52561281)
(br 101
(k 8 14 0x10f3d263192fc5497af513599a7e7b91d48e065cd9a466964249acad2309199c6454a628cc5ede07ecd52d5d0a58caa4c90daa12a29aa8281beaac8ba3a33ca71a7179f8a5475ee44d1d3d66690b8c5a952254a934848c2c488f2d30823c8c2a9528912a59216b6f08752aeca952d034512280a8a2136f9093d8e94f242fb9a909a486b86154ccd172d633531192428cad4bd1a65a97b5d14ecd52d2223243a94b53c90b27c8f21c4394e55ad4c5408d32133d41c52aec8793d98a6b5d52d42c7)
(br 81
(k 7 14 0x254908bb35945829024d5b3b127a9aa32908a48cd74508db40cbb3376226ab93d4cd14919ae9bc83a3e42c828db42ede7357503334df4123e1ccbb9096b878cd34e3aa70859cd03162cd1ae85aeca9d893148452ae839c8682fb0be94a7390a62204d38ea32b523a4f52347556474a5a28bb6392152450cf6a709)
(br 71
(k 8 17 0x4d42acd6409356c9455260bb11622f602908a4898b98cd74404b9a8951a48b95c5018ca426118e4f58a698d32ec6bc2e9e6f2324f54993a8a42c85c9c81c7c20ea593a9eb6a627ac6485c84c23346cb4cdf4128280a0a8585dc1d0142e4240cf58f869c0e3a42e1ea717a3190b08757c4ca0c9d5239cfe2bcbd69bec1c7312875914b45d88a129f31554c22948ecc5591535514931ae8e33ee831722e3d6422fcbd98863a9632204d92c63ab508783ab290951a2882db6822f4f5989053d69213c64ad2a4b42a1122a4d4462a3e8bd04b7cc67b09)
(k 8 15 0x2543f89139a467b96b6f0bbb7a7424317424a75d96a628b55fd14369624e92127487b7935cc89d4ccf751e8ab914e5093a504cd52f322849db7885dbccd2ed4ba2b1c5789f2757240d1743b8c829ea4879a24c52ae89d24cc2379214656a42d2149c90e1c71ccd5d539274151d485f6465218b89148450d1549849451225f992ab10640992c728a7aa928cae6827b12a2e50234c7f21ca8ccc859ee546665269ea728b173089d20495148d921e93c85195a848c66ba515211231919a50c16824648edbc44ede9d1055790ee30c52d50e1b59938d0621d2140ae4a892753a668b96aa0d14ce514879599aa3aa72328f8ab71ccc739a6fb20a8cd7498a43171a617271e5c9a514c62e5ceaad04f6f3)))))
(br 161
(br 101
(k 8 14 0x1230e73dc9e398d75dc849ac7c5496b1919ea790348e7e53d3fb78e745d034fefaab14233d522d4ab194723646196e739ee5f9ccab528a1545214c59213535474364e6316de28430a94c55dc8452a0a9a8d762cc498afa828d93263b510b75298a5ac0503450d3137032633f13e67cce2e53d3b7b91d8fb8c35d454257669a0642d1317ad7335ee45d2347d3522f1d9fd4c5f89b668ab5a89b5e8358eaa56c86dd3c368d2474b33acf4e35089f2164d8a745a94f229c53c5c45d4f3b2ac37a84c50e73162eafa7655ad502c7)
(br 81
(k 8 14 0x1034d97239cf7398cf48af47a942c91724853ab10625486f48994464499949548944588da4a8638730b465225920e30d3e39a467b8e7559033dcabcc89133450cc491a262463a8f23239a467bae473aaede364a124690a3b6f123996389122d410e6c327a95c26a647c83c75c67509b5da06328751875f16acf4151e4d57d1ce67d144fa3c61d4ce6245c62458e7921273a066c8a116ae7364c6274a21cf6f31d5338cea43c4e94448dce7b98c8591661a1275c18f5176d7162c3678d726ae7558c9162752960a47cab31c84953451865aa836f2cb5338e7681)
(br 91
(k 8 13 0xf711ed90c290a62116611b5626c8e764a749ea0a649621ee4d9ec7b9fc5ea0cc216adb18ef734a843d8ca24e84d05014c4d2a91ce35d426486954a543496a284b5a2919476a640450cc4a54e854d1553329451269d143533989312aa5425c64c4a12958e7926a35ccf416ca2e6ae263174050543c69c7509508c3414ab7388598eb9474a8c263e2a6a2b5cc3243091625e46d509515ac75b24644656b652337d1018c917988d390a9493a2e55c75ea81)
(br 121
(k 8 11 0x1562ed16314c340a7c8b9ce7b9fc4f6429a90f988d330cbd8ea9c276a62a4b5a29c6cf1ee4756a24d1f539864c5218b931a0afc7a935466de47483dbd5624c83a2c53a044e91640df46d92747d4e5fe65724651d20a8ed457122e3de6b310c3b7a4e1fc815dc868a3dc7f17aa733cbf7199c838bb938bb8b9ee274ab7397d51439d4ce3678bd18ab930d4e28af734c5ac3d7e7b11321e52a0b4514e82b8e625bc1d536698febb28ab3c9e42187219a899c0d1f3d459b9d498c8a12cc2d9666121e73a2e4995138f2e7dde4a8ad63a8f)
(k 8 14 0xcd24e9aa3aab1572d53355dbca0a421a741cc93532521b7ae499a32a0a6a8e8ab36d0b33ede4851dbeb1c45e328e9624eccf416a249e02b88e74157127f1733e434509b8e8c71fd7284b8c6684f94ebb2d4c5135bca32bfa28db2fea627c5da9cbf5c8a726a8eb3cbf5585da7ca733dc617a41a4481364c90f59099ab9639ec2f6824cd1f2472784923828529cc26c9e39dbc5bdea5caed27908b947ce78c841642b9335139a9212c45edc4b899f5124f59232bcd14509f653cd63a8f)))))
(br 121
(br 144
(k 8 14 0x2334527f55504a0cd421c91275ee21d5e226f732d162d48123cfe4fcc316a61de4fb20b4115e9fc5c8cccc9f6f0a171841d36a1478a526cc34095954531515354e8c34cd72bb1337192b4fe8a47cf75c92b27f5945ea622e9fb8c9fa77452324f48fcfe2f5323e30e7eb95d91722e95d7c95d44a0a6682a1e8badc45ebe2956ea89fc61c2ca2a0b1918735b7898cfd352c6accec3aa329ad07027317da88b538eae41c50adc7b23ca299c4e947362fb452273520f4119e5ed46de466b24c51359cabb8e2f27)
(br 140
(k 7 10 0x13b2b173354ecbcabaa48a2cac67987352933bc095d192aecf6e2910cb49e9ea59c62748baa445d7671a66a5a288fd3d33575733127695aba20491262a2a2e9e192b92444e922a99989123e815ad44618695a8b72d5020b49524e916482fca29d2047ba457221c40a7434a54652d55341)
(k 8 12 0x4cd2b49c334a193d045062e899130bd9395f50547999559fc5dc64150f44d7244c11eb113ad3a7ea98b91789d948995f5e5650a9afdc62ea5a2cc44e9b24cc8998499a9572266bc985523648fa7489aa66223f7914b8111fbc91f4f4c24cebb514c5225e489e444cd7249d1fbc889a967a2e7235121f314097913d93a3e49eb2b4e84b3a265be9e2a6bb9123f315085160f271729892755e9f1f28a3660723a0cd40b291206a251471cc448903513093d17271cc551149311513aac4952dea9a844c70226cd3b78b1668cf45e4e911ce8289183a264f62e3285fdbce354cea44d6a4aa06f31d)))
(br 171
(br 91
(k 7 12 0x1af1918f2126667cac84c7c67a0a5ec9c173330c3098f91910f1f0c3439565ec2e4ee310b6b8a14ce3e1423cc2450c0452c164efb20a959194164ee7059ccc99cae3222e0a33616f71b693a7a9a81e50e67dbd3a20b6f33469abe82c9c4ed2e8a4ac8ca3c6d99e81a9890a74a1205730f12769865c75ee32c9d8789f931a2a945db0c4ac242850e618a152c9dc628ea2cc443e6290cf493d05f717)
(br 101
(k 8 13 0x295995053d23e69a168cccd351229da2640cd315f338b87f8e90348d2b2469ae6465b789acf48ed449ea2e91d04a1beaac47d1d9e9ea5f8c98c9714d4a4a848c9b3512169da2e91d0557531524d491cc4a15586932d1439c5a93edeae91966a96245b228ac54d490b4d42244a12d4f2c7061b7abaa582d66223f31a0a0269549b224592232649526296b31484f2424d34d542e31866492a23f415a87b91cc90c295061238871cad63226287266ab284fe29cbb10eb5285a630d8a424b53143088b8ba955281)
(k 8 14 0x9523a815049d13a484f56451940ae4a0a9666b1c999339a921207354e935505335c889ccd8f6f26aa09195642866b6f4e9415c9355058f9919a5f98e48ee6232bb2fc7bae4c5819272d517426260feab4155f45da74514e2f49f21d5e4ed475cb8c22f21123194d53a34cbb3149d54d02415190d393a3250647354755614ee7282db18ad715ed35c9171732317333266d3638a710e4853eb9719ecaf9138e9219f88c9a723a08d32b319998a7c8c53cb9a0c651f4766a57c6b9f671aac9f15f639c70b141819354166671b3e4e8f135919094d63e5153595933908b58e8b1a7733277412d632a3)))
(br 101
(br 131
(k 7 13 0x16a810a58c87f9194f9aa3b8b123466676f06d1c8a114279528ca10142d4a9114aa1558f71b251aec53aac90a3ab50d95296aa91764a96aa11aec540d14489425492a4056a2d49132899a3ac4ae6aea448ea85564854b40c6bccc6ba26f72428fa3b3f40d4c9993544c9ad3d5e2934119f3384941465359d8a14ed3f4d63ae30f21178ca9499b34bd488911166745cc52d5025e48fa3b6316c40c8542c7)
(k 8 14 0x45c87c8c8b94b52633331224f4e65dc8450cd48ba9e4767e4d52345ede23b3348d174fefaab0cd489175485da3cab50891364590bf5498479528c333c4c62eab194722446d1228f2ac656486baa4a116ebc901b1a1690a945d99250a54919314854abea3ab522e9aafac540d149f9137b9235a5215742453e67ccc98cfe2e0337942d634863ee31363a87f42c8597a733352234c82e0489d747da268b9cc8ed2c90a7a3d2ed4224c9128498ad4f226ca12d4c540b1ca896f2ee4245e3a40e8233d1f99921284ab33e6a2fccf4248fc855122f339586bae28bc645f62e5ec848bc767f53))
(br 81
(k 6 11 0x48448a7a909218fde49dad49e855ac4a12466a515354fe42fb2768cd744ec9dc4d2b47e6a172918c8f590ccc5087348850d151d40a4309135918b93d53b8f9911ea3d6de3ef0273908d74ee3341)
(br 71
(k 8 12 0x43d190bd3eede5dc8431e131f0e35b8b14d9a68cc748b84ddbcb99cc89aee424663f3f216829498496f2de5caee4248469d3d452e3598cccc1c71d42e7a4767e103033d4afa2a9327266315019186b20681284a90d7094164e42cd3217811c685dbc85c9e422fcc926682ae6334117223f5f2accf1ce67891558b982d3c50a1f5d458d31a630e0c48aacacb3e665254517e3255e42d72611226f19e8ba08d32ec669213a90f43e0c91c1481a3f5f176ab7d8872bc67c7c9394a57c842e5a63fc754f35)
(br 91
(k 7 11 0x19221c43ac4c930a745889d162931c64ea1cc220c8734a845153a348caa91424853a26dc6639e4404c9558af4251d71a54458d25ca122d63a14adb2ece38f84ecd4426e72122f1d47d4229509475b24cdce2fb21475ea81)
(br 61
(k 7 11 0x2ad0112b49e0a546134524684d2421d3651da64f42dd164f1d1b25d927a292ba3a672127a2472758d45566662169122e819dc642e542196ba19ea126c4d94290984285566f22e662c49b2bcab31df652450a1f2b47c50c752153cd499a3e31e4e17e5095327808bd828cf31cd7515599a863dbc5797a7ac9e422bc55a045faa4c92768fae63341)
(k 8 14 0x25436a0418889c9d094fd223f96a50535466676f1021e63290899cd52128299c66de9d0819aa3290921a093f23f414cca0a4347b786bcd45fd0732b92429aa8224333267352273f27f41be9235053f4d48ca9f33b7b1c5aa12274b990a3228491c66ca2bf212768bc6495c254a31cbf3346d16265828d7284678a145d3c6b9a66399f3318a5cd045dbec99a9e6a2845c5433d4649dde63b451274889f4da122acbd1a4489d55e1932336c82cec45d1d72142fb45d0927657d050ee3)))))))))))))
(br 46
(br 196
(br 141
(br 170
(k 7 12 0x45c67ced65b8b232d42535302810a2c5ca2dc6f242e921ea7ddc6526866ab128e7aad2c68a7cec9d87da7b34f596891a4c0434d2236d02649a518b632ccc9548cf30eb530cfb297091c67a90e38e77173d9874251722e45cb7a51a6528e736d524da1c879ee67acc8fbd47db251e2d4c321f6b3ecb298b09518cf5ad4f252fb0cda7a9691aa7091c638e9e5967f1709b40c056f31)
(br 164
(k 6 10 0x3d42944dad4c2648878fa615ccc44649b808c319498924b9ce931a29352bf455f70228eb9515654771a912a694883a9c98bec98e758d9690b2172da2861b3ab2a8b8320ecf4ee6ab1)
(br 180
(k 5 7 0x3224b63247d355ca4439dea1d57224722b125a2e632812ca14aa7cee5b01)
(br 184
(k 6 9 0x30aa4912b78d286a9cb49d96220f3b9687bcecb996f3f2ae36e12c6d3e636521220e912c4f5616864a585a78db2be97b8c589c6b2b3c8bbde6345)
(k 8 13 0x1854a4087d54c04336869fa76b10a53360250d4f2c66a69ec8c649db23794889164466de5632d122276c8a5b7958cd4b99f6c09574b487b0cfb0b9e971e5bc5cb19c662c26861ce5191965d5c47d4645d97539d95f1b633cdb54992cb21e3eebea32beb79f9913dc3fd9c8b95367a3cc899ab395f33db67bade9f3119a8c8adea5192270a18425d6a66a045a94a91bc8c529eade74f50c33628f1f447e35658ca4462851ae63281c085e91354ca4b5ab78d3143dd0e184eaaa6522059e26ca98bde445ce331487b6c8bb373e19a932ece322ec522ecfc18e733e2643d1719f4f7bd966244d29252f522e7b90343c67a1e8ba3cb72d6a3b2cc490ab6a790f1ef1798de56345)))))
(br 91
(br 171
(k 7 12 0x3243caa451952b91724a95246d44364a5144f264c845a87ba2e8f2aae3548d325c6d5c931909311a625e1636ae6a2610a7a3ce354c043299e22e521172985895236021868f1eae315f452e62eb11ae80a322a485ae61249c9725430ae438db6a9438f543d09678949730f2b301466be4845899f0f26296a7aacaaae33dc969533d67aa2bee2e81)
(k 8 13 0x3090f38c51549933108d54c04328cd3251a4a9170ff0954a043c9921525107d5c986a249e0228b5f33ca2c5d623ed0927a9fa562a47dae4c6404a35f16a84b3c8e88f5a92a3ed728725b1740c1c4a5720b2793264217a5c90f36d52519888d14a5cd4426d6a5e90f45d5225c6d5ccc4c219aa9809454d43cc3c46c0467c2c4c4b99eaaa3668b175892143d192a70123e2c4f785a3280ca44c61e4f6035f28a405b2136952a5964863e7ac5c8b99acf40d0c3c9523eca9a88c99084685ad5552425733116a295735130898aa602294b52174f11afb0d9a2c5d62172a7145555ea43ad42e6522e52943abefb2a298c249092daac5d032f))
(br 131
(br 92
(k 7 12 0x293792d50914fb2a8a9ae048e91f9edc45493d23d4f27696852fb448a33e8a3a9c96a8a9abec4f9f4b514e9ec252229436d0e528d349a3c4d992739262254a7b30d44939517da9e26e2e42d3b9aac4b2969a28fb2d7225a56260d3b2872d4d4519f4a28d396bec499ce7aa6a96ad4ce8879e8bba2c26a281)
(k 8 13 0x57d6529e9fd6497a0a53e5b511b6539f640e2e296133d19e6da174916a2ed05a7cd4a1a6a9e85ea260211ac90fb648551854a62a26a214e57b246595e51af4859f684a94858fba4aaa9aad52228ccd22e53b144fad502c714a14a915a91d4d62607d3391f4f5790323b6325b4b25b3f55c9196b519d847a9cbcaa2b505eb3d1f4f93864de591565655544acf612e318e4b4615a9232f289526e2184d92267a98a6694a8910b38d7a5e56a91908c719eb53646398a8911e2fd2218512a9a88c52d45a9538106293573ceccfbc867aa5135140891a9e3362f790e38ba9e892174913d1675227b17bc8e329c5d9c71744c84a4a773558d145789b2358e244c92a4e62a50224248935589cc448fb5796ac714a84b8c538cf5aa04f6484b542546286ada1282d1549121a2c648ba3e2f6433d0a7c18cd82866a9cb567cd51f53))
(br 151
(k 8 13 0x242890c21f602a9122245524f653531315442366273308c91cd23451122944fb354b48b1c488a98bb8c538cf19e975a871cc552811ee719453d5278590f818f740f0e44d0b21681a9c8188d5da166fa7885bd51921f1321e43ef62a596a59778723285d3d6a12e5cb5c93b9c6b929699b70f20a21e064f61eaf7d887a028ea5b590919ea5b690e3588b198d14b88e398d562e474c298d14f5198d145797298853964c6cc4b9a8cf6128f1ee8192b87887bd6163dd031970f19a47deb0bc3854cf4589032921eb92a34510ee37d890e849ad4c831728096244d5540e1c87bed6a2a25128a9890b9ea444ae8a9ea0612a3)
(br 161
(k 8 15 0x109212c72135338c4d496d9632a4e0487a3284a3b712324694a6c83eaf430cc2a54485dd15922f426d653514e8914e5ecf5232115247d3d4252214a893241b4e6a599a91908a925ac911e63a248ed24c3511364687314ae3488916488f1cce31c651245533116a639c629ccd17671a95124f4b56c93d38d530119247cc55388ed4445ea645e8b31405520facf22ec319e7bb6d6a8119e639ae7b86789120633032071f196959a70f23f0b538b91ae65af22c43db9d2e33ce65159a2c6970f2a623e4255e8a43e7f1321f0b6184dbdc90b9c589025cc3d6a2e490a02c728a29d8f0f7d83ea4235e625117a5ca9647ce6818e354a44bc9815c8e798a0612a3)
(k 8 14 0x31d4927a2272931d12610c219f451f72954ce31455264cc41856a529b24f5923345114a6144c84a4a7a9a8cf45c67931c39067319a65a29132f5172268b9cc65a993f47cf71531771839a94bd3358e9108f2a6a53352223d124c43eca55338d53011465397626d8a66884912c8d45011b66490362cc55244c87b0c959319fa76db5aa048b90b96a7a2174f9a88fcb42466290cf5350a59ecfea6224969848599e8ba445452265a28bd242790ae1f602a93665223280a245790b5a90b5ea458e1135121245e6230ca72d6329116b2111354c05c61fd19234c53348b90b678871fdce33c7f6dad48089a32913424fa3159a6baa50357))))))
(br 91
(br 64
(k 8 14 0x26cd70be3dd26739ea2132920f014f879ca5014b946cd2d2aa861a2b241cdea84907202f523e3bc9d09438f34f8799cd463cc8ca02f5424418613e91732a1d2eb511647853c5d8625cb2c6dea25a4ae16f31467ac1c739eb1b4d9172ab214fdaeb113610e5b28a615a8699e6c335c545015aa1cfe518b10f4a898a614ba5494aa29882fa3c5e65a98917949f59a15983c9cbcaa298c750e22e98d153f49dae236aaa8b3184aa420ac71fd3e4d8732132951862a363d937171270925221d059a98afb4b8614a47da135122e8dcc552b9)
(br 88
(k 7 12 0xf387a0e3dd21257691a7598b8949eb2112f45d1b1491b45cc331aa8a92534f2528b2173315f17a28d7116cf1ae8dca66a8d1165791738d291864dc6d7647457cc447a378111e85aecc215e591ce578e4479852e22e3bb5caf54a5452831995866b936474a535e0e11f0f19a52c6df635d5914b4509b8dcc60255c49cc44dc844daab2911b98cb496d162e79)
(br 128
(k 6 10 0x2948d1550493e8b3456689b49c2ce0a1f95c5d98698a4ee311622e0a9490e8b9cd4a2944dcc44dc9d6a7921e9797e5d88b8a73ee5a49d159a2fd1b0ee95b3662595519385726683a3c839cdaea9)
(k 8 15 0x4dd435644bcb443862c50974d4632912618b454d52e6104bd156ad918ac90410c34564a342c96a7928a9520e5291a11d30a3495649292f4f325e9389e41d9a1cc92511262f52e612957217a476f21ee8b25e32475194692a6154d4430aa25e91a28b2f3dd4a554511366105b4dc87ace5238cc2a50a526cc2b52f4f2082aaa34956481e4650fe7d949b28f34aa8a6aaa87d3668a8d03b38e523dc792685232a5c4a4f234a4cb8909b2887594b8aca336aa7d236aac26523cd2f4dd4546509a89b241266a78938c8ee3365a23294893a5426ca19b6522f81a293319a7ba5f172cb05424b8c6eaa3dd2f25f19426a21268f15d1b4a984aa8439cc6da3cf223d2a5154851873498e34b8c426893b2a52511c6610f74b8c2a50f7348d31a4c228aa57331))))
(br 81
(br 132
(k 6 10 0x40c9523483a2443aa4a28735c820d54491b512324f3211368592126c8d399454745ec852e51552912522ec5cc843190f1d17329a8a0446eaa27f1b11373a1e6bd0ecb31)
(br 90
(k 6 9 0x28b314844d44dc75313aac43991d3a8619d64298ae425e46e03313e92aa909dcd467c660226c61936bb1cca99889b13673909e473a367984740c972a4fa12a7f2a463398d35c88eb64754050e81)
(br 97
(k 7 11 0x97217370bdc3a0b4517b5311e40d5c4892a58951514ca19a9122685ac51e294913991923f21123315c91940bcc33d3633da6205218598a485494b5318c8c0a62b92943eebe9d99eb19ac6c42d6224572408b91cf1b20a6b9cf1323f0b21efb4b8c73248ca4280a24b119e816690144d0b5d873c3cfb1ea95c2ce743)
(br 125
(k 7 11 0x26ac7277454a448cdc638e7a28bd9bd5c5e9ce2ce1ef3206314db34e1e44dce44d5e315056bcbca28b92c45ca065a314919a951173374d45ed1643071455d9a62e5ae4152344dce41d13638d787d0c8398e5145dd0dcf1b)
(br 69
(k 7 10 0x29440de44897b331961b71b538b120666cd0e3a19e6838bf8d891bc8cf41cf3998af3cc73c6ed7031023231b50e626b891bc90f44ca288f87d0c43e6289bcca2a3a899019d95598c6ed633cc52f666a9)
(br 153
(k 7 12 0x2e448952cf39c98a8681a0283a16b118a39d9a932f42457231471a0eb91736f398bd2e606244b92059a2e467cc5527d0b35482baa6ae35cf52771f26a8faaaadc4e5e40d0b2164dc4e863346d9cea98d92d0bb5cd6458bd49ac4d4516271cee0e530735e89f4c4912957244c474ea39d1a52d0d0719e5dc6d626c88f40cbb3c891123012ae39cf7a18e73de3679cc5526f)
(k 8 11 0x10b40c81a1e336172f28a488bd8090f588e798c6c819622e4f54088fec47d488b990864c6481c3e62f318a334a4ae63e334bb478b9484fb071625150566929415355c94920f515663a40dae566634319e1ce068590f0e7031357ac2e5e4645c53b8cc0c67c3d0ba191940d0b26f0f799311ea25ddc4899b631315c92240d9b3b0c657d52628fe731ce9b8ddac85a3e4dd1f40eae3dc8c9a70f23b1f23f0ba193b20448c6440a1e8ccb49ac7ca2a6b218388ccec48cdc48c7de628a9aa445ca050125226e5a26e6ab12529acc63779)))))))
(br 71
(br 131
(k 8 13 0x62a248d2543aad43086144ae4969053148bd6453c668a4b6d2aa8bb2d642812b2828fb8e949566322e4a52d66a60496a329ade426ad509c88d74251d466e215f194d6429115299935294f55a89153a2f0119aa292f8e9a542cd2a6caca02a9968bf1aecf9aac4579ea48e4e59d0fac89b0a596a4ea716293a2c8988a2d9ea44d0eb51b658bee3a3d4b59475a9f64be9f1d16b4519b55908bf2445f8c5318bf36ceb831635f1767da1c2d55258b3e6a31c5396b1d266af99f452d699d96320918eacb7125e8733e1351)
(br 141
(k 7 13 0x8cae49b2266caa45cda5551729a8b925d6a1e566324b32d537212b6ab8d9c08afaa52db88d9a48792e499a526caa45c8bf54d14d2a338d17f09b286115329aacc4988a59a8a29275c96aa726cb8a9632515652ca61364b8a25529126228ab528aa58c98a4694525f3154c0461898e95433f9a585917263a54d8a719f1d5551a28a36eab310bf98c75524a51d62898d7d2933e6ab1)
(br 151
(k 7 14 0x13f2de2252231563592264c54ea796a7da135121e81a1349212909193652245d63691f6424b140521be82058f84d45014870a546b2476d345206166978c9511730b13e5cc64c6203516945c94b193f9036995928aa7d45532d2d3050a7d7d5b226a7e46a257c404bbaf9e667e66b3351eac38b9c4c90bd66623f031af0ba7846b5c69a06af17a7a8cd44c3df62635f30f433162e4845ccd49acc56b55)
(br 121
(k 8 15 0x1ef1944d0b10e899442fd525c8a91eeb9188b928cc43c96a5cc8429eb2aaad290843c650b1f713a88a798a048fa164d5975247ae8c7be1d6a49d0f42d4e07f89d447bc669e26d1942e6643df69122e4c5366291da889bcb531af94985ac49a8a996a4e44cdb11954992465726122649e3281a8869ad4bd1b669ae642514a2a671948487a16296332d19e2fd4a54973354888bca52126eafa172d5896557c46517b2935adabf452068ba33531274cd5258ca4205366989354ae6637f0bb8ba6626d862c49b5a8a94c4619178eac4ca544b124e8cc8458cc54e4857a5452121f31698fb23f1d0fe87a2731485052b24cf2ebe8f2a4c6430d4a5ccd5236b1a64a67e93a5a5652d26b815c52224e91acb191eb2d21f1da88619b2b52a2bd126b9908b9292adb03454d4466a3659892926e8bc74a2cb481a5aa2cc56343)
(k 7 12 0x29c8e93f4b5498c8b59aa4499a469a91d4a4c2254a244d035115e2bce62cd2e5d99b2126a2a65296a7f011524cebe51ea228aa99a87924e33310918c88962864a9c48accaf3f8c53251a27da64a4912065f8ee246322444f9f5c73122698c0553570d95496a4d52d28a9ae048edc522314b52ce424747b8eb834a4bd226cfa88cd2a461a249b3d4e38090f425511c71d113466cac0d1487cb454cd66343)))))
(br 121
(br 64
(k 8 15 0xc529f35152268f76291319113549195cca52122690a52b11529496229cb1bccc471a8a19e44d1632226a924e6cad4b99a8a9ad65a3245397275365222d6423dd213832d588b198d646789f8385caa44fad6323eda198a52515530b22ed1248ef24ec69ad572a99c70727f130bf549275ac663a2fc83a1689aa45c8cf27e2627cb985ad66a2ec8391f85ac48f8d993a3aa9152858c38cad65b5126e4652954ea25444a6a254b365a17b8ea522d6338110744cfb8ea5234e3351a28a982da444a526964242d35113214a6a215f8ba26b12e48baa66355)
(br 88
(k 7 13 0x25769286a29c64cd73591f6a1d2495a7e1968a26d7271d442c8d64acca43ca18b28f9ccd0917526e2a89966e22473196a626c4d8e5a52a63642dc72d071d465a45c1cd0d0b2346191a44d468a2242bc8ab9aac842e68643ebe4deb2a490fa88a8cdca8d4ce3968b9b28bd9c7b526e71e64b9aa830af3a122e54d968b3113122cfb87a2626ed32caaad0c5faa4c58b853d1462d561729)
(br 168
(k 8 12 0x48a9c5e9129f12298aa45a9522d65a0975aa44891864db2498aa68a650d66199223531548c96c9312d4a5324d906b8ca62a99b853a9448b24d90c229e3298aa6a673119144b58cb3154ca4289124cc93d645a993214c46799252a0e85cb48c94b1d24e998bf8ea636548913087a2c653154b8c3e87322526548db24c4d8c34492f1d4a499a3aa2c64c217a7d1861e8af30a264224c97294a9989334853123f1d17e36cfa5a8d38e90398d9485cd522b9)
(k 8 12 0xa2ad4678423090baca5406d1853657a268aaaaf42bd122bd1a4ab2418669a5cfa15e8cd153528685b4a34e6b5544ae48e8d2c769218682c651dac8399c759968b546c5a9ccacae66a38d494b45ccd7225f42d4b98ed64a48cacccb6e2127beb1a465121f77d23519bcd1433ef25ccd45796a2e51d4b535bcd6642910e67181dca545188b34697a30cbd6c8a2a9495235922948de6465135bc9351cce3b2d15224a499d4d1b153cccb4719333638d94d94969c7593424ce53551739485722631246f244c679b25d9cc8db8ecaaad155224c94a5c99a944da8a696ca9aa44498a248aa57331))))
(br 131
(br 61
(k 7 11 0x57a248d2d49512e2ed12b90a71eab53c863a9d1217f454b439cd5530118e628c7649b2254654dc30d4c30b8d5217e8921c9331e36c9330a434725d735117a21c399344f9f4592556a13f0b5ca4436d52424f5192b9538b94d8b538c2a6762d6be5141462c5d3e812864ed37a4917a29171371b19f3738c8bae65a5455515e5ed164214e7533c5ad7c67cee6ab1)
(k 8 14 0x9a95e891ce64a544d9b226a45a95125153554c044d9522a4d38ea12908a4c756516a90d16321cc43ad4a99aa442fd3e538db5a91d4d44fd15912330154a046687338d4a24428b151223ab5409b254d924b51d23247677452273554d445e92245d6223443a452119e8bac4e619eb519e6c912808629773b21ea2a923ab1408a734c5f8d358994659b6730db548a75a962819b8bd17b010a55a94554a445155253a045a49b96a425266ab18d93b334730e69f0c280891a8a944f9929b1f6af63869a4e911531321c2f67689a4e9b193091215e962af71825e8a891b64397a36d1949a444f92627ca524ee638c3ee844993d1fa392f510935385b4fa041274347d4e999458bac57267))
(br 141
(k 8 14 0x8d25444a6c57d19529b22528ca951254c04468c54056a4d90154a0430d9a26c4da6a8ca5d6a234bd599494054a40552911922f43aa5c955a93534d195291f26af7598f7244813253636d091b771253550d74554cc4a291a4992e3252a225360c71654a5a9e4234952f54e4da2436e8a96aa60226c592344dad4bd364a194a4db248e93b12529426ca2537926b81a2991aaaa44b8ea54ae66220c7b92ab32e44992a33d2eb519e5ca6c449315aa667da12a948844a9cc0a024a50198aa453a6d0244d17186a7136f722648936cf18626d6a45a2e7da5d627b)
(br 151
(k 7 12 0x52b1c7f2bcd3262a89844994a579cc4a8c94f90b4c54abb0b34c66e3286916a911e4e62f58e18ab540a5c468af4490231cbf48b34989172bdc69b8cd22ea52bea7031124ac8ea2591466a24d499ca4e3808d2d553551662a9)
(br 161
(k 7 12 0xac9d454a24d910b639c7910d98edc4488be923455e891599453656b211522ccd924458d4a8963891364a93991771c0433d5339885a947baf58e3ddc629c949eebd122a544896cdce36492d33db24652d47553511b2594b2aa35320b453987baa4d99486068b173ddc73113e4244ab154e22f455559121684d450122f315484bb0c89b3d6a81)
(k 8 14 0x514399c71908954cd496e4447e5a4fd498edc4bd9a6858798cad246462a5ccdac864a26aa9ac844d9226c952a992d638bb2248995b2ce76a99491771c0469a6a47d19a987923e6c9ce6e294bd32467a3ea971933364aa91399aa6533114e649b2324ca2271f3ddc63dce3a987325ccd224d963861166a936653510c5538c55d83fa5d6a1a74564489c04afa0294cc44c5c6a9a535154a045a8a9488a2cc46992f2117948aa2659b8989e434d4f126624cea2a93665227c793648c92e91638af0c727dbc3262e8fa5c8ba02bb22f032021247bca49fd1662a97190311a9f14e4d47f4652eb50bf8999a33d226b92984aa50357))))))))))
(br 128
(br 141
(k 7 10 0x2767a93f66d9440b2a4ed9b5d13b669477ad54275125892349152618a97a858db47d3d53633cc317eb12a451af52253cb12a436d235d05b550519d52229d6349075256f36566cb45aeda6c440aa491a46ca162811b696aa496a46ab31)
(k 8 14 0x5588a5e91aa90aa5499a892625a89f2359a811c65e93f54d9a9116a335222f47a90246ca55338d535709f4498f2f4b54892d22731548c32748d18e4b57a911865aa245393a6696a8121e8faa4619ead951d0c448af4f8af2a696a7a9aaa4cd488bb2327aad4a192785a9c2f67aaac5c5e99afb4790342c66e1c6299afb25ab551cbc4587d48952255024f6fa1b77d4e89f2058e2d45e9f5c633481224a916ac7226e316a53953536589d207170fb5d2762466ab524e7a99aa73d89d2d5464654905ec9d162f62e49d4f3d1766289149d6b3519e5e923558bd7198f2d47c1c7aa623d52a4d51a6c8bd1149d1ee0b65a9504d3d66a8d548f726a93c1c93921619277a9214b59b431eb2f24e49dea43dae3dd214f52d66d5d02b7))
(br 152
(br 141
(k 8 14 0x19d664ceb731d0f7a5a872d1622d5ee718e73dc65b8c91e2c87e84c6b16b639c8bbdc96b8edb4512a47d3a3dccd275921f5725482dd2aa930843936a5274c51b662a5b910f75494acd0a733cf634ca5478e7136f75b91f3dd4695408e74fca7e348bcb443dce969eb4558887d3c8b90345d9e71d1467a9f8d425236513a2dd0f4d58d1eea5a1f454b56240d0f5c8f748d24469925491722e8d22e95588b112a46aa4c22ecb52a44a9844d17e719eeb131ad2a5b65186596c664b4ac54096511b1f38d2355)
(br 101
(k 7 12 0x4aad5211a67b8a2d3cfb425762948d6691714e4d2558a252a528c7ba556a812a6a294a46b241f426a34c25bd4519f0344c87a8b1740aa4818759e88123aa967887d3cb545dee10239d4cc78f8a50eab52a5c691)
(k 8 14 0xc3b1a8488da2ee4d093a58e7489a3e43dce3ee067ad445a9038e90fce9eb5921f490b187881d5e2f550d72ecd37d8c55a9032076d848cd4b4879f6e721e5aa130321ef5a1a8c49e0a2df2b11f3169e5ac8ca4d2cfb87965294c91e4919ce818485c9eae31c69ebee2e45c84abce728a82d449ad647dd547dd265e2ad0524f0943c679526493d58bd52da1adc8f9ce43d9e40ca8e44a3dec5897240ccd48d948ca1e7323e9f619271871343df62b3272a68e88cd4e3f0327aa2a530f538c313fa9c7c38f1b052a640d2d636cb191525c9354fd49a2c3e9e4b49fdb4ca8811eb7946d144f464b8e5a7ad64948cd4e89d5c89d3c8b72747d5489d34ccd48d9440aca55d3f46d562ef3)))
(br 168
(br 164
(k 7 11 0xb525a5ebd44a88f20a9eb2c83a7af352984839073ce6a4d44a4d67a17f0713b3d30ae48790f36cf52e54521e2d60ea5968f52de7aa8b079a8c382ac44a88f146b92d4ea47c61c2d4a5e861c0c67c3e3a5bcc70c733d1e51cbcf332e6a3ce0a91)
(br 92
(k 7 14 0x50d46147433d85dcbd1e1fc7dc89eb1d24e3aa3b3d22656d1359f3a7aa7a1f4aaa7aa329e7aa3e5e18b914f555798875bcd428cea0b7073ecb46ba5e22c89838a724f5708f7d94f2f9aac43aa7a21d3d3d91d4b4b11099e9632f4793d1871d7992d475095b98442e5a8e8d34248193d84a3e5e29e639d565514424eb3d1931d0fb6b98f358388fcd5e691)
(br 68
(k 8 15 0x2d485a04216c35298b2125ab12445a885d3c63a9cb53ed1f2f0bf3145db3e8a33dc60c69da958e13a6297e2bd8e7daba8b1ce2ae5ab51b663a9cf6176fb29c8ead54619f2747c9aa8b214146296b1d19e63cb51f070874f63a474fa7a8c322ca910f9aa5a8ead42d63ac5408a7116bb31428af64241487cb463cf471c7496a3a7d0a95e8bb42d4a46d14c242c549a685a948eaf522cb0d32466a4147dc868a184812463a2074347e5a0c348cd5654b46290248c772244d4359c9aa5b7926a96e45ea51487cb70a1ee87ca455cd471cb6aa274c52f45e8bd45d3ca1ad647d0ba7a9c23d7a62bee7af3)
(br 188
(k 8 15 0x553d66a286ab38e5a3d4a59e849d1b07a2ac4839074f52d475921f483a5b450faa2c7552612123e96e3391e4b53b25a4f677af3d8e323f2d4754e28c9db1c9ea06e354f064748ecb5a62ba53a948d2d490b0648d3b69dad96247454f469b071d28ac19a72da192114b1d242968b58e9ec939c6a2aa78309ed165a364c58eb4de624693d14b7a4f3d24ea2ade63c7483cb6ae8127a96a3a48ca9c7c90a3b4327b57658e331d21243452433d14f679965a8af2d58f350ab6494a2a56b1d838fb2468fcb48fa433d11f5494a4e96b3527a71c75e691)
(k 8 13 0x12d675554f54a4d48d7aac4a28b166e9e5170e32d1d13b45b991dbe935514a2e75ea10f3654a46d170a51535aa8bb2fcc72c4952129d3167a8123a20ea59692dc292d475ea21f2daa8a52f67a9109520e96d6483a956249d554853d1af351172d22696d6443d039aa5b9518e4692a5ac75024d53d2045aa0e38d9642de6a526a8d04a9eaf52212a9eb240853d64c84294b53a97a4b496cbd4617e5a9d48d8384b51f6f31c9ad4c84b8d9621675324bd2ac3266a9ea7493a5a9ed4ce379a442391)))))
(br 144
(br 158
(k 8 16 0x2faab2fa5ed1491b1c6297ae32a65e95715789a476f38c5297b53bc9532968a2c452af6fa206d28f1a633d17458a58489f2bdf651d5338d4e7b1765b59227d7a17b0742c64c5d1636cb332457aecbd7d92742c7ac5c69bec2fd4a5897b7953bcc1cd4e26b0721687d0df619b4384a8cbe97a5892a0b2812549697a7952852cb4d904ede502f52f6862f2a713b172b6fb7997b1b3910cd3150379466aeb70bb135191e54a0fb40de52a2de66de52220ea72defb2f2969eacd314244dea38fb52af512cb)
(k 8 13 0x274b11868923e91047e0e65d3edf9d2dea7af229512d914341d3a58861c7d4af528655d532774fb790b294bcaf4c9a58a9c7c63aa70b66cb4a7a869d89f9237913f5598e52dc6898e810a2479a460a1977907dd0ef2d924e1cf07b7e744e94a58bd66a29e41ce76f1c74b3365b590454d562488634ea4ea444ea063213b354b7236913a42cc3bdeda1b2a51228dc28951e47a94e8bac491e08308f540a7446b1632227071eb4309d83a374f0fb20ea53088d58b6441ca7b9cb7cb54a41cfb1ae7ac653a3ec65d3d9a3ec7dc758a8119e53d625284d0c27d5e90720f0b66a46f228caf186579eab10f741d9617e83abc45976cb26897a0ebb6ca5aa5176246b218448dbcbb37979a38a7db47dde54abd20ece9b25eb143ed3b3b8bb17e61a95963ed5e968b17ab351345))
(br 72
(br 200
(k 8 16 0x1651ae4e82a1d5ea564f5b2cd51d102274b9286c717b5717b3fd8cf4a1a5e49d65a4883a75652cb6923ea196d8d89d42ccf79de485acb599a91f45c97a9c658cb49d4e7dcd49794679c167b5d12bb28a79e9598297955454e4f492b265e74899ea93d966a4fc93d2452ab243eca8929243ef33d8ee9430dad4a8ca528c70ab6694a8126a3dac49a47c83c2c7ac6c9ada483d6450e168f88fb1f4e47f1645dc62cf6d28f5d8dde4b792f3cca3c1eb3b52f238d1ba4e84ea28c5134a5a99a29e45e9779b68f341eb223779686ba7519642cea50d5642ce379a942784f3a94abd4490b24e52e37071c75929e8eda457a0e4094b5e88f32ca318f07528a341d7319b285aedea18cd798bd38d97790b93a8c7528cdb28d75ed7449dc61d4a52f716a9ec67b2d19e0b25c9472f13a5297b07216bcb2e7b09)
(k 6 9 0x3d441e7b5913d8390fa19458dde4a1a0e41e1647d0b8dd2441d1247cb7a8b071f71bbc883c6c8f9078d9d4bda4e846c53da4c14b4907bc91f19b1ba48cd3ec67ad4a4cbc61907a4c6f4335))
(br 208
(k 6 10 0x52449ef24f693451867da3ea4ad23ee5e4f559ab893e956916aa7d160f351919e8898386199b91b494b5bc8bb8c9ed14a7c6ef240c268b545186a50ea3cb36932d)
(k 8 14 0x14916a8da86a4889cbd43c28e714fbe97b0b25e5bc5deb4528aa4d74a494a25283de495d268b0516e22f457a8f3668fb5285ba2f452960b3d28a514e3ac854e7a7ad65124bc3ad657253ca2945798fb574cdabcf487a066690baed0ef216a61c2d0f1e630c61c9c61859078de4c93ab27ae9461959ca8c3228d352c0c94d748f94acda4cb4225ea2ca899e92d32e7ac6c48e8a96c1ef241d0519e30e0666cb438d4a6691b43deba5a4cd4336ca574cdaa965d28f5295692d3059e8d756497f556507359636f52aeaab3a4a6ca21fb1a4e947aad229f2facd766a35ccd59438e9eaa891c1e862054341eae30ccd7991f2cb4f8dde42c9ea6694f5cda422e87d3c66d55e628d55979172e4e383d6483a7ac2b4a54e0666aba3d4a5206cd3c8953d4a56cd265b91))))))))))))),
    (br 141
(k 7 10 0x1433353b2729d99f4f09b66a7747286a7a7737226d328216e53ce42de735513b5394f2ad6f41938a716e53afc4996728556c79fbac6193229cbd2d2ad275224e542db10e58863d3c4ccfd5614f3f2474f5b89cb0c55a2c55a66261124caf4a196ea16d94319b4f0a59cd54508a52453341272a1d362ed7)
(br 159
(k 7 11 0x11917ad3276bb0a1559395666e53cd7b7ac2db099559622ac55d74996b9592aea12b35d2874f4cc5ea65b71322649dae0915ec4cd7335b64cc9f22669d4d8f072ba9895d5d83ec9d31559b699b9ca99338996f2c24654ebf1361bd6ec79592929ec716799afe4611e5b8fb4f153378fb410ad6389f5ea642cd412c4a7a875351d3b559415ba9e4eeb)
(br 153
(br 115
(k 7 13 0x2fc50accb10546b29d2dab15f8a16395f49d76eb1f4558348fa894e86924f4f4c8a4e556d4c562c318e838d12a2ae957a5b0e26286c34c62e52cab2ec68ace4eaf14630d3a2fd4f2276f558d124e49d51baa9ac39b9194ad1747c9c939ac94fa8ada9ac9d8e1969aab2226a3274c6a6a51d65591f598eb29ead24e9d2c57e4656711a4923293a2c69d4f93d458691)
(k 8 14 0x2632318ea7a27371865e96e4c54e4788cd6457e9a9ca6b130c33ca73310b75dced3e204892c4915fc5c8b99b30cb12fc8fb1c559479389d8f98e9f89b4c06b57ced7a2bcb166858aada62bc9d54c57a82a993eab65827557271365bb3465d3d8f07282589952ce509dd6e9d88caaea62fd3b1224a54e63b0c4e98e5e8a7529629f17e11ea72fcb620ebf27d3a59aaca0ab29495931f922b75f4ec86264a13b956b79395310d5f9295bc9c2856e55b1e8eeb0aca2456a449913946a82a18b898943acc5c5d97e4fc4e6edb))
(br 156
(br 80
(k 7 9 0xa0aeccf22693b1c719d64ecebd49f43ae562875d918c72261a58ee718eeb93d6455ad62ae2e41e6e45e5641c63aae4ecd0ab48dd62f4669e4fe38eae0ab75c9c939369acad2363a949386baecaf55c2f5274d96ec78b92b49e9e4ad4f31)
(k 8 13 0x9b8e3388c27d0ea23cc21ed755553524ea8aeaaaa6a5913b48eaaba9876aa51ce528c32c8d338a74a78c3568b35553a49c93927d4aac59a741af52ad349270e761a7471a6e94af4fa49c958cb39e4eab27695adc618e741e4e9d1c6538d33eaf4578a21ac8239cd2adac8c308f21a4da9e4eeb22665c1c8ca2ed723293a56e752a6449d5a4e87193724a524df52bd1869d3e8579765fa743eaf41a675a64d65ac28b237da191eadac87590eab1868f177374a493c3465a754a891ce22dd641cfeb483ad866ba644597667875c9d866911a30c8f3488f3c9570244c6baaf170a1a9dd72766889d348b94f651130369a55ecbcd1d64decaaa9166255c8b9a46b9e4618cf3c913b126e2cd054ab1))
(k 8 15 0x3ae869da3e38cb6cee2f350f28fcc436e2e83cdc7593238d599893718eeba4cac4deaaa8c8c9da462f495b9c91b1dd74b0c79aaa233cb1a3861abe861573b2c2a9d0c2ee6ea18aba38d913e999ac4dae32c899a69b2a2a0aec28463a46b232d1222691b1d32ab8392331c4fca4538734fa9453ca794932b126a4d54e54535ae84cd84c7a092350e9eb71421bd3218e5bd3c63a7c8f2fcb62848f5994f10abf4e859a9c8b17f4143aac2c506ba8bf1329f53c266a28f5383fa658e13e47a656ec37595754494aa6a8cd414a9922d8eabd1d31186988ad15b532ce8e53d53a0bac59a6254cd91435923e99a0cac689314ad56265665d9294c52b619d63aca0dec5d956c765d2ca0922acafab69294c461acb41c689bafb59d284ed06ba53c2875eadd7553a8d0dcf27))))),
    (br 156
(br 76
(br 82
(k 8 13 0x8f11ba791eab2b45dd418b91793abc8b8d74d923a8857c5e6a23d132468bb5caba5689a2e2bdcf458c923504eb35c898e699b9e4ec706f659ae4648b93593b2c8bb5e824adceb71ce28c6b9ce7f2ae8f0eb91abe6e364739fc6cd3c6ca3c479237d9ceaf8b88bb6445b9c8bd3c6c95373a3c3f91748d2a73abe4ec30525192e2c81bd8e4b9fcd21c6519fca20c82b912569fc29d1b3f8d444974c2548e72a671a6f170eb61c8c6b8ebaf91f1bcc818587170a2428c31310a0d4c31bb08d744c93c6e52bd)
(br 172
(k 8 12 0x26b170fe44d5f2707f939662bd964fc6bc4d173dd8eab08d1fc724981f55f2763b9c75a2a918af8badc3dcdb578ab639661a657c5d236186d9af175ba74868d749d5612355a6d350eb26d5727638af15ecb35d6ea1034abe2e938c369857c5d27658349fce329d6723cb3638c750ab448d37a192949eaa6b94238c45dc6739af133e88f2b46ba4f7d1946388f38d5e5980471a6e5995a1ac6391e7f38d5e1104a226c724a84d2bd)
(br 162
(k 6 9 0xe311edb232e735cb5a6b2709b73899abe2e227474d64ecb22632dae44cb193b4c738d78d873c9d2b868cb30c58b5e2eb71868991b39e4e2dc8babc55c9d3a1cefb23cb35695f2dd3549d42c7)
(br 62
(k 8 12 0x7f31c93b9c24d3ac31ce6b95246d2345db250adc31dae16f27758eb1d7277b92745dce4dd1771af4919ce46d175b86baa2b74d44d56e511c53a16ecb548eb39c758e7659aeb75091b0d791bdce345ce71c62bcfe5183246d0a464da510af36952711d64b946a15eea43ad8e1bdce31caf0eb639a7271ced75b891a2648e4f792329492757efabaa6b6b1af17127ba9139aaab4f5e88da2eb728c7383228c4abd0af8b9c673a758781)
(k 7 12 0x34c73875dce4e6bb0c6b89f39e4e35d3a44d5ac704f986fb2cee6365ae3acdecb07f1aeab39d9609d4d4822bd2750aad8e49ce735d8611e3511ead08aa10c72295f4d5193688f1c4bb7d0d6479946ba37295e844d5e53ce7568d322f352ab2755b1c899ce0feaf55b2c938e74e8c7568d758b0c31dc5918c76d83991e5558e4531251e6a8c9b44f976fa31d6548d1b948e312eb132af70269)))))
(br 88
(k 8 13 0x34c699fd5f14924cd235e8a52afc3dcdea3b3ca297a8f0ee35c699ae792a4aa11efb4ec8b9dc46dee8ba4d9a39c6b9e4a90c393a468b8e4254711c8d73cec48d8d739cb254d054a48c3de9b0d186e31d6719cf379889dc851b1656bc5e8ab7242898a18d8c3918d71aea526f45d887bd16ba3ee82a314298861dccbd1366f348c33347224e9ab0269117b28f7a6b341c8d2a50d38b91a33c7239e6b45d89272771b00e7393b37ae65ec5c61c8ef21b4699ce1b59e6919a392248a33473a368a9a682ad)
(br 80
(br 86
(k 7 12 0x51446a62668afa2c5c7396e46ebe9ae846399b892ca5299a23742510ab63855d14638c757cc44ba9467952cd8b8a910ec733c93b34bda78e731e666918e23516294e72de6624f13a78cd26d2714b352dc8d8b8ab0b745eca39e9a85234668e43f9a48922d6429e34a94af4ee2e3ee4e36e3741)
(br 81
(k 5 7 0xcd282b716e5059e750f7679567389b5ba34a0a7698a26bd)
(br 91
(k 8 12 0x4fd4f4ec8db5c7388dc4ef45d74238d0d31f13312667391746d1aa514f8da2edcd14235813e96598a8a5294522e794d4a28e772075de9f4a521b31c48845148aae8af35c6b8e46bb64fa2428bcc4a521aa79c638cee7dc49448b8bd998c77d8af0fe439ae852ca7510a439ae792284fa66f73ece735cfa3ecc4945b2c5c4f9d723aed648b95b237654d7521af171ae9dc6d4a24e6bc5eb21c69dc5cafc6e8b41)
(k 8 16 0x22f5f21a91c9d3526a49e5631e47890ab5799e18f3514f55c9f4249c63c5ca724e89d3f12392669588b99eaf2f4b32ae864cd2b1c723af8e745d521571322ed70f755abc2a8f2a59a8bd48c73cd426d8e55a8a86a964e6924e918af899274d74250cbb2cc63af4d25122627c6dabe2e49d4e2ac894f5f63dce79992715693abcbda788babcb339c4ce6a3ee4eab18e93af48a2ac8929f2b15673a6c5599ee33e855a8e53e6b271cf2b48ebb590af8ba4e2bd45436574118e49c37acca7678afa4ebb52865d0c31d0a4799727558bdea581294679ec6ba3d7b1b))))
(br 84
(k 8 14 0x2148d11457954678eb5e8b728f027d13b5b8cb2291b46d142dcaf228cb46b3432e4e214b78ba361971749d1b2f76245ccf236bd3ea942dd1a7387b9ceebd48ad5d66219e5b95a452368a19e8d6691b3ec659f54a2fb173ec5956e519f446d1acd1175799f45dc8e48d97d55e4e44d2715e8d2925d16e519755559d04e0475812114e3a93e917434919568682662024710859a39c3664efb23693d3d4b891137384ea943dee63dcdeab266bd8b8f7678af1333dee61daaccf2f64e49c6da668b893aacbd36d16bf8d8e30df45126cd2634f1b6fb1ce4f97b33569a47594e28e9e0ae57af4cf604fa29ecfa2849add9a49c93d3cbbccd4b2919621aeb49c759f7523ac8d9cf27a287b91b45d1a5948ab724e49d5e498f79daaccf6692b49ca28e31f73b5bc5c49d965e9279dc6d4b41)
(br 68
(k 8 16 0x22e5f9ce49c8ba9d8634d451f44da466922e17cd28d55a747d8e79389d2fcab0e2af2ee2e45e461c58915e5583dda93a5f68a690e63907393ca76222c4d9a42a91a5108b29e4f2930855a344e9769b3ea94558559a6b223c89a7c55a9cfa1c447a2cbb52af42fd3a32cbb19630afd4a25c7b88f539f44297635d16a55ec6c39cfb1868b1f7b119e579f54a186a518666a353aa31ce3ad4e718a53347bd1762624c23ac8a294428a6999866915e610d31a641ac8cf2be8a4535893df473cf53511a238af22d643dd5f450d223927d8b368632c5d8af939cec307761b35f62bd275646995734d1461b341445230a951ead)
(k 7 12 0x1851b226a326e518a38da340e5413e8d2aca147d8c35587b8d8739047396e7d1ce39d6f452c92746ca339c6b8d7a2adce29d16e2a91b4685523401c4846944520a3618ae7391a5105aa28e4fa16e4ec6c4296f17a08d71868f22e3dd57be8ab2353a1ef1749ccfa2b2cd22148f0d24788fa18879393646b2c8b923c491ba0adcc2a5))))))
(br 166
(br 86
(k 8 14 0x11f5448fb02a8cd53d22e45c8b310cd8ba374114a29f239ea8243c47cd48bcf5415493f18655cec90cd53d44e248fa6e2a6a2c5e6251467a6ceb9a91f46e8255c30e3f3b0e78bccc6399a619431b7338b95391cc461a3e91cd4f24ec6195f1f186514b7a963f3513b8fd0533791b67d96d50c89a871b9d9170b79f8db8baa71f998b13442bda647d91a1891346da690d240aa46686dc7cfb1488a89958cf10245344790d2899088994b2b07952917b6cce7a47c8daa6836913f91a365be6a5bd3398847d876355d1b4ff022df0f16f2c61e48e67311638dd06eab48b1284668f7999a243d86691d67927666a26434908d2768115ea2873214cd14a4467af222a84d231ccd29273a44a1143791ced13c89d9cd4b214cd07361915124cd6f25cbab02a8cd430c918b91795d153359)
(br 141
(k 8 12 0x4dd3f0d33b089aa4d3a9292bab02b4db417e612a69230f024ced2a5058afcc730e9235cab30ed29127e30cdb9d8d70bb9da95b24fcd70d29fa66a1b346b90a2fcc3519962856f3ba48618a4d1b4c849d8d716f7b5b4d3c09524ec89aa4bb93b6c9138d277a5c493b186a529e2c4d36b93761e06920d7a78a95fcec9dcced33d0a7cec61a45b219b4f5dd635b6ea2774926e75aa6ba286a49533b277a91b26896254db6d3411429d94f9993b4cd323473711f36d7f3b11fd1979698eb9dea55253ccf13739e04afd2c4fd4abb16ea96c868c7c8fccca191f5fceed345)
(br 101
(k 8 15 0x266ac9a54911fbe94f4ad1fa28ea4290b3cb6422cc72ecab6c9693486131cb73ca04a493550495a3f456c8d904279408691e43ca059a8d0e2b09024acd95668a256acd159a8914a2cc46a94d21a6b20d31747d2ba2852b6490a57690a64594f594088d06b0648a14d64cd2d26cd14a29c490a15129d0aa4cd3b529174ae8a4ad4f09d909a499a56d9ac8b7242d91332ec4242d64f229f2121687a3f33a4912a12a22276f38d0d87857aaca50d244d4b3511752cf45a62f410a0dd551bca933199887acc679b6af2ae9634caf1ce2fe273314b1f0a9afd4f8ba3ed4cc4c08538e4bbb48eba0cae8aa91514ac5beb247c815854b354f61e45dee1a48f91fa4a948bd666630c6bb64a9186578e789ccca79131f11f6c90faccae8a99)
(k 8 14 0xb32262255ecf26643d6643d5ecd23ebb05db9e3e29c97878eb9bb0c5661e28471b65592a68a2bcd79f94343d3f9b9459895717f3b26ccd2bcc3998792a4acd5c9dcfc54ccc33e8a99c2c3668a33667171a661afab098e9b9595a68b0f958a95f56f19ac7262f71d69e8d71573b9acfca7a764ecc3acada6693b524a998cce464ec619af352674121e29e9b98f4999cc4b9a9e6894f4c885b34af548db19a6b98679b4895b0cd72bdb3458f8c723d45266a12744e9171154268d6440da42743a8739894b0d584e3588a71cf3350d2642b7))))
(br 161
(br 86
(br 72
(k 6 10 0xd2479179babc57956e734c53b34d117a57866ab26fa78b36890ba090b53b3c2369baf4aba268ba4d1f6790f53867d2d1549d5e11a8fd2c8c88f505312a345acc9dcec3)
(k 8 12 0xbd2c467a8433e1e91aa446e9e4f8e787cec659f673a1f2710f0e744d657a4fd760be87adc26632e765bac65a1e4cdd643c85b3ce7130d3a2869ac8e71cf495889f21e8b127a2927aca75321a41a61e39e4f5911e93d1512c3232a491fa091523eda4a4274822fb2134a24a1ac85457a67cdc67a8662104499a439cd236d1aa9196a1089a4e696193767a2436d9649c6961a668aaf11e5b9561a4b722ea08f234b3d5233d4215ec310b30e9e53b3d1228aa0b3ca28cb54a52b740837a6279225290b787d2562cd057b44b1b4a92196f70c244d0a818c8191a4a29c430ad290a04b19483791651b2ccf33434ac467a629aab2a4a84f213439a52795a48fd4422f631c6d21ccf247ea2292d2c496994a93b11214f712948e7a49851232c49cbd32cc2a8abc22d9668a5d32a5))
(br 91
(br 76
(k 8 13 0x4dc95b2c42a6c4dc9c87a763ee4eaf21e73a4ec327ed711f2364dc9e829aa3230e9294ef48f91ba09499a88dd24836d0d1578e749d866b8c3092a8abcd73e893a74d11ae689e491a2ad927b5120d6446d0f6593645ce722e8f935dba5c87a3f5d5bc759ce7dc9d86274412ba2ae4ea89b2549f55e23e8dd744ed3a58c9daf4508fb2cbd7b9d67d9ae514d785927a0868caca2c7dce46c738e7b79cc8ba3687a5c7dc9d86a5)
(br 176
(k 6 12 0x46c1c91a25cea5d53d4297138cf2a5127ac8e29d1274668a232d7ac8cb2141a90ad907a33c6a3890b194a54a3acacc65295e99a81129528af1e52ad12521e692b1)
(k 8 14 0x4690f22f315799aa90ead111fa4ac467a1e759b2a4949aca843e9a21aed912e41c650239cf229e61104791d6815489baa4815e879588d914b4f4ad422a4a10eab1102bd24dd422cba9d48d2ea610e625dc67952851a94956886baf50219627eea32f7a7d51491cc4c4a765063e49b3468ae249c79ba927c4a95525d145588a290b8f9ceb1b4866a04b12374115e6693552e249597a514bd5292b6691557da5522a4ca9527d4c465a3e5797aa50795895247f3b459494514aa913a818c8a89f45edb5456c9c46b97a1e5294654a1959a282719f56d564aca749391b9ea95b216393a76a5255a232a7d27b6d1c65ecc4659414f64e46e7645e62a51412291a1c54aaf5484ccf29b23654cf475cad4285)))
(br 81
(k 8 16 0xac8cf2bc3c8fa1ee717a98bdc4894258b5c48891285b230ca53c8e7548391e4912a63222473ac465a045799a589d475a26bd24dd412239a36c32acbb5295230d7a294bb2ac9bb0c48902bdce87d22455a365988f5ea447387d5e966a9c4974738cf34d622428946468ca55e162974dc87b9cd7618eb4a5191ced95e9c4a2a264ec9bc4dae276fb44dce2f5ee33449ac424d86791a239d634987d846694a29ca533c50b9d765590f4ed3114e52a04d9262915e88957a1447cd35996213e73bad132bd591ce912957a35c6b9ce44cdba286da9d2252c7d8699)
(br 141
(k 7 12 0x13bb7a3e87b5c49a3e972c2334bd2ea9c524de40913a39b649b3c6c8a75d9662a5955b44ba957a22ea733d56cb142505331fd4a226cf1a2a55984ed4ad725c4ed4aa75e837a7ed714793a9ccf55a144b9ae87893538d7142db5d8d71b2c3558492849347d6249d0f599292ee1c69ec344c94c9d7a8f1ae21ecb34d66162d723c75a5c52a9d7a24ea71534a54a91b5d8699)
(k 8 13 0xa2912a511e7195640af444d315e95629566a90894e8db2ccab508ab2355222ca95e8989f5592346ca9438d7a55966a92ee245588b6890253d422bc55902a55497a3645796655a84678ca40aa45090254af4921cce32ac55af45e93355966a92edd44b89d266db25223c83549511ae93ca512a5578a95988f34c4fa2d7a7123e7399e2952914e71a528923294a057a4ad534a56625271a955e45d3322e739297dc9d568505797655a2455a053a43c44cd440b1657c9c44cac5d9125d11259956850a2a255e599c54a24f6d24f591d65da948ca057b610d75795645441b68e3157512c33524f411af491ef293e835c339911555b647924f51ac8d91a6ab11f6d986af186b3a290f21e4591f43d274bb0c8f8de47accab2462cc6b98c713d92761927a0abd4a99)))))
(br 141
(br 76
(br 82
(k 7 12 0x13329e49e7eab0ee8fab4939a2b312742d661374f23d5647d5acb0d73668a49e7a49d451af298589998431e4ed92a682b7216b0a9214f3d8c8d8b6575666825054924e35cc36110f30d5652bd13d23e95a77454a45bdbcc223f0b23f19a591923c9ba3eb7398d710f9da530b2dd2e1f67f1b28f47e4ec3)
(k 8 13 0xbd4646b8d3558b32dd86d929e4ed85b093d2af3b4feca4f475cfc4ff53c5586bb29153758b72c5ae2331f61d2461a2aa4d546193ba4aaa49e836d27a7b861ab4bd127a78a19faad8e30d2e2cc4e942ab12e3cac5ae6928e6c8c3bcac216ebd10aa16c424e645bb6493aa68231c87a6c4fd195bb5c85a1e4edaec3a48d71aeb730cc48a9c0af451f02b086bb0e937d12bc0b3254d945b8f2ccd56527d093b1cb35590f27e3650f2726c45c731fe4e2cd3a50b5d6e35d625e56b2be5995adb15a931b293893a6f1f0c8d13eadd87450d924cb3558a34657a23c6b94f1f27aa2c3d8630d6291))
(br 86
(k 8 15 0x13b14254e4e99a7649cd11b69118647a26324cc8cceed223ecf23275a4eb754d146da2652889618db21677ab853c7c68d5d262947d9b75330d9647e763031330c2de8aa5b4927b094f30c61a574b4ed3fb2ca4a394530ca59484ed4f671868f2ce3249cdb33c8cadd533d1962c553668bf2173326ea77585bb3469a6ca59d847c3c67cdc14e916da171f61d248f8a5186334b36d9d6918c830a94d12c65211e4ee3e912869226ecf216b74ec69c9c47bad5341)
(br 66
(k 8 12 0x29291274a116689aa45994150b3c3093a4a8450fb27549411f542b72762669ddb555a48d92a493e34ba8d993e6569a0989949711aea0da45d8c268a838921693d867aa50611a5364f46b9854e518a0984a09a54a2336d1a44da3294a95025050f4fd3744c3ea264dceca098194c9d5229c9da7aa5448a0a94b328d22bd0d222c90984a09a54a2ea6933494a950222d132522b9072713344c9b2957f3b5484d9a4939527d0663da16a544893a92490df3b292cd17ea517ea94888324475d24a922542ab)
(br 176
(k 7 12 0x1691a21ad6329038add3a48439a4f4529e95d053d52b64529a235c6badd6210b9ba95b3490710fa814e9272ce59cad3d24e4a5125d1c54acb2324fe4229652930d75296255893a1e5fa95962fd465142759a52a04d10f2b15bcec5394a3889dd045bcf5191ae9394b29409625553d1474914719488249f49124e4784238a9512bd)
(br 56
(k 8 14 0x30a4ed3faeacb2927e90852cee53551135494249d6228752365195a6da5a52255cabc64aada54b3d15222ebf30d4a24ca91268f28d6212b58da4af87358ca51919a38ccb52aa56f4513a296d25763219b5d514aec65291d76954d042fa6ce042974241a67790bf30cb79dda68a146bd12ea516e9d27655e8a52ac4898eba2a4ea994e741473b4fe52295154feaa17a6d9a422467aa4d3a9075af5536d24e61a44939864eda27da967a5a49daa6838926e12754adc5bb0c55d52b4ac68a14b19145529d633c50de51993aa68375)
(br 186
(k 7 12 0x2a49bc845a5024fdb25a522509621f46597ea554d14a390b2a466ade6e2a6565967f4926eb4a9224e2fc8f48a9632194348c240a9553411892c4c335c34b369223c51204b6ac68a244bd11eb1284668b74e8875eaa6824910b2454a1b6bf1d6b754969aa885a94bd0d22ddd6a9a483e8d268a945f91e51a4447c65d3d9a758eb93aa6825d)
(k 8 14 0x95a835d13b226536506f36cf635d13478449535d594fba905bd56762a46bcee922a4dba0e541af49225623ad415489db1b4150db4619235f565a78b79d9299f88fac467aa4a1a0b342ac9d379b64851e4ec9d9bd2336d46911d6b284dda1c0af2b491260522a517e55927232d32f33b5baa68a2f42de52a92669f9159dda6aa2f457d4a3355345155afa665965763186549a33ba489da941a54a4ab445257a5255524f3d52a245593d529195054647a449f915aa8a753ca7cee92a08eb9eaa7125d)))))))
(br 171
(br 91
(br 76
(k 8 11 0xd723ec3232c72333729ee323f2923e86db4ce90f45d29c392a4a5ae187673ed0d069a764ed720d6438d331a73b5790f4ac4eca5197589b232a0b4e4e38d0f3647392b8787f53d2b4664e9d61827ca53f2528cc9dae7d087b0caf8b8d321ec395895b0cd78f8d721f2b47e5215a4e9b23ec3215e9d3eb0c4f895c7cd9619ae57b4e4f451ae38d069993348c75c2cae20dce46527a088fa1e6123e45e1e9711f63a5239caf25d1e4ec9d86a5)
(br 80
(k 6 9 0x1d6d92a4790d93e97a2927d1c68d257124928a5494545d336c9c4579157595b93a766ba14999174ccf2ad)
(br 88
(k 6 9 0x2bd14bacc498a7b690925148bda471e24e2a926213ca925c75c9ce25a449126af90679b08699e55b292da1e43a926ea4aec21dd5b49)
(k 8 14 0x8f5153723223cf2ad12e42c521ee611ee718c8469747119a852ca94569278c861a4e7d514923ca54504bdba8bbcc44ed146754a4e8bb3ac65a94cd21d5b592428aa7b693c8bd13a9392e711365553d5288b2759a8514a2359b6128aad948acbad2735c6bac23895a4cd0aa58ca0438cfa35d0a35d0225c7198479145719334797471d8475a7a855289724e4924e8528a714eb644adee2575d0fb4f8790f48c94cae7e48c87a46bd9b94521a4797443e7643e62a29c4719f64a5d64367685528cb4dc4ea6e94a834f12394a1a48e6f3121a9bcec1955a38d155e23ca34cc932048694a17503752529fe2448ee2c490247e82710f24a502ad6691957c40b3420a1caf1a6739f68328286a6e94ccc75c8e4ea9))))
(k 8 15 0x10b38c90a4c93ccc939274fa3ebb1139d88f8b8d791abc40a1e4cdd624deebf1321131748dc6948e317653c2d02ad15126652a649091e94a8a8916b53c9987a3e8baa55e28b172d62869f0f2171f569175fb6c57c7f22e9f5d893a048914a44a748993352aa57e51428d1940a949b24e1ae268756b9c0ff274c89f14ea1264897191938c909ee1fe4f5324f61409132c2466a7270a554cc51e2267d1373121ea52625054aaca0452ab2891520fe939f70235d4a1fd99aca6652bd117a28bb21ea998885d4d239394557b3c4a51e5691a09238a75b24a493a949589238a74859f6ad4494b15e28eb249cfa43d4a9d087a764e42e3e466574513a45d5e24e9722caf52a3c93b3e35ed64dca532c3))
(br 176
(k 8 13 0x24ea5087ca54a14b2946b4443c855b91a3a871904939748552945689e48b885528a514b211d652cd4f213a5295b0f13bbdac6aec9c87d2e525b49a8e2a50eb2964e6b23e32810ab0624921495a345107d55a053a42c85cd5274ac5597494a144ad27579c54a62c2964efb568fb11ea50739393b52656296527d5ea249da328a8bd2cd0d28e31e6b813022ddb24f4f21b3411d7354f433590af30cd12f66a2f6827d15e216d311e87acd6e2cdce364878646c9f5874529e3ac874f51e5798730f352ceacd161ea59394515e3ed9c5161eb310f2be8b0d9585b9f4a514b4b2162165697b81ac9b11e5813e98d52c9e5299)
(br 76
(k 8 12 0x86c3c55abc578c718eaf9388f186af9988b986af47e964d50d4a61e6923ea08619ae75d2473d04d2186639573524f3d23f29c084364e8a9fc8aa2eaf2cf0fac9044ace631c9d93a962bd525b457d655529ea3a77518a91f4cd2ba4857a9f274ae8251c5bd8d6f21f4b4cc6197b27949f444d1f998eb2671f22e6babe4e2750d2b2aaca61ea50af42e2e0b75295f17998bb9870f9491316f0f22eaf958ab10ea51867f10d53d2b5b9870f15661abe4f45)
(br 86
(k 7 12 0x6911b291c679262a989b9490f33e8aa921e8990f21c6bb396924eacad2794a44d99aa9989f64a5138fa04a0b0233d33908cf5488522d4116f33a485b66221e6a9ea42813ca849393330ece2bd427da3e89)
(br 66
(k 7 12 0x792829ea9449c34c3449eaa9eca54ad109b5e89dc854110f676ab294653d5292743c7f47d3a8117e23ca72ad7a1a6ab4ea249888f43e4e33cbf899294ec87cc53649c91c3dd636cab19e93ca55ea90fe51d414f5b21ae6d99e49a489b3c8af54890aad12a1)
(k 8 13 0x8114644af49aa92515b244a94859b655887d15314ed275288f8990f4edd62e3792be93e3d6342d36a908d448b71a489af4759278999a8d5493d504a0d4463c3c9ad2ca7c8542242a52fad908f2ed4a892c653e4e8a927a888f2635fa5aa4bb890696888b1e5025e8348f2a52f4815488bb8c5dca99aa8293d3c939532b5088fa046d8ab34902a119e27502a9141409522a512bd248be8736c912a52263de6614a91a3c3fa6c8993aa4bb751712a2a2de552275b255445d5331b48a8a7b5327452d16322742f64ea99492746493aa6822a24d54529681506f2a93648ba5698da44e8a952c66ea4c5292d33b12194d5493a67530bd949139aa634b08133d524e8bf0e494e2c875294345ce9292842f64e4c6a254e2a33e96a90a952a271271)))))))))),
    (br 136
(br 152
(br 148
(k 6 11 0x49c46cd49f846a2cb793d7487a974d24f5526624eaa895ae92493a6a795a9274d49ad755a81027aaf654d5551d65bd764e4ad555761e3ae7e14b93927afd7666b1)
(br 155
(k 7 13 0x2ec55e4c9c9d4a104da86721228f2cac148d1fa49034cdb3a518640cbb30d0e2269b2a6a0accea67861c0d3355c9c91adc6d92f52d136c8a9c0e93350baa4ebb2ce6689d7ca68b5284b74d9034d52d5355b43)
(br 169
(k 7 12 0x11724f8716f7329b4b1d689d7c62917b691faf94323f5f3cda44d9224cd2b26a97d3d822ca5d2caae9d56a22cb756899b1d4ad916a5295a1d4b52b456913535568d608af91e55d954d5555d5895f45c6dd7493d554d50ce49f92b3158343973555433156d8b9272ba6924f39116d9559552676db8d649393649c43314a7a3cc72ad8249c81d2d33488b2aab835355f13393aad6349)
(k 8 15 0x3ad0345c508b16095d4895f2cd643ad6210e512c45d489422848f94d81ac4d2122bf53cb34914226c6916563390bf938cf2fcfe3891a226bf4d8eb5b9e45f95aa7936d90c51b6ad4884a99e5b8b5b55084d55a0e6795aa44438859ca84a22dc62a546c8b31468b60a444fad4349332d4f24cdb59ca84ea26c0b4f2a12be91528afab4a514a52ed27915a5289b114a5594f22cd6502c70e2408a74887113e91286815a927529571e4b70915f8eba7846924794da3ca358893d642d64f49117b6a9a5654daece5430d2069f899c5d8eb7a1a2d245a84b120640ede63b0449c538b98645a44468c19396e59ac92710e8d2549390e4dab4b52949793389a4e8bdbc99b1c93c35b250d2b196528b350849588b52876f31d8327a490d34eb7b045aac444d8e86a8672ab))))
(br 147
(br 165
(k 8 14 0x2b496ea4a8e0461a5aaaaa2a0db461a5a2268f9aaaaa52f2326afde65a790c5aac89b1d539a94354e5a50c5fa2cc3a8955545b28903ed84a7db55d18e5b4a5b0b649fde65a4b4a9de467b52d915327ed948e04ad94f5599e435b2bcdb4cca96a237a7d2a6f52caa523f79256b6b66829927e2b6990994a90e5fe0d5f33ea22cb2b53c63aa2aed0e835912d635813e9797a98355ec23044cb32c1aaf81ae83ed5eaa264267036557555acca42ed966195322cadaa6cb26c57a3ec34c8ace64ac9ec5cebb57948c72fcbb2cac31415b55d5997650d86512b6ba959ae90db6e8c5958eb0aa789c192b42cbeccca797654e67cb17e4ccbf35961c4e0c576b23e9eb295592b282ad5748fd8d53af895b1ccb93619d96a797eab4dc91a3d9f49)
(br 172
(br 170
(k 5 8 0x2bc7b2b76d1433dca430f75695225d58349143489b22a675a46ea163975967341132679d715)
(k 8 16 0x15b61d370bb7513252903c3abf6d22ec3899a7df49c94f50efa55d43c6ca44c97b5b69e2d448b0f1a2d4a3b0c9bd3eeb491425a8c34dd432d69ba7e87255335116155d6318f8163686a394354e6e4dc5ce6eb52c29bb449fde49fe1cc18c7d28bbccd3e924dcd92577518a28492165224ad7d2ddb399a08872d6991a9a0e0c31d37a0b0ea7b3c63a6f95a896b18f2b18f4356c45a83379c9814e4c9b1ac0a738330ea7e642b6869c9ec8ba735794d9418e4ed0efab794f4fea62568b12bb2a8495adc438c146962306a1ebd23c892bc2df6725fd9533d5f14250d3246a5495a1c9cafea22a72b0af63aa658d0e8250ccb2fc99aaca7dbc16aca50efac72c69fa870da491327251ef26bd3c6599d858c1758b399d26535d08f31ca0d4e924fea315))
(br 88
(k 8 14 0x23d534fcc1cb45f51e55aaa22e5a89199249993152f48aaa644b6de65a9911e6795baf899a3d5628765434a0d74b0aa686e8c22d2260e24a39d650666a1dbf065b4f513662a447919e12445a44d23153248d122dac33ca3c348f2b717e54e6ec1ba8a7a3c9d56c61aacbb97d247aaba59499afcaee0d2f27875b035d3289aaba50cab9534af528781abca4264b7869835d491d57021661fd165dc344ca66ab2665f6ae9db68b72db0d27443cdd4b39)
(br 151
(k 7 10 0x87638a55f94f50d6eeb16e15b43758a521ed616d6321caaa76b6c3186998b2d0dd631c8cbac869eed61a35343486a74a1a6729adacc5a96e264b74b8812ccb74e8b325b43568c71ec9cd04a0933236929152843a2542cb272a8955a3953a78a7d4c5f9875b7594f2fcb3819491676d2725ce9335456664a465d04506936d434b7aa3551332da1aac504d2204a13e89ca76da267512854abb)
(br 95
(k 8 12 0xa5157194a496a7294e8494b1422ea659a562ee075f28e67ab657ea62b68f818b395d24a095f45d292d6ab9a9415262a166ab4a51757ebb33112a8aaa1168f32ea60f683314af9c9575566e2baab57d4f55e663032933c61aac94d7e8f1309d9ca5213b956056d6c8f24d5194a5024e49cd4c9caad8229487275139127e5967253c48cfd479688b2d4c34cea212365574d94e68223c5ab4489306938312268933a88913c89d9c98913b394488732cd113a893069375)
(k 8 12 0x6a432ea7752fb6d1667a96fb6d74be9834deaea9d941334330f39b2863d1d33aeca4948cfb9abe1871f35e8f18ea13169e5ac47aad5fa9cd4bdaba22ea64dc65d0cc5a79652944dd0cb2cdeaf2d1862b502575823d672294b56c857ccc8b2be9c9b2b515652b0d1254d5d09ba3a8699861d1d434cc5b6d1ae576869ba66912a650e1a54d3796a9533511177a8aba7862a6d733d44a5ea45d37af3d9352be993652236463ae6a7ce6da31cc12f6c3abd547aaba594c9ac343968b54645594a892a65954a99a894f54529aa9335541853341142d48993e8c32ac75a3cc1488cf2ac60a65ea1e55552d26ea95))))))
(br 137
(br 153
(k 8 13 0x544a8db4adabe157612536357e8e4a5032fa55ae36fa793927375a584e94ad9a8cd430ec2b6961aba9e14a85a897115751a5cb4af8cba389da795f2e34f2e3472bf792dad99a96f9c94f96847d3b7d584b8a3ec7a899529f5994d743049d48ada52835cb4bddd55d4c8c32da8598aab22e58a74469e4beac24ea26d208fb7db5512dac59c847d7c639863fd0cafc2ca8835b04bf32cc3558bf4e8c347a341ecd755a8e61b16b24d45526a2aea44cbd4576be62d66534d)
(br 150
(k 8 13 0x892324dcab9ca529925632ac44a5515a92a588b50cab1c0954aeaaaa6955a788528697ab89b933931d446587671628bc084cd34a6da752690d1608892055a4e562373430eb4b16fa1a721d4c5a58b4639a5336d135288ea4098a1e489215822d52a25c4dabcab119b38eaa34c9f43054d619191fc57b142eab4b1458c4a256a1c5375e4d9187192af0b15ed71966f28d32912de31c6391e1631cb530c5188f6198e99388c310b448f2b52a8bf2d49cb0cfe57c7b4ac61d5d36a5)
(k 8 15 0x53d3728f2b1662254754d2baeaa33525e56543435564ad3a4d52fa9965535559b92b25e8f4a460a5e94aadd62648caac55c0c54439cc8d7328f6b6d8d4630d172aa95a8645edeab1a22fede9d1370d2aa62935a1ca49595150ede344adb1cdd5e51d655545693a50bd49aa56537527a9a4a19420da5595a518b53226c4d93a413d4ea5355551d4334db44d987a18b5a658b5909d29b2b388ab3f92b4da958e2577d25e7adb428717137836397b31653652b294d74aea5e5bd2f8ba5355186b68976296ba8d36af391479489b9587d9a8ab29b2b81847c5c2862e6315461a349594dada6a2b723b6a6c23e57d97325978ab6aaf432b691a57510d92c495a67023e92bb684cd954dacb16734b)))
(br 97
(br 139
(k 6 9 0x9a9352574da1c3ca0823d134f9ac0caba3e9ba866b89ad2d5350e9e4ac65b145d95f43acce4aea6aa19aeb68aec64aea9b4308fa6b16b22ed5d5bec733)
(br 143
(k 6 8 0x15351d431499aa829bc5445a524a5464bd764ad4f63ce4a79392728da885d2468662d2c576e22a35d4c8a7d4cc74dc5ba8662dbe9b33)
(k 8 14 0x1490afa7a6b19135b195152e9f2d2722e34f9a93953d8a2955911a62d3ea32f156ac8969456fa7ccc9c97e4a6ae52cbfa3846d2e5e286995369e25e9d272b3a6eabd8c9792f4c98359157b3d3e072b143a4a5a4e537678a0d3d4308b4792d40d4c26e9ec72970d0b35ba32628b346a74a88c79ca67374c89b4642d4ad388fe4d88f46d44c5439875752d119aeccd4b94895ce52d52c94d5c81cdc4ce5263a6e50edf4734a4cd8aa1d3e9b2328621ce225d4d5b94650d33286a7cb4b890e26ca1cad3353408a6cb533293430b3d0e5a52e5e4b6676126aa796f26e8753478a5acf2b296536b34311e4dd3d8e25e206e263149546664665e5755195a644d6568715995d353a0b33eb036335c304b16a4d252cfa4d7034f28e53d6e4dd66530f)))
(br 87
(k 8 12 0xb510ebf0992fe5691c34a1a46609335fa3c83883afe6697aac304bf95ca42cc4aa6c8395b1c3465e6d95145d0f9989d2ad374a6561a29d17f371632991bd496889b089fc8d174be1a5585dac6acc0c2eeeeb191951eb3239b9171832394b5c878a4cd46291655cdc18d572f8186295d55c0e662fc26e1a9bc0cab9589b136979622357eeb08f8ca8623536a3918512fc83a1c6c9432f20699ac5760938c91a8f2dcbb31c60a6691afdb74f)
(br 107
(k 7 14 0x13f29b1f45caea729fc8c9ccbc48ece5fa5f2d05bc8e7e9c9474fe5a97c344cceb97a1a267514d6a68125a9790b04c96e646125517998b118a65ccc51cbec2267234bc6d8c14e5625fcb6a686a3c5e54d99a162fe2eab12d2554e132915889f6096f5f881455394b57626b03167239f94f1515a93f4cc8d4622ea7d352d99cdc57692979239690f50c224fa4c96b239f9439c9351774d10bca90bacd766729)
(br 82
(k 7 10 0xa9accbb16e4bec28688fa9b2c8ca6a4aebe2469a26b675450e12240d4d0d3a93355afc2fd43918d1133412874f4ce562644cce4a7cce3ec725e9a92f25f0fa596154ca0b1d379f90b2336d05ab0d348bcd66631c50a47534de72f5)
(br 122
(k 7 12 0x4dc18f2ba1a5e9ac3c95d4431e5650c8d97a468a92f4d61f4b2329a94116b2b4bd3563919b09694bd35a990b216a39b8c7327432dd5f1634d4d6533f16a4d5661ad4311a27522b32acb5659351668f4dc8baad821425aa4c9f2ad8e45c8d57d5123ea5cd57e27c55a845fac5773325e18eeb958db4a5378f8b754d374a64739)
(br 172
(k 6 11 0x2fc87d0c6891631d324fd0e132c7436be286d153e9b2b1531829550495aa75132b49ae95f48e9b3314263aa699a47390b0e56ca4e6ab2f31a50d39b29331632bae8c148d0fa6aab29)
(k 8 18 0x5348ad044552d998c74c899a0ddc589164d66632e836326a86d3c18eaba2b49247554c9294594325f49998493644eda6824cc4aa644cd06ee3044ccbc68a54b1b189d2fd2f182b117e95a79351424ab1c5a96361183291a250c34ab9523291a56465354ea1a4658e1332d55860d7652156d12962ccab254b1a6aaa9ca6495a8e8b34e048c93956982344c73053213b49588c10b76c87940a7426e92b1272a10876396f60a645a2b43051eb125ea12adb44d8a327451a5e9923566285762044ea6443a85960b35194f2912a51a3c9690eab609f423353479194bd562b447cbd961662888f3ad7c45a1c4fad2a4d3483a5eab5f8ab1bc43ad48b11e43a9697a658e91))))))))))
(br 166
(br 148
(br 76
(k 8 13 0x3dd5516f2d10f3dd6f5d1866be34569138590f21ed75b92f157392266bb058ba91394d887b0489b2dd63055e47d0f1fd576b9432dd86314539f62cebaeb2bc7593f87aaed723ec320e04998cb85a3e1973fc08cf44e5a2f51f9cbd4a19966392f4f56e43c4f56e55b2ccf549230decb11f54cbd432864de7a51a5eb75e8b30fecb30ca190bb3a5ec756c2487aba42cf5c6861e3485d74f23dc85e3499d758252d3f08f5bc3f0243452e268b8eb91b14b79c943246b7286bd216a187246ab6135914f47d0f45d8a5bca5a1e8bd6c27d8313af89b3162a6af1329f09bd86bb6d591d6b7858c130c8b99c9b33e8745)
(br 96
(k 8 16 0x30c2fdd66b987832f2579ae61994899d66b9ec899ae61d5c27e9e7d90b5394f5787dd8c90d3dae2d3338988d4cd0f6195446913be8933ae163acc35b8af2c4856288d42c6badcc52163ad5d2149562e54aba914f2095e4e49cc5cfb8988b9cc6529e9c9548b9a5ae1130f52d878114e23616878a1a4687d3d5e2cc892b4348f21ccbeb38928787345a3444aaeb11f6a1af6261948ba1e8d25429e16896b88d2dc56cd54361d64227571d65398763878fba5836ebf5d99cc444caf548bf121c59763da56abbac8711650e2e90a1eaf0bbc18f6abb5c9ab0d1a2268b30695ccd1729c1966aa1b0d6345)
(k 8 14 0x3ac6dabc9d0bf1869d2bce63acc3274afae869516723ac87b0d2e2472142d1f5dadc9ca5e30d83262bd504a7a1a8ca1a3e4cc95a970f6190f988c389ab44cc45b14cf17e9f0feab6593d0c28fafd6e2867a936cb5690f21e5d97eb728d622fc8b2668f11eb72b47a9c4458ad23d438492351e62855e88597eb71ae5391699a8c6797ead1137a9136b94f29d3375b2d1aa916e15661add2a226a92155a28cad5889d2b465df451d9c6595a8b2dd1a32c2bc974aadcead117aa19522121890a9f2ac61a9c9d1438491aa965861ac54627e47e9e538bd99bd4af0c0c3e6aa1b0c9995285923a1c255a89)))
(br 76
(br 150
(k 6 12 0x23e61c8d0f313132466ba9e1fd2f8990f7a913b094f1830f25e9cc4ea68f2ac4ee268fcdc4bd86a7860c2d2f89b1c8f90f4b95a32d0f16f1fbc9b345)
(br 160
(k 7 12 0x1072a4af2863ac75aa51f530a333cc384a9f3721261a7450d2f1cd5d4e612c716f0d28641d43918a931543999454fcc79bc5c5ea724ee8a28cb116edb9f8c32b46193b2f1869528cb1998c53d5ee275432a4d4a8ac5a588751450d5aeb25e10ead3fa865bb0d8f1f21a818eb62552a490b515b21d6a28a952c351748e732b)
(br 158
(k 6 11 0x4fcd931c50e2f331522668f13b6585bdbd0361a74c78790950c528c36d903acd4484aa6272f2764ce272b18699913272d730c9ca3ea630d3a4e66e5454f2a299b0d8f23)
(k 8 14 0x13317b372bac754c3984cd6e9d54cc787cbca993f63a6f1f0c331ca1c3e5e30d598b90b2de4b953518fd14619098f93f167230b3accad9643c5496226eb33f2769fc7c1ef5daccad6e365490b7acdd4b199630cfe40ccf469235496f090b7b095facd165f0d18a53e761bc60b6cbe8c39bd4463b146baaa9baa65e1a32f16e578a997c36563aca32744cd8b450c52dd5fa2a1a4cd3a9b8c363cbca594a52c9dbe8c32dcc557e8a52e6e2dd8f478f87f3ad3318a2cc51b0cb7849672dcc5accdc6196e6285198ac3b79139ba741fcaea6c34b16262b49b95ab72ba9fa8e9ba6e12c718e44f0244d4a7a9a92a4b784d4e463ed45424d718628adb176be8d17a2c586c51575558e22667b1caf9589198ac79ba6c6b8afa2a1252aa62f39))))
(br 88
(br 96
(k 7 14 0xc32a445e436923f7913b30d3190d248bce426adb8992f87899cbe3e625594e6464ce1653cfb1868b42e2e48c81a2f312933d133a4af33522f39a991312f3c94b44c8448a7b17b0a3c989339c88d1d491909334c434c853d267398b91385aac97a164d53d4e6464d5398b94b4d5398fcdc8fa2e4b51f45da954913b492b43d13486b20cac32da61c4d2115e61c5e7345)
(br 91
(k 7 13 0x47c4bc840b4d21eb5d1ccbb2490dc091fb48c31864e9cc4e9a2972ee434926696891bacd730c6ba94a9cc692486d279087a8b0d958732ec9723c34a7445d16435925636c5db5e3e22c8798d3b91aa4a28a2b0c99b5e3e068bee7695c343eefa86a749dd4c8fd164339)
(k 8 14 0x3ad1747d1343c90921ac881b0cd12fd1257cc54d672af14e7d8c3a18eb36279629491338ba4689a1f599aa449e88d5f9a29d1a289a1a40e2e87aa45e9452477d59c91ceda22474914e7921e89619211a23d531a4923346b34329243eb3351a2a9978bd5e4d12469b226a9242a9933a2cd672a30a98b9a245889b52a95a48bd64898cb39a291348e6e2fcd14e933141bcad224c5f99673452733708b5f9a29d388cf2ec91b454615e99c4c44d523c9139cb14cf0ab51e66a0afca2b451f0713630d234c4a2cb445e7b693c913275370c3b78c3a2a6e6922655a6f314f6b22172343c96c7e924d4b0a5a8f4484ea2e9b2575f113a291f4ecd672ad)))
(br 70
(br 152
(k 7 12 0x2b42497e45e9ec121e53a668baa4306264cc60dbe2eab13e2eca95f9095182d658c34256e2a5174792f55d4c9592228d4232d530d0c13160686861b062652d338f95f8bcdc608cf84a724ac60c5db2117b793e695c55345)
(br 144
(k 7 10 0x11341ccb17a61a8c61a12b7122508c328546344a15bc34689422ed122fcbb838bf5c47f17e2ed3961cbd460e6c32856e9d142428f730d96254d93456e32c89244a151845abc99c4caca92911f6c360aac608d19ca26304a745d5e53c3997a892664ab44398d2c1618449432f1665ecce128f05da8d07186b725661b05b227e43f2630f027325f4b0d29712b50982bbac865a84a7b067345)
(br 156
(k 7 13 0xa79862242bd82fb30c60b465e30461a753716d9a98b6f1a2549434599c4c5b66a28e1a1af7d2136f4e86523c9d33c7badc0a509dc8c134db4c5133574ce67d7e8a9bc7c2be1283951604b398b599b907685892cf592136f20f374e845c4cc4c26a7231564de122b68a2847da3ccb152ad156a2b04d257456a8a86db4a211f6d60509c49454dc5565e9ba476f13aa2ade9bcceb317)
(k 8 15 0xc12ac9d08f60de4a886923c9d4de3e5762e4dd519185d01b712f2c09a75232c8ba3cab27712a924645d7ea5887d465ed916335e66c0d24bc8c7cce268590722e97a7499a3ede227334fd0f606c248d179b84895a60c5c2495a689424ad831343e8b592862ed6e4eaa62ed0f979378f85fa1f2f2862ec5dab65f17176478d123d6f1fa2c242ee464fd230bf54cad961b3231b32b5b8a1345432a428cd1619666297e8f0d1a2b2c87ade5f0d))))
(br 94
(br 176
(k 5 7 0x4b5594498954c4cc0a661b3339e847aa6831718e4244dd651214431d6461d2485c252321)
(br 155
(k 6 12 0x85212aca444be12a130441cd2b8aa48496935339524d250c34a848faa68241d1345eb2490a8c254f5651e63a2695909133afce62e4e63f7d034a3c8f8a347e1285548c141d1265)
(br 169
(k 7 11 0x3faa448a8c34942b730490a2eab0a1a4a72c70d21ee695490f6ca3c5089b5b8b745d561a4a4a44b728cc163897b5cc321ef512244c251e490fe448915196e48517609092728fa437f2668fa5f4b0c19089b9ca83174792b1123dca348c85564cd39244d921e9c91e65a2489a72c163df44d933424f547956608ab524c4bd447c251265)
(k 8 12 0x56c5c51c844cd418b9334f52d8990728e42491821fd074499428c9232883a5a9792465898c120e491962f6f2721fe66898c344e563044da46437d12142522609176c86f136695489acbc9cc5c54ab29cc8c9cc7c25d121a54250d2321be88515e6922691292f51230912f488c14490b592490b1c485304548a984a24ca2733326a52f16226fb212c6a5a6621733be933b7c5d568f030c254232cad2132f4898211630a8491214aca244291350891449134b5836f0a342522425422b5138b2484f98297a24ca21226d961c48f97a2415b139c9394cd2f84a84a48cb90917a0a4487a429cb06fac7))))
(br 154
(k 7 12 0xbb28cb717e28596518d95bd146c96e839464ace7370c36c8d13894217f5948857afc8bd85128f091226489e6b2514a36ca9248497d85122277d04dc4d1f50d1672c71522a49b8b933858d90d244d653990aac4498942c9b2a5961c60e1c5461856e9d0a32c2b76c86914a60d242ad8251b652217e2fd46d94e85bb64bad243049d899eb39508a50aa559b2a4a72c12851275)
(k 8 15 0xe42fe3f41284c4ae2d109dc4a8250ce4c4a1a8915a448f22cc3da8d072b54184868c245698689c49071e6f3431a26397e3ed0f47d13568d18394141cad284d14e4d925e89a8855b1c5196f56b0cbba19fc4494244c89c5c89cdc3faac8f56889518bf83a6c44d0f5997627f3355a0e47c44aecab519091773722eab21259a3d5b0b11e55921be93aa2875214b223c853091f14e73274f227e12efb97a772121b2b1ee99c7c4a91e9ba1b2368842c84638b431e437d0c78fa1f4512b5dc3542b70eb51d315f8bb2264265ebf5189baec478a8d06e623f12a3afe0e4bd171774517e8f1231f88b9da2e9d1ee3dd765fc34518f74c62eab6586d89d9dc7c1f9094ea6e86c8c5fcad6ea9)))))))
(br 148
(br 156
(br 76
(k 8 15 0x5544becb5928f450de30eb37b0ebacd74d49175326e53eb2a29652fb45b38b5a9d0c568af55463a3eae1a66e5653754e8631d450deacdec23eb2a2d7447d4e4e9b1477a8fa5ed43a2aa458b023e89b13695a9f5dac85355c873024da577d23565a2b142f53624d524f56516b557d8c2bed430c3acd945bd54bea775d9394356c26d6b5524e5495b5d91c24559133ea1230c9b2e7271ae61b16b22fb81287090c3938c722d37599e95f3147d42444d2b62abf59ae855c249992e31d27beace49d1759aa97d2be378bb590d662a4c56b6e8b170fa2de1250cb77a97b9694f24f09ae909146f5aa8b18ebbe9bc62a86932be62d1cdb2de8b1f162ae8b5848693e85ed8a5d16e8d5f43ad2b46afb5d556b30d)
(k 8 13 0x4245588756a341fd3e47d4e26d6a4e8bd27446cbd1e2754649d352f457a355a890adae8af1e434af4852428924fa93e869585654b53dc093527c852b457a268ba6ab2985314bdc5eba8d0fa1a55d1f512bdac815ec515b2750e266154f30e422b461aae2e8da2b0422893bea6a5f44bcbd1e0fa8fd158247d0d5b9131757d4d55a44c44e2f812668fbd4b9a7a2dca3aec257a2bc5ba0c45e6ab2e045f96589bd4758574cd47091d628c9389a122ee2f4546aa4be8b7ae9352f32d4f4a32fa86a3eb724eadc09554d4b55749a91a57e5e8f21aa30b32761ab713649e2eadac8c128ca1ab42a4a76096e5691351c7c29d8249d6e51c841a58256c5e8ab1))
(br 171
(br 151
(k 6 10 0x3ad1744d0921289dec7594fb2c644261eb72e69ba564252d5153389d7c44ecaaa92ba2b142d6269993b619d64cc89d1cb7565664cd7727)
(br 96
(k 8 14 0x834c91b5d4f4469135494e2335d555323dca5cb48bd97527d0a3469134c88d2a854a2c8d1a29934e544f88b5899f0ba612a437c9cb54c8a344c5199c4d46d14898db30e2f31113b7a9617b1942d175d8c55953d1e8892ba95196a7acaa2a7a9993d649b923578b3938918b149abca32fe2625c6912a750fe996195c8c927b08d730ee20f3a51ae58e56b2296d70c5999ef131ee3cb023deb31929717ae8aeb52ca9f65a1af81133594c67a344518a451924a91a451986b1226198d73396a99a299421eb19aaaa29e93cd461cf7022dc54af459a3453d2a3ca64fa1e458a7ba910f5889f90e54ae90f9ee04d22265bc9d652ba9392f3514393cf6b253d132671798889a2e8d22693ac48c96a99a2a3c8988515e7d4c4ea30ca35e8af30c8cc4c89c9d32c7)
(br 91
(k 8 13 0x950c25d94e1f54650d0f49d2b4baf42fce243ec2b52424f49749ce2424f743d2b26727b090a9d12b879274d9ea21612ad2124f5ae4357e3dcbb2fc87b5d0228d1a43c6dc257aa924e8596a425521a55ad10d185a1e86861c3c9fa4f0b12e93c87121c45dce861e045dbd45dd66c256ac493a5628cbd3acaca4ed71462c64e9b858ae9a46d9ee7d1ae1853630d6b4508f35cf24f52bccd661e16a1a327ccd661a35c4ac8c35e9f0f49e1299)
(k 8 14 0x266bd0f544c874bad44394e26d769d0814eb44598c5ce8bfc4893429132267b9f4710de855e9134f44cd092ee7444d092e9139ee24759337ad8475a127aa15021751aa910935c8f4f94e124715a87d22e2fe12812355230d3a890d64b90a3f8cf598db3dc0fe9b89b14b35490f1fd4e51cb29279ec241ac379e6267b97d9ea8f4518a11ed71fd4593d656a9910e42d7a2ec8d1d53a1d689af47aa355226c599370b4c8418fa1f6124253675c2c30d3b5da96549322f55542c8c5f6de32f1e52d5e31e9f13a1a8c1a493a1cc335885a656609bafa6a4ce4e81988c32ec89a6a4252718713a2e4ca2913579876715e998a5c5d13a29175264f7d21293cee86ad))))
(br 151
(br 162
(k 7 11 0x2d4a923ca30c52a50246962b718f2fd52274b116e95aa4e39d0874ed5250c939c4a940865aa51a58ab457893b0d1f43cb7a571315eacc5d1a49c95c5cb529d62c10c74bade1866bc5d09a58db21e7f236be47d6e226793058a25ca34250f30ab2c4c8795f17548acded532caacc5c75c3e4e99)
(k 8 14 0xe29d05d40aa4b12641749984a82b485d266b38514353d4bb0a82a48c5acdf43d52753e921529916e751325baf5a924ef5b08812a48c90f5b95395b4cb4a7a969f9132de4e6250f4fd27ca94b16f27d48a1d2d3f7a9639885394644af44990f3456eb511f5b94b23eb75aa64479124289328c8f2dc854091a16a42b2cbd33d32a98494b4fc3d943ccc9cbda4e5bc26b365143849092b2b72a61e3ed1945e7e28628efb4eefb093d5310bdb095a608fb1825bb0c7dacd335993cf49096e4858a2c37d9387ba674321eb716390a1ec530ebeb325bcf6a0c9f2a49ca5c7c56d33beacf1729e99c4dea2f4b194b539275ed8444d27cca64a19ee2be4e2677d59e2e878b7c9e26c1ac96352e6355))
(br 161
(br 86
(k 6 11 0x2ed35132a0cb45d98f45065c9e2e1332752e269b2b231e8b09181a294614f8ba3f45425769988fb1c8faee9603b7d4ecb793b0c2cda2609122a57a5151a5143468b1342532af)
(br 96
(k 7 10 0x16f565332b257cfc30c95efeb34b1d62c64e49e976514f5e8db4c8991a72a30c89d854fc0cb4b084f2f4a7a79a245d992427b2de96a678329f2a48d3352cc7ac268999a7c9eb3551273396a98ab33d0c32fb4f3452b2b25b9351a30c6199c4bad5322d50b16e42d6a53d3d3d4ad6345)
(k 8 16 0x29c4daf41c52e49ad44196a5d8492154e9d15644c7b9c4855e8f75549f214939ee36e97931ef7d0e67ad9d3b4091aa92265496ad108d558974f8eb5391354861a053a2ad6a891521fc89aad02678eb31d3612e91c243fd6445efab3a77455aa644d92e25d1a428852aca7212975e84252e4f9c5615a8909b69e9c4999ee95a4f612153a17a27502db3dc85cf5521d4a2a16558af61a55a24849ee054527a47e5a93a7f8918653e74aca1761588eb21296a7b3f17b9e909acc9d332168fa13454cadc4e8d7548ea4686523f83505624cd312c4a95e8d116ea9102bd1a25487230ca9c189d3d9214cd7a71ce93d11f5897a54cb4b2c2485921b3a3f4b10d4f7065397b3fc493f4250d21275c2c1d4b12a57b132269fa66f7b088490954af50a6048fbd48f91f75d2d090d1c194e4253d5ecfd330494ee26858c38fd1532a3)))
(k 8 16 0x4ccb72e8fa42c24f516e939272b89dc24f509359afa66b509a4297d3eab24cd3d7a92129d2b9aa7435ab420879acb147a83fc4cfa44d0a23c93a268bb527a9f42de7e4fd679eacb0913590a135940842c8f9eabb090fe84a2e36e167d44af4147095e96a2ba7d4e8b5689127509d0fa568e45192479408414494b3d5528d27e9689ec2d132ab177a91337a7af248b90a4ee046da26a910f6293a793e8869e493e06b224f3d0b787a4f3b1b69eabb3f4ce129914644d17588b329e6a486aa43d2d24f5d22f3d29f3527a4ae6a55c088b24e29226a90419aa8e8922652d5244d13816a48996a4a8498c85549d12752668b857c866ab2889a1fbdaaa3485a268b8d749eca0fedb21eb724e5aaaa64fa49d3f2661e52b5887d2257b353061f4895e93743f4a2df5fc6d5485cf6b2c1)))))
(br 160
(br 156
(br 88
(k 6 11 0x4353521a56d748bac24acb728e1b6d0da267174552349d32569154d53b59135264ad8ba4e2ed271d6d70b749d325693ac38fd14838a34788f86907434d245c694e8a31a4eaa5)
(br 94
(k 6 9 0x28d590b2a52469992740ec2465231ee8fa98eb15edb28d8e1d72f36c8fa8e6e99103b0909a99174255624e7d24ea5146aec266ea924e36c7ad4d1e10e8abac99c252763927559174bc5ba8e6ea1)
(k 8 14 0x16d28448d8a4fc619746f2a254c8c8f8ba91d2ca8a5648e4f594395928aa72acb728b2718e9b3d49196e5158e67abdee55486a4e548b4b0aea96917a28c531eaa5d23e49ec249e8a45cb755a6e4254b4ad8f652ca2ad61436da285ea7516a2745baa4ad3494b5153715eab15ac7b2903515b249d437d978ab9366badc9994575936c51d6c709d56b0db64b48393a63c8c6195235d6f1f0fa4ec65469910731d0d388a29c63247c97a3f272cb190e2550ea55adcb22dc85146838755b9644d65e6916e616c90d1ae95a5b5123e1471fa8a867f1f631ca33de3eb70cf91a2e9b246b68cb2c684b1eca31c6598edb23ea3a2c643ed4f97c9d322562fc51ace3e93d146790e8ba3c93a2e58eca2fd17a2cdc83a4e8baac91a2e11ea3afe8a9aa7481a2e2fe570d54927087638c79bc7c63c5c31e568fc3542a5)))
(br 161
(br 88
(k 5 9 0x11f22e93aeab095b5920e42eeab091f56d244787311e7520c9230ccf315229921a4b60e5196ea9)
(k 8 15 0x10921aab29ca915627493ad6124f4a78c8b53dd52cb2128fa32a312d425765ac1c8495d4b53349f06425712891faf91f4b5279d90955adc93ad2575031229e8f597c9e32548a316ec72769eb0e12ad1465b923508a35a8b76c93d30cc58c89d146d99a9d4a5a4e1b275545a2465176399e4648fd7c84a4e7524e96cec93aad6e42c93c24639ee6da7b1925ea9659231ef1923267a771f51850a6ebb83863b645453d93a07190c79ec255aa51965bc975758e48d8653d577ba06424979eb1f4ae9630c1cd87174ad1f99861c34a7a0f231d71f9683fcf4f72128fadc52ab240e7a1ae96ad2c25663231b65426928188f31c61aae2f2f93a6491a3e9391727b272568c93d1770993a06c24f4f724e8f1cea61ac85a7ab72132f12742e7aa592d49e5ead28d8e25f1723245d199ea9727558f7146991b76111f51ab66ebd))
(br 131
(br 88
(k 5 9 0x3151f1232deea25d5a2cd6495a468fd2433c9248a649193347dd6578d71771fa294558676a9)
(k 8 16 0x2ac54a56eb3d50917632cb74e92a5a9246294523eeb2be43c25525d156be8b723d5322a96aac922575310954aacbb89091ad44f96e9d8489d8c88f5144990eeb1762757f0926d527116e4ac95adea63acb72ee6e424a1212a955a1416797a66a98aa5a959331d699a76c50eb9aa7633610bf2449b8c8bf54887146cb2eccf84ab497a668ba568c91547d234aea64250b2666da176154d1e5a499a128ca2e95aa42a4c291285564d484a2e95d844793550ab66ebd19627a9d8c9b23ac50d266a136811024786955a44a15e9d41b254cce7a4cd3f9a9034dcac89155cce8a17e2fd3d54ccc99cdca2953358b851d4c84cdc9d9194595895a67752b440a975323c3890a9d8fa945595e2475311685a3d375e885a2ecb2f56a3ac2763e95cfc75947335b93f0ab8aa32eb26d8a99))
(br 171
(k 8 15 0x12726f23434999f71724e2cdd7190fe455525be32a30d145d52628b335e4e31cc33ae3299246939278b9232ce32ad13b8690d0ad84952acd449fc2e46149a998f238c93126719267358b8fb4c54f266b098f3d1668bcbc8ba134b2321a5194094968952bf93b2cafa767b8fb86853cd95462a4250a54909aea641ea998aaba429d484af4accee464fc9a92f4c97a9dc8cf78c858d24a93644aa64408839e89958c2c35e669d92a9797f091325e9379dc664eb7)
(br 151
(br 76
(k 7 12 0x2671747d1526e849455bc978fa2a4248fc54ff511338f8f7868eb32d1f3de2ab71458f8eb8a8b51aecf868cb8baa4525157593361b144e8acaacc72ca63d2431d666b8c3595f76153e122c2aab2d4f8a8a535c6390661a66cb8bc9c4ceea49eca18af71d66397d4ec8c65a9f278a9270c35994e6bcce7b19)
(k 8 15 0x62a1b590fe4e943094642761275922a918a40d6a5094e32c81afd528f0e29a91f8c8cf32cb52fd52a31f6958549c561216e213b712891f3ec84946be62485584519d8fb55adc8a89ed45272de124ad1f2468f8c88754ab46c93a50893ad428d3b19146d9409d4424fe9aa4e48d5248d274ce3213384c9c4cd3b939771922e28a9d9daa59642499a1b5f4ec7daac84a4e755b90321b230e25b9531f4654645c93c246396ed912399a7e93c655aa50fbc48db4292756549ba8c33ed5a0ff1724f192668a87da3e2f7510393a2e8ca1493ab5562a481c541968f54c5c5b6669da5719b09093645594649c7156a448fa858e454b758448e2a81ab66ebd127aca921a3895556721a5f5486baa54647d6e47d5ab1))
(k 8 11 0x23ea92969f8bf8f899afc8793c24a29454d53a62953190d247d524349d90f278489d54cab257458ca94c4923ba95647c4f64f096391924e84a32912ea56a849391542915c4909ba91956aa6a6bd1463de32455094652210b19525a2509d428d334ee3e4ee5a1fc5a952a391855cf4a9a7a87266f7938f795a64317193149ea1252aa62e1b654c5e6a9695310b43d64999a213f334c9533d0f72a62e4cc8784d2c8cafe4e49ca5c365761))))))
(br 154
(br 64
(br 86
(k 7 14 0x52d0722f4313ab0aae24e5d9fc4e9f65098c8d9796e0f48baec85a6f4ba18cb2ecd18389d0d65d93a7912f41c9e8aa44d35928a575ea2947a9273214361d751540c8fa86bb3c945294c232c89d74612271540d231911f3d49b24596244875f91367aa4309ea548b7952f5116a58c8f50339922a83d46b289)
(br 91
(k 7 10 0x1234ac91a1f571864854b432be486c227575175b27921e5d4eb57cc63ad7a50d3d9d956a914355ce2286bd2949dc495f2a438a96ea0faa91567aa8a9d1571a8e2a52f6c31923236483aac90cef1218c90cec85b641e53a5297b19b0875aac87a8695d7c98af6eb59)
(br 81
(k 7 12 0xc38c9cd4b2ec98a8a9d956a90a590a5a1acd78cd8454e463de3357242346b22f6322d4f22ec8b1773325a8fad4a754c1c4852da993a41d5663855d65892e91911fb6a8ad919ea938898dc489a6261b3cbd0c38caaeea1627936440e67131964e9135ec64838a92963287cb6c3430aa5283f9742d4922ea245a9e6b217a2fe064bc4d2345499c7db230ca50fa9d8c899c4ca2c7d1517b0f465532f)
(k 8 13 0x35b0c932b254bac4bbec174916c9122f5528caac638a13698a41959a19592a65e2a759ab8ab464a8aa455a3255d53892e85a97e42ea64e92fa2aa519388a709289157b78bcc9d3fc49134faa41f49d284922745d448a7174f35913a30d4a54c66ea2944ea435925e87897122ab19e3f926b52fe26a913a5295212e4e98a21126b27917629d7a3dd522458a4ec66c2cb2a64e8b5296c21745d94b613c8a73444894ebd0bdb08e2a515638a76323d458de462c646b8bf32e262ec7b1d68fb08d4559963ae5e5890e4917a45d624385dc5c75ad57e710873ea8a3ac8748843d8499dd6321f4a2b5c9bbcaa25d548ab176bd34475aa6176df891223c8892e8c52c475af4937514a5e849448c53cd86b307))))
(br 88
(br 156
(k 7 13 0x485072dc89a8c4dabe67a2e44d17b089b20f6154f022f58154cd22d45adbd53ac95f2a6cf1171752a3c9da0e8b92745f0222c99c1cd290e50a3cad3486911b0728c8bab4a1acaac47ebe29d219da2e226712dc898c38bb049da8ce657c89b3c61c5d1e226ad226a9285574517e30d07478c31773b5b89197661ced462be8bb0d5a9d)
(br 172
(k 7 13 0x48e248a8beb3a1f6124e5796a4e8be50a1f751123462691923455672846dc3e5ea31229b8634ea8a44d0fa1ab444e5e4853ba19672aea62169ed5c44aac1551257cf36121e1a57b534792150d579b8328bf479e4a19a68ac115625e8a2bc47c5e9e44d1515f1719e62d3d1613aa2dccad998eb2b4a323d4e175a3070f249d07456be51676b7)
(k 8 13 0x49c89a2f4513633d1726753399179b91e3453b0719e6091718273a28919b89133d1e4ed0c68a0e41d82296a7ab70725b434bc5ed4c4b60e3045ecbd074894b6147822d230724e7acbc30d8256d0d568910fb0a622ad372742ee8a9b89b2ed3a7107e584aaa392e8f8388f2ac45cdc2ed1445e244b68ab099929e87796091314e2ee8a55a6f0709287cbd4643c8790f31d7c8393b3b5baa487a3e48d1f19e8fcbd465145da8c91a3e0e2aeb89d44bec35f4ed6e11f0721f2f17691d0d5a41c50d7aaf883af55fa9927b0a3ca7a4693a168fcdc95aac97a3e85d158349)))
(br 82
(br 86
(k 7 9 0x1275855722e28d2244d13431664392f2f14321e26224cf8f89b30e2f390fba192f1a3432bcdc42cd134897c643f91997a0e6948869508309aca13ed4344aac364d2508d91b28ccbd07488af186679548d20655a2e679fd128f)
(br 156
(k 7 12 0x3ed1322f4523e25e2ec708d449529d11250aac22cc72751225d5250961274c722ed10aa3f91ad9312a917aa197a3ca9857a328baa4a1558ab32cd12a53a4ccd11a2a92851f070f76c89d5491f50adc679560e29d9d847965b231c4856154d3b3b09e8caad122f4c4aad52a3)
(k 8 15 0xd2549cc89aac4895197a3c48aae666865465ea325e54adc25c91399195589147c1c489968382a57a4399f2f50c5ec1c67a5e44e0f6f4792f2430723343558cb11f2f63e24548145223cc64a9658515186928493aa4795b89108f2fcd23caa60e244ab0449fca997a3c97879a1a8c419a254adca28a92255644d1f072edd46586120e73186973126387334a463213c57a0e8f2769d0614793b194486919f454dc1ed754dd45b88cfc48d28f16e8ba7552711123c87d1cd8954823d3646a248caa4422748993aa9464e2224792a4112754ee2687a8e862a4225b25496f8ca3c99a428ca1ea3978b89e56e113236e2c49171caa44793a2e875a3c9d38a24549e60f61)))
(br 70
(br 78
(k 6 10 0x1a4f5166910a2226b2104f510d8428cb76c91232cd18c9c42acf544952508af478a13460e136a15b8509eb3b2ad4739)
(br 71
(k 7 13 0xd32f069979462c2af25d12bd0a344ab424c57a8cab15e51d74fa232af25c3ca32a310e35ab4ab6183adc457af457d7c29986ab999370695790e61aacad27e2ec11469395ad119e2dc2fab46ba2644e8a98b06e2184292627a92467917169173e9ea2122eb0dc712184ad0bf391ee49174d2a92661cd52518db2dd5ea1)
(k 8 13 0x5fa7ca92845993621d42cb142999864e5a2a318307276285335e8a1afadc3482eab5b21a4b72bc9f15d9da8d82244c168845d83711a55216657946c10ba9c9711a582a911354582d125e908e221e72a139d145e88397e44a8c6b87234aa5820f6a946435a3f490d75956854a8cb711635c391a55251b0445e5e83a86ad2b8a950d2f28cb718268c1ce7372324b87bce4489755219687087549a250ce45d8388b216a9344a15b8912845d22a50ce5461d7190be0fe5f4f07d89862c660e1a6728b13e4e4fa14d223dc9cc4c3ec65d60c31345521579394be4f331432d74b13f338987d93b447ba064b8d92735d25d5e28b394be4e98c5c267132ce72a1899c4c41c5d1997b0d820a4cbd86c110ba491714c878ca448c92734b44aca8461a255aab)))
(br 58
(k 8 15 0xaf11e591a539097146514787f55c64b092f4788f518a32ad6e09394492c1092d1a485911ec0b64486da14702d19c84108f6ca72550a3313cad4349561c51e23e0e0db2a8e28f11e9f057e553b619165c4633ea8c18d1e9ba9ca1a3293a16ab6085c4514789325d8e55156a486326e727d5aa24518ab638c123d12305b227ccb28d371664499651b1ca490b18719609463060eab1c8156bd304c5248f3490fa0e589ae88f206ab5e98b19364a21b2bca92c1156cb0e655c1cd29116e0fa55a2497b64cca4e49d5f49608e244c899ea8f0d257a4e7ab1c3f95e9d917939137aaae72a10439a24924f61a4841166918c8af28c388af34addb232cd9286729d)
(br 155
(k 6 9 0x244598e571227592468c87f5bd5c479034488f2b4a348903525432f09123c9f608915196e3ed5b4309b8c9034b53f54a923aeb307)
(br 71
(k 7 11 0x1467f10ea72b4009273d4579eba110975b887f0ae7a8847adc4e2262c51367f0cb45a667dd4c62aacd2a90fea49b232c1be86ad2432f18b07348ab0fa579ae7ac64a21a54317eb0cbcc111997a86ad41eb2910ba15a2ea46b218c31863acb04619572f0a926e2657c1cfa2ac38a7cad348cb31c90a66ab157537aa2448d1626d6a32e2e32e6653891b5d274c4f5a9834ce434a4e89639271468b29d56a1)
(k 8 13 0x9f153394bd430a94b9134d845a252b4f49b50b2c30d221bd42a3142b708725d823e89b0fa7a95a60a7d120fe8ca7c1b53ec11961aeae4c65ea1ab41ae32a3489135249798256a2443a564d982569467a88b2ec9b93ce542c7053a2c870fe973e84fce52f50c4bb2c458f53dc1c23ab51228c3914660dc4b8996892665b996609a552464b34ac2b47fb0b2c2d58244d5a51d0c3f836a24d95251960919569472f0fe1fe665a9170748889c1c90a2e95d0c5496e839466095b2f07d89a4e8b91390ce542ab))))))))
(br 172
(br 88
(k 8 14 0x2ab210653cd149b96b3d28e98a7aa2a6e24e9ea655f21a98a7aa2ced6f571234ec55b04b8abe9dade4227721a28f52dc93ab6624cd2748e7b4317530561aaa8a45e2a48e7b0722a1e6624848aa645251e4c95a4f537609febe4ccbaac24dd83551834528a47c35312065dcf686514249213ca3c9962891092448f375292486fa87d842288d4f556a2b049eab4635868a8d1a2a7a99938869e4631768a9332ed2b3ecc75f24e8acec8aa656f2f11e23d1a3460e30cfb15f2b4dc23d8657ccd3226ec32955a274d1264619d64551b5f11e25cb54cb146080e943134353327107afade5e5b42bc9d99c55212ba4e845942992de1a90c9e8e28c4399e41cb3b7a3c4c95a5b96b45d555758aa1cdc2dd329d91907574b0abe62936a1a4eab2ae5a9462bcb52cd6f0d25690d14689155ba767739)
(br 94
(br 163
(k 8 12 0x8d214d9226a19961ad5a4860e89196a191324f159793383a444891651a84998a193a42c59194f4a5a47392267dcbc99c1ede4653d2434324e53e2a9ecbc98a7b3925e99c1ea61138accc89cbca5aab274f6c28f12b49d965b9131969ec9d2bb095d24327a184cb2c9898b134ac51afe5e4cca198a4f74ab1c8d219cb1c899f63d53da995146521559132dc65c9cc56392b4853d27a63cbc98adeae27b53266ab839274c53d242ab24e4267ac7a19154853db0a049c8b74c6aa2071918b39aea7b37)
(br 151
(k 8 16 0x40ea256e4e8c96f3d1336dce54b27b491512de2a236423de3228cb71226c9125d674a5a937522ac12b4469b249ca350ce6fa41c4698b1727b1313f8ac9c9dc66deab14e29c7aa32b34c9196088d1331951927264d95b850ecb192cf154c432cada8cf5024e4f514390a73552a244e4e5bc5489cf556525394c4a7d54f529e98c5487a325bcf51f5314945532609465b846a328922a915596516f1516f3d4093908a8c98a36c9ea04937d1198aa0e48515dfb525f22b67132b747d848c8b7a7a564ce265f87f204a17a8a8c64b7d25312625b98b39b28bf0cba797f214c489ce6aa2e31348d5f50c61c6475adc4c88f50c9e7ac728640eca31539aaa7b37)
(k 8 13 0x4c92144ce43f9274c53fab92124e9fcf68630cabd75152870948672c727e4c53fab94f2af194c53da193f304a32dc93a3c93a1290b1e7283d4c44ceb304ad22751212b7132c59c8bb838eb24f7f33d3fa1cdc26d8e31ede52d3da993f27b53ab955b089fa7b6111f5760842d55194f53112e8ca629eb046da62143a52138f9eab68626e99c64a1a7f212669bcf60e31d0711aad3649395d46b0489aa6558cb2b58e9ba84c7ac2a987f2569b3158e9ba667317095df67283921a19192434341caa9212fd5739a98ab3d5552873db094341e6f3b)))
(br 76
(br 156
(k 8 16 0x2cf1514554f72679876e4cf29ef71d65f56a79868dcb0ccf84c9c9b9655451a5558a31c61cae1a1828d156c52de2a2e681aa6bddf551284aae9ccf19e2cdf681c346596e5867a54cc7b2c264f2f226998c345513958759e52f2ae5a95e52a1d0993cec30e6636e6e30d2b137455875f3f8cf32cfb5555f156358de2e98c2d5577d857b0cab959fe4e2be5795ac3469271560656ac36283fad4ad2bc61a9430d8e5a95f2b20662cdd37171866293fd3a2e678eb5ed5d45c1956b53479672ccdcabccf4bc4dc54a199f090ad2d47d91eaf4d98b17638c333d512dc8b99f433166e2dd151966296f7d1513f96ea516e57a353b23)
(br 158
(k 7 12 0x12349c27f0b51d3b93a5622685c9d83611179390b608fb2573b5bd5c32cc151d3b9390b9590f4fcbdc9e4743137608d75bc1c81a2a2b4c3a889740e8635c73214974563256d2321497247155b95b2fa9d27e544b7454c1beaac7db1a23cfbd78b36a732aba2a5bd846587b59b1c6162687d164f2f)
(k 8 14 0x1432872f2ca166ab2de8f31e5f271f650d576592750ccb9196f0cb2aca55a891353995d586a7c9e5f0d029d854316757332abade4e43e5630c3fd7c89b14b70c56bd57b0b0a5d56bb98b368c9e5e2de468a19fc8d196b787cbca1a6f1784d14879232df37ab8b79ef2f4dea213760d84528915696f4322e9bd5c50d1e2cd563ad8f2f9384e9235bd3f609cc3c9828513a977a831d5393a5616f37859338b8f71d72791d0c54e6654e5654d4793a6f570c1998eb9bc1eba4fd171822de0f6f40cb5a0f5d16f575829da8e8bcdc659832b0b3b0a862b6ae244c18ba8f27a2c64a4a569da2e44c7dc9d2b45ec24649fd448cb049fa8e27676b7ab92b8384798ead212229474ed4fbe91a9d1275591ec11136294f2ce4e5bd5495acead8a1a7d465f15)))
(k 8 14 0x2dcd91e42de8a2ae93091ea3c917515231916f3121a24493a0f458ca62156693649ea2485aaa91c488bd1424489aaa8b21123194c6ea5d109196858ba89aa8891e61a436920b74088d48c249381a9b33b5ba0e79a29271173c9571ad148924e32e8a918c92b25e17597279ed843f96e2dc79226da26f074bc4089b44d86aa55d43142b716f2f8685ba049b92745e5f658c9375a59936497927cc8a4d124e9bc2493e245b9b249d122dcf3619e92726ca322f2f1f6b798a14ba91221411343488f327b2927a491722e93c668a2dc7f23291aec8c8524eda245e128525c598afa1c9e7a0c73cd953d98ab45b87223c51a752706b9dadcb224690a8cb6a74afa468b9fc9da0e9b1176588b56c9d12234839a489a0e896c82d64e4db2c31e2e84ab4679970721a9dadd4339))))
(br 88
(k 8 14 0x23c60d56932113249d524cd2fb49074be933d2ba24f3d5570248edb392429ea5aa284b5332321f4725b3b25a4866ea2b06ae5544868e5a67691cb4909179b9534de46296673d838759ea4868e54d0d918815a6772d2d258677451453c9533124648d5248499246a9c493145ed33d24749a19573065ed0cc52dc50e7a7914396a7a8925a8fa1b491133065a5f4a52f67a1c48bb0662a90693d65a5b67a2368a9997dc448c2a61a1f695c368e4c646b7ab91522f3d83889b1249e8e54e472d0c1b488f2dd52a4cc44c8992a712b4cf6864b4968175232d4f545b0a6452a5aa292d516e254d0d11e7dea662a92269e88aa6ea99890f2dcc52a68b69246246992468f24eb786d265e44c732ac28e5e8b889ac32f2471747db45191345d1ea522e45caba991345e6f3112f4ee2636d2f51e3e24c81a3c305b6ab287378bd167365)
(br 94
(br 184
(k 8 15 0x4f51923c4cb1c98931213375b93131d83572a64866f071328489b3048f1b242aea4c95a81a98a3525194258e44d494c66f432ba54ceb246a5a67139692d90899c1c89d0d619ec2c4c96e4850283aae41d565ac8ca4343263579b8d9153192329ec86c33b26655913a998e54cb4a7aa4a5b3725aab8391948c4f5035326641e5a90cdc8caac90a62969219eb1e864b49892d40d4c96a1699a26c7ab8839824651321b0d1c1527acf6264f6c6848fb57e6248c9ea466da6454b0484a1eb7146ba90942889cf52d4c9154b55a810f54c5096dab655d96546963ddf68fa995141cf74851926696c4d563ec892aa9ec55190ea9da7a456ab13b09312134353c75a9298c7cbf12da898a8cc4d8e085264c353ea31559498a43551d689cb48acf66f2f)
(br 178
(br 64
(k 7 11 0x12f2125bd4449ca742451a665e25e99ab8ad30ca53d509a1c64465074892fc89915a78a31f62035464a92ea444156881c4c50e273b2270bb0cb44be4eb49692a5095b63249c54db493c242de4ef5b0cf49192f50ea650e6e31c45ede45ea65d13da9a161331)
(br 155
(k 7 9 0x97a7b195248bce4245867d9318b89cb0cfb45ca3b90c11eb2345e7248eae44c9caac8f83e8483943a394f97a2e2268bce489a33432a28ccbce620693a9497a449cbd51e30d572274342cb0d1c44e73174bd8e99)
(br 71
(k 7 13 0x1274b53147c9c93993a1e8f8898ccbc2267298c5c93c2c84a5a8fa624251340cfb97a164e62e22691ce52d24f3d4c742210fa388a3609194242470997a634948909508ad41c2e9f72f4494455e26838b0ce481cf54b3de4e41e5a8f9278588ca3f398b89394749c52b0d8e44d4b3dd75a9ce489aa72d0c7529eb3d9191f4f489ce51952450d96ada967d90f6dd4c8ba0649d0389d84658a56db1e5e99)
(k 8 14 0x14260919519095b989108b728893a7b4924e9ec65332f14b5253d97d84ae87148e5a42692989235767b4314a93a2644d099795d1d67a94a84a6646264cb8bce48393189a329e92720f1329f199793d4c62e859394ac93a631512319a39132137d36cb71868490714713467134742c626729ec5f7219695a5b6141c89913a38ad8bce7421eac12324be929114aa115a4660e8928aac4667a989272b4c11275291384a667252451942226619f489a4ea52cf094cce4b7a62a5a7f571134f77222739464b6cf533439191324f3d85889d84939279ea63432122ce8ca662628e3f39a391728ca12123051250e244894628d425121232c9728e2641a665ec7))))
(br 158
(k 8 14 0xe2892846088f558c74f8d9528ab11f5311e60cdd5230491d2493a46a3ce5422949ca847d8c363aa68f14a4e542ab302b4a9337569a49394342d3b20e95d1c449eb2f55889b093945483a76a3c85194aea6224a124f0b22695d1c449432f63e2462485d8434b04ad41cb394a91a8f394488f20e9caac83cdd5255c99c1c95a473950e8487a4622649eb68aa0f2f207471179ca33230f797a662a4f591d4c93d851e50d2b4cc4e68723273471b651cbd8e29f1751d6155d071864654a7acbe6e9918ea9aae426c24ed6128f575b95321e2654a7aadb513131922f6924f61978c4c8440d569bda497aceaad860e1c5611896cad36d3d68681)
(k 7 11 0x16113284a4248c34c86eb49081a393b5845b8eb4ecfba90c754eea266c3092d3819c90921389106508a329d1e5ba049d8c75854f97939c0847a9f2f48a66a3151438c84cc669223f4748cab913a995791a77a915791923a3a77099cd744bec2c0841e464de8e5865ed9089ba8999a583499098114250d32a52ef6d30230499478a55b58f2315f44c5fc9d4a2dcc7b6cbc5b52755cee7355))))
(br 156
(k 8 14 0x49b1d325acfe46d44a922661ad6c388f2ad0784c646388f2acc74ca3244e132714b2dd8e9ba8b1f10963a6e4dcc7678898e7371368c913619d654e4e26c5bdccc384b1c6191f1fcc32b58e31d9e8f4cc8c49cf7478fb4651f6390929ca1b1d9e18e81c644ca13275593747ebf4720689893a668a20f191531355cec558a156a0e74483a3c47ab4a213654b2d072b7421b2c311e55ad447a32116c3515094d89b1f655cf52f93b1d3317)
(br 131
(k 5 8 0x2ee3f452869ba9217737a2c642dec2265474be8a2771955a6f2d2c254d45399174789955a6f3d)
(br 151
(k 8 12 0xb8dd463d8432e4e99048c9d330d2d2a4889d4438d0cb784d1428d5219648c24b88cf2ed02a938989364ba147094288156cc4879172270922e7fa19095b867c3cb491f1748d5227644ef69fd8481cc481d264f3d22644d519396e58487aa3271fcb0a3eb7c4989545273127f44961226a7e255249d0f6c87f43d0d47ed32d24e49d023dee25bcf71d7274c90f11e63c9e9255c50d5663c9e7a244a7a146194ead1864b851a471256a64c3d865b19)
(k 8 12 0x12711e61d8f232631728b3b10d93a3e98a57470f74668aa490b9e913968b395d848c919a992da29474c51e48d8e4b53186d5c8fa469d90bb092727a8ca570b21e95d1c51e5a98c8eaeb728a989b64c45ad1deea59274c52b48e7a4dd1f16a8fc2c3a92d6792d4cc8c30d0d43e5a91a628fced464b44ae5a4667b4723e6d9ee49e7b3b14929f2d4f5322f33118f2d5253d3aa77235b9270c74de2e9dd15492262067691cb48ba473d10f3ccc55b43))))))))))))⟩

set_option maxHeartbeats 4000000 in
theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.H1 := by
  intro c hr hb p hp h111 h126 earlier h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  have edge : c 110 = true ∧ c 127 = false := earlier 0 (by decide)
  obtain ⟨F, hF, hc⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · have closed : ClosedState 0 238 (0x10044000000000000000000000000000, 0xc1108000000000000000000000000000) := (br 136 bundle0.1 (br 146 bundle0.2.1 (br 156 bundle0.2.2.1 (br 86 bundle0.2.2.2.1 (br 76 bundle0.2.2.2.2 bundle1.1)))))
    refine use ([(110, true), (127, false), (111, false), (126, false)] ++ [(120, false), (116, false), (114, true), (124, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [edge.1, edge.2, h111, h126]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x10500044000000000000000000000000000, 0x800080d1108001000000000000000000000000) := bundle1.2.1
    refine use ([(110, true), (127, false), (111, false), (126, false)] ++ [(120, false), (116, false), (114, true), (124, false), (128, true), (130, true), (96, false), (151, false), (136, true), (135, false)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [edge.1, edge.2, h111, h126]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x500044000000000000000000000000000, 0x800108d1108001000000000000000000000000) := bundle1.2.2.1
    refine use ([(110, true), (127, false), (111, false), (126, false)] ++ [(120, false), (116, false), (114, true), (124, false), (128, true), (130, true), (96, false), (151, false), (136, false), (131, false)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [edge.1, edge.2, h111, h126]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x1000c4000000000000000000000000000, 0x4d1108000000000000000000000000000) := bundle1.2.2.2
    refine use ([(110, true), (127, false), (111, false), (126, false)] ++ [(120, false), (116, false), (114, true), (124, false), (128, true), (130, false), (115, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [edge.1, edge.2, h111, h126]
    · exact hc q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.H1 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1.result
