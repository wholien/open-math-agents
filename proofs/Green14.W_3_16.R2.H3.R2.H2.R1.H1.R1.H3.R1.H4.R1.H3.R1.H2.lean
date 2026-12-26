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
namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2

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
lemma pow_dbl (n : Nat) : 2 ^ (480 * 2 ^ (n + 1)) = 2 ^ (480 * 2 ^ n) * 2 ^ (480 * 2 ^ n) := by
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
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 480 n))
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 480 n = 480 * 2 ^ n := by
  change 480 <<< n = 480 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 480) : tiles n m < 2 ^ (480 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (480 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 480 * (2 ^ n * 2) = 480 * 2 ^ n + 480 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 480) (hj : j < 2 ^ n) (hx : x < 480) :
    Bit (tiles n m) (480 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 480 * j + x < 480 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 480 * 2 ^ n ≤ 480 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (480 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 480 * j + x - 480 * 2 ^ n = 480 * (j - 2 ^ n) + x by omega]
      exact ih hh
def AtBit (j m x : Nat) : Prop := Bit m (480 * j + x)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 480 → ¬ AtBit j m x
lemma low_lt_480 {N : Nat} (hN : N ≤ 238) : low N < 2 ^ 480 := by
  change (1 <<< N) - 1 < 2 ^ 480
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 238 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 238 < 2 ^ 480 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega
lemma masked_M (N g : Nat) (hN : N ≤ 238) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_480 hN) hj hhi).mp h)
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
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 242)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (480 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 242)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 480 * j + x - k = 480 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 480 * (j' + 1) + x - k = 480 * j' + (480 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (480 + x - k) (by omega) (by omega) (by omega) hb)
lemma rawR_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 242)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftRight m k) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (480 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp h
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma rawL_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 242)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftLeft m k) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp h
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 480 * j + x - k = 480 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 480 * (j' + 1) + x - k = 480 * j' + (480 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (480 + x - k) (by omega) (by omega) (by omega) hb)
def force3 (_M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (Nat.shiftRight r d) (Nat.shiftRight r d2))
                   (Nat.shiftLeft (Nat.land r (Nat.shiftRight r d2)) d))
          (Nat.shiftLeft (Nat.land r (Nat.shiftRight r d)) d2)
lemma force3_sound {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : 2 * d ≤ 242)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 (tiles g (low N)) d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨ha, hb⟩ := bit_and.mp h1
      obtain ⟨hx1, hr1⟩ := rawR_at hN hj hx (by omega) hmr ha
      obtain ⟨hx2, hr2⟩ := rawR_at hN hj hx hd' hmr hb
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
    · obtain ⟨hdx, h'⟩ := rawL_at hN hj hx (by omega) (masked_and_left hmr) h2
      obtain ⟨hr0, hb2⟩ := bit_and.mp h'
      obtain ⟨hx2, hr2⟩ := rawR_at hN hj (by omega) hd' hmr hb2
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
  · obtain ⟨hdx, h'⟩ := rawL_at hN hj hx hd' (masked_and_left hmr) h3
    obtain ⟨hr0, hb1⟩ := bit_and.mp h'
    obtain ⟨hx1, hr1⟩ := rawR_at hN hj (by omega) (by omega) hmr hb1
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
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 242) (hmb : Masked N g b)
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
    Need N c j d 16 (shR1 (tiles g (low N)) (15 * d) (tiles g (low N))) := by
  intro x hx h
  obtain ⟨hx1, _⟩ := shR1_at hN hj hx (by omega) (masked_M N g hN) h
  refine ⟨hx1, ?_⟩
  by_contra hno
  push Not at hno
  apply hn; left
  refine ⟨false, x, d, hd, by simpa using hx1, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))
lemma need_left {N : Nat} (hN : N ≤ 238) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 242) (hmr : Masked N g r)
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
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 242) (hmst : Masked N g st)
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
    (hj : j < 2 ^ g) (hd : d ≤ 242) (hmst : Masked N g st) (hmb : Masked N g b)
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
  let st16 := shR1 M (15 * d) M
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
  let st16 := shR1 M (15 * d) M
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
    s.1 < 2 ^ (480 * 2 ^ g) ∧ s.2 < 2 ^ (480 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step e g (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (480 * 2 ^ g) := tiles_bound g (low_lt_480 hN)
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
    have h1 : tiles n 1 < 2 ^ (480 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 238) < 2 ^ (480 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (480 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (480 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 238)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 238)) (480 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 238) + tiles n (Nat.shiftLeft 1 238) * 2 ^ (480 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)
def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 238)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))
lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1
lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (480 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (480 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (480 * 2 ^ n)) * 2 ^ (480 * 2 ^ n) := by
  set S := 480 * 2 ^ n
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
lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 480) (hx : x < 2 ^ (480 * 2 ^ g))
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
    set S := 480 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (480 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 480 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (480 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 480 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 480 * j := Nat.mul_le_mul_left 480 (by omega)
      have hle : S ≤ 480 * j + y := by omega
      have hle2 : S ≤ 480 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 480 * j + y - S = 480 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 480 * j + z - S = 480 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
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
    Masked N g mask ∧ mask < 2 ^ (480 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let x := Nat.land M (pool g M s)
  have hMlt : M < 2 ^ (480 * 2 ^ g) := tiles_bound g (low_lt_480 hN)
  have hx : x < 2 ^ (480 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  refine ⟨?_, lt_of_le_of_lt Nat.and_le_left hx, ?_⟩
  · intro j w hj hlo hhi h
    exact masked_M N g hN j w hj hlo hhi (bit_and.mp (firstPerLane_sub h)).1
  · intro j y z hj hy hz hby hbz
    exact firstPerLane_uniq (by omega) hx hj hy hz hby hbz

def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 480 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma splitLanes_sound {N g : Nat} (hN : N ≤ 238) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (480 * 2 ^ g)) (h2lt : s.2 < 2 ^ (480 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 480 * 2 ^ g
  have hoff : Nat.shiftLeft 480 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 480 g)) < 2 ^ (480 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 480 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 480 g)) < 2 ^ (480 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 480 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 480 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 480 * k := Nat.mul_le_mul_left 480 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 480 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 480 * k + x - off = 480 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 480 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 480 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 480 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 480 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 480 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 480 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 480 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 480 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (480 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 480 * (j + 2 ^ g) + x - off = 480 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 480 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 480 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (480 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 480 * (j + 2 ^ g) + x - off = 480 * j + x by rw [Nat.mul_add]; omega]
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
      let off := Nat.mul 480 l.size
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
          have hlt : 480 * j + x < 480 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 480 * j + x < 480 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 480 * l.size ≤ 480 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 480 * (l.size + j) + x - 480 * l.size = 480 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 480 * l.size ≤ 480 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 480 * (l.size + j) + x - 480 * l.size = 480 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩
def ClosedState (e N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal e N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (480 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (480 * off))) (480 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 480 * (k + off) - 480 * off = 480 * k by rw [Nat.mul_add]; omega]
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
        let off := Nat.shiftLeft 480 g
        let keep := low off
        let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
        let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
        ⟨Nat.add l.count r.count, joinBits (Nat.mul 480 l.count) l.red r.red,
          joinBits (Nat.mul 480 l.count) l.blue r.blue⟩

private lemma nonzero_mask {a i : Nat} (h : Bit a i) : Nat.beq a 0 = false := by
  cases e : Nat.beq a 0 with
  | false => rfl
  | true =>
    have hz := Nat.beq_eq.mp e
    simp [hz, Bit] at h

private lemma compact_cover {c : Nat → Bool} :
    ∀ (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → Bit a (480 * j) →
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
    let off := Nat.shiftLeft 480 g
    let keep := low off
    let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
    let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
    have hoff : off = 480 * 2 ^ g := tiles_shift_eq g
    rw [compact, nonzero_mask ha]
    cases hfull : Nat.beq a (tiles (g + 1) 1)
    case true =>
      refine ⟨j, ?_, hr, hb⟩
      change j < (1 : Nat) <<< (g + 1)
      simpa only [Nat.shiftLeft_eq, one_mul] using hj
    change ∃ k < l.count + r.count, Fact 238 c true k (joinBits (480*l.count) l.red r.red) ∧
      Fact 238 c false k (joinBits (480*l.count) l.blue r.blue)
    by_cases hleft : j < 2 ^ g
    · have ha' : Bit (Nat.land a keep) (480*j) := bit_and.mpr ⟨ha, bit_low.mpr (by omega)⟩
      obtain ⟨k,hk,hfr,hfb⟩ :=
        ih _ (Nat.land s.1 keep, Nat.land s.2 keep) j hleft ha' (fact_and_left hr) (fact_and_left hb)
      change k < l.count at hk
      refine ⟨k, by omega, ?_, ?_⟩
      · intro x hx h
        exact hfr x hx ((join_lo (by omega : 480*k+x < 480*l.count)).mp h)
      · intro x hx h
        exact hfb x hx ((join_lo (by omega : 480*k+x < 480*l.count)).mp h)
    · let j' := j - 2 ^ g
      have hj' : j' < 2 ^ g := by
        rw [Nat.pow_succ] at hj
        dsimp [j']
        omega
      have hshift (x : Nat) : 480*j' + x + off = 480*j + x := by
        dsimp [j']
        omega
      have ha' : Bit (Nat.shiftRight a off) (480*j') :=
        bit_down.mpr (by simpa only [Nat.add_zero] using (hshift 0).symm ▸ ha)
      have shiftFact {v : Bool} {m : Nat} (hf : Fact 238 c v j m) :
          Fact 238 c v j' (Nat.shiftRight m off) := by
        intro x hx h
        have hx' := bit_down.mp h
        change Bit m (480*j'+x+off) at hx'
        rw [hshift] at hx'
        exact hf x hx hx'
      obtain ⟨k,hk,hfr,hfb⟩ := ih _ (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off) j' hj' ha'
        (shiftFact hr) (shiftFact hb)
      change k < r.count at hk
      refine ⟨l.count+k, by omega, ?_, ?_⟩
      · intro x hx h
        have hc := (join_hi (by omega : 480*l.count ≤ 480*(l.count+k)+x)).mp h
        exact hfr x hx (by
          change Bit r.red (480*(l.count+k)+x-480*l.count) at hc
          rwa [show 480*(l.count+k)+x-480*l.count = 480*k+x by omega] at hc)
      · intro x hx h
        have hc := (join_hi (by omega : 480*l.count ≤ 480*(l.count+k)+x)).mp h
        exact hfb x hx (by
          change Bit r.blue (480*(l.count+k)+x-480*l.count) at hc
          rwa [show 480*(l.count+k)+x-480*l.count = 480*k+x by omega] at hc)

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

private def active (g n : Nat) : Nat := Nat.land (tiles g 1) (low (Nat.mul 480 n))

private lemma active_bit {g n j : Nat} (hj : j < 2 ^ g) (hn : j < n) :
    Bit (active g n) (480*j) := by
  refine bit_and.mpr ⟨?_, bit_low.mpr (Nat.mul_lt_mul_of_pos_left hn (by decide : 0 < 480))⟩
  exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 480)).mpr
    (by simp [Bit] : Bit 1 0)

private def unresolved (a : Nat) (s : Nat × Nat) : Nat :=
  Nat.land a (Nat.xor a (diffuse 8 (Nat.land s.1 s.2)))

private lemma unresolved_bit {g j c a s} (hj : j < 2 ^ g) (hs : StateOk 238 g j c s)
    (ha : Bit a (480 * j)) : Bit (unresolved a s) (480 * j) := by
  apply bit_and.mpr
  refine ⟨ha, ?_⟩
  unfold Bit
  rw [testBit_xor', show a.testBit (480 * j) = true from ha]
  cases eq : (diffuse 8 (Nat.land s.1 s.2)).testBit (480 * j) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨x, hx, hb⟩ := (diffuse_bit 8 (Nat.land s.1 s.2) (480 * j)).mp eq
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
  have hM := tiles_bound g (low_lt_480 (by decide : 238 ≤ 238))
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
      trail tail (Nat.add g' 1) (Nat.lor u (Nat.shiftLeft u (Nat.shiftLeft 480 g')))
        (splitLanes g' (tiles g' (low 238)) (clipped g' z.red z.blue))

private lemma trail_sound {c : Nat → Bool} (hn : ¬ Goal 0 238 c) :
    ∀ (rounds : List Nat) (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → StateOk 238 g j c s → Bit a (480 * j) →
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
    have ha' : Bit a' (480 * j) := unresolved_bit hj ht ha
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
    ClosedState 0 238 (0xd00044000000000000000000000000000, 0x800100d1108001000000000000000000000000) ∧
    ClosedState 0 238 (0x20044000000000000000000000000000, 0x10015d1108000000000000000000000000000) ∧
    ClosedState 0 238 (0x200044000000000000000000000000000, 0x15fd108000000000000000000000000000) :=
  ⟨(br 147
(br 85
(k 7 13 0x2c9218c9621f48b46522116a9a47591a7192473944853f03354f53950552bd14a1a42c9af194084d9fc3f92e9f4c84fa748525d122a6a0d153354b2c549122a50a266cb31d321a24cccc6bd0d6e50d9e4d53d0d5391228518e65a6646af10a5d4ad348cf48c6397a27d97539c8cf32d1233ca0b2d520fe3a94e214a51992ac70fe4293348d5ecb4ca844cece958d7a9a7e1d6bf35ccb4f85049f99b2d5f3b)
(k 8 14 0x16b45a825794ea113621d7657aa4a089b53ab414ea127d8e5f899a82bf2b4918e663abd9618ead2bd162fd3642c41a86a72773310250953415da9453ca79ea72a08a7a82539165db3e6e2949193e9913e9109f48e7248d32a16394122ca727aa0a430b21643cecaca4323408ad15f23226919238da6c9193ebb0d74c94f0b47af49d91b41941b191b1329d9189d283459993b5acbf35cc72b22fed69dccd437585e95a264af652365dcb5d968a8d2667b0c74ccfab68c7586b22be8b41698a1344a1a9c8b2568da764ed06698c7b1a87410af3d91a4ee824fccd765054528a6c9e4509456cd6429682a92b252a6a9e843b4d33a2a66162742f6323ca0453d414ce724ccf2a1196639ae994dadc4ee8a9a961449355153d06a34ce341548b74c9414cc9929e72b1))
(br 87
(br 71
(k 6 10 0x52c758ab69d0c34cbb5ba2e1ce2da6f194851755ccc45d4a498e79ac4c55aca3d899468e335d6323)
(br 85
(k 7 14 0x2f5892491748e9a48c8b28a9dc5ca28cb9dccd4f14b4ae8aa7a77419c94f26f3b42aa454a72518f6b1135349412c466a3499959335452962ea08e4a18cb31e6a699c861196692348554a8424946124f6464692a50a9108b3449234c45d75339c85494252ce5965189baf4752944e9a50a891ae2dda245d236389dcd48a84f9f4a18bccd2b48d9699)
(k 8 13 0x28e4556f332768993b8ccd45b8cd53e8f212724e59a267354f69e4cc2c666aece677232569ea82738a92656e50d3352ceb22ebb1399aa67135884ed4a2356f19485c6256b739d6b0d75d9a665c5c3dd76718b765cece74512167a765b93b918eb163790de9196e7d2462dcb15dd0cca2dd3b26c89a76bb28ce7370a091aa90e73ea8aa128a32cfa6ba656e4ec99c5c9ac8cb7334bf112bb52854a733327254c5c9958a7489a564cd2b5b8cb44e2e27b651ec9ba7a9ca7e46c7)))
(br 102
(k 8 13 0x4ed374cc2b4e354e769ba5615aab2de6749544a6840ccd570ad34a86b22b21c8d2910d2b1286922b4b144c8412254d24b72b2214ada4a96662675747e7e0d28f50c67d5e6e565519dc64595478f8afd245962ea19b85b99769143592a749958b72949f2845bc7c27ea749998bb2925d8a75fa94ab10254adcb4a92b19dd145297e23d5a276775887716e53d5652b2c32c775b9633b5495d53d3313646d7c528a7588631fcb15595b432a499d454339)
(br 157
(k 8 14 0x26c28e8a4e636a52663793eab2c48d93339cf728a878a4a82a94e666cb5285293a7d236a14d89d0838da148b11b3e916a36badc539a2364d19f88d93aa58f91322e38e6653a949b4faec5a46f43e7a4653da48ae9bcada095d57d3f9c95f0a55b94f3f08d2248521d7651a7dc632cd7204e3a991bb088da72999bc518df3f13f9aa6691a7d5655c8daaf5f43c9f9baf48d8a98c845ccece1525bc6eaa556261b6739ad362a5594e468a2e8da46344812c4b37927289a2e91d5468a822ee67670a32ee8b1f5288fd05aebf)
(br 107
(k 7 12 0x13f1433916f34cc752e6a14a8917663a84b19c8a1aecd346e7f1709d29452a24912866a2855d9ca2c9ea72525395093e11648af4c75589cab29d1354ea049ca856e45d634f09d24450d65499a828ab78da84b19cd049191b9c88b25d4223d3e32d565892327f3523691ce56e99)
(br 82
(k 8 15 0x1f49ca8650ce641926a719663a2c2ad7a659495fccca0a7a4cd419cc6c49aae27d766585596e4fccd7f19266a0cac4cd22a895117e27d8f334fe6a29a56b6230ccc6397665a2c999e957364c717a991cea3ccc638a1df4a1d857b4f9cc4c8f8734b9461bd5625753135a592e934cd39292265494e54228e3ead139508b3c65214ae92ab63822e66485174ac9f6f1968f9ce38ca3c0899c651747d2bb79cc8f99668a5c4ad9667aa44cd962858f395b9393456258c4e6ae7f47c71a7d3f15722cfe9fdac71871b6686a727e32cc78f91f4fcccb092b2a69a56a73415d848c6499a56a94e48c9a24cd3954912cb16244a4c99d24999124cd52a4c7d7f45)
(k 8 14 0xa35ecdc3eacf4704fddd4f245595ed0cb69264f8bb2fd5628e7d5b426693595bccc9a8855d89f2ad374fd7e658a7266a19228b569322dcab16f3517f374ec64365414f4a1d257a638a693f2fed6a3adcab99828e992856e559f45fd16731b26e52d354dc9cde42867e54e6f6b5389c95f9baf4cb142c7a78ad196a11021f5125094948af448ac667212a63e942a18b7998a3af457e2a87adeba4fe832b14b46d335589927c1f532429261154c89b9ccd542ab6381f542cf1429f142ab5d8692749993b5511699a3d7e09f48ccd551599b95999cf45ad16a793253c8b2de998791722c99a58b6de559998892a4995667f350bca654f0a145933a9349a12baa7e24991174ca9f813e850a6c509333550eb3395e85e92650cd545302a2ce56313))))))),
    (br 148
(br 134
(br 100
(br 156
(k 7 14 0x1272e260b65b92823dce7498c728e762fa7150454912d12e69db044cca3b9a76b157851a3499255971d08d5785ba36c21cea34489313254abccb4eda35916960962276c12f2b15070a0aa3ed3d5f33b4b1e63dce751a25912969d926799463051a549274fd6361be8499966cb0541a6e044e94351889a3b736052624e1f56ed1266b15055e31c39d2f5b8f7a1a8e76b92762a54349d5ea5)
(k 8 13 0x1375798f2518f6b18e3dcc7b7ac74318e79ad6a1820d4d50d5eb709344cfa5354357b0450ed26cb2def4b0cb2dd4d173437b8b92dca6a262de9e2de76af978b72cc53d1d4ed6289abdde286af63ccc52d825489dabc54d5f250a9d2d5ec1778af5242bac3469532f0934d8fa52d152a55ec11a13449d468fecbaf9612c481628978ef3b1463e90e5c9369332caea2a24d52af5bc3ca49ce2aac35798d3453229ad113a2749e4cd0f3d87753d859615f2f1369d9962c55f430c77393157d356e1f49b0ef494eccb2baa68832de862aa7d4c55d97abd83270875792f4c89336497abd1e4949dcbc57d0d4621ca512743946af6583eb03674bc9393b49d31a5a6c97abd833f))
(br 84
(k 7 11 0x12f19692a864fd2797aac25e2e5385cb4ccb2ce1e13f5a4b63fc5c58c3c60962a0a632f57bcc2be1e9b8a5a1eb2a4c4bec268b2c8792f50e9616c5d9fceb9ca4eaf0afa7a4f2d8b89da9497b5c4be66b985adc6888e8eb3c94689d8596226cb28e8605bb45325d05ad65637d151345331d19621c7d475a28d9c8579773913b9cd2cbd8fe5ac9c57cfe5ee7)
(br 104
(k 7 13 0x96a5e99304cb48cac94a9d92665c742ad8f0b07f1bc9351d728e83fabc58aac93aceb22acb56588eabe4ed373907b4ed379c94f96a969fd0d4627f5f09d4787f4cc9e5ee712e4fdce5461ef31ce2ca934b463b9d7212d9790e58c5c97b9d5e15e659cf3943e3a5a55123a6197339ac8e79889ccb4cb0b1a1abc43b0c4bd0a65c2c1fcb558b9e4e3dc939624b5325a9247bb04a1d4479ce676b7)
(br 96
(br 121
(k 6 13 0xa7aa76f58e7296abc5793f4b4fc5bcdc2be9e98a76ef09350d5f2f1de59d3611a4c9f5312e6a260c57d2d6f0f)
(k 8 14 0x51c4da869309328cb159ea24d8afa349b50e962c672254b193c74a1a9a4fecf2312a5194d1271328d2f5593b4b4619a449c75630b26e9393997ace9192f52c878b0972a1c754fa590fb2a4c469324c51d234995892a52d3949e5eaf29697cb62e2671d14b4cd7349a934f25b270f7b0a8697cee16b709327d0a24d2a2bc57946278f69f24c27a56ab44893126b51265c9f40ff434d9262bd2e24d3e851864792e498c755949286af2ad3e893489da9289286c09493c8934eca1d25126912649c4f1ed2b448f224caf4ac7450d3647a76498933c9434bd2b315889989b8793343eca931ee87a4e92a5ea1cec55b2c5ccb50224f554956b24f2f12797a879525a628c71fd0a2148250c449364f5049dcacbab90af3592742c9295651a6d124991309f273f9f532db))
(br 88
(k 8 15 0x4752691ab2af1595796a2bd72d315e2bce23db0c578af61aec4bda627297a1ec56d92f43d8685814e4da358759177312725389ba0ae5cea3091abe4a25caf9783b93731475461fc97d3c9b2257223ac342d768f2e2a0896a721d23479a4b51ac887a4e3a4749ca5b596286124b511861b5ae4ece572992564e51775893a1e8b28c974d8eb49d0e49c87bcc43ceba7a4f17578a3272eb1814ad2f4dd3b9c8a596abc5792696c3c5655e29a4cabe5e22eafa18196f6af9cc9d8652c2769257c9c99c9457cbc20c934cd5e4e89ba574b3ad3351ce5ae127a6a5e49e864dd2f49e72952e48ba0c619e685ceca6ac3491398ba5e9316197a86296732d699154e457c9d2d25e9cb5c499063bb4d76b7)
(k 8 15 0x18e9923ca31461a451a056a1a48d2053a0fa71146812b3514cb0c266a24bccb40a62ab04f1ed327988f28cf3132519e773448b752d0f25ea1e0c5bb4e9e2dc5196f433cd254d8b73cc959124ed3725132a19e692dc5024e52524a2756e2bce729f5b799c461156798b7174e20e751a24a31d16e929e68109b4ad6ea6949928314d7c18f653a56e724e54c9f9d92657a5adb9c8c379a66a24bca32dcf30b7a19e697d3c799465ba6c5356e79cae6228d2f16e4fdceb2a76266b72655f2b1b636c6dced374ad6e4fe9a36c85a56a3a189fa56a37989cd2cb4cb65f4f1b67b8f34946dce4d249539b88fe55a6e82b9))))))
(br 142
(br 104
(br 133
(k 6 11 0x519772d544b3a7aacc9c4793e73a1f4b2c33313d5b9274cd3e44ca34f6c2c126658d51b0951b5b2c31cbb96a9626ec73be67432de5d97b182c7102b5938c739c60c9e96205733be674d)
(br 100
(k 6 9 0x52559544a897959551ce9c454aa3612868da5e991266594639e362bc57a3c57adc57b2e2e545658ace49c899898cb39e374d)
(k 8 16 0x126bb21e8f1a677a1e9712d52d2716ad38b8d332cb387a7c9387f87897cb4b3c548f9fc1c4751a4814a91a12e8726d6a21c4790e6923552bb23625499368873f9395a887a2a4c4b95249d5e23e972bcda2b32d3cc23c935790ebb3f9274e56a87ac62eb70bb49858a4cb2d6458a955e658b726c204a55b932d39695915f2f1973da295b32c2c6b252abe4e13657aec438af4aa4c57ac6962ecd3146c71766998f2d1774518f4b8984ad2ca32c62a25ca330444b2c589132f87897adcc70a356d435bcb44bd6e87d24cb8db0c4a82669925547153f8b9196a915e6f27aa8a0451a66a584da8cb92a6368ad1c9caa2a5846ce62f5944851abc54ccc3dd2ca5c5c2a6731516a5c94357d9626d6e61c6d26e7)))
(br 88
(br 141
(k 7 12 0xb735c4b9ae2de5ec30939dd8664d24296d356c69a96f35b853a1f4711759d4ba7a1e97adca1a95872d0a725da62e44db045c90e4db14f35b8ef29c7a90e4d972b7648f55252d25a5392f4bc5c25d4b2969296c3d86930de9785191e812be939bed63bc59c3d26322c0d34c0d8469da68ebd)
(br 138
(k 6 9 0x9344c43d269b30c61abc62982619de5062e2dc60d3e4ef307f4cd820db7b1764dd5e7f3ad335b9373bd47431698ba6e287174cd262871716e51cdd3357a7739)
(br 135
(k 8 12 0x968ee4993cafa16939ec4f5263b95ea71665b8655794e5ad9d16a5cd84996984ccb44cabd861eca730caf60bcc6998624c619926123e57c9c1ed5f4b25d6e52c2270a98959a4e9427893add0b3d89347caf5397b3d60d34618a8d1d3347d26187471af4ba48379269912e8f13661a8d7a5a533544610e630d2c54e66a5a6ea4a7aa926e9757c943ccb7292c3968894f451ede99a9773296a8d252d49862d2c9727aa92b69ec9d5e2dca30f653b04999d8a924e8f0ee9ea8ca38a949a657b2f)
(k 8 17 0x14151c25da74f16a0fea3acab747dd67b976932be596c67b8650b95b932d329d4129e9bd36f6324c12be77b0c12a41994b95b932d3b495f3052f47d37759655356aaf1522837b5b8af6294f26e25c418ee5ce45415869eb716e97a65a72d061decb557816d5e5edec619ea30d5e7f2c2b5a7861853decda5ecfe5aabcbda18c11479695eb7adc9c6d89ca4eaf618c124a799824cdecda18a69d844c983273dc5d8b2d8726a6ce56a126504a926cd357ce6d24bc2352761a3c5ba64a0a729792db0b05d74b09928cca3d9a623e9d87b579a739a885ebde96264a317ac1968a3af4db99c4c276c12de9611fa6adcc150e5a0a4ad69ab73064e182d72dd273be670b))))
(br 84
(br 152
(k 7 12 0xc90c15b9848da66a8873b048db24a7b2e2a8f9fc3ce2a4bd2524abd25e92b24a3a9e4bd7a2bd92b73ce1e3ce66324f339c7597243ade369316b50cf38a8f344e6639c7f28d332d636bb1828b85e9dc9b4f61e3ccbd10e4db2636a7)
(br 160
(k 6 10 0x1334b4c112765daca5c94f350c49c6dcdec236c9518481bc9372d6cb2c24dd0cf3a4c547b87f6d8f71d74b928953dcdbbc8eb49e7b171ce6b8a4b2496af5ee28e961fc5ea3cef53e7b1b)
(br 168
(k 7 15 0xa1dcc9b4aca195b3b86d97b710db43d5f7b272979e767a7936959c44bd7a89272a1976629a64097ab904ab24e25cb6af5087cbd3350ef61926dccd474bc85a1f4f50ece3bcd756d43a990b95d84325967983acaf65974659e6993097b1724d9af0b1e6479730f60d24a29e6649b652d1f3be16172a4dcc6da24b4b2b6126e1f25)
(br 96
(k 8 17 0x23e772b2a2cac9b23e47cee4da579d0ab4ed37250d24a90b3d0fe628314b43a25a1d2f4c23150231475af4f216e5ebacaf26d0a11e3bb5caf4685b97a559052b1dc9b1ee628b73f94c539473fe2c264ff710635e88f408af46aecfb6123650c7bec571b289f2dcc92f68a23e721cc95b24a7a563b9361ef5a8114b51d7649af6c26c4619e8b7093b4ac2b8af64a710923ccdb4dd0b5582acde49985251333aec29291456492479563d2141cc8f08d27379f57a0ba3eb9c2a8e64d8e747cfadb3cc3dcdb269593eaf5022ecaf27228ec2e724e85aacf346a2492902136791368122460e9e449379d21e2bd3bb4a7296d84ba2dc95aacfa2acb724a692564da050ab924e2249b968bd0f65397a8f16e538f6b9878b736cbd1976b24ef350e2a0dea396e7d3acb916e49af4c93ce3749)
(br 64
(k 7 12 0xeb286799965ee273328685c9c5b9930f2267b94b1cf474f6361b713998cb4ee1f690bd2de3679c5432c5dade969d8cb176b7a98b73be872d2668aa5a3cc5cadc65b6cba5848daca2f4b7b090453d611dd6e5d2373d388699aeb70a73eaf4979e6c54c9331965ed151b92dc44c8714294bb08a32de861b74b10f5e9b745928cb29693b14bb798ab07f62976e727a73adcf314b51ec238945bcb263781)
(k 8 12 0xa5448a53e94b4bd1acb0973e94a2732f46adc2dd1a52889a347d64a3c69976f311a5a97a16e492ac8244ca742c5e96ef732a6424de632db624c47aed6e34c7b4ad4a2dd320923991e4f0fe628b75d8f71e4db28d26652a67b4ad9232cb74bd1b19697e35650a38db1ab29e44bf1a24cdb96eb48dcf57a19693196db2c24569e3ba7ab7126738cb6d94f1dcf54953d5b9a432cd75ba646da94585252091b494f216f1b9eaf6e271))))))
(br 100
(br 168
(k 6 11 0x675a932e64a7e0c4f9b697af44bd1f579de2ed8e7bd9c63d4ca1a731512532ec2a1c2cb38b3a934b1476f9287b29d252cecbb08a5ded6754e9a2a6a4d2cb0dbe5f0f)
(br 152
(k 6 9 0x43d152cabc94bc0a2a8d22a4562e9593352d15af91b4cd4b456f6b72be4f56e9b0599169329cbb8da66ef23699a9743)
(br 160
(k 6 11 0x1452c218eb732cc1a6a874b145a59b64a983392c2b5a870b17d9c8db52e87150bd32e9e2ac9530692286e75188f1ee63d3e965bca9ab6ef2e63071ab4d3e7b1b)
(br 96
(k 8 13 0x4f9368d0733ac9bcea7a9530a929f46068a6067a2dd27a689529a8d1f483a90956a696b486d1f59daca9a42c9b9e90b49f4242c73d0c2acfa57936d29595351b9d216a1cf702892864aefab2939b48c326cafa694d0fb699291b057a164b6910b7d594a6a87819e9c44eede5bcbb999438d97b1870b13685d7d43a591b286bdacf2717b2ee6e49d0b9ea8695d2f0252d0b5eca5d7ed22bea1e0c7b29e73610939ecbd24ea787893d0e2a2beb749d4326e3749)
(k 8 13 0x2f6b193db7c6cb7c3c42c932ee266dccc85926ce94fc38bb97d2c2ad0a27b1b43ca1d2d6e43d4b65e04738b73bd0a5d98e89826c8d4c96eaf32e2f3917624d5e3f88d248b767451e1c51cbc7f3c8a528d130eb57c5e7228c50ef6a9a562ec87abca31ee7487947872f6879475b132529ff0215f174ccb7c3c26ca5429465dc6c4af3a97ab74bb49c4a28bb46d961de93d953d516862aca313d8d861cf61eb71165d946cba688d2f42a91a611e45b8ab28e3649d4b65e04a3a7a4eccb878bb9992fa5da6c281)))))
(br 92
(br 152
(k 6 12 0xa79376f0932f52ed2ac62f5a5b78bd506d31b13669a865674a34c9bb4d2d33236799655255960c548a84bd7b7b5261f51)
(br 160
(k 6 9 0x16e79d14a58b7a69e76924aa1d44525ee2049951b044e5276d8c17b945182c7a5c5c2de727994960c54515695e94f23e96305471b)
(br 168
(k 7 10 0x4cd4b267251454cd6e60d34f31dea7d0c50f066997a26cb9c94f5b88609e7832667b2f6ce36cbda9c4c3da9a52e4a34e5e34de64ed49619492936153c9b5b8815352f5ec3c26692a3949798c71dea3a1a7315)
(br 96
(k 8 14 0x56d432734d2beadb529cd144ae96a3a8b6908573aca594e73ed64a9b12b48428eba9a692725a9da044ecba791b4a7a567da2ec4579ceaca8ba12862734f4dd43d7943c194f71286a28afe34c6e2539a694b29ed244d43ac8a290bc6d343d94f69567421536db434d5a559d893950d1bb8e744f8b7498970a671a56933e89f24cb4a5aab448ab2dd0a11ee71573b16eaf21435e8630e16256795ba4cea4cd155a5652ca852968dad2e710fb4cecac92728c9b6d95638c9b5b93b53c8973cb5021269db0cf318a3fa16d78a33d94e95b9d33611129593951450db6619395ba4ee62dd5e9da3f2528a2973747e5a5364e2dc9b0fe4d96e7b29e1e16ee73ce3649cb71fc692662b49)
(k 8 13 0x14351d0b16f97a9689c6d3315f0f21e4c899af6361b47f4cd0f5bcb4528c3286c2d957d0ece48d9e65e85b905331517a46c5dcb54a4cc6bc6d0f07d2956f2d454c2146bd1ea5ea5aa53c8b72247d0fa5a8af429d461a6452e36bd0bd8da96d236cb70a34296a751865ba64a59c9c443ce21c9272ee5a8a8390bb892365bcb515308a1c6d0f49ca1cb51509b5ba2ac53c93333ab9af4535535bcb53b296e7b4a04174f2448c34c97a46d3316f2d1c9432978dc485be24c48a3286b796d8446ed25954530a64a2c95022bc5b932651b628d1b61e0c628a3619eca594b6196e6db4ca2a86516dea5af4e371)))))
(br 152
(k 6 10 0x14b4cca5c6d15236b4ac64ad49a5e248d9d65258657dec28ee7296c3469151871b5bd7c8da9699d0c5797a255b62358679a6c30e96b7a9254e266562b51)
(br 164
(k 7 12 0xafac34b0c7546c2a6c9caf9e6b5a87451866b9372d0c53dc935b8db3cc49adf321b6b73cc3a932c33d84cb0c3a89b4cadd4e52d47173a5a8e65dad2f2be85a5a53ec693d357b0f10a4683a91a41a8d1216ef7256a34c861c3c7f26e95a8cf251cafcdd2b32ed652ce72b23fc9de61b73751e871511e978ebaf8759aeb728f2750c9e95649a6d7a1e45b8ea46a545ba8d862dde71b)
(br 68
(k 8 16 0x56c57f329cd0c1b625257329cd3436e9a1e7894e6c636e1745217691867997a1ac4c8d25ea14fb590c2ca90ba290bace8443e967b9b652cc5b29532967b9b74d42e8a316d250cf3186859e699ace04bfb12b596b4bd8a1565debc8ba5e9be0ca72f68639cc3afdc429cf214e57d2c57bcce74a84fd34e72adee126c339cf3518f742d0fac92750c8aa7c3a902a32adb79d12624cea408428fa7f49d322bca346a164547b1ac50d0baca8e49a8c3a9e58627c51a9c51abde624ca32ac559d455a05b61c4a8a347ba6d2713f0b5ed845786b44d361f4af738bd42d561046b13e4d9e440926a3618af26db7251264f893abc9b798a1abca36d885a864da4e8113685a4e9961893d353742d5649d0b11b3690f42a6d7b3d)
(br 56
(k 7 13 0x1c68dadc1ca4c39a7c2bdc62bc92750b734a141b67badd361363951a042ccaf28d8613daf1ed2b11746d2a3c947673dd6e8d0854d9465a75a3caf423c1bd36499f57a17a9b4092f4684da0451a268d082851c88d11a4124844d364f9468d2f4f3610e730d1a10a391a75a234852084f96e8d3cc943c89d9269b408932dc7511b49d8675936814a89f2bc418394090f34a6d0b3d)
(br 176
(k 8 14 0xeb1544106f4d89b2dd1e4918b5c4bd124fab514628d1e4f9515955924f3d4ed2d4d9133ac4997a9b037af536353147226d3d12d4deb44d8ab26cfa4b56a6b53d5ee242f5363909bb389ba9a575114a04739b6136615b8c33ac968c336f12a8a6d0227c49984815e88124c970db40a6c728510b3cc7b15f15126bd89873904c522a49519514e65e8d1ee978af24e49f126291a7d73835cbd1322aa3618ab0934d9aeb7146c38585ba4e85bdd2f0faa344d7a4f4a315f2f44de6992b2a38c54096a28d1a22ab706d4d98a812d65a39cc33cc858539766d4d98a810c29c8e6b5216619e673a352616e49c2d139d847c2ceb1f4e718e27d4f879d6c336d0a0972a9f48da668aa3496a670b25a8ad0c8ac9d7a79)
(k 8 14 0x12b56cafd4d4f236b5d053917d36d6685d14ada6e959ee899b6df8afbaf1602479d2d3452d45545e68da7256cb39dc6dd3c9ba6d2ba6e7430cb71f497a644a5475a4e4d8d34f325272629364e4a7ab62fc7a6e8591b49c6061e639d74b4e69b3d2868f8b731461d7cee44d434d91f9595f2b68fe5c8f91bada87732be8fb8c9c9e689a869b4af3a2dce34ac9da6e4a186759368516e4f8ea30d32959e9590e655dfd6b46cbece45471a4af034d29e534a2dae1653559d2945bd945afe142ac9da6d1a1bcb74c90f5355142c9426d0a1d4994acf75241)))))))))))
(br 138
(br 156
(k 8 15 0xdb5cd041eeab5787f31d336d9e65b91361b042dcdb5c9591b6b9609d4276dba087bb6cf3a88e76c8f55655226cf5226c31727aadda22766a451a2561acb0c348f33e8ef1b6c73deb3131136d9e6b960a646187d0acb15518993b51abc51b5cb73cc45eb2c36081f582e73cd528d1b24ed7dd8aca4ee8230ca38c39bc4c619e74f16e61bac6b9ef3bc0824caf5bc5c898f79db6cf35c8db13f57bcc4b762c285b98bb1aa95f92857ccc5bcaec2e709761969578b7758d95cc5eb2b114327f6526f5568965556825545491365a89355a5856449da26553d7022aa2bc9b44b0445cf744ac6b22bca888dd956ef713ba8a82c745d72c9)
(br 161
(br 100
(k 7 12 0x52c52d6e5385bac4db57c5c1e4b15b89b5395f2714f57c8f5b8a34f8fe8984a91eb727dd60fea32142747f5ba6572196519c485282a8a64c157bdc8994b8d8532549893a68cdd471573f5194b26ea310aa4a76955b8616a2a0a938115f594c582c7)
(k 8 13 0x1512c4a8d64c09ea2b4a35c89fb1d8613f63a8c955586baecc358858a762f53b56572f74dc4d8c12f572779af4f5bc2c638c1b299658d5e2e57a30cb73deb2504c11a260adc3cb0e964c4c12a4ab296c34a8bb1766995ebd132569825664ac307f2655f7a87f15f53cff6957add631712a58d3f588c30b758abe961626996eb92264aabcc3778618f34b44c60a54538d91fd33578af5bac64ef3276b18992b6b20feb728eca2b4f317a711164b56e519e681b093f1af470af5b8bd56947370ff27a898158cc0aa32718e51cee8215eb73cc5ea8c5eab66249d1317b5914751277411964097b31549331fc7ba6ea31e61fd335b93751e94498a3579b451c8d6227e1d55e2be768998327e99aca62c727e7b8cb9391749d5e7f1162b4ab6396e26256c9d3f57ccc4cd2b988af9da8d82db))
(br 141
(k 7 12 0x60d2c5dac4a3a9eb3a9629f2d24d62b714644d822dda23ad2744c75a4e2ae267d27ef51265bcc55244ceb49c89a4f81176265565b9a4689765bbd4305269a96f3158b9c31552588a72dd7260bcc4c473d84ad49439ebf835895f4fc79d3e962a74731cd789b0c898a4b4492ac5ea15dce9c485264c1c08b144c63d2c12aa93890a60bde624947ba14a0a6572c9)
(br 121
(br 88
(k 8 13 0x18a4aea22befe4aec34f51c57cfc15ab9ac8498c134b02586b2af30cb9a793f98bbc2b33b127314d84b9a58652443a4d721268729c972669dadd5f0f2c651d3fac8c31b2b9a7869d3d3f98c5c1b29b30c99abd8230d5a1674daa3492934f5553254555136a8a26a7941546aa990c3a4aaa98b04adc99494c71228f551519fa82a3d3d31b58a3902d92937b15f330816caf699eccac8c35d98a7f1864cd5ec1102368fe99aaec327)
(k 8 11 0x1568117646ab4b090252e8299262a8a262555e6984dc9caf2a313628a5a27315048d20576a93027a8f52769fe05022058114693bd559a888d2545529381a08651e4812148d08593a5492a7662c922636e824c541544ea4c5416482aec2a0b64f524f3b40961126579de93d4455d0532b9133938939f43ad65314a90f4ed315189716b3aa5442db21ac9587d2c87a8d8630d3b4c42bd3240ace95133a49339d89398b6ca34d8db13e29cea409e487a8d724ed3151e26c1))
(br 101
(k 7 11 0xb72f5515053136445d6ed10af6d986c1191a8971505517a951226c1c0ab2214c198b24a89b22b5415455231498d4583252b29890b45d1a1fc5b9c4389f5594c8af152a89b685aa7132a293b0d826c89d0257aa65a361)
(br 96
(k 8 12 0x2c4a33dca59496bd8ca3c4cc097231692aa8a3a0cec4ae9630c892e68e43c87d1ca3ae4d7a49473de77592e656a2e075b894bbc8c7c0d7c3a97a49ded516d8b9abc87a2e9b64cc42c74b6194b6ba26292a5b0cb72c6b228c5bab33149ca589f9e45e6674bac8afccd46d7153ac8a325dae2a75957959204933ec4c89a962fa5bc9d2bacb0dce14b619e4c08af3de624fd47acac62e30c4ccfa214af5cc9c99a8f131865e8b11d55e5ec99d7d5149cc412e61c9e9257c63c9e9630c6b95f5b4ad319f95f31527a3d65b761)
(k 8 14 0x21481146c52b460502a0a64ae93bac8bd1c43cab281b0820536db988bd2ac7bacf8136420da682224565ea49a04991863d93e7548c9bc2ea2b91414c62e2a298a82bd6d95636d175baa4618bd30dce28d331a55922f312e48baec22479328919fcea4693ac34784da5cb934c85a2ebb1ce21f515a5269db0d5a44caf34cb931449a46c34c9313d49ba66af1ce4ad2361d243dc9f51a673b5bac4a8949132469634126ea3a7f517a9415c8a3d448791e5bac6b213a9b234851ce63a8c8798f7b27e9bd44ac94658ade62c9)))))))
(br 146
(br 135
(k 8 15 0xb52f50298b0c4995e5e899b08629ae933644d9b651616bd584226c38f97b714091351440d64a2ab30b2b2f3a88f32925eb6e62b90af4993226444d96816d86d8dbb8a046dd45315e849a92d70938b9e6af5baa426d3e408973a8d744d3236d0b5e8545b65156385d2c58e166da1428e16a8a5d861fcc507949c5c6b936525870b5bb044b8af3fae225d822f45cd2517034e04b95e95e2b6dba4d8dae898bd09b548a349b6c61bce62186d91ae618976daf435f0228ec32e4d7aed244b95236cb730e2e79abeb2b11d6898584c1a5bad133e8a5bad135c866569a59d689b04224b9a5ade548d92f4cb40983512c6b22f45ea04a5b0428d2fb7d468a2bcbd93e1269f2984fabcef7338c5ccd929d5e274a765d842bcf624d7a53a6e62c9)
(br 141
(k 7 13 0xef4fc4d9728f15f54962b728aa0ac298857e8e49c4c4b946d76095f59d130ea4c8a75ea8c9f91f4b5c8d38e795604b909b5ebd5131235196f3158b9cf30bd14655a646b9ce63d8502102a3a08b59888110f4b091a06cea5a8c40a63135c91316e91a8d8250c51d7d134c491b5cb71319f8d93f8b53651f1716e53c7d62c30b898367519459e94527e77cc6968985396ef544c5b87353cc562c9)
(br 137
(k 8 17 0x1430b9a38afa1b9c5e861a644d8e2bda8a62195831ecbd1ce6197a146bd40dc42bd321857b514c5722acdb2f5522ec5d952710e75798f512e64dcc59230c1730b5e563536b230e7a8115e559868d1862acdb398c22bd2e54a6442c93b78af308f724ce63dd2e5489f2f6c31270b5daf418473b795259d475db2583450c12a4b95e8bd588b92a53111a498bb6190b39d7a2353164b068a1cebd28ec975d2c6d986548b1d14b9648a934ec21ee47d32b92a463ab25cb26a250c9f2ac751dea898a990a33da34db286bda96c3089ac88da2b2582604a5adf592e45debc7b977832967b9ecd358ce44c87b499b227c995c94336462ae454863a049360c2d5639d6235cc708151d825457258b9d7a11e9793eb33bc585672dea590b5f7396797abca3b1d9210aaed7c6bcbc63d1db733)
(br 133
(k 8 15 0x5eaa4608ab5495958b5c2de866b92f50eb2b90b496ab16b8b79d92f35d3b163595cd2cb7abe8f8c32acbd6c95226cd71323dd7a2ecbd40ae41c58ec9b884d986bd0fa1844dda4d92d26c905022d640883691853257c51c7d2f5eae428e96c92a6820ba4c92f5eae477aa4c9a88bb1464b8a35dd2c52d7a46932d71de9b12f25e45534794099553532b960d14b09620dba8aa4b0a5656b04ca9eaacac5ae2965da7c9dd7cf71ea2b4f5366b3374bd7227d5f1af370b19dbbd3733)
(k 8 13 0x2f5311ef411ee6d967206e21a72f36cf7a0a62b90e2a0a62c9071b88af36e62a0aa41ce97a7abb25c9eb1cf216350d5ebd282b77b9b6c1192b08f728a54992dba083a91a7936d820db57b5c5bd5e6b9735958ce423d1f27d7227d5216eb916ea93246bce4f7b08bd09ba2857a5eb775ae43bd5fa2b246d972324b7759aea9a094535cb916eeb28b2f1455e96ef70c5a2b6d820af619af593dd634b0af738814bd4b618d35e89cd04f72c2a0d2c629a72f5c8a2cf462cbd4b648a0b6c102f52e6c298a82bd171515315055ec95494b2865498b2f28adb608af1af504bd29d1e12ec34c95af515e7aaeed714e5e9e65755a60cc5633f)))))
(br 141
(br 88
(k 7 12 0x11e6bb9c278ca95927798972ee2e23d2f107176badc14b97add3528e9fd0c5a9475f738a551c9fcd44e92f4bade2e2ce651ee46c31433788f4088f9a899a3a465a450c9b47ad62ebd0ceadce239c45946b7146a7a683dd46a72dec2c9)
(k 8 13 0x992956e5eaa431d865b97ab90bb519ee28c978f6a95b89ca8d8ec914e559b254c4596f450b773d9572264ad193654f55217a25eb72f53256aa4739e6b90a9388a32a532c9b8a0461846d155514a71146a597b50f1a2f68b4d04694b81a6a159217a1468357d6e7112f5bab48554cc49aa867985aad2bd0994bca35b976262a72ed7ae73cd5217ae73cc294ea4c97a711ce79a057239c4db1ca4ab69ea9c4d9321fd52b70a37b8a36383daa56e710a75297a4f553312ca97a962a67a2ac9ea9f1a535654f7028164d843f8b530c59d86a311e4992f4eaadce32451b0d8e156e74b9232be8328c51b24419363dc5c8b8a38f9fc4a95246aec4d86ba58b52a67a23c7f47d2a5ce5e47d2f51a4d6ed1))
(br 137
(k 8 14 0x2a54b28697d14b29351a745c8a7b3910b5589f2bd926189f25de63dc9f25c4bdce61abd322642ccc34c94b99166619ecd351b44798ab4c946152992b52d0ada19e74bb885195b433cd4dc0a04649321872d535a2408b9344a92873915b271b733c182947120552cb1ce79b4457b24c33d9a612f5c953331974b5ed8455986799b2286979e6811122bca3a1a5ebd5c8f320497af55215f2f15ecb1a2408931c4813d97aa364d441947b939435195a28654abd274ce5eb1)
(br 139
(k 8 14 0xa92bc5c857d9d77271595d95f450b1578db162afd7a833f14e4d48d2a55f4b0bb589523264e324b9a28bb2e44bb446b9a25c89f2c593272de344c92e55e8fabf4b192254b5235a345a69692d4c729eaf57c4d976549925c8b558c9c5c94b4f49568d1686b7186364a5a7eb1a6858c9c3dd69b0a834b4fe86ad27e2be96559862cf274fc46933450bb24d6f4b688d950d3f1535055f4b15f456494b1a240a636b1af2f67e938d1a5d0c36d3d9f93da5935204a596d8552cb286a694dbdade16a5c962b715ea9968a916e9724e54abe8a312d12e258e34b8ac3a5058addd7551a2c6d342c56e54cb4a1a822dda345a585397a2f4a754cf458b5e5ed0cb28a996d6e7f2f)
(k 8 15 0x24eab2ec59cb14f63e9f26e5ec589fcb593a8ab723e9ba4ea72b29e92714e63cfed627a6dc9c7bd44d7a825e8bd7394e63cfc2f4ab54ab22a5b62a4f731d4733b0b2c45861b0a822acbda89e652c96a8ab4d05615456e102ab6c8bb3ccb758893a7ccb05aa064eb768d34b786dacf692d69e568519979d625612b4b1afea7d54b7d36a227c31c8f15a9fb78b12defef716f4793f379695f53ca7abf7116f7ba9f51a282f5565db9cd714656b1e6632cd7a565eb9cc79fd0c5e8b52b4bd65951505562a2cb5993e49cc9127b08bd326a2a92c54e16b555346584bae4a969cb4519ef4b172bd8fe5ac9c5057264d156e1335157a5baa5af2f))))))))
(br 152
(br 142
(br 92
(br 96
(k 7 13 0x12e790e349a1499d0c9b10aa912e4d984108851c8b71f4a9b8ab3650c4a44851cab3511b60e54f4ac71d0ce239cdb3f94f3441cab2a0c551b049bdcdb4bd424fc5d6e7515936cf3b28f38a9a4668f751ec2a68c21fc53adcea29f1b4b6ca19b615b62a52d2f1c695b6ce73cea25c54d18447d6e75454799cf51cc8752a56d2af651b6739e751b48b71e6a91d55159479c56b281)
(k 8 14 0x3dec2a79a24d858d847b90f1d4bd58a6e4a2c4bb17658d3cd197a3c559ce5e9862ece323e5e584e30c29b92a14266cd31ec224e9e6893629ed731d371372522b394bdb650d35176719ce7f26d92495472735121eb113695a9d1f09142a369cc558624cb129ce31c687cbd2546d7aa327299832a56c925ee319a58cce363dc932964bac4b0936a78793929c9cb8c53e731f07f498854e59254d8ef78b84d8637b2eaacd944dbdcb1a6661d3c6d94666a9658d0c649865ec6c2859258ce62ab71c638d51878e347d519c92b2c6abc7c53ed2ab9231729e4d9c655ec30f8a90f47c8fd5c87a9d3739e66f3))
(br 100
(br 88
(k 7 12 0x15e7ba8c3f95e2553e50ce353b042548ba35823bc50c5e361e48b9741fe1e6522e8d9290f4e4a5aa229494d197a3cb09c6127334ae1a8da6e46c8dc3cc6272928748da5e371ad0e26e97c6c66a970fa689cc367611e93093669530f12650c6d1516d29d57bc9a292ce62eb7)
(br 158
(k 7 11 0x1569ca86b7304cb1532ad265ed3554d77130c116f58526898c1a9bdeae2a4cb3045488525542b79cc5c8b847a6693102a7b09c663c3c558ab454fe534a7aad1516f33498b77196f53d2f14a5ebbd763bc54cbd4f1b)
(br 168
(k 6 7 0x4bcef14ec72924bd5663dbc44d762670f5391326b0f7bd848fa2a305434be1ee30bb3de2632e2b53)
(br 138
(k 7 11 0x54d3722e9ba9eab2a69b87f29d8e4dd4f55b04a9956cb049adca71bebe3f8a9c5d1e22e9badcc7a7c6c4dd6e0a15bdd451a14c163d0c0eea79a2b726d2a2f7755b51a10eb729c5eeeab6ed54222f3746c8baad5339)
(k 8 13 0x2d2acd4c46e2ea4e244cd0a66a977b26c087c5def6114f7bc371214bc4d0453d4b7ba8e99d6549bdaa492a3697bbc51d335d94e4cd4b71d0c55a724d55f65871204aba728d2856e2dc77a1e93998938f87bd5d1b0cac194dabce466ccd7614691538a31ee66adc86b2c2856e56d7657c53d366671c6c737914f44c53c0eae14fabbdca1b8c4d9c6a78794953ca4a9e53eb6bb286a7b8e363bc5e69b7b0cd5d9c653d0e6614f1b9c8e332c87adc4ac7e3197ac12c2a794f5855b5d8a7998b771c6c721c4c12f7751a271ce4b492b26d2a6051a54c347b94e71853a54a9a34a9c68872af5f4eed29c9248daae998a59cd844b65)))))
(br 104
(k 7 10 0x13d0ba60aa438cb196d64284953a91a5287f2d55758ce42dcfe8f91b47c8dccd26e7126718a8aa4a8d654916f3958896a731727296a66ef5dbcc46d621e6b21245d9268f9d48fa3423eae51ac458a96724bd4b29739122589e692c3)
(br 88
(br 156
(k 7 12 0x4dc34d4249c6c49a8650dae12a5aa4d4360a3ce30a95b43f93b1c9535150d824ed1545d6e69b6c5091a45ef2929794957646d376988d18582f32d2434abb9845d5f5346cab9ea9e71879aae759848d9e651de44b94628d1b251c91f40c23dae5b94e771c6af248eb147791ae77ad471c94f2c3)
(k 8 15 0x6bc6c30d1e51c94aba5a6d91b4b586b726696bcc5e8ba2deea2de4a2da9b236b7608f332a5acbc79a5e8d9745b8ef798b71e65be54b597d849b95753d4b8ddd45b53646d6ec12a6a5c94f36916e7992f2dcf3a69512447aaeb69928b760849a5ab716e77bcc4b56e79de45b982b5133baad3253c8f32dc92a82c134d644f61e8a8938da5a4bd2511ea9a6e55b05b61332f91687881a8951d492f46ed2ac91ac1169479461b65da3ca33295146c957a15138aea43d37b0adcaf13647d375bb4cbd17abb494d4895b4ab2c179aa446c2dcca79618a92ecc37985bc3c7bc6e9a0c371c3d1b9283197647a549121e8d286db3cc3ccfe5b9647996eafada43cb7a19e4a196e692a58349))
(k 8 14 0x334ea236752f481b28815c4b59eadc1e73d40a6c1765ac6d6e10a46d76b726eca69312104611652a5a85bc5c4954231d2a3916e793a89b22eb705b9b67a3ccdbb28b50d16e86a14b53490d22b1b31cb288f8a9e45b62ab29a51b391c617453a04fe5b9430598badc5d2367245455c7bd953d8ba2ab70ba2ed15409fc3cc45495029b0eab288f1f62a8d3c84d90f5bcf4a191a4d92b4cd0f5bc5422b175b97a79d94d3590f216e75282aca34920b23ce544ddb4ace6446ab21a559b69262a273891a55911a34ab249436ca2f438d1a49a8d2449a1e9689329cbb47eca5662a2067a22e47a053711b1b095c54fe5d926ab739331ac559fc26d0255a4db6102bb29de623cab4dd1b16154d1e55a369313d47a369ba9d7aa9)))))
(br 146
(br 100
(br 109
(k 6 11 0x11e4fc3c4dee2acaa69d8af49ce731e831521e3fa6a939531f276aca9b3319a8aa961371549d4b3c92760943625599c89f29d53472268aa1f51)
(k 8 14 0x8fa8f79054dc48d4796f1526ac196e42a7421ef21e45b996878a915ad887dd53910f15a38cb1e5b35911f3a8549428f215b256d1f4ecbc26d764e9b3130af6189cabc9f5d849a9c9f718a1b0cbb1865dd6457d0487b1aaed35824e56924e9cd5c7f43d6eb123656e2e3644faec47ac44790286a4c4796645d4e6522ef5b985193e53e5ca2dccee24e536be9ab653351d51b088ba4e5bc555122a89d1d36e715645ea69ba8a65cee2cca321e43e5ea72ddc628cc332c51b9c8da2e87adca2abc5ecb95161e8ba36a7b98ada8f1744c99c34539265095e659b30fb09154cca39415493b4cd2643e86b1061d1e1f5928c7395f134dbcc8f9629988da668f16299ae4b33290328a63dccee7a9c638d4754463ccd3723))
(br 88
(br 145
(k 5 8 0x54cb4ab8bb2beb33944d0d17326d1e136c35195b0317a799871b)
(br 121
(k 7 11 0x4ed431865e9533cda46994226cf349266b928e999a65e976a927e999764cda661ce49991b49d335c8936c91ba4d34a98b916ea98b8811de932de3686d049da4e4b5274e62e3344db0cb9147d393f3718761878699870f868c32ee2759)
(k 8 14 0x1b2719594089743e8e26d9128f7b1cc6cab2b59a8a19fcef2349b49a3c50d26a3841a0493acb04879592e53953ab426d4d28f416089b136c33bcb0936bb38d1e2d33550487a4f5956af487a5a1e6d250d5251d43187579c8a1d5d694e5722e69a2e66a0c2b4ae43faa68218669d5c71da4b0aa69b9c6c110271aa45c9c739acadca1ad250c71ac3579c8b71748d548ad5c8b4ae471ac29baa682a689b20c57adc8795f50eae8f2b6b22b4a32de762e487aa54d504ada8ea8d665e1574796956c5c6197a5b94656c3d139ab6c5a4f2a493b51e722dd7246c49a86a33227b93ead2de6a46d0d11bb093656b654923699917b08b74d95ab9a690d454244a16cc5c26e26a3161899618bb04b71578b8b989ab6b22dd355d4519823a9434904d9d4a14794656b6426d465b88fe9c9f56ae43062e86d6682e7)))
(k 7 12 0xdb2a359524ac88fa2adb548db5646d9e6cd1b679c54a68d72e98426dce799d57236d491b6a946d0448d863cd3a508c347ca72ec73a8e5dd845bb8c71a8ea8a6c3089b3aaa2815ccd46d949a6a821c77922f15546b22b439d2356cbd4b236a312351a5f4153426e2644de6918ad3bc56b4c43a5ea98bd65b228d1546d130ba4bef624ce6db23653b9c1ce82a6a265054d1d65e38d47acc5c4d9c649c8d72bd)))
(br 134
(br 100
(k 8 14 0x5c48757d4d146d91775b15297a8655d2b5b9973b17695a2b411155192b5b997472262ddc657c53c3e2a44ca791e539cf154ae8e4552b99bcc538b121d5b578af1271b1762df59535b23655771cbd1e5d5452be4da8771057e355d58d0415f5b51d62163915d513bcd358226c2e49baba4c4da8454d062ee8653c654acd149a2a28abb456b6af1155798f3b5b91551cbc93a2b2bbad9b2a3d84bc93a535b2a3a2b7365c5c9792b5847130495ce4a5a728ad7d1a3064e14e57bcca34d8c132ca3a1b6c2bda22de9e0b73064e5e49da2aee8e29ac132ca36c92731c9f71877a4eb731e6723)
(br 82
(k 6 11 0x3cd2309cc5d6ef74cc63a2e6da8e5da66b90b92e82eae5491e673aa6caac8e7286db28ef3c486997749266b91ee4794679abb59a6879d64565e673aa6c228f171e68bd345b94679d6672b1)
(k 8 16 0xb78b9396d9e6c11ced12ae55db6739334b5e6146e76c8ab8d25ccd73cadc28e7697b6c5bb9c4bef651aae99bce7248c9c87797669a6ccd3cbce92175391335b9e69b34479d3d7214f4eda95e5525cadc61c8c5193b4bd6ee7051d0d2f5ca92db0b766857a748d254a3a677913a4aea5524fd335c8a3a5f75624c1a4bceca2e4609392e56f172929c972db0d1979462d5575bb9c5cca39cbce9a39cdb286979b691a8c9ba569da5e0f2a89579ccedb62af9925ea1a9a792a4a39c7398b92791adc5ce9ea9a762eeb62dcd12969cb0c5baee8e719373bd0fa8bceb2b11522d2549c4799868525e619e66db054d5c8a93451a2745d2daca8bb49333591ce79aa473d854d02bd6f1754b056341)))
(br 138
(br 109
(k 7 13 0x14922e9d8ea49d645e93b46a922345b9366ba0553412b2157174ed491618ba77592a69badeae54de62a7695254156535a18f34ec2ae76275372ae2f65157599cac48b9e65cca9cf59645c60b1e8618f3b51cb8ab3179cb243ce76ac8f35657a648c109fa1cecf3a08589e7570b12f56e4fd4656d0e6ab9)
(br 121
(k 8 12 0x8d23652ea644ca355af422f53ac94b28c54a3481a0b042ad9a6190252cb090a56d657a14666a0682b91275b94e2dca714e57c5d5621e8be2d7214fa0a6ab7296a78d828952acb9c5799aacc5ea6c90734e6a616f4f2ad61139b0d1d3b0a2969393bd1f5493d152cd8bd4ee224cb72c3474ec5c9173bf3e3270689d4eca2ea56a72b90a9558bb2f51e5c9654e54fa3d845baa24cdde34d3f0bb56e7eaf8bd4eb2186e725ca7152b724e99a36ab0e64f9596095b5315ab92b2a3853d8c872cc9d548ab5cd8682b1)
(br 115
(k 7 12 0x16f31d534ecacc5c1febe4de4e4dd53411622f68e0eab1162a9a0d845c5922c5272935f0a3305625eaa426ebec9a085e952538bd55a3c589a254ab424ca9589a25d47164a8e6b1b2822bf3314658cdc99d1c55a4e9bcd457abe4d69f3bab8a932457d6264cd636b711a54d372829ac6d92cb0a163a2e4dd53a38abb04ad26e28d57474ed6339)
(k 8 13 0x13513956855aa64e6c35960ac4549729a95726f431e4ab93550686a92c223ea7592ae4ecafa1ae455d1e4e84da3ca1a7468ae6caacce562b7141638c7272a7478c324c9eab2e3312b6abf5329e429264d5431b27657ae24eeb3392b23d6ae26d429d8acd4d3757d0d6e23c939365baac4f6bf5331ca08b757ee31b15fbc863a0d752be8231c4ad5f53acd0cbaaaab8ab339608ab54cc4a829516e53ade55943a9cf455943a9d6596c918226d7754c9f287414d592077d84f2c119260adc3c992cbac88f0bb56d0c54a82acb0562bd))))
(br 139
(k 8 15 0x2caf315db2a6aad286b297ac13444d44f5654d636b715a5bd0ca18ad9a9e563691a216e7995b995a4c116e56875609a457d8226de62ec96de55d569e563592b229d59979a21ec2f51f2f0bbb2ab2f311bba8e251cbb346c2b7045654ca4a8a3af495b28bd1e481256b2c158aa45d88da7eb12344e963351628d95955e7ea2d0d86d90675395e26ea124c9f2eaaaa8a4bd61a08a129e9b2715e4fd0c4f6e2acaa45898e29cc7a385ea9aa79ea6d82142751424dd34a6c6cf34293f5150f1562a54f1b0b0d054d9393d548f715eb1a1936c10f73651f578a91fd564f8939fc8d1ce6daa54f2f47823d5e55bdc7ba4c4faec5ce4ea7658e327a5d90a8348c47d0ca69c64beb64bcab97b4f9ec6c53c3c2354127d764bdc6584e35888353c9c9ed156ec9)
(k 7 12 0x578b16d987232cabca7a6883b9169fa8cad58853b24a547c6491f54ac42c4a754cf65e2a6bb2be9aaa649e5ea7336339269ca929a91fa9adde623ca30feab2ece735c57cbb38d92304a7d2421d9279aa562b791c6c5c45254a29d93659785897b715968e30c4eb444bec2c99a852ec29bb6460d248da6eb0a8ac9a6854a6eb0cbeb30f))))))
(br 156
(br 146
(br 100
(br 142
(k 7 11 0x36d131533d0bca7b5f5d97d4f58a711768f94e629831ec99a3e9ea9f2229c28d12bb26aa2b1462cf6c2a129629d1f38ef228d451c68fdf58b4114349d5f448a12a471a167ac11c638f0655cc740ebe41cef55d44389123c98a2767922e9d9c451a24ba1e4a10e6712c2a8a24aa12647937519c4b4ab2d089340d3b526c2790efb0aa2893295f21d3b45d1ab1)
(k 8 13 0x2854152c50983132c6a9913a3a7651d51287125842a627512e2b0913a8a866a276a336e82f515348d17b194745e263be760e3510a746a8491a2693a76b1c484ee2e8ddd4b1a4e9dd56822a258c1d17163139ab34316c689851c7e761c6c251c47e777d2269ddc4a3d85421473b44d2758839cc789c8c89d1c31e2735a88f522f631632723f3ba0ae49da2e22e712e85d94e62d1c38c7d1a2341b74746a871239cf311339e8e9da84c1be821ccd8b9e74b28cdba0d14899139993749eb61770744e8e0eb1744e7a45c46b9e2a454c52e48d2a4a3ab639e2aa1a089aa24b91ce81a2a89a86a2504db22a9ec5c3a88d2095f544ef449074dcef31d432360893c350326a9d8a31fd574cd475ca4f0724e2e527479616096f1715773a2e93c4d6359))
(br 88
(k 8 11 0x30c275874119122f611d5875924645e269d92344c71cef0244d3b22673987232c2718e34df8a3a95746c5eb248c73c9c66cec4de2f59a08631d53b2ac2ae8f38d6f171478ba6e2be4e8fb0e3ac1126a19475862e45cf314641d17aba673b2ae6d98679c4ee248cf31b679c9c919e647c8773aab3ba08af4d461c8c51e1a63c874de0e55e26e71324795a1fc578ff575ba6f1711e45d2757bceb228c8f2dc93a3ef31268fb0e3ab9)
(k 8 13 0x49d8e79a84629e621c91a8d8741133350a361ac21cf13a8a822acb718edb508c547c47e76db0f73356e274c56dc5c315b661c8c1c45128546f30ea2158aa88db39cf350d645660e89a2e5b91779828e3e7161cd532224751122dc9783b147996e3a932314891d47aa64e361085d08308e2853a842df54562d044c89b2658a31cf32dc4994e7ba3edb3aa8428861a24e236cb730cea1124da0eb0b9cc34cd463ab91b262a2a83a762273b6d93d4543c99ac3186db13eb78b83befa46b9c4fb6c639b271b0e461d48f3342bdee66946e7187232fadb1366698648d3b6da36822ac2e53e559d447c9f62a86a8a4e99107628ea28cab44aa28d15f8d8c50f2754f62eb724ea191f4684fae4af3ab6c8f88538d1f9eaa229ce32ecea46b0e3ac1)))
(br 142
(br 100
(br 168
(k 7 13 0xe731c5c8e36e5331f17263a6aa9cec53aa63bd4315e77d3d561ce97a3ea35cc0c5b8a73f8a7bd95f5353b518a721c9957d4d478af5ed57a99474d45dd2451c6d5d95f7b25ea18cda39539dbac6d8af759775710e66a5e91a869da8d561b74959c2ee8f7b14d4ed9f2877ba3a8c739b7575c93b2b251923af9b69de246b63c1c60d4d4792f3bd56264a35c855a24a33058f13)
(br 88
(k 8 13 0x21c7f1a29f5d8eb579c43bca73dc6c3f9d61cc3faec55aa475986af97834d24a18da3c8f95e46d0d2928f98c8da1a87af8a12bca5c7ca1a1a5cd5e2e30c87126cd22c5091aafa68e32e676b728e91a762dcaf97a6e4d63e48d3b2768dbdc8395e5396f2f15f371c69bc7f6223691a1caba468dd34ab4ec46d234cd3baf93b9abdc50cdd1fbc95f534ab4ecafa6af74dd1fa0a8c3891a1b447a34c221ab69c446d8682c1)
(br 160
(k 8 15 0x16122eb72a4ef1deb3a1cdb16ebdd2c2ed1a19a315292a42895688856b4953354210a5491a50abcf50932ad0ab92be54a6aa528aab98e38ece8736cc24dc3357653d1d330e23091a46cab548cd28d43350a3a67753354268e147b9b651d349b791432f6a1d3c5494335312a1df6f229f7d29f75c88ab45d3b62455a2e4d9537b1b69b93b639578bd0f0b15146548990a9b3a1cdb15f4b309610fe4adf4bed144adb436ef2c8adb4d38899bdd4b36c8fa8c469044690b5925542c5)
(br 96
(k 7 11 0xab29c9b156a92dc7b9c6437927251a4d86da84af25e6daac7ba5e6692aa7939330cd41e8eada66a7a1a2455b42c08bb5cd47b0a06584e32ed33161afade97a9e376513262547af8a755a262654d14eab8d8b71539960c55d5c5492a50a9e2f3d0bb2bd1b1568ddecfe11a99518ababa6626c992864da14952daa4a358f15)
(br 104
(k 7 11 0x952ce4aa275b4cc49c7ce31434d60e2848b55eb69989f719798fa2483907a3a66206b98f8bb40dc76523647e2f3d146a19361467f4c9520a4cd54689264a93287f07f4c942b736843936b71469f0fe4db1d2b15)
(br 176
(k 8 14 0x156850b32ad522ad0a639334f55e990bb2f854cbefa459c68f1565488f5d93d5798f0714e29e6662976cb25e4bd4baf9565ecc78393d8badc659464d4ef57972265665b851aa4ef172b71329dccd2616e49d6dc1a1c28f795953d83d7c2967b175d85dc1cb77188d214a924ca315251a658a711479396e779831ea71a9d1316ea39c62ad7707b28afa14a54ccbb0c2e329ccd0da41cbb4cce24dc8744cdb308a51ceb6f23bc93a6a71a66ab15663a9c6591e51aed122248d0a3af8afc18853d94eb6e4440c9942d658a51d1b44c718da5288562c5e7aa1)
(k 8 14 0x53a7a29ef6a90958aaae4693b7a94e29f1229ef6b72ce86a2eb9a8e1eca78dc9c86b0a4a90d616b22ac852567ac516eef306538ab45c8744cdb13683953c191f3d94e4dbc8a30af11e0c579462ac211850a7b1c628e1b6d29d8a29a8baecab135bca8a08efb831567b28abea9d122dc93a8662e0c7b065aacc78bdb45b98aa79e846ecea489518ea3318a35f1c663a1d1714783a2eab8ae4441c9bbc9916b4c250d350c74adb4af8a3a1dd5598a8ab29cbb2869ba8d122a69b9c7596287f1c527146b70afa1b344da944ca567a1349b9c6c519a1c52a62cf45a50c62cdc8adb450e2a62e45490b74c90e5655355e2e2952727caf55cf6fa38c51a2451b1457a3f3da288391e51a2471b161b81)))))))
(br 92
(br 97
(k 7 12 0x5398428ce2c50c21c5416291340ea27d0c5a0a1451871328f647eae28693b055153a244981fd4651a89a228ce228c9f6081c54685a09d4a09512a2b09c541629c644ca38a92f28c31ea260c4e3e991c68fa9453a7623c77a8e0625ca38f8519e4992246529526b1)
(br 109
(k 8 13 0x62a85410e2a8a825d182146c5509d4a50a3629aeb110d5b89b1525d1d5826b18a528d32b2c53a8a518a699d4628d671b88c5214b509fc18f63dd1fab974359d5820baa921471a96825c4291ac145125da8e2449830d84c13c94142961312bda86c1545122248f98aa12f6b6a86c116d5490b4134830d855114647da6a116ea1b04ea29d3335d4a16ecd35cd316db496d54543ab8fc6b58dcc8396e528c734cea314699d7222ac55c5c4fcec2249eab8f65d24e3096a756092722a51566c21d48f96359da56b575c1a9b89566a229452aac52c5e8228c45adc8f5056347)
(k 8 14 0xd15443e829eb2c144aac2a58254489288c1346b245c851f682930f251a0e9f0933084993f07629126914651d35558a34f88bb050714f1b19aa3499d45589b6396628e49aacb331dee24c15e3fa8cd749c0d1b9989d9374713693538a78fa64999a263a9429e1a29cc54ce360c73e8daa12967b99a47d048fa2ac111f3447b9c6ca6294b3dcc25d2d65ac25b28c221ccd8aa643dcfe2858e47eae7514e8fa941b6d251d1f35cf73faaeb18badc49893349321d49913271b084c9c6a25645b9a499509455654b28e8223ea32bd624cc4cd844ca8455d334cd444294341043bbd5e4795924d2e22f154cd1f5456eb1668bb2c53316e89a2f1f68889946af25ca71ce53a4e54936ab0d228ceab71594493325cf2225153486b3aa7c26ea35ba4e4da65821e47d214691d4b722a53a64a5159aba6651ac5a6f3)))
(br 104
(k 8 14 0x5e4a1d945957655d63470491e43ca84ea29ecd59d4b4c963151a6295c649c7c284ea47d325891f2c54b3d1568d8a91d44d96e3bc9b4486f51cb73f91b2f27a966ab49a662a4de3ee713e5b9de49d2f3bea29ea661364394ab77185993252d153738e3e11eb71cc919265ba1c4f62e9b11f5b966a558bcc124793a91251d514685b84dd46ef26d122d69aabcb716ea33f926990a32ddde55d431574f8b88911299089579d66e958a8af22495295c613e51844abcea952d649a469a83fcdd460feab947155b9669926e63a34afa0689a963e1269923cab946b711e1471f9bbbc7590d3faae1fc3fcbd1e5b93751abd62c3)
(br 97
(k 7 11 0x1c427c9bb0a14428a74552a5910a79081c9d4e50d2726d568929249d12a894d46d039e85bc6d1771863a2e7f26c51ade2a22eb749e3e9922e8daa23891f4dc4798f1712a5a9331b5b8c74dc5dc5e8627aa747cbb939d4a8a8e55c9ba8c2bd12c78a8891cca7b1e3e8d0e2468579c423c973a9643f9d6793084bc5c8fadc93abc9bb5d322bc4794786a36b70eed75a8969c445cea5926682b1)
(br 109
(k 7 11 0x2dcab11a4511a2950413f3331ce71311ea798f1c53726e63b88b131e768b8a0ac69ad716e1fcb70e42ad1a3fa26a245e86938ab54abc428ab449523c8f32dc3dec65988f9baac8a9ee9f0e293348999843cad4349534158899a7ca69568ba3d1a9b)
(k 8 15 0x63956132a14b53b31d4c4f6a68304ccf51f479569327a9b91f1c5634dcfa2cb5f23d36e30e3b28c7a38719ed0c5a96653a8629ca32bcfe93952514af94e5dc6d2631c8aa3c978ea4c88fa6927afc6d6e22a8bb1c3aa3d3e27b6311253a83372cc938893f9521a47525dac3dd1529d32264a19f512225521a497591524bcfa4bdd65359b4725e838a38aadca4a3646dea5169a59a4d561461546b39cdc5b8399fc6f51c6c55e668f87f55d3328e2a8f2668a8bb5492f3dd154c851d8d3753512ab0af44947a78eec746b9c4b94e26d270fb1f5ba2ea9838ac6a69ce8a1ac539cce323e718e6979b92f45c9bade1a29eb725c4da9e3649d171bc8ba4eaf16e9e96251d7c334a373d3c7396637a469f2b291cbd56f3))))))
(br 134
(br 109
(k 6 11 0x4b5171324cd634d0c73a94a3cea213b96a56a35ec8aa8f5758d6495a5a8a82ecb52b5894b4122e5ac8f55495a34b689966ac682264b6ac69ac10e35bc60c553395850a64cb3064ec9)
(k 8 14 0x15f2bf6d44cb1a8ac92c6a2d342c57d53592192a13445996eb1acc9c5296fb18b1accb42aeb1ac9926596e14a2deb2b196857c872cea2a6992992de573b147beae2284d1a68d91b2a1ac95728c565b36f29aacd6ca694d2aeb34758cbc8a94a2952f46c41cb7a8cad6246ca8cb5470b77ba3696b14a516e1325d1d4a596a36b15c8a2c6c5bcad93410a92ada25657253559618d128e8aae56e2dcc3468b95285ca648aa3c4554724d3251d1e60b0ca0a9a504a3d355968957454abd1d72b75885b99745257692575731cc18931771330ede516f2d90d95cd574ef0655d3bb7af2e31365653757959619731515732e4e9bd1d93171512aea0941536daac94b4758a6653d3b6056d15e468c34ed63411634d608a355d331574ee82aca64a55c937113ada8f2f22b2b4cd92f3))
(br 138
(br 100
(br 139
(k 7 9 0x1422dc82eb135579874f143579864dcec509622e2afa798631e776d15e4d56255d826458529e9dd56822355311b71504bccd542cd12b608895892b4d543591554d5595893526f85556822fb415644fcd542b9)
(k 8 14 0x9d31c7595f7a99b1b4cc6391b4394f566bf350a33058e257813353b3b1337a94f4ed9aacd0451956274659867f13bb7aa73f1668f738a326ee71731f4f8bb39d3f0eb30eda30ecaa0cdc9b9731f5788f0aa3d565ac9fc4f89d57a8cb7aa75709da9a36e70e330d731f146759866683b186a3b2963a0cdd6e62c5cc4c336e2c4a6b6d19a5c96e3356d2e54660ceca093d2dca3508a3b0d4160d658f230afa7e73a991e5b495e053a2bcb94ac28e9eaccd60e2dca738c8f15e53a745b95e53ae63ef31354ed5e2a535172610c75793b4d57271a895954d4709b63ced8258cc344d590ab51ced624ec99d6682db))
(k 8 17 0x284d92824f9562b3175b9866dae4b1a76a79ea4ec9dc5d6e16ecd52c5bb9d23618c36c84dcecc317d34579aaac29da9ecd3d582334c311f4ce76db29ef35c891b0cd90c534de6619b6b99a8a122e6d861c5e562a64798ee736e66186c738c739865915651a24a191b0430e46304c336e2e45de6b9aca64ac9417998648d1713b6d9e648cdb3cd874160a3457cab688eb26c9ab0c99a9e4ddae89986b2b04d95668e3358123f4f56682182ab27676276b711eaf3649db045b87f55ca0a8d826c8b75cb0e46156d13044d4d92e53246d1e2e55a1fcd955d82c3186a7a763acc335d3b2aeb2ad2b0cd46bd044994257d657260ade2e1fc55d5ca0a76a32829dccc47d072de7655d634ee2e35d3b44e6a4ed17aca82b96d8bd96648eae51a66ab22661c6c61b64544c3b1a269d8ab48d33ac8aba0ae5e6b1))
(k 6 9 0x282990c94ccbb40e4614ab933263b2461c0e3e30c53bcc39ec268853b9d2350b2636196519e661b447394a4cae46cac2688bb36542a8b262735)))))
(br 160
(br 104
(br 142
(br 88
(k 6 10 0x4689399146abe0479d4425465724920070254f1428e860715db260e56533798b9326377518da4992234b93244ca9249cc8f354d845292a324325248db270224eb9326a34d)
(k 8 15 0x10dc4ae4a5b24626974917671a67591522a65a5671a35a5352b673373246c651b4c923e916645daa6ea2665da8c99d645cb122e469bab349b792925c860d2696ac8cd21c95244c1cc94b11fbcb34b9566ea750a3152e7558a3181bcac2cd332c4d9d4b2974922e60ae44387f34932a95b8b72bc5595e950fe49a8d4b03a8dacd4ca97492e58610e4ad9d4b095b3a97892964394f50c5dcdd2b7564c54256ce66a9aba991437125e50dcc8c1127859c699ac89693340cba29b6740a8c43d64a19e74b1e6cd5c8992355255ccb50c4ad3b83dd54d64d443cd2246d57c0aa215e559ac5799a7514657956952973247ce340c32dce619575bc5471c6f1230462533810938d0991a52a4894b99a48e32ed034ceb2605515343f976cb16e51d0c5dc6d9211e55a369316e8d9fc5baed533d))
(br 134
(k 7 12 0x95a2a545629188aadcb18b94f4ecc38589b79a648ba668a96353e161eeb739d024cd4a5444e8ea4b6a2992a34d58ae425aa5c2ce32a2b14c92b4bf12b0d642e8ca2de2a4e85bc5d0b52897e24529152e8cb615891aa922ae293b27ea2cad2fc492bb08bb4ce9ac9)
(k 8 15 0x16128a4cac307132b4a8b1723e6c88f2ae7a2a2b92167bd6461b65022c3792c33d528ab54c6525445d7255aa74d0b78bd85632d15a579273056624f4724c49e8e49a470b55899c9d3b26e55bd483abc9b2660ea71d5d6141e4f0b15e5cac67aa761d64f175b8931273aadc49a8e1fd6ee724e96c2c3a93a9ec8d8630cb7055c9d175b92361a666a1ceab1238d90b48e86c310b48d1766961554fa1fdea348ab4ed2345d72b7408e748c54c5c5786996eb9858b78bc1c9396e61a462de2f1b246152b78bd0d6245c8bd9d3d1434887238a6a2e4a1d9d3de2a6493a6a55d0746dce49d358bdd493a0e274ab54d968d93515f23a1e259315)))
(br 108
(br 138
(br 115
(k 7 10 0x102a3063a1e964a90b4d54642d352ce8725475a76a7ac77a911e623687a596353d3b5188128469292b0a45639515a4ec5555da4ac70631535ba93bb389db145ed4fabc9d359ee042864e998c330525558b12644898245d868f24e759274b53561a06c230ea655c26d869dc958f59)
(k 8 14 0xaf8bb4faac4793e950c925487ac9627f53855a1c9557c9c55858c9d72a7bbc48ace58858d7dea9d85cabc9aa7e9f1f24e578b15c89910f4b18218c8f11e35aacaf4ccf46291a4ca54204ea2b32750e4a9dac58617763147accf456932478a9234d38394b8da1c5d82d90f27479612e67eb15e927127539fcc52a46b52c49d4e5795250a1c29c9f93a5447ac5931713b5e992618bd15661d645e9874b438aca76c73bd464ccacc9d2a4dcb934c5d987173bc928f656840d853760b5d630b1e632eb22f4c910a40932c39e863a3ec3518af42cc90afa1b0d2a186d727c9baa65cabd6323))
(br 146
(br 133
(k 7 12 0x15958d3b2c75118e59d2c4c8b1c5873ae4d730c990d758eb6b21565eae48bb0ec61868124c58d64e79dcb44f855a5c5d9ae83a7e5e2f5ee1ce55a04992f50e2e46b6de71d645e9a623d7661983810c94884ea3cad5ce344f9ef5158c9c738a34bd56618bb176e710e51a5eab146c3408409263bd4758d0f4b3dc2057261a8c5ccbd7a28d9345)
(k 8 14 0x5d99261c8c498af3153215993aed6249d7a6245c93258d455f738e748d93070a731cbb11eab409321728124e62a65e613b2750c4fd0a65b1449e7a4392797893cbd5657a64408ab2bd3335618f721c7990a31c9f4cb1493aaea5855a468aef0b99790ed327a9787d10a911845da050e7baa57a4f4aba965a55b9f8a947ce3a2cbca595758ca3d158d93a1d9255d4b4b4f70ad9a9a654cfca38ab2e4e3acb1a2b2a3dbce3c0c9d631718607f53b0d6223d3f27a51bac9e85de052d58a972729651d15ce30e461de53ac54b51477d8de71b))
(k 5 8 0x48d1f2c21275595ecb4c95b171764bd43559177989ac5d872d)))
(br 100
(br 134
(k 7 14 0x12b2563bcc79292fb6b342074b92897cfd86265255cd64aba7e9b857d5d4b9794b95d3c624452954d73b02196a5c68b948c7bcdd3312534925188e6f2172579148d2954d4e8c15351b2162bd6f2bb28a7ae492abd8b4516355d4b4fc71d164a45e5e38e4615f4518f3f95a673b3125373253702304db52caba965a6664dc695746ca6ccef217657947452774b4cd8a52c499431b4cd631d)
(br 146
(br 141
(k 5 10 0x73d1d1f053dbe3a939863bd1f66cf4669452e8e665d2c38d3d3163aa2a8c286e7939755a63ab1)
(br 138
(k 8 15 0xc30e731ef69b2aea5adc24712a4ad35f15373d4463d0c11e9bbd9575b99132ea2625495a6bf8b2a227e9ba6c8daf9235ba87770bdaa4b73162e31452d2266d45ceeb0c7b78639729f32e962beae9fcec83875d2c9d986b116e5a55757b362f63117488e74387f2e5b62929fe9c7193a55e442af1aa4aeaaaded9a39d172a54358c9c5b8b14f8ab23cb95793b51e0e738b12ace32e64e49cd4afeaac5c3fb9caf95673a2e91d1d8f59)
(k 8 15 0x47d764e98b1718a27d4e2acc7ba8913371a55cc7162b77186dd5cbd27ccb16e5393e63dd58da3823b3467cfe2dce7bd861a9ce7ab98f7508bb34db2c4fe978c755e344f9975185838f12b9dd4b1b3eb9e34c893e65d460f2728e71b1a2a55b51ce319aa59b639bc91f51d3a4bd4b628cd36cbb060d7db6c709d639774b05db1ea24e98aa385d144bcb15393e8fab631e8e2a2f558d3b49e0f3f13f5393e47483c8ce30bb83ac6a22869faec9fb8eb626e5c93aaf3bc49d3a58a7c8ea9e3f03)))
(br 138
(br 96
(k 7 13 0x1270fe9991d489334d9515791d36e4f0713353956a9bcc93a669191d4cc589b7275591f15749a9853c9dc61b7274cc9dc8c23f5250a931d6393d5545ed5d9eaaa67614a919a61de435aba61d266f5718e9d91731e46998589b6ab16ee31b6c7938aa9c4a15e48ed266f430afe05498e891938a4c75871b)
(br 196
(k 7 11 0x15b1fcc8972812b6aa9c491ac451c63cee3a52ceb5666a12b0b36e4f0727607f53dec7393a6a2be46f313a24e8e98556a9b2c918aecf54927f559395b556c656c2e523498ec6c9d8994ecaf45cc79198f5fcaf9a83fdfc638ff6f27c63abe4f43)
(br 76
(k 7 13 0x2b63fa1691dac21e4656e2e8f186b8ab63fb9c73a2ea4d54a993a9b8af559234d455c9ed6cb23a5b98a9aa4e4cc9aa4f7326a54a046be291d11af50d6b9d2555d8c1c99a469a87f2ae4ef30de45d234f91731d273f857c8d3549c91a4e63c093748d27b58db24e859278b8b926caf91adcf332d1e4cc8bc9eab431225c94f66837d7c28cc6739fc3fad74f0d65ca3e3b1b)
(br 66
(k 7 12 0x3d47b92b811ea3d7924927b690ab46e3aa90924f6d223d52711e63cc92595853d419c085678262e153db488dc7552811365096650d5e4f483bdcdb55984658a332e868d9e691322c093d6463a2dcaf7a981545695c8f50ab5d8ab21cb93fc754217ab91271d3d48ee642f5727ad24c22acc750c4792755b2cf318f1b48dd43fab64a9374cd2783855a44f524f0724f6b658b732c91a8e86266a3255e7b1)
(k 8 14 0x19557456ecaca895aeea48d96756c79a374fd495157565cce448d8cb5aca9c1ca9972f346f5253d8bccd541439929fb1a4891bc8a12744da47225a4509842693a4a8d0de4ea911c949123812e559628cfb6b7955591a88650d232b34a4d65522f327107bc91b32f0b371868d8913d76a4dd2346f0a545234d7234f1424891746c6111edab1a91bc8cbad73bc29c919a48de723430cfa377911b8eda5227a91b66cf43d51a5ed5492322a4a34a915261322196928dac431c79dcc65946799acc346ef212a8dde72242c8dc9c79d0e92912e9910d7790d6aea8f3d554aea8e5a6aeb7176638af31d461ad5d51d6f430ae3995750d6f47955a9b2c50ef25be7aaac6ce375)))))
(br 142
(br 141
(k 7 12 0x15385644a6d24a7b354b28e99a964dd33614cce4449dee4dd9aa5d249b8d0cb9b88f3beb65369252537a7853cdd33668914a8a11355d94e999354779126719761265ea9c4da4ea18bb29d528f14e7fb79492f455a4cbb29dde2dc93952a19debb38e9f3d2be214a93f87fa7848bbc24589c6ad34f9e946a5b14538f745d5740d2611ebb28d421ef4d30692b1)
(k 8 12 0x7f654bd2ad3b14b9e9066183fbdd4549c5ca2a4e4f55ba5d3427e7aa3a96999474324ea5a8a27abd2ad3baba8654cab8194d2778d28630e9a1b76150e9654d4b49eaf3d29652e9aa1aaeb18bb049995727a6dd864e49ca6d14a9d2e2e23e7f2eca781b2c21463e056f2ce63aed03ab9674d45ccac53d560cb895d57303a88c5634c755c26a8f54cc7d992b4ed824d6b6eb26b03a58818ab9f1b65271abc848b8d439e85daacb938ea389296ab95731f02256ab2e4c7a8a0471956438bb2ad624adce4f07))
(k 6 9 0x207652175128671ac45291a1f54241d03489454093d544e3891275e53d16eb18bd8493a3e4f62e99)))))
(br 134
(k 8 14 0x639ae4b93b4bed64551eaab6c7b9c68a88f858c54562eb713f859c64ee2ac317261ad6456aa9fbcc2dd9a3344b99b45c4ad22dcd22149d8f74be2eb730ca793695b6cf35c84ee16b73cd5281172548a9408ab30cc22dcdb6290731c7b9ae81264a9a8c74b591eaa8c54571248d17bc8f330c9916e49a490b15ef354a344b5222f32d3485d1b59a8e89dc2d1711a4ab331d548b7276f3122db27661c2ca5c7692b1)
(br 142
(br 84
(k 8 15 0x53d37bec5440b14b15b458c944a97a2f50b3d26e5ad074951e8d9565913d45556628fa1847d5e96d4951aa120e9ba8a29c42a6c4d09ac529e7d4091742caba77372cd5618499a5b1512741d171351ab110b3d47851a7ae73ce376117aa2a6e0af9eaf424ad75e92ab14781fdb6c525ab10db4dcf4b4c956d408bd3ccb78d9c483a6e0c6db39c9e96251af51e42d37558bd3ce374918a3e90a0fe711f44da15492e88516126b34628c21870a5d15173a0696d6502b9)
(br 92
(k 7 11 0x1d6c2a6a7c9307f73aac2ad4d4ee1618c8f8badc45d6e2dcf330cd74b095a9ee7559e61b48da2e852564da056ecd05b8fe7529e81a0f51739377991547d86a31264889b4287d214d223c8aa8c368ba9f2ad02db)
(br 164
(k 8 12 0x4fc546109f8aa7a9116d5b93e489d43088f3e92742d22bd0555b5222ec8f4aac44a8c23dc9a1dc9523d625ac9ba3cbb8aa344a91548893ada4991b5ba54a13a94b1b72750cb75e8c510b2dd1e750c6b698a95589649e98a3e9691d459937153152219acac551a1d562143854b569248912c46d96266e1458e554dcc8b166569be9a453c7f27c27d5fcce04c611ab1314234c5c2c56d642c612373d23663c548db15ce17b3d1d4b10cd8a8952f67b8927a58db458a351e99)
(br 172
(k 7 14 0x49df44996e95186911175b986751ee1fd46539175ba042864e5baf442e0e8ba6e22e8f22caba5cea53c7f409374aac43170a928af9eada17a929e6635ac8a9628fd487524f3d314b122e818cb4b61659c885898a9f1fd4f17a96a07970fa62eb48aa076b27a58a3c455b94b58a9eb9ec22dc40d279e98a8ab9cbd3cd429927a5987b9d56e1fcb73155e2644b9d48158846af4b71ce859e66b18adb3354269)
(k 8 11 0x2eaf53155118a5e8e7429ea20683d44c52ce442f67a929ea31b4d6057d2cea45b88d47842b15ce3d6d7612da31c8dd5e7a10a5ecf418c8f9e967521d4c54f4a898a9e84722544753148dcf5423353d31a62a2a6343a90a5ec567ae719a6367b6b23ec3892a26293d1649eaa262b9c85daca8a3f5216f3d2d6b111b73ad6c5b095116f3d31542214591c436c495e99aa116e3599a750b742cb22373d4956d38ac43df52389425160e8db14d369)))))
(br 146
(k 8 15 0x2a5eebd1592f48d01d24ca113f3b3191e997b8a9534992359ab70932644caded25483a91ac311ab7acac447d151c91541d8a41ea21c5515e866aa262a6466ae48ad650246d6928e5b8aa62d2450cc58ba0f5958b9c15e992a4b9132cd5b96216359524b97397920759524b961c8c7b93b5199ab48b730cbe9a4be8b72aceab9ac8ab548f7334a314663873a064eab146c6a8aca8d73aa9ab712e3364e51b0d32127a8a654924ea2aa57a2d63191e992a51a564a32b2bb1465dc54ac9595262b4b292b1ab29dbdc4b4e7ac8e32ae932758c2c2778d5541c8b75a0fe499c7513172a45d03456faa690b38c935e850e7626c9f9399ab927b691aea29439da4ea90577b926719173f92f57d8b594092719b792ae5087f315335921683a07490f76b95ea94686ba4e9daa49dda5491366b98657d6562db)
(br 138
(br 92
(k 6 8 0x13b85adcc322e55943615559db6c51bcc2d647ade1628de628d8645d334b499d8c4fcec57c9db699)
(br 164
(k 7 10 0x11f1b61fc7573c9c8d9c72324ec50ba6da467993639d5ea924e28de64ce164f64649db62bd52bd146669b630e1625cb754cab46de68d2161cf274b6c239cdb28685ccc93cb52355923a99273cd238d96b51cb748cdb29e9dc2e6eb1)
(k 8 15 0x143273bc5194e3d55a8107555933a9ac448a8677902204755892d48d33314bb266b7312ad25a99af491a668dbc9426924e555ea334f5cc9272bc46b0c9395e49d2361d64578db28d8636cf793a4449c39544ea29c8d148752052a28ca762b34214291955614355cb52748f12f5bc8a72cc3f872f51439387249d23a8b0c45dde49c39544feaf2c93307262cb43dd997a832ef67f55cc7c491a62c9ec21cecd24696a4f5950a6436cfe9981fc8b2ede42e8f342cfb61156518831dd6e81081b08e2b12168ba359a11a49d327f0e793ccd5e23442e6691a051b163376b93728c55cce76a9)))
(k 6 9 0xda9d4614f53324ea724f1f27a29d1fbc979217515c917aca048b8a9ac28f2468baad3224f0b41e922165bc5eb2b1))))))))
(br 164
(br 104
(br 142
(k 8 16 0x58e04c922a7912f5bd1e4bd5362d5641d8e30d47718b18d9941c8a2589ce52cb185924a5ae2c0aa37d127d2a6a54971324b1a8ae450d8e3171555943719722a4e32ee362ce9ea970b14bb2a7a2acea52bcc2365d4892a52b0c938916e5895146d7646e7a38cbb15e7795151e1eb1618757391b16ee320e5ba36b1648b127b0f52c55d6e65c9c5494b528b758cb617610931fd6e16e57956c1b348dcf4449274b6195124c369fd922dcf330dc60b761d5d2f3ce3e1670f46c4be1e43e36c3588c734ca1aae54c3c55d6e839972704ade5513f926449632d1575ba874b85a64498a34f4fe8f9e6132cd1333d16e49d2c87b8cbb24f1f61887a5b67137b3a5493d64b08c7abcf44f53b5b8c72dd874b85b045646b2b34730e1630e06216892b21770bb3e342643b79216b1968b718664aec77ac6374d)
(k 7 10 0x5d58442d235285bc2d6158d6449d0b588734d1231734dd2db0c9e162dc6cbce1e163474f53348cf38dcd485a46b285bcad3308de268ee7236a1c8d9232d3b16eb930ca1c8c5b8a32dc57c1d6264b9e6b15))
(br 100
(br 142
(br 168
(k 8 15 0x54cf4a12c49da5618491c48a9cec63cac2ee57b1428c72dc7198f8119a9da569edaca5a8e9ea3ce74c85dd1d2715663cac31f0231ed673cecc489de7d89c6adb3db0c1c739763bce74c8db3ac93a3ce72be55aee0e23e1f2f13b8396e2ee5f432a623ca12d6738e73991e91a2829e0647cbc47c9d56cb3222e4a5894cd2d6a2e4579ce95f11e992af1a52d9117a628bd31532548e32eb239d11e73e34a228b6b20e8f39d2258545176cd4f5422d65dd7c872ad632527aa992f50dc62af274bd5650d8e5a436cf4a1e5471a7a58db45a12b4f5ee2ee4eab24e8f1ee5bb8cc7b087325e93aac8396ee324ec7be8f743e8ac1)
(br 88
(k 7 11 0x57d3b236ab28621ea5a8e0e0bb7ba8e3649c2ae4f2f50c499431b47879184350a18dd7d3b5bd848d91b51897c9c7791b1b4783099b0f49c519165dc6d6f4d13d4ac8dcdc368bb4a94495a7a9ba8663af8892446d5591b50c8da8f27a68ab9db04617625674224ea5d6585c887928693a368f2ef1a43d4b46ed325)
(br 96
(k 8 16 0x13750c50e5e52e6e9dd850d29a86afa5f54dcc897c6d0f52f4a2f68a23ecd36c5dd2f1a6119960545938bd4ecab859452349b1c743c6a245ea5e9d96f5f461a8e23cbb39ede43f0f9993ac624ef71277ba8ea7146bb8d85bcbd370c346e6e2de5e95e642f65e9da57a5a588da8f5f42ca9b496150d1b12a42d1f30913892a68b651479bad62bf378d8a5cdc63c9e8626c992358915663a7657d439be144adb45b1514254b821b499247226462a49d4b32c49edf1b3065597b575370252d1bb482ac9b4298442c9455cab1d6c738cb9c6d1e7391b5df04b4b0aa6836a64912174b9128ec4a3660c63af4ababa9b81cc90f49d4b1571bbe84ae24a9a294b42c336bea6a770f1895ba4e54c6ec33d)
(br 72
(k 8 12 0x5f4b95352520e659158d91b32d3dc482aeaea1b2c334c29ec1c9ea2a62c6d3215e54b330711e55b2c41d0e4798e77c6d0a50c9eb2c9ec6e9b8128a15277bdd0b24e41c8f71a1661c68939def724e4da86e342d1229a92b2c3ea649799692d64538f6519e58a4bccb12765c2ca5c1c629df1b9ed844bf4a1868a1df2f2172550f1a5153521743bc92f50c7794f1b6296f25e839972725f4552c7798b1b9e8ab32d1b157432162b91)
(k 8 12 0x237455f432d2fd2b1a4bcc5d8b02b4e448aad25a72260591be866985695ca14beb0aa2b1ad8ad26150d5158d6c569c8c94b4a1a46d734d29ab690f52d4742eca36d4b62839ddeb7c6c4495252c3d4b9e91b17a54adccb19652d6ec5c092f24e4bd774728ec518e4796ee342c2a61ea58ef316373dc68f725e92a6442e4a8f176cb2d685a1eb7a294526eb495251ce342cc21c6615a5138d28a54d9460569c8b148da8a49cb732cb7c6f021b6d22368554cf54361)))))
(br 134
(k 8 14 0x48d2f46c8ddc44bd0b93e44b8a0e3cd0b4ed37250e7938d9606774d0995364e8d8cd928658cb41eca50efaa6c9d1b28a66c94c36125e8d93b9282176165c9d1b27725be80eb6185a8ecb1752e9914cc8cb0875315332f0c349ccdc888f26d07508c5b0c96b224e6dcbc71a67233ce9a910d9c4ab2b2afa644692e57d5c44fe47596745653b53e5f892e92746ec249c5196f23a6885c9c5bcec87a2aaed664ab1127859e636e5e30ccd19a61dc45155e6199b6529e9dd3646c1)
(br 146
(k 8 17 0x938f549e8f1b13aa3c5451eee23cb9aca770715358ab2b896b54c32ca7a396e28caf2dd9a28e916184bd6250aa36f0b13fd864e8f11eb5a7eb92a745878e314d3d6c6ac8bb93a3c93aac5dae60e29b272c2b8d8d458dbcc8a92f2b335879594ecaac9e0edb18e39cef818c78d90346e0f230c7998c71965b98e8f8792fa5852d1eb5c3d2fa285198e9b9d8b1053b2d55978c72749f182a73c8ab58a443c9b658a6e4e14b244b1acc3c60923451665588fb0aa24bcdb5f5822dd63276184be6687a4eb124e4be8b5121e4d57d5664ea2d84a2a76aca85730b)
(k 8 15 0x16e87a0f27162245e71b08dcf5229912246d0f58d348d989565915c4ea3ceca1e63495781302c8e2479a377130359488a1c8cf3508f30eb895c565a88a9956f32dd4311e79a471b216606b21973b1ce30d1d0bc4a4432f12b2d44ba55d07156f346c23442cca5dc4879c9c79caeb23cd1b9ae045c8baae4a21e7894d5235119a48d72a14c8610ca5cab2910b9aca850a246f533495a7b8925693d6431e46247278588d98f273368e31e7653d3f32cf347d1b19b33b88aba873318f2718f2bac9949d8f3a38e354cc7918f30f361c7d1b4cee250d2318f2b18f27ac8b58315))))
(k 8 16 0x1830b48c7990b48d874d06189760a570b48d63591864c94665a464f491545e7350a1798598af79c3d8624f0b41dce39c85b0e9a284619e751186999a893a6aa6c2cace448d89aa46176121f51216a6ab2c15e89d91b7986b9867a9734724d6b859634ee474d0c347946919cf3526623d6f5f4e39380feb361a3cc11865cbce1e8185dc2ce783d6563250917990b48d8624ac773841dce48d8359236b090b58583715e8c32e4acd4c5668ee74ec6ba6630d6f2ac41ceab954eb30b2b323588b093246a84b0aa6911871b50c61b2e6b150a6b1dce48c91a174d618c312361d351a0ea47ae460a4e9d84e8ba8f5cc2c5185cd1d1e8594f39caf91b0d630d)))
(br 168
(br 104
(k 8 15 0x564619ce225e74d1962e56e42d0773889564812b23a8fac91528d79cd485a4610750d6f2b39c65989a1c8d92172919ce83adc64b2e6b15065c2cf3968f3133710b721ef34cd65155885b9cf271ce79cac4c96323a6c34a1a5e65893aae164551f739e639d0732c38cc358bcef238d1539c21d6e5996249d570b12dbba0e91bcc9ea9a24d962de868393349de7790cb50e2a7191f739e639c5096655c9d0f85e25321027f2347524ce32c45bd0d54e167190b3cd629916271a16799ce89ac89f23d43132439274ce9a29ecd52e76b71deab2aea690f49e8643e5ec31338fbcc9389399a3ee75c8ab0fee72f24ceb2f310b3cd263fa645d92743e168d08f2ade6b15490f5345bd0ca2aa6cb25652c8791aa32c66a5d54b9dc1c718af2a5622be872ad4d5dcbd931d)
(k 8 14 0x1072d74d5642ea9aacbcc3265e65864c3d1379cd42d72725f458586b9870b48d3241c35d27a392b50ed70b39d23588d749c87a46c328e81a1683b9c43d86f30b3a39137990391af4b78d330e6ea99c61730f41d137992744c5cc1dce40e46b1ac963173592c2a9c4d230ab172489d454eb2bd2a6b189b9cb18b1ac99b163b12a471d664e2e55331e66244c732def0b9a875d1c938bd6a626912267d3d473a0685d1449e1e83d345885598f13489eb350a9b9cc78995387a0e5152785d65932529a24b590c193d356224ab125693d35ce09961d3461ac6470d))
(br 134
(k 7 11 0xb32d42be4ac724a9792d4951524a97c9e16ab25a85a46a18489a327314489a3459788581d317229192b0c45d0b48d8625ee730d1b4d0b0893b0d332f969071872fa68bb39c2863fc5d1e51b0e4ab11475849da8447ac64a1439122f6150c5864ecb0a1c8ae223481286c32fa2865c5c49dcf2f15e93c8e9ac9)
(br 146
(br 88
(k 8 15 0xd30a3ded1ec30bb569825ec9f54d1ed73dc9dbbc719a62e48f4dd77071a64b5275d8ef1a6b79c72716144d2747aa57a1268306353906992862648151e4e4de6a644488ea732d49a98c2ba04773fa3d8622a584e393a3d931712f1fd860bb34e8f3d50d3b8a8a3947b7a3c45e7aa1a8eab166b912e53a0e57b8d3793823e1e5395ec334c57aee5a20eaf99bcc9694b55d814b49ddbe4e2de8f296abb0296d847991e56ae5538985ccb464977278588f28f6154e2a26e0ee725a4566630e0723)
(br 100
(k 7 17 0x11739ca394342e1ea5a06c344c718a3c5d0b5598f27054957272be2e858c789d14899477387f3be5e918c8a2697accab28e16c11574ed4742d0744e4e56e968190b87839d0f2721e85b0c3998f13ccaea42c5ec4e8a14e4fa06a5c5d0b1530f14d51e4e87a9643de6859cf9915654a261525d85d15021fcef39c93a8b0b60d8440847c4d2f21cea44c874291321cfaa1)
(br 154
(k 6 10 0x4dcf74f49911761933799175e8f33ad845e956639c64dcc738d124dcc7216e3bc8739e77942d722c6abb0c61c2cf339ec2810ab20499799cea1)
(k 8 17 0x23ca3b9c93a8af31df23089ab4c53bca98b8ef50dce28a55c4de7912be77862c192728e448f2ef73893c5d0744de76122651d1593a8613f5f20c97a26ef8b94391b0423d4e629de215524ed2f1464da2a83d1dce29687e048ba2761798ef91a0418c3fa3c47a7caf2ad86858c522ec730dce32cc50ab2be2e85a261fe1ec3798799bc3ec8c6197417aa6b0e2e91837b1cc573861975e7790d31fcc561a16175ce10f619746d79d87020c64793e5794355b0d2342c63b9c8987f43d1342c4b61bcf2222649e863fb0c59d53a38931be2e8aa0ee71ce61c8c49c9b558b51ad134bca361c2d8249c99a4ed738cc712f6b98ebd0639791e5a9564f863a18ab2d55f50cfe12f2f1fc9f628a385a46c319613ea5c5c3fc3d86f31074554e2068ab0c4db1d561566bc5d0b5ab9d0226c3e8a7628af49d8ee73cd4299))))
(k 8 14 0x4bc50902f3102c30b37984ba970b26d86991865d9ae48d3654ac4a6a86979620d1479971748d8632c58cbd9225f0f04bb0d0250c5de7352c2608bc97144b04a11ce4fe2f614c8b9054cfe2e85d856219281127a3a76b142c51ec223e0ee70b1a1c8eaa4cd2b4ec5864f47060b0c60af42aec32bd82c92c2b1938bd95c5c838c1ab858c5d47b0b9c71b12b58c7a1c8e7a186899736113d53ec2a9a44177613a932a116218689bcec3432a63cec250b2e6b15))))))))),
    (br 136
(br 78
(br 88
(br 76
(k 6 11 0x5859d0cad94e46784dd5a89a3d866911e7595e16647b3e260d28f61d6414c65478b30a389a0c41e4e89a3d9e13eb369a4427d5a44d0739c236359647573aac930f29f41838b3c9f26687abd1ecd)
(br 156
(k 8 14 0xd932445d3b4d8388f6738993357838afc9d99d1761833a871351861ded5736461aae6c8842be264dd863b227730c322e26a316db445d3617e9b9d96560499a2e45db6263bc3596647c4c69cdc4ce9b0d61837ccd5e691369d84d9ec67a3ca3898b528f335792b11f13434164d669cdd87591134391733cef6187991ebf4d899cdd5f3124ea8a8e3ccc399913a98d919f5b51e3623ca37191330d312934d4366ea5)
(br 164
(k 8 15 0x53cb68d24894b2719e5d9335fcec9291668b3421c9130d9e4f8c377877a0c9b578a519e6694a612446694b516484926c952ccd23bccf3c9ec618da334bb3a91a28751648378a645a0cb32c8c33ca8c68976335310892a1fc61a44a18fe4d9de9acc4ca0c6cd18667a445f88ea19369a9df3113526a94c238cbb2fc1ee9a43b0d1a1bc8b17ec31863119a234ef9894a6119a52d446197e30c8b1de6f67a44b211a3fb344399f310de61a44f22fc22e4ecf2ec3190b4399ec334a3c1df4f4eceb0875f99e69c9d2221c7f6681bd9e5fa46620cf479845f88f778c22983937a44d24945fcccd12b619ceb938319fc875fb0cf2ad)
(br 172
(k 8 12 0x33c33bcc5999e619ec67a8c469228f0feab9d69992242c359fc5d8ee5092a22d7f07338eb2bd131dc3bd9e5da0cb3519414543fa6265176669868d2546191642cde914796486aa62fe6e30c5fc1cce15ea12ccf64dc9b9371871399d3426cef6199e5dcc46799a5d8ef61c951e69069dd6ca364e34ceba8a84da2e6193330d1729bcc9b88d3be621871399a3c5a9a2619ec67986a3a6830ccef31de7b26293a2645d868f28e4a79)
(k 8 12 0x1371233128f4d49450d449889192a6e22f4d2673524e9dd0448c960e6706b3bcc2a88694c52a3b8ef4d8533446f419ec418ee2bd36a309b93935899d61ed865045322c9bb0c30ea249cc3a68b6da30d5d2832527648cc9758711ec8f61d34568f630d1f35349131a65317e6999e6f0574cd1ec3489434dc61d449bd0535528d148d3745c4ed8675936569174bd1ebf08f619a70f2264394a1bd22cf98b649da864ed9e49e8e26c52aeaaec9caed0e6617f274ecc36c83460e671eca36485ac9c9bc5c5fa0ea1cccc911e1652252b666a51c87b3c8b9a2e317e2fd36a1ccc618c31cc9b23cad5f88795c834cd9ed90a63d946c9989332c2aeb8c1bcc3488c398b6430c53798f651b264a79)))))
(br 80
(k 8 16 0x4cc679de49226610fb512268392744c8577aac3348793a9c9995b393470d698ccc9228e35cccc228c999f4cda8898b3c89a5f3325f1548abc6683d8ce411f4cd308839deab12f99a2a12abd225b44bd5e7d336a22bc9115e85aace70fa98b6c73a34922bceb4c436ce746b346291a912c8ad0cd36cf633d965691e610af679b6490db1292a66a44d3491ce2147d6d8e74686da34750db19ae7469242359a1bc8d57d44bea9a36ce746a44b214c8f05aa1acf36cf66591e4916a9134d6436c66a2648b3cd209167ad4ea79122566a21a48a1a464a469a276af25f27193139a9591a51a8906d9fcb527698a8c93a76aca6333579314d81e4f6751a499cbc57b6ce72da98b262739)
(br 72
(br 138
(k 7 11 0xc31a47515e3bd86990afaaa4aa094318657cdd25bc8ab1e651a9c28e6eaf98b2450e6a324a226aaf34a24208db2fcf2668410a877b0c34b3531b28bf3a8871e498986c1a8cdb2fc34b366a30c73b347946d24599d69d89da662cd1b250fa62aaa265672b618cf08d95b0d5e1667911a591a66359)
(br 168
(br 100
(k 7 13 0xa395877987654d55d97a4b612aa928c2329654d4da4d4fa8917e53ece4ecc3a59b649d3b53c57d843acc39a94a8997925585192caa6a26262525630e5e899134cd23bc92b26a52cbc99c4d1244d5d8ceb4358bfa18bf29cfacd0cb5594695)
(br 68
(k 6 11 0x14323c38f126cd5449d2b48c77a272f2b289ccd8630caf0fb1367d94618c36cd3462b126ccd45f95e28d2f44d86a5)
(br 164
(k 6 11 0x49d7e62b9c10e4912b19b292fbe89da8ccd29e9da4f2f4c8bf52d2f3351a26e95ccd0b52b0c4be4e4d67621ca3335322bcea5bce352b3c39d3291a5edb)
(br 140
(k 6 11 0x1654a46db45f4752959e30dce39cf3132408bf3a94acf9393333e461dec32fa3a94acf1336197ee795d742bf333cd7e6285fc9c15c9f99c4d9e504bba47372fa569264fccd87651965f885b0d1b25)
(k 8 18 0xc52acf327689b3c5fa5e8992a25fa944c5f54d12964a24694ac324e899654d7522ba9a994351f469889b0cd324e89b3eca44e9a9a89433c8d1f6caa6b34b253493a27654d4e21cf2b1cf2f18713b0887093619d6a31872f1cecd44e4a30ccd868870c3aacbd130b38986d195876115a519c5b239c6d99b2722666c9523bca6430d13b2ada86a4a4dd4d43525d486198b4d03ecad136199e62d950d15f254c87529493a4692a66f22bc69acc628d48d19e6d156679e7b12de69a0e42ccf3cca2409f49b9c7950c68991e409415294146db44c902e08d35291a2948db6af35d1ce44d86bc90b30edb4d24e52a9a48d1b0d0c3a68e746c94b359)))))
(br 204
(br 146
(k 7 13 0x24ee7226c91922c33526f4d6193144ef23244cb0eb6d9097b0caf25f274c48f28713b79275651324e89d8493a277dadb3c558579d4a1d359ee30cf66897ab2ef33d861675914f2f93c2c4bd867592f9396189a622fca34bcb8c4c8232a98b0cf224ecf29242d7ba689b46b0eb333)
(k 8 16 0x9b883c9c93b24d9b094f58c4cccf38d7f278cd049ba564aede2b32bb194f1c685d04bdde64e30ceb2b29797e6dc9e67490b399b272566564f61a0867a1671cac36c95e7d0f55d9e71a17272162cdc72f1862fd2f564db93cce9215eca94b6f2ded914313f2767ccc296926db8e635d13319a4cd872fa48a598933a0c34a3a8238cd945e6e21adb20f5945c28d321ad4730d92586b31399836d5999907abcde461ce61d850d2c2c93643cada86b5242cd8db50d2c8992d6c3590c3acd26561b667d2422e87b0e667199f5911743d8667b66634d25e2274322661a4e7d23c2be32a4cc461a2693d94ab9134bedf47226b1a4e49eae49efa36c3b28d73b7d6d9e28c98d2d2f19261c4db222698d2d63263571b727628c349c649b6618db30cde51ee630d471399867b3466cad2f49e1735))
(br 210
(br 154
(k 7 12 0x28d2f33433513a1aaa526624651e44d312928cdbd61232a4df6ca22697dbe8ecf15751895b0d31a5931978bf2ccc389b64a58b366861992895265e6dc2c336322cee26b42c91ea1966cdbc92724e9db369333)
(br 152
(k 7 13 0x232c5232518f6478d24694ad929a53a7e9396f8788d0a5bc9b3655362f331656ca8e2fe66f307b32d3e4bcf328d4e4cd5ec90b2a9b5921ec95266629dc6db0aba7f6551c3c9b264ccec252519364459a481324ae8d9326cb952ba929d447a9464a926cd36de27c6f22dc6cf)
(k 8 16 0x5857112b25689ccec248d2b4cd12c918638d554c8d9d4885cac999e4cab66c239cc32570b2dea3a176d1c7552c86513426a94b69a513592aa1863ca0475b093342c53555d4dc592c497d1d6f21124def2d90b32acb22cec244c2ce31562bd9e7992726d0b24ebdd348d61cceb325075b08c516647b0c32cbf13e49b0e677907924e669bad4579965f99a29ea9df5862ceb9cce464cce39382fcaf99df4e395d74a3a6e2947549d2baedb430c47afe66226cf3ac96b319095a9d574ddde939a665853b0d925857d045df56161a4f0b0bf33507464ef93a576f6795953ccd49ccf27693c2d8a27693b3c97a56c936dc619b270e730eb266cac93a9f2fa38539cd8b26cc31374ad875918a434254bf8c91a629456f27d86464c557d3c33cc359d2a39d9a2ae5e2b57e50db72712742d866dbac539665f9c683cee6749)))
(br 174
(br 113
(k 5 8 0x27d7e4c44cc9d6657b3c4392a51a96978a35fb2449d564bd5edb)
(br 153
(k 7 12 0x4c498ee4b6a4e6758d13589873cd59b7db09136c57d496e243d173cc296decf98c646e6c2449718c9190935be1fb998b24a1abe33429b171321eb9a9629c1e6a324791279ab364a43d1729ea9c9e63792cebc8c39888d26d0b10751996abc58579965f84fd3d87191866797f25be94f41ea7591ce2fe1a6356d12fc6af37333b19342bcc3ede24e9d9d487d34c6a36c24acdcc66fb49)
(k 8 13 0x4d4989e48962498d643ea62c908762d57939a677d241d4a59395e9894f89c6491a6228e569a864cc51910e77d26de26b19526fa46493d263765232a4893a271932549b08cd262db2776744ede29e9395c9929749133138dd6cb7a4e8991349dce2ad96132ab6491314a411ce44e2e87e2c86a2695a658615b92a268cdf56143566d916649d2f1cf2b5392b41caf52477a26556576f46d9f4724a192a9a9c8f879ce4d424f49be8a3b7ac32b147256789292fa4b0ddf0b)))
(br 192
(k 8 16 0x17918693c650d0c312a4394689b3c7918648d9ed91de9399ec9b29193250db6cc4918cf3c8a54486199ebf2634b6c8cb60d4b17ee351ccf14b57b15934d0f252db249d234ad923668233c65946c998d5446482668779cea31ce8bd2c61c4db2314a344ccda3898b2498a5689b6498a768999b19276669136cde4a583327e75899b666d944ee2621d9b476784ad9ecd36e173526a408ea5f535aa8c328cbfa6a82227122fb6114666d06325353526466a0475bcc9449ca5cac61cdeca2f355a086291b272c22c9132ba68c533ce342d6319e85c9c5befaa6d5e4b59)
(k 8 14 0x44c811d49926eb5161ac893afc59d66334106da9f0e36e8236e66758bf4bcdb3ad632325f48b95d6586256c350493ccd9b4907510e5296469678cf36c6789a629a45191e59ac8a3a86cf8c8d6ab2cf6c8a3b0c5799f414cd9331133a48afa0941525593a8b6d253152c341c727ac9616c9615e5923acc31b675a777d19ea51868d186caafa5282430d9e410cf38e4e30e5759a48cf0479a59f5936426d9651b26635511936493ac689b26c24be822673f3ac5f8e397c9e921931324f412666ccc498d24ea26462acea0aaa98b249899b4946c9436e4e4eca5448a31864c59ebf0d252a7e33d8649dcecd20e98b6e9218698a8f271c644e66a3d0ca3d7d9224e9da62bf6c859224d9294619a475256991126c8b22fd133493240b14859ce390c34ca36b34d)))))))
(br 76
(br 82
(k 6 9 0xef32c25e26778959e477cbd4e3349bcbd1347b0c679c61fc379c666af10d23d9e2248f8588f99ad477913389a6b3)
(br 102
(k 8 14 0x11327e4ce26113ab8f68ac1d174f85b092206a27f2a3330d6c373aaca79a22a68dc9d254d6322770f49e6e8687d23293d9d0d958939fceb0c232ea3335590745d0f186679b73f12bac90fa7b9c8798c3ea3d8aa70e32498da88e32be9aa871551835c549bd1e1e435434d48d21aaf913a1a6a491847199639d4e47d4666af0fe87a664dc95a6f990f34926b19359514d52524b7924a9ac643cd26862f33533abcd4519524b24647924ea4a32691651ead)
(br 52
(k 6 11 0x1de9ba36794bd665588736d2f56b0c23d3738db633e5e454cf43abc32cc56d8599cc3fa32af21d9e364aaa1a49e9a92a32cf19e5793eacccd8713)
(br 172
(k 8 14 0x24e87a5e65bacb3ab68c90f49e6e25f2524aa6cdd0d65856d4db3aaa4bd8aa79589cd556725ec52ce86a25de0f72f26e26f658c9de795992f23c46b2c46acd0d21e8b9cf3706b2ce1f2b10e51947455519788f2ccf2ef0c8a7cdcef1de869948910e97cad191969592f4addea32ac3bcf23be5eb33eb0c36e664ccfa658e706b6c947ab89f99aad8639c873acc35a8c51de49ce6cf1dec359c4c979e673887c9c89c659e36dc62baa3b3c95a3293b0e66256c333e2aaf)
(k 7 15 0x2d4b321c899b6d88c9366de39cef339138bb0c6196a59bac44cdb3f94f4ed1351abc2930b3adde958ef39e265453553c49e9f373bc778ef4de6a651b69aa244ee5f2b2964ed471926ea78ca8c92f95b154e1ce9da8ceb1d699933629336593361c4d5642cef1ac93cbceb0ce3b98673c4d664bc71a964d65e8719675a76a311e86a6e71b6c519c65453999c4d5e7d)))))
(br 100
(br 81
(k 7 12 0x4bce743caf3ac6ca733b29a9a88b9cc4c51d5e7590733e7689e0426eaf3ac95a6f3b25f13b68b4a18753587586842d0d0d288310339960435af2a1d44b2cd2261ae861e61a15e89a34b2a50ee538ab27d233ce6e2bd474fd9e4d4c5978b79159b9244d9e61f31)
(br 66
(k 8 13 0x3ac93a26759a4cd0e34cd1575849145173113661a263499a33d3998913136899f4a1b35312d8449a4a090b929f48bcc5d61074aeba929f46919f3199aec1646b619161646b50d9a4e5510fe75d5424c942492744ea244e73653e837916d90d6378fa4593e7799e4929a3ace662ab2a29c89b1f44d9a5312487d4c5d6184495461e0d6439b67d4c4a8b34feaf0c23c943a88ab4dd1ba0a72124d91e5399891b38c871e52f1d69d9aca8a825919aa5a5f4319e999c731ae8ef16495d0c4193731a6871a1649364eb1feaaa5)
(k 8 18 0x24c8b25c4d90ea717661a949999a6d90eaf26e77899aecc35293725d5620c9b3bd5e267314ed4b36c95538ab29caf156344a7c090421d764bc9f5594e44c87579f421c9b24b135d9131844d9bd5644d5e692de86a6ea505d95e7da7835aecaf9295d5362e53b360e671362f66d1fcd94394a13e954bc2bca587d8d8617e9b294315559b8559f64ac3266afa7897aec43a5ea5266af7588322c471fc41916938ff3550d1922e4fa349b22e9fa6e2349bb3a1c57b6c67a6e1e61f4b14e5590f4fa542bcfe4698b2f988579b4eb0892355e1f4791dc8d22d3f3389b2c27d2f8392b21d13679de33493a5e778b7a6f3187b0d4e4bc9792530e26ef226cf0879387d758eb26ccd9d93389c1d5620eab30d4a344c31f424cc4693ac979b67f13718551669b639e2697ccca1ac2a98db9bc3d5e7b)))
(br 108
(k 8 17 0x14d1d4cb234932ac658ac95a32c835fb3ce72ae4e870bf55a6c4991a5596628c3486739c773aacc144751a56a569562ac751a5667308f5a95a8767c4c4590e3c8e733c9f29d123d8d8d4539505952277d53444cda3c8b6da08e86a2479066b22cc73a8c3c9129f112a73e818a99dbd1b93e549ba2e8784fe4d6743e4e29da662d94628bf93d366226e2fe5689d550d12ac519e5f93e4bd1910b375390d51ce74dd2f5188ca6ea728c5b6d22686a825f64a4950d4de9a26ca6b14335913e19c7b538a739c2b4cd467d4087f33c973cc7b0fe4b9c42149b9c57e47a7ca6a768ca265361a2fe365353b11f0f29ae79bacc8b8ce2cc73a6c6b428cf3daacd24dd1944c559a4448d359146559330da9996436a667953cc51ac31e673aa633ca739e369b9560a797cc429ede8dcac4bcf251cdc4bc4d8626f2f44c539c69b9e566a5)
(k 8 15 0x127102c33eada28c519644deea4952d9493d7451c5395f33618a396fa7a876567cc4a0c9492a1a234869b70224aa3408931d48d294498fa428a34094a46e6433cfe368a6144a5234ce49537478679de83cad3711b2551e04b359046acdce0b33990f1367819f6598aaa3be4a42e9a24e67592caaa933a6867d952514699d36b2496328114da38ef85925536662b3338ca3586790fa188a53087799f310bb4387b1bd9e7390b32c7b559f42bd9e739d419cea4295d55467db4b2c64c2a5248e70822cc41ac8ef2ccbb3ea622b30b2773346b0cf3490559a71524f3361838ecacf39e264cce715671b3d5e10d57b3c899e6ab226e73a861d1c49ce724ea76193733468a319e7192f0e2a399924518619c48d999654b39085a66c3469395249c8e4813e93356472492234c34928e7184da4ec399ce54a89)))))))
(br 141
(br 107
(br 88
(k 8 14 0x24ace9db0c4d92a608f6b526f1729ea1a765f4754ee6a5f45faea754ee8259d7543498d3cc597d2baeb372b6a3cacb3d0e9ad91656c965b49470a72baea41b6569a694d8e94721769969e49da86b48539d53b2866a8e9895a65a892862774f8a8c329d2d2fd43ad88bd9ecaa3ce4b0a560df412ce9db0c6da7685a9cce51d0b1d48718aada8f4d0decf4eede26e8f2b57e4ecb550687492c21829b23cb325cd252543434a3c4d2b8e8a49e46d28d9a25b3744c21d2b44e9a4ae6a96d850d12bb78cea1d252299)
(k 7 13 0xa7085a6a761ecc326aa1b9d6aa30a6a62b56199e952b44daf430c8b8996744d2a33c9ab0d46a5146468ad28db614689a3cb3d3d3f61851d0f6744d7ac110e254bf18aa344d8642d156d8b529cb3116a367828caea4b3cd942d4a2957a9112a6689528db23645ed1d4e36ca729e6da8d8a0a54b91e59c4cdb3345a96662a8d9e9913651840932a30fa4cc4d9e44d7a42db6a1))
(br 95
(br 173
(k 7 14 0x2d449a2e7316a33d4e870e62c50ea52461a25a9d56722dce8ba6ccba2aa4937c98aaa9ad9b39174dd16c323250d92a4adacd16f59dce29cc39fa5639cefa4a871d048d951d27e95a92a1ac59e26dce4ad195253761c9c8aa9aa5871bbd4a45d3633e3a33e4e66862c652b4dd874f12e93aa618b274fd8633cc52c5cf13)
(br 113
(k 6 8 0x9328ca70a329d22cf09156b6c28e5e8b94129d1748a944394a29522bd117439572b48f52823662ad23d22b1)
(k 8 15 0x5b4afaa739262a0c74a7869d5d279892730e6ea1d34a5abea9cd44dd8755085529571fcab29ca364853946c91467153424d4a5694e874888b11e91589715d56d2e2b6c754111a5e8c3a0d5429e53cc52249c73cc5364c49393bb6cdd874d0a74888b29d0e4d89dcdd2b61cd5b36f282539571fc754a9125a4611d498a4eef24f2b16b13226a79435264f19488f32268f25689a86715884160d676348b9076926d130a739cc92c49bc58ab41941afc9c538b15ac749a96223ca35ab0db20cf938b528e629129e8ba6c59d2b149b3917379887123e4e28d3fa7b0c55a9aa796a24d17133358b6518229d0e2c4589b2bc9e445a8662b2453abaa7d2453c75220794e62f314d8cb53ca7caca7cdd8618a9126c61937379d846b2448d259b15)))
(br 139
(k 6 9 0x196cf136659c6970b1255b2315929ca9c478bb4d89a9376d34c61a7666b154e29ec34ed2f3716798936528993259b43)
(br 83
(k 8 13 0x954bc55aa697cc46c8b171cec5358a528bb315365bc8f4bc2facf316194956c97cad438e93f4bc8f66b9c28d326c8b14d50b34d0e4ac4767e5189dcfd4f589b63265f3148941254b14bc58a5f1d16297ced4a53c31519a7a624917d3b6184cd5c95a3291119489424ca8d9acf07d649124c887337622c7022c4db1164bcdb42e7cfe21a44aceb10c3a795d9f91e67b34679c6db21a98cbd22186b3a542329967b349b937b7a86b129edb4beae13f619e69da1c9b93b6456733a86b129f2f6c92f1a6b136d6b27)
(br 115
(k 7 11 0x93a621229928e26b5146b112651ab4124fe2f8ad29451cdd133b8c52c45898b374789ba26454df6f2628ca6e89a3d3f4db0c9b946db14b31452eaaa6b3c2d66a1636d9cd1e26314b1a9acf1871531ea6d1e56162d118a8aa8ec3262b5163419b82c64e8ea654109b8ea6293ad686ab14a2c4cd95852d04b59ba862c4cd28d36bb)
(br 103
(k 8 14 0x12f16644cb349cfc498c559d3c528f62444892a731322d5227b5988997c899ac246ca85acccb55891458c31232f0a189a5452922b111948b351f272de4c42c56a4c987139f93121a98d55499793142cb2c669e2775f166658b328dde2ccef3f16a4c9872f0de2dae6a59871febe858cd8cd3eee1bcb525e96a647d22cbb30c2c5b244d1948a3e4e8714389a7656c3a9431d4c53b9f8e32853b2629de1cbaa96719316590b454ef77a794f42c3ad965e1427f2b63f8ad2acdb7b22697a4422ecaadad64e9712f52d4a52d2224e669ac669de56294a3336a1ac44669e30e7ecd22ab2cbd4b598a5244b321a8cd3d4347856b3493a449397a56962a571d5c6594f9398a3454149d4f33656336321865e449d6d321f4935acd45b6d2a5ce4a5935afd342f9569d942718c9a6d5626554a5244b129ea0b368747)
(k 6 9 0x16a6289358b4c2c49528d2f5290b24d36bb07f25c265b2876491556d7a1b2873ccbd5290b31515558379324599d4324d62b3)))))))
(br 155
(br 88
(br 82
(k 8 15 0x1331926cc8c4e64e50e2e5664622469ce73a0d3592b28918739b6939989145a5129cab44cce23d9463985928531409e4bda8685939a39c7491511152f1e4e235cf6518319e68bb0cbf478c34ccd9398895a4d9545411693cab3314091771d943c99211351ac933546924cd479cc34af89b1c6ca30eda30c81435120a3b68e3b2de531545923247914230cd12d4e2a8e1434ce2a8de469cc44ed7e6ba5f6db483fd444dd7d2742cd3ac9692d46ba8e732d14645d121876d4c6d21c47b28d926c87317e8f38e9335)
(br 102
(br 164
(k 7 13 0x3155f41d0f35c918e31c69b9388f3cc2acf3b7b0cd73f8991ae8720eab3cca3d7d1a27cd7698a7b9c95cfd8b65177ac975b6af6a1965629c643e8f4d29e99aa25468f0d1754bd4b3394d57db130fa5b7a8735)
(k 8 14 0x8b24a3f90e45a7c59a445358a9aa3ca1ac2b693351e9a2eb3338e622bea9d864a51ce39a975287652bea1a172d2be46c946191753cd4a1a165868f4db49e4438e75793e5988727d4229a43a76a31b67b53b2496a6a2f6abd3ea230cd11af4fb09614368228656986a88ad596829ac9c56a8238e6b170d6b998624e9daace356c9451cba1c4ea568d2c39a32dbc92d4ec4798b4f26a96c4c1e4ad3991ed7b4a6428d1a29cb34888d5083a9227f29a4ce4a8d478c29654108d114b2344eb4d0b224773cbac69795361c94a0a4b0d2c22c8eb2d4c85991e2d33350c946291e599432d16d22923bed34d227cbb4cce30d72db755a66643eb6a3d34af8e393cb450e6671cc4f359))
(br 152
(br 164
(k 6 12 0x10d2b3752df6517f7b09b2357e1b7832aede1ae9b4fdb46d9e74305fa3c6d956e7a69333464fab2b79dc609e6bf183b7d3ecac52b299a7230e1f472de36cea5bcbf43a763bcbf55c54488bb28d5ee3)
(k 8 16 0x3694bbad1c27d7e2fd275b53651d65a1ccc3bd3648b8c7188bd6e6a1a71750d6f8a94735b3b193d6d4e5a2b70f1d48b15ae3b28d734cbb22a650ef4d922e31767195d751865d9c6db2db333cda4a08ada6acab689ada54d2836d5971632e8aa6c8b4eca6adb4b19b5beaea5e8455e9ab6957b2e2cae4548a8c36b66b6950479d949793f6d368d35b4b788f3057e9b182ab91e51b5eea2cb2713f6d1e74399b642be8e50e662bdc64955b51ce3594608c125caf479145d9655d68e71d8d2f348a3aec5d64e27edb331b6e33c94d0abb2bccbaa668f28db3590bb1e53689986605695784ccf29b1368d25e9560822ac63ca6c87346b18f2914ede625eef3d92f43d46c91ae578a709b5fccc62a8717358acd35750e362a8677d97461af3345ca729a96ad53e2d45a9ecf32b5a739))
(br 172
(br 150
(k 6 10 0x4db6ce334c5fa273b09917ea7488fe8796b271275b5ce49d4e8797ec3127739b615bb1a5e7b699c6af0a32b69fa3c8a42cf24ad6123ec6d7)
(k 8 20 0x2fcd72be3c8d91e49135c872bc6cb02ba9a422afa5d4f387346f2264d91b37d133cc9e6c21ae61cccc9a77573623cb66da4ec61ccce3a4c9c5b53b34c629afa317733618b3688d74ee9f2b1a24890e9d847947331334f11e3d946b56b8ef39cbf6186b3bd4730d5f232da57d7958447db48a0f76d3cc5cad9b21326cb0d4fa8a72a493f55c21cab2a69961d45490ab6195f41919514e457d065697c342478754d6d6192b2af234be9e0b2c2adb7d9992339cdb1a6a8adac32a2a7a4eaf2468bb5e823bcd344cd712fd492f0c524ad51268e14a09a36d9c860922c529eaf30cd7a4d94a58e75fc7b38c8590b56f02a8a4459976547663d9c68793967434ada66c526635216ada66692b699b4423ca59acd3a8d4d860c3b494687d44e34cd5e1a6bcadf5743c5d88f8588f28eded92c75b32ab1d4428f6657ccdaf25))
(br 72
(k 8 15 0x5bd2d2deef2de96c3c6291f171b65243a22e8f13251b150db7d3c87a2e7797e14f0f2fcef61cec9d956538ef4ed8669877accc338cd3c2862b0ce334ede2c2993265a156c10d659a86ad29261a3d7e4fc8f43cef2fece4d48913e53a64c913e318e33c8ad73a7f496dc9c2251e264c9192a4e5c699b67198e76434c523e9e23d8d43cc556d3338d6736e4eaf0d34ef0a1866b09a3ccecd33390b4ecbf94f4eeaec334ca3b7a2e146d925a790b5b0a9ab2a1a96a642772d536d2892468ad26ce1a492a5a79225495f87926a892a2a0a6a96a643155142e468ad25b6d72662661a264c92d2b6a8e790bf99a2e4cab69a5443c95b3338e5a2a2c51aed951e6b13)
(br 182
(k 7 12 0x1172ea6dacea18c123d7e968bf53c5fb44a743c9cb18ef45c2fe926cc9c6cd8ede698ef2fe76c311e38868da4a39d83fa667130497a5aa323e9e1fd3393abc71a664cea217e95a2f6916954666ab946c9a68d91b31730e6a41c57b4c8ba7e73131139992b48d336194e8b9498a8895266a4e65a3644397a1da5a8b97e69ce43c9ce47d245a4ed4f504b793f331b29cc5cd2d7)
(br 52
(k 8 13 0x113c6889e36fa6355a496d34d29a86aca8ad042fd17bccd46ba2655d5bc297d2b69a8aa1b3927657986455af4915799a2e1ae792b65a3271aba9759a83c95b4db2842f26a1cb46194f579af250d342e764ee4b85b48c3142d726a991424ab26822fc874eca7abc5fb0cb2a568ab5e939508a3c95a8ba4648c91a2f3922f41b2862c5e6a28795635ad3623c95b4d197629c7652b671ce65a0b56b98769113344f256d348ad041c4c5b2a9b39c286bd35411ae6184da766b9878352e9a30e6ad917e6195e59cdb6bda64a0c36cd35414e61b81)
(k 8 14 0xbb344af12db1b0d1335c4b74268de42bcc39da9e5864e4d626c91a1ccac235d13b4992791c695a6a53d3b8ad24b2a5a45ca9b0cb5b08d7ce8a7b0cd744ed20e262cb5354490d10f2719333afe206aea1946d71024c92ac344db229a58ec32d504b0cd5922bcc344d4f35c535af9d4367235cc34542b8da44ebf352b612ad730f06a5d3456a4a53551969539a889cb535b4a2418635d4769969699a9473669a790a7d454d1876196a6ac92266ba2a1af9d2bf7996ce4ab81))))))))
(br 100
(br 137
(k 6 8 0x55a5c45d569f2aabf17330ea2a3855a7e66bb051b0d5e39d174f9174b95724439907338e333186a35fb14438ab5f92ed9)
(br 102
(k 6 11 0x55afc5fa7c3a8ff1542c618c3a7a4e27cbf9888ba7dc62561a25556bb2da20e99ed4aa54d17b9a6245e8e2647b28d861ec53662a37387b28db6a7)
(k 8 16 0x16736c6c98b4b2dea8a8f2f21e8b90f5195b4543fab6c529cb8a9a54557335f9b6525514b57114e55cd517a58992ad179792f17ea589197c5430d462465ec5296979b6a757d3c14fb530c8794e976d8a721cc3294db13f539df674a82ad0ac52eca738d7f2710f5997629db62ed7e59cbf938a728c2cd3e518bf45d27539cd0d24e8b8a35faad860a361b146da9cbb578ab12251b8d4b3b039a7c4557ea314e5d89728d8a8aa542fd5607162a32bf51a15861154cd7ea58e743d468d073194ab5fa9651a1450533599465586cccd4e28d0d5d8e745c6962873194ab8aa5451a853611699accab09b73a8c5092f59946c51ce28cab5fc5410a65a7ca32ad7ee30bf7996736d4b4bd962fd0f51a9d2228d2f25ebb28639956244cb150a31651a186a343465488e736d42a7578bf28d2f0eae309a4bc7b3aa9c51b654b31)))
(br 94
(br 80
(k 5 8 0x295131ae52da444cfa52ad28922652a642ad125398a5352d71d6438e264b5150b66339)
(br 76
(k 7 11 0x4b4a336c6195f4b44c45e9e27c4fa6e766b93325e51a9ee357a4e364e3899f48a92f44db228d8a226af71a446b9414e6aa30e9a10f2751c6da9a96ccd4e18c8f55489d3451cb58a2274d71d64a6a6a859c64bd4ea5)
(k 8 17 0x9f13f5924e870739d912919564ee9659d4b5650e51a6c4f8bacc50a47887b388923c871e6b22ae47afd17a588523e5e5653b0e33151b0c6b94faac4c51a9649d234c52faa92f9aa942cca317e51c94a3a1735629c60e67191e9f11eab157672ae8391e23ece871315fa0ea31179d89da9e99afd1761d2d1322661cbdb21472d1642bcb2e316651925aa85853e4697cbcdf69ad9ac89f186a3294b31af0b13f15099cc5134fb8cf24544bed32d22a4bdb3351c61b74f35ed253db3550e3968d9aad645588f2ace34f892b8d334555e5ad845789f71a168a9251291146a5a5e898db52cb3d04b6aa32d179b6cd63212d8caece329ad9ac8a76845d662d917626ac349d4e71de453985153c92d1c755456725b44bd4e49d562355e7d1575da666c9c7591c624a4512c1)))
(br 109
(k 8 15 0x1514cc2ae669f2b6b5266a317b5a55728ea20936955ca3ad8a327c47a86af99aec506929cc54554bf439134b8aaa8698a355ee315a4f99a176d76189b25c9f93c2ca78a6d26662329f1a4812b244a335b13f335a94625a11f0dad88db2a6b192a3490595258a2255a5accd4e5a45398b498a8a499a93912ad18a56a9c619495664eb5858a32bccd0f24492f4c692ad315c6910973590225eb627e662a26b5bd33559335193b8a80ea44d65ae93ad4ad8589f15a66abdc6156cd1ae668fa25a8bb5d3b2ab274892e51b154e9924aa78e721e9f9989f2d6b64954115f5b0816b88f57ccd7618b5b15e2be4f33538aca4696b5c4f92e53c9e162ac9727c87a5eaf29dc6a1)
(br 97
(br 76
(k 8 12 0x35c93a3c93a7cac847d3e1e295ae939fc344a553cabd65de6ba24ac96627f514d54652852d452773a2e29b5911eb32961ed911e979de8b89f2b29544c25eb248cbd6a4bd6627689a7d4f4fc61d534e6b2a7bbca7a770f51b14b1a7642d7924ed91cf4b3c8ada772722e52e5a95d1d0b438791fcaf6046c9f4a54a89998b0f45c27e67276693f39caf0c5a78c59dc3d464d50b22ec597a9c554c560c91518a7364c51a491a58692465e3159a52c349232f14e62b36c643d2f25c9f2be7715)
(br 104
(k 6 10 0x4650b49d4e8121693a244497666a3452457a93194e54ead08d46499c9d4e2bcef5d844a04693be2a23ca785a544792e4cd4e112ef29e16a5)
(br 96
(k 7 13 0x4d4b322eab1369a9cea326a525392db752548bac69dd2d2f44c546b91e0b52ce1e6bd653b49d3e6c88f29e23eb2ef35d130b0ab43499cb6322b4a5a5e899aa4e194d749e1621b472b30b49ca242c3656928c57751365d68e8a9278595c448f26d12a51ccd02a7232a48cd4a898bbce75184f8a377a0451aac8ba3eb28984fbbe5ebb)
(k 8 13 0x16f2335b09b79a2f3312a28902b509da7cd225d1ab3292266bf2662cc4c953491aaf07ba4a325251946a8c4792e53c479495298b5977887565af0b11a2fc9528e3218c9f2369246479117999744cd568d6694915ea4d1c8c8f244ccd5a52493a5f0b2e2abccd4aa70f231434b36d252cc50d2cda4c5423d170ce9791ebf5587123c9552d2f4f86755d4b11a23d029519647cbd4e1a45124495598ab534a5cecb8a9a9db5c9dcbd460e229a951e4ba288fc65a5e799477713e4b9467312a4b93f0f5a826d1e399573113e9fa5f392e2559e75150423d2aa59474d15173a4e87d5451cd54ad9))))
(k 8 16 0x4392b273342548712b7593848d953398845d42bb42d9a9f0b353976a514e5796629c45936a5acdb229e16305761f4629768b29c8c951226b3250ad2bd8229caf488a72cd4333143173451a06cd664e89acca32bc2b4a366a9d3228cad9759397598afc3ca9228ca748879525424cb345997e2b6b32ee4e17645a9d9a2eca73666257d644d99a57d2c45967134f850aec66a9d4ae71496684c51b335783993689ac64ce9ecd267274c92553d4722657a4b33509515553513652cc5276c9490893169eaf26a62cc62a284b19514669e9917e6693652cc54e2143ea34af49cd92925794aa15d8bb2669514225a7f27c8f4c95952576cd0a5595b2a38bf99cc5e61375914e4dd3d3b09966844a1c34d32cd53c9e16ab))))))
(br 85
(br 139
(br 161
(k 7 11 0x4953524e536629112e4fa6ca526a4c49ac4d2252b64349b26493b4d898d64993259a324989fc9157c54227351c6b0cc6f229527335132d84dcc447c4d7d162e3b1a9b652722977d584c99a97d5869a5b4a6d659a16cc95364e594c95346c99361136e398ccc26c9158865c4cb1b0aa747)
(br 152
(k 7 10 0x14f32c5f8c5a7997150c518ad9a7913abd949f979ac979326ae32e9b3315e3259e464c94f8d9464c95389b2326ca3e9e464c9365976f28217e8d5891349cd3235221b2918c897b2d936125e4bc8f26e9e8996518b154cd7e29cd9315975329e478a597891678a511a8ca457e244b14f94f27d2ee3)
(k 8 13 0x2349b3344d59a3155f4f1619a91a36cbf4dcec38ede52eca26e66314b2a7ea3c9cb09595a4c9b6cce9a2e6aaadb6551c5958b339c8d90c9678cf6cdbc57eda2c4c5b99619f96da5ccc3669e53d6da5aab6529eaa95f555c6556c3479ac4c52d5399a8e071e3cb654ef264ccca0dbc52ef2b3d1eba4b4c08fa38d4ab6ce45f9d6a78bf61d06ca5f4a0dbce30c33353bbc9ac38d824c9f4a59b65f89166a3c5798666b166b1917e659414edc629f633249398a52ccd9ad346794ea7996d90cda0a76e3b793b19b5f18657b14a0a7e9da6e2b25)))
(br 95
(br 147
(k 8 16 0x27244ac4d10a567a6671a445d8e6314bd2b50a3bc9b48b644a92226689608e31fcd9122578ff336589f2546118a29491679c67d1b2c32ae75a2d0ac904ced6a9a5e91658e333c4ab6471a450a112719b299a445248948916b156867a444d88b48ac51e5b0a4a44a4d5c48aaf6567823cad589a260d244299660b244c583392fb59998bed6539326a215eb12866591eaba45c614e8d2548f24a998de53a4465a6c4c52b42b0db34d0a4ab48f5889111eb1718cb2b448a3cafa3a856ca1c7189199899b2448b3c254c237b64e3428cf54458ccce35686caa2cf2be97b8cafa5e91ccd1eb3)
(br 151
(k 7 11 0x29eea99d64eb2af1314f3b2269d8671dece3147f4d6ae53b24556a28a8358faaa91f513f8539fe8639c7598757262a7986a79a96c428d946898b64ef1228d9a88532cad3fa1c2158a3451a21c56d5cfeb3)
(k 8 15 0x21c9d8a5a1a9c1f4c34293b5393b3bd5c9a98a588d92af1529eabd465653d35162c52ceab8bc316ce3169e5b2ae2aec5a7d34498952c58a23d1ab3998bc91d2f331536ded9544be8c7d3cb60c268d7d4fbca9a59cce86e703ec4d1daf85b2cca1d369e2323bd3ca1b9ece53851943478b35355b4fabb3c2276f678c913b48b3cc513b53a4a4ee82b1a888e95e66d0ca9cee2a3244552db6bac75d64678b7d0ed7134ee67070ad8c96230db28a858b0d8a0d961b15193b9152ced9438c54553383899cc451b447d146c373861d449d99a61c549d99e2cd4d73ccc928c557d434d66630ccd8a8b14cd41184649f49c91ac3a892b44ecb7d2ca99c345d99e4ee67611b250e2a99d4eae1b2850408ac99a9b4373962c129e9d94398ab4669538e93598b2d4f3f)))
(br 115
(br 169
(k 6 9 0x58c9c97cc497a676712f539064bc41ccd1e4dd3c4d52f66c1ca88cd0bef219b47544b6336164c69b4305b535325084e5875151d6230c7f09b2dac69721db313)
(br 183
(k 7 15 0x2633f2333349c0c64d98b9118b6766a966dd0ca7aa2be9354c527132263667ea387f3166656477cc513c78bc23c9ba788cd3e870b12a50d5916297b66628c8cf25ab1316276315f4d67e4bd3f6c8c32eea224f4f85a1c93a0e3356752d599285664e9ab3c2b5624d5273326a99b1626564a1b66634d)
(br 176
(k 7 12 0x8d3021d45da366261226811869111a2354230d221f5a3490731fe2644c732bc7d939a234aab91a49d573aac489ab59a58d4f29e3e9371d49d8a494ef11a4da4eb1a9b2b2a31361a645a91d49caf6798a5d8ef53ca690f2b1631361a24569b208b4a9b6c52b53319)
(br 190
(k 7 11 0x1434fd394d4acc9c979392332b4d456c9d9e29230e72993658b650cd95a6a93c2c4d69e4fe4a564994e6571519a30866cac59cbc304cd5898a6cc9d322d2c6aaf2b45895cfc89a9ea4c9c1675995a26a4cbd875118a4793fa190729c89a3c4ae9e366262fc794f41cae94f9ac4ca4c96f253d4329e93cae1624ac318a46c4c6298727598a7c9493a9f2b14393aaea7c4e9b33)
(k 8 14 0x18a4bd316cd9446532508a1628cd539764e466a45620beb3916c326c916cd1c336569694f93c2c1274cac59a132cd24a9b2bd8a22d7629f2b272a6a93272933f61d4452e8650ca39f9314d5272b2a1cbca48b5a192d50e9ac528697957989439a866d0e4ecfb2941127669b226d8a15f2b4bc66a5f2767a642eccf958cf93a2c9fa5ea709922549978eb9fb0ea24c5550b3acd3c57cafa5a9229cbb33cafa7cacb1907ac935a7cfe2a3344d55f2569ad3d9b4319a96a6b3f047ac69f278588cd5d274fc8cd3c9793ea7a7e17ca723f1e50d4fbc96c1d757a18a750c8fa7c2caba7e4ad4341e9f4d25ea7a7e2351e4face678b)))))
(br 103
(br 82
(k 7 12 0x12f1dc19b4f4bcae2632f3bd5c97a9c669514c65e4be27270b664939a691d5052fa8a670719a898691471d147414bd924bd271dec623b074c461c4e9a2327729e97d5d2785dbc488cd624d22bea3a774f4ce3a334a3a0a16244a32be5ee31a2409121fcef4c897a267f4cd430d)
(br 87
(k 7 14 0x244b124e990a5a86aac4d3b266cf891c4abb4f8392e41d1332c22f22ae9dc9794195a63614368e1fcb2a8f7b226914ce4ec907f5ec912d64e2d4914b8e326aafa9713a3d8ca1a7626aaec1c97a7a7e32d0d38e8e2f26a4eeba25e9e9f8c3244b528261a6333938e3435632ab4924e8f4d)
(br 72
(k 8 16 0x42d192172f2333f1869f90b1627f4669e53ccd29e8ccc477b0caf5725e9f9254ad19618cb21447a5e998e8ef4d51998a9caca764669e15d412c4cb2d63a1325aea58f2665895e27071b253e8253cce4c54e838c344ca7a26c922763536de63d4122dc74723a988d915e2612a47c7513be93171a5c589b21754d28e99a17a51c8d913383b248919b19368a3cbcb5a5713255de2bb414655f556ae52489509972b549112334c332f1a5256a6cd8c9794112a658d68644eaa9884d32c853e88550b245260e89d350bb7883a3c4ca0e47d9c9899244a928cb06952924ca32cd13244a3298b6cb0aaa595de3260e98cbca1a9a2d499aac4f1653c5688f53cad58c94534caa795b13192a4cac6691364c66fa1ec3ea14992b49795a1f542cb11e4a88f2665eb32b22168fa488f449134cac5c727)
(k 8 14 0x12a850694ab443d9a2890971ae5e4a9469912a215b651a84429a2214a34c8a350919214d31dc9d96a6990b070f65892a4fc9c1d6ca266a29739c4c3d90a069459d422cd281588a30da3e9ec50d27a8a1440d641eca1a15934929a568613d83ba2c6f479a5421dc97913a7a7e93dcc93a7e6b0f6811132dac6a6d1c53d1949ed6c0a7e89b2441916479471acea36ac48ca1644c1ca6a8c933a8c9cfe39ab532cd08ca4e95688d1448226d91a51e45a0422d1e56a54434f629d4f44d1e895892f28c51d3c9f8ef97a4e23e9f0d14fab8855392e544b13364f2524e688a749c979faaa29d2725ec626685a148b598d119651cfd55a6cac4a94719119338b35368e2164e16d4d4bc4d32c3))))
(br 87
(k 8 17 0x1783dac592a6898a46a592a89d8c5190a2f1c74d3248e2b2b1324ef472469586122ea27193f161a3cae2a8722a971331272d49523588b15e9a712358d1c9f1638f17858bacbb32d921de4b893a3ac4bda693534d510912257ae32ec9fa569dc550f070b1a8a8e718e351ef60c33ce8eb1314e33f8a12f461992265c6a3ac522535475a861df5490c3bed34c999c9c1de4e5452e50e8e12ea3cd527186c5648a3aec83a57150895eb8d0f2f)
(br 131
(k 8 15 0x6294e3151e4553edb146bd0689a6b25459724cad4c87326c91448691cc9b9cac46d899a457a1cccd2456218c47b34a544f1e2f17617751122e3455b63ac9b14aa12668aa457a5b0954890a629623044aa14ee244b13f893a443f9b6cd538a9a7649ebe4b493e0d65a78fee311d5069e26d8a5d9635127675d1c4dc552e1ac8a9fd474cc232674890a3f92e62866a26852267b5d9f4b2891a8912628918aa642463a9da4ea74fb244d6764ed5393927a193b28327c1943b78b49132d4e466b16ca334335d65da3c589c65d9969f9982c532cd32c4f8cd53b26a213ec92f4669d6b1a3d3425c7f33449e9e92a14fa194915043fcbc429a4de49db6224979bc9c9848b5e93b51d4e4bc79941494a764d4464d1d7649c4fcecb2adf2f1d66499a5d9a75125e4b52f7597669d1d62525471a32f4aceb192cd11a4dcee2a87)
(br 147
(k 8 16 0xbd16ad328eb312a10eaea4a859791d50497c94429f57ae32a6a38428f6c9978459e642b252abb0c39792ac51c6b78c5b28a4b0c4d9869910e8ba88a8b0caca6c3f93e4ba44a3a1ee65bd6512243a7697b8c95a9ea1d1c3ae8751a094953d3191ac49884c9fc97618e63ad4326373262a1d052d4d847b8cb334ca78e686912c31e6c94885710ba791f8f1866f0c9aba665add4a69e685d6448ac52a4951921b394c53f4ece342c951576094248891449b3592d69f8f6568b547ac50e5f52d1a2165634904fccd231928e9992b8592b58a6426586c966885264ad193492a26c891718cb99c94718b596aab0d16214ae332d9343043ac6926ca7230448b2d933197886d4448aaee328692a32a0ccdb6a7)
(br 75
(k 6 11 0xa3256869d8bd3265eeb17aa88a8b24fa39c4c8ea268717a44d9269a442beabced2b3d91e9b10ba9a1aa5)
(k 8 14 0x3151524cbb12b0b2267f1624a8eb97a268f11d2465e546269f0b322495758fa2255343586166c3166eb44cfe504b522c911f489b0d3e226c34784a93c97a27574fc58a267f2268f1324790a9f2bd1c6187b9d8c32629b26a9592b3cc8f98a45621921cc852a33fb48fe1f559ab8ac9130b51d1548b0c8ea629da965e12242c75314aa9c2965665f0b25ea59619fc549fa761f55997d45862d4c312ac9758954d83fb24c352851b0cc9136b11d65dc3475d842552f64962e3a38b110a9518652cbd4e77166698d327e97d45624ec3fcbdc6147234b496cfd3b18652cbe168a86b162930bd2c65e28c7b95b8c86a3a529870bc383dcec3dcac42d1f3f22a85a628e94b2f538c90fabd1626097a64bac649615eacc7590a2b52285a2a2936f3aca4d6562c30b13db4e8e87)))))))))
(br 71
(br 113
(k 8 13 0x14abf0c52642da9522b30f24c97e59ab45195e26caf509174cd314bd2244caf4cb6c97907b390e21ca55387929e874be8e2449c8bb97a1c99c5d5725f478992f264915787910a408f2c122e2c9178c88ba7cf2910f2a198833d17aca1c5da172f2fe4ebd15e5d9474990743d3e44d0f6da16314ef42d83306632af5f19a2bda25f976870e64895ebd0bd2455e999787926652a2c9714a43a26a308b1bcd249c77cc477964379a6923c845c9d12217274ca459e29a9c9479ac4c5f94e5a66a4693662cc4489372514a26a929e49966d0e2eb1)
(br 134
(br 88
(k 8 20 0x13128f2d21641d373310b1fcea32845925514a8494692251d0b0e643b3cf233c61d1d0b34d6415ec52fcbb988a766a3a2fcb51865f994328bf3a9345f9752224e97a451d24ea1cc52a17e752554a5091d0c6439e7312951a2fca528418e4e858c33fa546099a5fa448d2c830d164914217f6d5292a6130426e662544d1958a91348669fc3ce669b234f34914bb3942458d159c68a8467a2eb622c60965274b6a24c4a514a591e4579a6673912dbc9274be922575235ccf08b67a4e97b0e3a30caf22cb5ac827a825388bab97455ea2389d59a1b635d8a1cc87619946197522992daab94e2a33325f5927ea1a5f492fea5abf398e8a32bc61a2d4a4e4c13492d18b590876197e62d2522892a2a3a869291350c4f9ceafc9e7233c8edb4691869199a5e2877352e62d9)
(k 7 12 0x2d4b342ca71424cb145089f48932f314d2d4956c885a1c939df4d60831abc5194481166d942c6ca3244a9d2242c8916653b1453b6532c313e4b889289020c23a912a56888990f1d294a7116b34c88729542cf2ae83a5e28caf29d224c942db))
(br 169
(br 137
(k 6 9 0xc38c8bd36d12912849917a264a329586d91866daec57d17449324e4bbad84d916bf2ec4cb0db21ce8b29a4bd7a43b0c61a66a2296c32ee8eb1)
(br 152
(k 7 12 0x1150d2595358cb148a862ccd157394d6d9334557ac11154ce9e4d95aa12668a933739e6d1286939de0d1b286e344bf3593e499c92f17699d34873cc439e659a48ef51c8b9df1513693cccf21a34722ec522f1514f628d745d373334ac4799ce529622f4565aeb13a84fb9cc317ebd28650d334dac64a16a5194ac33cca5936bd1433595bb7ac6ce45d16d9)
(k 8 14 0x2b4938c56bac4b1a4e49d2f28c99a5fa96c9327d18359d2fa785fac64e4bcb1b1a445d89993ac64569ecd1275395e21d275f86c932c3132545b2a4ac5af1d25a45e824555b30a5fd450ba19272f285b5e675910e739861b6895457a42c6d8811a58628d7ac548865a66a742c3349153b153229cbb42da217ebd24e8b96aa59464a93543b0c5fb9db3190c56b99a3155e2fde6122bf34d7a22e918732453e4b946d71356687b6b9d6af2b28ea4ebf588a794ec522a336a2b16dc1c4be3a939e6738d7292a1a4aaf2ed6211d566a32524e97d2586ef)))
(br 176
(br 76
(k 7 13 0x18b2d15f3315e75cbc25d66579f4ac90e18ac32bceb9780d4cac32bcacb5d629114e1ae5d2356257b349aa665465f1d25a9794750d2f8e92f25f4325f4948bbc36c45b3d621a71d5a9274757a57c1c2563a3e8ad29d0b315222b4af66c640c2911071d2f448ab469acd9e26ab36c861a451d075488f6abb356313)
(br 68
(k 7 12 0x284d12263c84f3aea2b10b1c39a3811070a18b91661c4d4958db4495621d6c09133cac4ab5924a8991328ea189e75de489a4b5924b495892568c74689f45a8a12d4ad288ba5652f2d4a12b4af2164f10b2890b24db57a2fc93b3cbd49492a5eef24e77ada75c4d6291)
(k 8 15 0x859351522a811d4bd0ea245314757aa10ead116551e8621f6593a6a4753583935778a79868bb3d472bb338993342e4ab12165085ea44a18a8a1344ea4d4a1bbc85c946b9254d59a8ec1ca383fd0c48cd49b236671358da42f5222d48aaf5422669b23493c1cef2ca8ea5b1310b99c956359087839de4a9073bd1a2d4619ae5fac45f95e5ac1c4bd6aef488db2c4839de8d508b1688ac8bf48a3ab116321d630716d56497c756248bbcf34912783861ac45f9ae2f4b1619d6911023a98a5e9f4978ccd366759928850e2952b4911ce799d46295a8d0a326ce2504c34bd22bd1d661846d050f1374b2b89fcd56dba8914189b99ac662102e730c4daf4ad03520e4a0d4eb5b53117a61a466ab189b649aada494fa18a56d9475234bd988c30ba53b344089f53ad44f9b62d5022ae4928b145192e26aa24d5b21258a85af52319)))
(br 137
(k 8 14 0x11909f28d2250a245a97a9923230cdb448bd4c8a149ccc26ca329586d928e9789f285b661aec5295a2b4a527ca34883dc749127ca52b5321e4990d245eda8950b3c8b8de1fd8645d1611dccccc3db3d4729f6d2bea3d7457d1799a8e67da4f230cbb117072fd4f09b99a7ea5a9ea39a42366667a8e79ac92517ea7cd497d45b21ec9124e08ba6da55999a5f6d2ae4888b3f9a4eb4486697aaf26a96a5edb12f7388ea5b0d32b1)
(br 152
(k 8 13 0x16b93937334544d5622b4bf489a2cf2e6a79a34718a5d99e25ec19d51733c87588751a3155942f487469deb13cda45d8af304915891a779a62bca52ec2fe4e2bca6a44bb4d9deb1348755951516d4da4e77ac4f35918a6091568848b15ce58d4d21ca124ed1678bb244a16d8b190f83133619b6a3d34b1941a690ecf58d24176bd608ad1c48729c5eac6c548c645ad5b52c8b26d7e12a4897451234a56187525491294ad6792730d4745d2f5e8759774f2fc8d1d63d977273bc97d0ca3a6d62d9)
(br 140
(k 6 12 0x2bcbf0a76095e628d93157ee713261c834898a5f97628cbf6b85da1cbf9387b2659acf26a96a662b4af18aa748932db17e304116a327d9e5fa44998e95e2fe4ebd)
(k 8 14 0x59c9fd6c4ca8e9fb5c3c9434cb345d8db2ed374f0cd3acf253d6d23b795a51253d1d4c915a4cd4336da5b5d64b69f332b6668c5a7a8299c8cb3a92668bf2edd72f15b142bb2b67b2b2a49328b67c9c4f9320d94f95abf2bc3366a62a9dce45462a44518bb28d825ab645795a194ad2254e993458635ccd10e6697f2712f28d6a5f9771d6792715eb1a4e91282536675910e979465fc757a3654926a629a491176d72bc5db34448cd4c8c6d05516c8a690ecd21691a4c9c5d9496b94961d8ca0aa20bf93a8741545b233d2fb4835986cfa4c74a590ba086bb2ebdb155f49d0b99a5f5958c9475a4e163271d74b1633f92893d9d4ba193505dd8c87d356243c9e92ef))))))))
(br 113
(br 88
(br 139
(k 7 10 0x5f8a13153f132ce5089162d3c5f89b4f867a5ea714e9f3d93525cbf6084d6d27917e4fb644dce55b3109b358cd2449b9889126d8b2508b538994f84d53187a9c9da629f4d94d49433d5b31489314d53913e711ed4b43)
(br 76
(k 7 13 0xa5b3c15ebd315de21e0e67cd417a877794e4f8c12f55e21caf67ce489ccc2bc9167a1f2b15e2be1e2af3b4ce0e2bd1367c943bd6621c914b8870f2cd2454e3451357c9c24e85a9c9f668a31a451d64cd439631c4359d687578a733c9f2bd232f)
(k 8 14 0xdb0de539169f2765357a931a2a0a4a45a1c2bc9793a1e14f0714f47438a7858af13153a4b0f498932569da16a797b04345254b97627d161164909b9292d6889f45da4d21364aa1c5fa4c9f6c837d0467a2d3325e4999ed19c855334731424fa1c9b294f20cf9cb444e55f330935793725093579d68b449c44b90f4388b4f89f12543922976793b3ac7319aa521e9b0b64192b87a1d4e7b24e8992f9d92f27e622632513e43b64d2286b4cb44f97e67cc45392e4f90f253c8499cc8b2346797e5da1c39906439a4998cf21eca4c6ba21e4a79a48a52c291525120a793a1c9b25ea54c672ad09da1cde4f93b5785e98a9327dde122ef143389de62a174f12d50e6b476783450e52bbc4392252b3c3890eaf978a1a931d26695d6499a5a95d3c679b697cc61ea3)))
(br 109
(k 7 12 0x1769f28c468bb4aa9c17ead28d0e28d2e08d98c3d2f57b043e90e4d8af60a2410ebd5194e09b59579989e498d24895692f2b4bd57a4456889a62bd2b50e1bd1743cbb2b52e4f8bd538a1c9d0f4bd5ea114e1e47322c9725e915684ba26aac9cc7ac638cbd5e99)
(br 94
(k 8 15 0x14751cbc19d46930a3979fc44d46398a35284c94737a8ca09478ea4c51a2d22cf14b2632f5983e8f2aca724ccbc4cd1d4632c4bd4abb28e57e761327d2865ea38383dc4d3113226522b31258e891a0a4c93a628b67a1c958a510687a1eb220e87a5907147779478787d83c749b518acc95074c4519254c52b43c7420d762b4993f90aa597a9c2768713250931489e6b228655e7698bbc98c3c8ec1e96132ac9232528f4329e92c74a1a94389925091748cc65e1768528c8b116a107f55e0e34e2e9110ea3a2e4beae9989a7c45830a950a1467d13e56a1db224e8509f3e90ed93c90210e9f2b4a544879224b328ca0a668ba944966297a664590e1134bce3318ba7d22bf10f49a5e1f4438874fc644f8719792543a252251ca8a2aa327695a4e8710e4ce8e93c4cb4ab29c8c210e6b8a93944cbd32af)
(k 8 14 0x12f12f3facc295762972f59a1c10f3b5985da1c9383a4e878a12962e97089bbc43cbc25d5f89a5f175d94b28e97c3d669f2164c527a39279da2e49e5e28c49d0f2f5d90f2772759a9c4f89f49e76294a71415294e8724c29e7643a7e5e066a5f3144d229f13150ce21ad3b42a962ebf045d2e7128c9522452946851461ac8b4f86110b1752a457e29e8ea7693a5452a14d113b5288522e4e9925ea79478e8a59d87d334a5988990fa8593a84a0a662154e0b28c9ecfa1747353d1649d32915987f2321f64e1c54da1a548c897938358dd136687f1c54a9929249c671c4d225e939fd330eaa39c86b1fc9d94a899c5274c88728cb190f2f44a843488b3a8695093329c6122c9952a455e4e429469a48f22bd1291069a48f29c912a10f23369e292cd9da4e5a53989a655acf))))
(br 169
(br 64
(br 76
(k 6 8 0x11312ed332c69bcc6b927868c58c915315de89b0c3acc5538ef44d86e70acad4a162a668a848b154edb)
(br 68
(k 6 11 0x186b52f4839de89a943ad2744dce465133bd864ed434bd336d91d5eb0444c89db4aa4b54d348a7c4d252c649de63a44d4a1872524af31766ba8c7bacac45894ad11965686b9eca332c9232ea2a1)
(k 8 14 0x42cbb08745cf3a3a6685ac45dc5435cbf58942c51a225b4742d3358877cc46199a91284d18a8c1262b1346ca5745ac9c92c2cb2a6a8ed1c93a0e1aedb868cd2464b330cd609a250c56f279122688652fd071224b92af320e7b589433bd0b5183dac54a314bd5088592599de48bd944752da3a1641e66b11821df3124b6158943153c826acabb4545f8ba35cf62629b2fd82b116a50962c534d6416b33498bf32ca52d54e09542996a71e6b562899a4ca39571150b99a9c99a8e27ceab28efa8aec73b1582176c31d44cd876568c6453976505355a89ac644d93e51922628cb5ac944ed6b136192544d4329b9114e5914e7b29a9a8d25363ab69c46ba8d62254a32c5e620e89a865f8d32ed06b12d4a30c51f462c764aa1a0e52e32a75e8a8a6b1925f4344d4ad9)))
(br 134
(k 8 13 0xb524e277271cf3fad8a1a8aec938952244591953a44c114e99b288d304a114e99a88a7cb551262acce53fadb14324f3304b530d4e5c4f35d899324c33cd8b470c353a5e839275f94f55c48b0daf3316a5d873a8ca7648a7a7ea316ae725ea712f51996bf61b64c091226779324f2314c1d1d514ce7235cd330db22fd073bc49533839de5d1c5e609f9da9aafb5c24586ef4bcf62936d47443917310c36ca929123a5252242cd28914e20f3351d36a18d7858d72edde7911298891a4a358250d1341c3169a5052d9dabed724698bbc77cbd4624c579871d0d7628d91df5161d644194e35d8a0caa726d8691151ac85b58c87a4b3532b1)
(br 98
(k 7 13 0x36c69ac45a97e5e8acc95315893f61b5c588cd4c5134f889a2d5e4953661b9c5787b264c35a8af26d422b3252673144d63271275ad3226485ac4e75a8d31f491564d91b75b4550b928db2b685b5ccba79869712e649b229ae649d36a797e52d3b42c7b77893ac465b253924e97b66623cce72c60e36461a4424ec34aa6632a7)
(k 8 13 0x22ca75046099a45c4c5fa8630cd7488d766943acc9436e769787d25f432866a30c69936a191acd9287392f53b0dde0bf32d36286b169c5c5f94f2f39c60bbe6315093959a1ac5ae8c9df0b12f29ca324e97af497ac48985720e6293b9d7e136bd2c5a62d450d7eaca26bd14392a2649d4f98ac5ae324a5658a732cd70a35f9ae65c9449d4e6b9971961b6429eadde4619cf675385edaccb28dae1ce9fa5e93a9c2c47e4fed636c9b51996d7928c58b23eacebf32cd78384d9971739c8c936d749e6333))))
(br 64
(br 134
(k 8 14 0x3cd8a911e6c15fa7c4886cd6c48c2c67d1d2e2453e19600a3235d8b5916153465628c23aa4532b5085936996c97e5d8ef3ccdb608750aa8e8fa895aa8c7386d97e4ac647992a594896a1129f12f44b0d82688c323a48b1532a707b448895a88753a84184895a8911129961a94ae96da6a3a4ce4a26e5a2da6291a28ea24929a438c3175e63d946911477994633cf679067175e633cf669ac8a8a945463a4cd4d4752d52de430c6199c5d7995151852924b53dd65122b3250e22e9234a8ea46d34678e733cbf6192b539164fd439289199d45b2b1)
(br 68
(k 7 11 0x62c9462cd462cb49916530ce75ab6489a86629428c9b36d0b5314d10c8192494d495b35919e69a8629c53d454d6b92a11c58b5d6a1ae4dac58a3ad6d1464954542552ce6b98a44d25bcab2689324b5511776950c742f4b5509a27d)
(br 76
(k 6 11 0x61cebb1a9b2b3444ad136ca8c8ea766d92a49d1d97b143ea3a5091341cef51af4ac9224d5596c92623ac32458ab5151594351b49798515488614559aad)
(k 8 17 0x234ad2d469aeaaea4a96a6a28c7b2a9355352db699a4c56735e3a53565625a519f351549aa4acd24a968aa9ac76f2125b38ef988cd4551da1bcc3b90630d366ba8c4d9067bacac4a394d99a163a85f99ead334bd8a83b906cf2fccd26667a2a2c4e7929dead2d4bdbc896de595494cd2f4b5aca445e8bd2b49a4cc555b43db351d23a96d65622d4bd146b13a8acac4ad2f62aa1266659335f97a184a724d6a12d4754e5ab6c13e5b7990abf10b5396a9562c64a692b495130555b4e2494f649546d729ac092553522536b3672a249e9a9ad0d6220c1c4855da6c4d9063ea8cbcac6438939069aa75e92535c61ced270bb4aa6c939e6495869f6294d5549aa9aaa860e4f4d55451a8eb2cd483812caaa89f30d273164a7d0c592861cad25a6d656ad9))))
(br 88
(br 76
(k 8 13 0xce872cc518a324d8a1bc9f60b5c68abc6b93f4e5de5cd2393a5ec3332aea9aa08eb50d254be925346198b494e75235cb32be3a690b3939414ee16a89274395e49e2633caf6889ca8c9b137136292b50465164958f6891124e5513686477a4e97c740e98a6961d642c8d2388a599996d84bcd446ba5f41106b18b749049ccb623caa3592e9511374931ad88f2a8d64da25aa4b144d94f510d74d9c4eacd065236a25e68249d2fa481a8b2a71b475668195deb31de93a9c778fe9b6186b94e599d4308b2d25592ca34a8ac2187514b6b2a49958a91)
(br 81
(k 7 12 0x13148ca8a86afcb429e83958a521d660ca95d3d3f2bf478994353b3ca49b29c9491e64a19e3fd3d3f6195f5a896d454ed728e3667695a462253910f5996951928d799c1ca1a4a28248cfe465054b48e62ef0e64395e42d4a739b661891295df2f)
(br 96
(k 7 11 0x14e652724e549b69047788793a5f310599cc74a38a6974a8995b23cd5f21c77a0e9798c77dacc6abaa8cfe929112ea18d714f2741d365354929e1626c97245de792da5263a534c90c5b2a9a2ed25220da244ba571cc6534a2422d7e57b0222499d26da4fcef2fcaf988d90d741c923cd25228d)
(br 61
(k 6 11 0xa713f070d641966538af27695a1e0e57d41a3b3c9d8ae4ed4d526de524e683895dbeae30d4129e8ed708b93941988c3919315054392bbc27d9e21d5e36cc3539df2f)
(k 8 15 0xa71123c88b24c5f7912e3c94ac783ca974a4519a9db244f9deb992e2548d6ca8f4d2823664a688d945a1c4f91a546feb7abe4ad3339eae286e707eb9c1e9e33c99afc99c1e7e48d31778cf2ec5dabcc3a39572aee709f35ae64bc1c3159f471a29988d61cfc98a46ef3389529498a444d922649e464a24488913488b3c9254b5135924a99a4631663492a2a3a67392ebcc3f8da14a4d90ebb032a6c9f294fe36abc8b2484d926cd5b51d29aa53081bdae839de9b23a9f25c99a9436d3652b24f24b541336a1b3cc5061a82afde63ab68b552d1c618c3bd88babd444f86f578bb2bdaf339c95d5444d92b4d4e450e9a9c9a427c93a689327e7222cc3a8c7491ae6a5cc44d88b4a9264fdb5b22a26494b9cc744ce72690f230ea230cb59ca951271)))))
(br 108
(k 7 12 0x234912543d9264fad44d892d652f9389b244a76296a990e225c9f3d8891d5464a897c75130f3270e643ad4a74cb3c4494d4ecc14a9222148914660a44a212e1ed2ab527cd217e73a8c309224aa9c9f4687399f3f4bc8e897c9eb2b51519fa9e679cea327c62a4ea74cb0c4bcbf10e9da72aaa9a9523a48a65662648d296571cd3e1cc4c5ce9b21c30dce83a45461f49da6c97a7693a1c97a454ec9)
(br 98
(k 8 15 0x2bc4f94713125248c29b12e51a264da5446b0428d5e4d98289041db673a7c938c91228c379265994630d3f1929a636b230c5a8ae9f4ad2451a24a224c18d4d57b0c37ab2a4a322b8c3328bf39a7cd217e9f0bfa587b89a5eaf25e83a8c51a9d923033124a34da428c93491471902cd34634ed8628db75946a44164891a4a7a66c924a99a7c8d57869668db14ee748892a9ee74da841239fa9e53c9ccfd9e97896a7359245dec3518d726cb7926c3093619a422c7f34912508a359226915a92f44c9b25e25dde91598d726d590e735986a3b3450d4b36d2f738db3a92f3295946a454e99)
(br 153
(k 7 13 0x15e2fd3ebb1ae1873f4bd075fa4c4f9660b33aa549f24c8b52851a5ea56884e54ad144893d75472cc16d4ac314ab54c8b344c59b345a966a528651ea2575474c64eaf50b3c2553b53de6132133194a97f274bd86133274bdb650d0b49d9ea7)
(br 83
(k 7 11 0xea95344c12846da2450d444b5de6ba5e30cc993c2c1d4a5689121d4895454212ec33bd1949d32cf19a51a5e33c51b0f363352f0ef4bd866796c245867993b679bf0e262a325a95b352f738b3a54a319f2f4b8ef4be9747)
(k 8 15 0x51d048b1669512e2327f2af2731b4352b44578a1a95a28912ba3aa2a189f94b5150ce29387121e325992733444a95865648e94a611271c626529d4b48c22271d564a5ad91312465a3a256a9916618da3acca48b5636b6a3abcc214b5b51c0ee8eb3256168a315eb6a3abcea24eaf44859224938e2992949cacea2a1097bbcd7528c914a9924467a856660899134509222894a294914c9841e542489327512e779ae895ac2cb2a8261843a772f44cfa3c85f9fc45d5cc242c7d19a97d048b3a89b30c79872619176514a4d916754a96513675469a228cd1448a8a541248bb2949a8a3424a258244c711b549164a093b979b68998da4a72612d2325479c8af294b23c9d4254a336e735107d234a524a2542bb))))))))))))))
(br 140
(br 94
(br 96
(br 172
(k 7 11 0x479571d0c33c947330f345d1da9a6f3d27a36cc399a4c1cf6f4fcefa98ef20c8929d56474b4aae99c5d234788bccc8b9e683a876955e6ebb153408a741cef558e748d1f150a0c1d278e889a4e98a3e2ee3)
(k 8 13 0x5050b2824c6cb17131b2907a0c8c739ae71c74419264d8ab738a926cab4393723a9db8d5e4b96d30c6195f4f15e4d9571d2833147b6c6dace579471cf414d5239890743e7611f0747c49b6c8f88f83a1f678ea8c2ba449b2e79a86ca73350d99ad762e156bb38c4e5136d5463b130f34c5395a46bd8423dae8fd463a474f34ecb5c5d5d0e38ece4b0a72a1d46ca16b23dae61c2c55ccc599864ed31a3a2a99a9c45dae61b6441e3ae39a8919578eb5d0747c8fa8c918d747e168ba1c8f9c6dba0d2c148ad2a6822d4a91c75d9a838d33350a738d33652090b45d23276c88d938f03651022891536703352c635e7693d052262491ec4d0de468589bc96b65122408e736f12d0cd41af8d5763741b68811ce918e736cf3c4d9450ea68d917559c654d06620872c6c332cdb4791739d4c2cedea9aac244852655e53b8e3b3d))
(br 76
(br 160
(k 7 11 0x1c685b6c8728c3eac24115e51944aca9655ccb50d394954650d39495b628cdb19692a44a1a4a4112d445c95961c5453d1f454fe2a2aed4c9dc6d9e54c42ae45c9871b49851c7527718b9474a52ae9991d519044b94654a054f3d)
(br 64
(k 7 13 0x10b38ca1a6a54e3a30ca5678a923aa35393b475c73d08d995523cb144da2661c544d51d33cc538e7a8a91f24ccf38cc5c8a4430de626a92b5e164b445676a3d6425c855c94b3d73849b5d3b1968db0e4654ce38edc4a28fa8e8e3b28b55a4494487914f4b628c38ad847395a4f4db28a8ea8de642d231af1d9291d48d9751)
(k 8 14 0xa594650db70b38c518e3208b227d1ac50b347a366293748c5ccd51d8583694b1d71cf496a6a9e8e3acc548f8a3859267192546c96a1471a358a3cd4516662a3e85a3cb92469ac6c85b8e7b910d792996a1a6e16c8742c85dbd37478b390f1d719152263be773d8d89ad9438cba36cf57371216475c624ce342c718e6ca1e58a42ce78ad848eaca21cdb44d1217252ced131c65cc767a8a8499c7651354951e8d852c75c64d51d8590b48c91df5350cf24cdb1dc8891a165d20e9b8d4679b6e33d26ab8c55221f5450e3898a2b8ecf1d217651138ea2515b09c4474859767a53c5c9c71d4ec61a8692d15461971d898b95f5596d8b91b68f0e75195b4311e71b2c859599188f38e3b254886dc8c35e169da477114332e1691d9459d46a58e389852a44a99ec74e351)))
(br 100
(k 8 14 0xaf272a725ca788fd4d614de6254489a29339dafc45d7f4b137b096140933488912b2b3a1c55afd4ba0c1c5fa961c4915060e1225d23b911235942c944b93126c42a957e4c6961231789853c752314f1743b2c5053b48d7e39d2343a2622ca7a5c6c106e7a1a0e23e714c67236c5db9c55c743890a1c6733314a2967657a3b41378408e74894c2449b9d95e2463a6f9284f95f1f1e70f2728db9d1623a9897243a054ea3)
(br 92
(br 160
(k 7 11 0x7520e529533d454b58bfab8a3a189183a1442a36838712151729e8789115799654560e2fd4b36e376114e45d268d91729e0e1271729e86ad17e6d8b35191f38d1538ce45f8bf41d4635d451e761a595b42ce33a8d78a985516a2364ad244a92ae93ac7990db6bc546bd467b25)
(k 8 14 0xb330c51e7a9aa5aaea2cb2a5a1d66aae9f485c948b9c622e939994b858f38ad84ce8e229d5a5749e98b452d2aecd559928711e6c4aba41e5aaca144cd5d9ea5aad07944d8a2c7990d7dada52d5767b25b891d46c8ea365195b432b2a2abaf327e9a9123a98a8ac96c28109ac94ad2889ea6b2540871c96b223a8b1e71715a5110a810ba42d672220445e8b6517e8990b315b73524b1d13383933455e64564b59b0848d4f574e256a2c8fa36c313779a0f3318a42e7b25b8a44a288142933574e21c76247d715955a476c2584a308153a66ada18a35f4aed94225e61753d38dc6721ae9ea056127e739ae798a7b9cd785a47711698ea475992d44a5a7a62a2a45d262b561214b090b632cc2fec25690b375396527b712caad2762ba61d964623e718ea8e7236c53afc14f17b2a6aad1b6a3a19351cf3b48e3731))
(br 84
(br 160
(k 7 12 0x27220d39b0d14b0a733519e4ee172513bb08d0907612b68b8d16751939475254d57e0ad6bc9696d91e665b3232d1ba28cb11e9bd0c4594f1b5689d8ba719cd941974556a72365855164b511ce52ec6a7ab23cdb12b66215a9b9d95f150e3839316593b8d8a995707156cb428a9a369bb5d3b22f272be4a2456d2bc8dced274c55b3d)
(br 152
(k 6 10 0x4e55911f8ba664dd4ebf52c22d225293639e8647672a31176c4e21c6c245d2342828d95719cb2c9da471b11711f333493b48d0251d3b48ee229e6aad)
(k 8 12 0x1455649ea148ea8a316b242c32c767a246d744cb79571db8c944967a44ee2ad26692a2e2b345495ae2cb1739e2639cf393849494a3a16890924288592b163b6128a56a4a44c9a88d9be7b4f23b3308f8ea76b523b25b89352e2409f56d051b2d141959e858515c48126c76c27127a4946bcf6fa226ad4966a1e6850e38ba4725ac86ccd47123a4f66a38d3dacc949e91692ab70247d5926a9e9c453cde3ea1499ab42ae3b25b893b475134b52522693a3a8111545889c54de929658b9442d90e49917718db52ca362a2b59b0a446d8a75fa96276a328e9da8aada194f0de45ccca76591d294999c6722c250d3fd68659ea0436d6f2ae3a858d791dc42063a91d664b51)))
(k 8 12 0x41c409232511d5050746d0a20f1d12e55c5d1e48ca191e55c5d5abf045ab66aa39078e8ab29498922ad8bc4c2ae4a13f252b479a468ee452218671206e246c20d33b2a6aad988f35f456dc6a26242cd2325122ada0cf43cea228ac0a4479a7361546ca47523b8856a45714c66a5844790b252b6834b14a0fb1d296824e4852b66213728a14ad3c87321c3e91f39d1ec326a91a6ce21f455a6e83a868ddc45690a9294437a4b891314eec25693526cc392d05224753b2269dc6c8ec1d4309b9da268ec9502a3))))))
(br 160
(br 109
(br 76
(k 6 10 0x23ed739d1715e4f8b92d6168a9fc8fa4e8bb8c568a55585ad3f48c9ca55a87121d5ecf23e47ce38b99e47d336ba4c11ecd568cb122c9558c94dd5e28caf236cd34c9cb5d724953946d86a7)
(br 96
(k 6 10 0x122e32162fdc624526c904fbac559b4a1ccc8f9aea35d85dcc51b1465ac94a1ccd1f4984cd5654afdc681055d45d62bcda5189aafe6647d178590747c55c5d262bdc68d)
(k 8 16 0xa30a386abc26cc3b2a2aa8a5450f12135495e4cca8b65b090a9119651a36a5125389220ad5d9974549502585250cb4686bb2d0345c68ad584c929465c7452cd440c946588d326c2296722055a2d420576f332e3a236a520e9c95a8d9ae84176f332e8a42e4b8d308f332d1b1023cd1b46d8485137a1a3611f4346d1aad1462159235ca514e4146ce6ca28aa199679dd440ab5390cf42ce34686baeccf40c96a24c475a7698a344c57e5da062a2ac32eea46d5a24f815651d92a0465a36a59eaa446d222450a1e68528e92a8679e34184ba549233d09142993518e8a324c8a9fca738c4f9262b48553bcc7993b518a729ebb42d5b430a72f8a745a7671c6c859c66045a9845faa67a8a8bf1467d1746ba86ad216a325409652ea56d453d0a3216a22b4a3b2ce4518a356d0ca28ad4e6ca9ec6d4ab9)))
(br 115
(br 76
(k 7 11 0x305152469fa56cf0a76090767a2b590ab678ab8a9478d82bcfb156093333e86cd19e2872b23b33538c33362a951511d49d26ea72ae164943ea3a52ce59e564619f43aeceaca44cd8a8c335c8acec55c7483a734599a8c33d66236a1ab59a2875126646d46d73357224ea8c951b6191508151d726688f2ae3aa724d833d)
(br 82
(k 6 10 0xb19245d0922ee2467976710bb4f57e852b49e9755455d131baccd46146b956d0c56864952cf2eca2a773351ce42fd2a4ecbf217755199a3649dae442aa67b1b)
(br 64
(k 8 14 0x2e50a47c95072b45693f3bc8f53952c124a42d1560d645388f1364faed3310aa75c8712153a11f612148a89dba90af310b1b548932ed152a28a9315e53799aacb3a62a1a9ca9609310bb29e66b92a55abf043986a710e61aad8222e92a7cad18b47ace98a86ab08525c7f2e86d1fd0e59d435fa9d72304872868dafd533d27a4f7024fc3ea1d0b0d792a87376c8a1c96a2565314ec53926eb0a743926d71de9fb0c42d72b09571d6088aa1653926c114353b2499a1621d4eb9488b090b072771b19e6ca7b433055235cab2ec8db0d3a0b9b397e2ea44a1cc55aa317e28c8da9d924e95a14656b0d274758295)
(k 8 12 0x912a49d0919dc1c92a36853048390a6088549507306ce41d25306b2870a960b3426e62939862aea1cdd822a4a78da0e951864d8b91653a1c4a1a0e8dd848db04bc945b3966a1c952212691428cd54a8c28fa119a9d5c8c1335222a507304cd183592b24e952a364cd4182d91b27551861a4a83cf45598641126710755392e1d55647b050a564bf17e9ec1cc1192a3548a2b655156447a6667afc29d82cd0ab6c9265399214eb9334eaa3489073052b1d))))
(br 103
(br 139
(k 6 11 0x264a9956cb1ae61a3c495ae9dab45a94a5486b94ab530caf4c95b3d0afa1ac29ca0e325322955a95131294c3658a5245074951e2a55abf15acd)
(k 8 15 0x812d664903674f55927a2ccad98a4415a816886b25453a8d32c31225189528d3221d52af1254091a5d5392b54a30d252b49295a8d0e22bd5a4ee72a5688cd4e457c94ad13d4d4478e21c5471b0e2cbba9274ee72a517e8d9e66595a92a055228c8d8afc49c42be0e6594638dd5394959235d594ec93cf415f45a5927196a59e8cbaca1c659861fd4a54d0d2ad5e95107578916b91b4e54aa308f35e4acd4cc8c4e52a2a3432a339528a56c871494d9488a524448c1c4a94a49522a36485588d2951e50ccb38dd4a291e55c9464d84528bcd14e65e551869573954864d2c32d2a28c30a54cd1cde44a946669d4a592a2bcb32a4c928aa55199b512a62bcb5718b355cf5331d14624aa9438b32d5221594091ad10814392a51a658629f5729e28cad9dc6d435295729d2514f4366846e9623d0e66a65af0b))
(br 97
(k 8 12 0x12717e60d5c5188a9fc9356d7f1b167518d7a58b95fce46ba7a2fdb253d77250952b3334ed764ed4e0999ea9c9eabe4e13753899baa8c1bc4ba8c5da554f671024ccf63e4dc29d02274a7648a75cc7d7ef31a26496153d634ed3226f755ac5193547d844ecaed666e9ad5d8229ca5d9c9da9757928799969f11ba788da668aa78f865d6443d2c4951b5c93746d333d6bc2c53a4a9c8f328a13ec15cd5ca5a8a5cce63e2b24a99a9ea9e4e12792a72d924c49d9679946a75f8b524ab929654e7a11a871c546c10a353926996bc74ac97e47c6b254bfc4864a554b4f4bfba94b2fc4ab04a597ecbb08a7a9c99afc2e49f47d3f23d4ec112e3657e4c51f23d4ecbab94b334d91775b29627ca72feaf3d9288f91f53d2c5792e59d1f53a5499afe7317)
(br 100
(k 8 15 0x11f5da1c4b8955654b59bbc2b28793a9cb3a8698a765c93ba8a2a3bc98973379989d1233113a53ae63ebf20e8f94728a5157f1f43946af10e8f92655a0e3ac99a3ef314a98a4ecb23f4b5f8cb4f84993b1f4545f99abb57c8c46d256692a8fc2c668c1156cb1871a4945fb2ef21968390abf52c83a8db215651c1d1f2fc92bbc9da8a2fea63bd0755baca2956cba8c744c85fb8d822bc516668fafde651cbc94f8f8a2d5d6198a86bf254a1d2d9717)
(k 8 14 0x51ac2ab9729db04294cd65c5c5c891608bb1de5f8de9aa9e3a17ec14689527a4ad3c2569e4792f1714e5dc1c5a976ef0a79ea2abf4085bd0ebb2bcbf0912157254a6a266bf2ed0246bbc599826988eae57f1f0b52bda626c955d840a3ab95fc5d261395fae45ab042fd72548a724c7560c7422a4eafd5222abf5c847d3753926bf10ecb0954d90ebb60a045494b60a353e24eb314347e7a5ab4c2be7acb07793d93acccb2bd4e47d1749b0532f3))))))
(br 154
(br 96
(br 100
(k 6 11 0x2450b2f333364a1a620fb7950d1f4c6a6812766da168bb8c1f54383866d0d318b9deab0fa2b2669ac7dbc8e748cf3598cd566868f94355e63370bf9da631b)
(br 76
(k 6 11 0x2164988f11f652348aa7e0e25e2e1737508f5ca2e1e3ad4f8fb6c2cd728e8ab57bcc879172ac47d844fa2e6bcdd1b859534dd1b8f88fcdd1b26e8fbcc6ba3f1d26f175391f23e811cc8f46d26c3)
(br 70
(k 7 12 0x9b99aa32669ba3645d0247afc5768e99c4ca991e9bd64454a24cf4245f122168f38cada1671cdeb2db08b8aa8e9996321d376da16ab2668b9376d8409f48b51a96f32365591b0e7422ad1bc4898dd49352d134088f2ad531665dcdeb2c3)
(br 64
(k 8 16 0xa32b24c53b45e7aa71462768bccd7e5d8bf2773d53a7c2febe27aa7438a78ba4c9895a5492e518bf2eca1a3eeb18b1d17e9b22a5d98b314f8b0a36bf17e4da36bb49bcc4cca3267132668ad6429d727590f3d7394f17eeb474a3cc5e6ab10f798eb0ea8a9f493ba86b8f345d5fccafb5749449d4cab9e73722eab46e7a3bd0f1569bc5e96494ab2769fd842adcf530ef45d1e6bab62eca757e7b37ac8ad2ad1d45e26c3)
(k 8 13 0x4989f16693799b627ca756586b938c244a20e33ea26b2ab0c35184f5ce9330d4e45c92e8451187594f8db2ac6d9e661e8479987593e8f31728db0cdb0c322aba8e99a2bc61a9c22abaab04e2429dce79853ae51b618a1ae5563913e45d0b558932ade643d1735d875944836c13891264f9861deb95b5563910b6d9374cd87595a95d23c61d4d1b053d4ce68d9562d4539cd1b2af7239226799566d9441e691bbcd726717619151464bb150b6dd652275)))))
(br 152
(k 7 14 0x3e92215e7d2b291274ea5845d1c50227b7552ae45f9b6a5b2452cdba7a2e53aa46d9574dde61ceb92a51f1b09db0c40a9c8b5c8e723ec322cb0a9d921bc8b29d5210252ae4a914ec98d82a54ee714a64952dba1a8c7999e14b751464894a710c54893b616484fa948d474abc8cc92868dac2db14ef354b2c4f5e6548b95288baa51aad)
(br 72
(br 176
(k 7 12 0xdb41d2546c4cd15acbcc3ac74b298a8aa048b9862ccb544c8aa1eb242d4630cab4759a11e55b2d0746db69909d9989d3e90b51c5fccc5fa4a79a367dbc8cf51c44d5e32d7f33a196559883a8cbf62b24acae228d0216a65d94c54553231565649816651546aa460d4645e26d9)
(br 184
(k 7 11 0x2a4d96247991e4ea362e71223451d0ccb1865ac6f3a7109d5c9563149d23e8ba9e6e4f4a3a18ab18a53cde0e20eab9e73726e9d09d8baad9644e36991869e95219b0b30d325291aad05398a85cdd1b6189d13aab46d9e2ac35e7a35e66c35c8ab548cf17255ccd9325)
(k 8 15 0x2e4549739d0d228ccb41d1b649c4438a9b3e9622ec333e7a2e5b623ec350d4618adb11e6295ecf19ec9839450a7186cfa99cc9ea04619b65159e8f21653a2aab2162ae2e9d658f3172db30e369914a469651b689c54679873d1e69d4cab45c90e236c3a599a39d46264ab09d314a79ba36204995cb0e7a1d461a05b213a55a369967c9427a8aab502494cea948d5495b1b666d74618b5678c344c8db6cc36523e4988e9865795b53166ab46d9e5651d53cf436ccf328fa46851994929f48d85966c514a619561d74b28c83d65e633cc391a75322aecb41c519b6f346c41d728d9c42ac6d2347db288d1f58a42c83c8d3a9913aa494faec959391)))
(br 64
(k 8 14 0x494519e6388c392ad451a9426d863893d574559a64a9d035e7b25618a32b453d5d5667a55d5f566df25738ac89eb0eea5d18671286ad0a7b15439ec95e6b91ceac8cf388aba3651b9c89b3c9dbceea9295aa90b5314cb7985a95ad715656a959e52caccf4a322e79953b5b2c28e6e2ad7d4de7b2546d86991465c95228ca9388a34cb245599e18b752b5ce2b24cd7e62b9c9e9a662bcc9e98a42c479af3d9291f8db0d7228d1b0a379974ba9c5b2196f333c5585d67a51bcd259b8cb44ca3bea36c34c87149454a659371186649ce22af33644cd1533cab7988f46cf32b5cea913379996c95f892976a3a66b92a4c9186c1c2c3e91ef31524c9931d5185d946e73cc5a8cb61a641d4c5455e6b9002248c554b26b361)
(k 8 12 0x15ecf11f9ba36c313239cf311bb6aaecf52aa447946272a33a93950d1b528cd4c828cfa4e9d4a57388eafde628c8e932f30d799a172517f1b61ae4274ea46b643cd434966e30e361d4a7d9572c9089a3d522ec79afcd94688f3ccd93a89d2666736c29d9a5f8bf79c1c7b648b516a61d146bae44759e2cd9261c4c61a168eb353223c859c6b903e96adb3cc8d9e6c35c9d48d051c74cd67986990a9bc8b2ae495b3686235663eb24e361)))))
(br 172
(br 82
(k 8 14 0x27a9919e4eaa43a8859eda45c8b3166c92a6ea428cf34ca5a7ac34c843a7a99267751ce93a15a3510e647b1229c4eacc6199e8f4c8a742a442a6ea33cb52e5322fcb923d0a8113d24ca72ed0ac485dcdeeb310c98b9338592745e465a42753242a44a3a4f511524ca044e97731798cf1664cd9e6bc2c625752659f2321a59a62f30d1246f224ecf4797598c5eaecb08f35eea428b92bd320f3a8ccc54aa2cf6885cdd468a149940833d3368b125d19257a648548c1c649725748ed1d322d48531242b248b95e6496a42d66994890d5e448aa2b4d95891e68ba169926685dd48568868dd46597268a14679725c56a994085da15895d479b2c9da8e6343)
(br 100
(br 96
(k 6 10 0x49ccd4742ca1a24519d42ee8e8a91799a16ab1768593159e664c62a177474550b4cd564543bef298acf3339d4c8ea162fc448eaa78bb8c4f92e2af5d10255d9451c95767190b28ee724aaec5d4f37)
(k 8 16 0x1612e5334dca78a353b6c9b93b6dd1c2665b1d1a22651d575231726e99c8c26702548ba974a2d84991246d9d693aa5025944cecaa28d46350d4b545b09249999e28e1633d0bce9746790f2bd466d90e992e285488b94b54512baea5aa2a6485a149ba763468bb1091cdeba4dcd1b28813468b75a88cf624a7a96c5a6f7526e22ebfa9a1412254cce5a28e91b2d8662f326e36c87a38910a748934c5224516af518ea162aebf41e462a4d1137bc8af29d8a9123aaecc62ecb18a4e913b889d68885ccd3b215494b54511557666a2e44858a379a5a2deb1aafa54b6765766f711674eb452218a3becf5338c77d2c39e162ee473719679a1691d16a32522ea3a764ad332569bc2c73d1c6dced461237119e33e17512a2d1928578e6cf42c5152253891abc5d9613675a549daa6bf137a9b6de743))
(br 76
(br 96
(k 8 15 0x19b171665589b91eb314789a7aab6293d51c4193b45ce75311d51951315d68123c3367aab13e206768ba8f375384754641a9caf11d9eaad121cc8795eb915e8f2264ac9e5791eab49b9ca3a3a8b8918ef35eaf37166358d745cea35c8f44d861648e2a54c8b88f85d8526c3051a7c6524533454e39da2e26696d85431ae8b9cf258591741e46db12d2a35da389bd9cb350e7a39cb094f27e6ea71de8b9d455996898581be9ea71229f628b98a8b92ad26f3)
(br 64
(k 7 12 0x8ea149d11748db667a4a79aa475a3a9388bbad274760e27ae733c42b6e4aa711749ccf36d4e44d56cb27a24485628754e93d2754655844a7423da22c2489d53aa713aab9294726ea2c2c4b92317474a30918baad96c31cea1835e3a91843c2e2ec30972167ae736e4a0972ecf49e8ef61a8c85a2a8736de6b91578ba4619e8f3bde63ce8627627e2e9193b45d23b8ac2751c62e67a6297461c764ab5)
(k 8 15 0xe7246db0a3739b7431862a6c38e8c328acf36e4725216cb1d69e89ba56c35184eb0ccb439b6f31b6738c315767c74abc8c53952579b655d8627557176582b91624dae13b37585de3be3a27aa8b5e4656c47c2e2ec311e6051324e8f8e95b38c8f11f0b2762e23e46cf11d48ea2187232353a0f2a762b9e4a3142e6768ba46db18a57b3e0e24eb336c6296ad324ecb08f10e9d93b3c28ca9cf4875c90b33d6a22a9ed1c4b0f25447225d94754eb0de691083d0c2bcb39ec95ce10e51a7ab928e24ea79eacde649d331673d21e8bc2c99a744e91785b2c45d1d2cd4e2749399a172561892a4e89acc54d45ab8b37989d92b0ca189d92abd9ed1)))
(k 8 14 0x6c52524a8d16fc390732ea6859e67390b24cc5214d246a44584db658ab54de7310a332c998ca3d94f256d9ce32ca8912bb133b090a92b15e6810cf659e68390746965545525a855a44a341f1225495a1699aa4b5ba8ab1566920455ad42459ea90c3489d430caf28a71acd2254d464ad11227393d2ea11e812450ab0ccde61b6a31564f5266dbce861d4b495281244739863a8c3674ceaea8540d464ab908ba4c49bcc53b0d7271853b9cc313d8bc2d5617249d56f313e55ada45cf645c7d2d522db2a624e8ba9d7255b0cea16a7521c3d923170916daac13f1757d7251ec21127d3452555b9c6d96f55943b08aba9bcc49976181a3d855353b0d0245c42d1ee7216ab17685b0d1ac1))))
(br 100
(br 184
(k 8 15 0x14b17f3750d631b69ca869bd3c4596db3cc4a8886a8e72a18cf8d891123494e64a53cb2a2b5b2ae8a93151dd499a2a20f154395b55d4f41d3751d9c83a6f4b798f31473946d43495b73b29e52e621674b19e87b6e764c4a7d9c53e868db6ca8c4ccd73d1c5c9d62e4cf43e7653db646d43a5873ced37574a1cb55166c2c4c90a68a72272bad949cd76a24dd631665467e9bd3d3b92937272a346c67b2e6323272196a9a775b51c79d2e5a4c4a7afccd52ebb17)
(br 178
(br 145
(k 6 10 0x157a2b029128a28d4b9cb4433d2a4cd7e6d89bce5462fca3b3d961f4c38dcc4b5aae65a0e4dccb41eea2e4ae9a33719f539cd444dd53a891b9c93746c9dc369227c45986bb24e62c1)
(k 8 14 0x27255e6618ac1cc54f9bafc9b9314a9314dd0f672629ba8c75a9ea293798b6d4b12753ec22aeae33cab36c87a3ea3a18a5cb60e41c8fa8c99871b08e3a8a667229e8757c9920eab60c742e66253ccea72b0d16cea59392728398367156db19f4b8e94f51531262952728dc4c29d334553250d39afb6dcf470a3a189929d4f83982544344a751d0c838b927547392a69bb0428d4e61c6dce2f7314e545137989a25252b54d7e26f3151dd4b09a23467246cb93bccf4de6234561a2d9c689822e6c2a8d2de6265454e4a1a3679a73611c6a4a72c11e6c598aa1d4479cc5b73b2a2b385ccdc5393e4bc3c4ed4acf47d4629c8dbbd1f33e9650d374cdb70b))
(br 190
(k 8 13 0x32cf346c519e685a2f250717989d519895d5964c87118a4ea6523813424ed474eaf2d104ce04d1a2d741cf472673b4e94528b9d216f24756d605833931a4c8d92648549722275a228f8d1d48eb6583491798e94742d1da493356d3f55ca993b998db5d6b685a14ca9a548b6448983499289cc5ca7a7347aed849da561a2a7cec68b62bacfe0e226990e2045a2a39c95317eab658e354cab6086d9e73b51d0b8a92b42d3b1b6f3216cba294742ebb51)
(br 196
(k 7 12 0x10f65a874557496a3ab692d1c6ba117659746293a99a28aed248d9e64ae865e56f42e4b45c8a44294958eaeab6939ae89d6858da488d2958d236a1a737911a9da2b4425696dac96d3e924b6ba1c6bac756d9cb0451d4b54d39304a3aa6cbb6891274c5a2cc456e3a494e328a79b64a2d6e7628a515b3795bca1a635b8b94b4952b183668cdb3a973b859315748dd168f61)
(k 8 14 0x52ce455a9e5d53953d44a79a34925a184811026753a9f61139a8a92b08870c240aaca4a442acc238922315036142c942eb319c8408e75319e71907a9aaea2244a8afca8d2e921a28124a9124a43eeb51a28ab5d450ea299afc67977130b3a3d2ec2cb2c22aeae292d129e0e54d4757c5d54f3b2aea397e83aae861033f38cb920eab102688879cf515e5234510a688c8d45234919e3598a59d864a115252f2a89c45c956256f2d119e8fcc672a30cbc08e70cf55c1c234856690e41d46a5c947194ba9956cba8896c1c52e5acb2669d93352d0b25b09612ce66a9751316920e3610ab38f3a96aeb519ca6414f915d4e31cea649d0755871dd6721c73b51c610bb29d0255d44358aba18a72acfa86a26c238cab2c32d4c539b68ab24a53b8e92c1)))))
(br 82
(br 142
(br 76
(k 7 11 0x1812a47194f390e41cde4753021267254cf4548e34b45ccf4e37120e39cc39c8a31873d52de629c38952cf3cd0b65d44618c32ad968108f204ab9ea9651847b3caf8381ae7a4394689b3c4399a51c2d9691)
(k 8 14 0x8927a30ea28111e28d5731166910e368411ecf48dc6a228cf398883996ab23ce3a4879cf471d2450d9e33de745262a497712266f328ccb17e5990b33d9651cf42ad0732f42b8903514c6ea2fcb52cc67b2c33d9651d0c67c1ce221c712548d12ec315e73c1ca9a1a55bcc4690d1fce324ce2a39cb444f6ea4b53d389654f6723cd390f31968b1869e3ce6651a89811a4854888f2ad0d19669988db3cccb1966d9e6b7a3c999319c90aabb88cb4c465aea7121502a905fad48b25e7a1033db88db1b7b10c22eca928ae240dd539a88a724ce0ae6bb98896a7a7134551839454ad3b4f5311a3071861c6a2688bf98ce46dd0d46b9))
(br 139
(k 7 11 0x38b2c2acc365a6496861a644ee72b938dc42b54f49de6a1879dd49915eada2907968cf6a5811861cee49ddc46199e999cb44968d1568b530cad14b6593348f2268d152d4ca44baa724e5866d8c32ec61b445daa4419b6b9798d1272a1ae55b31)
(k 8 13 0x1439ea66679458fb44619276791f689526ca4493a8b512ce6c9525ccc453d31b38a2a4e6ca44a2a4ed14c67a10f68d16962734553d312545cc4c5db6c4e54368a633d73d1c5c8a32b6862f299d4d459c971245318d84359e9989d2e67ad11a2b8a442ce97512ea4cece9ecc5e630c5a976a9143a8a62b96dcec61a86658599a646d861af3d65a64a193d65e45222669dcf52d32d43688b395aba8c34ca8d4b177431b6cba8c2c4c91b32e7a079b3cc332d333d13391488679871b3cd4927739b8899a3ebf0cf79cf483d24739864ed9f39688db039dc9334eee24cbcc33d32cb372344c3576e24cce6a210aa9266b915a2e4a951ce454b2c9ca7a5d97233cc36cc6e6323)))
(br 76
(k 8 14 0x5c96b3d52ccb2bc3457247acc5c8751519eb145c91e935995e20c6f51c92a4c8708f609a295139a394599a8c609a249a8e408b3b791e3468b3d53b9c5396b51c811479e92aa713d53a66937394748e16ab0a93456655887578af44c5a94e5797c7915e5589eaa489b45677d3792d4f5431a2a8ce44890ecba38928ca39a1a43abcb524ab3498579575115ed10b5478cb55a4646cf21aa999a2735162851ccc60cf54e8f85b2cd3d15130b146bc2c32cc1a99395cc7c8f92ed614e67b45512ae8fa16c111347956cba39454b433cf44b53d53a3ec1156518a353b2c8588553c950219f254e646524a4d4d6111e1473347d72a28a32561b392c2266e743d175c899a9ccfa9c9526c3)
(br 64
(br 97
(k 7 11 0x3445fa569d8c5988712167a1c561a2ae454d4e4d8bb42ca5946a7b08852d5532ac51a26a9ac255d445d94f31abb045a851a7aa76094524eab28da2cb16a28c8f689512ad6160858d5342dc54558473a4e6bd457325)
(k 8 16 0x5d91262a9651aa43157e5db0447c92a9d7eb927a6296a34445e668fae57e21c9528d769310e38c9342d2e4d9254ccb0a1649ad4bb4f88b2d5334954622c5a93b99b0493bcc6ba4f2526692a6c215e60fe8592a9c5d89dd0daea35c84790aa72c2bb0bb4cec22fcb52ed75248e25450af328c85aa6a2b2c23c9762a165dada3db044ba165d8ca3d93d24f5153c9552db17e146a95d89e97ef30b09f4d1a1a8c51ab6af9a228c9f1b643a9ea227d454eec3255c892a7c50d3d92a8c5f9464f8d71f53143a9c5194e28ca75ca3c62a165d95242cbb5194f6160b9c21cbf9fa4e8b8a32a3255c86520ea1a4abb24d5215752e7a99c5c9e92b273bde61ac87254ef8593d27b0707d5c976a3085d45615cc94a38b64f6c68588594f3d43b05ceab))
(br 70
(k 7 14 0x266a7b6c57b0e1a7187521d1731228b0cb7b9d1e49d0729230e4a24e725129e8b9878955b0423d4e39c47b0d465ad232169351d56d107990b45ccc47a9d25a88f332d39306ca6c9121cf4719a930c244b6f721673329cd114e544c2609a221d0868a628f1315da6685aaee22a665cc4d2a9)
(br 52
(k 6 9 0x47aa439e4a495e6b9126558ab5a92554849956f332d2ad11532ad522ac9f2aecca1a935c855aa597311962ac9215f0719e4fb2ce24282468f54b3c54a7c3cd0b9e99a5a90b54aae4a91)
(br 58
(k 8 12 0x98ad42bdb635d8671851584518514fb6c4f94e14e51b0b9d1e314479b2e8a14b50c31ce61428e742cc344923891b24894556c11263cd56304695578924b7148841d9eaf11e71a9c65a72ab4ab44b0931d0857cf4a31c8b32bca32885d48c4f5664f54e1f4a7495469373838a163fa8c9b1467b0f34955e4d93151a4db63048f286a307d38c948ba0e1f5462464ae70e24892360877a4ec21f51798bcd3e1469314747146db13d1088928bcc49a8e91c2d561c489a622fb899ea922eca742ec29cb049e946147a112ed6f32d66da4635d0f13653b9d1749c9586b9)
(br 184
(k 6 10 0x9294627c3892298a4de63cd0b5591f11fb5bcc45d232561ae428d863e96a2ac53b6265a4ac31c65591ecf48b44659e641ccb6d891adeb0b3c2457edb47835a62db5c83e912cf42d56a9)
(k 8 14 0xcb544499c4d91494e61a71808b6a86a243797e57a1556c10c39c830a167a1c6c23ce62b913d4ab444e61a719b26884992ef318618526852257254479cc4d912ad119651866d4531ce8cd42ac291044a4dce2d5b62147343586c1dc8e4989a210e4f9266d9cc6da3c9891668aad524e4b091f2541c4190b439224493149bcd7230296d94244851f5e7510c3a8d84b0acb3960855b048921a68a54398cb47956a9041a8c8f1255396651a4c9f3c8a30f2931568f27cfa24b5144ae74224c9f23c62a8c9eaa447956609529518254a14929b2495720c2b9b08e2890a745d523cd723656560a47725117214ee70a722453936855cb0c8598649c85b9d0aab60814556c10c3ab94683a4ab94889330cb50cf9e8cf0e69291255a389)))))))))))))
(br 134
(br 160
(br 96
(k 7 12 0x11abf11a27ca940aec4ca9c99916538a9236924c96d47672b111f2ae9988edac6323d322548da4b5d630b14326d0b5c8615463a4c9392651a2548d12266a64b688d8ece562db14f85899919478e892c2d237782e54953c2cef2363e3be5ec325e9186da474f2cb6d6696353d862fc599765fb34c3266af9d89bafd2f988612c63ac9)
(br 92
(k 7 11 0x2869f8f3838c38fa5f8920e42d4e57a6429dce5588fa9cbf6190b17e73d45632513a0f661344ea28cba41c8ada43bcaf798bb2bcd183e24e21b7432668fbbd320a3a793e8fc2d5f23f4392b2479a862fcdb8a8f3a3a67310a39d43aa74a29756212d58d44295628dd1dce5454747d3319261ac63a0c3a78ff5126c5d97f4334db739)
(br 100
(k 8 15 0x4aaec9ba86e70a925566cf24abf0bfac9b6998b32fd9b3b0bfa19224dcc4af9de5f8a494c6753b0c4bd4e4392e28b39a3848a8b25584a2ce54d3389122a58a34ba2843fa66a9244e2af095b3d9a334588bbb7b12aad153b579861565dbbcaba8a2c63acf8d9ec77a8655d339d8388c38d5e4ab922b18ec1c73a3a2d32f41c5893b3923b5f4685394acf39e1628f4f4fc53a6e7f2bd072be9ca4699afd361cf7911bb0a9b651ceb127698c555253c73cc4af1ce6dcec998cf58c7686a30a997a4615f469532f5791f618a1cbe622c230e348fde63acb054ced4a4bcdb4ec4bd5345578a1aaca1abd9a47c85a668fbbd861863a99)
(k 7 13 0x6356d174bcb02aed35250a33cf32b0a4b5911d48d2f678a328697a3761535cea918d457125969a1632521469ac842a9acf1155854d7399e85ac4bc8a51c562a8c7458a1667a35520cfaca5eb314e4bd9ec320e14ecd0da3aa6cc37399eb11434bd6291a3a25e711fd9eaf4c8b126c58b0c579872f23e5445794ab167869c7d871d0bda5a92ac6a2a3b9e72d1))))
(br 156
(br 151
(k 7 12 0xc91864c96d2e57114e4cd656315172324b95094d475a223ac953582294b929a8eb0d631f0a7b3e3a17dc3ae64bb3d0e324d13047798a4b64eb1618c1314a2c9ca7aa55e324992c5722c468963270b558aa54b4716d586e65b6be306d2182c3050db55e284b152972c9be8b92ae53c74afa94579de2e58aafac6e2142589a260abc68a9460b0e9b33)
(br 142
(k 8 14 0x52c51aecbf1735455221d42167514cb3c1c51a4496a0fe38d4532c32e6af8e6438a319e53a658617e6bdce62b118f54d4a53eb2153794cd4fa394328e99af2a91964c9474fd4751be8458f69da1ebe19f3f2a228cbfb9abf1f7995b043a65662bd9f511674728ea77393f1a71f49c0f68951a9453ce747ea24da4e9961b448f90751d272f6a1ad2a5c7db653c53cfc46c7c58c9d86c12a2998932963e24c629775b51c6894e4cd45ce2c4c128423f73abd44b4a975b14f4724f336d9512143da24b8a62689d449a648fa94224da2fcea52ac586b906da3ea12c34f29cabb460e4c4a165857d1d3f2fc225a29294f07112e71a250c7d460da89284bcd853228f072fc61c7d82c9)
(k 7 13 0x11b4b5534ec5156251a9651712be9715f676455895f6a6c92a2adaa64b68f590af30d926095b8d93356c4c4c158d46574d0c9a3ab23051ba6883a9ac1099acae493b2676db2b22944c56d8a95757d555c6b6c916228699262a5a88c92c4a5add66762775b25693d469a4b428e5a4b531c4afac90d1938d12ba52ac65b590a58dd368ee7)))
(br 152
(br 82
(k 7 11 0xa8a8e6194e2a666f323638d592a65e8f11a4d8b23c8cf54a8ca794ead94da3a668d84ec8d1d4bd9622d3351b2411aa912f6591e2a547892e95918748d9ea9a68f31a44bd595359ea942b443cea23ce8e3ce66b9)
(br 100
(k 8 15 0x25ea733cad868da446aa68e2a7332a75b2eab0d1ee20c362cbc54d1c1ae74144d124e2454b3ac49c497aa6a3d86ca5d5895945e6eab0d1c4ad4e689875bac8c333c61d6d4718657cce9af309d2468ea457e6795e28e9babc688c379db51a1ce8ea46bf4d9251cf1b14e245a32f5491d36c6ca8ee7a1a8c24a7d21c53abca3bccdb97899afc5dabe4651c67cfca3cbe3acb15351d4d79a5e29caf266bf8e8bf51c93b64bb24e46c1)
(br 166
(k 7 14 0xbf10ecf122c319e275868d09329de661b0423ca77399e246cf39d1ad1054c8c2a6471b159365872f478b9887a6f5192aa499d243bcceaa6a35979850cb35918aa19424e8e3469222c8cf3cd2467b64a951851e469da5f490db4bd1da4b0ca4bcd82b1)
(k 8 13 0x1428da148f28c564692355250b3c469225ab0ca485dd3d3329de661b0429dce618ac8f24951a34aa4a167b442a325428a7b14a7478bb518ab27c4fea2adaed337989b53cbb4cca76d860a149114e5d91b3cd8a8118a4da5e8d9e67561ae436e7636d5325a95d1de61e4b94ccd11871b30646172c329cd1979471b667c8c23e4a2e98248d2f17ef339ccf3cd2491b648da5e54d3392ae6e2125306922fd73514cc306925cb6c4957230692c328e1528f91b3e3a1b6ad99f231b61877348d9f2f0cf91a3aa18c336e5ea308b3c952346a225ac32a296a2c475864754745dd49229cbca2cd11522e4a9a8e74ba22c53aa6c21535192bceb2b1))))
(br 164
(br 100
(k 8 15 0x2e4b89d493df425ac322c91a5f7579879a9d338388ea9c8b25ec351974474919ee0e1368d1e4a97988e9e4a951c944ce0e30de6136c327f1d51d34659461be9e46ccb618f332d165f559043b2ca38e832ca3c6c76fb910babe8c3468f64bd4683997719284da0e71cec97d3c4d91a62d1496d64cd1862a48d308a52353a1958b914c907186f31e6d2abba13066dab381302b4dc473986605698ee469a9113b276537993b46cf33d95951454ced1d5199614a66dc462e45322646d9ce91c9c799464cced1da6a8461899ab6af276cd21642cd958b0e4a334c38d85d99a578bb6dcbc4cb9d0b9390b5c485d665a53cc331a58c94a5acab796b53cc3a3cbcafa973b8ed8448eda25eafa792333491a5eaf9d8ef6192309130d4f0b938872fca1a164da9ca7b6ccb0a793b0e3ac1)
(k 6 8 0xb9244c11427518233c48982c3a6a344bdce2a31d6794b4bc8ed355961a6423ac16b8bb2e5ce083d664e11e998ea1d9e2468ec6c9193f8eb048f94e5fcbd86b1))
(br 168
(k 8 16 0x83a6491d14919e6514b9266e2b114a27ef3bc9a1624c4a3433f12a521eb992e67a16b15486b4a1d9d7515e8951a2666e2467a4a91a4e33e6641d234cd27b2933dce649da0e4fd97794c8b32ed0b24ac339d731d27ea3a86c48cb49eea33d2349d3224699a290720eb119e33e0e65a665a19f4324e50d9e71a6452e3a85a46b192d646251a0e447d7e89e254a5151d4eca341d25589795149114683a951219e619cf1d2cea5c8d3242ce7494a3a7f1d49c5f9575159f23acd343056215f9989329649dae7e4ad25658912c49932ca5962c1a6c74ac9964949f2fe9b23619231632b50c2fcafa8e7e4fe96a1943264b1ac861a64b1a6c95ce2c49fa664ee0e65a871d18643d359ed9)
(k 7 11 0x1566793b619612859250c73ced2f13b519332358c945996a559136792f618a1c2d232265c9872f5889932d93450a12c4d12574b929476594b1a258d94a7d1e5e51d0b324cfa1c74938ab33cc32c52b49e16197272b72b8e8b12149941c61b2e4647491065a6ed1586dea3b0e5f4d))))))
(br 138
(br 160
(br 100
(k 8 15 0x1551532e6ce4ed2f50aab5f179a7a93351675e69eadaab5113e53dce25e4fa9ce733e163acaf27e97b35522bc59b34c317eb9af8af27ec327ecd20eb9a8c944d4c0d45722a53a57d514d69e38cb98ec7c2e5e62e5b638ccd11d83abd9e53d1d8f8cd2bc6dae62e13aaf334c2a4aaaae65f4313e54d5732c65c6d7e236bf33d1f4bc3357e6893632d5645c53cbdc6196f339ea64ee255228ccb093751e6519967109b5f9c6558e7a9b066a0bb55d5da98b94298265afc9f2a6af29ea3b3c6897271adf2fa1cc44bd225c99a3455539eee4e70232c59aaac3182cdb1866a84b315e5c8c166d569e39c27d2f7397f7b25f5f25f5150e7636cba983351966dd0e6337)
(br 104
(k 7 12 0x5798226d66e724a9e9d69d8a7bbcaf25c72c490ba8b0ccf049a8eab738489d457a659e265871d1ce55c5fa3f1b1df2f13685c958627698a9ec367a0457a764bd9a9892346d2f4e5866789dc9453cbc67d0e16b1)
(br 96
(k 8 17 0x912844f9571d13e4989f173592a57e81234659669927a3bd570b272214913490b26c4b93b4c49dde49dee6ae4753b99946a92162fc98b5d0754d650217649cc44dd0b54d2498d649dce51a4cb6c5646baa5022a454cf454cc63a47532e7176565395f96646d3726ecd2bcac9495666a54cc5ce2769c9c4afaa22be878f09135eaf631524ee929ccddb6292495372a549a7ab2d74753b85ac455d3354858cde72ac8a34cd5e2a6718b26cd64aba6651aa66235caf9d95f1c7432b24cca354cc44c88554cf51f8eaf4539ae8f9499b8d74c5373194f45ca7a2f254de16525314951f4693745d3626ee72725ccbc52525acc2c58c8ddec3)
(br 92
(k 8 14 0x27cab049a8ea91fd358b8d785a460a39ea163abd23a8b9254de16b117e9ea6e8fb0c26651afd028e83aafd561815fa053e3bc5693ad31de97d0d6214349a6aa3ab434293565355f966f317e8d9471d5e8ef26a4dc5c9fa371d6196550c9b34d1d0d7bd8e61c561b2af49a9174bcb293f37a1ac5b73125e1c57e588a1e1483a3f758e8b1166bd2d2d317a58afde62b48511f54c7469a6492a3e4951fa1a6eb16d875a3aa7c7c97a8e6dcdd8739)
(k 8 16 0x5d5251a6ad25e518915a5ad5d64b5906dc6eea50d5a36e4b492a650d334fec252466dd4b2d863646c7595e66a3e5e2ac9d1ec8ba5e8f9291b50d2f49546a914e5981047d40aa4ad284b15d9964d57e4945be2e99a6a8f1ce2ee48d2d7a4f5496549158c6c4f57a58cddae24a9a8917999e34ca98baf47999e8d11b28cf3b08d350d5a35c9b92ac66217eeb17a58a6ed70bb73a169b9d85192424e24a9a36854e45f8bf2f6362f4cfa9956a9166a10e347d66991468d9329cac63a137251233d47c479473709ba3e45c6d2f4e435e17254793742d46b124a9b8d38fa6586d9)))))
(br 156
(br 100
(k 8 13 0x50a1c9b30c1a30739d4c3aea227ca750b8c59d4918b4f838eb2be86ab191556fab29499a8af26ec32a8c3348e304cd9e0ea48afa1aae3b812a67192d5d55626cab274e3071304d1aad4f121377b1c6bab16e2152a1aa249276cb3125e8b91330ce34e93f45d0738c45e8695df5564bd1748e6f6d162307222bccf5092f4fccf9884ae5ea1be8a1312aaacb3114253c9b98aaea615e89a85314e85493b3122ea171d6479a5e1e66dabca727e3e3cd7e142f3142852662eb9)
(br 88
(k 8 12 0x146d726cc32b2136c38da3c89a3aab050a87b18e943c0961286b353247371366191326cc36c9532ad37ab94f26525518b354cab4de66c127697a2e2af174bd3b3093b928a9a3cc10c18d95633d4b4b51e618e8e726ec3953b5b0c5a52db58e74bf0ea72871726ea9cceca0c34794660d4c30d1e60d842ac9d8bc96b3312468b867cbd3b48d17b6a6248d1760531b291b1233995ecf8eb442f53b6b97e4cc47d32c38e95347c5797f5925e9da4cacd1d237982752691d9491d65358b93b1438bd942a2d78fa27353631d09dd8a4a4cd65b6b9)
(k 8 14 0x54cab98aa499176a99563a932a10af549422bd32738751de699369961b442368f15244d1aab739336d8ab26d86c1069499321d5b6145a12a2b0a2e8fa6586b902d8eb0226461606c25d49edc450d61b5a8f659891751d2f1e765049a8e71289331d1b6a389336d47b2cc4474a22af1d4cd4424d4748e3aa15c8b8e053113ea7c74a1b64a989b55a6e71d5c3ea621334f8ea8c8eccd82bd17a508a10519891d48c43c5d42bd0bd50a657244c53c1d431ce619f49993328cfa9297d22e97d851e2ae6ca668f1cea671af46ca6639cc336d56187574cd1e719729960d641d45e945590db38a644c97b510d335cf348d175ea857236c8b9aebd226e730c44dce5e986d913253af239e9e44d2b47d86a31b66197271aa655ccc264c336d722e52b3bd5671d5d8335)))
(br 164
(k 8 13 0x30c4c861a149e93dc0a652239cc360c7426661b04ea30d1a23ec34ccd4919234eee2186c150e6a23d53216b9ac861a64c18eac433cc3428c35c94f30d822b46195ab903aa9d4f738691568da3586c19a8e72b273d4c6dae2accec6dcd48d9831d58cc491aca39c65b0c49a8ecf8eb447399e53e62a193313360cd60e4ed3571892b3c8ea762666b075582645a264ca4ed3598a4418a9acc5ce83a6c8fb0c4d89da8c9154a6aa1b363646c83b33650c3608cd4ccd66e41d1b0a39da172521448a653a27685ab32511d5fa0e851e64763e83a6572c9)
(br 168
(k 8 12 0x50cf31e6b7dd52526a3cddec111ea99562048d9a97a11e3ccc1a9a6ea71e74f49562a913e51ca73a8a7565655e96558858a9c79af44288597982c38e8a730d3525e92af492ac5b6b926e3cd1629f2f3cc38f12bab2cc1539531e72f32cc16182f665ab2bf26de75392b240ef97a6586265ce23c598c3a98a91bc9351d235591e9967898cbccf48c48d9a44953711731d5889893173cbd0b0af678a9978244ba7f2a471838c4aeaab54d9641ccb14f3f9532f5e5331d25e65c8d92d1)
(br 172
(br 152
(k 8 13 0x1b11437515250cd455848a3e5e50d4638c8f2ae4abd19e9f8a730d25978cb496de25e92dbd3a2772511765d0c29d972f7192f0a95f936f30af8bae7431ce8ba5e32c5fcbef665573a1c94929e645d9789a9b24333751028e97b610812457e85798ccdd45ed84850db53986a323a5ea3e5e1e647c5c97b264ab91995c953c4899dec7359496d3c364a62e91487ae6a5e56c22f63990fb2a9e2290fcad845394b43ec253d95576eb2f478a722c5855d53d4e585872f50d465844da8677d4c53e5e8f276a392ac45e8f336d5217a793648e89b8b9356ddbd1e45c9ab9cef24a8b9b36126a8ea2e6ddbd5645cbd36dc61e697afc628e330ee6aac5c5cd4b9ab9c9aa8e2c5e6efa98c31266d87d61cd572c1)
(k 7 12 0x2aa9913325112c8dc414655c95863cc2dac643cbd7a172f39ad843cd23aaa7a104892e63a256a1d84a1db4204996197b3d9ab043065ea191748e7a4bd23aa92564961247554f53205cec7228526438f225c9323eb063a30487abf619aa44d8aea6091d4959244d1d4c846d84c12666aa11824c8c1287619a89925616cb399d84b0b067a54c619ae8f22e85ae64ab1))
(br 100
(k 8 14 0x1e64a45d47badc4aa9532a7559f93b54e96a3e240e73cd4e4a42a3a54f122a6cb26ec1b6a349da8e53cd197aca8e897c95754758a31671d555b0d1aacfc97d2ca58e329cd19fd4d47c4897b2cc1b6aa4799b613f79b9ea6a391b8e8c4d4c54de68da1487af6c118ab6b128eb2e2e9b1821a32f15379997170c153a2e68db71236cf314e68cbecb4314665ada29eca2f2a332c5199649ba9171e68b3894b38cab54c73cdd8335)
(br 154
(k 7 11 0xc345d2f50c4795a690ea5eb04739e65e8ab608c52e2c14887399e41a355a23542182c32ae8d94f29e5ee708db0d1f1709197a86cf58b641c4915e9612b51a43ca30bd53e257960853a368f304a7a8d62a90d23a96154d3e1d5563cc1a6832bd5b175e8a33045861e5fbccb086d56983176187991b47946609d47991e5195abd28697ac5b6b9)
(k 8 12 0x284a9956a9047b3cab54b44618f322e99b6c49aad52c10bf4f8abda54b499330eaa76d8f33047561ae42ea69b491b28f2fb88d89c4ad287d125f61b29791895e6ca29e3aa960842dd41c65e1c637691e652e5f612865a51736e5e51de7655caf49b8c534ea61a6ad3492f26c46db4d36c84cca7495e75324a53e3655d83171833b24b2f54817553712a69785d8dda432b698d95625e8dda5737514fca8a7bcca7c6c999a2a3548a32d6f35cd846a552c18e9734dc50e2e46d53539a243d37d491b6caa43be5e8d88dc5cf3a1da445e869794750c51ea76979ae6cab1))))))))
(br 142
(br 152
(br 92
(br 96
(k 7 13 0x2e255a2e93565471564f547539773512627d767115e4f54e31a2e4ad3d5593d4fb141f6b2a08d240aa448a822a49b348c526d0226aa19c45195647c8b4cd254fb14eadb09fb88c5ac29327eb2a084f7328da4c872ac9f3484fb14713a8a713ec514e4da3ebb40bcc408639a89ac5d36c3)
(br 121
(k 8 15 0x9ccf493314d91866de3c3649342a4a9c8c4d453931e6dd5c337917e47861917574f8bb4b9c44f54e5893b4bd76872b6b28e74bea239e7a2e6bb8fd8c4793e29d5b879deb31490b3a0a929cd5e3e43c1a359ceb649cac4bb26a36ed71fa89895d4aba15399e94b2e2b4d3cd296745f1f591417793f5799e64a7853d3c2ea9ebdd5e7a53eca2fd17adc6c8b976b28879448116b87ac4bba8873d5d2f1870f45e7a21eb48abbbe8379126589767199d841a3518fa7e56447d4ebf45ed22aeef47d3fa0a9753)
(k 8 15 0x35cb7c5d2f17aef14e38ca75e9921aec5618d73244da862eca7a8b9c5390f4db0e4a8515147c4f94f336d8d317f3526d8626cacd444db64a7aa2a1ccdce2acbf314a72f453b6c3d9b62fe962c5565db0e5e22e179a2a72ec739734b62ec517e295ce5eb66368f06c97693294ea9d9562fce75e99229e9e936a7276d76d8db39c649b6a729e5f9b6b514e64b446490e2fce248dde2c35143e6a62b0e5e35c4d8a79e95b5db9e36286a8943999515db9c3891f9a98a4db0ca19335469eb09c64db6e4a2ac752947797e73af4388872f4ab7798a4db0c5894a73a5e8fb6c8fb2672a3)))
(br 100
(k 8 14 0x26c122bf10ebd4f9355293653b2c4f89aa1c976797e10e8d1fc9b53a8c4b89b53b0430533538e73bc739df515d8c1588cb6286797f2f09792a14a7a8e29e5ecb22e97b05c76112f47d462864dc5ca7659823bc65cfc32d4f2f45ce614ec128c8bb2d0353102508e34892f133589b317608a9a8e244bf2569ecf29e5f95f2f18b176592f2aea392ecf51aac9f8e730ce318a3d90acfb78a329e9fb8c4299651b66f21b262b9c3169ecf18317ad897a7e306d6bca9cc31de55ca767d3ecb1b)
(br 104
(k 8 11 0x53d2f3bcada7b1b054d653958d84ac9595593952d4c12cb7d64a551d562de8f46c2a5573349855a3d1b53b9c5189728f431fc52a8e91a344a94a5894d46a8d56494ab38c5455639b2cf3a989348c25d46a58d84aaa496a827f3bc53999a6a728d34628ade7d07b1d4a55a87f5f87f59a4428d1a8747b3c58891a44a56ca9248ca59c892a5e8fb78b15e48f4e6c21a692982304f35911e39b64929834918252ce6a634e36c3)
(br 96
(k 8 15 0x59a7c93364a70c643a2e53d2fb494daca92db11a4db0ca1a9e2a67a4daf427c97629265d8a77397a4cde629cb12d296aec79b14f2234e71ce97af46d9865e9e458ce51f611b627a4db5d7a6186ba764397a45d1f79aa48b9af594094d21c6d8db9e936bd136c347d4c3c8691e6b29c8bfa489cabc4da9d7ae318616a6cd955b18aa194154cf5ce26cd94e4a98b8a914958952db27af35fc6c6185397735102c51b28d126a9738934947d29c9294f3f14f2f5f8314d35928662b653928e99aa62eab)
(br 88
(k 8 14 0x11733cef14f2f0cf4bd4e4f57e25f511773327a792731bb0897d64a51251a6d247d5258525aca0456d7f1ba993f4bc99c5c671ed56f3139a9854c3ec209193d1f6192367dbc8b969a78974d49fd45435f8d73bd174dd4ca9a723cd8421d9ee39294f24abf0bbb99255fdbc9e8eea797eab0915e99ee3147b48a7da54b43d529cd865e54ca0d0c30d236bd5c628cfa1d3c3ccc35f854aa7352959f3f17e53cbca0a46ef8da3c11e55aa64aa18e32ae7254ce33cc6dd0d1b0a9366868de5471a36a1ad461c94f23ccc335d1f43d2646c8dd348d90fb993671c9467ce69230c30f2aa708767986b52c271c965ea3)
(k 8 16 0x5e922c317ecf19ea1a8c1874b2eee62ed7f2f126469e62447b21c931a48d11e1ed26b511aa167847d3d413cc73ad479aed4a1367b2e2a094f4f73226cca852ceab90e53a8c37a6a4994a8f5e8a726c5194ec5136b511a4da95871b12f4794751b8c29c9b39a362969f24d1b4bd1e47d4629ea332c9ea9f1b27a4d57e5069e8f678bb7981e53e53af4b5122a51465394b1b18a5a94a7361d4c7988523ca325f6f0c3529271b7388f32ca7b0e2e17a8baa57e12548aa4a108d6588d9dd1e51a959eab))))))
(br 160
(br 100
(br 88
(k 6 8 0x28eab2e45c8cf559ec719727114233ce2122cf3dc6c95a8650d398f86d99e6f29e0ea3166a1a3ec1)
(k 8 15 0xc5c1c38d6650c9438e4a51ce32e542c5d24525c65cc7c71a4a66961e494b33525c4ab22ace32e693431428f8ab1979962549a191f50e960a7a1c6cc16692547c83a4a41d0f672db4b24a60b37426111b2b6cf14f4783a92146cf3be861470b56e4a2e63e51419a6daeb6f678bf336b6a3c6c286d247d22b912a4c9a24e54248b8c7229d1b32c57c9492a3e41ccb496ce870852664acd30de4514ab678cb41c48e4a83d654b4382f281549432938953522cb236559432aca1c6d02850b22ac59a4b057e33d1f2daa1c1d46d90cba18b92ad391574d2dea1acf7583854e3f4d0cb67956a9973430c12bea633d565cc1f223bcbf1b23459e730bf6591f51d1453966e315e77871a44c13457e12285678a183aac1ce61aed0ab9928a33050720eab287532e6db51))
(br 96
(br 143
(k 6 10 0x36c164d16c93227a7154969162a9524d9398db47d4c2bd7ae30bf4993e1a454a05b655d2512e7149d86b9)
(k 8 17 0x14e4d9844394675029769479674f26dae53ac435d5f27d0e5196214661d3d671274d69e4db5cbfb7b645a447a6dae345ce53d3526db25dd6c5f966e317e17685ae5ce59e4f51050aceb7af5c663d631b2d72bf67ad8e72cf912cf6da88a8aecb139cb3af68f0726a4d95214f5b2fdce39cbf38e4e83907136549ce83a4e8fc58b50b97395675264acaf54226ca90b923d4ea8952e7153070bd5397ebaaa22ff0327b3857d4785a6a54ae454aac57855bccc32f54e5fc9d665344c88154d84352a95654985957a6d4cb789926d272a69e5fc6c4fa6a939526d92761ae5af3d0bd53892ac2b927eab46dce2f60e46cb96b97f2b161478cd2fd9517f5f45c4ee7a9f265728d8a88b92a5599eb9d5627aab09f2be7a6697eb97994b28d7a0af5d879e6572accf42b2815cd45b658c710e640a36d71b727059586b29cc5d6343))
(br 104
(k 8 13 0x2669eaeca89179ea66a70b92e88f976fa408bf91859c9539acac45897259a649e8975d8bb839335f853cf62e17659ae63e930b15d95611e9fc9d1f53c2c2cc9192753399c62eca3478a94e561166993e92311a3aafc3aad491926a3acd222d4a4afc24dd4c49c4a594341ca2b2d520eb99a4d3428d66991628fa873952834a548728b072662a64e4cd53514e21ccfe991532ae86a357b3ca196a598a1a8c47946b52569eacc5191ebf6c851d0e660ea52afc47accaf6785c9665d16699172579667b0af4c8bf40a8c0ba52d44755c95e59a3d4ee7029d023ac943ad35225296b27a95b2c516a228b516e7322ad536cc949ea571b4c94f4ac95b2c14ed9234b128a99b392759c96b20ea46d341d52252924659892351ea9a3699a483acf52b47d1b24e24ea78f8e7a8c95721625cc7e72c3)
(br 92
(k 8 13 0x559871b50c529424927a4f63e27ae706abd83816cb373a16a3a19430bb3d8ddd443a7a93a2e8fa0e47c9f3d8739865ecf4618917397a4da1c3aac4619cebf47847d3c6326c7f35d0713654a6b3f1871f51c946b9ce47de6838d741eb247c739ae83a3e87a585591b43b9c8d91b43af447e4a8db0e7a39cab30d7e49449bccbd2ac92a36c351a1471ab6a8a8e2c4e30f336d7671d6c4d4d35b5b635cdb58d1d518382c5775b1b6e32eb5192879afc38d7aa32a2db266a388f46ca36d93379ac686162bf14771a8abd05494a61286f2a88a129562db1973b8a3a78a35fb0e3f39)
(br 164
(k 6 12 0x5994acf30c9ea8c618c3a68c34cac467d2cbf0b167925618b15d97e39cc328c61d2cb12fe368f1ce52cb128d9e5faac32cbb7988508f2956a58a654d678d74f51f61d4ce3)
(br 80
(k 4 4 0x4f45aa1c67956a324a798872959eb1)
(br 200
(k 7 12 0x52c8da0e8711b4291ebf0513e9b124d0241d2521522a32daa88bb2fcbcab2c392a9a57d59635452f3510bb4d48811174a1a3f3903a33cb34d46ac438ebeb3adac49590a31ed8655296afa8b89928c35b589a6887102a33ead46788faccb3ad50e2d4b39e87d20432a454619e1d235625648dac699aa33d28c33c3aa8ac6f217a8dd14ab38c5a90a1d28a7188555d44829908f5e88f678a3a19439c996a5)
(k 8 13 0x636d35b61477cf49cdb4b396652cb128cbfa1aac2b37dad8bd2c4eca648fdd539c2d144ca16e31225183ea8d6a1d461a056228ca5216a1ac70a272a3146a5146b529e9ca9ab1b6881244bea9a2f502b12d451a0ea59e871a8c839c6b11695d57a28d4a49563855b45997e2fd5671cf782590e64795647ea6718ab3cc3cd32c32f67a32d590875e91b61cf45a94a6598641c935ea8c28a71957255eafd0232c83d648fa0eb3ab2a308dacd9e2958641c8728d7b3d051c957abf4889ebcd432871b1e6186811869126a159595aec6be9d51e51c94c182ca049149d3471a365494b3906d5e88f4fd9e49d174f51f61a656379))))))))
(br 156
(br 92
(br 100
(k 6 10 0x852645da66629c450e8e99a3e46c9928ef247ca341ecad12d2aba3651ac4684c21a4712158a1b4a558a845393292a6641eae1b70739cbf1b661c7d4751)
(br 97
(k 8 14 0x2642ec9b99a7ea315151d634917e14af346c4592e991334fddea3588b30ce8bb156d1665f9c46b9de5fac6c21deb8ac36726653a9e5fde4b36893f1672f13f4beae99a645f9aea3a89833d06bac67a27e93ac4d1306b69989fafca5b5ea3252a22a24da4e6628c9f0e351628a55d89fb5c2ad4647bbcbf58c4ca78a34cd57a88a33cc99588ef68982312a3264ab86dd5ea37109951b44c1146b1cc95752cafb36194a54997eb10932fd47511ded1be893a6a62ac68b1f)
(br 94
(k 7 12 0x1174f27a994946bccc25c4994e2e49479c5c79c7d274592522446db6a39d54e14f073ccc22c697d1c32a4d2312691ec424ed6aca6a91dc532b10a2b893d4c8515c49930851b8d3d4cca794e97a365189358d2f4cd1d636114628d3222d25146993889993daba64c226a4991fa3a469958d443c8993f829e8f0747d1629d5247ca74b8ef39d46a1)
(k 8 14 0x15115153a1c55959af9338ba4c60a7c4f94713f33609426926aa38a329cbb438a324a51e656114f1b49892b0489a853e752a2a509355835cf5134bd663049329497b1547538b324ca799a64546c2ad86cd455b0b1a8ab62fe66efa78d91519795156eceefa4899afc24ddeb1a189fd6d331ce5fd464a26453932b10a755cd32edac4fd622c40eb45512ed644f97f2320e2cdde2ee2e5786b23c5ad0d7e9317e25ea7286bf69a967a57cd32fc589a6578d1598b12a36b5fdf4929464c8c14f8a358e642957668963458fbcc47d435aa4a9988fd5c79ad47e3ccd68d88921427ee2289c447971144e275b096955cb54cc5d15e51892b153e75608499564fb14719b4439ce5793e13ebb34d4e750c23a8d79ea95421ad7351d250f64594ea3a8c5cd4e5664b572e6a3ccea247c8b89fa9d171fdcc6b11e51d1c53c6d62db))))
(br 104
(k 8 15 0x24c9eab71b2b24c93d52d4c5893223d1b52d14494efa88ef2fe7a99aacbe92650cb3ac8ab2a495151559668d12e4a94275264fa2c4b30a3898cb1529928e7aab2b656e868995b9ec6c9eb324f6ae53d4c55d5257d239399955ca7a1d154a1ac59d141eea614ea949cefa2a3c59b8d0e2969dd0c7f0fe32ca31eea61f483946a52c68a731463daad5ecf1665fa666794e19e53aaec22acc12fca78d8a3a7a4f66653a968ae71334c949779339294f2f2c5899b0cf42354660c4c4c962a8a6725558a4bbc58c945e67a92a26ab24a779cea61a69924e7992726cef478ef51ac469a3e89a968a4f636c30a35d9660a7a7ea367a6673a98cb286a3a28ab8fe7b1c653a66cb2a244a64285253f8afa1a8d5651c5daf258d6e36c9)
(br 96
(k 7 12 0xc5365331b65e9873d1331d5b6618acae2bb29d7a24adb30d6239d3221ccb226c3266dba9a3ca3873cfc8f2feb635c871e69b30e7b1b14d24d5e4d90e22e972fca794292a86a764851a1c9aa4e4da9c8fa4e1673597abd7ae322e2af5116b47a788ba0e73d1c61d45338985f9cf514ce4a1cf511cf474ce861ccaf08f2850ea6967272c659d0c509329b1ce5eaa67aab)
(k 8 15 0x29ea9146b51469914f4cf22264bd9e8b1aaf7dbcd145f5236796b799875338c5d96621d1e79945738e733d56a114a28c8da9451a1d1e5591346c38d14ab398d7226730ea29d32e32ac2c89b35ce31b2f265c92a4ca5e84a3a47912f37138d157a167452ade6264a51323ba8f1f09b47c4c26d1e49d814c8bf3ac9586b119e14258cf6fa2f458b3cc31a649533678b17991361a3c5f99eaba98a39c4b171d4461a0e2248d658c54cce34c8a3a66ab42839d14adc6c4f94659b8ce2037aed2e47d3e5394f29e0e4c946e30e3bc94344e8e53ca7adc6c146e3bc8a7c1c51d0e8e50e66ab508971ccab24a538c33dc6c8faf292a8d6227f253bc5ad3228d4e265b1276d91de8fdee9e264a39995f92b8ca7a0e4ce86286892a4999290732c993089928d2524a53c1d4258aaea2c9))))
(br 164
(br 100
(k 8 14 0x32e3c9a32719e6cc1c97bbc75986678ca1b28f9965e0e7a8a44b11cc95a3f2f1a239d0d4613225f5192a569112fa8b4467a567365d14544b13064a32c8b16725a783da854324aa332c43b054e24aa332da214b928d197acc53b0532e32d6545a215e993045397ecb9585f94f2b1a2efa18ef0ef2fcb4b4b6b2ecd1a8cbcb79c612266b3c65d156f38ea33f19a978634fcbbbeabf2792897a56a1dbc1eca750a86e32cea19626043eb4442a959e2c2d1494a75dd445389521d8953561265a2a7d1e0eab17e4fd9e738e3a18a7b3c4cb9c60afe56344a11424956268de471d9c539a3438396719a979ec8525e9977c6cb0a4a23e5d2c2d14943bec292c6cf634561058d44ba544ca195222c4c53c94325518912850a08728e0e52d613464a8d8a727e5ee318ae711f97b0d32b9)
(br 104
(br 97
(k 7 12 0x42d328d8e624ea72fd73670792e6c21e4d9a6885b2d3260a3c3c9615c90b4cacc93a7659c7d29a8f97bbc9798246d8b3e91b2e5672b1ceab98b26ccb14b48d565c9aece0976b097590ea6091a589bd2324d1e1d4b121679136992e56725182978d349c73a9899a29254bd731f)
(k 8 14 0x1073bd0f257655e4778ef24d775b0b32fd622c4935dd4417f6f47aa624ca55cc7c7797e49c97a3f7d43d4b53cf42edde2ac93a3eb1196a553c2c244a51d5724f56621c931d48d5f892ad49eae4584ab9eace164bd2b42c499563a8af2cd3246d2f52cf425e99295728dd1d4ee71239387b1a4249d56a32c659466b50d1f24e3fa3d7e1fc2a67a24e54cf64b592372324c8dd1d661666591fa99cc59b8c24db2359dea3a3d0e2ace30b124a3c97a971b1c61972f4788f50cb38d84bd1ea1ad4a2a36a1a3e47afc9389122548eac0a5a18d47a5ab111ebf248a19675f48d2dccd342a56699529532e31b15244aac9904caad1b95d84fa1964cc9c32d25a2aa428d3d58ca1aa74d55843a64a37187b399fd5ecf))
(k 8 14 0x1965da3c428eab92ac49572e729647956cf11a528549749eab34d28a8d9a66598a21f3d4ad1f61a670262461a146598a61a6430c5b4db88236cf39d66126a728d8634ccb30d56992344bd86a5c8a444951230d4a548799863e9743ac957234ccb314a995647b0d3230ca92e430d721ceb93ac9467986851a66598a514ab10e8f61a6522133911333d50d4429de6244870eab9312b89331b12f4c91a8f73899133254aca9c7d86c11726088b5d8bb3061620f4f28a8d91e6b91b43a648d893a9f59479ae23d0e6044c8ea8f39c94a99478d9574d678529334d21e5f8d72fcf243cd74c85cb5cbf3ac9459cac23ea6a29255cc7d86b1)))
(br 168
(br 104
(br 100
(k 7 12 0xe6cf2ad3b2ce5991a548cf2be56a18cf8fcbc408a1a248115285a44ca0c4811cce346c945d8bb71871ceea64ed7250ceb38c3fa8c50dc6679ed570719e8f83f9c653aae0e29eab29ce347c559139119e999c761978e31c7b90c42a68aa9a3e859c62a772650e671a364a990438e6af2fca724a8f92fa1e2448e4a6ba291f41ea649c7f38ca742d56cb)
(br 103
(k 8 13 0x2263e90e1c52761892a86c09c55e990d94395eb1123579664694327acb5287b4ed623655930ca1ac454ab2afa99cca7a869e8b3bea8e918c32bc9348e4a53452ab2a3d0ca792691c954614f4f4fd4727a6b256a197d48e7b896585b0b15493250eb34d24e9dde60eab2fa2cd4a4993349c59e2579a38a512b388fe992acbcac5122345895e59a641fd5e58a26b2e30fa438cb2cd4a46887588b11bc468faa524d476c86caf3710a55fe24b1448a1e257520ea1d3430c6f1ec754890f25ac925156c310eb32c5328f)
(k 8 13 0xb3126bb2fc5d94e2a57e77aac27ab1bc8ab5493361053afcb352858ef28936492d65624cd14295524c93d29725acd4c41d268f93d47d4e23e932c57e27aa1aac50d1e8fa4d7629d66b90bb778b12ad4f0b27a23ec255a8a4f54f32ef228c92a3d0f23e9e8b192a9db229e9ecbcc1113b7a8b4d2de21eb1a298b59ea725ac95328e96c9d0f24e515538fabc4fe4a97bbd3217f3d4ac5fc7c4f61ec11672ce7a95a3f2f17352d4e5fc9572c314b358fe499434953db7afa4f49edbd1e072496b2910a3aca2450d2555a04599d4a55c893986992948da297d2e5452c21ae8a30da55e4b35ca4e6614ab923d450b992ccca7d1c264811d4a55c95650d334bd1f3d53824ca5a1a4ab927e47850d27255caac9eace16e7)))
(br 92
(k 7 13 0xb110e58c7c29d0a29f12216eb3d14f2b17673c1c0e2ba90b3d4ad1f61895a3e9ee24439677510e39d2250a154e10abacf51f99cbc3cd4e4592f3ce67431337388b55893c7c18d272ecf586c11123e8e20a2acb0c53b9d2239c439e6c317e93aad0213649d3ec32ac5bd262048a61b9cea043a9d0248a1473a8c9a8d740926246b28f5e8839b45d0d7619d56325)
(br 85
(k 7 13 0x23d0b32447a9e5389964cbcf350c4f57d53c9c8992f516562844ccbcc19e8a7a184bd4340d656b14335176932b29a9276f1334592b9c7384da04913050a1cc9130d4630d1e22695a86c965afca7a5653d3329e7a29b3d6589722ca70652150647a64a9a6a91962c3122589ce4a29e99e457929c8b2946494a589ce86cf)
(br 162
(k 8 13 0x1431758fa26c3286838cf658872c5e74f286659e733312ba873d9d75c784565ed641c40963a9286b222654ece41ce7ace7458e54649621c57b75b48912c4ac97e58a04a79ce4660cbfdd48fdecbae3d3f2d2acd9cd4aeab4d4ebf25091acd3214e9912250b2d921327114e812457a132652f5620e29910e91a44b125689e8c1976995a2795618e723c994bd4332cf3999774bc5fb2d4341c43962f3a7e44a18c938e7e9a8bf2c64e50ccb998a32fcb156d1f53e46163955d4a7bcc5fb2d07b4883e7589bede42c722186b1c699918673e3430efbd94c9910c34c9c491284adae65aebf8d0c3dcb337dc4858b3cc331eb5a46bd296eb3d)
(k 7 13 0x11f2d65ade68398327127619ce6794b798e755d83350c33cccf92a0f3f51c67a16a3d0c3d9d65dcbc35e4a60a1614ecb648d332de6224bf1ae5fc951323e5f8cb6bcf58634d0b3ccc9179538549639744e4a99b3c8f8d79eb0ce635cd342cf317e2fe3e266d79e8bf89b0c618a5d64a5cd49392a66cf47d4ca395f5348797a7624ea394f2f5ea16e3)))))
(br 96
(k 6 11 0x13f27d6f5f5172fb272fc89afa39cbd1a250c9450c4d07b7a3c858875eb8c97a0e89a7aa1d4c8b8c64f53e4393549d0b55859cf5e644d3d4ad86b9)
(br 88
(k 7 12 0x3cc266a3a1dd4958a3a196321e0e30c759876321cb397a6450d5650e8a4bdc74d17249d17a2aa65160e3443446f4bccb45186ab38d3241cd7518ef2fa71c9c858d74dccca99c7432df2f0e39389b42e662e686978742459e8592726d0b6195499b5268aa4bc97250cd51f25)
(br 80
(k 5 9 0x8f2e473aac21d5612b42a94755c8992aea6f3156cf12555aa6a2945d0b02c9)
(k 8 14 0x514a1945928a2c954d9ea2450c95bcd3250d4b92a9b9113d4caea50d459296f38e9b791e6287b1429912253256d43ba8895e69b712562e68611f2f19f43c4851d0ca1adb2f4aeea25eb34c8ab33ca2b9c7388f28d560ea8f61ae46192759a644caa64a4f54312541d1f6f514e3a6b44a1a2695a0e6c4a1b1671a0e16f67cbd1e51b471214e8ba1661966d111365a0f7912753d2b798a3a1a0e31471accd8904d197e453251450d23a2de462a244f4b926753516ce2fc3aae51ea18438f68f38c6908f38cba36a647559b44a7877a4eb313264a9e8a718a728ea64cd4b1a481324598ef328cb5a4da992f557919297d4948f17d43e7a898d350e4b5317ae31025eae42e763714285fb4433cbf9e8e79585fcf6deab32268a5683d1492af24499285b8e9a91)))))))))
(br 160
(br 100
(k 8 13 0x4d54349caf2468bb344c5ce26cc391a0e4d5278b898b9d07187171de9ac8ef2d91550cd3ea62aadbc58de62e2869aa77796db8c6d962334ab07f66accc377865c5d3e27c9d2c4a336c51acdce10659b359e166609624dc9c4c98251b3451a5e4fae45565e4fa4e162ab515dec353c2c9f8d98b8a94dce7bd8d91d6b1ab3694e66a45ebe45e8639ccf85d6c5c89ccd4ef50eee2bcc31626353acd286b9a7896aa4ef988b136c669630b9386695e5ce345f8cd1cde43d8af189429d1d693986d91a29f8f651ac68b1f29e5796755442a7e979f4b35f9b22bcef5899e4bc9f186ef0b9a7ab2a2a4ee714f66b3e161b7770db3cd734f2166dc9c5896f62d7b9785eafccf42ece204a12c5b7458f87d245591b72724eacabc50962719278fae60f51)
(br 96
(k 8 14 0x38d2f13d6bac49a92750cdbaab35b794349e7a52cacda53950eb65645d96323a8b9c11f4f66aa72ec9323f2f33456d1f9aac62e09b6c93d5d93958cd42bd7658d4646c31462b2a7408a329e4fa9d324bc871f4915e8a34ed1729eaca7666b9c53c9d5624f1f0ea5dbbca594b1775943b5c47d0e51a5c5c8978d651ae5025e88117255a6e8dcd4934ca9d86584a95a549334a4b0cc0b2a4899a45ca761d8c409273b322b3aa24c9525d535a4c9c939861264d977534ddaf5958c2c14d5497b3d2be9aa875b1524697b515d846a7c5e91abb08d4f93693858972fcaf71893a6caf30c9b95e61936550af54a92cd2b7311699ea16a8d6562db)
(br 104
(k 8 15 0xb312f3be16ab049aad3d5c95e21ca348d66e7117539176ca3e564933be16c309348d8648d5ecf1ce97a161870b378b930d45be861c5d0b498c329cef172e704da6f67285434c91f1741eb23bccd26cb92be46b127a26ccd588a29d648c9c9b1365194e4e88f58b0db219aab13a4f52f5384b52266cf55651b0d322ac5594f858a7c2d4ee71512fca773ac447e161d64e48ea2c35c93d38c9b57d431862c5ce26ebeb0c75274b15399f0b41d231ad656ce50a8751aca045458624ea8b0d9e0b3acb0cef13254a9e168d)
(br 92
(k 8 12 0x51b9c23ca348b0c51a7a498539369327dce46cf322f0b558479e73513e6bc2c4fc9c9b61a0446dce1ce8fd2ca34be1658ce724eb1a3c2fd1f810935652240da440926acd162e20e56946bf27e46bd17b1ce362ed1b47de62b48f47c47b5e1611f8f4d485a869aa4c5a54547d662e2fc9f91ac45e55b7391f1c5861b6611d4185276d9871f38d025bd5b38c6c8eb1f5e824d598ba46d91b6e30f369a4f1f58cc473986184e322e919431f5e8f32a2bd30ce34c9231775b38d5114579a468bc7d6339)
(br 108
(k 8 16 0x9f126bb39c4097eab22e126b385af4439462ecbf408bf3a85d97e817385459f2345c698aca3d770b5881bcbea045dd653524d5269c5c23d622b563a5c2c49c8d7ad713d4bd322d454942bb1cebf408accf471ac2a2aa32f5e98154545564e72b3170814d702a88ada29a65f9515157a9128a39d17379815466a23d02284b3aca1d632717649d3b8d91b798e72a29a9e6bd918b152ca32eccb85a6c4e8850a3a2aaa91003c10aaab4a348cd45f99e79aa57a17a48d9e91246d726d6331059a453a1f45593651a457a23cab29c91a6c5f8ee3234f4ae169a89f93ad4538a74da750223f0b136a590b48eb28722e9197952702accf49a93685a8c19f0bb088bc2d2734f2247e932f4c8a71ec53a8c5466a22f351bcea0d298cd4934e8a7a3f9129e5929d028f0934d51e4d91f53a6562c3)
(k 5 7 0x47cad9c68fd24b4d6411f17718cf1ae57aeeb61b68f13a9baa6f328e3ea9))))))
(br 156
(k 8 14 0x8bae491a668fa8491b0423e62c8d737127651462ae6461635c95318a69d5e622e68b232673b28a0bb455c82be5da2ae67a71c5ee2b111f8ba462a28fc8d175c92338c91c7e8a4ed2322e9da46b911f8ba762ef1f91d17122f28fc5c514e3bca673bbeb24688b92bd622645cac460857b0ccf6886d1d53729cc15e93736c9313a54942d90c3479e6d1305633d8b8cf36c799b7331cf5b9d8b15ecb9b0eb3bbd5f1426097a35cc318ab958cf435ebe3acab54dde67d44a99677395f9bd6e47593622c4a154702ac82a29d508a358d65920db71a3e38ea3812a671d658258447d3ec12848f94e4e9435109f50aa2f317199971adaa2e70e7b889f29d82c32a64f9e630586990ea6286c9c6c2a8942bd1615c6b699aa2604a7dc5518f933545ce4ed599191f8bac48fa666296250933b0850c1d1fa8b257335)
(br 152
(br 172
(k 8 13 0x13ac333cc118679ae438d728125e39cdb898c118379364659836f122799755bd69659835b8b95712fb7aacb91223daaf530efba8c52eea33791b2456e2e9189bc8d0a48d46275516884dd76719535160a34ad95b4ccea5d6f248ea26090f33cf30c123edeadc5c146739b957236c83e95228ca23cc4dc8c55c5d22d94cce35caf46da5e2eccf28654b64679b6e38b853d37629de54ccc99a1e96aeb5b1a243d7254d46464bd171569bc8de64d52f44c33cefb78d7a98ef2bcd79bc8d4636c43ef2b79b25d6b717151a99512af759bc8d82b1)
(br 166
(br 100
(k 8 16 0x11b5bce30f29d365911c6684c5b7e2471a3639edf7114bada67610be97ac61c6c4af6c549d43488719028d18a77a869d13aa11c642902205423bd434e8c444d8aa1a47624bc65c5c9bc8d523bd43608b5a75616ce3452d0a244c1284ea33ce3bc8a9a6ef344cdb52ca3628f328cc158cb460d0a28c4eb3428d1a4e95733591429276249c38f5ab59cfc9117d69cf795252213661b149398a77c7d333c88f9c779266b1608e35843cad69d6cd744cd5b799461b32f48d974526ea2a3e36ce79aa5e2ae2ee6ebf1ce9b0e7c4b464751)
(k 7 12 0x2fc4d8f348cfe8797ec547d3318647db6c10cf688cf12691bccada6648ea2db24628db656de78911f798cf47e2e5cc6d9e660afe477958aa4739822b71b25b535bce358d2430d7ea588bafd4b4bc56ee4b3a97a10adaeaa3d158491d157a22ed71437393548d9e9126c9189310742c5a9299b0d62d9))
(br 100
(k 8 15 0x19e8fc8d2f10a48d2f5196138c89962bca923c952b4d4f4a77b1447e2e9da5e4cd5b91dec8bd0c2a71f13a669b6a5d6cb0a6ea9d45e623e7536438eb68fac491d458209d5fa9f1f5bc6da975b1b650d495fa977914e799b62ae47516585f95e67c8d1326eb79c70f1e66dc7d47350cb97a4651454a4e9aae618b555a69e68d4e3e32c51cd4b7cbc51cedc650ca1bcccb2aa52eeab4cd42d34579d4d3b2ea3168b23ad8679ce85226a314e799b6cb0e7519973525e196f38fd4c39e8a60ccbb792f3bce7a9c8ea389)
(k 8 14 0x13b4bc9da5e45d3b2aea9a8b23bc9e41d6469da5e0dba9c8cf3491174bc48c8d8a36d2369a86b902051ecf36e2e9da5e5e46791467a928d91aa49d8f248d5260869c8d72bd19e488f333d3a33cab508a315651a44ae9a1baaaaad2a57a18a5dd6d510bb29dcebd1798f979316b6a8b6c6cb0d8211e51c7c51d6c51d4423ca3d0af2314bbadaa2e70a3629765fbcc47d3a60922c318aa8862d6d517983a98b1f545868109ba88f348d176c94e1474f14ead8f91771af5725855d2b76923e5a6b636646c3152b4a924dd27bc94f54d498f94b22f69ad8935a54913aa9a8b6cababab09a529795b4a925245ed2ef22fcc128c8f182c52ae5eaeeb621e8f2b4ca9135e956d9526a2e715a45d2f4794623ca31225093aada4891a3ca354b3d6335))))
(br 164
(br 100
(k 8 12 0x1731f186beab3334b48fd0c8d9574d2b293ade5c6a22fb272aab7d64b3d3e0e38c9d18ab98fcbc559ce2452e4f92f0a797df4979b658d664e25e1229daca9d8649d1f0a3a7b9c8f9ce971329f5cc2c6cab67196f8d85c976e724ea733e173b05593b9118b6148828d3acd2e54247d0b39cd96090720ea7a76a32fab0b05622dea99567d0b14e95691334b1a4e3ce9eb9a8cd4171236a2af0ef2763e6ca1c51b9d57a284bd35439ce83a748390e732aea68d8a7ac6a2d444da1662dc5594d57323)
(k 8 12 0x297810a5a5ec34e98291055d2cbf4bdce6188f27de6b914260d644bd221ceb331435e1687b0ca1306b23cccf123c0aa246d2360b0e6a990916b8d75c93b49dce12f93a459e604a5a5e73a46912e586246d71ce679e691cecd28ea4e96b4d493ca923c0b0e9a2164d8f343c9c3048f85b5c859e6b91ae42d2f3ce1e91b0eb2b11ce4f5e633e460e393accc1166b78ef55b0c939ceb985861b3c85a46e709d61a369a4bd0b172b197da2c8c91cec236c33499b4d107799ce1372711ec31ceb985885ae5452af5391d6562d1))
(br 168
(br 104
(k 7 15 0x19f2f29f0b1532321673873d16462a51a2d254b3491d15634d0af3f9de93877b0d9e54de654c59cb34dc8f61c3cef05f24d72e716f61b3e1630ce733e4610e61b3c679cf0b19f234692717283d4c1332b55dce49cc32bd9f2f1ce4dd86938a711e49b9d730b1862fd7233d5f2358d6459d431731fa9989534b891fa6d14b921e738af67d665e1ceb912739d7359859592b2b929aacd1646c9)
(k 8 13 0x14b97a7ea1a445d55f2f65e91d14648ea588b4bac6b9d74b17a58cf4584ab54dcf131ce859235590b48ce79b8d73ad13a9ea48598675885d856f54f0635ceba5e552233c5195ae73cc30e969ea269110b608c13a96255c08e742cf321691af424c9f28c8f73a16799d42b62691a16b15ccd435d6239c85bac75ac6c3246d7488e73acd7246c3c08c8ac4bf1cf674be8b4d0c39b972a6aa683853edea9a1f357385cc3cd0ad283a1ee70874c8fa93986cf978b91d4608a361a6461b2461972b185851cdd0f33c4d98ae721e7797eeb26ea2b5c39d7a58ae64759))
(br 88
(k 7 14 0x1e49389a3d3b28a9b99e4d8cf939865192721ea5b0cb9479534dd3b21ec31065993747c9d830b127b79079e8c31873d18733679272e6172f09b21e4e43d8623d0743d72f311e2850e23c8711e9189893a169aa3d8617e5da3d7241cc11373f9528f6bc5c73953147376b8a36197323)
(br 100
(k 6 11 0x2a73350c89d1445d862278b59d55cc83eb0eea45d0ba28f345d0b1e68ba179922e89d15236110e9da4e89a8450e2e85a46c1)
(k 8 14 0x45c1364dd3b4be4ed1598a72cd8a29ac15ab9c6296a59a7614ec52d4b393bcc8ba4e25f27598a15ab3c5394642c53c9c9b21623f0268d14554d793a164d981629047d40897c2c3162ea727a23e5e4bd1789aaca34890b60b0c23c998b9e6918e726e4c956af8999392f54c5ec20d34f977549571728a5c95723246286ab8be442643e89aa92ae2f614891748d82bd155b79c6113aadbce34485397b6f17b3738ef253c799ce85a3c6ba8d722e4cf39c6bc5c549730bb0822f4b48d3bbcdbc6297a4488ba46c339ef33721652d3d21de651ae4548e73cd72628b31e6b9314ea3cccf13753957174c9175ed852210e2aa87448a7bcac2e714e5588f3296a45d3212e6bc5ceac321e91a2ebd6085db9cab33c5599e752654335)))))))))))))⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem bundle1 :
    ClosedState 0 238 (0x800044000000000000000000000000000, 0x17fd108000000000000000000000000000) ∧
    ClosedState 0 238 (0x44000000000000000000000000000, 0x1ffd108000000000000000000000000000) :=
  ⟨(br 119
(br 136
(br 157
(k 8 14 0x2bc4093aeb19e4de965892d49eb2bb44c2ad7755e4a0a74fa834b13ea0d665a33d67286b10a72656359939132c496a474b9c92f2f45794eb133c58e5e506b32d156678b725eab75a5b4bc1b8c2965e55ece574972eeb22dcab4bd3521ab0a2658537528bb22d372da585a926a99d6ab12eb71a25a94ebb9fc2cb0a1a566c6157132feae356e358d579c8ae98a67aaca1aee4e12eb7364b131455a1abb9f8b1564c587d6c2eeb224ab1bae962ecaf1770d274ab9c8bb2ad619fa1f4719e4396289ab22334b5648eac54e3651917e4b523a5a27795a850d57271e73fb594b564b14be9e5647198e55aa7272b33915663aa73f52e8249c18ec996a474b19ebf286b6a9f5944c718a1556c2a9cbebb51)
(br 147
(k 8 13 0x22c43a5d5657b04c513e52aec2b6a98873f94112b534baadc63cd4e12aa8bcc2875156d572f5d84395eab62b242755e26ca55d93e34d1312257d0cb78c5aca86f312b578c930551455d669d4d561164dabcbf1a63f88745aae461d429da687264488d343aae5eb12a691923b78a748c91841a1ea6ab1572f71814ea7d4e9221d12ab2b24ccbe2a13f5314e4c96b2f1325ac8eb6bd15625455c4cfa14ed322d0e14ed356c31cd74b4aca08fabb1768b15a44d2f4caad4a29695ab6d314b56d1e56d4ee31622c5c64655b69a2c21499919358989995aad2223cb3a972d0479328b5897a5dd6491afc5d9f536cf)
(br 137
(k 8 18 0x2de9d2ac2bcbbb78c7a7cd463969064aacc768a9e5adbe6b430b798f35a792b2de95d6d5718b4fa685dad447d84c7056a64b5638d36798a5daae872d2b6a8ae21c663db6f23c8b7afa5691e4e9c663a2479b487d2949711eaf31d92176c91c65daf48bac5d6344b53ae5613a5598f35a18bb2ca22d3ee317e5d9c62f51f610c513ee32f850aec4cb172e56aac9192355848d56992d59ec796d2c6499e53c57a657a26caf58867932ae91d5adbd1e324bd16aa7b14a7a2e3268e97aec9792b48d5e34ca7d2d0e53d36b133d560b171abcbf1d6a5aaeaba98bd2accf6395517643899579376d14faa899d489bb69a49aaaa1d499de864aeeda7d29aaeaab594ece45f83fb04398ab9232d4ad2f4c96ac70c185aecc5559473449953d9242cbb3157a1395aa4aa7932ab25697a4a9d23d633f)
(br 167
(k 7 12 0x55c25d6e5dcfc6297a8798e58d76e30accb50f9b8bb9fbcc4fd57558f352923430ab26d8f230a360890a5e3c92ac131d6e0854eaec4ea5e3c9512752ab712f2e92d4e52aab64896a8caca5a60d5ba5a732f5e8ab4e53f22a8bcd4555572f58bac9faa612a43c54b15593a1574316ea9cdc55a6e87d1dc6254a326ab17589ba87210ab62cb646af)
(br 142
(k 8 15 0x2ec2bc7d22ede3252b4dd2e142c914258d24509f450a2d77410afb78ab2bce61427d2bd7625f5b4bb44364c94ac4499335a196fa3a5ea7149348c72ed125254d3cad45bd35a18d39bc3c525a251c9ad0d2f539374bd325253551c69cde831507325d4a4a959508b3a8d5915ed14c85197f43157474bd4e11e30855d0d4d39dbc68942bb26e975a8c72ac5197e4c993430afb7ac72315747a0cb421caf588559f4872bd2a21c7d2bd4228c434aba3a86b3ac45895ed14c8d14bc57d0d4e51c47aa65598f23142579d7435a869ac75b1562eb63719855d6a747246565a671cdc5d8ab758990c958aacbd57d0e83391a62ec42d7642d6f6f4794321628e56546878b18ab2a2aa88c985df4b590bad98b9598b3acafa1dbd56146ab4bcb7638c550c62cac1a3751a35951c2e6e2c450d62eb42c57bcea73f)
(k 8 15 0x28c952d49792ac712d25e4d285464fd0ec114a4944aa658e2757e25f5315b978469f4a12568ea1b8ca184aa3c79a5a7f0b1c650d3f858e350e8ea72c620546a1aed82b712f50d6e4bd43558469324fd3ab72bdb22145fa74aba383a8954cadca08ba4aaae164bd4715652d2fae9f51714aa595f2ae5e5fd04274d23ec9576c915952e5a9ca6a50ca1cb42653f4b2b7399792f6388728cb6ab32f5592d5342cd64509e48aa645865a8940af455a8ea5a7229e7e1c62aeb743157474fcb3a96478b68d2ab2468715296adc5e6a54c8ba76564e471a74a5d845ad4c4894126539b6899acaae5eb1))))))
(br 140
(br 71
(k 8 15 0x45cf333ce705d1569526713226b985913a38ab49ccd44c73ae65e2674b4e4accf45d8975595f13176cd26659e7ab98b8af91b245a96e639722bcab648932bce7059a8b452120491aca9421d6e55857b24b292657ade2e22e799ceb9ac8b919ea515e8da28c933e4f4122e1ac876493f39c932be2633ce7668ab45d131cecd192799ceb9ac965274b93068b3524a4cac2585020fb35609715953548891304b9ac843b04911ce91a2eaf294a0ae68a4bc5059f2393af4aba7e29c85a64a92e4649724c9c6c24945497229ccf4c9844c9c6a221c95172a3a08a92e49917653b2502254d912a979476519a87a4e9f9d4265394a8815199a39e5f51688c942c63b64cf19285a9d231d)
(br 134
(k 6 11 0xa8aa4a8ae4992caa50a7d8452ec37124ea7d965aae965475211329130692484c19cb24b0a3a5c88124592245335914a8e95e5c897d8539548cf31d322ac57a34993258341)
(br 62
(br 188
(k 8 15 0xbd29452d048599ea0a6a2053a50430893750e6348c293974712154a46b442fd023a91a6ca444eee22ac818e8baa0491ac85ec9433d1d5291b7511b39a0aa43a91a2ace71d45ba36825953526b892054122f595eb045794a8ea4e75981302912b37130551899654d452a26759acbfa58e329ccf4389ab05512459ac916e578af15c7346cc7274e22f431e263c8b4492752210eb731cbd40855c2c2bde71517a739e68ba9d8299)
(br 179
(k 7 13 0x2ecc1132c726a24e3a46849174712154a30532f31235795650576e70a563933578a0b1c24d2e3fb8d5627c234929ca4a7b214a0aa27130576c925aa292d57565648b91d47197765275159a89345d3b1774f1174694b45a0899ae4af33545ac90b27ee32ee3ab7115488b92b28122a91b89455653b2bd2760892983451d56545682bd122474a52b3276886397713474cdb891d49e8224ea2cf)
(k 8 15 0x5254528a8ed94baa2a4e6ca4e8af4ccd44cd64b7939b28bba3b244c959b88491749968a044c8d94549ad96e24744ccd4c968a44688a4c2d4764c84aeaca2cb4b5e8738ea39cc3a145468b43659a85ee847563493d96b2c116e6789fc2cb29e667cbd231a292a9f1d6492f48c2bde691d6467c75323249919231e1667b444be3a612054b511764ec856098e23aab1028ea4c8d0ce3d8922e4ba3890aa5182997985c89f8593b8ba3abb13b4752352b1c858c15daac999338ba46af648954bccd27649d64919598eb24a58c1506671712a5f8afac8a52be96f35b851a96aca449da9e8e902475237114589a5ea5923acb0497a96456b3415e84bdb28a93a49adc8aabc456ae9faac609459093ba0aedce12664ab25163a52a4ed129634673711458e94a93d041de76295b249d459f8b)))
(br 179
(k 8 15 0x2ec4cb1cc11a63055e5f854a9576f315629576e71320ecbe26452b44e25692a4192346cbb7391d295e62ee2eb70a56895239c934cb3c7990b2ed722649aa74ca2e4e24945dc5c6f2651245c6f2652a10aab2dcaf22ebb41b2412683225324ecab378bf2256abd1ce304bb798609333528b41133591524cc756e29449d4ad12a499678bb2bc8bbac8bb344899aac91b9e8a5de53d2c268a766a46eca265333465b3b15696a7e87c7592102a52bc872fc46cc738899408b5489829b18e21d02488875149160a257a6b19160522a887523467a94c12666a18e5ba6431d32a5ac8bf20468a4467d463a49d1d2bc7399ea5a082670260a445295a5fd057a0de8bafc2153a832a28913237a559259)
(k 8 14 0x324679935b2826489930485b68e7324cfad9dc4cd268a8e75d9273359ebf13a5283093b171bd92609411771d54857b34a352d329b17a102bd549824cc3890b171bd922bcc14ca24266b2a08992a63a3445b9566f26592951221d48d19ea530460a666a0912e952a51224098299ac88d2648119e91132ac903518e8c8982915e85297452afc57a8c5f9275e99e87a088313c2ad5e7594abf174cd14e87648d12642454a103514e5a21ccab205524cc7468a3a1ce91b0533591755291a4e9822d4c12bd333516e17663ced9e73d045493263899488a329c93a3aa92650242ce748d82bd156579762ecac8d22a9229b2bca8a82488c7389a2a59d91775868ce46894f3f8e8713049166b24d779)))))
(br 144
(br 100
(br 167
(k 6 12 0x9f24d0b22ea6abf1d39ccf17667a9cc71234d9d6af0938b89b21e3a09b27a829731d726695eb712e578ab379514e5493e93d0c550b22b0d56e22351d48ce74be9a3ad1ba0a14579ce85a46c1)
(br 147
(k 4 7 0x9994e2be6a2be82f30cfa4cbc15ea4aae8323)
(k 8 15 0x5d9415b9d4b9a4aa0dc55f0b1a0aac50937968a11432d12e935b95624c4eccd5f17057d1d0b4bec642c9bd4471d1eb213e52cb4a155caf8b855ee239d234bd171be9b63139b8a6a55d49a6db49689bab923a495f599990b45c97a2ee326a8ba6d4ecd28224ca12be2e4e54d29c536da536c733668b0cb44cec29ccd448da28b94399d36b2b90b6cb49ea5b575d93913f4b50cab2fd2e51c5893f3d578aca9a9ad2d574fc55d760f64d9268f2ad5f479285d9e652d47544f7351564b6ce50a874d688b8c5c8bd644291f4d51c73cd667132364b92d5d8a1aec5f95697ab943578b0a92a6e345d8bb3d8af47a244b95eb12de4b97357d77516884e6b69ec6c4bc2d2b538af142bb1762452e5d2cec085d4b8ab17577750ab4b93f4ad774d1d64d9561f5768528e2474dadce6831d)))
(br 82
(k 8 14 0x1a4a6a8224ecf34d2410aa32d4c767a6685a2428a814dd762929ba9e5d5615368abb7388baec11f4549e9aa0ad59e15156e874517328d23a2d043468b592ea42ace20ca7a191f1d5bb642c34549e9a0b268d1527a088d2054d8e96123c9d4dc45d5e49964a695a69ac89b2668ba0ca71575d9dc5fa26e724cf2226e724caf44847a1a8dd351d50692b10738bb67d1527a68ad53ceb49e82282a8dd463d34858e8af31c8f1ec4badc85ab42c475a695a6909256966b223c7b18e5791e3d9248bab4854494546d3723645a4ecf19ed331cf2334e742c42a8a29d9a2ae4ecfa4a845591d52493266a129aac9a6bb2ae42a92bf7994153d4556499a3668a9cab1439ea66bf7384388b344c73ac2c52516b129c39eb29aa756eb9)
(br 70
(k 7 12 0xb7344739e65594e5791729d6ea113a568cf3cc46caf26d76e723ab75088768d3444d571ceaf6087399e890bb305ce5bd647996f3950cd43651714950c74af5b89149d9f410a325ca7292771129c8f3a4a859a28485d2489b9d36475490cf2ddb2a4a84e74392249d2522ca70a3ce68b412469ab9ca29ce5bc5d5eb1)
(br 88
(k 8 14 0x29c5259b254cd231732f19a898aaabd57a2a4697dc44991e6690e26c872456a344b5459274bd3953c7434cbf5788f22ca1942a74cd72292d143868a2d25286a4aaf3366d34868abdd45dd349fa87398e8871829b24432ae64e122af17357a2d0449893ab8cd509432848f2b29d2aca3d155e3ac75a4c5c936a113375abd6f1708b11eeb26d1d5b84b93eb926d763ac4bb14518b926d76d94985192eb713524a99dcd9abb2ad422e42859a25d36bbab8a0adcd11415c936bb306930b13645d335d91b539334ad2353ca3a4695d155e26c4ce9a9ad6468a2e4ae83452474f5c8b92fc52d164ba3651aae26e714628c34a7229d1381508a32b244a72a11deae13a8dd36924e450a251329250c7448e9250c9d364752723a93b64e711b8ea4f494395752522cf)
(br 154
(k 7 10 0x2444395e4e5594e959489d42bd57498752048727a99a7dce24c62c2c3a902e75587d13a3e9d4969ce815bae442cf355846d57130bb55ae5ce2aeae27c7989cd2d4f73aac2e65a57adceac116e4e455c4caf1565bae5273a91d335272e502a1)
(k 8 14 0x2dc498a314e4daecbf5b8f342d3e67ad43e84f9f4872bcea34815e6b44d65394a852559448f2751a522d10bb2bca716a8b94e564ea2bcd229d02f3498a329c930d34926e5fd5caf0abd0d76e74f94922b5739cac8d262c2d5625c850e63090a4ba727d14e8b8f23e9d43c8fa6922e815bae47393e21c9b67956312395c49cd656e2acb7348e72ac45d7610f176298eb740a841f56a1f495689220751a5e6932ae93a7c4890aab2721a49c9d50ab75c85b9cf3916eb90e29ca9a6950875a4ed91d693a845f8bf4f8f3558a69d4ab21c6c942f30634b91f175b8a7a145d97f75176c173ae50341))))))
(br 134
(k 7 11 0x17371584535258e8b72bd32a124449e9a4dc8b29e8a49e4ab119f511622edce49d9e3351d0cd9790ea1127928f32de9e4ed4f99ac49da9e38eb2b29252663a9116591b0593492ae638a999891b1c5dccd4a4fe3a4cd5e46d3f4cd7216eb92769927657a34b11332be76c960d045094d4688badccf4c8e7588ab2dc991265b9ceb15c941608e31c76f2f2ae8f3a7a835b13b5dd1cb6a4e5799a5cccd9339)
(br 138
(k 8 12 0x51d2f45c7595e93a64489431d2a63ad0b21d1e5cac4a796e7399e588b139c54b3e3b5110ba9a8e264a12c63a29e73cd45b9627399f1d68d2453e3ab08c8a34995654223d6233c4cadcb116e44d9f3568853ea653d56f345d822c413649ac44ba862ebd1421a66a5e8abd445190ea13053253cacccd62f35cce4264bd5b976302acadcb18b95e17e58ce537122549624ccf63a21d1d4be4e53c678bf5b9631d49da238d276089f264938bf9c88785aac43a5e17f1d3ce72bd1465650e79a2e2fe3ab7092569a2474f39cac57341)
(br 142
(br 156
(k 8 15 0x27aa92644f6f2b50875b92669aaf4f17e1644151d0411e874bd6e504a0e45594692f4ca84a998f510a750d7a1968a9b89b8d8bd33d1eb12ca336b62aea25b47b0b56388d1d5765f9f4876782fe365d9e68b9f4872bd6e236a333ca773b44a884badcaf629415884badcb129dc62b6e350d1346c4fa3663ced764ed1b12e6395eeb2ed26545412c47d28258a3c8990e58a8536264a92f2b2b443d94ea112a5493253a4aa7d444397f4109747ac556c91766294e28caf49c9ad5d3e342611513e94559504509a42856aab8a1519d52648c51a4d62314b129d32504a0942691264f95675265ce15e5067ef345d6e0e36113253ac438cb14ca2e53a84b7ab648e8f415e89727ca724cab26c8d9419daed92b9)
(br 160
(k 8 14 0x2eadc871812a495aeeea9ea8c6796ebf11e30b025d952b1099534a92ed465357f2d1371432b5656751979177252cf4d58846ef25caa56f25cbb5fd143ccb3ab2b7236e751892aecb928ebd588b75fcfc48c9f5e95967c9cba97e4a96225ca921c95584b397f4d969672eab3aa4b95668a2a4bb2de4b9525dbcc53b9e7e33e4ed108329cd61751e2e6866290e136d918aa1cf45bd6d7e4a9231774f58859d76bf5665a156bf1568717623d56b127a95938bf2542e97352722a7ac67ec9)
(k 8 13 0x8f50d3708b94ea114ad1a6a8e342c8a869f2d31261d6b3449bde6ea32291344a12c64a23453a4a812c4d1a6d1454ad62dce76894e1a3374b69f3f1762c57a6499f2709358849a24a95d85658e5daacb72bf3f859ce0e2a6aed0f49c859773f648b7b1cbb51450c9d9e4f53b0c9718bb2dd7263cb44495248849aecb739d022f3753229ee254d5290b33d63451765ba167392529d4f64cfc5d99267c9db351099494a321eb29783a91653967a7d349908f4395f2558823d7a58c948519e63a65222ece733ca1244b1a88b738c71d6c58d443eaec51a8ee70bb0b74c90f675665a2569ba8cb19fc2cab98e5d8bba28bb2c456cfabf8da4ecf688c8a45515acc88b1a8b12163432d767b09322ee9ad1097a843da368f50dc6859565854d5da9c50962878e393a7ea8c943352f2c5423e90b1571bb3d3d9349)))
(k 8 12 0x39c75d8473b22b0a44c11d649d614892f5090b48d82c927622eb7758e75792f93a642ee8a9d850d155e605454be4eb11272bd6249e6a0a1aca6457a4eb16c89b39d82285334fc9e8aba5bac79a46cd246af05da3cab79c9d93490e7226b2565493a8e753439eb2d14c873b34af0af49eb2d95889f9f54d22675a4f59127acb44a7a4f4964d44608c11426898299ac8993066a2b29ab34af08babd3b49eb2d93056244cc128e9da462c7124cd475466acd1e673a463cd23998b19e8af1cebb3ae8e48ce7a8d65933913252d7a28c87296a2af4ab609a21320e68760ade2e25b592ecab2970b648b7176689830b216c90a6a28535c4ab6492360a6e7621cd1162c94be4e2c499276e7068aae8e9ec5c8b88f2ade691b255f41)))))))
(br 115
(br 136
(br 137
(k 8 14 0x51d4325ca31479a9352aca39babc2c55e15e8fb096f29b5755855946af9bcb417ea998a58a3c33edeab08ba6d5b2aede9d157375796308fa98af4ea6ed92da32ac5462753712ec513a9bac6af3915955946256ab4b85ad4547579d618aaf2fd610a357cdc316f2ac8c54caae5a314bf33d3714734ab69d19e58aad539cd2c5a96211749abca309357d851e1395752651abc51916bf32c22d9628c935797f6f08f5f8a32ba9357d853a2725c65aa6a8e6e2db4d28f352da2bac1284fa529222143d92273b4a24608cf24c9d48c6453d6f3997dae943316975917113b5da891918c7f3165a544c59287f235433169a99157b2abaa689d26a62d36de284b118b4d9bce55733)
(br 87
(k 8 13 0xc12c44ea643d9176313258d651d093a588f45895335374f17e243432a72f25e4bea2b12c2a9c54a1a322c66a45c8bb08b722c35ab693a9ccd1e1334852f3596243b244d93341afd3aeb1624bcb14551e21497c553a4349d23de654c58a3c99cdc99a9e9d91a8c22d624e42d1cd4214f99a46739b84ccfaeb24297d3ca7ab2a10c2b14eaec51d628a8a898b3f18b4351de61766b9d76d142589e66b99f5754775d64798c12c5774f9989935c509624c9536bd64a1c7656ab)
(br 142
(k 8 13 0x5d92e51d0d2f2826ca8ea89d74b14129d6e5f89728d6a324a6a85773f0eb36eb650696a1ce4142790c550a244b56e5aa65036117e5b94e798b785a46284a76d94b868b5b0a3c50c324b54f94e52b644fb049ca857632cb1a86bb9f86da87631b7570cf3669e92d2c5a96e5da2a6ccfd473727ea399e8a88aaa32123244e2c2867353e436f18b5be7e9788995a1c51a8737608a52b259176459a4459468928739508a51498ab04b54887326d2f3ac8b25c8aa8d32ab)
(br 107
(k 7 11 0xb1244a0a9f2d2b7392573f27e26b5b42c2dd272b27f43216659773340d84a189322cbf999436d84599f3385a1a2c4db42ec28f10f1626d9973f19651ccd0228d0f1d665cfc65947333993943c859473347d4c998ad23ca31473358899885cce9244a734f0a399a2e3e917595093f08b858a3a6ccd32ab)
(br 82
(k 7 10 0xcb344bf1335fac28f27e9aa5e2fe664ac5fccd2fb0a746588d545475fc345a96e658b8a9b335fd4cab0a7276668f93329d92147332ac9bab5224dcad2ad4227e4ea3e53adc85a66ab4c899aec5b52b99adc85a9d62cd)
(br 102
(br 167
(k 7 12 0x9b18adb1199aa5e9c93933c81546662433f26b431965dccc99ce6de9d0a15d8cf29cbb58897d2d3f5bc344cd2f344c95b943434a15d9354b5334bd636127228e7e22ca732e67531235d8859968b13ebb9984f91f9f2049a96f73177472b547371394b5e6418cf5193fa992d4e6860fccf2c21f2c2beaa7875bc4f8b12dca727ce6519773f04197d1647d5e66ab)
(br 172
(k 8 12 0x204852348f2165398b5325a526cb372ca53855ccd3ad109d53616a194d6282caacad4095d45525534694e4a213a24ce45d964559766946a841e4a23488c9448a98a69ca84590351526ca1a69a42c465564393ea72e8c1314bf46a44399362ad1513785a9d825945399f512a715081a8a868ca169d569512a27f2a2a714d60ca74ae664ce169d14e4e875ccd2f47c556e196559cc99cfc8b25d8a9908f409151b5422dc654e90b31522106a32dc8f46859a4899c2d43266c513ab734899c949bcb54d3c90d45499d454d0ab99c9426cba56cb5323445b6caa6cce72b1)
(k 8 13 0x54d4353499aa616f3347b24585539aa5a4cd5323e9a790ab5865a52d3f19333a889d2ac8fa6a64a9a86a8c6465666293332868fb7a1a51d43b09354cea77711f56d519f9612ad53a3855ac32d4d52ba19539ce0496a72304b15d8c9146a8a9a9914e68ce48f99f49a589bc5521146a1a472d2de86a6f39ab8ad29e1e1a264962524a4b049925eb155df4679023999f205d614eeb478a69cd576f149546ca55d515965a67d77a6cdc5371628ccbbb92f5bdd75319223d43a4a336199db4a69439caa252448d4690a67391b68fb78bb2da9c939a8a92b18689fa972d4cd2b4bec2267515254da9827d973322c99aec99a8e6f63)))
(k 8 16 0x1592d4b116265adc2dd62bf18253845ccc348fac95b9432872f4cd7e86a3c5467e35aceaa921a193325ed7943554863b906da2c499aeccb266bf3493332cb526650aec649b2bf3e8cb2ecbfac92150c5364292cfc2ed9258923352b6a18bbb1cbc6594e5d93f22d4d5fccede24292cfc5f9772b86a744b56221aa1db45b8a24c9f4911625d97f594e8b516250aec5a87922562bf408c92dcb5266bf47d844d4b52863e9194d47f3991ec15389b1f43e9cc8f07d255024cd1ec15b853d1c2b4b54eccd961f499a444ccfa4cd23772578108f60d71536676d10eb8d657f5311a4be86524699a96a5d8a5c2ca1d449092158cccacadea9d1d824bca9a87471128c8894e6daacccd7eab)))))))
(br 140
(br 160
(br 87
(k 6 14 0xb3aa77121d174793ac914f1d27aa52645394750ede486c64e521ab84eb24995653b51666f326656d3b51c8c58676868a59b9b260895276875487547572bb)
(br 82
(k 7 11 0x12e518855dae428eae75975584ad2eab0aa438ac256ae577451d6ab8d9276b92869daa577391b22ae7a20c3e932a36b8b92fca9dd4dba28bf36d3d9dc6c689322f4bb47d47bc88324ca34e85b95b1f29cbba88a34bd0b4ed1b6ccfc2ad7e156bf5657214655ae42167aa9146996b851ce53d9d8bb0abbaab2a313a2ad7268afe8b33)
(br 142
(k 6 8 0x1524cbacabac6a31b2305525c8a93497abb0a92ed7e6d8a92654739156b98db499831b75b4ed4628a5cceec73f)
(br 92
(k 7 14 0x53c5dabad714628cdb2fd7614e8525ca31e651d5c42aee422fd3d156d7157454ee362bad91b7511b6c59f8a728c4ed46b71769f146ab99a04429764b8bf4e93e519394fe9e4cd3fac9399db242aca78da7e43a5e9e90b47d3d2733351a6429d4646d2ebd)
(k 8 16 0x2fc47d3d53843a7aa7398a72b4c2428c55453dae8a324c9f5db049e9464f93d21497629222fd3ad907d2757e5d9962fcbb32c566fa2edd50a266bf21abb32ec228ac55453d6089156aa44e49cd75354f5522dcbb10a92afca34eb243e90a17ec93653a17ea326aa72ad22750d2a28fa53937559926090e518ab97a642eca34e89d2b5b236522193354e552494c921ca34c85fc6ca2a728dd5c176bf51cfe769b01267d43a8cad609350fa491c46596e5f974566fa4cf8a852669d9334fe5f61236a2b04349225449da2ab5521464fb04ea3045f90e979339eaa57a4fc872673d4bc60a8d32d7)))))
(br 94
(k 8 14 0x23a899f489a1c478a7a771555abca2b12428b99295a29c4bb1489455322e49994e45a4a852b4548b935d1db48f299b887d23a87608bb46d151ae5c94b331af3f2b2b2d16c28126a92a8a26422e27331379cd3c5cc96e21f4872bd82454bb23a1733345ecb390a599973350af264fa8e97325165b397f45b09c4a2ae264855c4caf608aca15392268da5d732114657851c4caf2e6ba28c9f2ac9b2be2a4ed4922a1c4ad1451262cd44498b5947552276a7d951d5650a1f437c95172652e91)
(br 154
(br 104
(k 7 12 0x3daae9329c3351e297427519627eab85857ccd2614b3343caf6791d294af53de414f75305392a75d22657dbe66879474ceaf6515e6489140c5492a722acaf3a957244c49243a8c3391475f95e715285fa95252668f9c51a0e292afd029d)
(br 84
(k 7 12 0x324a51575285baed1a4ccc52269d6482257927666a5324e3612b218b454feea45471b886bdc55a194a717e5da245f9845f977150922fce29d17e97b16c2810ab0bfab92f53b1461454c0cf5026495918457c551ac107d67926538cd2fcc2449715862a32464d858a91)
(k 8 16 0x4993e0e55611e4f926a72ad2275085a7b535394629d265b8612ed564f81cc6199a36ab898a325c9f6b95743d451573f8ea04225651d5155192e55cb2a8ebb2428da7f0b2273315999a9e89a7715558d721c91569474ccbb1569b91f1557a348ea7689853ced138d8912771b206a62dca722a53abd1e584c14851546d571473f9b9755b492d6499981294cd30d844da268117e57a453ac90fa4e8c52ca7d13b30a76c21f4e229d221936123e62a463a494a71c427e6637a4a53c8410ea7608e2684c5909f423c9b30a42790e246d4790a74ae981574c228cab6691f13f3339a44ea29c51d74489845392229d467310b5596e3254e972863ea4a28c9f9991f15b4353aed024cc27667611466ba04b09339cc854ab9)))
(br 172
(k 8 16 0x54cafcbd172a248b34b0aa69b99a245373b147130914e8f321d1747a1a2ee6eaf13324a96d1e4259522496a2b90c5759ae578b7a6ea9aac46a750d668c5a28cd5c8b923c559ac89157998ab9fb1499a4c2ae165c84accdd657a9c44caf5591f156094733c4b8736513f859454999f510af999379fa75a20b720a8a14ec50b545398c543bac9b0415147d9992f9fb5c304e64b8a742ae5020ca56d44c527485926678af8a98b9513343ce64b8c542a2b650d15847229c9333ea2545618a974678af53a2a4e98a8d48a6451e5a2a4b954445eae50d4ec11468795e913468a24cada8c759b76326f439fc74649722bcb72b466a245d215320a91f53242a7429c932766667d45a233c89275750fe4ea14d109d5ba645d94eb9408b990899a1e57b3c64932a727522a5)
(br 82
(k 7 11 0x102a8aecb715e4cd7e5156ed115e5ba641b32d515024b45fccec213b5fccea21473368ae44ee724e42e6e351ae93b6265a48589266a888590dc67a4bc99c4c99a5b4f2665d9391cd374355e5cceecac91724c85daa4992e471b088b29c29cc238a66a24e45ccb53f515a21772d17653d14a8cfd022bd231d)
(br 142
(k 7 12 0x9ea3c6dae45794f23ec22c260aecaf9b8bb5c854aeca3d5d572d1724c8cf1524c97261b08b91d699a88994dc8f29e53aad8255caf68ce4145520a2a94a90f2bd220e455d5cd90a2a92445f96ed14689134851a1e735bc9729e4f54ea90a760871305525caed026451359ca8cf533452e6b1862b2ca8aee7645d4f29db628b632c69314ea385855a9ca8a7b0b29e53b6e873f)
(k 8 13 0x1170af99a168bd4d2f22e97a8ecd0af2e67b13133a9865cce5e4e533a3d3cca972344c19caa249692544c19ececafaa64f62e585632a76d979174bc4ce8e91a176321699a476d6689eaa4b91729b89947abe264e55113329ceacacb448a7259e9325133a9a365ccf6762c2a4c34a8d744e5723e85dae6ce2bd1f252de9b8c547d733da7dc48ba5e4f6a658d6d6685ccf626585494e460cf6762a69dcfc609a33928f2da7e249c939b68af4e5493e857d45494889da8f2d4e44f69e89ccd7365)))))))
(br 144
(br 92
(br 94
(k 6 9 0x2bc911062bcf6244c36f047a9d464895f4b09b29d5e2c450a9d1f51ce44d9b228e168f94d5042be834f11f1d5654e850a714ef33d83dd0caf2dd3623c9294f47226a1cf5561d68d87d85a9d4697)
(br 82
(k 8 15 0x332dcd044f5771d085a1caba0ab2282a2c2c55d1c1ec6129d77518e853c75715067a184730af9574129ef2b6a7abb25e6b7509d3091b364e613a611b273c08a3a3671117278a33b93e7f2369b5d899dcd1b664c9136d91a359a58d9344d74bd345652b4fd358588ea04c9a88479426bc5e7a2d4d153e8e5344b5773599d84349ae5591d17741388bb1a2539d45dc5c872acfe3cc85aad6e29d174da148da5622e559fe86365474d9474f51f4cd6e282bb29d1f17655cce6b39)
(br 64
(k 8 15 0x2667125b6117da2a9e89c94b0887d2cbb4ce4b5911353e4abe8a7d1d3325b51acb243e838ac2bb2163faad6a36460ac33d8b8ba9749ea8f610d956686c121a39a154f1d2b26b8d70d471ba8a72d42d6de6695953d7733b094b54d5135c55c4c2ef334f0bba885daae6759928a58535da7c97117496165d8bb99aac2ad1b39a962869f5d8ab4ba9d833527a62aa25b46a0a15aaec975d4e21b655aef5112bbbb5c0b549aa6c5544ba28c8abed14859b74f2aea58629b5775992899a7e8da9c8594e55dbc28d565394347d3ebb176519564b54f4b15679a568da5d8221aa7a9c53a2e9b27a86a3aa121699aad0b41)
(br 88
(k 8 14 0xf354e8a689253469e4f45dc7e2e22eeb53c50923455395114f185175da97432daa7adcc599d349181d672b0cf4b0a734527a8fd362e29f4d237395388dd15139285d9d4cd3153d4b52599dc445c47a9d2e6c8531bcd124aa753e8e3454f10b4891325a888bdcd473645b98b254b6675909189ab25347521d25a7891a873d8b9a22dc3a90ea3538bb237711467545c51aae6735352dc8b6cd46ba9f3dba88598b451b74f2965dd664a27ab6e9c9f18b0d22e37b5c4e923452de5dd3e9a18aa1c7caf957474ce7341)
(k 8 14 0x7d2445358a4d96e4f473a106ccfe16a3aa359139628613050a48d0425e1627ca126d766925aa0a9213693b787f13ebb28e162e373366a209353c6e7a16ea8e84691762ad829cd068e75039d0a82ac8d219b134745d8b799a3e9e9b91ce844e4ca27347534f64ceda35d4fab9a45a5392a8bb42d1f546e64cd1f8d8d744d4fa3dc44f93a48a3a2edaea7d04eb350c559e7a316a28f844d265393e50ccd1f2668f935a8ed4aa2ec495775129f1f26a2ee9b33b98eb475138d92529cb729f1f1775128253cf52e33a3fb14b726743544a0a66a7dc444e6af327266a265c69e750691fd71ba971b0a735f14e68923a7943176c599d368ec9)))))
(br 104
(k 8 14 0xbf2bd1353c5e479326c223655e248aa8ec122b61a4a8a2dd792decf454a7d1e722ac8f524d96e5a1326a31d216a388da89922fcb7529555d4aaa5aa2d852528f3958d640b166a9759558589d689ccd0bb689fc2d1f2267599b47af88ea8a66a26bf2d4af266a3aae8622666e24a2b644497e578d92256359326a22c48ea9ea2a94af5bd340febf529511074358a9ea2850b64cf2865bd1cac993514563b41115b6867d1ec2a69133ad4fa888d29453eeaaae84692c48e9e6f22bd1d44d4f6488d2c4cd0d24699258c4ed22bc53626a7ccd1f2a71515e1577952d1e722bc9fa970b0b9a76deb0aa7330b1ce91264d46b335)
(br 96
(br 160
(k 7 13 0x159364751b2a4ac4c914e508d956549324e76f2929b8a15668abb1428514955aa6a2d2c589433915555e362dad9565494e6a62c4bd56539a2b5c5b591285b24556d286b264a7257cb750e931d0eb47a8a0e6bb28e6e4ad56af)
(br 154
(k 8 14 0x2ad171ae89ad46695352dd6a72a6b0d3c57853bacd715f4f3e8eb53d224cc48bacd72beda23c53cdd9b790fa4892d2f49996ad7bb85ecceda24626216b529e3a2964fea70b47cbb08b75a26b134da439976a58bf5a6268e9e42bd174cdd689a3a54d37a7b245598a2248dbc9712ad622a7798a86691f610897595e4554b89aad5399933143250ab57d6246de6a35911355aa60b1758b1669593355eab99945a3a3f39)
(k 8 13 0x16d12e5da97452d26911751d9a4893dc4869244cdb4a24a29d6899e4a2ce499ada4cd177595e899534dd89a7b24554d744c526162be7aa3d16fa54d474bcd744ca1abee2bd13d4dd126c967a489727caf1129caae2e23cab18a8587d5b8bd2ae876b28717538526de732d242e934b10b29d126ca929727aa3ce56a273454dc85939a1aae9f1d113b0a922473329f47aa8ab217614de5a216a745e8a4cc95b5caf22ea3c4e4a103532c28f286a8cdd92143b5a9cb7c5cb0a6f4f8e95f2f28aadca3d0d7b59)))
(br 80
(br 87
(k 6 12 0x29f47544a09244cd1775a9e8988758853a2e99d348bd651a26c99aee6a9d137515762ed134d94673133649335b9e691a268f2b22674d5051da394a267399a96eab)
(br 137
(k 5 8 0x6d946b11364f92223d2e51af49aa9a9cad422ca34485ecceb2266c550e72ab)
(k 8 14 0x29e1a559a0842d66663eadc0834124b595b94e55b145bb2c9b962aca9a2ad37a0aec4553d4093d4954d1473955af4a6917ac8555641f5b22a725556b281a08aca04ab23d7a46c8f2ac4ce3655d344091e55cf54a2ec8914b392734f2de4cec2a9d666ad72c6a78a8c94a5aca9a5654f9a98a22c45a474f0e247c5c50d47330771b48d51a9d624954d13392a9b352949aa9a69524a6a6a52ce556cd26a92a9e8b959a0959409395e8b123440956bd7595916234a734d4d59a28ea8d654907b5d96ed928e2edb22f67b3952d1427d7655833d3f8da8a9baec4091ebd2ae2e5250d514a1a6b3731447a8a9baf4519454dc8f309153eadca4a72aba08a31b665d2c6dd0c5dc8e9e2eca4a7b4b3342f512a48f36127a2dede8add4b0aea35236479574d075399565d96e8516e9a9474f6873953871534868e647ce56b1d)))
(br 88
(br 137
(k 7 12 0x364565395597e592e22feb379155648f29cd848da244596af3133648f26c85d49539bc8a7a66c908b5f9e49ace6c2272bf2c84bc5c26d5f254ccb513e5595e4557e8b44a3c6797e4e58a27d7a15747a364eda539a68a55a47922b399a9c4324bd928a6a72892f56a17b3551e66a3)
(k 8 15 0xa71536297a5dc5c2ece64fa1a2e8e2ba8c936549a6a73410bb11f4e22cb729cab2ece62ed12297532ad3e1576d294b0d6673332c29c97a61e9a58434da5399a8915664a2d4496f2d92bea18952956f495644e94b39a08ab0a54e9c457a3e2e27c7320c4eaec9312247aaca399b5c2169d234a5aae531beb21a438a9a89495162869199c26c974489b9c9c4579568f8b88da3c75a365648985a8d4e192b4a73712c29ccd4a4935316734d11e5b92551d7351d6666cd28e979391be8258d538b8cd458cd2f54e2f450d764bb5ca1a7a9fb3616146c92ecbd2864fea6d7147b8ab254e6a54e9acd6d8cd08b5b94eeb2ac55a6ebb998af2b2a4b36474f2fa2966a25ea3d84b8af47595e54752b0d3453d75496f3416c862925a8a8e592ea92de4495b361ac959a48505b37909d6b94d6693552c7cb8cf44d6f2b0d1e7345))
(br 108
(k 8 13 0x4cd132e34f0814dcd744c3891a35cf224a9740d16fa44c9bd3cb0a7345b8af423cbca9f370e29cd157a22e8b53c8da9d8a0f29ea92a89745d68a9eaa27128e4494f2377951ceb395ac7453d5e2be2617942912c58e93723c51a057b5917a29ea2abd1a112a753c0ea9b8da8ab58ed34408bd4293a13a2caf2816b8a7a0462a149d10a40b5d3620442b1440979524fab58e8b52749557d045068a5e96a2d4516369baec1cd76a72bcfe29c8d9419baec5dad536474a6ab34519e5dabd1a2048f28a50e6e51636bb08123e82a788f99b5d6ea5)
(k 7 13 0xbb2bc9ab2a3e9237728ea8d644e93e5295f1713a204911075229a9d294b211f6f46d53c889d244a5a4d041f56e52835a3d5e585534fcccbb951ac90b539372fcaf8b8a727ca325eb0a6e8daec5353ab7146af99b349e9029b93e5295e2048f29b6b45d4e23d0d4de831d15e2be4a28c49946af99c4c267614dd764dd7a23ca3a66a4d4ca8d853713a99a1691b351d5b92344c9bbad5f4f)))))))
(br 134
(br 156
(k 7 10 0xacac4cd0b12ae56af28e29ccfa8c744aea232cc1a823da8e3e47d2d46e8ea517e8d8a15d869515624ac4dc6cbba68a12c4bbacb6449562508af36e9e1469b17651abc51a96761471b32cdb8eb24a6ae22954250e8250d626c84c94aa11774125e2ee82b1ad879956d1284539a2a7a4ab10db5397647d1b58d068e4952d2832b15996a3e95a64a093b968b195a94276a1a8ebb6dc76a2b9)
(k 8 13 0x24b374b496c2c4c96285cac55d2d51c8c8e88d5088b58aec96891ae68a2c6e252d4521653cfe3a163452768ecfe9a4b492a5685d1ccf09996a4ab1ac84956359125589334d13ba5a8a52d0b16a53aee7f1d6cd44b2925266b246c469333fa68918e8b90b0a9b1b4bd4e4c94b4fe4b3b2c22652548c7496d3d93490b757ad215eb1ac8a547457ac5521fca7274871471f17e97d1c52ea2b15c84891b1533f518a950d5fabcec2be5a9fd3c518c59fc759341))
(br 138
(br 104
(k 7 10 0x3ac3263aa92dc3a9922bccd58cd4b2992156a9146b78e834ac451c7458b34af9ad2457a9e89a762272f42d3b58857a8c75d4c57e04913366a1524a8ea408b74caae3b511625f9514d55e10f4b2fc950918da8e3b41)
(k 8 14 0x27aeb17f13296a7a8e4bec28f2669592b9ea4b531d64e8eb4742a4b766a3a4dcee363ac9989b8d93b3b53ea62666e1373b23c46e77532ca8ecddb34908f668af5653b29d2553cb6ab333589534dea25453529f814744e89723c9da9d65424dd53302acd84b6b02acac423eb2a16c9330a32bd1339d4c53e6a4ce2626b5728c9aaf3335794f8eaac53c994ce26476368f2268ecdd833905fdbd3a246364ce6e302acadcdb266bfa98afd4c54ca38da6e9b9d8a7dbcb7a9e8f54d375788da3d378e90b1ae4f63a5c53f526771b1d65dd63ca92223eb2a7d844cd8957dd657d4c28e3b376c88f2ee9dc6c1567f28d0e1c4a15849bd24fa5854948c745dabd8341))
(br 142
(br 160
(k 8 15 0x21cbf17f3d126b88a1a4a7ea314b75a162fca38da3c3cc2c942c8d2d59438afaf44950250aed461525ea04915fd145f89fd7d6d50d473717657842aec9326e96aca7a5f93b29b2d1e73f0ee9fc6d4623ebb247675645da36bf1e68d94e8f976a309aa86bbada8e628a5a8b6e72b91562deb92deab2aeb7a96add865a0dbb79fc51a3d5f2fe362e559147b09724c9845855259d724c95f2475b51eb2c50bf628bf5b8a1646bed95468a2a559544d91cc52d595d97e2ed466dae451c6c1e6c543aac62cde7e50d1f09bdb545628b96cd6c5c957470995c957519cb049688b8df6f28662afc8b895c7a56cf2575f12651cfe36272eb25a9cd844d9471b479431b6a34e53f9b8a315f2fd771b18aa8ce4c698a36ea33f5cb2450a8621d592fc5391f5f90e4dbc8b6abe85937a1a8db24fd393a8eb14a4cd1451ae467aaea2d1)
(br 156
(k 8 15 0x5ba645ba46b553c29e369b91ea1544ad9b22ee3e25d8a2e228aec1457661b08d90f6c197a53cf45dc7c8f8ea5297ba108de0c8d9ed6a46d4f9117761508a7871287121d6e2b511e30942a749499a8ae492932a78a19fd5730917264a71b675ac28da3c2df42b0ae492a9f375094f58492ae6a2c92366591b23c9eaad6a50cd91b36f47c2ecaba1cf62e29c4f9563a91a2ad32c5246b72369dd7c5cd464a5b4a755c55d734518b3723c16b6d55d8a53aae9ec11461524fa357e236a35b847a874753847956a30a352c6caf678264a551a97452e63ed1)
(k 8 12 0x12d14b5365a9fae468a5a50ca39fcdc92b22bcae21f48d509875ad2560979495222dd4368d149ea5e9689326c5bd76a794f2d14f29efab7cfd7225c675524be4c95897aba7f812e24954fb3a7f6f095dd5021948d5391692aee8a25ab0a3c49a1eb90a733e5aab16f29d573f14e678992948d6cd15a3512ceac8b929cb7a595928647a9e8e514b98f88da96bf2bd9e3ac42edeb929614653a658252d3d508bf48c6c1a249c4a4a1a2b72d4bd4c8624fa992f48d60d144fe9a4c96b53d83376c850a9c48a64d12c229e368f2165dae4bca9e68cdd9349)))
(br 160
(k 8 13 0x132c13245f99260b145e49d40a1628d825650b64adca5a722759268cd4408acb053264d44bba9eac9516c8bf28c4b946c99da6c49891add4646ceb1235ba8ea624d23097a5a7f5315f5ba6aa360b5c26d0e4fd3e27ea35b8a35e9574fd1b2ed6227d772a296a7f4f25b3b5659253d3b297754f496d6451a6a751263fa5e4383ac2d46996094516f1f59da22c428c9dc4adca2d7caccd4a7ab3519cae432712272649a3895b8c1256b1326a21d6a7ab3394fe6aaf)
(k 8 13 0x4dd84c11369118250a9e898c19db246286291e8128452e1651b5caf5b85ba04914da64858a335caf5b8bb2972d43d36b1058ae66a1234cd169a1355cd3d922e48d1d6304af3f8ad3051a5ba649bb248997257ac6b20b1a2d345b98a28e89d4d376494b2ed63596cd442c499a689916e85ac6b20af58d645891b4d27646963356893554c54d9a1a2792457359172a5a7e2e450a6e373b0b74e91e2a33526d0b5cd3d934916257d825857216268aa2b92a2cd0e2509824ed737d6494f18b3b3345caf49d8d1c094f44d3b5c8be97ab9a2ac6e22f4a8e04cd2266091353d9ac919ad1051ccd5b9d857b162655e9e53d5728561345516492b29d575897ab99a93715e9da269d27ab93642147dbe91a48d3b5babe9ab044c992d10a59b74748d324dc689835364d44ad9615156f5d94754696176b731551999514d4c5abac6b339))))))))
(br 121
(br 140
(br 82
(br 76
(k 7 14 0x33c96b2497cd51d1335ac45a9959858cb97a3a34c97b3cb2ae2c90d64bc74c3510b94b50f8fa664cd9e23a97b3d3342c9db08c9476a2711272d4af2b59e12f5944d9621ca36997b110976590b4bd9e4f4895ea041c8ea1245ba145b90d65d64c91731da88ab4eb44578d35a8ad2bd9e6497a91)
(br 92
(k 7 12 0x139499f49cab2850e64590a751359ca7424e8612f2f1267b42d1d3e91f6113a22cea23b6123b393e81c9f49c9d485688b095a428e57127ac9474c3510ea4993a0bb4cecb391332ee7256cd53db8864ce4ada8899a4cbdb09c4ac97a1d53d9aa0464ae2ac95747e6b21)
(k 8 14 0x5855111d19689484a2584c24dd53889cc5e99e8f2229d0a3968bb2de3a5857a811560c23494538d948990e979471d0c252cd34cef22a6a2ce6ca4ed3b355a8a309cd9535a2c7ca2a774728a9dccd7e4b491a724e63a9aab345095b28958eab32721628ce33650bb694f3b5bb4435a1a8f9a647d7e2b4af678752257a47c812acc4a3a2766ab523e4ee66bf688af2f5b29111e17f334e933558d18989787323d1aafa786f3449ca9c8693b339d8bd2bc99aae4ec9292a8ae25e8a4b4453d9e85d84912c2a2a04868bf2bcb74795640d463a244812665d502891336c50a516eb51085409a29dac8712448108fb09026895342d1dbc9845a97e38945125751c50248a2468a766aa9)))
(br 92
(br 100
(k 6 9 0x26c53a4449d1e23c874d932850938693b8f8d11bca747a8c2ed0e5393b5f96e9d1d63ac90aee5e484d229ceb14e92aecf6126eb26abf0fa42aee82af13a13b21244a1d46b2899399da4e97)
(br 94
(k 6 11 0x4cc4991339049d9cfa4551ea1d84a29459a87b54eb24949dccee249ec2810e32d8e2478ab4f92e5fa449383920535a28a728733acc844b9673151f5b87d47dc628e7a9788f29db65164229d7f41)
(k 8 14 0x4845d92649d4f5bb64a7a8a2de4f1f242519c65f8bf49957571765f8bf499456d94f5bcec1dca7a771f2bd3e43c292968aa1f732868f8fa4795489ab35d29f47498a49dc47a4c458ee4fabd56071519f49d5b88f50cc513e5bc7c5584498b4518b591a74f49d5c4cd7613ebf499335bced03350a75b89ead49ad3d2549973364aca8297156498bf2a6826909334cb76c8bb9d8bfab8bf2ee3e81a286ca8caf25c288d1c48a32fe82750db2fe82699c82057657a7cb710a57aae4f1d1224089320491628e3688c550c7d608276ce7d50d1f14e4ea5e43b44538a321cdb49b0424e870df02b591f3191ec5a0881244a0922c50ee4995ec13466a25c51adcb99024bb4e3a99)))
(br 87
(k 8 14 0x9d23c9da8a1c51147af51d23aa9856a34bda2843adc934788d4ed044993e558518888ea4ca99cc4490aab3a84d9267d2148911232d14454fa42912ab5e96d26a17ebb5ae83452828bc748697a4988b10e77559f51ac123a28f415e91d4d51a17b41475b22f50d2ac93a748f88a444690a2ed13091b2a6aa99a43494347d228d2868f8fa7b4e848a9d4f868449647744c97d3d275583baa7412a73345c3d96154d1a7d10e51d3c48a9e2362f1310e5bc9d1ec913a9d893d047b43a2617447df5359789ac4cbf5e87323cab0bfa09a4bd8e8c1244bd29e3f85d21e5e21d2a5fd043098248c74609233546aa4274e34394628c438dc519ccab2770227ab3a3e3ea1c3991d7195695b584f52f6097ae325e51a74c622467d9c1d515609922759e7d19f4389848b251e99)
(br 147
(br 77
(k 7 12 0x27ccf0bd2ed3e67de490867b6c60d6521bc895487167d12e4f8c95b99e5dd9c475415493b564aca549dcf54e265594f44c992955b8c12a440b2440a650e22a4a90e9edac408e655e04bb44d3ec5089af5525697653ccf5392e53cacc3d6e54c5dcdcab4fd0c2e8bb898f2908c92650e8f)
(k 8 15 0xb711ea9a7cab060adcab40d051118254a3a88a348f8aca9c8f62a644b96ec9099324e713068d9551a5879ac8ab9789947ccf3152a44490d04c9758ab27e267d0956889727c42aad82145591a4815489f15ad113ec188856adc9f12a4e95ad10b52149525d6e29c97558c547d3ec111f40aa6823442155656b0447d6e60aa42ecb754c751146862a9c23c9d35941ae9024badc1a58a4ea3eb50d2ad4c87d12eb70fe47aac54d49a0ab2a908f5d91f3f8e6a764a1c4e9522b50e2d4ad2a51e4b9112f4a932c4ed8a8f952db4f91d152db1b68ea229f2344458a992969d9b6c95389711e609965ec5465992a72755691))
(br 77
(k 8 12 0x55c99a731118288a34609533508f9b8b71568f998bb2dd59a1b2422b350ad3ccceb251a645597e17b358792e2fd461455ec2d6527c3ea4a45a35771317a4c86b20497548a36c8679c6539b3371b34f27b43878c10d69919ea892e6caa672565492d68bd5d4f17f4396c748689d8a8a73990a33d5936cbf5492e19e5057f5729e5ac3d4617e2a53f570a94fd8d76444c118a5dcf45da54a3176a283ca06a6868a94eafe673b)
(br 137
(k 7 11 0x9d1524397e9323c2a66a5ea7c4553d31556eb13e3154b55a2c4793e1524eb3c609529f23ce611eab11ea927454a7cfa2a4276731113a27d824ed5335152c943aec2a49d3593e5f87d21d7613e47d2c4fd5d56970b54790e244871155e9f50f6795718aeb558d12d4b38ee4f9f57623c4f9f57ea3)
(br 142
(k 8 14 0x13eb512ad10935382fa042068aa99cd3e55b044694b515023646ca348139881504d2a90a723d8a8fa644b94e9788f204c5102b5518408d29f24cab0722dcab308ea95688399025fa8cab14655a5c5586d55d26a76086cadc9f2ac60af4308e2691a2309828d05da8cbfa2a1e217613065a81548972a4a8b1235902c512ebd14e4bb05327d1514090f3a85b9566121e754a8a327c409464b9374fad5b212a2ad0a5d0e6559d48791f32c7727a91a4cd9a291f3165a8114655a358212a7316f0d16a5ba3cab092d1462ce6826917e1856e60a34a889347e8a87961214c196a055223c2dca73990a549ac3456e659a68125d328718a12eb516a27d7ea728ca8aa61e13ec5146cf36442d51b0a04e316a5fa3cab968cf14e54c3c54552d30e654a8c5a97e5ea5e8a91)
(k 8 13 0xab5f92b3325b4313ab0aa73b0ab6096b3915a468ab24c8d4e8bf345224444fa0455a35822dcab25e9311f659828d54cd44898224cab16ed90bb4f96e55b0432d3b5b9b628c8749956a94082ad7f334e62215ad92445195a55b045f99660aa51b410d15184b9035323e49a92b0aa68f27292a6b375483ea1c5f90e4aadcaca829aaa4a34e95312ab721c4a8ee9707d25d2a449228f55b24538a72d5a63144392e4fd2d2f65864c549a945a092dacb14a592b335b8a32555699))))))))
(br 144
(br 162
(br 92
(k 7 14 0x364af282932868691e364bb42cfa3c9a4328da45a2e538488e4166cea191e55546b22868fc5ca723f25b88a7494a3abd57286d92e28b94e68c7e9a11f38ab457aae2de3e9d24682b114742c26d775749823e82bb0ca3eaddb25c53516e5dd063e811262eeaea48d15c63e55d491765fa4ca6c7c962ae9316da695a9cc7e6aa510b92a82a195b51ce314f0b3e90b29d1e2055f29ab8c94a75063ebd)
(br 96
(k 6 10 0x53d244f926d94e44e54e0f37914ed94e6e2b12166caa229ca1c5d63591598b8af5a88e9f4af53af4aca7220453af4579a25a94e39bc959a8cd48e9360fab7938b6aed4b49d5e556b25e45dac67341)
(k 8 16 0x17b1d05aa2f612b525b88b515f2545e9a2174754d235f453c76f289022d1392a249295b791136196917ab88b45ca75795b51d7b592c24757a496b3491475797a28f7945d6a5e51753959928a39c44ede683391794e549468accb466d5c9ca831f52562292adaa2cf2734726b1f52b4462539bcb52b0939102bb2bc545023c85e4fa3c9025dba8e211ea59cad4346ea1c48d9cac63a16e22e815da948b9132be4a68ac6b250d671a31f0a75a96e8116e9d23c5ac742de2e6894e8d052494e23ada223c939d657d0d67b0ac69a2c40b268ac50f274749b23a58abe822bc35a6c2ed5e1e56e2ed4e7d09b28ca73eb8c52aaa38cfa56e87370fa528a74da0449d36528bb25d2757a3d7ad9)))
(br 147
(br 83
(k 8 14 0x1129c889ca95427e86bc8ab5091f1d09fa191e204b12f54359182204ab508c1759f464864d551fb69414d4c92a8b79d6a116a8f8e90b26b7918264a845090a8fac8c93ea1c326b22c4c13584ab04c9a185b956c121ec93ea6c304a12c473a98c91f53a47abc8eaaa9a8fe4aa5e1fd359b897d4d371b2a9a6ea12c5022bcd13247f4bd3a2669cd351d4d47f4bc95478c955a946d94aac85d1d4a52c5122c4c13c8af64a44478b54e49f50827e1e23e974d0fa5091f1d077c3d047a1bc9f23d564d58223ca150e5eb9)
(br 90
(k 7 12 0x9fa6f5527abd15e4dd0438ea29ec744e91e23d5e4d88f43d3421e9a14b35476f27929ab092b4bd3f50ea29e847a95b2554bd0ad5098335476f2890faa19c61776f478c12c5565553d9b94db0d24da93a26cafc08bd4d4fa2f535b696f09b27db3794f63a4dc8f274ab52ce42ed3e5594ab9)
(br 153
(k 7 10 0x14abb2aa2b68628343565429b14a4d88b5d9112f5568f0e64589b678cd294fe255554dccf1b25edbd1e2963eb717a52871d4cb90fa8f0a5279624aa75b22f4a556abc478b7a98b14e8af2ed72282bb33e6e32d569f)
(br 160
(k 8 14 0x2dc9f0a12756e7d0a99fcc15ba1c1fcc1bc9429b073a993a47abc578a130536488bb16f6f478b13048f15ee3a98d933d3d9b8b715ee3183154f5574919e2bdc616287244af2c90b2c4bb12257b8ee6284d11425896702ab8a9c2c9fa5ee331256b3e9245458943255b421caf3fd55b3591422ad2e4785092eb72c49791eab43922554658e691a854317655a3c558e35b9767d4d891dbc4ed4c8f2ad5ec915e274b116e57b644389d57b3ede2763e142e3181aaadad933ef33915e5d8a150ca62dc9f2bf0e38cbb559829790b38d1f13ebbdb85da7c8fadc5b976af328c128464abcbd55e6ab9)
(k 8 13 0x15e9d07d1fd36bd08faed3a2dcbb4d83eab29d57842d2e47a249d55b242f556579929129a4dcaf2b243adcab648af0faacaee6a2457aa129a5654d5e8af2866ab910baf89cdbea63265e1a4912e4aadec5c88a8927e9a2a32f2a7374e6b2b10c1b0860cd53d0bd508ab6096379448cfac91f15ebb5c84091a2ad7aa117ab9156669393fac64a8b2162b2ab7199e685592c6a22a2c91635992855a9419ea5b7af359aa91f48c71aa34b16d55ede8fd569a09723d565bb8cabd451f33e6ad1)))))
(br 137
(k 8 15 0x27c5f9fc56d475f87f2349697a9b47847a046b172531f53ebb1575893a658e324c9d2c5562e44e9724f1567f0b99f9114b6be8f172298fa9f5d9475fa5c26d2e56935a38b12767a6cabca5a8e9e8a9ded36146894f49d2445da8450ae66a1734b59a3e8ab48b245096359364b9a885fa5ca3172a3a96bbafc944b8bb478abcf53e578ab0e65591e5cabed62f4cb2ee4a8b13e4fd471423ed7cfe5351a1633f564c927f4da885f89b8f6a14faeccf9a856d514faeccfa1b445d8b13645c9c6a2172bb1767fa18c1284b9274cf0febb9a84fd2ecb33c55972bb8586115e519cc2c5126c9729712e2c55e51ce45caed36b5)
(br 172
(br 92
(k 8 14 0x59d0d12f92a2e99a84a8c742be4a8e903411398aa66bd28e99a9414ed914f495d85fac45db24bd579412f50d2a31d28e99d35a743116177575246cc74336674da194d475255088b45c99c951e22e1a9b0fa4554d5051d47853c754da1941474a1dcd262828e94ad950899a2e45ac51d5792553453d1d3338cb0c557a45448d5b332834727ee3a4adca18d949aaea4925508d955cb1a08d14ad418e9496494d4754b0b25e91a8662c87605421543f12f1d3255e4cce35e96d586af35)
(br 102
(k 7 11 0x2744f96f1d2953510e478ab2ecd244a725256eb116244947348cf2bc859a45695e89b5a2c50c9d54e1655d3f7196f3ad4b142889973f2beb64b54d16355a3c5c509229a8af525924acb08d3449232d26e2268e9ca9aa12bc97a574958c945b8a1679394f8694e4c7a8eaf26eb0cb42de8f4955d622aab6ac32d525576495526eb0cb54a2c32d55e6b33)
(k 8 15 0xbca83474cc6ca2aa39a75f13792a9a4def22eca745eb68a97921a69abf41a389fd4cd32736d99adc8a976494afd068e54caa91f6d34e669b25e3794753553539a24cd16a0d0c5b84f88758b45762acb7649830b122305022bd62528a5449b24dd414ccd164d44a0a66689833526a959434bc6ccdc95daca1de54e15f4359c2ed12bca845fb62bcac434cb79baa6d98b8438faa12a22dd5143ac444a542dce62dd1e55a94916885e976578b7de58d54712ba90a9ca8471adaa4b041fd1615e731754953aea6096d9cac45e88150b66831d)))
(br 142
(br 92
(k 7 12 0x69d5c9a96e1269aaeeb60c74334e2a177415c4a527ea1ac6a285dcc23da62469f10e47a4ca55d95126d5e22d1729c428fa50d056ed90d34993e5b8ab1a627935438f25fa4cd20ba932dd622dd7a2fcbb52a5c5d8bf22ad34988b94f4d11653d442dee7416c89faecbf17ed3ab8a75057a81)
(br 108
(k 7 11 0xa7a1ce5415448713f5baa2a1abca1a7e9b1765e8bb2bc5d97a67d2c2bd773f4bede8f2de60e92a59394f467d06b62e36d50eae16b4aedeadadc5ebac4091ea52825396a9bafcdc698a12c67d0e6a526e9fa1ccaaf650d829b5b8a127ca5658a56787323d5f53)
(k 8 13 0x1825bd534dd43170bb509824dd628b1629ead4287172d486a9d8256d7558551535a21a3510934d4f54211eb12848b11ea716250ad6d22465866e9fa7ab114e2490aa10bba1a7ed1bca247191e2848b142a727ab5b48a9cd4284b134687611433dbc9e448942608a13068223d412d51617ab10f2a13054e112ab25e8f6884bd4e5bd794f682a115671b4429e8625f6750d5686b07122dc5dd6c5dd44a0c5495c2ee612b2d5414594eb10a788a9a42a8438d6a2ad4e43459a0b04a8b452f4927a71871de53d5a89bde54e176679c779a08e32d48ba9c8ad05824f4e312350d3fbca2eb52f238e2ea72b67199f41588bc8cd589c75b33da339)))
(br 102
(k 8 14 0x1710ab92a66c909d8fa5a65cd4649729cd346894d458a6ac62f81117649174cee22e458d2539a6ddc5c8c91925ca737113958881292611bd925cd344892d25ea9abd925ccd6662350b26cab294b72dea9abc9114d26d9244a72b115eabae62e1c699cd458aa34d68db42c66ea4a7211757845a265a4ceaeb1b88a9d5454549c492d2bee32511f44557be92d55ee33364864973251c6a995732573172722479f205476497333153a4a725cb469b63)
(br 177
(k 7 10 0x57c8f2742eed6a3d8553089b0a6e5caf447933496fa4b712c911264a6ea9854666c947a1a32573711812956f4e8c923c64a76c25bd4b4e6a6868bb52c5ddec4ba7d0d1a3395cd3448b4e9c8cb27d3a868d9526a632cc0b65499b8a1adb8121b7321a4fd257341)
(br 182
(k 7 13 0x13526b7926f6b26e54ef250d534ded68b1622aaa6a74ab5853726f536494d5cc5c54d9254e22364b0b24b94e6e24e56952d55a685593aa9b24b99accc2ec65cce6a2926cccc5c9b35b5469ad10e65bd53c89536596f54d376c91f2f4d95c8cba4855ac67341)
(br 187
(k 7 10 0xa3d84999b35152539161494c0cf555beaf416f25be9534e51734712c926e9cb0e26ec99295352e2e34d4354667711474f7022e5765f58b43553a597b436de4ce734d15e5fa5e2df122ab951a264e049113e9ca1a9e8bba6ae686122c92e66cae6a22ec9f29c8890264afc5ca569badebf41)
(k 8 13 0x2835b26b5552c9aa175313955a1b4d1b23251252d532166cd5464d34d3952869c8c19aa824dd7a4b44ecd44793b55649f4494d15e4f2444bd2c5121a247aad92911714d4bd1e6f22ecbd6c93534533648ab9ca949c9924f525b895156cbd13e9313eaf9a95f193512fb5b36469a1773a09a52e6bb5bd4b14769a6b39a6ae454eaa9c82a73d40a6f7d5e94757d532aad16493d55539b88c3a9d2527e5567a9cc5c4e6be32686d1a68bf4fc710b9245625e99238c2c4e942209723252238d7c23eb9245625e9a74e59217ab938d0c9ea1aa48fa48e268214e8f92654d5eb9324afa16a3b466b81))))))))))
(br 134
(br 156
(k 8 14 0x1f5591376154da0a9f1d3343a912a529e14e6b0a55adcc978e899afe7622d3366ac425d475893a275962bd9e4fd8a991325156256d510a32fea27d0adac4755b82dd633f4eea2878e888a8e1dd6eb1668b514d8fa8e99afca88eab7013b992bc485d1dd2d3591f38d2e4b68eb152b445d94b5b89d29e7124a99ac453e864d952a16684d95e52a8c95d5c6694b339db245da663159a4d89f5788d26c4c94546abe824ec3cb3466a8b7113bb6a8b415896353c99ced9221c55d5f6291258c7ca1ac671dbc4498a2c34158d6c6885a9476da08bb16f3fa7d463ac113e5b92e1265bb16b655c970ab24d7675a8824d8aa196f730ba5ba5c92a5e8fab2a6a8347588a0ab28eadd3226d4327e99add925445092e544a92de9a545432dee264c7d474cd4ab9)
(br 164
(k 6 9 0x51c4cd7499d2c669224c8bf58cfc99a7e2973b27f1d2e682c126657ca950ec6ac95f2a4b716eafa78a0a4a97cfc2debaa3cce7642d432dd72c9)
(k 8 13 0x564acac657caf2fdd7471d7431b65f8c5accec758b127d465655f4f02c6b24c992cd19a9da9462abe5b4b2c6759619d9615a69e276a7d8448d764a4ee9b3314fb28a7cb6c22ed25ae93b53eaa23aa7da4c9a6810ecd4cadcb12ecc516e629771d536b33f1624fd22244c15a58927f594482c59a57cb44951f5a59b332b33f4c85c8b9b8ac45e4a92e499a2858976a91625dae67f1d28a2665b5928a9d93f8e912ac83ba3eb113b9fc75734d68d445093f2449fac6b2314cf4c85d96359264a928a2a2a99fc75a22c54b26d1d2f2af15e8e8af475336913651443a64a2a9e9da355e1633f8eaa5824fd33122ac96eb6b12a1943a7abd9216345176545633f4cc2a2afd14ba4fe3a0a35b9b69329d32c12669fb257341)))
(br 138
(br 156
(k 8 13 0x28c8727e19ea39da6c60952cd0bb33c9fa7c4c2f4996c8a126622af192608c1358c1c48c94b8d32bc58b3db223a8999aa322c971b288abdc75312e5397a579424cd53588b7aa71d23a9b143a7abd136c889db48ba66cd56489b8c2bd9b5364a3c62816d3ecd19a8750962285815b46056d57d3d13142cd648a7adebd9fc8ea262ee9f5717351e9ea0a8c2ed5566ccd82ab15e668ab2bd3228d3b132a8942cd1431364899a9e9dc45629d0715e8614c935146bd10ec90b7a392e9950853e6aaca6492a9ec9a885b9d455d333acd499a65820b7b2899acc5d4f055a8cd9acc946ca8f335889aaca9795660a8c4cb6c3a93264a1c6497abf062a1cc92770a324a1276eab2ac682b9)
(br 160
(k 8 13 0x284b10c54392a2c97949469489532a66958d644a8bd2fd2223cab58d2465858a1c5ea464e13a4ab2ccf2f55e276765cc8125e3a9914353d5e2de4e21c9fa8e3a2dccf23ae34783eab2bb1768f53c2c72a21d4959d3fac92327b0899cec9ec74588c54ac9ea625ea309f40a1c4796e23d43b195b4bcad43ac572d91595b97e1355b97f6f4e96f1549694258d649155935a989d0eeab54c28e6aa1d3d5e21c48a3cc0957ac9229d0952c6ce6d98d2467eab0a7559b6554ab5892b539389fb0271a747595f539d85fced492b293e4456d6750e76a49cc428e24cd942ad2f519255890f4f5cb2451aa2a19574cc9110e4889140d8443902364e75309b2beae9988748aae4e36448946e32c2811492a50eab8e8a7a6c50ece9fabc3655793a67539d823aa39a9d4439b65f93b47d468126572c1)
(br 164
(k 7 11 0x6245f99aad24ab594e970af335324cd3b5094348b8c6699e5e97e4d533718b11625797a99226c22dcaf16ed32f4bfa9a3caca3a5cd5f5564e2ed3fa7aac26e76668eb53d2738d1e53d2738d56123355ac9da4eacc9425e4ea74cd4fa9925214995cb249d8998e860c7460ac457b2457b8ea649d4754cb7aa71d478adaca8eac572d9)
(br 168
(k 7 11 0x475022ea441d55649a8492ac4336d636c8e99b4b318cd478db2769fb349fa8c3ad9b4bbc838cc62bed647b351db49256047198d6b23d3faca642d692b35325389d2ae9ec92f2459354ad4e928a32c69e89)
(k 8 14 0x287692de8f29eb4aaca796f4794f55d949fa9e224990ab4cd2d3f29658d3e5b61132c08bf488a7aae5b5d14227522286d21422ac9d48de569448912a6eb49d3b11b1708f6690e51d3ca76495329ea9d95711535695e2acad2bd1f6d1675b95f6115e54d5ab3a1c6695e54dd638cabb8847db6d34b1d64fe4e9db6cc08c63c8af9fa8d333513a4795623cab27e879389fc9c4eced3650d3b53c58c9d5f551c653d5624f3f53ec215eb114258d4cae8cd54d5d99a574b1324e95ba9cec55aa74792852d57a7a57434fe3a4ad3b13f53d0e50d4f4dc9c93abeaa1334dcec21d6f272bca5a7ea1c7416eeb44d036125e99a4a9ea3a23a50ac2b734ccf408b112f4cefa2c4c9b2d553d27b1d39d4c2f4b78ea4e579474fede3acaf44ec256d2f51c99a5f554f51da9a3c3063a0755091f2558ae5b359)))))
(br 142
(br 160
(br 92
(k 7 12 0xd11b6c12ce23eb25196228cbf2c5a2176c559d1f60d145b8b75196223e5da8cbf608bb2fc6c976a311f23ea2b168cfc2c55757cafadb4d8f957a88c547c9faeeb655c4d4c550d775b146abd473e59d5936ca32ff1224c9f17aa316e50ac5b22ec5ea8cbf2c52f39)
(br 104
(k 7 11 0x5da8c26e8f5d97e54556b125654eb652454966f2216b1364abd46ce38d538f8e31d4952d5420815ab64751b24c9535147a1c2ed465f82ad7667aa49a11e23eceaca1c4e53f5b9765b54960a8db2302bacfc4a97f393a959176a32fca9db6a27d1825a97e91)
(k 8 16 0xa5a7f492a3592a628ef23170b3914b4fe9225a8bac89ba9d674fd539cac452d3fa48c552469aca445591e4dce32ac5ea3cd628d024ba64478c8942a49c62ed7a67a3d531365391f452865391e50cdd6262c8f2845dac4b8ab64fc2656eb5c9d51a2d9c54ce33f8e34deb65e591a2d650e38c8f52e7a4fc38e7e8f27f531599fcdc4fd67566f22c881247234551b641b3274e48fcfc32cdb93a7e81a9850a1c912d4accb4b4947390fa59d2e2c4a357cfdc610e8596471272c598a3653f2eecf915868a1470b13d2c53f1a6b2a48599c9528755838ac2c52ea315499fa72a150e6ec1)))
(br 156
(br 92
(k 8 14 0x1427118ca949c5ba2c5babc53863314b77197150d452df4d55e3e0a75db142957657aa48fb4eb62ecd31a24c94ea32e24cad469d5ea25c46918a8fab7450dba8ab7572b68fda47e584c116a34eaf5114dcc6d93e3494a18252df4a5dbeaea28a1306d247c8fab668dc438d1fd0ae2a123eadb043156a34ef6abd46e616aabd44d1132c114e244989b5194e1535948cb10ea58b1623edea2a4ca55d8519512850e9314eb16989d93645a1c45ac452a7ea35bb6426d795396a1c45bac4996885bcf4e31435dc7e2e1a4bd2645bac64a97)
(br 96
(k 7 11 0x2dc9fa5ca7344589321c5635b94e3650f4f45c6c8d925d4e60d992f4a1a9dc75327a8fb3221d4e664bd29dc74527aad8b7b653d56ce629eb729dc7372caad94fa88a7b148baed3d2d84f6ae53d3d1743853b8d5b4f66eab)
(k 8 17 0x146bd55c9bad49b956a72ae29ea9a3cadcdcab5a8aba92a9de54f53ac4718d34795611e7195779358e329cb54ba645796a294b114ea15d89327c99628b15e858942bb314b1a9a538b8cfd2750c9ea64a7bca4a4fd6726c8ba7a2f6f478bc85bd3ce3711434d94eb110e8994658a866e2dc6517a62b8c2956a2f35167889abd96629cc6294f6994b67a3ea62d4abd3c234cf2f51e5392553d36b1a2b645889727ea35b87d146a55a83ead4b72ec28d4a6796233c935d83eaec8b5b8935fdbc3b92650d851e364cf0b76ca3c1f56ae3a982dd46d90b7296f6b10bb2ddb36f2ceb0a936511e718b1bea477914a58932acd6e8a5bd792f2b7b3ca1b8ca19435e6e25e67ea9d6e6e49c7f2dc549c75b0a95d89358d4556d1)))
(br 104
(br 168
(k 7 11 0x8f2ad5325e4be869dc3c6794b5650e2ed9a1423f957434ed6259d5397c9c2f6d956458d25c629b6f133614794917658aa49955cb42e57624db2524a93651a524b9364e333d4a2dcc12e53209b1f152ac9dc495024c91ad90b54394a75a4d634517e24cb15d8bb2c5565b491718d938cbb2c68a2ec5e5436996e5db651f11ea1b78d95e54347ea73f)
(k 8 13 0x13f2ca5a9432d27f4d2ca52d3fa6b6455a4a6c85fcb54dbca2455a4a9aa64ab9374ae9652e9aa1851adcbb9f94325ea1c9d2d14247a874b17651ade2edc6a99733f0b7528fb456cd641ce8a718bb5593f43d1e23c9d99e85d0c6697e536b2c1de467a1767b998359d59246a5a1ea2e84a5893a9687dbf4acc88763d63a2d94c6a8b79c482dd3260d142dd253068b5314d60d4b39af2a1cdc24ebb4f94e59d6eb914a3a9625d8acace875b8b75ca3db254c8f2e4adaec39aa65366e5c91ed90a593ac69d91f43b8d2f49))
(br 108
(br 164
(k 7 11 0xa999e5da3c29d4b4f56e5dcdc438eab913711aa70fe96a2e9a4dc9b91ecf11ebd4c89b21c3aae64ab111e579965e9729112f59e8a32c92d14e3a98cf2ed1e2dc75294b15cd44a19364890e285439b8a1cdc93d4d4539972c1)
(k 8 13 0xa79699b8a352d1f2d1c628d4b9b94ba9d3496af6b39795ac58d3c2ed5f832467e2ec4bef6b38b7314928fabb9fdbd1e2dc95c9c4994a5be9e92cfd724f54b29697c9cab9a623d3292cfea64ad251965d99f1313fc8a26b1256b4abf672ce9592bc894e59e4aa7cbc699272ee46b4abf3da2d449e8a92f46797ab19b8912c68a29b2d52c9ed1421cc1284b15b94557a66d64dd431532cb8510f6d9ba569edac54e6e28a58cdd3da1de54e256add344f7025892260d1496d2cc092250d422656250d833f8b89796b9ec9d4b17a48aa259d63459289ea86bdacea9c9d2d0c19b94b71adea9cfe9f59))
(k 8 13 0xa12c54f2968b27ea9956b52a6b0aca29e92d854d27e96cd5422f4bf4885acfc53a9f2db49e450dc62f45fa451e21d0b558a8b6c871e4a32a296a7eb126e93a5a9fa46f243c2ad375acfc5aa9e53cb6d289322b3858e0d9159e4e2d5255ad4fa58ab4de7f492165da4a21f374ad435389155d0f4b4a5aaea8d0d3fa7d6449dc62dca734d1e49d2d1633f5586519ea99cce324e6996e53a3c4faacd619a51de4bc9124fea36916e629c7594089badc8f2acb129d1f38d2e99)))))
(br 146
(br 156
(k 8 13 0x16254453cfe99ac6e2285519ab34bb97723cab4dcf64cc53d1d3da98a9a86a23ad2d4ee82266af4ed63592fa163812965e96345a088728d512822bea64ca8449f2255567b08899d542b1acb64938aca8b67286261424eeb2b166b44a08d32ed4254c9f0a724d435923e5158b414c8c52a638d845fd045b93e49a3e28d4ea15e850977a89a27b0a7509a2526a35311f4ed47416492351c2ad4699b2444d3b518c5a2a67710b749ece2dd4251d3b62d64284691438756db251927a2d0562b9)
(br 160
(k 8 14 0x912644be8a9f86998a54e245dc2e9616e8116e99a8b645a9514d5765fb44b9a929fa5ac9152364c95b98a4fd373b09158ab23ac912d5324f52f24411e69176531fd4558a6c28ab727d0247ca1314b5159a290ab74c89b9cc7f34cbb58a1db20aa38c531fcabc08b7a28b3aaad9516b28716a9168834a1c1fcd29b10e7d1b275d6455a4593272b228d42588972c4a34c94b29e9dcfc43891565632712f28d3249d5158d15b254455cb428d355469e9dcfc3f9232764abc5394649d3f38d3e28d6e14f2f28d7a47c8f13ea7c9c2e93ea7cfd621b29da93670b19fc7da2151a7cfd92b9)
(br 164
(k 7 11 0xb124e6bd67b0aa68f122e3162ac8b1a7aac264aca9ab166959535359389910647a3eb15cb44172b1a6850a6421e4e23d5e0eaa123d72b1acb644b8af6c8aac9ccd718b0aa6ac8bba7b34acac2a9bac26d6e5794e3347d5dc9d1e19b4f14e4cd7658c9d5652d3f162a8c9d72c9)
(br 168
(k 7 14 0x216d49f44e9991ecaf2dcbf4687b4ad62cd09e3ba44c0853b24fa44ceb48a244f8af3e858c9ceb18b13489532acb4ab44eabcb166a6454d4249d132a6af588a9a84b14489f5dc93ac46598b534cd644ff0228d133e92254c54f2a7d245920916487f58c9d45a685796e62a6471a6e49ea6c90a159e4e2848f5cac6b2d91452245cac69a5a4a9264b99a8b96488f26ea9a84a2d9eb2d1)
(br 172
(k 7 12 0x4dd4f4ec6695e75d1c6695e75d2d0f1d64893b71adf2704d9e44fb34a35088915e9d315321d489274c5489271695bb34af58ccc4888f5698a17228d368119e57a457a0a15bbac5190e89a769b1422457a29d8a21c855bc9ca992250abd323ac5395ec8a44a990f49ec24cf22a1648a5a7657cb423d73332265c88f57d14555374ef0e978fe9693dc088f55567a2c9d62d9)
(k 8 12 0x21c55bac589329b1625fabc1c4a15888f6c8873ac9b2bd1249caf2aaa6a7457b8d3729eab34e544493f6c93f4ec4dc9c23d12af588eb26caf1c69b956694ce045e98a4e89dae89d2f6aa1769d2aca72269da4e9b11aa9abd9244c790f28950893936b724e4da9cab2bd327d14253c87d3562284a6969b0ac4f211a0c47353e6a0f27353ec21ed7723f53a6a741e6c249e9ab16489da5b690b72bcab308af2ad3b5d1474b56958d8532cd08924eb8b24d922666da69a23d37266ab31264a9ab4d4e6a27e9d17f532ac93b8eba2bcbf226668a7875c4c598a50d6c7f071c9d124caaec291))))))
(br 157
(k 7 13 0x27c9713ea314ea0abc47d464b89929d4157ce425ebe264a757c9c504b15793529f2d4fccc6696d23e85913c3d5485a679d299334a90f4ceb626b2726b3371a7457541858d9566b6a894b566669593367495938a32bd274cdc6674954ad334ed84ac92e33546b18cd8784f97f71a58a4de4a096b5193cdc5b9b271aa2998db15f75267678f8eb55e5753)
(br 147
(br 85
(k 7 14 0xc14392a58d054d05db050e4a9634911ec92965e50e21c952c6925669a2d65a8912e4f91e99226a19572d4d611287b9a16c505bbd8db1dca190e6db1b5322cfe08b4392e7f132afab94d5245791f4148b8c448cd4c8cd64864b3e91635577193f63457d5cb5628abb049fb257629244a2ca7264b558d442bc62a3c4e5769f6685793f4d588ad10256d34859924ed752b33)
(br 78
(k 7 13 0x4cc892964fd62d92ba4bb246897b4ae67591b6588a6d856d554508acd95554c9939d1e84cab32b30f531333f299534ac57cfcff5104cab26916e579fd0e15a5aa65b6534acd55623252b4115355ef25eeda36497a68a72a64d95f41344bdde54faa8d94ccbda66ababcabaecb5aece42bc57d7457a5d92325122b4af1335b98a5a95f793253244cabb367335)
(br 71
(k 7 14 0x8b27cb72bcbb0bb6695e132873373a3d2962beb2898579d648ac513c395944c10f593351324aeb614dce3d994c22d6256845ac442a1d6e4cd6f38d76579a4116cf136bb2bd62898b72bd9a7f0e63f91622d6e5d8915395e95)
(k 8 15 0xd23f92a9b0b12b5365da1c52936b71765ba5c4c8993493546962296872c682af0fa53d42aaa86a733a2bf0e36c8b3f9334a93f575550911fd624392b4d2f22674d58848d35b2792824f97a5a98a9925a9a9593669a8940d84b0951af93336499a9e539a3591b26894339a692d364a6a83794e4c08c5286a29cd66ca5d559aa87f14e5bd7c3f916cf9597325cbca86ad0a150d5b4d15b55a4869976971b226ca55aadc5b9769f9f8e333c890b5bca64b992ec9297499acdc4b852936975b87f22c975398b544cb226aaa6d4b578cb194afb8e6e1b28fa5ca736cb098ab72965babcc3b4ce61b351133355546cd350353))))
(br 87
(k 7 11 0x12d27e8f8bf256669aa7421c9d8f851d865a8f09d999538b9824e48bcb5624e52d4c93311f234b6c625a9589d8ba8445a2eb125696a66b2cd16a38eba13b394fe564fe6a18aab1628f96c4c9989f1474cef6b15065aa9854e7e9cc7d3348d3a3344d916b73ac2d933a5a46bb4792313e58cb496ccd574f)
(br 137
(k 7 14 0xab89b5a559224c9a684fd3e6a4dcaba1aec5d89f53543aba5c22e9a9aa8c1164cdc55d217511c735157433165b4b0ab157c2ae33711e55cb5355d89f2fd2e48d2b51ce43645f91e55dbc6cd865a17eb5576573f)
(k 8 16 0x5bc2c859775b5453516e2c4bf96ccca891258cac2c48195d4c2257e5da2e146bb4d533b0aa68f13f45e6a2fcaccfe56254aca3ebf99a7451d5513f4329b4f1592fd136196aac958565425b5631715791a568fb444dc9bb6851ab36dcfa8f339c8aca4654e3f332669fd3ea24cd3f14391a57491c69995958e4695ce6ba2d2648b1aca86566b733292649539f89d9cc7c4cd62648becce92324d158d599cc8c4e6da4dd61accae9a62c19369526662942ad329d9cdb42b53aa994b8bd3e6a50c2c50e4fd3c2c5329c9922e22dcbb2c4c59fde56dac89f45d714fec65dcb127e9f372b62ee9e2b35b1774f7189f2ecc522e9fac66e8f28632458a6458ce6da5c53f1a24ca675b1632bac862d945da7c4dac69eab1335893353d9218ab72acb14cd865acd)))))))))))
(br 136
(br 88
(br 85
(k 8 15 0xc12fd3f4ec23e163fcb4539414ed172714768cbc5062a968e3a6cccad8b5b3979a196753d43a094353c4b976e39696753d43a6921456aa1ec8f1bc4dc5ca1ccc8a8d399a2eb26914e5a9a24589d1f92f12335c486091f0b34c7fb9899c568e1bd4f08f308df331b69fa9c5fa2cb22ed4b4fc555a245c8493a43332a71534d24518f61d51e11e6fa789b23ca1a09358b87b1fc8f5cd4799b242c8d223c134af47964479a4a1b24ea4a8cd1ae47924a3aa2544ad51f1686ab28e99a594685ed6446b34a0c7543392aa29c8b2c8a7a19494e61a1fc90a168b3d896954318fe46c74b522d4645c3f97e8b5683f92ed14cc3fc5ca717e8b2d51e8908f3191d3f91a17c8321aa726ca111a8f6696a51d8299)
(br 78
(k 7 13 0x16d294b694a48d04a3d3d1717e35ae6a3ccc5b48252922d929a2d499de66aaa8bf6c8a11bd4f137172f333649a449c5fcce9a45eaa29e8ba66cd294919a9e422f55a0917979419588b93853d6e4f95e5fd351599d64a08de6889ab8d0d0de6896b833a837d04b522d0e4d45d8de68d048b2d49ad3ebe47d2b0d64b95b27a6866a84952b4bf9dd245691e99)
(br 71
(k 7 13 0x50c31917332875f27e29c999ab6c534875dc2c5f95e3446fa0a66474915a9332f25e9a9352de671725e8b831a2ec15bb8c9f91338c92baaae42c42cdb248fe9a32464d2489318b529d41438cd4c8bb3262f61117a0868a831d9c8a1a7e58682b727e4e38cb3ab6b0a93514566a53cb5265179794b2fe6753029d6f2747e7ea089f2dcdb45e722163ad7c5098d1724e872665a29a31932b745e670d)
(br 134
(k 8 16 0x12a3acb55512a3ad355114fa8ada410a7a593f22ca7a8c742569aaa9a49115f36448d84b28ea2fd4b6d968d9aa91d1a49126779a69e4b99412eaf65bdb230495718b6d054fa89413454fad85bcee662a2cd28299db68f3919a5d9475f866a9d1722d6e3451722ca73d91d4ac53cb547592a22446996869c491d1a45fa96722feb28905dd06424fe3e2d54f9394d4ee674911d4d865254c6254fe4689535d6e6885d2a2389d59a99)
(k 8 13 0x504a8d94ac922528b723a872d2ce42cb7a19af4d14d18cbd4ee862f53b45cd66b91d2954279055476d22951dbcab2890b3cbc99505465d8a32ed2e2648baed3e1271ad554313e8ba854e26aa0a1c931354fcbc2653329e6b3b578bb1424ab244ab056ee314e569125858b358b7116afb39274bd3b267652674d509274be864bd27aa8a0a772752d3f14d5064e9091d535659ca96d914e36493de56ab594d4d56da0d4429da65fc545fccce65342fd331a3699a933a69e4a09334ac95d0e9ad917ab29618ad645b43494b895e66aa8a250353)))))
(br 94
(br 85
(k 6 11 0x10e4f850aeeb62ee8e1f616244a18a8bf99b2450859608e342d474cd1564d2428cb21f4a5648bb29d33455433915b5da8e998878591d3048591525f0bb0892914295a10e71a2a91284f689)
(br 64
(k 7 12 0x10ea3294a729e9285ad7525a094f5e56750e5a29491a6d84529465f8475ed4f4d94353d4cb08bf29ea6454b359143538a36092245542792a68e88ee4479308a6a5b6154db21754f8aa6426c99284fa8e92d476b24b54a89)
(k 8 14 0x11d90a5ea1264a1926910fe52c4cc4d3e264a79f89997c2c45c7b27d0652ec647490a44a54988b29d0b1327b27e871f04db24a5b0489b689325a24ac2894892d2929cd2d4a2dd2750eb33314a2dc874d94b5388b13e852341fd3653d25519f4e215e9329421cfa1f48d37a8ca72c8aa95a41a7ca73c8429f4a326c43a95920af49946134614d9f48523a3cab28d608a70fa4d89f1fc8752b2442d174db051252c97ce453c9c49e3aac9274e5b23925e6109ccbcaad2cfa52e3a0f26b16543acc542bc9f97a2643a253209fa0c743f9164b4f2a5052d54f24c91d4b5125752d454d494b559c9f43c8ea26c8744d654226c8a86ca8c99a590a9f12650d3eaf15e4fa1d22e3)))
(br 91
(br 80
(k 8 16 0x4ab248aa662764a3796a4a92121c95648ada677d38d0da49154c88b8de4cb8c9792b332663796a4cc2c4bcd645c6f908994392b15d49a452539324d330696519b65dd4f11b279090d2ac1a55686d24438ab4ab24d692a99ca82ae5a53d41aab243995686d2486902990c134dc655ce7527d2168a90ba0947272e3256af8d357d6753d2b9c8d33cc562e42c46c541be165922a79928a8c9c9687593c2c39a7263997154c83a93a2ca929cc8424da6908c1272d335cbc29a2e378e34c9e4a893a95998cb11e4ca923ca72d3156c153d645a89f91f0b35a47c545aaee82928a4964409e5392969953c7426443ce65e4a8f24e5490ea795d8d71492665e1fe7ed385890b4d4ea5)
(br 100
(k 7 13 0x21cc23ca6c998ee5f899887269a41bc755351799b351e2fc34c946f1573345d3613e110e64106ba8943a3aec9392fa5b8d0b0cd2fef238ecea1cccfa9d0d622e6b50d365f85f90e69266cd4751e38c43a3cfa8d25e8e93621c8ab351d47835cbc4ea5e79216cd1c6873ea6485927719322643a93a7da787d23c4cd9cca947b6d0e6611f152762e95)
(br 96
(k 7 11 0x9da4d4310d49a868f11e52d27218655b6f75311a50d1e29d5155aec5389b2eca749a8629ea655d1ca58a754ce64fc55d2e862ad4618f4b28253cfd270b1328b8952fe7629d0d4789363947a99212fd57330ca3a839cbcfa1e449d364ca1c4da8d0223c9b429274cc43a3c92a4299a4e7d4693318423667511d52ae3)
(br 76
(k 8 15 0x25c3e8e31c755436b279296434e351d15aca1c9513aa9ace2943ca74fa2bea5b8eab2f25ea59332caaa4bc3b9e55a274529655550d4e2732f1cc51a0497af6658e6525350c90ba89029d29642d3397a94fa16a1cc929c8b0c2c9f2f36c8e8e63e9e4938494e65e8747b4c3990e51843a3e5e21ca34bd334992785b5c2a30d22e8f0d33cb624bc19dc9254085698ca54fc8fa8a766629e97a948693a7921a15aa755cfe1627440b02274c63c9f454d024e957430d61c5024b949184811c4fe539274bd334ea3e2acd12a256162566619a4aa3e2ac7)
(k 7 11 0x389d4790ea3c8e7530e23c8a28f2964bd3e4b93f51a04184d2469594bc73a985fa2e692351ead25e5190e4ccf21e5533984d94f2d49d3314e3b890cb4fb611473e93653d4d0216a8bcbc90a5e6b0d7309028747a94518f24bd27438874795a2054e15597a426b24aa69e497a424be4e87658a0a87272bea6cac3a95343abf2f146a1cecc1a9a9dccd7e9d)))))
(br 85
(br 100
(k 8 14 0x15393cbc8b9fc4aae61f8a321c95aea3c379173f91e9724250e96225519ca7c938892966aa18fe53c97c949ca5ea1e648bdb55728741ad84f8f75d1434111325a8aec53d2e4d53e50c7f5dd1c4d92a1bc4a90a274893d9f4448fe994f87727c892549b4b89712ea32551f0b0a33d91e5093a4a8519be9e0ba284de91a08cd2464a26e2e11e7f26d33150faa19155089f2fd2f42d3b13e55cf89f42d174eee61ec3ea7c8f2762153a8aafc4f97e47a56ba2869f2fe8f33)
(k 8 13 0x53a644a8953d9495687726c9f93f131132f11a954c92125ead2269b15a89255224cca727442c852f1121bc9f4bd33132924c90a9550b1c1a6b2274958c8a1a549da491229c29ad26908f4a9474922542bb0751a4618c91d6656f54e921468f449224cad4498fe908892865e1fcbb146894f95926417513215394b478459d44be9624e7f1914247d6493a429fd242bb5b465499f93e8943b048b93550e822af252329cd06a250d5150866a662adb))
(k 8 15 0x2845093266ab4458932a6732830d2968f5088f51b043053ea78912765e31e7eb50935196a5f89f244991262654ea1638a329c63ab4bf47863ab4b52fd3b1f17e08963ab5331511e4348108353a2e8f11e9d50aec57d4d4ed2545c57ca28b8aea6b4b9d9f53e11a4d94a7d4387129a9da4a2262e9f2949b6387b23e97a5c2363e2fa5e8722e464633ea7d3a344998fa511b63d87d499d54d21c3351a5093e25d371747842c9f26d8e31d53398cd47437a451ea111ea3608a513344a7c4fa2a99d4c2253e8f1b6295250c67d1bd3e9d5f8a89366b1271f2a2a1c543d946a18411a4912951a22f15214fe45e324da744c9262350e21c93a98878ba3d5ec9)))))
(br 139
(br 140
(k 8 16 0x8e9454fd3252cb49fa5a42d5c1fc8f2e89150535344a94392a9325e4d53f3b26aa094123e9ea95724ed5224c56eb2a0b1414ac74994f1f4cb6c13a8113a56a36825851d25e52e7b41529991594f5023aa9ca2a3b41053a4d3b40cd4a08939aa358213e53b653b25a9d8932bceb351416ca5a9da95722765291b350813067b1d276439b632d3b97a7b415493b4b44aa5e9338c5044ba0526c526a584c1aca83334cadcb0a82ac8d947eba2446ca3f7111e8fb067a50465cd4a9cf64257d6157462d653b2beae8c1accf54f2c357968b0af2b391f2d2f2b3ced5712d55d775b16e15e9344eb6c50c72e56f49aa73d1762755e24d535bb645cc7e9655d6f5e45b94bbc8b72beded91731f171a5aa73d9c94129771564ab92f5dc9faccb4b093baca96abcd4a588fd2cd6669714ad7666c9)
(br 144
(br 91
(k 8 17 0x9712e1f54ebd14e29d7a8d08f46ab4bc91a9d0fa538a623cc64f66659c8f39a94515b21d6b20e26d1f4851644a90a790853c93d59e72750ea8aa7a698e8acb646cd044ddb31d469592b2790f25d93d6392f395e88d91e34ce6d90e6a752a843e9614286c9f48f1969b2bc9f46892a9a4107d65965614e84552e4ed4d3324d2d4a85529e691f48a89354e7b1d3065ea823a9af60d416c93a8ad6542c92729e893a2897a0469a694527d2fac8b68c69f85d36d1e81a08b8a7a939a8ab25a9b1cc4b8f2936494d0e4750736c9fc50a9c9d52ae42358a28464a832d2f4af3aa7a1d4a2a34af27ca76cb041cce34cd1e5054d5686b23d4e1c4b9176a592ed9969611c54d1a73913da09415666ed92aa8edcc399764b95b2d50829f034b27e9c94b6ca846994fa5862cd52f730e65d8b9a592f2d4988f1423aae424e9e4fa755eb1)
(br 109
(k 6 10 0x11eab2944d9ae3f89347d1e24d771ec1750252d054eb911629c971a445a4e5a0f6975ea3eb11564db049fa5e5169e21c9729e8e11b5f26c49b16b634d2d9e86394e9334e3ea1)
(br 94
(k 8 14 0xaf2949f11aa709f998ab419960af629b29ed84475594da250ac914b9a896d2d394d89f2aca7afb045e471348f226c9f2829ade49aab3619c8692449cc74339393d95b5944ac427c448d357d4d475593ca4c6f638978d8bb25d0232539304ad2727b55a849c8a147e7a685b92068a272b127cafa964e68a7b13e579c46bab66a4e4a592f1f27296abe29e96c5273670ce3da869a1434d6b44f94f3f2da9ea96820f642b143fa6ad72723da86b2b9)
(k 7 12 0xc521c2e5458fa5e9726c37a7ca708723c9faf88f21c9fa592d504cd4baec53e6a99868983591828908f5890252ae65a564892e542ab12626ca54384dd2d5f4f95b44c8324c4fa148f4b89ac7c4da6b2d0fe4da6ab93058e25c9f304a56588f2e6a110a11f0b26d3548885b6967316832d559534cc4291e932e68988f305264e4cb3048f99cd44e98e47a344790ac799696a6d5ec9))))
(br 160
(k 8 14 0x1772d514264bd6c9a236d934b12f27e8725e992f5b24b53f306b9ac6a9d2d39649a38925e5e97268b4c6d9726894b64cd4265b658821e1611e81c4abeb730247976b16c8aa91e5dcbcdb2c45db02564b92451e606ab892b6a7a7abccd44d7229eaab5f648ab2c5a315162152b168823d554c91adb28a48ac5830d2969e95911f4b2973d5b885abe4794eb758857e961d6b2b72973d36c4c952acabe4f5619aac582688b6d64a998e2ad0f4b23654e973d126b9ac6db13e23cab25ab7af91f2be6a4b539b6ac5931d)
(k 8 14 0x28a2665a2662a5c4b128aa59374f67e96a8453b063a11e4090a60a664ab7182488b1304918e8912c62abd09ea3d3727f538e8549613056f4b92b24588792c450c957226b1d609150a926e3a86b05b627b1d584978aca1d2f4c91a4f54aa127a4794e23ca786a2ab12b29aa1a24ce32ca57e6471a7abd28e9ea9e3ac11474d559588a6ab2b1868bd4d64ab95b91f4f49e98b6113d5b88f62abe317064f57a2aeaea13444f9562ad5e5e53d5bac42a5a22b2bdadc2e6b2c52e2acd7d4215e8f1425cadd63151595ba6a2aeb9306e22e6c2172c52dd4268c959339))))
(br 142
(br 94
(k 7 14 0x17922ca1a9c48c944c937609221432564d2424d62648753928924f3d364acac250b264b3927a5f975535253d94d5190a54c4c8c7225d440d3469a1693c9441a656a27649ac6724e53e2fca32969fe444fe8e9daa6cb27ca58e250ce592296611d4a4b64a5a4f3d13653ac583411626089727d424e4b1304234a5217229c93ed929a9c943314de3eb268251c9327c27d39a18d6b10893ea86c11129ca854f21)
(br 100
(br 160
(k 8 15 0x9cb6d47093c0a9353256b588a9fd5b38c9fa991b38e8e0fa68d4f061bc71d1cdb2a260a32add4f2a871264f94324d6e0de3eadc3ea7cc627c4788f378fab743d7c294b72c53e38ec24fc9fa04e3a9a6e8d8bf63cec4e44fe724fdcd4251ca1dcd5e10a5296391162730de3ea7e924e6ae2ce638e34fd7c62dfc71cfe5a3145797f675246894b5318b3f9daac4996752d3d5b8734e5565464a24c6913e6d9278716e6d9fcab3791f27655d45a34d16e5789fadc9f2bd4611ea592d57eb2b72bd0e99)
(k 8 14 0x11e979392c450d84c754d3e2eca949d7c2045195e8f4de5e20537a3aa687161a4850aecb1162e354cc7a88b154cc746e733b0772bd3ba896f51d1ba48a1d2551c489fa6a9dd46ea52d4714371a8f4910b2c65b51b0828e779f277895cd1b0b1a8ec4a98a39da8f799caac234ab71865071a8a549da35764e63f4d15e1f46f344ac8a19c88f38ea3a72a2a4e550e18e8dd2468ce6761a3515269a54450926aba7739142859c74955c942dcafac8af8c866d469203fd45398aabda22dc55c4c8ca929ca8ca4b34a89b2a4d66f252462ce45790b664654ad6e55d464a99))
(k 8 12 0x2d49912a1268f27d6a57c93dbd3f5db442a519a88a3a48a48a1ac88354a1ca3a0b045092d2834960c8454ab227e8f14249d84991774da48d1304bb1a65dd45596c8ab15651a3c9f22c49a9e4229ab0932d11ae4b5565db0682b108750a5a9d94b4fe922c4a327f4b13fa5d244fe975124ab88b6dac8b4969b596c86087d50d0460942a7908ab13f3b09fa593b51b645267e4793e9909fa5a7ea98cadc2ed265163e26ebb9d8b50ea4fd768fce417783439395248f942a4aa6e2176874dd562ecb19dd0582304a11494e543410792253950a9e42db)))
(br 133
(br 144
(br 94
(k 7 11 0x97ae497a9ab8d144bd4253136648972ac9b5c9426117216e4bd3ca632464e9c3114d5c9742e4a13256f4f30d0451a3e514893f9454d48d4f8d91745ca7e820d9aaa8b7128aaad0535a79f449d6f57cfe25e3e0b76c96250a5e9e31cab15697215274fa2c226de284a52ac8997a7e2de9e22d3f330bda14a39f851d0535a793e204a5dc4b12843eb04f2284c12c69247cb10fac128512a7)
(k 8 14 0xb9a5b4d30453572a10c1284ea2846293a50b669a43adc2e4a321d42ab16e3047555a3e30460adc689822065aab49cd450843a9ad9282a15b8875349355a344f942314c149a926c89325aad16f4d17749176d918a49d826fa087b24ca32ac55a7c5189355a1da234cb724e9ad3cd10c534572aca926cd051613f5d92d55a3ca68eab71a245a7e6627d3f47ca68a25590e93159b0949a6a854eb1116a68ea505420ada0a6aa68eab9266bb588d90de53a846c94275142875b8536924d65ab9133aca82a155a94639465d89731c5664a0de73a0a9eb71462e6bb3058e4b9414949ad3d6f953a9251765cd8f330b72ecc73ad06e213e63b4463d06be125b9a844793e51e4a6885d1cc42a7e832d2fa091276aa50c96b249451a14c1a0d2556c9))
(br 140
(k 8 13 0x15b2d093489824fcada9f1f52438982934c91b3526aaca9457c878f91a528a72148fa4d494cd04348ee3050a4bca3255265253b099978999fcb44f4ba43946939a87f2672f1725dd6423da2b092335528854ed4914b3d15260a1c23d2642a8e82ab0d74983aa14b6a4d8227f3b4b50224c43b645da7f3b13b609528d1269d93fa4a66824ec7505c9d48d49b0443a929daa49f93e4fe76a48a4cbd26999a93b087a0b64a92b29d93b3b8d25050a9952adc275264d87726c37a555626cbb28c5050a518914aaad1e2a46325b5f1773b264478953eaad3e2a492aec255021f522ab4b84d9464b9d4a4a5aab0bba7a7f3b0ee4289549a656ec9)
(k 8 13 0x10a612eac48ab429bcacaf2aaa64214dea7a662455128533492c2aaa962ce45aa6b74392d519855855558849d334b532b7266b1ac899a9eb1a4b64a88a3cd54910f415589ad244394f4158b442972d3456224ed1a692d346b226e45666aca9ab1a488fa5ab10a5a64b1968b18fb06830d09b27ca34c84ca852d5253b5b850a8d561d53d5e8a312f28e82214a311ec1aca644bd4b09a31aaa5da8e82bd6c8b7d354910f416884ca76b72ec6cd442ae5aa58b95667a265b64ed1b52c4fcb5474109d654d22a74b3e92236d2f28d725c4ab675671237913aa128355acd259325)))
(k 8 15 0x1c5614cd042726f29299a0b244991f24d7247d8215f52ae4c9162bd15b8fa4d2da08bb18a5dcb45d98e4fad627eb71f0fa45a4e9e282bd126a5286419468f8bd96926b153c842f4a89325ece57255ca4aec63c7d8255d4912651c7d93252b62ee92314a72ed262835f316a4a9ebb864dc6bf4329ea1dac264c95c98ea2d6e3f1904cb268228b5f534bd2b72d52464a923794b5ad5126b5b51cfb4f90862a642ed0a504c52ed2765524a7a825a88f4cc7e32156c92829928eada82bd2831f1a651aa74992cbc2a5359286297658c344ca4ac9a09412b2a0ae4ada8f2505dd0573159c897b145cab2a50bb608c548cd44f64aa7b2431e3e27e99234c962852ae46491ac128aa95d9634dca513f62a64a953d06333b)))))))),
    (br 133
(br 119
(br 136
(br 157
(br 159
(k 7 12 0xa71565bd8c6394e14f4f2b706d9acd530aba5eab6387d5dc4ca78ab898abb394153464d452a58c741ce36324bd4b91b67853d92971cd66574d11565ead54129d8e2974f17a58ad458d04a75da6c6396e16a992b4b755853a82c75994f2d45099258d04a75da94379062de9655d562ba9d8786f43caba5eab346a0b265ba5f4b638c9304b114faf14f4b2ad76c3)
(br 135
(k 6 8 0xb51a264d3c6393ac329a576ea951022dcc3b794f4b89d5d6bab11365298e0ce3ea6d66253555355d61d2c25d6e61aaaa69294b6bb59)
(br 165
(k 8 13 0x1411877d2b231d8619d6f1f4c9ad3594dc94a09876d16fa7cd4295b2316b34d0b59aaaaae8c92f4ce4354db78b55055d1663b0a72d566672426c96a7d5bd4b1b18e5d84c9a25a94ec714e9716e8b19e5eaed3631ca75744def2aead4d15054a28e672dc9bd5c132b39796e556aec7182bb61cb4638598cf670cecfa9c338f6c724ab9d1efe57f265dcaab1e5e1437b25e9f2d4a3adf0d2cf192deb3d24304c9598a761d3d6e5e5672f2a0c650d5544baf612eb3c1d3eaeeb)
(br 141
(k 7 11 0x29c58edeab8ab306bf41286a4ad4525618eaeab6a9b4f0aba782f4914bad45e9574f17a60d76ce872aea6a9e1566bdbd5db394d576ea95048d7566575d625cbb0eb244b5a4d754b2f0abb783493264d04baa5f4f2d52e2da529222956b670a5a4dd44894b2fae8339269b2825aa9576b1)
(k 8 14 0x169d2a1468993811565bdbc49492da55f506ae9715737957418b54b9351f4c34bd6f5596312e6ba8f6fb98a6a6a9d4a45baaea3aaed2476be1834932421b4f4bd6e53aaeaba0aecab8de4b9575bd5616abc96f92aac97b48a4d8c6196b6fb9855a1a5adbd57a08ab326bec7163c093757c5a91661aac2ac934c8ab284a56896a6193c89a16de2b289a5eab5cd5fae8b3ab381181b3a5e85095b3ab35d758b5137255055d05644e863d96e24cb397b1c6497aeb4b84f60d0d49455cac25cc7b78c715a60aaeaf132267598652cbc688b72b54260d65772d)))))
(br 97
(br 159
(br 167
(k 7 12 0xc51921f5432b258b154632aa750c3facd7b6098752cc55dca433c90a2657ab862a8cb13256e1f4c54386498b294d52153a74a59831465d8a3a5a9e52246470d0ee538a343aac5e555434c52cb75519622eeb24645bc569737)
(k 8 15 0x294910d23e94abb12a519635d5bc5d923aeade524832cd43a5ddc546de2c34b28e322c491868d1586878107721d7d559493265dabb8b5f58e286a52aaa191e62a46c250d2b526de51c48b1c4c962125228724297a5aa786d8c488d1242914385b94b6f454bb4a84566e8695699245462ed631d0a18f6ba21d2f1e44eb4491304e650e2a305764a52d4acaea2a5dac430652790abae9772fbf89113739dbc95a875d45458982bb4a839dbd5d454b7a6ec0ad2d12deaea2a912929bb06ca584436b6b0c6468d0c97aee3056e2cd4363d248c8c596cde97592de2ad0a244992b375ae8912f6965848c932851576f11e0ac5b55d74fe55ca8d1d762546f2bb232acd79225ed2d4713))
(br 165
(k 8 13 0x2ce8caab351294c907431328c993414b48c949949495555b97a5a11ec72dcaba9e877708cd44b2d24bed565e465499a88cd9d47a090d96db4275d65f4faa4a3223d551f65e0a32deceeba08b7ac2b731e8662486ac31918ec996d8c2db6f1f66aa184cb1d77143639476713e3b9465d98f5796c4caa98aa197b26f6924b57458b15d9572dc62a92a31715b8abab94ebb908772869aa82a77587d294719553153b3550c1f50e5bcde1f4f0a3cc8f26889d2ed62575656094f0ab92d5e8623d55156b0a5286a8cbaa92c7182bb978b13ad2f1d7230bb4198aa4adb21a0a6e1a26d0b3aba0c519d66794e1f50d44a6448b165b59)
(br 150
(k 7 12 0x1ae8eac6c0a1421ac64ad37398ab42dbc2af4389ac6536b35d45458e86958a3a6e95b3937acc3ca19439792531c92aad0da3bac4dd2a4bd924bd3760aec5694a1f4411b58205b6d2aa8698b591f4639569bc7494912a54c91926522a3)
(k 8 14 0x3027328f6f25ea0a1448cabb78a4c8ca6a92894282aedf434ac42cbce6c7252428c11d663a44e6a313a51d414a89aca447aad9223c9d256abca41a68eab588ab60aec4ad614dd295887193b4f4ac95d24a7d1c4ca934309b2750e475552874d589294a986de21d59122a3163a1e4ca7a560f35925495a8e6e16ea3a1dbce64a52b21c950954c922a3428a49294c922a312952922b125295d66bb0f1824892a2449d58ab21629d2829aa5e91758954bc9793a4c94960d658e1569bb045591e4ea6eb15d94f13a55cad4729f2f147a4a9f35123a49334121e918c755d0c68d83878c5ab9758ecdd4715))))
(br 107
(k 8 12 0x4590ab7049b14c1aba5c2c5562ad6a5392915aaba7850962aba0aec2b68248942c70978aba1a6f574b88f4a458aad375d8ab63c5450d6e5e891284a1aae4aa5e9925ebd6385eb1c44e869ba5f574b9212832f113592b244a84c15dcb49b9432aea72deabd0415aaba0d3e422cf43505374a94115db6d245749759976265574f9793529f2f16fa4a9f41167370ca4495ab0a9f4358c6c4dd7a2f54a142b79092a0739badeb216649cd5434dd630f)
(br 137
(k 8 14 0x55c5ab1c56ab6a7cd431ede429354ad774716fa984c9655a8cf2f6ba8908baed8416f39aacb516aa563976d116a44a5212ec74cab6860bb1a2a5a1aa76f55e9b2d048f1c639776f156599767d17a588a323d56eb9a9612b4d12ae63bae865655353492a64d118e5dad4db8974184d946c72a6b0accab4c98b670871dc60b9d46458e71dd2e5dd7cac8c7495322acbb31cbdae9a215aab31d6b5796d2c13651af58e678abcb5235590d274c70a8b1d3250d5b60962ab1662acbd639778718e4d8bd3b9358cde56a2ca4ad579686560e6a5e569a6aada22f4c1048aae95aad8e25cf32c58214a48b1d7a9912e6097a5d8255565ea658eb50c7c1a56abb46ba21aa32acabaecabace9f3f)
(br 142
(br 172
(k 6 13 0x2dccf16ac7314a0a4a3d932538c75a8a34fc50b1c9fb3d6e24ac75982849151cfd8a7318e2458b1509bade7e2858e1f49162a5c528951e5424b5a229562bb)
(k 8 16 0x156a11425a98a7d0bb2ccab5089327cab5aa6c11e53a9eab6485b91ec716a53a9ecf5085bdbc5b96a7368a945599e6396a62a449ba2a8da5a1666796e9923233d374129d4f18e5bb467e2d4d1256c7316428709921c9b2459e2d4a11c663a64915e8bb529154b4d9acb3f5589bcb467cfc96a7e2329bcb448b66b2cfede4ff267314153ca79f94196a148d9379f93796a5c2ae86345419b923a7c56ce5053543c95c54156cf31d324894d505a33fba85b96ad11123ca849190a8c5a96b4294122c26e5a992a2c9146428c945adcc510f59d2163ad6de3162a156c94b844c85769508b5b99e4d4792c2a8b2499116679576f308a322c918a91b1573f32443b14bd4b85993f47a6c9fa9576b1))
(br 94
(k 7 11 0x524524fa1fd325a899538b32dcabb39354feeaa318e5994e265490a74cca54624463a641f53250a9cb52534f3c8559f455a451f2db4943d2c308c9526821474b46cab4a4fa2cc4a4fa52adc52922c74c96b2f0aab6922b1)
(k 8 15 0xa31128f14b538a5c852fa3868adf4b4bc9aa1aa4cfd8715fa5a7ea711286a934743b04a595a4295f52d473d91b1ed0e2855550e5e13294d0d2ac728e4b849a87479089360c6392f6350e5e286d1224a14aaec3c92a50525508ad294a15d947504adcfcb68ae96b4b504fa4fd41acc64504b1cd696a3a5f250997184c9e495b9d0c214aad48bb6f5a93eada59492a9aaeca6b34911a409164a6429794d3c9294bd2b4f60adc12347928ab57e822aab7a78a7b268509f5d25a9faec97978a08411f532b7252b329f2128268aee586c62de9f2f14f5996e79a593f47c45933432ab4f4ab244394e1fca728e875589aade6116e2de7f5d1325a92953d2d8222cb72ad9225f412d576b1)))))))
(br 144
(br 100
(br 96
(k 7 13 0x834badc509254bacc59a7c22ce79d871a249196a3e54542a708f5592551542eb156564435124896d4e254894f89f13e4d1a6762ec96d2e922969f8f8ab42b0c6382162eab2851e14f3eaad2e0a18ba8ebb25d3f1303ea0d33266d91a6761b33b27a69a4844974449f495968a793f254287d2158d17689545429b)
(br 66
(k 7 11 0xa12945263aa7aec53d2eb3282a7aac558bb294b32ae7a58eaaf31d61339da9eb90eab0b367a334eb282aba374faa94f19e55d0c4f8aba7d5e3ab708a3a929528b6bad632374faacbc599562ccab348eb26cc3285a93e850dc4b72cd416694f12e23c9e35aad2325)
(br 71
(k 7 10 0x8fa92c32c2b922ea0d1421ec3476ae474c33ae86b70e64b8a4ad25d5d49ea93618ea8b1b175585865c94145ce61878928b61a592f2f0a15b9665587d514515776f25a8f8ef4b1cd8626c9f284b12cc459224baae2725)
(k 8 15 0x43429d764b93b5bc93751123993386945aa967611372514a21a3eaed3628abb5389759852cb4a2d24d95597444c8ba66a5133869133e9429b5d94e618c35999c19b25505768782cd9b25a58b9998b32c4a0ae4a52c299a825c94a1cc974dcec12712ba8d15ad33b0c74eb8d9ec26c9f25d1a22c974a84eb0c9b3ac4eb3431c8b25d2a5dc493345c39e041ce868ddbc4d9d68eaec4769e2e6828ba5eea4cca7a371d039a4c773c902638934e92eb92969688b31cee2ec7349b0c53e36a1bac8e90620d1da78b9a7673ee52d99b36c221a9d266a11334eb340ea7b3e9364695550bac24d1f4eb0e4ab7))))
(br 88
(br 96
(k 6 11 0x1334d92ed72964bc4c27b2966a26e712939c696693d53d1b43c55a2e961a52e4349eca51b283452ad773b2965d88da6cbb6b9d622a5d9a58749129669455d8d744d2e2daa2a04b751e971f)
(br 86
(k 8 15 0x5b44e9a45dd1453e36a529a9a8bb4d6f27909fd553dafa664ec53d77752af5f2ae9dcce9a287752766d4ce6a4ccd9286a7d5c1b55fa2c7d3ba0ae422cbba59254ba2a266b92666922a4bb65261b48313e91a9f5f4cd4230cd713f4344d2b22a92a9b4fab9335144fcd45d89d4bc9677592264cdaea291b4cc43936529aed9499551132e933a793e931332e4c351513aa91e4cdae77ab889974a2dec9f8f93515741abf3d9dca423d574994b29d171768b4963e22d4b0f695aec979d86f22d428912e11b455da2a30ca753d151aeacd549da9f3d948971d65294f5caee9a156c335c48ae68349)
(br 81
(k 7 11 0x252b72aa47b44c511e55a52c3092c5447aed8749172488b95b9764a586a4a4c29b4f949435654f5c894b368a2ccab89b9c2949b5d8b921c9b8a933a592ed91356249244ceb3369a22cb538a4aa12daa29d6898bb27a3bd2d871f)
(k 8 14 0x3baec679668b1767f04292a5c4b9664ec9126d4e224a526d764ed86670cd458cd3f8cd4b88930cb9112a51669b5d9744d88912e4fae49b295764ed8630d66712662e4a55d855dbccd52c55a5c52a1a44aee367b1763467e9996f52c62a5c4cdaebb8d8525ae47d865caec979787724c5d92f130933ba7a4db5e4a8f13e3c96a1b5494e94b334b519a9d8d879115336669d758a796b0f48ce723675875a668dd3d23b79848d84eca43bae46999b346289b4193b53e6624b59506934b1266c9ce14c6956e9315458a2a6ceb236a511e8dda43494aa29735a63a79256aaa86106592de798693a479735554152e8b5923a53d4b39e6630c95294aaa1a9b41ca44d9867594a5668a535618ed25764ac2e44f4552b45d3c3785cd3c9b4ad17412d423ab9335262e68619a939ea3f174952eb7))))
(br 82
(br 80
(k 6 11 0xb92ac2ccb9b08e236489a68d92e48f1ee829ac6c4ede647cbc0f24aaec974184bd3d2b8e8a7b1b4d0aba0a1561a48711ae852b36199adc4cd17ac88756549a0879564894ce6aad)
(br 92
(k 8 16 0x4b51f51ce72ac4cd76598518e6459dd86f329e86879274c2204874a4ab45d0a31cc3344e64ce9628d2e52d3f4cde62dea5a668b0eac728c97ab8a792b3c95634a2c94a744adb2970c735e7a2ae5668a1686b727a4cf422dcab348ab408bb25c9de846356d5a69a692063a266b72ae5234240dd5619a93b2ea42aacba88b28edea592eb7a0c6c31ce65869635d2e28d772f372a487f175131e4d247d3b408892045d92e699a853a2f452af130d7abd3c9ecee52252792045da26b250cb708728d0a40aae82ad)
(k 7 14 0x9d093a1a8c47cbca707352d4647aac1a53ba49134ee52ad11e51ad4a48ee2d42e8cf1d69a8b349414a50ab711351a825688b98f45292a7af28fa873b25623e871d05591e854188b26e66d75b867b02a5d043c93a4750a67d3c1cc8ea154b5bccd6656455861479745b9a34d5a8ab28c79a86ad23e2c23ca052928d33ab9e64aca7ac295a0cada1adc948b545d572f16a449359d941a2a3a5051da7c6d76d9)))
(br 70
(k 7 11 0x14310f1d28c9f2ac9d226ad1268f8c75395614fa6ca4955b89f11fa6aaa9527576564accd5414a55ad12925261a53c9da3ec3a2875adce71d64daac2ee92c3a69131332acb389b9c4f8732ec9755cec5693f1f9a89d9d6b72ac8fa7645692c3a0b047586cced3619e73d66262dd3b33682564ac9b3131b33b9a86c8934d292851c63aa1)
(br 142
(k 8 13 0xa327c5194f8daac8909f26d6e292b747946b51664f9565258666879a4c49a6a91aae361e69327ca1b0cab1ce6193e39c91559d412b96b0caba1a36815185192e85146429174b9f45386f519365587325285454f21c4fa7512e3e897429a44554e4f8e719a8ad5c71a572d5188b0cda6d0424e87174ba056eb92365191e1a4f21ccbb2ac9f3e8ab2dc8f0f2a35a8891123c9d4694a91b126a348b4455881798ab205461734d14e8ba145c9c4868d72ee9e4ccb529e56811a56ea1)
(br 148
(k 8 13 0x11326c3ac9b5b98e9d112274e2266b71e489a683369eb730cab42855e9a9ab0c99adcab56ae42ecab4a8536aea4d3d3b5655ad10bb14f42add360fab74b826d763fa14ad176894f85ba46852b43796e91a6a7d55b0431d3a1845b8a34493d4ed845b8b74e8a344d344ec9ea2b4f5b853d6e91b14c355a1430d464e93e715c825d0a3ad2ab71354492a51b0c23d0a3ccc3449594aa7c3acc3448faab6085c9364fa142e5564fa24a6a7a95275a27514356a5e30de6738d095c6d11645d2e4fb1439e9e9dccd6e30c978858db155628c9b1335b9e69f22ea0aac4f88555b14951569d6c82eca773a7c2e4d73ad3e5192e1b2429b4834cd36b714eab89ad163e26c959db0ca7a762beb93491753d79ac93b39cfa53d2b2fb3da2aad8281)
(k 8 15 0x4d0ab9d9cf191ce96d64ab8a3a68a3a18c3798a1a9ea2ab35728b1f4b49fced6e28c28ceab77393b30cd725e5b92324e36c555ae411eb525556315d64d9152faaaa2b752aa8515653d6d5556f4d5cb64ac94f4aceb26db216e55a1455d3572a12ae4ee8623e5e518c3799ce1268b28c49a5d6e31473a7775584ad29f4d5586913e2ed564f4d33b13e5bc7c2ed3e2329ea9eb955b9d82136ab1365186d4f94f50556b9126758c123d564fb145589f25dae28e26b51ae4d96a559469d6c851b9ccf1365cadc4d95a92aad4222644b1426d9e63a746188f4f8e74b4eb4ecc355b045653a2ad22d118255d2d5189da7c937989317651a7dce4ed4f1a449a32a7d64668e6539364cd46811467d0ae3694f1a55999a756e584518a35d97451d34a7a5a9d9ce34b0556b9146609ae9d8c15ca84eb35)))))))
(br 140
(br 151
(br 159
(k 6 14 0x60d64252c134561aca645b95735294b898db0b242ddd6d92c65ca2611eb316ab72add62daad9f455a3d672cd875716d6494b2baeb27a86ae6b3490b589af4ac9663061b3b)
(br 153
(k 7 12 0x8514a4e88f94b44146759a8a3528a394ae42478b63a1a56535b096b20451a4c96abaa594a645653b61bcc526b2a795929676cf1739d8b9a78c1ac85ca0466a368222eb99a93b146771a43ae52852829aa52934c86cd84549726cd44d152adc5d98e678cd2e56e2649f132a52a7162e4a55b56353e1a2c6acb0cb928f134784ca4c2658ea396e8559b2449a262658625351297615054a454a952d72bd)
(k 8 13 0x173414d463a66ca93282d90b9a79321734f1275911a4cd8e821727d23cd736430d32939ad5c1734fab8bbb1af45293e5984c9835d2c260a1556324a52656e264b2a528aa1444d634c959afd74cd638b31565bbac5a8c1aea4ac74b88118666972c92f535295762043b9263ae52992f41dc93aca953551cb4505565056e55cb1d05ae5059a55d635d4b5346762945dae4cd0bd59ac6d7a7c6c35c85ab9b25e85b90e2654953b0cb31aeab25cb1aec6199aa3968a0a9eb9083559414ed772834f59b5c67992cd8d8524ee42a3e8f2cc0855cb0d23478a0a14d959adc67d5725d1e59aac8f97758c639acb1974954784ba14d959b25d74b)))
(br 141
(k 8 15 0x31cd72e4a514a53d732928a9d945a7af4598c15b860db57758dae58c4292e54d5cd2b2654d4e76a28759ae911414b952b9282a52e929294bd3c8d7282b917aa90ea4c93b5eb050f3d16735966869415c89eb45415293533cab26a388ab40ac22d522bd122b0a942d6deabd05ae2cca91725e9e44a46cd05ae35cb35ca1e9e5046795625ac1244a95eb5ca0a94a7a82b9a2d2c55859ae69e266bd3ac2a68248a968aa319214b4f5929b9d8d12774152a542bab760899306c228ac106b2ce4a54d3752e5aa2d849eafab8a45922345c91f24d32b7132a533c2cec248982c99a8344a94693b1467529c8fa4d32b7152cf1254f6765e529a2ac6a7b246893d54a9682cd)
(br 146
(k 8 15 0x5768ea796131ea3334b49488f304a95e85e9124eac248a3c25efac164d1424d3b998c1a2899968c72a473b04d13cd642ed8675899a645b8935e956a96b8992a430e667598e6b1865e9e6ce24431d22992b2a2b046491d2457aa9bc821522c915399a64a959cf45b849a65862dc9db0dd6122bd23496a658e870a93493b13ab721592585412a4d11339db043266685469150c7ab8b74989d31e77331932d4cb34469294d4409225a89199c74eb6c88d2529a94161af582226bd2048d548bd17b0f2aea4afe3dccc7597b2d4ca8c3057a0bd60d15021d7771674f4ed455b8bd91945334336c268e25922445e9b2c13466a244d10d7609a33b5242266eb0859d84d1545932dac963564549b22cd9221ca355986eb2ae325b25ed16834b)
(br 171
(br 96
(k 7 13 0x13d6044a9f455987451864f956750fa30e8a66a341ae7d2e4b0aa2aea7acd5bad69918625e764cd2b4ddce1729f2ac61a047598e559869906b96ef2a7a673b172668996bb9e53591d6618eb276c318695a58eb4ee7a5157d62438e5b596682249faccb53d89b24668cd5193353cd79d8cd8f84f95664d2db273cd43268a7396353d0a6c94b4fd339dd0428ac335e7a28ac31873ba581f4c3a2ca626bd)
(k 8 13 0x2cc42abaa5b0c52e26177799d851d2d872d12b5cc543895a0e256e0522252a34f6a253d5db08bb52ca3a0d149d9722525c9f56761cccb2a5a3366aae88798f4b1594c9e4618c3a7a8c9aa5a4a92d4d5461866ba65752b6b3714085c975911674f2cb4b1529514666a96710aca8a6ba590d5192a81b091d1865cd642acfab3d3c9e967a5cec5c95925a9aa7b3b94a6ecd6885cd3c5cd14eb30d5909b8e9d66194a950a9dd4998eab33d04ce5a9994863a663a1c592cda893b4f48e88b6194a951365154a297455c9d62e586a31294690d4c89728d72688a32669354b3682b7))
(k 8 14 0xc313b53d8623d6e53d673d16e6498261d648e94a4ed86950bd5c94761a8cac8c32de7a28b354b547631132545aa8edeb19475bc9ed8e5a8aaecb58b52f49b244a2a9459c138be959f50d5bae4a497a96b0d46474c32952a23c8aababfb26b5d9e7b3317f625635165a326925e9454cc569668b2ee764b460d16262ce47967354545ed142766b28d6f335c899b44c89a2910ad94d454b4b186b19454b57630c61a5559999374cc11e77364bd52cb6962978125a52ecab90992356ecd12d66842a54cda5a26c90952043591e9909ac9968c90cd96a2a9973d64a9979359ae47a766c95944ccd73cd4a58cd738cd429459dd04518c3187332662624545a5af58361)))))
(br 160
(br 138
(k 8 13 0x39d9b4f16166c7455dce499ae2f54961949758bd5263ab1162c0a3a25e8518a5e99a99152b4d8454aa2ada7ae429e7d5b9561f58153d662b2b72b2ab628a32c57614b2c64aa1d8c5b8b16049156d3c2ec8b5b95b596b871936a7a8cb18e8a7aab2f14f40a8c215612b69e872ea5654fb089156ac572d90fa5094b55dae146ab292b75c949619493345b932b917a5c94ba4b0ec6284d71024b4a14cae4c3acb04c095658850d6e50d62cd058ae686a4b0ec62c4b70b15196330d6f438e84bf167d284aba5f671d661973551b247535abd0e9ed1)
(br 146
(k 8 15 0x58d0e68e04bb1ae4d92243aa425ca92ed3b4d8bb2deb4ca4c16bac4a7936949a22dcaba6eab75a8c16ec1276c0ac652344c154875a76a7d5cabd8c75a9eb1e64b8dd592cd0e65aa1a5096610e58d3dae58c64d3d9a4ec38cc73e922bd10e51aaca4b0c14eb79d8ab54ca4c0881ac8915e95925247a1c48a8d56d90a150d56d12b2b1a7a4ed635665e66b25d74b0cf2aeae3367628d7a55c48d9a61d2c61aed6256426ceb408f358c875ed2c2f5d72f0bd409422f522205d6a3142439362f522b16c8b1162d90e22c4cdbcca44ed62558eb4ed7aa911a1773b58d658230c759874b142c68912a4c1286f2304a994aa2cd05dced362471b66986b164d145e85b9533b14273a7acad65322645dbac51a6db215161a65a2145a5bac51696c305db2b6356545bca7a58d45a8b35932d)
(br 134
(k 8 13 0x16ecd52ca329f2f12f3b85bcfe9e534f34dae416f3b998b74be7eb10b76693b58d4f979454fd6229f2f12a66cb42e4a597d144796f3fc489b30c668a513652d151d3dc6c8f13661adec20a72de36cd2374b17252d86184754a59b2f4cb246195613b949525cadc4ee52c310a9daad0229e2672919b3f9dadca5a7ec32ad321d66badcab292c34691f2848fa92c314e5d8a152c954d94361ced925146b9868fd24a29224a4d252d3f8fced62c1)
(k 8 12 0x4f4b92c458b64d118553667431a2baab25153f588b0ca458652b93459a9ed5c58d92c09760d6c911e35b4552152d13252a4dd3d53c94aa450d6e54859cf592b9054d0d6ed16689edec559765d48c4f69a53d3d50eea2eca9b0adc5492e174b55da3c2a5b224cb794a65631b087534995893d4b454ccc5dcfda20995c96154b353d28a9fa66b194bccaca925c97513551604e62dcb125ab9669764f52d4fd3354885256c4d152d4cc59d6f4d136a7d5c26471dd66ea7c6ca79832a4bb969854ae67436c999544cd2ec266ced92ce66a7a6caa2b90b750ece5859a9eaa42dc93a6ac24cac652a3))))
(br 164
(br 142
(k 7 14 0x494915444c91aa889953d2548a8c2d54fa688daf4b74c94592ac455cf34cad6a7a4a4892558d6430d574555124b4510f4dd6f3f0b74c94e59d3da7c6d63290915467a21e8dc9562c905dae4b52a448d375b96f455721cd869927e87a34535579fa36b5a9ea50a58d861a868da967f835182dede549771b29a4ccfd155892d1765bca92ede650c5dd356f3fac82a51535d9c9f93f5e449d9e368f47e7ad1)
(br 138
(k 6 10 0x99ac458baca797a58ae4a88619734f16e2ddae1ae5b9e428eae4ccb587596085bd3c5b8bb60d64a78b71dc93acb0ceb1375b8a1b0cbd4c95956ae563290a1b0d4f9a962d1)
(k 8 15 0x5d224b52976f57d4f16f64d14aa9629e8b731e973314b9aa5208f60d64565333505193343eb297a6583295b93553410e51a5e7d51583295e8a89666384dadcc724561344f34b0fa4894b4b6b2284c1a2cbc48a8a306b33d64baca68a5e0453e96919a891305352c6b213a548fe4b85ba9f455dac45e89b2ed6213f4b137235bb0652d714fb7a964eca5d15760b775d2caca9e9dccc5897b456081ccbbac923334b4aca6b4b688bb2b2a295996cbc574e6429773d176b10ab68891b08a714e794bd82a88bb58d2d92c32b2469454cc5cd355958829e7e99ac45de966b9339d85cccd3fa7b06522971b4a41ec999da945d860cbe964cd62c32ea4cae5930d)))
(br 168
(br 148
(k 8 11 0xb73251f2f46194b29eacac5af0f0eb3e9573ac5a6af4f6686bb9c3b97654d5eb33319214dabb3499a9ad730d62304a9324b15ed14a19ae2dd4375860e042a52673b342b49949875429435eae69e2c6b3150a52ccbb54853eaea6adc99bcd72186798a75bcfc529733358866adcc32ac5ca64b160c34499b2968d153dce28a5667e99ae4b0aa49fa66b1798a9324a1b445ce86a7d9c5349966aceb116250d32a6d656e1325e95258ccc4ad4f548bd1129358d164b1d)
(k 8 13 0x5153528a99d64a5a66a69352c6b2d728a29781156919a84cadca5a5ec9ac8ab2f69aeb1454953358c345893f4ed2b27ea2d3d337992ba68b1a1810248af546439634514658cce4b1d0c32dd9a25a49b0cebac9591d4999a96224559649331565dcfc9f88129463972991530f1cf3f4cd47431433358e5d8a98792331cbb43e7e2cf3d53c63d0e66b72de54a67258e8558eab9142990ab142b7a1c748eac62ad1))
(br 172
(br 148
(k 8 14 0xa91e621eb72a64a99126969b34d2b4868f350d2f4c90f51449a76a9928b956dc44b4f2c08d7266934ec5bb9d2d54854cb42a47949a5b155c85bae499434315524ec95b3611259989fae3a929a296d792e4561266b96c9331af450a32ed6f1d4349aa7f1529ab09324ce4a868f3265252b62a93171d4b2235ec25cb66ae29f3351452e4ab0aaf154345bb5d132e5ce2ec5dccd0d9dac45a5137385dda5992a6ae6c9699d95787943a582a5ce6cccccc9526ca1f574b4364a94ca9b3f8eb4499a8a1d733515b22faaf8d1b4ccc4faf231513459d85bb5cb924a6b9334d626e72c2a9cb62ac1)
(k 8 15 0xc74cc5ba5a10250a5eb733e66d709b63a673b08b21c8f13647a04a15bbac304b743e963056199cd43068a99848d84a11323ab05d62844db0676c9023d76d79989b0795d8fed7a2ac424a97ac68a16e97a665a48d454fe9b0d166609d6286d711b55588b0af3431d66b8812c5734f9ac549ba56a784ceea54d574ccdd2b2674f798792c41737526562b722aa297526666a3a181c77160502589a33753c519632b1a2a7a56f326743a68872c45a5422a5633318a5092258d164b1d))
(br 142
(k 8 13 0x11328cc924aa693dbc8e244aa45189ede4892269e9c5522dc9ea148da64515469e9c5737118d5a67aa7a4a30ccd21f3d5b88728d1321f3d0a55b90e898b766a7a611565d96e81549434f499bcc2a4992868166a7ab71861ac8f50d02a35cd84ab866adc2665a99a8e8623c738cd19aa996d0ec21525da1f5717654cfe7a2dc9ec6c2dd9a50c8f51ccc5bcfe9ad12ae6c97a4aea624b579b91b9d8999f853e1e99cec43e764cd1ba1a4cbdb0854d6f571699d85dd5d3b4997b1b1333f9e93d17aa1c6c24eae6c97b3314a55d6f3fa69812ae28ce3b11b2d8ae228ebea789f6c571abc946c6d65295b335675bd368ab1)
(br 134
(k 7 11 0x173572af3714fabadf4329e2aec1182b0d0c2dec2abcedd74b1814094b50ec20abb26bb3b60cb45362624c5cb64304b9b884990acd296c357a7854b34a51b25cdc45b94a2deaa296bab115766855cc7a5ae6b7aeacac19dccc519612c56e2c466d84c1a785bd84aeac4336c25f4b7aeb06773f)
(br 138
(k 7 13 0xb0d0c3069618761346871312f9b854d84d117ab1a1bac4d555589826889b30ceb0ad588e760b5f2a1ae40b64d112f6bb04fa286b1c085b98a6bac4928c5556c22ecaaa8eaee703c9524c9cf61225622dda293668a1ac435efa9a8ea4c899b65635723652e86bd0d72cec2689836515726438af6c22dda23ccabadc9958da44c91b1c4615e8ab688bd58d55734f)
(k 8 14 0x28c9b0a99e94f58b5c5555f9da9ecd27a2af3d758a357451d5d371af3da7c3c3eaaa5999a2c53b53dae1af4f87855da4a915d3e99a5dd3be088148cab9b29dadc55d3e53946c32af02c1344c099b6175d2c52eae55f2a55d9a3e87d19558a5ed717ac31765194e24ee65c4c6d855d5a54dabb369e2aebb2ccb730cbd7585a58258e5426d827d16640952152b7689622df6960b3677330cd5b9766288744ca35e851af5b21aebd1766297a81152408815eb26e22dca7146e72f244a4c51845ddd4d5bd5c44cec52d9a870bb4cd5a5b91ed70da418ad28c6ba3ebe29e669b26655d4655d7b53c895db0d625ac4fadd231d627dae4ed36619c42f4f230d6211ebd9e8792c4cd4f4522c48d1f483a915a738792c53d5e97b2ae9f9dde47598630e3e204c99da258345)))))))))))
(br 121
(br 83
(br 147
(k 8 14 0x135534c91622ae7b1d162a694b23450a666a26a5b94b3d14ab113738d42658ef5952e3a07f489e41e5232f25a8f942b115346d225cc559349122266b2a49525c9872ac7f2563a142992e52b27a4a963371525cc7c4c97315608912e425c7f5165e515632564d04d98a4cdd82187374acfe0f337a58c10fe2aca9a927f9b94f95d643066f4b4389f1c69becc2b34d4b66ec11667f2569baad6205add6cb492cb411123cab34d2af554b41cc8b4888b9996a3fcaca4941b38eb58c7d2b112cea584dd647d2952a555621834b59cb18e8950778eac63e254992c4b907f42996c19eca427d5f558bd978bda2864dcd662f5c61362acb348b24a16584fa8450a54c10c14757b4512ede93e5a8afdecb52529fb9acc50b8c2cd825551764942cb9e864d14528fb2928a60894a24fab98f81fd9622cb9275675f12aa2b3c5cc7e5721)
(br 82
(k 8 13 0x4745c830a64c9a887352c9ea5e4f4872a32faca15a24d51d10a9aa3a9915942ae5022b48510a55935569669923ea2a76c948c644dc53e6e79a593b439372665313796d6c7f58839a96912ec8fa5d2b1113d4bd0a3ad3b476960815450a32d3a4bc649ba3f114c8214939ec3d3747d2f5c951445924dd0d0ee49c7563290b90bac98c85eb0c8ea8b17276a2b9ccf9e8972ec94bac64d145c93a253813990a2752e5dcee3e25ed34ce5721)
(br 142
(k 8 15 0x4cc63c9e4ba3c2673d4fd5c8d9254af3eab92e52d334f93346cfe4cd1f5f09528e674f1675492e1dc934eca7cd533a5852e6ae3a185c933193442e50a316964bca67a2a5110a1a5952d110a7392665ca64b0f2329e9299295726c7d245ce236a9454a2a374ba7b3c99a5a43933177459e92a24cbda5899d9caba8b3d29e3451e21ac13453f4b1574b526b194835d2c4faae3fa1c609a254a5460ac6822a64fabf675e48f2842ed7271d0e43170acaa497ab881244c1a295728e5a2a4bb998689dc852f69612a51a14bb19e9712d4c953acd2e22296c116b53e97110c3a5b469251533a0859d524bd5c3047787d2c33eae7399733146a587758cb653370e62e50a26f675492e30494aa460a5c4f5825caee8a1524bac65b1f)
(br 92
(k 8 15 0x12f254351911999d3c92a52909761772599a7c398912a4851cc99a8d1b2792e8f13e1ccbb07373899b2a4c409328512145af49e4655f27eae17a8f4bc5c4cd171664793eb78c8b1868a793f3394cdcab92f2f26aa48a592f496483a8ee50cc534c7526527353249ea8aa8af632127352f4c98a8752b2a2a76c92869eac49e80e763a1a5ca3618b328c8ba2a76bd908852b2a2b9c64a4c26477192938a83069651a4e6a30551a2c646291e59885162939294590cf44c9494ecef3794c3c496824d54129e759273d8c96959535496520c99ec643067b298784b9525d8bb5049943a7b190975884ca8d3d8cca68a34ceb22c8db3ec3a1e344c3c09cc4ed7a851454ed7a609661268bac5a61dd432567d45d86970c327d0228b2564aee431f)
(br 77
(k 6 10 0xa7c5d0f23294cdc4ce2e091aec444552251cb4bd1463fab24cca3a7a14aa8fa9787b0c22d1b13d8d88b99d3d9e12f5746dce287594848ca5290cf44f63294cde1f3b)
(k 8 14 0x1434ed3323c9ed5d472329ed7c27b338ca4b4f04cacda24d529608a5cd58a344c52f64a2c4bd9ec3c266324a49ecd69e1356098b19adc5c4a545609296297a2c5a6252a2b04c52f5665dc7c304469333550632182992c487d2c58cf653370b33f91e4f9594d41627399a3651d3c30f33399464bcdd9e50caca9f2512f3714f8ca869b9346493788cb44553a455334888aa44ce1235d3f96712f3189eb3a44e613d2ecb252488e34a41f53a62c45320fb2960a14514a2a663290af61e25c851dc3b9635165ac909765a5b35132bd1963050a4dd0d96ca43050a4952b9697b4109ed6e5a2ae974cd965ec862e2449ba52c112a992c46047d94a1a51c7728eadd9e376327a87d3c44529b39660fb1b275299092187cec525295889724abb649812ed2960d163ec3))))))
(br 79
(br 91
(br 155
(k 7 14 0x14b2549d8e62fa8c51899c644754b3c9464ac45322b54b4f48fa8c88a3a95688b360b0c60952588589531d496824a6a2254ad304b10e649d968fa6622cd0b358a922a4b194a1a1e4a334499ac43ca8622344a98ca94364c38ea8a2c4cd4f65a4586696c669cc8b8784a9629ec7545222cd998c11164aac4608bb4ac452593a6c58845d5e524ce824f54ba4a1a4a5515152717b339293d297454ce32b9)
(k 8 14 0x26e7f294852d0486835753e7699c649da9699933a7c94a1a9699943ab933a7a7f3d18223cb3a59464a847ae7359085199b3551434521ac99a58d0ca1ccc4754f4789ad3d674b928cb233431826892594d3e7b0f14f9493338e86163591b265ca4d14864a2ae65a4b29172a2c867a30447d2c5c9833d1732125633172ea4a8689832128c515833d619210bca558253d3b58ca4790c12c652a8a22992a2a0aa59a44494c3d454b49dc854a21e1f59a54a8c8b13b90a5d731f13648596275664951116f1f57321172b122290a563e3445cc845c8b390ca67b27))
(br 139
(k 8 15 0x28aa58f258cdc52e6a2a4ad2d53258c949b8b952c2ed029aa1cb192899cdd3d26696c34a5a5b256893d4550d60d042fa52d163ea18609a258d649fa66a5df56b2966e296d12e4b19e92f5aca51635952cac94b2d4ce1a2e5438a9151b258d164b29296a294b9a8a12c4b99f865aecab92ee3a183acd48d2f4b1928b1145a1b0444a845d8bd61ae67a0294ba60ae52ec3087658b93b91ebb2a6d38fc8425a90922a542933ae8a2a6f3556489a969620c3ba3eb92f4a54b890a1e976588b25d33558cb26696a429b02da050e4aa3d764dda719)
(br 143
(br 147
(k 7 11 0x4f4b11536898230d734127a66963510a533495b38b5304b99e9632916660899133374fe264a4996693723d292752a11ebb34cb358c44589b22c5721734117351525a3251a22834d4f5825891e2c4c1a28d15bc7da99292253a2beeb1136f1f4a08ee47aec879764bacd7321)
(k 8 14 0x3353b4dc53d4666a9a26f674f6924f6a31d1374ed464a95d9ec649b91db393b6696255d5d9eca428ccd54e6aa1a6e2a2d19ec942831d5c89329562204449c6204a5439631d6c9414358217652d5ca08e7c48bb307294deaea32553d8cd144f5a2609624f4b1a4929346a2172609a2a32545cb34b1a08b7a74b3ca4b3a273719b538888926458ca45463aba932d12aeb392e9ba82c186cfc34529505135199a22c9958858b061a9292f4f6332d19a65885598b95d93f19c2e59a428674fd7677b38e71cc851125cb34bb43866d8d13186eb16651a7e69e1c5a916e70eb1f5862e64a34d1644d6b674b8b908b2e6c6cd0c12de5dae587450b961c4eaf21))
(br 135
(k 8 15 0x1571214466a96a5c5192a90852d2f4a5664d99c77b389ad3c9ad2caca42a5cecaecbeae26c329c64794b28d72b3438c338ccb172b34bc6453d66658b332c619964d8a5a3c9d5999c599dece59c18ab361ce79aa8b4f4bd0e30c4eb2c2c51e5c85ccd53ab3938cb24eb34bc945464a345259089930471966b98c8b326492ac4c10cd49c9759ae6533d172c2a962cd0e5894b2c460b4692564689bc812965216fa48b12564f6727625e3a32cb393d6449d4f5988f61d2c49d2d3c8b194932cd888b3166911668718142abaa592ec326c68952a5097618a7d2c9759ae6322a2d1099474b1acb6430eb2a794b2c64e66c44475b265ca64b37)
(k 8 16 0x4f6ae1114865a9ed5d5fa5c4c23e969fa674f1128987d4191e999333f92f432969fa673727e24b4328a96cdd36bb14221cbb4ccfe4fd2ecb122ae879246964a50a2534b5c9825e9255d853d3592a7b4b25237ab25289d9aced3f28a4767f37519132e52eb32969994b4cebe4653dab888a52475a30d44c94cf67e4fc65ccc99a7e4ccce1255dcccd33bd9c51976699299fa8a8723a99d5e9e14b6755c97978cd474aca768ed5c8e9165d92f4b34c52d52475b34522225cd908f51b463a30d4f476533f14a474a547996294cd4dcce6ecf26a6596653c339764bacc909a2cb928cd30499b2cbb2cc2cd6b43a964a99b1d14b6c9a3259b892b45214a67a162888b168d3cb325290c4c94cf42934d4b5556ccd2ceb0e2c4cd3f87f11e7325d2a2c4a1264d911ed14a63a07343962d9162d192cdd9f27)))))
(br 75
(br 139
(k 8 13 0x2c4c12866ea1a571d2c22b4b94885da3d622ed43251725499236495aa447d254357371408c91926117281b091b4346ca5a4b63e49c75155887d47d1543583290fe2acbb32d1e554aad1d2daf8aa91ec311ebb2aacb9f8c32ac5bd6c5bb8c608c950b2e7a2acc326c969565bb8ccb92957296ab2ae6597ac327e47adc6591ebba185b4912f67e294b9276aec31123293a6589d2e4ee47aec668a52e68ab7153589731dc6b20d7250b4e3f2119686a569b8953048aa1ac928721af866986cb979379f8c32436d24261976eb16296a7f1d8fd042fa6e3f8c325460cf63e4793daf95f183594f52f9691d17a52972c30c19e92ab7878ad294bd5045596e52b24c111ea08b76497a52ae64223c2ed1e97cdc5e96e5dd0e9719)
(br 135
(k 8 14 0x119066cde4e8aa3a94a324dd19b5875c66ba990cfb58cfaea2c4de52295431733d908ad22432cb393cde2214632cbdbcad71d2e632b5096acccb90a520b990cd52d4f6865e458b8cc896b7327e31916892e628d13112531d8f859c9d3b15594a5b591326c8b994c766e10647c47d0c9f672868f91e63085446b2264ca24499479724eacc2f642264f24a8b943a2e32c31224d8ad66a3a5188f20c27a6d6e1595c8265228f2e64ec90935caf4cd59891252cd475960914556251a3c8326c8f8a1a3cc64f19611e4dd0ccb27d9c888993892722359475621628f058a234747a6e8fb8d1b2e522b30472d49e8a93d5ea2d8725)
(br 103
(k 8 18 0x4dc7323ca5aa2a492b4deb29795930aa9a5741a294125e9bd665b2510247c5426d498695127693d054992b2455d4b9b8264c9958898f87796c348f11395a742656aac8b55063b379f92544c1b557244955895a5bb8c648fe26db238ccb26d22ab84ab2c39c4d6b37137348a63f92a8f09b44d25b3a3e479599ba764e13b2b50e2a2ea66a97370fb1f8dc44b38ee47a4e97a3e23c9d6c88f4452247c338a123d67b7ab3274be4a49c93a3a611bc525626cb0e82524893646c89fac6267323e25b1f4ad6250a1c27656a511288942915a92710e6194b1f45c841a4815a93a4754a2249b0ce38a0c8f14d4450644512b52d65bd04418824da2c8dc956226c7d29592474c915a5ac4489a4e176b25b92744e22b14c92d4552516b1d54ca41875734c4f6af2d0acd868b4b46e6e4ec4cb0d1d8fa5f19)
(k 8 14 0x1538f89daf91f270b3c85295acfc938b9af85c93b278f9270bd8ea1ab99f85ed2c5c97a65c9d1eb32be9f93f659671fd5f4fe8611b92aba5f1195cacca08cd254fa459de3ebb28252e4a1dcfe11da0cae7e47aac12a90cae4e2ca65a1ab321a59a2c5aeaf2b9b895c9c4356649e57373f89dcac5f15d2236795c9c5a94130eb22d42e536959c7418e896a6d2b86cde7e52d4716290ace659c64fe7b2728a939114a63a2c495b7a7f3747888cfca3ade968a33e957a1d143ea873b252888c990b349da8aa513ba0a1a121a2d063292ae46196a38e820fac34945192a6696341a28cd96c746692a4a46692b418e8c992861a4a5adbc959c67d14a6790c9e3eb7))))
(br 71
(br 91
(k 8 15 0xa1c3d170aa4f54b1b23fa1e99ac4d252cfb4f1679992d9f9338b94f50d194f439cde1f59192275b2485634528613e9e1375b27b4f27b438788cd3e2e12ac92a44a90e9913254943254366eeb296ac9622642d4a655a1c9b6899213a689424ca1c3fac51f14b2c4956187312a55ad50f37888872c53d8a8b34f443c7e43270b54392616a874853626c95689591fc43a3288ad44deb2a5a7ad322d3216a42a1d422549b89faeceb5d54b566823449e8aa1d521fcbb2a4939119b93c3f9176d1375d91654d051558c748c87f1cceb1192127e87255a61114a63b3710e4aa43191330d23a4653258cf49e4857aa517a8a824e7b1f4dc79698103192ecf4509e456d1f39c84879a639a1d0a5050d45443c6499c853a23279129464d18ea1d5223e6b1e449e928fac516b9)
(br 103
(k 8 12 0x14f59ca7ace872669f94b23333accdcb39199b86b26ea32c29521d0d4854b4509fd9ca5cdd7607da5b9c9fa1d3751c4ca2a7e8f90e176a5d153347c5dcfece52ca1ccdce18a59d2ca588b59e6622cb3968a0b668b6f2668d9fc2154b2ee225254168a533f9bc74a5967438691fd622d47f2ec8b4a833ac448a563e14c692549f9667f8994b4bc4ca1cb10d23fc4443922d12260fea2a6c9158b264a2ce4cd2fa7ac49aa53134f62a21c3fac4952b2a593758b642c4d22c53d3f92ad12b252ca63a38d3d28a618a15ac4c3268a22cd34ac7e4327)
(br 115
(k 7 12 0x16a54c9d3314f8ea4e5884293c5b26e89a8d7246d270b633aa4998c23ea143ea2d8a49d96196a1c857aab242b79152d47922a90a4496a149e314c93394327b4b0f2588be2c69e4390ca299e1e514ab03629a9e4f61e4f156628a9215926597a67938c90a2ac5925ec9c3e94b4b1456497b0f458c92e43a93b0f1925ed2d46b3)
(k 8 14 0x59e334f08ba3a322f67a115a3ac48890a8717b3d10f19a78ac90a5ec5ca7ab347a18bd17a45acf1925a4297b1d0954591d566ce9fc466e59c5892a8b12a58cdc45ace9fd1c13c4889e73b38739fa1e3ec31a651c8727f3710f1f61a8c4744cc9d6a475520a1c5c778ccf48cc849552b2ca5a86516eeaf8de978c5514a5c7492a32b92b22334f8ea8a75d9cee46c689861bbac6728c688a35c8912158767438a588e43d64acae545a39594a45254a4c94f56586a294f5cc65110d9a590a54c766e5645ec84565332f21c4b4fea2a5e43ac4438875892b1f11d68a4294cf4365298e88b88cde4eb3))))
(br 103
(br 77
(k 8 13 0x143276a346c9e93d9da662de870f1868e8cd28c9ed5d761418caaebba289ec64c3335451a2929871d87892a1aa2a3b753353d8d9591418d98628db31d1b34599cdc14995d5d462deabaee8a4748cced252c4cd4f63659cc38fe4f50dab9dc22f364670eb72eaaca7a4a59b3799d3c68a2a5151b2a24ae82d18e9415248ed648ed3c51cac28e3a8d93b96c341ccbb28e6e28d0f1388859d763f95b2b76751c34476aea0cdc20d3751cad3d9491d44cc3257414ce433f1b22c54929e8993543b64a08b3acb464a1cd41544d98e87193b5921d132279d0a1554b3ac93f2ce267f0bb1ceb23ea5a95a2695889591818ed9d134f652143852aa598bb22d423b25689d664327)
(br 69
(k 7 13 0x111599a2990eea915268a5451a842350e5192a509f48d84f2a51551a448a94f928a7b25591e499888b12a44188351a66521131f90b34ab8b343895a1e3e1662bd5c871de9e1626b0858788715e96b309125562779bb0c23eb7358b7418d129e30e6e8d93b1126e9eca45ac8567270b7598ee8fa56a1888b8c73257298e839c744f63696a673b0b348903458c91b515338688c92aa2c7d434ae42a5)
(br 81
(k 7 13 0x1221fa371d10ea529e92832b649bc6ccd137a5a7f13439130d91e4a0aa4ca86c74fa2647d48871ca51b0fb0d0de3fa754ab31378e90d2754a295c628a879452d19ca2a1e7d8f9378997c16f0e69a968791f15eae2956e27f1f738364fb1d16aa528a9fc4c95b0e6e6b132378fa1ce7d21e3a47c95a3eb739c5a8fa87528378d943cfe2683)
(k 8 15 0xb132cd313b0f13a2b4af571225694a77132275b26892b44c4b63e4f1fd63271224a84e92b11ac90220c9389e4367e95a649111f398fe955a91b23e1dd2547d32589a28c9cc9f9fd5a870e34393a14b295149d3387b243450b54a933291323da74a2a6e4dd3d9493b0f938870a1378f655cee678d9371dc97a1c8ec6c223139b93743cfc1f6be8790644c8e345412b2b5475259b9114a57b46e9f273facc286961fd2a46ca1254a924a495a20739ba3699274958893d94a4327438b1059aa653410e64193a4ac45216692b137aca964aceccd13d39c7488a530d16a99c848e8a9a2c654ab703ea94b33b80faa59b9dc52acc9b89593c4cfe282cd1424e92a7d3d85893768a543ea949d2368691d3baa50ebb))))
(br 91
(br 143
(k 8 14 0x51ca51b2423ea7487a7f4f2de90a1e4867f3b2ba274a33997745058d164a183355351b2caaea6aa6cfe2253c4469e9dcfd2d13f2ed8292d16825152da88b15a44a906c990b344d5514c854d064a90892a649d2ae5aa42956189d2849b96266a644ca5468a23251432143c9c939279e8bb49d2a518a2a1f75254fa1424a953271464add42664e546ea49eceb1132589433d438992a428e9aa2ac5111275152d4c858cfd534112d4c94154d459b1d29287aa2938b1545491a651d068a24ca90b194d449ed2428e7e24ca9a2d063a2933f5161a28aa312687aa2a2cf63228a9321a9d28642b929227b574ae5225b2986894a648723aa4ac43fab6a314695888a2a5aa31a2a8cf4958c8d92e45cdd46196a8ba0c93a8a5cd2642a5)
(br 135
(k 8 13 0xb932c50e4256d43aca6c29eadd2e528d84554594a6b4f5c8a7cd53ab3054b35962ab591d74332ca1a8b5b4d94529f1b2b219a51d3e6aa3a8aa1ae49d59c9494aaa5084f252c528555ad85d59492d6c49652304d1546334f5984c99329275456583988b41966b90a5a98832cd7319153bfa9f51a1cf418a8b2229fa8e9e344a174d3f1431722ce647466c46ca24f114944c9924452594b3450a3219b5319b3f88a4b5923292cf5364949288b23e9c8d93b6509d9389b2949d27aa2ae632284bd92858952650b145ae63b4f59894b343f936954f59737)
(br 63
(k 7 13 0x4fd254f51d50c2eecd0bd39a967f2b286514529873395c5c286b258a2a21c95334b18e95513ab3286421677f0a12cd0e669634f9286b554a127ea7ace7b271d6476665645aeb31d4964e187331832721ab332cac946e3b78cd68d2b14d4546c8ec9c33666a2b2c8ea36a2acc8db8e9e27b29167411869ed24566824aea2a4c3493a3a33428c95618c352d64ee0ad4cb35965251d59c467f37)
(br 159
(k 7 13 0x2775b23b4f2531722f4317753d9a5c94a1576753c5597c2764243962732ce50b4e4f2b2d25c992a8a922d2a5c76533d142688a360962604ab9a7712c432eb2b3e14b3de465cf652565672eb792b36da0850db261d653d52e92304649834154464d261a52c51b34b2a9a34ca395933969654ac9998b2d61d643669a9aa8226c59a8cbb0ee65b4eb2a4c7452cb16c85892a9b5ac9e2337)
(k 8 14 0x1c62b2870a139917211a69595c9c3aeb25192a719963651138ccb2363bb3896a8aa35988ead50d6bc6cbac6ca3292aca86acd16254a312a51cce5737196959459bc5c66a3a4951da58589172b19acb9985cc950d4768a116718cd52d3d17c6f3b8b13354b4f4759465f1bd671b12bab8cd19a2314d2b279873788ed653d3353633597332969ea1a92a3b459b8a0c6d4b2828cd162e564a4aa268a22a589aa8ed92d6b287222cd2c4beaaa476832b037a2eae998cb5a843d64cd16650ac64a18a50967598ecdc8aa3aa8a92314b394cf64f4f)))))
(br 89
(k 8 13 0x93515151172726ea58ab2764e5d94552c418ab4dc9e9e5f10a5d87b20e4f1f09d4289b9397651cfc2647d26e524ec3c4a8fa255365c86912743d169b1467d2e53253d3f2ed0f22d26484485769b1467d4690d2754a6f1275d88b2ee960f245976495454549f4b0f289962378eb22c9f27a7890aec90c9e3e1f49b5144295251ae4629969d8789d2ac9ebad0f2ecada8aa39f9dc9ba4e276a9aec94973278f8a3176305474529647d763451727a7937304c51372accf2727abb1119ba1a9ea8e7e18aa29940987e51ae61e87)
(k 8 15 0x1cd270a11f64e7f08e9fe7e99a4c19d262950e284fe24c7f21d9624ca321c2b49d92a2e3e88c49d163f90e3b09e5324e2c68b73127a7abe9f8a53fcdccb3b85190e65a8627b151b345a79374f67e6f2829294f4597c1f50d9b95345e867f4daec52e264d99622cbb3b893a0c99a963ae4e7724e870bb9394b24a8aa3a94c9d332ecce2ed0e5fa7865937371374f1279597c9ba7a95a1c4a50d4466e2e527959de7e1772d46c9eaae4968e9bc9cad996a1a6f6f07d93899cad434191b4d9336584cd9ab12ecbd32cef5f13dad8b14f6861dc9eb2e6e0fb5916a66a7a43c75452ab2795cfcfeab))))))))
(br 136
(br 143
(br 83
(k 7 13 0xb19dd2ca3c9c524891063454f2248da5a6586265633f27e5696a6d9695248927e99588a4d3444962871416095a51cec938959d96b2066a9961949224995ec6c23cad4894246cb32b5329d2761fc7925532265b65eb1c5294b102c32f5821825e9f429f3f27d8663b34a54c88960451932cd2956329)
(k 8 15 0x113292c4ad1dc9fa824e8691827d94acc1ee523253abb058a1d8655c871dd4649c871dd66252b373a3c4c91e5e88f5288f5a9431869d26b1b4a5662ccc3519ce971666d96b50ca32658622562163350c92c54661d19a0a8651d5797d2c21d7a21566569632171843aae93b0cd32ec2c67e266830d0b1abb8d1e2d4ad132b3192b1162bb4e8bb0823eacc3d97a73a1c526969fd5c5e992588cd43d32972ae9f8c334e929dc9e529f0b115a5996a2257a978d8939264b93e9994b5c36d2f256ba4bc954b99a2ce8736c94932cd27695938913448b18248b0ca499341909435045255a5994a15c47a748924d3210ead2548f2252224cb52b582c3282b9a86db08f5287b44c7723d762aa5d59566c90995089956af69614a14b4956966c32325255b411666095a47ad4498ad478649ce9359a667ec7))
(br 137
(k 8 12 0x2524653a13a9faf94ba788f4a59229f2960acc4587f5896a132b166827d3c589129f1067f0b1a194f9aa3d82ab07fa19434cd1e28647d2d33ab94d4d423e973393842aac19d43558895e9fc99ad6ab93533a869fa38ab4d55551c2ae5b43978b5112568a1304ad9996a19d430ee59cbcaed5d32ab3244caf67ec70ab97866d5d3e13f7359c5dd86be4bd532a697d566a49d571564596b5f16fab96d586bf334d69a056aae662aea32f11e27e6757a185e96226557270ad55cce8ed7)
(br 140
(k 8 13 0x25b434cc564a34793f5712da18acd0e675f0539675d4a8a1a9d9b4f025d4666cd69e2cc5395d5cc64b8d5359cd696324c32dc59d4666cb466a9735a185bacc61a9e770f11e53d4e1769b12d4d5825da9c306ba50d76b3738aba8299324b312946d82a7047cd69ea1c3d6e27551095559b6a711e2ed660854c92aab36d4f4363cfc21d66296b350d1e4b82951f43151b38a52ae86b3638951824c84e95a993ca7e2654ab329625d662968652d1ba7a3d6f2f0a5978e727c4fadd825054357d0f0f243d5c5a8f221e8dadcab2b59b4f0851d4935b89355cbd3239c9f29443aad22d7)
(br 146
(k 8 14 0x52c52efeb7d0c67d3eb7ccc0bbdcd66b3cd69623cacd4c9da1c3c2cc96d0d3e2cc59d6cac947434789ad2ca594666d0e1e36c4fb345be669da87596bd5c998ad26ea621e7f16e9f10eb3a3d66099225867f186c12923c932b3132d7538c717aa72b2b77186cab34d4d453ceeb727136539ae29c9b39cadc9c55b5d3e38cd7b789729c810c359a761f470fa59859a5c30536b729e6aa389d2f4c92de86304a38aba5cd54121ea8a9743166478cd53ccdce18250adca717aa5ab27914edb132cd938a13044a532db08a9916ca52b736eb279252cd6bd3c2f4ad4f89723d66a189f2b41e4dba7a868f1324e9569488f2ac60ca4fa668c1286b2b35b82451f4316e5599a48acd8e122bd2dc48959508934caadaf2f)
(k 8 13 0x11f4f12d23d3fad8a0c8529a7976b325225299669761fc8f16a2acc360d9c2653e2d68db0e7e4fd1f5b0b1296aab0e7e55e66a3d3e4ea70a73f8adacc9b4f92d4cd1e585215454d0b16194b60d2547a79ce0a793d3ca793673d6e7eb71474fd4e51c5268e47abf7359b1c4cc4fcec27d6f99d264e4cd3baf858ccc588bf5f276112b199a7c2c666a0a3eae2c46083c8feb324d6e9f2676f1835fa38b148458d3466d44608beae6b199d24b9a674716e4fced41a7b5c5596a4b5662aca72dd9a5d96f57c8f2cc5396747156478915994f3f638bd23c4794e4bcb44792e53cd4afb1ca391e14a8f13252acd8e1334b57452d0427e974f5bcbdc743)))))
(br 151
(br 144
(k 7 10 0x11ec727652e822f53ba7adc1c6d9157354088323c9dacd924689f50c5c98250b5c5ad555bacd7b2505baadb250d4f16e63acd9235cb70b35b9aed95268252c644795a14a8f3045eab58e15a50af4a50ada0a9eb16b8449a2c1145a390e2e5294ba8c8b98e8f18668ab53f1f)
(br 140
(br 91
(k 8 12 0x254a548cb39b6a3099a19615458b2a367277433e8c10993eab36127f41628aca64a54ab8c34951504fa306b2528a49cd652d44cb4d239b8ab5245c94b2d14ad9a18608fe9313e4b94a2e47d294ba3cb64559869192669d5ca898349a7a3c4e9264f85655281a084e93e21d26819a8c11b2aba76564cd49aa51a3329aabb41544b92a246e82a9528558e6919dc52a148ba4d32d72526485ca64c9294649c6c21324fca4d91924693293608a93644693293a889921c5855b54676a7ca44c94f564ba6d90e8f4fc6c93254a9682b3)
(k 7 13 0xb3acc529333750c2355a23d72608931268f126b34cb1cb390e8fa2e23e8f63a7c4788f27d0f45d3297182a08d72cd262944b93e99968c727e3e2946b92e4f88f63a6692db0775985da742154b2e51ea51824a51e4cacd8e55d1f0a547b1d174f8b347c47c5c47966c74bb244b89aa4652840922a0ae448ad4ba43a3cad0cd3b90a2cd1333526996b89325aabc4c9b9dc24d3260acd8eab))
(br 138
(k 6 10 0x5e932a189116eb99b89ea869badc9b96647b1d9213264956c768d045c98e192c768d445b98e11eb7a7847aa5ae13261345668989735cc7132648cd54962505512c572b79b8d731e8729)
(k 8 14 0x810c11025591ea15b986991424c88f244c12862e9db242ad224d592326b22b69a2acc968d4455a6ab4893d3ce34cab252d27548b09c653d6161828e9e71a3d56810a147aaa0c52ea3d5661a645169e2d6aaae55a52c3e90345b0af5b21568f2768ba7c9b96b55566515574b51eb72aa47b1d9219255b1da341050a82b730d32585415e8aca9a992974160855a65a21325ec3c555660baab47adcb89565ea76c764d24b09174f8ab6b8d111ec93058e15d185673b0cdaed5d4928671b3255ed34117aa4d44aba7638e92c15b8c91af571af49172bd8789d97ac919254a0435c5eade9e2a70b410bd549926cd44719129e8d7a7b068a2acc713e4796159ade6729))))
(br 161
(br 135
(k 8 13 0x58889112e35ea9c4b53b2f54e28d2ec328e738a3494ad4b947294b953acc2b54ad7172bc8b95a459b269e6182e69eb1a8abd92adc132a69e64a90d646494b688e390a2a132c32dcbd2b2305325eae2c992d24b7a9628cb78e8d93449e946c992a2b5114e295660994b91e4facd921c633d5c5c55f26467ab9712666e8f2e2af8854ca76a70998d94697618b2ab2c1545832b26c97228dc442a5a991526b8c32a34f59ced6f19)
(br 107
(k 7 11 0xacc951509b4f52560d04a4ac29ea365b89b4f46c971505515c9834f92a2b29092cf6feaf93d24a9f5bc60d7e8e21453a82c1282ad8f8a116e60af53b2b26ca6a2e5695ec942c58256c7e9f2103ca05825691a27c9b2b47944d322048d0ad8f90a996d94a26e8f53d1b2b5565fd6f14bb7cdc2cd3f5711ea2a42283216c8994289f9dd3d6f19)
(br 143
(k 8 13 0x589bc7f23c5687d282c1494ad41aec324de4b91e1bc8f60973344a5a8b4f4f64a56acc51a4a569761331928ac112d68a9e9ec94ad598ad1732da38719666723a8c8b36092d9295a57ab9194846493242c94ad4ba7c509663251e34532214b3132970b573abe8f8d8b328452c7335a7d8214a12eb95257b210999aa831956b1c9e95a47496a3b41525a23044f5471d28b259488f1ec2857b2527a508a5d3d3d589a2a3102589455eb043c860af512a4ab6422949a894dad354fb04a314a28db69914a4cab632a7)
(br 99
(k 7 12 0x4947f0ff132cc4cd323aade4852d4f6fe8f13e1d46f2bb332976f25aa5dfd1f571194f51f5f1132ecac92a89dfcfe1ce50a6468993711b7291422b76e5ddbc50532476e2a6860d2e537f479412b26db04adafcdc5eaa229cb3a092529cb3a48852dcad2bac14f85b98256c8515b78ad306bf472928c91943702b7aba29c8f0bd53a7e962324f70285132cd5763652496a925c4ababc656e4655b3f)
(br 91
(k 7 12 0x9293237d3c3e8be464df3f16a9193f24a8cd3ce69f17f51cfe4f49eca45491d4d583199f92121b291359fc669ea705c93b2524a8cd5d474f89ec84a887990c9519a783269e53c650d9facc496de1fefe1b7255bc4f6977fab8730db92d5c97a7a3c6d88aa5b7f3f8278aa5290cc31929492c6daeca59b6619776f14b4b6e625b1d4553636e3256dfd1e6bc5ad5c9696aa72b2a4c74a8c367f37)
(k 8 13 0x14f372533d166558bea6aa3a9e7b210992344ca7d664d559558752acb5945aca654f1908f4b53f9487d504a716655b45130bba79a22f54f3d908bb44ca0cdd3d8e8a7cd53d29f454b45d9361bd662654f3f8ca8c4788326a52a3d561b77f2528ccfd4f1b2ce36eae52d331195994f5751d3e61c96d1ca5d5c2b34baba3c8da8e9b9fefe1929aaaea3a7c90a3ca38fe146814d51eab2eede1566717a51983871466091f6f0ab4794156566344c153d2c265662ad1e2654f331925ea9b45a7c94469322fea3aaeb7a7c8f53e4aad))))))
(br 166
(br 144
(k 8 18 0x5e94258a9cc34fc2848f1630f538ab2848f6bd3d0d252a48bd4a4a528c7b23d726c85ca92a750858a9da31f13a24f4f4fd6250893d3d7208ba4ec5554d7a784bd3ee6bd1534a69ee729f3b14a94d24a79ce9d8d7a4ac44cd720b153d3d414ce92a19eadc28ea7da529b9a7617a85167619a299c9cbba48bd17ab9a9f33266a7a2c55b4626129a7b5cc7868b12da790d266a8b290d2a2adad9252b91625ed263ec118b29ed75cd7a35e76172bd21e6bac6924b5598985894a5ea9c35d625e94a730bd9ea7cb8a822f541ccd3c5eb6457d41a7d263ead1b216eb93653a488c192253b0cab0a7b6cab29e93b0d722dcc36cd05021e453c6950d651a1ce8f94fd4b7243c5b946b4d3d8a43d1f2e2b4d3c9f9eaa2b914f27e7a6294260d24204d225cad0d27920572a2b657b25)
(br 148
(k 8 14 0x688b5d2cdb5666e3456189836c53a91c5613467a56692c1071ac34b565824fcd336549588775855243c9f4fcb1166a99eadc5ea3627d1fa5a8a2f6c2605695154ba091fa88a0aa2b0d2c58503596c8db2dcab26f6128aa5d048fd455222e9f2ae9bdbc132b317aa7bda4614f4b5a93f0f14bb99c652e7b1f0a96d946668a336ccd8d8cd99913a2d3d822acc368c949ba6613fa5aa4a0aa2b90beac34fa4a96999499fac56e28d1336c9f8a736cb18fd2d830d)
(k 8 13 0x91adc93a3e48a6447d835124e1373791d641622d56d55d4260cdeb228cb118359a4c74586ce0ea156b742a8435d6e61a043a90ac110f60cd4609231dac9455645e98623d1f43d2c8fa8ea32513257d3747d5247e922ae8ba4e9f0996d97a61c7c6691fa5dbc519276dd3e4a28c8fa7f4b152a4ac61a2f2b3cdc23d1fa294638c8b9ce8f47e97256cd042974160810a4eaa3595994e9923444ca34c91ab7a9eab2a28b9415258e11b415454ec3929251ce92d4454d0427aab30d8292d263ad1)))
(br 146
(br 100
(br 79
(k 7 10 0x991473b1334ed67570bb24d674f18f4711e56d368982e8f28fa7c5c53d1e4d94527a9ad3d4759c3ca7a2659c9c6894b6094f4ec275474549c93cb682276a390929226669b699a88912748f214c12966da66931f)
(k 8 13 0x5ca6e41936a32dea7a3ebb07d4dd45a7887a6487a8cee28c852269937acc51875085234ea94a6c3ca6493598a930c3caccb88913a93794a8e1e8f2264dcb35bcfe26e9b2ecb32851e132b3242a8a92a11769d8fb1c9b9c6143372ccfe0949ceb6b3252acaa337878a10f25161e938a9a8e6eb324e4dd272f840b147d554a137894acca187a6c9ba4ee3a793715235cf4508ba35c842158252d3d94893b0692909e51eb724e59a269b9373f93724e9bdbd1e23c544a15bcdc293215bc9c908f24d90a4c9462cca32dd1ee7a783987347adcc311ea3306244ea4857a4c87194ace1e30c4851eb32ec87a8e3e97))
(br 94
(k 8 15 0x5844cb0444ca3489725163b5123ea59375194b4f48fa9edb28d834113e505325050a8994623e1e49959c7444d32559a4a5946899f46d94f8991f1af4f43e969ed158213ed73146928252f027d23e3f93f1d29e29e3e3061e3062f455486b8fea7cf54527a8da66a291b4cc51d15037114ba793f611b6a5947512969ed0573291475149f47c518e7422dcad3496151502102b70d240ab4a39a90f2771f10f42851c7d0f4badf47b896f1471f14e6b9ced4a9239ed34f27e82267555244fd145b82aa9726cd2b9569473510a40d05b25146c9e43e9b2895a5496089f47c44ad228d73715054321)
(br 160
(k 8 14 0x60c7c539fc8f16a5c98251a3a28d02306529f2e243a3a1834b949211834b21ca33aa4c306b2126a7668b3182a7a58c116660a9d4699051ca502514a5957a2e04a5a8b69544a7926a4c6532508132a78fa6e8bca5524a44fa0454a3428dce6393e9960b6c59a6e719214b5271c76f3f8db48449d0e90dbc8ba6e93dfd1e1236bd5d4714e71c5c4ed67274f894b6c264a9948e760a76cd28c2853b4091b21a7adc5b9ae639271ce63dbcfe1ce93c848b9ce9ba4e49cd739ede8728d1e276e72df1718e73d1c5388f59c9d3e4648db048123473ca46895266cf4276c12845d88523d8a60b650246c84a3a7aac1b68fa78990ee27d26b93054e29cc7a38a5a1c52d1f1751c60a5aa2d5c5c94b60b1c971295c8a5a6582a78f915545459b84f94ed116ed911f4f96e53b064ec3)
(br 148
(k 8 15 0x4294628d3eb909e52eae31cbb0ea4690ab34f849d2caca968153946c116a51860d6460a26aca4d66314b3081ac926c153a6428ea226ca34085150255d49b091fa8ae532265611262b74552d378fa055154859a4c9b23e87a7c4cd3e4d946811334f946750932153623d665191f4fa6582db0612346d946334c299b089e94baca8a169acccd45b894b4cec2b90db6298e4ed450ba9ada4615c9b29913b6ba6ea9408a7a6e152939e854cf6930f06da6c73a1eb311b61a7893364e70b387d251e2ccb5166a74fd2c59a9e9bccc87840df48da7d158255c6d99b4f4dea2b70b9aff4b5989f0f226566b725ca7a78438ee9f25c60b1c60a9e3e53d4b0c1346af3d183458b8b71574ed6e9928c97276a79bb0c9e9468993e23c9f545ae3353d11ea335e9e14f60d2cb8983454f62e3344796ea34f66eab)
(br 142
(k 6 12 0x24c854ec751269da34538c11c4a590e51a05515b95661a641853d5456ea92ae5a582a28509234ba494530491156a1ac94751533a8b6411a8f2656627c8f18f6f558a3d444cd2586d1)
(k 8 14 0xe726f2d1726398a61a043fa2e87a764294f43d262a395235cec127655986910891d69230c99a6ee7a8b444cd374ecc13156628d561e487314ca8eaa15444ef5a26c8f38f2a1c67928ceac15b91743d86d91594e922a8827cab479715649b5b9472108f2ddb3515c9495451913e3e9122ad232160847acca704f94eb92449d47b0c245663d88747aada245c8708f2b62e43a769f1211b25d21ca34788f4f83664239e268f28e9eab14647c934789353b0c5193b609524ec9db0642182a8d2c4f9364ec84a308747937596cadd025a55929e9d90f49c64546d227632d12a51a30ca793f3b5242de1e932a2a4956d109f61843ef2b0b0460d2421eb3515bb653335))))))
(br 171
(br 96
(k 8 16 0xd72caac97bb0ca4b58c368d2423ec24d9a3410a4ca51268c7cb0ab2a8c4c5aef635ea656e7ea88b5b469252cb51ae9f47c9b9af5fa0cf45655f45c9f08324ca35397687408932cca327cea5751d167354695d2bb291471d147414c88111340d6447a4c9fa9f3508ecf4875393f17226c75588527ca5a3c4fd4e5153f1f0fa8f93e2349921c9547c5c2350aaea96c76193d52caed649ea9643947351474118e55851d6cd740c744faca4fc5ad267a566ba146812d66a23cd72ce3a1f4b521682750a37390f22f4f499295051d42a646ca764ec71c5d265650a8d5b88f21e9f94b2ac994ee6e8badc59956c7226598b38fa7d931913f28c93a2ea793f4b16e63aac53e66a584f9266926692db9488731c4dd9a5188f53e96b7136b0a9edba088ed24a99664f838e92ada9f2745d374fd6e53ca4a4a9e9ba2e8fd05630d)
(k 8 15 0x13d4745594658c342ccd79eca41a33d8ea1b4914e6389eb5cc755894a829927ec71324792f0f618599ce9727ac764c648e8b3324b194941282a72ecb12922c541acb642c652a08c348e92c90b92a4b1948a4d2db3159b91d5449b9328ed64a5ab21ae5da3c59ab671a7c8aa4e99d3d3f588a0962aca3c9f2a2a0d3d3f54973162a0aa34f11e4ce9e9f93e9b5cca61a1ae9921e2a4ad1ae993cd2c5d4ad5c9533d10f4fcad5493f4ca1c9ba8c47a1e21f354b4f24392a5191d324b92a6b25746690e51cd4e3711ae719525c90f2528e9e69636487a7ea9438c94a9460c9a7b34a7a1f4b308a5b251d38d846b8d74f46ca1d1e19a9eb5d3e13264952cd28e9e324b92a4669b254a1c5c9526c9cea39fd0447949a794f23dce21d3d6b93d878a92eccd9fd4632b7))
(br 141
(k 8 14 0x1cea3334db29f3d0c99ec7453946588db28cb160c3464a7a14158b061a4f451962d927ac913f9eb463b490ad8ff7f073dfeb6a9a3c2ceb73f9eca4a085e6cf472cf5316e2f54e68d6ca9859d4e1ead8e7b3a8f7f17aa4cfc277174b8c15c4c917a9dc5d6e4a45892e66d05af4f9e82250a66b1c4a4bd428b1294bd3992966a9c2b57a528ad5894264a5e3f2116e9d869adcb359ea616ea9c3d1e5744b9334956e3e526de1cf5d54c73d6e7e28ac119aa327ea7b6c38952688b72aca2a05833d9493d24496d84a991eb795b8f9619fcd4b0ca54a0995c5b651a3cae821d4ec3adc7c29dce4dd8f5f06dd74e75398e5bcfc6d89eaadae36c90b5d6f4fa081333787a3c599ce2ce3e970b38f8ab9b95d9fb1c9b95b9f937a7add9319)
(k 8 16 0x49d5341169a5ca423cf64ece75397a34692516833744c11eab2cdce4cdae5bc9f23d3f638bb174895253513b40ca473a76a4ac44a53e51ebe9faf42862e61a66c99ec848ba1e2acc39b93b08f29dce63aacb730c5c91328c953e92d1cf35acca4a5a664b4e79ba771d27ea5d05024fd0f11f1711f37648a7ccc99cdd3f06bd14552466a94a82d922e55a52932ca851af3b469374fd0f4ec5965219b2d516b24ce3aa0941aeb9c5d66652d338eaba56445474a5d965a850a7ccdce29c918b88138cb923e1e934cc64524a5c5d4f14b3356f3f94929588d731e830d))))))))))
(br 121
(br 134
(br 76
(br 148
(br 142
(k 7 10 0x2aeb4cdcb1aa33b18a548a75baa245c47cddd74b16260a92a08d1acad219f2ba8cfc7799e55ccb19697182af8b951214a88a5abe7451e163e2c2a997ce44ed6e6585bd5ccb4088c982cb2bd3b6185bd5c66abddf33)
(br 92
(k 7 10 0x3442e87b36ac443d33409192dd4368a83690efa0845a6d626118a75485a08b7688b750cc558ce473a928f8e73bd1f43d8a47cabc3da216f3715eef47d9b512aea4a3e9d93e77848ddeaf4489b25cb7498a34bd4ec1)
(br 82
(k 6 10 0x334cf09b66a264a946c32c24d93f4ce86c91926792f254a361c6457a5e3daa2a90c3678a92ad2e5396ed1)
(br 172
(k 7 10 0x12d16e778a362ce48ba573f062cfd2d88a320bb2d54a046199a272c328677b343a3355228d3f16e8bbad8ab113f4d8c35b94b26ceb8c93fa1b441873f6793f2bdce53ccf2aeef8992d1d657cfe4633ccb30e1f51)
(k 8 14 0xc1182af2769b0968c9a23bd82b5a2252c9559d6ec3182a5a2a3465b1318a316228c8ef1d6b7609a3a913609747445863bc7f21e9b6789bddc9f9d62573799849b04b13461f4f2828a9234ceae95ced6e13ec52769ba56b73bc879ce77a6d4607b589513fa2488a5453d1358a228f0ea4285d2143a4a947192ef44a6d5e1fc73a6c4de9eb75584b902cb3446b23c58aa240946659560755e9b0690e81db2a742bcab1a6829554b342055228ca968897a76af25ec33ac77c4d82146c306db0441a78419dabc6dbac305de54c4f7a21c9528c9b06da5f4f4ed82af1b6ebd490f3ad3b28c224932267f6095188abc4daac6898240aa59a7d)))))
(br 140
(k 7 12 0x1491f4a4a45452769b0faa29454b522af292b914b0d29528d8628c6339c8f57c444b5a2489454b6c236d4b586a2584d12929164861a8e22a50a352dd6122b3a8d4b26651cbd863bd6353c9798ce723d5e0ef39ecea352c8bb6d2f5cd0487939183674a8e333c619d489315464e65e29ce322ec5a5c744eca399f2f8792315f2ba286195ecf3165a091619732f4ae2b59)
(br 136
(k 8 16 0x26c9badd9a61a7619acf8e867cec6199b37a4c6c2756ea1857b36a218247d9b5158861bbc77d7ca79598eadc57d0c8e94a2dd9a16f2b48eb351678cd30d132931b15967a8d8b3f11d30ccd2944b864a24a3b1abc544e229cfe46bac4b946578d23e8c56694b3f0c5669d7578f8a54de2e2dc5894f4738c5b8a34db3c30eda8e99ac58d8cd294334a58fd44e314ec5057d6451b34a59faaecf95ce42bcfe1ceaba8eaf4d8cd2bd6e5389badc2bd1b4d96ecf26e67d456230c61cfc6199a48c6c44d3f679dea362cb46194f4ed1d2bcc32956e204c34f94e1868eade6e4e4a0a72eb58e2e58c5895f4f14b3b47429d069bb0d9f33)
(br 104
(k 7 15 0x99d9446a7475145c494311a19cc91d54ac48e91754d7d5055911f5bc746523aac9725d23a8d589415648ede4acac4ea47ccf44852d0ca92353b391133368a2a71f48d2d12da2dc562246e70a7add9b1f33e822dccf494679632d19f23ac8b139c2a53922546126b76687728453a4d631f272459524bb3e3b51)
(k 8 14 0x12546d2d0afa78619da84bc8c28a98a4ccc5b0945567229123e47e2a44b044f91d27ca7b594510e7f2a48daa83fb0cb9152af27e7e58d4f162b3a973b77825db6a59626328ab1d5458a973f8b8b9152af9787793f5bb149da3e4fceeb129e6e2ac8aa66b71335b91b4cd373b0ab9fa6651b0c55d2d4fe3e2462a51495cfd9e30d454ee66af0ba47d15b2942a4ae593410668fa52dc4e233466986578c4b0af32da0959334a55088ba5ecd5148a87d44b2457986b686d1065d6689bd44fa5568b4113e5391f58912a8c75822fa6d2742794eab97450b242e8ea2576d575ad0af2ad9a750af58974d23050a16a42b147550d048f83b9131fa88b72be671d28e8ad657339)))))
(br 82
(br 92
(k 8 14 0x49ca499a7673cc45398668a6721131a7d24274d24c529524779a72130830d33779a7210ef34e434944834a3a664ce6226721a488428e99c84565134926731a69248fa6647499d3642326322ed339887716f3b12e93949c426731484f224cd21e4a32a5124a4d10bb2a513511333c8eb31ce88924cbb38974a4931485764863e10268d45494844e91d4854b538bf29d773199838aa26d9064991223a814bd4f0f26e77a5e2dcef4beae4c6923bd2f9dccc688bb98cfc7796f2194a142a4b71432dd637132450c763e1578ea9b1fa88b136c58d7d49a39575253b11d8fa9c8fa2e9f2de664ec50eaf172a25568654c7c8fade5339)
(br 80
(k 7 11 0x1d47913796a7f592674922444aa2d11764ed6a2933b53959688a6d2667210b11a479ac848533a6ac511a4cc434cea166a24488b29d3334c8ba66cd26731588a89d4468eab1225a223ea38b8e9e66b10b52ed9e8f95e8990ce445cef968a7277339094f2233ba4829eb6bb27ee31774717733988ab8fe908a1abe66b11d457a2672c9)
(br 100
(br 153
(k 7 11 0x53ddea1896ced458c9575c49da8f65989311df3b90853cec9dd1e93611374fe62a7a7645d1f538b16794357c445d8c3a794b26f5d48662a28a926cef9dd348f95f2a65e57d439b87755ca7a87474dd9e2769d5392f14f1f28a98c5d5f39)
(k 8 14 0x4ed2312d5da371717651cbd3f053e0e62a4c3cab88d1fc824c5454eebe12f3f418d13e8abc6d0f4ad164fce32576fa784b93b1b43caf53b3cc593faf9062bcfa5393f3bd0f27f17718579cf4f30ca72628cc5d775b2be57a9a565458c8a5e3569222c4cb42ee9a15ea9c4d148b95f3f9882c4bb6195f68d84538a72ed8668d36421cf1b23254cbca995758c5e721c697a36c30a787d3e9347025d86539a34d9094f2c49fc444fd86a7d36922249d276a7a8b1928a5195eabd7c2c55f431a2a99cc7c9f9611c54d878a7a2f613443da7f31549492bc526c32d187214fdde5854d15f2d29657ce53fa18a7d849dcb63329))
(br 84
(k 8 15 0x123c4d155923e99d344fd9e1633f8f8b799c7412f58d16be41a6645d2fac8cf09758aa31f16e67cce3b3912b679a651e2e53457a731d998af95faca9a4e63acf13a46ac424e3aa6ccda33109dd4451a5f31ce8bb1c499a2e30946c2344599315d944692063a21561acc649b8899d96123a41b44fa55ccb34cd1458d1a78cb24caf8b8934ed6a09d24d96585a266c3e9622f3116b3b151535a28b96b1d5243e9318babe7e58420907132bc2090657cee5a344b11129bd44a8b627111722f3f1bc37a7e7d989a2346960fabb51a5e85262a39172486a4ecaf388ef4fd17bcac62bccb4ed3b611d68e8a398d36664bc4120c49c753328e9f91d8b857d749734e5f6110624d3b8e95e99ac433cb74ce6e27c7b34d2b8fd467329)
(br 72
(k 6 8 0x33a8ec64a3d64aca428928e99861d269a4cccd34d492c35998ac46194758917718b4a933f0bfa4c863e4c49d2c53f26e579214f8cb30d4f1f0bf2c4cd98c5e6711)
(br 88
(br 156
(k 8 16 0x25d4d4748d14d468c29d2a25b8938eab25923a490e639d463f916890269d4419c48d298479c4611748dad88d8d49d234239c4fe2bc8b4a875987aba66532675b266952c8a3c5c69a2cb534f33348698745926671524f22d43f8c4790af2992a2ec4f3f92499933679cce323d131125ead8af96f4d113718f95f2dd43a39374bd4799c84998978fa6e17eaf959a7564895393651d3f4dc249131fa88a723a75c5c9d95f2b4cd6e14e346e644c7d3f4dcaac5e872914e5d9c6a889fc5e8e2af3728e6731)
(br 164
(k 6 9 0x4fc9994e5d0f244a5e58e67611869f8eb99d344594eac91b16b2f1d733b08b529c9da7e97b0c75cce9b2105fccca73caa23371246d214ce9b3116a2fc61cfe3e4fca3cde362fcb752c66cde6711)
(k 8 14 0x12d474a3916538cf20ca731a9fafe673114e99c8447c3d94f3b24c4594eaf186a3878578f36117d614b3510c3b99474d9095144477aae88a4c38aae888a71dce3d38ef1dabc3ba8e5b91153cec9da8e6629c5869e9dadca3a6e9b2cab0d0c14c57d6c7f248b351968ef2a3831515363a2555e99b4c578cd99d5c8ea6657cae7f2931223b610619ccbba6e2642266bb1366987fa89cca8d2c4fea3898891721ca728e9ba2e1cd4b53d0c5d99a9b09faeccd52ec2ef1763999b5194a244496113f57d34a6d46522b657e8f61073a24595a94e28e59ced864bda34d9089bc840ff234ad6a61a2f3f15e38ebea8cb62229a94d452122e539e66359)))
(k 8 15 0xb7273172629d9130f4bc25f292253953d1c87a5ee321e4beae8db3c34c7187a2e4e45f96a5b9fe3e25cb7718974e59e1c6679114ed3b2956742412b2a6ab6b2aa22253910f90a9e8e28d2f7189cd363f5f039a72a322c3991e97678774ec939494d51444d449f88951ce63f1d2629f93f4e62e4ecc32d51950e5e0e64b90b0f21e91a5e25ca395cfd9e4fd1743d2f71a0c988851554b4852f222a38c8a71375ed5126f43c6897a74939f946bf14eab2d49dade522d250e52bf2ac88ad51247c4ea3a948aa4ed124dd46bf2ac8f9d6a2a76b534e51ade7333)))))))
(br 70
(br 72
(k 8 14 0xc5a0a42c134450933628734ec441dc9339d622c6422743f98269ac6227928e999258a873286389831525eca1cca3a674b25e9a1468ba5ca73bc8aa664c54f25f3b9fabe8223f3f14f3388875133b0a62b114b2676d3bc9e2bcc239a74a0c5642c90fe4998a68862b063a3145fa762212f31136b311598a8aaf15e61a8d931914b28e7e1355131515608c15085398aaf11557d3d4515e4854b4bd4e29d46c318a538e78acc5924cd3725e4d9334bd5f3b15e4bd874f2cb45266a58e64ba2b311a6999314554e459e42e69fafe22591862bce75f9a630e426091f3bce78892563491ce699416893b29f4928e99a2b3164898b2632a9)
(br 84
(k 8 15 0x4c53927298ac43e9339887d604879cf31a588351849cc563291629b89f2c63e8bd048c9666097652c959994b948935893917667c64c1182b589f3796e40ca4fa166608bbb59746f151ba8bb33cb1b3a96b7176679632343c744fe82a5a56a2a764a51519d3b98917559ce304c912930895aae8298afc8ba1f4b4391928224d8234e63294a8c946499a2ec128464947326533129e9da8b41978c0a76759044949fb06829cd1424cb794c74929258b916175394954f3158abc595922bd622c4679631d2b6a399e22d634d9c843b44b2ac51da88c18d13daaf0f0de304fa45c548e8c9c0ce65313)
(br 80
(k 8 16 0x242689827345444676456624ec8acc53622b3148626c9282a69622669591fc08fac930458bac3aceea78ef998691f65e14f1f4bce795cec64a9a88cc55e3ac64a224ce9b3123699ced3622e68d345192b4951757b246048298ac626684c523f51092b18ece44cd2f649334be6221f4f1dce39d860a1c7d8e829982491339da62c91a5374903e983394449ca4288ced5e44492a2e2a8d23ece626758bb3063a89)
(br 96
(k 8 14 0x4996658a6c1f63a46e262233f75aaca30932162e9ba1e43d379d93b2ecb121e937588fa54a36193743c49c7c58c5e3ab70fa4ae8251e66454a4a3294912952ba33a8e5ba4e3e1631552c858795d22aa2d3c9da62a2d04aba8f339784e662a2a3ab144c948d28c91944512ab27e8aadeaaa54224695f8bf8f82d2ad0617c8b89a4e2eaf1668987d4c53946489578af51891abc0fb5794c4d5628cab0c29ca2ab10854ee668ba26bb0d2894dbbc2ee6245d0f618486765068b1f0b1a0cbd0f26247e8b17578c322c2c6ae3fa8aa5a7f178995b5448793f43e2f292725067e87c7e3a971418f911998a591199c66ca272a4c7ea28a889e04379025bc7450cef99cc6521366f22c8ca7317629172caa892f94c7cc5454fe13689c5d261873930234ca461a6624e2f1d1338f9de55c698bc45129f)
(br 88
(br 142
(k 6 10 0x445212a290a2455c98abe6633cef4beb618461d04d18f8224fead9a31f4fea3390ef25d5e0bb1fb5843c7c8b916af5b877408af21eeb26d272916b2dd1161a8221c9b2bd4e176491e51749)
(k 8 14 0x48541282444c2222c329a48682af1889d89756d2f89984bc9a231648688c4d3ae7111c810ae651c4493391119da9f49282146c34ed1543c4a911174b244bae52147132af3b14d949a2592228ba4a899c94fa489da26688ab16e248e3a72277328c8988ce488d26da41296446ba8a86d2770228e99d3642052252745795d454b26129aaee64a5a2aaeb324915e1b49d2c87f24d46520e750c9345eb64449329a6c99a52eb3c95d6744d1e4ada2a999752af6dc4b2457ae624d474d0b6c5e8e99c46721dd1114314c952495b3ca6c56c958793997abe9331092c7d8627e61594316055e9888fb0c8726cb0a62af9089339d213c91f1dd514491f56cafd1c4ecafa38893463e99dc49d8c3b98e724caf519134d031257814855f419c85798698dc498d969345))
(k 8 14 0x50451e729490499a2e4e69aa09334fd0f94cc497a42446964588acc5452cca5a1ea74b840a9643a42b711fa2a62bb4e8bf23d374ed111819da9e5bcbfb696f2fe8b1f518a31474f5145994e242b74e8a72cd164cc99c857616ce751cec538a74b8a72cd162ce9528a24e66bf247215d887a46e751cc53627f212da3ecbd0f45c9094733256439b69791f4ad332b73f888411a47d3891f4ad2f4553fa0d3c46571908891042ac655bc09115046195ba0a6721b694128299c84d24cd0f11294c84fb3b0e24cc8bb6c874bc495194eaca62904979c68247d4756cada3e9d24a61a26434508b93c731889d20a220ba928c441444b2243331259cc54d222adb21ca338cc55e1cc15dde9b12e45accb08d23ea8a56d1598888a629d23d8655d3f5162e4e5612ae9fc469eaf1459290f2bd8645a8e26c9))))))
(br 100
(br 92
(k 8 15 0x9d14987a3c21e77a7a56a72562257659abc94849ccd7e282491746195e7108b2be8eada5230caf2fe67393b947273294ce9e2674d4a4baa9b490af998e229d633944bbc1458fa0c8fa1c935191f4ac7d5786d174934b86d1d4499e4811f51624aa6cc41e47592a9b214a4a0b5a1e69a48531284eb394eadc43cbbad8308f29d1174b8891c6725d272753148baec8ba56a7a3917092d66630f8a93f29b0f0f24093ab721ec52429fa72ef949315948793977d243be62a7d5c48dde87cee669b2429c91fa29212c6b7ce48fd155e47d2123e47d5e47d7739516ae4a515a58a4aec8babe7e097a3cc422d364497f49879295951f29f571455fd26674322a99959624922444a52e892e8e22fa38a243aa767319)
(br 87
(br 72
(k 7 11 0x5bd3b24a1d5454fede9dd6c548898dd6f4ee960fec35048b45d624b52b4bd1753d1c465432e982292a0d7d439291938c549f9458ca2227f3b53d45a496f4549790c7c2c6ba18c8f4fc47a7f5d2784fa594f1369fcee2a3bd19515314ed5333)
(br 68
(k 7 13 0x28a30943395242a93934c44a392155e5287896a1f298ba46117634ed458f93948666ef1dea1981948551a622710fa1df636692553539ac8af8cfa19df39524348fb11a7822a9b394868a7f0bf36ca324a8bc4c99ced452293f45c99bbc9e1c489a42692723893388a427521e6f45a6c1f4c34ce76174411a4609f69eaca8b19)
(br 80
(k 7 11 0xa5a7f412831722f3311f3bd8c3ed641dee64cec21b71748c51a43334d93395cc44d8ee95a2f132669f91747d2f183152573fa094b43d3f4ce6251d132b68acad2f0fa66c7c97cce724cd1f4be934f23e4587d22a8ba792f27f1fa0895c84a39292b5389b22e673b)
(k 8 13 0x970c53f923a18531ddde5ba3c5ba1c53d1e47d0653a2c2994645d3347906184831ecc629c87a67173b9390a63f924611a5169b09328d060c6650c244c92774788788b2d90f4b9065d22e298c26508a3b84923d16754d9c49c98245c8b1bd33988550fe5d12665a08b28ab414c4c5113168e64b91e1161e92eb144d365d2262c5134991622d1e653888b02e9c662cf1fc9793143a9cfaa90348db3124933888acc853158451a421a667110fa0dab1dc862349242c6724e6221849c90511a086990f1424898cce221247d29e69185559ceb48a31249129464c361446ca2524cd3f52e6290924a0a4227f3153d3b99c443f8690d2631dd365b9df2522226741485113487d30898e249887563393a8191044ce7290cc4c09214e68a61302ac939989d46198a1bd9e4e5218f921999a69a9d))))
(br 97
(br 68
(k 6 10 0x711fe86970fe77a4288a4445e364561e999769b27477a22a4aac8c9197391987a8c87a5a3b89728caa1de8a47d111dd2209a1f8ee5d21cfaa7)
(br 72
(k 7 13 0x10f136c547c4bc5447a66459498788b7791b29290c3d3622c4da5e8628e8ad252147c95cfd33136afc6cfeb122e77aac8b9de1cd153f88f9fc678d8a5cc4e71cf3b242b2ab32d47e1e46c8fc3d2ea721e43d363151547e32a3)
(k 8 14 0x26c8b21ea190f4d88fce5253fa5c4da8ca2a66879462725d0c2751b52e7128290a5226ca728e7625f414a65a4a5218f8a321e9729ccb4ed1f60a041ce7721c55877539b5762c4ab3993f43ccd28639d3753936bb3f894a2a73cfd374bc368ff1727f1f1435894f0f4b84561eb329e71a564cceeb121e9b2ad164fc889cf372332f0b70f29ea2abe62a331f51a5448531c48e730290ceec24c4999a6225853921e9fa66cb2731f0cbb0a733b2369f898a9e9dadca799c448a5d49dd845067e99c46ca125254e44a61e99b2c1f4b6658999065b32c6924a4a4ce733b1414a67292c7cea51c87a66cb26234c44b68d24e68b1f146878b799cee9a9d)))
(br 137
(k 7 12 0x4e942bb2acc512e5d94687a6d432529caa4b2ab6a3839d36729493739ca3a52bf26294c3d361294d92297a1b442cc92aadde1b69b28cb387a2c24c9b5f90e5a545479395153f52c4daed2e52d171725aa5a7e4554b43e520dab4aaea2aec8b28e734f)
(br 72
(k 7 11 0x30499d8473a3f2526721444a38bf8aa3e99d2454853c3cef4dcec29e369fa5e4bd4d8793f8b853d6c3bd1643c54c6d4f656294b21e9faa41370f53a5e8e22c8da5e2c52f87a9c928e260c5e2a4dd3f2c4a32a487a3c8ba1ea73be6731)
(br 77
(br 157
(k 7 12 0x33cbf4fc39d1668a8c73a6e4dd4617ea39fcaca3883668a35141c662d951598d5eea4dece4dce351e431b1155754f459474a5a22637514994a63591a32153c3c2dca71de9e53ca7afe7e2a6a0adca7778b729e1f33)
(k 8 17 0x55c73d1d3725a51d27451459c9de9fa6f4f24a90a530f14152511928baa92bb3e9111dea139d17230b1969479c947889a136e53170e745a2e51a369fcac9ba1e5fa2e3b9214e549b689316e5fc453916e77d269ea2ccc5da7e45d295361e314e313fc194f65456362ee4695849826974c5222653c96d3a8e71b72d24ce2b1093589ce3d8e724d02389653eaa4888796591b43d269d0551d4e24088736cfaa11b88b0372e98a14cca790bb3c9d45f90e06f4d3c8e2a914d3c8d24e4ea9d0e2a10e896a2abb4fc9f91739eb68aacb1b0cd08b29d624ec54b2aa68ea6c3c548cd2a636519455dc8c51a369fcaf12246bb28c77ace2fe2e3155b9bc6c3e9a28b8d195cfc8b8fa2a44f194a1c55166889353c3c4794e2eca77784ec444ea4d7f3335891a574724a53d6c53a57154ce4331))
(k 8 15 0x45c9326258a7422c9323c7b5da844a845d3d42b308fa66bb2cd424e8bf2ccabaf9fc389164cc8b4183ca4d1e4a447ac5022523a9f5172528aa2c3a8fe6f4a9330de951dc99911b29214e4ea7d0aeaf94f99a3d3ab709dcceca165a29471b18b57c838d947572be41cfc8ad2cd8ac333a088fd3da129696e2c9fa0c9dcce52625594a4166b1a0ab25d2f258a537d9c9614943eab2a09742e933b0d948fa677da4aa4a79458ba4697917b19414952d4e545b785162ebbab88baec8ba59634951753e7e29f315261e45cbba8aa7ade6743)))))))
(br 88
(br 148
(br 92
(k 8 13 0x7905bd2559554f2449b49f873d24f226cc247ea2751334d89b2dcea9d1655274a34444ccea25453f4ce4a5d15e2dd2e4d93e2a2908f4613a84bb4c51b44ba5744595f511e58a5548aa67651d53a712a234cf2344e24493f545211e42bd36613a869916796293f43d212af334ed348e8d32e8a3628a34ed1f39c22c7a368c2af3a82e8c53bd5d3b0ee5fa571f39cf236ca8a9b4722e6894e5d4495d2ba7514f566ae51a4299d353b39)
(br 152
(k 7 13 0x62949535526994d51c5492e8b34426caf5492ea7ab8c31a2a9314b7a58499ce57d349dd86ba25cadd744093aa9a8c3c3894952d515764a28eac96ee724ca8952afb0814f0f4d95e5d15e652558315136578af619a239cb9a82932b6a1abe2e334c32be5e146c32a2d195cfc4191e7583bd251121e934ed366185bc3ca3d044d9c65fc8d5f33)
(br 142
(k 7 11 0x11722c87152348a73ca6c5acdb2de725ac81186b79fc7c669d61dd3629c5f94e5db59611df514089b6d9514cd2b47d6f3b2763ba3e97d2430916538976d89b23e26e2e7510f6191662a54a95b8591a44d9de8925453aa6b2af1de4fe3e47d2f286abc5d2125e95a2f3fb984bae625d5e2bc87abc5e960a99fc7c3892a148b254c5e820e65492eb51848b1024ba9e1e93)
(br 172
(k 7 12 0x4b4968bb9d22b251437595e225874d1a26799a618cd1d4a6a756e1e4b7136579747b6995716f4b4e53fa1861abccd778748a961968b59f859584b09e4aea5444441336faa6a2672c522e6891626e761cc9b89961535397583291229c5c4aa2c4aa9d5ea92767595e4dcef33e2615ecf27eabb9e565361f51)
(br 102
(k 7 13 0x4da22b095d9ce248ba6645b144788f2cd444798a08262a6ca0aaaaea7c8f2495d3135534892d45552ca04c6aba5872ab29614e401544ea9d2723288f2ccba5953a18441a2d02a91794d86d2930f1fe4a16e77a6ca7a3e661156996c6d1fceb1df33459e439ec21b6ca30c459a26dbe8ef4dd2514f779ce53d258fa2caac5cd12e96126668d44ea89)
(k 8 11 0x2747598662a541852a4e8eb40aa427495d4a92590af26ceb4584ac44a6a058630d3b92a24a1a22b588ad048adc460b0e9e5555d898a49259d2baa4c4490ae69fd3438a9244b05d6267552e35d50461d267618a2cc8f5bbac8893b5bb0c8fa5612a936293b778eb4ed6eaf12b4ddd661a265753910549224d19da6f5216abf0b745b14c118a679831312ba092bae93950e266243f21eef27ea4d769eaf2262d52557887a2cb54dcec27f4d576224084793a4dd3d3b5bb0f0269))))))
(br 156
(br 172
(k 6 10 0xc34fd37061abe8ee727ecf15152d577386795e51b0cb59f8689735156e6f2b22a55c9bc4475b44b9a3c5c30ca78a94fada8f2f)
(br 166
(k 8 15 0xd3811876d475310825cdf467a2f6b22e9336c8fa568badc45e62a295f5cd1c758c55c98624cdb2dd5e344c3ad96f6788730c8fabdc61731f4aea21731f4bc5cc5e8f7318a2c9724753116461ae4ea509312e53a4c48fc74c491f62d14f226c7954a8c30cb530702222b52bf793463a2fcd330c5f98721304d230d213468a34d5128e7508ac55ca24679c6344c1b68c3256af2decf186e31d695d4702186689831f38d518e95151d733f)
(br 160
(k 8 13 0x15534e0461a7675db4aeafa2e81fedaaec5cc3249852676d574d2cd23e99933c294f4dedb1d145579d68e8cd19b6d0d32ed151d3895b51c619d71f1ded394733bc866ceceb475432116e2dd47b68a18ea8a5157d12650c745d1c91d2c849c748e9749d54b448e8b2155a29748fc753f3491d4a9456b57d12b1d54b045148a8e97d474da6288f27c4ae3ea3a5ca3abcba174adadd473a86d2fa8eb1475509ad1d53ab9)
(k 8 14 0x25abaaaa89276aab0a4b575557026915e388af5095d5cd2a1c875254922849d254be8ea492fa390c51d48a89208d6b0cd36d13f28c8f26c9d6183f9c4a1274ae9a479458cf4de66574b6abba75cd3f8bb344ceea6b4539a2999d6daaecc433e268fa662e444973470f25cade2e28b472dea69789516a669e4b925a928f25c91245d6849b344989b4525496a8a9292a69226759173459a793022f222b068a891171064bc7cf247d2f45d12b92e899a5ecd03698b3b8fa6697ae6fb711579995767855d6a892aed12e2b98f8619a25cc7d1b9f94955e5e2274f4fc27c43986b7688c35c9831f4bcab9c717b9a961df331de28d2e61c7c4996f174bebe292af8b529eaf1f22250875de571abccc5bd6e6f1d))))
(br 164
(k 8 15 0x4ec5eceb4ed874748c5395b61cbd1d2dabe92f92d04998a3afcbb579d656e3a1d5724cc5d564ac973472dd874d13b30d1da692f47c9dbbc8ea549992aa9a0b049298230cba982a79d82ea44c1186a7d9425ccd61d668e38d47a6867d155151ce350434c8a45a5aa2c96460a7d74a9a69828a8a967d9429cc34dae6a7d6cafaaea7a7ee38d8a7d6d47978919479bdd4c10ef50cf24deea9289b9e583715044deba5d8a3495534d99cc49f869244cd0c34497ea7cfe3e28495244b516e8b262a716e2fc9b34d224dd3f44b0e3630ccf17f3f19a61cde6711)
(br 92
(k 8 12 0x13f4dd0f27e33525536665954da2c7c2769a5464b41125a8925a289fd463a1246194e5d25eada8ea8c96b26e4122af2e91556e76b1ab325a0899b4c8f891225599db0cd10732ee3e55e66a39d45bab6344c3a8a8e99a769b2112152d45a3a66115248c338e249f97599de6ca2ca26d4f38aea92ccc87d463a51d1522aa3c96824cd47544a8a66a39d429e9593eba4bce6a5b14a8897a38a3496669da68a589787a7f472ea92c542ea9a92d46b331)
(br 172
(k 8 14 0xa6952495135115e24829c8b57dd4ba11eaf2049d2849192861bbc5d9fe9a55d3f2bd5b16ee3089b0ef2509a347454d23bc4754e4592426e76969166894e5d0424594e6893b61d344899a34cb7a2a693371211e3d9a47797e69a442eb343a244cda8c95121a313116eb474f3211519ba8e48ce74dceba595b51cada8ed11223491247626c345e7e2831739c91a762be2f4728e62cfc545873796c44ae9258a90f0bb2d2eb15cc830e8e9752d159084bd1c4bb8d154892d45496adacc9245b8a7ad9c68ac843ab12baa4aa6d44619a666a44b238c4dd1c51e7e5862b1705dcb68e71a2b2528e718c58aa2c439d645536a73c84b72aba9249f86922ca745f3a5d27e665158785d96d854d08795e5d96c955331)
(k 8 16 0xeb2c292b3496a449fa66b2ac31d266ae8c1266714944d99a2d2ae9d95f2de5a5db88668ff5f19ab734c4ecc1aeb16ca5cca34969a55d3316e62cfe3b31026cba4ecc545246e28ec8428e45a285798669a684cd9b615543bd7b2ed14b0c76f23351d624c4b46a24b52130430ce630d2e911334fe9a4fea31d2ab8988a24a2945a697923e898e8929a49d0cd34902204389a4ba2bcca27f454ed1d4ab068222e53b148b9a29d22ea794e950af3059d13679244ba244919e58a45ca726f334a93ba90b9c8d47629132bc9199a899e4999c45fa44ba4cca3a67a74fc51e2f734a8d14cd3b7927657857d5ce726fa96278243d4f45cd1b988b29d46266af92d3409b9528a9697565b08579749d95e65255821764a39caf12275c6d4b4ce9b4109a3292a2a3799d9335452648cb757c7662a9))))))
(br 64
(br 148
(br 84
(k 7 12 0x161304550cf39c9ac5194b509238a741042088499a27adb08e2608b442a76ac93b4d87d28cc0d2d5975849194b09827d66df4879d60bc3e96d371c4609725da1cae1129294c45ec2929f48b208534948b29d8a29f5732d3b2769b3ac5ba76b99997426e628989317f5747dd74d0a74f96e4bd261270fa5959534accc4c1127415467e2acb724ccb13e5bcee671d)
(k 8 13 0x475130bf2d61e20e7e4c44fb36669d09f628975b8934d93314e68a676956499d445d9464bc94ba3bc5aa7c9726ce224c6297643cef49a6c49a8c9726e77a1e97921738c339d2b4cd2f9da3ea74290f4851f18a4daa227dde23ea73156f57a6ae41769b28d2626ca35590f47c87a4cab538bf47d0f23e87d448f9615461f191339ba5e8ba3f434f887d45431695461f194b853a6ca311326d764cd869f2adde24c7f2e4c30694d8c529d7261cec5d94e49bac24cba4ee2aaea9b310851deae22f3f43d268fc756ec1))
(k 8 15 0x1130f28c9129d262668d216469ac89b3ad12a118a26cef2f24d184f2575518c94d1a47d44b045a8b53cab25444fb14b527632911a2134c560834b46b2222b0a444d91f75875c7d86c18c89dd8424d3675b0552242b736c4b91951afc2fe762fe3f3311739eb655e8e4ee6627ca12a63ebb13b9992525f57a388da673b0bb4553e3ea70eea793695a66a38ef296b7608c18cb1422aba8ca4292919388b1a9f5747d3b60c55734127e879828890f5163239c5c952ef5d89fafc5b94f3b152cb0a7224c518aab36c935f8c54fd175b8932dddf57999790bb60d142a67e304b92a68b418f8a17186885dd150f60c641a73f68a324ed579991f5391f39d7662ae447d8239da289099dd5618c90f60aa6a31d))
(br 148
(br 92
(k 8 13 0x1e477a3243d36344bfa69154ceca16ec14863a8511d5b9de8c9f44bc8798a825a899c74989834d428c13cb14115655368249499d36624e461d36429d05fa1e77a6d8210a389151d1874d909a28914e266c14845910f4da326149851a6687a4c60a155221e2de669329c38dc453b05213c88c96e9329cfa36c7b26690a1e5192e57a7c4e5334855e29e1e29d464ba4cab44868a6d1927299a1ea9182909e425d6e77a327d10e4f8c1428f2c50975593e8934974144a59c67e8a8b71c45593a419c92f0945d13a41b485fa4c3e96aab3085bce54d1595a96e69c94449414e904224b5629a621d13619c4558bf49986a20bf4995661984719890f4cc6121f511a64da865bce5a21de39cef4d8c33456e8509b2dc413470a076fb390b7b4861e76a2710b75f8b7698b76894961d364275)
(k 8 16 0x1a42fc34a1e3a27c9b9d943899d469a320c22cb349fa1f310e2248b27d3aa744f8c23c9811f5122629f4a83353e49a14668b73bd193ea54a20fe9f25c5112e6113e5b9e41c4495b8394985329d3e9511915c579253e15ce34991755a263a25c458fe9f18a4d8d122d6e9323a27cf2b5126136935a8972fcef558652fc45aad3e8934b045b8d1305514f9494ed2f49849c3e9653d17304a7d4449d0444b467e14eb7085ab9969d95e9f13e5796eab15e939982fd123eb44254abbea9b4123e99d442bd3e5596ec1182979c8bf3ac579373b24acd1271d09b1f48b678af2cd264f96ea589d0b442b3a5d5962a26c95a2eaf9f8bf99cc44da5a9fa66718fe4fd3349b444f8b3a271f43d2f49b04d2a9))
(br 136
(k 8 16 0x1f5266911f8e89b9d943899d434a24ac912596321c44946459262669e4ea9d0cda893a27459aca92177133ad1223aa5ab28713b21166579571322edb13a950e643899a2f395255e5908e8a6b72cd3623ab72cd0e791365a98a33d5e893a84ad94399d42ad9a9d12d66a96c50cb34cea19e69abccd4e8ab12a8991743abd8b3916557939629c7592667189b62d240f6cf57a24d2a10499863229cb227cf20e4614a8c09545fc744e5492aa327d44850d444ac6461d24a21c67f2662de3e93272a489f42b142bd264fa24d2c111227cc12369d8c830e369fb14c12d692594ad8c3a3cfd1b22ee304fcfd175fccc2cc5067eaf618af4993f4853f1f3482fe66b50938c919659a69d0851cd3e46489438851cd26c50d23cb34ea47c4989f5247953853a149744b04ba91)
(k 8 14 0x5907228a83191e48ca720c7191c89330a54145418ca929108b8ae9f25e8babca72ae7214e398ca24ac912d10e2244a2aca824e444944a8e855923e99aa341688932dca889f9c8e45123f4160aa4308e25c5593c91222f5b5457628b195243467f410a21f45192e57a26e23047d10aa9a0ce63e10a57a9c4daec4f98655a24988dccc519484723bc8bcc4abc6ee2465392891fa0a4e66b90e22c8923c89b44a32ac92234c2dc591e55122672d15094b464adce445eb6a8aec5953bd08a24ee83331a21445fd04d1286731f5c9d4245415485059e2831f4cd26a923e91284896888bc3d575a5394656528255d27331a2a0c7d7226cb729e9ca82c513916f3fa0c7c5796e314894fccd8269)))))))))
(br 137
(br 138
(br 76
(k 8 13 0x142af2044b8912855ee3050c9d5e73aac30ec24096250a3c508c3588a1648b32ae8fa5eaf1568db9c55a7d8228ea35a5574bc578c14fc7d7339172408af15a4eb2c5197256b0cc54890f2ae87abd8233c629836719e970c157d1e6a39c23cb93a93a49abc5494657b3d922e43267a9a91bb88a99c68f2e6a250d632cec2912362451e5c9c449d5e39a36c10976798633cc351a057b1915e2ccad6588eaa58a6487d474af0fa8eb2cb90af66a3a5c986c21f4aca3a15e6166aa4c91de30e1e93ae6a2192a92acad2e5022acb316651956e71de9721e9f147879b2518b9aa90f28cd92729a9fc933e9351727524d66a1abd8230cef1870f27c21e8f6697261abc50db29da5a57b3d6329)
(br 69
(k 8 15 0x2749493a568a7ca48127562c3093a793ab305fa78773faac5e8a5ac586122c92f4b15986698b471fd562f49b28c5754f58acc93862ac68ec387a3c598b16195617acb2cc1748958b0e1e97186262c12e5564984091a5c97662aacc39a94f30e3a48c5d24cab2523ba3ec32528eaed62ef0b1a78c12a4c9329293994f126174fe5f20d5629ea595cb5864daec6316974728e919fd1e4d461992628c9329c7291c6499cc4b9614a68e8f23a58ae61e2c46191b350912a51a23c6198a5daad625d0b958a4dde4844497254af44851e24556c9061d6642b1172548c36495d30d6329938731628f07a4e52134982b98fabc262c52ee5249c34c7d7223ab924eab24e30e1f29609214e54224b2124f2924aa7ce5629f)
(br 97
(k 8 13 0x122af5593620546bd2a290a72b89474bce3206b213e812969f92193aad1b9aa3a0d3590ab57d1c5690f49d1b351464fa0652c114627ea35f847a8e1e4a448a3c4c50a2464a485319ca755ec910e112a33b8a35f91e1c64e9130f4b86f4d4814fae44da86584b92b264dec8e961ac974a98ba56ac3659888ea3cb910215b594751e5d1ce8ea777b286409722bd1d47a26422875932216d211dcaf4ed12a7d1cc91466488953d0e9093a819496b3242549dd8a4b592e6b48b2f3461c391bb5a9e92d1e72b1)
(br 167
(k 7 11 0xad584205615455254592585732917a205594d4b0af5525c8b8a04912eb5164c6464952b08b9a88d92e543392e2364a8b24b1ac8a8b24b0aa4b91b23bd5150d5e298c2b194c9460a3a2e4548b35c982bd8c8609731d2aea3af67217e5da04d91564fae449873d5ca355b06527d)
(k 8 15 0x555614e57116990969103559881cd7b32e629cd4d47a8939be89148448d453909fb157b57ea731b8b24a1a62489022c291204b0b65524ed4249d724bcbf15f0f2a6e712e43e8e2a6af33e4e7394c73887d4ce7a39bd9359171098abdcf51648a3cc497b246ca768113157a768d549732915164953555615465228e9dca539486e22ecbf15e5d0bf90a3c57a8eb22a2c9273710e7a5976176d993d64a3ca4a62737d1319cdc457ca4c2b1098d65b28c931588a92e44fac652564c1364a1a965668f190e7608b91cec18ccd4496622fcbb4091a6c851b9d8213e755cca4fb5d)))))
(br 140
(br 103
(br 165
(k 8 16 0x2d6bbb0e970a9e1d2f5f0bb2f52f670ee5dd2e5aecf0f2ca688d127aa2a66f22b27b235772b35392837ae823d8f3bcf646e249dd95771b257d4f0e5dd6554c689328db5895d946890f4c9f4bf5658747151548c3b6586236a2dd539286ad68975ae8b327d1b25c8887d5ea8d333714748eca1c76551d51889af09f68987991864c9ee522a4d12a64ad43bda1ea2a66b32728a8d83bc6eee17745b38bb9b9295664f4f)
(br 147
(k 7 14 0x12553d5d15da895e4ba64578a8d152f29f47beb24a895da3c44246a214f2a4993441b6d1314ecac888e72bd2d44532915285495e992574f649614c448d33515ed94b0898a235dd7951594c353c689535dcc8b516a57a64f729286a38a56885dc9592274af0bd40a5c27cfe27ce6878ad4b95e914c8ad1de91a645ec955359)
(k 8 13 0xb513a5696b354a450d9696a76a50b3a5d6ad9324518ad3989d308a5274b528eba2f4ad4ba642cce25695d3e8912056a17b4750e4a38c30aa262cdc1f4f72925262a0449a7532a9252a9992574974c8a3c9448a655259d2f2734f1c6c0ac2a8a7290d1edeaf25e4bd2e4bd4fb394f51c68cdc4b8ad9bcb4b392ea394f9bce4a3a6f21b7aec1335d9e95fa28afa6ca323c5de1e97a1c9891e97a98af8b2d1539577167d1337912657e765ea22328671dd3ab32be4ca3c48a22c5a38cdae63bddc1bd6647af262abf474de9f1b)))
(br 98
(k 8 13 0x4d926a909d5cb0c10eb92761e1bc5ca1e4eb325e43860952205332746cfeab15630cab2ce4e26a98a22ab8d899184814c46598651d6651a461e8f09b5d93a5195d2d5176088f2d49d28d22204bd54afc49522989824c4c19c94f55e5a1253052298d14b29825953d51e633911f2d8b8c14b65e4c454a44c18793124448a5a92c443055661ca44c52588a528d26248a22bd93abc2a5ce9b88bb04999689ab067212240a644caa4459329ab061e2d4b9102a944425a8194a229912288af64e9f)
(br 93
(k 8 15 0x592ae499f43ed7c26d925ca3c529a2609fc9693d9ccbc9488d4e96a5c929549829f1454e6a6a787d27c8fa588f13e4799ece1ac55a9731129558b67d056d16524c4b39e939486a26f2525c95260a7c6bcdeb99567fab8a8d4ca2a7b2914f6497552d945eb6ebad664e172a2a43570dac5c9c359270daafe742bde4fa596627716f2babe8f14a7fa38d9166c912f55b0464902b924a5ea6c27e2e5aa952eef0fa1f4b3a7aba5a89f55c92d7d2e4e68e4b53958c8ea429693d9cd5c92d2e2e25d5714fabc6c52a6b399789cd4cab27d17574bc89f325674f2d66ebf0a2d3eae4b8c3187394868e182324a52f663452a623edeb294523c9d2e68e2967b390a3a366a5289b1928f5ec8422d253ea6247cb62e5754f30c47966a1cb65e28b474f43e929609525cd744a6c288aa34f222324a95ec946491160b0e4eaf)
(br 78
(k 8 13 0x30c68a6248a22a524a24a9cdf68ac91de2ce1e32cb930d5f3508f59ea298965648bf2be2215f271536493345ac90f25eaf9ab8c50efa428912e5715664a262af9c9451a32714657b2532264915c5312e224931429329cb2449d33595295d5bc972de4bc849bd2c59c6e6b3d07d11a25d32b31a240dc440d84566caaed445c85c95c832bd0ab095b31878c924a8d21e991322670281186a7a1e77d4456cc68a2cc5c952bf8d841932c30c37392e4faac3b91e4b9de4facc6489961abe4f29)
(br 73
(k 7 11 0x1deb908eae61e8f09ab05ce4baaccb0e626c955588bb251e272a2c7572af1475195eaba2e52c9ad1e1e17ea328eababe5ee3131578af28c4badeaed5dce77875a5ca312f64abe5aa58b339c979cebf8d85995ec92fc4cb2c4cb061f29)
(br 113
(k 7 13 0x52c9d4b2aea9ac610e3f9f45ccc43e89543d2d16ab0995c97aa31572532716a609734b5587f57c3fd5e2e32c5a94ac328e1e9714619661c9d2e09965aa4b528e1e8f10f14a97156a33e8a3988a947afc9b9462229728eae43d37a5a7cb396f58e8e29499ab957135b3aaf530a95e9354c94b478782f6ba92933530995ea3451e229488f4cb0e4e2779d2bb674c44ca3e5eaf)
(k 8 15 0x23693a94a314653e8a0de3b90ea55cacc28e5e30cbd3faac5c8a5514ab10eb959bbc879962e5660de978ff173bd56971720ff0f09192a9ec92e56649d1715fa3c3d8614752c3d968f17a9aa3a1fd5b324c132c658feadd14e62431739c3fc9c939dc8325493883254b36712b3125f435591749c53d2745d2f649965714f45d9261d6c8ba4e7f0ba51848c954f45d2f6498643d2f65d1d1e0de91dbd5b51c8b8eb351571d5cabc5994655860972b37791e16723d6b0f32c64acc979ce77aad2e2ba8d1253e91ac92ac64a944ab0d5e30c618b3790af6097e21f4b618c91599684cabe8ac1bc9f449d3e4b861c9d5f430af6492761d9c2348126596294a364a3d1329)))))))
(br 144
(br 90
(br 147
(k 7 11 0xa3d65511473da56abd549cd345794230cab6c8691f4918884e95ac32ac9f40cd45c8d12e4a19c93588a9a55495b3cbbaca94224811e51e26c9727d8248847a253950af4a386ca7355888a12ab39a68db4aca2b6433d5ee328b511b6a6a8a4aeab47acac4678cf27cda6d89f33d060eac1186b12e55f29)
(br 77
(k 6 9 0x28cef18665c3caf14a9d0ea5eb8c349b2309173993f46ca317eaf9cac45783a94b355461e9ba2f2912e51d375f8b12e44fa862ebb)
(br 161
(k 7 10 0x17257a7f6f27e579cc779173bec6225592e61e32cdb2ae7e444606c6bd9fcefaba5c7794728f6355d5e15697156af9fce42c67a2c6a29489fa6e77a5caf67d2c678b95f89745d47778b11f4a51ccfebb)
(k 8 15 0x12d5355509cabe9a4ed3f2b73925cbbacac4a695b51eb2a505dd15b2678872569da5d17ad8b39ec748e8f6204a5a98af5e9965d887d84b697a3da24a3a2f3d618ab0e65593a871f4474833993a55a95a21b2206522f63e9728c9f1ce4fa4d82097b4c7c9d488c324cab27c739862ed3e754746c84fa3abf49976810e7a6a72a55c88147cbb38c4094ad927456ab660cf5433509f8896256d3d8e8bc912611126ca5c73a2e9b9cc6793e5faecfe5555b5a452ae44ecf43cab2cf0c2c08e643d3f4b93da5b648b8fe77aee6b5f1ceb388ec46f25556d244a5476d20feb11769a8bb77a26b228c8b07d3f8e2970cb879cc1ecbd9a9df4b1debb6c8d92ec488eb1d29aa523a2ee6a810bb9ad657247545163550c1aacd43990f55d2e5d9fe5351))))
(br 97
(br 92
(k 6 11 0x6f47c22c8faeca3378a5a2c8fa8cee47d0eef0a19c52728e71a6e1e8ba5c4e91743c7b6c8b15e85d8d2a2cf448a24ad8fa3c879464d5434bafc5e8bb9d88b2ee3e9f)
(br 88
(k 8 12 0x3bca5977432964b9768d36e254da25d06af95f271de23b3d344ada1959939592e28eab35f145acc9c55d0f7a5d077ab9577393b11e4ed0ca1d2e1e2874b8b838a5c7f2b31d17aabd7caf9f9795bd3d07b4195f2993dec77a861e87f23caf6689bb3c47abd764dd2938c1668650e3e812ac1a51d5e9228f4b8672ae88a3fa11b42052e8311e8fd7c22dc6555435587b47abe4e8923e147a5aaeaf156bb4fc5593a47a8dde22f6d3bd36535596dc7392e679b43f92e23d1f45a0cc3ae64a6aaaf93945555370f65ea3c566aa92a744f55e5faae8739)
(k 8 13 0x2accf94a3ea51294f94611a93aed5695252ad0ea445294693922e4bca54a9d12e28ebb4d9172bd560fae747caf5191b12757aac93883678834ba044b90a14c9b2f842a247d166fa8f52821e8123eb294a952a24eaf49452d649eca449ef644834a9673354eb644792a2bca3469c62ac5591eaf2528fa8d1223c9ca5cab11e23e7a8f88323c7d319291131f46abc4da8d3a11e1dc6f5594a4dbbc4488f9383da3d1aaf5db24a6ab21123cb3c67a7444c7e2223e9d64a442b4a3252234969fd76ab7789faaca34b89ac7c9ac9c117277184d64e7d5daac5592e4a94729579514f4409174dd275dca44d52940c7d3ec1)))
(br 146
(br 88
(k 7 12 0x1532b76111b45112bd889a3d449c943a994556e777d28651d3ba2922bd19533491b0844a46a225669aac442be8e335266d95b1174da86939cc6692249e8a8964951157272a3435c8a19a44b889399767f2aed34d17625c732f4bb3c85ea5ccd2ec5e8e65d99b7917666da51226c48d7d5114298d0d9254457977435c9439cdc42ed5e489392ed362ee864e4a3aecfe38d6f34e2ed1236e73472a6a2d464f59)
(k 8 13 0x1ce4fae41ed76a10bb5085da7cab5ca043455a3061d4f6bb508bf33d23111425149d1ed5e599771ed56284911de7b15ee715e2ad4e6a122af2cc5c9573528a55bbe862cc73aa6af15eab938cf0a157956d938c49ea6bb4db240719a69a88da539689275dd5326c4993a5159e0f68f54ca9d1576af28a57976a31455dacd9233c2bcf6bb50a349388ba4ebb4d8890af28e8b514681c51eaf2aca328e738e72be4e87a6db2445222bd1f38c935c848b3c49d9e4faed42bd))
(br 139
(br 87
(k 8 12 0x14554cb11454689d515534db2456936a1136b9142c4aa62e5611135551563471925c942143712c2559435caa74d1731d5885a539a6ac4a54d53b3d176499922fd625c88d28693ac4b92c8891369309346aa6c923ab93e8651ecbb2fc46b24b947ca43d9ce23ca12b51a224a5d84ada29731dc5cadeada263a4d65a117430be45a3ca19eb6458e864a51e1928d27cb1a2939364a12447b27cb14e89f5c95f50ea71f)
(k 8 15 0x3fa521fc8f9eaac1fd825ca961bc52ad2aaa5aab0de47d7c2c5563d91f4b5dbbc6495a6097a4d52708eae47d4994aef13a5694a8d162529fc4d4b129622508b12965a23d474f57a9b5d8a524cc123ebd12946ab5961c638cbf3f1bc4d91a8f2d6ad96f938c1a58931f4a55dbbc5889b1f5827f55a5c4d9724f54250d352849ed5cbaa6eafc7d2d6893d4452d47d8227aa1136b15e88d2849491249b04bd2b59625d3f17271d6c5897a9acf456982589732955a7c5893507b24eaeef1962c63eaba341d5627f2b655e7aa3a6d7632c9b2a65b52db196d9faec1fe864f47b14a498f75b7789d4a51a2ed3757176336b6a3d2d2ebf))
(br 69
(k 7 11 0x47accab0ca4893dab8b35183f92ec155bbc659470f28e12eb1476ae2149728f4b8788f2c5ce28e94a7ab19385cac4b9d4e3eaf1424899647d825c97a9f1562aca5956378febb77a1e156ef17659c7d0f4b84ba4e57e3ebb2ad3ed1)
(k 8 14 0x10eb12ac11d2624e7d5588d378febb15f43d2728d6611a94926659627f55b9c599562c48d11d5c8fa93176a313971976ab77a1e971224e8274fe9b12b9fa4e20c73338e23da5c26ca54b89b9c87f39a8d622948d0a1d16b2b15692725acc8a2cdeda2349e9b2a293a1d76cf286599315189d9e88d1264e9f4b350e5255cabcfd372a7475d88d2cd312ae51d764ed0d6228aa6d0c55e9b5135e3d923358fafc1e539126b98e85c9d48d2949c88438e723cc44699a8cf38eb25152d24e83137a1c7652224a6a7ad08691f5452b927419574de3b292a27188347653590ef4fd1fbeae69bce457e9a9494a24e3ab9d88a591faba5c8fa6ea326a4d6530f19f27b593738c5cd443c9125cc7cd08c1cd52d514ae49d068eca72a9f))))))
(br 142
(br 148
(k 8 15 0x5f83891298a4d595788b264b54fb0428cab5793e514c1206e298ae44f95eb1051956955d899295b217645d2f454e4a2849abe7357589572aeb4c6c56576578b8ac561abce4b88529c4c558d1572ef13b879ce678d90f695aaeb12625991eb977857c5d31204b162a6c1292a989a260868a4d1a1a2934c9614c54a53d4b22f4d40833ee7451171959955ee6176af39ccfc3ce4c294f4eef2b0cb4879ce67d2ef630abcd3c9928b2522e4cb044f97e8112640ac5316294f43c9dcb42eda243d63451a224d5958ac33977aa42bcebbea6e182af3ac579d673e1e8a2be5a675611637933b451715f9de73e1d372f2b0cb6ae27ce7047a4d59295762c298a4d5973abc579ce9bafccfa5d0c54d2e49571738a7ddc58e9ee75c55328b67cc9b35f54354c39ef6b3d3f063ad4b959592fa87b4496a8a87d3c9ddad31586af51)
(br 168
(k 8 12 0x3ac5e6a73f27f5927e9916f47957a98c35c8a1aace32af5396855972e733e962e44392f6f12ee31774baaf539f8abc7c5d6ceabbbc489d6b193dabb9ca79ce5bd63b3b3e8ad91de27eb9928b961cc45a8e34c92f3bc4db3ce30bb77a5eab54db238d532ad3119ed95885faac5fb8d8225eaf0f65ebbcbf15ee72e69186dd3d3d5e561bed5d73391862acc315958858d1526bb7785152d5dbbc27e59986b9ab97366491b3c7d3e2e54547dce515531025592646aec9d9268fac57e2c421ce753058de563c3959b3d159ed1)
(br 172
(k 7 13 0x4f450b8c9eab6c10c56094250cc558ae43f9522cd63272a2d5c2851f4b738a2aec9cd5c5d9673f778cb11ec38789752c1cec550d125cb0451a842e686b15793557d4354c58d1450a3d9ed92ae9697b3ad579c8e354c71aa6d126ea9b0e7ea5cc45bce74dd5753e72a59371df6f54e7f11)
(br 152
(k 7 12 0x2970f3bc54d579c9539fc5c4b51b5d96657d435894b6c8bb47d521de9b1716c962a950e724e4632a49ca6d72d12a62e5c65a5b22a73f46d4b4e6b72513f588b1b494354c8dd6d5752db2364b594ab1306724fd4b4e572c3)
(k 8 14 0x12e73d7d4f4dc33cbfa79374ec67da69b1b29b570d92f26cdd4afda66a5bd53167c18d96752335b296f16f5a98769a6cfc6297e3154367d2c22c5e9f69e4dc8f5a8cf38d321dea1ad4991de5797ec3588e70ef4fd56a9abccf2a6b59861ce992da891cf91a789eaf4c52d68ba9ea938dc4a787229ea5e4571b69533daaea11864dd9eb16c85dd6d3d29eada6a4db8c399c753176679b2529323bd4358d144d95255cd933e87370ef4bab6719439eaada225c9f0e7a29c627ae74bd56af0fa5aafd821f461c7c45d266194abb15e51b1445d265e986d929ab28a5c4851a7ca5b8932d1152a189b2a7063daaec113b2bd77610a5c5d253d93d586ae5ea8455cbd49a46126ef4d98a25cafa1ac57339)))))
(br 146
(br 156
(k 8 13 0xc50ba4caa56115239d7351054d151a4cb44a88a8943816c899132cd6882fea2509d4995ccd4509512d251a859a15eeb1a250da4a35c8a31466293b71988a7ded43585313468ac91274c943648a92e45cb2464b46a22a477a76622e449cef3d93d95b245ca6543590acdee624c5464c68a153316c8e75847397e51e3f514c4a15caf4b49b2518a3a368a5149b2a54328654ebd8328e1b6af2ee2e7b15f2b948bd0bfa1a4eb92862e57a54d3b51d9345be8c4a87454c4b928654ebc36ad2335313fa8b83276a39de2ee2e7b28a5caf6e231e4e992b1abc77a2ebb29e5be2e2a4c5a3d2cb796f546a62ecdba3c9eb2b1)
(br 152
(br 94
(k 6 9 0x15bba8b9936c5a2961514a3b8ea2c91535695254e2238ca5d4d61acb646c92728f8924f7928f7154ab2b11262bc9f71897565b22457156562b9)
(br 72
(k 7 11 0x61956d911e57a3e62902b95343a862d151a584a9957519a8cf38cc5276e23149d33c55b8e9a2975338eb2c90ab93a7f111513a91a2341cd922fd525cad25db8839b24ceae46797ea9a693f88871c9eb2b1)
(br 204
(k 5 11 0x9d0eb5797687a968d89332d02a91524eb441e49d28462a05721d5b33514311)
(k 8 14 0x47c97a3f97172a2a36e728b172c658e8aa5d1c565b223ec9235525c95927d632719256849b2481235520adacb64afa876928e77a86939e424f1f3993624c832355ea9588811d4a1ac57228ea1c3c4699258d145668f27276a9c6c94ab654e8f4b3df144a48d5497248ccb27c4fb8ee6688d112ea92e57e4a5112355a1926ca7449d924093b46aa4408ea64ae41febe51e865664e2bd52b13289719e8739c9193e6515223d625cb8c237295497245cc358afc8fab6a3b449491a58ab4f7af1b22bc815c89b36427c812368a8daa4d1948a18892d49eb25151b284d12e69a4fd5117e579d77b15138d1b9fda45452946d6154c3c5493a50b64bd951317125ed43b88e7a6d159209b30c533289b3de44ace9c5785ca5c93abcbb7b21e57d27a2aa2a19119f9cc579772308b87a4e9fa7d6383))))
(br 148
(k 8 15 0xb3d3d530d19a98a29a46a6aa93bcc5ae858e043dae454d66a23ad6b2a2cbb7d1ca39de4d98b3d0b162951535532f1526c8b1d0c25ce37b286b911a499969d8c5324e2a9b88c18bf3da5687abc5f98abda876309ddbdde1ed5225c57d9e86bb588993bd7b09759d77436888d25c364cbb7ac74717660ec687d9c23455a65d657b9ea3453662c4d1ceab62a4176af548c595877a1e3662f813dac432e86d1a28315cf4f15e5fd1c629531775d2c235523bc9daa6c2136b9276a9b88992a58b2cd676889b314499b29daa5631b)
(br 168
(k 8 11 0x179c0ac49a8ea1747527eb1bcad2910fa38c5327f5b2ad22c90a9cfcbc993274b52249d9a3bd99324fa9924f590559d4bd48953244fa2c4bda29534ac2ad2275d1d432a73f888a12a461e045851e4e9a9a98e755a442bcea39c8f25d7ab99a85c94351ea70f2ee5c858abdc65dd85a9c9ca9a9ea5cb424595648812457a49d6345acb64c18b923427cbf5c9d466972999a8b919d5c51b45648a908da2b2473ae69a284751566197259a6496b2449f0695ac6b2d1)
(k 8 14 0x244d956c48ad2648b16c8bb32ceb56d1f6f0bfb7aacb3932649b2a38b3add84ad9b2a3d4c19eaf28cbbb7943316b72d2dea9864dbc5ede6aa585530af6c99f6f9f8c9a695d556865cc575635f32a17ad9c0d568f272a6b09c633ede2d4366dea9cfceba395f31543add2caa97a4ca1ea5861af68a43d2d1df451df4bb08a5cd5a215ecb33c578fe2be864db0cc51a593a9631262df68a16727166a9b0b242ce8a52ca5cb4a5d1722514a2ace59c9ec2bd29693cd5221474f5a54b64e2ce1ec911e995092f15e2a543a59774510f54cb45da5e5e6a62ed2b3225ad2e8f2758832cbb2a6b53ae8f272f21d7479395b49d8aa1d2e2359)))))
(br 159
(k 8 15 0x2ed1726e8db3c4d6c2a9abc8b89ac9d175784ba3cafae3372aaaece417ab12d2915a9a246d874d4d59f6f0ab8b8c322eab23d5e2bf3716b1b13a9bcac9ba6a98a9a916789911b679de5fe0c6766aa6a629129e2bd872b2375762d943e99a1f4cd2466a2469a2baa692ecf2fe365955d2e6aeac6aacd448a362451f4db7862d35579b89bcd4aab2249cefbc917345934da9c7c5f9de162b530c996295d19e8fe1d2e26b6f58496d4e2e586aeb3d6c5f935536c24e462d36de4d6a74709bb0ab0937c19372ae56abd969e54c246caa6ac56a32d5b0bd659562bcbd5da972717d585372aecaa6cad86565551626caac4e532ac9b36f5848fd4ebb51)
(br 141
(k 7 10 0x2c493aae2d52ebb136a7acc4b8de5bd1f3f96126cad478c557c5a98622d8a7f18a8f55b9c2ccc3122b5a689da6e991379597ab5aa93712f5f16b27a596530d292bb3916b4d16755a39772c4c35955d2da5ed5461d369ecf09b9f69e18a4da6a91618a7d6c54e6b1f0a39ad1da20d252ac43eb044d4d244a456abf)
(br 165
(k 8 15 0x1f48f13b54d5fabb8c324b557966d933c2d62e2d52e206aebb15f77d447189722eaf6c8972bd9e15e67b64a32d577352ae9bd0ca790e4a48f8b8ab4a6ae29ee7163559c6ef45937519175db14478b52acb3778e34f858b0ca7a8e9bb3c6191aa8a6ae72fd460e355966ef16acf16abf4b94f33cbf13e5fc5d7651cb5b0f5753cb4aae5a8b2d5cb5628a7dbc932edb2a3c5c22c7b44a565f91e53cbf4ad562fd2b4eaa6e733d5f39252588ab2ec2bcab2ee6a8d8b97eeb08b619661ec8b25d76a7abe1665dbbd1e22457544c52a2bb4f92919d510cea8b8c6caae5ad1c55ccea8aed5e2d4246ba9aace5e565bde1c4c96a71a6e691b25aa559f27)
(br 156
(br 171
(k 7 12 0x59452d74c099a52d34d287f56e9b9116217c932b8fa52d545d9464b85d9b71f49d5e4f97ee3091a5a266ab27579174f88b2b6bb28c5d9f4a6ad29694d4a6aaaf0c9578af2cd2e9b7785dc5d7e142c515e56e9ed906d27d5e4b88945946b173aac91895a3f7d48eda28662da662334a515977e44beb16b7db531a68a524f914c56dae8a79c6af27cbf2fae7aaa74b889f28dce25d7f37)
(br 117
(k 5 9 0x971629f1364ba8e73abca3afc39d4c39e9e938bfb7917a9a3ca3a2e27e4eab)
(k 8 14 0x4eaacb3156e725ccf27c5894a284a57196f478c538ea62aac32cc3fa953b7b1ce478b3294851669d6789920d2ed913aa9a9ea683fa8eab0f695a77023e877d955113acf51eb233c9727d4ab516733d1f438b547d2e5654f54e2e2864793aa9a6ca1aaca7a2dce5a68e38c71a3c718fe564da9d1c7532b251d5154e6a28699b28e748cacdf6ba5749597b4f1369595699aab642ac8f277023e87f33d47ac94ab59384bca55338c3be9e6d1c653d0e8b9cecf9fc2ad53bc9162a69b38eba8b955a7b64a7da40f65ea2702ac94ab5b1abc33d1f4394f54dcea38871dc97156e747ca7b3d37b1a8c8f85b4bd3796d5fc5e9e22e9f29e8fabccf22ea392eefb189729ea9c5d472daa8a8737b797325ccf27c5cea6a199b19f875ce9f7b12e53d5ed92d64ebb)))
(br 147
(k 8 14 0x89274c526c26cfe47d16c30954eacc4ac7722ca9dbd5f3faac26cfe294ad2d5162746896d6318a730ee3fa2d562ac37ae6559fca39dd7622c9b2ecab18a5da7566ef18651d662c5562ec4dacdde8f1762acbb28f6f3f9475bd1e51ebe16ac32ccab7394d50cbb176b377a5c5991e15a871625ea6c34652b31668f3f85a9ec56a6ce626461a94ad2f44ae6e94ad52e13aef36c4eacd76cf26e4e94f5559e20c1ed76c12ba4deae2d48b3dac65226eb2b3c5898329546b2554aca533718a67cb448cd512246aad452d25b372526299f354ca7c60912586b264a62534509824cd544cd4c96b0eafaa213ac318699aa896b0c3494a99a9b642a6d94e91e91132555536ca52b59a8a8c8ca8d745a8b591d34a6ac217673a98bb4786c9fcbb55cb4b689b584f65eaaf55a192357c5b52ba8d54aaabb8d0e3aad5c5591e94ad68eaf)
(k 6 10 0x53c50d537392e5362e75abc5bd2ea78b7d3d538b8bf9baeca6aa6a1857c5c2ad5e51b9e9e28e6f630c5a68a9a04ab14d55a52af28c50e52977784bd0d4d7389718aa339e6f57)))))))))))
(br 136
(br 155
(br 102
(br 154
(k 6 10 0x12d4951d4ed6d0fe488755949fa76d27909dc58ad3166d98b7960ca433ce630d41b28cfa7b2445d2e252c55b91f4f8a0adc4fab59e990a38d84fb8ccf3161f49)
(br 146
(k 7 13 0x5345898b2d09d315225087f43c48974879cd2321f4f588a131450a742de662de1eb134d644e94358899ac6b21cc9f16291286f2792864693a13e5bccd632910f28c95a3e7f33c53d2bca93346a756e504a09cc9f2764ed3ea7da493a1e4ed64a8ca56226693b9cb7559271ce5b93f3343d5a991274ec8ede9634ece691859d469ec9)
(br 150
(k 7 11 0x3fafc9f1294a89b60893a54a564942bb179595514893353d51508a191ead143b2a3ab74cb3c40922508715854f2c29b4aca12c25856e4faac87a8d32c5047937330a19fa659e23c479174ed36732668b9a6b7d954f4e56e18a4ca6c99a3651a3dce0f294ccc6996f1713647a653eb1)
(br 166
(k 8 16 0x99d0c99a3a9db4c4f996a7c9c5d666abd7c45d0fb68f3690a7ac56e2c4fe4fd8a15a588cf509a2285833334811668a7d2353d624c5614eccc57d7599a975b51cf3590d3b2a3e5aca57198a594c55089fd04b7a8622eb33313f59d75b2a9ec3588c30b14f9435bccd824fcacccda34913e9184fcce622a73330e4e49e9e53d27608d350d3f1335b9cf2768ca425576718bb38eca948d357d274e93318668a66b7262a7ab2e72669f09f99c5d623148513e952c5822ec99aaca325c18b338ba3e9f0decf50ce413aa8ce56548e668789b2dab750d5f988515bd3948e4e9d9335b52757e9ec9)
(br 142
(k 7 10 0xb3d95710f369162628b1284d116268de4d22ec5bac4f359061ac4a167a3f4912a52899d94c56093314361b3c9f588e733d433913355a1e4fc8f5b9c6146c311eb7678b74e5498f93f23d0f2dca4c7d6299)
(k 8 15 0x4cd5715f9facf7560450cbf99a1f691a65b87f49cb734cf3591699992761a9ec921e1365bcce865e4b0a6499ac58a2c69921eb1a62b169860b325871b5393ca4afa3eb7a4e9f9715bd5351d4b19e5fd666632ed32c75fb496d34d5f518274ee5598ab70c5b5986cf39cbfabce48fa3643c8bb589f2fc6796e718913257f3124e4d90f27cbf698b15bab51b2b3479991f38cc523e718b762a64c124e3f93f68d6f73a1e34d6f5bac493b25861335b97ebb38c4cd6e87ac5a243c67add6d0e72fe6687ad2c557e9f492669fad231ab3a572746d3f4c867e34baad33331b3f16366706bac6e9219e5bc9d921435924f7916361e6651db6734109fd665631aabe564e4a4cf987393243067264db42b56e6793f631225898250d666619e8f56450ce4c95b6824ac62b173316e67c9e9f51))))))
(br 82
(br 157
(k 6 11 0xaaaea8e93281296ac962732ea4ca752117e58899aca572d087b394dac8aaca4c3d46962cd875891f4a52b271462dca76c87d28567b782fd125ad34bad563e5dc5f96ec32c68f1b)
(br 142
(k 8 13 0x1c731224aca6a5b673212ce226b2872d627c8f99a9f4b29e91a569993f8fa8c2cd0e518b694e7323d9e16acf12aa7998a37189528e3ed108ca3d6a53a9e52ca36c8cf17e5aa9e6612ac3166a771899afc9528e3e910cf9090e10275224f24aa844cc79a58b52cd0e4a8cf38d1f51a647796e1aca1248912ec4fa5ca3718c59ad672bf3128453d0c48c7ce62cc53b3cc32fd1e05aafcc3b49e4890b7999c7592b296b6502b1)
(br 152
(k 8 13 0xd924ea5b25294e459529248b14095649c28ecaaace53a5649aaa74b14e4e99f6715e2c30d4f8d8d39fa72938c943d3949e9a47c8bd6d47aa864afca39add42dcd3ba8519a250adcd350ee22fea6162bb1465fce458acf27b28852ec4faa74b96cccb8a7eb389d256b24cc4cd3ac927e915f9394fc9c9773351899c5d6754d3f58d7c58946b3858cceb2634ac97eb1ba869ac499a8c4e70f6724e778bf69dd448d66ca284c91a21e5396194eb1aaa6b49)
(k 8 13 0x27ea32937552c9994658a972d1a677917c59325aeea46e93550f25d64246d473514d9496b8ca5a2ed7512a998b94b55d3f9594b4e434cb7a5a738b55cbb2f25b5513e91f2d2f247a874d99d644e992488aad2d593c88b2ed2a0d996a6a7d5548f518c5aeb5558d3c27f0e8c9564a539524509b3555352d29287ac96b18b5d55fb59fcb5e1c94aac55716ba8abafcd64214e9930e8c987466f218787466a2cf2ecaab16a4861b3ca74cca4a7b8c27cf2a6cce9626687d25390bb28ade4fca455d33bcacea5ab34d099309122665262c9957db3554b52a584baab2a9a57332debaaceacd24b7ab35f06761899aeab3ab349b789d6988f176732753f652ea256c329cb5a497559d59afd54afcb56327))))
(br 142
(br 72
(k 8 15 0x11b2d30f52c5888cdbd7e5bece525195a69608f53c9eb365142184711ec8f2656a5e8892fc2ca92449a4959fc47a556229c52d3e4c88f4bad4a10d25d5593f92ab1b2895a1f6956519adb3c2c4a16794e29cadac4a187969524998d92d4851b5189f33ca1afe96e319e2c4a743ccf39c5a90f39d8a5e93c61b78a733d0a2323c8c344932a79397123293953629a75914e67a642fd8a69da69733087ac84ca9caba594643cef09fde5325191ecf58b6414ebfb4aae526de254b136e4e2c442a8c42afe6656ccb36e7f1f)
(br 77
(k 8 12 0xea5ec8433a8696ac4a3336bfa462d4b187d643149cd0c8f588a7c6c8f5090f272a34c95f55c47a86b128ca6d9c2acc591a1e95d65b36f0d9939532ceacd0e1e8d92746f06364b3c6d232870fb7b8c30d4f58942143832aeb7d9c93d658a28d7516251d9c3c94621e7558d65b22b30f46dc76513f4d6ea4e4892d642b391b16b219193f9587310a39e4c972c2a6ab36f87d6c24e9cac439a86bb678d930ccf2cf0f538a336c609b64a8852ed39518c358d6447a7f670d23ca73215b85dac45d91b9cb057f33)
(br 97
(k 7 10 0x52ca30f290946bd13e5192eb50c21448db2912d116a43d2b1e6b234c8b1b2792deada1e961568b19e99a3eb54a8a72b622ed69dc7d469912b38ede52ca338cbbb2ab629c9f14eb7998952da9aa8e3ec104ab3c4ba9e4e23ea76989925cd32668fdb447c9d6e22cb528d8a2ed39778cf2970f47c9fcce86b1)
(k 8 13 0xcf47c27ca3678ab718a38fa545aa4217599af4b5a594b484c52d54e4b83ba5abd1a68cad546d908b558b739d4647d2e43d1f102b72ad4ec10f23052a2dcab2cc4e58a6caf44ed6e73b05469917a4c91229ccf0f2e3aca921c7210c23aa54791c6559a6a39ca84ac9595a9324b55958858b3cbf3bc93a1e8dde5c628423d6a5ba644789a50ac4609624c8c530542e307d3154e2ed1ed9b78a728447a645aac411eb54c91b23d422d4a753d62cf0b7609425891b4e532e329655ece2257948d0fac88d58b66ca2cea72d45ba6433ed2accac8d8b790c8c609de266db0fad95719659d2a6d963272af391966dcfe3e87))))
(br 157
(k 8 13 0x14d1674c95c7b0b7d6a34539de5359f4103ea9e3e77d4cb78cf43eb296ac42b4b1679965d92959a7c16acf4b8892d54e26b1f232cf3653e4b51b98a44968b529cbf162a9d6458b6c3d8734faa73525298d554d878316b2d929a96a6a6c8a771dbc60d4496a6b2993921364b3dbc58d1e369b1a625c4bafca30ceb797f4b0b35397eaccb4aca97550bf4c6eaaca974d87a5621c7725c8fadc2ce1e2c63ea707332c459664bad6ce29b6f546b253499344b1ba92954696cf2feb3a4225a9aca460d46964b52a9f9394b25c47ece59a9c47ce65aa9eb72ce59afe36c3)
(br 152
(br 72
(k 7 12 0x43d2d36492a3646ca334e5a5354987a7e53d2d43d3fc09cc5344fa9b674a9b64fcb2d24b29b7434b562494d938c678ab288b12753e69d96b32722eac853accc333d2a27cab29cad5f8c329d468513e65ab671a8e17f2d2a74d99d2c2b4a17194e58927678b12fe3e97)
(br 77
(k 8 15 0x5e56521ca313e538611d59e53652951569d0569e6b25954d1d48d4a87951b6433a2e2673f5254d55487d9d2a43c5dccd7e6d899afd2d51b2499a9e2872743d3e2fd599c93f21f431775945cbf2b243e87a32b22757ed305fccd769fb29339289cc5c9cd6487afeaa2ed532673f96ac449d0f53893c3d174f9331bc93d3c99cfd0f1b658a7d6e365292ec8bac5de4e44faec99a36a72c57ec11c66790e49c99a5abb25c99ce56225d396d8c94e546a1)
(k 7 12 0x33d9cdb2964a9b67d4b4b29c66cd64a5946564aca968723699afc999472ae72a34e8539595dd9529139b2a9a40a752a52ca329651af455ab2a59469d14d2e91a956c82fd468d14e558b75b51951a54a69395f8a6ce6ce53d39a589cafd469d6482b50f5914e4fd2c5d9433248153a54a3609274952d24e96a7e49cad957254b74e73346aa9a6b38d3314ef49eea266bbacd94316ab4f1b2aba6651ce562c3)))
(br 97
(br 167
(k 8 14 0x62dbd550b733e6687a8c8d96f4e66643c9cccf06bf29249d17a6947aa88cadb1b518a6a4b6f0d2b6d556222f3f43c5ba32b6c6d335fdd4ab8fac0862a456da48b6b14b3a889fd956b96832e1e9fdbc93a2e9f9a88f2d2b0b14b39289caeaa89f496aa2b4e54b8e04b8db6ab4b22e2d557364459c65ba54a49e4b19394b878b698b490bbbaad319546665e58b23c5197e588b1b297ac521eb396851a658b24e8f24ec52ce4a23c48962c52ce9a49c87dad2b1de93d2eab59)
(br 172
(br 166
(k 6 12 0xbb24f87176695b44e92a22f875b469449ccc5aea6292799927a4ad48ba673905fa7f4399b44a1b164ad1762aea23cc527f4399b64c5aea99a92c10d33989f4292e4ccc55d54914c8755e4e91)
(br 178
(k 8 14 0x43cd322c55e561fcb555e4e87a1c5a8ef1a5169515a4e5194e9e43be5687a8c5185d9e4a35687d176694a9754cc994eb4487a2e2d49d21e96224694a9614b4f251b644a90a214b54c885254a252ca30e6790c887c656d544fa2dd4b1e4d2c11494b4b5a56871162e8d2959390f4b5511c662d26961a4d9304ad428b54ba444a8d93689d2c94324ec54486d18aa8a5a1b4c52d67289274790c895ce52d16a38d676796f2717f3329296c3cd20ce458e6698c5b7c9c96a5d22b1)
(k 7 12 0x4ac5ad0a4b8ef50cb7a5c3c52ca5b66f213258d4c9d2dea2b7c9c27d935bd0a244d11e455ac64e2dd2b13e5fd4e965dccc3e91e2c58a59829d0e3c9469924eb1d684cde44c9f44c9628f2ccba62c545824c9f44ca3cb3ca82eedb8b1deb6de4b3162c55ecb49ca969f8cb12f6b52e1e54d4b364738d965ad76f0c5539a7299386cc9d4b4fe5755)))
(k 8 16 0x1475453549434e2e8dedc69a5ab6a6ba124a50d6d34e2e5be1e5b6378b4ccb69a6bba82a9d249ab6e544d33bd2d4d7425bf1699a9218ab6c5cb7a2f6512f252db2d5893f51e0c6858b9094625e4a43d1746eab67039e04972eca3dbe4246d4654d475064a2a7395048dd26ca1de7d604b597b6daadd423ede4fa7e13eb7a868bcd4a1a2f552528bd961e8dd2c338a7c28fa5cd6b65a568d9612825b6d695aa6ba953a4d54b6b6ed08c9bacd6422665aa1f49554609934d252a48b7a1cef55e9a52529aad9c5b6d6a9a56baa93214a9815b44af0248ada24b812ca915b44b6f14d55d55b5a568d99c55967b596b6056d5dd0c48b02b6cb56229c2acee43bbc367065d94e1b4bb99a3c59549547065dcfc29cfa36557968b3a7f6553686cf0b3678ab539765954d99a7e9727)))
(br 72
(k 8 14 0x13310ea5ad54f1674a8b327ca76d979324d958d048796a34cb7dd56233c3ca9c9f6d93fb393314e5898ab5a5d242ccad678a76285a96658b3ce31dec5a48e71b2a716a598b529d62cfa0862a1cdb0c5b6ac6a3592365692e1a65ec7ccf3c8c1b6d675d69214f1b25d9252db233c3653e304c558a9ce7acd34af864ac68252c64ac6c22c54ba683fac4b332cd32f4c5acc946794e7192b4fcd938c4392ac5ac8cf27ca76d8d9264c9565632d0cfa58a76da4335)
(br 77
(k 8 14 0x21e2aeaa9aa4a7d19c87a663f8bb609565b567a196d96ac4bcaa2679537186914e7d94855b64890ab3eb264a2d76f2d6672527d9ac8456b3a8c92e28445a64b15b8b133d3e53b6c94967b686750cd210ab793f6736cfa364b2b3c90b8cb39b729aa831562b39b66750e9a36e5a9515365976266d6958a1264d9304f221ec16d8d92ced13052a2d53329c62dbc609769f34d620c5bcb64a9adee3272a4d943d94e69ca6aa54cb2aa32b16f3f96868a6653ac47b2862554999a7c68b9e9a133512cf6f2a6e313e58cce4b59)
(k 8 13 0x4a9424799cbaa9a9296b53ecb6f35a468c5d9d75a6967182dbb2a4b851b72d2aab2b0a53d57b78db968b39b636c776f12e4f99d2d2ae54a6a5271aca53cce55454ecf65c28baac4abd9d21132dbb78b136e5b810d1b39b643d4f33923b786cd370a96db4a9a56b5a6a929551b3214a8d913eb516a68ad75516b35496ce33cb2aab2916b512aab2b02b6b6467b8e962ae87a65b67d0995a95a5b9764ad623bc539a755536522c42c54e284b15b9dec512e12479d8897c6a1eabb3eca1767f43d57718c516a96a9ac125a92a645dac6a22eccb0b765a642dc99b0af244b15b359)))))))))
(br 152
(br 169
(br 143
(k 6 8 0xd31024ed5c36f362becd122db3ec9c668cdcd8a336ccd3e8cd12e53a457f1b0dbcd8db334fa17ab18b8d32ca2bebb192f7412cf5f5fccc519622bdb651d572dc4a562d33157f3f)
(br 139
(k 8 14 0xadc6c94a8f3f55c2dd373313a5db445b95ec12caa3a664cf0691252316caa3a664cd5e4cd4a48896a4a4feaa5d2864feb6730bf9fa67652f675a7f4f0e3b28e3aeaab39c184d0f28113f93a1c9c9559495f4ccf255d3364a6c57eb6eb2b656d7ea7a56af15b99a7ea5c8ac460847da573588afde46996eafda4f2286b9d955d5367216e53d5e9b38c57abe2be9b2de66bf2862ed7ea79c68f64b3457eda4655f5cecaa6a4a5a6ab6725a4b5a675ac6ae8e3456ae2bb4f29eaf93858abccfafe6638d472e65797e77d94b2d74629c7559c9152d36557462d567f59)
(k 8 14 0x51ce34cc304d9ac9b65cc8358d3cb2a675f05ed3d7699a7c59d2a58899a72aed64b9ac4dba78db2c6be32d43297732ca99a539f2b26d93358d3c58d7d3ea723246555a7895d64cd36ca1ac7724ad4fb5848a5536af08aafd362c54956cd95292234d572bb4b9584ae6c689f4a592b672c461966698b157a922c49162d664eef15725cb75f836f065dd3d4310662bbca1abe4e2dd4799cfc29eeb19b43588cba5862976ef53eb22c4eb15640d5d4b959672ca59d3f94afcafa7f5b8d8bf57c92acb670c5538ab478c51775f5fd3cafd6c8cadaafb2e66e7)))
(br 176
(br 100
(k 8 13 0xb12caa6a5439a9430e96a1a9ee329ea1a7e5754da5a3c6693b4fd433994b65aca57492d2c71b369e9d13f39af6534aaa9b2956e9e19b4fb2c6cae92e8da5a9fc5ca6a9e96a9651e7f2b25217c45b2a8e12b6752db2254db0e2b1c0839a9e536f2e329f473136548866a5ca7294669b79d2eab392951e9633d9b8714a5e8f4669b67f252953cc9c49432f1b5d2284fd775dcb9194b525536c62c54b28db22fc73a9666a4f971569324f63489252864ed6f5db497b2baa6acb432caa6d7cafc9cf333)
(br 140
(k 6 10 0x6958db2abb675d487a5b4b0bf468ea2b327b2a6a26a5d19e812355a364e351c498e2b193b33529275e87352cb2c9d8a91)
(br 148
(k 8 14 0x15e46ab49d0d090461a0d333ca945352a529551b34dc68951d4a51445292424a06bab4b44696ca27ea3ab2a1e1ca19fcaeaaf1a63477d752517e8b9d755b4925554aae3477b1acad744e91715308559553fe34aaaca49555d28732777b53eba334aaabe2a610ebc598752d5e6d87523433811a653e2a4ce4aaada45253ca1d2c6187a4a8c355d9cd2d65b21df4b5cd551d6c58b749d43418da5952599e1c9998b1b533c38d33bc7b9d24aa6aca34cefaed6c4cd7e66925556b26d9fcf2b1)
(k 8 14 0x1c68dacc5f9669d1c615c7b39d0246ab44ea948baf43a94a5ea8449dc6a389dd74afcfe66b128e52d1b45d277192d24f5f52e66d12b67189f93b5f4ee66a394728e39e667194c8da668bd6c4b9626d99a7f2552246c3359e73ccd175095b51d3368da45343ad953a6349d5955a17e59a74a50e72e94a53565caa4aad2f5222b475294bd5088be1c7f29f4730e3fccc39e568bd6c93a2e21e9b99a3c619158b96599a4a9d127c3ab6e358d643994d1a743556f62af43b28aba67a35569e5193327f6527e8728c518f49390e51aac51dc4a6933aeaaa95b3887963276662ac46a3e7eb1266a32668aabaaaa56ea60d6b1c74d57d472b64e91f0f24eb8acebdccd2b46e962ca32a744ea547515a5e8bd2b5c624f65294754e9e48a92ea589d38c5e9a6ab93a46b2d9))))
(br 148
(br 88
(k 8 14 0x9b2bcbdb0cab96333cefa1e341ccad2548d6189f53d245cce78b899a6ceb2bd1621d4e1b4369e4ad275862fcad20475c6d64959a68a8bf45d33346ae346b268c9f6252724eef3169e454669773324f7348e8629f0f5cc5292a468bde0cc2609333ce944cecf8da4d9429caa4cd461a70fac9175ed495674a55d331de879cf2713e69d2f1a1a658e1e93c5c87a4ea5b0ca7c0d34a7a966bd8334e7e4fe664ce9aa490f4ceb3251a34ee9e4552b29ce6b293e55ccf45c8aaae67a2e8fadef652d3b14b1b4553f778a727c9fc5c599de719a326653a7e9f5908f27ca7a7a3eeb938adc3c4fdcd3b0ef49cf3492ca5a4e64fcfc77d2da75d0b7316964b949ae89b292a58d862d3c62aca46b0ca7a2e95abe2a22eb7758db5645994f8d29f155764f55)
(br 96
(k 8 15 0xad6344095ac6dc42bd3e7398661d4bc6d64a594b6959db8a9252c26d4666dc5024fd715255b35079668cd1e6b246d154cc77cfd435257e25ca189ba7eb426e9e49e879f27ea4a8c8b91b4569e99afc8ab0367468b7314ef1695b98a77d5d5910a237122353f4f0db6064e99a2b4334b494a8692355b6522e8f84095b359f93f778db56475d2c75d253f93d74b985b95e4fc8e4e5ed87998c1aceacd5d272caacd8d33878bda1499a7e974d17e6d9a525e1e2be2a3ae9636d155764f55)
(br 100
(k 8 14 0x136bf52ca30bf21c935785fadcaf4b8adb34499768cafd3652d4e3149ad6c7f465468d1571de30d0a28d3c99a4e91d0c694f349b28526cabdadd193bc42c9eba5ec3c9b35d21e93a9781a68c32369b1b727aaa548aa4aaaa9a29ea594b59f2b5d49493d545f946368fa2978b1b4833ccd453d0a52d333cd3586334cb8be8a92466944791148fa1e5199ab3b0eca33cef144793d8b4b02bf28cad8fecd1461fd195f9243f9765189b539e51a9d2666694625c950f2cd28d4b6190f4cd273d89d1c42757e5392420a92999e51aa5)
(k 8 13 0x38a34ad24e9d29449d96295869512a5689399ec34e8469f4934d461d343ed554b4b09b30ecea5a8c2b50e2b49d29aaab152a2dc93acc27ec34196599a94ad3cd6455965534a2535023335d594522c859b488719b4b28d5a30cb34d5555343f926cd10a574cd3f92ebf13e93a7e8708d2c902a3528ef13ecd15a55976872d255535ab90fa58839fa365352559666bf11a5284940a8d3a52c9b32ebdadcef296a4a7f27062334926c9274fd49aead36516e93d548da66a5d352ad1))))
(br 85
(k 8 13 0xb134d64d914357b242ee9e334bfa3cb4aba862aeaf34ceba3ce523146a594769cac5791e4f9430d14e9fc58abcbb5f94f1976328ea7d35cf332f6ab8912c4c98a94b24a59eca8aac5b23354b143a4a72b1a38cd254b199c9c9189ca5c4fcce2e2c477a5c43962a708f43adc50962af93b8c2fc932c45f94e91286929c94f49d3f6493f53d694e4c916264942c5b29494e4c90c39fa2ec522ebbad94b2c49528db21929cafc5bcfcb3b9e671b)
(br 141
(br 108
(k 7 12 0xd330c9da9ea729a9ca7e55d5517b4d346aad3d3fc88a7caca7c5caacfeea30ca7aab873055bb3ac4539734fc9fd57222ccbbbaace950a78f941162b3d3dde59dce4e4bb9fa8c2462a4b6f229d4f30eb74b)
(br 72
(k 8 14 0x276bf16653b04c334c304de4596752d861df4f52cf3692d2b89955d62a2c477da477a4f79aea6a2be93ac4c5a695f56d3b52c3beba2ceefb2d3f6a30c45acca1294a322a39a4ea5a9c9222c61ac4a329e39a9cca14a51afca74eb24bc8dbb8acab685894653c5434cf234d9493d36ea5e43bef2b6e844d9de69e56ba19e77c54cad754bb485d23453ac417ec3589a43a962791625194ec93294f2bae356d33cc85fb0ca11824aa8c9397e479deb3294b1927a690e59a9c934914657d7e6da765755ba585f9b64ccc5b3d969f19)
(br 80
(k 7 12 0x9b2964aa9434d0e7599a53d3f4ed3634d4a26ed2792d2608eb1f4f22944d94a691ce79cc8eb11a7d1665da949349136528bbd889b296a5b489b60b24668a3718a7b28d129eb699869adcbb2cca7248d085528cbd5898b4d2e696d3d4bcc8a5b454f19a51a6f6a26d3b39)
(k 8 15 0x9b28cbd12e518bb4cd3626d4e8d0c3599154ccb32d23fa66bb4d8c35189b53a540cec32669b5f899a6c4db0d2a4cd9aa584dd5c6d4cd762ec87b0c8b519270f29b53a7414e26924a7ed6ca2fca7166691ecea23451a66bb30d3aa514ba48ad2971a534cd266a5296ad0cd5d8bb29e668fa56f219aa5176953a85fc7c8c9929cd6c53a9b334eb441165d4d88b45d4a4ed3f6189dd7451a9e9fd94778bb9fa964ce77693c84d94a8b2eca30fe328ea46a74208d20c866d3c19da93b8118629e9fa76734d95f52da41a453d6c7f5b89da6ebe939de796484d8bd4fd8634d4b692ca459a24fd877b3ac4598653a8ca7cce7212ac329447d33528a5cd99ceb0a74b9335dafc4d93352a4e92b11d615abf24e9766859a5cad28ca74389525ca3296a76193f49d0f25c93a9c456ceef0bbb29398a93f99afd36c1))))
(br 147
(k 7 12 0x694646745ca79f415e9b25d8226caf5089729d22db147294913c8649b27d43887245b74b14a186305195ba6c5ea4448a94f215a910af29d22cf0d9a795eb72950e15ea1245b7591425694a33d1e43ccf4b95ecd159c48bad664a50d59a6a5aaa88325d5f0bb4388b2ed4a25d2269d996566d170cd64a732d2daaed0c57b323d8af666965dd670e136af21e48a5c50d334da9d82b1)
(k 8 15 0x2d6add1cadd3c566cb4303eb3559a391725d5919ac0ac6861b78110ecda7d8ca78cda1a6a6669aaad5ca48c3334524af48afcadac6865ec9b32cdb56e9f5d09d325691377356e9e2fd5da197629d4f47d17b1861d24aac5c26e1e8bd3c3361f434ed2babc5413697192cda385f90ea3ded5da79235d94753d17b194353c5352e53d771715f2315f2babcb4ce864d3d5db898225ca729f57c18a4919aeddca72e3672baa6d5ef234465e2caced6b617eacb0e8e2ceaba8f0f9188abbe574b22e8f8a7c5ec64ad1f13e5fa468faeca31766d8a195a46afaba973911a62a9a316925244d95f43b38b15254d52d4e524a4d9cb78f85dabc6da7c52adeae14f0f2f6afa86cfa794b272a5b3e8e15a244b15293abf136b729c5f89b58a7e2f33)))))))
(br 140
(br 172
(k 8 14 0x51b9d1722e23dd74b14f052b0ebb47948ae90aa5b0e669dc3c949c638f02a88e36c433d3a2d58b810cba3d450e33cc54a9b623ca71965eb8c11f3311ee36199e9d3cc9c23cb3539264a59e2a32762cb41d49d4a8a5a76e327747c084ab8ca397671d4c4ce4a49c27c7b2658733b2a74f229614a9d99b0d3bb4b4452ac649847a9e8e043d864e8f6785b58cb325a45e669d8af2f4b393a95c64b425aa3a3d0e4b52b276282ca52b0e2e1cdcf3304f99c3ca3a6638d9669895678a3a1d8a4ccbeb3c578e66599ee3aea4b274ea44254871769b2ccc0976af2de4e17621dc7272f2b1ccd560af93a5a99a76e322e99aecb2a5ac5a98579f4c52cc50d499387d145876507d5787d2cd6793d7652c1)
(br 165
(k 8 16 0x12915f6f0c394cad2346d4712d48e76ef0c3b2949ae829c9fb1b0c2cdb2eb15eb7d3e6aa18b729c61d3e6654d1d9dc3c13e6b0af2eeb6b9a3d961f56723d4e23ca758d865bd610a761ca461aec5f986c5a7c5c53859a9cb7878bd30c53bac53a451e132a52369167896abb29196599df532ad3e2f77914e71976b32a6bda3cb2b14aba1e14eb5274a56c89d6884954532176a7609f44a5124e9474a54e4b58a5dc5c5dbad0e1c72d47471867a64c194d9438e5a306535d1c65d87d3449167d24f269d736057514a99ca4878c53399e5ad24365c699a52a4d74a99568d9c6364cf38eba166e3b68bb33cc538ec32d2671d4a84fb047590e9915e6794e62a45b727)
(br 81
(k 6 11 0x2ba1f4a53990b334b53914950447ce63eeb09aa7299c7ec63151f156ad9373346c7799f2ba7b0c95a4638c8f33c42c3ce799c7446d339a85dd3d47678db5d61f3b)
(k 8 15 0x147302baaa233e4a70573b28b347ccf38ebaa4a77270ab8e838eaf273aeca296bb3918649d4fb294faec6c4a6aeaf8a8a74a0c6e3e87827c8548ccd1b048a76669193946e3e87bac8788f47d0f998ab23d2260abe9e2a6b530443ce64292e918e8cf3bc71c75250c9b0891b8ad3352369cd9c46d0f9aa4b759dafc136af25c9f9394f87a2e47d270892355f4f4ed924ed4f2d6478836d18a569a44d95e7d4c89dc3d4f45c54ea2a4871d06ca38ccf29eba96c9d22db1b654da5654a5999732a6a1d9cdb157b3ac6c32a6eb9c94f2ea2d4d1b3c9c5facec3a4981654910d1e0ae76736c6da374f27299a36c3a08b28d14e9539ca9211eb293b4150d49b39791d5296dc9c4a692eb28e5b46ca967246cab4a6934fae8eb4ec50e4edb969532ae99d04bf59cb3a64a9b0423d8a52a463a95))))
(br 146
(br 142
(k 7 12 0x143292a6aa2b78b1af8b1151a1a6459a46b32716e49d4f330a8d655f938a79993552c91cfc26cbb58c9cb4a9aacccede8f04cb8d51939591029999d8426491719b2365438785670e2c4ff27a8887a9c938bf87ade66a589916f69296d99fd4c4ae7e2c46c97658d445796ee3938b74fca6b9e66ab)
(br 102
(br 76
(k 7 13 0x9d1024ad3b6113a0aa6a2751b2914f4ad3a43d8b53186a311e4cd1f64d614d53a2751fa993349dc647d592874f4ee52ad08f4a4fe499277188f1dc5692e16e548d24f354eabc5691a24f4fb091f15a2e91a8fa9857c9dc61e4ace548d4e88fadc9b50c51cbac50fe8d54652b10eb13b4f9994b4fd2d8b89d286b138e4eab)
(k 8 15 0x5dda67f290bb2667f2669394a34ac93394a74399512a71547963087abcb31e5274f4ee524ec8f8822cb223126650ec69d9cd23141167baae33553722d490f23d67b0d3d3ac92b6a1a66919438b9538f89d2c2649e42ad1a3cd264e2671f49e7653495a2a791c6558aee26a62cec2c91334af2268ac243e9aaeaa3290e743d1a49cf349a78316a62c93343e528114d2c90223cb334a7469a864b54b8b9437395338e4e79acac45695e29e95b25591e53a45cacb9d56256c91e6c247ccb1cc5255957d3caca923ca7ea6a1156316a6718c512771aa779284879ce4b966b224ee354ca98977187f559641fcba38d4d17562469269211eb311e4eac2a9ac4ab6483f90ead2cc5993e69ac4f291))
(br 157
(k 7 12 0x252b7a74908c99fb0c2764217e7d2445fdbd2954e7eaf1de2cf2910e2bcc3679de9d9fcac4fd5e4d9c62df3f52d3b2316e5389b30d9e2dd6747d4f51d7f33187206a626ca733ac3a5c58abdc66a461db3811b236d32649f443962911c627c69d9933ce8afc3d653b27)
(br 147
(br 172
(k 8 13 0x4cd0cbca82d91ce5dccc61c7f2ae86a09416c92b53d6799a742c682a497ba3a662cf41524bdd1d2b257212cea7a56b15592b484b115531657474cd3b6f1222470e28f55284c53f8a0a8e99aeb871fd1e504589d6c38c532ceb3fd1d334e895a82d916a6c9d74729f3355d845996753d0e2cd22286732755e1b74355448b14629cc3c94f2ccbb58a3c4cefa3aa74fe1b2628754ed1cb3ccd51ce851db2872de57c8477a9e2a34357ac4db55d4c6295a2faa6b0cab4e9a210e50d334d95e6913657aad620fe792c442a6c58abc879b2874c8579a4ab11e5395ead16256a6499a9a9d132cb1661a5624eb3c55af458b1522e3)
(br 72
(k 7 11 0x15313e6c9129d38c4faac719e4586f23c8bd19ead2d6922bcb329c53aad9321156718c58b9d622549326421a4abb3a1c38c9d5793e6996634ca4b1422c9b478e64eb24a633caf54c9d29a53d5357e92e334859dd46197a67c847320464a74fe26433a8749224bd34c59b2556b1)
(k 8 13 0x2744eb24559c74b36ca4a9ab1155535622ecaf59cb14e8a0a9b6357c6da97557191551d3315eaaabee314d58dbd5659c26caf58b8c3af0e3fd844495a5089b21c44942af58aacab951025697a0e3aa9a53a16a569414fd3a87b38e30ea40aaca1ace34a7562584e3a58e318634a75793c8a88d2b12c2102b52f6aa546cea5b642ac6958de5121b29d38cab156719a533810755b95e599615a97a21ece0ea9da58b089e9d136538a09053a55ea42797a52513bd13a5393679242b3a9e4288f46847abca72ad12870bb4e956db648c922473204ab13a55e55421c67910271ace87181ae92e40b6d327d)))
(br 97
(k 8 13 0x4ea44a359c8ba1f4b2a24fd1fa1ddc8b89d4a63e95e042756728cb1a3a866cc4e9c79da589d5bd5359ca3286b18f8d10af3eb249159c50f0250d413494348ac4ad9de4a6874b8b8b199d8c52447e7e878ab99b24d15f98112b2ad327d2b655a45462fd6725259cab8127e87a66692865262aae8e691588a34d5412ee9488b2ecabb78b7316b7171c621ca638cd30f19e33e6b33a5d3ca794b26d5134d95534a99c72da383d9364ba8ee32baa8d4e8614d878bfa583451f532ace396d1c58a42968b731697410bbbdad2456ba43ec6a5d0e2e28ed33ac2bcbf8b8d32dcc5a38af28ceba7d2e5650d672ce62a86286b78799f4f196bda5aa5d1e6759)
(k 8 16 0x2b42ad929d29699029e95d2d215b9765fdbcab34e54689292ad322acd38117a22eb72cd3a11e9b25c999769d2ad922ad4221cd3324bd2568faccab4c9f443a965189d5fa4450e1e43e9e176e72fe8e11e50932b78bd648bac2a9a5227cdb26a53a3e95a1ca32fd3a5593f43c6c96a958bb8ba1f4b25a5d8b7a5a1f5918a2744cca59e64a8c5655a23ea89f59213a7d56542db09d54cd243ca3ccd513e88f38cab48afc4491e71956287291b22ecbf33d1255c094d554a4a9aaa95653555b79c79514d5765271e04d223c9d4888ba472d17f0f19f33acac69eaf))))))
(br 149
(br 157
(k 7 13 0xb715f39a9c2dca52b59e7787353a5c4863e77a8e5755f5649cab381554a593abc4b96b2955557947572a216253a39474aab649d5771d846296eaf8d90b6e3578a724eaf34e3e565df5319e9a83e8d3b39673fae957aaca4b4a7222b2914739ae95b38d53a6a6a3acd333cef2bec392b27b68a8a2b3922aa8ab6c95648aca45664ee354eaa12b274fec29d)
(br 172
(br 78
(k 8 14 0x13318a6c98dc8adb270e73bcd92c4d19f8cf39e672918675a4e5f6663ad23b6d443bd86938efb6ce44cb864e533cb98b54dceb582cd8645ac72215e7596329b0c5414a912c4b2508d1948992c4d1286721432739d3f62471a6739c89275445eede71ce6db5d3162b733be9c62cd8b2b77d38f220d199ab77d186e3b69274fc3594262ccec34d27e34c8ba9f4b2fa506c33f619174fdd650471d1c90855b64c59cdbc4cc564f55)
(k 8 13 0x14b34c39e9b3324e9f94b1873f8a93fad93f24eb6b3ae7a882c69ae73445fcfe677d19a28450c54a724e5fac50e3bd2790dbc53e2aa383dce8a15549916b90a24d93f9334552aad873ac448942a3a666058a890c52d9669915e61b655761151aba663168e1874b55dde8b8b3062a2d56ef0ad679de970876089755887484b34a9552ccfea7073608a54295f4badc264b15094ba195f59863c095f4b54a506aaaf93b8c314fe1fd6e156b7a7981295552dea79cc21d21aa94aab57862a72aae948a9627198a878b854666bf156af2674f738718b7a52d6a7e3c9ca4e5769669a1ddf532924c9b25895515aaac8469aae2dcd3316969fa1cb32661a260df54b9fd35862c49914f67a2e0f2b173d94a79ce8b9824fda34d2935d6694f55d174fdd729))
(br 167
(br 102
(k 6 11 0x13f2929cc9c3fc5c5b88b55899d867ee70e7ae95aa3939524c92c4a9a84aa518ab4a67eaf122689ce8b943193519fafc459465a4994e53a408a5d25398d8e7146992c652cf)
(br 142
(k 5 8 0x58c9d4b4cc4c9036114e7785258b4b6797f1b0bf9f9ceab1df53)
(br 97
(k 7 14 0x4fc8917a448e24688934e044497b6d27ea5312aa9331d6892f53f4193355e0ca4a9aa09414feaa2ccb2a9ac50d22f6da52d55637510e27252cfd3a274a55a85ba743fa6675a1592215a222438eeb4948afc2bccf5767255e9aa0893a7f555bd6246cabcfd7e49d1b0ab57cfd0f6715594a6aa08558bee72fccfd384399ceb0ab43abc8b448b7ab667d95419f97b4b2ae316969f8b694a68922bf8f99ea3)
(k 8 12 0x14b2c56f7b292b555c33d4e59a44598cf2cd6233ece1cdb69b15fa58b358a9499869504b167843d2d57778db2ae872c64e36cbf10e6d9bc9ca66a32c25046cd5539b7cfc349ce1a4a546a253a1065fdbc73ccea652d572aea5c5c9c8dbb58d9aa94b272ae55d7e93cfc5fb9d562c44c96222b55d49a49c94d5767f8115557672999155767e7d2669f95558a9652af095163271b658c5d6e5798f2cc94d349d539292524ec7ca8cfd7eeb))))
(br 142
(k 6 9 0x14b27f69224990c33459e52d8b490992bf49939dee303cb8e925a471d2512524e73bd33612be57d6e3655e1cc818f97577d4c5b95e49d57779337397d5be7eab)
(br 102
(k 7 10 0x3fb0c9fadc97042946c94eafcb7aa626aa8a5b694c95347d4729a96c5d9225d1b132649429d236e70bf558d12853b179c91b54cafb9d47a4db42ac9db2a5a9a871d94cba88e316e57a74ab648cf0992955ee316e57aae9238cab2ae99a6aa6b3a5057d57d73b6a767327)
(br 147
(br 78
(k 7 11 0xaa9e4b08e309eafaac8455a5459682a8a9a2d6aab12da528d94ceca136b72acafbd8af085a75ccbecfd960eda71bd3f39b249aaa22ac43abd9229b21081a6a55b2890c943935325b636555545629916faa82c58657d544c96269c0862a6c58abc87b68b513fb3a55213e89fac54b39)
(k 8 14 0x2ca44b3cc516fa49950d239e04a3db7221a49cdb4910e6a5baac42454edb13f5bd9c1a49567d2c538b7b78a7af9de0fea72dc53d7c34d4e5bc7c99ade39ebe8f8fa47d4aaf3bce7531325387f33d2e22ca5a142656e5696259a5d0e2c4d94e43ea65810d92644cac586264d9a08b1aed555e33c971c33649931abc608794a8fea74889515eb152b8c52a963ac8d2949126d6229d2a5555112ad9448b72b4a536532812424b96e192872969510eb12ab2177877d54db087aa9a2b13f89739c73a6ca5af8a3b9cb79f8c936ca6a54a19428a8a0b8eab2118a295c658a1d5eab))
(k 7 12 0x4e9021f652bf26657d9c4a4812669d5fd5ca99022fd3b5f15f283815b57e53457eb64aa342cebe699fc43967355385395ed350d519483fa9c5beab2145457ccd3b1f05396eb136cfe13aa71b6970de3fadebe1624aa755f1715e4a57e2a29d29aaeca7033f)))))))
(br 161
(br 113
(br 147
(k 8 13 0xb312aab1562ecabac9fc5d88b1fd562456626d4b32c45936a5ace1e8f07b32c2f5162b4e74b4786f43c8f3161754fa5a2c459b67f5989512a8b0a1345667f162734db3c52ca532ca5ace1e244a52b59e1b6998ba5c509320d255a3ccf17639d3d361bc8fa5c42a9f4b618b152adc559595da762ee961574b14260c74fa21e952426d9fcab4d859acea5a54b15294b29e39b24cf1169da96c11b690b2d22a714a30cb72aca50b659a66b219ccf4769616e55b04a10c647a451d18699a834d0bd53a83559092155d330fe4592e31aaaa12445692e996d9594e4c1116238ce4ba525296f47a659a13653a2c4c89b4594e75099459c422d869993253a242790f459cd62af)
(k 7 10 0x55c4b84bdbc9096363578cd15f4fabc7c9c9862c5591214fb36c625c485394bb36af1719a578a72c6c353c4bb365a2bd4b2ce53c754f1922b4af4ca92cd9ac3c58ace139b6a7cbf51d9a51d0f17ea3b36b212a5897ea747e3a47c57b3e9f33))
(br 119
(k 8 16 0x23d624aa24ad0b1c0921b68bdacd84b98ab275122755a2f55d12b654b6c2910b1206c2a985892b65116a8d552d9485dd84d14e956a52aaa68d322d7b2ec23caf45921a8aad62574b6d36ce15a68ca429652a8d8696274ab24e2ae42b121f4b59ec6584aaa9b295945947d94955535655b4afb0a2d67297510b7555655365259673172c29fc3eb2c30b152860ca4459064ea4694ac4bf578a5ace3c88b58c9c94c5d874f13a5face4a6b33b16216b2ee4e8fb082ed1eb12fc9cd66a612257ac49548d571d)
(k 8 17 0x48b0ca78bb6889f9ac8b24cbb56b3425c4e4399adce99e3d3f22d865b95e5dac45b92ebf36c578bf2c58630eda36cbf3e8bf485220ad9aa64a7b24256e65f9a33966861dccad344db0e7a795a68b34caa422967e334af296f648ac487aa2668db2ee9e9dafede9d16353ef2a49631626dc9c5f9b67d17e58a96aa60cb1b4d3929e75d5d511b727b282ff02c3302af1d6a7a4ea527ea8a4ecda6ca4aa8ad5ccd19d97e12aa553c9fc753b588af6d87926aa8a64c94a468d259b53)))
(br 143
(br 169
(k 8 18 0x2aab394735151beccd3f282a8ae6506daa4a9a284c9346aa1a287192af2e691ce9552aa7d2d6bddb491609494cca0a42c1b38bb25385176c1588af245b627f811f4a39474ff023ea1c615c656912af29291292a54ac9cb39b627d2229b3f4cd4950535619275286dc9ca6ccc36d6e93cfd5f4f1736096d1f52a27ca72da62dd462afc93a6767618971824ac9d222cead14f4f2fc5355544a9e5fa7421c839392ee34a55e48453a4f7512a90a4e99d9d4b3b2923255da08ad2fcc156e6a3449913294a927f282afae6c12526169295938a8ccd291833526abfcfec628e60ab7350c99fd3494d245ee4e8da7f41a785fa1c389a2a4adcaeb0a3e97e979db343055b5199a6d97e57d3b2f26ccfe9a2f28916266a66a2364589465e59a19b794aa66824d4abd06931d)
(br 148
(k 8 13 0x19d6f1b133ade1634d597526929eabb0ab7e04254a72d4b7b39b67d16234c5897fa93495d1a70226527544faeb0a3408a4d355d588a7b23352ae9ca6b6557428e6aae95702293551164ba424ad9cb2aaaaeac4bf348972ca9529229e6b211024ca8c9dafcfac326aae8aeac49a8b1aee04aa48495155909b65fb046d92a9914f2feba48527aaac4d22fcc12644c9936512a519b65fd742fe729092136e4f553eabc56d4fbca92704d0932d128eb1a762bd9960e6a55e4e2c4a3a65a77930749ae95b2735726b4f544c19a749b2893de54926a93aa2c91168bac4c5b42a4b469acd2bab2a6a0c9226aa4938f42186c924e9fa76b1418ab94e3db245568e9fa76b15789dd55231c6c924649eaab1a4861a8c61951b28c39ab3532a5)
(br 78
(br 113
(k 6 8 0x13958ca3a66c30af9ca674f29aa7a8ea08b7294af9c8af99c9c14341ae94f9a8325876d24f79a683ec9eab3b)
(k 8 14 0x3aca6a729ad3c3adb23ad93552729da4f9d141758bf3ae76336af3ae4e2e6c929f6728cb12fc5f8b5876d0fe53c5fced5e17ec96192136c7f2564e7d1792866a344a19c85195b35056cd6f35129e68ce53259450ce45b91a3fd3d92cd29aa08bf3366a908a7cd541b68a7ab73519a93d373a9124255d5b9a94d999779f93327eebb19355449cdb563669394fc65176b39b64aa2499ab452b464e53551122449794c85db0d926ccd45d8c98aa4f41171a6ccc6d8af30d7739a79514e4b8abeada9f3514a9caa35d19a48d3456d4f9a951ae9694e461962bbb269b9d135ba94d54642296cf6d9ddbc224c95fa4e4e54f5b4568c95f9a45f9f490a4586141a7b2499147396689da674d0e65a8bf44cd46199a93ce54b1b))
(br 113
(k 7 12 0x59d17062d46722954d5266b571579cd7c9cd1c9c8b7998a8ce4a8adaa4cd59b63135506be5355199c746796e165aaabf3951ec62bf412af3917747b98cf2dc5dabe6727057b14b754457c9e7255c66d8d739a95749c61c6e8215f2755c52986b799d3c528264ceb32de4e27e6627d7630ca50ad6796f2717ebb4b8cd295460d928e7290dbc4cabb632aa61aba29533270bb2964e28cb15bccd5f3b)
(k 8 15 0x292a6aa35f2bb5b2b7412e6adcd4a6a93334fc9fa664d5332e73fb1b0c5266aa8856cceda4d53fb1b345ccbf346b64555fa095b9a94d9995b3acdb2ee7f1d13257d3f196e614ebb2c5a22ecaf21c5dac51222c7b2ed5b2726aa8a4e254cd2fd9618a9528c5b95ecd459b61bd7348cbf5dd3c4cc4cd3b5fa36be28cb329e6a29da62ce112673ad628714e59a464e26aaed9cbf18a69a4e59e6a53cab8112e314b74a932690b74a935519f428d822fd622bab128d336d1625193b5f94d4d6ce90a458657d3f4cc539673526a4d4b7b1b0ca689528c5bac6eab39351628d2dd7f3b0c35bd3c2db3952563275294d17e0a35bd069ec913330d853b97e2c55a4d5a216264ade9f490d130546234c134566529621dccf50ce453d65bc9922b66a28cb1296726154f344ada4a659b1b)))))
(br 164
(k 8 13 0x7191f3529622ca5abe9e57677292ce485679ca829f8e34a6771b09fabe9e9dc8c48ada5289db8d1b3390f2d6de2d4fa60d912da59e3a3252223d4a2948da7767644b9e0c1f6f2469d8a58d8a5948bb59d3f4799d62534a3d55291365da3caa941474a3d56e691aae4230ca50e3488e352e6c558c5324d129652a99f696165a5d8462a8eab09b2eec6a59995bcbba3a76e313b6194e688871e53229aaeded5760ca43053b51ef251f0e21cb1a08bba7d4eb327)
(k 8 12 0x2964d9172914b2fd562acbf9a8acb145f9f6531714b38cab968aba089d2ae7f2308ba39159aa5a0bba5cb4a5ce427697358bb0c16633d2a5897e5e56fb3ce636506471d15994a3a38ca5acf6f0a752ca6362be473b27e9c89ca2c9b46cb7a829fa56ce5d4157732f53264d04c0ada8ece45dcfd62284ab0c5a38af2aa59a6ea77b2829cdac2cd623caeeb22ac7d1e46caf65a9655652a30cf32d19e5dcfcc5a36718d9b0d069727)))))))))
(br 140
(br 172
(br 96
(k 7 13 0x5145c8bd9bccc2657225e8a9bcf461ace52d6b59d793e8a90ea9ea8a9a994a2a3ab95991d4f53598ca49bacea19333e8e709bbcace6b17e7d94a2426ccb93952a594b4a4bd0fe99428772f5de36cc90ee65a652e5f9294d487152bd24e4750a5492e9957b8ca9a6a2a671b0c71a6d020fa988a88fa9959b0c2cd32af07d4ca6e52265731504dca545409c65153d16e718eb3514f94a7a99c74a1a657293)
(br 92
(k 7 12 0x7d23cb323b3128698ccca8abaa2d1cad8e7358e72bd1e54491598e72bd535168698cf4a3947a18fa4788194a24204914d93e4c8852bc2b64298af54e17b212875117a9144c5440a42989de5f93e50c9ea4521a4850f169b2877b52d6bab8bf57b8c4295e5ad4f4ce76245ce9d147b3966a195739c6b1f48f19343408ad584e3988bd3252238e4293)
(br 84
(k 7 11 0x26d3351c29652cf38c9d10e2654a758eb2951d68d441cc64a9c930a52f64ee3b28a2b3c9338ea24484ca3ce38aa4424c894788abad272951d359574ece7494993e91da1a0414b5d5951d4dc4b54ae34295a2051d296c331)
(k 8 13 0x4d456ca4214b2488ad40894a151ea51532054a5166a94b3c174855296a29566e312540856a066a4cc2caa290a154a9d18623ce3528af5687d34ccf32d3a214b4aa2a528cb713aad1c614a634eacda21ce9d136a32941ac771f53ab728a52ab44b91e49ad42254a4d8fabd409372045695e59a9c930732149761897a2842accaf2f64ee316156c545696a0e67921e4e30c9e32e2a9d48a6427481b084e89d18cc762166e314681c095b25aa2d1c4a93b1590825d865953d59946e30b3a99c71524c98af68ba5a739315f95e59a9c529465f95e9d4896551485342990914c91542ec432d867594557c944cea64cc7f97dd6a2c9))))
(br 94
(k 8 18 0x14b4f45cb0c49d3c969439ecec51d3b54d5d516fa4f4a39aa3a2651d26a92a3a52d874f27b3bb8a042a6b2a6a5d0c54c9e67a07192662a66ca8e9e4bfa58c5455b64ed1d5184d5734f15264973451455cc77222e428d325cc749ba365ccec2e537629b28ad3ee291266a597e6d93d2fd4b36ea62b57128c9eafcdb52e7636d4b2fe8e1b71d49c9bcee5f51145b283666ea2a36a922ec9126b9625b1388a91c6b925f3746d0a1733556cc49a9314eee228ba12a2a2a04a2cd492dc57245d2564c84a284f91d4c9e52126b4b2632f28d8613251b0d1d3e8ef4dc8146d2226a6dcf52128d36c1)
(br 82
(br 100
(k 7 13 0x15327196b0922a8d14488a354cc4517129a9454c54f29e3625a9ad8485266524914638ca761898b3c9328d524a545579cc2466293848b0cb32bdb21865995ea7dcca33f8a32fc94abd1213c7b498b32bd4e8f15e516c25cc6f28c922fca92bd0a28d329d2525c5894a67a62529a289d28e6ab9)
(br 148
(k 8 15 0x5754b59c2ccb742ac21455b3154459ec242a04a5a5e5f93b439462e851a74e24bca35a5510b328d3a409c64c4ebe4d74d094f576922cd073d4b50a20d494cd5ad11674beba8ea6a23c730934793a71ce8cf07b47a6259b2cd3b08892ccb72bd0aa911f13b3b24ce22fb515a5354f5452e87910298aa31d0711a4616890220d71576633d429354f55ab919e2759632c12acb4796661b086921459a96b3a5e51da427566a96894b28c59acf2fa887711ecb2150299)
(br 154
(k 7 15 0x8123ca39752b67a99a9c54d4539902cf166e31662d49238a74b3a962bad1c48c32cc599e43cd2d2f4845bd4b25d1e7197490a6249ba8a3c852fb08579cc8f56b64a5a421165a93a610ba3895a7325e3e12f1f7196f5754b25e8e5d4ad9e8ad58666b90479c7652249d38b6238c4eccec2a90cf3884b9473d275a232d021d53d2752299)
(k 8 13 0x186c490a56861dc69296a4497d445765f3106f28ea654c7f28e8ba5ea74792f2ccb57189dcf5454c497dcc6f0e6a34eb447186f28ce62e228d4531389514c50a14571b0aa45152db08d31739ea5e51b0c93b3d224ed2fa888f38c9d68a644c9751c499688d12a4999b838b3ca92a244a668a52ca5b2c5a966d115e99718e36247116e96aa2d92a4539c6994087f29c428d6a58b39790ed91b249aa453926994788b28cb7b26a5dc54951561085539b271927512967194e49cc5731d))))
(br 100
(br 92
(k 7 12 0x13d7395f5324e36e9e6768b4724f2f089a2cec276d1277819e8d1a48456568ab094598e248ba665be9e928456557daedc427aaedc5613083890a4cd7545c08bda9f5d17e6dd16a329145c893bbd93b524af3984cced45448c89a2b0d4e9f35)
(k 8 14 0xbf2544aa5c99132b3097a5a5e5faa4a2a622aa8c23d6612e47accb72763da9e4e8727a23e964392a908a2cf53222e8f4b87f11e97265660fe33b043f8ce4ca4a9d22ea594b3da369da5d4e23e96a9ca9acebf2628f51b0c8da96a291b52e9e2867325e764ec8b9389a9245f9749ab066252c97c9d454c4652631b24e49d31a39274c65e9aa3d662fc4becb2726b3154854c8b47b0c9da5e29e6b3151a444ec8f276976d97e5751525c90c9c9ea433b2c22e9833153860afcb69513068a98cf41ce87215b893a63474d4651a31b13149ece6da7b2924e9883d9fea694a6a8f59842b0d3126259ced469b055c092f2fcfa0fa46aa4859888554ce64cca7263291d61466da469e93d4d1e6253514e49aa298ca425d124994e8f152449ce8a14e8709242a4abf28d3aaf))
(br 154
(br 76
(k 6 10 0x47c306972945428e76968913486b1233d4bd96c30879ea5e1dccb24e9624d471d13b0e71d9e93b6d9469b1b628cdb9d8d227c4bc752f3b926b90e22752238cb91663eca582af)
(k 8 14 0xb909f2b553313443e912344b54885b9276f2e34b12644a5d721b2479737110e4f9265154898ae43f98a49a4aa934c744856a4c4914e88ea5cb6a3a3ea2491608eb26c678731c8d29112298a75a236cb724c4d94e49860a4ede612624c4c35d0af13d3e6d8a72756e38c4f23a6149d2c988699093347d22689cc24492b08e253d83155c9d44e91d2c2eb5a8bf13e75ad45197e5aa74988fe679314eab5a22449b25c56c7d3b1224b946e70a7b0db22b63e2fe7673a7c4ed7e2b5a69313e4d94b48516699464badd7217e9f2dc4da4c5b9364998427d86488b74dc545392630d3e24d6f4b146739264f96e97608b933cb513ebf28d2f0cf98ab449c9428d265bb05528113a568a32cc75ab49d688611871513e57d2c9490297608c14749125e5fabd528d))
(br 142
(br 76
(k 7 10 0x1451833d12f2f2545492ea31de4bb26306d23bc970e260da593c79bcb396751a976b19628c62968c528c60aa469946b942a042aec52764d996a733e7a55c65a9ccfa5adc2dd022456a52d5234d72204b938d8293)
(br 92
(k 8 14 0xa72bdce8709b37ad6c32b69d9364ec9b3793b16c9bb59b69f18a52c9b53adc9491245d0a3e8609c6852c2719827d182a9988892887d21489262d934cc22a4891f4e22fcd36e45148a4c6186f4f9b610aa75b830922851667196e5fd2d267513e2873d5ba7612f75152c18f8b73b8a37393b18451d2c8f9cc60a4aa925d26122305364b9473d16e2fd7138d273109b2a58292d450a8117e9e93d409a212e9f08bb4b3271a4e6269)
(k 8 14 0x910b32bd0f6708d539672f15e4f8e349d2c1d6a24f55140ad45b86f24a5197e5aa045196a5fdad2216e98a8b754ab442d8e2438892486193e5b95e6e2fab5b0c93718449242dcaf3718652d26e33a85738d1a26e4aa5ea58e74392752c454dc874f89b21d26a7126b522ea9adca340b041bd9e5b84db04d11b65bcc53e0c3313052624c609a2870c2af2ce9b0af26cae478d1398874227c932dc26c914f96f371949490a928cf316c22dea6731268fb88870e647a7c3991e93288911c52521498a8a47a4cd25442fe6f3124561494853051a1335f96ea724c1f45d4f82149b144c65285494439363eb0502a9)))
(br 70
(k 6 11 0xa7aa2a4b0417eaf988faa9264344d26058f5aca5adc933e94f54663651a2549335d153251835f8af30ece34449b069745)
(k 8 13 0x9daa4b915a574a7d94ce95b4554856d75455ccc44f9c63f89b67b445a8c32148922a55061cf5154acc4a496a449f5826895129eb48c1a48c3a8c544945a9c485a884e9c485988bf68d745bad25766227ca324d833d5c9d45b8a5a5e8a90a32e4aa914ba2b05d613a5b96ad922aa2b058615a5faa418b454c67ac14d8935a456d445b94fb4aa2499cf250ad4970252d81b8856d3d25b4cf455ca7a4ce7b08e7928db29ea8df44d946754295b5d0c34498a27ce749d1572810816285738d823acc3344d230c619d64db455127aa5acec1a2871204d11b630e5e53f1ac0aa29689b30caf8a857d2c97a2b04fa5247592f93d74a8983151714093b2fa316896318b7d13e689874960cf468aa25bd4b49c9760d157299))))))))
(br 144
(br 146
(br 88
(k 7 12 0xa497297a8f450b0c9ef654ce64494549efac925a2e57a5799a2f7474be62224c9286b9a2dc4a499a11b718d9b0dec9f9892f2a67f93844b24b9a2d341a7519795b5469a69cbe8af25d4b335c6b7dec52d5bd0b0e22cd268a2461a4eb5a389bc9cd326eb728b5107b6195e5ae4e2fe2a66d0ea759)
(k 8 13 0x274d1131d08e3ac89b0c29334ae45ca842dd3a27cb739c4db6466a4d722e5428123452d5e546ee2de8aa96c32bea4b36c65846caa33528eada8771536621c7535d55116f612a254d51bacd4b0a937d15e2454e5b9734d93845d2f659128d15157d934b99a32edf710ef4b949b7a9659d6b93df42459644d368a1369749c65889a4b8ccf147a486592650dcd49a1c5426cb72bd3a50b66b2c90aa9a5319a931a68399c7531864dcdc81ac84566293a6caf6481cd364fb64454e34d9464f9d44f94323d36890f69793e9316e26f552aa4f98673d0d314da9d722e542bd))
(br 90
(k 8 12 0x2c47196260972183291b250c748eac460af6f26c57917252ca5356888f284b9a97275162f3d162a38af27ccf24c5c8c12e5873518250af4a28af93ac5c62768bb0c30db2890a18e8b0c75625ede430c938e94ab99ed0c21cb7b787b4b8af29452ae68a204a52f42d7796095b291b6b5d364e2042dd8329294b12f4a49734d9dc7c2850e4889d254c112ab161860b65290d94bb0c5396294ced3658471528db0a78ea529f295723646c973352f45bd9e71aa35909f2dd8256ca64f37)
(br 83
(br 155
(k 7 14 0x2f49752c6c97a428ad16e8525d4b23e9c286c22f6ea569535ad4b0a15bced1fd38d32a7271927f127a9a3ab7e99cc5eace2f62e142a5085305363fa4ebda991a9794349d6219f43183351c667c9e3a890b3296a1c5d86304a18e94b97b2c8e8959d89b56d3b39935234b7a584dadd0a27b1d1b25ccd4aaa6a9eca64e9f)
(br 143
(k 7 12 0x2f45157a64cec64ae3530fea28ba5c45c91a52b44a114ad9ba92725d82102b956cd4938cb27e7646ca2a86cb1964fced862e51b17f6f54ed74d19632c57d6e8a758d34d53d9d8b78fb6313f735ae4f29)
(k 8 16 0x14b4b52715956d51a2a9b3b28e52e6a968b151e760fb355645ae5a2866b1d09b9aae4a5d145e8fa5c8af458a28febd2bd36534bd65a972771d0c3251e4e9355c51d0a6ac6a215a5fd368e5662aade64ada8e8ad857234460dad790fe2f64e2447d46b2c29ac32e68693a8e1f596ad9ec2be86a38d15e5713069693a2c53535a192d1974d4d68e9b7185c992a4a975b8d8a6ae2b92a2c9a2cc4a1af65bd6749dd651c64d0d968d8a2973434c4b39d91d1892b54aa2ca45d4ad3f983352529aec5a21376756c2e68626ece2e51e2e5431d1a26c8b16495b5ccc4aa8c9a1a97271625e96130593458b97d624c11715c96250c741b2c1285023acd45151d589822b4c15cca43fae2a2af6f33d)))
(br 104
(k 8 13 0xff7552cf55138c5997e2856ecf13d544e227b492e6c20d95bcf551baac4a2aaa16e5254b4528a304ada4d563e2c2a8cb475a4f559b855ef69b332c1aaf2715a39a4ed30955156267ade7b29079224d94684fae4274f26c972b32dca13a8398834793ad92e54a5546095b3707f52cf653350759a8b733e3a0e6d933c9d529752b56233c67c74a525aaaac6624a49499ea526228aad5d66eb1a4871cd467a9438eaab1a1d64b0a5a5d66a2c37d4d4ada8b8917e5bc5e7ac9)
(br 97
(br 92
(k 7 12 0x14738c5f94728f79598d92f5c73d1c638cb1779799ed24589b23649d2c4c92e2a29826b9e89f25dc623cb72fd35534ef38c8baf33da3d0c2e8d9398bf1369723d1238d292753f372c6a1851e878b4587325cd32de3649ce3286ad2fed61cc8908e98a7e771f)
(k 8 13 0x9ba7c9b26212a8f1967345e7a215619ba944c48da6a5226caf2cca59aa7422a42a2d4b5792e29b1f40825e6b1f9ba361131f4dc3acf652c115a23e7a7185e6e33d1b2a4ab2e327a2d6a5d0dc7bd2e85553f4b5c74312d474a4d35c7311b238e9294a2e5c6f33dbd8954dc47d0cad23e47e86bf24ee33988f15e77d0c5147323e873d25a9d88f5ecdc4eee2a68a594c7d12b10e35168ea88bf2ceb6a263e51471c7c4a69aefa4822d2e58b8c4497f1fa19514d5459b97d4d439d34348a6974853f93b5b6e2a2984399124c56e5188f578a4b0b124514a57c5e7ac9))
(k 8 13 0x1964fb8cd909b14247b8cbf58d1c26d4b5796e1cc5ea3c28536b708f28536afad88f718c92859617264cc4609631d193455fcf423a932f4c95caa64e95310647ae5b251c5c572a9a8b3d589c7430b15b89d658b74fcdc649a69d96132c5dd6755e96a3b8e6217298a8f2729b3b8f94b454ef47c454bdcba5c67c9d672a747a18b111c8916e7332c6c9c66795734e529f9b8e3142cb16e7189d65cc42e49b5b95f4307327d6e65cde2e8b))))))
(br 138
(br 148
(br 146
(k 7 10 0x2925259a2653610f3112f2fe628d2655ea90b711a4edee621524ecc559a8b242cc9b204c91d662266c2526a2b9093599862fcb329c1768e366669b9887395f4717261d2551ac94b0af335593f959ada6c5c8d9618c357a2e9eb1)
(k 8 15 0x59d827d28eb30b34dd6c71ab625d2cbfa6aa3a968b2a21674f13ea7d9c186670fa9b2ab6b4cd658259ca7d2c699722e54e458b761d65634911a4a88d5687d2547116e188a285296a8d846c4e2c48b74289b569a42cc5b9665f976c24288756a34498a72b4b7738bf9da055204594e59a6cbb9d18a9991626caf538d961d8461ab5622544692a1631722f3a7109b5b8b393aa285648b3d3c58b635d545550af364ea2bd573659d4bc53d6d63610ea6196e64a14408a8e55629aab57256d59555471364eccb3784dadc933ed3c32ed659ca8d645cd2e9e8b09f28d9a3bd27578bf2dd365cccc51875324812c6b228c9fa5a5ec308539c93408812556213eb93a8af64a9d8331))
(k 8 15 0x9aae42cd225894220457a44a171858ec581a98b15c8b1b0cf4a98992c6c22c56154dde52d2f1925ecf4b0cd55571d0c32522509530b334ab697ae563250ad9a84dd64bd1b2ac95335608a70a74d987351872f64823aa940b045486297ea9478abacaa94eac6c22cc56e6497b8c15a92dec7353f16b0ac4978e3183614f8c16192f2dc5fa7cc3408712b57b3505fadcb1a1a965669e214713149b7194b1834fcc8cbd5ec31d1759a89bac9c6c95ccc44095264861982752f453a9e619631d0e35e9635926a71b25735113d5654b8e8c12866a2c49a8c32f6b2e3a984c97a91186b14787523ab15c860cd49d94f4ed623063a14f609d4bd9aae662187350cd49d35b7a3c6693d398a1143aca3e9eac55147d4c2b78b5be8ea993130f272deb29aae59349))
(br 146
(br 148
(br 88
(k 7 13 0xd33992eb90b7c18a9329a6cd116b5b0c629de2a4ca6994725cf626ccd1a6b93b869b3469ae445ad6c38fd2429d6e408accc53629cd3544ada6d7226d2f1fd86d9236a599a545724d89b53b9ca898a47ca7698651a6878e854accd345c23e655b9a6612659a4c54939cd934c8b9ecada9d36931b63bcbf1171849954aa35b08954b6c9b32898a6da623c9b2fc4bc7cf61ec8b26d4eaf)
(br 100
(k 7 11 0x1734f51429dce65a045dd8b75853d269eacd842bf5e2346191a97a742bd1a97aa7065ecef3d88d2bc9b16e4dae54f311352dd864d972d12b257959515862e4c315242972afc189b3acc3514b93d84bb0c98abc4dae54f51)
(k 8 14 0x2b4b52dcb31865a59b1f1862ccb766936cb15a16f99545334923a34443ecc4c9314ee747595f5ba58ada9c992d4d15867a544812d42bcb31d66240a74adac85a95b5197b64408c0d3d313888f91d5fa4c98a7422d023a932a75b9712045193e4ecc44291698a9d8a27438a4d1d1d4996984795ed309714e6a28f5b4dda67b10298a9d36365352dcc5075389367b0bf5b94b4bd8a4da9c24cea4cb4ea2b913e578932dc9f5c89f4d8db2fd2f12657dc4e227ccf6887b2a2cf14b53adc1f44114662688e29f0f228889308b738a4c27ccf13693989a2698e85c8bf8e89f23b8166c7ca78e67589f4d8b724e3acb365022dcb52cccd16e26d6a59c74a88e2af4c89f13a49adcb30a7a4d4b5b9671d14e44a3e49bac8eaa20ca698f6cd2fd2f98abd1aa9)))
(br 152
(br 88
(k 8 16 0x123246524cd2a69f472b72f05cb1657c8b6d974c5aaaafa8b9112e548cd5cdec525534fa38c92661748d2f68a8daa4668bdaeae64656e5f7117b52cd248d3350d4fb8a5e0cd2a537231cc34ca7addecaea66add3e362fc8bb1222e4594e9fbcaa4a7b24a78a74fae68a1925c9524bdb37b1b29f1b34fb094f1724096e6da7e6f4d0a7ad853d25c6136975c94f9b8afb0c74a3ab64d9a6057aea96f0d8bbda2e4b575a49a42f74753d522be87714bc26f175b7185d1cc5ea5a9f53e6e364e71ce6cdd4a7cb6c359)
(k 8 13 0x9d1531d25ebd2a2a3891284a98eb44ac98aa39c6c389d34a5e315022fca34bc6294e71a369ba8b4d18abcdc44994e49c9b71d657a2b2d910a549515a561a5b148fa668d9c6b0a4ca59524ba9e3ab9151918b951561a394519761978a49b37929f1f09d314d9bad1c5c8bd29dc69bd466a152135237910a4beba4bd52c51234bd1a9aa76e22ccb928ca72b6a5a9f1b14b2a58a122cb4eaa34529f370d9bd8adcbcbf52d96a7d869a25e91122b32a2a928c539469d2e43658697cdcada666c94f9689d284d9bad86b2c9))
(br 164
(k 8 14 0x25e12250d2c50d666a750f297aa2bd08da466a29697a44a18e95338ca1aca64a687f56d2f8e8a191e71d4c97ae6b2b119a5c8b91732325e9fa86918df7d2a2b3a976b0b52e433ade992867aa5ade3a1d4894f433edeadc7430d1d478a77195ba283b9ce790f23ab6572b1ac867a44690b34894227cb75c9d42cd22544ca29eaccf55a2ccb72e4ea992366ad129a4d69eac8911f559939d6668eb49c1d4a16c9635914758b34489f6c221c97a4448b341ed4d4bd6253b0dc61d652e4e911f42b761285b249d6359162cd1d66199a7314b488b129d8629a915ad9ae3a98b3b0ceb0b1668b8d1d4d61d3e36644afa8693ac4d1544b8ab3232a32fa28a74d4b18af29e9ea2b149ea96acadc22cdb26d62b0aa268c9d72c9)
(br 168
(k 8 12 0x5cc71c74993255b0c9a6ab247559192911926b3f91d53559adcf429f4b5647f3a861d653223ce361c7f4f53f8e8a7a447d1875964a1cb1a9a49cc31f59238e3a352891733d2b4e3accbc49e9a25ec32e6b225f538eac433b4528b716487596353d8691153810756c9ceb99a9534bd27166eb2e4b39422cccb285322cccb284eb3514265a5ac912d61972b1ac95322458a6471a8a2c4a1a9d64a2aa4ad8b16c891224a773ae63ad1)
(k 8 14 0x1736f4cc7587f4bcb326eb761a643c9121fcb72cd325d4752257254c742cc59b0d3252c992e471ace3a52c61d1c27cb36195ee31928e8c9398af71d4c579329dc88a3a7ae32e45c8b32e58737c0857986990e359b26c2910fe5e8eb5489aa3a7f4bc9a936b92d4b76894351c3ccdc23ce33fab73dc08aa96a5b8b597b0c5bbacb9b0a048e972204993c84bceb1d264c943a844d95e16e8f2cc9b153a1a9e9b9fd2f61897b8cc2a2eb3cdcd892fc8aeab4d4e3a24e698974d9a45b9a75b4bd72b1)))))
(br 152
(br 92
(k 7 14 0xd3674a6dc4694bc3e9a35b16e6194a35860cf44dd650e5188ba4c9494aa75f85fccc51b0f26850206525093e57a4cb18b9a299b34619332c499a4c948d1ada66a75b96129e8b16e9aad6a730cb0ccd8b4b13e52d2f6c91b253171373322d2624cb727c5b97e812f54ea922e619c62dc8b4988b16f17589a52a44df6e54a6d4e97)
(k 8 17 0x14b3d52c67b44c111e39a9633497366f2b4a92b10a753ecaad94f99aa442b024ba9625ca7608a5304b368949564459c4bcad2acdd4a4ab34d30562e311a1874d528a5255a263c4a91b792cc619c433497aba66a5aa34d5884fa1499d2c5398a9b02fe2e619a33d52d59ab840a14bdd2d4eb72964bd45821666555ca715b55d599fb4c5fbbca7a977b0fb511242fe9e710a7b9a9e4d84f91a40a9d7e851265894e29e3629c9253d691375156502c12665ccbf26d4e46cc4d8d33a7d3553292b297a965e559688679b2710b794a146cd35524fc69adcef50ca7ad2b29c4b28a74fa9f4d0d35b9dea1dd56229cc518b3513f6d1c74360cdc4f471d6582334972bf6929759589512f6a8b0425dde52ca5e0569bd94ba8ac65210299b049994b5399e676d2c08a5ded67a8ca450d519697b9d860a9c8b4cd2629c8f57ac55361))
(br 148
(k 8 13 0xa9132b130461da5511b6b1aa6546b74519a6dcec265626d8c51b2a9b3d24525822f2b529d634d276276b113b58b147d59ca8962b3a7824d32b0a9ab12c2a88bf68d9c4fd6359a4bbc16e990e2c0ad4a5408b514ac324f4f18a29ef26192733591a7d348bd8419d5945d6e3352699588c498a8526456f124c9c461a9a4cac5615c857a6cbf0af2fd0ea6a9c6054562d9c5bb0c5c95e1bd9a10ac54d8bf29d1f15729d72b35b94b58e4f4f608b0a955924e9b17eef11ed3199186f229d1e23d66b768cf4a7ab22b37352e9229ccf36cacacea61839918381b38cf0995356158994aca97572b29e8b3a5a9c52d4e4ed7352e922cca7a9c9d6e10371302b8ac453b04cc89fc1971ab84cb04b153e5c29d82b089929d632762852459bc98a2663eb111ed114d2656268ac2a914eb969971344cea9a564b74cac4316763bd85df37)
(br 104
(k 8 13 0x163795d4c10b15d4c19bd3c52dc63066f4314a36b1249c9760cf42c56752d2f3066e2cab7a659e16fb3af3372d6b7af2add0dc62c4bf146c0a7ec48a94c983678f8b92fcb714a51847a9d1f5b9660ceb756562245729919e719622cf636126a9396e62ca147f6247e9ec19ed244fcbaa8cb3aeab108fb7aa625d72bf8f8a4a86b12fdde1b2735e47197327132bca5cbeab2183434be46bb9a353eb76f52e7b51)
(k 8 12 0x4dc1fd71305862de93b069f3d1872f2d64de9f4b1865c861cf52fa688f38c5bcdd3260ac4a7a7e97a9638c6457971d0d4953d6253c99a9ee315b2c69ebc94b99ae4bca67539ed44a7897962a5b8e864cc32ef299a9ee31a64cd3621516adae42bce60b950922a8ec50a53d83539e8b95d54d0bdbce045e9722cf029119e5b9662ccb75ca845c94361579ba89f53c4dad69a33cc318d4b6f250a93711c7814cac425e4e9a897a18b95bb066f59)))))))))))
(br 134
(br 100
(br 76
(k 7 13 0x8fcfd0f182509525292f599572712f5251f9394b2bd3f4b4889832743e7624f2f12794b34368fe45a5686c3117539524893652a3a45d4b2542da928fa5a49cbd8624f2f59ccc5b972528a57193618b4b5641ee4f2f5992f255572324e2de3a5288ecbd6633466a4e8ea5471d2d362b72f255571b27e2accf3165a4beb215e52c443eb06522aeb91561f51d57c45610fa66b042af4fad8afa3a3e99a867313)
(br 96
(k 8 13 0x4394755a9b2711f4bd87432f22eedeada8e30e3e97cec4c5224ed371b11a22586a78ab27d4745c4c51e5aa69573656f15e61c7c55d9aa2d1ccc94eab8cdbea9b339c95d6246cab6a38c399dc46caf34d988a2ced338c8bf52c5491a26de42859a612728d85dcee66b1a0c5ca0a92c693b526f252412e35734feca12ab32ac45a6692a6db211650b8d474cd121b25168e99cc499c84459b2a394d99d2499a8f41589495063f23087939674867613f33898772bc578ef4f11f1dd2a408e32cabeb0d133b0815d9625f513136692714b61cecbea5aa188d4593961c4ccdc08a1a22a4b0caf1764d887a9cab6195f3b1666192155c9c2eef2388ab44c4cfa574b2a9b0f15eb4abb334fe6329)
(br 71
(k 8 13 0x22e71d0c5162e26e3b331c64cd1722e9b230b389a8228e55e7226e631330e2e47d5350c9cc4d338e933272999571394929156a5d249fd06472513361891b1c971aed638cb330eb61874319a20d865cccc8ba6661c4d762ecb306b63976c3a58919fc9755cbc978a3aac9b292a6d6d5310e55d2e4e47452dc63294b2c512c3a187d1223c92a8b14b61c852d4fe462ecab17657c5c5784f1ed76c304dd1e4e968c39ca2e27111526392f5396e44d262672f0cb1d1c624cca8cc8d6645d760ca44a335b55845a822de671d44467a67230cd6797699c5d371b)
(br 91
(k 7 13 0x11747c51d2d19b4552d1f09d66cbd7652d3f31ca5a7f1f2971743d873b15e7194b4fc9fc7d1743d874322e156872b6b29f63a11638d6f9dc445092b1d15771ab7174d9731b0b3172285371b47e3a38caba5a71a369b2768fa9aa1b0e2e13a59b34126b15d98e4eb0cb997ccc27c9994d90a75862a454a2d6622d11494a4a828b89d3e8d94cd171b4d8af22d5723)
(k 8 14 0x52d132829f0973e916618931f51a3151f48acc59a84237571fd3661ac446cb13f98e4b922a513f2849129461a262644d0e58abc14166b3e5e2df2518f3309b988b1286922c4a19ca9c998e72aeb7418e8364c543a6e93acc99a6cab91848c9c5dcc49da262acb39393baea2c2acbb2aae3938892865b2525e1ccbb2cd2f47e76294872769b8da9c56e369892f48e77410da50cfe4bd8e25f3b2ad222bcbb0b9afb43b08abaa93ba6c9e4213b90c9ca1b1e7226e4dc9e5a263431165dc4c63927a3a3f3ba5b0e227b)))))
(br 103
(br 76
(k 7 14 0x14d22e49e47590b1a4ab2272a1c4ea31d2765ccacd55c650e2651d43175576b34d2875125f4991850e4e51b0c2ac9b93947139c8518caa0c8cc1c4e7e31451ad4b3276c309b63a7e51c8e5a23a52cbc8ea8c28d174dac4a6828d636d1627b9c8b396c4e371128244d236c8b71276293b591f49fa96222b29ca5f274fd3358ca427ec39d8a0cbd399992f918a55063719)
(k 8 14 0xa348d3b21c47c4c4489f25c730e27d21cea34c74598fa4391346d234d91a44e529d13622d214fe5226cf25e43494b294484d93a692831d4c67213ac312e9b116870d3212873922e9788788c6cf625cbb0fe4592e5da7f111772f1c648d174d9131b4791b2369993646d0ed927214e9b21ca58dc44329c644c7d461773b48c519173304bc44f24bc5dc46924bd17446731b5bac4469518e8515645b9a48d1234952f4796e246e751ac6624cc9fa6642c9499adc4cc7d29e5e8fa46a39488ea62a0cbd398caa43a91d43851962a7a671d4d88d0e34394a45d36b198941474a091a2de3a872469b0858d96ea590853a9f1b44d2729244a948d882718ee0f6bb449f41ecd245cf249d1345e7228c7b44a6e22a1))
(br 97
(br 96
(k 8 15 0xa58fe28d124c56329504264955cd4f94a83434bca0895204991fcb1226534d0992ad2d486964a5122434b4fd624a4226525d94f212429508b55929449212432951d4e5dd2c51d5b54dd63ae9619d6f91869292919d8916157353e86b1938b125444c84505739da8739146b1ab691a8629e7648cfcc0ada4fd43b18a3bac7d50e4e2feb58f6eb14e7d5be774b8f8ab1fc8f8ab28e52891394c54393a969fac49c912bb898a32ed4b2caada8e94977274fe5f1124e22672a5939589255845bce52f29699d0e523345dd2d2f272b1a0899973294c4cc8b13d94f3925ea5d069b17)
(br 76
(k 8 16 0x4e4af2748ba46cd2468bd64a39395b88fce5271d0a8dc44eac5419cae458a2e2263e53551091475633b18b3729a928b151d37a8e649d8c69d6b129e8e629374ec75d1ea3590aaced371ceaad0d62554acd1d37438c551e5f4918a4e84ee6551ac8fa52ca64e28248ac4c5095629512bc9d292ac98aa3a4563270ca3b86529d131f28e94cbc2456262c4e7e0fe75a2ca311651b148eab2b524e24e97db4d218f27ac8fa9d9c8a709193a7e51b165b1112a5196a24e8728d3a4fca0ccc48c9c99a8e5e5067319)
(k 8 17 0x895264ea5b8c485131f2d45393f25e90946a52363e9d1121a48da4b14274d29894a4484e9a531476723ac692f675ca41673b2acaaa1d2275d2475922890694a4ada87491161ea264e2bede22577212f6524579775990949225d74b0af22c9d93a5e13a69909d7393d887cc511242889a424d1747d760ee9512a835793343d1747d172912191a3a52e23491294462e97ce56e252a1a729d22c1fd3394c943f9772f091718ca3b93f484eb34890a7e7f3ae52534874a421d225913a69a4931164699c87f22c5590e8b917a5a4513114789094b88d244ce4aa1a5e4fd4b88ca4888778fa5f3907b29ce748e5223e97d2d3988a2546b111f9482c63f1d9c9292667722491c64267398ea46a397929475171338bce428e6663cbc2148b5f917a7d0d6eb9)))
(br 91
(k 8 14 0x12f2761373ba68a35bd6556e3a2c6831b12546cee8ca9e3995e31ca322d662534d46d37232dea096a264a12745a932d92c521a58c128499968b510e51a6493274c52ba57946b15067e55c58a9cabd3c9ca648eaae5393254e9f6f0fa136c153852ced394cb8c9694f6c98b6513238cb1608d7629535dd6e3646d3b2b71d2965e1671b4ed1d8fc44464b094c53a8e319ec94a2a73a996f1ad479195752c950cab0ac6663148725429a9eb108cd053258b35262c4c117f1d295c64e49933425b3353b04173314e6671b162e34d84a5024bd1ac12847595e40a3a52aa450e96137339b929a0ac57645559254bb55c8aab71b2a6a195b91d2d5717)
(br 88
(k 8 14 0x46c94972991294bd9a50d2f2e6468da8c5048b3d94b4e427d36194772263ea89c56a2ac9311346e72a311e3d946af252449213d91e4c89951a1ca4912478895191b4ca458a112a54742be4aa09167b23637a4aa313646dae8f5d94d46d390c23786f90c94a4a734129c1dd174892752d1b4392357a2d7e545394a48d224545323c8439573b4be725ac8f23479a489b22d5d2934f20db42e96a368ca4fd1bcaada409912db493c8e32baa4baca39c69b449a4a88f205d93d4532545121c68d88775c9c97a4a44a79165aa6e53479526361e529526969f9379ccc58311)
(k 7 12 0x31c559665f9ec5992250a4a8518e92a5e8f23a8aa3e2a652a31434beb247cc54b6221435914755a3e62c467231c4458eab2c24d8a8d3d8ab32a6522a250ce572991325a98a5f976524aba936f28aa4d946294e5dd6e3a529315bc98d951f1395cd6e9a2a51f31515a0c6c1ee3656455953292e51b4ccec5791b4d8ac93a4998a9913a8f98a912844c943252969fcbd662349947d154a54723))))))
(br 136
(br 88
(br 141
(k 6 11 0x24656e9f4d55498a9e8ed944c53b539a22fd161a51d245322dc98a76a7276bf30dbc718d729652972774b262a7a775d)
(br 78
(k 7 12 0x8aac62654993943a7b0c4a51f61cec4fdd6a78a4b0e4e55677a925657a4e9d87f2541914b49e8e719498a9a5875917e0be49ca4796183492ac35b8d32cc23aca38e46c33d871936c34784fa46d130d473102f8f249ca4e213d57479460d2c3276d13da9456966478b326c32a3cd21331513cfe4a9a65f99291)
(br 71
(k 6 8 0x992f67b1128b52ca489927cb7a189b98bac92929a48693066a45c57c9535a18b1a96a1b0e62e314bac94a18659c9e8e9f85995ee31476fa196f16657b8e6323)
(k 8 15 0x8b5254b56d572b67b15d61a972b14a25caf348c3655833508b618c34752212e9f24d5e28d4b430791e88b25cd2ad8a72ae9b25d8249cadd74973d9473113b95a9e928d32b9c649d3b12a49946699c7952a8ab92f1f524a4b5c5988b61d3c6569327195aeaab3b3495516e54e4e53d27579ae49d4b61d245755356e9254d5ba7d1ca789752e933f292aaceeb22ccc309191a9b25586c11a625586599c67b13b61a46b7296ae923329c6a3988d3116c308b3d8af5b946490f651b8d4b2909b2544d92652a2d861eda645461d2c9751851d293c912c3089a1b4ec207b4896ac30f6d322a4ba96a3a984592e7b2b44c54ec128dc6810992876f14faa959b28b52cb4f30d2c9da8727099c08d248a87156187b26426cbf30dbc6193f27455a630d6737))))
(br 100
(k 8 13 0x15b3ac56d672346c4d91f4a4b723ea5276a76189b29c6096f4f49567210b74e8a70f69f7182753eeb4593149898ca49d2531b4d8a529c29b2b62d9462d444ea6f47042d3d274ecfa9887b52ca5860e346e9eae9f5252523ca2d66bf1374c69aa888fa52a51276191ba7abab329ece30d2d4764213ee32743ea6252ca4a724ec514f1d5fa5427dc654c4eaa69da8ebf07d4a53ab77592553c4fb8cc529d6627c47a9427caf294a6cc6522563e9d04f9f4a594a3e892622869f9a929b2931a6b14a194f5754d9da9d874b)
(br 94
(k 7 13 0x54d5b0ce3aed647a6c699d64c6467b46c59a2a5385392699204699d689949494c5474ddc62cd4707323ea715182186934cca4167434dcf6ada56e33cd647595351c9f71959598c12043ea2444a458614ab306390a995389144b0cf34b1294f92e9389f25e3a1ed5e2cd1b4d91706154489618fa8b93ee3040a6ec3569365993f1531522bf22a30c949fc9494e933153224cc54883992f1d4c542a3)
(br 91
(k 7 10 0x94d645680a8ae734eafcc12426089d3057e52d298da6c252816083e8c12154e53d8b4b03ca749394895a762b594cb0c4e94a1d495235821d74b27691d653250acc4554e68861a3ac518e62a7495a368ea9c2b2c395a468da4d3248d42a3)
(br 97
(br 96
(k 7 12 0x4845d2349126495149b3a9662c83526b2ad0959f48d2448f43a422648d4aabc95a864848ad6443abc45936b3718a38f9fc21cad28e2a21c994ee3e08f27e9687484952b4a394a2454c7b26dc624f6ba1840ca498b8d43a58a5b8d29958aaca676a7)
(k 8 15 0x18c909ec9f0f6a723e5653194a8c28e62aca34539295d46d51a049094629e96243291c747acab4a38a710a3dafcaaa6b2128e524863ea52868a915a3a3e1f5311a45190681234a594a542751222479254a309d8a8ad71d644a8d28cd2caca9771318269a4791fca724c89112c5232408d28f9195191e2bca33da74b54393711e9d047ab4a5a1b8cc509d3d9164da97478b91f9da449182bc7a45a4f290e6e328e9fc54275c629aa5948b32b62a79ac93b4dd3f2876712b71a528ad652a4ad1923e8709f2ccb52963e7924aac9662555a52b8c8c9a251d1f3450e4a95a23c955296a89087d991fb887915e42a1e324aa9cc5a58a5a571f0fe4ac8929d3b151594e89d24d4b2909bdd54b95b154699))
(k 4 5 0x16a8da8ca39266098ab3))))))
(br 139
(k 8 12 0x324bd1c6918a5ac5868f1ce648d109361ac6522a4af2d4bd8ca6429d922fc5f9627b23d2526258ca57b1b13613e5395f2522b312869dc84584a3d5d4f1961b0455c55d87259485ec96325352990ab490a322c515459191eea64552591915274a9a9ce64c41531d9eab2475632927a8da4b2124b194992326290a329324a4765290c6d3625757286324b9173479dc844869a4aeae47515a1a4b3110a4e92549c6586b7)
(br 142
(k 8 15 0x1fca72e4b12f4adb9c9486391f59525314a5193d93128e9327d234d875a4d231c62a5262cd3e91a14544a15852691a659219a9309f26248abd0ac912966a4eb13458628cb59ec99a468b2469b73c94a4863cc463d264631ca79d89b28dce324a939c3dcec9e93b58d249dca57b1b26294a4aa18629272526ea2a52bd7584cd4f599474d4964624ca30a7598873ad261329329d36c90c54cd494a57e4c67abd8d853a3442a54d123268a649e9164ee9a4ee86b90949e4a32d48b4991557ac586b7)
(br 145
(k 8 13 0x5354721068963294c5464a4d14c53618258ca53159c944ed628a894ab4b707b5b946b108994962c1a68751598a90a7f13e5689f51a25310a7e0457d642bf0260d16960af4597f598a857d65456682fe52acd2ccd98ac44493a5c5625266a13258abd2dacb464ac3186a189eb0c57d5151d8659d0d6e53cd18d87d16260d1418ec3b18992dcc1a7858a3cb73068b4914f575491874d428bcd35715d5823451e2cc9b5bcc458d4f6a4fa345221225093a58e747f152c198a8b510eb5798e2c5662934b2a5822749314558b0cb35b8d12a3294cd664ac9)
(k 8 14 0x29c52d1f25286b72b49313d8da6c92a9aa1a664648ccf5338da8c4ce96b32364f6ae0a6cf58659ade433b12509992a4c90a8d5e262b13248f962c15342f67b1928b52e4aa6ccd4316e8cced862964dc95432333b08b52e4b3359d1c51d7b45868962a32ce9652d3616f5ed1630445ac696c3116a5ace660b758b0e5611253c6521266a3266b315935e965ed4b998acb0e5725b08b328c1a359a5c94485873b12161caeae4cd2b36422533a5a56c14869a24a90a6c24e62644732264a90a8e361673b053d64acd9535b0853b0eaec1136b08b3256c3abadc29ac36089330ca7acd6f2114e59875a1e8e54c9b2cd6e1f48119aacd84acd445bcc4478f6b14985bbac99a26b34f89f26624e56b723e52ccd1cd5e26ceb49a3c39c93ac8fa9909f988fa8561c959329))))))))⟩

set_option maxHeartbeats 4000000 in
theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.H2 := by
  intro c hr hb p hp h111 h126 earlier h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  have edge : c 110 = true ∧ c 127 = false := earlier 0 (by decide)
  obtain ⟨F, hF, hc⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · have closed : ClosedState 0 238 (0xd00044000000000000000000000000000, 0x800100d1108001000000000000000000000000) := bundle0.1
    refine use ([(110, true), (127, false), (111, false), (126, false)] ++ [(120, false), (116, false), (114, true), (124, false), (128, true), (130, true), (96, false), (151, false), (136, false), (131, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [edge.1, edge.2, h111, h126]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x20044000000000000000000000000000, 0x10015d1108000000000000000000000000000) := bundle0.2.1
    refine use ([(110, true), (127, false), (111, false), (126, false)] ++ [(120, false), (116, false), (114, true), (124, false), (128, false), (132, false), (130, false), (125, true), (144, false)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [edge.1, edge.2, h111, h126]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x44000000000000000000000000000, 0x15fd108000000000000000000000000000) := (br 129 bundle0.2.2 (br 131 bundle1.1 bundle1.2))
    refine use ([(110, true), (127, false), (111, false), (126, false)] ++ [(120, false), (116, false), (114, true), (124, false), (128, false), (132, false), (130, false), (125, false), (123, false), (122, false)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [edge.1, edge.2, h111, h126]
    · exact hc q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.H2 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2.result
