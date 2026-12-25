import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-
New certificates for the first agreement at index two. Branch on the
two possible colours, propagate the forced cells and retain unresolved
boards for up to seven further choices. The picker favours a cell in
several short residual windows, then cells near the centre. Only the
one-cell-per-board property matters to soundness.

The 238-cell checker and compaction argument follow #361492 (11311945),
based on Michael Siebert's lane-parallel propagation. As in #358276,
mask only after combining the red-pair deductions. The window scoring
adapts @para1lel's W(3,15) step-six reduction to progressions of length 16.
-/
namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3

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
    ClosedState 0 238 (0x1000200c000000000000000000000000000, 0x1e1210000000000000000000000000000) :=
  (br 150
(br 107
(br 85
(k 7 11 0x28cb2a50611c57a61a5422d4a4288522acd2fd212173d4ab2422d4a295f228cbf484b1a9f3d64a245790a5aab25199a2d4cd9e97e9912a9ea4266946a10da15e8f24c975e8508facd2f53e42d274a966b1)
(br 148
(k 6 10 0x2b73d4644c94216ed91e54aef06d4cc346491222e86adcaf28d3250a2c4e5354ee26485139ba322b7174fe7a9f13d52942564bf4f53246562b3)
(br 155
(k 8 15 0x8513e28d0a2b6a8a7a9f5aa644fb044f52a51a84abab227eca5667a1f299a89652af3d23751159b291b9e91ba8eacfe132b722e9f0fea50e689a8ede498a7ab32b1671ba38ac9cc47c5d1badb6464982508b5a7c9b28db206b4fd6c9b49ccc5a9274a91b23d4a127130b3ac94b3d2fd322f5132b33d113212569550bb45193e56d2627c97147164c195dac27edea39273b0b327df23692a909829b0a54febeb6aa35b328a312a9f2be4fa5c27e576b1214f92a9b0f65e9a6556da556a35b3989b2daa8d6d1e2cd1740d218dac481a5651c2c68e769fd572d4d9137334a9032cd461472b2a67ca067323d0dac95134c52a668dadd351829b90862c0cb594a9d873accae7aa7)
(br 71
(k 7 13 0x8ca1689cec89cfc9ea333353c4cd23af9338b89a9a677d6e7e29d0b939314669f6122e93919a395da7c6c56d0b8989090a6cdb5811b25aa945a9b3593367a1b2c50fe519b35516365988bd3e45eb2485936a112eb192d4c2d5330d)
(k 8 17 0x4ed5b2662db3dadc5c9d8cdb1c9c2fccdb696d58e7a8cd1cb496a0fe5acf5de33499afe560cd9ead533aed3c428d34c95f2fd2a4386f09ea9d2a4f5321bd135f112d307f5b531476be29eae97158a12be69a643b5335e8efaba5c9613e5f92e7f1da2fd8b6f13daf92ea715f89a2f5b3d85096a1e4993653e53d7c9ed5c4fc9e165bd5753c98aaea7ccd3f49c999db174d91342ca7a4ea7458989775b67b1712a5899b271639ed1cb99335fd3e375309b13244a944cad68e3042149f294fe27ca5ab885518388eb595aa658a09528d32c5095484bf4da4e6651c4bccc99a8d215654f0d)))))
(br 102
(br 155
(br 98
(k 7 11 0x9ca74931271713a8b0a352a549a92a2c8a52d5029f161959314d97e2550322d4a2952b44c9b2fd462049f5aa641c4b08ea99729390b299c29594a502b1272ec93f2e36553535bca62c113e13e59ac9ad595352953227e525954d29672a1)
(k 8 17 0xe689a9f2b29eab22c13f3351d62718ab27db22fcadac4162a69ca7ccf2acb52fce62669f2ccb52feee608f94e4d928e949656ce2d752526cccc99b6a6c4faa654f065d44dccd1d32889a9e7d2ce5627cb34ac58d4eae5d51dc4827e66931664da7a26e669d0fa4f54759ac459b3ebe1ce949d494e5486a62a51314c957af89f99d96dab714216a57d2a4eacdb216e4da66522ccb52dd9f3520689a6a3882d4e220ac495b67161469096aabac4a9b8c44d1b59b66be16ab1365322fc81aa67f0ee72a6cb70b74da7e67512526789c93294a6c285ca3aa4a775882dcee45d94879cd3927d3ad3162649325084a89b4fd95b227c959caa9ac4cfa889994850cac50d4dc727))
(br 158
(k 7 12 0xb118a9924aa12145fa267194fbc8d35451e598e32ad2950e544fa065989f2cf0a22d0327c5a98250acee2156993252a4e5a25bc5f91e59d4df3650956483faa28f314c29f290acd62255216090327c5913f8525455be532750afa6d5134d1e29f5346ce31c6ab5d47c92a34cb7b89a3659884acad3f264b16289b1fd512dcf9344ada063fac56618a490b268a42b125cacccd42a5)
(br 146
(k 7 11 0x54cbaa6a042acb2908b323d02a50b3ae89f45cb340a7442c935a893acd3ad114d544b22cc420e25293a591a2aeb66d20846912eb78b3558b3a9966b20424cdcb6124ea8b8cb48b3acd4cf2b1166a792b2cc9596659ac90b49d513ca8450a0628486a74ee4ac3fd3d16c9)
(br 137
(k 7 11 0x54d4b153b484b96ea36487f1ce4ba8c4fad532544b0d2c5ad4db35f2bea6aa2166d928cb5a596936450a8cb5a9c9c6798ab78b113a47b66c2366a73f0b528dce33d8338e4e14d235bd3c2dcb5a5872a658a364b1b08c52a2b1366a654d6f5450b3153a162a3126af27dc653d6d5865357)
(br 152
(k 8 16 0xb728c50aac4553264d851b1574fe665851b54eca7724e28c51d867e18b33456ae314ab18b53a3a0c364cfb2a2a25cabadca6a8317998c12acc8982bfd4e8e9b2c28d91755cee30caf4195711c9fa2eab9dc4cd6e579568dac24fea7971568daa77f1625595e8f4dd6c4fd53b2953a39538a8cf3151551e560c54dadc5bdb4baab2a5d7eb6b31465293fb2864ab693099b2a7666324998a851a658abf17e21b3346d3659b12156a9adebe27e3061a993658a33d4793d3c62a1651c27cf264c5d362e6ab4ac53ecb5d0b3b9d4e4ee3)
(k 8 15 0x2d34755c2658b73139abb8ca39474dd6cb32aeb08aba8e9bad89fd6d67631c6b0917add64316468d8c555d470f927d36b799d3c51eda0c12c68eab38d61ac88dac2b5939619d868983691a9165614eb25392a24e99e991c667d3c2b7474fccf4cd661a204e545485a4e9527693ad49ca9e266b30d0d9a3a7229b5757c2c556869c747ac87f2d4a3938b0c9d5f5469e38e778b3e89f08141936a5304149574cc9f28ca5764b22fca33889faae73b0a644cac58a3653923a5055151cf95a53993a77730e355a1a49d572aeb8d1ea6b0d644e9a213ad93e50258a8d3f599274ed4f276939e4a7a4e9db246894a4fe9e93a76991625a4c16293a2a6b12c9613c8ab4cd644e96252d8a316d21a252db54f49cfe5a92751ce5432b))))))
(br 87
(br 137
(k 8 14 0x972569a93a254bd22e362ecc3a375ba98c5869537394b16b1b30e739ec5ba2c9b4bd7c9596a519b24a44cc35537388b25686da4b5116a35bd3cada562d50d16a9d16a8fa58bb314b726ea7170c5ad8adb14bb8691725d1e26d3b3f1423bc47932bd2cc5d936956c82be0ce313ecf1b22daeed25a8e351c9cc1ade5d8c115595a42b118a61a85c627caebbcaa98ae5484b39489338cc52ee1a2b6b7cac649ecbb26d3b57)
(br 147
(k 6 11 0xb0d64a315128d572d69628e628c94b92d3c2c636147152c55621c9528cb14ecac5885e9f2b115f95a762dd66d2087a8d2c4ad65b22c495d654bab8b133c58af546e3)
(br 142
(k 5 8 0xa794f71cc519097af8b7a795f53d57a989739cb75bd4f8d931555572b)
(k 8 15 0x15b8b91721a38f22436ba60d1c6296757958e399d642d4a30d92d5df511b2c52de4614b7513f5b8aba3d64bf2b2a5962d92a62fd3a55ad461d4e19f975b864c34ab162e3a3a8c8696f4e8c52ddc757958bf1f295aa6d932a2fcfa52ad63628cbf0b16289fa8c948694755d422c58b2b13552d2a5d546589475f8c523eb3191f33d99d3c5fab2a59032064fcce323bca7abf772dc8da074755e7a1c7232eea3cce4a30ea385098a732ceae17f5751d46e330e284c52ceae314e3a3a76573b28e9f95345c5b98b230ab4a89b58cadb238c5e85b4add4a38b6bf1479595b8bd66d24fc62c5ca714e29d474dd3c9e8c529c9b4a89b58caca3b8c8c992608d326d32bf9987798a69e7c69daccf26cadc5c26e56a790d5f8b73149b71ccd23ab826e9e285c7330ae4396e55d4e38cab1330da3cac55c8d4731))))
(br 142
(br 155
(k 8 14 0x27c62a8cb7162112bd314c1146b17185ab44892c4b7a659e13faade4aa98b6f16a4c963656c8b1264c176854cff5f5b4d32a69f93eb727ec5999f42d5b228c9723295588d90e6cf16f334c8e33b469ccd82c312128ced4cd6a628f9267530e653cac316673f16a1e4934fc856233c58946d93b4589465fccd323b490b8c3ea6260d8b3360a6c99859c4cb6aab2124e958c599a8db228ce333d33688d9256cf3b45fccd324cd211e42a76d5b87fafa4ed92d562a5)
(k 8 14 0x15730c8d9569b14b9394d52ebe9f8a5c9ca6d7c55d5f167d296b794dafaae9fd5428f0638eb236696c50b527cc32949b93aae9facc518a36c95f5471654d1b1daab16ee3aa95952d8a2f53f28d66132bf1c655a8c55d65df4f2be2fe9e18a60962529375f16f4f718b10da99b094f4fd5652c99acb4f4fca5d5ea73109726ebe52e4e29f6f47838e56b1b08aba9f2b09ba7ccd2755c642949b25ebea785b9ce4bd7c4ad6f4f8d8a7aaeb123699b08b12651e2a243ddca7adc366be970d940d5ea713))
(br 147
(br 82
(k 8 14 0x5ea845eabed92642657a679922648927db24ad6a4c6af4b13a5d83c90aa126459976d93f8b7314bbb49b3142689fc4cbb6ae34485a84995ac4c41932629254ae9689a1c4e87f2ecc934f160fe9d2d6ea38d254ac9fc4c76cdebe62ac49b9132c55911f893b49f3f8bb43c7f728811b3371136cc6c3f9b2e33ca543991eb0a5271a6e264f94e8f2585292aa9db8d37274419e4851de4789d7189f0e1a29ac4ca99c73117a7cc94779f29acdc274e33ea624dce35998b2b3f9da2048f38d3726e719e52a17a64a0c9ba3d56a3)
(br 77
(k 8 12 0x9d18667a84991c6c10ab959de71a1c9f94f598ab718ab38cb39294f1738b9f2b38c868967533e53f9b881584bac6c76cdc739a69ba741ed3f2cf2e284b32fa2aab95ac427d6a4ad1733c6899e60a7d6222d1727d6e6656d2e6afd05575d8cf2ed67130b6ab937878bb2ccfe5a8ef58476cdcab38eb2274ab2562ad67311c7191b2719db37588d93b50b38e26950ef26f2b3e4b33f9da14eb0cae3238c71cdd2aa3)
(br 67
(k 7 12 0x29645aaca328eaba962cab1a9cc45893b25061982ab29cb5a58abac946ef0bb2ad1e53a321866c9465ad2dde2ed4b92d3c5a86196a5b98b53586b21c676d5cb5a584e932b70c171aac9f1c6b99a6a595555a9d622049d162e32ad472b099132b128586275762849916a955b92954d3e3bc8b27d4713)
(k 8 13 0xb54a93abb0834c88545cbd50adc3148f589822d5324dd429f27eb58bd324c5958ef4fd355da8c2d45aa549d5d8a1083ab96a952656e1624cd9450ca5515985d9fd572d53e162d12a285af4c52a69fa6abb519f44e92b4946d5d4835092b4c860acc9f15d4d6d223d6a576aea119e85a66262eccf4a44c9436138c599424f90b4cc4c41957508c14f8cf4c9e69616647a7489966454ee47a841fccf9ba26995892b4651325689c6c51e5689a63532f28a84545479b2a17611da4d6f20fec53b4bb38c9ab3ecb374a92b2c22ee6e949dc4cbbca79de89a3d46c3))))
(br 137
(br 82
(k 8 14 0x9baccb6a162cea220e6ac311726e8bdb47bcd873136813eaec12e7f16698add35a989785af45996e26ac32dcfe2cc89164814d53a1f5764dc8751b149496a16a429f442c3442cc56e564894e57a2be9b2533559b446184916ed22ec4eb0eae908aba7f0b26cc54d546c92ae17a793f9753947990859a0d0a225394a56aa12a255d37c58895643f9b2bb112d12429f8a395b3ca89214db26be62ac4438b61e49d25db2214c52f445adc45ede2890ac33f8b32163e92eb713ac3ab95313f5b90e4bc2c4392e7b39c4eb0d4617b514d56a99)
(br 77
(k 8 14 0x14db7a571716616e4bc6d6f95a762d28936460b2473a66a75f0ee0cd73236832fd6e2c75b24dcf4f155b6a6a262b12848ca6ac13685d96e5a97e731768da777713ec1af8c92da9aa845bd864fb06ea256d913ec12a695ac495ada98a858a2847f162d92d46c9623ea62a34ccdc3b8afa745cd5fadc34afa17535b93d3162e4f4d933d2e36427aec224a162cae6f3f12962a1a56d662cd0d142869572a1c73b4fcb5cdc9baa3953e9752644c9f4a12cd0d27e8b89d95a1ac5ac8b79766ace324ed73714259aaa62cec629064cce6da54d0d4dcadb8e6357)
(br 67
(k 7 12 0xc327ca32c65ae5613a479265dad45db6696314b7a9c5c42d354e8bf33cbb146c58685fc2c86adca0cd6c21325893f0b1475b09ea0aeea73f142bb9ce5b91954467977872365dadce75a8b130d7708e91906b739d46345b34f0b22056d564fa98850b04c32ee161472b275291464fd4d0d628e5436a234440d84909a32918a98d4c248fa4bc356f57)
(br 97
(k 7 14 0x7f56cbb26b6fa58bb1b2c52dea71712b21a95d2c95d64c3a97535358a142711fcc525260a66a254ce360cbb5b894a84c19acdc1464fcad0d54d359b8b5364a35b8a373d3c5dd2e7785dc35534dd6e45ca597737629379acfc4b93e38ca8d4d022cc9728c9f2a6999484cd44a9a7ec5242b79b84ba54ef2db1727cc1ab63facd3b57)
(br 62
(k 8 13 0x5ba844fac425c9360932304b35092b54d623049babea12a6b1c69fc22e9d264975b97618a92a749925c4ba5566d917a4a9665889badcb3508d14fc844f8b11429f9b9ce24c9f5b8d94bad4a9858d3c86cfd6e133651ec9f2569fa42b19b84ab64a12652e73a8c628e52d6c242eaa554e52d6ba554c52d6a254c62cdc5f962e3b28b2bbc5dc2c949c69badd51ca8ed56c5d98b65988e31c6331b2815ac7798a18a816156f3b16e62cdc9dd3c94acb390c59da7351b690b0d94a8eb755944cb94a8ad45889d4cb16b357)
(k 8 14 0x2c424d62242abb249ba4cb15093abb0894e8aa8c11e61a8921a5a902834b8b110d62d6462a1a694c5321fc9727e8ba6e24937a68bd4b9ac79102b150adc4a87f2dcb54b87f4eafc0d7795550d23ca11a231563812a8bd3146118ad93949d2aa5098a411926c9622c54255b68bd2dcc50d99b92e7390458942315b255ac9532a7572a73f4de62a316a5e8952569fb148f588c525483608b12f4c527286a6e94b05422d4bd2c42d462d5eb2191826299e692ae51cc5329f))))))
(br 97
(br 167
(k 7 15 0x9ad2c9e9db5b4fca3cec1c7733125bd4d16cd9351f29ad4d76253472ee764d5194c6d70f1b25a8c151d572dce7166419ce7921eb216ac518b6d54455c65621fc39ad5575f867ad4d92df57a58b71626c99f372df5751d472b14b4f7124dc9bb69478caa24352b27a552256f1b1465f962146aca8f2b2ae9f8c9034aca5c36da21b8f4aca3c0c9fa8a6b33)
(br 152
(k 7 15 0x12b08fa38c5abb8c2a67f25c792756227532bf156506c24ccd99b8aeb8d2b27f37588589329d13285162795f9614353751dd41e53a6c8859e44ece54254ca995671a6fa71c6732325d0f26cd9462ce56238c77d4d3760877d4c52aac4ec353359146999b20e34fcce6e3667e51d5b16d9593f33abd2c576ae8d8730b33bd2ab8d949fb09474fd5655cc52dcd33bea73d)
(br 157
(k 6 11 0x55c5867e5744bb8d53097ac9625fa76ae38e8f2b16e2ceae4a4e3a3cf4a3c944f8ef22cb3a399e4d57613a5b5635b16347818b527c28d124f8fc56557b78a1ad9cc59942c19593d2fe3737)
(k 8 16 0x1551834755c99c351920626cab2eea69faea2cd379296d8cac43bd3f5d66ea31b2519774a51e5cd19585de4dd611b319599c74b15351e06ad9c6779374fd1b59cf43645dc3d0ba3a6627e8ba8451e1699868abd2c85d1d338c8b9d5d5b15b8ba0685d1cadcfcadcce7a58d732ec5d98a6cd2c3d97a8c921327b1b6d6c2e68bc59735dad70f0a1629da18b514f56f51c8cd6d63031b24fc52e95a62f5b75c63227553a89531131740d6527edb339b856d33b7c5c4e9b24e489588a34cd4213aa12c46ca7a3ca422854658f144a56c6ca076f399552cca160cdc5c53a71a1a54c4c9430dd5877d4ce3437221c6b32850dae877d4d3738d834718a5b8e7b08c5868b70a350b14ef9bcfc584f238ed6738792956b39cfa5fd6b5a499508e31cd8a464c559d5e5759))))
(br 82
(k 8 13 0x57c8129cbb4cd5952c34e66b12169e98d1d53d5e8b742d3d33d422becf588714c85fa96752c53d649e42dcbb7c9421e44964855afcc917e5190f6d4ca14c48bf409a262555214a3146aba674b2733d64855a3685afcc92165190f6d1a67121a40b153219eb742cd3146b4923aba1f5f346769a64fccd629d0bb779362c4875ba162ec64976ef1de9b176b742f4a2ecb126c5dbbc4190eb742caa21c4da17a3554a9a6e9fb688711e46eaa4fa558ad90b555d7eaca962bae32ba9fd8499d4e62315212e24cd64a389fb7dd49097e58c6c62c0e6e163572dc6c98a57d6f53d035312a5197e2cca1315633712e42d352dcc551b8c55cb55f93751931554b358a76563645195462ede38e8f892425196a714ccc5928b31665ba52850a12657a67931649e4598b34d96e4ad8ad912bae8b37c8b368a744794259ad67b3b)
(br 152
(k 8 14 0x9d264a99c6c117638d828718a608aba1e4351b4de66b72c28da1abb2cc10b3336592abbaa545d98a26eb72ccbbbaa8ca7956314d3a9862c5dc640c5dc5d3f22e9fa576118a698d3305024cd3a47d4c69982ab18ae3ac8b0aac95a9f1b09cd1d338b9339fcdc7cb8eeab122ea78c12ec4badd1b16e9d23ea61cc599df6527ec221462ac48ba85c610ac112ac955cf44dd0d2acf9176d14a83490b3c8d13be7ac93e53a2ae878a7274ed99adc9ba4cab608753e52509562da50f2a69bd5cb48b742cf2255928cccd6221a4a8fe33b047928c2dcb38da6e29c51cce1a55a1532bf)
(k 7 13 0xbf1465889d13a7d3148f2cd7e3e5035c6b3190bb304b33b92e2ef553154e2cd6e38e8e54eaf3d1415b83e98aa755ea60fa5098b6f2af534ecac4cd6e4acef53d4e274e3a3c947c8f6588bb29ea6485b31ec67a7a954f9212fcb18d8a73249914eb127e062c49f0c5ad9ccc1076e2cfa276aa2c49f62a9e5737))))))))))
(br 138
(br 158
(br 85
(br 79
(k 6 12 0x2b2556de2bc9b2aad7af8c15cd552f75f39ece35c59c7469cc67f2b0d3496b24d6da55d3f98c5c619064d94e719aea789b29ce353c69b5ebe35ce3a0a0b330d3235af23)
(br 89
(k 6 12 0x474cd3f9369115f11a591c531488cd4c471588c350ce43f9364e6a25bd642148d6087f58943491365f9869919a1c49b234d61c562b9)
(k 8 15 0x19a9b20c4dd3ca704c9726c8c6ba90847d9cb1a4845d1ab911e999a8469622348bac5aeb908929cb15cb4cbb13222562c336853a4457a24145172fd1ab917299075ac9268b9315fac48b906539129d2cbbc479064b92228672a485d2c5122e491172c3126f5b18b128254562b90d358b5ca8b0eb207142ae48912e9123e9f967afac63a216d729c85d1cb7a78b92be2e66a85a44b11729ca8662bd13a5a9b217f3929f59225624c949324999a8cd23ab12849946845dae98cfc64d55362855922498b24998596e9507fa88a12e66a698752ecb10c38face89186957796745c9522ea1718a395c672627ac5ce713157a9eb74193534cef38c73d3d1e17248c7469bd448cc54e1df6b45d1b1132b28ea7c2dae8b)))
(br 78
(k 8 13 0x54d174cc599867a9fc29e06a306956d729c9921a46189b69ac469a66b21875b166b128461a64c9cc9b42ce726089f41469235221877d234be9394696498931334afaca72451b53245d937104fdbd172fd723d531372b92762cde5322078b1de95dbc4adc51d505b9a8353256e3ac9935d162348a13c8c1284b19c84fa45124c49dcad929509f13b4fdbd172fd7245c61a559222e7353c9dad4b78ce8ba7d3335)
(br 113
(k 7 11 0x43c5ed7c4fa1c9712b4cebe3bd35a794fbba9cb7923a7abeb728253d59d984996eb32f58229f732675f13ea7d56e246d334ac5396f4f4a95fadd9c4c9425b59a09f4c9735b11753988a9a2c4db06b31716b2ee3e254acb0498dd62e85a762b2972d75f5565626a972fc5dd7e6757)
(br 92
(br 173
(k 7 13 0x19d592fc4d879539b4aba8ec308f29cda990b74d49b3bc5c8b9eaaca9e5766225ca35b891d654f26b314c92b45d86ef12e5649ccc65628dde091579d489272b15f8a3246afa788526a7943c9753af48b9174192e304afa0aaa45ee65bd3f5eca314f6ca624bccd0315e60a7f1742ebe87846b5c58b155591a7c9dac648c7643db133a2e4fc91d46b2b3)
(k 8 13 0x4ad4f14253a9e8b11795a7c42d1baaa62ef28e33ab28baccb393f12f51aba8e51dde55d471125ad9d4e62c3b28e671375945d662e691e9cafd9d572df47a784494e9913bb3a62b15fc0c958c377891bbc27f99afa472b4f88db626756517599611de9adcc77c8cc2a2eacb16b0d7f9253cef2b28bacca7819a4234ac9dc4b9b5622862e1ec95a8cc32ddde2c42347b58a5c4b8e641a9ca15e8a725ca128d164d4b7235661b5352f4750ed992a29fb32667625127653a6685d641ee576f45d3ed72ba236922866a1428d6184494f4914e3acd5322848914432a64ae90b9099954c675bd179a9d4b78ce8b96fa4aba90a353ec1))
(br 71
(k 7 12 0x16726a9529e35e7eb3a8ebd45cadbbc30d2245d62b314e29cbf3188bb155f4d52a56d3b1ea8ec6c6195e8e9ed7a2f4c530dde2bca79deb14594f19a61d6c8bdac53ced3f6f13b14eb3c744f966cdc28ef26b4f56ede2c458a54a3af4b35f85fac49f18aa8af4b33beb233477abf318bd4c2f6922f6b233434b5d1d5656216da4ab2d729d422cc85afd5b4c848942d74486bc5d1b1ae53ccdb361)
(k 8 13 0x30aaca2e9723e56656e722ed316264afc69a064a8c5bec3c578bf988af4eefb050958f8d38bd04988cdc2ade4c62e315315fd7c9dab22fe625e4d98e9177ad54a38a72fe9e1ae5f95b35d36778b8a727ea3973b3cd44d85bcc56d5fc5c29ee6aacad2a0d9aacad1625c48c7caaae72b16a52562bf29d7a3155559c58b5caabd4a0aab310b741ae62d4b759d7f4f7796729ea3acf852db170ae32a4c588a0d253948afd671b))))))
(br 146
(br 100
(k 6 12 0x589a44693a50b34558af31a4494956a9cc422e9b5c92b29d3a55c0c9481e555a7abe9fae49d819414fe2e7714666ace8ba0649c4ecee5628e9fc9c5c91f3b90a2c518a33c8a348848afe62bd)
(br 80
(k 8 15 0xbd31477a56c33342b2b4914ed234d216ac32f4cd3c9120a8d64fa7aa62c33145896a59b36a6812169f89b9994f9d89f9e4589a489b09311a66297b59159588fecda9a3c958b14d84cdea4ce57592c89b283690bb2eaca3ad64d228e8b91f93b0d12ab0cda79ea959592c4cd34859b0ccd3c88728d129d17a1164b9b49d10f4ceb22f692795456222c9f438a740d2b2cd462a2679514f9156511e8d668aa91e5dd053f4cca4a7e479773b90ae451a2e3344ee56b14f93f7796729)
(br 72
(k 8 15 0x66a34bd1865d97a6696a79065589767691a6928e9fb6485a7e42e669d85f9947d0891f562c529244af4b5336c28f1462fca36299ae31313ca7e45966579214f87307d47af425d1e39b0c3c912bf5888711e39ac58a1e53f2bd6a166b12ca46a7d9b53046bd493a264223c93a241951e3e8d94d87d47d12c3112bf1125faed621a45906936682988d9a399d3f2164c53f2c9b28b668af5aaac45976a9a6627cb39d87b4acbb1464fa2cc645c9f2a8e2504484ea71a895117a4cd494f9e4a3a568b858bd1121f4b6b113e81628651d490b0ccf2ac66a429f4d85faf5210bda08bda3a778927e99de4578c63167e35d0b38ca73c9774946ae40b1be9da59ac95928c4c502bf334f25c9129d)
(br 92
(k 8 14 0x17b28e9fb64a3141af89ba78a39f99e6185b43d334695703162669b28796b1712b5192b45eb26b44e8b726d039513b652359a2772b45ece9f1161b52e4e89b30cd71365bd64f227436a92b1136810fa87a359a49c40adc9f51acc4b84b9b44b9e56225c53a157e0da7d20443d235547576ab6819e49195681a1546bd26616b2b4ce8e5cd5356d5f0d92eef64496b47a09275de7e5745bebeb9d64acab6afd067721)
(k 8 14 0x58c4fabc51ace66cfc3e879ac946bd10e51b1444947505b21f4f5336924c53352541ac899a6c8b2ec99c2c9fd6c8fa7e42e6622c9f9ddbd1e09761d64f52b331166cd0c54d97e539cc266c34ecfa7a85a9b3414cd3bac9679895b4ed9a8fa98458521aa04538fa53cf54aeb2590ca5994e4db646687d619766906947d8630e4e895589dd7426679729334eebb594e8a7a6c8f262bf29c26e568b12ba3a7eef27f172569889b4ae669fa769f046d256e52536a889b62ace52b1)))))
(br 149
(br 170
(br 157
(k 6 12 0x2f64c9678d1625fd5cada8cb517eaba8e26c624ca9e2c4a359e2c2cc9fb3ca4325465a98b57572566529d14615ea315e95b397eacb8c63569366ea49eb2314d3363271b25ae1ecf53)
(k 8 14 0xa35d4ababab38ce3eac41b3b5bad645cb4294acabf2525c9212d26497375939672d294972b17a97559c64972bf9885cb06a30b9c28ab48edeb10b142d56af9cf672d264972bfa796f2deb4c5c5ecd9ba8bfb7ad34facd1c9092a2e567172a37a8baa54a32ceaf9564e972a9ac4a9afe6259c71d7c6bdbeb204dac55673dac818bd396df5916273d7c778ef62975afd4e9f392f67aa4e57e3a4757e2c4a9c9d1d2bf6d908b946cb6a636b5c47ad4eea5bc5ad5f6bdb51dc18a99c775346b598d8bdbeb34909b168b1314cf578b12fcafa8e62564d69b6ca648992ca57a62b94e4c9558b955c98a4ea32b2b54e83eac4bf634b5366361b31d1564ed645196a6cd3ede364b94c54f2dea7d66c33f))
(br 145
(k 7 12 0x57b34d7b6d5caf8b92bcd7abd648bab635cafaf894b5cafab97555cafd769f491567a8872bca495694ac2d7ac88f99eb72c2c5a7cfc19fa8b36da05f21d62b2ae42c5725593aaf0b94a4ab58acad7ac9515be9f4708b2cd6255d3e5b4579665393e8d2ea526b2c534c5193eb75c8b729dc64e458d653b3b)
(br 185
(k 8 16 0x8e8e79389966d25512633f242286b26c949564d9d39354ed6a5253b449314d53b4fd4c1eb7b2d6a254e6a59553988cd142669e45beaead8892d6a7ad2be5655757f1657edea9e5cabdae922df7b224b527e762b36d4ecb3bd44dcc6724e47aa63992776f5867eb92ba2c4b6afcbd9225ab3692a999f5ecb55a6a31b2b23d527566a22caace2d6154e625bd5119a5197f539a8bf56454eb209a7f66e5ca3a2eafdac2c59a5fb9e924c5592b3812da98953acdace79c8aeac327137319faacb496a9f89f2d676147274ee6a27f7b5949f989573d466b227ad644fd37314ee729d)
(br 175
(br 172
(k 7 17 0x1ae98cfd4f1ae66d24b3ac2b78992f4f628cbfc495d27e3c9426997e752729fdf4bd2a22f52e525514e5a65fe6ca8a73895896753d515263a2934f13e4b94e5fac4cf2929985ae464459d84b0afb319f931a78b139e724fcf5a88bd22ccd2de92ab0ab8597d588cbad673db672a8a7462672a895d5be92e3)
(k 8 13 0x11d2c3312a73913226d928e9539c9694e4c99ad9c9da9e5a6a6332b9326623235753d539c93955c7f2d6a21fce30d65cadf83a4b34172671b27d45e622d5612acb923aa7ad61ad8973a7f83a48a9cc4394bdbaadb4f4ee722cebdb3e526d29155c7f2d6a2b12929c8b34c49ca63bb1c6a9e74667029fd86ea54539272a4e4454e6aa8a7375669351394d53f1de6c449726c8ab2e6727d2ba9aaa29c946ce2a73532eb5d25394ff06a30b998a6aa893b53e7247428ea65c93b3b28e51cfa2dc7b5c6ce599af4f3c840d4ce315e9d2e4c60734893731475ce137314ee7ebf27e49d6da49391cf494fd562c3514e45b5ae508b159d25725b561526a721))
(br 180
(k 8 16 0x66d4c336a6adc7ccfb22908e354d61bad5c47ca135d9b4f1295767653e7228e6b672ce60d673351ba9893b06a359d21335c619a69d24b6cd473d45565b65214264c8454e7254d519aa8f67151719354e551a9ac375151a99c6cd1de145455b8face5d4b8d9c6bb369e59c2256266ca4a7a6361a399c94a72a495751e4251f0655c7ad1c94a72a8d3ece1af4f356a8d5cb398a6bd1d9b6f131a39314e6a62dab1336931715e43936668d753cb699b3b10a4ecc5924ec34d364ecc51d5889d2768e93426e627923ae748afc9ca76a3947989855b5314c8af6c8739874715e69cec69ce5424e53b15e459ca69cc4b689f98a0461ab6b8ca6a62a73151c4d96e69ce5562a73318b3924f3b718aecc4b29023aa844b9566997eb10bf98a453b59)
(br 115
(k 6 11 0xa3db44fd3ca3c6c9d16d53d319485bd2716ab28ea8a922d4d9a7d847aa4e272d92d69f5326a98aa22b3314d6a60c35769e98ca589324b09565453b599f95719f579874f2da6195f594c6737d)
(k 8 15 0xbf2ac3053f2914228cbd4c8b6a056728cbf5c8b8e7d5d30d93351294c8ab17abf5c8b294e3056eb3a0ccba52ab2babfac99b2fd93313066697f510c13949f2c321ac9592e4c92b25c9934f98827cb36697eb91672fe62a7b266b532b64c6ca53cf524f85a8931b0929ae967574b3bd5910b735eb627cbdb3cc4b39ae18ac327cb15bca46b9664196e8f929c89672c662ab1ea28c9198a7435d221ae796065259cb390d86b33f0b8aeb5756d539a89f95e2859a5fca4cee24c9a89894a44c722c9ae96d544aecc4a784b97f6dabca6b33b2deb8983186cd0f658986bfb685f96f2fe766b8c165c45ca4cd8e32e70a8bdad9b6dab8336df4f61413f9f66b076da889f5c565136779a6c4e445c869d9f2e59e536d29e27cb1b3cc6b22b3850d3b3cc6a739)))))))
(br 152
(br 95
(k 8 12 0x3ca72b71c64ea52932524293aab2a62ad53133a99e6b25ed332acabd4e9257c7d0e647d4cab09b4aa7672314ef293172ce52b10750ef1740d621373343c39a723bc5c9ac0d3a0e647d4c26d6253c6c51aad2a5eb2426cab408adc5d0b46dde274ab8185894e57c6cab4a91d30caf26d660e29a9e4855ea648590b0c15591b54d6249a488f13a7711e4e95629e36952f5922cd49156952fabd9c8b32bc9b29c5897b6114e42d635338c42d629d3c89fbbd1726ab3236bd4ca442054934c9b14f35819572374f2168dcfc87d1dde23c971574b9e4852169aa457ab9)
(br 172
(k 8 15 0xf527e9d962489e4b8ce4991ea365394d97353c85a669bc5aacad8afcfc6c983414e732c5ae63bd5d2f477e2c2beefbab2aaee669e45c8be2c9fa2f990b11d4a7818757795b8ba0487a664cf1749166a7d7536b90b33969e3bc6bc5cb30adc3d5558b95367aca45dab685851cbb156a7938bb8ba16ef1335a62f5b4d8ef6657124ebd5544aa9272d94b49cf5da78b5976558a77297b2745d3b42ee61365bc5d337ad4ca7a4e14248c9dca43c2ed5f506c62aea7275994918739282a4a1c57e92cd8b9272dc87a4ea3123055eb8c2c4b93c89fae499488994a93319a991329114f4cb66e21953cac4917294731b53105c6aeb3f53f3217655ad727091beccd7b61)
(br 102
(k 7 13 0x13315f032669f156951622c56e55d5e65d735cc5cb9c7c50845aae2e45d3ee30a19a95fb2847cd52a24c8f8185119c7d24ce323d3f4f0818b99a944934f97326e2ed711b5ac58b147128e8f9fcb723f9b0d7a7ec4ce1745c9d481292b13e82e536ab2dca9a7c3b9ea59cd756d36b18b8b10919a96e7936450ca526b3)
(br 88
(k 8 13 0x136b9274ab293292670513a57e36b0dd485a1e8da3f670ef2ce9eb994f274ab29eb927f61ba961828a3a7f615ccf5b3897274ab136b9293292c3051564e89b5cac37515653c9b5c8f594ac367cd99c526b626d5626d7226e522ad61ba8f55cd610c5ada6ecf172925cc62d3d724e860d2556948c4ae4d914f5ece45c95749ba832dcd611826797362d3cf512a6299e69a6ece524994a60a7d073a6ca7a3f7529f678d91e4e8f526d5621e739a655a6e5293)
(k 8 14 0x629f49309348b9432556505535b95e26d731715f031175ca7c14ebd6c99253d733d54229caf4c91b4e94f3d44fd929b5596917ad917a99b08c5324bd266b727426d925eaac45d8226d92555355ed4c5a5422f5b24cd86ce951a6728d726f764790f1ae55c9f363644d6a6b0956bd1224cb14d33e8c53252633240cee32936b90aba4a669fa7626d6128e6c4894218685d6cab40d726c9f455ac271a4eeaa3272609922bd32585224a4a4a529ca8440d36c915e9915671ac29114f558914eac2671395092226d3251cd84ab249ca849915671a44af85baae9e671225093251d889cb0c9118a5ea64fa43d1f4cd2705)))))
(br 143
(br 85
(k 8 16 0x2b3271425893ac30cab9292a3a2e53aec225725b976505394d53f619b49c8a623cca71890a92b92ed124f123a08a8a24659fa6a2d63d527bd927b38d3a9d0469ccd354fe421af414fd358ba042dd46438895895949c4e535ab8b9a3a7f7319b564f5a0a6a9fd4e4211ecd2c62e8b24e2bcc3a78b94e5332a3591ea244b95647d44c9e423d54f518f553c565a64fea21f64e895889fd45355faf45da82a3a7e3bd1a1c7631ae23d9a57d3d1d9a96e2a699a8ea4a7f210ca71cd47a8f547512bd93a54a896e544b7a09510cda7ade7e53e6a565474d5494fe4eb3)
(br 78
(k 6 10 0x4fd3244d449395f5519a6195f3911b2e67e4eea6b328e30e72ef273172da1ccb5938b538cbf9d84c972b32569f35)
(br 169
(k 8 15 0x1552aa7d5645daba17abbacccc5e9ca3356617348972bd39466acf622c4cdcd85daf4b3ac848e6c5bd125cbd4cd176a89a65bd66422ee67412aaa894fad8a78a6b9af4b34599b39cd323aa7dccbf5dcfcc2985b99c61f585336da2ee3a68cb365ce3b1851eea66acf6b2ec598f65dd6e9f35142459ca15eed3057a28d2a5ec7d564b5598a889769c842fcee4baf6ee34d771a6b9c9d4e0e3409172126a952b25faf4b35b8b739493b12bd29e5fae7352cecf3b)
(k 8 13 0x8725cb1284a71ea4b9625094e2b6cb9dd732fe6a950bf2c4fa254bf48af44a962ef122a7848dd5674a84996c97589395259a0f2912657eb31624a858a457a778912645fac56629f1b1ec4d52a29d7b3b22ede8f0bbaba9e2d65dd5c5da934fa08b59774f9a8bb9983baceaf0bd4d4eea10953ba8c4b8a8ab3739396eb39db8cac899518a4ce4b9ab73f588acd6c518a76796e17f7b1cc8958a045667671912b9a2e424844bac4bf09635a36675163d09744a9e5fb5c5264e5bbb45f9594eee6545eaa7d6d7a1ec8b2ee2e2347a994ad95bcc9dc3c9595199b4f0a39db8c58c6d66b9))))
(br 122
(k 8 16 0x13b4ccb3c6c598bd27ecf5316793a66ab17e2cfa55b582254bf5e99a9924e9993f4cd6f4793b4ce3617ab335c5864e91d0533559414cd3ba985fc8e52b1099aaeeab68b10aaca2c48d668995f99e266ab2c43f91abd12345e829fa7299e0c2ad825e99f6713612759aacfe46b349210e5892a5d4743f91acd11abf33c468febd408d750493cfc93adb33b0a4477ae6544bdad92145cbdc5877e2cb243c93d7c4fa2e5e9ac5f966ce30cbd29cbf478cd66c2519d1756566b91235c91b49d6217e6bc5d230d758c9e8e56cafd4c4497252487b3899519492e563271465856fa3aae5beb723a096f58d5f55d1b9c848d6f1746d279f8e354ce527c5b91a93ace775527eb68bb4ed6eaf939878256ce2e57e66ce53b4fe3617a66d4c2f5565da53494fcc28fa4a99b479385ea36674f)
(k 8 13 0x9ca6a2c3234a6ee4d6dad716f9fc74919239f8d72aa91ae6535927eab85ed8262a1ece54d292a6abacea3a53172ce9f99c5caa694a7e7d58871aad7b0aa3ca7ebb5192938c5dd844d8a35d8b128d5753acc9c2ed729f9672be55ac457972bf8d899244c3146b921f470b985cfe6a26cbb28f6b2b6b942d3f46e5251c5c951c2a93414fe462eb8b5ac43ded673062e762cd975acd4c2aed65dcd458ab3490abc19773f30a54cfaacd1e4f4f)))))))
(br 144
(br 172
(br 134
(k 8 13 0x15e4dcfd3709f5b96abd20a4a8398da5ea244093e59ca56a28f0b25244adc9b42b0c94b344a53624ab72ecb35097a5288933cbd2963a294a166b44a8a5215652cfd4b16f473a8b725ca527c3a94a773445455d4a65689a6d9e17e69cfc5ad04529515a90b2913e21536cf1254b8811d54652c7d122dcef2830b26e9b5389290a8119e559d4a55dae42d4d7334b98fa269191f216af9374752e562b75134ced29c69aee6e2fc49c7ced136a88e2bb9f8e33b67291)
(br 137
(k 7 11 0x57c26d614791d2c34d16fc197b555c86cd56a73f2a2af96e5bd3f57dae5a57357ece5b55d536af3b2ea2252aaa9b248857aa3254755d2b6b3b1671d55722d4b6dd457aeb2524e4fe1755a9d04b7ab69491e5c8e353555938a512aaab8d5314ab95b9295bd5b4dce476abea88b78e89b5446cc744897560bb6da1376d57eab37)
(br 146
(br 157
(k 6 10 0x127ba9ca19ad35d4af47d84729472d35b698a1344a3ab6b1366eb3724e2de6f530af3a8fa668cf335225eb8c449272df0e2f6b10da5aa25a60da48ac4a0af2589d48fa24d9ba89b2dd5eb9)
(br 153
(k 7 12 0x27cb514ad9122ed28f750d12f5721ae4d9d44da24ed478d127d56d3127448a1bc847b0ccd58b942ace3938ab5b9274dabc47cb7508892d49f5889b6c92b3d49b224912d2a5ac482a96d9a9854d6289365562ed272dc9b40cbd2cebba7d5f52d72296b92c5c751)
(k 8 14 0x2e419b7bb9a96e3112689665cd4b555c66bd4c2ec69e2c5597557d7630cb93371751b982ce3e81d46b6312d317971c9d872b6719272dddb691766771635c7aa84619aeb136469ae6eb51a9877e2e97371c6a98b7aceafeec294e7bad4cb7adea21af755bcc597bb3dcc2c57255adf5f1122bcaddd5625d4af6cd568e2de83151b7e2d5f156afa58b79c6b13b6932b16a4ad425885ea445a9629b938bd2f2768b5a8a8422549489b2136ab3697a5aac586256ab38d5e2d5ae2be5790272922a4ac4d9668b50b53ade42d6f28909b6991f4595e488052459ab111657b6493a3e23f97d690b478812c5ce5dd457341)))
(br 164
(k 8 15 0x72df4a6e5438eaa82a3a5529aaaa3ba506bd1d5b7796e4ceda27eef1c72ba687a92ae38e8ab38eba256b7aa69bd1d5b26ea992bb7c7c3c92760b8eaab126651ce3779558f91d28e71d566f791ca2e54a3bdea24eb9aa9553d6f22baa528e719ca52d54528faf558895ab66795b8f9c75516223d72f544e3452895ad69a2a65e6b77b2b695dbc5ca4e578b12d4a561d2eaa2860a256a5256b5aeca44a8f233cd74296a14a7923ab55884296744bd48ead582ed)
(br 170
(k 8 12 0x5c9aeef1866bb4c69ada3bcd35c9ae93dd4a39ae93d7c5bdc71d2b62dd5f34e8e224b14e61e2eca3ca4e38bbd4738aba0855973415885ca258d282a3ac6162b73728eadae59e4dd671de85d1d27718e315b38e6ea3dd45054bb7a8ec12df3f15671abdb251ca3a0caf94cac5b9a62c4d9112811a685df5864dcadadca0c2ca9a6ed35c885d4dae282a3a7f5393855ade366a73f2b7391ea2ad866b979224d95cd05062a6b72a72734d5f1f)
(br 143
(k 8 16 0x60b8c9caac58cdc52ae458adc60937505333f96f512f22e553448b5306a2d32524289d933bdd459a5ac9ba829da66bb608d93044292a52a45db6d0a1294ee689561c6a2344a5779a628273dad3354d5b2393b4cd5317e68d6ce61dcd138c479a25f9c6471a25f9c673de8a0a7e99aad53bd861a4eab29caf3441ed56539272dd5ebd122a518654e4e3f8e75ba8513050732db7ba096b59c6c5755aeda5ad754a70b7b1f2b4b7a739d8b734cbed46661733b173415a871e147a8ab4a94b6d9cd74949c61a2ab2e4954173a254a509ddbeea42a26db4d)
(br 149
(k 7 12 0xa8a9c2dd42a9956ed1426b956a9972b10fe5bb8cba967c68b359f6a4dd6f1ea72d9f3a2dc559733f1567197341c2885d4d4bb0c74546662666c9c78539682a5858d44e314226cd3b39af3319a42ca5ea2a79715b9bdaca54a5db6d28e39cd1be8b548d8b16b7d5b5725b65259d47719a53349526676ab694ad4b3966e5b0d34b7ae6bface5bf3a28ebeae52928eabb8f0a49d6f59d5f52edb5d)
(k 8 13 0xc10c177aa3b72a38b182a896f3316e5f89360d7c939de36b162dc4dc9e665dce7afdf476a669d8939de5ba8455b05866b95f2dcef344c122e998a160bb4c5b3a6be3435ebe5bac4c595bce8d335e67517add42ad824894a29676668a8a8491252c1619ae4ccc1182892664cce344e3499ac469ca41729f99d45ea16252a44d908561a762164ec176db42dd2634c9b2dd4e49cd313e9b2dd6210b752d499a95b252d9e2ccba9cab3967412da5bd4d4b71852a44b1305db1d))))))))
(br 137
(br 73
(k 7 13 0x5be9a2dcd7a8c7c4ee475f2ce0b725e831bafa2e46d6f12e5de6d732fe3f5b1672048f436be23e2f4b1b221c5799e9759c59a96418a120c5f2cd2e5fade365a433ed269091b4a2539216c98685face7717e8745cd747cfca095b9f8b0cfd3b4089b4f53b9493d2ce50cecaad05c7572aeaaabe364949b27f1664fa36a22ec73252b52529f9a8aac6c474fa66d2c2faed6e2bf512d75555d3737)
(br 156
(k 7 12 0x3fca4b12aebb2aad917216a89508a16488d91e952d4b68fa5cd55622ed3eef0a127dc64fd9e5d8aaa95b3350892c4bb9499e6c8a12aeaf28dc7271169d976295b2679535551f12f837183a9eb552d44195ea5949555767a1731f15f57172a9cfeb6b715e142b727dc62bd1d5886f2af732fd375d95d55c4a967556c89bd559e9b)
(br 100
(k 7 12 0x29761504544cf9f91f56d519da834d08f286ea28ca14a91f23ca152cf454ea2a5a760ef47d7d4b9e8e319b532faa8aeab9a0c94a890b33cb1364afa47519f89517156cd71e50ab910abaa967a5b4b749cbaabe9b9b89b254a10aa469624292b812a26cdb4b9a0d545794a51852cf44694252ca72206c67cf452b6472d4450ca6f6142aaaecaab3c52b64e735)
(br 92
(k 8 16 0x15b5bc26cb78ba3e35c509af735554bab8ada950b33c6b8afadac4abaeebf3d19e5d94a5aaea33e1a54d71928599af5f54d5b55e7a296afc2cb12aebb2e2cfa686b96fd9afe57a2f834ac8baf44da1ac196757aa86ca7aadac4adb3c52c2c48aaebbb0cfc6baceab961859364fd1f55d6e4f55daf8afcacc39ae912f491d5ea33b021d453f304af9389f2bc9f982579dece6b89b5b8b5176a321a59a6cada3c58a44679767188d4b95e588970a47cadcfc6789b6c963671625dd7cce2aab1136e32ee2e2168938cbb2c57f4118baa91a5d5362ec8d26ebe0e333eeb5157d6e0ce3ed564f3730a284a33e8a326ede5bc7d284a528c9b3a846a5cb7a8c9b16a398a3268eaa56c89b284a327dc630eb8ab78527eafa6f6f678afc9c3053e52cdd7735)
(br 148
(k 6 9 0xaab164195557a9462c8352b445a8b52255e4dd362253ec109f2b8da4f55eb12769e8aad45b79b8b71b4832be6aa1)
(br 68
(k 8 12 0x4ed3f4dc35ea62866e2c45ea851f3d1eac0ada17f53bad0492a7a25c9f26d821757aa7a92af5224f563510b1a9a36b0aaa1227ad467614260d566e2aa92a843b6ea86aaac11829baa68dad6820a326c9739cdca5aa71b0b5589428f9ede423eabd34abd46761617699f4d16a33cd75096260d4458983559f88dadc255c68d99c46ce3adaaf8545c589a2bfa0957585515566f6916da8852cdc8f9e8bd2964a102b53049e8bd9ba9452a56aad9)
(k 8 13 0x17765561183552ae38ccfb095da8cec5a8b548867bd4912954260cd4aa8aad5dc64fe3635c912851f3d26ab08a5a8aab3710b33cbb528cf2ec5f5a88d29495688bb47c8d9ca578e333e6c579776f45d421345aabaa6bb44693e75609254744fce64f96b4d2375d58867ad455e7654caac6e7e9bac433ade8b84899d6f679aea12f250b045096a4a91a58b44f3691559fa969d94b27f552b6a597b1ccb5aaa54afaaa9b8d8af15e9711a5892aa326dc62549b26a1f54645d2e5552a2cc7d4da0445e8266d6f9aa767312a4db8ea607d4591a4aa943996a970a2b78faa326e6e12a46cf4e33229b16a4a955255637d137a8aaa38e965f1625a9e51ed9)))))))
(br 142
(br 170
(k 7 15 0x33ce326a9fd442c67a6088954433ce3b78bb3397f3d4295114b3d5a89b953b7a7eabcf45054e5d99e71d446b8dab1dc8cf19e852d5f2b92de1ae57dbe7ea58ab27e95dbc4294bb12ae9fe1471a4e7a362c29273d2d6a595f958ef91dbe6ed91aeabaa69aa82364b32fcd79f85aac4a716a91ad6a9b64cf2a6e39bde44fd6260da44aea24ddc62c59f49)
(br 164
(k 7 12 0x792241fcf2f511e408fa5453d33d12b51ca35cda2256a952364792b40a6ea52a22ce891f4599c6a8a05ea1a4729e486a250a32ac2cf52a09fa26fb3d113515ab042256a23d2a528ef4ae1667889255c6d10f26093d5e48919ef54290335c5397667a154a0d252cf5515aae45296a1a6c153976112b52949ea9cbba88bf858c1334bd3d485255c64dc59cad9e91)
(k 8 15 0x2a2b095154c559ad7e71de47197739d7e8f0d130dde2bea0ccd3b52d4e2e4f91cc5c95647a249fce45c91eb55fd9cb3abeab9239facc48c5cceebe13eab4eeae2ae7ed72c2b9a96b785ca9ce7af8b0ae6ae1b25cd3444973613e86088130d636916253be4a0b6457d6e2e68260e9a2fea2590952d57d558b0aa242dd4f52d5726b2a2a69f6ce11b58d84b49b353162ab27e4296a57d232d54ab96b93d3b457d3f338fa5fd45672b04dad4a544855d3fb4a2499adb39609334fca0a7f794e522244baa1433eceb527e9ca95730d1b235e7a9a93927a2fcc17699e8919eb926a5ab668233cd916b7d5b4af96e699727699e6cd053504d96f6735cb395a1f3dab8cf4f4edb08d316e69cf53517361a585babf394d56113528ec4baaf232ee33b6c29a9f45d8bb9e9da71afea737)))
(br 147
(br 155
(k 8 14 0x2cf515245d9b2999db5f2d7552d74b24abaa6a14ea5aa94952c2eea276d7cb5d54cfb10bcace63595afd464a544366a305182ed167a8a96af99eda1da71949326db535ad67293572a35fba84db64afaece39a9535aeab9b2e61db77b6933b3ac23b53f266b98d982aea9ad46be35ceda49752daed0d9a8ac29cc1535ab92b23f6baae1438e724e44a8a1214d952db5da5d4c28d9326db511b361829a1193752ef670b9228bb3cd7c5d953999b271d864a252bb252a734e39b8e6a5ad512d6a9ca4afb64bab8eaa7d)
(br 170
(k 7 11 0x6bd1c162b9b9a975128e5458267b8c51d7db98a75f6d60a734e8e9f9f4a08ab9fe6ea71f2ce719ae8f871dccabafa9fd2ddf49296166b92faab38ee6324d91aeb91aea5a9c9451d6651ca3c2c5ae3ea8df5561565cd1ea61565cd1d51b096752ca8d054754dc72b)
(br 164
(k 7 13 0x2cc7195355da43e942599af610ab2e542599476bd7c55973670a5b485e9f48f284b335ec2b39171c655da4559c65cd5c99d9c4cd62a8d85eb75266a8a52305db6d2ae57e8e2d45acac58c950235c92b8cb6ac32b6193b77d3435d62a8afa216b13b5511ce5ddf5565d42459a5cc9458bd424562957186b8fa8bac551b08a52d6535d)
(br 149
(k 7 10 0x19b2be7d0a2d88fa8104f9674d29aaee147d40d845455db38a6d9d5727353be99b616d25855da5b8c9ca96a99c65ad47584a5b8c1da3bcd8fb532f95117ac4985b4a24a6abb3924ac9beaac7aa4aae8a8d9cd7284ae8970a085ba94a5ad342cca1b0c9427db35d338a52d45ad74224d9b097357ea2aec94fab9)
(k 8 13 0x13f2a2aececb6dac5cd6751eba59e9a5cea228f73abb8c5294d51c5dd44ce344b55d4fab90d14d6ce9f95d414a8cd4abaa3674fd47b99674e547316b94a444df6d62aea8d9e66ab2e6b39515b4aeaa37326b673e99738c7d2d21a2abb5de45a85baae822acb5a8dcc5b95767cdd4c539666b8ef35d020fa40dcca3a3eb332e4dac2d71af67a98a5da445d1e3e967611235d718b338c71967a9ec471ac23623e9c6539677359ea65f1626c8b3d051264df5562a3675742aeba1f6c2e30fa1f556a71c68f94b2aea2b317db0b5d7325)))))
(br 157
(br 155
(k 8 14 0x1775152d570cda8e1455d4b60a5434f1640d6f55ebe5bd4ba4a9452d576995752d8227ea2b5112a0ac25071259cd7a4941585495c8a557c81aa29b16a30d4a5993eef0b952adc52af2a48bf5cb4e7b752a2296abb052a2249f302d72e4c3ba8d346ca4d445c9926cdd54a504a8be423cf9a8ac3692a27cae4b7aa3492a3297a850983494a42254ad976db4326ea5bd4ba4949091ac4a1a49b264dd45245db252253aaf8516250af29489b6c9936da8979524d9a0c14395367796e181adaa7412076169c946c9893e553d383b9de81d6d53398f930d535a9515d4b093653c0d3f35)
(br 146
(k 7 11 0x4ac8b1ae5296a5e943753944d63e818a0dd61629d0b40ec28f17e479020faa72fc4b9ae53a3c2eeea459ca81afa7f531538fa8ee32b6a0ae652e8e9f8ada9cbf35c6c99f2b1b267c0cb0a82a4c2ebeb9)
(br 149
(k 6 12 0x15d0f5296da2946893e59ad6bb29181344b39eaba5749eabb75428afcf4b9abf5d5297d5844fcf55d5a8b7224b129deab90b729edeb38aeda68e316509677d5a6aee30812d56eb39395a6ae2e6bf53)
(br 164
(k 7 12 0x2da8d26635e369b246b70977197729d672cd7e1726bd355d8595da8905614728b95eafcd1699672db2954ce32e56f1f2c2718c9286fa5848dbd6ea3b6da24448972853d45c90a48a94b5ae91b584b938e9aef0e36095e57ea216e5eae6ea57d477a90b26cb74a8bf5bca5c6c5fadf534a4818a742ae54a4a4b912a52942608a55cea4b0aa65ca456b3d)
(k 8 12 0x17341471b16ba95e416ce11f6f16ee316ab9a0d74b797271afe1730b3bc57adcd3b396711f6f2cec3b8cb9b6d344d55d1676d9495d2d4f54d5735b2e2b595dbcada2dcd7b985f9eb6d948d729cb6ca453a3ede66d6f2245adcc7c97abf5c8b715dbde1dc75117e43869afd2e1a65fe9d4e1cd7b224a0ae7a711239ddcb55b85ecfab7dcc44afdae14e6c96b3553541b3d4ca895152ca8ac289bc8d759db235ca159d923646bb2459cd74997f610ef4d6ea26d5ea8dbd1e3e42d579449f264afcb9ab76fa997359cb73bd4755dc61af8b5f4e30b3c5afa7189471ab66ba3e51f0a57f62672b6b39ae5ce3f6f1c6b986bc595fb394747a3e6bafd72344b31666ba2cb3ab6d30a19a96ac12be533d)))))
(br 107
(k 8 14 0x4fccc55ae691e6d7b05bd1d631b0a3ac4a79b95694cac24e8e4deae51dde4ad334d947af8ab54d2946c52a531f28f33a8e2c2252257d638123e5ed1645ca89254df362d3255250dbdccd362f2b9c7ca9a8f55147c2adf3d2aab08c29ea9ee853319375a8cde361727ad548f1558fce447e92a3ca48ba373d28221a9bafccc27b757789eaab75306be4f55569881a37a12378b4cd75a8cdeb628f25525290b9afcf617770a8dbcbf4f44a502a8d241f4bfcf903352aa9c8a59ad6cb7ab7338f85d67aaad6caad4e2e0eda08a59ea932b1db2321656e1a17397604a595ccebe2a6bdcd539272554aaca6932b302295814a6d24aebf3327299c8eae525532a7ad2b6abaa7811a6abaa254535a9953a4a94ada92a9923a8a3c8294a9aca42fe3e1b4526565fb06526cd566f6d)
(br 102
(k 8 14 0x1564fd442ae3e7f0855c929508b548b3c9b9f2a4846cf67294a4ca49495b8b94a6a24ad37afac48b9577197e15f1748d6650539868bf2aee3a48a6e147d2fc42f16b396b5c70a3eade5fd5c679b35f959415454d2936b1ea82a7aa48af9ad4c2a37d5ce7aa4a735712a4d551b59695f65625557332d64794d9c8a5999739ad6e3e292b14a494d4427ece47a3e5092ac291b34d5152cf4364c9a8a822dc9ba4c150d15754f6eafcd66f6d)
(br 182
(k 8 14 0xba95f1717244aa659eb71b2beadc8c56d729cccc4e533ab96f4cc2eede5fd04b797f35a985dd045ccceb71f1825e9514e5295c95b545538f868abf412df5752d5154d4254cbaa6751478f92e5291517c9515ca53a71825c9f2a0aa294a2499a7ca5aaf39b3cdcc5a6eafa3e34c9bb395b4dc5466f672ce59d7cce2bf415470a2bf8b2531f2a694d9edf2b0a1162a8ae579a0a6a304c5abef95a66e54cc5cde521837914252ca6735507f46869528594a933728cf4cd2968855a248121572234cf1a667a94b911a3faf5220ba5897b3d3b5514cd8349)
(br 187
(k 7 13 0xb52e456d4b91a7e9bafc55ed6a5ab6c31499ea6e6193ec12b68d91b4cef69b1499b93f4dc304bdb788949cf6364f5494dc4395f5b91adcae9391538f99f3f506aa2fe7a4ce9227cada4cbf2c2a9ab775316baa93559bb4c54e6e54c5d66f5b8f8b8982779673f316bacde3656c60ab7a723f7b2b660a2472902b50b3a6e6e9f99d4491a664091748d335ca3646c25d6c8da6e6f5f)
(br 192
(k 7 11 0x634812aa8913d9c93d5055544b444a489618af4cd364a56e2aaaebe489afac44d53d3c8b59c93d44a440f34738eaa4a5664df3a57c9494f0e204891a6912d4855595f52d474fd392aaaeaa73d4a6e259c3b2fcae955d9bbc2156e59da797058aa6afaadecaad7eb6b9)
(br 197
(k 8 12 0x12b52c55657472ab39292aacdcbaabaaad04a3a6e958a0c5ca3c6d334aef69b133b38c35047d2c2aeaab8514e57936bf24e8e4f4a3ab6a9dd45d99f559b8a9cac9eccd37abb4c173555ccb7955abd24b7d2e569e8a9a24adae451d6f5ccae8256d53292b4aea224f92e6e24b14a4a5424fb0c8da929b9b8a0d9ca0d1cbad5e67512822ae564159355e6e4dd3950495cf4e648d1b579174dd1b0c1589da67cad375f)
(k 8 14 0x55cb5a3695d45411234af4241d5455cab9b76e3e4b150742506ea0ff5134e662575155d552574139e7ca0a8e28e87d5ed6a5850d1d579594719cbf1f5a64f52912b475056e27aaea84c19a855c6c5897230a9ea0d432b157c28fa5fccea2c316261a823bcbf9f883526962fd1fab9676c4aee14a8dbc7d95a1c5f9c6b3a4a46cb734e921c71baa8a8dad338f8ef2dcd395abc9b8abc5d37b98e32ab3f1555a95544cde3659ce31a737998d1252a12cc5399f551f6569b))))))))))))
(br 156
(br 78
(br 137
(br 90
(k 6 13 0x5d99e9e9b3750c64993e411de93a6a6d17eaf15d4f48a14295a689527eca2e4919a9a42ed265b8b367891106d13053e753023e8afac922b10da244b9aea1a2e66a991666893ea5)
(br 63
(k 6 10 0x61a942861a9a891a2e2eb72fc6199e4994a27c3d4d38d56582234a5688a563452d65222dccf50acc32a0a4152a576aa5295928dcab1)
(br 81
(k 6 10 0xe5434d1257352ba26dca4a61a688c9344a13666b9d18a7792b4d92b9a96548d314ac23710ef26d0e26cee2fd0d2cc9f5b92347dcf5b0f53165672a6b1924e3b96e95)
(k 8 15 0x5fab75d2544d4d2ada329926a4a935c8a62c93444d4d2ad92aa109fb3cc5b28c19485ba2f3f9e862ae4b1304bbb79595754f8f9593bd6f1ce5bd3d3f1771fad846bd57521b050efadd5486b171a4d44cbd44d7527a9a48fade94ab76d1764d96e9398b594c6d26d26e4b87798a53c385dd750d348ef136629f468afc4fdbeb62ed3d316323244dac52a56d0d5743a91956dcb6521a7793f052da2eebaf50bed7582add544f9667298d86b146e06f48d375d95ec92aac11de4da4ec30af64b14db5720a59505b89a2166b916e5999e750b33add50555468a96ba0ce4bacd2a2dc8bae449e3656e52a9acca59ab6439d6639d3e29ac52962e2950514a7aa0b712c862cf4f5368bf3645f8bf32d950513ef5296ba324cf20ab117658a7d2a1374d1d48fa34a5869513645fc7ccf2ee6a91))))
(br 152
(br 170
(k 6 9 0x3d50515e938c94db82950aa7a8fe939a61635b1633d4db443c99e62861aa6c92c6b64de3ee517d8f97754eb616e752967b5d)
(br 122
(k 6 10 0x1051a2a51c69b8b3b8cb3cdeae9f93338d37ac8bf566a76517e53c5bd65c65654f55aa75d12b558a58daa73d)
(br 130
(k 6 12 0x16554c5d9567b103b2a7b5714a57a9c30cda27cb215e5fc0cb34fd2a29abacce1a9127e368bf7293754d2ab1206a9a7e17f3386b0436a1a991654f6ae49cf62670d4894ea1)
(br 114
(k 7 11 0x52db4d128459eda2ada653a7e59eae38cc5cdeb235acd59cb9d66a7652d28c88a17e2c59a57ccd1f56cea55d53b28d12c54b5d2a69b8bf56492142cd2fcb9ac5593f95948c336ea5c575accdd4b9995313661cdd474d)
(k 8 14 0x999b2d11a33d1a1bb8654ac5f8746d345625f4e34f8e37cd742de670d0d95f5564ce3630c9f9b868df67a0b18fdf51bae8a6cce1a951675899b1f4935d54655c7c9a34d6683bc3b5d3e4d15f8a9be465f4240d3fbcd74c4dc67a4f4bf334ac914649762cd7e1d1b457d0f4dd36f90ef5c99a43d335749bd3536d13a853dacd12ec4fc99d9eb37d2e66697eb3a7a9fc6cd18a24f9db372be46d2b77a4e29cc15bd4d2b650a32c499afeba5757113669b469a266a3afe1a21e9b34c4aeba7cade7a0d35893ed11a33d3322ddc6559338dd76ea2064f8745993e710b726d664fdc4aebe44da4e69b46caa5171b294a0c464a569a324649724ca961ac5)))))
(br 157
(k 8 14 0x1368dca45babab6a522a31b49c71c8eaaf511a528f9396da344951daf529477ad434d465ab96ba294b53145a946e5a6830eea952eaa3173b692269b3461afe6a38d7d1de72a64c51ca4aabeab1f14d7052ab8a06729a23127b0b3579728d27c71b0e6b190bf5ad7b53ced2aed3d6c51d45c60cd2bd464896a5ef56c6c7caaadb51be8ed546a62ea7a8a759d87ced7476db44a9466697f35b789a9eb6d17e58d56532b)
(br 147
(k 8 15 0x3bc8fa56b10a195b346496e5893e950a195a6eb393747c8f9eb674a8a7bbe0a1571f18a50cac68cdd9a2d4a539468d55050ab4895e4da549b8a195b34ce3bc8ca56a30a195a3ecd181489ea66a54a39b2dab3957b98d1394baa0aef11baeaeaf5a79291631f146f5aa858a0a66d4d3f11666d6b4d8b58d95728cb54cd57679b85920b5d19295394a6b46321db572d49986930c875cc554fece951b26298630eea314c3c1a8c5aaaab13223e4629474db69eacd959f4254b1336571716d5563e2ad6d5566e534a6e44a6db445d6bb2d565759)
(br 102
(k 8 16 0x38cf92ead10bf2aee39ac7c56e3e8d91f99c342cf4d5755b8f8b9dad4b5762e0774f96e5197e732666c946af22e5fa6ebe23e949f5175bcbf27b652d667aa271a66e511a52932c5abcac3469a29b712544acad0d628d14ad0dba92b5a4a321ab8ace9593f3323e91d5dcb371054366e9e8c4aa2b5957bda2d1b26aab8fd8c86a3e254c59e8a5255753144c9a250b9657592469491b2ac8b8f89f9b83c871c0ab2511a49909b2df5a2d166752e2b9adb3531633a3656f521e3d63610673a2c254b39aaae3e535753141436d2a9473526aaebd6574f)
(br 122
(k 8 15 0x11a52b44599ca68d54779ca688d1b3a7f371726198268d3c688d14f559439593c8729a259c6cbb2ad7e56c8b2ecb938cab1563beb73751850982b717f354ac7ca5a9e8da3e59e6e7291b43e6b1929e5a43bd33558fa6f2915d244b95f87358d82728d37c93713eef21e51a35a2555379fc8c47c7f2349b689675d56d575ca47d4f9accc26b2938d33618d330e7a26ac33033d09b619a269d64f259c346ce28697b12aa508a19e8a726ecf6f16a62d4fa59f4698e53bc8b5b9574dd650e06b26d876f1a226da661d64619f546284cf3444fb052b2b)
(k 8 16 0x2325566f170959bc6c3e49f9bccc46562244b12e68cdd52a3bd73465469ec7c16eb3dbd7d9f8b1264711226c932891ce731325930462a866e3949eb16ae2cc2ec8b5ba555529452932c58f85dcdc9eccc7cad252933a6cae2e1caaacac286569b2fc4f9df3d949751b55967ab50b39593d9ba1aa514ab8a9a2961ac509b3bda286d5573592662fd3d2069fcde3656c869cb1b43c4fcce3226a729f28739cb78f85fd5c6793f370bfb3955316ae52d42870b35f94d5566eb710ee7958395358cccc436964197e55c6c55c7c55e96419ce10e53a0ce76796f1f5926288729ce755d7f2b5795d4346cb445b65647eeaa512b43b14a686d3467a3bebab512947e1a252ef6888dca6bb550f21338cdbc7d518ef5fcd5734f)))))))
(br 102
(br 88
(br 158
(k 6 9 0x16eafacc698d348a7c5996f689318b985574f92b6d1b29d42ceb2ba9b1369374fc5cd3f2b256b3c289f2ce92c51162b74959895e155d26f494f9532cb377c88d1c5a2a51138ba561e4479c5a2b5)
(k 8 17 0x16d49c0e2c52ccd1286db2b173b6a4f1f524339578b926accc4a9aaea8c4c8b8b31d6ca4a5ca46d4a5a8b9344a4ab36508d50966e5236a51a2b59596d0e23ad94a52a6e5988b75445baa27524ea8b94a52d6275d2ce18ab938eaeaf862ae4ab38e4e2669f2e69e2acb938eb29d8e52dc59b1468b4c3eab3271f3518f99f5d54b22e72a927c95495a8cc2a937335c2ac67c2875314b53ec9c395425c9a35918a38e4eafd3e6e29454cf21a36d3ab940eadb65316621174fd3e59e14546ca5ad74b9ad2ab9464dd533fb94d189d344fd3e2a69fa93372a73159c144797255867564939885be5c33ab3272a6a4d7e6e26cb7546271d))
(br 108
(k 7 12 0x50491bc84a9674fb6cd49a9515a8e3bad745999124f794a9a34d14f599535752a2a6b72cda3131665e5a257ea62ce0a18aafc5ca7cfd533469b371366285c95fa9d754db2cc45057238d292e6da1464b96a7d3226487f2ca545ca4e344b9a7a768d0c52ca625ca469a53ca8e2c5aadeb94a4a8b8c4d55ea8d4ebb2b08d2658a26eb75444f96668dd446d944ad29b8b154a26d5f3152a2556b3d)
(br 98
(k 8 12 0x9f1374f9a49509221a932d44356a9f348b327d1a22f492553526614c3419d3f4a93e491c63989f8689a5952a444590d22ce64ac5f9870d5191722c348e2955296a26e86a52b72d53e9922e116992461a5993526a7d13386a6a9127a4f4d698a644cd49536565251d9b92b117179ea353eb929a615499a8af15e778b8cf24c52a2c6790e49932529de1a0591b67b170b2a4929565134c67b2b12938e573522e1a4992965699c353e45c9ecac95cd44d54b0d4a9caa1)
(k 8 16 0x1293b9675b0a194cac868a52865247a2c45d2b6888323d16244a159aac5995613e992844c94a75113388ff6514a318a13fca66a2ac9a9ac244a55995e559d44dd667f4d857b0c57a645995ea504dacc8b269a24787552a52ab938579569928428e568b13252c342855652acc55e6a9fa8b8c648a51a64a91b4a536af15186a6e94adcb54c8a52a29e89aa7e52af1374fad44a4fe4a536b350895a6e5453526e36b32d5225c47b5049ac344dacc4ac754d9872ca94dc55b9aa7d72cf236558ab0ab46ef6b6a6455a34b55b90f244b515b3ac348f0d13aaae6a4ec773948b6990d13748942b3396a21665595e9b544264eab2aa335718b52cc9badd9e23ea7c6c2dda3370b5136f22d4eaa8c34256ce278958baae662acc909a852514694ad122e868b768a64559512349b59a865293))))
(br 90
(br 148
(k 7 11 0x564295134d57434d27acd5455512c113649dea9aaba566aa9915936c349d93b6993b1b53320d369a93793b4487a6a2e4f5a88619369962a4eb314b28cb19b8a8b5c50b0ca594658d3cf54ee56142c5126af20c5c9ea99898d316e6d5c55d3467a9f)
(br 92
(k 7 11 0xab264294cf8198c5593221ca32b33d8184ca2475869b42849719e79a586d5246b1e67a5184cb3ca589acc1d5566793552b448b8a79592b1da79ac8871634ee32779e6963644cb14bb5189a9ac8ca475b2329ab3cadaee264ac77c8d334649594f710ea4c9426d2335d2568bd243ab467a9f)
(br 85
(k 7 13 0x8f93cd127c369276893f591ea618a743d2c4c89927eaa9a31f448d1498895394f49d596c91d49d76951b238893b446d255124ca8c8f92b47eb230e9e565ae12267257171f55993937464b3a9234e7f1f8eac4295ae58c48933b124dea2646717b6f166938e85ec74c335eb21a259c6d3347e9f3d)
(br 155
(k 8 15 0x10d5553d22e2ae7330657590c195a334f0d92c5768da962ed1b618bd2cd1b52c5eaed225293d236a9c3ca993d364c34fccd371d09b3991e2dd0f284afd9d594a8a723e9647d7e1e452a24992854659c4ca3d1f2564fa867a48d1f126aaf522e2ccb1254bf8d8538952f4e686d64c1d3e5617cc0a3a2aa89526eac1df427e6653a8f67286d62376723ea117a4fadc4f96751adb5c9589fb3b0a535553e985554aaac6b213f4af36c28fb75136958a78dd9ca6aab594a87b26d2b25636a7e7934d4727071be89f3aace5084f9a36547e4e59e3247d3d5b975264b327c4cb96a313)
(k 8 15 0xb32269524e39627650714ccd4a7cf49d955a7a4e6b9f43f9da5d8b721d4e0fa4a9129eb448f97699a7aa1498ed4cd32f51f28193d4d4f55e8ed19f3529e89cf4899764d5176199e5ef44f54a8bf52c61cf5133d5669114f89903254bd344b39ec742c4637293d44d7a44da244d66a50a79d8a5c75198791f0e5b393f199993b91a2e48d191918ea333545e2617a44d2a4f51359a4452d4f9e94f89c744398649932f527a89a96368f1ea9ea264f4afaa29eac4aa8fa6bb64ed1597292a27a69564911f53ec59594f29eaabd52b15b629b25dc4c8998545eee3169eb1cf63629eaabd4a78bf5663a8bcf46c9771347d4c4aa965185ea44a52562dd2aa597e51b0e9e0d35463ec3ac8a8d3ca7a073f1771f0bfb394b2fca3a7cce3a12a5fab29123e47d124755962a65ae16f5b09156532c50a550932cf2ee270d)))))
(br 72
(br 174
(k 8 16 0x1867ac7d1348d171662cd33498b3768af2cd9e2fd3d44d762553d2fd4e17b31594b2a54b2a949ec15631b20a7a8f56b49a24e954145ebd6d6232954143f942f5479175d8d32354a56495bd495d3ede27b634c4afd3e365644acc6faab1ea9ea261f4b3286561d4afa54a53d6635308fc9d312a313588c3769132a2b16c8ef27cb31b29fa56599b43ba7a9597ebd2625651336d94ea28cbf177139a84f99e750ea991dabd7aae45fa4eb1a26564b3ab32744c53e6246d2b57a263f94f4ad13939368cdd4ea07d93a7a55e26bd30459d5751d7abf7a94f4ecb6ab32717a58c4c4f476a7a495ebd52a28ebd2ce0a1fc51962899134aeb28bc9d4ae320a4a88d34d4b0d)
(br 54
(k 8 15 0x4745891a5e93d76b1476a3a752ca9e93d5e949614a4d953d77c14508d753853c6d1e558c5a9cd44da32768c18e8ea1863996f54d1e5263653dc73d62891cf414ea6559c64dcc519263498288f18b532ae6b7d30a8e9da3b51d3a83a9dac12269eaf5ea30c93a3246af44ca7c7195647ace0a0ea4697a290bdb7984acb0ab2ec44657a4f88f59c1411ed75667a466caed628752a626d1947b166b99089946bd324466268d17d2f48dd88acaf5dab19e8b2b0a5ecf45ec74ea2649f27a76912bd2929fb3dea36444ca3a09327509f4391989946c59aae49a846cf5356b8f92553541592264e33b48923a4aa0ab16193d2544cbd459c15356089ea269baa68da3482913525859eac58a65182508ea4aa6a186a0a8ca71264fbb45993e76a6a6910e49889d6ce34cd3e7514689a358b0d)
(br 198
(k 8 15 0x263991538ea7ab91622a73169458ab3855d69a6148c92489ae63a0e449226b90a1bbaea752268d9eb1489ada8e91d9e89edd45ce7b85cca94a587323e7e3b4e3a993d4ad3f54c924ad5333ced22572f5262509415a5594f49246531bec142249eb6aa17a93d263b12629952be424eb160c326625cdd42fcb12f6cea5c74b689f2ccbd8ecf58a17562cc5274ed1d4f54a38ccf0c29ee64598cacca94c10cf5eae5eb490b9ac859afc4397e4ce3b4b2628ea8c27cea5d57b130aa24c997145e9264ce15753a8bd1a49926d658a2673156513828a3474d744c4595e9fd646b8e347cbb89d455f2563193e45b4d4b0d)
(br 210
(br 186
(k 7 14 0x4fd174ac9f97358d2352dde4f4ed8ba3c9f9de8b8a7959ccc2ae2a492a65149958ed8b8b32545e8a4ed266fa4ac76da5333666eab2e24a91f5e9f217b4da496527cf54f4ed95889a4f4d3b62ee311d9ba568993744c9ecac9ec770a4ad7eaca2f531ea3d6e23d6922934d4f476912f51da755e99954e6ab911fa79ae9891f899795466a8284fb14893b52b0d)
(br 30
(k 7 14 0x8bdccd8c8d0344c589664f9421dab330444ac5176b12a9b18a7a91e2fccb4b4ac4ce7a2a27f51d33589b5195b276d4c4aa0a7a8b13b6a620ac32fcd33066eab12a2ccbda994d27aef17e60ace925954d4f6565362e3d5f2e31592caed4f58a614bf7aae412a6a8292b0d)
(br 42
(k 7 16 0x17a4aa92c51df053d48289f2848bdddab43ca7629ea117629a74b52a3c3bc9f629826518a7a8ca4753144c62a9b1747d4c47469cf54a27e0a7a93347d539aaac3d5055e88fcf52a2f6a623a7aaf6921535e9164fd344fcf6562956d12a52d362e7cb8c22eb1a685894689af5499e9ea227799aae444d7a649425393e28ca727c122f47921c38e56a31c713528932eca79a8c327ca54d52a2633344e0b0d)
(k 8 15 0x45c7aa0b493e44f942167493bcf945d176b1ea478cb4b16677a2e3167ebb1139e9da7acac629ea329514fc8b34ce62eced5453f2628ea2e8b34d1f5310593a3a415ae256a5414f5c585fa95053d66e3bcf5475174aea6ab25655b5639a96316c6233633c8a4d95792931f29b4715993a268bd8c4ae326290f55e4fab4592b17b53524f9a88c560b8ca4846c7446cf58a0cb712dabd525ea2f24c9d5539aae444d7a34992324ca28d13468a72ee6a27e69afc8723e95a8d1352a0a27ca54d52b0d))))
(br 186
(br 134
(k 6 10 0x3b4e344d174acac92b1f0ab2ed7b8f88fdee56a320a2852a2563e2ee2651e2e56d1f38ced95e7ca3861b14d38f91f45ddb6920a5f89351855afd0523aa35e9f24f8bd2ac62a7d2b33)
(br 92
(k 6 9 0x6144f51ac2b1423459629eb7125654d3fa6a7a3b53d27ea9c74ea3b4cf225eabd03ed358a265eb4918a6c9165e9661472b44d3f35)
(br 85
(k 6 11 0x9a93c2cbe445e927ca6a8b1865facc9a932589429f232529422c57e4f535649355da5452a0a9a93d47ca311f46dde93a6a46e7c71ccf324d6fabd)
(k 8 16 0x1172f4f915e5093653a5445d2a7ced4498fe4655fbb9ea5cd2328f5fcf91d30e1e3e6679923298a7a49e937d1315e8956284f57ac5414955894e2f79927b7d59862a55134153d5095c47d2b44d4a2ed424ad175892b539cc6295e53895588c326aa4b1566650f57c935163495e8bb77867dcca4af4ad97667cfd668b8f9186ef226ccafabd27d17b7a3c1cd7a4a8a327c8fa86e2c28a317ac2da67e2fc9b30d1335c89cf4ed8b87adc48c942952f6560c598a4f4d1af053d6933709f4a8954157d2ce93a8f995e91f53d3d7c835b464fe5c5f5f4f53b53d958c344d274f4ed8b8594a5938bd2cc9f166dc8b3cc9857962d34f517b05a4b8c3bdea45d1d9b8d922ebb38e26614f59591b4cd2b23a99a56beafd8545e7a49d2b45e9353))))
(k 8 14 0x10d1f4c2af4629d48c98a6c70a0ee43b163a86a541d4610b4499e91d3b4fe69a94b2895d2d13b6a7a2f4755cbd48ca665654991895526ca5267b051ae8f94a44d66508bf2271b47aa6558c2b149386cd411f19589b29ea3a2933743d1d4354a2558352cd88a9ec5b9be889a9ebd1d70b3d095525de8197b1d2628eafa7248e9070b0d6285e9de86a93852937d1ae89a633d8288f28c47a7cab11d5593d519244fb04b696725e7ada892a12da27e7ab97a8932b6bb29ccf09b558a547972d99a90d23a952b25f5858684aed42576b7d363858e96d56571524528ead8e167ac521a54762a090d2ae3be9f194c549be89f3be7b052da6093d5093d5cbd452889db4ea33d1f44ea26ccd77a55))))))
(br 108
(br 174
(k 7 12 0xb111a3eae428c875788728d722e6264c458a57591624cc4eca7522644eda2c66215eb11033ea8c51937135cd54acc1444d325ccd43eab24c559a985990493955b69f42bce3597194f49d592a73155a5418c7f235464a8e358858b8d5398834adc8d9e88b4fcaf25471ac6562deb938c68ca626a5)
(br 186
(k 8 17 0xbd2bd1326cc54144acd45b936539264fd175d8a529c9b3f99b1f49345d5e3e4899ae95112bd23e89a328fb7852af4619ae89a544a94b719b97127af914b3514b2b45dc629c9b18698a55564f49ed8ea62d0a52c70a1d44c6aa9ea95f230c30cd7a7a76ac8ab4de634d26e6b92653cd7cbd5498a273d4a847d62750b752cc53b44da3b504a9336d23e34626a59a858b44c322651962bd8e8995946195e89a62952e27c92a5ea967a65232689121d63a226bd5c495344fa2aa9b9569598931acdf411b3d6282cac5131467d224c5aa86d344bd3a895dc446b44bd5294b44c89a966ab9)
(br 198
(k 7 11 0x474a69d4b897a2f48d2667a5c4bda6b149b8d1899da2f4d1a696d544afa3657aa3a53167aa52a64f5139fc1477a7e81a0a5647d2637d2265887151ae57a1f5591b14ed5995a4eb925729c28b11d40376aa57c93114b3b49da355)
(br 210
(k 8 17 0x44d4b0992ad862ce2654d5551dae5c895b0cabc4cd711346912b9d5a2c60d6551d29228b9be91335d2621d463155f5d94708a38efa49a2d2f8710e3095f314e64755f31477a6289a65162ad291de8730cd72e48b519334bd8c2ad0e6b89f25c895cb04555355c88d11aa325d4b510a89fc97262af5299126b794c4d14c895a7cf93451255433a364d4c557a942bcc116d6447eab314a8f4344ea828f91f2689d42c63a9a8f99e9954a1f295abc9b0caa729a82aaae31465d9833712bc2a2e556b35311630cbb57aad2a29a9aa549ba5689a94898a22e70a49d55054684ac0c9eae25652b2b3e4aab4512550bd12b7d5658a194c51f232c74edb2a0a9a84a4ab6d0af16d644c8d158cc48991258ae6aa6d)
(k 8 16 0x26ea5594ed0c5529592952b3d27eb2a7b050755c8b230ccf3052a2b22d2e57a689f35512a52cd459cd4b033d4a84f9133d6294b14b134f4116b9468ea24ce2b1087b3a261f4715888d9ee1444d4b7791b156af3065623cab9fa0695276af906d12969ebe6aa27652c0c89cfe0a44d0514b89a966a2dd512551d04aa967ac51621464994abd25677a56265e5819e8c512a7cabeb3552322aaa589cd481a7e9ac177a552faac8b93b430d3258c74989da950b3899d6ca26c9f09b29d728d16653a558a2273f1859bd4e0a3456d2268f9f55918a3463e9ecc49f89b35d164ad533f92e16f95db47d5655e2d0d14a895224822c6620ed6fb68b1ac8953e924a9a5668ca423562628b13aae6aa52d1341438d532ac822a89f324d2952666a6d)))))
(br 96
(br 135
(k 7 11 0x4aa9c4d54ea12cd1d23a98a7632a6cc31324991d3e90e2649724ea1618954f4b156536e30a9a849f7a89925c9f284b36184ab8c654dcdc2cc9f61ca44f8f5315559e8a4b14f555535a58a9bd468b0b55ac97eb9)
(br 153
(k 7 12 0xe51ca2ae0626da2bf1ea4ed726185ca9c4bb8cf22bcf55fd2c15e75b289b2f44da7dea27d8b3d15e61931395032cea7a6e9f4dc144c5363962e8197a26d3eb1131afa4e53976628d70bb5886d5394235d3e73136659b8579ae8ea9c31976b18d858abc50b0c62a6dc65e46ba3a893161a95)
(br 63
(k 8 17 0x1813d58b1424f95d5f47486b142849f2b8d7af98a4d63bbd09f89a0a44d314756249d174aeb2e51ae4d52b54dea1866956531474f57289f2846bd7c50b151d2ae948bae21ce5624e8b9cea649d31136c3475561369522489a85c64ad1386dd4598d739d4e44cd7508359cc654f850cdc6f4d882bd51d30c9b559b430d5649d1330dc65b6525b53186d745998a7698124f6d27b314756218a76c6ea62dc8facca1868972cc9b1764d966a17191f30c50cc527475565b4891c7592b2c349e537b16d4c5596b9861424f9375521ac589a3a1c69936a32a249babedaa85eb8d1866ba4e135c0c4cd20a11693534c4eda28e952866226e949ccab186e3ac8891c69505aa17a91f49e3b6925647d172b32748d5630c4b93665256689de730bf7a9864daae6e18b13868c55552735c3eb0e521564cbd49b30dc757)
(br 54
(k 8 16 0x2c4ed1424d966c51625989aabcb3498af2cca5b0d3228f2745d364f542e30e62631771d4c508ed2ed3eb908d4389b58a0aab0bb449da254a162c34c0844d54aad9d3d52d724f6da0c3c2afb555b6b3292caa3a6a68aba20ac53b4768e75308ea56ce899134ae96e323b3720aab168edbe8cdadef55b4ca22489a62c53b61a2ab591a2acdb653690aeac6623bc8d2b289a6eaa3b45cd55653a93d21d130f22649f43a26ef147a5c6489a6dea3d5315660a1368909b5ca347d2858b8d1055bd5320aa9adf99162655f5561655892b6744c91a274b2573d718a5d94accf462db44f4e6559c79927a769c77d2da659b8c518b5918a317028ccf49da6e91a2f4b44d720d14d5735526b6d948c52550508d62c4c8ed2e1b57)
(k 8 15 0xc0ada98a3ab10955b96650b14aebb4629da39d4c76a3e5dae4768952858a5dc345f9764c51d5888b2ce3eab13b6355db78a8ab33b8f85fa568fadc8d8b195a1e9e48e8e8bb8c8face2bcb930e9e2e51330eb247d2b9dca444c468eb813493b44cd72764a537899049d9ae5762669b6862a649518aa19884a97a3ab8ced2edea0c59b9cc4db8cabac886c7e3b6909326dc68691d558f51323e9623d0ea468fa58d74e612c59a56ad9ac7b1621ddda71a6d3b3c92b10c89a4763246bb578719db2b45c958f71f44d2e1c6c33d4d72b2b90b9629da4d5193149b719621727aa246986a9918aa12627aa574a3d1855250d62a0a38deb8d09b3b97a2574f194e74d53e6890d1624db8d2a5511330c91abc9b7191d8689b9b955155579874f4ed5994b949489eabd495d9622648d7691722e91add1926d3571d74b757)))))
(br 60
(br 80
(k 8 15 0x1370bb2c6265793343d86e326b292270d07d588c32e97a44caf3a8c32f60a72893d953d4ad649e9ca3a92a29c8daeea644c5da6caf30dc60f669a6cd79ba1b3114d4d4c24d4ea54ea29e9535a5792a75122469cf45a2487c875a98f6bd2529313f9ba529f5d8a31de699369aaed86112c32ed5e30c1fd7a61b8d2959bd42ecfe9985dcf4b1224924dce64ac8b8463da56c327a1d53dcc892bd7188ba6a9f2ce5244e1aa506f27cba17b3d0dc5b27b0f4cd4a34cea27cbd7a94b28c51c4e6ab9)
(br 92
(k 8 15 0x1032cc6190e5ba5c59a6c59a9c5398668a7c1362f45276e34da2f4bb34c9b27e1e27e66324bf34d4613e59d74649b455d335393ed1b29d44f8a727c9b1364fdecda1ecd32563d9a64b60c3b6574f5189726c89e0c4f9364195f4fab9311a281d3e1e27c5d95ebd9b44f9370f1662cd364fd5c38d7a5f9a6a33ad5413651cad16688971de9391aa75e88d30d662f4d125699b0d3ef51a65251740d0d27c5daccbd0dc5b9766996eae25cb340d178784fa5e6621a892c4752ed46a5226a58972bcada8dc62674b2fc2fcea94a8d4e2fd1328d7735)
(br 88
(k 8 13 0x1671b38c5fd4c8193e599a31d0d18e90e38d5e08768c75590e354ebb31b29d42f4e2349813e8bd38d5398c141fd91348a9d345f986898da2fceb651c6a9d766211f1f2f651b8d338e92b44c9b965a9cc6b2e50e5bc89f3e4e5449852f4e2688e34a438b0a7c9a381414fa1b47f43ce51d45ba4e4db8c76ab7531af37988e34a4579d4e5acd5495a262cc9f2064f9ca739b95540d1722c3fa66e509232ace3622e9b0fa8bc9dc64acaf4ce52a5)
(k 8 15 0x25ca727ca6aba728e3aa9f47aa34449759ea544cd1f8d8a79b8895453d2969eb0c4ae6abf718752261aa507b30c9f71a36a9a6e13432d442aaf5a993eed3e8ae9539ebd43e85a4ad547194f05988ed544a99873dac871de53d5463a11fbc8cfa48cf6966238c6c398cb370ed4f57a2dd514d57e49d511853d61b8c459ca59ca4ae9cb0d52a64469324a838eaa89254aa29c953489b29c4a6ae99abc4c9365395f813e826cea9ea545195e53a66620d73f91b5f27689cd42f512a4d44718bb9ba532752b244f8bd4487aa26bd4683aadc3e936b314ebf4c827d765fbd438d462dd3eb29f45fa3613ebb71a6d2ad1))))
(br 80
(k 7 12 0x3151f055cad23518b74392af51a621ca37a871b155e4ad3321d0528d37311593f95e1fd4a22d571fd0e828529fd574cd2b2714614a4dda5338d91ba9cec579164b8bb19eaf25cda2ec4dd764b93ebd2c4b33f8bb316d227caf43537ab9314ac734348f4dd4713)
(br 88
(k 8 15 0x98c7455e6e0ee6d16d57459373f8468b6224daaba2c8fa567f4c83faae99cdd2b4c5564ad314b929077d66568923d46c31272671d9b9274ee562fc8b9372aeb25f9d455a56629b13328cbb22c8f4a63e575272533b18a4a6ab599595d2b27522eacd4cab98abc94aa626d2e4a57645898d55593686291a4dabcbb0b395a2ed224e4dabcc0ab32913737ab91b11e9925c872363291e9b19e5d93e733f9371de47559a8843b144f87262acd6c9b9fd4713099c9dc6a985b23e7f4ce362ecb49fc27d773355ca39b8a30a38fa56af4ce52a5)
(k 8 13 0xd226ca73e90d4deda8d1464c53b4da4e89a549d9333092744eca2769b4d499c9cea1c6a249e52a506112e0c29b5d9d43e8922dce230d952a1c4611164b9d464d9441a672952b445195e539566143f9474d15e55d54aa2acd2157574cc86aab813e89b28ca72aeda44d3743493ca54a49cbd092a57c8bf2eda2890e63e9364389b5996d15e7d648af07f89a0a67a3e4143fa8e52c319e8f94eb72cd4a475534dc610a371a6ea9d4489a0a895e827cb6aba2c539fc3eab29d937604634fe3a1873789a8d8a99))))))))))
(br 159
(br 168
(br 108
(k 8 13 0x156872aab124ea324ea7a52b794d2df5dc28bad76c2236b10cfa7a4f4baacacb396753eeaac967564b7dd6f22cca7cd54d29f5dc28b141567aac7cb2971aa9752d49d3066aae91f48c4ea36b0cad1608b4c94a49c6c296aaaea6ab91ae93a3d7a5953513b7d2564aebea5c6d5324e95a476159c4c93ab2a78bdb08ed5c4f9b2862c9cc2d669a52c5ec4d4f9a895acc52af4d749c52923ba8a34158b4faacdc1576f54e3a22cbd5bc5ed84d48bd2ceef538993758455d4e4e57443d9cc185eae4ab1faeeaedbcbaa6662cdd6130729a7c9455b621572bb79266c4bedbc930b38ddddae5dd532c495a2c4df0ab7926bd0ce4df0a49ace265f45edbc45a748f17b1b16642973554ce554b338aac6b98b37a7862df4c2a0a62d7eb33d)
(br 90
(br 124
(k 6 11 0x10d5547aa4e9d8cda794f4deb229eb160ccd1694ce9f5929e747791e42d078729e9b937aadc447e4ea7aacaca775b)
(br 89
(k 6 10 0xab19e52c4ca3334c2ab33d12224d42609e49d9ae44d275644a3b4d7bb8c53b53d608cfaea6449d8b491424c98329)
(k 8 14 0x5dd32489831d050da532305122ba60b0d731319a2ad7250542489834f1126755da78ada2462d3eea4ad234a70b590b13c8ab5c9121131f48caec9d321827913652ae4c3ae26b9828930e316e2768b16b89160a64c65a5590a13cd2455ae45890d3d5255098289093629da85a6502ef0ab58927477123d51db490d24f37ac94b226924748ea9e89da5492269ba1b594c89994b94b3a4eab88fa796744c4ba4e8395855a3e6e0e293bb5ae2ed0b4d9712675b11eed304d73c849e6e7913619f2b93a16b9a4893a0cd726c91cf42bb5995a470d05ba0c9b35e5693a47131ae4dcdd320f541cac9ba6cacb5e529f1534dd624dd42608b152ed23047121aa1ac96752d3d1824dd6279a4885b0489a844b92649d56b1448a521a8daa71d26e86d6532bd)))
(br 153
(k 7 13 0x2e48f17263204225ea59e3a4de9e2c5aebd162aca7af923aa7c346b937ddaa682a7c9b87d564937c82fecf1d2174f869370b758cad3ecd15b7aa76435612ac7acde9e4deb2e523e3167a3949f7aa762ad051576948c62cde9e9d0aea0a2759b4f869377289e9632b4f93d2c57ac1)
(br 171
(k 7 14 0x1625f848947756694f3d6ce9e89d1927d26e7696285e14bf898b4abf0d0d7d599f37accacd9ab66b9ca2459a1674f609592f37d4e8aaae70d15b4e99b7d5c8b5d647c8c15e9674f55a6e182bb42caba9c7cac916b59764353a53d4947c9d977135c94f558b133cab2ee6e336c323051b369e6bac2a49eb29)
(br 180
(k 8 16 0x4d49297431a16a521675236b0aa686a6ec523e20b6f1db0a4991f42d7eac9534353729eacaac4ba511f4ac5dbd5138d959314a18698556ea6565133d66e49d2bb0dd44163e4095944d1d868f5a49f38d19e5d9055e942264895258a41592850a5a785356ca5899ea434ab54e3a26f2b4a6b2e524e9da2617f2b519ea2570d3d6b224a57d3d3b3d4c3ace9bc4ccdab32748a74a791f8998593889525ea6a486a25555263a616b2c112623cb3588599658a6790d85858d64476569392b8fa645e5498fbe495b2450ca546cd)
(br 189
(k 8 13 0x3bc9f2f49dab28e9eb8d1063d69244d8a8ea149195686aa7751a686956b0aa6e510d276acd353d3d6562e4893247aa9f2b929875dd6739e3a4ec8b2ecab1ae2ed7e739a655d0439e1b872ee4b9ce6bdf49da9f738f97751ce7236d791a444499244e3a3150b33e5639cd79196f54d0d56cd72ae3e257132574f256f52573b4e94f2c2a992b13e1d7129eacd6cab7290b44c52d7343ae250a7b2b2e69ec8d9aa3)
(br 81
(k 8 13 0x10b25cd70aaae90a39ede3d53dbeae493a3aab2269e95b8fd4c6492b56d8a2cd9e314ef2cd768fcdc8f9768592bac95989a3b0d18a4ad864acaf25295ae69e26e91504ac9932b898accadea9da749592b6192bac9ea2c63a9d92b89b9495a4a8f949be91fa99274755649ec21eabd524f99b91f48c2ed13134761a1f495a7b5917244993133d495ced3a474f544dca2449bac48fa3a93a6447562596165258ab9324a4ca59b8d)
(k 8 18 0x8da3e21d6739d5e5753d49572126b147daf4f18524aae9f562829373bd2ba5c9c1372513e769020949d4697a58b14855c90d2f4e5624b94492713b9910ab94c8bd395931309f2f5725e4892e5f2a4bd44e97235e36a9cec8daa642d3b6548fddd0e33d1f4ba4e23ebf73c742f58a4ddcabc862cac4ad8b1f18b238690517ac59ed6457abe17495a3a56cbb929ea9f408c5214f55e84f97b1356492c761a1de812f50d1025ea1ab914b593c93747d3d2b28ec3532625592268fa0a9e9ea8eaf45c91facc351226ee527abd64872e74f54f50d7c8a5976ce9566bc9d3b1728da1b1d1aead99e5dbd6938d))))))))
(br 96
(br 174
(k 8 14 0x98d949da26ace14f5193550d38f9da2fe1646d532e67a23ed3176ef42f1a910da488d358926a38b2d054d525358586d28eaf57c5fa97495d8aca9f1f4ed27769311df4f4344e9632b94da43b49aaed724c61a4d531a99695f5234d4e54165357156499497691349e16505495892b4d469c8e7a4f652b5159b4a0a56563a0858caebe4ad3d2faa0a0b9757da62b2a7cacbf8593d9accc98ade44d31206a62cc9b5594b44c5acf5724f652d9)
(br 180
(k 8 16 0x14d2ab831262576f24d0e535636741445d6695d2c98a3abf1b276ab7131364f97e29f3321669c7d261228ec7d334491d4c53376859a4c536569f226a12f250899adca198a6a991228ea9a892368fa674962864cc51d5dc34324d998a562fd178dade44c5f9924ccc4cd86a748f9277791d556562565fcc45f99b4f17e44c761aab0bfa68bf9a89aafc5fde6625d54d4d42ed7f3117713b98bf505594d6b62de5fd348ed669e1a7313d45dc76ab5329aaa8d75f933668bb4ac9aaab5b256b133495afeea2ad2b26b5bb38bb4ae26594959565dc7555536b2314d956e973721a9b90d29779c092759d4b989356744e9a250c3462aae99de59a30b05536b329)
(br 108
(k 8 14 0x4149514b9eaaac52625ccd49a8b9136abaa935173553167a5342e6cf552fa2f52baacf7aa550ae5993615e6e949554089b5c90555a145f55644d3da9a6e94ad4aa937a69134c67a53e6a9d29a414c52567a4753518a316e2accf46b9de959a92e4d19bd94da564c2cf54d26e95d950542895d35351597798aafa6b3d5a94d2633d263354ee6498ade475315591330b3d2637d2564ae7a89dbd7218a85a6a3cac71fa98b9283891314dd7cc53bc98cd66f750c296a62d663a4c6caa68b5314bd3467a47d2b4c6ab8d)
(br 114
(k 6 10 0x26f492a759157bc992a4c7c55d7662d6c86aa747282a4a9a9ac2ca4937ac862cdd53baccc5a959ab9655654dc68b5262bcd5f0329)
(br 186
(k 8 14 0x17d2ac8ea630d26a8ed4c4e8ab27a9dbe94986935a99b4be91d55aa68689928298ae498a767ad24a4a628ed64c936e349aa62959353163ead94d505da54d0d8597911db8b0ab95267a2ec9d1765593d4edf48fd4d0dbd858cf498a047ad24bd4371a9109adcd5f293235f572525314d61a4ad5b9b85da171f476a7571569aa82c494f4ec9bc9d23bc881434d1554628da68d05351671b6e268a6b3d5c89bd351dac91f2ad0d18a8fcde92b520aa08bb4ad5b25682a46a0ded6e2b264973314ac8d0d72fe6295adebe5e495a62add6549699494f5316295953cbf85a6b33)
(k 8 14 0x4a50b2c4c5086d258a85a4449962265595258a85d5cb288fd660a7a94962ccc9589341a3a62862e0cbd18b2b18a55d28c54289aa6498a6a4acd39eae42f52b9eb249ea3b592e2acca4da4d53d2b26d26a5667ba529a9ea149ea6a9d23a52d7348e7a4ae9a32462ae66b7b4890d20c99474c513d5c89bcf6b264a526d1025ea1a91c69591793158944955595734118a52d725f537acd3448d722272b4e94f558c59bcf44ccd44fa1b295a89eafab91354c572554bf59d1264c345ce3f5327aadcdca6a7a9aca6ae2d50517a95dec95d7c5aa0a41541bd931afa6caca7a2d43ad342cb292a82a34bc89ecaeb294b14a7cd66781))))))
(br 108
(br 174
(k 7 13 0x48e4aa0e249ea635f02953e68caecb270b5a0a9aef337352aa26cb2dccd153e622464a47d251a2595715669f31558ef1a249e9f310ab5babe93937255cdf44af124cd1345e6a9392b8583b24d8577d844ed4f92868ced592174f8f9358994f566576f16a5dd631df3b928c8b354b566625667a49492a7a5be6ab5596263373542cef49e9f5313526e4a6655798a7a2778930f0b9594f296acc8ddf29)
(br 180
(k 8 13 0x14fa6c7c56e6aaac4caacac9aacaaacc48ea624949acc53a47d251373155df445e4a53d555663e4d62695dbc2ad2745d33928cd59d25556621a3252f65acd555899335355595d845d95b5b9ce56daeab86696a56e27355544795725c292544ede4962e4c6b35318530b592ca62cc63a60d6728ccd52e4a59cadb34b7a8d131a34b9a91d49d4f5669a31495a6c95b0cadb5eab371314de6a45c9dcae4a205353469b29)
(br 198
(br 148
(k 4 5 0x13782d94bd9df3d1a34d)
(br 70
(k 5 8 0x179614c55950515fc294a614bd62a0b3d0d79e8898f862c9d3b95d3444e7a2e68355)
(br 187
(k 6 10 0x4953d27b1b216819dac393d8d9554953d5cdf48fdbca6ab298a7a50583aad4c2f72e33a81ae397628b2c749930ec59396f24ca5d65de46cce9dab8aeebf37)
(k 8 14 0x8eab33d25741137a5ab65be579715e6bac69d84fcad375f102b897a4ac9bd6f2e362cbcacadcf6bec51255a89d2ae46585595046483a62d3512615713e4d1b2bbcac9855868247d2ba6a62346ab2729a27eab0b2b2506ca6657d54cbeaa7412ce3eb0a49d864a5060a2b2b72b2ef2e2c297ac557e7a4ac9dadc9b42cc2ae25eb169a2274160c9bcad57aa93d2b259e3ab1e5c95ab65053dc4b145593f2727a5c6575f1629e8fa4f5264f565556b2ef29aaac2c7fab23e5992bcb97b4d895a6ebe6dda72b38751caad9d57779552a6b0aaa77e1c95aae4e53452a6355859654c477cf555e093d13ba6dd5651624c53b25414346b3551c84eac32524a82cf498d54e21364e9b48127aa6dc49eaf58b91))))
(br 186
(br 154
(k 7 13 0x11b2e537276269dad454f0ea0a969bd3c899134e99b5bd725591b45e6f6522e9ea6245e6e9f0c0de4d1586268e93727e624dc276269891d9bd949f1ff1454d1d4ef0a9e8a56893d34462ef4ba2bf1b54ef624d9916e6bdbd534de9e4f5314dd3e5926e5ecc2d3e3e6cd3b4751f45e268d)
(k 8 18 0xc8aee47efab95845653d8fd4c53e7a98c6c30cb35dca524e362cd3a2574b46d5b5c92b2cd561674f27b13237779be5c8b95346d7758d3b599412bd3b959139b895ae4ab256adcddaf5f11daa8abc74a9a6f130bdc0962b3d3e7a47d372ab2ba0e24aa89f9e92ba693dbd8852942967b5520b41c489dcac9ec4ebe8d11b2ada24ad664fb1211b2bbd9374953115b255671311b6c48de5f2244d3b46caebe9b141aa8d12f69a898aadbd61958ab556630b14f2d562439374ad46988b5acaca16a53ccfb1226a7dbc91a4cb1aeea7e167a26ebd60d574ac6ba26a7cf4c0ab22d4855cd04c891b586f6a7cc6aa5bd37322bbd848fa07539293708d44b231f26f234ae9aef1991025ed044097b61929591025ec94a3cc6aa2448d324819644e9832451e952a65bd729bdc42e51a2e54b8513e4cea6bd9e9374ae9ac5))
(br 204
(br 166
(k 6 10 0x3bc77c9457e3a0d16693b6593ab33727a68c7c9aa4a9e923505de9bd3c8d9715c95657d61938b5ae38359e9e654b0e14b0b16b32b)
(k 8 15 0x1466696a5f466e158b4126e5f58a256853170b592ce357855de6ea0a53651590b9275662ccd742d94c4a94b55b8275724a94a2e50b652ee346cadaad4b9afabcab38577979585592b6abab37d29677b13950d2ad9ae626e24ad2b652e655d5bbeaf24deb3856285ca94579aeb199189aef65322bbad44cef6ad95995e1495ab6a5976c5afcf422765a08d75667b052b659ef253d6318b5b2b77d30a4dde68213e5a93a4d96353d8a27c9d939de6d2cef9127b3b46ca5dd7b65c9b117b2af327314b2aa6efb0c943148eaccd7b28b0c4d6a4dcd74f9133354ba786d166cd2746693b6516189ad49ba7c6b8b0c4d6a4f8ff566154f2746693abccf4cbae644ccda7dc4b24752723b3d47d4f469715965335))
(k 8 15 0x5553d534ada66b295b9edf49ed8489a66a5ab73729ead9854d6cab394fb8ca4a68ef4d67a49d1368893cdd365554db98599a28f2b249aae9e34449e6e89a6d732a69bd3ca7a268b926accf49f830c2a06c2476625ec9f26646d3d712c24d88da7d966aac91f18b37a689b94fb9913a5cd464bbcb995b9b917a5b167a9126e476623bcc59e871315314d43ca0a89963555c42448d2666a62cf55936892d547798b3d27b4d5650a54cab4dd6abd15b8fa6259626306adacb4f19ad1be8a79a31fb787794f8da6c77b568daac82dac82ab2bb56e6e23e99e6d6f6148fa629bc754d4146162682ab355a9d049e931b0885c7d13a988fa476b56e6e3be535729a1e44aa149e91236abc9d53eaa3363e8812af0b252b34d4f6c22832515692a83552b33db79252b6316df552674d1de62cf66e536532b))))))
(br 90
(br 174
(k 8 15 0x85a771f43493d3c44d227a99a294913374b692de1db2b86d6493a1a49e9ef90ed93ae46797633c93a3ebbbc8bbb283be9f1b584ab588a12c4b976d24999266794b44cbf5d83e6fa9d266add8493aac7cd4d632511338b1259eb259440ac47696269a489d33c93a270b4c8bf7c876c9d734124ea7a2658d810bb8fd3ef21325cc4c5cd3ecb3526aa5abe9191b24699bc84e976ef34c5dd7d7253e9248eb33d2b6b4a962c712565634eda628495a7acd4ee169aa4f29)
(br 102
(k 8 13 0xb116349282f90c640a644c92626ed357cb76791d4f5621a33d85e6426cb7498d13e5624f6167904da7cb3a490b869f2910812c5f25253213d4d532c526acf23e95c2cb1cc91f26acf27b0b26e47ac4f233c5c932c52c49ec2d23751569d899998b74d59e09f28e564dae44ae7a9aa658a0d359264f958941227355353d8590b33c99102b194e048f9376791d495621aca0a6a9926f496293554cab85840966a12c485b465369)
(br 180
(k 8 16 0x55a1b4f0f5d4a1b371eb671da20571628bd589f355256a7ac6579374ae266b9377a8ed0d79bbd6ca2c44ce74898c534de495a068697a898ed0486aa6b090226ef526f59508e53d49bc749bd656223ed342d27488911915890d509a24cec26926f5916252ab28e869c35228927693be74a5e5612b2a592b89a84a9a6eb1095488e558a258b4d1ae938cf3b4f92c63a4ddea2fd831eb6752d222aa86a947aa1a91162b3a9642d7f1d0e93b49cf55548fc748eaab791625fa978d14f8d9569bd974a535614dd0d11bb3a964dd631d29ac1acea5a458b49055adcd349e3e49d9e5258a31449a8c58afe67252166785f9a57612268c4eca4ec349331322f274e87393e49a44b097e4da658b3526a868b1c09277a89ad9d4b528579af0d536b329)
(br 114
(k 8 13 0x5cd5508ecad0f4b1024991eb12fd131424d532448f529693751124c8952c4bfa48b194e94a4949448b144d3294949564f913743692ac8bf56653a5189655545892ac8acf4921694d645254dc194d556ce8995b4a6b38d24ec4349ea535498e9295294d47529ac8ef44c567665673a532caaca926924b7156f1a5847ab829aaaa92de58924e7a94b4910da6d66ea791133e69aa098352e925050d47489d36b24d525264893e58929b590f58d9563166e86d26ea5342263b5911f9ba1b491327ccd74a9124a9a91d29a69ac97d585534ddf228eaac94bcab262d35124c8c512b6192e9aa665381)
(br 72
(k 7 12 0x3e486d25411327ccd444c74a4893a16bd449254f58956486d24f224e9f5c9273bc9b7c8fca4a828e96124f49929499eddc3187d20d0223cd744d3e3e4995e94923af9224794a9cc5d8bd2049f6994993936f5)
(k 8 14 0xd12644dc9dc6d624dda34916268d64ab9eac894d6e6e24953ba493bacae447d2b56d465f94d58be440d626894927b89285124d44ea3653ec2a9bd426d2a5f9a49aaaab8b131d2aa9aa95f24d4f926e3494b494c9846b962688d1ac8f509b34dea52cf45eab31d2f27ad0452cd53227b1d2474f44c42e9e898fcb18d7a7e4492a7b773d44d4c52face928c57258c9ad3d597ce64c48aad049dd3468a6b3d5c862cf5354c94d2ab41705894d5f25e5592648fafa86aa6f90d34ae9a9ea82b9d884dd62892f2aca648fbe44d63e91ae6ae162f923b5927a9aa64a097e9eae6678121a33d0b5e4ed2c6aa2c4d111b58d2423d537ab02f921a4ccd11dab19bd6476949d28aab9a6868de4b93122f4d1bcd546890d44973598e91f51c4dcce4a1af91285611a25ede54962477a16b99e8a13e49913a67ae66a79))))))
(br 102
(br 171
(k 7 13 0x4595735141535a64c56e9accc5c93656d37699339aca455a568b95faccf498a6e15b5b9a6ab2d6adcde3e585379e84cade52931375c95f4cd369a8a7cad3b5bb3c22c9b947bdcad5b4ed6e2b23ecad3769895ccd474f6beb12b681a2e8996b2275b3588fa277b23f6b45a7623b594a5492934d2b33d95b144f56957ca6d3d3b4765656ca7a3aab2b36929f418f91d4ae270b)
(br 153
(k 8 14 0x15e992949f2ac8d12e56e2e9b13206b1bd2a9b1dd925cadc9da9f35146558c957846be4a0b244dd23a0a656e930a3a6d5e13e9b4d57223aa0a6a9b5bb3c51d5612e8f9af5b236adcdd2b698b59568dcdca0a4a9ed6caccaebe26e9b0a5accac959a6a0d6d6eb113248848d64b90c248d271a2f2990a32fca5a4ab25ca46ea2569ed6458ca70226c6b2b32bb4b144f897559596194725d364c44dcad3d5f873cacbf10d5fda69f0b)
(br 81
(k 8 14 0x254ab28e8fa169129651d1f95913858a4a645fbe4c9308d34d44c8b15cb150b48dd44ae1633d474f495ca489c2f324f45fc2d235d1036792958899629418592b6255f49c52572c51f22fd7264a530b19e5258a614c585927324a4c925686a64c242cd32e6ada7b8317294cac315032acda4ad0e91d0702292c523f2717e8fa2695a7b0b48e346b92bad9562747aae4f93252912bad9ae55927324aca4c34d12ccc21f28b4898d12badb4a91728b133cc52b655a745c53d48d3a312c286b1a2e50d4ea447c99261ba8ab4ed0b44cd3971cb9aea3cac69c8f037b2deada8e5bc5b9a75924e3e1319ba65496288fdbc95d64931561cae2bf858ab17f0b49c8591a62cae5369)
(k 8 12 0x12913649d422dd32cf2dead92b94a8e9eac4559622ae3e47d314f6b62e6270b27aac824ae692c5156948ab24e162928ea6b654a459cf59e26c248c2a162931263652cb1d253250ea1858a92cf5637b25229ab2d1d620b71de6d6f26f851365ba4f59678c2ab2b72c495aacbf858b109b2be56a1628cf2a626d570b12667ca48eaba47d138292992ac494962c536da4628c52c67a49cd33163e56d7d46d61679132fe1651cbea1aa9c7d0b23e85e95ca4f4cf17f0b172acb1702256b113661c6993b3caf9a73d162a6a3a9e9322c458cf4a6a044c55b4fc35722c486acc1cd62599245894a99166b9a4b14bea96ae965576825663aa6a7b0bc68b1166cf256166b24c90d23f37a4b1432556588ab5fc2ed291))))
(br 174
(br 114
(k 6 12 0x9952495a26af22657dea57e62ac924b7a1aa9a4a98a462c65648d2b94a8c499625bd611671b678bd85a442c6ce8f8d3ad90b4d69e566573313144e1a4aec244ea615f4f4ee5357)
(k 8 15 0x10512757d7325193553d4497063b75ea095995898a64f91dab932498ca73260c4da166534caca532b3c90b48c64a532b2165b90bbba1c64929bb929b39dc85b9f622630d217b12526490d24e6449f0669a824a657811eac190d344ca48da64a65679c6a8c4d8b3679a66497e217314945f8b946d0d3b8ef4d50b43d9ce745f62495311de959cc93c8c9f2630dc6a4460d414af024ed134ad4a3626745cafafe6224b6553dea4c6b21a4b3a273156468bd4da34cef42d271331317f2b519053d495d35350c92fece2fe26accc52548da4176f544d4f8f91398a465353d959314ee535710db39358f8b717ed3ad90ba78c326caf564f553e5733))
(br 171
(k 6 11 0x2ac256afa792b314bb4ce6256e270d26695d848fa2753095a6e668f935adcdc2cd4a14b311874f4ed9210f6721b594153230ead957655356329)
(br 153
(k 6 11 0x18a8f1765b98a2c4a369a6ca9c7c26f754d9eab1a76acd6c47a6e2ac62cdd374f09b53d3b64898ab29d48848b14b734c98d7d62bf026eeb5f98a9e16ec33d51d536b32b)
(br 81
(k 6 11 0x4ac95d9448d2bb2b14898c595d6c4acf2b4b0e4eee24a96f435534deb71f1538f8ab95c2c9dd1c698f53034fc1969263872d35b2ae5729)
(br 72
(k 6 11 0x47ac4b32969595c9326e8694992a6b5b25613647ac48daceca49535adb3c1eb4d1675318b4f8d89d54e7617f495365626aa4b14ef34eb71f21aa9844d85534371a47ed3471565e889d35630b)
(k 8 16 0x21d0544cb119294929ace045551d58a0a8987aade3b145171f4c216349256449eb59d89245982e91259b0d625e9e457905699655650a1a45356cabc6859a14972ac42cbebed4d6143447d7e2f5268be9424d6289a0b8d3092942c89d6cbea1aa9885a5cd32ef4a310d34aeca8586914cab2b35bc69276217a85162d33c8bd1574112e57cac58ab2d3c08b1163a529689a0a4a962610b1a492923bb1ac9132b269162532ac98d6f1a49176598c35897a791f24d5929491dace04db7b19e94a1642c44d3250b150a2c479215a645d135d95b4ad1744d5e4c44ecd298ab2c32764ad1fa7a62acabca592aacbd51d30695c4cda17657d3c57cec42e9a9ac4c9da26a51b334913c3955ad92af51ce2bcce5557e8bcc51d0a198a3a94d649369)))))))))))
(br 147
(br 172
(br 168
(k 8 14 0x38c3157655a46b1ace53d5759c5ad768252e8e29b8557676ef15fc28669cf6d274a5b5ac09ceabbe8a5a2c559b260af4af956b37186794e9f3bcb33b418b7f59d3e1de815ad34b6af66f2b14f19a58c95137199d2acbb4ec59cad679b96794b949591fcc8e57185ad366ef90bd9985e96705a0a76055a257b059b8e53b55d958b3a7c40abaef0ab448bb6c96abd1565da56b3112e5928bb4acbd2cc72cdcb4d2e2753)
(br 102
(k 7 11 0x1ca9b0d933d47a7acc59ef6558e5294a7dd6ba52d172ccd1a6b8c82a9ad729e5acab4ed66505494151d535a31f12955953b5a961c6ab2ce47ea76b52e3a8289f38cf959d49a6cdc98a92204b91b2ab166e38e94b2a62d57271d0549ae85593b7d0a5346f6a7b8d611c737a6cacb0aba22cab52d3ba98aeac49b97365275a2162b293b755a471d765654c55b8e2e09171a6e24479ba953aeac4a6a75cb25)
(br 96
(k 8 15 0x1791573166f6542cabaaaa6aa7472caaaa9b2929a4deca828b11419bd94a6ca5cb99252be929506ca54ca9cde3a38ca3d4cb9476aa4ad37a6e0477a9242d33be8a4d351d277b167c52ef6cf9fcbe9dab2d5ca3c3c4accdc64cc76bbcb2d2499acb2b9b9552aab2d249b9418fc76a775185665de263535e8aaa6da2282a5d4cb2cdc62b8d4d1c69bd56568bda49592b55899df5721a2b53965222e5ea447f4cc58d945e8fae50f24ad0e89a14a3a822c5193669aa4a55c647d2912a72cc6a75d)
(br 90
(k 7 12 0x1f2a4dd495d7499a761125cd36569d23e47e564ae66ab14f99981595555368e277252574d6c88eccca4a4a8ed96eb61076dd56977965728a73563994f653b6563969239569b3cdc1fcd73c9221234772851963334eeba4dc5ecced25a55557682244793b451cf3552cae5a48af216e514f99a96a0dd47cda63b53155535cab491944ebb29)
(br 114
(k 8 17 0x5dd2967c619a65ec3c5892a82ccc1fcab588f94494223ab121d054ce344cafa94d744cd3b5893738d425253b4c89ba2695ac471a849590e82a671a2f6ba2f4699293f95eb118ec4314bd294699d4952751d2cf6517b5d5889d34cbd3154253c2c6ca82cdd2b44d32226a134489a6414f66c3956b10ce646887f17623d5e3f96cd326eab588e342d47277294ce045d93159ca534443a84995b8e351d2959887252a99a58710e4dd9e26c9923c9d619fd625e9e44e89b9a4951fd621369d5789b28eb32253b1b49da545996257a74a494798a95866989dde5332c2a9d1d7a30e3fac48744c2cdc6b0a6f4d09599a171d0bba55135994e27cd358d958a91)
(k 8 13 0x92b8cef0af71a52b324b170e3284b14a94a4ce4b2b10a92975595252e4e395b3c54e56d30e35c925a9a52d12a6415259b85ec96964dd295869a17b2553529a38afd05474dd3b2962ed4b42e8e5ad4b9ba7679c388e8aba6be45063a475664757a7cd4d171575063aaaa9aef15f92a275db18ab2cc95b3c20e4aa6841d4d662cc9f256568bb0c929253696525725aeae48b92b45cda4ab153a2628fbe42e682a3a76ef14b2ad7613ba0e156b4757a5751d7c84ad053b59d4d172c22ac957194152d55a9cad5ed9))))))
(br 139
(k 8 14 0x16e52556e30b2d566a2f29b274d959683132524e925295b26092b364a6b04b560c306622d64b75a38d729b2b9984d956a9dd47aaab5d1575556957656b5a4933264a3a669d2f2b296557555a389b99b0435e8e99ad45ca9a2764a5ab6682b113a54c9d609195a88cd04bacc495d546b983495886cd05358983049d9aa92e33b455aa6a4ccece950d9a08a9957474d64aaaa922aa99ac4c50fa62b6455549558c14fbb65615f971fcbb8983051b67cb55e6825e66ad92aa95ae7474a5674b14a53553559ae54c6cd05475994b5062607fa6b645c93b332a65cd1c344a555b8e562cc99cacc5256529862048b2549a94b314ad56e3a4855aa6d915d5c847accd7a9d1c2caaed1d5f11f5355b8e4acd)
(br 62
(br 102
(k 8 15 0x28eb095751ecb354a525524344b2cae9a4ae4ad92ca94a9259495d264a18a95d243d47246be43d4a4d947246b469b8d09d2644cd3eb91164ab266a09d68ae4c9a6895ae4c99291f23e7f2cacf1ce47b16937509d595b55b4a9de63e32656264b98984fd4caf8e5a98c92e4f9366cb4f9884c56195ae45f63ef932495b669a5856d47c72cc65228e9aa56b33964a2d49592acf1fe935d192a48ab594b54ad351465aaaf495984ccd41465ae1cd72ad724c8816ccad3e156c9265ca5342d69b3726f1f15d535624ebd5f351)
(br 96
(k 7 13 0xb529e7aa929da62e516b2b156d11565994e5554977844b94bd5245acd66e089719daab29e5629ca12a2366369ba5285a64f229c6495e61956ef3443f96b2b43d2c55531ba881a89552d6ba2ac8b9588b15e9115544aac995e8a4dd4ba93b5157566b1068d366e536621fc912d66b131356493223f3713264d4c64a76ea729b22a6b1276ba95)
(br 90
(k 7 11 0xd14d468a243be6a4d54d68ae5190c22c4b9554f22c49548d24284a4a448711e949e6964d6264ab949498db0895d2d81a692b606aad91f25c9b251e322a65cd1c5ccee4aaa889ae66a5e45cd9448ac69247d1994d74599422cf065253721ece2cc28d673718a6cbbc6798a6ccae962ba40bbca5acef92326b8fe3e48955af5620d75ccd62751)
(br 108
(k 7 12 0x1a355534b2857cacd1aa9b4346aa8512a7c9a29d0f953d5351d29b28a9c96c2414a594bb3a0a851de28cb1959a29da6e641f294d2d47b28a3be6c228eef4acd1aa8c1a8c51f06b3ac4555a34ba6e3489a4a4ed6652d474edde1df832c5131034b959f35113a57919a68b2d9e9e9993313a5795f13f4da8d2e5649492e44c1a8d051de536574ba38599df254ae775d)
(br 168
(k 7 13 0x2aca717a4d48162a7c991355c9325099279232559da215254d572165494d58a50a8c313535e902a48c5494aa0897aaf47abe45c9f281c696517667bd495c96bab113264c145994b95899325b19ac4c9998a4c94243855b24992860a55e26e510259851a675d206562cea9c1513728a35943d8b961a174f0ab4ca7e6a26ea7a574b2669ad9df29d)
(k 8 14 0x4ec55d245ea3a6192209936ded0f25653d5d0e5854929294d941e8a7553cd2c54e6294975aac145547f2466a54d5555e6e5ed572469713147baaaa122bc98b75a4a543f92254c9a2f34b44f1a4c5253a931526ca324999496d4ad8d2324a57534cdb572324a956a30b1649fc95ccc344622644cb3c8292ac93469e4f8993444aa0ac9c0924a994717264cae9a2e4c992867a64c99a8b2b4653991424653228df24acf9678bb3e4ef255922c5a24ada6791727c925589024c9354ad9e6989564a453b5d))))))
(br 194
(br 102
(k 8 14 0x266d25c9b23655359979729130b5a9cdd4f6895d7cd04594b17c85898b2b44d375c8d14ad376cd34b1aae2ca5ad4c71caca9c4d37b4889a6f7926e5c932c5bacd438d4f506d254cb1b449ba7db2594b15cc942e5664dc6cae4ab4f86ca7c2bb4151d3b6cacea6172b326e62a1667a7e6a3d54d47c2d565a6cdd4f7c84166e89a65cb510b4aba26d95c6306c8d959e1238d5a4c8d743078b5e5c68f99d6218d2d4ceb11cae333ea265ce72948dc7ca69519acdd8b49)
(br 96
(k 8 18 0x5452914257d4c2a26caf4d12cea69a8912be8e99aac51d57191eb55156267537a9df4f07ad4ce5a882ad65a9b64994a70254533bacdc8caaaa78a7aaaef394a99c6d12d2a8aeb354eece8714f556a69b82658b5326737ba9575354f5551b29e3463eaad4cc0ad668a6aa6aab37b3a54878ef2ab2b5266e27cb39489b0fe4dacd565cd5f0e3459773723eaa8875554e59aad2912ac41ce89364aaa66a653555575722a7514a45ad35559b8bca1694e04a9aab695d44dd466b13)
(br 90
(k 7 13 0x575695449595623e9591c959ec62abea6b0a6f750a6aaa89316ea952a677a5615647d4c6ba57611de95cdeea4a72223c4aeeb374a44fa56ab33ac4b0859d44afa99553945dd4e6e5d42bea6aada44c97248d466b131a668972beac25a551a990b47d299d9831465596f1f2564a946a71ca9da56cf9b9752536930e6b957519a89f34457682b12566767)
(k 8 15 0x10544c48d9ca7937a6a6aa38b3cd4aaced47c39e42cea62835353d5589955b3c6c51ca3a6e9aa8f064dd2557459a6e92d4e0a5cd374cd35b385a6a6aacd627632564d60a3e52b588aacecaed04556d335b392b2cc60569a9969aacd626af0a6348fe4ad37558a0d745570e558aba9a6eb0dd46c479a4a5391128c518112922b14a94f25337829292aeaacdc3e6f6abd0533b395589b942f4b3a9895a942541412ac706167534dc2e74b358996510aaed04a7cd47caaf33b389b2acbb14b2b15647ea64d66e4aec21cd4f33cc571dd4a08b355a566355d338aecec59cac3aaac55a6e71ac267baac447cb3a995d205de9ac1458a0a2c4872bb7354e82156bd3e66653d759ad9c719de2f4b3a9aba54e6e5d66b13488ab3127ca924cdd5671330544dcb51))))
(br 205
(br 51
(k 8 16 0x394b5156c11724ad568d97371d749babe256a4d4472d75224dd6a4dcab608ef4ad3b7515d3b9167782866f5f95e0c608e5a7a92257515566e3049d3649bad68247d299dd9c5c8ab0cf95a7d223bc4facf370b5b3cad86252c58a6ef292b3cdc545223453a60b8c575225a93a60cad623bd2b5447193a911de59ca195ad438d22e509f5cb04f34b1de544a8b94d1b38c12444fa744fb666a53ebb0516a266c11cac0ad4d99b89b136c1365c64c535244af26d3a17a64976d917a5dad556951865d9362ecaf26e9b7292b1365dcd52a13a9bcac5da53354f85da6c9f68c4c479363ca5253d3247d4f4de9252455cd52a4dc9bcd53e53c55c7ca8cddf25244dbe4559864da2c55a54595729ba7e560d64191e2e5c6ab1c69b27da2cd)
(br 40
(k 8 15 0x30495ad49d13af519e5d92b4fa447795d59e56c31224e9324f8529ea59bc8d9396621da94a9d0b33ca8b8ece132f513ea530c95abeaa27caf479e43bd2b529864ad5e4dcef4af06665632bc9bd46ce2569baf4f91ae9f176ef1352a83ac94a54d4f257b65223e4719de95d7477b653a35c9abbcb3aeb3719129eeaaecad6aa31999a8efa89352f4d160aba252a572c145195e306a629491304b59a8a5244c12d6ba2aa60e045add4a58a59ad4461d75de30cbb2bdca28c60a6da2594bb33c3dca44ec2d3f13099a0a9a59c62dd692aa9751c64ee05823e58952581175a4b956a1d4c12d48ca76ba952524c889a6e9f2566a13a67a7caeb646ca64509164ab26562e48fadc6096eab2d5a22cb312a36735ca8d3d3715155c7df2cd)
(br 102
(k 6 10 0x365a31b3891ad3b26e9f050b8d5638d5ee529233ce342d1668c4e9b2851ad3b4a885ae49d216ab4dd3f2b0fe4cc55c7d3a4dd9e4ae16f916e47c9d38d56d1)
(k 8 14 0x54cab38c9acdc4aeba9d13395a6eb50c9a688931692aaaba4cc558d1a9c7ca9a569acdcd75a89acdc9d23f5360a540fea62e49125271a8c949e45c8d9518f38b1722bcf251ebdde15e4a9468f38c51bbe9e1ac4ea84c50cfaa98b651b24cd82ed172aa98a1e54351958c1176679354ad3e91047b65464aa966f4b19e718e325627d227a9ac3654e859c64ace5679e6962931f23f6911fbab049aaaa59732d92aa16f1fba8a5ccb944d6cb5d4ad9c8fa66545334a53e5446c87f112ab4dd25a8d4d5d5e9292cb752ca94e04a99224ed455d779335949b365a2595332a75115e52ca5cb051822f4e5344b289fa8cae9627cccabaef256304b5a98d96350baeaf4a9b468213a62e5c4f96e7f42c5789d51b8cb689fa097a1362717d22bb9a92b1362f4e5345775359e6f13))))
(br 216
(br 51
(k 8 17 0x43c1e8a62ec36a1e8b2bcd23f92b4dd56b11570513b71a6e55a543fc4c509360a63d2975d216b29b6d28794b3f8b1256664d4959fd0f0b195cce6e2bca71629b2269f9490f4cc8744d720fe872c556c121647e6e575c655876ae44fb14719e4156562942524a55779ca2ad1b38ebab11de58935b3a1d052ba9ac4ea226676cad350955989b57b8c23eb326d628290eab0f243a26b960a446894153d554a94113b95e449b8efa0d9d62575358294f5555189b64a58a5cad5d526829a94b23f679d83b6574b44d722c4366569aa55564ac4f9513654e8fd9c76d2d131da6ca566e2ccd194ad453d51b3aba4ec2c4ab71aa28fa52b3a494f3d49b12ae39a8b923e54563377c93726e9ad3d4b525a25446ca3eab2a216a3fd45626ccdc8f8b5366a2b915e59d4b55b8e56cd)
(k 8 16 0x1b4416a6b3a14551231b085b2a9a790aa36abca686d216cb9917a688d1b39f2556578d2ca82a6a59d0544c4a4e39aa7679b188d264a557d7435ea655a6e4af0618ab929487b384faf4a13141395676a32a31de871ea529e6965753589a0a4d51d25677abab909f9a9374eddea56cd442656e5794a252a5829651d489314326ca4498b674152a4d53789b945cb027a92929f5326b37828f52bb19122618f2314ed43cac4d522619eb37a58aaabb414dd358985054dc0abae320499cdd2ac126a5f553a0a563bd2b256870d65991e79a584126e95ae455a6f1d26ea5518aed053712252cd626624f952581292e55752ab5252929759a9655f459da27ce347cb948598b75a69651f3751ca7ce368233c949fc3c95ed91ca688af9aa56e3ae8e55e44f8792e56672c9471bd6a2cd))
(br 102
(k 7 12 0x14f276a5da5755442d6d2266ea95137a8a7c48a1e47d4fbd84ca450fb3b945a66a506ced11519b94f8fbe43f9225a94747ce3b48a0e1ca6a8f8d28f6913f516c8f523e50cd5315453213ed913e912d5732b2a22acc1a3a3e4a51f3f89b2562447fbdad2ab2bdc622d1b4ec5ccad9e16e57b9452acca8a529f2558b49)
(br 137
(k 6 8 0x141394b3b444e9691fd82555516c8cf47d0b4885513e692e4a5216915acd4555b2719da8584fcd42856681396a32b)
(k 8 15 0xaacac57cab3fa1e99b94526d272ad455b04bd85c9db4d24ab29cb51958c13945ad4693830692ad221574742d1f3fa1e4de663e4ef524e5276a21223fa672b26e26d574960895d84ab257375add4524d25594f50457d55b23e4ef3949d366a246d374a4ab5a9372744daad2960d9c2a8c12d5722cc9ba92b2a1676a7d22244e5256b5256c16189d292192531a4ab72a4429e56b5149489ea57b05621a6619929114a48b944acef6191b5e9a2b51229ba5227d72c13cd2c8f93b13b7b7791f4cd513045e9a24fb666a27cef34499b96cf050a526cfe2bcc9315222949b879991569bdd66629aa7aab676c8732bc9126c6b937371369d6094d1f2449328c9823c83cd251948dd455a6f810d24d5228e94955562a591fb3da56a95)))))))))
(br 153
(br 168
(br 79
(k 8 14 0x8692e5396ee30ab9eb5c4f49b5396e739af2b13671c3c8e92b7a82be56e3aca1e15f2b73d9c539193d53d6b8e54a5237191d2cef50a762ace2adaf5995d5c58a768e9ea1ec2c5728e9eaa729655d9c55b9d1e71886d7d0f2ad3648cab6b86bd6473ad22de962debecd16e6ba8c73abeb195d3c4da065e9f23669e2f495b05ea4a46b52cbb38c55a3c9b0a1ad93d26ea6abace7aa9f2b61830e56a59dc8f38c366563950d94a6d9a1ac16359cc967b2cac7ca7a668f958a6c66aadaf37)
(br 114
(k 7 11 0xb10a2c28772dcfb0526e51d57958b192d64469ce324c15f92558a0a295591365fa0a8561d3c4c92228e962d55922455912acb057e495631d112489422d5493057e284c1a591f68c5e97e609ad62f524a9b90ba78c1a48b17c8accad3747d3247d6323f4f648b3d3c60d57a7a64c12c652cd20a7a8b729e3f3b)
(br 129
(k 7 13 0x1531379298ab2ae45f8b2afca7b3c7440a8eae86297a818e873a8e8f618a3ae461c34ab57d3d3b29eb3a7a54eb2d718b928a735d599e8a7d9d4b4f6c2a984db0cada964dae66e53d56d91725594f928992e61a55e7a14f929dc1635953e4a819bb3486a6e30d723b849a9cb126aab4097ac109bb0cb8aba7cae6b24dce715ea72ba6695e773e481a7a769d)
(br 124
(k 7 12 0x27b8514f35eea750cf5893d28d4b5cbd4a59921947558d95351379e94658a949b89ba967ad92b2a58b15654b5e8958f35952c33d1eb140ad453d3ba58c31aeb256449bd53b519650b24099ef558a748f92ba78a7ab2831f48f2c9572d2a0c7d372be73a969bd3cee4dc4d95785136511eb5924c5a9f502cd)
(k 8 16 0x24b4759cbf35cb39af1f0f5a395fb39af4f08959d3755c9735e3e23a5c95f5935e4b531195a5ea8e852b0d1d2bcd7ac96755cd7a7cac9b85cdc547a79479d95d495ae4ed537ad24ab9aea7cd4564d7928d79ea3e2b33d2b3254dea629658d3c628c538d66562c34f9ab642c4998d95618d67a4a6a2ad37958a4bd46c9331d4ecab92e5396e6bd66a6b51627189e9632b558b1416a6524c335e6ec11365791a499325097235cc35296735d4f4154b608b94e8a523ab72bc9115ea116ec113767ae59a29294972b1b34859772bea5c2d72334bf61d3c5059a51b5c5c8b952ca34894b6085f926992e59b1d408d715f25eceabc7418aaf2957e51a0b4f13251a96b53057b0d)))))
(br 96
(br 174
(k 8 15 0x25cb716317262255052c6334f12a829623d53b0f25892b31b389dd5d4fada9c55e625653b1cab2cc6ce2cf314eeb64c454dca2ac9b81d6466c2e9ebf09bbd949167acd5cacd1e324354753eda346b3cc50d29b4f4f6be9ab8cababe45c57d7cafd5eea728a4b36da15f4b4f4952c5ea2e5472bf310d342d6dabadea3abe7d0f29e99a4aa845c9194a68e57e7b67ac8e352c9513acd216bf0e598ac69f2b282b48b9bd85ed06da3d5594f54953e3253d3b468d12f5a6505699ac7c12b658685fd04324d995d7ea65ca52d7)
(br 180
(k 8 15 0x13b1628299a24ece57c9b12266c2cd75fd3c66a2e2cb9159d055fd4c4dd2635d3738d535fd1cab9ce244c32bcce498af5fd2c8bace38d6719b5b35e1a1aebf3366e2b76d8f96d2bea5c744d9a6f595d04256ea7296a262bf52ccd62aca769eb4929e60d4b9b96d8f8c1ac4cd52c6bafe574d20ab6aca5b5654168213b058c89b9569f2622633762937b3b94465570316e69af63a4ad1f103b6cde9b5914f82a76415864356d5954d668773949f579af2923e6bac647e7659e3a5e565275eb35)
(br 192
(k 8 14 0x4348191db3aa73747c669ae7acac62a0abaae2264c95d4c5b6868c144ea544ab156db2cc47a89bd4d0d3c92b6c8cd2574b5c895a54bd64d344f92a5e8baaca5a9eab92629b335a22345ac2c9b3160642cd72e462b64c995cf45954d86866c352b4fca495af65ed36af93d27b2b69a164ad7b26d5f0f595b4d0b0e8d113b032eab2cae3229a9ecac9ec0d8b5914b719ae8696735e7a252cd27ad73d656345575363e26cd70c5a5cad1f4a69f35)
(br 186
(k 8 14 0x8691f68ae4c95e4315b264a322e462b64c9b88d12f6f33d26e7194f4f4a5db6324f56d29e9eadb1921b794c9b238cab22e95a75376484dc0c3ab445fcad73311a238c9d3166247c89bc92b4c5b238cb3d5d4b8c9030d6a593b5f99ad15c895d35934119a86a7a4c58a58cf56991fbda1653d3b3d632314589372e58b4d4f4f53b6db491239b96d95a3e26d2b34503414f513655a6ee5988c55ed0b1db6da489b34d653b505a084ad532f56e4dd3c4a9caa9a076d8e8becac81c7438dca68d95058cd64b186bc651fa791f9d89eacab93663b35)
(k 7 11 0x4142f63a988d1a785a9e5af3d52c8298a2bea0cad3685d6461a3a525ea57d715b6622db312caa6cacf5acb9426c91989ea9d8488a724d37314ee0a4acbdadb31588f5a596756c628b1b6abf372ae30d7b42ecab6a9b2bac94d283a90b9a0a9a9ede459682a6a7ac914bb2a9b29185819ca2569ec2c9d38d1f68d647a91fbd90d4f4f5b6d259b8d)))))
(br 90
(br 180
(k 8 13 0x534a7a3f254746ba3b8311f4de4a4dcc5a6a837515392a3b671ae4ed22465ea8e95d18b4d4756247535b3a546b8d74ed4a34c9b465ea66e3a49a8c345ea494a6a4b751ea92a5367a78d15d492a6b679d94d504992a6baace918eafc9b88f57cb3b4dea2fe7618a8f2fe9f4b26a4753b6992547d5e614adc5ec6cd1412ac9d29b29958a6b4cc59b8a6adcc58f8c335d754755d8c8c517ad757c9daa76747caf84fb0da662cde4b59)
(br 174
(k 7 12 0x15ea757c9b177a489d2c6831923f6328e4659d3e89b29d420ab2e6829ecac94afece173198fd6495af62dd36858b70bfa3bd46197e6cabc51ae6325353daf9194ad3d47e6b4f2523669a246929a959172595234917f4f4f63234cb7918f558d59a092b4f5672574fafb5caf9ea9ea3f3b)
(br 108
(k 7 10 0x4d53d23e95eac8fa6e4d67b632b258e9e47e769d26aa6a36578b3c76c64f5ae4acb159d4b17a68cf69e30cd712bafa6c81b150bace6462aca26cc516e4dc76b22571da0862cae9a1a295a6c68a2f193167a23e6bc748fcec4651e62a3e6bd3e6b75)
(br 102
(k 6 12 0xb146caf21b6313ba49845893624d6eafa1679069a169f3ca447c89ad253214d68a1a9ade45ef1b492e492d64f208f3ca7c9548dd457d0b4d4f22e48bd6529698b15791f35ec781)
(k 8 14 0x7cac452ab27aa6481a1a4fae45cb4427d724ca323d54fa589f2f4d19e8d15f8d13e4994656219142688a32c5f2146f944895a2eb1346321ce95136f52829ac74a54c9848c9da868b95244fd964a525794644fae67a5e4b9a694f2af1d0bfb3a3f3b9a857e6e5cd34b0c7423c9d6992b35ebe85c944793a5cc66b27913a53541449021538ea8359589192944ba6cf54eda22f55923262d048fcd5325948cd6452e9e4951f9dcd495d35411a33d5ce041af174090b22f192c485976ab33d2a29c86a6ad74f949224f92655f42c4ccd57a912962ea9924632af8a3d25415353623eadb0ec64d54d133418e88c936796640f248caeca2464a4ae9ac32a695acf1dac8bf26b4b59c95a4a7ad646195e7a84db0d23a533230cf2136c32f48cafd2375a78bf24aa747e76e5)))))
(br 108
(br 174
(k 7 11 0x4d58657d355cd3cafa17592bed708fb08d7a988d26d194d57253d59718ab12a9ed84ac8b19eae44db8ccf751625b88fd3d596189b2de629d89b3449aa7d175ca7453eeab294f8c94f9e853af4a7b44f9929354663f630e25b91a26df24951f9a95b26b1f8b89aa4a52a7c51962bd14f46a324da5656af)
(br 180
(k 6 11 0x48976b14148ea626b8d7368d74295954c53d5392d8537ba9e468851c95f29aa2f6329ab3a0a58c6c7c84ac7e6a25498ab2bd1533995694a7e568babc5652595a2e4ee6a9d)
(br 186
(k 7 14 0x27655919479314dd3d5b13d5cb5c62a32a59564dcdc29ea3a6e9a8fa7a2dcbea6e4af91257c9374f4acc957b5313d4dd1f5b892ae6324649ea9b312ce98c9536d126254dae768d73148fade9b170afcf54d6b9411af4d8e94da794b4f4a0a974d9889babea0adc35e6ea0a6cc5accac47d86b691f5b5ae54c6bd5d4b8e9194951f9d88ca3c92a568cd9c8cb148cb5c8cc7e9f35)
(k 8 14 0xab255052c453d7a295a33d1834f66a506562f495a6a958d8afcad17d5abc495f224b672cb712cb5368a2e53d1f4945e9a24fcf66b6326e7ca2e4f525959a258c8fcecb1d3e6a9d0955784acf5613c94f35d1d1f2af1a363519352c452cf5052c626d5f590c51aea59e885d8eb255de9312cb4f13685d651b12b4d53e7c92aaf1f29ad8cb3a96828afde56122e95abd1b1f268d8e7a2bc68d8eb255d289109561a3a5c9174892f631628292aaf13135d719e94f35ecab0868a6d0bac9e4da1733d534a79af6513685d649ea0b1b20a7c8b968a2f6342842d875909f345724d5874f13d5298a92cc53b99))))
(br 78
(br 102
(k 8 16 0x4c559095144696488d42d32588b1689253d5735d1316e492de59226df24954d4c5724ac9b42eb37529a286b24c4b921a4c973793e45ba175921b29ae92b1a3651a32327ca0c371a490b74094d5892540cf916e77649354c9372578d949849a941535357c97145c9abe50d11b030f995a6e9f5c90314186a2e7709b5b956956489f949173e44da16d1ace04509925c8b74f54d4d5f227e5226c95add0bac8f95645fa3f5d252ac9f28b9a24fe361e2848f16e533025b8811dd3646a6b5b1370316e95248b72568fac4fe790f218c772559209b98ac5f22fc4dac6b22629f5ca44ab9ce29f2b47ede4dd2624b4f24448a54a79224cc3453d3b4cb457e4945092a4fcac5fb44f9ac84d96e9a9cc9ad9494a6b0d27e2f69)
(k 8 16 0x2c50517695d1c8f84fd344fcd69e41482a9b37252a6cac5352258c96b2c32b294895dd435a8e61d96829abd45b9764950254d4d635751e45295e41537696489b68882a6caf508b707954d4139a9e9b136d35885fc646197e9b34c51b15233114f4d94e4c5255f8a78fcec8f885b22bf5d45fd4c5196239565122ccdd57f411c657a1e29ce32feaf4b32a4a979b29033454b3d988b717e911765b8b75fa6c4d89b414b13e50d40d9228d255fabca38bf5b92b73b0c25725589255f89f43546b9a7892afc5f96e9b1625d96ea517e26cbfa7abc26e9e45dc68f8e34949912ab128656c30d32dc85b29039294ab9ac8728c38b8c395c6495b4c68a2e2e6569b132618a13457622e912657e27d73357a8952942c56ee53d4bcab33d1672de9ea3c945bc7e775d))
(br 102
(br 180
(k 7 13 0x22eb693123ebe85ac42b33751d62c514abf13646a6a85aac9294f4c55995a3e5666eb71265fa2e4c525ac8566be85ac49badcf37517e5b98a14794cad1f2ca26d3f3758b4c49ab2565a27c94d8b947435356298545d596187cac4c9558adcdd1f5bd8c4d99e26d267c8559c694a6c7ca3d6224d9238ca3b1542af)
(br 174
(k 7 11 0x4da64d10ea49c2c5cb3ce311a4952b4da16b12be9aa1642c3fac76233c8bac636172e316e4dac55e57cbca833542ca79ae71ec6c64909333d6e2957e1329338d5e5c895adc95b4c95d7d0b589e44349eee59253d1f7c93b53d4b62d572973dbc9254f6b294e045e5654f58642d7e5c88da6c8d256d342d6291)
(br 192
(k 7 12 0x3aa7a5898ab918b59282c9095aa74daf90d85a6a790971269b5b9295296224c4da16b155c6c45c589e4f9bc8b15ca523e52b2568fa7b17acb4c5c8e324d32648a6be562af29a23f4d8b94f9a95923eb72e5a25061b63)
(br 186
(k 7 12 0x14f6497365126679593a89b7917268cf4b68acd7d6d4d9595056e85ac44c972c526a344b11644aede4997e8ba66922dcb17c925435926115e5296234492a7a54e9ab118657a86f22dc67962d34d692234992bca511eb16489aa7d72125588ff5f2dc58b4d0bac9e423d625f88ba1b49564f92e5a62be69a16b12fcb93c8a12acb12e63691)
(k 8 14 0x58547534b797f4913223d6250d64589924d532535f25bcbf24e92611594d5494c9595894f5b54d137b797f4908f58943592494d1274930ec426d6e2bf3738d1f5897e791562629b23d629122e8694d08f5894359525ca2aca49cc40a5e362c4e33155e525171aef91725bb450db18c5256b129aa0ab2a4b946b9563690d4bc6c71abc6798a8f95f719975b6b66bd8f62256b128494a6452be4434f945ec6c9276628d32df2e51ef64353d3d6db493097d4145c84f8ef3735d2b58b4c4ad624999eb729aacd7d0b3c892a9ac93e495d65490f9ac97265c6323ca5a4b4c5ca927cc6c34d0b5897e5c9e5238d)))))
(br 157
(k 6 9 0x14f51d571572deb657e9e9b092d7ece326aed7d4ba795343cd3ada9ca7abe2be5bd3eceab94f29f67a3afc54d6e53acf1f)
(br 167
(k 7 11 0xbf48e7c316b22469a8146c5ed5f52851b1522126b12ec58afc58b146798a9f4dcc45e95f4d5762c4915fbd45fab25d946565222aca22ac55a444da8cbbb7862a6451956c9428914fb0cac8bf2d85f96eb643529958b15d8b755851b2453aaea3afd36af)
(k 8 13 0x24b372a6a6aaf1f2835b2eab392a2457e1224c912bd294a1a59492da9b24aa0d7d62f514212ac92c58657c292bf58b4c126c92cea5d25625251951b15222c453962d3162b752862a445bac462a855e2849baae33967193758b926b12a6538c52c66e95a54ab8faa314a6892203bbd1ac94b4d62bf4dcc42ea91b49f2344b1266823147c932a717eb7a98b12fca0d9eae1c6a74acbf29b37a5c741d57a5896562858add4a16eb15785da0a51a8469aba34d5f43e9a5a64ab14d82c4bfaf9fc5fb4c5199e579765fa6dea68c4d9f2b8a7c5b98b532a687941afb8c204ab26cafabcaca9a83678e86294a9126ead85bb165699051b145fb4cb79b85bd9c39b153195917adac58759)))))))))
(br 129
(br 168
(br 157
(k 7 11 0x6ca368ed3cab9466c85396266a96d95a637371468d9375389129eafb648ea8daeabcf423d224e94e304c930c9b6c847a449d62a3a30b052b6c5a697514eabb167b1906ca8c6ccf5591b2cd9b8d94f4aed64519b2cd5c89119ad910e53a8d3b2b)
(k 8 14 0x2d2cd15d5899b4f0cd8695db7d640b96ca9ce72d27cd9e9e29ea739d47acd2cb694b28cc1a977b5a557a7d24629628d858b164a494ed364bbb076551e9e2449d2c462942589b3250d9b68d94ecaeb215b5197ea5d3c76aca1025eb664b595c8a32fca72c4c1136ad96d53d4649562acb65ae5248da64abae4a698d30b6992ac491891abea9a043fe164a5669ad966cdc8e8b2d9d5fac9655569e53d4755e4653c5beb219aab2e69f2b48e4a2c4d72e42e5b2cd9bd04314a58e93748eb257c53cdd576b91b1866bcde9e26ed7294cf0999ba56c30a36b8accdd86c52e25eac66b937a78c5acae5b2187590c39b97192d3d3a2ab71614aaaf55d14f62d258257d4f31a53d46166a56ccdc566575766cf466a4a27abad5d5352e3a43cc197e35c6cb159a366972b29687c769f35))
(br 174
(k 7 14 0x536cf4b54c4e9834f2b6a68a7584b952c8cc8e9ed929ecf29eed0d791d042be9e669ae2ae8ba74b2b34b292aaab06622dea9d3e4b3d165ab89ea92cdb689ed5cb29da2e67aa6d9c86d1ca3a7aa4dbeb256cadd2d47162679db49a7cac51ec61b30f51c538b9679b32ba7cd4a486869f0b3b45cac2a9d6e622a73146e7a2b74f2df5f92876a8eb92de648d932712aca76573b)
(br 171
(k 8 13 0xcd5ccec27466982b954e7626e2f312c29da83232d6a5a8e2629d16fbaae5539da2f351daaa87934c8598a768accf702c11993c93d6093d13ea32c516d90c53666a314b13667acd5c94d4d54b51e1a51c5896a66cf45abb44c4be6085f45b65561f5595bca78d99dad498b949d89761a62c10d99a8c0d667acd4ecacc096a2e58a30cb91164db5db2594b7a9aaab6429e76306b33d16a6cbb656594aab64ed988d93b64737)
(br 165
(k 8 13 0x4d6ca534af0a39bb0eb6c52770b15e4c5869dd1c62937528c514e59a96761316287d8c96f9acdd2b6188d9574f8e84ee3262c9495c746295bb7a2f3d27a3bc8d316eac6d544ad3756ede8bcd572d90ef2ce6e27b678e8a3cac8c97337ac8b948d2b2ce6ccf453cd462a6a3657337a78bf25c4d53da7a9d4717252cde76b518a72935b49b221a55a442ad7e95a1e3a5553510e4756abd89ba7e1f7513b4f956d95c8b34dca3cad864f54721ac557b0445d475992531442c93316ce8bcf57e18b67262acd1e56534ac9735b51c5358a53e6ad913eb1a76a7cf66ecd)
(br 177
(k 8 16 0x9bd94a7a775b0ab5ae629dd1c9a9259d8ab14dbaac4a3a9f672a759988c34ec295059aaaa952c5599b8c32e4c523a6295498b9a8eb164c93762e949da6e9d236a9a7691a8e14b3b30c52aaad79bdd42ae4656e6e59d471af378de64a38d72e66f8d9eb64a7a8ea08952c66e59d5b4de763649b98b059a85cc3c919234df325c4d12f71ad92ce48e9e2e68e46d239be067ac124a2566e35d1d9a919495379d9674dc346f234572a48d78cdbc8ea4c3cb0257f3385123c0b04a3a469b967283379db667ab51662ccd7a7a1a53e4a16747d3cb335e7a53c8daa6a7d949294153d539ab642d6364d6b69dd1c598c58d8b992cf66ecd)
(k 8 14 0x4ec53d47c0b049594f9eb349594f9e93dc69314f732d9147bd8fe51c308f23271a6d6682b74d5569f3128f2b0d726ac33369aaacdca3862ec44d98b8524e9f3d6c89e8cd9bd3c8ca7a51e6f3b5add49ba5654e3a18266db453937776b9372469b8d9bab033da786c9db370c13370226ed926eb5bacf6776f15b989479d858cdd316c8874149bac485afd8253c536329bced6b69316ada6a4f5199d93b56e6e23d534ded30f))))))
(br 135
(br 157
(br 174
(k 7 11 0x948d92d75f3d2eeabcc45ad24aa8cd3d70a5dc53dbe7a16aa4a94b9335a268cc5ded5316eb35fc7c9185cc7d6e48d311de59adf6e17723bb9555270f7327a77859cf6362b29d3645c53b3d948c33348d4d472967511a25e89559ade3e61cb71ca6ca9d5798d3c2e56f54e3e2ccef4f652216b6ddd8755e635b)
(br 168
(k 7 15 0x614bd3e4e552553059dc55b8fa32a32aa4dd615554f9a9230635a93af93944896abd2928caceeabf1ca61cc19a95ba995b246930526a1765b94f713063e62aaa2e54918335182add4d7a4f9534d45ad25664dd53274d97ccf45997e525194a66e0bb59d257b4d69f4b17b8fa469491f48df272aa759)
(k 8 16 0x1552aa54d5ba6ac4a99194d66ea3252ada8f0529aaa895a9ab646c9da3a52bf28e94d2c94d6458d572c781137c2dd67a555622443ea9696ac955169aadc5a25554d7c9574144dd3ea7d2ca6aaea5a9f759a94d4d458c7459ca6a6d92b2aa9554092a5e959554a6a04bd256f646d29c2862d353d2d355b8929729553949edc5a2173755a69269cc0e445fdecbab034f13a94a7e6a4f45cc7c9b9731d2b25c98729a9b0454e7aa5ab22f555535593e49eb44aaa9a4f6368fd4c8c85ecf459d35558da474926e8e88f314b38c9538fcd6ea254a32fc94d2d5972868aa73d23a91d343067a8fcd49aca702b5051c7cee27d5b53d3618c8fa7b7b1dd535f87754cd1146951299ba7d1e0ca47edab72925bada4a66b3712697149b693548d1ca7d5d66cd)))
(br 155
(br 102
(k 7 12 0x2aea7d8ca4aaea7a8e51ee78b15771a8f5327a2da5b98b635be922eb652d69aa7c6c30d3e8d9172529f4ddac4d8b327d1754d6e395536296727d5369d6c1726096b6313ec353e6a594b530d4f5b85cace4fcd4536db1754c72d258b4b)
(br 90
(k 6 11 0xb32d71f5cd571535d951a5ad75915952499466ea60889394f954d49a8bd45da5292a36465257ad3c123195648926a99ba9824f4b16cc74599254753e609b227ea2b9)
(k 8 16 0x2fcb72c45889f2c5225644fdd5692b3574d8aae2d7516294d254b312ae54cabae6a9e2d361628b15994a6ed62cf495354f8d8b1314cfa5b0c5ea3e52d9e2af672cb4b62c744d696aaaaea9a9e2deb21365bd649aacea9d2c7cacea9ac63a29ea6aaab3a544fd2cb696f5998829f353cd2c8e953a7ab33d2ce8baa6b15cb644f8b12fac6a793653cb293ea7a44d396355ecaa793e9b9884153d52c8fa708da96b3286c6988e5526b365292b18bd39517aca24459664dd3c1fd369f618b127c58eca44a9e7d11b205664fa44c327a9b8e83cd2cc093f3d2fd72c120a9e98b4d8b2c66968d8a4a6b4b46e9e5cd532c6a9a6cbb2a74bac91b54d5b2b7b71674e9f252dcaa9e2c72969566a775525ea52c4f93a60bd49a9f34f2a67cd657351)))
(br 154
(k 8 14 0x16d669830c171decbb1876b7a90b69c2e6c371dec335c7652d6c747045b0ed65aec63d471d8e8e5acb5d8e2f5719a1cab296aa78e89f334f505ad825ad9d4e5fc750e2e49489f53d9cef0cd2ce47d3aca4fb8ec62e52907d5be8eabb8c38ece27cfa8bacc27662b6a3abf61d2c605ea3bcb326ce316f9ea4acd3d6c6186b1c7cb3d2e3b53157668bcdbe9655c71d2cb7aaea5e95ca394c119a3359b4d967bdad7630c15c8b3dc56594d2c364c15c9c658d4b1674fdae5357c093d254a323ecd28e5bded6b146668cdb9aa6c18d930576b5dbc2e6d757119276de0ef6cdbd7255dc74bba8bf27c8b03fad4d9618b52fd9b0b1c6858e3cda6c5d55f4e96abb0cd9497271d2eba14264c951f2528f982b93d47187cad572b0c76a34f)
(br 152
(br 96
(k 6 16 0x57ca4a7b5b292b3d3c5fd2c6292e4988ca167b18a8718a8b17e9924c59a5d622649328e51eaea7ac4bb4d8c350887244a3a6d4ee318655d471a2a4d3d37292d26c9478b9a29d18a29375606aab9)
(k 8 13 0x566c6abd1cac89b64d344dd3ca3ab68c98b4b2b617f5ba696556e9ea5c6ca794fa3d8429e9b588a595d1e692b13254b292d2abac2948afc6d57a688b12253aae9ba78b73169655c8bd6c12375396f69193f4b1f2728913945cbe57e3e4e5648a52e49b55da34f14a6197245d234daea74488a7a6c8f5894216e4dd3df214af95252a1367cd3d3e2dc4eafcb9688ada6cbf8b8a5a36b7091a4972c52ae1fc952d2abd6e8e51e9e9b59b34af963576b6ab97b57c23f75316b691d8d5d0bd71d5e9a1f2b307d5657248bbc5ea9e96345614a48bae68e2dd4755cb0be452d59779a37114b5389f29c9b689f36715f5959b1f45cd65a25ed769ed9))
(k 8 14 0x69a3e995649195b3a94a5bcbfa7925acae445cb392b0c479855bced2df71566a653d862e3531876324668925ae91b3b55ba9d3c52aab595cb6455e3e3d56755c975e91f23d537c91b236f52e4c3598f94e8b7d4cc30b9779f34f565b3512468fabaa8868d3c8dd4c54eea6ca3e3a2968f45ca9a36bd2cd8611f52b4452932b324a91a7d72b518629ed15c88ba92b991871d4c54d66b98eb048fa468b93e2fc8dc7da226d4b56c5bc6d66cd28e8b93d598a6d1cef27c92ace9e5244d976b1a9747ac8aeaa35909d2d6baa8d3d7229eacc94c68d35b6bb4905fd75a253d3e234a7a6cc559cf59b29)))))
(br 90
(br 157
(k 7 13 0x89af4aaa92aeaa2a78bb9ba8fa323e5b9ae53cd7a385bc7cc77b0b14f4aeddd4e2f452936a75056e26dae4f4bf52e6eef13529aaabe412c75539a6d11f2a4af6ea1a74d5544acd4f92f4d1b495542caad1d297288fd25354a53daed9c4f49ad466e6b87b1ae912f68e4b8954f54eb30a7b38b7166d72ea2fed3678f9733945fda55da7abf53)
(k 8 14 0x2a2a58b1a48a5a835f59e3a57c5bd06261626697f4d5445457e66d045f8ab6456266d2453d2e9f2b1b23bc89c6571baa9635d1d53d13316d244cbc967b4c76aa2fd13336823d4a599b6353e923e4ef1eaa7a26bd22666acea3370da4ad174a91d1734f44da214fa49a31959891265495e97b52c8e9a2a9d8c59e9e53ef653cd154ec653e9799226a789b2de3b756c8b36697129f4913295aa653e92bd2a64de92b3a895353ca7c8d2baecf4a5a7a1673d6b88f8e7755455d6682d3a958ea71f1516c98b672ce4f55130567370b76c9775f8989eb3eb1d4ca9a97671b337151629b35f8ecd444caed3da252d6353d137294714e6bd3d6729))
(br 108
(br 168
(k 6 11 0x31f4b29e53ee655a973d30b414dcd3aca277a75ed7a2825d5ed6559cd42c7355053b8f88facebd2ce7b530b39b873d56be556ce59cd7336da57e3a2971d16355a7cac95a6ef9)
(br 180
(k 7 12 0x13bafcd4f94acad95baaa8f6714d9da824deabb10d739ea635e9e39ebe34f35b389a9f33b504cf9b0d74ecafacf134aea64ed47948a5476aa16713416838514b8994d9da529ba576f2329aa529b8a7d9e629326317)
(br 186
(k 8 14 0x2a6ed4753109509d4292af945ca7b466252cf9345539d8d145e6e4c44d98acd12a52ac54b95d344de9a254bd5c4b3e169eada964c62e18b375cd4b9584eae49b2549ba96a56889597a68dbc69ce759ee78545ea73d26e9eaf64c5374f6ce4ed373133db889ddc49ed9da27c8c2adf3da99134c4b7d3e57552a62cf4b57d5b2569ed4c45e96ada8e4f6a65dd3895d7d5b15f989ae9dd34afd4ce651d1728e58d729dd7ef6504b1a3b4b51cb7d4ecb35)
(k 8 14 0x13d5555b2a7172ab67131a0a6a9dd7c6ba77470d19e92ba692baad3cad8c2ab773a98b2d4e6a9484adaea7cf6aa14f4ed1d779174d5535e8cd68cf69a35d3b2c505256cda0dbc9ba76948b2d1d4d15f89d4e6a4d51754e8251cada9eef23aaab44c29cf539ed8cb6a7aa093745c8e557224f55544a4626b1326ecd476ca5c52ba7d2c57e8254e7a59d5f9da8e173556a73d51c8ed04a6ceede5354115577aa73db190517ac559555a5e3454d47534a68d19eb36da5363a898b397a68cf69e2cb4128e5f573a99533469f3d16da9a8eafcd6f626b4754c9ad34b2a0b4128e2e69bd3dde688e7a9cf6c626ecd44d1d1179e88bcf54123967b2e9c62e452353e9799))))
(br 72
(br 102
(k 7 15 0x1310b9a092ba69239ee04a7a3e8baee469ea1629929e8fd24c93095f47f565353d4d53b7513669a6a4f6175d0b39af495992b7cd444d6de4c6c633d1f22f3d059266925cb150bba898a7695d35414d53dc09352629ec2eba1eaf9434a49727cacea3b12622574d173414f49edbc85d2f022f34d0f9a68c5a7cc53d1f341ba8b3434adbe6a39f21a59a564f62e33cb17c8719268d26c598b3249325cb16938d)
(br 168
(k 7 11 0x53ca79eb472ce8e8bd7a967a7d2cba97ea5d252314982a9e1325cc36264acef525ae3bc5e9a6f97acdc126f529585315de2933705fb5c97a9c7d4f5e91f17ba4d3d673d15d69d4e9b9136b8d71af49575535e8d75746bd25535989bafd4b7ccec4e9752ea1a44eca44cf54ed1dd896751d5fbd8a15848edd47aa76d335)
(k 8 14 0x15f314d3162b3a964754f619eb4918352e9244d4fa6cac8ed047aa0a2c6baa08c534d0ba6cec324c526d6230cc533eb614ec533eca59d138fcc449a165399e62cd4b2a0a9894b56d5328ea5cac98c5e7a3269a2ca629b66a4c5352929adbc82a27632624c7025254d4c71b4b7292b4eca7ab6a9ace89a97312ce594c5a5d248ba562f6774d2ca62cd6d229689cc4589db2b0bb42ceb350e69194da7cecb9a4659d4f45f626150548f1b3daeb044ee9a44e6a33d1f988a7a960b95fd3ece89cc453a9aa0ceca0a9b2b19e33ce644ecb351de95a2f3dae84acf531535350c94ca325cd743166244d319ada5829d)))
(br 63
(k 8 13 0x1311864d881345ea8e8c93469ebf414a79374a5ea1379123f7598a3ab126f131197a98629c9b1b495a53a513685b7889dbdca1de55216a235d1d44c89a7b631874b1ea619476ba275d2264ad3d7aa3b51c69354ac5fcdc9b17ed730c9aa629bc4c2a32ba7c76d24148fabf1325c35e26a120a5fa7ab32628eaac53e629496b57d4f1eb4795ac6f6c113d3954a2a2bf27a9aaa2c17a89aa6ef517e8ba6f3126f4f618c326ee514258d444ca3294b06269d)
(br 180
(k 8 16 0x4a9129b21c52a3a989e482a2673142414e64c4f2d30765fa2e8511d3d513b7b0a0d255ac44da54874151333a2e8b098ac5862c6266d09b2cc94a94ab2850a26f852fca3a4d174b93b4dd9b2278524d174596c599865794e42d2a5090512b132ce3bc28899ae7289441604899a451e565266e52676f52569bc76de344951a38d12a3d09b39b94988739dd757e3d4d74c62e4ec2be766b84d95f3b20db49aa6e52676f511395a6e394d1126b39d9a44dd7e8b89b2bd273129e9bc74b625285a64a12548289b89e144a441b68d744cd27aa3b6f113bd8adcc5294dd35b38af59a4ca59631736b041a6264d54a7a8672cabf45e62283133d4a7cec339675fa2f31ae87adbc7aafd176089aa94f5a88f5163311ea45e635d0f5b79268bb04da9d)
(k 8 14 0x1874b4148eac513149506de30e962b73d504a0a7b6323294d2f0241591276734352326365aeb04498cf4d8a3b3d6e33da6526be4f6165258acd252a0a62554f5416ba4356f2534b2ca82d75829d0a4d6d3b16262d4e3e54e2e505233d5774ee8e4f50b35d052eaa8d049edce9e54d3b2776745c59e77470f24a5315052b4292951d174f729472aa12b1f45ea629b31506b63d53ba393d65d7759cd751e9f810b38f9291dc5095687a793ba3b9415c579d5c62fc4a9f5175894f45dda45d4728f3b53d275d2ce4ee3ea39294ae9f51608b32628eac48594753d9e23eb72acb34989b2858a525414c51d18b3d58b34a08c5a495553d474ec5ca3264d0462cd702414b130ca3accab728753b45993689a4cb292ab1aeb044a8d1248f9324cf344d3c093d1f33b4d4f22adca5b5414acb32acc334c94a335d60a74db7b)))))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem bundle1 :
    ClosedState 0 238 (0x801000c000000000000000000000000000, 0x1e7210400000000000000000000000000) ∧
    ClosedState 0 238 (0x50004000000000000000000000000000, 0x101010100a1118140010100000000000000000000) :=
  ⟨(br 97
(br 149
(br 134
(k 8 15 0xb716547d667f22c831ce42a6c9f10a73a3e9913e5ba84aa945a987533c999aa462a3432a25145e9a294bb45c26d6a5dd4c50d175dd36ce19f6505ab9cbd5d9b35112754d2250bb49c8812869b1fac87f2d4bd0a1a6bb53317a50aeca6c7e96950b3b7a6626eb367a3e2053194b341fd83a895954ede2f5da2a7512463e1968113b3194afc4294207b4e90a9697b515d848a7497264a18f866d4cb3d3450d659e2865287122224cd294a69231f2b291cb50a6597a09b99a3f6b1db5516ebb4a542a3)
(br 141
(k 7 15 0x43c7d292ca28753aac24b2911aa95396859adca896f2d4a4c1c669a32e9721c50add372a6c1d9e6b6316baa899a3ea88b358dd52112e43b34bf52d67a68cd364b3d466b310bba693729ab7b585faea66a42b7a9d3c4a99ac1a9660cbb9489d59c65966b1162cd9995326eb3d3535a88872c5db45)
(br 155
(k 8 17 0x2724e842dc4bd535da28555679356cd6494c84b2a5299d9ca5a9e33eaab596d52d5553eca4b49d54488a06b99074e972ed162444a14e9733d16ed92a28cb3eb21b25b6cb554f65236e8389d36533bf1734cadc9f1b250b3e6a1b267a650712d5bcce9b831665f8ae4d49b3793e69c5725c4cacca327f061f44f9a69a936a12cd5567cec28529122508a6d66e7334e94d4f529588aca6d9e6cc5c484fa3b6aa598ef4d4b716628c8b119ff0634cacd44a8a4ea788e661429b24e9aacd9f53)
(br 148
(k 8 15 0x2d4a7a7699a92a5d9428ccd998d9594e7a5a761ca5197ed725d67b5949839494ec77d2eae424b4aa74f19b3b9cd549c96ac18a15189cc7ccb3657e21cbf28ece55e964c48cac59b352c25097f58557b1ada9d95798cf427b572ff3b674e2204890b75190ea14294b3353d2c5322c4a19cd14334d9588cb366c22e6a250890b36da57ce75f455d9a9ea96b72cf6b988d960d672fc40b3521a78e72f4cb2868b4d)
(br 162
(k 8 14 0x264b2aa2b52caa112232d3232d0217b5129b8d5c9fc20e9a4c8a3cb8c652a74acb02b8942146812e64228e3228e128932e529ce50d6755e173d14228d3d3f91209b5b9669516e59b3450a8d3b332c2262bdba955584da31b75566922325d2dd23143354c98332ec094b03306e715590a62bd16acba8949554a6cc44ece44ccd44c97b199985a4da6693a712649d973214c45b9a63293b399eac4b8a7aaaa92284b320ca6a7681908bd4ee121cc9d9c94d60d3b9abb45a9355884e60eb1162b34e89f14265a0c65942a31ce4854265ac42752a9099a58acd02214972d489242b3a0e9f5cb3c4d93e5293153498d244f6873b348b5275072e44ea0c566a29ea6dce20435d67b0c24acacea593b51c652116752e9b314297a4f53314658a74419164fae48ba76a6a0542bb)
(br 169
(br 92
(k 5 9 0x99a8c76afcaaac4a8c44aac243f9da67a66444e7a8cd44ed5996a133d2865baa24ee7a5559f21)
(k 8 14 0x121242a12449a96ed924e7796e8913b9a96e93ac4768576c8b73bd358fe0c55d072dc977684ee6aa1c7cacd442ce76accf5624d5b36f1221ed323249176891265b217cbf12e48acd627f1225688b5094628ca117e3e24ea3778a52b4a141aec9a8ef546b228e4e4d4ef2de9f332a23667a5b4cda693b0a538d44564cd294e229692b11671112a56576b5a865a4f52729b3b53e721c4525698f89b2cdce26db2b12c69d8679c6b3511518f9ce545b2910a52ef069dc445651196a726ca866a5b4394f25d94b3d09550cb6129d19a349654cd517394250d6f2fc67d64a4d45b21776917667d6420c974a90e51a845f94959ac48f8fa59d465a394cd3649dbb4b0adaa4d4453e9b3388949848b6cb4b7a975516ec6b06a8d364281))
(br 92
(k 7 13 0x8f9da21426562e5166b5a8a6650d4fcc9512db432b34f526df2d0acafab7e150a65ce7728e54249dc854b3d050a0450a7cb35a9314b5ca48498a42b5396fab0d34be91fb796b0e691a9f1f444e74e8859cf512fa526df1f1cf3d4cdca2b44edbe5a25a9d5456b3510a1d5351495d94fb7a165a1633513358cc5ca545112a3314d56a29b3123f5914d8fd3e4247c44a14a14ee1355)
(k 8 15 0x1312a233d9a7286bd0c27d6a529624cacc4aa85676ccd4486da2d66aed29617eacb6461db2cd3966a9083fb3cbb98d54545114d5b2669cb4d1514e509212e5b290910a52cc67a47cbac450339c98aa28513347d51988e79cad4e5a682fe3e73c9ca8d8c9caa34f23e66aa3319a9494c48ca72ed13967a16567061f531a88afd6466d3e67352ea4e509b29ca5666a40c7f2693150c9ad9c9daccc64d5ce425395d9432735945cbf52cf44d5316c899cc5ca4447d5b531a8935396d34db0899cc422375277659cbb49c939ab931a1a9258d595b467ab2b3cc6a22af23a7cb41cb83ac872d662e2ec8ba9676132b745d072c4e591cf4b593e48d07439314c89b14a5db5c2b6ea4f533579d859c0c9ead2d91b29ca8507af8b5976d729f8741c4393f67c190767cd6de9d))))))))
(br 155
(br 141
(k 7 13 0x28a8f32c59aa25a5174edb28f8a1aa28f9b28bc1afc63a2e2dd35465664d4b14cd1fcfb06cd04ddbd9e8f9b233cd9286a2bb6c247cb126aedae84d966ed3669e28b3b4d6a3213069d9334d96e33e6a4eea30505fe8d168b867ddc8f99f3b0b7c58bd4ca3b47598cf24c66d1d8f4b1a66cad669f064d56d4245a52665d8c5456345a3865d1d1f4ceef67)
(br 157
(k 8 16 0x4849692d58cf496aa2a18914db64b58d352a6b2927a61d5190a3a2fe52ed14a22252a6a54eb2570d665ddc4454a335219a992accf56213ea527452ac6520d7a75ddda5454313f356ce0c96a324653148496a433d58855686a89c44e8ca48a6db22ab594f42b8db210ae37c7490c65da2d6ef464d313669dbc8c9de69e0e52931072d251a4c9d949555ad071465cd0c351a6b59594f69aa1e1c1667bc192269a756227b6d54543222b4a7b356c911242a5ab3694f44896ab976d1c9e9519aaaa24e8b3bcc7b592709332e7aacd46fe39551a6851889242ad4651657090a2c9328c9748ada5e9bc7798e59d1e871f2a62a6a322c9f839172329f659434d4c0a53190df2707393a7d6617c6f25c5ca7d36cf)
(br 161
(k 7 16 0x37a3c63a4c8f99ea31da679b29f11f33cd9ac85ec7ced364cf90921364cf8283896f5317b471fc9d3b476a8eb11623896e3fb6459b3f1641467c86f68b1da6c99e53490b3e8e33ea6143338ba6c459de22cefdf8a6994769b36d5b93e679333649d272769b3093955133f0633e2f4b23e59d9e162bd95c9f151acb3f068b91f2d251ac4acb3e8ecb)
(k 8 17 0x60d1934c588d95dd479a98351ea2cb28eb1a6c58d31a3dec8c8edbba2e2668e28e67ded1925267cd4a3b075165d2c52e6a486a21fd4733c9b28f6b19f7b69d4c2ddde4f51e54d664645193f27306b7093b3b4c1d8932dcd63bee67bb58ef364b516626265244d623c8caccf69d1464f9669396ee5139599ae56706a9a8f51a591140cd91624a9476722e67d653d1b3052d2a293a96927728933644b5455894654d2b674f505cc96b19f531df17d79948c9de5b89556472b3472aa34ba3927a99632dcef4662e7b2c6729274653aa8a444fad6254cd4f6f6d34d827e5ab1c641fc9b9c939a39a141539c1d459733))))
(br 134
(br 165
(k 7 13 0x16a9120561284671426b893a629b46566a7a3e9d0956ba9e8fd445f9334d69e2677529e85266fe2528953cbfb58d72fcafaa34fb0c8c53ea298a6b1b26a9c9652476f24f516c94d48d398f9655bc9ca475147d76514672629d29b5199d0c365519989394a3ecb)
(k 8 16 0x4a99a5fa5a9ad1c4aa0a5f896bfad296a634f2de16a509856949e8e4b527a888b29a9b4d48da4f397688b1729b146cb6791b04894327b5959166bfa3a2ccb8f893d3496a4f4745d351b25aa8a9ca6a98d6496a4f6716a4e8a3ad442a76ce585394d531aca1c2d6a28493a9ca629a93596a8c9ca6a98c15774328e51d51a19519a9da197434d63e5accb948a34155951d4f5dc8c5997e53e7253e5a5154723645977359189cca5a63b51f33c53c87415065cd4f8f88745d1ebb24e96a6c5b96654487ac951829465fa2e87530a1428a14c53a53ca4aa28926d22244b709d48acc26d3a44a959a3648924499122bd324a1236245315d9369d12249d665b94acd20e4ba2e9397a28448a629d5d89152d9c4ec152a16e7b47c8f2ced72a249d314e93196aec969429b2ce4fb2d4733))
(br 140
(br 141
(k 7 12 0x14d57e8647cbd32e973116a5891e8396665845967475f96557e873b15a598cd4a89b32cb3588bca8659d1d7e4c4bf32d43a589ad1d4b50ecf63175ae8b525575968daad447e629ddd69a2c4bf32a889cb6752ecb4f09b3198e254b1458b52f44797eb129ea1aeece2c56745)
(br 162
(k 8 13 0x14753c2f4bf32e8e2e69e973314a45ccd69f0b1962c60e59c9b2eccbbf9a1605514c6ea059d95354e96a952c4cdb0ccc5f8d72ff02126734cca34798b458cf23ce74d8bd4ccb120e4db3ed62aeb1658a6d453112247b24b92c4bd14d96ad5774316a489755653d2fea242ccf2eaacaeec223ccf2ee4227499aa290a4459b3477a86b558cec4cac2395162c5314e931b18cf245312662d4cdd0a62b1266b2d86eb4b)
(k 8 16 0x1314d49ac0c2c64e9aa63431ca19a51a14e5ae888a6cbb9ea6b3313a28e9dc7c9d729214755d11e5dcf50a4c43b65b3b4cd6a13ae51224e9cb35266b5cc933242854d6fab914b5fca7dd66653e7657c1ae166793b8b5f6860fa28e629d2669d93d52ca3a1b96ca26cbb13a485773b13d4ea3f031655353a769774b1de8fc2c4f531a189b42cbb99df428c5dcf66614f5dd17baaff33a592d4f4a8d96761659de0c2aa44bda1e2d0a4cc90cec4ee3ea7d2c2ff4b998b2d66762635d4b6878b266a1e656a2634352c99df66ac728619e5d97558ad4cd1625dc9d219d9650b5a8d355d988ed59476acb3b13a669db4f2d242eaeb1abb479a8acad45456a5654b28dcb650ef6689ddd4e55acd49ad766761163ab8b5a78a316abf2c458b36762c6662b4b2a6a9d135988cb40962b53369729)))
(br 158
(br 92
(k 8 12 0x98ae32d4849d23e50a44819ad2689b7388b26c4dd2d0b4792394b94486de23c648d2bba18bb968326a250cb455e1667c870a47d2972a1494a625445fcc5294e84c546853965a2b56108f224e2b09844b54385976859083f97448531a1a8c9dafe12a523a1b485a788598875184a898eb195a859694734d434ee1229f210e2a69327511f84a152214f4491f3fc2c96a76b172d54446a24c45fab35172888d452215a6d394a695a9190cd481a8650d334d95f51d6155c9692d566af438597555d4324761a5845d0b52e87672c5335d890974730ca4ca245dc8c83a7e7745)
(br 148
(k 6 10 0x135177530d958539a5af62c57665c8c58942b094fa6961284b1abc2c4d542515623b6c25c4a2a84b14c6fe32eaf3b)
(br 162
(k 7 13 0x10316267d0ca1a669b1276b9475fa9e2fec24b565246b2af68648527abc2c395624e4529cf2349d3a24cabc2c98aea4594372ac51e585314858f4b073a5b6725ab12623192d58e2e862c6462752d2a38b998abb5c90a5a91d0d4f8588b2629d42696bb0c2b4a3a0c2a5264c9b0896b5cb35091d2d24ccb5622c4c91332d49d23a88b12ec5f966731ae599dec790ceca899e1cc51a3e1642c4899b4354562cb)
(br 169
(k 8 15 0x13353c50ccfbda2c18e862ce6a699df3b0952b4a1a1a667794362d3b8f85ba8506bb26623f4311735e867f34c9aa3a919a77b4588ea2e96d0cd34cd3624266a5a4d5b24b51d76dbc8ea5a90a4d3347e76545353be9650ca10fead147a1a8ca390e8ba6d768f08b1ee76545768b8bda2d4b2ee462669b266bb162888a5a8cee5a9d26a5b9ca545353be7626e0652cbb25a9b99877a3e6b91ebb0ad28e429a8e25ba2c90a2e96a6e86c7)
(br 78
(k 8 13 0xa1a071f23f3522f33286a5a06544d999cc48391685888b34d954539a59754449f4e57723077cee3e4ce2e1855c51ed69ce52ceca1a66bb968b13957b1cf3b2da458f74b20ebb91dbc2af434ec88a73338b838a628539cd91ae4aa864e1af4b1519d8d7a59762f1b266ab252ac477a0e59cce47610b326cad98a2250885d0c50ede397173bc393148c9da171f0a5389655d66250cb6e209b3c93230cc48fa4493a6aa16b885d449b4d606c7)
(k 8 14 0x17b32c4d91d47e6a18d4d2c5de69cecbd93647d962cc59a9aed2c51f9d898d1d774323a50d35545b28f9774b0fe77a6a52e3e76977231b24e6ea72a5a69ccc40cea4a8f214b219c9ca40d9a1cab1998a5424e585893ced4b24f434cdb215a2cd4b3b4743690b23768a322436539a1a0ea12c49cab5776110b262a1a4c3d90ad90856ca3c42899a4cf2b35285d99f312065ec8448616c95683aa8cbd0e52f642ad0e22dd0b0e36d0e49d9eca1a4e85af6422165d2ce999e4a388a95122864da0e9f17a66a8cb32167693b22d662ec77a4e8b42d12a52069891f40ea2286a6ced0390ab52227ca5136b70e25b9334da4c88a24cf42d32131a1a770910a41d4a9ac845bce45e8ea4cd4a42cb542c7))))))
(br 143
(br 148
(k 7 10 0xa7d44a7a0a669535f966b7292ab8abac6b5cd4b3d269f0b16651c712dea22cb498594765d2c9a871265391b24ec15622dc8754cb35f99a2dd513bd39a5c8c2fd7a486da1326315a5f9c66a8589ca24ad2fcb3939df3b)
(br 141
(k 7 10 0x25e9f3128e4b98f3b064d76422a74f96a664ee734313b838b79273b58d315682ce8f3b58d315fcd438935674a625a7142ee225a7128f0b2c698cd52a166972729ad1c5fa1cff51286a98a788ca7a626512a7b41966b7)
(br 92
(k 7 11 0x12340c918ad99a866b26a4c5359185fcb5211355fa436ba1a2c4d531287215694750d7e534acd1d4349d1215145acf35a7c2ca3a9e4d6462c5215668699aec2fe62a191199d2caca423bd6d577163bd5150c56a9e5fcd4b3b795150d353bea73b)
(br 169
(k 7 11 0x1234cc2e7358194720e67c9c53e5b8ba1a2d4b13525a9adcc8ea6a82ab290ab458a42acd3e862b54f99aec5d6b25b4b3a6a922baa6c86861214452a6bc9c57622909c6a22ed271c4366eab18b5a893a95081baac64ebb46393ad79a85dc9cd75dddf3b)
(k 8 14 0x22ca1b9d0710b45a5c9a8c677a0687176a58a513252dccca19f438389d9ac2650e1d51f0b0ea8b08322d4254522bb56890cec99bbc35e7699d443bc719c92d9085ace732242a3242e5b7afb432e685a66a5b3250d33bec9c41add1249d3528e43d0c59ade9ec705dd754d9c9031ec8b2a30b2ee6a29665296bf22293d3c8597648d4b45ab662272a129a9ca6b110b79ca5b710a62254fb89396ba07510b732a9e21645d652d56cc58e4cd432067b14f9aa630b2064b53185939a1a2c536629cd2c888ef989439c8a8e154f262ad2fe6b3b246a59359d93ba194399aeede9d)))))
(br 152
(br 167
(k 8 13 0x7f13acaafe5c89b72dbcca896bf9ca930cba1a774709723cca5691b2e5362dcef34c77d45264ecad2769b4eccc669510c3215851e5fc439114b96f555363629b212d572324932c4b949e8a5445ca4f456646688735d27aeaa2a2a446b91ed34ec2c6685fad44cb3526136934ec42efe93b344dad56234d6555d3b4eca448a163f8e29a92946cc7258258c2712af5113a63a5335ca843a3d4d55485a6cb72de4ed3a63cd6225d53518f552f44ea4557bf9614a4c793b644a8aca9643d0d06294a1272ad12a43a75ae1b35f5c52913bd793c439aeb99949110ed34d9430ec43a8f6728e8b24243b1c32a7d1ebb)
(br 95
(k 7 13 0x514a2c9c23eca24e925365a658b95ed0ca6aaaaea0649945a49455ed2c555733b28693a965851b2e6764ed4b49e175111e5c9354e8bd32e8a2c28f274b9246a5d15634726a5a9662d4b3b08b78d92d12a3ad344ca9a9dcd53ad924eaba8e9d97b2cd673be9729)
(br 86
(k 7 10 0x52c9da975125a9c8914eccc4eca4589678d88bdfd6794b2c8d96299a5293acc5a997bf97251851a4e4ed72bb1cab1a88295355caec4e972b1a38bb52d0b13a5c9178da6ca5a768dacccb678e54b44ea5b9922e93ebc4e9728da445caf66743)
(k 8 13 0x8f13a6c976d72cccb28a2ed0b478c7274b9267456b89da96712dd66651663350b33cbb2c5022ce3635e522764a696d71475da163651e365ae59d0c85a52ef298859b2365628f09dd46ea50ece4e696d726642aae254b99da22ef19a5ccd7a5a0a2734b4ed1b58acccb6125a88b32b692228549a58bb4a676524932853b095baa9b2d9991b11e77cec5650552f3257d5149ece7791d46d5f545273bd23335997358cb0a533b2534b145baaceac92aa5947336b86ca16516668f2971b16251ca59619f6f0ba31c955a93f0b277511b296ccc639728ea6b4716273aca6c8a136732214e724c99a84d948873d456f4cd0bd7893285a79713a4846794d7135d8e1a57229b2d49e8b731966c8934ecd9328499966ce649debc9e33cd9b693b69d86869b))))
(br 119
(k 8 14 0x5544dd4c479424a6ab3b25aaaac33328e2536b22e464d529858a3ac4bb42c66ca67649ca8ca69628b2924e94cd434e8b392b32d99d24498fe5d9352772dc192d2772148ede48d274b6ca16f57d579dc8428cb944889b995a5fcb4a2ab323859390bd5dc9c9cc8c9dc842fe1659d215dcb6a21428b2c33b17291a429ac2c9aac49a96d4ee5a28e4ebba39271771d4b667430a12cc932429b9d93b2774713aa2d456225b4352c31e425665b3b5d845c8c296425f89d5899b3b52e524ec9ac8c9d93a66a8b29859354e45ea771d16266ca42752a66cb6674f)
(br 147
(k 6 7 0x27e9ebb54c6797660cbb33ec33b0d64ec8b26d9e2cb61515774316150ed628c9f13f619d88f13a9f5d851bb4d72549dd153733)
(k 8 17 0x1551774f25a94d1c94a77452c2a794faace4c8af2415915e69eaaac3331b2668a9d4676a28b19088ecec8b23a8da42bb9c8ed2c4b388b58aee5a9985d8b18da4339162679455dcb53331d0c21d624899e292aaced1b1da5dd3ea21d4ed2eca2b3e8e4b51b998b1286523b43c99ab112266b3c358f64a5168da74516768d89f99aece211648ac48da7456906bb31cd4286a7a36b1286bba8845ac49ca6a4e68691aee8e1274f117230f645d4e5211f6b11ea7c6c4991ebb99b4c2c4c2b4972bd9024a8812549e5a4cf3191681818c8b1176f11ebb24e5a9cc6e9e475214d4a399e499a729a98a29731d1265dc6cb6ca676515354e4498b4aec63a4ccf9ca6b1b27321121172b128d765159f2da193928b3529e254a3566a25368659da72d20a6695351ca6669b))))))))))
(br 93
(br 92
(br 79
(k 6 12 0x4c65b4328c9783a58ea490c23d8ea4a5e73a1853cbd6641d473b13a6893b10c9a9a273a18d15993b51cac4794e4d5924d4b568c8c444b52a6a22d4a9968b128d3b33)
(br 82
(k 7 14 0x519d250d2b37c8c1167b1be462567b1ae6f9792b25b3d10a45e544b67b5f859d4484b526b6f56446afc42cb48fa62a93d88b146afa8e4cc5a3a9ec4691657858b50ad95cb44d947432a4df3b1529687722cb320d2b9193d4ae5e1ae95cbd2337898d15354f52d85ca43885d5847123e96c24c24453a5a84e98531204715489b41cc73244ea5ad742a1c4b65642d294cc56d1e6221361214ad4467b17)
(k 8 13 0x47c459332b52255485243351359ea426f2228493b90895a165a75256a1906874d83aa8ae9256a18e641a1d3a3b497a432927a6f27a49e5683a3e7b0d65a84dcb5092ea1a7550b3c9694348ca38489e986424453a2133d2134d212a7cb51d2561a4874d93d5092d4edd50a1544e9944e9424da168a4b521266919114bea296a8a9d9ab244893a484852433513a50d15920e644cec9ea1aa12134947d9e2572f2133d48491a1dce8d27a8e95d4e89d9688e9849eaba6d9092d12321aa86522cd346c599549ed74918919988fb5ced4bea29d0da46d23210da4453b2d9a836c849d9ce91045146388f66539929918a14b4e7a7a768ab1)))
(br 82
(br 78
(k 8 15 0x3249c90a64d249689242a244e49ec24f20ef3d548d7435136117e0f24389da3ea4ce51ad72fcee24d2d4dac4a2a6a9497525a85a89294b562810d73c8d75197e4bc949394d52d9db5cd3126bfa892d17f4542499ceee224c49a3f291af354b5627114341d094368a125099e859524499a9272768f96448d2f6ba4e848a79da2f490631564e69a267211f4ae763aa2f394f45fcd4e29127a9393d4ad664ed334e44ce773d4d63f112e25bd1b9d8b18ba0a0634990ebf13588a5aa72b828d8e97ced57444519632daf8b310ebf25282a9c4288549a229ba48699aeb311749a6c82a9e6647c9310a49b4c9191799b5d0731)
(br 134
(k 7 14 0xa910a8931a8496a429295499239c8544d84154618490a4b42f4c64750e94aa43a487a2a1509a8843a52a942485b09c4a29916a47696549226722a34574884954a8d155d388a8d1497d250a912125150a5aa5a48a044a65e4aa8a4e52d93a8443a0a308eab2905a8923a3a664265331)
(br 148
(k 8 14 0x2b6579da8e932dc9f42cb0945ad8d7516aa7494232c519ec51a1c3a4e258942939d8612ce50a34a3a3851ced334fc1c7489f4ed4783d2442d234593b698852b65a4ec9d9c6e234c42984599c6c22a4ae9e48b0e256a732d588a732cb13a49da16919cc85a46c750cf49ea6aa4a9e4f61217a44aa4b514240a168a2125aafc48ca36b966a99dcac9d9661533b5187721c38942c723a73498a8ced4f4254920e471f22e2152645cbf24e1210250a168a24cd92671d4d55d5156a25e9ed84544d346eba848bda29c4188a321ce240a155331)
(br 162
(k 8 15 0x26244cb49aa6220c24e4289698988bb899693118516a927a44931a8844a4da632d169113169931a8a5ab507124686245663249198c245ccef4c65a459434c438a2430a86124f507414ef575312568395198c24319de42e628b4884c5d2439c4659a6912850a24ed3163514b56a730efa188b39d474ee0e4d65617f652c48bd6c58ccd5198c6ca184ee43091214494248a2c909432d2124299221271225615490922d23519e9432849f071aaa8650cee0e24561122439c53912253a1662c7085a1a92485d218d050f67393f3b21e0e21c84a5a9acee562a5434b49698c5497f0525a8708530aca58c5e6281)
(br 141
(k 7 13 0x1494e4a48539848d3bce9a1c74a48efa1849a6755284438c749d0e0e222a4a735d55499cd63f3b2a23aaca5889b2591748efe31c58b2c9dafcee29ea5ad539889170e62669b63a4c5465e9daa49dafeaa26c810f25aac4bf2869dc85679696517b514ce3a2dea8d7c5fcee6b31)
(br 64
(k 7 11 0x74d0caacad070bfa8c4484d2441e7699c74778b595cd4ae8cb3090a10a43a7751575525555d8496b3125a749212772d0b59dcd65625687414a195223b515fcee3f5313b27e0e08e9ed7e4d64251cec42c146ba1e3e4ec9097e97a96b32e6598b7adc8c35e464b676a326a8ea5b432a296cce62c7)
(br 99
(br 152
(k 7 13 0x2bea3dcd1f24e5496f5b1619090e5fd3c14f5f51e4651d2651c2c22d665189eacc9ab0e84aa296dcca8a5aa3b785adb4a74248b546c33b1265aa72cc8d756d2fa8891acc9345d2c2fce615156a7b3b518a34b50a5654b4bc8eaa284a5b210e2bf276a34991d5643ca6b2152d16136d72fd0f432b29ea0a5189b20a51a4f322b35b35ea228e5b33)
(k 8 17 0x24d335244996f43126a59430a93c9352a6a296b5c22d66a1943279192f1514b6daacb5d2785832ac29348ca31262e2adc84f23888ea4e979ed1724d224bd52b307196a5e29ec35516f0d756eeaaed4e42476e249d2f4b51d5bc8ed4ea222cc1c24b6d44a7b0d0c4264296a86765d46b911ac952a1d452d99cf43d95528543499434cd3e24c4db16b0d54a10a34fd0e77070d749d49858a490ed71231d9193920e4776a328ab7520e8ea930909317aa4a3a876b9435cc9edbd53b8939486b7512729a9095467aa5a0a5d64243a2e761544996f514b6671f))
(k 6 8 0x9acacef47c8f9a647e671d0d39e95535259f164dcf6562573d8fc248ea9225aa72fe7a49dde4bc5f95ca1d7c9ad265649cd92fe3f3b))))))))
(br 77
(br 157
(k 8 15 0x2844cdaea3a4e1bc7749e5e122959be2e1024ad3d4c49238b4c2d9b3430d195a8d0eb1262a18968b9173784585d1c48531d0ca1a0e95a8d0ec90b52758e4f5193ba2e4f456c650e23c874cd438384c50e839943b90e83ba44393135ca78e2873ba2ed30ee8ba0e915888f13d1741c215d28710774942989dd929311963a8e939476584e98e556533d46463a5331ad9532329e851ab29e97f0ec70c72fd1c37c5c8ca7b27a194513b1795895a8c3bccc6391695d0e0ecf29e9597b10e234a78be87318e6c713da2cad17a18811026f28ab12356608ec72cc6490e7751921524b69d253cf49a89ed0ca1649b32ba9b9c84898a2f5b5c51922f6f4782d4e74329e83a4ca8a5a53ccd8e2c4b51277794e83a044269249a5e73056a49268f0a7a1a66c7a293124cb34ce529f)
(br 152
(k 8 13 0x45d0263d144f9270d23c588a14b59e49b4c93a9e4184edcd4753d2649d2f51896a748f2ca9a96ac712d5899e29d9345a1c2c49946a1839cf2a8a129365d2c398a7add2f167a5a9f73499a624d6616f0b2ca85c5e871b0b32532f45cc622e93b3c9f292aaa8ab28bfd34cfa8dcc6caa2b7d0c4a56ea3b589d5142853b4328e172b20a12db3a2e7731d0225a9d3a84eb5d4749c93b3c5999e31c5d6251c6394f0b25b176488c9dcc709d23e2eb11173bb25264149525a6525ae90acdaeb667caca396bada9d6e364b50d92d6ea7918e94d4486a5247926d312a9ecb53f33)
(k 8 13 0x53c69d4c96893698934b5358dd0ca197328d4365d2cb38b7a78e9a18d354463cb6325d45b94f5134e7b332868589d25666469434cc48935ac89d4b68b0b14b4ce7a52e32a1a571709dac9298e93d4ae8b2f5892f54c96d0c515594eccc566a65189d13a86cb72628d33adcad6ed721a4369654da617e4ac35074a44acbe3625a97a533d8584ea0e54e2e43b3c43b2428d0aa292ab71669f95c24286cfa99171358693a2b29ab3d17a2dac678d92b2baa9645c87b3b3eca21a42a5a6cb3cb7a88b7add4e5645c3a9434ac752c4be28511378fecf2a24eadc5d4f236549446a269a7e662673d0a14e8a1a2cae1727)))
(br 67
(br 107
(k 7 12 0x85254ad2745693a8d122988e24c41c4ab4521552185314454ebd2562630d205524a481568614c498a053ab729e8eab2488d923e95d4d0248d0b4b51e4753194840a443d8aa0f69190dd454865155235108928c95369532da292312b42e8aac90b98d249c8963da4651cec8c91997a52526628ba4c54eb25368a516632d13948ab298c7d3ab1)
(br 132
(k 7 12 0x9da9cbf1455397e69a174311e46d4e5fc3417a4fd0d1e4ed1b59d4f27a6895b435397f310a32a4ad4292a236ad15aa3ba854cee3a28d43a490b46d071f25a5850247a524ea8a698a92763646d2928654d16770728aaa8bd4a90a2156521a98d155524955c08a2af51f4b6cf2b)
(br 152
(k 7 14 0xd32a23c916c70bfa885ecada645d1495c3422ebf23d6220d5224d5a53c6c6493e678d25753988a3e47c8349a7425a54a7c4f9625ed0d1e25a549dc8b27c3b9164fd3c5ed0d4e5fa1650ca395847d3c48d3ea722eafcac91d0da72714f9d8bf0c79d9a68fa1a9629e371d)
(k 8 13 0x27abf1d29ed3c52e1a27d1f0717e5391e13a96a7c8b83d0c516b6b984fa3d4656ca4dcd535f92354ca353839d4ca38f831d1e5f89f53d145f91e53d8553a1cec1cc8328e3f0b11a27d4e48d53a7a0e22c47a7e86d326a27ca728c519ce8a25a9ad4c3b686b39d345408e72b75345e1a16e42b4c8fd4c83276a9d0ca34ecaca297e434a720c8f2a22fcf245e7ca88852d4f29691727a19bb11f4b66cb1a789ac348f31e3e514bf2e74f173a9c7c5394531d7e2ea7918f514b51f439d9072774f14e4191f4369850cc63bace50d170715253c36371d))))
(br 72
(br 142
(k 7 15 0x551e50951966d3943b7ceca1a3ea7c8c2d4f215a852d488a9a569542b4aa5a9e6a3331233d828e873b232c74fa2e8f05ed4442ad64616b23a5879544d399c348fa9e1e55199874d0c6394f1f53e7619f4353da7530b36896a23d621c446677756254da88b53444aaf439902b16993b324bd17a67b46124ec44a7c4f9cea72cc47902b145d14a1a62a796624d6a262935694e12707262b3a0e7745d631b)
(br 132
(k 7 14 0x10d46c8f242b291b4352aa2a0aa10894f60a42ab4a911ea2a1aa32460e273508a2c2ce75395f41d3a28b2328b0b51b249da36a9a8a4eb3c28ceaaa85095485a2a0a8d039a1a839d5055092f48505549535150d5195a4153a9320e12b234bca7cc4a7cae8a31c90d151e48d2b869234ad3a9f)
(br 152
(k 8 13 0x3248bac42433d9d8e6a7a7c5a8a19df3927b210ead93c8ad2f4a6aaa852d43aaba5a9e45199e499924f956a22cc9ac8d4345b1c5390a22eb15aaca29c85151baa5424ea258ad45897f65a688bac469b3c63a2e73a4eaa324b19ac6c33ef22048f589579e8c929a811465993ec723ea25453d12347af44f4e624d02b133da633c8bac63624ccf27cbd17a39d2ab145d145494646d92364a6a0b511356caa27934c8b4f9052fca349c34a8a72a291747d1115a8ba4d6246c3b9273320ca2cac99a371f6792b4eca4a768b9dcaea731124d3e9d)
(k 8 15 0x1174ed4348d212d6ea790b367a5e4f9a79da4685d4491a168b1493b9ce42e3e889352d44693e9da473927691a175163a74277212669dcd63e275114842cd022fd3b3595d4c5893d6889da7ccf39d054d6a228447af48d33cb1699513453a5247713e67a844aaf4e745d14292a128d7a29323469332a29aa93234ad3f0d05995a73a986f47a8a8689d2f51a13aed499511e4a8a2290a041ccde8f0e64650224c8123caa46455a8d1437a3e1674549a7562d7))))
(br 107
(br 91
(k 7 11 0x1428514642d5535242849b248535a9a04205514c5530d0ad499122a4b12b44190939902a1aa92352e0a2da98aa4a19aca4214544ca40a4c9ea5e94a1b2d54890a4d2d5889ea4282a5e8520b292128150d144b67aa185725a6d126a9a87498585acee45b4c2c4e629a7322da75350c428852aa8e565249ed7c23e733bc152925b1791840d35174a4a728aaca62a322e94a4e669d)
(k 8 13 0x10a4ed234bd12a70de1066f0ca4298d1245aa4484ea4e5218286f15505a2a8445cae3d91e86a8a951025693a22c9d50891a5f514457a8d08ba3c8342885a2a6a4352a4d4811073aa6a734a49ad15424a55a12aa8a04a14e8b3a5f2d1454a4c23cc2494a8b2121ab3252ad13123d29436aa23d534350a4f52f0ca42c868aa95ea4c9a9524c6425444a9132d484499e454a4281a9848d53510ea4c60a792a72d478a94b58110549c75319483b9121dc899490293044a4cab511424a9522a6a321065224953688f54cb68a2535112b2d26b592924e6764e54245c83ca5194987b23e5b4528a4a89aa851e4ec9ccbd1749cc53ab1))
(k 8 14 0x9eaa48927450e3e9e8ad276630511e4151a448794155a4e9d45389323d055693d595055493a85064a9e76a78be46d5340864a4c9f47931444812fd3a9527a8393d41c699678b2585e92a4c50aa9274be2c33d41c53cae764849ea54bfa7d1423d3e4990d324d151875448a3468e742c91a16bd17a68a8cb311ea2a1a9f4a89ed1490a5e51a7ab2aaa750b72e8ea46c146493e41d26514498677224c9fb5879155029512a97a0a2045d5b99246a154215c6f234cf24c42a0ab7568958ae83b24cf2fd3a73)))))))
(br 105
(br 91
(br 149
(br 167
(k 5 9 0x2c6ae3a521b595bafaa7292be6251ba9bb4c490220692554a19a8a12f4a2d26630b2a733)
(br 147
(k 6 10 0xa6a8b0b084a9d376794585d945394d2f61667d44b0ab2b2abe536d657d37a9d6c214a14ecf45259a5297333)
(k 8 14 0xd6276628db348da62a50852ea1a5654544ae44a88118d325093a4c48110a6b0d640a627f5388518c7f5187f3b440ac440a2413529a2ab24a49998a74ee274acaaea9ab70b1724ecf4a4ca516d727a4c54a42ca7849512633d5c8ed2b3510b13368b0b14a565722159b3dc5835c2cb12247f10aa7135524ee4d65a42a74a29ca9a90aa16b9cca88a12168a54d3796898a9277214a12d72d4e8a490b2911135ae6266629d204216522167a73668cd51422d3b31529911cc89135bd8a12e91222c831dca739c2c9e9a72268bb32628ca6a33d335465b6b31240d4c4d6a29ec8d7214e731539eae49499e8184d8c40a1a4e8bd2865256c1debea9d94a2c2d3d4a59a1fc4ec2cbf20c969421cd0aa75289aa8ab12748926258d44aab3c4c54a4c6aa68cf45ea9250ca57214f3d3b450ca4a2b3e1287)))
(k 8 13 0x131524bdcdc94aa25457f2350c5fa9e53d3726f6ba989396737999ec8c93324f5754e7a095274ef339894754d7e26ab9274b1ae6b7949c5e8d7b2629f54e9f0b2aea393d17aa4cc69e13d53d3e4653ca7cf50d14e3f99ea3af6486d737a995345d2148cc1aa691e2c76a8e67dae868b2f64f9451164fcf44fd264e2fe8e173312533da7858d4453d1c546af29172a2a524a54574d250d0a75993e88945b29452e6933d918872e4589da5b1474f5726ba2e8653c21a9e9ddae0ef235c9aca789d93a6e7b99896a73491170d28aac8b2ca4d1a7cf435cf635cb945cdea75b29e17e59d6c9097e59d3d439894353c539524eae63225e58a4276aa27353e6f1b))
(br 92
(br 103
(k 7 12 0x4296a51d81a2a6a4d26a3728a9aca4849524892b4f533551023a96a42e6a242b521481a333531a58912a8d170216a7508126a14aca8f45cb85a9d48524251e63452c693a7735b5843ad54526f35948872348126222d1443ad53521a4ee5651e7a75aaa9cc0ad61b49a4bd6b4a4c0ad7754284485e41a3b2d5253ba28a3a6e3b9541dcf64091a43a145665a88a7675aa91128aa14ee6a9b)
(k 8 13 0x729855128e91cf4b797e48e5b290b52a35594a24515359e9494ed2d9487b99a745356a2d6aa2d68a1514ecc53d9a895cbd4748c49cd61f4e6572469aa1d4e262a727643a4f2b51c2c458959cc7f22e7a4b65209996a7642ca5121a238a6a2c33b9892d546233d2929da5b2925e51ccd3a24297cad311474c65b3d2622a67abf28e16a5132294a385af40e6a728c8b8589111917c774889ec8cfeb30fe2457e8b127ada5e85a76a313d4cd298b93797a6cf626497a6c1de46a337873264c0aaa910e69d1227292d44445c0c919dc92a703bd6d434ae4644a8c1d48e4ee9e44a6d0eb1))
(br 94
(k 7 12 0x11b12b3711e9bb5ca3d3ca88a14854a6bd145992651cecada8f2702467a73a2849b5d1d9ba36b10a19ce8a4ae1a8d9071de6ecf0a50a132d2673a282fd27318d94546449cc51f0b11d0938da1a47cc52226e86a4c8f6b83291e9342d4b330a139848526b113d4bd2149aa4a28eaa16b88f28c35eb641a4d0e484a10eb0b2aa868cb479164f53e891212859635cef2fc909428fad9071948f41a4d4b29)
(br 90
(br 82
(k 7 12 0xba9ccb4556768ec449da4c45d9554ca3a2a4e5252b127379dbb44e93b9ba3626f3b5393776d1c318ea27c26cca4ea4e2e4c9319dccc24e0e4761a4cc4fcee6e46d334ee624c442d1453cee572909d4a490d16560fabf13a83252a717ea7a3e630b)
(k 8 12 0x28c9ba4c439313bd432673749ac44a6768590b4cc42ca6569f13153d2b85a661dc8920e5247a6424e6e2c68e8589926e9f9990b4cc4dcee4de3295b3c539264e9339b8cba2ac413abf23e1699a66629114e27e662649f948275474993f3313f29988871bca3a669487729d174ddda9308f76a6694a6429e529f9da6c539461ed36244216568728c48acd9e12998a9f0b292a1a6f3b1374890b43cac53a669b4f84a57e47a1c47a443988f769129b4cc9c5490e4893728a9ba3747236a9919a2d444dd264dccc49ca5624dca8ac448ccc4d90f294c899a6c99a533b4f849c6c9bced9f1d))
(br 88
(br 78
(k 7 13 0x22c3da8e9ba2eb327c1350e9b11727d9a42e4e42c5fc8e622473181931ab84dd9e99a6c9f28e767728a9a9391c54a26e063348b99e9b3bcb44bd36ac96154d379389ea95359d9390b32fe9ae525a9ea953598c4485a765294f4e66226ca538848cc5324ec999f41de669b66a4c2729aa529b9da6226e4ea1)
(br 148
(k 7 11 0x126a91e446accbf08953889518894ed2d112409dd3e0f2a7262359dc35a2526cd25a50a5e1be2e1dccb284f651d3526250ccd2b4f8748d6989949d9cc8149a6c4d957524ee62c6b56c9aa6e5a136cd499428706745d393c93154a424c52b4dc9ca4254b2e762b6571cd260e29ccdc38a733d96942a5)
(br 141
(k 6 10 0x13750c62e8ea8d24a1a9208754cb4936689152d1466a3b4f0efa4947a1a3251d5133e6f3b0914da4629e7610e9b22296a7650a9d9e294bf12252a9e1623a52aa49a92a52a46a331)
(k 8 14 0x988a59aaa48591da8a8e29e9dd45476595151d6667c8426c9398a56cd08b8392d4865623a4b5219d89b66cf50727666cace75313e498cb1dc932426d0eee55182dcb4cb1dc9319a6d09b1dc6e31b94fe2728d22444b343d84d44a6c2cc9f1b8c67d06f448f63ea955248d0b2175717e59937032d73b2165fa4c4999a9d9478eb2ca5488cf4849893b9e96667b943da7a678774ed6665a44858452967acd39826e5a909b46b895cec935553633d0e4c54aa9232248cb2765dba867cc5d246531a6a445366253656cd40d1424dae27c9aa4d9a33cbf4884fcec4f917175284dc5c45d434ed964ed452959a9326697829666a1a6d2b8b8669a3474f6769f25a26e762769f3bb3cca2769325e3a8a4d46769f09327e6619a52cec9ba3c5c989221dd9acf408b31264ae2e4fcf497aa751023a6c2da22a713e779db3ce737))))
(k 8 12 0x1032744987b22f2b29295a6f3b7689b9e4a928a9ba9c95a767a2468dcb44ad2d43cec484713c912939484eea2948934ecc445e8a4ea532b0934e9534796194cf616a5252988fe3c92242d461030928c4a6124a672792454a096a065752bb44c54e40d2d35c2d524c443a5f27126a328a829319aaa422249cf52b1273185a36a54ea64308ea3f8a9378a3cecc6539330f72f0c635cf7231364587f3d8c7174e84a62e9d0c635c378ff171dcf6ed4683d8c6a52849ea56a70f648d2f45d4a48a753250d234cc0e7232dd6c0ef459ea6694ced2b142ed2664f5291024894b339da569d4f8811028da44399028d26e4ee5286a3642442a4502a91374a676206568d896a232726288c5c989dd364ed272063bcc5229d22e9ba621ec9f93895a051b8491b48a859eb3))))))
(br 101
(br 77
(br 90
(k 7 11 0x6c893998285273b4bd1794847a5250cc52b85a94586625863225e8bcc45393348ced1d8d95f23b4d2573b45e8a2a32f267179b89328c9ccce52b1145a889791e4bcee83a4e666c88da769322e97ccca39491b4a48f51c1d662c723647a8a94c5e1699)
(br 86
(k 7 9 0x16d242a72431913167a6658cac50d3b4cd4e2629927e16c721633c6f9d833ec73126234a33433188b8773990331465271b1628b858d0d334f9314ed9e50cd70e731285273712f989ae418cf3987f2152642d461bc9f24e6729)
(k 8 14 0x999334ccbc988a3cc54b0b098a968e26a793644c4f242a965e931264c4938594742c52cf6862950b4be0699a7c2669f538a5448a3a5ea72a29da37291054653d4cc2c8da5a4b53d4f9311954b33498434a38ed0c9dccc97b641f50286a36a711f0b23a8388f99a4d92a9031a6431a96161cc833d92f0ca39a9526bf11d549314ad9a5448b90848891b19546712290d443fcb49089e99d9a22d227323aa8a5a4588bcc71658d2d22cda50a068a26aa89f49dd0c9799e8b9cc5365e28c9350e768ba066e2773d4643a94a9acc41ece998a33612764ce2f371314f65a2a6422672d6688b955234547867cc467a16b19cc859ce8bd0c8ba1645e773309e5ecc62630b4ec99cbcee2a4918ba4e364147922c669cc83a3a477269308da5acd3c8fe24d533321695a8e52b1)))
(br 132
(k 8 13 0x94a36ad0a39d97353c5158ea709352afca48a3a697fa7ab66217f45958ad2fc529324f94656d26c723c4c57a5fd167b0b2362ce9691899294bf25267ab4e213e09149afd4a5554d568d1584ad51cc4aaa8b2b11f63a8b3d85d4486a6e839235391222466a56a79e8a8c8cbdaa24495153cee3e24c7d10291678a6a8a5ccada8893a7cc4a2cac4994aa298e28d1f3d85aa426e939d8528e23fa4c9f6c849b1d2b3565172abf9473185861d5b14f2f5292facb1c5e97e39d2f53d167b43)
(br 82
(br 133
(k 7 12 0x58e868f8b194cf41ec97152939e9029491ed729228ec78fa565fd1f2878b58496ca67b3b1464f867243510854ccb54e2fc5f94e3b9433d4987936551484a9206c22d463ac3514b51e25ca715a9314e58d74a4cb44ccd6360a9ae9b36346c54d4653312922c65653d612fca312dca8eea712251ac6622fc147214c5515e97e930916397ea714648ac67b45)
(br 154
(k 7 11 0x2d445c8d2f1529f13d91a5e4ed3e4f52946a9c223315851e2769f4be6e8d93326347a2a52b125e3660a1c4ea23e655848f1b2b191fa8a5b3710732ac31b20f459d8911c4a94c854cc4a128b23262a2d1e5293)
(k 8 13 0xb32b43cca4a39ce31e471f0a335d1d8fa24b109149a464bc9bd1d624dd316c8b113e47a8aa79e8a3a4e3e2b4639131f0f2b138d0c90aa208852b09374a51b98839ea24e65a8da3c4b4812ba669f1172f95b51d1f9da2d6218c9520c8da1a7713347ce24bd23365333bb1c46d3758886d45439990d9483892b3b8f9941c521184ca3952d1339da47519e8d94a5333ba3d261473b4144dd474708b4b51e28e6f3d08f49ccc9e96ad924646e771f1163e851ced238f93d47ca512a911b1e4911ccee4789bcbd464f545475162a4ad6c9291375167694d4423d6290aa49e87358a666cd0d2617c91d3cd70919193e9798c475b24de8e4e51d8fa66335215153723e7b3b13348f1a6bca54e334bf1cc63a5231c734993e79063a4c9f94a8c3295146d1e518814858e5faa5128d)))
(br 72
(k 8 17 0x24c2d4ad8da641e54e3653359a7c19e6e4f68a48cb324c8f8dac439d175893253d3b4f828ca949af41e6a245a644654e9f638334bfb294b3a965a885fa328f1d5635d13b1274f858a7a4d5248c91a4ea35508149867a56fa2bb19889934d1234c99e1b52358cd6360b15ad744ca674d5545899e1d4b54ccd66e1fc8d91999a4c39a36cf11b67932a711e1cccea89164cd518dac68a24ca786cc4276729169f539335f5265a55748472d2c6cd0d339b839b3c998ce4f4cf45a9cba93d339162eb3da8ac68a24ca7868d915a4dd66cf126a7046a9c8b67a2e3793549ac6371d2168b848d628f378b13d897a2f3714e54473205634543526d7)
(br 107
(k 7 11 0x4dc27a8f4352a429379aa8aa914549a5e9182a5269bcee3e08f5167697a4e6623497152931428f14254d161625ea994af448d0b246bd5392d262bd5486329c4bd1748d52935992f48d172529ba4d5a992a20a94994e51ced2f9b8a8d94af931a8d54519533594896a4c545372732920526a91267f2524bd26a3a2837d0c81c8c4cd23549473b0a2cb47954c5d1eb1)
(k 8 14 0x1cd4f23683a3e868e351162265b22259e8f88dd8c499cd4f3f8e3430b1909b28d071678fe17f314844fa054e4491b57c51a628fd4447cca5f9134358aa45389daa447ad5633516353d525691a24d2312d98c2c49a46bf25a4b57ea310212b2d98aa44d5334a51f0975b6370b9887f42d0242e22b51315392e49ab53211146a9cb32420f272cc52194a6e40ab53e46ca311b5388126e5551a3485946890659b832d8d2d9486553d3b40a7c4ec659ba5229c8c95c658d8a298c77398338ff1f40a4c28b3b28b753391f465614dd293c93153d3b4dd290ca5ad165a47d198da3d62cd))))))
(br 89
(br 149
(br 79
(k 7 12 0x48a12bd252409624cc6b1ed3a4f54ed1145938a2a42912757249e1217240a447f102854db3c1d449c8d40a74b1ad840c9c9b4d6ca205371230d6c93549d6f163614dd452e67a29e93d7c58d274ec5e66136d9214c0a8b494ee52cd)
(br 103
(k 8 15 0x43441a04a31024184098c9a9344d662409e5293da369d1028d262a29594c545c58b5334aaa6b3121a5ad16c65d4b551535243539397b2d676b928ab189ad1453a2e9d988b512c8894598d8d722e6760f645a74a2a049aa8ab993a44a895254436757c5932a9259655148d3164caa4acb06a9a5f51b195393a770913299abe97909a99592525ca1b3125eafcedce394ad2e64a6fe3b840c452d21477669735f109dbd4c2595b2f5b94954cbdcee6e28b534e42b2644293a45adc4eec659555b9aa76d4649ed0e2e22e63296b39ceafa2e7b26eb3945a8a66add4c9bcee4e9b)
(br 91
(k 8 15 0x53da755d270e72310a5e97eed1362529bcf54a2529bcf54d4288546c734346b99a81aa8cd2949b9ab6494902a2a625164e5c88123e8d1029766ac4132d6cf51f4cc9a4f51f4ccf2528a147e5225b5f524584b946e22968b128a52cc62ea9ccd2947d9a4d499a929494a429114c66acd6c8a529a94d2452a657e9d10dac93398851dbd37978a39188ba995951435a624bc58b913acd1728499bb30bd2650a45b5ce6246a9a5ed75145c92f6bcc4a9a5f092be31a9a53652cdb18952c4cd246afc869e2750d1026cd4e4ea7)
(k 7 13 0x1570d137abf5b0cd345626b47c4691913abea72c6274d96b93bab8b1358772feb6136673f825a76d1538adaf44bb44df2f11a4d55f3f8c60feb93789aabed70b96b9beae234a92be9798d4f231b257d273a479234994e8acd7d1949d622e4d13784cd9a5fa742953a8d1a29927a949456897eb131c5c274a715b4dac5a22e57ae7))))
(br 141
(br 73
(k 7 12 0xca47af4b52c42a59e5f89d284993ec2426f35466ee20423b191950e7658ca3aa691d3d6e4c53747d1958b34a7a764785d51d90a0a97ced8e1c47729e2fa76652768f2759a47d7ea51320ca3bced4a3651f5f83ba32b16693b4242a9dc9b8eead4659e25d7a910b1338ee4ed174bc8b8ea72a944cd2974a0a56d3797a658e5fc4c6871712263cdc8c919ada6e776788529299a756e2dd7e9b)
(k 8 14 0x2c4bd13a4693258c5c6c93a46932345625e85eac65e234992f4b1919bc19a5c9a3334e94e8f897ae4d12fd32274993b51a0ce3bafc4eb449ba32cd5888d4654f1cc8cced7a7b15114f359889acbd5386852eee7729e3226ca924259697771da51563a8cbc4894b8497266d1c51cf26a4d9c09a252eab3b9b88ba6d632129888d2a551b18e67b54eb626266a44a5ae63e1cc4d8cc45d366354c9ba2e4653722ca7a3cee86cf0fe4b8ef17f374651f172848dec6484bf4bcad9de86a872313a6323f5311a509194e9ece61fc99e6c6315b669735f23a1ed9a5cd1c274a798a8686c8c86d4e9e13cad13ae50796bc9e276da394ca6354c99898a745e4c519729ed36b7))
(br 145
(br 157
(k 7 15 0x19a5c97eef09d5293258aa535066a35d25cc66973612b4bf77d2454a6aa494718c9327ddf4f1a22e4bd2fdda13a5cdbd61515626cd0c24d8ea2879484a35851150cbd286d12fd4a24c9d515296b8a3a667b3649328ea7252a2ac4b0a8a94a7d9a14a9d19ab115273a9c9f5ccf43d9ce49839e6a9ca86c72e6de4e6531f)
(br 69
(k 6 10 0x9aa3aa2a4ec713ad123a7d1271b28fafcc7344f631cbd49a4450eb6a5943869293666309146909272dc6f5e9a2b9)
(br 165
(k 7 13 0x53dce2c49d4fccd4747ca78776b9435f97a27cb166a4c27b6316327ad8d92c4b0aeaabc3466ba4639225c99b3da782156e932622e67a7f6b94f17e2f24e6b9fdde11155d6f4f1395bb5e3e7b15d5d46bd45096c866dd45cd44e5589da1ae2de9ecd2f4c74996c2b6521e4aba3f294e89eb5d6313b2727c2b53a94a8ab16684eadcb1212995f89d6888f9eccd345726b)
(k 8 14 0x2c25c98f3143431e6231d9a5ca4f3d2febf1da18f5f54e7ad705fd253da9abeef0e62e6c654daf1f1623894f2fcfe4cc8bac5295b8cd2fd522c45b97f49748a4ca4a3a92d92c2ba94697ccced8685fd1527244398ea8b93994b343f91a1ccb0ca56ed7146335212a54e7692758ae67a293610c75b545565ae364bd93cf439a674f2fdde2e4d78f82450947d1455e9f0d4a4147296badc3aa2e13f4f2b4a4cf652cd212769621bdae66ae47692653b1c53962d12d886a3e772b4a2a533d22e9493e275454a562cd1453356e49afc48b444a67a2c59a68ae4d75b))))
(br 153
(br 157
(k 7 14 0x1512529cc9c9489327e9eef0a53b4cf29c5094a93638a53453a2952d2f4d13351e544efa2877cb5355ccf431d452e6eab09de24dae17375a78639a29b334a2ae6b7190d1478466de9314ea5638e929ec229c9d5c97f94cc41da9ca948d3d92612a6bcd435e6b4d5fd11a988cdd563396df1f)
(br 173
(k 7 11 0x15f27d2f45ce716e73b1e8ba5e5b2be979754e52fbb9aea7d2caca9e26c912968a57d174bd9a45d2f6b8cd25ed70e95b89bcc59e97a6cbba9e6b96c379b2ce7389b464ef13b278b88b919ac8b7a2a6c4da1a8ca7b2716e73d3ebe33486c9e5e7b09ba2ecf4d91748a8a16f772c7174bd9a287174bdae930e5939273d9595145bc9d3753)
(k 8 13 0x1513944bd8e68a9468a4e13a9bb3e62910e52a67a49d6797ae4a78aa4dc55b185b93f27465294bd3a51c9ed9d3772b34a89caaca62a2866972cf39c98a8a4bc589d395515cc9ba62a2d9eee14a5b16e4f91f2de0c246322768a9792c2c59a59d3747d9e5e9b27b26f539384b0fa2f5225cb9c4f96e2dcf75fa784b54c8ca528ba5ea9a4daf4b072994e95b9434dd9e195af2453e0ca74adc564919bb3c4dd9e9f2586c8ed274ca74adc3a56f2f19a9f1af27888c9c54c75313296750dd244522cf318b9d1c63acf271dca8cdc334d9a387767a7c3bc4e9b34faf86cd3c88cde8eb70752453acd89da5c5c8c8bdcf519b3cbcf64dd174bc7793da793d1ee6eb7a98772a65cd4397a2ec70813c90a35d314eadca2a3a98b3d269b)))
(k 8 15 0x4dec62e4cda7d1d5f2ce9bcbc258d13793e17268ac4ed364f612fbdb1cbf49a6c14f43679368b25e4c5ce1233113aa2b348ca7aa1a3eb96789eb353e5148108366a7497a8ec722e8f49d2c66972739214b5378babe1731918f631729b1274fa3d6c68817b473d9264fd3d5b13f4347849d0c5ad6d4f093a7e9d8b639a709fa7a876f5c8a1a6a54cc427d733d19f19b09192ca4fab65f9af3da28ed3644fe2c29cf64993e9925e8cd266f3b)))))
(br 81
(br 145
(br 149
(k 7 11 0x28a4b1cc3d87b398b93349125a9c47d9a47d3d4a57252adc39e7ca2aae4bc630a95c99a7b538b9295095bd8c5657229e8a848b9425a264872a125b14e8566a1c9490743929ab94f3b1452b4a9648a54a4778fe7b5c87b5f91110d4c886a66af1f13b3d2ae55cee50ca56ed7)
(br 157
(k 7 11 0x99b1d2915da295123450962a994d6c468b193929549739ad84a2935b0a5274d246bcc4668b96b88d172a9538a8a6a935fcf431c8da88b6aa3292e5525cca8ab36f4a66b1f0bd2fd1647ca71263b16f8f94e8b63817b3d47ac53f43)
(br 69
(k 6 9 0x5f98f0929429e3a98a129114e4f8debb8a7b1ae424c8d848b116331425222f4c752877ae67b1bd725f23a3bd4a2f5222f47521477a95355cc9c688b941c859de3e2b4d1778adaf4d142d4e87)
(k 8 13 0x21a98eddae7740c9f09d5b99a6897eef2525f8d749dde18e5f1ccabb5e3e7b14e29ddeb185bafc5bbbce647ca719aef4387f234a9adc5c93d5bbbdae2fc86d4c4e94ec727c5087e2fceeef9382649f5cca41d57a649455cbb4479ae93152489273c866a1cd716f2796a12a724e27e861e5deb12d87d244b916e731df271624993d47c9ebbd6ed735d6c40cc7988b99e8a2a94a4a7ab9335de4c498ab2b927acd8f847d6ca707e4997b4717c9ec9d7e15ca716e23d8e732ae5386f6397c4997a6888f97c8f63a1e870b20e7398e2fcefbb863afcef41ec641c63c7c318f6ef50cbe13eef17abf163439389cc7c3c93aef23e85d0d0e2145b0b6a9adc768a19495747ca140d627b2a663a4daf4b))))
(br 133
(br 147
(k 7 11 0x2ca96cf463b4631ec7310c7112b2d9e7a22cc713a96d9e62a715a688e625ad1478d114abd25acd948b12dcb54e8ed28ea594c399135b63896a7aa54d4b55cc7c318913d96e988914c4e9a49494b4bd9eafc668b75f8bd39ac24d4b527a9aa957216ad13249ab34bf4e92d17b6b17a631315ea968b2b)
(br 152
(k 8 15 0x11f25ea5d9c6390ea5a8e16a9b29e775b10e5154e59d2f2b09b16177a3f8ba3a5e10eefa58a714e8725e9bad8b0d6e7656cd12f4972b6a7136b795e8c4896aa295d3c97552d5d516123625355aa4ae45f94d95d165a52ca5a775d5145ca8b2d4ee4c39aca5a8bd31d4b7786694b2916ab916a9d8f8a298f474bd3b5391f2b6932f57e344bd25c508c9c3b2ea713d539624e8852f4a1d3945cbadc4394e5176284d9e57630b527aa55c84f91677adca7162a8e04632968a142b74e89d93bb2afc39a6c5e93249a9d8e324bd17a5c9371928a27d8f2d47d0c5365a26c2e65a33c994ed9d4e2f45c95f52cb68625c4ea9c5296f4dade5733)
(k 8 16 0x27cd10eac92fcab89e8e240a165a0eeb110ad12463e47d3d8891f4984aeea55256e526a94a74aaa863467a5c68f2db68b2cd53d18ea9cb49ea6a47e5a9dacb342e54d96a922e468d4d2fa18d12b4b731c63a3c9d0a93fae4479732115b6391e4e9732d15b5fa872f0fea5a5f299e8bd2e529274b08bda9d0c5e97f4995c24a492d266a1ae63256cef0a596a5f43242bf9e83993ebd13a2aab196b341cc634a57b0917aa595d144bd299ea324852f4a5494654e4bd1928e4658e9b1925ea5a26e328fa1894cf4225659ed6c4868f435f8cd26c334bd3bd5c569552874e34509336aea7959772b6c727529252cd26ad39125aae429ab65dd0e4b98ea3a963f3b)))
(k 7 13 0x474cd2e4d723e6b9ec33f1633c932f94347d0e6bd2c4b68a988e62a48d52c7b439af5b1722f9ae2e50e8b13e67c8797cac46952968b98c82e632a7ad8b14b51907d8e99a5ca9c768bd58a3e865f93d193336b8a3a7ab19b8b9344bd13a53cf4ed33e573b121464adcc5624b53a5384b93a7694f3b3d8ed13b4713a7f0d19da9d0e4c5374ae5e9b)))
(br 77
(br 129
(k 8 14 0x43a74465313d90e47531499074dd3152896a4d32a910b3190b43ab424e6685ad44e9022749bc5c48a573b27a9bd4d9a2452b0ca4cb1c99a16c954917216872a64dd929356b5c8ea62669a25a8d185868c2e5e256adcec9893741d5b9dd1c4ed725ab9c5ee629b8c995cbcf620422d92b9438733244c48ea64a5a393150d3797b1d26a71314ad624b473204b5a2873204b52b66e244399233d262d925b33478ad29ca9153452663993b40cdd924c4ed25b3342c85cf485ab425a9399a16b52b6859314de5e48490e1d5126f6327b2d9da9d8e29d0b13b538b19ea6615495cb616cd122c95ca7c4c6ee2647e9785a8fc4e91a4c94b2f3184e8d6638b8589b2768d75b29c1b5495892b4c82dcc52b52c2c76a17170a59e8a59889d95cbd0e4b44896a5294f3b26296c2c5289d245631726229e869bcbd26bf)
(br 133
(br 73
(k 7 13 0x9d2044467a730e6a710294a7c5393ead0a739ad4449535695223d3e53b241b494d25334e8732051b27498d944ca672d13ea9c459a253316c90545d92b72b6a19314646d287330ba9954814b4925e99ad8479848cdfe87315a890a533d2524cc642d68e2d65e12c99cf5114fcc54ec70c68b90e1e49d5b8792454e4c4651fc9d5293b28a2658e9493a47cc56abf)
(br 153
(k 7 11 0x8d294990d927662b70ca2dcf648a7c515279e8acd2451eea52cb6622762de5b3177a9c9895a524a2cc59214aa925ea763898a755329d6ed71aeac92d2868a2dd49332d78a3dd4a553cb4d92866343192539292ee3d9dd535b866c65294fd3c27ca725acd26293b3cd158896b34c95694510a814a4948f667a74975b8d15a89e9632d285732b)
(br 169
(k 7 12 0x25a74d25430c73a4d723ca5444a19093b1aeaa91f754445555d5b642516e2a8d0e5a17ea54d4b794cf45a94a25aa1ac4ad12e41add0220c29e4c5696a4314a68a2d3a25b432857220c53948ad29c4b8991af6f34f4f49c6636472b34c927adce72b)
(br 161
(k 7 13 0x46c4ecac2d452a76629a8b99585acc52b42d24a291e5c8a7638e60e556952c714abf1cab92d4d22b4b92d50b3b26a33cb7a689aa7656d91811af6b23e8a364b116e27ebc56ae39916e679736d172a2a9e622c47316e8128a9d16e4bae6562dc27cb7c5a8ac72621529fc5a8ab99ecb42d6da31cb99e9d29584eadcb92d4a6418989aea7adce6a1)
(k 8 12 0x12927ccf0c995a9ea925e58864cb49a4bca9348eea7102948969a477539de14e9d4a656a7ab4a298e295a2b50b59d89d1a65a4adb2bf26218f5b29e764c49ed6c5bb5e5e28b3118e539af3d93866d145ba7468ae65627a9aadc5ca7e9e19f3122229cb76b93dadcbc29eb73b14d989679ec9c1ed4e4a4b94f94545ca4d35291a2995bcac29d274f93149d354f56f4fb19cc29e95ca54546d6e3456a4b57e0bf98cb5112857228a8dadca29318dafc4ea8ab505fcb66250ae6e683)))))
(br 95
(k 5 8 0x7320ca1906872c6a98a3b6506a1adca9947589474bcb52c4b76c9311de83d4e5293)
(br 91
(k 7 12 0x12f4144c59e53cac53bbd4f2b64dcd62576b1ed4e678cd4bd05b19cc51db258d4e8329e19f552865652e1b530e622c832591731aa74309d58d4fad89d29d75a2a32262a7d6ced51519589312c44454e273114eb352a97a0b3329e1ae324cc6b5566ea1a1a4343eaaa86a87378e8a3a87378484bec75b50c97b6551163ada9f2914e325624acce6293)
(k 8 14 0x9d9b3432875b087366874725e8bccc8e935595519d94a4ed316c9319484cba5054be661233b25f3320f295aa4c998934cc49a675b50c5e0ee9326333489532866324c82a5f336493154c4c4c7432768ea63331634ce6ea19cd624ac10a33d98899daa7432865ad295559a58a5f330cd4866ea19cd7255424e635b26649cdc0c7a3a2e6354c938e93941d374667618ca8cec9398d0c4ce6284cad5acf0d115ac931822e8699cec39d4c9992c4c55a4c562636786b39c398d73b2624c6b69b95395cbcf61536496a630961b2a3d4ca619aad2d4c74320d0e0ba328e6b10e6ad33c2a474a0a992968e465312635b2e6266c73797b1c979622555256b2526a7)))))
(br 129
(br 69
(k 7 11 0x4dc8e94aad14e679a2b1065a28a79b8a71228ea7d1ebd09d246162751d13a91498a2aa6812750ebf22e0e5d6934d15550e234589d27b039a9616a387f2a64687538874b88d2a4976788332453b3d3eb9)
(k 8 13 0x2874b08d4ea3c2c643cad1f5c94b1727b638b96ba5c4684153a3b4892768b0b52896a6ab958495d141e4963b92b3186b4ad0f2325b171314ad3b2f4cafc358bd14a5e98c2754a5ea1c275724c6c643b3e1614b6316a8735cf619a738e791d3c7313a8795a9c52840a42ad2d59a4cc3dc1c2d8cd85d0c66d3c58c876797b2b5ca7c8f94e5fa6e2fe8a4e8cf058d0d1e9ba7c50e7618e321ec9bced5231c96d16162c51aa712d27532bf6685157a4caa44895a42c85ab53abf13a515379d9214b6a6972162371e32485a76bd2b8c943a9dae0c735dac17f43478c723ec228707a9907a2ceca2883224b527d8e47d2e3a216c726ea29945fa3c2fe169d11e3289eb1ede9ba8a5153725a9617f4514e5fb1c9d23e17430fe4689f5488f27ca9a8aa71314b68a4792d4eafe175b11e216bf4ea0d4a93))
(br 73
(br 82
(k 7 12 0x44942286624f5dea18d7142530b52a50e778f88747b1c45897245922c59a28a94b356a121328ee44c7ca1ab2a28e6b197356d439dcf44eec256d439ecc58ea71064a54e324734ed1e9f1225a85a9223fa1c97117439439d95e360ca792d652262174aea49094c9e498ad450e7a8f87198a458e262b5479112648f0b2319c427711b6929748594882d3abf)
(k 8 15 0x29c2148ba29452e6a19cd2ebd2624d481a988cdac4c9624d1cc45d5242a068a13598aa439902a9a2e7f15b22532a9a2e520829de628cdac56545a89420ca77286624d2627914536905a487d4ca67294eadc96a42264a1538571b53326552c70975895a59494a334f15a58c8d3abf10214cad4e8a76484caa44ca9d8e4a49da5b1f053dcceea795b3111e28b7356c63d0ce629cc743cf57a12aa70fe45ab456a757f0908daa42b8da41a2642485613894347d0288853aa4ad2542ba669d988a9102ad12d4c636a2a9d923a488d5c4f2a4ad2523998e47d0288ad48c9291cc3bb1e6288a9d324f4abbbc448ef1f15a44a5c8f945328439dca198ce6a75892920c94a9d3ecd1022d4a96393e514439331b3244f9da4cb1d4e20465132a7236ad022eb13c8b1aac6c58d1662b516a5145aa8b3158a757e91))
(br 65
(k 6 8 0x5492952b5c5391e8d8d72965212ed724298a9491a2af4689ae74893a9c9f14ad7286cf90ae45c833a64956b84badc5c922991ae8d258c6bf)
(br 161
(k 7 11 0x53af453adc4852d9eb1c43afc5f96e638c748cc4514a291e975e850af417a7931a9d8e5f82194c56932735bb5c6890923d1b5145151b53a5c9f5e898b44d75b93b27a5d0ef9d92d6ba627921d8ea50bf2393e2fd122fe9e11c47a7c35a24279d24397f4f29829d7a6897e870bd5397f4f918cf09a3589f2134298ba433c9aaa9a252a1c47ac4e6b9)
(k 8 14 0xef2f49727c43a12bf0c72fcd24a4c75ea9c9ea768d96e778aba62a4c9dae2dec756d578f8b093aa2adc4eac2a2a9c9f9586325c2766aa2adc9fa7863c7cef094a7482a656ed7212488da4b545ba91b4a69253ebea7b19cc958b190f1f6388f4f895d14d127a8da524ae8abd31d4e4ac9585ecc4e993a1c43a1293a44aaa6a4b44cd268ab95fc8c43922555296b8c72dd4a33c2fe429aa8e96dcc5397e6794cc69186399f3b173354b4e62fd49748a52e429896ab2c72defe4b490a5aa725cb7b9b5cbf17a6892e5b8d75fd3c1738751d4e6b97f5b9e87314a5693a39b5c908e6918c61cc631ae13b990235d5556a9c05891d7a7318d4e972fe5753)))))))))))),
    (br 72
(br 168
(br 140
(br 90
(k 7 10 0x4ad3348c1ef653968e2be5f4f1ad535652045d5c89fc7d2361d646999636d762d6accbc8730caf67cecdab0a48d2fba8cbae85d1d4a525f6d57772575855d6b24ee9a48d2b15d53d9f37276acccecb13)
(br 86
(k 6 9 0x55b2c5f99e156cb999bc46d965c97e8b1724bd056b8cf9da9c67889c157e9932a4289ee552a2ad1b528a5194656b285b289da7e9193b58e67532ac9dc6e0ac3)
(br 78
(k 7 10 0x226b92fcb32ec595455d8bf2cd163ed3c2ad7669889aecb92bd9e14647aecaf2ad933320660503338c95191ea7093328b36999e5fa6433e3624733519a641d1f48d1b08fa8c9599e04e633d1f14689a0a4accc91cf60619265294750ea9526691c157611fa9a1ad721c648ea4a94a72d1e96c3)
(k 8 14 0xe33dc246a75786f29d56cb0a3d154e35c2ed15134cafc8693b44cdb34cd71ae611be66276cb105a2a766ba154e254f310e89b2d16bb27a8f90d46d2625c854f4e57185b27a96de4429476313d4192a715db0c2ec6bacc89aac598d75598411f455d8d7559be66146b31caab2bc9da26bb458b313b516365591eaf3e94513652cec51b5d4e1568da9c8dc7c4d91ebb61b248991f518d32685d44867ccd4f30ca689a175129e9968a47ce3132a71120b75a65159b29f45f9a647d865d728611bc7d15638cf74cb4c26e59ccca75599229d025353d4c94546b5c5645d18546a5a261754d9eb0d0ab9))))
(br 134
(k 8 17 0x424bf1334ad1b48e12bb1a651b0c3dc8da46bb3a8c3212ab1cabc3a90a2bdaa1d457b557e992123dca75784ed478fa6696e1430a936513b35d139991653cd496a5644e6639e47455d8659aebb116d35981868aa70ba3aa65095f94b28a951af1311f49a16a3083d4c799dc724d4eaaf34d86a50bb32cd352885a1c954eca4d3d596193b4dd1f4e454e3f4d8489dcac351ee4b1dc3dce347e77535787ba3e5792b5fd345f9a647d9632d773589ad4579ae47e26536120c2b36988faf2a31466985952702610c24cea629495519cc96933a690b9ad2cc291f9ace5862f247e92449ec1d5b64a9c48494e35e66a30ea8f5da7483a9e698a753d7e1748d11b5517f352a91f2772b147351ee53e3f492b22bcba2acb5aa47d2d25699d345657e89cd56a2d4d50d78fd94959a661d1549099b28d76acb50ab9)
(br 150
(br 141
(k 6 10 0x33d4e4c9742ec979994e4cabc4cad62ee66a51435aad73b167839073e94da18a3d2ca3d9e3e598db1c767a2a76c30e3439ee3dd7e6d9433be462554b36e763bc57c7e5f4f)
(k 8 12 0x2b4b511e40cbb4e8994ed4f6aabc5a96653d5e13d52666bba2a942b4bb9993ba78d553932d713350daaa28bb95851aedde40d6f1af5328a72d667ac32de33d0a27a67dbc97619664cc9dbbcaa90a6acf49dcad76394856b4679753535606b905d97f4552945579911c65d9c45dde586324bf146c35c8a52bc53976c32de4ad3d5dae61e2eca74acb3852d14ab2e54f3d81c8c28f6752e0627b0317f0f5dc61a5ea3db5ae35c38e0e645792e606c3083e4579619035ccd4a5adb65ac80e29d2d5864f4cf57b54e310e4c99eb9a7c7c5f91f2ad6f38c8fa7b5927a67a0f45618c39d810f672fd3d6194f2b13253c7dae09929cc3a29aebf0875f8cf9b8972ee7b0f1aeacc7c38e8aacc8d730b))
(br 158
(br 145
(k 7 11 0x65a2c9910332d4b45052a9d76659933b14f378d5458a7afd323553b2074553abc40c38cab57ccccb839032ef9b394cb4391f1ab4f58ece38ca29c65915b7953b0c858d58f885578d344d079d883b0e06b9)
(br 143
(k 8 14 0x276a9956a535c53b5456976354ab57b3c43d4b2ccaf26653aad4a54d3714eab56b2ca699695a165788b14a9989837a6a52a65aebf032d035320ee332ea4ac6ab528399975338cab5694b08e39c0c44e06a5a72ab159779e616656b5d5729e0683dbce34e85789d08e442655e4e9c4ea8af42de5496ab0c5754ba98c3b79aa26645986ab26737354e230a9aaaaab274899af37356f229d121aad71aac3a4b2430cbf0f331ed76196b5f9934d72885aa88b184c313a176d72ad035199427dae5f986e59a84f94ebb206a32bdaab9)
(k 7 11 0x1766ca92d7206b91a66dc24598d75c97e990cf35d726490b56d665f9455da9c6d9a6ab9b24269e33cbf2aeb94c93f3dc81977452bea6cdc61b8c3dd4538e7681aaeb999c4c5d8bb9daa6afa6624c5f9af2f27d4e274d914e52c0c32b06bb2c7355342bd3a6c8d92bd7753618c32d63254d61b5d55186b3898599925f8bfc9a5c6bc0c53a1261aee172b)))
(br 156
(k 8 15 0x1766ca742ef222d512d526f2f1767185ab3c535ae67a6e9d1862d59ee30cf38e0e29acf9b9eeab998abe15352d46496b5597c4c2aa5dad626674226ca4defaaee146adb45a9926ad561238c73a0f91089d4c6128d3a59176719c587232fe518f3254b518689cd4acd9414951b0e6a3cf0a52d13566cb6f4e889cd4b511352cf751afe6792352eb36516a2361283dbc1327122626554a52d6137d558cb19f1312a52acaaab5e6e2faaea9452a9adaad44e90a30d4a226cf5ad945ad55c605199f0f40c23915243de126ba25ab1f)
(br 154
(br 137
(k 8 14 0x30c67a3eb51862656a59266325864c89764c61aeeea2643eb24324ebbd2065da96ca30eb22165da96ba7129e2ae6624c699344ca74ca47d337284f9debf15649a7657b3cd35aae42ed862ae66a795a1f46797e994e85dc7c99a3f815656a16a9d2668faad4a47c40d3a72a64619974ae66a79f45d99e35d678fd748fad57391176a2830aed3a62cbb558555c8cf47c5cccd6a47c8fe1ca295640d7333618b7a7444d1459cdcb3ae69f8515691a36266bb2678157849b2ec2a9ecf072dcd725db5cc2a9ec328e43d9e265ae7bafe3e1ae27d4f61c7ca29565ccce064cc61a942ae3eb565855a2c5fa64a7a46c36cde456855b2379648d09068fc6d3723eab5a8cf1aee51de6795467ad57355)
(k 8 13 0x5545dd160e5554577c6cb39caaa9de9bc8c5a94f58e6630cb50d76ad3c389125ca93455d9b22bcb930d638d861b64b3966bb918a7ac6d74ec2c8e2c31725ce779114f4ccc36b85cd3d3b59d24a7a775585cac6144fd260a2ac3558657a5461c14f79d8adb0c61c142ed7f0b4cd6321e3552a2ee0a7bcedae2bc5d95e618bb30ede9d186d58af468af67b5417645a5f0319f0b5fae69e2d45915e355ae8907d6b8d5619c48189d329aa5aae45594a35cb7b0d3a5a8d8acaa6b0c57d74b56a92f13a57afc4493aa32d573910b55d8b530d2e30e07850a9c0d0b6b90b11653c0d722076f2e75361de6b31f))
(k 8 12 0x2ab073bd3328f3712a15ac38297114ab5d96967b947217659f9650d5beacb53998aeee57d9bc7c42d76879370a5c2bbe372f2164290f47c7b9a70bb786b97f0b21cb321e3dcd385dbc2fe17934b86bd4e963dcef46d0f2caaac2d772b09512ad934e36918d932e2643c7b9a657c8c95a272fb78af36457c8c5995f2f0d989a47934282946cede671314a17255b5cbf859335be1f2b15e34f271b4b9131b6324a589ccc7b8b2bde1643cb355676a3cacbe852d261eafcbc5560e2cccb9599b32e27235d83266e83c6c294c991db48da464c88964d560b45)))))))
(br 192
(br 156
(br 68
(k 7 13 0x1949517e5d22e5f9564b4cb54b544f976678bb6aa7499a2e4cd1730a4a45c559843b94725658a745c51e8a93c957ea533a36b35614d5c892722f1353f5a53d1729cba01ad50f78ba4745e6893a2652aecd6aacc210aaf2acfac905a52ab419f4f578d533c6a94abf9389323eab15e12cdb4eb3e26b5)
(br 164
(k 6 10 0x4144b57669a942fe4eb51864d64e751348f94595935938bf22e8fb0d3245d2728b255295ad909abe9aa14b3b54e1b8d06b987059289aa0e958f8999eea3c14a3a562e534956b61a9d)
(k 8 14 0x14a5adb5550a5a2ada4d6aad91569b8f76a89a6c91328e9de1c89a8ba314a3a9b317b685ae1c71a1e8fa473345eaa10f8b4dc4149ae392d94aa8cb9d44d24b6a0eb556aa1b8d1aa356aa2d4a5b290dc68619944c974a2a95b21944cb54559aa86ad4a53a867a6471a1ab52b49ba921a325aa2d422da8aca9b8d2697d29b5329ae3434116c8cec942fe4a8d23ed55b43563e86d353b9116a528a5c68b36c52524aad6c8ac847c4c6dd66cab520aad2685ac4ca6c1c5ad6428a5495a6e83c144adb44694a30d2744e0b9d11a52871b0e0b2511a528a5ce8b5c2a1a4a99d1872582f64184b589a1a8292ba905a82afa6a91a187252d54ab69071aa82c4d0da6e453a59)))
(br 140
(br 78
(br 150
(k 7 10 0x2929296a1864dce3cec9499a7775ac9d4498b54ed17b599222e5f24c49994b5d684c96b53c88a32fc650d23ade428e76a3b8b250d240ad6b3651c68fa664ce2e9d85f24d49d6b2230cf721cbf26661a8eb2a5)
(k 8 14 0x4c8ca1867d3ac149de449db12c8837903754a91a45d91529172ea1694ba56175a35b3b2764ed4f99dd525828d722f27bed24b78c371871c94818b294ac373c9e860c38fd2d5721aa99c7279d839a075719f2730a92d2e6e34c9395e649251f457abe6b0cd8669c146bbdc618c382aea495051d6ca1d56b13125b2883b0e0a30d026491a30d7517661d94ea30d4aa32fa9599d649da66528a5c493319e99c5c7197699c8efa38c4ad32651ee71a66a5b2857b3cb3aec5f9a6a397671cad3b1ae6499f3711e599a64acf36188f64cce0a08dbc881325053ec9d3b12634902146bf35d1a51d4b2519f3719230e8e5948d1eea56b905295e733ac869204064a240c152b45))
(br 68
(k 7 13 0x4ec87ac664ccd0d0ea38d4b5d5f58d172194856495a4ed335282d194692956b650d75f9172d50e5182eb2365626da35c42af23e96b65636b32d2eac298f6175a396fa5f71b490ba54855d94755a82d5694b250bf2e867975721ee3dcb61aecb28d0ebb24a53afd4a1332aa94b2d6452dd45799e539759345)
(br 58
(k 7 12 0x2a69baba3e963248ca3de1b655240c23e8bb531773b266ec8fabcd66ca276acd9579bacb417665041ec89da9f53c8e549914651d7f25276a1a6e99aba4de4b59b2947266a3d6525bca94dcb1abc850ea6a3c9c59a9643ceeca51c4edc655a6f6592a92266c317f2744c40a1b8d1a5cbac60ee268f73ee5c3ed8c920747d4086dc4cc332d96b2b5)
(k 8 12 0x17264dd45d8c97bc14538da3eb94325ee850a3998bf7b9755da945d8a35c8b91b47d7287f24c5fa9c51aed4a2645d4293b177275acb4368fa2e90a1966506a5d1f5525288f2ad375ac942d6ca10a5ad965a5f48da4e3499965919652e8a54a852c5e5a2276592de449d3be094f4eca3a2f27d3857d3c5dc9c42395ae204990b69b90e5d07d7290aa9a288526eb520aad928bb0fac90e5214facaae445986ad065498b1ae58660d4f0b46534ad6b22fa40d946497220b232d524324ad828b972847d725d5ad671a5942ed14568b5e2b7a2899228a86d942dca88724cc92d4ba2b4c946d66f24d))))
(br 146
(br 184
(k 7 10 0xb528aa509aaee342c846d0d52964a7a8624ce733e8eb930d9458c875254a75187baab2468c335efa2fd4a828a2df505246a3d940a265b2a6414455a2ab28d5c96551417747296cb7522640ca21691a52d6499c14b29d)
(br 188
(k 7 13 0x6519e5d2743bcbfa590e4354650c9aa1ca3d2ca3b1b0c8b9ad63ca5af95f9a8cf23671afcc3a5aae45e860775ed7f1b45e8f2722e41d175590745d3a11a9d5c94b4cd358689b2b485afe6ed70a924d0332cb1abf559a96515fb2ccc5ccd68e2e4aadbca3c6e87130cf44932224d95489d4696b167bad1c5d98632db22fccb44d654a5d4112f35fcd752d672b45)
(br 164
(k 8 16 0xda991ca5d2d4a29aea508761a4e63cb321d4a751366995e4145995e87236a36194f49d455f94534c3ba9651b0c51a96cb5297d264a556b6493867975720b57d56869a1ca313ebf52a24d0b1e5298f5f6be264b92357d2962e2faf759e8f8d14a4690b17f17be97d6166a0bf85a0e8dd2d7312762ce346cea468bf52e2451e368bdf6ea42d8b1770d083b0e3e4b57357e168bb1630d9d868c3719d43d9468d10e518d751d7ea51ae81a2f7dac85fc9d4f35c2965a38f4ac2d6417f0b6bdf72230cbb4ad1b27695a068dd8c8da575716361cce0a9d)
(k 8 14 0x216fa828ba5295a16f9da94adc8b646789a38d5a1d54a1d56a2d4b22b4b50825a9d42e94a56b67225cd942a85199455528932bcea154490d44d4688995ecf34c28efa828ad29cd228d0252b0cb235c40eca82b0c37b3c73a1c519a6278e628e0693235729d1559a816ab44d19485be9b221c65216ca19eb51039aafa553953a2ec2aecab5226ad34842b3c2159e49aa4ba15ecf3a87b96a51b4c51e8acb147a2afd4a89))))
(br 150
(br 172
(k 8 12 0x528fb0d0fa49d6a1f472ad71b4932a5a8b5c6e446b927146728747d648951954a21b275ade42e61e938b98b90b0f3bcacb0f2f2aac5e6e39cf738caf14e354a55ac9ca794e8bb5e3e45dde177171c74f12ea717eb586a2421d1262d45186c5c7cef24e8fa2f3732a3a8bb0dbc8b95e4649730d20f91b28324ea2ea9b5539565c693459d4f0e3bc8fb2783937858a526f798b871b0c7d2d4164892e60628e179d13769535596068bde46ba0e30e17918f9792f3751ee8fcd42c91f9aa8aa50e3bc93bc8d961a9d)
(br 184
(k 6 9 0x22f6d05b8514b0d14a26964176dac2a1a6150d26ae46b84da294b35d45a4e84868b2a48a4a1a5d6b42e935738d1171aa52b5d45a490b2e53b35f5a47d171652a9d)
(k 8 12 0x14752c47e1b4f28651dae47d4351e4e28ebf28edb09d379aef7a7d94a794f52ca7984a5a2591b28d1d2f436d07bae4a59b6c3a793551daf5523e5c8b7a86bf36d8653dae53cb7ad74317264ec59793d3424d72126b9839c6868a93248ba951235caf21ab9268d52a445ca26aa74a52aa71d0d0d1aa52bbeea22ea514a892368ba752b45163d898364495ce99dc28c351527d294f49cd729e939ae6114793a275a2e4c335d27a68519b78322f4b0bb5291226d145a9a361947bca2f270bba59ee434d5d6b5f4245c6ad3c939afa128fad0bf5c9926ad371a2aca7e0ccf0cf8f8d58be24192bf36e4e6bd348697945e4e4369e435afad216a98d7a6e441871f9a867c9c8da2ec335e9a6aa553b49)))
(br 154
(br 172
(k 8 15 0x10b364f71ee2ad453543bd124eae6671320e89889b5cdb859135254f4dd9e5254f7b85da674f30ca76cc9c3ba9e49ca1d8d7e26f5d49c5398763439ee5d4af3dccec35496155511399ac63264e2bd63aede4998a55a979aee851217235172b51aa528bf5aa26ca28cbcd945f8bf61ad42d692b28d7bca94ea4cc9ba1a8b26e86a9cbc94ac36c8c3153c8912bc8a71aac33e8d55ac9ca798653cc33e96b571ae79ccd3b1f)
(k 8 12 0x77dcc4ec0c5a9123a93aaf0ab5a992cb156d91864de8a3669f232caaea86b38679b655ccc59a64c3898994ccc3b1c6c2fd326191bb7a6622573322baafeba2ef332ef5d6b8f7554c2973a1a8f75256c658d6719e65c4cf72c695a7c7c3dcd914e579cecf9b883d7d735955d2deafabb4d51e3e5145963e6cd4ece51cf733d032beb9c7ce72de4375a264ba4ab669f270ef9989d366d6618c34ce8a46c515863669f0b95852cccc1a0ab3a76c32c61b2c3aba66d72c6254f79989d366af4f8f94f16a2d475618a336cf799e84af96a23f876190da790d99a7454e9eb9983b1ace3dd47afde4a78f72fd4e61b664f49))
(k 7 14 0x1554cc899726caab592368b885a2f2b6c94f1332be6f1746d3b4922e1b7136ba4ea78c936c5d2166ceb4959b9332e4d9276e23649d09d3667727057c7ef24e9b337ac8c915485294951b24acdc195924e94a4accc29482274855cdc49b864a249d112d993d668a1874b574579564e92aa2aaa6a94b1b2c6a7a8a3dc958b844b5d4f8fccc999b28d8bf8fcdc529a1225aa2e69dba88d13aa5a2c9e930d))))))
(br 184
(br 158
(br 92
(br 106
(k 6 9 0x192326ba9fc5d0f13e35d3b8b9654ed030bb6babe27332268b8c987cac35d3b8b89f154ac99454a161f2d037a2e9f29d7630c6bccca75186f45ca7579531f)
(br 66
(k 7 14 0x598da42ca76baaca38e528e0ac311f4960a29e9acf0591b487acc9b1dea36190f14e37c5c57c7c53c959e5d06b3688742cb25990f47d073bd8651c539ef3b12e37cacaac2dae3dcaf67883b435345d0b19e6f2568fd1ca998723b28d721637a4765ca8e563599a6a6445d13998a792a3e264f32adae29cf32aca3a469969a3435c6f186666555d1862e61a4ac9)
(k 8 15 0x5251f1a70336292abc2c8ba8d0f62c8c29d2b44f8de27d4e3095a4e8548fa06a497340f324cc99c0d49051b0ca31fd88513091fae91f42c8fa671316f8ba161c6b7c7cdf8f23fa113f52d5d8fd1c28d87232f2aeb26ca28f1717f2328e91944c90b391ae643c2cd271796a9230d179d899246a730e065d2664cee6a4861946070512b48d179d917a492b48e068da2841e676506299abb3b24627c62b2c0c59d2419365526669fc7c4eeca2a4bb16c61c0d1f2ecb64a6504fa74a21567b19d1a6c4612e899a7e416ba315242ecb64a14928c1461974b9a929da068da28512168d11f4b62e99987792468fd7461aa9544995624c2ea9b6b207472169f2adae14e92a7cab5f8539271726629e5b0f29652e0a52d3bb2a9b1f61859bcd92e5)))
(br 162
(k 8 14 0x52b0c34caf529524eaec32cd32ed4a2bd52b30e2bca92c914a32d5e1aea5618cb30d662a46ba949d5d97964c4ca78b34c8a4d7d558b88b94ebb2fc8b94ec987cbc5d96640d5e4c8d72bca5539471c54961859992d71aa5593aaf192c317e649075e499a076735d7612b49618d9276ef206c359a962f2d17e133396ca82b0c61a66bb4e95245c45d4e59a86bb20ecb13250ccb53afc45f36998bb38917bcb0d4a186711598ba177964c8c5f88bb0e863cd0f42ece35499aa91759852aec38b248229c45d86b30a74e8654c8a752afc2cd3abb2c88ba16d7216b3a4cac2fcbb468afae71315359e5a29cf7292bbafc5c35d765fc1d4a2ed3f2e71342d925e47115ebca345da955325)
(br 106
(k 7 11 0x2ed0b43c6193253c7c52a164be1e4ce3f7721e14e518a7579771f61d8c61a5e1635d93ac38fd6414ebb30c4cd7643d5565abe3f4f0c34ad2f87947294a5a66aeb262e2ac87abaaf2ba99a96c38fcec5d8bb45e9e2bca5a75860ee4fafd3245c2bd7e9997a562bcc30afbcb246baee6713)
(br 85
(k 8 12 0x10b36cc92948fa336d58c8ca4a8fd648bac64ceb36f2568fa4a4ce3252d3f576da42ec623e85ccd2522eb3532ba34ca6574c240ea64e464cfd5db79634e4659933f928bb2ccc945847d4abf4c8cb196c92068fdbce399c4cb689d266c91978ba94ad898c92068f9927525a9c91f41e663967ea5536b235c53c7cefb1b0c81867e4ca92ed039993330e9647eba33cbb30dc62674b464ada66aea971740ede40d0b52d632168fccc8fd76a73b)
(k 8 14 0x43c91d3c6d93340dae48ca52b587590c399903679767b8bb8fc4c2146549592255525691f29cf752cec4b9de2ed4a2fc59b2cbb898a90bf379b6ad325ae294ad618a32cc14e669298645abc990cf89a765e5196baa467986ad0cb6c8cb7ba951f530992ecaf4ed521771315e5db0d5a045c7d77131973b14725e3e272af15e45aee0ec352b8cafab643ec64ceb247cafa790f47c47e0648e1f632468fd3c56e2e2ee3f59618cf23e564a58bb0c87a2ebb326762fccf3248baec389252c925bcb0e26256a52b4b31b61ed4abb20640cbb6babcbb91f21d47b1899c0d39a78bb1ae8fc0eb2c31659c9761871fa58c32ee07130a55d8a5564db618c364ceea64ec679865dc4dc69d)))))
(br 78
(br 156
(k 8 16 0x2270523eb523e96b548288d26871a9f594273a96c94999de4cc99bbe2e86852e1481b543cd963e3dc52c164b4921227e2647d4a51444d328ba12a5254cf57871cac2566f24daab28a352c7c8fc8c4ad4652c958620ac3568e347ccf0724c8e347d4ac334d662cbad2544a9aa0d14a6111e4b5655195b0915a33d47255d917434646faa6aca6ac2492a1aaf2668fa956a5922e92887a2f2b44c71c9445d4ab2a4b1f5f88bcad4f26cad226d938c256fe309471f61830a12a521b455947b94645d1f5fc95764bcb6c5cb2c7c26cbf468aa565093ac959e71)
(br 146
(k 8 14 0xbf33c85b245197251d0b5f9476793333d0b64d9444c859fe667b885ccd475919242d7e67d14829054994a64882a329317f23294c9b2864cceb22ae73df4a5a29094ec919094994a64d9454e669dd64859c667d1726730a5ba8bfa2851cc95ca2648f936fb296582984b1a9e9d8b3d3d3b26713b2a8a19e6bccc6bc2ce32871facc0c232b935d2f4eeae51e5a4146bc4c9da5aa399882a0cb32e4349923aa0a8f20aad23635e66a3a486ba9e89dd452a4664e4505b29492ae96a93750d26491a1545a1a54952d668abb)
(br 150
(k 8 14 0xb2a9a42daf63256a1a9b3b1ab592ca6ac2495d144651f6188fb0cd533cc984875254d56b8b55c8c92a66791f51b0cb9b79cc9da8a6b909d692a0e25ca76c3292d751486a569d9ae84eb495b798429b095f8cf34d662ca52c3471cac22ca38491bb194d294d5acc7c79a3671c658630d794659251d23276acad5455cd2c7799e47cb9ac96514a5ac65432caa6cae7643d0d47d0b10e4ac5dae2b23552b1f2cb0d0b3b2a932b848a492b2ba2aec2963235c6ad663e52e5703)
(k 8 14 0x17f1f4bd2b23624ca58fa5617f1f4aede730c32fede6112f8fa562669dc7d2bc292bb68a5b2d2c12b1f99a5e18d3395aec46dde6151b4bd2389871d2cbb0e67925656172c58fa6b8db295672b82d145d8bb184aab28795654a52d6f2ed1f14b2f1454694a47ecb33a48a5dbcbb2dea5c7c4a96b2f0d75d86baeee647e973308fb0e965dcae9b0d26628f331672b4be9e29e3a94b2b14b336b87294aa31772f069a966671d2c959d838e7f2305dd0f627292a529a56370a52c6bab6a1a9ebb2d6eb3312338d1f2d6eb3b16a5d6dea58a52d5772fac8c35d4b50b52563f3b20a5acbc5dcae9b19))))
(br 58
(br 90
(k 7 12 0xcf21a92a731f42c9cb6c8721a8ca734b24a9c847c950d4e55f4f11f2470d4e525465875924a868c6acb2d22e8fce525c893931b0da49b51b6a5d96333b2ca9ca4a5b46ae346594b329ab65a494d2969790f2d496f223e95d958d166438bb25f1a36da9b2cb47061b4d2cb394948309)
(k 8 14 0x92a3228c7b976afa9a3c4ae5a92a728c88fcb5392671916645c97164653916645c96a6ab2324ee5a1473b1470944e4b1b155675a952457936712b37996a72d5232705a9236acb669a53d3b636921c5794e5492f34d6a90935c8ccec95a674d526ca383651ae6caca712b3792eaccd349dd26aa19673aec6b9cea392c34c88e2ac943bc887a2ed717709d0a9a0afaee138d0d78fe8692105499ca5486851b0e5a9c94915e5fcb444d7f396aa64ca871d2c6ccec86b5c8690d6b9191770d9d838e457984d9438e3e86d665a564d746454ce31c77596b1a47d2bb2c2499c369234d9f64c972ec89c0c29e668f9c64bd434ed775d23e30dc6212654357749292208e250d47bcd664a2ac5fc3471aca82a4a712121965fd945a86d2672a5))
(br 38
(k 8 14 0x4e52d43591165492922345a9745cc14c3a115d92a5aa4a9a46451ebb2551486a3292a8b950a2aa64a8ca3496d36b22e549099a2a3614950e0f45615732d13232c351911b09321d77455495952593252ede4257094e6fa51d7d565392e93b4e453d731956483c269a23446afb390adbed264a6542e69b85226be8bacac950a233595254d7294d15b5915b3982e3492919a792510f194e67647d9123d5349446d5332d2539849094644268f254e5455490548d474b492a93194e55a227094650d414899138ba0a526178f21aa2e8447c415d65a2925d8ca1a82d1c8ca8b235c92d4942e4e53e8db053325ca1484939549959365)
(br 48
(br 198
(k 6 9 0x17486a94424824252ad516a428b90d5aa2948586d941c54a82864cfc5ad1d0db2c946aa1a6d57d0d352c34e2354b52cce4213a55954a214729665d5c8b9426fb49053d6b195ca134d)
(br 178
(k 8 13 0x12d5f966652149297923749a2a1a43525146bb0f415c41558548c944cac917e0ba32af2a364b54999de95a0a47e5a132d6a0a719c8289326592a32a9147515aa7284952691c14fa525192462a4a3289932523251d23d68d520cb4ca19325524728726a904649ab054284947f1f20a6aa4c8ca4a82c0c27839104da59a14bab922e17f63619074645dc36765e6124250da2862d56a9a8a711aa599c9192568fc250da488da1abb1eeb32fe4aa523e8ca722e539495199d94d4969eb5)
(k 8 13 0x39ca54bd235250d212296272521296a92a6eb4528b9b191747dae32c8552447daa42cb4a5848851724c94b2d86a3244c35d5240c855c94b451726494b09929744b5aa5a889a1b4523e8bd254a950ba86a9a968ab38886b0d3ba49522153220a590b32d18638d4559ce45165a20ec332cbb84d254ad90e74ed721735582885868a508bcac52cce8b0508d2968aaac369221a5d1ca5a8b46b9a5848718e33b0bb86b5eda1ae59cac614a3dad770da2a946ba12aaa8ad59685a90b0d674a291703542c359d529c44c9855f471d154a5ad2672226a33946ba765f68a1757d5d5a5aaabab906b9dd76226775f8a334d66a52d64ba1)))
(br 108
(k 7 14 0x47efa16ab4236c2995655f57647d2b6192b65a942ccab46d2f48e26959324bc9792bc296495d254a554595260b451525955a186654c85d154ada3ea1de42e8aa168bb0e38fa0ec33291ba2d24515765952cb45bcbba28ca4cc3441442d9491ada86d14e238d5d2b4b2132a513286d169339)
(k 8 16 0xcb5cd1712b1b29e83cbd2316a52a662fb855165f490b932533a28b54ce9b0d13f6195a5aa9b19143848a9898c5aa671963575734334b47ac947227331ee899af3faa9575dc6b5720b48d5694b0958e9217469ac67b9cb5932471a8e7ba94ab996a9a2c94cc9722568a6b45a214e506a429cac9125a2aa45cad4ba6952522f492b2c321ad705329d766498745528c2c2545a6cb4414da3e871465b55150a0635190b288b2050d48ca5ae502c8d60a465ca5d1e673882a9689a4d2351d864943d17592851473250a729b5721334b6f3454e420af25cc955218665a142164b191732d4e55a08fc24e23c9092c8b4a9a2ea38352a65dda85d9c45d2267b9645b2505d84d24da853168c2a06e36d4b2a4ce47b85dc24c396a930d12dbca922ecf786d154a4cd2b13b169732d17f2514b9dc64a4ce56b65)))))))
(br 156
(br 78
(k 8 14 0x26b1f4945ce262d63e20f9d92892e758d82dbc44e6a134d9c296a30aceccc83cf452b664b53099c4e0a0e3253a8cec954ae323e96b545291a47e6a2344d3670b0d21e8f9354bc93a1f5338cd5c2d24414d52d6268f90319e6b9924d1a66bade3dce3c185f9c6ab8fe746494ad99291f426937d1a50c32ca654a6956a4bc1771f8794f818c4d2cb5ab6d17d27ad5878e318606296b0e1ed58f96b4ccc326626ad6262d61b4d)
(br 108
(k 7 11 0x82aaac9294575599294d82aaa2ab13113aeab2aac16de24f2547c92aaa4bd924c94b13beaac9398630e26e32fa1935d5357d828d0d54a4df77a1757d2342670547956beb2446ab6b2524a4df42c8eb5d52d4c326b20eac9266aa2170b0d)
(k 8 12 0xb5294c91762d4ad3259e16acf3dd1f5314d5a95a14ebf32cb552b8c4a8952885519e515a8bf32cb51455a35cbf2d48fb2d4a0fa551948529592ab06d254a55d855aa4a56599224f1f5ab544297d929592a6ac90f7d0e354e274d5aa0a031c4d562aca2b5105558a2ad156c94493492a0a426aa1ee8fa9899c961a55535495566c4aaa9bb9524226bbad8bb3ccef8fb245f99e996a91341c8396353626e31c65dd6c67959938e33bc7c6d859c4d4f34363aa94b36ca5ea69a636b3335a92d4d58d524998ab8f9231971f71d756d529d441552293056494a1aea92b4a519e7ba3ea62baa4a0aa50adacc9491d54acb0a2af595260aaadbc6b9863dccf89d4d5629aa923ed88cb92ada49c65c7ebaa4a95c65254d2a4a6a92c91525b54952ec4c7ac6da99245d535d0ea5299e61a65ab3d)))
(br 164
(br 132
(k 8 15 0x61dac32a1a9325f7d15342eca2a685a2e8da5765b58729748d065394858f91742e568dd952645d2f4fcb2caefab90babe85671b7d2682aca37d4498d25f79564acd54ea16d0b21c5f46549944499b699156d58bb9397236ea639224ac88fa57a55d49224cdb36359329d6cab5117969272172b10b95ad6ca59495d549918656576953a97d06f1ed0b6b24c83a56b517e565769544b5427f254aefa829324f51aad10bac8bf3552646db619e6357d072259d5866ad6442d865f99edb93887a36cf2fc8db0cd5073b0cde30d266ddbc1aac3ac9b7273986a84b61d64679866aa4c61b6e964956541432afa46e0a5120a23eca7523495a5ad55da742c71f7389d4f5de4b52b6d832b8d7d14e5692ac328697a5a95b6d7638d2b42d7e256e36a90b41d1721b0f69851a7e99a7b1f216a9cb483a172528659cad96a5)
(br 167
(k 7 10 0x5f54d634a9899bea9a9d25641667652a6978e33564e3949ddbc87ac753296d52bea5b8e3f3d14a41d0b6490b31b7d4e882b0caf8d8b347dc64156349d1ba9c9441e4e4164a4145cc3e3e23e47d4b6f3576213b254acbe861a76df1fdecd48b93a5c85361e81a74d9a996b30a72d363629b1f7186354d81c7d1746dab2d)
(br 177
(k 8 13 0x40cd704e94e5ab563f5945c46cd54e9b34d18699a2e959df53236a99539688d4170a61e9a61d1716b332668b9175add499d76ca2dec5d64c9c6c64c59661075c94ac329e3e54cd562cb319e5f893295871f4c89d9c6c5c7eba2171fbccf485a0a24f0b4e90520a9dc5867cec82b0dc663cc9294858c383a2f59207051de8294abab1b65a98af49c83a2ec38dc94ce9aaaa92d4cda524ed5d080e6f26cc975a47d252744953f4cd922e6afc95334eea442ae49fa4a2ee4e99a96ca1769d12a42b669b0d)
(br 147
(k 8 14 0x992d57930a5cf4a5e6eb5324ac2d7c5f51b64a32324d59e8d986d7486afa1ab3d4093d6489ee1d332de5fde49995357ef3a54b66ab90e33567a9698f25f7d18b46d7dafaaeb2b264a13ab2c6cd55f66a2744cd925c93b6586ea4394f3928e59eaca2d48cd9585496a6719aa4950d1cad921b65172719ab3dd89252d4e53565a5bd7d4b53d4371a5f4e32cb191ca719ab3d2cb0daed645590b4eafa274d9a990742dc6869aa1aaaf1aaa9a5e9aa2f2d1aa9d5d873c7d3d0ef0b45d7e275194f4d8cd44ec3592a5)
(br 157
(k 7 12 0xc95cce7554739df190e34bade274af5dc7c34ede86c5c596a65961a5d4d3232869595963f8717286dac5ca3286c5edf0f06ca5c855be1a3264b3f1664cd765ac5d9932545d5e2544cd76a336d862cb75635731b1962ad924f57243d1947d176b88baeccb324b55291945d1b2329ec7d874b19e1478b558c98d9c65558d14a6497365192d98686bb166ac5c57c7e7b5d)
(k 8 14 0x16509d8fcd487cbc92c2c5c91f1723242d5f5953a42d175588fcd5738b09d2cb7513b8d92df48b8c3495179692d46525999794cd25ab917466975312d4fe3e8bb54b790a42d2e366964bd255dc34838a99c7338ca5a27b334b62e4fc9e9b2a527ad50773aad41c72d5da969d8f91711945d4a3dd3f64aac99a1e8ca3e9d22e47d3a45d578b15d92df445e66a5892ccc92d5c92d2f4a21f3352f62c6a5b5313b0d11f96b55ae05ad96671945cb2a1a55dbd9a9a56c55d4d5653567b1f09a394d5c6a7a4ecb57359))))))
(br 140
(br 166
(k 7 10 0x4f4c29129ea1463c61dad0b650cb42a0a4aaa47b895a7675b29b11f55d8283ec7d3d3dd0ac9192dcb52126991d6ca206c3b0c93976566076b2074f8292a9d0ea4c89d408a7ac72d4fc89ceed653cc344d2618689a76e319e54e9ef76d8c693ae3436b2b5)
(br 158
(k 8 14 0xbf2b4a50538b8de47d3b53b242bd9e5f8a75d92564a746497e50cb3899574155945dae45d039d865ccc43966648bb29c5c2bdae9da2c9936233d5ab1b0f16ab13a116bb32e262ec2ce66ad17636ca52ad965faa45da7455e66c96b8db16657b3cd3116c923ecb9d835d575dab4c91ae81976a5a75875318bd8b2a6349a2afb9b6851c7c8dae9596b45d72848d2681a3e3dd6f1ef534c994aeb96ca6248d19261d644099230cc9ca87bb5d336542ae45f893abcbb61893a965db0d3a2ccacd0d7229d52e3)
(k 8 12 0x29e8bde4dc96a52a745aca517667b6e762976b2978f16ab6b6c99872449324ed6aa5a98a338cf709da5ea453d4b1c753bae564b65089beaca53d9e58dc75d296394b52df4b50d564948fd76a630ca911f3aad5c625b4b868e36b4a7979a9b52d6cccb79c65e4c9d6ea62e52354ce3a196f1927d2c6b59de9435c5a95ac32e6962eccf16ae39dcb6ca1d48fab7052d4b288fd956b3b1734f1ca2d6cb4bc6864e670533b251ca828a1df471adf9d92ef412657c94ea8293b4156dce8bc96b531c74320a5aceecba51b1828b5b2e34bc8755e4b5b299d2956592cb53b59)))
(br 172
(br 166
(k 6 9 0x11f23e6c732b936242b54938c38fb8c4fd5d55e3e66572275ab3522e2e4aab8ca5b1a1c6c34eb563f2d1994e9b30d)
(br 154
(br 178
(k 7 10 0x10d172bc96b1f3166a8b7c7cfa2af1f5ae943de265bcb93563e8696f49d57929251731f5ae6444d07c3a9639c83c3d4bb7896e1d6f52daa27f875bd4b86ec48f91347cabb791316a9f95f1fa992733257c7daa44c5ac7d735d)
(k 8 15 0x294d533a26aa7bd4b454d4a6ad74caaba5a9d45285d5495a2b45497657b24c3a98659765322ca719256b0d561ae6565428cd3328aa72d757210b53d7454ec5aa196ab1532aebac9156a908b29cc3aeae49b3d156869533550dce8e747c47edeab1de5696a61d4c194b58fae4b79ab9dd28ab1de62e3eb923ed52ab0d9691f27ea79576f26685a3f5311399a3eb9356bb7923e47d72226e5226f316b0fa9889b9489bcc8fc3ede2d5aa47cb38b51ccbb1af038fdbcd523f0dde8e70e7b793c47e66bb15647d0fb79ab0352f626b4b7a1b2511f619727d2d73240c898bf41c5dd3e3f6f3550d24a4951379913728b55e61fa52268fa4a23eb95ae648f96f87881b0ca9aee67b1ce883a3f6f4348fa1e2ee679d176a591341d1fb7a1bbd0d73950fce8b5c2e649a0d7a7acf072cf0d0c3a98bba7c7e5a9d))
(br 146
(br 78
(k 7 12 0x55f267312fab95338e66bb2a6718beb5eaeb1c0c21a31ca831bed2c5da0619393187030d768e06b3aa6bb9988d1863119261b64978626cdf565a5ec4828752349dc16de415c6324e51d5056c9534ef3ba5103c288f9cf27266499cebb1af03a195725f27a78d913565316919c4899ee64408aa144812d6ca33c932bca5de45d9c4ea103b197679b0c81b5d4b2d)
(k 8 14 0x9b32c82a7b4f2fe649056bcecc7a2e81d2c468f3266d7529874155a4ccf348d9247d7359d7f9d9335cd7f556963656526697d2c56d0c205ae548c3568d764cf7164cc459ca699333948b34db219c6ca2cd3b2d0efaab02bebb659da5e2bcb32ae662bd235ce7a58cf3116ab0f335db285a3c65a054a15f3b15f3315d99de4998bf96d94779af3d54837986cf1970b07252b655a276a1a6765267795ad4cbeb2e97859b4cbf30efe50cb32fccb30ec644d0b798af27abf2ec9ea869db2d522fccf286cb30d5a22481a1765296a1de56ae30c32a4c9b28a96c86b8a92d65b790cb54993653669615264d94779ce54b66870d))
(br 150
(k 8 12 0x45d3ca71aa5cb0c538c329e1f031870b13a93c24294c3a98599aea5558b78ba42d54e55cc5c5d97e53d865c8a7a76d52e61e35d3b1873f52c67d3e4e2deab2e62f070c354cd52e61e8b9675560e2ab532e4d54250745e9eef32e8390348cf35f8b512ec37188b45ca7153528a559481b553a55572c39e85ab0c5593ad710a71aca5aae66638c4ea54b51e65d9af6517665b5430d726a9c755a7865986a5554549724ed94b28c3aaad45ab56971f16a2754a6a8c32e6ca38eaa16a30d4a9d364d50bb2e6b635ecf651b3559d861a94bcad48fab765116619795ab5430daa5a9726cd56970d)
(k 8 13 0x2ae6ba74ab0c3b7ae4aab8c324b335cc3a995520b6f54d56554e51e672d95731718630cb99996540e7e1dec3b1881c1c5fa1e77a9c5cc5ebb232129190929e1e54cca9caaadbc72ae62f2f14e3dd926797e3dd7635cb35596536484e658d4e957594e51666ba146b9cab2dbd72276ab95e666ca42b5d436a93b0e5bcd7c81a177371c9c6197e65899a5cbb11e40d7592116cf2fccb5493a4144e99395594ca92a22ca730e0ab2aaf1630cbf32acb594408b314f055955555b245556565aa46c82c8e2c38292a6c599b2a76de30ccab0a91b2cbf1769d21245aa5c62bc659b1666ca1634aabd0ac31524e9b1666ca42a9daa28cd897453a748d14e4d18685186d534a214d5bcd5442b322c665214d5d885199485aed95731f)))))
(br 188
(br 166
(k 6 10 0x1c713296c794f44ed664c7cc79b664cbc71c9c6a96a4e91f5c913bb91f44e9e2bf1f40ce793cd4b693513671cccb99c72f8989b41cbf38e4f0d23e186d541ce3a790738e4f2d)
(br 154
(k 7 11 0x96d5439d65576a6a585cd754b9ec9c2d6aa54d5f56eea32d1f35483a4eb5ae877224aeafc55a5f3d0cfa9aaa9eabcd295547cbbaec0c9790e595034ba0ebba4d722b73f4cc559aaa9d754b52c4c89a3e35cc3654a523e838a589a3ea665489a953a5548f91f89d748fdd52d5c92f2bb1f4b5ab4f)
(k 8 15 0x16397d0c46ed6c4917d0d2c3565f4f29e23f4b8588fd2d4f8bd9423f0b45e126b92fa7d5445e861c70b45e9658d9550c51ccea6325130c99fa96a1d8c9f93350e264fd43b1a9454d2f9fc26ba42ca1d4cb1b0c4bd6a4c90764c4c549334bd9256b5eab251865955f8b95f8586bd5d559795f2af2f03dd935f5ae2e31ec4d75575565eab15797a76de24717193992de2e91a550c33ccba64b942465d236aa48c91e66ca855c8a5c4c91abeb5c2c55626a7cbdc62074f1164c8cb8485493a9329452b25ae57563a79034244e99252aeed753cabaef6361c7c24d8b8fac6396ee1ef1fa7ccc6492a5294faab2b2f296d0aca55f6662d9584995b190930cd7bbc96a632d632074f15e4c9865ddae30ec642ccb6259532a852eaaed969f1f0d78bcb44c9ae57557a7cbdab3d)))
(k 7 12 0x1d43ad54b1aba4ae9632446ecfb12feb3d767f650d54e8d5366aa2ab872ac28e3ec5a56356aa1fcab5d96b36daf4b0bf8f98f36eaa1fece6bcfecb2d2daae893b2aaa32482594aedac42b25722e56d27682d949dab75db78aacec4393b5f2ab0b71852cb46cd2c3276eb7d5c43e5a35c64aae3e4fe4b65316598d98f895968d397db497a4b5d15d8f96b96d56a73d)))))))))
(br 168
(br 64
(br 92
(br 90
(k 8 17 0x1ef1f21f2f4ac19f3b2d8aca9e89b3cd330d266b45d224ee4294f1463ce9689cec9da7e99a6f59c68699dc2dac643a4dca56c642174b439464254f9794f7b8b6cec5f50f4fc896553d092eca44ed5726775a6919525aa5d4acc6529c6851ca4679874d2caab0d049a3f134bd9e6996172831d268fc4c5529f912265daa8e710ecf08a32b1d5b3529628ef7a78c3b3a5594dadbdcc794ab5cbe764650d226b32d)
(br 114
(k 8 18 0x2149358c20aa697b5c91a5f4f32a5291f2e92fb688fd2ecb3b25e53e6e5757559667591267384117499d663345322b08bb34ca5b1c624ed23dc88fced13227b1665912138d0a74252633e846188fced4e84eb4848a72693b53d0942e25592e91f48c91e25a124759246d0ab231143a991f9da47b95292b18e2dcc5215af1fa6cf49790b12653c3e5638cbb9186bc4d6729f9155424daf3d8fcd487b3a43f0a8c8a5a1d2f3dc8258c97d3f2234cbb2918e4cda627b0f47d872d)
(br 99
(k 7 10 0x52e34969c66293da29649aa7a96d548ca6a07d9ab258dd689ad54ba47d2363432b2462d567a6108f9ae650a233ab2459a85194f355159247d092463163f3d4b6aa6d1925691927681c8caac7e7a2ed47634ad94864aaac322ca715587a665a85)
(br 105
(k 8 15 0x9340c6bca5092b32d0972ee9a2e8931dd0322d1414684a1a7d175263ba061945d96b5496a06a52b224e1a848c39692d12d4369a412695740c411034672ad521e48de69592f4adaf8525a818bbc2d167a2945d2576529f951192ed1652850fa6294a25a8497481a947a4ad133229e8baacc650d4a4a7ab32d42e3412696994629f75a3167a0cb452947a0bb4528aa4c250d22644d0b95a473d266459332d429649da925161a0d46d9a89dcad239e85d0d47b89e5ba165b55)
(br 81
(k 7 12 0x7f29c42a4c558e214e49c7ec62150ee723e8594ef321e5663f0315f21c4494f3b73829d133510b3d79853a1345215eec905656661c7de6719092dce37b8c6d65ded527607232a4c9daeca74de324ee5e27c84a66bb2caa4a76f7206a79586495a2b54a428c96ac644adaaaac344ad75528a7325aaaacf4528fa368931f4c9554ab358f93551652d7)
(k 8 13 0x6f42484916f70c99daae4f63e81c4c61a125d14e84a5296aaa1c54d13e539768a0ca2ea7ca76a8d73554a3d18a26cca5284d994a5d6853b14d52967a2669b10ea72e984618de558f74d52d4f54e44c5d4352d0aa62cf6aa29c05319435aa9f1e86b99f35569b484a9647d239e88b29c9ec25ee1eeacc64aba068fcf62626c6f20e67a2c9e98a3ddaa6ba9c29c829ec250e2569b23ea72ea1447d2d4bcba13e8693c412125d8992d1c6619bc8b14a42c250e514a514a8521a9ea5ad528a6a90acf14a60d2b2a86b93c394aca742e34528f34298a679648c92b9ea5ac927a96d55ee97))))))
(br 132
(br 164
(k 7 11 0x1770738c6dbbcc992e36d773328f3735e14b3d53ad63dd374f6be5f6a6a3899a7eb5274a5b2c7c5da36294ad2d61f2f2da4bd53be93b176b9a1fb91ab7dba8c32ee8a2bf8d5f6aa1eea5ad4a59b69d296cb2b)
(k 8 14 0x39471105428855198e6155d72ab43670a30cc7164f24352aa5085b29ca3c92a8296d1ca8292bd92c88539505254e2255129d0bac38febeada8696d28765b08a321c7d25512b50c31f4c0bb36d12a895856a0f24ae156d4e8991862263e2ed6351e3661652b50c0ad70ab2a761b4d0593953a6a8c752992274a5354c92528d8b395a5c2dcb34f9ae64a17262949d3246195659cac55ce7c2adb2f30ab6ca6de12bb38e761491d868659a1aa50b272a74c95dd144292ea5976365572ba266e7365770f9789d2b4a515a52f640a728ce54289bc1569045693a3250e13e9d618c332d4a710c7568bb4e8cb52a263e1865da7461996ad18665a9446b26573d))
(br 82
(br 162
(k 8 14 0xc51b6bb18e992469793a4f6c68585dcac3097642c8d2fc3a9c6286f22d5f3cd7621d0563d3c6286bcecf32ad055dccc8798e77862cf45a4c93d44de63bd56c31763e8bb252c52cc5d98a639674f458613644ba145d8e634d0ab71b2215a6b30ee94a1a9eb1494a0ac7538b32dc42b1d3230281b14b312f6b9ce3bc763ce86969434f513acaee6646489946791b2950c679d6491cf58659047a15a66a897364ab658859eed3365662cd6342c85e1c2ced68b1b6979ee9e93d379174f059b38e7a19ae4ed0559ccd764f51913d5d9b259618f45b86bccd7653d8e4ad130ab91cf586e5)
(br 137
(k 7 11 0x31c7747c358b510e8b7b83d2ac957188b1cd1222cb55db2c33ade5bc95104619673a1863d18659c2b64638bbc8c0c5d8ee35cc78188b1c65dad4c32b33365899aece32caf742c646391932244c7c47d8e71d3d6b458a1b1cb74c8e3584accde6615671ccd2b48c8593a598c738c7d873d)
(br 97
(k 7 12 0x55d64a1c8cb1a9f2b4fc1e6964a8bb6d9473b2964ad4647c5dc8d1b4acd4858f22c69da14cb1ddb635d3b519635b5354aca46983bcedb6565464ac341ce77d9d4651d3350db63be963954b28edba785d9c6db52e7647c8ff048f9c471aca72c66b32d0d59da162065dc3e5a4ecc29cb2d8c8cb57c992333b2ae46206d914ec7176639ac819ca6ca546b95a5653bb68f695a8e3f3d)
(k 8 14 0x2d6ae90b1be9e3bd1743266538f74cdab1f1a66ac346c9b67784150a81a9cef69acc42d4e45a6650d5a558a747ce759b2c4be8659a3e47d354a6ba50c56acd1fa791fb5b1c29cd331c31eeab2964b29a6758c95d2cab594e99aba5994883a072321e83c7c5d773199eb14215a607b194d52d6a8f747ce710e85a6f07659290db5da8e4f9cb1963ad4146cb31e3e23f4f959332172b26e5598eb593242d03538c7a7a671f9e9354ae1a4ac9bcec9fa5697dac958c53de6e97d3c3dcc59ba5f5d0ab659662756e28d2f36d77338c8d922ca70c2a592e36d2f255774f18e5d92e2ec7a2931f4660a0de673cd743b9b2176671f54365cce52d7))))
(br 107
(k 8 14 0xc925430e26256592263e1871f187139a93353d1f94a742aca31966a6a89da14a6c35296292a1ca5198f295688ca149ab2461a9e09e95a8cdb99a7444d0d4a53a952ae04394c58f8c35ae562763286875414c5948c91194a5862de9e9d12961a54ab6d19286a7a1324e993338c859224c92745ba644c8d54acd44e96562c349daa73d958abc4d0f29d3353e5e082964f24aa7487b1653450f75754f1752ece5568b71e685628539a6571c5753cc3c8b53b338c85b94ec527aad19955d866645dd5e662748d2b50d30b3d538644d48c9d53a4f5195698a2d8f9194d54f0858ca1ea797d640b3958c2d663f3512b61a9e538a3516671921e859353975a29e0b291465b8a359c353a18ea32ac4ba06b321e519a6b74c93523f0d0b74eca52a7d)
(br 97
(br 62
(k 6 9 0xc728c518b3499b24b60644cdb206a3c891f4352d14719aca743992e364d551a54639de3be5a52d135663e43d07658cf21d0d4b444d9e43c646dca526216753146dca4eeb5)
(br 162
(k 6 10 0x91cf4d33649ea923894927b196482d1065991485154b272a74629b20ca641c4427290d4a58a39db24647155481996216a8d9394a48e22ca74aa95)
(k 8 14 0x4ac8fd2495a7f1912b91a3e48dca48d8b3d09dad4c56d8b551ca45256a4ecb49a9aa43459d0e6dca58a29663947653953514672a76a7cb55a1834aecb3b2570d0933acd46da76a7cb56a4a45acb535434519b25a9cb3b0ee679cb4f44d2a314d50e6629aa952569f89dd361a247951976596ad41dedb52e5a3967aadb69048ca524a70227e95c65292532d13b53d0e4edb646449cd627810a32c88294a5a24c778ce556a26ca30e2db02cb167a9aa33134e9194a4d9394a4a5a4b52929e89cd7024a489cd519caad4cab0250c5b845491c4424d5295b451e04b29d4a9544e877ad482274aa274a31c6a9ced3f8f95f1d4872ae465353f48e1a44cc29cb231b26289d6a9337255dc2c7e7a10d3a90e55c8c1055a5ac7e6a47d231470f4d4154e28ca7420ab48690f8cad65b59)))
(k 8 13 0x4ec650d4a42158a4e992c709d458c95398334ca799aec6399664aac3cd554acc9a7929aea66b32568ca5233c65db48227a96c8d19acab45989d26b810df5910d62d166623286db459d15323650332c4c95a4113a554583b90a499042149320d644995434c639570264420e76b3353029aab30d5a8b72cc59a6459a2c22d8a4cd742ed573b9964ac5dced5717667b2c8232caa0ab812caced666a86ad50e2ecb72cc4370216e77b268a1a66facccc5b96656a2ca2a6536314c909d9aa1a13a938cadc4653ab31558f83d3cd5b499a6638ab2dc8b156f3658639dc53676b298a63a4e3247cd326acb86ad4fb13))))))
(br 56
(br 76
(br 82
(k 8 13 0x40cc317259b5c6b90389a12bf11f39d031ce1e40c7f6b8abc7d299cb1c31cc3187194f53949a5a1cc7f81b4c6b9a60d395ce58a42cd36190f6396555c7747d034b57e971036b97e618d71eebf30d2e11330ccf391c63fab46da2685a06d7638f738cc730d5e1ae5f98e61a4c9cc0caf699e434cc33a8e71ce4fa58e621e95cf53523f2d818c318f3b17e63c4c8fb5e7231c770853917e75308c7266b31ae108ea9c8a4ca1dc8f27281a0c4b8e634e069cee413c6f34d1e40d0631083619a6639d425cee0b673a5a974e50341894418b4398bf44cdb4152e34d0738d2b9c9354e519416067d2ca7443cd72cda623ed723ee761919097229392ce748fee49ca972d047e7a9aa539339873a591f9c8c48998659984a591f9ca758ee5)
(br 62
(k 7 11 0xe69c9864e59eaf15e4fafc2e96b379262fcc391acc42566558c335e52a2b1433d5e19eaf34c7a25cd331cdad50c75995641d462ccab8985fa8c5fa568caccab6b8590b3353543aa73050e64ba069cb955e256b32ac829aabf84a746281eabcd36a83deca2ec64b2ca47bcb463cd5cab9)
(br 162
(k 7 14 0x354b597463c8c63cd479a4c48d86a785595f238483298aa31729d308af2ac628e3599872318628d8a6c97461cd4e76f12d5c95e1b428cab6ba1a43cbf599943289ac54980f4e549a7673a5ab92ccaf2e8c51ae65354ab2ccaf37913615794366a971ae05aa32ccab6195e5ad234d5194b57303)
(k 8 17 0x61aaaba9d46c88fa473956b9457b544e529619aec50b32acad6193b1b26ad3d5e36433e72ad89904639130b451a27651b4ad1763243ca6c2e521b4ad9686d274ad146698f40f5a65193b290d31e95b2d0c7dc85d8ca5296b94ca2565ae3e176473d07b29629471bc4b69e9db4c51d2336abdaa55425e89a74caad18e0ca56c4d2f4cd2942daee59aae4cd9aa3de462b4e5498ba6d92b5f46de150da58e5434959cae4b5ac2a1aced9462a0a72df44e9b36db797d12bb2937be875416da86a4c6b95e46d0b439bc5d13adb4b83166f9d5b50dae8e55b46a92b0da68bf2ac39986b30c733dcaad16d675ca629234ac95a47851cb9db2a76724ac2da3de3e3e4be56931661749361a1689a576b36e7b09))))
(br 92
(br 62
(k 7 12 0xb28944b95e5d2463dccfa7851a9765998b2a9b1f38ccf619650c9b2a14b2a068fa96bb1903910ed5a683dd2e932b2852be8b0d0b2a8c9d39526294c53963e5bc9797e975755e0f757b5467914a542ca42fd4a5794631d9233cc728eaa1869d186e323e95a0e9372cd4256d734e663949f3269e2fc8720642a8d872d)
(br 69
(k 7 11 0x635555599e452aad50659aa7a96b24232d75599e25647e9b3d1767bc652d6484ad5e4dbddaa850e624e069d18655535558499294b53ee51944f957352893d4b53564ab47199e2ec6b3691f4250d465294293a8d)
(br 132
(k 7 13 0x9f29451a14a5b1414685c2c356d0a39d90d5b63e57d74528a32565dbdd0a2fd3b652aeb28bb16e762ece53b92f7382e8f555448a50953a25c492751a38c3515e4f274b3a2697b262355e4e946251aa86923aa87a4142d142e91a4e8416b50b4d1a68991399955314850ca3daaea58f869ced5747c4291a4ed4bb96b6573d)
(k 8 13 0x7f236871364f95e8917e89a744ea346b99ead26a9e8ae5798a42d3b278d331c9d30dbc898e72bd0e7ba5c7b8af43a148fa3286869bdcbf94a6b5d232234ba52d59358468e613ebaaf11a9734dee1ce931ae9f1a6ab5190355c4bdaf190ab6bcd42ae9a9ac36261ae35c6485cf45594767c4ca31465da1434dee51895bdca3c988ccf467c4ca35da5c33d992789728cca25cf65953b69d74de1264f556850d751842b5d762ecd74b89ea149369a949d30ccc9e89f899294b46b9de318b26151885ced29639a623f3513bdccf52d17f297287f27a6b252bf23f131ca5112919535256e55f946394e863c6463cf447d239e92b48e331313655a1c69a564f52d6493d11fb294b2d28b291c89342c8aa3428a523ee5214d688552cf4a597f290935193b351ca6c6ca28d4a9acb55ac3))))
(br 100
(k 8 15 0x8fa56b28eb091f4579464b977450eb3d1764f6161265dcd5394b49690b3d8f90b2ec5d9ca46d5e63d3cde4dc12642aedee77cac9ba5e55e3e596573907b55e3e4ddad2ebb995cf6120734e49c9e4857b9031e4858fabc8596d55e3ec72168fb94fa23e5998a55a8ce511b49a3e24ce64b9354f6ba81a72af28a6a9138d956bb99a942be5a2aeb22ee8a2ecaf1854a18e99a94de44cd726c44d5625b574ad5e2d45a24458de61a5a8cada4d6b24656d26b591686f12e57ccd4a295055548fa5e95cf612ad17635d3b9989dccc194de458b6b223245d3c5dcce8a25e8fa573d15e5997745848b31b267919128cf425393cabcfa8d)
(br 68
(k 8 13 0x1d4d50c5579366bd65451aa69894b6dae35d961d46bce58aa504a4ab6baed4a6118a56857b14ad208cb23e8692f6baec40d5e4f5295db14438ea55cd39db1c628d74f5135dccd4a6f156252ab2549d07b228ea0b6daacab5ae4d92953d5d2539524759514ad57a2c4f82ee0f29093229cc228ea87558949147511349b3c3a90d0946d2ea7d5e129579744509275176d54a865d74bb32a75394428c72edcb450e5416fa414e5ae97d565ad2bb9d2170a6159db2ce42ee3e95885c7c5dcaf7242cf54a0394e5564694abf1396399eaf1ae2949b9d92b429ce57aed3a414639147523463a9435efa396bab6ca4498c752cf55b09)
(br 108
(k 7 15 0x10f28cb315e84a7ce70af2cd8639d0e55914536527506bc25563aa144f51e4d8fa4e47b18ccf27c9ca0693598cf24c6ba129f5f8619cd395793322c42c255630d450b421505619f42fd9e559075153d61c24721544b5862a85b5905fd94e5415867d424ea17f0946a7453d169988bb689aa5a8b19f33ac846cf612ad)
(br 86
(k 6 9 0x38c4161d6433d0b091952a8618de208aa85ac9443f8c3998c32fcc7378c720b3918f3d84a9422eb233e128d)
(br 78
(k 8 13 0x19eaf3146bafc2bd9e33cb36398a465394b5355f9f440cfa1f4d359894a958b3325a035951c9aa2cca3a2839164291066b9460c67a1d13641a149ea5a9484244d1f9c9954a4b4612538d12b9a8ef41e521c7658c96491a3f3912b9a91f9ca5a6a8848c92d4a54a828a5adb294b71a4d5294b44212c9acae723917e33d5e51944fa25296a7a25c832c93d4b44227a839ca9457842d516b0c77a36214d55798e1de6da958a20e52e57291465791347d2b52ce53d61839252a512ea5a8ad52357f09)
(k 8 13 0x3990a4b8cf81abc1f509639a60d7ae9f4a3a72699461dd1f4bc257e1fc34c6db1d263f9193dd1f1af29ae9f5331ee20cf7358bf498ff09578419acc723e20e8db6d4b9493d15e698c48582a4c639a70b1c6c6a727f61a94229661bc81a4d5e212af13d5794651428835bc9729e99c34618936992b47d2e4dd0d5792f63ce4ce907b2849906439cd5d52c46d266595e3ba5cb235c9d996d31ae79abc4392ec79cca495a4618cf54ac5))))))))
(br 48
(br 92
(br 62
(k 8 15 0x12f9d93bb2aba4ee9b1912e168ab27493288771ca9321473291ae21cf7a78a59dcb489913638498e4af8aea4a94b24dd135e56172cd4da98d6a8d5216ca9ac342cc6710e59959296d5454d61e4cc8ca6ad325cc76b88c93394d95454d5e61264b9edca07e94c3d2b35db512ee518f452062d0a3858bf44d263cc5faacb77bd945a849a8cb224dcb351c83dd2ee52329ab1d92250b54391212d42b4c43ad54a20c69bcc6194e59b95261a6e504e1db1c772cd2e10e25c3c8199cf320d465d)
(br 78
(k 8 18 0x29f2f2e32306a4bd3364851cecaba0713b8a949d91f4ce4765186b5d348f97958626074b53941aaf24ee92c2a9424f3aa499dc28e4b2207134ad933514db89321cc3491b0a4bd2325fb56154d629234aeca5a94f648b5c693b48ca7cbdca1138fd3c2a86a168671c8654c9649ba26bcac2e59a8bf52c43d3d3b216d7969353947294443d6a429ca99948a32fc8744c42a6451226398692952613ad12b6e4b2b88aa0ee73a07230c9dc8631f628c92e264e14b88633cd921542985214e5d69192131f1038fc4ca486296cbc28e324ce2621ca38fcec22656898d7395758fc2c818a39da5b2352889b9489b169a685b56b440e3e8593b9190389964898d78fb266b3d)
(br 66
(br 158
(k 7 14 0x81aaed331c6998e39156c919242d2f20723aa8c940ce755f0a4514f87a2653d232c91353ca79ef3bb89834ad576493b6e497e25a125ebcae2d0eb44ee3e89e35b572885cac95c4d1927723c2971176c9a2a945b8c3126529923f9d95b294c65546392361b953230ca74250e2dcc325ca32eca7b4de65d1454ed46698632cc8b5db54b596b898c3b1a134d)
(k 8 15 0x11353c44e7691d946772ab2d754d29a6148a594724bdab8d25e65497dc6ba3decae51659d94347d671a6679aaf74be9ea2ca47295528cbba292f47d65a4c2431ecaa69850f7ceb42e0d94c48b34d22894e15655154a24ca51c8a321dab0d246b2a9a1233b855aa4ed4525f8d1647bb954a10e771467293c6d1ccb42c69da1239212cea92999487bd3c52932cececd79694931ad525a95967c692b2ca64899ee3986eb414aa3a4852d161a514a390687e14be8723dd4a25f855148a590d5dab0b8d9495d1ee89d946be14b29ab8d08b7bb263228cf72aa91a64390c9518c90e5ef65146979eea59689451976396924ed65634e558549948a4d9499a574d247456355586889d954d12f9da9e89e34c922644ecae58c85dd147bcec72a963965e7bd3e5a5d))
(br 68
(k 8 12 0xde2eb14a521a94ad45948a6d0453298a2ed4a8b0c7328c7368ab288414f48f1ec8a23ec735c3d0825b67a4518e555285da94932eb94135326a886b54b29aa251ab3d228518aa1e8d712ca44ee3e89cf42acb54a4244b576a5146d5394bb8d05a5288b1294fd68ba4ad13095ad9a85dccc9193b8fa9c294ee49a3e8b9e94f4cc8b96b2424d3ba28395322511f89ad45509389a765d9a855175495161a2d4551462a9ca5d968c517f3520626a5a5d3567b55)
(br 82
(br 50
(k 8 11 0xb0cec97a5749116438874991328cc764cd49d8b3898498b68b1dc7a4bca331d931920e5963e35c97d3c97cecce933b2c4e324ccd559545968b51164bca445cb4b21647705b458873bc64b8b12a29aa706cb2d1e90443916604974999225eb313fa7aba8712640c5b458d73b8f431e9e89b263253cd74ee5bad13b8fa564ee4648d19a292332459da8bb3266a47c5d99319a48ab3cc64a6c79a2c6242d235165b3d)
(k 8 14 0xc726e72a16970e535a2c33a1c639a6729ec4acb231e8a72a6a43d2ba48d331ce518cf46396a84a1a94a5a48e7a4a5352473d4b4b21ae7f728b419e565d545879134f529798f725f3d23f294b5ae36aa2c3d2b42421d262d4973bca45196b354b4b24f4c2ca52dc6889b1c4b9163fb5dca252069589edd545878b5798f3c689714eabb1cd3729749583fb5dca0732c91e9340da634c3f98699cad4623c774a56a3d))
(k 8 16 0x91cf45b83d9068e28e47194348ca1a4d13d9a8d30deaa87aa36a89722c3b9cec7729b440c932c8f744c7a16d2d26a9340d1635ca7cacf3145216959e76549a8e5b88b21cdef74b845a4c6f23e81b144cd238ca5b6551451652968d79a964948778df653554d8c965968f54644c438d6899ee9712635a267ba2dca2cb194f4592329ab958e6518e4b903518871468318f4510f63947352287f216a5b1c5ae7642e9e898e784a5dca5d10fa59234d52b5f94923f6d43448d268fc647bcb45fa5f35a7894a5b2f28c47eda86a5af79d8aaced1f464abc3626b5))))))
(br 100
(k 8 15 0x9b2ac84a8c9ca5a8c8958f2829239ed854929e4ceea4ce0a9ec668a26c8316f4f1ae4d93989a2c6b8b74dcccaa35c49a3f1310b61a66ab2064d9196ba9cfa1cf2325691a0abcd148fa573d84a7489b0a9692d2167a4dc97c14819ce44d4f8fcd46ba8b2d0d78f9572671f89cf6f228f2b48d0510744e4648e5739113b2aae48d2b9d9cf3513b9192342cf6c213a85caca7863cf6771f46e92156bb26645a8c5d8b21aa1445a9e114755394b4bd0544ca399a744d90e24c8723d3a0ee59ccc879ce7ba2d4629d8e650f74b8d72fd3a47cf7639f632a51562ac5521f451f5ae28c8faac5d87d55ccc5dd3e2631c29d335d8a74cd573b0bba78bb538bb99d14a7a671352a248c8d7c084f5764cd673b11699c4d4a4ac49a071310f5d97e7ba264cd366bc6489a333da28e531d3928b193e94523e95cf6128d)
(br 68
(br 82
(k 8 14 0xd321655b2c4bd4ea392f9c94347dcac7083d3d0f4bcefa1853b1e3e3de1abb2ca8691f9c92b524319eb149b93a32cbb9493397a5a34cbb31c639295d964e511e3d8c894aece51766297e9d31e3e47c31e3e95cf52d18e1e9cb2985895b144cafc28e66bb86b5c3ba065b97e658c52fd3a3bc86a9c79d3c77ccd7648d2f638c51035f996a310da3b1c1bd162154e99aecb22fccb0d753929a7a66bb1e891aecc772d145da06ae8bb4168a24d1f40e6a2ba81a654f4ce7a1cb6d4f67247d03514a2c345198e5d91f4ece462996639773d1885dc6499ce50db289cadcb5266bb42c4c7196e39d7e6589332c8569891a26594b33925e5f96e53c3d8e4e52b18e5fc3d3a13abf7291b4cd2b4bc2a9652e92a82ce486a0a4aca44999642d14194a78f8ab95cf57709)
(k 7 11 0x2a8fab516e559394643987321c8a4121a9c8931dc8a5521a7d5a82d1547d4ec4c4a86d8deab23e5dadd8a2ecb70b2b68b43da66551aa7d4eb5c146772156e594990b63b915562ad451569917629cbb3990e956a85f98eab19e559aa46aeca48d71ae771363e35d0a73add3b09))
(br 76
(br 82
(br 188
(k 5 8 0x13a51d14abc4ca79358985b98662bce8b471334be32194958f91f89b5c8992ae5)
(k 8 15 0x51422735cea7a31e1b6b26a44d356156d9c8c786a7ac32d486a9e435ae31cd39da8a2d4a2a12bf34cc73285198f1f14587cad1b628d734c69b952b492369591b4aec646cd331cc59d847a530f13a63c2d0d6b8c73150b46d0da28a3c6c5fcae124bd2b12e42a0b451caa28772fc4a8292b290a36196e5a97e30ca7afe9235f0b354b436e5e31cbf2de3e4ae162162644c95b0e460c66b3d18ad692b0dec93b514416529c97d48d499aa7a4a43bc8f0e4a51b48f624f535cab0c4ed4912ec9db652226bf5266a9c9139edacb528ac297da4a7b09e0964a3a1e72a5621507247734fe9e2d44e946c528e72b1e7624ca718e5fbdc5f96e5914f819ce21c9d3bb145996e63995ae28cc713a30d4651d8e590f463b968a13b0320e6198e932162719))
(k 7 13 0x4ad3b4e428e32465aed523246676a79362cb1989ad42734b4f63e969195e4593b93b4b536466266b91f24d2d1465a98b3b2934f2769b21a9ea331320db44e463c35aa20a9e93deca74b24ac719a663c6c71a1697a36596569da4c24bc82d2ca3210b4aede81c3d0d1cb196b859965198992b20a9e9661230c9b28e9db5c4ecb2a490b092f28c8bb3d12ec98baa6c358a5e46bc65ab45))
(br 90
(k 6 9 0x12d13a518b496906da2528cdb5953eb0c99a3e1fe1642d19a786da5f4946676a51952966a594a59c9955b4b2a963313)
(k 8 14 0x14512eb312eb729c288ea35d096aa542767daea661dec52dcbf848931fd0b6183bb150b087658ee7390b5b97ef74b844cd75b97e59b2c61a4d03215a63dc4bb150b18626c8db79054292e81a9c6294e29cc3338eb4725e89897a9e7661ce49ea728c90742e5297b5d8ea52ca227659ca1a9e8a331cc52fcb7a287740eda435054d53d6345f9d43cd079595b91a2739528bf2dd05207351272943412652b5e538d0b795ce4fa2da9ea264cdaf4510b0910a21c8553a12a521275234b68c34cd4a0b4fa21c42a947523613d92c8d710395a36c35b435d4e4a51b47d8631666a518a5391b47d863166630c72289f48f897dbd4b51c7520e365156595c269216ed72356d1861696d634a27d27659481d3d0d6ba264cc4b92642b0cb23aa96329d))))))
(br 92
(br 70
(k 6 8 0x22c6d116ad302426de42576819031b4b3450da23249c6b54899039ea1227a86a2d095d845cd58f55)
(br 62
(k 8 15 0xacad494b0c42ce35f9ee89ab34f127091464650d898e57b896b94b5534d54d72625b65354a7cd6de2d471a267bd3cc34243de9e4650db598684e4c4254643626395ef81d68c313ec7266af07e3598624caae511e49126b52e8a7c650d2324ccbf28e6a86e04a79876fac9ccb59929a8519565b9d8396cb1916b0d08a648aa728cf5acd5261caa68e5b2c650d2cb298f9552d4e596d2c9a90d29e9dcd7224643ceca72ca42c99335d690d4d6b35d2d69985d5668ab6aba555659691353c994cc34e26acd766b03)
(br 78
(k 8 13 0x30ca7a64b5127091161bcb522d094390610ecf27d1221c4b50e1ad1341b0d3322cdabb083d94ca394b58f8b6c7e764d65a7382c8da5b07f32a4c84b9c9e2128720c64a24459b5774b1ca59535128a326a8744c8a4d497ca42293319292a6acb0916a4ca12e72ca27a9aa4cb24d55a16e94d353572c7c24cad9aacb2d3297d21222d94459333518699871abcb8c7e12c515e38cf38f90973b94da22ce5449cc968c39994724d232473d4b420cca569cb354c841ccf32d95451464389389cd49acf443cb51703)
(k 8 14 0xf42eb942e8ca7287a6f0a346503394ca8b0aa156aa2adca1747b09252969ca4b6aa4a47ab50f3498ba91a6a248da0ba9339dca0b2b50595a87739c937299431cc334dca4b5294d56a5d06b329aa1867f729b4e60b216a93729940e6931fd6a1cc44d2dca5d03bb94fe6d278a31342261a1fc7304a8994ad4a589e699ca5a9746a9b47a1b4651742e92691cf4aa9cb350cb2d81a644d98626e662ece34592d395351b44d52d5a98e654c86388b351336b98ee51326399e4ee5296ad512ad))))
(br 100
(k 8 13 0x6546f18637d64618df451ca7d176b0c241770fa2a133d15906f579366bd166651455b5c1ccaa16c4c2aa6d1626c3998e8d93e2153636c792151eaf2662a90a639caab3ea242dcbb1689b2a92d27a96d144191932954418f22d6184d9bd9508f26e321bcaa35c5b5915e44cd729873aed0361d1666112d726c4493713113448b51612d618c723e8b89adc67986464851b78140d3999abc42d8699aacfa4dc4ad0a5dd853925e5e63e95cf6129d10aaa8c0cd4de15e4da273545889168c309d8c953c8ccc9a9549a8b6b2ad)
(br 76
(br 132
(k 7 11 0x72dbc72d2c42b1a1e9ca411552e8cf6a8d54153b3918a4ecf41887a2dcb34284f4e4852bc5991e735a8d71f539087739265793c23d267395e7321a9e84a854e96451d8685a5e5754720e363dcef26e4ec3d1b2de42c2e574916a0cf57ad6722dcaf2747795e4dad49e1caab2bc7293a39ccab539839ad47a1b2698254eadcaf13657ad50a89)
(k 8 14 0x314968c53b9cea78db9d9b2c325a9c9aa13a5972abc33e3e728ca9ea1a8cc4ca78379b673c98e7a58d59cb5c9698a146399659ca6a65175b241444cc335e32c515ed5428892145d1e89999f130c789cd52d5a86c8f21747ac312a2eabc6795a6ca7a86a3313b690457a9e4ad862cc30cca468bad9314d50af44ed6a792b61dbc8995e41587813990d4b46bd24959a6639aa6c814898b32ddae579050a226b32acaf81d14429264ed36619ae30cd7394c7948948f2a331e0a246c334cc719eaf6a8d744c47d0761a8c5193ebf087adc6f24dae89acc44dca4e60aaf6c88736c41d2b4ed466d9cbad1e472a730518a9a9aa429ca2570f42cc69cb19437223c91982b5c6a8db429ca3960aaf1059c8591e505126653966a5953586832eb5055c4e58cc4d3a7d))
(br 60
(br 86
(k 6 9 0x1ae89a2cc325ab51056190545939277295adb4579b263837abc9b35e6644cd74592d6192d14b6759189cd56b59)
(k 8 14 0x2fce70916e9b07d39aba81abc59884abd1e1f452e563dc24c35187d424c34da14579a60de4d9ae61d144f9366b8d3619f49c90b096aa5414659a150361891a5a8cb0c968e3c8a3333ac8b34cc81adac3168899af7f1af9533ca5a72898734e50357869b5d67330851b67352e520b3032caacadb4b8ca5a355059cb0cfa3548292a595c47518639cfe8d8b72fc9f4b1ab391865bd4b628cf30cc5828ea6a9cc959aa2ccaf679653558a41d2b5848dd25868584a7494a929da264a52d6187192ca32cb5333c25afe679492a85a20db427e127d26ab2d6672253094ecc344c4393661a274b0cf54c7784ab33932a4d6b35d2795909f9da6c1f65296b0c24d464793a1dc958c33be72a3338932749612ccf28cea4bd3f092b713398be95559672a695559693090e39cb2a47d2db2d650ab5))
(br 68
(br 86
(k 6 9 0x2d08e8f905590aab6ab33b0859555910b2a882acd3d160ab20e055999b5c1ae411be6608381323590aab6ab3395a8af35d1713)
(k 8 12 0x26d455644d9bc57a9e12657c4eba82899abaaf949f42ae3e9789327c9b958553942ed563d1b697a16521cc5595e8510abba2855c7ca9a772b9ec24214de1c686956bb52c858483f91642c25aa9505dce5ae17739898bb0af2c882d6673331ae89a2c5a53d3326c9caae6ca3e5f9571313940e66af3e8593945f8e75bd2c4149557ce45b8cf579cc4adae3989a2573b2d90525491b95ce19c7b4ad5ebb0674e4595b8394ad762ec2cb3d5e8584a746d90f41c8fced5e3549598d3965f7d257ad14b95d954d10eb6afa1ccb2d2c851294b136bb28e85d692b291b55545fd960e7384eb6ccf879df39848311563f92b810c7c090427a96399f479b0ac8d6499a5624e6b0d10e799266d8cb31d5615f3367ce626b5))
(k 6 10 0x61a8c4f6129f1861684f0ea7316662a161259475534799813294d4298a72eb4b2a9aa2c14fa9d07521482ad)))))))))
(br 64
(br 176
(br 148
(br 92
(k 8 13 0x55c77a0f3b5248da12e71ce24ce784949b19379d8a494373e0c9d9ae84d5c6bcacd343d2c5694327aae4ed8e53d3b69887cec2ee4a72a4daef71ce43d4b3dd2642861d0cb321e83b5c8235c5aeca9acef2227cbaa3049a2c7dc0a1228c421bc8bc685d1f452e34c224dca25cbb14a3eb1cd31e8d333d0b050a331ce5938c32ca368ba52b5cc22173b5495721e83cece7b492512642d5d3b39c959ae72d96133d)
(br 97
(k 8 15 0x6917663ab45ba743cad46c90ac689db488da1eb4b1b953489d2d4fa52872d0d354370284a543956910b911e54a0fe9727c935a90b5682d4d23eeb43494a794e89d08252df50d5352adb13b1f722294ad2087d14a56904528fb916d820e046916e9d212ad1ce79b22b5438b52b43be2e33a86a53c92b3bc5b96a528d3bec3465d352b4b212539354252a24cfa1dc8532d4a32d2b50d6a2950956a8c5a52a352c69a46ba861b76549567094e892c255a21e84a0e6721283dbd4321293c5d4b3d)
(br 107
(k 8 14 0xb7041c0a122dcfb2507b3505d236123eb944a9a636d8e1ce5526649c244a9a576495051264cdce9512a3eb956e9d1ca3a84e9e43ce57521a434ace8711743d2d0514e95c0917576da25ca72dca590ea93eb145985b85dd5e4a95c2c5bc3ca5a7b1741db22ec4f5778d1765b8f4d23dc99c2c6d8a95bc3c9987a3ac1c9fc5d96257330b3abc946298e7d27b173ba944ae1e24e162ec9d31cd2b68b48f479528a5a8699b2e12ad)
(k 8 13 0x42b1a72aa453966559763a8bbd490f72b14638d2b6ab45a869364cf5d91729cb51f4c08f3a916a7526e9eb958a2d517638c72eca9176ad08aae87bcaada3eb523a89be047d72b1537270a950d7669877ea58a23cc52cc4f9f4a950d8e55ca1d24d922ea1b1cc593a9411abb928bb0f50a2edca13eb3166c720a1a52abb4e88509ea9c8f42adc50cb39eaec4a8b39eb2c50cb39eb1d4a21c419a4a1a96519eeab0772258d349fc50eca3490a790d63e91e1f4e727e865d14d659a6955a9430f792a7acf13d0873f92a47b3966a1b2d5b09))))
(br 158
(br 145
(k 8 13 0x21f752ce62967633dcd32668b863b1543538a718f1743c9c554b38bc4c598bb10762a8659b642ed8a14f0f4dd66a1b2c31e2ee7a2863976d939e4e32ca1966bb28a55b1c82a1e1769d3dcd38bb1676a518e4ed03698698f555093b29ce818673239cd51e6719cebb22ec7276d330873842aab14c754ae458ca198a311724a94a615d8ad2958e0a5c5dcf4310e4ef3629e66c50e740eb252d9c81acd3a24d0322f3b698a2a744ea548ba95b2c3)
(br 146
(br 89
(k 7 12 0x186c505dd953a569530909d2a473ab5ae79a6626ed7ab913b1d643de2e4698a36c3d425520baa9235934504793e8532e162df27828f72b2b7d5e2622c639e463a1ca2bde2ea51173dd763256335d8e5190344d173dd52b9)
(k 8 15 0x2ac619733f2962ecc9af9fc4161231cc332d4a5ca7c26c8754972cf1525690e6194a3cd034dc5dc1d7210ea9212ad10b538c93960e31e26b90c7569e6a5c5a3c18eab2dcbb146638735d96527d6e771861ed768321245d090ea9d3a2ec7bade33927090e793a663dd13abd655a595ad08b3510b95065d2ecb091b246b72cad14bda6a8ba0645e6f59548f7274afaec5bc145dc1c33ab254c2c4e9526397717528931e681a9ccf08fbdaca39aecb2a922eeaef75cb5c1aebb09b1ddaeb711753b0d3a1ef091272ee168bd655a35c5d997095486baec549465db2c85a0ec720e8bb0d4a1ae47aec8bb0cf340d736714a0ef362895249937ac8b9a9a8e274a921c9da4e9b30c30952b909d2ede6a58b8a529c8f14ecf14a9f744548bb4788f33ebe4fe0c528a9afad7698586b937955645a676176f393a945dae60ac5))
(br 147
(br 97
(k 8 14 0x2ecb721e84a2ea720c83ab28b9aa952e418c7587a0e43ca72562e45d3ea515739f323cad284ab45694a29cab28c9f18e7293ead254a56ba3c5298e42d17424849e484a551336d3ab30afd244fced5785a06214a6c0cd98795f838a733cbb2069d13a52b662f6721eab88bdccc9da6761ca64a7483a95b243cac9e695c5dcf4313a5d853a744fb662e29c2154e5b94a9d1995a53abb1925ba8e52b661e2069d3660ec5)
(k 8 15 0xe7173030b385a0eb5a6aa3d745c8a2548ad31c85adcb92926caedae11cd7b391328ce3478739b2bb2e6c72e68618e6793f3b53482d641d53a5c94b6559c242dc5693abb21e83e542ecabb2a77451ced798d2268bc1aaf596b8c91aebb1ca4aade121b65995a55b24bb216c52b26aadd363546b966bb3154a28c0ce645d9847b9aa6299ea929b095cccc2e53e678a1b15560ad679eea925c62a75661de8f1e67bacc72a56a39e656d0c3dd723cd4ac506b2e4ad27495679654ed496a9562554ad75d8b352459b64f7226cf09d6cbcd6e40d8f170c54e8d731576638b9152c521e84aec6d9c6c79d85b9b663b147baccee31c7bae4b331499a0e878ab2ce2e33e136521e1736584a0e1eeb38bd2499a2e84d5d0a2ccbb05da94878bbcce36c8db27c62a6c872e606a7))
(br 149
(k 8 13 0x58d45294b92caa98b39dc2473a9c4b8dbb79455d9a3819639a8bb52ea61a56d2e69ac31aeb59459982df4a85166972a46baee1243d0725d031ae83aed870b1655ac2e69b330ad5da96c36b9655ac6dccc56b0eaa25c9f2dcf759c4c4d9726a94b2ed8634c54b5c7baeeb2e3d4a1a661d156e152d7648a530cb7324b398b7f3f94b5dd131a709af8a934ca5a66bb0d75d8bb61d0c5dd5461b15de5ad3b1ae8990f55e77b9176c5966b398b89212a285d9a6d7c7a8e2ed33b5d96de14ac9a142e74a972a484a274b0d3b59936f362a48b349aed3f17)
(br 139
(k 8 18 0x32cbb0ad65976599cc1e65d8ab95bb9735245b93b658484eaecb315659dac276cab71b24eb268a2ecb30bb2ceca81ae7991765b8d92ec9d59e0c42cb35493a5da9cd3acb5c2dcb3399732e78334daf132ee40c69dceb21cb8329cd39d859aa4b9b24ad849432ce269b12a2ecacaccac992a72dd3a274bb56b0c22dca395095d8715344edaf0b2127bacd522149369ae422db239576548bb13ec34e86bb2da6274ad1aeb72b29db146b93e56accf22ce262dcb37b8d32926caed2aa51966996616669c25361094fd4f3342cab2cc62c0c4fd52d915a2ad8a5bb9459a7459b1c4eb4dae16ed7266b38984ccd36baceb71496bb1c4e98e27da6b30d32a5ae9db154a1269da06d739ce5206c720649b4d7337)
(k 6 11 0x5bd2624ee65dcb9d7d968195f6ce646199e6d9774b96e5560e17765365de5654d5ec6cd54b39be0c3653b52972d30e5aca7757))))))
(br 154
(br 178
(k 8 14 0x53d871732513f53cb5ba89d2d44cd525696a41c0871aa45ae04fa1335db2c4fede93b654a0d367c0c99a4d7233d0f1675f5ac67d3c3c94a5cb0e8b13246928cf067c3e6783116729ecd3898719b33b2666c9c78333cf3592563be26918ef4ee3622733879134ed599f8878ef3b0faacc0ce70c352b664e17659992548cb52973330f24ed4a5cb0e8aa310e2a4b53ea4e2a4ad4d893a56a92b5ae4ec5bb64e724a8db2d4af7)
(br 78
(k 8 12 0x7d4345d9335990d2ce4e9b306958b3699331ed2b5cd2616a639f5432ce06136b72cdb31320e33269cce2629ebb2cc28e665390521e9eb7958b326c5d9c4a38f7abe04690b7c89f4ab9ceafa6f5992b5c364e75650e20e86c9ca1966b3c6d234a86924cd940e261c4791ce9515b592064a95444e06499ce7d51b0c6196a5981d154d235cabb1cee1dc69a49ce2ccc36c882cad132271bd48e7728b31dce7364eaa5)
(k 8 16 0xe72b4b52aa35d5a3115a5aec44ac81c4cf7998f719713ae849a071349d6aa9146d49aa369ca21c92a8cba4955dd6a0a5745b973335492a24a9da927739d4a14b3b1ee4ac9c5cd261ecd381c4d6a6107d8995993830e3695a4acb24ee752824a955a7535a829ad5492a39d4a14a45b2cb99969340c73c9c8990b3de1f2b18e54c8c15505aa8e7b3c95122b4598ee49523659cea53aed4439ae368bb3a913469274aca32b27b8da9b2661746dcca56174e61b5371308a87549230d792a4695c2c3de570f0b350e7693c6c2ce4a2cd169990f61c4d4ad9)))
(br 146
(br 92
(k 7 12 0x147654a51571eca74786724cfe5d0d79da925d55da3eb46486f1fc7aaac140e653a1c3fa8cba28fad684b5296ea2960b8d0c73271a3e8c5b1cc9478cf206c7b38bb2d4c931eaa8909faa5ae4fd8e28cbb3dcc712eaaa8e5db3c51976c9308aab1d136510b39aba574859cc85d9c0e3ab94f3b54d650e45d571768d8c785a2f3b176236e71dd2f4916e857b89f1849713ea5a92a3aee0ac5)
(br 82
(k 8 15 0x7f2a451e4e99a74a328a51ece5661a39d661deb36c9332f63113a45d950d53c28e76f76baec54976434b335cde35ca3a8a59a1a6b9bede0ded7a78f351d1e28d3e3dc55b64a79fb2c29d374fd5a1f48f4f88f1f567a39532cca313fabc4daec7176117ac9e46b9671311ea36c8c736c6cc4c6c9e458db285a8cea2b27944c9db6ca34eb0c56666619470f71a9e46d90434a9359a28871e4afa46f71523cd64db415699d93330d6327ea393351eae45dcea4c9c8b8bb34843c2d0545dae35cbb4ad564153f23eb73bc68aea2c3086f4fcef1b29f93a744f9de3dc8737aec378d91a88a3eaa46b93ec70ee538ef0450627cfa38a5c4221c791fc658e2bb0ce478e29731ceac5)
(br 90
(k 6 9 0x599e6c52b2a3b3cc714743867a1cd2ac859ab2cb31cfb1318a4e89d3489338d653149d3e96551c89cceb2c30fec48796b76a52485d08b331e438bb4ad6675b2832df4d0ab2750b643d95121e53b09)
(br 86
(k 6 10 0xcf2246b9d4aa9af651652257610ad74e9a431cbb3a9122cc599e53b090ea28f2755c5dcceca13735d9c2cb0b44e6660ca755e762dcc79bb5c2aed72ee669bacd3b59)
(br 78
(k 8 15 0x59ced232346b89e7b8b7438d72cd46551ae28ed7be8d7b28bea1c6bbdcaa6929e778d716879ccd37be94728e51e669bb5eca21c7990adb266cc88d35cf6abc4ca36490d35c9b9134ed33ca94728f334decad90da388d23eaa599d487f53c6b8b499a6f7d235ca28c6baec99a6ecc8dbabacc818d71870942a9ceb5906bbdca321f2a30cb285ad72066b96f3dd0bd2b0ab2ceeb21af132df0319216e62ccd2b4fdaf650e761992639d4fb9105a31d1a16ed712642b0c939922dac8b70b76bb1449d4ec3348c32ce127909b1c5ae598a72ecd215649d4e59cec2ddaf37ac8d7324c729c49ca36badc2ddae89accfa2dcbb2ce1305)
(k 8 15 0x226848fa1f71a610fa1e82aa6c871f4c28910e26cd77b853e04820bb209768a10e7baecd230c4387b176a74dc9c539765bb5eb227c2ee4e9b44b1449d3649d0e2dc9ba76a3b15ae35d271af65083cccabcddae1769b21e4ec518329d576b90e4d8f70e6ca08a53a769bb5c4dc9d8a19ac8ac8d721cbad90acb5cbac5a2822e267b835308b72eeca3dc792b25d03cd551e419b4479264562b5c6296e5d8c59384589a1c3290a6584fd4e95b5c6d9c727628f75da6cd219ec92dcb331c1dd8a63a268713e53a5631cb3898c793a6c228b72e8c23dd3fb294b3dc8762b5cfa226779847d234890309125d1f48a0c2c93283bd924d42d9612a9))))))
(br 162
(br 134
(k 7 12 0xacd345352aacaecb2adc42a4e535565b9231b73310f275db146994624f595da94314cb528a51750aa910a3d29a6c59524f4d4a9122dc4daecacb14b2a155218334e273329aba8b33ccac5996e61977274e92328e106cb2b18ab292a20ccd4ba918a5954d4e889b6414a751a226d944b2555)
(br 130
(k 7 11 0x26d76519136cb2493a562ee4620661425b5448b5e65810bb95c2466495c2472853945192b48d7672986cab91ee5d851d6e599772b49c3ea8659c8db22dca192b6baed12a506a9a6b7166bb95a362dcbb93849daeb724e35e5691aec4224eb72edca212ab0f33e912b72ed929d)
(k 8 13 0x2a4a52545292a8918e5d8bb3dd4a2a5736518e4b8ba4a842b4c49d0ebb27693b1f022dcf257452b6c7929eaea1d52c51525292a2a5121767ba945d9eeb9b28f47b965ba861449271af4b24e871ee971eebb628a95d53ac90ba4a82ed53a1448254f7dcb125d628a54e9333dc5c8823cd1c1e586326673bb299d4dc790c562cbb99aa6b2e51124e9b21e4f71126a93a9513ab99962949d6c86ce658352cc19a76f0b3b3af6bbb2c4e6651d6528f371126c93ab2cce365645cbdd131933791860e176b48d474ec4edeead93b6ce544e9b3890cb1aebb5499216775528f75cd965709)))
(br 164
(k 8 13 0x1755758d0adbaada9d35a2a9bd3e8b5276da594b516a5d2cb754157214f5d98ec52eb650f4b29d54a610754e98a56899b0d6a24ecf38eda274c5529e4c693a62da461965528c6a94d516ac693b7513a2ed4b65938c30d5619af811f46aacaa599c3435e967b92a266b334ccb9b8c2eb54d0ab5dd946dccd378d86198e9d2baa514a1eb1a56e14bedd44eb5435d0a6a8a3bbd075a947528d75cd964e2b4b5e956d1b2b6aebad0b92b5ae59df46a94b619055d87d2cd6a5d54a10ad75cd965709)
(k 8 13 0x17f2decf18b5b38cadd0cc2acb4728ea1c8c22f4b55ecb3734a66d63336b1b16ea61d7534cf72262d47d295467ba76cb33175ce8d5c697522ce5b287b97572d9472e349a29499b0a6a94e3494a851765bb953a35c939aef724e4cc9bd3ca76b94adb16a53a1d8aa91656282d64e296676572965568751cac2afac516a5b4ea56a774a16b6516a9d16ac5ba842a744a95a5a9d46bb145a8d7629041153a268d7629a455c69e4599726b8e35964e654b91e4a92b671ab2174a95ce34a39c7699d96518b5b5b49dacab995855a6d13156c31868b8c91a69d89ccc5758a0d285b28acb1462a55b32713b4e8a5e06ca35cc36ccae1b4d)))))))
(br 148
(br 74
(k 7 14 0x107104bee750d0c59397d61c644ee5a9ae44528c5938c5614a1b3abea9658d47356197d13b35615af49093ad4c54160e568828c943c88db1b6c561505a48a596db436d86112b52761222e84a75af4d117156cb2dcc32cd4a10746d17b3a966db0cd74e89d3942cda64e9cb6752d8b45)
(br 130
(k 8 13 0x1735756c49eb78524a4af0b4b2a73516b53f0b4705cc8c6bb6ca7927addae761a6b99981f53ad71aeb99bd94529ae0bb31e7619c7d6ba94c5d49cd26e83e1443966314d79be7451d8e629af255cd742e4ad8495753e764eeca4650720e8758c5ccdc529074dd733baedb4628d312b69d3d72267854d56d18f5d18e5cd3d4a2d61a7855f69f4b2c65f69eb6d5c5c8d352d75af4916735f1ed290e599525289b2ccd74e8b32755b59c4e96635e0e77d3c6bcaf3a4ad0708b5c9336b2335d0a569d3eda35cc710ad316663a649d1ae77a969345)
(br 109
(k 8 15 0x29f19136286ad275866ba126a5191ae893ed944eecb6d0d78c8d744d743175244d343149b939a561525619af4909b30d0a4494d5159d5b5251274d8a5d9545575af19225521a52d21e2a69ecb12e728aa771435399659a154a295272dad4a92c335d5a4124e49d6a136515af191aea6a8a89549745b5495369e52c73d0d6d0a5429cea5da54d5264e26c8792d83a946193652da5492d6a7db67652d431ef3b5a432d4b49535af91)
(br 81
(k 7 12 0xa1b5ca3a86a6a93832ca5756da39195956da1925a4d9c9da4e43dae5a54d576134b0ca3a90a0f4551e6515a663a147290a6d5c84dced270dad7548c724e8b0d74c8fb5d4946bccc85b0d4a4d52524e6b8f41f8b6499b4496d2aea92855690430ca55a4a5d956d9d8d931c50ecea5b0e4e52d0d41c9da670f6be444f8d7365325ad3349509548b4adb0949d6a5d)
(br 67
(k 8 14 0x53c9da6b572cb432daaed1c61e6a92d2434c63a6c67a5d0a18e6ca153250d472cb4562925136c73955a314e554877ced270856998e65d14b19a672b5d4a4127635d699a925a4e444f8c72dcb34c89b35d276296d5953551552425275a974969ca8494f5248ca1aa493f0653c6be1c92b9509ab85694abb3286bb9473aee56314a5698d34ac84c950d46486da49da4e4d53b49d63618c56bd248d8c5a4a335d21286d375a157639a6b91665bb144957244a32a924e84ad4ba2fb274ec959a6d71de42d6361a4e9d9176bd9492a1a9ada46bd37234b19e6394959455a6e765355d84a4e0eb65395ae19e84a1442a64a924e35eca4ed27ae86598f25a2a946399e6bab4821ca25c7a42ae42247a4baa484a4eb52e8a4ced2714ea7b5f22f7)
(k 8 13 0x1451762ed666528b571579da8ac712bb2a7628659a145da2b4c6169a216ba256b9b2c244b98e515a64c8e55493a32d5a9b169596769385bb4cbb16e55b2cc72ce8a5a722a50655c9522ac7b3cd4a56859a64a92e8e517365d69352a6a1d954953722d71096b92567885728a9314a56c88d26d763bccf6998355c619ecd36389b13a464ab9dac6c32d2a6abb092c64e9ca69a12d7d68d342422ce542552d71a69b2e8c326c71a9433d87631573b16334eca34e92a6b5f22195572aec728ad30d3a290d9da4e9b28ac8a94b2a9aaec24528f35495a2a4ba3945cd975a5a45cd954dc8b5def4b))))))
(br 164
(br 78
(k 8 14 0x2ecb32b48196a21abba785dd657592a2e1b74f177254cd174dc9c71a06739ad6444d75ac8d9c4364e92a6a13ca734e5b5943871c9cbea8b334ad0d1038fcd4155c673a072d4a925514550b47d5183ac95b6c3051c7d473dc515467bcce3221caba671f20f279a9274d5371b651cce1a5f50d3064f29c5b95b5751445efac890355e0a55322829f4428c58297d156ea6992b5c47d769590d4d4bac95ae5152735c8f8c34fced46075acc952d6d896a1b4f1036bb224eeeb2545d0e314bb2aed71774582a9435efa214539d4a509e53afaa6ad74a34b276a925c297d14d93a56b510b8520e3de3e8db575a2dcc7256bb8298541461b552b09)
(br 108
(k 7 12 0x13f2b33cb727693b1cc316e618c73ec942eaea82d145b98e61a8b353241f64a4368ac525620e8da8ca198329e76a3a1c31e7705929374ac616b32527693a6f5d2677d092d667695dd61229e61c7c82a9651cad2714682c966aa5)
(br 98
(k 7 11 0x1a663cecd729e1eebb31e4f7d0d79b95993d746b9539398329cd331cb59d86bd4d3b95dd4ada667bd14a29452e4a59d895999376993334c6bbdd2e24e872e56b0d12b215726b8db0c2870aa188dab91365ca247b9b6855d893a1c55d2b7b92b43ae56a14f3b1af431ae52d158f25)
(br 198
(k 7 12 0x9290ab926496ad41b74792b0bad18552a5484909528acc26aa49d09264956a8c342453a56afa2e36e8ea52bea3ab64a751332b2b39ef373bd2b8486aae46ac265a2d5a52b355868cf32cc745d4792a2461a1a8488ca170a928f732484a65aa4d)
(k 8 15 0x7bd54518da2aa8a6511424b546390d0f5555c9170e3a6cb435576a3c9d2b84ad4258c79391a4d4c249d2d4ad8535612a5093a57095a89236ab44258351884a8c87b398551486d55ee2cf35d691f59ca2a145d1f435ace3e8ba3d5560a6f4c2b2d0d176951ae424d71ec154a6b5052359226a2e98652cec3dc7b275a94507a64c9cd70db528a5a2a4e6b9245f56a6ac241aebb1e9725556a648a52d55b5925a5ab0a18eb9294ad928d79a8d4993274b5abad1095c9325d14632cb7699aa5696a9544839c14c91b68926830e5ba50872cd7663c9449577351631c759618c71c6c393851f4b255b612b510a2945756d24c25761af2563896adb095aab4425275a92ad5324eba1)))))
(br 172
(br 150
(k 7 13 0x13c54ce3b2994d361c6453d8dc88d332cc38ca94950a592b228cab46464e84b1a5559163572173656355a4d0b500925354e52d6ca3571a2e53629c496cac6ae49b9391f434c6bdc5aa6692a8c5391f4369e32e2e92a1d4a26e86b3a92ad492a9452ab6124252a8904f29e4a2946ac250d18f2544851a4e9b0eaa50a74392a51b0e3220ea529f2715a8cb0f229d)
(br 162
(k 7 13 0x41cd95545d4d3394f717634e667be846797765448d3394f72deada8e7bc9cc3aea7b9a733628a71af3330c40d4e91a6e60ca734e66592d653986e54ec64449b24cf0b3522e9a8214e75db149d3664e366470d02a90abb31c2ecc7c3aea215ee211735c9135511254b958a294896c8c538a44b9446489c190353947ab9653b25)
(br 154
(k 7 12 0x3ddae91a4f9d10f3cd6a294ad2490f35c3d2b553852675526635d231cb27ce9954cf0a24eb52b4a592e84294add09d4699caaa96334f0a8696392843ab463d8cf73949a24e61ad42c912aab22ad11247f2286a94eb652fe799ae3a9ca5692a26c228d272a948fa0713226d7448c19a713266348fad729455e3e499ce81b0cb29d14a1ca4a8aa9d29512d9)
(br 166
(k 3 4 0x3649d13a8bcdd27)
(br 146
(k 8 16 0x77a4ed93dc53c7c59583a58c72e6ba394b2dfeaf8b2fe798c52e5ae1df4bb18d73ceba2ee4eabc34d7b06b4903b1aba5cd7f56e4e5feaee32125fe4e306c5b18d72ea849cb7fabdbc33eca35e3e64489cc87ba17976856556caf90babaaf1656c55d94d90f33964e465ae9dbe8679debfaecb9d8cf35561a424c32c6799ca56c9dc62c76533c5a9654285d3955554955b4b15734315a58cf32b54a2761210e5fd3e72b14c7938a795a5919e7bc65ae3956533c6baaa72b1573371665ed3a4dd3bb19372e5636b89b13a6596ed730cb9798c5342ad186b50a962ae6ab330ad294b5b298a294c50adc18b72b6ae49d4e9d2c8568eb651c649d8ec512673b063d94e38c89b0eae9d8c8639f45dc249b18e84a94315c6b78db63c9d12594cf16a428cf554e554b157347)
(k 8 13 0x15b59585574be9867194710e519b76556e062ba5ab149d4294f29e61b149d739a11d4a7aff652969d91d0c58c9d56d05c295b48c87943b1c7eca2b7270a793a1f1fbacec56d05c298b5fcb5a9cb521f1722e45d6aa7f6487aae6994e3149d5aa2f85b291753efa1123ae34cba3e2e4d7a3b14e28cf7270b65aecdc5298f32563baaba2e4d5146a52d6ca3dc85354bb25c9a2d4ad1467ba955d14a5add4ea116baac635dee3dc9b44d922aef758f1aa90553ceea5bd5fb1aec2a8da5955d42b4c5cad58a1866b94b7d2267b89b30c7d29547651ae79ac65add53b33))))))
(br 180
(k 8 16 0x364992a4c52e60ac88c52e51706de157fab8dba78e3adcec2e4bb37075137825c862ae4ba5acdb2972343b2905343a90ba1750562ae5911a19d8eb1722e256db9da862e66f65aac942cba92e66e596574d14f5949d13bc12e6563dc3dc9b6524e959132cf8730e764ab14958e54aa763218a6c8824acac739b3278689db14d914a57d3b629064b451728c90d60c84bdd8d6875a6352a082c8b1af7268638a3619ad70612b525461a12ad147c687b90591b2a94ea5345946495216a9a9b914ecb461aca6caaa9283a85d1e92a52b643a95a5296b652087521a8292a9d1b23a9052553a5924a23e92975324a94a192569cb6526925434ea41d490d49413627655c893a94114e52094b5c889ad4a53ad94728d72c86b964aa52a772335)
(br 132
(k 8 13 0x2d4891125a9721d48282e34d909d5a94a134a52d46ba745293a5916a41d486598ea52746799663ad5121774750ccf31c895cd94639722a4ad19e33d12b99d85c9045c913ad9b856996595ad2a4ad5da24b9a1d744a8db277552ed6a27644aa4b9b29b24ed343fab656cb220843d2c86a8d126b45d2244293572082ad254a39325692adcea44a89a6a4eb8d0cf28c991348213573651957ba9665565519b94aa26aa51c38d0ba18d559c3add68ea315ad48d56a7422e444906ca4ed2c3a93adb256da5958d2745cb1a52c9544d569b2d)
(br 174
(k 5 7 0x15739e4f4724e6bcdc51d8a45d23b2d0c28f7d2958a49d332244db2a0b45)
(br 162
(k 8 12 0x21a67d6d333dc4994e2e5ee5d18f478fa6b8f7b3c146aa541eeb932891bdd4a2a4992e83290a3dcfab92660a33cbb3dc67976a91ee9926d942a9ca248d50f4e55487be3c5499e7ba1c328aa6ab26ea18eb92dc2287a72aa4ba1aabb2dd2a891de678a3999237b85b9f44dd9c7bb5cb3828c313361964e54aa7422ce56b855528729ae9616c5bcdcc92ce2611672aa50e24e99d4d477b873c9cadcac899ef3317d24e563de675311336eca36d4a56dab3bba8c72dc34d0ea72cc116d76d86bd96264950ea92e8bec9d3b28e7b9a64b93a5912e213952ac5)
(k 7 10 0x10559d3756c99a6e95d2c9dd3cb18bb33cf78ba47432c66d9ee35e96b384f9aea92d4ba26cd72e60a11624dee8724e6be3f5b47137a9a8e17643d2c4d98652b6c3e94a5ca8e7630ca336ec62665d99edb0d35cbde9e0875a97452a54a7a965192a891365294719f4b619d4439464aa76db2d)))))))))
(br 176
(br 56
(br 92
(br 154
(k 7 12 0x5653d0da1f53a18ebc9154335d5a31ca3aa8c4b2913394ad4ea7a190275af1328c899466f9989d2b5160651bcba22b3e4a08acf3eaa4518d51755208f2dcec92a669339d4a24c7393349a953a40ce7146933e9849da064f47d2b44adceab91328e769d61929ae9292bb3d2ae109ca56aaa310c34e9a64b69)
(br 146
(br 178
(k 7 11 0x9fc4d4f5648cb0e9bc9c648891f47a53f1aaa9249e9aea794793864565864f8c51a48515a3d499592154a295990cec4438de3dd1319ef3498d75586b99432a2e458de511ee9f9753e35d4aa913f899479391b51e9e24ca523645a7ec9d88b3a1ca34149fc4cb3a0a8997f4f23645a7e4ec9f1a2749d926a5ba984166779d8891f49d5789d73845324a54293346cbb1aed8aeb4b147c3a0a4edbd2709)
(k 8 13 0xc315a932fa9f13e2529f3e9742b47d49986450fa22e93ab8c714b5a53749b5e7628dcea511256aaa3686b20b696641a84b8d206ccdc53a8d0c327c8d378829143e9748d499571af3b146e7528498a53e95261212308c752952c54f452953290af545684f116732ed034e87a11a9dcc8c52749231494cf44fd3b8284a9ea76d219f3b13b7b90ec52753d549a4899474f4a2dcd5e4cd3d8189348ca5077529842e94aa921694a7b699d8216d73ba9451d9e558f735d4aa927b9927e9b93b9eda6ae4eca3c9c3153d5291b4520a7bd3dcfb9072648892f2b391e3dd673d5648a21ca344d59be8cf1a44e946393260a1ee3ddaf5718e6bcece7528479673d2d284ca489a751a85))
(br 158
(k 8 16 0x9fabb372b25ce272303122965bcabb270933598a59895d15271b8af31c8a2bd3b3785294ca29bc33b1226939553146b256b3298932948a48d1342cab2ccdea9103a2a77690b395a469da262ae4e6118a598c52ce569490352d3f918c9207239389fa4f65226af2273b40ed649d2907b57a7681c8eba8b0d9a4d6b51c9d90ab2a9652157ad53438e8f65939430855d9a6c52ce57092862958a598a558d3b9489d15b2ae7673a94ad93810a74ad13b9913a6191b0c77986698a9234a52e8b37b90b42563958c362c6798669d5481d0c2a6b2528c349a3c9daae81ace263249da9454d664e14a54a7cc9354c334e4733)
(k 8 14 0x10aa90615c53a429aa49ecb4d07bc5d4a6a8ba40c8b176679ef170f76bed512395996547d0255d576679ee61b293a5d46293b715349d91391869c8e57658492710b5298430a124250b6511630a1289246958c22172bb492384a760b4515e1ef4f49eca53dce30d6520f5d9d87b8855197f072ae9d9cf37099adebb35ecaa6adb43157beada1de7ba149d1f4a5b2cae122ca9daaed518ea506f45c7db3a1c5f55dab9ce9dd2c52afc73a76a3548b31ca829056b98639505ab87ba0b4f1de83c26ca93186b69231ef6bb293741ebb3b0ab274a31c905228254154a85051a0a851c8bae730841d2b5ce8e9babc429ca62b9c2fd4bbeabb57107b5adaaeceed329))))
(br 68
(br 82
(k 8 13 0x7bca4acc64af9e682d1489ce48693939dae659924e53d6289eaec9eb14de21e779cebb314c333030aecf71930d4168a26d7924f672269389f9dd0c93a76c523e7a15ed7948579a66393b851ae47b950519d65aae9dd1435d761858b659cc5c55efa1d61a31479416ba41ce5176639d58db2882e143591e868cb62df4838e3beb5b5d09b4a51749e0e95a27659c8e50c59cd6491a5641d2bd4a7272d968a23c95b5a94b14638bb4e9a43165631e4e3be536512b34d76859ec24309a65f992638a927461214d3126bf3245792673893b295734d0ac73589f1d4c73251e56c7f34c3393e3ab1cc9868298de5ad3722abc638b6578d33b0f254a4c9db9d8b25)
(br 132
(k 8 15 0x9d90ebb28c155163f90a2af296b8bb20ce666ccb25d0eab20a6c89235c8336851dad373a90a46d9e20a9bcec49cad234fabc0943d428ca13d2599eaf0876d99e931266510e31ccb33d266d19e852287b21c9f28a72a4a32a4c43934ba21d8d53495d15aaa90755593e5498d535456aa545d8db3d853676bb35c5dabd3e2566b855c686f12d239c9a437a86868531bdae39559456a8af2ed1a9d13d2fcbb31c9490b92b3cd64a6864a5aead)
(k 8 14 0x1ecd32aa62a7a9aa333305d114d55498a56d3cc298ab2a9a8c8ad3167b17047b3aaa8684ceca42abd8b2511644e862baa7abd8a2be1b6d067a146d228932e8a96a85d2359235d8b450f691a3218b391373d4666621a9cc9d234669e1947510e6bb162e09ac909cd955ec5928d744c4a58aaf064c369a2be7a94a731729a94a734f576da194d51aa9d272ce9b2c913d4352557b168a2d15e26ad710aaf125c6e653a568ab0f48513d57b1457a74ad6c835d565155e8502e88a3d2155ec50d74287aad1361568b157176ba767269116114532599e4951720a8b4f945498af24f25439296b89b2ac29a7c45d5e18557331562ae2621b39579368b22643937256493345cd721d2a1b38d15739272513553a1266b0d71321c465168bb5d5a55)))
(br 100
(br 70
(k 6 12 0x15942546b30852688990e49214ea9eabcad15e394a3998af28e7a9313508a72d155e4f55ad916656c2c208d94f441a284f91e49214d210a6110b3d52945394ada8a490a36c926610ca95a1612bb)
(br 86
(k 6 11 0x4ccd9117caa1245eb242533498694248bd659e2fca928cc785c942aaf23a869d494a1d485a1ed9accd51918628d5642d8e425551ac4ce1252ace6f3d)
(br 66
(k 7 10 0x2cb251258992b57cf49ca4a2692b5152524e92d954d9ec24269b27d17d1d6720d23eb6c549774b09eabd64a392887abc496ca2ad373ac267ac50e51caae959392cb450b38bcf5ee4f4928e44ce7b570ab9ecad760eb2511e59cf616a5)
(k 8 13 0xb29a6133d08f34c9443925849349d9455b46928a46cd2738986c98b595b45954d20d15ae2564ae7246d27a689392d94398d2a6cf6126524a16ada4f4d910e41a291943445a673d11e21a8baca8b253488b1fc8717692a8ac52ca610bb92a9a4d24a49565535ad3492526cf6125d28a516662cb4509b3d849b43168a21345465ca266a79ee85d966a4ed031849da076542cc510ed9929f43dcbb4350524e998e51247379176177338692b84d948ba9e998ef84b168a59456e5691b149195b95aec4ad8a3a92344ecb339c90b147332677929e21e91bdd0b2ee67659a84ed524ed46c528e34861b2aec9dc2e4a226938f79dc5c27f1742e8a93a26515712ae77330ce9f8923c93b54c949d93b99893a561ae55ad848ef928418fe4514c479bc926910742d139990b92885c952784d967aa5))))
(br 84
(br 82
(k 8 13 0x176728a7a66c5869334acb2ea49b8c591a6695884e584d1495afaae8afa79176b96d5767651ca3a66bb15ebf1339da12a7b2f1a2fcbb72ca4a793715d83ca45dc9c65cae123dc83ca62e4a432e0e86b1486a26bb99ce41f69e0c2bb99cd485a2639e4e31e7618f270cbc69cb291295958a65cae122bcbb22e958214e64ec599cf46b93d4a53e27aaf5f88524d731af571296bced760b395a3646de6af1171bcba35c8a93246b4a6e26f57c18f63bc9f95ced8b25)
(br 106
(k 6 10 0x10d4649d90f93cf4247179da4e2ecc79aea431b4f5751794851e77179edb4a78bb4d53d99d645d87a5744fd5f1712b57cce7a4ce6b4531a4aeca36eda28f074deba07ac6ca69a48cb2cae8b09)
(br 46
(k 7 12 0x57bcd0f0ca8691ed711ebb21222c975784a55e7d425b67b0de1a47d92a12212af40db64346f1f44d9af17425ce87019ac819a28d744caf3490f24a8daec4f61e6395e2bd3b5db6c63b9e129305a2ec7f4cc6f45c19a2917b6845995351765fc94d232d3b0c59dc944ee8e2fdde4b9944bb961239463c944ae5292b14fa9f)
(br 34
(k 8 12 0x1246555c84a7b6d0af258949f66a424af6d9ec4593645d1324a8bcec4ad155e2324b10a6f4d5ae31495935293e92b4945d9069592c3495e2ed0a6f48e12ab10a2ecc757a060d23ec943dcde91c5d09559070af918df17425ce0fa37d3ca29353ec94578dea3c259e8727a9aa3292913b68d922e8ca6b654f68a18aaf19663c4c8b89594a329a8c592b5cd207395a3692b14b295e9daecc70836298e5daac63b9c8d9138b96592b3e1293)
(k 8 13 0x12a9aa7aa79bc18b659ec5c498df2509a629174967a4118a2d02d8bdb41e8ca195ca33cbb32d0a4a824ccb659c8498cf42df467926216c54fd964a4956b1bc62a4d470b67a19685a6c241689c99420a1285396ca43509a69659ad14679766288718a21d2a51443d650a538b895a149b18a4650a53d174ab5c873789d0bf0a8bb3149aafc6a951368999444d571952b5d99685458939ae21efa9aaec156d732afc7b927438ab89f59275aec59289f24c9ea74498254e95b251254e43db2a9a651564f9652bd9e1952b5d93d65a14958492942455d9e8529a9517e21220909acd958b254d4fa69)))))
(br 108
(k 8 15 0x12b4353d24ea32cc57966930e757a1c436564f64e1750d4e53d918691f49ec26529f11626eaf8ba6684aac4f8bec25565185f612ab34869424a6d64ea852ca068c39ea9a9a81bd56d792851b0e8a24c5fa7c39aac4167a4164aa2b0e122fccf2ac51b0c5a38c95a363dabc2169f92afc94861d950592a8cfa1256ba12c531c9290f48e7a93885c95ae42e1235d56bf04ab0e4e11ec33992e154c525672af34892a729ab3c92a564a8d689b0c4f9394d52561a8c6393548d86ab26a33c92b0e4e33d2e12a51b0cc722ecf9cabc1f6529a86913e7d26ea3d664abf3a8af22e84afd1a9d12620a521066a45e7a24c93cd5293a9294f52526694a7a2fe4b95348679564f8bb49c94b591749b5a46cf6124e53db69335b56555499a7691893898cf85a2f252caaa91792cf499a1e85cd6b2ad)
(br 86
(k 5 9 0x195051043790e2085b5925292a7b092da11942d9442cf6b2510e3948e342e7aa51c68d)
(br 82
(k 8 12 0xcb27287b1c272b2bdd294f58e0d6f765abc2bce74e925b294f4252571893a750911759c967a19622e931decb0949c3b95ed79484bd94cb85afc46477c950a57877a16522bce7166859e89f0d63ea0dc64f49ec144f667170efa18fa3bd176bca5260978ba4c6ba1616c32e22566720e1215f2721e799072309d95a6f179c865df56d5744ce0e8bd94578c7399064e895c3d2345f3a43d1741ecb710d7b29de574a7d960fa99488324e61a67b927661a6643e13659e839a4c83049d1cce799274190d6bd9425d5dd4ae22fb0545d0d9cee64ac5)
(k 8 17 0xd4ada84a7aaf1b96196604539a06935789328c27ac321c7221c9328abd0ac5139465354168a464fa168731f62612673b0e121bc7b24dae27673a0642b0d461f4c30ded712673c257e30cdb0b44f8c395a364d5296d9f442c255e0e69340ce72b2a2a12851ce27d0a0f6c327e062143ec0d26b31869285a30c79a4c35a566da7cfa1cc8584abc37861c0c734987339d034fafca20b494a6a7d4244987740d3ebf28a22fa90845a465294d4fa84acdaa24abf1665fd645fc251a9d))))))))
(br 92
(br 66
(k 8 14 0x1495346a99229692251463de923269a5d10b1faba42c3f57485d9d0e35ccf89893655650932deca690a75b9265d0d712965209146ba95ee20683b5cc951c94228bb12891a8cbb2e965114b289473b2ab299252eb45190e5d929652ce872cea30455592b5bbde93092129d8c733cd57b885aece525623d7672bdc41d7695a1e72d9d0e2ec8351ca451e4e8d8d795a464dd2b64923b892baa8bb3254d8c8a19af2ba493b4dc35eb623cae9394a6315652992771aeaa91e8b9286b50c7d5c447e34e594c14819a639d5559c53a128bb5c3591742daf43292b1b147bace560d3528d32e9ef172069dc4e660ce8b917b79bc8bcfcb39ae629667f21255cd389a3e4a41464d3471a07471ee40cb34e8c92957667156819de739ef1714a728f764d0cd5939274265213f89a4f652c669cec8ba0ee718655c0e473d)
(br 62
(k 8 12 0x14724ce72ca84d2424d6a72895a6e9348ecb290931c8d26489728c5a51c1c8d293326ca39c935254b2510b5f8215190324e27350d331d4e126c7126d3528f324d030b73b8b73188492929d2a8b711c6a4965948e39ab953a12642ce381a2c499dc3d96ec74b823cb73b21e79a4ce71c70324b5551c144b8a31ecf3147054d52626a976485ad95054d4d268565113051cf092134918e24daf2917e51a2735528945288f225522cc819cec7167494b83bd24e740d4620c25c9ee51e67714a3cd46632cd265d)
(br 78
(k 8 13 0x13348d6513bb2d249189d8b72a20ee724d490ce549273b52849c4d2715239ccfa3a46648b349ceecb2521619c8f5f843cf695a4d03899a9266c951cd4c68c5a6a122d41af2b49b9652216bf28c81c4e6bad25292a6a1a671adc71a94a29a69231cd70b6c30b634a967620c7b2dc8f28dce18e7288b2f94f42517213253b86741b5c9f9deba909a49066b29e8ba12276898745592a3d261ec8711e9324b493033519e619274581c14639ae2d855348919a58630cc72668bb5d9245cc91a659adc8b99261ceeae1c6a52dc9d96c5d9c645d8669a489194e99c3d070b3478f7171c699c25ce26641de491a7689a128f21223c6f25ce592a2e45e66d706728e5691a67431ee89acd26246c324658dce79a4e073d)
(k 8 16 0x10f3d24a9aad43d903354e74396e26b133dd3d4997413543b3cab9da066d16e154b55594e4b88712e4d94ecf13651b241f8f647946ab9d8f326ca316a53b3c37a6aab02ea8ceeb7a48652d41ed2b4d94e51975ce1365194e8708f9aa46ab8193342411882914c76b882914d66529e0f695cd52589ad435cd5548a95d86b4b93351975268908707b4b90f3b524ee25c9e9ee87739494d52921e2798e54a673d10e3d8fe19c7b3bb5c43cce299aa3d9ac4953589a7ab34990f1a68f1c6799ae31c8bb5e763bce33cc859e6d7a49dc19c8e21ec7358698f51e4ac79a5652e671944c82a7b176ba4c9a8c7928f34ad239eb9d124a52506b50cd7a49ce4d92e1acd74991ebf1652cb3b948d792bdcb28939aa4b1311626c8b24d7624c94a3d8e4a52f0518e21f3b39c45d24935d8934ece754cf4d2a5))))
(br 68
(br 132
(k 8 15 0x11ae50e7438e746965494da4510e468dad513d55a767389eaed2665087549464148db6c9ea0a354da3290a6f48d562148f1769b2566c90a9710aa35bb14629ad30ac6ca545535aa951962156e22e94b1c429ceb70c55bcac48d8f39338d921493d24e72925247a44c7391e734313b5968a9ca7a3be92c528a2fec651549174954f48a2d8cb39d0e6b139738ef4990b0d5d9754144ad0f652bad6afab2ce45d96563ca45d98e2ecc7b2d14a48d242b5a94929b2cf61e28635aec94afdcaa535a8292a31c6a94a23cd2bb9d8b729e9db5435d6e451caa53b86baaca53146b90f33cef226d7b290f35eaeb74286b9eca7146bf31c6baddce9d)
(br 82
(br 137
(k 6 11 0x2669313a6959485177051770d2662d6764ad273529e2ecf78b8bb5a93b99ce477a7e3f8fa478c728abb324f3bc8c92ecc7b389386c9455cd3bc917177336b9174cd1e4ce873d)
(br 162
(k 8 13 0xc70cf2b117a78935f917415debb0938bb5c3bd765f996292771a4cb5bbcc5f96e10f1b2749abdd7645d8f0f0bb958c50ee4990abb869230bb99a47179e8bf4ac65bccbb92ea46c9255188baad8e43c9ea0aef12642996f75db2485a0e8789daeca38c90b43c3dd7663c5e7a31cc94acf314955ca4cad8a3cd95686cebb92845a2ebb828f49284ed962e61c9d3de1e8688be760b3917e49d1945d8e4cc82c5d76e5)
(k 8 13 0x62aecc717eb510f6d9de395c6798e33bcf3a49dc3de7231e4a9eb6445d053d90f3ccca4f70623ce3ab89eb147d50d0d95b9c1ad0d5d99285266859e641c9ec2d0d95899a1ecb2ae659dc2fe1693949654cd49127292569493957575bba4f3d8b85d98a99d2632d719235c94a9e8bc3cab087ca5257b9179ea9d8e3bc6b14f4ce1e85a2e8cb5c46eba8b919a7d0c778f787c35764cd0d2bad0acb3908fada3255c9441d0b928f734e2e43e673d62883a1a87b6c55d2c92bdc73a8d6b3b)))
(k 8 15 0x2ecb71f42dd3a28f4511a7d54c945b9571728647a1a3ea9c3cd3b348ef3dcee1a5ce51e06b515221e77b24cf24d764ac8318ec955865926db2ad6a31c63aa4438f35582ea14e75bb14538c722d765b88555b245596eb593a6c559464ad571946d11a229056d548ab28d2a22ebb55d034e841126551a56a24c81a745b52b5d83dada8f5b9174cd56c906949ad53619255d034ec9431d524ec5c40eb621a69679eeb5438972aca916e9d24a9c8f26a89334ad4fb1316e22c550a331e8a2a9947d22e855588ba568caac99a8c51add8a1265b9748d07740daa62db48b83656f179e93b0e5b2d1e328685bc9d2b9ad147d54886a6b45314604824ad2745e8ad54a864c0c77214a28bb5b606738b48b94f096a3c5d765394939c855b9a4a7a662de2e5525244e6a3c945829f53ad7)))
(br 84
(br 132
(k 8 12 0x19e7baace31aeb30ca26cba13447974d245c831068f26cda24b650f65d534fa48c1ac9746cd23eadd2a45d394a5250d243ecb3d52b2c6394b3950f6789b21ca55d84f54ec9089c9592cf29a9eb1c3da5636d4ebb348779c6bb2ae53b1c43b3cee23c6f19e7b13647aac42d2e47a95973b0bb2dcba16f656b53d4e8b7368469749489b20c8a929b4820e643b5446c94e52688d17c4b0d73b93d4794e7308a28a6c0c67aa532865aec948d243add2a9310da693345c99c8e8a4a452c9e7ae7)
(br 82
(k 8 12 0x27b0b4348594f86cac94a7b170bb49c6441db222e654ad2641eaf2512a5fa7a4d443c953d6c93d73c9c41d338ba46256939a895b649313f8b90f579285590f25217330b36c867ab8c92ccc72ed27179ec4c8590b1b27dae90ba7848e3286bce6655cc4ae34710f0b9290b236bb55c83a7a92b645dab69993db7a0ee710b6598e44d76938bd1437a1e77a7e2cc8f3bd3f11e9f9f6ba31d394d69e2ac55b2cb321a9ca7ac51debb9990d1ef392de39d3a729ef3d8b8d942cabb1c3791ea7a7ecb30635d37aba56c50de77aee4a2ed6b3b)
(br 62
(k 7 10 0x6796c7736463c0c10b1a9f94695b9c2e8db6485d1b6c993a6c2cd9e639392cb256594516f256c8875b47b364e32760643519496af1309d92a6a5585d257354382d24b6511e4a975355b90d2329a9948cb9429d9681c951ad7)
(br 107
(k 7 13 0x6b5294d46d25272a344693a4dd2b4352a8c8c50cb45a2e53a567a1b49d2364a9a8beacb392ba4aca421c932dcba4693b2512b35c09555941a92b629174acf413a450e8479746d1ac941a92b35d49a48b895949179e88bcf52916db41b38f3789d235923656e52c639773d27a414995d27b174944f54e2af07339d879256939038b9a18ca348cb548b8e52763286d968e2be8797f3d2cb0d858a7cae6b45)
(k 8 13 0x25416e77ccd1722f25c18b39592527f17abd1424d1e4a90620c8f254721565bc9447b54952d6ae1ad0d958f6692729ea1b6d1171152a4693d4d52529a42e6a2de4b8124a86ea4d245c7740cd9b688b206a70bf37a7e85c5ca3c968a4ac8b17e63c5c2368a23cd3250d2b589a1c13c7b27a6da9c5dcacd24e5194a53db693d22d5d27b17233334968a1b36d19e649b28192b739a436503649b645dce55d164e082a2a4c6521b6d1967b08bafd566dcae269b)))))
(br 60
(br 90
(k 6 9 0x10edb2721a4b29f4a1db65246d239ab0c31d6e26c9528d860d23ea743ea8ca743c9c86a7240c3ea75659aa4b130739f53a1ee77ced134990e4947b98693ca50aa5)
(br 78
(k 8 15 0x12708f9a893cf72ac318ed710e49d1746d234658624e8cb0cc76bd1418a699d8ee81db43190e7d11b31cbf6da167193b39c91a1587090c72fc639b63185ac3a28429ce49b0cbf848f321c933ea8c1f50a07d19526a49dce75f84985f29d0a351946d887a3329638a7319f58612e7739d8aa50c663aca268faa68635281d1348a4d52a2946bc24514d744db644d8e2287d1acc7651a671d5d0a36cd30678490b34daf491e6719a7573b884a3c899f44a52a3bb5d26247451f4a511e3ec9c87a32d723691c25ceb706f2dc93b28c39a9aa4690306a6a8d5496e235dcb451688d069c5c6a8522e9991932a4d4a1236194a6ba1494a4a8ba46e72729193645dae52a4c778488539c571866329a9a8c3535351c94a6aa4cfab3)
(br 74
(k 6 9 0xa32cccf2dc2158625d6e59b542fd965b9ce216c316733293095189ca529eb2c61a4da64f4c32529eacdb214c672ddcaa5)
(k 8 20 0x84a32970fa8492730d094bacc3be125b92748d1b46586a310e11f092e8d23aa9c698ef6c8c734d967393b32ce721ea334c87b64fa1dcd939cfe2729e8ca7ba1653c3cd71d430e52398cb1ecb7aeb6442cf79d8ef6c89c9ef0f659cea329639a922ce7629cb32dd96d316e3dd66e54588593c329146196e8b26e858823e9a418d0b45d8a5f9867707d619256287d5bb64434c76488ae74b8c71ca638be29e7e3797ecb212639ca771363b94e1043393d8b995664a479c94fad90d928ce55997ee743820a0ef72873d14e26c8b9ddae3bcd643c7f3eb0c4361e3a9ae699ca1f4654b946bf0f633a922b91321f3d0ff4b6c9cab349882a7b3b5152703535d4e354e3359293eb0c19ce517d0f3e9aeb71ee5255f3561e12c8718e719d4be4f5133784177acd0aa527a1f56e29c49c2d7e1a6729047d598c7394c69b27d135928d))))
(br 108
(br 82
(br 158
(k 7 12 0x24e91b1c4d92362887ced095391747a2cbc88e45d8a43d176b91e771274ed0e24cf721e1e24c8ba1c8f8992984acc4b86b9dca74987b1fd360f45d26e55479a449d236287322e7f61893a2e7f22eef43d761171759a54128d723c7623e2e57d33a187f1dc829eea723c8bacc6a1dd8b59d4322eb320a1445d4e22cc732845cfe87aed2a8d)
(k 8 13 0x1374ccbaacb2b49c9b9179993b95889aee4629e9fcac63c9ca1c8e0b45087b38b32ddee3bd7d26e95d96964fd4716eb6cad434de0b2928a3de56187278393f919374ae1e43c5bb425762c5bc1d3389ce44d94e0675d96ed73b8b74790b44c9591328e77755989b24c9716e8f3486b9dc6ba6c33a2e55a3c1d8878b926b33a8828ec59c5c7b83b24d4629e0a350a71ddae1dece4142825d958289b25dee4387f51b1444dae79adc3f8bab33ec9487887b5d434d91b43d4e30cb7478f728ca192713143899d56621f3330c61acd2b35))
(k 6 8 0x2dc55d2c4b95643cf753a1c61a8c1572a45e8a65455d96133d10d53966518939bd235592343a5425d6e539468d))
(br 70
(k 7 10 0x28d673b4d5170c75396e26c73a77090d632ccaa55dd1c29c51accb7679174ec4d94b2722f131269dc25775b1365b844d096794ea359ccc206c728c9d9289d9ac2c44d7645d0b17713a284113b49e926552885136133d)
(br 66
(k 6 9 0x5da6c7ba7a9727a2a9254f612a30f742c47aec3eadca38285da6cc52565b8ef5589351c247791342d6e30c8726d7639d47459ea7442d363b90b479661dc8f2cc6a3dcfaa5)
(br 82
(k 8 15 0x4593649aec7d0935d9466534248eca9d1274cf424fd4f4ceca128bb0d09b31cd24aeea12e692ec24639463eaf24ec934ec14a38a3998b2c9c51cce1a82d244ece7938b2ab6bb9589d2ee4628d1399ce4859276e57959422c93b2a92750d6695d93b52493293054e8bb4cd0b51c94998a7bdca4a770b22639f5b334e93339ef228ebb3dca4a770b1ee898b351ccecb3522e2666522f574999618e51994399ee91a767649d1741dce13b22a7491b1c1ad163f926bb348c34cc92a671313a9f94e6193b99c1c49a770b10b928e793c26ca4ac85a0f2745e933d)
(k 8 11 0x29cb49547d34a4ed57b4cd49c87d1566b811659d92624e4b091ae42e76a48bb26f0b49a0745127436922dc6a9a4999566a5b48ba4686e04499cf099ceb41360c996ca8c881cad3b0a60a28ab6c650da494753c5bccc1a8222d1aa29cea269a4a79566a44db92266b8551d752695164b7505d8d753cec26a4ce71aa45d8b6d13b6a9139a8759298ba934892a4c5394655cec92b9e1229cab1ae770d531576559a55752492a2e91a4c91a128bb9e8b3d))))))))))
(br 92
(br 48
(br 78
(k 6 9 0xf328a2167a96b0ca2a9acf145929459497596887a3c7b11e2d19495a167aa5032d964a9692dd694d294e520632b167a99)
(br 62
(k 5 8 0x9332424ce394a5aa509351849ca54552c1494a5aa6eb4549465d)
(br 66
(k 7 10 0x44c32b1ce50c64bd1337a5c44d164786f48c8f24da60d77b913869bcc94baac48d8630c8a2329ee0c9e9952b64a8c559929b21a514639ee2541652574414164a1ef3b425695165a17671e0c45e7689b4c89cae7aa5)
(k 8 14 0x92d1c6394692c8c4d08f9ca59a4c6f4b89347c871bc9ea32968d792b4ce54588fcf51928e6bc958e48c8fa4d466519e258a3919b46394625c4bb5cf30774b9164a4f5256287f12f4b6ae27a5dca5d07b24a82a7a93328da045499946d6a88ca4acf1094991ed52eaa49d85dbca0a267658690d7559d2d2434ef5728e9fad31f3aa5a73b3b25699a0e435072093341cba3de762ae9dbdcee082678fd965247d3b1474fd338f8d7ab93f50d33818316b5759dd747b9293151fa1a664ae7e5758d5d68f652ea0c48345928e35a421a25a2de4a2ad32923e25c875d8a3c25454edef6596812964b31465498f1f0fe9926c5195269a3c99923819138f92b51d5f58d4f7391f2bb2353c4391ef79dee44ee2e5153b8389340cc1c7e276502cd771743e8a10ebb3dce39dcb67aa5))))
(br 84
(k 8 16 0x4a28ccd238290a9d5341174fbe93f13382895c25174ce9651a4c8ba66a517e63c8eca5e51928e8da466b91b28ee348e9e9dc7c99a7707aeca4b296525ed52765d2958a4ea0a41cabd0c95a9f852576d94d148facac693b35d45948a54ecb4c78cf0531f4ba9fa3a460ba52cecbe8c735d3b52d749194b652af459490713c5599f571e67b1564fcac6b9ee5160e95a958a18acf094678a3d953e512b21aa953b2524625a81ced1319f0b0bf5293e55c8d2b8b8ab294d521e8b8decf99832afc7797eab35427d0f8fb3d162fca38a54fb1c5d93ea3b3e4b3d)
(br 132
(k 8 14 0x17d0852569d286436978f4984ed2c852ee461ee8552d944fef2ad99da791fb693b86d74ea8af15f2f48d0a4cd232694f50c53d0b855b6524bd130c93550aaf10b570ba6a94b3b628a38fa52ccca1c8c53ef30d2576db28abadb2b43448eca2154a46895054ed14a1a8aaa96f2ed9d21442d143df3a42d76521cc970971ea64a52fa64a158a1944f95e4b9a67d28e6d07bb1e9348d472299252a16ca02542d1448c4a82d953b2514a5b555bcb1a0d52944bb25eea58c951a16ca24a42d9471a953b2d026a165e4366696b1a0c926a16ca4353b4d)
(br 180
(k 8 15 0x12d29aa2a5a294c94ec45f1e529933f92d94a38bb2969fa8ec3b18ab97da58a55f6bb2f2365f6af4318fae99dbecfcaed1e9e5952d576764ad4f15e7390b25a2ca45156b20a97d3d5d9494f28a9fc1d2b04a1ea64a528aa1a7e5672ab2a164ac518a28ca3b1cca3141871fdca5a6572832d1cda495b94688fb0c6998f171ee62a3f250c38f91f8bb954a1838fa86b1a7e451255d63eb3994a5c1447e26a7a76e514a2948a551926d5686a94ac322c37ab252c5c42ccf8b92929f1f6191433e2e9486f30e3f5d18e69a0a47d4a1bca5326cb2542cf48f91f1f4855950da6895c368a2dea5a5e5957e14b657bd3cc28c55961b634ed459489914f8fa2c958998fb0cb291a47d4ae6933179e8a2c5c51b0e5a46cac9052955939dbc468de277574b6b246d4a9723696a8a9eaec414724f54a46a164a9d)
(br 12
(k 7 11 0x5954d13a5291ab6d14c6acb752ba96a9bad2ca269743288d429aa4ecbb0bb618a6552154b3d04a46ebaaaa1a968a2c349a5371a4343dd0a0fa42d1c4b25b292304abaa1b45534a2cb53a4cd0f57481a1e296662cb5baec4c99a4a4ad2361d8c8190a8593314b17494c35d8b395d167b99)
(br 204
(k 7 12 0x8f9335d8acac6a2e4d0a1ceb2ccd0fb795958c2fe4695d16065cc91c0c91d951faecf4594c52769a34a855768b0d064a14428e6ca1ef5d554519ef45628a521481abb73206aee1c44d4359d5a42c667a2ae9fd9481d141290a3485a4694b594ec944f49dac88540e8b2d)
(k 8 15 0x82a7482b1e58d3b9194a53d3b415adaeca44ee3654d43998855bd039f89dca4d6aea82d94c5ae835e669dacc9463a0e738f745c329a637e3c5fc8c47e976b11747d0f4e9ca42a969e2bab9abd031265be4652d945d95e7b98f1f89899a9692aca85394d518ea59d93b39d1f2deaec14aec94d5accf45289e428ba53d4341d6d8287295e4ee5f1718e5f89d38d0b618a562c8c45e96b7abb292de81a972b9e8e75bc2953a62c0d5d1864694a276b212a164a0cf42d1a9d3156586d1423e42a76322761a5acb1a9e9de3d599ed34619c64e916698a1a7aa52b576294d5a59650c346d4a9d81965534a53550b2d)))))))
(br 76
(br 82
(k 8 13 0x2bd0314644d097182bc4ba4e529e9e43b9ce617b913246719cf098f88fb5c43e7a9591b92d148fa8a34e4a5cd4725e731309e16461958cb094eafc1e4e5949c62363fa8e3e4b48fc94519b72921e8ba073d21e9990f9e9c62daaba56592cc638fce53ac328a44e721d49d92813b1341e47397193b2771338c45e7287a767a4ec9ca1e5488bb5d0f3c91972a4ce322e8da76524e46ba12371576f213072ba9ea4a276733b8fb1c83a56576265957d0babee148fdb44bc34c2106e331d0d3c899c4cb2afb1f11fbeadb2b4353a4ac91e150912e63c368a47c51b0c4ae0673d148fa2e95cee7a55d3b1af1f2aeb290d41c5b9d8a325cc73ba3e792ae9da3e9d9493b47d0323e7d1744b93d0ee41228a325cea2e98494a1a35c29114ba3e9e445c622730316a764ac5)
(br 162
(k 7 12 0x44d0b1255993d57b3c4f4ca92b1c3e91a10d3c9f45e50d3ea125d22855afcbe90d16a12b3328a5a72c316f95a72bf4ab6431dae24cbec8d8644c57cf5ca1ae57a34679ca30ccb7d92a7496a7a25625abe8e27aaf0fab3498b331cded51265356d494fa438b32aca361895ce50d495ae1757d355650ab2cd275716655cec5196655b6612c5)
(br 62
(k 6 11 0x1469348c6a8ea72b6eca18ed523ec5396bb290754e8d52569b1902ae266bdb4b2abb09628c54a95d18f6d72ce4848bf6caaa4a9cb2d212728f20d294923b28bb0965552424859cb951d53b25)
(k 8 14 0x2746390e4d8cf31d5e274d961cf4366caaeca461cb44e9532513d6c92d4f53a0eaaf1e8d724b1354e54a592e14b89cf52d5492943519ae845ceb6518ee5156c59c8d9272751662473961b955515e4b5b6a38ded5252156d7146c39cb145a31caf1aa4e55ac32ba8ca1a1268fb15659cc4c836d08fb16fa2965f94bc7a4c2fcca3a9ca4ed8adb17e62c8eca2471f5b50dae830d3ae512bbe8ba3a8e524eae51c5d1465994b55df4758fa76c50ab4a58a44d2b4e89d12b20b14e5ce891b14e5c2d96721ca9d1b24ec369a18e5d17e6d0c3272bf948eaad0ab9d8b32aca38f8a32ccab49b142a713234759c8c30e6251d4c5b2a764a0db4e9a6b309d5492ec712a6a89d92afe5b09))))
(br 84
(br 82
(k 8 13 0x8fcf47b9de6ba0f2908f8fce4968a3b145b62695d942fe3e95a76720ef5d98b4525e8fa7295c4c649965158a41d8f3b9e883a7f450af95b5e5317083b16524a6724a4c58b871ce462ca6ba7d27294a7a272610654ad268fcf5924b5391af2913e57cf5766458551489917a286560e773d4a58b3330a20f8519d958ef8fd94ced765223f5d23e9492bb2afb9d28a30a524e873c7d2bb2e167223f2923e95a765b0911f6397e24c875d8f747cbb13e3dcdb9cb1d3a2bd1f1b66baec4fb1e521b6c928abf0f632b1e7a3cd03257090a4439844391e1bd264b974ac89340f32bea52452064ae768f9f58b25)
(br 132
(k 8 15 0x13b63d2691c7c6d926ef1261dec52ecbf6d8ab27e472b0e335e8e4ef3ab69de2dac583d744ed2310b659c66bcce262674353dde09fb3ca60e19729275551ae71db6574529e8291f72aba17448e3e95df44eb94a3d14a5a8689a5765b6882d7443d5f8fa6695d9495df73a10b7d414451742e91f4aefa2be0ac5634bea0a18e25134d216a7448e3e48e8648cab90adb95d970b3933291a0abe89daaeaa1a485ac8cf48d0517491a577d9c97d2765da2843d5ca2de58d2b2bcb1b95093beb1abc9749a1b6519769f2ac34a0a22d75459485d3090520a694e83690a5112b429a454eaa91e64499234fca424d366b8bf349944f8d29db2c946a86acad25b29653571a354329ab65634c210aa2c1d1f948bf31d3b2d)
(k 8 13 0xa7aba8b4cc2ce5e91a562cd074ae5a8ca731728b25192659f42764a4953dca8aea7f3d4e6da247334653927a4ec96b24a44f99f2519f393e92527a3164b9514f5751646e2f6d1168ba4b591b67d9d8a7c1c8ba9e99cac99a769590740e461ed2b87cf433e0e81a3725a2abc1bc6a98f171566aa2e7a594652764a35e274f695cf46293b25ca88b91726caf99cf49ea0a4cf0b391999e8cc9a58a4ec96b212b45a2f3d4e6da2ab330ef8b91791a5626caf99cf4d0b324cf0ab6ce455f2a2cd79314bb25a29335556d28a639336795d4cd562665d1356517e9d4fce519332aa8ccb149dac8629768b253ec4c4293aa685dcccb68bf95c5e5a61431e2f6d2567d516724aca7a2f6d1f495d165227495aaf951576293b592ae959f4948323ed164ad7)))
(br 100
(k 8 13 0x5f6128f0fa5f612ab25e91a564ad4d9cd1413d2b57cf45957d5597da2c9418684aec61a131f276accce5a434a390d99de486d949592b86b168a10a30aeca38c23cb1425ca79fd8e184855dc7e4a4cd0d675251778d03b985764944191f3351873184794bb1449556185258691f639d4928c784b322acbb31ccaa2d967226c8728aa331cb2a5a9706230b9447f06cc8d595a14328976a98e799ea94aca7221b7912b8497e4ac3cc35393955ed9a2884885c26bb8d04d4294530de45995e565467592a321ab5922643d5f4512618576a59ea349e9b233c61c7d0b6390b2729ea8c84a5cd955955595194b636ad)
(br 108
(k 8 14 0x13d51491ad729252a32cc519669312643966e71866b85d4a6129f2b21bc9348c8b894d284aac0c3a2c256623ec35186ba26551aebeaca94c25568527248cf63186f6793e2153940d2635d1329b091c92d4e4ea09761a4ccf081c7d2b6192b84a7d7e4cc52d7f09226959238f92b47c723ab0d46246c333c3e9867328e33cde49a5c414c5ac895c5eda4368b395791b44c96d646f48c6ba268b0c76b8975792d48d871718a5652361ccc50c5fcae8aa6a5b0955a74b29174ecaa8eb09968af157139e98559442d6672ad)
(br 86
(k 5 8 0x4142d5b467b1a4e5254b53b092b2510d64f44b61329718c73fa94426528d)
(br 78
(k 8 17 0x91a3695a4b4520a7d0b4168e63ec4ca28fa16b5c718a69598a6394d67c244242d61a8c1687d8989f1bdae24c6f24a9f84afc3154d2366dc14fa168c519e61a1612af2561f63209b05081cf52561d142d19e40d264f9f46398a67c256625484a14d314542b1cc533d5e24a84a4c819bc3ea124aa4a9f5f9442cd26379094f87d424a21bc6d8de84a7c7b16b545f8b32feb22fe128d10a818932067f0a64a632719f49b296164654b90f47e72836191938c9b0aeb311742a0638d3d1de72af638a1c9484a4af704dc8d2f4ae2e92cf496a7a4ae721ad1b92c7c36eca3ba5a24b3957a3f295f90d13389917869330c45bc678bd965618c95adf174ee3f3906a32cf4819063f871d6d3b36c81cacfb251179c862b2ca58aa5)
(k 8 14 0x28a8c2527d187091c88f28abc5153d578bf2cc33cde2147349abd8a9525a9ca4a4b525c6835abc92afc47d251af9d4b57e47c6de746da148fcb586930c757896c257e13ec761b8c96a3e31d5e7f949095153924a390cece61292bdd33084a2ec79c8bf92c7c5f8971ad5e2ccaf139c2936bf4993f15f1f41dc630c4fb1cff29b28b32bca19668fa4c0d6af31d86e31865998e7f9e92b44d2324625ca38fb8c13c735788be752f0d10e4bb1c99862b69330c612267b95961b45106246c345c4bccf7245d33b2cf46995e31ce64197d30b390db86a3f5dce87321c8322e97b2ca48694669a06398730cc67439061aca39af3b36c86a072b4bc958aa5))))))))))))⟩

set_option maxHeartbeats 4000000 in
theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro c hr hb h110 h127 h112 h125 hneg h
  obtain ⟨F, hF, hc⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · have closed : ClosedState 0 238 (0x1000200c000000000000000000000000000, 0x1e1210000000000000000000000000000) := bundle0
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, false)] ++ [(111, true), (120, false), (117, false), (121, true), (128, false), (136, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = true := hc (111, true) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x801000c000000000000000000000000000, 0x1e7210400000000000000000000000000) := bundle1.1
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, false)] ++ [(111, true), (120, false), (117, false), (121, false), (122, false), (128, false), (124, true), (106, false), (135, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = true := hc (111, true) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x50004000000000000000000000000000, 0x101010100a1118140010100000000000000000000) := bundle1.2
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, false), (144, false), (88, false), (80, false), (160, false)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = false := hc (111, false) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3.result
