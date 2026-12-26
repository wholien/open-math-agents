import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3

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
    ClosedState 0 238 (0x200080c000000000000000000000000000, 0x5ff210000000000000000000000000000) ∧
    ClosedState 0 238 (0x20000c000000000000000000000000000, 0x1ffe10000000000000000000000000000) :=
  ⟨(br 85
(br 132
(br 167
(br 107
(k 6 12 0x153554a4a492f2254325e50e427324d424e952bb24a989630c77350e5e4aca1cc52aa58912a67abd25e18ec6116d928e85286864f6a6b926250c9390a5e24e7ac9)
(br 75
(k 6 9 0x5bc5b94b43252495d254511244fa5454124686454752449f98af44add24fd29909814fd2943b04a19439e85bd553190890d548ed0ca1cc52ac9)
(br 67
(k 7 10 0x8b14395906568aac754144522bf206a193f4ed2f4c5296c93b262d9445a2b90fa26237c09a22b52b9f8ad94b042953f7488327d7914a9fba4fa28d421472b3368ca449f988a524ced23adbadd7751e86bd)
(k 8 14 0x24c9f63c3dcbc5092b989314accfa373b1393b4bcf62f4d1ad93d4867fa724a9ea522974398850c6d4b0ad52c0c64e0c5ea06a5d0e5e1928eda49119260c86777711b1c74bbba7e24eb79708ea55925c97a17260c8452cbce93f9434f822c9190a7a2865ec91d2c11823faf54f571533d8c11b44a86e21a14a9418a9a872b495312c6a1cbd3d12fb9885a1c84e658c98a0c4fdb29dd0d16262c91167d26c97a4273498bd0f67192644b444acf645a94b91722857a689cd46b7126a98c925ebd306060cca1afede1fcbf0f6ad95b3f8dc51881a8d5338cf625e9eb24bd4197b50d634597c71a873b238486622fe4a1f4a59788c98a6cbdced4e54c2fa0c9326c498b95188324dc6a9dec126e9a9a876f26220e5e9ed8d6f47))))
(br 79
(k 8 13 0x4f56f27b6312b531925c97ab7d0c9492d4a6df4b28612b3d486569da9c50f0e61c6097b2b2b3434eebe872863049ea52bd95a7652d434eede97129a28e95567a25ca758cd71292bb0e8620c96a52c326e961bca5c4460d64649825ea9c94aaa979dd5c2f4b9a983729ca5b5ec627b314b49592bac94b9690c479ae2b89c90a5b5b61936304a92746894fbb24abfd2e762846c9a2b9143a0a22c132e4751e68af50f470c6aaa769893b187594393b4b5314a8c32774390a963245b192851929daf67b17088b04b9222bd3194328e5258d4328da258d4729d772f)
(br 57
(br 81
(k 6 11 0x5053d4c4a2d5c928a635875abd0c1fc7c528bb2246b238df3f1123e9421bd5b2f2c620c75a1895d8d438f8a52f4d19f94397adc5c8b9204915ea5c1c4892983aaf50687)
(br 67
(k 7 12 0x85244650ae3a93aad1c42b51d2463e74a24295115e9869515a4b5435e9725558623b435b8d12b695d4c5e9a343102c38b91c2e6aa28652d7122245824e9a222291235723452a244e5509ac5e9a22b49160a9c5091a4e8c12f52283)
(br 74
(k 8 13 0x2b35511faaa7ead13188b448fa621d491818ad26275245b22568ed0d1f4c4d249a941d5214be56a114396943466769895345d1d466b2446422233f2965e16d2d0a71ad212765b111ca4ea4c859eb2450c532b95350c8e4fc8ec7cbe256a1275ae8b9434fca1cbd1f53aec2951247d224c9424fd550de2f95eae47d2f50dae8bb0c1233b8f88bd054595848cacd198898a5dd21848d26311978c922e913467abd)
(br 151
(k 7 14 0x12918d3f1726098635ca715d4920d7ae916350e2e564c96b852a52a126d8e58c93173435b89094a4096e6494481d648fcb45bd0c935393c4689924c8d2455a1046b995190ea533e9252b54205a64ab5192848c9f44c99453538b709e2ba9d061f47f1d4934d97450cc394864adc97192a719250b1e7e6b)
(k 8 16 0x5555b54caad5cadaa74116e47d2eabd14abad2a0957aad0c2f68a5a555a1c94ab8b92f4c15b94f3b0fa41ac28c9373118625d7b3f2aa35e92989595144996e60972555871f45eae31d5f2a2acc7d1718e5392f0318eb9a3e9330e7622c915a429c9724d5a488755094a6112650b94505025354152992b916e0baad6392e8da195524c5c982649a343252aab0eb61a264d0c9306b63b0e7f2118210aa525c8d24d7a194428a632a9ca89a26095948ab4712629b1ae5b94e832e88f9aeaad5d5f22e4a6ae40ebf432875b12661cfe423a5552ab3b2ab432875f0c95396e63cfc5c9a31f0d1a1c5cd73d)))))
(br 68
(br 146
(k 7 11 0x2dcc725c749478b29a5b98e4bd8c5f9223e94a29497e2cbe2447d296c63717e5e8bd2fcfa4888e974e92fd4b3b10350c8324d7a50ca325293639474ad1d2b56e3a47d5fa1c3e91e50a6c28457a38a36388f4a50ec3)
(br 158
(k 7 11 0x1031a288c75512c61d68e729acbbac63450e54c5ea4e765f5454a5871f15a4e95260945619451fd7ae90e55dc5ed8cbe2f4d12445ea9481ae6764ad1d51d0e2a28ed85454a5874305d3a4875e91721d865da3c2e553318b92649d6195111e5318cc3a18a9418b72ed26d7)
(k 8 14 0x651d451a945ea5497a5a94b5c254a396a7e948c797b0c594ca3a92a4754a87176505225154d56a3b3b11a4867e15b4d47676184b928e5a2346190649af49fa665f1914a1c661c867e14a358fabf52d599d851a154515a5da965a29450b965f4928e9088330e5e2f52a518a34bd9f58c4aa5e51b0c4aa5f3b22297a1e3e14ac3304bb07f43af5d238c529c7214bc8710ea33a4fa54dae3a472c8421d872f28d432b25e969414b52fb1896c74e522f2b18eab8838b9411472da3e2c51e5e2b4bb51e5b7725a2e65f632f945294e516e5d97a9517ae928ebf28a516532f9d88354c3a95a41a3448ae45b972a3438e921cbb4a48f11e5317a631765ba4c5b97a836b82864297946c707f5285b286b3171294591ed724297d1c4697251a1d8743)))
(br 178
(br 35
(k 8 16 0x12f25e5663271a7a5fd1cb70911f516c725f170692067d6393d62d4356e8e4be2e27b2b4bcaacb525ab8dc5f9414b5314aa5e4953d2938b13d5ec7d4306d41adc9fb1c970d25097b17b193d66cbb16e83cf97ca388f25c631d29ea5e43a185cd5d478193d3a6a671cec9799356ef638c5fdf6d251959a28a55544a95eae2858e1a45b2862ec32629582f4c72b1952aa58bd2e529978b925421592839eb5c30481af4c33a86897a4923b9b464a761c61c5d2230dca102c1122bd30d064a5ae87)
(br 13
(k 7 12 0x16335c25d22870a52e6c625c8f6b8d74390c21ec66b887a1d4c1bb1629ec63a5554c53618e750928c8a709a44e543c0c2dc87ac929a5a7a21d7ee30a51b98b55d172dcbe4d8c9122bd6b86d2a45fa745ea450e83116418fea287fab9ae22d2f4f58e122bd16ca18b89faaa47a449d122a143b0c2446e6188f20d0ea3)
(br 46
(k 8 16 0x276c29949b07f22d865b9766097b2b4645e8547232b56cbcc7d1928a88cc6ea9515528f436487f4195546caa94b2b4c49da87254894351ca745d76bf1434665a50e524b64b4b14146460ba4bf14252a1e5645d5747e765551996a4a21e535926292a3e244e524abb4989124a753960610e912147f418876193f2e49597e58d3b68e2c9597f4517f29a1cbc979368ea061d58212b1f2c69d90f431768f29b55688638be4d90e4925d4d888aab1ce323e97df51b4a68218248af4a6aa4d198cf41b9861ace52ec752f83717d6e2f45f4b8e520d0ea3)
(k 8 15 0x12d4a45b98725122609325485499445394755ccf46c96e3657660895a05414c4a15e95735d1761ba435d4e5c92b5093617263287291864dcfcd617a63186a52ed3f74cbc2748b539556b8814452e35cd15b852a4d036389122ca523e98a56a12758610a930be8b23d7627a915ea54a18da48a8a4ee5e26d3b9f9315548eb6f436389da9ca1b1e8e474bb14a918b8a2a0d1d5bafc3e942294b95b92ea32524465a1926ba14e517a6098e759e88ecec5ecf4609865ecacaea925487f5ecc5d232e6328729122d10a998a873f0a126cfe54875295224293ccb9769f94ae997881b1c0d5534f4e24c88f4293d88b2416d2641aec4b90a48af42445dd1cd72b86f22d8e2962ec34a90324c94b6f431869d94363d1c4da76a717d38c5741955489771711664a3ab75f8c3075489165f0b91b8beb71222fa5d4631))))
(br 189
(br 46
(k 8 15 0x26292a5ea72a681926528d2494fac72ee13a7eb745c525c651a0640ca3b18dcab8a35b98e8bb3e40c2b96e8322e5ba4c675692656e63a8f16146c72dd17b197c539725f9825486f23d0a38ea6234a52af5523e062dc9eb1d273b0fa2fdc62f4bf304c7818912fcb731d26252c141849af4c751a1c4193d23d5549b5cc98bead96f564bf2b81dab257ab8a16392b4bd4b6b85c9435523c358eb3f438a14ee2ec3)
(k 8 15 0x25ea70deb70dec72928189fcac88a9281cc481cbec63706e2a4a35b8952fc6b67c4ae2cae40c1d52245a8d8e5f042dd54d8b94da3aae53945394a51f453a45264f5313a6a631ca781ceca68489aca1ab895d5c47ceca18b8a163b0c4bd264f5066048f61b5c54c51dc645cb741e2cbe25ea72dd1717c818d237b1895a525c96e5fb8c8fa5e58e57030de274be1ba0ca3438c1aa6836b93116c690d3491250eb5147522bd10f0308795a85861b33eb18bf2149d9d8d1ab74747d0e1bc952b68738ea618ea3ceca3d8ca3b0e8781874a7a97cfc0fb4745ec6cf97cd714560a1d0631c370bdb18835b93f6397c875195745c8194217a50cacbe4f726566b7471764e9162762e22eae63cec98a5235e4b4b4bd8647))
(br 211
(k 8 15 0x244aa90498aaa444fabf25647e769897e446422ab41475119ea544ee821fc9788cbc4c5da88955a09414ee3ae905f5b92ea32325453b5054595a6224c419265f35c2dd2641a1c3f87fa398e6ba2e43b0e422dcbb131a292b92af40ecae8b90ec322ac174892ba451656929f452cc442a2249d557e17c8730c5dcec54ea2abad31f0c352a7e5dba409e2e4b90e8f256b1cc48fa5a498c94294d25e235511e5d911aab5e7a544811a45468f71106c924a9684925e7b1125a544a52ee7a8ad04be8e55295ba3d365e0932fadc9707d298be47906875197445d166bd064795754cabaa79f12b519c645d07632f97f4ac4bc0c40e7a74d4c5fb8e7622c478fe56d1641d1c4593b479075711641c5d8630c18d2f5325e8ca7a836b81d8d195c0ce311ec317a5b986a312251a0d0e47)
(br 46
(br 222
(k 8 15 0x1553a48f24a911c669122a8a42a524a7d0da4588bab96e1f4a1639295549fe6d2e8b94b544a1b362dd062952995d5c23d319e94753cf851d5c476aea3d455322355c597c4788f218bd31888cf6a64f50631cb72f526d727a2ee8a42a4a7295324aaac0c5fb8c5ea4d222a6bb3952d14325554fa54c3ac0ce31765e97e9352cec4b8fa21853a98911d4ad39606304bf718b72fc489cabd49875518bd304a341a1c324c14b90e768fe4954e3a93d344c1718d725487a987f418bf2dd269b1425e9515a521514aaa4a8a8e34ac9272a33572b89526c3aa858e3b46b10a756b850d543acfc51a3d0e685791d45668b3d4562ec3)
(k 8 17 0xfaa9b2e6317b3f152bb0a15ea3c2852b4f55b290d73889746552508c1468fa4511a3e8ed48952650999691b54e7a4f5518e8a9a7ac92f51da2a549ea3a4f51d4a9d4a4ab23254156529a284ac7ca8d0d498e9112878551453a2e63192979ea9417a49d468a2f50324e7ae50bd4891a1934335c8f568d911669122bd12293528a52f5295483aaa32b2b49b50c9448881aa2915e895245a223582564e928d43152a22a661cecb6132c730c52ea2c981899888d149899222a5ab2749479b22aa89244d9f54355))
(br 35
(k 8 15 0x5655340ca3aa71d19b20eae54e8f512aea58e9a9e7c27e6f6388b5b8953a52fab892a63a323aa8e2c9fc7d5ba392f8b83eb1c96a925ec5c9892fc5a86add1c5ea5e96a4b571b9870835ba5f57346c9ae25e969c7ade70f0f4725f172fd8ca1a062df032df6e5543264274d0d5338eae0c76354ce38b8e358d03a3cec4a9422547492a57ab87f29655ec651569b7883c397c4689c47917931d35ba39592962ec304b91663b186c8b68b25e86256a614d3d46506d72769fa5e4fcb73b468d645ea970e57d7f6ccc3262a1a3eadd8c489173ba384b9165354c50b8cc320e2e555ae87)
(k 7 13 0x94d14e55545e91a4c9533d1422848d2449e554e520c844688d8a8913a91172846d1482071529fca90ea52a449f2f1224fd29a287daa8988fa7f27aa8a454abf0ea11e615d8d926495a84d145854d3d39682a53b48bc75221c4995488fa0688b24b72f52e951214c495396ba3b68a8aaaa4fd3b8eba41b9862449922cbe0dc5f5b85e97d2ea3))))))))))
(br 97
(br 159
(k 8 15 0x2d2a2ba4adc84a5af6adcf4418954f45b40c9d359bc5f0bd1bc834893abf10627aa2a3a83c185b40cd623ae928a8ecf4ada8721478830cc6b2fd5c5193a22c7e1acae22ca3a38575f8a1243494b4968c942c74a4a5a50d145a885b68d24ececde2f6a1a0c88a5b5917620eaf454ed1f0711f292b8c65214888fc855a565114d5ca484e53a4911225aac5438e89d0b588d8c50ded4b13a277562763e7341890a444565290ab4509d28326ae5bb8e510745246446561631190a534f2573126274a224451f58c770e23b11504a4a3f2117f3128a5a9cb19182588c17488b5c9948e9062c49d72da4b2a1a2e4e95acd68e4ed4f17b6d1a49d0e68383a1c35916468fa4653128d214f74e2844e466ee1ae8e4f417d2a2ea2c4e8fa222c94a9426b2b834c852f1acc10c94ac448a93b4c622a1378891f49b1231109188a850ec7)
(br 150
(k 8 15 0x76ab3515848114aa0a6a283435263b211154f92f5dc448a90b290ae6b89b27c8b43a2f3117622498a22953684ac81117512e88f92a2289116957288913c6b2fc3597f4b28a98cf52f2aa47976954293109f9da63114eb248891147a524a6b2445452873b4c64231c5ca232111147a5287a589da965168f6747d434c67a27e5ec1149226424a531869592573b4c6224be2aa125298a2a8e93109bad6044aa3c40ca6320ae639fcaca768e9ae892762299)
(br 129
(k 8 12 0x1fc6f0ca8f0ec4c51fc08c6aa9ac9da621f4a1c08c6286ab2b035d2d212b33d6089118d8129555a889dc4431c649ea33314eb1ca593d23290ced1f52eae242a0a7b731163b08b90caca89ca4e9ae8e5714f889414ed2b408afced2b47cde4c5b75a498d3e8e122551228aa2c9d232e50912a8914593a445cb8122274a6397268553944c54bb3aeea3e04125125f9361de5c6e1314451672ae445ba6aa52cb1aa24c58272d1d1e87)
(br 138
(k 7 12 0x183213a53d0de40a462ea6ab118248d723a499246b9a491d50529aba144c5724a53158af44d6de4f6aea7a461ae8731e5e4d52f4f4b7a5e9e91f235a46bd044c88b5cd542653a4598331a3c44909d2978a3c4531b18e925e9ac45411723eca531a884f112e921c9528cb14593116297c453aa1)
(k 8 14 0x23a948912e632bd2828ca3a16cbd94cec2e489326222e4c942852ba4b92c63e3a4b91735704f2af6d42cecb693d9dab224497a145cad69f1103a93ca4db48342922a10b15a8874285548c7ea253d312928898c4f475515352168e8baec45e76ac93d98a3ca2a6b296089ec754f23aac887a7c449494a5895953e2253d0b4909e1226390b812ed290e6a5348bb1929aa2381296db3b728d74754f1aa528c93050b4911215c87769735261aa1063d1d578e9294aeb26c4838ae4397c439af49a7c4442a2212ae53491715c872795f53c6bd5c87252c745edb3b14bb6919a2889436b22576f52e7698c7d1721)))))
(br 152
(br 77
(k 8 13 0x3556f1f5171b31527b2d2765398f3f1d24aa7a2d53d968954f62a4ecb725cc79f9cc9e93da5a562d443d3d2f8d969183114f62a2dc5a90aa4a5aa79fa0cafa928e83eba495318e9254e629c874182d52b1117f0d4765a1426c9d439a449f10e5ba0e2a244c914788aff1d1114b54e839fd4c5385bd5453d1cea21cb78e87f13b8da9d226b88322e914742d6764453da3cb45b96b150d12c4c95391d5bcfec64749110d5fab29ecb441a3a45d23151624b67b3fa9a4c4893a51521275922449d6887332424aa292a428327d820e65aadf3b52d2b0a717d2b47099488eb2f638639d460a0c9f4384448217485a4a3ac94bc0c5392e8a94b4f65a9f93f184b94f642e3)
(br 82
(k 7 11 0x2552f1d29792b4f3453d152a2afc7688f2e4b51b29d8891b5463a86c0c2744392b4ab64b5889591b254a8c952fe3a2fe1b2d0aead4aea6ad91b25acb6222d443b646ccb45daa63a2e61b3f26a76891d253b17247b641868651a469329f038e94f2fe1b21)
(br 107
(k 6 10 0x1cc97a9e830a9a7d4c6a9532350c4f4b7cae8691c84ac94e4a94253c4acacc653d0658d262bf2b2d22f5734f4f687152eaaca96908938c959486562e4a92667b2d)
(br 142
(k 8 12 0x9758933154b5212d42dc9751a7a7489723e428513e4baa45e9324a962132a32565a2c56a29296ae4b190951185292ec7f2c5527d10a103155e915485624a9522fce93645aac491aa47a214bd2d49527e8da2a5aa42b13a86cad4a9418bd242d14fa1c156a2458bf1168731c972fea1d4458ad46392ea99f8873454f2a4b50c95392e63d46362653553c315446c9d2551069fa8625e9f1b22e2b94e4398e8b8a8a8ad2afcec8dd264291)
(br 92
(k 7 14 0x4392e21d4f154842d4d99697b364a32d62a9085b8ae36abe8b242a1266564b46c97a68c5521aa9d4438bd4ba2e25ca795843a8ca4c0e8e2f4d1aa895aaaa3c544bb64b58890346d4528f158c843d3cc0a7ebf86a429108596a42c9286539438baec8c8a725d171cc58d3c60916878aa421cd3b21e5a9f)
(k 8 13 0x43b65455449aa328691192b045f9826ca4a868d18ca742fd4e43a2c2d66a4d68a17ea731cb2a6a81aa6c10bfaa8bf1766ab2a9ed92329e887a7ad62213a5ac461b3f0bf748b51825aa1cc725e22254874bc43d3cb1a9e58d0ebf868930fa49a9c31ee28725e331b1824e841d4e368b853a0e7e344bf17a5f9a2871aa5ea5cb4aa717b18a745c9e9a2371191bddc68a2e2b98e5f16a5f8bf2d5a34f18e4e903608d145a1e8e0dc5f53c5731ca745d760c745da443a9f5f14719958a4af458932bf31cd1aac54918b14547187ed2308e340d1f9e94721))))))
(br 107
(br 138
(k 7 11 0x566aeafcac18cbba7aab2f45c88b2e4f702aa93d5d93d2929ecad471734f31d8cad896d245ecf6be2dcc71aa912d49da385ca44b52769f2317a5aa0c4d53d5d96e5e81bd77635ce5e8b8b791a4c5c88b50849a92bb2ddd252497a4a95d8d1b2425d98e5ba2d2d6c887176e912e4eac65343)
(br 150
(k 7 14 0xafcad1f23e8322e2dd73a3a3e93089649522dd47325355c85a98569768a172d0c6396a548b51aebf23159435b23964224690ab32b88a5420c7350ece31cb5135a1a46b9908b5246b9aca1c32490dcd5341a863b52191d2cb0a82728abac6938c9414652588cbc90a321b45aae45aa66233d)
(br 141
(k 8 13 0x58c652513d88a332f53c3256f1446acf41f576aacbe9e15588cbec67322294949b79298b9292c53da78511f5170b5289aa8bcf45aac48ea54c64d53d2548739d4cb1a9616a4ee14d525e949f43e9224e9ec2d70a548fa87a7c8c21c952533da985ec65455048ccf4a2ca696223632534b9782a4c948e43414a491ac72f19254cf69e830c2b4a7a29291282bb2e5d2525ca28ae9948ad15258cf468575749cb4f928bed9c21cb16c96b6f17a21cb16cd3e3b43)
(k 8 14 0x5ec951d46458a7649ca45b98e10ac92dcc216e63a4d2388a7a1cd435c85295abb24442ae4112935dac4498e64890a48d8ea17291f29652d354f6e68323e2dd2f51f2693292ada964ad555268e14a94e7d4ba7c8c94992185694f5da1b242ae4abcf63a284b172d0ea22af2b47c1885bef4ba3b4e9172e54493e2ec6cade9e14ad9324a910a112a513ee96c889a4ae4a629e615a53d2ec6cb1c74ae4c61928509530972d9284e7431425491f2229aa7b7350d922556e83112184464db3d568aaa550a2858e29e39d0c4a97c6f5d8575ba4d1721))))
(br 157
(br 82
(k 7 12 0x13d97849c7d2f9f8911234916f4f16b3d8d93d96c44a0a222a52a40d459e881a8a912a57e244d94fca4ac2a0d15d31d05a956c64e9163a63617f1196c942a52d8e9cb2923a476ce748fa4ad4246d518f8bf3246a97eed11696844a9ec942861234ad23c96aa2b96cc746888953d92e5a19694f5251925d94f8e9cb730611933d2363a72d0d261f4a12d48e95ab9122bf3260721)
(br 77
(k 8 16 0x4752d4fc4b529a5b8c8da4c476c6731ca8e91d3967a4769229e4b032329091b9285ad1cea494af93283c64ed649194a521495ca1ccab93fb1a4c57e7aa4a4b0338e3a4fde429283a4b931cd2623a4893c5f21c92a3a9729e078b13f97891396363949f3b65a444e5928d91a2649b26b8e91d94d542754e24b1b4870247525aaa7e94ba49493a429294465a5495f526423a8b52a63a0c73186d254b6484e6a71bc88a42974889548443a42c1344c77293e7d23696a4224e4a44652a113e4b51b8391b8b8648bb3d23681ac481c852e8f)
(k 8 14 0xe71b13571cfd0318b358872fcfa4794176cb44f8e623e061cc9ad0dca2873574c84485ca74ca44fd1b306a246d3f6c8d553535908c92ec9f25f57484d99690354d6b11162214a95f9d212e5ab8c6891f0312e214e544a9e4f96a45ce655d172de8b43908c9264a92fce9152b12a2ababe2bf433a656394b5a496957e9f213e91b4b46c8d94b96a54af49fa5a9092145952d110a5a952d511654afc909b216552c74389ed44e514e8b1812f4c772d14325114a84b94ec9588a2a4ce35f9d33f058a7b49505922c4876c8c7888c974c6c6497e6394f22d3f394d22fcc7b694732535149358fa9368c85231d)))
(br 142
(br 77
(k 7 11 0x456c672cf42d6a272cd42fe32a4cb455ec658c90d452daa9d222a90d44e517f2d3ecac354c92fe5b17206718e3c19115548f3a463cd4a4cb6c65547d3a6564f46cd3ea73f252445293ea1a478d97488354e7e4f52927b731d29ed8e9f1b)
(br 67
(br 99
(k 5 7 0x164752b4528a9d0d1f56b64449b24fd15485a291252484a0cfd2d46cb246d22a9)
(k 8 16 0x15117f58e9e8c95b3f09ad542b475a1a9642456520a7a3091a795b439fa2ca4a325055114b21a1cb4129458daada1a9248529a7c6c5155181889365298a8751c4974546ca14b514aa908f2d4856c9225495494b967e2c454ba51116f298d8a312e1c546d92a65abd25a8ca52237494b642484b5589214892954b54a88518ab63544e51435896e8b8a86cd4449b94a18fa555431f5624454924d6e8b908832b4909b2a32a44195a0e2d9225462d52254954a494648952e51436c94e484a95b8a958a2e7e14a54964ad27c3faf445952b70a1d9ca1add51418931fd5a4fad65ad10da235b24b436c54588711b55a246949d51ad945891a1b21242e90752b51612356c85111c51ad94286ccfc889d315484409b24f62290c6c819b2889268b488a192d91a06592449fa3696a0d52bf))
(br 167
(k 8 14 0xa18be4ace7212074524615c972f8e71558c1b343436428ad44326064297ae50b7458b1484d52f4c94bcfc4f6e6a1c6c1a31517681a93212f88b394ae254e9ab8bd1627f27e0e5152112a90b44a294990afc88b554e2424ab2490b54bd4ba44a288392ebb96f3d8d8ab92e575dc548e6458d9d5aaeb79f8d88912f927110c949d5c91d245392f0328e48c458e7435b92ed990a945ea4a246aac866a5454545481aaea4c865641c90a9c64a5c48622a4ade7e28757526527d)
(br 57
(k 7 11 0x8a96b3d28c45c46b44d5326864b67f210b59e93f044adc976ccb54617343434648b2869746892b6ca8ca1a5664ba6423952aa50e5455a24c9d23a52a112c920649b46427d27a8a8c9908955dd45454a4c845387e7e192359d33d4845ea56364849534488b1cbd7286498f212551691)
(k 8 13 0x91d445f94748e432d146549214bcfc74a7b1b123a8a365267e254bf2aaa4c865a7d2a231cbd728a731c979fa3691103a890372a361ca5192a5fd0e5a2af4317e74d253d9fa94459434791a42a2e394b52154e5b8bf237171116a97ea717e4ab1d220c796a8cbf2549fa36e9528a4b4496a7f1916f113a4fa12e4791b3516f231d32b10a5a9533d0d92a9ca3968a3962a25cc79f95348e369112b96a7e5f92a4467a74a94545a24b458cfe32254b1889d27d1bd8c2254645d164b9294b4d91464bc84da0eb21308bd728e519552254498b930c842dc9740d3f5188d2e45c91b492ab2b90b6427f295197e7492a40c9390aa54a1628a98429642265464ab945192a58a426d20648e5a2c57aa93e872ac655cae8386b638c92f52f3f02ad458e2552f031d21548b6c9a3151ca67e225dc8b8185745c9749c8424e2e4bc6d225f)))))
(br 82
(k 6 12 0x4b488c845aa52868d9285294f54d4d46c96b1139464c36434f0bb2fca0b261a236e9928a34f429ea928656a3bb464c3428447a4d92e5909214fcaab649d3965345)
(br 167
(k 8 16 0x51d592dca4cac292d92d545a394e28d6f232a2aca921b25ed0ca1a0cd41b355a881575ed54bba89832f256a3977358a9239f8aacbe371117ea1a7e3944b96f1b979159ac344d52f868a2cd52b4bcfb192de396d2556a23968a12f77256b721e7e50e37290aab24a399341565358189fc8c64a1503a48a3d9c2f94d4fd152cd54e911b52d474feaa9aa9a7d2829fc362226aa6ba44692f8893f8ad544fe9a565418ad0c94c35b24a4d9354aaa8a9ab254321)
(k 8 12 0xb54a491c342d63f191358cc0c94a7a2865e4450e6a843c0d7e4ac94d0c5066a91a53496cc54a08d940e864652350692324bf86839a2c8acfce5aa8e52d69a9ac842d62258c327166b316949f48f1771f8c8bf2529ab661a364b5768d52fcd98acb42a29eb24e590860d245e8e23e9423250ae99488758cb1a56a3aaaad1b2a0a429117a9f0beb1aee2a1da5fd044f977351768d2f4a0a42c98688f1631f394469624ad355ea444a5b21cd7a9f2ec9692226c7342b263345)))))))))
(br 97
(br 132
(br 148
(br 68
(k 7 13 0xa2d5ca0a8b4b2caa2cec21d0637941516ae97ab69d97959d5ba5c7c1bd4217b5da0a7655e8b2b22aa2a9a106b72965a61d6f55ca3a08a55656baf965516965fd0c388aba56a5908c5594a58894560851b14a5a0cf4a697e1bca1a0cbfb4a1e18e3bd5ebe2bab3d5e9725)
(k 8 15 0x13e9b274495260e7174287f484eea50a5d5525516ae9687327e76ad11e23d4a21d464e88ed95362f4a5c453eb91854ae4a22c51a348f21c95a5e9de9c8e4bd3b27731494aba772bbd852d72519b421ca3c28d7d6a0428e575d2f6ca4c52538c772b6334a3a1a4aad1064590e51cace614a8b2ec3c90e854fa844e8e32b443cad4249536215154846b334874fb044ed162d9464453d4752d25a31c89112f49ea57572aa8eceef643ca5a1f6113b911c53116eb5a22b92f442a843f99a9797ea523a87a8eca15acd15a52cf452d6441cbc62942a33985b28ca192d4c6969da5f93296879726095a5eebc2da9651d6d3e99))
(br 162
(k 8 15 0x4b4c7712622865b5f1465084fa8cc64b51fb3883107a757c92872568fa5e4e9362ecc5215433b04f98ee211eaad5e2e25abb2b498a5eb92febe2bead28459e969f9db2451c493949698ebe2fcabafac92cea394babd6495a5b659d847d2250d6450d962ea50bf60d0e226e2af8ad9d856942733050257d172c2baaaf3b64971485191432b47d1a256aaa3f3b2965fc5d4b4117e438894a9d22831f40c933b48110e8d48896ae4ad4f8479d2b91d2ad4d95f21c4b50ead3154627e31e875f2427492a5fcec50e424a97f1752c7428e3e4ee8698860a06823a4254c2b4a8498ae54a12550a0c92d7d1a294b98ed3425502235822fc954893127a478e6c111e39a453e0c3511125cd053120420d412e92a5fa454a204a197e91518489467725a894ad42bd)
(br 78
(k 7 11 0x23f3d4c4216ca3993f2d15a20543252324be92304812865a2555598bb498a5aaca649fa96a49713185c91c732245ca7d0e23c4591e471cc8927e762249f25ab928d33112928f949978819683490a8929240a464a1235d2054998a94286ca4f86097228437651428191c732789932931b692d494a8cbeaf4d)
(br 71
(k 8 14 0x8bd5c5965b470da63cecb18e645d0c8e81bbd851ae4e32e8a5284a3b28b7d0ce61ae4356cab8ce63cfcab98f3b0a3639136bd0c55e5a98c5c3e56cabc5c6388babcec15eae43a2e38f26add0c8f5f0a5489421372d5c896cfd43b688734a3e6f0655b4bd14731169b9ac73da39172929ea9b2dab8a34944b6c33d4c68655c954f5599dc3c8e93f90a4a968ad5094719c98a5b175294750d3e8309f50e624ed319286baab579694d22ea1c7d31111abac32d5c9312eeaba62a1c9459d4dabcb6de28496ab5c74b)
(br 92
(k 8 17 0x1435551511543a4416d0a26296d2cbf3a496a82a6a23134590f28e88a4473262e33148943843a14a3c54753fa640753ba448b2248766c97e14a25f88922c9921e5a1cd8b10a5ed8686a308951851a648d3f8ed56c7f40d16a512f428909dd1621f2b5187721f2b43a844443aba4728ea6b28452cc4ba4bc95a5e969ac1be5696d54a129331b291744a6c10f2da19439793b4bc97a8661d6daba2ea387ebe4bc5e943434ecb61454316eb6cb4de4bd2da59314ec4396eb6cb61e9f)
(k 8 14 0x99294a32849d8a146a1e6086c608751467fd391c182995b8bd5184c4fe992454a28d43651264752548932529463b475509cc24d5a3b89896c471bd0f4a8c14187521ebb50a7c59c8e4add24b46924cbda192b6b91549542890876093624c471324888e39899505131f2ae9d9322152355093c88873991f6056b4fd1343568a1ab53e10b571fc878fe8910a4ad313fa648b8953ba454a2771f2aa56a3ea1a932d11643cad3150b8c438774588b21d1a48887c7d2d21c4a912b74c9312aaad2ed3622c22d3248a5447d1649a249b5289526c11ebe4ae1e8909b3a91299519511214c682a692d4c6ca7512656d164da942ee563094da88773aa5451e5a97a63150d6498a5534ea44c9542c7))))))
(br 148
(br 150
(k 8 13 0x23a22a81aca8aa308b728f21131d4351142a948eaaa2251e86a6c459468a871444da22a811c5113ca7c88a74869498e93b8890d2aea0a25361fd19568cd222794f9512050d277114eb244f48943536435154453a55d411025ec650d455114fb04505726092f6badaac8b72763c93a713045bd449dab2818c941335598a959464c98e92f35d5913f3b88a644493666ab25644feb297ae62a2af4b35d594ee22a1)
(br 159
(k 8 14 0xbdacb5709b51ace445495baae2c5652f54943d3d3b16260d14b28c755e6a2749b284a52c6ba53e7a4668ac90a39193b5f8a54194f5144d93250946b743850d64a497b454ee0e57ca2c8d8e465454ed5f20eaf2b26a28cb1a28a2a6a9ec85ca51632514a4aaf591434396e8ca834f8aab45193626ca3cd89da8b5731cab98f9b31662e1cde515195052f484aca6279419194f53b56531af841adcc7a5aec569215154a1bd5f2fcaba769b2b43797ea55c8a2a94ad648a3335154c8a348515335631d)
(br 153
(k 7 13 0x2aea4c8453c932f571506ca13f4b29b1d5654fab858d3d45a489f18e57eae9b9db9453eae0f29f29686a829b26485a490d31ca4aae86a7d422849f5e94f23c9f9db047299a60b023049ad9cc75e8b3a0f4fa48c741e7620c3795941e6d5fabd4458a762e50a4650d26491ac526435429d)
(br 162
(k 7 12 0x2aecca2c5ca7ac154461d5faba762e4b1a8c74335825c9628ec3c4ed022b51228d7a5047120440aa289528a56491d2b4e9535722345ea769f26d821b4c50773698aafd5c92af444cec4951a4493a52d24afc7562e52ca2aeb1458bd2ae5eac6a24e8851655251aa12f58315)
(k 8 15 0x27a0e99aa7b4fa5c44b6ab31f2aab69556b8aad2e9e35c24c85aaa7aa6d3d597293d155a7ab34b8893d17264a1458a4e3b57246a58c5b69578e88b15558b94c1ac9232ba9ed2e9f4927a9a91d26ae54595d4d6a22973560cec3c82c67aa4d3d594ed16216a2594a12649f608509354c9635d276acd453a0932f66a9e8b14f521a4d3c52e2249d64aca433b7289eae44c93ec12d2a88992c6ba9d336320b19ed5d3b8ec3c2d89941abe5f8bd4bc576225952f334b15097b4f9885f622484a35097a4657dabd3e6a2b291d7d5b55c5f9c6afa32546474fa496f544c393b692df652a2b7d2458af445ab62e4b1b48e92c6aa18359afd5e8654499284a8942aba92b13068315)))))
(br 152
(br 150
(k 7 13 0x27c5d911b6a569d23a88a942ed362dcbb4e9454fb044791627a8f25687a2c3161e3aa1d462329ead4c10ea52a2a794f8791112e93e8126771484baa9b49435365c50d5253ab917e648b93061a28e5b949acae62a13ac7146d52a2a5a7f0d29775297612565ed3632434b90b931e8ea59fcc521a931066493e9d88a646494b56521334ee445c6454536b311959414ad0d45489946a5c4536a1)
(br 153
(k 6 11 0x27ac12e2b923274a4ca398e4fcc1276e22c34759cc74ca9b0321ab289953606a108aa66325c9622c4a127d82bd25659d175f917535362f54da7d245d54d90a4a35575586333b)
(br 159
(k 8 13 0x5fa977117f6308baa9d450a0c66b24c3906afa96bb13b37906a597e476bf6717eb8aaa285068e9111064457f2b22a88d544da1a6ac770e52d630eb5513a50a0eee8721aa290dd595f16a994ec5daf72224cb226c8360890d2c4a94a4e94283142930a1afa968b2b828c377b2228ed945c8c16aa8ab51825cc350f47075b883997f2b47483438c12fc86a0c86d2d321c6b09bc90afd4b9dadc4c8a4dc53b378bd4ed49af90d11eb55ee96c7)
(br 138
(k 7 14 0x28aa4dacadc5c2f6a2a4a8b6f17a9ea935f2b256da743ae243d3240c93b297118e998884ca6d2b508a0e2d5b4acbfa493d5ed1cd3ae2505321712668f87132832fd5fb296b51e06132832fd5f5ecbc508bfa48b15ed0c66c8ec3cbf15d8890f2fe06b2a9395438b1304a12b274c456528349b882e68e28d6e5f56c2de1e276ab774c84197f2f5d45ccf57a28e432f75b5debf4f)
(k 8 12 0x6656d10e911722753256549266bab529627581a794f9296f52d81a6a7ac1058a46a266c745aaba2d74716b4b8f92b57d4fb28b533676305455ec642d6b7cad5b52e3e284b12e458a32136b974dd448ada74d443b6d25ca7ac19d85c9622e4b1d5a2d752be9dd444d962c1a4c84a8982264a5284a3638a13061a23a2956b5851721243513057224260aa3474ec90aa260d2d1e23292d8c8b29b51a284394963d7476c945fa970d1455892b4cc653b03)))))
(br 160
(br 162
(k 7 12 0x76d6446869479c623d12b10a596a7672a1a8aae42f6468f87728c51a04afa76a59089dc84cd12a858e8e552e4ae911d234bd5c89a8ca1dd2a92a444788f308ee51ad51533563192e235cc72ca9698ebe07e39cb62e39495a3f1d4b472c9472c6676c923e2357a2861a47c5ccee423964a234b98a8bd3b65ac1)
(br 99
(k 7 12 0x668a118d5f2665b0d2771d494a88c9264a19689da9a6f2b32352e7e8ac442be3aa76a52b592244a6a76a52b29da6caca8d7214b9dc451550c8426ca35c849cccbc912a8cfd154cc64438b74a9322228aa1c8b50889a765b57c309123fd2d36c1)
(br 71
(k 7 15 0x286a3dbd575ec8ea33332226495960cb4a3c54a3c0c2ca326492d284855c9474feda21cd25ce3e6f1032f63a968a1cb7160c1bfa9aa1ccd254b61a2771d4cd2d276a1c96de4552db09c75f0baa7b631334cd668e83c8c869c6998a18a8993265a19c5a94a56c1c879fa0c90a5a4cd2d4fe264fc88cb6c62648757cd725b5745eb2446774b)
(k 8 15 0x7753c9b214bd0e25453f44ad445d4acd09f28d0e5ea44a88aeaa33f2b32d8895d545158ca649f99a5b444a934f56642484914b622a127e728a52dca16682654a7f2ee5ac9115448b54a895225322dcbb4d88aa250729eb6a269b50b049f93b40d2566925609112b2c18a8c93065a2669fb95151932d142c186d844898214b48a1c4aa2c9b0874888745a4d62508529fcc1222a1968c118288a862a14258c844756e58c645b93645b067ee329a5253b72842d251f444a14ed16284afa9b5747cabceea253535608a5c650d2c6b50abd54a52151721242488bf2da8fdbd0b5110e45936c181826ca38cb948ca1b51232c1998b5232e523a52cbfa795faca772110e45b067e142852b42c5af1908b4393f5e93311097a1e9e40ca1aca26c18a90d09b0ea40a8ca1a963a86c848aa1ac10995353b5a8d72ed0a264a160c465ab9))))
(br 136
(br 159
(k 8 14 0xb8a9b2129f3547c4d91651ab72d29abdad624c8b21e262644cdc4abd36b25ed5ba7e1c638c762d619d91d44cb0cec63b88b931d61a68c72b2898c7711ca31d228718e7295731d768ed34b0cef5e3068723aacdc54dc39bc25ab54c936485354bd2d508bd5552d528872f5aa296c2284a547831a9a4cad4a54ea0cb18a128f2a6569e226a7a8432a9e87b885cadd4731e9a2a2b5244a323c86a756114623d22b91124eb1d3221c21ec74731d7b23091868a32457228c43a76914eafca68bb5e98759ee24f535107234bd2db189960d711d34dac9619d8aac869f4b)
(br 150
(k 7 11 0x4acbb0893c90aa525e4ecda295353ca2a9f13eaa94b47a1a9b06d435354f9355da74276e2116a52744ea7e76c908f4356a5d9724a8b94f8b72ecb94eb044ad0e5ea6a2f69635e6f2df7343d4b9d96911359256b9a6a8424c89638810fe449b436902853057248d4b478b1ab3472c6acd2e1a4f45299cc920c4d5722e47d51a7d3a99)
(br 138
(k 6 9 0x16b56d57246b4d3c5fb2a566e218f594c97b4724a494919065fd444e97355a7cbc97ab6a3947a48991325eae45edf4bb93ea3a5f73a7cd418ee229f8116a4f946632c50e13eb95e847aaab931d333d)
(k 8 14 0x72abb592ae58e8e5744893b513069f35172ab94f29f8155d8216191d8d571aeaad3ea22746aad6bb3d23e8c8a8ad4c15767a23e9d5895747eb25fcecab959a38c3ae65fd3e6a43daf2fe7655d5d17dc0aaeaeb046093b519e9572935d2924c9ca6093b5197c0ca697a8ca9e3554f9ea760c792ced2f81d2ca7a96978a7ab32f4f42e5362e5462e53e63b8842a9eacd1c51d4b5c6b238d61354b9a7cbc2c4fea7cf4284f27489f5ccd50e51d3d4d69a26c9f18e6f6bc26c9f1bf377d15d5355795895aeec7584b9a49579e8b9a7c3c184e3254c9ba94f29eb72dec75dd47a88c92558373122a8916bf13672aa260d2e7721))))
(br 164
(br 116
(k 7 10 0x594b7cd450b16b7d64a6c8490c7499a6a9193548d0290a3b6124a2df352c3598aa3a8f28697891d8c2fee691a974f998bb9fc344397a8f89db26422bec91637112260d64bd9295f5c53526ab18a9633949092258cfe3b45)
(k 8 13 0x544b490a60d1423d62e51cb2d1172665e5fc342c68a96c7417b154089e97f1d2f6a225e5fd45922ca4b63b5111d5665a5662a814c846c74bd2ca2d515aca6a43d3f8ea64979765fb25224d443d64a28bd1e487479354b6ce8fcf42e4b72f4d63c93543d2c96a7f2f609352d4b0c548e84eaea9fa44c1ac88b454b5274c19ad15631909e8c6a526cadafa2e2ecad27ca59d93b35452d64516be43a2e50e771d061c691262a7b4d5c83f10a8727f3b27f4d43476c5542142d50a126e7627a87a7bb415a4fa35db5927b4d6091d1474523a3b4c94768a2da34a257b29b23b0a3c22f15556b2277618e844b969ab929e4eeb23069a8eb8d6321))
(br 140
(br 88
(k 7 10 0x121544ab97b1513548a2a8f21e47d3b55e7ee3266aba764cc47d86064fc998fa748aae4a688757c4ed360657d17ab8c12669aa3a915e88b44c2f5354896a8f16abb2be2d57f3f9d94d26aacdd45ac763f45)
(br 76
(k 7 13 0x4b431d0d3497255e3ab53349d29a5365a1e4cd274e3610fe43546255156690a3c94d3553a29ac7316c292ad521ee35850d3091d0e34363ab511d5a9e4cd274e35109f926a38e8adac8e39a8c0d6486a1e23c5cd350d9fd456a4e9594d62a59d0d47c2d16a51ac263c748a85b5a90ab913a7d96a049aa9aac91f5b8729035925b4d4d57227d7ac122aac8936391d4d6c24fd157191f4cd2f4d61a91)
(k 8 13 0xbd2424fd1e6697b6123a2057b4514720d2b4d8a2ab4a2a1a9f5e84fced1f40c5693ebd9a9352f456a369ac10754293f4588f435764cc8b24c8992abb4e8c723c4691e3f93b45d274527a9d569452748ba76b709ed150d4aaed3ec911f48876a9a8ea6a792424897487478913b438923352353a4848eacaab94b9da076743427633af8773783bcce9687a3d3623c5166a8ecb49ac0c23e6b3b0e251522bd4f81f452cea8f3bd5c5163a9ac0c59cd63e93547a1b2d10248af4a289fa7b512b2918ec7d46b9)))
(br 144
(br 88
(k 7 9 0x55c95a4b031da224c98ecec3488d1dca34491764d1426e7622c43a452610e917693b8eb8c8f8919d89ec0c48cee3a40ca18aae492a7a8f9574986735c6b9dc48a1dda22e93172a18a9030e33c99244a4e3a8f)
(br 80
(k 7 12 0x7d2447529f5f0c2468ef3b13b5348734da44d5221ce8a245c61dd1f590a31deb24795921d3b719e4215c6409434951f47a243b946408a8cd54d5c89da4ac95349da8b3547ba471902478164ea5cd0343d6569087acae5aa2e481b028745e6b151590febe1235953cea439475569b0d)
(k 8 13 0x14d22f5740c9aa9b3b23f0d14a474a6a76a53987723ea340d149fa765166a55cd75153ba68934ee3a8f25a8188f4990347cc64348f3a896a3e2e24c8f9d879214a294547ba423c93afa2e23c939dc755a2548911e86aec47a942ea9ead4d93d15a5dd7c6313daba5b17151515027193d4751f3b4fb241933d23e23e7681a355a1db2d15a5aced034d8a2a1b2d4ed3ec123a8a92229ae945496c751e10a39a3c8fa5a1a54556e7681a2c22cea4b69a8b9fd4a45c4d4ea43c0c868ad102798ecb46494a29735535d22d4918eced3e21c818eeaf877a6d5c2e2309d55f534a1a56a3a1e3a86cb4acc7d4622e478d67708f8ea1b2d0753b90f030a69d5d247ced36b9)))
(k 7 11 0x4fd510b748e6697a3f452a27293360d34b4933ac961566aa48d2fa893d5453255ca120440d148f5887527aa7a1c992c2b7a8b5721aa291e93048dcd0e8b88f4ca866b15172478b9abe8a94d4359b6112759999599f97122ab12769123f591265eaae57d339dd868b1d2b24cd35a88b7ccd15478b1244b8d8d7522cc111672aea60d645897aa6d468b25)))))))))
(br 88
(br 93
(br 92
(k 6 11 0x28c8ac4c6322699d5c47946a1a661fcc64ccf652d3f070913f8449bc7b47b5c50ec64469e50e7650e0e6bd1c8ea428c9492862b17)
(br 72
(k 6 11 0x41d1735c8aaae6ba2f5321e8aa7e609174522a35ec25d5512a30f454c120f3fa29943786f3191749c6c1ddd298a2a13b6ba2e9347e3288a744f87545cde1ec6f13e2588e262f5468f)
(k 8 16 0x12922274d544ea52a12668f236949290ef1b748754a51747c742dc774093a475254a6aa1dd0713f174792950cec99a264ce8e2048b5b824c6344d3b5aa9f773b8a9d253b8bcc4a199799a9687887a4ef650e9e48512a988d26c9522a90a32890fe3d8afd3c8943d2681a289b14f57ca8c3d02931424d89b3288a9754f40a3424e2a20465a2a26521fc7b8d877252a7a4c7b4e95350cafa971322a90a1e57c5b43cba44a4c898a1d5d4745ca62185d225266f126899ed1ed7126a9925485299989da225d53c9f9892954c4fe8a6522a8f276264652154d290771b1266523253e529d0de17489498f68f6b93f22e5ed145453fa29945448b4fd032914390aa6a2945456c643d15a8a7e8f1172dd265492b1b8e9f49092154c98d15020779da9249c75118d93f4451d23b2117ea9102e59488dba53113d47dd3294453aa5)))
(br 81
(br 152
(k 8 14 0x68c6447c548c9712f44baeea3d7e2a2866763206769458c9d223294af62b51222a489757c2f62b0f12f33b1933284bd526a24322a998b91f44551e915e89f22ab91c6479f49b68915629e488a8e455214445e9e5221365d2d45bd3e562a64c922136871dca72dcb7870d5ca8b7b8a526f10e4ca525ea5c5ea235f8ecfc17e9e4a481354e34387b19a488ea873b8cd5389fc751f525114a4d52056e8b1aa4559a9d)
(br 142
(k 8 14 0x3cc54a19353c9354554545c84a894d3cccc91aaa5d5555294f50e6a2a2a54d68a2b47d8acfc8f9b29087d8a90f4fd217189fa2a874093f2ae7724d1f94852ae43b9f49b2e28ca068747b448a8a19e48b55c9aa7f11526424543b94f43c85a2222a4c856e13643c64a4c84438eb115ab54546429986b50e7e1ac53d0e061b2b90ea810ee49ca6ae5051927f298fb34a4a3e293453291e11f152d62229e45c0c21d165167f499087728b4927f1f94b146ca8a25e2a11e94c55450b52d8ad4b88f2e54591cfd0e4fd331458ca92b52a494c54fa11f1146522bd)
(k 8 14 0xaaa6b211298ab544a62a21e42c52529aa2ad9222445414a4d525694af4a1b442dd4791b662a22a7d8c89ac0c245169f9a2555ab111aaa1232d990d3c24ca147e425044fe42a8a82812742b543298a86c93faba3ee34a424eae81a3e9d8cb343b51945aa210ec57288b2844bd5ca8af62a3952b22272c851912fab9415ec567e364569caa12f6671308726c44d7ae99488f8aca86b923f1362b96421aa6c97ab9252cd8a91f23ee323e9d07d6cae489b5489af63345)))
(br 69
(br 79
(k 7 14 0x1292771d10e4d850a231348c9338d022846ca771d46489a47115c8af92f1d277119491f21192475a262843a192923c9d31850a22a3a1e4649c3c6289dd1c8e53c9b11f3b538a1a9f3551c2063acd3050e2e52f0308725e0609676a1d4fa184ca1e46899132e5454094344c9b9493a4749b44d1f15)
(k 8 13 0x3664246e2a54d3d2322a4a9527d2428a9324552e445154eae488821e22e3223230ee43c0c45cee43a4e3a19c8192691a1cbb9dd1798a4421c176629781a6c2835588824d23119f83ea868124e2b1311171877284a6a531147e46454a79314dc0c3e936245155ca63112862e51b23e073b123259439dc7cc615248d155c94a66d3c87cecf6454afa764ee62912944ee36cd49820606a18d54985ca631171d3c81911285c6471118ea62629a26099b2343a9c3e8812759a22a9dd3c890ec34a920768dd3db2430fa2049d66a4e864ad5531425d72445031d0bf355458ecfc40aaf158994f0a7294995c8934093a24d49446368744e46b7))
(br 73
(br 79
(k 7 12 0x8eb24a495264c8531067668916497b192428183392f4f87b8c43d215492e3f8cd3c90f71ca4a2aa6878cd0fe9a485535145b25c66c3e7643e2e54488a76e519a7994a0416d521f4f28f27698a265b9a224b194559a9d)
(br 91
(k 7 13 0x27531242948813c80ee3d90e9f0f22b234eb5c7190248c875488da1c308f243c7e0792796d0f9d90e8b9f56a314b52252f1d22a9fa671312e48c56a5e5248ca92d4972768f9963622e4850e94c7515408a7a47194553acd)
(k 8 13 0x2533353c891129488ad3d3a10c871fd02cd15a5088162850a04d52e8999dca1252c91024eb344092932b169e4a4d52528a8c990a0512971173c8fe46c971298d9fc5a8449956d909298a9e50e13f4563a8789846d0745d6a0968745cff1d0965a9130f4d89721eb52754a4c49da7f1d44c465134757a44d32970fe4bc1c45502475158d8f24ec5c1de9e9194a38cb548c890b63f96a919131b0fe5aa463b912798ea268748afc0ce692367908f88a25198e881224649a29b1238ea1d52204a54b8c90878e8ca628446766564c6c4457ee30c53181fafcc59d90e81115988879093b21e22d54891d119a299425d0f4ed1f32ca41f51f8c95f21e3a8ac6d9aa7)))
(br 77
(br 79
(k 7 10 0x27695a5f030da5a98248ccc90a0622721183031458cccc3f4b22a51d574be06204b94a6666f17221d0247843c0ea68988ba04449032905118d296b8ee8ba3e665b0a14c5724091e4f529296a7cc5c638d2923cc62048f4a6670f)
(br 68
(k 6 8 0x8ea4294b5c4756a4886314ce3a49a4439d23e83d9f54e47515485af031d2475133e91e19303253536bc44a1)
(br 90
(k 6 11 0x4448f29f1b5144e9112763ac65aa66c0c98a4a8ed4c8ca62495154858266ccc1f4919d913207314e93ba2a36bf11d7191d8988ca744bc6e66b71193568a18d3340e364c5c6a7)
(k 8 17 0x4ed112066b206e91f4515c655d4928474a929290c9d94e66142d3ccd1589adc44453a99254ac8eb24cd8192947492a2ac11293b92ecd08629ade66d713b92a2a4ee5288a9c0faa72629ea4b3354d1312e549dc999a67654ca99c6691c677a48cd0652d92e878f6a712ebf81891262c188942244cd2a4771a55711554ce3348ef4923a394cd92a2b031ca8ac44a1c881aa6781a26bf266a9b5c6b97e35c6725e063b8c11ae918898c7b1824badf4e5d0c1748c1334fa172a2c0ce354d339884bb549d0a2a44c6c905b43b356306387a8b5314931ccdae0b6a592ee32e61ee1e334c1a58a14bccd135b91d4ec99a2688a775523a899f4a98631154e972a2a568ea1e063650399cc57f4f))))
(k 7 12 0x5c94a9712e4449625e9e1dc8f01eafa5e762450ea71119094f8788781a7c2252e4388ea1c975f88994b9d90f21077ab92e43c0c2584325d0f0f4f9ac244a92769790825c86871314f6f610eab92fab21d3e1e19a4ba1e062e51d5148ec6d6e0912d88ea44ce87091a786cd3e1e53d3b8da5d7e2328eb3466a5d4e7b))))))
(br 106
(br 81
(k 8 16 0x16a8a923110872661e3a95b194a4568b71dc873a9232129221f352d497a6b5188a521f63221d57524a127a3aa5648c46434f27e4ce52244ad4ae424acad8cc4c5ca522429595ab98cd145e96a2662a50e5a265522a33f0f252932549132da48abd45452c2a8cb4126792565ad116a99095c7d0d23d0e23d36a98c84d4f2b9172b51474fd732d0bd9f93d8aa462210e7910e8b0b51e67a9aa7f110773ad5c5167f490c5958815c686a4cb4aca92d10ab9d5729129a43aa6424b55108b4fc77aba5b213449912d4394a4daa6531d09b8ca92949154845a891af4874294b2d12e438871e8b32b0b588a3e10e812965b0f10a222858a8875a91f909d5725249f91fa8916b94888792195ae5295093f22c1d4852d63a51e2a86cb445a5a8eb4426e5b194c82d65b1d10e4dc655331)
(br 77
(k 8 14 0x48a56244998ead444d318ca1a4c68e959220cc5b25e3aa908747942ad06b1fc6f24c0ca938ca52c721ac154890b255a0e2994c52114248c456ad725a4c5114e88ca3b454850a2228925641c4c4ad2ea5cec4ccd64ecc5821ac4863a7d0dea5cc5a25243b902834cd423b442a568e9ac891d572b72528891d44e1a474112d18ea76b5294fa474998b549cecd613b5344c96a929dccc43a4e62bf04f9792a43848a0c934ce42474d7aa921254872e51d869334854525290ced1d3e9151cc932765c93b4b63b333592d12f111dc43a0c731494ee5e9090ee30c622a5d9e8b51fd454392d4ad4c2652254a4c498aca3b6751d3f9694b4869216b1d9dcce62a7)
(k 8 14 0x52a5c8713a6b14a7b11d4b90e13a87102973985493b13474a53dadc4b8fa4394a4ed2205d48cbc48c849514a8e9228739846c848709942c74a53da9c5287d21cad254a9474a55b887474a553818c7b242876ba5e0683094c34ab99255d6e4f57b19549424653215729e424aaa4991f425a8da9d52878e843aa42d50691adcbf89843c744bb5c86a2268afc5a90aa75285263ad123a68cc45a89d5f8895451553c445f9ae18c31cec7521d4f2148a4c4a4c95495a608791ad72142ad6391521f2d122ad5f848b1448b04b914324dae4889152860a467a5d1632934f4ed7223a9348afc3191d35d266b1ae52a3a9504753ca7a1b4318c4288e1ee1e735c8a1244a9628959233150c631cd828753889106a928691ae4286b94b95a21d531d22a56849c853f54c4c68a956e8b)))
(br 94
(br 81
(br 132
(br 148
(k 7 13 0x344a112e53994c71890de9e89a048f0f63b90f5b82eadc9698c879ed2e5091e43d324453eb910f5b887adc813e9264f65a18e4ba0496a82b7a19cc266222a4993090268a9456d2b4098e4aea64b4e62851e4acad5c8a94b46e4b44920449a5a2e99488892328ad40d4ca1a5a879cc8f4293e87)
(br 162
(k 7 11 0xa529ab8cc54118e39984a889f43e62a0ae4a897d535719884390ab931c8fa0aa492aa29888523d725053152841b6498a4ae939859394ad20d0e8115a928971dc874084f9f4c751c7721d721da7d24d433991d4951e91125a792f4b5253b95a2e443a0656a1)
(k 8 13 0x1492d3412573f292a6cbc8aa9b3123a878ea5693f2d27ea391597a3e1533d2629ec56577d23e2873d97a624750f2b49f96e6489a32525412873d9593d8e89f988ad4765a474ad1d491262a1a94870ee969262de867340d844c84b44c9fa4b5113331284fa18c7b24d4a1d45f0be7b13f25a269321e63488a198c7b2865b12696a869709ed8c7b95a7ea1d7ca1c3ce6194ad1f45f1dd0ec713f8e9419594d456626445d59498a7e5a11c2392b2eaca9727f5f2570f6392b16e4391c14ced5b93e4b50e832862e4d92865a9716355e5698a4b5f23e95a4a96c3ce62862b626a4cb45965b2524b31286c19d289cad03530913467a24c4898c87a1c9f98848cf63a2453150e4a24c63102889428727e5a8f)))
(br 142
(br 72
(k 6 8 0x4666687a5c99a928c9525512e464c617e7725d262a50f3f0e2a0a22e527e5c9a28c83a94b3f233336c9ca11f712562a79)
(k 8 16 0x25a99b64d10d94665a990d63f8771cd6e21eb73a91151c7725b073188a9e4b28e691cb4f6454428ff2d4c88126a4b6226312d396267b4b84b50a5698d1e2649723d3eb912d889250c64f9e461988968e6868bf94add07389330e288cfd2d409457487b0f69723c88a7d724a4d90f3152532d4c8898963da043d93f31549152532d2c6a796f4727f0713e77689f4a28b0a8288a632d5c81dd6e319273f28298840d0531d98fea2cb4a8a8253e63336c8b53952d4c92d4cd3f292b5688a1d04a0ca43fa0687a7e96cc552a51525a8b5154e58183f9e49907f3cb442a8f2d98a8e5a28e90c2286831f5024a4e21f493218a7a0e56dc51911f033cb64949038a96ad12a24a6824ad3d98aa67e14a91a8f3107f3c8db112928ca52d112351c8ccfe221d43aa069a20d233895ad909fa5711b8a063fa329916a4faa65a87))
(k 8 15 0x544246a3111230d464a4a824648c90ec672888d25194a4f24d4d1464a1ca6a2554ad4ae7f151356c89f5c94d4f53226ad9346a221c992a4b9a08e527cbb13f0d948b94bd2b8c8489325cd0426b515cca4a0a7b198a848895d45356c8914c92b5cc442e62a2e499889a34121ae90fa4d52223d73199f9254b4d150492ba463973191ca25ce63957252ca667132a274a522b52b3a4a9246324548aca459c8fb092ba086b38d23195c90d1d3254a54b4525a9f8ee6389f4b896a0d231235b9dcc713e9739896aaa8327c54cad0e4b439c548a9648a88f21c6528e7f969d451e228c94726b4f1ce2b0f15212e798aa5a9f5c876c949f96a11ed92e49996c450d529191492a2b98aa228c9548689925545133358c8c72e48f456233f047c467e99aa223c7712687172978a9e52331)))
(br 93
(br 72
(k 6 9 0x9f212425525293c84a225d115444bb3d0f62d8814342ec6d0618c9fa5cbc496125689fc448ec254a4f9e443c8f298a5418e6284f62b4b5318734353e95)
(br 82
(k 7 13 0x2248510b73125a2a621034584a0c8d87b40a535f1318da8a94c3c2263640a1a9485093f31424f34b02b9fee628a9faf893266424fe571ed061fc7b27e97131264b5294951127c7b12633afa9632531081728ff0921329445072f1293c8e2215924243f96a96c4512545414c52954cf407346c816cc465a24ca99cc30d148fa7a98c6c319133da061295)
(k 8 13 0x15a4492650ccc49a1a2864a29ca194d1412c7b479122348350c3b8fe41cccf34b088a9ca14491a49cbc4451211ec15692954cf486a2a5b47d4c622950935489f3ea7a1d27d4ac744491a4c5454cd2623d5a4a9295084a5193a52647ab444a52a290d99a7e8aa849f3983d87b4491aa926294a8423a969f3ec4c47831906895384a5028f2248d5483b9128325e930ff135088f0eea188931906a70e9255061fe26a103dc4d1e44d1aa911e9f348a28fe45cb687a4c0f7113c91e43c570ce7b4aa9c4968a0934531ca496c7f978931ed2a4bd2b495d2a121e9f3984a9cc830f64491aa91261ccf620ce944d4b2ba84a291e94a7cfb09)))
(br 73
(br 72
(k 5 9 0x12e91cbd3d247130811cd0d4bb5c23a89a663247513888436a3114254a56afc2131339a1a9f)
(br 82
(k 7 11 0x43c84a5484a629dcbc84cf41f52e4fe47130664b5034ce468783c952654352ed71ca21f114a4e52d4f24294543e12a70f21fc949e5064352e40d33919294f49587a7c46e223a68a444d1969450ff1b4a612bf)
(k 8 15 0x2346ca149715250b1c4b8f263ca4368f24292e811034b5524fc34998971fc85a2a12282a1c24bdd15152be4bcce26131548ff2926288a3cc79e92c4f92e2050d25a84a67132533d12984a5b2f5483bc4d2f509544cd0294a1a428549950d4b97c4452e5a94e7492a2152f255ae1e44ce5a8aa5c4aad4a10fe9f8988123663a52990e94b90aa721e638fea111394a7e127d12a5144ccf496a2aa2cbc3ca2a956b8a108e9ad2eb716a27f1150b1c68a7e262249921e44d8e3fa8489a5e2156ead0b61e52a264899e844cf4768d6e94b86896c4ac3d0aa70b6226a14ba1e9f849cc5b94e284ad4b88525c12a9e97f114653268ad442a9c4bab494a32749299eaa63a3647f31cb51cb4523268c54b0a1aa298e2b57f3f898a72a4a10ad2852e3c92554a244c6a6102b72fe36a294394d3c5690f1fd42539ce1287)))
(k 8 13 0x631ec2447b25a328f2735295a50a1c4385094a8739891a94a1254f6b710e2b4952646b3f83fa1e8da94f6bf0fe4ec96cc5453d9194bd3d3984a9cc7b528439fcb507f438f24a9ec9e92a738ea9c0f33143a9e9da2657c98a274b48cd622a81d7c8ac8c2194f9e92b0f3d91729c1e67a4ac3c9794e5bc8ce69f0992562a9f94a8e8a50f643a457e5381fcb596a2b132273112b1d4f8a51ae5294bbb8a59f95c6b9ec848a54756a54a1ca5a7a294c63d945284a92950e424631776b9ed4e9710953898a22a5237092452e12254c750943afc4a919496969e886cc54a8e88f84a7e0683))))
(br 91
(br 81
(br 67
(k 8 15 0xa0c8d8b51c14a32cb4791e884d3cb250d9b1bd233ac748792d3a9315154a54c52d063aa5620d4ba3b8c9d0b2235ca878591b506224ea738488325b2b8984c9124f08524e42a2a5a5925a71a1a1c4e6329dcb7929514ca86a2e3ac512144ca3cc5093a82e8e66f1369722698c8e5622545425318783cc444291a52b644d8ee52a0487a24426e276a32990eea98eb1c425060aa45cfd094863a429261c484d053111295a0441c863e08952c743090d38a644757254a128196b3429c899588c96c6f39484a420caa526489969663a1cc8125b292261e0a697a328123297ca506d1)
(br 148
(k 8 15 0x9d4b446912509524e92f4cc242048d5490f0f5194cc7421f214c461429121b268d3d1340a221bd4b2272343c8eafcea117152748ecb5094cae41074f9593e234998e84cb64ee47492a1a8ed94b795b51687574289f4750f49887e2c91ddd138f91d1a2a08c2992268196b34979574b686264812348e2e4a1379131b268c244652f4c91acd4184cc24b926290902cd4b896a644fae513918275323aae51d4261e7327e28a838488327e978e93f43cd98f9094748eb665a1d28ec4c4c9065f0d14189987a46733b84847aa2c750a44d094c622a50878bb1d23a999d5115c91d2152d444879dd4a4e8d90d98ea263d25b1921f5b4bd322ed2b43d429b)
(br 76
(k 7 12 0x3653550474c351923244488cb515ac919a7ae4889d25550645420c97abcb6564b53f1325a12f15aa92d418aaa33154cc889478ccb6564fa1f312822d62231cb9b892a768cd8c845d55412e24ac8e2a55cd924e661ce1e364b892ab0a0424c8968a628ca22c722244e32b996c744754195a6244cbf10a8926e5a18a52a1f2b13b2d13f3176887b1c3e93652a052a8c89593eb927495b1e5f09)
(k 8 15 0x21e41c248989ba0a045062684a341f49b89a1227d73110d13b9b2485da1dcd94d50224297c251a12ad14c52116a4aa046ca363a4c51d424b988841a930943492a42869199a9191cb09a0a045d90687bb484a3418b2d5c9314b6131128909226849264fc44189a230c74a7a263449d28536344fa26d1311f8ea13414d59a31cd123acd39a048c8731f63a899414f6128d1fd340e34363a7d1cc9b5a91a1cce32054a4cd3a14b0d2745293a8174866c74a5102e918a20d0f52c25121f43ba5a8f9232fcc78898a369111847d2963a8b0736c90d1dd114b53621a9b44d168117e06b888fc7747e4647e1e8925a528bf1e4908f455d2d90a6284dc486a3e96c663a4b4bf88a157226c7d4c44bce7090fa40ae54275))))
(br 69
(br 145
(k 7 13 0x4561eb9514c71265fc61235b2474fa2525493ad913b115257236494a22a4c854552d3c469154c874a2b0f2229d2a4ad21e995c8cd3a4d1102a9038b651a40ab46c926998e88523aada8ad952a1cada8611ad9a7a7e8f843a663a1d46ca1e9d24287a9c87a9e9f26572069909d462907291b2872654a731114569e434265b236d8490ae433a56b1b1ca6d167f13)
(br 73
(k 7 14 0x7353c28b739da9e5b276bf15a12d12971ca3a93e324d12563a7d094c3c972fe76258812769e23694896a796cbf112976684fa3495274fa2c6a1c3c35a5ce70922e4a50d2d8a2d8d4387b5c7485b43d325492968a1c11a7d1174a6429693e1cc7d8ea24ad4b886cfd7f13)
(br 161
(br 137
(k 6 11 0x92a3a94d5c4195a4b9524a531496128aa7ed917f3b10d44889b09a256868d9c490998ee1cb0a8a86a0d4b21a8aa3a97aba7f2d0e225d1225d4b9e883569a31f)
(k 8 16 0xb2d351712c4484fc8456ba5721b57323a976689743d4b3b0c5328e212c6f15d5a4a90f13a2b90a2691d12d72ae5c43895b291134d6c90f25e774f06b1c4952097e6888db64ed2755a8704bddc964c452eaea3a1e435ddae1d45f92f2927f4da78c521b1d21ab48963b31d0e2ee4b252d718a8ea1e5a474484bbcb6c225cbfb7ae49d176aa94b452aebb97f299d8bb92c5c94b3b0f2d72ca8687663a1e920c463974a2a53652250d8f94c8d886a123e94b772587d334a50fa52b669e1bc529524a90dae8327a3342961e4bcec9090f49348a5274995cc74961acc3c4695a4c87952a0c4a61221c695163a86879555298aa5db22946b97252cf437a1e872e63786cca50d51506cd428b91b268a944194e3a51aad27441a1e99182348ad6ca5e3e73))
(br 137
(k 8 14 0x7663a2218b4b9dd9c2a4ada5ab71f2968b929a29559ea5652c979dd5c7495588ac2535555ca1aa2d3c47d7759e7627445cf65968329171556cf45a59415146be8a835cc2b5559da822ab29a2a5c55652a2d2eae1574bca49d2e545a7c24b1ab6434c3b1e1fa58435b2654b9a298f4bb38aa95ad7a5c556c261c8318a609b297a2a1b1714da2cac55652556c2a28a0dc5292661a63d2eae28b7315a971da86d2d5b8fcb4282d92169f15037e1caba22a6a5d4b6384445291f0e4ba965fe644b936528bf56df5723a4a597f7515596955326629920ec265487262aaa3a995361a15a8712e5fcec5fd368b3f)
(k 8 13 0x4ac58662a285119d2d9e9493655b2b71f4ed57acc3c5691215a87959366f060c7d112692b43d2d455b234a5c8bb5e47d17ad9712644ccad17aba9e5153d14aadaaea7c843a8a28b8c5b093d8d98e790c5538c55293a4ca1e1e0ca569123b22e8da1a9b3784d22e5322e9b4bdcc86a96aba8a55c9fa56cd294e6103092ae9594d9fd1536043a0a7b1f086bbd2421a3f576b8792fccd35ca4a228114936652a6d150da791129b451aea7c6ec635c4b5ae25c88cf69f1b12b53e9b4528a35d4596c36e683)))))
(br 73
(br 67
(k 7 10 0x2d4e9364428e64ec24418998ec4c4355242839c3d3ad70e92663a2662627612bf26a43484a063a274892a652434389cc9d25243e12814cb3451d1d2d91d4b854c76461531d09eb6c261ec711d0cc8ec8d8e4648ec548ecb509408a994890c8ce6d1)
(br 77
(k 8 13 0x2266bccc99a3b4d11b0fce6278be9903f17ce627c5c9fa5e8d84acc4e9a99c65348ea66750fa6b9d250cec5ac5c96a6684a66e6534990c790a133b2764ccbd3f1ca1d54d2661b33cd96c3aa9a8ba526690a21a95224a13c96a832664a440aa3337484cc7e733e94251d339883c96c3a5214098e7329c21a2e8d84eb24d9999dc662769999f3e0e63f46d4722e8dd8c3dcccd610264ba45ab6435a24a1276998e640a3694a649f0f1454a4ca2142e9e502132792d61a4cd0f1d53abf)
(br 107
(k 7 9 0x86ccc999b34d266992431729a86919434a6d16e62521ce8b43c396c2a4998694d12154c5c994087924299aa65283266a18669cea654d33948852a68a4a498b343d9e495133399ad3b0f222274ea21aa92769a1e49d2a65223294ccd3323)
(br 132
(k 7 12 0x972fc63d3488a822fe76a694443c1228ca44ba3644d024ec5c4e9d463a64898852a49715e362258e242a9ba44ccc51f4089f4eb3413e6299a97469124a8c71e4975086d2527923694a153243c87d3c9f4e9f44ca2e0f2a12329919aad2d8ad224629216697c4c8a120a32449ad2e13ca7aa65ccee53eec6b15a44d0e1e73)
(k 8 14 0x14ec53444b9a2b52543c9d24aa644ea36638d14c54319b25e664351ba1e2c4663663d8c96535174a42a48594902ad08cc6cda99099369523948d40a5c6ca669d2f90d2744cecaabca48ed3494a1a4650d2090d348fa990ea9491da69334c88c3a8a9276524669a2366d4cc8d96d325fa791710275364224ad948ea8bb242da46d10d18aa1a1923d1a63a25d0f48e32993985163a8cdcc94a3290c3c515298ea32bf1218e9212fc7d47d318ca5e76cd14d9f93f27e2bd589948490cfef64fd15b18ad13a56afc94a0c4b6528b93297999172644495a2428ea24d625a90b24be971213aa52a69154cc8ce61328b8ea4f8c52d4998ea5c258f63aa3abf176830999fc8cfb13)))))
(br 93
(br 137
(k 7 13 0x11aa12549d2aea79ecaba7ecd8529424eebcf614c3b66d3e4a4c9345366f26617e9a534f64cc4f9d4b3cec849a34d37dcc5c4ea8ba9a2b4a55c54d45c5c4eaa6a2e81a987d254a52a49b8688d0863db5f172e6629834da2896e1daf35c691f4a92b440952a52a695a669b94a0c36a663389fdd5333b8a6a2f0d16755e9b45079509525295b29419171dd3e53c435453e87c5165b5315cf74b)
(k 8 13 0x26c94a244491b3d11221a6f4d9e452936952124251d3a884cbc87d3e9a1bd0f13a53c24908dea54767661d7343c26cfa43d0244ba44485d46cf6a65cc97a7a4f9bec67307994894d2c94cbdae4b4a5129a5a5eabb5e8a4248689aa5ad7a2a3b4d14f47636869d6e61294d912e914a0fc5f22e774d909449e446d0da690d3aa2e95a984a8e75329b4527a3c8652052b1bb1a0c284e65392917d062547d8e8a589c495024ea5243ce73b19274c7487929a5cc53623ad90a23aa7694ba494aa54b3310f3983790f39c251d4f9292248d2549491a4492b0912b1d1b2168ea8b8a994a950743))
(br 77
(br 153
(k 8 16 0x227191925ccc44ba97291194366aa08c71dc9f1a24f9037105f418de4ba97833a886acebf2b30f18e40a5d4b9492948498c345ce422e6b25fc769a435134c49897d3f4cb642663225ea245e429484c90d37dcc94a0ca695994a5c6093b4b6c84ca2e731bc8313a2761b731ca4ed2cef5721a409da3b4892762e274a5262c921a98ae4ea3944c5731da68a5cc5132625f4fd324747d35c3ec4d0d94cb4ac94b2964364dae4a68a535291d276a66634914935c94ba53154c1fa58d7555313a61e1ad314b86092e81262b90f26092f292529d299733366f2b29e9d30f262973984faae1f1bc6495a8ea5cbf89cec3ca5e90a8a4852b51490d3d72496764866218f4b25e26a1)
(br 137
(k 7 14 0x145254aba4a97a637513e569b452e524094555ce68325298a643e8d9aaa628689f3691721a76a2f534ac3ea1b570e6b1cbd0631d532e529435320fab1d4d578ecb45569eabb263649f2b46d1296495a366aa83a595b4ed2b12b4192f4f39c84d59631de5e2c6d92869e20c97abc549daaa9595a2b4da19256d2cbf4c89da5cbf8e896a63531cca9931718c12fe8b6352d073f)
(br 65
(k 7 11 0x35c39d142265b0d12d6ba8a4f69e2b4c95565f1b066c3484ca46cd16964bca2cfce645c84a8b2f4fe378312e364732068a4c498d3c88cbe376314b19652334870ea53912492623e9963625d022631b4553f1126ccb61a1ae790ee21b1b4adb2cd39d4c3ea8a8e840b0662e3)
(k 8 14 0x11b25e1e4b5ac94755f26a9ab62d4a7a847d436e655c96d1d174bf365b0ce304f23056a4e9bc27aa4d9ca129e929f5559d949495552847d849091b57525349a284cb244c9d49f98d2c3e9425c94945d29648c93a95a3263a971156c9154d5254b6ea06528ca42d9d517368435b27931c869da44a5cb58e8972fc6c96d930de4b97f6322f4ba494c5349913eae2128ed5d5b8ba361094959a909f4a13a67613b90a7b1ba78d7485450f252c241e5556b8cf1b9793f1319da9e9fc842b4b637cbcaaa633d7192f45c4d53b668cd22f572af3bac9312633b46d4f9ec3c19a2d9d86d474ea8ba5c9da7e9ea5e669bec64a53b4d5314fc3e9ae25e6286b3484a8a4a52587a7ee90c93a6aa6b89798cf6a673))))
(br 61
(k 7 13 0x549124690aa710e3ca849d13b565ca95a5c3ca7ca7a7a5f8b997e4bceca3d3cd253cbf254fa25c9f4f479398a7cac4197f4743c244f89727e424868a27e2a55ca2d3c43e189fc9891cac9d25c9f39c4c395b754d4f29f2b5c93e53c74638874ecd58ac475b27396850c24e5a291d39636a5)
(k 8 17 0x1524c93ab904b8487589a3a7d12a4482cc5c2ca348b9e4895c8aba56265ca3ac24aba563ac4c4ac74fa970975c86f48c31676973ea7c3a8752df2b256b6a834784a261cab92663a871130e562a93095091b0f242c25321e4a2a154a4e97316d2327ab98b691a6491a949d3b88716d7348d4e1e44869f234f91d424ab85693ea0a9aa2d5ca2d3e121d4999fa2b132268e836a6909476524251d3a8c18bc84568c73163a898e5ac8b92b4a190a1c234b73d4b9cc539322550a1ac95548bf4b8c53c888a2aa12649f29e9fa5c9fa9e1328522e4ca5e269e8f309398a125495c85151333f095428f24a4994b8a14b5530912b1d3e8a90c595a5c508f253d1f4b953134750e31442b454a83)))))))
(br 100
(br 93
(br 157
(k 8 13 0x1528f266a1a9c5d507a597eaf853a9a669b0ce3b8951f6aa19c77748a3cce62274a54588f8ef451cc3baeeb3d4c8ca3aa3ccc968b68fd0d4e631135094552952284a94789f9cd470ba6bd0f39913171dd366f0ce16c4798f0f538a5d5c276e6a599d07898912e51d23aa5998bbaae7707984a3a4b54aa7a99ec1cc7b278de4251d44d1e0b69b0deaf84dd06e76751cce2263797eb9c845fc3c37a1ec713687d5cee0cc4eafe0e43e2e9311e9497220f1333e83a86a9a67674bebe51ee626d570ba3cb371751cde4cd1760e1e22f1354e969f)
(br 139
(k 7 13 0x24c284284dea5a7cfa285724852227c37a2c86a4d4b13037a9a8652e27770afd16265f8a54a95550d419789fa5d8c87945484912e50950841974792554a4b5574bc792553a730a5c4c4be8b632963aa1e50ccc436635396890c4c90d1494a8290c76ae4c6929b)
(br 148
(k 7 11 0x9d13a53c245095741d3e1dcc729e12234a72269f8e9f42153a4453e44d42b910762cbe076c59075350eee1e5212873d1072f399532af43a78abc852d4cd2f2af4589a943792f4993d29c749dea62af1d4c6662966399c4ceae7741e269b)
(k 8 14 0x13e7d242910833ba0e9b25ab92264d9733127e97945556622749f96c24bb94e4cd364f896ae6b2a78429b2a525ab9a29114b61229c9d27c889364e93eb911f5388fa45092e53a4fcc6e2630e61cc8b528734083bc4c730ee9b3791310c73259332ce83c4c734f94f13b131ccf610f4dc74a3c243ba0f134991326284a269111b44dd2508b293ea7a4d1314f3398a6c5086fa1ae4173214bc955093e13c951e53a731f92d143638958daa71d14a28ea527ca78ed144e896ccd534d8954854952cc45465a88ae4c75f2424869e1223e9732124b330fb2d26696a7496a42a511e338ee1dd2637a6e2650d3d5044e98e6718e772e2afd1c41a3e5089b96a9e124450d29c96a74a12669b25a4cd3a104834cd3650dc44b53a4854a3652d4d8953b51150d7e6275))))
(br 77
(br 79
(k 7 13 0x4a486a52a711948696419318789da2f453294538c8e944991c6a89b33b45d0213b26517329ac8e9e51e25a98d2d2f4cc5145c9986853d2d0f54c8324c45d073592713296418de87cce52a91024ce522a6734a494902768d6aa0bb0950921475297491ead27688a5a1e47f3b92d284778ba0eb9)
(br 83
(k 8 16 0x908d240904834cca5e0c41a667526295a64c1932484d2484ef4914f4fd7e1352e87921424d241c3f23b77267472d8ad3bcec408fa1e49722cba4c47d35ce6448d72a63bcc4b986cb49ea42485095f899609215cc441dd2e8787d25b317189138c53a98774448d9319fa5697cb50621b2d1dc299072f9992c7190639931998992763a9321f2763aa5ca3c3c838182f19c318fc511d44b8e633cecd21cc9491a4a972971fc9d262c18886727481a66a93b9ecb29124861a198730f2672d93b4cd47878cd10232a1a4c90d29a457e5684ad954f4355293)
(k 8 15 0x2640ea6b2848f2e94b4beca4bd134ce1a04f1de961a52e6b0d690a268f4c49fa66a3c34c6097999ac8f0e7310e699c34f6b927a5453d4a499849da4ed2957c993b49ea5e4aa271912a89c76ca3b46b1fc28a527b2e91d4c4994a61aa91422125d4788f31ab48884314d5340c3b8fe8321a435532990d8184ac35066f095b28949fc77a784accd2d4861a935493354c76881484ea630ba254e66f07fa79334bce69356b5c408d217483c34de2caa7a1b3344cf60d698a1a631ec51535318f69725b1741d72242e929e449f4498ea4ecc4889214c65a49c354abf)))
(br 73
(br 86
(k 6 10 0x121949cc84909898909031d4659a46497a5a9dc252a2a32174a7c5294f84afc4a4a590a5a233412328ec859a22c4b9174f27c4a9ce12a7)
(k 8 14 0x27c4ca327693b26529bd8993b519476ca2335f232994a6460fc994a61a14194b5d2e0e3131134883f1c5ae6b0ee1452941b344a5066891e794faa492a52144994ed170f3298e93b545214b6225152926292dec4ad954f849291ecaea5a9986afcaf8d73a9219d8510fc44ced290e691a1a35b091925484a1a7923284cbd321214bca235d231fd7c849d5290b6b992f3b9289ea5f2d1ae8ec844bce70924291889454244ee8a4ee3648e1b21063908733ca5c4ee8a0fc7529f3b8da1a94a2d8a4b50919a4fd0f5251148a124b13147522595732e623668994a6134f0e966925bd892c26ca27ee34a466acf1ba787b44ced7e1ae848d4488356b8fc4846b3b4a4336be19a6bd7c7e9d83cb36532526552a7))
(br 69
(br 79
(k 7 12 0x1094852d286a7aae572c6a78d79dd1c16cc61ac9d2267650d2d444a194a5c50c5c2e9d21e572a50c69486340c739d881a229698d290c6818e73b62a9c949314ed0953b049e8f22434340dae48479a784340e76252a14ec2d9291e6432d89aa4769254f51924240c759a4853d2e9037484bc0c44a14f24b626ad)
(k 8 13 0x1dc8544c9e99a1be269d11348572a1041898853ca949294344c508ee73849138c88d545414ec2dcb51f1dc3c92a858eab44a4c22191223ca53a890a131340c73378b9294c62e4f6284a503a95c6fab86f15e8215c878763b9be56ad63a5c84885968899bd3a1dc7b0ee6f5483b9bc37ae55abf11147d2d3a94348e529d869078289a491c44419c62a64677af8e327f230d34327f6311184d3d3b1f86928434c4450d4f3a92c8192941b5c3486928877949ccae0fe17ddd471ae399479d8c4c7a8e2346311096173234fd11a7a763f1476ba764ed1a5b24631cb9b2a1a2228fddc9651d2b6b8b9314c144490d269e40d494452b398a1a076553c8921e739d9a4c60ea18c75a783b25d0f9dc0c9da567319a8f84eae4a53369e1434f39c8cf6a7))
(br 65
(k 7 12 0x14712c3b9ecad11b88a9296a944469e2947d2449639a9c25a90c4d524255a9f0ad0eaa53b87514a6ba6431852d3cd71cd32274ea57099a79ae7b538750a598a3a6ba652e35d0906b4bc2b8ee515495b5f2653f03)
(k 8 13 0x2954f1ac7b0a1a7ead0a1569bce6294a0ab4c62a4f612b5c8395052b5298c2a4a59d9ed7e9707b54849612899cd5a8f2922587f25c98973115269e0751a8b298a5c8f27e779d93b0fac7d3c9e92a0f14541e7625d23a7a7f772223bd7c448819088f9e8919792c4f68697a7e26572425825695ce64bc4bcb64be364b256284b92965e7324260952a4a2250d3c03d7728a8dd7d2e12f1bb9890dec1a8d31b5fcecf6a714f0f33b5c890ced135684bc4c8b894d5d2f3b096898aba8e83d2c979daa4d610fab9494ec4ecb4a18ba0e244f2b921e91a9c164a123e1206b43102429648f8eab4e60e689921a78979dae49daa4f69f))))))
(br 79
(k 7 13 0x1a49d898e6a1cb458c7331933a68ea4d52d4383590348cf251d8c918f2730ad4666a98a5a87458874db641332d8892d98889a3aa990897a5aa326296a2c1d5464a90ea5116a708796a425c91ea984b143187353cea4c509a68399e4958b92d11f0962aec4c439c24a5c4d764b54525696c2443a569ecc4aba225165b1345897c55114b488a5b1311f0914e4392d8bcc536c1)
(br 73
(k 8 13 0x914249da624763244522b50d727f1d8c945294958494543489504a743c9113b21d0b1d90aa42d44890f4749190aa58e444445225089547553210b1c6c65188ba10a913991b5169f095391d2130f2129151b141d275aa84dad4a58e84ca961e13b0956afc1dd3615539d148f46d5a5353b5947354d4546d4a2d48da94484d240ab45fa75d24247d26ca511e1b4794093ad73154253c9b2128ca4226c7f5f121465ae89a134d14faba82849575053652ced175493f16c8343c630836b89e20d0f3b86b8fc5137d7c8386f43cee750d7378b687cec90c5d22bb)
(br 76
(k 7 13 0x8f0e63da1c445194c52e424fe1fcd62a4f6bf17e5c982398bf3da9c8190335d2e304c553a0c0e6654543ca948cab58e0ea58d138aae57e8b0b58893b4763284a62262874bd7213598a9d824c481a6689ae499a0641a050d5fa6c4b50254a12899364c5095291d25a7543d722228cc7495a1e488eb0911d4ac755c89d53cc58e050d265697a5a98c258aa3)
(br 70
(k 8 14 0x48c748b26c308e24493b21d2309212a7146a910e29c974595523d0d29d36b91462070928c84a0d4ec50d63d9061f5464251328288ae51643c752949d4dafc4588322ca92757e4db04508a13d8d389d7751c9609250a1e8323c8b25e9992c4589b1ccde258febe23c479364b1bca9a667b0474791621e8f22c963d9444594e3d8fe762769e94997c24a291f214662e504b9244c11b25ca12a13a873242a509d88a4484a3288ae4849364eb04c6bb)
(k 8 15 0x13b28a9dc94485464dc75111463088b4888b4488953c2428e4284aa422cf226c8b439114c40c75f15a878e92d3ab65461e54e50daeb910e4251635d2e0c643c2483538914b50329290a5b110f64b50e7751b144586ca0c89a2c879fc4593a2da6889a2e761fc39a268b1b2833a88b2967f8b84591ca1a26999474b26651c3c96214c5236a28b54090f41d1739b6425a7945ae414c851c4a34ee229131888b5cd91452750d898f28b0ca4ea1a3ba2e33a6c654ea5cd57a6a2e7f1573ba8cde36413a5ea698c256664cc5a43cc73b2964cca3879067526290c5cf6bb28a4e898cb572485522049d08154541b293ba7aa48889b818eeb91464da2612bf)))))))))))),
    (br 115
(br 77
(br 133
(br 149
(br 95
(k 8 13 0x9ea9b5929b6d12d50d3dacae4a8a5aa69215a4b5366829ec743663a2c359475655c94b45145576ca4b682ac941516e24369b3123a8a9d2528b92d4a513b5e464e9adcecaca769893161c98ec4d58b553d0498a8b5db391d59e86504c695dc1c64a0a630d456c645511adcfc8aa32b68a9294b5ac83f90f595c84890e3fae440aa4b510e33a963a10264df559296775f29aa1a829a88aa74ab242d59d890e24d92063a15248aac559525a94b0d989553a4a0a6b0d075294b53661a9aaab315c9692349aae68b4f)
(k 8 15 0x1325495a1d53b53496264a52a4b53d9592051143d9c2e6b22a2b92a4ad2963a476775f11a439325296a485524655b5727aabae657c99cb8671fefe15a2597c4c9fc234995c94a5a9eecf4715a2a4b586858b242056252b168a2b4a96390f364b510f6696a731fca921a550abb34e64895351286ac935495b24896a54a427908786cfcaca1e9fa8f2d5ca7c132752b4911592963a9dd7cb18cd5153ba893b5730ecbafe5452db3d1d8e0fa4887d2053e57d5751cfe43b35621fc8731c43b44d55a86d2a49125c408554b4ea589635453f6ca7c58c553952d6691d1635928f31689fc9f9ca968a91fda26aa1d72ab141a1a1a569622e62223a88ae6629081e6b243a7a90ae44394ab52c5a2263711d44868b3b265922c51152486a8b3114d86c858aa7))
(br 167
(k 8 13 0x2e4b511ea2afcc5102a39923567b3b296394c9a094143e8a3a45cc64abd045c4ab5ca8a3263b511725157f09a188e8c52fefa8113e72d642c4b95f856dfd4e2e53ec913e8ea967725172a28e90b9648c94fc96762e4d12fc3aa76c9a08ab54d453567b210a1aac5f9ab3b28a335458698a47ae63250c72aa2b91b272cee4a1533558b3b062c64f2a8ae6420bf5c9d42fdb28716a5faad3b8ecd4408ab5144cc356a0fa43aad452056228eb12d5a20871dedea19d4b10b1294b7ab3114fb644c962d15c8b11d45ccec5ca65925344567e11eb129517bb2c645e7c82a774b2c6434b93c94552e7e56516a7628458ceb124c8ad8c5c8ab2e54e265b2628ab23d271d28a2661a5cb24559725c6969dd557f31)
(br 95
(k 8 13 0x4c545165536635b1254852226296dc49964945504a8cc52d1455acf63b43131649222eea08d9316e2a6cc452cf63b4b0ba98aa4c9496c646397331648516e23a509aac948aa3282a1331485221223adf42e66292b2498a963b3b11d564a2aef254f484a8a8ecb6864849127b1da5919145485d2a0c94192beab37192a445064b5519252c76775f276a58b54ed4b2589897489649551731d3a89d5155b54d062b28ea8b25464559725896b3148c5ca495314a5ac6cb905b19d22ab9891d5567a21b2d1458ecf42e63a28d456491b58d0646d1148cc6ce0d92d63b314b48ecd6860c940a8a5ccc52d26258e329ecd6b73f)
(br 173
(k 8 12 0x5690d5c96b2523284cb42e6333522a2e6ca23a1a5acc423d625a847ac4b98c8acae622324b98b884a634b14da2a1298d0cabcee4a27e8bcc48bd144f62a2c4a98ca4b3b1458cae66a2e4c7172c9222c596a7ca1965224b59d909213450a1b26325064b3b96892cee6a4ec9dc3c8698e47d1c64a773f98a8c4457246d624456a2772517286cc5a22627526498a4b3b6495951492cec489063256752e7e5168e87cc58aa7)
(br 83
(k 7 13 0x21a93444a598d2c43663470b5516633f28e52cec0d73d49452cc5724c562434a9a3686cc56ad124a297712666217555ce9a2c648ea925895b25173319db2422d3d4b68e475254f52da58b8a0b319f8a2c6531192aca8f2129676c511a9a9195696a28b19588ac94aa0ae4b52c5a228a84a63712648dafaa29d2988b12b55792ced9212251563191695752d2d545b38d6a5cc48d93b474f296c858b43)
(k 8 14 0x122670ba7f21c66ac4418e654922204a914b23931b3b44fe4b86b2c51e1d4ad20d0eb90689531d394fe474ad43843c750d47ad4a88612e6622a4b99e9574c48e95b3d84941244ab12164922b919a9eab632262615a48d0ea48ae61ac71b34ef7631c638c94d43c922271fd726b52efe28a40ac4b528eac8419d66a27f356cae458b245693d5c96ac72392d21a74874aff3111cca484d932443b1e8248490c76ae432622135710f5f92a5b9324296ebf2e2b4b51196cae4c547a7c31cc95695f4ec752945663a6a94a9aa1c995c898c656214a4cc756aa3))))))
(br 83
(br 98
(k 8 14 0x43481306a98fc8523a7b26e9791dc591d4bd479590d204a63d89121a88d1d2f102469264fc77066324221aafa79194868a4dd1b22252c36622a412ac94451a529271b243458ed3490a321733551d2fa789ecd490d1d2f27aa3a6a97dc46496274d36622e63a752628ca2a4351b12242ae43f87542923318888dcc5110c998c565e2e441a049793195c344bd2b3d891319271b8ea644dcafa790d4de62485198ec14a2a5a4b53d588c9a68b113b2b4c52dac891324b12b29fa7e6a13246afd2f192a3902b11022453b591021da7e516b3358a858c645652f48a620c64fa056315928991d49f43e0a3648da054525e9eae63a4747b1d482a2ab131a92ab28d159a893745a5a9f296433b)
(br 158
(k 7 11 0x1310ab5163ab514a9a96a0e6992355e28a9d9ad4323290cc562cd11da386b4c622232909d4b12366a23b474455528252ab24768f43286ad9474448f3111da3a226b6894713f111569dcd5b2b90a57291124ca54d4ea25ee94c506bf)
(br 138
(k 7 14 0x1352bc24d3b359213e879465514d662b110251428e769aa5f3746e624c682119526ce74cec4b4ea43896cde7731588a3515213948b57b245051d4bd9249956578a29ac8c8732af365465a49cc562d126ab525697a3a82882a3a812424ea8a4866ec9566764751b4dd2b2572f145485921ac58cc502acceea250421d92acceef606b3a53164ab33b2b69dd06320ba88cc49dba66abf)
(k 8 15 0x28e771947447592ad2120d63ea87199d89998897a4b0924b3b4c522959450f440a463a4753546c9acfd2b41afc47502528318ee4fd451988863102ab21e5693e874ee6ab90a58ead44d6222e49acc48d902147433a5319acee322b2a2a766b23282d0ce924331a8ac4153214b6124dca5242afa28992374d8e82655f0d2066246d454251d26f219d91b1058ca3aad0daa2a42af119485568dac59a4756a222c198c989ca409d484a648ea433b08d318b123490a5ab8b069f3a885514e54c89118ce523290a226d5591d48676cd0c62c55647676d95c97b53d434e4a1c852d27625b3b56cd68692da1c644e63288a42486aa46521a183aae4c92d61b3723a9092d35911486aa16b592a52d868632ad3ba1cac2d61a408b92c4b555cc5a347))))
(br 88
(br 138
(br 152
(k 7 12 0xbad6d374aca4b34a4a72d127295afc4ed179ba8ac909bb25598b96f56d479da0a524954cb142acda53eea4ad4fa482aeead95649dab6a7a574966848ba55928a8dd258a1b2914ad7e277375151b64cd456e76ac93746c8f2ae6a23caba3891a0c641936f56e763265e4ed2ba39493266a2aeb351)
(k 8 15 0x489b264cdd074f49aa83194ac4fd2bad89d498ada3c97a3d3c8b91e5592b325194ed64b1a8e274919c9195694f64a1e51e574509d514d6465213e9424851e28b370ee43cfd2f5194f0813e94247cdd2b4f895c4521256d925a95a64a0a6b1955b349c849d3d371d3539a862933395665e1328f13ea12ce831319254d45ac882afa810bfa29aa545579bb24a29ab592ba24337a88d5aceacd659c90ab31326a19cbf27d93370bfb397d3253527e6e1d2599867723c9fa78bc4face27e6e56535a790ede12251b5553514a8a83372a2a0df43163254e929caa33511e24b194e4e94e9ab59ad89d46c5599c9718a408a3458c5599a28f1926696a9fa3cec629a26689f5a8c946449d3d1348835ab6a3ced4653d1309fb7a8f3b9089126b2b19a9f09145b268aaf))
(br 140
(k 8 13 0x50c9d8878328a989fc932864ec43c19433f92549de48897158e82334878feb99adbc2639b292c324e6a33583292c324e822049b902c90cd47973359dd6c2a68a1e4a99c86d1e65a27654d144fa1e95b344d4f254ce49da229acb6b6c518a2e91b35592ac9212b29faaf832575ba29599684fa4c818294f33559888c33349ba4295d150515ba7a8aacc949ca435da0d443a8c3174934d55a152c511e9ba8a1d556cd4f89d2e54587cf495992688c9a288f2bc26a8f489529f13ec92ae95b46763144867655cd44e92e3fa545586725c7faf98a4cd15864b49dcd49daa287d15724b44fa9e90a77050fa478ca8298b4516d506f262cd59a4dc812764c95e8f2764cae46899a61aae6347)
(k 8 14 0x1314e53d5448798a9e935a8ba4988b92659a46d6a21f535b65a29b13565319c931334b54e4b6a6b2dad8afc954d12653ede57d4dadcd5b2364acb352d2563ace50f12d58d0f4ad9a6ca7e7a4b52f0af6497e62c4c276264b6dacd10f4b6de4ad2dad9274f1569c93a92a5e43e5b59a884bd2bb6b3497d6497a574f156a6cc68f110732245466e5f98b398d90f3148da2287d4487cf5479789f4e421f5149ab74f4ee4a56caba1e92d453d2234798c1453e7a27ca7ada3fcad0fa8855a574fa384fa1f51276334d198d1e0b21)))
(br 138
(br 73
(k 7 12 0x1322668a18c9f3452254d8b90abc989326a8a13666a3463ab513a5086aa84951435d43c8d3a82512272d750f4c95b8bacc4151d849d28c95e355664fab48d91b9f9661433d495314fe9e4947f2fcb31224d55acd122af17ea9a37319ba0eab)
(br 163
(k 7 13 0x3373753ca7cec3a9329dd6c263371fc9727d924dd4f2772b639192747f61ab4469212249d64888a449dc8464d158aaf11d568aac25454ed3125e4e6774f2768ea632b6389aa233725ed5a774f2232b61aac2858e2ada230db2344c34e888a658ab31564f8bb9b2909d49f2ae6a3463a57cc54c9aab5)
(br 63
(k 6 9 0x13b2f61a8c61937263414bd1d648e93266aad11d8892dac8a19aad48d8999789920439c45359b9312644cc746ccd656ab)
(br 173
(k 7 15 0x2a34125a988c736440aaea294687a755a04b358fc4e9bd7e28d455784b53aad25a98afc51a8aafa0a2ec917e5996a5b4c55455f1106adc5419da723149d968c93666295d644894228ca12bd92444c92858a146c94453a2ccad2d5b335)
(k 8 14 0x7292b8ec4427d6656a045692157b2495d64979174bd359b89acdd2f45ef64bc6aa6b37558d509d569315f8732755ec91926ad645098a4e9b3359d84d556bf8d89a9d4892749a9124eaac64a6a448c96293b3b46c876f132628d5379413551d1415fa2e6adf50218e91334526571d8884b4bf9ba7e97a8c63946505b228d3aad146a2a42af648b3aaf3b4fc8ecaeb21254f6bebf2baafc1caa939acd9c5651daf91db3cac959315cd2b5fcbc324e54e6824d45f89d56b26a215e56b26ab370c511262e35226c9355a93b51cff5659c958c5326cf2f236c5a5644eee26311326e73717b9788ee9d2f95d5f2e192accfcc1cbc2b51d97dec9ba7e97aac9aab2b39350d92ca9d5688b27d5ec99b9571312bd93670af64cdd7f3b17e26abf55c6ede6b)))))
(br 98
(br 163
(k 8 13 0x87c452147490a6ea7a56728da25c7f40ae445a942629ec65324451d2657226e95c8495c454a2656ac72321aa82cee42414a891696c863a4649da56a5a7b1d0cea8a5b215c84b642a9256969fc8b5284ae63114756a9f111368ea465110da4aba51a10d488b9234f21d50b2139490aa41d6428b6485cc851d1379892b90c353e23aa2c853149abc3663a5653d416322b73f4ad2f2625ccde220fc751263585a4ed2b1f8ea3507663a6e1b26aace1c2e4eb3941642b3)
(br 173
(k 7 11 0x26e98c645c54d868ab913566e2c8a4464cc633351924c491ac89ca45319a9193a64b3b14a5c93f1fca8a729129432a1a47ad53e5f88bd6495a7f4f1d29eae44e5731317331598b5262359269157c44a8a3674a221229cacca98c9514e66305)
(br 158
(k 6 10 0x16d4765711564888a2c7642a5087c4696566762948ccd55923650c445f6f1113544ecd5724c9426b22252d1b9888ea6aa9909429326ea18999597e12b3bae58641d432433723a9acad3e7f)
(br 168
(k 8 15 0x15ea5a932b4fd2d4e495a7e8da971d1219bc148e8ea64cbc8ca433b25a30d3f4b62252e6a9791d466764bc3264287d2d1b2333b21dbc214793b8accd58e4d4c71cd3e4d4d93a51122299598995f83a8f26322cd5122a2a429f579ac0cf2b4e475354a98f699638811dc26b2b3bae58644535294a94f9fc2231397a7e4152fa1890a63054bd359b92541482cdd3f24b2fc593524292a6b3723a92cbef621b1d324bb91a87c443d9232113ae9a58a92be3693)
(k 8 13 0xc92665f97040c749f32487831864f9fc4c6224465e1947b9a93f46e3a930c64bd713a937afa9a47676277351671d3588ccd49aa5e9fa371d4991d29b354bcff6f14923b39135b78fe4d5271948874993490431fc935488edbc935986b1fd595cc650220b3946d4b272b6cacaa92da5a9ab692f4b5398e939ac9ac9aa5a9793721f4b46c8635dbc2754a27d6a25a9f5c9fc448b3488b34ca4e2227c95e5c466768d9374ed1b2191b35dbc2fd25465059b93750f168d94d266567f27e9b882d0f168da4e6365)))))
(br 78
(k 8 12 0x9d952c920b472b482a8b3915661972898819dcd49b90f14b3982874d5539a08c9296762deadd3c82d653b9ac94a394d88a0a929459c9479d905465119ac6c9aa1246d0f8289cc4c9acde223250f2b64b2f26a3a64a1ac7f192564d63fd455b51e224453551e332b0a8a82a584863ce42e4a19c9d466a26142c344ccdaccac0da8d295d250a0c53d8666c3e2228497aa4bf11150b0e0a1d50510687a34d54d6333d)
(br 163
(k 7 14 0x4851947446490c752fa191912b319b88ea62a7a775146e56ab14546c51b1e3aad25628c798e92128c7968acc8e9a2b5236436565055f5453590a322d5211e4a38eb0c48519a09199a93910246b34c1a767928e3a25698ba44f91acd0c63aabe7928e22b907f5191d465524655ac9)
(br 73
(k 7 12 0x4645094b252a3210b34893e9ea7e9ca631122282a728c93992a6220c9f3253990d0489a62648ab2cca948911486728795b2f12546e0a44cc34c61a41642294b588a33350991dd665489f2d4a98690221f4b17f4347892a6b434fcbdcbd4ba28a92b6362a3575dc84d7c3390f3f46c4d56d24686a7cbd571d)
(br 63
(k 7 10 0x21c43aa48eab4439725aafc4e6269ba561d572254775ab0c8e95aa9a862b66e1550915a7997a8c12d53a19219b8474a23aae6569f25e23aa52053523b2fa1854902914e4ad2429f9b86746c4754140a2243511cb911567075109f88cf656ab)
(br 173
(k 6 10 0x4dd391732b233312729bc148ca4a98911466574125650e4b3b20a07e46cae1a24471204cd8f661a7771193315063210eb9272b554e2335)
(k 8 16 0x25f0926e97d442ce5e9f92f25f5f5366f9b26e4765eab16d24541318913a5411d55f534ee3dd2c92846903353263220489a94a2b24a1cd63b3b156619931b2128287d8e8464a23e9d44dd3f5c9375299e22085296566727eb21d49f4090d5e5516490caa9229c8a8c745cdb65647511ac91b1948f3788ea56911d49f4089da5ebf2b59223a811bc8ed6456b24a1a6f3526e9f88eafc7d50d022fc9f2b59237ab25666b6517e3793fac9059acf49a99222264a6bb128935c2892a6ab92aeb2204c9a18ac902b9264c95fd47564148292c13f3d4dcf284a3633499a8c448e92bb2895a6e97d65432fea2813249b911b29059e93725757a8cd72e11950d13344cd2663a8112f8e9bc5f91d56b244dd7255c442fec31ee968d8a1c755621e64c651d9dcd6de6b)))))))))))
(br 65
(br 149
(br 87
(k 7 12 0x86a8a4457228450b5450d1490942b91d88ca54912849788d90ae556cf32e67a6611250ae4ad92157447a3c349fa8f451d89f27e0d89733398bd1d47b56c90adaa2d1e36c529e192cf56c8cd1e8a464c545522465151596689751e9f1199a745e90e2e68a1527b18e1a444a54e91129f23c596b21c5168e9798ca383721e5e7b8d8e6a7)
(br 137
(k 7 11 0x13ab91355c98aa52b44c8cf2750ec70a56c84b9ad5b2229accd8a222408de991728d2953a046c35194eae4469f4409724453a9167acca7abe294993f941adafc57d4f6783dd5c99d3cafa9f1d29f3562899ae4a55044357254cd53a9f)
(br 82
(k 7 13 0x21d4f4c496e2c5caacd546caf8ea448895593e3359e2ac5f9730b4e90b1fc8d539314e58b0d0a3c369e51ce99899aa2c844e99a2149d3369e3a68b251123a851d572f8e67f5593e2e456972ab6789f2cc90aadb22fcb327d8a28a55d3c858664f9567321d4f1d)
(br 102
(k 8 16 0x99a644851a40aa443932ad13211a9d43b1c1d486a648d28a8683e9e0ae9939864cd486a8a8d9748ca6a46c450ea727aa890bab90d9fa5e4f55150423485d5d2f2fa7f8b398b9b185cc2ca743899aa2a3c64710fa8da7951464691d48aa3496565571b48722c3690e45943111824669a88a34454752f8e6992e8912a495172348bb111d28d1b2759a87321c752669d0b9859514fc9d99a8ed933d02ab21e4754daba7e0da45b3c7f56ca2a1ac598e5592ec64c481275451530d2caa8a678b15ac70ba88902aba78554fcc118e792a440a750e102750793ab640febe3a932c5274132c55c93ac111a3faac2e4aa3f8752469962a9ce69f)
(k 8 14 0x8ca4256afc4cacc6790d46d3243a9c88932ab0a29030b4cd7e2fd5a33d6642c39a9f3325467cbd21558869574f1cd4e264859b2a922a67aac90a7c435452ae9e39a9cfa12254aac9f454cf1195592254a9d0f1d1564f89f9884fefe3ba7cbf2aeb233caba2885aac4c93a63966678278feab84f9fc2ccf55e2cbe32428d7c53af474a64486164d5b2ab132235564853f1d09f5e9322aed955d145093e4c957313995117f0b56c42d7f190d93a52f1e6b3111ca564f29789fc2d7f1db18ab8bd9f89d57d3f5f93e184a9245570b13acf4386a90acf2f43d956ac86ad659e8713f2f66cd456951616ad9352631199afc2b30b48d111b341a891d4466614e3b31caba3c8488aca5958a444cf274c5a3cbe9eb9)))))
(br 85
(br 131
(k 6 9 0xa7abc60c74cd19a4ecf4112af15390a7ab9a38546429eae686cf0cda3a864853da790e39a9c26aa3d659aa2888dee9f33)
(br 167
(k 8 14 0x9aa7aa72b2a8a6a9c8abaa29cb666242d391b267cc4668a784cf64229cd933c2592629e633d484579723045d1b29366cd4a8ce6322fc49a6a40b043054e44ae45cb3caa97f556deb296550559a8b649c95f8e9cb3d92a5b430576c8d9499436791d18c9e8d9d5c646ca8b355386c8eab1aa61b31da18a1a454553cc4466873585cfc5c99a546624151d19b359285c94ad531d539e8a1b3451686b919a52c946694b3d11d4467ea88bf60cc616334af23a9ca86a6a233d19a5295e8ec96f641485d655353472c44b88c1b2a9a5945f9837d27e67d676649449c66eed3c77173313d49a6624a8d4d4a95985cb3e8617231cd48aa1a9ea354f2f)
(br 161
(k 8 15 0x1214754f3309aa4ca751f3630636d91b2a88b9306ca869130b084af4bf3fa66334b96792c3f9264c68e4746099a93276665449d0ce368bd3f9742e63292d950d226162e59e5f1b24b616bf93f539254c53319b3d172cf2583ec74b90fe5493aa527a67cbc495caaa89ec2d338ed5c6ca7a4752d85cfcbf8b0a697f1d98866a5f47538cd1848da33692e44659a5ccd52d8588ea0b31678b5ab2a3a6ab91ca5e90a54a9429d731946e7b630a517c9f5c88119c35a7d822d71d12c12e3b5919b3519a8ea043fa95b23353a31c8cae59e4d44851daba7f0b0ba9a90319539cc38952235ab15c9329eca476de2ae9fc76a22943399a4e952bf25a9899a8eb0440ab29a94ab90da3393a51ab616565352949319a549470b2744ea9e7a87098b0474b349d999192e59eaf)
(k 7 12 0x85d4ca2a631b2de8a96f24e7a4b4a9ddc988cf6302f90f8b21b6398d9e173f09d9ecbc2be7a92a622e4499b31d0e657cf4a2d248ec942f85f2bc734e632548b0c2ea331b3ccc17d7f23a5cd9e7e235352a65e4f5250e548aa254cc498a94b999acc59cbf9fa5e119496cf332329aa1631cfd1b17e97d8c6e02663b1942ecf3305cd9d738ca6b3f4bce61312345cc66cf3f4bd0ea7))))
(br 69
(k 7 14 0x22f5320f2317eb3a0f3f16f28cae0ae1588ea7056cf9f85195ccf32e4f48ea791a1f4f047abe0f472aea98bf29e7e1665712d4f58aa70c55399f3f43e9f8b13e5184789e9472343c1f4f0c591a7e735387d17a4ca44b393d4c69f3f45d7f0b047a9e46425072469fafc960fa565230924aa504642e7ea3b369e0aeb5d3c4f97f53898d523c89a8e91c355f5b0915684b17d13548c5578248c6af1cd4f1b)
(br 141
(k 8 13 0x3c96324c894887962a945ca744c6c62f84e912915150e4fc9d9e88ca462a2441c50e6d11a77255b2ad0962f93a4491d4c5136c89d3667a131529024b17d1362aa44555a4e95256c62cbe2657d474f4c5a1b1c13a44a442353b458a93151497c4c45d26a3d0d8aaf126a3aa651547ada0e2349918a3f24e8651d2f13d83a5e3f1ec9ea5e37b1898c2c85d4cbbd0cbbc1c8e94198923a293115345c5943bbcfc9ecbd0e4fd2f1222f68b1511abd92fb4a424168b3d08d2a6128ea8b475790b15ce6a7)
(br 61
(br 133
(k 5 11 0xb18a2ccd5b0cd28c795ca1aa2d3d631b860c8d0ea7)
(br 173
(k 7 12 0x446ceabacc6897a54972a315747ade9f07759a0e53ddca0a22af13ebb95e11eaf1709ed8caf5994f2318e23cc7b188f57d1c28ac5193159a935234c592a5aa394787939454af8d5c7c44afaef05998d93146394621d4e4765e474f)
(k 8 17 0xb928c47a7c2f8d5276ce2749347abd570a95185f57cbc918af04714a7709e57a3ebf13149496ee506264754557d9e660be3bc4c5498ab195f6797acc4b93e19f3357c1c15eb1cbc2748f57ccece15f474ce0ea71514f59e23d26b7853cd68e31c9f29e1e15f071352a4fa508af44d25598af306de63ddc2b85731d664f52517319126af47d7c6391955488a33996a92524b1d18b11be951a2e3e66305512a424ccf315665395cc797d3c5797723a98abc8eaaaabc5d2fb388113e6c99eb920a9d354599171ab67578ecafa2e5713e27c8e2e4ef6f0b95985f5793e05e8cd7d6f9e8ca8f13e27e2f5719e2b877b7cbe2604e91eaf99a5f6753843a9cb791e07319232a89c4a92366691abe0e4b53d2429aa5a24c5195f2e3653d4b6df1314f0f0c5b7b2e4c44753c8c9a947548b329cae63cbe9f6b)))
(br 133
(br 83
(k 8 14 0x2e545226662d7314ce7f6756c86913430160d8b9244c61d40b5195b48c328c2368913182c9e016678fc8f14c05ab64f1588d11a75242bd264424b921353989052f64a810cd4567e2f6a272c34a89ca286bf84d146e29488a1252a748f11d3c5f91146496a7498a5b0d1d28f11891a6ae9143a78639fafc6f6323a5299e2c6339f8c524a86e1448c98cfd8b5917a678ae4f9f69e174a53248488552af468a045cb3c2daae8799e4b45ca8b1d9f95ca799e9fa7e8673262ad8ad474adacf0f24a90aee67d3c3063a90d5e86244a31832151460ab70f55e462b54548d354b454ccd2a4da48946a2cc67e87)
(k 8 15 0x2e42949ebf86b2384fb1855d2e4750f45f66b185f970d77f3985354c730dc470609ce3a0f2b99083cae4c12b4bd92eec1e5724fa788eb04bd182434813c93a4726a988c1908bd3064b4f43a7c0fa48c24a2a948ea12875e8bd1d43a97f4f92e732ce4bddc2753f4f0ea4493a875c8475dc5c92f4f25a8756a8c5c85c9cc60a1d3e1cc870ea3990eb9518ad0f2b90c1849215ca7c425b23a89d1aa755ca8e9e8f087a9896d8d1e5243b54c5caa65f9992d25b7758d33af85d5948914a5cccd538b98d5a49892c4c74ea9ddc6c9354c522b4d8c2e63227ab98ea5b43145969452e6620ba44e2e6767096ab55543ac75b9f8a324251cd4a8d0498a9a92d14a2cf4316329aa7a514b998cfc476624666a28caa992a5908a5274ad92d0c4894a465115ccce9ebf))
(br 173
(k 8 13 0x11751d431664f935a189f8bc4c8c9159a93f88a8e5162eaf12d9fa2e87091334b92be66212b921caf8ba7ea385726a8f21eaba0f33122395728490e57c5c5fcfd47e592c2587d244c1122ad898a7438888ea9d4348f28ed557a4c5194e17f772595e4648d43c8c4f9431f8cf27d4345c8be6c2fccf27e662462e9326b538993f50cbf21eaba2f1320a55e2654e0ea197f772585ccfd230aa23cd46caa467a350e4d55326a92a5a9328a25911a9ccd0f09c8b99aa5b6b54c573f21f47172848876684b21f2e41c8f15c8e9e5b)
(k 8 14 0x2b4a317a23d26af12e57c5e2391747a7c54517639174fd5c5699e2b4b9519353155f2f1174bcafcb947bf919234be3148e93ed788f5f08e2fa2f5726a6285f46cbe264c49eb148d15e4b8deaba7ea3c66ceb315e19a5cc653d4e91d2e4c719a89a7c11f1751e328284fae63aaf6285e932b327ea307323c9643a7db24348ba8ea0c650567d0c8e90d4f45e87e49a8e1ccaf27a879fc647f236ce3342b93ec5c744646f7711a872328eabe86a7262afa2e918a79f84cc749d29caf628336cf1914e62cc66628c9924cc5274a79eafc5f84e9544713a715791d2bd4f07))))))))
(br 89
(br 84
(k 8 17 0x44d0f11a459262628f15647a14816cc7462c343667a52cc524cd9a89169689ec768e0f7514b48b8788b9c86ca148b95c843649d4283cc74853d8855591943c50cad1d4089d46ae45388e9ecda474539319ec668a1394ae3211e5d11e798e9ee661ec628869ec8b4994f1d14e1ee6629645c767b391162958a53cae42af159535358995e29e1a44caf82a4227299262cf14a4cb64a78e9f44ec9b96c7b22e262a22da763d9171314f2b8e893314a786820626cf314a71d289a4c2fe62b18c86794e49962226932c4cf512563dabca3a2e429114628e32414995066229f3b2772f899190f28994690b3e7a183474f54f09)
(br 70
(br 88
(k 6 11 0x1231549492ce455a6e4e8a8a4487a768b1908b25c8f55ac29bc445590247a8b21242a52424e448c653a47890a669ea2a7723e6e46521a2c4c2a2a2a4435a763288a42b9)
(br 83
(k 5 9 0xc51219d99eb91720f3212663a1424fc85592052384af45c899c75222435150d4ad1)
(k 8 15 0x1252262e4c690a91a889972c444ee7a1ce26578fa54522265caa2c6457a3a4de261d297294993c9ca4643cb1c8ccdd0d51523391227493b1d5722e43ca4666222b99e83dae457d445c9e4aca3ac122e8f212929c882a26918c8af344a19093d27b1925e20547289aa4953dacd4612cf1d24452244d322471914309678691e50921319264e917a9118689a12a13ac54899d218e86c45221134894309678246a272c4c485113449bba6964b1a27496c5288cd3e3a24626579ec8eaae662327545cab3a426b372ad8256a44a18aa4c9c84952faca27512275b51e2244cb98c892c2482c659e151ac95e6189f89c4505173190ea4fc267a1830526a48986579355cc645f95e5c891284af24ab9ac83b8de4f92f2b1224f9ca9c9ac489ca7b89c4666125acc44af1d28cc4c4bea28cc262a9d)))
(br 140
(br 56
(k 7 12 0x9108ea8d7a424b90baa3a6a88a45561d53ed915a4a915424849e5321a4991d522cf19e264fa84888c4d223443db3d5e12305123112049ea6586444995ca7435481b389122651d866bad891123a7a276b1235b45857a743ea642ba44f61f48ea629155a4c9d9169592b27cfa21e9d242ab4dc4ed15862744fa5d72b1)
(br 98
(k 8 15 0x5151d51c5163a8ba7e5168f670b98ed0c57e86abc4c24d23a7aee4e5476193d56572246262e4c32bd4528f592871335d6ca28a2d7d471512bcc18ea8f4f998a2d1e4615e61d3c9ac4d459b8a2d7d5751cabc4c8eaaea3d9c9ca474fb58ac97241662912bca7c4eb67b1135153f24731488918e94759c91d3c5169f13b594727e313374fec6a2ab212c259879711e62912bd13ada2c163254fe9e29ec613ac32bcb9aca621595e99e53d94b5aae9babf5b0c3a7aaf339a945565572a26197257d3d3f91967227512b24a97f338e93732eb3a6ec30b1c68e94dd7a15d3731eb34fa3cac959ca4dc8f4f8fa1f63a4dd45275862cf454dcaca6b1318e9bcc51d4895e4d55926b2113a4ccf448ac5733b)
(br 35
(k 8 13 0x132c3424af26a5ea442f43da052a518731ec8f22c95558b94fb6428d324a8a8a7e84a04479d45593f9d9cc771ca849ed22cf1321ce122049927c4cc252206948c4441622a393d91a648161868ced2b5783dc4488cd5729d21e9585168e8b2daaca8a9d61895a767328e8b0ea772b69d8158b6771ce5615d171308b4793b9b8731d48b5588ba2cc52228c47a7492a8a9aa4572b11321d50247475429232061233cb9488991d55ea7)
(br 42
(k 7 11 0x951054892aab1729f1224f8b9518bd2b49aa462a751725692a344ad2e522cf0ab4892a56a4c60a6a146918284fc4cc340a744d572579222463aa70975590f4e93b5666e27497a28959167313e7d89829b564b33c4de6a2068a6128a7726e4cccf1855647a8b3127635a5645c4d2213b51a3c45cf297274a295192a4572b1)
(br 85
(k 5 8 0xcf1cb332644887d5899e33cea122731ed3ac30a3cee9e4f66e51d3da1c2490a7ab9)
(k 8 14 0x57d3f45d472af131aa5ca2e9f8d5a3d9c6aa1a33e8a5cd0c12d225c8b9898a757863ab4e54e547618a386715f2e3b92ec328a9b8ae47a1a9128eb92dd6c2f4816c899354814e8a3b0cb95887328c8f6790f1d54e13ed91224ab3c48972b1147b38b9516869ba9cd61468aaf49f122cf131488915cac4961726193ed9095488915cac423d22cf1674df66a1a9cb73b19e87a8e565452bf132b28ea8f672b2476ee476bec7a8f4f99a462669d29e6e45d472be4ceaf131aa5c896ab8d5a3d9c9ca474fb58488fb1330cb919eaf1134897233d5e2b14761917898a3a64cf45d5f970c15797251d875fad8aca8f671aa496deb0d3d3709f5386ad3d6767ecc4f5474e99e6cd7e767b12a4fa2a2559e25c9b97291588c32e4af1333993e2b186409b2194f24a9d27b4e94f2b))))))
(br 154
(k 8 15 0x4e8a727672a4b04506265266290ac48aa1a8e895274a11ce2644c28d1f1d529252a313147546631d1430d23a98a271548b645454786ae44592a4892558889922b112e89922758a886902752bca526658a2a914989153ba44ea26475115284fc4d824751526e27526c113a2276934a929cc45221228f0934894b37515d2484b514b5ad5b4ee9e9e8ee8f11d92a4286a229112b4093e97275722268b25c26f318a8b988a429158b14436723c91512199a2a931059ca7582273114854212b398fb13295622570d4451d23a2c6267321a2b2a8c4e0a88a3a916c8c52c4930e7132bca522a49a45d2244970814b92247b6447b3cb104bc4e2286a757271)
(br 161
(k 7 12 0x414b589911e42aaeb228d02a3c7482a7468a4274a7a1571d6ca4ca0a720fb1d6c847c757241642cf242b10b98e9314849cb04a8a7ad945d2f23ab9a9eb0a7b05a5ab62c29ec144f5731d9d8a3c349098227cc7435456cc7656c5)
(br 98
(br 144
(k 6 10 0x11d44ca529ae90fac11594751388a44869aa27d2351ca5256818e93d0eb4f27b13889112a31dacae4565228889ccc60ab1)
(br 152
(k 7 14 0x4dd3f26f2328e82d6ca3962ac90da693351d3d8ea0b4b20a8a90523905d9cec43532528b98ecac26e91889614dd8258537515625bd5b257474f57389266aba8e55c41666a3d9d1353cf655d6b4584c99e5ec7505a5886ac29bc4505ad8bec750d13252b1d4595e5c869171cb4d88886b64b393b95ae63a13eb13060b6d182475b2099a5a569dc75724956351)
(k 8 12 0xa2c3489c544892b40c7492a1a297251595c98ea2cad3d8ed44226b18aa5a4145893d4fa57592b297a475192ba48aa5a928a527a95c75b34926e9ea565850d29653657372c24b6569eae6b224b6143482a9b3727a97962b9091494f645abe9e0999797e4acac9797f254f63a116bf1515566e56d51a59593a69b2b25ea695b928a8caca8d2c8b25b5bacd3c45aaa8e93f3d89c444750d4891da88bd295d22a248c757224b1d60844d3a52b6486a3a4dd0d89a64256c789882b0d139ba1a9125e4ad3d89ae622455054956339)))
(k 7 12 0x226284918489188909908910ea408e65591e855cb3c11388cacaca725cc959e35484a967a2b289c450599a742462a2459e1d2c32bc889d290a46669313288a3a445724451d399054448e9d49928a82a1abd48b6492a22909212b240a2313399215c94ab1)))))))
(br 69
(br 137
(k 8 15 0x4e87d22502102478391b3b9194d4e52a2358feadce4358ff0f47ac443cae4996f56d1e9a88f1dcfe1dd1aa518a4f4713166a1dd1aa12320ee7f2362a9eab456c12c951dc7d225227f0fa98a4d620fe8f26b3156882d6c9a9026293a485627f54afc6493d3693d27b2b908a1a292b0d649d4488a1b5b4888d11b6923a62d1495c844d6b619237b14892b93749a462a4148d9aa6d1ca64d1495c84446b623ea223e2a9158abc218b13f9534ed15276b121a58a2a931627f298578afa8ab6c513a4d51d95856dbd2b9bc546a93b3d3584558b3b2965f4b1275159ddbd5b073628c66b47a7cb5935ad96f2245fa76762049d19a5ea3ca088ca6a46dbc5723246a6b5b9dc556256ca2c7456ebf3526e23e77b70ad474fe4b6c8d90cd479aab11625fa767aa3)
(br 149
(br 59
(k 6 10 0xa51321cd2a1ce8a8d8b150935234868ca7f5295ac311d56952bf1623a91a4d5114c5225150d8e94aa7)
(k 8 14 0x474ab28e446b6c318aadabc678fe5f07f4f8cf5794c264959b8992568a1f53a315355088ca755a4b84eb345097a730fa50a1d3e0952259e4849158c64a2cd4368a1908a1a295928a8d9f4d548b155e6b0f65591a4dd0d2ac5fa787f4850e28b19495219d8c51b335399254850d2c6a7ab3110b13eab254cc52218254a1c6c952609f41cd3b6298256a463a21b3542c39a76c55291d4c436947908c548c34234da4888ad3d3b90cdc2c632314a8b26424850d48d155ea71b2b4a8a4fc6695f3757c4e95bab35848b148e95e98d44469319ac553d5391515759514316a28aa7acd4c461aca62a7a2aeab8ac74fe2a48dabe3fb0ca2cc4afad8a6d8d3b28a9dcfd5f242bea1aa2d3c102a98e9f45493f2434f57d9a870a2a1b31d386d27f1d27f3155a4616bf))
(br 95
(br 133
(k 7 10 0x27e5f0a6ad92cb3881adcecb9ab62b4ceb1d3c40956324d3090a7848ea29ca98e9f4828929752353e121d6aa52d3b5cc3a9274f8ea1c4ed459291915b258e890c64b3a9eada8b25848adcec5cea71721a29ace58eb73f28aa98ca8691e28a86c8ee65148fadd3e6291)
(k 8 18 0x4851d0d64994e3f94f15a53ceeca14f3bb7898a9c47a8eb71915b8c9393fd7c4e51d4c4aa3189d2b4e24dd3b4e51a46cabc8cff510a361a76988a314f732774f8ecd486a4229c7f8ea62a9119489194d672988a2c65114952128aaf24a90cc6a2b120e5150992a6215751549b7ab23397d566b62055953cec9d97d566b7410e24de7eaba9e11f57adc8e322ad5b23b1b2b7172ae55e33233f92511784a9e66cdc9ba4292d148e9562beb7392de339551aeb653ced1a12653d144fee68daac4c54f3b047ab49d28d865d5499894557d6e6b1511551521489ca2647346e721231ad1e24ce6919889092293075489ac445224568b5b5793a28a90abc10d64926752066291236a29031d5384c4fe53a4552c515e9894184875aa9097295b146af4267223c49aad4526b153149f956a2a9e3b3d))
(br 155
(k 8 16 0x14762c578ec2c59a518676195f5b15e5194c5597c9d8ad1beb64f946579ac224e515b8ca2a2662347111ada9739589474d47f5287f4d55a28e35a4431523152421ad22b1578891fd352325697a60b649aa625799ab1559192a50929418b3b399ad3e1655d15b8ca234719b3d119486761d53961b642c6323f93b9ac5415b61a771958a75468f2c62443fab6a5a549d9cd9211f5b52e722448aa55ca2449ec84488ab352342b91e329fd4a454914e54256856e32388adc54fec31633b519dc4f8fa399821cd9223427747589d41cd629f13b54b2454a6aad668b11fc8d0eac52a5090a4b266a1b6325494f1dc652771962cc52217b3528a196629db154a1933b08f5b151465925ea34609156497b3524258a7aa90daa2875909074646548b155ea7)
(br 83
(br 173
(k 6 11 0x8f4354511e86cc44357b0921a4248e1594b4d5251314894a84c8c52c3c1f4f10d46d9a42d4a236bd21654b06128722a426329296122a87d4d45858c533421d7b0923cec28d45236911590d46c8eaf)
(k 8 13 0x58ccda1c98c3c42e625fe7a5cea71b0ad43e629e9314f6c64f55f4715a46e324658a548a2c767a23655c76725165a92cfcdba8e4c53dd188151cd64693d5493d6291b204c91634711b27592475022068e6b1478d881b0e8e333b23a9a862e2e4621aa994d73859612c2a994c6258aa8e2e762624d5398ca5a5150d8ecfc48a96b988eb171723b19252e73118b5cc534390b39cfc23e9642f465156bb988eb171723031ac28f54ca623ac5c5ced3e1459e8b1e8d7398c2c59cc5b09612ae629ecee8e21c2c2815150d98a444c53b4b58aa587d3c5ea6a4ec66cd4c62f51a3655115e9dd1c84cf5521d448abca512148c758a2f45f21cff07))
(k 8 15 0x1ca9c922af2ac66886b98552a4c51dd1c1d95c31454ecc76931fc139a2ac4a11194eab5864b8874f84093b3b518b1050b3cb138d4535122c5579ac205625088ca755a0ff152c5561454359b5b1ad3e2f4c308166ac5462c4a38d6c55791c3951d2427522a9157854994589f439a846aa253e4ecd9454af2c546530a52b586519dc4ed621d2a52c4710a2a450f5895b192728793a5094a56cd58610991d6ccf12c8e94b3b1cd3e45466a76b15595b48c4b0b18ca6a54ced4626a750d6c508628c9135ac55e14c5709f298af6f22a8cd6c27e328aa3acf276ad9865791928c25abcae33491232bd30c8cb159f2313e4d51928caf0f12d4d50fb58d51872a535dd8ec6c98227d8a6794e764c50d2a491a6296b1535add1c629622c51d1a356d7b0913162a953e224c12c55614abd51c2e9e8f))))))
(br 85
(br 83
(br 154
(k 7 13 0x43746466e74f14258c1c1b4fe8c91b37082b04488eab18ca4343119a1a1b2b0919084391a4b92343091a1a3e3228eaaa7295d3d638889186ae4589422842b28e9e9b4575c85f9b522256bf334b9a4cc4a512e294816c8d9488752043aa448a9f5831d)
(br 140
(k 7 14 0x2d74d5044dc9f2460a46963591821fd63470b3a14911f48f6096311091a1a4ca3ab2409270909e90aa2d668e287599d89d9acaca3c9ed0d0da087588ae42b60a4c962504998495928f414457216288a833320a9948cc44893d50d311f5824f533b58b9306b210aa295a21582cd2544c5733da389e90ec12fe2217a6ca1c95091999b2bf408cd13da1adeb0b05271d)
(br 70
(k 6 9 0x1154848acac5c97b1d0fe1d4464952127b1db985f4ec873588ed8d4f21d3b95d445153b928930ea56afe7a486570b21286a5690a4a334bd14a40ae63b43)
(k 8 14 0x10d121a3a7b0905ca12751f68e424911f5264ccd940c7423b3314b3b928a51271d9e8912e6b0a7b1d10ead98851d5924e7b1d27b21126ac959d187d566e7312e65cc9f99881564a59dc969e0918ed2d3b4cd4f2624767b3f5f8426ae1029fa7c952d13ba39474893f212422937d565822b2c14269e27ac1ab829573319f93da3c768614f88a6453e22b92b25055753c4f90e4bcfe22445214093ba3c74ac8c15469e5645c90f119f93ba3cc498a2290a96570b17e6c8636697a4dd3346c99a365fbb92f4aec64451b4bc4c63b330bd8ea6266cace61632b438bd33499afc8e91d88a4226662aba8f2b858abc744b59a4757e2f4bf7723ab591dac8e55290947502730abc2d47868bf28f3d4be3b6311d6c92b55e169ea1e867f))))
(br 71
(br 161
(k 8 13 0x46d2524b05434a08cdc2893d7a9a57c874ed4f92a1a5bd4798c744750e2fcc1489414753551d722359b1917252a6a51e6296963304b92f87d1536096a911358e89127e32b90eaa59d898c7448a125cc944897319a78448b23a8cf1d0ce119469127c98a12829358cab50f0b08da4aaf3360a24457cc428a4f4e522b92a2282abcd68e9eb3632b12ae55c964644c9531d232b15791d15e182b13652266c669f3311d2586739466d452da782d4b998c750db19474d466c6676cf)
(k 8 13 0x11b22e85d2c465353596215935d7e161ac47502ac94b0bb3ceca889ca93512c6ce57a773323a17cfe4751252d3362c4d68e99b0c4b0a984a333b6792d272a3d646187d5790f450a3246333b5889cabd0947527072e61d9125cd9e499194852d58921145b9c948e95a1191db9cc43044747858672dec3d1ca399e5443b85e8c27e165459f8b9d91d23a474e3352a48ec2c69e3a3951d05e2c233354446cc74ce3650b1793e6ad0ba3dce674f2a20d6b9d1e32468e91fe6a414992342a5224fa049c93f1108cb0d4fb9877475645549ea33476194768c6b5ccd49a91aa56c82955a3b1ad261468d122564fe4b5471911148519a3cd44d52253d595167272abc8c9221d55f31122569317293ecd1474d63288ae56337))
(br 131
(k 7 13 0x1190bf489433526a88a342bd1d46a248e8b52b59a7f13bc5876958631fc73a19190714894244c8444cf4952f884a4488a6489284d6cf12a1fc8d4d62a14a892b495222a19e85652da8a6b1119a61c652599a744f87d204ce256af19ce612b669ccfe0ff3d5450e123190fb4515988a422b632cd0ae204ce43b0cd630d454ed7eb10bfa294a848a196a6b4563a93)
(br 149
(br 95
(k 7 13 0x2b2c34ecac9cea2d9222acc54a89533d2c623aa0a048ed65112c6a24449d2c67a4451d8a888ab258d451523b3dc19fc4eb3e5167e57d3f9d92d2759f2b36357cfe20559444a527621d7c21d3c564a544522446d2a2cfd0f0b13a4df3e2449d6189d5788cd642c8fa74d3d315046cc74a789dabcd4e64549d4dd5722a4eb0c4e9ccff33)
(k 8 16 0x2e519524a3a16b12228cd0490a334d2333526a62c9a9cc875c9356195f4512f17f16364e642d0e4d44dd3f2a28c92e22a693f4de838b0862825f31ece544c1276ae9b9152c5419f9cc87668b6a347292a86a428ad44a3a831923335619431628ac653557d64206ae9f967cf85cd44c1103672fa40ab2cfd7d3f399592055f2b240d9c889033f439511325f30c486868ca6aaf67a2a13eb9102aca459f097a3572449cc46912c36cc74a393f163478c92f51ea233d57163479a9674fc40ab225d7f9f9cc9fa1e17311d2b3abe9f8a1df5024c4b9aca6a5f49bd64a8a07064646a96225df42c63359205356784dd63191a31d1728a99e58c868f3b))
(br 153
(k 7 14 0xbececaf1fc359cc394ad0af49c75398c8939e856a4e6215e9dc653d0ef462f1221cd9a5c98b61a922967a42e4bb70cf4f1ca56b46564bda97454c4d7372724851d9e9219b872d65454764a54663731ca8e84776e9323a73c591912598ab4e54e4498c1545b298a4b1dbb89da78c13a59b2749cac55f43)
(k 8 13 0x45c98c449ac643f9276321298a22929313ad544d63292ab450eca9fa6a5ac814d6321c48d9fca324e4a2df35444a324c9998c74b592688a6a476ca30c92c7531a8ce498919495214c6a2b126246d3725e8dd44fe12653e23372a3254351a27f412b33b8c94f276b195a72cde6b15242929264c6b288a6a0a5439273129335b19214d531276989d6aa12dbb90f6757c98d2c1d481be94a9acec868bba766b59e62147314d6873f112519274f8e896a6b192aa4ed4fa1c94438872e89121d26528a2d0d538b8a314b672cb439f8a324e9f3156c2c24ca522b355696b16ba1d65114d443a4c50eceafa9e5a54528e7f0b1114d6e6a7c563a729793a555186bfa6e6b2bea892154dcc8ed0e733d))))))
(br 81
(br 61
(k 7 11 0x87aae44541b388f3308db388e236d72f1025c9aa4ecec9ea969dcdc5e96a465355789d4de7608c3b1ad4b266118cf1d8b535cec21d865cd6c8f070b92d4e28c9522d499a4c9d9b9194d4a9839dc1d5721f4b9a78225924c50b4cae6764653526b3b42ce653d0721f5b4389ecdca0ccd235ac99a475b0d6adcec2f66e86a3450cd55ea7)
(br 133
(k 8 15 0x494d6b954cc5d14358989ae7e731319fa1c3993a275b751cd73b13bbf83182e1ed185890e5eae417a1ea3d145cc34a74f29e26a96cfd0f438a2aaea7c96775b21a98886c95210ae276c939c657224ac98485e932b90b5a790f0d193458ed0c1ae76ad8bd17ab91aa5e931d188c849aa67884b543cb6572531454ee4a9aa635ba795f23b5711daf91dab95743f66730b58ea124743ac65734f04ea5ab98c8b9849095452d8ecec4657298a121516c9e5094b63a87a1a3c98a9256e9607d53a1943af9492cf3150e7e50c4b577a1d7c9689398aef3f2586f23c3251d2b6329ea626b35ebbd0c4665a5be4b5b02e632a4a866b1dd925551d174358eec9be85cb26b252d7c5ca922e6633f9d8931dc4c94a3a94331931151869ab1d4991d47dfc3191d4792e9ebf)
(br 157
(br 37
(k 7 13 0x3653d08eb3ccc23acf5b0e2cf14fad9456794ca399e0df5b0df470de39b3c8e2045a95e9d15f3735c1c8789f9bace8393d1358cb651522a5708cb66866bad81d55e66c650523ad92329d19a57c568e0b1a893b5759c354d1589516c93b4f0bd8cc1e6628684aa433562244cd56953192128e9c59e8f11a54466a3a8d8aa7a3248d4f41bc8f46c56b6bf)
(br 29
(k 8 16 0xa7a3cbf56d072b6a3cdcafaae20440993bb68c6488f5b539452b761838c99b8bd1863e972811722e592750c99cac45e10f072ce9ba9c5894e7723a9ca3f3613b070815893a8f29e1e1736756d3741cb3a0e9bab68fa3c64478b114d0728e878c9204e643d0e4ba9c3a96240a3e3214eb7b653d1728391f4731d0c538e98a93a204876c8b911eb13649d8c847ac4cf2a29fb649d389074dc9e9b34331cd4849924ca669e88f679514fdb241562a9)
(br 53
(k 8 15 0x812748f41c90cdc8aafcbf8b12751e13e81564c9af8b113ad92b22068acfb384eac61e102cf2c4a2a745e87d58d860e17a4088164b6440a757e32464a2464b64618d59e9b29d13e56a8e64ac66e364b14f4cf2b26490220447ada0e9bedcad96f51561b38c99bd1d0f53c648391e33d3d5393a205b259d3741ca71028f58840992d90bda3a7aa71b29ea8eb1318813249d11eb111ecf38d0c8394e89a3a194812750713abf21e8f618c32c4729868eafce623c90a669e921265054762abf29cb1668c32c50722abf29cfa8d1423250f11f432262b54747cdc74993075888f678951727923b514fdb2514b927adba8f3753858973194e482b653b35)
(k 7 12 0x2fd07226ada3c9b8cf838d95f840b64a88f296ac456b3d1e14d5b53c64425194788753840863514fdb246489c1562a920e539511e50947a345fa6e4df462c447b3e262e5254151510e47adcd415d1eada8e4d49acf5475382e632a709c9547982a3d6343))))
(br 165
(k 8 12 0x13741c935ad230b1489723e8b149887cd47f236d71305e8797f5f882a5ebfa8f514d66ec31626793d33c71a18751c66aaf2fe23aceaba1e9b84dea29eac4d92990f15246a6b331b2366b64b9670e34f67c4c9a868b3e3b4328eadcdd1e33ca89fd4319e4ecd45ea360e27f650d6498ff5156d3d5f92c165b26793758890a4687d3c9b97e4b21c82886d4683135489faa4710796c94f332d73d25eb1a18a911eb133c4388f2fd37a888f3ca7ed917f43e9e43a9e6a29c43a3d1a5b)
(k 8 17 0x15f43c15b5fa0a3a82c644f9928eaaa87cd45e8e5589054e9fc516a27293a8d08e544fe0ea3f9de6a1624746cbc4693f5dc9fabe32a721e4cd3daface23a879cc669225cc4caf4789fc65772bd4f431199fa8623a4768719287319994348d3f9eafcb58b991884c1cbf17f77258afccd3f1334fd478c91a9ac1c1cb9757ca2ab2551c4478c939324fe11f234697748e6a23e8f376182768319172619fc8d20f352829ad0e2650c27e669fa2223e8e23d3751e47190ea23e3223ce335578912e423d2243e5c4de123c9cb7b28f43137a0a2241ca791a8e12d4f44c89a1c5648d473257f256f651e865504b44d1e3b9234391c2e682a3a5a89a46a917e47a2650487c4447c8ea211f2341552a19c488a2a3a5078993f17261a265511e322f50533ce254cd42394e479254453589a34b75b)))))
(br 73
(br 61
(k 7 12 0x1bb2165356c62a6a32509245522949a8feb56194f1ab4b46c5497c56e32389ac54a3d5e16a813546ad2c6096a6b1dc60a3d3f131355a95252d5b28b3329e8da97b30ad5f0716a15277638d12a55e1ac2595f5b0d69ea674b4fcdca7a6e8da123e94a1548514c6b2f8c542ce60e54c91319234a7a0e9b8a6adaa55ea7)
(br 133
(k 8 14 0x7329e9f23a2652245c989d4a2a6284a44428f248c754a06598a45621949d2042865f53cd3092121fe3a87294848d5369313ba455abf1324c44cc761a109476e2a69334328f5b8d88ec351bb1868c149947460c241a31d4899a52c34264ae1e54d21a75298a2a1a911f4c60fa788494a3b1ac29d3ca788ca1a919fafc6490d23cb635d0cbe4cca2a1b3f0c11dd3c5289966a134339824662287618ea12c121ad1286a5a9e23b1b5150d9fafd0ea7)
(br 141
(k 8 13 0x2bc679af17951bf89aabcd626a96b0cef5f1526296a6395f151a9ace5f11a776181d8d65f57cbc6296a2265f03bd99dd8612ad516a259948e8ec898c58e9ac1cc9d3586b2591d1d97d5f0705f8995b44c2d4adad92c3b3b862a2a9ec4d5e2722a5227763cdc4651d568992bc88a958a1a2911a24ad14b51238ca6a4c4e93f91aad8a91d3949a93a6cab67a2cea8a4a5794b4524b132fab3a4aa8cc562bf2722355a8e93720e5313741eb68992c6c98a38a323b61852ce5474758e4d52d18b0711d5a95b43678359b4b51632157a3c569ca1cd22464d92d491b189fa4a91394c9192af2968a32464c648d2a61224697b145366f350919ba7f1915ea9988c558c35d1d3f11abf26292a7a46953672a2316ee58cafa3d0e3aa7)
(br 173
(k 7 11 0x21ac722e9f41c8b95e619054358e67a3c4f98663863c4d1e8390920a86a12c331e6e77098cde2284afc33c448d2529229f898489cab11aaad5f8a542412d4a84d3c870ad6791750d3f134785710d8c952875396caca8a5551741e26186ad27ca721a479aaaf13e274d5569455794e558c84b0b12866ec328aaf11757c4d8a30c58888b550d57c4c57a3c5895abf3885156256b0c2455a58c4d1a6b)
(k 8 13 0x16b45274c72ce8bade23d1733abc8ba7c4fd5c9a98a46cbc19e62d14d55793e31ccf2323898aaf47d0c5895a678abc4d3e5153f28b472128ed0d5f0713351e3246a0e31457c648da1a9c0be668b90d9f886cfefe839513357f12c336628ea13b35dc9e98aafa1afc0fb4f6393d4cd3e2669f21ec70654351ac33b840b3cbe18a19586639de6e23a899dccf0beaf8389994c3b98e545334f99f1315f0718657cdc6695e67d0d1e365511ca8ecf57e31c9f17d0714f44d3e0ad32adaa0c4d9e8f14a56962bf10d0fa8f2f886cd4a943a9cb627c57cccb12be8bcf4cf19a29e3a26f315155e4dd861d260abcb189b145fa0e4f5518993d51e6e2febf41c56c4d37318bf41c64aaaa3cdd8b3515a44d1e11eaf33e0e2bcb12b66e274b12b57e710962f9862b4b189a34d74b)))))
(br 71
(br 61
(k 7 12 0x4ec8cccc5552272a3b5f2dead8919d8c5a5c5c9da970f13a8a8891951999d5c2963a4e5334ed5146535488a53aa1f0721e9192d33d6f8990f26a87d1ca3a3b33bd8532c2b7c4e76274c52e73333e96465632773951eb74f073489ca2bca18a8753953b37)
(k 8 14 0xd99b8c562e0e5326e67ade3f9111bcc657ca71323a2b55b33c9bab7478c91d1d58a2de67d7cb799ea3d3d0728f37119afd6e6a13b0756c4ecdc56e6b5128e8e8ea72b14ad93756e8f198d8ec082a2291a45624e8b156cdcfe34737a3884d7d6744c9a891408ef071ca1fcb251eba46cdeb66fcabcccafb3c48d9e63d8b99d3cbf09d2b4fe44e66a3cdcb3aae5f9054369e20ac5545359bd6e964b36e476be879b7ab97e839579191da388d1bc8121f592de8b96f33ebf3513a46509476c30715a17b15a3cdcb38ce475ab60efebf9d89d3145889c5f33c6293b51ea245d479acdc4eafe962349cb14569ca9ca8f19226a2ab3352464cd2351e0e222ace9d8318b2351e6f9726a4d48d56aaa9ca8f5f22e918ad4e5479b91752d57899feb66b))
(br 75
(k 7 12 0x1ed2b52d2f43c95d5c63306ada2a5899f5f05e7f04b2b8fe9997c8d88928eb11354648d5e90f9728e6329c1c8c91a219354648dad8b99985896cfe19d2d0b93193f53d5f99ab63b16a1d2b951562315424b14a509ee5656ca7cce0e77)
(k 8 14 0x630773b0861d8972b0ca4a94224485a28a156e1a444714d448c653a6b2768d93b8386b4ce56732228a915869424c9194e8508631b53a6b122538986d18e0e7b13a97a4615a4e92c5b08caf88a9b291234959b94cb7a6e31551a992f54ebf138d8ad294892349ba74254a62586ca895a529374a9325b11a4c93a6bad888a42a5364b12769627a99ab7355048ea8367035d6e4656e6aa0cdc2758aa8a7a2b49d8acbc9e9375f545a8a662626badd5e567f12a4c93a24a98ac6a213a9a8fe46d6e2a2648d2767a2c42c5224ec644a86c962715086b4ecd45893a7f0a6158b12d8f62e49d35a36262744c93a38d442d8f635a345893d4ecd60e234891fc50b3c509728d93523227adb51a2ac44451a1acfe8ca765687))))))))))
(br 116
(br 133
(br 88
(br 92
(k 7 13 0x131544a1975314a7dce625ac8fb48a12af6948e9223ea3352a24bd3348d359e935a19574cd234d69252663592a2125512448da48a8a466a1aea4d64bf5467b110e536545ac86ca5ca315b72a3669899a8b59c0943d6a446e2b2812b3153644ceb246e2aa8a8a6c91691274c62929d528a2ab2e54541749ea9a3e912751f25)
(br 82
(k 6 12 0x30ccb1264e952bfa48cba1d14549494ecf45fd0454851a674929254d153b312365353b4ec4448931a98a9246362a4d9151ac99291a295110f45102ae953314ed3b25)
(br 152
(k 8 14 0x27a8f14f45d3e4bb4ca9a8a4793a9316a3268a22ca3b2cc131462cd49a935ca97d4d6bac91564e96147d662a116498a955afca8b24628da99b060a2364e917153644a96b5d8884b8ee6bd3cb993b53511a7e045f91b2ad4f97237ad18a99a2e8f92a441ae65c55258d8bf5588ba44b0d1cad478b5414a3c5525a2b0c539ae4eeee43945879452768e46e2e54c8baad1b22a9dd69593250521e97a2e4fc95110c1408e649556445258d8df2e51c4e86ec91538bc14a7a2f252bb11c08c513a2655719266276328bc149aa7b119f8d71328721e970818aa23471358aa3292c5d1e9b)
(k 8 15 0x21c4953a9f1454cd359e9331851792a3c5150e204875392b4953e2fd2ed309d4f9254794e7b14592a22495331b92b24b535151b31945133350c73347a6c49511a98c924a811ce8a24ac10febf478a0c8d330a2afc9a47c953a93232565498a84bcad1f2fc51c8732c9b95a3e5fd6412e634fd3621d7f4f5589ed8c9ea4b4f8d9494953d47c99a925851b9ea3f6d0d7c7abe43a8f4f2de44519b0d651e545410e528e474912348cf44cd6722d514896b19133a4957959479ec542446e2b397318e54af0235c8fa451f25a2b0c9593e52d0f6053f539434ad812573f6488da9ca3628a721c87c5d7e605535144d94f1b24a26a74309524e9494cc54afd368f6b92b2fc8cd8453d364fd7f1b27f4528e46d2548a3d873b))))
(br 94
(br 92
(k 7 13 0x12fa0a7e35cad27e62a185597f1f10e8395d14286564c6ca0bb6b51ca5a0cf44c6fa53e8228e53eaa62dc4aad067a10b5127a62aa37125741a2836aeb310a130cf21b4c545aa34f29ea1cec56a62a1d166b2126a614bf4867b1112b4f9423949f4ad5642425d7f310c5b8a8345418ab22e9f0d6970a1b169e5fa7aa7458a7a7aa71ca84a8a98a5c95a1d4725050ea2a0d3e4253d522a4a0a168b0d)
(br 82
(k 7 12 0x11147cb4a2251c944f52b8486ca14b5256a9988a79daac4f5258491726b43496763646c9555d14e6ca14b598d4c57555989354c686424a0a6a56aaaa3c843f96b119e8a7b5cc9087a7abf5592c6c4f6a2a0a62204a128f3110250cae124aca1a635328c4994f3d90931324a8d34a99474192d14618b52a290a168b0d)
(br 132
(k 7 11 0x1470939eab43e90ea924aa124a5754db0a04549422baa6cc53db0931496de8f28655d479592b257971b841d1c973193d47888a8f691119ed5ca39faac57682a18a398b21196519571f9e8c5596624ed434c64b5317d4094f49a464ad4fa392b2ae53c8c6b8a791b669326259682b8df42a5ae53a5747cb89324a9da05230d93155198a769ed1d1e4ac43cbd5f2575751ed62056b48c95d1e7f45)
(k 8 13 0xa7a8f1b54d0d10b4516a5090e19c7d3da5c9ea8a98a3c47a8a9f14546d2e4a8812628f1473190e97549422c25328b1911ea2cf48953845d1f315153e83125a9a1a435520e753435454297e4854510644aa4a1194486a6a29cc155530d4b9311cc92d150d4fa4c9087f22440a6a6321d52484a115320e8a98aa52e4c5450ac46d45399024123e8795c49531a9a8a6d20d4e4344aeaeafd153e8b1334f6da4ac9f2b4a122292ad6c616a8f97f0d0ea51e3e5faac5095b1b302434908b6da4fcfa484d28fa78bf1572b9d8b0a3c56c6ca3a5699aae621ca2050a5ac6442c34519432514628f719ec868ac3))))
(br 85
(br 83
(k 8 16 0x27f194f54347c465254891f3f96b632ea0eccb5ccae50d3d4fd41c59154c89d4fc92b949599d3c4f62a4f64a58633591414bd3f658915058222d7f090912d4c92fd4a47d97605554fc8ca2a992959b452b24968a4449a993850c91d9f454c3b62c9b92d669e1173f5f8811068b8f8c1242c907f4093545afe86b907558d554883aa449d648a19fc479d55a58d552b65e4854f136cb50e8e464bf17ead8f84d9f48f06e4da0e7e2aa5295abf304609a6b91365cb250213ac92d52a68d43193491071f1073f4594b50ca1d1c65a872f2873f4fcc4d18c92e4c14d93fc58c12d44dae4149b8aae91275362aa52c9716c9a78674bc8ccfd7e5a5212d5574bc64d1e873b)
(br 75
(k 6 10 0x81254a54248ca7b3112a52a12256620beb935cac64972224a92559635c7c30c9d2269e112c9958c924475408c930d2a54a6c84a62394ad55c9aa6347a78912b63e8f)
(br 67
(k 7 12 0x24a72b045561298b2c51b0ca9afc23e4a86a42b917eba9061353f23c4117283525033529ea1a76989316598615291554ad5fc14a69214650d41461d368e4354d414271126c8fe5dac895424a0b34b9918aab349b2e66a8d26226c8fa78a12744aad4b99588b5fc443a93a4495a5a9724ac95a057ea5)
(k 8 16 0x5354b2b2a6d0c8fa4a90d053d2d33f282649693953d52d1450d926093f26ca55f91f3b196264c9445220eabf32d4a2755d52521254a94dcc495921204e522cea26ccb4acfec328627c5f29ecb0be839584fd2ac94ae3e18265d3d1f47d5c6189ed9e624c50907faca62a2996c3186a2a12306629b1862149d2d5373b9584e97c7f1368fa78b90fe47d8d4f30e3e5654f58d0929e60537314ec3f9068fae6860a92563ea1a565f0a56591f4f29e1ae568fb0d3b2b91f0be48536a2a62cb14184a629db049d9964ee868fb248ca929889f9e87f0764da3ccba78cb1ae56c333d1c24ac3aca1226d3d988b91355689d2258213f3b4c5925ca6c27e62cba183a90656a147f274364931d5221ac9323c6f428fe4ed3a8110948aa42b5632ab3ba19068b5f8ad2e45c95398d8c569cc3f89147b0e3f17))))
(br 100
(k 8 13 0xa124226e362268a6289d11149906a28914861a775fa94528a2b0e8e2aeb3d1462a94a293b30c91296cebf3b90d514a54c52ea31215144ea6ca59889d2864993e98a44a59d8992751b14b450998d8574ecc449ced7e29f3550533143496e23ab3466a6c8daa7312364eced82a728a2849aa8b43ac89d959c0a449aa869235d4725c9ad2543a89174eca4a6a99988616aa2655f4ee931526aa4d46225a535524668cd4ed0448b02b889957e8345869692b2aa942a0b9498c5431aaa98a834514a5c55faad464a28ea8dc4a287f5f13145942529464d9d498c5cc089f3c94b3b90ae4a8a8a304a1135a4a8751236a289ba9cc62a574a0d553515fa8d16425144ea8a45b5cc309d319459fa6e32ad)
(br 97
(br 162
(k 7 12 0x242ad2e4b88c6a6a773512b8a92f86a32545094663e47d310a330ad2a8c345696a51c668243456c666a46498c269a99039a648f8fe1cd1b49a4489568ad50c149aabe5055912644c35322443b94721263091ae95c969a9d8d755d1b12256c7e0aa5)
(k 8 12 0x9aab4a1066a64ad28656a30a5284d28288bcd5214ce9245ca7d1e622b63e266486924867a2653398ab4a388756a8ca1b0a3c729229aa824d5414c83ad548f93ba7b5c4ee2282a6a9151d4a1233d294ada3f4123f355683b9173d4951f50c6c5352a4b8ea504914c8752653e2d54228f591674392ea3d3d464cc672bebbace771329751c4ca4c2d4cda08cd246a2909d42fd1f4acee6ba8e8952c3451c2d5329d90f2b10e455329107d439329da7e2227b6d27a86a225464b630ea439334f121496e28b933310bf5bd61ada573b9a96911e4c536992de52c945466b0d0994ee2aa8c46b2525554f4a8c4453eaa9ac8459d473f9213ac34358fe27c9b284a33ac9682b9))
(k 5 10 0x262c508943d5250425f0f35e8b314e9411454ecc50a02ca750d3b89d40a0c8da1a9328d22bf))))))
(br 130
(br 82
(br 153
(k 6 10 0x545226ca721235327337acb0c30e6f1312f30e3e1533751ca79184bb0e274514554caba8a8654d412c5522ad37312de2fca7a9a8b3b)
(br 158
(k 7 14 0x65d5c98a76a726291a3e4952329665c7ea68f12f51e1251ec615f2f48d47a78a751e771b15f3f8bf32d1a14ee5574ae9965eb666a52491d3d592bd3b13e9db6509186578e258ce58a4ed53370c34c63e53aac3fa1e4c596424d74c4ab94687ced7e123a8ced3162a745393b58a1e274b129e464bcb130e3f45)
(k 8 14 0x7f9bc8c48cc92fe6e47869c8e8a5756d52491c943f9a7458da444bd96a90cb97a469d12254d1e1e4a5a7691246a99b8498a791a463654d1b29f2f48d3b293314e89894e8bd4d1b15246d239ccdc9ba469da629dadb1451562559554e4afa929118c4aa9246ebe1dc8f9a9fca4a349b6193526e9ac449aa9214f1ba8889ada44816283fa6a4bca3512043f953415eb64276629b84698b3f18b374c46c923356193723c9d8b88b4dc61cd411665d44a99b93b310e2244d99a9a654d164613ac92b55630c51557b1a0c1dd869113ac929655ab65f1f08fd144dcc596131a8a869ac7d7a2871f2c59253ca79373129e4dced8b47)))
(br 85
(k 8 14 0x2a291232a1a7d55139a4865d466e2fcc1a1c549b9192f4c123c48ace9e2f6874714754e6e9c85f9065398ca1dad3f9793992cf4438a931cc1488bda38634fc692448756c7c488b323d3e286721239b923a4a4b512ae48e9e9da8b3d28b3358949276998c755e7aa4d3c569628c96f4cd114697328dad4fc8f9acde2a21447a4443ab63ec314e1a6ad8fa7a4f44d55a54b1c4d51958952bf14e41a3ec923e24d0650e66c14887f47c1862a6088f2cd22b161cc41825f98d3f97a4a1ac7f2b2a2ccd8627b4724aa72febf0874993d538c754e664f519a3d3c60aab439d853d1c276814d6ea4fe92419331509329f164c9073d09d286938b97555d438aa2292cce629b13d17f1547d22454a3c7e8a23f3721d4622b392448928e8b92e9ba4c5f84d9066364a7666af)
(br 88
(br 162
(k 7 16 0x5acd93948f3f94627ed34ec8d5319664d1d3b0935f8a364845afc45b26629125e324cba9a771315151d33649964ed7e9b09d5453351d1f6493b5f97aaf2368f84c92b51918974e5b228c973249a9a7390daad8a89513b125512a8c7350b68d933568514a8fa7f07346ea248d1f9eb4c8da6d22c3)
(br 152
(k 7 12 0xe528f1528e97a76728c550d8215ec139497a8e91a46a2146c525ea3d45439c8af54cdcb48c5aba662b49f8a8a726dca3948b23ed3488c14d55150ca99b933394a909f4da271540d4c4ed478a9ca548a3d5ea21232351d3b9b91526a91396c226d3509baba67512a6a68f19226d335d5821fc9b4649eac2a4d0e2a54c65d1c57cf5339c848d7e64b9499a54a91235f99265d26a29d)
(k 8 14 0x2cc9b27ca4a6a9f9494fe6f2351c8f93e27b614dd1b9196f46d37a38cba9d8c4de4648d1fa991f48e8f4f08f54e6a236a9cf64611aa8e048f4fe6f6d2a66053f9b91b27f37b694947c9ea93532ae4d5228f047c54e53faae5259718b8118d3f23d2337b19414fc658d924a918dd4cb68d23e93548a3c9285791aa6604634feee245a3626be97cde9ec32825851e5354126b772835f9b89ccde2e45d3e27ea8a831b1664fcdc3e9229d9789aa4b89141ca8fa489456f22a9fa9c4c24c9f6b89b93a47a44a34ce2626e91133a9a4c9f0918da6f2f23747a7abc978c12bca927a51eda3eda4a3b64c18afb7926a394e918d8af29c9b44c53c6ca19ae89a06a65b46913645946d9236a9c54a9152576c2a98a78da451e2264db04499334d95ebf24a8ca86c94e8912cca313e51c4c2cc9323d2251b0c22d2251abe6f3b)))
(br 100
(k 7 13 0x27e4d47f9b8935fa8c3f936ad049cc5224ed2f4da9c4dc9d4889dcdd4624e8aaf1375194e57853cdd1b0b8abca79ba375148853c6c2bca5ab6a329d23379c88aaa2af4eb14a9a2e898a398937514a12b586137a9a4d170e262cbd5f1f1435395a13aa7146919893b30424d4ead4d9692448fa8d4557d1c25ca5cdca12b58652c7b4ed5e5149291798d4d3733)
(br 94
(k 7 15 0x2049710695264a591622d4b2cc8f61923a288f2ce7620c8f84a7ca91139c906a31199da4627f2313f3b9e88ca4ca8c8e8e22291a77478493d51c4ee7b094393b10e51a8b3d57a9c28c40ab4a13f923539132bcc3448578c335d2c89883b5a96ad9ec56c6c43ea68ba468b49c7c143392b5860d74b1ed3b2963da768929d5f330a8a629f51e122bd5218454cc672c5)
(k 8 13 0xeb3526c95214245394348f4dd273326a4d91b15112af13e2449f51a6427b5523c24ec64f6ab3703991f559ba8c8d8d246abd2224423522af0935666ea39c8328e61dc8ac4d4657cdc51a3d3ec51453ba7a4f51f4cd264f4a308f8a9d48aa6659946930da4fa251a1468d09c955222362a750ea488e24551f4ccb328d1a939a90d4bd1b45443523334da844c66a2351222d5113331116468d24ca44fe1944da3d2622ca8a82265227f246891454dcca8d91e938f89ba4e66ad))))))
(br 136
(br 88
(br 78
(k 6 9 0x324bf17e6ca9eb904dcad7e14a9b6993f294aea351964cec8c8b9324cb5b4d34653731072cbea313)
(br 72
(k 8 13 0x52531137a6a4a9ad6cae89dda55d9ad1c929534d931b6abe2ad539accc4a91b3f925255364683d0db6927e4ad175d9ab6492889cbd33534a9c95ca35c52cf525a48bed352a25fa527a439b299aae5511ee59a93b29aafa765326a43e5e8726b3daed44496768b9324ed594c4328fa15ca8a7d45594f531be95f159619af513f8af46c30d3d559728d98d3f23698a668f4d8d753caea6624d17d693153f2e632d2b9abf6b29e98cfc9da6258e7a29917ab90e8f9a8875654f35c4d8aa8d94f56516b92a230cc6b5a7f3b156af46c5498ab6a389b57d359995b13b9aa9b4713557a7f33b48af12b1b8a95326a8f46ebab5)
(br 90
(k 6 11 0x9eb4c52cd427d5e528af1f4a5328d713b31a7eaf44ca539cdc7293e26252cd70e4d498a764fb091957c52cd66e26c4ee6335a9a3c9daac2967a7296353d3ba39472ae56294eb1b)
(k 8 15 0x29b310d65991e8993b4d95f5b0fe5195f4711e9b9562ad5e54cab51cccc0ada2beb252aa653d3b559232b32547d44578afad8a3a389b2bc9aa8e665b430e6e55913a9d66a24dd1b26ab954ca9973330af2e66e2be36a9d1c62cf4db2d149b694934953ac93b21c24a04951d6624f5591caae87f28f321927a24c8b204951d732310c35ac631868f3f8c34b9164fc8b5192451a1e22eaf512a8a306323cfe4588b51b0c3992e51a7e318a322d1e9b146af3089fb0c1ccc69fabc9bd4c6b8634fd362636957c6c6288761a0431a7e0c8975ac45cfc632489918ae4db150932a8b911e5599c55956c651e3630c9aae513a888c91a4d99c5cd444dcfd2e26eb5a469d9572b1369f459511733f27f4727e45cad46d9))))
(br 94
(k 8 15 0x4dd3d173414bc9da6289c64b6b0a5b6aa8d14151eea2a92fae88525479224990884fcdd414f5474bca28c985172b6d551a27d474acc2cfd5d4f5550fb2538d44254599464fa666227c40a8d72106631067f52cd42aea215f1923492a426c9cb5114f3e8afb694b3549ccc4dd1ba3a56254e61948f11e7d1cd3e15953e573723c3e8e713425462123ea7c3d9254d4faa32657227ca309f51e7b095295b51c8496996a7a4b68e6d26ea3a8d33083448e25cc855ec527a2e5092bc849fea224c96a125295e7b14a9f6293b2be3235c4b5725794b3b4c66aa7)
(br 100
(k 8 15 0x57949b6a349d931b69494febe9b0669727f2be8d9b846cde929f89fa6c5ca3677511495c9562e498aacea2ad264ed4f3514f4ed3155965234752757224c9d578a4d446b8c7a7a7698cd51953d1c98a7629a9da6219626a314da7a624d565535313288939abca72966e244a529e3644d31157a8ced3a13548d249dc8448d474be9e899559dd449acb572c52daafa6a15e52cdc5195eb96285f98aa3146a121a9babca7a62ab498136c79d9ec2629b638e69ba4ca7a629daad4e5448d465131574f1174dcc45191724d2f4d91955ced3b33)
(br 73
(k 6 11 0x51c5194a9116a9f2b6a89372048f4f89f554651cc811331b488b32044c9371b23e8ec50915796651859946916692a136b328d322456a50c5454dca1666b9cb512bd2229eb326e8f33)
(br 98
(k 8 16 0x2ae99a6436a66af112ada66b508d448398cb374ca8c46d32518692348f5796a15d9714b529fd3322abed6c518a56ac7347dbc47903612dead8cb56d235a54b99d4cb9b88af2e435dbd5b09b5c96a529fec6534358fe631bc9baa68da948d1ca9aa929917281aaa44296e22d4a329532a6852a654d9195b9d8a597961295022663609b31dc49696a4d5091171548a653b5ccac1fc9ddbc65cd75b0fe1aede1aeb66514d4ecd6739b91712dadcdc9ba950216a6b4786315b3593645c5c4550948a644dede26eb73b5ca7c4cb2246902b789f206a6294529665919659ddc529668d9b89dacca58d846a449da7c9dcad7347)
(k 7 14 0x29419e8e4f8c2358a5b6a6c27d6b1905d205224686d13e7924499a35724c52b27d6a244ada8f3126cb5256ab16a59a7c45a8d3251d33122552349b52cd42668d5c92a2ba4d11b3526d4a07235a6c52cd533511224d5724a89f5a9515d4410f248a6a575293514b514c89f28ca893691254408d227d1ab90855c9469926a69ad62a7f156b691a4d96a4c846a862a89))))))
(br 145
(br 100
(k 8 14 0x1429ca42acc5492ac4277498aa4207f24cb1a4851962bfacc56be8d24a24ca72c66624c60a9cb129295ce44fee260d65218acd49c93fa28a7cd53932ab2d149da7ea2d662a24c51a7ec315a4fd4ecd27e4ea46664c4a2a9acd162c328b3fa3c64d087f237162e545419712ae922aca7274ad95693998c335d31263ad294a2cfd62334b914553d865c5ae293655c59a47d4fac9fc5b5ae488a7669720b2b9aca344c94595a9e6b4794fe6e53cb5d1693358a95947d332c4b897ad7122aca4aa2a9acd29b318c8558ab4dd27332e29ac5643511165148a9454ee4a90cdd464dd3e28c5154e8ca4291988acd444f93751c945193f215c8a2a449d1454dd1b48c854ac5)
(br 94
(k 7 13 0x29b212343caf2ada8e9ec649f8821c47fba9a128b71566be4cd445fa57351354343f91b25465273326a11b0927325a8849a8cab2b6331f16a4d43fd451992ac49ca3284a4228c9f23890cde8e83b144698a26693316421af3523e5898b4d4f6322a51f172b13164b17)
(br 88
(k 8 12 0x12b4f462d149d917492f64ed4f6ceaea2d44a288755ed64f67e10f4f4ec43d151f352a24fda64e4abd4448ada5cd251b651514891735d479e93f9594f2848b4ee935923649946245492b3394794a2b29ea67394691522e4e66f3d699754e66a2628aa8a914ac3aa773962822d2272983712b2306e2752aeab0a33b91687145abd36a3250914092a268afd16d611651c54b522a494b29a9021dd2a914793d6aca2c7c56ccca2d1e7f19)
(k 8 16 0x3045192b210fe9111e439a6a10a34892a21c7150b64509b23fc7c3c91e285b223c59b1d0d9996b8fa4c28e4a53d714e642c50aa8c8ad244953f92624e6624e3e254b925638a85b227d8a24cd94ce828113336493609022b499aaca348855946479d49350a4a1fc932b2d98689527cab28cad8c94f908931273326ad9a08ab28ca124b3314625556d93169a8d01467fa6d463e628ad4f52b143490772347f48d442251a409220fe91a8d662a1275126aa89fc8aa361a2d423e2ead2242d6b31515a9312240898d166aa6b1632991353f91a24a939994d29b511473fc35258f931292acd149b89b881aba44793ba2f25272a6c858aa5))))
(br 100
(k 7 13 0x13526d1f0af27e629db146393a2555613ac5ad8acd7455cd6662ad332c4c5a3c6426e62aea5a4ee422b3433163f2508125536aa9634c426cc598db53ba495d90856aaaaed0d5f276a3a6ed22c69dce45f8bf628814855d4dcc6fa4c4a491b6d2c75f2629db16e25b563286a4cec3b97e1fd5a5f537319a943204c72742fc774595b4dae43f90732c98d0d369aaaeb315)
(br 94
(k 7 12 0x1430fea9054a87418fa349ea5a2bb7d98b149e88d2a69a44d3b4c66a26252cd49accd2614a9aab53951e3e4ec9dd358b210c54f95e314b10939998a5a48d58a3ec24d45496a57c7c57b146195eb110a2bd8a2bd2a5a89f35e6a939b8c524d8e2c51f23f092bd57190e2505313f9414c5522a49dcf5621fc8d272a950e3e4c58b25)
(k 8 15 0x8cc7c9b9599e87f26e622e491254a16c899aae3e31d1b15a50a3d2627cb32e58a24ca49fd3347c559424fb645993ec540cd41d4936090258d3b5652211e7524d424ee42928c58c8d947e8228533364c5a6a348f98a5253b2c65693ea3cc440a623153548d662a584639571f24e329911e4093ba389327747b29634c4a498c98cfc14349b1a765a53798a3e6a2c6b7aacafa5a5590361147adae4b4d4eb21cb37122b90e4812362466e931568da6f359289a926ac93ba3cdc56666a3d8632b109eaab316293d11e55d34629b3359089ccd49c9b2adb144e58a9ac7c6ba729dcf64aa5)))))))
(br 114
(br 133
(br 136
(k 8 15 0x1ae61cb430682565872f14e6ba9f33266a593b1af33af84d9af3b1af33ab8e3212a7978cd30c58b5c669872f293350c335e9230d934114e2aeab4d9af3ba7c942559230d4629e8db0d6a1874b28d7a21c9b14765b34c34ec4d49b32d9a61a774f55c6428d7a1af592b2895885ab0ca5868a7294bd10e4894ab1718588d35946461a6450aab570a16694a8489532d869da9e1fc952c5374715da7a8e3267e29e39b353b978912148b2d52a244b3a6d62a7162508b3b04918c83eb0441a44a12c6b2a4886b04bd1373b136c34495584a1c26ca5b3a1aaaa5d5629ca5232648cb84a761126b26d86ab2d44d89b50ac53b2b)
(br 160
(br 96
(k 7 14 0x11729d6d27a92a56496875953cc5882a96615461a544a3cf6ce29682a443590653b36871d1320ba40a9ce38e94f0cd8cd0d2b3aae471a9e38ca7a1a573b2da2444f63254a1e3a9daf44356a5591d256995c853d1eab2d44fae4ea49b0c4193e4954e29d4b2563a61a76c914e958c956549a1a3e4f60a5262a29254a6ca71521d48daca3e4ab1)
(br 100
(k 7 11 0x5e499d9c659364b54f0d17284a3a334a32b3334ee322e61b431864fc55a54a2aba86cbcb14b94f196c326e8e254cd2c5474bcb2aa258cfd4f2b0a329f16294cd474bd2e4b1a78b12e5871f053ac45895653b3429c6eb923ec3cb8a8a8cb123a61d8c6697261d3c2155658a3a5c98759d693b2e5a214eab4ec9dab2b930eab25)
(k 8 14 0xa914ab94ec53cbc5c8ad14652a449eae586153855b4548912a4a1a99733d5ec7c4ed2f1471f5ed0c132ad28c9e946b961955285435594729cb3a1d3d286a35ecac2ac9f28d7a0a1d1d1766986ab0a1b35565156146d86ad1674ed0d46d8626d56b514555d43a8a2a38e7abd4c826aa29eaf44d97a5aaad52122a8d6435d2d3d2b2a309925c479c6a1a7ca79e91f2774351af451ece868bda1aad73190875b491a0a8ca4b5953c91a3266499a4551aca9254c749dab448952528ea9dad4a3a4629f4748d32256874091d52ae55629e2b25ccf6868f8a795c74a794f15136565692b3515cc9562d1)))
(br 164
(k 7 11 0x5a95a11b48cd51d5c9594d582c31525c93560aac12b4ca448ed4586244ad30cb952c2413d6096b1d4ec4f68e56532b95585cc252d0faa196a5cc754a24a95a6ca514b3b1472963ab958b442acae8691629cab3e92b4d9194ad252cf1d9d895c750d5291949492a6d2b47d8629c975d56711d43468c9522244f35907729c97518f34b05392e793464ab129e9d89186cbd72c9)
(br 168
(k 8 13 0x53cb3d14a7cbc5c94e55ab228d7a2ad3f4ee3a324872542a5925a57aa318759a2cac2acbd95a5f4328aa1a5f2523a30e9a5ac8fa5e95a9455a4d7a30eb33d09d4c95a28d4b4f486a8a8ed6572678a5a7ac12864792351e7eb9047ccd2360c145151d417024cd23246a3c75059f8b947a655650c84a9e5beb24d0a395a7696e04538a1a8d4b5cdac6c546998c5aacb9586ae136a92c2ab19aacae68b3f649331474fece871334ee0a5c565b3a8cb0ade71d2c2e2b9516d691cf57b19099465092bea7a7e4ce8f1d2b46c57b27b572aea3cce3a9db04448ea40886d653252ae5561434963a9daac538eea3a9624aab97ae59211f95a862e5599ec75151728ec9562d1)
(br 132
(k 7 11 0x171a28b8e5ca597c7cab8bd1925ed3d4e30cab4d85ea1cb8ac250a8e8a2c2bd5365f250ab146bd928ab26ca79d92597d0cae8ab496aa4bca3284b2d868a2a428543ab93b53c9ba3aacc3accac4c9252b4a9dad4724d7a30d4a19e9928e49af6c217282aac56972a5688a514a4be0a1ccaba6af5433d)
(k 8 13 0xa9122b52b41234546c46e6aad122a34c93d25630495a463b5929eada7a51ab3355cb0c23e8112691136a95182055260c742455260ced4e27c5399b4b2862cf594b4ee132912054ea38914ba8d72c90a35c94b28ec24142a5ae5c9874b1455c986a34088ea7661d2d3d608929915868b4b1525ccf423e8e4388f4ba8d22bd20a5192a45ca711e53a56574348b48823cea309129eb04a94389ea87595844d5255391d4d59691011691a1cd532ad27a29c831f6b228eaba7f439ab059a1ad0d0d72b29e8f6184ad2359091a1cd455d9221d3d608c15ac74204916492b1f543608a1a9c8768ceca7a56c34d85190e7d28e9fa9c439472b1064d91f4f13f9a935a3a2e3369651d359e89751d0d72ab))))))
(br 130
(br 88
(br 152
(k 8 15 0xab54d4515655ea6a2a6c57cd4a9a8a87a2654e2b432b650857a447f538952fcba95f35055afe9a7fa88672ae5a491b6a6b17266bf13ea78e6934d8bf23aa722a8ea6e86c926645eda58d4b55da614f56d5336d8d4b9a913266abc5e8629d3522e9b22f4322a6798b13687a2f75475c7612868f14e2bb168ea6753b49430bda86e38ea669b649e497a764e956a9923a2871e6c87a2a8fdbc7195a93276adafe6a4d50f4552328ab2e2575a88a9c551d23a932fd360ad55aa71547687491865f96955d45698a32cb574cea244c479571d1ae5155e52c5e873923e9187713a4a95caf247492484395caf34251565c595e99a3b9d23a91dd4e22ad6513a4a91c9bc8c8ea4687d3c26cca5292a3531ad2a8a147b1a5e4727d4fce895b29a5a49269a54cab4dd824dd1d1371748e72a9)
(k 7 11 0x47d4345499a3ea1a6f45152515133d2664ce9aa895f11264d444ccd66f112a24ee864ec36abc56a967a9b9920d64f8a59d99c97e1446a6b6f2fe234909b2bd1d4c93d4dd52476925262223e9ba64a960d0452a6e156b4aae99cf537608a128b3750d9339))
(br 96
(k 7 12 0x4695ec3047a46324651aab0ababa1e2ad2254c53e8e4653550e2eab998c98fa4c9c8918c855a4e668fa244f89f21e8e9788146d379d8af21d7a0a7d1d374ed324c499a7b1d4ed2243c6448cd4267312871da393d50d319da6d56a7)
(br 100
(br 143
(k 6 9 0x50ca28c39ac64b293a2763215e715366b312f2b293a8ca865e4999ad2425ea6a2a6e26ecb22d0a48cc34c92f14e71d149dc484ecc5431867f4d69b51)
(br 153
(k 7 11 0x54a7456d798c9714e686156a2d0c4ea6e631725e9d9864c5434662e2a4ef6731689a9e619434c62e274bf30cef570af6588a99d172a4af4dd1c2769b9893b8ca9c1371755953555494e62a15f1950c45d5661a6c50aa53a2ad4f37)
(k 8 14 0x1434d44c5651c92f3089ccc53aa903a93b314dd6f8b93113f3b8c9438eaac8ca7259662bd02153b31263494e5524e6322deb2ab7314e68629f792628ca936f56e6acf272107534666229f3b8e93514b98c3d110ff1d9793514b878ab8ea47314648ca5e9cd0d9f5126a8c8bd2329a936ab26a8c9369d26a62539a8d4e62122bd0cd19d2e90a912a69b98aacafa1824586a329c48af4262669fea2244cda1a6a4daac2249d29d2229d46af9bc544c92a44a869a89cc651b4bd524c57a294af6591d236a915f154d84c66e63c8b9dc64979319b8a59ca7743233352f497a368eaa49babd4f47)))
(br 104
(k 7 13 0x398fa2347548acc435522a50d5163228b4b22e86af2b68da7a1369399899aa4a58f69d9c49dd0d5e08d678ea3f9267751d3729d66262692654956a9445e869fa762ce5e4666e15e59cc59e4bccf15a59d1d4e50c3489b4892a50cc4a1937378a82959e2662a53b2c979092949b4ee8e9bacc53afe7a454a7474a51529b28e8ba6eaf11749a2abf14e2f74f26d3ba3a6eb32629dab666ab)
(br 136
(k 7 13 0x30c1d446d46322c8d2ab22657815e4fcde33336190913b99c65569d1666794e99a9499af42f66e17e9d232bd48a241669d99937275564cd4a4cd194dd7a9915e26c9bcd5564e4cf4cc9994f374c57aa1)
(k 8 12 0xad1c45ed841871f52861c7d3a1c481568512057b511518f88d678c3558a8936c34e8b323ec323e1c67abf5293d23446a4c8aa3e7f0fe895ea441465995b518f937558cb2ccc3528892a31f29d7a992826589157931504915993b47d3d122af28e9bacd4a4dc2fe2e8dcf5564f498937a8a831f0878fa36a75eaa4a891a5995e2ccaf5289eb2ccf5592347c9ba5e8f94f4357c9caa48d5ea844089d2b4bda89611128528247d8633d1aad038accad6791f1c4ad61a7522133599411c49151a74a09331fc8da4d22ad23a578fe5448144871204914994ebd141544c248861244814e8cd30c811869156aad322444890ead141a2a6648abc489b14e6a2245419e89144af44f6622fcbd9d99e2f52618d3f4eaad5319))))))
(br 145
(br 100
(k 8 13 0x3144392a51d471910e8baaf2526aa898a4cd3b3115e106a32555615e5ca74939985ca8d8a2ad6307055a74939985150daba0ea32a58a2a33158afc2a68231692212a0a06a617f5751c5e8913355257962652068a504a8a32466636f21298d4c84a4a8cd153a22caf0af3d90ea325ea5b0d731f1622e4ab838adc34618aba7a776f19e6296345ab8c518a4e9576f20eb915e5598665d168f2b14657cfe28d1a29e9d99aa31477b14357a8a6a0cd8caa2469529d9988b2aa9c95bb888b4ae9e27f51ac951a28799d897ab2772fe62a36288b0f6a38f81dcbf98951a09599cc9462c456337)
(br 94
(k 7 14 0x11d030ef6abd8d3b5662a62d45494a8cf63a60ce492a5631416da6d658623d5eb19bc445c93945ccf589594e454b041c5254e562b98ea233124a95a624bd4b234449263f946a908ea24935f946a5d463e57cbd946236af518a892a8a9126f512b2a14c58b09112455725494628c7924d1533eb208f2068a8db3c8db16963144999ea90b946d22a0aa2993067b19)
(br 88
(k 7 9 0xaca7628c9aa764a4f5258e88d60ce44ed7255862d6d335464b310479672598b3c4de2a2ce8e51c6b99b5f3f95346ca4ab33762855c1d2514daca7245693374692b2a72508a929129ca922b34d4ccdea311)
(k 8 13 0x69224acd353b45c46c544deb24689d8c89da8ccc4ed1d6291d2963e08bb153b11474a544c24146c59b851b165612f52ea31f04fe6f1151b161215acd11f66a8c8fd2c56d22408b3a88ab8a9454de67591595ad1b48a82a8cf6329912240a72528989024cc666a27d5751c4394a4e5331f273158e93d05fc65393ac549a94a9da0ae48c91a44926c1145a88a998854d44a5a463a4bc98d2e9a1436d28e5092351087a5a5e51aa6822a48924a91284812a2b695341ac897c345995f1d2644c94138d441dd4759a35a256d5f12b5bd3a86a36c510da3aaf51888af23a2ca9d46e2291224348915053546902a919a3455e41d0e2aca5ab266d156f436ae5451129f4113f86adea2d668e515598ba6632cf))))
(br 139
(br 97
(k 8 15 0x9aa3c9aa74b6aaa274acb169a2c66b370c926d35adc94ac93526c9289ea669bb49e462a6a4552513a794dd65621269b60897cd559494629371d5c89d27caf28f3522aa38bac551d99a6d9331058d64998889b4d5824d49b4951d305724d525266a3cdd1f64d043067a2e4c13266247d3d4de2a4c4a38c599cde2247c60cf64b3915556d479b89b3166209b48a64a59e94b234c58fc243289bad5022451e24531a295b56448d2d3d5c847a8b33499452ac48a3d9e51d5b33d3d093b2a6a514af2b4ab4c8ab2bd925cccd3a28a5cd2c3fd6e3f19)
(br 103
(k 7 10 0x244af156589a31d26aa19a2565632515e589928aa4b3908ed0da22871d4959341097898af6284e91f13193314966b1118a44d1a2635727a89d141767a97a26911fd530911e2647d11d4ca456a13e459f425e8a4083dc4d1e91549355047311a6692a9d579355055a50ccd1329aa833d12266a555719)
(br 100
(k 8 14 0x1194dc8da777910e62d6c24c9ba2d624ec5424e962c49d45c7c13a6f24d3733109136c52755247c9d52b2c4dc9d368659129d4888313a274de49a6e6632c8b56c24e333351e8aaf11356596222b14d9373355923ab1458cd5d5599d854c6450963392ab41c18cb2ae9ba6c9ba2c9bceede495192f4b9222b125aa592a58b16b62e4c5222b1a381cd373147444945498b94ec666650ca1937311439dc9422d6297cde2a9f1418ca3a5d5915664a1228ecc492aa492a6e7f10e4ac649796335b7858da45b2444bcb1336867f24a9b8834756d989414e48e957286b331a1a6ca1a6f358a88ea6d3b21c9ba5498a6f15282b0a62476869bac68e50d372da8aa3a54941476873117e4a94127d3a49c6666ab)
(k 8 13 0x3349acec62871a3c9d586671332ec2ada4d4a68a19ada4f25e54d448d726aa0b34914ca722c2c557c62db5414e54daccdc344c12fd3618268d1caeadb3308a9b5754cd37693c8304bfb48fe1b5333ca6cc5ac899a6c57b16733108918b5971ab72516251e2a92854c758223ac1a09590e256cd45593f1d2b3251614e5724791f56e4a23e2ab1152c1988ad9594e6671322aa391a9a98b3b0f29ccc6222449da1d3d131445229f10e4c522a913e990ab99a4c2455e5849110a9ccc55224532c50a95f9315167aa5c7e322c24293288a44a12cb3112623d8a4f5314dcfe46c544794298893a0c7e12bd))))
(br 151
(br 136
(k 8 14 0x559665eb8d152af330b114ecfb793116248912cfb292b4de2a32d670ab2755e61cad37a3b4c5256f595624e5254de2a57e662f50d4dcd3a3a345089327c4ea36691d48148932212448d2469029115544d664dd4699618bf1479babc49a9d924c5835bd3351c4c5398aadea3cdd7a51c8154d1b0c689cdd62c526e6189bacca1554f213a7199e29e8f311312be2a53d135893aa1186a7b155564a7229f2b4dd325b45899ea3acb312674fa4cd42c59a2c55e51d4a585021427f22464b8ca70973fa6acf09a31a7eb1558a5324c327e52ac53a2ee8715f6755c71d85532aa9d89858b8d531629d29e84967acb5a9faaaab928899ac9751c13e732058a4ecaac553ac319659986579c630caf6294ebd19a4d62652ac66f51)
(k 8 16 0x5e95657cc45653998ac4d115ea4a822dea3aa6622873168c346891f544d12c663251455448d5795124ca3549562a55f544c952898c6c489cc5468a92a057a45459e8b1317b25ac9655dd1b27aa8c9413aa9a5c7e9a21b2b1a6a888728d531fa0c241fd43a48b15143e94aaba8855ac66224d5911b2ad674729612344a3d84a297229d5692a3e4ad4f4951f1574368d44628c1868b98fce4162c5b28cf162c5b78b13063e21d772bd4fa393f344bbaceabe249751ea3491524355346d9e50c51b14a99d90f52e9a052d46d27f162a955cc5922c2b8a44811565c902afa975114a294a329d0e565474d4a5559472953e04f9c6a2629536943d4b648a7545432a582161a3ae5592a5633123e9e96952e63395e92517e59d857123f51122a891f64d242cd1f5c983392b2a4a726099247cc512e5194ab15ccc5871d))
(br 136
(br 88
(br 168
(k 7 13 0x585494e4585498ecd533266b7ac255cb44ec43d1dc64fd571c6b7a2ab1d9c9facc57936a155899143594ecac5bd3b51d8618d3f4d62a2b264a724cb0c9f142ab96cdc4091e4e94f55d614dc9d9d93b4f94f2048f2759e4fd2da9c4c89a9e8e953ac94f15f5927f1d44a9325)
(br 154
(k 7 14 0x2cc96a7ca6b0c31a4c8726e98aaca990718737a3907679259985926e89a3c9bacc9da2652a849d97a67cc6d2791134dcd65bc930ab54ede33926a72fe620e7534dd1b6284ececab50b242674f4fe2695ce4a7ab64fd4f899694e65619cbcdbd2d9ba642848f559694cc99e0cb6a6252dd54b338988cd33d42792636b2be67e5c98a6e8f1c69999ea5b79254993b2ad7f49)
(br 70
(k 6 12 0x57dbc5799d591154ed474cca3c6e6e13b338993392b0c8a87193b2ba3a1c4ce264553392a4c2929ccad254de2a1672b4de8e57e66ab)
(k 8 15 0xabced532ae226de4c6cacf2762049d46d9f5b27e27e6f152622255911349958c327e6f4706d16c98a44a355c59e0cabdbd5b9d89f2eec31864fa362cd3128556525594e53b3b143538a9774ed532a69ddb4495264dd3e55d7e661572d4cc53edea993bb69a7311314b53e4ec996186d5d4a1505573709d439312cca155cae8e9b08b5794f3993b4cca4cc52240a3647840d4c26e7ea3c6c92a3cac8add3559bbaa69d89b2cc8fa3cdd8623c2f4999bb0c56ec656539bea2aa4cecf651c96cec39d4c44a0498a4a89a3c566a64b68e4b5259dcdd3e25a99c4c534d264cc4408abced537191f2549b142ae66a993708f55db68e33c2ad1b2765630e6f47698d725627e6ecd44ebe51cbd1a651edf4d264cf1139ba7c8da4d8a7f))))
(br 94
(k 8 13 0x2ad5326a9b8c5a7aaf3b12d4c69e27d5343e969b8abc649baaec5147359dde455e764eca0a048f46d9f6f1424491e8d85de6ec34ec5197f536289f54c5794b3b71d6c5de6eaf8819d925a989baaf3b7194f55c8123d9f510915f93b4aeb24ed3f4ac579873751c548c8e395a6238c71a1eb21c691156af30c4c5c64648d53a1c475c679a592d13b2053248c64489433108771cac8a94f3751d1c3da8214e7b9d85794a48d2d3e408cf30d4747a6e4c6a617f4b28d5733)
(br 97
(k 8 15 0xa35c4275473b073234852754657d345353b518514ee12892629f851234b526e4ba8eaf3193556d479d8893256556c49d1e9a9121a55e264a8566b6a3a556a435394753528e9ca1a4ecac564cd9ba1b2d51a648ca2655c59d1e5614795a6512166ab07959a269d46c9aa3d22cf1222acaba76564fca8d3d579284eaacaf156bf2544693a3249d4489d489354ca8e6f1522a49823cdd4719d3a0b323d3b192af1328f2b1468a95944d3b374c8af18c54e6e6ba8eabd353b264cf4545668e2af194d4ae22644f073751cce9d13a934898333)
(k 8 13 0x4cc579822bea69f097af9539b89b0af50a63358a95f474a9d3d3199aac4c5194d5561577b306badb48d143358a8e3ad8ab2eb15a88af29c539ec9f6284fa7453aae673b08dc75314eca16093331499a744fcdd5e16c9155ca5ccc9da6255d4e99c644cd15669467f262a59473555d1c4ca3a8491b488a5226990fe38a844ee62958792966649471cc5134e91347a36915989aced3327699d7c48933a8a6b4f1124652b369195192299d1c3694699c348c8a19a9473688ca6b5d4c5479988ca6b5d51d3148a755e0d657d2c2659a2743ea64895793124acd275231928e519fc5995e15ecda594735558af1133fd7c5794aa10972caada1e265794a9907953d1d4ee9618a8ccc51dac847c1c49a1c9789a456acf))))
(br 97
(k 8 14 0x204a08c524d1f4893347d034516b0d2ac54ee696953b4ab25369254d1b2ae72b12a2a3826d1e55ce41ec9b47a1a9399a2a8fb0451d2251ea20915192f6b51e3e54d470eb152a6a393351e76c528e3895151d3bba947b0a4ab19891f23f15a09514c5152ae9f93f1749fd65472967a9294729662b10c54d4a5b585ed2e8f1f9cae48aa3e5451547d2e25662d451f0cf33b388aa668fae48fd14abab92b28a5cc7e8ec91455c4919f93fab92ba38892459e4ae2a17214bb15bc934c993511925cd04812562e67a92a463f09)
(br 94
(k 8 13 0x5444d51e9109112f51306be9f145498c19e9612e4f2244b92bd4610f53a04913050f4705994ec17189f5c88124551a2cecb393da390e4994eab1525891b4fd57558e327f1b14eab10e29d564fae67624aa95a5591564fae4b9ad2a5b2454b06a621c29d9229c9360b8c589828f19254962ab1835317555d614388558556296714fae68f311565453228e7154531648a38c36127627c87a3cc451a66abd45721573556445aced093d50ec2a8d1c28c93388ea2ad53315893b2776146ca3a675316243aad8339038e7a998c95754d194e454a329c94f4653955d1c52cec9aa8e52a7d7247d79185151679594b8fa8751649474ed3d14e870875593e53966b160d049e94710e61a88b92a68227c47b3c8924ca39271f10a4cc552247c51c550309)
(br 100
(br 157
(k 7 13 0xe6a2a8c8b0a76283ea9ca57185f90271a5c40a9ea644d4950d25a28a7a8ea78da4c57862c1c719dc4b57297518abd9c4bcad4e7b23219ea391ece2bcd6182a73e8b138ccf14b4da9e6287098a86b1718e62c4a740889b147d226a7cc489d0d729f0ce4392ea399e99821c8f6719b794c54e4cd524cc55e0e92a566b2667d133ba8b1a5cc5365e5319a8bda8a518a5abdd44d952abd9e86ab)
(k 8 13 0x244a2a36a92a6296651ce8aaf06b4b8a5d154646c7345ac4a5a3667c45a5c814c51ba9a4c8694ba293f20eabd0cabccebe4347d50d31a9a7cafa5626d359f94323654d57a1a7f6513553aaf6f678b133c9a99e58cfc55d9ea9d0ea24acb5931a996725d57afd0e2a27ea729e26d4f5799aac868539950da2a362568d88d4d5c6a7086b04fa98a6ccb1624c51f5ca8ca2972af4388394f6b2637b2634b4f871a0e2be3f4b29a43a6d1b499392832b4649aa337923295ace29d0e4a9f49594f26e670d1334a94f2bd461b55758d0c5388755ea229c9b589538acc55747))
(k 8 12 0x98c349caac559a457a344395e5cd47186a22d4e215e5ad14ab27e9aa668f48848ad68299282528953e869294558d23ac648c9fc3e875488a344d4b435a8a52ee7712652a9c23d235713d4894b4759834d65490691d52a494ab5152251ca8a8a868e533192a42a6722a68228ea34cd45a89c55ed12a21c55e51d0e1cc8f46d4a2455346c8da8ea9a3ca3a6aab98ac44895124552558892a4991a252a8a55a455e29ca2d9c9fa77571524c87948d1d6709))))))))))
(br 133
(br 82
(br 136
(k 7 12 0x12f29e9794f4bc4893f579dc9496972848c52859a534ab9593576a59d57c5d546c9f4c512ea19dcaca58b92fcb12ac4ea9c97a793b2ba9d3665e2c45caac96af68f3130aac9562acb166855a85094ed31ae97923d5525ea1a885eae65b3d)
(k 8 16 0x1515044bd3f8f9436cd145254192cec54897c7cc5c96a25449da29512a2a968866aa5512934558cc451cad14251ea34515aa3d046297e5699e21d573d8f89fdac5fd354307b244c959541b58ad51e9b1f46e6252d430c8a4676246875f2aa4c5512452e1fc915154f4f102574d148943a8d5e4a15b1f4965a1d44b94f3b15da0a8a9913db28c5ac975a0b3c4fd4e4b94143aaca8b5657092aaa68ab9e90227a953452212a68a4495a6ad9ac8ab1229da7a95a546399a2b4bd31d22d113592a8695b66a224ab5a866c9929117e6598e649b3511b2b12a26c96a96b46922d450d57090875597a58b64aaa3e335094b686c9a092d1514896ad117a1165ea1d56d916a1e4b596ae427db24889f1dca725d6a96ac6631d29e2a44ca768a8ea9214f3f53d479895127ea3cc5a30d))
(br 77
(br 85
(k 8 15 0x4d49aa5b434f454c949293f9a9474fe5b192329e8abd0e4a51d3f96c244b89ea6b43a79432872d16a60cf46092e5acd68e242a2d0c92d4e2e3052d4d67f1d042c741748930a231914b4beab2564848c742e93f194f5256694724a912b4928d9a1c7582464a3a6b1d5acec22f25117bcacf3d359172233daa935182a8a7e51e5b1d1224b4eb1928f09a1942b91054364220c998c858a0aa5a42969b45ca1d3d8e8854d5558884fa9c8725d7713ebba3b432ce2a31d456ef3b0b4d8d518ea2347a79470c127622a71a2aaa1e5e4751923347162971614ed43b392da5a5ea79f8990aa4ec14a1c74a1c644392e4febc64899609254bd725f11d4152f2f90e424c94fe5c60a3e2f31)
(k 8 15 0x9891751cc64c4f624a989ed464ed4b4bd4724297c5c774fae484a0a31ca38e8ab91c5193e6b2aea784635d564a22e9f28e62ad28290a32848a32447b50662174a327e76a911d20d7790ad2a293b4c68e9fa1e03f4b2630f20d3e28e9743c97a0cf64bc988fb8711d868fa5447598d2c98a0c266630f49a9c929259d8d10914fc5d2109f54aa325988506b2a2c952d0f29fcd4182649f54353943314c94fcec50d3eb9048a654e52c75244c95191721ca74fcc6324f5254ecb918a29e6a29e4b318894719c8ba3c7709560a1c4d4b5a1a7a1e4ce22c9119ab58b87919a8b43a7c1212d6834f12e5ad1d3fa1890c15354943cad66226a92b04faa7097378f61e52d43a8e3ab10de1ed2e12e7b3b829f1d1d68650ae50ed5))
(br 92
(br 136
(k 8 13 0x7d282a3d9ca4b149693b9aa84b192f2a29ad5d479d8c4902a721c9751e9f552969798b3594b4ed353e8976294b2af3b2eeab8bf5654e4bd3eab252ce62c644eeae29c9731d5751caba8e6bbc9853545d1aa732aeafa8f7b12e90a3697a8f4f596ce1476b6284f933854b5592f4d525eb3aaea3aaeaa2b2a7dac5893e7929e5e9aa55d55433d29658c60d2e5e52c58963555568725e9e0faacd8c4f98eaadbc5ecb68f31)
(br 132
(k 7 12 0x40d04116995f93b15d2152d2e4c5252774355ca5cfd475382b9d495a76516629925a7b51883276a34854b4fb244c8ad256994b93b1ec752569925a548fe8751b544fdaaa09214fc53d5d1725d9210f1d505025544b51dbaa8c64a3aa0c854b4f68eab)
(br 140
(k 7 11 0x27ea723a9709aafd322647525a45a1d46d50a2afd321f5434c54e2049f9169927e7551b2498a764c879277570be9dd1c96a1d4627f3153af44385fc3c914b82448e399128725d4650d3153ac44c8e64393f9d9632869f9cc9fced9252c29e8698cf57a514c526a7d0474392e53d0c9a93fa2cc5629f09e8dec62449fc5ca725ca1d1cbe25c7512e9114e9f9d89120c4c51696a7d0eab)
(br 142
(k 8 15 0x2ab4722e4d69e55561a3d0c2acb1a3cf421c96d1d464852d5399e29c9928d92242c927aa5af53e4fc25e9e9f88bd0a04c92aa9fcd4b78fa96921306c2a1d1d5613f4729e1d59a25db335132c5495633113e4c99226a754f556589474aca5d0e424d4b16cd6451e8628e5398f434f5256893b132cf26a638854fd4e2168ebd1a2aaa7eab2c66227cb12adb351048d4521243454b592087b3a8ea36a8a8c95612b264a6aa3d0d564843ccb4d958d244552d484916489924248a7ca3a9c9fa5aa35e95914e8bb42aca053522ec927ab0963a1d1d561b28b1cca3494909476ccd492d156341)
(k 7 11 0x262bd5042f4d10e292df4a7a7f65988ab62565a48a7d544894fb4a9331262b195558c9755e9f43a0b24a4aa255521546fa1477d484bed457a6a93f13251af42f66351526ca53c58d559d8c9a7d0c569922aeab31a0a042ea42c849293242d259255452662993255650d496ad6415759b194936656324bd2ac649566cd645e992bfc8549506862ad215067b35)))))
(br 132
(br 85
(k 8 15 0x13f15acfaeeb1d0ca1ced57256a1aae55e7ea72aa53d065094e2158258d4f4ed5b4714e2a4a3b44a398c8f2ae29d57c5aef3f2f93f55d4727aa597f63263771b9314ad571929713d6099347a78ad14e50b24bf9d9a4b1a9e92a629d94658d4f49451cad3baca9654475908a34f52165921608a1a77175fa441b84c91ca88ea5d2f89727ea79d925334954869e27e5f12eabd3d9655d4b11321609314ad3f45d7e7d20aa088d26311296aca7a204a910e0453a9e3710255e9e44a3d8212a82d6481445962a4371594469eafa2f5523d7e87)
(k 7 13 0x7f22c975f89363aa4459260de9724cd239ab43b91f25c9d9dd2212e735687720a4ae8a92a4552a3054cee6218fb8c953ba185769e56093a1a8b254aeae4b411f0e18d2ea5cee8e28a6324e7ea70691f52b0a36498a91548911cca30e68f29cb59028756b3c29e4c4d225ca739b255a14f4b906c954a7c6782350ebf56848a5ca92b546d5))
(br 72
(br 142
(k 8 14 0x792767725cd528a2a8f211c8f31e8e1e48b43af44cad4a3926679aaad0c730592a727e9294729c8ba8e37b189fa5ca9a7f1727b472f9771821b59288a9c64a5c9ed1e9e05d2d489499931716a971929fa9c60a7a6ad1e762b244d452145445b651106e455a24451ec143aac43921a3a2e45c875594e5aa7c324a6cc6a22a2c92b54d50e4228695a7b21628c6da4cd0ee4392ed914f519285267a95c85aa31a6aa0b51062d267b214a9410a7c96d3312b20d2c146e92448f3215a9492f4954844ae9290b24a49475eb668ab1)
(k 8 14 0x31c443b9824ad255391954b24a1a4a4941d59321869514862a1325f21c92cee324ac9545453c9622ab12590a82276c5514b52b23cc963249622b115aa0827d6b194ca220be9d9dc9fa5cc125ea384ca4d7e60a9c62925a8a1a8caa59245cc71465093e870a3cf5524f88751c644855221d46508c523ca14fc14438a331c9fa3c345093f115e897a9c971934110ebd12f648d9aca642a2679472f22e90d0c5392f2564c1424ac92654ea392e43c343694d4185f4ed331910e554aaa9c95aaa8725e9ea3c455604ba66bab529a4cd14164a9668a4b4c569e48b908a9325492668a10549266a3054456331))
(br 67
(k 8 14 0x484ad08fa666214f2b2b2a38999aa7e3227c3692b4ccd41e53f2588ac48c9520ce3acac832b5a22b52b1b88cac4a926846b66aaab19e6a85a582878a5a429eb068ebd53822d32544494fa419e48b6caf451db2ad51851d356caf4ad4f8ad10a468a32355ad91b2b486d365216889325c6e14b4f66a42d1ca72ca44c5d1ec155949292449b4acac25694f51d695267a28d4956686959e452c49b493150549464da29e1e4ac2252b4956642c12629d8ea5664a28ea79aa8acd09728cda2b27525582668a3a8d3513e753ccb424e9e6588b25d560fb5122c7951879334cb4fb65631d)
(br 142
(k 7 11 0x5452d1dd464c48b98ea3d055a4ecc12b50f1329dd1d3f53b249d8a997c2fd8d3b8b856e944acbe6d1833da38c91334728a5acfd4eab09f8b8a7a769fa38a33b89959c414f245933312b287a8e9fd0d4eb104ed7e25a90b4cee935892136489264b513b1ce2eb14f9473443ca641cceeb15193b26290c5c6090a5ad1c64a5d564b4991256492155b0436a1e9695928ea2c656a3255950d2b90ac54e7d)
(k 8 14 0x45c6b2a48322e54a2c932a29693b3b95a232571dd52a3102509064555a9f27e4bd474fc98e7d8b2f8991d6c62a73122b4113311a79251332b50c4cb04ad399470c63d88f8727e49afc98a4b4b9da9c5495a45946153211524cc651153b3c379154662e5393f2b555233471b9554acaa95b172562665e9fa9c419164688b2ba2e53898c66ee43519446c7472f8c94444a9263727eaaa564fd5c5059288a9c8693188d1e9e4fd5727eaa95a4fc5c8ca23470ea4690a10ac12d4f6a79daac22e86a8a8229c4faa4459e427e2e8fa666221e932aca30899d8890f277ab93ba3a7c23676414754ca9e3213b53d3f4713e7711a133319a88d92a9e22b1))))))))
(br 139
(br 94
(br 82
(k 5 8 0x1395053106c9a2919c9392d52d98a831d26a968792467311)
(k 8 13 0x2b2d9304c91fcc50ab27d922a5630532a41545b48b167882ce67b19058ce58b1124268982588b12d52a2cd321b2b14844ccc53e2c490b04c95584651e2fd26b111e49ad4498f645a369dacc649b24e5a6324fe1b42fa773d8c8d94651aab12619d3f1e48b6c93146532485929f4892131ccb11e4989d9e57eb1182459a65a53d8ca6a51d354688d59448ce4893faac324993892258a7d0f1d1525086b1527b1528b4f8b1126ad28445a7ce618e5f9968f17e65a2c9f8889eda6484f2223395152145a7d224e4ad2848caa4699069f43c4c2cb6b3268662a6a32535a289f4d676116ada769f2644590aabac899038d0ca1aaa7f27eaacd51646aac98890a636b458f6245569da7e3a2a456535325164d496974f69da7c99116549454952227b6b4fd0aab8c84c4f625b379d9169f07b4f91659a849ca6442a7698aae22b9))
(br 88
(br 136
(k 8 12 0x4dcc926643d1c9aa5a978b32acbd956ada7e6f6312254d579c86b2aea9ac69c9ec3c9229b22d3f1309b4f852c3d6348a8e4e626295255cd64558aed8d22484d92a72d0d99badeadd8cc94f919526722cc62a7c648ea4893e9b25ab92968f3b1224e60a2ba919289f2454a415658c94962947324a3b6455db2aea74c19a86d244a6c3c4fa7aa69979ad1cc91924e9235d26a48a8e64b044fcb4ae8c5a4ce53731)
(br 142
(k 7 12 0x4b545136b52869a94a2e54347d3da3ce45163268d2451d834127a2e686a4c848c8792654998846d05496c9311e4d99c8913668a4cc9ca933190c144c6c68988f27c8b399474d676cf07312287122bf33d164ed1b33d2e46d3b498914d8914eccb03c9bd0f48a6c9fa8624596246d68b4f8871233b10e9dd0d351224ba6d56c9)
(k 8 13 0x14950436673130c9a4a264e54b45147a1a6e51d254dd364dc9b29692a08a59ccec26d3526743b489b6495726b812da3256ba18ad9ada692136a1aa74724cb4cd53213f4cd3e7733d5319226e1e1f4a54f923695482b5963988b4fa6c3993e919094913e9927521136c6a7ea913691a28649269b12664a4451d334f552a59ccc43a84c9bd4724d3e2652228f3b6789f2259224c3268a3e90f3919267a44658f645a7e2627c91324a389126a9f8289f64cec414c94fc4d364e4409269f17e9128e899971e522cf28a678cd2449b3bb26621167344c4b9573b09f3cb544b89f9d89f4593655b257319)))
(br 85
(br 100
(k 8 16 0x11541d250a0c7d224389f3e87d2559a184d92263a275755166211345495731927e6083e9bc6720a9f2591f1731551cbe1731551e7641466866d05595cc5468982a2ac2aca624ce831d494e22946449f6688b5cc543099e218ceba9171d09f98a73093f97951c4fd3349522a0c753b4c44ab34b98cd0c4892f52a324b45fa426127612a925e5ee822547d4f8871f63a1fc8b25d724451d52cd44dd2513b318289f8c8872263a13f110fab3a63190c244c76de244972749098c9792134844d0e3a81109488874850a9f2a688a562a4c4c12335d2328ed0e8e4ed4513f306871d20a3052d90cc6669b)
(k 8 15 0xbfaaf431334be2250d538e93313d5cd0d534bf165f242484954bcbe464954852f1bddc8ea128892a4751197d8c469529aa32a196a5688c9ac7b25b214bc96cf5733b141909435f9191215fc268a21291304609bc8c825e2c97ddd6321e876b27b472949093260cd63a2869289f9bc84445195c8c18e94b3d4bc43afe76d5142273092949b5492e5dc9b21d0a4253a27426682a4a4226612cd56854942cd1f4a1a32849192d29ed0e6227ea2d0c8d334ad2663a911452ea72a50a2a1365175a29b047a44a96882e99c48a3c50db284d949f66ced6626438a44d91224853b4dd3d84a228d13227523194d4849162467227f0941aa57f05))
(br 82
(k 7 12 0x13928a2baa69793f3113b4f966d915a1cd66d12769c8912b45496656a7e6e1ed535049f98891276d32a59e2629b2735f28a9689f98b149ca62a0d0d922fdab09068cf6126c8b9679aa2445fd04a4a6b3164c746ca123649d246724bd9e44c954bd926a891324d55f8cf5c93b4c446d3b69a6acf3556711)
(br 106
(k 7 11 0x2ae3790e9b08b245195c95a5aa7c21d3626d520de43afd5a4dcaaa5b21242a9242ad4f93927d6709232324ad11abf2ce122425fc244c93e4dc65734517e5a91b25c8f22d5a26495598b92447b22d3e2b4b527c4f8f6b34dc745693d67955284a92d4874d91e18c8f15a875f88488f2563a57067a3a728e9ed664852f4f45996ad32128e8f6970fa2d4a95c8b548cdd3f3b)
(br 103
(k 7 12 0xcd0f2914cc6441943878735ad5b3d93d2351950c7b9d846899236766b0f223b3b54e267b46d2e45ae444d222267d2e49c9a64ee7e2e516918c93d4fc48ce44bb25412768d26612a90e648a122768dae446a452e1ad3b4f846c251ead1a6379633d9434fca38df6b4593d4fd4750e361cd63ad84c952469478ca878713d16f161decea1b4e76b3)
(k 8 14 0x1434d49b2be9b90644d2e26c4197d1f43846a6a8ca1c3190645a657eb90505169d91d38909474febf32e8650465c766a10f1d1375fc251a0eb21263132630521c50d313190ecb4dab44599a439224bd364e555254bc93aacd142b91aa0afc4d88322caecb8485728b4113b5f9968d8caa4243458c9214be8619a96a127f1cc4266e87a44794d86326c9707931913358911e537379d9375648a9132113a44c4d161169dd0c8d17282a3b350732146b09656ea67f24e2a9b56889a76c5274488c54dc64bc93944d2162866cc5414ec25529f)))))))
(br 151
(br 136
(br 168
(k 8 16 0xb35398f4b524244c157d1c489674394a282a5c84d90b1bed5c5e99ec75c9694855f4f1724c8a164962cd2bab6b0b590a3469a6538bd3258e1a755abcecb684feb45a4a3579735509faaa5aa59d896a9464962cd1624f8a555556b9156afa7ab33714b32cbba1cc72aa59a9e3a364abe2c52accc517126cab52d7257d569e0f2b9474318f2af0ab59a96b3252ce46d662bc1aa4d1e57a67ae75a53d8731d57b593534c46d9c589325c9b2c50ee6394eb32765ca854a27c46cab354cf5cd3c6cc76ab3d15e1469127c489264fb1c28e3a419224fa1c4e6769593f575e862a8c9b1ec87146931729f648c3b1c65d9d9e2ee871473710f6755d6313)
(br 175
(k 7 13 0x9dc4ca5c9549276469363d92667d9c1f50d65c7722b4f2fd1a2359753cbfbb86cc34aecf469caece870b9648c54d59e4ec4ee7ab95eb1cb18cdac92b8984d9ddaf2fe775709da8cb33d8c946c489929b498cb19b2b1b296ced3e2aa65a574f2c7594ed5737)
(br 154
(k 7 15 0x325374f52b24aa4a7a52e571d25619e795ac9ea56a566d8ca3a96ab84399e55ac4a116299b48b1ae95754e2a2944d9264c946b16c87f31ca355d15162d909b649635d4e84393255ac4bd60cc4366c6ae937aaaa71326e575636593957557959630ab6697357b58ab33c6cd953318e9bde6974f)
(k 8 14 0xd52c4bd0895e95657c34aacdc3546bb396650cf459533a0a7b131824dd7227d562960a14b3709d52cc49bc4d624f460cddaa9b0af2c4c62bed6565578989b17aafaa8912729d3654a1593bd9c4994b4fcdc60d5cac94b98d1f2e16346caf4889ca5a9f5caf443d4b20d224f542cf077b38a59baaea3b244e67ab1c492b1473b26c5e9627b27615f394b57a9f1392257a589929321eb992b41a96cfb6b149da822b3399ea9227cab6bc5f2dea5aa7971624e57abf2962f97f7727648569a08919ea93674385789f1cd66cf0b392a5659e7ab1538b11564faf66e2d73d10f2b2c6a59825a67331a38b1b344953d58aba608ab26e733144caaa724fceeaed3))))
(br 106
(k 7 13 0x4ec9dc5443a8f1d2c6608b926d928294f86d049d848d44c12a2d18ea1b49077b390ea38d1136c113ec98a88eb04d186a0b39013e9b5c99287a182c50f43a4a5626c21a4fa1e86a4a571dac88751d371564dae44d49b43a8f1da78af2571da28d35444fa9e5f8cfb3aee9bd0e7721)
(br 103
(k 8 12 0x1450fea1c5421d470e3432347f48c7486a3a2a31d68d2454a1a8a8cd2a2a1c55934115252a3a22b516889ac5573390a1d6532a0a6a688bd5747f50c5c957353159221e47d076b23f4b2ac1935154b44438a34e8ab48ac60a157594d547294246a2a1a929ab24d117a439354cac63a14aa9286d186cc45094b2ad1b43552588b11a258c750e5451b454a89a61eed655a2b312a26487958c752217b59505352562ae871d5c93b34c4e4cb98a8aa78a3ae4d18ed2c83067a3aad5f21)
(br 142
(br 100
(k 7 15 0x1ec58a7c51a4c4e4d95e9024a9a254559a191a28d3647d430e3351462ac9f338f28d9fc8d13e51a6eee87156156518cb256ab28cfe4d91b5109b5599651d0d0e10e49a8cef670ada8a861327f9a951484a6d251a13eb9131a793ead4db1c55a562464a2ae8621cab177439567f9a8951ec3c9229f262930fe51a1d3620c9b27c929ec9da4d1aa7256a1843a8c719a8a1a1d1a2973150d3627d8b47)
(k 8 13 0x2442ce929cb645453244852d45b2ab0815c4a38a73cb45b2132d9a494929299149a8a46629c89124d5126cc51b2a4d0e42b109aa1d5651e96146498914fb1ca713d50ed6aca6a8751c1b36b5650e53a8ed1a893550c21d32acd446c95543cd92b2a3a46a2b9115a1aa2d11464896ab10d99a8d91e52648853cd532c198856562793644fae462c346c97944ab227cab5cd0c5c8c12c6d2a5cae4211fa3b4c4398e6cd2652ab2a3d44a3b148fcd672bd))
(k 8 16 0x14590d44a2a9f491526889151673130bf28c539eccbb5891a594324c315514f90ea90a9438f649a9d373109b5694e4c53946d21495533b1a2a08545529151451b667210e3d9219d951a5a466246d3b276a957af4b4a8a09f89a4a87aa535a88a8c4d372a3319c94524a8fcc53ba48a4a14264c9226a291166324834990ea96893513f3d31689a9f25525414e5b2a5132449b226a489373164864d4443a94af15214a2a5235164cc63e19254d4434e62912a29d8a12a6629b14713e9ca1d3754942af9086495f4f091a89a2294d155d3754cc4a1cee4aab113929a2326923468212227d526cc4e72292d346cb5d44a79a29da6c9cabe425ad4b296b49529caa2cb9a29b09ba7d395493aa5136a5a4455d3e43ad64e6764e55132d3b4dc4ca4853da55224487aa6a3251231f2a25459734536578d32d7511e4af48c8662b1)))))
(br 136
(br 85
(br 155
(k 7 11 0x68a5b632b2b92aa95a5b092aa6595595d3c4d9a69acc4286124952dac89b142aacd69e4d663531a2b6a1258cafac939554cb5ec50aab2ba7d7c6486894b2b324a3a566491f4e6b4a52aa571366f2ab5f26347bd86ad1d5fa78c959c649f555285122e4bd2f2275662f6638118c5cd553f3b)
(k 8 12 0x59509484c1ad76928c51a434119a60ada5ee9f352ce50aab3d136aca12a7ce453ace2cf516785f53ca725ca89a69aa336bab8d307fa7ab28ed9c43d5c2e50e57a5ebe475094c54f1311b6d25752251abc4c66a2be324697caaa6349a3cac546aea388aa6c17d5f478e95f2f617d4995d1c9aabf53a78a397cafd3cafa6c4b92b46549a3abeb2149a3a6e63331369a987a888d34d67232c3a5ebe5552b27c2e6322766a4da9c928d3958b98c93598a1caaa72959922e53e97ab847849dfef2526ce59d2b59c642cf7ac2919a6cf459d4f4d9a64ad4f364c19acc68e274c14e48cd444a9aa255629b2342c5824ecd60f3b))
(br 157
(br 79
(br 77
(k 6 12 0xa39473795751e961e5812957f51e6e365722458a2735751c96cdda6b11665cb541e4915894b4dd724dd4ec9)
(k 8 14 0x11327aadb46bba1cc70de354bd1b2b1318334994b11c6f51c1ccf90e63847c38a30c687172c7a5d3c39926598b3198b3a588e1627721da7571075fd5b8c9219e95b53e63470a5648af2cdaa2bd132957a4b5514f452d8cc951d63370bd2c66e4dcd31627721eae21c63a389b9cca398c4dcde3ba8c572b16631dbb20ea325aa38a33b98f5f28e6f09d52a5c5e92d5892d1dd4a59cdd8a24a9d28cc720e6f12d5ca5c90a266694b379a87d3148f4c4bd29cb30fa98966b98c9471315897a59d5c58d475897b37699ecd190e44c9721eee2f58e3346299aaf2f60e2e4b3162598ccc391c84d2c5896697ab89592d9edfc8f15e5ec1e8e28d21504518b957966d5135669923352d4858ab11214552d5c92d8991557af66e6b))
(br 103
(k 7 13 0x1ac8f24cc48d6a31474b107b398e46d2ea5d3cb4aaa4f6974755c4e65692a7a496935f107af8c7a7a8eab91d4f4e35124a4a94757e5a9c895356a3192ee4c49edfd5b4ae8e2ab31496aed32962b6d352e8e5554ba78575634731c9cddebe2e6af35)
(k 8 15 0x9e1f8be1452d3b92d4ba8ca8a32a70a15987725cb351b54475394d84ae6e671227759896a5c4e9dd46474b926d4eb10b959863d452d5194ebd11e4d8314bd2c52337599094b49d2a2714d49b235462349b53a944c525488a3abc29cfb1d1419ba8e839515188d5994291122a55e921274b3344892843194a6097a2957e916a8a519c1a69b334cf472629c931a3a444ba9e28e0e41d3d4c68f1d588bd08d52962bf12a3b8c55297a0e27758a8c2949b9aa32a764a4c24b4b232a35c97e538a3172af2fdaa08d5f88d5cb24d552853b24546be5469f1d2ae83ce4a78a329eaf2b06b5789b1b4815194f475892b0915792d5194f190a72be964b4af31ebe5fcd4544795194e57a3424eaea3b4d7a87)))
(br 163
(br 73
(k 6 9 0x9bc6c6a9929e93d90a5b0926a9684cac4c99bb34137199c84dc665a335192d7079a887d2d1b9ec7422ed63169634eb614eb132536324578994dac66f31)
(k 8 14 0x2e4a5b15352664ce637727a98d8c4e535a5a36244cd18b09243594c6564c54b32e66af20e9995595896a72c5a8a6b4f26a29665c767229e66cd642136a8c856914b58a8e5a29f35173394b49a9a64dcc61e464b3aab3d8d81a79752682af2aa98ae423572c915ed514e59ca7578a72e6b22369e98af453ece50a62b195a1c2cd9a9ca5a2f6add3e7a56c4b6c6365394b5379706ccd4c55897a8f136a71374f9889d4f418a659377b52e3b3929ea08b92be729ec841427958d72484a3579372d8391d23a9b10d8eabd4f0af4b53731998cd19a84c84a58b1324bdadcb42654d4e4d94b56258d4f26d925ecc66e264d52f498ac466ab284dfc489aa5897a19c97bfe5c84cdc4b495564b13349baab21628b13366a46d3c2c4bd23a9e53a1e569f))
(br 169
(k 7 10 0x13d4d4add3c9aa5b5f2635719b0f1254b531a59312beb7372724e6ee4d52daf9735dcc725e9e13731ab93522c9b52e1e5dcaf29e7b32c9695e9b9993129caf14e5cb245792d57d72d514f92a5a98ac422eb6ac95e4b62698af66e9f)
(k 8 14 0x1392626694115e5989132ca3438af44d2f6710e2cec6c7afcac317652c66284853b4d0f25ec64c71e33509afd5c9aad64e5594c458e6acd8793d2ce58d8f2b46c3b96b24d0e18c934bc4ebe5652babd2ca8a42b585ca5c5bad81fd46479264ba599657c31e729ed4636135b58aab1706972a2c1d2c4894625ece5056563d7e574f16731d355469eab8544f75b32c65d2eee55ed60b9b3a5cc755ebf33135bb862b3412d9b354f53987890dad771eca592ecba794f097b1a9ec7d5e562a27729c658f61ed9aacc1c658cbbbd3c4eaa35799892cb53924a96cf4b5ab6bb8cb4bc4c9a849a8c979693d4e61f4b17a4251332c7b61d2e2c77f53cc92948eaf58e454cd1aa52c2513abcac2c6b21eccb0f665e5d2e53d8e44eaf33066a26b9648af2cc9eae5aa2576356496c4c95d3d622b2b925b135ecdebe9f)))))
(br 142
(br 157
(br 163
(k 8 15 0xd3286cd27290b14598b34c54366aac9ea62a5212524599e5312f29ca9321588c51e4a55553f5c9452d4a1aa271235a2cf057a7e69a468a2bc915aa5a21d355353d608e1a8b67183612cebca6a62c1d4f1728dac3439c9791632b50ea24ad3d9094331495a86316cf9b18a9aacf4b2869aaac21e9ed398af42acbe5e6fe11c3da5c5e98287b38305631954549838a321c90b3c9f27290aa2aba18c134521958b9465499eb54a88c59c955a49610bd2c67eb198296d9c538915897b79316322e490aac64672a8db44a9264b88733c9fc38c155a9cc3abe48556bda196750d55316562965f17b434ac4d98b671369aa9c50cc5c393555d3e62c9)
(br 159
(k 6 11 0x2944bace83b5441d464d51953b24232a38394ebd1924b851b2428ef2a0a72bd839054ad4e9f16f4cd798c80fa98dde329ab252e2f54e28cd52f60eab0d33b94e1191befa4994a64a5ca7c3acecf)
(br 167
(k 7 14 0x244d93444f8bf43ac421d9a5faac43887bb98e83869a1c43aad0210e83aa271234d331526344b9529394c66abd126be94a24ca54b85468687bb826d0f43b38d183b5468a1249843ae4b152a6acf1a20e69597e63a1c9f2be4faac1476b2968221d075e896aa26789155a1da271a18a8d0d1a087a1a62d10d1a18d198c85494d9554c66a25d8ac9)
(k 8 18 0x2da96545562c4df7d0d1266329311aa54d4b6a8631541546aaa498f5e4a59f4c52a2a4d56fe0f637e1cb48df9b2aa62d2c60955a8aaeee25aa32aecec915e4f93d26d434d4c3d4556d51829694bb1963a28c9295359c91913db3d0e82bd27a2fd0e5f535bb8931ec7721ece2a2ab83852aa25cce451551be89949a6b191223786fc79264f54b09679391b260a32a8a72872728c982c75e8bd334bf25c5894b7710f6717ac7828a32ac9caca8a949a8a7c07b26da2a49025ed9c5565aa8c1d461625ec1d3e59c2165a60aa3075587959c735fa1c8ca5659cbfa1b1c48ada95883ce549167556ea5fa27418a92d63d854d5535546ca5b41526f2999195252ba8a5c28c9f5c896a8d62608935f9dd935f))))
(br 163
(br 106
(k 8 13 0x5dd6353c19c9757a9f2b12f1b336c1aa6b1aef4b08f2555e11cfa5c8b54b53d10a60a43510b990a7b43389635dc95d3da6484c19a890d0d3313d4d68650e677b21a9ed2d36ab0c10e2990f238ac55e4fc90cd4fa34c569c5225288d99d369305ac6562ba8b9908b99e87b28699aac9bbd9074353da59191934f95a7c6085ca8cab27c36946a2abc8e324c1232479a8a18fa8684b358c149906af12ba8a6a48686ab2569f38814aab5c9393ed0c8f555a62f62c5474346d3687)
(br 100
(k 8 15 0x9692da1a6aab11ba191a9aa4c28ca7499194d471558305568d99638d0c2accb52e7f191573513ec51bddc51656988952163219e95273050ab38a96861969cac498d44d99a8a891258cad354692b32c9ca62969c496c648d13e9c8cdbcaca20db335cf838871a89058cce438cc466a4229cab60cd6ee870a2ae6324689f628a1b354b9ad8c8f8bd9884babf1b4ac4fb2c36a12ab1961b50921d5671a18af89720d5f4393f2b4cd1a58cc12ac8f916514a3485576b1632b18290b2e6a2569f24d0962d3c28e722a7439695550e6a2a74398884a5c91215560f242dec98d2d3e50c4d6877b2634b46d269b)
(br 94
(k 8 14 0x123192348ca6448ac490ae457ac64845794a5c87f4a2e490abc82a4291368a1d8d4f182af2e4a59eaac69a322d521608892968d9e562085a5917194c85667298a42c120ed1264d93e88dce5210ab0c18fd2d1b578be57166589566731d223654a9315e1e490abc50672a89392d66290a45624ac91295b2484529e4915ca7c988b13065613e35dacafc6ccb4aca8a4296962295726089eaadb271a1895515054c4a29833d1832d28b2b8c89c9e45cc848c9539cb043289f3a94ad99a8aad0c60a433d1b33518290cad1a2329ede5554c41e4c19ca5a90d0ccb92156479a7cada687)
(k 8 13 0x7557b3457ad44c8598eb212b4a548c2429cab2b4a52d459aa29096a71a18952d6322cd1ad12924e72e535399f8f232d4bbb8911e50e2d5a2294d118b494d66211a448f2af2444aa6a8790ac450e424cd394d4849439eaaef612e53abc50e4258d3c69ac2a1a1e560d61c86741c964c66aaf21d7726363a59074f5438dae4236916884cb34cb2b46c8d13667ab35589ec249eb654a5ad6f58d4b4fd3312351514628c53cce465b64a898a9986799662ce4d9a1c856305))))
(br 169
(k 8 18 0x11eb115189a3ea329ca7a3e99a869fb2ca1a7e65a2c628beab3135dea29a93f658c94fd0f45d2c4698a4fd079a8af21c7731c962fcd36dca725d5f41d1320f3f20f1f0a76490f41ca75e90743d3f6adac29d079fa3e87d2d1647d6b3d843d4ec9355369327a9a8bb9fc8d0d5bbcd50e27a98a5b51193354b88a8bd53ddc828a54d5aa305094b5922f29ece5454b4968733d1f09cb250f5f0b96a99e424c1545929ea6a2a2c915abd9cc1e86324588a36a8952c5922c60a971356489b8297aa79f93159d9729e66ab156c3864aad4e192ab32d2e638559969731ebe26a9ea72ab838d35ac3269eb5a2c5ed4f64a6c459374b878ad17725e4298ac43d936b98994f9989b32c6a93964c1c324631bd5697135559964da9e7e9f)
(br 85
(k 8 15 0x5dcaf11ab3a561729128cd923451a6b77a1a1c545194d5aa58c95a1d929707f4e443d9c97a893925e6a13564a9ca8d9e5619282a9c5c9219a86994ebd5fc2f50ea39c8c92f663770d532572325469e8d94144bb24d53f91a4e531bbd9e874f28a50ca292eeea795e254a32329ab2454448c6593054b89ab250553cfc5aaa29ea9e1732d4d53d1592e6828caf44866ac9a18a0af4c99fc1cc595e4ba9e958a79f8971655e5519ca6a8f8cb2637b262b2aa34ba7d0ca8ccc4d58b146cb2a34b4b8d308d4f3fbbb3c649364f5772734f26e862733d12a51cfc9ca333314a9acac49972848938cb3ca594bb18b1a7936c94b8bf2c4c123261d59295359caf4518612e42b62ab2a8e7292a6ac90c94b919b3cad0f5f)
(br 79
(k 7 12 0xf6459974f19653cfd0725632ca79fe0c4cd436593f0ef0f07787a7e6b22cc1b2e97772662672544e961162f596b5cfc315924f57b4b27a4d89ab253da586acf6d74383857a274b4accb0b93890258a2c99a567b4b9132ee89d2c838b7a7b4b26ccb31907b5d0c2f70f2b439432a296ccc649415ecad8f5f)
(k 8 13 0x59d97434ccb392e5458e21c9749931484b1a435187d2c9ea2a969512a2c9a09592e49aac49ab26425052d52cb3cae1225ac3ae6a5d0ca1afab2d453598d3c57b6649b0e2966324d4f3f0935bd871264392e63c7cb1c3e9612e8fdeccb52c4d52f2ba7832e8a44ed25ab0eb3a5c9aa9e7f8311fbd9968d858ce4324934bd3c25f168b32e861313b94f1b0ee53b2e7e544d98f6cb9986c5519ca6b432ea45ac619249afa3cce521a8c3c50ea2b2a6631d654cc963250949b074f2ca214a310a66e3569a8b073fa5ddca4843a0e712b28d4b515a8858d2448a2b416495114bbeab34315a58b24a1a7ab99c9434fc64ab29ad2c4bcae322cf2b0b94bcfe135f))))))
(br 154
(k 8 14 0x9c8f646a82a9242a110e4c52e53931abac452919485525093146521588b1454c91628995f19afa7c98a422964dcc4b136521498d9163314853f53027d62649322c69b194859a232b1324a50c990a6e621524cc644f95250c855f4713eaa9434394e484b1a9e43c7e8e2b55551e6e54d314d925529452a4994c44dd5250c855eab242b1921a395a4c4b369854a429f28eabce58a5f9774dca98f6438a12b4a74fb345189321d4e1e4486969baa53e9b648af5e898c951b52811eb14c53e4d8a957c644e562548a564c944d95f1555cec9d84f8c5a3d1455d64959924fced7227e4ed718393b9ba7c47941a5a42485392429f4ae77475789f0b54fcec999924fa8b474d84eeee8709cd7c9c917534f890a7e764e556b92724c9822732150abc55aa627e769b8aa1ad5)
(br 157
(br 85
(k 7 10 0x2fcd1325331929caae292cd2be8e3253955c5893e51d1e6226caf9bc842f94e274afb38af4cd39bf85ecc539a193317b39ab89f13f3117b399f8c951c9f6b4d19bc64aaaee4b94353a7e464d319abcade9ed0eae50e6f25)
(k 8 15 0x2fcb311aa517a3a95ad1364c90b1648bd9cc642c626272b18ccc4326be69d3f5398e324ad9b9551633918aafb24adabc941aa914e4ad5897a26d932109b5993125c9326f1b4852524292a8c336320fb19495314da9d921d5393245193159a45622cca344d7a28289a7b1b1229c8a329d9325529eca1a3234caf2fd7731e4a24ac91925e98f3924a98d569e2f4aaa328acc521272aa97557d9256c96ae0a36497b19056b356228d925ec868e870a7648cd315622bd7a1935713657d1e7228ebaa72abc6666324bd14b34eae9bc4d1598889262b1262a917ad914e4e56226cc5b08c550e62c9929393249cd5c2eb811e59256cdcbcab626e8628e625fc8d15ea39bd1e429f))
(br 85
(k 8 13 0x64aab5725ca7aae4c6ef4314eabccc8ca9aa089729f56a5cfc55eaa5454b1068c98d58d55a8d5e6255e7a24298d3e8625d574e44baae53cc67e334a52be676b1332a331649319b9312bd2e2a53d43868866d0c9b64cc5338a84bcc456a629cd0d3326257cde422eb4314fa1a6ecb2bc50d0e4fd4e5666ecd18bab95725e3e99a7e9bcc64b53212b195e9ea6e2af7b14d54d44d3989372f251a7ea1ce4b317d5ae669ba7284abca5a66197615366ecd05897a91336eeb190e5854d4e447d0d5e287694f537318c8a1cdc3266f09143544d3bba9e1a2b5d0d0e344cb4cd374dcc4425391625ecc68653e66334cb9babe4347)
(br 163
(k 8 13 0x13d4e4a53344e6364f5334e6322d6baa87414e642af151316d625eae5ad4ba683daa658a44af909772be33310a2a94cd2be6e2bd3d354a51439bb44c98f89ca6eaf26e3219b4f26c2a6826a8a95e962af908a898b6b163211371998a4c2bccd9b8cd99891334a1a7b632bc9b98865d3c84951314b4aa6b198a6c9babe429f14329f1b578d304d95ecb5897b4315e5ec640f645a8c45abd531f9888fcc67a42457c6c2b34357c867287)
(br 79
(k 7 12 0x2434b4cd57177a187b99d3c4c6973f084a1c97a194b56e7e27f0946672162cd32c58a6d5b15a578c966c966e19a57c66675f0e2408c74882a58b3750c62936a88a8d0e1339525922c5096ca6613789a94a18c59b94b9f8a898a4dd5c62cde2650e2ac916966aa2324a524e724de26b1988a789babd0d3309b9899a57cde4353)
(k 8 14 0xc992cfd3d4cc9fce4ad83163f4f4fed622ca1d6f1f311774f549989554f513a78a7aaf39a598f24a9cdde8659cbbd3d579989cdad5b2734b9fd642c662a1a6650e3e4c539a785ae629ec7d4b4ceae46d6b2734b9fd342cd264250253d57b594a42490daca52864c69e9faaf8d56ac6486aa9cd04a19579fa7a18d28d579fc267252e675f27e234c55453fa59312829ec7d3350d960912f4b18fcc4f627b1f4849fcc5161a33d4dc84ab253d37ad95752d5b459093355b3d9372521257c846298e6887b6782ba2ca8d2c7b26d9252c7b5e89cc952158cc52753))))))))))))))⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem bundle1 :
    ClosedState 0 238 (0xc000000000000000000000000000, 0x3ffe10000000000000000000000000000) ∧
    ClosedState 0 238 (0x11040804010000000000000000000000000, 0x204b1118400000000000000000000000000) ∧
    ClosedState 0 238 (0x11040004010000000000000000000000000, 0x4b1918400000000000000000000000000) :=
  ⟨(br 130
(br 116
(br 141
(br 84
(br 82
(k 8 13 0x9d2733d28a629456c8a2a74d9b8a04a4a722ec8905dcbe8a2ee3b3db8a4456d2f6c85723d134ee1e4ee6649d133f87f17e69a0d471765f9670fa28a28fe8343d39388b312f599a6c52fc9389adc49ae268a6267689aed235113fa2a6a928651c67a5a4e519691cec9193765d148e8cba2d3e9210fa2d2465a473528f3fa889accd514f445d1d0febb3291238de493971a29519dd74bcae2ba9134eeba4ec9423516699364fd767d9cac4449624745dcec389028523a72a725bb488327499224850a6a8a72512c45da05b2314bf22645966bb3f94326a5ea7f1320f3b9984ed7a2bcbf9fa24328e21fd029d040aee7e9ab6420e8e4fc515dd449fac68b41)
(br 85
(k 7 12 0x1fc8726c2fd1a409329113909383a6ea1aec9fb124d53f589329117a83a2897ce491a7abc1b2a2a66bb05d5da455e27a99b94914dcec5e86cdc459a3499488612250242cbb6092528b490bba1ce56224d6b1b240926b5a6ca1a1e831d)
(k 8 13 0x113474569bc7b21293a0446909409f46385d3d91d498a8a7ab3469029110a3b92626c8ea4d8e1dd8a87145b28ada98672b68228f418e850a82bb474913d9412452624d0e126ad2451aaf14320d0e4599649c899bc7b18a20d765fa1c53a653621c912bc4e52286863a466b131231d49b9c408718ea2649c50e4e50e3a89aec89a4d0e4cc99d44a3a6b4124d5ebd095c0ada4e68a938938984c9126514fa49b4958e8a2ce499a4e899392268abb28e4fd49379271d578af1235dc9c5dc4c53e922ee7228b4f22539a0c750e43cbb037ced76af49d1313f9c8551b467a1745a4c74fa4d53f53c5d849ce5373b24a2cea28c89b34cb39cc9c9296939545a48bb2cc939cc744d926598935dc4d22b1)))
(br 89
(br 85
(k 7 12 0x116d9454852329d17ea1d1453943348d929ccf39c2435e871d08d1fea28c88ba6f634ed459a923a1b0c33a2e1c57e6992329250a77354458624747444810c693848d32929dd0e3a9128e19e910919ad0ca19fdb2244a190446a6aa1cf54e4754f4ed2621b51277434ea9424d8e6b92e19c9323a53e76bf27743a386713ba3afd439f86399ca3afc93978d3277351269dd0e2e9b)
(br 82
(k 8 14 0x9b5253f1cc4c942af0ee9e98a4da2c20caaba943a28a12069249e2e7f2663987119e5ea84fe4f516e51368888b26d0249c7f26d421c4a17289312671266a19c9e41dc9b3c932a083ccf622389474089b50c24389425443faeca7848cf29c93a289b6ca144f4ad1dd766293d56c4f4c526ed9a4a227f0ee9bccd861fc8b2929aa4ea3994ad1494d66e539dd9e4d53d28e4753b99ce5098b87f17e45ca63bb144f6229d9333bac44ed7ebb3d9171359b89dafe8e8b95c4d68e339534dd353ba2e65435269128a50e4e316765245d9ec5f9be5e51433a86631ec9d9be4649d3b8b8979dd470cf48a1b3745d269d)
(k 8 13 0x53d1347526910e61ce264d95e10944d268d1d48148a749395e1d5362a3095151349d22a12824089348942ad12a5d89d9ed4e103093483d99f0944ce624d510936093341444499c55ebd13250ade10eb62849199848a844d522ad6784da84991222349b50c54cf3a8952b4fe15588a458a11e7725e264a1a7b1c999335ad53a78c52865e9726a4da7a86a4a55479a1c5c9c917435353a8c5264a14895b3749b0c1dc1fe8723378319fe2e274f614f464f6738984792745d2a7f23a8b1822862a976189722e731274f22e4ee8e9a927394d95345d4720439a7249e473522e205478e93561d248b87b30e462c28c9ed033b0c33388d30d7e4f62f11125618bb39453a8f5345e3a89a4d22b1)))
(br 99
(k 8 13 0x24d2ac90937392767a74123134989111e43a2a7509b4189b48a4d8626d9222684a4d7a35c49a4441d3d618691bc814589eb0d1f270fa648c93a90244d094ed269b1265e9927f5da8426d9267a9c43850c9d3526a43b3c9a91a750ce8b9fd864ece7094524e7d8944619926720f174dab48e93d848a3a0cc32ba9fc2632246a9ddd632c6c3187454ee6a26b230b6cfe4697a8e831355f8fb5310620cce3eb0c264509327fa4a7f09a8831d4cc313a6c8fe53a0c27431a9e768eccc9284ccab4f41d259d9258ea4d36ab)
(br 139
(k 8 15 0xaace5495043151e83cdd5b292a0afc9c9334e525419363957f431363666a60d0b1fd5ba18a1b0c9aa86ab28e9bb18b127a9ab6458c56dad7196a495523c92a5e871f49126d265053907f2c49161996d95284ad0ca198acb34c60a6d5e45539286d9286698814db05561a64dce55b1d0bd97a7257c57b166e11a4ddb55f34cc5a493748e870909b5b53526b67b4a8251ec2324d714a5597a3b916bf21e999b2cba48ab212b0a829b0a0b0562529dc6597e8b11a9a98abd9e8cb26c6ca7aa3afe4a4d4c59b89b1b230522ab17e57937831366b17a2acaf318f25fd37aa94a9313616260da4d955d1e873b09b2bca5a8ecb2aaa38c3aeafd5b9e856d63691ae5fd064a2bc5fb0cd32b6a3a6e8727)
(br 154
(br 74
(k 8 13 0x13351cd72c3391564d94ec920e3ba842a8733e8d22bcd75b692888e2176c32bd426d0a16198a610a59c9e415569106a39af15b69154e4d21949c87a7726c9c8ee4de954a58519113295766593632c9b5799c2857641a4c35ec343a2b64366a25a55db68c32bc512264d95e931ae4d93357d0e8ac11436c9133233ba893b9c826e7689d44aa162d9163393691f2bc99ab7490cea1b6430ccf32692509b351a280ef62a18fabb2de5095e568af284fa2be86c31869b0a13e8bba1aae2a5ec734e46099250c54c522244ef699d46ba91)
(k 7 14 0x2c6d749d130b12aca7ca8fa33cc3b688b1867f52dec9dccc3e93b52da45298258d8689a4e32449b0cc19da44508a55042963e93284b0cec2b4996189152d25625257130653452f699a522267348d629e8529e6721a4badb440a9452933456c8aead36d2526caa34560af44c9423c8a1608d91d45154a45d45230d))
(br 134
(k 7 11 0x93126c904db3e4e89a744d9222f5ae33c43af64ea728aa788532499275ae26426d26c18eaac22d26558a3b04608f33928f455e891648914c8772553aaf041976c12143b92a916195128f399389b22c951dd5ea1081bc8c34e4ea448f250417e81bc9125c541a8d150a1339ca245ae3e8597e1dd7751488515023bafc24ea1d150288922bb2bd3aa5)
(br 94
(br 164
(k 7 11 0x13b474b28a19ec248490b4514a51d56d9142589654f612a29b2424b094758902d946db452986468a530cff5f13250a8a6c9094689cb0cd72126cd14ff510b1729651435184a7212a3faecc3102ab6cd0c6ca72c5)
(k 8 14 0x13d142558c78f2825067a8b2aa77142458a5498a56188b55decbd945bea1e4a53d18689ac51650dc42c586294a15d90b2351928f434984f22d57671aea38a3cf71a4f61eb48509633d08b3fa66b4d05ca2ac0c892b4a2cb4aec972828528250c268a28458b9438942799c84cd43855bc5794457a4c9e97b5a612b6a8b4360d74a08a3a1e3a5054a30a49cf61230455b650942d5f469415151311a38cf525a88af4e4a8a83096295b28217f415468b1f2b645c1d259390914e6296236dec5dc3d69091a9c955d90751d2651d4f55b645a5825893db896743d27a8d168753052a14c1478ad4192e57864c2d164e4539112054ad92e6a9a87690ce85a323e8a7284a5a1d1485a8662ccd7621257c64608e246d450b0e53068a998a56cd0d573f))
(k 8 13 0x5a5335144da84ad1451fd334d93b49d4e50b24276c11458fa76a4926911274156b0c5392e1228729288a5c1fe9288a3d860ee88a543fa26a15d8a0a76a4a22c34591f23c48c7513498c32fd430c1274bb24676194952363a89a4d36b113d4883f9c43fa668222c9b136c923e9d8af9dc9ba4b0d621363b92726d420e63740a83450c6206ce15c81458ee7f09b58a2250939a0ccd7628a3fa66bb122a0b0d5a29291444a9a7f4114729d264f204775fa943048a409334a843d3d47049cf543a7a8e9bd9c9e1f4a4d0c50cd7a3860cee0f8f0c1a3a5e324c33069e50e6f7b3193b16d4d9a653d4785d2424cbf4d9a73d12343a992950442d251110b34e933b2867e11a8ca874f4dd16ab))))))))
(br 153
(br 77
(k 8 14 0xbb17753cee93aaee51925285dd9c519772725d864e41cd26c10aa3e94a9d5bc349da5e5acc34bd3b3b92f9392f4b84ec34b35bd14618ad6796e30c9faaeb714242cbd0630ca7adccfa58b730d2ec715553d435265229e932853b5268aa98c110aa492650b942856e6d0a55d96e7786953182a9cd460c352a2b444aa6b128a86a949f92eab54c2c395664ed49a28989763955d89b3c89976b763949a98a1324a5126274992849389976b786c3c1355dc9c2b4a963c4d9e44d4a12a54ced561424b956c714f94a4f0d61c1c659a6599865653d50e3a204952ce30676a9126b3988a52dc2a5271d49c24d82c386849b0c5088349c4ccb638a542cc32feb327686a926a4754ecb4933671337f98b2d0718659d6ea717)
(br 87
(k 8 14 0x26e2dd2f4ee8a49ea62ec6196e6d0b72957677868ad0ab47aed7a32c5bc3430576bd1762ad2256cd52a52d3b13a2756e9da5e49aec97a76cb09fadd375daad531f21a20cad4a94b2ada65646195951d358ca2a94d1461c9c2f68a94ced770728a4dd764dc8e96345051d7e6f290b394927a2b0c9324eabcbcabcedca0935497a4a9662cce639d1f451ca59ca66a2dc8f2753728b3b9f8cf0f6b729665d7ca6a9e59caaa9b2755d7665cbe1b1319624d66143394ed314e8c311f50d86699674b32e1a276b327aa4a62cba98a5b0ca5acc262a9d4943b3942cb9b84ed3154865225194ab2c65b4d5717)
(br 82
(br 84
(k 7 11 0x10d4dc85a774523a4f49da293b2e29aab345a89c48e91f227695268a4fc49d769d317028127a5f8814dd8a5257521b5134c418ef3f5da449d93aa991f50d3d27f5126b391072de4632e3f49a29499bac455d769b89baec9f9cb1fa2869c7d0b44e3a9396f2ad459dd049c953a8937515621dc8fafc8fd3d3a2a69d23eab5167b31)
(k 8 16 0x409421dd2a498a10ea44a5455a4cce25493a249339aec5989bc7c97927135d8c32ccf651529859567f07787a262a3378fa0ea322250a622a2714c494a8672790ab605024dcab889514fe828b87928d6654cab4dc8faa29fd152ad910221e8bd4cab2a3372274559847ea6544a8ac68b3545d2a10b479035318647903454dcab728751865d97f5108fb0cbfa8a261a911924c8c3324994a549889b12668232479988a327ac32fcb338929409420eb315253d0b386d452254489acca8c368a45cb36ca1449d765896e145a4aa70f44d6613db7aa73b4c62e272a8c9c5250248aa2a0d161a9d))
(br 72
(k 8 16 0x54d174eacc9917645d66cf21a9a90d4d546c926ea2ac441c7d28c41c38c7e6a468a393a845d8fead6383ba861a23ead11147ac485a8dca2ac83a6e45ce547ac449d0b3ba9ea111791a6aad4a83a9429dc5d66c31521459aa4d665184dd4516e963dacc9fa6abb678933149922e8692a59a844ca8c9bab58628443586a364859a3c599cb454dd6313181a29551cb4d4f4609ca64d16d218e55c5d534367215717326b3cfc59d4ce5acc745d95647d86898932b46098e4aaae2e44c499438aa73175984996651b0ca18fe93ac4ab72828902cf28aa9ac48faad5331)
(br 97
(k 8 14 0x1534dc4754620d5625c8e906ab13547926ad216a1608d91264b942c1a284b95656942c1142799caf4478a9a4c85a3d5a2c53213f94aa7572dca9a273751956e50c19a9cab3a2e2ee7e29e83a3ea61b2284b72b5833509fc7d6e93b968a2b5132f45096f179b915214e555a545151d395390eac92654647d07558bb1598f9fd5a305152724e66a7115a9ca3456a3e9badc9d9772750b1c235825b9393249951844aed39089418955d98151672c1215430d2a6132509dc72a3a286734f2969dab6261192b526c115b1509360a2a3cce62eb3)
(k 7 12 0xd28e89d25c998c8ee4ed5ba795ab30b14a8b75093abb0b72ed62225075095a9310b86975455511e66a42d3b728b79fa8c3949dce5464549d272a334d6e11ecb1caa35496231d3f2a483a8451942bd21a9f942c90574bd8e2761a9a88328e7eb70a99fac576454a90e55e8ab548a938dc4255ca0e461315533122e262a99fac63a7d))))))
(br 145
(br 159
(br 133
(k 7 11 0xa12f456d546caca27eae5157b612b2514ba93351b6a7a424a2a9451aae4396ec3a4c7ca723e30ca3106abbb8c344c5268a5189f6ca0d6e30c30e2641a1c5862630d0941adeae2945ec254f432ae5b843b0ca33b85b8eea330e2618655ddc618d32af7689d5d1e1834534ca32ad4f4f0d92155222c52a8d7abf)
(k 8 16 0x142bd2dcb123a58a94a4881246b22dca88e643af61221a4aaddae52d3b22d4aa314fa2971306b2645712c692544a928aa4aa2bd84854ea29ab1cbd26a956b8a952aac4884aadcab6b94ad3276a58a13061a434a8cd52a146774dc55a1d7a0ea8d107352dd8ec31352dd4218a54b66de5cc2c6e6bd09f2cd225198f112ea6297156776d5d5c8698ed9a88bd34c43922a9316ca5442556e6995277224ad8f88693b515bd1f22a28cd38f8b36ce2c618a92b50e49d115b93e22b5731cd9d5aed1628c5db1c52ade63a74546e6b6aab451766cd867631c9d8c5638d72745d99ec76cd445bc7c3158e434d931d6f65a5c4c455226c98ebd91fa5a765ec9155da64f56b2874b4ed664548ac7c5bd1c1b319a6a72aaa93091a6bd89952756a5b0c598c78fced5717))
(br 156
(k 8 15 0xbdcdcadcbc8aa521dc52a2c9f58d5c50b0a33cb1b8c1cad996509b224cbb9b8a9978bd2a6ae1435d8a750cbf51af492a86b38785ea2c30ca2a4ea35ed6d4b2ae0f53196509b25165e514c717acf314a2ab36f4a4565265d4e550d460f3504c53b52a745bd148f599455498e24455b5ca2a76a530e0f491b2244d954c8f31d7b1ed3b52d8655d3731c2c54a9d6586794a9d6984ea4c5897a52daccb4ec6ba874b598cf4f51518652b655717)
(br 138
(k 7 11 0x28751565554f423f37a8aaa9edec2eb515566ea3a7b71137a8a7a515474dd3d63858c4d675326ea981fea26296f1f63858b5d6749048b5d3e35d2a54c5087748a5450b1c2ad8e5452ad78f9295c4a2996b9d84af96fa7d64658cb286e65ae775189cd4b7831587372af43aaa6a35cc326b6355e9317)
(br 162
(br 154
(k 6 10 0xc1183291961866bd3e1629f0b133294997630c61a459f5111e6194a8fab61771f56e6254ca497b4f57d57948b31c499132ad0e2a5284bda8ac4a88bf588bb29cb16092254552545b327)
(k 8 13 0x56c6789958d4465cadabca4ab9af0b191306b2a8c1c0a55b952bb34ca3988baaec93162a3132d3a8c7c4092223eb10b78fa748fcf66223e83cdc41a0eaaadb431ae61cf6a22a3434f6b22f51f604bfd945697e6de9f5794dc4245815c6b2284913049d3655b51c67c3ec20d92aab0e658fc48ccdcd5bacc9c5298743a8c34548d715b314bc6bcf6a22b7512aed394957ac8a1d644f54a6bd461e17a59ca45095bc094360d64abb1e2cca1df486a8759b9d464e2b54f15269cbc53cd7156a75e9674384d4ca1957698254a53bac4a15b9522b46194b2f1af5f15ab9d5c5baaf4f858bd47458a960e16e9d21458c746499e911624890a2cd3a1029d2b6b14f552a5879712865bae2b094253cbf54d942dd9e9d36436447c7d32b8d461349))
(k 8 13 0x4f5314ec45d7b98dbc98d2c4c53a47aa694d5c2de96aba3a52a2652676d927654e96ab90e48b049891e6394794943869312525e96663a1ad7a489ea86d7a9d444cb0ab88b8cde22ac93750e9aaa84edc662147b1aaf31276a5aae6c93767d362e2c33b23f372c22fcad9bd5c50d3bb0d2cbe8cf2dc97a771f63ac22dabf2b66f51a494752d57133512aea58aba8cbc2b513a8aaf370cb2aeae526a343a9c242ab29bd8a6b64c11075d91953686a3d461a51c63cf62e4c46cca42ed2f51e2294a6351a99595d4b0961306b2d91821caa148952554bb5cd0b6cd466b27)))))
(br 157
(br 137
(k 8 14 0x23ee52b4a998e72aed5509d579864a5514c5620bba9a544dd222c5469f9a850a8c4faecad2bab763894d749bcd4619635359c5434c9b948a8ca70a454a8ca6a6161599cb29aec3c8fa5256cc0ca4c0c7cc7b38ad4a51d1372fa9929ae8acb05510bba8962e59ad14ae8c754ca9ab3358a8b7c5d53574b7a9f356c95357463cd6a2544a8accc716fa7a0f352aee513e59951639cb5d9491912fa8d4ca89a6e51878384998ac73669f350d394a4b5dadce42ecb3b48d7518a32cdb21665dda4839aea31aed955c2ed925e9cc4d9771dd5735d762f54659a06a62cc72b24989ca59ac4a5193531922cc91364a352dbd3a2ecc92f43797a649655455b5be1c152bd324b75ddcc5dd2d8e12fa8ab6bb2a2adac4d9b08d92e62dd5b1f176589b3352d2a0aa2b0cbe8b3f)
(br 105
(k 7 12 0x2934532ca72a4a2cd45397f3f2a629252702a0aa2b1a28a295eb713da2a953a1634527448cd52a13ab113a4f68aa52ad531f2524bd614a6f64f51faeaa61455fac44f54e4bd625bacca9a4c3c628b1206a61665b245575596154c8790e57adcab21e9ca953b17)
(br 97
(k 8 13 0x54d3524e5267e5e49adbe7249e7a166c726a8f2ac5bcde2a454aba3d8b1715a2b57a7298e5255d54c8ba3cab11a8c96ec78a8ad394bd15ac7939534a45eaac5b9566c8a15db1e7e2b41cd621f57644b948ca862964e9aaf45d926c7a2c7c254609429f9a8a1304d4afeaad458e2a660af454576c7938c71514898335a28c718f1513e5fd5563d4464ab29ab045d935add167e4551945c559299aa2e9f252b2919adaf456e2a498915db1e73071354fa4e2f67e4253f4a484a2b6f4788755c8b96f9ac548f97e27d373f5584d99627ead294a38fb944994abd14227ce54890760cd68b0b)
(br 133
(k 8 16 0x2ad2920f611caa4a7e9ad1432cc172a6a2ac8f997455e91f32d07b19cc5e99229d0735d3e5f8a72fcd75d89aac4a532536455456593f263155588f35c2a51e4093aa72fc6097e9b17e6baec6ca8acb11f9fa2aab3185ea9c60a6c8faec29d925eaac8b97a72b2ce7532aeb0ade566a645c55aa7358a89d54e1e2c4c12a4584b1a4aa6aeaf535a2d0c4793aa98bd9485f95272aacb72a655af612263170bb3653648cd62a4bc5d94b1d17660ca4a923a52a1e46612bd22b35a2a4ca2840c2484a8b4924f5d5e8cb47d29728c90b74394abd152bf9f8a526e6aa3)
(k 8 14 0x15b5753554ca2a6e6385894b274651d58ce64e52609f93cd42f4a9439573f518bd52535a1c1c26b455e98e274ab4dd292a3451ca5157a73b18a918f09455261525ed745156e54b94a2cd45ccb2d6d0e39ca2dcd4b5b8a955cfd4631493aa44fce554e2c2bd75a88af9a9274fd5262dcc21ce793d6ea6127a9af45b926e54d6871f143599374f49ed0d7a314b718aa1af4528a52f58a4be86b323e2fe5ea9a48b72a45163e94a5ebd25e94acebb0f2a631459a8f271355595358c548ab06b7a8f398b985137498a559a87170a535e7aa1d744bd1d64d2613aa5234a95994629531476c6584bfa1d261e1ce55cdd29514729cc4d68a930439cebf93d4c93a1e4f68b4317a549ca9aa8e3ecb)))))
(br 161
(br 105
(k 7 10 0x13f314b0aa64fd573d13aa99571513a32ea64e51555d1c2d76557996abc4c8aa8a428ab43493a6a95156a957a93070a9c5d0d4990a2a2a2cbca9c94a2ce6930f0c34be8a5153f94858aeea62449d3061a16248983459a8a2b3d2f24d532ad5254e2f1f)
(br 97
(k 8 15 0x17a72c7c47d16adc5d0722a42c60c7dca42d074f91947460c7c8ea5f275e927599271275e8b749dcb1f13f0739d147393fb2953ab93927f6556c65ab7158ba4e22a4ac5ca4a82e508b2ee8260942a2a4e9faf63e5ed6b24f5b2ee0f3728a1770749e7228b652a6afd5c59549a2a7f0b08b54e8a5167f1f728abb953528a3649b9fc2c564c92967e9ac1d3e5152759ca45e8bf9f8ad96226cbf8599f3f0cf9ece4649315f5379a9394d75a3267eaac562e425151423067ebd1359fa2a958f88a9833f0a18a9833983aac50ac2a89825848fb04e5a2867d3d1741e722ecb596e679775b19673ca44894260c7e4f0d)
(br 137
(k 8 12 0x13f49d314d42df3172959295311b3615be7e9d17a9a8e7297655993551857c648ad859627d8324d77372ae93a729aca459e164dc93e3d1f678cb2ee5e33c97af6ba57cb74bc47d7651966cf9f8cb2c2d939d1f9ad145985ea8e161269f1aeaf18a64a8cb34592926ab124e8bacc6c95ec5324c14d893e452524e8a8bd44e149b27293a2b610e79ca4f4f658814dc9395749ccb8526c85d84ad5dd4c598932a2a0aeca3283854495b59493d449cca53642cd94a4bb2de4a772abaca5f24e94e5c679825e96e2dd7767b089b2ce9f0d)
(k 8 12 0x2e2589833f27b1517a4e8c1152bf27a92af5560ab5ec96a7091565e9538792925255cd62ad7212528bd0a55e9531f9e8d72965e2f42c445926c16b93652b9652454a59ad142ad4eb2a929a855d8c84da4a4cfe2e4fd5217f3f5ecc4a9a2a4a515a2814b459789d98b945fd250d8789ea9f5343c29e9ed4ccf72a1f454563e26e366a655ce49cb5c4e556a99159bc2413b698aaae14a9d2aeab9ccc62e28e97a7ca990f1f2ba434b3a9b9c33d1556d475f53a86947a9c5e4ecb))))
(br 165
(br 105
(k 6 12 0x8baad5325283a5e163294bd414c63e8992f84d14ab967a28c34be1a47d07a9a6a8bc9c589823055dc68e510aa930430e3e88a926db48af444619571f5252241c54c7d473f22e5260f39)
(br 133
(k 7 12 0xa9cf44e9572f29331151868e5436c2434e54d652394aacd5474c6a7270ab499528fa6a53c815c541093aba3ec1949299792f8485050661b94b4ab30d1833517a60d4e4f450a726cbb418e50a5a2af5174994624ea727ad7a9c3c83a9e2ad5b41d834184793a86aee2647c27c775dc4ea63245d98a7d26c8fa52a5518949571f29289a3f5b09b94a1a55d3d873f)
(k 8 16 0x54c4c53d72925aea1a14b4f26ccf39d2fa4c3c2a2e544a32514a931ce59e861b94c7a7c7c153378493d2a7471675b9393d1374735d09566731728254ca98bb868cf63cd4a9cc463d06a22f663b3c5db647393e9d0fe5db06524c5418f839ea2c74a531ad95309f72cc61e13aa9cc541848d90cf5496f1f2629ad6c54d8e9a8c0ad6c4aaf5f54dcb29a29194d48ba6a46535b7b645acc98c96e464b76c98b651cea9a3298d44366ee31d3173d6c728e7a89775acb3b1d6e628d098a57d3e6b299c85da7c629623155357d76316deb2ab611a9398b538fb0c28cc32eedeb28b32ecc75f56f30eb8d4cb0d7ea263d5fadb3c6cabe496ca8f95fadade7f13)))
(br 169
(br 105
(k 7 11 0x4fd4711155e4ea3c1c579764e8a530d5a2eca2a4f5b588b14d52a274c1868a4c242bd9e55cfc529632754c7c598b3678a92cd630f23e4c5270a58ea62939cc93a05622cd9e1628b43586273692129ca449cd5d5717)
(br 133
(k 7 12 0x15d5463e92cf45ead2a8cc4394a98fa530f17a54a3a23ea7b9652545299a889af663452529889f51e6b150e5b096258d8258ea218369183590a132dca44d7a86d468a17f6b17e54a951723ee51cb35a08bd434a8c968e2a51728a51af6632715617664d154a2ee262ecab2e33d8e8a72fc9b17e5ea8c8faee4e56d4544e6a4746ca9652156a929ee7153650ab848ab54982a8af6633f)
(br 173
(k 7 13 0x1425295a8320e314a94191e9318a4a60e2b4e727d062526caf4ad2c4c547a8cb7927b0927a78b12a55ab319e618d75194f599ec588d7498c7324bd315464a56118f4f2b5668b0d92b2e79c8d939e8a365159a9354fd41928a8b9d11988638bd6765d4f9795157473c9c72d16529b2b22248e194ad9a888a7c88a1cbab1d366289aab32731d52bb)
(br 93
(k 7 12 0x58452994894bc52911cdb0a3e8a528eb2c32c22f49544931394c743586445154a53e472c257f0a4fd454e45898e59c544892a2559e979265312a52994ab35166869574f8954bc86b0c4d62a94a7e4e204750eac324c9f63894b950d1b33543a6c5ccca4d912c5131c79414c481ac9519a8979f4875e9514f89ad451f528a563c9bcd562a9)
(k 8 12 0x2a48fc9c5bd8a54a6a1b29333c67a7d6fa8ce444a9f451515989f9ac544d586314a2ca49ac552622a938f82cf07971871f15284a8a8aa4f1639d1747d6f18a549159aa4ed62a224e526cce54509f9ac55968b146598c32cd9e8f8d722b3745d2612e9347c5151549e2d1622eaf33c33ef643516c312667a8c3bac2a7aced649c36ad26cce49ac549a8cf93d15967b2a28aa526c8516636525e98a6b150cba2a6a97a4a606635116672ca59e4c4c536443e4a98d4441e7287ca42ce5e988d99ac55269b)))))
(br 133
(br 159
(k 8 16 0x55c75451372717e192bf4591f21abf5d91f55821f3621f5ebb1225290eab2ce2ee3ebf1274d8bd5fd6c93c1d0626c8faecab39d8c2b26494a9f2f65293a6a4a452c343eade8697ac1ac74517aab8f9454d5272522555686a6c649ca56c7eb65f91f09f94a1a9b10d8f88ea94a1479369715b47936ab2fe9ec328a3e8b12ad225a44e90a54d1498aa29152891216ca47d4f10aa529f1dab8a54c692d326a9390949c2acfa14b45b7ab36d20e56d253d4c63e156a90fa52af57e5456128453cc48ea124a54a938a72fef641cbfb194c489ca569929e91d29652988d32fe4f8b21a54a6e9e187351ca52ca454cc45e9b327ada8c989595445e98341869351764da1b2f4c6c229f4d1528fa8454b645bd9557186518c14276228cfa33ca3b7952bda28a0c7c509b32f4c53b13)
(br 162
(k 8 14 0x11f157ac95732ec2a0865d6541bd959506bb271424985451256d9cb4dcc61d3e3e21e932a67b2f29eb596753ccb5965e53cadc7d7b28260d74a7aab71abca444e5e53e5293889cbcaba5f291134198727b393d15597aaea7ca6e24a44c8c15867a396272f1ca30d8327aeaf42f58228e7d6c4bdacebfb086cb02912846c92230d4361ac96b53435d47b9ab759a88a6ad32797c34ab8e54f531a7861a52e52e669c3e5f4929ea38a4a95135888f44ea2182abad74f9496755c509b22c522d733648b2447d07b3aaead8d3a7b94519a7479392751ca3a7e2b35)
(k 7 12 0x7297b415253123c56d4f51e7a9891739492a2f4997aac5353d97a624bdca25e98c5e929d27aa382549f499969ed1e2ea4828d1e97d3c1928f2adaf479ac541528bac3314786bcbc54cc53a53c52a62bd94c3c4d69ea6a8283a62147505cabd27a98c5c73907ab9b335478c1123514bc20ec651d1e1a1a73d51c9ea636127aa0b950d4e855e7aa0b94a098272af4729826ccd65327)))
(br 159
(k 8 13 0x54515115315876f47c8f88fb0d831626cd7ea28ae2c9a9a66293534cc5bb8a949d871a654ddc9a9194d4a99be0d9e262275378f91db2a2b77115bbb06cf5b86c8d9b989d88931abd444f967150c598a4b65af9192a4d928a6393b155443656e5498b6597aec4c52fbd9b262862cc46c98b2f5d892b3c5b8d967ddc9aa4a98d7c63cbea260c50b3c2ce8a5dd2f63aee2a9b23ea2a1a61cb718ea2e0d9e26cb38b8c3d142ed556c97b354c44ec96be2cc245766cc344db1c444a15d8a14da765f5b)
(br 154
(k 8 12 0x63d7569129bd98ee50c52c48faeea29117956eaaa789ba955918e91a8b645458e9baa4245ce4dee611f6f10247d84459973711665b1e9f150cf94ac639cbd366b6122c7978d9196b5dbc566f6519b3291596cc34ac973122d94d95b5ad1665b1e9f3917658922548bb6c8c939c3291ec31365d996cf2dca8982c71967392f609229f09b2b65e2ecad9ba9eb38a929252adac5ca56c58e2a2bdb32f0af8aa526cd3e7345)
(br 174
(k 7 11 0x3954d16babab2564e757d2fa8aaaa6cdc544a12c4fa284c52ee121bc34962934889bcbc2857a72ca54a4a5570a1306528bcdc60e534facce456d1f09b589832972860ca45496f2f638adc9d1f2d6658b75dcbd7b452c29b863d464e5955156e7341)
(k 8 15 0x16e8b23a94a4a2de4e32c56952cf1867f16e599529397a6c5b986ab861dde6e535412da93d145b9935197aeca28bb2729b97a3f5b05ed9e56d7b61c9c5ee4e33cb8b0e9f29a28bb14d515765196f2a5677b177670bbbb8bbafa7ca2893ca6f649d45b3b0e6e56cbdaeeb5cdc4dab74f1519b9295455ba7b0e72545152a2a7a8b29112a7c7ca2951515976b26e4e95147c44ca68aaaa9a7b1374e6a2aaa9a34ca9a2aec55672a6a9f5b97b9449d519ba82159ad84dd66a327a284d94f55d6b5b9a729136548a15bb6413644a8561aca5e33cd9a7d6c59d5baca6e364cfa7d46730d26e93965157b2b14abb667317))))))))))))
(br 115
(br 153
(br 97
(br 80
(k 6 10 0x11e8d4d5271765562644d279b95a30513223379e8ab4ee9ec724e49c5e4a55a26a939ac7b3b86cce5114c67ab325229f3990af49890f888a4a450fa793723689a0c75244ee4860e95)
(br 76
(k 6 13 0x474a4a446397a4ad44b108baa7275e4892747fac9265bb04488a7cdd13728e52ccc79c8b387c44275665e9492f5222242bca38896e9d22e8da4dca24d5a126e52ccbd31e7224e3b19)
(k 8 14 0x1069d29445d4a7715652946bd09cc45414e8879a47952acc8d976aaa1e9511e26a8f2944490653c894651eab28d7a3b8712154d4a96b565353143aa743ba95661ca2252a31566a51197292a11a6b59a76229112e49929122bf22294a241ae968d9568f728774fc4b891479bc2fc77488af232914788f4bcd57a0a7d2d269d242989458ca4448a1e97598ad24298d345d94f4c61f114aac4499222b51e11e8bab4ee2acac8de9aa3c2ac73418ee12c6f15a8ccd51e91162975e8ab22a4d53aad6389108d2462a7512e4d522b10f6a5a6e9487b47a4cae9434662ea9a7e0f6a5d3cad4653d9aa756628751484989e48915e5693b591ca56945275768ec652ac1)))
(br 87
(k 8 12 0x2cf1b52c3d88fa5c5c3d929a5b948d967b5929a5cd42734583a6e47441d1686ab2ba5e94b1ed3b7287b4ee6aa317a3444eb942768b350712a5a29adacf624d6b1ac9e9a27ba59359d8aaa735f18a6b2728ea8b4b2329acee2e26a4ded67b1b26293b4b4ee4eb32762fca7254bda2898acc5fcdc60858c668a2fe63438b91b45450d8248963194a48ca533b839452fcaeaa654d7f370d92a5835ad665fd0e4ebb)
(br 82
(k 8 15 0x24c8ea24a2a649a8b1a291f8eaa4518894894542959669514f4892c553410ad2668a2c6774927a4fe3a44c995368a2ae4a28a9ea6e92acc5464e49676bb14649c4eb20bb45d1bba9334527a92cee9244c89dc493a275551c8daceb8a7f1da08bb28cab14b4ee26b39cb64a48914c859b3c9354879137a6aa48bce5633123646e3a0ab5dc7c2557655cde4e10abb273259d862aa29faa4a4a72a12c6632113258a3624ca326eb38982eea71f4949c8509dc892fd77379385bce66311)
(br 72
(k 8 16 0xa5a3654b1cbf27c4c48c95a62c754e2b4b15fc2c39aee1ce8ab1919496768e85389fa1c652514e1835951c93a1a4b1d49c5cd4f535255f92127d4e654466c6a3da4cfa1cc616ab17e8385f96331a1888b9447a8a4ecd626a30bd283354863e183219b921a181531f9fa2f198e8b995a8cc7d4316254afca798aeca89522ed8a314a919f438b8a923d4587868d9c5ad573f3950f1458c8b38eaaba1c5e3a13b484be2c51eab5154f56c9097d54ed64869a2ad5388c7c58a3e4ea8b4313a2c49d558acd6ea7250ab9095ba9cc44e4a99089cdacb5d66ba0e64faec4793eaba9cde4e16345274464e54e94523c9db59ec24e8a232935146098a9d358a7a329d3dd6c6397a5070a329394469e569a34b28a365194ecee26b3)
(br 102
(k 8 14 0x106a91ca54a9c5494e8d10f1d51eb11635d5511fc89275525389a9532928698c655a5d47958ca2d449d58a7c2f8e687a36316b1921a7aa63e27cbf232ad2c454b1c8e8b7569454dd3ed10b14fc5c56ada2dcf68aa8335898c529cbf28b4313b4f252a0957a8c4ca298ea9cc42753e63c96169321e2c60e5449d9395115258b947298f5d14254cd6263948ca636315a63aa6a2d44a7a873f27616a30a9a993e4763e0e6932c49d8b91513eb111972aa68ba6a9d938546f253d5caca8aa884fd664294c1c948a7b44a927e33431065689d4fc9492a9a45d3fa1cc6165dc4e6ee39d151d2862b63e23e6f6320e92cee36ab)
(k 7 9 0x9c9ca60c9cdad9636472a74f65d551274e59dacc6393e5f8bf27d6227cc74d56e9303caf6ba728a2ac4a19aa8c4b8b14451e2a4b14f868a6ab72c5263445493b35395462a563272790a99aa2e9d395662424ab4468a6299129409a29893190aa63a7d))))))
(br 157
(br 97
(k 8 14 0x8fa2450e72d9136bb314aea9247e7e244b1305ca262b1304a15998e47e426f2ce17a59c669241e7e47e4230446692aea7ebd2cc8dc844de4ec737dac23290a450f8f93943db26287741c9b5d85ea432921f1f0918c9829d27287b64c520e17c778faec7213a91242a11764eb04d937d645d89fa4ebd2544dacdb258a621771f90a94589823049ba3ea16397b59c87a735d5245163f3f5985dcdd4343d1b47e42b709b7294559a4244d1743e62272bb8c8b7ab73930e4ac3d552edb222e53d2a4e566d94854241c4e5624e50f6c93b6f1b25893b1f2bea196f5b2ed8335)
(br 93
(br 81
(k 6 12 0x2fca2d0c9095b92a7aa18244a5a8c84acd4d359bc9c14349474fa5d48c953490de3bc9c90cc4a4c752215258ab67732d0e484a1a8a9fa43494754b1f08990a529ea630f14b07)
(br 161
(k 7 14 0xc1aeeafc84b49396ca1f495753513943ca9a49ca1231f43e429a8a29534914b2141d0f27dec5f99683890c7d075593d5793d56d371722e10c4a9ca284cb5e9ce364e494d160f67262484d94c54a49d0f47eb243e6b5328a8b8cb93a1e4e60e9f08cd45474a642a98a2cf62e244a78fa1eb3)
(k 8 15 0x912429fa6ac117a6398247e42a123e24e52c7cbf9098e29cbf26e6ad911f379272bc9b9a96e52ac424458a1c48962778f9a35cd7e839964dd074c5362e6298533bc7c29ae6bf41c9b32ce7632ba60ca8dce429a81224727d39adcfca8a8f218ca7a28eadcfd5d4d64a3651528b3d14a4dd6e2e5251d14593a943b94e638bf2b519a293a918f9732b53d4c61eb32b62eaa4aa5278f9219b8d99e90b47e621ccb312759b645fa4a9bc8485cc54a495374f5319a90936493e9d3f5bc52dfc8fa4f2523e87cf46bd5b93cdc60cc6b353)))
(br 101
(k 8 15 0x859d45491da1936a7142a8a42893143a8a94498a242cd26d626f2524a70a47cc58b909b38b196729ae91b43e922c64221729152a8c7c3698f1b163452930f49c4fc86fa8109ea4aab23e89274a784a729891f90a943151f5be2645d1f49d6659d7b58e86485476b1565f8a35691f243294551247d252829cb05192a672a93294e91f43d4e2433962d64539133358258cb1a7c94c3d552b739589215244dca492ab653ce5422c44fa72c529d53351312cf4326a90a8d9a4c48da1e93d0ca34d851c854b47)
(br 137
(k 7 12 0xb727d554544e9294fb94569355b856952c71a2639af062dcbf1a29ac5545858b131452952c72fc9aadeb69b1678aa72878b131462a6c8b162629163d95c72a2e496ba6bc1840ad6ac8d95ad759ac549aab252ce6de2a6aec3c8e8d23e88d48c55458f8a516753e2a8794f43e73ab26b931ca8794f43e728badacc8fa529c9194a539c2929253552530f4e6ba4c498a9559a990f4e66aa3)
(k 8 14 0x56afc5b91e83945539cc43c631cd4e2b57f5309f538730fabf23ec64c52733498a928119a5fd6535296a627d530a74f9cb211cb45a1aac3992513f31a98b72fd2143d45a1a6cc58a6478bd538bd23a7d15a5897a9115acd35829a9c58a3c4fd6e9ba78cd17a911625b97a7723c98a4a9b17aa7ad8295a2b12f60e2f55327e864d5254c447d8ebd9319f890c9746a1d1d6322aa2a422dd472967f1d1d454ab57ea3087a9ce629cbfa984dd4e7354c344c5539535f85398c7292b675bd0d361d453c74e54e423c738fd8c4950224acd2bc9b9a9254f54b5320e9b90747c9097a9aa9c4fbd85290c4f1825e96e63b3935296a68bd0d571b)))))
(br 161
(br 97
(k 8 14 0x2449ca844a5432115a4888cc7ca8a83294c893ca51f60826b1349d1fa2ca5212273158b945da32589821b260d648fa6e98a4ca58b9198691923687b64a2b066a176879414de0e8dd445294253d6260c7e42952a28ca422ed8246cbb28b5b242509837d37883d9c938275323e83cfed61461132755b6428cad8fa53091762b63e26652c11514a64284a86b211b4f4fe20e4ed90d947cff095288daaca32944a68a51672b12842eeb69ea3e25ca194b066abd109a294b53d379c8acd955b4f62e1cc9d24c6ad6b55ab6a5cfc65ab6a5d14a5c863e28a7326c23aa6b66b2529294f4cfbd8b14f4cf47ed6ab32c32cab47ccf47d2cb1aaa2b25bded639cd6e4e2c48692e47d2c2452667a6e1eb3)
(br 101
(k 8 16 0x12958c8fa7287d643449f2f64a4bc2cd5b254de3e4e5254dd763428124d59948bb22e555a259a4c94d656b25e92a967b092422dea9c263e87d3c5095197a321598fa5297a85675467a9b909485395291f5452966d145e85192f091cb5151456b3521688559668ba93094653228a8db45512734126f215493d156599cc90b348760c7461d6f90a8a2c6a7d84a893d97d161e5156528b5b28b3d8bcc49e824d5ad12b353949318784c983291292755a4fc250fa289bb06bbdec87adeafe3d6715b538d89928494aa494b048ba6ab19cc4c3fa1eab9294e541bd854ca61a14b3d10659d6e2e31e2ed3e59d44b0d1cacca64228b5928a90a8281242a51575059a52d1eba23e94ab462a535519eadce460a12bb14a66d1ea727)
(br 141
(k 8 13 0x14547443ac6bf19ab70d15797e5bc4c4a58a568ad2c54e344334c5499624caa46c96262a555e344953944345c93d4c938a58ecfd7e15a72877671a26a98a630a290f0685ab65151d4994f3f5ba6cb18a913281609472957a18d3f5b9771179bdb46c93948d8d9a2dc56a72cd26a9ea72a509341abe8a51c8126eb7163a389f7b182495374f5b3671b29ec5c608af2a3b349902529772bd6f3f8e90d31aa2d7431ded171295b94b3f07f26c83a3d4e4eab22e4852a72843a9c835e89143d5217ad91555353990a824f6a2a922e9f9cac18e8932dc364e686a72a5152489831d2ca9c9374f5354a951868a75eabe8a4348ea9a2a4bd94cfd17147419365fd4e4ebb)
(br 137
(k 7 11 0xb716ea2c2c87a129cd6c6098a58839583394255e679355bd2c938bd516165ec58a17531629fad95d4345897ae54d696a328a314cf9c84ea44528b1315225bad87d126a52b68fa443452224d5e6b1626296e96b30bf17f57948b32fcb78489f554a9ab494962e5938e51626cacc4d5629f19e4d58a5faa6723461e9b)
(k 8 13 0xaba48ab90cfd3d1822ad6f15753688c12ed3e2a6a3106bb5ec9449976928bd9eca4948ab5867a8796727c55d0642153213442a57e5ed444d8a9304ad5d8bd2b547292ae51b54608c1be85dd6502304bb4996e52aae7f1d16754e524a49328c53d625f96eab90a1e17e56ca5350d9948b72fe1a4863e9314d8caa22c64256456a4cb794856ca66aab25226a94a0ca75b9294d5212a57e4a55aa39fb341e453d625bd53751225d95355b0426e8e87959a7d464231e6d56f586ce4fc8517524b7d4e122d290922ab2ec5da8c84ad2908bb518b148a6c4fa3a568ad4d89aa7cad12160c75562a4a15d946a71224d91d2b458d8d562a4b15d8a951afe7f312325898253ca32edb215351176d92c6429a85493260c742b552909cacd9485488760c74a59e894d8c94dc48b90994ab44894a4d97e53aee6345)))))
(br 165
(br 137
(k 8 14 0x364598a8cd531aaa449e99e22ca385ab65744ecd6fe4a6aa9f0c755e5298b949898294ab45baa23045edfcc09a26cd44949b3599a868aa4c113eb198c3c2f6523944fdc4a8d4e6245d5d2c6aad4e7a13e48af683090b15a49998937849b25c55d59c3db325ecd55309d2c5cb5794d1488a52a0929505964752518f294dc94a1a65cd52642448a3ad90caa08f7294dc6c504a1549123045ba6aa94ea7a2a3111594d652a967899142a0aa48b99659b058a3945ecd4b7444a8b0531588b75445798a50cd42a66a8b8b786a4c2be1a54a6ca328259d0d54e4a8e96f314a98bacdb339)
(br 133
(k 7 11 0x1623baec4891eab53d0726233ca728a98aecb19752648f93aae3e5160f53062d4d7353a0e4c507b18ab2ed07182629314359aa7438c556d074d91f26373a7a4c3b94e14a1b9dc294ef2711e53a1ca623a7d35931494a72c693c7eb61628f346a716256a6e9e29e4dc860ea3)
(k 8 14 0x41d1f21283a6c8faacb190e57860a8b0728b1f5d96d24a9bc249ea0e86d149bc75369328a49cbb8f94583d4c29b765b545c59354352511f1fad824ca6544c5c59094e6b6770b129b164e6b68f24e434956ca1290a6e6ec313146d174d90ea79454258b20e9b53f064c48be2c988c78da0e9b21c879318fd3f262629b23ecd4248726e19e629633187a0e3356d315518fa4ec60a731a6d4f41ca790f1f0bb908a99ac9d4647d452d63d957270fb1d07d2963e97a2ea88bb2764f095995923f0923e9ed153124a2eccf5ce625466e19a52ab63f27a98a124288a244d6528fb044c61e9cac586cb)))
(br 133
(br 137
(k 7 11 0x1530ad14abd306a73d2634127a3666a4c44f9cab1cd6a7152c6ad9614793aa8a525855925226db3519a95115b4d554b1aab539889129e4d6c69f0b1a9d54586ae56563556a69aab683270e554eae54e6a54e6255e7a5564f45)
(br 81
(k 8 13 0x22c9f4953d0872967a21e82a299a58d2198931485452a70fa79315054543eb71f23a23e58d535fcc52221aa9cc535669312eea7c854a2b6c729e83a2d534dd1c1cd6321c5fdac2fd223e90f4d8f9299e82fe1a83ca53516e58aaa2c4d1b197758e8e3455b1f668bd0e6bb993439710eed1b1c7c3eaee245294f6c64dafc5e95a60d6b58d3d5fd3e3a1070927b1d17e8fc854a54d5b58c6adad7526cb5953a78adada9cbb936a98752eec6bf98cfca3a6a65ab6252bfa794d123212b2a6a4294cfd452a2aca53353065ad4da9d063e3646cd4d355064a254ad15384a449fa649fa42a10fe5daa44cac66217f3f4d67b27)
(br 169
(k 8 12 0xa6cfc2ea87d9b16a7d04549262aefeb5a9a94cf49ec94a6a7a555474fd354f54b4529e516524a66a515292b2a8cd42af66c594da7d063e243414a5358694792b342b58e5f8bf65883314a0daca0dd54d5d8831559094755683755355654432e8f214a61a0ada4557acd1caa86cd668f4192c9c515965f9512d7630b7dccbf5daab218f849c84a8dfc90d84a8c968e2e65f969a7ab7610bf5d8e76b31aaad364e24d5b53c5fab7611295fab6a7dfe7f31)
(br 73
(k 7 14 0x137471375b22f5724284a8a4c61e263218fd3c2948fb3525181455515149731c5898b2c9898c83a7d362638baf85163e8713e9bad917ab8a50535d866e2d6f1f10d9888943afc5361252a624258b399092953143a9c5fa0e94a6a56e629b9fe4c5ae1219a41d0d4dcfe5226c8fc24a59e88fa1acd9a8586d29ed1cbf9365a545244c75fcfe6363)
(k 8 11 0x9893d5fa3f2727a9a94d5866347116558ab262b3a6d7e13666a2e0f3f13f40927a38919ad3caf886c9eae155c7af64fc9c659370fa78ab3173f0c5262b74dd3d071355053193b2ec673129a289b2967a11f41d4e7305bb34a555d3c336529b9f89ed3d1f9395726228a8b8fd3c47e823467aa295b98c9cc590f5be9e4d9351a30d93d1ee62ec60aac8fcf4ac8fa84884cfd362ad415159b2911f4359b352a2948d94a63e5052911ed19ec9c2c3694f68e45d0d938bf9fcc6c683)))))
(br 137
(br 77
(br 173
(k 7 11 0x68ca525056adecf350a94c5458693d516ba272d92724fac448b4494aa66b271355153d93c5c4f64e394a0c36522730d9292915a7293f2751468c566b4f145939414f64a43ce50e5a2e3d11566524449f2b4e55566a4555f61c8a98b2798d4c5f96e456aa2850d106a90ceb39c858aa48a90d9cacd221754f4e55a152c72ce869a2a9ace1f2f)
(br 73
(k 7 10 0x1192c4544aca85532921a4d55254d374bd66d9135948abca5cb45131a889d9e9b2344e50ca3de6ccb94c2454d662858e4dc50ca4a9cc5a2284d1122d99ac546ca1231d359789a935bdca6a70f2ce869a25466a26aa93950d346a64d4d123a48b1e6f1b)
(k 8 13 0xa92cdb33922aa8cbd450ad939159b8832b65f6b32c3465e59e6ea9c6c9eb3a2d6b345f0e4c52a3953521c9f23ebe0d98acd53d2529ad1472a6a86ce69e34492a6ad90d12a66aacca4b599731a98a1364b1c25450a5bdce4a28ea4895a245454fc9c2b4c63b98f1b9b868a1a8b8bb6b0a94895a81123110d1a8a7aa527b3597b3c3653d528c351894b14366a227e7a94b1d5212254d3f3526257c9994b9493a8b175889491758cc49ea2a94a842ea368f569fc49c4d64f6b24e43672a2a137b18f1b9b8a2dec63c6c4f68a446aaa8dac2b6f68dcdcbda375f97856b1d1718e8bdaeae6b)))
(br 173
(k 8 14 0x115162e5098a52bda993d4a53172a2e53e6aad27a4f64e4f62a4f6124a50da2d545b94a2b4a55e89d294b172862a52b786ce44694a58a6a8ba1a2b4c56788730c9122c6b09cb3487a1c918daa43b91ea563917272b12957e11e45d4c929159ad3d3e31d0d2733521ac31a286a6a7d5ba4c9a858a465e1de3e0faa913e911d454a4c89272d92a272ac4b64a48acd487c944465292a63531632728b1f459392724f17a5b9dc87a4e8fa2c9f3da8c54886a4c4be72976187921487a72a9529393e89326a43ec2a2a042656262a3d0d4890943cb7a1f39077619393e8c51dca322a9f48c9c56c7cd622b5539493a9f391a47d2129ca94456622334f49e72914590d395171b3350e55fc7c43d394ecbcae9398686c98254943399ad3cf6b3)
(br 141
(k 8 13 0x19e770d99adbca2d9c59e5f5f14a5ea1a9a8b3a3d8f3709aa95b22f4e5589356089188d4c9c8b3ade9797858eeed3a2c9ca3a8f9b929546be15252ce44592eada9b2c9aa1a395354376e4d4bf2dcafc7848aa4a563951536de514a290ddbb1e770cf25cee5fb1ed65155526a68d46ce434b9b5e5fded67af8afa3468a1b51314949a2284a56ccd44e4832458e2455ea9a986cc344895b350a99ca3a48b1e6e93)
(br 69
(k 8 14 0x5f1dc62a0d6f26e6b0a59baa67f23e212af2f8c72dcee2c4b72b57e9323a928afc7915af88322b8f57cae9396f57c6b2be939b9250964195ea6445258facc0ff29496a6127155148ece66e939258fa8c65ea6358a9a8e3e47c9492984d14a9c55278b139a9a6e2a5122229aca53a4e50f5893753c4fc9d0f6292743ca6d163e2a66f2a7592a6931a24e4d150963358ab2c233396c8556a32743d8a54d0913b275167a3955d4d4516ba9ac9c4d4ae1b335b7887adf3549d3c4e4d13666a31663538a856cf5414c4b19112c4c1aa898d4d5b271414c6a71543e3f6b)
(br 61
(k 8 13 0x15f2c2af8a2b3ece516df2f32e314c195ede4d59f4f18a4e99f371415169e2466f1f0b3254e54ea4eab9835bccfa7899284c19bb0c4d672728d665cfe25f39b78a2a733749c27d6641d3d9e25f634dd4f8fa8c4d6a2a0a9a4553d4a68a45eae2a50f5148ab4462a5e878a333d6f8acd69e4566e8fa4c86ace3b9671dd17498bf1b24e9dd4653c72c9c939b29ed14728b7688913966b150a34ea4e4566e5150da7ce5676b094cd4bd5084c9429d5994a274cd294949f552cb)
(k 8 15 0x8f84f6731c5b9dc5454116f452822dc57ab16c7397a3e9ba4ca0a12505559c8b7a28a8ce555939614653d2bca2ade939dcb7a4e6eafacc47d8e47d6630cee0ef2fafaae4d47731c84a72b39ba8c9ea324f53107fb3ae21fea6ad5549fa893d0d2ad27d522a2a6cbd5753e1e2249d11f0f21e3ad544a49d43ab455cd61f5533fa7e4e2aea99bc575539ea62a0dac6898e59a4c54e83591a258856ca543358a88525ca10faa923e8a93594a4c678a949d53948b3aa6ad8f9fc8c863966814d6529d24e879274fac68a252ad2748922a22260d465262a64a88acd4494cd58288a844d57a28d664d53eb1129668fa52aa672cb))))))
(br 97
(k 8 14 0x58c4d527452da2ee8b3f2ce28b3da9a4ecb13db3a4e315074953da99ab2feb3e0d6f9fafc3167a13d2fdb294d8e6a1b335a29512dd6d18e9a951a6d8c546a64d551b3d165e5453d252614bfa0a8b53938b72136d1552b5072709341b17459fc7c2f6a28c935426da4a486ce48c8a186cd463cf6c61b28c9970d0771f4bf9fc7d2518aaacf64e41c6cc345b8fa5fc7d3da2d6c9f8509dc8f6397a4d6822544d92a47b1cbda8883936bb24426d776d2831d13745a489117ab12663214a4ea4449c5c95142bd8a19cb1c47942bd84863ce4284ee4daec5097e2ed3615e58ddc591cd1e91888509496cdbd1f17751908568b7509dd07126cb26a49a3d8337)
(br 169
(k 7 10 0x2922f55665d449f887a0aa44d89b29c4d94acb5496756ccba8cf4af95b32d372510726b0db6ac6cd1365295e2a45d99751196cd176a58f8cd2be1a304d1544a52be7b4515a244ad17e3e9528355975314438a94894a835d91f2a35b868bb2fccb56e4b27)
(br 73
(k 8 15 0x1cc2867a928734e4cb1ac7d2866e9b09b9babc47e7e26eb6152bb2b66f730cb8f8ab32c2a67e63a6e6e31e4b932322ab5b9e8c7122a92ab179bd8c4dd5628e56cdd254d95b4351f15b370e65784895b374de0c8ca6e8fdceda56c9ac349ac7c569b24e58e48cdec6cd0a92dd768c856a72ab32c9c996bb9b8732cb731ca68d8e7a51d0d28eadac655c7c26d2256cdd9a52454c842a66e9ec24272bb83a7ad95288326cbb57d146c9a232e7a2bc3198e9b64d63a38c5136bf156a79f8af1a22a4c56ca6c658d12a4d94de4c2a53773212505b260d8e6f1d)
(k 8 13 0x57cdc60c742be6f450529de6e5fc9ca2a3a335454766e97847e7ebf93aac8ea5e93b2c2ee6e66a3a19e5dcdd3da28bb2fccb93a6c438774dccb49d1d2bd762bc47c7ccb559194344750967a8e5dcdd074d9274751f2fd0714a8ea4ecb196ab22e18b37678fe45d769b39d8c9394a1cd4e8389fddc7327e83abc574ad8fc9d5651c73658b72aca2d1d2f24a4f525b3afccb24a66a8a4f52593d6d074d88f97f3f56d450a79fc749296b18d5b8fc9c47eee57a5ead93d2aa56ab71f93aacadb2c5da7a929965389ec9d45ada6ee623286d6d0727aada0e49e3ebb27aad8a53349ac9e3eab13d84a8a51e3a47d3d93b2ec683))))))))))
(br 88
(br 152
(br 137
(k 8 13 0x16f19c9350d270c1ccb4b3322a56e8a5156130535a894530e4e4ee86514e315e9d91c9d97ea1927651267308ba4cca5292a9f4db2456a22479c6456a62be8a0bf38d45432a6a2a6d9245469a873f4ccf36917a26d2655cbd2bc3993e4da4e2a50e4e55ca509b38e741fc9babab4abb068a27d3b99ca44892a1c64717a4ad944da7c2b93b2f6be2874557e24e22764fccd2712f47eae4999150d5f45a684ed36652f49560aa41b6ca9ea8a569420da45d5cb8ccd3a5495134d432a43689357a669b228e31b45f8bf47a6e71d5c479fd33136a18bd54d14c22a543189549a64ce86536a3574dca6c9ef339)
(br 145
(k 7 12 0x99ab69254d1424ca36b97e59ca4a790e3b8bfab9391c6a24e53755e86514774dc94d5e6a24d6e5d487d3452ce552e32aea89c655ede5d44997ead0ad306af2916ec908b578e2baa9a60aa68a16f49324ba982a999c7c1169db0cbb2ad9235d3716ebf157b2d0e7214abb2ad5317)
(k 8 14 0x11122cbb0daa4b175b2f6a7d2c5da7e2aea6d153fa9a96e32a62a76924449952a39f94d4dd5390cecb48b7a49922dc934ed533328654d43908e32a6d350e7e1c69b50e6650e8a2af452af3f50c61a422de7f3b0917197b1cd873364861d0c4d97626da623d873349c1265ed0e420b7adb8d5350e7e26c9123d6f54e676909b9fa6623d7623d86c93c8bf1574d96e1269ba9b8c478b79b89b5fccc34d365bcecab8e3b294230d5e5ea77439c88f9265ea7e9cb8c5ed0c71a733b1765589b245c73354c5c526524a53aa18bd9ec8b13755e2e549269b25ea788ba4d36a894d54d6c4d89bafaa254d2c334bf499425ed0dc626c50d3e5b9269dacc4d93b529492a522d3999431373329f4b14ab0a529bced870f)))
(br 148
(br 158
(k 8 12 0x4d96cc7e347f1366c4c1bfa5f0f1365e8e24d5275688dde47160a7216d8d23f6955cbfaaeb0c3c7f2095713657e243695eabb0424cf3612af392ae04b596e43d2621e93e0569b08a3af430a8275608c130c8dadc7111238af461994579d53244e731d17a4e8bde2830a64692255a2b582304aa22c591a49196956a721345560a248f95e5e8af26cd20ca6447c776ba4e4d95e9dc4893a1c474998f8c1ab8c19db0c9b2468fabce21549d26c27626af54d14a495f525419d88923d5e55d3b24689abc578b3d167649d3fabec4e2524af4eec255c38b6eafced4956a72a5)
(br 155
(k 6 11 0xb7a66545c70f17e26c7f28e7299a761b53328d5e151c2ade5f953814757a6756114b55abc4c4ee422ccbb93a7f1f)
(br 143
(k 8 16 0x47b344e9a4548bf4ed14a497e524af4786bd2445abd12a534a91aae16ec2af35d59716554da1a4cd276a5112a7b5e921465dcfd2757c44939718d8c3446b69d84bb0cd71515055d5289734854de59d6c68a5713a4b90716104486f2aa912d8d14da5a54528bb18e8b49474b12f50e76458b750e974549c619a721579c43b8b35f88eace9e22c54a4d12c1246ab9430b7b4acb9d2ca54ca195e8b79c58015ae618d2153c4d15654d59b7928b553686915791a6a5bd1423489a2b5c5baa224e6a46d3fa1b344849234853d45123ca9692ad14e5ee3628e7e938e322c3fe04822cc59c6c85af6abcfd273495750c53afe48d8ba18b79794b2475b42eaf9f14e93a266b95e67312aa85b99ac32be9351a28b727e93dad434bca4d5e3a99)
(k 8 13 0x1492f461ceca4a765ec2c16f455794b232ce6ba2a3d93525ea7ce54b4ce2221c59946afa5e28eee972a297abed715251533af887a7d9e7653d394ec41135a7939c09a4408d721d271d2b623d67438ad2652e57d2f6b95593d157a5153328647d3c35aaaa19af2f155a289b23e6727578e33445fd6d4f28b43133719a2ada9e35e879d28631685d0d4f56e8b9111d296724e527a1d842de770ee4b9ae9312691abd9a2bb8b57caf4cd4a57cc10772f55a60d456717ea79835d15b71a2d56af13))))
(br 144
(k 8 13 0xa4ccd3f282b6b5d1d2ae4e542a493f8e9ae4cd2357d3ca4869a9eb0d1d5b9cd144fd33449929cc9c6baae28b57509452eca8c8d5e2ec912bd7a53539334d72a345a484dd249c93950aae2731d51692cd2aea497ac32725253991abc4d922618c32462e51c61d3e3655e473b71d0c4ee86afa4ea8871ced57a2aaa4d46bd54f224ea12bca8ced9228b432ab5f2dd279c8ba95a8d2dc4d9765154f91c1c26dc6a3a671b1870fa4cdc0e7536b94d9d90b5369e14b693c9455ec61d3d920a52be766b953a2dec9b96e54d37528695791b22d3b669ae16ead15b2f54e8a730d19676d1866bdd6362bdc642ea64be8b4fa48cacfd3726ed71a62495a50d5338e9a38ea33b149a98af71d3ca6aaa9bc9c5286fce85d94b3bbc89dab69264d15131f)
(br 156
(k 8 11 0x246cd294ad95b52e6656d51c088dccd5166951266519ec71a36d31364793b5752c4caf95516c7f2475728f024cd1b2dd5157d276687f113c2cccaad5ca352cdc559455d93317b1b177079b8a2d0c3f8b7a2c8ca2cce7a17a889fd6926f574ccb9aaead93b99d1626c129e8ea4e2771748c8e8a352c1e860c246c6d256f31d29e61a4ea52468bd167a4754f5148dc9e6e2669b2668f13693a84b4aae51e04b4a66519274ceaea528623ea31d266625529a957a18a193d1626c9)
(br 160
(k 7 14 0x13d0e346e8aa1a6e4d95e2ce4e28b81544abe663a99191236b49c4669948dba89dc7d434f54fc491d45d2746e9aa929e46e768ed241798dcdd074c93b53c2de76a7c7d07a4c44a188ecce7a4cc599564dc6c9ea3f0b4c84d9673342c4dc6d52c1)
(br 164
(k 7 15 0x1374d54f097a94cd8f92f3363616f3d50d0714336a64cd11256a9647451a63796e879338da4648e6a54d378a9361a65dc7c41d434ca9b235792f28a9ec6c9bc8d4b3b27a1366d2548d4ca9b1d26e28b1d46ec223630e673523646e7f1da6b246682de66e327453d4e76544b74d69e53d536b9238391b24763123b1b0c8dd3c26ca52463687cec2dd358db5e6f11)
(k 8 13 0x52cd53d12b1d2274502ab2827b81594e345c4aea2369aa922a8e826ad2c4d169a13f54e8b8911fa2d349223e4d475150e73d38a242091f48d270cb13a2847ea77911a3ae663a9927629733899138389da9f1f4dcb4c4d9246d27186ca99a52cccbcac2c913f89da4f238d0723e99c4d374c89ddb49141d372d26493335aa8c2a2f270c324d9a52ccc49e6e49e3e11f334d52789b242ba491e54a49d92891573a93a1949d254d24d533cca6443e769f96d2e6b6c4d4f99da69a1865d9c71f26713075669332276948a6455c61cccc92264cd2b952a89fe252247d3752a26a311)))))))
(br 84
(br 148
(br 141
(k 6 11 0xc9294ab0412154a4cc7d491573b2868993647cbd52a3a07b2654b1f16f3b689c4674e24295a0cd2963e8996c7fc0a042ad0e4db048ca8616ecd29519a289ea951db48a53fa6741)
(br 135
(k 7 12 0x9db2421d2791a76a510a5e87729d375989b56b3c85adc49a7651d3b8fa1a33c9d0f79b2778916f65476624ecb79bdac4f531439313e851a1c215c67d1269b64871214bd136ad67851936499c4992a2988e28510238d4f4f662bd10ebf5292334d6f572aa86a9238d4b4ee62262a59e8b338e6f2f)
(br 137
(k 7 13 0x1f49b24e99a149347c5a4b61dc8725e9749e8a4de66af12f16eae21d460cf3e9c446555a8a64c1a28a893b575164e2769b276af999519cb241c4428e3313e96b1466997e4c53f5718298cbc40c2469917274e50e27293d5c60a63454cd5ebd07d47dc6b3855ce24cd15272ae9dccda2408aacbcc490a4cc7c59d71aaa1b57312aea6ac2ceea21c67d6243d8bfab9a624d7a7124e99a1662a5)
(k 8 15 0xfacd27e679569b26693c34a893b668ab2de1225d361c7515054b4313624e852acb75054b3d2ae2af3150cfe15e5bd0d3110e5bd7d4709faba869ed3e8a2be662bccd2967e5467216f4385c8c98a82616a2ae89316ee30eed31925296e5bab85747483264fe07127a855290e570e31d0e256a0c38a654619e64b34a0a94294cd85b8ca0ae26099ea3d2c578a52bcee2bef72317a33a7162499529891c4ad67d4c2ce4652ca8d4dc62dca59ddfc334a5858e3a9949a58c19dcbc678712b6e22938915e992b6a260d0e8a294a1da4a1d146991d29577570fa48d0e4ecbb52a8e7e50c1dd5369d5c69aa6bfa87451fe4f1f))))
(br 96
(k 6 10 0x85adc85aac9fa7212b3da288d25455a3e664994e2ad12af1134eca0c6d7685847c2d5687236194a74ce724ce622828cc2d569b)
(br 140
(k 8 16 0x1a479244559927d234988649f4e39d28299262a0ce49ba36ad0eab24e23e885b250a4686497a468a28519e5b97a71d88b7216ab2f5324dd5a1c71341e72324b70a24688d5b9561f593751756496e55a6447a6ead2273912d445690d144692355e136133514899442d2f133b14e6a2a4974b28772bc43ec539a89f5921029d8ee7d23640a1caf5b87d19d718fe32e1649974a0a633921699559845796e46d7a2dd1b2ac42d57b14291342c7f1569329d325146796f1b19e5b93f3756848dc655cc455d46733d081569311448138891cc5419c87d21caf5b86120445e724cd0b3164830d044ee7291cc48155a7456956288512b4bd389022ac5115942af52289)
(br 152
(br 132
(k 8 13 0x2ee6929a7b2935329aa28ab514f6516a6310f6a9a04a28c4d34c4d14f69791749e822bcbb15e5da94b72f491a4eabc68bb9a49b956a29eca6a8b53bc9843e8b71c8bd1851e40957652ca3d93ea4937a994526eb3aa69fb8ca2aee264fd650e3bda927b038d1712a695b5316d9bcbe3e27d3759d4987d44528a5898a52dd6f4e53f8b89fc5d6f2268bd4d1e43c56c7c8facb17a295b50d3b55cf48f8a6b8e4689838c8d13a291f08371a3f2344cfe1c69ba14ad1c61e9d)
(k 8 15 0x1d254af3344e4fa4a90aa10e24897a2ec97a7687a468fb8cfa44d0f47c736512299a7226e9b2ae978b29ca7ee32ed33898e332c93a15895363e21497a6a47a8b8928a9bd361f5111f508c6aa30f0f6a9ccc40881ab8ca194f649a693319444e669fa1f571ed0a28e99c5c99c4e729d1c65588f275271c73f0af148a1bcd171238ca8ccd27a69131434ceae3297b179ccf449a268fa46878cf47c35534ada2a4e0d24897424871d5c916496e7d192558e6ca2ecb7126a526691aacc223e93a7e87e245945d21712ba927a6b2559a88c92dc4fd0aa510a6793e2154a8f2ae7ad1))
(br 156
(k 6 12 0x227512265596e5ea854119e99aca44e7a13744c393e92b792276522644e8a49cfe44e669d04ce26694e92b3d5093b4752712f274bbab94699c4ea2c9)
(br 160
(k 6 10 0x16e67c7d6526647e8a93852c7ea2b28e48ea4e476373d27628549d08e3a8aca1fd3a16f1fa187193b1f2ae488ff1716314b7b3f9231b9e91727a32d454ec6e6f09)
(k 8 17 0x12f2ca5d90bab96e9da5f432ae5297a5b96d237892765e5e4a19d85ddc67f1f09d55eaa234d095f7727ef2accdc9bc742cd4a4395e38e6e0fea58d89ba14a5236cf27d1e2374d5585d2142f4cf8fa4f91565222ac9d1c4648a28516e5eab5433d24e14a6496e9999e5dc8c5dc9d2f0bf2cd815296e6254d64c7e8a2671f48d2722623ce38fe449bd566a4dd4f2469b9573b515279e8999899fc3499a77792a655cf63a0bf7196f434dc9b9539d8c4e456d9fc7cb6cbcb6c745149d9d8a52f4cfa9a4e2ae3a2ae5f3d84d44bcaa215b2346c71a6e5b9752654b1fa294514a55cee7a124995363a0ba5290b3d284476ca4767a9113b2bccd8f8af4eccd918858ed459255cb746c978b72f6765449d9fc7c47ca1bc89117aa14493a2654355c2154a5e96e4cc7d0fa8cdc2b4998fa5e284918dcf61349)))))))
(br 80
(br 144
(k 8 16 0x53d3b14393a9f555154d24e21727aa927a6934a0a8aa68e3a1961515419ba6249d43283374c49b092664cce391a1e50d0d85d64b8a822bc26d76a51359caacd253d3b0d288c249bce51a5246b90e79223095e83ca930b29c35cafa2a4ebb15f332b6999234cd9e53cdc5399e99cc45ec7c9a294bd1646b8710f685529e488aea42d2467a6671ce47379042cc59249cd738c6695f331c7432ee87cc6b26645b92561a493715e6bc1d239cc5442d5642c932ed4a5b887cc53710b6796e5ec7e124ed314dc65a9f1f24f07649752eabe945112fa2dcb38910ac9a4d442ac9b9389b9d871a14529ae5906a609a6b22b2a0b8d4347d3184884aecb307b4d90eb717659a94f24ed279c9d42960e4bd3b8fa1a424d73f89bb2cbb266a18fa86a6eab93848c6f67abc5ec245da951a294c12bc8ba168daad3689)
(br 96
(k 6 10 0xb709956489a88b72ae9a1d4792666b112163499a24e9e96f0bacd0413d26d27132ed9245d13accc49891326cfeab85bcf68a2ac899fd5731e2a334af26e6646d4f39)
(br 136
(k 8 14 0x11346d36bb1221f4913f9393891b44d36b324e4da6aaf2a29a8739389f24d365393522e9b1c55ec9113544a8a34999332a91a46cff2713149c4f91b1399a369b2724e4c24e4ea526a3355d8bb1c48d4d55e5e487a268fd443f9367559a949a85dcce4e2347f9184c66671a6d358b89acde36ab22627299c4ea25e551052ce6267f9a87741c89154448ee7f939511e49914a98ce4e247d274244bea271a3e99c4d1abd07b3994a5787317699a94d726e364ee2e8793b21f3326e6b9672398891cc527868af292bb24c9d9ae57a8c52ace3eb7)
(br 132
(br 152
(k 6 11 0x44c2b4e354d4991d4422ebb29d7a45d57430a55d966a5a8691c9c505438ba7647ce345d4991adc126a5568cf27ca5579235b9c4286ab32cbb4ee2e24c9f296269b)
(k 8 13 0x28e3256ea8c8c97aaa19e1548d1fd772fa289b24e97d45439cc4c5b8992b6a24fc9d345a1277790cb9776d9797954e762b76d9fd468a07f23532bd0a245532b7a492708763adc32cbb308cba88c73aa94a79515b54956af6831f2ae2b499dc856b44c9bcac254d4355d1316f1fa893b45d2f2ee4fde55923eb3a7f51a285bc8d1f0f697c6e921ccaf16e3d8bd46a5f1b25f130bdaf96f179c89dc5c1d54a2cd435bc6e833707b5b8a726d4328ab79d85bd0427d414d96f179b8bb0a5525414caf4568fe38d445e94b4308e2becaa78d7514e6b78f8cb16f1b14f558b78d9639d9cc5e94b1329689a76b315743938b32dc2ace6274ab499470b17a2ed4b1315638a4e5bceca293a55d0e5f3d))
(k 8 12 0x1f485164938fa7528b9907d9a9279e897a3e7da2e2442e4e49cb3590ab5da2451527cc951c490745eb3411365b8911e427a7956a9a69accc455a9e48c66c6d1fa2897a3e91a94b79d92398d2449e7a2269ba3e7d9a91343d1fa289ec6d1f2bc8db344be165b9373ba48cb1362ec9d578489c57b132a24ea7a2de1e2ee4e43e672328a8a8578c76227a9f54f0226d232f4af48c5c244b72bce242a9b1f988a195e6689ed0d33989439dc5c44a7a66a771b1434d4715295f2327aa184eb2c57936bb839474f6372707b1564e27d3b4d89b578a8cd5275ec4e72c9)))))
(br 96
(br 85
(k 8 11 0x7f22450d1e41aec2bc912629b99a4c9d89b2be6611b454ed762149da3a8724e470709193a3a21c913a89eca5124ec9dafd6f17a10a9b24677435397625f192668c93d41e769b13d41d371d49c6c8e91d53856d266b4d91e10e489644890e266934d9ac93a3e0e0ce8ba144490e488a720c94a6d9a938690d1578ca4c55e3283a144188553957106932f5221418cccc8cca5371d17a55d1725d0a86b0c225364754e83cee86286c328a9fc749d9a35111d30d3249d33acd0443885224ad4dca67b0b)
(br 91
(k 7 10 0x2531f0938f93747d773b09924d865d84dd36bb8b849b0e1f3311f4984a9331f5991f5dc8c264973f94e2864f4778fb0d265d9432ec9ea32934dc6c11d4992f1f4a88510a5ea2c86a4c214bda1a7c66a3aa1a5d0610acd0d749916731268753886d5c4f485a1ceca298e8d8e61ce7a29f332af2986a4d370b)
(br 94
(k 8 13 0x89a2c89a0c8ca0e4653989a1c439169111346831c8c89c5cfe30d1228b2985a3c22e16971232530b27a8fb0e8a46d224e44bab32989889ca6629311611713129569070b3f84746921e272942d1222e9ea62c30d79491f132447349889a3c899dc852269b90e895da7c1dc83129248d28f46888a471f10746aec5dc4d121127323d26af13e23d1b4988d214913facc9da1e2874528b1f14394a833d859431ee3657849c2d0ea7)
(k 8 12 0x1332148dcec4cc7c4aa224a50a464a1a5e3e7f25299a1e454489dc978d8772766b8ee50d2f198fa4c23e32a091f949572150b2531f3f8710b28f10e8bc6c8d9298f9cd264dd194e45651a23cd32944ab4998998fa2e2331f49888ca5172529092788c7d12af11e9b88d8988924c958f894c4caba774304a91319a289394c7c4d51b375688f50c4453589cdd3e277132770b46d36bb1024750b4a89321d0a50d371024a92942a6c4552a7311910a9b89a0e874f90721cbb09b49c6c4491624d3647d230b53847c4c949c5272269b2269114e22cea49936990bb194739b91e4cd1f94a155ec9))))
(br 76
(br 136
(k 8 15 0x2ae8bcdd0f16e59c6c898ab2de2e978b32f63631c7f2ab5791ce42833b8b8b745e462ae3604dcee6a93aae0f15246b195e58d86ac855c1e764bd1ba784f946bd2be26276a7a4eab2929ccde2a41d1349889a4e9bacc8b992af12f57966a5127839378ba36ab2dd3b3313a2329d24ec957935247195995127493a249aa4eaf1a6b3528891c6af126b328d7a0eea7c2427f5ba8a6a276927d25ea55bc7c5566e13ab32de1e2ccab8d82748924d86af23297acc939a69a93557966a50faac9594ccaea949f4492f49af6261f449d86af2cc3eaf4698c393a6aa517748d3b6191a97ade3f2926e86a1e46527838871a659ade3ea7)
(br 104
(k 8 14 0x26c24e2691abc43d1b5383ba169322ca38fa6e03fd45295263e2a294a931f49c74fa1238fc7527438a70ea7711b9da4e8522e8da4d3628b3b52ca5b4d1713b474d63a92645c8d5eb71354f427b81a9d163e938a2d4c7b91945978b32ddb923f818e84ce8a8ea4f5116e579667526693cf68223b51053ace3691a3f3d2269223eb714eb31263fab49fa4e91a26af94a9485a468ba36529152473346e3a1363e9fc739387325ca30d61ed4e4496e761298683a8fb0b4be32cd08ba6e3283cec4653d99a3691a2e83c752624c9ea2b4122b492372934893c541f56e24e0f2345d5eab)
(br 100
(k 8 14 0x1374bd1d25f4514e5597a5b8a79ea8f39216a3c644f63629617492868c8a72dcbd112a5858bd89a1f2917a5ba161e4a32f4b72be52711454d6322f4ab9491916e5eca6c2812369792fa2a3a5151dc88af29cb391e3ea3f8121646e8f618c89d31647a3f3d0bd8dd844ea7b91a4a44a1a3e2af0b49c7f5294e2947d5e824e27195791f43c8fc2d6e2bcab292466eaa69645396e5791948d07558d4558ab2be8a4650b26e126517a579568930885a46b723291a0eab0fabd4091f27247e52a50fabd2869ea468787d6263eb725299a0e8fabce2584710a72f6162be2629caf83a3f1906a3e8af32d252351)
(br 140
(k 8 12 0x24e2624e3f5123f4128238922a323626c8da0c4a6168da9e8255d3b10b22ce663c7ea2b71065390b08329e168bd0485a0f513089348aac8f8e2a091f48951504915787d1c49151853d0422e3e18f1f1dca785d441de8a8da4e84a056e4d469214af28aa0907a898457a448155a74a890246c8fa76b0aa30b6689b216712061227e213453361650c938fd444d53a3f91f45d1b49d04478af4e91f3f89d1cd1b49a45861270b45c348cd49d05511269120556ad1154a4fa4e50b4a63a116af167719271311ea2c2ca2945d895b1f0fe2089fa8c7f8e87a71a88694f515217511043f8828e9c6822dca714653a1c42d2744e8a29e1229e3a7311d519f5021464f9662bb8c8f93e7f22a2051b5695e59a4d22bd)
(br 72
(k 6 10 0x42c8f9fc8fa4c57a74ab08f2b485a4e3f90a3a9dd8647d131fc7149d8ea51464f90b2949f3f88f9dd26bd)
(k 8 14 0x4a45694323d4a16f0b32ca70a585d0d7b3d0af5e88f52c4c49d435297a43d175bcdc50c94c4d265b82be53131965998e56f033d4dd4a710779188f9fd265790b558a4c7ccd2756e24f3d4dc4a95a57c4c9eb221fcd3448b71fcd3a4c7d4a18594a8a63c7c4994a57c4d375e847d12a32bc1dd46cd0a78faf48fadc1dc890ee71d263e516264be6e30c85c752f49e7aa52885d094ab63e9323ea1a6f2303998ead2763eb70abca62649e7a9b8d3196add5c3b95e5998e7b8fa94e35122e2bea7ca45297b272532f15a1c54a24ca75ec6c8ea4e2965f179e8a32b41c55a9303f94e410e6639c549568ad2cca74eadc29cb2164a2208c754e92bd09d15a3b984b2a48774f41fd2ab72bcb30fead38a963e38c5b89d1c54a5ec6c4ec5e6f410e32825913a718fa6e2dcad52937558a35fd434556d2db412a252947134dd7a81))))))
(br 72
(br 136
(k 8 14 0x29c51b0c44d6653a7c8ca0e127198ba36ab098c549da4e98ccd5630cab5190746d4e48d1357b2464a120b34907114e595263f090e2c9049a487f24ca784838a931f64936a21c42c859a8d244792a53c24c20e2989a479167093a8bf086b0ea271186559fc619572744a945988d57dc647cfe4988dcd62a1c65196657c7c33c93564c999c4ea2524c226f511197191eaf07d1adc647a7cab44af44649f24c46e32849d48c9a5661ed5e226af64827c938c88fc6535348accdd2746acc8f89bcce26a32264cc4ba58f624f1f9dabd864c49ad243c9049d9168d964849c45f95e895289bc5ca7a4f071338cc6d569d)
(br 100
(k 8 14 0x4763e47e429894342d35a48e30e2935fa948f87b8987b91887c5489ccc4dc2ca1a1618e329ac7d86a311d85a9a4546a0894dc2c8ba46aea86e3181484d6a1a62699d90923238e868388ac66462871985d5c91a2a8592144cec9191d4ee168dd250a42c552369b53420e1691a368549aac156352868f9761647c4da9a938da9c9887149916113a89f48921689a2c44a0e89a4d3e46498d0d154cc4191d4252747c2d5611f48e62710389ae168f232858e28351af450d3b8f917116a8a869a9871f9183da76a324c8b22a5453199a6e26af)
(br 132
(k 8 15 0x46acc91abc57aac4652743a765784db8c7346d2615926c2d3d22426dc624a7715349511271f1a130aa30b1c63f9271546847cd247d1ac32cc45d23a2a6eaf678aba14932173b55ab442d4da4856947238f8399c5264ec7b5787716656a4c91abd9e2bd3e524af24d569d0935395610a3bd5c9ed2471cec0d242a3c772b88f1de920ee8f8e9510e73d2249d41c7d8652498cec9d29c8b869ceea2a1a4f1f5f949246899a6a1a4f1f0a8c8d1b7193a53ced664c44dc9d9d8f645c7d170f645c4d5ea52364f4a5cc62648d1346c39a369314a48c93599fc4592634d275295e898f88bc8c50d5659c6c5994631d1b49c4e2a24c892b49f5048f2a2529471f23e47cf447a3e23e7b431615c68a28c9fa8c4e16bd)
(k 6 10 0x11b4c6928facc2b343349128c9431968a2b5595266eaf0699d8690bf2ccba2cd5b1922526067c1f12a6c8d1757aac90a624c4ea9e9574ec69ac8c4d453da491f2bd12a5))))
(br 68
(br 104
(k 6 10 0x24c3da8e3e093978f685246a394a944388ba173b49d134d8cf4aaec47545a893626e4e49d2a23e7b4ec9483dc7ea252d3ba19c469c9d4aaf10b8e9364464e1cc7f24e8b2bd4a26e23d0c9e9ad2aab)
(br 132
(k 8 15 0x2bc21461a8891abca33895149e22444bb23eaf6791155a745c529a88d31c694d5e421458fdc4909a4498d246ca4e211b510938fa6f2109335a3e71126aba059e0698ca6f211269da0556ad0e240aa255c2af29a89842fcaf479c494a041648f619295f88f57c46261463f9375f1474a6c290d0d272861ed57898ad2fe1f519b840d0cbaa9a0ff452154d252ad308ad4084195f45474e3510d31fea230e4f110631c596525765d4a2a0d49619435f94357c863e1452911e7123e308e3519ea9429652a28a59b885ca67a23e9bca456a737110f47946a22ac8f46c4991e578935394b1f18646d7655cde422aca50fe45ab4529564914e55975022bca711b3715e0ff294fc4e22bd)
(k 8 15 0x12f4a42be8b1910f696528ca14ab94a2771744e8b392868c8a5273459482a90b52ca6c271252810c32be864ecaf4da4e8c9592deada3f45c490d4648cd1549556ea0ee9d9354924ebdb089b23f27a68cd294c32867f28b1927615f374662e53e0e9b49e724dd191f4a30fa9f07f9ba94af1598c91d294bb2bcc29b42c84226309f56d8c94f4ec99947134d9611a489a6e8fa956d13b296727d93c44949134f61683a1e0f4510fe5392e4d921479566114fa48af8cdd4ba49d1926c5299aba8c4318fe8e87315f1f11caa2749f2bcfa2bd9a5114a238aa3f855c2c22c1d0f4d9850a47e9a41c1fd4a619c93b53d2744c93a276d23e4d8fea5099c4d0f4d8fe44d0f47e4e7d888af5b457d149cc7447d469cb3423d3750d1f9488f9ca94e351)))
(br 100
(br 74
(k 8 14 0x7f2669b465270ab29497348f2d1079688a529c63311464e54a71232a4909888a33891f98d9429d133992713e55c85316190e2275550c408e26b19661a1e4de27314dc542164218a22584438e74d409112c8671fc3e90e85288b73887f04321272314441f6225914e529441370b5b94a711c9094c44da04511c4988b2288e389445398ad4447d3b24ac2a690a12434a1632a4843946a2186a3272a506b4d90eb73893b14b1343c53c7e633d10e465393e89bc244ce4ea4a32146a27d136698891526c5f89b51c4d0f16e8ca4f1f9891929b3140a74262909e431a6851062812e93114b1f23e9d96c98a42691467724913545219c91914a6590755c9c1e4d29b888b728ce275)
(br 78
(k 8 14 0x1454a5495348ca52578ee49157c094a45d13a2ce494a928ca148fa6e899091f4a75b8fe55d3332c89a6e8fb0cab939072365babe9391b9acdc94a67134d89aa92611649aaba4d7024109b9aa92691274feae3f86127666ce6667d8cc441d54a045193e83eb0d2f54cb215f09514479068508f29c83849d418e998ff1942892293331fd0f889079c9f4a21644f1dc5294d849393eb1c3e94a4929b451294454d6689b42d4aa2ccc5396f0f30d449b8b73d87f2deae2761c9465f91555d5f1917e5295f2715788a6e264cc9da66652b6a399e4ed439e97727d5399d5c26e762bccba189b99c562e28cbf246b729e1e1fcb746527155147124916e93a145ba4f4d8fcc449cee4347d21c77248538f731a687723298a6d0a81)
(br 82
(br 56
(k 7 12 0xef5723e7b1e4732629e94394a14859d48f9fc1cada23c8ba7cc71deae15cc71dcf69323e9187328e6aa18fe23eb68e42c8ef5727a8fa0e3b9ed26bf0cb1cc834293550c4751e41b3d0b5182aa8c519cc79252854991b42cfebd0e620d461ed26af)
(k 8 14 0x1110bb4dcc4612925248fcd44d8891f0e663792924e6633d11d4d8fe85824c442869aa4f39b0a2261bc92726c5846a2ec2c9ca227f1643f924858493f946a2226868a242c7f24d8444e6aa8c444da3691ce6527d0e3478fa418d1252478ee61486161dc8da0c2ad06cf938498775d9853621751237294f45ea3e4a622491a44791d5248eca4fa26cee613fa1461872539391241ee229c892639a83b87743916bb29e4e0c2c31ec5d9a536098c5e661de47572668d92754647111871f3f92954521859d43b88255c7f4254910b293e83da6c750fe4dca622635291d6420c34194e7528693ca453cf66279))
(k 6 12 0x16509238d4412645c4d1d38ca44e63aa723aab2269709389abc248e21c6524b95634838c4c89a8cab39911184714391357a144588753913226735192e81))))
(br 74
(k 7 15 0x31d4525c872bc91a3f4318e8dcf53113657cdc1c8a742cc23a8391441c8a2719ea949ea6e40aac47d375155e4d945438af62443ab498c459e4448155c64465560fa494656e4683944449528a55951514b3d28d2444d0b46d365694354c908c29ed15375791b49d6528a98a926126eaea8298c54249d42495a49e9b3d559490c2391d485cf54a6908daed363e91b1f56e79)
(br 82
(k 8 15 0xa18ff1f33d0b28298e349aa4247e8247e627510f47e633d27697a7e27eb75468a5162649d5155ca2aa2e31fca79b8a8c74635518fd168644ca196f2309eabb3c2b95f1f29e622dcaf164510af048c4ee472289c42bca28524ea1a16699ec24908b4a071a1c8a738d574ec93a888b25c29a14ea2167a4f49e944818489342d7931a3912767a1675262a0cf4d35909ea08ab71a16499432accf24d0b29f1e2cd0d50d31ce9135793744e2227aa1c2ca1a6f2344eae10b2346ca1c2c8594546d3389a4c87a16a79d83e8ee53adc4994ebf126b32e2b7ab642eaead16e5995a42c922b473a108b5b953334b756e2c4592e12439d0b164131238c74a299e4994eaf8fca41250a0e4fa4253b9e87d1a15453d84892853091f33d0b13485a3e3923e85ca43fa6a85cf4d349)
(k 7 12 0x42ca51714f1b4dc5151b5392e24c7f51c7c949112c90224d0b34aac4292e4791a4994924c235532ed2713399271338b89389cc5361063b9c434a155e42d232ce2147998a3f134388da4c4990b27c8fa528d849cc3b85dc5d1b42e7642d1b49a6caf246875b8399365d1644b91e4d90e691314989b9da0443a3556ad)))))))))))))
(br 131
(br 116
(br 85
(br 145
(br 94
(k 7 12 0x44642bb2d490a2ea907590a8a96a14859354650b5a91910e47d3d594ed822250b42b0c4b50a17d3b5493546d452774747cfa1213ab0485619534ac9ee4c5497c96a369c9d53b0c23aa8a8da3e9ea2d0f1d08ec2dca548a742ae42268a22e9e292a0c2e3a8894512b22e1622e8721428715a885c8444a7b1d54a9427cc34468e2a688d1d4e234a94663f09)
(k 8 16 0xa0c2445ae4969271d142499092149347c978b25a8f8a52e4abc773ec59cc5d97258b1e4251d638a1b165f23c1728ca4a6a63d2d164b53ea9d3c8c92b8e92b94cec6397258c444ee369c92128e5a254969268f98e6a4763227c5cd646393f4f0812f8a747d9b1d3f92d4e4e2c914144443aee6ba8aa7d24a2834a7d53a7a848e92252aa645a4e42214931435310e8b8d85f35c49d3d8f0d71ddeca294b6ba9f5399c2c8b9534ae420915d912711128d63838a0c8f28c9082e43aec95a428c8e2892c44454990c2d165454710acf4cc5d8a544c7cb11170b4a87122490a6a8caeca4c2d3ec3))
(br 133
(br 153
(k 7 11 0x2848524d3b2222ed1544676632229d964334c1a78a1a28cd2528cd648ccee2e46511728b6b5c536da9faa74f90a044e96a5d93b2b4b56689fceccf222cd4d911528a127ea8c4586951454296a4ed456194f4ed4552972bd13b3349b8ca42a9)
(br 159
(k 8 13 0x1352151f146a988526ac133515618a350ca19a651e2c88a6ac34394354d4d55442b0c39cbe3594f8b398c3149abd0d534dc7426d825a4569935728d9a146c59cc48976539628726d722569ac54518eacd13e45b05875923a5c94a17b430b15c94bb3439292f45ec74cd29716304bf54d362f4518bd9ea245cad29e946bb2c5874534663c876986494e58ae4aab345ec76a623ac1324bda18a1dc51d554c5a865f23c9b61d3c2d52a4593528b1d16b294f97a4749ac651513f29518a7c745eca6a73b)
(br 138
(k 7 11 0x435162853f4308ba548ea9ee52a69fa38a1a1cd4a185f22e9213f5155450d0c73cd4afaab49ac8e7162a1a2caca4861cad1623aa2cad3f3d2a622ca2aa6c14f85dcd51d728a32af53146bea8a336a6952a630cce6093a9f2ceaf8c354eae51a2e564f535564a9d262f3b)
(k 8 13 0x176bd24c2d57b3d4a48f8a9d0535a59294f449cd68623f354f59b6d282a4941526a62af3d2aea9d265630c67394a9b04d3a38e718349081a394a64a6abd1766497a54d8293a197735c9ba5c7454e6aa0a7a54d414f68e50696544b7ac294d9c5e9355095a9f0c1b7d4c9a854af4a1528bb305268ba1d3c28695a7abd3025d94b3b8e93b8c88ea94bd126475715ecf444a3a54d1d30cb95e8a5873795448952d048e91d30d7a3943952aa3350c140842a2cc15e86f205354fca6434522e5154fa98b930d16284bd19b6d0c12a57a59c8b54d271d063b38b2963434591da9d166a2a4b6a8aa7af424d165488730d4f5ec7445c667a2a6c12a57b152912a74517b199d8aad4d17286a99268ba2c54e8a5aaf6531b))))
(br 148
(k 7 13 0x4b4c10d7183599991dab8ff171826994f35e6633e3695c8419e8bb0e86486369d9154fd1d1555059e73d1451cee568b1124e59e5d85db0c8eb3e36176c3998cd26cd71371d516560bb1c6868c89330d2b4da6ac9136cf44676c71172bcaa943a2c75822ab212872d13b39e8745429454ed6abd0854499e5d8bb9d85a9473b47545286469373f28b2128a9dce6569f)
(br 136
(k 7 12 0xb154c55d534b66a699362ec17d16af89fa8936cf2f6120b145b4c9b172619ce58d46b32b0bb6b8e5254c72f6b22e6ad936c3a7ccc8a935678b5588c72a696cd458a349b9584cd3f489ca5acd49fc65773b)
(br 142
(k 8 11 0x4e52d5151515f9e89fa3aec8aa8a9ca5acf17ab103e94e8b6797b12b1722e962e66195aa3b3ea6d31694e5927389fa9c5eac4a1943b3a7ebba388ba54a3aa4c70a7a1a2c9ad4d9e31c73aa453962bd9ec6c514c7a189eb3ea62f526224b113e63b3ca2a7f1f61863a9343145489ca60cd49ea3ea95dcec106519fd927387f152898f8296869ab0c29547a1a6abd0a31c47fa1a6ac95d884a36911c4378a9a389b648af5254b2121a4f94344d059e12aaf4b44ab24a2a5acf2f5632b)
(k 7 12 0x12d17b1b4cc5468b2b2a624c67962c354e8a12ac3a186195e908cd8ca54a99982bd63150af8ad66573513f54c9faa7458da6695d0451c4d5172b27e2a254a927c5497b3f8ccec6188a962c3236cdb6867d04959438f93aa52f61222b392f6ada333306193258d0d5f1722c587358acac22b4354d3361b4eb230c931324d5628d13561a6c8d98743287094667717))))))
(br 88
(br 148
(k 7 14 0xa55554509dd7d55858546b25166ac32bdce4ee222bc40a6c9928d9f1522652a74c12aa29c931145192665a289ca8cbb4fca1a6aaad265a23c972eca28faa324d6a2ec8b24d82bd15e4b9a6499394b4c14d89724d7a13649c544dcb5024b46093b390b92beb28ec55171716a6092626b235185ca2ca345c60cd5272a6a193614ad9274b551cfe16276a1cfc85936a1cac9c96a60cd5769f)
(br 140
(k 6 12 0x28a9cb04b51394cd822ec9b42e2a5a91b26d13474af44522951459988f9ca5aa91232ee8a9ba7cb0a7a30e5a9cc5c8e899b0caf73a222ec8b28d7a42ce7549134f8619a7614de2f3f)
(br 136
(k 8 12 0x49cb4a6aa0cccd92da56d33369b32d08ed265699c5485a4626b334fe264cd49267354fc9da4689c5ec28f13d5967e0ea9a9b65a3651727e2a27d1748ae45f9333991e13e4aa46a22574d4f5556c89527d172268f5a8b92fc40a664ae76c334e2b530812f448a544ee2a257154fd228b61899c4d235184f895a8abf2b15193d253f0c324ca39da27355d872a2d1769cdc4fd5189a764ed2744ce5459131164dcad2a4ad3e26e2e9d)
(br 142
(k 8 13 0x8a8bfa2d24699769d8bba49dc3067e2ec54a2ca3a2c7c548bb3053ed92766097611f358a93d277358da4c898812551342d2624cb0a6e9f23e955d9231fc8aa5a9f51b249b93746c9d9ce8a478a726c8f11e29636a9a491f1371524fd15764d9dc2e62651448a5636af9a89527c5dcdc45ae4225762a4894dc6e562649122c96a6e2ecf081438fa10e3ec8d1326f435d84793532aed134990b4ad131024ed0b47a1c45a7e969f4af51af447caf8a9456c9823065a24f451d44d47536cb43ab057a304aa8934089345c546c93760cfc9d9165ece426cda6caaf2d8b854d378ad5ca384995f358ad1425ca2c7c398caaf22e938a867a8f37969b48aa2e4566a246778f88f57a452ac3)
(k 7 13 0xa2a6c4097689a2d4727c19ec3a2a262448f2bc9722c8d90e4cd5ebb24ca9a6d2a44d3f3514955cee24e99d6535509262a654d59a29594ecac39cb4d25573b94226527354a85c8734e902206e32b1262e65623d2b35458bb2268b28c37993271ce5d916519264bcd53f0b2cab889b24dae25a9ea6ac34e44daa69bd267634c4b48fb0881a988b5cb0eb317)))))
(br 94
(br 81
(br 133
(k 7 12 0x177143bbae47d0f272916870953c916c312a438fa0be53d0d721e48b61d3c45841a1c5692aa51f50222d41478a1cd5731315a12c8310ead27d2b458c698a9ec851972d149a90e102479f626484b528e9ad1586484a9395455c90d2567296b11145b797e5494d4d68721145afa832952cfc515725153b528b551587331525a961504a92d6c6484a9252b53c813e1c2d66b5b25452a6b459f87d51486aa51727)
(k 8 15 0x2831d13f1125aa28a19cca4ad89ca8b1d4a677434cca199e62a22316532b0792063a484c52b4a1948a0c749bc449f91d3e90e52ca676444a599899c9d350f64f90f1d4a656bb2664fc205b36f5963a4ed6f11ea99735b4ce2248527143391763de649ca8b6309fad95d9dcb449a2c9dabe53130f64b61a27a8b1ec49d4fb6a12a2d6e4249e920f32113f2d9a9434d656242e744451e421d51f51d031d18a514816ca53130b5938a19c8799093549e5ac33e8c32a695d1cafa4ea1b644ac7b3fc7c22cc64d4f6a75c87121286a52814440eebb52c7b4acf27295b848c54f52945c854a21272d4c9f1ca848939e4e5426f6318b9a2641d15193b88f4faec9acec9487f5ca1a7b1729490227e1a8b0fe50d7662cad0f23))
(br 73
(k 8 13 0x62a3235d6c7b1028b062a2e5b58eb6474a2a732948d1743143adccc9aa1218f1d4a67299cec948a1294ad91935294ad8ec6c6b94a8493714a4fc8c5295a57c6c9acee3a28b352b49f35ca52bc8dc76524ed3388aec45d11ad85794b1d445b24d4b7acb1d445762b7214458a485119988c9fc2153ec514257a3433e424cd398b91ba9d0c9ca426096a33e8b3594c4ca7847a1b4f619412049aa3caaca63a4d48123e2630e6709f32a1a40a2cc112e4fa26296428eb968a21c56b0c30e4250a96362a4a144c51ece3aa765095ac311b94a96670b)
(br 93
(br 136
(k 6 9 0x13b43a9c47abc3a91262a1a3155f4d66e4fc57a7f212d652a5084ced2b6192923e4689a7c4a533938a51f6162527d2966aa1)
(br 148
(k 7 11 0x12326b0b48442a04af23a57a9cae96a4587d428ae9e48520921a0890a14e222d2121502a527212d61c8ca2a4f4325b139094521582214b5296829f1458593b565459a83eab33516b459393528b0b6b9355155926aa29f62611349e429c9e54aa1)
(k 8 13 0x42495909a1a67410afa2cd53b0815288b23c3e92a5293e7131586287452434d8484fc9d3524e52987438689510e3e90d4d5869f8cc8c1ecfa10689a3d0e28e9aa555e28e9511b43a3d5a07b3e8a4a6b1b4348f43c8c52535a1ced4e33d792aa9b8c3a2cf4919874727aa3a8a4ad3f9ba1b4113d909c46ca3e3968e81529651873d0c39ba8b474fc744d54a5094e4d4c38d86929a7d4788da948350c40a36c311e2950313a29270859095a5487d53c6c5295a4f8a7296362b4a740d145694e4fa3e3a13fb0a368f2266b987458c8a727cd713ec310a2168aa5236938839fa1e1b0b)))
(br 69
(k 8 14 0x23a91d0d1914a4e52b043ca6733550894d0cc613f211215093f393889f46b3c44521528714fb148c8848f2a522290a7d8a4a4cf47cc619e35a7ce28917e27eda14e5fddc4d53ed721c52b0e3a09f5cc8c25c9f5cd0c43686c3a7861a5c5c91e9f8984fb5d1314a4ab0c94a6a9ee643166aa0a562967b75304538a78e8878cb968a0a78e9f408191a9e3a87132479355392eb914e4ba94569424854ac38d8a12b431906a70f242a7c4f94ee50a7369ca4750d4a50b4524613f2344e4220c612261aa913e53b064e242a528aad0a594a1a5c91e9f2fca9906a1a9e7f0b)
(k 8 13 0x9da7c9da3a27e472715e4ed3f1912a5290e4b91d48d3f4313e3392d42521578a10d63da568321c90a7caf3c92157d2750d0acf12aa296a2d45298c28b294f9c68648c99a3f1128b29938971949546a248d92a4751e4c847c2495a12971e54a25c854fb140ea855295a4a8c1508952b4a143850b0452a14359123aad51e1e486abe215073f10a5a9832710b454f8793049096a60cfc19cc190d151b0755a94a50ccd2f0b)))))
(br 97
(br 79
(br 145
(k 7 14 0x182459770d4d424cd9526521d57657d4756cbb4acce252678d75b2525cc2cb6aec33a272ba886b1730b4648d23a9a9c4f223c831424745d17211191c6b64ee8e679265d92b62c249a8d926abb3892b45d3562cb49a92117667cd4e28c8d94a51a4858b39)
(br 133
(k 8 17 0xa8a2f290af8df3b50e521dc831bc975ca1aa2cac23ec21835754652868c15468b3508aae54512f0d958d92d545276aca8b9b1b260a768e8a5a2ada6f1b244a0c514ee41a5c6ca8a3893b51542514b560945a8d7c5696b190a2a95b26096b4194929444a112937cee6b3f26a4792b4fe1a44d1d2be5552f4f94850c4ca1d3d724d51d204535299f949338853349145a968b212826c911509359d935504a2a82d9222a126b3b1419f97222e8a86e6cb6436e62533f0a5326522068a1f573212930daf88ed34a0ca42d6526b0ce45b148694256a244d652869d4de10b3f10ac113f4d6527922d0727)
(k 8 13 0x35dac9b145af9479baec5d86b26ca388eafa6ebb648a2a7296d7c45a0c5dcdd9f290d608e3898b5b4594924d371719e5d85dc563a8b9530c9aba5a88c85172233594c4c649158886f57d378e92d0c751576a3c7422592888de326bf299f8cf12954c49cde2a9f8b55853796c443062aa3a7b1d9a85b2729691c8aa5b378bcec316129688115f2110a57a462a33cbb9e8a9a1a9bb64852be8e276a3d449b09bced53ada8ec514a8926ecf0526a29aced479baee223144693662c552d4e62e19e8d13bb1aa24eefaaaa6cc50c18ecfd45292ab95e89a8b211922953567ce6532b)))
(br 99
(k 8 13 0x1064792ea128c4d88520542bb02b65a55216aa28cbb8aa245666a5d93b51a4c508834acb912d4dab502468ad4cb3ca1a6a2643aa6d725a84296c8f20c4d99e752255b170bb33c429d4995c94313646a6b2b12947d024dd22a0ced4624267a3e75102bb12d93a3246a255b1d17626c49d42505194dae69baee6613267ad6a9d4535958c38de326e69ba8cb926a49e6ea111249ad677110ea326864681e65a90aec86a4e6a2ed1b23c8b939321d495224935a88caec8b24e8c91a835693b24f35192938c9a1a6a714643d92195a354723)
(br 74
(k 8 16 0x26693c2c5452d99c4452c744cd2d518995a89152c8c1465a94b0d85842a8c42ce721502a0922ad2bca58e899a5a93c344498b5325ab0aaa316a22bc8b9391b37888c54b53991cac28b4114523d0d5291b4d8586299246d34468d952d06462a244c3499a468f11249d4c3199f3788856c2ca1893216162bd8a67d1c214935195a57c563b2116a2455e23a90d4ca0c6d375691110948c7423e9a8ec854b1717649864a1a4e52d8ea22bb33ca2a663c96a93b28a12163263a88aec4855a50b3c3baa68b916938a888b3ca2a3686c2c88a4ea21218daa69bab46693756a8c2462a24642a1294ea46c24d1e9ba8c1e48fa464288a94af2d58b35)
(br 69
(br 149
(k 7 13 0x11d5646f10a814d5115ca6c9a8a0a05b26091126a4548594a0576a112e48932af1022ee163a912ad2b68d9094a67e9c939426ae43509a29110ef09435225bc67ca5110bee64472594566c2c2b7572599b2339e42a52de8f99e94844d4e2261c8adc45ca1b5b14b45858a2c85394b646a3)
(k 8 14 0x4d51544422a42c2c715da048d081508755ca6c3a91a236462152d11a938eab4126ad245021847b3a91aa3236af1aeb89455c59e27b2342e9a888bb24e6a27fab60485a475719e49977494465233d4d4d5113024750b48eae88ca448db242d23aba227384f6635c57314318f248aec8f87e3187994a24739d48e44d1b5792918c753da942e54221675102892529ba36935693b44c49a6b435791b25266a133f08f48a1294ce4569221e8d233c9347ee2ad8936bc854b170b94d8990eab95195e515554e44a502bb24542272891d42ecd7908bba2a150907585a454b0d))
(br 64
(k 8 14 0x6481850abb122755ca6c9f92d6488acfd094b5322ec969d572a3064cac849d54607d94c5509252855da8442a1248a9425a89648bb11f85a56755c8648912258abb0c294a6aa2a2a1756f50d2d6288ecb4eab94d88acac649d467935454eab909f8fb299a83eca5358a90a3aaed425054d126a3a2b1d0eb231268fa5a28c9326c498d68a8a8ea2350b2956826e8ad9314891463152e1e4854decc07331c754d6c85733ca290abb9498a535139912e314753c922470c6949ed4b210429d5361d542136cf1367522442922935690d3651b129445b33f4244b8894dc854b17)
(k 8 11 0x8d2445aa5c1a6528891a4d4eaa1192244a13a91aa3142468a13a88da0a6a0eab98e869334a12e6229b0715a89b42d464acc91d54299135476361ac52aec9b137299989b113275644da6ae723e67c74acca6562e44b932b50755a976a10933a932a31123a99a14d4542922a58581c56a60976a10755da1695a8c4292148a12a59192311246a6a2bc8762cac9194a49c6c6290e579273b16a21c935693f27f2152c2c26689a76935a8c51d57224d5a52a6e2e77))))))
(br 100
(br 73
(k 6 9 0x13b08eb1c52a3b359daec18e315154aa6e3a23a8ba6e771b2662b64246d158e89f45e770b1156084a6cec71372113642d425293f355d89f45d355684ea7d5f13)
(k 8 12 0x94a768bb1c5095a53a0453a54284ad29d02294ad242a73b8a7242ad4a848a435329e9fa2b430fe834fc2c568ad45d8e314891ad3e035c86529f57c4c569ce315294f856b3c31e5288d6d339d9210ef0d2428127c4fb1448502bf12a4853ead8583fae48688540afc86a424aa9c4b642ad91a8c4d62a143154e551948a1c8485a8f3346c9a921b9ab6a1c8cafa792b4a49f14167881254eaafa530b0a190a924b44fa866b239395f4a45193e52c8c63a7e2548121d365295f1b0874d87b21d46529153052d4fcae3a123352869ac75290a8c45294fd7c90a569ac8c4092a5849d4a53f0b899234445194b1d26e959379aa548ea46244f6c7096c4519b098e5252b4d66e2732b4d53f94a7e76bb))
(br 103
(br 93
(k 8 13 0x49c47a6f132bc4553e5788545536b9292958aaa9296c9c63a57134092b434ea9d0af5097226d2744cb2a8ab940d04256424852226c8a90d3aa7d7209549c855b1d0ad909222e62249c90a2ab94089f1363e922a12b4eb35090a05364f88a9a49aa2a4288aa6a6d21536454fa8150890a055a226814eca42753788a3aa494113a49e6f111729ba371d4a6562174526f1127a8da6e42e8b4128e3988b5c8958eea91368b256362b5479bc74578792151624e79215032990857d3c2a3414de4709253272429cc745941cd91a8953419195926741859418ed161a127474f32123a90aa48ea466aa5)
(k 8 13 0xb8ac2a0941849414d5178ca6490a048da228587523481908a326c8dc748fa23279aa9c2229b95a6a26c3bd5c40c451f90a949da3648c9326d52c711e25281519354744f903294d923096a0e528e9298da6d8ead08190840c850d47840c848f049d0715103214f91d47c2d1625729474b4a824769696c5ca0a6a0df431cca198e3a2b6531b14914c739cea649d065451b23a9ac568699c2ca1a5a4451d638732127f0fe444813a9e4914f9521429dce49acb62f134dae44c94a50ca3aa72b1734b8e90d29677888779491d4a427d723993a2429aa7e529b12a445354fa8c9b8e64ea4e261474f5523b9212452b1d4a48ea26930918ea6e36af))
(k 8 15 0x304ad1822958aa70a78ea76bf09f2424fb04bf8e89130490a6a4d5829f89a4c48491408a1a050d254ad10d3194320c9dc7d02a98ea124ed2b4a51157894a66af49894ae490a929ac8ca28732bc304ee878ecac4ad498e93f949439aced3e28b2128a959fc91a9aa7a3aa926641a7a48502bf22224d4f246a1d1642c552aec3995a2958a1d4c52a3215c91528b215f9294545cc854e2a4af12990a6aa78d84b5725494ac511a4c926af8992b21c95a76529cc9592b43a0c948811026320d0e4852b52d0c4d4631de36935da6c89a464cd2144c90a6b235c8812a48b117235f89f276872669da9576a3)))))))
(br 85
(br 149
(k 8 15 0x16747d2d23f392530d2d2a4a72306531513988a52a6c84909214e61a4d52925290b0c9aabe2b451519c88728e94e0d06252258a78b216a8a6a739993355ca5a1c9b2da44529a8e2ea6a19114854a5155e216a8c8415f3f4b5395cd065153f4e6864853952ea70d0815cd0699aa7115c95126c5c9514a539bda7f0d2bea89369ac558759145859558aa3e2424873e7322a8f952872bc235414f4afe7ce6244a943936444a557e0d06304b961857d44528af30e8e1ccbb29ccfa8a7b211a24f58341152aca8e40ca6871d23a30c9cd4e2b3b)
(br 153
(k 7 13 0x1351735926b4f2a22bcacae66b252524851a4e49c976af18250b0e6b150e617c73858a3a28b12ee9e4f4a39d8b7a2aa28bb0b2c44f94f3a963351524fca59a273454ec0e6b1a29474a69e4d5479daed5e1396090a28ab148af44ca5587190e6c5a16619510e70b2e4c3ac97151ca3ae4b8a8e9cb2c27d5ebb30e9f11)
(br 157
(k 6 10 0x1a3154e5090fab3a3f1904551f9fc657a1155e92b199ab0c94a720e5b3c6c4fcb5398c8c322e4faee13430c3849358ad4c9a9094a44d6f24fe3f19659254544d59a5cc648eca61627d76a3)
(k 8 14 0x1411415ce3a9328b532a696c7c5de422952651aa7470e614a4dc748e8bb5cd6766204a514ecd27a66ae69e2ceaac752625c4f9cc6694a20d7287518ac953214a490a9486a22b9a9cfcb9aa618649aa7471699f9164a8a9d46429ed04a390249ca612294b3abc9b8af9fdcc2557646562c313986a1272d4e8a24cc3127372e62a52661cfe3b1b23a19e8fc75096589a97721c9b4ff271d85814d0f0b5194528a84c6c84a8acba9d2c4368a27f19a7921528aca1b214a49aa8f1966853d836713d60c5ca39029aa7c609cb452ce4fcb44a582408ad206b210ec149a6a3454b3f8e88cd14a0a5233553a3c244a93d8b8cfbd939545292bece2a24decc4a576af9fc7636232950bb84843aed478ca3a8111258af58743))))
(br 81
(br 137
(br 154
(k 7 13 0x7511ea2972b185848ac6a223cb999a7b210912c8adccc99a8b3bb38a9272b13e822d3eb1126a9478ada77675ecada7e87191525161649c746792658a5a2c6721f4b8d9ca5a3ca199c442bece26d1e21caf1f5a2325224cca2cec5ea3c4853e4889d23e727d5893926ec91a25eca54315)
(k 8 15 0x23a4cc642c667112a28894244563391024bae2a988dae9292c4b52168c8fe7720c3f95e455195896a47b3839ac4b5232af3593b4cc7f17e43d6319234fa235424ed092971da1b448c8e58eaa4358faa19422e499a8729b39094e5ca4944e646acc6450502acc56ba49515a9af42a6524cc254e563cc6326ce11f6757d3f432c29493d5ca8b4f14572d4e1615194d3d33273532f64faa73765953216b7aa68f5144f5396c962b923b37a591d4e51517f0b14140ac4aa9395062aa2ca51607642cc7430ff530c63b916a9cdc858af67d2d3721))
(br 145
(br 169
(k 5 6 0x15e5cc8432d4b90c34566a3112eaac9512a51665a9709)
(k 8 15 0x8d2a5434d48e94384aec869529ab2c5163b0b0a794d435c8b95d996630da4a8bf2b5a2297435e9524d511999194d4bd2a672187512bd09909471ed4b0fa1ba7654535579ac5d857afcf77328a61e724ec875d8872be974331841d8c7330ca1a1c6185b43d6c1ccfe12c735395b55d0e7b2ee4850943d2ca197a54a6a72cec777b26e3197a9488d4650db190916b1d0f63f94b2991eb9c58932168f20c26b0d50d723e8cb14c8f4892e9e16c298d69ad2c7b578cb52c4328665aec299967f25a90c2d0e07523c835cc2cbb3982ed53091b25dc7472943a4c648ccd6769f0a98fa1a508fa4750948833494755294529465a9ea5c748cc250e2e4bb39894a3aa911f1f76e4fc6676485194d5867717a5883aa457e424b11024ea52ad438bd2c4488fabf9d88c91b0d485356192912946a6b0d23d5e8b))
(br 97
(k 6 8 0x14528e4a95f3f11e465028d1724acd45d92a2ec94a325065b5b86884ced7b430a4a6a3ba7f195e9192564333)
(br 93
(k 7 10 0x8fa6a94cfc51e5a143599fae49fa8e4b529b1d148ea8a1371d516174b2524b464cfd724851917329a2d0c13f4f515733323aa0a72475418c852d757a2c4a926e94af6924256113e54ae5290bd2c68eac94b459f85cc666b3b)
(k 8 14 0x14527e67a7a8fc749494b3313526e2a3263a23ea984945122399ad1f8c9094749b94cec8c9539093f4cd439492d27f2923333b1854d024ea52b124241922bf2b6b22224093a27e52b12d4ada79214a4a5a285a97a9acfca1d845f8631dc8b5865a8aa3c13f2da196545454ad67f2917a17b43549194cd163a4349adb472a929a94b51d3f1d2ce4fa3ea5d643649752d478e8a8d0e9e4d54d21d29acc8496a524849ac66da2232948535a78a54d6b2214a513e4c94a8928e6c97e5e9d44d61a8f8faa1a9e3b3f2c62e29493319ac847a8719a7ccc2c49927abd8ca5251d4b54c8ed0e43455c8a29350fb335143ecfd724dc64969295167f1d13aa9a8a5163a4dc56770b)))))
(br 77
(br 97
(k 7 11 0x1352528e91a4cd0c5c9772b05da1e869595b25aa2ca4446569dc562e53d371299fc6d53162529414a458a1d77431475c962528875dcae4281226466764465625681909212422ed0f2b869dc869139093546c36a1e9d2048ea1ad91494e90243d425290d58d1d5dc4451d4b2195a2c8ca2226e4ec465609158c666a2c4a546e424aca52d61a95)
(br 137
(k 8 17 0x5163b190cf56e773926e9cc4415b298494151484d2c84cec4458a94cde5a2325ca7ac513a2c4b93b93d4f952cf19b32d3e54ca6731707921e3a9fca0a45624748cb24915488eaa4b56582533754c733f91545922b10a1314fe48ae48ca3aa9252669aab54f845aa67f42c935f94b14b4f9524ab3c4a91652d3e6b137b5a968da4d5f2105a9730b1733d173519084f6425b65a9cac44fae424d0258ada3d90b48a82a98c84999ea919eb98e8a8b25292e4589732d0b9a5aa7398889da6ea9ca45669f2112a4fb2490992a18acd418aaacdcd52e42e6a29ea532109d729164a473142b94fce62235244972c5243551f63a2bc9aa7cc93645f95e5ac862b2b)
(br 161
(k 8 16 0x2a695d1d3d5399ee508ba7e219078314e6324e3a848a7465099daa44246297f1d4ed4e812428493b8ca544b6521735953d450b9aca9e2e68ae59089f19ea91524b682a4b244f89f2fd53291025492d4fb663a2b454afc4767ea728a28ab99093b96a7e330b2969e92a438a94f464a571e3976e8b86c952930954398ece4f53952529153519f88712c8ba4c4f52a4398e122528ba7e931028ba6a9498e8a205194a42549f2528190a5a4a6a2c906920e428ca52a91524fb641b2a3ae643592521b2a3ae6434f0815c9b2162b98c88127e53458583f9cb2115251d3d19f5150549648a8aa4b59489f205b31d27294d16564e48bc648bc2676bb)
(k 8 14 0x11d28e12954cfce545d773b1115ca8a4ed3d8e8a2cfd3b94c2cb49b248a8a6586c9231d23b3b515772b2124251972a1a476568bc6c45d762533b4754522294b2e56395170c92e63b2b8d8a2cac8bcec88a3227e533f859cc1733f21b4796866cfe521525697e11ca15c87366cff062e4bf32c8ea8abb23a6692d4e74e0bfaa8fb1d334e783959292bca756c254c7473343eaaa5395e958812568f1d1763f87d53ab6a3d8e368323a22ea3a5251d29c9ac7091926c890a52c523d521ca54cfc77c9ac71d8d89ea520a990a6a94cfcaf9334738647d2f271d85a4c90a8a51509a59099d9354a49a94b51d35ac947a7c84aca9e4a67eb91b294d14324d98acee1621a8ad145c9295689557c2484cee3753))))
(br 97
(br 154
(k 7 13 0x2b31712ebd1135665256682c10ee2b5414ab2422ea62ee67211821264bc8502244ad3b91523c46d1e578b14555a9107758a5d7a2369b8ea49ab49d32451e8a8a8a2b065a908a2c3d3a21ea3d143ec6d3748ac52b192562048b2669589a9f11182649731d122509730d)
(br 161
(k 6 11 0x45c8115a4190e4a5455793b4baf45da422ed214a8a5252892ed7b0911e4392e295020b55dc85174ad2b1d08fa39266299e8fad621ca3abc8fa8e979584aa0c4aa4c57a1d7610f59336b70d)
(br 70
(k 7 12 0x14b113155f4648898aaf9134ee328b11db692944ebe8ca048ea228ca54afa3a848812671728a9188f8d8c124667491728da673f8caf423d2a227152275f1024ad454248d15445622548122d4b211922b2d94e67622c56a06522524ed653b5168e2a2b18af2eca5b6a268b26e95888992b490a963b2b0a55f90e4a929918a52fc2e6b29fa8a87256570d)
(k 8 14 0x17a9fd0414758a2e562c44ba857b2926695c8455d539ca662548b90a7e2049b8974ea544b57b55d3facac689a2e571105fd8c57a2a58e72968a52be7f595165629f2191c343b92a578c927264c8495c454a11ea5265731d09d5552d38a2a8e887c4496a3a7145915475451628b22a8ea544b8b1285164752a719084c9b25ccac5cc8c172872565622c77256467186d445895a2c684c8d3b45899ab5025153f28b334a93309128b41568912374157d74a3a824553909158d16769188f28b6747e674928a5c9458da673f5ea1a4cd2317a4aabe4319))))
(br 73
(br 137
(k 8 12 0x732741fd0e48ab4859394a66ab527224642344959a8914662eb118aa52a4a1a6a3154a3953545d5a10e48c7552cf08597c754962e3189ac56a6244ad45afc4788fad862c5c4ce2f5b26a2762f4b358e511ea93d8632a4958d8c51cc90a6ad526b1b45abca287f16cb522a916887b32c1d529aba670b1aa479034b1628b9093724a84a74811cc60a3e2e43c556cea79191ab11456b6446d665ccc4de228ed2e6a9f)
(k 8 11 0x4a922a914221d5246e9610f5129f199192948e86bb053553218691728723152cb84a946cd439991b8492958d7350ca1c8d33a2abc4c935869029b8b5294a98d94721b514f51fa58528955795a27ac515e43c35531b2860bea92b4c62948faa4ad45862a3ea92d4ad3b8774fc8d76242c1264b527c29ca2a7ca990a444b8953455a20c77548b5ac73f12254a2d4e871b24348f1cebe3a8d9439213662e4ca96171d))
(br 93
(br 161
(k 8 14 0x5cd3d450a2c8517409ca2474f5153b4f94f19317d5191d149cced5f192aea592b9fa1e9c9232be9e17aafa2c34549231cd4a568489ac7292a7353881234ad29c2a4bdbda57232364f4be5f85f43c4092b514ed4e4d4bd45c955698c295024a9cd0e11a4aa1c469222a4bd43a9c649726ca948b92aad4184a98ca3b0691ad72b087548c14ac6c9cced5e1cd4f4f4950c6470e6a70af21cd61729e9cc90a6b4f53c8c5793d2e67e96cacb3a7b3b4fc74a0a524a5024f5175054a59e8e2bc8710f8f121539065dd0e2a26357dec50c5ca787321cd61cd4f53a7e463944f90f1728e5fab2b3d267709)
(br 153
(k 6 14 0x29f21242588a7c843eac53f191254f89aa7e9fa7c4427e22a511aa8a3272827c95909ca9fb14a922351246948b1a3c6490a7a5892b35a781ad3f1926b159d84a963194568aaf)
(br 65
(k 7 11 0x102870fa48a9cad28e58e7eb927ea2a945cd63869ca1cc872bc90a7f731299fd8e3a1cc872bc94d8e8b2b28e21caf2a36315f3f15eb1d1e3a21d772bd63a2c6c4868e2835b51c90ae6b2273632ab5715f478e8a8d8d5756caca54474b94690252afc2beaea3c853da28770a164d579095196e3c9e8af90a2e9f23)
(br 57
(k 7 11 0x2bea4a2a29ca52be7f1d2e2a6d144d68a29ca52be3b1b058ae4a5a2c2c72a6a4653f3b0b99f8968b99fc7494d16564ad378d95112b1d465099dd8c4ee6ea7aae27da31d8a2b948ccd4516aea7c86e62bd3b12a57d5cd6394a52bc96c765723)
(k 8 13 0x4467e8724421e7eb911d65d2c649025168f1b0a0b05114392232559445455791f435115ccac14d735c941172c915256a05478e9453649184cec87a722e77721e424368a18c72ae61da7e9e9d92153c39643454ed4a43454c6c6492a549454fa0418b21549b2a52425292a3653e3044492a3b91b21549f4448630a5549dd2b4391a4850d1f53eb92725bd4754642918e82562e72a425cd5bbd88927490ca6daa91524aa42516b31926ea28acd15caa494f5052990d461228e9baaf1d2ae9bd6453d3c4851624286a2d7e4854f7310e3550d4597e53d6ca28bf29c069bcaca88909f4c528b0d8c91d9a9ad5f23)))))
(br 69
(k 8 12 0x488fa43c749dc2467a369593bb19cc8321a88a424655184848a9c53ab63a4d48d52c8c264be48c5894d0ea78e65154a456761fd5184d4c45542454fa1dc6f22a57b78ad21e489378aa22b1358b14f4a9c54a9ca4ff1309195b1d1224e95256c4d7e222872344ac9139ac420c73b191b4b6471d2954e2a4c11020a6a11f4a739ac4ad17a56c7454ca6418e6a514a242c55489095329102cd304d15895a23d295ec4d3f0b)
(k 8 16 0x264aa8fb1315256c750924621755899454eea6294e68713a2754a83039a471943439c4532444446a663111b1911a99cd234393348d1a1ec4ee6a7352860a1c7d10e9121ac78ee95c8c8d8436a262cad3b46ec6738e9231fca9aa612a70b2244d64658a3e86b14ac51627d9b9214cd1320c8ca13454dc84d4d020aa33a5a7f162792145899458a3a814243c92b48cfe42a1c2268ea12653f952429f65244488d4d3348c831334e51926b155895313295094e85ea1e1a9f21225319296662b5092948dc750623a4cad44ca9c4858aa53991b54d0b4545096a4d55a56519425532915a5a95252a762697)))))))))
(br 94
(br 133
(br 162
(br 160
(k 7 12 0x2b4bb51cadacaa898ae514661cfc449b262d742e78d544c5d49672eb4fc8891a4edb53151224c5908a32567e9dc644f893569536b854a1cd7102b75dc4c6caca629139f973184d9316a7310b92ae464094a17425df4812952e5f4ae85139942a51b28112e43ae6ce53d536b94f4fc28502bb17240a8c9faad6e2ecc328e8f2b)
(br 166
(k 6 11 0x53d434bc3292a6136489312b8d4462499a8951b8ac2e522692a76364b8d96635d0b9d464a5ce761af732b4b99b2b2d3e63532e2a8a32a78bea32b789971546873f)
(br 184
(k 7 10 0x4bd3b4944ed2b42d94a1a4a2acca4aa244ad46d914bb9a9e20440ae5b22dae5256cf13bbc9b353448b962c843e932264a90a926656b962899204b9172d904a62aa6cb311123644953bbc9b28927698a5765a9895d96d2c10d93e89942953395124a95333ce50f6a92e64351)
(k 8 15 0x17354c8fa932f4ec5adcaa3cfca3b64cc8e5bc8a23959940a24959675267f8d172449533d0519e97963722a1153bcb1a2167ac10fa528519b27d2a4a5c68a92967a256b9312a962cc45b8856b87d2144acfaa1c4d449788953e7e9d8a551d495a656194811f49faa6950b91e91b0c281d4a145c932d91534ff1223d1b4c885176a540aa6624fd4928e61d7b51ee68ccaec25a53d24698a57536089dd25534fca394a32cc328ce610a7f33d732b08357d121f4a5255426c93f4ad31184a14cf44a392b7294f50e7ea9e26a3650cccf6ea2ae9fa77434f6f22873b28eabacea4cf4aba8f2bb0842cf56954d831d))))
(br 85
(k 8 13 0x28620e57412574912a52a76958a525651e868f9d4256564ad53a19844a94a2950a89a09652ca52b66931d13ba98a59fa324ec72cfe9248d2f1473b14b3fa18bd93ea4a2f7598d3450531b2888a14950838fa56a56c8a52a4a1a889fc7ca0d0ca0cad135d18f3196f46d164f9732254fa98a797f4913f5d9d8a3a94a392e5c98c5da7e5e2ea184d95450b4954ca8d76624bd4f276a486e52d5cb8a92aeaa34728f5395c941450a5749d8eb7539450c968e2ea729d450c956e28450912871cd262141cd0a892862223a97a5741042ab4d239512225532108554cc444c443fa854b3d)
(br 169
(br 73
(k 6 9 0x5b24a98a5ca1ab69da4b0f28298c8ca6889928e51cb23a08a5c7d1d4967698a0460ab64944ac767647523a0965496628f11e11291a1c4aa9491a3e879cd4e485971b)
(k 8 15 0xcf0c6478e610f431a49556d4a5848ea1f4f2ba8eab4894093d4fc8eb0a511f6224752591a9c899ae496e214f434ac4b95a53dc4505274c52553932d7304e60d2a539444c9502b72e2ad9ae4ad1335ca7398a52625d4452347a7c98877298d21447d24743538a74a93e4849292b0f508692a4496424ee1ea714e56aba8ea54a4a4aa1408d70a94ee1ea71475388343d0e3653cd70b66cc4d1ebb1523ea9e89923506860e6919074344c399032bc394f2b52b0a740d0ca79418992351e8661d5751e5653b89434ac958a7130e6a730a548533ea3eb61f48f081a19cd2aa32d64c4a1528a325e22294289425d445234791148e36184891525096c52942491b429ab64aa8d02cb))
(br 92
(k 7 11 0x8514a4ad3d102a521532256514f9fc8e9259587f1b5324f9429712ba08b8d2495a9ea1ac3418e9651d4a1b969a29e5fd24b2cae4a2869594c2fe92a196527e567f27e95d6e7aa3292223491438d87fb7d063a29452a2e9f9d4e5a6820cd727e933150ca1cae4a50d2b35c5296e889fc29d4a88d6e7a8b)
(k 8 14 0x95a86e5269b244d746154ab29cb4d045c8d3ba1a921ca611d489596571d0e6a1a46102a3d9c919dd3f5d839c4523459254748708525e1e8e9cd26474a0cf55a22c7d0a749a1d5247459551a495107f5dd96624c541a1d7445d3f9886928e8ea82892a64252c99226233d081a48a1cc55157d3b51ebb25529491435292b5d0971fd4b3d2cb2550c6c5053f4ee924fc93d06269894729488c85172233122260c767a32c5d9cc32ec68324b230bf47d4a50b0c30cbfa3b1e4eece318a13ba2e938d8a4dd52557498a4741226dd8d28fcec91cfede8f)))))
(br 136
(k 7 12 0x12d4f4610a3428fab923e9ea5a9910e46d5e4f54a8918735c57676958f88fa4a89d34a9a375da88a9cb4a98a72ad749dd36b64ad1ba3c9c2147d5c92d4c91247ca6d6d4793913af94b44c89d3489895216375d2962ad2f8dcf6a27f09ed4e1e5991755824ca35593729e1ebb9d91f0958fa8cb314d4963eab9182bb534dd7649c7ca6a4b5189adc27b753a89329d0a47d2a2373d6286294f2344e4a8d)
(br 139
(k 7 12 0x9f26ea1a4ea507f529474a8a55b8958c8b714a7fa1acc9da468da26932862867f8d92d9188d1d485254a595aac9591a8c851d3d93a9451e4e855989cc4d2649d96cf0459fe8650ca196f134999632c498ff230a952cad571f1662cccb9089f2bca524c5494acb11e48572b3a085cacc4febb7d1266594759d0662c5)
(br 142
(k 8 15 0xbb28d191774333ca59774728f2728a2de7ea58a332ca5996bb112c3a1965525459d8b7524448b73ad66562b37b50d6d18a9594ba19439db0c9fa922a6a66188c9528995aac2056e6295218a72dac9395375958c3a1840926b749cc52a5439daec93a863f8a562952cba0861d0c5495a4fd572327ea9cec27e7555cad831f2963048fa8e815d94652d9627abb32c54d495da0465966c19dc3ca099e11a81306ca282c529e9588335d2ba1aec24e86b328654aae8e2db432a45392651e4361126c112652d067b1b)
(br 145
(k 8 12 0x15b51c4fd0656a8ea308528e8ea704c4fa438e6a70ada49fd471f2ca9288728f2111f50d375ba4f53ba89f8a9a9c7ca9d6c39a4e43d0d062871f56d4754692bb12b899478d95f25b271ce8d9fd761ca990c34925645d0cb2a4ab6925a1a34559464cc663e4dc4c94b1f14b1b62b0ca793f31d0e2be9fd949fa9f515b95b938a2a9b6f9b8a9234a2c64a6a8a92d45ce24ca329c4eee6b332c5baaf2b879191525ba333128a264c298d445197665d045b91aa18f9455c4a2d0459d9636cf)
(k 8 15 0x16f54c54a878b2a651952a1dd5492b53908fa5b5323296d15770f14d56577271b28fc4ca2951b88bb4e6cb1b0a95c5769ca962e2bb4e68647e262b4a1aeca2ce6362ed3914952cf4aed464f410bb8f92718ea2a1e93aee7623ebf106bb15b41aa627765a1aae37470cb2768daae3e5392730d4b24f3b26f1b5d8931ec9c93ecb106358f6499675b0815293e1fd42bb52c87854aee3e364c7516273b166142bb26ecb2ce268fcac408b3528c754cb35aca5498b3a3c6d9f2f))))))
(br 82
(br 91
(k 8 18 0x17990aa22ee8f2312f95a6e7389ecec26d769ecae230f11190952445a62ed1d446561031d618c31870d11688945435872b07767aa6471f0a939e5e4ece71768fb0e46544a9acd3f153a8a3f2188c4c5149d8fa86575554f4d08a18fe97ae5452ad06516eaa4d341565397f3ba1c7421d871fd2f5c95644e8b419088b5143a93e1447f51516b92ca8e8755c83a9126ce1c95a98d92268a8112a45aac9d9591d51466986e50d255a8a514ab95a2c9529a44e769f9f81fc89409564ec7d3b1dd530b0ab95a6e899134dc45a4ea1acc95aadb21dd8a22c891167f0e640a1a22e86c30832fe5691aae3e22c5fa861fd72a9a04a99cc20e56a197eab858d942d1f157111c53b17)
(br 97
(br 133
(k 7 12 0xa2c7c8fd25430e248cf49e8b0a3cb912eab28f45a693d3664ad5545a082ae8e32eaf438ec849e9763a93d4494123e2e626a1d364232c41c4d434fcfc506aa2263a17f2725eb797e7725d7225422caf5725d562b25f9dc55a7e8fa5cb2d5d47a2cac9e9314f555a48479438d9575d243551565ccf6820e240d0521584b0a463a282a4a7aab23eb2524b0a3ca1a7a98aac6cae69b17)
(k 8 14 0x4ed4324ea1c8c0b367d065e17662d06461474ab1490b649b89da6e86bb8e833eab2b15562977494c451d673d88c6c0773fcac3fb4d3651e4e1fc95c9cb2ab28ea9a27cb39ed0db21fc5fa9255662959dc951228b12b3bae448a6246d3b9ea3ca3abaaa9419ecdd8b172be117419329b2475fb295f49eb6445234bea255497a468bcadb226f552ab174bca2c8d8a48d115dc4cb2af245e7a3a9121fcbb1d451a25022248323d164a872c452f28a9593751e1b23a888ba428b23a956283f972506a69ba1b1712a40917230e22258140957a0c768629b114764f1f))
(br 85
(k 7 13 0x12ea0cbca38a9908e22a5231d1371110254c7c1d53d5993646d2b48cd354c5c9da2e50c8b2548ea82a98db9cab92ea492b4bd219e89ea5644a4686569765c85db648e9d489286e514995a86569725fc5d02112910ea9728c4b94656b34bb4a8bb2ae72a568bae5164f41c67a930a1a565f4ee2e892744ad124eafc9da3e41aec3fae5530b)
(br 115
(k 7 13 0x81145a6a3a2871b4dd45a0c8449e3691a870d24e91a1a1c49b9094510691485533f2bcad1379394f1dd5252d3b26e2649ca94ed765ed5b1772750c3889d93d453d65acc5991b243134d89fa7cb345db2b92425353b21e7e42d1248cfe4e9214fd0d45cee2744e9133f43444c85174089dc8d66bf)
(br 139
(k 6 12 0xaf2f23a92b15395e5ecaa39379eacc1c8ea9e97256a6c69aa465d7b9897ba0ab24ae3a504a4d944dd6d47aa89354c9b111506369da56b334e7ac52b62ce8e2cc9b32e7b2709b5c95b0b)
(k 8 14 0x13752d3b2de27d729bc4d1f15d283554f5671b12ba2881274735dcee54c48a751b9398729aa0d147f439595048b1314ea8a9f628a0c8454cfcb2a832b5c89f56c2c8fa4ea3a6e4ac7749c93c3c888ca3bc6d664dc9fc94a4ab2a0d158a59490d34a4a42a6921a2a1b415c921282acd554556c8c1028751d7612ebbc4d3e23ebb24ccb26d528695751ca744c2354ea3c6d6626f251665cd753d8884ad06a489b4caccad08725d37a29659cc4c2b4c5a2c2d1fac92144d0b47c72d94b295f0d15189931858a98fd1454cf68248ccb4ec4dc2c2bd969dc4c54c7e9b2f1379d93d5bd4727a2be8f4114759c4449d47599c449d664592123d52918d93f49465d252b85854d0454a463f1d))))))
(br 76
(br 85
(k 8 14 0xcb1366596608702566d6aacac4acea1fc8d4292ad903fb4cacade562de762de87152569d26e659b216f598ac8c97a46618ad7389b1123fb0ce7888b331c8b27aa91436ca2ac3286e78ec6c5092288a3a4568a329512dcea2dc8c96ec7048dd4ea2dcd38a90b174091b286919a7172370d0ea3f99e1d56f2b458e72dd2a2548554c7c9185c98e5e4bd232629f9f93d47c564c69fcbd318b9111553f946a2d051d10a509558ba044b8cd28586569729f1a64288f8fab751a54318bfaaa7e8b9584ed648ba4cabc8cbf2dd530b)
(br 91
(k 8 13 0x116a5c7c4de2e45e3f3b18a095a0c75118f8629ac4ed1cb2a1acf0cf88c3d672b222173158b91103fcdd025cc5e3ed323e8b91f16e964fc8fd25179d8b323ea318a2d69f9cc791fc1d8d6a38fb0e56454569ca4354595c7ca30738fb4c5c8e6b345c8ca2840a1a75679592ab116283ab3cc5a88b29d4c52563e39e2b1314639516314a735d3e8b8a11b272a2c9fa292b454e51469525672d144ace5456e226c794aa8a26c8b6bd4d025349f1428e93e23f1d445172b23e50c5d7228a51471206b2a6a228b24d3b0b)
(br 97
(k 8 16 0x23e8118a8f9b34715a9312651d9f2f2aa56a8ee724ea88b92b63e2e4a3629b3230ad47877286851cb554f5724ae8b0b2a20ada5f4948c6d136296d49d134f95e31d465086288d8aa441027f8b966855cc44628c52867f8f9118a94345c4092345cae1642d3e28a9592a63a1b1f13fa2c2d461271728e49c6d6647d5e1129ed048fa048aa455b1d062c8d1189891cae3e516165f81c6865098b1748c6798a8ac4d6644d1f578454da72a044ed518aa455b5924e91a266c863a1a7515ae52625195e951cb458f88f07772ae49fd16174d)
(k 8 16 0x2269b13e63a9c51d5baaa5a9e8911cda64be4e4ad1b2bb13a892f4dacc38a4e4dabc59a268f895acc4d9271332cbdad2ab8fed38b8b345d1f2ca62a8b1397846a74851cca929cad24e69ae6462e4ad85d04898af2b442a2ab38b91747c489365795256c4e5e12239accad91a175924e8fa5e2ce4644caf246b32e4e5328ad22eb31558ba7e86ae4ea2269fcbd0ba2d34bea8e499534ad0d918e21bd5924d231665792b5c95b911264ae47614884dae4af236b388869c7c1fe7aa3c6d0ba0c744993d47e8a4a89b5695e42d1b147235f91342ca35c8adaa26ca2b132868c91a2148c91b15488e65cc8d66e7))))
(br 136
(br 85
(k 7 14 0x216691c485a3e5262a8109fcae16950ea8b8468fb2b2572345d3e20490a2e752351645d1b59ae44fc459062d23fd1d4f55eaa9fcae164ad37276a4a6f154f62e4ed2b0d3aacdd3d8d895a2c958fa84958fe4d89f8592b1fc9b08b9593f0b4089120472964953a91a9d)
(br 91
(k 7 13 0x22a6d1f41547d9286d1547d8aa041452d3c8fa5392b42d134f895a5f0b44d36752261d49b25c8b39a6e891159b91540844ea6734dd8a27caf2169721689a6d728d1768aa3e47d15408c59ba54454bb47e5647e760eb533988acac9db1c44a2b534087d0fe8d0a33688fc84f2755c8bb52d2b23e89cee6ea11169590f5d88b2549f85a264ad0b44cbb4084fc2d2344d1a45c959472344c95c2c95aecea9d)
(k 8 15 0x1c4890f6498875395e24caf29cd229cea9113e268aa42c9b368f23e8ba44c41a6c9fa9cea4ad6f1452d45c9727ca740ae41ec8e4b4ca3786f939365d8935794e136b32eca73a8bb136b340a743a92251d363e94e13ebb22c89a6d724dd1b29e8aa8f27063a37213ad4489a369b5991b57a842269b28cb35c8bb27d1724689acd3a13ebb2bcb350b9c11e7113e690935988f4f8af27c9b34a443b9164d94623d3e8927a8d8e647a358a28c2bcb38da6ec54a822b5d4091a9b12b40a8c2365689865277158ba7d720da3489d9b455408ba46c54939368591b2517644a1449a5542c3)))
(br 160
(br 70
(k 8 11 0x932ad3d3642e566c512ab2975594e58f88f2e58a46cc512a7298b1f8e8a324c89364c591b0c728bda332bb291b4ed132b72baa8b92dd8a4ac53d271b47e3a2368fa276524238aca9eb165e4754d5d4c509d86a9b6529ead92b8ba275591b3c728c539481a989d8938bb14754e91722e909d4c55c8e523d1b0a1458c54fae5862b44e97240add9e27ca909f2a50a3add45ba545b986e512148e862a743586569ed55570b)
(br 142
(k 7 11 0x224952b44aa8aaab9c2a4719e8952b512ab0893152ab70e73150a3152a112955155a691215598a33cab5c855a15553151230461b152a45c8b8b3855c48da2f2113dc2a148fa545c8cf449b355569d44a895c69b53a9431572b4494911b73aeca7a38aa9d48504ae16ab42947216aaa2ae5b20da9d48956b0ca292ab71b24492b214953aaae3e81)
(k 8 15 0x12b17f28eca72d744a9cb4d1ca9fa57450a3c8523a197557c83958bfa4d544292a96a9a09544ab4a18f91949c69c7c8daee462ac51a54554c23a912ad29a366aaa2ae44aeaaa2a8616c323e254d98b85d2ca3093ae50e5a685cc86aa7513b526c255955576a6951654393fa6956365659dd1616b713eaa855cb5458f96551413ed95c97f5585855b1ab8c7c90c2c8dd6d7647c3ac8c5564254c2c5d92631ca955c6e8ee710b5da8e959064acaa156aa554ea20ca7728bb4289d2aa551234eb948514e755084f9ca9b21d524b447e9ae509d96a1442ce52153a44d1452616738758bd555a2561d71a48db3555143a95f3292b42d9572cf)))
(br 166
(k 7 11 0x9da46e703ab05718fb0c90922cf0955168650e2e2accfa99ca3969250c48dc58128ac19fc2c898b344dce4bd171a61ac73a2e8b5991f55c8c4ee4624c9b8b89b97c4d9e19a2bd8250a2450a4c47e4689b3c3a92ad96185ca7d75287552545955525692a92caaa92b171172a4b89d495aacfc54cab2756e61b96168d)
(br 91
(k 7 11 0x55a247d2546922e47d8685a344b9563e86d4692a7512a2b4b93a8694688aa168d1d583610ea348951a45c9d439a1a559728db89c42268a4a850e161cd553d3a949179b8d543acf51a34c843aa7647d864fc50d3fb8a1c92a562a67eab12a29c9f5c9495155a54cee165255350d3b256d9286a4c2c4aa9296c7e2e81)
(k 8 14 0x152bb32ca19069b15a3aa8c519668d093aee7650e162ce469f21627aa98da4c609722555e4f8952252112a915688ba16a1ae49f12a48acc85a8c85a3e584c290ab4ea2428542c9f22ab31669114659a54217434d9464ed174fae43f912499765253b24e1622f595163ead4084ab0444a0491172d90b38db142555a57c7c23d5a256a1a7d730b46b0c6286523d522fa6f48d722b475292aaa36c2515551bd2318a5495a9326e39e9f47908af29ca4ac2b8a428d14e59a427512f1fd1a3aae444885908b34851aa91523491aad48b3c429123f9470c1a1d65b2147a1b64bb8d846b049122e8115ac72563e2771f14e3f93654947a1c6dce2e49092146aa448a42ad679555252b27695c5ce52429599a1bd235c9171032b56a2c2050a4acea23d1a669724848156a7c30cbb56a545667a305121f4494fa89408bf46aa616ab)))))))))),
    (br 109
(k 6 9 0x53abcc108324c8f3a895a850a11f214888f46aeca7a7a50c97d3c94a72a8caeca27a9dc6d272a29ecaeaa9d)
(k 8 14 0x14b33d53242a8cbd4116e6794197cf45ba5f3715d5465ea0849a5ea515e8d1a29d2467abb0a8cbe9e4a52f9e8939ba6c4be6e48428ade8b9266d3467aab13d45c935d95627aa5c7d17242a597f271772f61d0c97a7aa5852cf49ec7d2647c58d53a78a59ea872f5d8b293f1f13db294b2f4ebac94aa23067a1673d4d868cf55647c9d7593750d4f52c62abac29a33d151a7a869ecbd765355525f4323e97cf5873b1264f53a46d360af94a4cc5252a71434e57e26d51a5a5e294c59ea758613ac35049f13963a7e4bcbc6192654686bf1435f88b25d6f4b26ed6b0a556ba909a33d558a0d6d47186a093f510851ed2651e86bf0e69c93e54d47e0a425fd2c5282e97e85aa8b929cbfa192162cf430ab6ca6baa096556e725b4b4a6eafe16a29ecbd772b)),
    (br 117
(k 8 14 0x18f4327694cf4949724789da5d8f1f1666b84caccad2aca56389fcf56e7515f14b292ae7a5bc59d748525c4694252ca459acaaa92152ae413ebab792f2fe7220cb34bb1c278a532ada3d9172cd228f22e4baae3e7f2264be7a075509654690a52cf42d2a5cbd66509af2b9485796f130a58ba7f3d4ae66214a515e6506557c6c599ae2155eb91424c94ac711321d8e8f242ab8fa4c44d2b0ea4891a53d2b4293b52cf62e544b294aa8ab72b10a52cf65e2e52912b44d4a44d2b46b1e8e27cb911a52b1c27ada3d9228f13e63aae3ebb25650551b6899adb1fa68a8cbc4a65f2b256369a33d2569fa7aa6aa31fb282167e9da571f302c890a215a33daa92923f4d4b42ccf54a9d)
(br 109
(k 8 13 0x26685a4c8baec50a72a6a82a8d3d55132236af2ad3a85855a4c579562fcabb2a7666143395449d62933272a1c9c63d3ca8cbd771313a2829cd958a274abad8c52eea22a31b24e8ba749faae6645c498a785a368ba646290aa10a12168de7561b2ada9d94cac2e932488539b4d14684889d2c891ae891c2d94ca1b48d2649114e3451a4852219e59575337509a4fd673399e11a4d33cb242d0fae9a3653a822e8d24642689d6aa33259574d10da25ebbae92f68d945092385055c5d7645cd14ed550a1652121ebb05987a8d8b3d)
(br 107
(k 7 12 0xa9a5255844e7e24ea76532975252969b49495771575213a885c6c3f926b92faa6aab3712eab42acc85a2644e7e06d9ea3f332ab4318b138b851b0cb719b1717e9ec2c858bf4fcaf498af62c4e5631451a16428b093cae2e1412fd3d95a433325e1627a4ac9924546c52429fb3c42a4e269f07f24d424684c996ca13250dd4234a185a27653a890c2eaac7)
(k 8 14 0x29e505519fc4cb2abaaa93fa8c7cc28c7346ce4b67f3729eb3aba1164f9a2a331e7f3d272a8a9a2ccbb9b899acc28e7f0b2ee7b0f14b9b89f3453f9e8a313ad10a748acc4dd7613abf28e4e0b29d2ad2e9f85b2c65a6621699a4cbba1aaa10b5d09920e7ea1d95211724793a63ce42853aa993e5998e90d442ce56e96e51ca31ecb5d17eb398ba5dc6f22a6e55c521b6845c6c8f31f0b4d14d5467ea1a73558f94d2946d13a4d9765996746d0e47d1b5195ba5a5ee52ce395534fd4666a5f8530a52aea51eab219b88b17e9b8bba1a16c719654d3f99a16b325296a6665a7c216aa61cb0942691427f52c867ae7))))⟩

set_option maxHeartbeats 4000000 in
theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro c hr hb h110 h127 h112 h125 hneg h
  obtain ⟨F, hF, hc⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · have closed : ClosedState 0 238 (0x200080c000000000000000000000000000, 0x5ff210000000000000000000000000000) := bundle0.1
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, false)] ++ [(111, true), (120, false), (117, false), (121, false), (122, false), (128, false), (124, false), (123, false), (119, true), (130, false), (133, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = true := hc (111, true) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0xc000000000000000000000000000, 0x1ffe10000000000000000000000000000) := (br 129 bundle0.2 bundle1.1)
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, false)] ++ [(111, true), (120, false), (117, false), (121, false), (122, false), (128, false), (124, false), (123, false), (119, false), (118, false)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = true := hc (111, true) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x11040804010000000000000000000000000, 0x204b1118400000000000000000000000000) := bundle1.2.1
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, true), (100, true), (132, true), (119, true), (137, false)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = false := hc (111, false) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x11040004010000000000000000000000000, 0x4b1918400000000000000000000000000) := bundle1.2.2
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, true), (100, true), (132, true), (119, false)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = false := hc (111, false) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3.result
